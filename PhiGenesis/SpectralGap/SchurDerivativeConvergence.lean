import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import PhiGenesis.SpectralGap.SchurDerivativeBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter

open scoped Topology
namespace PhiGenesis.SpectralGap

/-- The diagonal parameter derivative along the original Schur trajectory. -/
noncomputable def schurDerivativeDiagonal (lam : ℝ) (n : ℕ) : ℝ :=
  (schurDerivTrajectory lam n).1

/-- The off-diagonal parameter derivative along the original Schur trajectory. -/
noncomputable def schurDerivativeOffDiagonal (lam : ℝ) (n : ℕ) : ℝ :=
  (schurDerivTrajectory lam n).2

/-- The six rational-factor estimates needed to differentiate one Schur step,
expressed at a specified level of the original bootstrap trajectory. -/
noncomputable def schurDerivativeFactorsAt (lam : ℝ) (n : ℕ) : Prop :=
  |schurDerivativeP
      (schurBoundaryTrajectory lam (2 - lam, 1) n).2
      (schurMidpointPivot
        (schurBoundaryTrajectory lam (2 - lam, 1) n).1
        (schurBoundaryTrajectory lam (2 - lam, 1) n).2 lam)| ≤ 2 ∧
  |schurDerivativeQ
      (schurBoundaryTrajectory lam (2 - lam, 1) n).2
      (schurMidpointPivot
        (schurBoundaryTrajectory lam (2 - lam, 1) n).1
        (schurBoundaryTrajectory lam (2 - lam, 1) n).2 lam)| ≤ 1 ∧
  |schurDerivativeP_b
      (schurBoundaryTrajectory lam (2 - lam, 1) n).2
      (schurMidpointPivot
        (schurBoundaryTrajectory lam (2 - lam, 1) n).1
        (schurBoundaryTrajectory lam (2 - lam, 1) n).2 lam)| ≤ 3 ∧
  |schurDerivativeP_c
      (schurBoundaryTrajectory lam (2 - lam, 1) n).2
      (schurMidpointPivot
        (schurBoundaryTrajectory lam (2 - lam, 1) n).1
        (schurBoundaryTrajectory lam (2 - lam, 1) n).2 lam)| ≤ 3 ∧
  |schurDerivativeQ_b
      (schurBoundaryTrajectory lam (2 - lam, 1) n).2
      (schurMidpointPivot
        (schurBoundaryTrajectory lam (2 - lam, 1) n).1
        (schurBoundaryTrajectory lam (2 - lam, 1) n).2 lam)| ≤ 3 ∧
  |schurDerivativeQ_c
      (schurBoundaryTrajectory lam (2 - lam, 1) n).2
      (schurMidpointPivot
        (schurBoundaryTrajectory lam (2 - lam, 1) n).1
        (schurBoundaryTrajectory lam (2 - lam, 1) n).2 lam)| ≤ 3

/-- A reusable one-step estimate for the differentiated Schur trajectory. -/
theorem schurDerivTrajectory_step_increment_bounds
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ)
    (hA : |schurDerivativeDiagonal lam n| ≤ 2)
    (hB : |schurDerivativeOffDiagonal lam n| ≤ 1)
    (hFactors : schurDerivativeFactorsAt lam n) :
    |schurDerivativeDiagonal lam (n + 1) -
        schurDerivativeDiagonal lam n| ≤
      4 * |(schurBoundaryTrajectory lam (2 - lam, 1) n).2| +
        21 * ((schurBoundaryTrajectory lam (2 - lam, 1) n).2) ^ 2 ∧
    |schurDerivativeOffDiagonal lam (n + 1)| ≤
      2 * |(schurBoundaryTrajectory lam (2 - lam, 1) n).2| +
        21 * ((schurBoundaryTrajectory lam (2 - lam, 1) n).2) ^ 2 := by
  let state := schurBoundaryTrajectory lam (2 - lam, 1) n
  let b : ℝ := state.2
  let c : ℝ := schurMidpointPivot state.1 state.2 lam
  let A : ℝ := schurDerivativeDiagonal lam n
  let B : ℝ := schurDerivativeOffDiagonal lam n
  have hpos := schurBootstrap_all_pivots_pos lam hlam n
  have hc : c ≠ 0 := by
    dsimp [c]
    exact hpos.1.ne'
  have hc3 : c + 3 * b ≠ 0 := by
    dsimp [c, b]
    exact hpos.2.ne'
  have hfac :
      |schurDerivativeP b c| ≤ 2 ∧
      |schurDerivativeQ b c| ≤ 1 ∧
      |schurDerivativeP_b b c| ≤ 3 ∧
      |schurDerivativeP_c b c| ≤ 3 ∧
      |schurDerivativeQ_b b c| ≤ 3 ∧
      |schurDerivativeQ_c b c| ≤ 3 := by
    simpa [schurDerivativeFactorsAt, state, b, c] using hFactors
  rcases hfac with ⟨hP, hQ, hPb, hPc, hQb, hQc⟩
  have hstep := schurDerivativeStep_increment_bounds b c A B
    hc hc3 hA hB hP hQ hPb hPc hQb hQc
  have hAeq : schurDerivativeDiagonal lam (n + 1) =
      schurNextDiagonalParameterDerivative b c A B (2 * A + 1 - B) := by
    simp [schurDerivativeDiagonal, schurDerivativeOffDiagonal, schurDerivTrajectory,
      state, b, c, A, B]
  have hBeq : schurDerivativeOffDiagonal lam (n + 1) =
      schurNextOffDiagonalParameterDerivative b c B (2 * A + 1 - B) := by
    simp [schurDerivativeDiagonal, schurDerivativeOffDiagonal, schurDerivTrajectory,
      state, b, c, A, B]
  constructor
  · rw [hAeq]
    simpa [A] using hstep.1
  · rw [hBeq]
    simpa [B] using hstep.2

/-- Uniform absolute bounds for the derivative pair at levels one, two,
and three. The first two transitions use the wider bridge-box factor bounds;
the small level-three state then starts the invariant tail argument. -/
theorem schurDerivTrajectory_prefix_bounds
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    |schurDerivativeDiagonal lam 1| ≤ (4 / 3 : ℝ) ∧
    |schurDerivativeOffDiagonal lam 1| ≤ (1 / 10 : ℝ) ∧
    |schurDerivativeDiagonal lam 2| ≤ (187 / 100 : ℝ) ∧
    |schurDerivativeOffDiagonal lam 2| ≤ 1 ∧
    |schurDerivativeDiagonal lam 3| ≤ (19 / 10 : ℝ) ∧
    |schurDerivativeOffDiagonal lam 3| ≤ 1 := by
  have hder1 := schurDerivTrajectory_levelOne_bounds lam hlam
  have hA1 : |schurDerivativeDiagonal lam 1| ≤ (4 / 3 : ℝ) := by
    change |(schurDerivTrajectory lam 1).1| ≤ (4 / 3 : ℝ)
    rw [abs_le]
    constructor
    · exact hder1.1
    · linarith [hder1.2.1]
  have hB1 : |schurDerivativeOffDiagonal lam 1| ≤ (1 / 10 : ℝ) := by
    change |(schurDerivTrajectory lam 1).2| ≤ (1 / 10 : ℝ)
    rw [abs_of_nonneg hder1.2.2.1]
    exact hder1.2.2.2

  have hstate1 := schurBootstrap_levelOne_state_box lam hlam
  have hb1 : |(schurBoundaryTrajectory lam (2 - lam, 1) 1).2| ≤
      (9 / 100 : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [hstate1.2.1, hstate1.2.2]
  have hb1sq :
      ((schurBoundaryTrajectory lam (2 - lam, 1) 1).2) ^ 2 ≤
        (9 / 100 : ℝ) ^ 2 := by
    have hb := (abs_le.mp hb1)
    have hdiff : 0 ≤ (9 / 100 : ℝ) -
        (schurBoundaryTrajectory lam (2 - lam, 1) 1).2 := by
      linarith [hb.2]
    have hsum : 0 ≤ (9 / 100 : ℝ) +
        (schurBoundaryTrajectory lam (2 - lam, 1) 1).2 := by
      linarith [hb.1]
    have hp := mul_nonneg hdiff hsum
    nlinarith [hp]

  have hfac1 : schurDerivativeFactorsAt lam 1 := by
    simpa [schurDerivativeFactorsAt] using
      schurDerivativeFactors_levelOne lam hlam
  have hstep1 := schurDerivTrajectory_step_increment_bounds
    lam hlam 1
    (le_trans hA1 (by norm_num : (4 / 3 : ℝ) ≤ 2))
    (le_trans hB1 (by norm_num : (1 / 10 : ℝ) ≤ 1)) hfac1
  have hincA1 :
      4 * |(schurBoundaryTrajectory lam (2 - lam, 1) 1).2| +
        21 * ((schurBoundaryTrajectory lam (2 - lam, 1) 1).2) ^ 2 ≤
        (5301 / 10000 : ℝ) := by
    nlinarith [hb1, hb1sq]
  have hincB1 :
      2 * |(schurBoundaryTrajectory lam (2 - lam, 1) 1).2| +
        21 * ((schurBoundaryTrajectory lam (2 - lam, 1) 1).2) ^ 2 ≤
        (3501 / 10000 : ℝ) := by
    nlinarith [hb1, hb1sq]
  have hdeltaA1 :
      |schurDerivativeDiagonal lam 2 -
          schurDerivativeDiagonal lam 1| ≤ (5301 / 10000 : ℝ) :=
    le_trans hstep1.1 hincA1
  have hA2 : |schurDerivativeDiagonal lam 2| ≤ (187 / 100 : ℝ) := by
    calc
      |schurDerivativeDiagonal lam 2| ≤
          |schurDerivativeDiagonal lam 2 -
            schurDerivativeDiagonal lam 1| +
          |schurDerivativeDiagonal lam 1| := by
            calc
              |schurDerivativeDiagonal lam 2| =
                  |(schurDerivativeDiagonal lam 2 -
                    schurDerivativeDiagonal lam 1) +
                    schurDerivativeDiagonal lam 1| := by congr 1 <;> ring
              _ ≤ _ := abs_add_le _ _
      _ ≤ (5301 / 10000 : ℝ) + (4 / 3 : ℝ) :=
        add_le_add hdeltaA1 hA1
      _ ≤ (187 / 100 : ℝ) := by norm_num
  have hB2 : |schurDerivativeOffDiagonal lam 2| ≤ 1 := by
    calc
      |schurDerivativeOffDiagonal lam 2| ≤
          (3501 / 10000 : ℝ) := le_trans hstep1.2 hincB1
      _ ≤ 1 := by norm_num

  have hstate2 := schurBootstrap_levelTwo_state_box lam hlam
  have hb2 : |(schurBoundaryTrajectory lam (2 - lam, 1) 2).2| ≤
      (7 / 1000 : ℝ) := by
    rw [abs_le]
    exact ⟨hstate2.2.1, by linarith [hstate2.2.2]⟩
  have hb2sq :
      ((schurBoundaryTrajectory lam (2 - lam, 1) 2).2) ^ 2 ≤
        (7 / 1000 : ℝ) ^ 2 := by
    have hb := (abs_le.mp hb2)
    have hdiff : 0 ≤ (7 / 1000 : ℝ) -
        (schurBoundaryTrajectory lam (2 - lam, 1) 2).2 := by
      linarith [hb.2]
    have hsum : 0 ≤ (7 / 1000 : ℝ) +
        (schurBoundaryTrajectory lam (2 - lam, 1) 2).2 := by
      linarith [hb.1]
    have hp := mul_nonneg hdiff hsum
    nlinarith [hp]

  have hfac2 : schurDerivativeFactorsAt lam 2 := by
    simpa [schurDerivativeFactorsAt] using
      schurDerivativeFactors_levelTwo lam hlam
  have hstep2 := schurDerivTrajectory_step_increment_bounds
    lam hlam 2
    (le_trans hA2 (by norm_num : (187 / 100 : ℝ) ≤ 2)) hB2 hfac2
  have hincA2 :
      4 * |(schurBoundaryTrajectory lam (2 - lam, 1) 2).2| +
        21 * ((schurBoundaryTrajectory lam (2 - lam, 1) 2).2) ^ 2 ≤
        (29029 / 1000000 : ℝ) := by
    nlinarith [hb2, hb2sq]
  have hincB2 :
      2 * |(schurBoundaryTrajectory lam (2 - lam, 1) 2).2| +
        21 * ((schurBoundaryTrajectory lam (2 - lam, 1) 2).2) ^ 2 ≤
        (15029 / 1000000 : ℝ) := by
    nlinarith [hb2, hb2sq]
  have hdeltaA2 :
      |schurDerivativeDiagonal lam 3 -
          schurDerivativeDiagonal lam 2| ≤
        (29029 / 1000000 : ℝ) :=
    le_trans hstep2.1 hincA2
  have hA3 : |schurDerivativeDiagonal lam 3| ≤ (19 / 10 : ℝ) := by
    calc
      |schurDerivativeDiagonal lam 3| ≤
          |schurDerivativeDiagonal lam 3 -
            schurDerivativeDiagonal lam 2| +
          |schurDerivativeDiagonal lam 2| := by
            calc
              |schurDerivativeDiagonal lam 3| =
                  |(schurDerivativeDiagonal lam 3 -
                    schurDerivativeDiagonal lam 2) +
                    schurDerivativeDiagonal lam 2| := by congr 1 <;> ring
              _ ≤ _ := abs_add_le _ _
      _ ≤ (29029 / 1000000 : ℝ) + (187 / 100 : ℝ) :=
        add_le_add hdeltaA2 hA2
      _ ≤ (19 / 10 : ℝ) := by norm_num
  have hB3 : |schurDerivativeOffDiagonal lam 3| ≤ 1 := by
    calc
      |schurDerivativeOffDiagonal lam 3| ≤
          (15029 / 1000000 : ℝ) := le_trans hstep2.2 hincB2
      _ ≤ 1 := by norm_num

  exact ⟨hA1, hB1, hA2, hB2, hA3, hB3⟩

/-- Uniform derivative bounds on the whole bootstrap interval.
The diagonal derivative is controlled by its accumulated summable drift;
the off-diagonal derivative is preserved by a separate one-step bound. -/
theorem schurDerivTrajectory_uniform_bounds
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    (∀ n, |schurDerivativeDiagonal lam n| ≤ 2) ∧
    (∀ n, |schurDerivativeOffDiagonal lam n| ≤ 1) := by
  rcases schurDerivTrajectory_prefix_bounds lam hlam with
    ⟨hA1, hB1, hA2, hB2, hA3, hB3⟩
  let s3 : ℝ × ℝ := schurBoundaryTrajectory lam (2 - lam, 1) 3
  have hstart := schurBootstrap_levelThree_state_box lam hlam
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlamUpper : lam ≤ (131 / 100 : ℝ) :=
    le_trans hlam.2 hwindow.2.2.2
  have hcontract0 :=
    schurBoundaryTrajectory_coarse_offDiagonal_half_contract
      lam s3.1 s3.2 hstart.1 hstart.2.1 hstart.2.2
      hlamLower hlamUpper
  let u : ℕ → ℝ := fun n =>
    |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2|
  have hu_nonneg : ∀ n, 0 ≤ u n := by
    intro n
    exact abs_nonneg _
  have hu_contract : ∀ n, u (n + 1) ≤ (1 / 2 : ℝ) * u n := by
    intro n
    have h := hcontract0 n
    simpa [u, s3, schurBoundaryTrajectory_add, Nat.add_assoc] using h
  have hu0 : u 0 ≤ (1 / 20000 : ℝ) := by
    have hmag :
        |(schurBoundaryTrajectory lam (2 - lam, 1) 3).2| ≤
          (1 / 20000 : ℝ) := by
      rw [abs_le]
      exact ⟨hstart.2.1, by linarith [hstart.2.2]⟩
    simpa [u] using hmag
  have hu_pointwise : ∀ n, u n ≤ u 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          u (n + 1) ≤ (1 / 2 : ℝ) * u n := hu_contract n
          _ ≤ (1 / 2 : ℝ) * u 0 :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
          _ ≤ u 0 := by nlinarith [hu_nonneg 0]
  have hsum_u : ∀ N,
      (∑ k ∈ Finset.range N, u k) ≤ (1 / 10000 : ℝ) := by
    intro N
    have h := sum_range_le_two_mul_initial_of_half_contraction
      u N hu_nonneg hu_contract
    linarith [h, hu0]
  have hu0_sq : (u 0) ^ 2 ≤ (1 / 20000 : ℝ) ^ 2 := by
    have hp := mul_nonneg
      (sub_nonneg.mpr hu0)
      (add_nonneg (hu_nonneg 0) (by norm_num : (0 : ℝ) ≤ 1 / 20000))
    nlinarith [hp]
  have hsum_u_sq : ∀ N,
      (∑ k ∈ Finset.range N, (u k) ^ 2) ≤
        (1 / 200000000 : ℝ) := by
    intro N
    have h := sum_sq_le_two_mul_initial_sq_of_half_contraction
      u N hu_nonneg hu_contract
    calc
      (∑ k ∈ Finset.range N, (u k) ^ 2) ≤ 2 * (u 0) ^ 2 := h
      _ ≤ 2 * (1 / 20000 : ℝ) ^ 2 := by nlinarith [hu0_sq]
      _ = (1 / 200000000 : ℝ) := by norm_num

  have htail : ∀ n,
      |schurDerivativeDiagonal lam (3 + n)| ≤
          (19 / 10 : ℝ) +
            4 * (∑ k ∈ Finset.range n, u k) +
            21 * (∑ k ∈ Finset.range n, (u k) ^ 2) ∧
      |schurDerivativeOffDiagonal lam (3 + n)| ≤ 1 := by
    intro n
    induction n with
    | zero =>
        constructor
        · simpa [schurDerivativeDiagonal] using hA3
        · simpa [schurDerivativeOffDiagonal] using hB3
    | succ n ih =>
        have hsum := hsum_u n
        have hsumSq := hsum_u_sq n
        have hAprev : |schurDerivativeDiagonal lam (3 + n)| ≤ 2 := by
          linarith [ih.1, hsum, hsumSq]
        have hfac : schurDerivativeFactorsAt lam (3 + n) := by
          simpa [schurDerivativeFactorsAt] using
            schurDerivativeFactors_bootstrap_tail lam hlam n
        have hstep := schurDerivTrajectory_step_increment_bounds
          lam hlam (3 + n) hAprev ih.2 hfac
        let b : ℝ :=
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
        have hbu : |b| = u n := by
          simp [b, u]
        have hbsq : b ^ 2 = (u n) ^ 2 := by
          calc
            b ^ 2 = |b ^ 2| := by
              rw [abs_of_nonneg (sq_nonneg b)]
            _ = |b| ^ 2 := by rw [abs_pow]
            _ = (u n) ^ 2 := by rw [hbu]
        have hdelta :
            |schurDerivativeDiagonal lam (3 + (n + 1)) -
                schurDerivativeDiagonal lam (3 + n)| ≤
              4 * u n + 21 * (u n) ^ 2 := by
          calc
            |schurDerivativeDiagonal lam (3 + (n + 1)) -
                schurDerivativeDiagonal lam (3 + n)| ≤
              4 * |b| + 21 * b ^ 2 := by
                simpa [schurDerivativeDiagonal, Nat.add_assoc] using hstep.1
            _ = 4 * u n + 21 * (u n) ^ 2 := by rw [hbu, hbsq]
        have huBound : u n ≤ (1 / 20000 : ℝ) :=
          le_trans (hu_pointwise n) hu0
        have huSqBound : (u n) ^ 2 ≤ (1 / 20000 : ℝ) ^ 2 := by
          have hp := mul_nonneg
            (sub_nonneg.mpr huBound)
            (add_nonneg (hu_nonneg n)
              (by norm_num : (0 : ℝ) ≤ 1 / 20000))
          nlinarith [hp]
        have hsmall :
            2 * u n + 21 * (u n) ^ 2 ≤ 1 := by
          nlinarith [huBound, huSqBound]
        have hBnext :
            |schurDerivativeOffDiagonal lam (3 + (n + 1))| ≤ 1 := by
          calc
            |schurDerivativeOffDiagonal lam (3 + (n + 1))| ≤
                2 * |b| + 21 * b ^ 2 := by
                  simpa [schurDerivativeOffDiagonal, Nat.add_assoc] using hstep.2
            _ = 2 * u n + 21 * (u n) ^ 2 := by rw [hbu, hbsq]
            _ ≤ 1 := hsmall
        refine ⟨?_, hBnext⟩
        calc
          |schurDerivativeDiagonal lam (3 + (n + 1))| =
              |(schurDerivativeDiagonal lam (3 + (n + 1)) -
                  schurDerivativeDiagonal lam (3 + n)) +
                schurDerivativeDiagonal lam (3 + n)| := by
                  congr 1 <;> ring
          _ ≤
              |schurDerivativeDiagonal lam (3 + (n + 1)) -
                  schurDerivativeDiagonal lam (3 + n)| +
                |schurDerivativeDiagonal lam (3 + n)| := abs_add_le _ _
          _ ≤
              (4 * u n + 21 * (u n) ^ 2) +
                ((19 / 10 : ℝ) +
                  4 * (∑ k ∈ Finset.range n, u k) +
                  21 * (∑ k ∈ Finset.range n, (u k) ^ 2)) :=
                add_le_add hdelta ih.1
          _ =
              (19 / 10 : ℝ) +
                4 * (∑ k ∈ Finset.range (n + 1), u k) +
                21 * (∑ k ∈ Finset.range (n + 1), (u k) ^ 2) := by
                  rw [Finset.sum_range_succ, Finset.sum_range_succ]
                  ring

  have hA_tail : ∀ n, |schurDerivativeDiagonal lam (3 + n)| ≤ 2 := by
    intro n
    have h := htail n
    have hs := hsum_u n
    have hsq := hsum_u_sq n
    linarith [h.1, hs, hsq]
  have hB_tail : ∀ n, |schurDerivativeOffDiagonal lam (3 + n)| ≤ 1 := by
    intro n
    exact (htail n).2

  constructor
  · intro n
    by_cases h0 : n = 0
    · subst n
      norm_num [schurDerivativeDiagonal, schurDerivTrajectory]
    by_cases h1 : n = 1
    · subst n
      exact le_trans hA1 (by norm_num : (4 / 3 : ℝ) ≤ 2)
    by_cases h2 : n = 2
    · subst n
      exact le_trans hA2 (by norm_num : (187 / 100 : ℝ) ≤ 2)
    have hn : 3 ≤ n := by omega
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
    exact hA_tail k
  · intro n
    by_cases h0 : n = 0
    · subst n
      norm_num [schurDerivativeOffDiagonal, schurDerivTrajectory]
    by_cases h1 : n = 1
    · subst n
      exact le_trans hB1 (by norm_num : (1 / 10 : ℝ) ≤ 1)
    by_cases h2 : n = 2
    · subst n
      exact hB2
    have hn : 3 ≤ n := by omega
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
    exact hB_tail k

end PhiGenesis.SpectralGap

namespace PhiGenesis.SpectralGap

/-- A half-contracting off-diagonal sequence and a summable bound
on successive diagonal increments imply convergence of the diagonal
sequence. -/
private theorem schurDerivative_cauchy_of_half_contraction
    (u a : ℕ → ℝ)
    (hu_nonneg : ∀ n, 0 ≤ u n)
    (hu_contract : ∀ n, u (n + 1) ≤ (1 / 2 : ℝ) * u n)
    (ha_step : ∀ n,
      |a (n + 1) - a n| ≤ 4 * u n + 21 * (u n) ^ 2)
    (hu_tendsto : Tendsto u atTop (𝓝 (0 : ℝ))) :
    CauchySeq a := by
  let bound : ℕ → ℝ := fun n => 8 * u n + 42 * (u n) ^ 2
  have hsq_tendsto :
      Tendsto (fun n => (u n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using hu_tendsto.pow 2
  have hbound : Tendsto bound atTop (𝓝 (0 : ℝ)) := by
    simpa [bound] using
      (tendsto_const_nhds.mul hu_tendsto).add
        (tendsto_const_nhds.mul hsq_tendsto)
  have hdist :
      ∀ n m : ℕ, n ≤ m → dist (a n) (a m) ≤ bound n := by
    intro n m hnm
    let v : ℕ → ℝ := fun k => u (n + k)
    let c : ℕ → ℝ := fun k => a (n + k)
    have hv_nonneg : ∀ k, 0 ≤ v k := by
      intro k
      exact hu_nonneg (n + k)
    have hv_contract : ∀ k, v (k + 1) ≤ (1 / 2 : ℝ) * v k := by
      intro k
      simpa [v, Nat.add_assoc] using hu_contract (n + k)
    have hc_step : ∀ k,
        |c (k + 1) - c k| ≤ 4 * v k + 21 * (v k) ^ 2 := by
      intro k
      simpa [c, v, Nat.add_assoc] using ha_step (n + k)
    have hfinite : ∀ N,
        |c N - c 0| ≤
          4 * (∑ k ∈ Finset.range N, v k) +
          21 * (∑ k ∈ Finset.range N, (v k) ^ 2) := by
      intro N
      induction N with
      | zero =>
          simp
      | succ N ih =>
          calc
            |c (N + 1) - c 0| =
                |(c N - c 0) + (c (N + 1) - c N)| := by
                  congr 1 <;> ring
            _ ≤ |c N - c 0| + |c (N + 1) - c N| :=
              abs_add_le _ _
            _ ≤
                (4 * (∑ k ∈ Finset.range N, v k) +
                  21 * (∑ k ∈ Finset.range N, (v k) ^ 2)) +
                (4 * v N + 21 * (v N) ^ 2) := by
                  nlinarith [ih, hc_step N]
            _ =
                4 * (∑ k ∈ Finset.range (N + 1), v k) +
                21 * (∑ k ∈ Finset.range (N + 1), (v k) ^ 2) := by
                  rw [Finset.sum_range_succ, Finset.sum_range_succ]
                  ring
    have hsum :=
      sum_range_le_two_mul_initial_of_half_contraction
        v (m - n) hv_nonneg hv_contract
    have hsumSq :=
      sum_sq_le_two_mul_initial_sq_of_half_contraction
        v (m - n) hv_nonneg hv_contract
    have hindex : n + (m - n) = m := Nat.add_sub_of_le hnm
    have hcN : c (m - n) = a m := by
      dsimp [c]
      rw [Nat.add_sub_of_le hnm]
    have hc0 : c 0 = a n := by
      simp [c]
    calc
      dist (a n) (a m) = dist (a m) (a n) := dist_comm _ _
      _ = |a m - a n| := by rw [Real.dist_eq]
      _ = |c (m - n) - c 0| := by rw [hcN, hc0]
      _ ≤
          4 * (∑ k ∈ Finset.range (m - n), v k) +
          21 * (∑ k ∈ Finset.range (m - n), (v k) ^ 2) :=
        hfinite (m - n)
      _ ≤ 4 * (2 * v 0) + 21 * (2 * (v 0) ^ 2) := by
        nlinarith [hsum, hsumSq]
      _ = bound n := by
        simp [bound, v]
        ring
  exact cauchySeq_of_le_tendsto_0' bound hdist hbound

/-- The diagonal parameter derivative converges on the bootstrap tail,
while the off-diagonal parameter derivative tends to zero one step later. -/
theorem schurDerivativeTail_limits
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    ∃ A_limit : ℝ,
      Tendsto
        (fun n => schurDerivativeDiagonal lam (3 + n))
        atTop (𝓝 A_limit) ∧
      Tendsto
        (fun n => schurDerivativeOffDiagonal lam (3 + (n + 1)))
        atTop (𝓝 (0 : ℝ)) := by
  let s3 : ℝ × ℝ :=
    schurBoundaryTrajectory lam (2 - lam, 1) 3
  let u : ℕ → ℝ := fun n =>
    |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2|
  let a : ℕ → ℝ := fun n =>
    schurDerivativeDiagonal lam (3 + n)

  have hstart := schurBootstrap_levelThree_state_box lam hlam
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlamUpper : lam ≤ (131 / 100 : ℝ) :=
    le_trans hlam.2 hwindow.2.2.2
  have hcontract0 :=
    schurBoundaryTrajectory_coarse_offDiagonal_half_contract
      lam s3.1 s3.2 hstart.1 hstart.2.1 hstart.2.2
      hlamLower hlamUpper

  have hu_nonneg : ∀ n, 0 ≤ u n := by
    intro n
    exact abs_nonneg _
  have hu_contract : ∀ n, u (n + 1) ≤ (1 / 2 : ℝ) * u n := by
    intro n
    have h := hcontract0 n
    simpa [u, s3, schurBoundaryTrajectory_add, Nat.add_assoc] using h

  have hu_pointwise :
      ∀ n, u n ≤ u 0 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        calc
          u (n + 1) ≤ (1 / 2 : ℝ) * u n := hu_contract n
          _ ≤ (1 / 2 : ℝ) * (u 0 * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = u 0 * (1 / 2 : ℝ) ^ (n + 1) := by
            rw [pow_succ]
            ring

  have hpow :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hgeom :
      Tendsto (fun n => u 0 * (1 / 2 : ℝ) ^ n)
        atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_const_nhds.mul hpow)
  have hu_tendsto : Tendsto u atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro x hx
      filter_upwards with n
      exact lt_of_lt_of_le hx (hu_nonneg n)
    · intro x hx
      filter_upwards [hgeom.eventually (gt_mem_nhds hx)] with n hn
      exact lt_of_le_of_lt (hu_pointwise n) (by simpa using hn)

  have hUniform := schurDerivTrajectory_uniform_bounds lam hlam
  have hstep :
      ∀ n,
        |schurDerivativeDiagonal lam (3 + (n + 1)) -
            schurDerivativeDiagonal lam (3 + n)| ≤
          4 * |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2| +
            21 * ((schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2) ^ 2 ∧
        |schurDerivativeOffDiagonal lam (3 + (n + 1))| ≤
          2 * |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2| +
            21 * ((schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2) ^ 2 := by
    intro n
    have hfac : schurDerivativeFactorsAt lam (3 + n) := by
      simpa [schurDerivativeFactorsAt] using
        schurDerivativeFactors_bootstrap_tail lam hlam n
    have hs :=
      schurDerivTrajectory_step_increment_bounds
        lam hlam (3 + n)
        (hUniform.1 (3 + n))
        (hUniform.2 (3 + n))
        hfac
    rcases hs with ⟨hsA, hsB⟩
    exact ⟨by simpa [Nat.add_assoc] using hsA,
      by simpa [Nat.add_assoc] using hsB⟩

  have hAstep :
      ∀ n, |a (n + 1) - a n| ≤
        4 * u n + 21 * (u n) ^ 2 := by
    intro n
    let b : ℝ :=
      (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
    have hbu : |b| = u n := by
      simp [b, u]
    have hbsq : b ^ 2 = (u n) ^ 2 := by
      calc
        b ^ 2 = |b ^ 2| := by
          rw [abs_of_nonneg (sq_nonneg b)]
        _ = |b| ^ 2 := by rw [abs_pow]
        _ = (u n) ^ 2 := by rw [hbu]
    calc
      |a (n + 1) - a n| ≤ 4 * |b| + 21 * b ^ 2 := by
        simpa [a, b, Nat.add_assoc] using (hstep n).1
      _ = 4 * u n + 21 * (u n) ^ 2 := by rw [hbu, hbsq]

  have hAcauchy :=
    schurDerivative_cauchy_of_half_contraction
      u a hu_nonneg hu_contract hAstep hu_tendsto
  obtain ⟨A_limit, hAlimit⟩ :=
    cauchySeq_tendsto_of_complete hAcauchy

  let vBound : ℕ → ℝ := fun n => 2 * u n + 21 * (u n) ^ 2
  let bTail : ℕ → ℝ := fun n =>
    schurDerivativeOffDiagonal lam (3 + (n + 1))
  have hsq_tendsto :
      Tendsto (fun n => (u n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using hu_tendsto.pow 2
  have hv_tendsto : Tendsto vBound atTop (𝓝 (0 : ℝ)) := by
    simpa [vBound] using
      (tendsto_const_nhds.mul hu_tendsto).add
        (tendsto_const_nhds.mul hsq_tendsto)
  have hBstep : ∀ n, |bTail n| ≤ vBound n := by
    intro n
    let b : ℝ :=
      (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
    have hbu : |b| = u n := by
      simp [b, u]
    have hbsq : b ^ 2 = (u n) ^ 2 := by
      calc
        b ^ 2 = |b ^ 2| := by
          rw [abs_of_nonneg (sq_nonneg b)]
        _ = |b| ^ 2 := by rw [abs_pow]
        _ = (u n) ^ 2 := by rw [hbu]
    calc
      |bTail n| ≤ 2 * |b| + 21 * b ^ 2 := by
        simpa [bTail, b, Nat.add_assoc] using (hstep n).2
      _ = vBound n := by
        rw [hbu, hbsq]

  have hminus : Tendsto (fun n => -vBound n) atTop (𝓝 (0 : ℝ)) := by
    simpa using hv_tendsto.neg
  have hBlower (n : ℕ) : -vBound n ≤ bTail n := by
    calc
      -vBound n ≤ -|bTail n| := neg_le_neg (hBstep n)
      _ ≤ bTail n := neg_abs_le _
  have hBupper (n : ℕ) : bTail n ≤ vBound n :=
    le_trans (le_abs_self _) (hBstep n)
  have hBlimit : Tendsto bTail atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro x hx
      filter_upwards [hminus.eventually (Ioi_mem_nhds hx)] with n hn
      exact lt_of_lt_of_le hn (hBlower n)
    · intro x hx
      filter_upwards [hv_tendsto.eventually (Iio_mem_nhds hx)] with n hn
      exact lt_of_le_of_lt (hBupper n) hn

  exact ⟨A_limit, (by simpa [a] using hAlimit),
    (by simpa [bTail] using hBlimit)⟩

end PhiGenesis.SpectralGap

namespace PhiGenesis.SpectralGap

private theorem schurDerivative_finite_tail_bound
    (u a : ℕ → ℝ) (n m : ℕ)
    (hu_nonneg : ∀ k, 0 ≤ u k)
    (hu_contract : ∀ k, u (k + 1) ≤ (1 / 2 : ℝ) * u k)
    (ha_step : ∀ k,
      |a (k + 1) - a k| ≤ 4 * u k + 21 * (u k) ^ 2)
    (hnm : n ≤ m) :
    |a m - a n| ≤ 8 * u n + 42 * (u n) ^ 2 := by
  let v : ℕ → ℝ := fun k => u (n + k)
  let c : ℕ → ℝ := fun k => a (n + k)
  have hv_nonneg : ∀ k, 0 ≤ v k := by
    intro k
    exact hu_nonneg (n + k)
  have hv_contract : ∀ k, v (k + 1) ≤ (1 / 2 : ℝ) * v k := by
    intro k
    simpa [v, Nat.add_assoc] using hu_contract (n + k)
  have hc_step : ∀ k,
      |c (k + 1) - c k| ≤ 4 * v k + 21 * (v k) ^ 2 := by
    intro k
    simpa [c, v, Nat.add_assoc] using ha_step (n + k)
  have hfinite : ∀ N,
      |c N - c 0| ≤
        4 * (∑ k ∈ Finset.range N, v k) +
        21 * (∑ k ∈ Finset.range N, (v k) ^ 2) := by
    intro N
    induction N with
    | zero =>
        simp
    | succ N ih =>
        calc
          |c (N + 1) - c 0| =
              |(c N - c 0) + (c (N + 1) - c N)| := by
                congr 1 <;> ring
          _ ≤ |c N - c 0| + |c (N + 1) - c N| :=
            abs_add_le _ _
          _ ≤
              (4 * (∑ k ∈ Finset.range N, v k) +
                21 * (∑ k ∈ Finset.range N, (v k) ^ 2)) +
              (4 * v N + 21 * (v N) ^ 2) := by
                nlinarith [ih, hc_step N]
          _ =
              4 * (∑ k ∈ Finset.range (N + 1), v k) +
              21 * (∑ k ∈ Finset.range (N + 1), (v k) ^ 2) := by
                rw [Finset.sum_range_succ, Finset.sum_range_succ]
                ring
  have hsum :=
    sum_range_le_two_mul_initial_of_half_contraction
      v (m - n) hv_nonneg hv_contract
  have hsumSq :=
    sum_sq_le_two_mul_initial_sq_of_half_contraction
      v (m - n) hv_nonneg hv_contract
  have hcN : c (m - n) = a m := by
    dsimp [c]
    rw [Nat.add_sub_of_le hnm]
  have hc0 : c 0 = a n := by
    simp [c]
  calc
    |a m - a n| = |c (m - n) - c 0| := by rw [hcN, hc0]
    _ ≤
        4 * (∑ k ∈ Finset.range (m - n), v k) +
        21 * (∑ k ∈ Finset.range (m - n), (v k) ^ 2) :=
      hfinite (m - n)
    _ ≤ 4 * (2 * v 0) + 21 * (2 * (v 0) ^ 2) := by
      nlinarith [hsum, hsumSq]
    _ = 8 * u n + 42 * (u n) ^ 2 := by
      simp [v]
      ring

/-- Uniform Cauchy control of the diagonal derivative sequence
on the complete bootstrap parameter interval. -/
theorem schurDerivativeDiagonal_uniformCauchyOn :
    UniformCauchySeqOn
      (fun n lam => schurDerivativeDiagonal lam (3 + n))
      atTop
      (Set.Icc schurBootstrapLambdaLower schurBootstrapLambdaUpper) := by
  let s3 : ℝ × ℝ :=
    schurBoundaryTrajectory (0 : ℝ) (0, 0) 0
  let u : ℝ → ℕ → ℝ := fun lam n =>
    |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2|
  let a : ℝ → ℕ → ℝ := fun lam n =>
    schurDerivativeDiagonal lam (3 + n)

  let bound : ℕ → ℝ :=
    fun n => (1 / 2000 : ℝ) * (1 / 2 : ℝ) ^ n
  have hpow :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbound : Tendsto bound atTop (𝓝 (0 : ℝ)) := by
    simpa [bound] using (tendsto_const_nhds.mul hpow)
  have hdouble :
      Tendsto (fun n => bound n + bound n) atTop (𝓝 (0 : ℝ)) := by
    simpa using hbound.add hbound

  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (hdouble.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, ?_⟩
  intro m hm n hn lam hlam

  have hstart := schurBootstrap_levelThree_state_box lam hlam
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlamUpper : lam ≤ (131 / 100 : ℝ) :=
    le_trans hlam.2 hwindow.2.2.2

  have hcontract0 :=
    schurBoundaryTrajectory_coarse_offDiagonal_half_contract
      lam
      (schurBoundaryTrajectory lam (2 - lam, 1) 3).1
      (schurBoundaryTrajectory lam (2 - lam, 1) 3).2
      hstart.1 hstart.2.1 hstart.2.2
      hlamLower hlamUpper

  have hu_nonneg : ∀ k, 0 ≤ u lam k := by
    intro k
    exact abs_nonneg _
  have hu_contract : ∀ k, u lam (k + 1) ≤
      (1 / 2 : ℝ) * u lam k := by
    intro k
    simpa [u, schurBoundaryTrajectory_add, Nat.add_assoc] using
      hcontract0 k

  have hu0 : u lam 0 ≤ (1 / 20000 : ℝ) := by
    have hmag :
        |(schurBoundaryTrajectory lam (2 - lam, 1) 3).2| ≤
          (1 / 20000 : ℝ) := by
      rw [abs_le]
      exact ⟨hstart.2.1, by linarith [hstart.2.2]⟩
    simpa [u] using hmag

  have hu_pointwise :
      ∀ k, u lam k ≤ u lam 0 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        calc
          u lam (k + 1) ≤ (1 / 2 : ℝ) * u lam k :=
            hu_contract k
          _ ≤ (1 / 2 : ℝ) * (u lam 0 * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = u lam 0 * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]
            ring

  have hu_bound (k : ℕ) :
      u lam k ≤ (1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ k :=
    le_trans (hu_pointwise k)
      (mul_le_mul_of_nonneg_right hu0 (by positivity))

  have hUniform := schurDerivTrajectory_uniform_bounds lam hlam
  have hstep :
      ∀ k,
        |schurDerivativeDiagonal lam (3 + (k + 1)) -
            schurDerivativeDiagonal lam (3 + k)| ≤
          4 * u lam k + 21 * (u lam k) ^ 2 := by
    intro k
    have hfac : schurDerivativeFactorsAt lam (3 + k) := by
      simpa [schurDerivativeFactorsAt] using
        schurDerivativeFactors_bootstrap_tail lam hlam k
    have hs := schurDerivTrajectory_step_increment_bounds
      lam hlam (3 + k)
      (hUniform.1 (3 + k)) (hUniform.2 (3 + k)) hfac
    simpa [u, Nat.add_assoc] using hs.1

  have hAstep :
      ∀ k, |a lam (k + 1) - a lam k| ≤
        4 * u lam k + 21 * (u lam k) ^ 2 := by
    intro k
    simpa [a, Nat.add_assoc] using hstep k

  have htail :=
    schurDerivative_finite_tail_bound
      (u lam) (a lam) N m
      hu_nonneg hu_contract hAstep hm

  have hq0 : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  have hq1 : (1 / 2 : ℝ) ^ N ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)

  have huN : u lam N ≤
      (1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ N :=
    hu_bound N
  have huNsq :
      (u lam N) ^ 2 ≤
        ((1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ N) ^ 2 := by
    have hp := mul_nonneg
      (sub_nonneg.mpr huN)
      (add_nonneg (hu_nonneg N)
        (by positivity : (0 : ℝ) ≤
          (1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ N))
    nlinarith [hp]
  have hsmall :
      8 * u lam N + 42 * (u lam N) ^ 2 ≤ bound N := by
    dsimp [bound]
    have hqmul := mul_nonneg hq0 (sub_nonneg.mpr hq1)
    nlinarith [huN, huNsq, hqmul]

  have hdistToBase (k : ℕ) (hk : N ≤ k) :
      dist (a lam k) (a lam N) ≤ bound N := by
    have htailK :=
      schurDerivative_finite_tail_bound
        (u lam) (a lam) N k
        hu_nonneg hu_contract hAstep hk
    calc
      dist (a lam k) (a lam N) = |a lam k - a lam N| := by
        rw [Real.dist_eq]
      _ ≤ 8 * u lam N + 42 * (u lam N) ^ 2 := htailK
      _ ≤ bound N := hsmall

  have hmBound := hdistToBase m hm
  have hnBound := hdistToBase n hn
  have hnBound' :
      dist (a lam N) (a lam n) ≤ bound N := by
    simpa only [dist_comm] using hnBound

  calc
    dist (a lam m) (a lam n) ≤
        dist (a lam m) (a lam N) +
          dist (a lam N) (a lam n) :=
      dist_triangle _ _ _
    _ ≤ bound N + bound N :=
      add_le_add hmBound hnBound'
    _ < ε := hN

end PhiGenesis.SpectralGap

namespace PhiGenesis.SpectralGap

/-- The pointwise limit of the diagonal parameter derivatives on the
bootstrap interval; it is set to zero outside that interval. -/
noncomputable def schurDerivativeDiagonal_limit (lam : ℝ) : ℝ := by
  classical
  exact if hlam :
      lam ∈ Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper then
    Classical.choose (schurDerivativeTail_limits lam hlam)
  else 0

/-- Pointwise convergence of the diagonal parameter derivatives
to their selected limit. -/
theorem schurDerivativeDiagonal_tendsto_limit
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    Tendsto
      (fun n : ℕ => schurDerivativeDiagonal lam (3 + n))
      atTop
      (𝓝 (schurDerivativeDiagonal_limit lam)) := by
  classical
  have hlim :=
    Classical.choose_spec (schurDerivativeTail_limits lam hlam)
  simpa [schurDerivativeDiagonal_limit, hlam] using hlim.1

/-- Uniform convergence of the diagonal parameter derivatives on
the full bootstrap interval. -/
theorem schurDerivativeDiagonal_tendstoUniformlyOn_limit :
    TendstoUniformlyOn
      (fun n lam => schurDerivativeDiagonal lam (3 + n))
      (fun lam => schurDerivativeDiagonal_limit lam)
      atTop
      (Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper) :=
  schurDerivativeDiagonal_uniformCauchyOn.tendstoUniformlyOn_of_tendsto
    (fun lam hlam => schurDerivativeDiagonal_tendsto_limit lam hlam)

end PhiGenesis.SpectralGap

namespace PhiGenesis.SpectralGap

/-- Uniform geometric decay of the off-diagonal Schur state
on the full bootstrap interval. -/
theorem schurDerivative_state_offDiagonal_geometric_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2| ≤
      (1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ n := by
  let s3 : ℝ × ℝ :=
    schurBoundaryTrajectory lam (2 - lam, 1) 3
  let u : ℕ → ℝ := fun k =>
    |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + k)).2|

  have hstart := schurBootstrap_levelThree_state_box lam hlam
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlamUpper : lam ≤ (131 / 100 : ℝ) :=
    le_trans hlam.2 hwindow.2.2.2

  have hcontract0 :=
    schurBoundaryTrajectory_coarse_offDiagonal_half_contract
      lam s3.1 s3.2 hstart.1 hstart.2.1 hstart.2.2
      hlamLower hlamUpper

  have hu_nonneg : ∀ k, 0 ≤ u k := by
    intro k
    exact abs_nonneg _
  have hu_contract : ∀ k, u (k + 1) ≤
      (1 / 2 : ℝ) * u k := by
    intro k
    have h := hcontract0 k
    simpa [u, s3, schurBoundaryTrajectory_add, Nat.add_assoc] using h

  have hu0 : u 0 ≤ (1 / 20000 : ℝ) := by
    have hmag :
        |(schurBoundaryTrajectory lam (2 - lam, 1) 3).2| ≤
          (1 / 20000 : ℝ) := by
      rw [abs_le]
      exact ⟨hstart.2.1, by linarith [hstart.2.2]⟩
    simpa [u] using hmag

  have hu_pointwise :
      ∀ k, u k ≤ u 0 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        calc
          u (k + 1) ≤ (1 / 2 : ℝ) * u k :=
            hu_contract k
          _ ≤ (1 / 2 : ℝ) * (u 0 * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = u 0 * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]
            ring

  calc
    |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2| = u n := by
      simp [u]
    _ ≤ u 0 * (1 / 2 : ℝ) ^ n := hu_pointwise n
    _ ≤ (1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hu0 (by positivity)

/-- The off-diagonal parameter derivative has a uniform geometric
tail bound, one Schur step after the state estimate. -/
theorem schurDerivativeOffDiagonal_tail_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    |schurDerivativeOffDiagonal lam (3 + (n + 1))| ≤
      (1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ n := by
  let u : ℕ → ℝ := fun k =>
    |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + k)).2|
  let b : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2

  have hUniform := schurDerivTrajectory_uniform_bounds lam hlam
  have hfac : schurDerivativeFactorsAt lam (3 + n) := by
    simpa [schurDerivativeFactorsAt] using
      schurDerivativeFactors_bootstrap_tail lam hlam n
  have hstep := schurDerivTrajectory_step_increment_bounds
    lam hlam (3 + n)
    (hUniform.1 (3 + n)) (hUniform.2 (3 + n)) hfac

  have hbu : |b| = u n := by
    simp [b, u]
  have huBound :
      u n ≤ (1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ n := by
    simpa [u] using
      schurDerivative_state_offDiagonal_geometric_bound lam hlam n
  have hbsq : b ^ 2 = (u n) ^ 2 := by
    calc
      b ^ 2 = |b ^ 2| := by
        rw [abs_of_nonneg (sq_nonneg b)]
      _ = |b| ^ 2 := by rw [abs_pow]
      _ = (u n) ^ 2 := by rw [hbu]

  have hq0 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hq1 : (1 / 2 : ℝ) ^ n ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hqmul := mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have huNonneg : 0 ≤ u n := abs_nonneg _
  have huSqBound :
      (u n) ^ 2 ≤
        ((1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ n) ^ 2 := by
    have hp := mul_nonneg
      (sub_nonneg.mpr huBound)
      (add_nonneg huNonneg
        (by positivity : (0 : ℝ) ≤
          (1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ n))
    nlinarith [hp]

  have hsmall :
      2 * u n + 21 * (u n) ^ 2 ≤
        (1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ n := by
    nlinarith [huBound, huSqBound, hqmul]

  calc
    |schurDerivativeOffDiagonal lam (3 + (n + 1))| ≤
        2 * |b| + 21 * b ^ 2 := by
          simpa [schurDerivativeOffDiagonal, Nat.add_assoc, b] using hstep.2
    _ = 2 * u n + 21 * (u n) ^ 2 := by rw [hbu, hbsq]
    _ ≤ (1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ n := hsmall

/-- The diagonal derivative sequence remains uniformly convergent
after shifting its index to the finite A1 characteristic level. -/
theorem schurDerivativeDiagonal_levelSix_tendstoUniformlyOn :
    TendstoUniformlyOn
      (fun n lam => schurDerivativeDiagonal lam (6 + n))
      schurDerivativeDiagonal_limit
      atTop
      (Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hshift : Tendsto (fun n : ℕ => n + 3) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  filter_upwards
    [hshift.eventually
      (Metric.tendstoUniformlyOn_iff.mp
        schurDerivativeDiagonal_tendstoUniformlyOn_limit ε hε)]
    with n hn lam hlam
  have h := hn lam hlam
  have hindex : 3 + (n + 3) = 6 + n := by omega
  simpa [hindex] using h

/-- The off-diagonal derivative tends uniformly to zero at
the finite A1 characteristic levels. -/
theorem schurDerivativeOffDiagonal_levelSix_tendstoUniformlyOn :
    TendstoUniformlyOn
      (fun n lam => schurDerivativeOffDiagonal lam (6 + n))
      (fun _ => (0 : ℝ))
      atTop
      (Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper) := by
  let bound : ℕ → ℝ :=
    fun n => (1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (n + 2)

  have hpow :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

  have hshift :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2))
        atTop (𝓝 (0 : ℝ)) := by
    have hconst :
        Tendsto (fun _ : ℕ => (1 / 2 : ℝ) ^ 2)
          atTop (𝓝 ((1 / 2 : ℝ) ^ 2)) :=
      tendsto_const_nhds
    have hmul := hpow.mul hconst
    have hproduct :
        Tendsto
          (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ 2)
          atTop (𝓝 (0 : ℝ)) := by
      simpa using hmul
    simpa only [pow_add] using hproduct

  have hbound : Tendsto bound atTop (𝓝 (0 : ℝ)) := by
    simpa [bound] using (tendsto_const_nhds.mul hshift)

  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hbound.eventually (gt_mem_nhds hε)] with n hn lam hlam
  have hB := schurDerivativeOffDiagonal_tail_bound lam hlam (n + 2)
  have hindex : 3 + ((n + 2) + 1) = 6 + n := by omega
  rw [hindex] at hB
  rw [dist_zero_left, Real.norm_eq_abs]
  exact lt_of_le_of_lt hB hn

/-- The derivatives of the finite A1 characteristics converge uniformly
to the limiting diagonal derivative. -/
theorem schurBootstrapA1AtLevel_derivative_tendstoUniformlyOn :
    TendstoUniformlyOn
      (fun n lam =>
        schurDerivativeDiagonal lam (6 + n) +
          2 * schurDerivativeOffDiagonal lam (6 + n))
      schurDerivativeDiagonal_limit
      atTop
      (Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper) := by
  have hA := schurDerivativeDiagonal_levelSix_tendstoUniformlyOn
  have hB := schurDerivativeOffDiagonal_levelSix_tendstoUniformlyOn

  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hεA : 0 < ε / 2 := by positivity
  have hεB : 0 < ε / 4 := by positivity

  have hAevent :=
    Metric.tendstoUniformlyOn_iff.mp hA (ε / 2) hεA
  have hBevent :=
    Metric.tendstoUniformlyOn_iff.mp hB (ε / 4) hεB

  filter_upwards [hAevent, hBevent] with n hnA hnB lam hlam
  have hA' := hnA lam hlam
  have hB' := hnB lam hlam

  have hAabs :
      |schurDerivativeDiagonal_limit lam -
        schurDerivativeDiagonal lam (6 + n)| < ε / 2 := by
    simpa only [Real.dist_eq] using hA'

  have hBabs :
      |schurDerivativeOffDiagonal lam (6 + n)| < ε / 4 := by
    simpa [Real.dist_eq] using hB'

  calc
    dist (schurDerivativeDiagonal_limit lam)
        (schurDerivativeDiagonal lam (6 + n) +
          2 * schurDerivativeOffDiagonal lam (6 + n)) =
        |schurDerivativeDiagonal_limit lam -
          (schurDerivativeDiagonal lam (6 + n) +
            2 * schurDerivativeOffDiagonal lam (6 + n))| := by
              rw [Real.dist_eq]
    _ = |(schurDerivativeDiagonal_limit lam -
          schurDerivativeDiagonal lam (6 + n)) +
          (-2 * schurDerivativeOffDiagonal lam (6 + n))| := by
            congr 1 <;> ring
    _ ≤
        |schurDerivativeDiagonal_limit lam -
          schurDerivativeDiagonal lam (6 + n)| +
        |-2 * schurDerivativeOffDiagonal lam (6 + n)| :=
          abs_add_le _ _
    _ = |schurDerivativeDiagonal_limit lam -
          schurDerivativeDiagonal lam (6 + n)| +
        2 * |schurDerivativeOffDiagonal lam (6 + n)| := by
          rw [abs_mul]
          norm_num
    _ < ε := by
          nlinarith [hAabs, hBabs]

/-- The finite A1 characteristic has the exact derivative prescribed
by the differentiated Schur trajectory. -/
private theorem schurBootstrapA1AtLevel_hasDerivAt
    (n : ℕ) (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    HasDerivAt
      (fun x => schurBootstrapA1AtLevel x n)
      (schurDerivativeDiagonal lam (6 + n) +
        2 * schurDerivativeOffDiagonal lam (6 + n))
      lam := by
  have hdiff := schurBootstrapA1AtLevel_differentiableAt n lam hlam
  have hcoords :=
    schurBoundaryTrajectory_hasDerivAt_bootstrap lam hlam (6 + n)
  have hsum := hcoords.1.add (hcoords.2.const_mul 2)

  have hfun :
      (fun x : ℝ =>
        (schurBoundaryTrajectory x (2 - x, 1) (6 + n)).1 +
          2 * (schurBoundaryTrajectory x (2 - x, 1) (6 + n)).2) =
      (fun x : ℝ =>
        (schurBoundaryTrajectory x (2 - x, 1) (6 + n)).1) +
      (fun x : ℝ =>
        2 * (schurBoundaryTrajectory x (2 - x, 1) (6 + n)).2) := by
    rfl

  have hsum' :
      HasDerivAt
        (fun x : ℝ =>
          (schurBoundaryTrajectory x (2 - x, 1) (6 + n)).1 +
            2 * (schurBoundaryTrajectory x (2 - x, 1) (6 + n)).2)
        ((schurDerivTrajectory lam (6 + n)).1 +
          2 * (schurDerivTrajectory lam (6 + n)).2)
        lam := by
    rw [hfun]
    exact hsum

  have hderiv :
      deriv (fun x => schurBootstrapA1AtLevel x n) lam =
        schurDerivativeDiagonal lam (6 + n) +
          2 * schurDerivativeOffDiagonal lam (6 + n) := by
    have h := hsum'.deriv
    simpa [schurBootstrapA1AtLevel,
      schurDerivativeDiagonal, schurDerivativeOffDiagonal] using h

  exact hdiff.hasDerivAt.congr_deriv hderiv

/-- On the open bootstrap interval, the derivative of the limiting
A1 characteristic is the uniform limit of the diagonal Schur derivatives. -/
theorem schurBootstrapA1AtLevel_limit_hasDerivAt
    (lam : ℝ)
    (hlam : lam ∈ Set.Ioo schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    HasDerivAt
      schurBootstrapA1AtLevel_limit
      (schurDerivativeDiagonal_limit lam)
      lam := by
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    (schurBootstrapA1AtLevel_derivative_tendstoUniformlyOn.mono
      Set.Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall fun n x hx =>
      schurBootstrapA1AtLevel_hasDerivAt n x
        (Set.mem_of_mem_of_subset hx Set.Ioo_subset_Icc_self))
    (fun x hx =>
      schurBootstrapA1AtLevel_tendsto_limit x
        (Set.mem_of_mem_of_subset hx Set.Ioo_subset_Icc_self))
    hlam

end PhiGenesis.SpectralGap

namespace PhiGenesis.SpectralGap

private theorem schurQuotientParameterDerivative_continuousAt
    (num num' den den' : ℝ → ℝ) (x : ℝ)
    (hnum : ContinuousAt num x)
    (hnum' : ContinuousAt num' x)
    (hden : ContinuousAt den x)
    (hden' : ContinuousAt den' x)
    (hden0 : den x ≠ 0) :
    ContinuousAt
      (fun y => schurQuotientParameterDerivative
        (num y) (num' y) (den y) (den' y)) x := by
  have htop : ContinuousAt
      (fun y => num' y * den y - num y * den' y) x :=
    (hnum'.mul hden).sub (hnum.mul hden')
  have hdenSq : ContinuousAt (fun y => (den y) ^ 2) x :=
    hden.pow 2
  change ContinuousAt
    ((fun y : ℝ => num' y * den y - num y * den' y) /
      (fun y : ℝ => (den y) ^ 2)) x
  exact htop.div hdenSq (pow_ne_zero 2 hden0)

private theorem schurNextDiagonalParameterDerivative_continuousAt
    (b c dA dB dC : ℝ → ℝ) (x : ℝ)
    (hb : ContinuousAt b x)
    (hc : ContinuousAt c x)
    (hdA : ContinuousAt dA x)
    (hdB : ContinuousAt dB x)
    (hdC : ContinuousAt dC x)
    (hc0 : c x ≠ 0)
    (hc3 : c x + 3 * b x ≠ 0) :
    ContinuousAt
      (fun y => schurNextDiagonalParameterDerivative
        (b y) (c y) (dA y) (dB y) (dC y)) x := by
  let num : ℝ → ℝ := fun y => 2 * (b y) ^ 2 * (c y + b y)
  let num' : ℝ → ℝ := fun y =>
    2 * (2 * b y * dB y) * (c y + b y) +
      2 * (b y) ^ 2 * (dC y + dB y)
  let den : ℝ → ℝ := fun y => c y * (c y + 3 * b y)
  let den' : ℝ → ℝ := fun y =>
    dC y * (c y + 3 * b y) +
      c y * (dC y + 3 * dB y)

  have hnum : ContinuousAt num x := by
    dsimp [num]
    exact (continuousAt_const.mul (hb.pow 2)).mul (hc.add hb)
  have htwoBB :
      ContinuousAt (fun y => 2 * b y * dB y) x :=
    (continuousAt_const.mul hb).mul hdB
  have hnum' : ContinuousAt num' x := by
    dsimp [num']
    exact
      ((continuousAt_const.mul htwoBB).mul (hc.add hb)).add
        ((continuousAt_const.mul (hb.pow 2)).mul (hdC.add hdB))
  have hden : ContinuousAt den x := by
    dsimp [den]
    exact hc.mul (hc.add (continuousAt_const.mul hb))
  have hden' : ContinuousAt den' x := by
    dsimp [den']
    exact
      (hdC.mul (hc.add (continuousAt_const.mul hb))).add
        (hc.mul (hdC.add (continuousAt_const.mul hdB)))
  have hden0 : den x ≠ 0 := by
    dsimp [den]
    exact mul_ne_zero hc0 hc3
  have hquotient :=
    schurQuotientParameterDerivative_continuousAt
      num num' den den' x hnum hnum' hden hden' hden0
  change ContinuousAt
    (dA - (fun y =>
      schurQuotientParameterDerivative
        (num y) (num' y) (den y) (den' y))) x
  exact hdA.sub hquotient

private theorem schurNextOffDiagonalParameterDerivative_continuousAt
    (b c dB dC : ℝ → ℝ) (x : ℝ)
    (hb : ContinuousAt b x)
    (hc : ContinuousAt c x)
    (hdB : ContinuousAt dB x)
    (hdC : ContinuousAt dC x)
    (hc0 : c x ≠ 0)
    (hc3 : c x + 3 * b x ≠ 0) :
    ContinuousAt
      (fun y => schurNextOffDiagonalParameterDerivative
        (b y) (c y) (dB y) (dC y)) x := by
  let num : ℝ → ℝ := fun y => -(b y) ^ 2 * (c y - b y)
  let num' : ℝ → ℝ := fun y =>
    -(2 * b y * dB y) * (c y - b y) -
      (b y) ^ 2 * (dC y - dB y)
  let den : ℝ → ℝ := fun y => c y * (c y + 3 * b y)
  let den' : ℝ → ℝ := fun y =>
    dC y * (c y + 3 * b y) +
      c y * (dC y + 3 * dB y)

  have hnum : ContinuousAt num x := by
    dsimp [num]
    exact (hb.pow 2).neg.mul (hc.sub hb)
  have htwoBB :
      ContinuousAt (fun y => 2 * b y * dB y) x :=
    (continuousAt_const.mul hb).mul hdB
  have hnum' : ContinuousAt num' x := by
    dsimp [num']
    exact
      htwoBB.neg.mul (hc.sub hb) |>.sub
        ((hb.pow 2).mul (hdC.sub hdB))
  have hden : ContinuousAt den x := by
    dsimp [den]
    exact hc.mul (hc.add (continuousAt_const.mul hb))
  have hden' : ContinuousAt den' x := by
    dsimp [den']
    exact
      (hdC.mul (hc.add (continuousAt_const.mul hb))).add
        (hc.mul (hdC.add (continuousAt_const.mul hdB)))
  have hden0 : den x ≠ 0 := by
    dsimp [den]
    exact mul_ne_zero hc0 hc3
  have hquotient :=
    schurQuotientParameterDerivative_continuousAt
      num num' den den' x hnum hnum' hden hden' hden0
  simpa [schurNextOffDiagonalParameterDerivative, num, num', den, den']
    using hquotient

/-- The differentiated Schur trajectory is continuous at every
parameter where all preceding pivot denominators are nonzero. -/
theorem schurDerivTrajectory_pair_continuousAt_of_nonzero_pivots
    (lambda₀ : ℝ) :
    ∀ n : ℕ,
      (∀ k, k < n →
        schurMidpointPivot
          (schurBoundaryTrajectory lambda₀ (2 - lambda₀, 1) k).1
          (schurBoundaryTrajectory lambda₀ (2 - lambda₀, 1) k).2
          lambda₀ ≠ 0 ∧
        schurMidpointPivot
          (schurBoundaryTrajectory lambda₀ (2 - lambda₀, 1) k).1
          (schurBoundaryTrajectory lambda₀ (2 - lambda₀, 1) k).2
          lambda₀ +
          3 * (schurBoundaryTrajectory lambda₀
            (2 - lambda₀, 1) k).2 ≠ 0) →
      ContinuousAt
        (fun y => (schurDerivTrajectory y n).1) lambda₀ ∧
      ContinuousAt
        (fun y => (schurDerivTrajectory y n).2) lambda₀ := by
  intro n
  induction n with
  | zero =>
      intro _
      constructor
      · change ContinuousAt (fun _ : ℝ => (-1 : ℝ)) lambda₀
        exact continuousAt_const
      · change ContinuousAt (fun _ : ℝ => (0 : ℝ)) lambda₀
        exact continuousAt_const
  | succ n ih =>
      intro hprefix
      have hstate :=
        schurBoundaryTrajectory_pair_continuousAt_of_nonzero_pivots
          lambda₀ n (by
            intro k hk
            exact hprefix k (by omega))
      have hprev := ih (by
        intro k hk
        exact hprefix k (by omega))

      let af : ℝ → ℝ := fun y =>
        (schurBoundaryTrajectory y (2 - y, 1) n).1
      let bf : ℝ → ℝ := fun y =>
        (schurBoundaryTrajectory y (2 - y, 1) n).2
      let cf : ℝ → ℝ := fun y =>
        schurMidpointPivot (af y) (bf y) y
      let dA : ℝ → ℝ := fun y => (schurDerivTrajectory y n).1
      let dB : ℝ → ℝ := fun y => (schurDerivTrajectory y n).2
      let dC : ℝ → ℝ := fun y => 2 * dA y + 1 - dB y

      have haf : ContinuousAt af lambda₀ := by
        simpa [af] using hstate.1
      have hbf : ContinuousAt bf lambda₀ := by
        simpa [bf] using hstate.2
      have hdA : ContinuousAt dA lambda₀ := by
        simpa [dA] using hprev.1
      have hdB : ContinuousAt dB lambda₀ := by
        simpa [dB] using hprev.2
      have hcf : ContinuousAt cf lambda₀ := by
        dsimp [cf, schurMidpointPivot]
        exact ((continuousAt_const.mul haf).add continuousAt_id).sub hbf
      have hdC : ContinuousAt dC lambda₀ := by
        dsimp [dC]
        exact
          ((continuousAt_const.mul hdA).add continuousAt_const).sub hdB

      have hc0 : cf lambda₀ ≠ 0 := by
        simpa [cf, af, bf] using (hprefix n (by omega)).1
      have hc3 : cf lambda₀ + 3 * bf lambda₀ ≠ 0 := by
        simpa [cf, af, bf] using (hprefix n (by omega)).2

      have hnextA :=
        schurNextDiagonalParameterDerivative_continuousAt
          bf cf dA dB dC lambda₀ hbf hcf hdA hdB hdC hc0 hc3
      have hnextB :=
        schurNextOffDiagonalParameterDerivative_continuousAt
          bf cf dB dC lambda₀ hbf hcf hdB hdC hc0 hc3

      constructor
      · simpa [schurDerivTrajectory, af, bf, cf, dA, dB, dC]
          using hnextA
      · simpa [schurDerivTrajectory, af, bf, cf, dA, dB, dC]
          using hnextB

/-- Every finite derivative pair is continuous at every point of the
bootstrap interval. -/
theorem schurDerivTrajectory_pair_continuousAt_bootstrap
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    ContinuousAt
        (fun y => (schurDerivTrajectory y n).1) lam ∧
      ContinuousAt
        (fun y => (schurDerivTrajectory y n).2) lam :=
  schurDerivTrajectory_pair_continuousAt_of_nonzero_pivots lam n
    (fun k _ => by
      rcases schurBootstrap_all_pivots_pos lam hlam k with
        ⟨hc, hc3⟩
      exact ⟨hc.ne', hc3.ne'⟩)

/-- The derivative of every finite-level A1 characteristic is continuous
on the bootstrap interval. -/
theorem schurBootstrapA1AtLevel_derivative_continuousAt
    (n : ℕ) (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    ContinuousAt
      (fun y =>
        schurDerivativeDiagonal y (6 + n) +
          2 * schurDerivativeOffDiagonal y (6 + n)) lam := by
  have h :=
    schurDerivTrajectory_pair_continuousAt_bootstrap lam hlam (6 + n)
  change ContinuousAt
    ((fun y : ℝ => (schurDerivTrajectory y (6 + n)).1) +
      2 * (fun y : ℝ => (schurDerivTrajectory y (6 + n)).2)) lam
  exact h.1.add (continuousAt_const.mul h.2)

end PhiGenesis.SpectralGap

namespace PhiGenesis.SpectralGap

/-- The off-diagonal Schur coefficient is strictly negative at every
positive level throughout the bootstrap parameter interval. -/
theorem schurBootstrap_offDiagonal_negative
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    ∀ n, 1 ≤ n →
      (schurBoundaryTrajectory lam (2 - lam, 1) n).2 < 0 := by
  intro n
  induction n with
  | zero =>
      intro hn
      omega
  | succ n ih =>
      intro hn
      by_cases hn0 : n = 0
      · subst n
        have hlevelOne := schurBootstrap_levelOne_state_box lam hlam
        exact lt_of_le_of_lt hlevelOne.2.2 (by norm_num)
      · have hprev := ih (by omega)
        let b : ℝ :=
          (schurBoundaryTrajectory lam (2 - lam, 1) n).2
        let c : ℝ :=
          schurMidpointPivot
            (schurBoundaryTrajectory lam (2 - lam, 1) n).1 b lam
        have hpiv := schurBootstrap_all_pivots_pos lam hlam n
        have hcb : 0 < c - b := by
          dsimp [b, c]
          linarith [hpiv.1, hprev]
        have hden : 0 < c * (c + 3 * b) := by
          apply mul_pos
          · exact hpiv.1
          · simpa [b, c] using hpiv.2
        have hbne : b ≠ 0 := ne_of_lt (by simpa [b] using hprev)
        have hnum : 0 < b ^ 2 * (c - b) :=
          mul_pos (sq_pos_of_ne_zero hbne) hcb
        have hstep :
            (schurBoundaryTrajectory lam (2 - lam, 1) (n + 1)).2 =
              schurNextOffDiagonal b c := by
          rfl
        rw [hstep]
        unfold schurNextOffDiagonal
        calc
          -b ^ 2 * (c - b) / (c * (c + 3 * b)) =
              -((b ^ 2 * (c - b)) / (c * (c + 3 * b))) := by ring
          _ < 0 := neg_neg_of_pos (div_pos hnum hden)

/-- At a finite-level A1 root, the next Schur characteristic is
strictly positive at the old parameter. -/
theorem schurBootstrapA1AtLevel_next_value_pos_of_root
    (n : ℕ) (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (hroot : schurBootstrapA1AtLevel lam n = 0) :
    0 < schurBootstrapA1AtLevel lam (n + 1) := by
  let a : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (6 + n)).1
  let b : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (6 + n)).2
  let c : ℝ := schurMidpointPivot a b lam
  have hA1 : a + 2 * b = 0 := by
    simpa [schurBootstrapA1AtLevel, a, b] using hroot
  have hb : b < 0 := by
    dsimp [b]
    exact schurBootstrap_offDiagonal_negative lam hlam (6 + n) (by omega)
  have hpiv := schurBootstrap_all_pivots_pos lam hlam (6 + n)
  have hc : 0 < c := by
    simpa [c, a, b] using hpiv.1
  have hc3 : 0 < c + 3 * b := by
    simpa [c, a, b] using hpiv.2
  have hc5 : c + 5 * b = lam := by
    dsimp [c, schurMidpointPivot]
    linarith [hA1]
  have hstep :
      schurBoundaryTrajectory lam (2 - lam, 1) ((6 + n) + 1) =
        (schurNextDiagonal a b c, schurNextOffDiagonal b c) := by
    rw [schurBoundaryTrajectory_add lam (2 - lam, 1) (6 + n) 1]
    simp [schurBoundaryTrajectory, schurBoundaryStateStep, a, b, c]
  have hnext :
      schurBootstrapA1AtLevel lam (n + 1) =
        schurNextDiagonal a b c + 2 * schurNextOffDiagonal b c := by
    unfold schurBootstrapA1AtLevel
    rw [show 6 + (n + 1) = (6 + n) + 1 by omega, hstep]
  have hformula :=
    schurNextA1_at_old_root a b c hA1 (ne_of_gt hc) (ne_of_gt hc3)
  rw [hnext, hformula]
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlampos : 0 < lam :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1309 / 1000)
      hlamLower
  have hleft : 0 < -2 * b := by nlinarith
  have hnum : 0 < (-2 * b) * (c + 5 * b) :=
    mul_pos hleft (by linarith [hc5, hlampos])
  exact div_pos hnum hc3

/-- Every selected root step moves strictly to the right. -/
theorem schurBootstrapA1AtLevel_rootStep_strict
    (n : ℕ) (root : schurBootstrapA1RootAtLevel n) :
    root.1 < (schurBootstrapA1AtLevel_rootStep n root).1 := by
  have hge := schurBootstrapA1AtLevel_rootStep_ge n root
  have hpos :=
    schurBootstrapA1AtLevel_next_value_pos_of_root
      n root.1 root.property.1 root.property.2
  have hzero :=
    (schurBootstrapA1AtLevel_rootStep n root).property.2
  have hne :
      root.1 ≠ (schurBootstrapA1AtLevel_rootStep n root).1 := by
    intro heq
    rw [← heq] at hzero
    exact (ne_of_gt hpos) hzero
  exact lt_of_le_of_ne hge hne

/-- The coherent finite-level root sequence is strictly increasing. -/
theorem schurBootstrapA1AtLevel_rootSequence_strictMono :
    StrictMono
      (fun n : ℕ =>
        (schurBootstrapA1AtLevel_rootSequence n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change
    (schurBootstrapA1AtLevel_rootSequence n).1 <
      (schurBootstrapA1AtLevel_rootStep n
        (schurBootstrapA1AtLevel_rootSequence n)).1
  exact schurBootstrapA1AtLevel_rootStep_strict n
    (schurBootstrapA1AtLevel_rootSequence n)

end PhiGenesis.SpectralGap

namespace PhiGenesis.SpectralGap

/-- The limiting diagonal derivative is uniformly separated from zero:
the finite prefix controls the first three levels, and the geometric
Schur tail contributes less than 1/1000. -/
theorem schurDerivativeDiagonal_limit_lt_neg_half
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    schurDerivativeDiagonal_limit lam < -(1 / 2 : ℝ) := by
  let b1 : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) 1).2
  let b2 : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) 2).2

  have hprefix := schurDerivTrajectory_prefix_bounds lam hlam
  have hlevelOne := schurDerivTrajectory_levelOne_bounds lam hlam
  have hstate1 := schurBootstrap_levelOne_state_box lam hlam
  have hstate2 := schurBootstrap_levelTwo_state_box lam hlam

  have hA1upper :
      schurDerivativeDiagonal lam 1 ≤ -(32 / 25 : ℝ) := by
    simpa [schurDerivativeDiagonal] using hlevelOne.2.1

  have hb1lower : -(9 / 100 : ℝ) ≤ b1 := by
    have h : -(8710298126456400450881962728061450813934618792872 /
        10 ^ 50 : ℝ) ≤ b1 := by
      simpa [b1] using hstate1.2.1
    linarith
  have hb1upper : b1 ≤ (9 / 100 : ℝ) := by
    have h : b1 ≤ -(8710298126456400450881962728061450802735668500291 /
        10 ^ 50 : ℝ) := by
      simpa [b1] using hstate1.2.2
    linarith
  have hb1abs : |b1| ≤ (9 / 100 : ℝ) :=
    abs_le.mpr ⟨hb1lower, hb1upper⟩

  have hb2lower : -(7 / 1000 : ℝ) ≤ b2 := by
    simpa [b2] using hstate2.2.1
  have hb2upper : b2 ≤ 0 := by
    simpa [b2] using hstate2.2.2
  have hb2abs : |b2| ≤ (7 / 1000 : ℝ) :=
    abs_le.mpr ⟨hb2lower, le_trans hb2upper (by norm_num)⟩

  have hb1sq : b1 ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by
    have hleft : 0 ≤ (9 / 100 : ℝ) - b1 :=
      sub_nonneg.mpr hb1upper
    have hright : 0 ≤ (9 / 100 : ℝ) + b1 := by
      linarith [hb1lower]
    have hprod := mul_nonneg hleft hright
    nlinarith [hprod]

  have hb2sq : b2 ^ 2 ≤ (7 / 1000 : ℝ) ^ 2 := by
    have hleft : 0 ≤ (7 / 1000 : ℝ) - b2 := by
      linarith [hb2upper]
    have hright : 0 ≤ (7 / 1000 : ℝ) + b2 := by
      linarith [hb2lower]
    have hprod := mul_nonneg hleft hright
    nlinarith [hprod]

  have hfac1 : schurDerivativeFactorsAt lam 1 := by
    simpa [schurDerivativeFactorsAt] using
      schurDerivativeFactors_levelOne lam hlam
  have hfac2 : schurDerivativeFactorsAt lam 2 := by
    simpa [schurDerivativeFactorsAt] using
      schurDerivativeFactors_levelTwo lam hlam

  have hstep1 :=
    schurDerivTrajectory_step_increment_bounds lam hlam 1
      (le_trans hprefix.1 (by norm_num : (4 / 3 : ℝ) ≤ 2))
      (le_trans hprefix.2.1 (by norm_num : (1 / 10 : ℝ) ≤ 1))
      hfac1
  have hstep2 :=
    schurDerivTrajectory_step_increment_bounds lam hlam 2
      (le_trans hprefix.2.2.1
        (by norm_num : (187 / 100 : ℝ) ≤ 2))
      hprefix.2.2.2.1
      hfac2

  have hinc1 :
      4 * |b1| + 21 * b1 ^ 2 ≤ (5301 / 10000 : ℝ) := by
    nlinarith [hb1abs, hb1sq]
  have hinc2 :
      4 * |b2| + 21 * b2 ^ 2 ≤ (29029 / 1000000 : ℝ) := by
    nlinarith [hb2abs, hb2sq]

  have hA21 :
      schurDerivativeDiagonal lam 2 -
        schurDerivativeDiagonal lam 1 ≤ (5301 / 10000 : ℝ) := by
    have h := hstep1.1
    simpa [b1, schurDerivativeDiagonal] using
      le_trans (le_abs_self _) (le_trans h hinc1)

  have hA32 :
      schurDerivativeDiagonal lam 3 -
        schurDerivativeDiagonal lam 2 ≤
          (29029 / 1000000 : ℝ) := by
    have h := hstep2.1
    simpa [b2, schurDerivativeDiagonal] using
      le_trans (le_abs_self _) (le_trans h hinc2)

  have hA3upper :
      schurDerivativeDiagonal lam 3 ≤ -(7 / 10 : ℝ) := by
    linarith

  let s3 : ℝ × ℝ :=
    schurBoundaryTrajectory lam (2 - lam, 1) 3
  let u : ℕ → ℝ := fun n =>
    |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2|
  let a : ℕ → ℝ :=
    fun n => schurDerivativeDiagonal lam (3 + n)

  have hstart := schurBootstrap_levelThree_state_box lam hlam
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlamUpper : lam ≤ (131 / 100 : ℝ) :=
    le_trans hlam.2 hwindow.2.2.2

  have hcontract0 :=
    schurBoundaryTrajectory_coarse_offDiagonal_half_contract
      lam s3.1 s3.2 hstart.1 hstart.2.1 hstart.2.2
      hlamLower hlamUpper

  have hu_nonneg : ∀ n, 0 ≤ u n := by
    intro n
    exact abs_nonneg _
  have hu_contract : ∀ n, u (n + 1) ≤ (1 / 2 : ℝ) * u n := by
    intro n
    have h := hcontract0 n
    simpa [u, s3, schurBoundaryTrajectory_add, Nat.add_assoc] using h

  have hu0 : u 0 ≤ (1 / 20000 : ℝ) := by
    simpa [u] using
      schurDerivative_state_offDiagonal_geometric_bound lam hlam 0

  have hUniform := schurDerivTrajectory_uniform_bounds lam hlam
  have hstep :
      ∀ n,
        |schurDerivativeDiagonal lam (3 + (n + 1)) -
            schurDerivativeDiagonal lam (3 + n)| ≤
          4 * u n + 21 * (u n) ^ 2 := by
    intro n
    have hfac : schurDerivativeFactorsAt lam (3 + n) := by
      simpa [schurDerivativeFactorsAt] using
        schurDerivativeFactors_bootstrap_tail lam hlam n
    have hs :=
      schurDerivTrajectory_step_increment_bounds
        lam hlam (3 + n)
        (hUniform.1 (3 + n))
        (hUniform.2 (3 + n))
        hfac
    let b : ℝ :=
      (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
    have hbu : |b| = u n := by simp [b, u]
    have hbsq : b ^ 2 = (u n) ^ 2 := by
      calc
        b ^ 2 = |b ^ 2| := by rw [abs_of_nonneg (sq_nonneg b)]
        _ = |b| ^ 2 := by rw [abs_pow]
        _ = (u n) ^ 2 := by rw [hbu]
    calc
      |schurDerivativeDiagonal lam (3 + (n + 1)) -
          schurDerivativeDiagonal lam (3 + n)| ≤
          4 * |b| + 21 * b ^ 2 := by
        simpa [b, Nat.add_assoc, schurDerivativeDiagonal] using hs.1
      _ = 4 * u n + 21 * (u n) ^ 2 := by rw [hbu, hbsq]

  have hAstep :
      ∀ n, |a (n + 1) - a n| ≤
        4 * u n + 21 * (u n) ^ 2 := by
    intro n
    simpa [a, Nat.add_assoc] using hstep n

  have hfinite (m : ℕ) :
      |a m - a 0| ≤ 8 * u 0 + 42 * (u 0) ^ 2 :=
    schurDerivative_finite_tail_bound
      u a 0 m hu_nonneg hu_contract hAstep (Nat.zero_le m)

  have hu0sq : (u 0) ^ 2 ≤ (1 / 20000 : ℝ) ^ 2 := by
    have hprod := mul_nonneg
      (sub_nonneg.mpr hu0)
      (add_nonneg (hu_nonneg 0) (by norm_num : (0 : ℝ) ≤ 1 / 20000))
    nlinarith [hprod]

  have htail_linear :
      8 * u 0 ≤ 8 * (1 / 20000 : ℝ) :=
    mul_le_mul_of_nonneg_left hu0 (by norm_num)
  have htail_quadratic :
      42 * (u 0) ^ 2 ≤ 42 * (1 / 20000 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hu0sq (by norm_num)
  have htailbound :
      8 * u 0 + 42 * (u 0) ^ 2 ≤ (1 / 1000 : ℝ) := by
    calc
      8 * u 0 + 42 * (u 0) ^ 2 ≤
          8 * (1 / 20000 : ℝ) + 42 * (1 / 20000 : ℝ) ^ 2 :=
        add_le_add htail_linear htail_quadratic
      _ ≤ (1 / 1000 : ℝ) := by norm_num

  have hseq := schurDerivativeDiagonal_tendsto_limit lam hlam
  have hdiff :
      Tendsto (fun n => a n - a 0) atTop
        (𝓝 (schurDerivativeDiagonal_limit lam - a 0)) := by
    simpa [a] using
      hseq.sub_const (schurDerivativeDiagonal lam 3)
  have habs :
      Tendsto (fun n => |a n - a 0|) atTop
        (𝓝 |schurDerivativeDiagonal_limit lam - a 0|) := by
    exact (continuous_abs.tendsto _).comp hdiff

  have hlimit_dist :
      |schurDerivativeDiagonal_limit lam - a 0| ≤
        (1 / 1000 : ℝ) := by
    apply le_of_tendsto habs
    filter_upwards with n
    exact le_trans (hfinite n) htailbound

  have hlimit_upper :
      schurDerivativeDiagonal_limit lam ≤ -(699 / 1000 : ℝ) := by
    have h := (abs_le.mp hlimit_dist).2
    have ha0 : a 0 = schurDerivativeDiagonal lam 3 := by
      simp [a]
    rw [ha0] at h
    linarith

  exact lt_of_le_of_lt hlimit_upper (by norm_num)


/-- The diagonal derivative at any finite tail level differs from its
level-three value by at most the explicit summable Schur-tail budget. -/
theorem schurDerivativeDiagonal_levelThree_finite_tail_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    |schurDerivativeDiagonal lam (3 + n) -
        schurDerivativeDiagonal lam 3| ≤
      (1 / 1000 : ℝ) := by
  let u : ℕ → ℝ := fun k =>
    abs ((schurBoundaryTrajectory lam (2 - lam, 1) (3 + k)).2)
  let a : ℕ → ℝ := fun k =>
    schurDerivativeDiagonal lam (3 + k)

  have hstart := schurBootstrap_levelThree_state_box lam hlam
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlamUpper : lam ≤ (131 / 100 : ℝ) :=
    le_trans hlam.2 hwindow.2.2.2
  have hcontract0 :=
    schurBoundaryTrajectory_coarse_offDiagonal_half_contract
      lam
      (schurBoundaryTrajectory lam (2 - lam, 1) 3).1
      (schurBoundaryTrajectory lam (2 - lam, 1) 3).2
      hstart.1 hstart.2.1 hstart.2.2
      hlamLower hlamUpper

  have hu_nonneg : ∀ k, 0 ≤ u k := by
    intro k
    exact abs_nonneg _
  have hu_contract : ∀ k, u (k + 1) ≤
      (1 / 2 : ℝ) * u k := by
    intro k
    simpa [u, schurBoundaryTrajectory_add, Nat.add_assoc] using
      hcontract0 k
  have hu0 : u 0 ≤ (1 / 20000 : ℝ) := by
    simpa [u] using
      schurDerivative_state_offDiagonal_geometric_bound lam hlam 0

  have hUniform := schurDerivTrajectory_uniform_bounds lam hlam
  have hstep :
      ∀ k,
        |schurDerivativeDiagonal lam (3 + (k + 1)) -
            schurDerivativeDiagonal lam (3 + k)| ≤
          4 * u k + 21 * (u k) ^ 2 := by
    intro k
    have hfac : schurDerivativeFactorsAt lam (3 + k) := by
      simpa [schurDerivativeFactorsAt] using
        schurDerivativeFactors_bootstrap_tail lam hlam k
    have hs := schurDerivTrajectory_step_increment_bounds
      lam hlam (3 + k)
      (hUniform.1 (3 + k)) (hUniform.2 (3 + k)) hfac
    let b : ℝ :=
      (schurBoundaryTrajectory lam (2 - lam, 1) (3 + k)).2
    have hbu : |b| = u k := by simp [b, u]
    have hbsq : b ^ 2 = (u k) ^ 2 := by
      calc
        b ^ 2 = |b ^ 2| := by
          rw [abs_of_nonneg (sq_nonneg b)]
        _ = |b| ^ 2 := by rw [abs_pow]
        _ = (u k) ^ 2 := by rw [hbu]
    calc
      |schurDerivativeDiagonal lam (3 + (k + 1)) -
          schurDerivativeDiagonal lam (3 + k)| ≤
          4 * |b| + 21 * b ^ 2 := by
        simpa [b, Nat.add_assoc, schurDerivativeDiagonal] using hs.1
      _ = 4 * u k + 21 * (u k) ^ 2 := by
        rw [hbu, hbsq]

  have hAstep : ∀ k,
      |a (k + 1) - a k| ≤ 4 * u k + 21 * (u k) ^ 2 := by
    intro k
    simpa [a, Nat.add_assoc] using hstep k

  have hfinite :=
    schurDerivative_finite_tail_bound
      u a 0 n hu_nonneg hu_contract hAstep (Nat.zero_le n)
  have hu0sq : (u 0) ^ 2 ≤ (1 / 20000 : ℝ) ^ 2 := by
    have hp := mul_nonneg
      (sub_nonneg.mpr hu0)
      (add_nonneg (hu_nonneg 0)
        (by norm_num : (0 : ℝ) ≤ 1 / 20000))
    nlinarith [hp]
  have hlinear :
      8 * u 0 ≤ 8 * (1 / 20000 : ℝ) :=
    mul_le_mul_of_nonneg_left hu0 (by norm_num)
  have hquadratic :
      42 * (u 0) ^ 2 ≤ 42 * (1 / 20000 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hu0sq (by norm_num)
  have htail :
      8 * u 0 + 42 * (u 0) ^ 2 ≤ (1 / 1000 : ℝ) := by
    calc
      8 * u 0 + 42 * (u 0) ^ 2 ≤
          8 * (1 / 20000 : ℝ) +
            42 * (1 / 20000 : ℝ) ^ 2 :=
        add_le_add hlinear hquadratic
      _ ≤ (1 / 1000 : ℝ) := by norm_num
  simpa [a] using le_trans hfinite htail

/-- The infinite-level diagonal derivative differs from its level-three
value by the same explicit tail budget. -/
theorem schurDerivativeDiagonal_limit_levelThree_tail_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    |schurDerivativeDiagonal_limit lam -
        schurDerivativeDiagonal lam 3| ≤
      (1 / 1000 : ℝ) := by
  have hseq := schurDerivativeDiagonal_tendsto_limit lam hlam
  have hdiff :
      Tendsto
        (fun n => schurDerivativeDiagonal lam (3 + n) -
          schurDerivativeDiagonal lam 3)
        atTop
        (𝓝 (schurDerivativeDiagonal_limit lam -
          schurDerivativeDiagonal lam 3)) := by
    simpa using hseq.sub_const (schurDerivativeDiagonal lam 3)
  have habs :
      Tendsto
        (fun n =>
          |schurDerivativeDiagonal lam (3 + n) -
            schurDerivativeDiagonal lam 3|)
        atTop
        (𝓝
          |schurDerivativeDiagonal_limit lam -
            schurDerivativeDiagonal lam 3|) :=
    (continuous_abs.tendsto _).comp hdiff
  apply le_of_tendsto habs
  filter_upwards with n
  exact schurDerivativeDiagonal_levelThree_finite_tail_bound
    lam hlam n

/-- A uniform upper bound for every finite diagonal derivative from
level six onward. It follows from the strict limiting sign and the
explicit 1/1000 tail estimate. -/
theorem schurDerivativeDiagonal_finite_level_upper_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    schurDerivativeDiagonal lam (6 + n) ≤
      -(498 / 1000 : ℝ) := by
  have hlimit :=
    schurDerivativeDiagonal_limit_lt_neg_half lam hlam
  have hlimitTail :=
    schurDerivativeDiagonal_limit_levelThree_tail_bound lam hlam
  have hlevelThree :
      schurDerivativeDiagonal lam 3 < -(499 / 1000 : ℝ) := by
    have h := (abs_le.mp hlimitTail).1
    linarith
  have hfinite :=
    schurDerivativeDiagonal_levelThree_finite_tail_bound
      lam hlam (3 + n)
  have hfinite' :
      |schurDerivativeDiagonal lam (6 + n) -
          schurDerivativeDiagonal lam 3| ≤
        (1 / 1000 : ℝ) := by
    simpa only [show 3 + (3 + n) = 6 + n by omega] using hfinite
  have hupper := (abs_le.mp hfinite').2
  linarith


/-- The uniform limit of the finite diagonal derivatives is continuous
on the full bootstrap interval. -/
theorem schurDerivativeDiagonal_limit_continuousOn :
    ContinuousOn schurDerivativeDiagonal_limit
      (Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper) := by
  have hcontinuous :
      ∀ n, ContinuousOn
        (fun lam => schurDerivativeDiagonal lam (3 + n))
        (Set.Icc schurBootstrapLambdaLower
          schurBootstrapLambdaUpper) := by
    intro n lam hlam
    have h :=
      schurDerivTrajectory_pair_continuousAt_bootstrap lam hlam (3 + n)
    simpa [schurDerivativeDiagonal] using h.1.continuousWithinAt
  exact schurDerivativeDiagonal_tendstoUniformlyOn_limit.continuousOn
    (Filter.Frequently.of_forall hcontinuous)

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- The mean-value theorem on every interval between two consecutive
selected finite-level A1 roots. -/
theorem schurBootstrapA1AtLevel_rootStep_meanValue
    (n : ℕ) (root : schurBootstrapA1RootAtLevel n) :
    ∃ ξ ∈ Set.Ioo root.1
        (schurBootstrapA1AtLevel_rootStep n root).1,
      schurDerivativeDiagonal ξ (6 + (n + 1)) +
          2 * schurDerivativeOffDiagonal ξ (6 + (n + 1)) =
        (0 - schurBootstrapA1AtLevel root.1 (n + 1)) /
          ((schurBootstrapA1AtLevel_rootStep n root).1 - root.1) := by
  let nextRoot := schurBootstrapA1AtLevel_rootStep n root
  let f : ℝ → ℝ := fun x => schurBootstrapA1AtLevel x (n + 1)
  let f' : ℝ → ℝ := fun x =>
    schurDerivativeDiagonal x (6 + (n + 1)) +
      2 * schurDerivativeOffDiagonal x (6 + (n + 1))

  have hab : root.1 < nextRoot.1 :=
    schurBootstrapA1AtLevel_rootStep_strict n root

  have hfc : ContinuousOn f (Set.Icc root.1 nextRoot.1) := by
    intro z hz
    have hzboot :
        z ∈ Set.Icc schurBootstrapLambdaLower
          schurBootstrapLambdaUpper := by
      constructor
      · exact le_trans root.property.1.1 hz.1
      · exact le_trans hz.2 nextRoot.property.1.2
    have hcont : ContinuousAt f z := by
      simpa [f] using
        (schurBootstrapA1AtLevel_hasDerivAt (n + 1) z hzboot).continuousAt
    exact hcont.continuousWithinAt

  have hff' :
      ∀ z ∈ Set.Ioo root.1 nextRoot.1, HasDerivAt f (f' z) z := by
    intro z hz
    have hzboot :
        z ∈ Set.Icc schurBootstrapLambdaLower
          schurBootstrapLambdaUpper := by
      constructor
      · exact le_trans root.property.1.1 hz.1.le
      · exact le_trans hz.2.le nextRoot.property.1.2
    simpa [f, f'] using
      schurBootstrapA1AtLevel_hasDerivAt (n + 1) z hzboot

  obtain ⟨ξ, hξ, hξslope⟩ :=
    exists_hasDerivAt_eq_slope f f' hab hfc hff'

  have hnextRoot :
      schurBootstrapA1AtLevel nextRoot.1 (n + 1) = 0 :=
    nextRoot.property.2

  refine ⟨ξ, hξ, ?_⟩
  simpa [f, f', hnextRoot] using hξslope

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- A selected mean-value point between each consecutive pair
of finite-level roots. -/
noncomputable def schurBootstrapA1AtLevel_rootStep_meanValuePoint
    (n : ℕ) : ℝ :=
  Classical.choose
    (schurBootstrapA1AtLevel_rootStep_meanValue n
      (schurBootstrapA1AtLevel_rootSequence n))

theorem schurBootstrapA1AtLevel_rootStep_meanValuePoint_mem
    (n : ℕ) :
    schurBootstrapA1AtLevel_rootStep_meanValuePoint n ∈
      Set.Ioo
        (schurBootstrapA1AtLevel_rootSequence n).1
        (schurBootstrapA1AtLevel_rootSequence (n + 1)).1 := by
  exact
    (Classical.choose_spec
      (schurBootstrapA1AtLevel_rootStep_meanValue n
        (schurBootstrapA1AtLevel_rootSequence n))).1

theorem schurBootstrapA1AtLevel_rootStep_meanValuePoint_mem_bootstrap
    (n : ℕ) :
    schurBootstrapA1AtLevel_rootStep_meanValuePoint n ∈
      Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper := by
  have hmem :=
    schurBootstrapA1AtLevel_rootStep_meanValuePoint_mem n
  constructor
  · exact le_trans
      (schurBootstrapA1AtLevel_rootSequence n).property.1.1
      hmem.1.le
  · exact le_trans hmem.2.le
      (schurBootstrapA1AtLevel_rootSequence (n + 1)).property.1.2

theorem schurBootstrapA1AtLevel_rootStep_meanValuePoint_tendsto :
    Tendsto
      schurBootstrapA1AtLevel_rootStep_meanValuePoint
      atTop
      (𝓝 schurBootstrapA1AtLevel_rootLimit) := by
  have hroots :=
    schurBootstrapA1AtLevel_rootSequence_tendsto_rootLimit
  have hshift :
      Tendsto
        (fun n =>
          (schurBootstrapA1AtLevel_rootSequence (n + 1)).1)
        atTop
        (𝓝 schurBootstrapA1AtLevel_rootLimit) := by
    simpa [Function.comp_def] using
      hroots.comp (tendsto_add_atTop_nat 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    hroots hshift
  · intro n
    exact
      (schurBootstrapA1AtLevel_rootStep_meanValuePoint_mem n).1.le
  · intro n
    exact
      (schurBootstrapA1AtLevel_rootStep_meanValuePoint_mem n).2.le

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- The derivatives at the selected mean-value points converge to
the limiting diagonal parameter derivative at the limiting root. -/
theorem schurBootstrapA1AtLevel_rootStep_meanValuePoint_derivative_tendsto :
    Tendsto
      (fun n =>
        schurDerivativeDiagonal
            (schurBootstrapA1AtLevel_rootStep_meanValuePoint n)
            (6 + (n + 1)) +
          2 * schurDerivativeOffDiagonal
            (schurBootstrapA1AtLevel_rootStep_meanValuePoint n)
            (6 + (n + 1)))
      atTop
      (𝓝 (schurDerivativeDiagonal_limit
        schurBootstrapA1AtLevel_rootLimit)) := by
  let ξ := schurBootstrapA1AtLevel_rootStep_meanValuePoint
  let S := Set.Icc schurBootstrapLambdaLower
    schurBootstrapLambdaUpper
  let F : ℕ → ℝ → ℝ := fun n x =>
    schurDerivativeDiagonal x (6 + (n + 1)) +
      2 * schurDerivativeOffDiagonal x (6 + (n + 1))
  let G : ℝ → ℝ := schurDerivativeDiagonal_limit

  have hUniform :
      TendstoUniformlyOn F G atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hEvent :=
      (Metric.tendstoUniformlyOn_iff.mp
        schurBootstrapA1AtLevel_derivative_tendstoUniformlyOn)
        ε hε
    have hShift :=
      (tendsto_add_atTop_nat 1).eventually hEvent
    filter_upwards [hShift] with n hn x hx
    exact hn x hx

  have hξmem : ∀ n, ξ n ∈ S := by
    intro n
    exact
      schurBootstrapA1AtLevel_rootStep_meanValuePoint_mem_bootstrap n

  have hξtendsto :
      Tendsto ξ atTop
        (𝓝 schurBootstrapA1AtLevel_rootLimit) := by
    exact schurBootstrapA1AtLevel_rootStep_meanValuePoint_tendsto

  have hξwithin :
      Tendsto ξ atTop
        (nhdsWithin schurBootstrapA1AtLevel_rootLimit S) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hξtendsto, Filter.Eventually.of_forall hξmem⟩

  have hGcontinuous :
      ContinuousWithinAt G S
        schurBootstrapA1AtLevel_rootLimit := by
    exact
      schurDerivativeDiagonal_limit_continuousOn
        schurBootstrapA1AtLevel_rootLimit
        schurBootstrapA1AtLevel_rootLimit_mem

  have hGvalue :
      Tendsto (fun n => G (ξ n)) atTop
        (𝓝 (G schurBootstrapA1AtLevel_rootLimit)) :=
    hGcontinuous.tendsto.comp hξwithin

  have herror :
      Tendsto
        (fun n => F n (ξ n) - G (ξ n))
        atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hEvent :=
      (Metric.tendstoUniformlyOn_iff.mp hUniform) ε hε
    filter_upwards [hEvent] with n hn
    have h := hn (ξ n) (hξmem n)
    have hrev :
        |G (ξ n) - F n (ξ n)| < ε := by
      simpa [F, G, Real.dist_eq] using h
    have hforward :
        |F n (ξ n) - G (ξ n)| < ε := by
      rw [show F n (ξ n) - G (ξ n) =
        -(G (ξ n) - F n (ξ n)) by ring, abs_neg]
      exact hrev
    simpa [Real.dist_eq] using hforward

  have hsum := herror.add hGvalue
  simpa only [F, G, zero_add, sub_add_cancel] using hsum

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- Exact Schur residual at the next characteristic, evaluated
at a parameter which is a root of the current characteristic. -/
theorem schurBootstrapA1AtLevel_next_value_eq_residual_of_root
    (n : ℕ) (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (hroot : schurBootstrapA1AtLevel lam n = 0) :
    schurBootstrapA1AtLevel lam (n + 1) =
      -2 *
        (schurBoundaryTrajectory lam (2 - lam, 1) (6 + n)).2 *
        lam /
        (lam -
          2 * (schurBoundaryTrajectory lam (2 - lam, 1) (6 + n)).2) := by
  let a : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (6 + n)).1
  let b : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (6 + n)).2
  let c : ℝ := schurMidpointPivot a b lam

  have hA1 : a + 2 * b = 0 := by
    simpa [schurBootstrapA1AtLevel, a, b] using hroot

  have hpiv := schurBootstrap_all_pivots_pos lam hlam (6 + n)
  have hc : 0 < c := by
    simpa [c, a, b] using hpiv.1
  have hc3 : 0 < c + 3 * b := by
    simpa [c, a, b] using hpiv.2
  have hc5 : c + 5 * b = lam := by
    dsimp [c, schurMidpointPivot]
    linarith [hA1]

  have hstep :
      schurBoundaryTrajectory lam (2 - lam, 1) ((6 + n) + 1) =
        (schurNextDiagonal a b c, schurNextOffDiagonal b c) := by
    rw [schurBoundaryTrajectory_add lam (2 - lam, 1) (6 + n) 1]
    simp [schurBoundaryTrajectory, schurBoundaryStateStep, a, b, c]

  have hnext :
      schurBootstrapA1AtLevel lam (n + 1) =
        schurNextDiagonal a b c + 2 * schurNextOffDiagonal b c := by
    unfold schurBootstrapA1AtLevel
    rw [show 6 + (n + 1) = (6 + n) + 1 by omega, hstep]

  have hformula :=
    schurNextA1_at_old_root a b c hA1 (ne_of_gt hc) (ne_of_gt hc3)

  have hden : c + 3 * b = lam - 2 * b := by
    linarith [hc5]

  calc
    schurBootstrapA1AtLevel lam (n + 1) =
        schurNextDiagonal a b c +
          2 * schurNextOffDiagonal b c := hnext
    _ = -2 * b * (c + 5 * b) / (c + 3 * b) := hformula
    _ = -2 * b * lam / (lam - 2 * b) := by rw [hc5, hden]
    _ = -2 *
        (schurBoundaryTrajectory lam (2 - lam, 1) (6 + n)).2 *
        lam /
        (lam -
          2 * (schurBoundaryTrajectory lam (2 - lam, 1) (6 + n)).2) := by
          rfl

/-- The derivative at the selected mean-value point is exactly
the secant slope between two consecutive selected roots. -/
theorem schurBootstrapA1AtLevel_rootStep_meanValuePoint_secant_slope
    (n : ℕ) :
    schurDerivativeDiagonal
        (schurBootstrapA1AtLevel_rootStep_meanValuePoint n)
        (6 + (n + 1)) +
      2 * schurDerivativeOffDiagonal
        (schurBootstrapA1AtLevel_rootStep_meanValuePoint n)
        (6 + (n + 1)) =
      (0 -
        schurBootstrapA1AtLevel
          (schurBootstrapA1AtLevel_rootSequence n).1
          (n + 1)) /
      ((schurBootstrapA1AtLevel_rootStep n
          (schurBootstrapA1AtLevel_rootSequence n)).1 -
        (schurBootstrapA1AtLevel_rootSequence n).1) := by
  exact
    (Classical.choose_spec
      (schurBootstrapA1AtLevel_rootStep_meanValue n
        (schurBootstrapA1AtLevel_rootSequence n))).2

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- Exact relation between a consecutive root increment and the
Schur residual, evaluated through the mean-value derivative. -/
theorem schurBootstrapA1AtLevel_rootStep_increment_identity
    (n : ℕ) :
    ((schurBootstrapA1AtLevel_rootSequence (n + 1)).1 -
        (schurBootstrapA1AtLevel_rootSequence n).1) *
      (schurDerivativeDiagonal
          (schurBootstrapA1AtLevel_rootStep_meanValuePoint n)
          (6 + (n + 1)) +
        2 * schurDerivativeOffDiagonal
          (schurBootstrapA1AtLevel_rootStep_meanValuePoint n)
          (6 + (n + 1))) =
      2 *
        (schurBoundaryTrajectory
          (schurBootstrapA1AtLevel_rootSequence n).1
          (2 - (schurBootstrapA1AtLevel_rootSequence n).1, 1)
          (6 + n)).2 *
        (schurBootstrapA1AtLevel_rootSequence n).1 /
        ((schurBootstrapA1AtLevel_rootSequence n).1 -
          2 * (schurBoundaryTrajectory
            (schurBootstrapA1AtLevel_rootSequence n).1
            (2 - (schurBootstrapA1AtLevel_rootSequence n).1, 1)
            (6 + n)).2) := by
  have hstep :
      (schurBootstrapA1AtLevel_rootStep n
        (schurBootstrapA1AtLevel_rootSequence n)).1 =
      (schurBootstrapA1AtLevel_rootSequence (n + 1)).1 := by
    rfl

  have hsec :=
    schurBootstrapA1AtLevel_rootStep_meanValuePoint_secant_slope n
  rw [hstep] at hsec

  have hres :=
    schurBootstrapA1AtLevel_next_value_eq_residual_of_root
      n
      (schurBootstrapA1AtLevel_rootSequence n).1
      (schurBootstrapA1AtLevel_rootSequence n).property.1
      (schurBootstrapA1AtLevel_rootSequence n).property.2

  have hdelta_pos :
      0 <
        (schurBootstrapA1AtLevel_rootSequence (n + 1)).1 -
          (schurBootstrapA1AtLevel_rootSequence n).1 := by
    exact sub_pos.mpr
      (schurBootstrapA1AtLevel_rootSequence_strictMono
        (Nat.lt_succ_self n))

  have hdelta :
      (schurBootstrapA1AtLevel_rootSequence (n + 1)).1 -
        (schurBootstrapA1AtLevel_rootSequence n).1 ≠ 0 :=
    ne_of_gt hdelta_pos

  calc
    _ = ((schurBootstrapA1AtLevel_rootSequence (n + 1)).1 -
          (schurBootstrapA1AtLevel_rootSequence n).1) *
        ((0 - schurBootstrapA1AtLevel
          (schurBootstrapA1AtLevel_rootSequence n).1
          (n + 1)) /
          ((schurBootstrapA1AtLevel_rootSequence (n + 1)).1 -
            (schurBootstrapA1AtLevel_rootSequence n).1)) := by
          rw [hsec]
    _ = 0 - schurBootstrapA1AtLevel
          (schurBootstrapA1AtLevel_rootSequence n).1
          (n + 1) := by
          field_simp
    _ = 2 *
        (schurBoundaryTrajectory
          (schurBootstrapA1AtLevel_rootSequence n).1
          (2 - (schurBootstrapA1AtLevel_rootSequence n).1, 1)
          (6 + n)).2 *
        (schurBootstrapA1AtLevel_rootSequence n).1 /
        ((schurBootstrapA1AtLevel_rootSequence n).1 -
          2 * (schurBoundaryTrajectory
            (schurBootstrapA1AtLevel_rootSequence n).1
            (2 - (schurBootstrapA1AtLevel_rootSequence n).1, 1)
            (6 + n)).2) := by
          rw [hres]
          ring

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- A sharper one-step estimate for the off-diagonal parameter
derivative. Unlike the coarse invariant estimate, this retains the
factor given by the previous off-diagonal derivative. -/
theorem schurDerivTrajectory_offDiagonal_scaled_step_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) (hn : 3 ≤ n) :
    |schurDerivativeOffDiagonal lam (n + 1)| ≤
      2 * |(schurBoundaryTrajectory lam (2 - lam, 1) n).2| *
        |schurDerivativeOffDiagonal lam n| +
      21 * ((schurBoundaryTrajectory lam (2 - lam, 1) n).2) ^ 2 := by
  let b : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) n).2
  let c : ℝ :=
    schurMidpointPivot
      (schurBoundaryTrajectory lam (2 - lam, 1) n).1 b lam
  let A : ℝ := schurDerivativeDiagonal lam n
  let B : ℝ := schurDerivativeOffDiagonal lam n
  let C : ℝ := 2 * A + 1 - B

  have hUniform := schurDerivTrajectory_uniform_bounds lam hlam
  have hA : |A| ≤ 2 := by
    simpa [A] using hUniform.1 n
  have hB : |B| ≤ 1 := by
    simpa [B] using hUniform.2 n
  have hC : |C| ≤ 6 := by
    have hAr := abs_le.mp hA
    have hBr := abs_le.mp hB
    dsimp [C, A, B]
    rw [abs_le]
    constructor <;> nlinarith

  have hFactorsTail :=
    schurDerivativeFactors_bootstrap_tail lam hlam (n - 3)
  have hindex : 3 + (n - 3) = n := by omega
  have hFactors : schurDerivativeFactorsAt lam n := by
    simpa [schurDerivativeFactorsAt, hindex] using hFactorsTail
  rcases hFactors with
    ⟨_, hQ, _, _, hQb, hQc⟩

  have hpiv := schurBootstrap_all_pivots_pos lam hlam n
  have hbne : c ≠ 0 := by
    dsimp [c, b]
    exact hpiv.1.ne'
  have hc3ne : c + 3 * b ≠ 0 := by
    dsimp [c, b]
    exact hpiv.2.ne'

  have hstep :
      schurDerivativeOffDiagonal lam (n + 1) =
        schurNextOffDiagonalParameterDerivative b c B C := by
    simp [schurDerivativeOffDiagonal, schurDerivativeDiagonal,
      schurDerivTrajectory, b, c, A, B, C]

  have hformula :
      schurDerivativeOffDiagonal lam (n + 1) =
        -2 * b * B * schurDerivativeQ b c -
          b ^ 2 *
            (schurDerivativeQ_b b c * B +
              schurDerivativeQ_c b c * C) := by
    rw [hstep,
      schurNextOffDiagonalParameterDerivative_eq
        b c B C hbne hc3ne]

  have hterm1 :
      |2 * b * B * schurDerivativeQ b c| ≤
        2 * |b| * |B| := by
    calc
      |2 * b * B * schurDerivativeQ b c| =
          2 * |b| * |B| * |schurDerivativeQ b c| := by
            rw [abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * |b| * |B| * 1 :=
        mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = 2 * |b| * |B| := by ring

  have hsum :
      |schurDerivativeQ_b b c * B +
        schurDerivativeQ_c b c * C| ≤ 21 := by
    calc
      _ ≤ |schurDerivativeQ_b b c * B| +
          |schurDerivativeQ_c b c * C| :=
        abs_add_le _ _
      _ = |schurDerivativeQ_b b c| * |B| +
          |schurDerivativeQ_c b c| * |C| := by
            rw [abs_mul, abs_mul]
      _ ≤ 3 * 1 + 3 * 6 := by
        exact add_le_add
          (mul_le_mul hQb hB (abs_nonneg B) (by norm_num))
          (mul_le_mul hQc hC (abs_nonneg C) (by norm_num))
      _ = 21 := by norm_num

  have hterm2 :
      |b ^ 2 *
        (schurDerivativeQ_b b c * B +
          schurDerivativeQ_c b c * C)| ≤
        21 * b ^ 2 := by
    calc
      _ = b ^ 2 *
          |schurDerivativeQ_b b c * B +
            schurDerivativeQ_c b c * C| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
      _ ≤ b ^ 2 * 21 :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg b)
      _ = 21 * b ^ 2 := by ring

  rw [hformula]
  calc
    |-2 * b * B * schurDerivativeQ b c -
        b ^ 2 *
          (schurDerivativeQ_b b c * B +
            schurDerivativeQ_c b c * C)| ≤
        |2 * b * B * schurDerivativeQ b c| +
          |b ^ 2 *
            (schurDerivativeQ_b b c * B +
              schurDerivativeQ_c b c * C)| := by
        calc
          _ = |-(2 * b * B * schurDerivativeQ b c) +
              -(b ^ 2 *
                (schurDerivativeQ_b b c * B +
                  schurDerivativeQ_c b c * C))| := by
                congr 1 <;> ring
          _ ≤ _ := abs_add_le _ _
          _ = _ := by rw [abs_neg, abs_neg]
    _ ≤ 2 * |b| * |B| + 21 * b ^ 2 :=
      add_le_add hterm1 hterm2

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- On the invariant Schur tail, the positive quotient in the
off-diagonal update is uniformly bounded below by one half. -/
theorem schurDerivativeQ_lower_bootstrap_tail
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    (1 / 2 : ℝ) ≤
      schurDerivativeQ
        (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).1
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
          lam) := by
  let s3 : ℝ × ℝ :=
    schurBoundaryTrajectory lam (2 - lam, 1) 3

  have hstart := schurBootstrap_levelThree_state_box lam hlam
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlamUpper : lam ≤ (131 / 100 : ℝ) :=
    le_trans hlam.2 hwindow.2.2.2

  have htail :=
    schurBoundaryTrajectory_coarse_state_box
      lam s3.1 s3.2 hstart.1 hstart.2.1 hstart.2.2
      hlamLower hlamUpper

  have hstate :
      |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).1| ≤
          (1 / 400 : ℝ) ∧
        -(1 / 20000 : ℝ) ≤
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2 ∧
        (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2 ≤ 0 := by
    rw [schurBoundaryTrajectory_add lam (2 - lam, 1) 3 n]
    simpa [s3] using htail n

  let a : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).1
  let b : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
  let c : ℝ := schurMidpointPivot a b lam

  have ha := hstate.1
  have hbLower : -(1 / 20000 : ℝ) ≤ b := by
    simpa [b] using hstate.2.1
  have hbUpper : b ≤ 0 := by
    simpa [b] using hstate.2.2

  have hcLower : (13 / 10 : ℝ) ≤ c := by
    dsimp [c, schurMidpointPivot, a, b]
    nlinarith [abs_le.mp ha, hlamLower, hbUpper]
  have hcUpper : c ≤ (33 / 25 : ℝ) := by
    dsimp [c, schurMidpointPivot, a, b]
    nlinarith [abs_le.mp ha, hlamUpper, hbLower]

  have hpiv := schurBootstrap_all_pivots_pos lam hlam (3 + n)
  have hc3Pos : 0 < c + 3 * b := by
    simpa [c, a, b] using hpiv.2
  have hcPos : 0 < c := by linarith
  have hdenPos : 0 < c * (c + 3 * b) :=
    mul_pos hcPos hc3Pos

  have hc3Upper : c + 3 * b ≤ c := by
    linarith
  have hdenUpper :
      c * (c + 3 * b) ≤ (33 / 25 : ℝ) ^ 2 := by
    calc
      c * (c + 3 * b) ≤ c * c :=
        mul_le_mul_of_nonneg_left hc3Upper (le_of_lt hcPos)
      _ ≤ (33 / 25 : ℝ) ^ 2 := by
        nlinarith [hcUpper]

  have hnumLower : (13 / 10 : ℝ) ≤ c - b := by
    linarith [hcLower, hbUpper]

  change (1 / 2 : ℝ) ≤ (c - b) / (c * (c + 3 * b))
  apply (le_div_iff₀ hdenPos).2
  calc
    (1 / 2 : ℝ) * (c * (c + 3 * b)) ≤
        (1 / 2 : ℝ) * (33 / 25 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hdenUpper (by norm_num)
    _ ≤ (13 / 10 : ℝ) := by norm_num
    _ ≤ c - b := hnumLower

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- The relative off-diagonal derivative grows at most linearly
in its previous value, uniformly along the bootstrap Schur tail. -/
theorem schurDerivTrajectory_offDiagonal_relative_ratio_step_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) (hn : 3 ≤ n) :
    |schurDerivativeOffDiagonal lam (n + 1) /
        (schurBoundaryTrajectory lam (2 - lam, 1) (n + 1)).2| ≤
      4 *
        |schurDerivativeOffDiagonal lam n /
          (schurBoundaryTrajectory lam (2 - lam, 1) n).2| +
      42 := by
  let state :=
    schurBoundaryTrajectory lam (2 - lam, 1) n
  let b : ℝ := state.2
  let c : ℝ := schurMidpointPivot state.1 b lam
  let B : ℝ := schurDerivativeOffDiagonal lam n
  let bnext : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (n + 1)).2
  let Bnext : ℝ := schurDerivativeOffDiagonal lam (n + 1)

  have hb : b < 0 := by
    dsimp [b, state]
    exact schurBootstrap_offDiagonal_negative lam hlam n (by omega)

  have hbnext : bnext < 0 := by
    dsimp [bnext]
    exact schurBootstrap_offDiagonal_negative lam hlam
      (n + 1) (by omega)

  have hQlower0 :=
    schurDerivativeQ_lower_bootstrap_tail lam hlam (n - 3)
  have hindex : 3 + (n - 3) = n := by omega
  have hQlower :
      (1 / 2 : ℝ) ≤ schurDerivativeQ b c := by
    simpa [b, c, state, hindex] using hQlower0

  have hstateStep :
      bnext = schurNextOffDiagonal b c := by
    dsimp [bnext, b, c, state]
    rfl

  have hQformula :
      schurNextOffDiagonal b c =
        -b ^ 2 * schurDerivativeQ b c := by
    simp [schurNextOffDiagonal, schurDerivativeQ] <;> ring

  have hAbsNext :
      |bnext| = b ^ 2 * schurDerivativeQ b c := by
    calc
      |bnext| = -bnext :=
        abs_of_nonpos (le_of_lt hbnext)
      _ = -schurNextOffDiagonal b c := by rw [hstateStep]
      _ = b ^ 2 * schurDerivativeQ b c := by
        rw [hQformula]
        ring

  have hdenLower :
      (1 / 2 : ℝ) * b ^ 2 ≤ |bnext| := by
    rw [hAbsNext]
    calc
      (1 / 2 : ℝ) * b ^ 2 = b ^ 2 * (1 / 2 : ℝ) := by ring
      _ ≤ b ^ 2 * schurDerivativeQ b c :=
        mul_le_mul_of_nonneg_left hQlower (sq_nonneg b)

  have hbne : b ≠ 0 := ne_of_lt hb
  have hbnextPos : 0 < |bnext| :=
    abs_pos.mpr (ne_of_lt hbnext)
  have hbAbsPos : 0 < |b| :=
    abs_pos.mpr hbne

  have hscaled0 :=
    schurDerivTrajectory_offDiagonal_scaled_step_bound
      lam hlam n hn

  have hscaled :
      |Bnext| ≤ 2 * |b| * |B| + 21 * b ^ 2 := by
    simpa [Bnext, B, b, state] using hscaled0

  have hsq : b ^ 2 = |b| ^ 2 := by
    calc
      b ^ 2 = |b ^ 2| := by
        rw [abs_of_nonneg (sq_nonneg b)]
      _ = |b| ^ 2 := by rw [abs_pow]

  have hratioMul :
      |B / b| * b ^ 2 = |b| * |B| := by
    calc
      |B / b| * b ^ 2 =
          (|B| / |b|) * |b| ^ 2 := by
            rw [abs_div, hsq]
      _ = |b| * |B| := by
            field_simp [ne_of_gt hbAbsPos] <;> ring

  have hfactorNonneg :
      0 ≤ 4 * |B / b| + 42 := by positivity

  have hmain :
      |Bnext| ≤ (4 * |B / b| + 42) * |bnext| := by
    calc
      |Bnext| ≤ 2 * |b| * |B| + 21 * b ^ 2 :=
        hscaled
      _ = 2 * (|b| * |B|) + 21 * b ^ 2 := by ring
      _ = 2 * (|B / b| * b ^ 2) + 21 * b ^ 2 := by
        rw [← hratioMul]
      _ = b ^ 2 * (2 * |B / b| + 21) := by ring
      _ = (4 * |B / b| + 42) * ((1 / 2 : ℝ) * b ^ 2) := by ring
      _ ≤ (4 * |B / b| + 42) * |bnext| :=
        mul_le_mul_of_nonneg_left hdenLower hfactorNonneg

  calc
    |Bnext / bnext| = |Bnext| / |bnext| := by rw [abs_div]
    _ ≤ 4 * |B / b| + 42 :=
      (div_le_iff₀ hbnextPos).2 hmain

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- The off-diagonal coefficient contracts by the small level-three
state bound: |b_{n+1}| ≤ |b_n| / 20000 on the bootstrap tail. -/
theorem schurBootstrap_offDiagonal_strong_contract
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    |(schurBoundaryTrajectory lam (2 - lam, 1)
        (3 + (n + 1))).2| ≤
      (1 / 20000 : ℝ) *
        |(schurBoundaryTrajectory lam (2 - lam, 1)
          (3 + n)).2| := by
  let state :=
    schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)
  let b : ℝ := state.2
  let c : ℝ := schurMidpointPivot state.1 b lam
  let bnext : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1)
      (3 + (n + 1))).2

  have hb : b < 0 := by
    dsimp [b, state]
    exact schurBootstrap_offDiagonal_negative lam hlam
      (3 + n) (by omega)

  have hbnext : bnext < 0 := by
    dsimp [bnext]
    exact schurBootstrap_offDiagonal_negative lam hlam
      (3 + (n + 1)) (by omega)

  have hstateStep :
      bnext = schurNextOffDiagonal b c := by
    dsimp [bnext, b, c, state]
    rfl

  have hQformula :
      schurNextOffDiagonal b c =
        -b ^ 2 * schurDerivativeQ b c := by
    unfold schurNextOffDiagonal schurDerivativeQ
    ring

  have hFactors :=
    schurDerivativeFactors_bootstrap_tail lam hlam n

  have hQabs :
      |schurDerivativeQ b c| ≤ 1 := by
    simpa [b, c, state] using hFactors.2.1

  have hQupper : schurDerivativeQ b c ≤ 1 :=
    (abs_le.mp hQabs).2

  have hbSmall0 :=
    schurDerivative_state_offDiagonal_geometric_bound lam hlam n

  have hpow :
      (1 / 2 : ℝ) ^ n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)

  have hbSmall : |b| ≤ (1 / 20000 : ℝ) := by
    calc
      |b| ≤ (1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ n := by
        simpa [b, state] using hbSmall0
      _ ≤ (1 / 20000 : ℝ) := by
        nlinarith

  have hAbsNext :
      |bnext| = b ^ 2 * schurDerivativeQ b c := by
    calc
      |bnext| = -bnext :=
        abs_of_nonpos (le_of_lt hbnext)
      _ = -schurNextOffDiagonal b c := by
        rw [hstateStep]
      _ = b ^ 2 * schurDerivativeQ b c := by
        rw [hQformula]
        ring

  have hsq : b ^ 2 = |b| ^ 2 := by
    calc
      b ^ 2 = |b ^ 2| := by
        rw [abs_of_nonneg (sq_nonneg b)]
      _ = |b| ^ 2 := by
        rw [abs_pow]

  have hQstep :
      b ^ 2 * schurDerivativeQ b c ≤ b ^ 2 := by
    calc
      b ^ 2 * schurDerivativeQ b c ≤ b ^ 2 * (1 : ℝ) :=
        mul_le_mul_of_nonneg_left hQupper (sq_nonneg b)
      _ = b ^ 2 := by ring

  have hsmallSq :
      |b| ^ 2 ≤ (1 / 20000 : ℝ) * |b| := by
    have hprod :
        0 ≤ |b| * ((1 / 20000 : ℝ) - |b|) :=
      mul_nonneg (abs_nonneg b) (sub_nonneg.mpr hbSmall)
    nlinarith [hprod]

  calc
    |bnext| = b ^ 2 * schurDerivativeQ b c := hAbsNext
    _ ≤ b ^ 2 := hQstep
    _ = |b| ^ 2 := hsq
    _ ≤ (1 / 20000 : ℝ) * |b| := hsmallSq

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- A uniform explicit bound for the parameter derivative of the
off-diagonal coefficient, normalized by the preceding coefficient. -/
theorem schurDerivTrajectory_offDiagonal_derivative_over_state_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    |schurDerivativeOffDiagonal lam (6 + n + 1) /
      ((schurBoundaryTrajectory lam (2 - lam, 1) (6 + n)).2)| ≤
      2 * ((1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (n + 2)) +
      21 * ((1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3)) := by
  let b : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (6 + n)).2
  let B : ℝ := schurDerivativeOffDiagonal lam (6 + n)
  let Bnext : ℝ := schurDerivativeOffDiagonal lam (6 + n + 1)

  have hbneg : b < 0 := by
    dsimp [b]
    exact schurBootstrap_offDiagonal_negative lam hlam
      (6 + n) (by omega)

  have hden : 0 < |b| :=
    abs_pos.mpr (ne_of_lt hbneg)

  have hscaled0 :=
    schurDerivTrajectory_offDiagonal_scaled_step_bound
      lam hlam (6 + n) (by omega)

  have hscaled :
      |Bnext| ≤ 2 * |b| * |B| + 21 * b ^ 2 := by
    simpa [Bnext, B, b] using hscaled0

  have hB0 :=
    schurDerivativeOffDiagonal_tail_bound lam hlam (n + 2)
  have hBindex : 3 + ((n + 2) + 1) = 6 + n := by omega
  rw [hBindex] at hB0

  have hB :
      |B| ≤ (1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (n + 2) := by
    simpa [B] using hB0

  have hb0 :=
    schurDerivative_state_offDiagonal_geometric_bound
      lam hlam (n + 3)
  have hbindex : 3 + (n + 3) = 6 + n := by omega
  rw [hbindex] at hb0

  have hb :
      |b| ≤ (1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3) := by
    simpa [b] using hb0

  have hsq : b ^ 2 = |b| ^ 2 := by
    calc
      b ^ 2 = |b ^ 2| := by
        rw [abs_of_nonneg (sq_nonneg b)]
      _ = |b| ^ 2 := by rw [abs_pow]

  have hscaled' :
      |Bnext| ≤ (2 * |B| + 21 * |b|) * |b| := by
    calc
      |Bnext| ≤ 2 * |b| * |B| + 21 * b ^ 2 := hscaled
      _ = (2 * |B| + 21 * |b|) * |b| := by
        rw [hsq]
        ring

  have hratio :
      |Bnext / b| ≤ 2 * |B| + 21 * |b| := by
    rw [abs_div]
    exact (div_le_iff₀ hden).2 hscaled'

  calc
    |Bnext / b| ≤ 2 * |B| + 21 * |b| := hratio
    _ ≤
        2 * ((1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (n + 2)) +
        21 * ((1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hB (by norm_num))
        (mul_le_mul_of_nonneg_left hb (by norm_num))

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- The off-diagonal parameter derivative, divided by the preceding
off-diagonal state, converges uniformly to zero on the bootstrap interval. -/
theorem schurDerivTrajectory_offDiagonal_derivative_over_state_tendstoUniformlyOn :
    TendstoUniformlyOn
      (fun n lam =>
        schurDerivativeOffDiagonal lam (6 + n + 1) /
          (schurBoundaryTrajectory lam (2 - lam, 1) (6 + n)).2)
      (fun _ => (0 : ℝ))
      atTop
      (Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper) := by
  let bound : ℕ → ℝ := fun n =>
    2 * ((1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (n + 2)) +
    21 * ((1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3))

  have hpow :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)

  have hshift (k : ℕ) :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + k))
        atTop (𝓝 (0 : ℝ)) := by
    have hconst :
        Tendsto (fun _ : ℕ => (1 / 2 : ℝ) ^ k)
          atTop (𝓝 ((1 / 2 : ℝ) ^ k)) :=
      tendsto_const_nhds
    have hmul := hpow.mul hconst
    have hproduct :
        Tendsto
          (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k)
          atTop (𝓝 (0 : ℝ)) := by
      simpa using hmul
    simpa only [pow_add] using hproduct

  have hterm1 :
      Tendsto
        (fun n : ℕ =>
          2 * ((1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (n + 2)))
        atTop (𝓝 (0 : ℝ)) := by
    have hconst :
        Tendsto (fun _ : ℕ => (2 : ℝ) * (1 / 8000))
          atTop (𝓝 ((2 : ℝ) * (1 / 8000))) :=
      tendsto_const_nhds
    have hmul := hconst.mul (hshift 2)
    simpa [mul_assoc] using hmul

  have hterm2 :
      Tendsto
        (fun n : ℕ =>
          21 * ((1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3)))
        atTop (𝓝 (0 : ℝ)) := by
    have hconst :
        Tendsto (fun _ : ℕ => (21 : ℝ) * (1 / 20000))
          atTop (𝓝 ((21 : ℝ) * (1 / 20000))) :=
      tendsto_const_nhds
    have hmul := hconst.mul (hshift 3)
    simpa [mul_assoc] using hmul

  have hbound : Tendsto bound atTop (𝓝 (0 : ℝ)) := by
    simpa [bound] using hterm1.add hterm2

  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hbound.eventually (gt_mem_nhds hε)]
    with n hn lam hlam
  rw [dist_zero_left, Real.norm_eq_abs]
  have hpoint :=
    schurDerivTrajectory_offDiagonal_derivative_over_state_bound
      lam hlam n
  exact lt_of_le_of_lt hpoint hn

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- A uniform strictly positive lower bound for the magnitude of the
level-three off-diagonal coefficient on the bootstrap interval. -/
theorem schurBootstrap_levelThree_offDiagonal_lower
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    (3 / 100000 : ℝ) ≤
      -(schurBoundaryTrajectory lam (2 - lam, 1) 3).2 := by
  let a1 : ℝ := (schurBoundaryTrajectory lam (2 - lam, 1) 1).1
  let b1 : ℝ := (schurBoundaryTrajectory lam (2 - lam, 1) 1).2
  let c1 : ℝ := schurMidpointPivot a1 b1 lam
  let c13 : ℝ := c1 + 3 * b1
  let a2 : ℝ := (schurBoundaryTrajectory lam (2 - lam, 1) 2).1
  let b2 : ℝ := (schurBoundaryTrajectory lam (2 - lam, 1) 2).2
  let c2 : ℝ := schurMidpointPivot a2 b2 lam
  let c23 : ℝ := c2 + 3 * b2
  let b3 : ℝ := (schurBoundaryTrajectory lam (2 - lam, 1) 3).2
  let rB1 : ℝ := (c1 - b1) / (c1 * c13)
  let rB2 : ℝ := (c2 - b2) / (c2 * c23)

  have hparamLower : (130912 / 100000 : ℝ) ≤ lam := by
    calc
      (130912 / 100000 : ℝ) ≤ schurBootstrapLambdaLower := by
        norm_num [schurBootstrapLambdaLower]
      _ ≤ lam := hlam.1

  have hparamUpper : lam ≤ (130914 / 100000 : ℝ) := by
    calc
      lam ≤ schurBootstrapLambdaUpper := hlam.2
      _ ≤ (130914 / 100000 : ℝ) := by
        norm_num [schurBootstrapLambdaUpper]

  have hlevelOne := schurBootstrap_levelOne_state_box lam hlam

  have ha1Lower : (123569 / 10 ^ 7 : ℝ) ≤ a1 := by
    have hExact :
        (1235695422588800493636603471580679174544749349869 /
          10 ^ 50 : ℝ) ≤ a1 := by
      simpa [a1] using hlevelOne.1.1
    exact le_trans (by norm_num) hExact

  have ha1Upper : a1 ≤ (123570 / 10 ^ 7 : ℝ) := by
    have hExact :
        a1 ≤
          (1235695422588800493636603471580679433299227360878 /
            10 ^ 50 : ℝ) := by
      simpa [a1] using hlevelOne.1.2
    exact le_trans hExact (by norm_num)

  have hb1Lower : -(871030 / 10 ^ 7 : ℝ) ≤ b1 := by
    have hExact :
        -(8710298126456400450881962728061450813934618792872 /
          10 ^ 50 : ℝ) ≤ b1 := by
      simpa [b1] using hlevelOne.2.1
    exact le_trans (by norm_num) hExact

  have hb1Upper : b1 ≤ -(871029 / 10 ^ 7 : ℝ) := by
    have hExact :
        b1 ≤
          -(8710298126456400450881962728061450802735668500291 /
            10 ^ 50 : ℝ) := by
      simpa [b1] using hlevelOne.2.2
    exact le_trans hExact (by norm_num)

  have hc1Lower : (142093 / 100000 : ℝ) ≤ c1 := by
    dsimp [c1, schurMidpointPivot]
    nlinarith [ha1Lower, hb1Upper, hparamLower]

  have hc1Upper : c1 ≤ (142096 / 100000 : ℝ) := by
    dsimp [c1, schurMidpointPivot]
    nlinarith [ha1Upper, hb1Lower, hparamUpper]

  have hc13Lower : (115962 / 100000 : ℝ) ≤ c13 := by
    dsimp [c13]
    linarith

  have hc13Upper : c13 ≤ (115966 / 100000 : ℝ) := by
    dsimp [c13]
    linarith

  have hc1Pos : 0 < c1 := by linarith
  have hc13Pos : 0 < c13 := by linarith
  have hden1Pos : 0 < c1 * c13 := mul_pos hc1Pos hc13Pos

  have hden1Upper : c1 * c13 ≤ (1649 / 1000 : ℝ) := by
    calc
      c1 * c13 ≤
          (142096 / 100000 : ℝ) * (115966 / 100000 : ℝ) :=
        mul_le_mul hc1Upper hc13Upper (le_of_lt hc13Pos) (by norm_num)
      _ ≤ (1649 / 1000 : ℝ) := by norm_num

  have hnum1Lower : (1508 / 1000 : ℝ) ≤ c1 - b1 := by
    dsimp [c1, schurMidpointPivot]
    nlinarith [ha1Lower, hb1Upper, hparamLower]

  have hrB1Lower : (91 / 100 : ℝ) ≤ rB1 := by
    dsimp [rB1]
    apply (le_div_iff₀ hden1Pos).2
    calc
      (91 / 100 : ℝ) * (c1 * c13) ≤
          (91 / 100 : ℝ) * (1649 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hden1Upper (by norm_num)
      _ ≤ (1508 / 1000 : ℝ) := by norm_num
      _ ≤ c1 - b1 := hnum1Lower

  have hb1MagLower : (871 / 10000 : ℝ) ≤ -b1 := by
    linarith [hb1Upper]

  have hb1SqLower : (3 / 400 : ℝ) ≤ b1 ^ 2 := by
    have hplus : 0 ≤ -b1 + (871 / 10000 : ℝ) := by
      linarith
    have hprod :=
      mul_nonneg
        (sub_nonneg.mpr hb1MagLower)
        hplus
    nlinarith [hprod]

  have hb2Step :
      b2 = schurNextOffDiagonal b1 c1 := by
    dsimp [b2, a1, b1, c1]
    rfl

  have hb2Formula : -b2 = b1 ^ 2 * rB1 := by
    rw [hb2Step]
    unfold schurNextOffDiagonal
    dsimp [rB1, c13]
    ring

  have hb2Product :
      (273 / 40000 : ℝ) ≤ b1 ^ 2 * rB1 := by
    calc
      (273 / 40000 : ℝ) =
          (3 / 400 : ℝ) * (91 / 100 : ℝ) := by norm_num
      _ ≤ b1 ^ 2 * (91 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right hb1SqLower (by norm_num)
      _ ≤ b1 ^ 2 * rB1 :=
        mul_le_mul_of_nonneg_left hrB1Lower (sq_nonneg b1)

  have hb2MagLower :
      (273 / 40000 : ℝ) ≤ -b2 := by
    rw [hb2Formula]
    exact hb2Product

  have hlevelTwo := schurBootstrap_levelTwo_state_box lam hlam

  have ha2Lower : -(1 / 1000 : ℝ) ≤ a2 := by
    have h := (abs_le.mp hlevelTwo.1).1
    simpa [a2] using h

  have ha2Upper : a2 ≤ (1 / 1000 : ℝ) := by
    have h := (abs_le.mp hlevelTwo.1).2
    simpa [a2] using h

  have hb2Upper : b2 ≤ 0 := by
    simpa [b2] using hlevelTwo.2.2

  have hc2Lower : (1307 / 1000 : ℝ) ≤ c2 := by
    dsimp [c2, schurMidpointPivot]
    nlinarith [ha2Lower, hb2Upper, hparamLower]

  have hc2Upper : c2 ≤ (33 / 25 : ℝ) := by
    dsimp [c2, schurMidpointPivot]
    nlinarith [ha2Upper, hb2MagLower, hparamUpper]

  have hc23Upper : c23 ≤ (33 / 25 : ℝ) := by
    dsimp [c23]
    linarith

  have hpiv := schurBootstrap_all_pivots_pos lam hlam 2

  have hc2Pos : 0 < c2 := by
    simpa [c2, a2, b2] using hpiv.1

  have hc23Pos : 0 < c23 := by
    simpa [c23, c2, a2, b2] using hpiv.2

  have hden2Pos : 0 < c2 * c23 := mul_pos hc2Pos hc23Pos

  have hden2Upper : c2 * c23 ≤ (33 / 25 : ℝ) ^ 2 := by
    calc
      c2 * c23 ≤ (33 / 25 : ℝ) * c23 :=
        mul_le_mul_of_nonneg_right hc2Upper (le_of_lt hc23Pos)
      _ ≤ (33 / 25 : ℝ) * (33 / 25 : ℝ) :=
        mul_le_mul_of_nonneg_left hc23Upper (by norm_num)
      _ = (33 / 25 : ℝ) ^ 2 := by ring

  have hnum2Lower : (1307 / 1000 : ℝ) ≤ c2 - b2 := by
    linarith [hc2Lower, hb2Upper]

  have hrB2Lower : (3 / 4 : ℝ) ≤ rB2 := by
    dsimp [rB2]
    apply (le_div_iff₀ hden2Pos).2
    calc
      (3 / 4 : ℝ) * (c2 * c23) ≤
          (3 / 4 : ℝ) * (33 / 25 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hden2Upper (by norm_num)
      _ ≤ (1307 / 1000 : ℝ) := by norm_num
      _ ≤ c2 - b2 := hnum2Lower

  have hb3Step :
      b3 = schurNextOffDiagonal b2 c2 := by
    dsimp [b3, a2, b2, c2]
    rfl

  have hb3Formula : -b3 = b2 ^ 2 * rB2 := by
    rw [hb3Step]
    unfold schurNextOffDiagonal
    dsimp [rB2, c23]
    ring

  have hb2SqLower :
      (273 / 40000 : ℝ) ^ 2 ≤ b2 ^ 2 := by
    have hplus : 0 ≤ -b2 + (273 / 40000 : ℝ) := by
      linarith [hb2MagLower]
    have hprod :=
      mul_nonneg
        (sub_nonneg.mpr hb2MagLower)
        hplus
    nlinarith [hprod]

  have hb3Product :
      (3 / 100000 : ℝ) ≤ b2 ^ 2 * rB2 := by
    calc
      (3 / 100000 : ℝ) ≤
          (273 / 40000 : ℝ) ^ 2 * (3 / 4 : ℝ) := by norm_num
      _ ≤ b2 ^ 2 * (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hb2SqLower (by norm_num)
      _ ≤ b2 ^ 2 * rB2 :=
        mul_le_mul_of_nonneg_left hrB2Lower (sq_nonneg b2)

  calc
    (3 / 100000 : ℝ) ≤ b2 ^ 2 * rB2 := hb3Product
    _ = -b3 := hb3Formula.symm

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- Explicit geometric growth bound for the relative off-diagonal
parameter derivative, starting at the level-three state. -/
theorem schurDerivTrajectory_offDiagonal_relative_ratio_geometric_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    |schurDerivativeOffDiagonal lam (3 + n) /
      (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2| ≤
      40014 * (4 : ℝ) ^ n - 14 := by
  have hb3neg :
      (schurBoundaryTrajectory lam (2 - lam, 1) 3).2 < 0 :=
    schurBootstrap_offDiagonal_negative lam hlam 3 (by omega)

  have hbase :=
    schurBootstrap_levelThree_offDiagonal_lower lam hlam

  have hb3mag :
      (3 / 100000 : ℝ) ≤
        |(schurBoundaryTrajectory lam (2 - lam, 1) 3).2| := by
    rw [abs_of_neg hb3neg]
    exact hbase

  have hUniform := schurDerivTrajectory_uniform_bounds lam hlam
  have hB3 :
      |schurDerivativeOffDiagonal lam 3| ≤ 1 :=
    hUniform.2 3

  have hden : 0 <
      |(schurBoundaryTrajectory lam (2 - lam, 1) 3).2| :=
    abs_pos.mpr (ne_of_lt hb3neg)

  have hbaseRatio :
      |schurDerivativeOffDiagonal lam 3 /
        (schurBoundaryTrajectory lam (2 - lam, 1) 3).2| ≤
        40000 := by
    rw [abs_div]
    apply (div_le_iff₀ hden).2
    nlinarith [hB3, hb3mag]

  induction n with
  | zero =>
      have hbaseBound :
          (40000 : ℝ) ≤ 40014 * (4 : ℝ) ^ 0 - 14 := by
        norm_num
      exact le_trans hbaseRatio hbaseBound
  | succ n ih =>
      have hstep :=
        schurDerivTrajectory_offDiagonal_relative_ratio_step_bound
          lam hlam (3 + n) (by omega)
      calc
        |schurDerivativeOffDiagonal lam (3 + (n + 1)) /
          (schurBoundaryTrajectory lam (2 - lam, 1)
            (3 + (n + 1))).2| ≤
            4 *
              |schurDerivativeOffDiagonal lam (3 + n) /
                (schurBoundaryTrajectory lam (2 - lam, 1)
                  (3 + n)).2| + 42 := by
          simpa [Nat.add_assoc] using hstep
        _ ≤ 4 * (40014 * (4 : ℝ) ^ n - 14) + 42 :=
          add_le_add
            (mul_le_mul_of_nonneg_left ih (by norm_num))
            (le_rfl)
        _ = 40014 * (4 : ℝ) ^ (n + 1) - 14 := by
          rw [pow_succ]
          ring

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- The off-diagonal Schur coefficient contracts quadratically
along the bootstrap trajectory from level three onward. -/
theorem schurBootstrap_offDiagonal_quadratic_contract
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) (hn : 3 ≤ n) :
    |(schurBoundaryTrajectory lam (2 - lam, 1) (n + 1)).2| ≤
      ((schurBoundaryTrajectory lam (2 - lam, 1) n).2) ^ 2 := by
  let state :=
    schurBoundaryTrajectory lam (2 - lam, 1) n
  let b : ℝ := state.2
  let c : ℝ := schurMidpointPivot state.1 b lam
  let bnext : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (n + 1)).2

  have hb : b < 0 := by
    dsimp [b, state]
    exact schurBootstrap_offDiagonal_negative lam hlam n (by omega)

  have hbnext : bnext < 0 := by
    dsimp [bnext]
    exact schurBootstrap_offDiagonal_negative lam hlam
      (n + 1) (by omega)

  have hFactors :=
    schurDerivativeFactors_bootstrap_tail lam hlam (n - 3)

  have hindex : 3 + (n - 3) = n := by omega

  have hQabs :
      |schurDerivativeQ b c| ≤ 1 := by
    simpa [b, c, state, hindex] using hFactors.2.1

  have hQupper : schurDerivativeQ b c ≤ 1 :=
    (abs_le.mp hQabs).2

  have hstateStep :
      bnext = schurNextOffDiagonal b c := by
    dsimp [bnext, b, c, state]
    rfl

  have hQformula :
      schurNextOffDiagonal b c =
        -b ^ 2 * schurDerivativeQ b c := by
    unfold schurNextOffDiagonal schurDerivativeQ
    ring

  have hAbsNext : |bnext| =
      b ^ 2 * schurDerivativeQ b c := by
    calc
      |bnext| = -bnext :=
        abs_of_nonpos (le_of_lt hbnext)
      _ = -schurNextOffDiagonal b c := by rw [hstateStep]
      _ = b ^ 2 * schurDerivativeQ b c := by
        rw [hQformula]
        ring

  change |bnext| ≤ b ^ 2
  rw [hAbsNext]
  calc
    b ^ 2 * schurDerivativeQ b c ≤ b ^ 2 * (1 : ℝ) :=
      mul_le_mul_of_nonneg_left hQupper (sq_nonneg b)
    _ = b ^ 2 := by ring

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- Quadratic contraction improves the geometric decay of the
off-diagonal state uniformly on the bootstrap interval. -/
theorem schurDerivative_state_offDiagonal_quadratic_geometric_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2| ≤
      (1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n := by
  have hbase := schurDerivative_state_offDiagonal_geometric_bound
    lam hlam 0
  have hbase' :
      |(schurBoundaryTrajectory lam (2 - lam, 1) 3).2| ≤
        (1 / 20000 : ℝ) := by
    simpa using hbase

  induction n with
  | zero =>
      simpa using hbase'
  | succ n ih =>
      let b :=
        (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
      let bnext :=
        (schurBoundaryTrajectory lam (2 - lam, 1) (3 + (n + 1))).2

      have hstep :=
        schurBootstrap_offDiagonal_quadratic_contract
          lam hlam (3 + n) (by omega)

      have hstep' : |bnext| ≤ |b| ^ 2 := by
        simpa [b, bnext, Nat.add_assoc, sq_abs] using hstep

      have hrpow : (1 / 16 : ℝ) ^ n ≤ 1 := by
        calc
          (1 / 16 : ℝ) ^ n ≤ (1 : ℝ) ^ n := by
            gcongr
            norm_num
          _ = 1 := by simp

      have hxnonneg :
          0 ≤ (1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n := by
        positivity

      have hxsmall :
          (1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n ≤
            (1 / 16 : ℝ) := by
        calc
          (1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n ≤
              (1 / 20000 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hrpow (by norm_num)
          _ ≤ (1 / 16 : ℝ) := by norm_num

      have hquad :
          ((1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n) ^ 2 ≤
            (1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (n + 1) := by
        calc
          ((1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n) ^ 2 =
              ((1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n) *
                ((1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n) := by ring
          _ ≤ ((1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n) *
                (1 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_left hxsmall hxnonneg
          _ = (1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (n + 1) := by
            rw [pow_succ]
            ring

      have hpowmono :
          |b| ^ 2 ≤
            ((1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n) ^ 2 := by
        have hmul :
            0 ≤
              ((1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n - |b|) *
                ((1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n + |b|) :=
          mul_nonneg
            (sub_nonneg.mpr ih)
            (add_nonneg hxnonneg (abs_nonneg b))
        nlinarith

      calc
        |bnext| ≤ |b| ^ 2 := hstep'
        _ ≤ ((1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ n) ^ 2 :=
          hpowmono
        _ ≤ (1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (n + 1) :=
          hquad

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- The root increment, normalized by the current off-diagonal
Schur coefficient, converges to twice the reciprocal limiting
diagonal parameter derivative. -/
theorem schurBootstrapA1AtLevel_rootSequence_increment_over_state_tendsto :
    Tendsto
      (fun n : ℕ =>
        ((schurBootstrapA1AtLevel_rootSequence (n + 1)).1 -
          (schurBootstrapA1AtLevel_rootSequence n).1) /
        (schurBoundaryTrajectory
          (schurBootstrapA1AtLevel_rootSequence n).1
          (2 - (schurBootstrapA1AtLevel_rootSequence n).1, 1)
          (6 + n)).2)
      atTop
      (𝓝 (2 / schurDerivativeDiagonal_limit
        schurBootstrapA1AtLevel_rootLimit)) := by
  let r : ℕ → ℝ :=
    fun n => (schurBootstrapA1AtLevel_rootSequence n).1
  let b : ℕ → ℝ :=
    fun n =>
      (schurBoundaryTrajectory (r n) (2 - r n, 1) (6 + n)).2
  let xi : ℕ → ℝ :=
    schurBootstrapA1AtLevel_rootStep_meanValuePoint
  let d : ℕ → ℝ :=
    fun n =>
      schurDerivativeDiagonal (xi n) (6 + (n + 1)) +
        2 * schurDerivativeOffDiagonal (xi n) (6 + (n + 1))
  let delta : ℕ → ℝ := fun n => r (n + 1) - r n
  let den : ℕ → ℝ := fun n => r n - 2 * b n
  let L : ℝ := schurBootstrapA1AtLevel_rootLimit
  let A : ℝ := schurDerivativeDiagonal_limit L
  let bound : ℕ → ℝ :=
    fun n => (1 / 20000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3)

  have hr : Tendsto r atTop (𝓝 L) := by
    simpa [r, L] using
      schurBootstrapA1AtLevel_rootSequence_tendsto_rootLimit

  have hmem : ∀ n, r n ∈
      Set.Icc schurBootstrapLambdaLower schurBootstrapLambdaUpper := by
    intro n
    simpa [r] using
      (schurBootstrapA1AtLevel_rootSequence n).property.1

  have hwindow := schurBootstrapEndpoints_in_parameter_window

  have hLlower :
      (1309 / 1000 : ℝ) ≤ L :=
    le_trans hwindow.1 schurBootstrapA1AtLevel_rootLimit_mem.1

  have hLpos : 0 < L :=
    lt_of_lt_of_le (by norm_num) hLlower

  have hrpos : ∀ n, 0 < r n := by
    intro n
    have hlow :
        (1309 / 1000 : ℝ) ≤ r n :=
      le_trans hwindow.1 (hmem n).1
    exact lt_of_lt_of_le (by norm_num) hlow

  have hbneg : ∀ n, b n < 0 := by
    intro n
    exact schurBootstrap_offDiagonal_negative
      (r n) (hmem n) (6 + n) (by omega)

  have hbBound : ∀ n, |b n| ≤ bound n := by
    intro n
    have h :=
      schurDerivative_state_offDiagonal_geometric_bound
        (r n) (hmem n) (n + 3)
    have hindex : 3 + (n + 3) = 6 + n := by omega
    rw [hindex] at h
    simpa [b, r, bound] using h

  have hpow :
      Tendsto
        (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 3))
        atTop (𝓝 (0 : ℝ)) := by
    exact
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 3)

  have hbound : Tendsto bound atTop (𝓝 (0 : ℝ)) := by
    simpa [bound] using
      (tendsto_const_nhds.mul hpow)

  have hboundNeg :
      Tendsto (fun n => -bound n) atTop (𝓝 (0 : ℝ)) := by
    simpa using hbound.neg

  have hb : Tendsto b atTop (𝓝 (0 : ℝ)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hbound.eventually (gt_mem_nhds hε)] with n hn
    calc
      dist (b n) (0 : ℝ) = |b n| := by
        rw [Real.dist_eq]
        simp
      _ ≤ bound n := hbBound n
      _ < ε := hn

  have h2b : Tendsto (fun n => 2 * b n)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul hb

  have hden : Tendsto den atTop (𝓝 L) := by
    simpa [den] using hr.sub h2b

  have h2r : Tendsto (fun n => 2 * r n)
      atTop (𝓝 (2 * L)) := by
    simpa using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul hr

  have hLne : L ≠ 0 := ne_of_gt hLpos

  have hfirst :
      Tendsto (fun n => (2 * r n) / den n)
        atTop (𝓝 (2 : ℝ)) := by
    have h := h2r.div hden hLne
    have hfun :
        (fun n : ℕ => (2 * r n) / den n) =
          (fun n : ℕ => 2 * r n) / den := by
      funext n
      rfl
    rw [hfun]
    have hlim : (2 * L) / L = 2 := by
      field_simp [hLne]
    rw [hlim] at h
    exact h

  have hD : Tendsto d atTop (𝓝 A) := by
    simpa [d, xi, A, L] using
      schurBootstrapA1AtLevel_rootStep_meanValuePoint_derivative_tendsto

  have hAneg : A < 0 := by
    have h :=
      schurDerivativeDiagonal_limit_lt_neg_half
        L schurBootstrapA1AtLevel_rootLimit_mem
    dsimp [A, L] at h
    linarith

  have hAne : A ≠ 0 := ne_of_lt hAneg

  have hquot :
      Tendsto
        (fun n => ((2 * r n) / den n) / d n)
        atTop (𝓝 (2 / A)) :=
    hfirst.div hD hAne

  have hid : ∀ n, delta n * d n =
      2 * b n * r n / den n := by
    intro n
    simpa [delta, d, r, b, den, xi] using
      schurBootstrapA1AtLevel_rootStep_increment_identity n

  have hdenpos : ∀ n, 0 < den n := by
    intro n
    dsimp [den]
    linarith [hrpos n, hbneg n]

  have hdne : ∀ n, d n ≠ 0 := by
    intro n
    have hnum :
        2 * b n * r n ≠ 0 := by
      exact mul_ne_zero
        (mul_ne_zero (by norm_num) (ne_of_lt (hbneg n)))
        (ne_of_gt (hrpos n))
    have hratio :
        2 * b n * r n / den n ≠ 0 :=
      div_ne_zero hnum (ne_of_gt (hdenpos n))
    intro hz
    apply hratio
    simpa [hz] using (hid n).symm

  have hmul : ∀ n,
      delta n * d n * den n = 2 * b n * r n := by
    intro n
    calc
      delta n * d n * den n =
          (2 * b n * r n / den n) * den n := by
            rw [hid]
      _ = 2 * b n * r n := by
            field_simp [ne_of_gt (hdenpos n)]

  have hratioEq : ∀ n,
      delta n / b n = ((2 * r n) / den n) / d n := by
    intro n
    field_simp [
      ne_of_lt (hbneg n),
      ne_of_gt (hdenpos n),
      hdne n
    ]
    nlinarith [hmul n]

  have hfun :
      (fun n => delta n / b n) =
        (fun n => ((2 * r n) / den n) / d n) := by
    funext n
    exact hratioEq n

  have hresult :
      Tendsto (fun n => delta n / b n)
        atTop (𝓝 (2 / A)) := by
    rw [hfun]
    exact hquot

  simpa [delta, b, r, den, d, xi, A, L] using hresult

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap


/-- Every normalized selected-root increment is bounded by five.
The bound follows from a finite-level negative estimate for the
mean-value derivative, not merely from convergence. -/
theorem schurBootstrapA1AtLevel_rootSequence_increment_over_state_lt_five :
    ∀ n : ℕ,
      |((schurBootstrapA1AtLevel_rootSequence (n + 1)).1 -
          (schurBootstrapA1AtLevel_rootSequence n).1) /
        (schurBoundaryTrajectory
          (schurBootstrapA1AtLevel_rootSequence n).1
          (2 - (schurBootstrapA1AtLevel_rootSequence n).1, 1)
          (6 + n)).2| < 5 := by
  let r : ℕ → ℝ :=
    fun n => (schurBootstrapA1AtLevel_rootSequence n).1
  let b : ℕ → ℝ :=
    fun n =>
      (schurBoundaryTrajectory (r n) (2 - r n, 1) (6 + n)).2
  let xi : ℕ → ℝ :=
    schurBootstrapA1AtLevel_rootStep_meanValuePoint
  let d : ℕ → ℝ :=
    fun n =>
      schurDerivativeDiagonal (xi n) (6 + (n + 1)) +
        2 * schurDerivativeOffDiagonal (xi n) (6 + (n + 1))
  let delta : ℕ → ℝ := fun n => r (n + 1) - r n
  let den : ℕ → ℝ := fun n => r n - 2 * b n

  have hmem : ∀ n, r n ∈
      Set.Icc schurBootstrapLambdaLower schurBootstrapLambdaUpper := by
    intro n
    simpa [r] using
      (schurBootstrapA1AtLevel_rootSequence n).property.1
  have hrpos : ∀ n, 0 < r n := by
    intro n
    have hwindow := schurBootstrapEndpoints_in_parameter_window
    have hlow :
        (1309 / 1000 : ℝ) ≤ r n :=
      le_trans hwindow.1 (hmem n).1
    exact lt_of_lt_of_le (by norm_num) hlow
  have hbneg : ∀ n, b n < 0 := by
    intro n
    exact schurBootstrap_offDiagonal_negative
      (r n) (hmem n) (6 + n) (by omega)
  have hdenpos : ∀ n, 0 < den n := by
    intro n
    dsimp [den]
    linarith [hrpos n, hbneg n]

  have hdneg : ∀ n, d n < -(49 / 100 : ℝ) := by
    intro n
    have hxi :
        xi n ∈ Set.Icc schurBootstrapLambdaLower
          schurBootstrapLambdaUpper :=
      schurBootstrapA1AtLevel_rootStep_meanValuePoint_mem_bootstrap n
    have hdiag :=
      schurDerivativeDiagonal_finite_level_upper_bound
        (xi n) hxi (n + 1)
    have hoff0 :=
      schurDerivativeOffDiagonal_tail_bound
        (xi n) hxi (n + 3)
    have hoffIndex :
        3 + ((n + 3) + 1) = 6 + (n + 1) := by omega
    rw [hoffIndex] at hoff0
    have hpow : (1 / 2 : ℝ) ^ (n + 3) ≤ 1 := by
      exact pow_le_one₀
        (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hoff :
        |schurDerivativeOffDiagonal (xi n) (6 + (n + 1))| ≤
          (1 / 8000 : ℝ) := by
      calc
        |schurDerivativeOffDiagonal (xi n) (6 + (n + 1))| ≤
            (1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3) := by
              simpa [Nat.add_assoc] using hoff0
        _ ≤ (1 / 8000 : ℝ) := by
          simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left hpow
              (by norm_num : (0 : ℝ) ≤ (1 / 8000 : ℝ)))
    dsimp [d]
    have hoffUpper :=
      (abs_le.mp hoff).2
    linarith

  have hid : ∀ n, delta n * d n =
      2 * b n * r n / den n := by
    intro n
    simpa [delta, d, r, b, den, xi] using
      schurBootstrapA1AtLevel_rootStep_increment_identity n

  have hdne : ∀ n, d n ≠ 0 := by
    intro n
    exact ne_of_lt
      (lt_trans (hdneg n)
        (by norm_num : -(49 / 100 : ℝ) < 0))

  have hmul : ∀ n,
      delta n * d n * den n = 2 * b n * r n := by
    intro n
    calc
      delta n * d n * den n =
          (2 * b n * r n / den n) * den n := by
            rw [hid]
      _ = 2 * b n * r n := by
            field_simp [ne_of_gt (hdenpos n)]

  have hratioEq : ∀ n,
      delta n / b n = ((2 * r n) / den n) / d n := by
    intro n
    field_simp [
      ne_of_lt (hbneg n),
      ne_of_gt (hdenpos n),
      hdne n
    ]
    nlinarith [hmul n]

  have hnumeratorPos : ∀ n, 0 < (2 * r n) / den n := by
    intro n
    exact div_pos (mul_pos (by norm_num) (hrpos n)) (hdenpos n)
  have hnumeratorLtTwo : ∀ n, (2 * r n) / den n < 2 := by
    intro n
    apply (div_lt_iff₀ (hdenpos n)).2
    dsimp [den]
    nlinarith [hbneg n, hrpos n]

  intro n
  have hratioAbs :
      |delta n / b n| =
        ((2 * r n) / den n) / |d n| := by
    calc
      |delta n / b n| =
          |((2 * r n) / den n) / d n| := by
            rw [hratioEq n]
      _ = |(2 * r n) / den n| / |d n| := by
            rw [abs_div]
      _ = ((2 * r n) / den n) / |d n| := by
            rw [abs_of_pos (hnumeratorPos n)]
  have hdnegZero : d n < 0 :=
    lt_trans (hdneg n) (by norm_num)
  have hdenAbs :
      (49 / 100 : ℝ) < |d n| := by
    rw [abs_of_neg hdnegZero]
    linarith [hdneg n]
  rw [hratioAbs]
  apply (div_lt_iff₀
    (lt_trans (by norm_num : (0 : ℝ) < 49 / 100) hdenAbs)).2
  nlinarith [hnumeratorLtTwo n, hdenAbs]


end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- The off-diagonal Schur coefficient at a fixed level is asymptotically
unchanged when the parameter moves between consecutive selected roots. -/
noncomputable def schurBootstrapA1AtLevel_offDiagonal_root_parameter_ratio
    (n : ℕ) : ℝ :=
  (schurBoundaryTrajectory
    (schurBootstrapA1AtLevel_rootSequence (n + 1)).1
    (2 - (schurBootstrapA1AtLevel_rootSequence (n + 1)).1, 1)
    (7 + n)).2 /
  (schurBoundaryTrajectory
    (schurBootstrapA1AtLevel_rootSequence n).1
    (2 - (schurBootstrapA1AtLevel_rootSequence n).1, 1)
    (7 + n)).2

/-- Explicit envelope for the change in a fixed-level off-diagonal
Schur coefficient when the parameter moves between consecutive roots. -/
noncomputable def schurBootstrapA1AtLevel_offDiagonal_root_parameter_error (n : ℕ) : ℝ :=
  (40014 * (4 : ℝ) ^ 4 * (5 / 20000 : ℝ) * (1 / 16 : ℝ) ^ 3) *
    (1 / 4 : ℝ) ^ n

/-- The parameter-stability ratio converges to one, with an explicit
exponential envelope obtained from the logarithmic mean-value estimate. -/
theorem schurBootstrapA1AtLevel_offDiagonal_root_parameter_ratio_tendsto_one :
    Tendsto schurBootstrapA1AtLevel_offDiagonal_root_parameter_ratio
      atTop (𝓝 1) ∧
    (∀ n : ℕ,
      |schurBootstrapA1AtLevel_offDiagonal_root_parameter_ratio n - 1| ≤
        Real.exp (schurBootstrapA1AtLevel_offDiagonal_root_parameter_error n) -
          Real.exp (-(schurBootstrapA1AtLevel_offDiagonal_root_parameter_error n))) := by
  let S : Set ℝ :=
    Set.Icc schurBootstrapLambdaLower schurBootstrapLambdaUpper
  let r : ℕ → ℝ :=
    fun n => (schurBootstrapA1AtLevel_rootSequence n).1
  let coeff : ℕ → ℝ → ℝ :=
    fun n x =>
      (schurBoundaryTrajectory x (2 - x, 1) (7 + n)).2
  let logCoeff : ℕ → ℝ → ℝ :=
    fun n x => Real.log (-(coeff n x))
  let logDeriv : ℕ → ℝ → ℝ :=
    fun n x => schurDerivativeOffDiagonal x (7 + n) / coeff n x
  let step : ℕ → ℝ := fun n => r (n + 1) - r n
  let logDelta : ℕ → ℝ :=
    fun n => logCoeff n (r (n + 1)) - logCoeff n (r n)
  let rootCoeff : ℕ → ℝ :=
    fun n => (schurBoundaryTrajectory
      (r n) (2 - r n, 1) (6 + n)).2
  let K : ℕ → ℝ :=
    fun n => 40014 * (4 : ℝ) ^ (n + 4) - 14
  let C : ℝ :=
    40014 * (4 : ℝ) ^ 4 * (5 / 20000 : ℝ) * (1 / 16 : ℝ) ^ 3
  let error : ℕ → ℝ := fun n => C * (1 / 4 : ℝ) ^ n

  have hmem : ∀ n, r n ∈ S := by
    intro n
    simpa [r, S] using
      (schurBootstrapA1AtLevel_rootSequence n).property.1

  have hstrict : ∀ n, r n < r (n + 1) := by
    intro n
    simpa [r] using
      schurBootstrapA1AtLevel_rootSequence_strictMono
        (Nat.lt_succ_self n)

  have hstepPos : ∀ n, 0 < step n := by
    intro n
    exact sub_pos.mpr (hstrict n)

  have hcoeffNeg (n : ℕ) (x : ℝ) (hx : x ∈ S) :
      coeff n x < 0 := by
    exact schurBootstrap_offDiagonal_negative
      x hx (7 + n) (by omega)

  have hlogDeriv (n : ℕ) (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (logCoeff n) (logDeriv n x) x := by
    have htrajectory :=
      schurBoundaryTrajectory_hasDerivAt_bootstrap x hx (7 + n)
    have hnegative := hcoeffNeg n x hx
    have hnonzero : -(coeff n x) ≠ 0 :=
      ne_of_gt (neg_pos.mpr hnegative)
    have h := htrajectory.2.neg.log hnonzero
    simpa [logCoeff, logDeriv, coeff, schurDerivativeOffDiagonal] using h

  have hlogBound : ∀ n, |logDelta n| ≤ K n * step n := by
    intro n
    have hab : r n < r (n + 1) := hstrict n
    have hcont :
        ContinuousOn (logCoeff n)
          (Set.Icc (r n) (r (n + 1))) := by
      intro x hx
      have hxS : x ∈ S := by
        constructor
        · exact le_trans (hmem n).1 hx.1
        · exact le_trans hx.2 (hmem (n + 1)).2
      exact (hlogDeriv n x hxS).continuousAt.continuousWithinAt
    have hderiv :
        ∀ x ∈ Set.Ioo (r n) (r (n + 1)),
          HasDerivAt (logCoeff n) (logDeriv n x) x := by
      intro x hx
      have hxS : x ∈ S := by
        constructor
        · exact le_trans (hmem n).1 hx.1.le
        · exact le_trans hx.2.le (hmem (n + 1)).2
      exact hlogDeriv n x hxS
    obtain ⟨ξ, hξ, hξslope⟩ :=
      exists_hasDerivAt_eq_slope
        (logCoeff n) (logDeriv n) hab hcont hderiv
    have hξmem : ξ ∈ S := by
      constructor
      · exact le_trans (hmem n).1 hξ.1.le
      · exact le_trans hξ.2.le (hmem (n + 1)).2
    have hrelative :=
      schurDerivTrajectory_offDiagonal_relative_ratio_geometric_bound
        ξ hξmem (n + 4)
    have hindex : 3 + (n + 4) = 7 + n := by omega
    rw [hindex] at hrelative
    have hK : |logDeriv n ξ| ≤ K n := by
      simpa [logDeriv, coeff] using hrelative
    have hslope :
        logDeriv n ξ = logDelta n / step n := by
      simpa [logDeriv, logDelta, step, logCoeff, coeff, r] using
        hξslope
    have hlogEq :
        logDelta n = logDeriv n ξ * step n := by
      calc
        logDelta n =
            (logDelta n / step n) * step n := by
              field_simp [ne_of_gt (hstepPos n)]
        _ = logDeriv n ξ * step n := by rw [← hslope]
    calc
      |logDelta n| = |logDeriv n ξ| * step n := by
        rw [hlogEq, abs_mul, abs_of_pos (hstepPos n)]
      _ ≤ K n * step n :=
        mul_le_mul_of_nonneg_right hK (le_of_lt (hstepPos n))

  have hrootCoeffNeg (n : ℕ) : rootCoeff n < 0 := by
    exact schurBootstrap_offDiagonal_negative
      (r n) (hmem n) (6 + n) (by omega)

  have hrootCoeffBound (n : ℕ) :
      |rootCoeff n| ≤
        (1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (n + 3) := by
    have h :=
      schurDerivative_state_offDiagonal_quadratic_geometric_bound
        (r n) (hmem n) (n + 3)
    have hindex : 3 + (n + 3) = 6 + n := by omega
    rw [hindex] at h
    simpa [rootCoeff] using h

  have hstepBound : ∀ n : ℕ,
      step n ≤
        (5 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (n + 3) := by
    intro n
    have hn :
        |((schurBootstrapA1AtLevel_rootSequence (n + 1)).1 -
            (schurBootstrapA1AtLevel_rootSequence n).1) /
          (schurBoundaryTrajectory
            (schurBootstrapA1AtLevel_rootSequence n).1
            (2 - (schurBootstrapA1AtLevel_rootSequence n).1, 1)
            (6 + n)).2| < 5 :=
      schurBootstrapA1AtLevel_rootSequence_increment_over_state_lt_five n
    have hratio : |step n| / |rootCoeff n| < 5 := by
      simpa [step, rootCoeff, r, abs_div] using hn
    have hmul :
        |step n| < 5 * |rootCoeff n| :=
      (div_lt_iff₀ (abs_pos.mpr (ne_of_lt (hrootCoeffNeg n)))).mp hratio
    have hstepAbs : |step n| = step n :=
      abs_of_pos (hstepPos n)
    rw [hstepAbs] at hmul
    have hbound :
        5 * |rootCoeff n| ≤
          (5 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (n + 3) := by
      calc
        5 * |rootCoeff n| ≤
            5 * ((1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (n + 3)) :=
          mul_le_mul_of_nonneg_left
            (hrootCoeffBound n)
            (show (0 : ℝ) ≤ 5 by norm_num)
        _ = (5 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (n + 3) := by
          ring
    exact le_of_lt (lt_of_lt_of_le hmul hbound)

  have hpowerProduct (n : ℕ) :
      (4 : ℝ) ^ (n + 4) * (1 / 16 : ℝ) ^ (n + 3) =
        (4 : ℝ) ^ 4 * (1 / 16 : ℝ) ^ 3 *
          (1 / 4 : ℝ) ^ n := by
    rw [show n + 4 = 4 + n by omega,
      show n + 3 = 3 + n by omega,
      pow_add, pow_add]
    calc
      (4 : ℝ) ^ 4 * (4 : ℝ) ^ n *
          ((1 / 16 : ℝ) ^ 3 * (1 / 16 : ℝ) ^ n) =
        ((4 : ℝ) ^ 4 * (1 / 16 : ℝ) ^ 3) *
          ((4 : ℝ) ^ n * (1 / 16 : ℝ) ^ n) := by ring
      _ = (4 : ℝ) ^ 4 * (1 / 16 : ℝ) ^ 3 *
          (1 / 4 : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num

  have hKupper (n : ℕ) :
      K n ≤ 40014 * (4 : ℝ) ^ (n + 4) := by
    dsimp [K]
    linarith

  have hKstep (n : ℕ) (hn :
      step n ≤ (5 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (n + 3)) :
      K n * step n ≤ error n := by
    calc
      K n * step n ≤
          (40014 * (4 : ℝ) ^ (n + 4)) * step n :=
        mul_le_mul_of_nonneg_right (hKupper n)
          (le_of_lt (hstepPos n))
      _ ≤
          (40014 * (4 : ℝ) ^ (n + 4)) *
            ((5 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (n + 3)) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = error n := by
        dsimp [error, C]
        calc
          40014 * (4 : ℝ) ^ (n + 4) *
              ((5 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (n + 3)) =
            40014 * (5 / 20000 : ℝ) *
              ((4 : ℝ) ^ (n + 4) * (1 / 16 : ℝ) ^ (n + 3)) := by
                ring
          _ = 40014 * (4 : ℝ) ^ 4 * (5 / 20000 : ℝ) *
              (1 / 16 : ℝ) ^ 3 * (1 / 4 : ℝ) ^ n := by
                rw [hpowerProduct n]
                ring

  have hpower :
      Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)

  have herror : Tendsto error atTop (𝓝 (0 : ℝ)) := by
    simpa [error] using (tendsto_const_nhds.mul hpower)

  have hlogDelta : Tendsto logDelta atTop (𝓝 (0 : ℝ)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [herror.eventually (gt_mem_nhds hε)] with n hnerror
    have hbound : |logDelta n| ≤ error n :=
      le_trans (hlogBound n) (hKstep n (hstepBound n))
    calc
      dist (logDelta n) (0 : ℝ) = |logDelta n| := by
        rw [Real.dist_eq]
        simp
      _ ≤ error n := hbound
      _ < ε := hnerror

  have hexp :
      Tendsto (fun n => Real.exp (logDelta n))
        atTop (𝓝 (1 : ℝ)) := by
    have h :
        Tendsto Real.exp (𝓝 (0 : ℝ)) (𝓝 (Real.exp 0)) :=
      Real.continuous_exp.continuousAt
    have hcomp :
        Tendsto (fun n => Real.exp (logDelta n))
          atTop (𝓝 (Real.exp 0)) := by
      exact h.comp hlogDelta
    simpa using hcomp

  let ratio : ℕ → ℝ :=
    schurBootstrapA1AtLevel_offDiagonal_root_parameter_ratio

  have hexpEq (n : ℕ) :
      Real.exp (logDelta n) = ratio n := by
    have hnew := hcoeffNeg n (r (n + 1)) (hmem (n + 1))
    have hold := hcoeffNeg n (r n) (hmem n)
    calc
      Real.exp (logDelta n) =
          Real.exp
            (Real.log (-(coeff n (r (n + 1))) ) -
              Real.log (-(coeff n (r n)))) := by
            rfl
      _ = Real.exp (Real.log (-(coeff n (r (n + 1)))) ) /
            Real.exp (Real.log (-(coeff n (r n)))) := by
            rw [Real.exp_sub]
      _ = (-coeff n (r (n + 1))) / (-coeff n (r n)) := by
            rw [Real.exp_log (neg_pos.mpr hnew),
              Real.exp_log (neg_pos.mpr hold)]
      _ = ratio n := by
            dsimp [ratio, coeff, r,
              schurBootstrapA1AtLevel_offDiagonal_root_parameter_ratio]
            simp

  have hratio : Tendsto ratio atTop (𝓝 (1 : ℝ)) := by
    simpa only [hexpEq] using hexp

  have hratioBound : ∀ n, |ratio n - 1| ≤
      Real.exp (error n) - Real.exp (-error n) := by
    intro n
    have hlog := hlogBound n
    have hlogError : |logDelta n| ≤ error n :=
      le_trans hlog (hKstep n (hstepBound n))
    have hlogIcc := abs_le.mp hlogError
    have herr : 0 ≤ error n := by
      dsimp [error, C]
      positivity
    have hratioLower :
        Real.exp (-error n) ≤ ratio n := by
      calc
        Real.exp (-error n) ≤ Real.exp (logDelta n) :=
          Real.exp_le_exp.mpr hlogIcc.1
        _ = ratio n := hexpEq n
    have hratioUpper :
        ratio n ≤ Real.exp (error n) := by
      calc
        ratio n = Real.exp (logDelta n) := (hexpEq n).symm
        _ ≤ Real.exp (error n) :=
          Real.exp_le_exp.mpr hlogIcc.2
    have honeLower : Real.exp (-error n) ≤ (1 : ℝ) := by
      calc
        Real.exp (-error n) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (by linarith)
        _ = 1 := by simp
    have honeUpper : (1 : ℝ) ≤ Real.exp (error n) := by
      calc
        (1 : ℝ) = Real.exp 0 := by simp
        _ ≤ Real.exp (error n) :=
          Real.exp_le_exp.mpr (by linarith)
    rw [abs_le]
    constructor <;> linarith

  refine ⟨?_, ?_⟩
  · simpa [ratio, coeff, r,
      schurBootstrapA1AtLevel_offDiagonal_root_parameter_ratio] using hratio
  · intro n
    simpa [ratio, error, C,
      schurBootstrapA1AtLevel_offDiagonal_root_parameter_ratio,
      schurBootstrapA1AtLevel_offDiagonal_root_parameter_error] using
      hratioBound n

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- The consecutive selected A1 roots satisfy the quadratic shift law. -/
theorem schurBootstrapA1AtLevel_rootSequence_quadratic_shift_tendsto :
    Tendsto
      (fun n : ℕ =>
        ((schurBootstrapA1AtLevel_rootSequence (n + 2)).1 -
          (schurBootstrapA1AtLevel_rootSequence (n + 1)).1) /
        (((schurBootstrapA1AtLevel_rootSequence (n + 1)).1 -
          (schurBootstrapA1AtLevel_rootSequence n).1) ^ 2))
      atTop
      (𝓝 (-(schurDerivativeDiagonal_limit
        schurBootstrapA1AtLevel_rootLimit) /
        (2 * schurBootstrapA1AtLevel_rootLimit))) := by
  let r : ℕ → ℝ :=
    fun n => (schurBootstrapA1AtLevel_rootSequence n).1
  let b : ℕ → ℝ :=
    fun n =>
      (schurBoundaryTrajectory (r n) (2 - r n, 1) (6 + n)).2
  let a : ℕ → ℝ :=
    fun n =>
      (schurBoundaryTrajectory (r n) (2 - r n, 1) (6 + n)).1
  let c : ℕ → ℝ :=
    fun n => schurMidpointPivot (a n) (b n) (r n)
  let oldCoeff : ℕ → ℝ :=
    fun n => (schurBoundaryTrajectory (r n) (2 - r n, 1) (7 + n)).2
  let newCoeff : ℕ → ℝ :=
    fun n =>
      (schurBoundaryTrajectory (r (n + 1))
        (2 - r (n + 1), 1) (7 + n)).2
  let delta : ℕ → ℝ := fun n => r (n + 1) - r n
  let L : ℝ := schurBootstrapA1AtLevel_rootLimit
  let A : ℝ := schurDerivativeDiagonal_limit L
  let bound : ℕ → ℝ :=
    fun n => (1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (n + 3)

  have hmem : ∀ n, r n ∈
      Set.Icc schurBootstrapLambdaLower schurBootstrapLambdaUpper := by
    intro n
    simpa [r] using
      (schurBootstrapA1AtLevel_rootSequence n).property.1

  have hwindow := schurBootstrapEndpoints_in_parameter_window

  have hLlower : (1309 / 1000 : ℝ) ≤ L :=
    le_trans hwindow.1 schurBootstrapA1AtLevel_rootLimit_mem.1

  have hLpos : 0 < L :=
    lt_of_lt_of_le (by norm_num) hLlower

  have hLne : L ≠ 0 := ne_of_gt hLpos

  have hrLower : ∀ n, (1309 / 1000 : ℝ) ≤ r n := by
    intro n
    exact le_trans hwindow.1 (hmem n).1

  have hrge1 : ∀ n, 1 ≤ r n := by
    intro n
    have h := hrLower n
    norm_num at h ⊢
    linarith

  have hR : Tendsto r atTop (𝓝 L) := by
    simpa [r, L] using
      schurBootstrapA1AtLevel_rootSequence_tendsto_rootLimit

  have hbNeg : ∀ n, b n < 0 := by
    intro n
    exact schurBootstrap_offDiagonal_negative
      (r n) (hmem n) (6 + n) (by omega)

  have hbBound : ∀ n, |b n| ≤ bound n := by
    intro n
    have h :=
      schurDerivative_state_offDiagonal_quadratic_geometric_bound
        (r n) (hmem n) (n + 3)
    have hindex : 3 + (n + 3) = 6 + n := by omega
    rw [hindex] at h
    simpa [b, bound] using h

  have hpow :
      Tendsto (fun n : ℕ => (1 / 16 : ℝ) ^ (n + 3))
        atTop (𝓝 (0 : ℝ)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 3)

  have hbound : Tendsto bound atTop (𝓝 (0 : ℝ)) := by
    simpa [bound] using (tendsto_const_nhds.mul hpow)

  have hB : Tendsto b atTop (𝓝 (0 : ℝ)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hbound.eventually (gt_mem_nhds hε)] with n hn
    calc
      dist (b n) (0 : ℝ) = |b n| := by
        rw [Real.dist_eq]
        simp
      _ ≤ bound n := hbBound n
      _ < ε := hn

  have hAneg : A < -(1 / 2 : ℝ) := by
    simpa [A, L] using
      schurDerivativeDiagonal_limit_lt_neg_half
        L schurBootstrapA1AtLevel_rootLimit_mem

  have hAne : A ≠ 0 :=
    ne_of_lt (lt_trans hAneg (by norm_num : (-(1 / 2 : ℝ)) < 0))

  have hroot : ∀ n, schurBootstrapA1AtLevel (r n) n = 0 := by
    intro n
    simpa [r] using
      (schurBootstrapA1AtLevel_rootSequence n).property.2

  have hA1 : ∀ n, a n + 2 * b n = 0 := by
    intro n
    simpa [a, b, schurBootstrapA1AtLevel] using hroot n

  have hstep (n : ℕ) :
      schurBoundaryTrajectory (r n) (2 - r n, 1) ((6 + n) + 1) =
        (schurNextDiagonal (a n) (b n) (c n),
          schurNextOffDiagonal (b n) (c n)) := by
    rw [schurBoundaryTrajectory_add (r n) (2 - r n, 1) (6 + n) 1]
    simp [schurBoundaryTrajectory, schurBoundaryStateStep, a, b, c]

  have hstep7 (n : ℕ) :
      schurBoundaryTrajectory (r n) (2 - r n, 1) (7 + n) =
        (schurNextDiagonal (a n) (b n) (c n),
          schurNextOffDiagonal (b n) (c n)) := by
    rw [show 7 + n = (6 + n) + 1 by omega]
    exact hstep n

  have hOldNeg : ∀ n, oldCoeff n < 0 := by
    intro n
    exact schurBootstrap_offDiagonal_negative
      (r n) (hmem n) (7 + n) (by omega)

  have hOldFormula (n : ℕ) :
      oldCoeff n / (b n) ^ 2 =
        -((r n - 6 * b n) /
          ((r n - 5 * b n) * (r n - 2 * b n))) := by
    have hratio :=
      schurNextOffDiagonal_ratio_at_A1_root
        (a n) (b n) (r n) (hA1 n) (hrge1 n) (hbNeg n)
    calc
      oldCoeff n / (b n) ^ 2 =
          schurNextOffDiagonal (b n) (c n) / (b n) ^ 2 := by
            dsimp [oldCoeff]
            rw [hstep7 n]
      _ = -((r n - 6 * b n) /
            ((r n - 5 * b n) * (r n - 2 * b n))) := by
            calc
              schurNextOffDiagonal (b n) (c n) / (b n) ^ 2 =
                  -(r n - 6 * b n) /
                    ((r n - 5 * b n) * (r n - 2 * b n)) := by
                      simpa [a, b, c] using hratio
              _ = -((r n - 6 * b n) /
                    ((r n - 5 * b n) * (r n - 2 * b n))) := by
                      ring

  have h6b : Tendsto (fun n => (6 : ℝ) * b n)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (6 : ℝ)) atTop (𝓝 6)).mul hB

  have h5b : Tendsto (fun n => (5 : ℝ) * b n)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (5 : ℝ)) atTop (𝓝 5)).mul hB

  have h2b : Tendsto (fun n => (2 : ℝ) * b n)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul hB

  have hnum : Tendsto (fun n => r n - 6 * b n)
      atTop (𝓝 L) := by
    simpa using hR.sub h6b

  have hdenLeft : Tendsto (fun n => r n - 5 * b n)
      atTop (𝓝 L) := by
    simpa using hR.sub h5b

  have hdenRight : Tendsto (fun n => r n - 2 * b n)
      atTop (𝓝 L) := by
    simpa using hR.sub h2b

  have hdenom : Tendsto
      (fun n => (r n - 5 * b n) * (r n - 2 * b n))
      atTop (𝓝 (L * L)) :=
    hdenLeft.mul hdenRight

  have hquotient := hnum.div hdenom (mul_ne_zero hLne hLne)

  have hquotientNeg :
      Tendsto
        (fun n =>
          -((r n - 6 * b n) /
            ((r n - 5 * b n) * (r n - 2 * b n))))
        atTop (𝓝 (-(L / (L * L)))) :=
    hquotient.neg

  have hOldLimit : -(L / (L * L)) = -1 / L := by
    field_simp [hLne]
    <;> ring

  have hOldRatio : Tendsto (fun n => oldCoeff n / (b n) ^ 2)
      atTop (𝓝 (-1 / L)) := by
    have heq :
        (fun n => oldCoeff n / (b n) ^ 2) =
          (fun n =>
            -((r n - 6 * b n) /
              ((r n - 5 * b n) * (r n - 2 * b n)))) := by
      funext n
      exact hOldFormula n
    rw [heq]
    simpa only [hOldLimit] using hquotientNeg

  have hparameterStable :
      Tendsto (fun n => newCoeff n / oldCoeff n)
        atTop (𝓝 (1 : ℝ)) := by
    change Tendsto
      schurBootstrapA1AtLevel_offDiagonal_root_parameter_ratio
      atTop (𝓝 (1 : ℝ))
    exact
      schurBootstrapA1AtLevel_offDiagonal_root_parameter_ratio_tendsto_one.1

  have hNewOldEq (n : ℕ) :
      newCoeff n / (b n) ^ 2 =
        (newCoeff n / oldCoeff n) * (oldCoeff n / (b n) ^ 2) := by
    have hold : oldCoeff n ≠ 0 := ne_of_lt (hOldNeg n)
    have hb : b n ≠ 0 := ne_of_lt (hbNeg n)
    field_simp [hold, hb]
    <;> ring

  have hstateRatio :
      Tendsto (fun n => newCoeff n / (b n) ^ 2)
        atTop (𝓝 (-1 / L)) := by
    have hprod :
        Tendsto
          (fun n =>
            (newCoeff n / oldCoeff n) * (oldCoeff n / (b n) ^ 2))
          atTop (𝓝 (1 * (-1 / L))) :=
      hparameterStable.mul hOldRatio
    have heq :
        (fun n =>
          (newCoeff n / oldCoeff n) * (oldCoeff n / (b n) ^ 2)) =
        (fun n => newCoeff n / (b n) ^ 2) := by
      funext n
      exact (hNewOldEq n).symm
    rw [heq] at hprod
    simpa using hprod

  have hinc :
      Tendsto (fun n => delta n / b n)
        atTop (𝓝 (2 / A)) := by
    simpa [delta, b, r, A, L] using
      schurBootstrapA1AtLevel_rootSequence_increment_over_state_tendsto

  have hincSucc :
      Tendsto (fun n => delta (n + 1) / b (n + 1))
        atTop (𝓝 (2 / A)) := by
    have h := hinc.comp (tendsto_add_atTop_nat 1)
    change Tendsto
      ((fun n : ℕ => delta n / b n) ∘ (fun n => n + 1))
      atTop (𝓝 (2 / A))
    exact h

  have hincSq :
      Tendsto (fun n => (delta n / b n) ^ 2)
        atTop (𝓝 ((2 / A) ^ 2)) :=
    hinc.pow 2

  have hincLimitNe : (2 / A : ℝ) ≠ 0 :=
    div_ne_zero (by norm_num) hAne

  have hincSqLimitNe : ((2 / A : ℝ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 hincLimitNe

  have hincRatio :
      Tendsto
        (fun n =>
          (delta (n + 1) / b (n + 1)) /
            ((delta n / b n) ^ 2))
        atTop (𝓝 (A / 2)) := by
    have h := hincSucc.div hincSq hincSqLimitNe
    have hlim : (2 / A) / ((2 / A) ^ 2) = A / 2 := by
      field_simp [hAne]
      <;> ring
    have hfun :
        (fun n : ℕ =>
          (delta (n + 1) / b (n + 1)) /
            ((delta n / b n) ^ 2)) =
        (fun n => delta (n + 1) / b (n + 1)) /
          (fun n => (delta n / b n) ^ 2) := by
      funext n
      rfl
    rw [hfun]
    rw [hlim] at h
    exact h

  have hdeltaPos : ∀ n, 0 < delta n := by
    intro n
    dsimp [delta, r]
    exact sub_pos.mpr
      (schurBootstrapA1AtLevel_rootSequence_strictMono
        (Nat.lt_succ_self n))

  have hnewCoeffEq (n : ℕ) : newCoeff n = b (n + 1) := by
    dsimp [newCoeff, b, r]
    rw [show 7 + n = 6 + (n + 1) by omega]

  have hfinalEq (n : ℕ) :
      delta (n + 1) / (delta n) ^ 2 =
        ((delta (n + 1) / b (n + 1)) /
          ((delta n / b n) ^ 2)) *
          (newCoeff n / (b n) ^ 2) := by
    have hnewNeg : newCoeff n < 0 := by
      rw [hnewCoeffEq n]
      exact hbNeg (n + 1)
    rw [← hnewCoeffEq n]
    field_simp [
      ne_of_gt (hdeltaPos n),
      ne_of_lt (hbNeg n),
      ne_of_lt (hbNeg (n + 1)),
      ne_of_lt hnewNeg
    ]
    <;> ring

  have hfinal :
      Tendsto (fun n => delta (n + 1) / (delta n) ^ 2)
        atTop (𝓝 ((A / 2) * (-1 / L))) := by
    have hprod := hincRatio.mul hstateRatio
    have heq :
        (fun n =>
          ((delta (n + 1) / b (n + 1)) /
            ((delta n / b n) ^ 2)) *
            (newCoeff n / (b n) ^ 2)) =
        (fun n => delta (n + 1) / (delta n) ^ 2) := by
      funext n
      exact (hfinalEq n).symm
    rw [heq] at hprod
    simpa using hprod

  have hlimit :
      (A / 2) * (-1 / L) = -A / (2 * L) := by
    field_simp [hLne]
    <;> ring

  rw [hlimit] at hfinal
  simpa [delta, r, A, L] using hfinal

end PhiGenesis.SpectralGap

namespace PhiGenesis.SpectralGap

/-- The limiting diagonal derivative has an effective tail bound
starting at any level of the differentiated Schur trajectory. -/
theorem schurDerivativeDiagonal_limit_finite_tail_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    |schurDerivativeDiagonal_limit lam -
        schurDerivativeDiagonal lam (3 + n)| ≤
      8 * |(schurBoundaryTrajectory lam (2 - lam, 1)
        (3 + n)).2| +
      42 * (|(schurBoundaryTrajectory lam (2 - lam, 1)
        (3 + n)).2|) ^ 2 := by
  let u : ℕ → ℝ := fun k =>
    |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + k)).2|
  let a : ℕ → ℝ :=
    fun k => schurDerivativeDiagonal lam (3 + k)

  have hstart := schurBootstrap_levelThree_state_box lam hlam
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlamUpper : lam ≤ (131 / 100 : ℝ) :=
    le_trans hlam.2 hwindow.2.2.2

  have hcontract0 :=
    schurBoundaryTrajectory_coarse_offDiagonal_half_contract
      lam
      (schurBoundaryTrajectory lam (2 - lam, 1) 3).1
      (schurBoundaryTrajectory lam (2 - lam, 1) 3).2
      hstart.1 hstart.2.1 hstart.2.2
      hlamLower hlamUpper

  have hu_nonneg : ∀ k, 0 ≤ u k := by
    intro k
    exact abs_nonneg _
  have hu_contract : ∀ k, u (k + 1) ≤
      (1 / 2 : ℝ) * u k := by
    intro k
    simpa [u, schurBoundaryTrajectory_add, Nat.add_assoc] using
      hcontract0 k

  have hUniform := schurDerivTrajectory_uniform_bounds lam hlam
  have hstep :
      ∀ k,
        |schurDerivativeDiagonal lam (3 + (k + 1)) -
            schurDerivativeDiagonal lam (3 + k)| ≤
          4 * u k + 21 * (u k) ^ 2 := by
    intro k
    have hfac : schurDerivativeFactorsAt lam (3 + k) := by
      simpa [schurDerivativeFactorsAt] using
        schurDerivativeFactors_bootstrap_tail lam hlam k
    have hs := schurDerivTrajectory_step_increment_bounds
      lam hlam (3 + k)
      (hUniform.1 (3 + k)) (hUniform.2 (3 + k)) hfac
    let b : ℝ :=
      (schurBoundaryTrajectory lam (2 - lam, 1) (3 + k)).2
    have hbu : |b| = u k := by
      simp [b, u]
    have hbsq : b ^ 2 = (u k) ^ 2 := by
      calc
        b ^ 2 = |b ^ 2| := by
          rw [abs_of_nonneg (sq_nonneg b)]
        _ = |b| ^ 2 := by rw [abs_pow]
        _ = (u k) ^ 2 := by rw [hbu]
    calc
      |schurDerivativeDiagonal lam (3 + (k + 1)) -
          schurDerivativeDiagonal lam (3 + k)| ≤
          4 * |b| + 21 * b ^ 2 := by
        simpa [b, Nat.add_assoc, schurDerivativeDiagonal] using hs.1
      _ = 4 * u k + 21 * (u k) ^ 2 := by
        rw [hbu, hbsq]

  have hAstep :
      ∀ k, |a (k + 1) - a k| ≤
        4 * u k + 21 * (u k) ^ 2 := by
    intro k
    simpa [a, Nat.add_assoc] using hstep k

  have hfinite :
      ∀ m : ℕ, n ≤ m →
        |a m - a n| ≤ 8 * u n + 42 * (u n) ^ 2 := by
    intro m hnm
    exact schurDerivative_finite_tail_bound
      u a n m hu_nonneg hu_contract hAstep hnm

  have hseq := schurDerivativeDiagonal_tendsto_limit lam hlam
  have hdiff :
      Tendsto (fun m : ℕ => a m - a n) atTop
        (𝓝 (schurDerivativeDiagonal_limit lam - a n)) := by
    simpa [a] using hseq.sub_const (a n)
  have habs :
      Tendsto (fun m : ℕ => |a m - a n|) atTop
        (𝓝 |schurDerivativeDiagonal_limit lam - a n|) :=
    (continuous_abs.tendsto _).comp hdiff

  have hlimit :
      |schurDerivativeDiagonal_limit lam - a n| ≤
        8 * u n + 42 * (u n) ^ 2 := by
    apply le_of_tendsto habs
    filter_upwards [eventually_ge_atTop n] with m hnm
    exact hfinite m hnm

  simpa [a, u] using hlimit


/-- The derivative tail decays geometrically with an explicit
rational prefactor. -/
theorem schurDerivativeDiagonal_limit_geometric_tail_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    |schurDerivativeDiagonal_limit lam -
        schurDerivativeDiagonal lam (3 + n)| ≤
      (80021 / 200000000 : ℝ) * (1 / 16 : ℝ) ^ n := by
  let b : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
  let q : ℝ := (1 / 16 : ℝ) ^ n

  have hstate :
      |b| ≤ (1 / 20000 : ℝ) * q := by
    simpa [b, q] using
      schurDerivative_state_offDiagonal_quadratic_geometric_bound
        lam hlam n

  have hq_nonneg : 0 ≤ q := by
    positivity
  have hq_le_one : q ≤ 1 := by
    dsimp [q]
    exact pow_le_one₀
      (by norm_num : (0 : ℝ) ≤ (1 / 16 : ℝ))
      (by norm_num : (1 / 16 : ℝ) ≤ 1)
  have hqmul :
      0 ≤ q * (1 - q) :=
    mul_nonneg hq_nonneg (sub_nonneg.mpr hq_le_one)
  have hqSq : q ^ 2 ≤ q := by
    nlinarith [hqmul]

  have hB_nonneg :
      0 ≤ (1 / 20000 : ℝ) * q := by
    positivity
  have hstateSq :
      |b| ^ 2 ≤ ((1 / 20000 : ℝ) * q) ^ 2 := by
    have hp := mul_nonneg
      (sub_nonneg.mpr hstate)
      (add_nonneg (abs_nonneg b) hB_nonneg)
    nlinarith [hp]

  have htail :=
    schurDerivativeDiagonal_limit_finite_tail_bound lam hlam n

  calc
    |schurDerivativeDiagonal_limit lam -
        schurDerivativeDiagonal lam (3 + n)| ≤
        8 * |b| + 42 * (|b|) ^ 2 := by
          simpa [b] using htail
    _ ≤
        8 * ((1 / 20000 : ℝ) * q) +
          42 * (((1 / 20000 : ℝ) * q) ^ 2) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hstate
              (by norm_num))
            (mul_le_mul_of_nonneg_left hstateSq
              (by norm_num))
    _ ≤ (80021 / 200000000 : ℝ) * q := by
      nlinarith [hqSq]

end PhiGenesis.SpectralGap

namespace PhiGenesis.SpectralGap

/-- The mean-value derivative at each selected root step differs
from the limiting diagonal derivative at the same parameter by
an explicit geometric tail. -/
theorem schurBootstrapA1AtLevel_rootStep_meanValuePoint_derivative_tail_bound
    (n : ℕ) :
    |(schurDerivativeDiagonal
          (schurBootstrapA1AtLevel_rootStep_meanValuePoint n)
          (6 + (n + 1)) +
        2 * schurDerivativeOffDiagonal
          (schurBootstrapA1AtLevel_rootStep_meanValuePoint n)
          (6 + (n + 1))) -
      schurDerivativeDiagonal_limit
        (schurBootstrapA1AtLevel_rootStep_meanValuePoint n)| ≤
      (80021 / 200000000 : ℝ) * (1 / 16 : ℝ) ^ (n + 4) +
        (1 / 4000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3) := by
  let xi : ℕ → ℝ :=
    schurBootstrapA1AtLevel_rootStep_meanValuePoint

  have hxi :
      xi n ∈ Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper := by
    simpa [xi] using
      schurBootstrapA1AtLevel_rootStep_meanValuePoint_mem_bootstrap n

  have hA0 :=
    schurDerivativeDiagonal_limit_geometric_tail_bound
      (xi n) hxi (n + 4)

  have hA :
      |schurDerivativeDiagonal_limit (xi n) -
        schurDerivativeDiagonal (xi n) (6 + (n + 1))| ≤
        (80021 / 200000000 : ℝ) * (1 / 16 : ℝ) ^ (n + 4) := by
    have hindex : 3 + (n + 4) = 6 + (n + 1) := by omega
    simpa [xi, hindex] using hA0

  have hAabs :
      |schurDerivativeDiagonal (xi n) (6 + (n + 1)) -
        schurDerivativeDiagonal_limit (xi n)| ≤
        (80021 / 200000000 : ℝ) * (1 / 16 : ℝ) ^ (n + 4) := by
    calc
      |schurDerivativeDiagonal (xi n) (6 + (n + 1)) -
          schurDerivativeDiagonal_limit (xi n)| =
        |-(schurDerivativeDiagonal_limit (xi n) -
          schurDerivativeDiagonal (xi n) (6 + (n + 1)))| := by
            congr 1 <;> ring
      _ = |schurDerivativeDiagonal_limit (xi n) -
          schurDerivativeDiagonal (xi n) (6 + (n + 1))| := abs_neg _
      _ ≤ _ := hA

  have hB0 :=
    schurDerivativeOffDiagonal_tail_bound
      (xi n) hxi (n + 3)

  have hB :
      |schurDerivativeOffDiagonal (xi n) (6 + (n + 1))| ≤
        (1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3) := by
    have hindex : 3 + ((n + 3) + 1) = 6 + (n + 1) := by omega
    simpa [hindex] using hB0

  have hBabs :
      |2 * schurDerivativeOffDiagonal (xi n) (6 + (n + 1))| ≤
        (1 / 4000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3) := by
    calc
      |2 * schurDerivativeOffDiagonal (xi n) (6 + (n + 1))| =
        2 * |schurDerivativeOffDiagonal (xi n) (6 + (n + 1))| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * ((1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3)) :=
        mul_le_mul_of_nonneg_left hB (by norm_num)
      _ = (1 / 4000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3) := by ring

  calc
    |(schurDerivativeDiagonal (xi n) (6 + (n + 1)) +
        2 * schurDerivativeOffDiagonal (xi n) (6 + (n + 1))) -
      schurDerivativeDiagonal_limit (xi n)| =
      |(schurDerivativeDiagonal (xi n) (6 + (n + 1)) -
        schurDerivativeDiagonal_limit (xi n)) +
        2 * schurDerivativeOffDiagonal (xi n) (6 + (n + 1))| := by
          congr 1 <;> ring
    _ ≤
      |schurDerivativeDiagonal (xi n) (6 + (n + 1)) -
        schurDerivativeDiagonal_limit (xi n)| +
      |2 * schurDerivativeOffDiagonal (xi n) (6 + (n + 1))| :=
        abs_add_le _ _
    _ ≤
      (80021 / 200000000 : ℝ) * (1 / 16 : ℝ) ^ (n + 4) +
      (1 / 4000 : ℝ) * (1 / 2 : ℝ) ^ (n + 3) :=
        add_le_add hAabs hBabs

end PhiGenesis.SpectralGap



namespace PhiGenesis.SpectralGap

/-- Second partial derivatives of the rational Schur factors P and Q. -/
noncomputable def schurDerivativeP_bb (b c : ℝ) : ℝ :=
  24 / (c + 3 * b) ^ 3

noncomputable def schurDerivativeP_bc (b c : ℝ) : ℝ :=
  8 / (c + 3 * b) ^ 3

noncomputable def schurDerivativeP_cc (b c : ℝ) : ℝ :=
  4 * (9 * b ^ 3 + 9 * b ^ 2 * c + 3 * b * c ^ 2 + c ^ 3) /
    (c ^ 3 * (c + 3 * b) ^ 3)

noncomputable def schurDerivativeQ_bb (b c : ℝ) : ℝ :=
  24 / (c + 3 * b) ^ 3

noncomputable def schurDerivativeQ_bc (b c : ℝ) : ℝ :=
  8 / (c + 3 * b) ^ 3

noncomputable def schurDerivativeQ_cc (b c : ℝ) : ℝ :=
  -2 * (9 * b ^ 3 + 9 * b ^ 2 * c + 3 * b * c ^ 2 - c ^ 3) /
    (c ^ 3 * (c + 3 * b) ^ 3)

/-- Candidate second-order diagonal Schur update.
B is b', C and D are a'' and b'', and c1 and c2 are c' and c''. -/
noncomputable def schurSecondDiagonalUpdate
    (b c B C D c1 c2 : ℝ) : ℝ :=
  C
    - 2 * (B ^ 2 + b * D) * schurDerivativeP b c
    - 4 * b * B *
        (schurDerivativeP_b b c * B +
          schurDerivativeP_c b c * c1)
    - b ^ 2 *
        (schurDerivativeP_bb b c * B ^ 2 +
          2 * schurDerivativeP_bc b c * B * c1 +
          schurDerivativeP_cc b c * c1 ^ 2 +
          schurDerivativeP_b b c * D +
          schurDerivativeP_c b c * c2)

/-- Candidate second-order off-diagonal Schur update. -/
noncomputable def schurSecondOffDiagonalUpdate
    (b c B D c1 c2 : ℝ) : ℝ :=
  - 2 * (B ^ 2 + b * D) * schurDerivativeQ b c
    - 4 * b * B *
        (schurDerivativeQ_b b c * B +
          schurDerivativeQ_c b c * c1)
    - b ^ 2 *
        (schurDerivativeQ_bb b c * B ^ 2 +
          2 * schurDerivativeQ_bc b c * B * c1 +
          schurDerivativeQ_cc b c * c1 ^ 2 +
          schurDerivativeQ_b b c * D +
          schurDerivativeQ_c b c * c2)

/-- Second-order state propagated by the differentiated Schur recursion.
The derivative-identification theorem is a separate proof obligation. -/
noncomputable def schurSecondDerivTrajectory (lam : ℝ) :
    ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n + 1 =>
      let state := schurBoundaryTrajectory lam (2 - lam, 1) n
      let first := schurDerivTrajectory lam n
      let second := schurSecondDerivTrajectory lam n
      let c := schurMidpointPivot state.1 state.2 lam
      let c1 := 2 * first.1 + 1 - first.2
      let c2 := 2 * second.1 - second.2
      (schurSecondDiagonalUpdate
          state.2 c first.2 second.1 second.2 c1 c2,
        schurSecondOffDiagonalUpdate
          state.2 c first.2 second.2 c1 c2)

end PhiGenesis.SpectralGap

namespace PhiGenesis.SpectralGap

/-- Uniform coarse bounds for the six second partial derivatives of
the rational Schur factors on a wide box covering the finite prefix
and invariant tail. The deliberately loose constant 100 leaves room
for the second-order recurrence. -/
theorem schurSecondDerivativeFactors_coarse_box
    (b c : ℝ)
    (hbLower : -(1 : ℝ) ≤ b)
    (hbUpper : b ≤ 1)
    (hcLower : (13 / 10 : ℝ) ≤ c)
    (hcUpper : c ≤ 2)
    (hc3Lower : (23 / 20 : ℝ) ≤ c + 3 * b) :
    |schurDerivativeP_bb b c| ≤ 100 ∧
    |schurDerivativeP_bc b c| ≤ 100 ∧
    |schurDerivativeP_cc b c| ≤ 100 ∧
    |schurDerivativeQ_bb b c| ≤ 100 ∧
    |schurDerivativeQ_bc b c| ≤ 100 ∧
    |schurDerivativeQ_cc b c| ≤ 100 := by
  have hbAbs : |b| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hcAbs : |c| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hcPos : 0 < c := by linarith
  have hc3Pos : 0 < c + 3 * b := by linarith

  have hcCube : (13 / 10 : ℝ) ^ 3 ≤ c ^ 3 := by
    gcongr
  have hc3Cube : (23 / 20 : ℝ) ^ 3 ≤ (c + 3 * b) ^ 3 := by
    gcongr
  have hc3CubeOne : (1 : ℝ) ≤ (c + 3 * b) ^ 3 := by
    have h : (1 : ℝ) ≤ (23 / 20 : ℝ) ^ 3 := by norm_num
    exact le_trans h hc3Cube
  have hdenLower :
      (3 : ℝ) ≤ c ^ 3 * (c + 3 * b) ^ 3 := by
    calc
      3 ≤ (13 / 10 : ℝ) ^ 3 * (23 / 20 : ℝ) ^ 3 := by norm_num
      _ ≤ c ^ 3 * (23 / 20 : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hcCube (by positivity)
      _ ≤ c ^ 3 * (c + 3 * b) ^ 3 :=
        mul_le_mul_of_nonneg_left hc3Cube (by positivity)
  have hdenPos : 0 < c ^ 3 * (c + 3 * b) ^ 3 :=
    mul_pos (by positivity) (by positivity)
  have hc3CubePos : 0 < (c + 3 * b) ^ 3 := by positivity

  have hbAbsCube : |b| ^ 3 ≤ 1 :=
    pow_le_one₀ (abs_nonneg b) hbAbs

  have h1 : |9 * b ^ 3| ≤ 9 := by
    calc
      |9 * b ^ 3| = 9 * |b| ^ 3 := by simp [abs_mul, abs_pow]
      _ ≤ 9 * 1 :=
        mul_le_mul_of_nonneg_left hbAbsCube (by norm_num)
      _ = 9 := by norm_num

  have h2 : |9 * b ^ 2 * c| ≤ 18 := by
    calc
      |9 * b ^ 2 * c| = 9 * |b| ^ 2 * |c| := by
        simp [abs_mul, abs_pow]
      _ ≤ 9 * 1 ^ 2 * 2 := by gcongr
      _ = 18 := by norm_num

  have h3 : |3 * b * c ^ 2| ≤ 12 := by
    calc
      |3 * b * c ^ 2| = 3 * |b| * |c| ^ 2 := by
        simp [abs_mul, abs_pow]
      _ ≤ 3 * 1 * 2 ^ 2 := by gcongr
      _ = 12 := by norm_num

  have h4 : |c ^ 3| ≤ 8 := by
    calc
      |c ^ 3| = |c| ^ 3 := by rw [abs_pow]
      _ ≤ 2 ^ 3 := by gcongr
      _ = 8 := by norm_num

  have abs_four (x y z w : ℝ) :
      |x + y + z + w| ≤ |x| + |y| + |z| + |w| := by
    calc
      |x + y + z + w| = |(x + y) + (z + w)| := by
        congr 1 <;> ring
      _ ≤ |x + y| + |z + w| := abs_add_le _ _
      _ ≤ (|x| + |y|) + (|z| + |w|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = |x| + |y| + |z| + |w| := by ring

  have hpolyP :
      |9 * b ^ 3 + 9 * b ^ 2 * c + 3 * b * c ^ 2 + c ^ 3| ≤ 60 := by
    calc
      |9 * b ^ 3 + 9 * b ^ 2 * c +
          3 * b * c ^ 2 + c ^ 3| ≤
        |9 * b ^ 3| + |9 * b ^ 2 * c| +
          |3 * b * c ^ 2| + |c ^ 3| :=
            abs_four _ _ _ _
      _ ≤ 60 := by linarith [h1, h2, h3, h4]

  have hpolyQ :
      |9 * b ^ 3 + 9 * b ^ 2 * c +
        3 * b * c ^ 2 - c ^ 3| ≤ 60 := by
    have h := abs_four
      (9 * b ^ 3) (9 * b ^ 2 * c) (3 * b * c ^ 2) (-c ^ 3)
    calc
      |9 * b ^ 3 + 9 * b ^ 2 * c +
          3 * b * c ^ 2 - c ^ 3| =
        |9 * b ^ 3 + 9 * b ^ 2 * c +
          3 * b * c ^ 2 + (-c ^ 3)| := by
            congr 1 <;> ring
      _ ≤ |9 * b ^ 3| + |9 * b ^ 2 * c| +
          |3 * b * c ^ 2| + |-c ^ 3| := h
      _ = |9 * b ^ 3| + |9 * b ^ 2 * c| +
          |3 * b * c ^ 2| + |c ^ 3| := by rw [abs_neg]
      _ ≤ 60 := by linarith [h1, h2, h3, h4]

  have hPccNum :
      |4 * (9 * b ^ 3 + 9 * b ^ 2 * c +
        3 * b * c ^ 2 + c ^ 3)| ≤ 240 := by
    calc
      |4 * (9 * b ^ 3 + 9 * b ^ 2 * c +
          3 * b * c ^ 2 + c ^ 3)| =
        4 * |9 * b ^ 3 + 9 * b ^ 2 * c +
          3 * b * c ^ 2 + c ^ 3| := by
            simp
      _ ≤ 4 * 60 :=
        mul_le_mul_of_nonneg_left hpolyP (by norm_num)
      _ = 240 := by norm_num

  have hQccNum :
      |-2 * (9 * b ^ 3 + 9 * b ^ 2 * c +
        3 * b * c ^ 2 - c ^ 3)| ≤ 120 := by
    calc
      |-2 * (9 * b ^ 3 + 9 * b ^ 2 * c +
          3 * b * c ^ 2 - c ^ 3)| =
        2 * |9 * b ^ 3 + 9 * b ^ 2 * c +
          3 * b * c ^ 2 - c ^ 3| := by
            simp
      _ ≤ 2 * 60 :=
        mul_le_mul_of_nonneg_left hpolyQ (by norm_num)
      _ = 120 := by norm_num

  have hPbb : |schurDerivativeP_bb b c| ≤ 100 := by
    unfold schurDerivativeP_bb
    rw [abs_div, abs_of_pos hc3CubePos]
    have hnum : |(24 : ℝ)| = 24 := by norm_num
    rw [hnum]
    apply (div_le_iff₀ hc3CubePos).2
    nlinarith [hc3CubeOne]

  have hPbc : |schurDerivativeP_bc b c| ≤ 100 := by
    unfold schurDerivativeP_bc
    rw [abs_div, abs_of_pos hc3CubePos]
    have hnum : |(8 : ℝ)| = 8 := by norm_num
    rw [hnum]
    apply (div_le_iff₀ hc3CubePos).2
    nlinarith [hc3CubeOne]

  have hPcc : |schurDerivativeP_cc b c| ≤ 100 := by
    unfold schurDerivativeP_cc
    rw [abs_div, abs_of_pos hdenPos]
    calc
      |4 * (9 * b ^ 3 + 9 * b ^ 2 * c +
          3 * b * c ^ 2 + c ^ 3)| /
          (c ^ 3 * (c + 3 * b) ^ 3) ≤
        240 / (c ^ 3 * (c + 3 * b) ^ 3) :=
          div_le_div_of_nonneg_right hPccNum (le_of_lt hdenPos)
      _ ≤ 100 := by
        apply (div_le_iff₀ hdenPos).2
        nlinarith [hdenLower]

  have hQcc : |schurDerivativeQ_cc b c| ≤ 100 := by
    unfold schurDerivativeQ_cc
    rw [abs_div, abs_of_pos hdenPos]
    calc
      |-2 * (9 * b ^ 3 + 9 * b ^ 2 * c +
          3 * b * c ^ 2 - c ^ 3)| /
          (c ^ 3 * (c + 3 * b) ^ 3) ≤
        120 / (c ^ 3 * (c + 3 * b) ^ 3) :=
          div_le_div_of_nonneg_right hQccNum (le_of_lt hdenPos)
      _ ≤ 100 := by
        apply (div_le_iff₀ hdenPos).2
        nlinarith [hdenLower]

  exact ⟨hPbb, hPbc, hPcc,
    by simpa [schurDerivativeQ_bb, schurDerivativeP_bb] using hPbb,
    by simpa [schurDerivativeQ_bc, schurDerivativeP_bc] using hPbc,
    hQcc⟩

end PhiGenesis.SpectralGap

namespace PhiGenesis.SpectralGap

/-- Chain rule for the rational diagonal factor P along a differentiable
Schur parameter path. -/
theorem schurDerivativeP_hasDerivAt_along_path
    (b c : ℝ → ℝ) (x b' c' : ℝ)
    (hb : HasDerivAt b b' x)
    (hc : HasDerivAt c c' x)
    (hc0 : c x ≠ 0)
    (hc3 : c x + 3 * b x ≠ 0) :
    HasDerivAt
      (fun y => schurDerivativeP (b y) (c y))
      (schurDerivativeP_b (b x) (c x) * b' +
        schurDerivativeP_c (b x) (c x) * c') x := by
  have hsum : HasDerivAt
      (fun y => c y + 3 * b y) (c' + 3 * b') x :=
    hc.add (hb.const_mul 3)
  have hden : HasDerivAt
      (fun y => c y * (c y + 3 * b y)) _ x :=
    hc.mul hsum
  have hnum : HasDerivAt
      (fun y => 2 * (c y + b y)) (2 * (c' + b')) x :=
    (hc.add hb).const_mul 2
  have hquot := hnum.div hden (mul_ne_zero hc0 hc3)
  change HasDerivAt
    (fun y => 2 * (c y + b y) /
      (c y * (c y + 3 * b y)))
    (schurDerivativeP_b (b x) (c x) * b' +
      schurDerivativeP_c (b x) (c x) * c') x
  have hderiv :
      (2 * (c' + b') * (c x * (c x + 3 * b x)) -
        2 * (c x + b x) *
          (c' * (c x + 3 * b x) + c x * (c' + 3 * b'))) /
        (c x * (c x + 3 * b x)) ^ 2 =
      schurDerivativeP_b (b x) (c x) * b' +
        schurDerivativeP_c (b x) (c x) * c' := by
    dsimp [schurDerivativeP_b, schurDerivativeP_c]
    field_simp [hc0, hc3]
    <;> ring
  have hquot' := hquot.congr_deriv hderiv
  have hfun :
      (fun y => schurDerivativeP (b y) (c y)) =
        (fun y => 2 * (c y + b y)) /
          (fun y => c y * (c y + 3 * b y)) := by
    funext y
    rfl
  exact hquot'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => congrFun hfun y)

/-- Chain rule for the rational off-diagonal factor Q along a
differentiable Schur parameter path. -/
theorem schurDerivativeQ_hasDerivAt_along_path
    (b c : ℝ → ℝ) (x b' c' : ℝ)
    (hb : HasDerivAt b b' x)
    (hc : HasDerivAt c c' x)
    (hc0 : c x ≠ 0)
    (hc3 : c x + 3 * b x ≠ 0) :
    HasDerivAt
      (fun y => schurDerivativeQ (b y) (c y))
      (schurDerivativeQ_b (b x) (c x) * b' +
        schurDerivativeQ_c (b x) (c x) * c') x := by
  have hsum : HasDerivAt
      (fun y => c y + 3 * b y) (c' + 3 * b') x :=
    hc.add (hb.const_mul 3)
  have hden : HasDerivAt
      (fun y => c y * (c y + 3 * b y)) _ x :=
    hc.mul hsum
  have hnum : HasDerivAt
      (fun y => c y - b y) (c' - b') x :=
    hc.sub hb
  have hquot := hnum.div hden (mul_ne_zero hc0 hc3)
  change HasDerivAt
    (fun y => (c y - b y) /
      (c y * (c y + 3 * b y)))
    (schurDerivativeQ_b (b x) (c x) * b' +
      schurDerivativeQ_c (b x) (c x) * c') x
  have hderiv :
      ((c' - b') * (c x * (c x + 3 * b x)) -
        (c x - b x) *
          (c' * (c x + 3 * b x) + c x * (c' + 3 * b'))) /
        (c x * (c x + 3 * b x)) ^ 2 =
      schurDerivativeQ_b (b x) (c x) * b' +
        schurDerivativeQ_c (b x) (c x) * c' := by
    dsimp [schurDerivativeQ_b, schurDerivativeQ_c]
    field_simp [hc0, hc3]
    <;> ring
  have hquot' := hquot.congr_deriv hderiv
  have hfun :
      (fun y => schurDerivativeQ (b y) (c y)) =
        (fun y => c y - b y) /
          (fun y => c y * (c y + 3 * b y)) := by
    funext y
    rfl
  exact hquot'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => congrFun hfun y)



/-- The b-partial of P differentiated along a parameter path. -/
theorem schurDerivativeP_b_hasDerivAt_along_path
    (b c : ℝ → ℝ) (x b' c' : ℝ)
    (hb : HasDerivAt b b' x)
    (hc : HasDerivAt c c' x)
    (hc3 : c x + 3 * b x ≠ 0) :
    HasDerivAt
      (fun y => schurDerivativeP_b (b y) (c y))
      (schurDerivativeP_bb (b x) (c x) * b' +
        schurDerivativeP_bc (b x) (c x) * c') x := by
  have hsum : HasDerivAt
      (fun y => c y + 3 * b y) (c' + 3 * b') x :=
    hc.add (hb.const_mul 3)
  have hden : HasDerivAt
      (fun y => (c y + 3 * b y) * (c y + 3 * b y))
      ((c' + 3 * b') * (c x + 3 * b x) +
        (c x + 3 * b x) * (c' + 3 * b')) x :=
    hsum.mul hsum
  have hnum : HasDerivAt (fun _ : ℝ => (-4 : ℝ)) 0 x :=
    hasDerivAt_const x (-4 : ℝ)
  have hquot := hnum.div hden (mul_ne_zero hc3 hc3)
  have hderiv :
      (0 * ((c x + 3 * b x) * (c x + 3 * b x)) -
        (-4) * ((c' + 3 * b') * (c x + 3 * b x) +
          (c x + 3 * b x) * (c' + 3 * b'))) /
        ((c x + 3 * b x) * (c x + 3 * b x)) ^ 2 =
      schurDerivativeP_bb (b x) (c x) * b' +
        schurDerivativeP_bc (b x) (c x) * c' := by
    dsimp [schurDerivativeP_bb, schurDerivativeP_bc]
    field_simp [hc3]
    <;> ring
  have hquot' := hquot.congr_deriv hderiv
  have hfun :
      (fun y => schurDerivativeP_b (b y) (c y)) =
        (fun _ : ℝ => (-4 : ℝ)) /
          (fun y => (c y + 3 * b y) * (c y + 3 * b y)) := by
    funext y
    simp [schurDerivativeP_b, pow_two]
  exact hquot'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => congrFun hfun y)

/-- The b-partial of Q has the same path derivative as the b-partial of P. -/
theorem schurDerivativeQ_b_hasDerivAt_along_path
    (b c : ℝ → ℝ) (x b' c' : ℝ)
    (hb : HasDerivAt b b' x)
    (hc : HasDerivAt c c' x)
    (hc3 : c x + 3 * b x ≠ 0) :
    HasDerivAt
      (fun y => schurDerivativeQ_b (b y) (c y))
      (schurDerivativeQ_bb (b x) (c x) * b' +
        schurDerivativeQ_bc (b x) (c x) * c') x := by
  simpa [schurDerivativeQ_b, schurDerivativeQ_bb,
    schurDerivativeQ_bc, schurDerivativeP_b,
    schurDerivativeP_bb, schurDerivativeP_bc] using
    (schurDerivativeP_b_hasDerivAt_along_path
      b c x b' c' hb hc hc3)

/-- The c-partial of P differentiated along a parameter path. -/
theorem schurDerivativeP_c_hasDerivAt_along_path
    (b c : ℝ → ℝ) (x b' c' : ℝ)
    (hb : HasDerivAt b b' x)
    (hc : HasDerivAt c c' x)
    (hc0 : c x ≠ 0)
    (hc3 : c x + 3 * b x ≠ 0) :
    HasDerivAt
      (fun y => schurDerivativeP_c (b y) (c y))
      (schurDerivativeP_bc (b x) (c x) * b' +
        schurDerivativeP_cc (b x) (c x) * c') x := by
  have hsum : HasDerivAt
      (fun y => c y + 3 * b y) (c' + 3 * b') x :=
    hc.add (hb.const_mul 3)
  have hcc : HasDerivAt
      (fun y => c y * c y) (c' * c x + c x * c') x :=
    hc.mul hc
  have hbb : HasDerivAt
      (fun y => b y * b y) (b' * b x + b x * b') x :=
    hb.mul hb
  have hbc : HasDerivAt
      (fun y => b y * c y) (b' * c x + b x * c') x :=
    hb.mul hc
  have hsumSq : HasDerivAt
      (fun y => (c y + 3 * b y) * (c y + 3 * b y))
      ((c' + 3 * b') * (c x + 3 * b x) +
        (c x + 3 * b x) * (c' + 3 * b')) x :=
    hsum.mul hsum
  have hpoly : HasDerivAt
      (fun y => c y * c y + 2 * (b y * c y) +
        3 * (b y * b y))
      ((c' * c x + c x * c') +
        2 * (b' * c x + b x * c') +
        3 * (b' * b x + b x * b')) x :=
    (hcc.add (hbc.const_mul 2)).add (hbb.const_mul 3)
  have hnum : HasDerivAt
      (fun y => (-2 : ℝ) *
        (c y * c y + 2 * (b y * c y) + 3 * (b y * b y)))
      ((-2 : ℝ) *
        ((c' * c x + c x * c') +
          2 * (b' * c x + b x * c') +
          3 * (b' * b x + b x * b'))) x :=
    hpoly.const_mul (-2)
  have hden : HasDerivAt
      (fun y => (c y * c y) *
        ((c y + 3 * b y) * (c y + 3 * b y)))
      ((c' * c x + c x * c') *
          ((c x + 3 * b x) * (c x + 3 * b x)) +
        (c x * c x) *
          ((c' + 3 * b') * (c x + 3 * b x) +
            (c x + 3 * b x) * (c' + 3 * b'))) x :=
    hcc.mul hsumSq
  have hquot := hnum.div hden
    (mul_ne_zero (mul_ne_zero hc0 hc0) (mul_ne_zero hc3 hc3))
  let z : ℝ := c x + 3 * b x
  let n : ℝ := c x * c x + 2 * (b x * c x) + 3 * (b x * b x)
  let nd : ℝ :=
    (c' * c x + c x * c') +
      2 * (b' * c x + b x * c') +
      3 * (b' * b x + b x * b')
  let d : ℝ := (c x * c x) * (z * z)
  let dd : ℝ :=
    (c' * c x + c x * c') * (z * z) +
      (c x * c x) * ((c' + 3 * b') * z + z * (c' + 3 * b'))
  have hderiv : ((-2 : ℝ) * nd * d - ((-2 : ℝ) * n) * dd) / d ^ 2 =
      schurDerivativeP_bc (b x) (c x) * b' +
        schurDerivativeP_cc (b x) (c x) * c' := by
    dsimp [z, n, nd, d, dd, schurDerivativeP_bc,
      schurDerivativeP_cc]
    field_simp [hc0, hc3]
    <;> ring
  have hquot' := hquot.congr_deriv hderiv
  have hfun :
      (fun y => schurDerivativeP_c (b y) (c y)) =
        (fun y => (-2 : ℝ) *
          (c y * c y + 2 * (b y * c y) + 3 * (b y * b y))) /
          (fun y => (c y * c y) *
            ((c y + 3 * b y) * (c y + 3 * b y))) := by
    funext y
    simp [schurDerivativeP_c, pow_two]
    <;> ring
  exact hquot'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => congrFun hfun y)

/-- The c-partial of Q differentiated along a parameter path. -/
theorem schurDerivativeQ_c_hasDerivAt_along_path
    (b c : ℝ → ℝ) (x b' c' : ℝ)
    (hb : HasDerivAt b b' x)
    (hc : HasDerivAt c c' x)
    (hc0 : c x ≠ 0)
    (hc3 : c x + 3 * b x ≠ 0) :
    HasDerivAt
      (fun y => schurDerivativeQ_c (b y) (c y))
      (schurDerivativeQ_bc (b x) (c x) * b' +
        schurDerivativeQ_cc (b x) (c x) * c') x := by
  have hsum : HasDerivAt
      (fun y => c y + 3 * b y) (c' + 3 * b') x :=
    hc.add (hb.const_mul 3)
  have hcc : HasDerivAt
      (fun y => c y * c y) (c' * c x + c x * c') x :=
    hc.mul hc
  have hbb : HasDerivAt
      (fun y => b y * b y) (b' * b x + b x * b') x :=
    hb.mul hb
  have hbc : HasDerivAt
      (fun y => b y * c y) (b' * c x + b x * c') x :=
    hb.mul hc
  have hsumSq : HasDerivAt
      (fun y => (c y + 3 * b y) * (c y + 3 * b y))
      ((c' + 3 * b') * (c x + 3 * b x) +
        (c x + 3 * b x) * (c' + 3 * b')) x :=
    hsum.mul hsum
  have hpoly : HasDerivAt
      (fun y => (-1 : ℝ) * (c y * c y) +
        2 * (b y * c y) + 3 * (b y * b y))
      ((-1 : ℝ) * (c' * c x + c x * c') +
        2 * (b' * c x + b x * c') +
        3 * (b' * b x + b x * b')) x :=
    ((hcc.const_mul (-1)).add (hbc.const_mul 2)).add
      (hbb.const_mul 3)
  have hden : HasDerivAt
      (fun y => (c y * c y) *
        ((c y + 3 * b y) * (c y + 3 * b y)))
      ((c' * c x + c x * c') *
          ((c x + 3 * b x) * (c x + 3 * b x)) +
        (c x * c x) *
          ((c' + 3 * b') * (c x + 3 * b x) +
            (c x + 3 * b x) * (c' + 3 * b'))) x :=
    hcc.mul hsumSq
  have hquot := hpoly.div hden
    (mul_ne_zero (mul_ne_zero hc0 hc0) (mul_ne_zero hc3 hc3))
  let z : ℝ := c x + 3 * b x
  let n : ℝ := (-1 : ℝ) * (c x * c x) +
    2 * (b x * c x) + 3 * (b x * b x)
  let nd : ℝ :=
    (-1 : ℝ) * (c' * c x + c x * c') +
      2 * (b' * c x + b x * c') +
      3 * (b' * b x + b x * b')
  let d : ℝ := (c x * c x) * (z * z)
  let dd : ℝ :=
    (c' * c x + c x * c') * (z * z) +
      (c x * c x) * ((c' + 3 * b') * z + z * (c' + 3 * b'))
  have hderiv : (nd * d - n * dd) / d ^ 2 =
      schurDerivativeQ_bc (b x) (c x) * b' +
        schurDerivativeQ_cc (b x) (c x) * c' := by
    dsimp [z, n, nd, d, dd, schurDerivativeQ_bc,
      schurDerivativeQ_cc]
    field_simp [hc0, hc3]
    <;> ring
  have hquot' := hquot.congr_deriv hderiv
  have hfun :
      (fun y => schurDerivativeQ_c (b y) (c y)) =
        (fun y =>
          ((-1 : ℝ) * (c y * c y) +
            2 * (b y * c y) + 3 * (b y * b y)) /
          ((c y * c y) *
            ((c y + 3 * b y) * (c y + 3 * b y)))) := by
    funext y
    simp [schurDerivativeQ_c, pow_two]
    <;> ring
  exact hquot'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => congrFun hfun y)

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- The diagonal first-derivative Schur update is differentiable along
any path whose first-derivative coordinates are differentiable. -/
theorem schurNextDiagonalParameterDerivative_hasDerivAt_along_path
    (b c A B : ℝ → ℝ) (x C D : ℝ)
    (hb : HasDerivAt b (B x) x)
    (hc : HasDerivAt c (2 * A x + 1 - B x) x)
    (hA : HasDerivAt A C x)
    (hB : HasDerivAt B D x)
    (hc0 : c x ≠ 0)
    (hc3 : c x + 3 * b x ≠ 0) :
    HasDerivAt
      (fun y => schurNextDiagonalParameterDerivative
        (b y) (c y) (A y) (B y) (2 * A y + 1 - B y))
      (schurSecondDiagonalUpdate
        (b x) (c x) (B x) C D (2 * A x + 1 - B x) (2 * C - D)) x := by
  let c1 : ℝ → ℝ := fun y => 2 * A y + 1 - B y
  let SP : ℝ → ℝ := fun y =>
    schurDerivativeP_b (b y) (c y) * B y +
      schurDerivativeP_c (b y) (c y) * c1 y
  let TP : ℝ :=
    schurDerivativeP_bb (b x) (c x) * (B x) ^ 2 +
      2 * schurDerivativeP_bc (b x) (c x) * B x * c1 x +
      schurDerivativeP_cc (b x) (c x) * (c1 x) ^ 2 +
      schurDerivativeP_b (b x) (c x) * D +
      schurDerivativeP_c (b x) (c x) * (2 * C - D)
  let UP : ℝ → ℝ := fun y =>
    2 * ((b y * B y) * schurDerivativeP (b y) (c y))
  let bSq : ℝ → ℝ := b * b
  let rhsP : ℝ → ℝ := (A - UP) - bSq * SP

  have hc1 : HasDerivAt c1 (2 * C - D) x := by
    have hraw :=
      ((hA.const_mul 2).add (hasDerivAt_const x (1 : ℝ))).sub hB
    have hfun :
        (((fun y => 2 * A y) + (fun _ : ℝ => (1 : ℝ))) - B) = c1 := by
      funext y
      simp [c1]
    have hraw' := hraw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => congrFun hfun y)
    exact hraw'.congr_deriv (by ring)

  have hP := schurDerivativeP_hasDerivAt_along_path
    b c x (B x) (c1 x) hb hc hc0 hc3
  have hPb := schurDerivativeP_b_hasDerivAt_along_path
    b c x (B x) (c1 x) hb hc hc3
  have hPc := schurDerivativeP_c_hasDerivAt_along_path
    b c x (B x) (c1 x) hb hc hc0 hc3

  have hSPraw :
      HasDerivAt
        ((fun y => schurDerivativeP_b (b y) (c y) * B y) +
          (fun y => schurDerivativeP_c (b y) (c y) * c1 y))
        (((schurDerivativeP_bb (b x) (c x) * B x +
              schurDerivativeP_bc (b x) (c x) * c1 x) * B x +
            schurDerivativeP_b (b x) (c x) * D) +
          ((schurDerivativeP_bc (b x) (c x) * B x +
              schurDerivativeP_cc (b x) (c x) * c1 x) * c1 x +
            schurDerivativeP_c (b x) (c x) * (2 * C - D))) x :=
    (hPb.mul hB).add (hPc.mul hc1)
  have hSP : HasDerivAt SP TP x := by
    exact hSPraw.congr_deriv (by
      dsimp [TP]
      ring)

  have hUP : HasDerivAt UP
      (2 * ((B x * B x + b x * D) * schurDerivativeP (b x) (c x) +
        (b x * B x) *
          (schurDerivativeP_b (b x) (c x) * B x +
            schurDerivativeP_c (b x) (c x) * c1 x))) x := by
    simpa [UP] using ((hb.mul hB).mul hP).const_mul 2
  have hbSq : HasDerivAt bSq (B x * b x + b x * B x) x := by
    change HasDerivAt (b * b) (B x * b x + b x * B x) x
    exact hb.mul hb
  have hVP := hbSq.mul hSP
  have hRhsP0 := (hA.sub hUP).sub hVP
  have hRhsP : HasDerivAt rhsP
      (schurSecondDiagonalUpdate
        (b x) (c x) (B x) C D (c1 x) (2 * C - D)) x := by
    exact hRhsP0.congr_deriv (by
      dsimp [schurSecondDiagonalUpdate, rhsP, UP, bSq, SP, TP]
      ring)

  have hsum : HasDerivAt (fun y => c y + 3 * b y)
      (c1 x + 3 * B x) x := hc.add (hb.const_mul 3)
  have hdenEventually :
      ∀ᶠ y in 𝓝 x, c y ≠ 0 ∧ c y + 3 * b y ≠ 0 := by
    filter_upwards [hc.continuousAt.eventually_ne hc0,
      hsum.continuousAt.eventually_ne hc3] with y hy0 hy3
    exact ⟨hy0, hy3⟩
  have hrepr :
      (fun y => schurNextDiagonalParameterDerivative
        (b y) (c y) (A y) (B y) (c1 y)) =ᶠ[𝓝 x] rhsP := by
    filter_upwards [hdenEventually] with y hy
    change schurNextDiagonalParameterDerivative
      (b y) (c y) (A y) (B y) (c1 y) = ((A - UP) - bSq * SP) y
    calc
      schurNextDiagonalParameterDerivative
          (b y) (c y) (A y) (B y) (c1 y) =
        A y - 2 * b y * B y * schurDerivativeP (b y) (c y) -
          b y ^ 2 *
            (schurDerivativeP_b (b y) (c y) * B y +
              schurDerivativeP_c (b y) (c y) * c1 y) :=
        schurNextDiagonalParameterDerivative_eq
          (b y) (c y) (A y) (B y) (c1 y) hy.1 hy.2
      _ = ((A - UP) - bSq * SP) y := by
        dsimp [UP, bSq, SP]
        <;> ring
  exact hRhsP.congr_of_eventuallyEq hrepr

/-- The off-diagonal first-derivative Schur update is differentiable
along any path whose first-derivative coordinates are differentiable. -/
theorem schurNextOffDiagonalParameterDerivative_hasDerivAt_along_path
    (b c A B : ℝ → ℝ) (x C D : ℝ)
    (hb : HasDerivAt b (B x) x)
    (hc : HasDerivAt c (2 * A x + 1 - B x) x)
    (hA : HasDerivAt A C x)
    (hB : HasDerivAt B D x)
    (hc0 : c x ≠ 0)
    (hc3 : c x + 3 * b x ≠ 0) :
    HasDerivAt
      (fun y => schurNextOffDiagonalParameterDerivative
        (b y) (c y) (B y) (2 * A y + 1 - B y))
      (schurSecondOffDiagonalUpdate
        (b x) (c x) (B x) D (2 * A x + 1 - B x) (2 * C - D)) x := by
  let c1 : ℝ → ℝ := fun y => 2 * A y + 1 - B y
  let SQ : ℝ → ℝ := fun y =>
    schurDerivativeQ_b (b y) (c y) * B y +
      schurDerivativeQ_c (b y) (c y) * c1 y
  let TQ : ℝ :=
    schurDerivativeQ_bb (b x) (c x) * (B x) ^ 2 +
      2 * schurDerivativeQ_bc (b x) (c x) * B x * c1 x +
      schurDerivativeQ_cc (b x) (c x) * (c1 x) ^ 2 +
      schurDerivativeQ_b (b x) (c x) * D +
      schurDerivativeQ_c (b x) (c x) * (2 * C - D)
  let UQ : ℝ → ℝ := fun y =>
    2 * ((b y * B y) * schurDerivativeQ (b y) (c y))
  let bSq : ℝ → ℝ := b * b
  let rhsQ : ℝ → ℝ := (fun y => -1 * UQ y) - bSq * SQ

  have hc1 : HasDerivAt c1 (2 * C - D) x := by
    have hraw :=
      ((hA.const_mul 2).add (hasDerivAt_const x (1 : ℝ))).sub hB
    have hfun :
        (((fun y => 2 * A y) + (fun _ : ℝ => (1 : ℝ))) - B) = c1 := by
      funext y
      simp [c1]
    have hraw' := hraw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => congrFun hfun y)
    exact hraw'.congr_deriv (by ring)

  have hQ := schurDerivativeQ_hasDerivAt_along_path
    b c x (B x) (c1 x) hb hc hc0 hc3
  have hQb := schurDerivativeQ_b_hasDerivAt_along_path
    b c x (B x) (c1 x) hb hc hc3
  have hQc := schurDerivativeQ_c_hasDerivAt_along_path
    b c x (B x) (c1 x) hb hc hc0 hc3

  have hSQraw :
      HasDerivAt
        ((fun y => schurDerivativeQ_b (b y) (c y) * B y) +
          (fun y => schurDerivativeQ_c (b y) (c y) * c1 y))
        (((schurDerivativeQ_bb (b x) (c x) * B x +
              schurDerivativeQ_bc (b x) (c x) * c1 x) * B x +
            schurDerivativeQ_b (b x) (c x) * D) +
          ((schurDerivativeQ_bc (b x) (c x) * B x +
              schurDerivativeQ_cc (b x) (c x) * c1 x) * c1 x +
            schurDerivativeQ_c (b x) (c x) * (2 * C - D))) x :=
    (hQb.mul hB).add (hQc.mul hc1)
  have hSQ : HasDerivAt SQ TQ x := by
    exact hSQraw.congr_deriv (by
      dsimp [TQ]
      ring)

  have hUQ : HasDerivAt UQ
      (2 * ((B x * B x + b x * D) * schurDerivativeQ (b x) (c x) +
        (b x * B x) *
          (schurDerivativeQ_b (b x) (c x) * B x +
            schurDerivativeQ_c (b x) (c x) * c1 x))) x := by
    simpa [UQ] using ((hb.mul hB).mul hQ).const_mul 2
  have hbSq : HasDerivAt bSq (B x * b x + b x * B x) x := by
    change HasDerivAt (b * b) (B x * b x + b x * B x) x
    exact hb.mul hb
  have hVQ := hbSq.mul hSQ
  have hRhsQ0 := (hUQ.const_mul (-1)).sub hVQ
  have hRhsQ : HasDerivAt rhsQ
      (schurSecondOffDiagonalUpdate
        (b x) (c x) (B x) D (c1 x) (2 * C - D)) x := by
    exact hRhsQ0.congr_deriv (by
      dsimp [schurSecondOffDiagonalUpdate, rhsQ, UQ, bSq, SQ, TQ]
      ring)

  have hsum : HasDerivAt (fun y => c y + 3 * b y)
      (c1 x + 3 * B x) x := hc.add (hb.const_mul 3)
  have hdenEventually :
      ∀ᶠ y in 𝓝 x, c y ≠ 0 ∧ c y + 3 * b y ≠ 0 := by
    filter_upwards [hc.continuousAt.eventually_ne hc0,
      hsum.continuousAt.eventually_ne hc3] with y hy0 hy3
    exact ⟨hy0, hy3⟩
  have hrepr :
      (fun y => schurNextOffDiagonalParameterDerivative
        (b y) (c y) (B y) (c1 y)) =ᶠ[𝓝 x] rhsQ := by
    filter_upwards [hdenEventually] with y hy
    change schurNextOffDiagonalParameterDerivative
      (b y) (c y) (B y) (c1 y) = ((fun y => -1 * UQ y) - bSq * SQ) y
    calc
      schurNextOffDiagonalParameterDerivative
          (b y) (c y) (B y) (c1 y) =
        -2 * b y * B y * schurDerivativeQ (b y) (c y) -
          b y ^ 2 *
            (schurDerivativeQ_b (b y) (c y) * B y +
              schurDerivativeQ_c (b y) (c y) * c1 y) :=
        schurNextOffDiagonalParameterDerivative_eq
          (b y) (c y) (B y) (c1 y) hy.1 hy.2
      _ = ((fun y => -1 * UQ y) - bSq * SQ) y := by
        dsimp [UQ, bSq, SQ]
        <;> ring
  exact hRhsQ.congr_of_eventuallyEq hrepr

/-- The algebraic second-order Schur recursion is exactly the derivative
of the first-derivative trajectory wherever the preceding pivots are
nonzero. -/
theorem schurDerivTrajectory_hasSecondDerivAt (lam0 : ℝ) :
    ∀ n : ℕ,
      (∀ k, k < n →
        schurMidpointPivot
            (schurBoundaryTrajectory lam0 (2 - lam0, 1) k).1
            (schurBoundaryTrajectory lam0 (2 - lam0, 1) k).2 lam0 ≠ 0 ∧
        schurMidpointPivot
            (schurBoundaryTrajectory lam0 (2 - lam0, 1) k).1
            (schurBoundaryTrajectory lam0 (2 - lam0, 1) k).2 lam0 +
          3 * (schurBoundaryTrajectory lam0 (2 - lam0, 1) k).2 ≠ 0) →
      HasDerivAt (fun y => (schurDerivTrajectory y n).1)
        (schurSecondDerivTrajectory lam0 n).1 lam0 ∧
      HasDerivAt (fun y => (schurDerivTrajectory y n).2)
        (schurSecondDerivTrajectory lam0 n).2 lam0 := by
  intro n
  induction n with
  | zero =>
      intro _
      constructor
      · simpa [schurDerivTrajectory, schurSecondDerivTrajectory] using
          (hasDerivAt_const lam0 (-1 : ℝ))
      · simpa [schurDerivTrajectory, schurSecondDerivTrajectory] using
          (hasDerivAt_const lam0 (0 : ℝ))
  | succ n ih =>
      intro hden
      have hdenPrev : ∀ k, k < n →
          schurMidpointPivot
              (schurBoundaryTrajectory lam0 (2 - lam0, 1) k).1
              (schurBoundaryTrajectory lam0 (2 - lam0, 1) k).2 lam0 ≠ 0 ∧
          schurMidpointPivot
              (schurBoundaryTrajectory lam0 (2 - lam0, 1) k).1
              (schurBoundaryTrajectory lam0 (2 - lam0, 1) k).2 lam0 +
            3 * (schurBoundaryTrajectory lam0 (2 - lam0, 1) k).2 ≠ 0 := by
        intro k hk
        exact hden k (Nat.lt_succ_of_lt hk)
      obtain ⟨haState, hbState⟩ :=
        schurBoundaryTrajectory_hasDerivAt lam0 n hdenPrev
      obtain ⟨hA0, hB0⟩ := ih hdenPrev
      obtain ⟨hc0, hc3⟩ := hden n (Nat.lt_succ_self n)

      let bPath : ℝ → ℝ := fun y =>
        (schurBoundaryTrajectory y (2 - y, 1) n).2
      let cPath : ℝ → ℝ :=
        ((fun y => 2 * (schurBoundaryTrajectory y (2 - y, 1) n).1) +
          (fun y => y)) -
        (fun y => (schurBoundaryTrajectory y (2 - y, 1) n).2)
      let APath : ℝ → ℝ := fun y => (schurDerivTrajectory y n).1
      let BPath : ℝ → ℝ := fun y => (schurDerivTrajectory y n).2
      let C : ℝ := (schurSecondDerivTrajectory lam0 n).1
      let D : ℝ := (schurSecondDerivTrajectory lam0 n).2

      have hbPath : HasDerivAt bPath (BPath lam0) lam0 := by
        simpa [bPath, BPath] using hbState
      have hcPath : HasDerivAt cPath
          (2 * APath lam0 + 1 - BPath lam0) lam0 := by
        simpa [cPath, APath, BPath] using
          ((haState.const_mul 2).add (hasDerivAt_id' lam0)).sub hbState
      have hAPath : HasDerivAt APath C lam0 := by
        simpa [APath, C] using hA0
      have hBPath : HasDerivAt BPath D lam0 := by
        simpa [BPath, D] using hB0

      have hAstep := schurNextDiagonalParameterDerivative_hasDerivAt_along_path
        bPath cPath APath BPath lam0 C D hbPath hcPath hAPath hBPath hc0 hc3
      have hBstep := schurNextOffDiagonalParameterDerivative_hasDerivAt_along_path
        bPath cPath APath BPath lam0 C D hbPath hcPath hAPath hBPath hc0 hc3

      constructor
      · simpa [schurDerivTrajectory, schurSecondDerivTrajectory,
          bPath, cPath, schurMidpointPivot, APath, BPath, C, D] using hAstep
      · simpa [schurDerivTrajectory, schurSecondDerivTrajectory,
          bPath, cPath, schurMidpointPivot, APath, BPath, C, D] using hBstep

/-- The second derivative identification holds at every level in the
Schur bootstrap parameter interval. -/
theorem schurDerivTrajectory_hasSecondDerivAt_bootstrap
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower schurBootstrapLambdaUpper)
    (n : ℕ) :
    HasDerivAt (fun y => (schurDerivTrajectory y n).1)
      (schurSecondDerivTrajectory lam n).1 lam ∧
    HasDerivAt (fun y => (schurDerivTrajectory y n).2)
      (schurSecondDerivTrajectory lam n).2 lam := by
  apply schurDerivTrajectory_hasSecondDerivAt lam n
  intro k hk
  exact ⟨(schurBootstrap_all_pivots_pos lam hlam k).1.ne',
    (schurBootstrap_all_pivots_pos lam hlam k).2.ne'⟩

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- A rigorous absolute-value estimate for the curvature part
of the second-order Schur update. The proof uses the triangle
inequality term by term; it does not identify the absolute value
of a sum with the sum of absolute values. -/
theorem schurSecondDerivativeCurvature_inner_abs_bound
    (rbb rbc rcc rb rc B c1 D c2 : ℝ)
    (hbb : |rbb| ≤ 100)
    (hbc : |rbc| ≤ 100)
    (hcc : |rcc| ≤ 100)
    (hb : |rb| ≤ 3)
    (hc : |rc| ≤ 3) :
    |rbb * B ^ 2 +
      2 * rbc * B * c1 +
      rcc * c1 ^ 2 +
      rb * D +
      rc * c2| ≤
      100 * (|B| ^ 2 +
        2 * |B| * |c1| +
        |c1| ^ 2 + |D| + |c2|) := by
  have htri :
      |rbb * B ^ 2 +
        2 * rbc * B * c1 +
        rcc * c1 ^ 2 +
        rb * D +
        rc * c2| ≤
      |rbb * B ^ 2| +
        |2 * rbc * B * c1| +
        |rcc * c1 ^ 2| +
        |rb * D| +
        |rc * c2| := by
    have h1 := abs_add_le
      (rbb * B ^ 2 +
        2 * rbc * B * c1 +
        rcc * c1 ^ 2 + rb * D)
      (rc * c2)
    have h2 := abs_add_le
      (rbb * B ^ 2 +
        2 * rbc * B * c1 +
        rcc * c1 ^ 2)
      (rb * D)
    have h3 := abs_add_le
      (rbb * B ^ 2 + 2 * rbc * B * c1)
      (rcc * c1 ^ 2)
    have h4 := abs_add_le
      (rbb * B ^ 2)
      (2 * rbc * B * c1)
    nlinarith [h1, h2, h3, h4]

  have hterm1 :
      |rbb * B ^ 2| ≤ 100 * |B| ^ 2 := by
    calc
      |rbb * B ^ 2| = |rbb| * |B| ^ 2 := by
        simp [abs_mul, abs_pow]
      _ ≤ 100 * |B| ^ 2 :=
        mul_le_mul_of_nonneg_right hbb (sq_nonneg (|B|))

  have hcoeff2 : 2 * |rbc| ≤ 200 := by
    nlinarith [hbc]

  have hprod2 : 0 ≤ |B| * |c1| :=
    mul_nonneg (abs_nonneg B) (abs_nonneg c1)

  have hterm2 :
      |2 * rbc * B * c1| ≤ 200 * |B| * |c1| := by
    calc
      |2 * rbc * B * c1| =
          (2 * |rbc|) * (|B| * |c1|) := by
        simp [abs_mul]
        ring
      _ ≤ 200 * (|B| * |c1|) :=
        mul_le_mul_of_nonneg_right hcoeff2 hprod2
      _ = 200 * |B| * |c1| := by ring

  have hterm3 :
      |rcc * c1 ^ 2| ≤ 100 * |c1| ^ 2 := by
    calc
      |rcc * c1 ^ 2| = |rcc| * |c1| ^ 2 := by
        simp [abs_mul, abs_pow]
      _ ≤ 100 * |c1| ^ 2 :=
        mul_le_mul_of_nonneg_right hcc (sq_nonneg (|c1|))

  have hterm4 :
      |rb * D| ≤ 3 * |D| := by
    calc
      |rb * D| = |rb| * |D| := by simp [abs_mul]
      _ ≤ 3 * |D| :=
        mul_le_mul_of_nonneg_right hb (abs_nonneg D)

  have hterm5 :
      |rc * c2| ≤ 3 * |c2| := by
    calc
      |rc * c2| = |rc| * |c2| := by simp [abs_mul]
      _ ≤ 3 * |c2| :=
        mul_le_mul_of_nonneg_right hc (abs_nonneg c2)

  calc
    |rbb * B ^ 2 +
        2 * rbc * B * c1 +
        rcc * c1 ^ 2 +
        rb * D +
        rc * c2| ≤
      |rbb * B ^ 2| +
        |2 * rbc * B * c1| +
        |rcc * c1 ^ 2| +
        |rb * D| +
        |rc * c2| := htri
    _ ≤
      100 * |B| ^ 2 +
        200 * |B| * |c1| +
        100 * |c1| ^ 2 +
        3 * |D| + 3 * |c2| := by
          nlinarith [hterm1, hterm2, hterm3, hterm4, hterm5]
    _ ≤
      100 * (|B| ^ 2 +
        2 * |B| * |c1| +
        |c1| ^ 2 + |D| + |c2|) := by
          nlinarith [abs_nonneg D, abs_nonneg c2]

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- One-step absolute-value bounds for both components of the
second-order Schur derivative recurrence. The curvature contribution
is controlled by the previously proved triangle-inequality lemma. -/
theorem schurSecondDerivativeUpdates_abs_bounds
    (b c B C D c1 c2 : ℝ)
    (hP : |schurDerivativeP b c| ≤ 2)
    (hQ : |schurDerivativeQ b c| ≤ 1)
    (hPb : |schurDerivativeP_b b c| ≤ 3)
    (hPc : |schurDerivativeP_c b c| ≤ 3)
    (hQb : |schurDerivativeQ_b b c| ≤ 3)
    (hQc : |schurDerivativeQ_c b c| ≤ 3)
    (hPbb : |schurDerivativeP_bb b c| ≤ 100)
    (hPbc : |schurDerivativeP_bc b c| ≤ 100)
    (hPcc : |schurDerivativeP_cc b c| ≤ 100)
    (hQbb : |schurDerivativeQ_bb b c| ≤ 100)
    (hQbc : |schurDerivativeQ_bc b c| ≤ 100)
    (hQcc : |schurDerivativeQ_cc b c| ≤ 100) :
    |schurSecondDiagonalUpdate b c B C D c1 c2| ≤
        |C| +
          4 * (|B| ^ 2 + |b| * |D|) +
          12 * |b| * |B| * (|B| + |c1|) +
          100 * |b| ^ 2 *
            (|B| ^ 2 + 2 * |B| * |c1| + |c1| ^ 2 +
              |D| + |c2|) ∧
    |schurSecondOffDiagonalUpdate b c B D c1 c2| ≤
        2 * (|B| ^ 2 + |b| * |D|) +
          12 * |b| * |B| * (|B| + |c1|) +
          100 * |b| ^ 2 *
            (|B| ^ 2 + 2 * |B| * |c1| + |c1| ^ 2 +
              |D| + |c2|) ∧
    |schurSecondDiagonalUpdate b c B C D c1 c2 - C| ≤
        4 * (|B| ^ 2 + |b| * |D|) +
          12 * |b| * |B| * (|B| + |c1|) +
          100 * |b| ^ 2 *
            (|B| ^ 2 + 2 * |B| * |c1| + |c1| ^ 2 +
              |D| + |c2|) := by
  let u : ℝ := |B| ^ 2 + |b| * |D|
  let v : ℝ := |B| + |c1|
  let w : ℝ :=
    |B| ^ 2 + 2 * |B| * |c1| + |c1| ^ 2 + |D| + |c2|

  have hu : 0 ≤ u := by
    dsimp [u]
    positivity

  have hbase :
      |B ^ 2 + b * D| ≤ u := by
    calc
      |B ^ 2 + b * D| ≤ |B ^ 2| + |b * D| :=
        abs_add_le _ _
      _ = u := by
        simp [u, abs_mul, abs_pow]

  have hsum4 (x y z t : ℝ) :
      |x + y + z + t| ≤ |x| + |y| + |z| + |t| := by
    calc
      |x + y + z + t| = |(x + y) + (z + t)| := by
        congr 1 <;> ring
      _ ≤ |x + y| + |z + t| := abs_add_le _ _
      _ ≤ (|x| + |y|) + (|z| + |t|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = |x| + |y| + |z| + |t| := by ring

  have hmulP :
      |B ^ 2 + b * D| * |schurDerivativeP b c| ≤ u * 2 :=
    mul_le_mul hbase hP
      (abs_nonneg (schurDerivativeP b c)) hu

  have hmulQ :
      |B ^ 2 + b * D| * |schurDerivativeQ b c| ≤ u * 1 :=
    mul_le_mul hbase hQ
      (abs_nonneg (schurDerivativeQ b c)) hu

  have hPfirst :
      |2 * (B ^ 2 + b * D) * schurDerivativeP b c| ≤ 4 * u := by
    calc
      |2 * (B ^ 2 + b * D) * schurDerivativeP b c| =
          2 * |B ^ 2 + b * D| * |schurDerivativeP b c| := by
        norm_num [abs_mul]
      _ ≤ 2 * u * 2 := by nlinarith [hmulP]
      _ = 4 * u := by ring

  have hQfirst :
      |2 * (B ^ 2 + b * D) * schurDerivativeQ b c| ≤ 2 * u := by
    calc
      |2 * (B ^ 2 + b * D) * schurDerivativeQ b c| =
          2 * |B ^ 2 + b * D| * |schurDerivativeQ b c| := by
        norm_num [abs_mul]
      _ ≤ 2 * u * 1 := by nlinarith [hmulQ]
      _ = 2 * u := by ring

  have hPcross :
      |schurDerivativeP_b b c * B +
        schurDerivativeP_c b c * c1| ≤ 3 * v := by
    calc
      |schurDerivativeP_b b c * B +
          schurDerivativeP_c b c * c1| ≤
          |schurDerivativeP_b b c * B| +
            |schurDerivativeP_c b c * c1| :=
        abs_add_le _ _
      _ = |schurDerivativeP_b b c| * |B| +
          |schurDerivativeP_c b c| * |c1| := by
        simp [abs_mul]
      _ ≤ 3 * |B| + 3 * |c1| :=
        add_le_add
          (mul_le_mul_of_nonneg_right hPb (abs_nonneg B))
          (mul_le_mul_of_nonneg_right hPc (abs_nonneg c1))
      _ = 3 * v := by
        dsimp [v]
        ring

  have hQcross :
      |schurDerivativeQ_b b c * B +
        schurDerivativeQ_c b c * c1| ≤ 3 * v := by
    calc
      |schurDerivativeQ_b b c * B +
          schurDerivativeQ_c b c * c1| ≤
          |schurDerivativeQ_b b c * B| +
            |schurDerivativeQ_c b c * c1| :=
        abs_add_le _ _
      _ = |schurDerivativeQ_b b c| * |B| +
          |schurDerivativeQ_c b c| * |c1| := by
        simp [abs_mul]
      _ ≤ 3 * |B| + 3 * |c1| :=
        add_le_add
          (mul_le_mul_of_nonneg_right hQb (abs_nonneg B))
          (mul_le_mul_of_nonneg_right hQc (abs_nonneg c1))
      _ = 3 * v := by
        dsimp [v]
        ring

  have hPcrossTerm :
      |4 * b * B *
        (schurDerivativeP_b b c * B +
          schurDerivativeP_c b c * c1)| ≤
        12 * |b| * |B| * v := by
    calc
      |4 * b * B *
          (schurDerivativeP_b b c * B +
            schurDerivativeP_c b c * c1)| =
          4 * |b| * |B| *
            |schurDerivativeP_b b c * B +
              schurDerivativeP_c b c * c1| := by
        norm_num [abs_mul]
      _ ≤ 4 * |b| * |B| * (3 * v) :=
        mul_le_mul_of_nonneg_left hPcross (by positivity)
      _ = 12 * |b| * |B| * v := by ring

  have hQcrossTerm :
      |4 * b * B *
        (schurDerivativeQ_b b c * B +
          schurDerivativeQ_c b c * c1)| ≤
        12 * |b| * |B| * v := by
    calc
      |4 * b * B *
          (schurDerivativeQ_b b c * B +
            schurDerivativeQ_c b c * c1)| =
          4 * |b| * |B| *
            |schurDerivativeQ_b b c * B +
              schurDerivativeQ_c b c * c1| := by
        norm_num [abs_mul]
      _ ≤ 4 * |b| * |B| * (3 * v) :=
        mul_le_mul_of_nonneg_left hQcross (by positivity)
      _ = 12 * |b| * |B| * v := by ring

  have hPinner :=
    schurSecondDerivativeCurvature_inner_abs_bound
      (schurDerivativeP_bb b c)
      (schurDerivativeP_bc b c)
      (schurDerivativeP_cc b c)
      (schurDerivativeP_b b c)
      (schurDerivativeP_c b c)
      B c1 D c2 hPbb hPbc hPcc hPb hPc

  have hQinner :=
    schurSecondDerivativeCurvature_inner_abs_bound
      (schurDerivativeQ_bb b c)
      (schurDerivativeQ_bc b c)
      (schurDerivativeQ_cc b c)
      (schurDerivativeQ_b b c)
      (schurDerivativeQ_c b c)
      B c1 D c2 hQbb hQbc hQcc hQb hQc

  have hPcurv :
      |b ^ 2 *
        (schurDerivativeP_bb b c * B ^ 2 +
          2 * schurDerivativeP_bc b c * B * c1 +
          schurDerivativeP_cc b c * c1 ^ 2 +
          schurDerivativeP_b b c * D +
          schurDerivativeP_c b c * c2)| ≤
        100 * |b| ^ 2 * w := by
    calc
      |b ^ 2 *
          (schurDerivativeP_bb b c * B ^ 2 +
            2 * schurDerivativeP_bc b c * B * c1 +
            schurDerivativeP_cc b c * c1 ^ 2 +
            schurDerivativeP_b b c * D +
            schurDerivativeP_c b c * c2)| =
          |b| ^ 2 *
            |schurDerivativeP_bb b c * B ^ 2 +
              2 * schurDerivativeP_bc b c * B * c1 +
              schurDerivativeP_cc b c * c1 ^ 2 +
              schurDerivativeP_b b c * D +
              schurDerivativeP_c b c * c2| := by
        simp [abs_mul, abs_pow]
      _ ≤ |b| ^ 2 * (100 * w) :=
        mul_le_mul_of_nonneg_left hPinner (sq_nonneg (|b|))
      _ = 100 * |b| ^ 2 * w := by ring

  have hQcurv :
      |b ^ 2 *
        (schurDerivativeQ_bb b c * B ^ 2 +
          2 * schurDerivativeQ_bc b c * B * c1 +
          schurDerivativeQ_cc b c * c1 ^ 2 +
          schurDerivativeQ_b b c * D +
          schurDerivativeQ_c b c * c2)| ≤
        100 * |b| ^ 2 * w := by
    calc
      |b ^ 2 *
          (schurDerivativeQ_bb b c * B ^ 2 +
            2 * schurDerivativeQ_bc b c * B * c1 +
            schurDerivativeQ_cc b c * c1 ^ 2 +
            schurDerivativeQ_b b c * D +
            schurDerivativeQ_c b c * c2)| =
          |b| ^ 2 *
            |schurDerivativeQ_bb b c * B ^ 2 +
              2 * schurDerivativeQ_bc b c * B * c1 +
              schurDerivativeQ_cc b c * c1 ^ 2 +
              schurDerivativeQ_b b c * D +
              schurDerivativeQ_c b c * c2| := by
        simp [abs_mul, abs_pow]
      _ ≤ |b| ^ 2 * (100 * w) :=
        mul_le_mul_of_nonneg_left hQinner (sq_nonneg (|b|))
      _ = 100 * |b| ^ 2 * w := by ring

  have hdiagTri :
      |schurSecondDiagonalUpdate b c B C D c1 c2| ≤
        |C| +
          |2 * (B ^ 2 + b * D) * schurDerivativeP b c| +
          |4 * b * B *
            (schurDerivativeP_b b c * B +
              schurDerivativeP_c b c * c1)| +
          |b ^ 2 *
            (schurDerivativeP_bb b c * B ^ 2 +
              2 * schurDerivativeP_bc b c * B * c1 +
              schurDerivativeP_cc b c * c1 ^ 2 +
              schurDerivativeP_b b c * D +
              schurDerivativeP_c b c * c2)| := by
    dsimp [schurSecondDiagonalUpdate]
    calc
      |C - 2 * (B ^ 2 + b * D) * schurDerivativeP b c -
          4 * b * B *
            (schurDerivativeP_b b c * B +
              schurDerivativeP_c b c * c1) -
          b ^ 2 *
            (schurDerivativeP_bb b c * B ^ 2 +
              2 * schurDerivativeP_bc b c * B * c1 +
              schurDerivativeP_cc b c * c1 ^ 2 +
              schurDerivativeP_b b c * D +
              schurDerivativeP_c b c * c2)| =
        |C + (-(2 * (B ^ 2 + b * D) * schurDerivativeP b c)) +
          (-(4 * b * B *
            (schurDerivativeP_b b c * B +
              schurDerivativeP_c b c * c1))) +
          (-(b ^ 2 *
            (schurDerivativeP_bb b c * B ^ 2 +
              2 * schurDerivativeP_bc b c * B * c1 +
              schurDerivativeP_cc b c * c1 ^ 2 +
              schurDerivativeP_b b c * D +
              schurDerivativeP_c b c * c2)))| := by
                congr 1 <;> ring
      _ ≤
        |C| +
          |-(2 * (B ^ 2 + b * D) * schurDerivativeP b c)| +
          |-(4 * b * B *
            (schurDerivativeP_b b c * B +
              schurDerivativeP_c b c * c1))| +
          |-(b ^ 2 *
            (schurDerivativeP_bb b c * B ^ 2 +
              2 * schurDerivativeP_bc b c * B * c1 +
              schurDerivativeP_cc b c * c1 ^ 2 +
              schurDerivativeP_b b c * D +
              schurDerivativeP_c b c * c2))| :=
        hsum4 _ _ _ _
      _ = _ := by simp

  have hOffTri :
      |schurSecondOffDiagonalUpdate b c B D c1 c2| ≤
        |2 * (B ^ 2 + b * D) * schurDerivativeQ b c| +
          |4 * b * B *
            (schurDerivativeQ_b b c * B +
              schurDerivativeQ_c b c * c1)| +
          |b ^ 2 *
            (schurDerivativeQ_bb b c * B ^ 2 +
              2 * schurDerivativeQ_bc b c * B * c1 +
              schurDerivativeQ_cc b c * c1 ^ 2 +
              schurDerivativeQ_b b c * D +
              schurDerivativeQ_c b c * c2)| := by
    dsimp [schurSecondOffDiagonalUpdate]
    calc
      |-2 * (B ^ 2 + b * D) * schurDerivativeQ b c -
          4 * b * B *
            (schurDerivativeQ_b b c * B +
              schurDerivativeQ_c b c * c1) -
          b ^ 2 *
            (schurDerivativeQ_bb b c * B ^ 2 +
              2 * schurDerivativeQ_bc b c * B * c1 +
              schurDerivativeQ_cc b c * c1 ^ 2 +
              schurDerivativeQ_b b c * D +
              schurDerivativeQ_c b c * c2)| =
        |0 + (-(2 * (B ^ 2 + b * D) * schurDerivativeQ b c)) +
          (-(4 * b * B *
            (schurDerivativeQ_b b c * B +
              schurDerivativeQ_c b c * c1))) +
          (-(b ^ 2 *
            (schurDerivativeQ_bb b c * B ^ 2 +
              2 * schurDerivativeQ_bc b c * B * c1 +
              schurDerivativeQ_cc b c * c1 ^ 2 +
              schurDerivativeQ_b b c * D +
              schurDerivativeQ_c b c * c2)))| := by
                congr 1 <;> ring
      _ ≤
        |0| +
          |-(2 * (B ^ 2 + b * D) * schurDerivativeQ b c)| +
          |-(4 * b * B *
            (schurDerivativeQ_b b c * B +
              schurDerivativeQ_c b c * c1))| +
          |-(b ^ 2 *
            (schurDerivativeQ_bb b c * B ^ 2 +
              2 * schurDerivativeQ_bc b c * B * c1 +
              schurDerivativeQ_cc b c * c1 ^ 2 +
              schurDerivativeQ_b b c * D +
              schurDerivativeQ_c b c * c2))| :=
        hsum4 _ _ _ _
      _ = _ := by simp

  dsimp [u, v, w] at hPfirst hQfirst hPcrossTerm hQcrossTerm hPcurv hQcurv

  have hdiagDeltaTri :
      |schurSecondDiagonalUpdate b c B C D c1 c2 - C| ≤
        |2 * (B ^ 2 + b * D) * schurDerivativeP b c| +
          |4 * b * B *
            (schurDerivativeP_b b c * B +
              schurDerivativeP_c b c * c1)| +
          |b ^ 2 *
            (schurDerivativeP_bb b c * B ^ 2 +
              2 * schurDerivativeP_bc b c * B * c1 +
              schurDerivativeP_cc b c * c1 ^ 2 +
              schurDerivativeP_b b c * D +
              schurDerivativeP_c b c * c2)| := by
    dsimp [schurSecondDiagonalUpdate]
    calc
      |C - 2 * (B ^ 2 + b * D) * schurDerivativeP b c -
          4 * b * B *
            (schurDerivativeP_b b c * B +
              schurDerivativeP_c b c * c1) -
          b ^ 2 *
            (schurDerivativeP_bb b c * B ^ 2 +
              2 * schurDerivativeP_bc b c * B * c1 +
              schurDerivativeP_cc b c * c1 ^ 2 +
              schurDerivativeP_b b c * D +
              schurDerivativeP_c b c * c2) - C| =
        |-(2 * (B ^ 2 + b * D) * schurDerivativeP b c) +
          -(4 * b * B *
            (schurDerivativeP_b b c * B +
              schurDerivativeP_c b c * c1)) +
          -(b ^ 2 *
            (schurDerivativeP_bb b c * B ^ 2 +
              2 * schurDerivativeP_bc b c * B * c1 +
              schurDerivativeP_cc b c * c1 ^ 2 +
              schurDerivativeP_b b c * D +
              schurDerivativeP_c b c * c2)) + 0| := by
                congr 1 <;> ring
      _ ≤
        |-(2 * (B ^ 2 + b * D) * schurDerivativeP b c)| +
          |-(4 * b * B *
            (schurDerivativeP_b b c * B +
              schurDerivativeP_c b c * c1))| +
          |-(b ^ 2 *
            (schurDerivativeP_bb b c * B ^ 2 +
              2 * schurDerivativeP_bc b c * B * c1 +
              schurDerivativeP_cc b c * c1 ^ 2 +
              schurDerivativeP_b b c * D +
              schurDerivativeP_c b c * c2))| + |0| :=
        hsum4 _ _ _ _
      _ = _ := by simp

  have hdiagDelta :
      |schurSecondDiagonalUpdate b c B C D c1 c2 - C| ≤
        4 * (|B| ^ 2 + |b| * |D|) +
          12 * |b| * |B| * (|B| + |c1|) +
          100 * |b| ^ 2 *
            (|B| ^ 2 + 2 * |B| * |c1| + |c1| ^ 2 +
              |D| + |c2|) := by
    calc
      |schurSecondDiagonalUpdate b c B C D c1 c2 - C| ≤
          |2 * (B ^ 2 + b * D) * schurDerivativeP b c| +
            |4 * b * B *
              (schurDerivativeP_b b c * B +
                schurDerivativeP_c b c * c1)| +
            |b ^ 2 *
              (schurDerivativeP_bb b c * B ^ 2 +
                2 * schurDerivativeP_bc b c * B * c1 +
                schurDerivativeP_cc b c * c1 ^ 2 +
                schurDerivativeP_b b c * D +
                schurDerivativeP_c b c * c2)| := hdiagDeltaTri
      _ ≤
          4 * (|B| ^ 2 + |b| * |D|) +
            12 * |b| * |B| * (|B| + |c1|) +
            100 * |b| ^ 2 *
              (|B| ^ 2 + 2 * |B| * |c1| + |c1| ^ 2 +
                |D| + |c2|) := by
        linarith [hPfirst, hPcrossTerm, hPcurv]

  refine ⟨?_, ?_, ?_⟩
  · calc
      |schurSecondDiagonalUpdate b c B C D c1 c2| ≤
        |C| +
          |2 * (B ^ 2 + b * D) * schurDerivativeP b c| +
          |4 * b * B *
            (schurDerivativeP_b b c * B +
              schurDerivativeP_c b c * c1)| +
          |b ^ 2 *
            (schurDerivativeP_bb b c * B ^ 2 +
              2 * schurDerivativeP_bc b c * B * c1 +
              schurDerivativeP_cc b c * c1 ^ 2 +
              schurDerivativeP_b b c * D +
              schurDerivativeP_c b c * c2)| := hdiagTri
      _ ≤
        |C| +
          4 * (|B| ^ 2 + |b| * |D|) +
          12 * |b| * |B| * (|B| + |c1|) +
          100 * |b| ^ 2 *
            (|B| ^ 2 + 2 * |B| * |c1| + |c1| ^ 2 +
              |D| + |c2|) := by
        linarith [hPfirst, hPcrossTerm, hPcurv]
  · calc
      |schurSecondOffDiagonalUpdate b c B D c1 c2| ≤
        |2 * (B ^ 2 + b * D) * schurDerivativeQ b c| +
          |4 * b * B *
            (schurDerivativeQ_b b c * B +
              schurDerivativeQ_c b c * c1)| +
          |b ^ 2 *
            (schurDerivativeQ_bb b c * B ^ 2 +
              2 * schurDerivativeQ_bc b c * B * c1 +
              schurDerivativeQ_cc b c * c1 ^ 2 +
              schurDerivativeQ_b b c * D +
              schurDerivativeQ_c b c * c2)| := hOffTri
      _ ≤
        2 * (|B| ^ 2 + |b| * |D|) +
          12 * |b| * |B| * (|B| + |c1|) +
          100 * |b| ^ 2 *
            (|B| ^ 2 + 2 * |B| * |c1| + |c1| ^ 2 +
              |D| + |c2|) := by
        linarith [hQfirst, hQcrossTerm, hQcurv]
  · exact hdiagDelta

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- The six second partial derivatives are uniformly bounded on
every state of the bootstrap Schur trajectory, including its finite
prefix and its invariant geometric tail. -/
noncomputable def schurSecondDerivativeFactorsAt
    (lam : ℝ) (n : ℕ) : Prop :=
  let state := schurBoundaryTrajectory lam (2 - lam, 1) n
  let b := state.2
  let c := schurMidpointPivot state.1 state.2 lam
  |schurDerivativeP_bb b c| ≤ 100 ∧
  |schurDerivativeP_bc b c| ≤ 100 ∧
  |schurDerivativeP_cc b c| ≤ 100 ∧
  |schurDerivativeQ_bb b c| ≤ 100 ∧
  |schurDerivativeQ_bc b c| ≤ 100 ∧
  |schurDerivativeQ_cc b c| ≤ 100

/-- The wide second-derivative factor box covers every bootstrap level.
Levels zero, one and two use their explicit state enclosures; from
level three onward the invariant tail box applies. -/
theorem schurSecondDerivativeFactors_bootstrap
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    schurSecondDerivativeFactorsAt lam n := by
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlamUpper : lam ≤ (131 / 100 : ℝ) :=
    le_trans hlam.2 hwindow.2.2.2

  let state := schurBoundaryTrajectory lam (2 - lam, 1) n
  let b := state.2
  let c := schurMidpointPivot state.1 state.2 lam

  by_cases hn0 : n = 0
  · subst n
    have hbEq : b = 1 := by
      simp [b, state, schurBoundaryTrajectory]
    have hcEq :
        c = 2 * (2 - lam) + lam - 1 := by
      simp [c, state, schurBoundaryTrajectory, schurMidpointPivot]
    have hcLower : (13 / 10 : ℝ) ≤ c := by
      rw [hcEq]
      nlinarith
    have hcUpper : c ≤ 2 := by
      rw [hcEq]
      nlinarith
    have hc3Lower : (23 / 20 : ℝ) ≤ c + 3 * b := by
      rw [hcEq, hbEq]
      nlinarith
    have hbox := schurSecondDerivativeFactors_coarse_box
      b c
      (by norm_num [hbEq])
      (by norm_num [hbEq])
      hcLower hcUpper hc3Lower
    simpa [schurSecondDerivativeFactorsAt, state, b, c] using hbox

  by_cases hn1 : n = 1
  · subst n
    have hlevel := schurBootstrap_levelOne_state_box lam hlam

    have haLower :
        (12356 / 10 ^ 6 : ℝ) ≤ state.1 := by
      have h := hlevel.1.1
      calc
        (12356 / 10 ^ 6 : ℝ) ≤
            (1235695422588800493636603471580679174544749349869 /
              10 ^ 50 : ℝ) := by norm_num
        _ ≤ state.1 := by simpa [state] using h

    have haUpper :
        state.1 ≤ (12357 / 10 ^ 6 : ℝ) := by
      have h := hlevel.1.2
      exact le_trans (by simpa [state] using h)
        (by norm_num)

    have hbPreciseLower :
        -(8711 / 100000 : ℝ) ≤ state.2 := by
      have h := hlevel.2.1
      calc
        -(8711 / 100000 : ℝ) ≤
            -(8710298126456400450881962728061450813934618792872 /
              10 ^ 50 : ℝ) := by norm_num
        _ ≤ state.2 := by simpa [state] using h

    have hbUpper : state.2 ≤ 0 := by
      have h := hlevel.2.2
      exact le_trans (by simpa [state] using h)
        (by norm_num)

    have hcLower : (13 / 10 : ℝ) ≤ c := by
      dsimp [c, schurMidpointPivot]
      nlinarith [haLower, hbUpper, hlamLower]

    have hcUpper : c ≤ 2 := by
      dsimp [c, schurMidpointPivot]
      nlinarith [haUpper, hbPreciseLower, hlamUpper]

    have hc3Lower : (23 / 20 : ℝ) ≤ c + 3 * b := by
      dsimp [b, c, state, schurMidpointPivot]
      nlinarith [haLower, hbPreciseLower, hlamLower]

    have hbLower : -(1 : ℝ) ≤ b := by
      dsimp [b, state]
      linarith [hbPreciseLower]

    have hbUpperWide : b ≤ 1 := by
      dsimp [b, state]
      linarith [hbUpper]

    have hbox := schurSecondDerivativeFactors_coarse_box
      b c hbLower hbUpperWide hcLower hcUpper hc3Lower
    simpa [schurSecondDerivativeFactorsAt, state, b, c] using hbox

  by_cases hn2 : n = 2
  · subst n
    have hlevel := schurBootstrap_levelTwo_state_box lam hlam

    have haBounds : |state.1| ≤ (1 / 1000 : ℝ) := by
      simpa [state] using hlevel.1
    have ha := abs_le.mp haBounds

    have hbLower : -(7 / 1000 : ℝ) ≤ state.2 := by
      simpa [state] using hlevel.2.1
    have hbUpper : state.2 ≤ 0 := by
      simpa [state] using hlevel.2.2

    have hcLower : (13 / 10 : ℝ) ≤ c := by
      dsimp [c, schurMidpointPivot]
      nlinarith [ha.1, hbUpper, hlamLower]

    have hcUpper : c ≤ 2 := by
      dsimp [c, schurMidpointPivot]
      nlinarith [ha.2, hbLower, hlamUpper]

    have hc3Lower : (23 / 20 : ℝ) ≤ c + 3 * b := by
      dsimp [b, c, state, schurMidpointPivot]
      nlinarith [ha.1, hbLower, hlamLower]

    have hbLowerWide : -(1 : ℝ) ≤ b := by
      dsimp [b, state]
      linarith [hbLower]

    have hbUpperWide : b ≤ 1 := by
      dsimp [b, state]
      linarith [hbUpper]

    have hbox := schurSecondDerivativeFactors_coarse_box
      b c hbLowerWide hbUpperWide hcLower hcUpper hc3Lower
    simpa [schurSecondDerivativeFactorsAt, state, b, c] using hbox

  have hn3 : 3 ≤ n := by omega
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k :=
    ⟨n - 3, by omega⟩

  let s3 : ℝ × ℝ :=
    schurBoundaryTrajectory lam (2 - lam, 1) 3
  have hstart := schurBootstrap_levelThree_state_box lam hlam
  have htail := schurBoundaryTrajectory_coarse_state_box
    lam s3.1 s3.2 hstart.1 hstart.2.1 hstart.2.2
    hlamLower hlamUpper k

  have hstate :
      |state.1| ≤ (1 / 400 : ℝ) ∧
      -(1 / 20000 : ℝ) ≤ state.2 ∧
      state.2 ≤ 0 := by
    change
      |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + k)).1| ≤
          (1 / 400 : ℝ) ∧
        -(1 / 20000 : ℝ) ≤
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + k)).2 ∧
        (schurBoundaryTrajectory lam (2 - lam, 1) (3 + k)).2 ≤ 0
    rw [schurBoundaryTrajectory_add lam (2 - lam, 1) 3 k]
    simpa [s3] using htail

  have ha := abs_le.mp hstate.1

  have hcLower : (13 / 10 : ℝ) ≤ c := by
    dsimp [c, schurMidpointPivot]
    nlinarith [ha.1, hstate.2.2, hlamLower]

  have hcUpper : c ≤ 2 := by
    dsimp [c, schurMidpointPivot]
    nlinarith [ha.2, hstate.2.1, hlamUpper]

  have hc3Lower : (23 / 20 : ℝ) ≤ c + 3 * b := by
    dsimp [b, c, state, schurMidpointPivot]
    nlinarith [ha.1, hstate.2.1, hlamLower]

  have hbLower : -(1 : ℝ) ≤ b := by
    dsimp [b, state]
    linarith [hstate.2.1]

  have hbUpper : b ≤ 1 := by
    dsimp [b, state]
    linarith [hstate.2.2]

  have hbox := schurSecondDerivativeFactors_coarse_box
    b c hbLower hbUpper hcLower hcUpper hc3Lower
  simpa [schurSecondDerivativeFactorsAt, state, b, c] using hbox

end PhiGenesis.SpectralGap


namespace PhiGenesis.SpectralGap

/-- The second c-partials at the initial Schur state are bounded by
one on the bootstrap parameter interval. -/
private theorem schurSecondDerivative_levelZero_cc_bounds
    (c : ℝ)
    (hcLower : (169 / 100 : ℝ) ≤ c)
    (hcUpper : c ≤ (17 / 10 : ℝ)) :
    |schurDerivativeP_cc 1 c| ≤ 1 ∧
    |schurDerivativeQ_cc 1 c| ≤ 1 := by
  have hcPos : 0 < c := by linarith
  have hc3Lower : (469 / 100 : ℝ) ≤ c + 3 := by
    linarith
  have hcCubeLower :
      (169 / 100 : ℝ) ^ 3 ≤ c ^ 3 := by
    gcongr
  have hc3CubeLower :
      (469 / 100 : ℝ) ^ 3 ≤ (c + 3) ^ 3 := by
    gcongr
  have hdenLower :
      (400 : ℝ) ≤ c ^ 3 * (c + 3) ^ 3 := by
    calc
      400 ≤ (169 / 100 : ℝ) ^ 3 * (469 / 100 : ℝ) ^ 3 := by
        norm_num
      _ ≤ c ^ 3 * (c + 3) ^ 3 :=
        mul_le_mul hcCubeLower hc3CubeLower
          (by norm_num) (by positivity)

  have hcSqUpper : c ^ 2 ≤ (17 / 10 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg
      (sub_nonneg.mpr hcUpper)
      (add_nonneg hcPos.le (by norm_num : (0 : ℝ) ≤ 17 / 10))]
  have hcCubeUpper : c ^ 3 ≤ (17 / 10 : ℝ) ^ 3 := by
    calc
      c ^ 3 = c * c ^ 2 := by ring
      _ ≤ (17 / 10 : ℝ) * (17 / 10 : ℝ) ^ 2 :=
        mul_le_mul hcUpper hcSqUpper
          (sq_nonneg c) (by norm_num)
      _ = (17 / 10 : ℝ) ^ 3 := by ring

  have hpolyP :
      9 + 9 * c + 3 * c ^ 2 + c ^ 3 ≤ 40 := by
    nlinarith [hcUpper, hcSqUpper, hcCubeUpper]

  have hpolyQ :
      |9 + 9 * c + 3 * c ^ 2 - c ^ 3| ≤ 40 := by
    rw [abs_le]
    constructor <;> nlinarith [hcSqUpper, hcCubeUpper, hcPos]

  have hPnum :
      |4 * (9 + 9 * c + 3 * c ^ 2 + c ^ 3)| ≤ 200 := by
    rw [abs_of_nonneg (by positivity :
      0 ≤ 4 * (9 + 9 * c + 3 * c ^ 2 + c ^ 3))]
    nlinarith [hpolyP]

  have hQnum :
      |-2 * (9 + 9 * c + 3 * c ^ 2 - c ^ 3)| ≤ 200 := by
    calc
      |-2 * (9 + 9 * c + 3 * c ^ 2 - c ^ 3)| =
          2 * |9 + 9 * c + 3 * c ^ 2 - c ^ 3| := by
        norm_num [abs_mul]
      _ ≤ 80 := by nlinarith [hpolyQ]
      _ ≤ 200 := by norm_num

  have hdenPos : 0 < c ^ 3 * (c + 3) ^ 3 := by
    positivity

  constructor
  · unfold schurDerivativeP_cc
    norm_num
    rw [abs_div, abs_of_pos hdenPos]
    calc
      |4 * (9 + 9 * c + 3 * c ^ 2 + c ^ 3)| /
          (c ^ 3 * (c + 3) ^ 3) ≤
        200 / (c ^ 3 * (c + 3) ^ 3) := by
          apply div_le_div_of_nonneg_right
          · simpa using hPnum
          · exact le_of_lt hdenPos
      _ ≤ 1 := by
        apply (div_le_iff₀ hdenPos).2
        linarith [hdenLower]
  · unfold schurDerivativeQ_cc
    norm_num
    rw [abs_div, abs_of_pos hdenPos]
    calc
      |-(2 * (9 + 9 * c + 3 * c ^ 2 - c ^ 3))| /
          (c ^ 3 * (c + 3) ^ 3) ≤
        200 / (c ^ 3 * (c + 3) ^ 3) := by
          apply div_le_div_of_nonneg_right
          · simpa using hQnum
          · exact le_of_lt hdenPos
      _ ≤ 1 := by
        apply (div_le_iff₀ hdenPos).2
        linarith [hdenLower]


/-- A single second-order trajectory step is bounded by the
factor estimates already proved for the first and second partials. -/
private theorem schurSecondDerivTrajectory_step_abs_bounds
    (lam : ℝ) (n : ℕ)
    (hFirst : schurDerivativeFactorsAt lam n)
    (hSecond : schurSecondDerivativeFactorsAt lam n) :
    |(schurSecondDerivTrajectory lam (n + 1)).1| ≤
      |(schurSecondDerivTrajectory lam n).1| +
      4 * (
        |schurDerivativeOffDiagonal lam n| ^ 2 +
        |(schurBoundaryTrajectory lam (2 - lam, 1) n).2| *
          |(schurSecondDerivTrajectory lam n).2|) +
      12 *
        |(schurBoundaryTrajectory lam (2 - lam, 1) n).2| *
        |schurDerivativeOffDiagonal lam n| *
        (|schurDerivativeOffDiagonal lam n| +
          |2 * schurDerivativeDiagonal lam n + 1 -
            schurDerivativeOffDiagonal lam n|) +
      100 *
        |(schurBoundaryTrajectory lam (2 - lam, 1) n).2| ^ 2 *
        (|schurDerivativeOffDiagonal lam n| ^ 2 +
          2 * |schurDerivativeOffDiagonal lam n| *
            |2 * schurDerivativeDiagonal lam n + 1 -
              schurDerivativeOffDiagonal lam n| +
          |2 * schurDerivativeDiagonal lam n + 1 -
            schurDerivativeOffDiagonal lam n| ^ 2 +
          |(schurSecondDerivTrajectory lam n).2| +
          |2 * (schurSecondDerivTrajectory lam n).1 -
            (schurSecondDerivTrajectory lam n).2|) ∧
    |(schurSecondDerivTrajectory lam (n + 1)).2| ≤
      2 * (
        |schurDerivativeOffDiagonal lam n| ^ 2 +
        |(schurBoundaryTrajectory lam (2 - lam, 1) n).2| *
          |(schurSecondDerivTrajectory lam n).2|) +
      12 *
        |(schurBoundaryTrajectory lam (2 - lam, 1) n).2| *
        |schurDerivativeOffDiagonal lam n| *
        (|schurDerivativeOffDiagonal lam n| +
          |2 * schurDerivativeDiagonal lam n + 1 -
            schurDerivativeOffDiagonal lam n|) +
      100 *
        |(schurBoundaryTrajectory lam (2 - lam, 1) n).2| ^ 2 *
        (|schurDerivativeOffDiagonal lam n| ^ 2 +
          2 * |schurDerivativeOffDiagonal lam n| *
            |2 * schurDerivativeDiagonal lam n + 1 -
              schurDerivativeOffDiagonal lam n| +
          |2 * schurDerivativeDiagonal lam n + 1 -
            schurDerivativeOffDiagonal lam n| ^ 2 +
          |(schurSecondDerivTrajectory lam n).2| +
          |2 * (schurSecondDerivTrajectory lam n).1 -
            (schurSecondDerivTrajectory lam n).2|) := by
  let state := schurBoundaryTrajectory lam (2 - lam, 1) n
  let b : ℝ := state.2
  let c : ℝ := schurMidpointPivot state.1 state.2 lam
  let A : ℝ := schurDerivativeDiagonal lam n
  let B : ℝ := schurDerivativeOffDiagonal lam n
  let C : ℝ := (schurSecondDerivTrajectory lam n).1
  let D : ℝ := (schurSecondDerivTrajectory lam n).2
  let c1 : ℝ := 2 * A + 1 - B
  let c2 : ℝ := 2 * C - D

  have hF :
      |schurDerivativeP b c| ≤ 2 ∧
      |schurDerivativeQ b c| ≤ 1 ∧
      |schurDerivativeP_b b c| ≤ 3 ∧
      |schurDerivativeP_c b c| ≤ 3 ∧
      |schurDerivativeQ_b b c| ≤ 3 ∧
      |schurDerivativeQ_c b c| ≤ 3 := by
    simpa [schurDerivativeFactorsAt, state, b, c] using hFirst

  have hS :
      |schurDerivativeP_bb b c| ≤ 100 ∧
      |schurDerivativeP_bc b c| ≤ 100 ∧
      |schurDerivativeP_cc b c| ≤ 100 ∧
      |schurDerivativeQ_bb b c| ≤ 100 ∧
      |schurDerivativeQ_bc b c| ≤ 100 ∧
      |schurDerivativeQ_cc b c| ≤ 100 := by
    simpa [schurSecondDerivativeFactorsAt, state, b, c] using hSecond

  rcases hF with ⟨hP, hQ, hPb, hPc, hQb, hQc⟩
  rcases hS with ⟨hPbb, hPbc, hPcc, hQbb, hQbc, hQcc⟩

  have hupdate :=
    schurSecondDerivativeUpdates_abs_bounds
      b c B C D c1 c2
      hP hQ hPb hPc hQb hQc
      hPbb hPbc hPcc hQbb hQbc hQcc

  constructor
  · simpa [schurSecondDerivTrajectory, schurSecondDiagonalUpdate,
      schurDerivativeDiagonal, schurDerivativeOffDiagonal,
      state, b, c, A, B, C, D, c1, c2] using hupdate.1
  · simpa [schurSecondDerivTrajectory, schurSecondOffDiagonalUpdate,
      schurDerivativeDiagonal, schurDerivativeOffDiagonal,
      state, b, c, A, B, C, D, c1, c2] using hupdate.2.1


private theorem schurSecondDerivTrajectory_step_increment_abs_bound
    (lam : ℝ) (n : ℕ)
    (hFirst : schurDerivativeFactorsAt lam n)
    (hSecond : schurSecondDerivativeFactorsAt lam n) :
    |(schurSecondDerivTrajectory lam (n + 1)).1 -
      (schurSecondDerivTrajectory lam n).1| ≤
      4 * (
        |schurDerivativeOffDiagonal lam n| ^ 2 +
        |(schurBoundaryTrajectory lam (2 - lam, 1) n).2| *
          |(schurSecondDerivTrajectory lam n).2|) +
      12 *
        |(schurBoundaryTrajectory lam (2 - lam, 1) n).2| *
        |schurDerivativeOffDiagonal lam n| *
        (|schurDerivativeOffDiagonal lam n| +
          |2 * schurDerivativeDiagonal lam n + 1 -
            schurDerivativeOffDiagonal lam n|) +
      100 *
        |(schurBoundaryTrajectory lam (2 - lam, 1) n).2| ^ 2 *
        (|schurDerivativeOffDiagonal lam n| ^ 2 +
          2 * |schurDerivativeOffDiagonal lam n| *
            |2 * schurDerivativeDiagonal lam n + 1 -
              schurDerivativeOffDiagonal lam n| +
          |2 * schurDerivativeDiagonal lam n + 1 -
            schurDerivativeOffDiagonal lam n| ^ 2 +
          |(schurSecondDerivTrajectory lam n).2| +
          |2 * (schurSecondDerivTrajectory lam n).1 -
            (schurSecondDerivTrajectory lam n).2|) := by
  let state := schurBoundaryTrajectory lam (2 - lam, 1) n
  let b : ℝ := state.2
  let c : ℝ := schurMidpointPivot state.1 state.2 lam
  let A : ℝ := schurDerivativeDiagonal lam n
  let B : ℝ := schurDerivativeOffDiagonal lam n
  let C : ℝ := (schurSecondDerivTrajectory lam n).1
  let D : ℝ := (schurSecondDerivTrajectory lam n).2
  let c1 : ℝ := 2 * A + 1 - B
  let c2 : ℝ := 2 * C - D

  have hF :
      |schurDerivativeP b c| ≤ 2 ∧
      |schurDerivativeQ b c| ≤ 1 ∧
      |schurDerivativeP_b b c| ≤ 3 ∧
      |schurDerivativeP_c b c| ≤ 3 ∧
      |schurDerivativeQ_b b c| ≤ 3 ∧
      |schurDerivativeQ_c b c| ≤ 3 := by
    simpa [schurDerivativeFactorsAt, state, b, c] using hFirst

  have hS :
      |schurDerivativeP_bb b c| ≤ 100 ∧
      |schurDerivativeP_bc b c| ≤ 100 ∧
      |schurDerivativeP_cc b c| ≤ 100 ∧
      |schurDerivativeQ_bb b c| ≤ 100 ∧
      |schurDerivativeQ_bc b c| ≤ 100 ∧
      |schurDerivativeQ_cc b c| ≤ 100 := by
    simpa [schurSecondDerivativeFactorsAt, state, b, c] using hSecond

  rcases hF with ⟨hP, hQ, hPb, hPc, hQb, hQc⟩
  rcases hS with ⟨hPbb, hPbc, hPcc, hQbb, hQbc, hQcc⟩

  have hupdate :=
    schurSecondDerivativeUpdates_abs_bounds
      b c B C D c1 c2
      hP hQ hPb hPc hQb hQc
      hPbb hPbc hPcc hQbb hQbc hQcc

  simpa [schurSecondDerivTrajectory, schurSecondDiagonalUpdate,
    schurDerivativeDiagonal, schurDerivativeOffDiagonal,
    state, b, c, A, B, C, D, c1, c2] using hupdate.2.2


private theorem schurSecondDerivTrajectory_prefix_levelTwo
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    |(schurSecondDerivTrajectory lam 1).1| ≤ 1 ∧
    |(schurSecondDerivTrajectory lam 1).2| ≤ 1 ∧
    |(schurSecondDerivTrajectory lam 2).1| ≤ 20 ∧
    |(schurSecondDerivTrajectory lam 2).2| ≤ 20 := by
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlamUpper : lam ≤ (131 / 100 : ℝ) :=
    le_trans hlam.2 hwindow.2.2.2

  have hcLower : (169 / 100 : ℝ) ≤ 3 - lam := by
    linarith
  have hcUpper : 3 - lam ≤ (17 / 10 : ℝ) := by
    linarith

  have hzeroCC :=
    schurSecondDerivative_levelZero_cc_bounds
      (3 - lam) hcLower hcUpper

  have hCeq :
      (schurSecondDerivTrajectory lam 1).1 =
        -schurDerivativeP_cc 1 (3 - lam) := by
    simp [schurSecondDerivTrajectory, schurSecondDiagonalUpdate,
      schurMidpointPivot, schurBoundaryTrajectory, schurDerivTrajectory]
    rw [show 2 * (2 - lam) + lam - 1 = 3 - lam by ring]
    norm_num

  have hDeq :
      (schurSecondDerivTrajectory lam 1).2 =
        -schurDerivativeQ_cc 1 (3 - lam) := by
    simp [schurSecondDerivTrajectory, schurSecondOffDiagonalUpdate,
      schurMidpointPivot, schurBoundaryTrajectory, schurDerivTrajectory]
    rw [show 2 * (2 - lam) + lam - 1 = 3 - lam by ring]
    norm_num

  have hC1 : |(schurSecondDerivTrajectory lam 1).1| ≤ 1 := by
    rw [hCeq]
    simpa using hzeroCC.1
  have hD1 : |(schurSecondDerivTrajectory lam 1).2| ≤ 1 := by
    rw [hDeq]
    simpa using hzeroCC.2

  have hfirstPrefix := schurDerivTrajectory_prefix_bounds lam hlam
  have hA1 : |schurDerivativeDiagonal lam 1| ≤ (4 / 3 : ℝ) :=
    hfirstPrefix.1
  have hB1 : |schurDerivativeOffDiagonal lam 1| ≤ (1 / 10 : ℝ) :=
    hfirstPrefix.2.1
  have hA2 : |schurDerivativeDiagonal lam 2| ≤ (187 / 100 : ℝ) :=
    hfirstPrefix.2.2.1
  have hB2 : |schurDerivativeOffDiagonal lam 2| ≤ 1 :=
    hfirstPrefix.2.2.2.1
  have hA3 : |schurDerivativeDiagonal lam 3| ≤ (19 / 10 : ℝ) :=
    hfirstPrefix.2.2.2.2.1
  have hB3 : |schurDerivativeOffDiagonal lam 3| ≤ 1 :=
    hfirstPrefix.2.2.2.2.2

  let A1 := schurDerivativeDiagonal lam 1
  let B1 := schurDerivativeOffDiagonal lam 1
  let C1 := (schurSecondDerivTrajectory lam 1).1
  let D1 := (schurSecondDerivTrajectory lam 1).2
  let b1 := (schurBoundaryTrajectory lam (2 - lam, 1) 1).2
  let c1 := 2 * A1 + 1 - B1
  let c2 := 2 * C1 - D1

  have hA1' : |A1| ≤ (4 / 3 : ℝ) := by simpa [A1] using hA1
  have hB1' : |B1| ≤ (1 / 10 : ℝ) := by simpa [B1] using hB1
  have hC1' : |C1| ≤ 1 := by simpa [C1] using hC1
  have hD1' : |D1| ≤ 1 := by simpa [D1] using hD1

  have hstate1 := schurBootstrap_levelOne_state_box lam hlam
  have hb1Lower : -(9 / 100 : ℝ) ≤ b1 := by
    calc
      -(9 / 100 : ℝ) ≤
          -(8710298126456400450881962728061450813934618792872 /
            10 ^ 50 : ℝ) := by norm_num
      _ ≤ b1 := by simpa [b1] using hstate1.2.1
  have hb1Upper : b1 ≤ (9 / 100 : ℝ) := by
    have h := hstate1.2.2
    exact le_trans (by simpa [b1] using h) (by norm_num)
  have hb1 : |b1| ≤ (9 / 100 : ℝ) :=
    abs_le.mpr ⟨hb1Lower, hb1Upper⟩

  have hc1 : |c1| ≤ 4 := by
    have hA := abs_le.mp hA1'
    have hB := abs_le.mp hB1'
    rw [abs_le]
    constructor <;> dsimp [c1] <;> linarith

  have hc2 : |c2| ≤ 3 := by
    have hC := abs_le.mp hC1'
    have hD := abs_le.mp hD1'
    rw [abs_le]
    constructor <;> dsimp [c2] <;> linarith

  have hB1sq : |B1| ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
    calc
      |B1| ^ 2 = |B1| * |B1| := by ring
      _ ≤ (1 / 10 : ℝ) * |B1| :=
        mul_le_mul_of_nonneg_right hB1' (abs_nonneg B1)
      _ ≤ (1 / 10 : ℝ) * (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left hB1' (by norm_num)
      _ = (1 / 10 : ℝ) ^ 2 := by ring
  have hb1D1 :
      |b1| * |D1| ≤ (9 / 100 : ℝ) := by
    calc
      |b1| * |D1| ≤ |b1| * 1 :=
        mul_le_mul_of_nonneg_left hD1' (abs_nonneg b1)
      _ ≤ (9 / 100 : ℝ) :=
        le_trans (by simpa using hb1) (by norm_num)
  have hu1 :
      |B1| ^ 2 + |b1| * |D1| ≤ (1 / 10 : ℝ) := by
    nlinarith [hB1sq, hb1D1]

  have hv1 : |B1| + |c1| ≤ (41 / 10 : ℝ) := by
    linarith [hB1', hc1]

  have hprod1 : |b1| * |B1| ≤
      (9 / 100 : ℝ) * (1 / 10 : ℝ) := by
    calc
      |b1| * |B1| ≤ (9 / 100 : ℝ) * |B1| :=
        mul_le_mul_of_nonneg_right hb1 (abs_nonneg B1)
      _ ≤ (9 / 100 : ℝ) * (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left hB1' (by norm_num)

  have hprodV1 :
      |b1| * |B1| * (|B1| + |c1|) ≤
        (9 / 100 : ℝ) * (1 / 10 : ℝ) * (41 / 10 : ℝ) := by
    calc
      |b1| * |B1| * (|B1| + |c1|) ≤
          ((9 / 100 : ℝ) * (1 / 10 : ℝ)) *
            (|B1| + |c1|) :=
        mul_le_mul_of_nonneg_right hprod1 (by positivity)
      _ ≤ (9 / 100 : ℝ) * (1 / 10 : ℝ) * (41 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left hv1 (by positivity)

  have hcross1 :
      12 * |b1| * |B1| * (|B1| + |c1|) ≤ (1 / 2 : ℝ) := by
    calc
      12 * |b1| * |B1| * (|B1| + |c1|) =
          12 * (|b1| * |B1| * (|B1| + |c1|)) := by ring
      _ ≤ 12 * ((9 / 100 : ℝ) * (1 / 10 : ℝ) * (41 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hprodV1 (by norm_num)
      _ ≤ (1 / 2 : ℝ) := by norm_num

  have hBC1 : |B1| * |c1| ≤ (2 / 5 : ℝ) := by
    calc
      |B1| * |c1| ≤ (1 / 10 : ℝ) * |c1| :=
        mul_le_mul_of_nonneg_right hB1' (abs_nonneg c1)
      _ ≤ (1 / 10 : ℝ) * 4 :=
        mul_le_mul_of_nonneg_left hc1 (by norm_num)
      _ ≤ (2 / 5 : ℝ) := by norm_num

  have hc1sq : |c1| ^ 2 ≤ 16 := by
    calc
      |c1| ^ 2 = |c1| * |c1| := by ring
      _ ≤ 4 * |c1| :=
        mul_le_mul_of_nonneg_right hc1 (abs_nonneg c1)
      _ ≤ 4 * 4 :=
        mul_le_mul_of_nonneg_left hc1 (by norm_num)
      _ = 16 := by norm_num

  have hcrossTerm :
      2 * |B1| * |c1| ≤ (4 / 5 : ℝ) := by
    calc
      2 * |B1| * |c1| = 2 * (|B1| * |c1|) := by ring
      _ ≤ 2 * (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hBC1 (by norm_num)
      _ = (4 / 5 : ℝ) := by norm_num

  have hw1 :
      |B1| ^ 2 + 2 * |B1| * |c1| + |c1| ^ 2 +
        |D1| + |c2| ≤ 21 := by
    calc
      _ ≤ (1 / 10 : ℝ) ^ 2 + (4 / 5 : ℝ) +
          16 + 1 + 3 := by
        exact add_le_add
          (add_le_add
            (add_le_add
              (add_le_add hB1sq hcrossTerm)
              hc1sq)
            hD1')
          hc2
      _ ≤ 21 := by norm_num

  have hb1sq : |b1| ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by
    calc
      |b1| ^ 2 = |b1| * |b1| := by ring
      _ ≤ (9 / 100 : ℝ) * |b1| :=
        mul_le_mul_of_nonneg_right hb1 (abs_nonneg b1)
      _ ≤ (9 / 100 : ℝ) * (9 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left hb1 (by norm_num)
      _ = (9 / 100 : ℝ) ^ 2 := by ring
  have hcurvProd1 :
      |b1| ^ 2 *
        (|B1| ^ 2 + 2 * |B1| * |c1| + |c1| ^ 2 +
          |D1| + |c2|) ≤
        (9 / 100 : ℝ) ^ 2 * 21 := by
    calc
      |b1| ^ 2 *
          (|B1| ^ 2 + 2 * |B1| * |c1| + |c1| ^ 2 +
            |D1| + |c2|) ≤
          (9 / 100 : ℝ) ^ 2 *
            (|B1| ^ 2 + 2 * |B1| * |c1| + |c1| ^ 2 +
              |D1| + |c2|) :=
        mul_le_mul_of_nonneg_right hb1sq (by positivity)
      _ ≤ (9 / 100 : ℝ) ^ 2 * 21 :=
        mul_le_mul_of_nonneg_left hw1 (by positivity)

  have hcurv1 :
      100 * |b1| ^ 2 *
        (|B1| ^ 2 + 2 * |B1| * |c1| + |c1| ^ 2 +
          |D1| + |c2|) ≤ 18 := by
    nlinarith [hcurvProd1]

  have hFirst1 : schurDerivativeFactorsAt lam 1 := by
    simpa [schurDerivativeFactorsAt] using
      schurDerivativeFactors_levelOne lam hlam
  have hSecond1 :=
    schurSecondDerivativeFactors_bootstrap lam hlam 1
  have hstep1 :=
    schurSecondDerivTrajectory_step_abs_bounds
      lam 1 hFirst1 hSecond1

  have hstep1A :
      |(schurSecondDerivTrajectory lam 2).1| ≤
        |C1| + 4 * (|B1| ^ 2 + |b1| * |D1|) +
          12 * |b1| * |B1| * (|B1| + |c1|) +
          100 * |b1| ^ 2 *
            (|B1| ^ 2 + 2 * |B1| * |c1| +
              |c1| ^ 2 + |D1| + |c2|) := by
    simpa [A1, B1, C1, D1, b1, c1, c2,
      schurDerivativeDiagonal, schurDerivativeOffDiagonal] using hstep1.1

  have hC2 : |(schurSecondDerivTrajectory lam 2).1| ≤ 20 := by
    calc
      |(schurSecondDerivTrajectory lam 2).1| ≤
          |C1| + 4 * (|B1| ^ 2 + |b1| * |D1|) +
            12 * |b1| * |B1| * (|B1| + |c1|) +
            100 * |b1| ^ 2 *
              (|B1| ^ 2 + 2 * |B1| * |c1| +
                |c1| ^ 2 + |D1| + |c2|) := hstep1A
      _ ≤ 1 + 4 * (1 / 10 : ℝ) + 1 / 2 + 18 := by
        linarith [hC1', hu1, hcross1, hcurv1]
      _ ≤ 20 := by norm_num

  have hstep1B :
      |(schurSecondDerivTrajectory lam 2).2| ≤
        2 * (|B1| ^ 2 + |b1| * |D1|) +
          12 * |b1| * |B1| * (|B1| + |c1|) +
          100 * |b1| ^ 2 *
            (|B1| ^ 2 + 2 * |B1| * |c1| +
              |c1| ^ 2 + |D1| + |c2|) := by
    simpa [A1, B1, C1, D1, b1, c1, c2,
      schurDerivativeDiagonal, schurDerivativeOffDiagonal] using hstep1.2

  have hD2 : |(schurSecondDerivTrajectory lam 2).2| ≤ 20 := by
    calc
      |(schurSecondDerivTrajectory lam 2).2| ≤
          2 * (|B1| ^ 2 + |b1| * |D1|) +
            12 * |b1| * |B1| * (|B1| + |c1|) +
            100 * |b1| ^ 2 *
              (|B1| ^ 2 + 2 * |B1| * |c1| +
                |c1| ^ 2 + |D1| + |c2|) := hstep1B
      _ ≤ 2 * (1 / 10 : ℝ) + 1 / 2 + 18 := by
        linarith [hu1, hcross1, hcurv1]
      _ ≤ 20 := by norm_num
  exact ⟨hC1, hD1, hC2, hD2⟩

private theorem schurSecondDerivTrajectory_prefix_levelThree
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (hC2 : |(schurSecondDerivTrajectory lam 2).1| ≤ 20)
    (hD2 : |(schurSecondDerivTrajectory lam 2).2| ≤ 20) :
    |(schurSecondDerivTrajectory lam 3).1| ≤ 26 ∧
    |(schurSecondDerivTrajectory lam 3).2| ≤ 4 := by
  have hfirstPrefix := schurDerivTrajectory_prefix_bounds lam hlam
  have hA2 : |schurDerivativeDiagonal lam 2| ≤ (187 / 100 : ℝ) :=
    hfirstPrefix.2.2.1
  have hB2 : |schurDerivativeOffDiagonal lam 2| ≤ 1 :=
    hfirstPrefix.2.2.2.1
  have hA3 : |schurDerivativeDiagonal lam 3| ≤ (19 / 10 : ℝ) :=
    hfirstPrefix.2.2.2.2.1
  have hB3 : |schurDerivativeOffDiagonal lam 3| ≤ 1 :=
    hfirstPrefix.2.2.2.2.2
  let A2 := schurDerivativeDiagonal lam 2
  let B2 := schurDerivativeOffDiagonal lam 2
  let C2 := (schurSecondDerivTrajectory lam 2).1
  let D2 := (schurSecondDerivTrajectory lam 2).2
  let b2 := (schurBoundaryTrajectory lam (2 - lam, 1) 2).2
  let c12 := 2 * A2 + 1 - B2
  let c22 := 2 * C2 - D2

  have hA2' : |A2| ≤ (187 / 100 : ℝ) := by simpa [A2] using hA2
  have hB2' : |B2| ≤ 1 := by simpa [B2] using hB2
  have hC2' : |C2| ≤ 20 := by simpa [C2] using hC2
  have hD2' : |D2| ≤ 20 := by simpa [D2] using hD2

  have hstate2 := schurBootstrap_levelTwo_state_box lam hlam
  have hb2Lower : -(7 / 1000 : ℝ) ≤ b2 := by
    simpa [b2] using hstate2.2.1
  have hb2Upper : b2 ≤ 0 := by
    simpa [b2] using hstate2.2.2
  have hb2 : |b2| ≤ (7 / 1000 : ℝ) :=
    abs_le.mpr ⟨hb2Lower, le_trans hb2Upper (by norm_num)⟩

  have hc12 : |c12| ≤ 6 := by
    rcases abs_le.mp hA2' with ⟨hA2lo, hA2hi⟩
    rcases abs_le.mp hB2' with ⟨hB2lo, hB2hi⟩
    change |2 * A2 + 1 - B2| ≤ 6
    rw [abs_le]
    constructor
    · linarith only [hA2lo, hB2hi]
    · linarith only [hA2hi, hB2lo]

  have hc22 : |c22| ≤ 60 := by
    rcases abs_le.mp hC2' with ⟨hC2lo, hC2hi⟩
    rcases abs_le.mp hD2' with ⟨hD2lo, hD2hi⟩
    change |2 * C2 - D2| ≤ 60
    rw [abs_le]
    constructor
    · linarith only [hC2lo, hD2hi]
    · linarith only [hC2hi, hD2lo]

  have hB2sq : |B2| ^ 2 ≤ 1 := by
    calc
      |B2| ^ 2 = |B2| * |B2| := by rw [pow_two]
      _ ≤ 1 * 1 :=
        mul_le_mul hB2' hB2' (abs_nonneg B2) (by norm_num)
      _ = 1 := by norm_num
  have hb2D2 : |b2| * |D2| ≤ (7 / 50 : ℝ) := by
    calc
      |b2| * |D2| ≤ |b2| * 20 :=
        mul_le_mul_of_nonneg_left hD2' (abs_nonneg b2)
      _ ≤ (7 / 1000 : ℝ) * 20 :=
        mul_le_mul_of_nonneg_right hb2 (by norm_num)
      _ = (7 / 50 : ℝ) := by norm_num
  have hu2 :
      |B2| ^ 2 + |b2| * |D2| ≤ (23 / 20 : ℝ) := by
    calc
      |B2| ^ 2 + |b2| * |D2| ≤ 1 + 7 / 50 :=
        add_le_add hB2sq hb2D2
      _ ≤ (23 / 20 : ℝ) := by norm_num

  have hv2 : |B2| + |c12| ≤ 7 := by
    calc
      |B2| + |c12| ≤ 1 + 6 :=
        add_le_add hB2' hc12
      _ ≤ 7 := by norm_num

  have hprod2 : |b2| * |B2| ≤ (7 / 1000 : ℝ) := by
    calc
      |b2| * |B2| ≤ |b2| * 1 :=
        mul_le_mul_of_nonneg_left hB2' (abs_nonneg b2)
      _ ≤ (7 / 1000 : ℝ) :=
        le_trans (by simpa using hb2) (by norm_num)

  have hprodV2 :
      |b2| * |B2| * (|B2| + |c12|) ≤
        (7 / 1000 : ℝ) * 7 := by
    calc
      |b2| * |B2| * (|B2| + |c12|) ≤
          (7 / 1000 : ℝ) * (|B2| + |c12|) :=
        mul_le_mul_of_nonneg_right hprod2 (by positivity)
      _ ≤ (7 / 1000 : ℝ) * 7 :=
        mul_le_mul_of_nonneg_left hv2 (by norm_num)

  have hcross2 :
      12 * |b2| * |B2| * (|B2| + |c12|) ≤ (3 / 5 : ℝ) := by
    calc
      12 * |b2| * |B2| * (|B2| + |c12|) =
          12 * (|b2| * |B2| * (|B2| + |c12|)) := by ring
      _ ≤ 12 * ((7 / 1000 : ℝ) * 7) :=
        mul_le_mul_of_nonneg_left hprodV2 (by norm_num)
      _ ≤ (3 / 5 : ℝ) := by norm_num

  have hBC2 : |B2| * |c12| ≤ 6 := by
    calc
      |B2| * |c12| ≤ 1 * |c12| :=
        mul_le_mul_of_nonneg_right hB2' (abs_nonneg c12)
      _ ≤ 1 * 6 :=
        mul_le_mul_of_nonneg_left hc12 (by norm_num)
      _ = 6 := by norm_num
  have hcrossTerm2 : 2 * |B2| * |c12| ≤ 12 := by
    calc
      2 * |B2| * |c12| =
          2 * (|B2| * |c12|) := by ring
      _ ≤ 2 * 6 :=
        mul_le_mul_of_nonneg_left hBC2 (by norm_num)
      _ = 12 := by norm_num

  have hc12sq : |c12| ^ 2 ≤ 36 := by
    calc
      |c12| ^ 2 = |c12| * |c12| := by rw [pow_two]
      _ ≤ 6 * 6 :=
        mul_le_mul hc12 hc12 (abs_nonneg c12) (by norm_num)
      _ = 36 := by norm_num
  have hw2 :
      |B2| ^ 2 + 2 * |B2| * |c12| + |c12| ^ 2 +
        |D2| + |c22| ≤ 130 := by
    calc
      |B2| ^ 2 + 2 * |B2| * |c12| + |c12| ^ 2 +
          |D2| + |c22| ≤ 1 + 12 + 36 + 20 + 60 := by
        exact add_le_add
          (add_le_add
            (add_le_add
              (add_le_add hB2sq hcrossTerm2)
              hc12sq)
            hD2')
          hc22
      _ ≤ 130 := by norm_num

  have hb2sq : |b2| ^ 2 ≤ (7 / 1000 : ℝ) ^ 2 := by
    calc
      |b2| ^ 2 = |b2| * |b2| := by rw [pow_two]
      _ ≤ (7 / 1000 : ℝ) * (7 / 1000 : ℝ) :=
        mul_le_mul hb2 hb2 (abs_nonneg b2) (by norm_num)
      _ = (7 / 1000 : ℝ) ^ 2 := by ring
  have hcurvBase2Nonneg :
      0 ≤ |B2| ^ 2 + 2 * |B2| * |c12| + |c12| ^ 2 +
        |D2| + |c22| := by
    exact add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg
            (sq_nonneg (|B2|))
            (mul_nonneg
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                (abs_nonneg B2))
              (abs_nonneg c12)))
          (sq_nonneg (|c12|)))
        (abs_nonneg D2))
      (abs_nonneg c22)

  have hcurvProd2 :
      |b2| ^ 2 *
        (|B2| ^ 2 + 2 * |B2| * |c12| + |c12| ^ 2 +
          |D2| + |c22|) ≤
        (7 / 1000 : ℝ) ^ 2 * 130 := by
    calc
      |b2| ^ 2 *
          (|B2| ^ 2 + 2 * |B2| * |c12| + |c12| ^ 2 +
            |D2| + |c22|) ≤
          (7 / 1000 : ℝ) ^ 2 *
            (|B2| ^ 2 + 2 * |B2| * |c12| + |c12| ^ 2 +
              |D2| + |c22|) :=
        mul_le_mul_of_nonneg_right hb2sq hcurvBase2Nonneg
      _ ≤ (7 / 1000 : ℝ) ^ 2 * 130 :=
        mul_le_mul_of_nonneg_left hw2
          (by norm_num : (0 : ℝ) ≤ (7 / 1000 : ℝ) ^ 2)

  have hcurv2 :
      100 * |b2| ^ 2 *
        (|B2| ^ 2 + 2 * |B2| * |c12| + |c12| ^ 2 +
          |D2| + |c22|) ≤ (7 / 10 : ℝ) := by
    calc
      100 * |b2| ^ 2 *
          (|B2| ^ 2 + 2 * |B2| * |c12| + |c12| ^ 2 +
            |D2| + |c22|) =
          100 * (|b2| ^ 2 *
            (|B2| ^ 2 + 2 * |B2| * |c12| + |c12| ^ 2 +
              |D2| + |c22|)) := by ring
      _ ≤ 100 * ((7 / 1000 : ℝ) ^ 2 * 130) :=
        mul_le_mul_of_nonneg_left hcurvProd2 (by norm_num)
      _ ≤ (7 / 10 : ℝ) := by norm_num

  have hFirst2 : schurDerivativeFactorsAt lam 2 := by
    simpa [schurDerivativeFactorsAt] using
      schurDerivativeFactors_levelTwo lam hlam
  have hSecond2 :=
    schurSecondDerivativeFactors_bootstrap lam hlam 2
  have hstep2 :=
    schurSecondDerivTrajectory_step_abs_bounds
      lam 2 hFirst2 hSecond2

  have hstep2A :
      |(schurSecondDerivTrajectory lam 3).1| ≤
        |C2| + 4 * (|B2| ^ 2 + |b2| * |D2|) +
          12 * |b2| * |B2| * (|B2| + |c12|) +
          100 * |b2| ^ 2 *
            (|B2| ^ 2 + 2 * |B2| * |c12| +
              |c12| ^ 2 + |D2| + |c22|) := by
    simpa [A2, B2, C2, D2, b2, c12, c22,
      schurDerivativeDiagonal, schurDerivativeOffDiagonal] using hstep2.1

  have hC3 : |(schurSecondDerivTrajectory lam 3).1| ≤ 26 := by
    calc
      |(schurSecondDerivTrajectory lam 3).1| ≤
          |C2| + 4 * (|B2| ^ 2 + |b2| * |D2|) +
            12 * |b2| * |B2| * (|B2| + |c12|) +
            100 * |b2| ^ 2 *
              (|B2| ^ 2 + 2 * |B2| * |c12| +
                |c12| ^ 2 + |D2| + |c22|) := hstep2A
      _ ≤ 20 + 4 * (23 / 20 : ℝ) + 3 / 5 + 7 / 10 := by
        have h4u2 :
            4 * (|B2| ^ 2 + |b2| * |D2|) ≤
              4 * (23 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hu2 (by norm_num)
        exact add_le_add
          (add_le_add (add_le_add hC2' h4u2) hcross2)
          hcurv2
      _ ≤ 26 := by norm_num

  have hstep2B :
      |(schurSecondDerivTrajectory lam 3).2| ≤
        2 * (|B2| ^ 2 + |b2| * |D2|) +
          12 * |b2| * |B2| * (|B2| + |c12|) +
          100 * |b2| ^ 2 *
            (|B2| ^ 2 + 2 * |B2| * |c12| +
              |c12| ^ 2 + |D2| + |c22|) := by
    simpa [A2, B2, C2, D2, b2, c12, c22,
      schurDerivativeDiagonal, schurDerivativeOffDiagonal] using hstep2.2

  have hD3 : |(schurSecondDerivTrajectory lam 3).2| ≤ 4 := by
    calc
      |(schurSecondDerivTrajectory lam 3).2| ≤
          2 * (|B2| ^ 2 + |b2| * |D2|) +
            12 * |b2| * |B2| * (|B2| + |c12|) +
            100 * |b2| ^ 2 *
              (|B2| ^ 2 + 2 * |B2| * |c12| +
                |c12| ^ 2 + |D2| + |c22|) := hstep2B
      _ ≤ 2 * (23 / 20 : ℝ) + 3 / 5 + 7 / 10 := by
        have h2u2 :
            2 * (|B2| ^ 2 + |b2| * |D2|) ≤
              2 * (23 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hu2 (by norm_num)
        exact add_le_add (add_le_add h2u2 hcross2) hcurv2
      _ ≤ 4 := by norm_num
  exact ⟨hC3, hD3⟩

private theorem schurSecondDerivTrajectory_prefix_levelFour
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (hC3 : |(schurSecondDerivTrajectory lam 3).1| ≤ 26)
    (hD3 : |(schurSecondDerivTrajectory lam 3).2| ≤ 4) :
    |(schurSecondDerivTrajectory lam 4).1| ≤ 32 ∧
    |(schurSecondDerivTrajectory lam 4).2| ≤ 3 := by
  have hfirstPrefix := schurDerivTrajectory_prefix_bounds lam hlam
  have hA3 : |schurDerivativeDiagonal lam 3| ≤ (19 / 10 : ℝ) :=
    hfirstPrefix.2.2.2.2.1
  have hB3 : |schurDerivativeOffDiagonal lam 3| ≤ 1 :=
    hfirstPrefix.2.2.2.2.2
  let A3 := schurDerivativeDiagonal lam 3
  let B3 := schurDerivativeOffDiagonal lam 3
  let C3 := (schurSecondDerivTrajectory lam 3).1
  let D3 := (schurSecondDerivTrajectory lam 3).2
  let b3 := (schurBoundaryTrajectory lam (2 - lam, 1) 3).2
  let c13 := 2 * A3 + 1 - B3
  let c23 := 2 * C3 - D3

  have hA3' : |A3| ≤ (19 / 10 : ℝ) := by simpa [A3] using hA3
  have hB3' : |B3| ≤ 1 := by simpa [B3] using hB3
  have hC3' : |C3| ≤ 26 := by simpa [C3] using hC3
  have hD3' : |D3| ≤ 4 := by simpa [D3] using hD3

  have hstate3 := schurBootstrap_levelThree_state_box lam hlam
  have hb3Lower : -(1 / 20000 : ℝ) ≤ b3 := by
    simpa [b3] using hstate3.2.1
  have hb3Upper : b3 ≤ 0 := by
    simpa [b3] using hstate3.2.2
  have hb3 : |b3| ≤ (1 / 20000 : ℝ) :=
    abs_le.mpr ⟨hb3Lower, le_trans hb3Upper (by norm_num)⟩

  have hc13 : |c13| ≤ 6 := by
    rcases abs_le.mp hA3' with ⟨hA3lo, hA3hi⟩
    rcases abs_le.mp hB3' with ⟨hB3lo, hB3hi⟩
    change |2 * A3 + 1 - B3| ≤ 6
    rw [abs_le]
    constructor
    · linarith only [hA3lo, hB3hi]
    · linarith only [hA3hi, hB3lo]

  have hc23 : |c23| ≤ 56 := by
    rcases abs_le.mp hC3' with ⟨hC3lo, hC3hi⟩
    rcases abs_le.mp hD3' with ⟨hD3lo, hD3hi⟩
    change |2 * C3 - D3| ≤ 56
    rw [abs_le]
    constructor
    · linarith only [hC3lo, hD3hi]
    · linarith only [hC3hi, hD3lo]

  have hB3sq : |B3| ^ 2 ≤ 1 := by
    calc
      |B3| ^ 2 = |B3| * |B3| := by rw [pow_two]
      _ ≤ 1 * 1 :=
        mul_le_mul hB3' hB3' (abs_nonneg B3) (by norm_num)
      _ = 1 := by norm_num
  have hb3D3 : |b3| * |D3| ≤ (1 / 5000 : ℝ) := by
    calc
      |b3| * |D3| ≤ |b3| * 4 :=
        mul_le_mul_of_nonneg_left hD3' (abs_nonneg b3)
      _ ≤ (1 / 20000 : ℝ) * 4 :=
        mul_le_mul_of_nonneg_right hb3 (by norm_num)
      _ = (1 / 5000 : ℝ) := by norm_num
  have hu3 :
      |B3| ^ 2 + |b3| * |D3| ≤ (1001 / 1000 : ℝ) := by
    calc
      |B3| ^ 2 + |b3| * |D3| ≤ 1 + 1 / 5000 :=
        add_le_add hB3sq hb3D3
      _ ≤ (1001 / 1000 : ℝ) := by norm_num

  have hv3 : |B3| + |c13| ≤ 7 := by
    calc
      |B3| + |c13| ≤ 1 + 6 :=
        add_le_add hB3' hc13
      _ ≤ 7 := by norm_num

  have hprod3 : |b3| * |B3| ≤ (1 / 20000 : ℝ) := by
    calc
      |b3| * |B3| ≤ |b3| * 1 :=
        mul_le_mul_of_nonneg_left hB3' (abs_nonneg b3)
      _ ≤ (1 / 20000 : ℝ) :=
        le_trans (by simpa using hb3) (by norm_num)

  have hprodV3 :
      |b3| * |B3| * (|B3| + |c13|) ≤
        (1 / 20000 : ℝ) * 7 := by
    calc
      |b3| * |B3| * (|B3| + |c13|) ≤
          (1 / 20000 : ℝ) * (|B3| + |c13|) :=
        mul_le_mul_of_nonneg_right hprod3 (by positivity)
      _ ≤ (1 / 20000 : ℝ) * 7 :=
        mul_le_mul_of_nonneg_left hv3 (by norm_num)

  have hcross3 :
      12 * |b3| * |B3| * (|B3| + |c13|) ≤ (1 / 200 : ℝ) := by
    calc
      12 * |b3| * |B3| * (|B3| + |c13|) =
          12 * (|b3| * |B3| * (|B3| + |c13|)) := by ring
      _ ≤ 12 * ((1 / 20000 : ℝ) * 7) :=
        mul_le_mul_of_nonneg_left hprodV3 (by norm_num)
      _ ≤ (1 / 200 : ℝ) := by norm_num

  have hBC3 : |B3| * |c13| ≤ 6 := by
    calc
      |B3| * |c13| ≤ 1 * |c13| :=
        mul_le_mul_of_nonneg_right hB3' (abs_nonneg c13)
      _ ≤ 1 * 6 :=
        mul_le_mul_of_nonneg_left hc13 (by norm_num)
      _ = 6 := by norm_num
  have hcrossTerm3 : 2 * |B3| * |c13| ≤ 12 := by
    calc
      2 * |B3| * |c13| =
          2 * (|B3| * |c13|) := by ring
      _ ≤ 2 * 6 :=
        mul_le_mul_of_nonneg_left hBC3 (by norm_num)
      _ = 12 := by norm_num

  have hc13sq : |c13| ^ 2 ≤ 36 := by
    calc
      |c13| ^ 2 = |c13| * |c13| := by rw [pow_two]
      _ ≤ 6 * 6 :=
        mul_le_mul hc13 hc13 (abs_nonneg c13) (by norm_num)
      _ = 36 := by norm_num
  have hw3 :
      |B3| ^ 2 + 2 * |B3| * |c13| + |c13| ^ 2 +
        |D3| + |c23| ≤ 110 := by
    calc
      |B3| ^ 2 + 2 * |B3| * |c13| + |c13| ^ 2 +
          |D3| + |c23| ≤ 1 + 12 + 36 + 4 + 56 := by
        exact add_le_add
          (add_le_add
            (add_le_add
              (add_le_add hB3sq hcrossTerm3)
              hc13sq)
            hD3')
          hc23
      _ ≤ 110 := by norm_num

  have hb3sq : |b3| ^ 2 ≤ (1 / 20000 : ℝ) ^ 2 := by
    calc
      |b3| ^ 2 = |b3| * |b3| := by rw [pow_two]
      _ ≤ (1 / 20000 : ℝ) * (1 / 20000 : ℝ) :=
        mul_le_mul hb3 hb3 (abs_nonneg b3) (by norm_num)
      _ = (1 / 20000 : ℝ) ^ 2 := by ring
  have hcurvBase3Nonneg :
      0 ≤ |B3| ^ 2 + 2 * |B3| * |c13| + |c13| ^ 2 +
        |D3| + |c23| := by
    exact add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg
            (sq_nonneg (|B3|))
            (mul_nonneg
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                (abs_nonneg B3))
              (abs_nonneg c13)))
          (sq_nonneg (|c13|)))
        (abs_nonneg D3))
      (abs_nonneg c23)

  have hcurvProd3 :
      |b3| ^ 2 *
        (|B3| ^ 2 + 2 * |B3| * |c13| + |c13| ^ 2 +
          |D3| + |c23|) ≤
        (1 / 20000 : ℝ) ^ 2 * 110 := by
    calc
      |b3| ^ 2 *
          (|B3| ^ 2 + 2 * |B3| * |c13| + |c13| ^ 2 +
            |D3| + |c23|) ≤
          (1 / 20000 : ℝ) ^ 2 *
            (|B3| ^ 2 + 2 * |B3| * |c13| + |c13| ^ 2 +
              |D3| + |c23|) :=
        mul_le_mul_of_nonneg_right hb3sq hcurvBase3Nonneg
      _ ≤ (1 / 20000 : ℝ) ^ 2 * 110 :=
        mul_le_mul_of_nonneg_left hw3
          (by norm_num : (0 : ℝ) ≤ (1 / 20000 : ℝ) ^ 2)

  have hcurv3 :
      100 * |b3| ^ 2 *
        (|B3| ^ 2 + 2 * |B3| * |c13| + |c13| ^ 2 +
          |D3| + |c23|) ≤ (1 / 1000 : ℝ) := by
    calc
      100 * |b3| ^ 2 *
          (|B3| ^ 2 + 2 * |B3| * |c13| + |c13| ^ 2 +
            |D3| + |c23|) =
          100 * (|b3| ^ 2 *
            (|B3| ^ 2 + 2 * |B3| * |c13| + |c13| ^ 2 +
              |D3| + |c23|)) := by ring
      _ ≤ 100 * ((1 / 20000 : ℝ) ^ 2 * 110) :=
        mul_le_mul_of_nonneg_left hcurvProd3 (by norm_num)
      _ ≤ (1 / 1000 : ℝ) := by norm_num

  have hFirst3 : schurDerivativeFactorsAt lam 3 := by
    simpa [schurDerivativeFactorsAt] using
      schurDerivativeFactors_bootstrap_tail lam hlam 0
  have hSecond3 :=
    schurSecondDerivativeFactors_bootstrap lam hlam 3
  have hstep3 :=
    schurSecondDerivTrajectory_step_abs_bounds
      lam 3 hFirst3 hSecond3

  have hstep3A :
      |(schurSecondDerivTrajectory lam 4).1| ≤
        |C3| + 4 * (|B3| ^ 2 + |b3| * |D3|) +
          12 * |b3| * |B3| * (|B3| + |c13|) +
          100 * |b3| ^ 2 *
            (|B3| ^ 2 + 2 * |B3| * |c13| +
              |c13| ^ 2 + |D3| + |c23|) := by
    simpa [A3, B3, C3, D3, b3, c13, c23,
      schurDerivativeDiagonal, schurDerivativeOffDiagonal] using hstep3.1

  have hC4 : |(schurSecondDerivTrajectory lam 4).1| ≤ 32 := by
    calc
      |(schurSecondDerivTrajectory lam 4).1| ≤
          |C3| + 4 * (|B3| ^ 2 + |b3| * |D3|) +
            12 * |b3| * |B3| * (|B3| + |c13|) +
            100 * |b3| ^ 2 *
              (|B3| ^ 2 + 2 * |B3| * |c13| +
                |c13| ^ 2 + |D3| + |c23|) := hstep3A
      _ ≤ 26 + 4 * (1001 / 1000 : ℝ) +
          1 / 200 + 1 / 1000 := by
        have h4u3 :
            4 * (|B3| ^ 2 + |b3| * |D3|) ≤
              4 * (1001 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left hu3 (by norm_num)
        exact add_le_add
          (add_le_add (add_le_add hC3' h4u3) hcross3)
          hcurv3
      _ ≤ 32 := by norm_num

  have hstep3B :
      |(schurSecondDerivTrajectory lam 4).2| ≤
        2 * (|B3| ^ 2 + |b3| * |D3|) +
          12 * |b3| * |B3| * (|B3| + |c13|) +
          100 * |b3| ^ 2 *
            (|B3| ^ 2 + 2 * |B3| * |c13| +
              |c13| ^ 2 + |D3| + |c23|) := by
    simpa [A3, B3, C3, D3, b3, c13, c23,
      schurDerivativeDiagonal, schurDerivativeOffDiagonal] using hstep3.2

  have hD4 : |(schurSecondDerivTrajectory lam 4).2| ≤ 3 := by
    calc
      |(schurSecondDerivTrajectory lam 4).2| ≤
          2 * (|B3| ^ 2 + |b3| * |D3|) +
            12 * |b3| * |B3| * (|B3| + |c13|) +
            100 * |b3| ^ 2 *
              (|B3| ^ 2 + 2 * |B3| * |c13| +
                |c13| ^ 2 + |D3| + |c23|) := hstep3B
      _ ≤ 2 * (1001 / 1000 : ℝ) + 1 / 200 + 1 / 1000 := by
        have h2u3 :
            2 * (|B3| ^ 2 + |b3| * |D3|) ≤
              2 * (1001 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left hu3 (by norm_num)
        exact add_le_add (add_le_add h2u3 hcross3) hcurv3
      _ ≤ 3 := by norm_num
  exact ⟨hC4, hD4⟩

/-- Explicit finite-prefix bounds for the actual second derivatives
of the Schur parameter trajectory. -/
theorem schurSecondDerivTrajectory_prefix_bounds
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    |(schurSecondDerivTrajectory lam 1).1| ≤ 1 ∧
    |(schurSecondDerivTrajectory lam 1).2| ≤ 1 ∧
    |(schurSecondDerivTrajectory lam 2).1| ≤ 20 ∧
    |(schurSecondDerivTrajectory lam 2).2| ≤ 20 ∧
    |(schurSecondDerivTrajectory lam 3).1| ≤ 26 ∧
    |(schurSecondDerivTrajectory lam 3).2| ≤ 4 ∧
    |(schurSecondDerivTrajectory lam 4).1| ≤ 32 ∧
    |(schurSecondDerivTrajectory lam 4).2| ≤ 3 := by
  have h12 :=
    schurSecondDerivTrajectory_prefix_levelTwo lam hlam
  have h3 :=
    schurSecondDerivTrajectory_prefix_levelThree
      lam hlam h12.2.2.1 h12.2.2.2
  have h4 :=
    schurSecondDerivTrajectory_prefix_levelFour
      lam hlam h3.1 h3.2
  exact ⟨h12.1, h12.2.1, h12.2.2.1, h12.2.2.2,
    h3.1, h3.2, h4.1, h4.2⟩


/-- One second-derivative step in the geometric tail. The accumulated
curvature and mixed terms are bounded by a common geometric envelope. -/
private theorem schurSecondDerivTrajectory_tail_step_bounds
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (k : ℕ)
    (hC : |(schurSecondDerivTrajectory lam (4 + k)).1| ≤ 33)
    (hD : |(schurSecondDerivTrajectory lam (4 + k)).2| ≤ 4) :
    |(schurSecondDerivTrajectory lam (4 + (k + 1))).1| ≤
        |(schurSecondDerivTrajectory lam (4 + k)).1| +
          (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ k ∧
    |(schurSecondDerivTrajectory lam (4 + (k + 1))).2| ≤
          (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ k ∧
    |(schurSecondDerivTrajectory lam (4 + (k + 1))).1 -
      (schurSecondDerivTrajectory lam (4 + k)).1| ≤
          (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ k := by
  let n : ℕ := 4 + k
  let q : ℝ := (1 / 2 : ℝ) ^ k
  let beta : ℝ := 1 / 320000
  let gamma : ℝ := 1 / 8000
  let A : ℝ := schurDerivativeDiagonal lam n
  let B : ℝ := schurDerivativeOffDiagonal lam n
  let C : ℝ := (schurSecondDerivTrajectory lam n).1
  let D : ℝ := (schurSecondDerivTrajectory lam n).2
  let b : ℝ := (schurBoundaryTrajectory lam (2 - lam, 1) n).2
  let c1 : ℝ := 2 * A + 1 - B
  let c2 : ℝ := 2 * C - D
  let W : ℝ :=
    |B| ^ 2 + 2 * |B| * |c1| + |c1| ^ 2 + |D| + |c2|

  have hindex : 3 + (k + 1) = n := by
    dsimp [n]
    omega

  have hq_nonneg : 0 ≤ q := by
    positivity
  have hq_le_one : q ≤ 1 := by
    dsimp [q]
    exact pow_le_one₀
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hq_sq : q ^ 2 ≤ q := by
    have h := mul_nonneg hq_nonneg
      (sub_nonneg.mpr hq_le_one)
    nlinarith

  have hpow_le : (1 / 16 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k := by
    gcongr <;> norm_num

  have hstate0 :=
    schurDerivative_state_offDiagonal_quadratic_geometric_bound
      lam hlam (k + 1)
  rw [hindex] at hstate0

  have hB0 :=
    schurDerivativeOffDiagonal_tail_bound lam hlam k
  rw [hindex] at hB0

  have hbTail : |b| ≤ beta * q := by
    calc
      |b| ≤
          (1 / 20000 : ℝ) * (1 / 16 : ℝ) ^ (k + 1) := by
        simpa [b, n] using hstate0
      _ = (1 / 320000 : ℝ) * (1 / 16 : ℝ) ^ k := by
        rw [pow_succ]
        ring
      _ ≤ (1 / 320000 : ℝ) * q :=
        mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ = beta * q := by rfl

  have hBtail : |B| ≤ gamma * q := by
    simpa [B, gamma, q, n] using hB0

  have hUniform := schurDerivTrajectory_uniform_bounds lam hlam
  have hA : |A| ≤ 2 := by
    simpa [A, n] using hUniform.1 n
  have hB1 : |B| ≤ 1 := by
    simpa [B, n] using hUniform.2 n
  have hC' : |C| ≤ 33 := by
    simpa [C, n] using hC
  have hD' : |D| ≤ 4 := by
    simpa [D, n] using hD

  have hc1 : |c1| ≤ 6 := by
    rcases abs_le.mp hA with ⟨hAlo, hAhi⟩
    rcases abs_le.mp hB1 with ⟨hBlo, hBhi⟩
    change |2 * A + 1 - B| ≤ 6
    rw [abs_le]
    constructor <;> linarith

  have hc2 : |c2| ≤ 70 := by
    rcases abs_le.mp hC' with ⟨hClo, hChi⟩
    rcases abs_le.mp hD' with ⟨hDlo, hDhi⟩
    change |2 * C - D| ≤ 70
    rw [abs_le]
    constructor <;> linarith

  have hBsq : |B| ^ 2 ≤ gamma ^ 2 * q ^ 2 := by
    calc
      |B| ^ 2 = |B| * |B| := by rw [pow_two]
      _ ≤ (gamma * q) * |B| :=
        mul_le_mul_of_nonneg_right hBtail (abs_nonneg B)
      _ ≤ (gamma * q) * (gamma * q) :=
        mul_le_mul_of_nonneg_left hBtail (by positivity)
      _ = gamma ^ 2 * q ^ 2 := by ring

  have hBsq' : |B| ^ 2 ≤ gamma ^ 2 * q := by
    calc
      |B| ^ 2 ≤ gamma ^ 2 * q ^ 2 := hBsq
      _ ≤ gamma ^ 2 * q :=
        mul_le_mul_of_nonneg_left hq_sq (by positivity)

  have hbD : |b| * |D| ≤ 4 * beta * q := by
    calc
      |b| * |D| ≤ (beta * q) * |D| :=
        mul_le_mul_of_nonneg_right hbTail (abs_nonneg D)
      _ ≤ (beta * q) * 4 :=
        mul_le_mul_of_nonneg_left hD' (by positivity)
      _ = 4 * beta * q := by ring

  have hu :
      |B| ^ 2 + |b| * |D| ≤
        (gamma ^ 2 + 4 * beta) * q := by
    calc
      |B| ^ 2 + |b| * |D| ≤
          gamma ^ 2 * q + 4 * beta * q :=
        add_le_add hBsq' hbD
      _ = (gamma ^ 2 + 4 * beta) * q := by ring

  have hBplus : |B| + |c1| ≤ 7 := by
    calc
      |B| + |c1| ≤ 1 + 6 :=
        add_le_add hB1 hc1
      _ = 7 := by norm_num

  have hprod : |b| * |B| ≤ beta * gamma * q := by
    calc
      |b| * |B| ≤ (beta * q) * |B| :=
        mul_le_mul_of_nonneg_right hbTail (abs_nonneg B)
      _ ≤ (beta * q) * (gamma * q) :=
        mul_le_mul_of_nonneg_left hBtail (by positivity)
      _ = beta * gamma * q ^ 2 := by ring
      _ ≤ beta * gamma * q :=
        mul_le_mul_of_nonneg_left hq_sq (by positivity)

  have hprodV :
      |b| * |B| * (|B| + |c1|) ≤
        (beta * gamma * q) * 7 := by
    calc
      |b| * |B| * (|B| + |c1|) ≤
          (beta * gamma * q) * (|B| + |c1|) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
      _ ≤ (beta * gamma * q) * 7 :=
        mul_le_mul_of_nonneg_left hBplus (by positivity)

  have hcross :
      12 * |b| * |B| * (|B| + |c1|) ≤
        (84 * beta * gamma) * q := by
    calc
      12 * |b| * |B| * (|B| + |c1|) =
          12 * (|b| * |B| * (|B| + |c1|)) := by ring
      _ ≤ 12 * ((beta * gamma * q) * 7) :=
        mul_le_mul_of_nonneg_left hprodV (by norm_num)
      _ = (84 * beta * gamma) * q := by ring

  have hBsqOne : |B| ^ 2 ≤ 1 := by
    calc
      |B| ^ 2 = |B| * |B| := by rw [pow_two]
      _ ≤ 1 * 1 :=
        mul_le_mul hB1 hB1 (abs_nonneg B) (by norm_num)
      _ = 1 := by norm_num

  have hBC : |B| * |c1| ≤ 6 := by
    calc
      |B| * |c1| ≤ 1 * |c1| :=
        mul_le_mul_of_nonneg_right hB1 (abs_nonneg c1)
      _ ≤ 1 * 6 :=
        mul_le_mul_of_nonneg_left hc1 (by norm_num)
      _ = 6 := by norm_num

  have hcrossTerm : 2 * |B| * |c1| ≤ 12 := by
    calc
      2 * |B| * |c1| = 2 * (|B| * |c1|) := by ring
      _ ≤ 2 * 6 :=
        mul_le_mul_of_nonneg_left hBC (by norm_num)
      _ = 12 := by norm_num

  have hc1sq : |c1| ^ 2 ≤ 36 := by
    calc
      |c1| ^ 2 = |c1| * |c1| := by rw [pow_two]
      _ ≤ 6 * 6 :=
        mul_le_mul hc1 hc1 (abs_nonneg c1) (by norm_num)
      _ = 36 := by norm_num

  have hW : W ≤ 123 := by
    dsimp [W]
    calc
      |B| ^ 2 + 2 * |B| * |c1| + |c1| ^ 2 +
          |D| + |c2| ≤ 1 + 12 + 36 + 4 + 70 := by
        exact add_le_add
          (add_le_add
            (add_le_add
              (add_le_add hBsqOne hcrossTerm)
              hc1sq)
            hD')
          hc2
      _ = 123 := by norm_num

  have hWnon : 0 ≤ W := by
    dsimp [W]
    positivity

  have hbSq : |b| ^ 2 ≤ (beta * q) ^ 2 := by
    calc
      |b| ^ 2 = |b| * |b| := by rw [pow_two]
      _ ≤ (beta * q) * |b| :=
        mul_le_mul_of_nonneg_right hbTail (abs_nonneg b)
      _ ≤ (beta * q) * (beta * q) :=
        mul_le_mul_of_nonneg_left hbTail (by positivity)
      _ = (beta * q) ^ 2 := by ring

  have hcurvProd :
      |b| ^ 2 * W ≤ (beta * q) ^ 2 * 123 := by
    calc
      |b| ^ 2 * W ≤ (beta * q) ^ 2 * W :=
        mul_le_mul_of_nonneg_right hbSq hWnon
      _ ≤ (beta * q) ^ 2 * 123 :=
        mul_le_mul_of_nonneg_left hW (by positivity)

  have hcurv :
      100 * |b| ^ 2 * W ≤ (12300 * beta ^ 2) * q := by
    calc
      100 * |b| ^ 2 * W = 100 * (|b| ^ 2 * W) := by ring
      _ ≤ 100 * ((beta * q) ^ 2 * 123) :=
        mul_le_mul_of_nonneg_left hcurvProd (by norm_num)
      _ = (12300 * beta ^ 2) * q ^ 2 := by ring
      _ ≤ (12300 * beta ^ 2) * q :=
        mul_le_mul_of_nonneg_left hq_sq (by positivity)

  have hErrC :
      4 * (|B| ^ 2 + |b| * |D|) +
        12 * |b| * |B| * (|B| + |c1|) +
        100 * |b| ^ 2 * W ≤
          (1 / 1000 : ℝ) * q := by
    calc
      4 * (|B| ^ 2 + |b| * |D|) +
          12 * |b| * |B| * (|B| + |c1|) +
          100 * |b| ^ 2 * W ≤
          4 * ((gamma ^ 2 + 4 * beta) * q) +
            (84 * beta * gamma) * q +
            (12300 * beta ^ 2) * q := by
        exact add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left hu (by norm_num))
            hcross)
          hcurv
      _ = (4 * (gamma ^ 2 + 4 * beta) +
            84 * beta * gamma +
            12300 * beta ^ 2) * q := by ring
      _ ≤ (1 / 1000 : ℝ) * q := by
        exact mul_le_mul_of_nonneg_right
          (by norm_num [beta, gamma]) hq_nonneg

  have hErrD :
      2 * (|B| ^ 2 + |b| * |D|) +
        12 * |b| * |B| * (|B| + |c1|) +
        100 * |b| ^ 2 * W ≤
          (1 / 1000 : ℝ) * q := by
    calc
      2 * (|B| ^ 2 + |b| * |D|) +
          12 * |b| * |B| * (|B| + |c1|) +
          100 * |b| ^ 2 * W ≤
          2 * ((gamma ^ 2 + 4 * beta) * q) +
            (84 * beta * gamma) * q +
            (12300 * beta ^ 2) * q := by
        exact add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left hu (by norm_num))
            hcross)
          hcurv
      _ = (2 * (gamma ^ 2 + 4 * beta) +
            84 * beta * gamma +
            12300 * beta ^ 2) * q := by ring
      _ ≤ (1 / 1000 : ℝ) * q := by
        exact mul_le_mul_of_nonneg_right
          (by norm_num [beta, gamma]) hq_nonneg

  have hFirst : schurDerivativeFactorsAt lam n := by
    rw [← hindex]
    exact schurDerivativeFactors_bootstrap_tail lam hlam (k + 1)

  have hSecond :=
    schurSecondDerivativeFactors_bootstrap lam hlam n

  have hstep :=
    schurSecondDerivTrajectory_step_abs_bounds
      lam n hFirst hSecond

  have hstepC :
      |(schurSecondDerivTrajectory lam (n + 1)).1| ≤
        |C| + 4 * (|B| ^ 2 + |b| * |D|) +
          12 * |b| * |B| * (|B| + |c1|) +
          100 * |b| ^ 2 * W := by
    simpa [A, B, C, D, b, c1, c2, W, n] using hstep.1

  have hstepD :
      |(schurSecondDerivTrajectory lam (n + 1)).2| ≤
        2 * (|B| ^ 2 + |b| * |D|) +
          12 * |b| * |B| * (|B| + |c1|) +
          100 * |b| ^ 2 * W := by
    simpa [A, B, C, D, b, c1, c2, W, n] using hstep.2

  have hstepDelta :=
    schurSecondDerivTrajectory_step_increment_abs_bound
      lam n hFirst hSecond

  have hCbound :
      |(schurSecondDerivTrajectory lam (n + 1)).1| ≤
        |C| + (1 / 1000 : ℝ) * q := by
    calc
      |(schurSecondDerivTrajectory lam (n + 1)).1| ≤
          |C| + 4 * (|B| ^ 2 + |b| * |D|) +
            12 * |b| * |B| * (|B| + |c1|) +
            100 * |b| ^ 2 * W := hstepC
      _ ≤ |C| + (1 / 1000 : ℝ) * q := by
        linarith [hErrC]

  have hDbound :
      |(schurSecondDerivTrajectory lam (n + 1)).2| ≤
        (1 / 1000 : ℝ) * q :=
    le_trans hstepD hErrD

  have hCincrement :
      |(schurSecondDerivTrajectory lam (n + 1)).1 -
        (schurSecondDerivTrajectory lam n).1| ≤
          (1 / 1000 : ℝ) * q := by
    calc
      |(schurSecondDerivTrajectory lam (n + 1)).1 -
          (schurSecondDerivTrajectory lam n).1| ≤
          4 * (|B| ^ 2 + |b| * |D|) +
            12 * |b| * |B| * (|B| + |c1|) +
            100 * |b| ^ 2 * W := by
        simpa [A, B, C, D, b, c1, c2, W, n] using hstepDelta
      _ ≤ (1 / 1000 : ℝ) * q := hErrC

  have hnext : n + 1 = 4 + (k + 1) := by
    dsimp [n]
    omega
  rw [hnext] at hCbound hDbound hCincrement

  refine ⟨?_, ?_, ?_⟩
  · simpa [C, n, q] using hCbound
  · simpa [D, n, q] using hDbound
  · simpa [C, n, q] using hCincrement


/-- Uniform second-derivative bounds on the entire geometric tail.
The diagonal component is controlled by summing the geometric
one-step errors; the off-diagonal component is controlled stepwise. -/
theorem schurSecondDerivTrajectory_uniform_tail_bounds
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (k : ℕ) :
    |(schurSecondDerivTrajectory lam (4 + k)).1| ≤ 33 ∧
    |(schurSecondDerivTrajectory lam (4 + k)).2| ≤ 4 := by
  let C : ℕ → ℝ :=
    fun j => (schurSecondDerivTrajectory lam (4 + j)).1
  let D : ℕ → ℝ :=
    fun j => (schurSecondDerivTrajectory lam (4 + j)).2
  let q : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j
  let e : ℕ → ℝ := fun j => (1 / 1000 : ℝ) * q j

  have he_contract :
      ∀ j, e (j + 1) ≤ (1 / 2 : ℝ) * e j := by
    intro j
    dsimp [e, q]
    rw [pow_succ]
    ring_nf
    exact le_rfl

  have hsum_bound (N : ℕ) :
      (∑ j ∈ Finset.range N, e j) ≤ (1 / 500 : ℝ) := by
    have hsum :=
      sum_range_le_two_mul_initial_of_half_contraction
        e N
        (by
          intro j
          dsimp [e, q]
          positivity)
        he_contract
    calc
      (∑ j ∈ Finset.range N, e j) ≤ 2 * e 0 := hsum
      _ = (1 / 500 : ℝ) := by norm_num [e, q]

  have he_bound : ∀ j, e j ≤ (1 / 1000 : ℝ) := by
    intro j
    calc
      e j ≤ (1 / 1000 : ℝ) * 1 := by
        dsimp [e, q]
        exact mul_le_mul_of_nonneg_left
          (pow_le_one₀
            (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1))
          (by norm_num)
      _ = (1 / 1000 : ℝ) := by norm_num

  rcases schurSecondDerivTrajectory_prefix_bounds lam hlam with
    ⟨hC1, hD1, hC2, hD2, hC3, hD3, hC4, hD4⟩

  have hInvariant :
      ∀ j : ℕ,
        |C j| ≤ 32 + (∑ i ∈ Finset.range j, e i) ∧
        |D j| ≤ 4 := by
    intro j
    induction j with
    | zero =>
        constructor
        · simpa [C] using hC4
        · have hD4' :
              |(schurSecondDerivTrajectory lam 4).2| ≤ (4 : ℝ) :=
            le_trans hD4 (by norm_num)
          simpa [D] using hD4'
    | succ j ih =>
        have hCnow : |C j| ≤ 33 := by
          calc
            |C j| ≤ 32 + (∑ i ∈ Finset.range j, e i) := ih.1
            _ ≤ 32 + (1 / 500 : ℝ) := by
              linarith [hsum_bound j]
            _ ≤ 33 := by norm_num

        have hstep :=
          schurSecondDerivTrajectory_tail_step_bounds
            lam hlam j hCnow ih.2

        have hCstep :
            |C (j + 1)| ≤ |C j| + e j := by
          simpa [C, e, q] using hstep.1
        have hDstep :
            |D (j + 1)| ≤ e j := by
          simpa [D, e, q] using hstep.2.1

        constructor
        · calc
            |C (j + 1)| ≤ |C j| + e j := hCstep
            _ ≤ (32 + (∑ i ∈ Finset.range j, e i)) + e j := by
              linarith [ih.1]
            _ = 32 + (∑ i ∈ Finset.range (j + 1), e i) := by
              rw [Finset.sum_range_succ]
              ring
        · calc
            |D (j + 1)| ≤ e j := hDstep
            _ ≤ (1 / 1000 : ℝ) := he_bound j
            _ ≤ 4 := by norm_num

  rcases hInvariant k with ⟨hCk, hDk⟩
  change |C k| ≤ 33 ∧ |D k| ≤ 4
  constructor
  · calc
      |C k| ≤ 32 + (∑ i ∈ Finset.range k, e i) := hCk
      _ ≤ 32 + (1 / 500 : ℝ) := by
        linarith [hsum_bound k]
      _ ≤ 33 := by norm_num
  · exact hDk


/-- The diagonal second derivative has a geometrically summable
one-step increment on the entire bootstrap tail. -/
private theorem schurSecondDerivTrajectory_diagonal_increment_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (k : ℕ) :
    |(schurSecondDerivTrajectory lam (4 + (k + 1))).1 -
      (schurSecondDerivTrajectory lam (4 + k)).1| ≤
        (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ k := by
  have hbase :=
    schurSecondDerivTrajectory_uniform_tail_bounds lam hlam k
  have hstep :=
    schurSecondDerivTrajectory_tail_step_bounds
      lam hlam k hbase.1 hbase.2
  exact hstep.2.2


/-- The diagonal second-derivative trajectory is Cauchy, hence has
a pointwise limit on the bootstrap interval. -/
theorem schurSecondDerivTrajectoryDiagonal_tail_limits
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    ∃ C_limit : ℝ,
      Tendsto
        (fun n : ℕ => (schurSecondDerivTrajectory lam (4 + n)).1)
        atTop (𝓝 C_limit) := by
  let u : ℕ → ℝ := fun n =>
    (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ n
  let a : ℕ → ℝ := fun n =>
    (schurSecondDerivTrajectory lam (4 + n)).1

  have hu_nonneg : ∀ n, 0 ≤ u n := by
    intro n
    positivity

  have hu_contract :
      ∀ n, u (n + 1) ≤ (1 / 2 : ℝ) * u n := by
    intro n
    dsimp [u]
    rw [pow_succ]
    ring_nf
    exact le_rfl

  have hu_tendsto :
      Tendsto u atTop (𝓝 (0 : ℝ)) := by
    have hpow :
        Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
          atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [u] using (tendsto_const_nhds.mul hpow)

  have ha_step :
      ∀ n, |a (n + 1) - a n| ≤
        4 * u n + 21 * (u n) ^ 2 := by
    intro n
    have hdelta :=
      schurSecondDerivTrajectory_diagonal_increment_bound
        lam hlam n
    calc
      |a (n + 1) - a n| ≤ u n := by
        simpa [a, u] using hdelta
      _ ≤ 4 * u n + 21 * (u n) ^ 2 := by
        nlinarith [hu_nonneg n]

  have hAcauchy :=
    schurDerivative_cauchy_of_half_contraction
      u a hu_nonneg hu_contract ha_step hu_tendsto
  obtain ⟨C_limit, hC_limit⟩ :=
    cauchySeq_tendsto_of_complete hAcauchy
  exact ⟨C_limit, by simpa [a] using hC_limit⟩


/-- Uniform finite-tail control for the diagonal second derivative.
The remaining variation after index n is bounded by a geometric
envelope independent of the bootstrap parameter. -/
private theorem schurSecondDerivTrajectory_finite_tail_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n m : ℕ)
    (hnm : n ≤ m) :
    |(schurSecondDerivTrajectory lam (4 + m)).1 -
      (schurSecondDerivTrajectory lam (4 + n)).1| ≤
        (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n := by
  let u : ℕ → ℝ := fun k =>
    (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ k
  let a : ℕ → ℝ := fun k =>
    (schurSecondDerivTrajectory lam (4 + k)).1

  have hu_nonneg : ∀ k, 0 ≤ u k := by
    intro k
    positivity

  have hu_contract :
      ∀ k, u (k + 1) ≤ (1 / 2 : ℝ) * u k := by
    intro k
    dsimp [u]
    rw [pow_succ]
    ring_nf
    exact le_rfl

  have ha_step :
      ∀ k, |a (k + 1) - a k| ≤
        4 * u k + 21 * (u k) ^ 2 := by
    intro k
    have hdelta :=
      schurSecondDerivTrajectory_diagonal_increment_bound
        lam hlam k
    calc
      |a (k + 1) - a k| ≤ u k := by
        simpa [a, u] using hdelta
      _ ≤ 4 * u k + 21 * (u k) ^ 2 := by
        nlinarith [hu_nonneg k]

  have hsum :=
    schurDerivative_finite_tail_bound
      u a n m hu_nonneg hu_contract ha_step hnm

  have hq0 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hq1 : (1 / 2 : ℝ) ^ n ≤ 1 := by
    exact pow_le_one₀
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hqSq :
      ((1 / 2 : ℝ) ^ n) ^ 2 ≤ (1 / 2 : ℝ) ^ n := by
    have h := mul_nonneg hq0 (sub_nonneg.mpr hq1)
    nlinarith

  have hsmall :
      8 * u n + 42 * (u n) ^ 2 ≤
        (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n := by
    dsimp [u]
    nlinarith [hqSq, hq0]

  calc
    |(schurSecondDerivTrajectory lam (4 + m)).1 -
        (schurSecondDerivTrajectory lam (4 + n)).1| =
        |a m - a n| := by simp [a]
    _ ≤ 8 * u n + 42 * (u n) ^ 2 := hsum
    _ ≤ (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n := hsmall


/-- Uniform Cauchy control of the diagonal second-derivative sequence
on the complete bootstrap parameter interval. -/
theorem schurSecondDerivTrajectoryDiagonal_uniformCauchyOn :
    UniformCauchySeqOn
      (fun n lam => (schurSecondDerivTrajectory lam (4 + n)).1)
      atTop
      (Set.Icc schurBootstrapLambdaLower schurBootstrapLambdaUpper) := by
  let bound : ℕ → ℝ :=
    fun n => (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n

  have hpow :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

  have hbound : Tendsto bound atTop (𝓝 (0 : ℝ)) := by
    simpa [bound] using (tendsto_const_nhds.mul hpow)

  have hdouble :
      Tendsto (fun n => bound n + bound n)
        atTop (𝓝 (0 : ℝ)) := by
    simpa using hbound.add hbound

  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (hdouble.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, ?_⟩
  intro m hm n hn lam hlam

  have htailM :=
    schurSecondDerivTrajectory_finite_tail_bound
      lam hlam N m hm
  have htailN :=
    schurSecondDerivTrajectory_finite_tail_bound
      lam hlam N n hn

  have hmBound :
      dist
        ((schurSecondDerivTrajectory lam (4 + m)).1)
        ((schurSecondDerivTrajectory lam (4 + N)).1) ≤
          bound N := by
    rw [Real.dist_eq]
    simpa [bound] using htailM

  have hnBound :
      dist
        ((schurSecondDerivTrajectory lam (4 + n)).1)
        ((schurSecondDerivTrajectory lam (4 + N)).1) ≤
          bound N := by
    rw [Real.dist_eq]
    simpa [bound] using htailN

  have hnBound' :
      dist
        ((schurSecondDerivTrajectory lam (4 + N)).1)
        ((schurSecondDerivTrajectory lam (4 + n)).1) ≤
          bound N := by
    simpa only [dist_comm] using hnBound

  calc
    dist
        ((schurSecondDerivTrajectory lam (4 + m)).1)
        ((schurSecondDerivTrajectory lam (4 + n)).1) ≤
      dist
          ((schurSecondDerivTrajectory lam (4 + m)).1)
          ((schurSecondDerivTrajectory lam (4 + N)).1) +
        dist
          ((schurSecondDerivTrajectory lam (4 + N)).1)
          ((schurSecondDerivTrajectory lam (4 + n)).1) :=
      dist_triangle _ _ _
    _ ≤ bound N + bound N :=
      add_le_add hmBound hnBound'
    _ < ε := hN


/-- The selected pointwise limit of the diagonal second derivatives
on the bootstrap parameter interval; it is zero outside that interval. -/
noncomputable def schurSecondDerivTrajectoryDiagonal_limit
    (lam : ℝ) : ℝ := by
  classical
  exact if hlam :
      lam ∈ Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper then
    Classical.choose
      (schurSecondDerivTrajectoryDiagonal_tail_limits lam hlam)
  else 0


/-- Pointwise convergence of the diagonal second derivatives
to their selected limit. -/
theorem schurSecondDerivTrajectoryDiagonal_tendsto_limit
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    Tendsto
      (fun n : ℕ => (schurSecondDerivTrajectory lam (4 + n)).1)
      atTop
      (𝓝 (schurSecondDerivTrajectoryDiagonal_limit lam)) := by
  classical
  have hlim :=
    Classical.choose_spec
      (schurSecondDerivTrajectoryDiagonal_tail_limits lam hlam)
  simpa [schurSecondDerivTrajectoryDiagonal_limit, hlam] using hlim


/-- Uniform convergence of the diagonal second derivatives on
the full bootstrap parameter interval. -/
theorem schurSecondDerivTrajectoryDiagonal_tendstoUniformlyOn_limit :
    TendstoUniformlyOn
      (fun n lam => (schurSecondDerivTrajectory lam (4 + n)).1)
      schurSecondDerivTrajectoryDiagonal_limit
      atTop
      (Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper) :=
  schurSecondDerivTrajectoryDiagonal_uniformCauchyOn.tendstoUniformlyOn_of_tendsto
    (fun lam hlam =>
      schurSecondDerivTrajectoryDiagonal_tendsto_limit lam hlam)


/-- Uniform convergence of the diagonal second derivatives at the
finite A1 characteristic levels. -/
theorem schurSecondDerivTrajectoryDiagonal_levelSix_tendstoUniformlyOn :
    TendstoUniformlyOn
      (fun n lam => (schurSecondDerivTrajectory lam (6 + n)).1)
      schurSecondDerivTrajectoryDiagonal_limit
      atTop
      (Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hshift : Tendsto (fun n : ℕ => n + 2) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  filter_upwards
    [hshift.eventually
      (Metric.tendstoUniformlyOn_iff.mp
        schurSecondDerivTrajectoryDiagonal_tendstoUniformlyOn_limit ε hε)]
    with n hn lam hlam
  have h := hn lam hlam
  have hindex : 4 + (n + 2) = 6 + n := by omega
  simpa [hindex] using h


/-- The diagonal second-derivative limit has an explicit geometric
error bound relative to every finite tail level. -/
theorem schurSecondDerivTrajectoryDiagonal_limit_tail_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    |schurSecondDerivTrajectoryDiagonal_limit lam -
      (schurSecondDerivTrajectory lam (4 + n)).1| ≤
        (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hseq :=
    schurSecondDerivTrajectoryDiagonal_tendsto_limit lam hlam

  have hshift : Tendsto (fun m : ℕ => n + m) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro k
    filter_upwards [eventually_ge_atTop k] with m hm
    omega

  have hseqShift :
      Tendsto
        (fun m : ℕ =>
          (schurSecondDerivTrajectory lam (4 + (n + m))).1)
        atTop
        (𝓝 (schurSecondDerivTrajectoryDiagonal_limit lam)) := by
    simpa only [Function.comp_def] using hseq.comp hshift

  have hdiff :
      Tendsto
        (fun m : ℕ =>
          (schurSecondDerivTrajectory lam (4 + (n + m))).1 -
            (schurSecondDerivTrajectory lam (4 + n)).1)
        atTop
        (𝓝 (schurSecondDerivTrajectoryDiagonal_limit lam -
          (schurSecondDerivTrajectory lam (4 + n)).1)) := by
    simpa using
      hseqShift.sub_const
        (schurSecondDerivTrajectory lam (4 + n)).1

  have habs :
      Tendsto
        (fun m : ℕ =>
          |(schurSecondDerivTrajectory lam (4 + (n + m))).1 -
            (schurSecondDerivTrajectory lam (4 + n)).1|)
        atTop
        (𝓝
          |schurSecondDerivTrajectoryDiagonal_limit lam -
            (schurSecondDerivTrajectory lam (4 + n)).1|) :=
    (continuous_abs.tendsto _).comp hdiff

  apply le_of_tendsto habs
  filter_upwards with m
  exact schurSecondDerivTrajectory_finite_tail_bound
    lam hlam n (n + m) (by omega)


/-- The off-diagonal second-derivative component has a geometric
bound at the finite A1 characteristic levels. -/
theorem schurSecondDerivTrajectory_offDiagonal_levelSix_bound
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    |(schurSecondDerivTrajectory lam (6 + n)).2| ≤
      (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
  have hbase :=
    schurSecondDerivTrajectory_uniform_tail_bounds
      lam hlam (n + 1)
  have hstep :=
    schurSecondDerivTrajectory_tail_step_bounds
      lam hlam (n + 1) hbase.1 hbase.2
  have hD := hstep.2.1
  have hindex : 4 + ((n + 1) + 1) = 6 + n := by omega
  rw [hindex] at hD
  exact hD


/-- The off-diagonal second-derivative component tends uniformly
to zero on the full bootstrap parameter interval. -/
theorem schurSecondDerivTrajectoryOffDiagonal_levelSix_tendstoUniformlyOn :
    TendstoUniformlyOn
      (fun n lam => (schurSecondDerivTrajectory lam (6 + n)).2)
      (fun _ => (0 : ℝ))
      atTop
      (Set.Icc schurBootstrapLambdaLower
        schurBootstrapLambdaUpper) := by
  let bound : ℕ → ℝ :=
    fun n => (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)

  have hpow :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

  have hshift :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1))
        atTop (𝓝 (0 : ℝ)) := by
    have hadd : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
      refine tendsto_atTop.2 ?_
      intro k
      filter_upwards [eventually_ge_atTop k] with n hn
      omega
    simpa only [Function.comp_def] using hpow.comp hadd

  have hbound : Tendsto bound atTop (𝓝 (0 : ℝ)) := by
    simpa [bound] using
      (tendsto_const_nhds.mul hshift)

  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards
    [hbound.eventually (gt_mem_nhds hε)] with n hn lam hlam
  have hD :=
    schurSecondDerivTrajectory_offDiagonal_levelSix_bound
      lam hlam n
  rw [dist_zero_left, Real.norm_eq_abs]
  exact lt_of_le_of_lt hD hn


/-- Both components of the second-derivative trajectory converge
uniformly at the finite A1 characteristic levels. -/
theorem schurSecondDerivTrajectory_levelSix_componentwise_tendstoUniformlyOn :
    TendstoUniformlyOn
      (fun n lam => (schurSecondDerivTrajectory lam (6 + n)).1)
      schurSecondDerivTrajectoryDiagonal_limit
      atTop
      (Set.Icc schurBootstrapLambdaLower schurBootstrapLambdaUpper) ∧
    TendstoUniformlyOn
      (fun n lam => (schurSecondDerivTrajectory lam (6 + n)).2)
      (fun _ => (0 : ℝ))
      atTop
      (Set.Icc schurBootstrapLambdaLower schurBootstrapLambdaUpper) := by
  exact
    ⟨schurSecondDerivTrajectoryDiagonal_levelSix_tendstoUniformlyOn,
      schurSecondDerivTrajectoryOffDiagonal_levelSix_tendstoUniformlyOn⟩


/-- On the open bootstrap interval, the diagonal first-derivative
limit is differentiable, with derivative given by the limit of the
diagonal second derivatives. -/
theorem schurDerivativeDiagonal_limit_hasDerivAt
    (lam : ℝ)
    (hlam : lam ∈ Set.Ioo schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    HasDerivAt
      schurDerivativeDiagonal_limit
      (schurSecondDerivTrajectoryDiagonal_limit lam)
      lam := by
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    (schurSecondDerivTrajectoryDiagonal_levelSix_tendstoUniformlyOn.mono
      Set.Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall fun n x hx => by
      simpa [schurDerivativeDiagonal] using
        (schurDerivTrajectory_hasSecondDerivAt_bootstrap
          x
          (Set.mem_of_mem_of_subset hx Set.Ioo_subset_Icc_self)
          (6 + n)).1)
    (fun x hx => by
      have hfirst :=
        schurDerivativeDiagonal_tendsto_limit x
          (Set.mem_of_mem_of_subset hx Set.Ioo_subset_Icc_self)
      have hshift := hfirst.comp (tendsto_add_atTop_nat 3)
      have hindex : ∀ n : ℕ, 3 + (n + 3) = 6 + n := by
        intro n
        omega
      simpa [Function.comp_def, schurDerivativeDiagonal, hindex] using hshift)
    hlam


/-- The limiting A1 characteristic is twice differentiable in the
successive-derivative sense on the open bootstrap interval. -/
theorem schurBootstrapA1AtLevel_limit_second_order_regularity
    (lam : ℝ)
    (hlam : lam ∈ Set.Ioo schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    HasDerivAt
      schurBootstrapA1AtLevel_limit
      (schurDerivativeDiagonal_limit lam)
      lam ∧
    HasDerivAt
      schurDerivativeDiagonal_limit
      (schurSecondDerivTrajectoryDiagonal_limit lam)
      lam := by
  exact
    ⟨schurBootstrapA1AtLevel_limit_hasDerivAt lam hlam,
      schurDerivativeDiagonal_limit_hasDerivAt lam hlam⟩



end PhiGenesis.SpectralGap
