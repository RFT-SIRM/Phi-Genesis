import Mathlib.Tactic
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
