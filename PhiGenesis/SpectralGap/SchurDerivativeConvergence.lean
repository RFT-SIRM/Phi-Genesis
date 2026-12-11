import Mathlib.Tactic
import PhiGenesis.SpectralGap.SchurDerivativeBounds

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
