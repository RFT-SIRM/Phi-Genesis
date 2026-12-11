import Mathlib.Tactic
import PhiGenesis.SpectralGap.SchurDerivTrajectory

namespace PhiGenesis.SpectralGap

/-- The rational factor in the diagonal Schur correction. -/
noncomputable def schurDerivativeP (b c : ℝ) : ℝ :=
  2 * (c + b) / (c * (c + 3 * b))

/-- The rational factor in the off-diagonal Schur correction. -/
noncomputable def schurDerivativeQ (b c : ℝ) : ℝ :=
  (c - b) / (c * (c + 3 * b))

/-- Partial derivative of P with respect to b. -/
noncomputable def schurDerivativeP_b (b c : ℝ) : ℝ :=
  -4 / (c + 3 * b) ^ 2

/-- Partial derivative of P with respect to c. -/
noncomputable def schurDerivativeP_c (b c : ℝ) : ℝ :=
  -2 * (c ^ 2 + 2 * b * c + 3 * b ^ 2) /
    (c ^ 2 * (c + 3 * b) ^ 2)

/-- Partial derivative of Q with respect to b. -/
noncomputable def schurDerivativeQ_b (b c : ℝ) : ℝ :=
  -4 / (c + 3 * b) ^ 2

/-- Partial derivative of Q with respect to c. -/
noncomputable def schurDerivativeQ_c (b c : ℝ) : ℝ :=
  (-c ^ 2 + 2 * b * c + 3 * b ^ 2) /
    (c ^ 2 * (c + 3 * b) ^ 2)

/-- Exact differentiated diagonal Schur update in P-coordinates. -/
theorem schurNextDiagonalParameterDerivative_eq
    (b c a' b' c' : ℝ)
    (hc : c ≠ 0)
    (hc3 : c + 3 * b ≠ 0) :
    schurNextDiagonalParameterDerivative b c a' b' c' =
      a' - 2 * b * b' * schurDerivativeP b c -
        b ^ 2 *
          (schurDerivativeP_b b c * b' +
            schurDerivativeP_c b c * c') := by
  unfold schurNextDiagonalParameterDerivative
    schurQuotientParameterDerivative schurDerivativeP
    schurDerivativeP_b schurDerivativeP_c
  have hc3' : c + b * 3 ≠ 0 := by
    convert hc3 using 1 <;> ring
  have hS : c * b * 6 + c ^ 2 + b ^ 2 * 9 ≠ 0 := by
    rw [show c * b * 6 + c ^ 2 + b ^ 2 * 9 =
      (c + 3 * b) ^ 2 by ring]
    exact pow_ne_zero 2 hc3
  field_simp [hc, hc3, hc3', hS]
  <;> ring_nf


/-- Exact differentiated off-diagonal Schur update in Q-coordinates. -/
theorem schurNextOffDiagonalParameterDerivative_eq
    (b c b' c' : ℝ)
    (hc : c ≠ 0)
    (hc3 : c + 3 * b ≠ 0) :
    schurNextOffDiagonalParameterDerivative b c b' c' =
      -2 * b * b' * schurDerivativeQ b c -
        b ^ 2 *
          (schurDerivativeQ_b b c * b' +
            schurDerivativeQ_c b c * c') := by
  unfold schurNextOffDiagonalParameterDerivative
    schurQuotientParameterDerivative schurDerivativeQ
    schurDerivativeQ_b schurDerivativeQ_c
  have hc3' : c + b * 3 ≠ 0 := by
    convert hc3 using 1 <;> ring
  have hS : c * b * 6 + c ^ 2 + b ^ 2 * 9 ≠ 0 := by
    rw [show c * b * 6 + c ^ 2 + b ^ 2 * 9 =
      (c + 3 * b) ^ 2 by ring]
    exact pow_ne_zero 2 hc3
  field_simp [hc, hc3, hc3', hS]
  <;> ring_nf



/-- Coarse rational bounds for the first derivative pair throughout
the bootstrap interval. These are the finite-prefix seed for the
all-level derivative estimates. -/
theorem schurDerivTrajectory_levelOne_bounds
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    -(4 / 3 : ℝ) ≤ (schurDerivTrajectory lam 1).1 ∧
      (schurDerivTrajectory lam 1).1 ≤ -(32 / 25 : ℝ) ∧
      0 ≤ (schurDerivTrajectory lam 1).2 ∧
      (schurDerivTrajectory lam 1).2 ≤ (1 / 10 : ℝ) := by
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLo : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlamHi : lam ≤ (131 / 100 : ℝ) :=
    le_trans hlam.2 hwindow.2.2.2
  let c : ℝ := 3 - lam
  have hcLo : (169 / 100 : ℝ) ≤ c := by
    dsimp [c]
    linarith
  have hcHi : c ≤ (1691 / 1000 : ℝ) := by
    dsimp [c]
    linarith
  have hcPos : 0 < c := by linarith
  have hc3Pos : 0 < c + 3 := by linarith
  have hcSqLo : (285 / 100 : ℝ) ≤ c ^ 2 := by
    nlinarith [sq_nonneg (c - (169 / 100 : ℝ))]
  have hcSqHi : c ^ 2 ≤ (286 / 100 : ℝ) := by
    have hp := mul_nonneg
      (sub_nonneg.mpr hcHi)
      (by positivity : 0 ≤ (1691 / 1000 : ℝ) + c)
    nlinarith [hp]
  have hc3SqLo : (219 / 10 : ℝ) ≤ (c + 3) ^ 2 := by
    have hlo : (469 / 100 : ℝ) ≤ c + 3 := by linarith
    have hp := mul_nonneg
      (sub_nonneg.mpr hlo)
      (by positivity : 0 ≤ c + 3 + (469 / 100 : ℝ))
    nlinarith [hp]
  have hc3SqHi : (c + 3) ^ 2 ≤ (221 / 10 : ℝ) := by
    have hhi : c + 3 ≤ (4691 / 1000 : ℝ) := by linarith
    have hp := mul_nonneg
      (sub_nonneg.mpr hhi)
      (by positivity : 0 ≤ (4691 / 1000 : ℝ) + (c + 3))
    nlinarith [hp]
  have hDLo : (60 : ℝ) ≤ c ^ 2 * (c + 3) ^ 2 := by
    calc
      (60 : ℝ) ≤ (285 / 100 : ℝ) * (219 / 10 : ℝ) := by norm_num
      _ ≤ c ^ 2 * (219 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hcSqLo (by norm_num)
      _ ≤ c ^ 2 * (c + 3) ^ 2 :=
        mul_le_mul_of_nonneg_left hc3SqLo (sq_nonneg c)
  have hDHi : c ^ 2 * (c + 3) ^ 2 ≤ (64 : ℝ) := by
    calc
      c ^ 2 * (c + 3) ^ 2 ≤
          (286 / 100 : ℝ) * (221 / 10 : ℝ) :=
        mul_le_mul hcSqHi hc3SqHi (sq_nonneg (c + 3)) (by norm_num)
      _ ≤ (64 : ℝ) := by norm_num
  have hDPos : 0 < c ^ 2 * (c + 3) ^ 2 := by positivity
  have hNLo : (9 : ℝ) ≤ c ^ 2 + 2 * c + 3 := by
    nlinarith [hcSqLo, hcLo]
  have hNHi : c ^ 2 + 2 * c + 3 ≤ (10 : ℝ) := by
    nlinarith [hcSqHi, hcHi]
  have hMLo : 0 ≤ -c ^ 2 + 2 * c + 3 := by
    rw [show -c ^ 2 + 2 * c + 3 = (3 - c) * (c + 1) by ring]
    exact mul_nonneg (by linarith) (by linarith)
  have hMHi : -c ^ 2 + 2 * c + 3 ≤ (4 : ℝ) := by
    nlinarith [hcSqLo, hcHi]
  have hPcLo : -(1 / 3 : ℝ) ≤ schurDerivativeP_c 1 c := by
    norm_num [schurDerivativeP_c]
    apply (le_div_iff₀ hDPos).2
    nlinarith [hDLo, hNHi]
  have hPcHi : schurDerivativeP_c 1 c ≤ -(7 / 25 : ℝ) := by
    norm_num [schurDerivativeP_c]
    apply (div_le_iff₀ hDPos).2
    nlinarith [hDHi, hNLo]
  have hQcLo : 0 ≤ schurDerivativeQ_c 1 c := by
    norm_num [schurDerivativeQ_c]
    exact div_nonneg hMLo (le_of_lt hDPos)
  have hQcHi : schurDerivativeQ_c 1 c ≤ (1 / 10 : ℝ) := by
    norm_num [schurDerivativeQ_c]
    apply (div_le_iff₀ hDPos).2
    nlinarith [hMHi, hDLo]
  have hcNe : c ≠ 0 := ne_of_gt hcPos
  have hc3Ne : c + 3 * (1 : ℝ) ≠ 0 :=
    ne_of_gt (by linarith)
  have hdiag :=
    schurNextDiagonalParameterDerivative_eq
      1 c (-1) 0 (-1) hcNe hc3Ne
  have hoff :=
    schurNextOffDiagonalParameterDerivative_eq
      1 c 0 (-1) hcNe hc3Ne
  have hpivot :
      schurMidpointPivot (2 - lam) 1 lam = c := by
    dsimp [schurMidpointPivot, c]
    ring
  have hprime : 2 * (-1 : ℝ) + 1 - 0 = -1 := by ring
  have hpair :
      schurDerivTrajectory lam 1 =
        (-1 + schurDerivativeP_c 1 c,
          schurDerivativeQ_c 1 c) := by
    change
      (schurNextDiagonalParameterDerivative
          1 (schurMidpointPivot (2 - lam) 1 lam)
            (-1) 0 (2 * (-1 : ℝ) + 1 - 0),
        schurNextOffDiagonalParameterDerivative
          1 (schurMidpointPivot (2 - lam) 1 lam)
            0 (2 * (-1 : ℝ) + 1 - 0)) = _
    rw [hpivot, hprime, hdiag, hoff]
    simp [schurDerivativeP, schurDerivativeP_b,
      schurDerivativeQ, schurDerivativeQ_b]
  have hAlo :
      -(4 / 3 : ℝ) ≤ (schurDerivTrajectory lam 1).1 := by
    rw [hpair]
    change -(4 / 3 : ℝ) ≤ -1 + schurDerivativeP_c 1 c
    linarith [hPcLo]
  have hAhi :
      (schurDerivTrajectory lam 1).1 ≤ -(32 / 25 : ℝ) := by
    rw [hpair]
    change -1 + schurDerivativeP_c 1 c ≤ -(32 / 25 : ℝ)
    linarith [hPcHi]
  have hBlo : 0 ≤ (schurDerivTrajectory lam 1).2 := by
    rw [hpair]
    exact hQcLo
  have hBhi :
      (schurDerivTrajectory lam 1).2 ≤ (1 / 10 : ℝ) := by
    rw [hpair]
    exact hQcHi
  exact ⟨hAlo, hAhi, hBlo, hBhi⟩


/-- One-step summable bounds for the parameter derivative recursion.
The hypotheses on P, Q and their partial derivatives are supplied by
the coarse Schur state box. -/
theorem schurDerivativeStep_increment_bounds
    (b c A B : ℝ)
    (hc : c ≠ 0)
    (hc3 : c + 3 * b ≠ 0)
    (hA : |A| ≤ 2)
    (hB : |B| ≤ 1)
    (hP : |schurDerivativeP b c| ≤ 2)
    (hQ : |schurDerivativeQ b c| ≤ 1)
    (hPb : |schurDerivativeP_b b c| ≤ 3)
    (hPc : |schurDerivativeP_c b c| ≤ 3)
    (hQb : |schurDerivativeQ_b b c| ≤ 3)
    (hQc : |schurDerivativeQ_c b c| ≤ 3) :
    |schurNextDiagonalParameterDerivative b c A B
        (2 * A + 1 - B) - A| ≤
      4 * |b| + 21 * b ^ 2 ∧
    |schurNextOffDiagonalParameterDerivative b c B
        (2 * A + 1 - B)| ≤
      2 * |b| + 21 * b ^ 2 := by
  have hBr := abs_le.mp hB
  have hC : |2 * A + 1 - B| ≤ 6 := by
    apply abs_le.mpr
    constructor <;> nlinarith [abs_le.mp hA, hBr]
  have hfirstA :
      |2 * b * B * schurDerivativeP b c| ≤ 4 * |b| := by
    calc
      |2 * b * B * schurDerivativeP b c| =
          2 * |b| * |B| * |schurDerivativeP b c| := by
            simp [abs_mul]
      _ ≤ 2 * |b| * 1 * 2 := by
            gcongr
      _ = 4 * |b| := by ring
  have hfirstB :
      |2 * b * B * schurDerivativeQ b c| ≤ 2 * |b| := by
    calc
      |2 * b * B * schurDerivativeQ b c| =
          2 * |b| * |B| * |schurDerivativeQ b c| := by
            simp [abs_mul]
      _ ≤ 2 * |b| * 1 * 1 := by
            gcongr
      _ = 2 * |b| := by ring
  have htermPb :
      |schurDerivativeP_b b c * B| ≤ 3 := by
    rw [abs_mul]
    calc
      |schurDerivativeP_b b c| * |B| ≤ 3 * 1 :=
        mul_le_mul hPb (abs_le.mpr hBr)
          (abs_nonneg B) (by norm_num)
      _ = 3 := by norm_num
  have htermPc :
      |schurDerivativeP_c b c * (2 * A + 1 - B)| ≤ 18 := by
    rw [abs_mul]
    calc
      |schurDerivativeP_c b c| * |2 * A + 1 - B| ≤ 3 * 6 :=
        mul_le_mul hPc hC
          (abs_nonneg (2 * A + 1 - B)) (by norm_num)
      _ = 18 := by norm_num
  have htermQb :
      |schurDerivativeQ_b b c * B| ≤ 3 := by
    rw [abs_mul]
    calc
      |schurDerivativeQ_b b c| * |B| ≤ 3 * 1 :=
        mul_le_mul hQb (abs_le.mpr hBr)
          (abs_nonneg B) (by norm_num)
      _ = 3 := by norm_num
  have htermQc :
      |schurDerivativeQ_c b c * (2 * A + 1 - B)| ≤ 18 := by
    rw [abs_mul]
    calc
      |schurDerivativeQ_c b c| * |2 * A + 1 - B| ≤ 3 * 6 :=
        mul_le_mul hQc hC
          (abs_nonneg (2 * A + 1 - B)) (by norm_num)
      _ = 18 := by norm_num
  have hsumP :
      |schurDerivativeP_b b c * B +
        schurDerivativeP_c b c * (2 * A + 1 - B)| ≤ 21 := by
    have h1 := abs_le.mp htermPb
    have h2 := abs_le.mp htermPc
    apply abs_le.mpr
    constructor
    · linarith [h1.1, h2.1]
    · linarith [h1.2, h2.2]
  have hsumQ :
      |schurDerivativeQ_b b c * B +
        schurDerivativeQ_c b c * (2 * A + 1 - B)| ≤ 21 := by
    have h1 := abs_le.mp htermQb
    have h2 := abs_le.mp htermQc
    apply abs_le.mpr
    constructor
    · linarith [h1.1, h2.1]
    · linarith [h1.2, h2.2]
  have hsecondP :
      |b ^ 2 *
        (schurDerivativeP_b b c * B +
          schurDerivativeP_c b c * (2 * A + 1 - B))| ≤
        21 * b ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
    calc
      b ^ 2 *
          |schurDerivativeP_b b c * B +
            schurDerivativeP_c b c * (2 * A + 1 - B)| ≤
        b ^ 2 * 21 :=
          mul_le_mul_of_nonneg_left hsumP (sq_nonneg b)
      _ = 21 * b ^ 2 := by ring
  have hsecondQ :
      |b ^ 2 *
        (schurDerivativeQ_b b c * B +
          schurDerivativeQ_c b c * (2 * A + 1 - B))| ≤
        21 * b ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
    calc
      b ^ 2 *
          |schurDerivativeQ_b b c * B +
            schurDerivativeQ_c b c * (2 * A + 1 - B)| ≤
        b ^ 2 * 21 :=
          mul_le_mul_of_nonneg_left hsumQ (sq_nonneg b)
      _ = 21 * b ^ 2 := by ring
  constructor
  · have hformula :
        schurNextDiagonalParameterDerivative b c A B
            (2 * A + 1 - B) - A =
          -(2 * b * B * schurDerivativeP b c) -
          b ^ 2 *
            (schurDerivativeP_b b c * B +
              schurDerivativeP_c b c * (2 * A + 1 - B)) := by
      rw [schurNextDiagonalParameterDerivative_eq b c A B
        (2 * A + 1 - B) hc hc3]
      ring
    rw [hformula]
    have h1 := abs_le.mp hfirstA
    have h2 := abs_le.mp hsecondP
    apply abs_le.mpr
    constructor
    · linarith [h1.2, h2.2]
    · linarith [h1.1, h2.1]
  · have hformula :
        schurNextOffDiagonalParameterDerivative b c B
            (2 * A + 1 - B) =
          -(2 * b * B * schurDerivativeQ b c) -
          b ^ 2 *
            (schurDerivativeQ_b b c * B +
              schurDerivativeQ_c b c * (2 * A + 1 - B)) := by
      rw [schurNextOffDiagonalParameterDerivative_eq b c B
        (2 * A + 1 - B) hc hc3]
      ring
    rw [hformula]
    have h1 := abs_le.mp hfirstB
    have h2 := abs_le.mp hsecondQ
    apply abs_le.mpr
    constructor
    · linarith [h1.2, h2.2]
    · linarith [h1.1, h2.1]


/-- Uniform rational bounds for P, Q and all four first partial
derivatives on the coarse invariant Schur state box. -/
theorem schurDerivativeFactors_coarse_box
    (b c : ℝ)
    (hbLower : -(1 / 20000 : ℝ) ≤ b)
    (hbUpper : b ≤ 0)
    (hcLower : (13 / 10 : ℝ) ≤ c)
    (hcUpper : c ≤ (33 / 25 : ℝ))
    (hc3Lower : (13 / 10 : ℝ) ≤ c + 3 * b) :
    |schurDerivativeP b c| ≤ 2 ∧
    |schurDerivativeQ b c| ≤ 1 ∧
    |schurDerivativeP_b b c| ≤ 3 ∧
    |schurDerivativeP_c b c| ≤ 3 ∧
    |schurDerivativeQ_b b c| ≤ 3 ∧
    |schurDerivativeQ_c b c| ≤ 3 := by
  have hcPos : 0 < c := by linarith
  have hc3Pos : 0 < c + 3 * b := by linarith
  have hdenPos : 0 < c * (c + 3 * b) :=
    mul_pos hcPos hc3Pos
  have hdenLower : (169 / 100 : ℝ) ≤ c * (c + 3 * b) := by
    calc
      (169 / 100 : ℝ) = (13 / 10 : ℝ) * (13 / 10 : ℝ) := by norm_num
      _ ≤ c * (13 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hcLower (by norm_num)
      _ ≤ c * (c + 3 * b) :=
        mul_le_mul_of_nonneg_left hc3Lower (le_of_lt hcPos)
  have hcbLower : 0 ≤ c + b := by linarith [hbLower, hcLower]
  have hcbUpper : c + b ≤ (33 / 25 : ℝ) := by linarith [hbUpper, hcUpper]
  have hcmLower : 0 ≤ c - b := by linarith [hcLower, hbUpper]
  have hcmUpper : c - b ≤ (33 / 25 : ℝ) + 1 / 20000 := by
    linarith [hbLower, hcUpper]
  have hPnonneg : 0 ≤ schurDerivativeP b c := by
    unfold schurDerivativeP
    exact div_nonneg
      (mul_nonneg (by norm_num) hcbLower)
      (le_of_lt hdenPos)
  have hPupper : schurDerivativeP b c ≤ 2 := by
    unfold schurDerivativeP
    apply (div_le_iff₀ hdenPos).2
    nlinarith [hcbUpper, hdenLower]
  have hP : |schurDerivativeP b c| ≤ 2 := by
    rw [abs_of_nonneg hPnonneg]
    exact hPupper
  have hQnonneg : 0 ≤ schurDerivativeQ b c := by
    unfold schurDerivativeQ
    exact div_nonneg hcmLower (le_of_lt hdenPos)
  have hQupper : schurDerivativeQ b c ≤ 1 := by
    unfold schurDerivativeQ
    apply (div_le_iff₀ hdenPos).2
    nlinarith [hcmUpper, hdenLower]
  have hQ : |schurDerivativeQ b c| ≤ 1 := by
    rw [abs_of_nonneg hQnonneg]
    exact hQupper
  have hc3SqLower : (169 / 100 : ℝ) ≤ (c + 3 * b) ^ 2 := by
    nlinarith [sq_nonneg (c + 3 * b - (13 / 10 : ℝ))]
  have hPb : |schurDerivativeP_b b c| ≤ 3 := by
    change |(-4 : ℝ) / (c + 3 * b) ^ 2| ≤ 3
    rw [abs_div, abs_of_neg (by norm_num : (-4 : ℝ) < 0),
      abs_of_pos (sq_pos_of_pos hc3Pos)]
    apply (div_le_iff₀ (sq_pos_of_pos hc3Pos)).2
    nlinarith [hc3SqLower]
  have hQb : |schurDerivativeQ_b b c| ≤ 3 := by
    simpa [schurDerivativeP_b, schurDerivativeQ_b] using hPb
  have hcbSqUpper :
      (c + b) ^ 2 ≤ (33 / 25 : ℝ) ^ 2 := by
    have hp := mul_nonneg
      (sub_nonneg.mpr hcbUpper)
      (add_nonneg hcbLower (by norm_num : 0 ≤ (33 / 25 : ℝ)))
    nlinarith [hp]
  have hbSqUpper : b ^ 2 ≤ (1 / 20000 : ℝ) ^ 2 := by
    have h1 : 0 ≤ (1 / 20000 : ℝ) - b := by linarith
    have h2 : 0 ≤ (1 / 20000 : ℝ) + b := by linarith
    have hp := mul_nonneg h1 h2
    nlinarith [hp]
  let g : ℝ := c ^ 2 + 2 * b * c + 3 * b ^ 2
  have hgNonneg : 0 ≤ g := by
    dsimp [g]
    nlinarith [sq_nonneg (c + b)]
  have hgUpper : g ≤ 2 := by
    dsimp [g]
    nlinarith [hcbSqUpper, hbSqUpper]
  have hcSqLower : (169 / 100 : ℝ) ≤ c ^ 2 := by
    nlinarith [sq_nonneg (c - (13 / 10 : ℝ))]
  have hDLower : (2 : ℝ) ≤ c ^ 2 * (c + 3 * b) ^ 2 := by
    have hp := mul_nonneg
      (sub_nonneg.mpr hcSqLower)
      (sub_nonneg.mpr hc3SqLower)
    nlinarith [hp]
  have hDPos : 0 < c ^ 2 * (c + 3 * b) ^ 2 := by
    positivity
  have hPcEq :
      |schurDerivativeP_c b c| =
        (2 * g) / (c ^ 2 * (c + 3 * b) ^ 2) := by
    simp [schurDerivativeP_c, g, abs_div, abs_mul,
      abs_of_nonneg hgNonneg, abs_of_pos hDPos]
  have hPc : |schurDerivativeP_c b c| ≤ 3 := by
    rw [hPcEq]
    apply (div_le_iff₀ hDPos).2
    nlinarith [hgUpper, hDLower]
  let m : ℝ := -c ^ 2 + 2 * b * c + 3 * b ^ 2
  have hmFactor : m = -(c - 3 * b) * (c + b) := by
    dsimp [m]
    ring
  have hfactor1Lower : 0 ≤ c - 3 * b := by linarith [hcLower, hbUpper]
  have hfactor1Upper : c - 3 * b ≤ (4 / 3 : ℝ) := by
    linarith [hcUpper, hbLower]
  have hfactor2Upper : c + b ≤ (4 / 3 : ℝ) := by
    linarith [hcUpper]
  have hfactorProduct :
      (c - 3 * b) * (c + b) ≤ 2 := by
    calc
      (c - 3 * b) * (c + b) ≤
          (4 / 3 : ℝ) * (4 / 3 : ℝ) :=
        mul_le_mul hfactor1Upper hfactor2Upper
          hcbLower (by norm_num)
      _ ≤ 2 := by norm_num
  have hmLower : -2 ≤ m := by
    rw [hmFactor]
    nlinarith [hfactorProduct]
  have hmUpper : m ≤ 2 := by
    rw [hmFactor]
    calc
      -(c - 3 * b) * (c + b) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hfactor1Lower) hcbLower
      _ ≤ 2 := by norm_num
  have hmAbs : |m| ≤ 2 := abs_le.mpr ⟨hmLower, hmUpper⟩
  have hQcEq :
      |schurDerivativeQ_c b c| =
        |m| / (c ^ 2 * (c + 3 * b) ^ 2) := by
    simp [schurDerivativeQ_c, m, abs_div, abs_of_pos hDPos]
  have hQc : |schurDerivativeQ_c b c| ≤ 3 := by
    rw [hQcEq]
    apply (div_le_iff₀ hDPos).2
    calc
      |m| ≤ 2 := hmAbs
      _ ≤ 3 * (c ^ 2 * (c + 3 * b) ^ 2) := by
        calc
          (2 : ℝ) ≤ 3 * 2 := by norm_num
          _ ≤ 3 * (c ^ 2 * (c + 3 * b) ^ 2) :=
            mul_le_mul_of_nonneg_left hDLower (by norm_num)
  exact ⟨hP, hQ, hPb, hPc, hQb, hQc⟩


/-- The six rational derivative-factor bounds hold at every state
of the original bootstrap trajectory from level three onward. -/
theorem schurDerivativeFactors_bootstrap_tail
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper)
    (n : ℕ) :
    |schurDerivativeP
        (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).1
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2 lam)| ≤ 2 ∧
    |schurDerivativeQ
        (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).1
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2 lam)| ≤ 1 ∧
    |schurDerivativeP_b
        (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).1
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2 lam)| ≤ 3 ∧
    |schurDerivativeP_c
        (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).1
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2 lam)| ≤ 3 ∧
    |schurDerivativeQ_b
        (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).1
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2 lam)| ≤ 3 ∧
    |schurDerivativeQ_c
        (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).1
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2 lam)| ≤ 3 := by
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (1309 / 1000 : ℝ) ≤ lam :=
    le_trans hwindow.1 hlam.1
  have hlamUpper : lam ≤ (131 / 100 : ℝ) :=
    le_trans hlam.2 hwindow.2.2.2
  let s3 : ℝ × ℝ :=
    schurBoundaryTrajectory lam (2 - lam, 1) 3
  have hstart := schurBootstrap_levelThree_state_box lam hlam
  have hstate :=
    schurBoundaryTrajectory_coarse_state_box
      lam s3.1 s3.2 hstart.1 hstart.2.1 hstart.2.2
      hlamLower hlamUpper n
  have hstateOriginal :
      |(schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).1| ≤
          (1 / 400 : ℝ) ∧
        -(1 / 20000 : ℝ) ≤
          (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2 ∧
        (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2 ≤ 0 := by
    rw [schurBoundaryTrajectory_add lam (2 - lam, 1) 3 n]
    simpa [s3] using hstate
  let a : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).1
  let b : ℝ :=
    (schurBoundaryTrajectory lam (2 - lam, 1) (3 + n)).2
  let c : ℝ := schurMidpointPivot a b lam
  have hab : |a| ≤ (1 / 400 : ℝ) ∧
      -(1 / 20000 : ℝ) ≤ b ∧ b ≤ 0 := by
    simpa [a, b] using hstateOriginal
  have hcLower : (13 / 10 : ℝ) ≤ c := by
    dsimp [c, schurMidpointPivot]
    nlinarith [abs_le.mp hab.1, hab.2.2, hlamLower]
  have hcUpper : c ≤ (33 / 25 : ℝ) := by
    dsimp [c, schurMidpointPivot]
    nlinarith [abs_le.mp hab.1, hab.2.1, hlamUpper]
  have hc3Lower : (13 / 10 : ℝ) ≤ c + 3 * b := by
    dsimp [c, schurMidpointPivot]
    nlinarith [abs_le.mp hab.1, hab.2.1, hlamLower]
  have hfactor :=
    schurDerivativeFactors_coarse_box
      b c hab.2.1 hab.2.2 hcLower hcUpper hc3Lower
  simpa [a, b, c] using hfactor


/-- Derivative-factor bounds on a wider box covering the two
finite prefix transitions and the invariant tail. -/
theorem schurDerivativeFactors_bridge_box
    (b c : ℝ)
    (hbLower : -(9 / 100 : ℝ) ≤ b)
    (hbUpper : b ≤ 0)
    (hcLower : (13 / 10 : ℝ) ≤ c)
    (hcUpper : c ≤ (3 / 2 : ℝ))
    (hc3Lower : (1159 / 1000 : ℝ) ≤ c + 3 * b)
    (hdenLower : (8 / 5 : ℝ) ≤ c * (c + 3 * b))
    (hcmUpper : c - b ≤ (8 / 5 : ℝ)) :
    |schurDerivativeP b c| ≤ 2 ∧
    |schurDerivativeQ b c| ≤ 1 ∧
    |schurDerivativeP_b b c| ≤ 3 ∧
    |schurDerivativeP_c b c| ≤ 3 ∧
    |schurDerivativeQ_b b c| ≤ 3 ∧
    |schurDerivativeQ_c b c| ≤ 3 := by
  have hcPos : 0 < c := by linarith
  have hc3Pos : 0 < c + 3 * b := by linarith
  have hdenPos : 0 < c * (c + 3 * b) :=
    mul_pos hcPos hc3Pos
  have hcbLower : 0 ≤ c + b := by linarith
  have hcbUpper : c + b ≤ (3 / 2 : ℝ) := by linarith
  have hcmLower : 0 ≤ c - b := by linarith
  have hPnonneg : 0 ≤ schurDerivativeP b c := by
    unfold schurDerivativeP
    exact div_nonneg
      (mul_nonneg (by norm_num) hcbLower)
      (le_of_lt hdenPos)
  have hPupper : schurDerivativeP b c ≤ 2 := by
    unfold schurDerivativeP
    apply (div_le_iff₀ hdenPos).2
    have hn : 2 * (c + b) ≤ 3 := by linarith
    have hd : 3 ≤ 2 * (c * (c + 3 * b)) := by
      nlinarith [hdenLower]
    exact le_trans hn hd
  have hP : |schurDerivativeP b c| ≤ 2 := by
    rw [abs_of_nonneg hPnonneg]
    exact hPupper
  have hQnonneg : 0 ≤ schurDerivativeQ b c := by
    unfold schurDerivativeQ
    exact div_nonneg hcmLower (le_of_lt hdenPos)
  have hQupper : schurDerivativeQ b c ≤ 1 := by
    unfold schurDerivativeQ
    apply (div_le_iff₀ hdenPos).2
    exact le_trans hcmUpper (by
      simpa only [one_mul] using hdenLower)
  have hQ : |schurDerivativeQ b c| ≤ 1 := by
    rw [abs_of_nonneg hQnonneg]
    exact hQupper

  have hdSqLower :
      (1159 / 1000 : ℝ) ^ 2 ≤ (c + 3 * b) ^ 2 := by
    nlinarith [sq_nonneg (c + 3 * b - (1159 / 1000 : ℝ))]
  have hdSqPos : 0 < (c + 3 * b) ^ 2 :=
    sq_pos_of_pos hc3Pos
  have hPb : |schurDerivativeP_b b c| ≤ 3 := by
    change |(-4 : ℝ) / (c + 3 * b) ^ 2| ≤ 3
    rw [abs_div, abs_of_neg (by norm_num : (-4 : ℝ) < 0),
      abs_of_pos hdSqPos]
    apply (div_le_iff₀ hdSqPos).2
    nlinarith [hdSqLower]
  have hQb : |schurDerivativeQ_b b c| ≤ 3 := by
    simpa [schurDerivativeP_b, schurDerivativeQ_b] using hPb

  have hcSqLower :
      (13 / 10 : ℝ) ^ 2 ≤ c ^ 2 := by
    nlinarith [sq_nonneg (c - (13 / 10 : ℝ))]
  have hDLower :
      (11 / 5 : ℝ) ≤ c ^ 2 * (c + 3 * b) ^ 2 := by
    calc
      (11 / 5 : ℝ) ≤
          (13 / 10 : ℝ) ^ 2 * (1159 / 1000 : ℝ) ^ 2 := by norm_num
      _ ≤ c ^ 2 * (1159 / 1000 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcSqLower (sq_nonneg _)
      _ ≤ c ^ 2 * (c + 3 * b) ^ 2 :=
        mul_le_mul_of_nonneg_left hdSqLower (sq_nonneg c)
  have hDPos : 0 < c ^ 2 * (c + 3 * b) ^ 2 := by positivity
  have hDgeTwo :
      (2 : ℝ) ≤ c ^ 2 * (c + 3 * b) ^ 2 := by
    linarith [hDLower]

  have hbSqUpper : b ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by
    nlinarith [hbLower, hbUpper]
  have hcbSqUpper :
      (c + b) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    have hp := mul_nonneg
      (sub_nonneg.mpr hcbUpper)
      (by positivity : 0 ≤ (3 / 2 : ℝ) + (c + b))
    nlinarith [hp]
  let g : ℝ := c ^ 2 + 2 * b * c + 3 * b ^ 2
  have hgNonneg : 0 ≤ g := by
    dsimp [g]
    nlinarith [sq_nonneg (c + b)]
  have hgUpper : g ≤ 3 := by
    dsimp [g]
    nlinarith [hcbSqUpper, hbSqUpper]
  have hPcEq :
      |schurDerivativeP_c b c| =
        (2 * g) / (c ^ 2 * (c + 3 * b) ^ 2) := by
    simp [schurDerivativeP_c, g, abs_div,
      abs_of_nonneg hgNonneg, abs_of_pos hDPos]
  have hPc : |schurDerivativeP_c b c| ≤ 3 := by
    rw [hPcEq]
    apply (div_le_iff₀ hDPos).2
    calc
      2 * g ≤ 6 := by nlinarith [hgUpper]
      _ ≤ 3 * (c ^ 2 * (c + 3 * b) ^ 2) := by
        calc
          (6 : ℝ) = 3 * 2 := by ring
          _ ≤ 3 * (c ^ 2 * (c + 3 * b) ^ 2) :=
            mul_le_mul_of_nonneg_left hDgeTwo (by norm_num)

  let m : ℝ := -c ^ 2 + 2 * b * c + 3 * b ^ 2
  have hmFactor : m = -(c - 3 * b) * (c + b) := by
    dsimp [m]
    ring
  have hfactor1Lower : 0 ≤ c - 3 * b := by linarith
  have hfactor1Upper : c - 3 * b ≤ (9 / 5 : ℝ) := by
    nlinarith [hbLower, hcUpper]
  have hfactorProductNonneg :
      0 ≤ (c - 3 * b) * (c + b) :=
    mul_nonneg hfactor1Lower hcbLower
  have hfactorProductUpper :
      (c - 3 * b) * (c + b) ≤ (27 / 10 : ℝ) := by
    calc
      (c - 3 * b) * (c + b) ≤
          (9 / 5 : ℝ) * (c + b) :=
        mul_le_mul_of_nonneg_right hfactor1Upper hcbLower
      _ ≤ (9 / 5 : ℝ) * (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hcbUpper (by norm_num)
      _ = (27 / 10 : ℝ) := by norm_num
  have hmAbs : |m| ≤ 3 := by
    calc
      |m| = |-(c - 3 * b) * (c + b)| := by rw [hmFactor]
      _ = (c - 3 * b) * (c + b) := by
        rw [abs_mul, abs_neg,
          abs_of_nonneg hfactor1Lower,
          abs_of_nonneg hcbLower]
      _ ≤ 27 / 10 := hfactorProductUpper
      _ ≤ 3 := by norm_num
  have hQcEq :
      |schurDerivativeQ_c b c| =
        |m| / (c ^ 2 * (c + 3 * b) ^ 2) := by
    simp [schurDerivativeQ_c, m, abs_div, abs_of_pos hDPos]
  have hDgeOne :
      (1 : ℝ) ≤ c ^ 2 * (c + 3 * b) ^ 2 := by
    linarith [hDLower]
  have hQc : |schurDerivativeQ_c b c| ≤ 3 := by
    rw [hQcEq]
    apply (div_le_iff₀ hDPos).2
    calc
      |m| ≤ 3 := hmAbs
      _ = 3 * 1 := by ring
      _ ≤ 3 * (c ^ 2 * (c + 3 * b) ^ 2) :=
        mul_le_mul_of_nonneg_left hDgeOne (by norm_num)
  exact ⟨hP, hQ, hPb, hPc, hQb, hQc⟩


/-- The derivative factors are bounded at the level-one state
throughout the bootstrap parameter interval. -/
theorem schurDerivativeFactors_levelOne
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    |schurDerivativeP
        (schurBoundaryTrajectory lam (2 - lam, 1) 1).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) 1).1
          (schurBoundaryTrajectory lam (2 - lam, 1) 1).2 lam)| ≤ 2 ∧
    |schurDerivativeQ
        (schurBoundaryTrajectory lam (2 - lam, 1) 1).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) 1).1
          (schurBoundaryTrajectory lam (2 - lam, 1) 1).2 lam)| ≤ 1 ∧
    |schurDerivativeP_b
        (schurBoundaryTrajectory lam (2 - lam, 1) 1).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) 1).1
          (schurBoundaryTrajectory lam (2 - lam, 1) 1).2 lam)| ≤ 3 ∧
    |schurDerivativeP_c
        (schurBoundaryTrajectory lam (2 - lam, 1) 1).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) 1).1
          (schurBoundaryTrajectory lam (2 - lam, 1) 1).2 lam)| ≤ 3 ∧
    |schurDerivativeQ_b
        (schurBoundaryTrajectory lam (2 - lam, 1) 1).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) 1).1
          (schurBoundaryTrajectory lam (2 - lam, 1) 1).2 lam)| ≤ 3 ∧
    |schurDerivativeQ_c
        (schurBoundaryTrajectory lam (2 - lam, 1) 1).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) 1).1
          (schurBoundaryTrajectory lam (2 - lam, 1) 1).2 lam)| ≤ 3 := by
  let a : ℝ := (schurBoundaryTrajectory lam (2 - lam, 1) 1).1
  let b : ℝ := (schurBoundaryTrajectory lam (2 - lam, 1) 1).2
  let c : ℝ := schurMidpointPivot a b lam
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (130912 / 100000 : ℝ) ≤ lam := by
    calc
      (130912 / 100000 : ℝ) ≤ schurBootstrapLambdaLower := by
        norm_num [schurBootstrapLambdaLower]
      _ ≤ lam := hlam.1
  have hlamUpper : lam ≤ (130914 / 100000 : ℝ) := by
    calc
      lam ≤ schurBootstrapLambdaUpper := hlam.2
      _ ≤ (130914 / 100000 : ℝ) := by
        norm_num [schurBootstrapLambdaUpper]
  have hlevel := schurBootstrap_levelOne_state_box lam hlam
  have haLower : (12356 / 10 ^ 6 : ℝ) ≤ a := by
    have h := hlevel.1.1
    simpa [a] using le_trans
      (by norm_num :
        (12356 / 10 ^ 6 : ℝ) ≤
          (1235695422588800493636603471580679174544749349869 /
            10 ^ 50 : ℝ)) h
  have haUpper : a ≤ (12357 / 10 ^ 6 : ℝ) := by
    have h := hlevel.1.2
    simpa [a] using le_trans h
      (by norm_num :
        (1235695422588800493636603471580679433299227360878 /
          10 ^ 50 : ℝ) ≤ (12357 / 10 ^ 6 : ℝ))
  have hbLower : -(9 / 100 : ℝ) ≤ b := by
    have h := hlevel.2.1
    simpa [b] using le_trans
      (by norm_num :
        -(9 / 100 : ℝ) ≤
          -(8710298126456400450881962728061450813934618792872 /
            10 ^ 50 : ℝ)) h
  have hbPreciseLower :
      -(8711 / 100000 : ℝ) ≤ b := by
    have h := hlevel.2.1
    simpa [b] using le_trans
      (by norm_num :
        -(8711 / 100000 : ℝ) ≤
          -(8710298126456400450881962728061450813934618792872 /
            10 ^ 50 : ℝ)) h
  have hbPreciseUpper :
      b ≤ -(8710 / 100000 : ℝ) := by
    have h := hlevel.2.2
    simpa [b] using le_trans h
      (by norm_num :
        -(8710298126456400450881962728061450802735668500291 /
          10 ^ 50 : ℝ) ≤ -(8710 / 100000 : ℝ))
  have hbUpper : b ≤ 0 := le_trans hlevel.2.2 (by norm_num)
  have hcLower : (142 / 100 : ℝ) ≤ c := by
    dsimp [c, schurMidpointPivot]
    nlinarith [haLower, hlamLower, hbPreciseUpper]
  have hcUpper : c ≤ (143 / 100 : ℝ) := by
    dsimp [c, schurMidpointPivot]
    nlinarith [haUpper, hlamUpper, hbPreciseLower]
  have hc3Lower : (1159 / 1000 : ℝ) ≤ c + 3 * b := by
    dsimp [c, schurMidpointPivot]
    nlinarith [haLower, hlamLower, hbPreciseLower]
  have hdenLower : (8 / 5 : ℝ) ≤ c * (c + 3 * b) := by
    calc
      (8 / 5 : ℝ) ≤
          (142 / 100 : ℝ) * (1159 / 1000 : ℝ) := by norm_num
      _ ≤ c * (1159 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right hcLower (by norm_num)
      _ ≤ c * (c + 3 * b) :=
        mul_le_mul_of_nonneg_left hc3Lower (by linarith)
  have hcmUpper : c - b ≤ (8 / 5 : ℝ) := by
    linarith [hcUpper, hbPreciseLower]
  have h := schurDerivativeFactors_bridge_box
    b c hbLower hbUpper
    (by linarith : (13 / 10 : ℝ) ≤ c)
    (by linarith : c ≤ (3 / 2 : ℝ))
    hc3Lower hdenLower hcmUpper
  simpa [a, b, c] using h


/-- The derivative factors are bounded at the level-two state
throughout the bootstrap parameter interval. -/
theorem schurDerivativeFactors_levelTwo
    (lam : ℝ)
    (hlam : lam ∈ Set.Icc schurBootstrapLambdaLower
      schurBootstrapLambdaUpper) :
    |schurDerivativeP
        (schurBoundaryTrajectory lam (2 - lam, 1) 2).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) 2).1
          (schurBoundaryTrajectory lam (2 - lam, 1) 2).2 lam)| ≤ 2 ∧
    |schurDerivativeQ
        (schurBoundaryTrajectory lam (2 - lam, 1) 2).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) 2).1
          (schurBoundaryTrajectory lam (2 - lam, 1) 2).2 lam)| ≤ 1 ∧
    |schurDerivativeP_b
        (schurBoundaryTrajectory lam (2 - lam, 1) 2).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) 2).1
          (schurBoundaryTrajectory lam (2 - lam, 1) 2).2 lam)| ≤ 3 ∧
    |schurDerivativeP_c
        (schurBoundaryTrajectory lam (2 - lam, 1) 2).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) 2).1
          (schurBoundaryTrajectory lam (2 - lam, 1) 2).2 lam)| ≤ 3 ∧
    |schurDerivativeQ_b
        (schurBoundaryTrajectory lam (2 - lam, 1) 2).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) 2).1
          (schurBoundaryTrajectory lam (2 - lam, 1) 2).2 lam)| ≤ 3 ∧
    |schurDerivativeQ_c
        (schurBoundaryTrajectory lam (2 - lam, 1) 2).2
        (schurMidpointPivot
          (schurBoundaryTrajectory lam (2 - lam, 1) 2).1
          (schurBoundaryTrajectory lam (2 - lam, 1) 2).2 lam)| ≤ 3 := by
  let a : ℝ := (schurBoundaryTrajectory lam (2 - lam, 1) 2).1
  let b : ℝ := (schurBoundaryTrajectory lam (2 - lam, 1) 2).2
  let c : ℝ := schurMidpointPivot a b lam
  have hwindow := schurBootstrapEndpoints_in_parameter_window
  have hlamLower : (130912 / 100000 : ℝ) ≤ lam := by
    calc
      (130912 / 100000 : ℝ) ≤ schurBootstrapLambdaLower := by
        norm_num [schurBootstrapLambdaLower]
      _ ≤ lam := hlam.1
  have hlamUpper : lam ≤ (130914 / 100000 : ℝ) := by
    calc
      lam ≤ schurBootstrapLambdaUpper := hlam.2
      _ ≤ (130914 / 100000 : ℝ) := by
        norm_num [schurBootstrapLambdaUpper]
  have hlevel := schurBootstrap_levelTwo_state_box lam hlam
  have haBounds : |a| ≤ (1 / 1000 : ℝ) := by
    simpa [a] using hlevel.1
  have hbLower : -(7 / 1000 : ℝ) ≤ b := by
    simpa [b] using hlevel.2.1
  have hbUpper : b ≤ 0 := by
    simpa [b] using hlevel.2.2
  have haLower : -(1 / 1000 : ℝ) ≤ a :=
    (abs_le.mp haBounds).1
  have haUpper : a ≤ (1 / 1000 : ℝ) :=
    (abs_le.mp haBounds).2
  have hcLower : (13 / 10 : ℝ) ≤ c := by
    dsimp [c, schurMidpointPivot]
    nlinarith [haLower, hbUpper, hlamLower]
  have hcUpper : c ≤ (132 / 100 : ℝ) := by
    dsimp [c, schurMidpointPivot]
    nlinarith [haUpper, hbLower, hlamUpper]
  have hc3Lower : (129 / 100 : ℝ) ≤ c + 3 * b := by
    dsimp [c, schurMidpointPivot]
    nlinarith [haLower, hbLower, hlamLower]
  have hdenLower : (8 / 5 : ℝ) ≤ c * (c + 3 * b) := by
    calc
      (8 / 5 : ℝ) ≤ (13 / 10 : ℝ) * (129 / 100 : ℝ) := by norm_num
      _ ≤ c * (129 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right hcLower (by norm_num)
      _ ≤ c * (c + 3 * b) :=
        mul_le_mul_of_nonneg_left hc3Lower (by linarith)
  have hcmUpper : c - b ≤ (8 / 5 : ℝ) := by
    nlinarith [hcUpper, hbLower]
  have h := schurDerivativeFactors_bridge_box
    b c
    (by linarith : -(9 / 100 : ℝ) ≤ b)
    hbUpper
    (by linarith : (13 / 10 : ℝ) ≤ c)
    (by linarith : c ≤ (3 / 2 : ℝ))
    (by linarith : (1159 / 1000 : ℝ) ≤ c + 3 * b)
    hdenLower hcmUpper
  simpa [a, b, c] using h

end PhiGenesis.SpectralGap
