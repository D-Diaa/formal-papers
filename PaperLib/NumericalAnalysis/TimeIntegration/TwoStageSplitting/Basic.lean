module

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Two-Stage Symmetric Splitting Integrators, Stability Intervals, and BCSS Bound

Foundational theory of the one-parameter family of two-stage palindromic splitting integrators
$\psi_h(b) = \varphi_{b h}^B \circ \varphi_{h / 2}^A \circ \varphi_{(1 - 2 b) h}^B \circ
\varphi_{h / 2}^A \circ \varphi_{b h}^B$ on separable Hamiltonian and oscillatory systems
(McLachlan 1995; Blanes–Casas–Sanz-Serna 2014):

1. **Stage weights, half-step factorization, and FSAL force reuse**:
   `NumericalAnalysis.twoStageWeights`, `NumericalAnalysis.twoStageHalf1Weights`,
   `NumericalAnalysis.twoStageHalf2Weights`, consistency, palindromic time-reversibility,
   symplecticity via `SeparableSplitting`, exact $b = 1 / 4$ equivalence to two velocity-Verlet
   substeps of size $h / 2$, and `NumericalAnalysis.twoStageFusedWeights` proving that $I \ge 1$
   steps require only $2 I + 1$ kick evaluations (First Same As Last).
2. **Standard harmonic oscillator propagator and sharp stability intervals**:
   `NumericalAnalysis.twoStageOscillatorMatrix`, closed-form entries $(A_h, B_h, -C_h)$,
   unit determinant, time-reversal conjugation, exact $I$-step trigonometric power formula,
   stability limit `NumericalAnalysis.twoStageStabilityLimit` uniquely maximized at $b = 1 / 4$
   with length $4$, uniform orbit boundedness on $(0, \mathrm{stab}(b))$, period-$2$ removable
   resonance $M = -I_2$ at $(2\sqrt{2}, 1/4)$, and Jordan-block / exponential instability at and
   beyond the stability threshold.
3. **BCSS energy-error bound $\rho(h, b)$ and separation witnesses**:
   `NumericalAnalysis.bcssRhoReal`, `NumericalAnalysis.bcssRhoRaw`, and
   `NumericalAnalysis.bcssRho` (resolving the removable singularity at $(2\sqrt{2}, 1/4)$),
   nonnegativity, strict monotonicity and continuity on the stable regime, blowup at and beyond
   `twoStageStabilityLimit`, and concrete instability separation witnesses.

## Main declarations

- `NumericalAnalysis.twoStageWeights`, `NumericalAnalysis.twoStageHalf1Weights`,
  `NumericalAnalysis.twoStageHalf2Weights`, `NumericalAnalysis.twoStageFusedWeights`,
  `NumericalAnalysis.isConsistentWeights_twoStageWeights`,
  `NumericalAnalysis.isTimeSymmetricWeights_twoStageWeights`,
  `NumericalAnalysis.splittingStep_twoStageWeights_neg_self`,
  `NumericalAnalysis.isSymplecticFDerivAt_twoStageWeights`,
  `NumericalAnalysis.splittingStep_twoStageWeights_eq_half_comp`,
  `NumericalAnalysis.splittingStep_twoStageWeights_quarter`,
  `NumericalAnalysis.kickCount_twoStageFusedWeights`,
  `NumericalAnalysis.driftCount_twoStageFusedWeights`,
  `NumericalAnalysis.splittingStep_twoStageFusedWeights`.
- `NumericalAnalysis.twoStageOscA`, `NumericalAnalysis.twoStageOscB`,
  `NumericalAnalysis.twoStageOscC`, `NumericalAnalysis.twoStageStabilityDenom`,
  `NumericalAnalysis.twoStageOscillatorMatrix`, `NumericalAnalysis.twoStageOscillatorStep`,
  `NumericalAnalysis.twoStageOscillatorStep_eq_splittingStep`,
  `NumericalAnalysis.det_twoStageOscillatorMatrix`,
  `NumericalAnalysis.twoStageOscillatorMatrix_pow_of_abs_lt_one`,
  `NumericalAnalysis.twoStageOscillatorMatrix_pow_bounded`,
  `NumericalAnalysis.twoStageOscillatorMatrix_unbounded_of_neg`,
  `NumericalAnalysis.twoStageOscillatorMatrix_unbounded_of_eq_zero`,
  `NumericalAnalysis.twoStageStabilityLimit`,
  `NumericalAnalysis.twoStageStabilityLimit_le_four`,
  `NumericalAnalysis.twoStageOscillatorMatrix_quarter_pow_bounded`,
  `NumericalAnalysis.twoStageOscillatorMatrix_quarter_four_unbounded`,
  `NumericalAnalysis.twoStageOscillatorMatrix_pow_bounded_of_lt_limit`,
  `NumericalAnalysis.twoStageOscillatorMatrix_stabilityLimit_unbounded`.
- `NumericalAnalysis.bcssRhoReal`, `NumericalAnalysis.bcssRhoRaw`, `NumericalAnalysis.bcssRho`,
  `NumericalAnalysis.bcssRho_eq_bcssRhoRaw_of_pos`, `NumericalAnalysis.div_two_mul_eq_bcssRhoReal`,
  `NumericalAnalysis.bcssRho_quarter_two_sqrt_two`,
  `NumericalAnalysis.bcssRho_eq_top_at_stabilityLimit`,
  `NumericalAnalysis.exists_lt_bcssRho_eq_top_of_gt_limit`,
  `NumericalAnalysis.strictMonoOn_bcssRhoReal_quarter`,
  `NumericalAnalysis.continuousOn_bcssRhoReal_quarter`,
  `NumericalAnalysis.continuousOn_bcssRhoReal_Ico_limit`,
  `NumericalAnalysis.continuousOn_bcssRhoReal_of_lt`,
  `NumericalAnalysis.exists_twoStage_stability_separation_witness`.
-/

@[expose] public section

open Matrix Real Set
open scoped InnerProductSpace Topology

namespace NumericalAnalysis

/-! ### 1. Two-Stage Splitting Weights, Half-Step Factorization, and FSAL Kick Fusion -/

section StageWeights

/-- Stage weight list for the two-stage palindromic splitting scheme
$\psi_h(b) = \varphi_{b h}^B \circ \varphi_{h/2}^A \circ \varphi_{(1 - 2b) h}^B \circ
\varphi_{h/2}^A \circ \varphi_{b h}^B$. -/
noncomputable def twoStageWeights (b : ℝ) : List (ℝ ⊕ ℝ) :=
  [Sum.inr b, Sum.inl (1 / 2), Sum.inr (1 - 2 * b), Sum.inl (1 / 2), Sum.inr b]

lemma twoStageWeights_def (b : ℝ) :
    twoStageWeights b =
      [Sum.inr b, Sum.inl (1 / 2), Sum.inr (1 - 2 * b), Sum.inl (1 / 2), Sum.inr b] := rfl

/-- First half-step weight list $\varphi_{(1/2 - b) h}^B \circ \varphi_{h/2}^A \circ
\varphi_{b h}^B$. -/
noncomputable def twoStageHalf1Weights (b : ℝ) : List (ℝ ⊕ ℝ) :=
  [Sum.inr b, Sum.inl (1 / 2), Sum.inr (1 / 2 - b)]

lemma twoStageHalf1Weights_def (b : ℝ) :
    twoStageHalf1Weights b = [Sum.inr b, Sum.inl (1 / 2), Sum.inr (1 / 2 - b)] := rfl

/-- Second half-step weight list $\varphi_{b h}^B \circ \varphi_{h/2}^A \circ
\varphi_{(1/2 - b) h}^B$. -/
noncomputable def twoStageHalf2Weights (b : ℝ) : List (ℝ ⊕ ℝ) :=
  [Sum.inr (1 / 2 - b), Sum.inl (1 / 2), Sum.inr b]

lemma twoStageHalf2Weights_def (b : ℝ) :
    twoStageHalf2Weights b = [Sum.inr (1 / 2 - b), Sum.inl (1 / 2), Sum.inr b] := rfl

/-- The two-stage splitting weights are first-order consistent for every real parameter `b`. -/
theorem isConsistentWeights_twoStageWeights (b : ℝ) :
    SeparableSplitting.IsConsistentWeights (twoStageWeights b) := by
  rw [SeparableSplitting.isConsistentWeights_iff, twoStageWeights_def]
  constructor <;> simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id_eq,
    List.sum_cons, List.sum_nil] <;> ring

/-- The two-stage splitting weights are palindromic (time-symmetric) for every real `b`. -/
theorem isTimeSymmetricWeights_twoStageWeights (b : ℝ) :
    SeparableSplitting.IsTimeSymmetricWeights (twoStageWeights b) := by
  rw [SeparableSplitting.isTimeSymmetricWeights_iff, twoStageWeights_def]; rfl

@[simp, grind =] theorem reverse_twoStageHalf1Weights (b : ℝ) :
    (twoStageHalf1Weights b).reverse = twoStageHalf2Weights b := rfl

@[simp, grind =] theorem reverse_twoStageHalf2Weights (b : ℝ) :
    (twoStageHalf2Weights b).reverse = twoStageHalf1Weights b := rfl

/-- Exact time-reversibility of the two-stage splitting step for any drift/kick pair. -/
theorem splittingStep_twoStageWeights_neg_self {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P) (b h : ℝ) (z : P × Q) :
    SeparableSplitting.splittingStep drift kick (twoStageWeights b) (-h)
      (SeparableSplitting.splittingStep drift kick (twoStageWeights b) h z) = z :=
  (isTimeSymmetricWeights_twoStageWeights b).splittingStep_neg_self drift kick h z

/-- Symplecticity of the two-stage splitting map on inner-product phase spaces `E × E`. -/
theorem isSymplecticFDerivAt_twoStageWeights {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {drift kick : E → E}
    (hdrift : ∀ p : E, ∃ L_d : E →L[ℝ] E, HasFDerivAt drift L_d p ∧
      ∀ u v : E, ⟪L_d u, v⟫_ℝ = ⟪u, L_d v⟫_ℝ)
    (hkick : ∀ q : E, ∃ L_k : E →L[ℝ] E, HasFDerivAt kick L_k q ∧
      ∀ u v : E, ⟪L_k u, v⟫_ℝ = ⟪u, L_k v⟫_ℝ)
    (b h : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt
      (SeparableSplitting.splittingStep drift kick (twoStageWeights b) h) z :=
  SeparableSplitting.isSymplecticFDerivAt_splittingStep hdrift hkick (twoStageWeights b) h z

/-- Half-step factorization of `twoStageWeights b`: fusing the middle two kicks of weight
`1/2 - b` recovers `twoStageWeights b`. -/
theorem splittingStep_twoStageWeights_eq_half_comp {P Q : Type*} [AddCommMonoid P]
    [AddCommMonoid Q] [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P)
    (b h : ℝ) (z : P × Q) :
    SeparableSplitting.splittingStep drift kick (twoStageWeights b) h z =
      SeparableSplitting.splittingStep drift kick (twoStageHalf2Weights b) h
        (SeparableSplitting.splittingStep drift kick (twoStageHalf1Weights b) h z) := by
  rw [twoStageWeights_def, twoStageHalf1Weights_def, twoStageHalf2Weights_def]
  simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
    SeparableSplitting.elemStage_inl, SeparableSplitting.elemStage_inr]
  rw [SeparableSplitting.kickStep_kickStep]
  congr 1; rw [show (1 / 2 - b) * h + (1 / 2 - b) * h = (1 - 2 * b) * h by ring]

/-- At `b = 1 / 4`, the first half-step equals one velocity-Verlet step of step size `h / 2`. -/
theorem splittingStep_twoStageHalf1_quarter {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P) (h : ℝ) (z : P × Q) :
    SeparableSplitting.splittingStep drift kick (twoStageHalf1Weights (1 / 4)) h z =
      SeparableSplitting.splittingStep drift kick SeparableSplitting.leapfrogKDKWeights
        (h / 2) z := by
  rw [twoStageHalf1Weights_def, SeparableSplitting.leapfrogKDKWeights_def]
  simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
    SeparableSplitting.elemStage_inl, SeparableSplitting.elemStage_inr]
  rw [show (1 / 4 : ℝ) * h = 1 / 2 * (h / 2) by ring, show (1 / 2 : ℝ) * h = 1 * (h / 2) by ring,
    show (1 / 2 - 1 / 4 : ℝ) * h = 1 / 2 * (h / 2) by ring]

/-- At `b = 1 / 4`, the second half-step also coincides with velocity Verlet of step `h / 2`. -/
theorem splittingStep_twoStageHalf2_quarter {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P) (h : ℝ) (z : P × Q) :
    SeparableSplitting.splittingStep drift kick (twoStageHalf2Weights (1 / 4)) h z =
      SeparableSplitting.splittingStep drift kick SeparableSplitting.leapfrogKDKWeights
        (h / 2) z := by
  rw [twoStageHalf2Weights_def, SeparableSplitting.leapfrogKDKWeights_def]
  simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
    SeparableSplitting.elemStage_inl, SeparableSplitting.elemStage_inr]
  rw [show (1 / 2 - 1 / 4 : ℝ) * h = 1 / 2 * (h / 2) by ring,
    show (1 / 2 : ℝ) * h = 1 * (h / 2) by ring, show (1 / 4 : ℝ) * h = 1 / 2 * (h / 2) by ring]

/-- At `b = 1 / 4`, one step of the two-stage method equals two velocity-Verlet steps of step
length `h / 2`. -/
theorem splittingStep_twoStageWeights_quarter {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P) (h : ℝ) (z : P × Q) :
    SeparableSplitting.splittingStep drift kick (twoStageWeights (1 / 4)) h z =
      (SeparableSplitting.splittingStep drift kick
        SeparableSplitting.leapfrogKDKWeights (h / 2))^[2] z := by
  rw [splittingStep_twoStageWeights_eq_half_comp, splittingStep_twoStageHalf1_quarter,
    splittingStep_twoStageHalf2_quarter]; rfl

/-- FSAL-fused stage sequence for `I` consecutive steps of `twoStageWeights b`, reducing kick
evaluations from `3 * I` to `2 * I + 1` for `I ≥ 1`. -/
noncomputable def twoStageFusedWeights (b : ℝ) : ℕ → List (ℝ ⊕ ℝ)
  | 0 => []
  | 1 => twoStageWeights b
  | n + 2 =>
    (twoStageFusedWeights b (n + 1)).dropLast ++
      [Sum.inr (2 * b), Sum.inl (1 / 2), Sum.inr (1 - 2 * b), Sum.inl (1 / 2), Sum.inr b]

@[simp, grind =] lemma twoStageFusedWeights_zero (b : ℝ) : twoStageFusedWeights b 0 = [] := rfl

@[simp, grind =] lemma twoStageFusedWeights_one (b : ℝ) :
    twoStageFusedWeights b 1 = twoStageWeights b := rfl

@[simp, grind =] lemma twoStageFusedWeights_succ_succ (b : ℝ) (n : ℕ) :
    twoStageFusedWeights b (n + 2) =
      (twoStageFusedWeights b (n + 1)).dropLast ++
        [Sum.inr (2 * b), Sum.inl (1 / 2), Sum.inr (1 - 2 * b), Sum.inl (1 / 2), Sum.inr b] :=
  rfl

lemma twoStageFusedWeights_def (b : ℝ) (I : ℕ) :
    twoStageFusedWeights b I =
      match I with
      | 0 => [] | 1 => twoStageWeights b
      | n + 2 => (twoStageFusedWeights b (n + 1)).dropLast ++
          [Sum.inr (2 * b), Sum.inl (1 / 2), Sum.inr (1 - 2 * b), Sum.inl (1 / 2), Sum.inr b] := by
  cases I with | zero => rfl | succ k => cases k <;> rfl

private lemma twoStageFusedWeights_dropLast_append (b : ℝ) :
    ∀ n : ℕ, (twoStageFusedWeights b (n + 1)).dropLast ++ [Sum.inr b] =
      twoStageFusedWeights b (n + 1)
  | 0 => by rw [twoStageFusedWeights_one, twoStageWeights_def]; rfl
  | n + 1 => by
    rw [twoStageFusedWeights_succ_succ]
    have hne : ([Sum.inr (2 * b), Sum.inl (1 / 2), Sum.inr (1 - 2 * b),
        Sum.inl (1 / 2), Sum.inr b] : List (ℝ ⊕ ℝ)) ≠ [] := by simp
    rw [List.dropLast_append_of_ne_nil hne, List.append_assoc]; rfl

/-- Exact FSAL kick count of `twoStageFusedWeights b I`: `2 * I + 1` for every `I ≥ 1`. -/
theorem kickCount_twoStageFusedWeights (b : ℝ) :
    ∀ {I : ℕ}, 1 ≤ I → SeparableSplitting.kickCount (twoStageFusedWeights b I) = 2 * I + 1
  | 0, h => by omega
  | 1, _ => by
    rw [twoStageFusedWeights_one, twoStageWeights_def]
    simp only [SeparableSplitting.kickCount_cons_inl, SeparableSplitting.kickCount_cons_inr,
      SeparableSplitting.kickCount_nil]
  | n + 2, _ => by
    have ih := kickCount_twoStageFusedWeights b (I := n + 1) (by omega)
    have hk := congrArg SeparableSplitting.kickCount (twoStageFusedWeights_dropLast_append b n)
    rw [SeparableSplitting.kickCount_append] at hk
    have hdrop : SeparableSplitting.kickCount ((twoStageFusedWeights b (n + 1)).dropLast) + 1 =
        2 * (n + 1) + 1 := by
      simpa only [SeparableSplitting.kickCount_cons_inr, SeparableSplitting.kickCount_nil, ih]
        using hk
    rw [twoStageFusedWeights_succ_succ, SeparableSplitting.kickCount_append]
    simp only [SeparableSplitting.kickCount_cons_inl, SeparableSplitting.kickCount_cons_inr,
      SeparableSplitting.kickCount_nil]
    omega

/-- Exact drift count of `twoStageFusedWeights b I`: `2 * I` for every `I`. -/
theorem driftCount_twoStageFusedWeights (b : ℝ) :
    ∀ I : ℕ, SeparableSplitting.driftCount (twoStageFusedWeights b I) = 2 * I
  | 0 => rfl
  | 1 => by
    rw [twoStageFusedWeights_one, twoStageWeights_def]
    simp only [SeparableSplitting.driftCount_cons_inl, SeparableSplitting.driftCount_cons_inr,
      SeparableSplitting.driftCount_nil]
  | n + 2 => by
    have ih := driftCount_twoStageFusedWeights b (n + 1)
    have hd := congrArg SeparableSplitting.driftCount (twoStageFusedWeights_dropLast_append b n)
    rw [SeparableSplitting.driftCount_append] at hd
    have hdrop : SeparableSplitting.driftCount ((twoStageFusedWeights b (n + 1)).dropLast) =
        2 * (n + 1) := by
      simpa only [SeparableSplitting.driftCount_cons_inr, SeparableSplitting.driftCount_nil,
        add_zero, ih] using hd
    rw [twoStageFusedWeights_succ_succ, SeparableSplitting.driftCount_append, hdrop]
    simp only [SeparableSplitting.driftCount_cons_inl, SeparableSplitting.driftCount_cons_inr,
      SeparableSplitting.driftCount_nil]
    omega

/-- **FSAL Telescoping Theorem**: `I` consecutive steps of `twoStageWeights b` coincide with the
single fused scheme `twoStageFusedWeights b I`. -/
theorem splittingStep_twoStageFusedWeights {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P) (b h : ℝ) :
    ∀ (I : ℕ) (z : P × Q),
      SeparableSplitting.splittingStep drift kick (twoStageFusedWeights b I) h z =
        (SeparableSplitting.splittingStep drift kick (twoStageWeights b) h)^[I] z
  | 0, _ => rfl
  | 1, z => by simp
  | n + 2, z => by
    have ih := splittingStep_twoStageFusedWeights drift kick b h (n + 1) z
    rw [Function.iterate_succ_apply', ← ih, ← twoStageFusedWeights_dropLast_append b n]
    rw [twoStageFusedWeights_succ_succ, SeparableSplitting.splittingStep_append,
      SeparableSplitting.splittingStep_append, twoStageWeights_def]
    simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
      SeparableSplitting.elemStage_inl, SeparableSplitting.elemStage_inr]
    rw [SeparableSplitting.kickStep_kickStep, show b * h + b * h = 2 * b * h by ring]

end StageWeights

/-! ### 2. Standard Harmonic Oscillator Propagator and Stability Intervals -/

section OscillatorMatrix

/-- Diagonal entry $A_h(b) = 1 - \frac{h^2}{2} + \frac{b (1/2 - b)}{2} h^4$. -/
noncomputable def twoStageOscA (h b : ℝ) : ℝ :=
  1 - h ^ 2 / 2 + b * (1 / 2 - b) / 2 * h ^ 4

/-- Upper-right entry $B_h(b) = \frac{h}{2}(2 - (\frac{1}{2} - b) h^2)$. -/
noncomputable def twoStageOscB (h b : ℝ) : ℝ :=
  (h / 2) * (2 - (1 / 2 - b) * h ^ 2)

/-- Negated lower-left entry $C_h(b) = \frac{h}{2}(2 - b h^2)(1 - b(\frac{1}{2} - b) h^2)$. -/
noncomputable def twoStageOscC (h b : ℝ) : ℝ :=
  (h / 2) * (2 - b * h ^ 2) * (1 - b * (1 / 2 - b) * h ^ 2)

/-- Stability denominator polynomial
$D(h, b) = (2 - b h^2)(2 - (\frac{1}{2} - b) h^2)(1 - b(\frac{1}{2} - b) h^2)$. -/
noncomputable def twoStageStabilityDenom (h b : ℝ) : ℝ :=
  (2 - b * h ^ 2) * (2 - (1 / 2 - b) * h ^ 2) * (1 - b * (1 / 2 - b) * h ^ 2)

lemma twoStageOscA_def (h b : ℝ) :
    twoStageOscA h b = 1 - h ^ 2 / 2 + b * (1 / 2 - b) / 2 * h ^ 4 := rfl

lemma twoStageOscB_def (h b : ℝ) :
    twoStageOscB h b = (h / 2) * (2 - (1 / 2 - b) * h ^ 2) := rfl

lemma twoStageOscC_def (h b : ℝ) :
    twoStageOscC h b = (h / 2) * (2 - b * h ^ 2) * (1 - b * (1 / 2 - b) * h ^ 2) := rfl

lemma twoStageStabilityDenom_def (h b : ℝ) :
    twoStageStabilityDenom h b =
      (2 - b * h ^ 2) * (2 - (1 / 2 - b) * h ^ 2) * (1 - b * (1 / 2 - b) * h ^ 2) := rfl

@[simp, grind =] lemma twoStageOscA_zero (b : ℝ) : twoStageOscA 0 b = 1 := by
  rw [twoStageOscA_def]; norm_num

@[simp, grind =] lemma twoStageOscB_zero (b : ℝ) : twoStageOscB 0 b = 0 := by
  rw [twoStageOscB_def]; norm_num

@[simp, grind =] lemma twoStageOscC_zero (b : ℝ) : twoStageOscC 0 b = 0 := by
  rw [twoStageOscC_def]; norm_num

@[simp, grind =] lemma twoStageStabilityDenom_zero (b : ℝ) :
    twoStageStabilityDenom 0 b = 4 := by rw [twoStageStabilityDenom_def]; norm_num

/-- Exact $2 \times 2$ propagation matrix on the harmonic oscillator $\dot q = p$, $\dot p = -q$. -/
noncomputable def twoStageOscillatorMatrix (h b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => twoStageOscA h b | 0, 1 => twoStageOscB h b
    | 1, 0 => -twoStageOscC h b | 1, 1 => twoStageOscA h b

lemma twoStageOscillatorMatrix_def (h b : ℝ) :
    twoStageOscillatorMatrix h b = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => twoStageOscA h b | 0, 1 => twoStageOscB h b
      | 1, 0 => -twoStageOscC h b | 1, 1 => twoStageOscA h b := rfl

@[simp, grind =] lemma twoStageOscillatorMatrix_00 (h b : ℝ) :
    twoStageOscillatorMatrix h b 0 0 = twoStageOscA h b := rfl

@[simp, grind =] lemma twoStageOscillatorMatrix_01 (h b : ℝ) :
    twoStageOscillatorMatrix h b 0 1 = twoStageOscB h b := rfl

@[simp, grind =] lemma twoStageOscillatorMatrix_10 (h b : ℝ) :
    twoStageOscillatorMatrix h b 1 0 = -twoStageOscC h b := rfl

@[simp, grind =] lemma twoStageOscillatorMatrix_11 (h b : ℝ) :
    twoStageOscillatorMatrix h b 1 1 = twoStageOscA h b := rfl

/-- One-step map of the two-stage integrator on the standard harmonic oscillator $\mathbb{R}^2$. -/
noncomputable def twoStageOscillatorStep (h b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (twoStageOscA h b * z.1 + twoStageOscB h b * z.2,
    -twoStageOscC h b * z.1 + twoStageOscA h b * z.2)

lemma twoStageOscillatorStep_def (h b : ℝ) (z : ℝ × ℝ) :
    twoStageOscillatorStep h b z =
      (twoStageOscA h b * z.1 + twoStageOscB h b * z.2,
        -twoStageOscC h b * z.1 + twoStageOscA h b * z.2) := rfl

@[simp, grind =] lemma twoStageOscillatorStep_fst (h b : ℝ) (z : ℝ × ℝ) :
    (twoStageOscillatorStep h b z).1 = twoStageOscA h b * z.1 + twoStageOscB h b * z.2 := rfl

@[simp, grind =] lemma twoStageOscillatorStep_snd (h b : ℝ) (z : ℝ × ℝ) :
    (twoStageOscillatorStep h b z).2 = -twoStageOscC h b * z.1 + twoStageOscA h b * z.2 := rfl

/-- Exact bridge between `twoStageOscillatorStep h b` and `SeparableSplitting.splittingStep`. -/
theorem twoStageOscillatorStep_eq_splittingStep (h b : ℝ) (z : ℝ × ℝ) :
    twoStageOscillatorStep h b z =
      (SeparableSplitting.splittingStep (id : ℝ → ℝ) (fun q : ℝ ↦ -q)
        (twoStageWeights b) h z.swap).swap := by
  rw [twoStageWeights_def]
  simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
    SeparableSplitting.elemStage_inl, SeparableSplitting.elemStage_inr,
    SeparableSplitting.driftStep_def, SeparableSplitting.kickStep_def, id_eq]
  ext <;> simp only [Prod.fst_swap, Prod.snd_swap, twoStageOscillatorStep_fst,
    twoStageOscillatorStep_snd, twoStageOscA, twoStageOscB, twoStageOscC] <;> ring

/-- Matrix-vector evaluation of `twoStageOscillatorMatrix`. -/
theorem twoStageOscillatorMatrix_mulVec (h b : ℝ) (z : ℝ × ℝ) :
    (twoStageOscillatorMatrix h b).mulVec ![z.1, z.2] =
      ![(twoStageOscillatorStep h b z).1, (twoStageOscillatorStep h b z).2] := by
  funext i; revert i
  simp [Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem twoStageOscillatorMatrix_zero (b : ℝ) :
    twoStageOscillatorMatrix 0 b = 1 := by
  ext i j; revert i j; simp [Fin.forall_fin_two]

/-- Determinant identity `A_h^2 + B_h C_h = 1`: `twoStageOscillatorMatrix` is symplectic. -/
@[simp, grind =] theorem det_twoStageOscillatorMatrix (h b : ℝ) :
    (twoStageOscillatorMatrix h b).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [twoStageOscillatorMatrix_00, twoStageOscillatorMatrix_01, twoStageOscillatorMatrix_10,
    twoStageOscillatorMatrix_11, twoStageOscA, twoStageOscB, twoStageOscC]
  ring

/-- Exact factorization `1 - A_h^2 = B_h C_h = (h^2 / 4) * D(h, b)`. -/
theorem one_sub_twoStageOscA_sq (h b : ℝ) :
    1 - twoStageOscA h b ^ 2 = twoStageOscB h b * twoStageOscC h b ∧
      twoStageOscB h b * twoStageOscC h b = (h ^ 2 / 4) * twoStageStabilityDenom h b := by
  simp only [twoStageOscA, twoStageOscB, twoStageOscC, twoStageStabilityDenom]
  constructor <;> ring

/-- Exact numerator identity for `B_h - C_h`. -/
theorem twoStageOscB_sub_twoStageOscC (h b : ℝ) :
    twoStageOscB h b - twoStageOscC h b =
      -(h ^ 3 / 4) * (2 * b ^ 2 * (1 / 2 - b) * h ^ 2 + 4 * b ^ 2 - 6 * b + 1) := by
  simp only [twoStageOscB, twoStageOscC]; ring

/-- Time-reversal inverse identity: `M(-h, b) * M(h, b) = 1`. -/
theorem twoStageOscillatorMatrix_neg_mul (h b : ℝ) :
    twoStageOscillatorMatrix (-h) b * twoStageOscillatorMatrix h b = 1 := by
  have hAe : twoStageOscA (-h) b = twoStageOscA h b := by
    rw [twoStageOscA_def, twoStageOscA_def]; ring
  have hBo : twoStageOscB (-h) b = -twoStageOscB h b := by
    rw [twoStageOscB_def, twoStageOscB_def]; ring
  have hCo : twoStageOscC (-h) b = -twoStageOscC h b := by
    rw [twoStageOscC_def, twoStageOscC_def]; ring
  have hdet := (one_sub_twoStageOscA_sq h b).1
  ext i j; revert i j
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    twoStageOscillatorMatrix_00, twoStageOscillatorMatrix_01, twoStageOscillatorMatrix_10,
    twoStageOscillatorMatrix_11, hAe, hBo, hCo, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
    zero_ne_one, not_false_eq_true, one_ne_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- At `(h = 2√2, b = 1/4)`, the two-stage harmonic-oscillator matrix equals `-1`. -/
theorem twoStageOscillatorMatrix_quarter_two_sqrt_two :
    twoStageOscillatorMatrix (2 * Real.sqrt 2) (1 / 4) = -1 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h4 : (2 * Real.sqrt 2) ^ 4 = 64 := by
    calc (2 * Real.sqrt 2) ^ 4 = ((2 * Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 64 := by rw [hsq]; norm_num
  ext i j; revert i j
  simp only [Fin.forall_fin_two, twoStageOscillatorMatrix_00, twoStageOscillatorMatrix_01,
    twoStageOscillatorMatrix_10, twoStageOscillatorMatrix_11, Matrix.neg_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
    one_ne_zero, neg_zero, twoStageOscA, twoStageOscB, twoStageOscC]
  rw [hsq, h4]; norm_num

/-- Explicit `I`-th power of `twoStageOscillatorMatrix h b` when `|A_h(b)| < 1`, setting
`θ = Real.arccos (A_h(b))`: `M(h, b)^I = [[cos(I θ), α sin(I θ)], [-β sin(I θ), cos(I θ)]]`. -/
theorem twoStageOscillatorMatrix_pow_of_abs_lt_one {h b : ℝ} (hA : |twoStageOscA h b| < 1)
    (I : ℕ) :
    let θ := Real.arccos (twoStageOscA h b)
    let α := twoStageOscB h b / Real.sin θ
    let β := twoStageOscC h b / Real.sin θ
    twoStageOscillatorMatrix h b ^ I = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => Real.cos ((I : ℝ) * θ) | 0, 1 => α * Real.sin ((I : ℝ) * θ)
      | 1, 0 => -β * Real.sin ((I : ℝ) * θ) | 1, 1 => Real.cos ((I : ℝ) * θ) := by
  intro θ α β
  have hA1 : -1 < twoStageOscA h b ∧ twoStageOscA h b < 1 := abs_lt.mp hA
  have hcos : Real.cos θ = twoStageOscA h b := Real.cos_arccos hA1.1.le hA1.2.le
  have hsin_sq : Real.sin θ ^ 2 = twoStageOscB h b * twoStageOscC h b := by
    have h1 := (one_sub_twoStageOscA_sq h b).1
    nlinarith [Real.sin_sq_add_cos_sq θ, hcos]
  have hsin_ne : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hA1.2) (Real.arccos_lt_pi.mpr hA1.1)).ne'
  have hαβ : α * β = 1 := by
    dsimp [α, β]; rw [div_mul_div_comm, ← sq, ← hsin_sq, div_self (pow_ne_zero 2 hsin_ne)]
  induction I with
  | zero => ext i j; revert i j; simp [Fin.forall_fin_two]
  | succ k ih =>
    rw [pow_succ, ih]
    have hB : twoStageOscB h b = α * Real.sin θ := (div_mul_cancel₀ _ hsin_ne).symm
    have hC : twoStageOscC h b = β * Real.sin θ := (div_mul_cancel₀ _ hsin_ne).symm
    ext i j; revert i j
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      twoStageOscillatorMatrix_00, twoStageOscillatorMatrix_01, twoStageOscillatorMatrix_10,
      twoStageOscillatorMatrix_11, ← hcos, hB, hC, Nat.cast_succ, add_mul, one_mul, Real.cos_add,
      Real.sin_add]
    refine ⟨⟨?_, by ring⟩, ⟨by ring, ?_⟩⟩ <;>
      calc _ = Real.cos ((k : ℝ) * θ) * Real.cos θ -
          (α * β) * (Real.sin ((k : ℝ) * θ) * Real.sin θ) := by ring
        _ = Real.cos ((k : ℝ) * θ) * Real.cos θ - Real.sin ((k : ℝ) * θ) * Real.sin θ := by
          rw [hαβ, one_mul]

/-- For every real `b`, if `0 < h` and `h ^ 2 < 2 / max b (1 / 2 - b)`, then
`0 < twoStageStabilityDenom h b` and `|twoStageOscA h b| < 1`. -/
theorem twoStageStabilityDenom_pos_of_lt {b h : ℝ}
    (hh₀ : 0 < h) (hh₁ : h ^ 2 < 2 / max b (1 / 2 - b)) :
    0 < twoStageStabilityDenom h b ∧ |twoStageOscA h b| < 1 := by
  have hm_pos : 0 < max b (1 / 2 - b) := by
    have : b + (1 / 2 - b) = 1 / 2 := by ring
    linarith [le_max_left b (1 / 2 - b), le_max_right b (1 / 2 - b)]
  have hmul : max b (1 / 2 - b) * h ^ 2 < 2 := by rwa [mul_comm, ← lt_div_iff₀ hm_pos]
  have f1 : 0 < 2 - b * h ^ 2 := by
    nlinarith [sq_nonneg h, mul_le_mul_of_nonneg_right (le_max_left b (1 / 2 - b)) (sq_nonneg h)]
  have f2 : 0 < 2 - (1 / 2 - b) * h ^ 2 := by
    nlinarith [sq_nonneg h, mul_le_mul_of_nonneg_right (le_max_right b (1 / 2 - b)) (sq_nonneg h)]
  have hprod_le : b * (1 / 2 - b) ≤ max b (1 / 2 - b) / 4 := by
    have hmin_le : min b (1 / 2 - b) ≤ 1 / 4 := by
      have : b + (1 / 2 - b) = 1 / 2 := by ring
      nlinarith [min_le_left b (1 / 2 - b), min_le_right b (1 / 2 - b)]
    rw [← min_mul_max]; nlinarith [hm_pos]
  have f3 : 0 < 1 - b * (1 / 2 - b) * h ^ 2 := by
    have : b * (1 / 2 - b) * h ^ 2 ≤ max b (1 / 2 - b) * h ^ 2 / 4 := by
      calc b * (1 / 2 - b) * h ^ 2 ≤ (max b (1 / 2 - b) / 4) * h ^ 2 :=
            mul_le_mul_of_nonneg_right hprod_le (sq_nonneg h)
        _ = max b (1 / 2 - b) * h ^ 2 / 4 := by ring
    linarith
  have hden : 0 < twoStageStabilityDenom h b := mul_pos (mul_pos f1 f2) f3
  have h1 := (one_sub_twoStageOscA_sq h b).1
  have h2 := (one_sub_twoStageOscA_sq h b).2
  have hpos : 0 < (h ^ 2 / 4) * twoStageStabilityDenom h b :=
    mul_pos (div_pos (sq_pos_of_ne_zero hh₀.ne') (by norm_num)) hden
  exact ⟨hden, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- For `b = 1 / 4`, `0 < h < 4` and `h ≠ 2 * Real.sqrt 2` imply `|twoStageOscA h (1/4)| < 1`
and `0 < twoStageStabilityDenom h (1/4)`. -/
theorem abs_twoStageOscA_quarter_lt_one {h : ℝ} (hh₀ : 0 < h) (hh₄ : h < 4)
    (hne : h ≠ 2 * Real.sqrt 2) :
    0 < twoStageStabilityDenom h (1 / 4) ∧ |twoStageOscA h (1 / 4)| < 1 := by
  have hsq16 : h ^ 2 < 16 := by nlinarith
  have hne8 : h ^ 2 ≠ 8 := fun heq ↦ hne <| by
    have h1 : h = Real.sqrt 8 := by rw [← heq, Real.sqrt_sq hh₀.le]
    have h2 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    exact h1.trans h2
  have hden : 0 < twoStageStabilityDenom h (1 / 4) := by
    rw [twoStageStabilityDenom_def,
      show (2 - (1 / 4 : ℝ) * h ^ 2) * (2 - (1 / 2 - 1 / 4 : ℝ) * h ^ 2) =
        (2 - (1 / 4 : ℝ) * h ^ 2) ^ 2 by ring]
    exact mul_pos (sq_pos_of_ne_zero (by intro h0; apply hne8; linarith)) (by linarith)
  have h1 := (one_sub_twoStageOscA_sq h (1 / 4)).1
  have h2 := (one_sub_twoStageOscA_sq h (1 / 4)).2
  have hpos : 0 < (h ^ 2 / 4) * twoStageStabilityDenom h (1 / 4) :=
    mul_pos (div_pos (sq_pos_of_ne_zero hh₀.ne') (by norm_num)) hden
  exact ⟨hden, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- Uniform orbit boundedness when `|twoStageOscA h b| < 1`. -/
theorem twoStageOscillatorMatrix_pow_bounded {h b : ℝ} (hA : |twoStageOscA h b| < 1)
    (v : Fin 2 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : ℕ, ‖twoStageOscillatorMatrix h b ^ I *ᵥ v‖ ≤ C := by
  set θ := Real.arccos (twoStageOscA h b)
  set α := twoStageOscB h b / Real.sin θ
  set β := twoStageOscC h b / Real.sin θ
  set K := max (|v 0| + |α| * |v 1|) (|β| * |v 0| + |v 1|)
  have hK : 0 ≤ K := le_max_of_le_left (by positivity)
  refine ⟨K, hK, fun I ↦ ?_⟩
  rw [twoStageOscillatorMatrix_pow_of_abs_lt_one hA I, pi_norm_le_iff_of_nonneg hK,
    Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Real.norm_eq_abs]
  constructor
  · calc |Real.cos ((I : ℝ) * θ) * v 0 + α * Real.sin ((I : ℝ) * θ) * v 1|
        ≤ |Real.cos ((I : ℝ) * θ) * v 0| + |α * Real.sin ((I : ℝ) * θ) * v 1| := abs_add_le _ _
      _ = |Real.cos ((I : ℝ) * θ)| * |v 0| + |α| * |Real.sin ((I : ℝ) * θ)| * |v 1| := by
          simp only [abs_mul]
      _ ≤ 1 * |v 0| + |α| * 1 * |v 1| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ ≤ K := by linarith [le_max_left (|v 0| + |α| * |v 1|) (|β| * |v 0| + |v 1|)]
  · calc |-β * Real.sin ((I : ℝ) * θ) * v 0 + Real.cos ((I : ℝ) * θ) * v 1|
        ≤ |-β * Real.sin ((I : ℝ) * θ) * v 0| + |Real.cos ((I : ℝ) * θ) * v 1| := abs_add_le _ _
      _ = |β| * |Real.sin ((I : ℝ) * θ)| * |v 0| + |Real.cos ((I : ℝ) * θ)| * |v 1| := by
          simp only [abs_mul, abs_neg]
      _ ≤ |β| * 1 * |v 0| + 1 * |v 1| := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ K := by linarith [le_max_right (|v 0| + |α| * |v 1|) (|β| * |v 0| + |v 1|)]

/-- Exponential instability whenever `twoStageStabilityDenom h b < 0` (`|A_h(b)| > 1`). -/
theorem twoStageOscillatorMatrix_unbounded_of_neg {h b : ℝ} (hh : h ≠ 0)
    (hden : twoStageStabilityDenom h b < 0) :
    ∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ, R < ‖twoStageOscillatorMatrix h b ^ I *ᵥ v‖ := by
  have h1 := (one_sub_twoStageOscA_sq h b).1
  have h2 := (one_sub_twoStageOscA_sq h b).2
  have hlt : 1 < twoStageOscA h b ^ 2 := by
    have hprod : (h ^ 2 / 4) * twoStageStabilityDenom h b < 0 :=
      mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero hh) (by norm_num)) hden
    linarith
  have hBC_neg : twoStageOscB h b * twoStageOscC h b < 0 := by linarith
  have hB_ne : twoStageOscB h b ≠ 0 :=
    fun hB ↦ by rw [hB, zero_mul] at hBC_neg; exact lt_irrefl 0 hBC_neg
  have hrad : 0 < twoStageOscA h b ^ 2 - 1 := by linarith
  set A := twoStageOscA h b; set B := twoStageOscB h b; set C := twoStageOscC h b
  set sgn : ℝ := if 0 ≤ A then 1 else -1
  set ev : ℝ := A + sgn * Real.sqrt (A ^ 2 - 1)
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hev_gt : 1 < |ev| := by
    have hsqrt_pos : 0 < Real.sqrt (A ^ 2 - 1) := Real.sqrt_pos.mpr hrad
    dsimp [ev, sgn]; split_ifs with hA0
    · have hA1 : 1 < A := by nlinarith
      rw [abs_of_pos (by linarith)]; linarith
    · push Not at hA0
      have hA1 : A < -1 := by nlinarith
      rw [abs_of_neg (by linarith)]; linarith
  set v : Fin 2 → ℝ := ![B, ev - A]
  have hv_eig : ∀ I : ℕ, twoStageOscillatorMatrix h b ^ I *ᵥ v = ev ^ I • v := by
    intro I; induction I with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, pow_succ, mul_smul]
      congr 1
      have hsq_id : (ev - A) ^ 2 = -(B * C) := by
        have h1' : (ev - A) ^ 2 = sgn ^ 2 * (A ^ 2 - 1) := by
          dsimp [ev]; rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hrad.le]
        rw [hsgn_sq, one_mul] at h1'; linarith [h1]
      funext i; revert i
      simp only [Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        twoStageOscillatorMatrix_00, twoStageOscillatorMatrix_01, twoStageOscillatorMatrix_10,
        twoStageOscillatorMatrix_11, v, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
        smul_eq_mul]
      exact ⟨by change A * B + B * (ev - A) = ev * B; ring,
        by change -C * B + A * (ev - A) = ev * (ev - A); nlinarith [hsq_id]⟩
  refine ⟨v, fun R ↦ ?_⟩
  obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt (R / |B|) hev_gt
  refine ⟨I, ?_⟩
  rw [hv_eig I, norm_smul, Real.norm_eq_abs, abs_pow]
  have hBv : |B| ≤ ‖v‖ := by
    simpa only [v, Matrix.cons_val_zero, Real.norm_eq_abs] using norm_le_pi_norm v 0
  exact lt_of_lt_of_le ((div_lt_iff₀ (abs_pos.mpr hB_ne)).mp hI)
    (mul_le_mul_of_nonneg_left hBv (pow_nonneg (abs_nonneg _) _))

private lemma jordan_lower_pow {h b : ℝ} (hB0 : twoStageOscB h b = 0) (I : ℕ) :
    twoStageOscillatorMatrix h b ^ I = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => twoStageOscA h b ^ I | 0, 1 => 0
      | 1, 0 => -((I : ℝ) * twoStageOscA h b ^ (I - 1) * twoStageOscC h b)
      | 1, 1 => twoStageOscA h b ^ I := by
  induction I with
  | zero => ext i j; revert i j; simp [Fin.forall_fin_two]
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; revert i j
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      twoStageOscillatorMatrix_00, twoStageOscillatorMatrix_01, twoStageOscillatorMatrix_10,
      twoStageOscillatorMatrix_11, hB0]
    refine ⟨⟨by rw [pow_succ']; ring, by ring⟩, ⟨?_, by rw [pow_succ']; ring⟩⟩
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [pow_succ (twoStageOscA h b) m]; ring

private lemma jordan_upper_pow {h b : ℝ} (hC0 : twoStageOscC h b = 0) (I : ℕ) :
    twoStageOscillatorMatrix h b ^ I = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => twoStageOscA h b ^ I
      | 0, 1 => (I : ℝ) * twoStageOscA h b ^ (I - 1) * twoStageOscB h b
      | 1, 0 => 0 | 1, 1 => twoStageOscA h b ^ I := by
  induction I with
  | zero => ext i j; revert i j; simp [Fin.forall_fin_two]
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; revert i j
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      twoStageOscillatorMatrix_00, twoStageOscillatorMatrix_01, twoStageOscillatorMatrix_10,
      twoStageOscillatorMatrix_11, hC0, neg_zero]
    refine ⟨⟨by rw [pow_succ']; ring, ?_⟩, ⟨by ring, by rw [pow_succ']; ring⟩⟩
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [pow_succ (twoStageOscA h b) m]; ring

private lemma unbounded_of_nat_mul_abs_le {M : Matrix (Fin 2) (Fin 2) ℝ} {v : Fin 2 → ℝ}
    (i : Fin 2) {A c : ℝ} (hA : A ^ 2 = 1) (hc : c ≠ 0)
    (hle : ∀ I : ℕ, |((I + 1 : ℕ) : ℝ) * A ^ I * c| ≤ ‖(M ^ (I + 1) *ᵥ v) i‖) :
    ∀ R : ℝ, ∃ I : ℕ, R < ‖M ^ I *ᵥ v‖ := fun R ↦ by
  obtain ⟨I, hI⟩ := exists_nat_gt (R / |c|)
  refine ⟨I + 1, ?_⟩
  have hA_abs : |A ^ I| = 1 := by
    rw [abs_pow]; rcases sq_eq_one_iff.mp hA with hA1 | hA1 <;> simp [hA1]
  have hval : |((I + 1 : ℕ) : ℝ) * A ^ I * c| = ((I + 1 : ℕ) : ℝ) * |c| := by
    rw [abs_mul, abs_mul, hA_abs, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
  have hR : R < ((I + 1 : ℕ) : ℝ) * |c| :=
    (div_lt_iff₀ (abs_pos.mpr hc)).mp (lt_trans hI (by push_cast; linarith))
  have hnorm : |((I + 1 : ℕ) : ℝ) * A ^ I * c| ≤ ‖M ^ (I + 1) *ᵥ v‖ :=
    (hle I).trans (norm_le_pi_norm (M ^ (I + 1) *ᵥ v) i)
  linarith

private lemma twoStageOscillatorMatrix_unbounded_of_sq_eq_one {h b : ℝ}
    (hA_sq : twoStageOscA h b ^ 2 = 1)
    (hBC : twoStageOscB h b ≠ 0 ∨ twoStageOscC h b ≠ 0) :
    ∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ, R < ‖twoStageOscillatorMatrix h b ^ I *ᵥ v‖ := by
  have h1 := (one_sub_twoStageOscA_sq h b).1
  have hBC_zero : twoStageOscB h b * twoStageOscC h b = 0 := by linarith
  rcases mul_eq_zero.mp hBC_zero with hB0 | hC0
  · have hC_ne : twoStageOscC h b ≠ 0 := hBC.elim (fun hB ↦ absurd hB0 hB) id
    refine ⟨![1, 0], unbounded_of_nat_mul_abs_le 1 hA_sq hC_ne fun I ↦ ?_⟩
    rw [jordan_lower_pow hB0 (I + 1)]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hB_ne : twoStageOscB h b ≠ 0 := hBC.elim id (fun hC ↦ absurd hC0 hC)
    refine ⟨![0, 1], unbounded_of_nat_mul_abs_le 0 hA_sq hB_ne fun I ↦ ?_⟩
    rw [jordan_upper_pow hC0 (I + 1)]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Linear Jordan-block instability at a boundary root `twoStageStabilityDenom h b = 0` when
`h ≠ 0` and `b ≠ 1 / 4`. -/
theorem twoStageOscillatorMatrix_unbounded_of_eq_zero {h b : ℝ} (hh : h ≠ 0) (hb : b ≠ 1 / 4)
    (hden : twoStageStabilityDenom h b = 0) :
    ∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ, R < ‖twoStageOscillatorMatrix h b ^ I *ᵥ v‖ := by
  have h1 := (one_sub_twoStageOscA_sq h b).1
  have h2 := (one_sub_twoStageOscA_sq h b).2
  rw [hden, mul_zero] at h2
  have hBC : twoStageOscB h b ≠ 0 ∨ twoStageOscC h b ≠ 0 := by
    by_contra hboth; push Not at hboth; rcases hboth with ⟨hB0, hC0⟩
    have hf2 : 2 - (1 / 2 - b) * h ^ 2 = 0 := by
      rw [twoStageOscB_def] at hB0
      exact (mul_eq_zero.mp hB0).resolve_left (div_ne_zero hh two_ne_zero)
    have hf13 : (2 - b * h ^ 2) * (1 - b * (1 / 2 - b) * h ^ 2) = 0 := by
      rw [twoStageOscC_def, mul_assoc] at hC0
      exact (mul_eq_zero.mp hC0).resolve_left (div_ne_zero hh two_ne_zero)
    rcases mul_eq_zero.mp hf13 with hf1 | hf3
    · apply hb; nlinarith [sq_pos_of_ne_zero hh]
    · have hfac := (mul_eq_zero.mp (by nlinarith :
          h ^ 2 * (b * (1 / 2 - b) - (1 / 2 - b) / 2) = 0)).resolve_left (pow_ne_zero 2 hh)
      have hb_half : b = 1 / 2 := by nlinarith
      rw [hb_half] at hf2; norm_num at hf2
  exact twoStageOscillatorMatrix_unbounded_of_sq_eq_one (by linarith) hBC

/-- For `b = 1 / 4`, every step size `0 < h < 4` (including the period-2 resonance `h = 2√2`)
produces uniformly bounded harmonic-oscillator orbits. -/
theorem twoStageOscillatorMatrix_quarter_pow_bounded {h : ℝ} (hh₀ : 0 < h) (hh₄ : h < 4)
    (v : Fin 2 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : ℕ, ‖twoStageOscillatorMatrix h (1 / 4) ^ I *ᵥ v‖ ≤ C := by
  by_cases hres : h = 2 * Real.sqrt 2
  · subst hres
    refine ⟨‖v‖, norm_nonneg v, fun I ↦ ?_⟩
    have hpow : twoStageOscillatorMatrix (2 * Real.sqrt 2) (1 / 4) ^ I =
        ((-1 : ℝ) ^ I) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [twoStageOscillatorMatrix_quarter_two_sqrt_two,
        ← neg_one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), smul_pow, one_pow]
    rw [hpow, Matrix.smul_mulVec, Matrix.one_mulVec, norm_smul, Real.norm_eq_abs, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
  · exact twoStageOscillatorMatrix_pow_bounded
      (abs_twoStageOscA_quarter_lt_one hh₀ hh₄ hres).2 v

/-- Exact matrix at `h = 4`, `b = 1 / 4`: the parabolic Jordan block `[[1, -4], [0, 1]]`. -/
theorem twoStageOscillatorMatrix_quarter_four :
    twoStageOscillatorMatrix 4 (1 / 4) = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => 1 | 0, 1 => -4 | 1, 0 => 0 | 1, 1 => 1 := by
  ext i j; revert i j
  simp only [Fin.forall_fin_two, twoStageOscillatorMatrix_00, twoStageOscillatorMatrix_01,
    twoStageOscillatorMatrix_10, twoStageOscillatorMatrix_11, Matrix.of_apply,
    twoStageOscA, twoStageOscB, twoStageOscC]
  norm_num

/-- At `h = 4`, `b = 1 / 4`, the propagator `[[1, -4], [0, 1]]` has Jordan-block blowup. -/
theorem twoStageOscillatorMatrix_quarter_four_unbounded :
    ∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ,
      R < ‖twoStageOscillatorMatrix 4 (1 / 4) ^ I *ᵥ v‖ :=
  twoStageOscillatorMatrix_unbounded_of_sq_eq_one
    (by rw [twoStageOscA_def]; norm_num) (Or.inl (by rw [twoStageOscB_def]; norm_num))

/-- For `b = 1 / 4` and any `4 < h`, `twoStageStabilityDenom h (1 / 4) < 0`. -/
theorem twoStageStabilityDenom_quarter_neg_of_four_lt {h : ℝ} (hh : 4 < h) :
    twoStageStabilityDenom h (1 / 4) < 0 := by
  rw [twoStageStabilityDenom_def,
    show (2 - (1 / 4 : ℝ) * h ^ 2) * (2 - (1 / 2 - 1 / 4 : ℝ) * h ^ 2) =
      (2 - (1 / 4 : ℝ) * h ^ 2) ^ 2 by ring]
  have hsq : (16 : ℝ) < h ^ 2 := by nlinarith
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith)) (by linarith)

/-- For `b = 1 / 4` and any `4 ≤ h`, `twoStageStabilityDenom h (1 / 4) ≤ 0` and orbits blow up. -/
theorem twoStageStabilityDenom_quarter_nonpos_of_four_le {h : ℝ} (hh : 4 ≤ h) :
    twoStageStabilityDenom h (1 / 4) ≤ 0 ∧
      ∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ, R < ‖twoStageOscillatorMatrix h (1 / 4) ^ I *ᵥ v‖ := by
  rcases eq_or_lt_of_le hh with rfl | hgt
  · refine ⟨?_, twoStageOscillatorMatrix_quarter_four_unbounded⟩
    rw [twoStageStabilityDenom_def]; norm_num
  · have hneg := twoStageStabilityDenom_quarter_neg_of_four_lt hgt
    exact ⟨hneg.le, twoStageOscillatorMatrix_unbounded_of_neg (by linarith) hneg⟩

/-- For any `b ≠ 1 / 4`, at `h = 2 * Real.sqrt 2` (`h^2 = 8`), `twoStageStabilityDenom (2√2) b < 0`.
(For `1 / 8 < b < 3 / 8` with `b ≠ 1 / 4`, `twoStageStabilityDenom` becomes positive again on a
disconnected stability island around `h = 4`.) -/
theorem twoStageStabilityDenom_two_sqrt_two_neg {b : ℝ} (hb : b ≠ 1 / 4) :
    twoStageStabilityDenom (2 * Real.sqrt 2) b < 0 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [twoStageStabilityDenom_def, hsq,
    show (2 - b * 8) * (2 - (1 / 2 - b) * 8) * (1 - b * (1 / 2 - b) * 8) =
      -((2 - 8 * b) ^ 2 * (8 * (b - 1 / 4) ^ 2 + 1 / 2)) by ring, neg_lt_zero]
  exact mul_pos (sq_pos_of_ne_zero (by intro h0; apply hb; linarith)) (by positivity)

/-- Between the two smaller roots `2 / max b (1 / 2 - b) < h ^ 2 < 2 / min b (1 / 2 - b)` (when
`0 < b < 1 / 2`), `twoStageStabilityDenom h b < 0`. -/
theorem twoStageStabilityDenom_neg_of_between_roots {b h : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1 / 2)
    (hh₁ : 2 / max b (1 / 2 - b) < h ^ 2) (hh₂ : h ^ 2 < 2 / min b (1 / 2 - b)) :
    twoStageStabilityDenom h b < 0 := by
  set M := max b (1 / 2 - b)
  set m := min b (1 / 2 - b)
  have hm_pos : 0 < m := lt_min hb₀ (by linarith)
  have hM_pos : 0 < M := lt_max_of_lt_left hb₀
  have hM_neg : 2 - M * h ^ 2 < 0 := by have := (div_lt_iff₀ hM_pos).mp hh₁; linarith
  have hm_pos_fac : 0 < 2 - m * h ^ 2 := by have := (lt_div_iff₀ hm_pos).mp hh₂; linarith
  have hM2 : M * 2 < 1 := by have : M < 1 / 2 := max_lt hb₁ (by linarith); linarith
  have hprod_lt : m * M * h ^ 2 < 1 := by
    have : M * (m * h ^ 2) < M * 2 := mul_lt_mul_of_pos_left (by linarith) hM_pos
    linarith
  have hfac12 : (2 - b * h ^ 2) * (2 - (1 / 2 - b) * h ^ 2) =
      (2 - m * h ^ 2) * (2 - M * h ^ 2) := by
    rcases le_total b (1 / 2 - b) with h_le | h_le
    · rw [show m = b from min_eq_left h_le, show M = 1 / 2 - b from max_eq_right h_le]
    · rw [show m = 1 / 2 - b from min_eq_right h_le, show M = b from max_eq_left h_le]; ring
  have hprod_eq : b * (1 / 2 - b) = m * M := (min_mul_max b (1 / 2 - b)).symm
  rw [twoStageStabilityDenom_def, hfac12, hprod_eq]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm_pos_fac hM_neg) (by linarith)

/-- Beyond the largest root `1 / (b * (1 / 2 - b)) < h ^ 2` (for `0 < b < 1 / 2`),
`twoStageStabilityDenom h b < 0`. -/
theorem twoStageStabilityDenom_neg_of_prod_lt {b h : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1 / 2)
    (hh : 1 / (b * (1 / 2 - b)) < h ^ 2) :
    twoStageStabilityDenom h b < 0 := by
  have hprod_pos : 0 < b * (1 / 2 - b) := mul_pos hb₀ (by linarith)
  have hf3 : 1 - b * (1 / 2 - b) * h ^ 2 < 0 := by
    have := (div_lt_iff₀ hprod_pos).mp hh; linarith
  have hf1 : 2 - b * h ^ 2 < 0 := by nlinarith [show b * (1 / 2 - b) ≤ b / 2 by nlinarith]
  have hf2 : 2 - (1 / 2 - b) * h ^ 2 < 0 := by
    nlinarith [show b * (1 / 2 - b) ≤ (1 / 2 - b) / 2 by nlinarith]
  rw [twoStageStabilityDenom_def]
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hf1 hf2) hf3

/-- Connected linear stability limit $\mathrm{stab}(b)$ of the two-stage splitting integrator:
$4$ at $b = 1 / 4$, and $\sqrt{2 / \max(b, 1 / 2 - b)}$ for $b \ne 1 / 4$. -/
noncomputable def twoStageStabilityLimit (b : ℝ) : ℝ :=
  if b = 1 / 4 then 4 else Real.sqrt (2 / max b (1 / 2 - b))

lemma twoStageStabilityLimit_def (b : ℝ) :
    twoStageStabilityLimit b = if b = 1 / 4 then 4 else Real.sqrt (2 / max b (1 / 2 - b)) := rfl

theorem twoStageStabilityLimit_quarter : twoStageStabilityLimit (1 / 4) = 4 := by
  simp only [twoStageStabilityLimit_def, ↓reduceIte]

/-- `twoStageStabilityLimit b` is strictly positive for every real `b`. -/
theorem twoStageStabilityLimit_pos (b : ℝ) : 0 < twoStageStabilityLimit b := by
  rw [twoStageStabilityLimit_def]; split_ifs
  · norm_num
  · have hm : 0 < max b (1 / 2 - b) := by
      have : b + (1 / 2 - b) = 1 / 2 := by ring
      linarith [le_max_left b (1 / 2 - b), le_max_right b (1 / 2 - b)]
    exact Real.sqrt_pos.mpr (div_pos (by norm_num) hm)

/-- For every real `b ≠ 1 / 4`, `twoStageStabilityLimit b < 2 * Real.sqrt 2`. -/
theorem twoStageStabilityLimit_lt_two_sqrt_two {b : ℝ} (hne : b ≠ 1 / 4) :
    twoStageStabilityLimit b < 2 * Real.sqrt 2 := by
  simp only [twoStageStabilityLimit_def, hne, ↓reduceIte]
  have hm_gt : 1 / 4 < max b (1 / 2 - b) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left hgt
  have hlt8 : 2 / max b (1 / 2 - b) < 8 := by
    rw [div_lt_iff₀ (lt_trans (by norm_num) hm_gt)]; linarith
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [← h8]
  exact Real.sqrt_lt_sqrt (div_nonneg (by norm_num) (lt_trans (by norm_num) hm_gt).le) hlt8

/-- Sharp upper bound on the stability interval length: `twoStageStabilityLimit b ≤ 4` for all
real `b`. -/
theorem twoStageStabilityLimit_le_four (b : ℝ) : twoStageStabilityLimit b ≤ 4 := by
  by_cases hq : b = 1 / 4
  · rw [hq, twoStageStabilityLimit_quarter]
  · have h2 : 2 * Real.sqrt 2 < 4 := by
      have : Real.sqrt 2 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    exact ((twoStageStabilityLimit_lt_two_sqrt_two hq).trans h2).le

/-- Uniqueness of the optimal parameter `b = 1 / 4`: `twoStageStabilityLimit b = 4 ↔ b = 1 / 4`. -/
theorem twoStageStabilityLimit_eq_four_iff (b : ℝ) :
    twoStageStabilityLimit b = 4 ↔ b = 1 / 4 := by
  constructor
  · intro heq; by_contra hne
    have hlt := twoStageStabilityLimit_lt_two_sqrt_two hne
    have h2 : 2 * Real.sqrt 2 < 4 := by
      have : Real.sqrt 2 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    linarith
  · rintro rfl; exact twoStageStabilityLimit_quarter

private lemma sq_lt_two_div_max_of_lt_limit {b h : ℝ} (hq : b ≠ 1 / 4) (hh₀ : 0 ≤ h)
    (hh₁ : h < twoStageStabilityLimit b) : h ^ 2 < 2 / max b (1 / 2 - b) := by
  simp only [twoStageStabilityLimit_def, hq, ↓reduceIte] at hh₁
  have hm_pos : 0 < max b (1 / 2 - b) := by
    have : b + (1 / 2 - b) = 1 / 2 := by ring
    linarith [le_max_left b (1 / 2 - b), le_max_right b (1 / 2 - b)]
  have hlt_sq : h ^ 2 < (Real.sqrt (2 / max b (1 / 2 - b))) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 / max b (1 / 2 - b))]) hh₁
  rwa [Real.sq_sqrt (div_nonneg (by norm_num) hm_pos.le)] at hlt_sq

/-- Every orbit on `(0, twoStageStabilityLimit b)` is uniformly bounded for every real `b`. -/
theorem twoStageOscillatorMatrix_pow_bounded_of_lt_limit {b h : ℝ} (hh₀ : 0 < h)
    (hh₁ : h < twoStageStabilityLimit b) (v : Fin 2 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : ℕ, ‖twoStageOscillatorMatrix h b ^ I *ᵥ v‖ ≤ C := by
  by_cases hq : b = 1 / 4
  · subst hq; rw [twoStageStabilityLimit_quarter] at hh₁
    exact twoStageOscillatorMatrix_quarter_pow_bounded hh₀ hh₁ v
  · exact twoStageOscillatorMatrix_pow_bounded
      (twoStageStabilityDenom_pos_of_lt hh₀ (sq_lt_two_div_max_of_lt_limit hq hh₀.le hh₁)).2 v

/-- At `h = twoStageStabilityLimit b`, `twoStageStabilityDenom (twoStageStabilityLimit b) b = 0`. -/
theorem twoStageStabilityDenom_stabilityLimit (b : ℝ) :
    twoStageStabilityDenom (twoStageStabilityLimit b) b = 0 := by
  by_cases hq : b = 1 / 4
  · subst hq; rw [twoStageStabilityLimit_quarter, twoStageStabilityDenom_def]; norm_num
  · simp only [twoStageStabilityLimit_def, hq, ↓reduceIte, twoStageStabilityDenom_def]
    have hm_pos : 0 < max b (1 / 2 - b) := by
      have : b + (1 / 2 - b) = 1 / 2 := by ring
      linarith [le_max_left b (1 / 2 - b), le_max_right b (1 / 2 - b)]
    rw [Real.sq_sqrt (div_nonneg (by norm_num) hm_pos.le)]
    rcases le_total b (1 / 2 - b) with hle | hle
    · rw [max_eq_right hle, mul_div_cancel₀ _ (by linarith), sub_self, mul_zero, zero_mul]
    · rw [max_eq_left hle, mul_div_cancel₀ _ (by linarith), sub_self, zero_mul, zero_mul]

/-- Sharpness at the upper endpoint: at `h = twoStageStabilityLimit b`, the propagator is
unbounded for every real `b`. -/
theorem twoStageOscillatorMatrix_stabilityLimit_unbounded (b : ℝ) :
    ∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ,
      R < ‖twoStageOscillatorMatrix (twoStageStabilityLimit b) b ^ I *ᵥ v‖ := by
  by_cases hq : b = 1 / 4
  · subst hq; rw [twoStageStabilityLimit_quarter]
    exact twoStageOscillatorMatrix_quarter_four_unbounded
  · exact twoStageOscillatorMatrix_unbounded_of_eq_zero
      (twoStageStabilityLimit_pos b).ne' hq (twoStageStabilityDenom_stabilityLimit b)

/-- Whenever `hbar > twoStageStabilityLimit b` (`0 < b < 1 / 2`), there exists `h ∈ (0, hbar)`
with strictly negative `twoStageStabilityDenom h b` and exponential blowup. -/
theorem exists_mem_Ioo_neg_of_gt_limit {b hbar : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1 / 2)
    (hhbar : twoStageStabilityLimit b < hbar) :
    ∃ h ∈ Set.Ioo (0 : ℝ) hbar, twoStageStabilityDenom h b < 0 ∧
      ∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ, R < ‖twoStageOscillatorMatrix h b ^ I *ᵥ v‖ := by
  by_cases hq : b = 1 / 4
  · subst hq; rw [twoStageStabilityLimit_quarter] at hhbar
    have hden := twoStageStabilityDenom_quarter_neg_of_four_lt (by linarith : 4 < (4 + hbar) / 2)
    exact ⟨(4 + hbar) / 2, ⟨by linarith, by linarith⟩, hden,
      twoStageOscillatorMatrix_unbounded_of_neg (by linarith) hden⟩
  · set L := twoStageStabilityLimit b
    have hL_pos : 0 < L := twoStageStabilityLimit_pos b
    set h := min (2 * Real.sqrt 2) ((L + hbar) / 2)
    have hh_gt : L < h := lt_min (twoStageStabilityLimit_lt_two_sqrt_two hq) (by linarith)
    have hh_pos : 0 < h := lt_trans hL_pos hh_gt
    have hL_eq : L ^ 2 = 2 / max b (1 / 2 - b) := by
      simp only [L, twoStageStabilityLimit_def, hq, ↓reduceIte]
      exact Real.sq_sqrt (div_nonneg (by norm_num) (lt_max_of_lt_left hb₀).le)
    have hsq_gt : 2 / max b (1 / 2 - b) < h ^ 2 := by
      rw [← hL_eq]; exact sq_lt_sq' (by linarith) hh_gt
    have hsq_le_8 : h ^ 2 ≤ 8 := by
      have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      calc h ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) (min_le_left _ _)
        _ = 8 := h8
    have hm_lt : min b (1 / 2 - b) < 1 / 4 := by
      by_contra hge
      have h14 : 1 / 4 ≤ min b (1 / 2 - b) := not_lt.mp hge
      exact hq (by linarith [min_le_left b (1 / 2 - b), min_le_right b (1 / 2 - b)])
    have h8_lt : 8 < 2 / min b (1 / 2 - b) := by
      rw [lt_div_iff₀ (lt_min hb₀ (by linarith))]; linarith
    have hden := twoStageStabilityDenom_neg_of_between_roots hb₀ hb₁ hsq_gt
      (lt_of_le_of_lt hsq_le_8 h8_lt)
    exact ⟨h, ⟨hh_pos, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, hden,
      twoStageOscillatorMatrix_unbounded_of_neg hh_pos.ne' hden⟩

/-- No real parameter `b` avoids instability across `(0, hbar]` when `4 ≤ hbar`. -/
theorem exists_mem_Ioc_unbounded_of_four_le (b : ℝ) {hbar : ℝ} (hhbar : 4 ≤ hbar) :
    ∃ h ∈ Set.Ioc (0 : ℝ) hbar, twoStageStabilityDenom h b ≤ 0 ∧
      ∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ, R < ‖twoStageOscillatorMatrix h b ^ I *ᵥ v‖ :=
  ⟨twoStageStabilityLimit b,
    ⟨twoStageStabilityLimit_pos b, (twoStageStabilityLimit_le_four b).trans hhbar⟩,
    (twoStageStabilityDenom_stabilityLimit b).le,
    twoStageOscillatorMatrix_stabilityLimit_unbounded b⟩

end OscillatorMatrix

/-! ### 3. BCSS Energy-Error Bound $\rho(h, b)$ and Analytic Properties -/

section BCSSBound

/-- Real rational formula for $\rho(h, b)$, using the reduced Verlet formula when $b = 1/4$ and
$h^2 < 16$ and totalized as $0$ where the denominator is $\le 0$. -/
noncomputable def bcssRhoReal (h b : ℝ) : ℝ :=
  if b = 1 / 4 then
    if h ^ 2 < 16 then h ^ 4 / (512 * (1 - h ^ 2 / 16)) else 0
  else if 0 < twoStageStabilityDenom h b then
    h ^ 4 * (2 * b ^ 2 * (1 / 2 - b) * h ^ 2 + 4 * b ^ 2 - 6 * b + 1) ^ 2 /
      (8 * twoStageStabilityDenom h b)
  else 0

/-- Literal extended-real BCSS energy-error bound `bcssRhoRaw h b : WithTop ℝ`, returning `⊤`
whenever `twoStageStabilityDenom h b ≤ 0` (including the removable singularity `(2√2, 1/4)`). -/
noncomputable def bcssRhoRaw (h b : ℝ) : WithTop ℝ :=
  if 0 < twoStageStabilityDenom h b then
    ((h ^ 4 * (2 * b ^ 2 * (1 / 2 - b) * h ^ 2 + 4 * b ^ 2 - 6 * b + 1) ^ 2 /
        (8 * twoStageStabilityDenom h b) : ℝ) : WithTop ℝ)
  else ⊤

/-- Extended-real BCSS energy-error bound `bcssRho h b : WithTop ℝ` with the removable singularity
at `(2√2, 1/4)` cancelled to `h^4 / (512 * (1 - h^2 / 16))` on `h^2 < 16`. -/
noncomputable def bcssRho (h b : ℝ) : WithTop ℝ :=
  if b = 1 / 4 then
    if h ^ 2 < 16 then ((h ^ 4 / (512 * (1 - h ^ 2 / 16)) : ℝ) : WithTop ℝ) else ⊤
  else bcssRhoRaw h b

lemma bcssRhoReal_def (h b : ℝ) :
    bcssRhoReal h b = if b = 1 / 4 then if h ^ 2 < 16 then h ^ 4 / (512 * (1 - h ^ 2 / 16)) else 0
      else if 0 < twoStageStabilityDenom h b then
        h ^ 4 * (2 * b ^ 2 * (1 / 2 - b) * h ^ 2 + 4 * b ^ 2 - 6 * b + 1) ^ 2 /
          (8 * twoStageStabilityDenom h b)
      else 0 := rfl

lemma bcssRhoRaw_def (h b : ℝ) :
    bcssRhoRaw h b = if 0 < twoStageStabilityDenom h b then
      ((h ^ 4 * (2 * b ^ 2 * (1 / 2 - b) * h ^ 2 + 4 * b ^ 2 - 6 * b + 1) ^ 2 /
          (8 * twoStageStabilityDenom h b) : ℝ) : WithTop ℝ) else ⊤ := rfl

lemma bcssRho_def (h b : ℝ) :
    bcssRho h b = if b = 1 / 4 then
      if h ^ 2 < 16 then ((h ^ 4 / (512 * (1 - h ^ 2 / 16)) : ℝ) : WithTop ℝ) else ⊤
    else bcssRhoRaw h b := rfl

@[simp, grind =] lemma bcssRhoReal_zero (b : ℝ) : bcssRhoReal 0 b = 0 := by
  rw [bcssRhoReal_def]; split_ifs <;> simp

@[simp, grind =] lemma bcssRhoRaw_zero (b : ℝ) : bcssRhoRaw 0 b = (0 : ℝ) := by
  rw [bcssRhoRaw_def]; split_ifs with h <;> simp at h ⊢

@[simp, grind =] lemma bcssRho_zero (b : ℝ) : bcssRho 0 b = (0 : ℝ) := by
  rw [bcssRho_def]; split_ifs with hb h16
  · simp
  · norm_num at h16
  · exact bcssRhoRaw_zero b

/-- When `0 < twoStageStabilityDenom h b`, both `bcssRho` and `bcssRhoRaw` agree with
`bcssRhoReal`. -/
theorem bcssRho_eq_bcssRhoRaw_of_pos {h b : ℝ} (hden : 0 < twoStageStabilityDenom h b) :
    bcssRho h b = bcssRhoRaw h b ∧ bcssRhoRaw h b = ↑(bcssRhoReal h b) := by
  by_cases hb : b = 1 / 4
  · subst hb
    have hsq : (2 - (1 / 4 : ℝ) * h ^ 2) * (2 - (1 / 2 - 1 / 4 : ℝ) * h ^ 2) =
        (2 - (1 / 4 : ℝ) * h ^ 2) ^ 2 := by ring
    have hf3 : 0 < 1 - (1 / 4 : ℝ) * (1 / 2 - 1 / 4) * h ^ 2 := by
      rw [twoStageStabilityDenom_def, hsq] at hden
      nlinarith [mul_pos_iff.mp hden, sq_nonneg (2 - (1 / 4 : ℝ) * h ^ 2)]
    have h16 : h ^ 2 < 16 := by linarith
    have h24 : 2 - h ^ 2 / 4 ≠ 0 := fun h0 ↦ by
      have : twoStageStabilityDenom h (1 / 4) = 0 := by
        rw [twoStageStabilityDenom_def, show 2 - (1 / 4 : ℝ) * h ^ 2 = 2 - h ^ 2 / 4 by ring, h0]
        norm_num
      linarith
    have heq : h ^ 4 * (2 * (1 / 4 : ℝ) ^ 2 * (1 / 2 - 1 / 4) * h ^ 2 +
          4 * (1 / 4 : ℝ) ^ 2 - 6 * (1 / 4 : ℝ) + 1) ^ 2 /
        (8 * twoStageStabilityDenom h (1 / 4)) = h ^ 4 / (512 * (1 - h ^ 2 / 16)) := by
      have hnum : (2 * (1 / 4 : ℝ) ^ 2 * (1 / 2 - 1 / 4) * h ^ 2 +
            4 * (1 / 4 : ℝ) ^ 2 - 6 * (1 / 4 : ℝ) + 1) ^ 2 = (2 - h ^ 2 / 4) ^ 2 / 64 := by ring
      have hden_eq : twoStageStabilityDenom h (1 / 4) =
          (2 - h ^ 2 / 4) ^ 2 * (1 - h ^ 2 / 16) := by
        rw [twoStageStabilityDenom_def]; ring
      have hden_pos : 0 < 8 * ((2 - h ^ 2 / 4) ^ 2 * (1 - h ^ 2 / 16)) := by
        have : 0 < (2 - h ^ 2 / 4) ^ 2 := sq_pos_of_ne_zero h24
        nlinarith
      have hden2_pos : 0 < 512 * (1 - h ^ 2 / 16) := by nlinarith
      rw [hnum, hden_eq, div_eq_div_iff hden_pos.ne' hden2_pos.ne']
      ring
    simp only [bcssRho_def, bcssRhoRaw_def, bcssRhoReal_def, h16, hden, ↓reduceIte, heq, and_self]
  · simp only [bcssRho_def, bcssRhoRaw_def, bcssRhoReal_def, hb, hden, ↓reduceIte, and_self]

/-- Algebraic identity `(B_h - C_h)^2 / (2 B_h C_h) = bcssRhoReal h b` whenever `h ≠ 0` and
`0 < twoStageStabilityDenom h b`. -/
theorem div_two_mul_eq_bcssRhoReal {h b : ℝ} (hh : h ≠ 0)
    (hden : 0 < twoStageStabilityDenom h b) :
    (twoStageOscB h b - twoStageOscC h b) ^ 2 / (2 * (twoStageOscB h b * twoStageOscC h b)) =
      bcssRhoReal h b := by
  have hraw := (bcssRho_eq_bcssRhoRaw_of_pos hden).2
  simp only [bcssRhoRaw_def, hden, ↓reduceIte] at hraw
  have hbcss_eq : bcssRhoReal h b =
      h ^ 4 * (2 * b ^ 2 * (1 / 2 - b) * h ^ 2 + 4 * b ^ 2 - 6 * b + 1) ^ 2 /
        (8 * twoStageStabilityDenom h b) := (WithTop.coe_eq_coe.mp hraw).symm
  rw [hbcss_eq, twoStageOscB_sub_twoStageOscC, (one_sub_twoStageOscA_sq h b).2]
  have hden_ne : twoStageStabilityDenom h b ≠ 0 := hden.ne'
  field_simp [hh, hden_ne]; ring

/-- Nonnegativity of `bcssRhoReal h b`. -/
theorem bcssRhoReal_nonneg (h b : ℝ) : 0 ≤ bcssRhoReal h b := by
  rw [bcssRhoReal_def]
  split_ifs with hb h16 hden
  · exact div_nonneg (by positivity) (by nlinarith)
  · exact le_rfl
  · exact div_nonneg (by positivity) (by positivity)
  · exact le_rfl

/-- At `h = 2 * √2` and `b = 1 / 4`, `bcssRhoRaw` is `⊤` while `bcssRho` equals `1 / 4`. -/
theorem bcssRho_quarter_two_sqrt_two :
    bcssRhoRaw (2 * Real.sqrt 2) (1 / 4) = ⊤ ∧
      bcssRho (2 * Real.sqrt 2) (1 / 4) = ↑(1 / 4 : ℝ) := by
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h4 : (2 * Real.sqrt 2) ^ 4 = 64 := by
    calc (2 * Real.sqrt 2) ^ 4 = ((2 * Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 64 := by rw [hsq]; norm_num
  constructor
  · have hnot : ¬(0 < twoStageStabilityDenom (2 * Real.sqrt 2) (1 / 4)) := by
      rw [twoStageStabilityDenom_def, hsq]; norm_num
    simp only [bcssRhoRaw_def, hnot, ↓reduceIte]
  · have hlt : (2 * Real.sqrt 2) ^ 2 < 16 := by linarith
    simp only [bcssRho_def, hlt, ↓reduceIte]
    congr 1; rw [hsq, h4]; norm_num

/-- Reduced closed-form formula for `bcssRhoReal h (1 / 4)` whenever `h ^ 2 < 16`. -/
theorem bcssRhoReal_quarter_eq {h : ℝ} (hh : h ^ 2 < 16) :
    bcssRhoReal h (1 / 4) = h ^ 4 / (512 * (1 - h ^ 2 / 16)) := by
  simp only [bcssRhoReal_def, hh, ↓reduceIte]

/-- Inside `[0, twoStageStabilityLimit b)`, `bcssRho` is finite and equals `↑(bcssRhoReal h b)`. -/
theorem bcssRho_eq_coe_bcssRhoReal_of_lt {b h : ℝ} (hh₀ : 0 ≤ h)
    (hh₁ : h < twoStageStabilityLimit b) :
    bcssRho h b = ↑(bcssRhoReal h b) := by
  by_cases hq : b = 1 / 4
  · subst hq; rw [twoStageStabilityLimit_quarter] at hh₁
    have h16 : h ^ 2 < 16 := by nlinarith
    simp only [bcssRho_def, h16, ↓reduceIte, bcssRhoReal_quarter_eq h16]
  · rcases eq_or_lt_of_le hh₀ with rfl | hpos
    · rw [bcssRho_zero, bcssRhoReal_zero]
    · have hden :=
        (twoStageStabilityDenom_pos_of_lt hpos (sq_lt_two_div_max_of_lt_limit hq hh₀ hh₁)).1
      exact (bcssRho_eq_bcssRhoRaw_of_pos hden).1.trans (bcssRho_eq_bcssRhoRaw_of_pos hden).2

/-- For `b = 1 / 4` and `4 ≤ h`, `bcssRho h (1 / 4) = ⊤`. -/
theorem bcssRho_quarter_eq_top_of_ge_four {h : ℝ} (hh : 4 ≤ h) :
    bcssRho h (1 / 4) = ⊤ := by
  have h16 : ¬(h ^ 2 < 16) := by nlinarith
  simp only [bcssRho_def, h16, ↓reduceIte]

/-- At the stability limit `h = twoStageStabilityLimit b`, `bcssRho` evaluates to `⊤` for every
real `b`. -/
theorem bcssRho_eq_top_at_stabilityLimit (b : ℝ) :
    bcssRho (twoStageStabilityLimit b) b = ⊤ := by
  by_cases hq : b = 1 / 4
  · subst hq; rw [twoStageStabilityLimit_quarter]; exact bcssRho_quarter_eq_top_of_ge_four le_rfl
  · have hnot : ¬(0 < twoStageStabilityDenom (twoStageStabilityLimit b) b) := by
      rw [twoStageStabilityDenom_stabilityLimit b]; exact lt_irrefl 0
    simp only [bcssRho_def, hq, bcssRhoRaw_def, hnot, ↓reduceIte]

/-- Whenever `twoStageStabilityLimit b < hbar` (`0 < b < 1 / 2`), there exists `h ∈ (0, hbar)`
with `bcssRho h b = ⊤`. -/
theorem exists_lt_bcssRho_eq_top_of_gt_limit {b hbar : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1 / 2)
    (hhbar : twoStageStabilityLimit b < hbar) :
    ∃ h ∈ Set.Ioo (0 : ℝ) hbar, bcssRho h b = ⊤ := by
  obtain ⟨h, hh_mem, hden, _⟩ := exists_mem_Ioo_neg_of_gt_limit hb₀ hb₁ hhbar
  refine ⟨h, hh_mem, ?_⟩
  by_cases hq : b = 1 / 4
  · subst hq
    have h16 : ¬(h ^ 2 < 16) := fun hlt ↦ by
      rw [twoStageStabilityDenom_def,
        show (2 - (1 / 4 : ℝ) * h ^ 2) * (2 - (1 / 2 - 1 / 4 : ℝ) * h ^ 2) =
          (2 - (1 / 4 : ℝ) * h ^ 2) ^ 2 by ring] at hden
      nlinarith [sq_nonneg (2 - (1 / 4 : ℝ) * h ^ 2)]
    simp only [bcssRho_def, h16, ↓reduceIte]
  · have hnot : ¬(0 < twoStageStabilityDenom h b) := not_lt_of_gt hden
    simp only [bcssRho_def, hq, bcssRhoRaw_def, hnot, ↓reduceIte]

/-- `bcssRhoReal · (1 / 4)` diverges to `+∞` as `h → 4⁻` on `(0, 4)`. -/
theorem exists_mem_Ioo_four_lt_bcssRhoReal_quarter (R : ℝ) :
    ∃ h ∈ Set.Ioo (0 : ℝ) 4, R < bcssRhoReal h (1 / 4) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (64 * max R 0)
  set t : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have ht12 : 1 / 2 ≤ t := by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp [t]; linarith
  have ht1 : t < 1 := by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    dsimp [t]; linarith
  refine ⟨4 * t, ⟨by linarith, by linarith⟩, ?_⟩
  rw [bcssRhoReal_quarter_eq (by nlinarith)]
  have h1t_pos : 0 < 1 - t := by linarith
  have hden_pos : 0 < 512 * (1 - (4 * t) ^ 2 / 16) := by nlinarith
  have hpow4 : (1 / 16 : ℝ) ≤ t ^ 4 := by
    have : (1 / 2 : ℝ) ^ 4 ≤ t ^ 4 := by gcongr
    linarith
  have hlow : (1 : ℝ) / (64 * (1 - t)) ≤ (4 * t) ^ 4 / (512 * (1 - (4 * t) ^ 2 / 16)) := by
    rw [le_div_iff₀ hden_pos, show 512 * (1 - (4 * t) ^ 2 / 16) = 512 * (1 - t) * (1 + t) by ring]
    calc (1 : ℝ) / (64 * (1 - t)) * (512 * (1 - t) * (1 + t))
        = 8 * (1 + t) := by field_simp [h1t_pos.ne']; ring
      _ ≤ 16 := by linarith
      _ ≤ (4 * t) ^ 4 := by linarith
  have hval : (1 : ℝ) / (64 * (1 - t)) = ((n : ℝ) + 2) / 64 := by
    rw [show 1 - t = 1 / ((n : ℝ) + 2) by dsimp [t]; ring]
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn2]
  linarith [le_max_left R 0]

/-- Strict monotonicity of `bcssRhoReal · (1 / 4)` on `[0, 4)`. -/
theorem strictMonoOn_bcssRhoReal_quarter :
    StrictMonoOn (fun h ↦ bcssRhoReal h (1 / 4)) (Set.Ico 0 4) := by
  intro h₁ hh₁ h₂ hh₂ hlt; dsimp only
  rw [bcssRhoReal_quarter_eq (by nlinarith [hh₁.1, hh₁.2]),
    bcssRhoReal_quarter_eq (by nlinarith [hh₂.1, hh₂.2])]
  rw [div_lt_div_iff₀ (by nlinarith [hh₁.1, hh₁.2]) (by nlinarith [hh₂.1, hh₂.2])]
  have hpow_lt : h₁ ^ 4 < h₂ ^ 4 := by
    nlinarith [hh₁.1, hh₂.1, show h₁ ^ 2 < h₂ ^ 2 by nlinarith [hh₁.1, hh₂.1]]
  have hd_lt : 512 * (1 - h₂ ^ 2 / 16) ≤ 512 * (1 - h₁ ^ 2 / 16) := by nlinarith [hh₁.1, hh₂.1]
  have h1 : h₁ ^ 4 * (512 * (1 - h₂ ^ 2 / 16)) ≤ h₁ ^ 4 * (512 * (1 - h₁ ^ 2 / 16)) :=
    mul_le_mul_of_nonneg_left hd_lt (pow_nonneg hh₁.1 4)
  have h2 : h₁ ^ 4 * (512 * (1 - h₁ ^ 2 / 16)) < h₂ ^ 4 * (512 * (1 - h₁ ^ 2 / 16)) :=
    mul_lt_mul_of_pos_right hpow_lt (by nlinarith [hh₁.1, hh₁.2])
  exact h1.trans_lt h2

/-- Continuity of `bcssRhoReal · (1 / 4)` on `[0, 4)`. -/
theorem continuousOn_bcssRhoReal_quarter :
    ContinuousOn (fun h ↦ bcssRhoReal h (1 / 4)) (Set.Ico 0 4) := by
  have heq : Set.EqOn (fun h ↦ bcssRhoReal h (1 / 4))
      (fun h ↦ h ^ 4 / (512 * (1 - h ^ 2 / 16))) (Set.Ico 0 4) := fun h hh ↦
    bcssRhoReal_quarter_eq (by nlinarith [hh.1, hh.2])
  refine ContinuousOn.congr (ContinuousOn.div (by fun_prop) (by fun_prop) fun h hh ↦ ?_) heq
  nlinarith [hh.1, hh.2]

/-- Continuity of `bcssRhoReal · b` on `[0, twoStageStabilityLimit b)` for any real `b`. -/
theorem continuousOn_bcssRhoReal_Ico_limit (b : ℝ) :
    ContinuousOn (fun h ↦ bcssRhoReal h b) (Set.Ico 0 (twoStageStabilityLimit b)) := by
  by_cases hq : b = 1 / 4
  · subst hq; rw [twoStageStabilityLimit_quarter]; exact continuousOn_bcssRhoReal_quarter
  · have hpos_den : ∀ h ∈ Set.Ico 0 (twoStageStabilityLimit b),
        0 < twoStageStabilityDenom h b := fun h hh ↦ by
      rcases eq_or_lt_of_le hh.1 with rfl | hpos
      · rw [twoStageStabilityDenom_zero]; norm_num
      · exact (twoStageStabilityDenom_pos_of_lt hpos
          (sq_lt_two_div_max_of_lt_limit hq hh.1 hh.2)).1
    have heq : Set.EqOn (fun h ↦ bcssRhoReal h b)
        (fun h ↦ h ^ 4 * (2 * b ^ 2 * (1 / 2 - b) * h ^ 2 + 4 * b ^ 2 - 6 * b + 1) ^ 2 /
          (8 * twoStageStabilityDenom h b))
        (Set.Ico 0 (twoStageStabilityLimit b)) := fun h hh ↦ by
      dsimp only; simp only [bcssRhoReal_def, hq, hpos_den h hh, ↓reduceIte]
    have hcont_den : Continuous fun h : ℝ ↦ 8 * twoStageStabilityDenom h b := by
      simp_rw [twoStageStabilityDenom_def]; fun_prop
    refine ContinuousOn.congr
      (ContinuousOn.div (by fun_prop) hcont_den.continuousOn fun h hh ↦ ?_) heq
    exact (mul_pos (by norm_num) (hpos_den h hh)).ne'

/-- Continuity of `bcssRhoReal · b` on `[0, hbar)` whenever `hbar ≤ twoStageStabilityLimit b`. -/
theorem continuousOn_bcssRhoReal_of_lt {b hbar : ℝ} (hhbar : hbar ≤ twoStageStabilityLimit b) :
    ContinuousOn (fun h ↦ bcssRhoReal h b) (Set.Ico 0 hbar) :=
  (continuousOn_bcssRhoReal_Ico_limit b).mono (Set.Ico_subset_Ico_right hhbar)

end BCSSBound

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete instability separation witness: at `h = 26 / 10` (`2.6`), McLachlan's parameter
`b = 1932 / 10000` (`0.1932`) violates stability (`twoStageStabilityDenom < 0`) and exhibits
unbounded exponential blowup, whereas `b = 1 / 4` stays uniformly bounded for all iterates. -/
theorem exists_twoStage_stability_separation_witness :
    (∃ v : Fin 2 → ℝ, ∀ R : ℝ, ∃ I : ℕ,
      R < ‖twoStageOscillatorMatrix (26 / 10) (1932 / 10000) ^ I *ᵥ v‖) ∧
    (∀ v : Fin 2 → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ I : ℕ,
      ‖twoStageOscillatorMatrix (26 / 10) (1 / 4) ^ I *ᵥ v‖ ≤ C) := by
  constructor
  · refine twoStageOscillatorMatrix_unbounded_of_neg (by norm_num) ?_
    rw [twoStageStabilityDenom_def]; norm_num
  · exact twoStageOscillatorMatrix_quarter_pow_bounded (by norm_num) (by norm_num)

end Witnesses

end NumericalAnalysis
