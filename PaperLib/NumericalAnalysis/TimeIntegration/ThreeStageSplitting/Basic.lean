module

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Three-Stage Symmetric Splitting Integrators and Hyperbola Resonance

Foundational theory of the two-parameter family of three-stage palindromic splitting integrators
$\psi_h(a, b) = \varphi_{b h}^B \circ \varphi_{a h}^A \circ \varphi_{(1/2 - b) h}^B \circ
\varphi_{(1 - 2a) h}^A \circ \varphi_{(1/2 - b) h}^B \circ \varphi_{a h}^A \circ \varphi_{b h}^B$
on separable Hamiltonian and oscillatory systems (Blanes–Casas–Sanz-Serna 2014;
Campos–Sanz-Serna 2017):

1. **Stage weights, velocity-Verlet specialization, and FSAL force reuse**:
   `NumericalAnalysis.threeStageWeights`, consistency, palindromic time-reversibility, Fréchet
   symplecticity via `SeparableSplitting`, exact specialization at $(a, b) = (1/3, 1/6)$ to three
   velocity-Verlet substeps of size $h / 3$, and `NumericalAnalysis.threeStageFusedWeights` proving
   that $I \ge 1$ consecutive steps require only $3 I + 1$ kick evaluations (First Same As Last).
2. **Standard harmonic oscillator propagator matrix**:
   `NumericalAnalysis.threeStageOscA`, `NumericalAnalysis.threeStageOscB`,
   `NumericalAnalysis.threeStageOscC`, `NumericalAnalysis.threeStageOscillatorMatrix`, and
   `NumericalAnalysis.threeStageOscillatorStep`, exact bridge to `SeparableSplitting.splittingStep`,
   unit determinant $A_h^2 - B_h C_h = 1$, time-reversal conjugation $M(-h, a, b) M(h, a, b) = I_2$,
   exact $I$-step trigonometric power formula on $|A_h(a, b)| < 1$, and uniform orbit boundedness.
3. **Hyperbola constraint and universal period-2 resonance**:
   `NumericalAnalysis.IsThreeStageHyperbola` ($6 a b - 2 a - b + 1 / 2 = 0$) and parameterization
   `NumericalAnalysis.threeStageHyperbolaA`, characterization of the positive-weight locus
   $(a, b) \in (0, 1/2)^2$ by $b \in (0, 1/4)$, and universal period-$2$ removable resonance
   $M(h_*, a(b), b) = -I_2$ at $h_* = \sqrt{8(1 - 3b)} / (1 - 2b)$ for all $b < 1/3$.

## Main declarations

- `NumericalAnalysis.threeStageWeights`, `NumericalAnalysis.threeStageFusedWeights`,
  `NumericalAnalysis.isConsistentWeights_threeStageWeights`,
  `NumericalAnalysis.isTimeSymmetricWeights_threeStageWeights`,
  `NumericalAnalysis.splittingStep_threeStageWeights_neg_self`,
  `NumericalAnalysis.isSymplecticFDerivAt_threeStageWeights`,
  `NumericalAnalysis.driftCount_threeStageWeights`,
  `NumericalAnalysis.kickCount_threeStageWeights`,
  `NumericalAnalysis.splittingStep_threeStageWeights_vv3`,
  `NumericalAnalysis.kickCount_threeStageFusedWeights`,
  `NumericalAnalysis.driftCount_threeStageFusedWeights`,
  `NumericalAnalysis.splittingStep_threeStageFusedWeights`.
- `NumericalAnalysis.threeStageOscA`, `NumericalAnalysis.threeStageOscB`,
  `NumericalAnalysis.threeStageOscC`, `NumericalAnalysis.threeStageOscillatorMatrix`,
  `NumericalAnalysis.threeStageOscillatorStep`,
  `NumericalAnalysis.threeStageOscillatorStep_eq_splittingStep`,
  `NumericalAnalysis.threeStageOscillatorMatrix_mulVec`,
  `NumericalAnalysis.det_threeStageOscillatorMatrix`,
  `NumericalAnalysis.one_sub_threeStageOscA_sq`,
  `NumericalAnalysis.threeStageOscillatorMatrix_neg_mul`,
  `NumericalAnalysis.threeStageOscillatorMatrix_pow_of_abs_lt_one`,
  `NumericalAnalysis.threeStageOscillatorMatrix_pow_bounded`.
- `NumericalAnalysis.IsThreeStageHyperbola`, `NumericalAnalysis.threeStageHyperbolaA`,
  `NumericalAnalysis.isThreeStageHyperbola_iff_eq_hyperbolaA`,
  `NumericalAnalysis.isThreeStageHyperbola_hyperbolaA`,
  `NumericalAnalysis.isThreeStageHyperbola_vv3`,
  `NumericalAnalysis.isThreeStageHyperbola_pos_locus`,
  `NumericalAnalysis.threeStageHyperbolaA_mem_Ioo`,
  `NumericalAnalysis.threeStageOscA_hyperbola_resonance`,
  `NumericalAnalysis.threeStageOscB_hyperbola_resonance`,
  `NumericalAnalysis.threeStageOscC_hyperbola_resonance`,
  `NumericalAnalysis.threeStageOscillatorMatrix_hyperbola_resonance`,
  `NumericalAnalysis.threeStageOscillatorMatrix_hyperbola_resonance_pow_bounded`,
  `NumericalAnalysis.exists_threeStage_hyperbola_resonance_witness`.
-/

public section

open Matrix Real Set
open scoped InnerProductSpace

namespace NumericalAnalysis

/-! ### 1. Three-Stage Splitting Weights, VV3 Specialization, and FSAL Force Reuse -/

section StageWeights

/-- Stage weight list for the two-parameter three-stage palindromic splitting scheme
$\psi_h(a, b) = \varphi_{b h}^B \circ \varphi_{a h}^A \circ \varphi_{(1/2 - b) h}^B \circ
\varphi_{(1 - 2a) h}^A \circ \varphi_{(1/2 - b) h}^B \circ \varphi_{a h}^A \circ
\varphi_{b h}^B$. -/
noncomputable def threeStageWeights (a b : ℝ) : List (ℝ ⊕ ℝ) :=
  [Sum.inr b, Sum.inl a, Sum.inr (1 / 2 - b), Sum.inl (1 - 2 * a),
    Sum.inr (1 / 2 - b), Sum.inl a, Sum.inr b]

lemma threeStageWeights_def (a b : ℝ) :
    threeStageWeights a b =
      [Sum.inr b, Sum.inl a, Sum.inr (1 / 2 - b), Sum.inl (1 - 2 * a),
        Sum.inr (1 / 2 - b), Sum.inl a, Sum.inr b] := by
  unfold threeStageWeights; rfl

@[simp, grind =] theorem reverse_threeStageWeights (a b : ℝ) :
    (threeStageWeights a b).reverse = threeStageWeights a b := by
  rw [threeStageWeights_def]; rfl

/-- The three-stage splitting weights are first-order consistent for all real `a, b`. -/
theorem isConsistentWeights_threeStageWeights (a b : ℝ) :
    SeparableSplitting.IsConsistentWeights (threeStageWeights a b) := by
  rw [SeparableSplitting.isConsistentWeights_iff, threeStageWeights_def]
  constructor <;> simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id_eq,
    List.sum_cons, List.sum_nil] <;> ring

/-- The three-stage splitting weights are palindromic (time-symmetric) for all real `a, b`. -/
theorem isTimeSymmetricWeights_threeStageWeights (a b : ℝ) :
    SeparableSplitting.IsTimeSymmetricWeights (threeStageWeights a b) := by
  rw [SeparableSplitting.isTimeSymmetricWeights_iff, reverse_threeStageWeights]

/-- Exact time-reversibility of the three-stage splitting step for any drift/kick pair. -/
theorem splittingStep_threeStageWeights_neg_self {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P) (a b h : ℝ) (z : P × Q) :
    SeparableSplitting.splittingStep drift kick (threeStageWeights a b) (-h)
      (SeparableSplitting.splittingStep drift kick (threeStageWeights a b) h z) = z :=
  (isTimeSymmetricWeights_threeStageWeights a b).splittingStep_neg_self drift kick h z

/-- Symplecticity of the three-stage splitting map on inner-product phase spaces `E × E`. -/
theorem isSymplecticFDerivAt_threeStageWeights {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {drift kick : E → E}
    (hdrift : ∀ p : E, ∃ L_d : E →L[ℝ] E, HasFDerivAt drift L_d p ∧
      ∀ u v : E, ⟪L_d u, v⟫_ℝ = ⟪u, L_d v⟫_ℝ)
    (hkick : ∀ q : E, ∃ L_k : E →L[ℝ] E, HasFDerivAt kick L_k q ∧
      ∀ u v : E, ⟪L_k u, v⟫_ℝ = ⟪u, L_k v⟫_ℝ)
    (a b h : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt
      (SeparableSplitting.splittingStep drift kick (threeStageWeights a b) h) z :=
  SeparableSplitting.isSymplecticFDerivAt_splittingStep hdrift hkick (threeStageWeights a b) h z

/-- Every single step of `threeStageWeights a b` performs `3` drift evaluations. -/
@[simp, grind =] theorem driftCount_threeStageWeights (a b : ℝ) :
    SeparableSplitting.driftCount (threeStageWeights a b) = 3 := by
  rw [threeStageWeights_def]; rfl

/-- Every single step of `threeStageWeights a b` performs `4` kick evaluations. -/
@[simp, grind =] theorem kickCount_threeStageWeights (a b : ℝ) :
    SeparableSplitting.kickCount (threeStageWeights a b) = 4 := by
  rw [threeStageWeights_def]; rfl

/-- At `(a, b) = (1 / 3, 1 / 6)`, one step of `threeStageWeights` equals three velocity-Verlet
substeps of size `h / 3` (VV3). -/
theorem splittingStep_threeStageWeights_vv3 {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P) (h : ℝ) (z : P × Q) :
    SeparableSplitting.splittingStep drift kick (threeStageWeights (1 / 3) (1 / 6)) h z =
      (SeparableSplitting.splittingStep drift kick
        SeparableSplitting.leapfrogKDKWeights (h / 3))^[3] z := by
  rw [threeStageWeights_def, Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_one, SeparableSplitting.leapfrogKDKWeights_def]
  simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
    SeparableSplitting.elemStage_inl, SeparableSplitting.elemStage_inr]
  rw [SeparableSplitting.kickStep_kickStep, SeparableSplitting.kickStep_kickStep]
  congr 1; · rw [show (1 / 2 : ℝ) * (h / 3) = (1 / 6 : ℝ) * h by ring]
  congr 1; · rw [show (1 : ℝ) * (h / 3) = (1 / 3 : ℝ) * h by ring]
  congr 1
  · rw [show (1 / 2 : ℝ) * (h / 3) + (1 / 2 : ℝ) * (h / 3) = (1 / 2 - 1 / 6 : ℝ) * h by ring]
  congr 1; · rw [show (1 : ℝ) * (h / 3) = (1 - 2 * (1 / 3 : ℝ)) * h by ring]
  congr 1
  · rw [show (1 / 2 : ℝ) * (h / 3) + (1 / 2 : ℝ) * (h / 3) = (1 / 2 - 1 / 6 : ℝ) * h by ring]
  congr 1; · rw [show (1 : ℝ) * (h / 3) = (1 / 3 : ℝ) * h by ring]
  rw [show (1 / 2 : ℝ) * (h / 3) = (1 / 6 : ℝ) * h by ring]

/-- FSAL-fused stage sequence for `I` consecutive steps of `threeStageWeights a b`, reducing kick
evaluations from `4 * I` to `3 * I + 1` for `I ≥ 1`. -/
noncomputable def threeStageFusedWeights (a b : ℝ) : ℕ → List (ℝ ⊕ ℝ)
  | 0 => []
  | 1 => threeStageWeights a b
  | n + 2 =>
    (threeStageFusedWeights a b (n + 1)).dropLast ++
      [Sum.inr (2 * b), Sum.inl a, Sum.inr (1 / 2 - b), Sum.inl (1 - 2 * a),
        Sum.inr (1 / 2 - b), Sum.inl a, Sum.inr b]

@[simp, grind =] lemma threeStageFusedWeights_zero (a b : ℝ) :
    threeStageFusedWeights a b 0 = [] := by simp only [threeStageFusedWeights]

@[simp, grind =] lemma threeStageFusedWeights_one (a b : ℝ) :
    threeStageFusedWeights a b 1 = threeStageWeights a b := by simp only [threeStageFusedWeights]

@[simp, grind =] lemma threeStageFusedWeights_succ_succ (a b : ℝ) (n : ℕ) :
    threeStageFusedWeights a b (n + 2) =
      (threeStageFusedWeights a b (n + 1)).dropLast ++
        [Sum.inr (2 * b), Sum.inl a, Sum.inr (1 / 2 - b), Sum.inl (1 - 2 * a),
          Sum.inr (1 / 2 - b), Sum.inl a, Sum.inr b] := by
  simp only [threeStageFusedWeights]

lemma threeStageFusedWeights_def (a b : ℝ) (I : ℕ) :
    threeStageFusedWeights a b I =
      match I with
      | 0 => [] | 1 => threeStageWeights a b
      | n + 2 => (threeStageFusedWeights a b (n + 1)).dropLast ++
          [Sum.inr (2 * b), Sum.inl a, Sum.inr (1 / 2 - b), Sum.inl (1 - 2 * a),
            Sum.inr (1 / 2 - b), Sum.inl a, Sum.inr b] := by
  cases I with
  | zero => exact threeStageFusedWeights_zero a b
  | succ k =>
    cases k with
    | zero => exact threeStageFusedWeights_one a b
    | succ m => exact threeStageFusedWeights_succ_succ a b m

private lemma threeStageFusedWeights_dropLast_append (a b : ℝ) :
    ∀ n : ℕ, (threeStageFusedWeights a b (n + 1)).dropLast ++ [Sum.inr b] =
      threeStageFusedWeights a b (n + 1)
  | 0 => by rw [threeStageFusedWeights_one, threeStageWeights_def]; rfl
  | n + 1 => by
    rw [threeStageFusedWeights_succ_succ]
    have hne : ([Sum.inr (2 * b), Sum.inl a, Sum.inr (1 / 2 - b), Sum.inl (1 - 2 * a),
        Sum.inr (1 / 2 - b), Sum.inl a, Sum.inr b] : List (ℝ ⊕ ℝ)) ≠ [] := by simp
    rw [List.dropLast_append_of_ne_nil hne, List.append_assoc]; rfl

/-- Exact FSAL kick count of `threeStageFusedWeights a b I`: `3 * I + 1` for every `I ≥ 1`. -/
theorem kickCount_threeStageFusedWeights (a b : ℝ) :
    ∀ {I : ℕ}, 1 ≤ I → SeparableSplitting.kickCount (threeStageFusedWeights a b I) = 3 * I + 1
  | 0, h => by omega
  | 1, _ => by rw [threeStageFusedWeights_one, kickCount_threeStageWeights]
  | n + 2, _ => by
    have ih := kickCount_threeStageFusedWeights a b (I := n + 1) (by omega)
    have hk := congrArg SeparableSplitting.kickCount (threeStageFusedWeights_dropLast_append a b n)
    rw [SeparableSplitting.kickCount_append] at hk
    have hdrop : SeparableSplitting.kickCount ((threeStageFusedWeights a b (n + 1)).dropLast) + 1 =
        3 * (n + 1) + 1 := by
      simpa only [SeparableSplitting.kickCount_cons_inr, SeparableSplitting.kickCount_nil, ih]
        using hk
    rw [threeStageFusedWeights_succ_succ, SeparableSplitting.kickCount_append]
    simp only [SeparableSplitting.kickCount_cons_inl, SeparableSplitting.kickCount_cons_inr,
      SeparableSplitting.kickCount_nil]
    omega

/-- Exact drift count of `threeStageFusedWeights a b I`: `3 * I` for every `I`. -/
theorem driftCount_threeStageFusedWeights (a b : ℝ) :
    ∀ I : ℕ, SeparableSplitting.driftCount (threeStageFusedWeights a b I) = 3 * I
  | 0 => by rw [threeStageFusedWeights_zero]; rfl
  | 1 => by rw [threeStageFusedWeights_one, driftCount_threeStageWeights]
  | n + 2 => by
    have ih := driftCount_threeStageFusedWeights a b (n + 1)
    have hd := congrArg SeparableSplitting.driftCount (threeStageFusedWeights_dropLast_append a b n)
    rw [SeparableSplitting.driftCount_append] at hd
    have hdrop : SeparableSplitting.driftCount ((threeStageFusedWeights a b (n + 1)).dropLast) =
        3 * (n + 1) := by
      simpa only [SeparableSplitting.driftCount_cons_inr, SeparableSplitting.driftCount_nil,
        add_zero, ih] using hd
    rw [threeStageFusedWeights_succ_succ, SeparableSplitting.driftCount_append, hdrop]
    simp only [SeparableSplitting.driftCount_cons_inl, SeparableSplitting.driftCount_cons_inr,
      SeparableSplitting.driftCount_nil]
    omega

/-- **FSAL Telescoping Theorem**: `I` consecutive steps of `threeStageWeights a b` coincide with
the single fused scheme `threeStageFusedWeights a b I`. -/
theorem splittingStep_threeStageFusedWeights {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P) (a b h : ℝ) :
    ∀ (I : ℕ) (z : P × Q),
      SeparableSplitting.splittingStep drift kick (threeStageFusedWeights a b I) h z =
        (SeparableSplitting.splittingStep drift kick (threeStageWeights a b) h)^[I] z
  | 0, _ => by rw [threeStageFusedWeights_zero]; rfl
  | 1, z => by simp
  | n + 2, z => by
    have ih := splittingStep_threeStageFusedWeights drift kick a b h (n + 1) z
    rw [Function.iterate_succ_apply', ← ih, ← threeStageFusedWeights_dropLast_append a b n]
    rw [threeStageFusedWeights_succ_succ, SeparableSplitting.splittingStep_append,
      SeparableSplitting.splittingStep_append, threeStageWeights_def]
    simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
      SeparableSplitting.elemStage_inl, SeparableSplitting.elemStage_inr]
    rw [SeparableSplitting.kickStep_kickStep, show b * h + b * h = 2 * b * h by ring]

end StageWeights

/-! ### 2. Standard Harmonic Oscillator Propagator Matrix -/

section OscillatorMatrix

/-- Diagonal entry $A_h(a, b)$ of the three-stage harmonic oscillator propagator. -/
noncomputable def threeStageOscA (h a b : ℝ) : ℝ :=
  1 - h ^ 2 / 2 + a * (1 / 2 - b) * (1 / 2 - a + b) * h ^ 4 -
    2 * a ^ 2 * b * (1 / 2 - a) * (1 / 2 - b) ^ 2 * h ^ 6

/-- Upper-right entry $B_h(a, b)$ of the three-stage harmonic oscillator propagator. -/
noncomputable def threeStageOscB (h a b : ℝ) : ℝ :=
  h - 2 * a * (1 - a) * (1 / 2 - b) * h ^ 3 +
    2 * a ^ 2 * (1 / 2 - a) * (1 / 2 - b) ^ 2 * h ^ 5

/-- Lower-left entry $C_h(a, b)$ of the three-stage harmonic oscillator propagator. -/
noncomputable def threeStageOscC (h a b : ℝ) : ℝ :=
  -h + (2 * a * b * (1 - b) - a / 2 + 1 / 4) * h ^ 3 +
    2 * a * b * (1 / 2 - b) * (a * (1 - b) - 1 / 2) * h ^ 5 +
    2 * a ^ 2 * b ^ 2 * (1 / 2 - a) * (1 / 2 - b) ^ 2 * h ^ 7

lemma threeStageOscA_def (h a b : ℝ) :
    threeStageOscA h a b =
      1 - h ^ 2 / 2 + a * (1 / 2 - b) * (1 / 2 - a + b) * h ^ 4 -
        2 * a ^ 2 * b * (1 / 2 - a) * (1 / 2 - b) ^ 2 * h ^ 6 := by unfold threeStageOscA; rfl

lemma threeStageOscB_def (h a b : ℝ) :
    threeStageOscB h a b =
      h - 2 * a * (1 - a) * (1 / 2 - b) * h ^ 3 +
        2 * a ^ 2 * (1 / 2 - a) * (1 / 2 - b) ^ 2 * h ^ 5 := by unfold threeStageOscB; rfl

lemma threeStageOscC_def (h a b : ℝ) :
    threeStageOscC h a b =
      -h + (2 * a * b * (1 - b) - a / 2 + 1 / 4) * h ^ 3 +
        2 * a * b * (1 / 2 - b) * (a * (1 - b) - 1 / 2) * h ^ 5 +
        2 * a ^ 2 * b ^ 2 * (1 / 2 - a) * (1 / 2 - b) ^ 2 * h ^ 7 := by unfold threeStageOscC; rfl

@[simp, grind =] lemma threeStageOscA_zero (a b : ℝ) : threeStageOscA 0 a b = 1 := by
  rw [threeStageOscA_def]; norm_num

@[simp, grind =] lemma threeStageOscB_zero (a b : ℝ) : threeStageOscB 0 a b = 0 := by
  rw [threeStageOscB_def]; norm_num

@[simp, grind =] lemma threeStageOscC_zero (a b : ℝ) : threeStageOscC 0 a b = 0 := by
  rw [threeStageOscC_def]; norm_num

/-- Exact $2 \times 2$ propagation matrix on the harmonic oscillator $\dot q = p$, $\dot p = -q$. -/
noncomputable def threeStageOscillatorMatrix (h a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => threeStageOscA h a b | 0, 1 => threeStageOscB h a b
    | 1, 0 => threeStageOscC h a b | 1, 1 => threeStageOscA h a b

lemma threeStageOscillatorMatrix_def (h a b : ℝ) :
    threeStageOscillatorMatrix h a b = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => threeStageOscA h a b | 0, 1 => threeStageOscB h a b
      | 1, 0 => threeStageOscC h a b | 1, 1 => threeStageOscA h a b := by
  unfold threeStageOscillatorMatrix; rfl

@[simp, grind =] lemma threeStageOscillatorMatrix_00 (h a b : ℝ) :
    threeStageOscillatorMatrix h a b 0 0 = threeStageOscA h a b := by
  unfold threeStageOscillatorMatrix; rfl

@[simp, grind =] lemma threeStageOscillatorMatrix_01 (h a b : ℝ) :
    threeStageOscillatorMatrix h a b 0 1 = threeStageOscB h a b := by
  unfold threeStageOscillatorMatrix; rfl

@[simp, grind =] lemma threeStageOscillatorMatrix_10 (h a b : ℝ) :
    threeStageOscillatorMatrix h a b 1 0 = threeStageOscC h a b := by
  unfold threeStageOscillatorMatrix; rfl

@[simp, grind =] lemma threeStageOscillatorMatrix_11 (h a b : ℝ) :
    threeStageOscillatorMatrix h a b 1 1 = threeStageOscA h a b := by
  unfold threeStageOscillatorMatrix; rfl

@[simp, grind =] theorem threeStageOscillatorMatrix_zero (a b : ℝ) :
    threeStageOscillatorMatrix 0 a b = 1 := by
  ext i j; revert i j; simp [Fin.forall_fin_two]

/-- One-step map of the three-stage integrator on the standard harmonic oscillator
$\mathbb{R}^2$. -/
noncomputable def threeStageOscillatorStep (h a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (threeStageOscA h a b * z.1 + threeStageOscB h a b * z.2,
    threeStageOscC h a b * z.1 + threeStageOscA h a b * z.2)

lemma threeStageOscillatorStep_def (h a b : ℝ) (z : ℝ × ℝ) :
    threeStageOscillatorStep h a b z =
      (threeStageOscA h a b * z.1 + threeStageOscB h a b * z.2,
        threeStageOscC h a b * z.1 + threeStageOscA h a b * z.2) := by
  unfold threeStageOscillatorStep; rfl

@[simp, grind =] lemma threeStageOscillatorStep_fst (h a b : ℝ) (z : ℝ × ℝ) :
    (threeStageOscillatorStep h a b z).1 =
      threeStageOscA h a b * z.1 + threeStageOscB h a b * z.2 := by
  unfold threeStageOscillatorStep; rfl

@[simp, grind =] lemma threeStageOscillatorStep_snd (h a b : ℝ) (z : ℝ × ℝ) :
    (threeStageOscillatorStep h a b z).2 =
      threeStageOscC h a b * z.1 + threeStageOscA h a b * z.2 := by
  unfold threeStageOscillatorStep; rfl

/-- Exact bridge between `threeStageOscillatorStep h a b` and `SeparableSplitting.splittingStep`. -/
theorem threeStageOscillatorStep_eq_splittingStep (h a b : ℝ) (z : ℝ × ℝ) :
    threeStageOscillatorStep h a b z =
      (SeparableSplitting.splittingStep (id : ℝ → ℝ) (fun q : ℝ ↦ -q)
        (threeStageWeights a b) h z.swap).swap := by
  rw [threeStageWeights_def]
  simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
    SeparableSplitting.elemStage_inl, SeparableSplitting.elemStage_inr,
    SeparableSplitting.driftStep_def, SeparableSplitting.kickStep_def, id_eq]
  ext <;> simp only [Prod.fst_swap, Prod.snd_swap, threeStageOscillatorStep_fst,
    threeStageOscillatorStep_snd, threeStageOscA_def, threeStageOscB_def,
    threeStageOscC_def] <;> ring

/-- Matrix-vector evaluation of `threeStageOscillatorMatrix`. -/
theorem threeStageOscillatorMatrix_mulVec (h a b : ℝ) (z : ℝ × ℝ) :
    (threeStageOscillatorMatrix h a b).mulVec ![z.1, z.2] =
      ![(threeStageOscillatorStep h a b z).1, (threeStageOscillatorStep h a b z).2] := by
  funext i; revert i
  simp [Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Determinant identity `A_h^2 - B_h C_h = 1`: `threeStageOscillatorMatrix` is symplectic. -/
@[simp, grind =] theorem det_threeStageOscillatorMatrix (h a b : ℝ) :
    (threeStageOscillatorMatrix h a b).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [threeStageOscillatorMatrix_00, threeStageOscillatorMatrix_01,
    threeStageOscillatorMatrix_10, threeStageOscillatorMatrix_11]
  rw [threeStageOscA_def, threeStageOscB_def, threeStageOscC_def]; ring

/-- Polynomial identity `1 - A_h(a, b)^2 = -B_h(a, b) C_h(a, b)`. -/
theorem one_sub_threeStageOscA_sq (h a b : ℝ) :
    1 - threeStageOscA h a b ^ 2 = -(threeStageOscB h a b * threeStageOscC h a b) := by
  rw [threeStageOscA_def, threeStageOscB_def, threeStageOscC_def]; ring

/-- Time-reversal inverse identity: `M(-h, a, b) * M(h, a, b) = 1`. -/
theorem threeStageOscillatorMatrix_neg_mul (h a b : ℝ) :
    threeStageOscillatorMatrix (-h) a b * threeStageOscillatorMatrix h a b = 1 := by
  have hAe : threeStageOscA (-h) a b = threeStageOscA h a b := by
    rw [threeStageOscA_def, threeStageOscA_def]; ring
  have hBo : threeStageOscB (-h) a b = -threeStageOscB h a b := by
    rw [threeStageOscB_def, threeStageOscB_def]; ring
  have hCo : threeStageOscC (-h) a b = -threeStageOscC h a b := by
    rw [threeStageOscC_def, threeStageOscC_def]; ring
  have hdet := one_sub_threeStageOscA_sq h a b
  ext i j; revert i j
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    threeStageOscillatorMatrix_00, threeStageOscillatorMatrix_01,
    threeStageOscillatorMatrix_10, threeStageOscillatorMatrix_11,
    hAe, hBo, hCo, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
    zero_ne_one, not_false_eq_true, one_ne_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Explicit `I`-th power of `threeStageOscillatorMatrix h a b` when `|A_h(a, b)| < 1`, setting
`θ = Real.arccos (A_h(a, b))`:
`M(h, a, b)^I = [[cos(I θ), α sin(I θ)], [β sin(I θ), cos(I θ)]]`. -/
theorem threeStageOscillatorMatrix_pow_of_abs_lt_one {h a b : ℝ} (hA : |threeStageOscA h a b| < 1)
    (I : ℕ) :
    let θ := Real.arccos (threeStageOscA h a b)
    let α := threeStageOscB h a b / Real.sin θ
    let β := threeStageOscC h a b / Real.sin θ
    threeStageOscillatorMatrix h a b ^ I = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => Real.cos ((I : ℝ) * θ) | 0, 1 => α * Real.sin ((I : ℝ) * θ)
      | 1, 0 => β * Real.sin ((I : ℝ) * θ) | 1, 1 => Real.cos ((I : ℝ) * θ) := by
  intro θ α β
  have hA1 : -1 < threeStageOscA h a b ∧ threeStageOscA h a b < 1 := abs_lt.mp hA
  have hcos : Real.cos θ = threeStageOscA h a b := Real.cos_arccos hA1.1.le hA1.2.le
  have hsin_sq : Real.sin θ ^ 2 = -(threeStageOscB h a b * threeStageOscC h a b) := by
    have h1 := one_sub_threeStageOscA_sq h a b
    nlinarith [Real.sin_sq_add_cos_sq θ, hcos]
  have hsin_ne : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hA1.2) (Real.arccos_lt_pi.mpr hA1.1)).ne'
  have hBC_ne : threeStageOscB h a b * threeStageOscC h a b ≠ 0 := by
    intro h0; rw [h0, neg_zero] at hsin_sq; exact pow_ne_zero 2 hsin_ne hsin_sq
  have hαβ : α * β = -1 := by
    dsimp [α, β]
    rw [div_mul_div_comm, ← sq, hsin_sq, div_neg, div_self hBC_ne]
  induction I with
  | zero => ext i j; revert i j; simp [Fin.forall_fin_two]
  | succ k ih =>
    rw [pow_succ, ih]
    have hB : threeStageOscB h a b = α * Real.sin θ := (div_mul_cancel₀ _ hsin_ne).symm
    have hC : threeStageOscC h a b = β * Real.sin θ := (div_mul_cancel₀ _ hsin_ne).symm
    ext i j; revert i j
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      threeStageOscillatorMatrix_00, threeStageOscillatorMatrix_01,
      threeStageOscillatorMatrix_10, threeStageOscillatorMatrix_11,
      ← hcos, hB, hC, Nat.cast_succ, add_mul, one_mul, Real.cos_add, Real.sin_add]
    refine ⟨⟨?_, by ring⟩, ⟨by ring, ?_⟩⟩ <;>
      calc _ = Real.cos ((k : ℝ) * θ) * Real.cos θ +
          (α * β) * (Real.sin ((k : ℝ) * θ) * Real.sin θ) := by ring
        _ = Real.cos ((k : ℝ) * θ) * Real.cos θ - Real.sin ((k : ℝ) * θ) * Real.sin θ := by
          rw [hαβ]; ring

/-- Uniform orbit boundedness when `|threeStageOscA h a b| < 1`. -/
theorem threeStageOscillatorMatrix_pow_bounded {h a b : ℝ} (hA : |threeStageOscA h a b| < 1)
    (v : Fin 2 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : ℕ, ‖threeStageOscillatorMatrix h a b ^ I *ᵥ v‖ ≤ C := by
  set θ := Real.arccos (threeStageOscA h a b)
  set α := threeStageOscB h a b / Real.sin θ
  set β := threeStageOscC h a b / Real.sin θ
  set K := max (|v 0| + |α| * |v 1|) (|β| * |v 0| + |v 1|)
  have hK : 0 ≤ K := le_max_of_le_left (by positivity)
  refine ⟨K, hK, fun I ↦ ?_⟩
  rw [threeStageOscillatorMatrix_pow_of_abs_lt_one hA I, pi_norm_le_iff_of_nonneg hK,
    Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Real.norm_eq_abs]
  constructor
  · calc |Real.cos ((I : ℝ) * θ) * v 0 + α * Real.sin ((I : ℝ) * θ) * v 1|
        ≤ |Real.cos ((I : ℝ) * θ) * v 0| + |α * Real.sin ((I : ℝ) * θ) * v 1| := abs_add_le _ _
      _ = |Real.cos ((I : ℝ) * θ)| * |v 0| + |α| * |Real.sin ((I : ℝ) * θ)| * |v 1| := by
          simp only [abs_mul]
      _ ≤ 1 * |v 0| + |α| * 1 * |v 1| := by
          gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
      _ ≤ K := by linarith [le_max_left (|v 0| + |α| * |v 1|) (|β| * |v 0| + |v 1|)]
  · calc |β * Real.sin ((I : ℝ) * θ) * v 0 + Real.cos ((I : ℝ) * θ) * v 1|
        ≤ |β * Real.sin ((I : ℝ) * θ) * v 0| + |Real.cos ((I : ℝ) * θ) * v 1| := abs_add_le _ _
      _ = |β| * |Real.sin ((I : ℝ) * θ)| * |v 0| + |Real.cos ((I : ℝ) * θ)| * |v 1| := by
          simp only [abs_mul]
      _ ≤ |β| * 1 * |v 0| + 1 * |v 1| := by
          gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
      _ ≤ K := by linarith [le_max_right (|v 0| + |α| * |v 1|) (|β| * |v 0| + |v 1|)]

end OscillatorMatrix

/-! ### 3. Hyperbola Constraint and Universal Period-2 Resonance -/

section HyperbolaResonance

/-- Campos–Sanz-Serna stability-maximizing hyperbola locus $6 a b - 2 a - b + 1 / 2 = 0$. -/
def IsThreeStageHyperbola (a b : ℝ) : Prop :=
  6 * a * b - 2 * a - b + 1 / 2 = 0

lemma isThreeStageHyperbola_def (a b : ℝ) :
    IsThreeStageHyperbola a b = (6 * a * b - 2 * a - b + 1 / 2 = 0) := by
  unfold IsThreeStageHyperbola; rfl

@[simp, grind =] lemma isThreeStageHyperbola_iff {a b : ℝ} :
    IsThreeStageHyperbola a b ↔ 6 * a * b - 2 * a - b + 1 / 2 = 0 := by
  unfold IsThreeStageHyperbola; exact Iff.rfl

/-- Explicit rational parameterization $a(b) = (b - 1/2) / (6b - 2)$ along the hyperbola. -/
noncomputable def threeStageHyperbolaA (b : ℝ) : ℝ :=
  (b - 1 / 2) / (6 * b - 2)

lemma threeStageHyperbolaA_def (b : ℝ) :
    threeStageHyperbolaA b = (b - 1 / 2) / (6 * b - 2) := by
  unfold threeStageHyperbolaA; rfl

/-- At the velocity-Verlet value $b = 1/6$, the hyperbola parameterization gives $a(1/6) = 1/3$. -/
theorem threeStageHyperbolaA_sixth : threeStageHyperbolaA (1 / 6) = 1 / 3 := by
  rw [threeStageHyperbolaA_def]; norm_num

/-- Away from the asymptote $b = 1/3$, $(a, b)$ lies on the hyperbola if and only if
$a = \mathrm{threeStageHyperbolaA}(b)$. -/
theorem isThreeStageHyperbola_iff_eq_hyperbolaA {a b : ℝ} (hb : b ≠ 1 / 3) :
    IsThreeStageHyperbola a b ↔ a = threeStageHyperbolaA b := by
  have hden : 6 * b - 2 ≠ 0 := fun h0 ↦ hb (by linarith)
  rw [isThreeStageHyperbola_iff, threeStageHyperbolaA_def,
    show 6 * a * b - 2 * a - b + 1 / 2 = a * (6 * b - 2) - (b - 1 / 2) by ring,
    sub_eq_zero, eq_div_iff hden]

/-- For every $b \ne 1/3$, $(\mathrm{threeStageHyperbolaA}(b), b)$ lies on the hyperbola. -/
theorem isThreeStageHyperbola_hyperbolaA {b : ℝ} (hb : b ≠ 1 / 3) :
    IsThreeStageHyperbola (threeStageHyperbolaA b) b :=
  (isThreeStageHyperbola_iff_eq_hyperbolaA hb).mpr rfl

/-- The velocity-Verlet specialization $(a, b) = (1/3, 1/6)$ lies on the hyperbola. -/
theorem isThreeStageHyperbola_vv3 : IsThreeStageHyperbola (1 / 3) (1 / 6) := by
  rw [isThreeStageHyperbola_iff]; norm_num

/-- Along the hyperbola, $a(b) \in (1/4, 1/2)$ for every $b \in (0, 1/4)$. -/
theorem threeStageHyperbolaA_mem_Ioo {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    threeStageHyperbolaA b ∈ Set.Ioo (1 / 4) (1 / 2) := by
  have hden : 0 < 2 - 6 * b := by linarith [hb.2]
  have heq : threeStageHyperbolaA b = (1 / 2 - b) / (2 - 6 * b) := by
    rw [threeStageHyperbolaA_def, div_eq_div_iff (by linarith) hden.ne']; ring
  rw [heq, Set.mem_Ioo]
  refine ⟨(lt_div_iff₀ hden).mpr (by linarith [hb.1]),
    (div_lt_iff₀ hden).mpr (by linarith [hb.2])⟩

/-- Positive-weight locus along the hyperbola: for $b \in (0, 1/2)$ with
`IsThreeStageHyperbola a b`, we have $a \in (0, 1/2)$ if and only if $b \in (0, 1/4)$. -/
theorem isThreeStageHyperbola_pos_locus {a b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hhyp : IsThreeStageHyperbola a b) :
    a ∈ Set.Ioo (0 : ℝ) (1 / 2) ↔ b ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
  rw [isThreeStageHyperbola_iff] at hhyp
  constructor
  · rintro ⟨ha₀, ha₁⟩
    refine ⟨hb.1, ?_⟩
    have hb13 : b < 1 / 3 := by
      by_contra hge
      have h13 : 1 / 3 ≤ b := not_lt.mp hge
      nlinarith [hb.2]
    nlinarith [hb.2]
  · intro hb14
    have hb13 : b ≠ 1 / 3 := by linarith [hb14.2]
    rw [(isThreeStageHyperbola_iff_eq_hyperbolaA hb13).mp hhyp]
    have hmem := threeStageHyperbolaA_mem_Ioo hb14
    exact ⟨by linarith [hmem.1], hmem.2⟩

private lemma hyperbola_resonance_identities {b : ℝ} (hb₁ : b < 1 / 3) :
    let a := (1 / 2 - b) / (2 - 6 * b)
    let u := 8 * (1 - 3 * b) / (1 - 2 * b) ^ 2
    0 < 1 - 2 * b ∧ 0 < 2 - 6 * b ∧
      (Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b)) ^ 2 = u ∧
      threeStageHyperbolaA b = a ∧
      a * (2 - 6 * b) = 1 / 2 - b ∧
      u * (1 - 2 * b) ^ 2 = 8 * (1 - 3 * b) := by
  have h12 : 0 < 1 - 2 * b := by linarith
  have h26 : 0 < 2 - 6 * b := by linarith
  refine ⟨h12, h26, ?_, ?_, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)⟩
  · rw [div_pow, Real.sq_sqrt (by linarith)]
  · rw [threeStageHyperbolaA_def, div_eq_div_iff (by linarith) (by linarith)]; ring

private lemma hyperbola_resonance_polyA {b a u : ℝ} (h12 : 0 < 1 - 2 * b) (h26 : 0 < 2 - 6 * b)
    (ha : a * (2 - 6 * b) = 1 / 2 - b) (hu : u * (1 - 2 * b) ^ 2 = 8 * (1 - 3 * b)) :
    1 - u / 2 + a * (1 / 2 - b) * (1 / 2 - a + b) * u ^ 2 -
      2 * a ^ 2 * b * (1 / 2 - a) * (1 / 2 - b) ^ 2 * u ^ 3 = -1 := by
  apply mul_right_cancel₀ (by positivity : (1 - 2 * b) ^ 6 * (2 - 6 * b) ^ 3 ≠ 0)
  have hpoly : (1 - u / 2 + a * (1 / 2 - b) * (1 / 2 - a + b) * u ^ 2 -
      2 * a ^ 2 * b * (1 / 2 - a) * (1 / 2 - b) ^ 2 * u ^ 3) *
      ((1 - 2 * b) ^ 6 * (2 - 6 * b) ^ 3) =
    (2 - 6 * b) ^ 3 * (1 - 2 * b) ^ 6 -
      (u * (1 - 2 * b) ^ 2) * (1 - 2 * b) ^ 4 * (2 - 6 * b) ^ 3 / 2 +
      (a * (2 - 6 * b)) * (2 - 6 * b) ^ 2 * (1 / 2 - b) * (1 / 2 + b) *
        (u * (1 - 2 * b) ^ 2) ^ 2 * (1 - 2 * b) ^ 2 -
      (a * (2 - 6 * b)) ^ 2 * (2 - 6 * b) * (1 / 2 - b) *
        (u * (1 - 2 * b) ^ 2) ^ 2 * (1 - 2 * b) ^ 2 -
      (a * (2 - 6 * b)) ^ 2 * (2 - 6 * b) * b * (1 / 2 - b) ^ 2 * (u * (1 - 2 * b) ^ 2) ^ 3 +
      2 * (a * (2 - 6 * b)) ^ 3 * b * (1 / 2 - b) ^ 2 * (u * (1 - 2 * b) ^ 2) ^ 3 := by ring
  rw [hpoly, ha, hu]; ring

private lemma hyperbola_resonance_polyB {b a u : ℝ} (h12 : 0 < 1 - 2 * b) (h26 : 0 < 2 - 6 * b)
    (ha : a * (2 - 6 * b) = 1 / 2 - b) (hu : u * (1 - 2 * b) ^ 2 = 8 * (1 - 3 * b)) :
    1 - 2 * a * (1 - a) * (1 / 2 - b) * u +
      2 * a ^ 2 * (1 / 2 - a) * (1 / 2 - b) ^ 2 * u ^ 2 = 0 := by
  apply mul_right_cancel₀ (by positivity : (1 - 2 * b) ^ 4 * (2 - 6 * b) ^ 3 ≠ 0)
  have hpoly : (1 - 2 * a * (1 - a) * (1 / 2 - b) * u +
      2 * a ^ 2 * (1 / 2 - a) * (1 / 2 - b) ^ 2 * u ^ 2) *
      ((1 - 2 * b) ^ 4 * (2 - 6 * b) ^ 3) =
    (2 - 6 * b) ^ 3 * (1 - 2 * b) ^ 4 -
      2 * (a * (2 - 6 * b)) * (2 - 6 * b) ^ 2 * (1 / 2 - b) *
        (u * (1 - 2 * b) ^ 2) * (1 - 2 * b) ^ 2 +
      2 * (a * (2 - 6 * b)) ^ 2 * (2 - 6 * b) * (1 / 2 - b) *
        (u * (1 - 2 * b) ^ 2) * (1 - 2 * b) ^ 2 +
      (a * (2 - 6 * b)) ^ 2 * (2 - 6 * b) * (1 / 2 - b) ^ 2 * (u * (1 - 2 * b) ^ 2) ^ 2 -
      2 * (a * (2 - 6 * b)) ^ 3 * (1 / 2 - b) ^ 2 * (u * (1 - 2 * b) ^ 2) ^ 2 := by ring
  rw [hpoly, ha, hu]; ring

private lemma hyperbola_resonance_polyC {b a u : ℝ} (h12 : 0 < 1 - 2 * b) (h26 : 0 < 2 - 6 * b)
    (ha : a * (2 - 6 * b) = 1 / 2 - b) (hu : u * (1 - 2 * b) ^ 2 = 8 * (1 - 3 * b)) :
    -1 + (2 * a * b * (1 - b) - a / 2 + 1 / 4) * u +
      2 * a * b * (1 / 2 - b) * (a * (1 - b) - 1 / 2) * u ^ 2 +
      2 * a ^ 2 * b ^ 2 * (1 / 2 - a) * (1 / 2 - b) ^ 2 * u ^ 3 = 0 := by
  apply mul_right_cancel₀ (by positivity : (1 - 2 * b) ^ 6 * (2 - 6 * b) ^ 3 ≠ 0)
  have hpoly : (-1 + (2 * a * b * (1 - b) - a / 2 + 1 / 4) * u +
      2 * a * b * (1 / 2 - b) * (a * (1 - b) - 1 / 2) * u ^ 2 +
      2 * a ^ 2 * b ^ 2 * (1 / 2 - a) * (1 / 2 - b) ^ 2 * u ^ 3) *
      ((1 - 2 * b) ^ 6 * (2 - 6 * b) ^ 3) =
    -(2 - 6 * b) ^ 3 * (1 - 2 * b) ^ 6 +
      (2 * b * (1 - b) - 1 / 2) * (a * (2 - 6 * b)) * (2 - 6 * b) ^ 2 *
        (u * (1 - 2 * b) ^ 2) * (1 - 2 * b) ^ 4 +
      (1 / 4) * (2 - 6 * b) ^ 3 * (u * (1 - 2 * b) ^ 2) * (1 - 2 * b) ^ 4 +
      2 * b * (1 - b) * (1 / 2 - b) * (a * (2 - 6 * b)) ^ 2 * (2 - 6 * b) *
        (u * (1 - 2 * b) ^ 2) ^ 2 * (1 - 2 * b) ^ 2 -
      b * (1 / 2 - b) * (a * (2 - 6 * b)) * (2 - 6 * b) ^ 2 *
        (u * (1 - 2 * b) ^ 2) ^ 2 * (1 - 2 * b) ^ 2 +
      b ^ 2 * (1 / 2 - b) ^ 2 * (a * (2 - 6 * b)) ^ 2 * (2 - 6 * b) *
        (u * (1 - 2 * b) ^ 2) ^ 3 -
      2 * b ^ 2 * (1 / 2 - b) ^ 2 * (a * (2 - 6 * b)) ^ 3 *
        (u * (1 - 2 * b) ^ 2) ^ 3 := by ring
  rw [hpoly, ha, hu]; ring

/-- Along the hyperbola ($b < 1/3$), at $h_* = \sqrt{8(1 - 3b)} / (1 - 2b)$, the diagonal
propagator entry evaluates to $A_{h_*}(a(b), b) = -1$. -/
theorem threeStageOscA_hyperbola_resonance {b : ℝ} (hb₁ : b < 1 / 3) :
    threeStageOscA (Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b))
      (threeStageHyperbolaA b) b = -1 := by
  obtain ⟨h12, h26, hh2, ha_eq, ha, hu⟩ := hyperbola_resonance_identities hb₁
  set h := Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b)
  rw [threeStageOscA_def, ha_eq, show h ^ 4 = (h ^ 2) ^ 2 by ring,
    show h ^ 6 = (h ^ 2) ^ 3 by ring, hh2]
  exact hyperbola_resonance_polyA h12 h26 ha hu

/-- Along the hyperbola ($b < 1/3$), at $h_* = \sqrt{8(1 - 3b)} / (1 - 2b)$, the upper-right
propagator entry vanishes: $B_{h_*}(a(b), b) = 0$. -/
theorem threeStageOscB_hyperbola_resonance {b : ℝ} (hb₁ : b < 1 / 3) :
    threeStageOscB (Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b))
      (threeStageHyperbolaA b) b = 0 := by
  obtain ⟨h12, h26, hh2, ha_eq, ha, hu⟩ := hyperbola_resonance_identities hb₁
  set h := Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b)
  rw [threeStageOscB_def,
    show h - 2 * threeStageHyperbolaA b * (1 - threeStageHyperbolaA b) * (1 / 2 - b) * h ^ 3 +
      2 * threeStageHyperbolaA b ^ 2 * (1 / 2 - threeStageHyperbolaA b) *
        (1 / 2 - b) ^ 2 * h ^ 5 =
      h * (1 - 2 * threeStageHyperbolaA b * (1 - threeStageHyperbolaA b) * (1 / 2 - b) * h ^ 2 +
        2 * threeStageHyperbolaA b ^ 2 * (1 / 2 - threeStageHyperbolaA b) *
          (1 / 2 - b) ^ 2 * (h ^ 2) ^ 2) by ring, ha_eq, hh2,
    hyperbola_resonance_polyB h12 h26 ha hu, mul_zero]

/-- Along the hyperbola ($b < 1/3$), at $h_* = \sqrt{8(1 - 3b)} / (1 - 2b)$, the lower-left
propagator entry vanishes: $C_{h_*}(a(b), b) = 0$. -/
theorem threeStageOscC_hyperbola_resonance {b : ℝ} (hb₁ : b < 1 / 3) :
    threeStageOscC (Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b))
      (threeStageHyperbolaA b) b = 0 := by
  obtain ⟨h12, h26, hh2, ha_eq, ha, hu⟩ := hyperbola_resonance_identities hb₁
  set h := Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b)
  rw [threeStageOscC_def,
    show -h + (2 * threeStageHyperbolaA b * b * (1 - b) - threeStageHyperbolaA b / 2 + 1 / 4) *
        h ^ 3 +
      2 * threeStageHyperbolaA b * b * (1 / 2 - b) *
        (threeStageHyperbolaA b * (1 - b) - 1 / 2) * h ^ 5 +
      2 * threeStageHyperbolaA b ^ 2 * b ^ 2 * (1 / 2 - threeStageHyperbolaA b) *
        (1 / 2 - b) ^ 2 * h ^ 7 =
      h * (-1 + (2 * threeStageHyperbolaA b * b * (1 - b) -
          threeStageHyperbolaA b / 2 + 1 / 4) * h ^ 2 +
        2 * threeStageHyperbolaA b * b * (1 / 2 - b) *
          (threeStageHyperbolaA b * (1 - b) - 1 / 2) * (h ^ 2) ^ 2 +
        2 * threeStageHyperbolaA b ^ 2 * b ^ 2 * (1 / 2 - threeStageHyperbolaA b) *
          (1 / 2 - b) ^ 2 * (h ^ 2) ^ 3) by ring, ha_eq, hh2,
    hyperbola_resonance_polyC h12 h26 ha hu, mul_zero]

/-- Universal period-2 resonance on the hyperbola ($b < 1/3$): at
$h_* = \sqrt{8(1 - 3b)} / (1 - 2b)$, the full harmonic-oscillator propagator equals $-I_2$. -/
theorem threeStageOscillatorMatrix_hyperbola_resonance {b : ℝ} (hb₁ : b < 1 / 3) :
    threeStageOscillatorMatrix (Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b))
      (threeStageHyperbolaA b) b = -1 := by
  ext i j; revert i j
  simp only [Fin.forall_fin_two, threeStageOscillatorMatrix_00, threeStageOscillatorMatrix_01,
    threeStageOscillatorMatrix_10, threeStageOscillatorMatrix_11, Matrix.neg_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
    one_ne_zero, neg_zero, threeStageOscA_hyperbola_resonance hb₁,
    threeStageOscB_hyperbola_resonance hb₁, threeStageOscC_hyperbola_resonance hb₁]
  trivial

/-- At the universal period-2 resonance $h_* = \sqrt{8(1 - 3b)} / (1 - 2b)$ ($b < 1/3$), all
orbits remain uniformly bounded with `‖M^I *ᵥ v‖ = ‖v‖`. -/
theorem threeStageOscillatorMatrix_hyperbola_resonance_pow_bounded {b : ℝ}
    (hb₁ : b < 1 / 3) (v : Fin 2 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ I : ℕ, ‖threeStageOscillatorMatrix (Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b))
        (threeStageHyperbolaA b) b ^ I *ᵥ v‖ ≤ C := by
  refine ⟨‖v‖, norm_nonneg v, fun I ↦ ?_⟩
  have hpow : threeStageOscillatorMatrix (Real.sqrt (8 * (1 - 3 * b)) / (1 - 2 * b))
      (threeStageHyperbolaA b) b ^ I =
      ((-1 : ℝ) ^ I) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [threeStageOscillatorMatrix_hyperbola_resonance hb₁,
      ← neg_one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), smul_pow, one_pow]
  rw [hpow, Matrix.smul_mulVec, Matrix.one_mulVec, norm_smul, Real.norm_eq_abs, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]

/-- Concrete specialization at step size $h = 3$: on the hyperbola at $(a, b) = (1/3, 1/6)$
the propagator equals $-I_2$, whereas off the hyperbola at $(1/4, 1/6)$ the hyperbola
relation fails and $A_3(1/4, 1/6) \ne -1$. -/
theorem exists_threeStage_hyperbola_resonance_witness :
    IsThreeStageHyperbola (1 / 3) (1 / 6) ∧
      threeStageOscillatorMatrix 3 (1 / 3) (1 / 6) = -1 ∧
      ¬ IsThreeStageHyperbola (1 / 4) (1 / 6) ∧
      threeStageOscA 3 (1 / 4) (1 / 6) ≠ -1 := by
  refine ⟨isThreeStageHyperbola_vv3, ?_, ?_, ?_⟩
  · have hres := threeStageOscillatorMatrix_hyperbola_resonance (by norm_num : (1 / 6 : ℝ) < 1 / 3)
    have hh : Real.sqrt (8 * (1 - 3 * (1 / 6 : ℝ))) / (1 - 2 * (1 / 6 : ℝ)) = 3 := by
      rw [show 8 * (1 - 3 * (1 / 6 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rwa [hh, threeStageHyperbolaA_sixth] at hres
  · rw [isThreeStageHyperbola_iff]; norm_num
  · rw [threeStageOscA_def]; norm_num

end HyperbolaResonance

end NumericalAnalysis
