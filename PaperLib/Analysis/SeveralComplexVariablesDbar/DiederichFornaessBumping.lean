module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BivariatePolynomial
public import PaperLib.Analysis.SeveralComplexVariablesDbar.FiniteTypeDomain

import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliGlue
import PaperLib.Analysis.SeveralComplexVariablesDbar.ModelContainment
import PaperLib.Analysis.SeveralComplexVariablesDbar.HomogeneousBumping
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.BigOperators

/-! # Diederich–Fornæss Model Containment and Homogeneous Plurisubharmonic Bumping
Pure-proofs under standard Lean axioms of the Diederich–Fornæss, Noell, and Bharali–Stensønes
bumping theorems,
type-model bumping infrastructure, base cases, and sharpness counterexamples for local
pseudoconvex bumping of finite-type boundaries and homogeneous PSH models in `namespace Complex`.

## Main declarations
* **Foundations (under standard Lean axioms)**: `IsNormalRemainderAtZero`, `normalModelDomain`,
  `HasDFModelContainmentAt`, `HasDFBivarPolyContainmentAt`, `typeModelDomain`,
  `IsAdaptedTypeModelRemainder`, `exists_nested_bumping_typeModelDomain`.
* **Base cases (under standard Lean axioms) & sharpness counterexamples** (unmarked):
  Siegel-paraboloid DF containment
  in `ℂ^{m+2}` and `ℂ³`, Levi-flat half-space non-bumpability, isotropic and Siegel-paraboloid Noell
  realizations, `stdQuadBivarPoly` / `quarticSumBivarPoly` bumping, and `coordZeroPow` obstructions.
* **Main theorems & corollaries**: `diederichFornaess_modelContainment`,
  `noell_homogeneousBumping`, `bharaliStensones_bivariateBumping` (proved), and seven corollaries.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology

namespace Complex

/-! ### standard Lean axioms Plurisubharmonic Sublevel and Pseudoconvexity Helpers -/

section SublevelHelpers

private noncomputable def euclideanTailCLM (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (ContinuousLinearMap.snd ℂ ℂ _).comp (normalSplitCLE m).toContinuousLinearMap

private lemma isPlurisubharmonicOn_re_of_differentiableOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {U : Set V} (hU : IsOpen U) {f : V → ℂ} (hf : DifferentiableOn ℂ f U) :
    IsPlurisubharmonicOn (fun z ↦ ((f z).re : EReal)) U :=
  (isPlurisubharmonicOn_log_ofReal_norm hU
    (Complex.differentiable_exp.comp_differentiableOn hf)).congr fun z _ ↦ by
      dsimp only [Function.comp_apply]
      rw [Complex.norm_exp, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]

private lemma isPlurisubharmonicOn_norm_univ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] : IsPlurisubharmonicOn (fun z : V ↦ (‖z‖ : EReal)) univ := by
  refine (isPlurisubharmonicOn_coe_iff continuous_norm.continuousOn).2 fun z _ v _ ↦ ?_
  have hf : DiffContOnCl ℂ (fun ζ : ℂ ↦ z + ζ • v) (ball (0 : ℂ) |(1 : ℝ)|) :=
    ((differentiable_const z).add (differentiable_id.smul_const v)).diffContOnCl
  simpa [show Real.circleAverage (fun ζ : ℂ ↦ z + ζ • v) 0 1 = z by
      simpa using hf.circleAverage (c := (0 : ℂ)) (R := 1)] using
    Real.norm_circleAverage_le_circleAverage_norm (f := fun ζ : ℂ ↦ z + ζ • v)
      (c := (0 : ℂ)) (R := 1)

private lemma isPlurisubharmonicOn_neg_inv_of_neg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {W : Set V} {u : V → ℝ}
    (hu_cont : ContinuousOn u W) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) W) :
    IsPlurisubharmonicOn (fun z ↦ ((-(u z)⁻¹ : ℝ) : EReal)) {z ∈ W | u z < 0} := by
  let Ω : Set V := {z ∈ W | u z < 0}; have hsub : Ω ⊆ W := fun _ hz ↦ hz.1
  have hinv_c : ContinuousOn (fun z ↦ -(u z)⁻¹) Ω :=
    ((hu_cont.mono hsub).inv₀ fun _ hz ↦ ne_of_lt hz.2).neg
  refine (isPlurisubharmonicOn_coe_iff hinv_c).2 fun z hz v hD ↦ ?_
  let a : ℝ := -(u z)⁻¹
  have hmem : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|, z + ζ • v ∈ Ω := fun ζ hζ ↦
    hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩
  have hcu : CircleIntegrable (fun ζ ↦ u (z + ζ • v)) 0 1 :=
    ((hu_cont.mono hsub).comp (by fun_prop) hmem).circleIntegrable'
  have hci : CircleIntegrable (fun ζ ↦ -(u (z + ζ • v))⁻¹) 0 1 :=
    (hinv_c.comp (by fun_prop) hmem).circleIntegrable'
  have htan : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|,
      a ^ 2 * u (z + ζ • v) + 2 * a ≤ -(u (z + ζ • v))⁻¹ := fun ζ hζ ↦ by
    have hlt : u (z + ζ • v) < 0 := (hmem ζ hζ).2
    have hid : -(u (z + ζ • v))⁻¹ - (a ^ 2 * u (z + ζ • v) + 2 * a) =
        (a * u (z + ζ • v) + 1) ^ 2 / (-u (z + ζ • v)) := by field_simp [hlt.ne]; ring
    linarith [show 0 ≤ (a * u (z + ζ • v) + 1) ^ 2 / (-u (z + ζ • v)) from
      div_nonneg (sq_nonneg _) (neg_pos.mpr hlt).le]
  have havg := Real.circleAverage_mono
    ((hcu.const_smul (a := a ^ 2)).add (circleIntegrable_const (2 * a) 0 1)) hci fun ζ hζ ↦ by
      simpa [Pi.add_apply, Pi.smul_def, smul_eq_mul] using htan ζ hζ
  rw [Real.circleAverage_add (hcu.const_smul (a := a ^ 2)) (circleIntegrable_const (2 * a) 0 1),
    Real.circleAverage_smul, smul_eq_mul, Real.circleAverage_const] at havg
  have hz_eq : -(u z)⁻¹ = a ^ 2 * u z + 2 * a := by dsimp only [a]; field_simp [hz.2.ne]; ring
  have hle := mul_le_mul_of_nonneg_left (hu_psh.le_circleAverage hu_cont hz.1 (hD.trans hsub))
    (sq_nonneg a)
  linarith

private lemma IsPseudoconvex.pshSublevel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Set V} (hW : IsPseudoconvex W) {u : V → ℝ}
    (hu_cont : ContinuousOn u W) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) W) :
    IsPseudoconvex {z ∈ W | u z < 0} := by
  obtain ⟨hW_open, ψ₀, hψ₀_cont, hψ₀_psh, hψ₀_exh⟩ := isPseudoconvex_iff.mp hW
  let Ω : Set V := {z ∈ W | u z < 0}; have hsub : Ω ⊆ W := fun _ hz ↦ hz.1
  have hΩ_open : IsOpen Ω := hu_cont.isOpen_inter_preimage hW_open isOpen_Iio
  let ψ : V → ℝ := fun z ↦ -(u z)⁻¹ + ψ₀ z
  have hψ_cont : ContinuousOn ψ Ω :=
    ((hu_cont.mono hsub).inv₀ fun _ hz ↦ ne_of_lt hz.2).neg.add (hψ₀_cont.mono hsub)
  refine isPseudoconvex_iff.mpr ⟨hΩ_open, ψ, hψ_cont,
    ((isPlurisubharmonicOn_neg_inv_of_neg hu_cont hu_psh).add
      (hψ₀_psh.mono hsub)).congr fun _ _ ↦ (EReal.coe_add _ _).symm, fun c ↦ ?_⟩
  let S : Set V := {z ∈ Ω | ψ z ≤ c}; let K : Set V := {z ∈ W | ψ₀ z ≤ c}
  have hSK : S ⊆ K := fun z hz ↦ ⟨hz.1.1, by linarith [neg_pos.mpr (inv_neg''.mpr hz.1.2), hz.2]⟩
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · change IsCompact S; rw [hSe]; exact isCompact_empty
  · obtain ⟨w₀, _, hw₀⟩ := (hψ₀_exh c).exists_isMinOn (hSne.mono hSK) (hψ₀_cont.mono fun _ h ↦ h.1)
    let B : ℝ := max (c - ψ₀ w₀) 1; have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine (hψ₀_exh c).of_isClosed_subset (closure_subset_iff_isClosed.mp fun z hz_cl ↦ ?_) hSK
    have hzK : z ∈ K := (hψ₀_exh c).isClosed.closure_subset_iff.mpr hSK hz_cl
    have hne := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    have huz : u z ≤ -B⁻¹ := le_of_tendsto
      ((hu_cont.continuousAt (hW_open.mem_nhds hzK.1)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun w (hw : w ∈ S) ↦ by
        have hmw : ψ₀ w₀ ≤ ψ₀ w := hw₀ (hSK hw)
        have h1 : (-u w)⁻¹ ≤ B := by
          rw [inv_neg]
          exact (show -(u w)⁻¹ ≤ c - ψ₀ w₀ by linarith [hw.2, hmw]).trans (le_max_left _ _)
        linarith [(inv_le_comm₀ (neg_pos.mpr hw.1.2) hB).mp h1])
    have hzΩ : z ∈ Ω := ⟨hzK.1, lt_of_le_of_lt huz (neg_lt_zero.mpr (inv_pos.mpr hB))⟩
    exact ⟨hzΩ, le_of_tendsto ((hψ_cont.continuousAt (hΩ_open.mem_nhds hzΩ)).tendsto.mono_left
      nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun _ (hw : _ ∈ S) ↦ hw.2)⟩

private lemma isPseudoconvex_sublevel_univ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {u : V → ℝ} (hu_cont : Continuous u)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) univ) :
    IsPseudoconvex {z : V | u z < 0} := by
  simpa [sep_univ] using isPseudoconvex_univ.pshSublevel hu_cont.continuousOn hu_psh

private lemma IsPseudoconvex.prod {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {A : Set V} {B : Set W}
    (hA : IsPseudoconvex A) (hB : IsPseudoconvex B) : IsPseudoconvex (A ×ˢ B) := by
  obtain ⟨hAo, ψA, hAc, hAp, hAe⟩ := isPseudoconvex_iff.mp hA
  obtain ⟨hBo, ψB, hBc, hBp, hBe⟩ := isPseudoconvex_iff.mp hB
  refine isPseudoconvex_iff.mpr ⟨hAo.prod hBo, fun q ↦ max (ψA q.1) (ψB q.2),
    (hAc.comp continuous_fst.continuousOn fun _ (h : _ ∈ A ×ˢ B) ↦ h.1).sup
      (hBc.comp continuous_snd.continuousOn fun _ (h : _ ∈ A ×ˢ B) ↦ h.2),
    (((hAp.comp_continuousLinearMap (.fst ℂ V W)).mono fun _ (h : _ ∈ A ×ˢ B) ↦ h.1).max
      ((hBp.comp_continuousLinearMap (.snd ℂ V W)).mono fun _ (h : _ ∈ A ×ˢ B) ↦ h.2)).congr
      fun _ _ ↦ (EReal.coe_strictMono.monotone.map_max).symm, fun c ↦ ?_⟩
  rw [show {q ∈ A ×ˢ B | max (ψA q.1) (ψB q.2) ≤ c} = {x ∈ A | ψA x ≤ c} ×ˢ {y ∈ B | ψB y ≤ c} by
    ext ⟨x, y⟩; simp [max_le_iff]; tauto]
  exact (hAe c).prod (hBe c)

private lemma isPlurisubharmonicOn_sum_fin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {J : ℕ} {f : Fin J → V → ℝ} {U : Set V}
    (hf : ∀ j, IsPlurisubharmonicOn (fun z ↦ (f j z : EReal)) U) :
    IsPlurisubharmonicOn (fun z ↦ ((∑ j : Fin J, f j z : ℝ) : EReal)) U := by
  classical
  suffices ∀ s : Finset (Fin J),
      IsPlurisubharmonicOn (fun z ↦ ((∑ j ∈ s, f j z : ℝ) : EReal)) U from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using isPlurisubharmonicOn_coe_const (V := V) 0 U
  | @insert a s ha ih =>
    exact ((hf a).add ih).congr fun z _ ↦ by
      rw [Pi.add_apply, ← EReal.coe_add, Finset.sum_insert ha]

end SublevelHelpers

/-! ### standard Lean axioms Foundational Definitions: Normal Models, DF Containment, and Type
Models -/

section FoundationalDefs
/-- A real-valued remainder `s : ℂ^{m+1} → ℝ` is a **normal remainder at `0`** if there exists
`C > 0` such that `|s w| ≤ C * (‖w_0‖ ^ 2 + |Im w_0| * ‖euclideanTail w‖)` near `0`. -/
def IsNormalRemainderAtZero {m : ℕ} (s : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin (m + 1)) in 𝓝 0,
    |s w| ≤ C * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖)
/-- Explicit unfolding of `Complex.IsNormalRemainderAtZero`. -/
theorem isNormalRemainderAtZero_def {m : ℕ} (s : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) :
    IsNormalRemainderAtZero s = (∃ C : ℝ, 0 < C ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin (m + 1)) in 𝓝 0,
      |s w| ≤ C * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖)) := rfl
/-- Characterization of `Complex.IsNormalRemainderAtZero`. -/
@[simp, grind =] theorem isNormalRemainderAtZero_iff {m : ℕ}
    {s : EuclideanSpace ℂ (Fin (m + 1)) → ℝ} :
    IsNormalRemainderAtZero s ↔ ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin (m + 1)) in 𝓝 0,
      |s w| ≤ C * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖) := Iff.rfl
/-- Zero is a normal remainder at `0`. -/
theorem isNormalRemainderAtZero_zero (m : ℕ) :
    IsNormalRemainderAtZero (0 : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) :=
  ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ by
    simp only [Pi.zero_apply, abs_zero, one_mul]; positivity⟩
/-- Normal-form model domain `{w ∈ ℂ^{m+1} | (w_0).re + P (euclideanTail w) + rem w < 0}` with
tangential profile `P : ℂ^m → ℝ` and remainder `rem : ℂ^{m+1} → ℝ`. -/
def normalModelDomain {m : ℕ} (P : EuclideanSpace ℂ (Fin m) → ℝ)
    (rem : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) : Set (EuclideanSpace ℂ (Fin (m + 1))) :=
  {w | (w.ofLp 0).re + P (euclideanTail w) + rem w < 0}
/-- Explicit unfolding of `Complex.normalModelDomain`. -/
theorem normalModelDomain_def {m : ℕ} (P : EuclideanSpace ℂ (Fin m) → ℝ)
    (rem : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) :
    normalModelDomain P rem = {w | (w.ofLp 0).re + P (euclideanTail w) + rem w < 0} := rfl
/-- Membership characterization of `Complex.normalModelDomain`. -/
@[simp, grind =] theorem mem_normalModelDomain_iff {m : ℕ} {P : EuclideanSpace ℂ (Fin m) → ℝ}
    {rem : EuclideanSpace ℂ (Fin (m + 1)) → ℝ} {w : EuclideanSpace ℂ (Fin (m + 1))} :
    w ∈ normalModelDomain P rem ↔ (w.ofLp 0).re + P (euclideanTail w) + rem w < 0 := Iff.rfl
/-- The quadratic zero-remainder normal model domain coincides with `Complex.siegelParaboloid`. -/
theorem normalModelDomain_norm_sq_zero_eq_siegelParaboloid (m : ℕ) :
    normalModelDomain (fun z' : EuclideanSpace ℂ (Fin m) ↦ ‖z'‖ ^ 2) 0 = siegelParaboloid m := by
  ext w; rw [mem_normalModelDomain_iff, mem_siegelParaboloid_iff_euclideanTail, Pi.zero_apply,
    add_zero]
/-- Local Diederich–Fornæss polynomial model containment and local pseudoconvex bumpability at
`p ∈ frontier Ω ⊆ ℂ^{m+2}` with D'Angelo `1`-type bound `2 * L`. -/
def HasDFModelContainmentAt {m : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin (m + 2))))
    (p : EuclideanSpace ℂ (Fin (m + 2))) (L : ℕ) : Prop :=
  IsLocallyBumpableAt Ω p ∧ ∀ M₀ : ℕ, ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin (m + 2))))
    (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)))
    (R H_low : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) (s : EuclideanSpace ℂ (Fin (m + 2)) → ℝ)
    (k M : ℕ) (C : ℝ), IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
    AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧ (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧
    (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧ 1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧
    AnalyticOnNhd ℝ R univ ∧ R 0 = 0 ∧ IsRealHomogeneous (m + 1) (2 * k : ℝ) H_low ∧
    IsPlurisubharmonicOn (fun z' ↦ (H_low z' : EReal)) univ ∧ (∃ z', H_low z' ≠ 0) ∧
    Asymptotics.IsBigO (𝓝 0) (fun z' ↦ R z' - H_low z') (fun z' ↦ ‖z'‖ ^ (2 * k + 1)) ∧
    AnalyticOnNhd ℝ s V ∧ IsNormalRemainderAtZero s ∧ IsPseudoconvex Ω_tilde ∧
    0 ∈ frontier Ω_tilde ∧ Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧ Ω_tilde ∩ V = {w | w ∈ V ∧
      (w.ofLp 0).re + R (euclideanTail w) + C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0}

/-- Explicit unfolding of `Complex.HasDFModelContainmentAt`. -/
theorem hasDFModelContainmentAt_def {m : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))) (p) (L) :
    HasDFModelContainmentAt Ω p L = (IsLocallyBumpableAt Ω p ∧ ∀ M₀ : ℕ,
    ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin (m + 2))))
      (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)))
      (R H_low : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) (s : EuclideanSpace ℂ (Fin (m + 2)) → ℝ)
      (k M : ℕ) (C : ℝ), IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
      AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧ (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧
      (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧ 1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧
      AnalyticOnNhd ℝ R univ ∧ R 0 = 0 ∧ IsRealHomogeneous (m + 1) (2 * k : ℝ) H_low ∧
      IsPlurisubharmonicOn (fun z' ↦ (H_low z' : EReal)) univ ∧ (∃ z', H_low z' ≠ 0) ∧
      Asymptotics.IsBigO (𝓝 0) (fun z' ↦ R z' - H_low z') (fun z' ↦ ‖z'‖ ^ (2 * k + 1)) ∧
      AnalyticOnNhd ℝ s V ∧ IsNormalRemainderAtZero s ∧ IsPseudoconvex Ω_tilde ∧
      0 ∈ frontier Ω_tilde ∧ Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧ Ω_tilde ∩ V = {w | w ∈ V ∧
        (w.ofLp 0).re + R (euclideanTail w) + C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0}) := rfl

/-- Characterization of `Complex.HasDFModelContainmentAt`. -/
@[simp, grind =] theorem hasDFModelContainmentAt_iff {m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {p : EuclideanSpace ℂ (Fin (m + 2))} {L : ℕ} :
    HasDFModelContainmentAt Ω p L ↔ IsLocallyBumpableAt Ω p ∧ ∀ M₀ : ℕ,
    ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin (m + 2))))
      (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)))
      (R H_low : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) (s : EuclideanSpace ℂ (Fin (m + 2)) → ℝ)
      (k M : ℕ) (C : ℝ), IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
      AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧ (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧
      (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧ 1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧
      AnalyticOnNhd ℝ R univ ∧ R 0 = 0 ∧ IsRealHomogeneous (m + 1) (2 * k : ℝ) H_low ∧
      IsPlurisubharmonicOn (fun z' ↦ (H_low z' : EReal)) univ ∧ (∃ z', H_low z' ≠ 0) ∧
      Asymptotics.IsBigO (𝓝 0) (fun z' ↦ R z' - H_low z') (fun z' ↦ ‖z'‖ ^ (2 * k + 1)) ∧
      AnalyticOnNhd ℝ s V ∧ IsNormalRemainderAtZero s ∧ IsPseudoconvex Ω_tilde ∧
      0 ∈ frontier Ω_tilde ∧ Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧ Ω_tilde ∩ V = {w | w ∈ V ∧
        (w.ofLp 0).re + R (euclideanTail w) + C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0} := Iff.rfl

/-- Local Diederich–Fornæss model containment implies local pseudoconvex bumpability. -/
theorem HasDFModelContainmentAt.isLocallyBumpableAt {m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {p : EuclideanSpace ℂ (Fin (m + 2))} {L : ℕ}
    (h : HasDFModelContainmentAt Ω p L) : IsLocallyBumpableAt Ω p := h.1

/-- Three-dimensional refinement of `Complex.HasDFModelContainmentAt` in `ℂ³` representing the
tangential profile and its lowest-order homogeneous part as `hermitianPart R_poly` and
`hermitianPart H_poly` for pluriharmonic-free bivariate mixed polynomials. -/
def HasDFBivarPolyContainmentAt (Ω : Set (EuclideanSpace ℂ (Fin 3)))
    (p : EuclideanSpace ℂ (Fin 3)) (L : ℕ) : Prop :=
  HasDFModelContainmentAt Ω p L ∧ ∀ M₀ : ℕ, ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin 3)))
    (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (R_poly H_poly : BivarMixedPoly) (s : EuclideanSpace ℂ (Fin 3) → ℝ) (k M : ℕ) (C : ℝ),
    IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧ AnalyticOnNhd ℂ Ψ_hol V ∧
    Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧ (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧
    (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧ 1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧
    IsPluriharmonicFreeBivarPoly R_poly ∧ IsPluriharmonicFreeBivarPoly H_poly ∧
    (∀ a ∈ H_poly.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) ∧
    H_poly.support.Nonempty ∧ (∃ z', hermitianPart H_poly z' ≠ 0) ∧
    IsPlurisubharmonicOn (fun zw ↦ (hermitianPart H_poly zw : EReal)) univ ∧
    Asymptotics.IsBigO (𝓝 0) (fun zw ↦ hermitianPart R_poly zw - hermitianPart H_poly zw)
      (fun zw ↦ ‖zw‖ ^ (2 * k + 1)) ∧
    AnalyticOnNhd ℝ s V ∧ IsNormalRemainderAtZero s ∧ IsPseudoconvex Ω_tilde ∧
    0 ∈ frontier Ω_tilde ∧ Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧ Ω_tilde ∩ V = {w | w ∈ V ∧
      (w.ofLp 0).re + hermitianPart R_poly (euclideanTail w) +
        C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0}

/-- Explicit unfolding of `Complex.HasDFBivarPolyContainmentAt`. -/
theorem hasDFBivarPolyContainmentAt_def (Ω p L) :
    HasDFBivarPolyContainmentAt Ω p L = (HasDFModelContainmentAt Ω p L ∧ ∀ M₀ : ℕ,
    ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin 3)))
      (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
      (R_poly H_poly : BivarMixedPoly) (s : EuclideanSpace ℂ (Fin 3) → ℝ) (k M : ℕ) (C : ℝ),
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧ AnalyticOnNhd ℂ Ψ_hol V ∧
      Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧ (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧
      (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧ 1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧
      IsPluriharmonicFreeBivarPoly R_poly ∧ IsPluriharmonicFreeBivarPoly H_poly ∧
      (∀ a ∈ H_poly.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) ∧
      H_poly.support.Nonempty ∧ (∃ z', hermitianPart H_poly z' ≠ 0) ∧
      IsPlurisubharmonicOn (fun zw ↦ (hermitianPart H_poly zw : EReal)) univ ∧
      Asymptotics.IsBigO (𝓝 0) (fun zw ↦ hermitianPart R_poly zw - hermitianPart H_poly zw)
        (fun zw ↦ ‖zw‖ ^ (2 * k + 1)) ∧
      AnalyticOnNhd ℝ s V ∧ IsNormalRemainderAtZero s ∧ IsPseudoconvex Ω_tilde ∧
      0 ∈ frontier Ω_tilde ∧ Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧ Ω_tilde ∩ V = {w | w ∈ V ∧
        (w.ofLp 0).re + hermitianPart R_poly (euclideanTail w) +
          C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0}) := rfl

/-- Characterization of `Complex.HasDFBivarPolyContainmentAt`. -/
theorem hasDFBivarPolyContainmentAt_iff {Ω : Set (EuclideanSpace ℂ (Fin 3))}
    {p : EuclideanSpace ℂ (Fin 3)} {L : ℕ} :
    HasDFBivarPolyContainmentAt Ω p L ↔ HasDFModelContainmentAt Ω p L ∧ ∀ M₀ : ℕ,
    ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin 3)))
      (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
      (R_poly H_poly : BivarMixedPoly) (s : EuclideanSpace ℂ (Fin 3) → ℝ) (k M : ℕ) (C : ℝ),
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧ AnalyticOnNhd ℂ Ψ_hol V ∧
      Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧ (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧
      (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧ 1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧
      IsPluriharmonicFreeBivarPoly R_poly ∧ IsPluriharmonicFreeBivarPoly H_poly ∧
      (∀ a ∈ H_poly.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) ∧
      H_poly.support.Nonempty ∧ (∃ z', hermitianPart H_poly z' ≠ 0) ∧
      IsPlurisubharmonicOn (fun zw ↦ (hermitianPart H_poly zw : EReal)) univ ∧
      Asymptotics.IsBigO (𝓝 0) (fun zw ↦ hermitianPart R_poly zw - hermitianPart H_poly zw)
        (fun zw ↦ ‖zw‖ ^ (2 * k + 1)) ∧
      AnalyticOnNhd ℝ s V ∧ IsNormalRemainderAtZero s ∧ IsPseudoconvex Ω_tilde ∧
      0 ∈ frontier Ω_tilde ∧ Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧ Ω_tilde ∩ V = {w | w ∈ V ∧
        (w.ofLp 0).re + hermitianPart R_poly (euclideanTail w) +
          C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0} := Iff.rfl

/-- Unbundled finite-sum type-model domain
`{(ξ, z') ∈ ℂ × ℂ^m | ξ.re + (∑ j, Q j z') + ‖z'‖ ^ (2 * M) + s (ξ, z') < 0}`. -/
def typeModelDomain {m J : ℕ} (Q : Fin J → EuclideanSpace ℂ (Fin m) → ℝ) (M : ℕ)
    (s : ℂ × EuclideanSpace ℂ (Fin m) → ℝ) : Set (ℂ × EuclideanSpace ℂ (Fin m)) :=
  {w | w.1.re + (∑ j, Q j w.2) + ‖w.2‖ ^ (2 * M) + s w < 0}

/-- Explicit unfolding of `Complex.typeModelDomain`. -/
theorem typeModelDomain_def {m J : ℕ} (Q : Fin J → EuclideanSpace ℂ (Fin m) → ℝ) (M : ℕ)
    (s : ℂ × EuclideanSpace ℂ (Fin m) → ℝ) :
    typeModelDomain Q M s = {w | w.1.re + (∑ j, Q j w.2) + ‖w.2‖ ^ (2 * M) + s w < 0} := rfl

/-- Membership characterization of `Complex.typeModelDomain`. -/
@[simp, grind =] theorem mem_typeModelDomain_iff {m J : ℕ}
    {Q : Fin J → EuclideanSpace ℂ (Fin m) → ℝ} {M : ℕ} {s : ℂ × EuclideanSpace ℂ (Fin m) → ℝ}
    {w : ℂ × EuclideanSpace ℂ (Fin m)} :
    w ∈ typeModelDomain Q M s ↔ w.1.re + (∑ j, Q j w.2) + ‖w.2‖ ^ (2 * M) + s w < 0 := Iff.rfl

/-- A remainder `s : ℂ × ℂ^m → ℝ` is **adapted to a degree-`2 * M` type model** if `s` is
continuous on an open neighborhood of `0` and satisfies
`|s (ξ, z')| ≤ C * (‖ξ‖ ^ 2 + |Im ξ| * ‖z'‖ ^ M + ‖z'‖ ^ (2 * M + 1))` near `0` for some `C > 0`. -/
def IsAdaptedTypeModelRemainder {m : ℕ} (M : ℕ)
    (s : ℂ × EuclideanSpace ℂ (Fin m) → ℝ) : Prop :=
  (∃ U₀ : Set (ℂ × EuclideanSpace ℂ (Fin m)), IsOpen U₀ ∧ 0 ∈ U₀ ∧ ContinuousOn s U₀) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : ℂ × EuclideanSpace ℂ (Fin m) in 𝓝 0,
      |s w| ≤ C * (‖w.1‖ ^ 2 + |w.1.im| * ‖w.2‖ ^ M + ‖w.2‖ ^ (2 * M + 1))

/-- Explicit unfolding of `Complex.IsAdaptedTypeModelRemainder`. -/
theorem isAdaptedTypeModelRemainder_def {m : ℕ} (M : ℕ) (s : ℂ × EuclideanSpace ℂ (Fin m) → ℝ) :
    IsAdaptedTypeModelRemainder M s =
      ((∃ U₀ : Set (ℂ × EuclideanSpace ℂ (Fin m)), IsOpen U₀ ∧ 0 ∈ U₀ ∧ ContinuousOn s U₀) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : ℂ × EuclideanSpace ℂ (Fin m) in 𝓝 0,
          |s w| ≤ C * (‖w.1‖ ^ 2 + |w.1.im| * ‖w.2‖ ^ M + ‖w.2‖ ^ (2 * M + 1))) := rfl

/-- Characterization of `Complex.IsAdaptedTypeModelRemainder`. -/
@[simp, grind =] theorem isAdaptedTypeModelRemainder_iff {m : ℕ} {M : ℕ}
    {s : ℂ × EuclideanSpace ℂ (Fin m) → ℝ} :
    IsAdaptedTypeModelRemainder M s ↔
      (∃ U₀ : Set (ℂ × EuclideanSpace ℂ (Fin m)), IsOpen U₀ ∧ 0 ∈ U₀ ∧ ContinuousOn s U₀) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : ℂ × EuclideanSpace ℂ (Fin m) in 𝓝 0,
          |s w| ≤ C * (‖w.1‖ ^ 2 + |w.1.im| * ‖w.2‖ ^ M + ‖w.2‖ ^ (2 * M + 1)) := Iff.rfl

/-- Zero is an adapted remainder for every type-model degree `M`. -/
theorem isAdaptedTypeModelRemainder_zero (m M : ℕ) :
    IsAdaptedTypeModelRemainder M (0 : ℂ × EuclideanSpace ℂ (Fin m) → ℝ) :=
  ⟨⟨univ, isOpen_univ, mem_univ 0, continuousOn_const⟩, 1, zero_lt_one,
    Eventually.of_forall fun _ ↦ by simp only [Pi.zero_apply, abs_zero, one_mul]; positivity⟩

end FoundationalDefs

/-! ### standard Lean axioms Nested Type-Model Bumping Construction -/

section TypeModelBumping

private lemma half_bump_ineq {q g ε : ℝ} (hε : 0 < ε) (hle : g ≤ q - ε * |q|) :
    (q + g) / 2 ≤ q - (ε / 2) * |q| ∧ g ≤ (q + g) / 2 - (ε / (2 + ε)) * |(q + g) / 2| := by
  refine ⟨by linarith, ?_⟩
  have hkey : ε * |q + g| ≤ (2 + ε) * (q - g) := by
    have hboth : -(ε * (q + g)) ≤ (2 + ε) * (q - g) ∧ ε * (q + g) ≤ (2 + ε) * (q - g) := by
      rcases le_total 0 q with hq | hq
      · rw [abs_of_nonneg hq] at hle
        exact ⟨by linarith [show 0 ≤ ε * q by positivity],
          by linarith [mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 1 + ε),
            show 0 ≤ ε ^ 2 * q by positivity]⟩
      · rw [abs_of_nonpos hq] at hle
        exact ⟨by linarith,
          by linarith [mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 1 + ε),
            mul_nonneg (neg_nonneg.mpr hq) (by positivity : 0 ≤ 2 * ε + ε ^ 2)]⟩
    rcases le_total 0 (q + g) with h | h
    · rw [abs_of_nonneg h]; exact hboth.2
    · rw [abs_of_nonpos h]; linarith [hboth.1]
  have hstep : ε / (2 + ε) * (|q + g| / 2) ≤ (q - g) / 2 := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) two_pos]; linarith
  rw [abs_div, abs_two]; linarith

private lemma isAdaptedTypeModelRemainder_re_sq_sub_im_sq {m M : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    IsAdaptedTypeModelRemainder M
      (fun w : ℂ × EuclideanSpace ℂ (Fin m) ↦ lam * (w.1.re ^ 2 - w.1.im ^ 2)) := by
  refine isAdaptedTypeModelRemainder_iff.mpr
    ⟨⟨univ, isOpen_univ, mem_univ 0, by fun_prop⟩, lam, hlam, Eventually.of_forall fun w ↦ ?_⟩
  rw [abs_mul, abs_of_pos hlam]
  have hre_sq : w.1.re ^ 2 + w.1.im ^ 2 = ‖w.1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have habs : |w.1.re ^ 2 - w.1.im ^ 2| ≤ ‖w.1‖ ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg w.1.re], by nlinarith [sq_nonneg w.1.im]⟩
  nlinarith [show 0 ≤ |w.1.im| * ‖w.2‖ ^ M + ‖w.2‖ ^ (2 * M + 1) by positivity]

private lemma zero_mem_frontier_typeModel_general {m J M : ℕ} {a : ℝ}
    {Q : Fin J → EuclideanSpace ℂ (Fin m) → ℝ} {s : ℂ × EuclideanSpace ℂ (Fin m) → ℝ}
    (hM : 1 ≤ M) (hQ0 : ∀ j, Q j 0 = 0) (hs : IsAdaptedTypeModelRemainder M s) :
    (0 : ℂ × EuclideanSpace ℂ (Fin m)) ∈ frontier {w : ℂ × EuclideanSpace ℂ (Fin m) |
      w.1.re + (∑ j, Q j w.2) + a * ‖w.2‖ ^ (2 * M) + s w < 0} := by
  obtain ⟨_, C, hC, hbound⟩ := isAdaptedTypeModelRemainder_iff.mp hs
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hbound
  have hs0 : s 0 = 0 := by
    simpa [zero_pow (by omega : 2 * M + 1 ≠ 0)] using
      hδ (y := (0 : ℂ × EuclideanSpace ℂ (Fin m))) (by simpa using hδ_pos)
  refine ⟨Metric.mem_closure_iff.mpr fun r hr ↦ ?_, fun h0int ↦ by
    have h0 : (0 : ℂ).re + (∑ j, Q j 0) + a * ‖(0 : EuclideanSpace ℂ (Fin m))‖ ^ (2 * M) +
        s 0 < 0 := interior_subset h0int
    simp [hQ0, hs0, zero_pow (by omega : 2 * M ≠ 0)] at h0⟩
  let t : ℝ := min (min (r / 2) (δ / 2)) (1 / (2 * C))
  have ht : 0 < t := lt_min (lt_min (half_pos hr) (half_pos hδ_pos)) (by positivity)
  let w : ℂ × EuclideanSpace ℂ (Fin m) := (((-t : ℝ) : ℂ), 0)
  have hwd : dist w 0 = t := by
    rw [dist_eq_norm, sub_zero, Prod.norm_def]; simp [w, Complex.norm_real, abs_of_pos ht, ht.le]
  have hsw : |s w| ≤ C * t ^ 2 := by
    simpa [w, Complex.norm_real, abs_of_pos ht, zero_pow (by omega : 2 * M + 1 ≠ 0)] using
      hδ (y := w) (hwd.symm ▸ (min_le_left _ _).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hδ_pos)))
  have hCt : C * t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (by field_simp [hC.ne'])
  have hdist : dist 0 w < r := by
    rw [dist_comm, hwd]
    exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
  refine ⟨w, ?_, hdist⟩
  change w.1.re + (∑ j, Q j w.2) + a * ‖w.2‖ ^ (2 * M) + s w < 0
  have hsum0 : ∑ j, Q j w.2 = 0 := Finset.sum_eq_zero fun j _ ↦ hQ0 j
  simp only [hsum0, w, Complex.ofReal_re, norm_zero, zero_pow (by omega : 2 * M ≠ 0), mul_zero,
    add_zero]
  nlinarith [(le_abs_self (s (((-t : ℝ) : ℂ), 0))).trans hsw]

private lemma typeModel_step_algebra {x y s_val a₁ a₂ C δ lam sumQ sumAbsQ sumH norm2M : ℝ}
    (ha₂ : 0 < a₂) (ha : a₂ < a₁) (hC : 0 < C) (hδ : 0 < δ) (hlam : 0 < lam)
    (hsumAbs_nn : 0 ≤ sumAbsQ) (hnorm_nn : 0 ≤ norm2M) (habs_sum : |sumQ| ≤ sumAbsQ)
    (hgap : sumH - sumQ ≤ -(δ * sumAbsQ)) (hρ : x + sumQ + a₁ * norm2M + s_val ≤ 0)
    (hs_est : |s_val| ≤ C * x ^ 2 + (3 * lam / 8) * y ^ 2 + ((a₁ - a₂) / 4) * norm2M)
    (hμ1 : (lam + 2 * C) * |x| ≤ 1 / 8) (hμδ : (lam + 2 * C) * |x| ≤ δ / 16)
    (hμa : a₁ * ((lam + 2 * C) * |x|) ≤ (a₁ - a₂) / 8)
    (hnz : y ≠ 0 ∨ 0 < norm2M ∨ x ≠ 0) (hzero_Q : y = 0 → norm2M = 0 → sumAbsQ = 0) :
    x + lam * (x ^ 2 - y ^ 2) + sumH + a₂ * norm2M < 0 := by
  set α : ℝ := a₁ - a₂; have hα : 0 < α := sub_pos.mpr ha; have ha₁ : 0 < a₁ := ha₂.trans ha
  set μ : ℝ := lam + 2 * C; have hμ : 0 < μ := (by positivity); have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  rcases le_or_gt 0 x with hx_nn | hx_neg
  · rw [abs_of_nonneg hx_nn] at hμ1 hμδ hμa
    have hlx : 0 ≤ lam * x := mul_nonneg hlam.le hx_nn; have h2Cx : 0 ≤ 2 * C * x := by positivity
    have h2Cx_le : 2 * C * x ≤ 1 / 8 := by linarith only [hμ1, hlx]
    have hhx : x / 2 ≤ sumAbsQ + (3 * lam / 8) * y ^ 2 + (α / 4) * norm2M := by
      linarith only [hρ, (neg_le_abs sumQ).trans habs_sum, neg_le_abs s_val,
        mul_nonneg ha₁.le hnorm_nn, hs_est, mul_le_mul_of_nonneg_right h2Cx_le hx_nn, hx_nn]
    have hCx2 : C * x ^ 2 ≤ (δ / 16) * sumAbsQ + (lam / 16) * y ^ 2 + (α / 16) * norm2M := by
      have hp : C * x ^ 2 ≤ (2 * C * x) * (sumAbsQ + (3 * lam / 8) * y ^ 2 + (α / 4) * norm2M) :=
        (show C * x ^ 2 = (2 * C * x) * (x / 2) by ring).symm ▸ mul_le_mul_of_nonneg_left hhx h2Cx
      have h2δ : 2 * C * x ≤ δ / 16 := by linarith only [hμδ, hlx]
      linarith only [hp, mul_le_mul_of_nonneg_right h2δ hsumAbs_nn,
        mul_le_mul_of_nonneg_right h2Cx_le (by positivity : 0 ≤ (3 * lam / 8) * y ^ 2),
        mul_le_mul_of_nonneg_right h2Cx_le (by positivity : 0 ≤ (α / 4) * norm2M),
        mul_nonneg hlam.le hy2, mul_nonneg hα.le hnorm_nn]
    have hs_tot : (1 + lam * x) * |s_val| ≤
        (δ / 8) * sumAbsQ + (5 * lam / 8) * y ^ 2 + (α / 2) * norm2M := by
      linarith only [mul_le_mul (by linarith only [hμ1, h2Cx] : 1 + lam * x ≤ 9 / 8)
        (by linarith only [hs_est, hCx2] :
          |s_val| ≤ (δ / 16) * sumAbsQ + (7 * lam / 16) * y ^ 2 + (5 * α / 16) * norm2M)
        (abs_nonneg _) (by positivity), mul_nonneg hδ.le hsumAbs_nn, mul_nonneg hlam.le hy2,
        mul_nonneg hα.le hnorm_nn]
    have hid : x + lam * (x ^ 2 - y ^ 2) + sumH + a₂ * norm2M =
        (1 + lam * x) * (x + sumQ + a₁ * norm2M + s_val) - lam * y ^ 2 + (sumH - sumQ) -
          lam * x * sumQ - (α + lam * x * a₁) * norm2M - (1 + lam * x) * s_val := by
      dsimp only [α]; ring
    have ht_Q : -(lam * x * sumQ) ≤ (δ / 16) * sumAbsQ := by
      have h1 := neg_le_abs (lam * x * sumQ); rw [abs_mul, abs_of_nonneg hlx] at h1
      exact h1.trans (mul_le_mul (by linarith only [hμδ, h2Cx]) habs_sum
        (abs_nonneg _) (by positivity))
    have ht_s : -((1 + lam * x) * s_val) ≤ (1 + lam * x) * |s_val| := by
      linarith only [mul_le_mul_of_nonneg_left (neg_le_abs s_val)
        (by linarith only [hlx] : 0 ≤ 1 + lam * x)]
    have hpos : 0 < (3 * lam / 8) * y ^ 2 + (α / 2) * norm2M := by
      by_cases hy : y ≠ 0
      · nlinarith [sq_pos_of_ne_zero hy]
      · push Not at hy; by_cases hn : 0 < norm2M
        · nlinarith
        · have hn0 : norm2M = 0 := le_antisymm (not_lt.mp hn) hnorm_nn
          rcases hnz with hy' | hn' | hx_ne
          · exact absurd hy hy'
          · exact absurd hn' hn
          · rw [hzero_Q hy hn0, hy, hn0] at hhx; norm_num at hhx
            exact absurd (le_antisymm (by linarith only [hhx]) hx_nn) hx_ne
    linarith only [hid, mul_nonpos_of_nonneg_of_nonpos (by linarith only [hlx] : 0 ≤ 1 + lam * x)
      hρ, hgap, ht_Q, ht_s, hs_tot, mul_nonneg (mul_nonneg hlx ha₁.le) hnorm_nn, hpos,
      mul_nonneg hδ.le hsumAbs_nn]
  · have hx_eq : |x| = -x := abs_of_neg hx_neg; rw [hx_eq] at hμ1 hμδ hμa
    have h1p : 0 < 1 + μ * x := by linarith only [hμ1]
    have h1le : 1 + μ * x ≤ 1 := by linarith only [mul_neg_of_pos_of_neg hμ hx_neg]
    have hid : x + lam * (x ^ 2 - y ^ 2) + sumH + a₂ * norm2M =
        (1 + μ * x) * (x + sumQ + a₁ * norm2M + s_val) - 2 * C * x ^ 2 - lam * y ^ 2 +
          (sumH - sumQ) - μ * x * sumQ - (α + μ * x * a₁) * norm2M - (1 + μ * x) * s_val := by
      dsimp only [μ, α]; ring
    have ht_Q : -(μ * x * sumQ) ≤ (δ / 16) * sumAbsQ := by
      have h1 := neg_le_abs (μ * x * sumQ); rw [abs_mul, abs_mul, abs_of_pos hμ, hx_eq] at h1
      exact h1.trans (mul_le_mul (by linarith only [hμδ]) habs_sum (abs_nonneg _) (by positivity))
    have ht_s : -((1 + μ * x) * s_val) ≤ |s_val| :=
      (by linarith only [mul_le_mul_of_nonneg_left (neg_le_abs s_val) h1p.le] :
        -((1 + μ * x) * s_val) ≤ (1 + μ * x) * |s_val|).trans
        (by simpa using mul_le_mul_of_nonneg_right h1le (abs_nonneg s_val))
    have ht_n : -((α + μ * x * a₁) * norm2M) ≤ -((7 * α / 8) * norm2M) := by
      linarith only [mul_le_mul_of_nonneg_right (by linarith only [hμa] :
        7 * α / 8 ≤ α + μ * x * a₁) hnorm_nn]
    linarith only [hid, mul_nonpos_of_nonneg_of_nonpos h1p.le hρ, hgap, ht_Q, ht_s, hs_est, ht_n,
      mul_pos hC (sq_pos_of_neg hx_neg), mul_nonneg hδ.le hsumAbs_nn, mul_nonneg hlam.le hy2,
      mul_nonneg hα.le hnorm_nn]

private lemma single_step_typeModel_bumping {m J M : ℕ} {a₁ a₂ δ : ℝ}
    {P H : Fin J → EuclideanSpace ℂ (Fin m) → ℝ} {s : ℂ × EuclideanSpace ℂ (Fin m) → ℝ}
    (hM : 1 ≤ M) (ha₂ : 0 < a₂) (ha : a₂ < a₁) (hδ_pos : 0 < δ)
    (hP_cont : ∀ j, Continuous (P j)) (hP0 : ∀ j, P j 0 = 0)
    (hH_cont : ∀ j, Continuous (H j)) (hH0 : ∀ j, H j 0 = 0)
    (hH_psh : ∀ j, IsPlurisubharmonicOn (fun z ↦ (H j z : EReal)) univ)
    (hgap : ∀ j z, H j z ≤ P j z - δ * |P j z|) (hs : IsAdaptedTypeModelRemainder M s) :
    ∃ (lam : ℝ) (U : Set (ℂ × EuclideanSpace ℂ (Fin m))), 0 < lam ∧ IsOpen U ∧ 0 ∈ U ∧
      IsBoundaryBumpingAt {w | w.1.re + (∑ j, P j w.2) + a₁ * ‖w.2‖ ^ (2 * M) + s w < 0} 0 U
        {w | w.1.re + lam * (w.1.re ^ 2 - w.1.im ^ 2) + (∑ j, H j w.2) +
          a₂ * ‖w.2‖ ^ (2 * M) < 0} := by
  obtain ⟨⟨U₀, hU₀_open, h0U₀, hs_cont⟩, C₀, _, hbound⟩ := isAdaptedTypeModelRemainder_iff.mp hs
  let C : ℝ := max C₀ 1; have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let α : ℝ := a₁ - a₂; have hα : 0 < α := sub_pos.mpr ha; have ha₁ : 0 < a₁ := ha₂.trans ha
  let lam : ℝ := 8 * C + 8 * C ^ 2 / α + 1; have hlam : 0 < lam := by positivity
  have hlam1 : 8 * C ≤ lam := by dsimp only [lam]; linarith [show 0 ≤ 8 * C ^ 2 / α by positivity]
  have hlam2 : 8 * C ^ 2 / α ≤ lam := by dsimp only [lam]; linarith
  obtain ⟨r₀, hr₀, hr₀_U₀⟩ := Metric.isOpen_iff.mp hU₀_open 0 h0U₀
  obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.eventually_nhds_iff.mp hbound
  let μ : ℝ := lam + 2 * C; have hμ : 0 < μ := by positivity
  let r : ℝ := min (min (min r₀ r₁) (min (1 / (8 * μ)) (δ / (16 * μ))))
    (min (α / (8 * a₁ * μ)) (α / (8 * C)))
  have hr : 0 < r := lt_min (lt_min (lt_min hr₀ hr₁) (lt_min (by positivity) (by positivity)))
    (lt_min (by positivity) (by positivity))
  let Ω₁ : Set (ℂ × EuclideanSpace ℂ (Fin m)) :=
    {w | w.1.re + (∑ j, P j w.2) + a₁ * ‖w.2‖ ^ (2 * M) + s w < 0}
  let Ω₂ : Set (ℂ × EuclideanSpace ℂ (Fin m)) :=
    {w | w.1.re + lam * (w.1.re ^ 2 - w.1.im ^ 2) + (∑ j, H j w.2) + a₂ * ‖w.2‖ ^ (2 * M) < 0}
  have hΩ₂_psc : IsPseudoconvex Ω₂ := by
    let f : ℂ × EuclideanSpace ℂ (Fin m) → ℂ := fun w ↦ w.1 + (lam : ℂ) * w.1 ^ 2
    let u (w : ℂ × EuclideanSpace ℂ (Fin m)) : ℝ := (f w).re + (∑ j, H j w.2) + a₂ * ‖w.2‖ ^ (2 * M)
    have hfd : Differentiable ℂ f :=
      differentiable_fst.add ((differentiable_const _).mul (differentiable_fst.pow 2))
    have hp1 := isPlurisubharmonicOn_re_of_differentiableOn isOpen_univ hfd.differentiableOn
    have hp2 := isPlurisubharmonicOn_sum_fin fun j ↦
      (hH_psh j).comp_continuousLinearMap (ContinuousLinearMap.snd ℂ ℂ _)
    have hp3 := (((isPlurisubharmonicOn_norm_pow_euclideanSpace m M).comp_continuousLinearMap
      (ContinuousLinearMap.snd ℂ ℂ _)).const_mul ha₂.le).congr fun _ _ ↦ (EReal.coe_mul _ _).symm
    rw [show Ω₂ = {w | u w < 0} by ext w; simp [Ω₂, u, f, sq, Complex.mul_re]]
    exact isPseudoconvex_sublevel_univ (by fun_prop)
      (((hp1.add hp2).add hp3).congr fun _ _ ↦ by simp only [Pi.add_apply, ← EReal.coe_add, u]; rfl)
  have h0_fr2 : (0 : ℂ × EuclideanSpace ℂ (Fin m)) ∈ frontier Ω₂ := by
    rw [show Ω₂ = {w | w.1.re + (∑ j, H j w.2) + a₂ * ‖w.2‖ ^ (2 * M) +
        lam * (w.1.re ^ 2 - w.1.im ^ 2) < 0} by ext w; simp only [Ω₂, mem_ofPred_eq]; ring_nf]
    exact zero_mem_frontier_typeModel_general hM hH0
      (isAdaptedTypeModelRemainder_re_sq_sub_im_sq hlam)
  refine ⟨lam, ball 0 r, hlam, isOpen_ball, mem_ball_self hr, isBoundaryBumpingAt_iff.mpr
    ⟨zero_mem_frontier_typeModel_general hM hP0 hs, isOpen_ball, mem_ball_self hr, hΩ₂_psc, h0_fr2,
      ?_⟩⟩
  rintro w ⟨⟨hw_cl, hw_ne⟩, hw_ball⟩
  have hwn : ‖w‖ < r := mem_ball_zero_iff.mp hw_ball
  have ⟨⟨⟨hr0, hr1⟩, hrμ1, hrδ⟩, hra1, hrC⟩ : ((r ≤ r₀ ∧ r ≤ r₁) ∧ (r ≤ 1 / (8 * μ) ∧
      r ≤ δ / (16 * μ))) ∧ (r ≤ α / (8 * a₁ * μ) ∧ r ≤ α / (8 * C)) := by simp [r]
  have hρ_le : w.1.re + (∑ j, P j w.2) + a₁ * ‖w.2‖ ^ (2 * M) + s w ≤ 0 := by
    have hρc : ContinuousOn (fun q : ℂ × EuclideanSpace ℂ (Fin m) ↦
        q.1.re + (∑ j, P j q.2) + a₁ * ‖q.2‖ ^ (2 * M) + s q) U₀ :=
      (by fun_prop : Continuous fun q : ℂ × EuclideanSpace ℂ (Fin m) ↦
        q.1.re + (∑ j, P j q.2) + a₁ * ‖q.2‖ ^ (2 * M)).continuousOn.add hs_cont
    have hne := mem_closure_iff_nhdsWithin_neBot.mp hw_cl
    exact le_of_tendsto ((hρc.continuousAt (hU₀_open.mem_nhds
      (hr₀_U₀ (mem_ball_zero_iff.mpr (hwn.trans_le hr0))))).tendsto.mono_left
      nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun _ (hq : _ ∈ Ω₁) ↦ hq.le)
  have hsw_raw : |s w| ≤ C * (‖w.1‖ ^ 2 + |w.1.im| * ‖w.2‖ ^ M + ‖w.2‖ ^ (2 * M + 1)) :=
    (hr₁_bd (by simpa [dist_zero_right] using hwn.trans_le hr1)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hx_le : |w.1.re| ≤ r :=
    (Complex.abs_re_le_norm w.1).trans ((le_max_left ‖w.1‖ ‖w.2‖).trans hwn.le)
  have hz'_le : ‖w.2‖ ≤ r := (le_max_right ‖w.1‖ ‖w.2‖).trans hwn.le
  have hμ1 : μ * |w.1.re| ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left (hx_le.trans hrμ1) hμ.le).trans_eq (by field_simp [hμ.ne'])
  have hμδ : μ * |w.1.re| ≤ δ / 16 :=
    (mul_le_mul_of_nonneg_left (hx_le.trans hrδ) hμ.le).trans_eq (by field_simp [hμ.ne'])
  have hμa : a₁ * (μ * |w.1.re|) ≤ α / 8 :=
    (show a₁ * (μ * |w.1.re|) = (a₁ * μ) * |w.1.re| by ring).symm ▸
      ((mul_le_mul_of_nonneg_left (hx_le.trans hra1) (by positivity)).trans_eq
        (by field_simp [ha₁.ne', hμ.ne']))
  have hsw_est : |s w| ≤ C * w.1.re ^ 2 + (3 * lam / 8) * w.1.im ^ 2 +
      (α / 4) * ‖w.2‖ ^ (2 * M) := by
    have hns : ‖w.1‖ ^ 2 = w.1.re ^ 2 + w.1.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hyoung : C * (|w.1.im| * ‖w.2‖ ^ M) ≤
        (lam / 4) * w.1.im ^ 2 + (α / 8) * ‖w.2‖ ^ (2 * M) := by
      rw [← mul_le_mul_iff_left₀ (by positivity : 0 < 4 * lam)]
      have hp2 : (‖w.2‖ ^ M) ^ 2 = ‖w.2‖ ^ (2 * M) := by rw [← pow_mul, mul_comm]
      have hsq : 0 ≤ (lam * |w.1.im| - 2 * C * ‖w.2‖ ^ M) ^ 2 := sq_nonneg _
      have hexp : (lam * |w.1.im| - 2 * C * ‖w.2‖ ^ M) ^ 2 =
          lam ^ 2 * w.1.im ^ 2 - 4 * lam * C * (|w.1.im| * ‖w.2‖ ^ M) +
            4 * C ^ 2 * ‖w.2‖ ^ (2 * M) := by rw [sub_sq, mul_pow, mul_pow, sq_abs, hp2]; ring
      have hcoef := mul_le_mul_of_nonneg_right ((div_le_iff₀ hα).mp hlam2)
        (pow_nonneg (norm_nonneg w.2) (2 * M))
      linarith only [hsq, hexp, hcoef]
    have hCz : C * ‖w.2‖ ^ (2 * M + 1) ≤ (α / 8) * ‖w.2‖ ^ (2 * M) := by
      rw [pow_succ]
      have h1 : C * ‖w.2‖ ≤ α / 8 :=
        (mul_le_mul_of_nonneg_left (hz'_le.trans hrC) hC.le).trans_eq (by field_simp [hC.ne'])
      linarith only [mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg w.2) (2 * M))]
    rw [hns] at hsw_raw
    linarith only [hsw_raw, hyoung,
      mul_le_mul_of_nonneg_right (by linarith only [hlam1] : C ≤ lam / 8) (sq_nonneg w.1.im), hCz]
  have hgap_sum : (∑ j, H j w.2) - (∑ j, P j w.2) ≤ -(δ * ∑ j, |P j w.2|) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by linarith [hgap j w.2]
  refine typeModel_step_algebra ha₂ ha hC hδ_pos hlam (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (pow_nonneg (norm_nonneg w.2) _) (Finset.abs_sum_le_sum_abs _ _) hgap_sum hρ_le hsw_est
    hμ1 hμδ hμa ?_ fun _ hn0 ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [norm_eq_zero.mp (eq_zero_of_pow_eq_zero hn0), hP0 j, abs_zero]
  by_cases hy : w.1.im ≠ 0
  · exact Or.inl hy
  · push Not at hy; by_cases hz : w.2 ≠ 0
    · exact Or.inr (Or.inl (pow_pos (norm_pos_iff.mpr hz) _))
    · push Not at hz; exact Or.inr (Or.inr fun hx ↦ hw_ne (Prod.ext (Complex.ext hx hy) hz))

/-- **standard Lean axioms Nested Type-Model Bumping**: for any unbundled finite-sum type model
`typeModelDomain Q M s` (`1 ≤ M`) whose terms `Q j` are continuous, plurisubharmonic, vanish at
`0`, and satisfy `IsBumpableHomogeneousPSH m (k j) (Q j)` (`1 ≤ k j`) with adapted remainder `s`,
there exist an open neighborhood `U ∋ 0` and nested pseudoconvex domains `Ω_mid ⊆ Ω_star` giving
boundary-pinned bumpings `typeModelDomain Q M s → Ω_mid → Ω_star` at `0`. -/
theorem exists_nested_bumping_typeModelDomain {m J M : ℕ} (hM : 1 ≤ M)
    (k : Fin J → ℕ) (hk : ∀ j, 1 ≤ k j) (Q : Fin J → EuclideanSpace ℂ (Fin m) → ℝ)
    (hQ_cont : ∀ j, Continuous (Q j))
    (hQ_psh : ∀ j, IsPlurisubharmonicOn (fun z ↦ (Q j z : EReal)) univ)
    (hQ_zero : ∀ j, Q j 0 = 0) (hQ_bump : ∀ j, IsBumpableHomogeneousPSH m (k j) (Q j))
    {s : ℂ × EuclideanSpace ℂ (Fin m) → ℝ} (hs : IsAdaptedTypeModelRemainder M s) :
    ∃ U Ω_mid Ω_star : Set (ℂ × EuclideanSpace ℂ (Fin m)), Ω_mid ⊆ Ω_star ∧
      IsBoundaryBumpingAt (typeModelDomain Q M s) 0 U Ω_mid ∧
      IsBoundaryBumpingAt Ω_mid 0 U Ω_star ∧
      IsBoundaryBumpingAt (typeModelDomain Q M s) 0 U Ω_star := by
  have hex : ∀ j : Fin J, ∃ (G : EuclideanSpace ℂ (Fin m) → ℝ) (ε : ℝ), 0 < ε ∧ Continuous G ∧
      IsRealHomogeneous m (2 * k j : ℝ) G ∧ IsPlurisubharmonicOn (fun z ↦ (G z : EReal)) univ ∧
      ∀ z, G z ≤ Q j z - ε * |Q j z| := fun j ↦
    let ⟨G, ε, hε, hGc, _, hGh, hGp, hle, _⟩ := isBumpableHomogeneousPSH_iff.mp (hQ_bump j)
    ⟨G, ε, hε, hGc, hGh, hGp, hle⟩
  choose G ε hε_pos hG_cont hG_hom hG_psh hG_le using hex
  have hG0 : ∀ j, G j 0 = 0 := fun j ↦ (hG_hom j).map_zero (by have := hk j; positivity)
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Option (Fin J) ↦ i.elim 1 ε
  have hδ₀_pos : 0 < δ₀ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Option (Fin J) ↦ i.elim 1 ε)
    rw [show δ₀ = i.elim 1 ε from hi]; cases i <;> [exact zero_lt_one; exact hε_pos _]
  have hδ₀_le : ∀ j, δ₀ ≤ ε j := fun j ↦ Finset.inf'_le _ (Finset.mem_univ (some j))
  let Hmid (j : Fin J) (z : EuclideanSpace ℂ (Fin m)) : ℝ := (Q j z + G j z) / 2
  have hHmid_cont (j : Fin J) : Continuous (Hmid j) := ((hQ_cont j).add (hG_cont j)).div_const 2
  have hHmid0 (j : Fin J) : Hmid j 0 = 0 := by simp [Hmid, hQ_zero j, hG0 j]
  have hHmid_psh (j : Fin J) : IsPlurisubharmonicOn (fun z ↦ (Hmid j z : EReal)) univ :=
    (((hQ_psh j).add (hG_psh j)).const_mul (c := (1 / 2 : ℝ)) (by norm_num)).congr fun z _ ↦ by
      simp only [Pi.add_apply, ← EReal.coe_add, ← EReal.coe_mul, Hmid]; congr 1; ring
  have hgap1 (j : Fin J) (z : _) : Hmid j z ≤ Q j z - (δ₀ / 2) * |Q j z| := by
    dsimp only [Hmid]
    nlinarith [(half_bump_ineq (hε_pos j) (hG_le j z)).1, hδ₀_le j, abs_nonneg (Q j z)]
  have hgap2 (j : Fin J) (z : _) : G j z ≤ Hmid j z - (δ₀ / (2 + δ₀)) * |Hmid j z| :=
    (half_bump_ineq hδ₀_pos (by nlinarith [hG_le j z, hδ₀_le j, abs_nonneg (Q j z)])).2
  obtain ⟨lam₁, U₁, hlam₁, hU₁, h0U₁, hB₁⟩ := single_step_typeModel_bumping (a₁ := 1) (a₂ := 2 / 3)
    (δ := δ₀ / 2) hM (by norm_num) (by norm_num) (half_pos hδ₀_pos)
    hQ_cont hQ_zero hHmid_cont hHmid0 hHmid_psh hgap1 hs
  let Ω₁ : Set (ℂ × EuclideanSpace ℂ (Fin m)) := {w | w.1.re + lam₁ * (w.1.re ^ 2 - w.1.im ^ 2) +
    (∑ j, Hmid j w.2) + (2 / 3 : ℝ) * ‖w.2‖ ^ (2 * M) < 0}
  obtain ⟨lam₂, U₂, hlam₂, hU₂, h0U₂, hB₂⟩ := single_step_typeModel_bumping (a₁ := 2 / 3)
    (a₂ := 1 / 3) (δ := δ₀ / (2 + δ₀)) hM (by norm_num) (by norm_num)
    (div_pos hδ₀_pos (by linarith)) hHmid_cont hHmid0 hG_cont hG0 hG_psh hgap2
    (isAdaptedTypeModelRemainder_re_sq_sub_im_sq hlam₁)
  let Ω_star : Set (ℂ × EuclideanSpace ℂ (Fin m)) :=
    {w | w.1.re + lam₂ * (w.1.re ^ 2 - w.1.im ^ 2) + (∑ j, G j w.2) +
      (1 / 3 : ℝ) * ‖w.2‖ ^ (2 * M) < 0}
  rw [show {w : ℂ × EuclideanSpace ℂ (Fin m) | w.1.re + (∑ j, Q j w.2) +
      1 * ‖w.2‖ ^ (2 * M) + s w < 0} = typeModelDomain Q M s by
    ext w; simp [mem_typeModelDomain_iff]] at hB₁
  rw [show {w : ℂ × EuclideanSpace ℂ (Fin m) | w.1.re + (∑ j, Hmid j w.2) +
      (2 / 3 : ℝ) * ‖w.2‖ ^ (2 * M) + lam₁ * (w.1.re ^ 2 - w.1.im ^ 2) < 0} = Ω₁ by
    ext w; simp only [Ω₁, mem_ofPred_eq]; ring_nf] at hB₂
  let U := U₁ ∩ U₂; have hU : IsOpen U := hU₁.inter hU₂; have h0U : (0 : _) ∈ U := ⟨h0U₁, h0U₂⟩
  obtain ⟨hfrT, _, _, hpsc₁, hfr₁, hsub₁⟩ :=
    isBoundaryBumpingAt_iff.mp (hB₁.shrink_nhd hU h0U inter_subset_left)
  obtain ⟨_, _, _, hpsc₂, hfr₂, hsub₂⟩ :=
    isBoundaryBumpingAt_iff.mp (hB₂.shrink_nhd hU h0U inter_subset_right)
  have hsub₃ : (closure (typeModelDomain Q M s) \ {0}) ∩ U ⊆ Ω_star :=
    fun w hw ↦ hsub₂ ⟨⟨subset_closure (hsub₁ hw), hw.1.2⟩, hw.2⟩
  let Ω_mid : Set (ℂ × EuclideanSpace ℂ (Fin m)) := Ω₁ ∩ Ω_star
  have h0_fr_mid : (0 : ℂ × EuclideanSpace ℂ (Fin m)) ∈ frontier Ω_mid := by
    refine ⟨Metric.mem_closure_iff.mpr fun r hr ↦ ?_,
      fun h0int ↦ hfr₁.2 (interior_mono inter_subset_left h0int)⟩
    let L : ℝ := max lam₁ lam₂; have hL : 0 < L := lt_of_lt_of_le hlam₁ (le_max_left _ _)
    let t : ℝ := min (r / 2) (1 / (2 * L)); have ht : 0 < t := lt_min (half_pos hr) (by positivity)
    have hLt : L * t ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le).trans_eq (by field_simp [hL.ne'])
    let w : ℂ × EuclideanSpace ℂ (Fin m) := (((-t : ℝ) : ℂ), 0)
    have hneg_line (F : Fin J → EuclideanSpace ℂ (Fin m) → ℝ) (hF0 : ∀ j, F j 0 = 0)
        (a lam : ℝ) (hlamL : lam ≤ L) :
        w.1.re + lam * (w.1.re ^ 2 - w.1.im ^ 2) + (∑ j, F j w.2) + a * ‖w.2‖ ^ (2 * M) < 0 := by
      have hs0 : ∑ j, F j w.2 = 0 := Finset.sum_eq_zero fun j _ ↦ hF0 j
      simp only [w, hs0, Complex.ofReal_re, Complex.ofReal_im, zero_pow two_ne_zero, sub_zero,
        norm_zero, zero_pow (by omega : 2 * M ≠ 0), mul_zero, add_zero]; nlinarith
    refine ⟨w, ⟨hneg_line Hmid hHmid0 (2 / 3) lam₁ (le_max_left _ _),
      hneg_line G hG0 (1 / 3) lam₂ (le_max_right _ _)⟩, ?_⟩
    rw [dist_comm, dist_eq_norm, sub_zero, Prod.norm_def]
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht, norm_zero,
      max_eq_left ht.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  exact ⟨U, Ω_mid, Ω_star, inter_subset_right,
    isBoundaryBumpingAt_iff.mpr ⟨hfrT, hU, h0U, hpsc₁.inter hpsc₂, h0_fr_mid,
      fun w hw ↦ ⟨hsub₁ hw, hsub₃ hw⟩⟩,
    isBoundaryBumpingAt_iff.mpr ⟨h0_fr_mid, hU, h0U, hpsc₂, hfr₂,
      fun w hw ↦ hsub₂ ⟨⟨closure_mono inter_subset_left hw.1.1, hw.1.2⟩, hw.2⟩⟩,
    isBoundaryBumpingAt_iff.mpr ⟨hfrT, hU, h0U, hpsc₂, hfr₂, hsub₃⟩⟩

end TypeModelBumping

/-! ### Base-Case (under standard Lean axioms) Witnesses and Sharpness Counterexamples -/

section BaseCasesAndCounterexamples

private lemma norm_zero_and_tail_le {m : ℕ} (z : EuclideanSpace ℂ (Fin (m + 1))) :
    ‖z.ofLp 0‖ ≤ ‖z‖ ∧ ‖euclideanTail z‖ ≤ ‖z‖ := by
  have hsq := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq z
  exact ⟨by nlinarith [norm_nonneg (z.ofLp 0), norm_nonneg z, sq_nonneg ‖euclideanTail z‖],
    by nlinarith [norm_nonneg (euclideanTail z), norm_nonneg z, sq_nonneg ‖z.ofLp 0‖]⟩

private lemma eq_zero_of_zero_and_tail {m : ℕ} {z : EuclideanSpace ℂ (Fin (m + 1))}
    (h0 : z.ofLp 0 = 0) (ht : euclideanTail z = 0) : z = 0 := by
  ext i; refine Fin.cases h0 (fun j ↦ ?_) i
  simpa [euclideanTail_apply] using congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v.ofLp j) ht

private lemma analyticOnNhd_half_norm_sq (n : ℕ) :
    AnalyticOnNhd ℝ (fun z' : EuclideanSpace ℂ (Fin n) ↦ (1 / 2 : ℝ) * ‖z'‖ ^ 2) univ := by
  let Lre (j : Fin n) := Complex.reCLM.comp ((EuclideanSpace.proj j).restrictScalars ℝ)
  let Lim (j : Fin n) := Complex.imCLM.comp ((EuclideanSpace.proj j).restrictScalars ℝ)
  have heq : (fun z' : EuclideanSpace ℂ (Fin n) ↦ (1 / 2 : ℝ) * ‖z'‖ ^ 2) =
      fun z' ↦ (1 / 2 : ℝ) * ∑ i : Fin n, ((Lre i z') ^ 2 + (Lim i z') ^ 2) := by
    ext z'; rw [EuclideanSpace.norm_sq_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Lre, Lim, sq]
  rw [heq]; intro p _
  exact analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
    (((Lre i).analyticAt p).pow 2).add (((Lim i).analyticAt p).pow 2))

private lemma zero_mem_closure_of_neg_axis {m : ℕ} {S : Set (EuclideanSpace ℂ (Fin (m + 2)))}
    (h : ∀ r : ℝ, 0 < r → EuclideanSpace.single 0 ((-(r / 2) : ℝ) : ℂ) ∈ S) :
    (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ closure S :=
  Metric.mem_closure_iff.mpr fun r hr ↦ ⟨EuclideanSpace.single 0 ((-(r / 2) : ℝ) : ℂ), h r hr, by
    rw [dist_comm, dist_eq_norm, sub_zero, PiLp.norm_single, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr⟩

private lemma closure_sublevel_le {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {w : X} (hw : w ∈ closure {z | f z < 0}) : f w ≤ 0 := by
  have hne := mem_closure_iff_nhdsWithin_neBot.mp hw
  exact le_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := {z | f z < 0}) fun _ hz ↦ hz.le)

private lemma zero_mem_frontier_siegelParaboloid (m : ℕ) :
    (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ frontier (siegelParaboloid (m + 1)) :=
  ⟨zero_mem_closure_of_neg_axis fun r hr ↦ mem_siegelParaboloid_iff_euclideanTail.mpr <| by
      rw [euclideanTail_single_zero, norm_zero, zero_pow two_ne_zero]; simp [half_pos hr],
    by rw [(isOpen_siegelParaboloid (m + 1)).interior_eq, mem_siegelParaboloid_iff_euclideanTail]
       simp⟩

private lemma closure_siegelParaboloid_le {m : ℕ} {w : EuclideanSpace ℂ (Fin (m + 2))}
    (hw : w ∈ closure (siegelParaboloid (m + 1))) : (w.ofLp 0).re + ‖euclideanTail w‖ ^ 2 ≤ 0 :=
  closure_sublevel_le (f := fun z ↦ (z.ofLp 0).re + ‖euclideanTailCLM (m + 1) z‖ ^ 2) (by fun_prop)
    (by convert hw using 2; ext z; exact mem_siegelParaboloid_iff_euclideanTail.symm)

private lemma slitCone_closure_le {m : ℕ} {b : ℝ} {w : EuclideanSpace ℂ (Fin (m + 2))}
    (hw : w ∈ closure {z : EuclideanSpace ℂ (Fin (m + 2)) |
      (z.ofLp 0).re + b * ‖euclideanTail z‖ ^ 2 < ‖z.ofLp 0‖}) :
    (w.ofLp 0).re + b * ‖euclideanTail w‖ ^ 2 ≤ ‖w.ofLp 0‖ :=
  sub_nonpos.mp <| closure_sublevel_le
    (f := fun z ↦ (z.ofLp 0).re + b * ‖euclideanTailCLM (m + 1) z‖ ^ 2 - ‖z.ofLp 0‖) (by fun_prop)
    (by simpa [sub_neg, euclideanTailCLM] using hw)

private lemma isPseudoconvex_siegelModelSublevel (m M : ℕ) :
    IsPseudoconvex {w : EuclideanSpace ℂ (Fin (m + 2)) | (w.ofLp 0).re +
      (1 / 2 : ℝ) * ‖euclideanTail w‖ ^ 2 + (1 / 2 : ℝ) * ‖euclideanTail w‖ ^ (2 * M) < 0} := by
  let ht := euclideanTailCLM (m + 1)
  have hp1 := isPlurisubharmonicOn_re_of_differentiableOn isOpen_univ
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 2))).differentiable.differentiableOn
  have hp2 := (((isPlurisubharmonicOn_norm_sq_euclideanSpace (m + 1)).comp_continuousLinearMap
    ht).const_mul (c := (1 / 2 : ℝ)) (by norm_num)).congr fun _ _ ↦ (EReal.coe_mul _ _).symm
  have hp3 := (((isPlurisubharmonicOn_norm_pow_euclideanSpace (m + 1) M).comp_continuousLinearMap
    ht).const_mul (c := (1 / 2 : ℝ)) (by norm_num)).congr fun _ _ ↦ (EReal.coe_mul _ _).symm
  exact isPseudoconvex_sublevel_univ (u := fun w ↦ (w.ofLp 0).re +
      (1 / 2 : ℝ) * ‖ht w‖ ^ 2 + (1 / 2 : ℝ) * ‖ht w‖ ^ (2 * M)) (by fun_prop)
    (((hp1.add hp2).add hp3).congr fun _ _ ↦ by simp only [Pi.add_apply, ← EReal.coe_add]; rfl)

private lemma zero_mem_frontier_siegelModelSublevel (m : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ frontier {w : EuclideanSpace ℂ (Fin (m + 2)) |
      (w.ofLp 0).re + (1 / 2 : ℝ) * ‖euclideanTail w‖ ^ 2 +
        (1 / 2 : ℝ) * ‖euclideanTail w‖ ^ (2 * M) < 0} :=
  ⟨zero_mem_closure_of_neg_axis fun r hr ↦ by
      simp [euclideanTail_single_zero, zero_pow (by omega : 2 * M ≠ 0), half_pos hr],
    by rw [(isPseudoconvex_siegelModelSublevel m M).isOpen.interior_eq]
       simp [euclideanTail_zero, zero_pow (by omega : 2 * M ≠ 0)]⟩

private lemma siegelParaboloid_inter_ball_subset_model (m : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (id : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2))) ''
        (siegelParaboloid (m + 1) ∩ ball 0 1) ⊆
      {w : EuclideanSpace ℂ (Fin (m + 2)) | (w.ofLp 0).re +
        (1 / 2 : ℝ) * ‖euclideanTail w‖ ^ 2 + (1 / 2 : ℝ) * ‖euclideanTail w‖ ^ (2 * M) < 0} := by
  rintro _ ⟨w, ⟨hwΩ, hw_ball⟩, rfl⟩; rw [mem_siegelParaboloid_iff_euclideanTail] at hwΩ
  have hpow := pow_le_pow_of_le_one (norm_nonneg (euclideanTail w))
    ((norm_zero_and_tail_le w).2.trans (mem_ball_zero_iff.mp hw_ball).le) (by omega : 2 ≤ 2 * M)
  change (w.ofLp 0).re + (1 / 2 : ℝ) * ‖euclideanTail w‖ ^ 2 +
    (1 / 2 : ℝ) * ‖euclideanTail w‖ ^ (2 * M) < 0; linarith

private lemma isPseudoconvex_slitCone {m : ℕ} {b : ℝ} (hb : 0 < b) :
    IsPseudoconvex {z : EuclideanSpace ℂ (Fin (m + 2)) |
      (z.ofLp 0).re + b * ‖euclideanTail z‖ ^ 2 < ‖z.ofLp 0‖} := by
  let e := normalSplitCLE (m + 1)
  let W : Set (EuclideanSpace ℂ (Fin (m + 2))) :=
    e.symm '' ({ζ : ℂ | -ζ ∈ Complex.slitPlane} ×ˢ univ)
  have hW_psc : IsPseudoconvex W := (isPseudoconvex_image_continuousLinearEquiv e.symm).mpr
    ((isPseudoconvex_of_isOpen_complex (Complex.isOpen_slitPlane.preimage continuous_neg)).prod
      isPseudoconvex_univ)
  have hW_mem (z : EuclideanSpace ℂ (Fin (m + 2))) : z ∈ W ↔ -(z.ofLp 0) ∈ Complex.slitPlane :=
    ⟨fun ⟨_, ⟨hq, _⟩, h⟩ ↦ h ▸ by dsimp only [e]; simpa using hq,
      fun hz ↦ ⟨e z, ⟨hz, mem_univ _⟩, e.symm_apply_apply z⟩⟩
  let c : ℝ := Real.sqrt (b / 2); have hc_pos : 0 < c := Real.sqrt_pos.mpr (half_pos hb)
  have hc_sq : 2 * c ^ 2 = b := by rw [Real.sq_sqrt (half_pos hb).le]; ring
  let hsqrt (z : EuclideanSpace ℂ (Fin (m + 2))) : ℂ :=
    Complex.exp ((1 / 2 : ℂ) * Complex.log (-(z.ofLp 0)))
  let u (z : EuclideanSpace ℂ (Fin (m + 2))) : ℝ := c * ‖euclideanTail z‖ - (hsqrt z).re
  have hdiff : DifferentiableOn ℂ hsqrt W := fun z hz ↦ by
    have h0 := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 2))).differentiableAt (x := z) |>.neg
    exact (Complex.differentiableAt_exp.comp z ((differentiableAt_const _).mul
      ((Complex.differentiableAt_log ((hW_mem z).mp hz)).comp z h0))).differentiableWithinAt
  have hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) W := by
    have hp1 : IsPlurisubharmonicOn (fun z ↦ ((c * ‖euclideanTail z‖ : ℝ) : EReal)) W :=
      (((isPlurisubharmonicOn_norm_univ.comp_continuousLinearMap (euclideanTailCLM (m + 1))).mono
        (subset_univ _)).const_mul hc_pos.le).congr fun _ _ ↦ (EReal.coe_mul _ _).symm
    have hp2 : IsPlurisubharmonicOn (fun z ↦ ((-(hsqrt z).re : ℝ) : EReal)) W :=
      (isPlurisubharmonicOn_re_of_differentiableOn hW_psc.isOpen hdiff.neg).congr fun _ _ ↦ by
        simp [Complex.neg_re]
    exact (hp1.add hp2).congr fun _ _ ↦ by
      simp only [Pi.add_apply, ← EReal.coe_add, u, sub_eq_add_neg]
  have hre_sq {w : ℂ} (hw : w ∈ Complex.slitPlane) :
      0 < (Complex.exp ((1 / 2 : ℂ) * Complex.log w)).re ∧
        2 * (Complex.exp ((1 / 2 : ℂ) * Complex.log w)).re ^ 2 = ‖w‖ + w.re := by
    set s : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log w)
    have harg := lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.slitPlane_arg_ne_pi hw)
    have hs_pos : 0 < s.re := by
      rw [Complex.exp_re, show ((1 / 2 : ℂ) * Complex.log w).im = w.arg / 2 by
        simp [Complex.mul_im, Complex.log_im]; ring]
      exact mul_pos (Real.exp_pos _)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩)
    have hs_sq : s ^ 2 = w := by
      rw [sq, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log w + (1 / 2 : ℂ) * Complex.log w =
        Complex.log w by ring, Complex.exp_log (Complex.slitPlane_ne_zero hw)]
    have hw_re : w.re = s.re ^ 2 - s.im ^ 2 := by rw [← hs_sq, sq, Complex.mul_re]; ring
    have hw_n : ‖w‖ = s.re ^ 2 + s.im ^ 2 := by
      rw [← hs_sq, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    exact ⟨hs_pos, by linarith⟩
  have hset : {z : EuclideanSpace ℂ (Fin (m + 2)) |
      (z.ofLp 0).re + b * ‖euclideanTail z‖ ^ 2 < ‖z.ofLp 0‖} = {z ∈ W | u z < 0} := by
    ext z; simp only [mem_ofPred_eq, hW_mem]; constructor
    · intro hlt
      have hslit : -(z.ofLp 0) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; by_contra hnot; push Not at hnot
        have hsq : ‖z.ofLp 0‖ ^ 2 = (z.ofLp 0).re ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, show (z.ofLp 0).im = 0 by
            simpa using hnot.2]; ring
        nlinarith [norm_nonneg (z.ofLp 0), show 0 ≤ (z.ofLp 0).re by simpa using hnot.1,
          show 0 ≤ b * ‖euclideanTail z‖ ^ 2 by positivity]
      obtain ⟨hs_pos, hs_sq⟩ := hre_sq hslit
      have hsq_lt : 2 * (c * ‖euclideanTail z‖) ^ 2 < 2 * (hsqrt z).re ^ 2 := by
        rw [mul_pow, ← mul_assoc, hc_sq, hs_sq, norm_neg, Complex.neg_re]; linarith
      refine ⟨hslit, sub_neg.mpr ?_⟩
      nlinarith [mul_nonneg hc_pos.le (norm_nonneg (euclideanTail z))]
    · rintro ⟨hslit, hu_neg⟩; obtain ⟨hs_pos, hs_sq⟩ := hre_sq hslit
      have hsq_lt : 2 * (c * ‖euclideanTail z‖) ^ 2 < 2 * (hsqrt z).re ^ 2 := by
        nlinarith [sub_neg.mp hu_neg, mul_nonneg hc_pos.le (norm_nonneg (euclideanTail z))]
      rw [mul_pow, ← mul_assoc, hc_sq, hs_sq, norm_neg, Complex.neg_re] at hsq_lt; linarith
  rw [hset]
  exact hW_psc.pshSublevel
    ((continuous_const.mul (euclideanTailCLM (m + 1)).continuous.norm).continuousOn.sub
      (Complex.continuous_re.comp_continuousOn hdiff.continuousOn)) hu_psh

private lemma slitCone_bumping_and_dist {m : ℕ} {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    let Ω : Set (EuclideanSpace ℂ (Fin (m + 2))) :=
      normalModelDomain (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖z'‖ ^ 2) 0
    let Ω_b : Set (EuclideanSpace ℂ (Fin (m + 2))) :=
      {z | (z.ofLp 0).re + b * ‖euclideanTail z‖ ^ 2 < ‖z.ofLp 0‖}
    IsBoundaryBumpingAt Ω 0 (ball 0 1) Ω_b ∧
      ∀ q ∈ frontier Ω ∩ ball 0 1,
        (1 / 5 : ℝ) * ‖q.ofLp 0‖ ≤ infDist q (frontier Ω_b) ∧
          infDist q (frontier Ω_b) ≤ ‖q.ofLp 0‖ := by
  intro Ω Ω_b
  have hΩ_eq : Ω = siegelParaboloid (m + 1) := normalModelDomain_norm_sq_zero_eq_siegelParaboloid _
  have hpsc : IsPseudoconvex Ω_b := isPseudoconvex_slitCone hb0
  have h0_fr_b : (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ frontier Ω_b :=
    ⟨zero_mem_closure_of_neg_axis fun r hr ↦ by
        simp only [Ω_b, mem_ofPred_eq, euclideanTail_single_zero, norm_zero, zero_pow two_ne_zero,
          PiLp.single_eq_same, Complex.ofReal_re, mul_zero, add_zero, Complex.norm_real,
          Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]; linarith,
      by rw [hpsc.isOpen.interior_eq]; simp [Ω_b]⟩
  refine ⟨isBoundaryBumpingAt_iff.mpr ⟨hΩ_eq ▸ zero_mem_frontier_siegelParaboloid m, isOpen_ball,
    mem_ball_self zero_lt_one, hpsc, h0_fr_b, ?_⟩, fun q ⟨hq_fr, hq_ball⟩ ↦ ?_⟩
  · rintro z ⟨⟨hz_cl, hz_ne⟩, _⟩
    have hle := closure_siegelParaboloid_le (hΩ_eq ▸ hz_cl)
    change (z.ofLp 0).re + b * ‖euclideanTail z‖ ^ 2 < ‖z.ofLp 0‖
    by_cases hz' : euclideanTail z ≠ 0
    · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hz'), norm_nonneg (z.ofLp 0)]
    · push Not at hz'
      have hz0_ne : z.ofLp 0 ≠ 0 := fun h0 ↦ hz_ne (eq_zero_of_zero_and_tail h0 hz')
      rw [hz', norm_zero, zero_pow two_ne_zero] at hle ⊢; linarith [norm_pos_iff.mpr hz0_ne]
  · have hq_eq : (q.ofLp 0).re + ‖euclideanTail q‖ ^ 2 = 0 :=
      le_antisymm (closure_siegelParaboloid_le (hΩ_eq ▸ hq_fr.1))
        (not_lt.mp (mem_siegelParaboloid_iff_euclideanTail.not.mp fun hqΩ ↦
          hq_fr.2 ((hΩ_eq ▸ isOpen_siegelParaboloid _).interior_eq.symm ▸ (hΩ_eq.symm ▸ hqΩ))))
    constructor
    · rw [le_infDist ⟨0, h0_fr_b⟩]; intro w hw_fr
      have hw_eq : (w.ofLp 0).re + b * ‖euclideanTail w‖ ^ 2 = ‖w.ofLp 0‖ :=
        le_antisymm (slitCone_closure_le hw_fr.1)
          (not_lt.mp fun hlt ↦ hw_fr.2 (hpsc.isOpen.interior_eq.symm ▸ hlt))
      set d : ℝ := dist q w
      have hq1 : ‖q.ofLp 0‖ ≤ 1 ∧ ‖euclideanTail q‖ ≤ 1 :=
        ⟨(norm_zero_and_tail_le q).1.trans (mem_ball_zero_iff.mp hq_ball).le,
          (norm_zero_and_tail_le q).2.trans (mem_ball_zero_iff.mp hq_ball).le⟩
      by_cases hd1 : 1 ≤ d
      · linarith
      · push Not at hd1
        have h0_le : ‖q.ofLp 0 - w.ofLp 0‖ ≤ d :=
          (norm_zero_and_tail_le (q - w)).1.trans_eq (dist_eq_norm q w).symm
        have ht_le : ‖euclideanTail q - euclideanTail w‖ ≤ d := by
          simpa [euclideanTail_sub] using
            (norm_zero_and_tail_le (q - w)).2.trans_eq (dist_eq_norm q w).symm
        have h1 : ‖q.ofLp 0‖ - ‖w.ofLp 0‖ ≤ d := (norm_sub_norm_le _ _).trans h0_le
        have h2 : (w.ofLp 0).re - (q.ofLp 0).re ≤ d :=
          (show (w.ofLp 0).re - (q.ofLp 0).re = -((q.ofLp 0 - w.ofLp 0).re) by simp) ▸
            ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans h0_le
        have h3 : ‖euclideanTail w‖ - ‖euclideanTail q‖ ≤ d := by
          calc ‖euclideanTail w‖ - ‖euclideanTail q‖
              ≤ ‖euclideanTail w - euclideanTail q‖ := norm_sub_norm_le _ _
            _ = ‖euclideanTail q - euclideanTail w‖ := norm_sub_rev _ _
            _ ≤ d := ht_le
        have hd_nn : 0 ≤ d := dist_nonneg
        have h4 : ‖euclideanTail w‖ ^ 2 - ‖euclideanTail q‖ ^ 2 ≤ 2 * d + d ^ 2 := by
          nlinarith only [h3, hq1.2, norm_nonneg (euclideanTail q), norm_nonneg (euclideanTail w),
            hd_nn]
        have hb4 : b * (‖euclideanTail w‖ ^ 2 - ‖euclideanTail q‖ ^ 2) ≤ 2 * d + d ^ 2 := by
          nlinarith only [h4, hb0, hb1, hd_nn, sq_nonneg d]
        nlinarith only [hq_eq, hw_eq, h1, h2, hb4, hb0, hb1, hd1, hd_nn,
          sq_nonneg ‖euclideanTail q‖]
    · by_cases hq0 : q.ofLp 0 = 0
      · have hq'0 : euclideanTail q = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [hq0] using hq_eq))
        rw [eq_zero_of_zero_and_tail hq0 hq'0, infDist_zero_of_mem h0_fr_b]; simp
      · have hq0_pos : 0 < ‖q.ofLp 0‖ := norm_pos_iff.mpr hq0
        let denom : ℝ := ‖q.ofLp 0‖ + ‖euclideanTail q‖ ^ 2; have hdp : 0 < denom := by positivity
        let s : ℝ := b * ‖euclideanTail q‖ ^ 2 / denom; have hs_nn : 0 ≤ s := by positivity
        have hs_lt1 : s < 1 := (div_lt_one hdp).mpr (by nlinarith [sq_nonneg ‖euclideanTail q‖])
        let pt (t : ℝ) := (normalSplitCLE (m + 1)).symm ((t : ℂ) * q.ofLp 0, euclideanTail q)
        have hpt_dist (t₁ t₂ : ℝ) : dist (pt t₁) (pt t₂) = |t₁ - t₂| * ‖q.ofLp 0‖ := by
          have hsub : pt t₁ - pt t₂ = EuclideanSpace.single 0 (((t₁ - t₂ : ℝ) : ℂ) * q.ofLp 0) := by
            ext i; refine Fin.cases (by simp [pt, sub_mul]) (fun _ ↦ by simp [pt]) i
          rw [dist_eq_norm, hsub, PiLp.norm_single, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have heval (t : ℝ) (ht : 0 ≤ t) : ((pt t).ofLp 0).re + b * ‖euclideanTail (pt t)‖ ^ 2 -
            ‖(pt t).ofLp 0‖ = b * ‖euclideanTail q‖ ^ 2 - t * denom := by
          simp only [pt, normalSplitCLE_symm_ofLp_zero, euclideanTail_normalSplitCLE_symm,
            Complex.re_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, denom]
          rw [show (q.ofLp 0).re = -‖euclideanTail q‖ ^ 2 by linarith]; ring
        have hs_mul : s * denom = b * ‖euclideanTail q‖ ^ 2 := div_mul_cancel₀ _ hdp.ne'
        have hw_fr : pt s ∈ frontier Ω_b := by
          refine ⟨Metric.mem_closure_iff.mpr fun r hr ↦ ?_, by
            rw [hpsc.isOpen.interior_eq]; simp only [Ω_b, mem_ofPred_eq]; linarith [heval s hs_nn]⟩
          let δ : ℝ := min (1 - s) (r / (2 * ‖q.ofLp 0‖))
          have hδ : 0 < δ := lt_min (sub_pos.mpr hs_lt1) (by positivity)
          refine ⟨pt (s + δ), by
            simp only [Ω_b, mem_ofPred_eq]; linarith [heval (s + δ) (by linarith), mul_pos hδ hdp],
            ?_⟩
          rw [hpt_dist, show s - (s + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
          exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) hq0_pos.le).trans_eq
            (by field_simp [hq0_pos.ne'])).trans_lt (half_lt_self hr)
        have hq_pt1 : q = pt 1 := by ext i; refine Fin.cases (by simp [pt]) (fun _ ↦ by simp [pt]) i
        refine (infDist_le_dist_of_mem hw_fr).trans ?_
        conv_lhs => rw [hq_pt1]
        rw [hpt_dist, abs_of_nonneg (sub_nonneg.mpr hs_lt1.le)]; nlinarith

/-- **Base Case (under standard Lean axioms) 1 for `diederichFornaess_modelContainment`**: for every
`m : ℕ`, the Siegel paraboloid `siegelParaboloid (m + 1) ⊆ ℂ^{m+2}` unconditionally satisfies
`HasDFModelContainmentAt` at `0` with `L = 1`. -/
theorem hasDFModelContainmentAt_siegelParaboloid (m : ℕ) :
    HasDFModelContainmentAt (siegelParaboloid (m + 1)) 0 1 := by
  refine hasDFModelContainmentAt_iff.mpr ⟨isLocallyBumpableAt_iff.mpr ⟨ball 0 1, _,
    normalModelDomain_norm_sq_zero_eq_siegelParaboloid _ ▸
      (slitCone_bumping_and_dist (m := m) (b := 1 / 2) (by norm_num) (by norm_num)).1⟩, fun M₀ ↦ ?_⟩
  let M : ℕ := max M₀ 2; have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) (le_max_right M₀ 2)
  let R : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ (1 / 2 : ℝ) * ‖z'‖ ^ 2
  let Ω_t : Set (EuclideanSpace ℂ (Fin (m + 2))) :=
    {w | (w.ofLp 0).re + R (euclideanTail w) + (1 / 2 : ℝ) * ‖euclideanTail w‖ ^ (2 * M) < 0}
  refine ⟨ball 0 1, ball 0 1, Ω_t, id, id, R, R, 0, 1, M, 1 / 2, isOpen_ball,
    mem_ball_self zero_lt_one, isOpen_ball, mem_ball_self zero_lt_one, fun _ _ ↦ analyticAt_id,
    fun _ _ ↦ analyticAt_id, rfl, bijOn_id (ball 0 1), fun _ _ ↦ rfl, fun _ _ ↦ rfl, le_rfl, le_rfl,
    le_rfl, by norm_num, analyticOnNhd_half_norm_sq (m + 1), by simp [R], ?_, ?_,
    ⟨EuclideanSpace.single 0 1, by simp [R]⟩, by
      simpa using Asymptotics.isBigO_zero (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖z'‖ ^ 3)
        (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1)))),
    fun _ _ ↦ analyticAt_const, isNormalRemainderAtZero_zero (m + 1),
    isPseudoconvex_siegelModelSublevel m M, zero_mem_frontier_siegelModelSublevel m hM1,
    siegelParaboloid_inter_ball_subset_model m hM1, ?_⟩
  · refine isRealHomogeneous_iff.mpr fun t ht z' ↦ by
      dsimp only [R]; rw [norm_smul, Real.norm_of_nonneg ht, mul_pow,
        show (2 * (1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  · exact ((isPlurisubharmonicOn_norm_sq_euclideanSpace (m + 1)).const_mul (c := (1 / 2 : ℝ))
      (by norm_num)).congr fun _ _ ↦ by dsimp only [R]; rw [← EReal.coe_mul]
  · ext w; simp only [mem_inter_iff, mem_ofPred_eq, Ω_t, Pi.zero_apply, add_zero]; exact and_comm

/-- **Base Case (under standard Lean axioms) 2 for `diederichFornaess_modelContainment`**: the `ℂ³`
Siegel paraboloid
`siegelParaboloid 2` unconditionally satisfies `HasDFBivarPolyContainmentAt` at `0` with `L = 1`
via `(2⁻¹ : ℂ) • stdQuadBivarPoly`. -/
theorem hasDFBivarPolyContainmentAt_siegelParaboloid :
    HasDFBivarPolyContainmentAt (siegelParaboloid 2) 0 1 := by
  refine hasDFBivarPolyContainmentAt_iff.mpr
    ⟨hasDFModelContainmentAt_siegelParaboloid 1, fun M₀ ↦ ?_⟩
  let M : ℕ := max M₀ 2; have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) (le_max_right M₀ 2)
  let Q : BivarMixedPoly := (2⁻¹ : ℂ) • stdQuadBivarPoly
  have hQ_herm (zw : EuclideanSpace ℂ (Fin 2)) : hermitianPart Q zw = (1 / 2 : ℝ) * ‖zw‖ ^ 2 := by
    rw [hermitianPart_apply, mixedPolyEval_smul, mixedPolyEval_stdQuadBivarPoly,
      show (2⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hQ_pf : IsPluriharmonicFreeBivarPoly Q := isPluriharmonicFreeBivarPoly_iff.mpr fun a ha ↦
    (isPluriharmonicFreeBivarPoly_iff.mp isPluriharmonicFreeBivarPoly_stdQuadBivarPoly) a
      (Finsupp.support_smul ha)
  have hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * 1 := fun a ha ↦ by
    rcases Finset.mem_union.mp (Finsupp.support_add (Finsupp.support_smul ha)) with h | h <;>
      (have := Finsupp.support_single_subset h; simp only [Finset.mem_singleton] at this; subst this
       rfl)
  have hQ_ne : Q.support.Nonempty := ⟨(1, 1, 0, 0), Finsupp.mem_support_iff.mpr <| by
    simp [Q, stdQuadBivarPoly_def,
      Finsupp.single_eq_of_ne (by decide : (1, 1, 0, 0) ≠ (0, 0, 1, 1))]⟩
  have hbigO : (fun zw : EuclideanSpace ℂ (Fin 2) ↦ hermitianPart Q zw - hermitianPart Q zw) =O[
      𝓝 (0 : EuclideanSpace ℂ (Fin 2))] (fun zw ↦ ‖zw‖ ^ (2 * 1 + 1)) := by
    simpa using Asymptotics.isBigO_zero (fun zw : EuclideanSpace ℂ (Fin 2) ↦ ‖zw‖ ^ 3)
      (𝓝 (0 : EuclideanSpace ℂ (Fin 2)))
  refine ⟨ball 0 1, ball 0 1, _, id, id, Q, Q, 0, 1, M, 1 / 2, isOpen_ball,
    mem_ball_self zero_lt_one, isOpen_ball, mem_ball_self zero_lt_one, fun _ _ ↦ analyticAt_id,
    fun _ _ ↦ analyticAt_id, rfl, bijOn_id (ball 0 1), fun _ _ ↦ rfl, fun _ _ ↦ rfl, le_rfl, le_rfl,
    le_rfl, by norm_num, hQ_pf, hQ_pf, hQ_deg, hQ_ne,
    ⟨EuclideanSpace.single 0 1, by rw [hQ_herm]; simp⟩,
    ((isPlurisubharmonicOn_norm_sq_euclideanSpace 2).const_mul (c := (1 / 2 : ℝ))
      (by norm_num)).congr fun zw _ ↦ by dsimp only; rw [hQ_herm, ← EReal.coe_mul],
    hbigO, fun _ _ ↦ analyticAt_const, isNormalRemainderAtZero_zero 2,
    isPseudoconvex_siegelModelSublevel 1 M, zero_mem_frontier_siegelModelSublevel 1 hM1,
    siegelParaboloid_inter_ball_subset_model 1 hM1, ?_⟩
  ext w; simp only [mem_inter_iff, mem_ofPred_eq, hQ_herm, Pi.zero_apply, add_zero]; exact and_comm

/-- **Sharpness (under standard Lean axioms) Counterexample (Kontinuitätssatz)**: in complex
dimension `m + 2 ≥ 2`,
the Levi-flat half-space `{z | (z.ofLp 0).re < 0}` is not locally bumpable at `0`. -/
theorem not_isLocallyBumpableAt_leviFlatHalfSpace (m : ℕ) :
    ¬ IsLocallyBumpableAt {z : EuclideanSpace ℂ (Fin (m + 2)) | (z.ofLp 0).re < 0} 0 := by
  let e₀ : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single 1 1
  rintro ⟨U, Ω_star, hB⟩
  obtain ⟨_, hU_open, h0U, hpsc, h0_fr, hbump⟩ := isBoundaryBumpingAt_iff.mp hB
  obtain ⟨ε₀, hε₀_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let ε : ℝ := ε₀ / 3; have hε_pos : 0 < ε := by positivity
  have hmem_star (t : ℝ) (ζ : ℂ) (ht : 0 ≤ t) (ht_le : t ≤ ε) (hζ : ‖ζ‖ ≤ 1)
      (hpos : 0 < t ∨ ‖ζ‖ = 1) : ((-t : ℝ) : ℂ) • e₀ + (ε * ζ) • e₁ ∈ Ω_star := by
    refine hbump ⟨⟨Metric.mem_closure_iff.mpr fun r hr ↦
      ⟨((-(t + r / 2) : ℝ) : ℂ) • e₀ + (ε * ζ) • e₁, by simp [e₀, e₁]; linarith, by
        rw [dist_eq_norm, add_sub_add_right_eq_sub, ← sub_smul,
          show ((-t : ℝ) : ℂ) - ((-(t + r / 2) : ℝ) : ℂ) = ((r / 2 : ℝ) : ℂ) by push_cast; ring,
          norm_smul, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le,
          show ‖e₀‖ = 1 by simp [e₀], mul_one]; exact half_lt_self hr⟩,
      fun hEq ↦ ?_⟩, hball_U <| mem_ball_zero_iff.mpr ?_⟩
    · rcases hpos with ht_pos | hζ1
      · have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin (m + 2)) ↦ (v.ofLp 0).re) hEq
        simp [e₀, e₁] at h0; linarith
      · have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin (m + 2)) ↦ ‖v.ofLp 1‖) hEq
        simp [e₀, e₁, Complex.norm_real, Real.norm_of_nonneg hε_pos.le, hζ1] at h1; linarith
    · have h1 := norm_add_le (((-t : ℝ) : ℂ) • e₀) ((ε * ζ) • e₁)
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht,
        norm_mul, abs_of_pos hε_pos, show ‖e₀‖ = 1 by simp [e₀], show ‖e₁‖ = 1 by simp [e₁],
        mul_one] at h1
      nlinarith [show 3 * ε = ε₀ by dsimp only [ε]; ring]
  let K : Set (EuclideanSpace ℂ (Fin (m + 2))) :=
    (fun q : ℝ × ℂ ↦ ((-q.1 : ℝ) : ℂ) • e₀ + (ε * q.2) • e₁) '' (Icc 0 ε ×ˢ sphere (0 : ℂ) 1)
  have hK_cpct : IsCompact K :=
    (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)).image (by fun_prop)
  have hK_sub : K ⊆ Ω_star := by
    rintro _ ⟨⟨t, ζ⟩, ⟨⟨ht0, ht1⟩, hζ⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hζ; exact hmem_star t ζ ht0 ht1 hζ.le (Or.inr hζ)
  have hcenter_hull (t : ℝ) (ht_pos : 0 < t) (ht_le : t ≤ ε) :
      ((-t : ℝ) : ℂ) • e₀ ∈ pshHull Ω_star K := by
    let zt := ((-t : ℝ) : ℂ) • e₀; let v := (ε : ℂ) • e₁
    have hD : (fun ζ : ℂ ↦ zt + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ Ω_star := by
      rintro _ ⟨ζ, hζ, rfl⟩; dsimp only
      rw [show zt + ζ • v = ((-t : ℝ) : ℂ) • e₀ + (ε * ζ) • e₁ by
        dsimp only [zt, v]; rw [smul_smul, mul_comm]]
      exact hmem_star t ζ ht_pos.le ht_le (mem_closedBall_zero_iff.mp hζ) (Or.inl ht_pos)
    have hzt : zt ∈ Ω_star := hD ⟨0, mem_closedBall_self zero_le_one, by simp⟩
    refine mem_pshHull_iff.mpr ⟨hzt, fun u huc hup c hc ↦
      (hup.le_circleAverage huc hzt hD).trans ?_⟩
    simpa [Real.circleAverage_const, Function.comp_def] using Real.circleAverage_mono
      ((huc.comp (by fun_prop) fun ζ hζ ↦
        hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩).circleIntegrable')
      continuousOn_const.circleIntegrable' fun ζ hζ ↦
        hc _ ⟨(t, ζ), ⟨⟨ht_pos.le, ht_le⟩, by simpa using hζ⟩, by
          dsimp only [zt, v]; rw [smul_smul, mul_comm]⟩
  have h0_cl : (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ closure (pshHull Ω_star K) :=
    Metric.mem_closure_iff.mpr fun δ hδ ↦ by
      let t : ℝ := min ε (δ / 2); have ht_pos : 0 < t := lt_min hε_pos (half_pos hδ)
      refine ⟨((-t : ℝ) : ℂ) • e₀, hcenter_hull t ht_pos (min_le_left _ _), ?_⟩
      rw [dist_eq_norm, zero_sub, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_of_pos ht_pos, show ‖e₀‖ = 1 by simp [e₀], mul_one]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  exact h0_fr.2 (hpsc.isOpen.interior_eq.symm ▸
    pshHull_subset Ω_star K ((hpsc.isPshConvex hK_sub hK_cpct).isClosed.closure_eq ▸ h0_cl))

/-- **Sharpness (under standard Lean axioms) Counterexample for
`diederichFornaess_modelContainment`**: the Levi-flat
half-space `{z ∈ ℂ^{m+2} | (z.ofLp 0).re < 0}` fails `HasDFModelContainmentAt` at `0` for every
`L : ℕ`, witnessing the necessity of finite D'Angelo `1`-type. -/
theorem not_hasDFModelContainmentAt_leviFlatHalfSpace (m L : ℕ) :
    ¬ HasDFModelContainmentAt {z : EuclideanSpace ℂ (Fin (m + 2)) | (z.ofLp 0).re < 0} 0 L :=
  fun h ↦ not_isLocallyBumpableAt_leviFlatHalfSpace m h.isLocallyBumpableAt

/-- **Sharpness (under standard Lean axioms) Counterexample in `ℂ³`**: the Levi-flat half-space
  fails
`HasDFBivarPolyContainmentAt` at `0` for every `L : ℕ`. -/
theorem not_hasDFBivarPolyContainmentAt_leviFlatHalfSpace (L : ℕ) :
    ¬ HasDFBivarPolyContainmentAt {z : EuclideanSpace ℂ (Fin 3) | (z.ofLp 0).re < 0} 0 L :=
  fun h ↦ not_hasDFModelContainmentAt_leviFlatHalfSpace 1 L h.1

/-- **Base Case (under standard Lean axioms) 1 for `noell_homogeneousBumping`**: for every `m : ℕ`
and `1 ≤ k`, the
isotropic norm power `z' ↦ ‖z'‖ ^ (2 * k)` on `ℂ^{m+1}` is homogeneously PSH bumpable. -/
theorem isBumpableHomogeneousPSH_norm_pow_euclideanSpace (m k : ℕ) (hk : 1 ≤ k) :
    IsBumpableHomogeneousPSH (m + 1) k
      (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖z'‖ ^ (2 * k)) :=
  isBumpableHomogeneousPSH_of_pos_on_sphere hk (by fun_prop)
    (by simpa [Nat.cast_mul] using isRealHomogeneous_norm_pow (m + 1) (2 * k))
    fun z hz ↦ by rw [mem_sphere_zero_iff_norm.mp hz, one_pow]; exact zero_lt_one

/-- **Base Case (under standard Lean axioms) 2 for `noell_homogeneousBumping`**: the quadratic
  normal
model domain
`normalModelDomain (fun z' ↦ ‖z'‖ ^ 2) 0` (the Siegel paraboloid) unconditionally satisfies the
nested intermediate support bumping conclusion of Noell's theorem for every `A ≥ 1`. -/
theorem exists_intermediate_bumping_normalModelDomain_norm_sq (m : ℕ) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∃ U Ω_half Ω_star : Set (EuclideanSpace ℂ (Fin (m + 2))),
        HasIntermediateSupportBumpingAt
          (normalModelDomain (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖z'‖ ^ 2) 0) 0 U
          Ω_half Ω_star (fun z ↦ z.ofLp 0 - ((A * ‖euclideanTail z‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨hB_half, hdist_half⟩ := slitCone_bumping_and_dist (m := m) (b := 1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨hB_star, hdist_star⟩ := slitCone_bumping_and_dist (m := m) (b := 1 / 4)
    (by norm_num) (by norm_num)
  refine ⟨1, zero_lt_one, fun A hA ↦ ⟨ball 0 1, _, _, hasIntermediateSupportBumpingAt_iff.mpr
    ⟨hasLocalSupportBumpingAt_iff.mpr ⟨hB_star, ?_, ?_⟩, hB_half, fun z (hz : _ < _) ↦ by
      change (z.ofLp 0).re + (1 / 4 : ℝ) * ‖euclideanTail z‖ ^ 2 < ‖z.ofLp 0‖
      linarith [sq_nonneg ‖euclideanTail z‖], ?_⟩⟩⟩
  · refine isComparableOn_iff.mpr ⟨1, 5 * (A + 1), zero_lt_one, by linarith, fun q hq ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hdist_star q hq
    have hΩ_eq := normalModelDomain_norm_sq_zero_eq_siegelParaboloid (m + 1)
    have hq_re : (q.ofLp 0).re = -‖euclideanTail q‖ ^ 2 := by
      have hle := closure_siegelParaboloid_le (hΩ_eq ▸ hq.1.1)
      have hnot : q ∉ siegelParaboloid (m + 1) := fun hqΩ ↦ hq.1.2
        ((hΩ_eq.symm ▸ (isOpen_siegelParaboloid (m + 1)).interior_eq.symm ▸ hqΩ))
      linarith [not_lt.mp (mem_siegelParaboloid_iff_euclideanTail.not.mp hnot)]
    set Φq : ℂ := q.ofLp 0 - ((A * ‖euclideanTail q‖ ^ 2 : ℝ) : ℂ)
    have hΦ_sq : ‖Φq‖ ^ 2 = (A + 1) ^ 2 * (‖euclideanTail q‖ ^ 2) ^ 2 + (q.ofLp 0).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Φq, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        sub_zero, hq_re]; ring
    have hq0_sq : ‖q.ofLp 0‖ ^ 2 = (‖euclideanTail q‖ ^ 2) ^ 2 + (q.ofLp 0).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hq_re]; ring
    have hΦ_ge : ‖q.ofLp 0‖ ≤ ‖Φq‖ := by
      have hsq : ‖q.ofLp 0‖ ^ 2 ≤ ‖Φq‖ ^ 2 := by
        rw [hΦ_sq, hq0_sq]
        linarith [le_mul_of_one_le_left (sq_nonneg (‖euclideanTail q‖ ^ 2))
          (by nlinarith : (1 : ℝ) ≤ (A + 1) ^ 2)]
      nlinarith [norm_nonneg (q.ofLp 0), norm_nonneg Φq]
    have hΦ_le : ‖Φq‖ ≤ (A + 1) * ‖q.ofLp 0‖ := by
      have hsq : ‖Φq‖ ^ 2 ≤ ((A + 1) * ‖q.ofLp 0‖) ^ 2 := by
        rw [mul_pow, hΦ_sq, hq0_sq]
        linarith [le_mul_of_one_le_left (sq_nonneg (q.ofLp 0).im) (by nlinarith : 1 ≤ (A + 1) ^ 2)]
      nlinarith [norm_nonneg Φq, mul_nonneg (by linarith : 0 ≤ A + 1) (norm_nonneg (q.ofLp 0))]
    exact ⟨by linarith, hΦ_le.trans (by nlinarith)⟩
  · ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨⟨hz_cl, _⟩, hΦ0⟩ ↦ ?_, by
      rintro rfl; exact ⟨⟨(isBoundaryBumpingAt_iff.mp hB_star).2.2.2.2.1.1,
        mem_ball_self zero_lt_one⟩, by simp⟩⟩
    have hz0_eq : z.ofLp 0 = ((A * ‖euclideanTail z‖ ^ 2 : ℝ) : ℂ) := sub_eq_zero.mp hΦ0
    have hcl_le := slitCone_closure_le hz_cl
    rw [hz0_eq, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hcl_le
    have hz'0 : euclideanTail z = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    exact eq_zero_of_zero_and_tail (by simp [hz0_eq, hz'0]) hz'0
  · refine isComparableOn_iff.mpr ⟨1 / 5, 5, by norm_num, by norm_num, fun q hq ↦ ?_⟩
    obtain ⟨hlo_h, hhi_h⟩ := hdist_half q hq; obtain ⟨hlo_s, hhi_s⟩ := hdist_star q hq
    exact ⟨by linarith, by linarith⟩
/-- **Sharpness (under standard Lean axioms) Counterexample for `noell_homogeneousBumping`**: for `1
≤ k`, the smooth
`2 * k`-homogeneous PSH function `P(z) = ‖z.ofLp 0‖ ^ (2 * k)` on `ℂ²` satisfies every hypothesis
of Noell's theorem except the absence of harmonic complex lines (it is harmonic along `ℂ • e₁`),
and admits no homogeneous plurisubharmonic radial bump. -/
theorem not_exists_radial_psh_bump_coordZeroPow_of_harmonic_line {k : ℕ} (hk : 1 ≤ k) :
    let P : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦ ‖z.ofLp 0‖ ^ (2 * k)
    IsPlurisubharmonicOn (fun z ↦ (P z : EReal)) univ ∧ ContDiff ℝ ∞ P ∧
      IsRealHomogeneous 2 (2 * k : ℝ) P ∧ (∃ z, P z ≠ 0) ∧
      IsHarmonicOnComplexLine 2 P (EuclideanSpace.single 1 1) ∧
      ¬ ∃ (H : EuclideanSpace ℂ (Fin 2) → ℝ) (ε : ℝ), 0 < ε ∧
        IsPlurisubharmonicOn (fun z ↦ (H z : EReal)) univ ∧ IsRealHomogeneous 2 (2 * k : ℝ) H ∧
        ∀ z, H z ≤ P z - ε * ‖z‖ ^ (2 * k) := by
  intro P
  refine ⟨isPlurisubharmonicOn_coordZeroPow k, ?_, isRealHomogeneous_iff.mpr fun t ht z ↦ by
      dsimp only [P]; rw [PiLp.smul_apply, norm_smul, Real.norm_of_nonneg ht, mul_pow,
        show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast],
    ⟨EuclideanSpace.single 0 1, by simp [P]⟩,
    isHarmonicOnComplexLine_coordZeroPow hk, not_exists_radial_psh_bump_coordZeroPow hk⟩
  rw [show P = fun z : EuclideanSpace ℂ (Fin 2) ↦ (‖z.ofLp 0‖ ^ 2) ^ k from
    funext fun _ ↦ by simp only [P, ← pow_mul]]
  exact ((contDiff_norm_sq ℝ).comp
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars ℝ).contDiff).pow k
/-- **Base Case (under standard Lean axioms) 1 for `bharaliStensones_bivariateBumping`**:
`hermitianPart stdQuadBivarPoly` (`|z₀|² + |z₁|²`) is unconditionally homogeneously PSH bumpable of
degree `2`. -/
theorem isBumpableHomogeneousPSH_stdQuadBivarPoly :
    IsBumpableHomogeneousPSH 2 1 (hermitianPart stdQuadBivarPoly) := by
  rw [show hermitianPart stdQuadBivarPoly = fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z‖ ^ (2 * 1) from
    funext fun z ↦ by rw [hermitianPart_stdQuadBivarPoly, mul_one]]
  exact isBumpableHomogeneousPSH_norm_pow_euclideanSpace 1 1 le_rfl
/-- Quartic coordinate-sum bivariate mixed polynomial `|z₀|⁴ + |z₁|⁴` on `ℂ²`. -/
noncomputable def quarticSumBivarPoly : BivarMixedPoly :=
  Finsupp.single (2, 2, 0, 0) 1 + Finsupp.single (0, 0, 2, 2) 1
/-- Explicit unfolding of `Complex.quarticSumBivarPoly`. -/
theorem quarticSumBivarPoly_def :
    quarticSumBivarPoly = Finsupp.single (2, 2, 0, 0) 1 + Finsupp.single (0, 0, 2, 2) 1 := rfl
/-- Complex evaluation of `Complex.quarticSumBivarPoly`. -/
@[simp, grind =] theorem mixedPolyEval_quarticSumBivarPoly (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval quarticSumBivarPoly z = ((‖z.ofLp 0‖ ^ 4 + ‖z.ofLp 1‖ ^ 4 : ℝ) : ℂ) := by
  rw [quarticSumBivarPoly_def, mixedPolyEval_add, mixedPolyEval_single, mixedPolyEval_single]
  have hsq (w : ℂ) : w ^ 2 * conj w ^ 2 = ((‖w‖ ^ 4 : ℝ) : ℂ) := by
    rw [show w ^ 2 * conj w ^ 2 = (w * conj w) ^ 2 by ring, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
  simp only [pow_zero, one_mul, mul_one, hsq, Complex.ofReal_add]
/-- Real Hermitian part of `Complex.quarticSumBivarPoly` equals `‖z₀‖ ^ 4 + ‖z₁‖ ^ 4`. -/
@[grind =] theorem hermitianPart_quarticSumBivarPoly (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart quarticSumBivarPoly z = ‖z.ofLp 0‖ ^ 4 + ‖z.ofLp 1‖ ^ 4 := by
  rw [hermitianPart_apply, mixedPolyEval_quarticSumBivarPoly, Complex.ofReal_re]
/-- `Complex.quarticSumBivarPoly` is pluriharmonic-free. -/
theorem isPluriharmonicFreeBivarPoly_quarticSumBivarPoly :
    IsPluriharmonicFreeBivarPoly quarticSumBivarPoly :=
  isPluriharmonicFreeBivarPoly_iff.mpr fun a ha ↦ by
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h <;>
      (have := Finsupp.support_single_subset h; simp only [Finset.mem_singleton] at this; subst this
       decide)
/-- **Base Case (under standard Lean axioms) 2 for `bharaliStensones_bivariateBumping`**:
`hermitianPart quarticSumBivarPoly` (`|z₀|⁴ + |z₁|⁴`) is pluriharmonic-free, `4`-homogeneous, PSH,
strictly positive on the unit sphere, and unconditionally homogeneously PSH bumpable. -/
theorem isBumpableHomogeneousPSH_quarticSumBivarPoly :
    IsBumpableHomogeneousPSH 2 2 (hermitianPart quarticSumBivarPoly) := by
  refine isBumpableHomogeneousPSH_of_pos_on_sphere (k := 2) (by decide)
    (continuous_hermitianPart quarticSumBivarPoly) (isRealHomogeneous_iff.mpr fun t ht z ↦ by
      rw [hermitianPart_quarticSumBivarPoly, hermitianPart_quarticSumBivarPoly, PiLp.smul_apply,
        PiLp.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg ht, mul_pow, mul_pow,
        show (2 * (2 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring)
    fun z hz ↦ ?_
  rw [hermitianPart_quarticSumBivarPoly]
  have h1 : ‖z.ofLp 0‖ ^ 2 + ‖z.ofLp 1‖ ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq z
    rw [mem_sphere_zero_iff_norm.mp hz, one_pow, Fin.sum_univ_two] at hsq; exact hsq.symm
  nlinarith [sq_nonneg (‖z.ofLp 0‖ ^ 2 - ‖z.ofLp 1‖ ^ 2),
    show ‖z.ofLp 0‖ ^ 4 + ‖z.ofLp 1‖ ^ 4 = (‖z.ofLp 0‖ ^ 2) ^ 2 + (‖z.ofLp 1‖ ^ 2) ^ 2 by ring]
/-- Degenerate coordinate-power bivariate mixed polynomial `|z₀|^{2k}` on `ℂ²`. -/
noncomputable def coordZeroPowBivarPoly (k : ℕ) : BivarMixedPoly := Finsupp.single (k, k, 0, 0) 1
/-- Explicit unfolding of `Complex.coordZeroPowBivarPoly`. -/
theorem coordZeroPowBivarPoly_def (k : ℕ) :
    coordZeroPowBivarPoly k = Finsupp.single (k, k, 0, 0) 1 := rfl
/-- Complex evaluation of `Complex.coordZeroPowBivarPoly`. -/
@[simp, grind =]
theorem mixedPolyEval_coordZeroPowBivarPoly (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval (coordZeroPowBivarPoly k) z = ((‖z.ofLp 0‖ ^ (2 * k) : ℝ) : ℂ) := by
  rw [coordZeroPowBivarPoly_def, mixedPolyEval_single]; simp only [pow_zero, one_mul, mul_one]
  rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
/-- Real Hermitian part of `Complex.coordZeroPowBivarPoly` equals `‖z₀‖ ^ (2 * k)`. -/
@[grind =] theorem hermitianPart_coordZeroPowBivarPoly (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart (coordZeroPowBivarPoly k) z = ‖z.ofLp 0‖ ^ (2 * k) := by
  rw [hermitianPart_apply, mixedPolyEval_coordZeroPowBivarPoly, Complex.ofReal_re]

/-- **Sharpness (under standard Lean axioms) Counterexample for
`bharaliStensones_bivariateBumping`**: for `1 ≤ k`,
`coordZeroPowBivarPoly k` (`|z₀|^{2k}`) is pluriharmonic-free, homogeneous of total degree `2 * k`,
has nonempty support and plurisubharmonic Hermitian part, yet admits a homogeneous holomorphic
harmonic level curve (`ζ ↦ (1, ζ)` on `{z₀ = 1}`) and fails strict homogeneous radial PSH bumping
(complementing `not_isPluriharmonicFreeBivarPoly_holoMonomial`). -/
theorem coordZeroPowBivarPoly_sharpness_counterexample {k : ℕ} (hk : 1 ≤ k) :
    IsPluriharmonicFreeBivarPoly (coordZeroPowBivarPoly k) ∧
      (∀ a ∈ (coordZeroPowBivarPoly k).support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) ∧
      (coordZeroPowBivarPoly k).support.Nonempty ∧
      IsPlurisubharmonicOn (fun z ↦ (hermitianPart (coordZeroPowBivarPoly k) z : EReal)) univ ∧
      HasHomogeneousHolomorphicHarmonicCurve (hermitianPart (coordZeroPowBivarPoly k)) ∧
      ¬ ∃ (H : EuclideanSpace ℂ (Fin 2) → ℝ) (ε : ℝ), 0 < ε ∧
        IsPlurisubharmonicOn (fun z ↦ (H z : EReal)) univ ∧ IsRealHomogeneous 2 (2 * k : ℝ) H ∧
        ∀ z, H z ≤ hermitianPart (coordZeroPowBivarPoly k) z - ε * ‖z‖ ^ (2 * k) := by
  have heq : hermitianPart (coordZeroPowBivarPoly k) = fun z ↦ ‖z.ofLp 0‖ ^ (2 * k) :=
    funext (hermitianPart_coordZeroPowBivarPoly k)
  have hsupp {a} (ha : a ∈ (coordZeroPowBivarPoly k).support) : a = (k, k, 0, 0) := by
    simpa using Finsupp.support_single_subset (coordZeroPowBivarPoly_def k ▸ ha)
  refine ⟨isPluriharmonicFreeBivarPoly_iff.mpr fun a ha ↦ by rw [hsupp ha]; dsimp only; omega,
    fun a ha ↦ by rw [hsupp ha]; dsimp only; omega,
    ⟨(k, k, 0, 0), Finsupp.mem_support_iff.mpr <| by simp [coordZeroPowBivarPoly_def]⟩,
    heq ▸ isPlurisubharmonicOn_coordZeroPow k, ?_, heq ▸ not_exists_radial_psh_bump_coordZeroPow hk⟩
  rw [heq]
  let ψ : ℂ → EuclideanSpace ℂ (Fin 2) :=
    fun ζ ↦ EuclideanSpace.single 0 1 + ζ • EuclideanSpace.single 1 1
  refine hasHomogeneousHolomorphicHarmonicCurve_iff.mpr
    ⟨1, EuclideanSpace.proj (𝕜 := ℂ) 0, univ, ψ, le_rfl,
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable, fun _ _ ↦ by simp,
      isOpen_univ, fun _ _ ↦ analyticAt_const.add (analyticAt_id.smul analyticAt_const),
      ⟨0, mem_univ 0, ?_⟩, fun _ _ ↦ by simp [ψ], ?_⟩
  · have hd := (hasDerivAt_const (0 : ℂ) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).add
      ((hasDerivAt_id (0 : ℂ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))
    change HasDerivAt ψ _ 0 at hd; rw [hd.deriv, zero_add, one_smul]
    intro h0; have h1 := congrArg (fun x ↦ x.ofLp 1) h0; simp at h1
  · rw [show ((fun zw : EuclideanSpace ℂ (Fin 2) ↦ ‖zw.ofLp 0‖ ^ (2 * k)) ∘ ψ) = fun _ ↦ 1 from
      funext fun _ ↦ by simp [ψ]]
    exact InnerProductSpace.harmonicOnNhd_const 1
end BaseCasesAndCounterexamples

/-! ### Main Bumping Theorems and Standard Corollaries -/

section MainTheoremsAndCorollaries

/-- **Bedford–Fornæss, Diederich–Fornæss, and Fornæss–Stensønes Real-Analytic Finite-Type Model
Containment and Local Bumping Theorem in Dimensions `2` and `3`** (Bedford–Fornæss 1978,
*Ann. of Math.* 107, 555–568; Diederich–Fornæss 1978, *Ann. of Math.* 107, 371–384; D'Angelo 1982,
*Ann. of Math.* 115, 615–637; Fornæss–Stensønes 2010, *Math. Ann.* 346, 869–887;
Fornæss–Stensønes 2012, *Complex Var. Elliptic Equ.* 57, 463–485). Every boundary point
`p ∈ frontier Ω` of a real-analytic pseudoconvex domain `Ω ⊆ ℂ^{m+2}` with `m ≤ 1` (`ℂ²` or `ℂ³`)
and D'Angelo `1`-type at most `2 * L` (`1 ≤ L`) satisfies `HasDFModelContainmentAt Ω p L`, and in
complex dimension `3` (`m = 1`) satisfies `HasDFBivarPolyContainmentAt Ω p L`. -/
theorem diederichFornaess_modelContainment :
  (∀ (m L : ℕ), m ≤ 1 → 1 ≤ L → ∀ (Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))) p,
      IsPseudoconvex Ω → HasRealAnalyticBoundary Ω → p ∈ frontier Ω →
      HasDAngeloOneTypeAtMost Ω p (2 * (L : ℝ)) → HasDFModelContainmentAt Ω p L) ∧
  (∀ (L : ℕ), 1 ≤ L → ∀ (Ω : Set (EuclideanSpace ℂ (Fin 3))) p,
      IsPseudoconvex Ω → HasRealAnalyticBoundary Ω → p ∈ frontier Ω →
      HasDAngeloOneTypeAtMost Ω p (2 * (L : ℝ)) → HasDFBivarPolyContainmentAt Ω p L) :=
  diederichFornaess_modelContainment_core

/-- **Noell Homogeneous Plurisubharmonic Bumping Theorem without Harmonic Complex Lines**
(Noell 1993, *Math. Z.* 213, 303–320; Bharali 2012, *Int. Math. Res. Not.* 2012, 3777–3798).
Every nonzero `C^∞` real-homogeneous plurisubharmonic function `P : ℂ^{m+1} → ℝ` of even degree
`2 * k` (`1 ≤ k`) without harmonic complex lines through `0` satisfies
`IsBumpableHomogeneousPSH (m + 1) k P`, and there exists `A₀ > 0` such that for every `A ≥ A₀`,
`normalModelDomain P 0` admits nested intermediate support bumping at `0` with support function
`z ↦ z.ofLp 0 - ((A * ‖euclideanTail z‖ ^ (2 * k) : ℝ) : ℂ)`. -/
theorem noell_homogeneousBumping {m k : ℕ} (hk : 1 ≤ k) {P : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
  (hP_psh : IsPlurisubharmonicOn (fun z' ↦ (P z' : EReal)) univ) (hP_sm : ContDiff ℝ ∞ P)
  (hP_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ) P) (hP_nz : ∃ z', P z' ≠ 0)
  (hno_harm : ∀ v, ¬ IsHarmonicOnComplexLine (m + 1) P v) :
  IsBumpableHomogeneousPSH (m + 1) k P ∧
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∃ U Ω_half Ω_star : Set (EuclideanSpace ℂ (Fin (m + 2))),
        HasIntermediateSupportBumpingAt (normalModelDomain P 0) 0 U Ω_half Ω_star
          (fun z ↦ z.ofLp 0 - ((A * ‖euclideanTail z‖ ^ (2 * k) : ℝ) : ℂ)) :=
  noell_homogeneousBumping_proof hk hP_psh hP_sm hP_hom hP_nz hno_harm

/-- **Bharali–Stensønes Bivariate Homogeneous Plurisubharmonic Polynomial Bumping Theorem**
(Bharali–Stensønes 2009, *Math. Z.* 261, 477–492). Every pluriharmonic-free bivariate mixed
polynomial `Q : BivarMixedPoly` homogeneous of even total degree `2 * k` (`1 ≤ k`) with nonempty
support whose Hermitian part `hermitianPart Q` is plurisubharmonic on `ℂ²` and admits no
homogeneous holomorphic harmonic level curve satisfies
`IsBumpableHomogeneousPSH 2 k (hermitianPart Q)`. -/
theorem bharaliStensones_bivariateBumping {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
  (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
  (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) (hQ_ne : Q.support.Nonempty)
  (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
  (hQ_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q)) :
  IsBumpableHomogeneousPSH 2 k (hermitianPart Q) :=
  bharaliStensones_bivariateBumping_proof hk hQ_pf hQ_deg hQ_ne hQ_psh hQ_nc

/-- Local model containment in dimensions `2` and `3` (`m ≤ 1`) from
`Complex.diederichFornaess_modelContainment`. -/
theorem hasDFModelContainmentAt_of_diederichFornaess {m L : ℕ} (hm : m ≤ 1) (hL : 1 ≤ L)
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {p : EuclideanSpace ℂ (Fin (m + 2))}
    (hpsc : IsPseudoconvex Ω) (hana : HasRealAnalyticBoundary Ω) (hp : p ∈ frontier Ω)
    (htype : HasDAngeloOneTypeAtMost Ω p (2 * (L : ℝ))) : HasDFModelContainmentAt Ω p L :=
  diederichFornaess_modelContainment.1 m L hm hL Ω p hpsc hana hp htype

/-- Three-dimensional (`ℂ³`) bivariate mixed-polynomial model containment from
`Complex.diederichFornaess_modelContainment`. -/
theorem hasDFBivarPolyContainmentAt_of_diederichFornaess {L : ℕ}
    (hL : 1 ≤ L) {Ω : Set (EuclideanSpace ℂ (Fin 3))} {p : EuclideanSpace ℂ (Fin 3)}
    (hpsc : IsPseudoconvex Ω) (hana : HasRealAnalyticBoundary Ω) (hp : p ∈ frontier Ω)
    (htype : HasDAngeloOneTypeAtMost Ω p (2 * (L : ℝ))) : HasDFBivarPolyContainmentAt Ω p L :=
  diederichFornaess_modelContainment.2 L hL Ω p hpsc hana hp htype

/-- Local pseudoconvex boundary bumpability in dimensions `2` and `3` (`m ≤ 1`) from
`Complex.diederichFornaess_modelContainment`. -/
theorem isLocallyBumpableAt_of_diederichFornaess {m L : ℕ} (hm : m ≤ 1)
    (hL : 1 ≤ L) {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {p : EuclideanSpace ℂ (Fin (m + 2))}
    (hpsc : IsPseudoconvex Ω) (hana : HasRealAnalyticBoundary Ω) (hp : p ∈ frontier Ω)
    (htype : HasDAngeloOneTypeAtMost Ω p (2 * (L : ℝ))) : IsLocallyBumpableAt Ω p :=
  (hasDFModelContainmentAt_of_diederichFornaess hm hL hpsc hana hp htype).isLocallyBumpableAt

/-- Every boundary point of a bounded real-analytic finite-type domain in `ℂ²` or `ℂ³` (`m ≤ 1`) is
locally pseudoconvexly bumpable. -/
theorem isLocallyBumpableAt_of_boundedFiniteType {m : ℕ} (hm : m ≤ 1) {Δ : ℝ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} (hΩ : IsBoundedRealAnalyticFiniteTypeDomain Ω Δ)
    {p : EuclideanSpace ℂ (Fin (m + 2))} (hp : p ∈ frontier Ω) : IsLocallyBumpableAt Ω p := by
  obtain ⟨L, hL_gt⟩ := exists_nat_gt (max 1 (Δ / 2))
  have hL1 : 1 ≤ L := by exact_mod_cast (lt_of_le_of_lt (le_max_left 1 (Δ / 2)) hL_gt).le
  have hΔ_le : Δ ≤ 2 * (L : ℝ) := by linarith [lt_of_le_of_lt (le_max_right 1 (Δ / 2)) hL_gt]
  exact isLocallyBumpableAt_of_diederichFornaess hm hL1 hΩ.isPseudoconvex hΩ.hasRealAnalyticBoundary
    hp ((hΩ.isDAngeloType.le_at hp).mono hΔ_le)

/-- Uniform radial PSH gap `G z' + c * ‖z'‖ ^ (2 * k) ≤ P z'` (`c > 0`) from Noell's theorem. -/
theorem exists_radial_gap_of_noell {m k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z' ↦ (P z' : EReal)) univ) (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ) P) (hP_nz : ∃ z', P z' ≠ 0)
    (hno_harm : ∀ v, ¬ IsHarmonicOnComplexLine (m + 1) P v) :
    ∃ (G : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) (c : ℝ), 0 < c ∧ Continuous G ∧
      IsRealHomogeneous (m + 1) (2 * k : ℝ) G ∧
      IsPlurisubharmonicOn (fun z' ↦ (G z' : EReal)) univ ∧
      ∀ z', G z' + c * ‖z'‖ ^ (2 * k) ≤ P z' :=
  exists_pos_radial_gap_of_isBumpableHomogeneousPSH hk hP_sm.continuous hP_hom hno_harm
    (noell_homogeneousBumping hk hP_psh hP_sm hP_hom hP_nz hno_harm).1

/-- Nested intermediate support bumping `(Ω_half, Ω_star, Φ_A)` with boundary-distance comparability
`‖Φ_A q‖ ≍ infDist q (frontier Ω_half)` extracted from `Complex.noell_homogeneousBumping`. -/
theorem exists_intermediate_bumping_of_noell {m k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z' ↦ (P z' : EReal)) univ) (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ) P) (hP_nz : ∃ z', P z' ≠ 0)
    (hno_harm : ∀ v, ¬ IsHarmonicOnComplexLine (m + 1) P v) :
    ∃ (A : ℝ) (U Ω_half Ω_star : Set (EuclideanSpace ℂ (Fin (m + 2)))), 0 < A ∧
      HasIntermediateSupportBumpingAt (normalModelDomain P 0) 0 U Ω_half Ω_star
        (fun z ↦ z.ofLp 0 - ((A * ‖euclideanTail z‖ ^ (2 * k) : ℝ) : ℂ)) ∧
      IsComparableOn (frontier (normalModelDomain P 0) ∩ U)
        (fun q ↦ ‖q.ofLp 0 - ((A * ‖euclideanTail q‖ ^ (2 * k) : ℝ) : ℂ)‖)
        (fun q ↦ infDist q (frontier Ω_half)) := by
  obtain ⟨A₀, hA₀_pos, hSup⟩ := (noell_homogeneousBumping hk hP_psh hP_sm hP_hom hP_nz hno_harm).2
  obtain ⟨U, Ω_half, Ω_star, hInt⟩ := hSup A₀ le_rfl
  exact ⟨A₀, U, Ω_half, Ω_star, hA₀_pos, hInt, hInt.isComparableOn_norm_infDist_half⟩

/-- Unbundled nested boundary-pinned pseudoconvex bumping `Ω_mid ⊆ Ω_star` for finite-sum bivariate
type-model domains from `Complex.bharaliStensones_bivariateBumping`. -/
theorem exists_nested_typeModel_bumping_of_bharaliStensones {J M : ℕ}
    (hM : 1 ≤ M) (k : Fin J → ℕ) (hk : ∀ j, 1 ≤ k j) (Q : Fin J → BivarMixedPoly)
    (hQ_pf : ∀ j, IsPluriharmonicFreeBivarPoly (Q j))
    (hQ_deg : ∀ j, ∀ a ∈ (Q j).support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k j)
    (hQ_ne : ∀ j, (Q j).support.Nonempty)
    (hQ_psh : ∀ j, IsPlurisubharmonicOn (fun z ↦ (hermitianPart (Q j) z : EReal)) univ)
    (hQ_nc : ∀ j, ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart (Q j)))
    {s : ℂ × EuclideanSpace ℂ (Fin 2) → ℝ} (hs : IsAdaptedTypeModelRemainder M s) :
    ∃ U Ω_mid Ω_star : Set (ℂ × EuclideanSpace ℂ (Fin 2)), Ω_mid ⊆ Ω_star ∧
      IsBoundaryBumpingAt (typeModelDomain (fun j ↦ hermitianPart (Q j)) M s) 0 U Ω_mid ∧
      IsBoundaryBumpingAt Ω_mid 0 U Ω_star ∧
      IsBoundaryBumpingAt (typeModelDomain (fun j ↦ hermitianPart (Q j)) M s) 0 U Ω_star :=
  exists_nested_bumping_typeModelDomain hM k hk (fun j ↦ hermitianPart (Q j))
    (fun j ↦ continuous_hermitianPart (Q j)) hQ_psh (fun j ↦ (hQ_pf j).hermitianPart_zero)
    (fun j ↦ bharaliStensones_bivariateBumping (hk j) (hQ_pf j) (hQ_deg j) (hQ_ne j)
      (hQ_psh j) (hQ_nc j)) hs
end MainTheoremsAndCorollaries
end Complex
