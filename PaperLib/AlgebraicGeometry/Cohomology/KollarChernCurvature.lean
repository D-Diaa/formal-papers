module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarHodgeMetric

/-!
# Chern Curvature Forms and Enoki's Curvature Positivity Identity

Constructs the global Chern curvature `(1, 1)`-form `Θ(L, h)` of a Hermitian holomorphic line
bundle `(L, h)` on a complex manifold `M`, proves the Chern connection anticommutator identity
`[D'_L, ∂̄_L] α = Θ(L, h) ∧ α`, establishes `d`-closedness and functoriality (`trivial`, `dual`,
`tensor`, `npow`), and proves Enoki's exact curvature decomposition and semi-positivity theorem
for `HermitianLineMetric.enokiMetric`.

## Main declarations

* `glueTypeForm`, `localCurvatureForm`, `chernCurvature`, `chernCurvature_closed`:
  glued Chern curvature `(1, 1)`-form `Θ(L, h) = ∂̄(∂ log h_i)` and Bianchi identity.
* `BundleDolbeaultForm.delBundle_delBarBundle_add_delBarBundle_delBundle`:
  Chern curvature anticommutator `(D'_L ∘ ∂̄_L + ∂̄_L ∘ D'_L) α = Θ(L, h) ∧ α`.
* `delBar_del_neg_log_sum_norm_sq`, `enokiCurvature_eq_sum_wedge`, `enokiCurvature_eval_J`,
  `enokiCurvature_semipositive`, `enokiCurvature_lower_bound`,
  `enokiCurvature_eq_zero_imp_delBundle_section_zero`: Enoki's curvature positivity theorems.
-/

@[expose] public section

noncomputable section

open TopologicalSpace Topology TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate

namespace AlgebraicGeometry.Kollar

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-! ### 1. Global gluing of compatible local `(p, q)`-forms and smooth complex helpers -/

section Gluing

private theorem typeForm_ext_open {U : Opens M} {p q : ℕ}
    {φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) p q}
    (h : ∀ (x : U) (v : Fin (p + q) → E), φ.1.1 x v = ψ.1.1 x v) : φ = ψ :=
  Subtype.ext <| Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext (h x)
private theorem typeForm_ext_open' {U : Opens M} {p q : ℕ}
    {φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) p q}
    (h : ∀ (x : U) (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x), φ.1.1 x v = ψ.1.1 x v) : φ = ψ :=
  Subtype.ext <| Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext (h x)
private theorem typeForm_ext_global {p q : ℕ}
    {φ ψ : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (h : ∀ (x : M) (v : Fin (p + q) → E), φ.1.1 x v = ψ.1.1 x v) : φ = ψ :=
  Subtype.ext <| Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext (h x)
private theorem typeForm_add_apply {U : Opens M} {p q : ℕ}
    (φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x) : (φ + ψ).1.1 x v = φ.1.1 x v + ψ.1.1 x v := rfl
private theorem typeForm_sub_apply {U : Opens M} {p q : ℕ}
    (φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x) : (φ - ψ).1.1 x v = φ.1.1 x v - ψ.1.1 x v := rfl
private theorem typeForm_neg_apply {U : Opens M} {p q : ℕ}
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x) : (-φ).1.1 x v = -(φ.1.1 x v) := rfl
private theorem typeForm_smul_apply {U : Opens M} {p q : ℕ} (c : ℂ)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x) : (c • φ).1.1 x v = c * φ.1.1 x v := rfl
private theorem typeForm_sum_apply {U : Opens M} {p q : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x) :
    (∑ a ∈ s, f a).1.1 x v = ∑ a ∈ s, (f a).1.1 x v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, typeForm_add_apply, ih]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Product of two real-smooth `ℂ`-valued functions on an open subset is real-smooth. -/
theorem contMDiff_real_mul_complex {U : Opens M} {f g : U → ℂ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x ↦ f x * g x) :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (hf.prodMk_space hg)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Natural-number power of a real-smooth `ℂ`-valued function on an open subset is real-smooth. -/
theorem contMDiff_real_pow_complex {U : Opens M} {f : U → ℂ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (n : ℕ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using contMDiff_const
  | succ k ih => simpa only [pow_succ] using contMDiff_real_mul_complex ih hf

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Complexified inverse `(Φ x : ℂ)⁻¹` of a nonvanishing smooth real function is real-smooth. -/
theorem contMDiff_real_inv_ofReal {U : Opens M} {Φ : U → ℝ}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ Φ) (hΦ0 : ∀ x, Φ x ≠ 0) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x ↦ (Φ x : ℂ)⁻¹) := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_inv] using
    Complex.ofRealCLM.contMDiff.comp (hΦ.inv₀ hΦ0)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem mfderiv_subtypeVal_apply {U : Opens M} (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) x v = v := by
  simp only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply]; rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem mfderiv_trivialTopInv_apply (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (trivialTopInv M) x v = v := by
  have hcomp : Subtype.val ∘ trivialTopInv M = (_root_.id : M → M) := rfl
  have h1 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) x
    ((contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := ∞)
      (U := (⊤ ⊓ (⊤ : Opens M) : Opens M))).mdifferentiableAt (by simp))
    ((contMDiff_trivialTopInv E M).mdifferentiableAt (by simp))
  have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : (⊤ ⊓ (⊤ : Opens M) : Opens M) → M)
      (trivialTopInv M x) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (trivialTopInv M) x) v) = v := by
    rw [← ContinuousLinearMap.comp_apply, ← h1, hcomp, mfderiv_id]; rfl
  rw [mfderiv_subtypeVal_apply] at h2; exact h2

/-- Glue a family of compatible smooth `(p, q)`-forms defined on an open cover `{U_i}` of `M`
into a single global smooth `(p, q)`-form on `M`. -/
def glueTypeForm {ι : Type*} (U : ι → Opens M) (hcover : ∀ x : M, ∃ i, x ∈ U i) (p q : ℕ)
    (η : ∀ i, (ofComplexManifold E (U i)).typeForms (F := ℂ) p q)
    (hcompat : ∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j) (v : Fin (p + q) → E),
      (η i).1.1 ⟨x, hi⟩ v = (η j).1.1 ⟨x, hj⟩ v) :
    (ofComplexManifold E M).typeForms (F := ℂ) p q :=
  let γ : RoughForm 𝓘(ℝ, E) (⊤ ⊓ (⊤ : Opens M) : Opens M) ℂ (p + q) :=
    fun x ↦ (η (Classical.choose (hcover x.1))).1.1 ⟨x.1, Classical.choose_spec (hcover x.1)⟩
  have hle : ∀ i, U i ≤ (⊤ ⊓ (⊤ : Opens M) : Opens M) := fun _ _ _ ↦ ⟨trivial, trivial⟩
  have hγ_pull : ∀ i,
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Opens.inclusion (hle i)) γ = (η i).1.1 := fun i ↦ by
    funext x; ext v; rw [mpullback_inclusion_apply]
    exact hcompat (Classical.choose (hcover x.1)) i x.1 (Classical.choose_spec (hcover x.1)) x.2 v
  have hγ_smooth : IsSmoothForm 𝓘(ℝ, E) ∞ γ :=
    IsSmoothForm.of_mpullback_inclusion (U := U) hle (fun x ↦ hcover x.1)
      (fun i ↦ by rw [hγ_pull i]; exact (η i).1.isSmoothForm)
  let γSmooth : SmoothForm 𝓘(ℝ, E) (⊤ ⊓ (⊤ : Opens M) : Opens M) ℂ (p + q) :=
    ⟨γ, hγ_smooth.mem_smoothBundleForms⟩
  have hγ_type : γSmooth.IsOfType (ofComplexManifold E (⊤ ⊓ (⊤ : Opens M) : Opens M)) p q := by
    rw [SmoothForm.isOfType_iff_forall]
    refine ⟨rfl, fun x ↦ ?_⟩
    let i := Classical.choose (hcover x.1)
    let xi : U i := ⟨x.1, Classical.choose_spec (hcover x.1)⟩
    have hloc := (((ofComplexManifold E (U i)).mem_typeForms p q _).mp (η i).2).apply xi
    have hdom := hloc.compContinuousLinearMap (f := (ContinuousLinearMap.id ℝ E :
        TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) xi))
      (K := (ofComplexManifold E (⊤ ⊓ (⊤ : Opens M) : Opens M)).toEndomorphism x) fun w ↦ by
        simp only [toEndomorphism_ofComplexManifold]; rfl
    exact hdom.compContinuousAlternatingMap (L := (ContinuousLinearMap.id ℝ ℂ :
      Bundle.Trivial (U i) ℂ xi →L[ℝ] Bundle.Trivial (⊤ ⊓ (⊤ : Opens M) : Opens M) ℂ x))
      fun _ _ ↦ rfl
  ⟨SmoothForm.mpullback (trivialTopInv M) (contMDiff_trivialTopInv E M) γSmooth,
    ((ofComplexManifold E M).mem_typeForms p q _).mpr <|
      hγ_type.mpullback (contMDiff_trivialTopInv E M) (isPseudoholomorphic_trivialTopInv E M)⟩

/-- Pointwise evaluation of `glueTypeForm` agrees with each local form on its chart. -/
theorem glueTypeForm_apply {ι : Type*} (U : ι → Opens M) (hcover : ∀ x : M, ∃ i, x ∈ U i)
    (p q : ℕ) (η : ∀ i, (ofComplexManifold E (U i)).typeForms (F := ℂ) p q)
    (hcompat : ∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j) (v : Fin (p + q) → E),
      (η i).1.1 ⟨x, hi⟩ v = (η j).1.1 ⟨x, hj⟩ v)
    (i : ι) (x : M) (hi : x ∈ U i) (v : Fin (p + q) → E) :
    (glueTypeForm U hcover p q η hcompat).1.1 x v = (η i).1.1 ⟨x, hi⟩ v := by
  let v' : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x := v
  let γ : RoughForm 𝓘(ℝ, E) (⊤ ⊓ (⊤ : Opens M) : Opens M) ℂ (p + q) :=
    fun y ↦ (η (Classical.choose (hcover y.1))).1.1 ⟨y.1, Classical.choose_spec (hcover y.1)⟩
  have h1 : (glueTypeForm U hcover p q η hcompat).1.1 x v' =
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (trivialTopInv M) γ x v' :=
    congrArg (fun (α : RoughForm 𝓘(ℝ, E) M ℂ (p + q)) ↦ α x v')
      (SmoothForm.coe_mpullback (trivialTopInv M) (contMDiff_trivialTopInv E M) _)
  have hv : (fun a ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (trivialTopInv M) x (v' a)) = v :=
    funext fun a ↦ mfderiv_trivialTopInv_apply x (v' a)
  refine h1.trans ((mpullback_apply (trivialTopInv M) γ x v').trans ?_)
  exact (congrArg (γ (trivialTopInv M x)) hv).trans
    (hcompat (Classical.choose (hcover x)) i x (Classical.choose_spec (hcover x)) hi v)

/-- Pulling `glueTypeForm` back along the inclusion `U i → M` recovers the local form `η i`. -/
theorem mpullback_subtypeVal_glueTypeForm {ι : Type*} (U : ι → Opens M)
    (hcover : ∀ x : M, ∃ i, x ∈ U i) (p q : ℕ)
    (η : ∀ i, (ofComplexManifold E (U i)).typeForms (F := ℂ) p q)
    (hcompat : ∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j) (v : Fin (p + q) → E),
      (η i).1.1 ⟨x, hi⟩ v = (η j).1.1 ⟨x, hj⟩ v) (i : ι) :
    SmoothForm.mpullback (Subtype.val : U i → M) contMDiff_subtype_val
        (glueTypeForm U hcover p q η hcompat).1 = (η i).1 := by
  apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  have hv : (fun a ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U i → M) x (v a)) = v :=
    funext fun a ↦ mfderiv_subtypeVal_apply x (v a)
  rw [hv]; exact glueTypeForm_apply U hcover p q η hcompat i x.1 x.2 v

end Gluing

/-! ### 2. Local and global Chern curvature `(1, 1)`-forms, closedness, and functoriality -/

section ChernCurvatureForm

/-- Local Chern curvature `(1, 1)`-form `∂̄(∂ log h_i)` on `W ⊓ L.cover i`. -/
def localCurvatureForm {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (i : L.ι) :
    (ofComplexManifold E (W ⊓ L.cover i : Opens M)).typeForms (F := ℂ) 1 1 :=
  (ofComplexManifold E (W ⊓ L.cover i : Opens M)).delBarType 1 0 (connectionForm h W i)

/-- Unfolding lemma for `localCurvatureForm`. -/
@[simp] theorem localCurvatureForm_def {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (i : L.ι) :
    localCurvatureForm h W i =
      (ofComplexManifold E (W ⊓ L.cover i : Opens M)).delBarType 1 0 (connectionForm h W i) := rfl

/-- `localCurvatureForm` commutes with restriction to smaller open subsets. -/
theorem localCurvatureForm_restrict {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    {V W : Opens M} (hVW : V ≤ W) (i : L.ι) :
    localCurvatureForm h V i =
      restrictTypeForm (inf_le_inf_right (L.cover i) hVW) (localCurvatureForm h W i) := by
  rw [localCurvatureForm_def, localCurvatureForm_def, ← delBar_restrictTypeForm,
    connectionForm_restrict h hVW i]

/-- Overlap invariance of the local Chern curvature `(1, 1)`-form: on `W ⊓ (U_i ∩ U_j)`,
`∂̄(∂ log h_j) = ∂̄(∂ log h_i)`. -/
theorem localCurvatureForm_compat {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (i j : L.ι) :
    let O : Opens M := W ⊓ (L.cover i ⊓ L.cover j)
    restrictTypeForm (show O ≤ W ⊓ L.cover j from fun _ hx ↦ ⟨hx.1, hx.2.2⟩)
        (localCurvatureForm h W j) =
      restrictTypeForm (show O ≤ W ⊓ L.cover i from fun _ hx ↦ ⟨hx.1, hx.2.1⟩)
        (localCurvatureForm h W i) := by
  intro O
  have hOi : O ≤ W ⊓ L.cover i := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have hOj : O ≤ W ⊓ L.cover j := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
  let g : O → ℂ := fun y ↦ L.cocycle i j y.1
  have hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ g :=
    (L.holomorphic_cocycle i j).comp (contMDiff_inclusion inf_le_right)
  have hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g := by
    simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
  have hginvC : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y : O ↦ (g y)⁻¹) :=
    hg.inv₀ fun y ↦ L.cocycle_ne_zero i j y.1 y.2.2.1 y.2.2.2
  have hginv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y : O ↦ (g y)⁻¹) := by
    simpa only [modelWithCornersSelf_restrictScalars] using hginvC.restrictScalars ℝ
  have hdelBar_dg : (ofComplexManifold E O).delBarType 1 0
      (delType 0 0 (smoothZeroTypeForm g hgR)) = 0 := Subtype.ext <| by
    rw [coe_delBarType]
    have hdbar_g : (ofComplexManifold E O).delBar (smoothZeroForm g hgR) = 0 :=
      (delBar_ofComplexManifold_eq_zero_iff (smoothZeroForm g hgR)).mpr <| by
        rw [smoothZeroForm_eval_zero]; exact hg.mdifferentiable (by simp)
    change (ofComplexManifold E O).delBar (LinearEquiv.cast (R := ℝ)
      (M := fun n ↦ SmoothForm 𝓘(ℝ, E) O ℂ n) (show 0 + 0 + 1 = 1 + 0 by rfl)
      ((ofComplexManifold E O).del (smoothZeroForm g hgR))) = 0
    rw [delBar_cast, delBar_del_ofComplexManifold, hdbar_g, map_zero, neg_zero, map_zero]
  have hzero : (ofComplexManifold E O).delBarType 1 0
      (smulSmoothTypeForm (fun y : O ↦ (g y)⁻¹) hginv
        (delType 0 0 (smoothZeroTypeForm g hgR))) = 0 :=
    typeForm_ext_open fun y v ↦ by
      rw [delBar_smulSmoothTypeForm_holomorphic _ hginvC _ y v, hdelBar_dg]; exact mul_zero _
  rw [localCurvatureForm_def, localCurvatureForm_def, ← delBar_restrictTypeForm hOj,
    ← delBar_restrictTypeForm hOi, connectionForm_compat h W i j, map_add, hzero, add_zero]

/-- Overlap compatibility of `localCurvatureForm h ⊤ i` on the global cover. -/
theorem localCurvatureForm_top_compat {L : HolomorphicLineBundle E M}
    (h : HermitianLineMetric L) (i j : L.ι) (x : M) (hi : x ∈ (⊤ ⊓ L.cover i : Opens M))
    (hj : x ∈ (⊤ ⊓ L.cover j : Opens M)) (v : Fin (1 + 1) → E) :
    (localCurvatureForm h ⊤ i).1.1 ⟨x, hi⟩ v = (localCurvatureForm h ⊤ j).1.1 ⟨x, hj⟩ v := by
  have hpt := congrArg
    (fun (η : (ofComplexManifold E (⊤ ⊓ (L.cover i ⊓ L.cover j) : Opens M)).typeForms
        (F := ℂ) 1 1) ↦ η.1.1 ⟨x, trivial, hi.2, hj.2⟩ v)
    (localCurvatureForm_compat h ⊤ i j)
  simpa only [restrictTypeForm_apply] using hpt.symm

/-- **The global Chern curvature `(1, 1)`-form `Θ(L, h)`** of a Hermitian holomorphic line bundle
`(L, h)`, locally equal to `∂̄(∂ log h_i) = -∂ ∂̄(log h_i) = ∂ ∂̄(-log h_i)` on `L.cover i`. -/
def chernCurvature {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L) :
    (ofComplexManifold E M).typeForms (F := ℂ) 1 1 :=
  glueTypeForm (fun i : L.ι ↦ (⊤ ⊓ L.cover i : Opens M))
    (fun x ↦ let ⟨i, hi⟩ := L.exists_mem_cover x; ⟨i, trivial, hi⟩) 1 1
    (fun i ↦ localCurvatureForm h ⊤ i) (localCurvatureForm_top_compat h)

/-- Pointwise evaluation of `chernCurvature h` on any open `W ⊓ L.cover i`. -/
theorem chernCurvature_apply {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (i : L.ι) (x : (W ⊓ L.cover i : Opens M)) (v : Fin (1 + 1) → E) :
    (chernCurvature h).1.1 x.1 v = (localCurvatureForm h W i).1.1 x v := by
  have h1 := glueTypeForm_apply (fun j : L.ι ↦ (⊤ ⊓ L.cover j : Opens M))
    (fun y ↦ let ⟨j, hj⟩ := L.exists_mem_cover y; ⟨j, trivial, hj⟩) 1 1
    (fun j ↦ localCurvatureForm h ⊤ j) (localCurvatureForm_top_compat h) i x.1 ⟨trivial, x.2.2⟩ v
  have h2 := congrArg
    (fun (η : (ofComplexManifold E (W ⊓ L.cover i : Opens M)).typeForms (F := ℂ) 1 1) ↦ η.1.1 x v)
    (localCurvatureForm_restrict h (le_top : W ≤ ⊤) i)
  rw [restrictTypeForm_apply] at h2
  exact h1.trans h2.symm

/-- Pulling `chernCurvature h` back to `W ⊓ L.cover i` recovers `localCurvatureForm h W i`. -/
theorem mpullback_subtypeVal_chernCurvature {L : HolomorphicLineBundle E M}
    (h : HermitianLineMetric L) (W : Opens M) (i : L.ι) :
    SmoothForm.mpullback (Subtype.val : (W ⊓ L.cover i : Opens M) → M) contMDiff_subtype_val
        (chernCurvature h).1 = (localCurvatureForm h W i).1 := by
  apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  have hv : (fun a ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (Subtype.val : (W ⊓ L.cover i : Opens M) → M) x (v a)) = v :=
    funext fun a ↦ mfderiv_subtypeVal_apply x (v a)
  rw [hv]; exact chernCurvature_apply h W i x v

private theorem smoothForm_eq_zero_of_pullback_cover {L : HolomorphicLineBundle E M} {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k)
    (hloc : ∀ i : L.ι, SmoothForm.mpullback
      (Subtype.val : (⊤ ⊓ L.cover i : Opens M) → M) contMDiff_subtype_val φ = 0) : φ = 0 := by
  apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
  obtain ⟨i, hi⟩ := L.exists_mem_cover x
  let xi : (⊤ ⊓ L.cover i : Opens M) := ⟨x, Set.mem_univ x, hi⟩
  let vxi : Fin k → TangentSpace 𝓘(ℝ, E) xi := v
  have hpt := congrArg (fun (η : SmoothForm 𝓘(ℝ, E) (⊤ ⊓ L.cover i : Opens M) ℂ k) ↦
    η.1 xi vxi) (hloc i)
  rw [SmoothForm.coe_mpullback, mpullback_apply] at hpt
  have hv : (fun a ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (Subtype.val : (⊤ ⊓ L.cover i : Opens M) → M) xi (vxi a)) = v :=
    funext fun a ↦ mfderiv_subtypeVal_apply xi (vxi a)
  rw [hv] at hpt; exact hpt

/-- The Chern curvature `(1, 1)`-form is `∂`-closed: `∂ Θ(L, h) = 0`. -/
@[simp] theorem chernCurvature_del_eq_zero {L : HolomorphicLineBundle E M}
    (h : HermitianLineMetric L) : (ofComplexManifold E M).del (chernCurvature h).1 = 0 :=
  smoothForm_eq_zero_of_pullback_cover (L := L) _ fun i ↦ by
    have hpb := (ofComplexManifold E (⊤ ⊓ L.cover i : Opens M)).mpullback_del
      (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := ∞) (U := (⊤ ⊓ L.cover i : Opens M)))
      (isPseudoholomorphic_ofComplexManifold_iff.mpr ((contMDiff_subtype_val (I := 𝓘(ℂ, E))
        (n := ∞) (U := (⊤ ⊓ L.cover i : Opens M))).mdifferentiable (by simp)))
      (chernCurvature h).1
    have hd : (ofComplexManifold E (⊤ ⊓ L.cover i : Opens M)).del (connectionForm h ⊤ i).1 = 0 :=
      del_del_ofComplexManifold (logWeightForm h ⊤ i).1
    rw [mpullback_subtypeVal_chernCurvature h ⊤ i, localCurvatureForm_def, coe_delBarType,
      eq_neg_of_add_eq_zero_left
        (del_delBar_add_delBar_del_ofComplexManifold (connectionForm h ⊤ i).1),
      hd, map_zero, neg_zero] at hpb
    exact hpb

/-- The Chern curvature `(1, 1)`-form is `∂̄`-closed: `∂̄ Θ(L, h) = 0`. -/
@[simp] theorem chernCurvature_delBar_eq_zero {L : HolomorphicLineBundle E M}
    (h : HermitianLineMetric L) : (ofComplexManifold E M).delBar (chernCurvature h).1 = 0 :=
  smoothForm_eq_zero_of_pullback_cover (L := L) _ fun i ↦ by
    have hpb := (ofComplexManifold E (⊤ ⊓ L.cover i : Opens M)).mpullback_delBar
      (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := ∞) (U := (⊤ ⊓ L.cover i : Opens M)))
      (isPseudoholomorphic_ofComplexManifold_iff.mpr ((contMDiff_subtype_val (I := 𝓘(ℂ, E))
        (n := ∞) (U := (⊤ ⊓ L.cover i : Opens M))).mdifferentiable (by simp)))
      (chernCurvature h).1
    rw [mpullback_subtypeVal_chernCurvature h ⊤ i, localCurvatureForm_def, coe_delBarType,
      delBar_delBar_ofComplexManifold] at hpb
    exact hpb

/-- **Bianchi identity**: the Chern curvature `(1, 1)`-form is `d`-closed (`d Θ(L, h) = 0`). -/
@[simp] theorem chernCurvature_closed {L : HolomorphicLineBundle E M}
    (h : HermitianLineMetric L) : mextDerivₗ 𝓘(ℝ, E) 2 (chernCurvature h).1 = 0 := by
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, chernCurvature_del_eq_zero,
    chernCurvature_delBar_eq_zero, add_zero]

/-- The Chern curvature of the trivial metric on the trivial line bundle is zero. -/
@[simp] theorem chernCurvature_trivial :
    chernCurvature (HermitianLineMetric.trivial E M) = 0 :=
  typeForm_ext_global fun x v ↦ by
    let u : (HolomorphicLineBundle.trivial E M).ι := PUnit.unit
    have hlog : logWeightForm (HermitianLineMetric.trivial E M) ⊤ u = 0 :=
      typeForm_ext_open fun y w ↦ by
        rw [logWeightForm_apply, HermitianLineMetric.trivial_weight, Real.log_one,
          Complex.ofReal_zero]; rfl
    have hloc : localCurvatureForm (HermitianLineMetric.trivial E M) ⊤ u = 0 := by
      rw [localCurvatureForm_def, connectionForm_def, hlog, map_zero, map_zero]
    rw [chernCurvature_apply (HermitianLineMetric.trivial E M) ⊤ u ⟨x, trivial, trivial⟩ v, hloc]
    rfl

/-- The Chern curvature of the dual Hermitian metric is the negation: `Θ(L⁻¹, h⁻¹) = -Θ(L, h)`. -/
@[simp] theorem chernCurvature_dual {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L) :
    chernCurvature h.dual = -chernCurvature h :=
  typeForm_ext_global fun x v ↦ by
    obtain ⟨i, hi⟩ := L.exists_mem_cover x
    let idual : L.dual.ι := i
    have hloc : localCurvatureForm h.dual ⊤ idual = -localCurvatureForm h ⊤ i := by
      rw [localCurvatureForm_def, localCurvatureForm_def,
        BundleDolbeaultForm.connectionForm_dual h ⊤ i]
      exact map_neg ((ofComplexManifold E (⊤ ⊓ L.cover i : Opens M)).delBarType 1 0) _
    change (chernCurvature h.dual).1.1 x v = -((chernCurvature h).1.1 x v)
    rw [chernCurvature_apply h.dual ⊤ idual ⟨x, trivial, hi⟩ v,
      chernCurvature_apply h ⊤ i ⟨x, trivial, hi⟩ v, hloc]; rfl

/-- Additivity of Chern curvature under tensor products:
`Θ(L₁ ⊗ L₂, h₁ ⊗ h₂) = Θ(L₁, h₁) + Θ(L₂, h₂)`. -/
@[simp] theorem chernCurvature_tensor {L₁ L₂ : HolomorphicLineBundle E M}
    (h₁ : HermitianLineMetric L₁) (h₂ : HermitianLineMetric L₂) :
    chernCurvature (h₁.tensor h₂) = chernCurvature h₁ + chernCurvature h₂ :=
  typeForm_ext_global fun x v ↦ by
    obtain ⟨i₁, hi₁⟩ := L₁.exists_mem_cover x; obtain ⟨i₂, hi₂⟩ := L₂.exists_mem_cover x
    let r : (L₁.tensor L₂).ι := (i₁, i₂)
    have h1 : ⊤ ⊓ (L₁.tensor L₂).cover r ≤ ⊤ ⊓ L₁.cover i₁ := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
    have h2 : ⊤ ⊓ (L₁.tensor L₂).cover r ≤ ⊤ ⊓ L₂.cover i₂ := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
    have hloc : localCurvatureForm (h₁.tensor h₂) ⊤ r =
        restrictTypeForm h1 (localCurvatureForm h₁ ⊤ i₁) +
          restrictTypeForm h2 (localCurvatureForm h₂ ⊤ i₂) := by
      rw [localCurvatureForm_def, BundleDolbeaultForm.connectionForm_tensor h₁ h₂ ⊤ (i₁, i₂),
        map_add, delBar_restrictTypeForm h1, delBar_restrictTypeForm h2]; rfl
    let xr : (⊤ ⊓ (L₁.tensor L₂).cover r : Opens M) := ⟨x, Set.mem_univ x, hi₁, hi₂⟩
    let v' : Fin (1 + 1) → TangentSpace 𝓘(ℝ, E) xr := v
    have hpt := congrArg (fun (η : (ofComplexManifold E (⊤ ⊓ (L₁.tensor L₂).cover r : Opens M))
      |>.typeForms (F := ℂ) 1 1) ↦ η.1.1 xr v') hloc
    change (chernCurvature (h₁.tensor h₂)).1.1 x v =
      (chernCurvature h₁).1.1 x v + (chernCurvature h₂).1.1 x v
    rw [chernCurvature_apply (h₁.tensor h₂) ⊤ r xr v, hpt, typeForm_add_apply,
      restrictTypeForm_apply, restrictTypeForm_apply,
      chernCurvature_apply h₁ ⊤ i₁ ⟨x, Set.mem_univ x, hi₁⟩ v,
      chernCurvature_apply h₂ ⊤ i₂ ⟨x, Set.mem_univ x, hi₂⟩ v]

/-- Scaling of Chern curvature under tensor powers: `Θ(L^{⊗ m}, h^{⊗ m}) = m · Θ(L, h)`. -/
@[simp] theorem chernCurvature_npow {L : HolomorphicLineBundle E M}
    (h : HermitianLineMetric L) (m : ℕ) : chernCurvature (h.npow m) = (m : ℂ) • chernCurvature h :=
  typeForm_ext_global fun x v ↦ by
    obtain ⟨i, hi⟩ := L.exists_mem_cover x; let im : (L.npow m).ι := i
    have hloc : localCurvatureForm (h.npow m) ⊤ im = (m : ℂ) • localCurvatureForm h ⊤ i := by
      rw [localCurvatureForm_def, localCurvatureForm_def,
        BundleDolbeaultForm.connectionForm_npow h m ⊤ i]
      exact map_smul ((ofComplexManifold E (⊤ ⊓ L.cover i : Opens M)).delBarType 1 0) (m : ℂ) _
    change (chernCurvature (h.npow m)).1.1 x v = (m : ℂ) * (chernCurvature h).1.1 x v
    rw [chernCurvature_apply (h.npow m) ⊤ im ⟨x, trivial, hi⟩ v,
      chernCurvature_apply h ⊤ i ⟨x, trivial, hi⟩ v, hloc]; rfl

end ChernCurvatureForm

/-! ### 3. The Chern curvature anticommutator identity `[D'_L, ∂̄_L] = Θ(L, h) ∧ ·` -/

section CurvatureIdentity

/-- Left wedge product of a `(1, 1)`-form with a `(p, q)`-form, into `(p + 1, q + 1)`-forms. -/
def wedgeOneOneLeft {U : Opens M} {p q : ℕ}
    (Ω : (ofComplexManifold E U).typeForms (F := ℂ) 1 1)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    (ofComplexManifold E U).typeForms (F := ℂ) (p + 1) (q + 1) :=
  ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
      (show (1 + 1) + (p + q) = (p + 1) + (q + 1) by omega) (wedgeC Ω.1 φ.1),
    ((ofComplexManifold E U).mem_typeForms (p + 1) (q + 1) _).mpr <| by
      have hw := ((((ofComplexManifold E U).mem_typeForms 1 1 _).mp Ω.2).wedgeWith
        mulℂ_smul_left mulℂ_smul_right (((ofComplexManifold E U).mem_typeForms p q _).mp φ.2))
      have hcomm : (1 + p) = (p + 1) ∧ (1 + q) = (q + 1) := ⟨by omega, by omega⟩
      rw [hcomm.1, hcomm.2] at hw
      exact hw.cast (show (1 + 1) + (p + q) = (p + 1) + (q + 1) by omega)⟩

/-- Pointwise evaluation of `wedgeOneOneLeft`. -/
@[simp] theorem wedgeOneOneLeft_apply {U : Opens M} {p q : ℕ}
    (Ω : (ofComplexManifold E U).typeForms (F := ℂ) 1 1)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin ((p + 1) + (q + 1)) → E) :
    (wedgeOneOneLeft Ω φ).1.1 x v =
      (wedgeC Ω.1 φ.1).1 x
        (v ∘ Fin.cast (show (1 + 1) + (p + q) = (p + 1) + (q + 1) by omega)) :=
  SmoothForm.cast_apply (show (1 + 1) + (p + q) = (p + 1) + (q + 1) by omega) (wedgeC Ω.1 φ.1) x v

private theorem wedgeOneOneLeft_apply' {U : Opens M} {p q : ℕ}
    (Ω : (ofComplexManifold E U).typeForms (F := ℂ) 1 1)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin ((p + 1) + (q + 1)) → TangentSpace 𝓘(ℝ, E) x) :
    (wedgeOneOneLeft Ω φ).1.1 x v =
      (wedgeC Ω.1 φ.1).1 x
        (v ∘ Fin.cast (show (1 + 1) + (p + q) = (p + 1) + (q + 1) by omega)) :=
  SmoothForm.cast_apply (show (1 + 1) + (p + q) = (p + 1) + (q + 1) by omega) (wedgeC Ω.1 φ.1) x v

private theorem wedgeOneZeroLeft_apply' {U : Opens M} {p q : ℕ}
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin ((p + 1) + q) → TangentSpace 𝓘(ℝ, E) x) :
    (wedgeOneZeroLeft θ φ).1.1 x v =
      (wedgeC θ.1 φ.1).1 x
        (v ∘ Fin.cast (show (1 + 0) + (p + q) = (p + 1) + q by omega)) :=
  wedgeOneZeroLeft_apply θ φ x v

/-- Restrict a global `(p, q)`-form on `M` to an open subset `U : Opens M`. -/
def restrictGlobalTypeForm {U : Opens M} {p q : ℕ}
    (Ω : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    (ofComplexManifold E U).typeForms (F := ℂ) p q :=
  ⟨SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω.1,
    ((ofComplexManifold E U).mem_typeForms p q _).mpr <|
      (((ofComplexManifold E M).mem_typeForms p q _).mp Ω.2).mpullback contMDiff_subtype_val
        (isPseudoholomorphic_ofComplexManifold_iff.mpr
          ((contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ∞)).mdifferentiable (by simp)))⟩

/-- Pointwise evaluation of `restrictGlobalTypeForm`. -/
@[simp] theorem restrictGlobalTypeForm_apply {U : Opens M} {p q : ℕ}
    (Ω : (ofComplexManifold E M).typeForms (F := ℂ) p q) (x : U) (v : Fin (p + q) → E) :
    (restrictGlobalTypeForm (U := U) Ω).1.1 x v = Ω.1.1 x.1 v := by
  let v' : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x := v
  have h1 : (restrictGlobalTypeForm (U := U) Ω).1.1 x v' =
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) Ω.1.1 x v' :=
    congrArg (fun (α : RoughForm 𝓘(ℝ, E) U ℂ (p + q)) ↦ α x v')
      (SmoothForm.coe_mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω.1)
  have hv : (fun a ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) x (v' a)) = v :=
    funext fun a ↦ mfderiv_subtypeVal_apply x (v' a)
  exact h1.trans ((mpullback_apply (Subtype.val : U → M) Ω.1.1 x v').trans
    (congrArg (Ω.1.1 x.1) hv))

namespace BundleDolbeaultForm

/-- Left wedge product of a global scalar `(1, 1)`-form `Ω` with an `L`-valued `(p, q)`-form `α`,
producing an `L`-valued `(p + 1, q + 1)`-form. -/
def wedgeCurvature {L : HolomorphicLineBundle E M}
    (Ω : (ofComplexManifold E M).typeForms (F := ℂ) 1 1) (W : Opens M) (p q : ℕ) :
    BundleDolbeaultForm L W p q →ₗ[ℂ] BundleDolbeaultForm L W (p + 1) (q + 1) where
  toFun α :=
    ⟨fun i ↦ wedgeOneOneLeft (restrictGlobalTypeForm Ω) (α.localForm i),
      fun i j x hxW hi hj v ↦ by
        rw [wedgeOneOneLeft_apply, wedgeOneOneLeft_apply, wedgeC_def, wedgeC_def,
          SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
        have h1 : ∀ (u : ℤˣ) (z : ℂ), u • z = (u : ℂ) * z := fun u z ↦ by
          rw [Units.smul_def, zsmul_eq_mul]
        have hring : ∀ (A B c u w : ℂ), A * (B * (u * (c * w))) = c * (A * (B * (u * w))) :=
          fun _ _ _ _ _ ↦ by ring
        simp only [mulℂ_apply, Complex.real_smul, h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hΩ : (restrictGlobalTypeForm (U := W ⊓ L.cover i) Ω).1.1 ⟨x, hxW, hi⟩
              (fun a ↦ (v ∘ Fin.cast (show (1 + 1) + (p + q) = (p + 1) + (q + 1) by omega))
                (σ (Fin.castAdd (p + q) a))) =
            (restrictGlobalTypeForm (U := W ⊓ L.cover j) Ω).1.1 ⟨x, hxW, hj⟩
              (fun a ↦ (v ∘ Fin.cast (show (1 + 1) + (p + q) = (p + 1) + (q + 1) by omega))
                (σ (Fin.castAdd (p + q) a))) := by
          rw [restrictGlobalTypeForm_apply, restrictGlobalTypeForm_apply]
        have hα := α.compat i j x hxW hi hj
          (fun b ↦ (v ∘ Fin.cast (show (1 + 1) + (p + q) = (p + 1) + (q + 1) by omega))
            (σ (Fin.natAdd (1 + 1) b)))
        let fac : ℂ := (((Nat.factorial (1 + 1) * Nat.factorial (p + q) : ℝ)⁻¹ : ℝ) : ℂ)
        exact (congrArg (fun z ↦ fac * (((Equiv.Perm.sign σ : ℤ) : ℂ) * z))
          (congrArg₂ (· * ·) hΩ hα)).trans (hring _ _ _ _ _)⟩
  map_add' α β := by
    ext i x v
    let v' : Fin ((p + 1) + (q + 1)) → TangentSpace 𝓘(ℝ, E) x := v
    change (wedgeOneOneLeft (restrictGlobalTypeForm Ω) (α.localForm i + β.localForm i)).1.1 x v' =
      (wedgeOneOneLeft (restrictGlobalTypeForm Ω) (α.localForm i)).1.1 x v' +
        (wedgeOneOneLeft (restrictGlobalTypeForm Ω) (β.localForm i)).1.1 x v'
    rw [wedgeOneOneLeft_apply', wedgeOneOneLeft_apply', wedgeOneOneLeft_apply',
      wedgeC_def, wedgeC_def, wedgeC_def]
    change (SmoothForm.wedgeWith mulℂ (restrictGlobalTypeForm Ω).1
      ((α.localForm i).1 + (β.localForm i).1)).1 x _ = _
    rw [map_add]; rfl
  map_smul' c α := by
    simp only [RingHom.id_apply]; ext i x v
    change (wedgeOneOneLeft (restrictGlobalTypeForm Ω) (c • α.localForm i)).1.1 x v =
      c * (wedgeOneOneLeft (restrictGlobalTypeForm Ω) (α.localForm i)).1.1 x v
    rw [wedgeOneOneLeft_apply, wedgeOneOneLeft_apply, wedgeC_def, wedgeC_def,
      SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
    simp only [mulℂ_apply]
    have hsm : ∀ (y : (W ⊓ L.cover i : Opens M)) (w : Fin (p + q) → TangentSpace 𝓘(ℝ, E) y),
        (c • α.localForm i).1.1 y w = c * (α.localForm i).1.1 y w := fun _ _ ↦ rfl
    simp only [hsm, mul_left_comm _ c]
    exact wedgeC_scale_sum (ι := Equiv.Perm (Fin ((1 + 1) + (p + q)))) _ _ _ c

/-- Local formula for `wedgeCurvature`. -/
@[simp] theorem wedgeCurvature_localForm {L : HolomorphicLineBundle E M}
    (Ω : (ofComplexManifold E M).typeForms (F := ℂ) 1 1) (W : Opens M) (p q : ℕ)
    (α : BundleDolbeaultForm L W p q) (i : L.ι) :
    (wedgeCurvature Ω W p q α).localForm i =
      wedgeOneOneLeft (restrictGlobalTypeForm Ω) (α.localForm i) := rfl

private theorem delType_delBarType_add_delBarType_delType {U : Opens M} {p q : ℕ}
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    delType p (q + 1) ((ofComplexManifold E U).delBarType p q φ) +
      (ofComplexManifold E U).delBarType (p + 1) q (delType p q φ) = 0 :=
  typeForm_ext_open' fun x v ↦ by
    let vE : Fin ((p + 1) + (q + 1)) → E := v
    have h0 : (delType p (q + 1) ((ofComplexManifold E U).delBarType p q φ)).1.1 x v =
        ((ofComplexManifold E U).del ((ofComplexManifold E U).delBar φ.1)).1 x
          (v ∘ Fin.cast (show (p + q + 1) + 1 = (p + 1) + (q + 1) by omega)) := by
      simpa only [coe_delBarType] using delType_apply p (q + 1)
        ((ofComplexManifold E U).delBarType p q φ) x vE
    have h1 : ((ofComplexManifold E U).delBarType (p + 1) q (delType p q φ)).1.1 x v =
        ((ofComplexManifold E U).delBar ((ofComplexManifold E U).del φ.1)).1 x
          (v ∘ Fin.cast (show (p + q + 1) + 1 = (p + 1) + (q + 1) by omega)) := by
      rw [coe_delBarType]
      have hdel : (delType p q φ).1 =
          LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
            (show p + q + 1 = (p + 1) + q by omega) ((ofComplexManifold E U).del φ.1) :=
        Subtype.ext <| funext fun y ↦ ContinuousAlternatingMap.ext fun w ↦ by
          let wE : Fin ((p + 1) + q) → E := w
          rw [SmoothForm.cast_apply]; exact delType_apply p q φ y wE
      rw [hdel, delBar_cast, SmoothForm.cast_apply]
    rw [typeForm_add_apply, h0, h1]
    exact congrArg (fun (η : SmoothForm 𝓘(ℝ, E) U ℂ ((p + q + 1) + 1)) ↦
      η.1 x (v ∘ Fin.cast (show (p + q + 1) + 1 = (p + 1) + (q + 1) by omega)))
      (del_delBar_add_delBar_del_ofComplexManifold φ.1)

private theorem delBarType_wedgeOneZeroLeft {U : Opens M} {p q : ℕ}
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    (ofComplexManifold E U).delBarType (p + 1) q (wedgeOneZeroLeft θ φ) =
      wedgeOneOneLeft ((ofComplexManifold E U).delBarType 1 0 θ) φ -
        wedgeOneZeroLeft θ ((ofComplexManifold E U).delBarType p q φ) :=
  typeForm_ext_open' fun x v ↦ by
    let t1 := SmoothForm.wedgeWith mulℂ ((ofComplexManifold E U).delBar θ.1) φ.1
    let t2 := SmoothForm.wedgeWith mulℂ θ.1 ((ofComplexManifold E U).delBar φ.1)
    have hleib : (ofComplexManifold E U).delBar (wedgeOneZeroLeft θ φ).1 =
        LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
          (show (1 + 0) + 1 + (p + q) = ((p + 1) + q) + 1 by omega) t1 -
        LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
          (show (1 + 0) + ((p + q) + 1) = ((p + 1) + q) + 1 by omega) t2 := by
      change (ofComplexManifold E U).delBar (LinearEquiv.cast (R := ℝ)
        (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n) _ (SmoothForm.wedgeWith mulℂ θ.1 φ.1)) = _
      rw [delBar_cast, delBar_wedgeC_of_isOfType
          (((ofComplexManifold E U).mem_typeForms 1 0 _).mp θ.2)
          (((ofComplexManifold E U).mem_typeForms p q _).mp φ.2), map_add, LinearEquiv.map_smul,
        SmoothForm.cast_cast, SmoothForm.cast_cast, pow_one, neg_one_smul, sub_eq_add_neg]
    rw [coe_delBarType, typeForm_sub_apply, hleib]
    change (LinearEquiv.cast _ t1).1 x v - (LinearEquiv.cast _ t2).1 x v = _
    rw [SmoothForm.cast_apply, SmoothForm.cast_apply,
      wedgeOneOneLeft_apply', wedgeOneZeroLeft_apply', wedgeC_def, wedgeC_def]
    congr 1
    · rw [SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]; congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg (Equiv.Perm.sign σ • ·) <|
        congrArg₂ (fun a b ↦ mulℂ a b) (by rw [coe_delBarType]) rfl
    · rw [SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]; congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg (Equiv.Perm.sign σ • ·) <|
        congrArg₂ (fun a b ↦ mulℂ a b) rfl (by rw [coe_delBarType]; congr 1)

private theorem delType_delBarType_anticomm_local {U : Opens M} {p q : ℕ}
    (θ : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) :
    (delType p (q + 1) ((ofComplexManifold E U).delBarType p q φ) +
        wedgeOneZeroLeft θ ((ofComplexManifold E U).delBarType p q φ)) +
      (ofComplexManifold E U).delBarType (p + 1) q (delType p q φ + wedgeOneZeroLeft θ φ) =
      wedgeOneOneLeft ((ofComplexManifold E U).delBarType 1 0 θ) φ := by
  rw [map_add, delBarType_wedgeOneZeroLeft θ φ]
  have h0 := delType_delBarType_add_delBarType_delType φ
  calc _ = (delType p (q + 1) ((ofComplexManifold E U).delBarType p q φ) +
          (ofComplexManifold E U).delBarType (p + 1) q (delType p q φ)) +
        wedgeOneOneLeft ((ofComplexManifold E U).delBarType 1 0 θ) φ := by abel
    _ = wedgeOneOneLeft ((ofComplexManifold E U).delBarType 1 0 θ) φ := by rw [h0, zero_add]

/-- **Chern Curvature Anticommutator Identity**:
`(D'_L ∘ ∂̄_L + ∂̄_L ∘ D'_L) α = Θ(L, h) ∧ α` for every `L`-valued `(p, q)`-form `α`. -/
theorem delBundle_delBarBundle_add_delBarBundle_delBundle
    {L : HolomorphicLineBundle E M} (h : HermitianLineMetric L)
    (W : Opens M) (p q : ℕ) (α : BundleDolbeaultForm L W p q) :
    delBundle h W p (q + 1) (delBarBundle L W p q α) +
        delBarBundle L W (p + 1) q (delBundle h W p q α) =
      wedgeCurvature (chernCurvature h) W p q α := by
  ext i x v
  have hcurv : restrictGlobalTypeForm (U := W ⊓ L.cover i) (chernCurvature h) =
      localCurvatureForm h W i := Subtype.ext (mpullback_subtypeVal_chernCurvature h W i)
  have hloc : ((delBundle h W p (q + 1) (delBarBundle L W p q α) +
      delBarBundle L W (p + 1) q (delBundle h W p q α)).localForm i) =
      (wedgeCurvature (chernCurvature h) W p q α).localForm i := by
    rw [add_localForm, delBundle_localForm, delBarBundle_localForm, delBarBundle_localForm,
      delBundle_localForm, wedgeCurvature_localForm, hcurv, localCurvatureForm_def]
    exact delType_delBarType_anticomm_local (connectionForm h W i) (α.localForm i)
  exact congrArg (fun (η : (ofComplexManifold E (W ⊓ L.cover i : Opens M)).typeForms
      (F := ℂ) (p + 1) (q + 1)) ↦ η.1.1 x v) hloc

end BundleDolbeaultForm

end CurvatureIdentity

/-! ### 4. Conjugation, `(1, 0) ∧ (0, 1)`-forms, and Enoki's curvature positivity identity -/

section EnokiCurvature

/-- Complex conjugation viewed as an `ℝ`-linear continuous map `ℂ →L[ℝ] ℂ`. -/
def conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

/-- Conjugate-linearity of `conjCLM`. -/
theorem conjCLM_smul (c v : ℂ) : conjCLM (c • v) = conj c • conjCLM v :=
  map_mul (starRingEnd ℂ) c v

/-- Complex conjugation of a smooth `(1, 0)`-form on `U`, landing in `(0, 1)`-forms. -/
def conjOneZero {U : Opens M} (α : (ofComplexManifold E U).typeForms (F := ℂ) 1 0) :
    (ofComplexManifold E U).typeForms (F := ℂ) 0 1 :=
  ⟨SmoothForm.mapCoeff conjCLM α.1, ((ofComplexManifold E U).mem_typeForms 0 1 _).mpr <|
    (((ofComplexManifold E U).mem_typeForms 1 0 _).mp α.2).mapCoeff_of_map_smul_conj conjCLM_smul⟩

/-- Pointwise evaluation of `conjOneZero`. -/
@[simp] theorem conjOneZero_apply {U : Opens M}
    (α : (ofComplexManifold E U).typeForms (F := ℂ) 1 0) (x : U) (v : Fin 1 → E) :
    (conjOneZero α).1.1 x v = conj (α.1.1 x v) := by
  let v' : Fin 1 → TangentSpace 𝓘(ℝ, E) x := v
  change (SmoothForm.mapCoeff conjCLM α.1).1 x v' = conj (α.1.1 x v)
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]; rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Smoothness of pointwise complex conjugation of a real-smooth `ℂ`-valued function. -/
theorem contMDiff_real_conj_complex {U : Opens M} {f : U → ℂ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x ↦ conj (f x)) :=
  conjCLM.contMDiff.comp hf

private theorem delType_zero_coe {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) :
    (delType 0 0 (smoothZeroTypeForm g hg)).1 = (ofComplexManifold E U).del (smoothZeroForm g hg) :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦
    let vE : Fin 1 → E := v; delType_apply 0 0 (smoothZeroTypeForm g hg) x vE

private theorem delType_zero_apply {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    (delType 0 0 (smoothZeroTypeForm g hg)).1.1 x ![v] =
      ((ofComplexManifold E U).del (smoothZeroForm g hg)).1 x ![v] :=
  congrArg (fun (η : SmoothForm 𝓘(ℝ, E) U ℂ 1) ↦ η.1 x ![v]) (delType_zero_coe g hg)

/-- `conjOneZero (∂ g) = ∂̄ (conj g)` for any smooth complex function `g`. -/
theorem conjOneZero_delType_zero {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) :
    conjOneZero (delType 0 0 (smoothZeroTypeForm g hg)) = (ofComplexManifold E U).delBarType 0 0
      (smoothZeroTypeForm (fun x ↦ conj (g x)) (contMDiff_real_conj_complex hg)) := by
  refine Subtype.ext ?_
  rw [coe_delBarType]
  change SmoothForm.mapCoeff conjCLM (delType 0 0 (smoothZeroTypeForm g hg)).1 =
    (ofComplexManifold E U).delBar
      (smoothZeroForm (fun x ↦ conj (g x)) (contMDiff_real_conj_complex hg))
  rw [delType_zero_coe, (ofComplexManifold E U).mapCoeff_del_of_map_smul_conj conjCLM_smul]
  congr 1; apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, smoothZeroForm_apply',
    smoothZeroForm_apply']; rfl

/-- Wedge product of a `(1, 0)`-form and a `(0, 1)`-form, landing in `(1, 1)`-forms. -/
def wedgeOneZeroZeroOne {U : Opens M}
    (α : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (β : (ofComplexManifold E U).typeForms (F := ℂ) 0 1) :
    (ofComplexManifold E U).typeForms (F := ℂ) 1 1 :=
  ⟨wedgeC α.1 β.1, ((ofComplexManifold E U).mem_typeForms 1 1 _).mpr <|
    (((ofComplexManifold E U).mem_typeForms 1 0 _).mp α.2).wedgeWith
      mulℂ_smul_left mulℂ_smul_right (((ofComplexManifold E U).mem_typeForms 0 1 _).mp β.2)⟩

/-- Pointwise evaluation of `wedgeOneZeroZeroOne` on a pair of tangent vectors `![v, w]`. -/
@[simp] theorem wedgeOneZeroZeroOne_apply_pair {U : Opens M}
    (α : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (β : (ofComplexManifold E U).typeForms (F := ℂ) 0 1) (x : U) (v w : E) :
    (wedgeOneZeroZeroOne α β).1.1 x ![v, w] =
      α.1.1 x ![v] * β.1.1 x ![w] - α.1.1 x ![w] * β.1.1 x ![v] := by
  let v' : TangentSpace 𝓘(ℝ, E) x := v; let w' : TangentSpace 𝓘(ℝ, E) x := w
  change (SmoothForm.wedgeWith mulℂ α.1 β.1).1 x ![v', w'] = _
  rw [SmoothForm.wedgeWith_apply_one_one]; rfl

private theorem wedgeOneZeroZeroOne_apply_pair' {U : Opens M}
    (α : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (β : (ofComplexManifold E U).typeForms (F := ℂ) 0 1) (x : U)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    (wedgeOneZeroZeroOne α β).1.1 x ![v, w] =
      α.1.1 x ![v] * β.1.1 x ![w] - α.1.1 x ![w] * β.1.1 x ![v] :=
  wedgeOneZeroZeroOne_apply_pair α β x v w
private theorem conjOneZero_apply' {U : Opens M}
    (α : (ofComplexManifold E U).typeForms (F := ℂ) 1 0) (x : U)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, E) x) : (conjOneZero α).1.1 x v = conj (α.1.1 x v) :=
  conjOneZero_apply α x v
private theorem wedgeOneZeroZeroOne_ext {U : Opens M}
    {φ ψ : (ofComplexManifold E U).typeForms (F := ℂ) 1 1}
    (h : ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, E) x), φ.1.1 x ![v, w] = ψ.1.1 x ![v, w]) : φ = ψ :=
  typeForm_ext_open' fun x u ↦ by
    have hu : u = ![u 0, u 1] := funext fun a ↦ by fin_cases a <;> rfl
    rw [hu]; exact h x (u 0) (u 1)
private theorem smulSmoothTypeForm_apply' {U : Opens M} {p q : ℕ}
    (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (φ : (ofComplexManifold E U).typeForms (F := ℂ) p q) (x : U)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x) :
    (smulSmoothTypeForm g hg φ).1.1 x v = g x * φ.1.1 x v :=
  smulSmoothTypeForm_apply g hg φ x v
private theorem smoothZeroTypeForm_apply' {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) (x : U) (v : Fin (0 + 0) → TangentSpace 𝓘(ℝ, E) x) :
    (smoothZeroTypeForm g hg).1.1 x v = g x := smoothZeroTypeForm_apply g hg x v

/-- Right smooth-function scaling in `wedgeOneZeroZeroOne`. -/
theorem wedgeOneZeroZeroOne_smul_right {U : Opens M}
    (g : U → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (α : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (β : (ofComplexManifold E U).typeForms (F := ℂ) 0 1) :
    wedgeOneZeroZeroOne α (smulSmoothTypeForm g hg β) =
      smulSmoothTypeForm g hg (wedgeOneZeroZeroOne α β) :=
  wedgeOneZeroZeroOne_ext fun x v w ↦ by
    rw [wedgeOneZeroZeroOne_apply_pair', smulSmoothTypeForm_apply', smulSmoothTypeForm_apply',
      smulSmoothTypeForm_apply', wedgeOneZeroZeroOne_apply_pair']; ring

/-- **Positivity of `i · α ∧ conj(α)`**: for any smooth `(1, 0)`-form `α`, evaluating
`i · (α ∧ conjOneZero α)` on `(v, J v)` equals `2 · ‖α(v)‖² ≥ 0`. -/
theorem I_mul_wedgeOneZeroZeroOne_conj_eval_J {U : Opens M}
    (α : (ofComplexManifold E U).typeForms (F := ℂ) 1 0) (x : U) (v : E) :
    Complex.I * (wedgeOneZeroZeroOne α (conjOneZero α)).1.1 x ![v, ofComplexManifold E U x v] =
      ((2 * ‖α.1.1 x ![v]‖ ^ 2 : ℝ) : ℂ) := by
  let v' : TangentSpace 𝓘(ℝ, E) x := v
  let Jv : TangentSpace 𝓘(ℝ, E) x := ofComplexManifold E U x v'
  have hαJ : α.1.1 x ![Jv] = Complex.I * α.1.1 x ![v'] := by
    simpa only [smul_eq_mul] using (SmoothForm.isOfType_one_zero_iff.mp
      (((ofComplexManifold E U).mem_typeForms 1 0 _).mp α.2)) x v'
  change Complex.I * (wedgeOneZeroZeroOne α (conjOneZero α)).1.1 x ![v', Jv] = _
  rw [wedgeOneZeroZeroOne_apply_pair', conjOneZero_apply', conjOneZero_apply', hαJ, map_mul,
    Complex.conj_I]
  have hnorm : α.1.1 x ![v'] * conj (α.1.1 x ![v']) = ((‖α.1.1 x ![v']‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc Complex.I * (α.1.1 x ![v'] * (-Complex.I * conj (α.1.1 x ![v'])) -
          Complex.I * α.1.1 x ![v'] * conj (α.1.1 x ![v']))
      = (-2 * (Complex.I * Complex.I)) * (α.1.1 x ![v'] * conj (α.1.1 x ![v'])) := by ring
    _ = 2 * ((‖α.1.1 x ![v']‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I, hnorm]; ring
    _ = ((2 * ‖α.1.1 x ![v]‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl

private theorem delType_conj_holomorphic_zero {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ g) (hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) :
    delType 0 0 (smoothZeroTypeForm (fun x ↦ conj (g x))
      (contMDiff_real_conj_complex hgR)) = 0 := by
  refine Subtype.ext ?_
  have hmap : smoothZeroForm (fun x : U ↦ conj (g x)) (contMDiff_real_conj_complex hgR) =
      SmoothForm.mapCoeff conjCLM (smoothZeroForm g hgR) := by
    apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, smoothZeroForm_apply',
      smoothZeroForm_apply']; rfl
  rw [delType_zero_coe, hmap,
    ← (ofComplexManifold E U).mapCoeff_delBar_of_map_smul_conj conjCLM_smul]
  have hdbar : (ofComplexManifold E U).delBar (smoothZeroForm g hgR) = 0 :=
    (delBar_ofComplexManifold_eq_zero_iff _).mpr <| by
      rw [smoothZeroForm_eval_zero]; exact hg.mdifferentiable (by simp)
  rw [hdbar, map_zero]; rfl

private theorem delType_norm_sq_holomorphic {U : Opens M} (g : U → ℂ)
    (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ g)
    (hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (hsq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ ((‖g x‖ ^ 2 : ℝ) : ℂ))) :
    delType 0 0 (smoothZeroTypeForm (fun x : U ↦ ((‖g x‖ ^ 2 : ℝ) : ℂ)) hsq) =
      smulSmoothTypeForm (fun x : U ↦ conj (g x)) (contMDiff_real_conj_complex hgR)
        (delType 0 0 (smoothZeroTypeForm g hgR)) := by
  have heq : smoothZeroTypeForm (fun x : U ↦ ((‖g x‖ ^ 2 : ℝ) : ℂ)) hsq =
      smulSmoothTypeForm (fun x : U ↦ conj (g x)) (contMDiff_real_conj_complex hgR)
        (smoothZeroTypeForm g hgR) :=
    typeForm_ext_open fun x v ↦ by
      rw [smoothZeroTypeForm_apply, smulSmoothTypeForm_apply, smoothZeroTypeForm_apply,
        Complex.conj_mul', Complex.ofReal_pow]
  rw [heq, delType_smulSmoothTypeForm, delType_conj_holomorphic_zero g hg hgR]
  have hz : wedgeOneZeroLeft (0 : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
      (smoothZeroTypeForm g hgR) = 0 :=
    typeForm_ext_open fun x v ↦ by
      rw [wedgeOneZeroLeft_apply, wedgeC_def]
      change (SmoothForm.wedgeWith mulℂ (0 : SmoothForm 𝓘(ℝ, E) U ℂ 1) _).1 x _ = _
      rw [map_zero, LinearMap.zero_apply]; rfl
  rw [hz]; exact zero_add _

private theorem delBarType_smulSmoothTypeForm_one_zero {U : Opens M}
    (f : U → ℂ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    (α : (ofComplexManifold E U).typeForms (F := ℂ) 1 0) :
    (ofComplexManifold E U).delBarType 1 0 (smulSmoothTypeForm f hf α) =
      -wedgeOneZeroZeroOne α ((ofComplexManifold E U).delBarType 0 0 (smoothZeroTypeForm f hf)) +
        smulSmoothTypeForm f hf ((ofComplexManifold E U).delBarType 1 0 α) := by
  let f0 : SmoothForm 𝓘(ℝ, E) U ℂ 0 := smoothZeroForm f hf
  have hswap : (smulSmoothTypeForm f hf α).1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (Nat.zero_add 1) (SmoothForm.wedgeWith mulℂ f0 α.1) := by
    apply Subtype.ext; funext x; apply ContinuousAlternatingMap.ext; intro v
    rw [SmoothForm.cast_apply, SmoothForm.wedgeWith_comm mulℂ (fun a b ↦ mul_comm a b) f0 α.1,
      zero_mul, pow_zero, one_smul, SmoothForm.wedgeWith_apply_zero_right]
    simp only [mulℂ_apply, f0, smoothZeroForm_apply', mul_comm]
    exact smulSmoothTypeForm_apply' f hf α x v
  refine wedgeOneZeroZeroOne_ext fun x v w ↦ ?_
  let t1 := SmoothForm.wedgeWith mulℂ ((ofComplexManifold E U).delBar f0) α.1
  let t2 := SmoothForm.wedgeWith mulℂ f0 ((ofComplexManifold E U).delBar α.1)
  have hdbar_eq : (ofComplexManifold E U).delBar (smulSmoothTypeForm f hf α).1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (show 0 + 1 + 1 = 1 + 1 by rfl) t1 +
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) U ℂ n)
        (show 0 + (1 + 1) = 1 + 1 by rfl) t2 := by
    rw [hswap, delBar_cast,
      delBar_wedgeC_of_isOfType (SmoothForm.isOfType_zero_zero f0 _)
        (((ofComplexManifold E U).mem_typeForms 1 0 _).mp α.2),
      pow_zero, one_smul, map_add, SmoothForm.cast_cast, SmoothForm.cast_cast]
  rw [coe_delBarType, hdbar_eq, typeForm_add_apply, typeForm_neg_apply,
    wedgeOneZeroZeroOne_apply_pair', smulSmoothTypeForm_apply']
  change (LinearEquiv.cast _ t1).1 x ![v, w] + (LinearEquiv.cast _ t2).1 x ![v, w] = _
  rw [SmoothForm.cast_apply, SmoothForm.cast_apply]
  have hf0 : (smoothZeroTypeForm f hf).1 = f0 := rfl
  congr 1
  · change t1.1 x ![v, w] = _
    rw [SmoothForm.wedgeWith_apply_one_one]; simp only [mulℂ_apply, coe_delBarType, hf0]; ring
  · change t2.1 x ![v, w] = _
    rw [SmoothForm.wedgeWith_comm mulℂ (fun a b ↦ mul_comm a b) f0, zero_mul, pow_zero,
      one_smul, SmoothForm.wedgeWith_apply_zero_right]
    simp only [mulℂ_apply, f0, smoothZeroForm_apply', coe_delBarType, mul_comm]; rfl

private theorem delBar_ofReal_neg_inv {U : Opens M} (Φ : U → ℝ)
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ Φ) (hΦpos : ∀ x : U, 0 < Φ x)
    (hnegInv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ -((Φ x : ℂ)⁻¹)))
    (hinvSq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ ((Φ x : ℂ) ^ 2)⁻¹))
    (hΦC : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ (Φ x : ℂ))) :
    (ofComplexManifold E U).delBarType 0 0
        (smoothZeroTypeForm (fun x : U ↦ -((Φ x : ℂ)⁻¹)) hnegInv) =
      smulSmoothTypeForm (fun x : U ↦ ((Φ x : ℂ) ^ 2)⁻¹) hinvSq
        (conjOneZero (delType 0 0 (smoothZeroTypeForm (fun x : U ↦ (Φ x : ℂ)) hΦC))) := by
  have hconj_eq : conjOneZero (delType 0 0 (smoothZeroTypeForm (fun x : U ↦ (Φ x : ℂ)) hΦC)) =
      (ofComplexManifold E U).delBarType 0 0 (smoothZeroTypeForm (fun x : U ↦ (Φ x : ℂ)) hΦC) := by
    rw [conjOneZero_delType_zero]; congr 1
    exact typeForm_ext_open fun y w ↦ by
      rw [smoothZeroTypeForm_apply, smoothZeroTypeForm_apply, Complex.conj_ofReal]
  rw [hconj_eq]
  refine typeForm_ext_open' fun x v ↦ ?_
  have hv : v = ![v 0] := funext fun a ↦ by fin_cases a; rfl
  have hfn1 : (fun y : U ↦ (smoothZeroTypeForm (fun z : U ↦ -((Φ z : ℂ)⁻¹)) hnegInv).1.1 y 0) =
      fun y ↦ -((Φ y : ℂ)⁻¹) := funext fun y ↦ smoothZeroTypeForm_apply _ hnegInv y 0
  have hfn2 : (fun y : U ↦ (smoothZeroTypeForm (fun z : U ↦ (Φ z : ℂ)) hΦC).1.1 y 0) =
      fun y ↦ (Φ y : ℂ) := funext fun y ↦ smoothZeroTypeForm_apply _ hΦC y 0
  rw [hv, coe_delBarType, smulSmoothTypeForm_apply', coe_delBarType, delBar_apply_apply,
    delBar_apply_apply, hfn1, hfn2]
  have hd_Φ : ∀ w : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y : U ↦ -((Φ y : ℂ)⁻¹)) x w =
        ((Φ x : ℂ) ^ 2)⁻¹ * mvfderiv 𝓘(ℝ, E) (fun y : U ↦ (Φ y : ℂ)) x w := fun w ↦ by
    have heq1 : (fun y : U ↦ -((Φ y : ℂ)⁻¹)) = Complex.ofRealCLM ∘ (fun y : U ↦ -(Φ y)⁻¹) :=
      funext fun y ↦ by simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg,
        Complex.ofReal_inv]
    have h1 := Complex.ofRealCLM.mvfderiv_comp_apply
      ((((hΦ.inv₀ fun y ↦ (hΦpos y).ne').neg) x).mdifferentiableAt (by simp)) w
    have h2 := Complex.ofRealCLM.mvfderiv_comp_apply ((hΦ x).mdifferentiableAt (by simp)) w
    let negInvR : ℝ → ℝ := -(fun t : ℝ ↦ t⁻¹)
    have hd0 : HasDerivAt negInvR ((Φ x ^ 2)⁻¹) (Φ x) := by
      have h0 := (hasDerivAt_inv (hΦpos x).ne').neg
      rw [_root_.neg_neg] at h0; exact h0
    have hd := hd0.hasFDerivAt
    have hc := mvfderiv_comp_apply_of_differentiableAt hd.differentiableAt
      ((hΦ x).mdifferentiableAt (by simp)) w
    rw [Function.comp_def, hd.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm] at hc
    rw [heq1]
    change mvfderiv 𝓘(ℝ, E) (Complex.ofRealCLM ∘ fun y : U ↦ -(Φ y)⁻¹) x w =
      ((Φ x : ℂ) ^ 2)⁻¹ * mvfderiv 𝓘(ℝ, E) (Complex.ofRealCLM ∘ Φ) x w
    rw [h1, h2]
    change Complex.ofRealCLM (mvfderiv 𝓘(ℝ, E) (fun y : U ↦ negInvR (Φ y)) x w) = _
    rw [hc, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_pow]
  simp only [smul_eq_mul, hd_Φ]; ring

private theorem rankOne_sum_algebra {ι : Type*} [Fintype ι] (p Dv Dw : ℂ) (hp : p ≠ 0)
    (g av aw : ι → ℂ) (hPhi : p = ∑ a : ι, g a * conj (g a))
    (hDv : ∑ a : ι, conj (g a) * av a = Dv) (hDw : ∑ a : ι, conj (g a) * aw a = Dw) :
    -(((p ^ 2)⁻¹) * (Dv * conj Dw - Dw * conj Dv)) +
        -(p⁻¹) * -(∑ a : ι, (av a * conj (aw a) - aw a * conj (av a))) =
      p⁻¹ * ∑ a : ι,
        ((av a - p⁻¹ * g a * Dv) * (conj (aw a) - p⁻¹ * conj (g a) * conj Dw) -
          (aw a - p⁻¹ * g a * Dw) * (conj (av a) - p⁻¹ * conj (g a) * conj Dv)) := by
  have hcDv : ∑ a : ι, g a * conj (av a) = conj Dv := by
    rw [← hDv, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, starRingEnd_self_apply]
  have hcDw : ∑ a : ι, g a * conj (aw a) = conj Dw := by
    rw [← hDw, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, starRingEnd_self_apply]
  have hterm : ∀ a : ι,
      (av a - p⁻¹ * g a * Dv) * (conj (aw a) - p⁻¹ * conj (g a) * conj Dw) -
        (aw a - p⁻¹ * g a * Dw) * (conj (av a) - p⁻¹ * conj (g a) * conj Dv) =
      (av a * conj (aw a) - aw a * conj (av a)) - p⁻¹ * (conj (g a) * av a) * conj Dw -
        p⁻¹ * (g a * conj (aw a)) * Dv + p⁻¹ * (conj (g a) * aw a) * conj Dv +
        p⁻¹ * (g a * conj (av a)) * Dw +
        (p⁻¹ * p⁻¹) * (g a * conj (g a)) * (Dv * conj Dw - Dw * conj Dv) := fun a ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hDv, hDw, hcDv, hcDw, ← hPhi]; field_simp [hp]; ring

private theorem delType_neg_log_ofReal {U : Opens M} (Φ : U → ℝ)
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ Φ) (hΦpos : ∀ x : U, 0 < Φ x)
    (hΦC : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ (Φ x : ℂ)))
    (hlogC : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ -(Real.log (Φ x) : ℂ)))
    (hnegInv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ -((Φ x : ℂ)⁻¹))) :
    delType 0 0 (smoothZeroTypeForm (fun x : U ↦ -(Real.log (Φ x) : ℂ)) hlogC) =
      smulSmoothTypeForm (fun x : U ↦ -((Φ x : ℂ)⁻¹)) hnegInv
        (delType 0 0 (smoothZeroTypeForm (fun x : U ↦ (Φ x : ℂ)) hΦC)) := by
  have hlogPos : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y : U ↦ (Real.log (Φ y) : ℂ)) :=
    Complex.ofRealCLM.contMDiff.comp (hΦ.log fun y ↦ (hΦpos y).ne')
  have hneg_zero : smoothZeroTypeForm (fun y : U ↦ -(Real.log (Φ y) : ℂ)) hlogC =
      -smoothZeroTypeForm (fun y : U ↦ (Real.log (Φ y) : ℂ)) hlogPos :=
    typeForm_ext_open' fun y w ↦ by
      rw [smoothZeroTypeForm_apply', typeForm_neg_apply, smoothZeroTypeForm_apply']
  rw [hneg_zero, map_neg]
  refine typeForm_ext_open' fun x v ↦ ?_
  have hv : v = ![v 0] := funext fun a ↦ by fin_cases a; rfl
  rw [hv, typeForm_neg_apply, smulSmoothTypeForm_apply', delType_zero_apply, delType_zero_apply,
    del_ofReal_log_apply Φ hΦ hΦpos x (v 0)]; ring

private theorem delType_sum_norm_sq {U : Opens M} {ι : Type*} [Fintype ι]
    (g : ι → U → ℂ) (hg : ∀ a, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g a))
    (hgR : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (g a))
    (hΦC : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun x : U ↦ ((∑ a : ι, ‖g a x‖ ^ 2 : ℝ) : ℂ))) :
    delType 0 0 (smoothZeroTypeForm (fun x : U ↦ ((∑ a : ι, ‖g a x‖ ^ 2 : ℝ) : ℂ)) hΦC) =
      ∑ a : ι, smulSmoothTypeForm (fun x : U ↦ conj (g a x)) (contMDiff_real_conj_complex (hgR a))
        (delType 0 0 (smoothZeroTypeForm (g a) (hgR a))) := by
  have hsq : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ ((‖g a x‖ ^ 2 : ℝ) : ℂ)) := fun a ↦
    Complex.ofRealCLM.contMDiff.comp ((contDiff_norm_sq ℝ (E := ℂ)).contMDiff.comp (hgR a))
  have hΦ_sum : smoothZeroTypeForm (fun x : U ↦ ((∑ a : ι, ‖g a x‖ ^ 2 : ℝ) : ℂ)) hΦC =
      ∑ a : ι, smoothZeroTypeForm (fun x : U ↦ ((‖g a x‖ ^ 2 : ℝ) : ℂ)) (hsq a) :=
    typeForm_ext_open' fun x v ↦ by
      rw [smoothZeroTypeForm_apply', typeForm_sum_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (smoothZeroTypeForm_apply' _ (hsq a) x v).symm
  rw [hΦ_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ delType_norm_sq_holomorphic (g a) (hg a) (hgR a) (hsq a)

private theorem delBarType_delType_sum_norm_sq {U : Opens M} {ι : Type*} [Fintype ι]
    (g : ι → U → ℂ) (hg : ∀ a, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g a))
    (hgR : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (g a))
    (hΦC : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun x : U ↦ ((∑ a : ι, ‖g a x‖ ^ 2 : ℝ) : ℂ))) :
    (ofComplexManifold E U).delBarType 1 0
        (delType 0 0 (smoothZeroTypeForm (fun x : U ↦ ((∑ a : ι, ‖g a x‖ ^ 2 : ℝ) : ℂ)) hΦC)) =
      -∑ a : ι, wedgeOneZeroZeroOne (delType 0 0 (smoothZeroTypeForm (g a) (hgR a)))
        (conjOneZero (delType 0 0 (smoothZeroTypeForm (g a) (hgR a)))) := by
  have hdbar_dg : ∀ a : ι,
      (ofComplexManifold E U).delBarType 1 0 (delType 0 0 (smoothZeroTypeForm (g a) (hgR a))) = 0 :=
    fun a ↦ Subtype.ext <| by
      rw [coe_delBarType, delType_zero_coe, delBar_del_ofComplexManifold]
      have hdbar : (ofComplexManifold E U).delBar (smoothZeroForm (g a) (hgR a)) = 0 :=
        (delBar_ofComplexManifold_eq_zero_iff _).mpr <| by
          rw [smoothZeroForm_eval_zero]; exact (hg a).mdifferentiable (by simp)
      rw [hdbar, map_zero, neg_zero]; rfl
  rw [delType_sum_norm_sq g hg hgR hΦC, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [delBarType_smulSmoothTypeForm_one_zero, hdbar_dg a,
    show smulSmoothTypeForm (fun x : U ↦ conj (g a x)) (contMDiff_real_conj_complex (hgR a))
      (0 : (ofComplexManifold E U).typeForms (F := ℂ) 1 1) = 0 from
        typeForm_ext_open fun y w ↦ by rw [smulSmoothTypeForm_apply]; exact mul_zero _,
    add_zero, ← conjOneZero_delType_zero (g a) (hgR a)]

private theorem delBar_del_neg_log_pointwise {U : Opens M} {ι : Type*} [Fintype ι]
    (g : ι → U → ℂ) (Φ : U → ℝ) (hΦpos : ∀ x : U, 0 < Φ x)
    (hPhi_def : ∀ x : U, Φ x = ∑ a : ι, ‖g a x‖ ^ 2)
    (hΦinv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ (Φ x : ℂ)⁻¹))
    (hnegInv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ -((Φ x : ℂ)⁻¹)))
    (hinvSq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ ((Φ x : ℂ) ^ 2)⁻¹))
    (hprod : ∀ a : ι, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ (Φ x : ℂ)⁻¹ * g a x))
    (dPhi : (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (dg : ι → (ofComplexManifold E U).typeForms (F := ℂ) 1 0)
    (hdPhi : ∀ (x : U) (u : TangentSpace 𝓘(ℝ, E) x),
      dPhi.1.1 x ![u] = ∑ a : ι, conj (g a x) * (dg a).1.1 x ![u]) :
    -wedgeOneZeroZeroOne dPhi
        (smulSmoothTypeForm (fun x : U ↦ ((Φ x : ℂ) ^ 2)⁻¹) hinvSq (conjOneZero dPhi)) +
      smulSmoothTypeForm (fun x : U ↦ -((Φ x : ℂ)⁻¹)) hnegInv
        (-∑ a : ι, wedgeOneZeroZeroOne (dg a) (conjOneZero (dg a))) =
    smulSmoothTypeForm (fun x : U ↦ (Φ x : ℂ)⁻¹) hΦinv
      (∑ a : ι, wedgeOneZeroZeroOne
        (dg a - smulSmoothTypeForm (fun x : U ↦ (Φ x : ℂ)⁻¹ * g a x) (hprod a) dPhi)
        (conjOneZero
          (dg a - smulSmoothTypeForm (fun x : U ↦ (Φ x : ℂ)⁻¹ * g a x) (hprod a) dPhi))) :=
  wedgeOneZeroZeroOne_ext fun x v w ↦ by
    have hPhi_eq : (Φ x : ℂ) = ∑ a : ι, g a x * conj (g a x) := by
      rw [hPhi_def x, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [typeForm_add_apply, typeForm_neg_apply, wedgeOneZeroZeroOne_smul_right,
      smulSmoothTypeForm_apply', smulSmoothTypeForm_apply', typeForm_neg_apply,
      typeForm_sum_apply, smulSmoothTypeForm_apply', typeForm_sum_apply,
      wedgeOneZeroZeroOne_apply_pair', conjOneZero_apply', conjOneZero_apply']
    have hL : ∑ a : ι, (wedgeOneZeroZeroOne (dg a) (conjOneZero (dg a))).1.1 x ![v, w] =
        ∑ a : ι, ((dg a).1.1 x ![v] * conj ((dg a).1.1 x ![w]) -
          (dg a).1.1 x ![w] * conj ((dg a).1.1 x ![v])) :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [wedgeOneZeroZeroOne_apply_pair', conjOneZero_apply', conjOneZero_apply']
    have hR : ∑ a : ι, (wedgeOneZeroZeroOne
          (dg a - smulSmoothTypeForm (fun y : U ↦ (Φ y : ℂ)⁻¹ * g a y) (hprod a) dPhi)
          (conjOneZero (dg a - smulSmoothTypeForm (fun y : U ↦ (Φ y : ℂ)⁻¹ * g a y) (hprod a)
            dPhi))).1.1 x ![v, w] =
        ∑ a : ι, (((dg a).1.1 x ![v] - (Φ x : ℂ)⁻¹ * g a x * dPhi.1.1 x ![v]) *
            (conj ((dg a).1.1 x ![w]) - (Φ x : ℂ)⁻¹ * conj (g a x) * conj (dPhi.1.1 x ![w])) -
          ((dg a).1.1 x ![w] - (Φ x : ℂ)⁻¹ * g a x * dPhi.1.1 x ![w]) *
            (conj ((dg a).1.1 x ![v]) - (Φ x : ℂ)⁻¹ * conj (g a x) * conj (dPhi.1.1 x ![v]))) :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [wedgeOneZeroZeroOne_apply_pair', conjOneZero_apply', conjOneZero_apply',
          typeForm_sub_apply, typeForm_sub_apply, smulSmoothTypeForm_apply',
          smulSmoothTypeForm_apply']
        simp only [map_sub, map_mul, map_inv₀, Complex.conj_ofReal]
    rw [hL, hR]
    exact rankOne_sum_algebra (Φ x : ℂ) (dPhi.1.1 x ![v]) (dPhi.1.1 x ![w])
      (Complex.ofReal_ne_zero.mpr (hΦpos x).ne') (fun a ↦ g a x)
      (fun a ↦ (dg a).1.1 x ![v]) (fun a ↦ (dg a).1.1 x ![w])
      hPhi_eq (hdPhi x v).symm (hdPhi x w).symm

/-- **Plurisubharmonic rank-1 sum identity** for `Φ = ∑_a ‖g_a‖²` of holomorphic functions:
`∂̄(∂(-log Φ)) = Φ⁻¹ · ∑_a η_a ∧ conj(η_a)`, where `η_a = ∂ g_a - Φ⁻¹ g_a ∂ Φ`. -/
theorem delBar_del_neg_log_sum_norm_sq {U : Opens M} {ι : Type*} [Fintype ι]
    (g : ι → U → ℂ) (hg : ∀ a, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g a))
    (hΦpos : ∀ x : U, 0 < ∑ a : ι, ‖g a x‖ ^ 2) :
    let Φ : U → ℝ := fun x ↦ ∑ a : ι, ‖g a x‖ ^ 2
    have hgR : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (g a) := fun a ↦ by
      simpa only [modelWithCornersSelf_restrictScalars] using (hg a).restrictScalars ℝ
    have hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ Φ :=
      ContMDiff.sum fun a _ ↦ (contDiff_norm_sq ℝ (E := ℂ)).contMDiff.comp (hgR a)
    have hΦC : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ (Φ x : ℂ)) :=
      Complex.ofRealCLM.contMDiff.comp hΦ
    have hlogC : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ -(Real.log (Φ x) : ℂ)) :=
      (Complex.ofRealCLM.contMDiff.comp (hΦ.log fun x ↦ (hΦpos x).ne')).neg
    have hΦinv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ (Φ x : ℂ)⁻¹) :=
      contMDiff_real_inv_ofReal hΦ fun x ↦ (hΦpos x).ne'
    let dPhi := delType 0 0 (smoothZeroTypeForm (fun x : U ↦ (Φ x : ℂ)) hΦC)
    let η : ι → (ofComplexManifold E U).typeForms (F := ℂ) 1 0 := fun a ↦
      delType 0 0 (smoothZeroTypeForm (g a) (hgR a)) -
        smulSmoothTypeForm (fun x : U ↦ (Φ x : ℂ)⁻¹ * g a x)
          (contMDiff_real_mul_complex hΦinv (hgR a)) dPhi
    (ofComplexManifold E U).delBarType 1 0
        (delType 0 0 (smoothZeroTypeForm (fun x : U ↦ -(Real.log (Φ x) : ℂ)) hlogC)) =
      smulSmoothTypeForm (fun x : U ↦ (Φ x : ℂ)⁻¹) hΦinv
        (∑ a : ι, wedgeOneZeroZeroOne (η a) (conjOneZero (η a))) := by
  intro Φ hgR hΦ hΦC hlogC hΦinv dPhi η
  have hnegInv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ -((Φ x : ℂ)⁻¹)) := hΦinv.neg
  have hinvSq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ ((Φ x : ℂ) ^ 2)⁻¹) := by
    simpa only [Complex.ofReal_pow] using
      contMDiff_real_inv_ofReal (hΦ.pow 2) fun x ↦ pow_ne_zero 2 (hΦpos x).ne'
  rw [delType_neg_log_ofReal Φ hΦ hΦpos hΦC hlogC hnegInv, delBarType_smulSmoothTypeForm_one_zero,
    delBar_ofReal_neg_inv Φ hΦ hΦpos hnegInv hinvSq hΦC,
    delBarType_delType_sum_norm_sq g hg hgR hΦC]
  exact delBar_del_neg_log_pointwise g Φ hΦpos (fun _ ↦ rfl) hΦinv hnegInv hinvSq
    (fun a ↦ contMDiff_real_mul_complex hΦinv (hgR a)) dPhi
    (fun a ↦ delType 0 0 (smoothZeroTypeForm (g a) (hgR a))) fun x u ↦ by
      have h1 := congrArg (fun (α : (ofComplexManifold E U).typeForms (F := ℂ) (0 + 1) 0) ↦
        α.1.1 x ![u]) (delType_sum_norm_sq g hg hgR hΦC)
      refine h1.trans ((typeForm_sum_apply (p := 0 + 1) (q := 0) _ _ x ![u]).trans ?_)
      exact Finset.sum_congr rfl fun a _ ↦
        smulSmoothTypeForm_apply' (p := 0 + 1) (q := 0) _ _ _ x ![u]

private theorem delType_pow_holomorphic {U : Opens M} (g : U → ℂ)
    (hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) (n : ℕ) :
    delType 0 0 (smoothZeroTypeForm (fun x : U ↦ g x ^ (n + 1))
        (contMDiff_real_pow_complex hgR (n + 1))) =
      smulSmoothTypeForm (fun x : U ↦ ((n + 1 : ℕ) : ℂ) * g x ^ n)
        (contMDiff_real_mul_complex contMDiff_const (contMDiff_real_pow_complex hgR n))
        (delType 0 0 (smoothZeroTypeForm g hgR)) := by
  induction n with
  | zero =>
    refine typeForm_ext_open fun x v ↦ ?_
    have heq : smoothZeroTypeForm (fun y : U ↦ g y ^ 1) (contMDiff_real_pow_complex hgR 1) =
        smoothZeroTypeForm g hgR :=
      typeForm_ext_open fun y w ↦ by
        rw [smoothZeroTypeForm_apply, smoothZeroTypeForm_apply, pow_one]
    rw [heq, smulSmoothTypeForm_apply]; simp
  | succ k ih =>
    have hmul : smoothZeroTypeForm (fun y : U ↦ g y ^ (k + 2))
          (contMDiff_real_pow_complex hgR (k + 2)) =
        smulSmoothTypeForm g hgR (smoothZeroTypeForm (fun y : U ↦ g y ^ (k + 1))
          (contMDiff_real_pow_complex hgR (k + 1))) :=
      typeForm_ext_open fun y w ↦ by
        rw [smoothZeroTypeForm_apply, smulSmoothTypeForm_apply, smoothZeroTypeForm_apply, pow_succ']
    rw [hmul, delType_smulSmoothTypeForm, ih]
    refine typeForm_ext_open' fun x v ↦ ?_
    have hv : v = ![v 0] := funext fun a ↦ by fin_cases a; rfl
    rw [hv, typeForm_add_apply, smulSmoothTypeForm_apply', smulSmoothTypeForm_apply',
      smulSmoothTypeForm_apply', wedgeOneZeroLeft_apply', wedgeC_def]
    change (SmoothForm.wedgeWith mulℂ (delType 0 0 (smoothZeroTypeForm g hgR)).1
        (smoothZeroForm (fun y : U ↦ g y ^ (k + 1))
          (contMDiff_real_pow_complex hgR (k + 1)))).1 x ![v 0] + _ = _
    rw [SmoothForm.wedgeWith_apply_zero_right]
    have h0 := smoothZeroForm_apply' (fun y : U ↦ g y ^ (k + 1))
      (contMDiff_real_pow_complex hgR (k + 1)) x 0
    simp only [mulℂ_apply, h0, Nat.cast_add]; ring

section EnokiData

variable {L : HolomorphicLineBundle E M} (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
  (s : HolomorphicSection (L.npow m)) {N : ℕ}
  (f : Fin N → HolomorphicSection (L.npow r))
  (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)

/-- The local `(1, 0)`-form `η_0 = r · s_i^{r-1} · (D'_{L^{⊗ m}} s)_i` appearing in Enoki's
curvature decomposition on `⊤ ⊓ L.cover i`. -/
def enokiSectionGrad (i : L.ι) :
    (ofComplexManifold E (⊤ ⊓ L.cover i : Opens M)).typeForms (F := ℂ) 1 0 :=
  let h := HermitianLineMetric.enokiMetric L m r hm hr s f hf
  let im : (L.npow m).ι := i
  smulSmoothTypeForm
    (fun x : (⊤ ⊓ L.cover i : Opens M) ↦ (r : ℂ) * s.sec im ⟨x.1, x.2.2⟩ ^ (r - 1))
    (contMDiff_real_mul_complex contMDiff_const
      (contMDiff_real_pow_complex (s.smooth_real ⊤ im) (r - 1)))
    ((BundleDolbeaultForm.delBundle (h.npow m) ⊤ 0 0 (s.toBundleForm ⊤)).localForm im)

/-- Pointwise evaluation of `enokiSectionGrad`. -/
theorem enokiSectionGrad_apply (i : L.ι) (x : (⊤ ⊓ L.cover i : Opens M)) (v : Fin 1 → E) :
    (enokiSectionGrad m r hm hr s f hf i).1.1 x v = (r : ℂ) * s.sec i ⟨x.1, x.2.2⟩ ^ (r - 1) *
      ((BundleDolbeaultForm.delBundle
        ((HermitianLineMetric.enokiMetric L m r hm hr s f hf).npow m) ⊤ 0 0
        (s.toBundleForm ⊤)).localForm i).1.1 x v := by
  dsimp only [enokiSectionGrad]; exact smulSmoothTypeForm_apply (p := 1) (q := 0) _ _ _ x v

/-- The local `(1, 0)`-form `η_{k+1} = m · f_{k,i}^{m-1} · (D'_{L^{⊗ r}} f_k)_i` appearing in
Enoki's curvature decomposition on `⊤ ⊓ L.cover i`. -/
def enokiBasepointGrad (i : L.ι) (k : Fin N) :
    (ofComplexManifold E (⊤ ⊓ L.cover i : Opens M)).typeForms (F := ℂ) 1 0 :=
  let h := HermitianLineMetric.enokiMetric L m r hm hr s f hf
  let ir : (L.npow r).ι := i
  smulSmoothTypeForm
    (fun x : (⊤ ⊓ L.cover i : Opens M) ↦ (m : ℂ) * (f k).sec ir ⟨x.1, x.2.2⟩ ^ (m - 1))
    (contMDiff_real_mul_complex contMDiff_const
      (contMDiff_real_pow_complex ((f k).smooth_real ⊤ ir) (m - 1)))
    ((BundleDolbeaultForm.delBundle (h.npow r) ⊤ 0 0 ((f k).toBundleForm ⊤)).localForm ir)

/-- Pointwise evaluation of `enokiBasepointGrad`. -/
theorem enokiBasepointGrad_apply (i : L.ι) (k : Fin N)
    (x : (⊤ ⊓ L.cover i : Opens M)) (v : Fin 1 → E) :
    (enokiBasepointGrad m r hm hr s f hf i k).1.1 x v =
      (m : ℂ) * (f k).sec i ⟨x.1, x.2.2⟩ ^ (m - 1) *
        ((BundleDolbeaultForm.delBundle
          ((HermitianLineMetric.enokiMetric L m r hm hr s f hf).npow r) ⊤ 0 0
          ((f k).toBundleForm ⊤)).localForm i).1.1 x v := by
  dsimp only [enokiBasepointGrad]; exact smulSmoothTypeForm_apply (p := 1) (q := 0) _ _ _ x v

private theorem enoki_grad_algebraic {U : Opens M} (b : ℕ) (hb : 0 < b)
    (g : U → ℂ) (hgR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (Φinv : U → ℂ) (hΦinv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ Φinv)
    (dPhi : (ofComplexManifold E U).typeForms (F := ℂ) 1 0) :
    smulSmoothTypeForm (fun x : U ↦ (b : ℂ) * g x ^ (b - 1))
      (contMDiff_real_mul_complex contMDiff_const (contMDiff_real_pow_complex hgR (b - 1)))
      (delType 0 0 (smoothZeroTypeForm g hgR) +
        wedgeOneZeroLeft (smulSmoothTypeForm (fun x : U ↦ -((b : ℂ)⁻¹) * Φinv x)
          (contMDiff_real_mul_complex contMDiff_const hΦinv) dPhi)
          (smoothZeroTypeForm g hgR)) =
    delType 0 0 (smoothZeroTypeForm (fun x : U ↦ g x ^ b) (contMDiff_real_pow_complex hgR b)) -
      smulSmoothTypeForm (fun x : U ↦ Φinv x * g x ^ b)
        (contMDiff_real_mul_complex hΦinv (contMDiff_real_pow_complex hgR b)) dPhi := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  rw [delType_pow_holomorphic g hgR b']
  refine typeForm_ext_open' fun x v ↦ ?_
  let v0 : Fin 1 → TangentSpace 𝓘(ℝ, E) x := ![v 0]
  have hv : v = v0 := funext fun c ↦ by fin_cases c; rfl
  have hcast : (v0 ∘ Fin.cast (show 1 + 0 + (0 + 0) = 0 + 1 + 0 by omega)) =
      (v0 : Fin (1 + 0 + (0 + 0)) → TangentSpace 𝓘(ℝ, E) x) :=
    funext fun c ↦ by fin_cases c; rfl
  rw [hv, smulSmoothTypeForm_apply', typeForm_add_apply, typeForm_sub_apply,
    smulSmoothTypeForm_apply', smulSmoothTypeForm_apply', wedgeOneZeroLeft_apply', wedgeC_def,
    hcast, SmoothForm.wedgeWith_apply_zero_right (μ := mulℂ), mulℂ_apply,
    smulSmoothTypeForm_apply', smoothZeroTypeForm_apply', Nat.add_sub_cancel, pow_succ]
  have hbC : (((b' + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b')
  field_simp [hbC]; ring

private theorem enoki_npow_connectionForm (i : L.ι) (a b : ℕ) (hb : 0 < b) (hab : a * b = r * m)
    (hΦC : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun x : (⊤ ⊓ L.cover i : Opens M) ↦ (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ)))
    (hΦinv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun x : (⊤ ⊓ L.cover i : Opens M) ↦
        (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ)⁻¹)) :
    let h := HermitianLineMetric.enokiMetric L m r hm hr s f hf
    let ia : (L.npow a).ι := i
    connectionForm (h.npow a) ⊤ ia =
      smulSmoothTypeForm (fun x : (⊤ ⊓ L.cover i : Opens M) ↦
          -((b : ℂ)⁻¹) * (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ)⁻¹)
        (contMDiff_real_mul_complex contMDiff_const hΦinv)
        (delType 0 0 (smoothZeroTypeForm _ hΦC)) := by
  intro h ia
  have hPhi_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun x : (⊤ ⊓ L.cover i : Opens M) ↦ HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩) :=
    (HermitianLineMetric.smooth_enokiPhi s f i).comp (contMDiff_inclusion inf_le_right)
  have hPhi_pos : ∀ x : (⊤ ⊓ L.cover i : Opens M),
      0 < HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ :=
    fun x ↦ HermitianLineMetric.enokiPhi_pos s f hf i ⟨x.1, x.2.2⟩
  have hlog_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : (⊤ ⊓ L.cover i : Opens M) ↦
      (Real.log (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩) : ℂ)) :=
    Complex.ofRealCLM.contMDiff.comp (hPhi_sm.log fun x ↦ (hPhi_pos x).ne')
  have hlog : logWeightForm (h.npow a) ⊤ ia = (-((b : ℂ)⁻¹)) • smoothZeroTypeForm _ hlog_sm :=
    typeForm_ext_open' fun x v ↦ by
      have hsm : ((-((b : ℂ)⁻¹)) • smoothZeroTypeForm _ hlog_sm).1.1 x v =
          (-((b : ℂ)⁻¹)) * (Real.log (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩) : ℂ) :=
        congrArg _ (smoothZeroTypeForm_apply' _ hlog_sm x v)
      refine (logWeightForm_apply (h.npow a) ⊤ ia x v).trans (Eq.trans ?_ hsm.symm)
      let φx : ℝ := HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩
      change (Real.log ((φx ^ (-(1 : ℝ) / ((r * m : ℕ) : ℝ))) ^ a) : ℂ) =
        (-((b : ℂ)⁻¹)) * (Real.log φx : ℂ)
      rw [Real.log_pow, Real.log_rpow (hPhi_pos x)]
      have habR : (a : ℝ) * (b : ℝ) = ((r * m : ℕ) : ℝ) := by exact_mod_cast hab
      have ha_ne : (a : ℝ) ≠ 0 := fun h0 ↦ (Nat.mul_pos hr hm).ne' <|
        Nat.cast_eq_zero.mp (by rw [← habR, h0, zero_mul] : ((r * m : ℕ) : ℝ) = 0)
      have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      have hcoef : (a : ℝ) * (-(1 : ℝ) / ((r * m : ℕ) : ℝ)) = -((b : ℝ)⁻¹) := by
        rw [← habR]; field_simp [ha_ne, hb_ne]
      rw [← mul_assoc, hcoef]; push_cast; ring
  rw [connectionForm_def, hlog]
  refine (map_smul (delType (E := E) (U := (⊤ ⊓ L.cover i : Opens M)) 0 0)
      (-((b : ℂ)⁻¹)) (smoothZeroTypeForm _ hlog_sm)).trans (typeForm_ext_open' fun x v ↦ ?_)
  have hv : v = ![v 0] := funext fun c ↦ by fin_cases c; rfl
  rw [hv, typeForm_smul_apply, smulSmoothTypeForm_apply', delType_zero_apply, delType_zero_apply,
    del_ofReal_log_apply _ hPhi_sm hPhi_pos x (v 0)]; ring

private theorem enoki_grad_eq_sub (i : L.ι) (a b : ℕ) (hb : 0 < b)
    (t : HolomorphicSection (L.npow a)) (hab : a * b = r * m)
    (hΦC : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun x : (⊤ ⊓ L.cover i : Opens M) ↦ (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ)))
    (hΦinv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun x : (⊤ ⊓ L.cover i : Opens M) ↦
        (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ)⁻¹)) :
    let h := HermitianLineMetric.enokiMetric L m r hm hr s f hf
    let ia : (L.npow a).ι := i
    let dPhi := delType 0 0 (smoothZeroTypeForm
      (fun x : (⊤ ⊓ L.cover i : Opens M) ↦
        (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ)) hΦC)
    smulSmoothTypeForm
      (fun x : (⊤ ⊓ L.cover i : Opens M) ↦ (b : ℂ) * t.sec ia ⟨x.1, x.2.2⟩ ^ (b - 1))
      (contMDiff_real_mul_complex contMDiff_const
        (contMDiff_real_pow_complex (t.smooth_real ⊤ ia) (b - 1)))
      ((BundleDolbeaultForm.delBundle (h.npow a) ⊤ 0 0 (t.toBundleForm ⊤)).localForm ia) =
    delType 0 0 (smoothZeroTypeForm
        (fun x : (⊤ ⊓ L.cover i : Opens M) ↦ t.sec ia ⟨x.1, x.2.2⟩ ^ b)
        (contMDiff_real_pow_complex (t.smooth_real ⊤ ia) b)) -
      smulSmoothTypeForm (fun x : (⊤ ⊓ L.cover i : Opens M) ↦
          (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ)⁻¹ * t.sec ia ⟨x.1, x.2.2⟩ ^ b)
        (contMDiff_real_mul_complex hΦinv (contMDiff_real_pow_complex (t.smooth_real ⊤ ia) b))
        dPhi := by
  intro h ia dPhi
  rw [BundleDolbeaultForm.delBundle_localForm (h.npow a) ⊤ 0 0 (t.toBundleForm ⊤) ia,
    enoki_npow_connectionForm m r hm hr s f hf i a b hb hab hΦC hΦinv]
  exact enoki_grad_algebraic (U := (⊤ ⊓ L.cover i : Opens M)) b hb
    (fun x ↦ t.sec ia ⟨x.1, x.2.2⟩) (t.smooth_real ⊤ ia)
    (fun x ↦ (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ)⁻¹) hΦinv dPhi

/-- **Enoki's Curvature Decomposition Theorem**: on each trivializing open `⊤ ⊓ L.cover i`,
the Chern curvature of `enokiMetric L m r hm hr s f hf` is a positive linear combination of
rank-1 `(1, 0) ∧ (0, 1)`-forms built from `D'_{L^{⊗ m}} s` and `D'_{L^{⊗ r}} f_k`. -/
theorem enokiCurvature_eq_sum_wedge (i : L.ι) :
    have hPhi_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
        (fun x : (⊤ ⊓ L.cover i : Opens M) ↦ HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩) :=
      (HermitianLineMetric.smooth_enokiPhi s f i).comp (contMDiff_inclusion inf_le_right)
    have hcoeff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : (⊤ ⊓ L.cover i : Opens M) ↦
        (((r * m : ℕ) : ℂ) * (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ))⁻¹) := by
      simpa only [Function.comp_def, Pi.mul_apply, Complex.ofReal_mul, Complex.ofReal_natCast] using
        contMDiff_real_inv_ofReal ((contMDiff_const (c := ((r * m : ℕ) : ℝ))).mul hPhi_sm) fun x ↦
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_pos hr hm).ne')
            (HermitianLineMetric.enokiPhi_pos s f hf i ⟨x.1, x.2.2⟩).ne'
    localCurvatureForm (HermitianLineMetric.enokiMetric L m r hm hr s f hf) ⊤ i =
      smulSmoothTypeForm (fun x : (⊤ ⊓ L.cover i : Opens M) ↦
          (((r * m : ℕ) : ℂ) * (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ))⁻¹) hcoeff
        (wedgeOneZeroZeroOne (enokiSectionGrad m r hm hr s f hf i)
            (conjOneZero (enokiSectionGrad m r hm hr s f hf i)) +
          ∑ k : Fin N, wedgeOneZeroZeroOne (enokiBasepointGrad m r hm hr s f hf i k)
            (conjOneZero (enokiBasepointGrad m r hm hr s f hf i k))) := by
  intro hPhi_sm hcoeff
  let h := HermitianLineMetric.enokiMetric L m r hm hr s f hf
  let g : Option (Fin N) → (⊤ ⊓ L.cover i : Opens M) → ℂ := fun a x ↦
    match a with
    | none => s.sec i ⟨x.1, x.2.2⟩ ^ r
    | some k => (f k).sec i ⟨x.1, x.2.2⟩ ^ m
  have hg : ∀ a, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g a) := fun a ↦ by
    cases a with
    | none => exact ((s.holomorphic i).comp (contMDiff_inclusion inf_le_right)).pow r
    | some k => exact (((f k).holomorphic i).comp (contMDiff_inclusion inf_le_right)).pow m
  have hPhi_eq : ∀ x : (⊤ ⊓ L.cover i : Opens M),
      ∑ a : Option (Fin N), ‖g a x‖ ^ 2 = HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ :=
    fun x ↦ by
      rw [Fintype.sum_option, HermitianLineMetric.enokiPhi_apply]; congr 1
      · simp only [g, norm_pow, ← pow_mul, mul_comm r 2]; rfl
      · exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [g, norm_pow, ← pow_mul, mul_comm m 2]; rfl
  have hΦpos : ∀ x : (⊤ ⊓ L.cover i : Opens M), 0 < ∑ a : Option (Fin N), ‖g a x‖ ^ 2 :=
    fun x ↦ by rw [hPhi_eq x]; exact HermitianLineMetric.enokiPhi_pos s f hf i ⟨x.1, x.2.2⟩
  have hPhiC : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : (⊤ ⊓ L.cover i : Opens M) ↦
      (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ)) :=
    Complex.ofRealCLM.contMDiff.comp hPhi_sm
  have hΦinv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : (⊤ ⊓ L.cover i : Opens M) ↦
      (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ)⁻¹) :=
    contMDiff_real_inv_ofReal hPhi_sm fun x ↦
      (HermitianLineMetric.enokiPhi_pos s f hf i ⟨x.1, x.2.2⟩).ne'
  have hmain := delBar_del_neg_log_sum_norm_sq g hg hΦpos
  set Φ : (⊤ ⊓ L.cover i : Opens M) → ℝ := fun x ↦ ∑ a : Option (Fin N), ‖g a x‖ ^ 2
  have hgR : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (g a) := fun a ↦ by
    simpa only [modelWithCornersSelf_restrictScalars] using (hg a).restrictScalars ℝ
  have hΦ_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ Φ :=
    ContMDiff.sum fun a _ ↦ (contDiff_norm_sq ℝ (E := ℂ)).contMDiff.comp (hgR a)
  have hΦC' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x ↦ (Φ x : ℂ)) :=
    Complex.ofRealCLM.contMDiff.comp hΦ_sm
  have hΦinv' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x ↦ (Φ x : ℂ)⁻¹) :=
    contMDiff_real_inv_ofReal hΦ_sm fun x ↦ (hΦpos x).ne'
  have hlog_neg_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x ↦ -(Real.log (Φ x) : ℂ)) :=
    (Complex.ofRealCLM.contMDiff.comp (hΦ_sm.log fun x ↦ (hΦpos x).ne')).neg
  have hlog : logWeightForm h ⊤ i =
      (((r * m : ℕ) : ℂ)⁻¹) • smoothZeroTypeForm _ hlog_neg_sm :=
    typeForm_ext_open' fun x v ↦ by
      have hsm : ((((r * m : ℕ) : ℂ)⁻¹) • smoothZeroTypeForm _ hlog_neg_sm).1.1 x v =
          (((r * m : ℕ) : ℂ)⁻¹) * -(Real.log (Φ x) : ℂ) :=
        congrArg _ (smoothZeroTypeForm_apply' _ hlog_neg_sm x v)
      refine (logWeightForm_apply h ⊤ i x v).trans (Eq.trans ?_ hsm.symm)
      let φx : ℝ := HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩
      change (Real.log (φx ^ (-(1 : ℝ) / ((r * m : ℕ) : ℝ))) : ℂ) =
        (((r * m : ℕ) : ℂ)⁻¹) * -(Real.log (Φ x) : ℂ)
      rw [show Φ x = φx from hPhi_eq x,
        Real.log_rpow (HermitianLineMetric.enokiPhi_pos s f hf i ⟨x.1, x.2.2⟩)]
      push_cast; ring
  rw [localCurvatureForm_def, connectionForm_def, hlog, map_smul, map_smul, hmain]
  let dPhi' := delType 0 0 (smoothZeroTypeForm (fun x ↦ (Φ x : ℂ)) hΦC')
  let η' : Option (Fin N) →
      (ofComplexManifold E (⊤ ⊓ L.cover i : Opens M)).typeForms (F := ℂ) 1 0 := fun a ↦
    delType 0 0 (smoothZeroTypeForm (g a) (hgR a)) -
      smulSmoothTypeForm (fun x ↦ (Φ x : ℂ)⁻¹ * g a x)
        (contMDiff_real_mul_complex hΦinv' (hgR a)) dPhi'
  have hdPhi_eq : delType 0 0 (smoothZeroTypeForm _ hPhiC) = dPhi' :=
    congrArg (delType 0 0) <| typeForm_ext_open fun y w ↦ by
      rw [smoothZeroTypeForm_apply, smoothZeroTypeForm_apply]; exact (hPhi_eq y).symm ▸ rfl
  have hη_rw : ∀ (a : Option (Fin N))
      (ψ : (ofComplexManifold E (⊤ ⊓ L.cover i : Opens M)).typeForms (F := ℂ) 1 0),
      ψ = delType 0 0 (smoothZeroTypeForm (g a) (hgR a)) -
        smulSmoothTypeForm (fun x : (⊤ ⊓ L.cover i : Opens M) ↦
          (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ)⁻¹ * g a x)
          (contMDiff_real_mul_complex hΦinv (hgR a))
          (delType 0 0 (smoothZeroTypeForm _ hPhiC)) → ψ = η' a := fun a ψ hψ ↦
    hψ.trans <| congrArg (delType 0 0 (smoothZeroTypeForm (g a) (hgR a)) - ·) <|
      typeForm_ext_open' fun x v ↦ by
        rw [smulSmoothTypeForm_apply', smulSmoothTypeForm_apply', hdPhi_eq]
        change (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ)⁻¹ * g a x * _ =
          (Φ x : ℂ)⁻¹ * g a x * _
        rw [← hPhi_eq x]
  have hη0 : enokiSectionGrad m r hm hr s f hf i = η' none :=
    hη_rw none _ (enoki_grad_eq_sub m r hm hr s f hf i m r hr s (mul_comm m r) hPhiC hΦinv)
  have hηk : ∀ k : Fin N, enokiBasepointGrad m r hm hr s f hf i k = η' (some k) := fun k ↦
    hη_rw (some k) _ (enoki_grad_eq_sub m r hm hr s f hf i r m hm (f k) rfl hPhiC hΦinv)
  have hsum_eq : (∑ a : Option (Fin N), wedgeOneZeroZeroOne (η' a) (conjOneZero (η' a))) =
      wedgeOneZeroZeroOne (enokiSectionGrad m r hm hr s f hf i)
          (conjOneZero (enokiSectionGrad m r hm hr s f hf i)) +
        ∑ k : Fin N, wedgeOneZeroZeroOne (enokiBasepointGrad m r hm hr s f hf i k)
          (conjOneZero (enokiBasepointGrad m r hm hr s f hf i k)) := by
    rw [Fintype.sum_option, ← hη0]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [← hηk k])
  refine typeForm_ext_open' fun x v ↦ ?_
  rw [typeForm_smul_apply, smulSmoothTypeForm_apply', smulSmoothTypeForm_apply']
  change (((r * m : ℕ) : ℂ)⁻¹) * ((Φ x : ℂ)⁻¹ *
      (∑ a : Option (Fin N), wedgeOneZeroZeroOne (η' a) (conjOneZero (η' a))).1.1 x v) = _
  rw [hsum_eq, ← mul_assoc]
  exact congrArg (· * _) (by
    rw [show (Φ x : ℂ) = (HermitianLineMetric.enokiPhi s f i ⟨x.1, x.2.2⟩ : ℂ) from
      congrArg (↑· : ℝ → ℂ) (hPhi_eq x), mul_inv])

/-- Exact formula for `i · Θ(L, h_enoki)(v, J v)` as a positive real sum of squares. -/
theorem enokiCurvature_eval_J (i : L.ι) (x : M) (hi : x ∈ L.cover i) (v : E) :
    Complex.I * (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)).1.1 x
        ![v, ofComplexManifold E M x v] =
      (((2 : ℝ) / (((r * m : ℕ) : ℝ) * HermitianLineMetric.enokiPhi s f i ⟨x, hi⟩) *
        (‖(enokiSectionGrad m r hm hr s f hf i).1.1 ⟨x, trivial, hi⟩ ![v]‖ ^ 2 +
          ∑ k : Fin N,
            ‖(enokiBasepointGrad m r hm hr s f hf i k).1.1 ⟨x, trivial, hi⟩ ![v]‖ ^ 2) : ℝ) :
        ℂ) := by
  let U : Opens M := ⊤ ⊓ L.cover i; let xu : U := ⟨x, trivial, hi⟩
  let v' : TangentSpace 𝓘(ℝ, E) xu := v
  let Jv : TangentSpace 𝓘(ℝ, E) xu := ofComplexManifold E U xu v'
  have hJ : ofComplexManifold E M x v = Jv :=
    (congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x ↦ L v)
      (toEndomorphism_ofComplexManifold (E := E) (M := M) x)).trans
      (congrArg (fun L : TangentSpace 𝓘(ℝ, E) xu →L[ℝ] TangentSpace 𝓘(ℝ, E) xu ↦ L v')
        (toEndomorphism_ofComplexManifold (E := E) (M := U) xu)).symm
  have hca : (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)).1.1 x
      ![v, ofComplexManifold E M x v] =
      (localCurvatureForm (HermitianLineMetric.enokiMetric L m r hm hr s f hf) ⊤ i).1.1
        xu ![v', Jv] :=
    (congrArg ((chernCurvature _).1.1 x)
      (funext fun a ↦ by fin_cases a <;> [rfl; exact hJ] : (![v, _] : Fin 2 → E) = ![v, Jv])).trans
      (chernCurvature_apply (HermitianLineMetric.enokiMetric L m r hm hr s f hf) ⊤ i xu ![v, Jv])
  rw [hca, enokiCurvature_eq_sum_wedge m r hm hr s f hf i, smulSmoothTypeForm_apply',
    typeForm_add_apply, typeForm_sum_apply, mul_left_comm, mul_add,
    I_mul_wedgeOneZeroZeroOne_conj_eval_J, Finset.mul_sum]
  have hsum : ∑ k : Fin N, Complex.I *
      (wedgeOneZeroZeroOne (enokiBasepointGrad m r hm hr s f hf i k)
        (conjOneZero (enokiBasepointGrad m r hm hr s f hf i k))).1.1 xu ![v', Jv] =
      ∑ k : Fin N, ((2 * ‖(enokiBasepointGrad m r hm hr s f hf i k).1.1 xu ![v]‖ ^ 2 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun k _ ↦
      I_mul_wedgeOneZeroZeroOne_conj_eval_J (enokiBasepointGrad m r hm hr s f hf i k) xu v
  rw [hsum]; push_cast; rw [← Finset.mul_sum, ← mul_add]; ring

/-- **Enoki Curvature Semi-Positivity**: the Hermitian `(1, 1)`-form `i · Θ(L, h_enoki)` is
everywhere real and positive semidefinite on tangent vectors `(v, J v)`. -/
theorem enokiCurvature_semipositive (x : M) (v : E) :
    0 ≤ (Complex.I * (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)).1.1 x
          ![v, ofComplexManifold E M x v]).re ∧
      (Complex.I * (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)).1.1 x
          ![v, ofComplexManifold E M x v]).im = 0 := by
  obtain ⟨i, hi⟩ := L.exists_mem_cover x
  rw [enokiCurvature_eval_J m r hm hr s f hf i x hi v, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (div_nonneg (by positivity)
    (mul_nonneg (by positivity) (HermitianLineMetric.enokiPhi_pos s f hf i ⟨x, hi⟩).le))
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), rfl⟩

/-- **Enoki's Curvature Lower Bound**: the curvature form `i · Θ(L, h_enoki)(v, J v)` dominates
the squared norm of `D'_{L^{⊗ m}} s` weighted by `2 r / (m Φ_i) · ‖s_i‖^{2(r-1)}`. -/
theorem enokiCurvature_lower_bound (i : L.ι) (x : M) (hi : x ∈ L.cover i) (v : E) :
    (2 * (r : ℝ)) / ((m : ℝ) * HermitianLineMetric.enokiPhi s f i ⟨x, hi⟩) *
        ‖s.sec i ⟨x, hi⟩‖ ^ (2 * (r - 1)) *
        ‖((BundleDolbeaultForm.delBundle
            ((HermitianLineMetric.enokiMetric L m r hm hr s f hf).npow m) ⊤ 0 0
            (s.toBundleForm ⊤)).localForm i).1.1 ⟨x, trivial, hi⟩ ![v]‖ ^ 2 ≤
      (Complex.I * (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)).1.1 x
          ![v, ofComplexManifold E M x v]).re := by
  rw [enokiCurvature_eval_J m r hm hr s f hf i x hi v, Complex.ofReal_re]
  let A : ℝ := ‖(enokiSectionGrad m r hm hr s f hf i).1.1 ⟨x, trivial, hi⟩ ![v]‖
  let B : ℝ := ‖((BundleDolbeaultForm.delBundle
    ((HermitianLineMetric.enokiMetric L m r hm hr s f hf).npow m) ⊤ 0 0
    (s.toBundleForm ⊤)).localForm i).1.1 ⟨x, trivial, hi⟩ ![v]‖
  let P : ℝ := HermitianLineMetric.enokiPhi s f i ⟨x, hi⟩; let S : ℝ := ‖s.sec i ⟨x, hi⟩‖
  have hPpos : 0 < P := HermitianLineMetric.enokiPhi_pos s f hf i ⟨x, hi⟩
  have hA : A = (r : ℝ) * S ^ (r - 1) * B :=
    (congrArg norm (enokiSectionGrad_apply m r hm hr s f hf i ⟨x, trivial, hi⟩ ![v])).trans <| by
      simp only [norm_mul, norm_pow, Complex.norm_natCast]; rfl
  have heq : (2 * (r : ℝ)) / ((m : ℝ) * P) * S ^ (2 * (r - 1)) * B ^ 2 =
      (2 : ℝ) / (((r * m : ℕ) : ℝ) * P) * A ^ 2 := by
    rw [hA, mul_pow, mul_pow, ← pow_mul, mul_comm (r - 1) 2]; push_cast
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hr_ne, hm_ne, hPpos.ne']
  exact heq.le.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (a := A ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (div_nonneg (by positivity) (mul_nonneg (by positivity) hPpos.le)))

/-- **Enoki Curvature Vanishing Characterization**: at any point where `s(x) ≠ 0`, vanishing of
`Θ(L, h_enoki)(v, J v)` forces `(D'_{L^{⊗ m}} s)(v) = 0`. -/
theorem enokiCurvature_eq_zero_imp_delBundle_section_zero
    (i : L.ι) (x : M) (hi : x ∈ L.cover i) (hs : s.sec i ⟨x, hi⟩ ≠ 0) (v : E)
    (hcurv : (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)).1.1 x
        ![v, ofComplexManifold E M x v] = 0) :
    ((BundleDolbeaultForm.delBundle
        ((HermitianLineMetric.enokiMetric L m r hm hr s f hf).npow m) ⊤ 0 0
        (s.toBundleForm ⊤)).localForm i).1.1 ⟨x, trivial, hi⟩ ![v] = 0 := by
  have hlb := enokiCurvature_lower_bound m r hm hr s f hf i x hi v
  rw [hcurv, mul_zero, Complex.zero_re] at hlb
  have hpos_coef : 0 < (2 * (r : ℝ)) / ((m : ℝ) * HermitianLineMetric.enokiPhi s f i ⟨x, hi⟩) *
      ‖s.sec i ⟨x, hi⟩‖ ^ (2 * (r - 1)) :=
    mul_pos (div_pos (by positivity) (mul_pos (by positivity)
      (HermitianLineMetric.enokiPhi_pos s f hf i ⟨x, hi⟩))) (pow_pos (norm_pos_iff.mpr hs) _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hlb hpos_coef) (sq_nonneg _)))

end EnokiData
end EnokiCurvature
end AlgebraicGeometry.Kollar
end
