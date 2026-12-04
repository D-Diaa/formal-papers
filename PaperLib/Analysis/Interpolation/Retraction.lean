module

public import PaperLib.Analysis.Interpolation.ComplexFunctor
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Lebesgue
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Symmetry
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.ToLp

/-!
# Retraction Theorem for Calderón's Complex Interpolation Method

This module proves Triebel's retraction theorem (Bergh–Löfström / Triebel §1.2.4) for Calderón's
complex interpolation space `[X₀, X₁]_θ` (`TauCeti.CompatibleCouple.ComplexMethodSpace`):

1. **Retraction and quotient isomorphism**: given compatible couples `A` and `B`, endpoint
   retractions `R₀ : A₀ →L[ℂ] B₀`, `R₁ : A₁ →L[ℂ] B₁` and coretractions `E₀ : B₀ →L[ℂ] A₀`,
   `E₁ : B₁ →L[ℂ] A₁` satisfying `R₀ ∘ E₀ = id`, `R₁ ∘ E₁ = id`, and compatibility on both
   intersections `A.inter` and `B.inter`, the induced map `R_θ := map θ R₀ R₁ hR` has right
   inverse `E_θ := map θ E₀ E₁ hE`, is surjective, and induces a continuous linear equivalence
   `retractionQuotEquiv : (A.ComplexMethodSpace θ ⧸ R_θ.ker) ≃L[ℂ] B.ComplexMethodSpace θ`.
2. **Quantitative norm equivalence and complemented range**: explicit two-sided quotient and
   operator-norm bounds (`‖y‖ ≤ ‖R_θ‖ * ‖quot y‖` and `‖quot y‖ ≤ ‖E_θ‖ * ‖y‖`), the infimum
   characterization `‖quot y‖ = sInf {‖x‖ | R_θ x = y}` (`retraction_norm_equiv`), exponent-`θ`
   endpoint bounds on `θ ∈ [0, 1]`, idempotence of `E_θ ∘ R_θ`, and the complemented range
   equivalence `B.ComplexMethodSpace θ ≃L[ℂ] LinearMap.range E_θ`.
3. **Concrete and sharpness witnesses**: the product coordinate retraction
   `prodFstRetractionQuotEquiv` with a concrete norm evaluation on `[ℂ × ℂ, ℂ × ℂ]_{1/2}`,
   together with a sharpness witness showing that coretraction compatibility `hE` on `B.inter`
   cannot be dropped even when `R₀ ∘ E₀ = id`, `R₁ ∘ E₁ = id`, and `hR` holds.

## Main declarations

* `TauCeti.CompatibleCouple.ComplexMethodSpace.retraction_comp_coretraction`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.retraction_surjective`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.coretraction_injective`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.isClosed_ker_retraction`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.retractionQuotEquiv`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_retractionQuotEquiv_le`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_le_opNorm_mul_retractionQuotEquiv_symm`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_retractionQuotEquiv_symm_le`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_retractionQuotEquiv_symm_eq_sInf`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.retraction_norm_equiv`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.retraction_norm_equiv_rpow`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.coretraction_comp_retraction_idempotent`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.coretractionRangeEquiv`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.prodFstRetractionQuotEquiv`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.prodReflComplexHalf_retraction_norm_witness`
* `TauCeti.CompatibleCouple.ComplexMethodSpace.exists_retraction_not_surjective_of_incompat`
-/

public noncomputable section

open Complex Complex.HadamardThreeLines Filter Set Topology

namespace TauCeti.CompatibleCouple.ComplexMethodSpace

section Retraction

variable {A₀ A₁ V B₀ B₁ W : Type*}
  [NormedAddCommGroup A₀] [NormedSpace ℂ A₀] [NormedAddCommGroup A₁] [NormedSpace ℂ A₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup B₀] [NormedSpace ℂ B₀] [NormedAddCommGroup B₁] [NormedSpace ℂ B₁]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  {A : CompatibleCouple ℂ A₀ A₁ V} {B : CompatibleCouple ℂ B₀ B₁ W}

private theorem map_congr_ret {θ : ℝ} {T₀ T₀' : B₀ →L[ℂ] B₀} {T₁ T₁' : B₁ →L[ℂ] B₁}
    (h₀ : T₀ = T₀') (h₁ : T₁ = T₁')
    (h : ∀ y : B.inter, B.fstToSum (T₀ (B.interFst y)) = B.sndToSum (T₁ (B.interSnd y)))
    (h' : ∀ y : B.inter, B.fstToSum (T₀' (B.interFst y)) = B.sndToSum (T₁' (B.interSnd y))) :
    map (C := B) (D := B) θ T₀ T₁ h = map (C := B) (D := B) θ T₀' T₁' h' := by
  subst h₀; subst h₁; rfl

/-- Given endpoint retractions `R₀ : A₀ →L[ℂ] B₀`, `R₁ : A₁ →L[ℂ] B₁` and coretractions
`E₀ : B₀ →L[ℂ] A₀`, `E₁ : B₁ →L[ℂ] A₁` satisfying `R₀ ∘ E₀ = id`, `R₁ ∘ E₁ = id`, and
compatibility on both intersections `A.inter` and `B.inter`, the induced complex interpolation
maps satisfy `R_θ ∘ E_θ = id`. -/
theorem retraction_comp_coretraction (θ : ℝ) (R₀ : A₀ →L[ℂ] B₀) (R₁ : A₁ →L[ℂ] B₁)
    (E₀ : B₀ →L[ℂ] A₀) (E₁ : B₁ →L[ℂ] A₁)
    (hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀)
    (hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁)
    (hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x)))
    (hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))) :
    (map θ R₀ R₁ hR).comp (map θ E₀ E₁ hE) = ContinuousLinearMap.id ℂ (B.ComplexMethodSpace θ) := by
  have hcomp : ∀ y : B.inter,
      B.fstToSum ((R₀.comp E₀) (B.interFst y)) = B.sndToSum ((R₁.comp E₁) (B.interSnd y)) :=
    fun y ↦ by rw [hRE₀, hRE₁]; exact B.fstToSum_interFst y
  have hid : ∀ y : B.inter,
      B.fstToSum (ContinuousLinearMap.id ℂ B₀ (B.interFst y)) =
        B.sndToSum (ContinuousLinearMap.id ℂ B₁ (B.interSnd y)) :=
    fun y ↦ B.fstToSum_interFst y
  rw [← map_comp E₀ E₁ hE R₀ R₁ hR hcomp]
  exact (map_congr_ret hRE₀ hRE₁ hcomp hid).trans (map_id hid)

/-- Under the retraction-coretraction hypotheses with compatibility on both intersections, the
induced interpolation retraction `map θ R₀ R₁ hR` is surjective. -/
theorem retraction_surjective {θ : ℝ} {R₀ : A₀ →L[ℂ] B₀} {R₁ : A₁ →L[ℂ] B₁}
    (E₀ : B₀ →L[ℂ] A₀) (E₁ : B₁ →L[ℂ] A₁)
    (hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀)
    (hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁)
    {hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))}
    (hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))) :
    Function.Surjective (map θ R₀ R₁ hR) := by
  intro y
  refine ⟨map θ E₀ E₁ hE y, ?_⟩
  exact DFunLike.congr_fun (retraction_comp_coretraction θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE) y

/-- Under the retraction-coretraction hypotheses with compatibility on both intersections, the
induced interpolation coretraction `map θ E₀ E₁ hE` is injective. -/
theorem coretraction_injective {θ : ℝ} (R₀ : A₀ →L[ℂ] B₀) (R₁ : A₁ →L[ℂ] B₁)
    {E₀ : B₀ →L[ℂ] A₀} {E₁ : B₁ →L[ℂ] A₁}
    (hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀)
    (hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁)
    (hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x)))
    {hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))} :
    Function.Injective (map θ E₀ E₁ hE) := by
  intro y₁ y₂ hy
  have hcomp := retraction_comp_coretraction θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE
  have h1 := DFunLike.congr_fun hcomp y₁
  have h2 := DFunLike.congr_fun hcomp y₂
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  calc y₁ = map θ R₀ R₁ hR (map θ E₀ E₁ hE y₁) := h1.symm
    _ = map θ R₀ R₁ hR (map θ E₀ E₁ hE y₂) := by rw [hy]
    _ = y₂ := h2

/-- The kernel of the induced interpolation retraction `map θ R₀ R₁ hR` is a closed subspace of
`A.ComplexMethodSpace θ`. -/
theorem isClosed_ker_retraction (θ : ℝ) (R₀ : A₀ →L[ℂ] B₀) (R₁ : A₁ →L[ℂ] B₁)
    (hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))) :
    IsClosed (((map θ R₀ R₁ hR).ker : Submodule ℂ (A.ComplexMethodSpace θ)) :
      Set (A.ComplexMethodSpace θ)) :=
  (map θ R₀ R₁ hR).isClosed_ker

/-- **Retraction quotient equivalence for complex interpolation**: under compatible endpoint
retraction/coretraction pairs `(R₀, E₀)` and `(R₁, E₁)`, the quotient
`A.ComplexMethodSpace θ ⧸ (map θ R₀ R₁ hR).ker` is continuously linearly equivalent to
`B.ComplexMethodSpace θ`. -/
def retractionQuotEquiv (θ : ℝ) (R₀ : A₀ →L[ℂ] B₀) (R₁ : A₁ →L[ℂ] B₁)
    (E₀ : B₀ →L[ℂ] A₀) (E₁ : B₁ →L[ℂ] A₁)
    (hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀)
    (hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁)
    (hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x)))
    (hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))) :
    (A.ComplexMethodSpace θ ⧸ (map θ R₀ R₁ hR).ker) ≃L[ℂ] B.ComplexMethodSpace θ :=
  let Rθ := map θ R₀ R₁ hR
  let Eθ := map θ E₀ E₁ hE
  let fwd : (A.ComplexMethodSpace θ ⧸ Rθ.ker) →L[ℂ] B.ComplexMethodSpace θ :=
    Rθ.ker.liftQL Rθ le_rfl
  let bwd : B.ComplexMethodSpace θ →L[ℂ] (A.ComplexMethodSpace θ ⧸ Rθ.ker) :=
    Rθ.ker.mkQL.comp Eθ
  { fwd.toLinearMap with
    invFun := bwd
    left_inv := fun q ↦ by
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ q
      change Rθ.ker.mkQL (Eθ (Rθ u)) = Rθ.ker.mkQL u
      rw [← sub_eq_zero, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      change Rθ (Eθ (Rθ u) - u) = 0
      rw [map_sub]
      have hre : Rθ (Eθ (Rθ u)) = Rθ u :=
        DFunLike.congr_fun (retraction_comp_coretraction θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE) (Rθ u)
      rw [hre, sub_self]
    right_inv := fun y ↦
      DFunLike.congr_fun (retraction_comp_coretraction θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE) y
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

/-- Definitional unfolding of `retractionQuotEquiv` on the forward map. -/
theorem retractionQuotEquiv_def (θ : ℝ) (R₀ : A₀ →L[ℂ] B₀) (R₁ : A₁ →L[ℂ] B₁)
    (E₀ : B₀ →L[ℂ] A₀) (E₁ : B₁ →L[ℂ] A₁)
    (hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀)
    (hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁)
    (hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x)))
    (hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))) :
    (retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE :
        (A.ComplexMethodSpace θ ⧸ (map θ R₀ R₁ hR).ker) →L[ℂ] B.ComplexMethodSpace θ) =
      (map θ R₀ R₁ hR).ker.liftQL (map θ R₀ R₁ hR) le_rfl := by
  rfl

/-- Evaluating `retractionQuotEquiv` on a quotient class `Submodule.Quotient.mk u` gives
`map θ R₀ R₁ hR u`. -/
@[simp, grind =]
theorem retractionQuotEquiv_mk {θ : ℝ} {R₀ : A₀ →L[ℂ] B₀} {R₁ : A₁ →L[ℂ] B₁}
    {E₀ : B₀ →L[ℂ] A₀} {E₁ : B₁ →L[ℂ] A₁}
    {hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀}
    {hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁}
    {hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))}
    {hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))}
    (u : A.ComplexMethodSpace θ) :
    retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE (Submodule.Quotient.mk u) =
      map θ R₀ R₁ hR u := by
  rfl

/-- Evaluating `(retractionQuotEquiv ...).symm` at `y` gives the quotient class of
`map θ E₀ E₁ hE y`. -/
@[simp, grind =]
theorem retractionQuotEquiv_symm_apply {θ : ℝ} {R₀ : A₀ →L[ℂ] B₀} {R₁ : A₁ →L[ℂ] B₁}
    {E₀ : B₀ →L[ℂ] A₀} {E₁ : B₁ →L[ℂ] A₁}
    {hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀}
    {hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁}
    {hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))}
    {hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))}
    (y : B.ComplexMethodSpace θ) :
    (retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE).symm y =
      Submodule.Quotient.mk (map θ E₀ E₁ hE y) := by
  rfl

/-- Upper norm estimate for `retractionQuotEquiv`: `‖retractionQuotEquiv ... q‖ ≤ ‖R_θ‖ * ‖q‖`. -/
theorem norm_retractionQuotEquiv_le {θ : ℝ} {R₀ : A₀ →L[ℂ] B₀} {R₁ : A₁ →L[ℂ] B₁}
    {E₀ : B₀ →L[ℂ] A₀} {E₁ : B₁ →L[ℂ] A₁}
    {hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀}
    {hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁}
    {hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))}
    {hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))}
    (q : A.ComplexMethodSpace θ ⧸ (map θ R₀ R₁ hR).ker) :
    ‖retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE q‖ ≤ ‖map θ R₀ R₁ hR‖ * ‖q‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hpos : 0 < ‖map θ R₀ R₁ hR‖ + 1 := by positivity
  obtain ⟨u, rfl, hu⟩ := QuotientAddGroup.norm_lt_iff.1 (lt_add_of_pos_right ‖q‖ (div_pos hε hpos))
  change ‖map θ R₀ R₁ hR u‖ ≤ ‖map θ R₀ R₁ hR‖ * ‖(map θ R₀ R₁ hR).ker.mkQL u‖ + ε
  calc ‖map θ R₀ R₁ hR u‖
      ≤ ‖map θ R₀ R₁ hR‖ * ‖u‖ := (map θ R₀ R₁ hR).le_opNorm u
    _ ≤ ‖map θ R₀ R₁ hR‖ * (‖(map θ R₀ R₁ hR).ker.mkQL u‖ + ε / (‖map θ R₀ R₁ hR‖ + 1)) :=
        mul_le_mul_of_nonneg_left hu.le (norm_nonneg _)
    _ ≤ ‖map θ R₀ R₁ hR‖ * ‖(map θ R₀ R₁ hR).ker.mkQL u‖ +
          (‖map θ R₀ R₁ hR‖ + 1) * (ε / (‖map θ R₀ R₁ hR‖ + 1)) := by
        rw [mul_add]
        gcongr
        linarith
    _ = ‖map θ R₀ R₁ hR‖ * ‖(map θ R₀ R₁ hR).ker.mkQL u‖ + ε := by
        rw [mul_div_cancel₀ _ hpos.ne']

/-- Operator-norm bound for the forward map `retractionQuotEquiv`: `‖retractionQuotEquiv‖ ≤ ‖R_θ‖`.
-/
theorem opNorm_retractionQuotEquiv_le (θ : ℝ) (R₀ : A₀ →L[ℂ] B₀) (R₁ : A₁ →L[ℂ] B₁)
    (E₀ : B₀ →L[ℂ] A₀) (E₁ : B₁ →L[ℂ] A₁)
    (hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀)
    (hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁)
    (hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x)))
    (hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))) :
    ‖(retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE :
        (A.ComplexMethodSpace θ ⧸ (map θ R₀ R₁ hR).ker) →L[ℂ] B.ComplexMethodSpace θ)‖ ≤
      ‖map θ R₀ R₁ hR‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q ↦
    norm_retractionQuotEquiv_le (E₀ := E₀) (E₁ := E₁) (hRE₀ := hRE₀) (hRE₁ := hRE₁) (hE := hE) q

/-- Lower bound on the quotient norm in terms of `‖R_θ‖`:
`‖y‖ ≤ ‖R_θ‖ * ‖(retractionQuotEquiv ...).symm y‖`. -/
theorem norm_le_opNorm_mul_retractionQuotEquiv_symm {θ : ℝ} {R₀ : A₀ →L[ℂ] B₀} {R₁ : A₁ →L[ℂ] B₁}
    {E₀ : B₀ →L[ℂ] A₀} {E₁ : B₁ →L[ℂ] A₁}
    {hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀}
    {hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁}
    {hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))}
    {hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))}
    (y : B.ComplexMethodSpace θ) :
    ‖y‖ ≤ ‖map θ R₀ R₁ hR‖ * ‖(retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE).symm y‖ := by
  let e := retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE
  calc ‖y‖ = ‖e (e.symm y)‖ := by rw [e.apply_symm_apply]
    _ ≤ ‖map θ R₀ R₁ hR‖ * ‖e.symm y‖ := norm_retractionQuotEquiv_le (e.symm y)

/-- Upper bound on the quotient norm in terms of `‖E_θ‖`:
`‖(retractionQuotEquiv ...).symm y‖ ≤ ‖E_θ‖ * ‖y‖`. -/
theorem norm_retractionQuotEquiv_symm_le {θ : ℝ} {R₀ : A₀ →L[ℂ] B₀} {R₁ : A₁ →L[ℂ] B₁}
    {E₀ : B₀ →L[ℂ] A₀} {E₁ : B₁ →L[ℂ] A₁}
    {hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀}
    {hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁}
    {hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))}
    {hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))}
    (y : B.ComplexMethodSpace θ) :
    ‖(retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE).symm y‖ ≤ ‖map θ E₀ E₁ hE‖ * ‖y‖ := by
  rw [retractionQuotEquiv_symm_apply]
  exact (Submodule.Quotient.norm_mk_le _ _).trans ((map θ E₀ E₁ hE).le_opNorm y)

/-- Operator-norm bound for the inverse map `(retractionQuotEquiv ...).symm`:
`‖(retractionQuotEquiv ...).symm‖ ≤ ‖E_θ‖`. -/
theorem opNorm_retractionQuotEquiv_symm_le (θ : ℝ) (R₀ : A₀ →L[ℂ] B₀) (R₁ : A₁ →L[ℂ] B₁)
    (E₀ : B₀ →L[ℂ] A₀) (E₁ : B₁ →L[ℂ] A₁)
    (hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀)
    (hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁)
    (hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x)))
    (hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))) :
    ‖((retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE).symm :
        B.ComplexMethodSpace θ →L[ℂ] (A.ComplexMethodSpace θ ⧸ (map θ R₀ R₁ hR).ker))‖ ≤
      ‖map θ E₀ E₁ hE‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦
    norm_retractionQuotEquiv_symm_le y

/-- For `θ ∈ [0, 1]`, `‖retractionQuotEquiv ... q‖ ≤ ‖R₀‖^(1 - θ) * ‖R₁‖^θ * ‖q‖`. -/
theorem norm_retractionQuotEquiv_le_rpow {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    {R₀ : A₀ →L[ℂ] B₀} {R₁ : A₁ →L[ℂ] B₁} {E₀ : B₀ →L[ℂ] A₀} {E₁ : B₁ →L[ℂ] A₁}
    {hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀}
    {hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁}
    {hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))}
    {hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))}
    (q : A.ComplexMethodSpace θ ⧸ (map θ R₀ R₁ hR).ker) :
    ‖retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE q‖ ≤
      ‖R₀‖ ^ (1 - θ) * ‖R₁‖ ^ θ * ‖q‖ :=
  (norm_retractionQuotEquiv_le q).trans
    (mul_le_mul_of_nonneg_right (opNorm_map_le_opNorm R₀ R₁ hR hθ) (norm_nonneg q))

/-- For `θ ∈ [0, 1]`, `‖y‖ ≤ ‖R₀‖^(1 - θ) * ‖R₁‖^θ * ‖(retractionQuotEquiv ...).symm y‖`. -/
theorem norm_le_rpow_mul_retractionQuotEquiv_symm {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    {R₀ : A₀ →L[ℂ] B₀} {R₁ : A₁ →L[ℂ] B₁} {E₀ : B₀ →L[ℂ] A₀} {E₁ : B₁ →L[ℂ] A₁}
    {hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀}
    {hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁}
    {hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))}
    {hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))}
    (y : B.ComplexMethodSpace θ) :
    ‖y‖ ≤ ‖R₀‖ ^ (1 - θ) * ‖R₁‖ ^ θ *
      ‖(retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE).symm y‖ :=
  (norm_le_opNorm_mul_retractionQuotEquiv_symm y).trans
    (mul_le_mul_of_nonneg_right (opNorm_map_le_opNorm R₀ R₁ hR hθ) (norm_nonneg _))

/-- For `θ ∈ [0, 1]`, `‖(retractionQuotEquiv ...).symm y‖ ≤ ‖E₀‖^(1 - θ) * ‖E₁‖^θ * ‖y‖`. -/
theorem norm_retractionQuotEquiv_symm_le_rpow {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    {R₀ : A₀ →L[ℂ] B₀} {R₁ : A₁ →L[ℂ] B₁} {E₀ : B₀ →L[ℂ] A₀} {E₁ : B₁ →L[ℂ] A₁}
    {hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀}
    {hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁}
    {hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))}
    {hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))}
    (y : B.ComplexMethodSpace θ) :
    ‖(retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE).symm y‖ ≤
      ‖E₀‖ ^ (1 - θ) * ‖E₁‖ ^ θ * ‖y‖ :=
  (norm_retractionQuotEquiv_symm_le y).trans
    (mul_le_mul_of_nonneg_right (opNorm_map_le_opNorm E₀ E₁ hE hθ) (norm_nonneg y))

/-- Exact infimum formula for the quotient norm under `retractionQuotEquiv`:
`‖(retractionQuotEquiv ...).symm y‖ = sInf (norm '' {x | R_θ x = y})`. -/
theorem norm_retractionQuotEquiv_symm_eq_sInf {θ : ℝ} {R₀ : A₀ →L[ℂ] B₀} {R₁ : A₁ →L[ℂ] B₁}
    {E₀ : B₀ →L[ℂ] A₀} {E₁ : B₁ →L[ℂ] A₁}
    {hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀}
    {hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁}
    {hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))}
    {hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))}
    (y : B.ComplexMethodSpace θ) :
    ‖(retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE).symm y‖ =
      sInf (norm '' {x : A.ComplexMethodSpace θ | map θ R₀ R₁ hR x = y}) := by
  let e := retractionQuotEquiv θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE
  have hfiber : ∀ x : A.ComplexMethodSpace θ,
      (map θ R₀ R₁ hR).ker.mkQL x = e.symm y ↔ map θ R₀ R₁ hR x = y := fun x ↦ by
    constructor
    · intro hx
      have h := congrArg e hx
      rw [e.apply_symm_apply] at h
      exact h
    · intro hx
      apply e.injective
      rw [e.apply_symm_apply]
      exact hx
  have hnonempty : (norm '' {x : A.ComplexMethodSpace θ | map θ R₀ R₁ hR x = y}).Nonempty :=
    ⟨‖map θ E₀ E₁ hE y‖, map θ E₀ E₁ hE y,
      DFunLike.congr_fun (retraction_comp_coretraction θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE) y, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hnonempty ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← (hfiber x).2 hx]
    exact Submodule.Quotient.norm_mk_le _ x
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x, hx, hlt⟩ := QuotientAddGroup.norm_lt_iff.1 (lt_add_of_pos_right ‖e.symm y‖ hε)
    have hx' : map θ R₀ R₁ hR x = y := (hfiber x).1 hx
    have hle : sInf (norm '' {x : A.ComplexMethodSpace θ | map θ R₀ R₁ hR x = y}) ≤ ‖x‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx', rfl⟩
    exact hle.trans hlt.le

/-- **Two-sided retraction norm equivalence**: for every `y : B.ComplexMethodSpace θ`,
`‖y‖ ≤ ‖R_θ‖ * sInf (norm '' {x | R_θ x = y})` and there exists `x` with `R_θ x = y` and
`‖x‖ ≤ ‖E_θ‖ * ‖y‖`. -/
theorem retraction_norm_equiv {θ : ℝ} {R₀ : A₀ →L[ℂ] B₀} {R₁ : A₁ →L[ℂ] B₁}
    (E₀ : B₀ →L[ℂ] A₀) (E₁ : B₁ →L[ℂ] A₁)
    (hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀)
    (hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁)
    {hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))}
    (hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y)))
    (y : B.ComplexMethodSpace θ) :
    ‖y‖ ≤ ‖map θ R₀ R₁ hR‖ *
        sInf (norm '' {x : A.ComplexMethodSpace θ | map θ R₀ R₁ hR x = y}) ∧
      ∃ x : A.ComplexMethodSpace θ, map θ R₀ R₁ hR x = y ∧ ‖x‖ ≤ ‖map θ E₀ E₁ hE‖ * ‖y‖ := by
  refine ⟨?_, ⟨map θ E₀ E₁ hE y,
    DFunLike.congr_fun (retraction_comp_coretraction θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE) y,
    (map θ E₀ E₁ hE).le_opNorm y⟩⟩
  rw [← norm_retractionQuotEquiv_symm_eq_sInf (E₀ := E₀) (E₁ := E₁)
    (hRE₀ := hRE₀) (hRE₁ := hRE₁) (hE := hE)]
  exact norm_le_opNorm_mul_retractionQuotEquiv_symm y

/-- Endpoint-exponent form of `retraction_norm_equiv` for `θ ∈ [0, 1]`. -/
theorem retraction_norm_equiv_rpow {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    {R₀ : A₀ →L[ℂ] B₀} {R₁ : A₁ →L[ℂ] B₁} (E₀ : B₀ →L[ℂ] A₀) (E₁ : B₁ →L[ℂ] A₁)
    (hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀)
    (hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁)
    {hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))}
    (hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y)))
    (y : B.ComplexMethodSpace θ) :
    ‖y‖ ≤ ‖R₀‖ ^ (1 - θ) * ‖R₁‖ ^ θ *
        sInf (norm '' {x : A.ComplexMethodSpace θ | map θ R₀ R₁ hR x = y}) ∧
      ∃ x : A.ComplexMethodSpace θ, map θ R₀ R₁ hR x = y ∧
        ‖x‖ ≤ ‖E₀‖ ^ (1 - θ) * ‖E₁‖ ^ θ * ‖y‖ := by
  obtain ⟨hlow, x, hx_eq, hx_le⟩ := retraction_norm_equiv E₀ E₁ hRE₀ hRE₁ hE y
  refine ⟨hlow.trans (mul_le_mul_of_nonneg_right (opNorm_map_le_opNorm R₀ R₁ hR hθ) ?_),
    ⟨x, hx_eq, hx_le.trans (mul_le_mul_of_nonneg_right (opNorm_map_le_opNorm E₀ E₁ hE hθ)
      (norm_nonneg y))⟩⟩
  exact Real.sInf_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _

/-- The composite `E_θ ∘ R_θ` is a continuous linear projection (idempotent) on
`A.ComplexMethodSpace θ`. -/
theorem coretraction_comp_retraction_idempotent (θ : ℝ) (R₀ : A₀ →L[ℂ] B₀) (R₁ : A₁ →L[ℂ] B₁)
    (E₀ : B₀ →L[ℂ] A₀) (E₁ : B₁ →L[ℂ] A₁)
    (hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀)
    (hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁)
    (hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x)))
    (hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))) :
    let P := (map θ E₀ E₁ hE).comp (map θ R₀ R₁ hR)
    P.comp P = P := by
  ext u
  have hid := DFunLike.congr_fun
    (retraction_comp_coretraction θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE) (map θ R₀ R₁ hR u)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid ⊢
  rw [hid]

/-- The coretraction `E_θ` identifies `B.ComplexMethodSpace θ` continuously linearly with its
range inside `A.ComplexMethodSpace θ`. -/
def coretractionRangeEquiv (θ : ℝ) (R₀ : A₀ →L[ℂ] B₀) (R₁ : A₁ →L[ℂ] B₁)
    (E₀ : B₀ →L[ℂ] A₀) (E₁ : B₁ →L[ℂ] A₁)
    (hRE₀ : R₀.comp E₀ = ContinuousLinearMap.id ℂ B₀)
    (hRE₁ : R₁.comp E₁ = ContinuousLinearMap.id ℂ B₁)
    (hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x)))
    (hE : ∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))) :
    B.ComplexMethodSpace θ ≃L[ℂ] LinearMap.range (map θ E₀ E₁ hE).toLinearMap :=
  let Rθ := map θ R₀ R₁ hR
  let Eθ := map θ E₀ E₁ hE
  let fwd : B.ComplexMethodSpace θ →L[ℂ] LinearMap.range Eθ.toLinearMap :=
    Eθ.codRestrict (LinearMap.range Eθ.toLinearMap) (fun y ↦ ⟨y, rfl⟩)
  let bwd : LinearMap.range Eθ.toLinearMap →L[ℂ] B.ComplexMethodSpace θ :=
    Rθ.comp (LinearMap.range Eθ.toLinearMap).subtypeL
  { fwd.toLinearMap with
    invFun := bwd
    left_inv := fun y ↦
      DFunLike.congr_fun (retraction_comp_coretraction θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE) y
    right_inv := fun ⟨x, y, hy⟩ ↦ by
      refine Subtype.ext ?_
      have hid : Rθ (Eθ y) = y :=
        DFunLike.congr_fun (retraction_comp_coretraction θ R₀ R₁ E₀ E₁ hRE₀ hRE₁ hR hE) y
      change Eθ (Rθ x) = x
      rw [← hy]
      exact congrArg Eθ hid
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

end Retraction

/-! ### Concrete and Sharpness Witnesses -/

section Witnesses

private theorem prod_inl_compat_ret {X₀ X₁ V Y₀ Y₁ W : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
    [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W]
    {C : CompatibleCouple ℂ X₀ X₁ V} {D : CompatibleCouple ℂ Y₀ Y₁ W}
    (x : C.inter) :
    (C.prod D).fstToSum (ContinuousLinearMap.inl ℂ X₀ Y₀ (C.interFst x)) =
      (C.prod D).sndToSum (ContinuousLinearMap.inl ℂ X₁ Y₁ (C.interSnd x)) :=
  (C.prod D).sumSpace_ext (by simp [C.mem_inter_iff.1 x.2])

/-- **Positive product-retraction witness**: projecting `C.prod D` onto the first factor via
`fst` (with coretraction `inl`) yields a quotient equivalence
`((C.prod D).ComplexMethodSpace θ ⧸ (map θ fst fst _).ker) ≃L[ℂ] C.ComplexMethodSpace θ`. -/
def prodFstRetractionQuotEquiv {X₀ X₁ V Y₀ Y₁ W : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
    [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
    (C : CompatibleCouple ℂ X₀ X₁ V) (D : CompatibleCouple ℂ Y₀ Y₁ W) (θ : ℝ) :
    ((C.prod D).ComplexMethodSpace θ ⧸
        (map (C := C.prod D) (D := C) θ (ContinuousLinearMap.fst ℂ X₀ Y₀)
          (ContinuousLinearMap.fst ℂ X₁ Y₁) (fun z ↦ by
            simpa using C.fstToSum_interFst ⟨_, ((mem_prod_inter_iff C D).1 z.2).1⟩)).ker) ≃L[ℂ]
      C.ComplexMethodSpace θ :=
  retractionQuotEquiv (A := C.prod D) (B := C) θ
    (ContinuousLinearMap.fst ℂ X₀ Y₀) (ContinuousLinearMap.fst ℂ X₁ Y₁)
    (ContinuousLinearMap.inl ℂ X₀ Y₀) (ContinuousLinearMap.inl ℂ X₁ Y₁)
    rfl rfl
    (fun z ↦ by simpa using C.fstToSum_interFst ⟨_, ((mem_prod_inter_iff C D).1 z.2).1⟩)
    prod_inl_compat_ret

/-- **Non-vacuous quantitative witness**: for the first-coordinate retraction on
`[ℂ × ℂ, ℂ × ℂ]_{1/2}`, the image of `(3 : ℂ) ∈ [ℂ, ℂ]_{1/2}` under the inverse quotient
equivalence has exact quotient norm `3`. -/
theorem prodReflComplexHalf_retraction_norm_witness :
    let C := CompatibleCouple.refl ℂ ℂ
    let e := prodFstRetractionQuotEquiv C C (1 / 2)
    let y : C.ComplexMethodSpace (1 / 2) :=
      (reflIsometry ℂ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)).symm (3 : ℂ)
    ‖e.symm y‖ = 3 := by
  intro C e y
  have hy : ‖y‖ = 3 := by
    change ‖(reflIsometry ℂ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)).symm (3 : ℂ)‖ = 3
    rw [LinearIsometryEquiv.norm_map]
    norm_num
  have he : e = retractionQuotEquiv (A := C.prod C) (B := C) (1 / 2)
      (ContinuousLinearMap.fst ℂ ℂ ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ)
      (ContinuousLinearMap.inl ℂ ℂ ℂ) (ContinuousLinearMap.inl ℂ ℂ ℂ)
      rfl rfl _ prod_inl_compat_ret := rfl
  have hup : ‖e.symm y‖ ≤ 3 := by
    have h := norm_retractionQuotEquiv_symm_le_rpow (A := C.prod C) (B := C)
      (R₀ := ContinuousLinearMap.fst ℂ ℂ ℂ) (R₁ := ContinuousLinearMap.fst ℂ ℂ ℂ)
      (E₀ := ContinuousLinearMap.inl ℂ ℂ ℂ) (E₁ := ContinuousLinearMap.inl ℂ ℂ ℂ)
      (hRE₀ := rfl) (hRE₁ := rfl)
      (hR := fun z ↦ by simpa using C.fstToSum_interFst ⟨_, ((mem_prod_inter_iff C C).1 z.2).1⟩)
      (hE := prod_inl_compat_ret) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) y
    have hinl : ‖ContinuousLinearMap.inl ℂ ℂ ℂ‖ ≤ (1 : ℝ) :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp [Prod.norm_def]
    have hp : ‖ContinuousLinearMap.inl ℂ ℂ ℂ‖ ^ (1 - (1 / 2 : ℝ)) *
        ‖ContinuousLinearMap.inl ℂ ℂ ℂ‖ ^ (1 / 2 : ℝ) ≤ 1 := by
      calc ‖ContinuousLinearMap.inl ℂ ℂ ℂ‖ ^ (1 - (1 / 2 : ℝ)) *
            ‖ContinuousLinearMap.inl ℂ ℂ ℂ‖ ^ (1 / 2 : ℝ)
          ≤ (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (1 : ℝ) ^ (1 / 2 : ℝ) := by gcongr
        _ = 1 := by norm_num
    calc ‖e.symm y‖
        ≤ ‖ContinuousLinearMap.inl ℂ ℂ ℂ‖ ^ (1 - (1 / 2 : ℝ)) *
            ‖ContinuousLinearMap.inl ℂ ℂ ℂ‖ ^ (1 / 2 : ℝ) * ‖y‖ := by
          simpa [he] using h
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg y)
      _ = 3 := by rw [one_mul, hy]
  have hlow : 3 ≤ ‖e.symm y‖ := by
    have h := norm_le_rpow_mul_retractionQuotEquiv_symm (A := C.prod C) (B := C)
      (R₀ := ContinuousLinearMap.fst ℂ ℂ ℂ) (R₁ := ContinuousLinearMap.fst ℂ ℂ ℂ)
      (E₀ := ContinuousLinearMap.inl ℂ ℂ ℂ) (E₁ := ContinuousLinearMap.inl ℂ ℂ ℂ)
      (hRE₀ := rfl) (hRE₁ := rfl)
      (hR := fun z ↦ by simpa using C.fstToSum_interFst ⟨_, ((mem_prod_inter_iff C C).1 z.2).1⟩)
      (hE := prod_inl_compat_ret) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) y
    have hfst : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ (1 : ℝ) :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simpa using norm_fst_le p
    have hp : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ^ (1 - (1 / 2 : ℝ)) *
        ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ^ (1 / 2 : ℝ) ≤ 1 := by
      calc ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ^ (1 - (1 / 2 : ℝ)) *
            ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ^ (1 / 2 : ℝ)
          ≤ (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (1 : ℝ) ^ (1 / 2 : ℝ) := by gcongr
        _ = 1 := by norm_num
    calc (3 : ℝ) = ‖y‖ := hy.symm
      _ ≤ ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ^ (1 - (1 / 2 : ℝ)) *
            ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ^ (1 / 2 : ℝ) * ‖e.symm y‖ := by
          simpa [he] using h
      _ ≤ 1 * ‖e.symm y‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = ‖e.symm y‖ := one_mul _
  exact le_antisymm hup hlow

/-- **Sharpness witness**: compatibility of the coretraction `(E₀, E₁)` on `B.inter` cannot be
omitted. Taking `A` to be `(ℂ, ℂ)` embedded orthogonally into `ℂ × ℂ` via `(inl, inr)`,
`B = refl ℂ ℂ`, and `R₀ = R₁ = E₀ = E₁ = id`, all endpoint identities `Rᵢ ∘ Eᵢ = id` and
retraction compatibility `hR` hold, yet `hE` fails, `A.ComplexMethodSpace (1/2)` is trivial,
`B.ComplexMethodSpace (1/2)` is nontrivial, and `map (1/2) R₀ R₁ hR` fails to be surjective. -/
theorem exists_retraction_not_surjective_of_incompat :
    ∃ (A : CompatibleCouple ℂ ℂ ℂ (ℂ × ℂ)) (B : CompatibleCouple ℂ ℂ ℂ ℂ)
      (R₀ R₁ E₀ E₁ : ℂ →L[ℂ] ℂ)
      (hR : ∀ x : A.inter, B.fstToSum (R₀ (A.interFst x)) = B.sndToSum (R₁ (A.interSnd x))),
      R₀.comp E₀ = ContinuousLinearMap.id ℂ ℂ ∧
        R₁.comp E₁ = ContinuousLinearMap.id ℂ ℂ ∧
        ¬ (∀ y : B.inter, A.fstToSum (E₀ (B.interFst y)) = A.sndToSum (E₁ (B.interSnd y))) ∧
        Subsingleton (A.ComplexMethodSpace (1 / 2)) ∧
        Nontrivial (B.ComplexMethodSpace (1 / 2)) ∧
        ¬ Function.Surjective (map (C := A) (D := B) (1 / 2) R₀ R₁ hR) := by
  let A : CompatibleCouple ℂ ℂ ℂ (ℂ × ℂ) :=
    { embed₀ := ContinuousLinearMap.inl ℂ ℂ ℂ
      embed₁ := ContinuousLinearMap.inr ℂ ℂ ℂ
      embed₀_injective := fun _ _ h ↦ congrArg Prod.fst h
      embed₁_injective := fun _ _ h ↦ congrArg Prod.snd h }
  let B : CompatibleCouple ℂ ℂ ℂ ℂ := CompatibleCouple.refl ℂ ℂ
  let I : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
  have hR : ∀ x : A.inter, B.fstToSum (I (A.interFst x)) = B.sndToSum (I (A.interSnd x)) := by
    intro x
    have hx := A.embed₀_interFst x
    have hfst : A.interFst x = 0 := by
      have h1 := congrArg Prod.fst hx
      simpa [A] using h1
    have hsnd : A.interSnd x = 0 := by
      have h2 := congrArg Prod.snd hx
      simpa [A] using h2.symm
    simp [hfst, hsnd]
  have hnot_E :
      ¬ (∀ y : B.inter, A.fstToSum (I (B.interFst y)) = A.sndToSum (I (B.interSnd y))) := by
    intro h
    let y : B.inter := ⟨(1, 1), by simp [B]⟩
    have hy := congrArg A.sumSpaceEmbed (h y)
    have hy' : ((1 : ℂ), (0 : ℂ)) = (0, 1) := by
      simp [A, I, y] at hy
    exact one_ne_zero (congrArg Prod.fst hy')
  have hsub : Subsingleton (A.ComplexMethodSpace (1 / 2)) := by
    refine ⟨fun u v ↦ ?_⟩
    suffices hzero : ∀ w : A.ComplexMethodSpace (1 / 2), w = 0 by
      rw [hzero u, hzero v]
    intro w
    obtain ⟨g, rfl⟩ := mk_surjective w
    ext
    have hF := A.isStripFunction_stripFunction g
    let L₁ : A.SumSpace →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp A.sumSpaceEmbed
    let L₂ : A.SumSpace →L[ℂ] ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp A.sumSpaceEmbed
    let Φ₁ : ℂ → ℂ := fun z ↦ L₁ (A.stripFunction g z)
    let Φ₂ : ℂ → ℂ := fun z ↦ L₂ (A.stripFunction g z)
    have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ verticalClosedStrip 0 1 := by
      simp only [verticalClosedStrip, mem_preimage, mem_Icc, ofReal_div, ofReal_one, ofReal_ofNat]
      norm_num
    obtain ⟨M, hM⟩ := hF.exists_norm_le
    have hB₁ : BddAbove ((norm ∘ Φ₁) '' verticalClosedStrip 0 1) := by
      refine ⟨‖L₁‖ * M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (L₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _))
    have hB₂ : BddAbove ((norm ∘ Φ₂) '' verticalClosedStrip 0 1) := by
      refine ⟨‖L₂‖ * M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (L₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _))
    have h1 : ‖Φ₁ ((1 / 2 : ℝ) : ℂ)‖ ≤ 0 := by
      have h3 := norm_le_interp_of_mem_verticalClosedStrip₀₁' (a := ‖L₁‖ * M) (b := 0) Φ₁ hhalf
        (L₁.differentiable.comp_diffContOnCl hF.diffContOnCl) hB₁
        (fun z hz ↦ by
          have hz_mem : z ∈ verticalClosedStrip 0 1 := by
            simp only [verticalClosedStrip, mem_preimage, mem_Icc]
            have hz0 : z.re = 0 := hz
            constructor <;> linarith
          exact (L₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM z hz_mem) (norm_nonneg _)))
        (fun z hz ↦ by
          have hz1 : z.re = 1 := hz
          dsimp only [Φ₁, L₁]
          rw [← re_add_im z, hz1, ofReal_one, hF.apply_one_add_mul_I]
          simp [A])
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using h3
    have h2 : ‖Φ₂ ((1 / 2 : ℝ) : ℂ)‖ ≤ 0 := by
      have h3 := norm_le_interp_of_mem_verticalClosedStrip₀₁' (a := 0) (b := ‖L₂‖ * M) Φ₂ hhalf
        (L₂.differentiable.comp_diffContOnCl hF.diffContOnCl) hB₂
        (fun z hz ↦ by
          have hz0 : z.re = 0 := hz
          dsimp only [Φ₂, L₂]
          rw [← re_add_im z, hz0, ofReal_zero, zero_add, hF.apply_mul_I]
          simp [A])
        (fun z hz ↦ by
          have hz_mem : z ∈ verticalClosedStrip 0 1 := by
            simp only [verticalClosedStrip, mem_preimage, mem_Icc]
            have hz1 : z.re = 1 := hz
            constructor <;> linarith
          exact (L₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM z hz_mem) (norm_nonneg _)))
      exact h3.trans_eq (by norm_num [Real.zero_rpow])
    have h1' : Φ₁ ((1 / 2 : ℝ) : ℂ) = 0 := norm_le_zero_iff.mp h1
    have h2' : Φ₂ ((1 / 2 : ℝ) : ℂ) = 0 := norm_le_zero_iff.mp h2
    have hpair : A.sumSpaceEmbed (toSum (mk (C := A) (1 / 2) g)) = 0 := by
      rw [toSum_mk, stripEval_apply]
      exact Prod.ext h1' h2'
    apply A.sumSpace_ext
    simpa using hpair
  have hnontriv : Nontrivial (B.ComplexMethodSpace (1 / 2)) :=
    (reflIsometry ℂ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)).symm.injective.nontrivial
  have hnot_surj : ¬ Function.Surjective (map (C := A) (D := B) (1 / 2) I I hR) := by
    intro hsurj
    obtain ⟨y, hy⟩ := exists_ne (0 : B.ComplexMethodSpace (1 / 2))
    obtain ⟨x, hx⟩ := hsurj y
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, map_zero] at hx
    exact hy hx.symm
  exact ⟨A, B, I, I, I, I, hR, rfl, rfl, hnot_E, hsub, hnontriv, hnot_surj⟩

end Witnesses

end TauCeti.CompatibleCouple.ComplexMethodSpace
