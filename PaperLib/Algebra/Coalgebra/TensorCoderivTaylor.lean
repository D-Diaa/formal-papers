module

public import TauCeti.Algebra.Module.GradedModule.Trivial
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Taylor

import PaperLib.LinearAlgebra.TensorCoalgebra.InfinitesimalCoderiv.Coderivation
import PaperLib.LinearAlgebra.TensorCoalgebra.InfinitesimalCoderiv.Infinitesimal

/-!
# Full Taylor Correspondence for Curved `ℤ`-Graded Coderivations

This module constructs the `K`-submodule `TensorWords.gradedCoderivations` of all curved
`q`-twisted `ℤ`-graded coderivations on `TauCeti.TensorWords K M` and the curvature coderivation
`TensorWords.curvatureGradedCoderiv`, proves the canonical curvature-plus-uncurved
splitting and full Taylor `K`-linear equivalences `TensorWords.curvedGradedCoderivEquivProd`
and `TensorWords.curvedGradedCoderivEquivTaylor`, and provides a `[Nontrivial]` strict
containment witness over `ℤ`.

## Main declarations

- `TensorWords.gradedCoderivations`, `TensorWords.gradedCoderivations_def`,
  `TensorWords.mem_gradedCoderivations`,
  `TensorWords.coaugmentationPreservingGradedCoderivations_le`: submodule of curved
  `q`-twisted graded coderivations and inclusion of coaugmentation-preserving coderivations.
- `TensorWords.curvatureGradedCoderiv`, `TensorWords.curvatureGradedCoderiv_def`,
  `TensorWords.curvatureGradedCoderiv_apply`,
  `TensorWords.curvatureGradedCoderiv_one`,
  `TensorWords.letter_reducedProjection_curvatureGradedCoderiv`,
  `TensorWords.letter_comp_reducedProjection_comp_curvatureGradedCoderiv`,
  `TensorWords.isGradedCoderivation_curvatureGradedCoderiv`: curvature coderivation,
  single-letter projection, and twisted co-Leibniz identity.
- `TensorWords.IsGradedCoderivation.apply_one_eq`,
  `TensorWords.IsGradedCoderivation.eq_curvatureGradedCoderiv_add_extendReduced`,
  `TensorWords.curvedGradedCoderivEquivProd`,
  `TensorWords.curvedGradedCoderivEquivProd_def`,
  `TensorWords.curvedGradedCoderivEquivProd_apply_fst`,
  `TensorWords.curvedGradedCoderivEquivProd_apply_snd`,
  `TensorWords.curvedGradedCoderivEquivProd_symm_apply`,
  `TensorWords.curvedGradedCoderivEquivTaylor`,
  `TensorWords.curvedGradedCoderivEquivTaylor_apply`,
  `TensorWords.curvedGradedCoderivEquivTaylor_symm_apply`: canonical splitting and full
  Taylor `K`-linear equivalences.
- `TensorWords.coaugmentationPreservingGradedCoderivations_lt_int`: `[Nontrivial]` strict
  inclusion witness on `TauCeti.TensorWords ℤ ℤ`.
-/

public section

open WithConv TauCeti TauCeti.TensorWords

namespace TensorWords

/-! ### 1. Curved `ℤ`-graded coderivations and full Taylor correspondence -/

section CurvedGradedCoderiv

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
variable (G : InternalGrading K M ℤ) (q : ℤ)

/-- The `K`-submodule of all `q`-twisted graded coderivations `b : TensorWords K M →ₗ[K]
TensorWords K M` (without requiring `b 1 = 0`). -/
noncomputable def gradedCoderivations :
    Submodule K (TensorWords K M →ₗ[K] TensorWords K M) where
  carrier := {b | IsGradedCoderivation G q b}
  zero_mem' := by rw [Set.mem_ofPred_eq, isGradedCoderivation_iff]; simp
  add_mem' hb hc := by
    rw [Set.mem_ofPred_eq] at hb hc ⊢
    rw [isGradedCoderivation_iff]
    refine LinearMap.ext fun w ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
      hb.deconcatenation_apply, hc.deconcatenation_apply,
      LinearMap.rTensor_add, LinearMap.lTensor_add]
    abel
  smul_mem' r b hb := by
    rw [Set.mem_ofPred_eq] at hb ⊢
    rw [isGradedCoderivation_iff]
    refine LinearMap.ext fun w ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      map_smul, hb.deconcatenation_apply, LinearMap.rTensor_smul, LinearMap.lTensor_smul, smul_add]

/-- Definitional carrier of `TensorWords.gradedCoderivations`. -/
theorem gradedCoderivations_def :
    (gradedCoderivations G q : Set (TensorWords K M →ₗ[K] TensorWords K M)) =
      {b | IsGradedCoderivation G q b} := (rfl)

/-- Membership characterization for `TensorWords.gradedCoderivations G q`. -/
@[simp, grind =]
theorem mem_gradedCoderivations (b : TensorWords K M →ₗ[K] TensorWords K M) :
    b ∈ gradedCoderivations G q ↔ IsGradedCoderivation G q b := Iff.rfl

/-- Every coaugmentation-preserving `q`-twisted graded coderivation lies in
`gradedCoderivations G q`. -/
theorem coaugmentationPreservingGradedCoderivations_le :
    coaugmentationPreservingGradedCoderivations G q ≤ gradedCoderivations G q :=
  fun b hb ↦ (mem_gradedCoderivations G q b).2
    ((mem_coaugmentationPreservingGradedCoderivations G q b).1 hb).1

/-- The curvature coderivation `b^{curv}_{G, q} : M →ₗ[K] (TensorWords K M →ₗ[K] TensorWords K M)`
sending `m₀ : M` to `w ↦ ∑_{(w)} τ_q(w_{(1)}) * ι_M(m₀) * w_{(2)}`. -/
noncomputable def curvatureGradedCoderiv :
    M →ₗ[K] (TensorWords K M →ₗ[K] TensorWords K M) where
  toFun m₀ :=
    LinearMap.mul' K (TensorWords K M) ∘ₗ
      TensorProduct.map (map (G.koszulTwist q))
        (LinearMap.mulLeft K (reducedInclusion K M (ReducedTensorWords.ofLetter K M m₀))) ∘ₗ
      deconcatenation K M
  map_add' m₁ m₂ := LinearMap.ext fun w ↦ by
    have hm :
        LinearMap.mulLeft K (reducedInclusion K M (ReducedTensorWords.ofLetter K M (m₁ + m₂))) =
          LinearMap.mulLeft K (reducedInclusion K M (ReducedTensorWords.ofLetter K M m₁)) +
            LinearMap.mulLeft K (reducedInclusion K M (ReducedTensorWords.ofLetter K M m₂)) :=
      LinearMap.ext fun z ↦ by
        rw [map_add, map_add, LinearMap.mulLeft_apply, LinearMap.add_apply,
          LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, add_mul]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hm, TensorProduct.map_add_right, LinearMap.add_apply, map_add]
  map_smul' r m₀ := LinearMap.ext fun w ↦ by
    have hm :
        LinearMap.mulLeft K (reducedInclusion K M (ReducedTensorWords.ofLetter K M (r • m₀))) =
          r • LinearMap.mulLeft K (reducedInclusion K M (ReducedTensorWords.ofLetter K M m₀)) :=
      LinearMap.ext fun z ↦ by
        rw [map_smul, map_smul, LinearMap.mulLeft_apply, LinearMap.smul_apply,
          LinearMap.mulLeft_apply, smul_mul_assoc]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, hm, TensorProduct.map_smul_right,
      LinearMap.smul_apply, map_smul]

/-- Definitional formula for `TensorWords.curvatureGradedCoderiv`. -/
theorem curvatureGradedCoderiv_def (m₀ : M) :
    curvatureGradedCoderiv G q m₀ =
      LinearMap.mul' K (TensorWords K M) ∘ₗ
        TensorProduct.map (map (G.koszulTwist q))
          (LinearMap.mulLeft K (reducedInclusion K M (ReducedTensorWords.ofLetter K M m₀))) ∘ₗ
        deconcatenation K M := (rfl)

/-- Pointwise formula for `TensorWords.curvatureGradedCoderiv` on `w : TensorWords K M`. -/
theorem curvatureGradedCoderiv_apply (m₀ : M) (w : TensorWords K M) :
    curvatureGradedCoderiv G q m₀ w =
      LinearMap.mul' K (TensorWords K M)
        (TensorProduct.map (map (G.koszulTwist q))
          (LinearMap.mulLeft K (reducedInclusion K M (ReducedTensorWords.ofLetter K M m₀)))
          (deconcatenation K M w)) := (rfl)

/-- Evaluating `curvatureGradedCoderiv G q m₀` on the empty word `1` returns `ι_M(m₀)`. -/
@[simp, grind =]
theorem curvatureGradedCoderiv_one (m₀ : M) :
    curvatureGradedCoderiv G q m₀ 1 =
      reducedInclusion K M (ReducedTensorWords.ofLetter K M m₀) := by
  rw [curvatureGradedCoderiv_apply, deconcatenation_one]
  simp only [TensorProduct.map_tmul, TauCeti.TensorWords.map_one, LinearMap.mulLeft_apply,
    mul_one, LinearMap.mul'_apply, one_mul]

private noncomputable def koszulTwistCoalgHom : TensorWords K M →ₗc[K] TensorWords K M where
  toLinearMap := map (G.koszulTwist q)
  counit_comp := counit_comp_map (G.koszulTwist q)
  map_comp_comul := (deconcatenation_natural (G.koszulTwist q)).symm

private lemma curvatureGradedCoderiv_eq_coderivAlongLift (m₀ : M) :
    curvatureGradedCoderiv G q m₀ =
      coderivAlongLift (koszulTwistCoalgHom G q) (CoalgHom.id K (TensorWords K M))
        (LinearMap.toSpanSingleton K M m₀ ∘ₗ counit K M) := by
  let ιm : TensorWords K M := reducedInclusion K M (ReducedTensorWords.ofLetter K M m₀)
  have hmul :
      toConv ((reducedInclusion K M ∘ₗ ReducedTensorWords.ofLetter K M) ∘ₗ
          (LinearMap.toSpanSingleton K M m₀ ∘ₗ counit K M)) *
        toConv (CoalgHom.id K (TensorWords K M)).toLinearMap =
      toConv (LinearMap.mulLeft K ιm) := by
    apply WithConv.ext; apply LinearMap.ext; intro w
    let rep := Coalgebra.Repr.arbitrary K w
    rw [rep.convMul_apply]
    have hterm (i : _) :
        ((reducedInclusion K M ∘ₗ ReducedTensorWords.ofLetter K M) ∘ₗ
          (LinearMap.toSpanSingleton K M m₀ ∘ₗ counit K M)) (rep.left i) *
          (CoalgHom.id K (TensorWords K M)).toLinearMap (rep.right i) =
        ιm * (Coalgebra.counit (R := K) (rep.left i) • rep.right i) := by
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul,
        smul_mul_assoc, mul_smul_comm]; rfl
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, Coalgebra.sum_counit_smul rep]
    rfl
  have hconv : toConv (curvatureGradedCoderiv G q m₀) =
      toConv (coderivAlongLift (koszulTwistCoalgHom G q) (CoalgHom.id K (TensorWords K M))
        (LinearMap.toSpanSingleton K M m₀ ∘ₗ counit K M)) := by
    rw [toConv_coderivAlongLift, mul_assoc, hmul]
    rfl
  exact congrArg WithConv.ofConv hconv

/-- Projecting `curvatureGradedCoderiv G q m₀ w` onto single letters yields `counit K M w • m₀`. -/
@[simp, grind =]
theorem letter_reducedProjection_curvatureGradedCoderiv (m₀ : M) (w : TensorWords K M) :
    ReducedTensorWords.letter K M (reducedProjection K M (curvatureGradedCoderiv G q m₀ w)) =
      counit K M w • m₀ := by
  rw [curvatureGradedCoderiv_eq_coderivAlongLift, letter_reducedProjection_coderivAlongLift_apply]
  rfl

/-- Operator form of single-letter projection on `curvatureGradedCoderiv G q m₀`:
`π_M ∘ b^{curv}_{G, q}(m₀) = toSpanSingleton m₀ ∘ ε`. -/
@[simp]
theorem letter_comp_reducedProjection_comp_curvatureGradedCoderiv (m₀ : M) :
    (ReducedTensorWords.letter K M ∘ₗ reducedProjection K M) ∘ₗ curvatureGradedCoderiv G q m₀ =
      LinearMap.toSpanSingleton K M m₀ ∘ₗ counit K M :=
  LinearMap.ext fun w ↦ letter_reducedProjection_curvatureGradedCoderiv G q m₀ w

/-- For every `m₀ : M`, `curvatureGradedCoderiv G q m₀` is a `q`-twisted graded coderivation of
`TensorWords K M`. -/
theorem isGradedCoderivation_curvatureGradedCoderiv (m₀ : M) :
    IsGradedCoderivation G q (curvatureGradedCoderiv G q m₀) := by
  rw [curvatureGradedCoderiv_eq_coderivAlongLift, isGradedCoderivation_iff]
  refine LinearMap.ext fun w ↦ ?_
  have hcod := (isCoderivationAlong_coderivAlongLift (koszulTwistCoalgHom G q)
    (CoalgHom.id K (TensorWords K M))
    (LinearMap.toSpanSingleton K M m₀ ∘ₗ counit K M)).comul_apply w
  rw [comul_eq_deconcatenation, add_comm] at hcod
  have hlr : TensorProduct.map (koszulTwistCoalgHom G q).toLinearMap
        (coderivAlongLift (koszulTwistCoalgHom G q) (CoalgHom.id K (TensorWords K M))
          (LinearMap.toSpanSingleton K M m₀ ∘ₗ counit K M)) =
      LinearMap.lTensor (TensorWords K M)
          (coderivAlongLift (koszulTwistCoalgHom G q) (CoalgHom.id K (TensorWords K M))
            (LinearMap.toSpanSingleton K M m₀ ∘ₗ counit K M)) ∘ₗ
        LinearMap.rTensor (TensorWords K M) (map (G.koszulTwist q)) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have hr : TensorProduct.map
        (coderivAlongLift (koszulTwistCoalgHom G q) (CoalgHom.id K (TensorWords K M))
          (LinearMap.toSpanSingleton K M m₀ ∘ₗ counit K M))
        (CoalgHom.id K (TensorWords K M)).toLinearMap =
      LinearMap.rTensor (TensorWords K M)
        (coderivAlongLift (koszulTwistCoalgHom G q) (CoalgHom.id K (TensorWords K M))
          (LinearMap.toSpanSingleton K M m₀ ∘ₗ counit K M)) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, hlr, hr] using hcod

variable {G q} in
/-- Every `q`-twisted graded coderivation `b` of `TensorWords K M` sends the empty word `1` into
`im(ι_M)`, specifically `b 1 = ι_M(π_M(b 1))`. -/
theorem IsGradedCoderivation.apply_one_eq {b : TensorWords K M →ₗ[K] TensorWords K M}
    (hb : IsGradedCoderivation G q b) :
    b 1 = reducedInclusion K M (ReducedTensorWords.ofLetter K M
      (ReducedTensorWords.letter K M (reducedProjection K M (b 1)))) := by
  refine eq_reducedInclusion_ofLetter_of_isSkewPrimitiveElem ⟨hb.counit_apply 1, ?_⟩
  rw [comul_eq_deconcatenation, hb.deconcatenation_apply 1, deconcatenation_one]
  simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TauCeti.TensorWords.map_one]
  exact add_comm _ _

variable {G q} in
/-- Canonical decomposition of any `q`-twisted graded coderivation `b` of `TensorWords K M` into
its curvature coderivation `curvatureGradedCoderiv G q (π_M(b 1))` plus the uncurved extension of
its positive-arity Taylor expansion. -/
theorem IsGradedCoderivation.eq_curvatureGradedCoderiv_add_extendReduced
    {b : TensorWords K M →ₗ[K] TensorWords K M} (hb : IsGradedCoderivation G q b) :
    b = curvatureGradedCoderiv G q
          (ReducedTensorWords.letter K M (reducedProjection K M (b 1))) +
        extendReduced (ReducedTensorWords.gradedCoderiv G
          (ReducedTensorWords.letter K M ∘ₗ restrictReduced b) q) := by
  let : AddCommGroup (TensorWords K M) := inferInstance
  let m₀ := ReducedTensorWords.letter K M (reducedProjection K M (b 1))
  have hb_unc : IsGradedCoderivation G q (b - curvatureGradedCoderiv G q m₀) :=
    (mem_gradedCoderivations G q (b - curvatureGradedCoderiv G q m₀)).1 <|
      (gradedCoderivations G q).sub_mem
        ((mem_gradedCoderivations G q b).2 hb)
        ((mem_gradedCoderivations G q (curvatureGradedCoderiv G q m₀)).2
          (isGradedCoderivation_curvatureGradedCoderiv G q m₀))
  have hb_unc_one : (b - curvatureGradedCoderiv G q m₀) 1 = 0 := by
    rw [LinearMap.sub_apply, curvatureGradedCoderiv_one, sub_eq_zero]
    exact IsGradedCoderivation.apply_one_eq hb
  have hrestrict :
      ReducedTensorWords.letter K M ∘ₗ
          restrictReduced (b - curvatureGradedCoderiv G q m₀) =
        ReducedTensorWords.letter K M ∘ₗ restrictReduced b :=
    LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, restrictReduced_apply, LinearMap.sub_apply, map_sub,
        letter_reducedProjection_curvatureGradedCoderiv, counit_reducedInclusion, zero_smul,
        sub_zero]
  have heq := hb_unc.eq_extendReduced_gradedCoderiv hb_unc_one
  rw [hrestrict] at heq
  exact eq_add_of_sub_eq' heq

/-- `K`-linear equivalence `gradedCoderivations G q ≃ₗ[K] M × (ReducedTensorWords K M →ₗ[K] M)`
splitting every curved `q`-twisted graded coderivation into its arity-`0` curvature element
`π_M(b 1) ∈ M` and its positive-arity Taylor map `π_1 ∘ restrictReduced b`. -/
noncomputable def curvedGradedCoderivEquivProd :
    gradedCoderivations G q ≃ₗ[K] M × (ReducedTensorWords K M →ₗ[K] M) where
  toFun b :=
    (ReducedTensorWords.letter K M (reducedProjection K M (b.val 1)),
      ReducedTensorWords.letter K M ∘ₗ restrictReduced b.val)
  invFun p :=
    ⟨curvatureGradedCoderiv G q p.1 +
        extendReduced (ReducedTensorWords.gradedCoderiv G p.2 q),
      (gradedCoderivations G q).add_mem
        ((mem_gradedCoderivations G q _).2 (isGradedCoderivation_curvatureGradedCoderiv G q p.1))
        ((mem_gradedCoderivations G q _).2
          (isGradedCoderivation_extendReduced
            (ReducedTensorWords.isGradedCoderivation_gradedCoderiv G p.2 q)))⟩
  left_inv b := Subtype.ext
    (IsGradedCoderivation.eq_curvatureGradedCoderiv_add_extendReduced
      ((mem_gradedCoderivations G q b.val).1 b.property)).symm
  right_inv := fun ⟨m₀, F⟩ ↦ Prod.ext
    (by simp)
    (LinearMap.ext fun w ↦ by
      have hF := LinearMap.congr_fun (ReducedTensorWords.letter_comp_gradedCoderiv G F q) w
      simp only [LinearMap.comp_apply, restrictReduced_apply, LinearMap.add_apply, map_add,
        letter_reducedProjection_curvatureGradedCoderiv, counit_reducedInclusion, zero_smul,
        zero_add, extendReduced_reducedInclusion, reducedProjection_reducedInclusion]
      exact hF)
  map_add' _ _ := Prod.ext (by simp) (LinearMap.ext fun _ ↦ by simp)
  map_smul' _ _ := Prod.ext (by simp) (LinearMap.ext fun _ ↦ by simp)

/-- Definitional forward evaluation of `TensorWords.curvedGradedCoderivEquivProd`. -/
theorem curvedGradedCoderivEquivProd_def (b : gradedCoderivations G q) :
    curvedGradedCoderivEquivProd G q b =
      (ReducedTensorWords.letter K M (reducedProjection K M (b.val 1)),
        ReducedTensorWords.letter K M ∘ₗ restrictReduced b.val) := (rfl)

/-- First component (arity-`0` curvature element) of `curvedGradedCoderivEquivProd G q b`. -/
@[simp, grind =]
theorem curvedGradedCoderivEquivProd_apply_fst (b : gradedCoderivations G q) :
    (curvedGradedCoderivEquivProd G q b).1 =
      ReducedTensorWords.letter K M (reducedProjection K M (b.val 1)) := (rfl)

/-- Second component (positive-arity Taylor map) of `curvedGradedCoderivEquivProd G q b`. -/
@[simp, grind =]
theorem curvedGradedCoderivEquivProd_apply_snd (b : gradedCoderivations G q) :
    (curvedGradedCoderivEquivProd G q b).2 =
      ReducedTensorWords.letter K M ∘ₗ restrictReduced b.val := (rfl)

/-- Underlying linear map of the inverse of `curvedGradedCoderivEquivProd G q`, summing the
curvature coderivation of `p.1` with the uncurved extension of the graded coderivation of `p.2`. -/
@[simp, grind =]
theorem curvedGradedCoderivEquivProd_symm_apply
    (p : M × (ReducedTensorWords K M →ₗ[K] M)) :
    ((curvedGradedCoderivEquivProd G q).symm p).val =
      curvatureGradedCoderiv G q p.1 +
        extendReduced (ReducedTensorWords.gradedCoderiv G p.2 q) := (rfl)

/-- Full Taylor `K`-linear equivalence `gradedCoderivations G q ≃ₗ[K] (TensorWords K M →ₗ[K] M)`
for curved `q`-twisted graded coderivations, with forward map `b ↦ (letter ∘ₗ reducedProjection)
∘ₗ b.val`. -/
noncomputable def curvedGradedCoderivEquivTaylor :
    gradedCoderivations G q ≃ₗ[K] (TensorWords K M →ₗ[K] M) where
  toFun b := (ReducedTensorWords.letter K M ∘ₗ reducedProjection K M) ∘ₗ b.val
  invFun Φ := (curvedGradedCoderivEquivProd G q).symm (Φ 1, Φ ∘ₗ reducedInclusion K M)
  left_inv b := by
    have hp :
        (((ReducedTensorWords.letter K M ∘ₗ reducedProjection K M) ∘ₗ b.val) 1,
          ((ReducedTensorWords.letter K M ∘ₗ reducedProjection K M) ∘ₗ b.val) ∘ₗ
            reducedInclusion K M) = curvedGradedCoderivEquivProd G q b :=
      Prod.ext rfl (LinearMap.ext fun w ↦ by simp [restrictReduced_apply])
    exact (congrArg (curvedGradedCoderivEquivProd G q).symm hp).trans
      ((curvedGradedCoderivEquivProd G q).symm_apply_apply b)
  right_inv Φ := LinearMap.ext fun w ↦ by
    have hw := reducedInclusion_reducedProjection_add_algebraMap_counit K M w
    conv_rhs => rw [← hw]
    simp only [curvedGradedCoderivEquivProd_symm_apply, LinearMap.comp_apply,
      LinearMap.add_apply, map_add, letter_reducedProjection_curvatureGradedCoderiv,
      extendReduced_apply, reducedProjection_reducedInclusion]
    have hgrad := LinearMap.congr_fun (ReducedTensorWords.letter_comp_gradedCoderiv G
      (Φ ∘ₗ reducedInclusion K M) q) (reducedProjection K M w)
    simp only [LinearMap.comp_apply] at hgrad
    rw [hgrad, Algebra.algebraMap_eq_smul_one, map_smul, add_comm]
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

/-- Definitional forward map of `TensorWords.curvedGradedCoderivEquivTaylor`. -/
@[simp, grind =]
theorem curvedGradedCoderivEquivTaylor_apply (b : gradedCoderivations G q) :
    curvedGradedCoderivEquivTaylor G q b =
      (ReducedTensorWords.letter K M ∘ₗ reducedProjection K M) ∘ₗ b.val := (rfl)

/-- Underlying linear map of the inverse of `curvedGradedCoderivEquivTaylor G q`, summing the
curvature coderivation of `Φ 1` with the uncurved extension of the graded coderivation of
`Φ ∘ₗ reducedInclusion K M`. -/
@[simp, grind =]
theorem curvedGradedCoderivEquivTaylor_symm_apply (Φ : TensorWords K M →ₗ[K] M) :
    ((curvedGradedCoderivEquivTaylor G q).symm Φ).val =
      curvatureGradedCoderiv G q (Φ 1) +
        extendReduced (ReducedTensorWords.gradedCoderiv G (Φ ∘ₗ reducedInclusion K M) q) := (rfl)

end CurvedGradedCoderiv

/-! ### 2. Non-vacuity and separation witness on `[Nontrivial]` carriers -/

/-- Concrete `[Nontrivial]` curved witness `m₀ = 1` on `TensorWords ℤ ℤ`: for every twist parameter
`q : ℤ` on the trivial degree-zero grading of `ℤ`, `coaugmentationPreservingGradedCoderivations` is
strictly contained in `gradedCoderivations`. -/
theorem coaugmentationPreservingGradedCoderivations_lt_int (q : ℤ) :
    coaugmentationPreservingGradedCoderivations
        (InternalGrading.ofDecomposition (trivialGrading ℤ ℤ)) q <
      gradedCoderivations (InternalGrading.ofDecomposition (trivialGrading ℤ ℤ)) q := by
  set G : InternalGrading ℤ ℤ ℤ := InternalGrading.ofDecomposition (trivialGrading ℤ ℤ)
  refine lt_of_le_of_ne (coaugmentationPreservingGradedCoderivations_le G q) fun heq ↦ ?_
  have hmem : curvatureGradedCoderiv G q (1 : ℤ) ∈ gradedCoderivations G q :=
    (mem_gradedCoderivations G q _).2 (isGradedCoderivation_curvatureGradedCoderiv G q 1)
  rw [← heq, mem_coaugmentationPreservingGradedCoderivations] at hmem
  have h1 := congrArg (fun x : TensorWords ℤ ℤ ↦
    ReducedTensorWords.letter ℤ ℤ (reducedProjection ℤ ℤ x)) hmem.2
  rw [curvatureGradedCoderiv_one, reducedProjection_reducedInclusion,
    ReducedTensorWords.letter_ofLetter, map_zero, map_zero] at h1
  exact one_ne_zero h1

end TensorWords

end
