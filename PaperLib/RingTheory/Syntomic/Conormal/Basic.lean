module

public import Mathlib.RingTheory.Extension.Cotangent.Basic

import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.Stability

/-!
# Split-Retract and Schanuel Invariance of Conormal Modules

This module formalizes split-retract and Schanuel invariance of conormal modules across arbitrary
universe-polymorphic polynomial generator families (Stacks Tag 00S2):

- For arbitrary polynomial generator families `P : Algebra.Generators R S ι` and
  `Q : Algebra.Generators R S κ`, `Q.toExtension.Cotangent` embeds `S`-linearly as a split direct
  summand into `P.toExtension.Cotangent × (κ →₀ S)` via `Algebra.Generators.cotangentSplitInj` and
  `Algebra.Generators.cotangentSplitRetr`.
- Extending a generator family by new variables splits the conormal module as
  `(P.extend v).toExtension.Cotangent ≃ₗ[S] P.toExtension.Cotangent × (κ →₀ S)`
  (`Algebra.Generators.cotangentExtendEquiv`), yielding Schanuel's isomorphism
  `(Q.toExtension.Cotangent × (ι →₀ S)) ≃ₗ[S] (P.toExtension.Cotangent × (κ →₀ S))`
  (`Algebra.Generators.cotangentProdFinsuppEquiv`).
- Projectivity and flatness over `S` (and flatness over `R` when `S` is `R`-flat), as well as
  finite generation and finite presentation when `ι, κ` are finite, are independent of the chosen
  generator family.

## Main declarations

- `Algebra.Generators.cotangentSplitInj`, `Algebra.Generators.cotangentSplitRetr`,
  `Algebra.Generators.cotangentSplitRetr_comp_cotangentSplitInj`,
  `Algebra.Generators.cotangentSplitInj_injective`,
  `Algebra.Generators.cotangentSplitRetr_surjective`
- `Algebra.Generators.toExtend`, `Algebra.Generators.ofExtend`,
  `Algebra.Generators.cotangentExtendEquiv`, `Algebra.Generators.cotangentProdFinsuppEquiv`
- `Algebra.Generators.cotangent_projective_iff`, `Algebra.Generators.cotangent_flat_iff`,
  `Algebra.Generators.cotangent_flat_base_iff`, `Algebra.Generators.cotangent_finite_iff`,
  `Algebra.Generators.cotangent_finitePresentation_iff`
-/

public section

open MvPolynomial TensorProduct

section ModuleRetractHelpers

private lemma flat_prod {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Flat R M] [Module.Flat R N] :
    Module.Flat R (M × N) := by
  rw [Module.Flat.iff_lTensor_injectiveₛ]
  intro P _ _ I
  let e₁ : (M × N) ⊗[R] I ≃ₗ[R] (M ⊗[R] I) × (N ⊗[R] I) :=
    TensorProduct.comm R (M × N) I ≪≫ₗ TensorProduct.prodRight R R I M N ≪≫ₗ
      (TensorProduct.comm R I M).prodCongr (TensorProduct.comm R I N)
  let e₂ : (M × N) ⊗[R] P ≃ₗ[R] (M ⊗[R] P) × (N ⊗[R] P) :=
    TensorProduct.comm R (M × N) P ≪≫ₗ TensorProduct.prodRight R R P M N ≪≫ₗ
      (TensorProduct.comm R P M).prodCongr (TensorProduct.comm R P N)
  have hcomm : e₂.toLinearMap ∘ₗ I.subtype.lTensor (M × N) =
      (I.subtype.lTensor M).prodMap (I.subtype.lTensor N) ∘ₗ e₁.toLinearMap := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | tmul mn i => rfl
  refine Function.Injective.of_comp (f := e₂.toLinearMap) ?_
  rw [← LinearMap.coe_comp, hcomm, LinearMap.coe_comp]
  exact (Prod.map_injective.mpr
    ⟨Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype,
      Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype⟩).comp e₁.injective

private lemma finitePresentation_of_retract {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.FinitePresentation R M] (i : N →ₗ[R] M) (r : M →ₗ[R] N) (hri : r.comp i = .id) :
    Module.FinitePresentation R N := by
  have hr : Function.Surjective r := Function.LeftInverse.surjective (DFunLike.congr_fun hri)
  refine Module.finitePresentation_of_surjective r hr ?_
  have hker : LinearMap.ker r = LinearMap.range (LinearMap.id - i.comp r) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.sub_apply, LinearMap.id_coe,
      id_eq, LinearMap.coe_comp, Function.comp_apply]
    refine ⟨fun hx ↦ ⟨x, by simp [hx]⟩, ?_⟩
    rintro ⟨y, rfl⟩
    have hy : r (i (r y)) = r y := congr($hri (r y))
    rw [map_sub, hy, sub_self]
  rw [hker]
  exact Submodule.fg_range _

private lemma cotangentMap_comp_apply {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {P₁ P₂ P₃ : Algebra.Extension R S} (g : P₂.Hom P₃) (f : P₁.Hom P₂) (x : P₁.Cotangent) :
    Algebra.Extension.Cotangent.map g (Algebra.Extension.Cotangent.map f x) =
      Algebra.Extension.Cotangent.map (g.comp f) x := by
  obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
  rfl

end ModuleRetractHelpers

namespace Algebra.Generators

universe u v w w'

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  {ι : Type w} {κ : Type w'}

/-- Explicit `S`-linear split injection of the conormal module `Q.toExtension.Cotangent` into
`P.toExtension.Cotangent × (κ →₀ S)` for any two polynomial generator families `P` and `Q` of `S`
over `R` (Stacks Tag 00S2). -/
@[expose]
noncomputable def cotangentSplitInj (P : Generators R S ι) (Q : Generators R S κ) :
    Q.toExtension.Cotangent →ₗ[S] P.toExtension.Cotangent × (κ →₀ S) :=
  (Extension.Cotangent.map (Generators.defaultHom Q P).toExtensionHom).prod
    (Q.cotangentSpaceBasis.repr.toLinearMap ∘ₗ Q.toExtension.cotangentComplex)

/-- Defining formula for `Algebra.Generators.cotangentSplitInj`. -/
theorem cotangentSplitInj_def (P : Generators R S ι) (Q : Generators R S κ) :
    P.cotangentSplitInj Q =
      (Extension.Cotangent.map (Generators.defaultHom Q P).toExtensionHom).prod
        (Q.cotangentSpaceBasis.repr.toLinearMap ∘ₗ Q.toExtension.cotangentComplex) :=
  rfl

/-- The first component of `Algebra.Generators.cotangentSplitInj` is the conormal map induced by
`Generators.defaultHom Q P`. -/
@[simp, grind =]
theorem fst_cotangentSplitInj (P : Generators R S ι) (Q : Generators R S κ)
    (x : Q.toExtension.Cotangent) :
    (P.cotangentSplitInj Q x).1 =
      Extension.Cotangent.map (Generators.defaultHom Q P).toExtensionHom x :=
  rfl

/-- The second component of `Algebra.Generators.cotangentSplitInj` records the coordinates of the
naive cotangent differential `Q.toExtension.cotangentComplex x` in `Q.cotangentSpaceBasis`. -/
@[simp, grind =]
theorem snd_cotangentSplitInj (P : Generators R S ι) (Q : Generators R S κ)
    (x : Q.toExtension.Cotangent) :
    (P.cotangentSplitInj Q x).2 =
      Q.cotangentSpaceBasis.repr (Q.toExtension.cotangentComplex x) :=
  rfl

/-- Explicit `S`-linear retraction `P.toExtension.Cotangent × (κ →₀ S) →ₗ[S]
Q.toExtension.Cotangent` left-inverse to `Algebra.Generators.cotangentSplitInj` via
`Extension.Cotangent.map_sub_map`. -/
@[expose]
noncomputable def cotangentSplitRetr (P : Generators R S ι) (Q : Generators R S κ) :
    P.toExtension.Cotangent × (κ →₀ S) →ₗ[S] Q.toExtension.Cotangent :=
  (Extension.Cotangent.map (Generators.defaultHom P Q).toExtensionHom).coprod
    (((Extension.Hom.id Q.toExtension).sub
        ((Generators.defaultHom P Q).toExtensionHom.comp
          (Generators.defaultHom Q P).toExtensionHom)) ∘ₗ
      Q.cotangentSpaceBasis.repr.symm.toLinearMap)

/-- Defining formula for `Algebra.Generators.cotangentSplitRetr`. -/
theorem cotangentSplitRetr_def (P : Generators R S ι) (Q : Generators R S κ) :
    P.cotangentSplitRetr Q =
      (Extension.Cotangent.map (Generators.defaultHom P Q).toExtensionHom).coprod
        (((Extension.Hom.id Q.toExtension).sub
            ((Generators.defaultHom P Q).toExtensionHom.comp
              (Generators.defaultHom Q P).toExtensionHom)) ∘ₗ
          Q.cotangentSpaceBasis.repr.symm.toLinearMap) :=
  rfl

/-- Evaluation of `Algebra.Generators.cotangentSplitRetr` on the left summand `(c, 0)`. -/
@[simp, grind =]
theorem cotangentSplitRetr_inl (P : Generators R S ι) (Q : Generators R S κ)
    (c : P.toExtension.Cotangent) :
    P.cotangentSplitRetr Q (c, 0) =
      Extension.Cotangent.map (Generators.defaultHom P Q).toExtensionHom c := by
  simp [cotangentSplitRetr]

/-- Evaluation of `Algebra.Generators.cotangentSplitRetr` on the right summand `(0, w)`. -/
@[simp, grind =]
theorem cotangentSplitRetr_inr (P : Generators R S ι) (Q : Generators R S κ) (w : κ →₀ S) :
    P.cotangentSplitRetr Q (0, w) =
      ((Extension.Hom.id Q.toExtension).sub
        ((Generators.defaultHom P Q).toExtensionHom.comp
          (Generators.defaultHom Q P).toExtensionHom))
        (Q.cotangentSpaceBasis.repr.symm w) := by
  simp [cotangentSplitRetr]

/-- `Algebra.Generators.cotangentSplitRetr` is an `S`-linear left inverse to
`Algebra.Generators.cotangentSplitInj`. -/
@[simp]
theorem cotangentSplitRetr_comp_cotangentSplitInj (P : Generators R S ι) (Q : Generators R S κ) :
    (P.cotangentSplitRetr Q).comp (P.cotangentSplitInj Q) = LinearMap.id := by
  let f := (Generators.defaultHom Q P).toExtensionHom
  let g := (Generators.defaultHom P Q).toExtensionHom
  have hsub := Extension.Cotangent.map_sub_map (.id Q.toExtension) (g.comp f)
  ext x
  have h2 : ((Extension.Hom.id Q.toExtension).sub (g.comp f))
      (Q.cotangentSpaceBasis.repr.symm
        (Q.cotangentSpaceBasis.repr (Q.toExtension.cotangentComplex x))) =
      Extension.Cotangent.map (.id Q.toExtension) x - Extension.Cotangent.map (g.comp f) x := by
    rw [LinearEquiv.symm_apply_apply]
    exact congr($hsub x).symm
  simp only [cotangentSplitRetr, cotangentSplitInj, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coprod_apply, LinearMap.prod_apply, LinearEquiv.coe_coe, LinearMap.id_coe, id_eq]
  change Extension.Cotangent.map g (Extension.Cotangent.map f x) +
      ((Extension.Hom.id Q.toExtension).sub (g.comp f))
        (Q.cotangentSpaceBasis.repr.symm
          (Q.cotangentSpaceBasis.repr (Q.toExtension.cotangentComplex x))) = x
  rw [cotangentMap_comp_apply g f x, h2, Extension.Cotangent.map_id, LinearMap.id_apply,
    add_sub_cancel]

/-- Pointwise left-inverse identity `P.cotangentSplitRetr Q (P.cotangentSplitInj Q x) = x`. -/
@[simp, grind =]
theorem cotangentSplitRetr_cotangentSplitInj (P : Generators R S ι) (Q : Generators R S κ)
    (x : Q.toExtension.Cotangent) :
    P.cotangentSplitRetr Q (P.cotangentSplitInj Q x) = x :=
  congr($(P.cotangentSplitRetr_comp_cotangentSplitInj Q) x)

/-- The split map `Algebra.Generators.cotangentSplitInj` is injective. -/
theorem cotangentSplitInj_injective (P : Generators R S ι) (Q : Generators R S κ) :
    Function.Injective (P.cotangentSplitInj Q) :=
  Function.LeftInverse.injective (P.cotangentSplitRetr_cotangentSplitInj Q)

/-- The retraction `Algebra.Generators.cotangentSplitRetr` is surjective. -/
theorem cotangentSplitRetr_surjective (P : Generators R S ι) (Q : Generators R S κ) :
    Function.Surjective (P.cotangentSplitRetr Q) :=
  Function.LeftInverse.surjective (P.cotangentSplitRetr_cotangentSplitInj Q)

/-- Canonical generator homomorphism `P → P.extend v` sending `X i ↦ X (Sum.inl i)`. -/
@[expose]
noncomputable def toExtend (P : Generators R S ι) (v : κ → S) :
    P.Hom (P.extend v) where
  val i := X (Sum.inl i)
  aeval_val i := by simp

/-- Value of `Algebra.Generators.toExtend` on the `i`-th generator. -/
@[simp, grind =]
theorem toExtend_val (P : Generators R S ι) (v : κ → S) (i : ι) :
    (P.toExtend v).val i = X (Sum.inl i) :=
  rfl

/-- Canonical generator retraction `P.extend v → P` fixing `X (Sum.inl i)` and sending
`X (Sum.inr k)` to `P.σ (v k)`. -/
@[expose]
noncomputable def ofExtend (P : Generators R S ι) (v : κ → S) :
    (P.extend v).Hom P where
  val := Sum.elim X (P.σ ∘ v)
  aeval_val x := by cases x <;> simp

/-- Value of `Algebra.Generators.ofExtend` on an original generator `Sum.inl i`. -/
@[simp, grind =]
theorem ofExtend_val_inl (P : Generators R S ι) (v : κ → S) (i : ι) :
    (P.ofExtend v).val (Sum.inl i) = X i :=
  rfl

/-- Value of `Algebra.Generators.ofExtend` on an adjoined generator `Sum.inr k`. -/
@[simp, grind =]
theorem ofExtend_val_inr (P : Generators R S ι) (v : κ → S) (k : κ) :
    (P.ofExtend v).val (Sum.inr k) = P.σ (v k) :=
  rfl

/-- The generator retraction `Algebra.Generators.ofExtend` is left-inverse to
`Algebra.Generators.toExtend`. -/
@[simp]
theorem ofExtend_comp_toExtend (P : Generators R S ι) (v : κ → S) :
    (P.ofExtend v).comp (P.toExtend v) = Hom.id P := by
  ext i; simp [ofExtend, toExtend]

/-- Extending a polynomial generator family `P : Generators R S ι` by new variables `v : κ → S`
splits its conormal module as `P.toExtension.Cotangent × (κ →₀ S)` over `S`. -/
noncomputable def cotangentExtendEquiv (P : Generators R S ι) (v : κ → S) :
    (P.extend v).toExtension.Cotangent ≃ₗ[S] P.toExtension.Cotangent × (κ →₀ S) := by
  let E := P.extend v
  let α := (P.toExtend v).toExtensionHom
  let ρ := (P.ofExtend v).toExtensionHom
  let h := (Extension.Hom.id E.toExtension).sub (α.comp ρ)
  let Φ : E.toExtension.Cotangent →ₗ[S] P.toExtension.Cotangent × (κ →₀ S) :=
    (Extension.Cotangent.map ρ).prod (E.cotangentRestrict Sum.inr_injective)
  let σMap : (κ →₀ S) →ₗ[S] E.toExtension.Cotangent :=
    Finsupp.linearCombination S fun k ↦ h (E.cotangentSpaceBasis (Sum.inr k))
  let Ψ : P.toExtension.Cotangent × (κ →₀ S) →ₗ[S] E.toExtension.Cotangent :=
    (Extension.Cotangent.map α).coprod σMap
  have h_comp_mapSpace :
      Finsupp.lcomapDomain Sum.inr Sum.inr_injective ∘ₗ
          E.cotangentSpaceBasis.repr.toLinearMap ∘ₗ Extension.CotangentSpace.map α = 0 := by
    refine P.cotangentSpaceBasis.ext fun i ↦ ?_
    ext k'
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply, LinearMap.zero_apply,
      Finsupp.coe_zero, Pi.zero_apply]
    rw [repr_CotangentSpaceMap]
    simp [toExtend]
  refine LinearEquiv.ofLinearMap Φ Ψ ?_ ?_
  · have h_ρα : ρ.comp α = Extension.Hom.id P.toExtension := by
      rw [← Hom.toExtensionHom_comp, ofExtend_comp_toExtend, Hom.toExtensionHom_id]
    refine LinearMap.ext fun p ↦ ?_
    rcases p with ⟨c, w⟩
    change Φ (Extension.Cotangent.map α c + σMap w) = (c, w)
    rw [map_add]
    have hc : Φ (Extension.Cotangent.map α c) = (c, 0) := by
      have h1 : Extension.Cotangent.map ρ (Extension.Cotangent.map α c) = c := by
        rw [cotangentMap_comp_apply ρ α c, h_ρα, Extension.Cotangent.map_id, LinearMap.id_apply]
      have h2 : E.cotangentRestrict Sum.inr_injective (Extension.Cotangent.map α c) = 0 := by
        change (Finsupp.lcomapDomain Sum.inr Sum.inr_injective ∘ₗ
          E.cotangentSpaceBasis.repr.toLinearMap)
            (E.toExtension.cotangentComplex (Extension.Cotangent.map α c)) = 0
        rw [← Extension.CotangentSpace.map_cotangentComplex]
        exact congr($h_comp_mapSpace (P.toExtension.cotangentComplex c))
      exact Prod.ext h1 h2
    have hw : (Φ ∘ₗ σMap) w = (0, w) := by
      have hmap_eq : Φ ∘ₗ σMap = LinearMap.inr S P.toExtension.Cotangent (κ →₀ S) := by
        refine Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring ?_
        have hlhs_k : (Φ ∘ₗ σMap) (Finsupp.single k (1 : S)) =
            Φ (h (E.cotangentSpaceBasis (Sum.inr k))) := by
          change Φ ((Finsupp.linearCombination S fun k ↦
            h (E.cotangentSpaceBasis (Sum.inr k))) (Finsupp.single k 1)) = _
          rw [Finsupp.linearCombination_single, one_smul]
        rw [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, hlhs_k,
          LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.inr_apply]
        refine Prod.ext ?_ ?_
        · change Extension.Cotangent.map ρ (h (E.cotangentSpaceBasis (Sum.inr k))) = 0
          let xk : E.toExtension.Ring := (X (Sum.inr k) : E.Ring)
          have hbasis : h (E.cotangentSpaceBasis (Sum.inr k)) =
              Extension.Cotangent.mk ((Extension.Hom.id E.toExtension).subToKer (α.comp ρ) xk) := by
            rw [E.cotangentSpaceBasis_apply]
            exact Extension.Hom.sub_one_tmul _ _ xk
          rw [hbasis, Extension.Cotangent.map_mk, Extension.Cotangent.mk_eq_zero_iff]
          have hzero : ρ.toAlgHom
              (((Extension.Hom.id E.toExtension).subToKer (α.comp ρ) xk).1) = 0 := by
            rw [Extension.Hom.subToKer_apply_coe, map_sub]
            change (P.ofExtend v).toAlgHom (X (Sum.inr k)) -
              (P.ofExtend v).toAlgHom
                ((P.toExtend v).toAlgHom ((P.ofExtend v).toAlgHom (X (Sum.inr k)))) = 0
            simp only [Hom.toAlgHom_X, ofExtend_val_inr]
            change P.σ (v k) - aeval (P.ofExtend v).val (aeval (X ∘ Sum.inl) (P.σ (v k))) = 0
            rw [← rename_eq_aeval, aeval_rename]
            change P.σ (v k) - aeval X (P.σ (v k)) = 0
            rw [aeval_X_left_apply, sub_self]
          change ρ.toAlgHom (((Extension.Hom.id E.toExtension).subToKer (α.comp ρ) xk).1) ∈
            P.toExtension.ker ^ 2
          rw [hzero]
          exact Ideal.zero_mem _
        · change (Finsupp.lcomapDomain Sum.inr Sum.inr_injective ∘ₗ
            E.cotangentSpaceBasis.repr.toLinearMap)
              (E.toExtension.cotangentComplex (h (E.cotangentSpaceBasis (Sum.inr k)))) =
            Finsupp.single k 1
          have hdiff := congr($(Extension.CotangentSpace.map_sub_map
            (.id E.toExtension) (α.comp ρ)) (E.cotangentSpaceBasis (Sum.inr k)))
          have hdiff' : E.toExtension.cotangentComplex (h (E.cotangentSpaceBasis (Sum.inr k))) =
              E.cotangentSpaceBasis (Sum.inr k) -
                Extension.CotangentSpace.map α
                  (Extension.CotangentSpace.map ρ (E.cotangentSpaceBasis (Sum.inr k))) := by
            simpa [h, Extension.CotangentSpace.map_comp_apply] using hdiff.symm
          rw [hdiff', map_sub]
          have hkill : (Finsupp.lcomapDomain Sum.inr Sum.inr_injective ∘ₗ
              E.cotangentSpaceBasis.repr.toLinearMap)
                (Extension.CotangentSpace.map α
                  (Extension.CotangentSpace.map ρ (E.cotangentSpaceBasis (Sum.inr k)))) = 0 :=
            congr($h_comp_mapSpace
              (Extension.CotangentSpace.map ρ (E.cotangentSpaceBasis (Sum.inr k))))
          rw [hkill, sub_zero]
          ext k'
          simp
      exact congr($hmap_eq w)
    rw [hc]
    exact congrArg ((c, (0 : κ →₀ S)) + ·) hw |>.trans (by simp)
  · have h_inl (i : ι) : h (E.cotangentSpaceBasis (Sum.inl i)) = 0 := by
      let xi : E.toExtension.Ring := (X (Sum.inl i) : E.Ring)
      have hb : h (E.cotangentSpaceBasis (Sum.inl i)) =
          Extension.Cotangent.mk ((Extension.Hom.id E.toExtension).subToKer (α.comp ρ) xi) := by
        rw [E.cotangentSpaceBasis_apply]
        exact Extension.Hom.sub_one_tmul _ _ xi
      rw [hb, Extension.Cotangent.mk_eq_zero_iff]
      have hzero : ((Extension.Hom.id E.toExtension).subToKer (α.comp ρ) xi).1 = 0 := by
        rw [Extension.Hom.subToKer_apply_coe]
        change (X (Sum.inl i) : E.Ring) -
          (P.toExtend v).toAlgHom ((P.ofExtend v).toAlgHom (X (Sum.inl i))) = 0
        simp [toExtend, ofExtend]
      change ((Extension.Hom.id E.toExtension).subToKer (α.comp ρ) xi).1 ∈ E.toExtension.ker ^ 2
      rw [hzero]
      exact Ideal.zero_mem _
    have h_proj : σMap ∘ₗ Finsupp.lcomapDomain Sum.inr Sum.inr_injective =
        h ∘ₗ E.cotangentSpaceBasis.repr.symm.toLinearMap := by
      refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
      cases x with
      | inl i =>
        have hcomap : Finsupp.comapDomain Sum.inr (Finsupp.single (Sum.inl i : ι ⊕ κ) (1 : S))
            Sum.inr_injective.injOn = 0 := by ext k'; simp
        simp [hcomap, h_inl]
      | inr k =>
        have hcomap : Finsupp.comapDomain Sum.inr (Finsupp.single (Sum.inr k : ι ⊕ κ) (1 : S))
            Sum.inr_injective.injOn = Finsupp.single k 1 := by ext k'; simp
        simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
          Finsupp.lcomapDomain_apply, hcomap, LinearEquiv.coe_coe, Module.Basis.repr_symm_apply,
          Finsupp.linearCombination_single, one_smul]
        change (Finsupp.linearCombination S fun k ↦
          h (E.cotangentSpaceBasis (Sum.inr k))) (Finsupp.single k 1) = _
        rw [Finsupp.linearCombination_single, one_smul]
    have hsub := Extension.Cotangent.map_sub_map (.id E.toExtension) (α.comp ρ)
    ext x
    have h2 : σMap (E.cotangentRestrict Sum.inr_injective x) =
        Extension.Cotangent.map (.id E.toExtension) x - Extension.Cotangent.map (α.comp ρ) x := by
      have hp := congr($h_proj (E.cotangentSpaceBasis.repr (E.toExtension.cotangentComplex x)))
      dsimp only [cotangentRestrict, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply] at hp ⊢
      rw [LinearEquiv.symm_apply_apply] at hp
      exact hp.trans (congr($hsub x).symm)
    change Extension.Cotangent.map α (Extension.Cotangent.map ρ x) +
        σMap (E.cotangentRestrict Sum.inr_injective x) = x
    rw [cotangentMap_comp_apply α ρ x, h2, Extension.Cotangent.map_id, LinearMap.id_apply,
      add_sub_cancel]

/-- The first component of `Algebra.Generators.cotangentExtendEquiv` is the conormal map induced
by `Algebra.Generators.ofExtend`. -/
@[simp, grind =]
theorem fst_cotangentExtendEquiv (P : Generators R S ι) (v : κ → S)
    (x : (P.extend v).toExtension.Cotangent) :
    (P.cotangentExtendEquiv v x).1 = Extension.Cotangent.map (P.ofExtend v).toExtensionHom x := by
  simp [cotangentExtendEquiv]

/-- The second component of `Algebra.Generators.cotangentExtendEquiv` restricts the naive cotangent
differential to the adjoined generator coordinates `Sum.inr`. -/
@[simp, grind =]
theorem snd_cotangentExtendEquiv (P : Generators R S ι) (v : κ → S)
    (x : (P.extend v).toExtension.Cotangent) :
    (P.cotangentExtendEquiv v x).2 = (P.extend v).cotangentRestrict Sum.inr_injective x := by
  simp [cotangentExtendEquiv]

/-- Evaluation of the inverse of `Algebra.Generators.cotangentExtendEquiv` on the left summand
`(c, 0)`. -/
@[simp, grind =]
theorem cotangentExtendEquiv_symm_inl (P : Generators R S ι) (v : κ → S)
    (c : P.toExtension.Cotangent) :
    (P.cotangentExtendEquiv v).symm (c, 0) =
      Extension.Cotangent.map (P.toExtend v).toExtensionHom c := by
  simp [cotangentExtendEquiv]

private noncomputable def extendSwapHom (P : Generators R S ι) (Q : Generators R S κ) :
    (Q.extend P.val).Hom (P.extend Q.val) where
  val := X ∘ Equiv.sumComm κ ι
  aeval_val x := by cases x <;> simp

private lemma extendSwapHom_comp (P : Generators R S ι) (Q : Generators R S κ) :
    (extendSwapHom Q P).comp (extendSwapHom P Q) = Hom.id (Q.extend P.val) := by
  ext x; cases x <;> simp [extendSwapHom]

private noncomputable def cotangentExtendSwapEquiv (P : Generators R S ι) (Q : Generators R S κ) :
    (Q.extend P.val).toExtension.Cotangent ≃ₗ[S] (P.extend Q.val).toExtension.Cotangent :=
  LinearEquiv.ofLinearMap
    (Extension.Cotangent.map (extendSwapHom P Q).toExtensionHom)
    (Extension.Cotangent.map (extendSwapHom Q P).toExtensionHom)
    (by
      ext x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      rw [cotangentMap_comp_apply, ← Hom.toExtensionHom_comp, extendSwapHom_comp,
        Hom.toExtensionHom_id, Extension.Cotangent.map_id, LinearMap.id_apply])
    (by
      ext x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      rw [cotangentMap_comp_apply, ← Hom.toExtensionHom_comp, extendSwapHom_comp,
        Hom.toExtensionHom_id, Extension.Cotangent.map_id, LinearMap.id_apply])

/-- **Schanuel's isomorphism for conormal modules** (Stacks Tag 00S2): for any two polynomial
generator families `P : Generators R S ι` and `Q : Generators R S κ` (without finiteness
assumptions), `(Q.toExtension.Cotangent × (ι →₀ S)) ≃ₗ[S] (P.toExtension.Cotangent × (κ →₀ S))`. -/
noncomputable def cotangentProdFinsuppEquiv (P : Generators R S ι) (Q : Generators R S κ) :
    (Q.toExtension.Cotangent × (ι →₀ S)) ≃ₗ[S] (P.toExtension.Cotangent × (κ →₀ S)) :=
  (Q.cotangentExtendEquiv P.val).symm ≪≫ₗ cotangentExtendSwapEquiv P Q ≪≫ₗ
    P.cotangentExtendEquiv Q.val

/-- The inverse of `P.cotangentProdFinsuppEquiv Q` is `Q.cotangentProdFinsuppEquiv P`. -/
@[simp]
theorem cotangentProdFinsuppEquiv_symm (P : Generators R S ι) (Q : Generators R S κ) :
    (P.cotangentProdFinsuppEquiv Q).symm = Q.cotangentProdFinsuppEquiv P := by
  ext x <;> rfl

/-- Projectivity of the conormal module over `S` is independent of the chosen polynomial generator
family (Stacks Tag 00S2). -/
theorem cotangent_projective_iff (P : Generators R S ι) (Q : Generators R S κ) :
    Module.Projective S P.toExtension.Cotangent ↔ Module.Projective S Q.toExtension.Cotangent :=
  ⟨fun _ ↦ Module.Projective.of_split (P.cotangentSplitInj Q) (P.cotangentSplitRetr Q)
      (P.cotangentSplitRetr_comp_cotangentSplitInj Q),
    fun _ ↦ Module.Projective.of_split (Q.cotangentSplitInj P) (Q.cotangentSplitRetr P)
      (Q.cotangentSplitRetr_comp_cotangentSplitInj P)⟩

/-- Flatness of the conormal module over `S` is independent of the chosen polynomial generator
family (Stacks Tag 00S2). -/
theorem cotangent_flat_iff (P : Generators R S ι) (Q : Generators R S κ) :
    Module.Flat S P.toExtension.Cotangent ↔ Module.Flat S Q.toExtension.Cotangent :=
  ⟨fun _ ↦
      have : Module.Flat S (P.toExtension.Cotangent × (κ →₀ S)) := flat_prod
      Module.Flat.of_retract (P.cotangentSplitInj Q) (P.cotangentSplitRetr Q)
        (P.cotangentSplitRetr_comp_cotangentSplitInj Q),
    fun _ ↦
      have : Module.Flat S (Q.toExtension.Cotangent × (ι →₀ S)) := flat_prod
      Module.Flat.of_retract (Q.cotangentSplitInj P) (Q.cotangentSplitRetr P)
        (Q.cotangentSplitRetr_comp_cotangentSplitInj P)⟩

/-- When `S` is `R`-flat, flatness of the conormal module over `R` is independent of the chosen
polynomial generator family. -/
theorem cotangent_flat_base_iff [Module.Flat R S] (P : Generators R S ι) (Q : Generators R S κ) :
    Module.Flat R P.toExtension.Cotangent ↔ Module.Flat R Q.toExtension.Cotangent := by
  have : Module.Flat R (κ →₀ S) := Module.Flat.trans R S (κ →₀ S)
  have : Module.Flat R (ι →₀ S) := Module.Flat.trans R S (ι →₀ S)
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : Module.Flat R (P.toExtension.Cotangent × (κ →₀ S)) := flat_prod
    exact Module.Flat.of_retract ((P.cotangentSplitInj Q).restrictScalars R)
      ((P.cotangentSplitRetr Q).restrictScalars R)
      (LinearMap.ext fun x ↦ P.cotangentSplitRetr_cotangentSplitInj Q x)
  · have : Module.Flat R (Q.toExtension.Cotangent × (ι →₀ S)) := flat_prod
    exact Module.Flat.of_retract ((Q.cotangentSplitInj P).restrictScalars R)
      ((Q.cotangentSplitRetr P).restrictScalars R)
      (LinearMap.ext fun x ↦ Q.cotangentSplitRetr_cotangentSplitInj P x)

/-- Finite generation of the conormal module over `S` is invariant across finite polynomial
generator families (Stacks Tag 00S2). -/
theorem cotangent_finite_iff [Finite ι] [Finite κ] (P : Generators R S ι) (Q : Generators R S κ) :
    Module.Finite S P.toExtension.Cotangent ↔ Module.Finite S Q.toExtension.Cotangent :=
  ⟨fun _ ↦ Module.Finite.of_surjective (P.cotangentSplitRetr Q) (P.cotangentSplitRetr_surjective Q),
    fun _ ↦ Module.Finite.of_surjective (Q.cotangentSplitRetr P)
      (Q.cotangentSplitRetr_surjective P)⟩

/-- Finite presentation of the conormal module over `S` is invariant across finite polynomial
generator families (Stacks Tag 00S2). -/
theorem cotangent_finitePresentation_iff [Finite ι] [Finite κ] (P : Generators R S ι)
    (Q : Generators R S κ) :
    Module.FinitePresentation S P.toExtension.Cotangent ↔
      Module.FinitePresentation S Q.toExtension.Cotangent :=
  ⟨fun _ ↦ finitePresentation_of_retract (P.cotangentSplitInj Q) (P.cotangentSplitRetr Q)
      (P.cotangentSplitRetr_comp_cotangentSplitInj Q),
    fun _ ↦ finitePresentation_of_retract (Q.cotangentSplitInj P) (Q.cotangentSplitRetr P)
      (Q.cotangentSplitRetr_comp_cotangentSplitInj P)⟩

end Algebra.Generators
