module

public import PaperLib.AlgebraicTopology.LocalCoefficient.CoveringBridge.TransferSplitting
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.AlgebraicTopology.LocalCoefficient.Sign.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.AlgebraicTopology.LocalCoefficient.Covering
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Double-Cover Eigen-Decomposition and Circle Non-Splitting Sharpness

This module establishes the explicit symmetric/antisymmetric decomposition of the permutation
local system of a double cover when `2` is invertible, together with the sharpness counterexample
on the connected circle squaring cover over `ℤ`:

- **Double-cover decomposition into constant and sign local systems**
  (`IsCoveringMap.doubleCoverSignProj`, `IsCoveringMap.doubleCoverSignIncl`,
  `IsCoveringMap.doubleCoverPermutationIso`): on a surjective double cover with fixed-point-free
  deck involution `σ` and `[Invertible (2 : R)]`, `permutationLocalSystem R` splits explicitly
  into `R̲ ⊞ signLocalSystem R σ hσ`.
- **Integral non-splitting sharpness on the connected circle double cover**
  (`LocalCoefficientSystem.circleSquaringHom`,
  `LocalCoefficientSystem.isCoveringMap_circleSquaringHom`,
  `LocalCoefficientSystem.not_isSplitEpi_circleSquaringAugmentation`,
  `LocalCoefficientSystem.isSplitEpi_circleSquaringAugmentation_rat`,
  `LocalCoefficientSystem.circleSquaringPermutationIsoRat`): for the two-sheeted covering
  `S¹ → S¹`, `z ↦ z²`, the integral augmentation morphism is not a split epimorphism in
  `LocalCoefficientSystem ℤ (TopCat.of Circle)` because half-turn monodromy swaps the sheets
  `{1, -1}` and `2` is not invertible in `ℤ`, whereas over `ℚ` the augmentation splits.

## Main declarations

- `IsCoveringMap.doubleCoverSignProj`, `IsCoveringMap.doubleCoverSignIncl`,
  `IsCoveringMap.doubleCoverPermutationIso`
- `LocalCoefficientSystem.circleSquaringHom`,
  `LocalCoefficientSystem.isCoveringMap_circleSquaringHom`,
  `LocalCoefficientSystem.not_isSplitEpi_circleSquaringAugmentation`,
  `LocalCoefficientSystem.isSplitEpi_circleSquaringAugmentation_rat`,
  `LocalCoefficientSystem.circleSquaringPermutationIsoRat`
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti

universe u

namespace IsCoveringMap

/-! ### Double-cover decomposition into constant and sign local systems -/

section DoubleCover

/-- Every fibre of a map whose fibres lie in pairs `{e, σ e}` is finite. -/
theorem finite_fiber_of_doubleCover {E B : Type*} {p : E → B} {σ : E → E}
    (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e) (b : B) :
    Finite ↥(p ⁻¹' {b}) := by
  by_cases hne : Nonempty ↥(p ⁻¹' {b})
  · obtain ⟨⟨e, he⟩⟩ := hne
    have hsub : p ⁻¹' {b} ⊆ ({e, σ e} : Set E) := fun e' he' ↦ by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hfib e e' (he'.trans he.symm)
    exact ((Set.finite_singleton (σ e)).insert e).subset hsub
  · have : IsEmpty ↥(p ⁻¹' {b}) := not_nonempty_iff.mp hne
    infer_instance

private theorem natCard_fiber_eq_two {E B : Type*} {p : E → B} {σ : E → E} (hσ : p ∘ σ = p)
    (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e)
    (hsurj : Function.Surjective p) (b : B) :
    Nat.card ↥(p ⁻¹' {b}) = 2 := by
  obtain ⟨e, he⟩ := hsurj b
  have hσe : p (σ e) = b := (congrFun hσ e).trans he
  let φ : Bool → p ⁻¹' {b} := fun flag ↦ cond flag ⟨e, he⟩ ⟨σ e, hσe⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun b₁ b₂ h ↦ ?_, fun ⟨e', he'⟩ ↦ ?_⟩
    · cases b₁ <;> cases b₂
      · rfl
      · exact False.elim (hfix e (congrArg Subtype.val h))
      · exact False.elim (hfix e (congrArg Subtype.val h).symm)
      · rfl
    · rcases hfib e e' (he'.trans he.symm) with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  simpa using (Nat.card_congr (Equiv.ofBijective φ hbij)).symm

private theorem fiberMap_involution {E B : Type*} {p : E → B} {σ : E → E} (hσ : p ∘ σ = p)
    (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e) {b : B}
    (e : p ⁻¹' {b}) :
    Function.fiberMap σ hσ b (Function.fiberMap σ hσ b e) = e := by
  have hval : (Function.fiberMap σ hσ b (Function.fiberMap σ hσ b e) : E) = σ (σ e) := by
    rw [Function.fiberMap_apply_coe, Function.fiberMap_apply_coe]
  have hpσσ : p (σ (σ e)) = p e := by
    rw [← hval]
    exact (Function.fiberMap σ hσ b (Function.fiberMap σ hσ b e)).2.trans e.2.symm
  rcases hfib e (σ (σ e)) hpσσ with h | h
  · exact Subtype.ext (hval.trans h)
  · exact False.elim (hfix (σ e) h)

private theorem fiberMap_ne_self {E B : Type*} {p : E → B} {σ : E → E} (hσ : p ∘ σ = p)
    (hfix : ∀ e, σ e ≠ e) {b : B} (e : p ⁻¹' {b}) :
    Function.fiberMap σ hσ b e ≠ e := fun h ↦
  hfix e ((Function.fiberMap_apply_coe σ hσ b e).symm.trans (congrArg Subtype.val h))

private theorem fiber_univ_eq_pair {E B : Type*} {p : E → B} {σ : E → E} (hσ : p ∘ σ = p)
    (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e) {b : B} [Fintype ↥(p ⁻¹' {b})]
    [DecidableEq ↥(p ⁻¹' {b})] (e : p ⁻¹' {b}) :
    (Finset.univ : Finset (p ⁻¹' {b})) = {e, Function.fiberMap σ hσ b e} := by
  ext e'
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases hfib e e' (e'.2.trans e.2.symm) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (h.trans (Function.fiberMap_apply_coe σ hσ b e).symm))

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : IsCoveringMap p) (R : Type u) [Ring R]

private lemma finsupp_mapDomain_monodromy_apply {x y : FundamentalGroupoid B} (γ : x ⟶ y)
    (c : (p ⁻¹' {x.as}) →₀ R) (u : p ⁻¹' {y.as}) :
    (Finsupp.lmapDomain R R (hp.monodromy γ) c) u = c (hp.monodromy (inv γ) u) := by
  have hinv : inv γ = Path.Homotopic.Quotient.symm γ :=
    IsIso.inv_eq_of_hom_inv_id (Path.Homotopic.Quotient.trans_symm γ)
  have hu : hp.monodromy γ (hp.monodromy (inv γ) u) = u := by
    rw [hinv]
    simpa only [coveringFiberEquiv_apply, coveringFiberEquiv_symm_apply] using
      (coveringFiberEquiv hp γ).apply_symm_apply u
  conv_lhs => rw [← hu]
  rw [Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_apply_of_injective (hp.monodromy_bijective γ).1]

private def doubleCoverSignProjLinearMap [Invertible (2 : R)] (σ : C(E, E)) (hσ : ⇑p ∘ ⇑σ = ⇑p)
    (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e) (x : B) :
    ((p ⁻¹' {x}) →₀ R) →ₗ[R] TauCeti.signFiber R σ hσ x where
  toFun c :=
    ⟨fun e' ↦ (c e' - c (Function.fiberMap σ hσ x e')) * ⅟(2 : R),
      TauCeti.mem_signFiber_iff.mpr fun e' ↦ by
        rw [fiberMap_involution hσ hfix hfib e', ← neg_sub, neg_mul]⟩
  map_add' c₁ c₂ := Subtype.ext <| funext fun e' ↦ by
    change ((c₁ e' + c₂ e') - (c₁ (Function.fiberMap σ hσ x e') +
        c₂ (Function.fiberMap σ hσ x e'))) * ⅟(2 : R) =
      (c₁ e' - c₁ (Function.fiberMap σ hσ x e')) * ⅟(2 : R) +
        (c₂ e' - c₂ (Function.fiberMap σ hσ x e')) * ⅟(2 : R)
    rw [← sub_add_sub_comm, add_mul]
  map_smul' a c := Subtype.ext <| funext fun e' ↦ by
    change (a * c e' - a * c (Function.fiberMap σ hσ x e')) * ⅟(2 : R) =
      a * ((c e' - c (Function.fiberMap σ hσ x e')) * ⅟(2 : R))
    rw [← mul_sub, mul_assoc]

/-- **Antisymmetric projection** `hp.permutationLocalSystem R ⟶ hp.signLocalSystem R σ hσ` on a
double cover with `[Invertible (2 : R)]`, sending a formal sheet sum `c` over `x` to the sign
function `e' ↦ (c e' - c (σ e')) * ⅟(2 : R)`. -/
def doubleCoverSignProj [Invertible (2 : R)] (σ : C(E, E)) (hσ : ⇑p ∘ ⇑σ = ⇑p)
    (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e) :
    hp.permutationLocalSystem R ⟶ hp.signLocalSystem R σ hσ where
  app x :=
    ModuleCat.ofHom (doubleCoverSignProjLinearMap R σ hσ hfix hfib x.as) ≫
      ModuleCat.ofHom (hp.signLocalSystemObjEquiv σ hσ x).symm.toLinearMap
  naturality {x y} γ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (c : (p ⁻¹' {x.as}) →₀ R) ↦ ?_)
    apply (hp.signLocalSystemObjEquiv σ hσ y).injective
    ext e'
    change ((hp.signLocalSystemObjEquiv σ hσ y)
        ((hp.signLocalSystemObjEquiv σ hσ y).symm
          (doubleCoverSignProjLinearMap R σ hσ hfix hfib y.as
            (Finsupp.lmapDomain R R (hp.monodromy γ) c))) : p ⁻¹' {y.as} → R) e' =
      (hp.signLocalSystemObjEquiv σ hσ y
        (((hp.signLocalSystem R σ hσ).map γ).hom
          ((hp.signLocalSystemObjEquiv σ hσ x).symm
            (doubleCoverSignProjLinearMap R σ hσ hfix hfib x.as c))) : p ⁻¹' {y.as} → R) e'
    rw [LinearEquiv.apply_symm_apply, hp.signLocalSystemObjEquiv_map_apply,
      LinearEquiv.apply_symm_apply]
    change ((Finsupp.lmapDomain R R (hp.monodromy γ) c) e' -
        (Finsupp.lmapDomain R R (hp.monodromy γ) c) (Function.fiberMap σ hσ y.as e')) *
          ⅟(2 : R) =
      (c (hp.monodromy (inv γ) e') -
        c (Function.fiberMap σ hσ x.as (hp.monodromy (inv γ) e'))) * ⅟(2 : R)
    rw [hp.finsupp_mapDomain_monodromy_apply R γ c e',
      hp.finsupp_mapDomain_monodromy_apply R γ c (Function.fiberMap σ hσ y.as e'),
      ← hp.fiberMap_monodromy hp σ hσ (inv γ) e']

/-- Pointwise formula for the antisymmetric projection `doubleCoverSignProj` on a fibre chain `c`
at a sheet `e'`: it evaluates to `(c e' - c (σ e')) * ⅟2`. -/
@[simp, grind =]
theorem doubleCoverSignProj_app_apply [Invertible (2 : R)] (σ : C(E, E)) (hσ : ⇑p ∘ ⇑σ = ⇑p)
    (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e)
    (x : FundamentalGroupoid B) (c : (p ⁻¹' {x.as}) →₀ R) (e' : p ⁻¹' {x.as}) :
    (hp.signLocalSystemObjEquiv σ hσ x
        (((hp.doubleCoverSignProj R σ hσ hfix hfib).app x).hom c) : p ⁻¹' {x.as} → R) e' =
      (c e' - c (Function.fiberMap σ hσ x.as e')) * ⅟(2 : R) := by
  change ((hp.signLocalSystemObjEquiv σ hσ x
      ((hp.signLocalSystemObjEquiv σ hσ x).symm
        (doubleCoverSignProjLinearMap R σ hσ hfix hfib x.as c))) : p ⁻¹' {x.as} → R) e' = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- **Antisymmetric inclusion** `hp.signLocalSystem R σ hσ ⟶ hp.permutationLocalSystem R` on a
double cover, sending each sign function `f` on `p ⁻¹' {x}` to `∑ e', f(e') [e']`. -/
def doubleCoverSignIncl (σ : C(E, E)) (hσ : ⇑p ∘ ⇑σ = ⇑p)
    (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e) :
    hp.signLocalSystem R σ hσ ⟶ hp.permutationLocalSystem R where
  app x :=
    have := finite_fiber_of_doubleCover hfib x.as
    ModuleCat.ofHom
      (((Finsupp.linearEquivFunOnFinite R R (p ⁻¹' {x.as})).symm.toLinearMap.comp
        (TauCeti.signFiber R σ hσ x.as).subtype).comp
        (hp.signLocalSystemObjEquiv σ hσ x).toLinearMap)
  naturality {x y} γ := by
    have := finite_fiber_of_doubleCover hfib x.as
    have := finite_fiber_of_doubleCover hfib y.as
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
    refine Finsupp.ext fun e' ↦ ?_
    change ((Finsupp.linearEquivFunOnFinite R R (p ⁻¹' {y.as})).symm
        (hp.signLocalSystemObjEquiv σ hσ y (((hp.signLocalSystem R σ hσ).map γ).hom f)).1) e' =
      (Finsupp.lmapDomain R R (hp.monodromy γ)
        ((Finsupp.linearEquivFunOnFinite R R (p ⁻¹' {x.as})).symm
          (hp.signLocalSystemObjEquiv σ hσ x f).1)) e'
    rw [hp.finsupp_mapDomain_monodromy_apply R γ]
    simp [Finsupp.linearEquivFunOnFinite]

/-- Explicit description of `doubleCoverSignIncl` at a basepoint `x` via
`Finsupp.linearEquivFunOnFinite`. -/
theorem doubleCoverSignIncl_app_hom_apply (σ : C(E, E)) (hσ : ⇑p ∘ ⇑σ = ⇑p)
    (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e) (x : FundamentalGroupoid B)
    (f : (hp.signLocalSystem R σ hσ).obj x) [Finite ↥(p ⁻¹' {x.as})] :
    ((hp.doubleCoverSignIncl R σ hσ hfib).app x).hom f =
      (Finsupp.linearEquivFunOnFinite R R (p ⁻¹' {x.as})).symm
        (hp.signLocalSystemObjEquiv σ hσ x f).1 := by
  rfl

/-- Evaluating `doubleCoverSignIncl` at a sheet `u` returns the value of the underlying sign
function at `u`. -/
@[simp]
theorem doubleCoverSignIncl_app_hom_apply_apply (σ : C(E, E)) (hσ : ⇑p ∘ ⇑σ = ⇑p)
    (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e) (x : FundamentalGroupoid B)
    (f : (hp.signLocalSystem R σ hσ).obj x) (u : p ⁻¹' {x.as}) :
    DFunLike.coe (F := (p ⁻¹' {x.as}) →₀ R)
      (((hp.doubleCoverSignIncl R σ hσ hfib).app x).hom f) u =
      (hp.signLocalSystemObjEquiv σ hσ x f : p ⁻¹' {x.as} → R) u := by
  have := finite_fiber_of_doubleCover hfib x.as
  rw [doubleCoverSignIncl_app_hom_apply]
  simp [Finsupp.linearEquivFunOnFinite]

/-- Composing the antisymmetric inclusion `doubleCoverSignIncl` with the projection
`doubleCoverSignProj` is the identity on `hp.signLocalSystem R σ hσ`. -/
@[reassoc (attr := simp)]
theorem doubleCoverSignIncl_comp_proj [Invertible (2 : R)] (σ : C(E, E)) (hσ : ⇑p ∘ ⇑σ = ⇑p)
    (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e) :
    hp.doubleCoverSignIncl R σ hσ hfib ≫ hp.doubleCoverSignProj R σ hσ hfix hfib = 𝟙 _ := by
  refine NatTrans.ext (funext fun x ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_))
  apply (hp.signLocalSystemObjEquiv σ hσ x).injective
  ext e'
  have hmem := TauCeti.mem_signFiber_iff.mp (hp.signLocalSystemObjEquiv σ hσ x f).2 e'
  let c : (p ⁻¹' {x.as}) →₀ R := ((hp.doubleCoverSignIncl R σ hσ hfib).app x).hom f
  change (hp.signLocalSystemObjEquiv σ hσ x
      (((hp.doubleCoverSignProj R σ hσ hfix hfib).app x).hom c) : p ⁻¹' {x.as} → R) e' =
    (hp.signLocalSystemObjEquiv σ hσ x f : p ⁻¹' {x.as} → R) e'
  rw [hp.doubleCoverSignProj_app_apply R σ hσ hfix hfib x c e']
  dsimp only [c]
  rw [hp.doubleCoverSignIncl_app_hom_apply_apply, hp.doubleCoverSignIncl_app_hom_apply_apply,
    hmem, sub_neg_eq_add, ← mul_two, mul_assoc, mul_invOf_self, mul_one]

/-- Composing the antisymmetric inclusion `doubleCoverSignIncl` with augmentation vanishes because
antisymmetric functions sum to zero on each two-element fibre. -/
@[reassoc (attr := simp)]
theorem doubleCoverSignIncl_comp_augmentation (σ : C(E, E)) (hσ : ⇑p ∘ ⇑σ = ⇑p)
    (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e) :
    hp.doubleCoverSignIncl R σ hσ hfib ≫ hp.permutationLocalSystemAugmentation R = 0 := by
  refine NatTrans.ext (funext fun x ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_))
  classical
  have := finite_fiber_of_doubleCover hfib x.as
  let _ := Fintype.ofFinite (p ⁻¹' {x.as})
  let c : (p ⁻¹' {x.as}) →₀ R := ((hp.doubleCoverSignIncl R σ hσ hfib).app x).hom f
  change ((hp.permutationLocalSystemAugmentation R).app x).hom c = 0
  rw [hp.permutationLocalSystemAugmentation_app_apply (R := R) x c,
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  by_cases hne : Nonempty ↥(p ⁻¹' {x.as})
  · obtain ⟨e⟩ := hne
    have huniv := fiber_univ_eq_pair hσ hfib e
    rw [huniv, Finset.sum_pair (fiberMap_ne_self hσ hfix e).symm]
    dsimp only [c]
    rw [hp.doubleCoverSignIncl_app_hom_apply_apply, hp.doubleCoverSignIncl_app_hom_apply_apply,
      TauCeti.mem_signFiber_iff.mp (hp.signLocalSystemObjEquiv σ hσ x f).2 e, add_neg_cancel]
    rfl
  · have : IsEmpty ↥(p ⁻¹' {x.as}) := not_nonempty_iff.mp hne
    exact Finset.sum_of_isEmpty _

/-- Composing the normalized transfer with the antisymmetric projection `doubleCoverSignProj`
vanishes because transferred chains are constant on each fibre. -/
@[reassoc (attr := simp)]
theorem normalizedTransfer_comp_doubleCoverSignProj [Invertible (2 : R)]
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (σ : C(E, E))
    (hσ : ⇑p ∘ ⇑σ = ⇑p) (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e) :
    hp.permutationLocalSystemNormalizedTransfer R hfin 2 ≫
        hp.doubleCoverSignProj R σ hσ hfix hfib = 0 := by
  refine NatTrans.ext (funext fun x ↦ ModuleCat.hom_ext (LinearMap.ext fun (r : R) ↦ ?_))
  apply (hp.signLocalSystemObjEquiv σ hσ x).injective
  ext e'
  let c : (p ⁻¹' {x.as}) →₀ R :=
    ModuleCat.Hom.hom (A := ModuleCat.of R R)
      ((hp.permutationLocalSystemNormalizedTransfer R hfin 2).app x) r
  have hrhs : ((hp.signLocalSystemObjEquiv σ hσ x
      (((0 : (LocalCoefficientSystem.constantFunctor B).obj (ModuleCat.of R R) ⟶
          hp.signLocalSystem R σ hσ).app x).hom r)) : p ⁻¹' {x.as} → R) e' = 0 := by
    have h0 : ((0 : (LocalCoefficientSystem.constantFunctor B).obj (ModuleCat.of R R) ⟶
        hp.signLocalSystem R σ hσ).app x).hom r = 0 := by
      rw [NatTrans.app_zero]
      rfl
    rw [h0, map_zero]
    rfl
  rw [hrhs]
  change (hp.signLocalSystemObjEquiv σ hσ x
      (((hp.doubleCoverSignProj R σ hσ hfix hfib).app x).hom c) : p ⁻¹' {x.as} → R) e' = 0
  rw [hp.doubleCoverSignProj_app_apply R σ hσ hfix hfib x c e']
  dsimp only [c]
  rw [hp.permutationLocalSystemNormalizedTransfer_app_hom_apply_apply,
    hp.permutationLocalSystemNormalizedTransfer_app_hom_apply_apply, sub_self, zero_mul]

/-- **Double-cover decomposition of the permutation local system**: for a surjective double cover
`p : E ⟶ B` with fixed-point-free deck involution `σ : C(E, E)` over `B` and a ring `R` in which
`2` is invertible, `hp.permutationLocalSystem R` is explicitly isomorphic to the biproduct of the
constant local system `R̲` (symmetric component) and `hp.signLocalSystem R σ hσ` (antisymmetric
component). -/
def doubleCoverPermutationIso [Invertible (2 : R)] (σ : C(E, E)) (hσ : ⇑p ∘ ⇑σ = ⇑p)
    (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e)
    (hsurj : Function.Surjective p) :
    hp.permutationLocalSystem R ≅
      ((LocalCoefficientSystem.constantFunctor B).obj (ModuleCat.of R R)) ⊞
        hp.signLocalSystem R σ hσ where
  hom := Limits.biprod.lift (hp.permutationLocalSystemAugmentation R)
    (hp.doubleCoverSignProj R σ hσ hfix hfib)
  inv := Limits.biprod.desc
    (hp.permutationLocalSystemNormalizedTransfer R (finite_fiber_of_doubleCover hfib) 2)
    (hp.doubleCoverSignIncl R σ hσ hfib)
  hom_inv_id := by
    rw [Limits.biprod.lift_desc]
    refine NatTrans.ext (funext fun x ↦ ModuleCat.hom_ext
      (LinearMap.ext fun (c : (p ⁻¹' {x.as}) →₀ R) ↦ Finsupp.ext fun e ↦ ?_))
    classical
    have := finite_fiber_of_doubleCover hfib x.as
    let _ := Fintype.ofFinite (p ⁻¹' {x.as})
    have huniv := fiber_univ_eq_pair hσ hfib e
    have haug : ((hp.permutationLocalSystemAugmentation R).app x).hom c =
        c e + c (Function.fiberMap σ hσ x.as e) := by
      rw [hp.permutationLocalSystemAugmentation_app_apply,
        Finsupp.sum_fintype _ _ (fun _ ↦ rfl), huniv,
        Finset.sum_pair (fiberMap_ne_self hσ hfix e).symm]
    let r : R := ((hp.permutationLocalSystemAugmentation R).app x).hom c
    let f := ((hp.doubleCoverSignProj R σ hσ hfix hfib).app x).hom c
    let c₁ : (p ⁻¹' {x.as}) →₀ R :=
      ModuleCat.Hom.hom (A := ModuleCat.of R R)
        ((hp.permutationLocalSystemNormalizedTransfer R
          (finite_fiber_of_doubleCover hfib) 2).app x) r
    let c₂ : (p ⁻¹' {x.as}) →₀ R := ((hp.doubleCoverSignIncl R σ hσ hfib).app x).hom f
    change c₁ e + c₂ e = c e
    dsimp only [c₁, c₂]
    rw [hp.permutationLocalSystemNormalizedTransfer_app_hom_apply_apply,
      hp.doubleCoverSignIncl_app_hom_apply_apply,
      show r = c e + c (Function.fiberMap σ hσ x.as e) from haug,
      hp.doubleCoverSignProj_app_apply]
    calc
      (c e + c (Function.fiberMap σ hσ x.as e)) * ⅟(2 : R) +
          (c e - c (Function.fiberMap σ hσ x.as e)) * ⅟(2 : R)
        = ((c e + c (Function.fiberMap σ hσ x.as e)) +
            (c e - c (Function.fiberMap σ hσ x.as e))) * ⅟(2 : R) := (add_mul _ _ _).symm
      _ = (c e * (2 : R)) * ⅟(2 : R) := by rw [add_add_sub_cancel, ← mul_two]
      _ = c e := by rw [mul_assoc, mul_invOf_self, mul_one]
  inv_hom_id := by
    have hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = 2 :=
      natCard_fiber_eq_two hσ hfix hfib hsurj
    apply Limits.biprod.hom_ext'
    · apply Limits.biprod.hom_ext
      · simp [hp.permutationLocalSystemNormalizedTransfer_comp_augmentation R
          (finite_fiber_of_doubleCover hfib) 2 hn]
      · simp
    · apply Limits.biprod.hom_ext
      · simp [hp.doubleCoverSignIncl_comp_augmentation R σ hσ hfix hfib]
      · simp

/-- The first biproduct projection after `doubleCoverPermutationIso.hom` recovers the augmentation
morphism `hp.permutationLocalSystemAugmentation R`. -/
@[reassoc (attr := simp)]
theorem doubleCoverPermutationIso_hom_fst [Invertible (2 : R)] (σ : C(E, E)) (hσ : ⇑p ∘ ⇑σ = ⇑p)
    (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e)
    (hsurj : Function.Surjective p) :
    (hp.doubleCoverPermutationIso R σ hσ hfix hfib hsurj).hom ≫ Limits.biprod.fst =
      hp.permutationLocalSystemAugmentation R :=
  Limits.biprod.lift_fst _ _

/-- The second biproduct projection after `doubleCoverPermutationIso.hom` recovers the
antisymmetric projection `hp.doubleCoverSignProj R σ hσ hfix hfib`. -/
@[reassoc (attr := simp)]
theorem doubleCoverPermutationIso_hom_snd [Invertible (2 : R)] (σ : C(E, E)) (hσ : ⇑p ∘ ⇑σ = ⇑p)
    (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e)
    (hsurj : Function.Surjective p) :
    (hp.doubleCoverPermutationIso R σ hσ hfix hfib hsurj).hom ≫ Limits.biprod.snd =
      hp.doubleCoverSignProj R σ hσ hfix hfib :=
  Limits.biprod.lift_snd _ _

/-- Composing the first biproduct inclusion with `doubleCoverPermutationIso.inv` recovers the
normalized transfer morphism for the double cover. -/
@[reassoc (attr := simp)]
theorem biprod_inl_doubleCoverPermutationIso_inv [Invertible (2 : R)] (σ : C(E, E))
    (hσ : ⇑p ∘ ⇑σ = ⇑p) (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e)
    (hsurj : Function.Surjective p) :
    Limits.biprod.inl ≫ (hp.doubleCoverPermutationIso R σ hσ hfix hfib hsurj).inv =
      hp.permutationLocalSystemNormalizedTransfer R (finite_fiber_of_doubleCover hfib) 2 :=
  Limits.biprod.inl_desc _ _

/-- Composing the second biproduct inclusion with `doubleCoverPermutationIso.inv` recovers the
antisymmetric inclusion `hp.doubleCoverSignIncl R σ hσ hfib`. -/
@[reassoc (attr := simp)]
theorem biprod_inr_doubleCoverPermutationIso_inv [Invertible (2 : R)] (σ : C(E, E))
    (hσ : ⇑p ∘ ⇑σ = ⇑p) (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e)
    (hsurj : Function.Surjective p) :
    Limits.biprod.inr ≫ (hp.doubleCoverPermutationIso R σ hσ hfix hfib hsurj).inv =
      hp.doubleCoverSignIncl R σ hσ hfib :=
  Limits.biprod.inr_desc _ _

end DoubleCover

end IsCoveringMap

namespace LocalCoefficientSystem

/-! ### Sharpness of sheet-count invertibility on the connected circle double cover -/

section CircleDoubleCover

open TauCeti.LocalCoefficientSystem (constantFunctor)

/-- **Connected circle double cover** `S¹ ⟶ S¹` in `TopCat`, sending `z ↦ z ^ 2`. -/
@[expose] def circleSquaringHom : TopCat.of Circle ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨fun z : Circle ↦ z ^ 2, continuous_pow 2⟩

/-- Evaluation of `circleSquaringHom` at `z : Circle`. -/
@[simp, grind =]
theorem circleSquaringHom_apply (z : Circle) : circleSquaringHom z = z ^ 2 :=
  rfl

/-- `circleSquaringHom` (`z ↦ z ^ 2` on `Circle`) is a covering map. -/
theorem isCoveringMap_circleSquaringHom : IsCoveringMap circleSquaringHom :=
  (Circle.isQuotientCoveringMap_npow 2).isCoveringMap

/-- Continuous antipodal deck involution `z ↦ -z` of `circleSquaringHom`. -/
@[expose] def circleAntipodalMap : C(Circle, Circle) :=
  ⟨Neg.neg, continuous_neg⟩

/-- Evaluation of `circleAntipodalMap` at `z : Circle`. -/
@[simp, grind =]
theorem circleAntipodalMap_apply (z : Circle) : circleAntipodalMap z = -z :=
  rfl

/-- `circleAntipodalMap` is a deck transformation over `circleSquaringHom`. -/
theorem circleSquaringHom_comp_antipodal :
    ⇑circleSquaringHom ∘ ⇑circleAntipodalMap = ⇑circleSquaringHom := by
  funext z
  exact neg_sq z

private theorem circleSquaringHom_eq_iff (e e' : Circle) :
    circleSquaringHom e' = circleSquaringHom e ↔ e' = e ∨ e' = circleAntipodalMap e := by
  change e' ^ 2 = e ^ 2 ↔ e' = e ∨ e' = -e
  rw [← Circle.coe_inj, Circle.coe_pow, Circle.coe_pow, sq_eq_sq_iff_eq_or_eq_neg,
    ← Circle.coe_neg, Circle.coe_inj, Circle.coe_inj]

/-- Every fibre of `circleSquaringHom` is finite. -/
theorem finite_fiber_circleSquaringHom (z : Circle) :
    Finite ↥(circleSquaringHom ⁻¹' {z}) :=
  IsCoveringMap.finite_fiber_of_doubleCover
    (fun e e' h ↦ (circleSquaringHom_eq_iff e e').mp h) z

/-- Every fibre of `circleSquaringHom` has cardinality `2`. -/
theorem natCard_fiber_circleSquaringHom (z : Circle) :
    Nat.card ↥(circleSquaringHom ⁻¹' {z}) = 2 :=
  IsCoveringMap.natCard_fiber_eq_two circleSquaringHom_comp_antipodal Circle.neg_ne_self
    (fun e e' h ↦ (circleSquaringHom_eq_iff e e').mp h)
    (Circle.isQuotientCoveringMap_npow 2).surjective z

/-- **Sharpness of sheet-count invertibility on `S¹ → S¹`**: over `ℤ`, the augmentation morphism
`isCoveringMap_circleSquaringHom.permutationLocalSystemAugmentation ℤ` of the connected two-sheeted
circle cover `z ↦ z ^ 2` is **not** a split epimorphism in
`LocalCoefficientSystem ℤ (TopCat.of Circle)`. -/
theorem not_isSplitEpi_circleSquaringAugmentation :
    ¬ IsSplitEpi (isCoveringMap_circleSquaringHom.permutationLocalSystemAugmentation ℤ) := by
  intro hSplit
  let B : TopCat.{0} := TopCat.of Circle
  let hp := isCoveringMap_circleSquaringHom
  let s := section_ (hp.permutationLocalSystemAugmentation ℤ)
  have hs : s ≫ hp.permutationLocalSystemAugmentation ℤ = 𝟙 _ := IsSplitEpi.id _
  let x₀ : FundamentalGroupoid B := FundamentalGroupoid.mk (1 : Circle)
  let ePos : circleSquaringHom ⁻¹' {(1 : Circle)} := ⟨1, one_pow 2⟩
  let eNeg : circleSquaringHom ⁻¹' {(1 : Circle)} :=
    ⟨-1, by change (-1 : Circle) ^ 2 = 1; simp⟩
  have hPosNeg : ePos ≠ eNeg := fun h ↦
    Circle.neg_ne_self (1 : Circle) (congrArg Subtype.val h).symm
  -- Lift the full-turn loop `t ↦ exp(2πit)` along `z ↦ z²` via the half-turn `t ↦ exp(πit)`.
  let γ : Path (1 : Circle) (1 : Circle) :=
    { toFun := fun t ↦ Circle.exp (2 * Real.pi * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let Γ : C(unitInterval, Circle) :=
    ⟨fun t ↦ Circle.exp (Real.pi * t), by fun_prop⟩
  have hpΓ : ⇑circleSquaringHom ∘ ⇑Γ = ⇑γ := by
    funext t
    change (Circle.exp (Real.pi * t)) ^ 2 = Circle.exp (2 * Real.pi * t)
    rw [← Circle.exp_natCast_mul, Nat.cast_ofNat, mul_assoc]
  have hΓ0 : Γ 0 = (ePos : Circle) := by simp [Γ, ePos]
  have hΓ1 : Γ 1 = (eNeg : Circle) := by
    apply Circle.ext
    simp [Γ, eNeg]
  let γHom : x₀ ⟶ x₀ := Path.Homotopic.Quotient.mk γ
  have hmon : hp.monodromy γHom ePos = eNeg :=
    Subtype.ext ((hp.monodromy_eq_apply_one hpΓ hΓ0).trans hΓ1)
  -- Evaluate any purported section `s` at `1 : ℤ` over `1 : Circle`.
  let m₀ : ((constantFunctor B).obj (ModuleCat.of ℤ ℤ)).obj x₀ := (1 : ℤ)
  let v : (circleSquaringHom ⁻¹' {(1 : Circle)}) →₀ ℤ := (s.app x₀).hom m₀
  have hnat : Finsupp.lmapDomain ℤ ℤ (hp.monodromy γHom) v = v := by
    have h1 := congrArg (fun f ↦ f.hom m₀) (s.naturality γHom)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    exact h1.symm
  have hv_eq : v ePos = v eNeg := by
    have heval := congrArg (fun f : (circleSquaringHom ⁻¹' {(1 : Circle)}) →₀ ℤ ↦
        f (hp.monodromy γHom ePos)) hnat
    rw [Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply_of_injective (hp.monodromy_bijective γHom).1] at heval
    rwa [hmon] at heval
  -- Sum over the two sheets `{1, -1}` of the fibre over `1 : Circle`.
  classical
  have := finite_fiber_circleSquaringHom (1 : Circle)
  let _ := Fintype.ofFinite (circleSquaringHom ⁻¹' {(1 : Circle)})
  have huniv : (Finset.univ : Finset (circleSquaringHom ⁻¹' {(1 : Circle)})) = {ePos, eNeg} := by
    have hpair := IsCoveringMap.fiber_univ_eq_pair circleSquaringHom_comp_antipodal
      (fun e e' h ↦ (circleSquaringHom_eq_iff e e').mp h) ePos
    rwa [show Function.fiberMap circleAntipodalMap circleSquaringHom_comp_antipodal 1 ePos = eNeg
      from Subtype.ext (Function.fiberMap_apply_coe _ _ _ _)] at hpair
  have haug_one : v.sum (fun _ r ↦ r) = (1 : ℤ) := by
    have hid := congrArg (fun f ↦ f.hom m₀) (congrArg (fun η ↦ η.app x₀) hs)
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app,
      ModuleCat.hom_id, LinearMap.id_apply] at hid
    exact (hp.permutationLocalSystemAugmentation_app_apply (R := ℤ) x₀ v).symm.trans hid
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), huniv, Finset.sum_pair hPosNeg,
    ← hv_eq] at haug_one
  omega

/-- Over `ℚ` (where `2` is invertible), the augmentation of `circleSquaringHom` **is** a split
epimorphism, demonstrating non-vacuity and sharpness of `[Invertible (n : R)]` on the same
connected covering space. -/
theorem isSplitEpi_circleSquaringAugmentation_rat :
    IsSplitEpi (isCoveringMap_circleSquaringHom.permutationLocalSystemAugmentation ℚ) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact isCoveringMap_circleSquaringHom.isSplitEpi_permutationLocalSystemAugmentation ℚ
    finite_fiber_circleSquaringHom 2 natCard_fiber_circleSquaringHom

/-- Explicit decomposition of the rational permutation local system of `circleSquaringHom` into
the constant rational local system and the antipodal sign local system on `Circle`. -/
def circleSquaringPermutationIsoRat :
    isCoveringMap_circleSquaringHom.permutationLocalSystem ℚ ≅
      ((constantFunctor (TopCat.of Circle)).obj (ModuleCat.of ℚ ℚ)) ⊞
        isCoveringMap_circleSquaringHom.signLocalSystem ℚ circleAntipodalMap
          circleSquaringHom_comp_antipodal := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact isCoveringMap_circleSquaringHom.doubleCoverPermutationIso ℚ circleAntipodalMap
    circleSquaringHom_comp_antipodal Circle.neg_ne_self
    (fun e e' h ↦ (circleSquaringHom_eq_iff e e').mp h)
    (Circle.isQuotientCoveringMap_npow 2).surjective

end CircleDoubleCover

end LocalCoefficientSystem
