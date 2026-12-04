module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Rep.Iso
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.RepresentationTheory.FiniteIndex
import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro
import TauCeti.RepresentationTheory.OfMulAction

/-!
# Explicit Group Homology and Induced Maps for Small Finite Groups

General functoriality, inner conjugation, normal-subgroup transfer-after-corestriction, and
explicit integral/mod-`p` group homology and inversion-automorphism computations for finite cyclic
groups on Mathlib's canonical `groupHomology` with trivial coefficients (`Rep.trivial`).

## Main declarations

* General functoriality & transfer:
  `groupHomology.trivialResHom`, `groupHomology.map_injective_of_leftInverse`,
  `groupHomology.H0TrivialLinearEquiv`, `groupHomology.map_zero_trivial_bijective`,
  `groupHomology.map_zero_trivial_injective`, `groupHomology.innerConjHom`,
  `groupHomology.map_innerConjHom_eq_id`, `groupHomology.map_eq_of_conj_trivial`,
  `groupHomology.normalConjAut`, `groupHomology.map_subtype_comp_transfer_eq_sum_conj`.
* Cyclic groups:
  `groupHomology.cyclicTrivialZModLinearEquiv`, `groupHomology.finrank_cyclic_zmod`,
  `groupHomology.cyclicTrivialIntLinearEquivOdd`, `groupHomology.map_inv_cyclic`.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory Rep Representation

namespace groupHomology

/-! ### Section 1: General Functoriality, Inner Conjugation, and Normal Transfer -/

section GeneralHelpers

variable {k : Type u} [CommRing k]

/-- Canonical identity morphism `Rep.trivial k H A ⟶ Rep.res f (Rep.trivial k G A)` for trivial
representations along a group homomorphism `f : H →* G`. -/
def trivialResHom {H G : Type u} [Group H] [Group G] (f : H →* G)
    (A : Type u) [AddCommGroup A] [Module k A] :
    Rep.trivial k H A ⟶ Rep.res f (Rep.trivial k G A) :=
  Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl }

/-- Defining expression for `trivialResHom`. -/
theorem trivialResHom_def {H G : Type u} [Group H] [Group G] (f : H →* G)
    (A : Type u) [AddCommGroup A] [Module k A] :
    trivialResHom (k := k) f A =
      Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl } := by
  rfl

@[simp, grind =]
theorem trivialResHom_hom_apply {H G : Type u} [Group H] [Group G] (f : H →* G)
    (A : Type u) [AddCommGroup A] [Module k A] (a : A) :
    (trivialResHom (k := k) f A).hom a = a := by
  rfl

/-- A group homomorphism with a left inverse (retraction) induces an injective map on group homology
with arbitrary trivial coefficients in every degree. -/
theorem map_injective_of_leftInverse {H G : Type u} [Group H] [Group G]
    (i : H →* G) (r : G →* H) (hri : r.comp i = MonoidHom.id H)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    Function.Injective (groupHomology.map i (trivialResHom (k := k) i A) q) := by
  have hcomp :
      groupHomology.map i (trivialResHom (k := k) i A) q ≫
        groupHomology.map r (trivialResHom (k := k) r A) q =
      𝟙 (groupHomology (Rep.trivial k H A) q) := by
    rw [← groupHomology.map_comp]
    exact (groupHomology.map_congr (B := Rep.trivial k H A) hri
      (LinearMap.ext fun _ ↦ rfl) q).trans
      (groupHomology.map_id (A := Rep.trivial k H A) (n := q))
  exact Function.LeftInverse.injective (g := groupHomology.map r (trivialResHom (k := k) r A) q)
    fun x ↦ by
      have := ConcreteCategory.congr_hom hcomp x
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
        using this

/-- Linear equivalence on group homology with trivial coefficients induced by `e : H ≃* G`. -/
def trivialMapLinearEquiv {H G : Type u} [Group H] [Group G] (e : H ≃* G)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    groupHomology (Rep.trivial k H A) q ≃ₗ[k] groupHomology (Rep.trivial k G A) q :=
  (groupHomology.mapIso (A := Rep.trivial k H A) (B := Rep.trivial k G A) e
    (LinearEquiv.refl k A) (fun _ ↦ rfl) q).toLinearEquiv

theorem trivialMapLinearEquiv_def {H G : Type u} [Group H] [Group G] (e : H ≃* G)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    trivialMapLinearEquiv (k := k) e A q =
      (groupHomology.mapIso (A := Rep.trivial k H A) (B := Rep.trivial k G A) e
        (LinearEquiv.refl k A) (fun _ ↦ rfl) q).toLinearEquiv := by
  rfl

@[simp, grind =]
theorem trivialMapLinearEquiv_apply {H G : Type u} [Group H] [Group G] (e : H ≃* G)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ)
    (x : groupHomology (Rep.trivial k H A) q) :
    trivialMapLinearEquiv (k := k) e A q x =
      groupHomology.map e.toMonoidHom (trivialResHom (k := k) e.toMonoidHom A) q x := by
  rfl

@[simp, grind =]
theorem trivialMapLinearEquiv_symm_apply {H G : Type u} [Group H] [Group G] (e : H ≃* G)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ)
    (x : groupHomology (Rep.trivial k G A) q) :
    (trivialMapLinearEquiv (k := k) e A q).symm x =
      groupHomology.map e.symm.toMonoidHom (trivialResHom (k := k) e.symm.toMonoidHom A) q x := by
  rfl

/-- Degree-zero group homology with trivial coefficients is canonically isomorphic to `A`. -/
def H0TrivialLinearEquiv (G : Type u) [Group G] (A : Type u) [AddCommGroup A] [Module k A] :
    groupHomology (Rep.trivial k G A) 0 ≃ₗ[k] A :=
  (groupHomology.H0IsoOfIsTrivial (Rep.trivial k G A)).toLinearEquiv

theorem H0TrivialLinearEquiv_def (G : Type u) [Group G] (A : Type u) [AddCommGroup A] [Module k A] :
    H0TrivialLinearEquiv (k := k) G A =
      (groupHomology.H0IsoOfIsTrivial (Rep.trivial k G A)).toLinearEquiv := by
  rfl

@[simp, grind =]
theorem H0TrivialLinearEquiv_symm_apply (G : Type u) [Group G] (A : Type u) [AddCommGroup A]
    [Module k A] (a : A) :
    (H0TrivialLinearEquiv (k := k) G A).symm a =
      groupHomology.H0π (Rep.trivial k G A) a := by
  change (groupHomology.H0IsoOfIsTrivial (Rep.trivial k G A)).inv a = _
  rw [groupHomology.H0IsoOfIsTrivial_inv_eq_π]

@[simp, grind =]
theorem H0TrivialLinearEquiv_H0π (G : Type u) [Group G] (A : Type u) [AddCommGroup A]
    [Module k A] (a : A) :
    H0TrivialLinearEquiv (k := k) G A (groupHomology.H0π (Rep.trivial k G A) a) = a := by
  rw [← H0TrivialLinearEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- For trivial coefficients, any group homomorphism induces a bijective map on `H₀`. -/
theorem map_zero_trivial_bijective {H G : Type u} [Group H] [Group G] (f : H →* G)
    (A : Type u) [AddCommGroup A] [Module k A] :
    Function.Bijective (groupHomology.map f (trivialResHom (k := k) f A) 0) := by
  have hsq : groupHomology.map f (trivialResHom (k := k) f A) 0 ≫
      (groupHomology.H0IsoOfIsTrivial (Rep.trivial k G A)).hom =
      (groupHomology.H0IsoOfIsTrivial (Rep.trivial k H A)).hom := by
    rw [← cancel_epi (groupHomology.H0π (Rep.trivial k H A))]; ext a
    change H0TrivialLinearEquiv G A (groupHomology.map f (trivialResHom (k := k) f A) 0
      (groupHomology.H0π (Rep.trivial k H A) a)) =
      H0TrivialLinearEquiv H A (groupHomology.H0π (Rep.trivial k H A) a)
    rw [groupHomology.H0π_comp_map_apply, trivialResHom_hom_apply,
      H0TrivialLinearEquiv_H0π, H0TrivialLinearEquiv_H0π]
  have hbij : Function.Bijective (groupHomology.map f (trivialResHom (k := k) f A) 0 ≫
      (groupHomology.H0IsoOfIsTrivial (Rep.trivial k G A)).hom) := by
    rw [hsq]; exact ConcreteCategory.bijective_of_isIso _
  exact (Function.Bijective.of_comp_iff'
    (ConcreteCategory.bijective_of_isIso
      (groupHomology.H0IsoOfIsTrivial (Rep.trivial k G A)).hom) _).1 hbij

/-- For trivial coefficients, any group homomorphism induces an injective map on `H₀`. -/
theorem map_zero_trivial_injective {H G : Type u} [Group H] [Group G] (f : H →* G)
    (A : Type u) [AddCommGroup A] [Module k A] :
    Function.Injective (groupHomology.map f (trivialResHom (k := k) f A) 0) :=
  (map_zero_trivial_bijective (k := k) f A).1

/-- For a `G`-representation `B` and `g : G`, multiplication by `g` is a `G`-equivariant morphism
`B ⟶ Res(conj g)(B)`. -/
def innerConjHom {G : Type u} [Group G] (B : Rep.{u} k G) (g : G) :
    B ⟶ Rep.res (MulAut.conj g).toMonoidHom B :=
  Rep.ofHom
    { toLinearMap := B.ρ g
      isIntertwining' := fun h ↦ LinearMap.ext fun b ↦ by
        change (B.ρ g) ((B.ρ h) b) = (B.ρ (g * h * g⁻¹)) ((B.ρ g) b)
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel_right] }

/-- Defining expression for `innerConjHom`. -/
theorem innerConjHom_def {G : Type u} [Group G] (B : Rep.{u} k G) (g : G) :
    innerConjHom B g = Rep.ofHom
      { toLinearMap := B.ρ g
        isIntertwining' := fun h ↦ LinearMap.ext fun b ↦ by
          change (B.ρ g) ((B.ρ h) b) = (B.ρ (g * h * g⁻¹)) ((B.ρ g) b)
          rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
            inv_mul_cancel_right] } := by
  rfl

@[simp, grind =]
theorem innerConjHom_hom_apply {G : Type u} [Group G] (B : Rep.{u} k G) (g : G) (b : B) :
    (innerConjHom B g).hom b = B.ρ g b := by
  rfl

/-- Inner conjugation acts as the identity on `groupHomology` in every degree. -/
theorem map_innerConjHom_eq_id {G : Type u} [Group G] (A : Rep.{u} k G) (g : G) (q : ℕ) :
    groupHomology.map (MulAut.conj g).toMonoidHom (innerConjHom A g) q =
      𝟙 (groupHomology A q) := by
  classical
  let P := Rep.barResolution k G
  let f : G →* G := (MulAut.conj g).toMonoidHom
  let α : P.complex ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj P.complex :=
    { f := fun n ↦ innerConjHom (P.complex.X n) g
      comm' := fun i j _ ↦ by
        ext x; exact LinearMap.congr_fun ((P.complex.d i j).hom.isIntertwining' g) x }
  have hα : α.f 0 ≫ ((Rep.resFunctor f).map (P.π.f 0)) =
      P.π.f 0 ≫ trivialResHom (k := k) f k := by
    ext x; exact LinearMap.congr_fun ((P.π.f 0).hom.isIntertwining' g) x
  have hchain : f.coinvariantsTensorChainMap (innerConjHom A g) α =
      𝟙 (P.complex.coinvariantsTensorObj A) := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦
      Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun a c ↦ ?_)
    change ((f.coinvariantsTensorChainMap (innerConjHom A g) α).f n).hom
        (Rep.coinvariantsTensorMk A (P.complex.X n) a c) = _
    rw [MonoidHom.coinvariantsTensorChainMap_f_mk]
    exact Representation.Coinvariants.mk_self_apply (A ⊗ P.complex.X n).ρ g (a ⊗ₜ[k] c)
  have hnat := f.groupHomologyIso_hom_naturality (innerConjHom A g) P P α hα q
  rw [hchain, HomologicalComplex.homologyMap_id, Category.comp_id] at hnat
  exact (cancel_mono (groupHomologyIso A q P).hom).1 (hnat.trans (Category.id_comp _).symm)

/-- Conjugate group homomorphisms induce the same map on group homology with trivial coefficients
in every degree. -/
theorem map_eq_of_conj_trivial {H G : Type u} [Group H] [Group G] (f : H →* G) (g : G)
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    groupHomology.map ((MulAut.conj g).toMonoidHom.comp f)
        (trivialResHom (k := k) ((MulAut.conj g).toMonoidHom.comp f) A) q =
      groupHomology.map f (trivialResHom (k := k) f A) q := by
  have hinner : innerConjHom (Rep.trivial k G A) g =
      trivialResHom (k := k) (MulAut.conj g).toMonoidHom A :=
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))
  have hcomp := groupHomology.map_comp f (MulAut.conj g).toMonoidHom
    (trivialResHom (k := k) f A) (trivialResHom (k := k) (MulAut.conj g).toMonoidHom A) q
  rw [← hinner, map_innerConjHom_eq_id, Category.comp_id] at hcomp
  exact (groupHomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) q).trans hcomp

/-- Conjugation automorphism `n ↦ g * n * g⁻¹` of a normal subgroup `N ◁ G`. -/
def normalConjAut {G : Type u} [Group G] (N : Subgroup G) [hN : N.Normal] (g : G) : N ≃* N where
  toFun n := ⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩
  invFun n := ⟨g⁻¹ * n.1 * g, by simpa only [inv_inv] using hN.conj_mem n.1 n.2 g⁻¹⟩
  left_inv n := by ext; change g⁻¹ * (g * n.1 * g⁻¹) * g = n.1; group
  right_inv n := by ext; change g * (g⁻¹ * n.1 * g) * g⁻¹ = n.1; group
  map_mul' a b := by
    ext; change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group

/-- Defining equation for `normalConjAut`. -/
theorem normalConjAut_def {G : Type u} [Group G] (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    (normalConjAut N g n : G) = g * n.1 * g⁻¹ := by
  rfl

@[simp, grind =]
theorem normalConjAut_coe {G : Type u} [Group G] (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    (normalConjAut N g n : G) = g * n.1 * g⁻¹ := by
  rfl

/-- For `N ◁ G` and `u : G`, `IndV.mk u` is `N`-equivariant into `Res_N Ind_N^G`. -/
private def indNormalShiftGen {G : Type u} [Group G] (N : Subgroup G) [hN : N.Normal]
    (A : Type u) [AddCommGroup A] [Module k A] (u : G) :
    Rep.res N.subtype (Rep.trivial k G A) ⟶
      Rep.res N.subtype (Rep.ind N.subtype (Rep.res N.subtype (Rep.trivial k G A))) :=
  let MN := Rep.res N.subtype (Rep.trivial k G A)
  Rep.ofHom
    { toLinearMap := Representation.IndV.mk N.subtype MN.ρ u
      isIntertwining' := fun n ↦ LinearMap.ext fun a ↦ by
        change Representation.IndV.mk N.subtype MN.ρ u a =
          Representation.ind N.subtype MN.ρ n.1 (Representation.IndV.mk N.subtype MN.ρ u a)
        rw [Representation.ind_mk]
        let m : N := ⟨u * n.1⁻¹ * u⁻¹, hN.conj_mem n.1⁻¹ (N.inv_mem n.2) u⟩
        have hmul : m • u = u * n.1⁻¹ := by simp [Subgroup.smul_def, m]
        simpa [Representation.IndV.mk, Representation.ofMulAction_single, hmul, MN] using
          Representation.Coinvariants.mk_tmul_inv
            ((Representation.leftRegular k G).comp N.subtype) MN.ρ
            (MonoidAlgebra.single u (1 : k)) a m }

/-- For `N ◁ G` and `u : G`, left translation `IndV.mk h a ↦ IndV.mk (u * h) a` on `Ind_N^G A`. -/
private def indNormalShift {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (A : Type u) [AddCommGroup A] [Module k A] (u : G) :
    Rep.ind N.subtype (Rep.res N.subtype (Rep.trivial k G A)) ⟶
      Rep.ind N.subtype (Rep.res N.subtype (Rep.trivial k G A)) :=
  (Rep.indResHomEquiv N.subtype _ _).symm (indNormalShiftGen (k := k) N A u)

private theorem indNormalShift_mk {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (A : Type u) [AddCommGroup A] [Module k A] (u h : G) (a : A) :
    (indNormalShift (k := k) N A u).hom
        (Representation.IndV.mk N.subtype (Rep.res N.subtype (Rep.trivial k G A)).ρ h a) =
      Representation.IndV.mk N.subtype (Rep.res N.subtype (Rep.trivial k G A)).ρ (u * h) a := by
  let MN := Rep.res N.subtype (Rep.trivial k G A)
  have h1 : Representation.IndV.mk N.subtype MN.ρ h a =
      Representation.ind N.subtype MN.ρ h⁻¹ (Representation.IndV.mk N.subtype MN.ρ 1 a) := by
    rw [Representation.ind_mk, one_mul, inv_inv]
  have hinter : (indNormalShift (k := k) N A u).hom
        (Representation.ind N.subtype MN.ρ h⁻¹ (Representation.IndV.mk N.subtype MN.ρ 1 a)) =
      Representation.ind N.subtype MN.ρ h⁻¹
        ((indNormalShift (k := k) N A u).hom (Representation.IndV.mk N.subtype MN.ρ 1 a)) :=
    LinearMap.congr_fun ((indNormalShift (k := k) N A u).hom.isIntertwining' h⁻¹)
      (Representation.IndV.mk N.subtype MN.ρ 1 a)
  have hunit : (indNormalShift (k := k) N A u).hom (Representation.IndV.mk N.subtype MN.ρ 1 a) =
      Representation.IndV.mk N.subtype MN.ρ u a :=
    LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap
      (Rep.hom_ext_iff.1 ((Rep.indResHomEquiv N.subtype MN _).apply_symm_apply _))) a
  rw [h1, hinter, hunit, Representation.ind_mk, inv_inv]

/-- Canonical bijection `Quotient (rightRel N) ≃ G ⧸ N` sending `⟦g⟧ ↦ ⟦g⟧` for `N ◁ G`. -/
private def normalRightCosetEquivLeft {G : Type u} [Group G] (N : Subgroup G) [hN : N.Normal] :
    Quotient (QuotientGroup.rightRel N) ≃ G ⧸ N where
  toFun := Quotient.map' id fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply]; rw [QuotientGroup.rightRel_apply] at hab
    simpa [mul_assoc] using hN.conj_mem _ hab a⁻¹
  invFun := Quotient.map' id fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply]; rw [QuotientGroup.leftRel_apply] at hab
    simpa [mul_assoc] using hN.conj_mem _ hab a
  left_inv c := Quotient.inductionOn' c fun _ ↦ rfl
  right_inv c := Quotient.inductionOn' c fun _ ↦ rfl

/-- **Normal-subgroup transfer-after-corestriction formula.** For a normal finite-index subgroup
`N ◁ G` and trivial coefficients `A`, corestriction `H_q(N, A) ⟶ H_q(G, A)` followed by transfer
`H_q(G, A) ⟶ H_q(N, A)` is the sum of the conjugation actions of coset representatives of `G ⧸ N`.
-/
theorem map_subtype_comp_transfer_eq_sum_conj {G : Type u} [Group G] (N : Subgroup G)
    [hN : N.Normal] [N.FiniteIndex] [Fintype (G ⧸ N)]
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    groupHomology.map N.subtype (𝟙 (Rep.res N.subtype (Rep.trivial k G A))) q ≫
        TauCeti.groupHomology.transfer (Rep.trivial k G A) N q =
      ∑ c : G ⧸ N,
        groupHomology.map (normalConjAut N c.out).toMonoidHom
          (Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl } :
            Rep.res N.subtype (Rep.trivial k G A) ⟶
              Rep.res (normalConjAut N c.out).toMonoidHom
                (Rep.res N.subtype (Rep.trivial k G A))) q := by
  classical
  have : Fintype (Quotient (QuotientGroup.rightRel N)) :=
    Fintype.ofEquiv (G ⧸ N) (normalRightCosetEquivLeft N).symm
  let M : Rep.{u} k G := Rep.trivial k G A
  let MN : Rep.{u} k N := Rep.res N.subtype M
  let IM : Rep.{u} k G := Rep.ind N.subtype MN
  let adjIR := Rep.indResAdjunction.{u, u, u, u} k N.subtype
  let adjRI := Rep.resIndAdjunction.{u, u, u} k N
  have hcu : adjIR.counit.app M ≫ adjRI.unit.app M =
      ∑ c : G ⧸ N, indNormalShift (k := k) N A c.out := by
    apply (Rep.indResHomEquiv N.subtype MN IM).injective
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a ↦ ?_))
    have hL : (Rep.indResHomEquiv N.subtype MN IM
        (adjIR.counit.app M ≫ adjRI.unit.app M)).hom a = (adjRI.unit.app M).hom a := by
      change (adjRI.unit.app M).hom
        ((adjIR.counit.app M).hom (Representation.IndV.mk N.subtype MN.ρ 1 a)) = _
      have hc : (adjIR.counit.app M).hom (Representation.IndV.mk N.subtype MN.ρ 1 a) = a := by
        simp [adjIR, Rep.indResAdjunction, Rep.indResHomEquiv, M, MN]
      rw [hc]
    have hR : (Rep.indResHomEquiv N.subtype MN IM
        (∑ c : G ⧸ N, indNormalShift (k := k) N A c.out)).hom a =
        ∑ c : G ⧸ N, Representation.IndV.mk N.subtype MN.ρ c.out a := by
      rw [map_sum]
      have hsum : ∀ (s : Finset (G ⧸ N)),
          (∑ c ∈ s, (Rep.indResHomEquiv N.subtype MN IM)
            (indNormalShift (k := k) N A c.out)).hom a =
            ∑ c ∈ s, Representation.IndV.mk N.subtype MN.ρ c.out a := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons c s _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change ((Rep.indResHomEquiv N.subtype MN IM)
              (indNormalShift (k := k) N A c.out)).hom a +
              (∑ x ∈ s, (Rep.indResHomEquiv N.subtype MN IM)
                (indNormalShift (k := k) N A x.out)).hom a = _
          rw [ih]; congr 1
          change (indNormalShift (k := k) N A c.out).hom
            (Representation.IndV.mk N.subtype MN.ρ 1 a) = _
          rw [indNormalShift_mk, mul_one]
      exact hsum Finset.univ
    change (Rep.indResHomEquiv N.subtype MN IM
        (adjIR.counit.app M ≫ adjRI.unit.app M)).hom a =
      (Rep.indResHomEquiv N.subtype MN IM
        (∑ c : G ⧸ N, indNormalShift (k := k) N A c.out)).hom a
    rw [hL, hR]
    have hunit : (adjRI.unit.app M).hom a =
        ∑ c : Quotient (QuotientGroup.rightRel N),
          Representation.IndV.mk N.subtype MN.ρ c.out a := by
      have hco : (Rep.indCoindIso.{u, u, u} MN).inv.hom
          (((Rep.resCoindAdjunction k N.subtype).unit.app M).hom a) =
          Rep.coindToInd MN (((Rep.resCoindAdjunction k N.subtype).unit.app M).hom a) :=
        LinearMap.congr_fun (Rep.indCoindIso_inv_hom_toLinearMap.{u, u, u} MN) _
      rw [Rep.resIndAdjunction_unit_app, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
        hco, Rep.coindToInd_apply]
      refine Finset.sum_equiv (Equiv.refl _) (by simp) fun c _ ↦ ?_
      conv_lhs => rw [← Quotient.out_eq c]
      rw [Quotient.liftOn_mk]; rfl
    rw [hunit]
    refine Finset.sum_equiv (normalRightCosetEquivLeft N) (by simp) fun c _ ↦ ?_
    have hrel : QuotientGroup.rightRel N c.out (normalRightCosetEquivLeft N c).out := by
      refine Quotient.exact ?_
      rw [Quotient.out_eq]
      conv_rhs =>
        rw [show Quotient.mk (QuotientGroup.rightRel N) (normalRightCosetEquivLeft N c).out =
          (normalRightCosetEquivLeft N).symm
            (Quotient.mk (QuotientGroup.leftRel N) (normalRightCosetEquivLeft N c).out) from rfl]
      rw [Quotient.out_eq, (normalRightCosetEquivLeft N).symm_apply_apply]
    let m : N := ⟨(normalRightCosetEquivLeft N c).out * c.out⁻¹,
      (QuotientGroup.rightRel_apply.1 hrel)⟩
    have hmul : m • c.out = (normalRightCosetEquivLeft N c).out := by simp [Subgroup.smul_def, m]
    simpa [Representation.IndV.mk, Representation.ofMulAction_single, hmul, MN, M] using
      Representation.Coinvariants.mk_tmul_inv ((Representation.leftRegular k G).comp N.subtype)
        MN.ρ (MonoidAlgebra.single c.out (1 : k)) a m
  have hshift (u : G) :
      (groupHomology.indIso N MN q).inv ≫
          (groupHomology.functor k G q).map (indNormalShift (k := k) N A u) =
        groupHomology.map (normalConjAut N u).toMonoidHom
          (Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl } :
            MN ⟶ Rep.res (normalConjAut N u).toMonoidHom MN) q ≫
          (groupHomology.indIso N MN q).inv := by
    let shiftRes : IM ⟶ Rep.res (MonoidHom.id G) IM :=
      Rep.ofHom
        { toLinearMap := (indNormalShift (k := k) N A u).hom.toLinearMap
          isIntertwining' := (indNormalShift (k := k) N A u).hom.isIntertwining' }
    have hshiftEq :
        (groupHomology.functor k G q).map (indNormalShift (k := k) N A u) =
          groupHomology.map (MonoidHom.id G) shiftRes q := by
      rw [groupHomology.functor_map]
      exact groupHomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) q
    rw [TauCeti.groupHomology.indIso_inv, hshiftEq]
    have hLcomp :
        groupHomology.map N.subtype (adjIR.unit.app MN) q ≫
          groupHomology.map (MonoidHom.id G) shiftRes q =
        groupHomology.map ((MonoidHom.id G).comp N.subtype)
          (adjIR.unit.app MN ≫ (Rep.resFunctor N.subtype).map shiftRes) q :=
      (groupHomology.map_comp (A := MN) (B := IM) (C := IM) N.subtype (MonoidHom.id G)
        (adjIR.unit.app MN) shiftRes q).symm
    refine hLcomp.trans ?_
    rw [← groupHomology.map_comp]
    have hstep :
        groupHomology.map ((MulAut.conj u).toMonoidHom.comp ((MonoidHom.id G).comp N.subtype))
            ((adjIR.unit.app MN ≫ (Rep.resFunctor N.subtype).map shiftRes) ≫
              (Rep.resFunctor ((MonoidHom.id G).comp N.subtype)).map (innerConjHom IM u)) q =
          groupHomology.map ((MonoidHom.id G).comp N.subtype)
            (adjIR.unit.app MN ≫ (Rep.resFunctor N.subtype).map shiftRes) q :=
      (groupHomology.map_comp (A := MN) (B := IM) (C := IM)
        ((MonoidHom.id G).comp N.subtype) (MulAut.conj u).toMonoidHom
        (adjIR.unit.app MN ≫ (Rep.resFunctor N.subtype).map shiftRes)
        (innerConjHom IM u) q).trans
        ((congrArg (groupHomology.map ((MonoidHom.id G).comp N.subtype)
          (adjIR.unit.app MN ≫ (Rep.resFunctor N.subtype).map shiftRes) q ≫ ·)
          (map_innerConjHom_eq_id IM u q)).trans (Category.comp_id _))
    refine hstep.symm.trans ?_
    refine groupHomology.map_congr (by ext n; simp) (LinearMap.ext fun a ↦ ?_) q
    change (innerConjHom IM u).hom
        ((indNormalShift (k := k) N A u).hom ((adjIR.unit.app MN).hom a)) =
      (adjIR.unit.app MN).hom a
    have hmk : (adjIR.unit.app MN).hom a = Representation.IndV.mk N.subtype MN.ρ 1 a := by
      simp [adjIR, Rep.indResAdjunction, Rep.indResHomEquiv, MN]
    rw [hmk, indNormalShift_mk, mul_one, innerConjHom_hom_apply]
    change Representation.ind N.subtype MN.ρ u (Representation.IndV.mk N.subtype MN.ρ u a) = _
    rw [Representation.ind_mk, mul_inv_cancel]
  have hfunAdd : (groupHomology.functor k G q).Additive := by
    have : (groupHomology.chainsFunctor k G).Additive := TauCeti.groupHomology.chainsFunctorAdditive
    exact inferInstanceAs
      (groupHomology.chainsFunctor k G ⋙ HomologicalComplex.homologyFunctor _ _ q).Additive
  have hcomp_cu : (groupHomology.functor k G q).map (adjIR.counit.app M) ≫
      (groupHomology.functor k G q).map (adjRI.unit.app M) =
      ∑ c : G ⧸ N, (groupHomology.functor k G q).map (indNormalShift (k := k) N A c.out) := by
    rw [← Functor.map_comp, hcu]
    exact Functor.map_sum (groupHomology.functor k G q)
      (fun c : G ⧸ N ↦ indNormalShift (k := k) N A c.out) Finset.univ
  refine (cancel_mono (groupHomology.indIso N MN q).inv).1 ?_
  have h1 : (groupHomology.map N.subtype (𝟙 MN) q ≫ TauCeti.groupHomology.transfer M N q) ≫
      (groupHomology.indIso N MN q).inv =
      (groupHomology.indIso N MN q).inv ≫
        ((groupHomology.functor k G q).map (adjIR.counit.app M) ≫
          (groupHomology.functor k G q).map (adjRI.unit.app M)) := by
    rw [Category.assoc, TauCeti.groupHomology.transfer_comp_indIso_inv]
    exact (congrArg (· ≫ _)
      (TauCeti.groupHomology.indIso_inv_comp_map_counit N M q).symm).trans (Category.assoc _ _ _)
  refine h1.trans ((congrArg ((groupHomology.indIso N MN q).inv ≫ ·) hcomp_cu).trans ?_)
  exact (Preadditive.comp_sum _ _ _).trans
    ((Finset.sum_congr rfl fun c _ ↦ hshift c.out).trans (Preadditive.sum_comp _ _ _).symm)

/-- If an endomorphism `φ` of a chain complex of `k`-modules acts as `c • 𝟙` in degree `q`, then
its induced map on `q`-th homology is `c • 𝟙`. -/
private theorem homologyMap_eq_smul_id_of_f_eq {C : ChainComplex (ModuleCat.{u} k) ℕ}
    (φ : C ⟶ C) (q : ℕ) (c : k) (hf : φ.f q = c • 𝟙 (C.X q)) :
    HomologicalComplex.homologyMap φ q = c • 𝟙 (C.homology q) := by
  have hcyc : HomologicalComplex.cyclesMap φ q = c • 𝟙 (C.cycles q) :=
    (cancel_mono (C.iCycles q)).1 (by
      rw [HomologicalComplex.cyclesMap_i, hf, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, Category.comp_id])
  exact (cancel_epi (C.homologyπ q)).1 (by
    rw [HomologicalComplex.homologyπ_naturality, hcyc, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id])

end GeneralHelpers

/-! ### Section 2: Cyclic Groups (`Cₙ`, `Cₚ`, and the Inversion Automorphism) -/

section CyclicGroups

open scoped Pointwise

variable {k : Type u} [CommRing k]

/-- For a finite cyclic group `G` of order divisible by `p`, mod-`p` homology is `ZMod p` in every
degree `q : ℕ`. -/
def cyclicTrivialZModLinearEquiv {G : Type} [Group G] [Finite G] [IsCyclic G]
    (p : ℕ) (hp : p ∣ Nat.card G) (q : ℕ) :
    groupHomology (Rep.trivial (ZMod p) G (ZMod p)) q ≃ₗ[ZMod p] ZMod p := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let : CommGroup G := IsCyclic.commGroup
  let g : G := Classical.choose (IsCyclic.exists_generator (α := G))
  have hg : ∀ x : G, x ∈ Subgroup.zpowers g :=
    Classical.choose_spec (IsCyclic.exists_generator (α := G))
  have hcard : (Nat.card G : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (Nat.card G) p).2 hp
  rcases q with _ | q
  · exact H0TrivialLinearEquiv G (ZMod p)
  · by_cases he : Even (q + 1)
    · have htop : Submodule.torsionBy (ZMod p) (ZMod p) (Nat.card G : ZMod p) = ⊤ := by
        ext x; rw [Submodule.mem_torsionBy_iff, hcard, zero_smul]; simp
      exact (Rep.FiniteCyclicGroup.groupHomologyTrivialLinearEquivEven (ZMod p) (ZMod p) g hg
        (q + 1) he).trans ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv)
    · have hbot : (Nat.card G : ZMod p) • (⊤ : Submodule (ZMod p) (ZMod p)) = ⊥ := by
        rw [hcard]; ext x; simp
      exact (Rep.FiniteCyclicGroup.groupHomologyTrivialLinearEquivOdd (ZMod p) (ZMod p) g hg
        (q + 1) (Nat.not_even_iff_odd.1 he)).trans
        ((Submodule.quotEquivOfEq _ ⊥ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl))

/-- For a prime `p` dividing `|G|` with `G` finite cyclic, `dim_{𝔽_p} H_q(G; 𝔽_p) = 1` for all
`q : ℕ`. -/
theorem finrank_cyclic_zmod {G : Type} [Group G] [Finite G] [IsCyclic G]
    (p : ℕ) [Fact (Nat.Prime p)] (hp : p ∣ Nat.card G) (q : ℕ) :
    Module.finrank (ZMod p) (groupHomology (Rep.trivial (ZMod p) G (ZMod p)) q) = 1 := by
  rw [(cyclicTrivialZModLinearEquiv p hp q).finrank_eq, Module.finrank_self]

/-- Odd-degree integral homology of any finite cyclic group is `ZMod |G|`. -/
def cyclicTrivialIntLinearEquivOdd {G : Type} [Group G] [Finite G] [IsCyclic G]
    (q : ℕ) (hq : Odd q) :
    groupHomology (Rep.trivial ℤ G ℤ) q ≃ₗ[ℤ] ZMod (Nat.card G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let : CommGroup G := IsCyclic.commGroup
  exact Rep.FiniteCyclicGroup.groupHomologyTrivialIntLinearEquivOdd
    (Classical.choose (IsCyclic.exists_generator (α := G)))
    (Classical.choose_spec (IsCyclic.exists_generator (α := G))) q hq

/-- The 4-periodic sign `1` for `q % 4 = 0, 3` and `-1` for `q % 4 = 1, 2`. -/
private def cyclicInvSign (q : ℕ) : ℤ :=
  if q % 4 = 0 ∨ q % 4 = 3 then 1 else -1

/-- Equivariant morphism `k[G] ⟶ Res(inv)(k[G])` sending `1 ↦ cyclicInvSign n • (1 or g⁻¹)`. -/
private def leftRegularInvHom {G : Type u} [CommGroup G] (g : G) (n : ℕ) :
    Rep.leftRegular k G ⟶ Rep.res (MulEquiv.inv G).toMonoidHom (Rep.leftRegular k G) :=
  (Rep.leftRegularHomEquiv (Rep.res (MulEquiv.inv G).toMonoidHom (Rep.leftRegular k G))).symm
    ((cyclicInvSign n : k) • MonoidAlgebra.single (if Even n then 1 else g⁻¹) (1 : k))

private theorem leftRegularInvHom_single {G : Type u} [CommGroup G] (g : G) (n : ℕ)
    (x : G) (r : k) :
    (leftRegularInvHom (k := k) g n).hom (MonoidAlgebra.single x r) =
      (cyclicInvSign n : k) • MonoidAlgebra.single (x⁻¹ * if Even n then 1 else g⁻¹) r := by
  rw [show MonoidAlgebra.single x r = r • MonoidAlgebra.single x (1 : k) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
      map_smul, leftRegularInvHom, Rep.leftRegularHomEquiv_symm_single]
  change r • ((Rep.leftRegular k G).ρ x⁻¹
      ((cyclicInvSign n : k) • MonoidAlgebra.single (if Even n then 1 else g⁻¹) (1 : k))) = _
  rw [map_smul, Representation.ofMulAction_single (k := k) (G := G) (H := G) x⁻¹ _ (1 : k),
    smul_comm, MonoidAlgebra.smul_single]
  simp only [smul_eq_mul, mul_one]

/-- The inversion automorphism `x ↦ x⁻¹` of a finite cyclic group acts on trivial-coefficient
homology `H_q(G, A)` by `+1` when `q ≡ 0, 3 (mod 4)` and by `-1` when `q ≡ 1, 2 (mod 4)`. -/
theorem map_inv_cyclic {G : Type u} [CommGroup G] [Finite G] [IsCyclic G]
    (A : Type u) [AddCommGroup A] [Module k A] (q : ℕ) :
    groupHomology.map (MulEquiv.inv G).toMonoidHom
        (trivialResHom (k := k) (MulEquiv.inv G).toMonoidHom A) q =
      (if q % 4 = 0 ∨ q % 4 = 3 then (1 : k) else -1) •
        𝟙 (groupHomology (Rep.trivial k G A) q) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hg' : ∀ x : G, x ∈ Subgroup.zpowers g⁻¹ := fun x ↦ by
    simpa only [Subgroup.zpowers_inv] using hg x
  let P := Rep.FiniteCyclicGroup.resolution k g⁻¹ hg'
  let invHom : G →* G := (MulEquiv.inv G).toMonoidHom
  have hsign (m : ℕ) : (cyclicInvSign (m + 1) : k) =
      if Even (m + 1) then (cyclicInvSign m : k) else -(cyclicInvSign m : k) := by
    dsimp only [cyclicInvSign]
    rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h
    · simp [h, show (m + 1) % 4 = 1 by omega, show ¬ Even (m + 1) by rw [Nat.even_iff]; omega]
    · simp [h, show (m + 1) % 4 = 2 by omega, show Even (m + 1) by rw [Nat.even_iff]; omega]
    · simp [h, show (m + 1) % 4 = 3 by omega, show ¬ Even (m + 1) by rw [Nat.even_iff]; omega]
    · simp [h, show (m + 1) % 4 = 0 by omega, show Even (m + 1) by rw [Nat.even_iff]; omega]
  let α : P.complex ⟶ ((Rep.resFunctor invHom).mapHomologicalComplex _).obj P.complex :=
    { f := fun n ↦ leftRegularInvHom (k := k) g⁻¹ n
      comm' := by
        rintro i j ⟨rfl⟩
        refine Rep.hom_ext (Representation.IntertwiningMap.ext
          (MonoidAlgebra.lhom_ext' fun y ↦ LinearMap.ext_ring ?_))
        change (P.complex.d (j + 1) j).hom
            ((leftRegularInvHom (k := k) g⁻¹ (j + 1)).hom (MonoidAlgebra.single y 1)) =
          (leftRegularInvHom (k := k) g⁻¹ j).hom
            ((P.complex.d (j + 1) j).hom (MonoidAlgebra.single y 1))
        by_cases hj : Even (j + 1)
        · have hj' : ¬ Even j := by rwa [Nat.even_add_one] at hj
          have hd : P.complex.d (j + 1) j = (Rep.leftRegular k G).norm.asHom := by
            change ((Rep.FiniteCyclicGroup.chainComplexFunctor k g⁻¹).obj _).d (j + 1) j = _
            simp only [Rep.FiniteCyclicGroup.chainComplexFunctor,
              HomologicalComplex.alternatingConst_d, ComplexShape.down_Rel, ite_true, hj]; rfl
          have hnorm (z : G) :
              (Rep.leftRegular k G).norm.asHom.hom (MonoidAlgebra.single z (1 : k)) =
                ∑ w : G, MonoidAlgebra.single (w * z) (1 : k) := by
            simp [Rep.norm, Representation.norm, Rep.leftRegular, Representation.ofMulAction_single]
          rw [hd]
          change (Rep.leftRegular k G).norm.asHom.hom _ = (leftRegularInvHom (k := k) g⁻¹ j).hom
            ((Rep.leftRegular k G).norm.asHom.hom _)
          rw [leftRegularInvHom_single, map_smul, hnorm, hnorm, map_sum]
          simp only [hj, ite_true, mul_one, hsign j, Finset.smul_sum]
          refine (Finset.sum_bijective (fun w : G ↦ w⁻¹ * g)
            ((Equiv.mulRight g).bijective.comp (MulEquiv.inv G).bijective)
            (by simp) fun w _ ↦ ?_).symm
          rw [leftRegularInvHom_single]; simp only [hj', ite_false, inv_inv]
          congr 2; rw [mul_inv]; ac_rfl
        · have hj' : Even j := by rwa [Nat.even_add_one, not_not] at hj
          have hd : P.complex.d (j + 1) j =
              Rep.applyAsHom (Rep.leftRegular k G) g⁻¹ - 𝟙 (Rep.leftRegular k G) := by
            change ((Rep.FiniteCyclicGroup.chainComplexFunctor k g⁻¹).obj _).d (j + 1) j = _
            simp only [Rep.FiniteCyclicGroup.chainComplexFunctor,
              HomologicalComplex.alternatingConst_d, ComplexShape.down_Rel, ite_true, hj, ite_false]
            rfl
          have hsub (z : G) :
              (Rep.applyAsHom (Rep.leftRegular k G) g⁻¹ - 𝟙 (Rep.leftRegular k G)).hom
                  (MonoidAlgebra.single z (1 : k)) =
                MonoidAlgebra.single (g⁻¹ * z) (1 : k) - MonoidAlgebra.single z (1 : k) := by
            simp [Rep.sub_hom, Rep.applyAsHom, Rep.leftRegular, Representation.ofMulAction_single]
          rw [hd]
          change (Rep.applyAsHom (Rep.leftRegular k G) g⁻¹ - 𝟙 (Rep.leftRegular k G)).hom _ =
            (leftRegularInvHom (k := k) g⁻¹ j).hom
              ((Rep.applyAsHom (Rep.leftRegular k G) g⁻¹ - 𝟙 (Rep.leftRegular k G)).hom _)
          rw [leftRegularInvHom_single, map_smul, hsub, hsub, map_sub,
            leftRegularInvHom_single, leftRegularInvHom_single]
          simp only [hj, hj', ite_true, ite_false, inv_inv, hsign j, mul_one, neg_smul,
            show g⁻¹ * (y⁻¹ * g) = y⁻¹ by rw [mul_left_comm, inv_mul_cancel, mul_one],
            show (g⁻¹ * y)⁻¹ = y⁻¹ * g by rw [mul_inv, inv_inv, mul_comm], smul_sub]
          abel }
  have hα : α.f 0 ≫ ((Rep.resFunctor invHom).map (P.π.f 0)) =
      P.π.f 0 ≫ trivialResHom (k := k) invHom k := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext
      (MonoidAlgebra.lhom_ext' fun y ↦ LinearMap.ext_ring ?_))
    change (P.π.f 0).hom ((leftRegularInvHom (k := k) g⁻¹ 0).hom (MonoidAlgebra.single y 1)) =
      (P.π.f 0).hom (MonoidAlgebra.single y 1)
    have hπ (z : G) : (P.π.f 0).hom (MonoidAlgebra.single z (1 : k)) = (1 : k) := by
      change ((Rep.trivial k G k).leftRegularHom (1 : k)).hom (MonoidAlgebra.single z (1 : k)) = 1
      simp
    rw [leftRegularInvHom_single]
    simp only [Even.zero, ite_true, mul_one, cyclicInvSign, Nat.zero_mod, true_or, Int.cast_one,
      one_smul, hπ]
    rfl
  have hnat := invHom.groupHomologyIso_hom_naturality (trivialResHom (k := k) invHom A) P P α hα q
  have hfq : (invHom.coinvariantsTensorChainMap (trivialResHom (k := k) invHom A) α).f q =
      (cyclicInvSign q : k) • 𝟙 ((P.complex.coinvariantsTensorObj (Rep.trivial k G A)).X q) := by
    refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext fun a ↦
      MonoidAlgebra.lhom_ext' fun y ↦ LinearMap.ext_ring ?_)
    have hL : ((invHom.coinvariantsTensorChainMap (trivialResHom (k := k) invHom A) α).f q).hom
        (Rep.coinvariantsTensorMk (Rep.trivial k G A) (P.complex.X q) a
          (MonoidAlgebra.single y (1 : k))) =
        Rep.coinvariantsTensorMk (Rep.trivial k G A) (Rep.leftRegular k G) a
          ((leftRegularInvHom (k := k) g⁻¹ q).hom (MonoidAlgebra.single y 1)) :=
      invHom.coinvariantsTensorChainMap_f_mk (trivialResHom (k := k) invHom A) α q a
        (MonoidAlgebra.single y (1 : k))
    change ((invHom.coinvariantsTensorChainMap (trivialResHom (k := k) invHom A) α).f q).hom
        (Rep.coinvariantsTensorMk (Rep.trivial k G A) (P.complex.X q) a
          (MonoidAlgebra.single y (1 : k))) =
      (cyclicInvSign q : k) • Rep.coinvariantsTensorMk (Rep.trivial k G A) (Rep.leftRegular k G) a
        (MonoidAlgebra.single y (1 : k))
    rw [hL, leftRegularInvHom_single, map_smul]; congr 1
    have hmk (z : G) : Rep.coinvariantsTensorMk (Rep.trivial k G A) (Rep.leftRegular k G) a
        (MonoidAlgebra.single z (1 : k)) =
        Rep.coinvariantsTensorMk (Rep.trivial k G A) (Rep.leftRegular k G) a
          (MonoidAlgebra.single 1 (1 : k)) := by
      rw [Rep.coinvariantsTensorMk_apply, Rep.coinvariantsTensorMk_apply]
      have h1 : (Rep.trivial k G A ⊗ Rep.leftRegular k G).ρ z
          (a ⊗ₜ[k] MonoidAlgebra.single 1 (1 : k)) = a ⊗ₜ[k] MonoidAlgebra.single z (1 : k) := by
        simp [Rep.leftRegular, Representation.ofMulAction_single]
      rw [← h1]; exact Representation.Coinvariants.mk_self_apply _ z _
    rw [hmk _, hmk y]
  rw [homologyMap_eq_smul_id_of_f_eq _ q (cyclicInvSign q : k) hfq,
    Linear.comp_smul, Category.comp_id] at hnat
  have hsign_eq : (cyclicInvSign q : k) = if q % 4 = 0 ∨ q % 4 = 3 then (1 : k) else -1 := by
    dsimp only [cyclicInvSign]; split_ifs <;> simp
  rw [← hsign_eq]
  exact (cancel_mono (groupHomologyIso (Rep.trivial k G A) q P).hom).1
    (by rw [hnat, Linear.smul_comp, Category.id_comp])

end CyclicGroups

end groupHomology
