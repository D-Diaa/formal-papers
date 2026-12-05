module

public import PaperLib.GroupTheory.FarrellCohomology.DihedralHomology
public import PaperLib.GroupTheory.FarrellCohomology.KleinFourAction
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.GroupTheory.SpecificGroups.KleinFour
import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic

/-!
# Alternating Group `A₄` Homology and Induced Maps

Normal Klein four-subgroup `altFourV4 ◁ A₄`, polynomial / binomial-matrix kernel computation for the
order-3 action `v4SigmaMatrix - 1` on `H_q(V₄; 𝔽₂)`, explicit mod-2 Betti numbers of `A₄` matching
Grunewald's Poincaré series `(1 + t³)/((1 - t²)(1 - t³))`, and the Schwermer–Vogtmann lemma on
induced maps for `C₃ ↪ A₄` and `C₂ ↪ A₄`.

## Main declarations

* Normal Klein four-subgroup of `A₄`:
  `groupHomology.altFourV4`, `groupHomology.altFourV4MulEquiv`, `groupHomology.altFourV4_index`.
* Induced maps on homology for order-3 and order-2 subgroups of `A₄` (Schwermer–Vogtmann):
  `groupHomology.map_injective_of_card_three_alternatingFour`,
  `groupHomology.map_one_eq_zero_of_card_two_alternatingFour`,
  `groupHomology.map_injective_int_of_card_two_alternatingFour`,
  `groupHomology.map_injective_zmodTwo_of_card_two_alternatingFour`.
* Explicit `𝔽₂`-homology dimensions of `A₄`:
  `groupHomology.finrank_alternatingGroup_fin_four_zmodTwo`,
  `groupHomology.nontrivial_alternatingGroup_fin_four_zmodTwo`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep Representation

namespace groupHomology

section AlternatingFourHelpers

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩; interval_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem cyclicTwo_eq_one_or (x : CyclicTwo) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
  rcases zmod2_cases (Multiplicative.toAdd x) with h | h
  · exact Or.inl (hx.trans (h ▸ rfl))
  · exact Or.inr (hx.trans (h ▸ rfl))

private theorem cyclicTwo_one_ne : (Multiplicative.ofAdd (1 : ZMod 2) : CyclicTwo) ≠ 1 := by decide

private theorem zmod2_add_self {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (u : M) :
    u + u = 0 := by
  rw [← one_smul (ZMod 2) u, ← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private def mulEquivCyclicTwoOfCardTwo {C : Type} [Group C] (hC : Nat.card C = 2) :
    CyclicTwo ≃* C := by
  classical
  have : Finite C := Nat.finite_of_card_ne_zero (by omega); have : Fintype C := Fintype.ofFinite C
  have hCcard : Fintype.card C = 2 := by simpa [Nat.card_eq_fintype_card] using hC
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  let c : C := Classical.choose (exists_ne (1 : C))
  have hc : c ≠ 1 := Classical.choose_spec (exists_ne (1 : C))
  have hc_univ : ({c, (1 : C)} : Finset C) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hc, hCcard])
  have hc_mul : c * c = 1 := by
    rcases Finset.mem_insert.1 (hc_univ.symm ▸ Finset.mem_univ (c * c)) with h | h
    · exact absurd (mul_left_cancel (h.trans (mul_one c).symm)) hc
    · exact Finset.mem_singleton.1 h
  let g2 : CyclicTwo := Multiplicative.ofAdd (1 : ZMod 2)
  exact {
    toFun := fun x ↦ if x = 1 then 1 else c
    invFun := fun x ↦ if x = 1 then 1 else g2
    left_inv := fun x ↦ by rcases cyclicTwo_eq_one_or x with rfl | rfl <;> simp [hc, g2]
    right_inv := fun x ↦ by
      have hx : x ∈ ({c, (1 : C)} : Finset C) := hc_univ.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hc, g2]
    map_mul' := fun x y ↦ by
      have hg2_mul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        decide
      rcases cyclicTwo_eq_one_or x with rfl | rfl <;> rcases cyclicTwo_eq_one_or y with rfl | rfl
        <;> simp [hc_mul, hg2_mul] }

private theorem map_trivial_comp {k : Type} [CommRing k] {G₁ G₂ G₃ : Type}
    [Group G₁] [Group G₂] [Group G₃] (f : G₁ →* G₂) (g : G₂ →* G₃)
    (A : Type) [AddCommGroup A] [Module k A] (q : ℕ) :
    groupHomology.map f (trivialResHom (k := k) f A) q ≫
        groupHomology.map g (trivialResHom (k := k) g A) q =
      groupHomology.map (g.comp f) (trivialResHom (k := k) (g.comp f) A) q := by
  rw [← groupHomology.map_comp]; refine groupHomology.map_congr rfl (LinearMap.ext fun a ↦ ?_) q
  change (trivialResHom (k := k) g A).hom ((trivialResHom (k := k) f A).hom a) =
    (trivialResHom (k := k) (g.comp f) A).hom a
  rw [trivialResHom_hom_apply, trivialResHom_hom_apply, trivialResHom_hom_apply]

private theorem map_trivial_congr {k : Type} [CommRing k] {H G : Type} [Group H] [Group G]
    {f g : H →* G} (h : f = g) (A : Type) [AddCommGroup A] [Module k A] (q : ℕ) :
    groupHomology.map f (trivialResHom (k := k) f A) q =
      groupHomology.map g (trivialResHom (k := k) g A) q :=
  groupHomology.map_congr h (LinearMap.ext fun a ↦
    (trivialResHom_hom_apply (k := k) f A a).trans
      (trivialResHom_hom_apply (k := k) g A a).symm) q

private theorem map_mulEquiv_injective {k : Type} [CommRing k] {H G : Type} [Group H] [Group G]
    (e : H ≃* G) (A : Type) [AddCommGroup A] [Module k A] (q : ℕ) :
    Function.Injective
      (groupHomology.map e.toMonoidHom (trivialResHom (k := k) e.toMonoidHom A) q) := fun _ _ h ↦
  (trivialMapLinearEquiv (k := k) e A q).injective
    (by simpa only [trivialMapLinearEquiv_apply] using h)

end AlternatingFourHelpers

section AlternatingFourBasic

private abbrev a4v₁ : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

private abbrev a4v₂ : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

private abbrev a4v₃ : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

private abbrev a4Cycle : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

/-- The normal Klein four-subgroup `V₄ ◁ A₄`, consisting of the identity and the three double
transpositions (equivalently all elements `g ∈ A₄` with `g * g = 1`). -/
def altFourV4 : Subgroup (alternatingGroup (Fin 4)) where
  carrier := {g | g * g = 1}
  mul_mem' := by
    intro a b ha hb; change a * a = 1 at ha; change b * b = 1 at hb; change (a * b) * (a * b) = 1
    revert a b ha hb; decide
  one_mem' := mul_one 1
  inv_mem' := by
    intro a ha; change a * a = 1 at ha; change a⁻¹ * a⁻¹ = 1
    rw [show a⁻¹ = a from inv_eq_of_mul_eq_one_right ha, ha]

theorem altFourV4_def : (altFourV4 : Set (alternatingGroup (Fin 4))) = {g | g * g = 1} := by rfl

@[simp, grind =]
theorem mem_altFourV4_iff (g : alternatingGroup (Fin 4)) : g ∈ altFourV4 ↔ g * g = 1 := by rfl

instance instNormalAltFourV4 : altFourV4.Normal where
  conj_mem a ha g := by
    rw [mem_altFourV4_iff] at ha ⊢
    calc g * a * g⁻¹ * (g * a * g⁻¹) = g * (a * a) * g⁻¹ := by group
      _ = 1 := by rw [ha]; group

private theorem a4v₁_mem : a4v₁ ∈ altFourV4 := by rw [mem_altFourV4_iff]; decide

private theorem a4v₂_mem : a4v₂ ∈ altFourV4 := by rw [mem_altFourV4_iff]; decide

private theorem a4v₃_mem : a4v₃ ∈ altFourV4 := by rw [mem_altFourV4_iff]; decide

private theorem altFourV4_val_cases (x : altFourV4) :
    x.1 = 1 ∨ x.1 = a4v₁ ∨ x.1 = a4v₂ ∨ x.1 = a4v₃ := by
  have hx : x.1 * x.1 = 1 := x.2; generalize x.1 = g at hx; revert g hx; decide

private theorem kleinFourProd_val_cases (g : KleinFourProd) :
    g = 1 ∨ g = Multiplicative.ofAdd (1, 0) ∨
      g = Multiplicative.ofAdd (0, 1) ∨ g = Multiplicative.ofAdd (1, 1) := by
  have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
  rcases h : Multiplicative.toAdd g with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  interval_cases a <;> interval_cases b
  · exact Or.inl (hg.trans (h ▸ rfl))
  · exact Or.inr (Or.inr (Or.inl (hg.trans (h ▸ rfl))))
  · exact Or.inr (Or.inl (hg.trans (h ▸ rfl)))
  · exact Or.inr (Or.inr (Or.inr (hg.trans (h ▸ rfl))))

/-- Explicit group isomorphism `altFourV4 ≃* KleinFourProd`. -/
def altFourV4MulEquiv : altFourV4 ≃* KleinFourProd where
  toFun x :=
    if x.1 = 1 then 1 else if x.1 = a4v₁ then Multiplicative.ofAdd (1, 0)
    else if x.1 = a4v₂ then Multiplicative.ofAdd (0, 1) else Multiplicative.ofAdd (1, 1)
  invFun g :=
    if g = 1 then ⟨1, altFourV4.one_mem⟩
    else if g = Multiplicative.ofAdd (1, 0) then ⟨a4v₁, a4v₁_mem⟩
    else if g = Multiplicative.ofAdd (0, 1) then ⟨a4v₂, a4v₂_mem⟩ else ⟨a4v₃, a4v₃_mem⟩
  left_inv x := by
    apply Subtype.ext; rcases altFourV4_val_cases x with h | h | h | h <;> simp only [h] <;> decide
  right_inv g := by rcases kleinFourProd_val_cases g with rfl | rfl | rfl | rfl <;> decide
  map_mul' x y := by
    rcases altFourV4_val_cases x with hx | hx | hx | hx <;>
      rcases altFourV4_val_cases y with hy | hy | hy | hy <;>
      simp only [Subgroup.coe_mul, hx, hy] <;> decide

instance instIsKleinFourAltFourV4 : IsKleinFour altFourV4 where
  card_four := (Nat.card_congr altFourV4MulEquiv.toEquiv).trans IsKleinFour.card_four
  exponent_two := by
    have hexp : ∀ x : altFourV4, x ^ 2 = 1 := fun x ↦ Subtype.ext (by
      change x.1 ^ 2 = 1; rw [pow_two]; exact x.2)
    apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hexp)
    have h2 : orderOf (⟨a4v₁, a4v₁_mem⟩ : altFourV4) = 2 :=
      orderOf_eq_prime (hexp _) fun h ↦ absurd (congrArg Subtype.val h) (by decide)
    rw [← h2]; exact Monoid.order_dvd_exponent _

/-- The Klein four-subgroup `altFourV4` has index `3` in `alternatingGroup (Fin 4)`. -/
theorem altFourV4_index : altFourV4.index = 3 := by
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hmul := altFourV4.index_mul_card; rw [IsKleinFour.card_four, h12] at hmul; omega

/-- Any injective homomorphism from an order-3 group into a group isomorphic to `A₄` induces an
injection on group homology with arbitrary trivial coefficients in every degree. -/
theorem map_injective_of_card_three_alternatingFour {k : Type} [CommRing k]
    {C A : Type} [Group C] [Group A]
    (hC : Nat.card C = 3) (eA : A ≃* alternatingGroup (Fin 4))
    (i : C →* A) (hi : Function.Injective i)
    (M : Type) [AddCommGroup M] [Module k M] (q : ℕ) :
    Function.Injective (groupHomology.map i (trivialResHom (k := k) i M) q) := by
  classical
  have : Finite C := Nat.finite_of_card_ne_zero (by omega); have : Fintype C := Fintype.ofFinite C
  let π := QuotientGroup.mk' altFourV4
  let φ : C →* alternatingGroup (Fin 4) ⧸ altFourV4 := π.comp (eA.toMonoidHom.comp i)
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun x hx ↦ by
    have hsq : eA (i x) * eA (i x) = 1 := (QuotientGroup.eq_one_iff _).1 hx
    have hx3 : x ^ 3 = 1 := by
      have h1 := pow_card_eq_one (x := x); rwa [← Nat.card_eq_fintype_card, hC] at h1
    have hcube : eA (i x) ^ 3 = 1 := by rw [← map_pow, ← map_pow, hx3, map_one, map_one]
    rw [pow_succ, pow_two, hsq, one_mul] at hcube
    exact hi (eA.injective (hcube.trans (map_one eA).symm) |>.trans (map_one i).symm)
  let eQ : C ≃* alternatingGroup (Fin 4) ⧸ altFourV4 := MulEquiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hC]; exact altFourV4_index.symm⟩)
  refine map_injective_of_leftInverse (k := k) i
    (eQ.symm.toMonoidHom.comp (π.comp eA.toMonoidHom)) (by ext x; exact eQ.symm_apply_apply x) M q

private theorem three_nsmul_H1_alternatingFour {k : Type} [CommRing k]
    (M : Type) [AddCommGroup M] [Module k M]
    (z : groupHomology (Rep.trivial k (alternatingGroup (Fin 4)) M) 1) :
    3 • z = 0 := by
  have hab_comm (a b : alternatingGroup (Fin 4)) : Group.Abelianization.of (a * b * a⁻¹ * b⁻¹) =
    1 := by
    simp only [map_mul, map_inv]
    rw [mul_right_comm (Group.Abelianization.of a) (Group.Abelianization.of b), mul_inv_cancel,
      one_mul,
      mul_inv_cancel]
  have hv1 : Group.Abelianization.of a4v₁ = 1 :=
    (congrArg Group.Abelianization.of (show a4v₁ =
      a4Cycle * a4v₂ * a4Cycle⁻¹ * a4v₂⁻¹ by decide)).trans
      (hab_comm _ _)
  have hv2 : Group.Abelianization.of a4v₂ = 1 :=
    (congrArg Group.Abelianization.of (show a4v₂ =
      a4Cycle * a4v₃ * a4Cycle⁻¹ * a4v₃⁻¹ by decide)).trans
      (hab_comm _ _)
  have hv3 : Group.Abelianization.of a4v₃ = 1 :=
    (congrArg Group.Abelianization.of (show a4v₃ =
      a4Cycle * a4v₁ * a4Cycle⁻¹ * a4v₁⁻¹ by decide)).trans
      (hab_comm _ _)
  have hab3 (g : alternatingGroup (Fin 4)) : Group.Abelianization.of g ^ 3 = 1 := by
    have hcase : g ^ 3 = 1 ∨ g ^ 3 = a4v₁ ∨ g ^ 3 = a4v₂ ∨ g ^ 3 = a4v₃ := by revert g; decide
    rw [← map_pow]
    rcases hcase with h | h | h | h <;> rw [h]
    · exact map_one _
    · exact hv1
    · exact hv2
    · exact hv3
  have hab3_all (x : Group.Abelianization (alternatingGroup (Fin 4))) : x ^ 3 = 1 :=
    QuotientGroup.induction_on x hab3
  let e := H1AddEquivOfIsTrivial (Rep.trivial k (alternatingGroup (Fin 4)) M)
  apply e.injective; rw [map_nsmul, map_zero]
  refine TensorProduct.inductionOn (motive := fun t ↦ 3 • t = 0) (e z) (fun a m ↦ ?_)
    (fun x y hx hy ↦ by rw [smul_add, hx, hy, add_zero])
  have ha0 : 3 • a = 0 := hab3_all (Additive.toMul a)
  rw [← Nat.cast_smul_eq_nsmul ℤ, TensorProduct.smul_tmul', Nat.cast_smul_eq_nsmul ℤ, ha0,
    TensorProduct.zero_tmul]

/-- Any homomorphism from an order-2 group into a group isomorphic to `A₄` induces the zero map on
`H₁` with arbitrary trivial coefficients. -/
theorem map_one_eq_zero_of_card_two_alternatingFour {k : Type} [CommRing k]
    {C A : Type} [Group C] [Group A]
    (hC : Nat.card C = 2) (eA : A ≃* alternatingGroup (Fin 4))
    (i : C →* A) (M : Type) [AddCommGroup M] [Module k M] :
    groupHomology.map i (trivialResHom (k := k) i M) 1 = 0 := by
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  change groupHomology.map i (trivialResHom (k := k) i M) 1 x = 0
  set z := groupHomology.map i (trivialResHom (k := k) i M) 1 x
  have h2x : 2 • x = 0 := by have h := groupHomology.natCard_nsmul_eq_zero x; rwa [hC] at h
  have h2z : 2 • z = 0 := by
    change 2 • (groupHomology.map i (trivialResHom (k := k) i M) 1 x) = 0
    rw [← map_nsmul, h2x, map_zero]
  have h3z : 3 • z = 0 := (trivialMapLinearEquiv (k := k) eA M 1).injective <| by
    rw [map_nsmul, map_zero]; exact three_nsmul_H1_alternatingFour M _
  have h32 : 3 • z = 2 • z + z := succ_nsmul z 2
  rw [h3z, h2z, zero_add] at h32; exact h32.symm

private theorem altFour_quotient_bijective :
    Function.Bijective
      (fun r : Fin 3 ↦ (a4Cycle ^ r.1 : alternatingGroup (Fin 4) ⧸ altFourV4)) := by
  classical
  have : Fintype (alternatingGroup (Fin 4) ⧸ altFourV4) := Fintype.ofFinite _
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun r s hrs ↦ ?_, ?_⟩
  · have hmem : ((a4Cycle ^ r.1)⁻¹ * (a4Cycle ^ s.1)) *
        ((a4Cycle ^ r.1)⁻¹ * (a4Cycle ^ s.1)) = 1 :=
      (mem_altFourV4_iff _).1 (QuotientGroup.eq.1 hrs)
    fin_cases r <;> fin_cases s <;> first | rfl | exact absurd hmem (by decide)
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact altFourV4_index.symm

private theorem transferTrivial_altFourV4_eq_sum_cycle {k : Type} [CommRing k]
    (M : Type) [AddCommGroup M] [Module k M] (q : ℕ)
    (y : groupHomology (Rep.trivial k altFourV4 M) q) :
    transferTrivial (k := k) altFourV4 M q
        (groupHomology.map altFourV4.subtype (trivialResHom (k := k) altFourV4.subtype M) q y) =
      ∑ r : Fin 3, normalConjMap (k := k) altFourV4 (a4Cycle ^ r.1) M q y := by
  classical
  have : Fintype (alternatingGroup (Fin 4) ⧸ altFourV4) := Fintype.ofFinite _
  rw [map_comp_transferTrivial_apply]
  let eQ : Fin 3 ≃ alternatingGroup (Fin 4) ⧸ altFourV4 :=
    Equiv.ofBijective _ altFour_quotient_bijective
  refine (Finset.sum_equiv eQ (by simp) fun r _ ↦ ?_).symm
  exact congrFun (congrArg DFunLike.coe
    (normalConjMap_eq_of_mk_eq (k := k) altFourV4 (QuotientGroup.out_eq' (eQ r)).symm M q)) y

/-- Any injective homomorphism from an order-2 group into a group isomorphic to `A₄` induces an
injection on integral group homology in every degree `q > 1`. -/
theorem map_injective_int_of_card_two_alternatingFour
    {C A : Type} [Group C] [Group A]
    (hC : Nat.card C = 2) (eA : A ≃* alternatingGroup (Fin 4))
    (i : C →* A) (hi : Function.Injective i) (q : ℕ) (hq : 1 < q) :
    Function.Injective (groupHomology.map i (trivialResHom (k := ℤ) i ℤ) q) := by
  classical
  have : Finite C := Nat.finite_of_card_ne_zero (by omega); have : Fintype C := Fintype.ofFinite C
  have : NeZero q := ⟨by omega⟩
  rcases Nat.even_or_odd q with hq_even | hq_odd
  · let eC := mulEquivCyclicTwoOfCardTwo hC
    let g2 : CyclicTwo := Multiplicative.ofAdd (1 : ZMod 2)
    let eqv := (trivialMapLinearEquiv (k := ℤ) eC.symm ℤ q).trans
      (Rep.FiniteCyclicGroup.groupHomologyTrivialLinearEquivEven ℤ ℤ g2
        cyclicTwo_mem_zpowers q hq_even)
    have hsubT : Subsingleton (Submodule.torsionBy ℤ ℤ (Nat.card CyclicTwo : ℤ)) :=
      subsingleton_of_forall_eq 0 fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        rw [Submodule.mem_torsionBy_iff, show (Nat.card CyclicTwo : ℤ) = 2 by
          rw [Nat.card_eq_fintype_card]; decide] at hz
        change (2 : ℤ) * z = 0 at hz; change z = 0; omega
    have : Subsingleton (groupHomology (Rep.trivial ℤ C ℤ) q) :=
      eqv.toEquiv.subsingleton_congr.2 hsubT
    exact Function.injective_of_subsingleton _
  · have hq3 : 3 ≤ q := by rcases hq_odd with ⟨m, rfl⟩; omega
    let j0 : C →* alternatingGroup (Fin 4) := eA.toMonoidHom.comp i
    have hj0 : Function.Injective j0 := eA.injective.comp hi
    have hj0_mem (x : C) : j0 x ∈ altFourV4 := by
      rw [mem_altFourV4_iff, ← map_mul]
      have hx2 : x * x = 1 := by
        have h1 := pow_card_eq_one (x := x); rwa [← Nat.card_eq_fintype_card, hC, pow_two] at h1
      rw [hx2, map_one]
    let j : C →* altFourV4 := j0.codRestrict altFourV4 hj0_mem
    have hj : Function.Injective j := fun x y hxy ↦ hj0 (congrArg Subtype.val hxy)
    have hcomp : groupHomology.map i (trivialResHom (k := ℤ) i ℤ) q =
        groupHomology.map j (trivialResHom (k := ℤ) j ℤ) q ≫
        groupHomology.map altFourV4.subtype (trivialResHom (k := ℤ) altFourV4.subtype ℤ) q ≫
        groupHomology.map eA.symm.toMonoidHom (trivialResHom (k := ℤ) _ ℤ) q := by
      rw [map_trivial_comp, map_trivial_comp]
      exact map_trivial_congr (k := ℤ) (by ext x; simp [j, j0]) ℤ q
    let f : Fin 3 → (C →* altFourV4) := fun r ↦
      (normalConjAut altFourV4 (a4Cycle ^ r.1)).toMonoidHom.comp j
    have hf_inj (r : Fin 3) : Function.Injective (f r) :=
      (normalConjAut altFourV4 (a4Cycle ^ r.1)).injective.comp hj
    have hf_dist : Pairwise fun r s ↦ (f r).range ≠ (f s).range := by
      intro r s hrs heq
      let eC := mulEquivCyclicTwoOfCardTwo hC
      let c : C := eC (Multiplicative.ofAdd (1 : ZMod 2))
      have hc : c ≠ 1 := fun h ↦ cyclicTwo_one_ne (eC.injective (h.trans (map_one eC).symm))
      have hjc : j c ≠ 1 := fun h ↦ hc (hj (h.trans (map_one j).symm))
      rcases (heq ▸ ⟨c, rfl⟩ : f r c ∈ (f s).range) with ⟨y, hy⟩
      have hy_cases : y = 1 ∨ y = c := by
        rcases cyclicTwo_eq_one_or (eC.symm y) with h | h
        · exact Or.inl (eC.symm.injective (h.trans (map_one eC.symm).symm))
        · exact Or.inr (eC.symm.injective (by simp [c, h]))
      rcases hy_cases with rfl | rfl
      · rw [map_one] at hy
        exact hjc ((normalConjAut altFourV4 (a4Cycle ^ r.1)).injective
          (hy.symm.trans (map_one _).symm))
      · have hval : (a4Cycle ^ r.1) * (j c).1 * (a4Cycle ^ r.1)⁻¹ =
            (a4Cycle ^ s.1) * (j c).1 * (a4Cycle ^ s.1)⁻¹ := by
          simpa only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, normalConjAut_coe]
            using congrArg Subtype.val hy.symm
        rcases altFourV4_val_cases (j c) with hv | hv | hv | hv
        · exact hjc (Subtype.ext hv)
        · rw [hv] at hval; fin_cases r <;> fin_cases s <;>
            first | exact absurd rfl hrs | exact absurd hval (by decide)
        · rw [hv] at hval; fin_cases r <;> fin_cases s <;>
            first | exact absurd rfl hrs | exact absurd hval (by decide)
        · rw [hv] at hval; fin_cases r <;> fin_cases s <;>
            first | exact absurd rfl hrs | exact absurd hval (by decide)
    have hsum_inj := kleinFour_three_inclusions_sum_injective hC f hf_inj hf_dist q hq_odd hq3
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have hx' : (groupHomology.map altFourV4.subtype
        (trivialResHom (k := ℤ) altFourV4.subtype ℤ) q)
        ((groupHomology.map j (trivialResHom (k := ℤ) j ℤ) q) x) = 0 := by
      apply (trivialMapLinearEquiv (k := ℤ) eA.symm ℤ q).injective
      rw [map_zero, trivialMapLinearEquiv_apply]
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply]
        using (ConcreteCategory.congr_hom hcomp x).symm.trans hx
    have htr := transferTrivial_altFourV4_eq_sum_cycle (k := ℤ) ℤ q
      (groupHomology.map j (trivialResHom (k := ℤ) j ℤ) q x)
    rw [hx', map_zero] at htr
    have hsum0 : ∑ r : Fin 3, groupHomology.map (f r)
        (Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl } :
          Rep.trivial ℤ C ℤ ⟶ Rep.res (f r) (Rep.trivial ℤ altFourV4 ℤ)) q x = 0 := by
      rw [htr]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [normalConjMap_def]
      have h1 : groupHomology.map j (trivialResHom (k := ℤ) j ℤ) q ≫
          groupHomology.map (normalConjAut altFourV4 (a4Cycle ^ r.1)).toMonoidHom
            (trivialResHom (k := ℤ) _ ℤ) q =
          groupHomology.map (f r)
            (Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl } :
              Rep.trivial ℤ C ℤ ⟶ Rep.res (f r) (Rep.trivial ℤ altFourV4 ℤ)) q := by
        rw [map_trivial_comp]
        exact groupHomology.map_congr rfl
          (LinearMap.ext fun a ↦ trivialResHom_hom_apply (k := ℤ) (f r) ℤ a) q
      exact (ConcreteCategory.congr_hom h1 x).symm
    exact congrFun (hsum_inj (by simpa [map_zero] using hsum0) : (fun _ : Fin 3 ↦ x) = 0) 0

end AlternatingFourBasic

section AlternatingFourZModTwo

private theorem altFourV4_conj_eq_sigma :
    altFourV4MulEquiv.toMonoidHom.comp
        ((normalConjAut altFourV4 a4Cycle).toMonoidHom.comp
          altFourV4MulEquiv.symm.toMonoidHom) =
      v4SigmaAut.toMonoidHom := by
  refine MonoidHom.ext fun g ↦ ?_
  change altFourV4MulEquiv (normalConjAut altFourV4 a4Cycle (altFourV4MulEquiv.symm g)) =
    v4SigmaAut g
  have hval (x : altFourV4) : normalConjAut altFourV4 a4Cycle x =
      ⟨a4Cycle * x.1 * a4Cycle⁻¹, instNormalAltFourV4.conj_mem x.1 x.2 a4Cycle⟩ :=
    Subtype.ext (normalConjAut_coe altFourV4 a4Cycle x)
  rw [hval]
  rcases kleinFourProd_val_cases g with rfl | rfl | rfl | rfl
  · rw [map_one v4SigmaAut]; decide
  · rw [v4SigmaAut_apply]; decide
  · rw [v4SigmaAut_apply]; decide
  · rw [v4SigmaAut_apply]; decide

private def altFourV4F2HomologyEquiv (q : ℕ) :
    groupHomology (Rep.trivial (ZMod 2) altFourV4 (ZMod 2)) q ≃ₗ[ZMod 2] (Fin (q + 1) → ZMod 2) :=
  (trivialMapLinearEquiv (k := ZMod 2) altFourV4MulEquiv (ZMod 2) q).trans (v4F2HomologyEquiv q)

private theorem altFourV4F2HomologyEquiv_conj_cycle (q : ℕ)
    (y : groupHomology (Rep.trivial (ZMod 2) altFourV4 (ZMod 2)) q) :
    altFourV4F2HomologyEquiv q (normalConjMap (k := ZMod 2) altFourV4 a4Cycle (ZMod 2) q y) =
      (v4SigmaMatrix q).mulVecLin (altFourV4F2HomologyEquiv q y) := by
  have hmap : groupHomology.map altFourV4MulEquiv.symm.toMonoidHom
        (trivialResHom (k := ZMod 2) _ (ZMod 2)) q ≫
      groupHomology.map (normalConjAut altFourV4 a4Cycle).toMonoidHom
        (trivialResHom (k := ZMod 2) _ (ZMod 2)) q ≫
      groupHomology.map altFourV4MulEquiv.toMonoidHom
        (trivialResHom (k := ZMod 2) _ (ZMod 2)) q =
      groupHomology.map v4SigmaAut.toMonoidHom
        (trivialResHom (k := ZMod 2) _ (ZMod 2)) q := by
    rw [map_trivial_comp, map_trivial_comp]
    exact map_trivial_congr (k := ZMod 2) altFourV4_conj_eq_sigma (ZMod 2) q
  let z := trivialMapLinearEquiv (k := ZMod 2) altFourV4MulEquiv (ZMod 2) q y
  have hy : y = (groupHomology.map altFourV4MulEquiv.symm.toMonoidHom
      (trivialResHom (k := ZMod 2) _ (ZMod 2)) q) z := by
    rw [← trivialMapLinearEquiv_symm_apply]
    exact ((trivialMapLinearEquiv (k := ZMod 2) altFourV4MulEquiv (ZMod 2) q).symm_apply_apply
      y).symm
  dsimp only [altFourV4F2HomologyEquiv, LinearEquiv.trans_apply]
  rw [trivialMapLinearEquiv_apply, normalConjMap_def]
  conv_lhs => rw [hy]
  have happ := ConcreteCategory.congr_hom hmap z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  change v4F2HomologyEquiv q ((groupHomology.map altFourV4MulEquiv.toMonoidHom _ q)
    ((groupHomology.map (normalConjAut altFourV4 a4Cycle).toMonoidHom _ q)
      ((groupHomology.map altFourV4MulEquiv.symm.toMonoidHom _ q) z))) = _
  rw [happ, v4F2HomologyEquiv_sigma]

/-- Any injective homomorphism from an order-2 group into a group isomorphic to `A₄` induces an
injection on mod-2 group homology in every degree `q > 1`. -/
theorem map_injective_zmodTwo_of_card_two_alternatingFour
    {C A : Type} [Group C] [Group A]
    (hC : Nat.card C = 2) (eA : A ≃* alternatingGroup (Fin 4))
    (i : C →* A) (hi : Function.Injective i) (q : ℕ) (hq : 1 < q) :
    Function.Injective (groupHomology.map i (trivialResHom (k := ZMod 2) i (ZMod 2)) q) := by
  classical
  have : Finite C := Nat.finite_of_card_ne_zero (by omega); have : Fintype C := Fintype.ofFinite C
  let eC := mulEquivCyclicTwoOfCardTwo hC
  let c2 : CyclicTwo := Multiplicative.ofAdd (1 : ZMod 2)
  let j₁ : CyclicTwo →* altFourV4 := altFourV4MulEquiv.symm.toMonoidHom.comp kleinFourIncl₁
  let i₀ : CyclicTwo →* alternatingGroup (Fin 4) := altFourV4.subtype.comp j₁
  have hi₀_inj : Function.Injective
      (groupHomology.map i₀ (trivialResHom (k := ZMod 2) i₀ (ZMod 2)) q) := by
    have hcardC2 : Nat.card CyclicTwo = 2 := by rw [Nat.card_eq_fintype_card]; decide
    obtain ⟨x₀, hx₀⟩ := map_kleinFourIncl₁_f2 q
    let eV := altFourV4F2HomologyEquiv q
    let y₀ := groupHomology.map j₁ (trivialResHom (k := ZMod 2) j₁ (ZMod 2)) q x₀
    have hey₀ : eV y₀ = Pi.single ⟨q, by omega⟩ 1 := by
      dsimp only [eV, altFourV4F2HomologyEquiv, LinearEquiv.trans_apply]
      rw [trivialMapLinearEquiv_apply]
      have hcomp : groupHomology.map j₁ (trivialResHom (k := ZMod 2) j₁ (ZMod 2)) q ≫
          groupHomology.map altFourV4MulEquiv.toMonoidHom
            (trivialResHom (k := ZMod 2) _ (ZMod 2)) q =
          groupHomology.map kleinFourIncl₁ (trivialResHom (k := ZMod 2) kleinFourIncl₁ (ZMod 2))
            q := by
        rw [map_trivial_comp]
        refine map_trivial_congr (k := ZMod 2) (MonoidHom.ext fun g ↦ ?_) (ZMod 2) q
        exact altFourV4MulEquiv.apply_symm_apply (kleinFourIncl₁ g)
      have happ := ConcreteCategory.congr_hom hcomp x₀
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
      change v4F2HomologyEquiv q ((groupHomology.map altFourV4MulEquiv.toMonoidHom _ q)
        ((groupHomology.map j₁ _ q) x₀)) = _
      rw [happ, hx₀]
    have hTeq : (v4SigmaMatrix q).mulVecLin (Pi.single ⟨q, by omega⟩ (1 : ZMod 2)) =
        Pi.single ⟨0, by omega⟩ (1 : ZMod 2) := by
      ext m
      change (∑ b : Fin (q + 1), v4SigmaMatrix q m b *
        (Pi.single ⟨q, by omega⟩ (1 : ZMod 2) : Fin (q + 1) → ZMod 2) b) = _
      rw [Finset.sum_eq_single ⟨q, by omega⟩]
      · simp only [Pi.single_eq_same, mul_one, v4SigmaMatrix_apply]
        by_cases hm0 : m.1 = 0
        · rw [show m = ⟨0, by omega⟩ from Fin.ext hm0, Pi.single_eq_same]; simp
        · rw [Pi.single_eq_of_ne (fun h ↦ hm0 (congrArg Fin.val h)), ite_eq_right (by omega)]
      · intro b _ hb; rw [Pi.single_eq_of_ne hb, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hTe0 : (v4SigmaMatrix q).mulVecLin (Pi.single ⟨0, by omega⟩ (1 : ZMod 2)) =
        fun _ ↦ (1 : ZMod 2) := by
      ext m
      change (∑ b : Fin (q + 1), v4SigmaMatrix q m b *
        (Pi.single ⟨0, by omega⟩ (1 : ZMod 2) : Fin (q + 1) → ZMod 2) b) = 1
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [Nat.lt_succ_iff.1 m.2]
      · intro b _ hb; rw [Pi.single_eq_of_ne hb, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hi₀_x₀_ne : groupHomology.map i₀ (trivialResHom (k := ZMod 2) i₀ (ZMod 2)) q x₀ ≠ 0 := by
      intro h0
      have hfac := (map_trivial_comp (k := ZMod 2) j₁ altFourV4.subtype (ZMod 2) q).symm
      have hsub0 : groupHomology.map altFourV4.subtype
          (trivialResHom (k := ZMod 2) altFourV4.subtype (ZMod 2)) q y₀ = 0 := by
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, y₀]
          using (ConcreteCategory.congr_hom hfac x₀).symm.trans h0
      have htr := transferTrivial_altFourV4_eq_sum_cycle (k := ZMod 2) (ZMod 2) q y₀
      rw [hsub0, map_zero] at htr
      have heV_sum := congrArg (fun z ↦ eV z ⟨1, by omega⟩) htr.symm
      rw [map_zero, Pi.zero_apply, map_sum, Fin.sum_univ_three] at heV_sum
      have hr0 : eV (normalConjMap (k := ZMod 2) altFourV4 (a4Cycle ^ 0) (ZMod 2) q y₀) =
          Pi.single ⟨q, by omega⟩ 1 := by rw [pow_zero, normalConjMap_one, LinearMap.id_apply, hey₀]
      have hr1 : eV (normalConjMap (k := ZMod 2) altFourV4 (a4Cycle ^ 1) (ZMod 2) q y₀) =
          Pi.single ⟨0, by omega⟩ 1 := by
        rw [pow_one, altFourV4F2HomologyEquiv_conj_cycle, hey₀, hTeq]
      have hr2 : eV (normalConjMap (k := ZMod 2) altFourV4 (a4Cycle ^ 2) (ZMod 2) q y₀) =
          fun _ ↦ 1 := by
        rw [pow_two, normalConjMap_mul, LinearMap.comp_apply, altFourV4F2HomologyEquiv_conj_cycle,
          altFourV4F2HomologyEquiv_conj_cycle, hey₀, hTeq, hTe0]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Pi.add_apply, hr0, hr1, hr2] at heV_sum
      have h1_ne_q : (⟨1, by omega⟩ : Fin (q + 1)) ≠ ⟨q, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have h1_ne_0 : (⟨1, by omega⟩ : Fin (q + 1)) ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Pi.single_eq_of_ne h1_ne_q, Pi.single_eq_of_ne h1_ne_0, add_zero, zero_add] at heV_sum
      exact one_ne_zero heV_sum
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ hi₀_x₀_ne (by rw [h, map_zero])
    refine (injective_iff_map_eq_zero
      (groupHomology.map i₀ (trivialResHom (k := ZMod 2) i₀ (ZMod 2)) q).hom).2 fun w hw ↦ ?_
    let eqv := cyclicTrivialZModLinearEquiv 2 (by rw [hcardC2]) q
    have hx₀_eq1 : eqv x₀ = 1 := by
      rcases zmod2_cases (eqv x₀) with h0 | h1
      · exact absurd (eqv.injective (h0.trans (map_zero eqv).symm)) hx₀_ne
      · exact h1
    rcases zmod2_cases (eqv w) with hw0 | hw1
    · exact eqv.injective (hw0.trans (map_zero eqv).symm)
    · exact absurd ((eqv.injective (hw1.trans hx₀_eq1.symm) : w = x₀) ▸ hw) hi₀_x₀_ne
  let kHom : CyclicTwo →* alternatingGroup (Fin 4) := eA.toMonoidHom.comp (i.comp eC.toMonoidHom)
  have hk_ne : kHom c2 ≠ 1 := fun h ↦ cyclicTwo_one_ne <|
    eC.injective (hi (eA.injective (h.trans (map_one eA).symm) |>.trans
      (map_one i).symm) |>.trans (map_one eC).symm)
  have hk_sq : kHom c2 * kHom c2 = 1 := by
    rw [← map_mul, show c2 * c2 = 1 by decide, map_one]
  have hi0_c2 : i₀ c2 = a4v₁ := by
    have h1 : kleinFourIncl₁ c2 = Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) := by
      rw [kleinFourIncl₁_apply]; rfl
    have h2 : altFourV4MulEquiv.symm (Multiplicative.ofAdd (1, 0)) = ⟨a4v₁, a4v₁_mem⟩ := by
      apply Subtype.ext; decide
    exact congrArg Subtype.val (congrArg altFourV4MulEquiv.symm h1 |>.trans h2)
  have hk_conj : ∃ g : alternatingGroup (Fin 4), kHom = (MulAut.conj g).toMonoidHom.comp i₀ := by
    have hconj_v : ∃ g : alternatingGroup (Fin 4), kHom c2 = g * a4v₁ * g⁻¹ := by
      rcases altFourV4_val_cases ⟨kHom c2, hk_sq⟩ with hv | hv | hv | hv
      · exact absurd hv hk_ne
      · exact ⟨1, by simpa using hv⟩
      · exact ⟨a4Cycle, hv.trans (by decide)⟩
      · exact ⟨a4Cycle ^ 2, hv.trans (by decide)⟩
    obtain ⟨g, hg⟩ := hconj_v
    refine ⟨g, MonoidHom.ext fun x ↦ ?_⟩
    rcases cyclicTwo_eq_one_or x with rfl | rfl
    · rw [map_one, map_one]
    · change kHom c2 = g * i₀ c2 * g⁻¹; rw [hi0_c2]; exact hg
  obtain ⟨g, hg⟩ := hk_conj
  have hk_map : groupHomology.map kHom (trivialResHom (k := ZMod 2) kHom (ZMod 2)) q =
      groupHomology.map i₀ (trivialResHom (k := ZMod 2) i₀ (ZMod 2)) q :=
    (map_trivial_congr (k := ZMod 2) hg (ZMod 2) q).trans
      (map_eq_of_conj_trivial (k := ZMod 2) i₀ g (ZMod 2) q)
  have hmap_i : groupHomology.map i (trivialResHom (k := ZMod 2) i (ZMod 2)) q =
      groupHomology.map eC.symm.toMonoidHom (trivialResHom (k := ZMod 2) _ (ZMod 2)) q ≫
      groupHomology.map kHom (trivialResHom (k := ZMod 2) kHom (ZMod 2)) q ≫
      groupHomology.map eA.symm.toMonoidHom (trivialResHom (k := ZMod 2) _ (ZMod 2)) q := by
    rw [map_trivial_comp, map_trivial_comp]
    exact map_trivial_congr (k := ZMod 2) (by ext x; simp [kHom]) (ZMod 2) q
  rw [hmap_i, hk_map]
  exact (map_mulEquiv_injective (k := ZMod 2) eA.symm (ZMod 2) q).comp
    (hi₀_inj.comp (map_mulEquiv_injective (k := ZMod 2) eC.symm (ZMod 2) q))

open Polynomial in
private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (m : ℕ) :
    (∑ x ∈ s, f x).coeff m = ∑ x ∈ s, (f x).coeff m := by
  simp

open Polynomial in
private theorem coeff_X_add_one_pow_zmod2 (n m : ℕ) :
    ((Polynomial.X + 1 : (ZMod 2)[X]) ^ n).coeff m = (Nat.choose n m : ZMod 2) := by
  rw [(Commute.one_right Polynomial.X).add_pow, coeff_finset_sum]
  simp only [one_pow, mul_one, ← Polynomial.C_eq_natCast]
  have hcomm (b : ℕ) :
      ((Polynomial.X : (ZMod 2)[X]) ^ b * Polynomial.C (Nat.choose n b : ZMod 2)).coeff m =
        (Polynomial.C (Nat.choose n b : ZMod 2) * Polynomial.X ^ b).coeff m := by
    rw [mul_comm]
  simp only [hcomm, Polynomial.coeff_C_mul_X_pow]
  by_cases hle : m ≤ n
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb.symm]
    · exact fun hm ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hle)) hm
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle), Nat.cast_zero]
    exact Finset.sum_eq_zero fun b hb ↦ by
      simp [show m ≠ b by have := Finset.mem_range.1 hb; omega]

open Polynomial in
private theorem coeff_taylor_reflect_zmod2 (q : ℕ) (p : (ZMod 2)[X])
    (hp : p ∈ Polynomial.degreeLT (ZMod 2) (q + 1)) (j : Fin (q + 1)) :
    (Polynomial.taylor 1 (Polynomial.reflect q p)).coeff j.1 =
      (Matrix.transpose (v4SigmaMatrix q)).mulVecLin
        (Polynomial.degreeLTEquiv (ZMod 2) (q + 1) ⟨p, hp⟩) j := by
  have hsum : p = ∑ i : Fin (q + 1), Polynomial.monomial i.1 (p.coeff i.1) :=
    (congrArg Subtype.val ((Polynomial.degreeLTEquiv (ZMod 2) (q + 1)).left_inv ⟨p, hp⟩)).symm
  conv_lhs => rw [hsum]
  have hrefl_sum : Polynomial.reflect q
      (∑ i : Fin (q + 1), Polynomial.monomial i.1 (p.coeff i.1)) =
      ∑ i : Fin (q + 1), Polynomial.reflect q (Polynomial.monomial i.1 (p.coeff i.1)) := by
    induction (Finset.univ : Finset (Fin (q + 1))) using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.reflect_add, ih]
  rw [hrefl_sum, map_sum, coeff_finset_sum]
  change _ = ∑ i : Fin (q + 1), Matrix.transpose (v4SigmaMatrix q) j i * p.coeff i.1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.reflect_C_mul_X_pow,
    Polynomial.revAt_le (Nat.lt_succ_iff.1 i.2), Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.taylor_monomial, Polynomial.C_1,
    show Polynomial.C (p.coeff i.1) * (Polynomial.X + 1) ^ (q - i.1) =
      p.coeff i.1 • (Polynomial.X + 1) ^ (q - i.1) by rw [Polynomial.smul_eq_C_mul],
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_X_add_one_pow_zmod2, mul_comm]; congr 1
  change _ = v4SigmaMatrix q i j
  rw [v4SigmaMatrix_apply]; split_ifs with hle
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

open Polynomial in
private theorem zmod2_X_add_one_sq :
    (Polynomial.X + 1 : (ZMod 2)[X]) ^ 2 = Polynomial.X ^ 2 + 1 := by
  ext k; rw [coeff_X_add_one_pow_zmod2]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

open Polynomial in
private theorem taylor_reflect_quad :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]).natDegree ≤ 2 ∧
      Polynomial.taylor 1 (Polynomial.reflect 2
        (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X])) =
        Polynomial.X ^ 2 + Polynomial.X + 1 ∧
      (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]).coeff 0 = 1 := by
  refine ⟨le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans
    (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))) (by simp)), ?_, by simp⟩
  ext k
  rw [Polynomial.reflect_add, Polynomial.reflect_add, map_add, map_add,
    show Polynomial.reflect 2 ((Polynomial.X : (ZMod 2)[X]) ^ 2) = 1 by
      rw [Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl]; simp,
    show Polynomial.reflect 2 (Polynomial.X : (ZMod 2)[X]) = Polynomial.X by
      simpa using Polynomial.reflect_monomial 2 1 (R := ZMod 2),
    Polynomial.reflect_one 2, Polynomial.taylor_one, Polynomial.C_1, Polynomial.taylor_X,
    Polynomial.taylor_X_pow, Polynomial.C_1, zmod2_X_add_one_sq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow]
  rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp

open Polynomial in
private theorem taylor_reflect_X_mul_X_add_one :
    (Polynomial.X * (Polynomial.X + 1) : (ZMod 2)[X]).natDegree = 2 ∧
      (Polynomial.X * (Polynomial.X + 1) : (ZMod 2)[X]).Monic ∧
      Polynomial.taylor 1 (Polynomial.reflect 3
        (Polynomial.X * (Polynomial.X + 1) : (ZMod 2)[X])) =
        Polynomial.X * (Polynomial.X + 1) := by
  have heq : (Polynomial.X * (Polynomial.X + 1) : (ZMod 2)[X]) = Polynomial.X ^ 2 + Polynomial.X :=
    by ring
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X : (ZMod 2)[X]).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by simp), Polynomial.natDegree_X_pow]
  refine ⟨heq ▸ hdeg, ?_, ?_⟩
  · rw [heq, Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [Polynomial.coeff_X_of_ne_one (by decide : (2 : ℕ) ≠ 1)]
  · rw [heq]; ext k
    rw [Polynomial.reflect_add, map_add,
      show Polynomial.reflect 3 ((Polynomial.X : (ZMod 2)[X]) ^ 2) = Polynomial.X by
        rw [Polynomial.reflect_monomial, Polynomial.revAt_le (by decide)]; simp,
      show Polynomial.reflect 3 (Polynomial.X : (ZMod 2)[X]) = Polynomial.X ^ 2 by
        simpa using Polynomial.reflect_monomial 3 1 (R := ZMod 2),
      Polynomial.taylor_X, Polynomial.taylor_X_pow, Polynomial.C_1, zmod2_X_add_one_sq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    rcases k with _ | _ | _ | k
    · decide
    · decide
    · decide
    · simp

open Polynomial in
private theorem taylor_reflect_cubic :
    (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : (ZMod 2)[X]).natDegree ≤ 3 ∧
      Polynomial.taylor 1 (Polynomial.reflect 3
        (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : (ZMod 2)[X])) =
        Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 ∧
      (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : (ZMod 2)[X]).Monic := by
  have hdeg3 : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by
    have hlt : (Polynomial.X ^ 2 + 1 : (ZMod 2)[X]).degree <
        ((Polynomial.X : (ZMod 2)[X]) ^ 3).degree := by
      refine (Polynomial.degree_add_le _ _).trans_lt ?_
      simp only [Polynomial.degree_pow, Polynomial.degree_X, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
        Polynomial.degree_one, Nat.ofNat_nonneg, sup_of_le_left]
      exact WithBot.coe_lt_coe.2 (by decide)
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  refine ⟨hdeg3.le, ?_, ?_⟩
  · ext k
    rw [Polynomial.reflect_add, Polynomial.reflect_add, map_add, map_add,
      show Polynomial.reflect 3 ((Polynomial.X : (ZMod 2)[X]) ^ 3) = 1 by
        rw [Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl]; simp,
      show Polynomial.reflect 3 ((Polynomial.X : (ZMod 2)[X]) ^ 2) = Polynomial.X by
        rw [Polynomial.reflect_monomial, Polynomial.revAt_le (by decide)]; simp,
      Polynomial.reflect_one 3, Polynomial.taylor_one, Polynomial.C_1, Polynomial.taylor_X,
      Polynomial.taylor_X_pow, Polynomial.C_1]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, coeff_X_add_one_pow_zmod2]
    rcases k with _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg3]
    simp [Polynomial.coeff_one]

open Polynomial in
private theorem exists_a4InvPoly_coeff_zero_one :
    ∀ n : ℕ, n ≠ 1 → ∃ g : (ZMod 2)[X],
      g.natDegree ≤ n ∧ Polynomial.taylor 1 (Polynomial.reflect n g) = g ∧ g.coeff 0 = 1 := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | _ | m
    · exact ⟨1, by simp, by simp, by simp⟩
    · exact absurd rfl hn
    · exact ⟨_, taylor_reflect_quad.1, taylor_reflect_quad.2.1, taylor_reflect_quad.2.2⟩
    · obtain ⟨hd3, hfix3, _⟩ := taylor_reflect_cubic
      exact ⟨_, hd3, hfix3, by simp⟩
    · obtain ⟨hd2, hfix2, hc2⟩ := taylor_reflect_quad
      refine ⟨(Polynomial.X ^ 2 + Polynomial.X + 1) ^ 2, ?_, ?_, ?_⟩
      · rw [sq]; exact Polynomial.natDegree_mul_le.trans (by omega)
      · change Polynomial.taylor 1
          (Polynomial.reflect (2 + 2) ((Polynomial.X ^ 2 + Polynomial.X + 1) ^ 2)) = _
        rw [sq, Polynomial.reflect_mul _ _ hd2 hd2, Polynomial.taylor_mul, hfix2]
      · rw [sq, Polynomial.mul_coeff_zero, hc2, mul_one]
    · obtain ⟨g, hdg, hfixg, hc0⟩ := ih (m + 2) (by omega) (by omega)
      obtain ⟨hd3, hfix3, _⟩ := taylor_reflect_cubic
      refine ⟨(Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) * g,
        Polynomial.natDegree_mul_le.trans (by omega), ?_, ?_⟩
      · rw [show m + 5 = 3 + (m + 2) by omega, Polynomial.reflect_mul _ _ hd3 hdg,
          Polynomial.taylor_mul, hfix3, hfixg]
      · rw [Polynomial.mul_coeff_zero, hc0]; simp

open Polynomial in
private def a4PolyFixSubmodule (q : ℕ) :
    Submodule (ZMod 2) (Polynomial.degreeLT (ZMod 2) (q + 1)) where
  carrier := {p | Polynomial.taylor 1 (Polynomial.reflect q p.1) = p.1}
  add_mem' {a b} ha hb := by
    change Polynomial.taylor 1 (Polynomial.reflect q (a.1 + b.1)) = a.1 + b.1
    rw [Polynomial.reflect_add, map_add, ha, hb]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    change Polynomial.taylor 1 (Polynomial.reflect q (c • a.1)) = c • a.1
    rw [Polynomial.smul_eq_C_mul, Polynomial.reflect_C_mul, ← Polynomial.smul_eq_C_mul, map_smul,
      ha, Polynomial.smul_eq_C_mul]

open Polynomial in
private theorem a4PolyFix_mul_X_mul_X_add_one {q : ℕ} {p : (ZMod 2)[X]} (hp : p.natDegree ≤ q)
    (hfix : Polynomial.taylor 1 (Polynomial.reflect q p) = p) :
    Polynomial.taylor 1 (Polynomial.reflect (q + 3) (Polynomial.X * (Polynomial.X + 1) * p)) =
      Polynomial.X * (Polynomial.X + 1) * p := by
  obtain ⟨hd2, _, hfix2⟩ := taylor_reflect_X_mul_X_add_one
  rw [show q + 3 = 3 + q by omega, Polynomial.reflect_mul _ _ (by omega : _ ≤ 3) hp,
    Polynomial.taylor_mul, hfix2, hfix]

open Polynomial in
private theorem a4PolyFix_dvd_of_coeff_zero {q : ℕ} {f : (ZMod 2)[X]}
    (hf : f ∈ Polynomial.degreeLT (ZMod 2) (q + 4))
    (hfix : Polynomial.taylor 1 (Polynomial.reflect (q + 3) f) = f) (hf0 : f.coeff 0 = 0) :
    ∃ p : (ZMod 2)[X], p ∈ Polynomial.degreeLT (ZMod 2) (q + 1) ∧
      Polynomial.taylor 1 (Polynomial.reflect q p) = p ∧
      f = Polynomial.X * (Polynomial.X + 1) * p := by
  obtain ⟨hd_u, hmon_u, hfix_u⟩ := taylor_reflect_X_mul_X_add_one
  have hdeg_refl : (Polynomial.reflect (q + 3) f).degree < ((q + 3 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]; intro k hk; rw [Polynomial.coeff_reflect]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [Polynomial.revAt_le le_rfl, Nat.sub_self]; exact hf0
    · rw [Polynomial.revAt_eq_self_of_lt hgt]
      exact (Polynomial.degree_lt_iff_coeff_zero f (q + 4)).1 (Polynomial.mem_degreeLT.1 hf) k
        (by omega)
  have hdeg_f : f.degree < ((q + 3 : ℕ) : WithBot ℕ) := by
    rw [← hfix, Polynomial.degree_taylor]; exact hdeg_refl
  have hf_top : f.coeff (q + 3) = 0 :=
    (Polynomial.degree_lt_iff_coeff_zero f (q + 3)).1 hdeg_f (q + 3) le_rfl
  have hf_eval1 : f.eval 1 = 0 := by
    conv_lhs => rw [← hfix]
    rw [Polynomial.taylor_eval, show (1 : ZMod 2) + 1 = 0 by decide,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero]
    exact hf_top
  obtain ⟨g, hfg⟩ := Polynomial.X_dvd_iff.2 hf0
  have hg_eval1 : g.eval 1 = 0 := by
    simpa using (congrArg (Polynomial.eval 1) hfg).symm.trans hf_eval1
  have hXsub1 : (Polynomial.X + 1 : (ZMod 2)[X]) = Polynomial.X - Polynomial.C 1 := by
    rw [Polynomial.C_1, sub_eq_add_neg]; congr 1
    exact eq_neg_iff_add_eq_zero.2 (zmod2_add_self _)
  obtain ⟨p, hgp⟩ := (hXsub1 ▸ Polynomial.dvd_iff_isRoot).2 hg_eval1
  have hfp : f = Polynomial.X * (Polynomial.X + 1) * p := by rw [hfg, hgp, mul_assoc]
  have hp_nat : p.natDegree ≤ q := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hf_ne : f ≠ 0 := by rw [hfp]; exact mul_ne_zero hmon_u.ne_zero hp0
      have hdeg_eq : f.natDegree = 2 + p.natDegree := by
        rw [hfp, hmon_u.natDegree_mul' hp0, hd_u]
      have hf_lt : f.natDegree < q + 3 :=
        WithBot.coe_lt_coe.1 ((Polynomial.degree_eq_natDegree hf_ne).symm.trans_lt hdeg_f)
      omega
  have hp_lt : p ∈ Polynomial.degreeLT (ZMod 2) (q + 1) :=
    Polynomial.mem_degreeLT.2 ((Polynomial.degree_le_natDegree).trans_lt
      (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le hp_nat)))
  refine ⟨p, hp_lt, ?_, hfp⟩
  refine mul_left_cancel₀ hmon_u.ne_zero ?_
  calc Polynomial.X * (Polynomial.X + 1) * Polynomial.taylor 1 (Polynomial.reflect q p)
      = Polynomial.taylor 1 (Polynomial.reflect 3 (Polynomial.X * (Polynomial.X + 1))) *
          Polynomial.taylor 1 (Polynomial.reflect q p) := by rw [hfix_u]
    _ = Polynomial.taylor 1 (Polynomial.reflect (q + 3)
          (Polynomial.X * (Polynomial.X + 1) * p)) := by
        rw [← Polynomial.taylor_mul, ← Polynomial.reflect_mul _ _ (by omega : _ ≤ 3) hp_nat,
          show 3 + q = q + 3 by omega]
    _ = Polynomial.X * (Polynomial.X + 1) * p := by rw [← hfp, hfix]

open Polynomial in
private theorem degreeLT_expand (n : ℕ) {p : (ZMod 2)[X]}
    (hp : p ∈ Polynomial.degreeLT (ZMod 2) n) :
    p = ∑ i : Fin n, Polynomial.monomial i.1 (p.coeff i.1) :=
  (congrArg Subtype.val ((Polynomial.degreeLTEquiv (ZMod 2) n).left_inv ⟨p, hp⟩)).symm

open Polynomial in
private def a4PolyFixEquiv :
    ∀ q : ℕ, a4PolyFixSubmodule q ≃ₗ[ZMod 2]
      (Fin (if q % 3 = 1 then q / 3 else q / 3 + 1) → ZMod 2)
  | 0 =>
    { toFun := fun f _ ↦ f.1.1.coeff 0
      invFun := fun v ↦ ⟨⟨Polynomial.C (v ⟨0, by decide⟩), Polynomial.mem_degreeLT.2 <|
        (Polynomial.degree_C_le).trans_lt (WithBot.coe_lt_coe.2 (by decide))⟩, by
        change Polynomial.taylor 1 (Polynomial.reflect 0 (Polynomial.C (v ⟨0, by decide⟩))) =
          Polynomial.C (v ⟨0, by decide⟩)
        rw [Polynomial.reflect_C, pow_zero, mul_one, Polynomial.taylor_C]⟩
      left_inv := fun ⟨⟨p, hp⟩, _⟩ ↦ Subtype.ext <| Subtype.ext <| by
        have h := degreeLT_expand 1 hp; simpa [Fin.sum_univ_one] using h.symm
      right_inv := fun v ↦ funext fun i ↦ by
        have hi : i = ⟨0, by decide⟩ := Fin.ext <| by
          have hi1 : i.1 < 1 := i.2.trans_le (by decide)
          change i.1 = 0; omega
        rw [hi]; simp
      map_add' := fun _ _ ↦ funext fun _ ↦ Polynomial.coeff_add _ _ 0
      map_smul' := fun r _ ↦ funext fun _ ↦ AddMonoidAlgebra.coeff_smul_apply r _ 0 }
  | 1 =>
    { toFun := fun _ i ↦ Fin.elim0 i
      invFun := fun _ ↦ 0
      left_inv := fun ⟨⟨p, hp⟩, hfix⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hp1 : p = Polynomial.C (p.coeff 0) + Polynomial.monomial 1 (p.coeff 1) := by
          have h := degreeLT_expand 2 hp; simpa [Fin.sum_univ_two] using h
        change Polynomial.taylor 1 (Polynomial.reflect 1 p) = p at hfix
        have hc0 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 0) hfix
        have hc1 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 1) hfix
        rw [coeff_taylor_reflect_zmod2 1 p hp ⟨0, by decide⟩] at hc0
        rw [coeff_taylor_reflect_zmod2 1 p hp ⟨1, by decide⟩] at hc1
        change (∑ i : Fin 2, Matrix.transpose (v4SigmaMatrix 1) 0 i * p.coeff i.1) =
          p.coeff 0 at hc0
        change (∑ i : Fin 2, Matrix.transpose (v4SigmaMatrix 1) 1 i * p.coeff i.1) =
          p.coeff 1 at hc1
        rw [Fin.sum_univ_two] at hc0 hc1
        have hc0' : p.coeff 0 + p.coeff 1 = p.coeff 0 := by simpa using hc0
        have hc1' : p.coeff 0 = p.coeff 1 := by simpa using hc1
        have h10 : p.coeff 1 = 0 := add_left_cancel (hc0'.trans (add_zero (p.coeff 0)).symm)
        symm; change p = 0; rw [hp1, hc1'.trans h10, h10]; simp
      right_inv := fun v ↦ funext fun i ↦ Fin.elim0 i
      map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
      map_smul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i }
  | 2 =>
    let g0 : Polynomial.degreeLT (ZMod 2) 3 := ⟨Polynomial.X ^ 2 + Polynomial.X + 1,
      Polynomial.mem_degreeLT.2 ((Polynomial.degree_le_natDegree).trans_lt
        (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le taylor_reflect_quad.1)))⟩
    { toFun := fun f _ ↦ f.1.1.coeff 0
      invFun := fun v ↦ v ⟨0, by decide⟩ • ⟨g0, taylor_reflect_quad.2.1⟩
      left_inv := fun ⟨⟨p, hp⟩, hfix⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        change p.coeff 0 • (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]) = p
        have hp2 : p = Polynomial.C (p.coeff 0) + Polynomial.monomial 1 (p.coeff 1) +
            Polynomial.monomial 2 (p.coeff 2) := by
          have h := degreeLT_expand 3 hp; simpa [Fin.sum_univ_three, add_assoc] using h
        change Polynomial.taylor 1 (Polynomial.reflect 2 p) = p at hfix
        have hc0 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 0) hfix
        have hc2 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 2) hfix
        rw [coeff_taylor_reflect_zmod2 2 p hp ⟨0, by decide⟩] at hc0
        rw [coeff_taylor_reflect_zmod2 2 p hp ⟨2, by decide⟩] at hc2
        change (∑ i : Fin 3, Matrix.transpose (v4SigmaMatrix 2) 0 i * p.coeff i.1) =
          p.coeff 0 at hc0
        change (∑ i : Fin 3, Matrix.transpose (v4SigmaMatrix 2) 2 i * p.coeff i.1) =
          p.coeff 2 at hc2
        rw [Fin.sum_univ_three] at hc0 hc2
        have h22 : (Nat.choose 2 2 : ZMod 2) = 1 := by decide
        have hc2_eq : p.coeff 2 = p.coeff 0 := by symm; simpa [h22] using hc2
        have hc0_eq : p.coeff 0 + p.coeff 1 + p.coeff 2 = p.coeff 0 := by
          have h20 : (Nat.choose 2 0 : ZMod 2) = 1 := by decide
          simpa [h20] using hc0
        have hc1_eq : p.coeff 0 = p.coeff 1 := by
          rw [hc2_eq, add_right_comm, zmod2_add_self, zero_add] at hc0_eq
          exact hc0_eq.symm
        rw [hp2, ← hc1_eq, hc2_eq]
        ext k; simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_add,
          Polynomial.coeff_C, Polynomial.coeff_monomial, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_one, smul_eq_mul]
        rcases k with _ | _ | _ | k <;> simp
      right_inv := fun v ↦ funext fun i ↦ by
        have hi : i = ⟨0, by decide⟩ := Fin.ext <| by
          have hi1 : i.1 < 1 := i.2.trans_le (by decide)
          change i.1 = 0; omega
        rw [hi]
        change (v ⟨0, by decide⟩ • (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X])).coeff 0 =
          v ⟨0, by decide⟩
        rw [AddMonoidAlgebra.coeff_smul_apply, taylor_reflect_quad.2.2, smul_eq_mul, mul_one]
      map_add' := fun _ _ ↦ funext fun _ ↦ Polynomial.coeff_add _ _ 0
      map_smul' := fun r _ ↦ funext fun _ ↦ AddMonoidAlgebra.coeff_smul_apply r _ 0 }
  | q + 3 => by
    obtain ⟨hd_u, hmon_u, _⟩ := taylor_reflect_X_mul_X_add_one
    let hex := exists_a4InvPoly_coeff_zero_one (q + 3) (by omega)
    let g : (ZMod 2)[X] := Classical.choose hex
    have hdg : g.natDegree ≤ q + 3 := (Classical.choose_spec hex).1
    have hfixg : Polynomial.taylor 1 (Polynomial.reflect (q + 3) g) = g :=
      (Classical.choose_spec hex).2.1
    have hcg : g.coeff 0 = 1 := (Classical.choose_spec hex).2.2
    have hg_lt : g ∈ Polynomial.degreeLT (ZMod 2) (q + 4) :=
      Polynomial.mem_degreeLT.2 ((Polynomial.degree_le_natDegree).trans_lt
        (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le hdg)))
    let gSub : a4PolyFixSubmodule (q + 3) := ⟨⟨g, hg_lt⟩, hfixg⟩
    let u2 : (ZMod 2)[X] := Polynomial.X * (Polynomial.X + 1)
    let mulU : a4PolyFixSubmodule q →ₗ[ZMod 2] a4PolyFixSubmodule (q + 3) :=
      { toFun := fun ⟨⟨p, hp⟩, hfix⟩ ↦
          ⟨⟨u2 * p, by
            rw [Polynomial.mem_degreeLT] at hp ⊢
            by_cases hp0 : p = 0
            · rw [hp0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · have hp_nat : p.natDegree ≤ q := Nat.lt_succ_iff.1
                (WithBot.coe_lt_coe.1 ((Polynomial.degree_eq_natDegree hp0).symm.trans_lt hp))
              rw [Polynomial.degree_eq_natDegree (mul_ne_zero hmon_u.ne_zero hp0),
                hmon_u.natDegree_mul' hp0, hd_u]
              exact WithBot.coe_lt_coe.2 (show 2 + p.natDegree < q + 4 by omega)⟩, by
            by_cases hp0 : p = 0
            · change Polynomial.taylor 1 (Polynomial.reflect (q + 3) (u2 * p)) = u2 * p
              simp [hp0]
            · have hp_nat : p.natDegree ≤ q := Nat.lt_succ_iff.1 (WithBot.coe_lt_coe.1
                ((Polynomial.degree_eq_natDegree hp0).symm.trans_lt (Polynomial.mem_degreeLT.1 hp)))
              exact a4PolyFix_mul_X_mul_X_add_one hp_nat hfix⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (mul_add u2 _ _))
        map_smul' := fun r _ ↦ Subtype.ext (Subtype.ext (mul_smul_comm r u2 _)) }
    have hsplit : ∀ f : a4PolyFixSubmodule (q + 3),
        ∃ p : a4PolyFixSubmodule q, f - f.1.1.coeff 0 • gSub = mulU p := fun f ↦ by
      have hf0 : (f - f.1.1.coeff 0 • gSub).1.1.coeff 0 = 0 := by
        change (f.1.1 - f.1.1.coeff 0 • g).coeff 0 = 0
        rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, hcg, smul_eq_mul, mul_one,
          sub_self]
      obtain ⟨p, hp_lt, hp_fix, hfp⟩ :=
        a4PolyFix_dvd_of_coeff_zero (f - f.1.1.coeff 0 • gSub).1.2
          (f - f.1.1.coeff 0 • gSub).2 hf0
      exact ⟨⟨⟨p, hp_lt⟩, hp_fix⟩, Subtype.ext (Subtype.ext hfp)⟩
    let stepEquiv : (ZMod 2 × a4PolyFixSubmodule q) ≃ₗ[ZMod 2] a4PolyFixSubmodule (q + 3) :=
      { toFun := fun x ↦ x.1 • gSub + mulU x.2
        invFun := fun f ↦ (f.1.1.coeff 0, Classical.choose (hsplit f))
        left_inv := fun ⟨c, p⟩ ↦ by
          have hc : (c • gSub + mulU p).1.1.coeff 0 = c := by
            change (c • g + u2 * p.1.1).coeff 0 = c
            rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, hcg, smul_eq_mul, mul_one,
              Polynomial.mul_coeff_zero, show u2.coeff 0 = 0 by simp [u2], zero_mul, add_zero]
          refine Prod.ext hc ?_
          set q0 := Classical.choose (hsplit (c • gSub + mulU p))
          have hspec : c • gSub + mulU p - (c • gSub + mulU p).1.1.coeff 0 • gSub = mulU q0 :=
            Classical.choose_spec (hsplit (c • gSub + mulU p))
          rw [hc] at hspec
          have hsub : c • gSub + mulU p - c • gSub = mulU p := by abel
          rw [hsub] at hspec
          exact Subtype.ext (Subtype.ext
            (mul_left_cancel₀ hmon_u.ne_zero (congrArg (fun z ↦ z.1.1) hspec.symm)))
        right_inv := fun f ↦ by
          dsimp only
          rw [← Classical.choose_spec (hsplit f)]; abel
        map_add' := fun x y ↦ by rw [Prod.fst_add, Prod.snd_add, add_smul, map_add]; abel
        map_smul' := fun r x ↦ by
          dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
          rw [smul_add, smul_eq_mul, mul_smul, map_smul] }
    let d := if q % 3 = 1 then q / 3 else q / 3 + 1
    have hd_succ : (if (q + 3) % 3 = 1 then (q + 3) / 3 else (q + 3) / 3 + 1) = d + 1 := by
      have hmod : (q + 3) % 3 = q % 3 := Nat.add_mod_right q 3
      dsimp only [d]
      by_cases hq1 : q % 3 = 1 <;> simp only [hmod, hq1, ↓reduceIte] <;> omega
    let consEquiv : (ZMod 2 × (Fin d → ZMod 2)) ≃ₗ[ZMod 2] (Fin (d + 1) → ZMod 2) :=
      { toFun := fun x ↦ Fin.cons x.1 x.2
        invFun := fun v ↦ (v 0, Fin.tail v)
        left_inv := fun ⟨c, v⟩ ↦ by simp
        right_inv := fun v ↦ Fin.cons_self_tail v
        map_add' := fun x y ↦ funext fun i ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        map_smul' := fun r x ↦ funext fun i ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
    exact stepEquiv.symm.trans
      (((LinearEquiv.refl (ZMod 2) (ZMod 2)).prodCongr (a4PolyFixEquiv q)).trans
        (consEquiv.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
          (finCongr hd_succ))))

open Polynomial in
private theorem finrank_a4PolyFixSubmodule (q : ℕ) :
    Module.finrank (ZMod 2) (a4PolyFixSubmodule q) =
      if q % 3 = 1 then q / 3 else q / 3 + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [(a4PolyFixEquiv q).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private def linearEquivSubtype {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] N) (S : Submodule R M) (T : Submodule R N)
    (h : ∀ x : M, x ∈ S ↔ e x ∈ T) : S ≃ₗ[R] T where
  toFun x := ⟨e x.1, (h x.1).1 x.2⟩
  invFun y := ⟨e.symm y.1, (h (e.symm y.1)).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul e r x.1)

open Polynomial in
private theorem finrank_ker_v4SigmaMatrix_sub_one (q : ℕ) :
    Module.finrank (ZMod 2) (LinearMap.ker ((v4SigmaMatrix q - 1).mulVecLin)) =
      if q % 3 = 1 then q / 3 else q / 3 + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A : Matrix (Fin (q + 1)) (Fin (q + 1)) (ZMod 2) := v4SigmaMatrix q - 1
  have hrn1 := A.mulVecLin.finrank_range_add_finrank_ker
  have hrn2 := (Matrix.transpose A).mulVecLin.finrank_range_add_finrank_ker
  have hrank : Module.finrank (ZMod 2) (LinearMap.range (Matrix.transpose A).mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) := Matrix.rank_transpose A
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn1 hrn2
  have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.ker (Matrix.transpose A).mulVecLin) := by omega
  rw [hker_eq, ← finrank_a4PolyFixSubmodule q]
  let eqv := Polynomial.degreeLTEquiv (ZMod 2) (q + 1)
  have hmem_iff (p : Polynomial.degreeLT (ZMod 2) (q + 1)) :
      p ∈ a4PolyFixSubmodule q ↔ eqv p ∈ LinearMap.ker (Matrix.transpose A).mulVecLin := by
    have hAt : Matrix.transpose A = Matrix.transpose (v4SigmaMatrix q) - 1 := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [LinearMap.mem_ker, hAt]
    change Polynomial.taylor 1 (Polynomial.reflect q p.1) = p.1 ↔
      (Matrix.transpose (v4SigmaMatrix q) - 1).mulVecLin (eqv p) = 0
    have hdeg_tr : Polynomial.taylor 1 (Polynomial.reflect q p.1) ∈
        Polynomial.degreeLT (ZMod 2) (q + 1) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_taylor]
      refine (Polynomial.degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.2 ?_)
      have hnat_le : p.1.natDegree ≤ q := by
        by_cases hp0 : p.1 = 0
        · simp [hp0]
        · exact Nat.lt_succ_iff.1 (WithBot.coe_lt_coe.1
            ((Polynomial.degree_eq_natDegree hp0).symm.trans_lt (Polynomial.mem_degreeLT.1 p.2)))
      exact Nat.lt_succ_of_le (Polynomial.natDegree_reflect_le.trans (max_le le_rfl hnat_le))
    constructor
    · intro hfix; ext j
      change Matrix.mulVec (Matrix.transpose (v4SigmaMatrix q) - 1) (eqv p) j = 0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      exact sub_eq_zero.2 ((coeff_taylor_reflect_zmod2 q p.1 p.2 j).symm.trans (by rw [hfix]; rfl))
    · intro hker
      have hsub : ∀ j : Fin (q + 1),
          (Polynomial.taylor 1 (Polynomial.reflect q p.1)).coeff j.1 = p.1.coeff j.1 := fun j ↦ by
        have hj := congrFun hker j
        change Matrix.mulVec (Matrix.transpose (v4SigmaMatrix q) - 1) (eqv p) j = 0 at hj
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hj
        exact (coeff_taylor_reflect_zmod2 q p.1 p.2 j).trans (sub_eq_zero.1 hj)
      exact congrArg Subtype.val
        (eqv.injective (funext hsub) :
          (⟨Polynomial.taylor 1 (Polynomial.reflect q p.1), hdeg_tr⟩ :
            Polynomial.degreeLT (ZMod 2) (q + 1)) = p)
  exact (linearEquivSubtype eqv _ _ hmem_iff).symm.finrank_eq

/-- Explicit mod-2 Betti numbers of `A₄`: for every `q : ℕ`,
`dim_{𝔽₂} H_q(A₄; 𝔽₂) = q / 3` when `q ≡ 1 (mod 3)` and `q / 3 + 1` otherwise
(matching Grunewald's Poincaré series `(1 + t³)/((1 - t²)(1 - t³))`, i.e.
`1, 0, 1, 2, 1, 2, 3, 2, 3, 4, ...`). -/
theorem finrank_alternatingGroup_fin_four_zmodTwo (q : ℕ) :
    Module.finrank (ZMod 2)
        (groupHomology (Rep.trivial (ZMod 2) (alternatingGroup (Fin 4)) (ZMod 2)) q) =
      if q % 3 = 1 then q / 3 else q / 3 + 1 := by
  classical
  have hidx : altFourV4.index = 3 := altFourV4_index
  have : altFourV4.FiniteIndex := ⟨by omega⟩
  have : Fintype (alternatingGroup (Fin 4) ⧸ altFourV4) := Fintype.ofFinite _
  have hu : IsUnit (altFourV4.index : ZMod 2) := by
    rw [hidx]; change IsUnit (3 : ZMod 2); rw [show (3 : ZMod 2) = 1 by decide]; exact isUnit_one
  rw [(normalInvariantsLinearEquiv (k := ZMod 2) altFourV4 (ZMod 2) q hu).finrank_eq]
  let eV := altFourV4F2HomologyEquiv q
  have hmem_iff (y : groupHomology (Rep.trivial (ZMod 2) altFourV4 (ZMod 2)) q) :
      y ∈ normalInvariants (k := ZMod 2) altFourV4 (ZMod 2) q ↔
        eV y ∈ LinearMap.ker ((v4SigmaMatrix q - 1).mulVecLin) := by
    rw [mem_normalInvariants_iff]
    constructor
    · intro hall
      have hcyc := (altFourV4F2HomologyEquiv_conj_cycle q y).symm.trans (congrArg eV (hall a4Cycle))
      change Matrix.mulVec (v4SigmaMatrix q - 1) (eV y) = 0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; exact sub_eq_zero.2 hcyc
    · intro hker g
      change Matrix.mulVec (v4SigmaMatrix q - 1) (eV y) = 0 at hker
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hker
      have hcyc : normalConjMap (k := ZMod 2) altFourV4 a4Cycle (ZMod 2) q y = y :=
        eV.injective ((altFourV4F2HomologyEquiv_conj_cycle q y).trans (sub_eq_zero.1 hker))
      obtain ⟨r, hr⟩ := altFour_quotient_bijective.2 (g : alternatingGroup (Fin 4) ⧸ altFourV4)
      rw [normalConjMap_eq_of_mk_eq (k := ZMod 2) altFourV4 hr.symm (ZMod 2) q]
      rcases r with ⟨rv, hrv⟩; interval_cases rv
      · change normalConjMap (k := ZMod 2) altFourV4 (a4Cycle ^ 0) (ZMod 2) q y = y
        rw [pow_zero, normalConjMap_one, LinearMap.id_apply]
      · change normalConjMap (k := ZMod 2) altFourV4 (a4Cycle ^ 1) (ZMod 2) q y = y
        rw [pow_one, hcyc]
      · change normalConjMap (k := ZMod 2) altFourV4 (a4Cycle ^ 2) (ZMod 2) q y = y
        rw [pow_two, normalConjMap_mul, LinearMap.comp_apply, hcyc, hcyc]
  rw [(linearEquivSubtype eV _ _ hmem_iff).finrank_eq]
  exact finrank_ker_v4SigmaMatrix_sub_one q

/-- Non-vacuity witness: `H_q(A₄; 𝔽₂)` is nontrivial in every degree `q ≠ 1`. -/
theorem nontrivial_alternatingGroup_fin_four_zmodTwo (q : ℕ) (hq : q ≠ 1) :
    Nontrivial (groupHomology (Rep.trivial (ZMod 2) (alternatingGroup (Fin 4)) (ZMod 2)) q) := by
  have hpos : 0 < Module.finrank (ZMod 2)
      (groupHomology (Rep.trivial (ZMod 2) (alternatingGroup (Fin 4)) (ZMod 2)) q) := by
    rw [finrank_alternatingGroup_fin_four_zmodTwo]; split_ifs <;> omega
  exact Module.nontrivial_of_finrank_pos hpos

end AlternatingFourZModTwo

end groupHomology
