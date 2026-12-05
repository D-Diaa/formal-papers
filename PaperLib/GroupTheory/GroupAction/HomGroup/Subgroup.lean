module

public import PaperLib.GroupTheory.GroupAction.HomGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Tactic.TFAE

/-!
# Hom-Subgroups, Normal Hom-Subgroups, Hom-Quotients, and Isomorphism Theorems

This module develops the subgroup, quotient, and homomorphism theory of Hom-groups `(G, *, 1, α)`
with bijective multiplicative twisting map `homTwist : G ≃* G`, under standard Lean axioms:

- **Hom-subgroups and lattice structure** (`PaperLib.HomSubgroup`,
  `PaperLib.HomSubgroup.instCompleteLattice`, `PaperLib.HomSubgroup.instHomGroup`,
  `PaperLib.HomSubgroup.untwistSubgroup`, `PaperLib.HomSubgroup.mem_untwistSubgroup_iff`,
  `PaperLib.HomSubgroup.sup_eq_left_or_right_of_union`): subsets closed under `1`, `*`, `⁻¹`,
  `homTwist`, and `homTwist.symm`, characterized as `PaperLib.Untwist.aut G`-invariant subgroups
  of `PaperLib.Untwist G`, together with the union-of-two-subgroups criterion.
- **Left cosets, normal Hom-subgroups, and the center** (`PaperLib.HomSubgroup.leftCoset_tfae`,
  `PaperLib.HomSubgroup.IsNormal`, `PaperLib.HomSubgroup.isNormal_tfae`,
  `PaperLib.HomGroup.center`, `PaperLib.HomGroup.center_isNormal`): five-way characterizations of
  left coset equality and normality (`gH = Hg`, `(gh)α(g⁻¹) ∈ H`, `(gH)α(g⁻¹) ⊆ H`,
  `(gH)α(g⁻¹) = H`, `α(g)H = Hα(g)`), and normality of the center `Z(G)`.
- **Hom-quotients, homomorphisms, and isomorphism theorems** (`PaperLib.HomQuotient`,
  `PaperLib.HomQuotient.mk`, `PaperLib.HomGroupHom`, `PaperLib.IsWeakHomGroupHom`,
  `PaperLib.HomGroupEquiv`, `PaperLib.HomGroupHom.quotientKerEquivRange`,
  `PaperLib.HomGroupHom.quotientKerEquivOfSurjective`, `PaperLib.HomSubgroup.mulSubgroup`,
  `PaperLib.HomSubgroup.quotientInfEquivQuotientMul`,
  `PaperLib.HomSubgroup.quotientQuotientEquivQuotient`, `PaperLib.HomGroupHom.inl`,
  `PaperLib.HomGroupHom.inr`, `PaperLib.HomGroupEquiv.ofInternalProd`): quotient Hom-groups
  modulo normal Hom-subgroups, weak vs. strong Hom-group homomorphisms, the Fundamental
  Homomorphism Theorem, the First and Second Isomorphism Theorems, and internal direct product
  recognition.

## Main definitions

- `PaperLib.HomSubgroup`, `PaperLib.HomSubgroup.instCompleteLattice`,
  `PaperLib.HomSubgroup.instHomGroup`, `PaperLib.HomSubgroup.untwistSubgroup`.
- `PaperLib.HomSubgroup.IsNormal`, `PaperLib.HomGroup.center`, `PaperLib.HomQuotient`,
  `PaperLib.HomQuotient.mk`.
- `PaperLib.HomGroupHom`, `PaperLib.IsWeakHomGroupHom`, `PaperLib.HomGroupHom.ker`,
  `PaperLib.HomGroupHom.range`, `PaperLib.HomSubgroup.map`, `PaperLib.HomSubgroup.comap`.
- `PaperLib.HomGroupEquiv`, `PaperLib.HomGroupHom.quotientKerEquivRange`,
  `PaperLib.HomGroupHom.quotientKerEquivOfSurjective`, `PaperLib.HomSubgroup.mulSubgroup`,
  `PaperLib.HomSubgroup.quotientInfEquivQuotientMul`,
  `PaperLib.HomSubgroup.quotientQuotientEquivQuotient`, `PaperLib.HomGroupEquiv.ofInternalProd`.

## Main results

- `PaperLib.HomSubgroup.mem_untwistSubgroup_iff`,
  `PaperLib.HomSubgroup.sup_eq_left_or_right_of_union`, `PaperLib.HomSubgroup.leftCoset_tfae`,
  `PaperLib.HomSubgroup.isNormal_tfae`, `PaperLib.HomSubgroup.isNormal_iff_untwistSubgroup_normal`.
- `PaperLib.HomGroup.center_isNormal`, `PaperLib.IsWeakHomGroupHom.map_homTwist_iff_map_one`,
  `PaperLib.HomGroupHom.injective_iff_ker_eq_bot`,
  `PaperLib.HomGroupHom.surjective_iff_range_eq_top`.
- `PaperLib.HomSubgroup.mulSubgroup_eq_sup`, `PaperLib.HomGroupEquiv.internalProd_comm`.

## References

- M. Hassanzadeh (2019), *Lagrange's theorem for Hom-groups*, Rocky Mountain J. Math. **49** (3),
  773–787, doi:10.1216/rmj-2019-49-3-773.
- M. Hassanzadeh (2019), *Hom-groups, representations and homological algebra*, Colloq. Math.
  **158** (1), 21–38, doi:10.4064/cm7560-8-2018.
- L. Chen, T. Feng, Y. Ma, and R. Saha (2023), *On Hom-groups and Hom-group actions*, Acta Math.
  Sin. (Engl. Ser.), doi:10.1007/s10114-023-2133-7.
- D. J. S. Robinson (1996), *A Course in the Theory of Groups*, Grad. Texts in Math. **80**,
  Springer, doi:10.1007/978-1-4419-8594-1.
- S. Lang (2002), *Algebra*, Grad. Texts in Math. **211**, Springer,
  doi:10.1007/978-1-4613-0041-0.
-/

public section

namespace PaperLib

open scoped PaperLib.HomGroup

universe u v w

namespace HomGroup

/-- In any `HomGroup G`, the inverse of the Hom-unit `1` is `1`. -/
@[simp, grind =]
theorem hom_inv_one {G : Type*} [HomGroup G] : (1 : G)⁻¹ = 1 :=
  (eq_inv_of_mul_eq_one (G := G) (by rw [hom_mul_one, homTwist_one])).symm

end HomGroup

/-! ### 1. Hom-Subgroups, Complete Lattice Structure, and Untwist Correspondence -/

/-- A *Hom-subgroup* of a `HomGroup G` is a subset of `G` containing `1` and closed under
multiplication `*`, inversion `⁻¹`, the twisting bijection `homTwist`, and its inverse
`homTwist.symm`. -/
structure HomSubgroup (G : Type*) [HomGroup G] where
  /-- The underlying subset of `G`. -/
  carrier : Set G
  /-- Closure under the Hom-unit `1`. -/
  one_mem' : (1 : G) ∈ carrier
  /-- Closure under Hom-group multiplication `*`. -/
  mul_mem' : ∀ {a b : G}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Closure under Hom-group inversion `⁻¹`. -/
  inv_mem' : ∀ {a : G}, a ∈ carrier → a⁻¹ ∈ carrier
  /-- Closure under the twisting bijection `homTwist`. -/
  homTwist_mem' : ∀ {a : G}, a ∈ carrier → homTwist a ∈ carrier
  /-- Closure under the inverse twisting bijection `homTwist.symm`. -/
  homTwist_symm_mem' : ∀ {a : G}, a ∈ carrier → homTwist.symm a ∈ carrier

namespace HomSubgroup

section Basic

variable {G : Type*} [HomGroup G]

instance instSetLike : SetLike (HomSubgroup G) G where
  coe := HomSubgroup.carrier
  coe_injective H K h := by cases H; cases K; congr

instance instPartialOrder : PartialOrder (HomSubgroup G) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

@[ext]
theorem ext {H K : HomSubgroup G} (h : ∀ x : G, x ∈ H ↔ x ∈ K) : H = K :=
  SetLike.ext h

@[simp] theorem mem_carrier {H : HomSubgroup G} {g : G} : g ∈ H.carrier ↔ g ∈ H := Iff.rfl

theorem one_mem (H : HomSubgroup G) : (1 : G) ∈ H := H.one_mem'

theorem mul_mem {H : HomSubgroup G} {a b : G} (ha : a ∈ H) (hb : b ∈ H) : a * b ∈ H :=
  H.mul_mem' ha hb

theorem inv_mem {H : HomSubgroup G} {a : G} (ha : a ∈ H) : a⁻¹ ∈ H := H.inv_mem' ha

@[simp, grind =]
theorem inv_mem_iff {H : HomSubgroup G} {a : G} : a⁻¹ ∈ H ↔ a ∈ H :=
  ⟨fun h ↦ hom_inv_inv a ▸ H.inv_mem h, H.inv_mem⟩

theorem homTwist_mem {H : HomSubgroup G} {a : G} (ha : a ∈ H) : homTwist a ∈ H :=
  H.homTwist_mem' ha

theorem homTwist_symm_mem {H : HomSubgroup G} {a : G} (ha : a ∈ H) : homTwist.symm a ∈ H :=
  H.homTwist_symm_mem' ha

@[simp, grind =]
theorem homTwist_mem_iff {H : HomSubgroup G} {a : G} : homTwist a ∈ H ↔ a ∈ H :=
  ⟨fun h ↦ MulEquiv.symm_apply_apply homTwist a ▸ H.homTwist_symm_mem h, H.homTwist_mem⟩

@[simp, grind =]
theorem homTwist_symm_mem_iff {H : HomSubgroup G} {a : G} : homTwist.symm a ∈ H ↔ a ∈ H :=
  ⟨fun h ↦ MulEquiv.apply_symm_apply homTwist a ▸ H.homTwist_mem h, H.homTwist_symm_mem⟩

instance instMul (H : HomSubgroup G) : Mul H where
  mul x y := ⟨x.1 * y.1, H.mul_mem x.2 y.2⟩

instance instOne (H : HomSubgroup G) : One H where
  one := ⟨1, H.one_mem⟩

instance instInv (H : HomSubgroup G) : Inv H where
  inv x := ⟨x.1⁻¹, H.inv_mem x.2⟩

/-- Every `HomSubgroup G` inherits a canonical `HomGroup` structure by restriction. -/
instance instHomGroup (H : HomSubgroup G) : HomGroup H where
  toMul := inferInstance
  toOne := inferInstance
  toInv := inferInstance
  homTwist :=
    { toFun := fun x ↦ ⟨homTwist x.1, H.homTwist_mem x.2⟩
      invFun := fun x ↦ ⟨homTwist.symm x.1, H.homTwist_symm_mem x.2⟩
      left_inv := fun x ↦ Subtype.ext (homTwist.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (homTwist.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul homTwist x.1 y.1) }
  hom_mul_assoc' x y z := Subtype.ext (hom_mul_assoc x.1 y.1 z.1)
  hom_mul_one' x := Subtype.ext (hom_mul_one x.1)
  hom_one_mul' x := Subtype.ext (hom_one_mul x.1)
  hom_mul_inv' x := Subtype.ext (hom_mul_inv x.1)
  hom_inv_mul' x := Subtype.ext (hom_inv_mul x.1)

@[simp, grind =] theorem coe_mul (H : HomSubgroup G) (x y : H) :
    ((x * y : H) : G) = x.1 * y.1 := rfl

@[simp] theorem coe_one (H : HomSubgroup G) : ((1 : H) : G) = 1 := rfl

@[simp, grind =] theorem coe_inv (H : HomSubgroup G) (x : H) : ((x⁻¹ : H) : G) = x.1⁻¹ := rfl

@[simp, grind =] theorem coe_homTwist (H : HomSubgroup G) (x : H) :
    ((homTwist x : H) : G) = homTwist x.1 := rfl

@[simp, grind =] theorem coe_homTwist_symm (H : HomSubgroup G) (x : H) :
    ((homTwist.symm x : H) : G) = homTwist.symm x.1 := rfl

/-! #### Complete Lattice Structure on `HomSubgroup G` -/

instance instTop : Top (HomSubgroup G) where
  top :=
    { carrier := Set.univ
      one_mem' := trivial
      mul_mem' := fun _ _ ↦ trivial
      inv_mem' := fun _ ↦ trivial
      homTwist_mem' := fun _ ↦ trivial
      homTwist_symm_mem' := fun _ ↦ trivial }

@[simp] theorem mem_top (x : G) : x ∈ (⊤ : HomSubgroup G) := trivial

@[simp] theorem coe_top : ((⊤ : HomSubgroup G) : Set G) = Set.univ := rfl

instance instBot : Bot (HomSubgroup G) where
  bot :=
    { carrier := {1}
      one_mem' := rfl
      mul_mem' := by rintro a b rfl rfl; rw [hom_mul_one, homTwist_one]; rfl
      inv_mem' := by rintro a rfl; exact HomGroup.hom_inv_one
      homTwist_mem' := by rintro a rfl; exact homTwist_one
      homTwist_symm_mem' := by rintro a rfl; exact homTwist_symm_one }

@[simp] theorem mem_bot {x : G} : x ∈ (⊥ : HomSubgroup G) ↔ x = 1 := Iff.rfl

@[simp] theorem coe_bot : ((⊥ : HomSubgroup G) : Set G) = {1} := rfl

instance instInf : Min (HomSubgroup G) where
  min H K :=
    { carrier := (H : Set G) ∩ K
      one_mem' := ⟨H.one_mem, K.one_mem⟩
      mul_mem' := fun ha hb ↦ ⟨H.mul_mem ha.1 hb.1, K.mul_mem ha.2 hb.2⟩
      inv_mem' := fun ha ↦ ⟨H.inv_mem ha.1, K.inv_mem ha.2⟩
      homTwist_mem' := fun ha ↦ ⟨H.homTwist_mem ha.1, K.homTwist_mem ha.2⟩
      homTwist_symm_mem' := fun ha ↦ ⟨H.homTwist_symm_mem ha.1, K.homTwist_symm_mem ha.2⟩ }

@[simp] theorem mem_inf {H K : HomSubgroup G} {x : G} : x ∈ H ⊓ K ↔ x ∈ H ∧ x ∈ K := Iff.rfl

@[simp] theorem coe_inf (H K : HomSubgroup G) :
    ((H ⊓ K : HomSubgroup G) : Set G) = (H : Set G) ∩ K := rfl

instance instInfSet : InfSet (HomSubgroup G) where
  sInf s :=
    { carrier := ⋂ H ∈ s, (H : Set G)
      one_mem' := Set.mem_iInter₂.mpr fun H _ ↦ H.one_mem
      mul_mem' := fun ha hb ↦ Set.mem_iInter₂.mpr fun H hH ↦
        H.mul_mem (Set.mem_iInter₂.mp ha H hH) (Set.mem_iInter₂.mp hb H hH)
      inv_mem' := fun ha ↦ Set.mem_iInter₂.mpr fun H hH ↦
        H.inv_mem (Set.mem_iInter₂.mp ha H hH)
      homTwist_mem' := fun ha ↦ Set.mem_iInter₂.mpr fun H hH ↦
        H.homTwist_mem (Set.mem_iInter₂.mp ha H hH)
      homTwist_symm_mem' := fun ha ↦ Set.mem_iInter₂.mpr fun H hH ↦
        H.homTwist_symm_mem (Set.mem_iInter₂.mp ha H hH) }

@[simp] theorem mem_sInf {s : Set (HomSubgroup G)} {x : G} :
    x ∈ sInf s ↔ ∀ H ∈ s, x ∈ H := Set.mem_iInter₂

@[simp] theorem coe_sInf (s : Set (HomSubgroup G)) :
    ((sInf s : HomSubgroup G) : Set G) = ⋂ H ∈ s, (H : Set G) := rfl

instance instCompleteLattice : CompleteLattice (HomSubgroup G) :=
  completeLatticeOfInf (HomSubgroup G) fun _ ↦
    ⟨fun H hH _ hx ↦ mem_sInf.mp hx H hH, fun _ hH _ hx ↦ mem_sInf.mpr fun _ hK ↦ hH hK hx⟩

@[simp]
theorem mem_iInf {ι : Sort*} {p : ι → HomSubgroup G} {x : G} :
    x ∈ iInf p ↔ ∀ i, x ∈ p i := by
  rw [iInf, mem_sInf]
  exact ⟨fun h i ↦ h (p i) ⟨i, rfl⟩, by rintro h _ ⟨i, rfl⟩; exact h i⟩

/-! #### Order Embedding into `Subgroup (Untwist G)` and Union Criterion -/

/-- Underlying subgroup of `Untwist G` associated to a `HomSubgroup G`. -/
@[expose] def toUntwistSubgroup (H : HomSubgroup G) : Subgroup (Untwist G) where
  carrier := {x : Untwist G | x.toUntwist ∈ H}
  one_mem' := H.one_mem
  mul_mem' ha hb := H.homTwist_symm_mem (H.mul_mem ha hb)
  inv_mem' ha := H.inv_mem ha

/-- Order embedding `HomSubgroup G ↪o Subgroup (Untwist G)` sending `H` to
`{x | x.toUntwist ∈ H}`. -/
@[expose] def untwistSubgroup : HomSubgroup G ↪o Subgroup (Untwist G) where
  toFun := toUntwistSubgroup
  inj' _ _ h := ext fun g ↦ Set.ext_iff.mp (congrArg SetLike.coe h) (Untwist.ofUntwist g)
  map_rel_iff' := ⟨fun h g hg ↦ h (x := Untwist.ofUntwist g) hg, fun h _ hx ↦ h hx⟩

@[simp, grind =]
theorem mem_untwistSubgroup (H : HomSubgroup G) (x : Untwist G) :
    x ∈ H.untwistSubgroup ↔ x.toUntwist ∈ H := Iff.rfl

@[simp]
theorem untwistSubgroup_bot : (⊥ : HomSubgroup G).untwistSubgroup = ⊥ := by
  ext x; exact ⟨fun h ↦ Untwist.ext h, fun h ↦ congrArg Untwist.toUntwist h⟩

@[simp]
theorem untwistSubgroup_top : (⊤ : HomSubgroup G).untwistSubgroup = ⊤ := by
  ext x; exact iff_of_true trivial trivial

@[simp]
theorem untwistSubgroup_inf (H K : HomSubgroup G) :
    (H ⊓ K).untwistSubgroup = H.untwistSubgroup ⊓ K.untwistSubgroup := rfl

/-- Characterization of the image of `HomSubgroup.untwistSubgroup`: a subgroup `S` of `Untwist G`
arises from a `HomSubgroup G` if and only if `S` is invariant under `Untwist.aut G`. -/
theorem mem_untwistSubgroup_iff (S : Subgroup (Untwist G)) :
    (∃ H : HomSubgroup G, H.untwistSubgroup = S) ↔
      ∀ x : Untwist G, Untwist.aut G x ∈ S ↔ x ∈ S := by
  constructor
  · rintro ⟨H, rfl⟩ x; exact H.homTwist_mem_iff
  · intro hS
    refine ⟨{
      carrier := {g : G | Untwist.ofUntwist g ∈ S}
      one_mem' := S.one_mem
      mul_mem' := fun {a b} ha hb ↦ by
        change Untwist.ofUntwist (a * b) ∈ S
        have hmul : Untwist.ofUntwist (homTwist.symm (a * b)) ∈ S := S.mul_mem ha hb
        have heq : Untwist.aut G (Untwist.ofUntwist (homTwist.symm (a * b))) =
            Untwist.ofUntwist (a * b) :=
          Untwist.ext (MulEquiv.apply_symm_apply homTwist (a * b))
        exact heq ▸ (hS _).mpr hmul
      inv_mem' := fun ha ↦ S.inv_mem ha
      homTwist_mem' := fun {a} ha ↦ (hS (Untwist.ofUntwist a)).mpr ha
      homTwist_symm_mem' := fun {a} ha ↦
        (hS (Untwist.ofUntwist (homTwist.symm a))).mp
          (by
            have heq : Untwist.aut G (Untwist.ofUntwist (homTwist.symm a)) = Untwist.ofUntwist a :=
              Untwist.ext (MulEquiv.apply_symm_apply homTwist a)
            rwa [heq]) }, ?_⟩
    ext x; rfl

/-- Union criterion for two `HomSubgroup`s: `(H : Set G) ∪ K` is closed under multiplication if
and only if `H ≤ K ∨ K ≤ H`. -/
theorem mul_closed_union_iff (H K : HomSubgroup G) :
    (∀ x ∈ (H : Set G) ∪ K, ∀ y ∈ (H : Set G) ∪ K, x * y ∈ (H : Set G) ∪ K) ↔
      H ≤ K ∨ K ≤ H := by
  constructor
  · intro hmul
    by_contra! hnot
    obtain ⟨hnot1, hnot2⟩ := hnot
    obtain ⟨h, hhH, hhK⟩ := Set.not_subset.mp hnot1
    obtain ⟨k, hkK, hkH⟩ := Set.not_subset.mp hnot2
    rcases hmul h (Or.inl hhH) k (Or.inr hkK) with hhkH | hhkK
    · have hk_eq : k = homTwist.symm (h⁻¹ * homTwist.symm (h * k)) := by
        apply Untwist.equiv.injective
        change Untwist.ofUntwist k = (Untwist.ofUntwist h)⁻¹ *
          (Untwist.ofUntwist h * Untwist.ofUntwist k)
        rw [inv_mul_cancel_left]
      rw [hk_eq] at hkH
      exact hkH (H.homTwist_symm_mem (H.mul_mem (H.inv_mem hhH) (H.homTwist_symm_mem hhkH)))
    · have hh_eq : h = homTwist.symm (homTwist.symm (h * k) * k⁻¹) := by
        apply Untwist.equiv.injective
        change Untwist.ofUntwist h = (Untwist.ofUntwist h * Untwist.ofUntwist k) *
          (Untwist.ofUntwist k)⁻¹
        rw [mul_inv_cancel_right]
      rw [hh_eq] at hhK
      exact hhK (K.homTwist_symm_mem (K.mul_mem (K.homTwist_symm_mem hhkK) (K.inv_mem hkK)))
  · rintro (hHK | hKH) x hx y hy
    · exact Or.inr (K.mul_mem (hx.elim (fun h ↦ hHK h) id) (hy.elim (fun h ↦ hHK h) id))
    · exact Or.inl (H.mul_mem (hx.elim id (fun k ↦ hKH k)) (hy.elim id (fun k ↦ hKH k)))

/-- If the union `(H : Set G) ∪ K` of two `HomSubgroup`s is closed under multiplication, then
`H ⊔ K = H` or `H ⊔ K = K`. -/
theorem sup_eq_left_or_right_of_union (H K : HomSubgroup G)
    (hmul : ∀ x ∈ (H : Set G) ∪ K, ∀ y ∈ (H : Set G) ∪ K, x * y ∈ (H : Set G) ∪ K) :
    H ⊔ K = H ∨ H ⊔ K = K := by
  rcases (mul_closed_union_iff H K).mp hmul with hHK | hKH
  · exact Or.inr (sup_of_le_right hHK)
  · exact Or.inl (sup_of_le_left hKH)

/-! ### 2. Left Cosets and Normal Hom-Subgroups -/

/-- Five-way equivalence characterizing equality of left Hom-cosets `aH = bH`. -/
theorem leftCoset_tfae (H : HomSubgroup G) (a b : G) :
    List.TFAE [
      (fun h ↦ a * h) '' (H : Set G) = (fun h ↦ b * h) '' (H : Set G),
      (((fun h ↦ a * h) '' (H : Set G)) ∩ ((fun h ↦ b * h) '' (H : Set G))).Nonempty,
      a⁻¹ * b ∈ H,
      homTwist b ∈ (fun h ↦ a * h) '' (H : Set G),
      (fun h ↦ homTwist a * h) '' (H : Set G) = (fun h ↦ homTwist b * h) '' (H : Set G)
    ] := by
  tfae_have 1 → 2 := fun h1 ↦ ⟨a * 1, ⟨1, H.one_mem, rfl⟩, h1 ▸ ⟨1, H.one_mem, rfl⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨_, ⟨h₁, hh₁, rfl⟩, ⟨h₂, hh₂, heq⟩⟩
    have hu : Untwist.ofUntwist a * Untwist.ofUntwist h₁ =
        Untwist.ofUntwist b * Untwist.ofUntwist h₂ :=
      Untwist.ext (congrArg homTwist.symm heq.symm)
    have hrel : (Untwist.ofUntwist a)⁻¹ * Untwist.ofUntwist b =
        Untwist.ofUntwist h₁ * (Untwist.ofUntwist h₂)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq,
        mul_assoc (Untwist.ofUntwist a)⁻¹ (Untwist.ofUntwist b) (Untwist.ofUntwist h₂),
        ← hu, inv_mul_cancel_left]
    have hmem : homTwist.symm (a⁻¹ * b) ∈ H := by
      change ((Untwist.ofUntwist a)⁻¹ * Untwist.ofUntwist b).toUntwist ∈ H
      rw [hrel]
      exact H.homTwist_symm_mem (H.mul_mem hh₁ (H.inv_mem hh₂))
    exact H.homTwist_symm_mem_iff.mp hmem
  tfae_have 3 → 4 := fun h3 ↦ by
    refine ⟨homTwist.symm (a⁻¹ * b), H.homTwist_symm_mem h3, ?_⟩
    have hu : Untwist.ofUntwist a * Untwist.ofUntwist (homTwist.symm (a⁻¹ * b)) =
        Untwist.ofUntwist b := by
      change Untwist.ofUntwist a * ((Untwist.ofUntwist a)⁻¹ * Untwist.ofUntwist b) = _
      rw [mul_inv_cancel_left]
    have h1 := congrArg (fun x : Untwist G ↦ homTwist x.toUntwist) hu
    simpa only [Untwist.toUntwist_mul, map_mul, MulEquiv.apply_symm_apply] using h1
  tfae_have 4 → 1 := by
    rintro ⟨h₀, hh₀, hh₀_eq⟩
    dsimp only at hh₀_eq
    have hu : Untwist.ofUntwist b = Untwist.ofUntwist a * Untwist.ofUntwist h₀ := by
      apply Untwist.ext
      change b = homTwist.symm (a * h₀)
      rw [hh₀_eq, MulEquiv.symm_apply_apply]
    ext y
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨homTwist.symm (h₀⁻¹ * h),
        H.homTwist_symm_mem (H.mul_mem (H.inv_mem hh₀) hh), ?_⟩
      have hu2 : Untwist.ofUntwist b * ((Untwist.ofUntwist h₀)⁻¹ * Untwist.ofUntwist h) =
          Untwist.ofUntwist a * Untwist.ofUntwist h := by
        rw [hu, mul_assoc, mul_inv_cancel_left]
      have h1 := congrArg (fun x : Untwist G ↦ homTwist x.toUntwist) hu2
      simpa only [Untwist.toUntwist_mul, Untwist.toUntwist_inv,
        ← HomSemigroup.homTwist_symm_mul, MulEquiv.apply_symm_apply] using h1
    · rintro ⟨h, hh, rfl⟩
      refine ⟨homTwist.symm (h₀ * h),
        H.homTwist_symm_mem (H.mul_mem hh₀ hh), ?_⟩
      have hu2 : Untwist.ofUntwist a * (Untwist.ofUntwist h₀ * Untwist.ofUntwist h) =
          Untwist.ofUntwist b * Untwist.ofUntwist h := by
        rw [hu, mul_assoc]
      have h1 := congrArg (fun x : Untwist G ↦ homTwist x.toUntwist) hu2
      simpa only [Untwist.toUntwist_mul, ← HomSemigroup.homTwist_symm_mul,
        MulEquiv.apply_symm_apply] using h1
  tfae_have 1 → 5 := fun h1 ↦ by
    ext y
    have hy : homTwist.symm y ∈ (fun h ↦ a * h) '' (H : Set G) ↔
        homTwist.symm y ∈ (fun h ↦ b * h) '' (H : Set G) := by rw [h1]
    constructor
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨h', hh', hh'_eq⟩ := hy.mp ⟨homTwist.symm h, H.homTwist_symm_mem hh, by
        dsimp only
        rw [← MulEquiv.symm_apply_apply homTwist a, HomSemigroup.homTwist_symm_mul,
          MulEquiv.apply_symm_apply]⟩
      refine ⟨homTwist h', H.homTwist_mem hh', ?_⟩
      simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg (homTwist (G := G)) hh'_eq
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨h', hh', hh'_eq⟩ := hy.mpr ⟨homTwist.symm h, H.homTwist_symm_mem hh, by
        dsimp only
        rw [← MulEquiv.symm_apply_apply homTwist b, HomSemigroup.homTwist_symm_mul,
          MulEquiv.apply_symm_apply]⟩
      refine ⟨homTwist h', H.homTwist_mem hh', ?_⟩
      simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg (homTwist (G := G)) hh'_eq
  tfae_have 5 → 1 := fun h5 ↦ by
    ext y
    have hy : homTwist y ∈ (fun h ↦ homTwist a * h) '' (H : Set G) ↔
        homTwist y ∈ (fun h ↦ homTwist b * h) '' (H : Set G) := by rw [h5]
    constructor
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨h', hh', hh'_eq⟩ := hy.mp
        ⟨homTwist h, H.homTwist_mem hh, (map_mul homTwist a h).symm⟩
      refine ⟨homTwist.symm h', H.homTwist_symm_mem hh', ?_⟩
      simpa only [HomSemigroup.homTwist_symm_mul, MulEquiv.symm_apply_apply] using
        congrArg (homTwist (G := G)).symm hh'_eq
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨h', hh', hh'_eq⟩ := hy.mpr
        ⟨homTwist h, H.homTwist_mem hh, (map_mul homTwist b h).symm⟩
      refine ⟨homTwist.symm h', H.homTwist_symm_mem hh', ?_⟩
      simpa only [HomSemigroup.homTwist_symm_mul, MulEquiv.symm_apply_apply] using
        congrArg (homTwist (G := G)).symm hh'_eq
  tfae_finish

/-- Left coset equality criterion `aH = bH ↔ a⁻¹ * b ∈ H`. -/
theorem leftCoset_eq_iff (H : HomSubgroup G) (a b : G) :
    (fun h ↦ a * h) '' (H : Set G) = (fun h ↦ b * h) '' (H : Set G) ↔ a⁻¹ * b ∈ H :=
  (H.leftCoset_tfae a b).out 1 3

/-- A `HomSubgroup H` of `G` is *normal* if `(g * h) * homTwist g⁻¹ ∈ H` for all `g : G` and
`h ∈ H`. -/
class IsNormal (H : HomSubgroup G) : Prop where
  /-- Closure under Hom-conjugation `(g * h) * homTwist g⁻¹ ∈ H`. -/
  conj_mem' : ∀ g : G, ∀ h ∈ H, (g * h) * homTwist g⁻¹ ∈ H

/-- Definitional characterization of `HomSubgroup.IsNormal`. -/
theorem isNormal_def (H : HomSubgroup G) :
    H.IsNormal ↔ ∀ g : G, ∀ h ∈ H, (g * h) * homTwist g⁻¹ ∈ H :=
  ⟨fun h ↦ h.conj_mem', fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `HomSubgroup.IsNormal`. -/
@[grind =]
theorem isNormal_iff {H : HomSubgroup G} :
    H.IsNormal ↔ ∀ g : G, ∀ h ∈ H, (g * h) * homTwist g⁻¹ ∈ H :=
  isNormal_def H

/-- Five-way equivalence characterizing normality of a `HomSubgroup H` of `G`. -/
theorem isNormal_tfae (H : HomSubgroup G) :
    List.TFAE [
      ∀ g : G, (fun h ↦ g * h) '' (H : Set G) = (fun h ↦ h * g) '' (H : Set G),
      ∀ g : G, ∀ h ∈ H, (g * h) * homTwist g⁻¹ ∈ H,
      ∀ g : G, (fun h ↦ (g * h) * homTwist g⁻¹) '' (H : Set G) ⊆ (H : Set G),
      ∀ g : G, (fun h ↦ (g * h) * homTwist g⁻¹) '' (H : Set G) = (H : Set G),
      ∀ g : G, (fun h ↦ homTwist g * h) '' (H : Set G) = (fun h ↦ h * homTwist g) '' (H : Set G)
    ] := by
  tfae_have 1 → 2 := fun h1 g h hh ↦ by
    have hmem : g * h ∈ (fun h' ↦ h' * g) '' (H : Set G) := by rw [← h1 g]; exact ⟨h, hh, rfl⟩
    obtain ⟨h', hh', hh'_eq⟩ := hmem
    dsimp only at hh'_eq
    have heq : (g * h) * homTwist g⁻¹ = homTwist (homTwist h') := by
      rw [← hh'_eq, ← hom_mul_assoc, hom_mul_inv, hom_mul_one]
    exact heq ▸ H.homTwist_mem (H.homTwist_mem hh')
  tfae_have 2 → 3 := fun h2 g ↦ Set.image_subset_iff.mpr (h2 g)
  tfae_have 3 → 4 := fun h3 g ↦ Set.Subset.antisymm (h3 g) fun h hh ↦ by
    let h' : G := homTwist.symm (homTwist.symm
      ((g⁻¹ * homTwist.symm (homTwist.symm h)) * homTwist (g⁻¹)⁻¹))
    refine ⟨h', H.homTwist_symm_mem (H.homTwist_symm_mem
      (h3 g⁻¹ ⟨_, H.homTwist_symm_mem (H.homTwist_symm_mem hh), rfl⟩)), ?_⟩
    change (g * h') * homTwist g⁻¹ = h
    apply Untwist.equiv.injective
    dsimp only [Untwist.equiv_apply]
    have hconj : ∀ (x y : G), Untwist.ofUntwist ((x * y) * homTwist x⁻¹) =
        Untwist.aut G (Untwist.aut G (Untwist.ofUntwist x * Untwist.ofUntwist y *
          (Untwist.ofUntwist x)⁻¹)) := fun x y ↦ Untwist.ext <| by
      change (x * y) * homTwist x⁻¹ = homTwist (homTwist (homTwist.symm
        (homTwist.symm (x * y) * x⁻¹)))
      rw [MulEquiv.apply_symm_apply, map_mul, MulEquiv.apply_symm_apply]
    have hinner : Untwist.ofUntwist h' =
        (Untwist.aut G).symm ((Untwist.aut G).symm (Untwist.ofUntwist
          ((g⁻¹ * homTwist.symm (homTwist.symm h)) * homTwist (g⁻¹)⁻¹))) := rfl
    rw [hconj, hinner, hconj, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    have hg_inv : Untwist.ofUntwist g⁻¹ = (Untwist.ofUntwist g)⁻¹ := rfl
    have hh_symm : Untwist.ofUntwist (homTwist.symm (homTwist.symm h)) =
        (Untwist.aut G).symm ((Untwist.aut G).symm (Untwist.ofUntwist h)) := rfl
    rw [hg_inv, inv_inv, hh_symm,
      ← mul_assoc (Untwist.ofUntwist g) ((Untwist.ofUntwist g)⁻¹ * _),
      ← mul_assoc (Untwist.ofUntwist g), mul_inv_cancel, one_mul, mul_inv_cancel_right,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  tfae_have 4 → 5 := fun h4 g ↦ by
    have h3 : ∀ x : G, ∀ y ∈ H, (x * y) * homTwist x⁻¹ ∈ H := fun x y hy ↦ by
      have hmem : (x * y) * homTwist x⁻¹ ∈ (H : Set G) := by rw [← h4 x]; exact ⟨y, hy, rfl⟩
      exact hmem
    have h1 : ∀ x : G, (fun h ↦ x * h) '' (H : Set G) = (fun h ↦ h * x) '' (H : Set G) := by
      intro x
      ext y
      constructor
      · rintro ⟨h, hh, rfl⟩
        let h₃ : G := homTwist.symm
          ((homTwist.symm x * homTwist.symm h) * homTwist (homTwist.symm x)⁻¹)
        refine ⟨h₃, H.homTwist_symm_mem (h3 (homTwist.symm x) (homTwist.symm h)
          (H.homTwist_symm_mem hh)), ?_⟩
        change h₃ * x = x * h
        dsimp only [h₃]
        calc
          homTwist.symm ((homTwist.symm x * homTwist.symm h) *
              homTwist (homTwist.symm x)⁻¹) * x
            = homTwist.symm ((homTwist.symm x * homTwist.symm h) *
                homTwist (homTwist.symm x)⁻¹) * homTwist.symm (homTwist x) := by
              rw [MulEquiv.symm_apply_apply]
          _ = homTwist.symm (((homTwist.symm x * homTwist.symm h) *
                homTwist (homTwist.symm x)⁻¹) * homTwist x) :=
              (HomSemigroup.homTwist_symm_mul _ _).symm
          _ = homTwist.symm (homTwist (homTwist.symm x * homTwist.symm h) *
                (homTwist (homTwist.symm x)⁻¹ * x)) :=
              congrArg homTwist.symm (hom_mul_assoc _ _ _).symm
          _ = x * h := by
              rw [HomSemigroup.homTwist_symm_mul, MulEquiv.symm_apply_apply, ← homTwist_inv,
                MulEquiv.apply_symm_apply, hom_inv_mul, homTwist_symm_one, hom_mul_one,
                map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      · rintro ⟨h, hh, rfl⟩
        have hconj1 : homTwist x⁻¹ * (h * x) ∈ H := by
          have hmem := h3 (homTwist.symm x)⁻¹ (homTwist.symm h) (H.homTwist_symm_mem hh)
          rw [hom_inv_inv] at hmem
          have heq : homTwist (((homTwist.symm x)⁻¹ * homTwist.symm h) *
              homTwist (homTwist.symm x)) = homTwist x⁻¹ * (h * x) := by
            calc
              homTwist (((homTwist.symm x)⁻¹ * homTwist.symm h) * homTwist (homTwist.symm x))
                = homTwist (homTwist (homTwist.symm x)⁻¹ * (homTwist.symm h * homTwist.symm x)) :=
                  congrArg homTwist (hom_mul_assoc _ _ _).symm
              _ = homTwist (homTwist (homTwist.symm x)⁻¹) *
                    homTwist (homTwist.symm h * homTwist.symm x) :=
                  map_mul homTwist _ _
              _ = homTwist x⁻¹ * (h * x) := by
                  rw [← homTwist_inv, MulEquiv.apply_symm_apply, ← HomSemigroup.homTwist_symm_mul,
                    MulEquiv.apply_symm_apply]
          exact heq ▸ H.homTwist_mem hmem
        let h₄ : G := homTwist.symm (x⁻¹ * homTwist.symm (h * x))
        have hh4 : h₄ ∈ H := by
          apply H.homTwist_symm_mem
          rw [← H.homTwist_mem_iff, map_mul, MulEquiv.apply_symm_apply]
          exact hconj1
        refine ⟨h₄, hh4, ?_⟩
        change x * h₄ = h * x
        have hu : Untwist.ofUntwist x * Untwist.ofUntwist h₄ =
            Untwist.ofUntwist h * Untwist.ofUntwist x := by
          change Untwist.ofUntwist x *
              ((Untwist.ofUntwist x)⁻¹ * (Untwist.ofUntwist h * Untwist.ofUntwist x)) = _
          rw [mul_inv_cancel_left]
        exact homTwist.symm.injective (congrArg Untwist.toUntwist hu)
    exact h1 (homTwist g)
  tfae_have 5 → 1 := fun h5 g ↦ by
    simpa only [MulEquiv.apply_symm_apply] using h5 (homTwist.symm g)
  tfae_finish

/-- Normality of `H` in `G` is equivalent to normality of `H.untwistSubgroup` in `Untwist G`. -/
theorem isNormal_iff_untwistSubgroup_normal (H : HomSubgroup G) :
    H.IsNormal ↔ H.untwistSubgroup.Normal := by
  have hconj : ∀ (g h : G), (g * h) * homTwist g⁻¹ =
      homTwist (homTwist ((Untwist.ofUntwist g * Untwist.ofUntwist h *
        (Untwist.ofUntwist g)⁻¹).toUntwist)) := fun g h ↦ by
    change (g * h) * homTwist g⁻¹ = homTwist (homTwist (homTwist.symm
      (homTwist.symm (g * h) * g⁻¹)))
    rw [MulEquiv.apply_symm_apply, map_mul, MulEquiv.apply_symm_apply]
  rw [isNormal_iff]
  constructor
  · intro hN
    refine ⟨fun x hx g ↦ ?_⟩
    change (g * x * g⁻¹).toUntwist ∈ H
    rw [← H.homTwist_mem_iff, ← H.homTwist_mem_iff, ← hconj]
    exact hN g.toUntwist x.toUntwist hx
  · intro hN g h hh
    rw [hconj, H.homTwist_mem_iff, H.homTwist_mem_iff]
    exact hN.conj_mem (Untwist.ofUntwist h) hh (Untwist.ofUntwist g)

/-- Normality of `H` transfers to its underlying subgroup `H.untwistSubgroup` of `Untwist G`. -/
@[expose] instance instUntwistSubgroupNormal (H : HomSubgroup G) [hN : H.IsNormal] :
    H.untwistSubgroup.Normal :=
  (isNormal_iff_untwistSubgroup_normal H).mp hN

end Basic

end HomSubgroup

/-! ### 3. Center of a Hom-Group -/

namespace HomGroup

/-- The *center* of a `HomGroup G`, consisting of elements commuting with every element of `G`. -/
@[expose] def center (G : Type*) [HomGroup G] : HomSubgroup G where
  carrier := {z : G | ∀ g : G, z * g = g * z}
  one_mem' g := (hom_one_mul g).trans (hom_mul_one g).symm
  mul_mem' {a b} ha hb g := by
    have ha' : ∀ x : Untwist G, Untwist.ofUntwist a * x = x * Untwist.ofUntwist a := fun x ↦
      Untwist.ext (congrArg homTwist.symm (ha x.toUntwist))
    have hb' : ∀ x : Untwist G, Untwist.ofUntwist b * x = x * Untwist.ofUntwist b := fun x ↦
      Untwist.ext (congrArg homTwist.symm (hb x.toUntwist))
    have h1 : (Untwist.ofUntwist a * Untwist.ofUntwist b) * Untwist.ofUntwist (homTwist.symm g) =
        Untwist.ofUntwist (homTwist.symm g) * (Untwist.ofUntwist a * Untwist.ofUntwist b) := by
      rw [mul_assoc, hb', ← mul_assoc, ha', mul_assoc]
    have h2 := congrArg (fun u : Untwist G ↦ homTwist (homTwist u.toUntwist)) h1
    simpa only [Untwist.toUntwist_mul, HomSemigroup.homTwist_symm_mul, map_mul,
      MulEquiv.apply_symm_apply] using h2
  inv_mem' {a} ha g := by
    have ha' : ∀ x : Untwist G, Untwist.ofUntwist a * x = x * Untwist.ofUntwist a := fun x ↦
      Untwist.ext (congrArg homTwist.symm (ha x.toUntwist))
    have hinv : (Untwist.ofUntwist a)⁻¹ * Untwist.ofUntwist g =
        Untwist.ofUntwist g * (Untwist.ofUntwist a)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha', mul_assoc, mul_inv_cancel, mul_one]
    have h2 := congrArg (fun u : Untwist G ↦ homTwist u.toUntwist) hinv
    simpa only [Untwist.toUntwist_mul, Untwist.toUntwist_inv, map_mul,
      MulEquiv.apply_symm_apply] using h2
  homTwist_mem' {a} ha g := by
    have h := congrArg (homTwist (G := G)) (ha (homTwist.symm g))
    simpa only [map_mul, MulEquiv.apply_symm_apply] using h
  homTwist_symm_mem' {a} ha g := by
    have h := congrArg (homTwist (G := G)).symm (ha (homTwist g))
    simpa only [HomSemigroup.homTwist_symm_mul, MulEquiv.symm_apply_apply] using h

/-- Membership characterization for `HomGroup.center G`. -/
@[grind =]
theorem mem_center_iff {G : Type*} [HomGroup G] {z : G} :
    z ∈ center G ↔ ∀ g : G, z * g = g * z := Iff.rfl

/-- The center of any `HomGroup G` is a normal `HomSubgroup`. -/
@[expose] instance center_isNormal (G : Type*) [HomGroup G] : (center G).IsNormal := by
  rw [HomSubgroup.isNormal_iff]
  intro g z hz k
  have h1 : (g * z) * homTwist g⁻¹ = homTwist (homTwist z) := by
    rw [(mem_center_iff.mp hz g).symm, ← hom_mul_assoc, hom_mul_inv, hom_mul_one]
  rw [h1]
  exact (center G).homTwist_mem ((center G).homTwist_mem hz) k

end HomGroup

/-! ### 4. Quotient Hom-Groups (`HomQuotient`) -/

/-- The quotient of a `HomGroup G` by a `HomSubgroup H`, wrapping the coset quotient
`Untwist G ⧸ H.untwistSubgroup` with the induced Hom-group structure. -/
@[ext]
structure HomQuotient {G : Type*} [HomGroup G] (H : HomSubgroup G) where
  /-- Wrap a coset in `Untwist G ⧸ H.untwistSubgroup` into `HomQuotient H`. -/
  ofQuotient ::
  /-- Underlying coset in `Untwist G ⧸ H.untwistSubgroup`. -/
  toQuotient : Untwist G ⧸ H.untwistSubgroup

namespace HomQuotient

section Basic

variable {G : Type*} [HomGroup G] {H : HomSubgroup G}

/-- Canonical carrier equivalence `(Untwist G ⧸ H.untwistSubgroup) ≃ HomQuotient H`. -/
@[expose] def equiv : (Untwist G ⧸ H.untwistSubgroup) ≃ HomQuotient H where
  toFun := ofQuotient
  invFun := toQuotient
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem toQuotient_ofQuotient (q : Untwist G ⧸ H.untwistSubgroup) :
    (ofQuotient q).toQuotient = q := rfl

@[simp] theorem ofQuotient_toQuotient (q : HomQuotient H) : ofQuotient q.toQuotient = q := rfl

@[simp, grind =] theorem equiv_apply (q : Untwist G ⧸ H.untwistSubgroup) :
    equiv q = ofQuotient q := rfl

@[simp, grind =] theorem equiv_symm_apply (q : HomQuotient H) :
    equiv.symm q = q.toQuotient := rfl

/-- Canonical projection `G → HomQuotient H`. -/
@[expose] def mk (g : G) : HomQuotient H :=
  ofQuotient (Quotient.mk'' (Untwist.ofUntwist g))

@[simp, grind =] theorem toQuotient_mk (g : G) :
    (mk (H := H) g).toQuotient = Quotient.mk'' (Untwist.ofUntwist g) := rfl

/-- `HomQuotient.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (H := H)) := fun ⟨q⟩ ↦
  Quotient.inductionOn' q fun x ↦ ⟨x.toUntwist, rfl⟩

/-- Induction principle for `HomQuotient H` along `HomQuotient.mk`. -/
theorem inductionOn {motive : HomQuotient H → Prop} (q : HomQuotient H)
    (h : ∀ g : G, motive (mk g)) : motive q :=
  let ⟨q'⟩ := q; Quotient.inductionOn' q' fun x ↦ h x.toUntwist

/-- Criterion for equality in `HomQuotient H`: `mk a = mk b ↔ a⁻¹ * b ∈ H`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {a b : G} : mk (H := H) a = mk b ↔ a⁻¹ * b ∈ H := by
  rw [HomQuotient.ext_iff, toQuotient_mk, toQuotient_mk, QuotientGroup.eq]
  exact H.homTwist_symm_mem_iff

instance instMul (H : HomSubgroup G) [H.IsNormal] : Mul (HomQuotient H) where
  mul q₁ q₂ := Quotient.liftOn₂' q₁.toQuotient q₂.toQuotient
    (fun x y : Untwist G ↦ mk (H := H) (x.toUntwist * y.toUntwist))
    fun x₁ y₁ x₂ y₂ hx hy ↦ HomQuotient.ext <| Quotient.sound <| QuotientGroup.leftRel_apply.mpr <|
      by
        change (Untwist.ofUntwist (x₁.toUntwist * y₁.toUntwist))⁻¹ *
          Untwist.ofUntwist (x₂.toUntwist * y₂.toUntwist) ∈ H.untwistSubgroup
        have hx' : x₁⁻¹ * x₂ ∈ H.untwistSubgroup := QuotientGroup.leftRel_apply.mp hx
        have hy' : y₁⁻¹ * y₂ ∈ H.untwistSubgroup := QuotientGroup.leftRel_apply.mp hy
        have hconj : y₁⁻¹ * (x₁⁻¹ * x₂) * (y₁⁻¹)⁻¹ ∈ H.untwistSubgroup :=
          (HomSubgroup.instUntwistSubgroupNormal H).conj_mem (x₁⁻¹ * x₂) hx' y₁⁻¹
        have haut : ∀ a b : Untwist G,
            Untwist.ofUntwist (a.toUntwist * b.toUntwist) = Untwist.aut G (a * b) := fun a b ↦
          Untwist.ext (MulEquiv.apply_symm_apply homTwist (a.toUntwist * b.toUntwist)).symm
        rw [haut x₁ y₁, haut x₂ y₂, ← map_inv, ← map_mul]
        have h1 : (x₁ * y₁)⁻¹ * (x₂ * y₂) = y₁⁻¹ * (x₁⁻¹ * x₂) * (y₁⁻¹)⁻¹ * (y₁⁻¹ * y₂) := by
          rw [mul_inv_rev, mul_assoc, ← mul_assoc x₁⁻¹ x₂ y₂, ← mul_assoc y₁⁻¹ (x₁⁻¹ * x₂) y₂,
            inv_inv, mul_assoc (y₁⁻¹ * (x₁⁻¹ * x₂)) y₁ (y₁⁻¹ * y₂), ← mul_assoc y₁ y₁⁻¹ y₂,
            mul_inv_cancel, one_mul]
        rw [h1]
        exact H.homTwist_mem (H.untwistSubgroup.mul_mem hconj hy')

/-- Unit element `mk 1` on `HomQuotient H`. -/
instance instOne (H : HomSubgroup G) : One (HomQuotient H) where
  one := mk (H := H) 1

instance instInv (H : HomSubgroup G) [H.IsNormal] : Inv (HomQuotient H) where
  inv q := Quotient.liftOn' q.toQuotient (fun x : Untwist G ↦ mk (H := H) x.toUntwist⁻¹)
    fun x₁ x₂ hx ↦ HomQuotient.ext <| Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
      change x₁⁻¹⁻¹ * x₂⁻¹ ∈ H.untwistSubgroup
      have hx' : x₁⁻¹ * x₂ ∈ H.untwistSubgroup := QuotientGroup.leftRel_apply.mp hx
      have h1 : x₁⁻¹⁻¹ * x₂⁻¹ = x₂ * (x₁⁻¹ * x₂)⁻¹ * x₂⁻¹ := by
        rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [h1]
      exact (HomSubgroup.instUntwistSubgroupNormal H).conj_mem _ (H.untwistSubgroup.inv_mem hx') x₂

/-- Quotient Hom-group structure on `HomQuotient H` when `H` is normal. -/
instance instHomGroup (H : HomSubgroup G) [H.IsNormal] : HomGroup (HomQuotient H) where
  toMul := HomQuotient.instMul H
  toOne := HomQuotient.instOne H
  toInv := HomQuotient.instInv H
  homTwist :=
    { toFun := fun q ↦ Quotient.liftOn' q.toQuotient
        (fun x : Untwist G ↦ mk (H := H) (homTwist x.toUntwist))
        fun x₁ x₂ hx ↦ HomQuotient.ext <| Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
          change (Untwist.aut G x₁)⁻¹ * Untwist.aut G x₂ ∈ H.untwistSubgroup
          rw [← map_inv, ← map_mul]
          exact H.homTwist_mem (QuotientGroup.leftRel_apply.mp hx)
      invFun := fun q ↦ Quotient.liftOn' q.toQuotient
        (fun x : Untwist G ↦ mk (H := H) (homTwist.symm x.toUntwist))
        fun x₁ x₂ hx ↦ HomQuotient.ext <| Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
          change ((Untwist.aut G).symm x₁)⁻¹ * (Untwist.aut G).symm x₂ ∈ H.untwistSubgroup
          rw [← map_inv, ← map_mul]
          exact H.homTwist_symm_mem (QuotientGroup.leftRel_apply.mp hx)
      left_inv := fun ⟨q⟩ ↦ Quotient.inductionOn' q fun x ↦
        congrArg ofQuotient <| congrArg Quotient.mk'' ((Untwist.aut G).symm_apply_apply x)
      right_inv := fun ⟨q⟩ ↦ Quotient.inductionOn' q fun x ↦
        congrArg ofQuotient <| congrArg Quotient.mk'' ((Untwist.aut G).apply_symm_apply x)
      map_mul' := fun ⟨q₁⟩ ⟨q₂⟩ ↦ Quotient.inductionOn₂' q₁ q₂ fun x y ↦
        congrArg mk (map_mul homTwist x.toUntwist y.toUntwist) }
  hom_mul_assoc' := fun ⟨q₁⟩ ⟨q₂⟩ ⟨q₃⟩ ↦ Quotient.inductionOn₃' q₁ q₂ q₃ fun x y z ↦
    congrArg mk (hom_mul_assoc x.toUntwist y.toUntwist z.toUntwist)
  hom_mul_one' := fun ⟨q⟩ ↦ Quotient.inductionOn' q fun x ↦ congrArg mk (hom_mul_one x.toUntwist)
  hom_one_mul' := fun ⟨q⟩ ↦ Quotient.inductionOn' q fun x ↦ congrArg mk (hom_one_mul x.toUntwist)
  hom_mul_inv' := fun ⟨q⟩ ↦ Quotient.inductionOn' q fun x ↦ congrArg mk (hom_mul_inv x.toUntwist)
  hom_inv_mul' := fun ⟨q⟩ ↦ Quotient.inductionOn' q fun x ↦ congrArg mk (hom_inv_mul x.toUntwist)

@[simp, grind =] theorem mk_mul [H.IsNormal] (a b : G) :
    mk (H := H) (a * b) = mk a * mk b := rfl

@[simp, grind =] theorem mk_one : mk (H := H) (1 : G) = 1 := rfl

@[simp, grind =] theorem mk_inv [H.IsNormal] (a : G) : mk (H := H) a⁻¹ = (mk a)⁻¹ := rfl

@[simp, grind =] theorem homTwist_mk [H.IsNormal] (a : G) :
    homTwist (mk (H := H) a) = mk (homTwist a) := rfl

@[simp, grind =] theorem homTwist_symm_mk [H.IsNormal] (a : G) :
    homTwist.symm (mk (H := H) a) = mk (homTwist.symm a) := rfl

end Basic

end HomQuotient

/-! ### 5. Hom-Group Homomorphisms and Weak Hom-Group Homomorphisms -/

/-- A *Hom-group homomorphism* `f : HomGroupHom G H` is a map `G → H` preserving multiplication `*`
and intertwining the twisting bijections `homTwist`. -/
structure HomGroupHom (G : Type*) (H : Type*) [HomGroup G] [HomGroup H] where
  /-- Underlying function `G → H`. -/
  toFun : G → H
  /-- Preservation of Hom-group multiplication. -/
  map_mul' : ∀ x y : G, toFun (x * y) = toFun x * toFun y
  /-- Compatibility with the twisting bijections `homTwist`. -/
  map_homTwist' : ∀ x : G, toFun (homTwist x) = homTwist (toFun x)

/-- Scoped infix notation for Hom-group homomorphisms `G →ₕ H`. -/
scoped[PaperLib.HomGroup] infixr:25 " →ₕ " => HomGroupHom

/-- A *weak Hom-group homomorphism* is a map `f : G → H` preserving multiplication `f (x * y) =
f x * f y` without necessarily commuting with `homTwist` or fixing `1`. -/
@[expose] def IsWeakHomGroupHom {G : Type*} {H : Type*} [HomGroup G] [HomGroup H]
    (f : G → H) : Prop :=
  ∀ x y : G, f (x * y) = f x * f y

/-- Definitional unfolding of `IsWeakHomGroupHom`. -/
theorem isWeakHomGroupHom_def {G : Type*} {H : Type*} [HomGroup G] [HomGroup H] (f : G → H) :
    IsWeakHomGroupHom f = ∀ x y : G, f (x * y) = f x * f y := rfl

/-- Logical characterization of `IsWeakHomGroupHom`. -/
@[grind =]
theorem isWeakHomGroupHom_iff {G : Type*} {H : Type*} [HomGroup G] [HomGroup H] {f : G → H} :
    IsWeakHomGroupHom f ↔ ∀ x y : G, f (x * y) = f x * f y := Iff.rfl

/-- A weak Hom-group homomorphism commutes with `homTwist` if and only if it maps `1` to `1`. -/
theorem IsWeakHomGroupHom.map_homTwist_iff_map_one {G : Type*} {H : Type*}
    [HomGroup G] [HomGroup H] {f : G → H} (hf : IsWeakHomGroupHom f) :
    (∀ x : G, f (homTwist x) = homTwist (f x)) ↔ f 1 = 1 := by
  constructor
  · intro htw
    apply HomGroup.eq_one_of_mul_self_eq_homTwist
    rw [← hf, hom_mul_one, htw 1]
  · intro h1 x
    rw [← hom_mul_one x, hf x 1, h1, hom_mul_one]

namespace HomGroupHom

section Basic

variable {G : Type*} {H : Type*} {K : Type*} [HomGroup G] [HomGroup H] [HomGroup K]

instance instFunLike : FunLike (HomGroupHom G H) G H where
  coe := HomGroupHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : HomGroupHom G H} (h : ∀ x : G, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem map_mul (f : HomGroupHom G H) (x y : G) : f (x * y) = f x * f y := f.map_mul' x y

@[simp, grind =]
theorem map_homTwist (f : HomGroupHom G H) (x : G) :
    f (homTwist x) = homTwist (f x) := f.map_homTwist' x

theorem isWeakHomGroupHom (f : HomGroupHom G H) : IsWeakHomGroupHom f := f.map_mul

@[simp, grind =]
theorem map_one (f : HomGroupHom G H) : f 1 = 1 := by
  apply HomGroup.eq_one_of_mul_self_eq_homTwist
  rw [← f.map_mul, hom_mul_one, f.map_homTwist]

@[simp, grind =]
theorem map_inv (f : HomGroupHom G H) (x : G) : f x⁻¹ = (f x)⁻¹ :=
  HomGroup.eq_inv_of_mul_eq_one <| by rw [← f.map_mul, hom_mul_inv, f.map_one]

@[simp, grind =]
theorem map_homTwist_symm (f : HomGroupHom G H) (x : G) :
    f (homTwist.symm x) = homTwist.symm (f x) := by
  apply homTwist.injective
  rw [← f.map_homTwist, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end Basic

section Explicit

variable (G : Type*) (H : Type*) [HomGroup G] [HomGroup H]

/-- Identity Hom-group homomorphism. -/
@[expose] def id : HomGroupHom G G where
  toFun x := x
  map_mul' _ _ := rfl
  map_homTwist' _ := rfl

/-- Canonical left injection `G →ₕ G × H` into a binary product. -/
@[expose] def inl : HomGroupHom G (G × H) where
  toFun g := (g, 1)
  map_mul' _ _ := Prod.ext rfl (by change (1 : H) = 1 * 1; rw [hom_mul_one, homTwist_one])
  map_homTwist' _ := Prod.ext rfl (by change (1 : H) = homTwist 1; rw [homTwist_one])

/-- Canonical right injection `H →ₕ G × H` into a binary product. -/
@[expose] def inr : HomGroupHom H (G × H) where
  toFun h := (1, h)
  map_mul' _ _ := Prod.ext (by change (1 : G) = 1 * 1; rw [hom_mul_one, homTwist_one]) rfl
  map_homTwist' _ := Prod.ext (by change (1 : G) = homTwist 1; rw [homTwist_one]) rfl

end Explicit

section Basic

variable {G : Type*} {H : Type*} {K : Type*} [HomGroup G] [HomGroup H] [HomGroup K]

@[simp] theorem id_apply (x : G) : id G x = x := rfl

@[simp] theorem inl_apply (g : G) : inl G H g = (g, 1) := rfl

@[simp] theorem inr_apply (h : H) : inr G H h = (1, h) := rfl

/-- Composition of Hom-group homomorphisms. -/
@[expose] def comp (g : HomGroupHom H K) (f : HomGroupHom G H) : HomGroupHom G K where
  toFun x := g (f x)
  map_mul' x y := by rw [f.map_mul, g.map_mul]
  map_homTwist' x := by rw [f.map_homTwist, g.map_homTwist]

@[simp] theorem comp_apply (g : HomGroupHom H K) (f : HomGroupHom G H) (x : G) :
    g.comp f x = g (f x) := rfl

/-- Canonical inclusion `N →ₕ G` of a `HomSubgroup`. -/
@[expose] def subtype (N : HomSubgroup G) : HomGroupHom N G where
  toFun x := x.1
  map_mul' x y := HomSubgroup.coe_mul N x y
  map_homTwist' x := HomSubgroup.coe_homTwist N x

@[simp] theorem subtype_apply (N : HomSubgroup G) (x : N) : subtype N x = x.1 := rfl

/-- Canonical quotient homomorphism `G →ₕ HomQuotient N` for a normal `HomSubgroup N`. -/
@[expose] def quotientMk (N : HomSubgroup G) [N.IsNormal] : HomGroupHom G (HomQuotient N) where
  toFun := HomQuotient.mk (H := N)
  map_mul' := HomQuotient.mk_mul (H := N)
  map_homTwist' x := (HomQuotient.homTwist_mk (H := N) x).symm

@[simp] theorem quotientMk_apply (N : HomSubgroup G) [N.IsNormal] (g : G) :
    quotientMk N g = HomQuotient.mk (H := N) g := rfl

/-- Kernel of a Hom-group homomorphism `f : HomGroupHom G H`. -/
@[expose] def ker (f : HomGroupHom G H) : HomSubgroup G where
  carrier := {x : G | f x = 1}
  one_mem' := f.map_one
  mul_mem' ha hb := by change f (_ * _) = 1; rw [f.map_mul, ha, hb, hom_mul_one, homTwist_one]
  inv_mem' ha := by change f _⁻¹ = 1; rw [f.map_inv, ha, HomGroup.hom_inv_one]
  homTwist_mem' ha := by change f (homTwist _) = 1; rw [f.map_homTwist, ha, homTwist_one]
  homTwist_symm_mem' ha := by
    change f (homTwist.symm _) = 1; rw [f.map_homTwist_symm, ha, homTwist_symm_one]

@[simp, grind =] theorem mem_ker {f : HomGroupHom G H} {x : G} : x ∈ f.ker ↔ f x = 1 := Iff.rfl

/-- The kernel of any Hom-group homomorphism is normal. -/
@[expose] instance ker_isNormal (f : HomGroupHom G H) : f.ker.IsNormal := by
  rw [HomSubgroup.isNormal_iff]
  intro g h hh
  rw [mem_ker, f.map_mul, f.map_mul, hh, hom_mul_one, f.map_homTwist, f.map_inv,
    ← homTwist_inv, hom_mul_inv]

/-- Range of a Hom-group homomorphism `f : HomGroupHom G H`. -/
@[expose] def range (f : HomGroupHom G H) : HomSubgroup H where
  carrier := Set.range f
  one_mem' := ⟨1, f.map_one⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, f.map_mul a b⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, f.map_inv a⟩
  homTwist_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨homTwist a, f.map_homTwist a⟩
  homTwist_symm_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨homTwist.symm a, f.map_homTwist_symm a⟩

@[simp, grind =] theorem mem_range {f : HomGroupHom G H} {y : H} :
    y ∈ f.range ↔ ∃ x : G, f x = y := Iff.rfl

theorem injective_iff_ker_eq_bot (f : HomGroupHom G H) :
    Function.Injective f ↔ f.ker = ⊥ := by
  constructor
  · intro hinj
    ext x
    rw [mem_ker, HomSubgroup.mem_bot]
    exact ⟨fun hx ↦ hinj (hx.trans f.map_one.symm), fun hx ↦ hx ▸ f.map_one⟩
  · intro hker a b hab
    have hmem : a⁻¹ * b ∈ f.ker := by
      rw [mem_ker, f.map_mul, f.map_inv, hab, hom_inv_mul]
    rw [hker, HomSubgroup.mem_bot] at hmem
    have hinv : a⁻¹ = b⁻¹ := HomGroup.eq_inv_of_inv_mul_eq_one hmem
    exact (hom_inv_inv a).symm.trans ((congrArg Inv.inv hinv).trans (hom_inv_inv b))

theorem surjective_iff_range_eq_top (f : HomGroupHom G H) :
    Function.Surjective f ↔ f.range = ⊤ :=
  ⟨fun hsurj ↦ HomSubgroup.ext fun y ↦ iff_of_true (hsurj y) trivial,
   fun hrange y ↦ by rw [← mem_range, hrange]; trivial⟩

theorem bijective_iff_ker_and_range (f : HomGroupHom G H) :
    Function.Bijective f ↔ f.ker = ⊥ ∧ f.range = ⊤ :=
  and_congr f.injective_iff_ker_eq_bot f.surjective_iff_range_eq_top

end Basic

end HomGroupHom

namespace HomSubgroup

/-- Canonical inclusion `N →ₕ G` of a `HomSubgroup`. -/
abbrev subtype {G : Type*} [HomGroup G] (N : HomSubgroup G) : HomGroupHom N G :=
  HomGroupHom.subtype N

section MapComap

variable {G : Type*} {H : Type*} [HomGroup G] [HomGroup H]

/-- Image of a `HomSubgroup K` along a Hom-group homomorphism `f : HomGroupHom G H`. -/
@[expose] def map (f : HomGroupHom G H) (K : HomSubgroup G) : HomSubgroup H where
  carrier := f '' (K : Set G)
  one_mem' := ⟨1, K.one_mem, f.map_one⟩
  mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, K.mul_mem ha hb, f.map_mul a b⟩
  inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, K.inv_mem ha, f.map_inv a⟩
  homTwist_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨homTwist a, K.homTwist_mem ha, f.map_homTwist a⟩
  homTwist_symm_mem' := by
    rintro _ ⟨a, ha, rfl⟩; exact ⟨homTwist.symm a, K.homTwist_symm_mem ha, f.map_homTwist_symm a⟩

@[simp, grind =] theorem mem_map {f : HomGroupHom G H} {K : HomSubgroup G} {y : H} :
    y ∈ K.map f ↔ ∃ x ∈ K, f x = y := Iff.rfl

/-- Preimage of a `HomSubgroup L` along a Hom-group homomorphism `f : HomGroupHom G H`. -/
@[expose] def comap (f : HomGroupHom G H) (L : HomSubgroup H) : HomSubgroup G where
  carrier := f ⁻¹' (L : Set H)
  one_mem' := by change f 1 ∈ L; rw [f.map_one]; exact L.one_mem
  mul_mem' ha hb := by change f (_ * _) ∈ L; rw [f.map_mul]; exact L.mul_mem ha hb
  inv_mem' ha := by change f _⁻¹ ∈ L; rw [f.map_inv]; exact L.inv_mem ha
  homTwist_mem' ha := by change f (homTwist _) ∈ L; rw [f.map_homTwist]; exact L.homTwist_mem ha
  homTwist_symm_mem' ha := by
    change f (homTwist.symm _) ∈ L; rw [f.map_homTwist_symm]; exact L.homTwist_symm_mem ha

@[simp, grind =] theorem mem_comap {f : HomGroupHom G H} {L : HomSubgroup H} {x : G} :
    x ∈ L.comap f ↔ f x ∈ L := Iff.rfl

/-- Preimage of a normal `HomSubgroup` under a Hom-group homomorphism is normal. -/
@[expose] instance comap_isNormal (f : HomGroupHom G H) (L : HomSubgroup H) [hL : L.IsNormal] :
    (L.comap f).IsNormal := by
  rw [isNormal_iff]
  intro g h hh
  rw [mem_comap, f.map_mul, f.map_mul, f.map_homTwist, f.map_inv]
  exact hL.conj_mem' (f g) (f h) hh

end MapComap

end HomSubgroup

/-! ### 6. Hom-Group Isomorphisms and Fundamental Homomorphism Theorem -/

/-- A *Hom-group isomorphism* `e : HomGroupEquiv G H` is a bijection `G ≃ H` that is also a
`HomGroupHom G H`. -/
structure HomGroupEquiv (G : Type*) (H : Type*) [HomGroup G] [HomGroup H]
    extends G ≃ H, HomGroupHom G H

attribute [inherit_doc HomGroupHom] HomGroupEquiv.toHomGroupHom

/-- Scoped infix notation for Hom-group isomorphisms `G ≃ₕ H`. -/
scoped[PaperLib.HomGroup] infixl:25 " ≃ₕ " => HomGroupEquiv

namespace HomGroupEquiv

section Basic

variable {G : Type*} {H : Type*} {K : Type*} [HomGroup G] [HomGroup H] [HomGroup K]

instance instEquivLike : EquivLike (HomGroupEquiv G H) G H where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁ with | mk e₁ _ _ => cases e₂ with | mk e₂ _ _ => cases e₁; cases e₂; congr

@[ext]
theorem ext {e₁ e₂ : HomGroupEquiv G H} (h : ∀ x : G, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_mul (e : HomGroupEquiv G H) (x y : G) :
    e (x * y) = e x * e y := e.map_mul' x y

@[simp, grind =] theorem map_homTwist (e : HomGroupEquiv G H) (x : G) :
    e (homTwist x) = homTwist (e x) := e.map_homTwist' x

@[simp, grind =] theorem map_one (e : HomGroupEquiv G H) : e 1 = 1 := e.toHomGroupHom.map_one

@[simp, grind =] theorem map_inv (e : HomGroupEquiv G H) (x : G) :
    e x⁻¹ = (e x)⁻¹ := e.toHomGroupHom.map_inv x

@[simp, grind =] theorem map_homTwist_symm (e : HomGroupEquiv G H) (x : G) :
    e (homTwist.symm x) = homTwist.symm (e x) := e.toHomGroupHom.map_homTwist_symm x

@[simp] theorem symm_apply_apply (e : HomGroupEquiv G H) (x : G) : e.symm (e x) = x := e.left_inv x

@[simp] theorem apply_symm_apply (e : HomGroupEquiv G H) (y : H) : e (e.symm y) = y := e.right_inv y

/-- Inverse of a Hom-group isomorphism. -/
@[expose] def symm (e : HomGroupEquiv G H) : HomGroupEquiv H G where
  toEquiv := e.toEquiv.symm
  map_mul' y₁ y₂ := by
    apply e.toEquiv.injective
    change e (e.toEquiv.symm (y₁ * y₂)) = e (e.toEquiv.symm y₁ * e.toEquiv.symm y₂)
    rw [e.map_mul]
    exact (e.toEquiv.apply_symm_apply (y₁ * y₂)).trans
      (congrArg₂ (· * ·) (e.toEquiv.apply_symm_apply y₁).symm (e.toEquiv.apply_symm_apply y₂).symm)
  map_homTwist' y := by
    apply e.toEquiv.injective
    change e (e.toEquiv.symm (homTwist y)) = e (homTwist (e.toEquiv.symm y))
    rw [e.map_homTwist]
    exact (e.toEquiv.apply_symm_apply (homTwist y)).trans
      (congrArg homTwist (e.toEquiv.apply_symm_apply y).symm)

/-- Composition of Hom-group isomorphisms. -/
@[expose] def trans (e₁ : HomGroupEquiv G H) (e₂ : HomGroupEquiv H K) : HomGroupEquiv G K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_mul' x y := by change e₂ (e₁ (x * y)) = e₂ (e₁ x) * e₂ (e₁ y); rw [e₁.map_mul, e₂.map_mul]
  map_homTwist' x := by
    change e₂ (e₁ (homTwist x)) = homTwist (e₂ (e₁ x)); rw [e₁.map_homTwist, e₂.map_homTwist]

@[simp] theorem trans_apply (e₁ : HomGroupEquiv G H) (e₂ : HomGroupEquiv H K) (x : G) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Promote a bijective `HomGroupHom` to a `HomGroupEquiv`. -/
@[expose] noncomputable def ofBijective (f : HomGroupHom G H) (hf : Function.Bijective f) :
    HomGroupEquiv G H where
  toEquiv := Equiv.ofBijective f hf
  map_mul' := f.map_mul
  map_homTwist' := f.map_homTwist

@[simp] theorem ofBijective_apply (f : HomGroupHom G H) (hf : Function.Bijective f) (x : G) :
    ofBijective f hf x = f x := rfl

/-- Canonical isomorphism `HomQuotient H ≃ₕ HomQuotient K` induced by an equality `H = K` of
normal `HomSubgroup`s. -/
@[expose] def congrOfEq {H K : HomSubgroup G} [H.IsNormal] [K.IsNormal] (hHK : H = K) :
    HomGroupEquiv (HomQuotient H) (HomQuotient K) where
  toFun q := Quotient.liftOn' q.toQuotient (fun x ↦ HomQuotient.ofQuotient (Quotient.mk'' x))
    fun _ _ hx ↦ HomQuotient.ext <| Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
      have hx' : _ ∈ H.untwistSubgroup := QuotientGroup.leftRel_apply.mp hx
      rwa [← hHK]
  invFun q := Quotient.liftOn' q.toQuotient (fun x ↦ HomQuotient.ofQuotient (Quotient.mk'' x))
    fun _ _ hx ↦ HomQuotient.ext <| Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
      have hx' : _ ∈ K.untwistSubgroup := QuotientGroup.leftRel_apply.mp hx
      rwa [hHK]
  left_inv := fun ⟨q⟩ ↦ Quotient.inductionOn' q fun _ ↦ rfl
  right_inv := fun ⟨q⟩ ↦ Quotient.inductionOn' q fun _ ↦ rfl
  map_mul' := fun ⟨q₁⟩ ⟨q₂⟩ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl
  map_homTwist' := fun ⟨q⟩ ↦ Quotient.inductionOn' q fun _ ↦ rfl

end Basic

end HomGroupEquiv

namespace HomGroupHom

section FirstIso

variable {G : Type*} {H : Type*} [HomGroup G] [HomGroup H]

/-- Canonical homomorphism `HomQuotient f.ker →ₕ f.range` induced by `f : HomGroupHom G H`. -/
@[expose] def rangeLift (f : HomGroupHom G H) : HomGroupHom (HomQuotient f.ker) f.range where
  toFun q := Quotient.liftOn' q.toQuotient
    (fun x : Untwist G ↦ (⟨f x.toUntwist, ⟨x.toUntwist, rfl⟩⟩ : f.range))
    fun x₁ x₂ hx ↦ by
      have hmem : homTwist.symm (x₁.toUntwist⁻¹ * x₂.toUntwist) ∈ f.ker :=
        QuotientGroup.leftRel_apply.mp hx
      rw [mem_ker, f.map_homTwist_symm, f.map_mul, f.map_inv] at hmem
      have h1 : (f x₁.toUntwist)⁻¹ * f x₂.toUntwist = 1 :=
        homTwist.symm.injective (hmem.trans homTwist_symm_one.symm)
      have hinv : (f x₁.toUntwist)⁻¹ = (f x₂.toUntwist)⁻¹ :=
        HomGroup.eq_inv_of_inv_mul_eq_one h1
      exact Subtype.ext ((hom_inv_inv _).symm.trans ((congrArg Inv.inv hinv).trans (hom_inv_inv _)))
  map_mul' := fun ⟨q₁⟩ ⟨q₂⟩ ↦ Quotient.inductionOn₂' q₁ q₂ fun x y ↦
    Subtype.ext (f.map_mul x.toUntwist y.toUntwist)
  map_homTwist' := fun ⟨q⟩ ↦ Quotient.inductionOn' q fun x ↦
    Subtype.ext (f.map_homTwist x.toUntwist)

@[simp] theorem rangeLift_mk (f : HomGroupHom G H) (g : G) :
    f.rangeLift (HomQuotient.mk g) = ⟨f g, ⟨g, rfl⟩⟩ := rfl

/-- **Fundamental Homomorphism Theorem**: for any `f : HomGroupHom G H`, `HomQuotient f.ker` is
canonically isomorphic to `f.range`. -/
@[expose] noncomputable def quotientKerEquivRange (f : HomGroupHom G H) :
    HomGroupEquiv (HomQuotient f.ker) f.range :=
  HomGroupEquiv.ofBijective f.rangeLift
    ⟨fun q₁ q₂ hab ↦ by
      obtain ⟨a, rfl⟩ := HomQuotient.mk_surjective q₁
      obtain ⟨b, rfl⟩ := HomQuotient.mk_surjective q₂
      have hfab : f a = f b := congrArg Subtype.val hab
      rw [HomQuotient.mk_eq_mk_iff, mem_ker, f.map_mul, f.map_inv, hfab, hom_inv_mul],
     by rintro ⟨_, g, rfl⟩; exact ⟨HomQuotient.mk g, rfl⟩⟩

@[simp] theorem quotientKerEquivRange_apply_mk (f : HomGroupHom G H) (g : G) :
    f.quotientKerEquivRange (HomQuotient.mk g) = ⟨f g, ⟨g, rfl⟩⟩ := rfl

/-- **Fundamental Homomorphism Theorem (surjective form)**: if `f : HomGroupHom G H` is
surjective, then `HomQuotient f.ker` is canonically isomorphic to `H`. -/
@[expose] noncomputable def quotientKerEquivOfSurjective (f : HomGroupHom G H)
    (hf : Function.Surjective f) : HomGroupEquiv (HomQuotient f.ker) H :=
  f.quotientKerEquivRange.trans
    (HomGroupEquiv.ofBijective (subtype f.range)
      ⟨Subtype.val_injective, fun y ↦ let ⟨g, hg⟩ := hf y; ⟨⟨y, g, hg⟩, rfl⟩⟩)

@[simp] theorem quotientKerEquivOfSurjective_apply_mk (f : HomGroupHom G H)
    (hf : Function.Surjective f) (g : G) :
    f.quotientKerEquivOfSurjective hf (HomQuotient.mk g) = f g := rfl

end FirstIso

end HomGroupHom

/-! ### 7. Product Subgroups, Isomorphism Theorems, and Internal Direct Products -/

namespace HomSubgroup

section IsomorphismTheorems

variable {G : Type*} [HomGroup G]

/-- Commutativity of setwise products `HK = KH` when `H` is a normal `HomSubgroup`. -/
theorem mul_set_comm (H K : HomSubgroup G) [hN : H.IsNormal] :
    {x : G | ∃ h ∈ H, ∃ k ∈ K, x = h * k} = {x : G | ∃ k ∈ K, ∃ h ∈ H, x = k * h} := by
  have hcoset : ∀ g : G, (fun h ↦ g * h) '' (H : Set G) = (fun h ↦ h * g) '' (H : Set G) :=
    (H.isNormal_tfae.out 1 2).mpr hN.conj_mem'
  ext x
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    have hmem : h * k ∈ (fun h' ↦ k * h') '' (H : Set G) := by
      rw [hcoset k]; exact ⟨h, hh, rfl⟩
    obtain ⟨h', hh', hh'_eq⟩ := hmem
    exact ⟨k, hk, h', hh', hh'_eq.symm⟩
  · rintro ⟨k, hk, h, hh, rfl⟩
    have hmem : k * h ∈ (fun h' ↦ h' * k) '' (H : Set G) := by
      rw [← hcoset k]; exact ⟨h, hh, rfl⟩
    obtain ⟨h', hh', hh'_eq⟩ := hmem
    exact ⟨h', hh', k, hk, hh'_eq.symm⟩

/-- Four-factor middle swap in a Hom-group when `b * c = b' * c'`. -/
theorem four_mul_swap {a b c d b' c' : G}
    (hswap : b * c = b' * c') : (a * b) * (c * d) = (a * b') * (c' * d) := by
  have h1 : (Untwist.ofUntwist a * Untwist.ofUntwist b) *
      (Untwist.ofUntwist c * Untwist.ofUntwist d) =
      (Untwist.ofUntwist a * Untwist.ofUntwist b') *
        (Untwist.ofUntwist c' * Untwist.ofUntwist d) := by
    have hbc : Untwist.ofUntwist b * Untwist.ofUntwist c =
        Untwist.ofUntwist b' * Untwist.ofUntwist c' :=
      Untwist.ext (congrArg homTwist.symm hswap)
    rw [mul_assoc (Untwist.ofUntwist a), ← mul_assoc (Untwist.ofUntwist b), hbc,
      mul_assoc, mul_assoc]
  have h2 := congrArg (fun u : Untwist G ↦ homTwist (homTwist u.toUntwist)) h1
  simpa only [Untwist.toUntwist_mul, HomSemigroup.homTwist_symm_mul, map_mul,
    MulEquiv.apply_symm_apply] using h2

/-- Product `HomSubgroup` `HK` of two `HomSubgroup`s `H` and `K` when `H` is normal. -/
@[expose] def mulSubgroup (H K : HomSubgroup G) [hN : H.IsNormal] : HomSubgroup G where
  carrier := {x : G | ∃ h ∈ H, ∃ k ∈ K, x = h * k}
  one_mem' := ⟨1, H.one_mem, 1, K.one_mem, by rw [hom_mul_one, homTwist_one]⟩
  mul_mem' := by
    rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
    have hswap : k₁ * h₂ ∈ {x : G | ∃ h ∈ H, ∃ k ∈ K, x = h * k} := by
      rw [mul_set_comm H K]; exact ⟨k₁, hk₁, h₂, hh₂, rfl⟩
    obtain ⟨h₃, hh₃, k₃, hk₃, h3_eq⟩ := hswap
    exact ⟨h₁ * h₃, H.mul_mem hh₁ hh₃, k₃ * k₂, K.mul_mem hk₃ hk₂, four_mul_swap h3_eq⟩
  inv_mem' := by
    rintro _ ⟨h, hh, k, hk, rfl⟩
    rw [hom_mul_inv_rev, mul_set_comm H K]
    exact ⟨k⁻¹, K.inv_mem hk, h⁻¹, H.inv_mem hh, rfl⟩
  homTwist_mem' := by
    rintro _ ⟨h, hh, k, hk, rfl⟩
    exact ⟨homTwist h, H.homTwist_mem hh, homTwist k, K.homTwist_mem hk, map_mul homTwist h k⟩
  homTwist_symm_mem' := by
    rintro _ ⟨h, hh, k, hk, rfl⟩
    exact ⟨homTwist.symm h, H.homTwist_symm_mem hh, homTwist.symm k, K.homTwist_symm_mem hk,
      HomSemigroup.homTwist_symm_mul h k⟩

theorem mem_mulSubgroup_of_mem_left {H K : HomSubgroup G} [H.IsNormal] {h : G} (hh : h ∈ H) :
    h ∈ H.mulSubgroup K :=
  ⟨homTwist.symm h, H.homTwist_symm_mem hh, 1, K.one_mem, by
    rw [hom_mul_one, MulEquiv.apply_symm_apply]⟩

theorem mem_mulSubgroup_of_mem_right {H K : HomSubgroup G} [H.IsNormal] {k : G} (hk : k ∈ K) :
    k ∈ H.mulSubgroup K :=
  ⟨1, H.one_mem, homTwist.symm k, K.homTwist_symm_mem hk, by
    rw [hom_one_mul, MulEquiv.apply_symm_apply]⟩

/-- For a normal `HomSubgroup H`, the product subgroup `H.mulSubgroup K` equals `H ⊔ K`. -/
theorem mulSubgroup_eq_sup (H K : HomSubgroup G) [H.IsNormal] :
    H.mulSubgroup K = H ⊔ K :=
  le_antisymm
    (by
      rintro _ ⟨h, hh, k, hk, rfl⟩
      have hH : H ≤ H ⊔ K := le_sup_left
      have hK : K ≤ H ⊔ K := le_sup_right
      exact (H ⊔ K).mul_mem (hH hh) (hK hk))
    (sup_le
      (fun _ hh ↦ mem_mulSubgroup_of_mem_left hh)
      (fun _ hk ↦ mem_mulSubgroup_of_mem_right hk))

/-- When `H` is normal in `G`, `H ⊓ K` viewed inside `K` is normal in `K`. -/
@[expose] instance infNormalLeft (H K : HomSubgroup G) [hN : H.IsNormal] :
    ((H ⊓ K).comap K.subtype).IsNormal := by
  rw [isNormal_iff]
  intro k x hx
  refine ⟨?_, ((k * x) * homTwist k⁻¹).2⟩
  change ((k * x) * homTwist k⁻¹).1 ∈ H
  simp only [HomSubgroup.coe_mul, HomSubgroup.coe_inv, HomSubgroup.coe_homTwist]
  exact hN.conj_mem' k.1 x.1 hx.1

/-- When `H` is normal in `G`, `H` viewed inside `H.mulSubgroup K` is normal in
`H.mulSubgroup K`. -/
@[expose] instance normalMulSubgroup (H K : HomSubgroup G) [hN : H.IsNormal] :
    (H.comap (H.mulSubgroup K).subtype).IsNormal := by
  rw [isNormal_iff]
  intro x h hh
  change ((x * h) * homTwist x⁻¹).1 ∈ H
  simp only [HomSubgroup.coe_mul, HomSubgroup.coe_inv, HomSubgroup.coe_homTwist]
  exact hN.conj_mem' x.1 h.1 hh

/-- **First Isomorphism Theorem (Diamond Theorem)**: for `H` normal in `G`,
`HomQuotient ((H ⊓ K).comap K.subtype)` is canonically isomorphic to
`HomQuotient (H.comap (H.mulSubgroup K).subtype)`. -/
@[expose] noncomputable def quotientInfEquivQuotientMul (H K : HomSubgroup G) [hN : H.IsNormal] :
    HomGroupEquiv
      (HomQuotient ((H ⊓ K).comap K.subtype))
      (HomQuotient (H.comap (H.mulSubgroup K).subtype)) := by
  let L := H.comap (H.mulSubgroup K).subtype
  let φ : HomGroupHom K (HomQuotient L) :=
    { toFun := fun k ↦ HomQuotient.mk (H := L) ⟨k.1, mem_mulSubgroup_of_mem_right k.2⟩
      map_mul' := fun _ _ ↦ rfl
      map_homTwist' := fun x ↦ by
        have hx : (⟨(homTwist x).1, mem_mulSubgroup_of_mem_right (homTwist x).2⟩ :
            H.mulSubgroup K) = homTwist ⟨x.1, mem_mulSubgroup_of_mem_right x.2⟩ :=
          Subtype.ext ((HomSubgroup.coe_homTwist K x).trans
            (HomSubgroup.coe_homTwist (H.mulSubgroup K)
              ⟨x.1, mem_mulSubgroup_of_mem_right x.2⟩).symm)
        rw [hx]
        exact (HomQuotient.homTwist_mk (H := L) ⟨x.1, mem_mulSubgroup_of_mem_right x.2⟩).symm }
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := HomQuotient.mk_surjective q
    obtain ⟨h, hh, k, hk, hx⟩ := x.2
    refine ⟨⟨homTwist k, K.homTwist_mem hk⟩, ?_⟩
    change HomQuotient.mk (H := L) ⟨homTwist k, mem_mulSubgroup_of_mem_right (K.homTwist_mem hk)⟩ =
      HomQuotient.mk (H := L) x
    rw [HomQuotient.mk_eq_mk_iff, mem_comap]
    change (homTwist k)⁻¹ * x.1 ∈ H
    rw [hx]
    have hconj := hN.conj_mem' k⁻¹ h hh
    rwa [hom_inv_inv, ← hom_mul_assoc, ← homTwist_inv] at hconj
  have hker : φ.ker = (H ⊓ K).comap K.subtype := by
    ext k
    change HomQuotient.mk (H := L) ⟨k.1, mem_mulSubgroup_of_mem_right k.2⟩ =
      HomQuotient.mk (H := L) 1 ↔ k.1 ∈ H ∧ k.1 ∈ K
    rw [HomQuotient.mk_eq_mk_iff, mem_comap]
    change k.1⁻¹ * 1 ∈ H ↔ k.1 ∈ H ∧ k.1 ∈ K
    rw [hom_mul_one, H.homTwist_mem_iff, H.inv_mem_iff]
    exact ⟨fun hkH ↦ ⟨hkH, k.2⟩, fun h ↦ h.1⟩
  exact (HomGroupEquiv.congrOfEq hker.symm).trans (φ.quotientKerEquivOfSurjective hsurj)

/-- Image of a normal `HomSubgroup K` in `HomQuotient H` is normal. -/
@[expose] instance map_quotientMk_isNormal (H K : HomSubgroup G) [H.IsNormal] [hK : K.IsNormal] :
    (K.map (HomGroupHom.quotientMk H)).IsNormal := by
  rw [isNormal_iff]
  intro q y hy
  obtain ⟨g, rfl⟩ := HomQuotient.mk_surjective q
  obtain ⟨k, hk, rfl⟩ := hy
  change (HomQuotient.mk (H := H) g * HomQuotient.mk k) * homTwist (HomQuotient.mk g)⁻¹ ∈
    K.map (HomGroupHom.quotientMk H)
  rw [← HomQuotient.mk_mul, ← HomQuotient.mk_inv, HomQuotient.homTwist_mk, ← HomQuotient.mk_mul]
  exact ⟨(g * k) * homTwist g⁻¹, hK.conj_mem' g k hk, rfl⟩

/-- **Second Isomorphism Theorem (Third Isomorphism Theorem)**: for normal `HomSubgroup`s `H ≤ K`
of `G`, `HomQuotient (K.map (HomGroupHom.quotientMk H))` is canonically isomorphic to
`HomQuotient K`. -/
@[expose] noncomputable def quotientQuotientEquivQuotient (H K : HomSubgroup G)
    [H.IsNormal] [K.IsNormal] (hHK : H ≤ K) :
    HomGroupEquiv (HomQuotient (K.map (HomGroupHom.quotientMk H))) (HomQuotient K) := by
  let ψ : HomGroupHom (HomQuotient H) (HomQuotient K) :=
    { toFun := fun q ↦ Quotient.liftOn' q.toQuotient
        (fun x : Untwist G ↦ HomQuotient.mk (H := K) x.toUntwist)
        fun x₁ x₂ hx ↦ HomQuotient.ext <| Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
          change x₁⁻¹ * x₂ ∈ K.untwistSubgroup
          exact hHK (QuotientGroup.leftRel_apply.mp hx)
      map_mul' := fun ⟨q₁⟩ ⟨q₂⟩ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl
      map_homTwist' := fun ⟨q⟩ ↦ Quotient.inductionOn' q fun _ ↦ rfl }
  have hsurj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨g, rfl⟩ := HomQuotient.mk_surjective q
    exact ⟨HomQuotient.mk g, rfl⟩
  have hker : ψ.ker = K.map (HomGroupHom.quotientMk H) := by
    ext q
    obtain ⟨g, rfl⟩ := HomQuotient.mk_surjective q
    change HomQuotient.mk (H := K) g = HomQuotient.mk (H := K) 1 ↔
      ∃ k ∈ K, HomQuotient.mk (H := H) k = HomQuotient.mk (H := H) g
    rw [HomQuotient.mk_eq_mk_iff, hom_mul_one, K.homTwist_mem_iff, K.inv_mem_iff]
    constructor
    · intro hgK; exact ⟨g, hgK, rfl⟩
    · rintro ⟨k, hkK, hkg⟩
      rw [HomQuotient.mk_eq_mk_iff] at hkg
      have hg : g = homTwist.symm (k * homTwist.symm (k⁻¹ * g)) := by
        have hu : Untwist.ofUntwist k * ((Untwist.ofUntwist k)⁻¹ * Untwist.ofUntwist g) =
            Untwist.ofUntwist g := mul_inv_cancel_left _ _
        exact congrArg Untwist.toUntwist hu.symm
      rw [hg, K.homTwist_symm_mem_iff]
      exact K.mul_mem hkK (K.homTwist_symm_mem (hHK hkg))
  exact (HomGroupEquiv.congrOfEq hker.symm).trans (ψ.quotientKerEquivOfSurjective hsurj)

end IsomorphismTheorems

end HomSubgroup

namespace HomGroupEquiv

section InternalProd

variable {G : Type*} [HomGroup G]

/-- Elements of disjoint normal `HomSubgroup`s commute with each other. -/
theorem internalProd_comm (H K : HomSubgroup G) [H.IsNormal] [K.IsNormal]
    (hdisj : H ⊓ K = ⊥) (h : H) (k : K) : h.1 * k.1 = k.1 * h.1 := by
  let x : Untwist G := Untwist.ofUntwist h.1
  let y : Untwist G := Untwist.ofUntwist k.1
  have hxH : x ∈ H.untwistSubgroup := h.2
  have hyK : y ∈ K.untwistSubgroup := k.2
  have hmemH : x * y * x⁻¹ * y⁻¹ ∈ H.untwistSubgroup := by
    have h1 : y * x⁻¹ * y⁻¹ ∈ H.untwistSubgroup :=
      (HomSubgroup.instUntwistSubgroupNormal H).conj_mem x⁻¹ (H.untwistSubgroup.inv_mem hxH) y
    have h2 := H.untwistSubgroup.mul_mem hxH h1
    rwa [← mul_assoc, ← mul_assoc] at h2
  have hmemK : x * y * x⁻¹ * y⁻¹ ∈ K.untwistSubgroup := by
    have h1 : x * y * x⁻¹ ∈ K.untwistSubgroup :=
      (HomSubgroup.instUntwistSubgroupNormal K).conj_mem y hyK x
    exact K.untwistSubgroup.mul_mem h1 (K.untwistSubgroup.inv_mem hyK)
  have hmem : x * y * x⁻¹ * y⁻¹ ∈ (H ⊓ K).untwistSubgroup := ⟨hmemH, hmemK⟩
  rw [hdisj, HomSubgroup.untwistSubgroup_bot, Subgroup.mem_bot] at hmem
  have hxy : x * y = y * x := by
    rw [← one_mul (y * x), ← hmem, mul_assoc (x * y * x⁻¹), ← mul_assoc y⁻¹ y x,
      inv_mul_cancel, one_mul, mul_assoc, inv_mul_cancel, mul_one]
  have h2 := congrArg (fun u : Untwist G ↦ homTwist u.toUntwist) hxy
  simpa only [Untwist.toUntwist_mul, ← HomSemigroup.homTwist_symm_mul,
    MulEquiv.apply_symm_apply] using h2

/-- **Internal Direct Product Recognition**: if `H` and `K` are normal `HomSubgroup`s of `G` with
`H ⊓ K = ⊥` and `H ⊔ K = ⊤`, then `(h, k) ↦ h.1 * k.1` defines a `HomGroupEquiv (H × K) G`. -/
@[expose] noncomputable def ofInternalProd (H K : HomSubgroup G) [H.IsNormal] [K.IsNormal]
    (hdisj : H ⊓ K = ⊥) (hsup : H ⊔ K = ⊤) : HomGroupEquiv (H × K) G where
  toEquiv := Equiv.ofBijective (fun p : H × K ↦ p.1.1 * p.2.1)
    ⟨by
      rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
      have hu : Untwist.ofUntwist h₁.1 * Untwist.ofUntwist k₁.1 =
          Untwist.ofUntwist h₂.1 * Untwist.ofUntwist k₂.1 :=
        Untwist.ext (congrArg homTwist.symm heq)
      have hrel : (Untwist.ofUntwist h₂.1)⁻¹ * Untwist.ofUntwist h₁.1 =
          Untwist.ofUntwist k₂.1 * (Untwist.ofUntwist k₁.1)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq,
          mul_assoc (Untwist.ofUntwist h₂.1)⁻¹ (Untwist.ofUntwist h₁.1) (Untwist.ofUntwist k₁.1),
          hu, inv_mul_cancel_left]
      have hmem : (Untwist.ofUntwist h₂.1)⁻¹ * Untwist.ofUntwist h₁.1 ∈
          (H ⊓ K).untwistSubgroup := by
        refine ⟨H.untwistSubgroup.mul_mem (H.untwistSubgroup.inv_mem h₂.2) h₁.2, ?_⟩
        rw [hrel]
        exact K.untwistSubgroup.mul_mem k₂.2 (K.untwistSubgroup.inv_mem k₁.2)
      rw [hdisj, HomSubgroup.untwistSubgroup_bot, Subgroup.mem_bot, inv_mul_eq_one] at hmem
      have hk : Untwist.ofUntwist k₁.1 = Untwist.ofUntwist k₂.1 := by
        rw [hmem] at hu; exact mul_left_cancel hu
      exact Prod.ext (Subtype.ext (congrArg Untwist.toUntwist hmem.symm))
        (Subtype.ext (congrArg Untwist.toUntwist hk)),
     fun g ↦ by
      have hg : g ∈ H.mulSubgroup K := by rw [HomSubgroup.mulSubgroup_eq_sup, hsup]; trivial
      obtain ⟨h, hh, k, hk, rfl⟩ := hg
      exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩⟩
  map_mul' p q := HomSubgroup.four_mul_swap (internalProd_comm H K hdisj q.1 p.2)
  map_homTwist' p := by
    change ((homTwist p.1 : H) : G) * ((homTwist p.2 : K) : G) = homTwist (p.1.1 * p.2.1)
    rw [HomSubgroup.coe_homTwist, HomSubgroup.coe_homTwist, ← homTwist.map_mul]

@[simp]
theorem ofInternalProd_apply (H K : HomSubgroup G) [H.IsNormal] [K.IsNormal]
    (hdisj : H ⊓ K = ⊥) (hsup : H ⊔ K = ⊤) (p : H × K) :
    ofInternalProd H K hdisj hsup p = p.1.1 * p.2.1 := rfl

end InternalProd

end HomGroupEquiv

end PaperLib
