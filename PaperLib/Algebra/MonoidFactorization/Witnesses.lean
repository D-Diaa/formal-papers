module

public import PaperLib.Algebra.MonoidFactorization.Hierarchy
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating Witnesses for the Factorization Hierarchy

This module constructs concrete `[Nontrivial]` pointed additive submonoids separating every strict
arrow in the six-property factorization hierarchy
`UF → HF → BF → ACCP → Atomic` and `UF → FF → BF`:

1. `AddCommMonoid.hfNotUfSubmonoid = ⟨(1, 0), (1, 1), (1, 2)⟩ ⊆ ℕ × ℕ`: half-factorial (and
   finite-factorization) but not unique factorization.
2. `AddCommMonoid.hfNotFfSubmonoid = {(n, k) : ℕ × ℤ | n = 0 → k = 0}`: half-factorial but not
   finite-factorization.
3. `AddCommMonoid.ffNotHfSubmonoid = ⟨2, 3⟩ ⊆ ℕ`: finite-factorization but not half-factorial.
4. `AddCommMonoid.accpNotBfSubmonoid = ⟨1 / p : p prime⟩ ⊆ ℚ`: satisfies ACCP but not bounded
   factorization.
5. `AddCommMonoid.atomicNotAccpSubmonoid = ⟨(2 / 3) ^ n : n ∈ ℕ⟩ ⊆ ℚ`: atomic but does not
   satisfy ACCP.

## Main declarations

- `AddCommMonoid.hfNotUfSubmonoid`, `AddCommMonoid.isHalfFactorialAddMonoid_hfNotUfSubmonoid`,
  `AddCommMonoid.not_isUniqueFactorizationAddMonoid_hfNotUfSubmonoid`.
- `AddCommMonoid.hfNotFfSubmonoid`, `AddCommMonoid.isHalfFactorialAddMonoid_hfNotFfSubmonoid`,
  `AddCommMonoid.not_isFiniteFactorizationAddMonoid_hfNotFfSubmonoid`.
- `AddCommMonoid.ffNotHfSubmonoid`,
  `AddCommMonoid.isFiniteFactorizationAddMonoid_ffNotHfSubmonoid`,
  `AddCommMonoid.not_isHalfFactorialAddMonoid_ffNotHfSubmonoid`.
- `AddCommMonoid.accpNotBfSubmonoid`, `AddCommMonoid.isACCPAddMonoid_accpNotBfSubmonoid`,
  `AddCommMonoid.not_isBoundedFactorizationAddMonoid_accpNotBfSubmonoid`.
- `AddCommMonoid.atomicNotAccpSubmonoid`,
  `AddCommMonoid.isAtomicAddMonoid_atomicNotAccpSubmonoid`,
  `AddCommMonoid.not_isACCPAddMonoid_atomicNotAccpSubmonoid`.
-/

@[expose] public section

open Function PaperLib
open _root_.PaperLib.AddCommMonoid

namespace AddCommMonoid

private lemma addIrreducible_mem_of_closure {G : Type*} [AddCommMonoid G] {S : Set G}
    (hunits : Subsingleton (AddUnits (AddSubmonoid.closure S)))
    {a : AddSubmonoid.closure S} (ha : AddIrreducible a) : (a : G) ∈ S := by
  let _ := hunits
  have hmem : ∀ (x : G) (hx : x ∈ AddSubmonoid.closure S),
      AddIrreducible (⟨x, hx⟩ : AddSubmonoid.closure S) → x ∈ S := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem s hs => intro _; exact hs
    | zero => intro h0; exact absurd h0 not_addIrreducible_zero
    | add u v hu hv ihu ihv =>
      intro huv
      have hdec : (⟨u + v, AddSubmonoid.add_mem _ hu hv⟩ : AddSubmonoid.closure S) =
          ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
      rcases (addIrreducible_iff_of_subsingleton_addUnits.mp huv).2 ⟨u, hu⟩ ⟨v, hv⟩ hdec with
        hu0 | hv0
      · have hu' : u = 0 := congrArg Subtype.val hu0
        subst hu'
        simpa using ihv (by simpa using huv)
      · have hv' : v = 0 := congrArg Subtype.val hv0
        subst hv'
        simpa using ihu (by simpa using huv)
  exact hmem a.1 a.2 ha

private lemma isAtomicAddMonoid_closure {G : Type*} [AddCommMonoid G] {S : Set G}
    (hS : ∀ s : G, ∀ hs : s ∈ S, AddIrreducible (⟨s, AddSubmonoid.subset_closure hs⟩ :
      AddSubmonoid.closure S)) :
    IsAtomicAddMonoid (AddSubmonoid.closure S) where
  exists_factorization x _ := by
    have hmem : ∀ (y : G) (hy : y ∈ AddSubmonoid.closure S),
        (addFactorizationsOf (⟨y, hy⟩ : AddSubmonoid.closure S)).Nonempty := by
      intro y hy
      induction hy using AddSubmonoid.closure_induction with
      | mem s hs =>
        rw [PaperLib.AddIrreducible.addFactorizationsOf_eq (hS s hs)]
        exact Set.singleton_nonempty _
      | zero =>
        rw [show (⟨0, (AddSubmonoid.closure S).zero_mem⟩ : AddSubmonoid.closure S) = 0 from rfl,
          addFactorizationsOf_zero]
        exact Set.singleton_nonempty 0
      | add u v hu hv ihu ihv =>
        obtain ⟨zu, hzu⟩ := ihu
        obtain ⟨zv, hzv⟩ := ihv
        exact ⟨zu + zv, add_mem_addFactorizationsOf_add hzu hzv⟩
    exact hmem x.1 x.2

/-- Submonoid `⟨(1, 0), (1, 1), (1, 2)⟩ ⊆ ℕ × ℕ`, which is a nontrivial half-factorial and finite
factorization monoid that fails to be a unique factorization monoid. -/
def hfNotUfSubmonoid : AddSubmonoid (ℕ × ℕ) :=
  AddSubmonoid.closure ({(1, 0), (1, 1), (1, 2)} : Set (ℕ × ℕ))

/-- `hfNotUfSubmonoid` is nontrivial. -/
instance : Nontrivial hfNotUfSubmonoid :=
  ⟨⟨⟨(1, 0), AddSubmonoid.subset_closure (by simp)⟩, 0, by
    intro h
    have : (1 : ℕ) = 0 := congrArg (fun z : hfNotUfSubmonoid ↦ z.1.1) h
    omega⟩⟩

/-- `hfNotUfSubmonoid` has trivial additive units. -/
instance : Subsingleton (AddUnits hfNotUfSubmonoid) :=
  Subsingleton.addUnits_of_isAddUnit fun x hx ↦ by
    obtain ⟨y, hy⟩ := hx.exists_neg
    have hpair : x.1 + y.1 = (0, 0) := congrArg Subtype.val hy
    have h1 : x.1.1 + y.1.1 = 0 := congrArg Prod.fst hpair
    have h2 : x.1.2 + y.1.2 = 0 := congrArg Prod.snd hpair
    exact Subtype.ext (Prod.ext (show x.1.1 = 0 by omega) (show x.1.2 = 0 by omega))

private lemma hfNotUfSubmonoid_fst_eq_zero_iff (x : hfNotUfSubmonoid) :
    x.1.1 = 0 ↔ x = 0 := by
  have hle_all : ∀ p ∈ hfNotUfSubmonoid, p.2 ≤ 2 * p.1 := fun p hp ↦ by
    induction hp using AddSubmonoid.closure_induction with
    | mem q hq => rcases hq with rfl | rfl | rfl <;> decide
    | zero => decide
    | add u v _ _ ihu ihv =>
      change u.2 + v.2 ≤ 2 * (u.1 + v.1)
      omega
  have hle : x.1.2 ≤ 2 * x.1.1 := hle_all x.1 x.2
  constructor
  · intro h0
    apply Subtype.ext
    refine Prod.ext h0 ?_
    change x.1.2 = 0
    omega
  · rintro rfl; rfl

private lemma hfNotUfSubmonoid_atom {s : ℕ × ℕ}
    (hs : s ∈ ({(1, 0), (1, 1), (1, 2)} : Set (ℕ × ℕ)))
    (hmem : s ∈ hfNotUfSubmonoid) : AddIrreducible (⟨s, hmem⟩ : hfNotUfSubmonoid) := by
  have hfst : s.1 = 1 := by rcases hs with rfl | rfl | rfl <;> rfl
  rw [addIrreducible_iff_of_subsingleton_addUnits]
  refine ⟨fun h0 ↦ by
      have : s.1 = 0 := congrArg (fun z : hfNotUfSubmonoid ↦ z.1.1) h0
      omega, fun a b hab ↦ ?_⟩
  have hsum : 1 = a.1.1 + b.1.1 := by
    rw [← hfst]
    exact congrArg (fun z : hfNotUfSubmonoid ↦ z.1.1) hab
  rcases (by omega : a.1.1 = 0 ∨ b.1.1 = 0) with ha | hb
  · exact Or.inl ((hfNotUfSubmonoid_fst_eq_zero_iff a).mp ha)
  · exact Or.inr ((hfNotUfSubmonoid_fst_eq_zero_iff b).mp hb)

/-- `hfNotUfSubmonoid` is half-factorial (and hence bounded factorization). -/
theorem isHalfFactorialAddMonoid_hfNotUfSubmonoid :
    IsHalfFactorialAddMonoid hfNotUfSubmonoid := by
  let _ : IsAtomicAddMonoid hfNotUfSubmonoid :=
    isAtomicAddMonoid_closure fun s hs ↦ hfNotUfSubmonoid_atom hs (AddSubmonoid.subset_closure hs)
  rw [isHalfFactorialAddMonoid_iff_exists_addMonoidHom_nat]
  refine ⟨{ toFun := fun x ↦ x.1.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }, fun a ha ↦ ?_⟩
  change a.1.1 = 1
  rcases addIrreducible_mem_of_closure
      (inferInstance : Subsingleton (AddUnits hfNotUfSubmonoid)) ha with h | h | h
  · rw [h]
  · rw [h]
  · rw [Set.mem_singleton_iff.mp h]

/-- `hfNotUfSubmonoid` is not a unique factorization monoid, as
`(1, 0) + (1, 2) = (1, 1) + (1, 1)`. -/
theorem not_isUniqueFactorizationAddMonoid_hfNotUfSubmonoid :
    ¬ IsUniqueFactorizationAddMonoid hfNotUfSubmonoid := by
  intro huf
  let a₁ : hfNotUfSubmonoid := ⟨(1, 0), AddSubmonoid.subset_closure (by simp)⟩
  let a₂ : hfNotUfSubmonoid := ⟨(1, 1), AddSubmonoid.subset_closure (by simp)⟩
  let a₃ : hfNotUfSubmonoid := ⟨(1, 2), AddSubmonoid.subset_closure (by simp)⟩
  have ha₁ : AddIrreducible a₁ := hfNotUfSubmonoid_atom (by simp) _
  have ha₂ : AddIrreducible a₂ := hfNotUfSubmonoid_atom (by simp) _
  have ha₃ : AddIrreducible a₃ := hfNotUfSubmonoid_atom (by simp) _
  let x : hfNotUfSubmonoid := ⟨(2, 2), by
    change (1, 0) + (1, 2) ∈ hfNotUfSubmonoid
    exact AddSubmonoid.add_mem _ a₁.2 a₃.2⟩
  let r₁ : {b : _root_.AddCommMonoid.ReducedAddMonoid hfNotUfSubmonoid // AddIrreducible b} :=
    ⟨_root_.AddCommMonoid.toReduced a₁, addIrreducible_toReduced_iff.mpr ha₁⟩
  let r₂ : {b : _root_.AddCommMonoid.ReducedAddMonoid hfNotUfSubmonoid // AddIrreducible b} :=
    ⟨_root_.AddCommMonoid.toReduced a₂, addIrreducible_toReduced_iff.mpr ha₂⟩
  let r₃ : {b : _root_.AddCommMonoid.ReducedAddMonoid hfNotUfSubmonoid // AddIrreducible b} :=
    ⟨_root_.AddCommMonoid.toReduced a₃, addIrreducible_toReduced_iff.mpr ha₃⟩
  let z₁ : AddFactorization hfNotUfSubmonoid := Finsupp.single r₁ 1 + Finsupp.single r₃ 1
  let z₂ : AddFactorization hfNotUfSubmonoid := Finsupp.single r₂ 1 + Finsupp.single r₂ 1
  have hz₁ : z₁ ∈ addFactorizationsOf x := by
    rw [show x = a₁ + a₃ from Subtype.ext rfl]
    exact add_mem_addFactorizationsOf_add
      (by rw [PaperLib.AddIrreducible.addFactorizationsOf_eq ha₁]; exact Set.mem_singleton _)
      (by rw [PaperLib.AddIrreducible.addFactorizationsOf_eq ha₃]; exact Set.mem_singleton _)
  have hz₂ : z₂ ∈ addFactorizationsOf x := by
    rw [show x = a₂ + a₂ from Subtype.ext rfl]
    exact add_mem_addFactorizationsOf_add
      (by rw [PaperLib.AddIrreducible.addFactorizationsOf_eq ha₂]; exact Set.mem_singleton _)
      (by rw [PaperLib.AddIrreducible.addFactorizationsOf_eq ha₂]; exact Set.mem_singleton _)
  have hne₂₁ : r₂ ≠ r₁ := fun h ↦ by
    have ha_eq := (toReducedEquiv hfNotUfSubmonoid).injective (congrArg Subtype.val h)
    have : (1 : ℕ) = 0 := congrArg (fun z : hfNotUfSubmonoid ↦ z.1.2) ha_eq
    omega
  have hval := congrArg (fun z : AddFactorization hfNotUfSubmonoid ↦ z r₁)
    (huf.subsingleton_factorizations x hz₁ hz₂)
  dsimp only [z₁, z₂] at hval
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (Ne.symm hne₂₁)] at hval
  omega

/-- Submonoid `{p : ℕ × ℤ | p.1 = 0 → p.2 = 0} ⊆ ℕ × ℤ`, which is a nontrivial half-factorial
(hence bounded factorization) monoid that fails to be a finite factorization monoid. -/
def hfNotFfSubmonoid : AddSubmonoid (ℕ × ℤ) where
  carrier := {p : ℕ × ℤ | p.1 = 0 → p.2 = 0}
  zero_mem' _ := rfl
  add_mem' {u v} hu hv h0 := by
    change u.1 + v.1 = 0 at h0
    have hu0 : u.1 = 0 := by omega
    have hv0 : v.1 = 0 := by omega
    change u.2 + v.2 = 0
    simp [hu hu0, hv hv0]

/-- Membership characterization for `hfNotFfSubmonoid`. -/
@[simp, grind =]
lemma mem_hfNotFfSubmonoid_iff {p : ℕ × ℤ} :
    p ∈ hfNotFfSubmonoid ↔ (p.1 = 0 → p.2 = 0) :=
  Iff.rfl

/-- `hfNotFfSubmonoid` is nontrivial. -/
instance : Nontrivial hfNotFfSubmonoid :=
  ⟨⟨⟨(1, 0), fun h ↦ by omega⟩, 0, by
    intro h
    have : (1 : ℕ) = 0 := congrArg (fun z : hfNotFfSubmonoid ↦ z.1.1) h
    omega⟩⟩

/-- `hfNotFfSubmonoid` has trivial additive units. -/
instance : Subsingleton (AddUnits hfNotFfSubmonoid) :=
  Subsingleton.addUnits_of_isAddUnit fun x hx ↦ by
    obtain ⟨y, hy⟩ := hx.exists_neg
    have hpair : x.1 + y.1 = (0, 0) := congrArg Subtype.val hy
    have h1 : x.1.1 + y.1.1 = 0 := congrArg Prod.fst hpair
    have hx1 : x.1.1 = 0 := by omega
    exact Subtype.ext (Prod.ext hx1 (x.2 hx1))

private lemma addIrreducible_hfNotFfSubmonoid_iff (a : hfNotFfSubmonoid) :
    AddIrreducible a ↔ a.1.1 = 1 := by
  rw [addIrreducible_iff_of_subsingleton_addUnits]
  constructor
  · rintro ⟨ha0, hdec⟩
    have ha1 : 0 < a.1.1 := Nat.pos_of_ne_zero fun h0 ↦ ha0 (Subtype.ext (Prod.ext h0 (a.2 h0)))
    by_contra hne
    let u : hfNotFfSubmonoid := ⟨(1, a.1.2), fun h ↦ by omega⟩
    let v : hfNotFfSubmonoid := ⟨(a.1.1 - 1, 0), fun _ ↦ rfl⟩
    have huv : a = u + v := Subtype.ext (Prod.ext (by dsimp [u, v]; omega) (by simp [u, v]))
    rcases hdec u v huv with hu | hv
    · have : (1 : ℕ) = 0 := congrArg (fun z : hfNotFfSubmonoid ↦ z.1.1) hu
      omega
    · have : a.1.1 - 1 = 0 := congrArg (fun z : hfNotFfSubmonoid ↦ z.1.1) hv
      omega
  · intro ha1
    refine ⟨fun h0 ↦ by
      have : a.1.1 = 0 := congrArg (fun z : hfNotFfSubmonoid ↦ z.1.1) h0
      omega, fun u v huv ↦ ?_⟩
    have hsum : 1 = u.1.1 + v.1.1 := by
      rw [← ha1]
      exact congrArg (fun z : hfNotFfSubmonoid ↦ z.1.1) huv
    rcases (by omega : u.1.1 = 0 ∨ v.1.1 = 0) with hu0 | hv0
    · exact Or.inl (Subtype.ext (Prod.ext hu0 (u.2 hu0)))
    · exact Or.inr (Subtype.ext (Prod.ext hv0 (v.2 hv0)))

/-- `hfNotFfSubmonoid` is half-factorial (and hence bounded factorization). -/
theorem isHalfFactorialAddMonoid_hfNotFfSubmonoid :
    IsHalfFactorialAddMonoid hfNotFfSubmonoid := by
  have _ : IsAtomicAddMonoid hfNotFfSubmonoid := by
    refine ⟨fun x hx ↦ ?_⟩
    have hx1 : 0 < x.1.1 := Nat.pos_of_ne_zero fun h0 ↦
      hx (isAddUnit_iff_eq_zero.mpr (Subtype.ext (Prod.ext h0 (x.2 h0))))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hx1.ne'
    let a : hfNotFfSubmonoid := ⟨(1, x.1.2), fun h ↦ by omega⟩
    have ha : AddIrreducible a := (addIrreducible_hfNotFfSubmonoid_iff a).mpr rfl
    let b : hfNotFfSubmonoid := ⟨(1, 0), fun h ↦ by omega⟩
    have hb : AddIrreducible b := (addIrreducible_hfNotFfSubmonoid_iff b).mpr rfl
    have hx_eq : x = a + k • b := by
      apply Subtype.ext
      ext
      · change x.1.1 = 1 + k * 1; omega
      · simp [a, b]
    obtain ⟨za, hza⟩ := (by
        rw [PaperLib.AddIrreducible.addFactorizationsOf_eq ha]
        exact Set.singleton_nonempty _ :
      (addFactorizationsOf a).Nonempty)
    obtain ⟨zb, hzb⟩ := (by
        rw [PaperLib.AddIrreducible.addFactorizationsOf_eq hb]
        exact Set.singleton_nonempty _ :
      (addFactorizationsOf b).Nonempty)
    have hkb : ∀ m : ℕ, m • zb ∈ addFactorizationsOf (m • b) := fun m ↦ by
      induction m with
      | zero => simp [addFactorizationsOf_zero]
      | succ m ih =>
        rw [succ_nsmul, succ_nsmul]
        exact add_mem_addFactorizationsOf_add ih hzb
    exact ⟨za + k • zb, hx_eq ▸ add_mem_addFactorizationsOf_add hza (hkb k)⟩
  rw [isHalfFactorialAddMonoid_iff_exists_addMonoidHom_nat]
  refine ⟨{ toFun := fun x ↦ x.1.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }, fun a ha ↦ ?_⟩
  exact (addIrreducible_hfNotFfSubmonoid_iff a).mp ha

/-- `hfNotFfSubmonoid` is not a finite factorization monoid, as
`(2, 0) = (1, k) + (1, -k)` for every `k : ℕ`. -/
theorem not_isFiniteFactorizationAddMonoid_hfNotFfSubmonoid :
    ¬ IsFiniteFactorizationAddMonoid hfNotFfSubmonoid := by
  intro hff
  let x : hfNotFfSubmonoid := ⟨(2, 0), fun _ ↦ rfl⟩
  let atomPos :
      ℕ → {b : _root_.AddCommMonoid.ReducedAddMonoid hfNotFfSubmonoid // AddIrreducible b} :=
    fun k ↦
      let a : hfNotFfSubmonoid := ⟨(1, (k : ℤ)), fun h ↦ by omega⟩
      ⟨_root_.AddCommMonoid.toReduced a, addIrreducible_toReduced_iff.mpr
        ((addIrreducible_hfNotFfSubmonoid_iff a).mpr rfl)⟩
  let atomNeg :
      ℕ → {b : _root_.AddCommMonoid.ReducedAddMonoid hfNotFfSubmonoid // AddIrreducible b} :=
    fun k ↦
      let b : hfNotFfSubmonoid := ⟨(1, -(k : ℤ)), fun h ↦ by omega⟩
      ⟨_root_.AddCommMonoid.toReduced b, addIrreducible_toReduced_iff.mpr
        ((addIrreducible_hfNotFfSubmonoid_iff b).mpr rfl)⟩
  let f : ℕ → AddFactorization hfNotFfSubmonoid := fun k ↦
    Finsupp.single (atomPos k) 1 + Finsupp.single (atomNeg k) 1
  have hf_mem : ∀ k : ℕ, f k ∈ addFactorizationsOf x := fun k ↦ by
    let a : hfNotFfSubmonoid := ⟨(1, (k : ℤ)), fun h ↦ by omega⟩
    let b : hfNotFfSubmonoid := ⟨(1, -(k : ℤ)), fun h ↦ by omega⟩
    have ha : AddIrreducible a := (addIrreducible_hfNotFfSubmonoid_iff a).mpr rfl
    have hb : AddIrreducible b := (addIrreducible_hfNotFfSubmonoid_iff b).mpr rfl
    have hab : a + b = x := Subtype.ext (Prod.ext rfl (by change (k : ℤ) + -(k : ℤ) = 0; omega))
    rw [← hab]
    exact add_mem_addFactorizationsOf_add
      (by rw [PaperLib.AddIrreducible.addFactorizationsOf_eq ha]; exact Set.mem_singleton _)
      (by rw [PaperLib.AddIrreducible.addFactorizationsOf_eq hb]; exact Set.mem_singleton _)
  have hf_inj : Injective f := fun k₁ k₂ heq ↦ by
    have hval := congrArg (fun z : AddFactorization hfNotFfSubmonoid ↦ z (atomPos k₁)) heq
    have hlhs : f k₁ (atomPos k₁) ≠ 0 := by
      dsimp only [f]
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    have hrhs : f k₂ (atomPos k₁) ≠ 0 := hval ▸ hlhs
    dsimp only [f] at hrhs
    rw [Finsupp.add_apply] at hrhs
    by_cases h1 : atomPos k₁ = atomPos k₂
    · have hred : (atomPos k₁).1 = (atomPos k₂).1 := congrArg Subtype.val h1
      have ha_eq := (toReducedEquiv hfNotFfSubmonoid).injective hred
      have hZ : (k₁ : ℤ) = (k₂ : ℤ) := congrArg (fun z : hfNotFfSubmonoid ↦ z.1.2) ha_eq
      omega
    · by_cases h2 : atomPos k₁ = atomNeg k₂
      · have hred : (atomPos k₁).1 = (atomNeg k₂).1 := congrArg Subtype.val h2
        have ha_eq := (toReducedEquiv hfNotFfSubmonoid).injective hred
        have hZ : (k₁ : ℤ) = -(k₂ : ℤ) := congrArg (fun z : hfNotFfSubmonoid ↦ z.1.2) ha_eq
        omega
      · rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2] at hrhs
        exact absurd rfl hrhs
  have _ : Infinite (addFactorizationsOf x) :=
    Infinite.of_injective (fun k ↦ ⟨f k, hf_mem k⟩) fun _ _ h ↦ hf_inj (congrArg Subtype.val h)
  have _ : Finite (addFactorizationsOf x) := (hff.finite_factorizations x).to_subtype
  exact not_finite (addFactorizationsOf x)

/-- The numerical semigroup `⟨2, 3⟩ ⊆ ℕ`, which is a nontrivial finite factorization monoid that
fails to be half-factorial. -/
def ffNotHfSubmonoid : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({2, 3} : Set ℕ)

/-- `ffNotHfSubmonoid` is nontrivial. -/
instance : Nontrivial ffNotHfSubmonoid :=
  ⟨⟨⟨2, AddSubmonoid.subset_closure (by simp)⟩, 0, by
    intro h
    have : (2 : ℕ) = 0 := congrArg Subtype.val h
    omega⟩⟩

/-- `ffNotHfSubmonoid` has trivial additive units. -/
instance : Subsingleton (AddUnits ffNotHfSubmonoid) :=
  Subsingleton.addUnits_of_isAddUnit fun x hx ↦ by
    obtain ⟨y, hy⟩ := hx.exists_neg
    have hsum : x.1 + y.1 = 0 := congrArg Subtype.val hy
    exact Subtype.ext (show x.1 = 0 by omega)

/-- `ffNotHfSubmonoid` is a finite factorization monoid. -/
theorem isFiniteFactorizationAddMonoid_ffNotHfSubmonoid :
    IsFiniteFactorizationAddMonoid ffNotHfSubmonoid := by
  let w : ffNotHfSubmonoid →+ ℝ :=
    { toFun := fun x ↦ (x.1 : ℝ)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by push_cast; rfl }
  refine isFiniteFactorizationAddMonoid_of_weight w zero_lt_one (fun x hx ↦ ?_) (fun R ↦ ?_)
  · have hx0 : x.1 ≠ 0 := fun h0 ↦ hx (Subtype.ext h0)
    have h1 : 1 ≤ x.1 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
    change (1 : ℝ) ≤ (x.1 : ℝ)
    exact_mod_cast h1
  · have hfin : (Set.Iic (Nat.floor (max R 0))).Finite := Set.finite_Iic _
    refine (hfin.preimage (Subtype.coe_injective.injOn)).subset ?_
    rintro ⟨a, ha⟩ ⟨_, hle⟩
    rw [Set.mem_preimage, Set.mem_Iic]
    exact Nat.le_floor (le_trans hle (le_max_left R 0))

/-- `ffNotHfSubmonoid` is not half-factorial, since `2 + 2 + 2 = 3 + 3` yields lengths `3` and
`2`. -/
theorem not_isHalfFactorialAddMonoid_ffNotHfSubmonoid :
    ¬ IsHalfFactorialAddMonoid ffNotHfSubmonoid := by
  intro hhf
  have hge2_all : ∀ n ∈ ffNotHfSubmonoid, n ≠ 0 → 2 ≤ n := fun n hn ↦ by
    induction hn using AddSubmonoid.closure_induction with
    | mem s hs => intro _; rcases hs with rfl | rfl <;> omega
    | zero => intro h0; exact absurd rfl h0
    | add u v _ _ ihu ihv =>
      intro huv
      by_cases hu0 : u = 0
      · subst hu0; simpa using ihv (by simpa using huv)
      · have h2 := ihu hu0; omega
  have hge2 : ∀ x : ffNotHfSubmonoid, x ≠ 0 → 2 ≤ x.1 := fun x hx ↦
    hge2_all x.1 x.2 fun h0 ↦ hx (Subtype.ext h0)
  let a₂ : ffNotHfSubmonoid := ⟨2, AddSubmonoid.subset_closure (by simp)⟩
  let a₃ : ffNotHfSubmonoid := ⟨3, AddSubmonoid.subset_closure (by simp)⟩
  have ha₂ : AddIrreducible a₂ := by
    rw [addIrreducible_iff_of_subsingleton_addUnits]
    refine ⟨by intro h; have : (2 : ℕ) = 0 := congrArg Subtype.val h; omega, fun u v huv ↦ ?_⟩
    by_contra hne
    push Not at hne
    have h1 := hge2 u hne.1
    have h2 := hge2 v hne.2
    have hsum : 2 = u.1 + v.1 := congrArg Subtype.val huv
    omega
  have ha₃ : AddIrreducible a₃ := by
    rw [addIrreducible_iff_of_subsingleton_addUnits]
    refine ⟨by intro h; have : (3 : ℕ) = 0 := congrArg Subtype.val h; omega, fun u v huv ↦ ?_⟩
    by_contra hne
    push Not at hne
    have h1 := hge2 u hne.1
    have h2 := hge2 v hne.2
    have hsum : 3 = u.1 + v.1 := congrArg Subtype.val huv
    omega
  let x : ffNotHfSubmonoid := ⟨6, by
    change 2 + 2 + 2 ∈ ffNotHfSubmonoid
    exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ a₂.2 a₂.2) a₂.2⟩
  have hlen3 : 3 ∈ addFactorizationLengths x := by
    have hx : a₂ + a₂ + a₂ = x := Subtype.ext rfl
    rw [← hx]
    exact add_mem_addFactorizationLengths_add
      (add_mem_addFactorizationLengths_add
        (by
          rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha₂]
          exact Set.mem_singleton 1)
        (by
          rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha₂]
          exact Set.mem_singleton 1))
      (by
        rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha₂]
        exact Set.mem_singleton 1)
  have hlen2 : 2 ∈ addFactorizationLengths x := by
    have hx : a₃ + a₃ = x := Subtype.ext rfl
    rw [← hx]
    exact add_mem_addFactorizationLengths_add
      (by
        rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha₃]
        exact Set.mem_singleton 1)
      (by
        rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha₃]
        exact Set.mem_singleton 1)
  have heq := hhf.subsingleton_lengths x hlen3 hlen2
  omega

/-- Submonoid `⟨1/p : p prime⟩ ⊆ ℚ`, which is a nontrivial monoid satisfying ACCP that fails to
be a bounded factorization monoid. -/
noncomputable def accpNotBfSubmonoid : AddSubmonoid ℚ :=
  AddSubmonoid.closure (Set.range fun p : Nat.Primes ↦ (1 : ℚ) / p.1)

/-- `accpNotBfSubmonoid` is nontrivial. -/
instance : Nontrivial accpNotBfSubmonoid :=
  ⟨⟨⟨(1 : ℚ) / 2, AddSubmonoid.subset_closure ⟨⟨2, Nat.prime_two⟩, rfl⟩⟩, 0, by
    intro h
    have : (1 : ℚ) / 2 = 0 := congrArg Subtype.val h
    norm_num at this⟩⟩

/-- `accpNotBfSubmonoid` has trivial additive units. -/
instance : Subsingleton (AddUnits accpNotBfSubmonoid) := by
  have hnn : ∀ x ∈ accpNotBfSubmonoid, (0 : ℚ) ≤ x := fun x hx ↦ by
    induction hx using AddSubmonoid.closure_induction with
    | mem _ h => obtain ⟨p, rfl⟩ := h; positivity
    | zero => rfl
    | add _ _ _ _ ha hb => exact add_nonneg ha hb
  exact Subsingleton.addUnits_of_isAddUnit fun x hx ↦ by
    obtain ⟨y, hy⟩ := hx.exists_neg
    have hsum : (x.1 : ℚ) + y.1 = 0 := congrArg Subtype.val hy
    have hx0 : (x.1 : ℚ) = 0 := by linarith [hnn x.1 x.2, hnn y.1 y.2]
    exact Subtype.ext hx0

private def IsPrimeFracRep (x : ℚ) (n : ℕ) (c : Nat.Primes →₀ ℕ) : Prop :=
  (∀ p : Nat.Primes, c p < p.1) ∧ x = (n : ℚ) + c.sum fun p k ↦ (k : ℚ) / p.1

private lemma isPrimeFracRep_add {x y : ℚ} {nx ny : ℕ} {cx cy : Nat.Primes →₀ ℕ}
    (hx : IsPrimeFracRep x nx cx) (hy : IsPrimeFracRep y ny cy) :
    let S := cx.support ∪ cy.support
    let K := S.filter (fun p ↦ p.1 ≤ cx p + cy p)
    let c' : Nat.Primes →₀ ℕ := Finsupp.onFinset S (fun p ↦ (cx p + cy p) % p.1) fun p hp ↦ by
      by_contra hnot
      have h1 : cx p = 0 :=
        Finsupp.notMem_support_iff.mp (fun h ↦ hnot (Finset.mem_union_left _ h))
      have h2 : cy p = 0 :=
        Finsupp.notMem_support_iff.mp (fun h ↦ hnot (Finset.mem_union_right _ h))
      simp [h1, h2] at hp
    IsPrimeFracRep (x + y) (nx + ny + K.card) c' := by
  classical
  intro S K c'
  refine ⟨fun p ↦ by simp only [c', Finsupp.onFinset_apply]; exact Nat.mod_lt _ p.2.pos, ?_⟩
  have hsum_c : (c'.sum fun p k ↦ (k : ℚ) / p.1) + (K.card : ℚ) =
      (cx.sum fun p k ↦ (k : ℚ) / p.1) + (cy.sum fun p k ↦ (k : ℚ) / p.1) := by
    rw [Finsupp.sum_of_support_subset c' Finsupp.support_onFinset_subset _ (fun _ _ ↦ by simp),
      Finsupp.sum_of_support_subset cx Finset.subset_union_left _ (fun _ _ ↦ by simp),
      Finsupp.sum_of_support_subset cy Finset.subset_union_right _ (fun _ _ ↦ by simp),
      ← Finset.sum_add_distrib]
    have hK : (K.card : ℚ) = ∑ p ∈ S, if p.1 ≤ cx p + cy p then (1 : ℚ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
    rw [hK, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [c', Finsupp.onFinset_apply]
    have hp0 : (p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
    have h1 : cx p < p.1 := hx.1 p
    have h2 : cy p < p.1 := hy.1 p
    split_ifs with hle
    · have hmod : (cx p + cy p) % p.1 = cx p + cy p - p.1 := by
        have hlt2 : cx p + cy p < 2 * p.1 := by omega
        have hdm := Nat.div_add_mod (cx p + cy p) p.1
        have hdiv_lt : (cx p + cy p) / p.1 < 2 := by
          by_contra hge
          have hge2 : 2 ≤ (cx p + cy p) / p.1 := Nat.le_of_not_lt hge
          have hmul : p.1 * 2 ≤ p.1 * ((cx p + cy p) / p.1) := Nat.mul_le_mul_left p.1 hge2
          omega
        have hdiv_ge : 1 ≤ (cx p + cy p) / p.1 := Nat.div_pos hle p.2.pos
        have hdiv : (cx p + cy p) / p.1 = 1 := by omega
        rw [hdiv, mul_one] at hdm
        omega
      rw [hmod, Nat.cast_sub hle, Nat.cast_add]
      field_simp
      ring
    · have hmod : (cx p + cy p) % p.1 = cx p + cy p := Nat.mod_eq_of_lt (by omega)
      rw [hmod, Nat.cast_add]
      ring
  rw [hx.2, hy.2]
  push_cast
  linarith

private lemma exists_isPrimeFracRep {x : ℚ} (hx : x ∈ accpNotBfSubmonoid) :
    ∃ (n : ℕ) (c : Nat.Primes →₀ ℕ), IsPrimeFracRep x n c := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | mem _ hp =>
    obtain ⟨p, rfl⟩ := hp
    refine ⟨0, Finsupp.single p 1, fun q ↦ ?_, by simp⟩
    by_cases hqp : q = p
    · subst hqp
      rw [Finsupp.single_eq_same]
      exact q.2.one_lt
    · simp [Finsupp.single_eq_of_ne hqp, q.2.pos]
  | zero => exact ⟨0, 0, fun p ↦ p.2.pos, by simp⟩
  | add _ _ _ _ iha ihb =>
    obtain ⟨na, ca, hca⟩ := iha
    obtain ⟨nb, cb, hcb⟩ := ihb
    exact ⟨_, _, isPrimeFracRep_add hca hcb⟩

private lemma prime_dvd_finset_prod {α : Type*} {p : ℕ} (hp : Nat.Prime p)
    {s : Finset α} {f : α → ℕ} (hdvd : p ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  | insert b t hbt ih =>
    rw [Finset.prod_insert hbt] at hdvd
    rcases hp.dvd_mul.mp hdvd with hfb | hprod
    · exact ⟨b, Finset.mem_insert_self b t, hfb⟩
    · obtain ⟨a, ha, hfa⟩ := ih hprod
      exact ⟨a, Finset.mem_insert_of_mem ha, hfa⟩

private lemma isPrimeFracRep_unique {x : ℚ} {n₁ n₂ : ℕ} {c₁ c₂ : Nat.Primes →₀ ℕ}
    (h₁ : IsPrimeFracRep x n₁ c₁) (h₂ : IsPrimeFracRep x n₂ c₂) :
    n₁ = n₂ ∧ c₁ = c₂ := by
  classical
  have hc_eq : c₁ = c₂ := by
    ext q
    let S := c₁.support ∪ c₂.support
    by_cases hq : q ∈ S
    · let M : ℕ := ∏ p ∈ S.erase q, p.1
      have hM_not_dvd : ¬ q.1 ∣ M := by
        intro hdvd
        obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod q.2 hdvd
        have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
        have hp_eq : q.1 = p.1 := (Nat.dvd_prime p.2).mp hqp |>.resolve_left q.2.ne_one
        exact hp_ne (Subtype.ext hp_eq.symm)
      have heq : (n₁ : ℚ) + c₁.sum (fun p k ↦ (k : ℚ) / p.1) =
          (n₂ : ℚ) + c₂.sum (fun p k ↦ (k : ℚ) / p.1) := h₁.2.symm.trans h₂.2
      have hmul := congrArg (fun t : ℚ ↦ (M : ℚ) * t) heq
      have hsplit : ∀ c : Nat.Primes →₀ ℕ, c.support ⊆ S →
          (M : ℚ) * c.sum (fun p k ↦ (k : ℚ) / p.1) =
            ((M * c q : ℕ) : ℚ) / q.1 +
              (∑ p ∈ S.erase q, ((M / p.1 * c p : ℕ) : ℚ)) := fun c hsub ↦ by
        rw [Finsupp.sum_of_support_subset c hsub _ (fun _ _ ↦ by simp), Finset.mul_sum,
          ← Finset.add_sum_erase S _ hq]
        congr 1
        · push_cast; ring
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨k, hk⟩ : p.1 ∣ M := Finset.dvd_prod_of_mem (fun r : Nat.Primes ↦ r.1) hp
          have hp0 : (p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
          have hMdiv : M / p.1 = k := by rw [hk, Nat.mul_div_cancel_left _ p.2.pos]
          rw [hMdiv, hk]
          push_cast
          field_simp
      rw [mul_add, mul_add, hsplit c₁ Finset.subset_union_left,
        hsplit c₂ Finset.subset_union_right] at hmul
      let K : ℤ := (M : ℤ) * n₂ + (∑ p ∈ S.erase q, (((M / p.1 * c₂ p : ℕ) : ℤ))) -
        ((M : ℤ) * n₁ + ∑ p ∈ S.erase q, (((M / p.1 * c₁ p : ℕ) : ℤ)))
      have hK_eq : (((M * c₁ q : ℕ) : ℚ) - ((M * c₂ q : ℕ) : ℚ)) / q.1 = (K : ℚ) := by
        have hK' : (K : ℚ) = (M : ℚ) * n₂ + (∑ p ∈ S.erase q, ((M / p.1 * c₂ p : ℕ) : ℚ)) -
            ((M : ℚ) * n₁ + ∑ p ∈ S.erase q, ((M / p.1 * c₁ p : ℕ) : ℚ)) := by
          simp only [K]; push_cast; rfl
        rw [hK', sub_div]
        linarith
      have hq0 : (q.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.2.ne_zero
      have hmul_q : ((M * c₁ q : ℕ) : ℚ) - ((M * c₂ q : ℕ) : ℚ) = (K : ℚ) * q.1 :=
        (div_eq_iff hq0).mp hK_eq
      have hZ : (M : ℤ) * ((c₁ q : ℤ) - (c₂ q : ℤ)) = K * q.1 := by
        have hQ : (((M : ℤ) * ((c₁ q : ℤ) - (c₂ q : ℤ)) : ℤ) : ℚ) = ((K * q.1 : ℤ) : ℚ) := by
          calc
            (((M : ℤ) * ((c₁ q : ℤ) - (c₂ q : ℤ)) : ℤ) : ℚ)
                = ((M * c₁ q : ℕ) : ℚ) - ((M * c₂ q : ℕ) : ℚ) := by push_cast; ring
            _ = (K : ℚ) * q.1 := hmul_q
            _ = ((K * q.1 : ℤ) : ℚ) := by push_cast; rfl
        exact Int.cast_injective hQ
      have hcopM : Nat.Coprime q.1 M := q.2.coprime_iff_not_dvd.mpr hM_not_dvd
      have hnatAbs : q.1 ∣ M * (c₁ q - c₂ q : ℤ).natAbs := by
        have habs : M * (c₁ q - c₂ q : ℤ).natAbs = K.natAbs * q.1 := by
          have := congrArg Int.natAbs hZ
          rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
        exact ⟨K.natAbs, by rw [habs, mul_comm]⟩
      obtain ⟨t, ht⟩ : q.1 ∣ (c₁ q - c₂ q : ℤ).natAbs := hcopM.dvd_of_dvd_mul_left hnatAbs
      have hlt1 : c₁ q < q.1 := h₁.1 q
      have hlt2 : c₂ q < q.1 := h₂.1 q
      have habs_lt : (c₁ q - c₂ q : ℤ).natAbs < q.1 := by omega
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      omega
    · have h1 : c₁ q = 0 :=
        Finsupp.notMem_support_iff.mp (fun h ↦ hq (Finset.mem_union_left _ h))
      have h2 : c₂ q = 0 :=
        Finsupp.notMem_support_iff.mp (fun h ↦ hq (Finset.mem_union_right _ h))
      rw [h1, h2]
  refine ⟨?_, hc_eq⟩
  have heq : (n₁ : ℚ) + c₁.sum (fun p k ↦ (k : ℚ) / p.1) =
      (n₂ : ℚ) + c₂.sum (fun p k ↦ (k : ℚ) / p.1) := h₁.2.symm.trans h₂.2
  rw [hc_eq] at heq
  exact_mod_cast add_right_cancel heq

/-- `accpNotBfSubmonoid` satisfies ACCP. -/
theorem isACCPAddMonoid_accpNotBfSubmonoid : IsACCPAddMonoid accpNotBfSubmonoid := by
  classical
  let rep : accpNotBfSubmonoid → ℕ × ℕ := fun x ↦
    let n := Classical.choose (exists_isPrimeFracRep x.2)
    let c := Classical.choose (Classical.choose_spec (exists_isPrimeFracRep x.2))
    (n, c.sum fun _ k ↦ k)
  have hlt : ∀ {x y d : accpNotBfSubmonoid}, ¬ IsAddUnit d → x = y + d →
      Prod.Lex (· < ·) (· < ·) (rep y) (rep x) := by
    intro x y d hd hxy
    have hd0 : (d : ℚ) ≠ 0 := fun h0 ↦ hd (isAddUnit_iff_eq_zero.mpr (Subtype.ext h0))
    set ny := Classical.choose (exists_isPrimeFracRep y.2)
    set cy := Classical.choose (Classical.choose_spec (exists_isPrimeFracRep y.2))
    have hcy : IsPrimeFracRep y.1 ny cy :=
      Classical.choose_spec (Classical.choose_spec (exists_isPrimeFracRep y.2))
    set nd := Classical.choose (exists_isPrimeFracRep d.2)
    set cd := Classical.choose (Classical.choose_spec (exists_isPrimeFracRep d.2))
    have hcd : IsPrimeFracRep d.1 nd cd :=
      Classical.choose_spec (Classical.choose_spec (exists_isPrimeFracRep d.2))
    set nx := Classical.choose (exists_isPrimeFracRep x.2)
    set cx := Classical.choose (Classical.choose_spec (exists_isPrimeFracRep x.2))
    have hcx : IsPrimeFracRep x.1 nx cx :=
      Classical.choose_spec (Classical.choose_spec (exists_isPrimeFracRep x.2))
    have hxy_val : x.1 = y.1 + d.1 := congrArg Subtype.val hxy
    have hc' := hxy_val ▸ isPrimeFracRep_add hcy hcd
    obtain ⟨hn_eq, hc_eq⟩ := isPrimeFracRep_unique hcx hc'
    set S := cy.support ∪ cd.support
    set K := S.filter (fun p ↦ p.1 ≤ cy p + cd p)
    have hn_eq' : nx = ny + nd + K.card := hn_eq
    change Prod.Lex (· < ·) (· < ·) (ny, cy.sum fun _ k ↦ k) (nx, cx.sum fun _ k ↦ k)
    by_cases hdrop : 0 < nd + K.card
    · exact Prod.Lex.left _ _ (by omega)
    · have hnd0 : nd = 0 := by omega
      have hK0 : K.card = 0 := by omega
      have hKempty : K = ∅ := Finset.card_eq_zero.mp hK0
      have hnx_eq : ny = nx := by omega
      have hc_add : cx = cy + cd := by
        rw [hc_eq]
        ext p
        rw [Finsupp.add_apply]
        by_cases hp : p ∈ S
        · have hpK : p ∉ K := by rw [hKempty]; exact Finset.notMem_empty p
          have hlt_p : cy p + cd p < p.1 := by
            by_contra hge
            exact hpK (Finset.mem_filter.mpr ⟨hp, Nat.le_of_not_lt hge⟩)
          simp [Finsupp.onFinset_apply, Nat.mod_eq_of_lt hlt_p]
        · have h1 : cy p = 0 :=
            Finsupp.notMem_support_iff.mp (fun h ↦ hp (Finset.mem_union_left _ h))
          have h2 : cd p = 0 :=
            Finsupp.notMem_support_iff.mp (fun h ↦ hp (Finset.mem_union_right _ h))
          simp [Finsupp.onFinset_apply, h1, h2]
      have hcd_ne : cd ≠ 0 := by
        intro hcd0
        apply hd0
        rw [hcd.2, hnd0, hcd0]
        simp
      obtain ⟨p₀, hp₀⟩ := Finsupp.support_nonempty_iff.mpr hcd_ne
      have hcd_sum_pos : 0 < cd.sum fun _ k ↦ k := by
        rw [Finsupp.sum]
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₀))
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp₀)
      have hsum_lt : (cy.sum fun _ k ↦ k) < cx.sum fun _ k ↦ k := by
        rw [hc_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        omega
      rw [hnx_eq]
      exact Prod.Lex.right _ hsum_lt
  exact (isACCPAddMonoid_iff_not_exists_strict_dvd_chain _).mpr fun ⟨f, hf⟩ ↦
    (wellFounded_iff_isEmpty_descending_chain.mp
      ((InvImage.wf rep (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)).mono
        (r' := fun y x : accpNotBfSubmonoid ↦ ∃ d : accpNotBfSubmonoid, ¬ IsAddUnit d ∧ x = y + d)
        fun _ _ ⟨d, hd, hxy⟩ ↦ hlt hd hxy)).false ⟨f, hf⟩

/-- `accpNotBfSubmonoid` is not a bounded factorization monoid, since for every prime `p`,
`1 = p • (1 / p)` is a factorization of length `p`. -/
theorem not_isBoundedFactorizationAddMonoid_accpNotBfSubmonoid :
    ¬ IsBoundedFactorizationAddMonoid accpNotBfSubmonoid := by
  intro hbf
  let one : accpNotBfSubmonoid := ⟨1, by
    have h2 : (1 : ℚ) = (1 : ℚ) / 2 + (1 : ℚ) / 2 := by norm_num
    rw [h2]
    exact AddSubmonoid.add_mem _
      (AddSubmonoid.subset_closure ⟨⟨2, Nat.prime_two⟩, rfl⟩)
      (AddSubmonoid.subset_closure ⟨⟨2, Nat.prime_two⟩, rfl⟩)⟩
  obtain ⟨N, hN⟩ := Set.finite_iff_bddAbove.mp (hbf.finite_lengths one)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (N + 1)
  let q : Nat.Primes := ⟨p, hp_prime⟩
  let a : accpNotBfSubmonoid := ⟨(1 : ℚ) / p, AddSubmonoid.subset_closure ⟨q, rfl⟩⟩
  have ha_irr : AddIrreducible a := by
    rw [addIrreducible_iff_of_subsingleton_addUnits]
    refine ⟨fun h0 ↦ by
        have := congrArg Subtype.val h0
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        simp [a, hp0] at this, fun u v huv ↦ ?_⟩
    obtain ⟨nu, cu, hcu⟩ := exists_isPrimeFracRep u.2
    obtain ⟨nv, cv, hcv⟩ := exists_isPrimeFracRep v.2
    have ha_rep : IsPrimeFracRep a.1 0 (Finsupp.single q 1) :=
      ⟨fun r ↦ by
        by_cases hrq : r = q
        · subst hrq
          rw [Finsupp.single_eq_same]
          exact hp_prime.one_lt
        · simp [Finsupp.single_eq_of_ne hrq, r.2.pos],
      by
        rw [Nat.cast_zero, zero_add,
          Finsupp.sum_single_index (h := fun (r : Nat.Primes) (k : ℕ) ↦ (k : ℚ) / r.1) (by simp)]
        simp [a, q]⟩
    have huv_val : a.1 = u.1 + v.1 := congrArg Subtype.val huv
    have hc' := huv_val ▸ isPrimeFracRep_add hcu hcv
    obtain ⟨hn_eq, hc_eq⟩ := isPrimeFracRep_unique ha_rep hc'
    classical
    set S := cu.support ∪ cv.support
    set K := S.filter (fun r ↦ r.1 ≤ cu r + cv r)
    have hn_eq' : 0 = nu + nv + K.card := hn_eq
    have hnu0 : nu = 0 := by omega
    have hnv0 : nv = 0 := by omega
    have hK0 : K.card = 0 := by omega
    have hKempty : K = ∅ := Finset.card_eq_zero.mp hK0
    have hc_add : Finsupp.single q 1 = cu + cv := by
      rw [hc_eq]
      ext r
      rw [Finsupp.add_apply]
      by_cases hr : r ∈ S
      · have hrK : r ∉ K := by rw [hKempty]; exact Finset.notMem_empty r
        have hlt_r : cu r + cv r < r.1 := by
          by_contra hge
          exact hrK (Finset.mem_filter.mpr ⟨hr, Nat.le_of_not_lt hge⟩)
        simp [Finsupp.onFinset_apply, Nat.mod_eq_of_lt hlt_r]
      · have h1 : cu r = 0 :=
          Finsupp.notMem_support_iff.mp (fun h ↦ hr (Finset.mem_union_left _ h))
        have h2 : cv r = 0 :=
          Finsupp.notMem_support_iff.mp (fun h ↦ hr (Finset.mem_union_right _ h))
        simp [Finsupp.onFinset_apply, h1, h2]
    have hq_sum : cu q + cv q = 1 := by
      have := congrArg (fun f : Nat.Primes →₀ ℕ ↦ f q) hc_add
      simpa using this.symm
    have hother : ∀ r ≠ q, cu r = 0 ∧ cv r = 0 := fun r hrq ↦ by
      have := congrArg (fun f : Nat.Primes →₀ ℕ ↦ f r) hc_add
      rw [Finsupp.single_eq_of_ne hrq, Finsupp.add_apply] at this
      omega
    rcases (by omega : cu q = 0 ∨ cv q = 0) with hcuq | hcvq
    · refine Or.inl (Subtype.ext ?_)
      change u.1 = 0
      rw [hcu.2, hnu0, Nat.cast_zero, zero_add]
      have hcu0 : cu = 0 := by
        ext r; by_cases hrq : r = q
        · exact hrq ▸ hcuq
        · exact (hother r hrq).1
      simp [hcu0]
    · refine Or.inr (Subtype.ext ?_)
      change v.1 = 0
      rw [hcv.2, hnv0, Nat.cast_zero, zero_add]
      have hcv0 : cv = 0 := by
        ext r; by_cases hrq : r = q
        · exact hrq ▸ hcvq
        · exact (hother r hrq).2
      simp [hcv0]
  have hp_one : p • a = one := by
    apply Subtype.ext
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    change (p • a : accpNotBfSubmonoid).1 = 1
    rw [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul]
    change (p : ℚ) * ((1 : ℚ) / p) = 1
    field_simp
  have hp_len : p ∈ addFactorizationLengths one := by
    rw [← hp_one]
    have hpow : ∀ k : ℕ, k ∈ addFactorizationLengths (k • a) := fun k ↦ by
      induction k with
      | zero => simp [addFactorizationLengths_zero]
      | succ k ih =>
        rw [succ_nsmul]
        exact add_mem_addFactorizationLengths_add ih
          (by
            rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha_irr]
            exact Set.mem_singleton 1)
    exact hpow p
  have hle := hN hp_len
  omega

/-- Submonoid `⟨(2/3)^n : n ∈ ℕ⟩ ⊆ ℚ`, which is a nontrivial atomic monoid that fails to
satisfy ACCP. -/
noncomputable def atomicNotAccpSubmonoid : AddSubmonoid ℚ :=
  AddSubmonoid.closure (Set.range fun n : ℕ ↦ (2 / 3 : ℚ) ^ n)

/-- `atomicNotAccpSubmonoid` is nontrivial. -/
instance : Nontrivial atomicNotAccpSubmonoid :=
  ⟨⟨⟨1, AddSubmonoid.subset_closure ⟨0, by norm_num⟩⟩, 0, by
    intro h
    have : (1 : ℚ) = 0 := congrArg Subtype.val h
    norm_num at this⟩⟩

/-- `atomicNotAccpSubmonoid` has trivial additive units. -/
instance : Subsingleton (AddUnits atomicNotAccpSubmonoid) := by
  have hnn : ∀ x ∈ atomicNotAccpSubmonoid, (0 : ℚ) ≤ x := fun x hx ↦ by
    induction hx using AddSubmonoid.closure_induction with
    | mem _ h => obtain ⟨n, rfl⟩ := h; positivity
    | zero => rfl
    | add _ _ _ _ ha hb => exact add_nonneg ha hb
  exact Subsingleton.addUnits_of_isAddUnit fun x hx ↦ by
    obtain ⟨y, hy⟩ := hx.exists_neg
    have hsum : (x.1 : ℚ) + y.1 = 0 := congrArg Subtype.val hy
    have hx0 : (x.1 : ℚ) = 0 := by linarith [hnn x.1 x.2, hnn y.1 y.2]
    exact Subtype.ext hx0

private lemma atomicNotAccp_representation {x : ℚ} (hx : x ∈ atomicNotAccpSubmonoid) :
    ∃ f : ℕ →₀ ℕ, x = f.sum fun n c ↦ (c : ℚ) * (2 / 3 : ℚ) ^ n := by
  induction hx using AddSubmonoid.closure_induction with
  | mem _ hp => obtain ⟨n, rfl⟩ := hp; exact ⟨Finsupp.single n 1, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ iha ihb =>
    obtain ⟨fa, rfl⟩ := iha
    obtain ⟨fb, rfl⟩ := ihb
    refine ⟨fa + fb, ?_⟩
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]

/-- `atomicNotAccpSubmonoid` is atomic. -/
theorem isAtomicAddMonoid_atomicNotAccpSubmonoid :
    IsAtomicAddMonoid atomicNotAccpSubmonoid := by
  refine isAtomicAddMonoid_closure fun s hs ↦ ?_
  change AddIrreducible (⟨s, AddSubmonoid.subset_closure hs⟩ : atomicNotAccpSubmonoid)
  obtain ⟨n, rfl⟩ := hs
  rw [addIrreducible_iff_of_subsingleton_addUnits]
  refine ⟨fun h0 ↦ ?_, fun u v huv ↦ ?_⟩
  · have hq : ((2 / 3 : ℚ) ^ n) = 0 := congrArg Subtype.val h0
    have hpos : (0 : ℚ) < (2 / 3 : ℚ) ^ n := by positivity
    linarith
  · by_contra hne
    push Not at hne
    obtain ⟨fu, hfu⟩ := atomicNotAccp_representation u.2
    obtain ⟨fv, hfv⟩ := atomicNotAccp_representation v.2
    have huv_eq : (2 / 3 : ℚ) ^ n = (fu + fv).sum fun k c ↦ (c : ℚ) * (2 / 3 : ℚ) ^ k := by
      have h : ((2 / 3 : ℚ) ^ n) = u.1 + v.1 := congrArg Subtype.val huv
      rw [h, hfu, hfv,
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]
    have hpos_of_ne : ∀ {w : atomicNotAccpSubmonoid} {fw : ℕ →₀ ℕ}, w ≠ 0 →
        (w : ℚ) = fw.sum (fun k c ↦ (c : ℚ) * (2 / 3 : ℚ) ^ k) → 0 < (w : ℚ) := by
      intro w fw hw hfw
      have hnn : 0 ≤ (w : ℚ) := by
        rw [hfw, Finsupp.sum]
        exact Finset.sum_nonneg fun _ _ ↦ by positivity
      exact lt_of_le_of_ne hnn fun h0 ↦ hw (Subtype.ext h0.symm)
    have hu0 : 0 < (u : ℚ) := hpos_of_ne hne.1 hfu
    have hv0 : 0 < (v : ℚ) := hpos_of_ne hne.2 hfv
    have huv_val : ((2 / 3 : ℚ) ^ n) = (u : ℚ) + (v : ℚ) := congrArg Subtype.val huv
    have hu_lt : (u : ℚ) < (2 / 3 : ℚ) ^ n := by linarith
    have hv_lt : (v : ℚ) < (2 / 3 : ℚ) ^ n := by linarith
    have hgt_single : ∀ (fw : ℕ →₀ ℕ) (w : ℚ),
        w = fw.sum (fun k c ↦ (c : ℚ) * (2 / 3 : ℚ) ^ k) → w < (2 / 3 : ℚ) ^ n →
        ∀ k ∈ fw.support, n < k := fun fw w hfw hwlt k hk ↦ by
      have hfk1 : (1 : ℚ) ≤ (fw k : ℚ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
      have hterm : (2 / 3 : ℚ) ^ k ≤ w := by
        rw [hfw, Finsupp.sum]
        have h1 : (2 / 3 : ℚ) ^ k ≤ (fw k : ℚ) * (2 / 3 : ℚ) ^ k := by
          simpa using mul_le_mul_of_nonneg_right hfk1 (by positivity)
        exact h1.trans (Finset.single_le_sum (f := fun j ↦ (fw j : ℚ) * (2 / 3 : ℚ) ^ j)
          (fun _ _ ↦ by positivity) hk)
      have hpow_lt : (2 / 3 : ℚ) ^ k < (2 / 3 : ℚ) ^ n := lt_of_le_of_lt hterm hwlt
      by_contra hle
      have : k ≤ n := Nat.le_of_not_lt hle
      have : (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) this
      linarith
    let f := fu + fv
    have hgt : ∀ k ∈ f.support, n < k := fun k hk ↦ by
      rcases Finset.mem_union.mp (Finsupp.support_add hk) with hku | hkv
      · exact hgt_single fu u.1 hfu hu_lt k hku
      · exact hgt_single fv v.1 hfv hv_lt k hkv
    let K := f.support.sup id + n + 1
    have hK : ∀ k ∈ f.support, k ≤ K := fun k hk ↦
      le_trans (Finset.le_sup (f := id) hk) (by omega)
    have hK_n : n < K := by omega
    have hmul : (3 : ℚ) ^ K * (2 / 3 : ℚ) ^ n =
        (3 : ℚ) ^ K * f.sum (fun k c ↦ (c : ℚ) * (2 / 3 : ℚ) ^ k) :=
      congrArg (fun t : ℚ ↦ (3 : ℚ) ^ K * t) huv_eq
    have hlhs : (3 : ℚ) ^ K * (2 / 3 : ℚ) ^ n = ((2 ^ n * 3 ^ (K - n) : ℕ) : ℚ) := by
      have hK_eq : (3 : ℚ) ^ K = (3 : ℚ) ^ n * (3 : ℚ) ^ (K - n) := by
        rw [← pow_add, Nat.add_sub_cancel' hK_n.le]
      have h3n : (3 : ℚ) ^ n ≠ 0 := by positivity
      rw [hK_eq, div_pow]
      push_cast
      field_simp
    have hrhs : (3 : ℚ) ^ K * f.sum (fun k c ↦ (c : ℚ) * (2 / 3 : ℚ) ^ k) =
        ((2 ^ (n + 1) * ∑ k ∈ f.support, f k * 2 ^ (k - (n + 1)) * 3 ^ (K - k) : ℕ) : ℚ) := by
      rw [Finsupp.sum, Finset.mul_sum, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_gt : n + 1 ≤ k := hgt k hk
      have hk_le : k ≤ K := hK k hk
      have h3 : (3 : ℚ) ^ K = (3 : ℚ) ^ k * (3 : ℚ) ^ (K - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hk_le]
      have h2 : (2 : ℚ) ^ k = (2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (k - (n + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hk_gt]
      have h3k : (3 : ℚ) ^ k ≠ 0 := by positivity
      rw [h3, div_pow, h2]
      push_cast
      field_simp
    rw [hlhs, hrhs] at hmul
    let t : ℕ := ∑ k ∈ f.support, f k * 2 ^ (k - (n + 1)) * 3 ^ (K - k)
    have hnat : 2 ^ n * 3 ^ (K - n) = 2 ^ (n + 1) * t := by
      exact_mod_cast hmul
    have ht_eq : 2 ^ n * 3 ^ (K - n) = 2 ^ n * (2 * t) := by
      rw [hnat, pow_succ]
      ring
    have ht' : 3 ^ (K - n) = 2 * t :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) n) ht_eq
    have h2dvd : 2 ∣ 3 ^ (K - n) := ⟨t, ht'⟩
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd) (by decide)

/-- `atomicNotAccpSubmonoid` does not satisfy ACCP, as `x k = 2 * (2/3)^k` forms an infinite
strict divisibility chain. -/
theorem not_isACCPAddMonoid_atomicNotAccpSubmonoid :
    ¬ IsACCPAddMonoid atomicNotAccpSubmonoid := by
  rw [isACCPAddMonoid_iff_not_exists_strict_dvd_chain]
  push Not
  let d : ℕ → atomicNotAccpSubmonoid := fun k ↦
    ⟨(2 / 3 : ℚ) ^ (k + 1), AddSubmonoid.subset_closure ⟨k + 1, rfl⟩⟩
  let f : ℕ → atomicNotAccpSubmonoid := fun k ↦
    ⟨2 * (2 / 3 : ℚ) ^ k, by
      have hpow : (2 / 3 : ℚ) ^ k ∈ atomicNotAccpSubmonoid :=
        AddSubmonoid.subset_closure ⟨k, rfl⟩
      simpa [two_mul] using AddSubmonoid.add_mem _ hpow hpow⟩
  refine ⟨f, fun k ↦ ⟨d k, fun hu ↦ ?_, ?_⟩⟩
  · have h0 : d k = 0 := isAddUnit_iff_eq_zero.mp hu
    have hq : (2 / 3 : ℚ) ^ (k + 1) = 0 := congrArg Subtype.val h0
    have hpos : (0 : ℚ) < (2 / 3 : ℚ) ^ (k + 1) := by positivity
    linarith
  · apply Subtype.ext
    change 2 * (2 / 3 : ℚ) ^ k = 2 * (2 / 3 : ℚ) ^ (k + 1) + (2 / 3 : ℚ) ^ (k + 1)
    rw [pow_succ]
    ring

end AddCommMonoid
