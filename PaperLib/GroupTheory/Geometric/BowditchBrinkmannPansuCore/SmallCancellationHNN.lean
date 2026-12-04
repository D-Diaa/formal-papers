module

public import PaperLib.GroupTheory.Equations.KappaExistentiallyClosed
public import PaperLib.GroupTheory.Quotient.TwoGenerator
public import PaperLib.GroupTheory.SmallCancellation.LyndonSchupp

import PaperLib.GroupTheory.GraphOfGroups.TorsionFree
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Small-Cancellation Relators, Shift-Wreath Torsion-Free Preservation, and HNN Conjugation

This module provides reusable group-theoretic building blocks combining B. H. Neumann--H. Neumann
two-generator embeddings, HNN extensions along infinite cyclic subgroups, directed chain colimits,
and small cancellation over free products under standard Lean axioms inside `namespace PaperLib`.

## Main definitions

* `PaperLib.Group.ShiftWreath.instIsMulTorsionFree`: torsion-freeness of `Group.ShiftWreath G`
  for torsion-free `G`.
* `PaperLib.Group.zpowersMulEquivOfIsMulTorsionFree`, `PaperLib.Group.hnnConjIso`: canonical
  isomorphisms `Subgroup.zpowers x ≃* Multiplicative ℤ` and
  `Subgroup.zpowers a ≃* Subgroup.zpowers b` for non-identity elements of a torsion-free group.
* `PaperLib.Group.smallCancBoolIntWord`, `PaperLib.Group.smallCancBoolIntRelators`: explicit
  nonempty symmetrized $C'(1/6)$ relator set in
  `Monoid.CoprodI (fun _ : Bool ↦ Multiplicative ℤ)`.

## Main results

* `PaperLib.HNNExtension.countable`, `PaperLib.HNNExtension.nontrivial`,
  `PaperLib.Group.isConj_of_hnnConjIso`: countability, nontriviality, and conjugacy in cyclic
  HNN extensions.
* `PaperLib.Group.exists_twoGen_torsionFree_embedding`: torsion-free B. H. Neumann--H. Neumann
  two-generator embedding theorem in arbitrary universes.
* `PaperLib.Group.ChainColimit.isMulTorsionFree`, `PaperLib.Group.ChainColimit.countable`,
  `PaperLib.Group.exists_countable_torsionFree_twoConjugacyClasses_embedding`:
  Higman--Neumann--Neumann (1949) embedding of any countable torsion-free group into a countable
  nontrivial torsion-free group with two conjugacy classes.
* `PaperLib.Group.smallCancBoolIntRelators_satisfiesSmallCanc`,
  `PaperLib.Group.exists_nonempty_satisfiesSmallCanc_bool_int`,
  `PaperLib.Group.not_exists_injective_zmod2_of_isMulTorsionFree`,
  `PaperLib.Group.exists_countable_torsionFree_twoConjugacyClasses_embedding_int_prod`: explicit
  $C'(1/6)$ factor embedding, `ZMod 2` torsion obstruction, and `ℤ × ℤ` conjugacy witness.

## References

* G. Higman, B. H. Neumann, and H. Neumann, *Embedding theorems for groups*, *J. London Math.
  Soc.* **24** (1949), 247--254.
* B. H. Neumann and H. Neumann, *Embedding theorems for groups*, *J. London Math. Soc.* **34**
  (1959), 465--479.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **89**, Springer-Verlag (1977).
* D. Osin, *Small cancellations over relatively hyperbolic groups and embedding theorems*, *Ann. of
  Math.* (2) **172** (2010), no. 1, 1--39.

## Tags

geometric group theory, HNN extension, small cancellation, torsion-free group, conjugacy classes
-/

public section

universe u

namespace PaperLib

section HNNCountableAndNontrivial

/-- Any HNN extension `HNNExtension G A B φ` of a countable group `G` is countable. -/
theorem HNNExtension.countable {G : Type u} [Group G] [Countable G]
    {A B : Subgroup G} {φ : A ≃* B} : Countable (_root_.HNNExtension G A B φ) := by
  let f : FreeGroup (Option G) →* _root_.HNNExtension G A B φ :=
    FreeGroup.lift fun x ↦ match x with
      | none => _root_.HNNExtension.t
      | some g => _root_.HNNExtension.of g
  have hf_surj : Function.Surjective f := fun x ↦ by
    induction x using _root_.HNNExtension.induction_on with
    | of g => exact ⟨FreeGroup.of (some g), by simp [f]⟩
    | t => exact ⟨FreeGroup.of none, by simp [f]⟩
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨w₁, hw₁⟩ := ih₁
      obtain ⟨w₂, hw₂⟩ := ih₂
      exact ⟨w₁ * w₂, by rw [map_mul, hw₁, hw₂]⟩
    | inv _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨w⁻¹, by rw [map_inv, hw]⟩
  let g : List (Option G × Bool) → _root_.HNNExtension G A B φ := fun L ↦ f (FreeGroup.mk L)
  have hg_surj : Function.Surjective g := fun x ↦ by
    obtain ⟨w, rfl⟩ := hf_surj x
    obtain ⟨L, rfl⟩ := Quot.mk_surjective w
    exact ⟨L, by simp [g, FreeGroup.quot_mk_eq_mk]⟩
  exact hg_surj.countable

/-- Every HNN extension `HNNExtension G A B φ` is nontrivial because the stable letter `t` is
not equal to `1`. -/
theorem HNNExtension.nontrivial {G : Type u} [Group G] {A B : Subgroup G} {φ : A ≃* B} :
    Nontrivial (_root_.HNNExtension G A B φ) := by
  let π : _root_.HNNExtension G A B φ →* Multiplicative ℤ :=
    _root_.HNNExtension.lift 1 (Multiplicative.ofAdd (1 : ℤ)) fun _ ↦ by simp
  have ht : (_root_.HNNExtension.t : _root_.HNNExtension G A B φ) ≠ 1 := fun h ↦ by
    have h1 : π _root_.HNNExtension.t = π 1 := congrArg π h
    rw [_root_.HNNExtension.lift_t, MonoidHom.map_one] at h1
    exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) h1
  exact ⟨⟨_root_.HNNExtension.t, 1, ht⟩⟩

end HNNCountableAndNontrivial

namespace Group

open _root_.Group

/-! ### 1. Shift-Wreath Torsion-Free Preservation and 2-Generator Embedding -/

section ShiftWreathTorsionFree

private lemma pi_isMulTorsionFree {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (htf : ∀ i, IsMulTorsionFree (G i)) : IsMulTorsionFree (∀ i, G i) :=
  IsMulTorsionFree.of_not_isOfFinOrder fun f hf hfin ↦
    hf (funext fun i ↦ by let _ := htf i; exact (hfin.apply i).eq_one')

private lemma mult_int_isMulTorsionFree : IsMulTorsionFree (Multiplicative ℤ) :=
  IsMulTorsionFree.of_not_isOfFinOrder fun x hx hfin ↦ by
    obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hadd : (n : ℤ) * Multiplicative.toAdd x = 0 := by
      simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd hxn
    have hx0 : Multiplicative.toAdd x = 0 :=
      (mul_eq_zero.mp hadd).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
    exact hx (Multiplicative.toAdd.injective hx0)

/-- The unrestricted shift wreath extension `Group.ShiftWreath G` of a torsion-free group `G`
is torsion-free. -/
instance ShiftWreath.instIsMulTorsionFree {G : Type u} [Group G] [IsMulTorsionFree G] :
    IsMulTorsionFree (ShiftWreath G) := by
  let _ : IsMulTorsionFree (ℤ → G) := pi_isMulTorsionFree fun _ ↦ ‹_›
  let _ : IsMulTorsionFree (Multiplicative ℤ) := mult_int_isMulTorsionFree
  exact SemidirectProduct.isMulTorsionFree

/-- **Torsion-Free B. H. Neumann–H. Neumann Theorem**: every countable torsion-free group `C`
embeds injectively into a two-generated torsion-free group `H` in the same universe. -/
theorem exists_twoGen_torsionFree_embedding (C : Type u) [Group C] [Countable C]
    [IsMulTorsionFree C] :
    ∃ (H : Type u) (_ : Group H) (h₀ h₁ : H) (e : C →* H),
      Subgroup.closure ({h₀, h₁} : Set H) = ⊤ ∧ IsMulTorsionFree H ∧ Function.Injective e := by
  obtain ⟨c, hc_surj⟩ := exists_surjective_nat C
  obtain ⟨ι, s, u, hι, hc_mem⟩ := exists_injective_shiftWreath_and_two_generators_of_seq c
  let L : Subgroup (ShiftWreath (ShiftWreath C)) := Subgroup.closure ({s, u} : Set _)
  have hmem : ∀ x : C, ι x ∈ L := fun x ↦ by
    obtain ⟨n, rfl⟩ := hc_surj x
    exact hc_mem n
  let h₀ : L := ⟨s, Subgroup.subset_closure (by simp)⟩
  let h₁ : L := ⟨u, Subgroup.subset_closure (by simp)⟩
  let e : C →* L := ι.codRestrict L hmem
  let K : Subgroup L := Subgroup.closure ({h₀, h₁} : Set L)
  have hle : L ≤ K.map L.subtype := (Subgroup.closure_le (K.map L.subtype)).mpr fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact ⟨h₀, Subgroup.subset_closure (Set.mem_insert h₀ {h₁}), rfl⟩
    · rw [Set.mem_singleton_iff.mp hz']
      exact ⟨h₁, Subgroup.subset_closure (Set.mem_insert_of_mem h₀ rfl), rfl⟩
  have htop : K = ⊤ := (Subgroup.eq_top_iff' K).mpr fun x ↦ by
    obtain ⟨y, hyK, hyx⟩ := hle x.2
    exact Subtype.ext hyx ▸ hyK
  exact ⟨L, inferInstance, h₀, h₁, e, htop, L.subtype_injective.isMulTorsionFree L.subtype,
    fun _ _ h ↦ hι (congrArg Subtype.val h)⟩

end ShiftWreathTorsionFree

/-! ### 2. Cyclic-Subgroup HNN Conjugation Extension -/

section CyclicHNN

/-- Any nontrivial cyclic subgroup `Subgroup.zpowers x` of a torsion-free group `K` is isomorphic
to `Multiplicative ℤ` via the canonical generator map sending `⟨x, _⟩` to `Multiplicative.ofAdd 1`.
-/
noncomputable def zpowersMulEquivOfIsMulTorsionFree {K : Type u} [Group K] [IsMulTorsionFree K]
    {x : K} (hx : x ≠ 1) : Subgroup.zpowers x ≃* Multiplicative ℤ :=
  let f : Multiplicative ℤ →* Subgroup.zpowers x :=
    (zpowersHom K x).codRestrict (Subgroup.zpowers x) fun n ↦ ⟨n.toAdd, rfl⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    have hpow : zpowersHom K x a = zpowersHom K x b := congrArg Subtype.val hab
    rw [zpowersHom_apply, zpowersHom_apply] at hpow
    exact Multiplicative.toAdd.injective
      ((injective_zpow_iff_not_isOfFinOrder.mpr (not_isOfFinOrder_of_isMulTorsionFree hx)) hpow)
  have hsurj : Function.Surjective f := fun ⟨y, k, hk⟩ ↦
    ⟨Multiplicative.ofAdd k, Subtype.ext (by
      change zpowersHom K x (Multiplicative.ofAdd k) = y
      rw [zpowersHom_apply, toAdd_ofAdd]
      exact hk)⟩
  (MulEquiv.ofBijective f ⟨hinj, hsurj⟩).symm

/-- Applying the inverse of `Group.zpowersMulEquivOfIsMulTorsionFree hx` to `Multiplicative.ofAdd k`
yields `⟨x ^ k, _⟩`. -/
@[simp]
theorem zpowersMulEquivOfIsMulTorsionFree_symm_apply {K : Type u} [Group K] [IsMulTorsionFree K]
    {x : K} (hx : x ≠ 1) (k : ℤ) :
    (zpowersMulEquivOfIsMulTorsionFree hx).symm (Multiplicative.ofAdd k) =
      ⟨x ^ k, Subgroup.zpow_mem_zpowers x k⟩ := by
  rfl

/-- Evaluating `Group.zpowersMulEquivOfIsMulTorsionFree hx` at `⟨x ^ k, _⟩` yields
`Multiplicative.ofAdd k`. -/
@[simp]
theorem zpowersMulEquivOfIsMulTorsionFree_apply_zpow {K : Type u} [Group K] [IsMulTorsionFree K]
    {x : K} (hx : x ≠ 1) (k : ℤ) :
    zpowersMulEquivOfIsMulTorsionFree hx ⟨x ^ k, Subgroup.zpow_mem_zpowers x k⟩ =
      Multiplicative.ofAdd k := by
  rw [← zpowersMulEquivOfIsMulTorsionFree_symm_apply hx k, MulEquiv.apply_symm_apply]

/-- Evaluating `Group.zpowersMulEquivOfIsMulTorsionFree hx` at the generator `⟨x, _⟩` yields
`Multiplicative.ofAdd 1`. -/
@[simp]
theorem zpowersMulEquivOfIsMulTorsionFree_apply_self {K : Type u} [Group K] [IsMulTorsionFree K]
    {x : K} (hx : x ≠ 1) :
    zpowersMulEquivOfIsMulTorsionFree hx ⟨x, Subgroup.mem_zpowers x⟩ =
      Multiplicative.ofAdd 1 := by
  simpa using zpowersMulEquivOfIsMulTorsionFree_apply_zpow hx 1

/-- Canonical group isomorphism `Subgroup.zpowers a ≃* Subgroup.zpowers b` sending `⟨a, _⟩` to
`⟨b, _⟩` for any two non-identity elements `a, b` of a torsion-free group `K`. -/
noncomputable def hnnConjIso {K : Type u} [Group K] [IsMulTorsionFree K] {a b : K}
    (ha : a ≠ 1) (hb : b ≠ 1) : Subgroup.zpowers a ≃* Subgroup.zpowers b :=
  (zpowersMulEquivOfIsMulTorsionFree ha).trans (zpowersMulEquivOfIsMulTorsionFree hb).symm

/-- Definitional unfolding of `PaperLib.Group.hnnConjIso`. -/
theorem hnnConjIso_def {K : Type u} [Group K] [IsMulTorsionFree K] {a b : K}
    (ha : a ≠ 1) (hb : b ≠ 1) :
    hnnConjIso ha hb =
      (zpowersMulEquivOfIsMulTorsionFree ha).trans (zpowersMulEquivOfIsMulTorsionFree hb).symm := by
  rfl

/-- Applying `Group.hnnConjIso ha hb` to `⟨a ^ k, _⟩` yields `⟨b ^ k, _⟩`. -/
@[simp]
theorem hnnConjIso_apply_zpow {K : Type u} [Group K] [IsMulTorsionFree K] {a b : K}
    (ha : a ≠ 1) (hb : b ≠ 1) (k : ℤ) :
    hnnConjIso ha hb ⟨a ^ k, Subgroup.zpow_mem_zpowers a k⟩ =
      ⟨b ^ k, Subgroup.zpow_mem_zpowers b k⟩ := by
  simp [hnnConjIso_def]

/-- Applying `Group.hnnConjIso ha hb` to `⟨a, _⟩` yields `⟨b, _⟩`. -/
@[simp]
theorem hnnConjIso_apply_self {K : Type u} [Group K] [IsMulTorsionFree K] {a b : K}
    (ha : a ≠ 1) (hb : b ≠ 1) :
    hnnConjIso ha hb ⟨a, Subgroup.mem_zpowers a⟩ = ⟨b, Subgroup.mem_zpowers b⟩ := by
  simp [hnnConjIso_def]

/-- In `HNNExtension K (Subgroup.zpowers a) (Subgroup.zpowers b) (hnnConjIso ha hb)`, the images
`HNNExtension.of a` and `HNNExtension.of b` are conjugate (witnessed by the stable letter `t`). -/
theorem isConj_of_hnnConjIso {K : Type u} [Group K] [IsMulTorsionFree K] {a b : K}
    (ha : a ≠ 1) (hb : b ≠ 1) :
    IsConj (HNNExtension.of a : HNNExtension K _ _ (hnnConjIso ha hb)) (HNNExtension.of b) := by
  refine isConj_iff.mpr ⟨HNNExtension.t, ?_⟩
  have h := (HNNExtension.equiv_eq_conj (φ := hnnConjIso ha hb) ⟨a, Subgroup.mem_zpowers a⟩).symm
  simpa [hnnConjIso_apply_self] using h

end CyclicHNN

/-! ### 3. Higman–Neumann–Neumann (1949) Theorem via `Group.ChainColimit` -/

section ChainColimitProperties

/-- A directed chain colimit `Group.ChainColimit tr` of torsion-free groups over a nonempty
linear order is torsion-free. -/
theorem ChainColimit.isMulTorsionFree {ι : Type u} [LinearOrder ι] [Nonempty ι]
    {G : ι → Type u} [∀ i, Group (G i)] {tr : ∀ (i j : ι), i ≤ j → G i →* G j}
    [DirectedSystem G (tr · · ·)] (htf : ∀ i : ι, IsMulTorsionFree (G i)) :
    IsMulTorsionFree (ChainColimit tr) :=
  IsMulTorsionFree.of_not_isOfFinOrder fun x hx hfin ↦ by
    obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    obtain ⟨i, g, rfl⟩ := ChainColimit.exists_iota_eq (tr := tr) x
    have hpow : ChainColimit.iota (tr := tr) i (g ^ n) = 1 := by
      simpa [map_pow] using hxn
    change (⟦⟨i, g ^ n⟩⟧ : DirectLimit G tr) = 1 at hpow
    obtain ⟨j, hij, hj⟩ := (DirectLimit.exists_eq_one (f := tr) ⟨i, g ^ n⟩).mp hpow
    have hgj_pow : (tr i j hij g) ^ n = 1 := by
      simpa [map_pow] using hj
    have hgj : tr i j hij g = 1 :=
      let _ := htf j
      (pow_eq_one_iff_left hn.ne').mp hgj_pow
    exact hx (by rw [← ChainColimit.iota_tr (tr := tr) hij g, hgj, map_one])

/-- A directed chain colimit `Group.ChainColimit tr` of countable groups over a countable nonempty
linear order is countable. -/
theorem ChainColimit.countable {ι : Type u} [LinearOrder ι] [Nonempty ι] [Countable ι]
    {G : ι → Type u} [∀ i, Group (G i)] {tr : ∀ (i j : ι), i ≤ j → G i →* G j}
    [DirectedSystem G (tr · · ·)] (hc : ∀ i : ι, Countable (G i)) :
    Countable (ChainColimit tr) := by
  let _ : ∀ i, Countable (G i) := hc
  let f : (Σ i : ι, G i) → ChainColimit tr := fun p ↦ ChainColimit.iota (tr := tr) p.1 p.2
  have hf : Function.Surjective f := fun x ↦ by
    obtain ⟨i, g, hx⟩ := ChainColimit.exists_iota_eq (tr := tr) x
    exact ⟨⟨i, g⟩, hx⟩
  exact hf.countable

end ChainColimitProperties

section HNNTwoConjugacyClasses

private lemma conjClasses_natCard_eq_two {G : Type u} [Group G] [Nontrivial G]
    (hconj : ∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b) :
    Nat.card (ConjClasses G) = 2 := by
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hne : ConjClasses.mk (1 : G) ≠ ConjClasses.mk g₀ := fun h ↦
    hg₀ (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  refine Nat.card_eq_two_iff.mpr ⟨ConjClasses.mk 1, ConjClasses.mk g₀, hne, ?_⟩
  ext c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
  by_cases hx : x = 1
  · exact Or.inl (by rw [hx])
  · exact Or.inr (ConjClasses.mk_eq_mk_iff_isConj.mpr (hconj x g₀ hx hg₀))

private lemma prod_isMulTorsionFree {A B : Type*} [Group A] [Group B]
    [IsMulTorsionFree A] [IsMulTorsionFree B] : IsMulTorsionFree (A × B) :=
  IsMulTorsionFree.of_not_isOfFinOrder fun _ hx hfin ↦
    hx (Prod.ext (IsOfFinOrder.eq_one' (MonoidHom.isOfFinOrder (MonoidHom.fst A B) hfin))
      (IsOfFinOrder.eq_one' (MonoidHom.isOfFinOrder (MonoidHom.snd A B) hfin)))

private lemma mult_ulift_int_isMulTorsionFree :
    IsMulTorsionFree (Multiplicative (ULift.{u} ℤ)) := by
  let e : Multiplicative (ULift.{u} ℤ) ≃* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x).down
      invFun := fun x ↦ Multiplicative.ofAdd (ULift.up (Multiplicative.toAdd x))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let _ := mult_int_isMulTorsionFree
  exact e.injective.isMulTorsionFree e.toMonoidHom

private structure HNNStage : Type (u + 1) where
  G : Type u
  grp : Group G
  cnt : Countable G
  tf : IsMulTorsionFree G
  nt : Nontrivial G
  enum : ℕ → G
  enum_surj : Function.Surjective enum

private instance instGroupHNNStage (s : HNNStage.{u}) : Group s.G := s.grp

private noncomputable def HNNStage.mk' (G : Type u) [Group G] [Countable G]
    [IsMulTorsionFree G] [Nontrivial G] : HNNStage.{u} :=
  let h := exists_surjective_nat G
  ⟨G, ‹_›, ‹_›, ‹_›, ‹_›, Classical.choose h, Classical.choose_spec h⟩

private inductive HNNLink : HNNStage.{u} → Type (u + 1)
  | base (s : HNNStage.{u}) : HNNLink s
  | step {s₀ s₁ : HNNStage.{u}} (prev : HNNLink s₀)
      (hom : s₀.G →* s₁.G) (hinj : Function.Injective hom) : HNNLink s₁

private structure HNNChain : Type (u + 1) where
  top : HNNStage.{u}
  link : HNNLink.{u} top

private def HNNChain.drop (c : HNNChain.{u}) (d : ℕ) : HNNChain.{u} :=
  match d, c with
  | 0, c => c
  | _ + 1, ⟨_, .base s⟩ => ⟨s, .base s⟩
  | d + 1, ⟨_, .step (s₀ := s₀) prev _ _⟩ => HNNChain.drop ⟨s₀, prev⟩ d

private def HNNChain.tr : (c : HNNChain.{u}) → (d : ℕ) → (c.drop d).top.G →* c.top.G
  | _, 0 => .id _
  | ⟨_, .base _⟩, _ + 1 => .id _
  | ⟨_, .step (s₀ := s₀) prev hom _⟩, d + 1 => hom.comp (HNNChain.tr ⟨s₀, prev⟩ d)

private structure HNNStepOut (s₀ : HNNStage.{u}) : Type (u + 1) where
  next : HNNStage.{u}
  hom : s₀.G →* next.G
  hinj : Function.Injective hom

private noncomputable def hnnExtendStep (n : ℕ) (c : HNNChain.{u}) : HNNStepOut c.top :=
  let p := Nat.unpair n
  let s := p.1
  let q := Nat.unpair p.2
  let i := q.1
  let j := q.2
  let d := n - s
  let a : c.top.G := c.tr d ((c.drop d).top.enum i)
  let b : c.top.G := c.tr d ((c.drop d).top.enum j)
  @dite (HNNStepOut c.top) (a ≠ 1 ∧ b ≠ 1) (Classical.propDecidable _)
    (fun h ↦
      let _ := c.top.cnt
      let _ := c.top.tf
      let φ := hnnConjIso h.1 h.2
      let K' := HNNExtension c.top.G (Subgroup.zpowers a) (Subgroup.zpowers b) φ
      have : Countable K' := PaperLib.HNNExtension.countable
      have : IsMulTorsionFree K' := HNNExtension.isMulTorsionFree
      have : Nontrivial K' := PaperLib.HNNExtension.nontrivial
      ⟨HNNStage.mk' K', HNNExtension.of, HNNExtension.of_injective φ⟩)
    (fun _ ↦ ⟨c.top, .id _, Function.injective_id⟩)

private noncomputable def hnnChain (s₀ : HNNStage.{u}) : ℕ → HNNChain.{u}
  | 0 => ⟨s₀, .base s₀⟩
  | n + 1 =>
    let prev := hnnChain s₀ n
    let step := hnnExtendStep n prev
    ⟨step.next, .step prev.link step.hom step.hinj⟩

private noncomputable def hnnStep (s₀ : HNNStage.{u}) (n : ℕ) :
    (hnnChain s₀ n).top.G →* (hnnChain s₀ (n + 1)).top.G :=
  (hnnExtendStep n (hnnChain s₀ n)).hom

private lemma hnnStep_injective (s₀ : HNNStage.{u}) (n : ℕ) :
    Function.Injective (hnnStep s₀ n) :=
  (hnnExtendStep n (hnnChain s₀ n)).hinj

private lemma hnnChain_drop_add (s₀ : HNNStage.{u}) (s d : ℕ) :
    (hnnChain s₀ (s + d)).drop d = hnnChain s₀ s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, hnnChain, HNNChain.drop]
    exact ih

private noncomputable def hnnTrans (s₀ : HNNStage.{u}) (i : ℕ) :
    ∀ {j : ℕ}, i ≤ j → (hnnChain s₀ i).top.G →* (hnnChain s₀ j).top.G
  | 0, h => by
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero h
    exact .id _
  | j + 1, h =>
    if hlt : i ≤ j then (hnnStep s₀ j).comp (hnnTrans s₀ i hlt)
    else by
      obtain rfl : i = j + 1 := by omega
      exact .id _

private lemma hnnTrans_self (s₀ : HNNStage.{u}) (i : ℕ) (x : (hnnChain s₀ i).top.G) :
    hnnTrans s₀ i le_rfl x = x := by
  cases i with
  | zero => rfl
  | succ j =>
    have hnot : ¬ (j + 1 ≤ j) := by omega
    simp [hnnTrans, hnot]

private lemma hnnTrans_succ_right (s₀ : HNNStage.{u}) {i j : ℕ} (hij : i ≤ j)
    (x : (hnnChain s₀ i).top.G) :
    hnnTrans s₀ i (hij.trans (Nat.le_succ j)) x = hnnStep s₀ j (hnnTrans s₀ i hij x) := by
  simp [hnnTrans, hij]

private lemma hnnTrans_comp (s₀ : HNNStage.{u}) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (x : (hnnChain s₀ i).top.G) :
    hnnTrans s₀ j hjk (hnnTrans s₀ i hij x) = hnnTrans s₀ i (hij.trans hjk) x := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (hij.trans hjk)
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    rfl
  | succ k ih =>
    by_cases hjk' : j ≤ k
    · have hik' : i ≤ k := hij.trans hjk'
      rw [hnnTrans_succ_right s₀ hjk', hnnTrans_succ_right s₀ hik', ih hjk']
    · obtain rfl : j = k + 1 := by omega
      rw [hnnTrans_self]

private lemma hnnTrans_injective (s₀ : HNNStage.{u}) {i j : ℕ} (hij : i ≤ j) :
    Function.Injective (hnnTrans s₀ i hij) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact Function.injective_id
  | succ k ih =>
    by_cases hlt : i ≤ k
    · rw [show hnnTrans s₀ i hij = (hnnStep s₀ k).comp (hnnTrans s₀ i hlt) by
        simp [hnnTrans, hlt]]
      exact (hnnStep_injective s₀ k).comp (ih hlt)
    · obtain rfl : i = k + 1 := by omega
      intro x y h
      simpa [hnnTrans_self] using h

private lemma heq_top_enum {c₁ c₂ : HNNChain.{u}} (h : c₁ = c₂) (i : ℕ) :
    HEq (c₁.top.enum i) (c₂.top.enum i) := by
  cases h
  rfl

private lemma heq_drop_enum (s₀ : HNNStage.{u}) (s d i : ℕ) :
    HEq (((hnnChain s₀ (s + d)).drop d).top.enum i) ((hnnChain s₀ s).top.enum i) :=
  heq_top_enum (hnnChain_drop_add s₀ s d) i

private lemma tr_eq_hnnTrans (s₀ : HNNStage.{u}) (s d : ℕ)
    (u : ((hnnChain s₀ (s + d)).drop d).top.G) (v : (hnnChain s₀ s).top.G) (huv : HEq u v) :
    (hnnChain s₀ (s + d)).tr d u = hnnTrans s₀ s (Nat.le_add_right s d) v := by
  induction d with
  | zero =>
    have h0 : u = v := eq_of_heq huv
    subst h0
    dsimp [HNNChain.tr]
    exact (hnnTrans_self s₀ s u).symm
  | succ d ih =>
    change hnnStep s₀ (s + d) ((hnnChain s₀ (s + d)).tr d u) =
      hnnTrans s₀ s (Nat.le_add_right s (d + 1)) v
    rw [ih u huv, ← hnnTrans_succ_right s₀ (Nat.le_add_right s d) v]

private lemma tr_drop_enum_eq (s₀ : HNNStage.{u}) {s n : ℕ} (hsn : s ≤ n) (i : ℕ) :
    (hnnChain s₀ n).tr (n - s) (((hnnChain s₀ n).drop (n - s)).top.enum i) =
      hnnTrans s₀ s hsn ((hnnChain s₀ s).top.enum i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsn
  rw [Nat.add_sub_cancel_left]
  exact tr_eq_hnnTrans s₀ s d _ _ (heq_drop_enum s₀ s d i)

private lemma dite_prop {P : Prop} (d : Decidable P) {α : Sort*} {t : P → α} {e : ¬ P → α}
    (Q : α → Prop) (h : P) (hq : ∀ h' : P, Q (t h')) : Q (@dite α P d t e) := by
  cases d with
  | isTrue h' => exact hq h'
  | isFalse h' => exact absurd h h'

private lemma hnnExtendStep_isConj (n : ℕ) (c : HNNChain.{u}) {a b : c.top.G}
    (ha_eq : c.tr (n - (Nat.unpair n).1)
      ((c.drop (n - (Nat.unpair n).1)).top.enum (Nat.unpair (Nat.unpair n).2).1) = a)
    (hb_eq : c.tr (n - (Nat.unpair n).1)
      ((c.drop (n - (Nat.unpair n).1)).top.enum (Nat.unpair (Nat.unpair n).2).2) = b)
    (ha : a ≠ 1) (hb : b ≠ 1) :
    IsConj ((hnnExtendStep n c).hom a) ((hnnExtendStep n c).hom b) := by
  subst ha_eq; subst hb_eq
  dsimp only [hnnExtendStep]
  refine dite_prop (Classical.propDecidable _)
    (fun S : HNNStepOut c.top ↦ IsConj (S.hom _) (S.hom _)) ⟨ha, hb⟩ fun h' ↦ ?_
  let _ := c.top.tf
  exact isConj_of_hnnConjIso h'.1 h'.2

/-- **Higman–Neumann–Neumann (1949) Embedding Theorem**: every countable torsion-free group
`H : Type u` embeds injectively into a countable, nontrivial, torsion-free group `G : Type u`
having exactly two conjugacy classes. -/
theorem exists_countable_torsionFree_twoConjugacyClasses_embedding (H : Type u) [Group H]
    [Countable H] [IsMulTorsionFree H] :
    ∃ (G : Type u) (_ : Group G) (φ : H →* G),
      Function.Injective φ ∧ Countable G ∧ Nontrivial G ∧ IsMulTorsionFree G ∧
        Nat.card (ConjClasses G) = 2 ∧ ∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b := by
  let H₀ := H × Multiplicative (ULift.{u} ℤ)
  have hcnt_Z : Countable (Multiplicative (ULift.{u} ℤ)) :=
    (Equiv.ulift.trans Multiplicative.toAdd).injective.countable
  have hcnt₀ : Countable H₀ := inferInstance
  have htf₀ : IsMulTorsionFree H₀ := by
    let _ := mult_ulift_int_isMulTorsionFree.{u}
    exact prod_isMulTorsionFree
  have hnt₀ : Nontrivial H₀ :=
    ⟨⟨(1, Multiplicative.ofAdd (ULift.up (1 : ℤ))), 1, fun h ↦ by
      have h1 := congrArg (fun p : H₀ ↦ (Multiplicative.toAdd p.2).down) h
      simp at h1⟩⟩
  let s₀ : HNNStage.{u} := HNNStage.mk' H₀
  let ι₀ : H →* s₀.G := MonoidHom.inl H (Multiplicative (ULift.{u} ℤ))
  have hι₀_inj : Function.Injective ι₀ := Prod.mk_left_injective 1
  let instLO : LinearOrder (ULift.{u} ℕ) := LinearOrder.lift' ULift.down ULift.down_injective
  let _ : LinearOrder (ULift.{u} ℕ) := instLO
  let _ : LE (ULift.{u} ℕ) := instLO.toLE
  have : Countable (ULift.{u} ℕ) := Equiv.ulift.injective.countable
  let Gseq : ULift.{u} ℕ → Type u := fun i ↦ (hnnChain s₀ i.down).top.G
  let tr : ∀ i j : ULift.{u} ℕ, i ≤ j → Gseq i →* Gseq j :=
    fun i j hij ↦ hnnTrans s₀ i.down (j := j.down) (show i.down ≤ j.down from hij)
  have : DirectedSystem Gseq (tr · · ·) :=
    { map_self := fun i x ↦ hnnTrans_self s₀ i.down x
      map_map := fun i j k hij hjk x ↦ hnnTrans_comp s₀ hij hjk x }
  let G := @ChainColimit (ULift.{u} ℕ) instLO Gseq _ tr _
  let φ : H →* G := (@ChainColimit.iota (ULift.{u} ℕ) instLO Gseq _ tr _ _ (ULift.up 0)).comp ι₀
  have hφ_inj : Function.Injective φ :=
    (@ChainColimit.iota_injective (ULift.{u} ℕ) instLO Gseq _ tr _ _
      (fun {i j} hij ↦ hnnTrans_injective s₀ (show i.down ≤ j.down from hij))
      (ULift.up 0)).comp hι₀_inj
  have hG_cnt : Countable G :=
    @ChainColimit.countable (ULift.{u} ℕ) instLO _ _ Gseq _ tr _
      fun i ↦ (hnnChain s₀ i.down).top.cnt
  have hG_tf : IsMulTorsionFree G :=
    @ChainColimit.isMulTorsionFree (ULift.{u} ℕ) instLO _ Gseq _ tr _
      fun i ↦ (hnnChain s₀ i.down).top.tf
  have hG_nt : Nontrivial G := by
    have : Nontrivial (Gseq (ULift.up 0)) := s₀.nt
    exact (@ChainColimit.iota_injective (ULift.{u} ℕ) instLO Gseq _ tr _ _
      (fun {i j} hij ↦ hnnTrans_injective s₀ (show i.down ≤ j.down from hij))
      (ULift.up 0)).nontrivial
  have hG_conj : ∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b := by
    intro a b ha hb
    obtain ⟨⟨s₁⟩, g₁, rfl⟩ := @ChainColimit.exists_iota_eq (ULift.{u} ℕ) instLO Gseq _ tr _ _ a
    obtain ⟨⟨s₂⟩, g₂, rfl⟩ := @ChainColimit.exists_iota_eq (ULift.{u} ℕ) instLO Gseq _ tr _ _ b
    let s := max s₁ s₂
    have hs₁s : instLO.le (ULift.up s₁) (ULift.up s) := le_max_left s₁ s₂
    have hs₂s : instLO.le (ULift.up s₂) (ULift.up s) := le_max_right s₁ s₂
    let a₀ : (hnnChain s₀ s).top.G := hnnTrans s₀ s₁ (le_max_left s₁ s₂) g₁
    let b₀ : (hnnChain s₀ s).top.G := hnnTrans s₀ s₂ (le_max_right s₁ s₂) g₂
    have ha₀_eq : ChainColimit.iota (tr := tr) (ULift.up s) a₀ =
        ChainColimit.iota (tr := tr) (ULift.up s₁) g₁ :=
      ChainColimit.iota_tr (tr := tr) hs₁s g₁
    have hb₀_eq : ChainColimit.iota (tr := tr) (ULift.up s) b₀ =
        ChainColimit.iota (tr := tr) (ULift.up s₂) g₂ :=
      ChainColimit.iota_tr (tr := tr) hs₂s g₂
    have ha₀ : a₀ ≠ 1 := fun h ↦ ha (by rw [← ha₀_eq, h, map_one])
    have hb₀ : b₀ ≠ 1 := fun h ↦ hb (by rw [← hb₀_eq, h, map_one])
    obtain ⟨i, hi⟩ := (hnnChain s₀ s).top.enum_surj a₀
    obtain ⟨j, hj⟩ := (hnnChain s₀ s).top.enum_surj b₀
    let n := Nat.pair s (Nat.pair i j)
    have hsn : s ≤ n := by
      have h := Nat.unpair_left_le n
      simpa [n, Nat.unpair_pair] using h
    let d := n - s
    let a_n : (hnnChain s₀ n).top.G := hnnTrans s₀ s hsn a₀
    let b_n : (hnnChain s₀ n).top.G := hnnTrans s₀ s hsn b₀
    have ha_n_ne : a_n ≠ 1 := fun h ↦
      ha₀ (hnnTrans_injective s₀ hsn (h.trans (map_one _).symm))
    have hb_n_ne : b_n ≠ 1 := fun h ↦
      hb₀ (hnnTrans_injective s₀ hsn (h.trans (map_one _).symm))
    have ha_match : (hnnChain s₀ n).tr d (((hnnChain s₀ n).drop d).top.enum i) = a_n := by
      rw [tr_drop_enum_eq s₀ hsn i, hi]
    have hb_match : (hnnChain s₀ n).tr d (((hnnChain s₀ n).drop d).top.enum j) = b_n := by
      rw [tr_drop_enum_eq s₀ hsn j, hj]
    have hconj_step : IsConj (hnnStep s₀ n a_n) (hnnStep s₀ n b_n) :=
      hnnExtendStep_isConj n (hnnChain s₀ n)
        (by dsimp only [n]; rw [Nat.unpair_pair, Nat.unpair_pair]; exact ha_match)
        (by dsimp only [n]; rw [Nat.unpair_pair, Nat.unpair_pair]; exact hb_match)
        ha_n_ne hb_n_ne
    have hconj_G := (ChainColimit.iota (tr := tr) (ULift.up (n + 1))).map_isConj hconj_step
    have hsn1 : instLO.le (ULift.up s) (ULift.up (n + 1)) := hsn.trans (Nat.le_succ n)
    have hca : ChainColimit.iota (tr := tr) (ULift.up (n + 1)) (hnnStep s₀ n a_n) =
        ChainColimit.iota (tr := tr) (ULift.up s₁) g₁ := by
      rw [← hnnTrans_succ_right s₀ hsn a₀]
      exact (ChainColimit.iota_tr (tr := tr) hsn1 a₀).trans ha₀_eq
    have hcb : ChainColimit.iota (tr := tr) (ULift.up (n + 1)) (hnnStep s₀ n b_n) =
        ChainColimit.iota (tr := tr) (ULift.up s₂) g₂ := by
      rw [← hnnTrans_succ_right s₀ hsn b₀]
      exact (ChainColimit.iota_tr (tr := tr) hsn1 b₀).trans hb₀_eq
    rwa [hca, hcb] at hconj_G
  exact ⟨G, inferInstance, φ, hφ_inj, hG_cnt, hG_nt, hG_tf,
    conjClasses_natCard_eq_two hG_conj, hG_conj⟩

end HNNTwoConjugacyClasses

/-! ### 4. Explicit Nonempty Small-Cancellation $C'(1/6)$ Relator Witness -/

section SmallCancellationWitness

open Monoid (CoprodI)
open Monoid.CoprodI

private abbrev BoolInt : Bool → Type := fun _ ↦ Multiplicative ℤ

private def w0List : List (Σ _ : Bool, Multiplicative ℤ) :=
  [ ⟨true, Multiplicative.ofAdd 1⟩, ⟨false, Multiplicative.ofAdd 1⟩,
    ⟨true, Multiplicative.ofAdd 2⟩, ⟨false, Multiplicative.ofAdd 2⟩,
    ⟨true, Multiplicative.ofAdd 3⟩, ⟨false, Multiplicative.ofAdd 3⟩,
    ⟨true, Multiplicative.ofAdd 4⟩, ⟨false, Multiplicative.ofAdd 4⟩,
    ⟨true, Multiplicative.ofAdd 5⟩, ⟨false, Multiplicative.ofAdd 5⟩,
    ⟨true, Multiplicative.ofAdd 6⟩, ⟨false, Multiplicative.ofAdd 6⟩,
    ⟨true, Multiplicative.ofAdd 7⟩, ⟨false, Multiplicative.ofAdd 7⟩ ]

private def w0Word : Word BoolInt where
  toList := w0List
  ne_one := by decide
  chain_ne := by
    simp only [w0List, List.isChain_cons_cons, List.isChain_singleton, ne_eq]
    decide

/-- Explicit 14-letter cyclically reduced relator word
$a^1 b^1 a^2 b^2 \cdots a^7 b^7$ in `Monoid.CoprodI (fun _ : Bool ↦ Multiplicative ℤ)`. -/
noncomputable def smallCancBoolIntWord : CoprodI (fun _ : Bool ↦ Multiplicative ℤ) :=
  of (i := true) (Multiplicative.ofAdd 1) * of (i := false) (Multiplicative.ofAdd 1) *
  of (i := true) (Multiplicative.ofAdd 2) * of (i := false) (Multiplicative.ofAdd 2) *
  of (i := true) (Multiplicative.ofAdd 3) * of (i := false) (Multiplicative.ofAdd 3) *
  of (i := true) (Multiplicative.ofAdd 4) * of (i := false) (Multiplicative.ofAdd 4) *
  of (i := true) (Multiplicative.ofAdd 5) * of (i := false) (Multiplicative.ofAdd 5) *
  of (i := true) (Multiplicative.ofAdd 6) * of (i := false) (Multiplicative.ofAdd 6) *
  of (i := true) (Multiplicative.ofAdd 7) * of (i := false) (Multiplicative.ofAdd 7)

/-- Definitional unfolding of `PaperLib.Group.smallCancBoolIntWord`. -/
theorem smallCancBoolIntWord_def :
    smallCancBoolIntWord =
      of (i := true) (Multiplicative.ofAdd 1) * of (i := false) (Multiplicative.ofAdd 1) *
      of (i := true) (Multiplicative.ofAdd 2) * of (i := false) (Multiplicative.ofAdd 2) *
      of (i := true) (Multiplicative.ofAdd 3) * of (i := false) (Multiplicative.ofAdd 3) *
      of (i := true) (Multiplicative.ofAdd 4) * of (i := false) (Multiplicative.ofAdd 4) *
      of (i := true) (Multiplicative.ofAdd 5) * of (i := false) (Multiplicative.ofAdd 5) *
      of (i := true) (Multiplicative.ofAdd 6) * of (i := false) (Multiplicative.ofAdd 6) *
      of (i := true) (Multiplicative.ofAdd 7) * of (i := false) (Multiplicative.ofAdd 7) := by
  rfl

/-- Explicit nonempty symmetrized $C'(1/6)$ relator set
`Monoid.CoprodI.symmetrizedClosure {smallCancBoolIntWord}` over `Bool → Multiplicative ℤ`. -/
noncomputable def smallCancBoolIntRelators :
    Set (CoprodI (fun _ : Bool ↦ Multiplicative ℤ)) :=
  symmetrizedClosure {smallCancBoolIntWord}

/-- Definitional unfolding of `PaperLib.Group.smallCancBoolIntRelators`. -/
theorem smallCancBoolIntRelators_def :
    smallCancBoolIntRelators = symmetrizedClosure {smallCancBoolIntWord} := by
  rfl

private def rot14 (b : Bool) (k : Fin 14) : List (Σ _ : Bool, Multiplicative ℤ) :=
  let base := if b then w0Word.inv.toList else w0Word.toList
  base.drop k.1 ++ base.take k.1

private lemma rot14_length (b : Bool) (k : Fin 14) : (rot14 b k).length = 14 := by
  fin_cases k <;> cases b <;> decide

private lemma rot14_ne_one (b : Bool) (k : Fin 14) : ∀ l ∈ rot14 b k, l.2 ≠ 1 := by
  fin_cases k <;> cases b <;> decide

private lemma rot14_chain (b : Bool) (k : Fin 14) :
    (rot14 b k).IsChain (fun x y ↦ x.1 ≠ y.1) := by
  fin_cases k <;> cases b <;>
    simp [rot14, w0Word, w0List, Word.inv_toList, List.isChain_cons_cons]

private lemma rot14_head_last_ne (b : Bool) (k : Fin 14) :
    ∀ x ∈ (rot14 b k).head?, ∀ y ∈ (rot14 b k).getLast?, x.1 ≠ y.1 := by
  fin_cases k <;> cases b <;> decide

private lemma rot14_second_inj :
    ∀ (b₁ b₂ : Bool) (k₁ k₂ : Fin 14),
      (rot14 b₁ k₁)[1]? = (rot14 b₂ k₂)[1]? → b₁ = b₂ ∧ k₁ = k₂ := by
  decide

private noncomputable def rot14Word (b : Bool) (k : Fin 14) : Word BoolInt where
  toList := rot14 b k
  ne_one := rot14_ne_one b k
  chain_ne := rot14_chain b k

private lemma smallCancBoolIntWord_eq_rot14 :
    smallCancBoolIntWord = (rot14Word false 0).prod := by
  simp [smallCancBoolIntWord, rot14Word, rot14, w0Word, w0List, Word.prod, mul_assoc]

private lemma smallCancBoolIntWord_inv_eq_rot14 :
    smallCancBoolIntWord⁻¹ = (rot14Word true 0).prod := by
  rw [smallCancBoolIntWord_eq_rot14, ← Word.prod_inv]
  rfl

private lemma rot14Word_isCyclicallyReduced (b : Bool) (k : Fin 14) :
    IsCyclicallyReduced (rot14Word b k).prod := by
  right
  simpa [rot14Word] using rot14_head_last_ne b k

private lemma rot14Word_conj_head (b : Bool) (k : Fin 14) :
    ∃ (i : Bool) (g : Multiplicative ℤ) (t : List (Σ _ : Bool, Multiplicative ℤ)),
      (rot14Word b k).toList = ⟨i, g⟩ :: t ∧ t ≠ [] ∧
      (of (i := i) g : CoprodI BoolInt)⁻¹ * (rot14Word b k).prod * of (i := i) g =
        (rot14Word b ⟨(k.1 + 1) % 14, Nat.mod_lt _ (by decide)⟩).prod := by
  have hlist : ∃ (i : Bool) (g : Multiplicative ℤ) (t : List (Σ _ : Bool, Multiplicative ℤ)),
      rot14 b k = ⟨i, g⟩ :: t ∧ t ≠ [] ∧
      t ++ [⟨i, g⟩] = rot14 b ⟨(k.1 + 1) % 14, Nat.mod_lt _ (by decide)⟩ := by
    fin_cases k <;> cases b <;> exact ⟨_, _, _, rfl, List.cons_ne_nil _ _, rfl⟩
  obtain ⟨i, g, t, ht_eq, ht_ne, hrot⟩ := hlist
  refine ⟨i, g, t, ht_eq, ht_ne, ?_⟩
  have hw1 : (rot14Word b k).prod =
      of (i := i) g * (t.map fun l ↦ (of (i := l.1) l.2 : CoprodI BoolInt)).prod := by
    simp [Word.prod, rot14Word, ht_eq]
  have hw2 : (rot14Word b ⟨(k.1 + 1) % 14, Nat.mod_lt _ (by decide)⟩).prod =
      (t.map fun l ↦ (of (i := l.1) l.2 : CoprodI BoolInt)).prod * of (i := i) g := by
    simp [Word.prod, rot14Word, ← hrot]
  rw [hw1, hw2]
  group

private lemma rot14Word_conj_last (b : Bool) (k : Fin 14) :
    ∃ (i : Bool) (g : Multiplicative ℤ) (init : List (Σ _ : Bool, Multiplicative ℤ)),
      (rot14Word b k).toList = init ++ [⟨i, g⟩] ∧ init ≠ [] ∧
      of (i := i) g * (rot14Word b k).prod * (of (i := i) g : CoprodI BoolInt)⁻¹ =
        (rot14Word b ⟨(k.1 + 13) % 14, Nat.mod_lt _ (by decide)⟩).prod := by
  have hlist : ∃ (i : Bool) (g : Multiplicative ℤ) (init : List (Σ _ : Bool, Multiplicative ℤ)),
      rot14 b k = init ++ [⟨i, g⟩] ∧ init ≠ [] ∧
      ⟨i, g⟩ :: init = rot14 b ⟨(k.1 + 13) % 14, Nat.mod_lt _ (by decide)⟩ := by
    fin_cases k <;> cases b <;> exact ⟨_, _, _, rfl, List.cons_ne_nil _ _, rfl⟩
  obtain ⟨i, g, init, hinit_eq, hinit_ne, hrot⟩ := hlist
  refine ⟨i, g, init, hinit_eq, hinit_ne, ?_⟩
  have hw1 : (rot14Word b k).prod =
      (init.map fun l ↦ (of (i := l.1) l.2 : CoprodI BoolInt)).prod * of (i := i) g := by
    simp [Word.prod, rot14Word, hinit_eq]
  have hw2 : (rot14Word b ⟨(k.1 + 13) % 14, Nat.mod_lt _ (by decide)⟩).prod =
      of (i := i) g * (init.map fun l ↦ (of (i := l.1) l.2 : CoprodI BoolInt)).prod := by
    simp [Word.prod, rot14Word, ← hrot]
  rw [hw1, hw2]
  group

private lemma append_word_toWord {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    (u v : CoprodI H) (h : ∀ a ∈ (toWord u).toList.getLast?, ∀ b ∈ (toWord v).toList.head?,
      a.1 ≠ b.1) :
    (toWord (u * v)).toList = (toWord u).toList ++ (toWord v).toList := by
  let wd : Word H :=
    { toList := (toWord u).toList ++ (toWord v).toList
      ne_one := fun l hl ↦ (List.mem_append.mp hl).elim
        ((toWord u).ne_one l) ((toWord v).ne_one l)
      chain_ne := List.IsChain.append (toWord u).chain_ne (toWord v).chain_ne h }
  have hprod : wd.prod = u * v := by
    rw [← prod_toWord u, ← prod_toWord v]
    simp [wd, Word.prod]
  rw [toWord_eq_iff.mpr hprod]

private lemma not_weaklyCyclicallyReduced_sandwich {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    {u w : CoprodI H} (hu : u ≠ 1) (hw : 2 ≤ wordLen w)
    (h1 : ∀ a ∈ (toWord u).toList.getLast?, ∀ b ∈ (toWord w).toList.head?, a.1 ≠ b.1)
    (h2 : ∀ a ∈ (toWord w).toList.getLast?, ∀ b ∈ (toWord u⁻¹).toList.head?, a.1 ≠ b.1) :
    ¬ IsWeaklyCyclicallyReduced (u * w * u⁻¹) := by
  have hw1 : (toWord (u * w)).toList = (toWord u).toList ++ (toWord w).toList :=
    append_word_toWord u w h1
  have hlast_uw : (toWord (u * w)).toList.getLast? = (toWord w).toList.getLast? := by
    rw [hw1, List.getLast?_append_of_ne_nil]
    intro hnil
    have h0 : wordLen w = 0 := by rw [wordLen_def, hnil]; rfl
    omega
  have hw2 : (toWord (u * w * u⁻¹)).toList =
      ((toWord u).toList ++ (toWord w).toList) ++ (toWord u⁻¹).toList := by
    rw [append_word_toWord (u * w) u⁻¹ (by rwa [hlast_uw]), hw1]
  have hne_u : (toWord u).toList ≠ [] := fun hnil ↦
    hu (wordLen_eq_zero_iff.mp (by rw [wordLen_def, hnil]; rfl))
  obtain ⟨f₀, t₀, hft₀⟩ := List.exists_cons_of_ne_nil hne_u
  have hf₀_head : f₀ ∈ (toWord (u * w * u⁻¹)).toList.head? := by simp [hw2, hft₀]
  have hf₀_last : (⟨f₀.1, f₀.2⁻¹⟩ : Σ i, H i) ∈ (toWord (u * w * u⁻¹)).toList.getLast? := by
    rw [hw2, toWord_inv, Word.inv_toList, hft₀, List.map_cons, List.reverse_cons,
      ← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  have hgt1 : 1 < wordLen (u * w * u⁻¹) := by
    rw [wordLen_def, hw2]
    have hlu : 1 ≤ (toWord u).toList.length := List.length_pos_of_ne_nil hne_u
    have hlinv : 1 ≤ (toWord u⁻¹).toList.length := by
      have hli : 1 ≤ wordLen u⁻¹ := by rw [wordLen_inv]; exact hlu
      rwa [wordLen_def] at hli
    simp only [List.length_append]
    change _ < _ + wordLen w + _
    omega
  rintro (hle | hsr)
  · omega
  · exact hsr ⟨f₀.1, f₀.2⁻¹⟩ hf₀_last f₀ hf₀_head (by rw [← map_mul, inv_mul_cancel, map_one])

private lemma conj_sandwich_absurd {u' : CoprodI BoolInt} (hu'1 : u' ≠ 1)
    {b : Bool} {k : Fin 14} {j : Bool} {g c : Multiplicative ℤ}
    {t : List (Σ _ : Bool, Multiplicative ℤ)}
    (hrot : (rot14Word b k).toList = ⟨j, g⟩ :: t) (ht_ne : t ≠ [])
    (hc1 : c ≠ 1) (hcg : c * g ≠ 1)
    (hu'_last_ne : ∀ x ∈ (toWord u').toList.getLast?, x.1 ≠ j)
    (hwcr : IsWeaklyCyclicallyReduced
      (u' * (of (i := j) c * (rot14Word b k).prod * (of (i := j) c)⁻¹) * u'⁻¹)) : False := by
  have hw'_res := toWord_conj_of_same_factor (rot14Word_isCyclicallyReduced b k)
    (by rw [toWord_prod]; exact hrot) ht_ne hc1 hcg
  have hw'_len : 2 ≤ wordLen (of (i := j) c * (rot14Word b k).prod * (of (i := j) c)⁻¹) := by
    rw [wordLen_def, hw'_res.1]
    simp
  have hleft : ∀ x ∈ (toWord u').toList.getLast?,
      ∀ y ∈ (toWord (of (i := j) c * (rot14Word b k).prod * (of (i := j) c)⁻¹)).toList.head?,
      x.1 ≠ y.1 := by
    intro x hx y hy
    rw [hw'_res.1] at hy
    have hy' : y = ⟨j, c * g⟩ := by simpa [eq_comm] using hy
    subst hy'
    exact hu'_last_ne x hx
  have hright : ∀ x ∈
        (toWord (of (i := j) c * (rot14Word b k).prod * (of (i := j) c)⁻¹)).toList.getLast?,
      ∀ y ∈ (toWord u'⁻¹).toList.head?, x.1 ≠ y.1 := by
    intro x hx y hy
    rw [hw'_res.1, List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _
      (List.cons_ne_nil _ _)), List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
    have hx' : x = ⟨j, c⁻¹⟩ := by simpa [eq_comm] using hx
    subst hx'
    rw [toWord_inv, Word.inv_toList, List.head?_reverse, List.getLast?_map, Option.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact (hu'_last_ne z hz).symm
  exact not_weaklyCyclicallyReduced_sandwich hu'1 hw'_len hleft hright hwcr

private lemma classify_weaklyCyclicallyReduced_conj (n : ℕ) (u : CoprodI BoolInt)
    (hun : wordLen u ≤ n) (b : Bool) (k : Fin 14)
    (hwcr : IsWeaklyCyclicallyReduced (u * (rot14Word b k).prod * u⁻¹)) :
    ∃ (b' : Bool) (k' : Fin 14) (i : Bool) (g c : Multiplicative ℤ)
      (t : List (Σ _ : Bool, Multiplicative ℤ)),
      (rot14Word b' k').toList = ⟨i, g⟩ :: t ∧ t ≠ [] ∧ c * g ≠ 1 ∧
      u * (rot14Word b k).prod * u⁻¹ =
        of (i := i) c * (rot14Word b' k').prod * (of (i := i) c)⁻¹ := by
  induction n generalizing u b k with
  | zero =>
    have hu1 : u = 1 := wordLen_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hun)
    subst hu1
    obtain ⟨i, g, t, ht_eq, ht_ne, _⟩ := rot14Word_conj_head b k
    have hg1 : g ≠ 1 := (rot14Word b k).ne_one ⟨i, g⟩ (by simp [ht_eq])
    exact ⟨b, k, i, g, 1, t, ht_eq, ht_ne, by simpa using hg1, by simp⟩
  | succ m ih =>
    by_cases hum : wordLen u ≤ m
    · exact ih u hum b k hwcr
    · have hlen_u : wordLen u = m + 1 := by omega
      have hne_u : (toWord u).toList ≠ [] := fun hnil ↦ by
        have h0 : wordLen u = 0 := by rw [wordLen_def, hnil]; rfl
        omega
      let init := (toWord u).toList.dropLast
      let last := (toWord u).toList.getLast hne_u
      have hsplit : (toWord u).toList = init ++ [last] :=
        (List.dropLast_append_getLast hne_u).symm
      obtain ⟨u', v_last, hu'_list, hv_list, hu_prod, hlen_split⟩ :=
        wordLen_append_of_word (wd := toWord u) hsplit
      rw [prod_toWord] at hu_prod hlen_split
      have hv_prod : v_last = of (i := last.1) last.2 := by
        rw [← prod_toWord v_last]
        simp [Word.prod, hv_list]
      have hlast_ne1 : last.2 ≠ 1 := (toWord u).ne_one last (by simp [hsplit])
      have hv_len : wordLen v_last = 1 := by rw [hv_prod, wordLen_of_ne_one hlast_ne1]
      have hu'_len : wordLen u' ≤ m := by omega
      have hu'_last_ne : ∀ x ∈ (toWord u').toList.getLast?, x.1 ≠ last.1 := fun x hx ↦ by
        have hch : (init ++ [last]).IsChain (fun a b ↦ a.1 ≠ b.1) :=
          hsplit ▸ (toWord u).chain_ne
        rw [hu'_list] at hx
        exact (List.isChain_append.mp hch).2.2 x hx last (by simp)
      obtain ⟨i₀, g₀, t₀, hrot_hd, ht₀_ne, hrot_fwd⟩ := rot14Word_conj_head b k
      obtain ⟨i₁, g₁, init₁, hrot_lst, _, hrot_bwd⟩ := rot14Word_conj_last b k
      have hi₀₁ : i₀ ≠ i₁ := by
        dsimp only [rot14Word] at hrot_hd hrot_lst
        exact rot14_head_last_ne b k ⟨i₀, g₀⟩ (by rw [hrot_hd]; rfl) ⟨i₁, g₁⟩
          (by rw [hrot_lst, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
      have hconj_eq : u * (rot14Word b k).prod * u⁻¹ =
          u' * (of (i := last.1) last.2 * (rot14Word b k).prod * (of (i := last.1) last.2)⁻¹) *
            u'⁻¹ := by
        rw [hu_prod, hv_prod]; group
      rw [hconj_eq] at hwcr ⊢
      by_cases hdir : last.1 = i₀
      · rcases last with ⟨j, d⟩
        dsimp only at hdir; subst hdir
        by_cases hdg : d * g₀ = 1
        · let k' : Fin 14 := ⟨(k.1 + 1) % 14, Nat.mod_lt _ (by decide)⟩
          have hstep_rot :
              of (i := j) d * (rot14Word b k).prod * (of (i := j) d)⁻¹ =
                (rot14Word b k').prod := by
            rw [eq_inv_of_mul_eq_one_left hdg, map_inv, inv_inv]; exact hrot_fwd
          rw [hstep_rot] at hwcr ⊢
          exact ih u' hu'_len b k' hwcr
        · by_cases hu'1 : u' = 1
          · subst hu'1; exact ⟨b, k, j, g₀, d, t₀, hrot_hd, ht₀_ne, hdg, by simp⟩
          · exact False.elim
              (conj_sandwich_absurd hu'1 hrot_hd ht₀_ne hlast_ne1 hdg hu'_last_ne hwcr)
      · have hdir1 : last.1 = i₁ := by
          revert hdir hi₀₁
          cases last.1 <;> cases i₀ <;> cases i₁ <;> decide
        rcases last with ⟨j, d⟩
        dsimp only at hdir1; subst hdir1
        let k' : Fin 14 := ⟨(k.1 + 13) % 14, Nat.mod_lt _ (by decide)⟩
        have hrot_inv : (rot14Word b k).prod =
            (of (i := j) g₁ : CoprodI BoolInt)⁻¹ * (rot14Word b k').prod * of (i := j) g₁ := by
          rw [← hrot_bwd]; group
        let c := d * g₁⁻¹
        have hconj_shift :
            of (i := j) d * (rot14Word b k).prod * (of (i := j) d)⁻¹ =
              of (i := j) c * (rot14Word b k').prod * (of (i := j) c)⁻¹ := by
          rw [hrot_inv]; simp only [c, map_mul, map_inv]; group
        rw [hconj_shift] at hwcr ⊢
        by_cases hc1 : c = 1
        · rw [hc1, map_one, inv_one, one_mul, mul_one] at hwcr ⊢
          exact ih u' hu'_len b k' hwcr
        · obtain ⟨i', g', t', hrot'_hd, ht'_ne, _⟩ := rot14Word_conj_head b k'
          have h1 : rot14 b k' = ⟨j, g₁⟩ :: init₁ := by
            have hlist : ∃ (i : Bool) (g : Multiplicative ℤ)
                (init : List (Σ _ : Bool, Multiplicative ℤ)),
                rot14 b k = init ++ [⟨i, g⟩] ∧
                ⟨i, g⟩ :: init = rot14 b ⟨(k.1 + 13) % 14, Nat.mod_lt _ (by decide)⟩ := by
              fin_cases k <;> cases b <;> exact ⟨_, _, _, rfl, rfl⟩
            obtain ⟨i'', g'', init'', h_eq, h_rot⟩ := hlist
            have hsame : init₁ ++ [⟨j, g₁⟩] = init'' ++ [⟨i'', g''⟩] := by
              change (rot14Word b k).toList = init₁ ++ [⟨j, g₁⟩] at hrot_lst
              dsimp only [rot14Word] at hrot_lst
              rw [← hrot_lst, h_eq]
            have hlast := congrArg List.getLast? hsame
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, Option.some.injEq] at hlast
            have hlen := congrArg List.length hsame
            simp only [List.length_append, List.length_singleton] at hlen
            have hinit := List.append_inj_left hsame (by omega)
            rw [← h_rot, ← hlast, ← hinit]
          have h2 : rot14 b k' = ⟨i', g'⟩ :: t' := hrot'_hd
          rw [h1] at h2
          have hhd := List.cons.inj h2
          have hi_eq : i' = j := congrArg Sigma.fst hhd.1.symm
          subst hi_eq
          have hg_eq : g₁ = g' := eq_of_heq (Sigma.mk.inj_iff.mp hhd.1).2
          have hcg' : c * g' ≠ 1 := by simpa [c, ← hg_eq, mul_assoc] using hlast_ne1
          by_cases hu'1 : u' = 1
          · subst hu'1
            exact ⟨b, k', i', g', c, t', hrot'_hd, ht'_ne, hcg', by simp⟩
          · exact False.elim
              (conj_sandwich_absurd hu'1 hrot'_hd ht'_ne hc1 hcg' hu'_last_ne hwcr)

private lemma classify_relator {r : CoprodI BoolInt} (hr : r ∈ smallCancBoolIntRelators) :
    ∃ (b : Bool) (k : Fin 14) (i : Bool) (g c : Multiplicative ℤ)
      (t : List (Σ _ : Bool, Multiplicative ℤ)),
      (rot14Word b k).toList = ⟨i, g⟩ :: t ∧ t.length = 13 ∧ c * g ≠ 1 ∧
      r = of (i := i) c * (rot14Word b k).prod * (of (i := i) c)⁻¹ ∧
      (toWord r).toList.take 2 = [⟨i, c * g⟩, t[0]!] := by
  rw [smallCancBoolIntRelators_def, mem_symmetrizedClosure_iff] at hr
  obtain ⟨hwcr, w, hw, u, rfl | rfl⟩ := hr <;>
    obtain rfl : w = smallCancBoolIntWord := Set.mem_singleton_iff.mp hw
  · rw [smallCancBoolIntWord_eq_rot14] at hwcr ⊢
    obtain ⟨b, k, i, g, c, t, hlist, ht_ne, hcg, heq⟩ :=
      classify_weaklyCyclicallyReduced_conj (wordLen u) u le_rfl false 0 hwcr
    have ht_len : t.length = 13 := by
      have h14 := rot14_length b k
      change (rot14Word b k).toList.length = 14 at h14
      rw [hlist, List.length_cons] at h14
      omega
    refine ⟨b, k, i, g, c, t, hlist, ht_len, hcg, heq, ?_⟩
    rw [heq]
    by_cases hc1 : c = 1
    · rw [hc1, map_one, inv_one, one_mul, mul_one, toWord_prod, hlist]
      rcases t with _ | ⟨x, t'⟩
      · simp at ht_len
      · simp
    · have hres := (toWord_conj_of_same_factor (rot14Word_isCyclicallyReduced b k)
        (by rw [toWord_prod]; exact hlist) ht_ne hc1 hcg).1
      rw [hres]
      rcases t with _ | ⟨x, t'⟩
      · simp at ht_len
      · simp
  · rw [smallCancBoolIntWord_inv_eq_rot14] at hwcr ⊢
    obtain ⟨b, k, i, g, c, t, hlist, ht_ne, hcg, heq⟩ :=
      classify_weaklyCyclicallyReduced_conj (wordLen u) u le_rfl true 0 hwcr
    have ht_len : t.length = 13 := by
      have h14 := rot14_length b k
      change (rot14Word b k).toList.length = 14 at h14
      rw [hlist, List.length_cons] at h14
      omega
    refine ⟨b, k, i, g, c, t, hlist, ht_len, hcg, heq, ?_⟩
    rw [heq]
    by_cases hc1 : c = 1
    · rw [hc1, map_one, inv_one, one_mul, mul_one, toWord_prod, hlist]
      rcases t with _ | ⟨x, t'⟩
      · simp at ht_len
      · simp
    · have hres := (toWord_conj_of_same_factor (rot14Word_isCyclicallyReduced b k)
        (by rw [toWord_prod]; exact hlist) ht_ne hc1 hcg).1
      rw [hres]
      rcases t with _ | ⟨x, t'⟩
      · simp at ht_len
      · simp

private lemma relator_wordLen_ge_14 {r : CoprodI BoolInt}
    (hr : r ∈ smallCancBoolIntRelators) : 14 ≤ wordLen r := by
  obtain ⟨b, k, i, g, c, t, hlist, ht_len, hcg, rfl, _⟩ := classify_relator hr
  by_cases hc1 : c = 1
  · rw [hc1, map_one, inv_one, one_mul, mul_one, wordLen_def, toWord_prod, hlist]
    simp [ht_len]
  · have ht_ne : t ≠ [] := by intro h; simp [h] at ht_len
    have hres := (toWord_conj_of_same_factor (rot14Word_isCyclicallyReduced b k)
      (by rw [toWord_prod]; exact hlist) ht_ne hc1 hcg).1
    rw [wordLen_def, hres]
    simp [ht_len]

private lemma take_two_semiReduced {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    {u v : CoprodI H} (hsr : IsSemiReduced u v) (hu : 3 ≤ wordLen u) :
    (toWord (u * v)).toList.take 2 = (toWord u).toList.take 2 := by
  have hne_u : (toWord u).toList ≠ [] := fun hnil ↦ by
    have : wordLen u = 0 := by rw [wordLen_def, hnil]; rfl
    omega
  let init := (toWord u).toList.dropLast
  let a_last := (toWord u).toList.getLast hne_u
  have hsplit : (toWord u).toList = init ++ [a_last] :=
    (List.dropLast_append_getLast hne_u).symm
  have hinit_len : 2 ≤ init.length := by
    have h := congrArg List.length hsplit
    rw [List.length_append, List.length_singleton, ← wordLen_def] at h
    omega
  obtain ⟨u₀, u_last, hu₀_list, hu_last_list, hu_eq, _⟩ := wordLen_append_of_word hsplit
  rw [prod_toWord] at hu_eq
  have hu_last_eq : u_last = of (i := a_last.1) a_last.2 := by
    rw [← prod_toWord u_last]; simp [Word.prod, hu_last_list]
  have hne_last : a_last.2 ≠ 1 := (toWord u).ne_one a_last (by simp [hsplit])
  have hch_u : (init ++ [a_last]).IsChain (fun x y ↦ x.1 ≠ y.1) :=
    hsplit ▸ (toWord u).chain_ne
  by_cases hv1 : v = 1
  · subst hv1; simp
  · have hne_v : (toWord v).toList ≠ [] := fun hnil ↦
      hv1 (wordLen_eq_zero_iff.mp (by rw [wordLen_def, hnil]; rfl))
    obtain ⟨b_first, tail_v, hsplit_v⟩ := List.exists_cons_of_ne_nil hne_v
    have hne_first : b_first.2 ≠ 1 := (toWord v).ne_one b_first (by simp [hsplit_v])
    obtain ⟨v_head, v_tail, hv_head_list, hv_tail_list, hv_eq, _⟩ :=
      wordLen_append_of_word (L₁ := [b_first]) (L₂ := tail_v) hsplit_v
    rw [prod_toWord] at hv_eq
    have hv_head_eq : v_head = of (i := b_first.1) b_first.2 := by
      rw [← prod_toWord v_head]; simp [Word.prod, hv_head_list]
    have hch_v : (b_first :: tail_v).IsChain (fun x y ↦ x.1 ≠ y.1) :=
      hsplit_v ▸ (toWord v).chain_ne
    by_cases hij : a_last.1 = b_first.1
    · rcases a_last with ⟨i, g⟩; rcases b_first with ⟨j, h⟩
      dsimp only at hij; subst hij
      have hgh : g * h ≠ 1 := fun h1 ↦
        hsr ⟨i, g⟩ (by simp [hsplit]) ⟨i, h⟩ (by simp [hsplit_v]) (by rw [← map_mul, h1, map_one])
      let wd : Word H :=
        { toList := init ++ ⟨i, g * h⟩ :: tail_v
          ne_one := fun l hl ↦ by
            simp only [List.mem_append, List.mem_cons] at hl
            rcases hl with hl | rfl | hl
            · exact (toWord u).ne_one l (by simp [hsplit, hl])
            · exact hgh
            · exact (toWord v).ne_one l (by simp [hsplit_v, hl])
          chain_ne := List.IsChain.append hch_u.left_of_append
            (hch_v.tail.cons fun x hx ↦ (List.isChain_cons.mp hch_v).1 x hx)
            fun x hx y hy ↦ by
              simp only [List.head?_cons, Option.mem_some_iff] at hy; subst hy
              exact (List.isChain_append.mp hch_u).2.2 x hx ⟨i, g⟩ (by simp) }
      have hprod : wd.prod = u * v := by
        rw [hu_eq, hu_last_eq, hv_eq, hv_head_eq]
        have hu₀_prod : u₀ = (init.map fun l ↦ (of (i := l.1) l.2 : CoprodI H)).prod := by
          rw [← prod_toWord u₀]; simp [Word.prod, hu₀_list]
        have hv₀_prod : v_tail = (tail_v.map fun l ↦ (of (i := l.1) l.2 : CoprodI H)).prod := by
          rw [← prod_toWord v_tail]; simp [Word.prod, hv_tail_list]
        rw [hu₀_prod, hv₀_prod]
        simp only [wd, Word.prod, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
          map_mul]
        group
      rw [toWord_eq_iff.mpr hprod]
      rw [List.take_append_of_le_length hinit_len, hsplit,
        List.take_append_of_le_length hinit_len]
    · have hdiff : ∀ a ∈ (toWord u).toList.getLast?,
          ∀ b ∈ (toWord v).toList.head?, a.1 ≠ b.1 := by
        intro a ha b hb
        have ha' : a = a_last := by
          rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ha
          simpa [eq_comm] using ha
        have hb' : b = b_first := by rw [hsplit_v] at hb; simpa [eq_comm] using hb
        subst ha'; subst hb'; exact hij
      rw [append_word_toWord u v hdiff,
        List.take_append_of_le_length (by rw [← wordLen_def]; omega)]

/-- `PaperLib.Group.smallCancBoolIntRelators` is nonempty and satisfies `SatisfiesSmallCanc 6`. -/
theorem smallCancBoolIntRelators_satisfiesSmallCanc :
    smallCancBoolIntRelators.Nonempty ∧ SatisfiesSmallCanc 6 smallCancBoolIntRelators := by
  have hnonempty : smallCancBoolIntRelators.Nonempty := by
    refine ⟨smallCancBoolIntWord, ?_⟩
    rw [smallCancBoolIntRelators_def, mem_symmetrizedClosure_iff]
    have hcr : IsCyclicallyReduced smallCancBoolIntWord := by
      rw [smallCancBoolIntWord_eq_rot14]
      exact rot14Word_isCyclicallyReduced false 0
    exact ⟨hcr.isWeaklyCyclicallyReduced, smallCancBoolIntWord, Set.mem_singleton _, 1,
      Or.inl (by simp)⟩
  refine ⟨hnonempty, isSymmetrized_symmetrizedClosure _,
    fun w hw ↦ by have := relator_wordLen_ge_14 hw; omega,
    fun w hw u v hsr heq hp ↦ ?_⟩
  by_cases hu : wordLen u ≤ 2
  · have := relator_wordLen_ge_14 hw; omega
  · exfalso
    have hu3 : 3 ≤ wordLen u := by omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne, v₁, v₂, hsr₁, heq₁, hsr₂, heq₂⟩ := hp
    have htake : (toWord w₁).toList.take 2 = (toWord w₂).toList.take 2 := by
      rw [heq₁, heq₂, take_two_semiReduced hsr₁ hu3, take_two_semiReduced hsr₂ hu3]
    obtain ⟨b₁, k₁, i₁, g₁, c₁, t₁, hlist₁, ht₁_len, _, rw₁, htk₁⟩ := classify_relator hw₁
    obtain ⟨b₂, k₂, i₂, g₂, c₂, t₂, hlist₂, ht₂_len, _, rw₂, htk₂⟩ := classify_relator hw₂
    rw [htk₁, htk₂] at htake
    have hcons := List.cons.inj htake
    have hsnd : t₁[0]! = t₂[0]! := (List.cons.inj hcons.2).1
    have hrot1 : (rot14 b₁ k₁)[1]? = some t₁[0]! := by
      change (rot14Word b₁ k₁).toList[1]? = _
      rw [hlist₁]
      rcases t₁ with _ | ⟨x, _⟩
      · simp at ht₁_len
      · rfl
    have hrot2 : (rot14 b₂ k₂)[1]? = some t₂[0]! := by
      change (rot14Word b₂ k₂).toList[1]? = _
      rw [hlist₂]
      rcases t₂ with _ | ⟨y, _⟩
      · simp at ht₂_len
      · rfl
    obtain ⟨rfl, rfl⟩ := rot14_second_inj b₁ b₂ k₁ k₂ (by rw [hrot1, hrot2, hsnd])
    have hlist_eq : (⟨i₁, g₁⟩ :: t₁ : List _) = ⟨i₂, g₂⟩ :: t₂ := by
      rw [← hlist₁, ← hlist₂]
    have hhd := List.cons.inj hlist_eq
    have hi_eq : i₁ = i₂ := congrArg Sigma.fst hhd.1
    subst hi_eq
    have hg_eq : g₁ = g₂ := eq_of_heq (Sigma.mk.inj_iff.mp hhd.1).2
    subst hg_eq
    have hcg_eq : c₁ * g₁ = c₂ * g₁ := eq_of_heq (Sigma.mk.inj_iff.mp hcons.1).2
    have hc_eq : c₁ = c₂ := mul_right_cancel hcg_eq
    exact hwne (rw₁.trans (by rw [hc_eq, ← rw₂]))

/-- The explicit relator set `PaperLib.Group.smallCancBoolIntRelators` is nonempty, satisfies
`C'(1/6)`, and yields injective factor embeddings `Multiplicative ℤ →* CoprodI _ ⧸ normalClosure R`
whose images intersect trivially. -/
theorem exists_nonempty_satisfiesSmallCanc_bool_int :
    ∃ R : Set (CoprodI (fun _ : Bool ↦ Multiplicative ℤ)),
      R.Nonempty ∧ SatisfiesSmallCanc 6 R ∧
      (∀ i : Bool, Function.Injective
        ((QuotientGroup.mk' (Subgroup.normalClosure R)).comp (of (i := i)))) ∧
      ∀ {i j : Bool}, i ≠ j →
        Disjoint
          ((QuotientGroup.mk' (Subgroup.normalClosure R)).comp (of (i := i))).range
          ((QuotientGroup.mk' (Subgroup.normalClosure R)).comp (of (i := j))).range := by
  obtain ⟨hne, hsc⟩ := smallCancBoolIntRelators_satisfiesSmallCanc
  refine ⟨smallCancBoolIntRelators, hne, hsc, fun i ↦ injective_quotient_comp_of hsc i,
    fun {i j} hij ↦ ?_⟩
  rw [disjoint_iff, MonoidHom.range_comp, MonoidHom.range_comp]
  exact disjoint_map_quotient_range_of hsc hij

/-- Sharpness witness: the `2`-torsion group `Multiplicative (ZMod 2)` admits no injective group
homomorphism into any torsion-free group `G : Type u`. -/
theorem not_exists_injective_zmod2_of_isMulTorsionFree {G : Type u} [Group G]
    [IsMulTorsionFree G] :
    ¬ ∃ φ : Multiplicative (ZMod 2) →* G, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hx1 : x ≠ 1 := by decide
  have hx2 : x ^ 2 = 1 := by decide
  have hpow : (φ x) ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
  exact hx1 (hφ ((pow_eq_one_iff_left (by decide : 2 ≠ 0)).mp hpow |>.trans (map_one φ).symm))

/-- Concrete witness for Higman–Neumann–Neumann's theorem: `Multiplicative ℤ × Multiplicative ℤ`
embeds into a countable, nontrivial, torsion-free group with two conjugacy classes, where the
two non-conjugate elements `(ofAdd 1, 1)` and `(1, ofAdd 1)` become conjugate. -/
theorem exists_countable_torsionFree_twoConjugacyClasses_embedding_int_prod :
    ∃ (G : Type) (_ : Group G) (φ : Multiplicative ℤ × Multiplicative ℤ →* G),
      Function.Injective φ ∧ Countable G ∧ Nontrivial G ∧ IsMulTorsionFree G ∧
        Nat.card (ConjClasses G) = 2 ∧
        IsConj (φ (Multiplicative.ofAdd 1, 1)) (φ (1, Multiplicative.ofAdd 1)) := by
  have hcnt_Z : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  have hcnt : Countable (Multiplicative ℤ × Multiplicative ℤ) := inferInstance
  have htf : IsMulTorsionFree (Multiplicative ℤ × Multiplicative ℤ) := by
    let _ := mult_int_isMulTorsionFree
    exact prod_isMulTorsionFree
  obtain ⟨G, instG, φ, hφ, hGcnt, hGnt, hGtf, hcard, hconj⟩ :=
    exists_countable_torsionFree_twoConjugacyClasses_embedding
      (Multiplicative ℤ × Multiplicative ℤ)
  have h1 : φ (Multiplicative.ofAdd 1, 1) ≠ 1 :=
    (map_ne_one_iff φ hφ).mpr (by decide)
  have h2 : φ (1, Multiplicative.ofAdd 1) ≠ 1 :=
    (map_ne_one_iff φ hφ).mpr (by decide)
  exact ⟨G, instG, φ, hφ, hGcnt, hGnt, hGtf, hcard, hconj _ _ h1 h2⟩

end SmallCancellationWitness

end Group

end PaperLib
