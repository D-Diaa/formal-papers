/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Torsion
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.Nilpotent.CentralSeries
import PaperLib.GroupTheory.Nilpotent.Engel
import PaperLib.GroupTheory.Nilpotent.HirschLength
import PaperLib.GroupTheory.Nilpotent.LocallyNilpotent
import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness
import TauCeti.GroupTheory.FreeGroup.ResiduallyP
import TauCeti.GroupTheory.PGroup

/-!
# Residually `p`-Finite Groups and Gruenberg's Theorem

A group `G` is *residually `p`-finite* (`Group.IsResiduallyPFinite G p`) if every non-identity
element `g ≠ 1` avoids a finite-index normal subgroup `N ⊴ G` whose quotient `G ⧸ N` is a
`p`-group (`IsPGroup p (G ⧸ N)`).

Building on `TauCeti.GroupTheory.FreeGroup.ResiduallyP`, `TauCeti.GroupTheory.PGroup`, and the
nilpotent infrastructure (`PaperLib.GroupTheory.Nilpotent.HirschLength`,
`PaperLib.GroupTheory.Nilpotent.LocallyNilpotent`,
`PaperLib.GroupTheory.Nilpotent.ResidualFiniteness`), we establish:

1. **Definition and permanence**: `Group.IsResiduallyPFinite`, bridge to `Group.ResiduallyFinite`,
   pullback along injective homomorphisms, subgroup and isomorphism invariance, binary and
   arbitrary indexed direct products, simultaneous finite-subset separation, arbitrary-index
   separation in infinite groups, and infinitude from residual `p`-finiteness at infinitely many
   primes.
2. **Free and finitely generated torsion-free abelian groups**: residual `p`-finiteness of
   `FreeGroup X`, `Multiplicative ℤ`, `Fin r → Multiplicative ℤ`, and arbitrary finitely generated
   torsion-free abelian groups via `Module.free_of_finite_type_torsion_free'`.
3. **Gruenberg's theorem (1957)**: every finitely generated torsion-free nilpotent group is
   residually `p`-finite for every prime `p`.
4. **`[Nontrivial]` separation and sharpness witnesses**: positive witnesses on `Multiplicative ℤ`,
   `FreeGroup (Fin 2)`, `Multiplicative (ZMod 2)` (`p = 2`), and `TauCeti.HeisenbergGroup ℤ`,
   together with sharpness counterexamples on `Multiplicative (ZMod 2)` (`p = 3`, showing
   torsion-freeness cannot be dropped) and `Multiplicative ℚ` (showing finite generation cannot be
   dropped).

## Main declarations

* `Group.IsResiduallyPFinite`, `Group.isResiduallyPFinite_def`, `Group.isResiduallyPFinite_iff`,
  `Group.isResiduallyPFinite_iff_finite_quotient`,
  `Group.isResiduallyPFinite_of_forall_exists_finite_monoidHom`.
* `Group.IsResiduallyPFinite.residuallyFinite`, `Group.IsResiduallyPFinite.of_injective`,
  `Group.IsResiduallyPFinite.instSubgroup`, `MulEquiv.isResiduallyPFinite_iff`,
  `Group.IsResiduallyPFinite.prod`, `Group.IsResiduallyPFinite.pi`,
  `Group.IsResiduallyPFinite.exists_normal_finiteIndex_isPGroup_notMem_finset`,
  `Group.IsResiduallyPFinite.exists_normal_finiteIndex_isPGroup_index_gt_notMem_finset`,
  `Group.IsResiduallyPFinite.infinite_of_nontrivial_of_infinite_primes`.
* `FreeGroup.isResiduallyPFinite`, `Multiplicative.isResiduallyPFinite_int`,
  `Group.isResiduallyPFinite_pi_fin_multiplicative_int`,
  `Group.isResiduallyPFinite_of_fg_isMulTorsionFree_isMulCommutative`.
* `Group.isResiduallyPFinite_of_fg_isMulTorsionFree_isNilpotent`: **Gruenberg's theorem**.
* `Multiplicative.isResiduallyPFinite_zmod_two`,
  `Multiplicative.not_isResiduallyPFinite_zmod_two_three`,
  `Group.not_isResiduallyPFinite_multiplicative_rat`,
  `TauCeti.HeisenbergGroup.isResiduallyPFinite_int`,
  `Group.exists_nontrivial_isResiduallyPFinite_witnesses`,
  `Group.gruenberg_sharpness_witnesses`.
-/

public section

/-! ### 1. Residually `p`-Finite Groups and Permanence Properties -/

namespace Group

/-- A group `G` is **residually `p`-finite** (`Group.IsResiduallyPFinite G p`) if every
non-identity element `g ≠ 1` avoids some finite-index normal subgroup `N ⊴ G` whose quotient
`G ⧸ N` is a `p`-group (`IsPGroup p (G ⧸ N)`). -/
@[mk_iff isResiduallyPFinite_def]
class IsResiduallyPFinite (G : Type*) [Group G] (p : ℕ) : Prop where
  /-- Every non-identity element avoids a finite-index normal subgroup with `p`-group quotient. -/
  exists_normal_finiteIndex_isPGroup_notMem :
    ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), N.FiniteIndex ∧ IsPGroup p (G ⧸ N) ∧ g ∉ N

/-- Characterization of `Group.IsResiduallyPFinite`: every `g ≠ 1` avoids a finite-index normal
subgroup `N ⊴ G` with `IsPGroup p (G ⧸ N)`. -/
@[simp, grind =]
theorem isResiduallyPFinite_iff {G : Type*} [Group G] {p : ℕ} :
    IsResiduallyPFinite G p ↔
      ∀ g : G, g ≠ 1 →
        ∃ (N : Subgroup G) (_ : N.Normal), N.FiniteIndex ∧ IsPGroup p (G ⧸ N) ∧ g ∉ N :=
  isResiduallyPFinite_def G p

/-- A group `G` is residually `p`-finite if and only if every `g ≠ 1` avoids a normal subgroup
`N ⊴ G` whose quotient `G ⧸ N` is a finite `p`-group. -/
theorem isResiduallyPFinite_iff_finite_quotient {G : Type*} [Group G] {p : ℕ} :
    IsResiduallyPFinite G p ↔
      ∀ g : G, g ≠ 1 →
        ∃ (N : Subgroup G) (_ : N.Normal), Finite (G ⧸ N) ∧ IsPGroup p (G ⧸ N) ∧ g ∉ N := by
  simp only [isResiduallyPFinite_iff]
  refine forall₂_congr fun _ _ ↦ exists_congr fun N ↦ exists_congr fun _ ↦
    and_congr_left fun _ ↦ ⟨fun _ ↦ Subgroup.finite_quotient_of_finiteIndex,
      fun _ ↦ Subgroup.finiteIndex_of_finite_quotient⟩

/-- A group `G` is residually `p`-finite if every `g ≠ 1` survives under some group homomorphism
into a finite `p`-group. -/
theorem isResiduallyPFinite_of_forall_exists_finite_monoidHom.{u} {G : Type*} [Group G] {p : ℕ}
    (h : ∀ g : G, g ≠ 1 →
      ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (_ : IsPGroup p Q) (φ : G →* Q), φ g ≠ 1) :
    IsResiduallyPFinite G p := by
  rw [isResiduallyPFinite_iff]
  intro g hg
  obtain ⟨Q, _, _, hQp, φ, hφ⟩ := h g hg
  exact ⟨φ.ker, inferInstance, Subgroup.finiteIndex_ker φ,
    hQp.of_injective _ (QuotientGroup.kerLift_injective φ), by simpa using hφ⟩

section Permanence

/-- Every residually `p`-finite group is residually finite. -/
theorem IsResiduallyPFinite.residuallyFinite {G : Type*} [Group G] {p : ℕ}
    (h : IsResiduallyPFinite G p) : ResiduallyFinite G :=
  residuallyFinite_iff_exists_finiteIndex.mpr fun g hg ↦
    let ⟨N, _, hN_fi, _, hgN⟩ := isResiduallyPFinite_iff.mp h g hg
    ⟨N, hN_fi, hgN⟩

/-- Residual `p`-finiteness pulls back along injective group homomorphisms. -/
theorem IsResiduallyPFinite.of_injective {G H : Type*} [Group G] [Group H] {p : ℕ}
    [IsResiduallyPFinite G p] {f : H →* G} (hf : Function.Injective f) :
    IsResiduallyPFinite H p := by
  rw [isResiduallyPFinite_iff]
  intro x hx
  have hfx : f x ≠ 1 := fun h ↦ hx (hf (h.trans (map_one f).symm))
  obtain ⟨N, _, _, hN_p, hfxN⟩ :=
    (isResiduallyPFinite_iff.mp ‹IsResiduallyPFinite G p›) (f x) hfx
  have hker : N.comap f = ((QuotientGroup.mk' N).comp f).ker := by
    ext y
    simp [QuotientGroup.eq_one_iff]
  exact ⟨N.comap f, inferInstance, hker ▸ Subgroup.finiteIndex_ker _, hN_p.quotient_comap f, hfxN⟩

/-- Every subgroup of a residually `p`-finite group is residually `p`-finite. -/
instance IsResiduallyPFinite.instSubgroup {G : Type*} [Group G] {p : ℕ} [IsResiduallyPFinite G p]
    (H : Subgroup G) : IsResiduallyPFinite H p :=
  IsResiduallyPFinite.of_injective H.subtype_injective

/-- Residual `p`-finiteness is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.isResiduallyPFinite_iff {G H : Type*} [Group G] [Group H] {p : ℕ}
    (e : G ≃* H) : IsResiduallyPFinite G p ↔ IsResiduallyPFinite H p :=
  ⟨fun _ ↦ IsResiduallyPFinite.of_injective (f := e.symm.toMonoidHom) e.symm.injective,
   fun _ ↦ IsResiduallyPFinite.of_injective (f := e.toMonoidHom) e.injective⟩

/-- Binary direct products of residually `p`-finite groups are residually `p`-finite. -/
instance IsResiduallyPFinite.prod {G H : Type*} [Group G] [Group H] {p : ℕ}
    [IsResiduallyPFinite G p] [IsResiduallyPFinite H p] : IsResiduallyPFinite (G × H) p := by
  rw [isResiduallyPFinite_iff]
  rintro ⟨x, y⟩ hxy
  by_cases hx : x = 1
  · have hy : y ≠ 1 := fun h ↦ hxy (Prod.ext hx h)
    obtain ⟨N, _, _, hN_p, hyN⟩ :=
      (isResiduallyPFinite_iff.mp ‹IsResiduallyPFinite H p›) y hy
    have hker : N.comap (MonoidHom.snd G H) =
        ((QuotientGroup.mk' N).comp (MonoidHom.snd G H)).ker := by
      ext z; simp [QuotientGroup.eq_one_iff]
    exact ⟨N.comap (MonoidHom.snd G H), inferInstance, hker ▸ Subgroup.finiteIndex_ker _,
      hN_p.quotient_comap (MonoidHom.snd G H), hyN⟩
  · obtain ⟨N, _, _, hN_p, hxN⟩ :=
      (isResiduallyPFinite_iff.mp ‹IsResiduallyPFinite G p›) x hx
    have hker : N.comap (MonoidHom.fst G H) =
        ((QuotientGroup.mk' N).comp (MonoidHom.fst G H)).ker := by
      ext z; simp [QuotientGroup.eq_one_iff]
    exact ⟨N.comap (MonoidHom.fst G H), inferInstance, hker ▸ Subgroup.finiteIndex_ker _,
      hN_p.quotient_comap (MonoidHom.fst G H), hxN⟩

/-- Arbitrary indexed direct products of residually `p`-finite groups are residually `p`-finite. -/
instance IsResiduallyPFinite.pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {p : ℕ}
    [∀ i, IsResiduallyPFinite (G i) p] : IsResiduallyPFinite (∀ i, G i) p := by
  rw [isResiduallyPFinite_iff]
  intro f hf
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  obtain ⟨N, _, _, hN_p, hfiN⟩ :=
    (isResiduallyPFinite_iff.mp (inferInstance : IsResiduallyPFinite (G i) p)) (f i) hi
  have hker : N.comap (Pi.evalMonoidHom G i) =
      ((QuotientGroup.mk' N).comp (Pi.evalMonoidHom G i)).ker := by
    ext z; simp [QuotientGroup.eq_one_iff]
  exact ⟨N.comap (Pi.evalMonoidHom G i), inferInstance, hker ▸ Subgroup.finiteIndex_ker _,
    hN_p.quotient_comap (Pi.evalMonoidHom G i), hfiN⟩

/-- Finite-subset separation: in a residually `p`-finite group `G`, any finite set `S` with `1 ∉ S`
is disjoint from some finite-index normal subgroup `N ⊴ G` with `p`-group quotient `G ⧸ N`. -/
theorem IsResiduallyPFinite.exists_normal_finiteIndex_isPGroup_notMem_finset {G : Type*} [Group G]
    {p : ℕ} [IsResiduallyPFinite G p] (S : Finset G) (h1 : (1 : G) ∉ S) :
    ∃ (N : Subgroup G) (_ : N.Normal),
      N.FiniteIndex ∧ IsPGroup p (G ⧸ N) ∧ ∀ g ∈ S, g ∉ N := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    exact ⟨⊤, inferInstance, inferInstance, IsPGroup.of_subsingleton p _,
      fun _ h ↦ absurd h (by simp)⟩
  | @insert a S ha ih =>
    have ha1 : a ≠ 1 := fun h ↦ h1 (h ▸ Finset.mem_insert_self a S)
    have h1S : (1 : G) ∉ S := fun h ↦ h1 (Finset.mem_insert_of_mem h)
    obtain ⟨N₁, _, _, hN₁_p, haN₁⟩ :=
      (isResiduallyPFinite_iff.mp ‹IsResiduallyPFinite G p›) a ha1
    obtain ⟨N₂, _, _, hN₂_p, hSN₂⟩ := ih h1S
    refine ⟨N₁ ⊓ N₂, inferInstance, inferInstance, hN₁_p.quotient_inf hN₂_p, fun g hg hmem ↦ ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hgS
    · exact haN₁ hmem.1
    · exact hSN₂ g hgS hmem.2

/-- Arbitrary-index separation: in an infinite residually `p`-finite group `G`, for any bound
`M : ℕ` and finite set `S` with `1 ∉ S`, there exists a finite-index normal subgroup `N ⊴ G` with
`IsPGroup p (G ⧸ N)`, `M < N.index`, and `∀ g ∈ S, g ∉ N`. -/
theorem IsResiduallyPFinite.exists_normal_finiteIndex_isPGroup_index_gt_notMem_finset {G : Type*}
    [Group G] {p : ℕ} [Infinite G] [IsResiduallyPFinite G p] (M : ℕ) (S : Finset G)
    (h1 : (1 : G) ∉ S) :
    ∃ (N : Subgroup G) (_ : N.Normal),
      N.FiniteIndex ∧ IsPGroup p (G ⧸ N) ∧ M < N.index ∧ ∀ g ∈ S, g ∉ N := by
  classical
  obtain ⟨T, hT_card⟩ := Infinite.exists_subset_card_eq G (M + 1)
  let D : Finset G := ((T ×ˢ T).filter fun q : G × G ↦ q.1 ≠ q.2).image fun q ↦ q.1⁻¹ * q.2
  have h1S' : (1 : G) ∉ S ∪ D := by
    rw [Finset.mem_union, not_or]
    refine ⟨h1, ?_⟩
    simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_product, not_exists, not_and]
    rintro q ⟨_, hne⟩ hinv
    exact hne (eq_of_inv_mul_eq_one hinv)
  obtain ⟨N, _, hN_fi, hN_p, hnotMem⟩ :=
    IsResiduallyPFinite.exists_normal_finiteIndex_isPGroup_notMem_finset (p := p) (S ∪ D) h1S'
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have hinj : Set.InjOn (fun g : G ↦ (g : G ⧸ N)) (T : Set G) := by
    intro x hx y hy hxy
    by_contra hne
    have hmemD : x⁻¹ * y ∈ D :=
      Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩, rfl⟩
    exact hnotMem (x⁻¹ * y) (Finset.mem_union_right S hmemD) (QuotientGroup.eq.mp hxy)
  have hcard_le : T.card ≤ Nat.card (G ⧸ N) := by
    simpa [Nat.card_eq_fintype_card] using
      Nat.card_le_card_of_injective (fun t : T ↦ (t.1 : G ⧸ N)) fun a b hab ↦
        Subtype.ext (hinj a.2 b.2 hab)
  refine ⟨N, inferInstance, hN_fi, hN_p, ?_, fun g hg ↦ hnotMem g (Finset.mem_union_left D hg)⟩
  rw [← N.index_eq_card] at hcard_le
  omega

/-- If a nontrivial group `G` is residually `p`-finite for infinitely many primes `p`, then `G` is
infinite. -/
theorem IsResiduallyPFinite.infinite_of_nontrivial_of_infinite_primes {G : Type*} [Group G]
    [Nontrivial G] (hinf : {p : ℕ | p.Prime ∧ IsResiduallyPFinite G p}.Infinite) :
    Infinite G := by
  by_contra hnot
  have hfin : Finite G := not_infinite_iff_finite.mp hnot
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨p, ⟨hp_prime, hp_res⟩, hp_gt⟩ := hinf.exists_gt (Nat.card G)
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨N, _, _, hN_p, hgN⟩ := (isResiduallyPFinite_iff.mp hp_res) g hg
  have : Nontrivial (G ⧸ N) :=
    ⟨⟨(g : G ⧸ N), 1, fun h ↦ hgN ((QuotientGroup.eq_one_iff g).mp h)⟩⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p) (G := G ⧸ N)).mp hN_p
  have hk_ne : k ≠ 0 := by
    intro hk0
    have h1 : Nat.card (G ⧸ N) = 1 := by simpa [hk0] using hk
    exact Finite.one_lt_card.ne' h1
  have hp_dvd_q : p ∣ Nat.card (G ⧸ N) := hk ▸ dvd_pow_self p hk_ne
  have hq_dvd_G : Nat.card (G ⧸ N) ∣ Nat.card G :=
    ⟨Nat.card N, by rw [← N.index_eq_card, mul_comm, N.card_mul_index]⟩
  have hp_le : p ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos (hp_dvd_q.trans hq_dvd_G)
  omega

end Permanence

end Group

/-! ### 2. Concrete Classes: Free Groups and Finitely Generated Torsion-Free Abelian Groups -/

section ConcreteClasses

/-- Every free group `FreeGroup X` is residually `p`-finite for every prime `p`. -/
theorem FreeGroup.isResiduallyPFinite {X : Type*} (p : ℕ) [Fact p.Prime] :
    Group.IsResiduallyPFinite (FreeGroup X) p :=
  Group.isResiduallyPFinite_iff.mpr fun _ hw ↦
    let ⟨N, hNorm, hFI, hP, hwN⟩ := FreeGroup.exists_normal_isPGroup_quotient_notMem (p := p) hw
    ⟨N, hNorm, hFI, hP, hwN⟩

/-- The infinite cyclic group `Multiplicative ℤ` is residually `p`-finite for every prime `p`. -/
theorem Multiplicative.isResiduallyPFinite_int (p : ℕ) [hp : Fact p.Prime] :
    Group.IsResiduallyPFinite (Multiplicative ℤ) p := by
  refine Group.isResiduallyPFinite_of_forall_exists_finite_monoidHom.{0} fun g hg ↦ ?_
  let n : ℤ := Multiplicative.toAdd g
  have hn : n ≠ 0 := fun h ↦ hg (Multiplicative.toAdd.injective h)
  let k : ℕ := n.natAbs + 1
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  let φ : Multiplicative ℤ →* Multiplicative (ZMod (p ^ k)) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod (p ^ k)))
  have hP : IsPGroup p (Multiplicative (ZMod (p ^ k))) :=
    IsPGroup.of_card (n := k) (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]
      exact ZMod.card (p ^ k))
  refine ⟨Multiplicative (ZMod (p ^ k)), inferInstance, inferInstance, hP, φ, fun h1 ↦ ?_⟩
  have hcast : (n : ZMod (p ^ k)) = 0 := Multiplicative.ofAdd.injective h1
  have hdvd : p ^ k ∣ n.natAbs :=
    Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd n (p ^ k)).mp hcast)
  have hle : p ^ k ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdvd
  have hlt : k < p ^ k := Nat.lt_pow_self hp.out.one_lt
  omega

/-- Every free abelian group of finite rank `Fin r → Multiplicative ℤ` is residually `p`-finite
for every prime `p`. -/
theorem Group.isResiduallyPFinite_pi_fin_multiplicative_int (r p : ℕ) [Fact p.Prime] :
    Group.IsResiduallyPFinite (Fin r → Multiplicative ℤ) p :=
  have : Group.IsResiduallyPFinite (Multiplicative ℤ) p := Multiplicative.isResiduallyPFinite_int p
  inferInstance

private theorem isResiduallyPFinite_of_fg_isMulTorsionFree_commGroup {G : Type*} [CommGroup G]
    [Group.FG G] [IsMulTorsionFree G] (p : ℕ) [Fact p.Prime] :
    Group.IsResiduallyPFinite G p := by
  classical
  have hAddFG : AddGroup.FG (Additive G) := by
    obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp ‹Group.FG G›
    let KAdd : AddSubgroup (Additive G) := AddSubgroup.closure (Additive.ofMul '' S)
    refine AddGroup.fg_iff.mpr ⟨Additive.ofMul '' S, eq_top_iff.mpr fun a _ ↦ ?_, hSfin.image _⟩
    let K : Subgroup G :=
      { carrier := {x : G | Additive.ofMul x ∈ KAdd}
        one_mem' := KAdd.zero_mem
        mul_mem' := fun hx hy ↦ KAdd.add_mem hx hy
        inv_mem' := fun hx ↦ KAdd.neg_mem hx }
    have hSK : Subgroup.closure S ≤ K := (Subgroup.closure_le K).mpr fun s hs ↦
      show Additive.ofMul s ∈ KAdd from AddSubgroup.subset_closure ⟨s, hs, rfl⟩
    exact hSK (hS ▸ Subgroup.mem_top (Additive.toMul a))
  have : Module.Finite ℤ (Additive G) := Module.Finite.iff_addGroup_fg.mpr hAddFG
  have : Module.IsTorsionFree ℤ (Additive G) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c a hca
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have hca' : Additive.toMul a ^ c = 1 := by
        simpa [← ofAdd_zsmul] using congrArg Additive.toMul hca
      have hpow : Additive.toMul a ^ c.natAbs = 1 := by
        rcases Int.natAbs_eq c with hpos | hneg
        · exact_mod_cast hpos ▸ hca'
        · have : (Additive.toMul a ^ c.natAbs)⁻¹ = 1 := by
            rw [← zpow_natCast, ← zpow_neg, ← hneg]
            exact hca'
          exact inv_eq_one.mp this
      exact Additive.toMul.injective
        ((Group.isMulTorsionFree_iff_pow_eq_one.mp ‹IsMulTorsionFree G›) c.natAbs
          (Int.natAbs_pos.mpr hc) (Additive.toMul a) hpow)
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Additive G)
  let e : G ≃* (Fin r → Multiplicative ℤ) :=
    { toFun := fun g i ↦ Multiplicative.ofAdd (b.equivFun (Additive.ofMul g) i)
      invFun := fun f ↦ Additive.toMul (b.equivFun.symm fun i ↦ Multiplicative.toAdd (f i))
      left_inv := fun g ↦ congrArg Additive.toMul (b.equivFun.symm_apply_apply (Additive.ofMul g))
      right_inv := fun f ↦ by
        ext i
        exact congrArg Multiplicative.ofAdd (congrFun (b.equivFun.apply_symm_apply _) i)
      map_mul' := fun x y ↦ by
        ext i
        change Multiplicative.ofAdd ((b.equivFun (Additive.ofMul x + Additive.ofMul y)) i) =
          Multiplicative.ofAdd (b.equivFun (Additive.ofMul x) i) *
            Multiplicative.ofAdd (b.equivFun (Additive.ofMul y) i)
        rw [map_add, Pi.add_apply, ofAdd_add] }
  exact (e.isResiduallyPFinite_iff).mpr (Group.isResiduallyPFinite_pi_fin_multiplicative_int r p)

/-- Every finitely generated torsion-free abelian group is residually `p`-finite for every
prime `p`. -/
theorem Group.isResiduallyPFinite_of_fg_isMulTorsionFree_isMulCommutative {G : Type*} [Group G]
    [Group.FG G] [IsMulTorsionFree G] [IsMulCommutative G] (p : ℕ) [Fact p.Prime] :
    Group.IsResiduallyPFinite G p :=
  let cg : CommGroup G := { ‹Group G› with mul_comm := mul_comm' }
  @isResiduallyPFinite_of_fg_isMulTorsionFree_commGroup G cg ‹Group.FG G› ‹IsMulTorsionFree G› p _

end ConcreteClasses

/-! ### 3. Gruenberg's Theorem for Finitely Generated Torsion-Free Nilpotent Groups -/

namespace Group

/-- In a finite nilpotent group `Q`, an element `q ≠ 1` of `p`-power order (`q ^ p ^ k = 1`)
survives in a finite `p`-group quotient (namely the unique Sylow `p`-subgroup of `Q`). -/
private theorem exists_finite_isPGroup_monoidHom_ne_one_of_isNilpotent.{u} {Q : Type u} [Group Q]
    [Finite Q] [IsNilpotent Q] {p : ℕ} [hp : Fact p.Prime] {q : Q} {k : ℕ} (hq1 : q ≠ 1)
    (hqpow : q ^ p ^ k = 1) :
    ∃ (P : Type u) (_ : Group P) (_ : Finite P) (_ : IsPGroup p P) (ψ : Q →* P), ψ q ≠ 1 := by
  classical
  have hp_dvd_ord : p ∣ orderOf q := by
    have hord1 : orderOf q ≠ 1 := mt orderOf_eq_one_iff.mp hq1
    obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hqpow)
    rcases j with _ | j
    · exact absurd (by simpa using hj_eq) hord1
    · exact hj_eq ▸ dvd_pow_self p (Nat.succ_ne_zero j)
  have hp_dvd_Q : p ∣ Nat.card Q := hp_dvd_ord.trans (orderOf_dvd_natCard q)
  let p₀ : (Nat.card Q).primeFactors :=
    ⟨p, Nat.mem_primeFactors.mpr ⟨hp.out, hp_dvd_Q, Nat.card_pos.ne'⟩⟩
  let P : Sylow p Q := default
  let e := Sylow.directProductOfNormal (G := Q) (fun {r _ R} ↦ inferInstance)
  let ψ : Q →* P :=
    (Pi.evalMonoidHom _ P).comp ((Pi.evalMonoidHom _ p₀).comp e.symm.toMonoidHom)
  refine ⟨↥(P : Subgroup Q), inferInstance, inferInstance, P.isPGroup, ψ, fun hψ ↦ hq1 ?_⟩
  have hsymm : e.symm q = 1 := by
    ext r R
    by_cases hrp : r = p₀
    · subst hrp
      have : Unique (Sylow p Q) := Sylow.unique_of_normal P inferInstance
      rw [Subsingleton.elim R P]
      exact congrArg Subtype.val hψ
    · have hr_prime : Nat.Prime r.1 := Nat.prime_of_mem_primeFactors r.2
      have hrne : r.1 ≠ p := fun h ↦ hrp (Subtype.ext h)
      obtain ⟨m, hm⟩ := R.isPGroup ((e.symm q) r R)
      have hpk : ((e.symm q) r R) ^ (p ^ k) = 1 := by
        have h1 : (e.symm q) ^ (p ^ k) = 1 := by
          rw [← map_pow, hqpow, map_one]
        exact congrFun (congrFun h1 r) R
      have hcop : Nat.Coprime (r.1 ^ m) (p ^ k) :=
        ((Nat.coprime_primes hr_prime hp.out).mpr hrne).pow m k
      have hord : orderOf ((e.symm q) r R) = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hm)
          (orderOf_dvd_of_pow_eq_one hpk)
      exact congrArg Subtype.val (orderOf_eq_one_iff.mp hord)
  exact e.symm.injective (hsymm.trans (map_one e.symm).symm)

/-- **Gruenberg's theorem (1957)**: every finitely generated torsion-free nilpotent group is
residually `p`-finite for every prime `p`. -/
theorem isResiduallyPFinite_of_fg_isMulTorsionFree_isNilpotent {G : Type*} [Group G] [Group.FG G]
    [IsMulTorsionFree G] [IsNilpotent G] (p : ℕ) [Fact p.Prime] :
    IsResiduallyPFinite G p := by
  suffices ∀ (n : ℕ) {H : Type _} [Group H] [Group.FG H] [IsMulTorsionFree H] [IsNilpotent H],
      hirschLength H = n → IsResiduallyPFinite H p from
    this (hirschLength G) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ _ _ hn
    rw [isResiduallyPFinite_iff]
    intro g hg
    by_cases hgz : g ∈ Subgroup.center H
    · let Z := Subgroup.center H
      have : WellFoundedGT (Subgroup H) := Subgroup.wellFoundedGT_of_fg_of_isNilpotent
      have hZ_fg : Group.FG Z :=
        (Group.fg_iff_subgroup_fg Z).mpr (Subgroup.wellFoundedGT_iff_forall_fg.mp this Z)
      have hZ_res : IsResiduallyPFinite Z p :=
        isResiduallyPFinite_of_fg_isMulTorsionFree_isMulCommutative p
      have hgZ_ne : (⟨g, hgz⟩ : Z) ≠ 1 := fun h1 ↦ hg (congrArg Subtype.val h1)
      obtain ⟨K, _, _, hK_p, hgK⟩ :=
        (isResiduallyPFinite_iff.mp hZ_res) ⟨g, hgz⟩ hgZ_ne
      let K' : Subgroup H := K.map Z.subtype
      have hK'_le : K' ≤ Z := Subgroup.map_subtype_le K
      have : K'.Normal := Subgroup.normal_of_le_center hK'_le
      have hgK' : g ∉ K' := by
        rintro ⟨z, hzK, hzg⟩
        exact hgK ((show z = ⟨g, hgz⟩ from Subtype.ext (by simpa using hzg)) ▸ hzK)
      let πK : H →* H ⧸ K' := QuotientGroup.mk' K'
      let Gbar := H ⧸ K'
      have : Group.FG Gbar := Group.fg_of_surjective (QuotientGroup.mk'_surjective K')
      have : IsNilpotent Gbar := inferInstance
      have : ResiduallyFinite Gbar := residuallyFinite_of_fg_of_isNilpotent
      have hg_bar : πK g ≠ 1 := fun h1 ↦ hgK' ((QuotientGroup.eq_one_iff g).mp h1)
      obtain ⟨k, hk⟩ := hK_p (⟨g, hgz⟩ : Z)
      have hg_bar_pow : (πK g) ^ (p ^ k) = 1 := by
        rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        have hpowK : (⟨g, hgz⟩ : Z) ^ (p ^ k) ∈ K := by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
          exact hk
        exact ⟨⟨g, hgz⟩ ^ (p ^ k), hpowK, by simp⟩
      obtain ⟨M, hM⟩ := exists_finiteIndexNormalSubgroup_notMem (πK g) hg_bar
      let Q := Gbar ⧸ M.toSubgroup
      let πM : Gbar →* Q := QuotientGroup.mk' M.toSubgroup
      have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
      have : IsNilpotent Q := inferInstance
      have hq1 : πM (πK g) ≠ 1 := fun h1 ↦
        hM (FiniteIndexNormalSubgroup.mem_toSubgroup_iff.mp ((QuotientGroup.eq_one_iff _).mp h1))
      have hqpow : (πM (πK g)) ^ (p ^ k) = 1 := by
        rw [← map_pow, hg_bar_pow, map_one]
      obtain ⟨P, _, _, hP_p, ψ, hψ⟩ :=
        exists_finite_isPGroup_monoidHom_ne_one_of_isNilpotent hq1 hqpow
      let φ : H →* P := ψ.comp (πM.comp πK)
      exact ⟨φ.ker, inferInstance, Subgroup.finiteIndex_ker φ,
        hP_p.of_injective _ (QuotientGroup.kerLift_injective φ), by simpa [φ] using hψ⟩
    · let Z := Subgroup.center H
      let Q := H ⧸ Z
      let π : H →* Q := QuotientGroup.mk' Z
      have : Group.FG Q := Group.fg_of_surjective (QuotientGroup.mk'_surjective Z)
      have : IsNilpotent Q := inferInstance
      have hQ_tf : IsMulTorsionFree Q := by
        rw [isMulTorsionFree_iff_pow_eq_one]
        intro m hm q hqm
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z q
        have hxm_Z : x ^ m ∈ Z :=
          (QuotientGroup.eq_one_iff (x ^ m)).mp (by simpa [← map_pow] using hqm)
        exact (QuotientGroup.eq_one_iff x).mpr <| Subgroup.mem_center_iff.mpr fun y ↦
          (commute_of_commute_pow_of_isLocallyNilpotent hm (Subgroup.mem_center_iff.mp hxm_Z y)).eq
      have : IsPolycyclic H := IsPolycyclic.of_fg_isNilpotent
      have hZ_ne : Z ≠ ⊥ :=
        have : Nontrivial H := ⟨⟨g, 1, hg⟩⟩
        IsNilpotent.center_ne_bot H
      have hZ_inf : ¬ Finite Z := by
        intro hfin
        obtain ⟨z, hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hZ_ne
        have hfinOrd : IsOfFinOrder z.1 := Z.subtype.isOfFinOrder (isOfFinOrder_of_finite z)
        exact hz (Subtype.ext
          ((isMulTorsionFree_iff_forall_isOfFinOrder.mp ‹IsMulTorsionFree H›) z.1 hfinOrd))
      have hZ_len : 0 < hirschLength Z :=
        Nat.pos_of_ne_zero fun h0 ↦ hZ_inf (hirschLength_eq_zero_iff_finite.mp h0)
      have hQ_lt : hirschLength Q < n := by
        have hadd : hirschLength H = hirschLength Z + hirschLength Q :=
          hirschLength_eq_add_quotient Z
        omega
      have hQ_res : IsResiduallyPFinite Q p := ih (hirschLength Q) hQ_lt rfl
      have hπg : π g ≠ 1 := fun h1 ↦ hgz ((QuotientGroup.eq_one_iff g).mp h1)
      obtain ⟨Nbar, _, _, hNbar_p, hgNbar⟩ := (isResiduallyPFinite_iff.mp hQ_res) (π g) hπg
      have hker : Nbar.comap π = ((QuotientGroup.mk' Nbar).comp π).ker := by
        ext y; simp [QuotientGroup.eq_one_iff]
      exact ⟨Nbar.comap π, inferInstance, hker ▸ Subgroup.finiteIndex_ker _,
        hNbar_p.quotient_comap π, hgNbar⟩

end Group

/-! ### 4. `[Nontrivial]` Separation and Sharpness Witnesses -/

section Witnesses

/-- The finite cyclic $2$-group `Multiplicative (ZMod 2)` is residually $2$-finite. -/
theorem Multiplicative.isResiduallyPFinite_zmod_two :
    Group.IsResiduallyPFinite (Multiplicative (ZMod 2)) 2 := by
  rw [Group.isResiduallyPFinite_iff]
  intro g hg
  have hP : IsPGroup 2 (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup _)) :=
    IsPGroup.of_card (n := 1) (by
      rw [Nat.card_congr QuotientGroup.quotientBot.toEquiv, Nat.card_congr Multiplicative.toAdd,
        Nat.card_eq_fintype_card]
      exact ZMod.card 2)
  exact ⟨⊥, inferInstance, inferInstance, hP, fun h ↦ hg (Subgroup.mem_bot.mp h)⟩

/-- The finite cyclic $2$-group `Multiplicative (ZMod 2)` is not residually $3$-finite. -/
theorem Multiplicative.not_isResiduallyPFinite_zmod_two_three :
    ¬ Group.IsResiduallyPFinite (Multiplicative (ZMod 2)) 3 := by
  intro h
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg1 : g ≠ 1 := by decide
  obtain ⟨N, _, _, hN_p, hgN⟩ := (Group.isResiduallyPFinite_iff.mp h) g hg1
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hq1 : (g : Multiplicative (ZMod 2) ⧸ N) ≠ 1 := fun h1 ↦
    hgN ((QuotientGroup.eq_one_iff g).mp h1)
  have hdvd3 : 3 ∣ orderOf (g : Multiplicative (ZMod 2) ⧸ N) := hN_p.dvd_orderOf hq1
  have hsq : (g : Multiplicative (ZMod 2) ⧸ N) ^ 2 = 1 := by
    rw [← QuotientGroup.mk_pow]
    have hg2 : g ^ 2 = 1 := by
      apply Multiplicative.toAdd.injective
      change (2 : ℕ) • (1 : ZMod 2) = 0
      decide
    rw [hg2, QuotientGroup.mk_one]
  have hdvd2 : orderOf (g : Multiplicative (ZMod 2) ⧸ N) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have : 3 ∣ 2 := hdvd3.trans hdvd2
  omega

/-- The divisible torsion-free abelian group `Multiplicative ℚ` fails to be residually
`p`-finite for every `p : ℕ`. -/
theorem Group.not_isResiduallyPFinite_multiplicative_rat (p : ℕ) :
    ¬ Group.IsResiduallyPFinite (Multiplicative ℚ) p :=
  fun h ↦ not_residuallyFinite_multiplicative_rat h.residuallyFinite

/-- By Gruenberg's theorem, the integer Heisenberg group `TauCeti.HeisenbergGroup ℤ` is
residually `p`-finite for every prime `p`. -/
theorem TauCeti.HeisenbergGroup.isResiduallyPFinite_int (p : ℕ) [Fact p.Prime] :
    Group.IsResiduallyPFinite (HeisenbergGroup ℤ) p :=
  Group.isResiduallyPFinite_of_fg_isMulTorsionFree_isNilpotent p

/-- Positive `[Nontrivial]` witnesses for `Group.IsResiduallyPFinite`: `Multiplicative ℤ` and
`FreeGroup (Fin 2)` are residually `p`-finite for every prime `p`, `TauCeti.HeisenbergGroup ℤ` is
non-commutative and residually `p`-finite for every prime `p`, and `Multiplicative (ZMod 2)` is
residually $2$-finite. -/
theorem Group.exists_nontrivial_isResiduallyPFinite_witnesses (p : ℕ) [Fact p.Prime] :
    (Nontrivial (Multiplicative ℤ) ∧ IsResiduallyPFinite (Multiplicative ℤ) p) ∧
      (Nontrivial (FreeGroup (Fin 2)) ∧ IsResiduallyPFinite (FreeGroup (Fin 2)) p) ∧
      (Nontrivial (TauCeti.HeisenbergGroup ℤ) ∧
        ¬ IsMulCommutative (TauCeti.HeisenbergGroup ℤ) ∧
        IsResiduallyPFinite (TauCeti.HeisenbergGroup ℤ) p) ∧
      (Nontrivial (Multiplicative (ZMod 2)) ∧ IsResiduallyPFinite (Multiplicative (ZMod 2)) 2) :=
  ⟨⟨inferInstance, Multiplicative.isResiduallyPFinite_int p⟩,
   ⟨inferInstance, FreeGroup.isResiduallyPFinite p⟩,
   ⟨⟨⟨⟨1, 0, 0⟩, 1, fun h ↦ one_ne_zero (congrArg TauCeti.HeisenbergGroup.x h)⟩⟩,
    fun h ↦ by
      have hcomm := congrArg TauCeti.HeisenbergGroup.z
        (mul_comm' (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) ⟨0, 1, 0⟩)
      simp at hcomm,
    TauCeti.HeisenbergGroup.isResiduallyPFinite_int p⟩,
   ⟨inferInstance, Multiplicative.isResiduallyPFinite_zmod_two⟩⟩

/-- Sharpness of Gruenberg's theorem: `Multiplicative (ZMod 2)` is finitely generated, nilpotent,
and residually $2$-finite yet not residually $3$-finite (so torsion-freeness is essential), while
`Multiplicative ℚ` is infinite, nilpotent, and torsion-free yet not residually `p`-finite for any
`p : ℕ` (so finite generation is essential). -/
theorem Group.gruenberg_sharpness_witnesses (p : ℕ) :
    (Nontrivial (Multiplicative (ZMod 2)) ∧ Group.FG (Multiplicative (ZMod 2)) ∧
      IsNilpotent (Multiplicative (ZMod 2)) ∧ IsResiduallyPFinite (Multiplicative (ZMod 2)) 2 ∧
      ¬ IsResiduallyPFinite (Multiplicative (ZMod 2)) 3) ∧
    (Infinite (Multiplicative ℚ) ∧ IsNilpotent (Multiplicative ℚ) ∧
      IsMulTorsionFree (Multiplicative ℚ) ∧ ¬ IsResiduallyPFinite (Multiplicative ℚ) p) :=
  ⟨⟨inferInstance, inferInstance, inferInstance,
    Multiplicative.isResiduallyPFinite_zmod_two,
    Multiplicative.not_isResiduallyPFinite_zmod_two_three⟩,
   ⟨inferInstance, inferInstance, inferInstance,
    Group.not_isResiduallyPFinite_multiplicative_rat p⟩⟩

end Witnesses

end
