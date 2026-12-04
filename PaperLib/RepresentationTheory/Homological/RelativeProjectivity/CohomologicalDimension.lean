module

public import PaperLib.RepresentationTheory.Induction.RelativeProjectivity
public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import PaperLib.RepresentationTheory.Homological.RelativeProjectivity.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import TauCeti.Data.ENat.LeastBound
import TauCeti.RepresentationTheory.Homological.GroupCohomology.DimensionShift

/-!
# Discrete Cohomological Dimension of Groups

This module defines the discrete `k`-cohomological dimension `Rep.cohomologicalDimension k G : ℕ∞`
of a group `G` over a commutative ring `k` and establishes its fundamental structural properties and
obstructions:

- **Definitions and dimension-shifting**: `Rep.HasCohomologicalDimensionLE` and
  `Rep.cohomologicalDimension`, upward dimension-shifting single-degree criterion
  (`Rep.hasCohomologicalDimensionLE_iff_isZero_succ`), and the three-way equivalence
  (`Rep.cohomologicalDimension_le_tfae`).
- **Functoriality and dimension zero**: isomorphism invariance (`Rep.cohomologicalDimension_congr`),
  subgroup monotonicity (`Rep.cohomologicalDimension_subgroup_le`), universal relative-projectivity
  and invertible-index equality (`Rep.cohomologicalDimension_subgroup_eq_of_isUnit_index`), and
  dimension-zero characterizations including Maschke's theorem
  (`Rep.cohomologicalDimension_eq_zero_of_isUnit_natCard`).
- **Torsion and modular obstructions**: infinite dimension for finite cyclic groups of non-unit
  order (`Rep.cohomologicalDimension_eq_top_of_isCyclic_of_not_isUnit_natCard`), the torsion
  obstruction over `ℤ` (`Rep.isMulTorsionFree_of_cohomologicalDimension_lt_top`), and modular
  prime-divisor infinite dimension (`Rep.cohomologicalDimension_eq_top_of_charP_of_dvd_natCard`).

## Main declarations

- `Rep.HasCohomologicalDimensionLE`, `Rep.cohomologicalDimension`,
  `Rep.cohomologicalDimension_le_nat_iff`, `Rep.hasCohomologicalDimensionLE_iff_isZero_succ`,
  `Rep.cohomologicalDimension_le_tfae`, `Rep.cohomologicalDimension_congr`,
  `Rep.cohomologicalDimension_subgroup_le`,
  `Rep.cohomologicalDimension_subgroup_eq_of_forall_isRelProjective`,
  `Rep.cohomologicalDimension_subgroup_eq_of_isUnit_index`,
  `Rep.cohomologicalDimension_eq_zero_iff`, `Rep.cohomologicalDimension_of_subsingleton_group`,
  `Rep.cohomologicalDimension_of_subsingleton_ring`,
  `Rep.cohomologicalDimension_eq_zero_of_isUnit_natCard`: discrete cohomological dimension API.
- `Rep.cohomologicalDimension_eq_top_of_isCyclic_of_not_isUnit_natCard`,
  `Rep.eq_one_of_isOfFinOrder_of_cohomologicalDimension_lt_top`,
  `Rep.isMulTorsionFree_of_cohomologicalDimension_lt_top`,
  `Rep.cohomologicalDimension_int_eq_top_of_finite`,
  `Rep.cohomologicalDimension_eq_top_of_dvd_natCard_of_natCast_eq_zero`,
  `Rep.cohomologicalDimension_eq_top_of_charP_of_dvd_natCard`: torsion and modular obstructions.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace Rep

noncomputable section

section CohomologicalDimension

/-- A group `G` has `k`-cohomological dimension at most `n` if `H^m(G, A) = 0` for every
representation `A : Rep k G` and every degree `m > n`. -/
def HasCohomologicalDimensionLE (k G : Type u) [CommRing k] [Group G] (n : ℕ) : Prop :=
  ∀ (A : Rep.{u} k G) (m : ℕ), n < m → Limits.IsZero (groupCohomology A m)

/-- Definitional unfolding of `Rep.HasCohomologicalDimensionLE`. -/
theorem hasCohomologicalDimensionLE_def (k G : Type u) [CommRing k] [Group G] (n : ℕ) :
    HasCohomologicalDimensionLE k G n =
      (∀ (A : Rep.{u} k G) (m : ℕ), n < m → Limits.IsZero (groupCohomology A m)) :=
  (rfl)

/-- Equivalence unfolding `Rep.HasCohomologicalDimensionLE k G n` to vanishing of `H^m(G, A)` for
all `A : Rep k G` and `m > n`. -/
@[simp, grind =]
theorem hasCohomologicalDimensionLE_iff {k G : Type u} [CommRing k] [Group G] {n : ℕ} :
    HasCohomologicalDimensionLE k G n ↔
      ∀ (A : Rep.{u} k G) (m : ℕ), n < m → Limits.IsZero (groupCohomology A m) :=
  Iff.rfl

/-- Upward closure of `Rep.HasCohomologicalDimensionLE` in the degree bound `n`. -/
theorem HasCohomologicalDimensionLE.mono {k G : Type u} [CommRing k] [Group G] {m n : ℕ}
    (h : HasCohomologicalDimensionLE k G m) (hmn : m ≤ n) :
    HasCohomologicalDimensionLE k G n :=
  fun A d hd ↦ h A d (hmn.trans_lt hd)

/-- The discrete `k`-cohomological dimension `cd_k(G) ∈ ℕ∞` of a group `G` over a commutative ring
`k`, defined as the infimum in `ℕ∞` of all natural numbers `n` such that
`HasCohomologicalDimensionLE k G n` holds (with `sInf ∅ = ⊤`). -/
def cohomologicalDimension (k G : Type u) [CommRing k] [Group G] : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | HasCohomologicalDimensionLE k G n})

/-- Definitional unfolding of `Rep.cohomologicalDimension`. -/
theorem cohomologicalDimension_def (k G : Type u) [CommRing k] [Group G] :
    cohomologicalDimension k G =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | HasCohomologicalDimensionLE k G n}) :=
  (rfl)

private theorem cohomologicalDimension_eq_leastENatBound (k G : Type u) [CommRing k] [Group G] :
    cohomologicalDimension k G = TauCeti.leastENatBound (HasCohomologicalDimensionLE k G) := by
  refine le_antisymm (TauCeti.le_leastENatBound_iff.mpr fun n hn ↦ sInf_le ⟨n, hn, rfl⟩) ?_
  refine le_sInf ?_
  rintro _ ⟨n, hn, rfl⟩
  exact TauCeti.leastENatBound_le hn

/-- Order characterization of `Rep.cohomologicalDimension`: `cd_k(G) ≤ n` in `ℕ∞` if and only if
`G` has `k`-cohomological dimension at most `n`. -/
@[simp]
theorem cohomologicalDimension_le_nat_iff {k G : Type u} [CommRing k] [Group G] (n : ℕ) :
    cohomologicalDimension k G ≤ (n : ℕ∞) ↔ HasCohomologicalDimensionLE k G n := by
  rw [cohomologicalDimension_eq_leastENatBound]
  exact TauCeti.leastENatBound_le_iff_of_monotone (fun _ _ hmn h ↦ h.mono hmn) n

/-- Characterization of infinite `k`-cohomological dimension: `cd_k(G) = ⊤` if and only if
`HasCohomologicalDimensionLE k G n` fails for every `n : ℕ`. -/
@[simp]
theorem cohomologicalDimension_eq_top_iff {k G : Type u} [CommRing k] [Group G] :
    cohomologicalDimension k G = ⊤ ↔ ∀ n : ℕ, ¬ HasCohomologicalDimensionLE k G n := by
  rw [cohomologicalDimension_eq_leastENatBound, TauCeti.leastENatBound_eq_top_iff]

/-- **Single-degree dimension-shifting criterion**: `G` has `k`-cohomological dimension at most `n`
if and only if `H^{n+1}(G, A) = 0` for every representation `A : Rep k G`. -/
theorem hasCohomologicalDimensionLE_iff_isZero_succ {k G : Type u} [CommRing k] [Group G]
    (n : ℕ) :
    HasCohomologicalDimensionLE k G n ↔
      ∀ A : Rep.{u} k G, Limits.IsZero (groupCohomology A (n + 1)) := by
  refine ⟨fun h A ↦ h A (n + 1) (Nat.lt_succ_self n), fun h ↦ ?_⟩
  have hshift (d : ℕ) : ∀ A : Rep.{u} k G, Limits.IsZero (groupCohomology A (n + 1 + d)) := by
    induction d with
    | zero => exact h
    | succ d ih =>
      intro A
      have heq : n + 1 + (d + 1) = (n + d) + 2 := by omega
      rw [heq]
      exact (TauCeti.groupCohomology.isZero_dimensionShiftUp_iff A (n + d)).mp
        (by simpa [Nat.add_right_comm, Nat.add_assoc] using ih (dimensionShiftUp A))
  intro A m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hm)
  exact hshift d A

/-- **Three-way equivalence for bounded discrete cohomological dimension**:
1. `cohomologicalDimension k G ≤ (n : ℕ∞)`;
2. `HasCohomologicalDimensionLE k G n`;
3. `∀ A : Rep k G, IsZero (groupCohomology A (n + 1))`. -/
theorem cohomologicalDimension_le_tfae (k G : Type u) [CommRing k] [Group G] (n : ℕ) :
    List.TFAE
      [cohomologicalDimension k G ≤ (n : ℕ∞),
       HasCohomologicalDimensionLE k G n,
       ∀ A : Rep.{u} k G, Limits.IsZero (groupCohomology A (n + 1))] := by
  tfae_have 1 ↔ 2 := cohomologicalDimension_le_nat_iff n
  tfae_have 2 ↔ 3 := hasCohomologicalDimensionLE_iff_isZero_succ n
  tfae_finish

/-- Transport of `HasCohomologicalDimensionLE` along a multiplicative equivalence `e : G ≃* H`. -/
theorem HasCohomologicalDimensionLE.of_mulEquiv {k G H : Type u} [CommRing k] [Group G] [Group H]
    (e : G ≃* H) {n : ℕ} (hG : HasCohomologicalDimensionLE k G n) :
    HasCohomologicalDimensionLE k H n := by
  intro B m hm
  let eIso : groupCohomology (Rep.res e.toMonoidHom B) m ≅ groupCohomology B m :=
    groupCohomology.mapIso e (LinearEquiv.refl k B.V) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) m
  exact (hG (Rep.res e.toMonoidHom B) m hm).of_iso eIso.symm

/-- Equivalence of `HasCohomologicalDimensionLE` across a group isomorphism `e : G ≃* H`. -/
theorem hasCohomologicalDimensionLE_congr {k G H : Type u} [CommRing k] [Group G] [Group H]
    (e : G ≃* H) (n : ℕ) :
    HasCohomologicalDimensionLE k G n ↔ HasCohomologicalDimensionLE k H n :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- **Isomorphism invariance of discrete cohomological dimension**: isomorphic groups have equal
`k`-cohomological dimension. -/
theorem cohomologicalDimension_congr {k G H : Type u} [CommRing k] [Group G] [Group H]
    (e : G ≃* H) :
    cohomologicalDimension k G = cohomologicalDimension k H := by
  rw [cohomologicalDimension_eq_leastENatBound, cohomologicalDimension_eq_leastENatBound]
  exact le_antisymm
    (TauCeti.leastENatBound_antitone fun _ ↦ HasCohomologicalDimensionLE.of_mulEquiv e.symm)
    (TauCeti.leastENatBound_antitone fun _ ↦ HasCohomologicalDimensionLE.of_mulEquiv e)

/-- Subgroup monotonicity of `HasCohomologicalDimensionLE` via Shapiro's isomorphism. -/
theorem HasCohomologicalDimensionLE.subgroup {k G : Type u} [CommRing k] [Group G]
    (S : Subgroup G) {n : ℕ} (hG : HasCohomologicalDimensionLE k G n) :
    HasCohomologicalDimensionLE k S n := fun B m hm ↦
  (hG (Rep.coind S.subtype B) m hm).of_iso (groupCohomology.coindIso B m).symm

/-- **Subgroup monotonicity of discrete cohomological dimension**: for every subgroup `S ≤ G`,
`cd_k(S) ≤ cd_k(G)`. -/
theorem cohomologicalDimension_subgroup_le {k G : Type u} [CommRing k] [Group G]
    (S : Subgroup G) :
    cohomologicalDimension k S ≤ cohomologicalDimension k G := by
  rw [cohomologicalDimension_eq_leastENatBound, cohomologicalDimension_eq_leastENatBound]
  exact TauCeti.leastENatBound_antitone fun _ ↦ HasCohomologicalDimensionLE.subgroup S

/-- **Cohomological dimension equality under universal relative projectivity**: if `S ≤ G` has
finite index and every `A : Rep k G` is relatively `S`-projective, then `cd_k(S) = cd_k(G)`. -/
theorem cohomologicalDimension_subgroup_eq_of_forall_isRelProjective {k G : Type u} [CommRing k]
    [Group G] (S : Subgroup G) [S.FiniteIndex] (hrel : ∀ A : Rep.{u} k G, A.IsRelProjective S) :
    cohomologicalDimension k S = cohomologicalDimension k G := by
  refine le_antisymm (cohomologicalDimension_subgroup_le S) ?_
  rw [cohomologicalDimension_eq_leastENatBound, cohomologicalDimension_eq_leastENatBound]
  exact TauCeti.leastENatBound_antitone fun _ hS A m hm ↦
    (hrel A).isZero_groupCohomology_of_res (hS (Rep.res S.subtype A) m hm)

/-- **Invertible-index cohomological dimension equality**: if `S ≤ G` has finite index and
`(S.index : k)` is invertible in `k`, then `cd_k(S) = cd_k(G)`. -/
theorem cohomologicalDimension_subgroup_eq_of_isUnit_index {k G : Type u} [CommRing k] [Group G]
    (S : Subgroup G) [S.FiniteIndex] (hunit : IsUnit (S.index : k)) :
    cohomologicalDimension k S = cohomologicalDimension k G :=
  cohomologicalDimension_subgroup_eq_of_forall_isRelProjective S
    (isRelProjective_of_isUnit_index S hunit)

/-- **Dimension-zero characterization**: `cd_k(G) = 0` if and only if `H^1(G, A) = 0` for every
representation `A : Rep k G`. -/
@[simp]
theorem cohomologicalDimension_eq_zero_iff {k G : Type u} [CommRing k] [Group G] :
    cohomologicalDimension k G = 0 ↔
      ∀ A : Rep.{u} k G, Limits.IsZero (groupCohomology A 1) := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, cohomologicalDimension_le_nat_iff,
    hasCohomologicalDimensionLE_iff_isZero_succ]

/-- Every subsingleton (trivial) group has `k`-cohomological dimension `0`. -/
theorem cohomologicalDimension_of_subsingleton_group (k G : Type u) [CommRing k] [Group G]
    [Subsingleton G] :
    cohomologicalDimension k G = 0 :=
  cohomologicalDimension_eq_zero_iff.mpr fun A ↦
    isZero_groupCohomology_succ_of_subsingleton A 0

/-- Over a subsingleton (zero) commutative ring `k`, every group `G` has `k`-cohomological
dimension `0`. -/
theorem cohomologicalDimension_of_subsingleton_ring (k G : Type u) [CommRing k] [Subsingleton k]
    [Group G] :
    cohomologicalDimension k G = 0 :=
  cohomologicalDimension_eq_zero_iff.mpr fun A ↦ by
    have : Subsingleton (groupCohomology A 1) := Module.subsingleton k (groupCohomology A 1)
    exact ModuleCat.isZero_of_subsingleton _

/-- **Maschke dimension-zero theorem**: if `G` is finite and `(Nat.card G : k)` is a unit in `k`,
then `cd_k(G) = 0`. -/
theorem cohomologicalDimension_eq_zero_of_isUnit_natCard {k G : Type u} [CommRing k] [Group G]
    [Finite G] (hunit : IsUnit (Nat.card G : k)) :
    cohomologicalDimension k G = 0 :=
  cohomologicalDimension_eq_zero_iff.mpr fun A ↦ by
    have := groupCohomology.subsingleton_of_isUnit_natCard A hunit 0
    exact ModuleCat.isZero_of_subsingleton _

/-- For any finite cyclic group `C` such that `(Nat.card C : k)` is not a unit in `k`, the positive
even-degree cohomology `H^{2r}(C, k)` of the trivial representation `k` is nonzero for `r ≥ 1`. -/
theorem not_isZero_groupCohomology_trivial_even_of_not_isUnit_natCard
    {k C : Type u} [CommRing k] [Group C] [Finite C] [IsCyclic C]
    (hunit : ¬ IsUnit (Nat.card C : k)) (r : ℕ) [NeZero r] :
    ¬ Limits.IsZero (groupCohomology (Rep.trivial k C k) (2 * r)) := by
  classical
  have := Fintype.ofFinite C
  let : CommGroup C := IsCyclic.commGroup
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  let _ : NeZero (2 * r) := ⟨mul_ne_zero two_ne_zero (NeZero.ne r)⟩
  intro hzero
  have hsub := ModuleCat.subsingleton_of_isZero hzero
  let A := Rep.trivial k C k
  let x₀ : LinearMap.ker (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap :=
    ⟨1, by simp [A, Rep.applyAsHom, Rep.sub_hom]⟩
  have hx0 : Rep.FiniteCyclicGroup.groupCohomologyπEven A g hg (2 * r) (even_two_mul r) x₀ = 0 :=
    hsub.elim _ 0
  rw [Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff] at hx0
  obtain ⟨y, hy⟩ := hx0
  refine hunit (isUnit_iff_exists_inv.mpr ⟨y, ?_⟩)
  have hnorm : A.norm.asHom.hom.toLinearMap y = (Nat.card C : k) * y := by
    change (Rep.trivial k C k).ρ.norm y = (Nat.card C : k) * y
    simp [Representation.norm, Nat.card_eq_fintype_card, nsmul_eq_mul]
  exact hnorm ▸ hy

/-- For any finite cyclic group `C` whose order `(Nat.card C : k)` is not a unit in `k`, one has
`cd_k(C) = ⊤`. -/
theorem cohomologicalDimension_eq_top_of_isCyclic_of_not_isUnit_natCard
    {k C : Type u} [CommRing k] [Group C] [Finite C] [IsCyclic C]
    (hunit : ¬ IsUnit (Nat.card C : k)) :
    cohomologicalDimension k C = ⊤ := by
  rw [cohomologicalDimension_eq_top_iff]
  intro n hn
  exact not_isZero_groupCohomology_trivial_even_of_not_isUnit_natCard hunit (n + 1)
    (hn (Rep.trivial k C k) (2 * (n + 1)) (by omega))

/-- **Torsion obstruction to finite integral cohomological dimension** (elementwise form): if a
group `G : Type` satisfies `cohomologicalDimension ℤ G < ⊤`, then every element `g : G` of finite
order equals `1`. -/
theorem eq_one_of_isOfFinOrder_of_cohomologicalDimension_lt_top
    {G : Type} [Group G] (hcd : cohomologicalDimension ℤ G < ⊤) {g : G} (hg : IsOfFinOrder g) :
    g = 1 := by
  by_contra hg1
  have hord_gt : 1 < orderOf g :=
    Nat.lt_of_le_of_ne hg.orderOf_pos (Ne.symm (orderOf_eq_one_iff.not.mpr hg1))
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hord_gt.ne'
  let h : G := g ^ (orderOf g / p)
  have hord_h : orderOf h = p := by
    rw [orderOf_pow' g (Nat.div_pos (Nat.le_of_dvd hg.orderOf_pos hp_dvd) hp_prime.pos).ne',
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp_dvd), Nat.div_div_self hp_dvd hg.orderOf_pos.ne']
  let C : Subgroup G := Subgroup.zpowers h
  have hcardC : Nat.card C = p := by rw [Nat.card_zpowers, hord_h]
  have hfinC : Finite C := Nat.finite_of_card_ne_zero (hcardC ▸ hp_prime.ne_zero)
  have hcycC : IsCyclic C := Subgroup.isCyclic_zpowers h
  have hnot_unit : ¬ IsUnit (Nat.card C : ℤ) := by
    rw [hcardC, Int.isUnit_iff]
    have hp2 := hp_prime.two_le
    omega
  have hle := cohomologicalDimension_subgroup_le (k := ℤ) C
  rw [cohomologicalDimension_eq_top_of_isCyclic_of_not_isUnit_natCard hnot_unit, top_le_iff] at hle
  exact hcd.ne hle

/-- **Torsion obstruction to finite integral cohomological dimension** (`IsMulTorsionFree` form):
every group `G : Type` satisfying `cohomologicalDimension ℤ G < ⊤` is torsion-free. -/
theorem isMulTorsionFree_of_cohomologicalDimension_lt_top
    {G : Type} [Group G] (hcd : cohomologicalDimension ℤ G < ⊤) :
    IsMulTorsionFree G :=
  IsMulTorsionFree.of_not_isOfFinOrder fun _ hne hfin ↦
    hne (eq_one_of_isOfFinOrder_of_cohomologicalDimension_lt_top hcd hfin)

/-- Every nontrivial finite group `G : Type` has infinite integral cohomological dimension
`cohomologicalDimension ℤ G = ⊤`. -/
theorem cohomologicalDimension_int_eq_top_of_finite
    (G : Type) [Group G] [Finite G] [Nontrivial G] :
    cohomologicalDimension ℤ G = ⊤ := by
  by_contra hne
  obtain ⟨g, hg1⟩ := exists_ne (1 : G)
  exact hg1 (eq_one_of_isOfFinOrder_of_cohomologicalDimension_lt_top
    (lt_top_iff_ne_top.mpr hne) (isOfFinOrder_of_finite g))

/-- **Modular prime-divisor obstruction**: if `G` is a finite group, `p` is a prime dividing
`Nat.card G`, and `k` is a nontrivial commutative ring in which `(p : k) = 0`, then
`cohomologicalDimension k G = ⊤`. -/
theorem cohomologicalDimension_eq_top_of_dvd_natCard_of_natCast_eq_zero
    {k G : Type u} [CommRing k] [Nontrivial k] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp : p ∣ Nat.card G) (hpk : (p : k) = 0) :
    cohomologicalDimension k G = ⊤ := by
  have := Fintype.ofFinite G
  obtain ⟨h, hh⟩ := exists_prime_orderOf_dvd_card p (by rwa [Fintype.card_eq_nat_card])
  let C : Subgroup G := Subgroup.zpowers h
  have hcardC : Nat.card C = p := by rw [Nat.card_zpowers, hh]
  have hcycC : IsCyclic C := Subgroup.isCyclic_zpowers h
  have hnot_unit : ¬ IsUnit (Nat.card C : k) := by rw [hcardC, hpk]; exact not_isUnit_zero
  exact top_le_iff.mp (cohomologicalDimension_eq_top_of_isCyclic_of_not_isUnit_natCard
    (k := k) (C := C) hnot_unit ▸ cohomologicalDimension_subgroup_le (k := k) C)

/-- **Characteristic-`p` modular cohomological dimension**: if `G` is a finite group, `p` is a
prime dividing `Nat.card G`, and `k` is a nontrivial commutative ring of characteristic `p`, then
`cohomologicalDimension k G = ⊤`. -/
theorem cohomologicalDimension_eq_top_of_charP_of_dvd_natCard
    {k G : Type u} [CommRing k] [Nontrivial k] [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp : p ∣ Nat.card G) :
    cohomologicalDimension k G = ⊤ :=
  cohomologicalDimension_eq_top_of_dvd_natCard_of_natCast_eq_zero hp (CharP.cast_eq_zero k p)

end CohomologicalDimension

end

end Rep
