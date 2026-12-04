module

public import PaperLib.AlgebraicGeometry.Curves.FiniteMorphism
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spherical Systems of Generators, Stabilizer Sets, and Hurwitz Covers

This module develops reusable group-theoretic and algebro-geometric infrastructure for finite
branched Galois covers of algebraic curves under standard Lean axioms:

1. **Spherical systems of generators and branch stabilizers**
   (`IsSphericalSystem`, `HasSphericalType`, `HasSphericalTypePerm`, `branchStabilizer`,
   `fullStabilizerSet`, `stabilizerSet`, `IsDisjointSphericalPair`).
2. **Galois coset fixed-point counting**
   (`smul_mk_eq_self_iff_mem_branchStabilizer`, `fiberFixedPointCount`,
   `fiberFixedPointCount_mul_orderOf`, `fixedPointCount`,
   `fixedPointCount_pos_iff_mem_stabilizerSet`).
3. **Cleared-denominator and rational Hurwitz genus formulas with geometric curve bridge**
   (`hurwitz_cleared_iff_rat`, `hurwitz_tameSum_iff_cleared`, `hurwitz_genus_unique_left`,
   `hurwitz_genus_unique_right`, `hurwitz_cleared_of_ramificationDegree_eq`,
   `hurwitz_rat_of_ramificationDegree_eq`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Curves.SphericalCover.IsSphericalSystem`: an `r`-tuple generating `G`
  whose ordered product is `1`.
* `PaperLib.AlgebraicGeometry.Curves.SphericalCover.HasSphericalType` and
  `PaperLib.AlgebraicGeometry.Curves.SphericalCover.HasSphericalTypePerm`: ordered and
  permutation-invariant spherical types.
* `PaperLib.AlgebraicGeometry.Curves.SphericalCover.branchStabilizer`,
  `PaperLib.AlgebraicGeometry.Curves.SphericalCover.fullStabilizerSet`,
  `PaperLib.AlgebraicGeometry.Curves.SphericalCover.stabilizerSet`, and
  `PaperLib.AlgebraicGeometry.Curves.SphericalCover.IsDisjointSphericalPair`: cyclic branch
  stabilizers, conjugate stabilizer sets, and disjointness for diagonal product actions.
* `PaperLib.AlgebraicGeometry.Curves.SphericalCover.fiberFixedPointCount` and
  `PaperLib.AlgebraicGeometry.Curves.SphericalCover.fixedPointCount`: fixed-point counts on Galois
  coset fibers `G ⧸ ⟨a i⟩`.

## Main results

* `PaperLib.AlgebraicGeometry.Curves.SphericalCover.fiberFixedPointCount_mul_orderOf`:
  double-counting identity relating coset fixed points to conjugacy hits in `⟨t⟩`.
* `PaperLib.AlgebraicGeometry.Curves.SphericalCover.fixedPointCount_pos_iff_mem_stabilizerSet`:
  support characterization of non-identity fixed-point counts.
* `PaperLib.AlgebraicGeometry.Curves.SphericalCover.hurwitz_cleared_iff_rat` and
  `PaperLib.AlgebraicGeometry.Curves.SphericalCover.hurwitz_tameSum_iff_cleared`:
  equivalences among tame-ramification, cleared-denominator integer, and rational Hurwitz relations.
* `PaperLib.AlgebraicGeometry.Curves.SphericalCover.hurwitz_cleared_of_ramificationDegree_eq` and
  `PaperLib.AlgebraicGeometry.Curves.SphericalCover.hurwitz_rat_of_ramificationDegree_eq`:
  bridges from `PaperLib.AlgebraicGeometry.Curves.Hom.riemann_hurwitz` in characteristic zero.

## References

* S. A. Broughton, *Classifying finite group actions on surfaces of low genus*,
  J. Pure Appl. Algebra **69** (1991), 233–270, doi:10.1016/0022-4049(91)90021-s.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  1977, doi:10.1007/978-1-4757-3849-0.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, Graduate Texts in Mathematics **254**,
  Springer-Verlag, 2009, doi:10.1007/978-3-540-76878-4.
-/

universe u

namespace PaperLib.AlgebraicGeometry.Curves.SphericalCover

/-! ### Spherical systems of generators and branch stabilizers -/

section SphericalSystems

variable (G : Type*) [Group G]

/-- An $r$-tuple $a : \mathrm{Fin}\,r \to G$ is a **spherical system of generators** of $G$ if its
entries generate $G$ and their ordered product equals $1$. -/
public def IsSphericalSystem {r : ℕ} (a : Fin r → G) : Prop :=
  Subgroup.closure (Set.range a) = ⊤ ∧ (List.ofFn a).prod = 1

/-- Definitional equation for `IsSphericalSystem`. -/
public theorem isSphericalSystem_def {r : ℕ} (a : Fin r → G) :
    IsSphericalSystem G a =
      (Subgroup.closure (Set.range a) = ⊤ ∧ (List.ofFn a).prod = 1) := by
  rfl

/-- A tuple `a : Fin r → G` is a spherical system iff its range generates `G` and its ordered
product equals `1`. -/
@[grind =]
public theorem isSphericalSystem_iff {r : ℕ} (a : Fin r → G) :
    IsSphericalSystem G a ↔ Subgroup.closure (Set.range a) = ⊤ ∧ (List.ofFn a).prod = 1 := by
  exact Iff.rfl

/-- A spherical system `a` has **ordered spherical type** `m : Fin r → ℕ` if
`orderOf (a i) = m i` for every `i : Fin r`. -/
public def HasSphericalType {r : ℕ} (m : Fin r → ℕ) (a : Fin r → G) : Prop :=
  IsSphericalSystem G a ∧ ∀ i, orderOf (a i) = m i

/-- Definitional equation for `HasSphericalType`. -/
public theorem hasSphericalType_def {r : ℕ} (m : Fin r → ℕ) (a : Fin r → G) :
    HasSphericalType G m a = (IsSphericalSystem G a ∧ ∀ i, orderOf (a i) = m i) := by rfl

/-- A tuple `a : Fin r → G` has ordered spherical type `m` iff it is a spherical system with
`orderOf (a i) = m i` for all `i`. -/
@[grind =]
public theorem hasSphericalType_iff {r : ℕ} (m : Fin r → ℕ) (a : Fin r → G) :
    HasSphericalType G m a ↔ IsSphericalSystem G a ∧ ∀ i, orderOf (a i) = m i := by
  exact Iff.rfl

/-- A spherical system `a` has **spherical type up to permutation** `m : Fin r → ℕ` if there is a
permutation `τ` of `Fin r` with `orderOf (a i) = m (τ i)` for all `i`. -/
public def HasSphericalTypePerm {r : ℕ} (m : Fin r → ℕ) (a : Fin r → G) : Prop :=
  IsSphericalSystem G a ∧ ∃ τ : Equiv.Perm (Fin r), ∀ i, orderOf (a i) = m (τ i)

/-- Definitional equation for `HasSphericalTypePerm`. -/
public theorem hasSphericalTypePerm_def {r : ℕ} (m : Fin r → ℕ) (a : Fin r → G) :
    HasSphericalTypePerm G m a =
      (IsSphericalSystem G a ∧ ∃ τ : Equiv.Perm (Fin r), ∀ i, orderOf (a i) = m (τ i)) := by
  rfl

/-- A tuple `a : Fin r → G` has spherical type `m` up to permutation iff it is a spherical
system whose element orders permute `m`. -/
@[grind =]
public theorem hasSphericalTypePerm_iff {r : ℕ} (m : Fin r → ℕ) (a : Fin r → G) :
    HasSphericalTypePerm G m a ↔
      IsSphericalSystem G a ∧ ∃ τ : Equiv.Perm (Fin r), ∀ i, orderOf (a i) = m (τ i) := by
  exact Iff.rfl

variable {G}

/-- Every tuple with ordered spherical type `m` has spherical type `m` up to permutation. -/
public theorem HasSphericalType.hasSphericalTypePerm {r : ℕ} {m : Fin r → ℕ} {a : Fin r → G}
    (h : HasSphericalType G m a) : HasSphericalTypePerm G m a :=
  ⟨h.1, Equiv.refl _, h.2⟩

/-- In a finite group, every entry of a spherical type is positive and divides `|G|`. -/
public theorem HasSphericalType.order_pos_and_dvd_card [Fintype G] {r : ℕ} {m : Fin r → ℕ}
    {a : Fin r → G} (h : HasSphericalType G m a) (i : Fin r) :
    0 < m i ∧ m i ∣ Fintype.card G := by
  rw [← h.2 i]; exact ⟨orderOf_pos (a i), orderOf_dvd_card⟩

/-- Spherical systems of generators transfer across group isomorphisms. -/
public theorem IsSphericalSystem.map_mulEquiv {H : Type*} [Group H] {r : ℕ} {a : Fin r → G}
    (e : G ≃* H) (ha : IsSphericalSystem G a) : IsSphericalSystem H (e ∘ a) := by
  refine ⟨?_, ?_⟩
  · rw [Set.range_comp]
    change Subgroup.closure (e.toMonoidHom '' Set.range a) = ⊤
    rw [← MonoidHom.map_closure, ha.1]
    exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
  · rw [← List.map_ofFn]
    change (List.map e.toMonoidHom (List.ofFn a)).prod = 1
    rw [← map_list_prod, ha.2, map_one]

/-- The cyclic branch stabilizer subgroup $\langle t \rangle \le G$ generated by `t : G`. -/
public def branchStabilizer (t : G) : Subgroup G := Subgroup.zpowers t

/-- Definitional equation for `branchStabilizer t`. -/
public theorem branchStabilizer_def (t : G) : branchStabilizer t = Subgroup.zpowers t := by rfl

/-- An element `x` lies in `branchStabilizer t` iff `x` is an integer power of `t`. -/
@[grind =]
public theorem mem_branchStabilizer_iff (t x : G) :
    x ∈ branchStabilizer t ↔ ∃ j : ℤ, t ^ j = x :=
  Subgroup.mem_zpowers_iff

/-- The cardinality of `branchStabilizer t` equals `orderOf t`. -/
@[grind =]
public theorem natCard_branchStabilizer (t : G) :
    Nat.card (branchStabilizer t) = orderOf t :=
  Nat.card_zpowers t

/-- For a finite group `G`, the coset fiber `G ⧸ branchStabilizer t` has cardinality
`|G| / orderOf t`. -/
public theorem natCard_quotient_branchStabilizer [Fintype G] (t : G) :
    Nat.card (G ⧸ branchStabilizer t) = Fintype.card G / orderOf t := by
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (branchStabilizer t)
  rw [Nat.card_eq_fintype_card, natCard_branchStabilizer] at hmul
  exact Nat.eq_div_of_mul_eq_left (orderOf_pos t).ne' hmul.symm

/-- The full stabilizer set
$\Sigma(a) = \{g a_i^j g^{-1} \mid g \in G,\, j \in \mathbb{Z},\, i \in \mathrm{Fin}\,r\}$. -/
public def fullStabilizerSet {r : ℕ} (a : Fin r → G) : Set G :=
  {x : G | ∃ (i : Fin r) (g : G) (j : ℤ), x = g * a i ^ j * g⁻¹}

/-- Definitional equation for `fullStabilizerSet a`. -/
public theorem fullStabilizerSet_def {r : ℕ} (a : Fin r → G) :
    fullStabilizerSet a = {x : G | ∃ (i : Fin r) (g : G) (j : ℤ), x = g * a i ^ j * g⁻¹} := by
  rfl

/-- Membership characterization for `fullStabilizerSet a`. -/
@[grind =]
public theorem mem_fullStabilizerSet_iff {r : ℕ} (a : Fin r → G) (x : G) :
    x ∈ fullStabilizerSet a ↔ ∃ (i : Fin r) (g : G) (j : ℤ), x = g * a i ^ j * g⁻¹ := by
  exact Iff.rfl

/-- For any nonempty tuple `a`, `1 ∈ fullStabilizerSet a`. -/
public theorem one_mem_fullStabilizerSet {r : ℕ} [Nonempty (Fin r)] (a : Fin r → G) :
    (1 : G) ∈ fullStabilizerSet a :=
  let ⟨i⟩ := ‹Nonempty (Fin r)›; ⟨i, 1, 0, by simp⟩

/-- The non-identity stabilizer set of `a : Fin r → G`: all elements `x ≠ 1` conjugate into some
branch stabilizer `branchStabilizer (a i)`. -/
public def stabilizerSet {r : ℕ} (a : Fin r → G) : Set G :=
  {x : G | x ≠ 1 ∧ ∃ (i : Fin r) (g : G), g⁻¹ * x * g ∈ branchStabilizer (a i)}

/-- Definitional equation for `stabilizerSet a`. -/
public theorem stabilizerSet_def {r : ℕ} (a : Fin r → G) :
    stabilizerSet a =
      {x : G | x ≠ 1 ∧ ∃ (i : Fin r) (g : G), g⁻¹ * x * g ∈ branchStabilizer (a i)} := by
  rfl

/-- An element `x` lies in `stabilizerSet a` iff `x ≠ 1` and `x` is conjugate to an integer
power of some `a i`. -/
@[grind =]
public theorem mem_stabilizerSet_iff {r : ℕ} (a : Fin r → G) (x : G) :
    x ∈ stabilizerSet a ↔ x ≠ 1 ∧ ∃ (i : Fin r) (g : G) (j : ℤ), x = g * a i ^ j * g⁻¹ := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨i, g, j, hj⟩
    have hj' : a i ^ j = g⁻¹ * x * g := hj
    refine ⟨i, g, j, ?_⟩
    rw [hj']; group
  · rintro ⟨i, g, j, rfl⟩; exact ⟨i, g, j, by group⟩

/-- The non-identity stabilizer set equals `fullStabilizerSet a \ {1}`. -/
public theorem stabilizerSet_eq_fullStabilizerSet_diff_one {r : ℕ} (a : Fin r → G) :
    stabilizerSet a = fullStabilizerSet a \ {1} := by
  ext x; simp [mem_stabilizerSet_iff, mem_fullStabilizerSet_iff, and_comm]

/-- The identity element does not belong to `stabilizerSet a`. -/
public theorem one_notMem_stabilizerSet {r : ℕ} (a : Fin r → G) : (1 : G) ∉ stabilizerSet a :=
  fun h ↦ h.1 rfl

/-- `stabilizerSet a` is closed under conjugation in `G`. -/
public theorem conj_mem_stabilizerSet_iff {r : ℕ} (a : Fin r → G) (x h : G) :
    h * x * h⁻¹ ∈ stabilizerSet a ↔ x ∈ stabilizerSet a := by
  simp only [mem_stabilizerSet_iff]
  constructor
  · rintro ⟨hne, i, g, j, hEq⟩
    refine ⟨fun hx ↦ hne (by simp [hx]), i, h⁻¹ * g, j, ?_⟩
    simpa [mul_assoc] using congrArg (fun y ↦ h⁻¹ * y * h) hEq
  · rintro ⟨hne, i, g, j, rfl⟩
    refine ⟨fun hEq ↦ hne ?_, i, h * g, j, by group⟩
    simpa [mul_assoc] using congrArg (fun y ↦ h⁻¹ * y * h) hEq

/-- Two generator tuples `a` and `b` form a **disjoint spherical pair** if their non-identity
stabilizer sets are disjoint (guaranteeing a free diagonal action on a product of covers). -/
public def IsDisjointSphericalPair {r₁ r₂ : ℕ} (a : Fin r₁ → G) (b : Fin r₂ → G) : Prop :=
  Disjoint (stabilizerSet a) (stabilizerSet b)

/-- Definitional equation for `IsDisjointSphericalPair`. -/
public theorem isDisjointSphericalPair_def {r₁ r₂ : ℕ} (a : Fin r₁ → G) (b : Fin r₂ → G) :
    IsDisjointSphericalPair a b = Disjoint (stabilizerSet a) (stabilizerSet b) := by rfl

/-- Two generator tuples form a disjoint spherical pair iff their non-identity stabilizer sets
are disjoint. -/
@[grind =]
public theorem isDisjointSphericalPair_iff {r₁ r₂ : ℕ} (a : Fin r₁ → G) (b : Fin r₂ → G) :
    IsDisjointSphericalPair a b ↔ Disjoint (stabilizerSet a) (stabilizerSet b) := by
  exact Iff.rfl

/-- Symmetry of `IsDisjointSphericalPair`. -/
public theorem IsDisjointSphericalPair.symm {r₁ r₂ : ℕ} {a : Fin r₁ → G} {b : Fin r₂ → G}
    (h : IsDisjointSphericalPair a b) : IsDisjointSphericalPair b a := Disjoint.symm h

/-- For nonempty tuples, `IsDisjointSphericalPair a b` is equivalent to
$\Sigma(a) \cap \Sigma(b) = \{1\}$. -/
public theorem isDisjointSphericalPair_iff_fullStabilizerSet_inter {r₁ r₂ : ℕ}
    [Nonempty (Fin r₁)] [Nonempty (Fin r₂)] (a : Fin r₁ → G) (b : Fin r₂ → G) :
    IsDisjointSphericalPair a b ↔ fullStabilizerSet a ∩ fullStabilizerSet b = {1} := by
  rw [isDisjointSphericalPair_iff, stabilizerSet_eq_fullStabilizerSet_diff_one,
    stabilizerSet_eq_fullStabilizerSet_diff_one, Set.disjoint_iff]
  constructor
  · intro h; ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨ha, hb⟩ ↦ by_contra fun hx ↦ h ⟨⟨ha, hx⟩, ⟨hb, hx⟩⟩,
      fun hx ↦ hx ▸ ⟨one_mem_fullStabilizerSet a, one_mem_fullStabilizerSet b⟩⟩
  · intro h x ⟨⟨ha, hx⟩, ⟨hb, _⟩⟩
    exact hx (Set.mem_singleton_iff.mp (h ▸ ⟨ha, hb⟩))

/-! ### Galois coset fixed-point counting -/

/-- Left multiplication by `g` fixes the coset `h ⟨t⟩` iff `h⁻¹ * g * h ∈ ⟨t⟩`. -/
public theorem smul_mk_eq_self_iff_mem_branchStabilizer (t g h : G) :
    g • (h : G ⧸ branchStabilizer t) = (h : G ⧸ branchStabilizer t) ↔
      h⁻¹ * g * h ∈ branchStabilizer t := by
  change (QuotientGroup.mk (g * h) : G ⧸ branchStabilizer t) = QuotientGroup.mk h ↔ _
  rw [QuotientGroup.eq]
  constructor
  · intro hh
    have hEq : h⁻¹ * g * h = ((g * h)⁻¹ * h)⁻¹ := by group
    rw [hEq]; exact (branchStabilizer t).inv_mem hh
  · intro hh
    have hEq : (g * h)⁻¹ * h = (h⁻¹ * g * h)⁻¹ := by group
    rw [hEq]; exact (branchStabilizer t).inv_mem hh

/-- The number of fixed points of `g : G` on the Galois coset fiber `G ⧸ ⟨t⟩`. -/
public noncomputable def fiberFixedPointCount (t g : G) : ℕ :=
  Nat.card {c : G ⧸ branchStabilizer t // g • c = c}

/-- Definitional equation for `fiberFixedPointCount t g`. -/
public theorem fiberFixedPointCount_def (t g : G) :
    fiberFixedPointCount t g = Nat.card {c : G ⧸ branchStabilizer t // g • c = c} := by rfl

/-- The identity element fixes every coset in `G ⧸ ⟨t⟩`. -/
public theorem fiberFixedPointCount_one [Fintype G] (t : G) :
    fiberFixedPointCount t 1 = Fintype.card G / orderOf t := by
  rw [fiberFixedPointCount_def, ← natCard_quotient_branchStabilizer t]
  exact Nat.card_congr
    ⟨Subtype.val, fun c ↦ ⟨c, one_smul G c⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `fiberFixedPointCount t g` depends only on the conjugacy class of `g` in `G`. -/
public theorem fiberFixedPointCount_conj (t g x : G) :
    fiberFixedPointCount t (x * g * x⁻¹) = fiberFixedPointCount t g := by
  rw [fiberFixedPointCount_def, fiberFixedPointCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦
        ⟨x⁻¹ • c, by rw [← mul_smul]; simpa [mul_smul] using congrArg (x⁻¹ • ·) hc⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨x • c, by simpa [mul_smul] using congrArg (x • ·) hc⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (by simp) }

/-- **Galois coset double-counting identity**: for any finite group `G` and `t, g : G`,
`fiberFixedPointCount t g * orderOf t = |{x : G | x⁻¹ * g * x ∈ ⟨t⟩}|`. -/
public theorem fiberFixedPointCount_mul_orderOf [Finite G] (t g : G) :
    fiberFixedPointCount t g * orderOf t =
      Nat.card {x : G // x⁻¹ * g * x ∈ branchStabilizer t} := by
  classical
  let := Fintype.ofFinite G
  have hcardL : fiberFixedPointCount t g =
      (Finset.univ.filter (fun c : G ⧸ branchStabilizer t ↦ g • c = c)).card := by
    rw [fiberFixedPointCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcardR : Nat.card {x : G // x⁻¹ * g * x ∈ branchStabilizer t} =
      (Finset.univ.filter (fun x : G ↦ x⁻¹ * g * x ∈ branchStabilizer t)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcardL, hcardR, ← natCard_branchStabilizer t, Nat.card_eq_fintype_card]
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : G ↦ x⁻¹ * g * x ∈ branchStabilizer t),
      (x : G ⧸ branchStabilizer t) ∈
        Finset.univ.filter (fun c : G ⧸ branchStabilizer t ↦ g • c = c) := fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (smul_mk_eq_self_iff_mem_branchStabilizer t g x).mpr hx
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hconst : ∀ c ∈ Finset.univ.filter (fun c : G ⧸ branchStabilizer t ↦ g • c = c),
      (Finset.filter (fun x : G ↦ (x : G ⧸ branchStabilizer t) = c)
        (Finset.univ.filter (fun x : G ↦ x⁻¹ * g * x ∈ branchStabilizer t))).card =
        Fintype.card (branchStabilizer t) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective c
    have hfib : Finset.filter (fun x : G ↦
          (x : G ⧸ branchStabilizer t) = (x₀ : G ⧸ branchStabilizer t))
        (Finset.univ.filter (fun x : G ↦ x⁻¹ * g * x ∈ branchStabilizer t)) =
        Finset.univ.filter (fun x : G ↦
          (x : G ⧸ branchStabilizer t) = (x₀ : G ⧸ branchStabilizer t)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hx; rw [← smul_mk_eq_self_iff_mem_branchStabilizer, hx, hc]
    rw [hfib, ← Finset.card_univ]
    refine Finset.card_bij
      (fun (x : G) hx ↦
        (⟨x₀⁻¹ * x, QuotientGroup.eq.mp (Finset.mem_filter.mp hx).2.symm⟩ : branchStabilizer t))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ mul_left_cancel (congrArg Subtype.val heq))
      (fun ⟨h, hh⟩ _ ↦ ⟨x₀ * h, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact QuotientGroup.eq.mpr (by simpa using hh), Subtype.ext (inv_mul_cancel_left x₀ h)⟩)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

/-- Exact division formula for `fiberFixedPointCount t g` in a finite group. -/
public theorem fiberFixedPointCount_eq_div [Finite G] (t g : G) :
    fiberFixedPointCount t g =
      Nat.card {x : G // x⁻¹ * g * x ∈ branchStabilizer t} / orderOf t := by
  let := Fintype.ofFinite G
  exact Nat.eq_div_of_mul_eq_left (orderOf_pos t).ne' (fiberFixedPointCount_mul_orderOf t g)

/-- If no conjugate of `g` lies in `⟨t⟩`, then `g` has no fixed points on `G ⧸ ⟨t⟩`. -/
public theorem fiberFixedPointCount_eq_zero_of_forall_notMem (t g : G)
    (h : ∀ x : G, x⁻¹ * g * x ∉ branchStabilizer t) : fiberFixedPointCount t g = 0 := by
  rw [fiberFixedPointCount_def]
  have hempty : IsEmpty {c : G ⧸ branchStabilizer t // g • c = c} := ⟨fun ⟨c, hc⟩ ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    exact h x ((smul_mk_eq_self_iff_mem_branchStabilizer t g x).mp hc)⟩
  let : Fintype {c : G ⧸ branchStabilizer t // g • c = c} := Fintype.ofIsEmpty
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

/-- If every conjugate of `g` lies in `⟨t⟩`, then `g` fixes all `|G| / orderOf t` cosets. -/
public theorem fiberFixedPointCount_eq_card_div_orderOf_of_forall_mem [Fintype G] (t g : G)
    (h : ∀ x : G, x⁻¹ * g * x ∈ branchStabilizer t) :
    fiberFixedPointCount t g = Fintype.card G / orderOf t := by
  rw [fiberFixedPointCount_eq_div]
  have hcard : Nat.card {x : G // x⁻¹ * g * x ∈ branchStabilizer t} = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨Subtype.val, fun x ↦ ⟨x, h x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard]

/-- In a finite abelian group, `g ∈ ⟨t⟩` fixes all `|A| / orderOf t` cosets in `A ⧸ ⟨t⟩`. -/
public theorem fiberFixedPointCount_eq_card_div_orderOf_of_comm {A : Type*} [CommGroup A]
    [Fintype A] (t g : A) (h : g ∈ branchStabilizer t) :
    fiberFixedPointCount t g = Fintype.card A / orderOf t :=
  fiberFixedPointCount_eq_card_div_orderOf_of_forall_mem t g fun x ↦ by
    simpa [mul_comm, mul_left_comm] using h

/-- Total fixed-point count of a non-identity element `g : G` on a Galois `G`-cover branched
with spherical generators `a : Fin r → G`. -/
public noncomputable def fixedPointCount {r : ℕ} (a : Fin r → G) (g : G) : ℕ :=
  ∑ i : Fin r, fiberFixedPointCount (a i) g

/-- Definitional equation for `fixedPointCount a g`. -/
public theorem fixedPointCount_def {r : ℕ} (a : Fin r → G) (g : G) :
    fixedPointCount a g = ∑ i : Fin r, fiberFixedPointCount (a i) g := by rfl

/-- `fixedPointCount a g` is a class function on `G`. -/
public theorem fixedPointCount_conj {r : ℕ} (a : Fin r → G) (g x : G) :
    fixedPointCount a (x * g * x⁻¹) = fixedPointCount a g := by
  simp only [fixedPointCount_def, fiberFixedPointCount_conj]

/-- Any non-identity element outside `stabilizerSet a` fixes zero branch-fiber points. -/
public theorem fixedPointCount_eq_zero_of_notMem_stabilizerSet {r : ℕ} (a : Fin r → G) {g : G}
    (hg1 : g ≠ 1) (hg : g ∉ stabilizerSet a) : fixedPointCount a g = 0 := by
  rw [fixedPointCount_def]
  exact Finset.sum_eq_zero fun i _ ↦
    fiberFixedPointCount_eq_zero_of_forall_notMem (a i) g fun x hx ↦ hg ⟨hg1, i, x, hx⟩

/-- For a finite group `G` and `g ≠ 1`, `0 < fixedPointCount a g` iff `g ∈ stabilizerSet a`. -/
public theorem fixedPointCount_pos_iff_mem_stabilizerSet [Finite G] {r : ℕ} (a : Fin r → G)
    {g : G} (hg1 : g ≠ 1) : 0 < fixedPointCount a g ↔ g ∈ stabilizerSet a := by
  constructor
  · intro hpos; by_contra hnot
    rw [fixedPointCount_eq_zero_of_notMem_stabilizerSet a hg1 hnot] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rintro ⟨_, i, x, hx⟩
    rw [fixedPointCount_def]
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, ?_⟩
    rw [fiberFixedPointCount_def]
    have : Nonempty {c : G ⧸ branchStabilizer (a i) // g • c = c} :=
      ⟨⟨x, (smul_mk_eq_self_iff_mem_branchStabilizer (a i) g x).mpr hx⟩⟩
    exact Nat.card_pos

end SphericalSystems

/-! ### Hurwitz genus relations and bridge to
`PaperLib.AlgebraicGeometry.Curves.Hom.riemann_hurwitz` -/

/-- Equivalence between the cleared-denominator integer Hurwitz identity (for any positive common
multiple `M` of the branch orders `m i`) and the rational Hurwitz genus formula
$2g_C - 2 = d\bigl(2g_B - 2 + \sum_i (1 - 1/m_i)\bigr)$. -/
public theorem hurwitz_cleared_iff_rat {r : ℕ} (gC gB d M : ℕ) (m : Fin r → ℕ) (hM : 0 < M)
    (hm : ∀ i, 0 < m i) (hdvd : ∀ i, m i ∣ M) :
    2 * ((gC : ℤ) - 1) * (M : ℤ) =
        (d : ℤ) * (2 * ((gB : ℤ) - 1) * (M : ℤ) +
          ∑ i : Fin r, ((M : ℤ) - ((M / m i : ℕ) : ℤ))) ↔
      2 * (gC : ℚ) - 2 =
        (d : ℚ) * (2 * (gB : ℚ) - 2 + ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹)) := by
  have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsum :
      ((∑ i : Fin r, ((M : ℤ) - ((M / m i : ℕ) : ℤ)) : ℤ) : ℚ) =
        (M : ℚ) * ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmi_ne : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_div (hdvd i) hmi_ne,
      div_eq_mul_inv]
    ring
  constructor
  · intro h
    have hq := congrArg (Int.cast (R := ℚ)) h
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_add, hsum] at hq
    push_cast at hq
    apply mul_right_cancel₀ hM_ne
    linarith
  · intro h
    suffices hq : ((2 * ((gC : ℤ) - 1) * (M : ℤ) : ℤ) : ℚ) =
        (((d : ℤ) * (2 * ((gB : ℤ) - 1) * (M : ℤ) +
          ∑ i : Fin r, ((M : ℤ) - ((M / m i : ℕ) : ℤ))) : ℤ) : ℚ) by
      exact_mod_cast hq
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_add, hsum]
    push_cast
    have hmul := congrArg (fun x : ℚ ↦ x * (M : ℚ)) h
    linarith

/-- When every branch order `m i` divides both `d` and a positive common multiple `M`, the tame
ramification sum form of Riemann–Hurwitz is equivalent to the cleared-denominator integer form. -/
public theorem hurwitz_tameSum_iff_cleared {r : ℕ} (gC gB d M : ℕ) (m : Fin r → ℕ) (hM : 0 < M)
    (hm : ∀ i, 0 < m i) (hdvd_d : ∀ i, m i ∣ d) (hdvd_M : ∀ i, m i ∣ M) :
    2 * (gC : ℤ) - 2 =
        (d : ℤ) * (2 * (gB : ℤ) - 2) +
          ∑ i : Fin r, ((d / m i : ℕ) : ℤ) * ((m i : ℤ) - 1) ↔
      2 * ((gC : ℤ) - 1) * (M : ℤ) =
        (d : ℤ) * (2 * ((gB : ℤ) - 1) * (M : ℤ) +
          ∑ i : Fin r, ((M : ℤ) - ((M / m i : ℕ) : ℤ))) := by
  have hM_ne : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM.ne'
  have hsum :
      (∑ i : Fin r, ((d / m i : ℕ) : ℤ) * ((m i : ℤ) - 1)) * (M : ℤ) =
        (d : ℤ) * ∑ i : Fin r, ((M : ℤ) - ((M / m i : ℕ) : ℤ)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdm : ((d / m i : ℕ) : ℤ) * (m i : ℤ) = (d : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd_d i)
    have hMm : ((M / m i : ℕ) : ℤ) * (m i : ℤ) = (M : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd_M i)
    have hmi_ne : (m i : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (hm i).ne'
    have hcross : ((d / m i : ℕ) : ℤ) * (M : ℤ) = (d : ℤ) * ((M / m i : ℕ) : ℤ) :=
      mul_right_cancel₀ hmi_ne (by linear_combination (M : ℤ) * hdm - (d : ℤ) * hMm)
    linear_combination (M : ℤ) * hdm - hcross
  constructor
  · intro h
    have hmul := congrArg (fun z : ℤ ↦ z * (M : ℤ)) h
    rw [add_mul, hsum] at hmul
    linarith
  · intro h
    apply mul_right_cancel₀ hM_ne
    rw [add_mul, hsum]
    linarith

/-- The cleared-denominator Hurwitz relation uniquely determines the cover genus `gC`. -/
public theorem hurwitz_genus_unique_left {r : ℕ} {gC₁ gC₂ gB d M : ℕ} {m : Fin r → ℕ}
    (hM : 0 < M)
    (h₁ : 2 * ((gC₁ : ℤ) - 1) * (M : ℤ) =
      (d : ℤ) * (2 * ((gB : ℤ) - 1) * (M : ℤ) +
        ∑ i : Fin r, ((M : ℤ) - ((M / m i : ℕ) : ℤ))))
    (h₂ : 2 * ((gC₂ : ℤ) - 1) * (M : ℤ) =
      (d : ℤ) * (2 * ((gB : ℤ) - 1) * (M : ℤ) +
        ∑ i : Fin r, ((M : ℤ) - ((M / m i : ℕ) : ℤ)))) : gC₁ = gC₂ := by
  have heq : 2 * ((gC₁ : ℤ) - 1) = 2 * ((gC₂ : ℤ) - 1) :=
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr hM.ne') (h₁.trans h₂.symm)
  omega

/-- The cleared-denominator Hurwitz relation uniquely determines `gB` when `0 < d` and `0 < M`. -/
public theorem hurwitz_genus_unique_right {r : ℕ} {gC gB₁ gB₂ d M : ℕ} {m : Fin r → ℕ}
    (hd : 0 < d) (hM : 0 < M)
    (h₁ : 2 * ((gC : ℤ) - 1) * (M : ℤ) =
      (d : ℤ) * (2 * ((gB₁ : ℤ) - 1) * (M : ℤ) +
        ∑ i : Fin r, ((M : ℤ) - ((M / m i : ℕ) : ℤ))))
    (h₂ : 2 * ((gC : ℤ) - 1) * (M : ℤ) =
      (d : ℤ) * (2 * ((gB₂ : ℤ) - 1) * (M : ℤ) +
        ∑ i : Fin r, ((M : ℤ) - ((M / m i : ℕ) : ℤ)))) : gB₁ = gB₂ := by
  have hinner := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd.ne') (h₁.symm.trans h₂)
  have heq := mul_right_cancel₀ (Int.natCast_ne_zero.mpr hM.ne') (add_right_cancel hinner)
  omega

section HurwitzCurveBridge

open CategoryTheory _root_.AlgebraicGeometry
open scoped PaperLib.AlgebraicGeometry.Curves

variable {k : Type u} [Field k] {C B : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}

/-- **Geometric-to-cleared-denominator Hurwitz bridge**: for a dominant morphism `f : C ⟶ B` over
a characteristic-zero exact constant field `k` whose ramification divisor degree equals the Galois
branching sum $\sum_i (\deg f / m_i)(m_i - 1)$, the genera satisfy the cleared-denominator integer
Hurwitz identity. -/
public theorem hurwitz_cleared_of_ramificationDegree_eq [CharZero k] (f : C ⟶ B)
    (hC : IsIntegrallyClosedIn k C.toScheme.functionField)
    (hB : IsIntegrallyClosedIn k B.toScheme.functionField) {r : ℕ} (M : ℕ) (m : Fin r → ℕ)
    (hM : 0 < M) (hm : ∀ i, 0 < m i)
    (hdvd_d : ∀ i, m i ∣ PaperLib.AlgebraicGeometry.Curves.Hom.degree f)
    (hdvd_M : ∀ i, m i ∣ M)
    (hram : TauCeti.AlgebraicGeometry.SchemeWeilDivisor.relativeDegree (C.toScheme ↘ Spec (.of k))
        (PaperLib.AlgebraicGeometry.Curves.Hom.ramificationDivisor f
          (PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.of_charZero f)) =
      ∑ i : Fin r,
        ((PaperLib.AlgebraicGeometry.Curves.Hom.degree f / m i : ℕ) : ℤ) *
          ((m i : ℤ) - 1)) :
    2 * ((C.toScheme.genus k : ℤ) - 1) * (M : ℤ) =
      (PaperLib.AlgebraicGeometry.Curves.Hom.degree f : ℤ) *
        (2 * ((B.toScheme.genus k : ℤ) - 1) * (M : ℤ) +
          ∑ i : Fin r, ((M : ℤ) - ((M / m i : ℕ) : ℤ))) := by
  have hrh := PaperLib.AlgebraicGeometry.Curves.Hom.riemann_hurwitz f hC hB
    (PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.of_charZero f)
  rw [hram] at hrh
  exact (hurwitz_tameSum_iff_cleared (C.toScheme.genus k) (B.toScheme.genus k)
    (PaperLib.AlgebraicGeometry.Curves.Hom.degree f) M m hM hm hdvd_d hdvd_M).mp hrh

/-- **Geometric-to-rational Hurwitz bridge**: under the hypotheses of
`hurwitz_cleared_of_ramificationDegree_eq`, the genera satisfy the classical rational Hurwitz
formula $2g(C) - 2 = \deg(f)(2g(B) - 2 + \sum_i (1 - 1/m_i))$. -/
public theorem hurwitz_rat_of_ramificationDegree_eq [CharZero k] (f : C ⟶ B)
    (hC : IsIntegrallyClosedIn k C.toScheme.functionField)
    (hB : IsIntegrallyClosedIn k B.toScheme.functionField) {r : ℕ} (m : Fin r → ℕ)
    (hm : ∀ i, 0 < m i) (hdvd_d : ∀ i, m i ∣ PaperLib.AlgebraicGeometry.Curves.Hom.degree f)
    (hram : TauCeti.AlgebraicGeometry.SchemeWeilDivisor.relativeDegree (C.toScheme ↘ Spec (.of k))
        (PaperLib.AlgebraicGeometry.Curves.Hom.ramificationDivisor f
          (PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.of_charZero f)) =
      ∑ i : Fin r,
        ((PaperLib.AlgebraicGeometry.Curves.Hom.degree f / m i : ℕ) : ℤ) *
          ((m i : ℤ) - 1)) :
    2 * (C.toScheme.genus k : ℚ) - 2 =
      (PaperLib.AlgebraicGeometry.Curves.Hom.degree f : ℚ) *
        (2 * (B.toScheme.genus k : ℚ) - 2 +
          ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹)) :=
  (hurwitz_cleared_iff_rat (C.toScheme.genus k) (B.toScheme.genus k)
    (PaperLib.AlgebraicGeometry.Curves.Hom.degree f)
    (PaperLib.AlgebraicGeometry.Curves.Hom.degree f) m
    (PaperLib.AlgebraicGeometry.Curves.Hom.degree_pos f) hm hdvd_d).mp
    (hurwitz_cleared_of_ramificationDegree_eq f hC hB
      (PaperLib.AlgebraicGeometry.Curves.Hom.degree f) m
      (PaperLib.AlgebraicGeometry.Curves.Hom.degree_pos f) hm hdvd_d hdvd_d hram)

end HurwitzCurveBridge

/-! ### Private non-vacuity witnesses -/

section NonVacuityWitnesses

private def kleinFourTriple : Fin 3 → Multiplicative (ZMod 2 × ZMod 2) :=
  ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 1)]

private lemma hasSphericalType_kleinFourTriple :
    HasSphericalType (Multiplicative (ZMod 2 × ZMod 2)) ![2, 2, 2] kleinFourTriple := by
  refine ⟨⟨?_, by decide⟩, ?_⟩
  · rw [eq_top_iff]
    rintro x _
    obtain ⟨⟨a, b⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = x :=
      ⟨Multiplicative.toAdd x, rfl⟩
    fin_cases a <;> fin_cases b
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨1, rfl⟩
    · exact Subgroup.subset_closure ⟨0, rfl⟩
    · exact Subgroup.subset_closure ⟨2, rfl⟩
  · intro i
    fin_cases i <;> exact orderOf_eq_prime (p := 2) (by decide) (by decide)

private lemma fiberFixedPointCount_eq_zero_of_sq_eq_one {A : Type*} [CommGroup A]
    {t g : A} (hsq : t ^ 2 = 1) (hg1 : g ≠ 1) (hgt : g ≠ t) :
    fiberFixedPointCount t g = 0 := by
  refine fiberFixedPointCount_eq_zero_of_forall_notMem t g fun x hx ↦ ?_
  have hconj : x⁻¹ * g * x = g := by rw [mul_comm _ x, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hconj, mem_branchStabilizer_iff] at hx
  obtain ⟨j, hj⟩ := hx
  have hj2 : t ^ (j % 2) = t ^ j := by
    have hdiv : t ^ (2 * (j / 2)) = 1 := by
      rw [zpow_mul, show t ^ (2 : ℤ) = t ^ 2 from zpow_ofNat t 2, hsq, one_zpow]
    conv_rhs => rw [← Int.mul_ediv_add_emod j 2, zpow_add, hdiv, one_mul]
  rw [← hj2] at hj
  rcases Int.emod_two_eq_zero_or_one j with h | h <;> rw [h] at hj
  · exact hg1 (by simpa using hj.symm)
  · exact hgt (by simpa using hj.symm)

-- Positive witnesses for `IsSphericalSystem`, `HasSphericalType`, and `HasSphericalTypePerm`
private example : IsSphericalSystem (Multiplicative (ZMod 2 × ZMod 2)) kleinFourTriple :=
  hasSphericalType_kleinFourTriple.1

private example : HasSphericalType (Multiplicative (ZMod 2 × ZMod 2)) ![2, 2, 2] kleinFourTriple :=
  hasSphericalType_kleinFourTriple

-- Negative witnesses for `IsSphericalSystem` and `HasSphericalType`
private example : ¬ IsSphericalSystem (Multiplicative (ZMod 2 × ZMod 2)) (fun _ : Fin 3 ↦ 1) := by
  rintro ⟨htop, _⟩
  have hmem : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ∈
      Subgroup.closure (Set.range (fun _ : Fin 3 ↦ (1 : Multiplicative (ZMod 2 × ZMod 2)))) := by
    rw [htop]; trivial
  have hrange : Set.range (fun _ : Fin 3 ↦ (1 : Multiplicative (ZMod 2 × ZMod 2))) = {1} := by
    ext y; simp
  rw [hrange, Subgroup.closure_singleton_one, Subgroup.mem_bot] at hmem
  exact absurd hmem (by decide)

private example :
    ¬ HasSphericalType (Multiplicative (ZMod 2 × ZMod 2)) ![3, 2, 2] kleinFourTriple := by
  rintro ⟨_, hord⟩
  have h0 := hord 0
  rw [hasSphericalType_kleinFourTriple.2 0] at h0
  exact absurd h0 (by decide)

-- Positive and negative witnesses for `IsDisjointSphericalPair`
private example :
    IsDisjointSphericalPair
      (![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 0)] :
        Fin 2 → Multiplicative (ZMod 2 × ZMod 3))
      (![Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (0, 2)] :
        Fin 2 → Multiplicative (ZMod 2 × ZMod 3)) := by
  rw [isDisjointSphericalPair_iff, Set.disjoint_left]
  intro x hxa hxb
  rw [mem_stabilizerSet_iff] at hxa hxb
  obtain ⟨hx1, i, g, j, hxeq⟩ := hxa
  obtain ⟨_, k, h, l, hxeb⟩ := hxb
  have ha2 : ∀ u : Fin 2,
      (![Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 3)),
        Multiplicative.ofAdd (1, 0)] u) ^ 2 = 1 := by
    intro u; fin_cases u <;> decide
  have hb3 : ∀ v : Fin 2,
      (![Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 3)),
        Multiplicative.ofAdd (0, 2)] v) ^ 3 = 1 := by
    intro v; fin_cases v <;> decide
  have hx2 : x ^ 2 = 1 := by
    rw [hxeq, conj_pow, ← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast, ha2 i,
      one_zpow]
    group
  have hx3 : x ^ 3 = 1 := by
    rw [hxeb, conj_pow, ← zpow_natCast, ← zpow_mul, mul_comm l, zpow_mul, zpow_natCast, hb3 k,
      one_zpow]
    group
  have hx_eq : x = 1 := by
    calc x = x ^ 3 * (x ^ 2)⁻¹ := by group
      _ = 1 := by rw [hx3, hx2, inv_one, mul_one]
  exact hx1 hx_eq

private example : ¬ IsDisjointSphericalPair kleinFourTriple kleinFourTriple := by
  rw [isDisjointSphericalPair_iff, Set.not_disjoint_iff]
  exact ⟨Multiplicative.ofAdd (1, 0), ⟨by decide, 0, 1, 1, by decide⟩,
    ⟨by decide, 0, 1, 1, by decide⟩⟩

-- Positive and zero witnesses for `fiberFixedPointCount` and `fixedPointCount`
private example :
    fiberFixedPointCount (kleinFourTriple 0) (Multiplicative.ofAdd (1, 0)) = 2 ∧
      fiberFixedPointCount (kleinFourTriple 1) (Multiplicative.ofAdd (1, 0)) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [fiberFixedPointCount_eq_card_div_orderOf_of_comm _ _ ⟨1, by decide⟩,
      hasSphericalType_kleinFourTriple.2 0]
    decide
  · exact fiberFixedPointCount_eq_zero_of_sq_eq_one
      (t := kleinFourTriple 1) (g := Multiplicative.ofAdd (1, 0))
      (by decide) (by decide) (by decide)

private example :
    fixedPointCount kleinFourTriple (Multiplicative.ofAdd (1, 0)) = 2 := by
  rw [fixedPointCount_def, Fin.sum_univ_three]
  have h0 : fiberFixedPointCount (kleinFourTriple 0) (Multiplicative.ofAdd (1, 0)) = 2 := by
    rw [fiberFixedPointCount_eq_card_div_orderOf_of_comm _ _ ⟨1, by decide⟩,
      hasSphericalType_kleinFourTriple.2 0]
    decide
  have h1 := fiberFixedPointCount_eq_zero_of_sq_eq_one
    (t := kleinFourTriple 1) (g := Multiplicative.ofAdd (1, 0))
    (by decide) (by decide) (by decide)
  have h2 := fiberFixedPointCount_eq_zero_of_sq_eq_one
    (t := kleinFourTriple 2) (g := Multiplicative.ofAdd (1, 0))
    (by decide) (by decide) (by decide)
  rw [h0, h1, h2]

private example :
    fixedPointCount
      (![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 0)] :
        Fin 2 → Multiplicative (ZMod 2 × ZMod 3))
      (Multiplicative.ofAdd (0, 1)) = 0 := by
  refine fixedPointCount_eq_zero_of_notMem_stabilizerSet _ (by decide) ?_
  rw [mem_stabilizerSet_iff]
  rintro ⟨_, i, g, j, hEq⟩
  have hsq : ∀ u : Fin 2,
      (![Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 3)),
        Multiplicative.ofAdd (1, 0)] u) ^ 2 = 1 := by
    intro u; fin_cases u <;> decide
  have h2 : (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 3))) ^ 2 = 1 := by
    rw [hEq, conj_pow, ← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast, hsq i,
      one_zpow]
    group
  exact absurd h2 (by decide)

-- Positive and negative witnesses for `hurwitz_cleared_iff_rat`
private example :
    (2 * ((0 : ℕ) : ℚ) - 2 =
      (4 : ℚ) * (2 * ((0 : ℕ) : ℚ) - 2 + ∑ i : Fin 3, (1 - ((![2, 2, 2] i : ℚ))⁻¹))) ∧
    (2 * ((1 : ℕ) : ℚ) - 2 =
      (4 : ℚ) * (2 * ((0 : ℕ) : ℚ) - 2 + ∑ i : Fin 4, (1 - ((![2, 2, 2, 2] i : ℚ))⁻¹))) := by
  constructor
  · refine (hurwitz_cleared_iff_rat 0 0 4 4 ![2, 2, 2] (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)).mp ?_
    norm_num [Fin.sum_univ_three]
  · refine (hurwitz_cleared_iff_rat 1 0 4 4 ![2, 2, 2, 2] (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)).mp ?_
    norm_num [Fin.sum_univ_four]

private example :
    ¬ (2 * ((1 : ℕ) : ℚ) - 2 =
      (4 : ℚ) * (2 * ((0 : ℕ) : ℚ) - 2 + ∑ i : Fin 3, (1 - ((![2, 2, 2] i : ℚ))⁻¹))) := by
  intro h
  have h1 := (hurwitz_cleared_iff_rat 1 0 4 4 ![2, 2, 2] (by decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)).mpr h
  norm_num [Fin.sum_univ_three] at h1

end NonVacuityWitnesses

end PaperLib.AlgebraicGeometry.Curves.SphericalCover
