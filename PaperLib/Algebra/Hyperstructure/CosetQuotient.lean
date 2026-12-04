module

public import PaperLib.Algebra.Hyperstructure.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice

import Mathlib.Data.Matrix.Basic

/-!
# Krasner Multiplicative Orbit Quotients and Normal-Coset Unit Subgroups

Given an associative unital ring `A` and a subgroup `N : Subgroup Aˣ` of its unit group, Krasner's
quotient `KrasnerQuotient N` identifies elements along right multiplication by units in `N`
(`krasnerOrbitRel N x y ↔ ∃ u ∈ N, y = x * u`). This module develops the additive and
multiplicative algebra of `KrasnerQuotient N`:

1. **Right unit-orbit equivalence (`krasnerOrbitRel`, `krasnerOrbitSetoid`, `KrasnerQuotient`)**:
   equivalence laws, quotient carrier, canonical projection `KrasnerQuotient.mk N`, equality and
   zero-class characterizations, and preservation of `Nontrivial`.
2. **Unconditional additive `AddCanonicalHypergroup` structure**: for every ring `A` and every
   `N : Subgroup Aˣ` (without normality), `KrasnerQuotient N` carries `Zero`, `One`, `Neg`,
   `HyperAdd`, and `AddCanonicalHypergroup` (hence `Polygroup` and `AddMartyHypergroup`), with
   double-unit and single-unit membership characterizations for `HyperAdd.hadd`, the surjective
   additive inclusion homomorphism `KrasnerQuotient.mkAddInclHom N`, and the discrete isomorphism
   `KrasnerQuotient.botHypergroupEquiv` at `N = ⊥`.
3. **Normal-coset unit subgroups (`IsNormalUnitSubgroup`) and quotient multiplication**:
   the bilateral coset condition `x N = N x`, its setwise characterization
   `isNormalUnitSubgroup_iff_coset_eq`, automatic instances for `⊥` and over `CommRing`,
   `MonoidWithZero` multiplication with bilateral distributivity (`KrasnerQuotient.mul_hadd`,
   `KrasnerQuotient.hadd_mul`), `CommMonoidWithZero` over `CommRing`, constructive `Inv`, `Div`,
   and `CommGroupWithZero` over `Field`, and nontrivial positive and negative witnesses
   (`exists_isNormalUnitSubgroup`, `exists_not_isNormalUnitSubgroup`).

## Main declarations
- `krasnerOrbitRel`, `krasnerOrbitSetoid`, `KrasnerQuotient`, `KrasnerQuotient.mk`: right
  multiplicative `N`-orbit relation, setoid, quotient type, and canonical projection.
- `KrasnerQuotient.instCanonicalHypergroup`, `KrasnerQuotient.mem_hadd_mk_iff`,
  `KrasnerQuotient.mem_hadd_mk_iff_exists_single`, `KrasnerQuotient.mkAddInclHom`,
  `KrasnerQuotient.botHypergroupEquiv`: unconditional `AddCanonicalHypergroup` structure, hypersum
  characterizations, surjective inclusion homomorphism, and discrete equivalence at `N = ⊥`.
- `IsNormalUnitSubgroup`, `isNormalUnitSubgroup_iff_coset_eq`,
  `IsNormalUnitSubgroup.instBot`, `IsNormalUnitSubgroup.instOfCommRing`: Krasner's normal-coset
  condition `x N = N x`, setwise characterization, and automatic instances.
- `KrasnerQuotient.instMonoidWithZero`, `KrasnerQuotient.mul_hadd`, `KrasnerQuotient.hadd_mul`,
  `KrasnerQuotient.instCommMonoidWithZero`, `KrasnerQuotient.instCommGroupWithZero`: quotient
  monoid-with-zero, bilateral distributivity, commutative monoid-with-zero, and constructive
  quotient group-with-zero over fields.
- `exists_isNormalUnitSubgroup`, `exists_not_isNormalUnitSubgroup`: nontrivial positive and
  negative witnesses for `IsNormalUnitSubgroup`.
-/

@[expose] public section

/-! ### Section 1: Right Multiplicative Orbit Relation and `KrasnerQuotient` -/

section OrbitRelation
variable {A : Type*} [Ring A]

/-- Krasner's right multiplicative `N`-orbit relation on a ring `A`: `x` and `y` lie in the same
right `N`-coset if `y = x * u` for some unit `u ∈ N`. -/
def krasnerOrbitRel (N : Subgroup Aˣ) (x y : A) : Prop :=
  ∃ u ∈ N, y = x * (u : A)

/-- Definitional unfolding of `krasnerOrbitRel`. -/
lemma krasnerOrbitRel_def (N : Subgroup Aˣ) (x y : A) :
    krasnerOrbitRel N x y = ∃ u ∈ N, y = x * (u : A) := rfl

/-- Characterization of `krasnerOrbitRel N x y` by right multiplication by a unit in `N`. -/
@[grind =] lemma krasnerOrbitRel_iff {N : Subgroup Aˣ} {x y : A} :
    krasnerOrbitRel N x y ↔ ∃ u ∈ N, y = x * (u : A) := Iff.rfl

/-- Reflexivity of `krasnerOrbitRel N` witnessed by `1 ∈ N`. -/
lemma krasnerOrbitRel_refl (N : Subgroup Aˣ) (x : A) : krasnerOrbitRel N x x :=
  ⟨1, N.one_mem, (mul_one x).symm⟩

/-- Symmetry of `krasnerOrbitRel N` witnessed by unit inversion in `N`. -/
lemma krasnerOrbitRel_symm {N : Subgroup Aˣ} {x y : A} (h : krasnerOrbitRel N x y) :
    krasnerOrbitRel N y x := by
  rcases h with ⟨u, hu, rfl⟩
  exact ⟨u⁻¹, N.inv_mem hu, by rw [mul_assoc, Units.mul_inv, mul_one]⟩

/-- Transitivity of `krasnerOrbitRel N` witnessed by unit multiplication in `N`. -/
lemma krasnerOrbitRel_trans {N : Subgroup Aˣ} {x y z : A}
    (hxy : krasnerOrbitRel N x y) (hyz : krasnerOrbitRel N y z) :
    krasnerOrbitRel N x z := by
  rcases hxy with ⟨u, hu, rfl⟩; rcases hyz with ⟨v, hv, rfl⟩
  exact ⟨u * v, N.mul_mem hu hv, by rw [Units.val_mul, mul_assoc]⟩

/-- Setoid on `A` induced by the right multiplicative orbit relation `krasnerOrbitRel N`. -/
def krasnerOrbitSetoid (N : Subgroup Aˣ) : Setoid A :=
  ⟨krasnerOrbitRel N, krasnerOrbitRel_refl N, krasnerOrbitRel_symm, krasnerOrbitRel_trans⟩

/-- Krasner's multiplicative coset quotient `A / N` of a ring `A` modulo a subgroup `N ≤ Aˣ`. -/
def KrasnerQuotient (N : Subgroup Aˣ) : Type _ := Quotient (krasnerOrbitSetoid N)

end OrbitRelation

namespace KrasnerQuotient

section AdditiveStructure
variable {A : Type*} [Ring A]

/-- Canonical projection `A → KrasnerQuotient N` sending `x` to its right `N`-coset `x N`. -/
def mk (N : Subgroup Aˣ) (x : A) : KrasnerQuotient N := Quotient.mk'' x

/-- Definitional unfolding of `KrasnerQuotient.mk`. -/
lemma mk_def (N : Subgroup Aˣ) (x : A) : mk N x = Quotient.mk'' x := rfl

/-- Elimination principle for `KrasnerQuotient N` through `KrasnerQuotient.mk N`. -/
@[elab_as_elim] protected theorem ind {N : Subgroup Aˣ} {P : KrasnerQuotient N → Prop}
    (h : ∀ x : A, P (mk N x)) (q : KrasnerQuotient N) : P q := Quotient.ind h q

/-- Binary elimination principle for `KrasnerQuotient N` through `KrasnerQuotient.mk N`. -/
@[elab_as_elim] protected theorem ind₂ {N : Subgroup Aˣ}
    {P : KrasnerQuotient N → KrasnerQuotient N → Prop}
    (h : ∀ x y : A, P (mk N x) (mk N y)) (q₁ q₂ : KrasnerQuotient N) : P q₁ q₂ :=
  Quotient.ind₂ h q₁ q₂

/-- Ternary elimination principle for `KrasnerQuotient N` through `KrasnerQuotient.mk N`. -/
@[elab_as_elim] protected theorem ind₃ {N : Subgroup Aˣ}
    {P : KrasnerQuotient N → KrasnerQuotient N → KrasnerQuotient N → Prop}
    (h : ∀ x y z : A, P (mk N x) (mk N y) (mk N z)) (q₁ q₂ q₃ : KrasnerQuotient N) :
    P q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ h

/-- The canonical coset projection `KrasnerQuotient.mk N` is surjective. -/
theorem mk_surjective (N : Subgroup Aˣ) : Function.Surjective (mk N) := Quotient.mk''_surjective

/-- Coset equality in `KrasnerQuotient N`: `mk N x = mk N y ↔ ∃ u ∈ N, y = x * u`. -/
@[grind =] theorem mk_eq_mk_iff {N : Subgroup Aˣ} {x y : A} :
    mk N x = mk N y ↔ ∃ u ∈ N, y = x * (u : A) := Quotient.eq''

/-- Multiplying on the right by any unit `u ∈ N` preserves the `KrasnerQuotient N` class. -/
theorem mk_mul_unit_of_mem {N : Subgroup Aˣ} {u : Aˣ} (hu : u ∈ N) (x : A) :
    mk N (x * (u : A)) = mk N x := (mk_eq_mk_iff.mpr ⟨u, hu, rfl⟩).symm

/-- Scalar zero `0 = mk N 0` in `KrasnerQuotient N`. -/
instance instZero (N : Subgroup Aˣ) : Zero (KrasnerQuotient N) := ⟨mk N 0⟩

/-- Multiplicative identity candidate `1 = mk N 1` in `KrasnerQuotient N`. -/
instance instOne (N : Subgroup Aˣ) : One (KrasnerQuotient N) := ⟨mk N 1⟩

/-- The coset class of `0 : A` is `0` in `KrasnerQuotient N`. -/
@[simp, grind =] theorem mk_zero (N : Subgroup Aˣ) : mk N (0 : A) = 0 := rfl

/-- The coset class of `1 : A` is `1` in `KrasnerQuotient N`. -/
@[simp, grind =] theorem mk_one (N : Subgroup Aˣ) : mk N (1 : A) = 1 := rfl

/-- The zero coset in `KrasnerQuotient N` is the singleton `{0}`: `mk N x = 0 ↔ x = 0`. -/
@[simp, grind =] theorem mk_eq_zero_iff {N : Subgroup Aˣ} {x : A} : mk N x = 0 ↔ x = 0 := by
  rw [← mk_zero N, mk_eq_mk_iff]; constructor
  · rintro ⟨u, -, hu⟩; simpa [mul_assoc] using (congrArg (· * ((u⁻¹ : Aˣ) : A)) hu).symm
  · rintro rfl; exact ⟨1, N.one_mem, by simp⟩

/-- Symmetry form of `mk_eq_zero_iff`: `0 = mk N x ↔ x = 0`. -/
@[simp, grind =] theorem zero_eq_mk_iff {N : Subgroup Aˣ} {x : A} :
    (0 : KrasnerQuotient N) = mk N x ↔ x = 0 := by rw [eq_comm, mk_eq_zero_iff]

/-- Over any nontrivial ring `A`, `KrasnerQuotient N` is nontrivial since `mk N 1 ≠ 0`. -/
instance instNontrivial [Nontrivial A] (N : Subgroup Aˣ) : Nontrivial (KrasnerQuotient N) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (mk_eq_zero_iff.mp h)⟩⟩

/-- Well-defined unary negation `-mk N x = mk N (-x)` on `KrasnerQuotient N`. -/
instance instNeg (N : Subgroup Aˣ) : Neg (KrasnerQuotient N) where
  neg := Quotient.map' (- ·) fun x y ⟨u, hu, hy⟩ ↦ ⟨u, hu, by rw [hy, neg_mul]⟩

/-- Negating the coset class of `x` yields the coset class of `-x`. -/
@[simp, grind =] theorem neg_mk (N : Subgroup Aˣ) (x : A) : -mk N x = mk N (-x) := rfl

/-- Unconditional Krasner hyperaddition `mk N x ⊕ mk N y = {mk N (x * u + y * v) | u, v ∈ N}`
on `KrasnerQuotient N`. -/
instance instHyperAdd (N : Subgroup Aˣ) : HyperAdd (KrasnerQuotient N) where
  hadd := Quotient.lift₂
    (fun x y : A ↦ {q | ∃ u ∈ N, ∃ v ∈ N, q = mk N (x * (u : A) + y * (v : A))})
    fun x₁ y₁ x₂ y₂ hx hy ↦ by
      have hsub : ∀ {a₁ a₂ b₁ b₂ : A},
          krasnerOrbitRel N a₁ a₂ → krasnerOrbitRel N b₁ b₂ →
            {q | ∃ u ∈ N, ∃ v ∈ N, q = mk N (a₂ * (u : A) + b₂ * (v : A))} ⊆
              {q | ∃ u ∈ N, ∃ v ∈ N, q = mk N (a₁ * (u : A) + b₁ * (v : A))} := by
        rintro a₁ a₂ b₁ b₂ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ q ⟨u, hu, v, hv, rfl⟩
        exact ⟨a * u, N.mul_mem ha hu, b * v, N.mul_mem hb hv,
          by simp only [Units.val_mul, mul_assoc]⟩
      exact Set.Subset.antisymm
        (hsub (krasnerOrbitRel_symm hx) (krasnerOrbitRel_symm hy)) (hsub hx hy)

/-- Double-unit characterization of membership in a Krasner coset hypersum:
`mk N z ∈ mk N x + mk N y ↔ ∃ u ∈ N, ∃ v ∈ N, z = x * u + y * v`. -/
@[simp, grind =] theorem mem_hadd_mk_iff {N : Subgroup Aˣ} {x y z : A} :
    mk N z ∈ HyperAdd.hadd (mk N x) (mk N y) ↔
      ∃ u ∈ N, ∃ v ∈ N, z = x * (u : A) + y * (v : A) := by
  change mk N z ∈ {q | ∃ u ∈ N, ∃ v ∈ N, q = mk N (x * (u : A) + y * (v : A))} ↔ _
  simp only [Set.mem_ofPred]; constructor
  · rintro ⟨u, hu, v, hv, hmk⟩; rcases mk_eq_mk_iff.mp hmk.symm with ⟨t, ht, rfl⟩
    exact ⟨u * t, N.mul_mem hu ht, v * t, N.mul_mem hv ht,
      by rw [add_mul, mul_assoc, mul_assoc, Units.val_mul, Units.val_mul]⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩

/-- Single-unit characterization of membership in a Krasner coset hypersum:
`mk N z ∈ mk N x + mk N y ↔ ∃ w ∈ N, mk N z = mk N (x + y * w)`. -/
theorem mem_hadd_mk_iff_exists_single {N : Subgroup Aˣ} {x y z : A} :
    mk N z ∈ HyperAdd.hadd (mk N x) (mk N y) ↔
      ∃ w ∈ N, mk N z = mk N (x + y * (w : A)) := by
  rw [mem_hadd_mk_iff]; constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    refine ⟨v * u⁻¹, N.mul_mem hv (N.inv_mem hu), mk_eq_mk_iff.mpr ?_⟩
    exact ⟨u⁻¹, N.inv_mem hu,
      by rw [add_mul, mul_assoc, Units.mul_inv, mul_one, mul_assoc, Units.val_mul]⟩
  · rintro ⟨w, hw, hmk⟩; rcases mk_eq_mk_iff.mp hmk.symm with ⟨u, hu, rfl⟩
    exact ⟨u, hu, w * u, N.mul_mem hw hu, by rw [add_mul, mul_assoc, Units.val_mul]⟩

/-- The class of an ordinary ring sum always lies in the Krasner hypersum of the classes. -/
theorem mk_add_mem_hadd (N : Subgroup Aˣ) (x y : A) :
    mk N (x + y) ∈ HyperAdd.hadd (mk N x) (mk N y) :=
  mem_hadd_mk_iff.mpr ⟨1, N.one_mem, 1, N.one_mem, by simp⟩

/-- Unconditional `AddCanonicalHypergroup` structure on `KrasnerQuotient N` for any ring `A` and any
unit subgroup `N : Subgroup Aˣ` (hence also a `Polygroup` and an `AddMartyHypergroup`). -/
instance instCanonicalHypergroup (N : Subgroup Aˣ) :
    AddCanonicalHypergroup (KrasnerQuotient N) where
  hadd_nonempty := KrasnerQuotient.ind₂ fun x y ↦ ⟨mk N (x + y), mk_add_mem_hadd N x y⟩
  hadd_assoc := KrasnerQuotient.ind₃ fun a b c ↦ by
    ext q; refine KrasnerQuotient.ind (fun t ↦ ?_) q
    simp only [mem_haddRight_iff, mem_haddLeft_iff]; constructor
    · rintro ⟨q₁, hq₁, hqt⟩; revert hq₁ hqt
      refine KrasnerQuotient.ind (fun s hs ht ↦ ?_) q₁
      rcases mem_hadd_mk_iff.mp hs with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
      rcases mem_hadd_mk_iff.mp ht with ⟨r, hr, w, hw, rfl⟩
      refine ⟨mk N (b * ((v₁ * r : Aˣ) : A) + c * (w : A)),
        mem_hadd_mk_iff.mpr ⟨v₁ * r, N.mul_mem hv₁ hr, w, hw, rfl⟩,
        mem_hadd_mk_iff.mpr ⟨u₁ * r, N.mul_mem hu₁ hr, 1, N.one_mem, ?_⟩⟩
      simp only [Units.val_mul, Units.val_one, mul_one, add_mul, mul_assoc, add_assoc]
    · rintro ⟨q₂, hq₂, hqt⟩; revert hq₂ hqt
      refine KrasnerQuotient.ind (fun s hs ht ↦ ?_) q₂
      rcases mem_hadd_mk_iff.mp hs with ⟨v₁, hv₁, w₁, hw₁, rfl⟩
      rcases mem_hadd_mk_iff.mp ht with ⟨u, hu, r, hr, rfl⟩
      refine ⟨mk N (a * (u : A) + b * ((v₁ * r : Aˣ) : A)),
        mem_hadd_mk_iff.mpr ⟨u, hu, v₁ * r, N.mul_mem hv₁ hr, rfl⟩,
        mem_hadd_mk_iff.mpr ⟨1, N.one_mem, w₁ * r, N.mul_mem hw₁ hr, ?_⟩⟩
      simp only [Units.val_mul, Units.val_one, mul_one, add_mul, mul_assoc, add_assoc]
  zero_hadd := KrasnerQuotient.ind fun x ↦ by
    ext q; refine KrasnerQuotient.ind (fun z ↦ ?_) q
    simp only [Set.mem_singleton_iff, ← mk_zero N, mem_hadd_mk_iff, zero_mul, zero_add]
    constructor
    · rintro ⟨-, -, v, hv, rfl⟩
      exact mk_eq_mk_iff.mpr ⟨v⁻¹, N.inv_mem hv, by rw [mul_assoc, Units.mul_inv, mul_one]⟩
    · intro hz; rcases mk_eq_mk_iff.mp hz.symm with ⟨v, hv, rfl⟩
      exact ⟨1, N.one_mem, v, hv, rfl⟩
  hadd_zero := KrasnerQuotient.ind fun x ↦ by
    ext q; refine KrasnerQuotient.ind (fun z ↦ ?_) q
    simp only [Set.mem_singleton_iff, ← mk_zero N, mem_hadd_mk_iff, zero_mul, add_zero]
    constructor
    · rintro ⟨u, hu, -, -, rfl⟩
      exact mk_eq_mk_iff.mpr ⟨u⁻¹, N.inv_mem hu, by rw [mul_assoc, Units.mul_inv, mul_one]⟩
    · intro hz; rcases mk_eq_mk_iff.mp hz.symm with ⟨u, hu, rfl⟩
      exact ⟨u, hu, 1, N.one_mem, rfl⟩
  mem_hadd_rev := by
    intro qx qy qz; refine KrasnerQuotient.ind₃ (fun x y z hz ↦ ?_) qx qy qz
    rcases mem_hadd_mk_iff.mp hz with ⟨u, hu, v, hv, rfl⟩; rw [neg_mk, neg_mk]
    refine ⟨mem_hadd_mk_iff.mpr
        ⟨u⁻¹, N.inv_mem hu, v * u⁻¹, N.mul_mem hv (N.inv_mem hu), ?_⟩,
      mem_hadd_mk_iff.mpr
        ⟨u * v⁻¹, N.mul_mem hu (N.inv_mem hv), v⁻¹, N.inv_mem hv, ?_⟩⟩
    · calc
        x = x * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by rw [Units.mul_inv, mul_one]
        _ = (x * (u : A) + y * (v : A)) * ((u⁻¹ : Aˣ) : A) +
              (-y) * ((v * u⁻¹ : Aˣ) : A) := by
          simp only [Units.val_mul, add_mul, neg_mul, mul_assoc, add_neg_cancel_right]
    · calc
        y = y * ((v : A) * ((v⁻¹ : Aˣ) : A)) := by rw [Units.mul_inv, mul_one]
        _ = (-x) * ((u * v⁻¹ : Aˣ) : A) +
              (x * (u : A) + y * (v : A)) * ((v⁻¹ : Aˣ) : A) := by
          simp only [Units.val_mul, add_mul, neg_mul, mul_assoc, neg_add_cancel_left]
  hadd_comm := KrasnerQuotient.ind₂ fun x y ↦ by
    ext q; refine KrasnerQuotient.ind (fun z ↦ ?_) q; simp only [mem_hadd_mk_iff]
    exact ⟨fun ⟨u, hu, v, hv, hz⟩ ↦ ⟨v, hv, u, hu, hz.trans (add_comm _ _)⟩,
      fun ⟨v, hv, u, hu, hz⟩ ↦ ⟨u, hu, v, hv, hz.trans (add_comm _ _)⟩⟩

/-- Canonical surjective additive inclusion homomorphism from `DiscreteHyper A` onto
`KrasnerQuotient N`. -/
def mkAddInclHom (N : Subgroup Aˣ) : HypergroupInclHom (DiscreteHyper A) (KrasnerQuotient N) where
  toFun x := mk N x.val
  map_zero' := rfl
  image_hadd_subset' x y := by
    rintro q ⟨z, hz, rfl⟩; rcases Set.mem_singleton_iff.mp hz with rfl
    exact mk_add_mem_hadd N x.val y.val

/-- Definitional unfolding of `KrasnerQuotient.mkAddInclHom`. -/
lemma mkAddInclHom_def (N : Subgroup Aˣ) :
    mkAddInclHom N =
      ⟨fun x ↦ mk N x.val, rfl, fun x y ↦ by
        rintro q ⟨z, hz, rfl⟩; rcases Set.mem_singleton_iff.mp hz with rfl
        exact mk_add_mem_hadd N x.val y.val⟩ := rfl

/-- Evaluation of `KrasnerQuotient.mkAddInclHom N` on a wrapped element. -/
@[simp, grind =] theorem mkAddInclHom_apply (N : Subgroup Aˣ) (x : DiscreteHyper A) :
    mkAddInclHom N x = mk N x.val := rfl

/-- The additive inclusion homomorphism `KrasnerQuotient.mkAddInclHom N` is surjective. -/
theorem mkAddInclHom_surjective (N : Subgroup Aˣ) : Function.Surjective (mkAddInclHom N) :=
  fun q ↦ by obtain ⟨x, rfl⟩ := mk_surjective N q; exact ⟨⟨x⟩, rfl⟩

/-- At the trivial unit subgroup `⊥`, coset equality reduces to equality in `A`. -/
theorem mk_bot_eq_mk_bot_iff {x y : A} :
    mk (⊥ : Subgroup Aˣ) x = mk (⊥ : Subgroup Aˣ) y ↔ x = y := by
  rw [mk_eq_mk_iff]
  exact ⟨fun ⟨u, hu, hy⟩ ↦ by
      rw [Subgroup.mem_bot.mp hu, Units.val_one, mul_one] at hy; exact hy.symm,
    fun h ↦ ⟨1, Subgroup.one_mem ⊥, by rw [h, Units.val_one, mul_one]⟩⟩

/-- At the trivial subgroup `⊥ : Subgroup Aˣ`, the canonical projection upgrades to an additive
hypergroup isomorphism `DiscreteHyper A ≃ KrasnerQuotient ⊥`. -/
def botHypergroupEquiv :
    HypergroupEquiv (DiscreteHyper A) (KrasnerQuotient (⊥ : Subgroup Aˣ)) where
  toFun x := mk ⊥ x.val
  invFun := Quotient.lift (fun a ↦ (⟨a⟩ : DiscreteHyper A)) fun a b ⟨u, hu, hab⟩ ↦ by
    rw [hab, Subgroup.mem_bot.mp hu, Units.val_one, mul_one]
  left_inv x := rfl
  right_inv := KrasnerQuotient.ind fun a ↦ rfl
  map_zero' := rfl
  image_hadd' x y := by
    ext q; refine KrasnerQuotient.ind (fun z ↦ ?_) q
    rcases x with ⟨a⟩; rcases y with ⟨b⟩
    simp only [DiscreteHyper.hadd_mk, Set.image_singleton, Set.mem_singleton_iff,
      mem_hadd_mk_iff, Subgroup.mem_bot, exists_eq_left, Units.val_one, mul_one,
      mk_bot_eq_mk_bot_iff]

/-- Forward evaluation of `KrasnerQuotient.botHypergroupEquiv`. -/
@[simp, grind =] theorem botHypergroupEquiv_apply (x : DiscreteHyper A) :
    botHypergroupEquiv x = mk (⊥ : Subgroup Aˣ) x.val := rfl

/-- Inverse evaluation of `KrasnerQuotient.botHypergroupEquiv` on a coset class. -/
@[simp, grind =] theorem botHypergroupEquiv_symm_mk (a : A) :
    botHypergroupEquiv.symm (mk (⊥ : Subgroup Aˣ) a) = ⟨a⟩ := rfl

end AdditiveStructure
end KrasnerQuotient

/-! ### Section 2: Normal-Coset Unit Subgroups (`IsNormalUnitSubgroup`) -/

/-- Krasner's normal-coset condition on a unit subgroup `N : Subgroup Aˣ` of a ring `A`:
left and right `N`-cosets coincide (`x N = N x` for every `x : A`). -/
class IsNormalUnitSubgroup {A : Type*} [Ring A] (N : Subgroup Aˣ) : Prop where
  /-- Bilateral coset commutation: for every `x : A` and `u ∈ N`, `(u : A) * x` lies in `x N` and
  `x * (u : A)` lies in `N x`. -/
  coset_comm :
    ∀ (x : A) {u : Aˣ}, u ∈ N →
      (∃ v ∈ N, (u : A) * x = x * (v : A)) ∧ (∃ w ∈ N, x * (u : A) = (w : A) * x)

section NormalUnitSubgroupAPI
variable {A : Type*} [Ring A]

/-- Elementwise characterization of `IsNormalUnitSubgroup N`. -/
@[grind =] theorem isNormalUnitSubgroup_iff {N : Subgroup Aˣ} :
    IsNormalUnitSubgroup N ↔
      ∀ (x : A) {u : Aˣ}, u ∈ N →
        (∃ v ∈ N, (u : A) * x = x * (v : A)) ∧ (∃ w ∈ N, x * (u : A) = (w : A) * x) :=
  ⟨fun h ↦ h.coset_comm, fun h ↦ ⟨h⟩⟩

/-- Setwise characterization of `IsNormalUnitSubgroup N`: for every `x : A`, the right coset
`x N` equals the left coset `N x`. -/
theorem isNormalUnitSubgroup_iff_coset_eq (N : Subgroup Aˣ) :
    IsNormalUnitSubgroup N ↔
      ∀ x : A, {y : A | ∃ u ∈ N, y = x * (u : A)} =
        {y : A | ∃ u ∈ N, y = (u : A) * x} := by
  rw [isNormalUnitSubgroup_iff]; refine ⟨fun h x ↦ ?_, fun h x u hu ↦ ?_⟩
  · ext y; simp only [Set.mem_ofPred]
    exact ⟨fun ⟨u, hu, hy⟩ ↦ hy ▸ (h x hu).2, fun ⟨u, hu, hy⟩ ↦ hy ▸ (h x hu).1⟩
  · have hx := Set.ext_iff.mp (h x)
    exact ⟨(hx ((u : A) * x)).mpr ⟨u, hu, rfl⟩, (hx (x * (u : A))).mp ⟨u, hu, rfl⟩⟩

end NormalUnitSubgroupAPI

namespace IsNormalUnitSubgroup

/-- The trivial subgroup `⊥ : Subgroup Aˣ` satisfies `IsNormalUnitSubgroup` in every ring `A`. -/
instance instBot {A : Type*} [Ring A] : IsNormalUnitSubgroup (⊥ : Subgroup Aˣ) where
  coset_comm x {u} hu := by
    rw [Subgroup.mem_bot.mp hu]
    exact ⟨⟨1, Subgroup.one_mem ⊥, by simp⟩, ⟨1, Subgroup.one_mem ⊥, by simp⟩⟩

/-- Over a commutative ring `B`, every subgroup `N : Subgroup Bˣ` satisfies
`IsNormalUnitSubgroup N`. -/
instance instOfCommRing {B : Type*} [CommRing B] (N : Subgroup Bˣ) :
    IsNormalUnitSubgroup N where
  coset_comm x {u} hu := ⟨⟨u, hu, mul_comm (u : B) x⟩, ⟨u, hu, mul_comm x (u : B)⟩⟩

end IsNormalUnitSubgroup

/-! ### Section 3: Quotient Multiplication, Bilateral Distributivity, and Field Inversion -/

namespace KrasnerQuotient

section RingMultiplication
variable {A : Type*} [Ring A] (N : Subgroup Aˣ) [IsNormalUnitSubgroup N]

/-- Under `IsNormalUnitSubgroup N`, representative multiplication descends to
`KrasnerQuotient N`. -/
instance instMul : Mul (KrasnerQuotient N) where
  mul := Quotient.map₂' (· * ·) fun x₁ x₂ ⟨a, ha, hx⟩ y₁ y₂ ⟨b, hb, hy⟩ ↦ by
    obtain ⟨a', ha', hay⟩ := (IsNormalUnitSubgroup.coset_comm y₁ ha).1
    refine ⟨a' * b, N.mul_mem ha' hb, ?_⟩
    calc
      x₂ * y₂ = x₁ * ((a : A) * y₁) * (b : A) := by rw [hx, hy]; simp only [mul_assoc]
      _ = x₁ * (y₁ * (a' : A)) * (b : A) := by rw [hay]
      _ = x₁ * y₁ * ((a' * b : Aˣ) : A) := by simp only [Units.val_mul, mul_assoc]

/-- Quotient multiplication on coset classes: `mk N x * mk N y = mk N (x * y)`. -/
@[simp, grind =] theorem mk_mul (x y : A) : mk N x * mk N y = mk N (x * y) := rfl

/-- `MonoidWithZero` structure on `KrasnerQuotient N` for a normal-coset unit subgroup `N`. -/
instance instMonoidWithZero : MonoidWithZero (KrasnerQuotient N) where
  mul_assoc := KrasnerQuotient.ind₃ fun a b c ↦ by simp only [mk_mul, mul_assoc]
  one_mul := KrasnerQuotient.ind fun a ↦ by simp only [← mk_one N, mk_mul, one_mul]
  mul_one := KrasnerQuotient.ind fun a ↦ by simp only [← mk_one N, mk_mul, mul_one]
  zero_mul := KrasnerQuotient.ind fun a ↦ by simp only [← mk_zero N, mk_mul, zero_mul]
  mul_zero := KrasnerQuotient.ind fun a ↦ by simp only [← mk_zero N, mk_mul, mul_zero]
  npow n := Quotient.map' (· ^ n) fun x₁ x₂ ⟨u, hu, hx⟩ ↦ by
    induction n with
    | zero => exact ⟨1, N.one_mem, by simp⟩
    | succ n ih =>
      rcases ih with ⟨v, hv, hvn⟩
      obtain ⟨w, hw, hwx⟩ := (IsNormalUnitSubgroup.coset_comm x₁ hv).1
      refine ⟨w * u, N.mul_mem hw hu, ?_⟩
      calc
        x₂ ^ (n + 1) = x₂ ^ n * x₂ := pow_succ x₂ n
        _ = x₁ ^ n * ((v : A) * x₁) * (u : A) := by rw [hvn, hx]; simp only [mul_assoc]
        _ = x₁ ^ (n + 1) * ((w * u : Aˣ) : A) := by
          rw [hwx, pow_succ]; simp only [Units.val_mul, mul_assoc]
  npow_zero := KrasnerQuotient.ind fun a ↦ by
    change mk N (a ^ 0) = 1; simp only [pow_zero, mk_one]
  npow_succ n := KrasnerQuotient.ind fun a ↦ by
    change mk N (a ^ (n + 1)) = mk N (a ^ n) * mk N a; rw [pow_succ, mk_mul]

/-- Left distributivity of quotient multiplication over Krasner hyperaddition:
`q₁ * (q₂ + q₃) = q₁ * q₂ + q₁ * q₃`. -/
theorem mul_hadd (q₁ q₂ q₃ : KrasnerQuotient N) :
    (q₁ * ·) '' HyperAdd.hadd q₂ q₃ = HyperAdd.hadd (q₁ * q₂) (q₁ * q₃) := by
  refine KrasnerQuotient.ind₃ (fun x y z ↦ ?_) q₁ q₂ q₃
  ext q; refine KrasnerQuotient.ind (fun w ↦ ?_) q
  simp only [Set.mem_image, mk_mul, mem_hadd_mk_iff]; constructor
  · rintro ⟨s, hs, hsw⟩; revert hs hsw; refine KrasnerQuotient.ind (fun t ht htw ↦ ?_) s
    simp only [mk_mul, mem_hadd_mk_iff, mk_eq_mk_iff] at ht htw
    rcases ht with ⟨u, hu, v, hv, rfl⟩; rcases htw with ⟨r, hr, rfl⟩
    refine ⟨u * r, N.mul_mem hu hr, v * r, N.mul_mem hv hr, ?_⟩
    simp only [Units.val_mul, mul_add, add_mul, mul_assoc]
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨mk N (y * (u : A) + z * (v : A)), mem_hadd_mk_iff.mpr ⟨u, hu, v, hv, rfl⟩,
      by simp only [mk_mul, mul_add, mul_assoc]⟩

/-- Right distributivity of quotient multiplication over Krasner hyperaddition:
`(q₁ + q₂) * q₃ = q₁ * q₃ + q₂ * q₃`. -/
theorem hadd_mul (q₁ q₂ q₃ : KrasnerQuotient N) :
    (· * q₃) '' HyperAdd.hadd q₁ q₂ = HyperAdd.hadd (q₁ * q₃) (q₂ * q₃) := by
  refine KrasnerQuotient.ind₃ (fun x y z ↦ ?_) q₁ q₂ q₃
  ext q; refine KrasnerQuotient.ind (fun w ↦ ?_) q
  simp only [Set.mem_image, mk_mul, mem_hadd_mk_iff]; constructor
  · rintro ⟨s, hs, hsw⟩; revert hs hsw; refine KrasnerQuotient.ind (fun t ht htw ↦ ?_) s
    simp only [mk_mul, mem_hadd_mk_iff, mk_eq_mk_iff] at ht htw
    rcases ht with ⟨u, hu, v, hv, rfl⟩; rcases htw with ⟨r, hr, rfl⟩
    obtain ⟨u', hu', huz⟩ := (IsNormalUnitSubgroup.coset_comm z hu).1
    obtain ⟨v', hv', hvz⟩ := (IsNormalUnitSubgroup.coset_comm z hv).1
    refine ⟨u' * r, N.mul_mem hu' hr, v' * r, N.mul_mem hv' hr, ?_⟩
    calc
      (x * (u : A) + y * (v : A)) * z * (r : A)
          = (x * ((u : A) * z) + y * ((v : A) * z)) * (r : A) := by simp only [add_mul, mul_assoc]
      _ = (x * (z * (u' : A)) + y * (z * (v' : A))) * (r : A) := by rw [huz, hvz]
      _ = x * z * ((u' * r : Aˣ) : A) + y * z * ((v' * r : Aˣ) : A) := by
            simp only [Units.val_mul, add_mul, mul_assoc]
  · rintro ⟨u', hu', v', hv', rfl⟩
    obtain ⟨u, hu, hzu⟩ := (IsNormalUnitSubgroup.coset_comm z hu').2
    obtain ⟨v, hv, hzv⟩ := (IsNormalUnitSubgroup.coset_comm z hv').2
    refine ⟨mk N (x * (u : A) + y * (v : A)), mem_hadd_mk_iff.mpr ⟨u, hu, v, hv, rfl⟩, ?_⟩
    simp only [mk_mul]; congr 1
    calc
      (x * (u : A) + y * (v : A)) * z = x * ((u : A) * z) + y * ((v : A) * z) := by
        simp only [add_mul, mul_assoc]
      _ = x * (z * (u' : A)) + y * (z * (v' : A)) := by rw [← hzu, ← hzv]
      _ = x * z * (u' : A) + y * z * (v' : A) := by simp only [mul_assoc]

/-- Bilateral distributivity `Hyperop.IsDistributive` of multiplication over hyperaddition on
`KrasnerQuotient N` whenever `IsNormalUnitSubgroup N` holds. -/
theorem isDistributive_hadd_mul :
    Hyperop.IsDistributive (HyperAdd.hadd (H := KrasnerQuotient N)) (· * ·) :=
  ⟨mul_hadd N, hadd_mul N⟩

end RingMultiplication

section CommRingMultiplication
variable {B : Type*} [CommRing B] (N : Subgroup Bˣ)

/-- Over a commutative ring `B`, `KrasnerQuotient N` forms a `CommMonoidWithZero`. -/
instance instCommMonoidWithZero : CommMonoidWithZero (KrasnerQuotient N) where
  mul_comm := KrasnerQuotient.ind₂ fun x y ↦ by simp only [mk_mul, mul_comm]

end CommRingMultiplication

section FieldQuotient
variable {F : Type*} [Field F] (N : Subgroup Fˣ)

/-- Constructive quotient inversion `(mk N x)⁻¹ = mk N x⁻¹` over a field `F`, well-defined
across all elements including `0` since `(0 : F)⁻¹ = 0`. -/
instance instInv : Inv (KrasnerQuotient N) where
  inv := Quotient.map' (fun x : F ↦ x⁻¹) fun x y ⟨u, hu, hy⟩ ↦
    ⟨u⁻¹, N.inv_mem hu, by rw [hy, mul_inv, Units.val_inv_eq_inv_val]⟩

/-- Quotient inversion on a coset class: `(mk N x)⁻¹ = mk N x⁻¹`. -/
@[simp, grind =] theorem inv_mk (x : F) : (mk N x)⁻¹ = mk N x⁻¹ := rfl

/-- Constructive quotient division `mk N x / mk N y = mk N (x / y)` over a field `F`. -/
instance instDiv : Div (KrasnerQuotient N) where
  div := Quotient.map₂' (· / ·) fun x₁ x₂ ⟨a, ha, hx⟩ y₁ y₂ ⟨b, hb, hy⟩ ↦ by
    refine ⟨a * b⁻¹, N.mul_mem ha (N.inv_mem hb), ?_⟩
    rw [hx, hy, Units.val_mul, Units.val_inv_eq_inv_val]
    simp only [div_eq_mul_inv, mul_inv]
    calc
      x₁ * (a : F) * (y₁⁻¹ * (b : F)⁻¹)
          = x₁ * ((a : F) * y₁⁻¹) * (b : F)⁻¹ := by simp only [mul_assoc]
      _ = x₁ * (y₁⁻¹ * (a : F)) * (b : F)⁻¹ := by rw [mul_comm (a : F) y₁⁻¹]
      _ = x₁ * y₁⁻¹ * ((a : F) * (b : F)⁻¹) := by simp only [mul_assoc]

/-- Quotient division on coset classes: `mk N x / mk N y = mk N (x / y)`. -/
@[simp, grind =] theorem mk_div (x y : F) : mk N x / mk N y = mk N (x / y) := rfl

/-- Over a field `F`, `KrasnerQuotient N` forms a constructive `CommGroupWithZero` for every unit
subgroup `N : Subgroup Fˣ`. -/
instance instCommGroupWithZero : CommGroupWithZero (KrasnerQuotient N) where
  exists_pair_ne := exists_pair_ne (KrasnerQuotient N)
  inv_zero := by rw [← mk_zero N, inv_mk, inv_zero]
  mul_inv_cancel := KrasnerQuotient.ind fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h ↦ hx (by simpa using congrArg (mk N) h)
    simp only [inv_mk, mk_mul, mul_inv_cancel₀ hx0, mk_one]
  div_eq_mul_inv := KrasnerQuotient.ind₂ fun x y ↦ by
    simp only [mk_div, inv_mk, mk_mul, div_eq_mul_inv]
  zpow n := Quotient.map' (· ^ n) fun x₁ x₂ ⟨u, hu, hx⟩ ↦
    ⟨u ^ n, N.zpow_mem hu n, by rw [hx, mul_zpow, Units.val_zpow_eq_zpow_val]⟩
  zpow_zero' := KrasnerQuotient.ind fun a ↦ by
    change mk N (a ^ (0 : ℤ)) = 1; simp only [zpow_zero, mk_one]
  zpow_succ' n := KrasnerQuotient.ind fun a ↦ by
    change mk N (a ^ (n.succ : ℤ)) = mk N (a ^ (n : ℤ)) * mk N a
    rw [zpow_natCast, zpow_natCast, pow_succ, mk_mul]
  zpow_neg' n := KrasnerQuotient.ind fun a ↦ by
    change mk N (a ^ Int.negSucc n) = (mk N (a ^ (n.succ : ℤ)))⁻¹
    rw [zpow_negSucc, zpow_natCast, inv_mk]

end FieldQuotient

end KrasnerQuotient

/-! ### Section 4: Positive and Negative Witnesses for `IsNormalUnitSubgroup` -/

section Witnesses

/-- Positive non-vacuity witness: on the nontrivial ring `ℤ`, the full unit subgroup
`⊤ : Subgroup ℤˣ` (which contains both `1` and `-1`) satisfies `IsNormalUnitSubgroup`. -/
theorem exists_isNormalUnitSubgroup :
    ∃ (A : Type) (hRing : Ring A),
      Nontrivial A ∧ ∃ N : @Subgroup Aˣ (@Units.instGroup A hRing.toMonoid),
        N ≠ ⊥ ∧ @IsNormalUnitSubgroup A hRing N := by
  refine ⟨ℤ, inferInstance, inferInstance, ⊤, ?_, inferInstance⟩
  intro htop
  have hmem : (-1 : ℤˣ) ∈ (⊥ : Subgroup ℤˣ) := htop ▸ Subgroup.mem_top (-1 : ℤˣ)
  exact absurd (congrArg Units.val (Subgroup.mem_bot.mp hmem)) (by decide)

private def matE01Int : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def matE10Int : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

private def transvectionUnitInt : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ⟨1 + matE01Int, 1 - matE01Int, by decide, by decide⟩

private theorem not_isNormalUnitSubgroup_top_matrix_fin_two_int :
    ¬ IsNormalUnitSubgroup (⊤ : Subgroup (Matrix (Fin 2) (Fin 2) ℤ)ˣ) := by
  intro h
  obtain ⟨w, -, hw⟩ := (h.coset_comm matE10Int (Subgroup.mem_top transvectionUnitInt)).2
  have h11 : (matE10Int * (transvectionUnitInt : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = 1 := by decide
  have hrhs : ((w : Matrix (Fin 2) (Fin 2) ℤ) * matE10Int) 1 1 = 0 := by
    rw [Matrix.mul_apply]
    have hsum : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [hsum, Finset.sum_pair (by decide)]; simp [matE10Int]
  rw [hw] at h11; omega

/-- Existential non-normality witness: there exist a nontrivial associative unital ring `A` and a
unit subgroup `N : Subgroup Aˣ` failing `IsNormalUnitSubgroup N`, witnessed on `2 × 2` integer
matrices by the elementary matrix `E₁₀` and the transvection unit `1 + E₀₁`. -/
theorem exists_not_isNormalUnitSubgroup :
    ∃ (A : Type) (hRing : Ring A),
      Nontrivial A ∧ ∃ N : @Subgroup Aˣ (@Units.instGroup A hRing.toMonoid),
        ¬ @IsNormalUnitSubgroup A hRing N :=
  ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, ⊤,
    not_isNormalUnitSubgroup_top_matrix_fin_two_int⟩

end Witnesses

end
