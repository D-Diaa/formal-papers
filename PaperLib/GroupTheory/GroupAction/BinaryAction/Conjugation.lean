module

public import PaperLib.GroupTheory.GroupAction.BinaryAction.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Int.ModEq

import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Conjugation Binary Actions and Infinitely Generated Orbits

This module develops left and right conjugation binary actions of a subgroup $H \le G$ on an
ambient group $G$ and establishes the dihedral criterion for infinitely generated binary orbits:

1. **Left and right conjugation binary actions**: `PaperLib.BinaryMulAction.leftConj` acting by
   $\alpha_L(h, x_1, x_2) = x_1^{-1} h x_1 x_2$ and `PaperLib.BinaryMulAction.rightConj` acting by
   $\alpha_R(h, x_1, x_2) = x_1 h x_1^{-1} x_2$, together with joint continuity when $G$ is a
   topological group and $H$ carries the subspace topology.
2. **Normalizer criterion for left conjugation**: the single-step image
   `(leftConj H).pointImage x x` is $\{ x^{-1} h x^2 \mid h \in H \}$, which is bi-invariant
   under `leftConj H` if and only if $x^{-1} H x \subseteq N_G(H)$; in particular this holds for
   every $x \in G$ when $H$ is normal in $G$.
3. **Distributivity and coset orbits for right conjugation**: `rightConj H` is always
   distributive, and every binary orbit `(rightConj H).orbit x` equals the left coset $x H$.
4. **Dihedral criterion for infinitely generated orbits**: for involutions $h, x \in G$ whose
   product $x h$ has infinite order, the subgroup $\langle h, x \rangle$ admits a unique dihedral
   normal form $(x h)^m$ or $h (x h)^m$, every orbit stage
   `(leftConj (Subgroup.zpowers h)).orbitStage x n` is finite with exponents satisfying
   $m \equiv 1 \pmod 4$ or $m \equiv 3 \pmod 4$ and four disjoint reduced forms off $x$, every
   stage inclusion for $n \ge 1$ is strict, and the binary orbit $[x]$ is infinitely generated.

## Main definitions

- `PaperLib.BinaryMulAction.leftConj`: left conjugation binary action of a subgroup `H ≤ G` on `G`.
- `PaperLib.BinaryMulAction.rightConj`: right conjugation binary action of a subgroup `H ≤ G` on
  `G`.

## Main results

- `PaperLib.BinaryMulAction.leftConj_act`, `PaperLib.BinaryMulAction.rightConj_act`,
  `PaperLib.BinaryMulAction.isContinuous_leftConj`,
  `PaperLib.BinaryMulAction.isContinuous_rightConj`: action evaluation and joint continuity on
  topological groups.
- `PaperLib.BinaryMulAction.pointImage_leftConj_eq`,
  `PaperLib.BinaryMulAction.isBiInvariant_pointImage_leftConj_iff`,
  `PaperLib.BinaryMulAction.isBiInvariant_pointImage_leftConj_of_normal`: normalizer
  characterization of single-step bi-invariance under left conjugation.
- `PaperLib.BinaryMulAction.isDistributive_rightConj`,
  `PaperLib.BinaryMulAction.orbit_rightConj_eq_leftCoset`,
  `PaperLib.BinaryMulAction.mem_orbit_rightConj_iff`: distributivity and left-coset orbits for
  right conjugation.
- `PaperLib.BinaryMulAction.dihedral_conj_zpow`, `PaperLib.BinaryMulAction.dihedral_eq_mul_inv`,
  `PaperLib.BinaryMulAction.dihedral_zpow_inj`, `PaperLib.BinaryMulAction.dihedral_mul_zpow_inj`,
  `PaperLib.BinaryMulAction.dihedral_zpow_ne_mul_zpow`,
  `PaperLib.BinaryMulAction.dihedral_existsUnique_normalForm`: dihedral normal form and separation
  lemmas.
- `PaperLib.BinaryMulAction.finite_orbitStage_leftConj_dihedral`,
  `PaperLib.BinaryMulAction.orbitStage_leftConj_dihedral_mod_four`,
  `PaperLib.BinaryMulAction.orbitStage_leftConj_dihedral_four_forms`: finiteness, mod-$4$ exponent
  classification, and four-form uniqueness on orbit stages.
- `PaperLib.BinaryMulAction.orbitStage_ssubset_succ_leftConj_dihedral`,
  `PaperLib.BinaryMulAction.orbitStage_ne_succ_leftConj_dihedral`,
  `PaperLib.BinaryMulAction.not_isFinitelyGeneratedOrbit_leftConj_dihedral`: strict stage growth
  and infinite generation of binary orbits.

## References

- D. Joyce, *A classifying invariant of knots, the knot quandle*, Journal of Pure and Applied
  Algebra 23 (1982), 37–65, DOI `10.1016/0022-4049(82)90077-9`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, Graduate Texts in Mathematics, Springer,
  1996, DOI `10.1007/978-1-4419-8594-1`.
- P. S. Gevorgyan, *On binary G-spaces*, Mathematical Notes 96 (2014), no. 3–4, 600–602,
  DOI `10.1134/s0001434614090351`.
- P. S. Gevorgyan, *Groups of binary operations and binary G-spaces*, Topology and its Applications
  201 (2016), 18–28, DOI `10.1016/j.topol.2015.12.024`.
-/

public section

namespace PaperLib

namespace BinaryMulAction

/-! ### Left and Right Conjugation Binary Actions -/

section ConjActions

variable {G : Type*} [Group G]

/-- The *left-conjugation binary action* of a subgroup `H ≤ G` on `G`, given by
`(h, x₁, x₂) ↦ x₁⁻¹ * h * x₁ * x₂`. -/
@[expose]
def leftConj (H : Subgroup G) : BinaryMulAction H G where
  act h x₁ x₂ := x₁⁻¹ * (h : G) * x₁ * x₂
  mul_act h₁ h₂ x₁ x₂ := by simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]
  one_act x₁ x₂ := by simp

/-- Evaluating `(leftConj H).act h x₁ x₂` returns `x₁⁻¹ * h * x₁ * x₂`. -/
@[simp, grind =]
theorem leftConj_act (H : Subgroup G) (h : H) (x₁ x₂ : G) :
    (leftConj H).act h x₁ x₂ = x₁⁻¹ * (h : G) * x₁ * x₂ := rfl

/-- The *right-conjugation binary action* of a subgroup `H ≤ G` on `G`, given by
`(h, x₁, x₂) ↦ x₁ * h * x₁⁻¹ * x₂`. -/
@[expose]
def rightConj (H : Subgroup G) : BinaryMulAction H G where
  act h x₁ x₂ := x₁ * (h : G) * x₁⁻¹ * x₂
  mul_act h₁ h₂ x₁ x₂ := by simp only [Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]
  one_act x₁ x₂ := by simp

/-- Evaluating `(rightConj H).act h x₁ x₂` returns `x₁ * h * x₁⁻¹ * x₂`. -/
@[simp, grind =]
theorem rightConj_act (H : Subgroup G) (h : H) (x₁ x₂ : G) :
    (rightConj H).act h x₁ x₂ = x₁ * (h : G) * x₁⁻¹ * x₂ := rfl

/-- Left conjugation `leftConj H` is continuous when `G` is a topological group and `H` carries
the subspace topology. -/
theorem isContinuous_leftConj (H : Subgroup G) [TopologicalSpace G] [IsTopologicalGroup G] :
    (leftConj H).IsContinuous := by
  rw [isContinuous_iff]
  have hx₁ : Continuous fun p : H × G × G ↦ p.2.1 := continuous_fst.comp continuous_snd
  have hx₂ : Continuous fun p : H × G × G ↦ p.2.2 := continuous_snd.comp continuous_snd
  have hh : Continuous fun p : H × G × G ↦ (p.1 : G) := continuous_subtype_val.comp continuous_fst
  exact ((hx₁.inv.mul hh).mul hx₁).mul hx₂

/-- Right conjugation `rightConj H` is continuous when `G` is a topological group and `H` carries
the subspace topology. -/
theorem isContinuous_rightConj (H : Subgroup G) [TopologicalSpace G] [IsTopologicalGroup G] :
    (rightConj H).IsContinuous := by
  rw [isContinuous_iff]
  have hx₁ : Continuous fun p : H × G × G ↦ p.2.1 := continuous_fst.comp continuous_snd
  have hx₂ : Continuous fun p : H × G × G ↦ p.2.2 := continuous_snd.comp continuous_snd
  have hh : Continuous fun p : H × G × G ↦ (p.1 : G) := continuous_subtype_val.comp continuous_fst
  exact ((hx₁.mul hh).mul hx₁.inv).mul hx₂

end ConjActions

/-! ### Normalizer Criterion for Left Conjugation -/

section LeftConjNormalizer

variable {G : Type*} [Group G]

/-- The single-step image `(leftConj H).pointImage x x` is
`{y : G | ∃ h ∈ H, x⁻¹ * h * x * x = y}`. -/
theorem pointImage_leftConj_eq (H : Subgroup G) (x : G) :
    (leftConj H).pointImage x x = {y : G | ∃ h ∈ H, x⁻¹ * h * x * x = y} := by
  ext y
  simp only [mem_pointImage_iff, leftConj_act, Subtype.exists, exists_prop, Set.mem_ofPred_eq]

/-- The single-step image `(leftConj H).pointImage x x` is bi-invariant under `leftConj H` if and
only if `x⁻¹ * h * x` belongs to `Subgroup.normalizer (H : Set G)` for every `h ∈ H`. -/
theorem isBiInvariant_pointImage_leftConj_iff (H : Subgroup G) (x : G) :
    (leftConj H).IsBiInvariant ((leftConj H).pointImage x x) ↔
      ∀ h ∈ H, x⁻¹ * h * x ∈ Subgroup.normalizer (H : Set G) := by
  rw [isBiInvariant_iff, pointImage_leftConj_eq]
  have hact (h h₁ h₂ : G) :
      (x⁻¹ * h₁ * x * x)⁻¹ * h * (x⁻¹ * h₁ * x * x) * (x⁻¹ * h₂ * x * x) =
        x⁻¹ * ((x⁻¹ * h₁ * x)⁻¹ * h * (x⁻¹ * h₁ * x) * h₂) * x * x := by
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  constructor
  · intro hbi h₁ hh₁
    rw [Subgroup.mem_set_normalizer_iff'']
    intro k
    constructor
    · intro hk
      have hmem := hbi ⟨k, hk⟩ (x⁻¹ * h₁ * x * x) ⟨h₁, hh₁, rfl⟩ (x⁻¹ * 1 * x * x)
        ⟨1, H.one_mem, rfl⟩
      rw [leftConj_act, hact, mul_one] at hmem
      obtain ⟨h', hh', heq⟩ := Set.mem_ofPred_eq.mp hmem
      dsimp only at heq
      have heq' : h' = (x⁻¹ * h₁ * x)⁻¹ * k * (x⁻¹ * h₁ * x) :=
        mul_left_cancel (mul_right_cancel (mul_right_cancel heq))
      exact heq' ▸ hh'
    · intro hk
      have hmem := hbi ⟨(x⁻¹ * h₁ * x)⁻¹ * k * (x⁻¹ * h₁ * x), hk⟩
        (x⁻¹ * h₁⁻¹ * x * x) ⟨h₁⁻¹, H.inv_mem hh₁, rfl⟩ (x⁻¹ * 1 * x * x) ⟨1, H.one_mem, rfl⟩
      rw [leftConj_act, hact, mul_one] at hmem
      obtain ⟨h', hh', heq⟩ := Set.mem_ofPred_eq.mp hmem
      dsimp only at heq
      have hconj : (x⁻¹ * h₁⁻¹ * x)⁻¹ * ((x⁻¹ * h₁ * x)⁻¹ * k * (x⁻¹ * h₁ * x)) *
          (x⁻¹ * h₁⁻¹ * x) = k := by
        simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
          inv_mul_cancel, mul_one]
      rw [hconj] at heq
      have heq' : h' = k := mul_left_cancel (mul_right_cancel (mul_right_cancel heq))
      exact heq' ▸ hh'
  · intro hnorm h a₁ ha₁ a₂ ha₂
    obtain ⟨h₁, hh₁, rfl⟩ := Set.mem_ofPred_eq.mp ha₁
    obtain ⟨h₂, hh₂, rfl⟩ := Set.mem_ofPred_eq.mp ha₂
    rw [leftConj_act, hact]
    refine Set.mem_ofPred_eq.mpr ⟨(x⁻¹ * h₁ * x)⁻¹ * h * (x⁻¹ * h₁ * x) * h₂, ?_, rfl⟩
    exact H.mul_mem ((Subgroup.mem_set_normalizer_iff''.mp (hnorm h₁ hh₁) h).mp h.2) hh₂

/-- When `H` is a normal subgroup of `G`, `(leftConj H).pointImage x x` is bi-invariant for every
`x : G`. -/
theorem isBiInvariant_pointImage_leftConj_of_normal (H : Subgroup G) [H.Normal] (x : G) :
    (leftConj H).IsBiInvariant ((leftConj H).pointImage x x) :=
  (isBiInvariant_pointImage_leftConj_iff H x).mpr fun _ _ ↦ Subgroup.subset_normalizer_of_normal
    (Set.mem_univ _)

end LeftConjNormalizer

/-! ### Distributivity and Coset Orbits for Right Conjugation -/

section RightConjDistributive

variable {G : Type*} [Group G]

/-- The right-conjugation binary action `rightConj H` is distributive. -/
theorem isDistributive_rightConj (H : Subgroup G) : (rightConj H).IsDistributive := by
  rw [isDistributive_iff]
  intro g h x x' x''
  simp only [rightConj_act, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left,
    mul_inv_cancel_left]

/-- Every binary orbit under `rightConj H` is the left coset `{x * h | h ∈ H}`. -/
theorem orbit_rightConj_eq_leftCoset (H : Subgroup G) (x : G) :
    (rightConj H).orbit x = (fun h : G ↦ x * h) '' (H : Set G) := by
  rw [orbit_eq_pointImage_of_isDistributive (isDistributive_rightConj H) x]
  ext y
  simp only [mem_pointImage_iff, rightConj_act, mul_assoc, inv_mul_cancel, mul_one,
    Set.mem_image, SetLike.mem_coe, Subtype.exists, exists_prop]

/-- Membership characterization for `(rightConj H).orbit x`: `y` lies in `(rightConj H).orbit x`
if and only if `x * h = y` for some `h ∈ H`. -/
theorem mem_orbit_rightConj_iff (H : Subgroup G) (x y : G) :
    y ∈ (rightConj H).orbit x ↔ ∃ h ∈ H, x * h = y := by
  rw [orbit_rightConj_eq_leftCoset, Set.mem_image]
  rfl

end RightConjDistributive

/-! ### Dihedral Criterion for Infinitely Generated Orbits -/

section DihedralCriterion

variable {G : Type*} [Group G] {h x : G}

private lemma inv_eq_self_of_sq_eq_one {a : G} (ha : a ^ 2 = 1) : a⁻¹ = a :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using ha)

private lemma mul_self_of_sq_eq_one {a : G} (ha : a ^ 2 = 1) : a * a = 1 := by
  simpa [sq] using ha

/-- Conjugation by the involution `h` inverts every integer power of `x * h`. -/
theorem dihedral_conj_zpow (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (m : ℤ) :
    h⁻¹ * (x * h) ^ m * h = (x * h) ^ (-m) := by
  have hinv : h⁻¹ = h := inv_eq_self_of_sq_eq_one hh
  have xinv : x⁻¹ = x := inv_eq_self_of_sq_eq_one hx
  have hbase : h⁻¹ * (x * h) * h = (x * h)⁻¹ := by
    rw [hinv, mul_inv_rev, hinv, xinv, mul_assoc, mul_assoc, mul_self_of_sq_eq_one hh, mul_one]
  calc
    h⁻¹ * (x * h) ^ m * h
      = h⁻¹ * (x * h) ^ m * (h⁻¹)⁻¹ := by rw [inv_inv]
    _ = (h⁻¹ * (x * h) * (h⁻¹)⁻¹) ^ m := by rw [← conj_zpow]
    _ = ((x * h)⁻¹) ^ m := by rw [inv_inv, hbase]
    _ = (x * h) ^ (-m) := by rw [inv_zpow, zpow_neg]

/-- Expressing the second involution `x` in terms of `h` and `(x * h)⁻¹`: `x = h * (x * h)⁻¹`. -/
theorem dihedral_eq_mul_inv (h : G) {x : G} (hx : x ^ 2 = 1) : x = h * (x * h)⁻¹ := by
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, inv_eq_self_of_sq_eq_one hx]

private lemma zpow_mul_involution (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (m : ℤ) :
    (x * h) ^ m * h = h * (x * h) ^ (-m) := by
  have hconj := dihedral_conj_zpow hh hx (-m)
  rw [neg_neg, inv_eq_self_of_sq_eq_one hh] at hconj
  calc
    (x * h) ^ m * h = (h * (x * h) ^ (-m) * h) * h := by rw [hconj]
    _ = h * (x * h) ^ (-m) * (h * h) := by rw [mul_assoc]
    _ = h * (x * h) ^ (-m) := by rw [mul_self_of_sq_eq_one hh, mul_one]

private lemma orderOf_prod_eq_zero (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) :
    orderOf (x * h) = 0 :=
  orderOf_eq_zero_iff'.mpr fun n hn ↦ hxh n hn

/-- Integer powers `(x * h) ^ m` are injective in `m : ℤ` when `x * h` has infinite order. -/
theorem dihedral_zpow_inj (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) {m m' : ℤ} :
    (x * h) ^ m = (x * h) ^ m' ↔ m = m' := by
  rw [zpow_eq_zpow_iff_modEq, orderOf_prod_eq_zero hxh, Int.ModEq, Nat.cast_zero, Int.emod_zero,
    Int.emod_zero]

/-- Left-shifted integer powers `h * (x * h) ^ m` are injective in `m : ℤ` when `x * h` has
infinite order. -/
theorem dihedral_mul_zpow_inj (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) {m m' : ℤ} :
    h * (x * h) ^ m = h * (x * h) ^ m' ↔ m = m' := by
  rw [mul_right_inj, dihedral_zpow_inj hxh]

private lemma dihedral_left_ne_one (hx : x ^ 2 = 1) (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) :
    h ≠ 1 := by
  intro h1
  apply hxh 2 (by decide)
  rw [h1, mul_one, hx]

private lemma dihedral_right_ne_one (hh : h ^ 2 = 1) (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) :
    x ≠ 1 := by
  intro hx1
  apply hxh 2 (by decide)
  rw [hx1, one_mul, hh]

private lemma dihedral_inv_mul_eq (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) : (h * x)⁻¹ = x * h := by
  rw [mul_inv_rev, inv_eq_self_of_sq_eq_one hx, inv_eq_self_of_sq_eq_one hh]

private lemma orderOf_swap_prod_eq_zero (hh : h ^ 2 = 1) (hx : x ^ 2 = 1)
    (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) : orderOf (h * x) = 0 := by
  rw [← orderOf_inv, dihedral_inv_mul_eq hh hx]
  exact orderOf_prod_eq_zero hxh

private lemma dihedralHom_r_zmod (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (i : ZMod 0) :
    TauCeti.dihedralHom (mul_self_of_sq_eq_one hh) (mul_self_of_sq_eq_one hx) (pow_zero (h * x))
      (DihedralGroup.r i) = (x * h) ^ (-(ZMod.cast i : ℤ)) := by
  rw [TauCeti.dihedralHom_r, ← neg_neg (ZMod.cast i : ℤ), zpow_neg, ← inv_zpow,
    dihedral_inv_mul_eq hh hx, neg_neg]

private lemma dihedralHom_sr_zmod (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (i : ZMod 0) :
    TauCeti.dihedralHom (mul_self_of_sq_eq_one hh) (mul_self_of_sq_eq_one hx) (pow_zero (h * x))
      (DihedralGroup.sr i) = h * (x * h) ^ (-(ZMod.cast i : ℤ)) := by
  rw [TauCeti.dihedralHom_sr, ← neg_neg (ZMod.cast i : ℤ), zpow_neg, ← inv_zpow,
    dihedral_inv_mul_eq hh hx, neg_neg]

/-- Rotations `(x * h) ^ m` and reflections `h * (x * h) ^ m'` are disjoint under the infinite
dihedral hypotheses. -/
theorem dihedral_zpow_ne_mul_zpow (hh : h ^ 2 = 1) (hx : x ^ 2 = 1)
    (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) {m m' : ℤ} :
    (x * h) ^ m ≠ h * (x * h) ^ m' := by
  have hinj := TauCeti.dihedralHom_injective (mul_self_of_sq_eq_one hh)
    (mul_self_of_sq_eq_one hx) (dihedral_left_ne_one hx hxh) (dihedral_right_ne_one hh hxh)
    (orderOf_swap_prod_eq_zero hh hx hxh)
  intro heq
  let i : ZMod 0 := ((-m : ℤ) : ZMod 0)
  let i' : ZMod 0 := ((-m' : ℤ) : ZMod 0)
  have hm : -(ZMod.cast i : ℤ) = m := by
    change -(ZMod.cast ((-m : ℤ) : ZMod 0) : ℤ) = m
    rw [ZMod.cast_intCast', Int.cast_id, neg_neg]
  have hm' : -(ZMod.cast i' : ℤ) = m' := by
    change -(ZMod.cast ((-m' : ℤ) : ZMod 0) : ℤ) = m'
    rw [ZMod.cast_intCast', Int.cast_id, neg_neg]
  rw [← hm, ← hm', ← dihedralHom_r_zmod hh hx i, ← dihedralHom_sr_zmod hh hx i'] at heq
  have hdi : (DihedralGroup.r i : DihedralGroup 0) = DihedralGroup.sr i' := hinj heq
  cases hdi

private lemma dihedral_normalForm_inj (hh : h ^ 2 = 1) (hx : x ^ 2 = 1)
    (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) {b b' : Bool} {m m' : ℤ}
    (heq : (if b then h * (x * h) ^ m else (x * h) ^ m) =
      (if b' then h * (x * h) ^ m' else (x * h) ^ m')) :
    b = b' ∧ m = m' := by
  cases b <;> cases b'
  · exact ⟨rfl, (dihedral_zpow_inj hxh).mp heq⟩
  · exact absurd heq (dihedral_zpow_ne_mul_zpow hh hx hxh)
  · exact absurd heq.symm (dihedral_zpow_ne_mul_zpow hh hx hxh)
  · exact ⟨rfl, (dihedral_mul_zpow_inj hxh).mp heq⟩

/-- Every element of `Subgroup.closure ({h, x} : Set G)` has a unique dihedral normal form
`(b, m) : Bool × ℤ` as `if b then h * (x * h) ^ m else (x * h) ^ m`. -/
theorem dihedral_existsUnique_normalForm (hh : h ^ 2 = 1) (hx : x ^ 2 = 1)
    (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) {y : G}
    (hy : y ∈ Subgroup.closure ({h, x} : Set G)) :
    ∃! p : Bool × ℤ, y = if p.1 then h * (x * h) ^ p.2 else (x * h) ^ p.2 := by
  have hrange := TauCeti.range_dihedralHom (mul_self_of_sq_eq_one hh)
    (mul_self_of_sq_eq_one hx) (pow_zero (h * x))
  rw [← hrange] at hy
  obtain ⟨d, rfl⟩ := hy
  cases d with
  | r i =>
    refine ⟨(false, -(ZMod.cast i : ℤ)), ?_, ?_⟩
    · exact dihedralHom_r_zmod hh hx i
    · rintro ⟨b, m⟩ hbm
      have ⟨hb, hm⟩ := dihedral_normalForm_inj hh hx hxh (b' := false) (m' := -(ZMod.cast i : ℤ))
        (hbm.symm.trans (dihedralHom_r_zmod hh hx i))
      exact Prod.ext hb hm
  | sr i =>
    refine ⟨(true, -(ZMod.cast i : ℤ)), ?_, ?_⟩
    · exact dihedralHom_sr_zmod hh hx i
    · rintro ⟨b, m⟩ hbm
      have ⟨hb, hm⟩ := dihedral_normalForm_inj hh hx hxh (b' := true) (m' := -(ZMod.cast i : ℤ))
        (hbm.symm.trans (dihedralHom_sr_zmod hh hx i))
      exact Prod.ext hb hm

/-- Every orbit stage `(leftConj (Subgroup.zpowers h)).orbitStage x n` is finite whenever
`h ^ 2 = 1`. -/
theorem finite_orbitStage_leftConj_dihedral (hh : h ^ 2 = 1) (x : G) (n : ℕ) :
    ((leftConj (Subgroup.zpowers h)).orbitStage x n).Finite := by
  induction n with
  | zero =>
    rw [orbitStage_zero]
    exact Set.finite_singleton x
  | succ n ih =>
    rw [orbitStage_succ]
    refine (ih.union ((ih.prod ih).image fun p : G × G ↦ p.1⁻¹ * h * p.1 * p.2)).subset ?_
    intro y hy
    rw [mem_fullImage_iff] at hy
    obtain ⟨g, a, ha, b, hb, rfl⟩ := hy
    rw [leftConj_act]
    rcases (Subgroup.mem_zpowers_iff_of_sq_eq_one hh).mp g.2 with hg | hg
    · exact Or.inl (by simpa [hg] using hb)
    · exact Or.inr ⟨(a, b), ⟨ha, hb⟩, by rw [hg]⟩

private lemma conj_dihedral_zpow (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (m : ℤ) :
    ((x * h) ^ m)⁻¹ * h * (x * h) ^ m = h * (x * h) ^ (2 * m) := by
  rw [← zpow_neg, zpow_mul_involution hh hx (-m), neg_neg, mul_assoc, ← zpow_add, ← two_mul]

private lemma conj_dihedral_mul_zpow (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (m : ℤ) :
    (h * (x * h) ^ m)⁻¹ * h * (h * (x * h) ^ m) = h * (x * h) ^ (2 * m) := by
  calc
    (h * (x * h) ^ m)⁻¹ * h * (h * (x * h) ^ m)
      = ((x * h) ^ m)⁻¹ * (h * h) * (h * (x * h) ^ m) := by
        simp only [mul_inv_rev, inv_eq_self_of_sq_eq_one hh, mul_assoc]
    _ = ((x * h) ^ m)⁻¹ * h * (x * h) ^ m := by
        simp only [mul_self_of_sq_eq_one hh, mul_one, mul_assoc]
    _ = h * (x * h) ^ (2 * m) := conj_dihedral_zpow hh hx m

private lemma modEq_four_two_mul_add {m r : ℤ} (hm : m ≡ 1 [ZMOD 4] ∨ m ≡ 3 [ZMOD 4])
    (hr : r ≡ 1 [ZMOD 4]) : 2 * m + r ≡ 3 [ZMOD 4] := by
  rw [Int.ModEq] at hr ⊢
  rcases hm with hm | hm <;> rw [Int.ModEq] at hm <;> omega

private lemma modEq_four_sub_two_mul {m r : ℤ} (hm : m ≡ 1 [ZMOD 4] ∨ m ≡ 3 [ZMOD 4])
    (hr : r ≡ 3 [ZMOD 4]) : r - 2 * m ≡ 1 [ZMOD 4] := by
  rw [Int.ModEq] at hr ⊢
  rcases hm with hm | hm <;> rw [Int.ModEq] at hm <;> omega

private lemma mul_zpow_mul_mul_zpow (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (m r : ℤ) :
    (h * (x * h) ^ m) * (h * (x * h) ^ r) = (x * h) ^ (r - m) := by
  calc
    (h * (x * h) ^ m) * (h * (x * h) ^ r)
      = h * ((x * h) ^ m * h) * (x * h) ^ r := by simp only [mul_assoc]
    _ = h * (h * (x * h) ^ (-m)) * (x * h) ^ r := by rw [zpow_mul_involution hh hx m]
    _ = (h * h) * ((x * h) ^ (-m) * (x * h) ^ r) := by simp only [mul_assoc]
    _ = (x * h) ^ (r - m) := by
        rw [mul_self_of_sq_eq_one hh, one_mul, ← zpow_add, neg_add_eq_sub]

/-- Every element in `(leftConj (Subgroup.zpowers h)).orbitStage x n` has either the form
`(x * h) ^ m` with `m ≡ 1 [ZMOD 4]` or the form `h * (x * h) ^ m` with `m ≡ 3 [ZMOD 4]`. -/
theorem orbitStage_leftConj_dihedral_mod_four (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) {n : ℕ} {y : G}
    (hy : y ∈ (leftConj (Subgroup.zpowers h)).orbitStage x n) :
    (∃ m : ℤ, m ≡ 1 [ZMOD 4] ∧ y = (x * h) ^ m) ∨
      (∃ m : ℤ, m ≡ 3 [ZMOD 4] ∧ y = h * (x * h) ^ m) := by
  induction n generalizing y with
  | zero =>
    rw [orbitStage_zero, Set.mem_singleton_iff] at hy
    refine Or.inr ⟨-1, by decide, ?_⟩
    rw [hy, zpow_neg_one]
    exact dihedral_eq_mul_inv h hx
  | succ n ih =>
    rw [orbitStage_succ, mem_fullImage_iff] at hy
    obtain ⟨g, a, ha, b, hb, rfl⟩ := hy
    rw [leftConj_act]
    rcases (Subgroup.mem_zpowers_iff_of_sq_eq_one hh).mp g.2 with hg | hg
    · rw [hg, mul_one, inv_mul_cancel, one_mul]
      exact ih hb
    · rw [hg]
      obtain ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ := ih ha
      · have hconj : ((x * h) ^ m)⁻¹ * h * (x * h) ^ m = h * (x * h) ^ (2 * m) :=
          conj_dihedral_zpow hh hx m
        obtain ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ := ih hb
        · refine Or.inr ⟨2 * m + r, modEq_four_two_mul_add (Or.inl hm) hr, ?_⟩
          rw [hconj, mul_assoc, ← zpow_add]
        · refine Or.inl ⟨r - 2 * m, modEq_four_sub_two_mul (Or.inl hm) hr, ?_⟩
          rw [hconj, mul_zpow_mul_mul_zpow hh hx (2 * m) r]
      · have hconj : (h * (x * h) ^ m)⁻¹ * h * (h * (x * h) ^ m) = h * (x * h) ^ (2 * m) :=
          conj_dihedral_mul_zpow hh hx m
        obtain ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ := ih hb
        · refine Or.inr ⟨2 * m + r, modEq_four_two_mul_add (Or.inr hm) hr, ?_⟩
          rw [hconj, mul_assoc, ← zpow_add]
        · refine Or.inl ⟨r - 2 * m, modEq_four_sub_two_mul (Or.inr hm) hr, ?_⟩
          rw [hconj, mul_zpow_mul_mul_zpow hh hx (2 * m) r]

private lemma zpow_mul_right_eq (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (i : ℕ) :
    (x * h) ^ i * x = h * (x * h) ^ (-((i + 1 : ℕ) : ℤ)) := by
  calc
    (x * h) ^ i * x
      = (x * h) ^ (i : ℤ) * (h * (x * h) ^ (-1 : ℤ)) := by
        rw [zpow_natCast, zpow_neg_one, ← dihedral_eq_mul_inv h hx]
    _ = ((x * h) ^ (i : ℤ) * h) * (x * h) ^ (-1 : ℤ) := by rw [mul_assoc]
    _ = (h * (x * h) ^ (-(i : ℤ))) * (x * h) ^ (-1 : ℤ) := by
        rw [zpow_mul_involution hh hx (i : ℤ)]
    _ = h * (x * h) ^ (-((i + 1 : ℕ) : ℤ)) := by
        rw [mul_assoc, ← zpow_add, Nat.cast_add, Nat.cast_one]
        ring_nf

private lemma mul_zpow_mul_right_eq (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (i : ℕ) :
    h * (x * h) ^ i * x = (x * h) ^ (-((i + 1 : ℕ) : ℤ)) := by
  calc
    h * (x * h) ^ i * x
      = h * ((x * h) ^ i * x) := by rw [mul_assoc]
    _ = h * (h * (x * h) ^ (-((i + 1 : ℕ) : ℤ))) := by rw [zpow_mul_right_eq hh hx i]
    _ = (h * h) * (x * h) ^ (-((i + 1 : ℕ) : ℤ)) := by rw [mul_assoc]
    _ = (x * h) ^ (-((i + 1 : ℕ) : ℤ)) := by rw [mul_self_of_sq_eq_one hh, one_mul]

private def fourFormVal (h x : G) : Fin 4 → ℕ → G
  | 0, i => (x * h) ^ i
  | 1, i => (x * h) ^ i * x
  | 2, i => h * (x * h) ^ i
  | 3, i => h * (x * h) ^ i * x

private def fourFormPair : Fin 4 → ℕ → Bool × ℤ
  | 0, i => (false, (i : ℤ))
  | 1, i => (true, -((i + 1 : ℕ) : ℤ))
  | 2, i => (true, (i : ℤ))
  | 3, i => (false, -((i + 1 : ℕ) : ℤ))

private lemma fourFormVal_eq_normalForm (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (k : Fin 4) (i : ℕ) :
    fourFormVal h x k i =
      if (fourFormPair k i).1 then h * (x * h) ^ (fourFormPair k i).2
      else (x * h) ^ (fourFormPair k i).2 := by
  fin_cases k
  · simp [fourFormVal, fourFormPair]
  · simp [fourFormVal, fourFormPair, zpow_mul_right_eq hh hx i]
  · simp [fourFormVal, fourFormPair]
  · simp [fourFormVal, fourFormPair, mul_zpow_mul_right_eq hh hx i]

private lemma fourForm_inj (hh : h ^ 2 = 1) (hx : x ^ 2 = 1)
    (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) {k k' : Fin 4} {i i' : ℕ}
    (heq : fourFormVal h x k i = fourFormVal h x k' i') :
    k = k' ∧ i = i' := by
  rw [fourFormVal_eq_normalForm hh hx k i, fourFormVal_eq_normalForm hh hx k' i'] at heq
  have hpair : fourFormPair k i = fourFormPair k' i' := by
    fin_cases k <;> fin_cases k' <;>
      simp only [fourFormPair, Bool.false_eq_true, ↓reduceIte] at heq ⊢
    all_goals first
      | exact Prod.ext rfl (by have hm := (dihedral_zpow_inj hxh).mp heq; omega)
      | exact Prod.ext rfl (by have hm := (dihedral_mul_zpow_inj hxh).mp heq; omega)
      | exact absurd heq (dihedral_zpow_ne_mul_zpow hh hx hxh)
      | exact absurd heq.symm (dihedral_zpow_ne_mul_zpow hh hx hxh)
  fin_cases k <;> fin_cases k' <;> simp [fourFormPair] at hpair <;> omega

/-- Every element `y ≠ x` in `(leftConj (Subgroup.zpowers h)).orbitStage x n` has a unique
reduced form among `(i) (x * h) ^ i`, `(ii) (x * h) ^ i * x`, `(iii) h * (x * h) ^ i`, and
`(iv) h * (x * h) ^ i * x` with `1 ≤ i`. -/
theorem orbitStage_leftConj_dihedral_four_forms (hh : h ^ 2 = 1) (hx : x ^ 2 = 1)
    (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) {n : ℕ} {y : G}
    (hy : y ∈ (leftConj (Subgroup.zpowers h)).orbitStage x n) (hyx : y ≠ x) :
    ∃! p : Fin 4 × ℕ, 1 ≤ p.2 ∧
      y = match p.1 with
        | 0 => (x * h) ^ p.2
        | 1 => (x * h) ^ p.2 * x
        | 2 => h * (x * h) ^ p.2
        | 3 => h * (x * h) ^ p.2 * x := by
  have hex : ∃ p : Fin 4 × ℕ, 1 ≤ p.2 ∧ y = fourFormVal h x p.1 p.2 := by
    obtain ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ := orbitStage_leftConj_dihedral_mod_four hh hx hy
    · by_cases hmpos : 0 < m
      · refine ⟨(0, m.natAbs), by omega, ?_⟩
        simp only [fourFormVal, ← zpow_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ m)]
      · have hmneg : m ≤ -3 := by
          rw [Int.ModEq] at hm
          omega
        refine ⟨(3, (-m - 1).natAbs), by omega, ?_⟩
        change (x * h) ^ m = h * (x * h) ^ (-m - 1).natAbs * x
        rw [mul_zpow_mul_right_eq hh hx]
        congr 1
        omega
    · by_cases hmpos : 0 < m
      · refine ⟨(2, m.natAbs), by omega, ?_⟩
        simp only [fourFormVal, ← zpow_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ m)]
      · have hne : m ≠ -1 := by
          rintro rfl
          apply hyx
          rw [zpow_neg_one]
          exact (dihedral_eq_mul_inv h hx).symm
        have hmneg : m ≤ -5 := by
          rw [Int.ModEq] at hm
          omega
        refine ⟨(1, (-m - 1).natAbs), by omega, ?_⟩
        change h * (x * h) ^ m = (x * h) ^ (-m - 1).natAbs * x
        rw [zpow_mul_right_eq hh hx]
        congr 2
        omega
  obtain ⟨⟨k, i⟩, hi, rfl⟩ := hex
  refine ⟨(k, i), ⟨hi, ?_⟩, ?_⟩
  · fin_cases k <;> rfl
  · rintro ⟨k', i'⟩ ⟨_, heq⟩
    have heq' : fourFormVal h x k i = fourFormVal h x k' i' := by
      rw [heq]
      fin_cases k' <;> rfl
    obtain ⟨rfl, rfl⟩ := fourForm_inj hh hx hxh heq'
    rfl

private lemma prod_mem_orbitStage_one (hx : x ^ 2 = 1) :
    x * h ∈ (leftConj (Subgroup.zpowers h)).orbitStage x 1 := by
  rw [orbitStage_one, mem_pointImage_iff]
  refine ⟨⟨h, Subgroup.mem_zpowers h⟩, ?_⟩
  rw [leftConj_act, inv_eq_self_of_sq_eq_one hx, mul_assoc, mul_assoc, mul_self_of_sq_eq_one hx,
    mul_one]

private lemma zpow_step_mem_orbitStage_succ {n : ℕ} (hh : h ^ 2 = 1) (hx : x ^ 2 = 1)
    (hn : 1 ≤ n) {m : ℤ} :
    ((x * h) ^ m ∈ (leftConj (Subgroup.zpowers h)).orbitStage x n →
      h * (x * h) ^ (m + 2) ∈ (leftConj (Subgroup.zpowers h)).orbitStage x (n + 1) ∧
        h * (x * h) ^ (m - 2) ∈ (leftConj (Subgroup.zpowers h)).orbitStage x (n + 1)) ∧
    (h * (x * h) ^ m ∈ (leftConj (Subgroup.zpowers h)).orbitStage x n →
      (x * h) ^ (m + 2) ∈ (leftConj (Subgroup.zpowers h)).orbitStage x (n + 1) ∧
        (x * h) ^ (m - 2) ∈ (leftConj (Subgroup.zpowers h)).orbitStage x (n + 1)) := by
  have ht : x * h ∈ (leftConj (Subgroup.zpowers h)).orbitStage x n :=
    orbitStage_mono (leftConj (Subgroup.zpowers h)) x hn (prod_mem_orbitStage_one hx)
  have hxmem : x ∈ (leftConj (Subgroup.zpowers h)).orbitStage x n :=
    mem_orbitStage_self (leftConj (Subgroup.zpowers h)) x n
  have hact1 (y : G) : (leftConj (Subgroup.zpowers h)).act ⟨h, Subgroup.mem_zpowers h⟩ (x * h) y =
      h * (x * h) ^ (2 : ℤ) * y := by
    rw [leftConj_act]
    dsimp only
    have hconj := conj_dihedral_zpow hh hx 1
    rw [zpow_one, two_mul, show (1 : ℤ) + 1 = 2 by rfl] at hconj
    rw [hconj]
  have hact2 (y : G) : (leftConj (Subgroup.zpowers h)).act ⟨h, Subgroup.mem_zpowers h⟩ x y =
      h * (x * h) ^ (-2 : ℤ) * y := by
    rw [leftConj_act]
    dsimp only
    have hconj := conj_dihedral_mul_zpow hh hx (-1)
    rw [zpow_neg_one, ← dihedral_eq_mul_inv h hx, show (2 : ℤ) * (-1) = -2 by rfl] at hconj
    rw [hconj]
  constructor
  · intro hy
    refine ⟨?_, ?_⟩
    · have hmem : (leftConj (Subgroup.zpowers h)).act ⟨h, Subgroup.mem_zpowers h⟩ (x * h)
          ((x * h) ^ m) ∈ (leftConj (Subgroup.zpowers h)).orbitStage x (n + 1) := by
        rw [orbitStage_succ, mem_fullImage_iff]
        exact ⟨⟨h, Subgroup.mem_zpowers h⟩, x * h, ht, (x * h) ^ m, hy, rfl⟩
      rw [hact1, mul_assoc, ← zpow_add, add_comm 2 m] at hmem
      exact hmem
    · have hmem : (leftConj (Subgroup.zpowers h)).act ⟨h, Subgroup.mem_zpowers h⟩ x
          ((x * h) ^ m) ∈ (leftConj (Subgroup.zpowers h)).orbitStage x (n + 1) := by
        rw [orbitStage_succ, mem_fullImage_iff]
        exact ⟨⟨h, Subgroup.mem_zpowers h⟩, x, hxmem, (x * h) ^ m, hy, rfl⟩
      rw [hact2, mul_assoc, ← zpow_add, add_comm (-2) m, ← sub_eq_add_neg] at hmem
      exact hmem
  · intro hy
    refine ⟨?_, ?_⟩
    · have hmem : (leftConj (Subgroup.zpowers h)).act ⟨h, Subgroup.mem_zpowers h⟩ x
          (h * (x * h) ^ m) ∈ (leftConj (Subgroup.zpowers h)).orbitStage x (n + 1) := by
        rw [orbitStage_succ, mem_fullImage_iff]
        exact ⟨⟨h, Subgroup.mem_zpowers h⟩, x, hxmem, h * (x * h) ^ m, hy, rfl⟩
      rw [hact2, mul_zpow_mul_mul_zpow hh hx (-2) m, sub_neg_eq_add] at hmem
      exact hmem
    · have hmem : (leftConj (Subgroup.zpowers h)).act ⟨h, Subgroup.mem_zpowers h⟩ (x * h)
          (h * (x * h) ^ m) ∈ (leftConj (Subgroup.zpowers h)).orbitStage x (n + 1) := by
        rw [orbitStage_succ, mem_fullImage_iff]
        exact ⟨⟨h, Subgroup.mem_zpowers h⟩, x * h, ht, h * (x * h) ^ m, hy, rfl⟩
      rw [hact1, mul_zpow_mul_mul_zpow hh hx 2 m] at hmem
      exact hmem

/-- For every `n ≥ 1`, stage `n` of the left-conjugation orbit of `x` under `Subgroup.zpowers h`
is strictly contained in stage `n + 1`. -/
theorem orbitStage_ssubset_succ_leftConj_dihedral (hh : h ^ 2 = 1) (hx : x ^ 2 = 1)
    (hxh : ∀ m : ℕ, 1 ≤ m → (x * h) ^ m ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    (leftConj (Subgroup.zpowers h)).orbitStage x n ⊂
      (leftConj (Subgroup.zpowers h)).orbitStage x (n + 1) := by
  classical
  let S : Set G := (leftConj (Subgroup.zpowers h)).orbitStage x n
  let B : Set ℤ := {m : ℤ | (x * h) ^ m ∈ S ∨ h * (x * h) ^ m ∈ S}
  have hSfin : S.Finite := finite_orbitStage_leftConj_dihedral hh x n
  have hBfin : B.Finite := by
    have hBeq : B =
        ((fun m : ℤ ↦ (x * h) ^ m) ⁻¹' S) ∪ ((fun m : ℤ ↦ h * (x * h) ^ m) ⁻¹' S) := rfl
    rw [hBeq]
    exact (hSfin.preimage fun _ _ _ _ heq ↦ (dihedral_zpow_inj hxh).mp heq).union
      (hSfin.preimage fun _ _ _ _ heq ↦ (dihedral_mul_zpow_inj hxh).mp heq)
  let Bf : Finset ℤ := hBfin.toFinset
  have h1mem : (1 : ℤ) ∈ Bf := by
    rw [Set.Finite.mem_toFinset]
    refine Or.inl ?_
    rw [zpow_one]
    exact orbitStage_mono (leftConj (Subgroup.zpowers h)) x hn (prod_mem_orbitStage_one hx)
  obtain ⟨m, hmBf, hmsup⟩ := Finset.exists_mem_eq_sup Bf ⟨1, h1mem⟩ Int.natAbs
  have hle : ∀ k : ℤ, ((x * h) ^ k ∈ S ∨ h * (x * h) ^ k ∈ S) → k.natAbs ≤ m.natAbs := by
    intro k hk
    rw [← hmsup]
    exact Finset.le_sup (hBfin.mem_toFinset.mpr hk)
  have hmS : (x * h) ^ m ∈ S ∨ h * (x * h) ^ m ∈ S := hBfin.mem_toFinset.mp hmBf
  have hex : ∃ z ∈ (leftConj (Subgroup.zpowers h)).orbitStage x (n + 1), z ∉ S := by
    have hstep := zpow_step_mem_orbitStage_succ hh hx hn (m := m)
    rcases hmS with hy | hy
    · by_cases hmpos : 0 < m
      · refine ⟨h * (x * h) ^ (m + 2), (hstep.1 hy).1, fun hmem ↦ ?_⟩
        have hbad := hle (m + 2) (Or.inr hmem)
        omega
      · refine ⟨h * (x * h) ^ (m - 2), (hstep.1 hy).2, fun hmem ↦ ?_⟩
        have hbad := hle (m - 2) (Or.inr hmem)
        omega
    · by_cases hmpos : 0 < m
      · refine ⟨(x * h) ^ (m + 2), (hstep.2 hy).1, fun hmem ↦ ?_⟩
        have hbad := hle (m + 2) (Or.inl hmem)
        omega
      · refine ⟨(x * h) ^ (m - 2), (hstep.2 hy).2, fun hmem ↦ ?_⟩
        have hbad := hle (m - 2) (Or.inl hmem)
        omega
  obtain ⟨z, hz1, hz0⟩ := hex
  exact ⟨orbitStage_subset_succ (leftConj (Subgroup.zpowers h)) x n, fun hsub ↦ hz0 (hsub hz1)⟩

/-- For every `n ≥ 1`, stage `n` of the left-conjugation orbit of `x` under `Subgroup.zpowers h`
is strictly smaller than stage `n + 1`. -/
theorem orbitStage_ne_succ_leftConj_dihedral (hh : h ^ 2 = 1) (hx : x ^ 2 = 1)
    (hxh : ∀ m : ℕ, 1 ≤ m → (x * h) ^ m ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    (leftConj (Subgroup.zpowers h)).orbitStage x n ≠
      (leftConj (Subgroup.zpowers h)).orbitStage x (n + 1) :=
  (orbitStage_ssubset_succ_leftConj_dihedral hh hx hxh hn).ne

/-- Under the dihedral hypotheses, the left-conjugation binary orbit of `x` under
`Subgroup.zpowers h` is infinitely generated. -/
theorem not_isFinitelyGeneratedOrbit_leftConj_dihedral (hh : h ^ 2 = 1) (hx : x ^ 2 = 1)
    (hxh : ∀ m : ℕ, 1 ≤ m → (x * h) ^ m ≠ 1) :
    ¬ (leftConj (Subgroup.zpowers h)).IsFinitelyGeneratedOrbit x :=
  (not_isFinitelyGeneratedOrbit_iff_forall_ne _ _).mpr fun _ hn ↦
    orbitStage_ne_succ_leftConj_dihedral hh hx hxh hn

private theorem dihedralZero_infinitelyGenerated_witness :
    let h : DihedralGroup 0 := DihedralGroup.sr 0
    let x : DihedralGroup 0 := DihedralGroup.sr (-1)
    ¬ (leftConj (Subgroup.zpowers h)).IsDistributive ∧
      ¬ (leftConj (Subgroup.zpowers h)).IsBiInvariant
        ((leftConj (Subgroup.zpowers h)).pointImage x x) ∧
      (∀ n : ℕ, 1 ≤ n →
        (leftConj (Subgroup.zpowers h)).orbitStage x n ⊂
          (leftConj (Subgroup.zpowers h)).orbitStage x (n + 1)) ∧
      ¬ (leftConj (Subgroup.zpowers h)).IsFinitelyGeneratedOrbit x := by
  intro h x
  have hh : h ^ 2 = 1 := by simp [h, sq]
  have hx : x ^ 2 = 1 := by simp [x, sq]
  have hxh : ∀ m : ℕ, 1 ≤ m → (x * h) ^ m ≠ 1 := by
    intro m hm
    simp only [h, x, DihedralGroup.sr_mul_sr, sub_neg_eq_add, zero_add, DihedralGroup.r_one_pow,
      DihedralGroup.one_def, ne_eq, DihedralGroup.r.injEq, ZMod.natCast_eq_zero_iff, zero_dvd_iff]
    omega
  have hnotfg : ¬ (leftConj (Subgroup.zpowers h)).IsFinitelyGeneratedOrbit x :=
    not_isFinitelyGeneratedOrbit_leftConj_dihedral hh hx hxh
  have hnotbi : ¬ (leftConj (Subgroup.zpowers h)).IsBiInvariant
      ((leftConj (Subgroup.zpowers h)).pointImage x x) := by
    intro hbi
    apply hnotfg
    exact (isFinitelyGeneratedOrbit_iff_exists_isBiInvariant _ _).mpr
      ⟨1, le_rfl, by rw [orbitStage_one]; exact hbi⟩
  have hnotdist : ¬ (leftConj (Subgroup.zpowers h)).IsDistributive := fun hdist ↦
    hnotfg (isFinitelyGeneratedOrbit_of_isDistributive hdist x)
  exact ⟨hnotdist, hnotbi,
    fun n hn ↦ orbitStage_ssubset_succ_leftConj_dihedral hh hx hxh hn, hnotfg⟩

end DihedralCriterion

end BinaryMulAction

end PaperLib
