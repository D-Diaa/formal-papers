module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Excess-One Radius-Two Moore Cayley Sets and Group Ring Splitting

Integral group ring calculus (`Finset.toGroupRing`, `MonoidAlgebra.zpowHom`, Frobenius-type
congruences modulo `2` and `3`), definition of excess-one radius-`2` Moore Cayley sets
(`Finset.IsRadiusTwoExcessOneMooreSet`), uniqueness of the index-`2` odd-order subgroup and
involution in finite abelian groups of order `2(n^2 + n + 1)`, and exact product splitting
equivalences with excess-one Moore pairs (`Finset.IsExcessOneMoorePair`).

All declarations depend solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Finset.toGroupRing`, `Finset.toGroupRing_apply`, `Finset.toGroupRing_mul_apply`,
  `Finset.toGroupRing_mul_apply_eq_sum`, `Finset.sum_toGroupRing`.
- `MonoidAlgebra.zpowHom`, `MonoidAlgebra.zpowHom_mul`,
  `MonoidAlgebra.dvd_two_coeff_sq_sub_zpowHom_two`,
  `MonoidAlgebra.dvd_three_coeff_pow_three_sub_zpowHom_three`,
  `MonoidAlgebra.pow_three_sub_zpowHom_three_apply_emod_three`.
- `Finset.IsRadiusTwoExcessOneMooreSet`, `Finset.mooreOddSubgroup`,
  `Finset.existsUnique_orderOf_eq_two_of_card_eq`, `Finset.eq_mooreOddSubgroup_of_card_eq`,
  `Finset.mooreOddSubgroupProdEquiv`.
- `Finset.IsExcessOneMoorePair`, `Finset.mooreProdSet`, `Finset.mooreSliceLeft`,
  `Finset.mooreSliceRight`, `Finset.isRadiusTwoExcessOneMooreSet_mooreProdSet_iff`,
  `Finset.exists_isRadiusTwoExcessOneMooreSet_iff_exists_mooreOddSubgroup`,
  `Finset.exists_isRadiusTwoExcessOneMooreSet_iff_exists_isExcessOneMoorePair`,
  `Finset.not_isRadiusTwoExcessOneMooreSet_of_forall_not_isExcessOneMoorePair`.
-/

public section

namespace Finset

section ToGroupRing

/-- Characteristic group-ring element `∑ g ∈ D, single g 1` in `MonoidAlgebra ℤ G`. -/
noncomputable def toGroupRing {G : Type*} (D : Finset G) : MonoidAlgebra ℤ G :=
  ∑ g ∈ D, MonoidAlgebra.single g (1 : ℤ)

/-- Definitional expansion of `Finset.toGroupRing`. -/
theorem toGroupRing_def {G : Type*} (D : Finset G) :
    D.toGroupRing = ∑ g ∈ D, MonoidAlgebra.single g (1 : ℤ) := by rfl

private lemma finsupp_finset_sum_apply {α ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by simp

@[simp, grind =]
theorem toGroupRing_apply {G : Type*} [DecidableEq G] (D : Finset G) (g : G) :
    D.toGroupRing.coeff g = if g ∈ D then 1 else 0 := by
  rw [toGroupRing_def, MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Coefficient of `g ∈ D` in `D.toGroupRing` equals `1`. -/
theorem toGroupRing_apply_of_mem {G : Type*} {D : Finset G} {g : G} (hg : g ∈ D) :
    D.toGroupRing.coeff g = 1 := by classical simp [hg]

/-- Coefficient of `g ∉ D` in `D.toGroupRing` equals `0`. -/
theorem toGroupRing_apply_of_notMem {G : Type*} {D : Finset G} {g : G} (hg : g ∉ D) :
    D.toGroupRing.coeff g = 0 := by classical simp [hg]

/-- Membership characterization via `D.toGroupRing.coeff g = 1`. -/
theorem mem_iff_toGroupRing_apply_eq_one {G : Type*} {D : Finset G} {g : G} :
    g ∈ D ↔ D.toGroupRing.coeff g = 1 := by classical simp

/-- Non-membership characterization via `D.toGroupRing.coeff g = 0`. -/
theorem notMem_iff_toGroupRing_apply_eq_zero {G : Type*} {D : Finset G} {g : G} :
    g ∉ D ↔ D.toGroupRing.coeff g = 0 := by classical simp

@[simp]
theorem toGroupRing_empty {G : Type*} : (∅ : Finset G).toGroupRing = 0 := by
  rw [toGroupRing_def, sum_empty]

@[simp]
theorem toGroupRing_singleton {G : Type*} (g : G) :
    ({g} : Finset G).toGroupRing = MonoidAlgebra.single g 1 := by
  rw [toGroupRing_def, sum_singleton]

/-- Disjoint union of finite subsets corresponds to addition in `MonoidAlgebra ℤ G`. -/
theorem toGroupRing_union_disjoint {G : Type*} [DecidableEq G] {A B : Finset G}
    (h : Disjoint A B) : (A ∪ B).toGroupRing = A.toGroupRing + B.toGroupRing := by
  rw [toGroupRing_def, toGroupRing_def, toGroupRing_def, sum_union h]

@[simp]
theorem toGroupRing_disjUnion {G : Type*} (A B : Finset G) (h : Disjoint A B) :
    (A.disjUnion B h).toGroupRing = A.toGroupRing + B.toGroupRing := by
  rw [toGroupRing_def, toGroupRing_def, toGroupRing_def, sum_disjUnion]

/-- Set difference `A \ B` for `B ⊆ A` corresponds to subtraction in `MonoidAlgebra ℤ G`. -/
theorem toGroupRing_sdiff {G : Type*} [DecidableEq G] {A B : Finset G} (h : B ⊆ A) :
    (A \ B).toGroupRing = A.toGroupRing - B.toGroupRing := by
  apply MonoidAlgebra.coeff_injective; ext g
  simp only [toGroupRing_apply, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, mem_sdiff]
  by_cases hgB : g ∈ B
  · simp [hgB, h hgB]
  · by_cases hgA : g ∈ A <;> simp [hgA, hgB]

/-- Coefficient of `g` in `A.toGroupRing * B.toGroupRing` counts pairs `(a, b) ∈ A ×ˢ B`
with `a * b = g`. -/
theorem toGroupRing_mul_apply {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (g : G) :
    (A.toGroupRing * B.toGroupRing).coeff g =
      (#((A ×ˢ B).filter fun p ↦ p.1 * p.2 = g) : ℤ) := by
  rw [toGroupRing_def, toGroupRing_def, sum_mul]
  simp_rw [mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
  simp_rw [MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [← sum_product', sum_boole]

/-- Coefficient of `g` in `A.toGroupRing * B.toGroupRing` equals the single sum over `a ∈ A`
of `1` if `a⁻¹ * g ∈ B` else `0`. -/
theorem toGroupRing_mul_apply_eq_sum {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (g : G) :
    (A.toGroupRing * B.toGroupRing).coeff g =
      ∑ a ∈ A, if a⁻¹ * g ∈ B then (1 : ℤ) else 0 := by
  rw [toGroupRing_def, toGroupRing_def, sum_mul, MonoidAlgebra.coeff_sum,
    finsupp_finset_sum_apply]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum, MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hmem : a⁻¹ * g ∈ B
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, sum_eq_single (a⁻¹ * g)]
    · simp
    · intro b _ hb; rw [ite_eq_right_iff]; intro heq
      exact absurd (eq_inv_mul_of_mul_eq heq) hb
    · intro h; exact absurd hmem h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
    refine sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
    exact absurd ((eq_inv_mul_of_mul_eq heq).symm ▸ hb) hmem

/-- Augmentation sum of `D.toGroupRing` equals the integer cardinality `(#D : ℤ)`. -/
theorem sum_toGroupRing {G : Type*} (D : Finset G) :
    D.toGroupRing.coeff.sum (fun _ c ↦ c) = (#D : ℤ) := by
  classical
  induction D using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [toGroupRing_def, sum_insert ha, ← toGroupRing_def, MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih]
    simp [MonoidAlgebra.coeff_single, ha, add_comm]

/-- Pushing `D.toGroupRing` forward along a monoid homomorphism sums `single (f g) 1`. -/
theorem mapDomainRingHom_toGroupRing {G H : Type*} [Monoid G] [Monoid H]
    (f : G →* H) (D : Finset G) :
    MonoidAlgebra.mapDomainRingHom ℤ f D.toGroupRing =
      ∑ g ∈ D, MonoidAlgebra.single (f g) 1 := by
  rw [toGroupRing_def, map_sum]; simp

/-- Pushing `D.toGroupRing` forward along a multiplicative equivalence yields `(D.map e)`. -/
theorem mapDomainRingHom_mulEquiv_toGroupRing {G H : Type*} [Monoid G] [Monoid H]
    (e : G ≃* H) (D : Finset G) :
    MonoidAlgebra.mapDomainRingHom ℤ e.toMonoidHom D.toGroupRing =
      (D.map e.toEmbedding).toGroupRing := by
  rw [mapDomainRingHom_toGroupRing, toGroupRing_def, sum_map]; rfl

end ToGroupRing

end Finset

namespace MonoidAlgebra

section ZPowHom

/-- Additive group-ring endomorphism induced by `g ↦ g ^ t` on `G`. -/
noncomputable def zpowHom {R G : Type*} [Semiring R] [Group G] (t : ℤ) :
    MonoidAlgebra R G →+ MonoidAlgebra R G where
  toFun := mapDomain (fun g : G ↦ g ^ t)
  map_zero' := mapDomain_zero _
  map_add' := mapDomain_add _

/-- Definitional expansion of `MonoidAlgebra.zpowHom`. -/
theorem zpowHom_def {R G : Type*} [Semiring R] [Group G] (t : ℤ) (A : MonoidAlgebra R G) :
    zpowHom t A = mapDomain (fun g : G ↦ g ^ t) A := by rfl

@[simp, grind =]
theorem zpowHom_single {R G : Type*} [Semiring R] [Group G] (t : ℤ) (g : G) (r : R) :
    zpowHom t (single g r) = single (g ^ t) r := by rw [zpowHom_def, mapDomain_single]

@[simp]
theorem zpowHom_one_exp {R G : Type*} [Semiring R] [Group G] (A : MonoidAlgebra R G) :
    zpowHom 1 A = A := by
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ hx hy => simp [hx, hy] | single _ _ => simp

@[simp]
theorem zpowHom_one_val {R G : Type*} [Semiring R] [Group G] (t : ℤ) :
    zpowHom t (1 : MonoidAlgebra R G) = 1 := by rw [one_def, zpowHom_single, one_zpow]

/-- Composing `zpowHom t` followed by `zpowHom s` equals `zpowHom (t * s)`. -/
theorem zpowHom_mul_zpowHom {R G : Type*} [Semiring R] [Group G] (s t : ℤ)
    (A : MonoidAlgebra R G) : zpowHom s (zpowHom t A) = zpowHom (t * s) A := by
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ hx hy => simp [hx, hy] | single _ _ => simp [zpow_mul]

/-- On a commutative group `G`, `zpowHom t` is multiplicative on `MonoidAlgebra R G`. -/
theorem zpowHom_mul {R G : Type*} [Semiring R] [CommGroup G] (t : ℤ)
    (A B : MonoidAlgebra R G) : zpowHom t (A * B) = zpowHom t A * zpowHom t B := by
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [add_mul, hx, hy]
  | single g₁ r₁ =>
    induction B using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hy₁ hy₂ => simp [mul_add, hy₁, hy₂]
    | single g₂ r₂ => simp [single_mul_single, mul_zpow]

/-- `zpowHom t` commutes with `mapDomainRingHom` along any group homomorphism. -/
theorem mapDomainRingHom_zpowHom {R G H : Type*} [Semiring R] [Group G] [Group H]
    (f : G →* H) (t : ℤ) (A : MonoidAlgebra R G) :
    mapDomainRingHom R f (zpowHom t A) = zpowHom t (mapDomainRingHom R f A) := by
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
  | single _ _ => simp [map_zpow]

/-- Action of `zpowHom t` on a subset indicator `D.toGroupRing`. -/
theorem zpowHom_toGroupRing {G : Type*} [Group G] (t : ℤ) (D : Finset G) :
    zpowHom t D.toGroupRing = ∑ g ∈ D, single (g ^ t) (1 : ℤ) := by
  rw [Finset.toGroupRing_def, map_sum]; simp

/-- Coefficient of `g` in `zpowHom 2 D.toGroupRing` counts `a ∈ D` with `a * a = g`. -/
theorem zpowHom_two_toGroupRing_apply {G : Type*} [Group G] [DecidableEq G]
    (D : Finset G) (g : G) :
    (zpowHom 2 D.toGroupRing).coeff g = ∑ a ∈ D, if a * a = g then (1 : ℤ) else 0 := by
  rw [zpowHom_toGroupRing, coeff_sum, Finset.finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [coeff_single, Finsupp.single_apply, zpow_two]

/-- When `g ↦ g ^ t` is injective on `D`, `zpowHom t D.toGroupRing` equals
`(D.image (· ^ t)).toGroupRing`. -/
theorem zpowHom_toGroupRing_of_injOn {G : Type*} [Group G] [DecidableEq G]
    {t : ℤ} {D : Finset G} (hinj : Set.InjOn (fun g : G ↦ g ^ t) (D : Set G)) :
    zpowHom t D.toGroupRing = (D.image (· ^ t)).toGroupRing := by
  rw [zpowHom_toGroupRing, Finset.toGroupRing_def, Finset.sum_image hinj]

/-- Every coefficient of `A ^ 2 - zpowHom 2 A` in `MonoidAlgebra ℤ G` (`CommGroup G`)
is even. -/
theorem dvd_two_coeff_sq_sub_zpowHom_two {G : Type*} [CommGroup G]
    (A : MonoidAlgebra ℤ G) (g : G) : (2 : ℤ) ∣ (A ^ 2 - zpowHom 2 A).coeff g := by
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have hring : (x + y) ^ 2 - zpowHom 2 (x + y) =
        (x ^ 2 - zpowHom 2 x) + (y ^ 2 - zpowHom 2 y) + (2 : ℤ) • (x * y) := by
      rw [map_add, zsmul_eq_mul]; ring
    rw [hring]; simp only [coeff_add, coeff_smul, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact dvd_add (dvd_add hx hy) (dvd_mul_right 2 _)
  | single a b =>
    classical
    have hs : single a b ^ 2 - zpowHom 2 (single a b) = single (a ^ 2) (b ^ 2 - b) := by
      rw [sq, sq, single_mul_single, zpowHom_single, zpow_two, sq, ← single_sub]
    rw [hs, coeff_single, Finsupp.single_apply]; split_ifs
    · rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
    · exact dvd_zero 2

/-- Every coefficient of `A ^ 3 - zpowHom 3 A` in `MonoidAlgebra ℤ G` is divisible by `3`. -/
theorem dvd_three_coeff_pow_three_sub_zpowHom_three {G : Type*} [CommGroup G]
    (A : MonoidAlgebra ℤ G) (g : G) : (3 : ℤ) ∣ (A ^ 3 - zpowHom 3 A).coeff g := by
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have hring : (x + y) ^ 3 - zpowHom 3 (x + y) =
        (x ^ 3 - zpowHom 3 x) + (y ^ 3 - zpowHom 3 y) +
          (3 : ℤ) • (x ^ 2 * y + x * y ^ 2) := by
      rw [map_add, zsmul_eq_mul]; ring
    rw [hring]; simp only [coeff_add, coeff_smul, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact dvd_add (dvd_add hx hy) (dvd_mul_right 3 _)
  | single a b =>
    classical
    have hs : single a b ^ 3 - zpowHom 3 (single a b) = single (a ^ 3) (b ^ 3 - b) := by
      have hp3 : single a b ^ 3 = single (a ^ 3) (b ^ 3) := by simp [pow_three, single_mul_single]
      rw [hp3, zpowHom_single, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
        ← single_sub]
    rw [hs, coeff_single, Finsupp.single_apply]; split_ifs
    · set q := b / 3; set r := b % 3
      have hq : b = 3 * q + r := (Int.mul_ediv_add_emod b 3).symm
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr | hr | hr
      · exact ⟨9 * q ^ 3 - q, by rw [hq, hr]; ring⟩
      · exact ⟨9 * q ^ 3 + 9 * q ^ 2 + 2 * q, by rw [hq, hr]; ring⟩
      · exact ⟨9 * q ^ 3 + 18 * q ^ 2 + 11 * q + 2, by rw [hq, hr]; ring⟩
    · exact dvd_zero 3

/-- Remainder form of the modulo-`3` Frobenius congruence on `MonoidAlgebra ℤ G`. -/
theorem pow_three_sub_zpowHom_three_apply_emod_three {G : Type*} [CommGroup G]
    (A : MonoidAlgebra ℤ G) (g : G) : ((A ^ 3).coeff g - (zpowHom 3 A).coeff g) % 3 = 0 := by
  have hdvd := dvd_three_coeff_pow_three_sub_zpowHom_three A g
  rw [coeff_sub, Finsupp.coe_sub, Pi.sub_apply] at hdvd
  exact Int.emod_eq_zero_of_dvd hdvd

end ZPowHom

end MonoidAlgebra

namespace Finset

section MooreSubgroupAndSplitting

private lemma mapDomainRingHom_single_eq {R M N : Type*} [Semiring R] [Monoid M] [Monoid N]
    (f : M →* N) (a : M) (b : R) :
    MonoidAlgebra.mapDomainRingHom R f (MonoidAlgebra.single a b) =
      MonoidAlgebra.single (f a) b := by
  change MonoidAlgebra.mapDomain f (MonoidAlgebra.single a b) = _
  rw [MonoidAlgebra.mapDomain_single]

private lemma mapDomainRingHom_injective {R M N : Type*} [Semiring R] [Monoid M] [Monoid N]
    {f : M →* N} (hf : Function.Injective f) :
    Function.Injective (MonoidAlgebra.mapDomainRingHom R f) :=
  MonoidAlgebra.mapDomain_injective hf

/-- For every natural number `n`, the integer `n ^ 2 + n + 1` is odd. -/
theorem odd_sq_add_self_add_one (n : ℕ) : Odd (n ^ 2 + n + 1) := by
  rcases Nat.even_mul_succ_self n with ⟨k, hk⟩
  have h : n ^ 2 + n + 1 = n * (n + 1) + 1 := by ring
  exact ⟨k, by omega⟩

/-- An inverse-closed subset `T` (`1 ∈ T`, `#T = 2n + 1`) in a finite commutative group `G` of
order `2(n^2 + n + 1)` with involution `f` (`orderOf f = 2`) is an *excess-one radius-`2` Moore
Cayley set* if `T^2 = 2(G - f) - T^{(2)} + 2n · 1` in `MonoidAlgebra ℤ G`. -/
def IsRadiusTwoExcessOneMooreSet {G : Type*} [CommGroup G] [Fintype G]
    (n : ℕ) (f : G) (T : Finset G) : Prop :=
  Fintype.card G = 2 * (n ^ 2 + n + 1) ∧ orderOf f = 2 ∧ (1 : G) ∈ T ∧
    T.IsInvClosed ∧ #T = 2 * n + 1 ∧
    T.toGroupRing ^ 2 =
      2 • ((Finset.univ : Finset G).toGroupRing - MonoidAlgebra.single f 1) -
        MonoidAlgebra.zpowHom 2 T.toGroupRing + (2 * n : ℕ) • (1 : MonoidAlgebra ℤ G)

/-- Definitional expansion of `Finset.IsRadiusTwoExcessOneMooreSet`. -/
theorem isRadiusTwoExcessOneMooreSet_def {G : Type*} [CommGroup G] [Fintype G]
    (n : ℕ) (f : G) (T : Finset G) :
    T.IsRadiusTwoExcessOneMooreSet n f =
      (Fintype.card G = 2 * (n ^ 2 + n + 1) ∧ orderOf f = 2 ∧ (1 : G) ∈ T ∧
        T.IsInvClosed ∧ #T = 2 * n + 1 ∧
        T.toGroupRing ^ 2 =
          2 • ((Finset.univ : Finset G).toGroupRing - MonoidAlgebra.single f 1) -
            MonoidAlgebra.zpowHom 2 T.toGroupRing +
            (2 * n : ℕ) • (1 : MonoidAlgebra ℤ G)) := by rfl

@[simp, grind =]
theorem isRadiusTwoExcessOneMooreSet_iff {G : Type*} [CommGroup G] [Fintype G]
    {n : ℕ} {f : G} {T : Finset G} :
    T.IsRadiusTwoExcessOneMooreSet n f ↔
      Fintype.card G = 2 * (n ^ 2 + n + 1) ∧ orderOf f = 2 ∧ (1 : G) ∈ T ∧
        T.IsInvClosed ∧ #T = 2 * n + 1 ∧
        T.toGroupRing ^ 2 =
          2 • ((Finset.univ : Finset G).toGroupRing - MonoidAlgebra.single f 1) -
            MonoidAlgebra.zpowHom 2 T.toGroupRing +
            (2 * n : ℕ) • (1 : MonoidAlgebra ℤ G) := by rfl

/-- Ambient group cardinality projection from `Finset.IsRadiusTwoExcessOneMooreSet`. -/
theorem IsRadiusTwoExcessOneMooreSet.card_group {G : Type*} [CommGroup G] [Fintype G]
    {n : ℕ} {f : G} {T : Finset G} (h : T.IsRadiusTwoExcessOneMooreSet n f) :
    Fintype.card G = 2 * (n ^ 2 + n + 1) := h.1

/-- Involution order projection from `Finset.IsRadiusTwoExcessOneMooreSet`. -/
theorem IsRadiusTwoExcessOneMooreSet.orderOf_eq_two {G : Type*} [CommGroup G] [Fintype G]
    {n : ℕ} {f : G} {T : Finset G} (h : T.IsRadiusTwoExcessOneMooreSet n f) :
    orderOf f = 2 := h.2.1

/-- Identity membership projection from `Finset.IsRadiusTwoExcessOneMooreSet`. -/
theorem IsRadiusTwoExcessOneMooreSet.one_mem {G : Type*} [CommGroup G] [Fintype G]
    {n : ℕ} {f : G} {T : Finset G} (h : T.IsRadiusTwoExcessOneMooreSet n f) :
    (1 : G) ∈ T := h.2.2.1

/-- Inverse closure projection from `Finset.IsRadiusTwoExcessOneMooreSet`. -/
theorem IsRadiusTwoExcessOneMooreSet.isInvClosed {G : Type*} [CommGroup G] [Fintype G]
    {n : ℕ} {f : G} {T : Finset G} (h : T.IsRadiusTwoExcessOneMooreSet n f) :
    T.IsInvClosed := h.2.2.2.1

/-- Set cardinality projection from `Finset.IsRadiusTwoExcessOneMooreSet`. -/
theorem IsRadiusTwoExcessOneMooreSet.card {G : Type*} [CommGroup G] [Fintype G]
    {n : ℕ} {f : G} {T : Finset G} (h : T.IsRadiusTwoExcessOneMooreSet n f) :
    #T = 2 * n + 1 := h.2.2.2.2.1

/-- Group-ring identity projection from `Finset.IsRadiusTwoExcessOneMooreSet`. -/
theorem IsRadiusTwoExcessOneMooreSet.toGroupRing_sq_eq {G : Type*} [CommGroup G] [Fintype G]
    {n : ℕ} {f : G} {T : Finset G} (h : T.IsRadiusTwoExcessOneMooreSet n f) :
    T.toGroupRing ^ 2 =
      2 • ((Finset.univ : Finset G).toGroupRing - MonoidAlgebra.single f 1) -
        MonoidAlgebra.zpowHom 2 T.toGroupRing + (2 * n : ℕ) • (1 : MonoidAlgebra ℤ G) :=
  h.2.2.2.2.2

private lemma map_univ_mulEquiv {G₁ G₂ : Type*} [CommGroup G₁] [Fintype G₁]
    [CommGroup G₂] [Fintype G₂] (e : G₁ ≃* G₂) :
    (Finset.univ : Finset G₁).map e.toEmbedding = Finset.univ := by
  ext x; simp only [mem_map, mem_univ, true_and, iff_true]; exact ⟨e.symm x, e.apply_symm_apply x⟩

/-- Isomorphism invariance of `Finset.IsRadiusTwoExcessOneMooreSet`. -/
theorem isRadiusTwoExcessOneMooreSet_map_iff {G₁ G₂ : Type*} [CommGroup G₁] [Fintype G₁]
    [CommGroup G₂] [Fintype G₂] (e : G₁ ≃* G₂) {n : ℕ} {f : G₁} {T : Finset G₁} :
    (T.map e.toEmbedding).IsRadiusTwoExcessOneMooreSet n (e f) ↔
      T.IsRadiusTwoExcessOneMooreSet n f := by
  have hring :
      (T.map e.toEmbedding).toGroupRing ^ 2 =
        2 • ((Finset.univ : Finset G₂).toGroupRing - MonoidAlgebra.single (e f) 1) -
          MonoidAlgebra.zpowHom 2 (T.map e.toEmbedding).toGroupRing +
          (2 * n : ℕ) • (1 : MonoidAlgebra ℤ G₂) ↔
      T.toGroupRing ^ 2 =
        2 • ((Finset.univ : Finset G₁).toGroupRing - MonoidAlgebra.single f 1) -
          MonoidAlgebra.zpowHom 2 T.toGroupRing + (2 * n : ℕ) • (1 : MonoidAlgebra ℤ G₁) := by
    rw [← (mapDomainRingHom_injective (R := ℤ) (f := e.toMonoidHom) e.injective).eq_iff]
    simp only [map_add, map_sub, map_pow, map_nsmul, map_one,
      mapDomainRingHom_mulEquiv_toGroupRing, map_univ_mulEquiv,
      MonoidAlgebra.mapDomainRingHom_zpowHom, mapDomainRingHom_single_eq,
      MulEquiv.coe_toMonoidHom]
  have hmem : (1 : G₂) ∈ T.map e.toEmbedding ↔ (1 : G₁) ∈ T := by
    rw [← map_one e, mem_map_equiv]; simp
  rw [isRadiusTwoExcessOneMooreSet_iff, isRadiusTwoExcessOneMooreSet_iff,
    Fintype.card_congr e.toEquiv, MulEquiv.orderOf_eq e f, hmem,
    MulEquiv.isInvClosed_map_iff, card_map, hring]

/-- The subgroup `{g^2 : g ∈ G}` of squares in `G` (unique odd-order subgroup of size
`n^2 + n + 1` when `|G| = 2(n^2 + n + 1)`). -/
def mooreOddSubgroup (G : Type*) [CommGroup G] : Subgroup G := (powMonoidHom 2 : G →* G).range

/-- Definitional expansion of `Finset.mooreOddSubgroup`. -/
theorem mooreOddSubgroup_def (G : Type*) [CommGroup G] :
    mooreOddSubgroup G = (powMonoidHom 2 : G →* G).range := by rfl

@[simp, grind =]
theorem mem_mooreOddSubgroup_iff {G : Type*} [CommGroup G] {g : G} :
    g ∈ mooreOddSubgroup G ↔ ∃ x : G, x ^ 2 = g := by rw [mooreOddSubgroup_def]; rfl

instance decidablePredMemMooreOddSubgroup {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] :
    DecidablePred (· ∈ mooreOddSubgroup G) :=
  fun g ↦ decidable_of_iff (∃ x : G, x ^ 2 = g) mem_mooreOddSubgroup_iff.symm

/-- In a commutative group of order `2(n^2 + n + 1)`, `g ∈ mooreOddSubgroup G` iff
`g ^ (n^2 + n + 1) = 1`. -/
theorem mem_mooreOddSubgroup_iff_pow_eq_one {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hG : Fintype.card G = 2 * (n ^ 2 + n + 1)) (g : G) :
    g ∈ mooreOddSubgroup G ↔ g ^ (n ^ 2 + n + 1) = 1 := by
  constructor
  · rintro ⟨x, rfl⟩; change (x ^ 2) ^ (n ^ 2 + n + 1) = 1
    rw [← pow_mul, ← hG, pow_card_eq_one]
  · intro hgm; rcases odd_sq_add_self_add_one n with ⟨k, hk⟩; refine ⟨(g ^ k)⁻¹, ?_⟩
    have h1 : (g ^ k) ^ 2 * g = 1 := by rw [← pow_mul, mul_comm k 2, ← pow_succ, ← hk, hgm]
    calc ((g ^ k)⁻¹) ^ 2 = ((g ^ k)⁻¹) ^ 2 * ((g ^ k) ^ 2 * g) := by rw [h1, mul_one]
      _ = ((g ^ k)⁻¹ * g ^ k) ^ 2 * g := by rw [← mul_assoc, ← mul_pow]
      _ = g := by simp

private def twoTorsionSubgroup (G : Type*) [CommGroup G] : Subgroup G :=
  (powMonoidHom 2 : G →* G).ker

private lemma pow_odd_eq_self_of_sq_eq_one {G : Type*} [Group G] {x : G} (hx : x ^ 2 = 1)
    {m : ℕ} (hm : Odd m) : x ^ m = x := by
  rcases hm with ⟨k, rfl⟩; rw [pow_add, pow_one, pow_mul, hx, one_pow, one_mul]

private noncomputable def mooreInternalSplitEquiv {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hG : Fintype.card G = 2 * (n ^ 2 + n + 1)) :
    mooreOddSubgroup G × twoTorsionSubgroup G ≃* G where
  toFun p := (p.1 : G) * (p.2 : G)
  invFun g :=
    (⟨g * (g ^ (n ^ 2 + n + 1))⁻¹, by
        rw [mem_mooreOddSubgroup_iff_pow_eq_one hG, mul_pow, inv_pow]
        have hx2 : (g ^ (n ^ 2 + n + 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm _ 2, ← hG, pow_card_eq_one]
        rw [pow_odd_eq_self_of_sq_eq_one hx2 (odd_sq_add_self_add_one n), mul_inv_cancel]⟩,
      ⟨g ^ (n ^ 2 + n + 1), by
        change (g ^ (n ^ 2 + n + 1)) ^ 2 = 1
        rw [← pow_mul, mul_comm _ 2, ← hG, pow_card_eq_one]⟩)
  left_inv := by
    rintro ⟨⟨h, hh⟩, ⟨x, hx⟩⟩
    have hhm : h ^ (n ^ 2 + n + 1) = 1 := (mem_mooreOddSubgroup_iff_pow_eq_one hG h).mp hh
    have hxm : x ^ (n ^ 2 + n + 1) = x :=
      pow_odd_eq_self_of_sq_eq_one hx (odd_sq_add_self_add_one n)
    ext <;> simp [mul_pow, hhm, hxm]
  right_inv g := by dsimp only; exact inv_mul_cancel_right g _
  map_mul' _ _ := mul_mul_mul_comm _ _ _ _

private lemma card_twoTorsionSubgroup {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hG : Fintype.card G = 2 * (n ^ 2 + n + 1)) : Nat.card (twoTorsionSubgroup G) = 2 := by
  classical
  let _ : Fintype (twoTorsionSubgroup G) := Fintype.ofFinite _
  let _ : Fintype (mooreOddSubgroup G) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨f₀, hf₀⟩ := exists_prime_orderOf_dvd_card 2 ⟨n ^ 2 + n + 1, hG⟩
  have hf₀_sq : f₀ ^ 2 = 1 := by rw [← hf₀, pow_orderOf_eq_one]
  have hf₀_ne : f₀ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hf₀; omega
  have hge2 : 2 ≤ Fintype.card (twoTorsionSubgroup G) := by
    have := (Fintype.one_lt_card_iff (α := twoTorsionSubgroup G)).mpr
      ⟨1, ⟨f₀, hf₀_sq⟩, fun h ↦ hf₀_ne (Subtype.ext_iff.mp h).symm⟩
    omega
  have hprod : Fintype.card (mooreOddSubgroup G) * Fintype.card (twoTorsionSubgroup G) =
      2 * (n ^ 2 + n + 1) := by
    rw [← Fintype.card_prod, Fintype.card_congr (mooreInternalSplitEquiv hG).toEquiv, hG]
  have hcop : Nat.Coprime (Fintype.card (twoTorsionSubgroup G)) (n ^ 2 + n + 1) := by
    refine Nat.coprime_of_dvd' fun p hp hd1 hd2 ↦ ?_
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hd1
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp
      (hx ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext x.2)) |>.resolve_left hp.ne_one
    rcases odd_sq_add_self_add_one n with ⟨k, hk⟩; rw [hp2, hk] at hd2; omega
  have hle2 : Fintype.card (twoTorsionSubgroup G) ≤ 2 :=
    Nat.le_of_dvd (by omega)
      (hcop.dvd_of_dvd_mul_right ⟨Fintype.card (mooreOddSubgroup G), by linarith⟩)
  omega

/-- Cardinality `Nat.card (mooreOddSubgroup G) = n^2 + n + 1` in a commutative group of order
`2(n^2 + n + 1)`. -/
theorem natCard_mooreOddSubgroup {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hG : Fintype.card G = 2 * (n ^ 2 + n + 1)) :
    Nat.card (mooreOddSubgroup G) = n ^ 2 + n + 1 := by
  let _ : Fintype (mooreOddSubgroup G) := Fintype.ofFinite _
  let _ : Fintype (twoTorsionSubgroup G) := Fintype.ofFinite _
  have hprod : Fintype.card (mooreOddSubgroup G) * Fintype.card (twoTorsionSubgroup G) =
      2 * (n ^ 2 + n + 1) := by
    rw [← Fintype.card_prod, Fintype.card_congr (mooreInternalSplitEquiv hG).toEquiv, hG]
  have hc2 : Fintype.card (twoTorsionSubgroup G) = 2 := by
    rw [← Nat.card_eq_fintype_card, card_twoTorsionSubgroup hG]
  rw [hc2] at hprod; rw [Nat.card_eq_fintype_card]; omega

/-- `Fintype.card` form of `natCard_mooreOddSubgroup`. -/
theorem card_mooreOddSubgroup {G : Type*} [CommGroup G] [Fintype G]
    [DecidablePred (· ∈ mooreOddSubgroup G)] {n : ℕ}
    (hG : Fintype.card G = 2 * (n ^ 2 + n + 1)) :
    Fintype.card (mooreOddSubgroup G) = n ^ 2 + n + 1 := by
  rw [← Nat.card_eq_fintype_card, natCard_mooreOddSubgroup hG]

/-- Every finite commutative group of order `2(n^2 + n + 1)` has a unique element of order `2`. -/
theorem existsUnique_orderOf_eq_two_of_card_eq {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hG : Fintype.card G = 2 * (n ^ 2 + n + 1)) : ∃! f : G, orderOf f = 2 := by
  classical
  let _ : Fintype (twoTorsionSubgroup G) := Fintype.ofFinite _
  have hc2 : Fintype.card (twoTorsionSubgroup G) = 2 := by
    rw [← Nat.card_eq_fintype_card, card_twoTorsionSubgroup hG]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨f₀, hf₀⟩ := exists_prime_orderOf_dvd_card 2 ⟨n ^ 2 + n + 1, hG⟩
  refine ⟨f₀, hf₀, fun f hf ↦ ?_⟩; by_contra hne
  have hf₀_sq : f₀ ^ 2 = 1 := by rw [← hf₀, pow_orderOf_eq_one]
  have hf_sq : f ^ 2 = 1 := by rw [← hf, pow_orderOf_eq_one]
  have h1 : (⟨f₀, hf₀_sq⟩ : twoTorsionSubgroup G) ≠ 1 := fun h ↦ by
    have : f₀ = 1 := Subtype.ext_iff.mp h; rw [this, orderOf_one] at hf₀; omega
  have h2 : (⟨f, hf_sq⟩ : twoTorsionSubgroup G) ≠ 1 := fun h ↦ by
    have : f = 1 := Subtype.ext_iff.mp h; rw [this, orderOf_one] at hf; omega
  let s : Finset (twoTorsionSubgroup G) := {1, ⟨f₀, hf₀_sq⟩, ⟨f, hf_sq⟩}
  have hs : #s = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · rw [mem_singleton]; exact fun h ↦ hne (Subtype.ext_iff.mp h).symm
    · rw [mem_insert, mem_singleton]; push Not; exact ⟨h1.symm, h2.symm⟩
  have := card_le_univ s; omega

/-- `mooreOddSubgroup G` is the unique subgroup of `G` of cardinality `n^2 + n + 1`. -/
theorem eq_mooreOddSubgroup_of_card_eq {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hG : Fintype.card G = 2 * (n ^ 2 + n + 1)) (K : Subgroup G)
    (hK : Nat.card K = n ^ 2 + n + 1) : K = mooreOddSubgroup G := by
  let _ : Fintype K := Fintype.ofFinite _
  refine Subgroup.eq_of_le_of_card_ge (fun x hx ↦ ?_) (by rw [hK, natCard_mooreOddSubgroup hG])
  rw [mem_mooreOddSubgroup_iff_pow_eq_one hG]
  have hxpow : (⟨x, hx⟩ : K) ^ Fintype.card K = 1 := pow_card_eq_one
  rw [← Nat.card_eq_fintype_card, hK] at hxpow; exact congrArg Subtype.val hxpow

/-- The unique involution of `G` does not belong to `mooreOddSubgroup G`. -/
theorem notMem_mooreOddSubgroup_of_orderOf_eq_two {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hG : Fintype.card G = 2 * (n ^ 2 + n + 1)) {f : G} (hf : orderOf f = 2) :
    f ∉ mooreOddSubgroup G := by
  intro hmem
  have hfm : f ^ (n ^ 2 + n + 1) = 1 := (mem_mooreOddSubgroup_iff_pow_eq_one hG f).mp hmem
  have hf2 : f ^ 2 = 1 := by rw [← hf, pow_orderOf_eq_one]
  have hf1 : f = 1 := by
    rw [← pow_odd_eq_self_of_sq_eq_one hf2 (odd_sq_add_self_add_one n), hfm]
  rw [hf1, orderOf_one] at hf; omega

private lemma multiplicative_zmod_two_eq (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = Multiplicative.ofAdd 1 := by
  have hlt := ZMod.val_lt (Multiplicative.toAdd z)
  rcases (by omega : (Multiplicative.toAdd z).val = 0 ∨ (Multiplicative.toAdd z).val = 1) with
    h0 | h1
  · left; apply Multiplicative.toAdd.injective
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd z), h0]; rfl
  · right; apply Multiplicative.toAdd.injective
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd z), h1]; rfl

private lemma zmod2_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide

private lemma zmod2_mul_self :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide

private noncomputable def zmodTwoTorsionEquiv {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hG : Fintype.card G = 2 * (n ^ 2 + n + 1)) {f : G} (hf : orderOf f = 2) :
    Multiplicative (ZMod 2) ≃* twoTorsionSubgroup G where
  toFun z := ⟨if z = 1 then 1 else f, by
    change (if z = 1 then (1 : G) else f) ^ 2 = 1
    by_cases hz : z = 1 <;> simp [hz, ← hf, pow_orderOf_eq_one]⟩
  invFun k := by classical exact if (k : G) = 1 then 1 else Multiplicative.ofAdd 1
  left_inv z := by
    classical
    have hf_ne1 : f ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hf; omega
    rcases multiplicative_zmod_two_eq z with rfl | rfl
    · simp
    · simp [hf_ne1]
  right_inv k := by
    classical
    by_cases hk : (k : G) = 1
    · ext; simp [hk]
    · have hk_ord : orderOf (k : G) = 2 := by
        have hdvd := orderOf_dvd_of_pow_eq_one k.2
        have hne1 : orderOf (k : G) ≠ 1 := mt orderOf_eq_one_iff.mp hk
        have hpos := orderOf_pos (k : G); have hle := Nat.le_of_dvd (by omega) hdvd; omega
      obtain ⟨_, _, huniq⟩ := existsUnique_orderOf_eq_two_of_card_eq hG
      have hkf : (k : G) = f := (huniq (k : G) hk_ord).trans (huniq f hf).symm
      ext; simp [hkf, hkf ▸ hk]
  map_mul' z₁ z₂ := by
    have hf_sq : f * f = 1 := by rw [← sq, ← hf, pow_orderOf_eq_one]
    ext
    rcases multiplicative_zmod_two_eq z₁ with rfl | rfl <;>
      rcases multiplicative_zmod_two_eq z₂ with rfl | rfl <;> simp [zmod2_mul_self, hf_sq]

/-- Canonical multiplicative isomorphism `mooreOddSubgroup G × Multiplicative (ZMod 2) ≃* G`
sending `(h, 1)` to `h` and `(h, ofAdd 1)` to `h * f`. -/
noncomputable def mooreOddSubgroupProdEquiv {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hG : Fintype.card G = 2 * (n ^ 2 + n + 1)) {f : G} (hf : orderOf f = 2) :
    mooreOddSubgroup G × Multiplicative (ZMod 2) ≃* G :=
  (MulEquiv.prodCongr (MulEquiv.refl (mooreOddSubgroup G))
    (zmodTwoTorsionEquiv hG hf)).trans (mooreInternalSplitEquiv hG)

@[simp, grind =]
theorem mooreOddSubgroupProdEquiv_apply {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (hG : Fintype.card G = 2 * (n ^ 2 + n + 1)) {f : G} (hf : orderOf f = 2)
    (h : mooreOddSubgroup G) (z : Multiplicative (ZMod 2)) :
    mooreOddSubgroupProdEquiv hG hf (h, z) = (h : G) * if z = 1 then 1 else f := by rfl

/-- Subgroup-split formulation of an excess-one radius-`2` Moore Cayley set on `H` of size
`n^2 + n + 1`: inverse-closed `T₀, T₁ ⊆ H` (`1 ∈ T₀`, `#T₀ + #T₁ = 2n + 1`, `T₀ · T₁ = H - 1`,
`T₀^2 + T₁^2 = 2H - T₀^{(2)} - T₁^{(2)} + 2n · 1`). -/
def IsExcessOneMoorePair {H : Type*} [CommGroup H] [Fintype H]
    (n : ℕ) (T₀ T₁ : Finset H) : Prop :=
  Fintype.card H = n ^ 2 + n + 1 ∧ (1 : H) ∈ T₀ ∧ T₀.IsInvClosed ∧ T₁.IsInvClosed ∧
    #T₀ + #T₁ = 2 * n + 1 ∧
    T₀.toGroupRing * T₁.toGroupRing = (Finset.univ : Finset H).toGroupRing - 1 ∧
    T₀.toGroupRing ^ 2 + T₁.toGroupRing ^ 2 =
      2 • (Finset.univ : Finset H).toGroupRing - MonoidAlgebra.zpowHom 2 T₀.toGroupRing -
        MonoidAlgebra.zpowHom 2 T₁.toGroupRing + (2 * n : ℕ) • (1 : MonoidAlgebra ℤ H)

/-- Definitional expansion of `Finset.IsExcessOneMoorePair`. -/
theorem isExcessOneMoorePair_def {H : Type*} [CommGroup H] [Fintype H]
    (n : ℕ) (T₀ T₁ : Finset H) :
    IsExcessOneMoorePair n T₀ T₁ =
      (Fintype.card H = n ^ 2 + n + 1 ∧ (1 : H) ∈ T₀ ∧ T₀.IsInvClosed ∧ T₁.IsInvClosed ∧
        #T₀ + #T₁ = 2 * n + 1 ∧
        T₀.toGroupRing * T₁.toGroupRing = (Finset.univ : Finset H).toGroupRing - 1 ∧
        T₀.toGroupRing ^ 2 + T₁.toGroupRing ^ 2 =
          2 • (Finset.univ : Finset H).toGroupRing - MonoidAlgebra.zpowHom 2 T₀.toGroupRing -
            MonoidAlgebra.zpowHom 2 T₁.toGroupRing +
            (2 * n : ℕ) • (1 : MonoidAlgebra ℤ H)) := by rfl

@[simp, grind =]
theorem isExcessOneMoorePair_iff {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} :
    IsExcessOneMoorePair n T₀ T₁ ↔
      Fintype.card H = n ^ 2 + n + 1 ∧ (1 : H) ∈ T₀ ∧ T₀.IsInvClosed ∧ T₁.IsInvClosed ∧
        #T₀ + #T₁ = 2 * n + 1 ∧
        T₀.toGroupRing * T₁.toGroupRing = (Finset.univ : Finset H).toGroupRing - 1 ∧
        T₀.toGroupRing ^ 2 + T₁.toGroupRing ^ 2 =
          2 • (Finset.univ : Finset H).toGroupRing - MonoidAlgebra.zpowHom 2 T₀.toGroupRing -
            MonoidAlgebra.zpowHom 2 T₁.toGroupRing +
            (2 * n : ℕ) • (1 : MonoidAlgebra ℤ H) := by rfl

/-- Ambient group cardinality projection from `Finset.IsExcessOneMoorePair`. -/
theorem IsExcessOneMoorePair.card_group {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) :
    Fintype.card H = n ^ 2 + n + 1 := h.1

/-- Left identity membership projection from `Finset.IsExcessOneMoorePair`. -/
theorem IsExcessOneMoorePair.one_mem_left {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) : (1 : H) ∈ T₀ := h.2.1

/-- Left inverse-closure projection from `Finset.IsExcessOneMoorePair`. -/
theorem IsExcessOneMoorePair.isInvClosed_left {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) : T₀.IsInvClosed := h.2.2.1

/-- Right inverse-closure projection from `Finset.IsExcessOneMoorePair`. -/
theorem IsExcessOneMoorePair.isInvClosed_right {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) : T₁.IsInvClosed := h.2.2.2.1

/-- Sum of cardinalities projection from `Finset.IsExcessOneMoorePair`. -/
theorem IsExcessOneMoorePair.card_add_card {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) : #T₀ + #T₁ = 2 * n + 1 :=
  h.2.2.2.2.1

/-- Near-factorization equation projection from `Finset.IsExcessOneMoorePair`. -/
theorem IsExcessOneMoorePair.toGroupRing_mul_eq {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) :
    T₀.toGroupRing * T₁.toGroupRing = (Finset.univ : Finset H).toGroupRing - 1 := h.2.2.2.2.2.1

/-- Quadratic group-ring identity projection from `Finset.IsExcessOneMoorePair`. -/
theorem IsExcessOneMoorePair.toGroupRing_sq_add_sq_eq {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) :
    T₀.toGroupRing ^ 2 + T₁.toGroupRing ^ 2 =
      2 • (Finset.univ : Finset H).toGroupRing - MonoidAlgebra.zpowHom 2 T₀.toGroupRing -
        MonoidAlgebra.zpowHom 2 T₁.toGroupRing +
        (2 * n : ℕ) • (1 : MonoidAlgebra ℤ H) := h.2.2.2.2.2.2

/-- Isomorphism invariance of `Finset.IsExcessOneMoorePair`. -/
theorem isExcessOneMoorePair_map_iff {H₁ H₂ : Type*} [CommGroup H₁] [Fintype H₁]
    [CommGroup H₂] [Fintype H₂] (e : H₁ ≃* H₂) {n : ℕ} {T₀ T₁ : Finset H₁} :
    IsExcessOneMoorePair n (T₀.map e.toEmbedding) (T₁.map e.toEmbedding) ↔
      IsExcessOneMoorePair n T₀ T₁ := by
  have hinj := mapDomainRingHom_injective (R := ℤ) (f := e.toMonoidHom) e.injective
  have hmul :
      (T₀.map e.toEmbedding).toGroupRing * (T₁.map e.toEmbedding).toGroupRing =
        (Finset.univ : Finset H₂).toGroupRing - 1 ↔
      T₀.toGroupRing * T₁.toGroupRing = (Finset.univ : Finset H₁).toGroupRing - 1 := by
    rw [← hinj.eq_iff]; simp only [map_mul, map_sub, map_one,
      mapDomainRingHom_mulEquiv_toGroupRing, map_univ_mulEquiv]
  have hsq :
      (T₀.map e.toEmbedding).toGroupRing ^ 2 + (T₁.map e.toEmbedding).toGroupRing ^ 2 =
        2 • (Finset.univ : Finset H₂).toGroupRing -
          MonoidAlgebra.zpowHom 2 (T₀.map e.toEmbedding).toGroupRing -
          MonoidAlgebra.zpowHom 2 (T₁.map e.toEmbedding).toGroupRing +
          (2 * n : ℕ) • (1 : MonoidAlgebra ℤ H₂) ↔
      T₀.toGroupRing ^ 2 + T₁.toGroupRing ^ 2 =
        2 • (Finset.univ : Finset H₁).toGroupRing - MonoidAlgebra.zpowHom 2 T₀.toGroupRing -
          MonoidAlgebra.zpowHom 2 T₁.toGroupRing + (2 * n : ℕ) • (1 : MonoidAlgebra ℤ H₁) := by
    rw [← hinj.eq_iff]; simp only [map_add, map_sub, map_pow, map_nsmul, map_one,
      mapDomainRingHom_mulEquiv_toGroupRing, map_univ_mulEquiv,
      MonoidAlgebra.mapDomainRingHom_zpowHom]
  have hmem : (1 : H₂) ∈ T₀.map e.toEmbedding ↔ (1 : H₁) ∈ T₀ := by
    rw [← map_one e, mem_map_equiv]; simp
  rw [isExcessOneMoorePair_iff, isExcessOneMoorePair_iff, Fintype.card_congr e.toEquiv,
    hmem, MulEquiv.isInvClosed_map_iff, MulEquiv.isInvClosed_map_iff, card_map, card_map,
    hmul, hsq]

/-- In any excess-one Moore pair `(T₀, T₁)`, the subsets `T₀` and `T₁` are disjoint. -/
theorem IsExcessOneMoorePair.disjoint {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) : Disjoint T₀ T₁ := by
  classical
  rw [disjoint_left]; intro x hx0 hx1
  have hpos : 0 < #((T₀ ×ˢ T₁).filter fun p ↦ p.1 * p.2 = 1) :=
    card_pos.mpr ⟨(x, x⁻¹),
      mem_filter.mpr ⟨mem_product.mpr ⟨hx0, h.isInvClosed_right hx1⟩, mul_inv_cancel x⟩⟩
  have hcoeff := congrArg (fun A ↦ A.coeff (1 : H)) h.toGroupRing_mul_eq
  rw [toGroupRing_mul_apply, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    toGroupRing_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at hcoeff
  simp only [mem_univ, ↓reduceIte, sub_self] at hcoeff; omega

/-- In any excess-one Moore pair `(T₀, T₁)`, the identity element does not lie in `T₁`. -/
theorem IsExcessOneMoorePair.one_notMem_right {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) : (1 : H) ∉ T₁ :=
  disjoint_left.mp h.disjoint h.one_mem_left

/-- Combined group-ring identity `(T₀ ∪ T₁)^2 + (T₀ ∪ T₁)^{(2)} = 4H + (2n - 2) · 1`. -/
theorem IsExcessOneMoorePair.union_toGroupRing_sq_add_zpowHom_two
    {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) :
    (T₀ ∪ T₁).toGroupRing ^ 2 + MonoidAlgebra.zpowHom 2 (T₀ ∪ T₁).toGroupRing =
      4 • (Finset.univ : Finset H).toGroupRing +
        (2 * (n : ℤ) - 2) • (1 : MonoidAlgebra ℤ H) := by
  rw [toGroupRing_union_disjoint h.disjoint, map_add]
  have hsq' : T₀.toGroupRing ^ 2 + T₁.toGroupRing ^ 2 + MonoidAlgebra.zpowHom 2 T₀.toGroupRing +
      MonoidAlgebra.zpowHom 2 T₁.toGroupRing =
      2 • (Finset.univ : Finset H).toGroupRing + (2 * n : ℕ) • (1 : MonoidAlgebra ℤ H) := by
    rw [h.toGroupRing_sq_add_sq_eq]; abel
  have hring : (T₀.toGroupRing + T₁.toGroupRing) ^ 2 +
      (MonoidAlgebra.zpowHom 2 T₀.toGroupRing + MonoidAlgebra.zpowHom 2 T₁.toGroupRing) =
      (T₀.toGroupRing ^ 2 + T₁.toGroupRing ^ 2 + MonoidAlgebra.zpowHom 2 T₀.toGroupRing +
        MonoidAlgebra.zpowHom 2 T₁.toGroupRing) + 2 • (T₀.toGroupRing * T₁.toGroupRing) := by
    rw [nsmul_eq_mul]; ring
  rw [hring, h.toGroupRing_mul_eq, hsq']
  simp only [nsmul_eq_mul, zsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; ring

private noncomputable def augRingHom (G : Type*) [Monoid G] : MonoidAlgebra ℤ G →+* ℤ where
  toFun A := A.coeff.sum fun _ c ↦ c
  map_one' := by simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  map_zero' := by simp
  map_add' _ _ := by
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  map_mul' x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx₁ hx₂ =>
      rw [add_mul, MonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hx₁, hx₂,
        MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), add_mul]
    | single g₁ r₁ =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hy₁ hy₂ =>
        rw [mul_add, MonoidAlgebra.coeff_add,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hy₁, hy₂,
          MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          mul_add]
      | single g₂ r₂ => simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]

/-- Product of block cardinalities `#T₀ * #T₁ = n * (n + 1)` in any excess-one Moore pair. -/
theorem IsExcessOneMoorePair.card_mul_card {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) : #T₀ * #T₁ = n * (n + 1) := by
  have haug := congrArg (augRingHom H) h.toGroupRing_mul_eq
  rw [map_mul, map_sub, map_one] at haug
  have h0 : augRingHom H T₀.toGroupRing = (#T₀ : ℤ) := sum_toGroupRing T₀
  have h1 : augRingHom H T₁.toGroupRing = (#T₁ : ℤ) := sum_toGroupRing T₁
  have hu : augRingHom H (Finset.univ : Finset H).toGroupRing = (Fintype.card H : ℤ) := by
    change (Finset.univ : Finset H).toGroupRing.coeff.sum (fun _ c ↦ c) = _
    rw [sum_toGroupRing, card_univ]
  rw [h0, h1, hu, h.card_group] at haug
  exact Nat.cast_injective (R := ℤ) (by push_cast at haug ⊢; linear_combination haug)

/-- In any excess-one Moore pair, `#T₁` is even. -/
theorem IsExcessOneMoorePair.even_card_right {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) : Even #T₁ := by
  classical
  have hdvd := MonoidAlgebra.dvd_two_coeff_sq_sub_zpowHom_two T₁.toGroupRing (1 : H)
  rw [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, sq, toGroupRing_mul_apply] at hdvd
  have hsq1 : #((T₁ ×ˢ T₁).filter fun p ↦ p.1 * p.2 = 1) = #T₁ := by
    refine card_bij (fun p _ ↦ p.1) (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1) ?_ ?_
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : a₁ = a₂)
      exact Prod.ext rfl ((eq_inv_of_mul_eq_one_right (mem_filter.mp hp₁).2).trans
        (eq_inv_of_mul_eq_one_right (mem_filter.mp hp₂).2).symm)
    · intro a ha
      exact ⟨(a, a⁻¹),
        mem_filter.mpr ⟨mem_product.mpr ⟨ha, h.isInvClosed_right ha⟩, mul_inv_cancel a⟩, rfl⟩
  have hzpow0 : (MonoidAlgebra.zpowHom 2 T₁.toGroupRing).coeff 1 = 0 := by
    rw [MonoidAlgebra.zpowHom_toGroupRing, MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
    refine sum_eq_zero fun x hx ↦ ?_
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]; intro hx2
    have hpow2 : x ^ 2 = 1 := by simpa [zpow_two] using hx2
    have hpowm : x ^ (n ^ 2 + n + 1) = 1 := by rw [← h.card_group, pow_card_eq_one]
    have hx1 : x = 1 := by
      rw [← pow_odd_eq_self_of_sq_eq_one hpow2 (odd_sq_add_self_add_one n), hpowm]
    exact False.elim (h.one_notMem_right (hx1 ▸ hx))
  rw [hsq1, hzpow0, sub_zero] at hdvd; rcases hdvd with ⟨k, hk⟩; exact ⟨k.toNat, by omega⟩

private lemma pair_card_or {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) :
    (#T₀ : ℤ) = n ∨ (#T₀ : ℤ) = n + 1 := by
  have hsum := h.card_add_card
  have hs : (#T₁ : ℤ) = (2 * n + 1 : ℤ) - #T₀ := by omega
  have hm : (#T₀ : ℤ) * #T₁ = (n : ℤ) * (n + 1) := by exact_mod_cast h.card_mul_card
  have hquad : (#T₀ : ℤ) * ((2 * n + 1 : ℤ) - #T₀) = (n : ℤ) * (n + 1) := by rw [← hs, hm]
  rcases mul_eq_zero.mp (by linear_combination -hquad :
      ((#T₀ : ℤ) - n) * ((#T₀ : ℤ) - (n + 1)) = 0) with h0 | h1 <;> [left; right] <;> omega

/-- Exact block sizes `#T₀` and `#T₁` when `n` is odd. -/
theorem IsExcessOneMoorePair.card_eq_of_odd {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) (hn : Odd n) :
    #T₀ = n ∧ #T₁ = n + 1 := by
  have hsum := h.card_add_card
  rcases pair_card_or h with h0 | h1
  · omega
  · rcases hn with ⟨k, rfl⟩; rcases h.even_card_right with ⟨m, hm⟩; omega

/-- Exact block sizes `#T₀` and `#T₁` when `n` is even. -/
theorem IsExcessOneMoorePair.card_eq_of_even {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} (h : IsExcessOneMoorePair n T₀ T₁) (hn : Even n) :
    #T₀ = n + 1 ∧ #T₁ = n := by
  have hsum := h.card_add_card
  rcases pair_card_or h with h0 | h1
  · rcases hn with ⟨k, rfl⟩; rcases h.even_card_right with ⟨m, hm⟩; omega
  · omega

/-- Canonical assembly of `T₀, T₁ ⊆ H` into `T₀ × {1} ⊔ T₁ × {ofAdd 1}`. -/
def mooreProdSet {H : Type*} (T₀ T₁ : Finset H) : Finset (H × Multiplicative (ZMod 2)) :=
  (T₀.map ⟨fun h ↦ (h, 1), fun _ _ hh ↦ (Prod.ext_iff.mp hh).1⟩).disjUnion
    (T₁.map ⟨fun h ↦ (h, Multiplicative.ofAdd 1), fun _ _ hh ↦ (Prod.ext_iff.mp hh).1⟩)
    (by
      rw [disjoint_left]; intro p hp0 hp1
      rcases mem_map.mp hp0 with ⟨_, _, rfl⟩; rcases mem_map.mp hp1 with ⟨_, _, hb⟩
      exact absurd (Prod.ext_iff.mp hb).2 zmod2_ne_one)

@[simp, grind =]
theorem mem_mooreProdSet_iff {H : Type*} {T₀ T₁ : Finset H}
    {p : H × Multiplicative (ZMod 2)} :
    p ∈ mooreProdSet T₀ T₁ ↔
      (p.2 = 1 ∧ p.1 ∈ T₀) ∨ (p.2 = Multiplicative.ofAdd 1 ∧ p.1 ∈ T₁) := by
  rcases p with ⟨h, z⟩; rw [mooreProdSet, mem_disjUnion, mem_map, mem_map]
  constructor
  · rintro (⟨_, ha, hab⟩ | ⟨_, hb, hab⟩) <;> injection hab with h' hz <;>
      [exact Or.inl ⟨hz.symm, h' ▸ ha⟩; exact Or.inr ⟨hz.symm, h' ▸ hb⟩]
  · rintro (⟨rfl, hh⟩ | ⟨rfl, hh⟩) <;> [exact Or.inl ⟨h, hh, rfl⟩; exact Or.inr ⟨h, hh, rfl⟩]

/-- Left slice `{h ∈ H : (h, 1) ∈ T}` of a subset `T ⊆ H × Multiplicative (ZMod 2)`. -/
noncomputable def mooreSliceLeft {H : Type*}
    (T : Finset (H × Multiplicative (ZMod 2))) : Finset H :=
  T.preimage (fun h ↦ (h, 1)) fun _ _ _ _ hh ↦ (Prod.ext_iff.mp hh).1

/-- Right slice `{h ∈ H : (h, ofAdd 1) ∈ T}` of a subset `T ⊆ H × Multiplicative (ZMod 2)`. -/
noncomputable def mooreSliceRight {H : Type*}
    (T : Finset (H × Multiplicative (ZMod 2))) : Finset H :=
  T.preimage (fun h ↦ (h, Multiplicative.ofAdd 1)) fun _ _ _ _ hh ↦ (Prod.ext_iff.mp hh).1

@[simp, grind =]
theorem mem_mooreSliceLeft_iff {H : Type*} {T : Finset (H × Multiplicative (ZMod 2))} {h : H} :
    h ∈ mooreSliceLeft T ↔ (h, (1 : Multiplicative (ZMod 2))) ∈ T := mem_preimage

@[simp, grind =]
theorem mem_mooreSliceRight_iff {H : Type*} {T : Finset (H × Multiplicative (ZMod 2))} {h : H} :
    h ∈ mooreSliceRight T ↔ (h, Multiplicative.ofAdd (1 : ZMod 2)) ∈ T := mem_preimage

@[simp]
theorem mooreProdSet_slices {H : Type*} (T : Finset (H × Multiplicative (ZMod 2))) :
    mooreProdSet (mooreSliceLeft T) (mooreSliceRight T) = T := by
  ext ⟨h, z⟩; rw [mem_mooreProdSet_iff, mem_mooreSliceLeft_iff, mem_mooreSliceRight_iff]
  rcases multiplicative_zmod_two_eq z with rfl | rfl <;> simp [zmod2_ne_one.symm]

private noncomputable def inlRingHom (H : Type*) [CommGroup H] :
    MonoidAlgebra ℤ H →+* MonoidAlgebra ℤ (H × Multiplicative (ZMod 2)) :=
  MonoidAlgebra.mapDomainRingHom ℤ (MonoidHom.inl H (Multiplicative (ZMod 2)))

private noncomputable def epsElem (H : Type*) [CommGroup H] :
    MonoidAlgebra ℤ (H × Multiplicative (ZMod 2)) :=
  MonoidAlgebra.single (1, Multiplicative.ofAdd 1) 1

private lemma coeff_inlRingHom {H : Type*} [CommGroup H] (A : MonoidAlgebra ℤ H)
    (h : H) (z : Multiplicative (ZMod 2)) :
    (inlRingHom H A).coeff (h, z) = if z = 1 then A.coeff h else 0 := by
  classical
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [map_add, hx, hy]; split_ifs <;> rfl
  | single a r =>
    rw [inlRingHom, mapDomainRingHom_single_eq, MonoidHom.inl_apply, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hz : z = 1
    · subst hz; simp [Prod.mk.injEq]
    · simp [Prod.mk.injEq, hz, Ne.symm]

private lemma coeff_inlRingHom_mul_epsElem {H : Type*} [CommGroup H] (A : MonoidAlgebra ℤ H)
    (h : H) (z : Multiplicative (ZMod 2)) :
    (inlRingHom H A * epsElem H).coeff (h, z) =
      if z = Multiplicative.ofAdd 1 then A.coeff h else 0 := by
  classical
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [map_add, add_mul, hx, hy]; split_ifs <;> rfl
  | single a r =>
    rw [inlRingHom, epsElem, mapDomainRingHom_single_eq, MonoidHom.inl_apply,
      MonoidAlgebra.single_mul_single, Prod.mk_mul_mk, mul_one, one_mul,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hz : z = Multiplicative.ofAdd 1
    · subst hz; simp [Prod.mk.injEq]
    · simp [Prod.mk.injEq, hz, Ne.symm]

private lemma inlRingHom_add_epsElem_inj {H : Type*} [CommGroup H]
    {X₁ Y₁ X₂ Y₂ : MonoidAlgebra ℤ H} :
    inlRingHom H X₁ + inlRingHom H Y₁ * epsElem H =
      inlRingHom H X₂ + inlRingHom H Y₂ * epsElem H ↔ X₁ = X₂ ∧ Y₁ = Y₂ := by
  constructor
  · intro heq
    constructor <;> apply MonoidAlgebra.coeff_injective <;> ext h
    · simpa [MonoidAlgebra.coeff_add, coeff_inlRingHom, coeff_inlRingHom_mul_epsElem,
        zmod2_ne_one.symm] using congrArg (fun A ↦ A.coeff (h, 1)) heq
    · simpa [MonoidAlgebra.coeff_add, coeff_inlRingHom, coeff_inlRingHom_mul_epsElem,
        zmod2_ne_one] using congrArg (fun A ↦ A.coeff (h, Multiplicative.ofAdd 1)) heq
  · rintro ⟨rfl, rfl⟩; rfl

private lemma epsElem_sq (H : Type*) [CommGroup H] : epsElem H ^ 2 = 1 := by
  rw [epsElem, sq, MonoidAlgebra.single_mul_single, Prod.mk_mul_mk, mul_one, mul_one,
    zmod2_mul_self]; rfl

private lemma zpowHom_two_epsElem (H : Type*) [CommGroup H] :
    MonoidAlgebra.zpowHom 2 (epsElem H) = 1 := by
  rw [epsElem, MonoidAlgebra.zpowHom_single, zpow_two, Prod.mk_mul_mk, mul_one, zmod2_mul_self]
  rfl

private lemma mooreProdSet_toGroupRing {H : Type*} [CommGroup H] (T₀ T₁ : Finset H) :
    (mooreProdSet T₀ T₁).toGroupRing =
      inlRingHom H T₀.toGroupRing + inlRingHom H T₁.toGroupRing * epsElem H := by
  rw [mooreProdSet, toGroupRing_disjUnion]
  congr 1
  · rw [inlRingHom, mapDomainRingHom_toGroupRing, toGroupRing_def, sum_map]; rfl
  · rw [inlRingHom, epsElem, mapDomainRingHom_toGroupRing, sum_mul, toGroupRing_def, sum_map]
    refine sum_congr rfl fun h _ ↦ ?_
    change MonoidAlgebra.single (h, Multiplicative.ofAdd 1) 1 =
      MonoidAlgebra.single (h, 1) 1 * MonoidAlgebra.single (1, Multiplicative.ofAdd 1) 1
    rw [MonoidAlgebra.single_mul_single, Prod.mk_mul_mk, mul_one, one_mul, one_mul]

/-- Product splitting equivalence: `mooreProdSet T₀ T₁` is an excess-one radius-`2` Moore Cayley
set in `H × Multiplicative (ZMod 2)` with involution `(1, ofAdd 1)` iff `(T₀, T₁)` is an
excess-one Moore pair in `H`. -/
theorem isRadiusTwoExcessOneMooreSet_mooreProdSet_iff {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} {T₀ T₁ : Finset H} :
    (mooreProdSet T₀ T₁).IsRadiusTwoExcessOneMooreSet n (1, Multiplicative.ofAdd 1) ↔
      IsExcessOneMoorePair n T₀ T₁ := by
  have hord : orderOf ((1 : H), Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
    refine orderOf_eq_prime ?_ fun h ↦ zmod2_ne_one (congrArg Prod.snd h)
    rw [sq, Prod.mk_mul_mk, mul_one, zmod2_mul_self]; rfl
  have hcard : Fintype.card (H × Multiplicative (ZMod 2)) = 2 * (n ^ 2 + n + 1) ↔
      Fintype.card H = n ^ 2 + n + 1 := by
    have hc2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
    rw [Fintype.card_prod, hc2]; omega
  have h1mem : (1 : H × Multiplicative (ZMod 2)) ∈ mooreProdSet T₀ T₁ ↔ (1 : H) ∈ T₀ := by
    change ((1 : H), (1 : Multiplicative (ZMod 2))) ∈ mooreProdSet T₀ T₁ ↔ _
    simp [mem_mooreProdSet_iff, zmod2_ne_one.symm]
  have hinv : (mooreProdSet T₀ T₁).IsInvClosed ↔ T₀.IsInvClosed ∧ T₁.IsInvClosed := by
    have hu_inv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
    constructor
    · intro h; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have := h (mem_mooreProdSet_iff (p := (x, 1)).mpr (Or.inl ⟨rfl, hx⟩))
        simpa [mem_mooreProdSet_iff, zmod2_ne_one.symm] using this
      · have := h (mem_mooreProdSet_iff (p := (x, Multiplicative.ofAdd 1)).mpr (Or.inr ⟨rfl, hx⟩))
        simpa [mem_mooreProdSet_iff, zmod2_ne_one, hu_inv] using this
    · rintro ⟨h0, h1⟩ ⟨x, z⟩ hp
      rcases mem_mooreProdSet_iff.mp hp with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · exact mem_mooreProdSet_iff.mpr (Or.inl ⟨by simp, h0 hx⟩)
      · exact mem_mooreProdSet_iff.mpr (Or.inr ⟨hu_inv, h1 hx⟩)
  have hsz : #(mooreProdSet T₀ T₁) = 2 * n + 1 ↔ #T₀ + #T₁ = 2 * n + 1 := by
    rw [mooreProdSet, card_disjUnion, card_map, card_map]
  have huniv_eq : (Finset.univ : Finset (H × Multiplicative (ZMod 2))) =
      mooreProdSet Finset.univ Finset.univ := by
    ext ⟨h, z⟩; simp only [mem_univ, mem_mooreProdSet_iff, and_true, true_iff]
    exact multiplicative_zmod_two_eq z
  have hring :
      (mooreProdSet T₀ T₁).toGroupRing ^ 2 =
        2 • ((Finset.univ : Finset (H × Multiplicative (ZMod 2))).toGroupRing -
            MonoidAlgebra.single (1, Multiplicative.ofAdd 1) 1) -
          MonoidAlgebra.zpowHom 2 (mooreProdSet T₀ T₁).toGroupRing +
          (2 * n : ℕ) • (1 : MonoidAlgebra ℤ (H × Multiplicative (ZMod 2))) ↔
      T₀.toGroupRing * T₁.toGroupRing = (Finset.univ : Finset H).toGroupRing - 1 ∧
        T₀.toGroupRing ^ 2 + T₁.toGroupRing ^ 2 =
          2 • (Finset.univ : Finset H).toGroupRing - MonoidAlgebra.zpowHom 2 T₀.toGroupRing -
            MonoidAlgebra.zpowHom 2 T₁.toGroupRing + (2 * n : ℕ) • (1 : MonoidAlgebra ℤ H) := by
    rw [huniv_eq, mooreProdSet_toGroupRing, mooreProdSet_toGroupRing]
    change (inlRingHom H T₀.toGroupRing + inlRingHom H T₁.toGroupRing * epsElem H) ^ 2 =
      2 • ((inlRingHom H Finset.univ.toGroupRing +
            inlRingHom H Finset.univ.toGroupRing * epsElem H) - epsElem H) -
        MonoidAlgebra.zpowHom 2
          (inlRingHom H T₀.toGroupRing + inlRingHom H T₁.toGroupRing * epsElem H) +
        (2 * n : ℕ) • 1 ↔ _
    have hzpow : MonoidAlgebra.zpowHom 2
          (inlRingHom H T₀.toGroupRing + inlRingHom H T₁.toGroupRing * epsElem H) =
        inlRingHom H
          (MonoidAlgebra.zpowHom 2 T₀.toGroupRing + MonoidAlgebra.zpowHom 2 T₁.toGroupRing) := by
      rw [map_add, MonoidAlgebra.zpowHom_mul, zpowHom_two_epsElem, mul_one, inlRingHom,
        ← MonoidAlgebra.mapDomainRingHom_zpowHom,
        ← MonoidAlgebra.mapDomainRingHom_zpowHom, map_add]
    have hlhs :
        (inlRingHom H T₀.toGroupRing + inlRingHom H T₁.toGroupRing * epsElem H) ^ 2 =
          inlRingHom H (T₀.toGroupRing ^ 2 + T₁.toGroupRing ^ 2) +
            inlRingHom H (2 • (T₀.toGroupRing * T₁.toGroupRing)) * epsElem H := by
      have hsq_e :
          (inlRingHom H T₀.toGroupRing + inlRingHom H T₁.toGroupRing * epsElem H) ^ 2 =
            inlRingHom H T₀.toGroupRing ^ 2 + inlRingHom H T₁.toGroupRing ^ 2 * epsElem H ^ 2 +
              2 • (inlRingHom H T₀.toGroupRing * inlRingHom H T₁.toGroupRing) * epsElem H := by
        simp only [nsmul_eq_mul]; ring
      rw [hsq_e, epsElem_sq, mul_one, map_add, map_pow, map_pow, map_nsmul, map_mul]
    have hrhs :
        2 • ((inlRingHom H Finset.univ.toGroupRing +
              inlRingHom H Finset.univ.toGroupRing * epsElem H) - epsElem H) -
          MonoidAlgebra.zpowHom 2
            (inlRingHom H T₀.toGroupRing + inlRingHom H T₁.toGroupRing * epsElem H) +
          (2 * n : ℕ) • (1 : MonoidAlgebra ℤ (H × Multiplicative (ZMod 2))) =
        inlRingHom H (2 • Finset.univ.toGroupRing - MonoidAlgebra.zpowHom 2 T₀.toGroupRing -
            MonoidAlgebra.zpowHom 2 T₁.toGroupRing + (2 * n : ℕ) • 1) +
          inlRingHom H (2 • (Finset.univ.toGroupRing - 1)) * epsElem H := by
      rw [hzpow]; conv_rhs =>
        rw [map_add, map_sub, map_sub, map_nsmul, map_nsmul, map_nsmul, map_sub, map_one]
      rw [map_add]; simp only [nsmul_eq_mul]; ring
    rw [hlhs, hrhs, inlRingHom_add_epsElem_inj, and_comm]
    refine and_congr_left fun _ ↦ ⟨fun h2 ↦ ?_, fun h1 ↦ by rw [h1]⟩
    apply MonoidAlgebra.coeff_injective; ext h
    have hc := congrArg (fun A ↦ A.coeff h) h2
    rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul, Finsupp.coe_smul,
      Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hc
    omega
  rw [isRadiusTwoExcessOneMooreSet_iff, isExcessOneMoorePair_iff, hcard,
    and_iff_right hord, h1mem, hinv, hsz, hring]
  tauto

/-- Subgroup splitting equivalence on any finite commutative group `G`. -/
theorem exists_isRadiusTwoExcessOneMooreSet_iff_exists_mooreOddSubgroup
    {G : Type*} [CommGroup G] [Fintype G] [DecidablePred (· ∈ mooreOddSubgroup G)]
    (n : ℕ) (f : G) :
    (∃ T : Finset G, T.IsRadiusTwoExcessOneMooreSet n f) ↔
      Fintype.card G = 2 * (n ^ 2 + n + 1) ∧ orderOf f = 2 ∧
        ∃ T₀ T₁ : Finset (mooreOddSubgroup G), IsExcessOneMoorePair n T₀ T₁ := by
  constructor
  · rintro ⟨T, hT⟩; refine ⟨hT.card_group, hT.orderOf_eq_two, ?_⟩
    set e := mooreOddSubgroupProdEquiv hT.card_group hT.orderOf_eq_two
    let S := T.map e.symm.toEmbedding
    have he1 : e.symm f = (1, Multiplicative.ofAdd 1) :=
      e.injective (by simp [e, mooreOddSubgroupProdEquiv_apply])
    have hS : S.IsRadiusTwoExcessOneMooreSet n (1, Multiplicative.ofAdd 1) := by
      rw [← he1, isRadiusTwoExcessOneMooreSet_map_iff]; exact hT
    rw [← mooreProdSet_slices S, isRadiusTwoExcessOneMooreSet_mooreProdSet_iff] at hS
    exact ⟨mooreSliceLeft S, mooreSliceRight S, hS⟩
  · rintro ⟨hG, hf, T₀, T₁, hpair⟩; set e := mooreOddSubgroupProdEquiv hG hf
    refine ⟨(mooreProdSet T₀ T₁).map e.toEmbedding, ?_⟩
    have hef : e (1, Multiplicative.ofAdd 1) = f := by
      simp [e, mooreOddSubgroupProdEquiv_apply]
    rw [← hef, isRadiusTwoExcessOneMooreSet_map_iff,
      isRadiusTwoExcessOneMooreSet_mooreProdSet_iff]
    exact hpair

/-- Universe-polymorphic existence equivalence between excess-one radius-`2` Moore Cayley sets
and excess-one Moore pairs. -/
theorem exists_isRadiusTwoExcessOneMooreSet_iff_exists_isExcessOneMoorePair.{u} (n : ℕ) :
    (∃ (G : Type u) (_ : CommGroup G) (_ : Fintype G) (f : G) (T : Finset G),
      T.IsRadiusTwoExcessOneMooreSet n f) ↔
    ∃ (H : Type u) (_ : CommGroup H) (_ : Fintype H) (T₀ T₁ : Finset H),
      IsExcessOneMoorePair n T₀ T₁ := by
  classical
  constructor
  · rintro ⟨G, _, _, f, T, hT⟩
    obtain ⟨_, _, T₀, T₁, hpair⟩ :=
      (exists_isRadiusTwoExcessOneMooreSet_iff_exists_mooreOddSubgroup n f).mp ⟨T, hT⟩
    exact ⟨mooreOddSubgroup G, inferInstance, inferInstance, T₀, T₁, hpair⟩
  · rintro ⟨H, _, _, T₀, T₁, hpair⟩
    exact ⟨H × Multiplicative (ZMod 2), inferInstance, inferInstance,
      (1, Multiplicative.ofAdd 1), mooreProdSet T₀ T₁,
      isRadiusTwoExcessOneMooreSet_mooreProdSet_iff.mpr hpair⟩

/-- Any universal nonexistence theorem for `IsExcessOneMoorePair n` transfers immediately to
`IsRadiusTwoExcessOneMooreSet n`. -/
theorem not_isRadiusTwoExcessOneMooreSet_of_forall_not_isExcessOneMoorePair.{u} {n : ℕ}
    (hno : ∀ {H : Type u} [CommGroup H] [Fintype H] (T₀ T₁ : Finset H),
      ¬ IsExcessOneMoorePair n T₀ T₁)
    {G : Type u} [CommGroup G] [Fintype G] {f : G} {T : Finset G} :
    ¬ T.IsRadiusTwoExcessOneMooreSet n f := by
  classical
  intro hT
  obtain ⟨_, _, T₀, T₁, hpair⟩ :=
    (exists_isRadiusTwoExcessOneMooreSet_iff_exists_mooreOddSubgroup n f).mp ⟨T, hT⟩
  exact hno T₀ T₁ hpair

end MooreSubgroupAndSplitting

end Finset
