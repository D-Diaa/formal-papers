module

public import TauCeti.NumberTheory.Multiquadratic.Three.Basic
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.ElementaryTwoQuotient

import TauCeti.NumberTheory.Multiquadratic.Three.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt3.Signature

/-!
# Partial Narrow Class Groups and Sign-Exempted Quotients

Let $K$ be an algebraic number field with ring of integers $\mathcal{O}_K$, ordinary class group
$\mathrm{Cl}(K)$ of order $h(K)$, narrow class group $\mathrm{Cl}^+(K)$, and infinite-place set
$\Sigma_\infty(K)$. Given $S \subseteq \Sigma_\infty(K)$ of *exempted* infinite places, $x \in K$
is **positive outside $S$** (`NumberField.IsPositiveOutside S x`) if its image under every real
place $w \notin S$ is strictly positive. Quotienting invertible fractional ideals of $\mathcal{O}_K$
by principal ideals admitting an $S$-positive generator defines the **partial narrow class group**
$\mathrm{Cl}^+_S(K)$ (`NumberField.PartialNarrowClassGroup K S`).

1. **Sign-exempted positivity and unit subgroups**: closure of `IsPositiveOutside` under `1`, `+`,
   `*`, `⁻¹`, `/`, powers, nonzero squares, positive rationals/integers, and field homomorphisms;
   monotonicity in $S$; boundary identifications at $S = \emptyset$ and $S = \mathrm{univ}$; weak
   approximation at $w_0 \notin S$; and `positiveOutsideUnits` / `positiveOutsideIntegerUnits`.
2. **Quotient API and functorial tower**: `partialNarrowPrincipalSubgroup`,
   `PartialNarrowClassGroup` (`CommGroup`, `Inhabited`, `Finite`), `mk`, `lift`, `mkPrincipal`,
   `mk0`, surjective maps `ofNarrowClassGroup`, `mapOfSubset`, `toClassGroup`, exactness
   $\ker(\mathrm{toClassGroup}) = \mathrm{im}(\mathrm{mkPrincipal})$, $2$-torsion kernel, order
   divisibility and $h(K) \cdot 2^k$ factorization, single-place insertion kernel bound $\le 2$,
   and boundary isomorphisms `equivNarrowClassGroupEmpty` and `equivClassGroupUniv`.
3. **Sign-flip collapse and real quadratic specialization**: when $\{w \mid w\text{ real}, w \notin
   S\}$ is a subsingleton, $x$ or $-x$ is positive outside $S$ for every $x \in K^\times$, yielding
   `toClassGroupMulEquivOfSubsingleton : PartialNarrowClassGroup K S ≃* ClassGroup (𝓞 K)`, and
   `equivClassGroupSingletonOfIsTotallyReal` at $S = \{w_0\}$ for real quadratic fields.
4. **Elementary $2$-quotient triviality and $\mathbb{Q}(\sqrt{3})$ witnesses**: odd narrow class
   number (or subsingleton non-exempted real locus with odd $h(K)$) makes every element of
   `PartialNarrowClassGroup K S` a square and its `TauCeti.ElementaryTwoQuotient` a subsingleton;
   on $K = \mathbb{Q}(\sqrt{3})$, $|\mathrm{Cl}^+_\emptyset(K)| = 2$ (`Nontrivial`) while
   $|\mathrm{Cl}^+_{\{w_0\}}(K)| = 1$ (`Subsingleton`).

## Main declarations

- `NumberField.IsPositiveOutside`, `NumberField.positiveOutsideUnits`,
  `NumberField.positiveOutsideIntegerUnits`, `NumberField.partialNarrowPrincipalSubgroup`,
  `NumberField.PartialNarrowClassGroup`
- `NumberField.PartialNarrowClassGroup.mk`, `NumberField.PartialNarrowClassGroup.lift`,
  `NumberField.PartialNarrowClassGroup.mkPrincipal`, `NumberField.PartialNarrowClassGroup.mk0`
- `NumberField.PartialNarrowClassGroup.ofNarrowClassGroup`,
  `NumberField.PartialNarrowClassGroup.mapOfSubset`,
  `NumberField.PartialNarrowClassGroup.toClassGroup`,
  `NumberField.PartialNarrowClassGroup.equivNarrowClassGroupEmpty`,
  `NumberField.PartialNarrowClassGroup.equivClassGroupUniv`
- `NumberField.PartialNarrowClassGroup.toClassGroupMulEquivOfSubsingleton`,
  `NumberField.PartialNarrowClassGroup.equivClassGroupSingletonOfIsTotallyReal`
- `NumberField.PartialNarrowClassGroup.isSquare_of_odd_card_narrowClassGroup`,
  `NumberField.PartialNarrowClassGroup.subsingleton_twoQuotient_of_odd_card_narrowClassGroup`,
  `NumberField.PartialNarrowClassGroup.isSquare_of_subsingleton_odd_classNumber`,
  `NumberField.PartialNarrowClassGroup.subsingleton_twoQuotient_of_subsingleton_odd_classNumber`
- `NumberField.nontrivial_partialNarrowClassGroup_empty_adjoinRoot_sqrt_three`,
  `NumberField.card_partialNarrowClassGroup_empty_adjoinRoot_sqrt_three`,
  `NumberField.subsingleton_partialNarrowClassGroup_singleton_adjoinRoot_sqrt_three`,
  `NumberField.card_partialNarrowClassGroup_singleton_adjoinRoot_sqrt_three`
-/

public section

open FractionalIdeal Module NumberField NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors

namespace NumberField

/-! ### 1. Sign-exempted archimedean positivity (`IsPositiveOutside`) -/

section IsPositiveOutside

variable {K : Type*} [Field K]

/-- An element `x` of a field `K` is **positive outside `S`** if it is strictly positive under
every real infinite place `w ∉ S`. -/
def IsPositiveOutside (S : Set (InfinitePlace K)) (x : K) : Prop :=
  ∀ (w : InfinitePlace K) (hw : w.IsReal), w ∉ S → 0 < embedding_of_isReal hw x

@[simp, grind =] theorem isPositiveOutside_iff {S : Set (InfinitePlace K)} {x : K} :
    IsPositiveOutside S x ↔
      ∀ (w : InfinitePlace K) (hw : w.IsReal), w ∉ S → 0 < embedding_of_isReal hw x := Iff.rfl

theorem isPositiveOutside_empty_iff {x : K} :
    IsPositiveOutside (∅ : Set (InfinitePlace K)) x ↔ IsTotallyPositive x := by simp

theorem IsTotallyPositive.isPositiveOutside {x : K} (hx : IsTotallyPositive x)
    (S : Set (InfinitePlace K)) : IsPositiveOutside S x :=
  isPositiveOutside_iff.mpr fun w hw _ ↦ isTotallyPositive_iff.mp hx w hw

theorem isPositiveOutside_of_forall_isReal_mem {S : Set (InfinitePlace K)}
    (hS : ∀ w : InfinitePlace K, w.IsReal → w ∈ S) (x : K) : IsPositiveOutside S x :=
  isPositiveOutside_iff.mpr fun w hw hwS ↦ (hwS (hS w hw)).elim

theorem isPositiveOutside_univ {x : K} :
    IsPositiveOutside (Set.univ : Set (InfinitePlace K)) x ↔ True := by simp

theorem IsPositiveOutside.mono {S T : Set (InfinitePlace K)} (hST : S ⊆ T) {x : K}
    (hx : IsPositiveOutside S x) : IsPositiveOutside T x :=
  isPositiveOutside_iff.mpr fun w hw hwT ↦ isPositiveOutside_iff.mp hx w hw fun hwS ↦ hwT (hST hwS)

theorem IsPositiveOutside.map {L : Type*} [Field L] (f : K →+* L) {S : Set (InfinitePlace K)}
    {x : K} (hx : IsPositiveOutside S x) :
    IsPositiveOutside ((fun w : InfinitePlace L ↦ w.comap f) ⁻¹' S) (f x) :=
  isPositiveOutside_iff.mpr fun w hw hwS ↦ by
    have h := isPositiveOutside_iff.mp hx (w.comap f) (hw.comap f) hwS
    rw [InfinitePlace.embedding_of_isReal_comap] at h
    simpa only [RingHom.comp_apply] using h

theorem isPositiveOutside_one (S : Set (InfinitePlace K)) : IsPositiveOutside S (1 : K) :=
  isTotallyPositive_one.isPositiveOutside S

theorem IsPositiveOutside.mul {S : Set (InfinitePlace K)} {x y : K}
    (hx : IsPositiveOutside S x) (hy : IsPositiveOutside S y) : IsPositiveOutside S (x * y) :=
  isPositiveOutside_iff.mpr fun w hw hwS ↦ by
    rw [map_mul]
    exact mul_pos (isPositiveOutside_iff.mp hx w hw hwS) (isPositiveOutside_iff.mp hy w hw hwS)

theorem IsPositiveOutside.inv {S : Set (InfinitePlace K)} {x : K}
    (hx : IsPositiveOutside S x) : IsPositiveOutside S x⁻¹ :=
  isPositiveOutside_iff.mpr fun w hw hwS ↦ by
    rw [map_inv₀]; exact inv_pos.mpr (isPositiveOutside_iff.mp hx w hw hwS)

theorem IsPositiveOutside.div {S : Set (InfinitePlace K)} {x y : K}
    (hx : IsPositiveOutside S x) (hy : IsPositiveOutside S y) : IsPositiveOutside S (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

theorem IsPositiveOutside.add {S : Set (InfinitePlace K)} {x y : K}
    (hx : IsPositiveOutside S x) (hy : IsPositiveOutside S y) : IsPositiveOutside S (x + y) :=
  isPositiveOutside_iff.mpr fun w hw hwS ↦ by
    rw [map_add]
    exact add_pos (isPositiveOutside_iff.mp hx w hw hwS) (isPositiveOutside_iff.mp hy w hw hwS)

theorem IsPositiveOutside.pow {S : Set (InfinitePlace K)} {x : K}
    (hx : IsPositiveOutside S x) (n : ℕ) : IsPositiveOutside S (x ^ n) :=
  isPositiveOutside_iff.mpr fun w hw hwS ↦ by
    rw [map_pow]; exact pow_pos (isPositiveOutside_iff.mp hx w hw hwS) n

theorem isPositiveOutside_sq (S : Set (InfinitePlace K)) {x : K} (hx : x ≠ 0) :
    IsPositiveOutside S (x ^ 2) :=
  (isTotallyPositive_sq hx).isPositiveOutside S

theorem isPositiveOutside_ratCast (S : Set (InfinitePlace K)) {q : ℚ} (hq : 0 < q) :
    IsPositiveOutside S ((q : ℚ) : K) :=
  (isTotallyPositive_ratCast hq).isPositiveOutside S

theorem isPositiveOutside_intCast (S : Set (InfinitePlace K)) {n : ℤ} (hn : 0 < n) :
    IsPositiveOutside S ((n : ℤ) : K) :=
  (isTotallyPositive_intCast hn).isPositiveOutside S

/-- **Global sign dichotomy.** Whenever at most one real infinite place of `K` lies outside `S`,
every nonzero `x : K` satisfies `IsPositiveOutside S x` or `IsPositiveOutside S (-x)`. -/
theorem isPositiveOutside_or_neg_of_subsingleton {S : Set (InfinitePlace K)}
    [Subsingleton {w : InfinitePlace K | w.IsReal ∧ w ∉ S}] {x : K} (hx : x ≠ 0) :
    IsPositiveOutside S x ∨ IsPositiveOutside S (-x) := by
  by_cases hpos : IsPositiveOutside S x
  · exact Or.inl hpos
  · refine Or.inr (isPositiveOutside_iff.mpr fun w hw hwS ↦ ?_)
    rw [isPositiveOutside_iff] at hpos; push Not at hpos
    obtain ⟨w₁, hw₁, hw₁S, hw₁le⟩ := hpos
    have heq : (⟨w, hw, hwS⟩ : {v : InfinitePlace K | v.IsReal ∧ v ∉ S}) = ⟨w₁, hw₁, hw₁S⟩ :=
      Subsingleton.elim _ _
    cases Subtype.mk.inj heq
    rw [map_neg, neg_pos]
    exact lt_of_le_of_ne hw₁le ((_root_.map_ne_zero _).mpr hx)

theorem isPositiveOutside_or_neg_units_of_subsingleton {S : Set (InfinitePlace K)}
    [Subsingleton {w : InfinitePlace K | w.IsReal ∧ w ∉ S}] (x : Kˣ) :
    IsPositiveOutside S (x : K) ∨ IsPositiveOutside S ((-x : Kˣ) : K) := by
  simpa only [Units.val_neg] using isPositiveOutside_or_neg_of_subsingleton (S := S) x.ne_zero

theorem isPositiveOutside_mul_of_insert_of_not {S : Set (InfinitePlace K)}
    {w₀ : InfinitePlace K} {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : IsPositiveOutside (insert w₀ S) x) (hy : IsPositiveOutside (insert w₀ S) y)
    (hnx : ¬ IsPositiveOutside S x) (hny : ¬ IsPositiveOutside S y) :
    IsPositiveOutside S (x * y) := by
  refine isPositiveOutside_iff.mpr fun w hw hwS ↦ ?_
  by_cases hww₀ : w = w₀
  · subst hww₀
    rw [isPositiveOutside_iff] at hnx hny; push Not at hnx hny
    obtain ⟨w₁, hw₁, hw₁S, hxle⟩ := hnx
    obtain ⟨w₂, hw₂, hw₂S, hyle⟩ := hny
    have hw₁eq : w₁ = w := by
      by_contra hne
      exact not_lt_of_ge hxle (isPositiveOutside_iff.mp hx w₁ hw₁ fun hm ↦
        (Set.mem_insert_iff.mp hm).elim hne hw₁S)
    have hw₂eq : w₂ = w := by
      by_contra hne
      exact not_lt_of_ge hyle (isPositiveOutside_iff.mp hy w₂ hw₂ fun hm ↦
        (Set.mem_insert_iff.mp hm).elim hne hw₂S)
    subst hw₁eq; cases hw₂eq; rw [map_mul]
    exact mul_pos_of_neg_of_neg (lt_of_le_of_ne hxle ((_root_.map_ne_zero _).mpr hx0))
      (lt_of_le_of_ne hyle ((_root_.map_ne_zero _).mpr hy0))
  · rw [map_mul]
    have hwins : w ∉ insert w₀ S := fun hm ↦ (Set.mem_insert_iff.mp hm).elim hww₀ hwS
    exact mul_pos (isPositiveOutside_iff.mp hx w hw hwins) (isPositiveOutside_iff.mp hy w hw hwins)

end IsPositiveOutside

/-! ### 2. Sign-exempted unit subgroups (`positiveOutsideUnits`, `positiveOutsideIntegerUnits`) -/

section PositiveOutsideUnits

variable {K : Type*} [Field K]

/-- The subgroup of **field units positive outside `S`** inside `Kˣ`. -/
def positiveOutsideUnits (S : Set (InfinitePlace K)) : Subgroup Kˣ where
  carrier := {u : Kˣ | IsPositiveOutside S (u : K)}
  one_mem' := by simpa only [Set.mem_ofPred_eq, Units.val_one] using isPositiveOutside_one S
  mul_mem' {u v} hu hv := by simpa only [Set.mem_ofPred_eq, Units.val_mul] using hu.mul hv
  inv_mem' {u} hu := by simpa only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val] using hu.inv

@[simp, grind =] theorem mem_positiveOutsideUnits {S : Set (InfinitePlace K)} {u : Kˣ} :
    u ∈ positiveOutsideUnits S ↔ IsPositiveOutside S (u : K) := by
  simp only [positiveOutsideUnits, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk,
    Set.mem_ofPred_eq]

theorem sq_mem_positiveOutsideUnits (S : Set (InfinitePlace K)) (u : Kˣ) :
    u ^ 2 ∈ positiveOutsideUnits S := by
  rw [mem_positiveOutsideUnits, Units.val_pow_eq_pow_val]; exact isPositiveOutside_sq S u.ne_zero

theorem totallyPositiveUnits_le_positiveOutsideUnits (S : Set (InfinitePlace K)) :
    totallyPositiveUnits (K := K) ≤ positiveOutsideUnits S :=
  fun u hu ↦ (mem_positiveOutsideUnits (u := u)).mpr
    ((mem_totallyPositiveUnits.mp hu).isPositiveOutside S)

theorem positiveOutsideUnits_mono {S T : Set (InfinitePlace K)} (hST : S ⊆ T) :
    positiveOutsideUnits (K := K) S ≤ positiveOutsideUnits T :=
  fun u hu ↦ (mem_positiveOutsideUnits (u := u)).mpr ((mem_positiveOutsideUnits.mp hu).mono hST)

@[simp] theorem positiveOutsideUnits_empty :
    positiveOutsideUnits (K := K) ∅ = totallyPositiveUnits := by
  ext u; rw [mem_positiveOutsideUnits, mem_totallyPositiveUnits, isPositiveOutside_empty_iff]

theorem positiveOutsideUnits_eq_top_of_forall_isReal_mem {S : Set (InfinitePlace K)}
    (hS : ∀ w : InfinitePlace K, w.IsReal → w ∈ S) : positiveOutsideUnits S = ⊤ := by
  ext u; simp only [mem_positiveOutsideUnits, Subgroup.mem_top, iff_true]
  exact isPositiveOutside_of_forall_isReal_mem hS (u : K)

@[simp] theorem positiveOutsideUnits_univ : positiveOutsideUnits (K := K) Set.univ = ⊤ :=
  positiveOutsideUnits_eq_top_of_forall_isReal_mem fun w _ ↦ Set.mem_univ w

/-- The subgroup of **integer units positive outside `S`** inside `(𝓞 K)ˣ`. -/
def positiveOutsideIntegerUnits (S : Set (InfinitePlace K)) : Subgroup (𝓞 K)ˣ :=
  (positiveOutsideUnits S).comap (Units.map (algebraMap (𝓞 K) K).toMonoidHom)

@[simp, grind =] theorem mem_positiveOutsideIntegerUnits {S : Set (InfinitePlace K)} {u : (𝓞 K)ˣ} :
    u ∈ positiveOutsideIntegerUnits S ↔ IsPositiveOutside S (algebraMap (𝓞 K) K (u : 𝓞 K)) := by
  simp only [positiveOutsideIntegerUnits, Subgroup.mem_comap, mem_positiveOutsideUnits,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

theorem sq_mem_positiveOutsideIntegerUnits (S : Set (InfinitePlace K)) (u : (𝓞 K)ˣ) :
    u ^ 2 ∈ positiveOutsideIntegerUnits S := by
  simp only [positiveOutsideIntegerUnits, Subgroup.mem_comap, map_pow]
  exact sq_mem_positiveOutsideUnits S _

theorem totallyPositiveIntegerUnits_le_positiveOutsideIntegerUnits (S : Set (InfinitePlace K)) :
    totallyPositiveIntegerUnits (K := K) ≤ positiveOutsideIntegerUnits S :=
  fun u hu ↦ (mem_positiveOutsideIntegerUnits (u := u)).mpr
    ((mem_totallyPositiveIntegerUnits.mp hu).isPositiveOutside S)

theorem positiveOutsideIntegerUnits_mono {S T : Set (InfinitePlace K)} (hST : S ⊆ T) :
    positiveOutsideIntegerUnits (K := K) S ≤ positiveOutsideIntegerUnits T :=
  Subgroup.comap_mono (positiveOutsideUnits_mono hST)

@[simp] theorem positiveOutsideIntegerUnits_empty :
    positiveOutsideIntegerUnits (K := K) ∅ = totallyPositiveIntegerUnits := by
  ext u
  rw [mem_positiveOutsideIntegerUnits, mem_totallyPositiveIntegerUnits, isPositiveOutside_empty_iff]

theorem positiveOutsideIntegerUnits_eq_top_of_forall_isReal_mem {S : Set (InfinitePlace K)}
    (hS : ∀ w : InfinitePlace K, w.IsReal → w ∈ S) : positiveOutsideIntegerUnits S = ⊤ := by
  simp only [positiveOutsideIntegerUnits, positiveOutsideUnits_eq_top_of_forall_isReal_mem hS,
    Subgroup.comap_top]

@[simp] theorem positiveOutsideIntegerUnits_univ :
    positiveOutsideIntegerUnits (K := K) Set.univ = ⊤ :=
  positiveOutsideIntegerUnits_eq_top_of_forall_isReal_mem fun w _ ↦ Set.mem_univ w

end PositiveOutsideUnits

section WeakApproximationUnits

variable {K : Type*} [Field K] [NumberField K]

instance finiteIndex_positiveOutsideUnits (S : Set (InfinitePlace K)) :
    (positiveOutsideUnits S).FiniteIndex :=
  Subgroup.finiteIndex_of_le (totallyPositiveUnits_le_positiveOutsideUnits S)

/-- **Weak approximation separates `positiveOutsideUnits` at each real place `w₀ ∉ S`.** -/
theorem exists_isPositiveOutside_insert_and_not_isPositiveOutside {S : Set (InfinitePlace K)}
    {w₀ : InfinitePlace K} (hw₀ : w₀.IsReal) (hw₀S : w₀ ∉ S) :
    ∃ x : Kˣ, IsPositiveOutside (insert w₀ S) (x : K) ∧ ¬ IsPositiveOutside S (x : K) := by
  obtain ⟨a, ha0, ha⟩ :=
    exists_ne_zero_neg_iff_mem ({⟨w₀, hw₀⟩} : Set {w : InfinitePlace K // w.IsReal})
  refine ⟨Units.mk0 a ha0, isPositiveOutside_iff.mpr fun w hw hwins ↦ ?_, fun hpos ↦ ?_⟩
  · have hne : (⟨w, hw⟩ : {v : InfinitePlace K // v.IsReal}) ≠ ⟨w₀, hw₀⟩ :=
      fun h ↦ hwins (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))
    have hnotneg : ¬ embedding_of_isReal hw a < 0 :=
      mt (ha ⟨w, hw⟩).mp (by simpa only [Set.mem_singleton_iff] using hne)
    exact lt_of_le_of_ne (not_lt.mp hnotneg) ((_root_.map_ne_zero _).mpr ha0).symm
  · exact lt_asymm ((ha ⟨w₀, hw₀⟩).mpr (Set.mem_singleton _))
      (isPositiveOutside_iff.mp hpos w₀ hw₀ hw₀S)

end WeakApproximationUnits

/-! ### 3. `partialNarrowPrincipalSubgroup`, `PartialNarrowClassGroup`, and quotient API -/

section PartialNarrowPrincipalSubgroup

variable (K : Type*) [Field K] [NumberField K]

/-- The subgroup of `(FractionalIdeal (𝓞 K)⁰ K)ˣ` of **principal fractional ideals admitting a
generator positive outside `S`**. -/
noncomputable def partialNarrowPrincipalSubgroup (S : Set (InfinitePlace K)) :
    Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Subgroup.map (toPrincipalIdeal (𝓞 K) K) (positiveOutsideUnits S)

variable {K}

@[simp, grind =] theorem mem_partialNarrowPrincipalSubgroup {S : Set (InfinitePlace K)}
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} :
    I ∈ partialNarrowPrincipalSubgroup K S ↔
      ∃ x : Kˣ, IsPositiveOutside S (x : K) ∧ toPrincipalIdeal (𝓞 K) K x = I := by
  simp only [partialNarrowPrincipalSubgroup, Subgroup.mem_map, mem_positiveOutsideUnits]

theorem narrowPrincipalSubgroup_le_partialNarrowPrincipalSubgroup (S : Set (InfinitePlace K)) :
    narrowPrincipalSubgroup K ≤ partialNarrowPrincipalSubgroup K S := by
  intro I hI; obtain ⟨x, hx, rfl⟩ := mem_narrowPrincipalSubgroup.mp hI
  exact mem_partialNarrowPrincipalSubgroup.mpr ⟨x, hx.isPositiveOutside S, rfl⟩

theorem partialNarrowPrincipalSubgroup_mono {S T : Set (InfinitePlace K)} (hST : S ⊆ T) :
    partialNarrowPrincipalSubgroup K S ≤ partialNarrowPrincipalSubgroup K T :=
  Subgroup.map_mono (positiveOutsideUnits_mono hST)

theorem partialNarrowPrincipalSubgroup_le_range_toPrincipalIdeal (S : Set (InfinitePlace K)) :
    partialNarrowPrincipalSubgroup K S ≤ (toPrincipalIdeal (𝓞 K) K).range := by
  rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩

@[simp] theorem partialNarrowPrincipalSubgroup_empty :
    partialNarrowPrincipalSubgroup K ∅ = narrowPrincipalSubgroup K := by
  ext I; simp only [mem_partialNarrowPrincipalSubgroup, mem_narrowPrincipalSubgroup,
    isPositiveOutside_empty_iff]

theorem partialNarrowPrincipalSubgroup_eq_range_of_forall_isReal_mem {S : Set (InfinitePlace K)}
    (hS : ∀ w : InfinitePlace K, w.IsReal → w ∈ S) :
    partialNarrowPrincipalSubgroup K S = (toPrincipalIdeal (𝓞 K) K).range := by
  simp only [partialNarrowPrincipalSubgroup, positiveOutsideUnits_eq_top_of_forall_isReal_mem hS,
    ← MonoidHom.range_eq_map]

@[simp] theorem partialNarrowPrincipalSubgroup_univ :
    partialNarrowPrincipalSubgroup K Set.univ = (toPrincipalIdeal (𝓞 K) K).range :=
  partialNarrowPrincipalSubgroup_eq_range_of_forall_isReal_mem fun w _ ↦ Set.mem_univ w

/-- **Sign-flip collapse of the principal subgroup.** Whenever `{w | w.IsReal ∧ w ∉ S}` is a
subsingleton, `partialNarrowPrincipalSubgroup K S = (toPrincipalIdeal (𝓞 K) K).range`. -/
theorem partialNarrowPrincipalSubgroup_eq_range_of_subsingleton (S : Set (InfinitePlace K))
    [Subsingleton {w : InfinitePlace K | w.IsReal ∧ w ∉ S}] :
    partialNarrowPrincipalSubgroup K S = (toPrincipalIdeal (𝓞 K) K).range := by
  refine le_antisymm (partialNarrowPrincipalSubgroup_le_range_toPrincipalIdeal S) fun I hI ↦ ?_
  obtain ⟨x, rfl⟩ := hI
  rcases isPositiveOutside_or_neg_units_of_subsingleton (S := S) x with hx | hnegx
  · exact mem_partialNarrowPrincipalSubgroup.mpr ⟨x, hx, rfl⟩
  · exact mem_partialNarrowPrincipalSubgroup.mpr ⟨-x, hnegx, toPrincipalIdeal_neg x⟩

variable (K)

/-- The **partial narrow class group** $\mathrm{Cl}^+_S(K)$ of an algebraic number field $K$
relative to a set $S$ of exempted infinite places. -/
def PartialNarrowClassGroup (S : Set (InfinitePlace K)) : Type _ :=
  (FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ partialNarrowPrincipalSubgroup K S

noncomputable instance instCommGroupPartialNarrowClassGroup (S : Set (InfinitePlace K)) :
    CommGroup (PartialNarrowClassGroup K S) :=
  inferInstanceAs (CommGroup ((FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ partialNarrowPrincipalSubgroup K S))

noncomputable instance instInhabitedPartialNarrowClassGroup (S : Set (InfinitePlace K)) :
    Inhabited (PartialNarrowClassGroup K S) := ⟨1⟩

end PartialNarrowPrincipalSubgroup

namespace PartialNarrowClassGroup

variable {K : Type*} [Field K] [NumberField K] {S : Set (InfinitePlace K)}

/-- The `S`-narrow ideal class of an invertible fractional ideal. -/
noncomputable def mk : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* PartialNarrowClassGroup K S :=
  QuotientGroup.mk' (partialNarrowPrincipalSubgroup K S)

@[elab_as_elim]
theorem induction {P : PartialNarrowClassGroup K S → Prop}
    (h : ∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, P (mk I)) (c : PartialNarrowClassGroup K S) : P c :=
  QuotientGroup.induction_on c h

theorem mk_surjective : Function.Surjective (mk (K := K) (S := S)) :=
  QuotientGroup.mk'_surjective _

@[simp] theorem mk_eq_one_iff {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} :
    mk (S := S) I = 1 ↔ I ∈ partialNarrowPrincipalSubgroup K S := QuotientGroup.eq_one_iff I

@[simp] theorem mk_eq_mk_iff {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} :
    mk (S := S) I = mk (S := S) J ↔ ∃ z ∈ partialNarrowPrincipalSubgroup K S, I * z = J :=
  QuotientGroup.mk'_eq_mk' (partialNarrowPrincipalSubgroup K S)

section Lift

variable {M : Type*} [Monoid M]

/-- **Universal property of `PartialNarrowClassGroup K S`.** -/
noncomputable def lift (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* M)
    (h : partialNarrowPrincipalSubgroup K S ≤ MonoidHom.ker φ) :
    PartialNarrowClassGroup K S →* M :=
  QuotientGroup.lift (partialNarrowPrincipalSubgroup K S) φ h

@[simp] theorem lift_mk (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* M)
    (h : partialNarrowPrincipalSubgroup K S ≤ MonoidHom.ker φ)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : lift φ h (mk I) = φ I :=
  QuotientGroup.lift_mk' _ h I

theorem lift_unique (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* M)
    (h : partialNarrowPrincipalSubgroup K S ≤ MonoidHom.ker φ)
    (ψ : PartialNarrowClassGroup K S →* M) (hψ : ∀ I, ψ (mk I) = φ I) : ψ = lift φ h :=
  MonoidHom.ext fun c ↦ induction (fun I ↦ (hψ I).trans (lift_mk φ h I).symm) c

end Lift

/-- The `S`-narrow ideal class of the principal fractional ideal `(x)` generated by `x : Kˣ`. -/
noncomputable def mkPrincipal : Kˣ →* PartialNarrowClassGroup K S :=
  mk.comp (toPrincipalIdeal (𝓞 K) K)

theorem mkPrincipal_apply (x : Kˣ) :
    mkPrincipal (S := S) x = mk (S := S) (toPrincipalIdeal (𝓞 K) K x) := by
  simp only [mkPrincipal, MonoidHom.comp_apply]

/-- **Unit-scaling triviality criterion for `mkPrincipal`.** -/
@[simp] theorem mkPrincipal_eq_one_iff {x : Kˣ} :
    mkPrincipal (S := S) x = 1 ↔ ∃ w : (𝓞 K)ˣ, IsPositiveOutside S (w • (x : K)) := by
  rw [mkPrincipal_apply, mk_eq_one_iff, mem_partialNarrowPrincipalSubgroup]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hspan : spanSingleton (𝓞 K)⁰ (y : K) = spanSingleton (𝓞 K)⁰ (x : K) := by
      rw [← coe_toPrincipalIdeal y, ← coe_toPrincipalIdeal x, hyx]
    obtain ⟨z, hz⟩ := spanSingleton_eq_spanSingleton.mp hspan
    exact ⟨z⁻¹, by rw [← hz, inv_smul_smul]; exact hy⟩
  · rintro ⟨w, hw⟩
    refine ⟨Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K) w * x, ?_, ?_⟩
    · simpa only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.smul_def,
        Algebra.smul_def] using hw
    · rw [← Units.val_inj, coe_toPrincipalIdeal, coe_toPrincipalIdeal]
      refine spanSingleton_eq_spanSingleton.mpr ⟨w⁻¹, ?_⟩
      simp [Units.smul_def, Algebra.smul_def]

theorem mkPrincipal_eq_one_of_isPositiveOutside {x : Kˣ} (hx : IsPositiveOutside S (x : K)) :
    mkPrincipal (S := S) x = 1 := by
  rw [mkPrincipal_apply, mk_eq_one_iff, mem_partialNarrowPrincipalSubgroup]; exact ⟨x, hx, rfl⟩

@[simp] theorem mkPrincipal_neg (x : Kˣ) :
    mkPrincipal (S := S) (-x) = mkPrincipal (S := S) x := by
  rw [mkPrincipal_apply, mkPrincipal_apply, toPrincipalIdeal_neg]

@[simp] theorem mkPrincipal_sq (x : Kˣ) : mkPrincipal (S := S) x ^ 2 = 1 := by
  rw [← map_pow]
  exact mkPrincipal_eq_one_of_isPositiveOutside
    (mem_positiveOutsideUnits.mp (sq_mem_positiveOutsideUnits S x))

/-! ### 4. Canonical surjection tower, exactness, cardinality, and integral representatives -/

private theorem narrowPrincipalSubgroup_le_ker_mk :
    narrowPrincipalSubgroup K ≤ MonoidHom.ker (mk (K := K) (S := S)) :=
  fun I hI ↦ MonoidHom.mem_ker.mpr ((mk_eq_one_iff (I := I)).mpr
    (narrowPrincipalSubgroup_le_partialNarrowPrincipalSubgroup S hI))

/-- The canonical surjective homomorphism `Cl⁺(K) →* Cl⁺_S(K)`. -/
noncomputable def ofNarrowClassGroup : NarrowClassGroup K →* PartialNarrowClassGroup K S :=
  NarrowClassGroup.lift (mk (K := K) (S := S)) narrowPrincipalSubgroup_le_ker_mk

@[simp] theorem ofNarrowClassGroup_mk (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ofNarrowClassGroup (S := S) (NarrowClassGroup.mk I) = mk (S := S) I :=
  NarrowClassGroup.lift_mk _ _ I

theorem ofNarrowClassGroup_surjective :
    Function.Surjective (ofNarrowClassGroup (K := K) (S := S)) :=
  fun c ↦ induction (fun I ↦ ⟨NarrowClassGroup.mk I, ofNarrowClassGroup_mk I⟩) c

@[simp] theorem ofNarrowClassGroup_mkPrincipal (x : Kˣ) :
    ofNarrowClassGroup (S := S) (NarrowClassGroup.mkPrincipal x) = mkPrincipal (S := S) x := by
  rw [NarrowClassGroup.mkPrincipal_apply, ofNarrowClassGroup_mk, mkPrincipal_apply]

/-- `PartialNarrowClassGroup K S` is finite, as a quotient of `NarrowClassGroup K`. -/
instance instFinite : Finite (PartialNarrowClassGroup K S) :=
  Finite.of_surjective _ (ofNarrowClassGroup_surjective (K := K) (S := S))

private theorem partialNarrowPrincipalSubgroup_le_ker_mk {T : Set (InfinitePlace K)}
    (hST : S ⊆ T) :
    partialNarrowPrincipalSubgroup K S ≤ MonoidHom.ker (mk (K := K) (S := T)) :=
  fun I hI ↦ MonoidHom.mem_ker.mpr ((mk_eq_one_iff (I := I)).mpr
    (partialNarrowPrincipalSubgroup_mono hST hI))

/-- Functorial quotient surjection `Cl⁺_S(K) →* Cl⁺_T(K)` along `S ⊆ T`. -/
noncomputable def mapOfSubset {S T : Set (InfinitePlace K)} (hST : S ⊆ T) :
    PartialNarrowClassGroup K S →* PartialNarrowClassGroup K T :=
  lift (mk (K := K) (S := T)) (partialNarrowPrincipalSubgroup_le_ker_mk hST)

@[simp] theorem mapOfSubset_mk {S T : Set (InfinitePlace K)} (hST : S ⊆ T)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : mapOfSubset hST (mk (S := S) I) = mk (S := T) I :=
  lift_mk _ _ I

theorem mapOfSubset_surjective {S T : Set (InfinitePlace K)} (hST : S ⊆ T) :
    Function.Surjective (mapOfSubset (K := K) hST) :=
  fun c ↦ induction (fun I ↦ ⟨mk I, mapOfSubset_mk hST I⟩) c

@[simp] theorem mapOfSubset_refl (S : Set (InfinitePlace K)) :
    mapOfSubset (K := K) (Set.Subset.refl S) = MonoidHom.id (PartialNarrowClassGroup K S) :=
  (lift_unique _ _ (MonoidHom.id _) fun _ ↦ rfl).symm

theorem mapOfSubset_self (h : S ⊆ S) (c : PartialNarrowClassGroup K S) :
    mapOfSubset h c = c := by
  have heq : h = Set.Subset.refl S := Subsingleton.elim _ _
  rw [heq, mapOfSubset_refl, MonoidHom.id_apply]

theorem mapOfSubset_comp {S T U : Set (InfinitePlace K)} (hST : S ⊆ T) (hTU : T ⊆ U) :
    (mapOfSubset (K := K) hTU).comp (mapOfSubset hST) = mapOfSubset (hST.trans hTU) :=
  lift_unique _ _ _ fun I ↦ by simp

@[simp] theorem mapOfSubset_mapOfSubset {S T U : Set (InfinitePlace K)}
    (hST : S ⊆ T) (hTU : T ⊆ U) (c : PartialNarrowClassGroup K S) :
    mapOfSubset hTU (mapOfSubset hST c) = mapOfSubset (hST.trans hTU) c := by
  rw [← MonoidHom.comp_apply, mapOfSubset_comp]

@[simp] theorem mapOfSubset_ofNarrowClassGroup {S T : Set (InfinitePlace K)} (hST : S ⊆ T)
    (c : NarrowClassGroup K) :
    mapOfSubset hST (ofNarrowClassGroup (S := S) c) = ofNarrowClassGroup (S := T) c :=
  NarrowClassGroup.induction (fun I ↦ by simp) c

@[simp] theorem mapOfSubset_mkPrincipal {S T : Set (InfinitePlace K)} (hST : S ⊆ T) (x : Kˣ) :
    mapOfSubset hST (mkPrincipal (S := S) x) = mkPrincipal (S := T) x := by
  rw [mkPrincipal_apply, mapOfSubset_mk, mkPrincipal_apply]

private theorem partialNarrowPrincipalSubgroup_le_ker_classGroup :
    partialNarrowPrincipalSubgroup K S ≤ MonoidHom.ker (ClassGroup.mk (R := 𝓞 K) K) := by
  rintro _ ⟨x, -, rfl⟩; exact ClassGroup.mk_toPrincipalIdeal x

/-- The forgetful surjective homomorphism `Cl⁺_S(K) →* Cl(K)` onto the ordinary class group. -/
noncomputable def toClassGroup : PartialNarrowClassGroup K S →* ClassGroup (𝓞 K) :=
  lift (ClassGroup.mk (R := 𝓞 K) K) partialNarrowPrincipalSubgroup_le_ker_classGroup

@[simp] theorem toClassGroup_mk (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    toClassGroup (mk (S := S) I) = ClassGroup.mk K I := lift_mk _ _ I

theorem toClassGroup_surjective : Function.Surjective (toClassGroup (K := K) (S := S)) :=
  fun c ↦ ClassGroup.induction (K := K) (P := fun c ↦ ∃ d, toClassGroup (S := S) d = c)
    (fun I ↦ ⟨mk I, toClassGroup_mk I⟩) c

@[simp] theorem toClassGroup_comp_ofNarrowClassGroup :
    (toClassGroup (K := K) (S := S)).comp ofNarrowClassGroup = NarrowClassGroup.toClassGroup :=
  MonoidHom.ext fun c ↦ NarrowClassGroup.induction (fun I ↦ by simp) c

@[simp] theorem toClassGroup_ofNarrowClassGroup (c : NarrowClassGroup K) :
    toClassGroup (ofNarrowClassGroup (S := S) c) = NarrowClassGroup.toClassGroup c := by
  rw [← MonoidHom.comp_apply, toClassGroup_comp_ofNarrowClassGroup]

@[simp] theorem toClassGroup_mapOfSubset {S T : Set (InfinitePlace K)} (hST : S ⊆ T)
    (c : PartialNarrowClassGroup K S) : toClassGroup (mapOfSubset hST c) = toClassGroup c :=
  induction (fun I ↦ by simp) c

@[simp] theorem toClassGroup_mkPrincipal (x : Kˣ) : toClassGroup (mkPrincipal (S := S) x) = 1 := by
  rw [mkPrincipal_apply, toClassGroup_mk]; exact ClassGroup.mk_toPrincipalIdeal x

/-- **Exactness of `Kˣ → Cl⁺_S(K) → Cl(K) → 1`.** -/
theorem toClassGroup_ker :
    MonoidHom.ker (toClassGroup (K := K) (S := S)) = (mkPrincipal (K := K) (S := S)).range := by
  have hker : MonoidHom.ker (toClassGroup (K := K) (S := S)) =
      Subgroup.map mk (MonoidHom.ker (ClassGroup.mk (R := 𝓞 K) K)) :=
    QuotientGroup.ker_lift (partialNarrowPrincipalSubgroup K S) (ClassGroup.mk (R := 𝓞 K) K)
      partialNarrowPrincipalSubgroup_le_ker_classGroup
  have hcg : MonoidHom.ker (ClassGroup.mk (R := 𝓞 K) K) = (toPrincipalIdeal (𝓞 K) K).range := by
    ext I; rw [MonoidHom.mem_ker, ClassGroup.mk_eq_one_iff_exists]; rfl
  have hdef : mkPrincipal (K := K) (S := S) = mk.comp (toPrincipalIdeal (𝓞 K) K) :=
    MonoidHom.ext fun x ↦ mkPrincipal_apply x
  rw [hker, hcg, hdef, MonoidHom.range_comp]

@[grind →] theorem sq_eq_one_of_mem_ker_toClassGroup {c : PartialNarrowClassGroup K S}
    (hc : c ∈ MonoidHom.ker (toClassGroup (K := K) (S := S))) : c ^ 2 = 1 := by
  rw [toClassGroup_ker] at hc; obtain ⟨x, rfl⟩ := hc; exact mkPrincipal_sq x

theorem isPGroup_two_ker_toClassGroup :
    IsPGroup 2 (MonoidHom.ker (toClassGroup (K := K) (S := S))) :=
  fun g ↦ ⟨1, Subtype.ext <| by
    rw [pow_one, SubmonoidClass.coe_pow, OneMemClass.coe_one]
    exact sq_eq_one_of_mem_ker_toClassGroup g.2⟩

theorem card_dvd_of_subset {S T : Set (InfinitePlace K)} (hST : S ⊆ T) :
    Nat.card (PartialNarrowClassGroup K T) ∣ Nat.card (PartialNarrowClassGroup K S) := by
  refine ⟨Nat.card (MonoidHom.ker (mapOfSubset (K := K) hST)), ?_⟩
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (MonoidHom.ker (mapOfSubset (K := K) hST)),
    Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective _ (mapOfSubset_surjective hST)).toEquiv]

theorem card_dvd_card_narrowClassGroup :
    Nat.card (PartialNarrowClassGroup K S) ∣ Nat.card (NarrowClassGroup K) := by
  refine ⟨Nat.card (MonoidHom.ker (ofNarrowClassGroup (K := K) (S := S))), ?_⟩
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
      (MonoidHom.ker (ofNarrowClassGroup (K := K) (S := S))),
    Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective _ ofNarrowClassGroup_surjective).toEquiv]

/-- **Single-place exemption has kernel of order at most `2`.** -/
theorem card_ker_mapOfSubset_insert_le_two (S : Set (InfinitePlace K)) (w₀ : InfinitePlace K) :
    Nat.card (MonoidHom.ker (mapOfSubset (K := K) (Set.subset_insert w₀ S))) ≤ 2 := by
  classical
  let K₀ := MonoidHom.ker (mapOfSubset (K := K) (Set.subset_insert w₀ S))
  have hker_rep : ∀ c ∈ K₀,
      ∃ x : Kˣ, IsPositiveOutside (insert w₀ S) (x : K) ∧ mkPrincipal (S := S) x = c := by
    intro c hc; refine induction (fun I hI ↦ ?_) c hc
    rw [MonoidHom.mem_ker, mapOfSubset_mk, mk_eq_one_iff, mem_partialNarrowPrincipalSubgroup] at hI
    obtain ⟨x, hx, rfl⟩ := hI; exact ⟨x, hx, (mkPrincipal_apply x).symm⟩
  have hpair_eq : ∀ a b : K₀, a ≠ 1 → b ≠ 1 → a = b := by
    intro a b ha1 hb1
    obtain ⟨x, hx, hxa⟩ := hker_rep a.1 a.2
    obtain ⟨y, hy, hyb⟩ := hker_rep b.1 b.2
    have hnx : ¬ IsPositiveOutside S (x : K) := fun hxs ↦ ha1 <| Subtype.ext <| by
      rw [← hxa, mkPrincipal_eq_one_of_isPositiveOutside hxs]; rfl
    have hny : ¬ IsPositiveOutside S (y : K) := fun hys ↦ hb1 <| Subtype.ext <| by
      rw [← hyb, mkPrincipal_eq_one_of_isPositiveOutside hys]; rfl
    have hxy : IsPositiveOutside S ((x * y : Kˣ) : K) := by
      rw [Units.val_mul]
      exact isPositiveOutside_mul_of_insert_of_not x.ne_zero y.ne_zero hx hy hnx hny
    have hmul1 : mkPrincipal (S := S) x * mkPrincipal (S := S) y = 1 := by
      rw [← map_mul]; exact mkPrincipal_eq_one_of_isPositiveOutside hxy
    have hyinv : (mkPrincipal (S := S) y)⁻¹ = mkPrincipal (S := S) y :=
      inv_eq_iff_mul_eq_one.mpr (by rw [← sq]; exact mkPrincipal_sq y)
    apply Subtype.ext; rw [← hxa, ← hyb, ← hyinv]; exact eq_inv_iff_mul_eq_one.mpr hmul1
  let instFin : Fintype K₀ := Fintype.ofFinite K₀
  rw [Nat.card_eq_fintype_card]
  by_cases hsub : Subsingleton K₀
  · exact (Fintype.card_le_one_iff_subsingleton.mpr hsub).trans (by norm_num)
  · have : Nontrivial K₀ := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨g, hg⟩ := exists_ne (1 : K₀)
    have huniv : (Finset.univ : Finset K₀) ⊆ {1, g} := fun z _ ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr fun hz1 ↦ hpair_eq z g hz1 hg
    exact (Finset.card_le_card huniv).trans (Finset.card_insert_le 1 {g})

theorem card_le_two_mul_card_insert (S : Set (InfinitePlace K)) (w₀ : InfinitePlace K) :
    Nat.card (PartialNarrowClassGroup K S) ≤
      2 * Nat.card (PartialNarrowClassGroup K (insert w₀ S)) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
      (MonoidHom.ker (mapOfSubset (K := K) (Set.subset_insert w₀ S))),
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
      (mapOfSubset_surjective (Set.subset_insert w₀ S))).toEquiv, mul_comm]
  exact Nat.mul_le_mul_right _ (card_ker_mapOfSubset_insert_le_two S w₀)

theorem card_eq_card_classGroup_mul_card_ker :
    Nat.card (PartialNarrowClassGroup K S) =
      Nat.card (ClassGroup (𝓞 K)) * Nat.card (MonoidHom.ker (toClassGroup (K := K) (S := S))) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
      (MonoidHom.ker (toClassGroup (K := K) (S := S))),
    Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective _ toClassGroup_surjective).toEquiv]

/-- **The order of `PartialNarrowClassGroup K S` is `Nat.card (ClassGroup (𝓞 K)) * 2 ^ k`.** -/
theorem exists_card_eq_card_classGroup_mul_two_pow :
    ∃ k : ℕ, Nat.card (PartialNarrowClassGroup K S) = Nat.card (ClassGroup (𝓞 K)) * 2 ^ k := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (isPGroup_two_ker_toClassGroup (K := K) (S := S))
  exact ⟨k, by rw [card_eq_card_classGroup_mul_card_ker, hk]⟩

theorem classNumber_dvd_card :
    NumberField.classNumber K ∣ Nat.card (PartialNarrowClassGroup K S) := by
  rw [NumberField.classNumber, ← Nat.card_eq_fintype_card, card_eq_card_classGroup_mul_card_ker]
  exact dvd_mul_right _ _

/-! #### Classes of nonzero integral ideals (`mk0`) -/

/-- The `S`-narrow ideal class of a nonzero integral ideal `I : (Ideal (𝓞 K))⁰`. -/
noncomputable def mk0 : (Ideal (𝓞 K))⁰ →* PartialNarrowClassGroup K S :=
  mk.comp (FractionalIdeal.mk0 K)

@[simp] theorem mk_mk0 (I : (Ideal (𝓞 K))⁰) :
    mk (S := S) (FractionalIdeal.mk0 K I) = mk0 (S := S) I := by
  simp only [mk0, MonoidHom.comp_apply]

@[simp] theorem ofNarrowClassGroup_mk0 (I : (Ideal (𝓞 K))⁰) :
    ofNarrowClassGroup (S := S) (NarrowClassGroup.mk0 I) = mk0 (S := S) I := by
  rw [← NarrowClassGroup.mk_mk0, ofNarrowClassGroup_mk, mk_mk0]

@[simp] theorem mapOfSubset_mk0 {S T : Set (InfinitePlace K)} (hST : S ⊆ T) (I : (Ideal (𝓞 K))⁰) :
    mapOfSubset hST (mk0 (S := S) I) = mk0 (S := T) I := by
  rw [← mk_mk0, mapOfSubset_mk, mk_mk0]

@[simp] theorem toClassGroup_mk0 (I : (Ideal (𝓞 K))⁰) :
    toClassGroup (mk0 (S := S) I) = ClassGroup.mk0 I := by
  rw [← mk_mk0, toClassGroup_mk, ClassGroup.mk_mk0]

/-- **Every `S`-narrow ideal class is represented by a nonzero integral ideal of `𝓞 K`.** -/
theorem mk0_surjective : Function.Surjective (mk0 : (Ideal (𝓞 K))⁰ → PartialNarrowClassGroup K S) :=
  fun c ↦ by
    obtain ⟨d, rfl⟩ := ofNarrowClassGroup_surjective (K := K) (S := S) c
    obtain ⟨I, rfl⟩ := NarrowClassGroup.mk0_surjective d
    exact ⟨I, (ofNarrowClassGroup_mk0 I).symm⟩

@[simp] theorem mk0_eq_one_iff {I : (Ideal (𝓞 K))⁰} :
    mk0 (S := S) I = 1 ↔ ∃ a : 𝓞 K, a ≠ 0 ∧ IsPositiveOutside S (a : K) ∧
      (I : Ideal (𝓞 K)) = Ideal.span {a} := by
  constructor
  · intro h
    rw [← mk_mk0, mk_eq_one_iff, mem_partialNarrowPrincipalSubgroup] at h
    obtain ⟨x, hxpos, hx⟩ := h
    have hxmem : (x : K) ∈ ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← FractionalIdeal.coe_mk0, ← hx, coe_toPrincipalIdeal]
      exact mem_spanSingleton_self (𝓞 K)⁰ (x : K)
    obtain ⟨a, -, ha⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hxmem
    have ha' : (a : K) = (x : K) := ha
    have ha0 : a ≠ 0 := fun ha0 ↦ x.ne_zero (by rw [← ha, ha0, map_zero])
    have hspan : ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
        ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [FractionalIdeal.coeIdeal_span_singleton, ha]
      simpa only [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0] using (congrArg Units.val hx).symm
    exact ⟨a, ha0, by rw [ha']; exact hxpos, FractionalIdeal.coeIdeal_injective hspan⟩
  · rintro ⟨a, ha, hpos, hI⟩
    rw [← mk_mk0, mk_eq_one_iff, mem_partialNarrowPrincipalSubgroup]
    refine ⟨Units.mk0 (a : K) (RingOfIntegers.coe_ne_zero_iff.mpr ha), hpos, Units.ext ?_⟩
    rw [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, hI, FractionalIdeal.coeIdeal_span_singleton]
    rfl

/-! ### 5. Boundary isomorphisms and the sign-flip collapse theorem -/

private theorem partialNarrowPrincipalSubgroup_empty_le_ker :
    partialNarrowPrincipalSubgroup K ∅ ≤ MonoidHom.ker (NarrowClassGroup.mk (K := K)) := by
  rw [partialNarrowPrincipalSubgroup_empty]
  exact fun I hI ↦ MonoidHom.mem_ker.mpr (NarrowClassGroup.mk_eq_one_iff.mpr hI)

/-- **Boundary isomorphism at `S = ∅`.** `PartialNarrowClassGroup K ∅ ≃* NarrowClassGroup K`. -/
noncomputable def equivNarrowClassGroupEmpty :
    PartialNarrowClassGroup K ∅ ≃* NarrowClassGroup K where
  toFun := lift (S := ∅) (NarrowClassGroup.mk (K := K)) partialNarrowPrincipalSubgroup_empty_le_ker
  invFun := ofNarrowClassGroup (K := K) (S := ∅)
  left_inv c := induction (fun I ↦ by simp) c
  right_inv c := NarrowClassGroup.induction (fun I ↦ by simp) c
  map_mul' := map_mul _

@[simp] theorem equivNarrowClassGroupEmpty_mk (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    equivNarrowClassGroupEmpty (mk (K := K) (S := ∅) I) = NarrowClassGroup.mk I := by
  simp only [equivNarrowClassGroupEmpty]
  exact lift_mk (S := ∅) (NarrowClassGroup.mk (K := K))
    partialNarrowPrincipalSubgroup_empty_le_ker I

@[simp] theorem equivNarrowClassGroupEmpty_symm_apply (c : NarrowClassGroup K) :
    equivNarrowClassGroupEmpty.symm c = ofNarrowClassGroup (K := K) (S := ∅) c := by
  simp only [equivNarrowClassGroupEmpty]; rfl

theorem toClassGroup_injective_of_eq_range
    (hS : partialNarrowPrincipalSubgroup K S = (toPrincipalIdeal (𝓞 K) K).range) :
    Function.Injective (toClassGroup (K := K) (S := S)) := by
  rw [← MonoidHom.ker_eq_bot_iff, toClassGroup_ker, Subgroup.eq_bot_iff_forall]
  intro c hc; obtain ⟨x, rfl⟩ := hc; rw [mkPrincipal_apply, mk_eq_one_iff, hS]; exact ⟨x, rfl⟩

/-- Multiplicative isomorphism `PartialNarrowClassGroup K S ≃* ClassGroup (𝓞 K)` whenever
`partialNarrowPrincipalSubgroup K S = (toPrincipalIdeal (𝓞 K) K).range`. -/
noncomputable def toClassGroupMulEquivOfEqRange
    (hS : partialNarrowPrincipalSubgroup K S = (toPrincipalIdeal (𝓞 K) K).range) :
    PartialNarrowClassGroup K S ≃* ClassGroup (𝓞 K) :=
  MulEquiv.ofBijective (toClassGroup (K := K) (S := S))
    ⟨toClassGroup_injective_of_eq_range hS, toClassGroup_surjective⟩

@[simp] theorem toClassGroupMulEquivOfEqRange_apply
    (hS : partialNarrowPrincipalSubgroup K S = (toPrincipalIdeal (𝓞 K) K).range)
    (c : PartialNarrowClassGroup K S) :
    toClassGroupMulEquivOfEqRange hS c = toClassGroup c := by
  simp only [toClassGroupMulEquivOfEqRange]; exact MulEquiv.ofBijective_apply _ _ c

/-- Whenever `S` contains all real infinite places of `K`,
`PartialNarrowClassGroup K S ≃* ClassGroup (𝓞 K)`. -/
noncomputable def equivClassGroupOfForallIsRealMem {S : Set (InfinitePlace K)}
    (hS : ∀ w : InfinitePlace K, w.IsReal → w ∈ S) :
    PartialNarrowClassGroup K S ≃* ClassGroup (𝓞 K) :=
  toClassGroupMulEquivOfEqRange (partialNarrowPrincipalSubgroup_eq_range_of_forall_isReal_mem hS)

@[simp] theorem equivClassGroupOfForallIsRealMem_apply {S : Set (InfinitePlace K)}
    (hS : ∀ w : InfinitePlace K, w.IsReal → w ∈ S) (c : PartialNarrowClassGroup K S) :
    equivClassGroupOfForallIsRealMem hS c = toClassGroup c := by
  simp only [equivClassGroupOfForallIsRealMem, toClassGroupMulEquivOfEqRange_apply]

/-- **Boundary isomorphism at `S = Set.univ`.**
`PartialNarrowClassGroup K Set.univ ≃* ClassGroup (𝓞 K)`. -/
noncomputable def equivClassGroupUniv :
    PartialNarrowClassGroup K Set.univ ≃* ClassGroup (𝓞 K) :=
  equivClassGroupOfForallIsRealMem fun w _ ↦ Set.mem_univ w

@[simp] theorem equivClassGroupUniv_apply (c : PartialNarrowClassGroup K Set.univ) :
    equivClassGroupUniv c = toClassGroup c := by
  simp only [equivClassGroupUniv, equivClassGroupOfForallIsRealMem_apply]

/-- Over a totally complex number field, `PartialNarrowClassGroup K S ≃* ClassGroup (𝓞 K)`. -/
noncomputable def equivClassGroupOfIsTotallyComplex [IsTotallyComplex K]
    (S : Set (InfinitePlace K)) : PartialNarrowClassGroup K S ≃* ClassGroup (𝓞 K) :=
  equivClassGroupOfForallIsRealMem fun w hw ↦ (not_isReal_of_isTotallyComplex w hw).elim

@[simp] theorem equivClassGroupOfIsTotallyComplex_apply [IsTotallyComplex K]
    (S : Set (InfinitePlace K)) (c : PartialNarrowClassGroup K S) :
    equivClassGroupOfIsTotallyComplex S c = toClassGroup c := by
  simp only [equivClassGroupOfIsTotallyComplex, equivClassGroupOfForallIsRealMem_apply]

/-- **Sign-flip collapse isomorphism.** Whenever `{w : InfinitePlace K | w.IsReal ∧ w ∉ S}` is a
subsingleton, `PartialNarrowClassGroup K S ≃* ClassGroup (𝓞 K)`. -/
noncomputable def toClassGroupMulEquivOfSubsingleton
    [Subsingleton {w : InfinitePlace K | w.IsReal ∧ w ∉ S}] :
    PartialNarrowClassGroup K S ≃* ClassGroup (𝓞 K) :=
  toClassGroupMulEquivOfEqRange (partialNarrowPrincipalSubgroup_eq_range_of_subsingleton S)

@[simp] theorem toClassGroupMulEquivOfSubsingleton_apply
    [Subsingleton {w : InfinitePlace K | w.IsReal ∧ w ∉ S}] (c : PartialNarrowClassGroup K S) :
    toClassGroupMulEquivOfSubsingleton c = toClassGroup c := by
  simp only [toClassGroupMulEquivOfSubsingleton, toClassGroupMulEquivOfEqRange_apply]

@[simp] theorem toClassGroupMulEquivOfSubsingleton_symm_mk
    [Subsingleton {w : InfinitePlace K | w.IsReal ∧ w ∉ S}] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (toClassGroupMulEquivOfSubsingleton (K := K) (S := S)).symm (ClassGroup.mk K I) =
      mk (S := S) I := by
  apply (toClassGroupMulEquivOfSubsingleton (K := K) (S := S)).injective
  rw [MulEquiv.apply_symm_apply, toClassGroupMulEquivOfSubsingleton_apply, toClassGroup_mk]

theorem card_eq_classNumber_of_subsingleton
    [Subsingleton {w : InfinitePlace K | w.IsReal ∧ w ∉ S}] :
    Nat.card (PartialNarrowClassGroup K S) = NumberField.classNumber K := by
  rw [Nat.card_congr (toClassGroupMulEquivOfSubsingleton (K := K) (S := S)).toEquiv,
    NumberField.classNumber, Nat.card_eq_fintype_card]

/-! #### Specialization to real quadratic single-place exemption -/

theorem card_infinitePlace_eq_two_of_isTotallyReal [IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) : Fintype.card (InfinitePlace K) = 2 := by
  classical
  have hsum := card_add_two_mul_card_eq_rank K
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, hdeg] at hsum
  have heq : nrRealPlaces K = Fintype.card (InfinitePlace K) := by
    rw [nrRealPlaces, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.subtypeUnivEquiv IsTotallyReal.isReal), Nat.card_eq_fintype_card]
  omega

theorem subsingleton_isReal_notMem_singleton_of_isTotallyReal [IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) (w₀ : InfinitePlace K) :
    Subsingleton {w : InfinitePlace K | w.IsReal ∧ w ∉ ({w₀} : Set (InfinitePlace K))} := by
  classical
  have hcard := card_infinitePlace_eq_two_of_isTotallyReal hdeg
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  by_contra hab
  have ha0 : a.1 ≠ w₀ := by simpa only [Set.mem_singleton_iff] using a.2.2
  have hb0 : b.1 ≠ w₀ := by simpa only [Set.mem_singleton_iff] using b.2.2
  have hsub : ({w₀, a.1, b.1} : Finset (InfinitePlace K)).card ≤
      Fintype.card (InfinitePlace K) := Finset.card_le_univ _
  have hc3 : ({w₀, a.1, b.1} : Finset (InfinitePlace K)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hab]; simp [ha0.symm, hb0.symm]
  omega

/-- **Real quadratic single-place exemption collapse.** For any totally real quadratic field `K`
(`Module.finrank ℚ K = 2`) and `w₀ : InfinitePlace K`,
`PartialNarrowClassGroup K {w₀} ≃* ClassGroup (𝓞 K)`. -/
noncomputable def equivClassGroupSingletonOfIsTotallyReal [IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) (w₀ : InfinitePlace K) :
    PartialNarrowClassGroup K {w₀} ≃* ClassGroup (𝓞 K) :=
  let instSub := subsingleton_isReal_notMem_singleton_of_isTotallyReal hdeg w₀
  @toClassGroupMulEquivOfSubsingleton K _ _ {w₀} instSub

@[simp] theorem equivClassGroupSingletonOfIsTotallyReal_apply [IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) (w₀ : InfinitePlace K) (c : PartialNarrowClassGroup K {w₀}) :
    equivClassGroupSingletonOfIsTotallyReal hdeg w₀ c = toClassGroup c := by
  simp only [equivClassGroupSingletonOfIsTotallyReal, toClassGroupMulEquivOfSubsingleton_apply]

theorem card_singleton_eq_classNumber_of_isTotallyReal [IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) (w₀ : InfinitePlace K) :
    Nat.card (PartialNarrowClassGroup K {w₀}) = NumberField.classNumber K := by
  have := subsingleton_isReal_notMem_singleton_of_isTotallyReal hdeg w₀
  exact card_eq_classNumber_of_subsingleton

/-! ### 6. Odd narrow/ordinary class numbers and triviality of the elementary `2`-quotient -/

theorem subsingleton_twoQuotient_of_odd_card
    (hodd : Odd (Nat.card (PartialNarrowClassGroup K S))) :
    Subsingleton (TauCeti.ElementaryTwoQuotient (PartialNarrowClassGroup K S)) :=
  (Nat.card_eq_one_iff_unique.mp
    (TauCeti.card_elementaryTwoQuotient_of_odd_card (PartialNarrowClassGroup K S) hodd)).1

theorem isSquare_of_odd_card (hodd : Odd (Nat.card (PartialNarrowClassGroup K S)))
    (c : PartialNarrowClassGroup K S) : IsSquare c := by
  have := subsingleton_twoQuotient_of_odd_card hodd
  exact (TauCeti.elementaryTwoQuotientMk_eq_zero_iff c).mp (Subsingleton.elim _ _)

theorem odd_card_of_odd_card_narrowClassGroup (hodd : Odd (Nat.card (NarrowClassGroup K))) :
    Odd (Nat.card (PartialNarrowClassGroup K S)) :=
  hodd.of_dvd_nat card_dvd_card_narrowClassGroup

/-- **When `NarrowClassGroup K` has odd order, every element of `PartialNarrowClassGroup K S` is a
square.** -/
theorem isSquare_of_odd_card_narrowClassGroup
    (hodd : Odd (Nat.card (NarrowClassGroup K))) (c : PartialNarrowClassGroup K S) :
    IsSquare c :=
  isSquare_of_odd_card (odd_card_of_odd_card_narrowClassGroup hodd) c

/-- **When `NarrowClassGroup K` has odd order, the maximal elementary `2`-quotient of
`PartialNarrowClassGroup K S` is trivial.** -/
theorem subsingleton_twoQuotient_of_odd_card_narrowClassGroup
    (hodd : Odd (Nat.card (NarrowClassGroup K))) :
    Subsingleton (TauCeti.ElementaryTwoQuotient (PartialNarrowClassGroup K S)) :=
  subsingleton_twoQuotient_of_odd_card (odd_card_of_odd_card_narrowClassGroup hodd)

theorem odd_card_of_subsingleton_odd_classNumber
    [Subsingleton {w : InfinitePlace K | w.IsReal ∧ w ∉ S}]
    (hodd : Odd (NumberField.classNumber K)) :
    Odd (Nat.card (PartialNarrowClassGroup K S)) := by
  rwa [card_eq_classNumber_of_subsingleton]

/-- **When at most one real place lies outside `S` and `NumberField.classNumber K` is odd, every
element of `PartialNarrowClassGroup K S` is a square.** -/
theorem isSquare_of_subsingleton_odd_classNumber
    [Subsingleton {w : InfinitePlace K | w.IsReal ∧ w ∉ S}]
    (hodd : Odd (NumberField.classNumber K)) (c : PartialNarrowClassGroup K S) :
    IsSquare c :=
  isSquare_of_odd_card (odd_card_of_subsingleton_odd_classNumber hodd) c

/-- **When at most one real place lies outside `S` and `NumberField.classNumber K` is odd, the
maximal elementary `2`-quotient of `PartialNarrowClassGroup K S` is trivial.** -/
theorem subsingleton_twoQuotient_of_subsingleton_odd_classNumber
    [Subsingleton {w : InfinitePlace K | w.IsReal ∧ w ∉ S}]
    (hodd : Odd (NumberField.classNumber K)) :
    Subsingleton (TauCeti.ElementaryTwoQuotient (PartialNarrowClassGroup K S)) :=
  subsingleton_twoQuotient_of_odd_card (odd_card_of_subsingleton_odd_classNumber hodd)

end PartialNarrowClassGroup

/-! ### 7. Concrete non-vacuity and separation witnesses on $\mathbb{Q}(\sqrt{3})$ -/

section SqrtThreeWitnesses

open Polynomial

private theorem isTotallyReal_adjoinRoot_sqrt_three :
    IsTotallyReal (AdjoinRoot (X ^ 2 - C (3 : ℚ))) := by
  obtain ⟨θ, hmin, hgen⟩ := TauCeti.NumberField.exists_minpoly_eq_X_sq_sub_three_and_adjoin_eq_top
  exact isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen (by norm_num)

private theorem finrank_adjoinRoot_sqrt_three :
    Module.finrank ℚ (AdjoinRoot (X ^ 2 - C (3 : ℚ))) = 2 := by
  have hmon : (X ^ 2 - C (3 : ℚ)).Monic := by monicity!
  rw [(AdjoinRoot.powerBasis' hmon).finrank, AdjoinRoot.powerBasis'_dim]
  compute_degree!

/-- Over $K = \mathbb{Q}(\sqrt{3})$, modeled by `AdjoinRoot (X ^ 2 - C (3 : ℚ))`,
`PartialNarrowClassGroup K {w₀} ≃* ClassGroup (𝓞 K)` for every `w₀ : InfinitePlace K`. -/
noncomputable def equivClassGroupSingletonAdjoinRootSqrtThree
    (w₀ : InfinitePlace (AdjoinRoot (X ^ 2 - C (3 : ℚ)))) :
    PartialNarrowClassGroup (AdjoinRoot (X ^ 2 - C (3 : ℚ))) {w₀} ≃*
      ClassGroup (𝓞 (AdjoinRoot (X ^ 2 - C (3 : ℚ)))) :=
  @PartialNarrowClassGroup.equivClassGroupSingletonOfIsTotallyReal
    (AdjoinRoot (X ^ 2 - C (3 : ℚ))) _ _ isTotallyReal_adjoinRoot_sqrt_three
    finrank_adjoinRoot_sqrt_three w₀

@[simp] theorem equivClassGroupSingletonAdjoinRootSqrtThree_apply
    (w₀ : InfinitePlace (AdjoinRoot (X ^ 2 - C (3 : ℚ))))
    (c : PartialNarrowClassGroup (AdjoinRoot (X ^ 2 - C (3 : ℚ))) {w₀}) :
    equivClassGroupSingletonAdjoinRootSqrtThree w₀ c = PartialNarrowClassGroup.toClassGroup c := by
  simp only [equivClassGroupSingletonAdjoinRootSqrtThree]
  exact @PartialNarrowClassGroup.equivClassGroupSingletonOfIsTotallyReal_apply
    (AdjoinRoot (X ^ 2 - C (3 : ℚ))) _ _ isTotallyReal_adjoinRoot_sqrt_three
    finrank_adjoinRoot_sqrt_three w₀ c

/-- Over $K = \mathbb{Q}(\sqrt{3})$, `PartialNarrowClassGroup K {w₀}` has cardinality `1`. -/
theorem card_partialNarrowClassGroup_singleton_adjoinRoot_sqrt_three
    (w₀ : InfinitePlace (AdjoinRoot (X ^ 2 - C (3 : ℚ)))) :
    Nat.card (PartialNarrowClassGroup (AdjoinRoot (X ^ 2 - C (3 : ℚ))) {w₀}) = 1 := by
  rw [Nat.card_congr (equivClassGroupSingletonAdjoinRootSqrtThree w₀).toEquiv,
    Nat.card_eq_fintype_card, ← NumberField.classNumber,
    TauCeti.NumberField.classNumber_adjoinRoot_sqrt_three_eq_one]

/-- Over $K = \mathbb{Q}(\sqrt{3})$, `PartialNarrowClassGroup K {w₀}` is a `Subsingleton`. -/
theorem subsingleton_partialNarrowClassGroup_singleton_adjoinRoot_sqrt_three
    (w₀ : InfinitePlace (AdjoinRoot (X ^ 2 - C (3 : ℚ)))) :
    Subsingleton (PartialNarrowClassGroup (AdjoinRoot (X ^ 2 - C (3 : ℚ))) {w₀}) :=
  (Nat.card_eq_one_iff_unique.mp
    (card_partialNarrowClassGroup_singleton_adjoinRoot_sqrt_three w₀)).1

/-- Over $K = \mathbb{Q}(\sqrt{3})$, `PartialNarrowClassGroup K ∅` is `Nontrivial` because the
integer units of $\mathbb{Z}[\sqrt{3}]$ fail to realize all real sign patterns. -/
theorem nontrivial_partialNarrowClassGroup_empty_adjoinRoot_sqrt_three :
    Nontrivial (PartialNarrowClassGroup (AdjoinRoot (X ^ 2 - C (3 : ℚ))) ∅) := by
  have hnot_inj : ¬ Function.Injective (NarrowClassGroup.toClassGroup
      (K := AdjoinRoot (X ^ 2 - C (3 : ℚ)))) := by
    rw [TauCeti.NumberField.NarrowClassGroup.toClassGroup_injective_iff_unitSignature_surjective]
    exact TauCeti.NumberField.Sqrt3.not_surjective_unitSignature_adjoinRoot
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have : Subsingleton (NarrowClassGroup (AdjoinRoot (X ^ 2 - C (3 : ℚ)))) :=
    PartialNarrowClassGroup.equivNarrowClassGroupEmpty.symm.subsingleton
  exact hnot_inj (Function.injective_of_subsingleton _)

/-- Over $K = \mathbb{Q}(\sqrt{3})$, `PartialNarrowClassGroup K ∅` has exact cardinality `2`,
strictly separating `S = ∅` (`Nat.card = 2`) from `S = {w₀}` (`Nat.card = 1`). -/
theorem card_partialNarrowClassGroup_empty_adjoinRoot_sqrt_three :
    Nat.card (PartialNarrowClassGroup (AdjoinRoot (X ^ 2 - C (3 : ℚ))) ∅) = 2 := by
  have := nontrivial_partialNarrowClassGroup_empty_adjoinRoot_sqrt_three
  have hgt1 : 1 < Nat.card (PartialNarrowClassGroup (AdjoinRoot (X ^ 2 - C (3 : ℚ))) ∅) :=
    Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace (AdjoinRoot (X ^ 2 - C (3 : ℚ)))))
  have hle2 : Nat.card (PartialNarrowClassGroup (AdjoinRoot (X ^ 2 - C (3 : ℚ))) ∅) ≤ 2 := by
    have h := PartialNarrowClassGroup.card_le_two_mul_card_insert
      (K := AdjoinRoot (X ^ 2 - C (3 : ℚ))) ∅ w₀
    have hins : (insert w₀ (∅ : Set (InfinitePlace (AdjoinRoot (X ^ 2 - C (3 : ℚ)))))) = {w₀} :=
      Set.ext fun w ↦ by simp
    rwa [hins, card_partialNarrowClassGroup_singleton_adjoinRoot_sqrt_three w₀, mul_one] at h
  omega

end SqrtThreeWitnesses

end NumberField

end
