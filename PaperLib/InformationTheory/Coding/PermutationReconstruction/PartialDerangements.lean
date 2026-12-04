module

public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Partial Derangements and Depth-2 Bonferroni Bounds

Given a finite type $\alpha$ and a subset $K \subseteq \alpha$, a *partial derangement* with
respect to $K$ is a permutation $\sigma \in \mathrm{Perm}(\alpha)$ having no fixed points inside
$K$, i.e., $\sigma(x) \neq x$ for every $x \in K$. This module develops the finite enumeration
theory of partial derangements together with single-edge, double-edge, and depth-$2$ Bonferroni
upper bounds for partial derangements avoiding prescribed values on a subset $T \subseteq K$:

1. **Partial derangements on finite types**: Over a finite type $\alpha$, we define
   `PaperLib.InformationTheory.Coding.partialDerangements`, characterize membership and boundary
   cases ($K = \emptyset$ and $K = \alpha$), prove antitonicity in $K$, and construct the
   conjugation equivalence `PaperLib.InformationTheory.Coding.partialDerangementsCongr` induced by
   a bijection $e : \alpha \simeq \beta$.
2. **Numerical enumerator and fiberwise cardinality formula**: We define
   `PaperLib.InformationTheory.Coding.numPartialDerangements` via the binomial-derangement sum
   $\sum_{j=0}^{m-k} \binom{m-k}{j} d_{m-j}$ for $k \le m$, prove the exact cardinality formula
   `PaperLib.InformationTheory.Coding.card_partialDerangements` by partitioning
   `partialDerangements K` according to the fixed-point subset $J \subseteq K^{\mathsf{c}}$ and
   restricting to derangements of $\{x : \alpha \mid x \notin J\}$, and deduce evaluations at
   $k = m$, $k = 0$, $m = a + 1$, $m = a + 2$, and antitonicity in $k$.
3. **Single-edge, double-edge, and depth-$2$ Bonferroni bounds**: We establish the exact
   single-edge fiber count
   `PaperLib.InformationTheory.Coding.card_filter_apply_eq_partialDerangements` for distinct
   $x, y \in K$, the universal double-edge fiber upper bound
   `PaperLib.InformationTheory.Coding.card_filter_apply_eq_pair_partialDerangements_le` for
   $x_1 \neq x_2$ and $y_1 \neq y_2$, the additive single-subset depth-$2$ Bonferroni inequality
   `PaperLib.InformationTheory.Coding.card_filter_forall_apply_ne_add_mul_le`, the full depth-$2$
   Bonferroni bound
   `PaperLib.InformationTheory.Coding.card_filter_forall_apply_ne_le_bonferroniFull` over all
   $0 \le t \le s$, and the $t \le 3$-capped specialization
   `PaperLib.InformationTheory.Coding.card_filter_forall_apply_ne_le_bonferroniPartialDerangements`
   for avoiding an injective fixed-point-free target map $g : T \to K$ on $T \subseteq K$.

## Main declarations

- `PaperLib.InformationTheory.Coding.partialDerangements`,
  `PaperLib.InformationTheory.Coding.partialDerangements_def`,
  `PaperLib.InformationTheory.Coding.mem_partialDerangements`,
  `PaperLib.InformationTheory.Coding.partialDerangements_empty`,
  `PaperLib.InformationTheory.Coding.coe_partialDerangements_univ`,
  `PaperLib.InformationTheory.Coding.card_partialDerangements_univ`,
  `PaperLib.InformationTheory.Coding.partialDerangements_anti`: finset of permutations moving every
  element of $K$, boundary evaluations, and subset antitonicity.
- `PaperLib.InformationTheory.Coding.partialDerangementsCongr`,
  `PaperLib.InformationTheory.Coding.partialDerangementsCongr_apply`,
  `PaperLib.InformationTheory.Coding.partialDerangementsCongr_symm_apply`,
  `PaperLib.InformationTheory.Coding.card_partialDerangements_map`: transport of partial
  derangements across a bijection $e : \alpha \simeq \beta$.
- `PaperLib.InformationTheory.Coding.numPartialDerangements`,
  `PaperLib.InformationTheory.Coding.numPartialDerangements_def`,
  `PaperLib.InformationTheory.Coding.numPartialDerangements_of_le`,
  `PaperLib.InformationTheory.Coding.numPartialDerangements_of_lt`,
  `PaperLib.InformationTheory.Coding.card_partialDerangements`,
  `PaperLib.InformationTheory.Coding.numPartialDerangements_self`,
  `PaperLib.InformationTheory.Coding.numPartialDerangements_zero_right`,
  `PaperLib.InformationTheory.Coding.numPartialDerangements_add_one`,
  `PaperLib.InformationTheory.Coding.numPartialDerangements_add_two`,
  `PaperLib.InformationTheory.Coding.numPartialDerangements_anti_right`: numerical enumerator for
  partial derangements, exact cardinality identity, boundary values, and monotonicity.
- `PaperLib.InformationTheory.Coding.card_filter_apply_eq_partialDerangements`,
  `PaperLib.InformationTheory.Coding.card_filter_apply_eq_pair_partialDerangements_le`,
  `PaperLib.InformationTheory.Coding.bonferroniPartialDerangementsFull`,
  `PaperLib.InformationTheory.Coding.bonferroniPartialDerangementsFull_def`,
  `PaperLib.InformationTheory.Coding.bonferroniPartialDerangementsFull_le`,
  `PaperLib.InformationTheory.Coding.bonferroniPartialDerangementsFull_le_num`,
  `PaperLib.InformationTheory.Coding.bonferroniPartialDerangementsFull_anti`,
  `PaperLib.InformationTheory.Coding.bonferroniPartialDerangements`,
  `PaperLib.InformationTheory.Coding.bonferroniPartialDerangements_def`,
  `PaperLib.InformationTheory.Coding.bonferroniPartialDerangements_le_numPartialDerangements`,
  `PaperLib.InformationTheory.Coding.bonferroniPartialDerangementsFull_le_capped`,
  `PaperLib.InformationTheory.Coding.card_filter_forall_apply_ne_add_mul_le`,
  `PaperLib.InformationTheory.Coding.card_filter_forall_apply_ne_le_bonferroniFull`,
  `PaperLib.InformationTheory.Coding.card_filter_forall_apply_ne_le_bonferroniPartialDerangements`:
  single-edge and double-edge fiber counts and depth-$2$ Bonferroni upper bounds.
-/

public section

namespace PaperLib.InformationTheory.Coding

open Equiv Equiv.Perm

section PartialDerangements

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finite set of permutations in $\mathrm{Perm}(\alpha)$ having no fixed points in $K$, i.e.,
satisfying $\sigma(x) \neq x$ for all $x \in K$. -/
@[expose]
def partialDerangements (K : Finset α) : Finset (Perm α) :=
  {σ : Perm α | ∀ x ∈ K, σ x ≠ x}

/-- Definitional unfolding of `PaperLib.InformationTheory.Coding.partialDerangements`. -/
theorem partialDerangements_def (K : Finset α) :
    partialDerangements K = ({σ : Perm α | ∀ x ∈ K, σ x ≠ x} : Finset (Perm α)) :=
  rfl

/-- A permutation $\sigma \in \mathrm{Perm}(\alpha)$ belongs to `partialDerangements K` if and only
if $\sigma(x) \neq x$ for every $x \in K$. -/
@[simp, grind =]
theorem mem_partialDerangements {K : Finset α} {σ : Perm α} :
    σ ∈ partialDerangements K ↔ ∀ x ∈ K, σ x ≠ x := by
  simp [partialDerangements]

/-- With no forbidden fixed points ($K = \emptyset$), every permutation of $\alpha$ is a partial
derangement. -/
@[simp]
theorem partialDerangements_empty :
    partialDerangements (∅ : Finset α) = Finset.univ := by
  ext σ
  simp

/-- When $K = \alpha$, the underlying set of `partialDerangements Finset.univ` is `derangements α`.
-/
theorem coe_partialDerangements_univ :
    (partialDerangements (Finset.univ : Finset α) : Set (Perm α)) = derangements α := by
  ext σ
  simp [derangements]

/-- When $K = \alpha$, the number of partial derangements equals
`numDerangements (Fintype.card α)`. -/
theorem card_partialDerangements_univ :
    (partialDerangements (Finset.univ : Finset α)).card = numDerangements (Fintype.card α) := by
  have h : partialDerangements (Finset.univ : Finset α) = (derangements α).toFinset := by
    rw [← Finset.coe_inj, coe_partialDerangements_univ, Set.coe_toFinset]
  rw [h, Set.toFinset_card, card_derangements_eq_numDerangements]

/-- Enlarging the set $K$ of forbidden fixed points shrinks the finset of partial derangements. -/
theorem partialDerangements_anti {K₁ K₂ : Finset α} (h : K₁ ⊆ K₂) :
    partialDerangements K₂ ⊆ partialDerangements K₁ := by
  intro σ hσ
  rw [mem_partialDerangements] at hσ ⊢
  exact fun x hx ↦ hσ x (h hx)

/-- A bijection $e : \alpha \simeq \beta$ induces an equivalence between `partialDerangements K`
and `partialDerangements (K.map e.toEmbedding)` via conjugation `e.permCongr`. -/
@[expose]
def partialDerangementsCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (K : Finset α) :
    partialDerangements K ≃ partialDerangements (K.map e.toEmbedding) :=
  e.permCongr.subtypeEquiv fun {σ} ↦ by
    simp only [mem_partialDerangements, Finset.mem_map_equiv]
    refine ⟨fun h y hy hyeq ↦ ?_, fun h x hx hxeq ↦ ?_⟩
    · apply h (e.symm y) hy
      exact e.injective (by simpa using hyeq)
    · apply h (e x) (by simpa using hx)
      simp [hxeq]

/-- Coercing `partialDerangementsCongr e K σ` to `Perm β` applies `e.permCongr`. -/
@[simp, grind =]
theorem partialDerangementsCongr_apply {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (K : Finset α) (σ : partialDerangements K) :
    (partialDerangementsCongr e K σ : Perm β) = e.permCongr σ :=
  rfl

/-- Coercing `(partialDerangementsCongr e K).symm τ` to `Perm α` applies `e.symm.permCongr`. -/
@[simp, grind =]
theorem partialDerangementsCongr_symm_apply {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (K : Finset α) (τ : partialDerangements (K.map e.toEmbedding)) :
    ((partialDerangementsCongr e K).symm τ : Perm α) = e.symm.permCongr τ :=
  rfl

/-- Mapping $K$ along an equivalence $e : \alpha \simeq \beta$ preserves the cardinality of
`partialDerangements`. -/
theorem card_partialDerangements_map {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (K : Finset α) :
    (partialDerangements (K.map e.toEmbedding)).card = (partialDerangements K).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (partialDerangementsCongr e K)).symm

end PartialDerangements

section NumPartialDerangements

/-- Numerical enumerator for permutations of an $m$-element set with no fixed points in a
prescribed $k$-element subset, equal to $\sum_{j=0}^{m-k} \binom{m-k}{j} d_{m-j}$ for $k \le m$
and $0$ for $k > m$. -/
@[expose]
def numPartialDerangements (m k : ℕ) : ℕ :=
  if k ≤ m then
    ∑ j ∈ Finset.range (m - k + 1), (m - k).choose j * numDerangements (m - j)
  else
    0

/-- Definitional unfolding of `PaperLib.InformationTheory.Coding.numPartialDerangements`. -/
theorem numPartialDerangements_def (m k : ℕ) :
    numPartialDerangements m k =
      if k ≤ m then
        ∑ j ∈ Finset.range (m - k + 1), (m - k).choose j * numDerangements (m - j)
      else
        0 :=
  rfl

/-- For $k \le m$, `numPartialDerangements m k` equals
$\sum_{j=0}^{m-k} \binom{m-k}{j} d_{m-j}$. -/
theorem numPartialDerangements_of_le {m k : ℕ} (h : k ≤ m) :
    numPartialDerangements m k =
      ∑ j ∈ Finset.range (m - k + 1), (m - k).choose j * numDerangements (m - j) :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- For $m < k$, `numPartialDerangements m k` vanishes. -/
theorem numPartialDerangements_of_lt {m k : ℕ} (h : m < k) :
    numPartialDerangements m k = 0 :=
  ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt h)

/-- At $k = m$, `numPartialDerangements m m` reduces to `numDerangements m`. -/
@[simp]
theorem numPartialDerangements_self (m : ℕ) :
    numPartialDerangements m m = numDerangements m := by
  rw [numPartialDerangements_of_le le_rfl]
  simp

/-- At $m = a + 1$ and $k = a$, `numPartialDerangements (a + 1) a` equals $d_{a+1} + d_a$. -/
theorem numPartialDerangements_add_one (a : ℕ) :
    numPartialDerangements (a + 1) a = numDerangements (a + 1) + numDerangements a := by
  rw [numPartialDerangements_of_le (Nat.le_succ a)]
  have hsub : a + 1 - a = 1 := Nat.add_sub_cancel_left a 1
  rw [hsub, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- At $m = a + 2$ and $k = a$, `numPartialDerangements (a + 2) a` equals
$d_{a+2} + 2 d_{a+1} + d_a$. -/
theorem numPartialDerangements_add_two (a : ℕ) :
    numPartialDerangements (a + 2) a =
      numDerangements (a + 2) + 2 * numDerangements (a + 1) + numDerangements a := by
  rw [numPartialDerangements_of_le (Nat.le_add_right a 2)]
  have hsub : a + 2 - a = 2 := Nat.add_sub_cancel_left a 2
  rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp

end NumPartialDerangements

section CardPartialDerangements

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma card_filter_fixedPoints_outside_eq {K J : Finset α} (hJK : J ⊆ Kᶜ) :
    ({σ ∈ partialDerangements K | ({x ∈ Kᶜ | σ x = x} : Finset α) = J}).card =
      numDerangements (Fintype.card α - J.card) := by
  have hfilter :
      ({σ ∈ partialDerangements K | ({x ∈ Kᶜ | σ x = x} : Finset α) = J} : Finset (Perm α)) =
        Finset.univ.filter (fun σ : Perm α ↦ ∀ a : α, ¬(a ∉ J) ↔ a ∈ Function.fixedPoints σ) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_partialDerangements, not_not,
      Function.mem_fixedPoints_iff]
    refine ⟨fun ⟨hK, hJ⟩ a ↦ ?_, fun h ↦ ⟨fun x hxK hxfix ↦ ?_, ?_⟩⟩
    · rw [← hJ]
      simp only [Finset.mem_filter, Finset.mem_compl]
      exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨fun haK ↦ hK a haK ha, ha⟩⟩
    · have hxJ : x ∈ J := (h x).mpr hxfix
      exact Finset.mem_compl.mp (hJK hxJ) hxK
    · ext x
      simp only [Finset.mem_filter, Finset.mem_compl]
      exact ⟨fun ⟨_, hx⟩ ↦ (h x).mpr hx, fun hxJ ↦ ⟨Finset.mem_compl.mp (hJK hxJ), (h x).mp hxJ⟩⟩
  rw [hfilter, ← Fintype.card_subtype,
    Fintype.card_congr (derangements.subtypeEquiv (· ∉ J)).symm,
    card_derangements_eq_numDerangements]
  have hcard : Fintype.card {a : α // a ∉ J} = Jᶜ.card :=
    Fintype.card_of_subtype Jᶜ (fun _ ↦ Finset.mem_compl)
  rw [hcard, Finset.card_compl]

/-- The cardinality of `partialDerangements K` equals
`numPartialDerangements (Fintype.card α) K.card`. -/
theorem card_partialDerangements (K : Finset α) :
    (partialDerangements K).card = numPartialDerangements (Fintype.card α) K.card := by
  have hmaps :
      Set.MapsTo (fun σ : Perm α ↦ ({x ∈ Kᶜ | σ x = x} : Finset α))
        (partialDerangements K) Kᶜ.powerset := by
    intro σ _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hsum :
      (∑ J ∈ Kᶜ.powerset,
        ({σ ∈ partialDerangements K | ({x ∈ Kᶜ | σ x = x} : Finset α) = J}).card) =
        ∑ J ∈ Kᶜ.powerset, numDerangements (Fintype.card α - J.card) := by
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    exact card_filter_fixedPoints_outside_eq (Finset.mem_powerset.mp hJ)
  have hmaps_card :
      Set.MapsTo (fun J : Finset α ↦ J.card) Kᶜ.powerset (Finset.range (Kᶜ.card + 1)) := by
    intro J hJ
    rw [Finset.mem_coe] at hJ ⊢
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hJ)))
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to hmaps_card,
    numPartialDerangements_of_le (Finset.card_le_univ K), ← Finset.card_compl]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.powersetCard_eq_filter]
  have hinner :
      (∑ J ∈ Kᶜ.powersetCard j, numDerangements (Fintype.card α - J.card)) =
        ∑ _J ∈ Kᶜ.powersetCard j, numDerangements (Fintype.card α - j) := by
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [(Finset.mem_powersetCard.mp hJ).2]
  rw [hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]

end CardPartialDerangements

section NumPartialDerangementsCombinatorial

/-- At $k = 0$, `numPartialDerangements m 0` equals $m!$. -/
@[simp]
theorem numPartialDerangements_zero_right (m : ℕ) :
    numPartialDerangements m 0 = m.factorial := by
  have h := card_partialDerangements (∅ : Finset (Fin m))
  simpa [Fintype.card_perm] using h.symm

/-- `numPartialDerangements m k` is antitone in $k$ for $k_1 \le k_2 \le m$. -/
theorem numPartialDerangements_anti_right {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hm : k₂ ≤ m) :
    numPartialDerangements m k₂ ≤ numPartialDerangements m k₁ := by
  let K₁ : Finset (Fin m) := Finset.univ.map (Fin.castLEEmb (hk.trans hm))
  let K₂ : Finset (Fin m) := Finset.univ.map (Fin.castLEEmb hm)
  have hsub : K₁ ⊆ K₂ := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_map.mpr ⟨Fin.castLE hk i, Finset.mem_univ _, rfl⟩
  have hle := Finset.card_le_card (partialDerangements_anti hsub)
  simpa [K₁, K₂, card_partialDerangements] using hle

end NumPartialDerangementsCombinatorial

section FiberAndBonferroni

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For distinct $x, y \in K$, the number of partial derangements $\sigma \in$
`partialDerangements K` satisfying $\sigma(x) = y$ equals
`numPartialDerangements (Fintype.card α - 1) (K.card - 2)`. -/
theorem card_filter_apply_eq_partialDerangements {K : Finset α} {x y : α}
    (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    ({σ ∈ partialDerangements K | σ x = y}).card =
      numPartialDerangements (Fintype.card α - 1) (K.card - 2) := by
  let K' : Finset {z : α // z ≠ x} :=
    Finset.univ.filter (fun z : {z : α // z ≠ x} ↦ (z : α) ∈ K ∧ (z : α) ≠ y)
  let φ : Perm {z : α // z ≠ x} ↪ Perm α :=
    ⟨fun τ' ↦ Equiv.swap x y * ofSubtype τ',
      fun _ _ h ↦ ofSubtype_injective (mul_left_cancel h)⟩
  have himg :
      ({σ ∈ partialDerangements K | σ x = y} : Finset (Perm α)) =
        (partialDerangements K').map φ := by
    ext σ
    simp only [Finset.mem_filter, mem_partialDerangements, Finset.mem_map, φ]
    refine ⟨fun ⟨hK, hσx⟩ ↦ ?_, ?_⟩
    · let τ : Perm α := Equiv.swap x y * σ
      have hτx : τ x = x := by
        simp [τ, hσx]
      have hτfix : ∀ a : α, ¬(a ≠ x) → a ∈ Function.fixedPoints τ := by
        intro a ha
        rw [not_not] at ha
        rw [Function.mem_fixedPoints_iff, ha]
        exact hτx
      let τ' : Perm {z : α // z ≠ x} :=
        (Perm.subtypeEquivSubtypePerm (· ≠ x)).symm ⟨τ, hτfix⟩
      have hof : ofSubtype τ' = τ :=
        congrArg Subtype.val ((Perm.subtypeEquivSubtypePerm (· ≠ x)).apply_symm_apply ⟨τ, hτfix⟩)
      refine ⟨τ', ?_, ?_⟩
      · intro z hz hτ'z
        rcases Finset.mem_filter.mp hz with ⟨_, hzK, hzy⟩
        have hval : (ofSubtype τ') z.1 = z.1 := by
          rw [ofSubtype_apply_of_mem (p := (· ≠ x)) τ' z.2, hτ'z]
        rw [hof] at hval
        have hswap : Equiv.swap x y (σ z.1) = z.1 := hval
        have hσz : σ z.1 = z.1 := by
          have h1 := congrArg (Equiv.swap x y) hswap
          rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne z.2 hzy] at h1
        exact hK z.1 hzK hσz
      · change Equiv.swap x y * ofSubtype τ' = σ
        rw [hof]
        ext a
        simp [τ]
    · rintro ⟨τ', hτ', rfl⟩
      change (∀ z ∈ K, (Equiv.swap x y * ofSubtype τ') z ≠ z) ∧
        (Equiv.swap x y * ofSubtype τ') x = y
      have hx_app : (Equiv.swap x y * ofSubtype τ') x = y := by
        simp [ofSubtype_apply_of_not_mem (p := (· ≠ x)) τ' (not_not.mpr rfl)]
      refine ⟨fun z hzK hzfix ↦ ?_, hx_app⟩
      by_cases hzx : z = x
      · subst hzx
        exact hxy.symm (hx_app.symm.trans hzfix)
      · by_cases hzy : z = y
        · exact hxy ((Equiv.swap x y * ofSubtype τ').injective (hx_app.trans (hzy ▸ hzfix).symm))
        · have hzK' : (⟨z, hzx⟩ : {w : α // w ≠ x}) ∈ K' := by
            simp [K', hzK, hzy]
          have h1 := congrArg (Equiv.swap x y) hzfix
          rw [Perm.mul_apply, Equiv.swap_apply_self,
            Equiv.swap_apply_of_ne_of_ne hzx hzy,
            ofSubtype_apply_of_mem (p := (· ≠ x)) τ' hzx] at h1
          exact hτ' ⟨z, hzx⟩ hzK' (Subtype.ext h1)
  have hcard_sub : Fintype.card {z : α // z ≠ x} = Fintype.card α - 1 := by
    rw [Fintype.card_of_subtype ({x} : Finset α)ᶜ (by simp), Finset.card_compl,
      Finset.card_singleton]
  have hcard_K' : K'.card = K.card - 2 := by
    have hmap_K' :
        K'.map (Function.Embedding.subtype (· ≠ x)) = (K.erase x).erase y := by
      ext z
      simp only [K', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hwx, ⟨hwK, hwy⟩, rfl⟩
        exact ⟨hwy, hwx, hwK⟩
      · rintro ⟨hzy, hzx, hzK⟩
        exact ⟨z, hzx, ⟨hzK, hzy⟩, rfl⟩
    have hy_mem : y ∈ K.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    rw [← Finset.card_map (Function.Embedding.subtype (· ≠ x)), hmap_K',
      Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem hx, Nat.sub_sub]
  rw [himg, Finset.card_map, card_partialDerangements, hcard_sub, hcard_K']

/-- For $x_1 \neq x_2$ and $y_1 \neq y_2$, the number of partial derangements
$\sigma \in$ `partialDerangements K` satisfying $\sigma(x_1) = y_1$ and $\sigma(x_2) = y_2$ is at
most `numPartialDerangements (Fintype.card α - 2) (K.card - 4)`. -/
theorem card_filter_apply_eq_pair_partialDerangements_le {K : Finset α} {x₁ x₂ y₁ y₂ : α}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ({σ ∈ partialDerangements K | σ x₁ = y₁ ∧ σ x₂ = y₂}).card ≤
      numPartialDerangements (Fintype.card α - 2) (K.card - 4) := by
  let S₀ : Finset α := {x₁, x₂, y₁, y₂}
  let e₁ : Perm α := Equiv.swap y₁ x₁
  let e : Perm α := Equiv.swap (e₁ y₂) x₂ * e₁
  have he₁_y₁ : e₁ y₁ = x₁ := Equiv.swap_apply_left y₁ x₁
  have hx₁_ne : x₁ ≠ e₁ y₂ := fun h ↦ hy (e₁.injective (he₁_y₁.trans h))
  have he_y₁ : e y₁ = x₁ := by
    simp only [e, Perm.mul_apply, he₁_y₁, Equiv.swap_apply_of_ne_of_ne hx₁_ne hx]
  have he_y₂ : e y₂ = x₂ := by
    simp only [e, Perm.mul_apply, Equiv.swap_apply_left]
  have he_out : ∀ z : α, z ∉ S₀ → e z = z := by
    intro z hz
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rcases hz with ⟨hz_x₁, hz_x₂, hz_y₁, hz_y₂⟩
    have he₁_z : e₁ z = z := Equiv.swap_apply_of_ne_of_ne hz_y₁ hz_x₁
    have hz_ne : z ≠ e₁ y₂ := fun h ↦ hz_y₂ (e₁.injective (he₁_z.trans h))
    simp only [e, Perm.mul_apply, he₁_z, Equiv.swap_apply_of_ne_of_ne hz_ne hz_x₂]
  let P : α → Prop := fun a ↦ a ≠ x₁ ∧ a ≠ x₂
  let K' : Finset (Subtype P) :=
    Finset.univ.filter (fun z : Subtype P ↦ (z : α) ∈ K \ S₀)
  let φ : Perm (Subtype P) ↪ Perm α :=
    ⟨fun τ' ↦ e⁻¹ * ofSubtype τ',
      fun _ _ h ↦ ofSubtype_injective (mul_left_cancel h)⟩
  have hsub :
      ({σ ∈ partialDerangements K | σ x₁ = y₁ ∧ σ x₂ = y₂} : Finset (Perm α)) ⊆
        (partialDerangements K').map φ := by
    intro σ hσ
    simp only [Finset.mem_filter, mem_partialDerangements] at hσ
    rcases hσ with ⟨hK, hσ₁, hσ₂⟩
    let τ : Perm α := e * σ
    have hτfix : ∀ a : α, ¬P a → a ∈ Function.fixedPoints τ := by
      intro a ha
      have ha_or : a = x₁ ∨ a = x₂ := by
        by_cases ha₁ : a = x₁
        · exact Or.inl ha₁
        · exact Or.inr (Classical.not_not.mp fun ha₂ ↦ ha ⟨ha₁, ha₂⟩)
      rcases ha_or with rfl | rfl
      · simp [Function.IsFixedPt, τ, hσ₁, he_y₁]
      · simp [Function.IsFixedPt, τ, hσ₂, he_y₂]
    let τ' : Perm (Subtype P) := (Perm.subtypeEquivSubtypePerm P).symm ⟨τ, hτfix⟩
    have hof : ofSubtype τ' = τ :=
      congrArg Subtype.val ((Perm.subtypeEquivSubtypePerm P).apply_symm_apply ⟨τ, hτfix⟩)
    rw [Finset.mem_map]
    refine ⟨τ', ?_, ?_⟩
    · rw [mem_partialDerangements]
      intro z hz hτ'z
      rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).2 with ⟨hzK, hzS₀⟩
      have hval : (ofSubtype τ') z.1 = z.1 := by
        rw [ofSubtype_apply_of_mem (p := P) τ' z.2, hτ'z]
      rw [hof] at hval
      have heσ : e (σ z.1) = e z.1 := hval.trans (he_out z.1 hzS₀).symm
      exact hK z.1 hzK (e.injective heσ)
    · change e⁻¹ * ofSubtype τ' = σ
      rw [hof]
      exact inv_mul_cancel_left e σ
  have hcard_sub : Fintype.card (Subtype P) = Fintype.card α - 2 := by
    rw [Fintype.card_of_subtype ({x₁, x₂} : Finset α)ᶜ (by simp), Finset.card_compl,
      Finset.card_pair hx]
  have hcard_K' : K'.card = (K \ S₀).card := by
    have hmap_K' : K'.map (Function.Embedding.subtype P) = K \ S₀ := by
      ext z
      simp only [K', P, S₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, _, hw, rfl⟩
        exact hw
      · rintro ⟨hzK, hx₁, hx₂, hy₁, hy₂⟩
        exact ⟨z, ⟨hx₁, hx₂⟩, ⟨hzK, hx₁, hx₂, hy₁, hy₂⟩, rfl⟩
    rw [← Finset.card_map (Function.Embedding.subtype P), hmap_K']
  have hS₀_le : S₀.card ≤ 4 := by
    dsimp [S₀]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_insert_le _ _) 1)) 1)
  have hk_le : K.card - 4 ≤ (K \ S₀).card := by
    have hcov : K.card ≤ (K \ S₀).card + S₀.card := Finset.card_le_card_sdiff_add_card
    omega
  have hm_le : (K \ S₀).card ≤ Fintype.card α - 2 := by
    have hsub_compl : K \ S₀ ⊆ ({x₁, x₂} : Finset α)ᶜ := by
      intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨_, hzS₀⟩
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hzS₀
      simp [hzS₀.1, hzS₀.2.1]
    calc
      (K \ S₀).card ≤ ({x₁, x₂} : Finset α)ᶜ.card := Finset.card_le_card hsub_compl
      _ = Fintype.card α - 2 := by rw [Finset.card_compl, Finset.card_pair hx]
  calc
    ({σ ∈ partialDerangements K | σ x₁ = y₁ ∧ σ x₂ = y₂}).card
        ≤ ((partialDerangements K').map φ).card := Finset.card_le_card hsub
    _ = (partialDerangements K').card := Finset.card_map φ
    _ = numPartialDerangements (Fintype.card (Subtype P)) K'.card := card_partialDerangements K'
    _ = numPartialDerangements (Fintype.card α - 2) (K \ S₀).card := by rw [hcard_sub, hcard_K']
    _ ≤ numPartialDerangements (Fintype.card α - 2) (K.card - 4) :=
      numPartialDerangements_anti_right hk_le hm_le

end FiberAndBonferroni

section BonferroniBound

/-- Full depth-$2$ Bonferroni upper-bound enumerator for partial derangements on an $m$-element set
with forbidden fixed-point set of size $k$ that additionally avoid $s$ injective non-fixed target
assignments inside that subset, minimizing the truncated inclusion--exclusion bound over all subset
sizes $0 \le t \le s$. -/
@[expose]
def bonferroniPartialDerangementsFull (m k s : ℕ) : ℕ :=
  (Finset.Icc 0 s).inf' ⟨0, by simp⟩ fun t ↦
    (numPartialDerangements m k + t.choose 2 * numPartialDerangements (m - 2) (k - 4)) -
      t * numPartialDerangements (m - 1) (k - 2)

/-- Definitional unfolding of
`PaperLib.InformationTheory.Coding.bonferroniPartialDerangementsFull`. -/
theorem bonferroniPartialDerangementsFull_def (m k s : ℕ) :
    bonferroniPartialDerangementsFull m k s =
      (Finset.Icc 0 s).inf' ⟨0, by simp⟩ fun t ↦
        (numPartialDerangements m k + t.choose 2 * numPartialDerangements (m - 2) (k - 4)) -
          t * numPartialDerangements (m - 1) (k - 2) :=
  rfl

/-- For every $t \le s$, `bonferroniPartialDerangementsFull m k s` is bounded above by the
depth-$2$ Bonferroni expression at subset size $t$. -/
theorem bonferroniPartialDerangementsFull_le {m k s t : ℕ} (ht : t ≤ s) :
    bonferroniPartialDerangementsFull m k s ≤
      (numPartialDerangements m k + t.choose 2 * numPartialDerangements (m - 2) (k - 4)) -
        t * numPartialDerangements (m - 1) (k - 2) := by
  rw [bonferroniPartialDerangementsFull_def]
  have ht_mem : t ∈ Finset.Icc 0 s := Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht⟩
  have hle := Finset.inf'_le
    (fun r : ℕ ↦
      (numPartialDerangements m k + r.choose 2 * numPartialDerangements (m - 2) (k - 4)) -
        r * numPartialDerangements (m - 1) (k - 2))
    ht_mem
  exact hle

/-- `bonferroniPartialDerangementsFull m k s` never exceeds `numPartialDerangements m k`. -/
theorem bonferroniPartialDerangementsFull_le_num (m k s : ℕ) :
    bonferroniPartialDerangementsFull m k s ≤ numPartialDerangements m k := by
  simpa using bonferroniPartialDerangementsFull_le (m := m) (k := k) (Nat.zero_le s)

/-- `bonferroniPartialDerangementsFull m k s` is antitone in $s$. -/
theorem bonferroniPartialDerangementsFull_anti {m k s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    bonferroniPartialDerangementsFull m k s₂ ≤ bonferroniPartialDerangementsFull m k s₁ := by
  rw [bonferroniPartialDerangementsFull_def m k s₁]
  refine Finset.le_inf' _ _ fun t ht ↦ ?_
  exact bonferroniPartialDerangementsFull_le ((Finset.mem_Icc.mp ht).2.trans hs)

/-- Depth-$2$ Bonferroni upper-bound enumerator for partial derangements on an $m$-element set with
forbidden fixed-point set of size $k$ that additionally avoid $s$ injective non-fixed target
assignments inside that subset, minimizing the truncated inclusion--exclusion bound over subset
sizes $0 \le t \le \min(s, 3)$. See `bonferroniPartialDerangementsFull` for the uncapped version
optimizing over all $0 \le t \le s$. -/
@[expose]
def bonferroniPartialDerangements (m k s : ℕ) : ℕ :=
  if 2 ≤ k ∧ 1 ≤ m then
    (Finset.Icc 0 (min s 3)).inf' ⟨0, by simp⟩ fun t ↦
      (numPartialDerangements m k + t.choose 2 * numPartialDerangements (m - 2) (k - 4)) -
        t * numPartialDerangements (m - 1) (k - 2)
  else
    numPartialDerangements m k

/-- Definitional unfolding of `PaperLib.InformationTheory.Coding.bonferroniPartialDerangements`. -/
theorem bonferroniPartialDerangements_def (m k s : ℕ) :
    bonferroniPartialDerangements m k s =
      if 2 ≤ k ∧ 1 ≤ m then
        (Finset.Icc 0 (min s 3)).inf' ⟨0, by simp⟩ fun t ↦
          (numPartialDerangements m k + t.choose 2 * numPartialDerangements (m - 2) (k - 4)) -
            t * numPartialDerangements (m - 1) (k - 2)
      else
        numPartialDerangements m k :=
  rfl

/-- `bonferroniPartialDerangements m k s` never exceeds `numPartialDerangements m k`. -/
theorem bonferroniPartialDerangements_le_numPartialDerangements (m k s : ℕ) :
    bonferroniPartialDerangements m k s ≤ numPartialDerangements m k := by
  rw [bonferroniPartialDerangements_def]
  split_ifs
  · have h0 : 0 ∈ Finset.Icc 0 (min s 3) := by simp
    simpa using Finset.inf'_le
      (fun t ↦ (numPartialDerangements m k + t.choose 2 * numPartialDerangements (m - 2) (k - 4)) -
        t * numPartialDerangements (m - 1) (k - 2)) h0
  · exact le_rfl

/-- The full depth-$2$ Bonferroni enumerator `bonferroniPartialDerangementsFull m k s` is always
at most the $t \le 3$-capped enumerator `bonferroniPartialDerangements m k s`. -/
theorem bonferroniPartialDerangementsFull_le_capped (m k s : ℕ) :
    bonferroniPartialDerangementsFull m k s ≤ bonferroniPartialDerangements m k s := by
  rw [bonferroniPartialDerangements_def]
  split_ifs
  · refine Finset.le_inf' _ _ fun t ht ↦ ?_
    exact bonferroniPartialDerangementsFull_le ((Finset.mem_Icc.mp ht).2.trans (min_le_left s 3))
  · exact bonferroniPartialDerangementsFull_le_num m k s

private lemma indicator_zero_add_le_one_add_choose_two (c : ℕ) :
    (if c = 0 then 1 else 0) + c ≤ 1 + c.choose 2 := by
  induction c with
  | zero => decide
  | succ c ih =>
    rcases c with _ | n
    · decide
    · rw [Nat.choose_succ_succ, Nat.choose_one_right] at ih ⊢
      have h0 : (if n + 2 = 0 then 1 else 0) = 0 := rfl
      have h1 : (if n + 1 = 0 then 1 else 0) = 0 := rfl
      rw [h0]
      rw [h1] at ih
      omega

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Single-subset depth-$2$ Bonferroni inequality in additive $\mathbb{N}$ form for partial
derangements avoiding an injective fixed-point-free assignment $g : T \to K$ on $T \subseteq K$:
for any $t \le |T|$, avoiding $g$ on $T$ satisfies the depth-$2$ inclusion--exclusion bound without
truncated subtraction. -/
theorem card_filter_forall_apply_ne_add_mul_le
    {K T : Finset α} {g : α → α}
    (hTK : T ⊆ K) (hgK : ∀ x ∈ T, g x ∈ K) (hgne : ∀ x ∈ T, g x ≠ x)
    (hginj : Set.InjOn g T) {t : ℕ} (ht : t ≤ T.card) :
    ({σ ∈ partialDerangements K | ∀ x ∈ T, σ x ≠ g x}).card +
        t * numPartialDerangements (Fintype.card α - 1) (K.card - 2) ≤
      numPartialDerangements (Fintype.card α) K.card +
        t.choose 2 * numPartialDerangements (Fintype.card α - 2) (K.card - 4) := by
  obtain ⟨T', hT'T, rfl⟩ := Finset.exists_subset_card_eq ht
  have hsub_filter :
      ({σ ∈ partialDerangements K | ∀ x ∈ T, σ x ≠ g x} : Finset (Perm α)) ⊆
        {σ ∈ partialDerangements K | ∀ x ∈ T', σ x ≠ g x} := by
    intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hσK, hσT⟩
    exact Finset.mem_filter.mpr ⟨hσK, fun x hx ↦ hσT x (hT'T hx)⟩
  let D : Finset (Perm α) := partialDerangements K
  let c : Perm α → ℕ := fun σ ↦ ({x ∈ T' | σ x = g x} : Finset α).card
  have hsum_pt :
      (∑ σ ∈ D, (if c σ = 0 then 1 else 0)) + ∑ σ ∈ D, c σ ≤
        (∑ _σ ∈ D, 1) + ∑ σ ∈ D, (c σ).choose 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ ↦ indicator_zero_add_le_one_add_choose_two (c σ)
  have hsum0 :
      (∑ σ ∈ D, (if c σ = 0 then 1 else 0)) =
        ({σ ∈ D | ∀ x ∈ T', σ x ≠ g x}).card := by
    rw [← Finset.card_filter]
    congr 1
    ext σ
    simp [c, Finset.filter_eq_empty_iff]
  have hsum1 :
      (∑ σ ∈ D, c σ) =
        T'.card * numPartialDerangements (Fintype.card α - 1) (K.card - 2) := by
    have hexp :
        (∑ σ ∈ D, c σ) =
          ∑ x ∈ T', ({σ ∈ D | σ x = g x}).card := by
      simp only [c, Finset.card_filter]
      exact Finset.sum_comm
    rw [hexp]
    have hconst :
        (∑ x ∈ T', ({σ ∈ D | σ x = g x}).card) =
          ∑ _x ∈ T', numPartialDerangements (Fintype.card α - 1) (K.card - 2) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxT : x ∈ T := hT'T hx
      exact card_filter_apply_eq_partialDerangements
        (hTK hxT) (hgK x hxT) (hgne x hxT).symm
    rw [hconst, Finset.sum_const, smul_eq_mul]
  have hsum_one : (∑ _σ ∈ D, 1) = numPartialDerangements (Fintype.card α) K.card := by
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    exact card_partialDerangements K
  have hsum2 :
      (∑ σ ∈ D, (c σ).choose 2) ≤
        T'.card.choose 2 * numPartialDerangements (Fintype.card α - 2) (K.card - 4) := by
    have hexp2 :
        ∀ σ : Perm α,
          (c σ).choose 2 =
            ∑ P ∈ T'.powersetCard 2, if ∀ x ∈ P, σ x = g x then 1 else 0 := by
      intro σ
      rw [← Finset.card_powersetCard, ← Finset.card_filter]
      congr 1
      ext P
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      exact ⟨fun ⟨hsubP, hcardP⟩ ↦ ⟨⟨fun x hx ↦ (hsubP hx).1, hcardP⟩,
          fun x hx ↦ (hsubP hx).2⟩,
        fun ⟨⟨hsubP, hcardP⟩, hall⟩ ↦ ⟨fun x hx ↦ ⟨hsubP hx, hall x hx⟩, hcardP⟩⟩
    simp_rw [hexp2]
    rw [Finset.sum_comm]
    have hpair_le :
        ∀ P ∈ T'.powersetCard 2,
          (∑ σ ∈ D, (if ∀ x ∈ P, σ x = g x then 1 else 0)) ≤
            numPartialDerangements (Fintype.card α - 2) (K.card - 4) := by
      intro P hP
      rw [← Finset.card_filter]
      rcases Finset.mem_powersetCard.mp hP with ⟨hPT', hPcard⟩
      rcases Finset.card_eq_two.mp hPcard with ⟨x₁, x₂, hx₁₂, rfl⟩
      have hx₁T : x₁ ∈ T := hT'T (hPT' (Finset.mem_insert_self x₁ {x₂}))
      have hx₂T : x₂ ∈ T :=
        hT'T (hPT' (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)))
      have hgx₁₂ : g x₁ ≠ g x₂ := fun h ↦ hx₁₂ (hginj hx₁T hx₂T h)
      have hpair_eq :
          ({σ ∈ D | ∀ x ∈ ({x₁, x₂} : Finset α), σ x = g x} : Finset (Perm α)) =
            {σ ∈ D | σ x₁ = g x₁ ∧ σ x₂ = g x₂} := by
        ext σ
        simp
      rw [hpair_eq]
      exact card_filter_apply_eq_pair_partialDerangements_le hx₁₂ hgx₁₂
    calc
      (∑ P ∈ T'.powersetCard 2, ∑ σ ∈ D, (if ∀ x ∈ P, σ x = g x then 1 else 0))
          ≤ ∑ _P ∈ T'.powersetCard 2,
              numPartialDerangements (Fintype.card α - 2) (K.card - 4) :=
        Finset.sum_le_sum hpair_le
      _ = T'.card.choose 2 * numPartialDerangements (Fintype.card α - 2) (K.card - 4) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  rw [hsum0, hsum1, hsum_one] at hsum_pt
  exact (Nat.add_le_add_right (Finset.card_le_card hsub_filter) _).trans
    (hsum_pt.trans (Nat.add_le_add_left hsum2 _))

/-- Full depth-$2$ Bonferroni upper bound for partial derangements avoiding an injective
fixed-point-free assignment $g : T \to K$ on $T \subseteq K$: for any $s \le |T|$, the number of
permutations $\sigma \in$ `partialDerangements K` satisfying $\sigma(x) \neq g(x)$ for every
$x \in T$ is at most `bonferroniPartialDerangementsFull (Fintype.card α) K.card s`. -/
theorem card_filter_forall_apply_ne_le_bonferroniFull
    {K T : Finset α} {g : α → α}
    (hTK : T ⊆ K) (hgK : ∀ x ∈ T, g x ∈ K) (hgne : ∀ x ∈ T, g x ≠ x)
    (hginj : Set.InjOn g T) {s : ℕ} (hs : s ≤ T.card) :
    ({σ ∈ partialDerangements K | ∀ x ∈ T, σ x ≠ g x}).card ≤
      bonferroniPartialDerangementsFull (Fintype.card α) K.card s := by
  rw [bonferroniPartialDerangementsFull_def]
  refine Finset.le_inf' _ _ fun t ht ↦ ?_
  have ht_le : t ≤ T.card := (Finset.mem_Icc.mp ht).2.trans hs
  exact Nat.le_sub_of_add_le
    (card_filter_forall_apply_ne_add_mul_le hTK hgK hgne hginj ht_le)

/-- Depth-$2$ Bonferroni upper bound (capped at subset sizes $t \le 3$) for partial derangements
avoiding an injective fixed-point-free assignment $g : T \to K$ on $T \subseteq K$: for any
$s \le |T|$, the number of permutations $\sigma \in$ `partialDerangements K` satisfying
$\sigma(x) \neq g(x)$ for every $x \in T$ is at most
`bonferroniPartialDerangements (Fintype.card α) K.card s`. -/
theorem card_filter_forall_apply_ne_le_bonferroniPartialDerangements
    {K T : Finset α} {g : α → α}
    (hTK : T ⊆ K) (hgK : ∀ x ∈ T, g x ∈ K) (hgne : ∀ x ∈ T, g x ≠ x)
    (hginj : Set.InjOn g T) {s : ℕ} (hs : s ≤ T.card) :
    ({σ ∈ partialDerangements K | ∀ x ∈ T, σ x ≠ g x}).card ≤
      bonferroniPartialDerangements (Fintype.card α) K.card s :=
  (card_filter_forall_apply_ne_le_bonferroniFull hTK hgK hgne hginj hs).trans
    (bonferroniPartialDerangementsFull_le_capped _ _ _)

end BonferroniBound

end PaperLib.InformationTheory.Coding
