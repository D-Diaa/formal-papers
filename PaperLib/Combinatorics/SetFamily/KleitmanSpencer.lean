module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Set-Shattering Families, `k`-Independent Families, and the Kleitman–Spencer Bounds

A finite set family `𝒜 : Finset (Finset α)` *`k`-shatters* a ground finset `s : Finset α`
(`Finset.IsSetShatteringFamily k 𝒜 s`, also called an `(n, k)`-universal or `k`-restriction-complete
family when `s = Finset.univ`) if `𝒜.Shatters t` holds for every `k`-element subset `t ⊆ s`.
Dually, a set family `ℛ : Finset (Finset α)` is *`k`-independent* (`Finset.IsKIndependent k ℛ`) if
for every `k`-element subfamily `t ⊆ ℛ` and every `u ⊆ t`, some ambient element `x : α` belongs to
every `A ∈ u` and to no `A ∈ t \ u`.

This module develops the structural and extremal theory of Kleitman and Spencer (1973) under
standard Lean axioms:

1. **`k`-shattering set families (`Finset.IsSetShatteringFamily`)**: decidability, monotonicity in
   the family, ground set, and parameter `k`, universal-family evaluations, and nontrivial positive
   and negative witnesses on `Fin 3`.
2. **`k`-independent set families (`Finset.IsKIndependent`) and incidence duality**: monotonicity
   and bidirectional point–hyperedge duality linking `IsKIndependent` and `IsSetShatteringFamily`.
3. **Extremal `k`-shattering number (`Finset.setShatterMin`)**: attainment on `Fin n`, transfer to
   arbitrary `Fintype` ground sets and `k`-independent families, monotonicity in `n` and `k`, and
   exact boundary values (`n < k`, `k = 0`, `k = 1`, `k = n`).
4. **Kleitman–Spencer lower bound**: for `2 ≤ k ≤ n`, partitioning `𝒜` by intersection with a
   `(k - 2)`-element subset and separating remaining elements yields
   `n - k + 2 ≤ 2 ^ (𝒜.card / 2 ^ (k - 2))` and `(2 : ℝ) ^ (k - 2) * log₂ (n - k + 2) ≤ f(k, n)`.
5. **Kleitman–Spencer probabilistic counting upper bound**: union-counting over `N`-tuples in
   `Fin N → Finset (Fin n)` yields explicit non-asymptotic existence bounds for all `1 ≤ k ≤ n` and
   matching logarithmic order `Θ_k(log₂ n)` for all `k ≥ 2`.

## Main declarations

* `Finset.IsSetShatteringFamily`, `Finset.isSetShatteringFamily_def`,
  `Finset.isSetShatteringFamily_iff`, `Finset.instDecidablePredIsSetShatteringFamily`,
  `Finset.IsSetShatteringFamily.mono_left`, `Finset.IsSetShatteringFamily.mono_right`,
  `Finset.IsSetShatteringFamily.of_le_of_le_card`, `Finset.isSetShatteringFamily_univ`,
  `Finset.isSetShatteringFamily_card_univ`, `Finset.exists_isSetShatteringFamily_nontrivial`,
  `Finset.exists_not_isSetShatteringFamily_nontrivial`.
* `Finset.IsKIndependent`, `Finset.isKIndependent_def`, `Finset.isKIndependent_iff`,
  `Finset.IsKIndependent.subset`, `Finset.IsKIndependent.of_le_of_le_card`,
  `Finset.isKIndependent_iff_isSetShatteringFamily_dual`,
  `Finset.IsSetShatteringFamily.isKIndependent_dual`,
  `Finset.IsSetShatteringFamily.card_dual_eq`.
* `Finset.setShatterMin`, `Finset.setShatterMin_def`,
  `Finset.IsSetShatteringFamily.setShatterMin_le_card`,
  `Finset.IsSetShatteringFamily.setShatterMin_le`, `Finset.IsKIndependent.setShatterMin_le`,
  `Finset.exists_isSetShatteringFamily_card_eq_setShatterMin`, `Finset.setShatterMin_mono_right`,
  `Finset.setShatterMin_mono_left`, `Finset.two_pow_le_setShatterMin`,
  `Finset.setShatterMin_eq_zero_iff`, `Finset.setShatterMin_zero_left`,
  `Finset.setShatterMin_self`, `Finset.setShatterMin_one_left`.
* `Finset.IsSetShatteringFamily.sub_le_two_pow_div`, `Finset.two_pow_mul_logb_le_setShatterMin`.
* `Finset.exists_isSetShatteringFamily_of_prob_lt`, `Finset.exists_isSetShatteringFamily_card_le`,
  `Finset.exists_isSetShatteringFamily_univ_card_le`, `Finset.setShatterMin_le_explicit`,
  `Finset.kleitman_spencer_explicit_bounds`, `Finset.kleitman_spencer_bounds`.
-/

public section

namespace Finset

/-! ### `k`-Shattering Set Families -/

private theorem exists_superset_subset_card_eq {α : Type*} {t₁ s : Finset α} {k : ℕ}
    (ht₁s : t₁ ⊆ s) (ht₁k : t₁.card ≤ k) (hks : k ≤ s.card) :
    ∃ t₂, t₁ ⊆ t₂ ∧ t₂ ⊆ s ∧ t₂.card = k := by
  classical
  have hsd : k - t₁.card ≤ (s \ t₁).card := by rw [card_sdiff_of_subset ht₁s]; omega
  obtain ⟨u, hus, hucard⟩ := exists_subset_card_eq hsd
  have hdisj : Disjoint t₁ u := disjoint_of_subset_right hus disjoint_sdiff_self_right
  refine ⟨t₁ ∪ u, subset_union_left, union_subset ht₁s (hus.trans sdiff_subset), ?_⟩
  rw [card_union_of_disjoint hdisj, hucard]
  omega

section SetShattering

variable {α : Type*} [DecidableEq α]

/-- A finite set family `𝒜` `k`-shatters a finite ground set `s` if `𝒜` shatters every `k`-element
subset `t ⊆ s`. -/
def IsSetShatteringFamily (k : ℕ) (𝒜 : Finset (Finset α)) (s : Finset α) : Prop :=
  ∀ t ⊆ s, t.card = k → 𝒜.Shatters t

/-- Definitional equality for `Finset.IsSetShatteringFamily`. -/
theorem isSetShatteringFamily_def (k : ℕ) (𝒜 : Finset (Finset α)) (s : Finset α) :
    𝒜.IsSetShatteringFamily k s = (∀ t ⊆ s, t.card = k → 𝒜.Shatters t) := by
  rfl

/-- Explicit universal characterization of `Finset.IsSetShatteringFamily`. -/
@[grind =]
theorem isSetShatteringFamily_iff {k : ℕ} {𝒜 : Finset (Finset α)} {s : Finset α} :
    𝒜.IsSetShatteringFamily k s ↔ ∀ t ⊆ s, t.card = k → 𝒜.Shatters t := by
  rfl

/-- Constructive decidability of `Finset.IsSetShatteringFamily`. -/
instance instDecidablePredIsSetShatteringFamily (k : ℕ) (𝒜 : Finset (Finset α)) :
    DecidablePred (𝒜.IsSetShatteringFamily k) :=
  fun s ↦ decidable_of_iff (∀ t ∈ s.powersetCard k, 𝒜.Shatters t) <| by
    simp [IsSetShatteringFamily, mem_powersetCard]

/-- Enlarging the set family preserves the `k`-shattering property. -/
theorem IsSetShatteringFamily.mono_left {k : ℕ} {𝒜 ℬ : Finset (Finset α)} {s : Finset α}
    (h : 𝒜 ⊆ ℬ) (h𝒜 : 𝒜.IsSetShatteringFamily k s) : ℬ.IsSetShatteringFamily k s :=
  fun t hts htk ↦ (h𝒜 t hts htk).mono_left h

/-- Restricting the ground set preserves the `k`-shattering property. -/
theorem IsSetShatteringFamily.mono_right {k : ℕ} {𝒜 : Finset (Finset α)} {s₁ s₂ : Finset α}
    (h : s₁ ⊆ s₂) (hs : 𝒜.IsSetShatteringFamily k s₂) : 𝒜.IsSetShatteringFamily k s₁ :=
  fun t hts htk ↦ hs t (hts.trans h) htk

/-- Downward monotonicity in `k`: if `k₁ ≤ k₂ ≤ s.card` and `𝒜` `k₂`-shatters `s`, then `𝒜`
`k₁`-shatters `s`. -/
theorem IsSetShatteringFamily.of_le_of_le_card {k₁ k₂ : ℕ} {𝒜 : Finset (Finset α)}
    {s : Finset α} (hk : k₁ ≤ k₂) (hs : k₂ ≤ s.card) (h𝒜 : 𝒜.IsSetShatteringFamily k₂ s) :
    𝒜.IsSetShatteringFamily k₁ s := by
  intro t₁ ht₁s ht₁k
  obtain ⟨t₂, ht₁₂, ht₂s, ht₂k⟩ := exists_superset_subset_card_eq ht₁s (ht₁k ▸ hk) hs
  exact (h𝒜 t₂ ht₂s ht₂k).mono_right ht₁₂

/-- The full power set `univ` `k`-shatters every subset `s`. -/
@[simp]
theorem isSetShatteringFamily_univ [Fintype α] (k : ℕ) (s : Finset α) :
    (univ : Finset (Finset α)).IsSetShatteringFamily k s :=
  fun _ _ _ ↦ univ_shatters

/-- A family `𝒜` `(Fintype.card α)`-shatters `univ` if and only if `𝒜 = univ`. -/
@[simp]
theorem isSetShatteringFamily_card_univ [Fintype α] {𝒜 : Finset (Finset α)} :
    𝒜.IsSetShatteringFamily (Fintype.card α) univ ↔ 𝒜 = univ := by
  rw [isSetShatteringFamily_iff]
  refine ⟨fun h ↦ shatters_univ.mp (h univ Subset.rfl card_univ), ?_⟩
  rintro rfl
  exact fun _ _ _ ↦ univ_shatters

/-- On `Fin 3`, the `4`-set family `{∅, {0, 1}, {0, 2}, {1, 2}}` is a proper subfamily of `univ`
that `2`-shatters `univ`. -/
theorem exists_isSetShatteringFamily_nontrivial :
    ∃ 𝒜 : Finset (Finset (Fin 3)),
      𝒜.card = 4 ∧ 𝒜 ≠ univ ∧ 𝒜.IsSetShatteringFamily 2 univ := by
  refine ⟨{∅, {0, 1}, {0, 2}, {1, 2}}, by decide, ?_, by decide⟩
  intro h
  have hmem : ({0} : Finset (Fin 3)) ∈ (univ : Finset (Finset (Fin 3))) := mem_univ _
  rw [← h] at hmem
  revert hmem
  decide

/-- On `Fin 3`, the Hamming ball `{∅, {0}, {1}, {2}}` of size `4` `1`-shatters `univ` yet fails to
`2`-shatter `univ`. -/
theorem exists_not_isSetShatteringFamily_nontrivial :
    ∃ ℬ : Finset (Finset (Fin 3)),
      ℬ.card = 4 ∧ ℬ.IsSetShatteringFamily 1 univ ∧ ¬ ℬ.IsSetShatteringFamily 2 univ :=
  ⟨{∅, {0}, {1}, {2}}, by decide, by decide, by decide⟩

end SetShattering

/-! ### `k`-Independent Set Families and Incidence Duality -/

section KIndependent

variable {α : Type*} [DecidableEq α]

/-- A finite set family `ℛ` is `k`-independent if for every `k`-element subfamily `t ⊆ ℛ` and
every `u ⊆ t`, there exists `x : α` belonging to every `A ∈ u` and to no `A ∈ t \ u`. -/
def IsKIndependent (k : ℕ) (ℛ : Finset (Finset α)) : Prop :=
  ∀ t ⊆ ℛ, t.card = k → ∀ u ⊆ t, ∃ x : α, (∀ A ∈ u, x ∈ A) ∧ (∀ A ∈ t \ u, x ∉ A)

/-- Definitional equality for `Finset.IsKIndependent`. -/
theorem isKIndependent_def (k : ℕ) (ℛ : Finset (Finset α)) :
    ℛ.IsKIndependent k =
      (∀ t ⊆ ℛ, t.card = k → ∀ u ⊆ t, ∃ x : α, (∀ A ∈ u, x ∈ A) ∧ (∀ A ∈ t \ u, x ∉ A)) := by
  rfl

/-- Explicit universal characterization of `Finset.IsKIndependent`. -/
@[grind =]
theorem isKIndependent_iff {k : ℕ} {ℛ : Finset (Finset α)} :
    ℛ.IsKIndependent k ↔
      ∀ t ⊆ ℛ, t.card = k → ∀ u ⊆ t, ∃ x : α, (∀ A ∈ u, x ∈ A) ∧ (∀ A ∈ t \ u, x ∉ A) := by
  rfl

/-- Subfamilies of a `k`-independent family are `k`-independent. -/
theorem IsKIndependent.subset {k : ℕ} {ℛ₁ ℛ₂ : Finset (Finset α)} (h : ℛ₁ ⊆ ℛ₂)
    (hℛ : ℛ₂.IsKIndependent k) : ℛ₁.IsKIndependent k :=
  fun t ht htk ↦ hℛ t (ht.trans h) htk

/-- Downward monotonicity in `k`: if `k₁ ≤ k₂ ≤ ℛ.card` and `ℛ` is `k₂`-independent, then `ℛ` is
`k₁`-independent. -/
theorem IsKIndependent.of_le_of_le_card {k₁ k₂ : ℕ} {ℛ : Finset (Finset α)}
    (hk : k₁ ≤ k₂) (hcard : k₂ ≤ ℛ.card) (hℛ : ℛ.IsKIndependent k₂) : ℛ.IsKIndependent k₁ := by
  intro t₁ ht₁ ht₁k u₁ hu₁
  obtain ⟨t₂, ht₁₂, ht₂ℛ, ht₂k⟩ := exists_superset_subset_card_eq ht₁ (ht₁k ▸ hk) hcard
  obtain ⟨x, hxu, hxnot⟩ := hℛ t₂ ht₂ℛ ht₂k u₁ (hu₁.trans ht₁₂)
  refine ⟨x, hxu, fun A hA ↦ hxnot A ?_⟩
  rw [mem_sdiff] at hA ⊢
  exact ⟨ht₁₂ hA.1, hA.2⟩

/-- Point–hyperedge duality on a finite ground type `α`: `ℛ` is `k`-independent if and only if its
dual point-incidence family `{ {A ∈ ℛ | x ∈ A} | x ∈ α }` `k`-shatters `ℛ`. -/
theorem isKIndependent_iff_isSetShatteringFamily_dual [Fintype α] {k : ℕ}
    {ℛ : Finset (Finset α)} :
    ℛ.IsKIndependent k ↔
      ((univ : Finset α).image fun x ↦ {A ∈ ℛ | x ∈ A}).IsSetShatteringFamily k ℛ := by
  rw [isKIndependent_iff, isSetShatteringFamily_iff]
  refine forall_congr' fun t ↦ imp_congr_right fun htℛ ↦ imp_congr_right fun _ ↦ ?_
  refine ⟨fun h u hut ↦ ?_, fun h u hut ↦ ?_⟩
  · obtain ⟨x, hxu, hxnot⟩ := h u hut
    refine ⟨{A ∈ ℛ | x ∈ A}, mem_image.mpr ⟨x, mem_univ x, rfl⟩, ?_⟩
    ext A
    simp only [mem_inter, mem_filter]
    refine ⟨fun ⟨hAt, _, hxA⟩ ↦ ?_, fun hAu ↦ ⟨hut hAu, htℛ (hut hAu), hxu A hAu⟩⟩
    by_contra hAu
    exact hxnot A (mem_sdiff.mpr ⟨hAt, hAu⟩) hxA
  · obtain ⟨B, hB, htBu⟩ := h hut
    obtain ⟨x, -, rfl⟩ := mem_image.mp hB
    refine ⟨x, fun A hAu ↦ ?_, fun A hAsdiff hxA ↦ ?_⟩
    · rw [← htBu, mem_inter, mem_filter] at hAu; exact hAu.2.2
    · rw [mem_sdiff] at hAsdiff
      have hmem : A ∈ t ∩ {C ∈ ℛ | x ∈ C} :=
        mem_inter.mpr ⟨hAsdiff.1, mem_filter.mpr ⟨htℛ hAsdiff.1, hxA⟩⟩
      exact hAsdiff.2 (htBu ▸ hmem)

/-- Dualizing a `k`-shattering family `𝒜` on `s` yields a `k`-independent family
`{ {A ∈ 𝒜 | x ∈ A} | x ∈ s }` of subsets of `Finset α`. -/
theorem IsSetShatteringFamily.isKIndependent_dual {k : ℕ} {𝒜 : Finset (Finset α)}
    {s : Finset α} (h𝒜 : 𝒜.IsSetShatteringFamily k s) :
    (s.image fun x ↦ {A ∈ 𝒜 | x ∈ A}).IsKIndependent k := by
  classical
  rw [isKIndependent_iff]
  intro t hts htk u hut
  have hex : ∀ R ∈ t, ∃ x ∈ s, {A ∈ 𝒜 | x ∈ A} = R := fun R hR ↦ mem_image.mp (hts hR)
  choose g hgs hgR using hex
  have hinj : ∀ R₁ R₂ : {R // R ∈ t}, g R₁.1 R₁.2 = g R₂.1 R₂.2 → R₁ = R₂ := by
    intro R₁ R₂ hgg
    ext1
    rw [← hgR R₁.1 R₁.2, ← hgR R₂.1 R₂.2, hgg]
  let S : Finset α := t.attach.image fun R ↦ g R.1 R.2
  have hSsub : S ⊆ s := by
    rintro x hx; obtain ⟨R, -, rfl⟩ := mem_image.mp hx; exact hgs R.1 R.2
  have hScard : S.card = k := by
    rw [card_image_of_injOn (fun R₁ _ R₂ _ h ↦ hinj R₁ R₂ h), card_attach, htk]
  let U : Finset α := (t.attach.filter fun R ↦ R.1 ∈ u).image fun R ↦ g R.1 R.2
  have hUS : U ⊆ S := image_subset_image (filter_subset (fun R : {R // R ∈ t} ↦ R.1 ∈ u) t.attach)
  obtain ⟨A, hA𝒜, hSA⟩ := h𝒜 S hSsub hScard hUS
  refine ⟨A, fun R hRu ↦ ?_, fun R hRsdiff hAR ↦ ?_⟩
  · have hRt : R ∈ t := hut hRu
    have hgU : g R hRt ∈ U :=
      mem_image.mpr ⟨⟨R, hRt⟩, mem_filter.mpr ⟨mem_attach _ _, hRu⟩, rfl⟩
    rw [← hSA, mem_inter] at hgU
    rw [← hgR R hRt, mem_filter]
    exact ⟨hA𝒜, hgU.2⟩
  · rw [mem_sdiff] at hRsdiff
    have hgS : g R hRsdiff.1 ∈ S := mem_image.mpr ⟨⟨R, hRsdiff.1⟩, mem_attach _ _, rfl⟩
    rw [← hgR R hRsdiff.1, mem_filter] at hAR
    have hgU : g R hRsdiff.1 ∈ U := hSA ▸ mem_inter.mpr ⟨hgS, hAR.2⟩
    obtain ⟨R', hR'f, hgg⟩ := mem_image.mp hgU
    have hRR' : R = R'.1 := congrArg Subtype.val (hinj ⟨R, hRsdiff.1⟩ R' hgg.symm)
    exact hRsdiff.2 (hRR'.symm ▸ (mem_filter.mp hR'f).2)

/-- When `2 ≤ k ≤ s.card` and `𝒜` `k`-shatters `s`, the point-incidence map
`x ↦ {A ∈ 𝒜 | x ∈ A}` is injective on `s`, so the dual `k`-independent family has cardinality
`s.card`. -/
theorem IsSetShatteringFamily.card_dual_eq {k : ℕ} {𝒜 : Finset (Finset α)} {s : Finset α}
    (hk : 2 ≤ k) (hks : k ≤ s.card) (h𝒜 : 𝒜.IsSetShatteringFamily k s) :
    (s.image fun x ↦ {A ∈ 𝒜 | x ∈ A}).card = s.card := by
  refine card_image_of_injOn fun x hx y hy hxy ↦ ?_
  by_contra hne
  have hpair_sub : ({x, y} : Finset α) ⊆ s := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · exact mem_singleton.mp hz ▸ hy
  have hpair_card : ({x, y} : Finset α).card = 2 := card_pair hne
  obtain ⟨t, hpt, hts, htk⟩ := exists_superset_subset_card_eq hpair_sub (hpair_card ▸ hk) hks
  have hxt : x ∈ t := hpt (mem_insert_self x {y})
  have hyt : y ∈ t := hpt (mem_insert_of_mem (mem_singleton_self y))
  obtain ⟨A, hA𝒜, htA⟩ := (h𝒜 t hts htk).exists_inter_eq_singleton hxt
  have hxA : x ∈ A := (mem_inter.mp (htA ▸ mem_singleton_self x)).2
  have hyA : y ∈ A := by
    have hA_mem : A ∈ {B ∈ 𝒜 | x ∈ B} := mem_filter.mpr ⟨hA𝒜, hxA⟩
    rw [hxy, mem_filter] at hA_mem
    exact hA_mem.2
  have hy_mem : y ∈ t ∩ A := mem_inter.mpr ⟨hyt, hyA⟩
  rw [htA, mem_singleton] at hy_mem
  exact hne hy_mem.symm

end KIndependent

/-! ### Extremal `k`-Shattering Number `setShatterMin` -/

section SetShatterMin

/-- The minimum cardinality `f(k, n)` of a set family on `Fin n` that `k`-shatters `Finset.univ`. -/
noncomputable def setShatterMin (k n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ 𝒜 : Finset (Finset (Fin n)), 𝒜.card = m ∧ 𝒜.IsSetShatteringFamily k Finset.univ}

/-- Definitional unfolding of `Finset.setShatterMin`. -/
theorem setShatterMin_def (k n : ℕ) :
    setShatterMin k n =
      sInf {m : ℕ | ∃ 𝒜 : Finset (Finset (Fin n)),
        𝒜.card = m ∧ 𝒜.IsSetShatteringFamily k Finset.univ} := by
  rfl

private theorem setShatterMin_set_nonempty (k n : ℕ) :
    {m : ℕ | ∃ 𝒜 : Finset (Finset (Fin n)),
      𝒜.card = m ∧ 𝒜.IsSetShatteringFamily k Finset.univ}.Nonempty :=
  ⟨_, univ, rfl, isSetShatteringFamily_univ k univ⟩

private theorem setShatterMin_le_of_mem {k n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜.IsSetShatteringFamily k Finset.univ) : setShatterMin k n ≤ 𝒜.card :=
  Nat.sInf_le ⟨𝒜, rfl, h𝒜⟩

/-- There exists a `k`-shattering family on `Fin n` attaining cardinality `setShatterMin k n`. -/
theorem exists_isSetShatteringFamily_card_eq_setShatterMin (k n : ℕ) :
    ∃ 𝒜 : Finset (Finset (Fin n)),
      𝒜.card = setShatterMin k n ∧ 𝒜.IsSetShatteringFamily k Finset.univ :=
  Nat.sInf_mem (setShatterMin_set_nonempty k n)

private theorem isSetShatteringFamily_preimage_embedding {α β : Type*} [DecidableEq α]
    [DecidableEq β] {k : ℕ} {𝒜 : Finset (Finset β)} {s : Finset α} (e : α ↪ β)
    (h𝒜 : 𝒜.IsSetShatteringFamily k (s.map e)) :
    (𝒜.image fun A ↦ s.filter fun x ↦ e x ∈ A).IsSetShatteringFamily k s := by
  rw [isSetShatteringFamily_iff] at h𝒜 ⊢
  intro t hts htk u hut
  have ht_map : t.map e ⊆ s.map e := map_subset_map.mpr hts
  have ht_card : (t.map e).card = k := by rw [card_map, htk]
  obtain ⟨A, hA, htAu⟩ := h𝒜 (t.map e) ht_map ht_card (map_subset_map.mpr hut)
  refine ⟨s.filter fun x ↦ e x ∈ A, mem_image.mpr ⟨A, hA, rfl⟩, ?_⟩
  ext x
  simp only [mem_inter, mem_filter]
  refine ⟨fun ⟨hxt, _, hexA⟩ ↦ ?_, fun hxu ↦ ⟨hut hxu, hts (hut hxu), ?_⟩⟩
  · have hmem : e x ∈ t.map e ∩ A := mem_inter.mpr ⟨mem_map_of_mem e hxt, hexA⟩
    rw [htAu, mem_map] at hmem
    obtain ⟨y, hyu, hyx⟩ := hmem
    exact e.injective hyx ▸ hyu
  · exact (mem_inter.mp (htAu ▸ mem_map_of_mem e hxu)).2

/-- Every set family `𝒜` that `k`-shatters a finite set `s` has cardinality at least
`setShatterMin k s.card`. -/
theorem IsSetShatteringFamily.setShatterMin_le_card {α : Type*} [DecidableEq α] {k : ℕ}
    {𝒜 : Finset (Finset α)} {s : Finset α} (h𝒜 : 𝒜.IsSetShatteringFamily k s) :
    setShatterMin k s.card ≤ 𝒜.card := by
  let e : Fin s.card ≃ {x // x ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let emb : Fin s.card ↪ α := e.toEmbedding.trans (Function.Embedding.subtype fun x ↦ x ∈ s)
  have hmap : (univ : Finset (Fin s.card)).map emb = s := by
    ext x
    simp only [mem_map, mem_univ, true_and, emb, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
    exact ⟨by rintro ⟨i, rfl⟩; exact (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have h𝒜' : 𝒜.IsSetShatteringFamily k ((univ : Finset (Fin s.card)).map emb) := hmap.symm ▸ h𝒜
  let ℬ := 𝒜.image fun A ↦ (univ : Finset (Fin s.card)).filter fun i ↦ emb i ∈ A
  have hℬ : ℬ.IsSetShatteringFamily k (univ : Finset (Fin s.card)) :=
    isSetShatteringFamily_preimage_embedding emb h𝒜'
  exact (setShatterMin_le_of_mem hℬ).trans card_image_le

/-- On any `Fintype α`, every family `𝒜` that `k`-shatters `univ` satisfies
`setShatterMin k (Fintype.card α) ≤ 𝒜.card`. -/
theorem IsSetShatteringFamily.setShatterMin_le {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜.IsSetShatteringFamily k univ) :
    setShatterMin k (Fintype.card α) ≤ 𝒜.card := by
  simpa [card_univ] using h𝒜.setShatterMin_le_card

/-- By duality, any `k`-independent family `ℛ` on a finite type `α` satisfies
`setShatterMin k ℛ.card ≤ Fintype.card α`. -/
theorem IsKIndependent.setShatterMin_le {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {ℛ : Finset (Finset α)} (hℛ : ℛ.IsKIndependent k) :
    setShatterMin k ℛ.card ≤ Fintype.card α := by
  have hdual := (isKIndependent_iff_isSetShatteringFamily_dual.mp hℛ).setShatterMin_le_card
  exact hdual.trans (card_image_le.trans (by simp))

/-- `setShatterMin k n` is monotone in the ground-set size `n`. -/
theorem setShatterMin_mono_right {k n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    setShatterMin k n₁ ≤ setShatterMin k n₂ := by
  obtain ⟨𝒜, hcard, h𝒜⟩ := exists_isSetShatteringFamily_card_eq_setShatterMin k n₂
  let s : Finset (Fin n₂) := (univ : Finset (Fin n₁)).map (Fin.castLEEmb hn)
  have hs : s.card = n₁ := by simp [s]
  have hsub : 𝒜.IsSetShatteringFamily k s := h𝒜.mono_right (subset_univ s)
  exact (hs ▸ hsub.setShatterMin_le_card).trans hcard.le

/-- `setShatterMin k n` is monotone in `k` across the non-vacuous range `k₁ ≤ k₂ ≤ n`. -/
theorem setShatterMin_mono_left {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (hn : k₂ ≤ n) :
    setShatterMin k₁ n ≤ setShatterMin k₂ n := by
  obtain ⟨𝒜, hcard, h𝒜⟩ := exists_isSetShatteringFamily_card_eq_setShatterMin k₂ n
  have hk₁ : 𝒜.IsSetShatteringFamily k₁ univ :=
    h𝒜.of_le_of_le_card hk (by simpa using hn)
  exact (setShatterMin_le_of_mem hk₁).trans hcard.le

/-- Every `k`-shattering family on `Fin n` with `k ≤ n` has size at least `2 ^ k`. -/
theorem two_pow_le_setShatterMin {k n : ℕ} (hk : k ≤ n) : 2 ^ k ≤ setShatterMin k n := by
  obtain ⟨𝒜, hcard, h𝒜⟩ := exists_isSetShatteringFamily_card_eq_setShatterMin k n
  obtain ⟨t, htu, htk⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hk)
  have hsh := shatters_iff.mp (h𝒜 t htu htk)
  calc
    2 ^ k = t.powerset.card := by rw [card_powerset, htk]
    _ = (𝒜.image fun u ↦ t ∩ u).card := by rw [hsh]
    _ ≤ 𝒜.card := card_image_le
    _ = setShatterMin k n := hcard

/-- `setShatterMin k n = 0` holds if and only if `n < k` (so no `k`-subsets exist). -/
@[simp]
theorem setShatterMin_eq_zero_iff {k n : ℕ} : setShatterMin k n = 0 ↔ n < k := by
  refine ⟨fun h0 ↦ ?_, fun hlt ↦ Nat.eq_zero_of_le_zero ?_⟩
  · by_contra hle
    have hpos : 0 < 2 ^ k := by positivity
    have h2 := two_pow_le_setShatterMin (Nat.not_lt.mp hle)
    omega
  · refine (setShatterMin_le_of_mem (𝒜 := ∅) fun t htu htk ↦ ?_).trans (by simp)
    have hle : t.card ≤ n := (card_le_card htu).trans (by simp)
    omega

/-- `0`-shattering `univ` requires only nonemptiness, so `setShatterMin 0 n = 1` for all `n`. -/
@[simp]
theorem setShatterMin_zero_left (n : ℕ) : setShatterMin 0 n = 1 := by
  refine le_antisymm ?_ (by simpa using two_pow_le_setShatterMin (Nat.zero_le n))
  refine (setShatterMin_le_of_mem (𝒜 := {∅}) fun t _ htk ↦ ?_).trans (by simp)
  rw [card_eq_zero.mp htk, shatters_empty]
  exact singleton_nonempty ∅

/-- `n`-shattering `Fin n` requires all `2 ^ n` subsets. -/
@[simp]
theorem setShatterMin_self (n : ℕ) : setShatterMin n n = 2 ^ n := by
  refine le_antisymm ?_ (two_pow_le_setShatterMin le_rfl)
  exact (setShatterMin_le_of_mem (isSetShatteringFamily_univ n univ)).trans
    (by simp [Fintype.card_finset])

/-- For `1 ≤ n`, `{∅, univ}` `1`-shatters `Fin n`, so `setShatterMin 1 n = 2` is independent of
`n` (showing sharpness of the hypothesis `2 ≤ k` in the Kleitman–Spencer lower bound). -/
theorem setShatterMin_one_left {n : ℕ} (hn : 1 ≤ n) : setShatterMin 1 n = 2 := by
  refine le_antisymm ?_ (by simpa using two_pow_le_setShatterMin hn)
  have hsh : ({∅, (univ : Finset (Fin n))} : Finset (Finset (Fin n))).IsSetShatteringFamily 1
      univ := by
    intro t _ htk u hut
    obtain ⟨x, rfl⟩ := card_eq_one.mp htk
    rcases subset_singleton_iff.mp hut with rfl | rfl
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨univ, by simp, by simp⟩
  exact (setShatterMin_le_of_mem hsh).trans (card_insert_le _ _)

end SetShatterMin

/-! ### Kleitman–Spencer (1973) Lower Bound -/

section LowerBound

/-- **Kleitman–Spencer Combinatorial Lower Bound**: if `2 ≤ k ≤ n` and `𝒜` `k`-shatters
`Fin n`, then `n - k + 2 ≤ 2 ^ (𝒜.card / 2 ^ (k - 2))`. -/
theorem IsSetShatteringFamily.sub_le_two_pow_div {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜.IsSetShatteringFamily k Finset.univ) :
    n - k + 2 ≤ 2 ^ (𝒜.card / 2 ^ (k - 2)) := by
  obtain ⟨P, hPu, hPcard⟩ :=
    exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k - 2) (by simp; omega)
  have hpow_card : P.powerset.card = 2 ^ (k - 2) := by rw [card_powerset, hPcard]
  have hsum : ∑ Q ∈ P.powerset, ({A ∈ 𝒜 | A ∩ P = Q}).card = 𝒜.card :=
    (card_eq_sum_card_fiberwise (f := fun A ↦ A ∩ P)
      fun A _ ↦ mem_powerset.mpr inter_subset_right).symm
  have hexQ : ∃ Q ∈ P.powerset, ({A ∈ 𝒜 | A ∩ P = Q}).card ≤ 𝒜.card / 2 ^ (k - 2) := by
    by_contra! hgt
    have hle : ∑ Q ∈ P.powerset, (𝒜.card / 2 ^ (k - 2) + 1) ≤
        ∑ Q ∈ P.powerset, ({A ∈ 𝒜 | A ∩ P = Q}).card :=
      sum_le_sum fun Q hQ ↦ hgt Q hQ
    rw [sum_const, hpow_card, smul_eq_mul, hsum] at hle
    have hpos : 0 < 2 ^ (k - 2) := by positivity
    have hdiv := Nat.div_add_mod (𝒜.card) (2 ^ (k - 2))
    have hmod := Nat.mod_lt (𝒜.card) hpos
    nlinarith
  obtain ⟨Q, hQP, hQcard⟩ := hexQ
  have hQsub : Q ⊆ P := mem_powerset.mp hQP
  let 𝒰 : Finset (Finset (Fin n)) := {A ∈ 𝒜 | A ∩ P = Q}
  let R : Finset (Fin n) := univ \ P
  have hRcard : R.card = n - k + 2 := by
    rw [card_sdiff_of_subset hPu, card_univ, Fintype.card_fin, hPcard]; omega
  let g : Fin n → Finset (Finset (Fin n)) := fun x ↦ {A ∈ 𝒰 | x ∈ A}
  have hg_mem : ∀ x ∈ R, g x ∈ 𝒰.powerset := fun _ _ ↦ mem_powerset.mpr (filter_subset _ _)
  have hg_inj : Set.InjOn g R := by
    intro x hx y hy hxy
    by_contra hne
    have hxP : x ∉ P := (mem_sdiff.mp hx).2
    have hyP : y ∉ P := (mem_sdiff.mp hy).2
    let t : Finset (Fin n) := insert x (insert y P)
    have hx_not_ins : x ∉ insert y P := by rw [mem_insert, not_or]; exact ⟨hne, hxP⟩
    have ht_card : t.card = k := by
      rw [card_insert_of_notMem hx_not_ins, card_insert_of_notMem hyP, hPcard]; omega
    obtain ⟨A, hA𝒜, htA⟩ := h𝒜 t (subset_univ t) ht_card
      (insert_subset_insert x (hQsub.trans (subset_insert y P)))
    have hAP : A ∩ P = Q := by
      ext z
      simp only [mem_inter]
      refine ⟨fun ⟨hzA, hzP⟩ ↦ ?_, fun hzQ ↦ ⟨?_, hQsub hzQ⟩⟩
      · have hzt : z ∈ t ∩ A := mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hzP), hzA⟩
        rw [htA, mem_insert] at hzt
        exact hzt.resolve_left fun hzx ↦ hxP (hzx ▸ hzP)
      · exact (mem_inter.mp (htA ▸ mem_insert_of_mem hzQ)).2
    have hA𝒰 : A ∈ 𝒰 := mem_filter.mpr ⟨hA𝒜, hAP⟩
    have hxA : x ∈ A := (mem_inter.mp (htA ▸ mem_insert_self x Q)).2
    have hyA : y ∈ A := by
      have hAgx : A ∈ g x := mem_filter.mpr ⟨hA𝒰, hxA⟩
      rw [hxy] at hAgx
      exact (mem_filter.mp hAgx).2
    have hyt : y ∈ t ∩ A := mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self y P), hyA⟩
    rw [htA, mem_insert] at hyt
    exact hyt.elim (fun hyx ↦ hne hyx.symm) (fun hyQ ↦ hyP (hQsub hyQ))
  calc
    n - k + 2 = R.card := hRcard.symm
    _ = (R.image g).card := (card_image_of_injOn hg_inj).symm
    _ ≤ 𝒰.powerset.card := card_le_card (image_subset_iff.mpr hg_mem)
    _ = 2 ^ 𝒰.card := card_powerset 𝒰
    _ ≤ 2 ^ (𝒜.card / 2 ^ (k - 2)) := Nat.pow_le_pow_right (by omega) hQcard

/-- **Kleitman–Spencer Logarithmic Lower Bound**: for `2 ≤ k ≤ n`,
`(2 : ℝ) ^ (k - 2) * Real.logb 2 (n - k + 2) ≤ setShatterMin k n`. -/
theorem two_pow_mul_logb_le_setShatterMin {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (2 : ℝ) ^ (k - 2) * Real.logb 2 (n - k + 2 : ℝ) ≤ (setShatterMin k n : ℝ) := by
  obtain ⟨𝒜, hcard, h𝒜⟩ := exists_isSetShatteringFamily_card_eq_setShatterMin k n
  have hcomb := h𝒜.sub_le_two_pow_div hk hkn
  rw [hcard] at hcomb
  set q : ℕ := setShatterMin k n / 2 ^ (k - 2)
  have hcast : (n - k + 2 : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by
    have hsub : ((n - k + 2 : ℕ) : ℝ) = (n - k + 2 : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_ofNat]
    rw [← hsub]
    exact_mod_cast hcomb
  rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
  have hpos : (0 : ℝ) < (n - k + 2 : ℝ) := by
    have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    linarith
  have hlog : Real.logb 2 (n - k + 2 : ℝ) ≤ (q : ℝ) := by
    calc
      Real.logb 2 (n - k + 2 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ q) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hcast
      _ = (q : ℝ) * Real.logb 2 2 := Real.logb_pow 2 2 q
      _ = (q : ℝ) := by rw [Real.logb_self_eq_one (by norm_num), mul_one]
  have hmul : (2 : ℝ) ^ (k - 2) * (q : ℝ) ≤ (setShatterMin k n : ℝ) := by
    exact_mod_cast Nat.mul_div_le (setShatterMin k n) (2 ^ (k - 2))
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans hmul

end LowerBound

/-! ### Kleitman–Spencer (1973) Counting Upper Bound and Asymptotic Order -/

section UpperBound

private theorem card_univ_filter_inter_eq {n : ℕ} {t u : Finset (Fin n)} (hut : u ⊆ t) :
    ({A ∈ (univ : Finset (Finset (Fin n))) | t ∩ A = u}).card = 2 ^ (n - t.card) := by
  let R : Finset (Fin n) := univ \ t
  let φ : Finset (Fin n) → Finset (Fin n) := fun C ↦ u ∪ C
  have hbij : R.powerset.image φ = {A ∈ (univ : Finset (Finset (Fin n))) | t ∩ A = u} := by
    ext A
    simp only [mem_image, mem_powerset, mem_filter, mem_univ, true_and, φ]
    refine ⟨?_, fun htA ↦ ⟨A \ t, sdiff_subset_sdiff (subset_univ A) Subset.rfl, ?_⟩⟩
    · rintro ⟨C, hCR, rfl⟩
      ext x
      simp only [mem_inter, mem_union]
      refine ⟨fun ⟨hxt, hxuC⟩ ↦ hxuC.resolve_right fun hxC ↦ (mem_sdiff.mp (hCR hxC)).2 hxt,
        fun hxu ↦ ⟨hut hxu, Or.inl hxu⟩⟩
    · ext x
      simp only [mem_union, mem_sdiff, ← htA, mem_inter]
      by_cases hx : x ∈ t <;> simp [hx]
  have hinj : Set.InjOn φ R.powerset := by
    intro C₁ hC₁ C₂ hC₂ hφ
    dsimp only [φ] at hφ
    have hsdiff : ∀ {C}, C ∈ R.powerset → (u ∪ C) \ t = C := fun {C} hC ↦ by
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hut, empty_union,
        sdiff_eq_self_iff_disjoint]
      exact disjoint_left.mpr fun x hxC hxt ↦ (mem_sdiff.mp (mem_powerset.mp hC hxC)).2 hxt
    rw [← hsdiff hC₁, ← hsdiff hC₂, hφ]
  rw [← hbij, card_image_of_injOn hinj, card_powerset, card_sdiff_of_subset (subset_univ t),
    card_univ, Fintype.card_fin]

private theorem card_univ_filter_inter_ne {n : ℕ} {t u : Finset (Fin n)} (hut : u ⊆ t) :
    ({A ∈ (univ : Finset (Finset (Fin n))) | t ∩ A ≠ u}).card = 2 ^ n - 2 ^ (n - t.card) := by
  simp only [ne_eq]
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n))))
    (p := fun A ↦ t ∩ A = u)
  rw [card_univ_filter_inter_eq hut, card_univ, Fintype.card_finset, Fintype.card_fin] at hpart
  omega

/-- **Kleitman–Spencer Union-Bound Existence Criterion**: if `k ≤ n` and
`(n.choose k : ℝ) * 2 ^ k * (1 - 2 ^ (-k)) ^ N < 1`, then there exists a set family `𝒜` on `Fin n`
of cardinality at most `N` that `k`-shatters `Finset.univ`. -/
theorem exists_isSetShatteringFamily_of_prob_lt {k n N : ℕ} (hkn : k ≤ n)
    (hprob : (n.choose k : ℝ) * (2 : ℝ) ^ k * (1 - (2 : ℝ)⁻¹ ^ k) ^ N < 1) :
    ∃ 𝒜 : Finset (Finset (Fin n)), 𝒜.card ≤ N ∧ 𝒜.IsSetShatteringFamily k Finset.univ := by
  let P : Finset (Σ t : Finset (Fin n), Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard k).sigma fun t ↦ t.powerset
  let G : (Σ t : Finset (Fin n), Finset (Fin n)) → Finset (Finset (Fin n)) :=
    fun p ↦ {A ∈ (univ : Finset (Finset (Fin n))) | p.1 ∩ A ≠ p.2}
  let Bad : (Σ t : Finset (Fin n), Finset (Fin n)) → Finset (Fin N → Finset (Fin n)) :=
    fun p ↦ Fintype.piFinset fun _ : Fin N ↦ G p
  let AllBad : Finset (Fin N → Finset (Fin n)) := P.biUnion Bad
  have hPcard : P.card = n.choose k * 2 ^ k := by
    rw [card_sigma]
    have hcongr : ∑ t ∈ (univ : Finset (Fin n)).powersetCard k, t.powerset.card =
        ∑ _t ∈ (univ : Finset (Fin n)).powersetCard k, 2 ^ k :=
      sum_congr rfl fun t ht ↦ by rw [card_powerset, (mem_powersetCard.mp ht).2]
    rw [hcongr, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  have hBad_card : ∀ p ∈ P, (Bad p).card = (2 ^ n - 2 ^ (n - k)) ^ N := by
    intro p hp
    rw [mem_sigma, mem_powersetCard, mem_powerset] at hp
    rw [Fintype.card_piFinset_const, card_univ_filter_inter_ne hp.2, hp.1.2]
  have hAllBad_le : AllBad.card ≤ n.choose k * 2 ^ k * (2 ^ n - 2 ^ (n - k)) ^ N := by
    calc
      AllBad.card ≤ ∑ p ∈ P, (Bad p).card := card_biUnion_le
      _ = ∑ _p ∈ P, (2 ^ n - 2 ^ (n - k)) ^ N := sum_congr rfl hBad_card
      _ = n.choose k * 2 ^ k * (2 ^ n - 2 ^ (n - k)) ^ N := by rw [sum_const, hPcard, smul_eq_mul]
  have hdiff_real : ((2 ^ n - 2 ^ (n - k) : ℕ) : ℝ) = (1 - (2 : ℝ)⁻¹ ^ k) * (2 : ℝ) ^ n := by
    have hle_pow : 2 ^ (n - k) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n k)
    rw [Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hpow_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hpow_eq]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [inv_pow]
    field_simp [h2k]
  have htot_card : (univ : Finset (Fin N → Finset (Fin n))).card = (2 ^ n) ^ N := by
    rw [card_univ, Fintype.card_pi_const, Fintype.card_finset, Fintype.card_fin]
  have hlt_card : AllBad.card < (univ : Finset (Fin N → Finset (Fin n))).card := by
    rw [← Nat.cast_lt (α := ℝ)]
    calc
      (AllBad.card : ℝ)
        ≤ ((n.choose k * 2 ^ k * (2 ^ n - 2 ^ (n - k)) ^ N : ℕ) : ℝ) := by
          exact_mod_cast hAllBad_le
      _ = (n.choose k : ℝ) * (2 : ℝ) ^ k * (((2 ^ n - 2 ^ (n - k) : ℕ) : ℝ) ^ N) := by
          push_cast; ring
      _ = (n.choose k : ℝ) * (2 : ℝ) ^ k * (1 - (2 : ℝ)⁻¹ ^ k) ^ N * ((2 : ℝ) ^ n) ^ N := by
          rw [hdiff_real, mul_pow]; ring
      _ < 1 * ((2 : ℝ) ^ n) ^ N :=
          mul_lt_mul_of_pos_right hprob (by positivity)
      _ = ((univ : Finset (Fin N → Finset (Fin n))).card : ℝ) := by
          rw [one_mul, htot_card]; push_cast; rfl
  have hsdiff_pos : 0 < ((univ : Finset (Fin N → Finset (Fin n))) \ AllBad).card := by
    rw [card_sdiff_of_subset (subset_univ AllBad)]; omega
  obtain ⟨f, hf⟩ := card_pos.mp hsdiff_pos
  have hf_not_bad : f ∉ AllBad := (mem_sdiff.mp hf).2
  refine ⟨(univ : Finset (Fin N)).image f, card_image_le.trans (by simp), ?_⟩
  rw [isSetShatteringFamily_iff]
  intro t htu htk u hut
  have hpP : (⟨t, u⟩ : Σ t : Finset (Fin n), Finset (Fin n)) ∈ P :=
    mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨htu, htk⟩, mem_powerset.mpr hut⟩
  have hf_not_p : f ∉ Bad ⟨t, u⟩ := fun hmem ↦ hf_not_bad (mem_biUnion.mpr ⟨⟨t, u⟩, hpP, hmem⟩)
  rw [Fintype.mem_piFinset] at hf_not_p
  push Not at hf_not_p
  obtain ⟨i, hi⟩ := hf_not_p
  simp only [G, mem_filter, mem_univ, true_and, ne_eq, not_not] at hi
  exact ⟨f i, mem_image.mpr ⟨i, mem_univ i, rfl⟩, hi⟩

/-- **Explicit Non-Asymptotic Existence of `k`-Shattering Families**: for all `1 ≤ k ≤ n`, there
exists a family `𝒜` on `Fin n` of size at most
`⌈k * 2 ^ k * (Real.log n + Real.log 2)⌉₊ + 1` that `k`-shatters `Finset.univ`. -/
theorem exists_isSetShatteringFamily_card_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ 𝒜 : Finset (Finset (Fin n)),
      𝒜.card ≤ Nat.ceil ((k : ℝ) * (2 : ℝ) ^ k * (Real.log (n : ℝ) + Real.log 2)) + 1 ∧
        𝒜.IsSetShatteringFamily k Finset.univ := by
  set L : ℝ := (k : ℝ) * (2 : ℝ) ^ k * (Real.log (n : ℝ) + Real.log 2)
  set N : ℕ := Nat.ceil L + 1
  refine exists_isSetShatteringFamily_of_prob_lt hkn (N := N) ?_
  have hn1 : 1 ≤ n := hk.trans hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hchoose : n.choose k ≤ n ^ k := Nat.choose_le_pow n k
  have hterm1 : (n.choose k : ℝ) * (2 : ℝ) ^ k ≤
      Real.exp ((k : ℝ) * (Real.log (n : ℝ) + Real.log 2)) := by
    calc
      (n.choose k : ℝ) * (2 : ℝ) ^ k ≤ (n : ℝ) ^ k * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hchoose) (by positivity)
      _ = ((n : ℝ) * 2) ^ k := (mul_pow (n : ℝ) 2 k).symm
      _ = (Real.exp (Real.log ((n : ℝ) * 2))) ^ k := by rw [Real.exp_log (by positivity)]
      _ = Real.exp ((k : ℝ) * Real.log ((n : ℝ) * 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((k : ℝ) * (Real.log (n : ℝ) + Real.log 2)) := by
          rw [Real.log_mul hn_pos.ne' (by norm_num)]
  have hx_nonneg : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ k := by
    have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith
  have hterm2 : (1 - (2 : ℝ)⁻¹ ^ k) ^ N ≤ Real.exp (-((N : ℝ) / (2 : ℝ) ^ k)) := by
    have hexp1 : 1 - (2 : ℝ)⁻¹ ^ k ≤ Real.exp (-((2 : ℝ)⁻¹ ^ k)) := by
      have h := Real.add_one_le_exp (-((2 : ℝ)⁻¹ ^ k))
      linarith
    calc
      (1 - (2 : ℝ)⁻¹ ^ k) ^ N ≤ (Real.exp (-((2 : ℝ)⁻¹ ^ k))) ^ N :=
        pow_le_pow_left₀ hx_nonneg hexp1 N
      _ = Real.exp ((N : ℝ) * -((2 : ℝ)⁻¹ ^ k)) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (-((N : ℝ) / (2 : ℝ) ^ k)) := by
          congr 1; rw [inv_pow, div_eq_mul_inv]; ring
  have hLN : L < (N : ℝ) := by
    have hceil : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    have hN : (N : ℝ) = (Nat.ceil L : ℝ) + 1 := by push_cast [N]; ring
    linarith
  have hexp_neg : (k : ℝ) * (Real.log (n : ℝ) + Real.log 2) - (N : ℝ) / (2 : ℝ) ^ k < 0 := by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [sub_lt_zero, lt_div_iff₀ h2k]
    simpa [L, mul_assoc, mul_left_comm, mul_comm] using hLN
  calc
    (n.choose k : ℝ) * (2 : ℝ) ^ k * (1 - (2 : ℝ)⁻¹ ^ k) ^ N
      ≤ Real.exp ((k : ℝ) * (Real.log (n : ℝ) + Real.log 2)) *
          Real.exp (-((N : ℝ) / (2 : ℝ) ^ k)) :=
        mul_le_mul hterm1 hterm2 (pow_nonneg hx_nonneg N) (by positivity)
    _ = Real.exp ((k : ℝ) * (Real.log (n : ℝ) + Real.log 2) - (N : ℝ) / (2 : ℝ) ^ k) := by
        rw [← Real.exp_add, sub_eq_add_neg]
    _ < 1 := Real.exp_lt_one_iff.mpr hexp_neg

/-- Transport of `exists_isSetShatteringFamily_card_le` to an arbitrary finite ground type `α` with
`1 ≤ k ≤ Fintype.card α`. -/
theorem exists_isSetShatteringFamily_univ_card_le {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card α) :
    ∃ 𝒜 : Finset (Finset α),
      𝒜.card ≤
        Nat.ceil ((k : ℝ) * (2 : ℝ) ^ k * (Real.log (Fintype.card α : ℝ) + Real.log 2)) + 1 ∧
        𝒜.IsSetShatteringFamily k Finset.univ := by
  obtain ⟨ℬ, hcard, hℬ⟩ := exists_isSetShatteringFamily_card_le hk hkn
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hmap : (univ : Finset α).map e.toEmbedding = univ := by
    ext i
    simp only [mem_map, mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
    exact ⟨e.symm i, e.apply_symm_apply i⟩
  have hℬ' : ℬ.IsSetShatteringFamily k ((univ : Finset α).map e.toEmbedding) := hmap.symm ▸ hℬ
  refine ⟨ℬ.image fun B ↦ (univ : Finset α).filter fun x ↦ e x ∈ B, card_image_le.trans hcard, ?_⟩
  exact isSetShatteringFamily_preimage_embedding e.toEmbedding hℬ'

/-- **Explicit Upper Bound on `setShatterMin`**: for `1 ≤ k ≤ n`,
`setShatterMin k n ≤ ⌈k * 2 ^ k * (Real.log n + Real.log 2)⌉₊ + 1`. -/
theorem setShatterMin_le_explicit {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    setShatterMin k n ≤ Nat.ceil ((k : ℝ) * (2 : ℝ) ^ k * (Real.log (n : ℝ) + Real.log 2)) + 1 := by
  obtain ⟨𝒜, hcard, h𝒜⟩ := exists_isSetShatteringFamily_card_le hk hkn
  exact (setShatterMin_le_of_mem h𝒜).trans hcard

/-- **Quantitative Non-Asymptotic Kleitman–Spencer Bounds**: for all `2 ≤ k` and `2 * k ≤ n`,
`(2 ^ k / 8) * log₂ n ≤ setShatterMin k n ≤ (2 * log 2 + 1) * k * 2 ^ k * log₂ n`. -/
theorem kleitman_spencer_explicit_bounds {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    (2 : ℝ) ^ k / 8 * Real.logb 2 n ≤ (setShatterMin k n : ℝ) ∧
      (setShatterMin k n : ℝ) ≤ (2 * Real.log 2 + 1) * (k : ℝ) * (2 : ℝ) ^ k * Real.logb 2 n := by
  have hkn : k ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_real : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · have hlow := two_pow_mul_logb_le_setShatterMin hk hkn
    have hsq : (n : ℝ) ≤ (n - k + 2 : ℝ) ^ 2 := by nlinarith
    have hlog_le : Real.logb 2 (n : ℝ) ≤ 2 * Real.logb 2 (n - k + 2 : ℝ) := by
      calc
        Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n - k + 2 : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) hn_pos hsq
        _ = 2 * Real.logb 2 (n - k + 2 : ℝ) := by simpa using Real.logb_pow 2 (n - k + 2 : ℝ) 2
    have hpow_eq : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 2) := by
      have hk2 : k = 2 + (k - 2) := by omega
      conv_lhs => rw [hk2, pow_add]
      norm_num
    calc
      (2 : ℝ) ^ k / 8 * Real.logb 2 (n : ℝ)
        = (2 : ℝ) ^ (k - 2) * (Real.logb 2 (n : ℝ) / 2) := by rw [hpow_eq]; ring
      _ ≤ (2 : ℝ) ^ (k - 2) * Real.logb 2 (n - k + 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (setShatterMin k n : ℝ) := hlow
  · have hexp := setShatterMin_le_explicit (by omega : 1 ≤ k) hkn
    set L : ℝ := (k : ℝ) * (2 : ℝ) ^ k * (Real.log (n : ℝ) + Real.log 2)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hL_nonneg : 0 ≤ L := by positivity
    have hceil_lt : (Nat.ceil L : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL_nonneg).le
    have hmin_le : (setShatterMin k n : ℝ) ≤ L + 2 := by
      have hcast : (setShatterMin k n : ℝ) ≤ (Nat.ceil L : ℝ) + 1 := by exact_mod_cast hexp
      linarith
    have hlogb_ge_one : 1 ≤ Real.logb 2 (n : ℝ) := by
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    have hlog_eq : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
      rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
    have hL_le : L ≤ 2 * Real.log 2 * (k : ℝ) * (2 : ℝ) ^ k * Real.logb 2 (n : ℝ) := by
      have hsum_le : Real.log (n : ℝ) + Real.log 2 ≤ 2 * Real.log 2 * Real.logb 2 (n : ℝ) := by
        rw [hlog_eq]; nlinarith
      calc
        L = (k : ℝ) * (2 : ℝ) ^ k * (Real.log (n : ℝ) + Real.log 2) := rfl
        _ ≤ (k : ℝ) * (2 : ℝ) ^ k * (2 * Real.log 2 * Real.logb 2 (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 2 * Real.log 2 * (k : ℝ) * (2 : ℝ) ^ k * Real.logb 2 (n : ℝ) := by ring
    have htwo_le : 2 ≤ (k : ℝ) * (2 : ℝ) ^ k * Real.logb 2 (n : ℝ) := by
      have h2k_ge : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      have hk2k : (8 : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ k := by nlinarith
      nlinarith
    linarith

/-- **Kleitman–Spencer Theorem (1973)**: there exist absolute positive constants `d₁, d₂ > 0`
such that for every `k ≥ 2`, eventually for all large `n`,
`(2 ^ k / d₂) * log₂ n ≤ setShatterMin k n ≤ (k * 2 ^ k / d₁) * log₂ n`. -/
theorem kleitman_spencer_bounds :
    ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ k : ℕ, 2 ≤ k → ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ k / d₂ * Real.logb 2 n ≤ (setShatterMin k n : ℝ) ∧
        (setShatterMin k n : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ k / d₁ * Real.logb 2 n := by
  have hlog2 : 0 < 2 * Real.log 2 + 1 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  refine ⟨(2 * Real.log 2 + 1)⁻¹, 8, inv_pos.mpr hlog2, by norm_num, fun k hk ↦ ?_⟩
  refine Filter.eventually_atTop.mpr ⟨2 * k, fun n hn ↦ ?_⟩
  obtain ⟨hlow, hupp⟩ := kleitman_spencer_explicit_bounds hk hn
  refine ⟨hlow, ?_⟩
  rw [div_inv_eq_mul]
  linarith

end UpperBound

end Finset
