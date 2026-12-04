module

public import PaperLib.Computability.BushyTree.Basic

/-!
# Bushy Closures and Bushy-Closed Sets

Develops the closure operator calculus for $k$-bushy forcing on finite strings
$\mathbb{N}^{<\omega}$: the $k$-bushy closure
`Computability.bushyClosure k B := {σ | IsBigAbove k σ B}` and the predicate
`Computability.IsBushyClosed k B := ∀ ⦃σ⦄, IsBigAbove k σ B → σ ∈ B`.

## Main declarations

- `Computability.bushyClosure`, `Computability.subset_bushyClosure`,
  `Computability.bushyClosure_mono_set`, `Computability.bushyClosure_anti_k`,
  `Computability.bushyClosure_empty`, `Computability.bushyClosure_univ`,
  `Computability.bushyClosure_zero`, `Computability.bushyClosure_subset_boundedStrings`:
  the $k$-bushy closure operator, monotonicity/antitonicity, extreme values, and preservation inside
  $h^{<\omega}$.
- `Computability.isBigAbove_bushyClosure_iff`, `Computability.isSmallAbove_bushyClosure_iff`,
  `Computability.isSmallAbove_bushyClosure`, `Computability.bushyClosure_bushyClosure`:
  the Small-Set Closure Lemma and idempotence of `bushyClosure`.
- `Computability.IsBushyClosed`, `Computability.bushyClosure_eq_self_iff`,
  `Computability.IsBushyClosed.isSmallAbove_of_notMem`,
  `Computability.IsBushyClosed.notMem_iff_isSmallAbove`,
  `Computability.isBushyClosed_bushyClosure`, `Computability.isBushyClosed_empty`,
  `Computability.isBushyClosed_univ`, `Computability.isBushyClosed_boundedStrings`,
  `Computability.IsBushyClosed.mono_k`, `Computability.IsBushyClosed.inter`,
  `Computability.IsBushyClosed.sInter`, `Computability.isBushyClosed_inter_boundedStrings`:
  characterization and closure properties of $k$-bushy-closed sets.
- `Computability.bushyClosure_union_subset`,
  `Computability.notMem_bushyClosure_union_of_isSmallAbove`,
  `Computability.exists_extension_isSmallAbove_of_isBigAbove`,
  `Computability.exists_extension_notMem_of_isBigAbove_and_isBushyClosed`,
  `Computability.exists_leaf_notMem_bushyClosure`,
  `Computability.exists_child_notMem_bushyClosure`:
  additivity of closure, forcing extensions outside a closed/small set, and upward extension
  lemmas inside $h^{<\omega}$.
- Examples and sharpness: `Computability.isBushyClosed_bushyClosure_two_pair_children`,
  `Computability.nil_mem_bushyClosure_two_pair_children`,
  `Computability.not_isBushyClosed_two_pair_children`,
  `Computability.bushyClosure_inter_boundedStrings_ne`.
-/

public section

namespace Computability

/-! ### The $k$-bushy closure operator -/

section BushyClosure

/-- The $k$-bushy closure of `B`: the set of all stems `σ` above which `B` is $k$-big. -/
@[expose] def bushyClosure (k : ℕ) (B : Set (List ℕ)) : Set (List ℕ) :=
  {σ | IsBigAbove k σ B}

lemma bushyClosure_def (k : ℕ) (B : Set (List ℕ)) :
    bushyClosure k B = {σ | IsBigAbove k σ B} := rfl

@[simp, grind =] lemma mem_bushyClosure_iff {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    σ ∈ bushyClosure k B ↔ IsBigAbove k σ B := Iff.rfl

/-- Extensivity: every set `B` is contained in its $k$-bushy closure. -/
theorem subset_bushyClosure (k : ℕ) (B : Set (List ℕ)) : B ⊆ bushyClosure k B :=
  fun _ hσ ↦ isBigAbove_of_mem k hσ

lemma bushyClosure_mono_set {k : ℕ} {B₁ B₂ : Set (List ℕ)} (hsub : B₁ ⊆ B₂) :
    bushyClosure k B₁ ⊆ bushyClosure k B₂ :=
  fun _ hσ ↦ hσ.mono_set hsub

lemma bushyClosure_anti_k {k₁ k₂ : ℕ} {B : Set (List ℕ)} (hk : k₁ ≤ k₂) :
    bushyClosure k₂ B ⊆ bushyClosure k₁ B :=
  fun _ hσ ↦ hσ.anti_k hk

/-- Monotonicity of `bushyClosure` in `B` and antitonicity in `k`. -/
theorem bushyClosure_mono {k₁ k₂ : ℕ} {B₁ B₂ : Set (List ℕ)} (hk : k₁ ≤ k₂) (hsub : B₁ ⊆ B₂) :
    bushyClosure k₂ B₁ ⊆ bushyClosure k₁ B₂ :=
  fun _ hσ ↦ hσ.mono hk hsub

/-- Non-membership in `bushyClosure k B` is equivalent to $k$-smallness of `B` above `σ`. -/
lemma notMem_bushyClosure_iff {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    σ ∉ bushyClosure k B ↔ IsSmallAbove k σ B := by
  rw [mem_bushyClosure_iff, isSmallAbove_iff]

/-- The $k$-bushy closure of the empty set is empty for every `k : ℕ`. -/
@[simp] theorem bushyClosure_empty (k : ℕ) : bushyClosure k ∅ = ∅ := by
  ext σ
  simp only [mem_bushyClosure_iff, Set.mem_empty_iff_false, iff_false]
  exact isSmallAbove_iff.mp (isSmallAbove_empty k σ)

/-- The $k$-bushy closure of `Set.univ` is `Set.univ` for every `k : ℕ`. -/
@[simp] theorem bushyClosure_univ (k : ℕ) : bushyClosure k Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_bushyClosure k Set.univ)

/-- Characterization of the $0$-bushy closure: `σ ∈ bushyClosure 0 B` iff `B` contains an
extension of `σ`. -/
theorem bushyClosure_zero (B : Set (List ℕ)) :
    bushyClosure 0 B = {σ | ∃ τ ∈ B, σ <+: τ} := by
  ext σ
  simp only [mem_bushyClosure_iff, Set.mem_ofPred_eq]
  exact isBigAbove_zero_iff

/-- Preservation inside $h^{<\omega}$: if `B ⊆ boundedStrings h`, then
`bushyClosure k B ⊆ boundedStrings h`. -/
theorem bushyClosure_subset_boundedStrings {h : ℕ → ℕ} {k : ℕ} {B : Set (List ℕ)}
    (hB : B ⊆ boundedStrings h) : bushyClosure k B ⊆ boundedStrings h :=
  fun _ hσ ↦ hσ.mem_boundedStrings hB

/-- `bushyClosure k (B ∩ boundedStrings h)` is contained in
`bushyClosure k B ∩ boundedStrings h`. Strictness is witnessed by
`Computability.bushyClosure_inter_boundedStrings_ne`. -/
theorem bushyClosure_inter_boundedStrings (h : ℕ → ℕ) (k : ℕ) (B : Set (List ℕ)) :
    bushyClosure k (B ∩ boundedStrings h) ⊆ bushyClosure k B ∩ boundedStrings h :=
  Set.subset_inter (bushyClosure_mono_set Set.inter_subset_left)
    (bushyClosure_subset_boundedStrings Set.inter_subset_right)

/-- Small-Set Closure Lemma (bigness form): `bushyClosure k B` is $k$-big above `σ` iff `B` is
$k$-big above `σ`. -/
theorem isBigAbove_bushyClosure_iff {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    IsBigAbove k σ (bushyClosure k B) ↔ IsBigAbove k σ B := by
  constructor
  · intro h
    have hcat := h.concat (C := fun _ ↦ B) fun _ hτ ↦ mem_bushyClosure_iff.mp hτ
    exact hcat.mono_set (Set.iUnion₂_subset fun _ _ ↦ Set.Subset.rfl)
  · intro h
    exact h.mono_set (subset_bushyClosure k B)

/-- Small-Set Closure Lemma (equivalence form): `bushyClosure k B` is $k$-small above `σ` iff
`B` is $k$-small above `σ`. -/
theorem isSmallAbove_bushyClosure_iff {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    IsSmallAbove k σ (bushyClosure k B) ↔ IsSmallAbove k σ B := by
  simp only [isSmallAbove_iff]
  exact not_congr isBigAbove_bushyClosure_iff

/-- Small-Set Closure Lemma: if `B` is $k$-small above `σ`, then its $k$-bushy closure is also
$k$-small above `σ`. -/
theorem isSmallAbove_bushyClosure {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)}
    (h : IsSmallAbove k σ B) : IsSmallAbove k σ (bushyClosure k B) :=
  isSmallAbove_bushyClosure_iff.mpr h

/-- Idempotence of the $k$-bushy closure operator. -/
@[simp] theorem bushyClosure_bushyClosure (k : ℕ) (B : Set (List ℕ)) :
    bushyClosure k (bushyClosure k B) = bushyClosure k B := by
  ext σ
  simp only [mem_bushyClosure_iff]
  exact isBigAbove_bushyClosure_iff

/-- Subadditivity of `bushyClosure` across binary unions: the $(k_1 + k_2)$-closure of `B₁ ∪ B₂`
is contained in `bushyClosure k₁ B₁ ∪ bushyClosure k₂ B₂`. -/
theorem bushyClosure_union_subset {k₁ k₂ : ℕ} (B₁ B₂ : Set (List ℕ)) :
    bushyClosure (k₁ + k₂) (B₁ ∪ B₂) ⊆ bushyClosure k₁ B₁ ∪ bushyClosure k₂ B₂ :=
  fun _ hσ ↦ hσ.of_union

/-- If `B₁` is $k_1$-small above `σ` and `B₂` is $k_2$-small above `σ`, then `σ` lies outside
the $(k_1 + k_2)$-bushy closure of `B₁ ∪ B₂`. -/
theorem notMem_bushyClosure_union_of_isSmallAbove {k₁ k₂ : ℕ} {σ : List ℕ}
    {B₁ B₂ : Set (List ℕ)} (h₁ : IsSmallAbove k₁ σ B₁) (h₂ : IsSmallAbove k₂ σ B₂) :
    σ ∉ bushyClosure (k₁ + k₂) (B₁ ∪ B₂) :=
  notMem_bushyClosure_iff.mpr (h₁.union h₂)

end BushyClosure

/-! ### $k$-bushy-closed sets -/

section BushyClosed

/-- A set `B : Set (List ℕ)` is $k$-bushy-closed if every stem `σ` above which `B` is $k$-big
already belongs to `B`. -/
@[expose] def IsBushyClosed (k : ℕ) (B : Set (List ℕ)) : Prop :=
  ∀ ⦃σ⦄, IsBigAbove k σ B → σ ∈ B

lemma isBushyClosed_def (k : ℕ) (B : Set (List ℕ)) :
    IsBushyClosed k B = ∀ ⦃σ⦄, IsBigAbove k σ B → σ ∈ B := rfl

lemma isBushyClosed_iff {k : ℕ} {B : Set (List ℕ)} :
    IsBushyClosed k B ↔ ∀ ⦃σ⦄, IsBigAbove k σ B → σ ∈ B := Iff.rfl

/-- `B` is $k$-bushy-closed iff `bushyClosure k B ⊆ B`. -/
theorem isBushyClosed_iff_bushyClosure_subset {k : ℕ} {B : Set (List ℕ)} :
    IsBushyClosed k B ↔ bushyClosure k B ⊆ B := Iff.rfl

/-- `bushyClosure k B = B` iff `B` is $k$-bushy-closed. -/
theorem bushyClosure_eq_self_iff {k : ℕ} {B : Set (List ℕ)} :
    bushyClosure k B = B ↔ IsBushyClosed k B :=
  ⟨fun h _ hbig ↦ h ▸ hbig, fun h ↦ Set.Subset.antisymm h (subset_bushyClosure k B)⟩

lemma IsBushyClosed.bushyClosure_eq {k : ℕ} {B : Set (List ℕ)} (h : IsBushyClosed k B) :
    bushyClosure k B = B :=
  bushyClosure_eq_self_iff.mpr h

/-- If `B` is $k$-bushy-closed and `σ ∉ B`, then `B` is $k$-small above `σ`. -/
theorem IsBushyClosed.isSmallAbove_of_notMem {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)}
    (hB : IsBushyClosed k B) (hσ : σ ∉ B) : IsSmallAbove k σ B :=
  isSmallAbove_iff.mpr fun hbig ↦ hσ (hB hbig)

/-- For a $k$-bushy-closed set `B`, avoiding `B` at `σ` is equivalent to `B` being $k$-small
above `σ`. -/
theorem IsBushyClosed.notMem_iff_isSmallAbove {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)}
    (hB : IsBushyClosed k B) : σ ∉ B ↔ IsSmallAbove k σ B :=
  ⟨hB.isSmallAbove_of_notMem, fun h ↦ h.notMem⟩

/-- Every $k$-bushy closure `bushyClosure k B` is $k$-bushy-closed. -/
theorem isBushyClosed_bushyClosure (k : ℕ) (B : Set (List ℕ)) :
    IsBushyClosed k (bushyClosure k B) :=
  bushyClosure_eq_self_iff.mp (bushyClosure_bushyClosure k B)

/-- Minimality: `bushyClosure k A` is contained in every $k$-bushy-closed superset of `A`. -/
theorem IsBushyClosed.bushyClosure_subset {k : ℕ} {A B : Set (List ℕ)}
    (hB : IsBushyClosed k B) (hsub : A ⊆ B) : bushyClosure k A ⊆ B :=
  (bushyClosure_mono_set hsub).trans (isBushyClosed_iff_bushyClosure_subset.mp hB)

/-- The empty set is $k$-bushy-closed for every `k : ℕ`. -/
theorem isBushyClosed_empty (k : ℕ) : IsBushyClosed k ∅ :=
  fun σ hbig ↦ False.elim ((isSmallAbove_iff.mp (isSmallAbove_empty k σ)) hbig)

/-- `Set.univ` is $k$-bushy-closed for every `k : ℕ`. -/
theorem isBushyClosed_univ (k : ℕ) : IsBushyClosed k Set.univ :=
  fun _ _ ↦ trivial

/-- `boundedStrings h` is $k$-bushy-closed for every bounding function `h` and `k : ℕ`. -/
theorem isBushyClosed_boundedStrings (h : ℕ → ℕ) (k : ℕ) :
    IsBushyClosed k (boundedStrings h) :=
  fun _ hbig ↦ hbig.mem_boundedStrings Set.Subset.rfl

/-- `IsBushyClosed` is monotone in the branching parameter `k`. -/
theorem IsBushyClosed.mono_k {k₁ k₂ : ℕ} {B : Set (List ℕ)}
    (h : IsBushyClosed k₁ B) (hk : k₁ ≤ k₂) : IsBushyClosed k₂ B :=
  fun _ hbig ↦ h (hbig.anti_k hk)

/-- The intersection of two $k$-bushy-closed sets is $k$-bushy-closed. -/
theorem IsBushyClosed.inter {k : ℕ} {B₁ B₂ : Set (List ℕ)}
    (h₁ : IsBushyClosed k B₁) (h₂ : IsBushyClosed k B₂) : IsBushyClosed k (B₁ ∩ B₂) :=
  fun _ hbig ↦ ⟨h₁ (hbig.mono_set Set.inter_subset_left),
    h₂ (hbig.mono_set Set.inter_subset_right)⟩

/-- An arbitrary intersection of $k$-bushy-closed sets is $k$-bushy-closed. -/
theorem IsBushyClosed.sInter {k : ℕ} {ℬ : Set (Set (List ℕ))}
    (hℬ : ∀ B ∈ ℬ, IsBushyClosed k B) : IsBushyClosed k (⋂₀ ℬ) :=
  fun _ hbig B hB ↦ hℬ B hB (hbig.mono_set (Set.sInter_subset_of_mem hB))

/-- An indexed intersection of $k$-bushy-closed sets is $k$-bushy-closed. -/
theorem IsBushyClosed.iInter {ι : Type*} {k : ℕ} {B : ι → Set (List ℕ)}
    (hB : ∀ i, IsBushyClosed k (B i)) : IsBushyClosed k (⋂ i, B i) :=
  fun _ hbig ↦ Set.mem_iInter.mpr fun i ↦ hB i (hbig.mono_set (Set.iInter_subset B i))

/-- Intersecting a $k$-bushy-closed set with `boundedStrings h` preserves $k$-bushy-closedness. -/
theorem isBushyClosed_inter_boundedStrings (h : ℕ → ℕ) {k : ℕ} {B : Set (List ℕ)}
    (hB : IsBushyClosed k B) : IsBushyClosed k (B ∩ boundedStrings h) :=
  hB.inter (isBushyClosed_boundedStrings h k)

end BushyClosed

/-! ### Forcing extension lemmas outside bushy closures -/

section ForcingExtensions

/-- If `A` is $k$-big above `σ` and `B` is $k$-small above `σ`, then `A` contains an extension
`τ` of `σ` above which `B` remains $k$-small (and in particular `τ ∉ B`). -/
theorem exists_extension_isSmallAbove_of_isBigAbove {k : ℕ} {σ : List ℕ} {A B : Set (List ℕ)}
    (hA : IsBigAbove k σ A) (hB : IsSmallAbove k σ B) :
    ∃ τ ∈ A, σ <+: τ ∧ IsSmallAbove k τ B := by
  by_contra h
  push Not at h
  have hbig_inter : IsBigAbove k σ (A ∩ {τ | σ <+: τ}) :=
    isBigAbove_inter_extensions_iff.mpr hA
  have hbig_B : IsBigAbove k σ (⋃ τ ∈ A ∩ {τ | σ <+: τ}, B) :=
    hbig_inter.concat fun τ ⟨hτA, hστ⟩ ↦ (isSmallAbove_iff.not_left.mp (h τ hτA hστ))
  exact isSmallAbove_iff.mp hB (hbig_B.mono_set (Set.iUnion₂_subset fun _ _ ↦ Set.Subset.rfl))

/-- Core forcing extension lemma: if `A` is $k$-big above `σ`, `B` is $k$-bushy-closed, and
`σ ∉ B`, then `A` contains an extension `τ` of `σ` avoiding `B` above which `B` remains
$k$-small. -/
theorem exists_extension_notMem_of_isBigAbove_and_isBushyClosed {k : ℕ} {σ : List ℕ}
    {A B : Set (List ℕ)} (hA : IsBigAbove k σ A) (hB : IsBushyClosed k B) (hσ : σ ∉ B) :
    ∃ τ ∈ A, σ <+: τ ∧ τ ∉ B ∧ IsSmallAbove k τ B := by
  obtain ⟨τ, hτA, hστ, hsmall⟩ :=
    exists_extension_isSmallAbove_of_isBigAbove hA (hB.isSmallAbove_of_notMem hσ)
  exact ⟨τ, hτA, hστ, hsmall.notMem, hsmall⟩

/-- Any finite $k$-bushy tree `T` above a stem `σ ∉ bushyClosure k B` has a leaf outside
`bushyClosure k B`. -/
theorem exists_leaf_notMem_bushyClosure {k : ℕ} {σ : List ℕ} {T B : Set (List ℕ)}
    (hfin : T.Finite) (hbushy : IsBushyAbove k σ T) (hσ : σ ∉ bushyClosure k B) :
    ∃ τ ∈ treeLeaves T, τ ∉ bushyClosure k B := by
  by_contra h
  push Not at h
  have hbig : IsBigAbove k σ (bushyClosure k B) :=
    isBigAbove_iff.mpr ⟨T, hfin, hbushy, h⟩
  exact (notMem_bushyClosure_iff.mp hσ) (isBigAbove_bushyClosure_iff.mp hbig)

/-- Upward one-step extension outside `bushyClosure k B` inside $h^{<\omega}$: if
`σ ∈ boundedStrings h` avoids `bushyClosure k B`, `1 ≤ k`, and `k ≤ h σ.length`, then there
exists `a < h σ.length` with `σ ++ [a] ∈ boundedStrings h` and `σ ++ [a] ∉ bushyClosure k B`
(hence also `σ ++ [a] ∉ B`). -/
theorem exists_child_notMem_bushyClosure {h : ℕ → ℕ} {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)}
    (hσ_bnd : σ ∈ boundedStrings h) (hσ_not : σ ∉ bushyClosure k B) (hk : 1 ≤ k)
    (hk_le : k ≤ h σ.length) :
    ∃ a < h σ.length, σ ++ [a] ∈ boundedStrings h ∧ σ ++ [a] ∉ bushyClosure k B := by
  let S : Set ℕ := (Finset.range (h σ.length) : Set ℕ)
  have hS_fin : S.Finite := Finset.finite_toSet _
  have hS_ne : S.Nonempty := ⟨0, by simp only [S, Finset.mem_coe, Finset.mem_range]; omega⟩
  have hS_card : (k : ℕ∞) ≤ S.encard := by
    simp only [S, Set.encard_coe_eq_coe_finsetCard, Finset.card_range, Nat.cast_le]
    exact hk_le
  obtain ⟨τ, hτ_leaf, hτ_not⟩ := exists_leaf_notMem_bushyClosure
    (finite_heightOneTree hS_fin) (isBushyAbove_heightOneTree hS_card) hσ_not
  obtain ⟨a, haS, rfl⟩ := treeLeaves_heightOneTree_subset hS_ne hτ_leaf
  have ha_lt : a < h σ.length := by simpa only [S, Finset.mem_coe, Finset.mem_range] using haS
  exact ⟨a, ha_lt, append_singleton_mem_boundedStrings_iff.mpr ⟨hσ_bnd, ha_lt⟩, hτ_not⟩

end ForcingExtensions

/-! ### Examples and sharpness -/

section Examples

/-- `bushyClosure 2 {[0], [1]}` is $2$-bushy-closed. -/
theorem isBushyClosed_bushyClosure_two_pair_children :
    IsBushyClosed 2 (bushyClosure 2 ({[0], [1]} : Set (List ℕ))) :=
  isBushyClosed_bushyClosure 2 {[0], [1]}

/-- The empty string belongs to `bushyClosure 2 {[0], [1]}`, showing that the $2$-bushy closure
strictly enlarges `{[0], [1]}`. -/
theorem nil_mem_bushyClosure_two_pair_children :
    ([] : List ℕ) ∈ bushyClosure 2 ({[0], [1]} : Set (List ℕ)) :=
  mem_bushyClosure_iff.mpr isBigAbove_two_pair_children

/-- `{[0], [1]}` is not $2$-bushy-closed because `[]` is $2$-big above `{[0], [1]}` yet
`[] ∉ {[0], [1]}`. -/
theorem not_isBushyClosed_two_pair_children :
    ¬ IsBushyClosed 2 ({[0], [1]} : Set (List ℕ)) := by
  intro hclosed
  have hmem : ([] : List ℕ) ∈ ({[0], [1]} : Set (List ℕ)) :=
    hclosed isBigAbove_two_pair_children
  simp at hmem

/-- Strictness of `bushyClosure_inter_boundedStrings`: taking `h := fun _ ↦ 0` and
`B := {[0], [1]}`, we have `bushyClosure 2 (B ∩ boundedStrings h) = ∅` while
`[] ∈ bushyClosure 2 B ∩ boundedStrings h`, so equality fails in general. -/
theorem bushyClosure_inter_boundedStrings_ne :
    bushyClosure 2 (({[0], [1]} : Set (List ℕ)) ∩ boundedStrings (fun _ ↦ 0)) ≠
      bushyClosure 2 ({[0], [1]} : Set (List ℕ)) ∩ boundedStrings (fun _ ↦ 0) := by
  have hinter : ({[0], [1]} : Set (List ℕ)) ∩ boundedStrings (fun _ ↦ 0) = ∅ := by
    ext σ
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_boundedStrings_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) h
    · exact Nat.not_lt_zero _ (h 0 (by simp))
    · exact Nat.not_lt_zero _ (h 0 (by simp))
  intro heq
  have hnil : ([] : List ℕ) ∈
      bushyClosure 2 ({[0], [1]} : Set (List ℕ)) ∩ boundedStrings (fun _ ↦ 0) :=
    ⟨nil_mem_bushyClosure_two_pair_children, nil_mem_boundedStrings (fun _ ↦ 0)⟩
  rw [← heq, hinter, bushyClosure_empty] at hnil
  exact hnil

end Examples

end Computability
