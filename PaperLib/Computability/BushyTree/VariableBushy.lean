module

public import PaperLib.Computability.BushyTree.Closure
public import Mathlib.Topology.Constructions

import PaperLib.Computability.TuringDegree.SingleOracle.Use.Compactness
import Mathlib.Topology.Compactness.Compact

/-!
# Variable-Branching Bushy Trees, Exact Thinning, and Tree-Path Compactness

Extends `PaperLib.Computability.BushyTree.Basic` and
`PaperLib.Computability.BushyTree.Closure` with sharp `(k₁ + k₂ - 1)` constant-bushiness
smallness preservation, function-valued (`h : ℕ → ℕ`) bushy trees, big/small sets, and closures,
exact thinning (`1 ≤ h₁ n`), infinite tree paths on leafless trees, and Baire-space compactness for
`b`-bounded prefix trees.

## Main declarations

- Sharp `(k₁ + k₂ - 1)` constant splitting:
  `Computability.exists_subset_isBushyAbove_of_treeLeaves_subset_union_sub_one`,
  `Computability.IsBigAbove.of_union_sub_one`, `Computability.IsSmallAbove.union_sub_one`,
  `Computability.not_isSmallAbove_zero_add_two_sub_one_singleton`.
- Variable bushiness & closures: `Computability.IsFunBushyAbove`,
  `Computability.IsExactFunBushyAbove`, `Computability.HasNoLeaves`,
  `Computability.IsFunBigAbove`, `Computability.IsFunSmallAbove`, `Computability.funBushyClosure`,
  `Computability.IsFunBushyClosed`, `Computability.isFunBushyAbove_const_iff`,
  `Computability.isFunBigAbove_const_iff`, `Computability.isFunSmallAbove_const_iff`,
  `Computability.funBushyClosure_const`, `Computability.isFunBushyClosed_const_iff`,
  `Computability.IsExactFunBushyAbove.isFunBushyAbove`.
- Combinatorics & thinning: `Computability.IsFunBigAbove.mono`,
  `Computability.IsFunSmallAbove.mono`, `Computability.isFunBigAbove_of_mem`,
  `Computability.isFunSmallAbove_empty`, `Computability.IsFunBigAbove.concat`,
  `Computability.exists_subset_isFunBushyAbove_of_treeLeaves_subset_union`,
  `Computability.exists_subset_isFunBushyAbove_of_treeLeaves_subset_union_sub_one`,
  `Computability.IsFunBigAbove.of_union`, `Computability.IsFunSmallAbove.union`,
  `Computability.IsFunSmallAbove.union_sub_one`, `Computability.IsFunSmallAbove.biUnion`,
  `Computability.isFunBigAbove_funBushyClosure_iff`,
  `Computability.isFunSmallAbove_funBushyClosure`, `Computability.funBushyClosure_funBushyClosure`,
  `Computability.isFunBushyClosed_funBushyClosure`,
  `Computability.exists_extension_isFunSmallAbove_of_isFunBigAbove`,
  `Computability.isFunSmallAbove_union_of_not_isPrefix`,
  `Computability.exists_isExactFunBushyAbove_subset`.
- Tree paths & compactness: `Computability.exists_isTreePath_of_hasNoLeaves`,
  `Computability.isCompact_isTreePath_of_subset_boundedStrings`.
-/

@[expose] public section

namespace Computability

/-! ### Private tree-grafting and prefix helpers -/

private lemma eq_of_isPrefix_of_length_eq' {σ τ : List ℕ}
    (hpre : σ <+: τ) (hlen : σ.length = τ.length) : σ = τ := by
  rw [List.prefix_iff_eq_take.mp hpre, hlen, List.take_length]

private lemma graft_children_props {T : Set (List ℕ)} (hT_fin : T.Finite)
    (hT_pref : IsPrefixTree T) {τ : List ℕ} (hτ : τ ∈ T)
    {C : Set (List ℕ)} (hC_sub : C ⊆ immediateChildren T τ) (hC_ne : C.Nonempty)
    {U : List ℕ → Set (List ℕ)} (hU_sub : ∀ c ∈ C, U c ⊆ T)
    (hU_fin : ∀ c ∈ C, (U c).Finite) (hU_pref : ∀ c ∈ C, IsPrefixTree (U c))
    (hU_stem : ∀ c ∈ C, HasTreeStem c (U c)) :
    let W : Set (List ℕ) := prefixes τ ∪ ⋃ c ∈ C, U c
    W ⊆ T ∧ W.Finite ∧ IsPrefixTree W ∧ HasTreeStem τ W ∧ immediateChildren W τ = C ∧
      (∀ ρ ∈ W, τ <+: ρ → ρ ≠ τ → ∃ c ∈ C, c <+: ρ ∧ ρ ∈ U c ∧
        immediateChildren W ρ = immediateChildren (U c) ρ ∧
        (¬ IsTreeLeaf W ρ → ¬ IsTreeLeaf (U c) ρ)) ∧
      treeLeaves W ⊆ ⋃ c ∈ C, treeLeaves (U c) := by
  intro W
  have hC_fin : C.Finite := hT_fin.subset (hC_sub.trans (immediateChildren_subset T τ))
  have hc_len : ∀ c ∈ C, c.length = τ.length + 1 := fun c hc ↦ by
    obtain ⟨a, rfl⟩ := (hC_sub hc).2; simp
  have hc_pre : ∀ c ∈ C, τ <+: c := fun c hc ↦ by
    obtain ⟨a, rfl⟩ := (hC_sub hc).2; exact List.prefix_append τ [a]
  have hU_sub_W : ∀ c ∈ C, U c ⊆ W := fun c hc _ hx ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨c, hc, hx⟩)
  have hW_sub : W ⊆ T := Set.union_subset (fun _ hρ ↦ hT_pref hτ hρ)
    (Set.iUnion₂_subset fun c hc ↦ hU_sub c hc)
  have hW_fin : W.Finite := (finite_prefixes τ).union (hC_fin.biUnion hU_fin)
  have hW_pref : IsPrefixTree W := (isPrefixTree_prefixes τ).union (IsPrefixTree.biUnion hU_pref)
  have hW_stem : HasTreeStem τ W := ⟨Or.inl (List.prefix_refl τ), by
    rintro ρ (hρ | hρ)
    · exact Or.inr hρ
    · rcases Set.mem_iUnion₂.mp hρ with ⟨c, hc, hρc⟩
      refine ((hU_stem c hc).2 ρ hρc).elim (fun h ↦ Or.inl ((hc_pre c hc).trans h)) fun h ↦ ?_
      obtain ⟨a, ha⟩ := (hC_sub hc).2; rw [ha] at h
      exact (isPrefix_append_singleton_iff.mp h).elim Or.inr
        (fun heq ↦ heq ▸ Or.inl (List.prefix_append τ [a]))⟩
  have hW_ch_tau : immediateChildren W τ = C := by
    ext ρ; simp only [mem_immediateChildren_iff]
    refine ⟨?_, fun hc ↦ ⟨hU_sub_W ρ hc (hU_stem ρ hc).1, (hC_sub hc).2⟩⟩
    rintro ⟨hρW | hρU, a, rfl⟩
    · have hle := hρW.length_le; simp at hle
    · rcases Set.mem_iUnion₂.mp hρU with ⟨c, hc, hρc⟩
      have hlen : c.length = (τ ++ [a]).length := by rw [hc_len c hc]; simp
      rcases (hU_stem c hc).2 (τ ++ [a]) hρc with h | h
      · obtain rfl := eq_of_isPrefix_of_length_eq' h hlen; exact hc
      · obtain rfl := eq_of_isPrefix_of_length_eq' h hlen.symm; exact hc
  have hW_node : ∀ ρ ∈ W, τ <+: ρ → ρ ≠ τ → ∃ c ∈ C, c <+: ρ ∧ ρ ∈ U c ∧
      immediateChildren W ρ = immediateChildren (U c) ρ ∧
      (¬ IsTreeLeaf W ρ → ¬ IsTreeLeaf (U c) ρ) := by
    intro ρ hρ hτρ hρne
    have hρ_not : ¬ ρ <+: τ := fun hp ↦ hρne (isPrefix_antisymm hp hτρ)
    rcases hρ with hρ | hρ
    · exact absurd hρ hρ_not
    · rcases Set.mem_iUnion₂.mp hρ with ⟨c, hc, hρU⟩
      have hcρ : c <+: ρ := ((hU_stem c hc).2 ρ hρU).elim id fun hp ↦ by
        obtain ⟨a, ha⟩ := (hC_sub hc).2; rw [ha] at hp
        exact (isPrefix_append_singleton_iff.mp hp).elim (fun h ↦ absurd h hρ_not) (fun h ↦ by
          rw [ha, h])
      have hch_eq : immediateChildren W ρ = immediateChildren (U c) ρ := by
        ext γ; simp only [mem_immediateChildren_iff]
        refine ⟨?_, fun ⟨hγU, a, hγ⟩ ↦ ⟨hU_sub_W c hc hγU, a, hγ⟩⟩
        rintro ⟨hγW, a, rfl⟩; refine ⟨?_, a, rfl⟩
        have hρlen : τ.length + 1 ≤ ρ.length := by
          have := hcρ.length_le; have := hc_len c hc; omega
        rcases hγW with hγτ | hγU
        · have hle := hγτ.length_le; simp only [List.length_append, List.length_singleton] at hle
          omega
        · rcases Set.mem_iUnion₂.mp hγU with ⟨c', hc', hγU'⟩
          have hc'γ : c' <+: ρ ++ [a] := ((hU_stem c' hc').2 (ρ ++ [a]) hγU').elim id fun h ↦ by
            have hle := h.length_le; have := hc_len c' hc'
            simp only [List.length_append, List.length_singleton] at hle; omega
          have heqc : c' = c := (isPrefix_or_isPrefix_of_isPrefix_right hc'γ
            (hcρ.trans (List.prefix_append ρ [a]))).elim
            (fun h ↦ eq_of_isPrefix_of_length_eq' h (by rw [hc_len c' hc', hc_len c hc]))
            (fun h ↦ (eq_of_isPrefix_of_length_eq' h (by rw [hc_len c hc, hc_len c' hc'])).symm)
          subst heqc; exact hγU'
      refine ⟨c, hc, hcρ, hρU, hch_eq, fun hnl hleafU ↦ ?_⟩
      rw [isTreeLeaf_iff_immediateChildren_eq_empty (hU_pref c hc) hρU] at hleafU
      rw [isTreeLeaf_iff_immediateChildren_eq_empty hW_pref
        (Or.inr (Set.mem_iUnion₂.mpr ⟨c, hc, hρU⟩))] at hnl
      change immediateChildren W ρ ≠ ∅ at hnl; exact hnl (hch_eq.trans hleafU)
  have hW_leaves : treeLeaves W ⊆ ⋃ c ∈ C, treeLeaves (U c) := fun ρ hρ ↦ by
    rcases hρ.1 with hρτ | hρU
    · exfalso; obtain ⟨c, hc⟩ := hC_ne
      have hce := congrArg List.length
        (hρ.2 c (hU_sub_W c hc (hU_stem c hc).1) (hρτ.trans (hc_pre c hc)))
      have := hρτ.length_le; have := hc_len c hc; omega
    · rcases Set.mem_iUnion₂.mp hρU with ⟨c, hc, hρc⟩
      exact Set.mem_iUnion₂.mpr ⟨c, hc, hρc, fun γ hγ hργ ↦ hρ.2 γ (hU_sub_W c hc hγ) hργ⟩
  exact ⟨hW_sub, hW_fin, hW_pref, hW_stem, hW_ch_tau, hW_node, hW_leaves⟩

/-! ### Variable-branching bushy trees and leafless trees -/

section FunBushyTrees

/-- A tree `T` is `h`-bushy above `σ` if it is a prefix tree with stem `σ` and every non-leaf
extension `τ` of `σ` in `T` has at least `h τ.length` immediate children (`Set.encard`). -/
def IsFunBushyAbove (h : ℕ → ℕ) (σ : List ℕ) (T : Set (List ℕ)) : Prop :=
  IsPrefixTree T ∧ HasTreeStem σ T ∧
    ∀ τ ∈ T, σ <+: τ → ¬ IsTreeLeaf T τ → (h τ.length : ℕ∞) ≤ (immediateChildren T τ).encard

lemma isFunBushyAbove_def (h : ℕ → ℕ) (σ : List ℕ) (T : Set (List ℕ)) :
    IsFunBushyAbove h σ T = (IsPrefixTree T ∧ HasTreeStem σ T ∧
      ∀ τ ∈ T, σ <+: τ → ¬ IsTreeLeaf T τ → (h τ.length : ℕ∞) ≤ (immediateChildren T τ).encard) :=
  rfl

@[grind =] lemma isFunBushyAbove_iff {h : ℕ → ℕ} {σ : List ℕ} {T : Set (List ℕ)} :
    IsFunBushyAbove h σ T ↔ IsPrefixTree T ∧ HasTreeStem σ T ∧
      ∀ τ ∈ T, σ <+: τ → ¬ IsTreeLeaf T τ → (h τ.length : ℕ∞) ≤ (immediateChildren T τ).encard :=
  Iff.rfl

lemma IsFunBushyAbove.isPrefixTree {h : ℕ → ℕ} {σ : List ℕ} {T : Set (List ℕ)}
    (hT : IsFunBushyAbove h σ T) : IsPrefixTree T := hT.1

lemma IsFunBushyAbove.hasTreeStem {h : ℕ → ℕ} {σ : List ℕ} {T : Set (List ℕ)}
    (hT : IsFunBushyAbove h σ T) : HasTreeStem σ T := hT.2.1

/-- Bridge between function-valued bushiness on a constant function and `IsBushyAbove`. -/
@[simp] theorem isFunBushyAbove_const_iff {k : ℕ} {σ : List ℕ} {T : Set (List ℕ)} :
    IsFunBushyAbove (fun _ ↦ k) σ T ↔ IsBushyAbove k σ T := Iff.rfl

lemma isFunBushyAbove_prefixes (h : ℕ → ℕ) (σ : List ℕ) : IsFunBushyAbove h σ (prefixes σ) :=
  ⟨isPrefixTree_prefixes σ, hasTreeStem_prefixes_of_isPrefix (List.prefix_refl σ), fun τ hτ hστ ↦ by
    obtain rfl : τ = σ := isPrefix_antisymm hτ hστ
    exact absurd (by rw [← mem_treeLeaves_iff, treeLeaves_prefixes]; rfl)⟩

lemma IsFunBushyAbove.anti_fun {h₁ h₂ : ℕ → ℕ} {σ : List ℕ} {T : Set (List ℕ)}
    (hT : IsFunBushyAbove h₂ σ T) (hle : ∀ n, h₁ n ≤ h₂ n) : IsFunBushyAbove h₁ σ T :=
  ⟨hT.1, hT.2.1, fun τ hτ hστ hnl ↦ le_trans (Nat.cast_le.mpr (hle τ.length)) (hT.2.2 τ hτ hστ hnl)⟩

/-- `boundedExtTree b σ m` is `h`-bushy above `σ` whenever `σ ∈ boundedStrings b`,
`σ.length ≤ m`, and `h i ≤ b i` for all `σ.length ≤ i < m`. -/
theorem isFunBushyAbove_boundedExtTree {b h : ℕ → ℕ} {σ : List ℕ} {m : ℕ}
    (hσ : σ ∈ boundedStrings b) (hm : σ.length ≤ m)
    (hle : ∀ i, σ.length ≤ i → i < m → h i ≤ b i) :
    IsFunBushyAbove h σ (boundedExtTree b σ m) := by
  refine ⟨isPrefixTree_boundedExtTree b σ m, hasTreeStem_boundedExtTree hσ hm, ?_⟩
  intro τ hτ hστ hnl
  have hlt : τ.length < m := lt_of_le_of_ne hτ.2.2 fun heq ↦ hnl ⟨hτ, fun ρ hρ hτρ ↦
    (eq_of_isPrefix_of_length_eq' hτρ (le_antisymm hτρ.length_le (hρ.2.2.trans_eq heq.symm))).symm⟩
  have hsub : (fun a : ℕ ↦ τ ++ [a]) '' Set.Iio (b τ.length) ⊆
      immediateChildren (boundedExtTree b σ m) τ := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨append_singleton_mem_boundedStrings_iff.mpr ⟨hτ.1, ha⟩,
      Or.inl (hστ.trans (List.prefix_append τ [a])), by simp; omega⟩, a, rfl⟩
  have hcard : ((fun a : ℕ ↦ τ ++ [a]) '' Set.Iio (b τ.length)).encard = (b τ.length : ℕ∞) := by
    rw [Function.Injective.encard_image (fun _ _ hab ↦ by simpa using hab),
      show Set.Iio (b τ.length) = (Finset.range (b τ.length) : Set ℕ) by ext x; simp,
      Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  exact le_trans (Nat.cast_le.mpr (hle τ.length hστ.length_le hlt))
    (hcard ▸ Set.encard_le_encard hsub)

/-- A tree `T` is exact `h`-bushy above `σ` if it is a prefix tree with stem `σ` and every
non-leaf extension `τ` of `σ` in `T` has precisely `h τ.length` immediate children. -/
def IsExactFunBushyAbove (h : ℕ → ℕ) (σ : List ℕ) (T : Set (List ℕ)) : Prop :=
  IsPrefixTree T ∧ HasTreeStem σ T ∧
    ∀ τ ∈ T, σ <+: τ → ¬ IsTreeLeaf T τ → (immediateChildren T τ).encard = (h τ.length : ℕ∞)

lemma isExactFunBushyAbove_def (h : ℕ → ℕ) (σ : List ℕ) (T : Set (List ℕ)) :
    IsExactFunBushyAbove h σ T = (IsPrefixTree T ∧ HasTreeStem σ T ∧
      ∀ τ ∈ T, σ <+: τ → ¬ IsTreeLeaf T τ → (immediateChildren T τ).encard = (h τ.length : ℕ∞)) :=
  rfl

@[simp, grind =] lemma isExactFunBushyAbove_iff {h : ℕ → ℕ} {σ : List ℕ} {T : Set (List ℕ)} :
    IsExactFunBushyAbove h σ T ↔ IsPrefixTree T ∧ HasTreeStem σ T ∧
      ∀ τ ∈ T, σ <+: τ → ¬ IsTreeLeaf T τ → (immediateChildren T τ).encard = (h τ.length : ℕ∞) :=
  Iff.rfl

lemma IsExactFunBushyAbove.isPrefixTree {h : ℕ → ℕ} {σ : List ℕ} {T : Set (List ℕ)}
    (hT : IsExactFunBushyAbove h σ T) : IsPrefixTree T := hT.1

lemma IsExactFunBushyAbove.hasTreeStem {h : ℕ → ℕ} {σ : List ℕ} {T : Set (List ℕ)}
    (hT : IsExactFunBushyAbove h σ T) : HasTreeStem σ T := hT.2.1

/-- Every exact `h`-bushy tree above `σ` is `h`-bushy above `σ`. -/
lemma IsExactFunBushyAbove.isFunBushyAbove {h : ℕ → ℕ} {σ : List ℕ} {T : Set (List ℕ)}
    (hT : IsExactFunBushyAbove h σ T) : IsFunBushyAbove h σ T :=
  ⟨hT.1, hT.2.1, fun τ hτ hστ hnl ↦ le_of_eq (hT.2.2 τ hτ hστ hnl).symm⟩

lemma isExactFunBushyAbove_prefixes (h : ℕ → ℕ) (σ : List ℕ) :
    IsExactFunBushyAbove h σ (prefixes σ) :=
  ⟨isPrefixTree_prefixes σ, hasTreeStem_prefixes_of_isPrefix (List.prefix_refl σ), fun τ hτ hστ ↦ by
    obtain rfl : τ = σ := isPrefix_antisymm hτ hστ
    exact absurd (by rw [← mem_treeLeaves_iff, treeLeaves_prefixes]; rfl)⟩

/-- A tree `T` has no leaves if no node `τ ∈ T` is a leaf of `T`. -/
def HasNoLeaves (T : Set (List ℕ)) : Prop :=
  ∀ τ ∈ T, ¬ IsTreeLeaf T τ

lemma hasNoLeaves_def (T : Set (List ℕ)) : HasNoLeaves T = ∀ τ ∈ T, ¬ IsTreeLeaf T τ := rfl

@[simp, grind =] lemma hasNoLeaves_iff {T : Set (List ℕ)} :
    HasNoLeaves T ↔ ∀ τ ∈ T, ¬ IsTreeLeaf T τ := Iff.rfl

/-- In a prefix tree, having no leaves means every node `τ ∈ T` admits a child in `T`. -/
theorem hasNoLeaves_iff_forall_exists_append_singleton {T : Set (List ℕ)} (hpref : IsPrefixTree T) :
    HasNoLeaves T ↔ ∀ τ ∈ T, ∃ a : ℕ, τ ++ [a] ∈ T := by
  simp only [hasNoLeaves_iff]
  refine forall_congr' fun τ ↦ imp_congr_right fun hτ ↦ ?_
  rw [isTreeLeaf_iff_immediateChildren_eq_empty hpref hτ, ← ne_eq, ← Set.nonempty_iff_ne_empty]
  exact ⟨fun ⟨_, hρ, a, h⟩ ↦ ⟨a, h ▸ hρ⟩, fun ⟨a, ha⟩ ↦ ⟨τ ++ [a], ha, a, rfl⟩⟩

end FunBushyTrees

/-! ### Variable-bushiness big sets, small sets, closures, and closed sets -/

section FunBigSmallAndClosure

/-- A set `B : Set (List ℕ)` is `h`-big above `σ` if there exists a finite `h`-bushy tree `T`
above `σ` all of whose leaves belong to `B`. -/
def IsFunBigAbove (h : ℕ → ℕ) (σ : List ℕ) (B : Set (List ℕ)) : Prop :=
  ∃ T : Set (List ℕ), T.Finite ∧ IsFunBushyAbove h σ T ∧ treeLeaves T ⊆ B

lemma isFunBigAbove_def (h : ℕ → ℕ) (σ : List ℕ) (B : Set (List ℕ)) :
    IsFunBigAbove h σ B =
      ∃ T : Set (List ℕ), T.Finite ∧ IsFunBushyAbove h σ T ∧ treeLeaves T ⊆ B := rfl

@[grind =] lemma isFunBigAbove_iff {h : ℕ → ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    IsFunBigAbove h σ B ↔
      ∃ T : Set (List ℕ), T.Finite ∧ IsFunBushyAbove h σ T ∧ treeLeaves T ⊆ B := Iff.rfl

/-- Bridge between `IsFunBigAbove` on a constant function and `IsBigAbove`. -/
@[simp] theorem isFunBigAbove_const_iff {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    IsFunBigAbove (fun _ ↦ k) σ B ↔ IsBigAbove k σ B := Iff.rfl

/-- Any set containing the stem `σ` is `h`-big above `σ` for every `h : ℕ → ℕ`. -/
lemma isFunBigAbove_of_mem (h : ℕ → ℕ) {σ : List ℕ} {B : Set (List ℕ)} (hσ : σ ∈ B) :
    IsFunBigAbove h σ B :=
  ⟨prefixes σ, finite_prefixes σ, isFunBushyAbove_prefixes h σ, by
    rw [treeLeaves_prefixes]; exact Set.singleton_subset_iff.mpr hσ⟩

/-- Combined monotonicity in `B` and antitonicity in `h` for `IsFunBigAbove`. -/
lemma IsFunBigAbove.mono {h₁ h₂ : ℕ → ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (hbig : IsFunBigAbove h₂ σ B₁) (hle : ∀ n, h₁ n ≤ h₂ n) (hsub : B₁ ⊆ B₂) :
    IsFunBigAbove h₁ σ B₂ :=
  let ⟨T, hfin, hbushy, hleaves⟩ := hbig
  ⟨T, hfin, hbushy.anti_fun hle, hleaves.trans hsub⟩

theorem isFunBigAbove_inter_extensions_iff {h : ℕ → ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    IsFunBigAbove h σ (B ∩ {τ | σ <+: τ}) ↔ IsFunBigAbove h σ B :=
  ⟨fun hbig ↦ hbig.mono (fun _ ↦ le_rfl) Set.inter_subset_left, fun ⟨T, hfin, hbushy, hleaves⟩ ↦
    ⟨T, hfin, hbushy, fun _ hℓ ↦ ⟨hleaves hℓ, hbushy.hasTreeStem.isPrefix_of_mem_treeLeaves hℓ⟩⟩⟩

/-- A set `B : Set (List ℕ)` is `h`-small above `σ` if it is not `h`-big above `σ`. -/
def IsFunSmallAbove (h : ℕ → ℕ) (σ : List ℕ) (B : Set (List ℕ)) : Prop := ¬ IsFunBigAbove h σ B

lemma isFunSmallAbove_def (h : ℕ → ℕ) (σ : List ℕ) (B : Set (List ℕ)) :
    IsFunSmallAbove h σ B = ¬ IsFunBigAbove h σ B := rfl

@[simp, grind =] lemma isFunSmallAbove_iff {h : ℕ → ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    IsFunSmallAbove h σ B ↔ ¬ IsFunBigAbove h σ B := Iff.rfl

/-- Bridge between `IsFunSmallAbove` on a constant function and `IsSmallAbove`. -/
theorem isFunSmallAbove_const_iff {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    IsFunSmallAbove (fun _ ↦ k) σ B ↔ IsSmallAbove k σ B := Iff.rfl

lemma IsFunSmallAbove.notMem {h : ℕ → ℕ} {σ : List ℕ} {B : Set (List ℕ)}
    (hsmall : IsFunSmallAbove h σ B) : σ ∉ B := fun hσ ↦ hsmall (isFunBigAbove_of_mem h hσ)

/-- The empty set is `h`-small above every string `σ` for every branching function `h`. -/
theorem isFunSmallAbove_empty (h : ℕ → ℕ) (σ : List ℕ) : IsFunSmallAbove h σ ∅ := by
  rintro ⟨T, hfin, hbushy, hleaves⟩
  obtain ⟨ℓ, hℓ, _⟩ := exists_mem_treeLeaves_of_mem hfin hbushy.hasTreeStem.1
  exact hleaves hℓ

/-- Combined monotonicity in `h` and antitonicity in `B` for `IsFunSmallAbove`. -/
lemma IsFunSmallAbove.mono {h₁ h₂ : ℕ → ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (hsmall : IsFunSmallAbove h₁ σ B₂) (hle : ∀ n, h₁ n ≤ h₂ n) (hsub : B₁ ⊆ B₂) :
    IsFunSmallAbove h₂ σ B₁ := fun hbig ↦ hsmall (hbig.mono hle hsub)

/-- The `h`-bushy closure of `B`: the set of all stems `σ` above which `B` is `h`-big. -/
def funBushyClosure (h : ℕ → ℕ) (B : Set (List ℕ)) : Set (List ℕ) := {σ | IsFunBigAbove h σ B}

lemma funBushyClosure_def (h : ℕ → ℕ) (B : Set (List ℕ)) :
    funBushyClosure h B = {σ | IsFunBigAbove h σ B} := rfl

@[simp, grind =] lemma mem_funBushyClosure_iff {h : ℕ → ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    σ ∈ funBushyClosure h B ↔ IsFunBigAbove h σ B := Iff.rfl

/-- Bridge between `funBushyClosure` on a constant function and `bushyClosure`. -/
@[simp] theorem funBushyClosure_const (k : ℕ) (B : Set (List ℕ)) :
    funBushyClosure (fun _ ↦ k) B = bushyClosure k B := rfl

theorem subset_funBushyClosure (h : ℕ → ℕ) (B : Set (List ℕ)) : B ⊆ funBushyClosure h B :=
  fun _ hσ ↦ isFunBigAbove_of_mem h hσ

@[simp] theorem funBushyClosure_empty (h : ℕ → ℕ) : funBushyClosure h ∅ = ∅ := by
  ext σ; simp only [mem_funBushyClosure_iff, Set.mem_empty_iff_false, iff_false]
  exact isFunSmallAbove_empty h σ

@[simp] theorem funBushyClosure_univ (h : ℕ → ℕ) : funBushyClosure h Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_funBushyClosure h Set.univ)

/-- A set `B : Set (List ℕ)` is `h`-bushy-closed if every stem `σ` above which `B` is `h`-big
already belongs to `B`. -/
def IsFunBushyClosed (h : ℕ → ℕ) (B : Set (List ℕ)) : Prop := ∀ ⦃σ⦄, IsFunBigAbove h σ B → σ ∈ B

lemma isFunBushyClosed_def (h : ℕ → ℕ) (B : Set (List ℕ)) :
    IsFunBushyClosed h B = ∀ ⦃σ⦄, IsFunBigAbove h σ B → σ ∈ B := rfl

@[grind =] lemma isFunBushyClosed_iff {h : ℕ → ℕ} {B : Set (List ℕ)} :
    IsFunBushyClosed h B ↔ ∀ ⦃σ⦄, IsFunBigAbove h σ B → σ ∈ B := Iff.rfl

/-- Bridge between `IsFunBushyClosed` on a constant function and `IsBushyClosed`. -/
@[simp] theorem isFunBushyClosed_const_iff {k : ℕ} {B : Set (List ℕ)} :
    IsFunBushyClosed (fun _ ↦ k) B ↔ IsBushyClosed k B := Iff.rfl

theorem funBushyClosure_eq_self_iff {h : ℕ → ℕ} {B : Set (List ℕ)} :
    funBushyClosure h B = B ↔ IsFunBushyClosed h B :=
  ⟨fun hEq _ hbig ↦ hEq ▸ hbig, fun hC ↦ Set.Subset.antisymm hC (subset_funBushyClosure h B)⟩

end FunBigSmallAndClosure

/-! ### Concatenation, closure idempotence, and forcing extensions -/

section ConcatAndClosure

/-- Variable-bushiness Concatenation Lemma: if `A` is `h`-big above `σ` and `C τ` is `h`-big
above `τ` for every `τ ∈ A`, then `⋃ τ ∈ A, C τ` is `h`-big above `σ`. -/
theorem IsFunBigAbove.concat {h : ℕ → ℕ} {σ : List ℕ} {A : Set (List ℕ)}
    {C : List ℕ → Set (List ℕ)} (hA : IsFunBigAbove h σ A)
    (hC : ∀ τ ∈ A, IsFunBigAbove h τ (C τ)) : IsFunBigAbove h σ (⋃ τ ∈ A, C τ) := by
  classical
  rcases hA with ⟨T, hT_fin, hT_bushy, hT_leaves⟩
  have hex : ∀ ℓ ∈ treeLeaves T,
      ∃ U : Set (List ℕ), U.Finite ∧ IsFunBushyAbove h ℓ U ∧ treeLeaves U ⊆ C ℓ :=
    fun ℓ hℓ ↦ hC ℓ (hT_leaves hℓ)
  let U : List ℕ → Set (List ℕ) := fun ℓ ↦ if hℓ : ℓ ∈ treeLeaves T then (hex ℓ hℓ).choose else ∅
  have hU_bushy : ∀ ℓ ∈ treeLeaves T, IsFunBushyAbove h ℓ (U ℓ) := fun ℓ hℓ ↦ by
    simp only [U, dite_eq_left hℓ]; exact (hex ℓ hℓ).choose_spec.2.1
  let W : Set (List ℕ) := T ∪ ⋃ ℓ ∈ treeLeaves T, U ℓ
  have hU_sub_W : ∀ ℓ ∈ treeLeaves T, U ℓ ⊆ W := fun ℓ hℓ _ hx ↦
    Or.inr (Set.mem_iUnion₂.mpr ⟨ℓ, hℓ, hx⟩)
  have hW_fin : W.Finite := hT_fin.union ((hT_fin.subset (treeLeaves_subset T)).biUnion
    fun ℓ hℓ ↦ by simp only [U, dite_eq_left hℓ]; exact (hex ℓ hℓ).choose_spec.1)
  have hW_pref : IsPrefixTree W :=
    hT_bushy.isPrefixTree.union (IsPrefixTree.biUnion fun ℓ hℓ ↦ (hU_bushy ℓ hℓ).isPrefixTree)
  have hW_stem : HasTreeStem σ W := ⟨Or.inl hT_bushy.hasTreeStem.1, by
    rintro τ (hτ | hτ)
    · exact hT_bushy.hasTreeStem.2 τ hτ
    · rcases Set.mem_iUnion₂.mp hτ with ⟨ℓ, hℓ, hτU⟩
      exact ((hU_bushy ℓ hℓ).hasTreeStem.2 τ hτU).elim
        (fun h1 ↦ Or.inl ((hT_bushy.hasTreeStem.isPrefix_of_mem_treeLeaves hℓ).trans h1))
        (fun h1 ↦ hT_bushy.hasTreeStem.2 τ (hT_bushy.isPrefixTree hℓ.1 h1))⟩
  have hnot_leaf_U : ∀ ℓ ∈ treeLeaves T, ∀ τ ∈ U ℓ, ℓ <+: τ →
      ¬ IsTreeLeaf W τ → ¬ IsTreeLeaf (U ℓ) τ := fun ℓ hℓ τ hτU hℓτ hnl hleafU ↦
    hnl ⟨hU_sub_W ℓ hℓ hτU, fun ρ hρ hτρ ↦ by
      rcases hρ with hρT | hρU
      · obtain rfl : ρ = ℓ := hℓ.2 ρ hρT (hℓτ.trans hτρ); exact isPrefix_antisymm hℓτ hτρ
      · rcases Set.mem_iUnion₂.mp hρU with ⟨ℓ', hℓ', hρU'⟩
        rcases (hU_bushy ℓ' hℓ').hasTreeStem.2 ρ hρU' with hℓ'ρ | hρℓ'
        · have heq : ℓ' = ℓ := (isPrefix_or_isPrefix_of_isPrefix_right (hℓτ.trans hτρ) hℓ'ρ).elim
            (hℓ.2 ℓ' hℓ'.1) fun h1 ↦ (hℓ'.2 ℓ hℓ.1 h1).symm
          subst heq; exact hleafU.2 ρ hρU' hτρ
        · obtain rfl : ρ = ℓ := hℓ.2 ρ (hT_bushy.isPrefixTree hℓ'.1 hρℓ') (hℓτ.trans hτρ)
          exact isPrefix_antisymm hℓτ hτρ⟩
  have hW_bushy : IsFunBushyAbove h σ W := ⟨hW_pref, hW_stem, fun τ hτ hστ hnl ↦ by
    by_cases hτT : τ ∈ T
    · by_cases hleafT : IsTreeLeaf T τ
      · have hτU : τ ∈ U τ := (hU_bushy τ hleafT).hasTreeStem.1
        exact le_trans ((hU_bushy τ hleafT).2.2 τ hτU (List.prefix_refl τ)
          (hnot_leaf_U τ hleafT τ hτU (List.prefix_refl τ) hnl))
          (Set.encard_le_encard (immediateChildren_mono (hU_sub_W τ hleafT) τ))
      · exact le_trans (hT_bushy.2.2 τ hτT hστ hleafT)
          (Set.encard_le_encard (immediateChildren_mono Set.subset_union_left τ))
    · rcases hτ with hτ | hτ
      · exact absurd hτ hτT
      · rcases Set.mem_iUnion₂.mp hτ with ⟨ℓ, hℓ, hτU⟩
        have hℓτ : ℓ <+: τ := ((hU_bushy ℓ hℓ).hasTreeStem.2 τ hτU).elim id
          fun h1 ↦ absurd (hT_bushy.isPrefixTree hℓ.1 h1) hτT
        exact le_trans ((hU_bushy ℓ hℓ).2.2 τ hτU hℓτ (hnot_leaf_U ℓ hℓ τ hτU hℓτ hnl))
          (Set.encard_le_encard (immediateChildren_mono (hU_sub_W ℓ hℓ) τ))⟩
  refine ⟨W, hW_fin, hW_bushy, fun ρ hρ ↦ ?_⟩
  have hU_leaves : ∀ ℓ ∈ treeLeaves T, treeLeaves (U ℓ) ⊆ C ℓ := fun ℓ hℓ ↦ by
    simp only [U, dite_eq_left hℓ]; exact (hex ℓ hℓ).choose_spec.2.2
  rcases hρ.1 with hρT | hρU
  · obtain ⟨ℓ, hℓ, hρℓ⟩ := exists_mem_treeLeaves_of_mem hT_fin hρT
    obtain rfl : ℓ = ρ := hρ.2 ℓ (Or.inl hℓ.1) hρℓ
    exact Set.mem_iUnion₂.mpr ⟨ℓ, hT_leaves hℓ, hU_leaves ℓ hℓ
      ⟨(hU_bushy ℓ hℓ).hasTreeStem.1, fun γ hγ hℓγ ↦ hρ.2 γ (hU_sub_W ℓ hℓ hγ) hℓγ⟩⟩
  · rcases Set.mem_iUnion₂.mp hρU with ⟨ℓ, hℓ, hρUℓ⟩
    exact Set.mem_iUnion₂.mpr ⟨ℓ, hT_leaves hℓ, hU_leaves ℓ hℓ
      ⟨hρUℓ, fun γ hγ hργ ↦ hρ.2 γ (hU_sub_W ℓ hℓ hγ) hργ⟩⟩

/-- Small-Set Closure Lemma (bigness form) for `funBushyClosure`. -/
theorem isFunBigAbove_funBushyClosure_iff {h : ℕ → ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    IsFunBigAbove h σ (funBushyClosure h B) ↔ IsFunBigAbove h σ B :=
  ⟨fun hbig ↦ (hbig.concat (C := fun _ ↦ B) fun _ hτ ↦ mem_funBushyClosure_iff.mp hτ).mono
    (fun _ ↦ le_rfl) (Set.iUnion₂_subset fun _ _ ↦ Set.Subset.rfl),
   fun hbig ↦ hbig.mono (fun _ ↦ le_rfl) (subset_funBushyClosure h B)⟩

/-- If `B` is `h`-small above `σ`, then `funBushyClosure h B` is `h`-small above `σ`. -/
theorem isFunSmallAbove_funBushyClosure {h : ℕ → ℕ} {σ : List ℕ} {B : Set (List ℕ)}
    (hsmall : IsFunSmallAbove h σ B) : IsFunSmallAbove h σ (funBushyClosure h B) :=
  fun hbig ↦ hsmall (isFunBigAbove_funBushyClosure_iff.mp hbig)

/-- Idempotence of the `h`-bushy closure operator. -/
@[simp] theorem funBushyClosure_funBushyClosure (h : ℕ → ℕ) (B : Set (List ℕ)) :
    funBushyClosure h (funBushyClosure h B) = funBushyClosure h B := by
  ext σ; simp only [mem_funBushyClosure_iff]; exact isFunBigAbove_funBushyClosure_iff

/-- Every `h`-bushy closure `funBushyClosure h B` is `h`-bushy-closed. -/
theorem isFunBushyClosed_funBushyClosure (h : ℕ → ℕ) (B : Set (List ℕ)) :
    IsFunBushyClosed h (funBushyClosure h B) :=
  funBushyClosure_eq_self_iff.mp (funBushyClosure_funBushyClosure h B)

/-- If `A` is `h`-big above `σ` and `B` is `h`-small above `σ`, then `A` contains an extension `τ`
of `σ` above which `B` remains `h`-small. -/
theorem exists_extension_isFunSmallAbove_of_isFunBigAbove {h : ℕ → ℕ} {σ : List ℕ}
    {A B : Set (List ℕ)} (hA : IsFunBigAbove h σ A) (hB : IsFunSmallAbove h σ B) :
    ∃ τ ∈ A, σ <+: τ ∧ IsFunSmallAbove h τ B := by
  by_contra hcon; push Not at hcon
  have hbig_B : IsFunBigAbove h σ (⋃ _ ∈ A ∩ {τ | σ <+: τ}, B) :=
    (isFunBigAbove_inter_extensions_iff.mpr hA).concat fun τ ⟨hτA, hστ⟩ ↦
      isFunSmallAbove_iff.not_left.mp (hcon τ hτA hστ)
  exact isFunSmallAbove_iff.mp hB
    (hbig_B.mono (fun _ ↦ le_rfl) (Set.iUnion₂_subset fun _ _ ↦ Set.Subset.rfl))

end ConcatAndClosure

/-! ### Leaf splitting, smallness additivity, prefix-disjoint unions, and exact thinning -/

section SplittingAndThinning

private lemma exists_fun_subtree_of_children_ge {T : Set (List ℕ)} (hT_fin : T.Finite)
    (hT_pref : IsPrefixTree T) {h : ℕ → ℕ} {τ : List ℕ} (hτ : τ ∈ T)
    {B : Set (List ℕ)} {C : Set (List ℕ)} (hC_sub : C ⊆ immediateChildren T τ)
    (hC_ne : C.Nonempty) (hC_card : h τ.length ≤ C.ncard)
    (hU : ∀ c ∈ C, ∃ U ⊆ T, U.Finite ∧ IsFunBushyAbove h c U ∧ treeLeaves U ⊆ B) :
    ∃ W ⊆ T, W.Finite ∧ IsFunBushyAbove h τ W ∧ treeLeaves W ⊆ B := by
  classical
  have hC_fin : C.Finite := hT_fin.subset (hC_sub.trans (immediateChildren_subset T τ))
  let U : List ℕ → Set (List ℕ) := fun c ↦ if hc : c ∈ C then (hU c hc).choose else ∅
  let W : Set (List ℕ) := prefixes τ ∪ ⋃ c ∈ C, U c
  obtain ⟨hW_sub, hW_fin, hW_pref, hW_stem, hW_ch_tau, hW_node, hW_leaves⟩ :=
    graft_children_props (U := U) hT_fin hT_pref hτ hC_sub hC_ne
      (fun c hc ↦ by dsimp only [U]; rw [dite_eq_left hc]; exact (hU c hc).choose_spec.1)
      (fun c hc ↦ by dsimp only [U]; rw [dite_eq_left hc]; exact (hU c hc).choose_spec.2.1)
      (fun c hc ↦ by
        dsimp only [U]; rw [dite_eq_left hc]; exact (hU c hc).choose_spec.2.2.1.isPrefixTree)
      (fun c hc ↦ by
        dsimp only [U]; rw [dite_eq_left hc]; exact (hU c hc).choose_spec.2.2.1.hasTreeStem)
  refine ⟨W, hW_sub, hW_fin, ⟨hW_pref, hW_stem, fun ρ hρ hτρ hnl ↦ ?_⟩, fun ρ hρ ↦ ?_⟩
  · by_cases hρeq : ρ = τ
    · subst hρeq; rw [hW_ch_tau, ← hC_fin.cast_ncard_eq, Nat.cast_le]; exact hC_card
    · obtain ⟨c, hc, hcρ, hρU, hch, hnlU⟩ := hW_node ρ hρ hτρ hρeq
      rw [hch]
      exact (by dsimp only [U]; rw [dite_eq_left hc]; exact (hU c hc).choose_spec.2.2.1 :
        IsFunBushyAbove h c (U c)).2.2 ρ hρU hcρ (hnlU hnl)
  · rcases Set.mem_iUnion₂.mp (hW_leaves hρ) with ⟨c, hc, hρc⟩
    exact (by dsimp only [U]; rw [dite_eq_left hc]; exact (hU c hc).choose_spec.2.2.2 :
      treeLeaves (U c) ⊆ B) hρc

private lemma exists_subset_isFunBushyAbove_split {h h₁ h₂ : ℕ → ℕ} {σ : List ℕ}
    {T B₁ B₂ : Set (List ℕ)} (hfin : T.Finite) (hbushy : IsFunBushyAbove h σ T)
    (hleaves : treeLeaves T ⊆ B₁ ∪ B₂)
    (hsplit : ∀ n c₁ c₂ : ℕ, h n ≤ c₁ + c₂ → 1 ≤ c₁ + c₂ →
      (1 ≤ c₁ ∧ h₁ n ≤ c₁) ∨ (1 ≤ c₂ ∧ h₂ n ≤ c₂)) :
    (∃ T₁ ⊆ T, T₁.Finite ∧ IsFunBushyAbove h₁ σ T₁ ∧ treeLeaves T₁ ⊆ B₁) ∨
      (∃ T₂ ⊆ T, T₂.Finite ∧ IsFunBushyAbove h₂ σ T₂ ∧ treeLeaves T₂ ⊆ B₂) := by
  classical
  let M : ℕ := hfin.toFinset.sup List.length
  have hleM : ∀ τ ∈ T, τ.length ≤ M := fun τ hτ ↦
    Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hτ)
  have hmain : ∀ d : ℕ, ∀ τ ∈ T, σ <+: τ → M - τ.length ≤ d →
      (∃ T₁ ⊆ T, T₁.Finite ∧ IsFunBushyAbove h₁ τ T₁ ∧ treeLeaves T₁ ⊆ B₁) ∨
        (∃ T₂ ⊆ T, T₂.Finite ∧ IsFunBushyAbove h₂ τ T₂ ∧ treeLeaves T₂ ⊆ B₂) := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro τ hτ hστ hd
      by_cases hleaf : IsTreeLeaf T τ
      · rcases hleaves hleaf with hτB | hτB
        · exact Or.inl ⟨prefixes τ, fun _ hp ↦ hbushy.isPrefixTree hτ hp, finite_prefixes τ,
            isFunBushyAbove_prefixes h₁ τ,
            by rw [treeLeaves_prefixes]; exact Set.singleton_subset_iff.mpr hτB⟩
        · exact Or.inr ⟨prefixes τ, fun _ hp ↦ hbushy.isPrefixTree hτ hp, finite_prefixes τ,
            isFunBushyAbove_prefixes h₂ τ,
            by rw [treeLeaves_prefixes]; exact Set.singleton_subset_iff.mpr hτB⟩
      · let C : Set (List ℕ) := immediateChildren T τ
        have hC_fin : C.Finite := hfin.subset (immediateChildren_subset T τ)
        have hC_ne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr
          ((isTreeLeaf_iff_immediateChildren_eq_empty hbushy.isPrefixTree hτ).not.mp hleaf)
        have hC_pos : 1 ≤ C.ncard := Nat.succ_le_of_lt <| Nat.pos_of_ne_zero fun h0 ↦
          hC_ne.ne_empty ((Set.ncard_eq_zero hC_fin).mp h0)
        have hC_card : h τ.length ≤ C.ncard := by
          have hbr := hbushy.2.2 τ hτ hστ hleaf
          rw [← hC_fin.cast_ncard_eq, Nat.cast_le] at hbr; exact hbr
        let P₁ : List ℕ → Prop := fun c ↦
          ∃ T₁ ⊆ T, T₁.Finite ∧ IsFunBushyAbove h₁ c T₁ ∧ treeLeaves T₁ ⊆ B₁
        let C₁ : Set (List ℕ) := {c ∈ C | P₁ c}
        let C₂ : Set (List ℕ) := {c ∈ C | ¬ P₁ c}
        have hcard_le : C.ncard ≤ C₁.ncard + C₂.ncard := by
          rw [show C = C₁ ∪ C₂ by
            ext c; simp only [C₁, C₂, Set.mem_union, Set.mem_ofPred_eq]
            by_cases hc : P₁ c <;> simp [hc]]
          exact Set.ncard_union_le C₁ C₂
        have hchild_split : ∀ c ∈ C, P₁ c ∨ ∃ T₂ ⊆ T, T₂.Finite ∧ IsFunBushyAbove h₂ c T₂ ∧
            treeLeaves T₂ ⊆ B₂ := fun c hc ↦ by
          obtain ⟨a, ha⟩ := hc.2; have hc_len : c.length = τ.length + 1 := by simp [ha]
          have hMτ : τ.length < M := lt_of_lt_of_le (by omega : τ.length < c.length) (hleM c hc.1)
          exact ih (M - c.length) (by omega) c hc.1
            (hστ.trans (by rw [ha]; exact List.prefix_append τ [a])) le_rfl
        rcases hsplit τ.length C₁.ncard C₂.ncard (hC_card.trans hcard_le) (hC_pos.trans hcard_le)
          with ⟨h1_pos, h1⟩ | ⟨h2_pos, h2⟩
        · exact Or.inl (exists_fun_subtree_of_children_ge hfin hbushy.isPrefixTree hτ
            (show C₁ ⊆ immediateChildren T τ from fun _ hc ↦ hc.1)
            (Set.nonempty_of_ncard_ne_zero (by omega)) h1 fun _ hc ↦ hc.2)
        · exact Or.inr (exists_fun_subtree_of_children_ge hfin hbushy.isPrefixTree hτ
            (show C₂ ⊆ immediateChildren T τ from fun _ hc ↦ hc.1)
            (Set.nonempty_of_ncard_ne_zero (by omega)) h2 fun c hc ↦
            (hchild_split c hc.1).elim (fun hP₁ ↦ absurd hP₁ hc.2) id)
  exact hmain (M - σ.length) σ hbushy.hasTreeStem.1 (List.prefix_refl σ) le_rfl

/-- Variable-bushiness Leaf-Splitting Theorem for `fun n ↦ h₁ n + h₂ n`. -/
theorem exists_subset_isFunBushyAbove_of_treeLeaves_subset_union
    {h₁ h₂ : ℕ → ℕ} {σ : List ℕ} {T B₁ B₂ : Set (List ℕ)}
    (hfin : T.Finite) (hbushy : IsFunBushyAbove (fun n ↦ h₁ n + h₂ n) σ T)
    (hleaves : treeLeaves T ⊆ B₁ ∪ B₂) :
    (∃ T₁ ⊆ T, T₁.Finite ∧ IsFunBushyAbove h₁ σ T₁ ∧ treeLeaves T₁ ⊆ B₁) ∨
      (∃ T₂ ⊆ T, T₂.Finite ∧ IsFunBushyAbove h₂ σ T₂ ∧ treeLeaves T₂ ⊆ B₂) :=
  exists_subset_isFunBushyAbove_split hfin hbushy hleaves fun _ _ _ _ _ ↦ by omega

/-- Sharp `(h₁ + h₂ - 1)` variable-bushiness Leaf-Splitting Theorem when `1 ≤ h₁ n` and
`1 ≤ h₂ n` for all `n`. -/
theorem exists_subset_isFunBushyAbove_of_treeLeaves_subset_union_sub_one
    {h₁ h₂ : ℕ → ℕ} {σ : List ℕ} {T B₁ B₂ : Set (List ℕ)}
    (hh₁ : ∀ n, 1 ≤ h₁ n) (hh₂ : ∀ n, 1 ≤ h₂ n) (hfin : T.Finite)
    (hbushy : IsFunBushyAbove (fun n ↦ h₁ n + h₂ n - 1) σ T) (hleaves : treeLeaves T ⊆ B₁ ∪ B₂) :
    (∃ T₁ ⊆ T, T₁.Finite ∧ IsFunBushyAbove h₁ σ T₁ ∧ treeLeaves T₁ ⊆ B₁) ∨
      (∃ T₂ ⊆ T, T₂.Finite ∧ IsFunBushyAbove h₂ σ T₂ ∧ treeLeaves T₂ ⊆ B₂) :=
  exists_subset_isFunBushyAbove_split hfin hbushy hleaves fun n _ _ _ _ ↦ by
    have := hh₁ n; have := hh₂ n; omega

/-- Binary splitting of `IsFunBigAbove` across a union with sum threshold `h₁ + h₂`. -/
theorem IsFunBigAbove.of_union {h₁ h₂ : ℕ → ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (hbig : IsFunBigAbove (fun n ↦ h₁ n + h₂ n) σ (B₁ ∪ B₂)) :
    IsFunBigAbove h₁ σ B₁ ∨ IsFunBigAbove h₂ σ B₂ :=
  let ⟨_, hfin, hbushy, hleaves⟩ := hbig
  (exists_subset_isFunBushyAbove_of_treeLeaves_subset_union hfin hbushy hleaves).elim
    (fun ⟨T₁, _, h⟩ ↦ Or.inl ⟨T₁, h⟩) (fun ⟨T₂, _, h⟩ ↦ Or.inr ⟨T₂, h⟩)

/-- Sharp `(h₁ + h₂ - 1)` binary splitting of `IsFunBigAbove` across a union when `1 ≤ h₁ n` and
`1 ≤ h₂ n` for all `n`. -/
theorem IsFunBigAbove.of_union_sub_one {h₁ h₂ : ℕ → ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (hbig : IsFunBigAbove (fun n ↦ h₁ n + h₂ n - 1) σ (B₁ ∪ B₂))
    (hh₁ : ∀ n, 1 ≤ h₁ n) (hh₂ : ∀ n, 1 ≤ h₂ n) :
    IsFunBigAbove h₁ σ B₁ ∨ IsFunBigAbove h₂ σ B₂ :=
  let ⟨_, hfin, hbushy, hleaves⟩ := hbig
  (exists_subset_isFunBushyAbove_of_treeLeaves_subset_union_sub_one hh₁ hh₂ hfin hbushy
    hleaves).elim (fun ⟨T₁, _, h⟩ ↦ Or.inl ⟨T₁, h⟩) (fun ⟨T₂, _, h⟩ ↦ Or.inr ⟨T₂, h⟩)

/-- Binary variable-bushiness Smallness Additivity: if `B₁` is `h₁`-small above `σ` and `B₂` is
`h₂`-small above `σ`, then `B₁ ∪ B₂` is `(h₁ + h₂)`-small above `σ`. -/
theorem IsFunSmallAbove.union {h₁ h₂ : ℕ → ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (hB₁ : IsFunSmallAbove h₁ σ B₁) (hB₂ : IsFunSmallAbove h₂ σ B₂) :
    IsFunSmallAbove (fun n ↦ h₁ n + h₂ n) σ (B₁ ∪ B₂) := fun hbig ↦
  hbig.of_union.elim hB₁ hB₂

/-- Sharp `(h₁ + h₂ - 1)` variable-bushiness Smallness Additivity when `1 ≤ h₁ n` and `1 ≤ h₂ n`
for all `n`. -/
theorem IsFunSmallAbove.union_sub_one {h₁ h₂ : ℕ → ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (hB₁ : IsFunSmallAbove h₁ σ B₁) (hB₂ : IsFunSmallAbove h₂ σ B₂)
    (hh₁ : ∀ n, 1 ≤ h₁ n) (hh₂ : ∀ n, 1 ≤ h₂ n) :
    IsFunSmallAbove (fun n ↦ h₁ n + h₂ n - 1) σ (B₁ ∪ B₂) := fun hbig ↦
  (hbig.of_union_sub_one hh₁ hh₂).elim hB₁ hB₂

/-- Finite variable-bushiness Smallness Additivity across `s : Finset ι`. -/
theorem IsFunSmallAbove.biUnion {ι : Type*} (s : Finset ι) (h : ι → ℕ → ℕ) {σ : List ℕ}
    (B : ι → Set (List ℕ)) (hs : ∀ i ∈ s, IsFunSmallAbove (h i) σ (B i)) :
    IsFunSmallAbove (fun n ↦ ∑ i ∈ s, h i n) σ (⋃ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFunSmallAbove_empty (fun _ ↦ 0) σ
  | @insert a t ha ih =>
    have hsum : (fun n ↦ ∑ i ∈ insert a t, h i n) = fun n ↦ h a n + ∑ i ∈ t, h i n := by
      ext n; exact Finset.sum_insert ha
    have hunion : (⋃ i ∈ insert a t, B i) = B a ∪ ⋃ i ∈ t, B i := by
      ext x; simp [Finset.mem_insert]
    rw [hsum, hunion]
    exact IsFunSmallAbove.union (hs a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))

/-- Sharp `(k₁ + k₂ - 1)` constant-bushiness Leaf-Splitting Theorem for `1 ≤ k₁` and `1 ≤ k₂`.
-/
theorem exists_subset_isBushyAbove_of_treeLeaves_subset_union_sub_one
    {k₁ k₂ : ℕ} {σ : List ℕ} {T B₁ B₂ : Set (List ℕ)}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hfin : T.Finite)
    (hbushy : IsBushyAbove (k₁ + k₂ - 1) σ T) (hleaves : treeLeaves T ⊆ B₁ ∪ B₂) :
    (∃ T₁ ⊆ T, T₁.Finite ∧ IsBushyAbove k₁ σ T₁ ∧ treeLeaves T₁ ⊆ B₁) ∨
      (∃ T₂ ⊆ T, T₂.Finite ∧ IsBushyAbove k₂ σ T₂ ∧ treeLeaves T₂ ⊆ B₂) :=
  exists_subset_isFunBushyAbove_of_treeLeaves_subset_union_sub_one
    (fun _ ↦ hk₁) (fun _ ↦ hk₂) hfin hbushy hleaves

/-- Sharp `(k₁ + k₂ - 1)` binary splitting of `IsBigAbove` across a union for `1 ≤ k₁` and
`1 ≤ k₂`. -/
theorem IsBigAbove.of_union_sub_one {k₁ k₂ : ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (h : IsBigAbove (k₁ + k₂ - 1) σ (B₁ ∪ B₂)) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    IsBigAbove k₁ σ B₁ ∨ IsBigAbove k₂ σ B₂ :=
  IsFunBigAbove.of_union_sub_one (h₁ := fun _ ↦ k₁) (h₂ := fun _ ↦ k₂)
    h (fun _ ↦ hk₁) (fun _ ↦ hk₂)

/-- Sharp `(k₁ + k₂ - 1)` constant-bushiness Smallness Additivity for `1 ≤ k₁` and `1 ≤ k₂`. -/
theorem IsSmallAbove.union_sub_one {k₁ k₂ : ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (h₁ : IsSmallAbove k₁ σ B₁) (h₂ : IsSmallAbove k₂ σ B₂) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    IsSmallAbove (k₁ + k₂ - 1) σ (B₁ ∪ B₂) :=
  IsFunSmallAbove.union_sub_one (h₁ := fun _ ↦ k₁) (h₂ := fun _ ↦ k₂)
    h₁ h₂ (fun _ ↦ hk₁) (fun _ ↦ hk₂)

/-- Prefix-disjoint union preservation without increasing the branching threshold: if `A` is
`g`-small above `σ`, `σ <+: τ`, no element of `A` extends `τ`, `B ⊆ {ρ | τ <+: ρ}`, and `B` is
`g`-small above `τ`, then `A ∪ B` remains `g`-small above `σ`. -/
theorem isFunSmallAbove_union_of_not_isPrefix {g : ℕ → ℕ} {σ τ : List ℕ} {A B : Set (List ℕ)}
    (hA : IsFunSmallAbove g σ A) (hστ : σ <+: τ) (hA_not : ∀ ρ ∈ A, ¬ τ <+: ρ)
    (hB_sub : B ⊆ {ρ | τ <+: ρ}) (hB : IsFunSmallAbove g τ B) :
    IsFunSmallAbove g σ (A ∪ B) := by
  rintro ⟨T, hfin, hbushy, hleaves⟩
  by_cases hτT : τ ∈ T
  · let T' : Set (List ℕ) := {ρ ∈ T | τ <+: ρ ∨ ρ <+: τ}
    have hT'_pref : IsPrefixTree T' := fun η ρ ⟨hρT, hcmp⟩ hηρ ↦ ⟨hbushy.isPrefixTree hρT hηρ,
      hcmp.elim (fun h ↦ isPrefix_or_isPrefix_of_isPrefix_right h hηρ)
        (fun h ↦ Or.inr (hηρ.trans h))⟩
    have hT'_stem : HasTreeStem τ T' := ⟨⟨hτT, Or.inl (List.prefix_refl τ)⟩, fun _ hρ ↦ hρ.2⟩
    have hch_eq : ∀ ρ ∈ T', τ <+: ρ → immediateChildren T' ρ = immediateChildren T ρ := by
      intro ρ _ hτρ; ext γ; simp only [mem_immediateChildren_iff]
      exact ⟨fun ⟨hγT', ha⟩ ↦ ⟨hγT'.1, ha⟩, fun ⟨hγT, a, hγ⟩ ↦
        ⟨⟨hγT, Or.inl (hγ ▸ hτρ.trans (List.prefix_append ρ [a]))⟩, a, hγ⟩⟩
    refine hB ⟨T', hfin.subset fun _ hρ ↦ hρ.1, ⟨hT'_pref, hT'_stem, fun ρ hρ hτρ hnl ↦ ?_⟩,
      fun ℓ hℓ ↦ ?_⟩
    · have hnlT : ¬ IsTreeLeaf T ρ := fun hleafT ↦ hnl <| by
        rw [isTreeLeaf_iff_immediateChildren_eq_empty hbushy.isPrefixTree hρ.1] at hleafT
        rw [isTreeLeaf_iff_immediateChildren_eq_empty hT'_pref hρ, hch_eq ρ hρ hτρ]; exact hleafT
      rw [hch_eq ρ hρ hτρ]; exact hbushy.2.2 ρ hρ.1 (hστ.trans hτρ) hnlT
    · have hℓ_mem : ℓ ∈ T' := hℓ.1
      have hτℓ : τ <+: ℓ := hT'_stem.isPrefix_of_mem_treeLeaves hℓ
      have hℓ_leafT : ℓ ∈ treeLeaves T := by
        rw [mem_treeLeaves_iff,
          isTreeLeaf_iff_immediateChildren_eq_empty hbushy.isPrefixTree hℓ_mem.1]
        rw [mem_treeLeaves_iff, isTreeLeaf_iff_immediateChildren_eq_empty hT'_pref hℓ_mem,
          hch_eq ℓ hℓ_mem hτℓ] at hℓ
        exact hℓ
      exact (hleaves hℓ_leafT).elim (fun hℓA ↦ absurd hτℓ (hA_not ℓ hℓA)) id
  · exact hA ⟨T, hfin, hbushy, fun ℓ hℓ ↦
      (hleaves hℓ).elim id fun hℓB ↦ absurd (hbushy.isPrefixTree hℓ.1 (hB_sub hℓB)) hτT⟩

/-- Exact thinning: if `T` is a finite `h₂`-bushy tree above `σ`, `1 ≤ h₁ n` everywhere, and
`h₁ n ≤ h₂ n` everywhere, then `T` contains a finite exact `h₁`-bushy subtree `T'` above `σ`
whose leaves are a subset of `treeLeaves T`. (Sharpness of `1 ≤ h₁ n` is shown by
`Computability.not_exists_isExactFunBushyAbove_subset_zero`.) -/
theorem exists_isExactFunBushyAbove_subset {h₁ h₂ : ℕ → ℕ} {σ : List ℕ} {T : Set (List ℕ)}
    (hfin : T.Finite) (hbushy : IsFunBushyAbove h₂ σ T)
    (hh₁ : ∀ n, 1 ≤ h₁ n) (hle : ∀ n, h₁ n ≤ h₂ n) :
    ∃ T' ⊆ T, T'.Finite ∧ IsExactFunBushyAbove h₁ σ T' ∧ treeLeaves T' ⊆ treeLeaves T := by
  classical
  let M : ℕ := hfin.toFinset.sup List.length
  have hleM : ∀ τ ∈ T, τ.length ≤ M := fun τ hτ ↦
    Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hτ)
  have hmain : ∀ d : ℕ, ∀ τ ∈ T, σ <+: τ → M - τ.length ≤ d →
      ∃ T' ⊆ T, T'.Finite ∧ IsExactFunBushyAbove h₁ τ T' ∧ treeLeaves T' ⊆ treeLeaves T := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro τ hτ hστ hd
      by_cases hleaf : IsTreeLeaf T τ
      · exact ⟨prefixes τ, fun _ hp ↦ hbushy.isPrefixTree hτ hp, finite_prefixes τ,
          isExactFunBushyAbove_prefixes h₁ τ,
          by rw [treeLeaves_prefixes]; exact Set.singleton_subset_iff.mpr hleaf⟩
      · let C : Set (List ℕ) := immediateChildren T τ
        have hC_fin : C.Finite := hfin.subset (immediateChildren_subset T τ)
        have hC_card : h₁ τ.length ≤ hC_fin.toFinset.card := by
          have hbr := hbushy.2.2 τ hτ hστ hleaf
          rw [← hC_fin.cast_ncard_eq, Nat.cast_le, ← hC_fin.coe_toFinset,
            Set.ncard_coe_finset] at hbr
          exact (hle τ.length).trans hbr
        obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hC_card
        let C' : Set (List ℕ) := (S : Set (List ℕ))
        have hC'_sub : C' ⊆ immediateChildren T τ := fun c hc ↦
          hC_fin.mem_toFinset.mp (hS_sub (Finset.mem_coe.mp hc))
        have hC'_ne : C'.Nonempty := by
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (hS_card ▸ hh₁ τ.length)
          exact ⟨c, Finset.mem_coe.mpr hc⟩
        have hU : ∀ c ∈ C', ∃ U ⊆ T, U.Finite ∧ IsExactFunBushyAbove h₁ c U ∧
            treeLeaves U ⊆ treeLeaves T := fun c hc ↦ by
          obtain ⟨a, ha⟩ := (hC'_sub hc).2; have hc_len : c.length = τ.length + 1 := by simp [ha]
          have hMτ : τ.length < M :=
            lt_of_lt_of_le (by omega : τ.length < c.length) (hleM c (hC'_sub hc).1)
          exact ih (M - c.length) (by omega) c (hC'_sub hc).1
            (hστ.trans (by rw [ha]; exact List.prefix_append τ [a])) le_rfl
        let U : List ℕ → Set (List ℕ) := fun c ↦ if hc : c ∈ C' then (hU c hc).choose else ∅
        let W : Set (List ℕ) := prefixes τ ∪ ⋃ c ∈ C', U c
        obtain ⟨hW_sub, hW_fin, hW_pref, hW_stem, hW_ch_tau, hW_node, hW_leaves⟩ :=
          graft_children_props (U := U) hfin hbushy.isPrefixTree hτ hC'_sub hC'_ne
            (fun c hc ↦ by dsimp only [U]; rw [dite_eq_left hc]; exact (hU c hc).choose_spec.1)
            (fun c hc ↦ by dsimp only [U]; rw [dite_eq_left hc]; exact (hU c hc).choose_spec.2.1)
            (fun c hc ↦ by
              dsimp only [U]; rw [dite_eq_left hc]
              exact (hU c hc).choose_spec.2.2.1.isPrefixTree)
            (fun c hc ↦ by
              dsimp only [U]; rw [dite_eq_left hc]
              exact (hU c hc).choose_spec.2.2.1.hasTreeStem)
        refine ⟨W, hW_sub, hW_fin, ⟨hW_pref, hW_stem, fun ρ hρ hτρ hnl ↦ ?_⟩, fun ρ hρ ↦ ?_⟩
        · by_cases hρeq : ρ = τ
          · subst hρeq; rw [hW_ch_tau]; simp only [C', Set.encard_coe_eq_coe_finsetCard, hS_card]
          · obtain ⟨c, hc, hcρ, hρU, hch, hnlU⟩ := hW_node ρ hρ hτρ hρeq
            rw [hch]
            exact (by dsimp only [U]; rw [dite_eq_left hc]; exact (hU c hc).choose_spec.2.2.1 :
              IsExactFunBushyAbove h₁ c (U c)).2.2 ρ hρU hcρ (hnlU hnl)
        · rcases Set.mem_iUnion₂.mp (hW_leaves hρ) with ⟨c, hc, hρc⟩
          exact (by dsimp only [U]; rw [dite_eq_left hc]; exact (hU c hc).choose_spec.2.2.2 :
            treeLeaves (U c) ⊆ treeLeaves T) hρc
  exact hmain (M - σ.length) σ hbushy.hasTreeStem.1 (List.prefix_refl σ) le_rfl

end SplittingAndThinning

/-! ### Infinite tree paths and Baire-space compactness -/

section PathsAndCompactness

/-- Any leafless prefix tree `T` with stem `σ` contains an infinite path `f : ℕ → ℕ` extending
`σ`. -/
theorem exists_isTreePath_of_hasNoLeaves {σ : List ℕ} {T : Set (List ℕ)}
    (hpref : IsPrefixTree T) (hstem : HasTreeStem σ T) (hnl : HasNoLeaves T) :
    ∃ f : ℕ → ℕ, IsSeqPrefix σ f ∧ IsTreePath T f := by
  classical
  have hex : ∀ τ ∈ T, ∃ a : ℕ, τ ++ [a] ∈ T :=
    (hasNoLeaves_iff_forall_exists_append_singleton hpref).mp hnl
  let nextChild : List ℕ → ℕ := fun τ ↦ if h : τ ∈ T then (hex τ h).choose else 0
  let chain : ℕ → List ℕ := Nat.rec σ fun _ τ ↦ τ ++ [nextChild τ]
  have hchain_mem : ∀ n, chain n ∈ T := fun n ↦ by induction n with
    | zero => exact hstem.1
    | succ k ih =>
      change chain k ++ [nextChild (chain k)] ∈ T
      simp only [nextChild, dite_eq_left ih]; exact (hex (chain k) ih).choose_spec
  have hchain_len : ∀ n, (chain n).length = σ.length + n := fun n ↦ by induction n with
    | zero => rfl
    | succ k ih =>
      change (chain k ++ [nextChild (chain k)]).length = σ.length + (k + 1)
      simp [ih, Nat.add_assoc]
  have hchain_pre : ∀ {m n}, m ≤ n → chain m <+: chain n := by
    intro m n hmn; induction n, hmn using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ k _ ih => exact ih.trans (List.prefix_append _ _)
  have hchain_get : ∀ {m n i} (him : i < (chain m).length) (hin : i < (chain n).length),
      (chain m)[i] = (chain n)[i] := by
    intro m n i him hin; rcases le_total m n with hmn | hnm
    · rcases hchain_pre hmn with ⟨s, hs⟩
      have hopt := congrArg (fun l : List ℕ ↦ l[i]?) hs
      rw [List.getElem?_append_left him, List.getElem?_eq_getElem him,
        List.getElem?_eq_getElem hin, Option.some.injEq] at hopt; exact hopt
    · rcases hchain_pre hnm with ⟨s, hs⟩
      have hopt := congrArg (fun l : List ℕ ↦ l[i]?) hs
      rw [List.getElem?_append_left hin, List.getElem?_eq_getElem hin,
        List.getElem?_eq_getElem him, Option.some.injEq] at hopt; exact hopt.symm
  let f : ℕ → ℕ := fun i ↦ (chain (i + 1))[i]'(by rw [hchain_len (i + 1)]; omega)
  refine ⟨f, fun i hi ↦ hchain_get (m := 0) (n := i + 1)
    (by rw [hchain_len 0]; omega) (by rw [hchain_len (i + 1)]; omega), fun n ↦ ?_⟩
  rcases le_or_gt n σ.length with hn | hn
  · refine hpref hstem.1 (List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp [hn]) ?_))
    intro i hi1 _; have hi_n : i < n := by simpa using hi1
    have hi0 : i < (chain 0).length := by rw [hchain_len 0]; omega
    rw [getElem_seqPrefix f n i hi1]; dsimp only [f]
    rw [hchain_get (m := i + 1) (n := 0) (by rw [hchain_len (i + 1)]; omega) hi0,
      List.getElem_take]; rfl
  · have hseq : seqPrefix f n = chain (n - σ.length) := by
      apply List.ext_getElem (by rw [length_seqPrefix, hchain_len (n - σ.length)]; omega)
      intro i hi1 hi2; have hi_n : i < n := by simpa using hi1
      rw [getElem_seqPrefix f n i hi1]; dsimp only [f]
      exact hchain_get (m := i + 1) (n := n - σ.length) (by rw [hchain_len (i + 1)]; omega) hi2
    rw [hseq]; exact hchain_mem (n - σ.length)

/-- Compactness of tree paths in Baire space: for any bounding function `b : ℕ → ℕ` and any
prefix tree `T ⊆ boundedStrings b`, the set `{f : ℕ → ℕ | IsTreePath T f}` is compact in `ℕ → ℕ`.
-/
theorem isCompact_isTreePath_of_subset_boundedStrings {b : ℕ → ℕ} {T : Set (List ℕ)}
    (hsub : T ⊆ boundedStrings b) (_hpref : IsPrefixTree T) :
    IsCompact {f : ℕ → ℕ | IsTreePath T f} := by
  have hsub_le : {f : ℕ → ℕ | IsTreePath T f} ⊆ {f : ℕ → ℕ | ∀ z, f z ≤ b z} := fun f hf z ↦ by
    simpa using Nat.le_of_lt ((hsub (hf (z + 1))) z (by simp))
  have hclosed_slice : ∀ n : ℕ, IsClosed {f : ℕ → ℕ | seqPrefix f n ∈ T} := fun n ↦ by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro f hf
    refine ⟨(Finset.range n : Set ℕ).pi fun i ↦ ({f i} : Set ℕ), ?_,
      isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _, fun _ _ ↦ by simp⟩
    intro g hg hgn
    have heq : seqPrefix g n = seqPrefix f n := by
      apply List.ext_getElem (by simp); intro i hi1 _; have hin : i < n := by simpa using hi1
      simpa using hg i (Finset.mem_coe.mpr (Finset.mem_range.mpr hin))
    change seqPrefix g n ∈ T at hgn; rw [heq] at hgn; exact hf hgn
  have hclosed : IsClosed {f : ℕ → ℕ | IsTreePath T f} := by
    rw [show {f : ℕ → ℕ | IsTreePath T f} = ⋂ n : ℕ, {f : ℕ → ℕ | seqPrefix f n ∈ T} by
      ext f; simp [isTreePath_iff]]
    exact isClosed_iInter hclosed_slice
  exact (PaperLib.Oracle.Single.Code.isCompact_forall_le b).of_isClosed_subset hclosed hsub_le

end PathsAndCompactness

/-! ### Sharpness and nontrivial positive/negative witnesses -/

section Witnesses

/-- Sharpness counterexample for `IsSmallAbove.union_sub_one`: while `∅` is `0`-small above `[]`
(`isSmallAbove_empty 0 []`) and `{[0]}` is `2`-small above `[]`
(`isSmallAbove_two_singleton_child`), their union `∅ ∪ {[0]}` is not `(0 + 2 - 1)`-small above
`[]`. -/
theorem not_isSmallAbove_zero_add_two_sub_one_singleton :
    ¬ IsSmallAbove (0 + 2 - 1) [] (∅ ∪ ({[0]} : Set (List ℕ))) := by
  simpa using isBigAbove_one_singleton_child

/-- Sharpness counterexample for `exists_isExactFunBushyAbove_subset`: when `h₁ 0 = 0`, thinning
`heightOneTree [] {0, 1}` cannot yield an exact `h₁`-bushy subtree whose leaves lie in
`treeLeaves (heightOneTree [] {0, 1})`. -/
theorem not_exists_isExactFunBushyAbove_subset_zero :
    ¬ ∃ T' ⊆ heightOneTree [] ({0, 1} : Set ℕ),
        T'.Finite ∧ IsExactFunBushyAbove (fun _ ↦ 0) [] T' ∧
          treeLeaves T' ⊆ treeLeaves (heightOneTree [] ({0, 1} : Set ℕ)) := by
  rintro ⟨T', _, _, hexact, hleaves⟩
  have hleavesT : treeLeaves (heightOneTree [] ({0, 1} : Set ℕ)) = {[0], [1]} := by
    rw [treeLeaves_heightOneTree_of_nonempty ⟨0, by simp⟩]; ext τ; simp
  have hnl : ¬ IsTreeLeaf T' [] := fun hleaf ↦ by
    have hmem : ([] : List ℕ) ∈ ({[0], [1]} : Set (List ℕ)) := hleavesT ▸ hleaves hleaf
    simp at hmem
  have hcard := hexact.2.2 [] hexact.hasTreeStem.1 (List.prefix_refl []) hnl
  exact hnl ((isTreeLeaf_iff_immediateChildren_eq_empty hexact.isPrefixTree
    hexact.hasTreeStem.1).mpr (Set.encard_eq_zero.mp (by simpa using hcard)))

/-- Positive witness for `IsFunBushyAbove` with non-constant `n ↦ n + 2`. -/
theorem isFunBushyAbove_succ_add_two_boundedExtTree :
    IsFunBushyAbove (fun n ↦ n + 2) [] (boundedExtTree (fun n ↦ n + 2) [] 2) :=
  isFunBushyAbove_boundedExtTree (nil_mem_boundedStrings _) (Nat.zero_le 2) fun _ _ _ ↦ le_rfl

/-- Positive witness for `IsFunBigAbove` with non-constant `n ↦ n + 2`. -/
theorem isFunBigAbove_succ_add_two_len_two :
    IsFunBigAbove (fun n ↦ n + 2) [] {τ ∈ boundedStrings (fun n ↦ n + 2) | τ.length = 2} := by
  refine ⟨boundedExtTree (fun n ↦ n + 2) [] 2,
    finite_boundedExtTree (fun n ↦ n + 2) [] 2, isFunBushyAbove_succ_add_two_boundedExtTree, ?_⟩
  rw [treeLeaves_boundedExtTree_eq (nil_mem_boundedStrings _) (Nat.zero_le 2)
    (fun _ _ _ ↦ by omega)]
  exact fun _ ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩

/-- Negative witness for `IsFunBigAbove` / positive witness for `IsFunSmallAbove` with
non-constant `n ↦ n + 3`. -/
theorem isFunSmallAbove_succ_add_three_len_two :
    IsFunSmallAbove (fun n ↦ n + 3) [] {τ ∈ boundedStrings (fun n ↦ n + 2) | τ.length = 2} := by
  rintro ⟨T, hfin, hbushy, hleaves⟩
  have hnl : ¬ IsTreeLeaf T [] := fun hleaf ↦ by have hmem := hleaves hleaf; simp at hmem
  have hcard := hbushy.2.2 [] hbushy.hasTreeStem.1 (List.prefix_refl []) hnl
  have hfin_ch : (immediateChildren T []).Finite := hfin.subset (immediateChildren_subset T [])
  rw [← hfin_ch.cast_ncard_eq, Nat.cast_le] at hcard
  have hsub : immediateChildren T [] ⊆ {[0], [1]} := fun c hc ↦ by
    obtain ⟨ℓ, hℓ, hcℓ⟩ := exists_mem_treeLeaves_of_mem hfin hc.1
    obtain ⟨hℓb, hℓlen⟩ := hleaves hℓ; obtain ⟨a, rfl⟩ := hc.2
    have ha_lt : a < 2 := by
      rcases hcℓ with ⟨s, hs⟩; have h0 : 0 < ℓ.length := by omega
      have hget : ℓ[0] < 0 + 2 := hℓb 0 h0
      have hopt := congrArg (fun l : List ℕ ↦ l[0]?) hs
      simp only [List.nil_append, List.cons_append, List.getElem?_cons_zero,
        List.getElem?_eq_getElem h0, Option.some.injEq] at hopt; omega
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp
  have hle2 := Set.ncard_le_ncard hsub ((Set.finite_singleton [1]).insert [0])
  have hpair : ({[0], [1]} : Set (List ℕ)).ncard ≤ 2 :=
    (Set.ncard_insert_le ([0] : List ℕ) {[1]}).trans (by simp)
  simp only [List.length_nil, zero_add] at hcard; omega

/-- Negative witness for `IsFunBushyClosed` with non-constant `n ↦ n + 2`. -/
theorem not_isFunBushyClosed_succ_add_two_len_two :
    ¬ IsFunBushyClosed (fun n ↦ n + 2) {τ ∈ boundedStrings (fun n ↦ n + 2) | τ.length = 2} :=
  fun hclosed ↦ by have hmem := hclosed isFunBigAbove_succ_add_two_len_two; simp at hmem

/-- Positive witness for `IsFunBushyClosed` with non-constant `n ↦ n + 2`. -/
theorem isFunBushyClosed_funBushyClosure_succ_add_two :
    IsFunBushyClosed (fun n ↦ n + 2)
      (funBushyClosure (fun n ↦ n + 2) {τ ∈ boundedStrings (fun n ↦ n + 2) | τ.length = 2}) :=
  isFunBushyClosed_funBushyClosure _ _

/-- Positive witness for `HasNoLeaves`: `boundedStrings (fun n ↦ n + 1)` has no leaves. -/
theorem hasNoLeaves_boundedStrings_succ : HasNoLeaves (boundedStrings (fun n ↦ n + 1)) := by
  rw [hasNoLeaves_iff_forall_exists_append_singleton (isPrefixTree_boundedStrings _)]
  exact fun τ hτ ↦ ⟨0, append_singleton_mem_boundedStrings_iff.mpr ⟨hτ, Nat.zero_lt_succ _⟩⟩

/-- Negative witness for `HasNoLeaves`: `heightOneTree [] {0}` has a leaf `[0]`. -/
theorem not_hasNoLeaves_heightOneTree_singleton :
    ¬ HasNoLeaves (heightOneTree [] ({0} : Set ℕ)) := fun hnl ↦
  hnl [0] (Or.inr ⟨0, rfl, rfl⟩) (by
    rw [← mem_treeLeaves_iff, treeLeaves_heightOneTree_of_nonempty ⟨0, rfl⟩]; exact ⟨0, rfl, rfl⟩)

end Witnesses

end Computability
