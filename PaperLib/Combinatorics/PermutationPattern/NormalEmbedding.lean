module

public import PaperLib.Combinatorics.PermutationPattern.Basic

import PaperLib.Order.MobiusInversion.Inversion

/-!
# Normal Pattern Embeddings, Inverse-Run Word Encoding, and Smith's Fixed-Descent Möbius Theorem

This module develops Smith's theory of normal pattern embeddings and inverse-run word encodings
for finite permutations, culminating in Smith's fixed-descent and fixed-inverse-descent Möbius
formulas via Björner's subword Möbius formula (`PaperLib.Combinatorics.Words.SubwordPoset`):

- **Normal pattern embeddings**: `PatternEmbedding.IsNormal`, `PatternPerm.normalEmbeddings`,
  `PatternPerm.normalEmbeddingCount`, decidability, invariance under inversion
  (`PatternEmbedding.isNormal_invEmbeddingEquiv_iff`, `PatternPerm.normalEmbeddingCount_inv`), and
  equality with `embeddingCount` for permutations without ascending adjacencies.
- **Inverse-run word encoding**: `PatternPerm.invRunIndex` and `PatternPerm.invRunWord` mapping
  `PatternPerm` injectively into `Subword ℕ`, recovering value comparisons
  (`PatternPerm.perm_lt_iff_invRunWord`), identifying equal adjacent letters with ascending
  adjacencies (`PatternPerm.invRunWord_adj_eq_iff_isAscAdjacencyAt`), and characterizing normal
  embeddings when `ides = 1` via top/bottom positions (`PatternPerm.isNormal_iff_of_ides_eq_one`).
- **Fixed-descent embedding and interval isomorphisms**: for `σ.ides = π.ides`, the canonical
  normality-preserving bijection `PatternPerm.embeddingEquivSubwordEmbedding`, order equivalence
  `PatternPerm.le_iff_invRunWord_le_of_ides_eq`, and closed-interval order isomorphism
  `PatternPerm.IccOrderIsoSubwordIcc`.
- **Smith's fixed-descent Möbius formulas**:
  `PatternPerm.mu_eq_neg_one_pow_mul_normalEmbeddingCount_of_ides_eq`,
  `PatternPerm.mu_eq_neg_one_pow_mul_normalEmbeddingCount_of_des_eq`, and reverse-complement
  invariance of normal embedding counts at fixed `ides`
  (`PatternPerm.normalEmbeddingCount_revComplement_of_ides_eq`).

## Main declarations

- `PatternEmbedding.IsNormal`, `PatternEmbedding.isNormal_iff`,
  `PatternEmbedding.instDecidablePredIsNormal`, `PatternEmbedding.isNormal_of_no_ascAdjacency`,
  `PatternEmbedding.isNormal_of_isAdjacencyFree`,
  `PatternEmbedding.isNormal_invEmbeddingEquiv_iff`.
- `PatternPerm.normalEmbeddings`, `PatternPerm.normalEmbeddingCount`,
  `PatternPerm.normalEmbeddingCount_le_embeddingCount`,
  `PatternPerm.normalEmbeddingCount_eq_embeddingCount_of_isAdjacencyFree`,
  `PatternPerm.normalEmbeddingCount_eq_zero_of_not_le`, `PatternPerm.normalEmbeddingCount_self`,
  `PatternPerm.normalEmbeddingCount_inv`.
- `PatternPerm.invRunIndex`, `PatternPerm.invRunWord`, `PatternPerm.invRunIndex_le_ides`,
  `PatternPerm.perm_lt_iff_invRunWord`, `PatternPerm.invRunWord_injective`,
  `PatternPerm.invRunWord_adj_eq_iff_isAscAdjacencyAt`,
  `PatternPerm.isAscAdjacencyAt_iff_same_kind_of_ides_eq_one`,
  `PatternPerm.isNormal_iff_of_ides_eq_one`.
- `PatternPerm.patternEmbeddingOfSubwordEmbedding`, `PatternPerm.embeddingEquivSubwordEmbedding`,
  `PatternPerm.isNormal_iff_subwordEmbedding_isNormal`,
  `PatternPerm.normalEmbeddingCount_eq_subword_normalEmbeddingCount`,
  `PatternPerm.le_iff_invRunWord_le_of_ides_eq`, `PatternPerm.IccOrderIsoSubwordIcc`.
- `PatternPerm.mu_eq_neg_one_pow_mul_normalEmbeddingCount_of_ides_eq`,
  `PatternPerm.mu_eq_neg_one_pow_mul_normalEmbeddingCount_of_des_eq`,
  `PatternPerm.normalEmbeddingCount_revComplement_of_ides_eq`.
-/

@[expose] public section

open Finset

/-! ### 1. Smith's normal pattern embeddings -/

namespace PatternEmbedding

section Normal

variable {σ π : PatternPerm}

/-- A pattern embedding `f : PatternEmbedding σ π` is *normal* (Smith) if for every ascending
adjacency `i` of `π` (meaning `π(i + 1) = π(i) + 1`), the position `i + 1` lies in `f.img`. -/
def IsNormal (f : PatternEmbedding σ π) : Prop :=
  ∀ i : Fin (π.size - 1), π.IsAscAdjacencyAt i → ⟨i.val + 1, by omega⟩ ∈ f.img

/-- Characterization of normality of a pattern embedding. -/
@[simp, grind =] theorem isNormal_iff (f : PatternEmbedding σ π) :
    f.IsNormal ↔
      ∀ i : Fin (π.size - 1), π.IsAscAdjacencyAt i → ⟨i.val + 1, by omega⟩ ∈ f.img := Iff.rfl

/-- Computable decidability of `PatternEmbedding.IsNormal`. -/
instance instDecidablePredIsNormal (σ π : PatternPerm) : DecidablePred (@IsNormal σ π) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _ : Fin (π.size - 1), _ → _))

/-- The identity embedding of any permutation into itself is normal. -/
theorem isNormal_refl (π : PatternPerm) : (refl π).IsNormal := fun _ _ ↦ by
  rw [img_refl]; exact Finset.mem_univ _

/-- Every embedding into a permutation with no ascending adjacency is normal. -/
theorem isNormal_of_no_ascAdjacency (f : PatternEmbedding σ π)
    (h : ∀ i : Fin (π.size - 1), ¬ π.IsAscAdjacencyAt i) : f.IsNormal :=
  fun i hi ↦ absurd hi (h i)

/-- Every embedding into an adjacency-free permutation is normal. -/
theorem isNormal_of_isAdjacencyFree (f : PatternEmbedding σ π) (h : π.IsAdjacencyFree) :
    f.IsNormal :=
  f.isNormal_of_no_ascAdjacency fun i hi ↦ h i (Or.inl hi)

private lemma mem_img_invEmbeddingEquiv (f : PatternEmbedding σ π) {v : Fin π.inv.size} :
    v ∈ (PatternPerm.invEmbeddingEquiv σ π f).img ↔
      π.perm.symm (v.cast (PatternPerm.size_inv π)) ∈ f.img := by
  rw [mem_img, mem_img]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨σ.perm.symm k, ?_⟩
    have hval : π.perm (f (σ.perm.symm k)) = v.cast (PatternPerm.size_inv π) := hk
    simpa using congrArg π.perm.symm hval
  · rintro ⟨i, hi⟩
    refine ⟨σ.perm i, ?_⟩
    change π.perm (f (σ.perm.symm (σ.perm i))) = v.cast (PatternPerm.size_inv π)
    rw [Equiv.symm_apply_apply, hi, Equiv.apply_symm_apply]

/-- Inversion of pattern embeddings preserves and reflects normality. -/
theorem isNormal_invEmbeddingEquiv_iff (f : PatternEmbedding σ π) :
    (PatternPerm.invEmbeddingEquiv σ π f).IsNormal ↔ f.IsNormal := by
  have hsz : π.inv.size = π.size := PatternPerm.size_inv π
  constructor
  · intro hnorm i hi
    rw [PatternPerm.isAscAdjacencyAt_iff] at hi
    have hv_lt : (π.perm ⟨i.val, by omega⟩).val + 1 < π.size := by
      have := (π.perm ⟨i.val + 1, by omega⟩).isLt; omega
    let v : Fin (π.inv.size - 1) := ⟨(π.perm ⟨i.val, by omega⟩).val, by omega⟩
    have hv0 : (⟨v.val, by omega⟩ : Fin π.size) = π.perm ⟨i.val, by omega⟩ := Fin.ext rfl
    have hv1 : (⟨v.val + 1, by omega⟩ : Fin π.size) = π.perm ⟨i.val + 1, by omega⟩ :=
      Fin.ext (by dsimp [v]; omega)
    have hadj : π.inv.IsAscAdjacencyAt v := by
      rw [PatternPerm.isAscAdjacencyAt_iff]
      change (π.perm.symm ⟨v.val + 1, by omega⟩).val = (π.perm.symm ⟨v.val, by omega⟩).val + 1
      rw [hv0, hv1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hmem := (mem_img_invEmbeddingEquiv f).mp (hnorm v hadj)
    have hv1' : (⟨v.val + 1, by omega⟩ : Fin π.inv.size).cast (PatternPerm.size_inv π) =
        π.perm ⟨i.val + 1, by omega⟩ := hv1
    rwa [hv1', Equiv.symm_apply_apply] at hmem
  · intro hnorm v hv
    have hv1_lt : v.val + 1 < π.size := by have := v.isLt; omega
    rw [PatternPerm.isAscAdjacencyAt_iff] at hv
    change (π.perm.symm ⟨v.val + 1, hv1_lt⟩).val =
      (π.perm.symm ⟨v.val, by omega⟩).val + 1 at hv
    have hi_lt : (π.perm.symm ⟨v.val, by omega⟩).val + 1 < π.size := by
      have := (π.perm.symm ⟨v.val + 1, hv1_lt⟩).isLt; omega
    let i : Fin (π.size - 1) := ⟨(π.perm.symm ⟨v.val, by omega⟩).val, by omega⟩
    have hi0 : (⟨i.val, by omega⟩ : Fin π.size) = π.perm.symm ⟨v.val, by omega⟩ := Fin.ext rfl
    have hi1 : (⟨i.val + 1, by omega⟩ : Fin π.size) = π.perm.symm ⟨v.val + 1, hv1_lt⟩ :=
      Fin.ext hv.symm
    have hadj : π.IsAscAdjacencyAt i := by
      rw [PatternPerm.isAscAdjacencyAt_iff, hi0, hi1, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    exact (mem_img_invEmbeddingEquiv f).mpr (hi1 ▸ hnorm i hadj)

end Normal

end PatternEmbedding

namespace PatternPerm

section NormalCounts

/-- The computable finset of normal pattern embeddings of `σ` into `π`. -/
def normalEmbeddings (σ π : PatternPerm) : Finset (PatternEmbedding σ π) :=
  Finset.univ.filter PatternEmbedding.IsNormal

theorem normalEmbeddings_def (σ π : PatternPerm) :
    normalEmbeddings σ π = Finset.univ.filter PatternEmbedding.IsNormal := rfl

@[simp, grind =] theorem mem_normalEmbeddings {σ π : PatternPerm} {f : PatternEmbedding σ π} :
    f ∈ normalEmbeddings σ π ↔ f.IsNormal := by
  simp [normalEmbeddings]

/-- The number of normal pattern embeddings of `σ` into `π`. -/
def normalEmbeddingCount (σ π : PatternPerm) : ℕ := (normalEmbeddings σ π).card

theorem normalEmbeddingCount_def (σ π : PatternPerm) :
    normalEmbeddingCount σ π = (normalEmbeddings σ π).card := rfl

/-- The number of normal embeddings is bounded above by the total embedding count. -/
theorem normalEmbeddingCount_le_embeddingCount (σ π : PatternPerm) :
    normalEmbeddingCount σ π ≤ embeddingCount σ π := by
  rw [normalEmbeddingCount_def, normalEmbeddings_def, embeddingCount_eq_card, ← Finset.card_univ]
  exact Finset.card_filter_le _ _

/-- If `π` has no ascending adjacency, every embedding into `π` is normal. -/
theorem normalEmbeddingCount_eq_embeddingCount_of_no_ascAdjacency {σ π : PatternPerm}
    (h : ∀ i : Fin (π.size - 1), ¬ π.IsAscAdjacencyAt i) :
    normalEmbeddingCount σ π = embeddingCount σ π := by
  rw [normalEmbeddingCount_def, normalEmbeddings_def, embeddingCount_eq_card, ← Finset.card_univ]
  congr 1
  exact Finset.filter_true_of_mem fun f _ ↦ f.isNormal_of_no_ascAdjacency h

/-- If `π` is adjacency-free, every embedding into `π` is normal. -/
theorem normalEmbeddingCount_eq_embeddingCount_of_isAdjacencyFree {σ π : PatternPerm}
    (h : π.IsAdjacencyFree) : normalEmbeddingCount σ π = embeddingCount σ π :=
  normalEmbeddingCount_eq_embeddingCount_of_no_ascAdjacency fun i hi ↦ h i (Or.inl hi)

/-- If `σ` is not contained in `π`, then there are zero normal embeddings of `σ` into `π`. -/
theorem normalEmbeddingCount_eq_zero_of_not_le {σ π : PatternPerm} (h : ¬ σ ≤ π) :
    normalEmbeddingCount σ π = 0 :=
  Nat.eq_zero_of_le_zero
    ((normalEmbeddingCount_le_embeddingCount σ π).trans_eq (embeddingCount_eq_zero_of_not_le h))

/-- Every permutation has a unique normal embedding into itself. -/
@[simp, grind =] theorem normalEmbeddingCount_self (π : PatternPerm) :
    normalEmbeddingCount π π = 1 := by
  have hle : normalEmbeddingCount π π ≤ 1 :=
    (normalEmbeddingCount_le_embeddingCount π π).trans_eq (embeddingCount_self π)
  have hpos : 0 < normalEmbeddingCount π π :=
    Finset.card_pos.mpr ⟨PatternEmbedding.refl π,
      mem_normalEmbeddings.mpr (PatternEmbedding.isNormal_refl π)⟩
  omega

/-- Inversion preserves the number of normal pattern embeddings. -/
@[simp, grind =] theorem normalEmbeddingCount_inv (σ π : PatternPerm) :
    normalEmbeddingCount σ.inv π.inv = normalEmbeddingCount σ π := by
  symm
  rw [normalEmbeddingCount_def, normalEmbeddingCount_def]
  refine Finset.card_nbij' (invEmbeddingEquiv σ π) (invEmbeddingEquiv σ π).symm
    (fun f hf ↦ mem_normalEmbeddings.mpr
      ((PatternEmbedding.isNormal_invEmbeddingEquiv_iff f).mpr (mem_normalEmbeddings.mp hf)))
    (fun g hg ↦ mem_normalEmbeddings.mpr
      ((PatternEmbedding.isNormal_invEmbeddingEquiv_iff ((invEmbeddingEquiv σ π).symm g)).mp
        (by simpa using mem_normalEmbeddings.mp hg)))
    (fun f _ ↦ (invEmbeddingEquiv σ π).symm_apply_apply f)
    (fun g _ ↦ (invEmbeddingEquiv σ π).apply_symm_apply g)

end NormalCounts

/-! ### 2. Smith's inverse-run word encoding -/

section InvRunWord

/-- The inverse-run index of a value `v : Fin π.size`, counting how many inverse descents of `π`
lie strictly below `v`. -/
def invRunIndex (π : PatternPerm) (v : Fin π.size) : ℕ :=
  #{u ∈ π.invDescentSet | u < v}

theorem invRunIndex_def (π : PatternPerm) (v : Fin π.size) :
    π.invRunIndex v = #{u ∈ π.invDescentSet | u < v} := rfl

/-- Smith's inverse-run word encoding of a permutation `π` in `Subword ℕ`, recording at each
position `i` the inverse-run index of `π(i)`. -/
def invRunWord (π : PatternPerm) : Subword ℕ :=
  Subword.toSubword (List.ofFn fun i : Fin π.size ↦ π.invRunIndex (π.perm i))

theorem invRunWord_def (π : PatternPerm) :
    π.invRunWord =
      Subword.toSubword (List.ofFn fun i : Fin π.size ↦ π.invRunIndex (π.perm i)) := rfl

/-- The length of `π.invRunWord` equals the size of `π`. -/
@[simp, grind =] theorem length_invRunWord (π : PatternPerm) : π.invRunWord.length = π.size := by
  simp [invRunWord]

/-- The `i`-th letter of `π.invRunWord` is the inverse-run index `π.invRunIndex (π.perm i)`. -/
theorem getElem_ofSubword_invRunWord (π : PatternPerm) (i : Fin π.size) :
    π.invRunWord.ofSubword[i.val]'(by simp) = π.invRunIndex (π.perm i) := by
  simp [invRunWord]

/-- Every inverse-run index of `π` is at most `π.ides`. -/
theorem invRunIndex_le_ides (π : PatternPerm) (v : Fin π.size) : π.invRunIndex v ≤ π.ides := by
  rw [invRunIndex_def, ides_eq_card_invDescentSet]
  exact Finset.card_filter_le _ _

/-- The inverse-run index is monotone in the value argument. -/
theorem invRunIndex_mono (π : PatternPerm) : Monotone π.invRunIndex := fun _ _ h ↦
  Finset.card_le_card fun _ hu ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans_le h⟩

private lemma invRunIndex_zero (π : PatternPerm) : π.invRunIndex ⟨0, π.size_pos⟩ = 0 := by
  rw [invRunIndex_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ hlt
  exact Nat.not_lt_zero u.val hlt

private lemma invRunIndex_last (π : PatternPerm) :
    π.invRunIndex ⟨π.size - 1, by have := π.size_pos; omega⟩ = π.ides := by
  rw [invRunIndex_def, ides_eq_card_invDescentSet]
  congr 1
  refine Finset.filter_true_of_mem fun u hu ↦ ?_
  rw [invDescentSet_def, Equiv.Perm.mem_descentSet_iff] at hu
  exact Fin.lt_def.mpr (by have := hu.1; dsimp; omega)

private lemma invRunIndex_succ (π : PatternPerm) (v : Fin (π.size - 1)) :
    π.invRunIndex ⟨v.val + 1, by omega⟩ =
      π.invRunIndex ⟨v.val, by omega⟩ +
        if (⟨v.val, by omega⟩ : Fin π.size) ∈ π.invDescentSet then 1 else 0 := by
  rw [invRunIndex_def, invRunIndex_def]
  let v₀ : Fin π.size := ⟨v.val, by omega⟩
  let v₁ : Fin π.size := ⟨v.val + 1, by omega⟩
  by_cases hv : v₀ ∈ π.invDescentSet
  · rw [ite_eq_left hv]
    have hset : π.invDescentSet.filter (· < v₁) =
        insert v₀ (π.invDescentSet.filter (· < v₀)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, v₀, v₁]
      constructor
      · rintro ⟨hu, hlt⟩
        rcases (by omega : u.val = v.val ∨ u.val < v.val) with heq | hlt'
        · exact Or.inl heq
        · exact Or.inr ⟨hu, hlt'⟩
      · rintro (heq | ⟨hu, hlt⟩)
        · have huv : u = v₀ := Fin.ext heq
          exact ⟨huv ▸ hv, by omega⟩
        · exact ⟨hu, by omega⟩
    have hnot : v₀ ∉ π.invDescentSet.filter (· < v₀) := fun hm ↦
      lt_irrefl v₀ (Finset.mem_filter.mp hm).2
    rw [hset, Finset.card_insert_of_notMem hnot]
  · rw [ite_eq_right hv, add_zero]
    congr 1; ext u
    simp only [Finset.mem_filter, Fin.lt_def]
    constructor
    · rintro ⟨hu, hlt⟩
      refine ⟨hu, lt_of_le_of_ne (by omega) fun heq ↦ ?_⟩
      exact hv ((show u = v₀ from Fin.ext heq) ▸ hu)
    · rintro ⟨hu, hlt⟩
      exact ⟨hu, by omega⟩

private lemma perm_symm_lt_of_invRunIndex_eq {π : PatternPerm} {v₁ v₂ : Fin π.size}
    (hlt : v₁ < v₂) (heq : π.invRunIndex v₁ = π.invRunIndex v₂) :
    π.perm.symm v₁ < π.perm.symm v₂ := by
  have hno : ∀ u : Fin π.size, v₁ ≤ u → u < v₂ → u ∉ π.invDescentSet := by
    intro u h1 h2 hu
    have hss : π.invDescentSet.filter (· < v₁) ⊂ π.invDescentSet.filter (· < v₂) :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hlt⟩,
         fun hset ↦ by
          have hum : u ∈ π.invDescentSet.filter (· < v₁) :=
            hset ▸ Finset.mem_filter.mpr ⟨hu, h2⟩
          exact not_lt_of_ge h1 (Finset.mem_filter.mp hum).2⟩
    exact (Finset.card_lt_card hss).ne heq
  have hstep : ∀ d : ℕ, ∀ hd : v₁.val + d < π.size, v₁.val + d ≤ v₂.val →
      π.perm.symm v₁ ≤ π.perm.symm ⟨v₁.val + d, hd⟩ := by
    intro d; induction d with
    | zero => exact fun _ _ ↦ le_rfl
    | succ d ih =>
      intro hd hle
      have hnot : (⟨v₁.val + d, by omega⟩ : Fin π.size) ∉ π.invDescentSet :=
        hno ⟨v₁.val + d, by omega⟩ (Fin.le_def.mpr (by dsimp; omega))
          (Fin.lt_def.mpr (by dsimp; omega))
      rw [invDescentSet_def, Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hnot
      push Not at hnot
      exact (ih (by omega) (by omega)).trans (hnot hd)
  have hle : π.perm.symm v₁ ≤ π.perm.symm v₂ := by
    have hsub : (⟨v₁.val + (v₂.val - v₁.val), by have := v₂.isLt; omega⟩ : Fin π.size) = v₂ :=
      Fin.ext (by dsimp; have : v₁.val < v₂.val := hlt; omega)
    exact hsub ▸ hstep (v₂.val - v₁.val) (by have := v₂.isLt; omega)
      (by have : v₁.val < v₂.val := hlt; omega)
  exact lt_of_le_of_ne hle fun h ↦ hlt.ne (π.perm.symm.injective h)

/-- **Value-order recovery from the inverse-run word**: `π(i) < π(j)` holds if and only if either
`π(i)` lies in an earlier inverse run than `π(j)`, or both lie in the same inverse run with
`i < j`. -/
theorem perm_lt_iff_invRunWord (π : PatternPerm) (i j : Fin π.size) :
    π.perm i < π.perm j ↔
      π.invRunIndex (π.perm i) < π.invRunIndex (π.perm j) ∨
        (π.invRunIndex (π.perm i) = π.invRunIndex (π.perm j) ∧ i < j) := by
  have hfwd : ∀ a b : Fin π.size, π.perm a < π.perm b →
      π.invRunIndex (π.perm a) < π.invRunIndex (π.perm b) ∨
        (π.invRunIndex (π.perm a) = π.invRunIndex (π.perm b) ∧ a < b) := by
    intro a b hab
    rcases (π.invRunIndex_mono hab.le).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      simpa using perm_symm_lt_of_invRunIndex_eq hab heq
  refine ⟨hfwd i j, ?_⟩
  rintro (hlt | ⟨heq, hij⟩)
  · by_contra hge
    exact not_lt_of_ge (π.invRunIndex_mono (not_lt.mp hge)) hlt
  · by_contra hge
    have hji : π.perm j < π.perm i :=
      lt_of_le_of_ne (not_lt.mp hge) fun h ↦ hij.ne' (π.perm.injective h)
    rcases hfwd j i hji with hlt | ⟨_, hlt⟩
    · exact lt_irrefl _ (heq ▸ hlt)
    · exact not_lt_of_gt hij hlt

/-- **Injectivity of Smith's inverse-run word encoding**: `π ↦ π.invRunWord` is injective on all
permutations. -/
theorem invRunWord_injective : Function.Injective invRunWord := by
  intro σ τ heq
  have hsz : σ.size = τ.size := by
    simpa only [length_invRunWord] using congrArg Subword.length heq
  have hidx : ∀ i : Fin σ.size,
      σ.invRunIndex (σ.perm i) = τ.invRunIndex (τ.perm (i.cast hsz)) := fun i ↦ by
    have hget : σ.invRunWord.ofSubword[i.val]'(by simp) =
        τ.invRunWord.ofSubword[(i.cast hsz).val]'(by simp [← hsz]) := by
      have hl := congrArg Subword.ofSubword heq
      simp only [Fin.val_cast, hl]
    rwa [getElem_ofSubword_invRunWord σ i, getElem_ofSubword_invRunWord τ (i.cast hsz)] at hget
  cases σ with
  | mk m hm p =>
    cases τ with
    | mk n hn q =>
      dsimp at hsz; subst hsz
      congr 1
      refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun i j ↦ ?_
      rw [perm_lt_iff_invRunWord ⟨m, hm, p⟩ i j, perm_lt_iff_invRunWord ⟨m, hn, q⟩ i j,
        hidx i, hidx j]
      rfl

/-- Adjacent positions in `π` have equal letters in `π.invRunWord` if and only if `π` has an
ascending adjacency there. -/
theorem invRunWord_adj_eq_iff_isAscAdjacencyAt (π : PatternPerm) (i : Fin (π.size - 1)) :
    π.invRunIndex (π.perm ⟨i.val, by omega⟩) = π.invRunIndex (π.perm ⟨i.val + 1, by omega⟩) ↔
      π.IsAscAdjacencyAt i := by
  let i₀ : Fin π.size := ⟨i.val, by omega⟩
  let i₁ : Fin π.size := ⟨i.val + 1, by omega⟩
  constructor
  · intro heq
    have hlt : π.perm i₀ < π.perm i₁ :=
      (π.perm_lt_iff_invRunWord i₀ i₁).mpr (Or.inr ⟨heq, Fin.lt_def.mpr (by dsimp [i₀, i₁]; omega)⟩)
    rw [isAscAdjacencyAt_iff]
    change (π.perm i₁).val = (π.perm i₀).val + 1
    by_contra hne
    have hgap : (π.perm i₀).val + 1 < (π.perm i₁).val := by
      have : (π.perm i₀).val < (π.perm i₁).val := hlt; omega
    let c : Fin π.size := ⟨(π.perm i₀).val + 1, by have := (π.perm i₁).isLt; omega⟩
    have hc1 : π.perm i₀ < c := Fin.lt_def.mpr (by dsimp [c]; omega)
    have hc2 : c < π.perm i₁ := Fin.lt_def.mpr hgap
    have hrc : π.invRunIndex c = π.invRunIndex (π.perm i₀) :=
      le_antisymm ((π.invRunIndex_mono hc2.le).trans_eq heq.symm) (π.invRunIndex_mono hc1.le)
    have hpos1 : i₀ < π.perm.symm c := by
      simpa using perm_symm_lt_of_invRunIndex_eq hc1 hrc.symm
    have hpos2 : π.perm.symm c < i₁ := by
      simpa using perm_symm_lt_of_invRunIndex_eq hc2 (hrc.trans heq)
    have h1 : i.val < (π.perm.symm c).val := hpos1
    have h2 : (π.perm.symm c).val < i.val + 1 := hpos2
    omega
  · intro hadj
    rw [isAscAdjacencyAt_iff] at hadj
    change (π.perm i₁).val = (π.perm i₀).val + 1 at hadj
    have hv_lt : (π.perm i₀).val + 1 < π.size := by have := (π.perm i₁).isLt; omega
    let v : Fin (π.size - 1) := ⟨(π.perm i₀).val, by omega⟩
    have hv0 : (⟨v.val, by omega⟩ : Fin π.size) = π.perm i₀ := Fin.ext rfl
    have hv1 : (⟨v.val + 1, hv_lt⟩ : Fin π.size) = π.perm i₁ :=
      Fin.ext (by dsimp [v]; omega)
    have hnot : (⟨v.val, by omega⟩ : Fin π.size) ∉ π.invDescentSet := by
      rw [invDescentSet_def, Equiv.Perm.mem_descentSet_iff]
      rintro ⟨h1, hlt⟩
      have h1_eq : (⟨(⟨v.val, by omega⟩ : Fin π.size).val + 1, h1⟩ : Fin π.size) = π.perm i₁ :=
        hv1
      rw [h1_eq, hv0, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hlt
      exact Nat.not_lt_of_ge (by dsimp [i₀, i₁]; omega) hlt
    have hstep := invRunIndex_succ π v
    rw [ite_eq_right hnot, add_zero, hv0, hv1] at hstep
    exact hstep.symm

private lemma invRunIndex_of_ides_eq_one (π : PatternPerm) (h : π.ides = 1) (v : Fin π.size) :
    π.invRunIndex v = if π.IsTopVal h v then 1 else 0 := by
  rw [invRunIndex_def, invDescentSet_eq_singleton π h]
  split_ifs with hv
  · rw [isTopVal_iff] at hv
    have hlt : (⟨π.idesOneSplit h, by have := π.idesOneSplit_lt h; omega⟩ : Fin π.size) < v :=
      Fin.lt_def.mpr hv
    rw [Finset.filter_singleton, ite_eq_left hlt, Finset.card_singleton]
  · rw [isTopVal_iff] at hv
    have hnot : ¬ (⟨π.idesOneSplit h, by have := π.idesOneSplit_lt h; omega⟩ : Fin π.size) < v :=
      fun hlt ↦ hv hlt
    rw [Finset.filter_singleton, ite_eq_right hnot, Finset.card_empty]

/-- For a permutation with `π.ides = 1`, an index `i` is an ascending adjacency if and only if
positions `i` and `i + 1` are either both top positions or both bottom positions. -/
theorem isAscAdjacencyAt_iff_same_kind_of_ides_eq_one {π : PatternPerm} (h : π.ides = 1)
    (i : Fin (π.size - 1)) :
    π.IsAscAdjacencyAt i ↔
      (π.IsTopPos h ⟨i.val, by omega⟩ ∧ π.IsTopPos h ⟨i.val + 1, by omega⟩) ∨
        (π.IsBottomPos h ⟨i.val, by omega⟩ ∧ π.IsBottomPos h ⟨i.val + 1, by omega⟩) := by
  rw [← invRunWord_adj_eq_iff_isAscAdjacencyAt, invRunIndex_of_ides_eq_one π h,
    invRunIndex_of_ides_eq_one π h]
  change (if π.IsTopPos h ⟨i.val, by omega⟩ then 1 else 0) =
      (if π.IsTopPos h ⟨i.val + 1, by omega⟩ then 1 else 0) ↔ _
  rw [← not_isTopPos_iff π h ⟨i.val, by omega⟩, ← not_isTopPos_iff π h ⟨i.val + 1, by omega⟩]
  by_cases h0 : π.IsTopPos h ⟨i.val, by omega⟩ <;>
    by_cases h1 : π.IsTopPos h ⟨i.val + 1, by omega⟩ <;>
    simp only [h0, h1, ite_true, ite_false, not_true_eq_false, not_false_eq_true, and_true,
      and_false, or_false, false_or, one_ne_zero, zero_ne_one]

/-- Normality characterization for embeddings into a permutation with `π.ides = 1`: `f` is normal
if and only if every pair of adjacent same-kind (top-top or bottom-bottom) positions hits `f.img`
at its right position. -/
theorem isNormal_iff_of_ides_eq_one {σ π : PatternPerm} (h : π.ides = 1)
    (f : PatternEmbedding σ π) :
    f.IsNormal ↔
      ∀ i : Fin (π.size - 1),
        ((π.IsTopPos h ⟨i.val, by omega⟩ ∧ π.IsTopPos h ⟨i.val + 1, by omega⟩) ∨
          (π.IsBottomPos h ⟨i.val, by omega⟩ ∧ π.IsBottomPos h ⟨i.val + 1, by omega⟩)) →
        ⟨i.val + 1, by omega⟩ ∈ f.img := by
  rw [PatternEmbedding.isNormal_iff]
  exact forall_congr' fun i ↦ by rw [isAscAdjacencyAt_iff_same_kind_of_ides_eq_one h i]

end InvRunWord

/-! ### 3. Fixed-descent embedding bijection and interval order isomorphism -/

section FixedIdesIso

/-- Any subword embedding between inverse-run words `σ.invRunWord ↪ π.invRunWord` induces a pattern
embedding `σ ↪ π`, without requiring `σ.ides = π.ides`. -/
def patternEmbeddingOfSubwordEmbedding {σ π : PatternPerm}
    (e : SubwordEmbedding σ.invRunWord π.invRunWord) : PatternEmbedding σ π where
  toOrderEmbedding :=
    (Fin.castOrderIso (length_invRunWord σ).symm).toOrderEmbedding.trans
      (e.toOrderEmbedding.trans (Fin.castOrderIso (length_invRunWord π)).toOrderEmbedding)
  orderIso_values i j := by
    have hletter : ∀ k : Fin σ.size,
        π.invRunIndex (π.perm ((e (k.cast (length_invRunWord σ).symm)).cast
          (length_invRunWord π))) = σ.invRunIndex (σ.perm k) := fun k ↦ by
      have he := e.getElem_val_apply (k.cast (length_invRunWord σ).symm)
      have h1 := getElem_ofSubword_invRunWord π
        ((e (k.cast (length_invRunWord σ).symm)).cast (length_invRunWord π))
      have h2 := getElem_ofSubword_invRunWord σ k
      simpa only [Fin.val_cast] using h1.symm.trans (he.trans h2)
    change π.perm ((e (i.cast (length_invRunWord σ).symm)).cast (length_invRunWord π)) <
        π.perm ((e (j.cast (length_invRunWord σ).symm)).cast (length_invRunWord π)) ↔
      σ.perm i < σ.perm j
    rw [perm_lt_iff_invRunWord π, perm_lt_iff_invRunWord σ, hletter i, hletter j]
    have hlt_e : ((e (i.cast (length_invRunWord σ).symm)).cast (length_invRunWord π)) <
        ((e (j.cast (length_invRunWord σ).symm)).cast (length_invRunWord π)) ↔ i < j := by
      exact (Fin.castOrderIso (length_invRunWord π)).lt_iff_lt.trans
        (e.toOrderEmbedding.lt_iff_lt.trans (Fin.castOrderIso (length_invRunWord σ).symm).lt_iff_lt)
    rw [hlt_e]

private lemma invRunIndex_perm_apply_eq_of_ides_eq {σ π : PatternPerm} (h : σ.ides = π.ides)
    (f : PatternEmbedding σ π) (i : Fin σ.size) :
    π.invRunIndex (π.perm (f i)) = σ.invRunIndex (σ.perm i) := by
  let g : Fin σ.size → ℕ := fun v ↦ π.invRunIndex (π.perm (f (σ.perm.symm v)))
  have hstep : ∀ v : Fin (σ.size - 1),
      g ⟨v.val, by omega⟩ +
          (if (⟨v.val, by omega⟩ : Fin σ.size) ∈ σ.invDescentSet then 1 else 0) ≤
        g ⟨v.val + 1, by omega⟩ := by
    intro v
    let v₀ : Fin σ.size := ⟨v.val, by omega⟩
    let v₁ : Fin σ.size := ⟨v.val + 1, by omega⟩
    have hvlt : π.perm (f (σ.perm.symm v₀)) < π.perm (f (σ.perm.symm v₁)) := by
      rw [f.perm_apply_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Fin.lt_def.mpr (by dsimp [v₀, v₁]; omega)
    by_cases hmem : v₀ ∈ σ.invDescentSet
    · rw [ite_eq_left hmem]
      rw [invDescentSet_def, Equiv.Perm.mem_descentSet_iff] at hmem
      have hfpos : f (σ.perm.symm v₁) < f (σ.perm.symm v₀) := f.strictMono hmem.2
      rcases (π.perm_lt_iff_invRunWord _ _).mp hvlt with hlt | ⟨_, hpos⟩
      · exact hlt
      · exact absurd hpos (not_lt_of_gt hfpos)
    · rw [ite_eq_right hmem, add_zero]
      dsimp only [g]
      exact π.invRunIndex_mono hvlt.le
  have hdiff : ∀ d : ℕ, ∀ (a : Fin σ.size) (hd : a.val + d < σ.size),
      σ.invRunIndex ⟨a.val + d, hd⟩ + g a ≤ g ⟨a.val + d, hd⟩ + σ.invRunIndex a := by
    intro d; induction d with
    | zero => intro a _; exact le_of_eq (add_comm _ _)
    | succ d ih =>
      intro a hd
      have h1 := ih a (by omega)
      have h2 := hstep ⟨a.val + d, by omega⟩
      have h3 := invRunIndex_succ σ ⟨a.val + d, by omega⟩
      have hfin : (⟨a.val + (d + 1), hd⟩ : Fin σ.size) = ⟨a.val + d + 1, by omega⟩ :=
        Fin.ext (Nat.add_assoc a.val d 1).symm
      rw [hfin]
      dsimp only at h2 h3
      omega
  have hge : ∀ v : Fin σ.size, σ.invRunIndex v ≤ g v := fun v ↦ by
    have hd := hdiff v.val ⟨0, σ.size_pos⟩ (by simp)
    have hzero : (⟨(⟨0, σ.size_pos⟩ : Fin σ.size).val + v.val, by simp⟩ : Fin σ.size) = v :=
      Fin.ext (by simp)
    rw [hzero, invRunIndex_zero] at hd
    omega
  have hle : ∀ v : Fin σ.size, g v ≤ σ.invRunIndex v := fun v ↦ by
    have hd := hdiff (σ.size - 1 - v.val) v (by have := v.isLt; omega)
    have hlast : (⟨v.val + (σ.size - 1 - v.val), by have := v.isLt; omega⟩ : Fin σ.size) =
        ⟨σ.size - 1, by have := σ.size_pos; omega⟩ := Fin.ext (by have := v.isLt; dsimp; omega)
    rw [hlast, invRunIndex_last] at hd
    have htop : g ⟨σ.size - 1, by have := σ.size_pos; omega⟩ ≤ σ.ides :=
      (π.invRunIndex_le_ides _).trans_eq h.symm
    omega
  have hgv := le_antisymm (hle (σ.perm i)) (hge (σ.perm i))
  simpa only [g, Equiv.symm_apply_apply] using hgv

/-- Canonical bijection between pattern embeddings `σ ↪ π` and subword embeddings
`σ.invRunWord ↪ π.invRunWord` whenever `σ.ides = π.ides`. -/
def embeddingEquivSubwordEmbedding {σ π : PatternPerm} (h : σ.ides = π.ides) :
    PatternEmbedding σ π ≃ SubwordEmbedding σ.invRunWord π.invRunWord where
  toFun f :=
    { toOrderEmbedding :=
        (Fin.castOrderIso (length_invRunWord σ)).toOrderEmbedding.trans
          (f.toOrderEmbedding.trans (Fin.castOrderIso (length_invRunWord π).symm).toOrderEmbedding)
      get_eq i := by
        have h1 := getElem_ofSubword_invRunWord π (f (i.cast (length_invRunWord σ)))
        have h2 := getElem_ofSubword_invRunWord σ (i.cast (length_invRunWord σ))
        have h3 := invRunIndex_perm_apply_eq_of_ides_eq h f (i.cast (length_invRunWord σ))
        simpa only [Fin.getElem_fin, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
          Fin.castOrderIso_apply, PatternEmbedding.coe_toOrderEmbedding, Fin.val_cast] using
          h1.trans (h3.trans h2.symm) }
  invFun := patternEmbeddingOfSubwordEmbedding
  left_inv f := PatternEmbedding.ext fun i ↦ Fin.ext rfl
  right_inv e := SubwordEmbedding.ext fun i ↦ Fin.ext rfl

@[grind =] theorem val_embeddingEquivSubwordEmbedding_apply {σ π : PatternPerm}
    (h : σ.ides = π.ides) (f : PatternEmbedding σ π) (i : Fin σ.invRunWord.length) :
    (embeddingEquivSubwordEmbedding h f i).val = (f (i.cast (length_invRunWord σ))).val := by
  simp [embeddingEquivSubwordEmbedding]

/-- When `σ.ides = π.ides`, a pattern embedding `f : PatternEmbedding σ π` is normal if and only if
the corresponding subword embedding `σ.invRunWord ↪ π.invRunWord` is normal. -/
theorem isNormal_iff_subwordEmbedding_isNormal {σ π : PatternPerm} (h : σ.ides = π.ides)
    (f : PatternEmbedding σ π) :
    f.IsNormal ↔ (embeddingEquivSubwordEmbedding h f).IsNormal := by
  rw [PatternEmbedding.isNormal_iff, SubwordEmbedding.isNormal_iff]
  constructor
  · intro hnorm j₁ j₂ hj hlet
    have hj2_lt : j₂.val < π.size := (length_invRunWord π) ▸ j₂.isLt
    have hj1 : j₁.val < π.size - 1 := by omega
    have h1 := getElem_ofSubword_invRunWord π ⟨j₁.val, by omega⟩
    have h2 := getElem_ofSubword_invRunWord π ⟨j₁.val + 1, by omega⟩
    have hadj : π.IsAscAdjacencyAt ⟨j₁.val, hj1⟩ := by
      rw [← invRunWord_adj_eq_iff_isAscAdjacencyAt]
      have hl' : π.invRunWord.ofSubword[j₁.val]'(by simp; omega) =
          π.invRunWord.ofSubword[j₁.val + 1]'(by simp; omega) := by
        simpa only [Fin.getElem_fin, hj] using hlet
      exact h1.symm.trans (hl'.trans h2)
    obtain ⟨k, hk⟩ := PatternEmbedding.mem_img.mp (hnorm ⟨j₁.val, hj1⟩ hadj)
    refine ⟨k.cast (length_invRunWord σ).symm, Fin.ext ?_⟩
    rw [val_embeddingEquivSubwordEmbedding_apply]
    change (f k).val = j₂.val
    rw [hk]; exact hj.symm
  · intro hnorm i hi
    have heq := (invRunWord_adj_eq_iff_isAscAdjacencyAt π i).mpr hi
    let j₁ : Fin π.invRunWord.length := ⟨i.val, by rw [length_invRunWord]; omega⟩
    let j₂ : Fin π.invRunWord.length := ⟨i.val + 1, by rw [length_invRunWord]; omega⟩
    have hlet : π.invRunWord.ofSubword[j₁] = π.invRunWord.ofSubword[j₂] := by
      have h1 := getElem_ofSubword_invRunWord π ⟨i.val, by omega⟩
      have h2 := getElem_ofSubword_invRunWord π ⟨i.val + 1, by omega⟩
      simpa only [Fin.getElem_fin, j₁, j₂] using h1.trans (heq.trans h2.symm)
    obtain ⟨k, hk⟩ := hnorm j₁ j₂ rfl hlet
    refine PatternEmbedding.mem_img.mpr ⟨k.cast (length_invRunWord σ), Fin.ext ?_⟩
    have hval := congrArg Fin.val hk
    rwa [val_embeddingEquivSubwordEmbedding_apply] at hval

/-- When `σ.ides = π.ides`, the number of normal pattern embeddings of `σ` into `π` equals the
number of Björner-normal subword embeddings of `σ.invRunWord` into `π.invRunWord`. -/
theorem normalEmbeddingCount_eq_subword_normalEmbeddingCount {σ π : PatternPerm}
    (h : σ.ides = π.ides) :
    normalEmbeddingCount σ π = Subword.normalEmbeddingCount σ.invRunWord π.invRunWord := by
  rw [normalEmbeddingCount_def, Subword.normalEmbeddingCount_def]
  refine Finset.card_nbij' (embeddingEquivSubwordEmbedding h)
    (embeddingEquivSubwordEmbedding h).symm
    (fun f hf ↦ Subword.mem_normalEmbeddings.mpr
      ((isNormal_iff_subwordEmbedding_isNormal h f).mp (mem_normalEmbeddings.mp hf)))
    (fun e he ↦ mem_normalEmbeddings.mpr
      ((isNormal_iff_subwordEmbedding_isNormal h ((embeddingEquivSubwordEmbedding h).symm e)).mpr
        (by simpa using Subword.mem_normalEmbeddings.mp he)))
    (fun f _ ↦ (embeddingEquivSubwordEmbedding h).symm_apply_apply f)
    (fun e _ ↦ (embeddingEquivSubwordEmbedding h).apply_symm_apply e)

/-- Whenever `σ.ides = π.ides`, pattern containment `σ ≤ π` is equivalent to subword containment
`σ.invRunWord ≤ π.invRunWord`. -/
theorem le_iff_invRunWord_le_of_ides_eq {σ π : PatternPerm} (h : σ.ides = π.ides) :
    σ ≤ π ↔ σ.invRunWord ≤ π.invRunWord := by
  rw [le_iff_nonempty_embedding, Subword.le_iff_nonempty_embedding]
  exact (embeddingEquivSubwordEmbedding h).nonempty_congr

/-- **Smith's interval isomorphism**: whenever `σ.ides = π.ides`, the closed interval `[σ, π]` in
`PatternPerm` is order-isomorphic to the closed interval `[σ.invRunWord, π.invRunWord]` in the
subword poset `Subword ℕ`. -/
noncomputable def IccOrderIsoSubwordIcc {σ π : PatternPerm} (h : σ.ides = π.ides) :
    Set.Icc σ π ≃o Set.Icc σ.invRunWord π.invRunWord := by
  have hmem : ∀ τ ∈ Set.Icc σ π, τ.invRunWord ∈ Set.Icc σ.invRunWord π.invRunWord := by
    intro τ ⟨hστ, hτπ⟩
    have hτ_ides : τ.ides = π.ides :=
      le_antisymm (ides_le_of_le hτπ) (h ▸ ides_le_of_le hστ)
    exact ⟨(le_iff_invRunWord_le_of_ides_eq (h.trans hτ_ides.symm)).mp hστ,
      (le_iff_invRunWord_le_of_ides_eq hτ_ides).mp hτπ⟩
  let f : Set.Icc σ π ↪o Set.Icc σ.invRunWord π.invRunWord :=
    { toFun := fun τ ↦ ⟨τ.1.invRunWord, hmem τ.1 τ.2⟩
      inj' := fun τ₁ τ₂ heq ↦ Subtype.ext (invRunWord_injective (congrArg Subtype.val heq))
      map_rel_iff' := fun {τ₁ τ₂} ↦ by
        have h1 : τ₁.1.ides = π.ides :=
          le_antisymm (ides_le_of_le τ₁.2.2) (h ▸ ides_le_of_le τ₁.2.1)
        have h2 : τ₂.1.ides = π.ides :=
          le_antisymm (ides_le_of_le τ₂.2.2) (h ▸ ides_le_of_le τ₂.2.1)
        exact (le_iff_invRunWord_le_of_ides_eq (h1.trans h2.symm)).symm }
  refine OrderIso.ofSurjective f fun ⟨w, hσw, hwπ⟩ ↦ ?_
  obtain ⟨e₁⟩ := Subword.le_iff_nonempty_embedding.mp hσw
  obtain ⟨e₂⟩ := Subword.le_iff_nonempty_embedding.mp hwπ
  let f₁₂ : PatternEmbedding σ π := patternEmbeddingOfSubwordEmbedding (e₁.trans e₂)
  let S : Finset (Fin π.size) :=
    e₂.img.map (Fin.castOrderIso (length_invRunWord π)).toEmbedding
  have hsub : f₁₂.img ⊆ S := by
    intro x hx
    obtain ⟨i, rfl⟩ := PatternEmbedding.mem_img.mp hx
    refine Finset.mem_map.mpr ⟨(e₁.trans e₂) (i.cast (length_invRunWord σ).symm),
      e₁.img_trans_subset e₂ (SubwordEmbedding.apply_mem_img (e₁.trans e₂) _), ?_⟩
    exact Fin.ext rfl
  have hS : S.Nonempty := f₁₂.img_nonempty.mono hsub
  let τ : PatternPerm := π.subperm S hS
  have hστ : σ ≤ τ := le_subperm_of_img_subset hS f₁₂ hsub
  have hτπ : τ ≤ π := π.subperm_le S hS
  have hτ_ides : τ.ides = π.ides := le_antisymm (ides_le_of_le hτπ) (h ▸ ides_le_of_le hστ)
  let eτ : SubwordEmbedding τ.invRunWord π.invRunWord :=
    embeddingEquivSubwordEmbedding hτ_ides (π.subpermEmbedding S hS)
  have himg_eq : eτ.img = e₂.img := by
    ext j
    rw [SubwordEmbedding.mem_img]
    constructor
    · rintro ⟨i, rfl⟩
      have hmemS : (π.subpermEmbedding S hS) (i.cast (length_invRunWord τ)) ∈
          (π.subpermEmbedding S hS).img := PatternEmbedding.mem_img.mpr ⟨_, rfl⟩
      rw [img_subpermEmbedding] at hmemS
      obtain ⟨j', hj', hj'eq⟩ := Finset.mem_map.mp hmemS
      have : eτ i = j' := Fin.ext (by
        rw [val_embeddingEquivSubwordEmbedding_apply]
        exact (congrArg Fin.val hj'eq).symm)
      rwa [this]
    · intro hj
      have hjS : j.cast (length_invRunWord π) ∈ (π.subpermEmbedding S hS).img := by
        rw [img_subpermEmbedding]
        exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
      obtain ⟨i, hi⟩ := PatternEmbedding.mem_img.mp hjS
      refine ⟨i.cast (length_invRunWord τ).symm, Fin.ext ?_⟩
      rw [val_embeddingEquivSubwordEmbedding_apply]
      change ((π.subpermEmbedding S hS) i).val = j.val
      exact congrArg Fin.val hi
  refine ⟨⟨τ, hστ, hτπ⟩, Subtype.ext ?_⟩
  change τ.invRunWord = w
  rw [← Subword.extract_img eτ, himg_eq, Subword.extract_img e₂]

@[simp, grind =] theorem coe_IccOrderIsoSubwordIcc_apply {σ π : PatternPerm}
    (h : σ.ides = π.ides) (τ : Set.Icc σ π) :
    (IccOrderIsoSubwordIcc h τ : Subword ℕ) = τ.1.invRunWord := rfl

end FixedIdesIso

/-! ### 4. Smith's fixed-descent Möbius theorems and concrete witnesses -/

section SmithMobius

/-- **Smith's fixed-inverse-descent Möbius formula**: if `σ.ides = π.ides`, then over any ring `R`,
`μ_R(σ, π) = (-1)^(|π| - |σ|) * normalEmbeddingCount σ π`. -/
theorem mu_eq_neg_one_pow_mul_normalEmbeddingCount_of_ides_eq {R : Type*} [Ring R]
    {σ π : PatternPerm} (h : σ.ides = π.ides) :
    IncidenceAlgebra.mu R σ π =
      (-1 : R) ^ (π.size - σ.size) * (normalEmbeddingCount σ π : R) := by
  by_cases hle : σ ≤ π
  · let σ' : Set.Icc σ π := ⟨σ, le_rfl, hle⟩
    let π' : Set.Icc σ π := ⟨π, hle, le_rfl⟩
    let iso := IccOrderIsoSubwordIcc h
    calc IncidenceAlgebra.mu R σ π
        = IncidenceAlgebra.mu R σ' π' := (IncidenceAlgebra.mu_subtype_Icc σ' π').symm
      _ = IncidenceAlgebra.mu R (iso σ') (iso π') := (iso.mu_map σ' π').symm
      _ = IncidenceAlgebra.mu R σ.invRunWord π.invRunWord :=
          IncidenceAlgebra.mu_subtype_Icc (iso σ') (iso π')
      _ = (-1 : R) ^ (π.invRunWord.length - σ.invRunWord.length) *
            (Subword.normalEmbeddingCount σ.invRunWord π.invRunWord : R) :=
          Subword.mu_eq_neg_one_pow_mul_normalEmbeddingCount σ.invRunWord π.invRunWord
      _ = (-1 : R) ^ (π.size - σ.size) * (normalEmbeddingCount σ π : R) := by
          rw [length_invRunWord, length_invRunWord,
            normalEmbeddingCount_eq_subword_normalEmbeddingCount h]
  · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hle,
      normalEmbeddingCount_eq_zero_of_not_le hle, Nat.cast_zero, mul_zero]

/-- **Smith's fixed-descent Möbius formula**: if `σ.des = π.des`, then over any ring `R`,
`μ_R(σ, π) = (-1)^(|π| - |σ|) * normalEmbeddingCount σ π`. -/
theorem mu_eq_neg_one_pow_mul_normalEmbeddingCount_of_des_eq {R : Type*} [Ring R]
    {σ π : PatternPerm} (h : σ.des = π.des) :
    IncidenceAlgebra.mu R σ π =
      (-1 : R) ^ (π.size - σ.size) * (normalEmbeddingCount σ π : R) := by
  have hinv : σ.inv.ides = π.inv.ides := by
    rwa [← des_eq_ides_inv, ← des_eq_ides_inv]
  rw [← mu_inv (𝕜 := R) σ π, mu_eq_neg_one_pow_mul_normalEmbeddingCount_of_ides_eq hinv,
    size_inv, size_inv, normalEmbeddingCount_inv]

/-- Reverse-complement preserves the number of normal pattern embeddings whenever
`σ.ides = π.ides`. -/
theorem normalEmbeddingCount_revComplement_of_ides_eq {σ π : PatternPerm} (h : σ.ides = π.ides) :
    normalEmbeddingCount σ.revComplement π.revComplement = normalEmbeddingCount σ π := by
  have hrc : σ.revComplement.ides = π.revComplement.ides := by
    rw [ides_revComplement, ides_revComplement, h]
  have hmu : IncidenceAlgebra.mu ℤ σ.revComplement π.revComplement =
      IncidenceAlgebra.mu ℤ σ π := mu_revComplement σ π
  rw [mu_eq_neg_one_pow_mul_normalEmbeddingCount_of_ides_eq hrc,
    mu_eq_neg_one_pow_mul_normalEmbeddingCount_of_ides_eq h] at hmu
  simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hmu

end SmithMobius

section Witnesses

/-- Concrete example: `σ = 123` has `4` pattern embeddings into `π = 165234`. -/
theorem embeddingCount_perm123_165234 :
    embeddingCount perm123 (ofList [1, 6, 5, 2, 3, 4] (by decide) (by decide) (by decide)) = 4 := by
  decide

/-- Concrete example: `σ = 123` has `2` normal pattern embeddings into `π = 165234`. -/
theorem normalEmbeddingCount_perm123_165234 :
    normalEmbeddingCount perm123
      (ofList [1, 6, 5, 2, 3, 4] (by decide) (by decide) (by decide)) = 2 := by
  decide

/-- Concrete witnesses for normal embeddings, inverse-run words, and Smith's Möbius formula. -/
theorem normalEmbedding_witnesses :
    let π := ofList [1, 6, 5, 2, 3, 4] (by decide) (by decide) (by decide)
    embeddingCount perm123 π = 4 ∧ normalEmbeddingCount perm123 π = 2 ∧
      (ofList [3, 1, 2, 4, 5] (by decide) (by decide) (by decide)).invRunWord =
        Subword.toSubword [1, 0, 0, 1, 1] ∧
      IncidenceAlgebra.mu ℤ perm21
        (ofList [3, 1, 2, 4, 5] (by decide) (by decide) (by decide)) = 0 ∧
      IncidenceAlgebra.mu ℤ perm21
        (ofList [2, 4, 1, 3] (by decide) (by decide) (by decide)) = 3 := by
  have h1 : (ofList [3, 1, 2, 4, 5] (by decide) (by decide) (by decide)).ides = 1 := by decide
  have h2 : (ofList [2, 4, 1, 3] (by decide) (by decide) (by decide)).des = 1 := by decide
  refine ⟨embeddingCount_perm123_165234, normalEmbeddingCount_perm123_165234, by decide, ?_, ?_⟩
  · rw [mu_eq_neg_one_pow_mul_normalEmbeddingCount_of_ides_eq (ides_perm21.trans h1.symm)]
    decide
  · rw [mu_eq_neg_one_pow_mul_normalEmbeddingCount_of_des_eq (des_perm21.trans h2.symm)]
    decide

end Witnesses

end PatternPerm
