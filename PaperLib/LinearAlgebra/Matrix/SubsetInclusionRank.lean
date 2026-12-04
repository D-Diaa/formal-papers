module

public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Rank of the Subset-Inclusion Incidence Matrix

This file defines the subset-inclusion incidence matrix $M_{n, j}$ over an arbitrary ring with
`0` and `1` — whose rows are indexed by subsets $\alpha \subseteq \mathrm{Fin}\ n$ of cardinality
strictly less than $j$ and whose columns are indexed by $j$-subsets
$\beta \subseteq \mathrm{Fin}\ n$, with entry $(\alpha, \beta) = 1$ if $\alpha \subseteq \beta$
and $0$ otherwise — and proves that over any field $F$, for all $1 \le j \le \lfloor n / 2 \rfloor$,
$$\mathrm{rk}_F(M_{n, j}) = \binom{n}{j - 1}, \qquad
  \dim_F \ker(M_{n, j}) = \binom{n}{j} - \binom{n}{j - 1}.$$

The proof is characteristic-free:
* The lower bound $\dim_F \ker(M_{n, j}) \ge \binom{n}{j} - \binom{n}{j - 1}$ constructs an
  explicit triangular family of kernel vectors indexed by ballot $j$-subsets of $\mathrm{Fin}\ n$
  (counted by André's reflection principle).
* The lower bound $\mathrm{rk}_F(M_{n, j}) \ge \binom{n}{j - 1}$ proceeds by Pascal block
  induction on $n$, anchored at the square-boundary case $n = 2j - 1$ where Möbius inversion on
  the Boolean lattice shows $\ker(M_{2j - 1, j}) = 0$.

## Main declarations

* `Matrix.subsetInclusionIncidenceMatrix`: the subset-inclusion incidence matrix $M_{n, j}$.
* `Matrix.subsetInclusionIncidenceMatrix_apply`: entry evaluation lemma.
* `Matrix.rank_subsetInclusionIncidenceMatrix_two_mul_sub_one`: full column rank at $n = 2j - 1$.
* `Matrix.rank_subsetInclusionIncidenceMatrix`: characteristic-free rank formula
  $\mathrm{rk}_F(M_{n, j}) = \binom{n}{j - 1}$ for $1 \le j \le \lfloor n / 2 \rfloor$.
* `Matrix.finrank_ker_subsetInclusionIncidenceMatrix`: kernel dimension formula
  $\dim_F \ker(M_{n, j}) = \binom{n}{j} - \binom{n}{j - 1}$ for $1 \le j \le \lfloor n / 2 \rfloor$.

## References

* D. H. Gottlieb, *A certain class of incidence matrices*, Proc. Amer. Math. Soc. **17** (1966),
  1233–1237.
* R. M. Wilson, *A diagonal form for the incidence matrices of $t$-subsets vs. $k$-subsets*,
  European J. Combin. **11** (1990), 609–615.
-/

public section

noncomputable section

open Finset

namespace Matrix

/-- The subset-inclusion incidence matrix $M_{n, j}$ over `R`: rows are indexed by subsets
$\alpha \subseteq \mathrm{Fin}\ n$ with $|\alpha| < j$, columns by $j$-subsets
$\beta \subseteq \mathrm{Fin}\ n$, and entry $(\alpha, \beta)$ is `1` if $\alpha \subseteq \beta$
and `0` otherwise. -/
def subsetInclusionIncidenceMatrix (n j : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix {α : Finset (Fin n) // α.card < j}
      {β : Finset (Fin n) // β.card = j} R :=
  Matrix.of fun α β ↦ if α.1 ⊆ β.1 then 1 else 0

@[simp]
theorem subsetInclusionIncidenceMatrix_apply {n j : ℕ} {R : Type*} [Zero R] [One R]
    (α : {α : Finset (Fin n) // α.card < j})
    (β : {β : Finset (Fin n) // β.card = j}) :
    subsetInclusionIncidenceMatrix n j R α β = if α.1 ⊆ β.1 then 1 else 0 := by
  rfl

private lemma card_subtype_card_eq (n j : ℕ) :
    Fintype.card {β : Finset (Fin n) // β.card = j} = Nat.choose n j := by
  classical
  have h : (Finset.univ : Finset (Finset (Fin n))).filter (fun β ↦ β.card = j) =
      (Finset.univ : Finset (Fin n)).powersetCard j := by ext β; simp [mem_powersetCard]
  rw [Fintype.card_subtype, h, card_powersetCard, card_univ, Fintype.card_fin]

private def pairChooseSet {n j : ℕ} (a b : Fin j ↪ Fin n)
    (hdisj : ∀ r s, a r ≠ b s) (S : Finset (Fin j)) :
    {β : Finset (Fin n) // β.card = j} :=
  ⟨Finset.univ.image fun r ↦ if r ∈ S then a r else b r, by
    classical
    rw [card_image_of_injective _ (fun r s hrs ↦ ?_), card_univ, Fintype.card_fin]
    by_cases hr : r ∈ S <;> by_cases hs : s ∈ S <;> simp only [hr, hs, ↓reduceIte] at hrs
    · exact a.injective hrs
    · exact False.elim (hdisj r s hrs)
    · exact False.elim (hdisj s r hrs.symm)
    · exact b.injective hrs⟩

private lemma pairChooseSet_injective {n j : ℕ} (a b : Fin j ↪ Fin n)
    (hdisj : ∀ r s, a r ≠ b s) :
    Function.Injective (pairChooseSet a b hdisj) := by
  classical
  intro S₁ S₂ hS
  have hset : (pairChooseSet a b hdisj S₁).1 = (pairChooseSet a b hdisj S₂).1 :=
    congrArg Subtype.val hS
  ext r
  have hmem : ∀ S : Finset (Fin j), a r ∈ (pairChooseSet a b hdisj S).1 ↔ r ∈ S := fun S ↦ by
    simp only [pairChooseSet, mem_image, mem_univ, true_and]; constructor
    · rintro ⟨s, hs⟩
      by_cases hsin : s ∈ S
      · simp only [hsin, ↓reduceIte] at hs; rwa [a.injective hs] at hsin
      · simp only [hsin, ↓reduceIte] at hs; exact False.elim (hdisj r s hs.symm)
    · intro hr; exact ⟨r, by simp [hr]⟩
  rw [← hmem S₁, ← hmem S₂, hset]

private lemma mem_pairChooseSet_iff_mem_or {n j : ℕ} (a b : Fin j ↪ Fin n)
    (hdisj : ∀ r s, a r ≠ b s) (S : Finset (Fin j)) (x : Fin n) :
    x ∈ (pairChooseSet a b hdisj S).1 ↔
      ∃ r : Fin j, (r ∈ S ∧ x = a r) ∨ (r ∉ S ∧ x = b r) := by
  classical
  simp only [pairChooseSet, mem_image, mem_univ, true_and]; constructor
  · rintro ⟨r, hr⟩
    by_cases hrS : r ∈ S
    · exact ⟨r, .inl ⟨hrS, by simpa [hrS] using hr.symm⟩⟩
    · exact ⟨r, .inr ⟨hrS, by simpa [hrS] using hr.symm⟩⟩
  · rintro ⟨r, ⟨hrS, rfl⟩ | ⟨hrS, rfl⟩⟩ <;> exact ⟨r, by simp [hrS]⟩

private def pairSignedVec {F : Type*} [Field F] {n j : ℕ} (a b : Fin j ↪ Fin n)
    (hdisj : ∀ r s, a r ≠ b s) : {β : Finset (Fin n) // β.card = j} → F :=
  fun β ↦ ∑ S : Finset (Fin j), if pairChooseSet a b hdisj S = β then (-1 : F) ^ S.card else 0

private lemma pairSignedVec_apply_pairChooseSet {F : Type*} [Field F] {n j : ℕ}
    (a b : Fin j ↪ Fin n) (hdisj : ∀ r s, a r ≠ b s) (S : Finset (Fin j)) :
    pairSignedVec (F := F) a b hdisj (pairChooseSet a b hdisj S) = (-1 : F) ^ S.card := by
  classical
  rw [pairSignedVec, sum_eq_single S]
  · simp
  · intro S' _ hne; rw [ite_eq_right_iff]; intro heq
    exact False.elim (hne (pairChooseSet_injective a b hdisj heq))
  · intro h; exact False.elim (h (mem_univ S))

private lemma pairSignedVec_support_subset {F : Type*} [Field F] {n j : ℕ}
    (a b : Fin j ↪ Fin n) (hdisj : ∀ r s, a r ≠ b s)
    {β : {β : Finset (Fin n) // β.card = j}}
    (hβ : pairSignedVec (F := F) a b hdisj β ≠ 0) :
    ∃ S : Finset (Fin j), pairChooseSet a b hdisj S = β := by
  classical
  by_contra! hnot; rw [pairSignedVec] at hβ
  exact hβ (sum_eq_zero fun S _ ↦ ite_eq_right_iff.mpr fun hEq ↦ False.elim (hnot S hEq))

private lemma pairSignedVec_mem_ker {F : Type*} [Field F] {n j : ℕ}
    (a b : Fin j ↪ Fin n) (hdisj : ∀ r s, a r ≠ b s) :
    pairSignedVec (F := F) a b hdisj ∈
      LinearMap.ker (subsetInclusionIncidenceMatrix n j F).mulVecLin := by
  classical
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext α
  rw [Pi.zero_apply, Matrix.mulVec_apply, dotProduct]
  have hsum :
      (∑ β : {β : Finset (Fin n) // β.card = j},
          subsetInclusionIncidenceMatrix n j F α β * pairSignedVec (F := F) a b hdisj β) =
        ∑ S : Finset (Fin j),
          (if α.1 ⊆ (pairChooseSet a b hdisj S).1 then (1 : F) else 0) * (-1 : F) ^ S.card := by
    have hsub :
        (∑ β : {β : Finset (Fin n) // β.card = j},
            subsetInclusionIncidenceMatrix n j F α β * pairSignedVec (F := F) a b hdisj β) =
          ∑ β ∈ (Finset.univ : Finset (Finset (Fin j))).image (pairChooseSet a b hdisj),
            subsetInclusionIncidenceMatrix n j F α β * pairSignedVec (F := F) a b hdisj β := by
      rw [← sum_subset (subset_univ _)]; intro β _ hβ
      have hz : pairSignedVec (F := F) a b hdisj β = 0 := by
        rw [pairSignedVec]
        exact sum_eq_zero fun S _ ↦ ite_eq_right_iff.mpr fun hEq ↦
          False.elim (hβ (mem_image.mpr ⟨S, mem_univ S, hEq⟩))
      rw [hz, mul_zero]
    rw [hsub, sum_image (fun S₁ _ S₂ _ h ↦ pairChooseSet_injective a b hdisj h)]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [pairSignedVec_apply_pairChooseSet, subsetInclusionIncidenceMatrix_apply]
  simp only [Matrix.row_apply]; rw [hsum]
  by_cases hbad : ∃ x ∈ α.1, ∀ r : Fin j, x ≠ a r ∧ x ≠ b r
  · obtain ⟨x, hxα, hxne⟩ := hbad; refine sum_eq_zero fun S _ ↦ ?_
    have hnot : ¬ α.1 ⊆ (pairChooseSet a b hdisj S).1 := fun hsub ↦ by
      rcases (mem_pairChooseSet_iff_mem_or a b hdisj S x).mp (hsub hxα) with
        ⟨r, ⟨_, hxa⟩ | ⟨_, hxb⟩⟩
      · exact (hxne r).1 hxa
      · exact (hxne r).2 hxb
    simp [hnot]
  · push Not at hbad
    have hex_pair : ∃ r₀ : Fin j, a r₀ ∉ α.1 ∧ b r₀ ∉ α.1 := by
      by_contra! hcov
      have hinj_alpha : j ≤ α.1.card := by
        let f : Fin j → Fin n := fun r ↦ if a r ∈ α.1 then a r else b r
        have hf_mem : ∀ r : Fin j, f r ∈ α.1 := fun r ↦ by
          by_cases ha : a r ∈ α.1 <;> simp [f, ha, hcov r]
        have hf_inj : Function.Injective f := fun r s hrs ↦ by
          dsimp [f] at hrs
          by_cases hr : a r ∈ α.1 <;> by_cases hs : a s ∈ α.1 <;>
            simp only [hr, hs, ↓reduceIte] at hrs
          · exact a.injective hrs
          · exact False.elim (hdisj r s hrs)
          · exact False.elim (hdisj s r hrs.symm)
          · exact b.injective hrs
        simpa using card_le_card_of_injOn (s := Finset.univ) f (fun r _ ↦ hf_mem r)
          (fun r _ s _ h ↦ hf_inj h)
      exact absurd α.2 (not_lt.mpr hinj_alpha)
    obtain ⟨r₀, hra₀, hrb₀⟩ := hex_pair
    let term (S : Finset (Fin j)) : F :=
      (if α.1 ⊆ (pairChooseSet a b hdisj S).1 then (1 : F) else 0) * (-1 : F) ^ S.card
    have hmem_other : ∀ S (x : Fin n), x ≠ a r₀ → x ≠ b r₀ →
        (x ∈ (pairChooseSet a b hdisj (insert r₀ S)).1 ↔
          x ∈ (pairChooseSet a b hdisj S).1) := fun S x hxa hxb ↦ by
      simp only [mem_pairChooseSet_iff_mem_or]
      constructor <;> rintro ⟨r, hr⟩ <;>
        have hne : r ≠ r₀ := by
          rintro rfl; rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hxa rfl
          · exact hxb rfl
      · rcases hr with ⟨hrS, hx⟩ | ⟨hrS, hx⟩
        · exact ⟨r, .inl ⟨(mem_insert.mp hrS).resolve_left hne, hx⟩⟩
        · exact ⟨r, .inr ⟨fun h ↦ hrS (mem_insert_of_mem h), hx⟩⟩
      · rcases hr with ⟨hrS, hx⟩ | ⟨hrS, hx⟩
        · exact ⟨r, .inl ⟨mem_insert_of_mem hrS, hx⟩⟩
        · exact ⟨r, .inr ⟨fun h ↦ hrS ((mem_insert.mp h).resolve_left hne), hx⟩⟩
    have hsub_ins : ∀ S : Finset (Fin j),
        α.1 ⊆ (pairChooseSet a b hdisj (insert r₀ S)).1 ↔
          α.1 ⊆ (pairChooseSet a b hdisj S).1 := fun S ↦
      ⟨fun hsub x hx ↦ (hmem_other S x (fun h ↦ hra₀ (h ▸ hx))
        (fun h ↦ hrb₀ (h ▸ hx))).mp (hsub hx),
       fun hsub x hx ↦ (hmem_other S x (fun h ↦ hra₀ (h ▸ hx))
        (fun h ↦ hrb₀ (h ▸ hx))).mpr (hsub hx)⟩
    have hpair : ∀ S ∈ (Finset.univ.filter fun S : Finset (Fin j) ↦ r₀ ∉ S),
        term S + term (insert r₀ S) = 0 := fun S hS ↦ by
      have hr0S : r₀ ∉ S := (mem_filter.mp hS).2; dsimp [term]
      by_cases hsub : α.1 ⊆ (pairChooseSet a b hdisj S).1
      · have hsub' : α.1 ⊆ (pairChooseSet a b hdisj (insert r₀ S)).1 := (hsub_ins S).mpr hsub
        simp only [hsub, hsub', ↓reduceIte, card_insert_of_notMem hr0S, pow_succ]; ring
      · have hsub' : ¬ α.1 ⊆ (pairChooseSet a b hdisj (insert r₀ S)).1 :=
          fun h ↦ hsub ((hsub_ins S).mp h)
        simp [hsub, hsub']
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin j) ↦ r₀ ∉ S)]
    have himg : (Finset.univ.filter fun S : Finset (Fin j) ↦ ¬ r₀ ∉ S) =
        (Finset.univ.filter fun S : Finset (Fin j) ↦ r₀ ∉ S).image (insert r₀) := by
      ext S; simp only [mem_filter, mem_univ, true_and, not_not, mem_image]
      exact ⟨fun hS ↦ ⟨S.erase r₀, notMem_erase r₀ S, insert_erase hS⟩,
        fun ⟨T, _, hT⟩ ↦ hT ▸ mem_insert_self r₀ T⟩
    rw [himg, sum_image (fun S₁ h₁ S₂ h₂ heq ↦ by
      have hr1 := (mem_filter.mp h₁).2; have hr2 := (mem_filter.mp h₂).2
      simpa [erase_insert hr1, erase_insert hr2] using congrArg (fun T ↦ T.erase r₀) heq),
      ← sum_add_distrib]
    exact sum_eq_zero hpair

private def prefixDiff {n : ℕ} (B : Finset (Fin n)) (t : ℕ) : ℤ :=
  (((Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ i ∉ B).card : ℕ) : ℤ) -
    (((Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ i ∈ B).card : ℕ) : ℤ)

private def isBallotSubset (n : ℕ) (B : Finset (Fin n)) : Prop :=
  ∀ t ∈ Finset.range (n + 1), 0 ≤ prefixDiff B t

private lemma card_fin_filter_lt {j k : ℕ} (hk : k ≤ j) :
    (Finset.univ.filter fun s : Fin j ↦ s.val < k).card = k := by
  have hflt :
      (Finset.univ.filter fun s : Fin j ↦ s.val < k) =
        (Finset.range k).attach.image
          fun r ↦ ⟨r.1, Nat.lt_of_lt_of_le (mem_range.mp r.2) hk⟩ := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
      mem_range, Fin.ext_iff]
    exact ⟨fun hs ↦ ⟨s.val, hs, rfl⟩, fun ⟨r, hr, hsr⟩ ↦ hsr ▸ hr⟩
  rw [hflt, card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Fin.ext_iff.mp h)),
    card_attach, card_range]

private lemma ballot_pair_complement_lt {n j : ℕ} (h2j : 2 * j ≤ n)
    (B : {β : Finset (Fin n) // β.card = j}) (hB : isBallotSubset n B.1) :
    ∃ (a b : Fin j ↪ Fin n) (hdisj : ∀ r s, a r ≠ b s),
      pairChooseSet a b hdisj ∅ = B ∧
      ∀ S : Finset (Fin j), S.Nonempty →
        (pairChooseSet a b hdisj S).1.sum Fin.val < B.1.sum Fin.val := by
  classical
  let bOrd := B.1.orderEmbOfFin B.2
  have hb_mem : ∀ r : Fin j, bOrd r ∈ B.1 := fun r ↦ Finset.orderEmbOfFin_mem B.1 B.2 r
  have hcompl_card : (Finset.univ \ B.1).card = n - j := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, B.2]
  have hj_le_compl : j ≤ n - j := by omega
  let complOrd := (Finset.univ \ B.1).orderEmbOfFin hcompl_card
  let a : Fin j ↪ Fin n := (Fin.castLEEmb hj_le_compl).trans complOrd.toEmbedding
  let b : Fin j ↪ Fin n := bOrd.toEmbedding
  have ha_notMem : ∀ r : Fin j, a r ∉ B.1 := fun r ↦
    (mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ B.1) hcompl_card
      (Fin.castLE hj_le_compl r))).2
  have hdisj : ∀ r s, a r ≠ b s := fun r s heq ↦ ha_notMem r (heq ▸ hb_mem s)
  have hlt : ∀ r : Fin j, (a r).val < (b r).val := by
    intro r; let t := (b r).val + 1; have ht_le : t ≤ n := (b r).isLt
    have hdiff := hB t (mem_range.mpr (Nat.lt_succ_of_le ht_le)); dsimp [prefixDiff] at hdiff
    have hsub_in :
        r.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ i ∈ B.1).card := by
      have himg :
          (Finset.univ.filter fun s : Fin j ↦ s.val < r.val + 1) ⊆
            Finset.univ.filter fun s : Fin j ↦
              b s ∈ Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ i ∈ B.1 := by
        intro s hs; rw [mem_filter] at hs ⊢
        refine ⟨mem_univ s, mem_filter.mpr ⟨mem_univ _, ?_, hb_mem s⟩⟩
        have hle : b s ≤ b r := by
          rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.lt_succ_iff.mp hs.2)) with h | h
          · rw [h]
          · exact (bOrd.strictMono h).le
        exact Nat.lt_succ_of_le (Fin.le_def.mp hle)
      calc
        r.val + 1 = (Finset.univ.filter fun s : Fin j ↦ s.val < r.val + 1).card :=
          (card_fin_filter_lt r.isLt).symm
        _ ≤ (Finset.univ.filter fun s : Fin j ↦
              b s ∈ Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ i ∈ B.1).card :=
            card_le_card himg
        _ ≤ (Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ i ∈ B.1).card :=
            card_le_card_of_injOn b (fun _ hs ↦ (mem_filter.mp hs).2)
              (fun _ _ _ _ h ↦ b.injective h)
    have hlt_out :
        r.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ i.val < (b r).val ∧ i ∉ B.1).card := by
      have heq :
          (Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ i ∉ B.1) =
            Finset.univ.filter fun i : Fin n ↦ i.val < (b r).val ∧ i ∉ B.1 := by
        ext i; simp only [mem_filter, mem_univ, true_and, t]
        refine ⟨fun ⟨hi1, hi2⟩ ↦ ⟨?_, hi2⟩, fun ⟨hi1, hi2⟩ ↦ ⟨Nat.lt_succ_of_lt hi1, hi2⟩⟩
        by_contra! hge; exact hi2 ((Fin.ext (by omega) : i = b r) ▸ hb_mem r)
      rw [← heq]; omega
    by_contra! hge
    have hsub_compl :
        (Finset.univ.filter fun i : Fin n ↦ i.val < (b r).val ∧ i ∉ B.1) ⊆
          (Finset.univ.filter fun s : Fin j ↦ s.val < r.val).image a := by
      intro i hi; obtain ⟨hi_lt, hi_not⟩ := (mem_filter.mp hi).2
      have hi_range : i ∈ Set.range complOrd := by
        rw [range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ i, hi_not⟩
      obtain ⟨k, rfl⟩ := hi_range
      have hkr : k.val < r.val := by
        by_contra! hle
        have hcomp : a r ≤ complOrd k := by
          rcases eq_or_lt_of_le (Fin.le_def.mpr hle : Fin.castLE hj_le_compl r ≤ k) with h | h
          · simp [a, h]
          · exact (complOrd.strictMono h).le
        exact not_lt_of_ge ((Fin.le_def.mpr hge : b r ≤ a r).trans hcomp) (Fin.lt_def.mpr hi_lt)
      refine mem_image.mpr ⟨⟨k.val, hkr.trans r.isLt⟩, mem_filter.mpr ⟨mem_univ _, hkr⟩, ?_⟩
      simp [a]
    have hle_r :
        (Finset.univ.filter fun i : Fin n ↦ i.val < (b r).val ∧ i ∉ B.1).card ≤ r.val :=
      (card_le_card hsub_compl).trans (card_image_le.trans (card_fin_filter_lt r.isLt.le).le)
    omega
  have hB_img : B.1 = (Finset.univ : Finset (Fin j)).image b := by
    ext x; simp only [mem_image, mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ hb_mem r⟩
    have hx_range : x ∈ Set.range bOrd := by rw [range_orderEmbOfFin]; exact hx
    obtain ⟨r, rfl⟩ := hx_range; exact ⟨r, rfl⟩
  refine ⟨a, b, hdisj, Subtype.ext ?_, fun S hS ↦ ?_⟩
  · rw [hB_img]; ext x; simp [pairChooseSet]
  · have hsum_S :
        (pairChooseSet a b hdisj S).1.sum Fin.val =
          ∑ r : Fin j, if r ∈ S then (a r).val else (b r).val := by
      rw [pairChooseSet, sum_image]
      · refine sum_congr rfl fun r _ ↦ ?_; split_ifs <;> rfl
      · intro r _ s _ hrs
        by_cases hr : r ∈ S <;> by_cases hs : s ∈ S <;> simp only [hr, hs, ↓reduceIte] at hrs
        · exact a.injective hrs
        · exact False.elim (hdisj r s hrs)
        · exact False.elim (hdisj s r hrs.symm)
        · exact b.injective hrs
    rw [hsum_S, hB_img, sum_image (fun _ _ _ _ h ↦ b.injective h)]
    obtain ⟨r₀, hr₀⟩ := hS
    refine sum_lt_sum (fun r _ ↦ ?_) ⟨r₀, mem_univ r₀, ?_⟩
    · by_cases hr : r ∈ S <;> simp [hr, (hlt r).le]
    · simp only [hr₀, ↓reduceIte]; exact hlt r₀

private def ballotReflect {n : ℕ} (B : Finset (Fin n)) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (i.val < t ∧ i ∉ B) ∨ (t ≤ i.val ∧ i ∈ B)

private lemma prefixDiff_zero {n : ℕ} (B : Finset (Fin n)) : prefixDiff B 0 = 0 := by
  simp [prefixDiff]

private lemma prefixDiff_succ {n : ℕ} (B : Finset (Fin n)) {t : ℕ} (ht : t < n) :
    prefixDiff B (t + 1) = prefixDiff B t + if (⟨t, ht⟩ : Fin n) ∈ B then (-1 : ℤ) else 1 := by
  classical
  have hsplit : ∀ (P : Fin n → Prop) [DecidablePred P],
      (Finset.univ.filter fun i : Fin n ↦ i.val < t + 1 ∧ P i).card =
        (Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ P i).card +
          if P ⟨t, ht⟩ then 1 else 0 := fun P _ ↦ by
    by_cases hmem : P ⟨t, ht⟩
    · simp only [hmem, ↓reduceIte]
      have hins :
          (Finset.univ.filter fun i : Fin n ↦ i.val < t + 1 ∧ P i) =
            insert ⟨t, ht⟩ (Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ P i) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
          · exact Or.inr ⟨hlt, h2⟩
          · exact Or.inl heq
        · rintro (heq | ⟨hlt, h2⟩)
          · subst heq; exact ⟨Nat.lt_succ_self _, hmem⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, h2⟩
      rw [hins, card_insert_of_notMem (by simp)]
    · simp only [hmem, ↓reduceIte, add_zero]; congr 1; ext i
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨hi1, hi2⟩ ↦ ⟨?_, hi2⟩, fun ⟨hi1, hi2⟩ ↦ ⟨Nat.lt_succ_of_lt hi1, hi2⟩⟩
      by_contra! hge; exact hmem ((Fin.ext (by dsimp only; omega) : i = ⟨t, ht⟩) ▸ hi2)
  dsimp [prefixDiff]; rw [hsplit (fun i ↦ i ∉ B), hsplit (fun i ↦ i ∈ B)]
  by_cases hmem : (⟨t, ht⟩ : Fin n) ∈ B <;> simp [hmem] <;> omega

private lemma prefixDiff_univ (n : ℕ) (B : Finset (Fin n)) :
    prefixDiff B n = (n : ℤ) - 2 * (B.card : ℤ) := by
  classical
  have h1 : (Finset.univ.filter fun i : Fin n ↦ i.val < n ∧ i ∉ B) = Finset.univ \ B := by
    ext i; simp
  have h2 : (Finset.univ.filter fun i : Fin n ↦ i.val < n ∧ i ∈ B) = B := by ext i; simp
  dsimp [prefixDiff]
  rw [h1, h2, card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]
  have hle : B.card ≤ n := by simpa using card_le_univ B
  omega

private lemma prefixDiff_ballotReflect_le {n : ℕ} (B : Finset (Fin n)) {t s : ℕ} (hs : s ≤ t) :
    prefixDiff (ballotReflect B t) s = -prefixDiff B s := by
  classical
  have h1 :
      (Finset.univ.filter fun i : Fin n ↦ i.val < s ∧ i ∉ ballotReflect B t) =
        Finset.univ.filter fun i : Fin n ↦ i.val < s ∧ i ∈ B := by
    ext i; simp only [mem_filter, mem_univ, true_and, ballotReflect]
    refine ⟨fun ⟨his, hnot⟩ ↦ ?_, fun ⟨his, hiB⟩ ↦ ⟨his, ?_⟩⟩
    · by_contra hiB; exact hnot (.inl ⟨lt_of_lt_of_le his hs, fun hi ↦ hiB ⟨his, hi⟩⟩)
    · rintro (⟨_, hnot⟩ | ⟨htle, _⟩)
      · exact hnot hiB
      · omega
  have h2 :
      (Finset.univ.filter fun i : Fin n ↦ i.val < s ∧ i ∈ ballotReflect B t) =
        Finset.univ.filter fun i : Fin n ↦ i.val < s ∧ i ∉ B := by
    ext i; simp only [mem_filter, mem_univ, true_and, ballotReflect]
    refine ⟨fun ⟨his, hmem⟩ ↦ ⟨his, ?_⟩, fun ⟨his, hnot⟩ ↦
      ⟨his, .inl ⟨lt_of_lt_of_le his hs, hnot⟩⟩⟩
    rcases hmem with ⟨_, hi⟩ | ⟨htle, _⟩
    · exact hi
    · omega
  dsimp [prefixDiff]; rw [h1, h2]; ring

private lemma card_ballotReflect_of_prefixDiff {n : ℕ} (B : Finset (Fin n)) (t : ℕ) :
    ((ballotReflect B t).card : ℤ) = (B.card : ℤ) + prefixDiff B t := by
  classical
  have hpart :
      ballotReflect B t =
        (Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ i ∉ B) ∪
          (Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i ∈ B) := by ext i; simp [ballotReflect]
  have hB_split :
      B = (Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ i ∈ B) ∪
        (Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i ∈ B) := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases hit : i.val < t <;> by_cases hiB : i ∈ B <;> simp [hit, hiB]; omega
  rw [hpart, card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 ↦ by
    have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega)]
  have hBc := congrArg Finset.card hB_split
  rw [card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 ↦ by
    have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega)] at hBc
  dsimp [prefixDiff]; omega

private lemma ballotReflect_ballotReflect {n : ℕ} (B : Finset (Fin n)) (t : ℕ) :
    ballotReflect (ballotReflect B t) t = B := by
  classical
  ext i; simp only [ballotReflect, mem_filter, mem_univ, true_and]
  by_cases hit : i.val < t <;> by_cases hiB : i ∈ B <;> simp [hit, hiB]; omega

private lemma exists_first_prefixDiff_neg {n : ℕ} {B : Finset (Fin n)}
    (hnot : ¬ isBallotSubset n B) :
    ∃ t ≤ n, prefixDiff B t = -1 ∧ ∀ s < t, 0 ≤ prefixDiff B s := by
  classical
  have hex : ∃ t ∈ Finset.range (n + 1), prefixDiff B t < 0 := by
    rw [isBallotSubset] at hnot; push Not at hnot; exact hnot
  have ht_mem := Nat.find_spec hex; set t := Nat.find hex
  change t ∈ Finset.range (n + 1) ∧ prefixDiff B t < 0 at ht_mem
  have ht_le : t ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ht_mem.1)
  have ht_pos : 0 < t := by
    by_contra! h0; have hneg := ht_mem.2
    rw [Nat.eq_zero_of_le_zero h0, prefixDiff_zero] at hneg; omega
  have hmin : ∀ s < t, 0 ≤ prefixDiff B s := fun s hs ↦ by
    by_contra! hlt; exact Nat.find_min hex hs ⟨mem_range.mpr (by omega), hlt⟩
  have hprev := hmin (t - 1) (Nat.sub_lt ht_pos Nat.zero_lt_one)
  have hstep := prefixDiff_succ B (by omega : t - 1 < n)
  rw [Nat.sub_add_cancel ht_pos] at hstep; refine ⟨t, ht_le, ?_, hmin⟩
  have hneg := ht_mem.2
  by_cases hmem : (⟨t - 1, by omega⟩ : Fin n) ∈ B <;>
    simp only [hmem, ↓reduceIte] at hstep <;> omega

private lemma exists_first_prefixDiff_pos {n : ℕ} {A : Finset (Fin n)} (hpos : 0 < prefixDiff A n) :
    ∃ t ≤ n, prefixDiff A t = 1 ∧ ∀ s < t, prefixDiff A s ≤ 0 := by
  classical
  have hex : ∃ t ∈ Finset.range (n + 1), 0 < prefixDiff A t :=
    ⟨n, mem_range.mpr (Nat.lt_succ_self n), hpos⟩
  have ht_mem := Nat.find_spec hex; set t := Nat.find hex
  change t ∈ Finset.range (n + 1) ∧ 0 < prefixDiff A t at ht_mem
  have ht_le : t ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ht_mem.1)
  have ht_pos : 0 < t := by
    by_contra! h0; have hgt := ht_mem.2
    rw [Nat.eq_zero_of_le_zero h0, prefixDiff_zero] at hgt; omega
  have hmin : ∀ s < t, prefixDiff A s ≤ 0 := fun s hs ↦ by
    by_contra! hgt; exact Nat.find_min hex hs ⟨mem_range.mpr (by omega), hgt⟩
  have hprev := hmin (t - 1) (Nat.sub_lt ht_pos Nat.zero_lt_one)
  have hstep := prefixDiff_succ A (by omega : t - 1 < n)
  rw [Nat.sub_add_cancel ht_pos] at hstep; refine ⟨t, ht_le, ?_, hmin⟩
  have hgt := ht_mem.2
  by_cases hmem : (⟨t - 1, by omega⟩ : Fin n) ∈ A <;>
    simp only [hmem, ↓reduceIte] at hstep <;> omega

private lemma choose_sub_choose_pos {n j : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ n) :
    0 < Nat.choose n j - Nat.choose n (j - 1) := by
  have hrec := Nat.choose_succ_right_eq n (j - 1)
  have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj; rw [hj1] at hrec
  have hpos : 0 < Nat.choose n (j - 1) := Nat.choose_pos (by omega)
  have hlt := Nat.lt_of_mul_lt_mul_right
    (hrec ▸ Nat.mul_lt_mul_of_pos_left (by omega : j < n - (j - 1)) hpos)
  omega

private lemma card_ballotSubsets {n j : ℕ}
    [DecidablePred fun β : Finset (Fin n) ↦ isBallotSubset n β]
    (hj : 1 ≤ j) (h2j : 2 * j ≤ n) :
    (Finset.univ.filter fun β : {β : Finset (Fin n) // β.card = j} ↦
      isBallotSubset n β.1).card = Nat.choose n j - Nat.choose n (j - 1) := by
  classical
  let sAll : Finset {β : Finset (Fin n) // β.card = j} := Finset.univ
  let sGood := sAll.filter fun β ↦ isBallotSubset n β.1
  let sBad := sAll.filter fun β ↦ ¬ isBallotSubset n β.1
  have hcard_sum : sGood.card + sBad.card = Nat.choose n j := by
    rw [← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
      show sGood ∪ sBad = sAll by ext β; simp [sAll, sGood, sBad, em]]; simp [sAll]
  have hbad_eq : sBad.card = Nat.choose n (j - 1) := by
    let fwd : sBad → {α : Finset (Fin n) // α.card = j - 1} := fun β ↦
      let hex := exists_first_prefixDiff_neg (mem_filter.mp β.2).2
      ⟨ballotReflect β.1.1 hex.choose, by
        have hcz := card_ballotReflect_of_prefixDiff β.1.1 hex.choose
        rw [hex.choose_spec.2.1, β.1.2] at hcz; omega⟩
    have hbij : Function.Bijective fwd := by
      constructor
      · intro β₁ β₂ hEq; dsimp [fwd] at hEq
        have ht₁ := (exists_first_prefixDiff_neg (mem_filter.mp β₁.2).2).choose_spec
        have ht₂ := (exists_first_prefixDiff_neg (mem_filter.mp β₂.2).2).choose_spec
        set t₁ := (exists_first_prefixDiff_neg (mem_filter.mp β₁.2).2).choose
        set t₂ := (exists_first_prefixDiff_neg (mem_filter.mp β₂.2).2).choose
        set A : Finset (Fin n) := ballotReflect β₁.1.1 t₁
        have hAeq : ballotReflect β₂.1.1 t₂ = A := (congrArg Subtype.val hEq).symm
        have hposA : 0 < prefixDiff A n := by
          rw [prefixDiff_univ]; have hc := card_ballotReflect_of_prefixDiff β₁.1.1 t₁
          rw [ht₁.2.1, β₁.1.2] at hc; change (A.card : ℤ) = (j : ℤ) + -1 at hc; omega
        have ht₁_first : prefixDiff A t₁ = 1 ∧ ∀ s < t₁, prefixDiff A s ≤ 0 :=
          ⟨by rw [prefixDiff_ballotReflect_le _ le_rfl, ht₁.2.1]; ring,
           fun s hs ↦ by rw [prefixDiff_ballotReflect_le _ hs.le]; have := ht₁.2.2 s hs; omega⟩
        have ht₂_first : prefixDiff A t₂ = 1 ∧ ∀ s < t₂, prefixDiff A s ≤ 0 :=
          ⟨by rw [← hAeq, prefixDiff_ballotReflect_le _ le_rfl, ht₂.2.1]; ring,
           fun s hs ↦ by
             rw [← hAeq, prefixDiff_ballotReflect_le _ hs.le]; have := ht₂.2.2 s hs; omega⟩
        have ht_eq : t₁ = t₂ := by
          by_contra! hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := ht₂_first.2 t₁ hlt; omega
          · have := ht₁_first.2 t₂ hgt; omega
        apply Subtype.ext; apply Subtype.ext
        have hval : ballotReflect β₁.1.1 t₁ = ballotReflect β₂.1.1 t₂ := congrArg Subtype.val hEq
        calc β₁.1.1 = ballotReflect (ballotReflect β₁.1.1 t₁) t₁ :=
              (ballotReflect_ballotReflect β₁.1.1 t₁).symm
          _ = ballotReflect (ballotReflect β₂.1.1 t₂) t₂ := by rw [hval, ht_eq]
          _ = β₂.1.1 := ballotReflect_ballotReflect β₂.1.1 t₂
      · intro α
        have hposA : 0 < prefixDiff α.1 n := by rw [prefixDiff_univ, α.2]; omega
        obtain ⟨t, ht_le, ht1, hmin⟩ := exists_first_prefixDiff_pos hposA
        set B := ballotReflect α.1 t
        have hBc : B.card = j := by
          have hcz := card_ballotReflect_of_prefixDiff α.1 t
          rw [ht1, α.2] at hcz; change (B.card : ℤ) = ((j - 1 : ℕ) : ℤ) + 1 at hcz; omega
        have hnotB : ¬ isBallotSubset n B := fun hball ↦ by
          have := hball t (mem_range.mpr (Nat.lt_succ_of_le ht_le))
          rw [prefixDiff_ballotReflect_le α.1 le_rfl, ht1] at this; omega
        refine ⟨⟨⟨B, hBc⟩, mem_filter.mpr ⟨mem_univ _, hnotB⟩⟩, ?_⟩
        dsimp [fwd]; have ht' := (exists_first_prefixDiff_neg hnotB).choose_spec
        set t' := (exists_first_prefixDiff_neg hnotB).choose
        have htB1 : prefixDiff B t = -1 ∧ ∀ s < t, 0 ≤ prefixDiff B s :=
          ⟨by rw [prefixDiff_ballotReflect_le α.1 le_rfl, ht1],
           fun s hs ↦ by rw [prefixDiff_ballotReflect_le α.1 hs.le]; have := hmin s hs; omega⟩
        have ht_eq : t' = t := by
          by_contra! hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := htB1.2 t' hlt; omega
          · have := ht'.2.2 t hgt; omega
        apply Subtype.ext; change ballotReflect B t' = α.1
        rw [ht_eq]; exact ballotReflect_ballotReflect α.1 t
    rw [← Fintype.card_coe sBad, Fintype.card_of_bijective hbij, card_subtype_card_eq]
  have hpos := choose_sub_choose_pos hj h2j
  have hgood_eq : sGood = Finset.univ.filter (fun β : {β : Finset (Fin n) // β.card = j} ↦
      isBallotSubset n β.1) := rfl
  rw [← hgood_eq]; change sGood.card + sBad.card = Nat.choose n j at hcard_sum
  change sBad.card = Nat.choose n (j - 1) at hbad_eq; omega

private lemma finrank_ker_subsetInclusionIncidenceMatrix_lower {F : Type*} [Field F]
    {n j : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ n) :
    Nat.choose n j - Nat.choose n (j - 1) ≤
      Module.finrank F (LinearMap.ker (subsetInclusionIncidenceMatrix n j F).mulVecLin) := by
  classical
  let sGood : Finset {β : Finset (Fin n) // β.card = j} :=
    Finset.univ.filter fun β ↦ isBallotSubset n β.1
  have hvec : ∀ β : sGood,
      ∃ (a b : Fin j ↪ Fin n) (hdisj : ∀ r s, a r ≠ b s),
        pairChooseSet a b hdisj ∅ = β.1 ∧
        ∀ S : Finset (Fin j), S.Nonempty →
          (pairChooseSet a b hdisj S).1.sum Fin.val < β.1.1.sum Fin.val := fun β ↦
    ballot_pair_complement_lt h2j β.1 (mem_filter.mp β.2).2
  let aOf (β : sGood) := (hvec β).choose
  let bOf (β : sGood) := (hvec β).choose_spec.choose
  let hdisjOf (β : sGood) := (hvec β).choose_spec.choose_spec.choose
  let vOf (β : sGood) : LinearMap.ker (subsetInclusionIncidenceMatrix n j F).mulVecLin :=
    ⟨pairSignedVec (F := F) (aOf β) (bOf β) (hdisjOf β),
      pairSignedVec_mem_ker (aOf β) (bOf β) (hdisjOf β)⟩
  have hspec_empty : ∀ β : sGood, pairChooseSet (aOf β) (bOf β) (hdisjOf β) ∅ = β.1 :=
    fun β ↦ (hvec β).choose_spec.choose_spec.choose_spec.1
  have hspec_lt : ∀ β : sGood, ∀ S : Finset (Fin j), S.Nonempty →
      (pairChooseSet (aOf β) (bOf β) (hdisjOf β) S).1.sum Fin.val < β.1.1.sum Fin.val :=
    fun β ↦ (hvec β).choose_spec.choose_spec.choose_spec.2
  have hli : LinearIndependent F vOf := by
    rw [Fintype.linearIndependent_iff]; intro c hc; by_contra! hne
    let supp := Finset.univ.filter fun β : sGood ↦ c β ≠ 0
    have hne_supp : supp.Nonempty := by
      obtain ⟨β, hβ⟩ := hne; exact ⟨β, mem_filter.mpr ⟨mem_univ _, hβ⟩⟩
    obtain ⟨βmax, hβmax_mem, hβmax_le⟩ :=
      Finset.exists_max_image supp (fun β : sGood ↦ β.1.1.sum Fin.val) hne_supp
    have hc_ne : c βmax ≠ 0 := (mem_filter.mp hβmax_mem).2
    have heval := congrArg (fun x : LinearMap.ker (subsetInclusionIncidenceMatrix n j F).mulVecLin ↦
      (x : {β : Finset (Fin n) // β.card = j} → F) βmax.1) hc
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
    have hdiag : (vOf βmax : {β : Finset (Fin n) // β.card = j} → F) βmax.1 = 1 := by
      change pairSignedVec (F := F) (aOf βmax) (bOf βmax) (hdisjOf βmax) βmax.1 = 1
      rw [← hspec_empty βmax, pairSignedVec_apply_pairChooseSet]; simp
    have hoff : ∀ β : sGood, β ≠ βmax →
        c β * (vOf β : {β : Finset (Fin n) // β.card = j} → F) βmax.1 = 0 := fun β hne_β ↦ by
      by_cases hcβ : c β = 0
      · simp [hcβ]
      · have hsum_le : β.1.1.sum Fin.val ≤ βmax.1.1.sum Fin.val :=
          hβmax_le β (mem_filter.mpr ⟨mem_univ _, hcβ⟩)
        have hv0 : (vOf β : {β : Finset (Fin n) // β.card = j} → F) βmax.1 = 0 := by
          change pairSignedVec (F := F) (aOf β) (bOf β) (hdisjOf β) βmax.1 = 0
          by_contra hvne
          obtain ⟨S, hS⟩ := pairSignedVec_support_subset (aOf β) (bOf β) (hdisjOf β) hvne
          rcases S.eq_empty_or_nonempty with rfl | hSne
          · rw [hspec_empty β] at hS; exact hne_β (Subtype.ext hS)
          · have hlt := hspec_lt β S hSne; rw [hS] at hlt; omega
        simp [hv0]
    rw [Finset.sum_eq_single βmax (fun β _ hne ↦ hoff β hne)
      (fun h ↦ False.elim (h (mem_univ βmax))), hdiag, mul_one] at heval
    exact hc_ne heval
  have hcard_good : Fintype.card sGood = Nat.choose n j - Nat.choose n (j - 1) := by
    rw [Fintype.card_coe]; exact card_ballotSubsets hj h2j
  exact hcard_good ▸ hli.fintype_card_le_finrank

private lemma rank_add_rank_le_rank_fromBlocks {F : Type*} [Field F]
    {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ F) (B : Matrix m₁ n₂ F) (D : Matrix m₂ n₂ F) :
    A.rank + D.rank ≤ (Matrix.fromBlocks A B 0 D).rank := by
  let M := Matrix.fromBlocks A B 0 D
  let π : LinearMap.range M.mulVecLin →ₗ[F] (m₂ → F) :=
    { toFun := fun v j ↦ v.1 (Sum.inr j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrange_π : LinearMap.range π = LinearMap.range D.mulVecLin := by
    ext w; simp only [LinearMap.mem_range, Subtype.exists, Matrix.mulVecLin_apply]
    refine ⟨?_, fun ⟨y, hy⟩ ↦ ⟨M.mulVec (Sum.elim 0 y), ⟨Sum.elim 0 y, rfl⟩,
      by ext j; simp [M, π, Matrix.fromBlocks_mulVec, ← hy]⟩⟩
    rintro ⟨_, ⟨z, rfl⟩, rfl⟩; refine ⟨fun k ↦ z (Sum.inr k), ?_⟩
    ext j; simp [M, π, Matrix.fromBlocks_mulVec]; rfl
  let ι : LinearMap.range A.mulVecLin →ₗ[F] LinearMap.ker π :=
    { toFun := fun w ↦
        ⟨⟨Sum.elim w.1 0, by
            obtain ⟨x, hx⟩ := w.2; refine ⟨Sum.elim x 0, ?_⟩
            ext (i | j) <;> simp [M, Matrix.fromBlocks_mulVec, ← hx]⟩,
          by rw [LinearMap.mem_ker]; ext j; simp [π]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (by ext (i | j) <;> simp))
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (by ext (i | j) <;> simp)) }
  have hinj : Function.Injective ι := fun w₁ w₂ hEq ↦ by
    have hval := congrArg (fun u : LinearMap.ker π ↦ u.1.1) hEq
    exact Subtype.ext (funext fun i ↦ congrFun hval (Sum.inl i))
  have hA_le : A.rank ≤ Module.finrank F (LinearMap.ker π) :=
    ((LinearEquiv.ofInjective ι hinj).finrank_eq).trans_le (Submodule.finrank_le _)
  have hD_eq : Module.finrank F (LinearMap.range π) = D.rank := by rw [hrange_π]; rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hD_eq] at hrn; dsimp [M] at hrn
  change D.rank + Module.finrank F (LinearMap.ker π) = (Matrix.fromBlocks A B 0 D).rank at hrn
  omega

private lemma rank_submatrix_equiv {F : Type*} [Field F]
    {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ F) (e₁ : m₂ ≃ m₁) (e₂ : n₂ ≃ n₁) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  apply le_antisymm (Matrix.rank_submatrix_le A e₁ e₂)
  have h : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by ext i j; simp
  calc A.rank = ((A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm).rank := by rw [h]
    _ ≤ (A.submatrix e₁ e₂).rank := Matrix.rank_submatrix_le _ e₁.symm e₂.symm

private def dropLast {m : ℕ} (S : Finset (Fin (m + 1))) : Finset (Fin m) :=
  S.preimage Fin.castSucc (Fin.castSucc_injective m).injOn

private def liftWithoutLast {m : ℕ} (S : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  S.map Fin.castSuccEmb

private def liftWithLast {m : ℕ} (S : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  insert (Fin.last m) (S.map Fin.castSuccEmb)

private lemma notMem_liftWithoutLast {m : ℕ} (S : Finset (Fin m)) :
    Fin.last m ∉ liftWithoutLast S := by simp [liftWithoutLast, Fin.castSucc_ne_last]

private lemma card_liftWithoutLast {m : ℕ} (S : Finset (Fin m)) :
    (liftWithoutLast S).card = S.card := card_map _

private lemma card_liftWithLast {m : ℕ} (S : Finset (Fin m)) :
    (liftWithLast S).card = S.card + 1 := by
  dsimp [liftWithLast]; rw [card_insert_of_notMem, card_map]; simp

private lemma dropLast_liftWithoutLast {m : ℕ} (S : Finset (Fin m)) :
    dropLast (liftWithoutLast S) = S := by ext i; simp [dropLast, liftWithoutLast]

private lemma dropLast_liftWithLast {m : ℕ} (S : Finset (Fin m)) :
    dropLast (liftWithLast S) = S := by
  ext i; simp [dropLast, liftWithLast, Fin.castSucc_ne_last]

private lemma liftWithoutLast_dropLast {m : ℕ} {S : Finset (Fin (m + 1))} (h : Fin.last m ∉ S) :
    liftWithoutLast (dropLast S) = S := by
  ext x; refine Fin.lastCases ?_ ?_ x <;> simp [dropLast, liftWithoutLast, h]

private lemma liftWithLast_dropLast {m : ℕ} {S : Finset (Fin (m + 1))} (h : Fin.last m ∈ S) :
    liftWithLast (dropLast S) = S := by
  ext x; refine Fin.lastCases ?_ ?_ x <;> simp [dropLast, liftWithLast, h, Fin.castSucc_ne_last]

private def subsetSplitEquiv (m : ℕ) (P : ℕ → Prop) :
    {S : Finset (Fin (m + 1)) // P S.card} ≃
      {S : Finset (Fin m) // P S.card} ⊕ {S : Finset (Fin m) // P (S.card + 1)} where
  toFun S :=
    if h : Fin.last m ∈ S.1 then
      Sum.inr ⟨dropLast S.1, by
        have hc := congrArg Finset.card (liftWithLast_dropLast h)
        rw [card_liftWithLast] at hc; rw [hc]; exact S.2⟩
    else
      Sum.inl ⟨dropLast S.1, by
        have hc := congrArg Finset.card (liftWithoutLast_dropLast h)
        rw [card_liftWithoutLast] at hc; rw [hc]; exact S.2⟩
  invFun
    | Sum.inl S => ⟨liftWithoutLast S.1, by rw [card_liftWithoutLast]; exact S.2⟩
    | Sum.inr S => ⟨liftWithLast S.1, by rw [card_liftWithLast]; exact S.2⟩
  left_inv S := by
    by_cases h : Fin.last m ∈ S.1
    · simp only [h, ↓reduceDIte]; exact Subtype.ext (liftWithLast_dropLast h)
    · simp only [h, ↓reduceDIte]; exact Subtype.ext (liftWithoutLast_dropLast h)
  right_inv
    | Sum.inl S => by simp [notMem_liftWithoutLast, dropLast_liftWithoutLast]
    | Sum.inr S => by
      have hmem : Fin.last m ∈ liftWithLast S.1 := mem_insert_self _ _
      simp [hmem, dropLast_liftWithLast]

private def subsetSplitLtEquiv (m j : ℕ) :
    {S : Finset (Fin (m + 1)) // S.card < j} ≃
      {S : Finset (Fin m) // S.card < j} ⊕ {S : Finset (Fin m) // S.card < j - 1} :=
  (subsetSplitEquiv m fun x ↦ x < j).trans
    (Equiv.refl _ |>.sumCongr
      (Equiv.subtypeEquivRight fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩))

private def subsetSplitEqEquiv (m j : ℕ) (hj : 1 ≤ j) :
    {S : Finset (Fin (m + 1)) // S.card = j} ≃
      {S : Finset (Fin m) // S.card = j} ⊕ {S : Finset (Fin m) // S.card = j - 1} :=
  (subsetSplitEquiv m fun x ↦ x = j).trans
    (Equiv.refl _ |>.sumCongr
      (Equiv.subtypeEquivRight fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩))

private lemma subsetInclusionIncidenceMatrix_succ_submatrix (F : Type*) [Zero F] [One F]
    (m j : ℕ) (hj : 1 ≤ j) :
    (subsetInclusionIncidenceMatrix (m + 1) j F).submatrix
        (subsetSplitLtEquiv m j).symm (subsetSplitEqEquiv m j hj).symm =
      Matrix.fromBlocks (subsetInclusionIncidenceMatrix m j F)
        (Matrix.of fun (α : {α : Finset (Fin m) // α.card < j})
          (β : {β : Finset (Fin m) // β.card = j - 1}) ↦ if α.1 ⊆ β.1 then (1 : F) else 0)
        0 (subsetInclusionIncidenceMatrix m (j - 1) F) := by
  ext (α | α) (β | β) <;>
    simp [subsetSplitLtEquiv, subsetSplitEqEquiv, subsetSplitEquiv,
      subsetInclusionIncidenceMatrix, liftWithoutLast, liftWithLast, subset_iff,
      Fin.castSucc_ne_last]

/-- Boundary full-column-rank theorem: over any field $F$ and for any $j \ge 1$, the
subset-inclusion incidence matrix $M_{2j - 1, j}$ has trivial kernel and therefore rank
$\binom{2j - 1}{j} = \binom{2j - 1}{j - 1}$. -/
theorem rank_subsetInclusionIncidenceMatrix_two_mul_sub_one {F : Type*} [Field F]
    {j : ℕ} (hj : 1 ≤ j) :
    (subsetInclusionIncidenceMatrix (2 * j - 1) j F).rank = Nat.choose (2 * j - 1) (j - 1) := by
  classical
  have hker : LinearMap.ker (subsetInclusionIncidenceMatrix (2 * j - 1) j F).mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    rw [Submodule.mem_bot]; ext β₀; rw [Pi.zero_apply]
    have hrow : ∀ α : {α : Finset (Fin (2 * j - 1)) // α.card < j},
        (∑ β : {β : Finset (Fin (2 * j - 1)) // β.card = j},
          if α.1 ⊆ β.1 then c β else 0) = 0 := fun α ↦ by
      have h0 := congrFun hc α
      rw [Pi.zero_apply, Matrix.mulVec_apply, dotProduct] at h0
      simpa [subsetInclusionIncidenceMatrix_apply] using h0
    let S : F := ∑ α ∈ β₀.1.powerset, (-1 : F) ^ α.card *
      ∑ β : {β : Finset (Fin (2 * j - 1)) // β.card = j}, if α ⊆ β.1 then c β else 0
    have hS_lhs : S = (-1 : F) ^ j * c β₀ := by
      dsimp [S]; rw [Finset.sum_eq_single β₀.1]
      · have hinner :
            (∑ β : {β : Finset (Fin (2 * j - 1)) // β.card = j},
              if β₀.1 ⊆ β.1 then c β else 0) = c β₀ := by
          rw [Finset.sum_eq_single β₀]
          · simp
          · intro β _ hne
            have hnot : ¬ β₀.1 ⊆ β.1 := fun hsub ↦ by
              apply hne; apply Subtype.ext; by_contra hneq_set
              have h1 := β₀.2; have h2 := β.2
              have hlt := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hneq_set⟩); omega
            simp [hnot]
          · intro h; exact False.elim (h (mem_univ β₀))
        rw [β₀.2, hinner]
      · intro α hα hne
        have hlt_card : α.card < β₀.1.card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hα, hne⟩)
        rw [hrow ⟨α, by omega⟩, mul_zero]
      · intro h; exact False.elim (h (mem_powerset.mpr Subset.rfl))
    have hS_rhs : S = 0 := by
      dsimp [S]; simp_rw [mul_sum]; rw [Finset.sum_comm]; refine sum_eq_zero fun β _ ↦ ?_
      have hflt :
          (∑ α ∈ β₀.1.powerset, (-1 : F) ^ α.card * (if α ⊆ β.1 then c β else 0)) =
            c β * ∑ α ∈ (β₀.1 ∩ β.1).powerset, (-1 : F) ^ α.card := by
        have hsub_eq : β₀.1.powerset.filter (fun α ↦ α ⊆ β.1) = (β₀.1 ∩ β.1).powerset := by
          ext α; simp [mem_powerset, subset_inter_iff]
        rw [mul_sum, ← hsub_eq, sum_filter]
        refine sum_congr rfl fun α _ ↦ ?_; by_cases hαβ : α ⊆ β.1 <;> simp [hαβ, mul_comm]
      rw [hflt]
      have hinter_ne : β₀.1 ∩ β.1 ≠ ∅ := fun hemp ↦ by
        have hcu := card_union_add_card_inter β₀.1 β.1
        rw [hemp, card_empty, add_zero, β₀.2, β.2] at hcu
        have hle : (β₀.1 ∪ β.1).card ≤ 2 * j - 1 := by simpa using card_le_univ (β₀.1 ∪ β.1)
        omega
      have hpow_sum : (∑ α ∈ (β₀.1 ∩ β.1).powerset, (-1 : F) ^ α.card) = 0 := by
        have hz := congrArg (Int.cast : ℤ → F)
          (Finset.sum_powerset_neg_one_pow_card (x := β₀.1 ∩ β.1))
        simpa [hinter_ne] using hz
      rw [hpow_sum, mul_zero]
    exact (mul_eq_zero.mp (hS_lhs.symm.trans hS_rhs)).resolve_left
      (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero))
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (subsetInclusionIncidenceMatrix (2 * j - 1) j F).mulVecLin
  rw [hker, finrank_bot, add_zero] at hrn
  change (subsetInclusionIncidenceMatrix (2 * j - 1) j F).rank =
    Module.finrank F ({β : Finset (Fin (2 * j - 1)) // β.card = j} → F) at hrn
  rw [hrn, Module.finrank_pi, card_subtype_card_eq, ← Nat.choose_symm (by omega : j ≤ 2 * j - 1)]
  congr 1; omega

private lemma rank_subsetInclusionIncidenceMatrix_lower {F : Type*} [Field F] :
    ∀ n j : ℕ, 1 ≤ j → 2 * j ≤ n →
      Nat.choose n (j - 1) ≤ (subsetInclusionIncidenceMatrix n j F).rank
  | 0, j, hj, h2j => by omega
  | m + 1, j, hj, h2j => by
    rcases eq_or_lt_of_le hj with rfl | hj2
    · rw [Nat.sub_self, Nat.choose_zero_right]
      let α₀ : {α : Finset (Fin (m + 1)) // α.card < 1} := ⟨∅, by simp⟩
      let β₀ : {β : Finset (Fin (m + 1)) // β.card = 1} := ⟨{⟨0, Nat.succ_pos m⟩}, card_singleton _⟩
      have hne : LinearMap.range (subsetInclusionIncidenceMatrix (m + 1) 1 F).mulVecLin ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]
        refine ⟨(subsetInclusionIncidenceMatrix (m + 1) 1 F).mulVecLin (Pi.single β₀ 1),
          ⟨Pi.single β₀ 1, rfl⟩, fun h0 ↦ ?_⟩
        have hval := congrFun h0 α₀
        simp [Matrix.mulVec_apply, subsetInclusionIncidenceMatrix_apply, α₀] at hval
      exact Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
    · have hA : Nat.choose m (j - 1) ≤ (subsetInclusionIncidenceMatrix m j F).rank := by
        by_cases hle : 2 * j ≤ m
        · exact rank_subsetInclusionIncidenceMatrix_lower m j hj hle
        · have hm_eq : m = 2 * j - 1 := by omega
          subst hm_eq; exact (rank_subsetInclusionIncidenceMatrix_two_mul_sub_one hj).ge
      have hD : Nat.choose m (j - 2) ≤ (subsetInclusionIncidenceMatrix m (j - 1) F).rank :=
        rank_subsetInclusionIncidenceMatrix_lower m (j - 1) (by omega) (by omega)
      have hsub := rank_submatrix_equiv (subsetInclusionIncidenceMatrix (m + 1) j F)
        (subsetSplitLtEquiv m j).symm (subsetSplitEqEquiv m j hj).symm
      rw [subsetInclusionIncidenceMatrix_succ_submatrix F m j hj] at hsub
      have hblocks := rank_add_rank_le_rank_fromBlocks (subsetInclusionIncidenceMatrix m j F)
        (Matrix.of fun (α : {α : Finset (Fin m) // α.card < j})
          (β : {β : Finset (Fin m) // β.card = j - 1}) ↦ if α.1 ⊆ β.1 then (1 : F) else 0)
        (subsetInclusionIncidenceMatrix m (j - 1) F)
      rw [hsub] at hblocks
      have hch : Nat.choose (m + 1) (j - 1) = Nat.choose m (j - 2) + Nat.choose m (j - 1) := by
        have hj1 : j - 2 + 1 = j - 1 := by omega
        rw [← hj1]; exact Nat.choose_succ_succ m (j - 2)
      omega

/-- **Subset-inclusion incidence matrix rank formula** (Gottlieb / Wilson): over any field $F$ and
for all $1 \le j \le \lfloor n / 2 \rfloor$, the subset-inclusion incidence matrix $M_{n, j}$
(rows indexed by subsets of cardinality $< j$, columns by subsets of cardinality $j$) has rank
$\binom{n}{j - 1}$. -/
theorem rank_subsetInclusionIncidenceMatrix {F : Type*} [Field F] {n j : ℕ}
    (hj : 1 ≤ j) (h2j : 2 * j ≤ n) :
    (subsetInclusionIncidenceMatrix n j F).rank = Nat.choose n (j - 1) := by
  apply le_antisymm _ (rank_subsetInclusionIncidenceMatrix_lower n j hj h2j)
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (subsetInclusionIncidenceMatrix n j F).mulVecLin
  have hker := finrank_ker_subsetInclusionIncidenceMatrix_lower (F := F) hj h2j
  have hdom : Module.finrank F ({β : Finset (Fin n) // β.card = j} → F) = Nat.choose n j := by
    rw [Module.finrank_pi, card_subtype_card_eq]
  change (subsetInclusionIncidenceMatrix n j F).rank +
    Module.finrank F (LinearMap.ker (subsetInclusionIncidenceMatrix n j F).mulVecLin) =
    Module.finrank F ({β : Finset (Fin n) // β.card = j} → F) at hrn
  have hpos := choose_sub_choose_pos hj h2j; omega

/-- Kernel dimension of the subset-inclusion incidence matrix $M_{n, j}$ over any field $F$: for
all $1 \le j \le \lfloor n / 2 \rfloor$,
$$\dim_F \ker(M_{n, j}) = \binom{n}{j} - \binom{n}{j - 1}.$$ -/
theorem finrank_ker_subsetInclusionIncidenceMatrix {F : Type*} [Field F] {n j : ℕ}
    (hj : 1 ≤ j) (h2j : 2 * j ≤ n) :
    Module.finrank F (LinearMap.ker (subsetInclusionIncidenceMatrix n j F).mulVecLin) =
      Nat.choose n j - Nat.choose n (j - 1) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (subsetInclusionIncidenceMatrix n j F).mulVecLin
  have hrk := rank_subsetInclusionIncidenceMatrix (F := F) hj h2j
  have hdom : Module.finrank F ({β : Finset (Fin n) // β.card = j} → F) = Nat.choose n j := by
    rw [Module.finrank_pi, card_subtype_card_eq]
  change (subsetInclusionIncidenceMatrix n j F).rank +
    Module.finrank F (LinearMap.ker (subsetInclusionIncidenceMatrix n j F).mulVecLin) =
    Module.finrank F ({β : Finset (Fin n) // β.card = j} → F) at hrn
  omega

end Matrix

end
