module

public import PaperLib.Combinatorics.BlockDesign.StrongDifferenceFamily
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Difference Matrices and Strong Difference Family Composition

This module develops difference matrices (`Matrix.IsDiffMatrix`) and additive difference matrices
(`Matrix.IsAdditiveDiffMatrix`) over finite additive commutative groups, the canonical zero-sum
tuple difference matrix (`Matrix.zeroSumTuplesDM`) of index $|H|^{k - 2}$ for $k \ge 3$, and the
composition (`Multiset.sdfComposeDM`) of a strong difference family in $G$ with a difference
matrix over $H$ to form a strong difference family in $G \times H$.

## Main declarations

- `Matrix.IsDiffMatrix`, `Matrix.IsDiffMatrix.card_cols`, `Matrix.IsDiffMatrix.submatrix_row`,
  `Matrix.IsDiffMatrix.submatrix_col`, `Matrix.not_isDiffMatrix_zero`,
  `Matrix.IsAdditiveDiffMatrix`: difference matrices, row/column reindexing invariance,
  column-count identity, negative witness, and additive difference matrices.
- `Matrix.zeroSumTuplesDM`, `Matrix.isDiffMatrix_zeroSumTuplesDM`,
  `Matrix.isAdditiveDiffMatrix_zeroSumTuplesDM`: zero-sum $k$-tuple difference matrices over any
  finite additive commutative group $H$ for $3 \le k$.
- `Multiset.sdfComposeBlock`, `Multiset.sdfComposeDM`, `Multiset.card_sdfComposeBlock`,
  `Multiset.card_sdfComposeDM`, `Multiset.sdfComposeBlock_bind_diffMultiset`,
  `Multiset.isStrongDiffFamily_sdfComposeDM`, `Multiset.isAdditiveSDF_sdfComposeDM`,
  `Multiset.isAdditiveSDF_sdfComposeDM_zmodFive_zmodTwo`: composition of strong difference
  families with difference matrices and preservation of additivity.
-/

public section

namespace Matrix

open scoped Finset

section DifferenceMatrix

variable {H k C : Type*}

/-- An `(H, k, μ)`-*difference matrix* (`Matrix.IsDiffMatrix`) over a finite additive commutative
group `H` is a `k × C` matrix `M` with entries in `H` such that for every pair of distinct rows
`i ≠ j`, the multiset of row differences `M i c - M j c` (`c ∈ C`) equals `μ` copies of `H`. -/
def IsDiffMatrix [AddCommGroup H] [Fintype H] [Fintype C] (M : Matrix k C H) (μ : ℕ) : Prop :=
  ∀ i j : k, i ≠ j →
    (Finset.univ.val.map fun c : C ↦ M i c - M j c) = μ • (Finset.univ : Finset H).val

/-- Propositional equality unfolding `Matrix.IsDiffMatrix`. -/
lemma isDiffMatrix_def [AddCommGroup H] [Fintype H] [Fintype C] (M : Matrix k C H) (μ : ℕ) :
    IsDiffMatrix M μ =
      (∀ i j : k, i ≠ j →
        (Finset.univ.val.map fun c : C ↦ M i c - M j c) =
          μ • (Finset.univ : Finset H).val) := by rfl

/-- Characterization of `Matrix.IsDiffMatrix`. -/
lemma isDiffMatrix_iff [AddCommGroup H] [Fintype H] [Fintype C]
    {M : Matrix k C H} {μ : ℕ} :
    IsDiffMatrix M μ ↔
      ∀ i j : k, i ≠ j →
        (Finset.univ.val.map fun c : C ↦ M i c - M j c) =
          μ • (Finset.univ : Finset H).val := by rfl

/-- Every `(H, k, μ)`-difference matrix with at least two rows has `Fintype.card C = μ * |H|`. -/
theorem IsDiffMatrix.card_cols [AddCommGroup H] [Fintype H] [Fintype C] [Nontrivial k]
    {M : Matrix k C H} {μ : ℕ} (hM : IsDiffMatrix M μ) :
    Fintype.card C = μ * Fintype.card H := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne k
  have hcard := congrArg Multiset.card (hM i j hij)
  simpa using hcard

/-- Reindexing rows of a difference matrix along an equivalence preserves
`Matrix.IsDiffMatrix`. -/
theorem IsDiffMatrix.submatrix_row [AddCommGroup H] [Fintype H] [Fintype C]
    {k' : Type*} (e : k' ≃ k) {M : Matrix k C H} {μ : ℕ} (hM : IsDiffMatrix M μ) :
    IsDiffMatrix (M.submatrix e id) μ :=
  fun i j hij ↦ hM (e i) (e j) (fun h ↦ hij (e.injective h))

/-- Reindexing columns of a difference matrix along an equivalence preserves
`Matrix.IsDiffMatrix`. -/
theorem IsDiffMatrix.submatrix_col [AddCommGroup H] [Fintype H] [Fintype C]
    {C' : Type*} [Fintype C'] (e : C' ≃ C) {M : Matrix k C H} {μ : ℕ} (hM : IsDiffMatrix M μ) :
    IsDiffMatrix (M.submatrix id e) μ := by
  classical
  intro i j hij
  have huniv : (Finset.univ : Finset C').val.map e = (Finset.univ : Finset C).val := by
    rw [← Finset.image_val_of_injOn e.injective.injOn,
      Finset.image_univ_of_surjective e.surjective]
  have hcomp : (fun c : C' ↦ M i (e c) - M j (e c)) = (fun c : C ↦ M i c - M j c) ∘ e := rfl
  change (Finset.univ.val.map fun c : C' ↦ M i (e c) - M j (e c)) = _
  rw [hcomp, ← Multiset.map_map, huniv]
  exact hM i j hij

/-- Negative witness: the `3 × 2` zero matrix over `ZMod 2` is not a `(ZMod 2, 3, 1)`-difference
matrix (the difference of rows `0` and `1` misses `1 : ZMod 2`). -/
theorem not_isDiffMatrix_zero :
    ¬ (0 : Matrix (Fin 3) (Fin 2) (ZMod 2)).IsDiffMatrix 1 := by
  intro hM
  rw [isDiffMatrix_iff] at hM
  have h01 := hM 0 1 (by decide)
  have hcnt := congrArg (Multiset.count (1 : ZMod 2)) h01
  revert hcnt
  decide

/-- An `(H, k, μ)`-difference matrix `M` is *additive* (`Matrix.IsAdditiveDiffMatrix`) if every
column `c : C` has zero sum `∑ i : k, M i c = 0`. -/
def IsAdditiveDiffMatrix [AddCommGroup H] [Fintype H] [Fintype C] [Fintype k]
    (M : Matrix k C H) (μ : ℕ) : Prop :=
  IsDiffMatrix M μ ∧ ∀ c : C, ∑ i : k, M i c = 0

/-- Propositional equality unfolding `Matrix.IsAdditiveDiffMatrix`. -/
lemma isAdditiveDiffMatrix_def [AddCommGroup H] [Fintype H] [Fintype C] [Fintype k]
    (M : Matrix k C H) (μ : ℕ) :
    IsAdditiveDiffMatrix M μ = (IsDiffMatrix M μ ∧ ∀ c : C, ∑ i : k, M i c = 0) := by rfl

/-- Characterization of `Matrix.IsAdditiveDiffMatrix`. -/
lemma isAdditiveDiffMatrix_iff [AddCommGroup H] [Fintype H] [Fintype C] [Fintype k]
    {M : Matrix k C H} {μ : ℕ} :
    IsAdditiveDiffMatrix M μ ↔ IsDiffMatrix M μ ∧ ∀ c : C, ∑ i : k, M i c = 0 := by rfl

/-- Every additive difference matrix is a difference matrix. -/
lemma IsAdditiveDiffMatrix.isDiffMatrix [AddCommGroup H] [Fintype H] [Fintype C] [Fintype k]
    {M : Matrix k C H} {μ : ℕ} (hM : IsAdditiveDiffMatrix M μ) : IsDiffMatrix M μ := hM.1

/-- Every column of an additive difference matrix sums to `0`. -/
lemma IsAdditiveDiffMatrix.col_sum_eq_zero [AddCommGroup H] [Fintype H] [Fintype C] [Fintype k]
    {M : Matrix k C H} {μ : ℕ} (hM : IsAdditiveDiffMatrix M μ) (c : C) :
    ∑ i : k, M i c = 0 := hM.2 c

variable (H) in
/-- Canonical zero-sum tuple difference matrix `zeroSumTuplesDM H k` indexed by `Fin k` and
`{v : Fin k → H // ∑ i, v i = 0}`, with `(i, v)`-entry equal to `v.1 i`. -/
def zeroSumTuplesDM [AddCommGroup H] (k : ℕ) :
    Matrix (Fin k) {v : Fin k → H // ∑ i, v i = 0} H :=
  fun i v ↦ v.1 i

variable (H) in
/-- Propositional equality unfolding `Matrix.zeroSumTuplesDM`. -/
lemma zeroSumTuplesDM_def [AddCommGroup H] (k : ℕ) :
    zeroSumTuplesDM H k = (fun i (v : {v : Fin k → H // ∑ i, v i = 0}) ↦ v.1 i) := by rfl

/-- Entry evaluation of `Matrix.zeroSumTuplesDM`. -/
@[simp, grind =]
lemma zeroSumTuplesDM_apply [AddCommGroup H] (k : ℕ)
    (i : Fin k) (v : {v : Fin k → H // ∑ i, v i = 0}) :
    zeroSumTuplesDM H k i v = v.1 i := by rfl

/-- For `3 ≤ k`, `Matrix.zeroSumTuplesDM H k` is an `(H, k, |H| ^ (k - 2))`-difference matrix. -/
theorem isDiffMatrix_zeroSumTuplesDM [AddCommGroup H] [Fintype H] [DecidableEq H]
    {k : ℕ} (hk : 3 ≤ k) :
    (zeroSumTuplesDM H k).IsDiffMatrix ((Fintype.card H) ^ (k - 2)) := by
  intro i j hij
  let U : Finset (Fin k) := Finset.univ
  have hrem_pos : 0 < #(U \ {i, j}) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hij]
    omega
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp hrem_pos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hm₀
  rcases hm₀ with ⟨_, hm₀i, hm₀j⟩
  let T : Finset (Fin k) := (U.erase i).erase m₀
  have hjT : j ∈ T := Finset.mem_erase.mpr
    ⟨Ne.symm hm₀j, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩⟩
  have hTcard : #T = k - 2 := by
    have hm₀_erase : m₀ ∈ U.erase i := Finset.mem_erase.mpr ⟨hm₀i, Finset.mem_univ m₀⟩
    rw [Finset.card_erase_of_mem hm₀_erase, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hU_eq : U = insert i (insert m₀ T) := by
    ext r
    simp only [U, T, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
    tauto
  have hi_notMem : i ∉ insert m₀ T := by simp [T, Ne.symm hm₀i]
  have hm₀_notMem : m₀ ∉ T := Finset.notMem_erase m₀ (U.erase i)
  have hsum_split : ∀ f : Fin k → H,
      ∑ r : Fin k, f r = f i + f m₀ + ∑ t : T, f t.1 := by
    intro f
    change ∑ r ∈ U, f r = _
    rw [hU_eq, Finset.sum_insert hi_notMem, Finset.sum_insert hm₀_notMem, ← Finset.sum_coe_sort T]
    abel
  let C := {v : Fin k → H // ∑ r, v r = 0}
  have memT_of_ne (r : Fin k) (hri : r ≠ i) (hrm : r ≠ m₀) : r ∈ T :=
    Finset.mem_erase.mpr ⟨hrm, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩⟩
  let mkVec : H → (T → H) → Fin k → H := fun h w r ↦
    if hri : r = i then w ⟨j, hjT⟩ + h
    else if hrm : r = m₀ then -(w ⟨j, hjT⟩ + h + ∑ t : T, w t)
    else w ⟨r, memT_of_ne r hri hrm⟩
  have hmkVec_sum : ∀ h w, ∑ r : Fin k, mkVec h w r = 0 := by
    intro h w
    rw [hsum_split (mkVec h w)]
    have h1 : mkVec h w i = w ⟨j, hjT⟩ + h := by simp [mkVec]
    have h2 : mkVec h w m₀ = -(w ⟨j, hjT⟩ + h + ∑ t : T, w t) := by simp [mkVec, hm₀i]
    have h3 : ∑ t : T, mkVec h w t.1 = ∑ t : T, w t := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hti : t.1 ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp t.2).2).1
      have htm : t.1 ≠ m₀ := (Finset.mem_erase.mp t.2).1
      simp [mkVec, hti, htm]
    rw [h1, h2, h3]
    abel
  let e : C ≃ H × (T → H) :=
    { toFun := fun v ↦ (v.1 i - v.1 j, fun t : T ↦ v.1 t.1)
      invFun := fun p ↦ ⟨mkVec p.1 p.2, hmkVec_sum p.1 p.2⟩
      left_inv := fun v ↦ by
        ext r
        dsimp only
        by_cases hri : r = i
        · subst hri
          simp [mkVec]
        · by_cases hrm : r = m₀
          · rw [hrm]
            simp only [mkVec, hm₀i, ↓reduceDIte]
            have hvsum := v.2
            rw [hsum_split v.1] at hvsum
            calc
              -(v.1 j + (v.1 i - v.1 j) + ∑ t : T, v.1 t.1)
                  = -(v.1 i + ∑ t : T, v.1 t.1) := by abel
              _ = -(v.1 i + ∑ t : T, v.1 t.1) + (v.1 i + v.1 m₀ + ∑ t : T, v.1 t.1) := by
                  rw [hvsum, add_zero]
              _ = v.1 m₀ := by abel
          · simp [mkVec, hri, hrm]
      right_inv := fun ⟨h, w⟩ ↦ Prod.ext
        (by
          have hi_val : mkVec h w i = w ⟨j, hjT⟩ + h := by simp [mkVec]
          have hj_val : mkVec h w j = w ⟨j, hjT⟩ := by
            simp [mkVec, Ne.symm hij, Ne.symm hm₀j]
          dsimp only
          rw [hi_val, hj_val, add_sub_cancel_left])
        (funext fun ⟨t, ht⟩ ↦ by
          have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have htm : t ≠ m₀ := (Finset.mem_erase.mp ht).1
          simp [mkVec, hti, htm]) }
  have huniv_map : (Finset.univ : Finset C).val.map e =
      (Finset.univ : Finset H).val ×ˢ (Finset.univ : Finset (T → H)).val := by
    rw [← Finset.image_val_of_injOn e.injective.injOn,
      Finset.image_univ_of_surjective e.surjective, ← Finset.univ_product_univ,
      Finset.product_val]
  have hcomp : (fun c : C ↦ zeroSumTuplesDM H k i c - zeroSumTuplesDM H k j c) =
      Prod.fst ∘ e := by
    ext c
    simp [e]
  rw [hcomp, ← Multiset.map_map, huniv_map]
  have hfst : ∀ (s : Multiset H) (t : Multiset (T → H)),
      (s ×ˢ t).map Prod.fst = t.card • s := by
    intro s t
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have hrep : t.card • ({a} : Multiset H) = Multiset.replicate t.card a := by
        induction t.card with
        | zero => simp
        | succ n ihn =>
          simp [succ_nsmul, ihn, Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]
      rw [Multiset.cons_product, Multiset.map_add, ih, Multiset.map_map]
      simp only [Function.comp_apply, Multiset.map_const']
      rw [← Multiset.singleton_add a s, smul_add, hrep]
  rw [hfst, Finset.card_val, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hTcard]

/-- For `3 ≤ k`, `Matrix.zeroSumTuplesDM H k` is an additive `(H, k, |H| ^ (k - 2))`-difference
matrix. -/
theorem isAdditiveDiffMatrix_zeroSumTuplesDM [AddCommGroup H] [Fintype H] [DecidableEq H]
    {k : ℕ} (hk : 3 ≤ k) :
    (zeroSumTuplesDM H k).IsAdditiveDiffMatrix ((Fintype.card H) ^ (k - 2)) :=
  ⟨isDiffMatrix_zeroSumTuplesDM hk, fun v ↦ v.2⟩

end DifferenceMatrix

end Matrix

namespace Multiset

section SDFComposeDM

variable {G H : Type*}

private lemma nsmul_product {α β : Type*} (n : ℕ) (s : Multiset α) (t : Multiset β) :
    (n • s) ×ˢ t = n • (s ×ˢ t) := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_nsmul, ih]

private lemma product_nsmul {α β : Type*} (n : ℕ) (s : Multiset α) (t : Multiset β) :
    s ×ˢ (n • t) = n • (s ×ˢ t) := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_nsmul, ih]

private lemma bind_nsmul_right {α β : Type*} (s : Multiset α) (n : ℕ) (f : α → Multiset β) :
    (s.bind fun a ↦ n • f a) = n • s.bind f := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_nsmul, ih]

private lemma singleton_sprod {α β : Type*} (a : α) (t : Multiset β) :
    ({a} : Multiset α) ×ˢ t = t.map (Prod.mk a) := by
  simp [SProd.sprod, product]

/-- Block expansion of a multiset `B : Multiset G` of size `Fintype.card ι` along a matrix
`M : Matrix ι C H`: enumerating `B` by `b : ι → G` produces the `Fintype.card C` blocks
`{(b i, M i c) | i : ι}` in `G × H` (returning `0` if `B.card ≠ Fintype.card ι`). -/
noncomputable def sdfComposeBlock
    {ι C : Type*} [Fintype ι] [Fintype C] (M : Matrix ι C H) (B : Multiset G) :
    Multiset (Multiset (G × H)) :=
  if h : B.card = Fintype.card ι then
    let e : ι ≃ Fin B.toList.length :=
      (Fintype.equivFin ι).trans (finCongr (by simpa using h.symm))
    (Finset.univ : Finset C).val.map fun c : C ↦
      (Finset.univ : Finset ι).val.map fun i : ι ↦ (B.toList.get (e i), M i c)
  else 0

/-- Propositional equality unfolding `Multiset.sdfComposeBlock`. -/
lemma sdfComposeBlock_def
    {ι C : Type*} [Fintype ι] [Fintype C] (M : Matrix ι C H) (B : Multiset G) :
    sdfComposeBlock M B =
      if h : B.card = Fintype.card ι then
        let e : ι ≃ Fin B.toList.length :=
          (Fintype.equivFin ι).trans (finCongr (by simpa using h.symm))
        (Finset.univ : Finset C).val.map fun c : C ↦
          (Finset.univ : Finset ι).val.map fun i : ι ↦ (B.toList.get (e i), M i c)
      else 0 := by rfl

private lemma exists_sdfComposeBlock_eq
    {ι C : Type*} [Fintype ι] [Fintype C] (M : Matrix ι C H) {B : Multiset G}
    (hcard : B.card = Fintype.card ι) :
    ∃ b : ι → G, (Finset.univ : Finset ι).val.map b = B ∧
      sdfComposeBlock M B = (Finset.univ : Finset C).val.map fun c : C ↦
        (Finset.univ : Finset ι).val.map fun i : ι ↦ (b i, M i c) := by
  classical
  let e : ι ≃ Fin B.toList.length :=
    (Fintype.equivFin ι).trans (finCongr (by simpa using hcard.symm))
  refine ⟨fun i ↦ B.toList.get (e i), ?_, ?_⟩
  · have hmap : (Finset.univ : Finset ι).val.map e =
        (Finset.univ : Finset (Fin B.toList.length)).val := by
      rw [← Finset.image_val_of_injOn e.injective.injOn,
        Finset.image_univ_of_surjective e.surjective]
    have hcomp : (fun i : ι ↦ B.toList.get (e i)) = B.toList.get ∘ e := rfl
    rw [hcomp, ← map_map, hmap, Fin.univ_val_map, List.ofFn_get, coe_toList]
  · rw [sdfComposeBlock_def]
    simp [hcard, e]

/-- When `B.card = Fintype.card ι`, `sdfComposeBlock M B` consists of `Fintype.card C` blocks. -/
theorem card_sdfComposeBlock
    {ι C : Type*} [Fintype ι] [Fintype C] (M : Matrix ι C H) {B : Multiset G}
    (hcard : B.card = Fintype.card ι) :
    (sdfComposeBlock M B).card = Fintype.card C := by
  obtain ⟨_, _, hB⟩ := exists_sdfComposeBlock_eq M hcard
  rw [hB]
  simp

/-- Composition `S ∘ M` of a strong difference family `S` in `G` with a difference matrix
`M : Matrix ι C H` over `H`, yielding a multiset of multisets in `G × H`. -/
noncomputable def sdfComposeDM
    {ι C : Type*} [Fintype ι] [Fintype C] (S : Multiset (Multiset G))
    (M : Matrix ι C H) : Multiset (Multiset (G × H)) :=
  S.bind (sdfComposeBlock M)

/-- Propositional equality unfolding `Multiset.sdfComposeDM`. -/
lemma sdfComposeDM_def
    {ι C : Type*} [Fintype ι] [Fintype C] (S : Multiset (Multiset G))
    (M : Matrix ι C H) :
    sdfComposeDM S M = S.bind (sdfComposeBlock M) := by rfl

/-- When every block `B ∈ S` has cardinality `Fintype.card ι`, `sdfComposeDM S M` has cardinality
`S.card * Fintype.card C`. -/
theorem card_sdfComposeDM
    {ι C : Type*} [Fintype ι] [Fintype C] {S : Multiset (Multiset G)}
    (M : Matrix ι C H) (hS : ∀ B ∈ S, B.card = Fintype.card ι) :
    (sdfComposeDM S M).card = S.card * Fintype.card C := by
  rw [sdfComposeDM_def, card_bind]
  have hmap : S.map (card ∘ sdfComposeBlock M) = S.map (fun _ ↦ Fintype.card C) :=
    map_congr rfl fun B hB ↦ card_sdfComposeBlock M (hS B hB)
  rw [hmap, map_const', sum_replicate, smul_eq_mul]

private lemma sdfComposeTupleBlock_bind_diffMultiset [AddCommGroup G] [AddCommGroup H]
    [Fintype H] {ι C : Type*} [Fintype ι] [Fintype C] (b : ι → G) {M : Matrix ι C H} {μ : ℕ}
    (hM : M.IsDiffMatrix μ) :
    ((Finset.univ : Finset C).val.map fun c : C ↦
      (Finset.univ : Finset ι).val.map fun i : ι ↦ (b i, M i c)).bind diffMultiset =
        μ • (((Finset.univ : Finset ι).val.map b).diffMultiset ×ˢ
          (Finset.univ : Finset H).val) := by
  classical
  set UC : Multiset C := (Finset.univ : Finset C).val
  set Uι : Multiset ι := (Finset.univ : Finset ι).val
  set Oι : Multiset (ι × ι) := (Finset.univ : Finset ι).offDiag.val
  set UH : Multiset H := (Finset.univ : Finset H).val
  rw [bind_map]
  have hstep1 : (UC.bind fun c : C ↦ (Uι.map fun i : ι ↦ (b i, M i c)).diffMultiset) =
      UC.bind fun c : C ↦ Oι.map fun p : ι × ι ↦ (b p.1 - b p.2, M p.1 c - M p.2 c) := by
    refine bind_congr fun c _ ↦ ?_
    rw [diffMultiset_map_univ]
    rfl
  rw [hstep1, bind_map_comm]
  have hstep2 : (Oι.bind fun p : ι × ι ↦ UC.map fun c : C ↦
        (b p.1 - b p.2, M p.1 c - M p.2 c)) =
      Oι.bind fun p : ι × ι ↦ μ • (({b p.1 - b p.2} : Multiset G) ×ˢ UH) := by
    refine bind_congr fun p hp ↦ ?_
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hprod_eq : (UC.map fun c : C ↦ (b p.1 - b p.2, M p.1 c - M p.2 c)) =
        ({b p.1 - b p.2} : Multiset G) ×ˢ (UC.map fun c : C ↦ M p.1 c - M p.2 c) := by
      rw [singleton_sprod, map_map]
      rfl
    rw [hprod_eq, hM p.1 p.2 hpne, product_nsmul]
  rw [hstep2, bind_nsmul_right, diffMultiset_map_univ]
  congr 1
  have hmap_sprod : ∀ (s : Multiset (ι × ι)) (f : ι × ι → G),
      (s.bind fun p ↦ ({f p} : Multiset G) ×ˢ UH) = (s.map f) ×ˢ UH := by
    intro s f
    induction s using Multiset.induction_on with
    | empty => simp
    | cons p s ih => rw [cons_bind, ih, map_cons, ← singleton_add, add_product, singleton_sprod]
  exact hmap_sprod Oι (fun p ↦ b p.1 - b p.2)

/-- The bind of `diffMultiset` over `sdfComposeBlock M B` is independent of the choice of tuple
enumeration of `B` and equals `μ • (B.diffMultiset ×ˢ univ.val)`. -/
theorem sdfComposeBlock_bind_diffMultiset [AddCommGroup G] [AddCommGroup H] [Fintype H]
    {ι C : Type*} [Fintype ι] [Fintype C] {M : Matrix ι C H} {μ : ℕ} (hM : M.IsDiffMatrix μ)
    {B : Multiset G} (hcard : B.card = Fintype.card ι) :
    (sdfComposeBlock M B).bind diffMultiset =
      μ • (B.diffMultiset ×ˢ (Finset.univ : Finset H).val) := by
  obtain ⟨b, hb, hB⟩ := exists_sdfComposeBlock_eq M hcard
  rw [hB, sdfComposeTupleBlock_bind_diffMultiset b hM, hb]

/-- Every block in `sdfComposeBlock M B` has cardinality `Fintype.card ι` when
`B.card = Fintype.card ι`. -/
lemma card_mem_sdfComposeBlock
    {ι C : Type*} [Fintype ι] [Fintype C] (M : Matrix ι C H)
    {B : Multiset G} (hcard : B.card = Fintype.card ι)
    {D : Multiset (G × H)} (hD : D ∈ sdfComposeBlock M B) :
    D.card = Fintype.card ι := by
  obtain ⟨b, _, hB⟩ := exists_sdfComposeBlock_eq M hcard
  rw [hB, mem_map] at hD
  rcases hD with ⟨c, _, rfl⟩
  simp

/-- Every block in `sdfComposeBlock M B` sums to `(B.sum, 0)` when `B.card = Fintype.card ι` and
every column of `M` sums to `0`. -/
lemma sum_mem_sdfComposeBlock [AddCommGroup G] [AddCommGroup H]
    {ι C : Type*} [Fintype ι] [Fintype C] (M : Matrix ι C H)
    (hcol : ∀ c : C, ∑ i : ι, M i c = 0) {B : Multiset G} (hcard : B.card = Fintype.card ι)
    {D : Multiset (G × H)} (hD : D ∈ sdfComposeBlock M B) :
    D.sum = (B.sum, 0) := by
  obtain ⟨b, hb, hB⟩ := exists_sdfComposeBlock_eq M hcard
  rw [hB, mem_map] at hD
  rcases hD with ⟨c, _, rfl⟩
  have hfst : (((Finset.univ : Finset ι).val.map fun i : ι ↦ (b i, M i c)).map Prod.fst).sum =
      B.sum := by
    rw [map_map]
    exact congrArg Multiset.sum hb
  have hsnd : (((Finset.univ : Finset ι).val.map fun i : ι ↦ (b i, M i c)).map Prod.snd).sum =
      0 := by
    rw [map_map]
    exact hcol c
  ext
  · simpa [Prod.fst_sum] using hfst
  · simpa [Prod.snd_sum] using hsnd

/-- Composing a `(G, Fintype.card ι, l)`-strong difference family `S` with an `(H, ι, μ)`
difference matrix `M` (`0 < μ`) produces a `(G × H, Fintype.card ι, l * μ)`-strong difference
family. -/
theorem isStrongDiffFamily_sdfComposeDM [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] {ι C : Type*} [Fintype ι] [Fintype C]
    {S : Multiset (Multiset G)} {l : ℕ} (hS : S.IsStrongDiffFamily (Fintype.card ι) l)
    {M : Matrix ι C H} {μ : ℕ} (hM : M.IsDiffMatrix μ) (hμ : 0 < μ) :
    (sdfComposeDM S M).IsStrongDiffFamily (Fintype.card ι) (l * μ) := by
  rw [isStrongDiffFamily_iff]
  refine ⟨Nat.mul_pos hS.pos hμ, fun D hD ↦ ?_, ?_⟩
  · rw [sdfComposeDM_def, mem_bind] at hD
    rcases hD with ⟨B, hBS, hDB⟩
    exact card_mem_sdfComposeBlock M (hS.card_mem hBS) hDB
  · rw [sdfComposeDM_def, bind_assoc]
    have hcongr : (S.bind fun B ↦ (sdfComposeBlock M B).bind diffMultiset) =
        S.bind fun B ↦ μ • (B.diffMultiset ×ˢ (Finset.univ : Finset H).val) :=
      bind_congr fun B hBS ↦ sdfComposeBlock_bind_diffMultiset hM (hS.card_mem hBS)
    have hprod_bind : ∀ T : Multiset (Multiset G),
        (T.bind fun B ↦ B.diffMultiset ×ˢ (Finset.univ : Finset H).val) =
          (T.bind diffMultiset) ×ˢ (Finset.univ : Finset H).val := by
      intro T
      induction T using Multiset.induction_on with
      | empty => simp
      | cons B T ih => simp [cons_bind, add_product, ih]
    rw [hcongr, bind_nsmul_right, hprod_bind S, hS.bind_diffMultiset_eq, nsmul_product,
      ← mul_smul, Nat.mul_comm μ l, ← Finset.univ_product_univ, Finset.product_val]

/-- Composing an additive `(G, Fintype.card ι, l)`-strong difference family `S` with an additive
`(H, ι, μ)`-difference matrix `M` (`0 < μ`) produces an additive `(G × H, Fintype.card ι, l * μ)`
strong difference family. -/
theorem isAdditiveSDF_sdfComposeDM [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] {ι C : Type*} [Fintype ι] [Fintype C]
    {S : Multiset (Multiset G)} {l : ℕ} (hS : S.IsAdditiveSDF (Fintype.card ι) l)
    {M : Matrix ι C H} {μ : ℕ} (hM : M.IsAdditiveDiffMatrix μ) (hμ : 0 < μ) :
    (sdfComposeDM S M).IsAdditiveSDF (Fintype.card ι) (l * μ) := by
  rw [isAdditiveSDF_iff]
  refine ⟨isStrongDiffFamily_sdfComposeDM hS.isStrongDiffFamily hM.isDiffMatrix hμ, fun D hD ↦ ?_⟩
  rw [sdfComposeDM_def, mem_bind] at hD
  rcases hD with ⟨B, hBS, hDB⟩
  rw [sum_mem_sdfComposeBlock M hM.col_sum_eq_zero (hS.isStrongDiffFamily.card_mem hBS) hDB,
    hS.sum_eq_zero hBS]
  rfl

/-- Concrete composition witness: composing `zmodFiveSDF` with `Matrix.zeroSumTuplesDM (ZMod 2) 5`
produces an additive `(ZMod 5 × ZMod 2, 5, 32)`-strong difference family. -/
theorem isAdditiveSDF_sdfComposeDM_zmodFive_zmodTwo :
    IsAdditiveSDF (sdfComposeDM zmodFiveSDF (Matrix.zeroSumTuplesDM (ZMod 2) 5)) 5 32 := by
  have hM := Matrix.isAdditiveDiffMatrix_zeroSumTuplesDM (H := ZMod 2) (k := 5) (by decide)
  rw [ZMod.card 2] at hM
  simpa using isAdditiveSDF_sdfComposeDM isAdditiveSDF_zmodFiveSDF hM (by decide)

end SDFComposeDM

end Multiset
