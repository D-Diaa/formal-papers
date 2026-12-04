/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.TensorMethod.CombTensorNetwork.Basic

/-!
# Sparse-Support and PML Boundary-Layer QTT Rank Bounds

Theory of quantized tensor-train (QTT) representations for sparsely supported grid vectors and
two-sided perfectly matched layer (PML) boundary-layer profiles on `Fin (2 ^ L)` inside
`namespace PaperLib.CombTensorNetwork`.

## Main declarations

* `PaperLib.CombTensorNetwork.qttBasis`, `PaperLib.CombTensorNetwork.qttBasis_def`,
  `PaperLib.CombTensorNetwork.evalQtt1D_qttBasis`: rank-1 length-`L` QTT representation of a
  scaled standard basis vector `c • e_{i₀}` on `Fin (2 ^ L)`.
* `PaperLib.CombTensorNetwork.qttOfFinsetRank`, `PaperLib.CombTensorNetwork.qttOfFinset`,
  `PaperLib.CombTensorNetwork.evalQtt1D_qttOfFinset`: explicit length-`L` QTT construction for a
  vector supported in a finite set `S : Finset (Fin (2 ^ L))` with bond ranks bounded by
  `max S.card 1`.
* `PaperLib.CombTensorNetwork.exists_qtt_of_support_subset`: any vector supported in `S` admits a
  length-`L` QTT decomposition with endpoint bond ranks `1` and all bond ranks at most
  `max S.card 1`.
* `PaperLib.CombTensorNetwork.exists_qtt_of_pml_support`: two-sided PML boundary-layer QTT rank
  bound `≤ max (2 * Npml) 1` for vectors supported in `[0, Npml) ∪ [2 ^ L - Npml, 2 ^ L)`.

## References

* Wolfgang Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in
  Computational Mathematics, Vol. 42, Springer, Heidelberg, 2012,
  `doi:10.1007/978-3-642-28027-6`.
* Boris N. Khoromskij, *$O(d\log N)$-Quantics Approximation of $N$-$d$ Tensors in
  High-Dimensional Numerical Modeling*, Constructive Approximation (2011),
  `doi:10.1007/s00365-011-9131-1`.
* I. V. Oseledets, *Tensor-Train Decomposition*, SIAM J. Sci. Comput. (2011),
  `doi:10.1137/090752286`.
* Vladimir A. Kazeev and Boris N. Khoromskij, *Low-Rank Explicit QTT Representation of the
  Laplace Operator and Its Inverse*, SIAM J. Matrix Anal. Appl. (2012),
  `doi:10.1137/100820479`.
-/

public section

namespace PaperLib.CombTensorNetwork

open TensorTrain

/-! ### Basis QTTs, sparse-support construction, and PML rank bounds -/

section SparseSupport

/-- A rank-1 length-`L` QTT representing the scaled unit vector `c • e_{i₀}` on `Fin (2 ^ L)`. -/
@[expose] def qttBasis (L : ℕ) {R : Type*} [Semiring R] (i₀ : Fin (2 ^ L)) (c : R) :
    TTDecomposition L (fun _ ↦ 2) (fun _ ↦ 1) R :=
  TTDecomposition.ofOuterProd fun ℓ s ↦
    let ind : R := if s = binaryIndexEquiv L i₀ ℓ then 1 else 0
    if ℓ.1 = 0 then c * ind else ind

/-- Definitional expansion of `PaperLib.CombTensorNetwork.qttBasis`. -/
theorem qttBasis_def (L : ℕ) {R : Type*} [Semiring R] (i₀ : Fin (2 ^ L)) (c : R) :
    qttBasis L i₀ c = TTDecomposition.ofOuterProd fun ℓ s ↦
      let ind : R := if s = binaryIndexEquiv L i₀ ℓ then 1 else 0
      if ℓ.1 = 0 then c * ind else ind := rfl

/-- Exact evaluation of `qttBasis L i₀ c` (`L > 0`): returns `c` at `i₀` and `0` elsewhere. -/
@[simp, grind =]
theorem evalQtt1D_qttBasis {L : ℕ} (hL : 0 < L) {R : Type*} [CommSemiring R]
    (i₀ : Fin (2 ^ L)) (c : R) (i : Fin (2 ^ L)) :
    evalQtt1D (qttBasis L i₀ c) i = if i = i₀ then c else 0 := by
  rw [evalQtt1D_def, qttBasis_def, TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply]
  have hsplit : ∏ ℓ : Fin L,
      (if ℓ.1 = 0 then
        c * (if binaryIndexEquiv L i ℓ = binaryIndexEquiv L i₀ ℓ then (1 : R) else 0)
      else (if binaryIndexEquiv L i ℓ = binaryIndexEquiv L i₀ ℓ then 1 else 0)) =
      c * ∏ ℓ : Fin L, (if binaryIndexEquiv L i ℓ = binaryIndexEquiv L i₀ ℓ then 1 else 0) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hL⟩)]
    simp only [↓reduceIte, mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hL⟩ : Fin L))]
    congr 1
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have hne : ℓ.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hℓ).1 (Fin.ext h)
    simp [hne]
  rw [hsplit]
  by_cases hi : i = i₀
  · subst hi; simp
  · have hne : ∃ ℓ : Fin L, binaryIndexEquiv L i ℓ ≠ binaryIndexEquiv L i₀ ℓ := by
      by_contra hall
      push Not at hall
      exact hi ((binaryIndexEquiv L).injective (funext hall))
    obtain ⟨ℓ, hℓ⟩ := hne
    have hprod0 : ∏ x : Fin L, (if binaryIndexEquiv L i x = binaryIndexEquiv L i₀ x
        then (1 : R) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ℓ) (ite_eq_right hℓ)
    rw [hprod0, mul_zero, ite_eq_right hi]

/-- Bond-rank profile for `qttOfFinset`: `1` at endpoints `0` and `L`, and `max S.card 1` at
every interior bond `0 < k < L`. -/
@[expose] def qttOfFinsetRank (L : ℕ) (S : Finset (Fin (2 ^ L))) (k : Fin (L + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = L then 1 else max S.card 1

@[simp, grind =]
theorem qttOfFinsetRank_zero (L : ℕ) (S : Finset (Fin (2 ^ L))) :
    qttOfFinsetRank L S 0 = 1 := by simp [qttOfFinsetRank]

@[simp, grind =]
theorem qttOfFinsetRank_last (L : ℕ) (S : Finset (Fin (2 ^ L))) :
    qttOfFinsetRank L S (Fin.last L) = 1 := by simp [qttOfFinsetRank]

/-- Every bond rank in `qttOfFinsetRank L S` is bounded above by `max S.card 1`. -/
theorem qttOfFinsetRank_le (L : ℕ) (S : Finset (Fin (2 ^ L))) (k : Fin (L + 1)) :
    qttOfFinsetRank L S k ≤ max S.card 1 := by
  simp only [qttOfFinsetRank]
  split_ifs <;> simp

/-- Left boundary bond rank of `qttOfFinsetRank` is nonzero. -/
@[expose] instance instNeZeroQttOfFinsetRankZero (L : ℕ) (S : Finset (Fin (2 ^ L))) :
    NeZero (qttOfFinsetRank L S 0) := ⟨by simp⟩

/-- Right boundary bond rank of `qttOfFinsetRank` is nonzero. -/
@[expose] instance instNeZeroQttOfFinsetRankLast (L : ℕ) (S : Finset (Fin (2 ^ L))) :
    NeZero (qttOfFinsetRank L S (Fin.last L)) := ⟨by simp⟩

/-- Explicit length-`L` (`L > 0`) QTT decomposition for a vector `v : Fin (2 ^ L) → R` supported
in a finite set `S : Finset (Fin (2 ^ L))`, with bond-rank profile `qttOfFinsetRank L S` (`1` at
endpoints and `max S.card 1` at interior bonds), built by indexing parallel branches over
`S.toList`. -/
@[expose] noncomputable def qttOfFinset {L : ℕ} (hL : 0 < L) {R : Type*} [Semiring R]
    (S : Finset (Fin (2 ^ L))) (v : Fin (2 ^ L) → R) :
    TTDecomposition L (fun _ ↦ 2) (qttOfFinsetRank L S) R where
  cores p α s β :=
    if p.1 = 0 then
      if p.1 + 1 = L then
        ∑ i₀ ∈ S, if s = binaryIndexEquiv L i₀ ⟨0, hL⟩ then v i₀ else 0
      else
        if hβ : β.1 < S.toList.length then
          let i₀ := S.toList[β.1]
          if s = binaryIndexEquiv L i₀ p then v i₀ else 0
        else 0
    else if p.1 + 1 = L then
      if hα : α.1 < S.toList.length then
        let i₀ := S.toList[α.1]
        if s = binaryIndexEquiv L i₀ p then 1 else 0
      else 0
    else
      if hα : α.1 < S.toList.length then
        if α.1 = β.1 then
          let i₀ := S.toList[α.1]
          if s = binaryIndexEquiv L i₀ p then 1 else 0
        else 0
      else 0

private lemma qttOfFinsetRank_interior {L : ℕ} {S : Finset (Fin (2 ^ L))} (hS : S ≠ ∅)
    {k : ℕ} (hk0 : k ≠ 0) (hkL : k < L) :
    qttOfFinsetRank L S ⟨k, by omega⟩ = S.card := by
  have hcard : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
  simp [qttOfFinsetRank, hk0, Nat.ne_of_lt hkL, hcard]

private lemma qttOfFinset_prefixMat {L : ℕ} (hL : 0 < L) {R : Type*} [Semiring R]
    {S : Finset (Fin (2 ^ L))} (hS : S ≠ ∅) (v : Fin (2 ^ L) → R) (i : Fin (2 ^ L))
    (k : ℕ) (hk1 : 1 ≤ k) (hk_lt : k < L)
    (β : Fin (qttOfFinsetRank L S ⟨k, Nat.lt_succ_of_le hk_lt.le⟩)) :
    (qttOfFinset hL S v).prefixMat k hk_lt.le (binaryIndexEquiv L i) ⟨0, by simp⟩ β =
      if hβ : β.1 < S.toList.length then
        let i₀ := S.toList[β.1]
        if ∀ ℓ : Fin L, ℓ.1 < k → binaryIndexEquiv L i ℓ = binaryIndexEquiv L i₀ ℓ
        then v i₀ else 0
      else 0 := by
  induction k with
  | zero => exact absurd hk1 (by decide)
  | succ k ih =>
    rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    simp_rw [TTDecomposition.slice_apply]
    by_cases hk0 : k = 0
    · subst hk0
      have hsub1 : (Finset.univ : Finset (Fin (qttOfFinsetRank L S ⟨0, by omega⟩))) =
          {⟨0, by simp⟩} := by
        ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
        have h0 : qttOfFinsetRank L S ⟨0, by omega⟩ = 1 := by simp [qttOfFinsetRank]
        have := α.2; omega
      rw [hsub1, Finset.sum_singleton, TTDecomposition.prefixMat_zero, Matrix.one_apply,
        ite_eq_left rfl, one_mul]
      have hneL : (0 : ℕ) + 1 ≠ L := by omega
      simp only [qttOfFinset, ↓reduceIte, hneL]
      by_cases hβ : β.1 < S.toList.length
      · simp only [hβ, ↓reduceDIte]
        have hiff : (binaryIndexEquiv L i ⟨0, hL⟩ = binaryIndexEquiv L S.toList[β.1] ⟨0, hL⟩) ↔
            ∀ ℓ : Fin L, ℓ.1 < 1 → binaryIndexEquiv L i ℓ = binaryIndexEquiv L S.toList[β.1] ℓ :=
          ⟨fun h ℓ hℓ ↦ by
            have : ℓ = ⟨0, hL⟩ := Fin.ext (by dsimp; omega)
            subst this; exact h,
           fun h ↦ h ⟨0, hL⟩ Nat.zero_lt_one⟩
        exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
      · simp only [hβ, ↓reduceDIte]
    · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_lt' : k < L := Nat.lt_of_succ_lt hk_lt
      have hkcard : qttOfFinsetRank L S ⟨k, Nat.lt_succ_of_le hk_lt'.le⟩ = S.card :=
        qttOfFinsetRank_interior hS hk0 hk_lt'
      have hβlt : β.1 < S.card := by
        have h1 : qttOfFinsetRank L S ⟨k + 1, Nat.lt_succ_of_le hk_lt.le⟩ = S.card :=
          qttOfFinsetRank_interior hS (Nat.succ_ne_zero k) hk_lt
        have := β.2; omega
      have hβlen : β.1 < S.toList.length := by rw [Finset.length_toList]; exact hβlt
      have hβ_bound : β.1 < qttOfFinsetRank L S ⟨k, Nat.lt_succ_of_le hk_lt'.le⟩ := by
        rw [hkcard]; exact hβlt
      have hcore_entry : ∀ α : Fin (qttOfFinsetRank L S ⟨k, Nat.lt_succ_of_le hk_lt'.le⟩),
          (qttOfFinset hL S v).cores ⟨k, hk_lt'⟩ α (binaryIndexEquiv L i ⟨k, hk_lt'⟩) β =
            if α.1 = β.1 then
              if hα : α.1 < S.toList.length then
                if binaryIndexEquiv L i ⟨k, hk_lt'⟩ = binaryIndexEquiv L S.toList[α.1] ⟨k, hk_lt'⟩
                then 1 else 0
              else 0
            else 0 := fun α ↦ by
        have hneL : k + 1 ≠ L := Nat.ne_of_lt hk_lt
        simp only [qttOfFinset, hk0, hneL, ↓reduceIte]
        split_ifs with hα heq hbit <;> simp_all
      simp_rw [hcore_entry]
      rw [Finset.sum_eq_single ⟨β.1, hβ_bound⟩]
      · simp only [↓reduceIte, hβlen, ↓reduceDIte]
        rw [ih hkpos hk_lt' ⟨β.1, hβ_bound⟩]
        simp only [hβlen, ↓reduceDIte]
        have hiff : ((∀ ℓ : Fin L, ℓ.1 < k →
              binaryIndexEquiv L i ℓ = binaryIndexEquiv L S.toList[β.1] ℓ) ∧
            binaryIndexEquiv L i ⟨k, hk_lt'⟩ = binaryIndexEquiv L S.toList[β.1] ⟨k, hk_lt'⟩) ↔
            ∀ ℓ : Fin L, ℓ.1 < k + 1 →
              binaryIndexEquiv L i ℓ = binaryIndexEquiv L S.toList[β.1] ℓ := by
          constructor
          · rintro ⟨hp, hb⟩ ℓ hℓ
            by_cases hlk : ℓ.1 < k
            · exact hp ℓ hlk
            · have : ℓ = ⟨k, hk_lt'⟩ := Fin.ext (by dsimp; omega)
              subst this; exact hb
          · intro h
            exact ⟨fun ℓ hℓ ↦ h ℓ (Nat.lt_succ_of_lt hℓ), h ⟨k, hk_lt'⟩ (Nat.lt_succ_self k)⟩
        by_cases h1 : ∀ ℓ : Fin L, ℓ.1 < k →
            binaryIndexEquiv L i ℓ = binaryIndexEquiv L S.toList[β.1] ℓ
        · rw [ite_eq_left h1]
          by_cases h2 : binaryIndexEquiv L i ⟨k, hk_lt'⟩ =
              binaryIndexEquiv L S.toList[β.1] ⟨k, hk_lt'⟩
          · rw [ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩), mul_one]
          · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 (hiff.mpr h).2), mul_zero]
        · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h ↦ h1 (hiff.mpr h).1)]
      · intro α _ hα
        have hne' : α.1 ≠ β.1 := fun h ↦ hα (Fin.ext h)
        simp [hne']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Exact evaluation of `qttOfFinset`: for any `v : Fin (2 ^ L) → R` (`L > 0`) vanishing outside
`S : Finset (Fin (2 ^ L))`, `evalQtt1D (qttOfFinset hL S v) i = v i` at every index `i`. -/
theorem evalQtt1D_qttOfFinset {L : ℕ} (hL : 0 < L) {R : Type*} [Semiring R]
    (S : Finset (Fin (2 ^ L))) (v : Fin (2 ^ L) → R)
    (hv : ∀ i : Fin (2 ^ L), i ∉ S → v i = 0) (i : Fin (2 ^ L)) :
    evalQtt1D (qttOfFinset hL S v) i = v i := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, (Nat.sub_add_cancel hL).symm⟩
  rw [evalQtt1D_def, TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, Matrix.mul_apply]
  simp_rw [TTDecomposition.slice_apply]
  cases m with
  | zero =>
    have hsub1 : (Finset.univ : Finset (Fin (qttOfFinsetRank 1 S ⟨0, by omega⟩))) =
        {⟨0, by simp⟩} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      have h0 : qttOfFinsetRank 1 S ⟨0, by omega⟩ = 1 := by simp [qttOfFinsetRank]
      have := α.2; omega
    rw [hsub1, Finset.sum_singleton, TTDecomposition.prefixMat_zero, Matrix.one_apply,
      ite_eq_left rfl, one_mul]
    simp only [qttOfFinset, ↓reduceIte]
    by_cases hiS : i ∈ S
    · rw [Finset.sum_eq_single i]
      · simp
      · intro i₀ _ hi₀
        rw [ite_eq_right]
        intro heq
        exact hi₀ ((binaryIndexEquiv 1).injective (funext fun ℓ ↦ by
          have : ℓ = ⟨0, hL⟩ := Fin.ext (by omega)
          subst this; exact heq.symm))
      · intro hmem; exact False.elim (hmem hiS)
    · rw [hv i hiS]
      refine Finset.sum_eq_zero fun i₀ hi₀ ↦ ?_
      refine ite_eq_right fun heq ↦ ?_
      have heqi : i = i₀ := (binaryIndexEquiv 1).injective (funext fun ℓ ↦ by
        have : ℓ = ⟨0, hL⟩ := Fin.ext (by omega)
        subst this; exact heq)
      subst heqi; exact hiS hi₀
  | succ m =>
    by_cases hS : S = ∅
    · subst hS
      rw [hv i (Finset.notMem_empty i)]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hcore0 : (qttOfFinset hL ∅ v).cores ⟨m + 1, Nat.lt_succ_self _⟩ α
          (binaryIndexEquiv (m + 2) i ⟨m + 1, Nat.lt_succ_self _⟩)
          ⟨0, by simp [qttOfFinsetRank]⟩ = 0 := by
        simp [qttOfFinset]
      rw [hcore0, mul_zero]
    · have hcard : qttOfFinsetRank (m + 2) S ⟨m + 1, by omega⟩ = S.toList.length := by
        rw [qttOfFinsetRank_interior hS (Nat.succ_ne_zero m) (Nat.lt_succ_self _),
          Finset.length_toList]
      have hsum_step : ∑ α : Fin (qttOfFinsetRank (m + 2) S ⟨m + 1, by omega⟩),
            (qttOfFinset hL S v).prefixMat (m + 1) (Nat.le_succ _)
                (binaryIndexEquiv (m + 2) i) ⟨0, by simp⟩ α *
              (qttOfFinset hL S v).cores ⟨m + 1, Nat.lt_succ_self _⟩ α
                (binaryIndexEquiv (m + 2) i ⟨m + 1, Nat.lt_succ_self _⟩)
                ⟨0, by simp [qttOfFinsetRank]⟩ =
          ∑ α : Fin S.toList.length, if S.toList[α.1] = i then v S.toList[α.1] else 0 := by
        refine Fintype.sum_equiv (finCongr hcard) _ _ fun α ↦ ?_
        have hα_len : α.1 < S.toList.length := by rw [← hcard]; exact α.2
        have hp_val := qttOfFinset_prefixMat hL hS v i (m + 1) (Nat.succ_pos m)
          (Nat.lt_succ_self _) α
        have hcore_val : (qttOfFinset hL S v).cores ⟨m + 1, Nat.lt_succ_self _⟩ α
              (binaryIndexEquiv (m + 2) i ⟨m + 1, Nat.lt_succ_self _⟩)
              ⟨0, by simp [qttOfFinsetRank]⟩ =
            if binaryIndexEquiv (m + 2) i ⟨m + 1, Nat.lt_succ_self _⟩ =
                binaryIndexEquiv (m + 2) S.toList[α.1] ⟨m + 1, Nat.lt_succ_self _⟩
            then 1 else 0 := by
          simp only [qttOfFinset, Nat.succ_ne_zero, ↓reduceIte, hα_len, ↓reduceDIte]
        rw [hp_val, hcore_val, dite_eq_left_of_eq_true (eq_true hα_len)]
        have hiff : ((∀ ℓ : Fin (m + 2), ℓ.1 < m + 1 →
              binaryIndexEquiv (m + 2) i ℓ = binaryIndexEquiv (m + 2) S.toList[α.1] ℓ) ∧
            binaryIndexEquiv (m + 2) i ⟨m + 1, Nat.lt_succ_self _⟩ =
              binaryIndexEquiv (m + 2) S.toList[α.1] ⟨m + 1, Nat.lt_succ_self _⟩) ↔
            S.toList[α.1] = i := by
          constructor
          · rintro ⟨hp, hl⟩
            symm; apply (binaryIndexEquiv (m + 2)).injective; ext ℓ
            by_cases hlt : ℓ.1 < m + 1
            · exact congr_arg Fin.val (hp ℓ hlt)
            · have hℓ := ℓ.2
              have : ℓ = ⟨m + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
              subst this; exact congr_arg Fin.val hl
          · intro heq; subst heq; exact ⟨fun _ _ ↦ rfl, rfl⟩
        change (if ∀ ℓ : Fin (m + 2), ℓ.1 < m + 1 →
              binaryIndexEquiv (m + 2) i ℓ = binaryIndexEquiv (m + 2) S.toList[α.1] ℓ
            then v S.toList[α.1] else 0) *
          (if binaryIndexEquiv (m + 2) i ⟨m + 1, Nat.lt_succ_self _⟩ =
              binaryIndexEquiv (m + 2) S.toList[α.1] ⟨m + 1, Nat.lt_succ_self _⟩
            then 1 else 0) =
          if S.toList[α.1] = i then v S.toList[α.1] else 0
        by_cases h1 : ∀ ℓ : Fin (m + 2), ℓ.1 < m + 1 →
            binaryIndexEquiv (m + 2) i ℓ = binaryIndexEquiv (m + 2) S.toList[α.1] ℓ
        · rw [ite_eq_left h1]
          by_cases h2 : binaryIndexEquiv (m + 2) i ⟨m + 1, Nat.lt_succ_self _⟩ =
              binaryIndexEquiv (m + 2) S.toList[α.1] ⟨m + 1, Nat.lt_succ_self _⟩
          · rw [ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩), mul_one]
          · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 (hiff.mpr h).2), mul_zero]
        · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h ↦ h1 (hiff.mpr h).1)]
      have hlist_sum : (∑ α : Fin S.toList.length,
            if S.toList[α.1] = i then v S.toList[α.1] else 0) =
          ∑ x ∈ S, if x = i then v x else 0 := by
        let f : Fin (2 ^ (m + 2)) → R := fun x ↦ if x = i then v x else 0
        have hmap : (S.toList.map f).sum = ∑ x ∈ S, f x := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [← hmap, ← Fin.sum_univ_getElem (S.toList.map f)]
        refine Fintype.sum_equiv (finCongr (List.length_map f).symm) _ _ fun α ↦ ?_
        simp [f]
      rw [hsum_step, hlist_sum]
      by_cases hiS : i ∈ S
      · rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hx; exact ite_eq_right hx
        · intro hmem; exact False.elim (hmem hiS)
      · rw [hv i hiS]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        exact ite_eq_right (fun h : x = i ↦ hiS (h ▸ hx))

/-- Any `v : Fin (2 ^ L) → R` (`L > 0`) supported in `S : Finset (Fin (2 ^ L))` admits a
length-`L` QTT decomposition with endpoint bond ranks `1` and every bond rank at most
`max S.card 1`. -/
theorem exists_qtt_of_support_subset {L : ℕ} (hL : 0 < L) {R : Type*} [Semiring R]
    (S : Finset (Fin (2 ^ L))) (v : Fin (2 ^ L) → R)
    (hv : ∀ i : Fin (2 ^ L), i ∉ S → v i = 0) :
    ∃ (r : Fin (L + 1) → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last L)))
      (T : TTDecomposition L (fun _ ↦ 2) r R),
      r 0 = 1 ∧ r (Fin.last L) = 1 ∧ (∀ k, r k ≤ max S.card 1) ∧ ∀ i, evalQtt1D T i = v i :=
  ⟨qttOfFinsetRank L S, inferInstance, inferInstance, qttOfFinset hL S v,
    qttOfFinsetRank_zero L S, qttOfFinsetRank_last L S, qttOfFinsetRank_le L S,
    evalQtt1D_qttOfFinset hL S v hv⟩

/-- Two-sided PML boundary-layer QTT rank bound: any vector `v : Fin (2 ^ L) → R` (`L > 0`)
vanishing outside the left/right PML strips `[0, Npml) ∪ [2 ^ L - Npml, 2 ^ L)` admits a
length-`L` QTT decomposition with endpoint bond ranks `1` and all bond ranks at most
`max (2 * Npml) 1`. -/
theorem exists_qtt_of_pml_support {L : ℕ} (hL : 0 < L) (Npml : ℕ) {R : Type*} [Semiring R]
    (v : Fin (2 ^ L) → R)
    (hv : ∀ i : Fin (2 ^ L), Npml ≤ i.1 → i.1 < 2 ^ L - Npml → v i = 0) :
    ∃ (r : Fin (L + 1) → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last L)))
      (T : TTDecomposition L (fun _ ↦ 2) r R),
      r 0 = 1 ∧ r (Fin.last L) = 1 ∧ (∀ k, r k ≤ max (2 * Npml) 1) ∧ ∀ i, evalQtt1D T i = v i := by
  let S : Finset (Fin (2 ^ L)) :=
    Finset.univ.filter fun i : Fin (2 ^ L) ↦ i.1 < Npml ∨ 2 ^ L - Npml ≤ i.1
  have hS_card : S.card ≤ 2 * Npml := by
    let S₁ := Finset.univ.filter fun i : Fin (2 ^ L) ↦ i.1 < Npml
    let S₂ := Finset.univ.filter fun i : Fin (2 ^ L) ↦ 2 ^ L - Npml ≤ i.1
    have hsub : S ⊆ S₁ ∪ S₂ := by
      intro i hi
      simp only [S, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      exact hi
    have hc₁ : S₁.card ≤ Npml := by
      calc S₁.card ≤ (Finset.image Fin.val S₁).card := by
            rw [Finset.card_image_of_injective _ Fin.val_injective]
        _ ≤ (Finset.range Npml).card := by
            refine Finset.card_le_card fun m hm ↦ ?_
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi
        _ = Npml := Finset.card_range Npml
    have hc₂ : S₂.card ≤ Npml := by
      let f : Fin (2 ^ L) → ℕ := fun i ↦ i.1 - (2 ^ L - Npml)
      have hinj : Set.InjOn f S₂ := by
        intro a ha b hb hab
        simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        ext; dsimp [f] at hab; omega
      calc S₂.card = (S₂.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range Npml).card := by
            refine Finset.card_le_card fun m hm ↦ ?_
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr (by dsimp [f]; omega)
        _ = Npml := Finset.card_range Npml
    calc S.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ ≤ Npml + Npml := Nat.add_le_add hc₁ hc₂
      _ = 2 * Npml := by omega
  obtain ⟨r, h0, hL', T, hr0, hrL, hrank, heval⟩ :=
    exists_qtt_of_support_subset hL S v fun i hi ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt, not_le] at hi
      exact hv i hi.1 hi.2
  exact ⟨r, h0, hL', T, hr0, hrL, fun k ↦ le_trans (hrank k) (max_le_max_right 1 hS_card), heval⟩

end SparseSupport

end PaperLib.CombTensorNetwork
