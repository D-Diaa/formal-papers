/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.ComponentReduction

/-!
# Gerards's Shortest-Path Reduction and Excluded-Minor Theorem for Regular Matrices

This module proves Step 3b and the main matrix theorem of Gerards's (1989) short proof of Tutte's
excluded-minor theorem for regular binary matrices: every binary matrix either admits a totally
unimodular signing (`IsRegularBinary`) or contains the `3 × 4` Fano block (`fanoBlock`) as a
binary matrix minor (`IsBinaryMatrixMinor`).

## Main results

- `Matrix.fanoBlock_minor_of_isMinimalNonRegular`: every minimal non-regular binary matrix contains
  `fanoBlock` as a binary matrix minor.
- `Matrix.isRegularBinary_or_fanoBlock_minor`: every binary matrix is either regular or contains
  `fanoBlock` as a binary matrix minor.
-/

open Matrix Function

@[expose] public section

namespace Matrix

/-! ### 1. Walk Manipulation Helpers for Shortest-Path Reduction -/

section WalkHelpers

/-- Mapping a bipartite walk by `Sum.swap` produces a walk in the transposed matrix. -/
private lemma isWalk_map_swap {m n : ℕ} {D : Matrix (Fin m) (Fin n) (ZMod 2)}
    {L : List (Fin m ⊕ Fin n)} (hW : IsWalk (BipAdj D) L) :
    IsWalk (BipAdj Dᵀ) (L.map Sum.swap) := by
  induction L with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b rest' =>
      refine ⟨?_, ih hW.2⟩
      cases a <;> cases b <;> simpa using hW.1

/-- Mapping a bipartite walk by row/column permutations produces a walk in the reindexed matrix. -/
private lemma isWalk_map_perm {m n : ℕ} {D : Matrix (Fin m) (Fin n) (ZMod 2)}
    (σr : Equiv.Perm (Fin m)) (σc : Equiv.Perm (Fin n))
    {L : List (Fin m ⊕ Fin n)} (hW : IsWalk (BipAdj D) L) :
    IsWalk (BipAdj (D.submatrix σr σc)) (L.map (Sum.map σr.symm σc.symm)) := by
  induction L with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b rest' =>
      refine ⟨?_, ih hW.2⟩
      cases a <;> cases b <;> simpa using hW.1

/-- Taking a prefix of a walk yields a walk. -/
private lemma isWalk_take {V : Type*} {R : V → V → Prop} :
    ∀ (k : ℕ) (L : List V), IsWalk R L → IsWalk R (L.take k)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | 1, _ :: _, _ => trivial
  | k + 2, _ :: b :: rest, hW => ⟨hW.1, isWalk_take (k + 1) (b :: rest) hW.2⟩
  | _ + 2, [_], _ => trivial

/-- Dropping a prefix of a walk yields a walk. -/
private lemma isWalk_drop {V : Type*} {R : V → V → Prop} :
    ∀ (k : ℕ) (L : List V), IsWalk R L → IsWalk R (L.drop k)
  | 0, _, hW => hW
  | _ + 1, [], _ => trivial
  | k + 1, _ :: rest, hW =>
    isWalk_drop k rest (match rest, hW with | [], _ => trivial | _ :: _, h => h.2)

/-- If every consecutive pair in a list satisfies `R'` whenever it satisfies `R`, walks transfer. -/
private lemma isWalk_mono {V : Type*} {R R' : V → V → Prop} {L : List V}
    (hW : IsWalk R L)
    (hstep : ∀ i (hi : i + 1 < L.length), R L[i] L[i + 1] → R' L[i] L[i + 1]) :
    IsWalk R' L := by
  rw [isWalk_iff_getElem] at hW ⊢
  intro i hi
  exact hstep i hi (hW i hi)

/-- A connecting walk in a matrix equivalent to `A₀` admitting a `ZeroCornerConfig`. -/
private def HasConnectingWalk {m₀ n₀ : ℕ} (A₀ : Matrix (Fin m₀) (Fin n₀) (ZMod 2)) (ℓ : ℕ) : Prop :=
  ∃ (m n : ℕ) (A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)),
    IsBinaryMatrixEquiv A₀ A ∧
    Nonempty (ZeroCornerConfig A) ∧
    ∃ (L : List (Fin (m + 2) ⊕ Fin (n + 2))),
      IsWalk (BipAdj (A.submatrix Fin.succ Fin.succ)) L ∧
      L.length = ℓ + 1 ∧
      (L.head? = some (.inl 0) ∨ L.head? = some (.inr 0)) ∧
      (L.getLast? = some (.inl 1) ∨ L.getLast? = some (.inr 1))

private lemma fin_zero_ne_two_gr (m : ℕ) : (0 : Fin (m + 3)) ≠ 2 := by
  intro h; have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at hv

private lemma fin_one_ne_two_gr (m : ℕ) : (1 : Fin (m + 3)) ≠ 2 := by
  intro h; have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at hv

/-- A helper verifying injectivity of `![0, 1, 2, q]` when `q ∉ {0, 1, 2}`. -/
private lemma injective_zero_one_two_ext {n : ℕ} {q : Fin (n + 3)}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2 : q ≠ 2) :
    Injective (![0, 1, 2, q] : Fin 4 → Fin (n + 3)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hij
  all_goals
    first
    | rfl
    | exact (Fin.zero_ne_one hij).elim
    | exact (Fin.zero_ne_one hij.symm).elim
    | exact (fin_zero_ne_two_gr n hij).elim
    | exact (fin_zero_ne_two_gr n hij.symm).elim
    | exact (fin_one_ne_two_gr n hij).elim
    | exact (fin_one_ne_two_gr n hij.symm).elim
    | exact (hq0 hij.symm).elim
    | exact (hq0 hij).elim
    | exact (hq1 hij.symm).elim
    | exact (hq1 hij).elim
    | exact (hq2 hij.symm).elim
    | exact (hq2 hij).elim

/-- A helper verifying injectivity of `![0, 1, 2]` in `Fin (m + 3)`. -/
private lemma injective_zero_one_two {m : ℕ} :
    Injective (![0, 1, 2] : Fin 3 → Fin (m + 3)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hij
  all_goals
    first
    | rfl
    | exact (Fin.zero_ne_one hij).elim
    | exact (Fin.zero_ne_one hij.symm).elim
    | exact (fin_zero_ne_two_gr m hij).elim
    | exact (fin_zero_ne_two_gr m hij.symm).elim
    | exact (fin_one_ne_two_gr m hij).elim
    | exact (fin_one_ne_two_gr m hij.symm).elim

/-- A helper verifying injectivity of `![0, p, 1]` when `p ∉ {0, 1}`. -/
private lemma injective_zero_p_one {m : ℕ} {p : Fin (m + 3)} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    Injective (![0, p, 1] : Fin 3 → Fin (m + 3)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hij
  all_goals
    first
    | rfl
    | exact (Fin.zero_ne_one hij).elim
    | exact (Fin.zero_ne_one hij.symm).elim
    | exact (hp0 hij.symm).elim
    | exact (hp0 hij).elim
    | exact (hp1 hij.symm).elim
    | exact (hp1 hij).elim

/-- A helper verifying injectivity of `![0, 2, 1, q]` when `q ∉ {0, 1, 2}`. -/
private lemma injective_zero_two_one_ext {n : ℕ} {q : Fin (n + 3)}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2 : q ≠ 2) :
    Injective (![0, 2, 1, q] : Fin 4 → Fin (n + 3)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hij
  all_goals
    first
    | rfl
    | exact (Fin.zero_ne_one hij).elim
    | exact (Fin.zero_ne_one hij.symm).elim
    | exact (fin_zero_ne_two_gr n hij).elim
    | exact (fin_zero_ne_two_gr n hij.symm).elim
    | exact (fin_one_ne_two_gr n hij).elim
    | exact (fin_one_ne_two_gr n hij.symm).elim
    | exact (hq0 hij.symm).elim
    | exact (hq0 hij).elim
    | exact (hq1 hij.symm).elim
    | exact (hq1 hij).elim
    | exact (hq2 hij.symm).elim
    | exact (hq2 hij).elim

end WalkHelpers

/-! ### 2. Step 3b Case Analysis on Shortest Connecting Path -/

section ShortestPathCases

/-- Case `ℓ = 2`: a length-2 connecting path `[.inl 0, .inr c, .inl 1]` directly yields a
`fanoBlock` submatrix of `A`. -/
private lemma case_len_two {m n : ℕ} {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (cfg : ZeroCornerConfig A) {c : Fin (n + 2)}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (h1q : A 1 c.succ = 1) (h2q : A 2 c.succ = 1) :
    IsBinaryMatrixMinor fanoBlock A := by
  let q : Fin (n + 3) := c.succ
  have hB1q : cfg.B 1 q ≠ 0 := (cfg.hSign.ne_zero_iff 1 q).mpr h1q
  have hB2q : cfg.B 2 q ≠ 0 := (cfg.hSign.ne_zero_iff 2 q).mpr h2q
  have h1q_pm : cfg.B 1 q = 1 ∨ cfg.B 1 q = -1 :=
    mul_self_eq_one_iff.mp (cfg.hSign.1.sq_eq_one_of_ne_zero hB1q)
  have h2q_pm : cfg.B 2 q = 1 ∨ cfg.B 2 q = -1 :=
    mul_self_eq_one_iff.mp (cfg.hSign.1.sq_eq_one_of_ne_zero hB2q)
  have h2x2 := (isTotallyUnimodular_iff _).mp cfg.hRowTU 2 ![0, 1] ![0, q]
  rw [det_fin_two] at h2x2
  simp only [submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, cfg.h10, cfg.h20, one_mul, mul_one] at h2x2
  rw [mem_signRange_iff] at h2x2
  have hB2q_eq : cfg.B 2 q = cfg.B 1 q := by
    rcases h1q_pm with h1 | h1 <;> rcases h2q_pm with h2 | h2 <;> simp [h1, h2] at h2x2 ⊢
  have h3x3 := (isTotallyUnimodular_iff _).mp cfg.hColTU 3 ![0, 1, 2] ![0, 1, c]
  rw [det_fin_three, mem_signRange_iff] at h3x3
  simp only [submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    cfg.h01, cfg.h02, cfg.h11, cfg.h12, cfg.h21, cfg.h22] at h3x3
  have hB0q_ne : cfg.B 0 q ≠ 0 := by
    rcases (mem_signRange_iff _).mp (cfg.hSign.1 0 q) with h0 | h0 | h0
    · rcases h1q_pm with h1 | h1 <;> simp [q, hB2q_eq, h0, h1] at h3x3
    · rw [h0]; decide
    · rw [h0]; decide
  have hA0q : A 0 q = 1 := (cfg.hSign.ne_zero_iff 0 q).mp hB0q_ne
  have hA00 : A 0 0 = 0 := (cfg.hSign.eq_zero_iff 0 0).mp cfg.h00
  have hA01 : A 0 1 = 1 := (cfg.hSign.ne_zero_iff 0 1).mp (by rw [cfg.h01]; decide)
  have hA02 : A 0 2 = 1 := (cfg.hSign.ne_zero_iff 0 2).mp (by rw [cfg.h02]; decide)
  have hA10 : A 1 0 = 1 := (cfg.hSign.ne_zero_iff 1 0).mp (by rw [cfg.h10]; decide)
  have hA11 : A 1 1 = 1 := (cfg.hSign.ne_zero_iff 1 1).mp (by rw [cfg.h11]; decide)
  have hA12 : A 1 2 = 0 := (cfg.hSign.eq_zero_iff 1 2).mp cfg.h12
  have hA20 : A 2 0 = 1 := (cfg.hSign.ne_zero_iff 2 0).mp (by rw [cfg.h20]; decide)
  have hA21 : A 2 1 = 0 := (cfg.hSign.eq_zero_iff 2 1).mp cfg.h21
  have hA22 : A 2 2 = 1 := (cfg.hSign.ne_zero_iff 2 2).mp (by rw [cfg.h22]; decide)
  have hsub : A.submatrix ![0, 1, 2] ![0, 1, 2, q] = fanoBlock := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fanoBlock_def, hA00, hA01, hA02, hA0q, hA10, hA11, hA12, h1q, hA20, hA21, hA22, h2q, q]
  rw [← hsub]
  exact .submatrix A _ _ injective_zero_one_two
    (injective_zero_one_two_ext (Fin.succ_ne_zero c)
      (fun h ↦ hc0 (Fin.succ_injective _ h)) (fun h ↦ hc1 (Fin.succ_injective _ h)))

/-- Case `ℓ = 3`: a chordless length-3 connecting path `[.inl 0, .inr c, .inl r, .inr 1]` yields
`fanoBlock` either directly as a submatrix of `A` or after pivoting on `(r.succ, 2)`. -/
private lemma case_len_three {m n : ℕ} {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (cfg : ZeroCornerConfig A) {c : Fin (n + 2)} {r : Fin (m + 2)}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (h1q : A 1 c.succ = 1) (hpq : A r.succ c.succ = 1) (hp2 : A r.succ 2 = 1)
    (h2q : A 2 c.succ = 0) (hp1 : A r.succ 1 = 0) :
    IsBinaryMatrixMinor fanoBlock A := by
  let p : Fin (m + 3) := r.succ
  let q : Fin (n + 3) := c.succ
  have hB1q_ne : cfg.B 1 q ≠ 0 := (cfg.hSign.ne_zero_iff 1 q).mpr h1q
  have hBpq_ne : cfg.B p q ≠ 0 := (cfg.hSign.ne_zero_iff p q).mpr hpq
  have hBp2_ne : cfg.B p 2 ≠ 0 := (cfg.hSign.ne_zero_iff p 2).mpr hp2
  have hB2q : cfg.B 2 q = 0 := (cfg.hSign.eq_zero_iff 2 q).mpr h2q
  have hBp1 : cfg.B p 1 = 0 := (cfg.hSign.eq_zero_iff p 1).mpr hp1
  have hs1 : cfg.B 1 q = 1 ∨ cfg.B 1 q = -1 :=
    mul_self_eq_one_iff.mp (cfg.hSign.1.sq_eq_one_of_ne_zero hB1q_ne)
  have hsp : cfg.B p q = 1 ∨ cfg.B p q = -1 :=
    mul_self_eq_one_iff.mp (cfg.hSign.1.sq_eq_one_of_ne_zero hBpq_ne)
  have hz : cfg.B p 2 = 1 ∨ cfg.B p 2 = -1 :=
    mul_self_eq_one_iff.mp (cfg.hSign.1.sq_eq_one_of_ne_zero hBp2_ne)
  have hx : cfg.B 0 q = 0 ∨ cfg.B 0 q = 1 ∨ cfg.B 0 q = -1 :=
    (mem_signRange_iff _).mp (cfg.hSign.1 0 q)
  have hy : cfg.B p 0 = 0 ∨ cfg.B p 0 = 1 ∨ cfg.B p 0 = -1 :=
    (mem_signRange_iff _).mp (cfg.hSign.1 p 0)
  -- Three minors from B \ row 0
  have hr3 := (isTotallyUnimodular_iff _).mp cfg.hRowTU 3 ![0, 1, r] ![0, 2, q]
  rw [det_fin_three, mem_signRange_iff] at hr3
  simp only [submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    cfg.h10, cfg.h12, cfg.h20, cfg.h22, hB2q] at hr3
  have hr2a := (isTotallyUnimodular_iff _).mp cfg.hRowTU 2 ![0, r] ![0, q]
  rw [det_fin_two, mem_signRange_iff] at hr2a
  simp only [submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succ_zero_eq_one, cfg.h10] at hr2a
  have hr2b := (isTotallyUnimodular_iff _).mp cfg.hRowTU 2 ![1, r] ![0, 2]
  rw [det_fin_two, mem_signRange_iff] at hr2b
  simp only [submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succ_one_eq_two, cfg.h20, cfg.h22] at hr2b
  -- Three minors from B \ col 0
  have hc3 := (isTotallyUnimodular_iff _).mp cfg.hColTU 3 ![0, 1, p] ![0, 1, c]
  rw [det_fin_three, mem_signRange_iff] at hc3
  simp only [submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    cfg.h01, cfg.h02, cfg.h11, cfg.h12, hBp1] at hc3
  have hc2a := (isTotallyUnimodular_iff _).mp cfg.hColTU 2 ![0, 1] ![0, c]
  rw [det_fin_two, mem_signRange_iff] at hc2a
  simp only [submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succ_zero_eq_one, cfg.h01, cfg.h11] at hc2a
  have hc2b := (isTotallyUnimodular_iff _).mp cfg.hColTU 2 ![0, p] ![1, c]
  rw [det_fin_two, mem_signRange_iff] at hc2b
  simp only [submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succ_one_eq_two, cfg.h02] at hc2b
  have hxy : (cfg.B 0 q ≠ 0 ∧ cfg.B p 0 ≠ 0) ∨ (cfg.B 0 q = 0 ∧ cfg.B p 0 = 0) := by
    have hy_case : (cfg.B 1 q * cfg.B p q * cfg.B p 2 = 1 → cfg.B p 0 ≠ 0) ∧
        (cfg.B 1 q * cfg.B p q * cfg.B p 2 = -1 → cfg.B p 0 = 0) := by
      rcases hs1 with h1 | h1 <;> rcases hsp with h2 | h2 <;> rcases hz with h3 | h3 <;>
        rcases hy with h4 | h4 | h4 <;>
        simp [p, q, h1, h2, h3, h4] at hr3 hr2a hr2b ⊢
    have hx_case : (cfg.B 1 q * cfg.B p q * cfg.B p 2 = 1 → cfg.B 0 q ≠ 0) ∧
        (cfg.B 1 q * cfg.B p q * cfg.B p 2 = -1 → cfg.B 0 q = 0) := by
      rcases hs1 with h1 | h1 <;> rcases hsp with h2 | h2 <;> rcases hz with h3 | h3 <;>
        rcases hx with h4 | h4 | h4 <;>
        simp [p, q, h1, h2, h3, h4] at hc3 hc2a hc2b ⊢
    have hprod_pm : cfg.B 1 q * cfg.B p q * cfg.B p 2 = 1 ∨
        cfg.B 1 q * cfg.B p q * cfg.B p 2 = -1 := by
      rcases hs1 with h1 | h1 <;> rcases hsp with h2 | h2 <;> rcases hz with h3 | h3 <;>
        simp [h1, h2, h3]
    rcases hprod_pm with hp' | hp'
    · exact Or.inl ⟨hx_case.1 hp', hy_case.1 hp'⟩
    · exact Or.inr ⟨hx_case.2 hp', hy_case.2 hp'⟩
  have hA00 : A 0 0 = 0 := (cfg.hSign.eq_zero_iff 0 0).mp cfg.h00
  have hA01 : A 0 1 = 1 := (cfg.hSign.ne_zero_iff 0 1).mp (by rw [cfg.h01]; decide)
  have hA02 : A 0 2 = 1 := (cfg.hSign.ne_zero_iff 0 2).mp (by rw [cfg.h02]; decide)
  have hA10 : A 1 0 = 1 := (cfg.hSign.ne_zero_iff 1 0).mp (by rw [cfg.h10]; decide)
  have hA11 : A 1 1 = 1 := (cfg.hSign.ne_zero_iff 1 1).mp (by rw [cfg.h11]; decide)
  have hA12 : A 1 2 = 0 := (cfg.hSign.eq_zero_iff 1 2).mp cfg.h12
  have hA20 : A 2 0 = 1 := (cfg.hSign.ne_zero_iff 2 0).mp (by rw [cfg.h20]; decide)
  have hA21 : A 2 1 = 0 := (cfg.hSign.eq_zero_iff 2 1).mp cfg.h21
  have hA22 : A 2 2 = 1 := (cfg.hSign.ne_zero_iff 2 2).mp (by rw [cfg.h22]; decide)
  have hp0 : p ≠ 0 := Fin.succ_ne_zero r
  have hp1' : p ≠ 1 := fun h ↦ hr0 (Fin.succ_injective _ h)
  have hp2' : p ≠ 2 := fun h ↦ hr1 (Fin.succ_injective _ h)
  have hq0 : q ≠ 0 := Fin.succ_ne_zero c
  have hq1' : q ≠ 1 := fun h ↦ hc0 (Fin.succ_injective _ h)
  have hq2' : q ≠ 2 := fun h ↦ hc1 (Fin.succ_injective _ h)
  rcases hxy with ⟨h0q_ne, hp0_ne⟩ | ⟨h0q_z, hp0_z⟩
  · have hA0q : A 0 q = 1 := (cfg.hSign.ne_zero_iff 0 q).mp h0q_ne
    have hAp0 : A p 0 = 1 := (cfg.hSign.ne_zero_iff p 0).mp hp0_ne
    have hsub : A.submatrix ![0, p, 1] ![0, 2, 1, q] = fanoBlock := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [fanoBlock_def, hA00, hA01, hA02, hA0q, hAp0, hp2, hp1, hpq, hA10, hA12, hA11, h1q,
          p, q]
    rw [← hsub]
    exact .submatrix A _ _ (injective_zero_p_one hp0 hp1')
      (injective_zero_two_one_ext hq0 hq1' hq2')
  · have hA0q : A 0 q = 0 := (cfg.hSign.eq_zero_iff 0 q).mp h0q_z
    have hAp0 : A p 0 = 0 := (cfg.hSign.eq_zero_iff p 0).mp hp0_z
    let A' := A.binPivot p 2
    have hsub : A'.submatrix ![0, 1, 2] ![0, 1, 2, q] = fanoBlock := by
      ext i j
      fin_cases i <;> fin_cases j
      · change A.binPivot p 2 0 0 = 0
        rw [binPivot_apply_ne _ hp0.symm (fin_zero_ne_two_gr n), hA00, hAp0]; simp
      · change A.binPivot p 2 0 1 = 1
        rw [binPivot_apply_ne _ hp0.symm (fin_one_ne_two_gr n), hA01, hp1]; simp
      · change A.binPivot p 2 0 2 = 1
        rw [binPivot_apply_col A p 2 0]; exact hA02
      · change A.binPivot p 2 0 q = 1
        rw [binPivot_apply_ne _ hp0.symm hq2', hA0q, hA02, hpq]; simp
      · change A.binPivot p 2 1 0 = 1
        rw [binPivot_apply_ne _ hp1'.symm (fin_zero_ne_two_gr n), hA10, hAp0]; simp
      · change A.binPivot p 2 1 1 = 1
        rw [binPivot_apply_ne _ hp1'.symm (fin_one_ne_two_gr n), hA11, hp1]; simp
      · change A.binPivot p 2 1 2 = 0
        rw [binPivot_apply_col A p 2 1]; exact hA12
      · change A.binPivot p 2 1 q = 1
        rw [binPivot_apply_ne _ hp1'.symm hq2', h1q, hA12, hpq]; simp
      · change A.binPivot p 2 2 0 = 1
        rw [binPivot_apply_ne _ hp2'.symm (fin_zero_ne_two_gr n), hA20, hAp0]; simp
      · change A.binPivot p 2 2 1 = 0
        rw [binPivot_apply_ne _ hp2'.symm (fin_one_ne_two_gr n), hA21, hp1]; simp
      · change A.binPivot p 2 2 2 = 1
        rw [binPivot_apply_col A p 2 2]; exact hA22
      · change A.binPivot p 2 2 q = 1
        rw [binPivot_apply_ne _ hp2'.symm hq2', h2q, hA22, hpq]; simp
    have hm : IsBinaryMatrixMinor fanoBlock A' := by
      rw [← hsub]
      exact .submatrix A' _ _ injective_zero_one_two (injective_zero_one_two_ext hq0 hq1' hq2')
    exact hm.of_equiv_right (.pivot A p 2 hp2)

end ShortestPathCases

/-! ### 3. Gerards's Main Matrix Theorem -/

section GerardsMain

/-- **Step 3b**: every minimal non-regular binary matrix `A₀` contains `fanoBlock` as a binary
matrix minor. -/
theorem fanoBlock_minor_of_isMinimalNonRegular {m₀ n₀ : ℕ}
    {A₀ : Matrix (Fin m₀) (Fin n₀) (ZMod 2)} (hmin : IsMinimalNonRegular A₀) :
    IsBinaryMatrixMinor fanoBlock A₀ := by
  classical
  obtain ⟨m₁, n₁, A₁, heq₁, ⟨cfg₁⟩⟩ := exists_zero_corner_three_by_three hmin
  rcases connected_or_fanoBlock_minor (hmin.of_equiv heq₁) cfg₁ with hconn₁ | hfano₁
  swap
  · exact hfano₁.of_equiv_right heq₁
  have hex : ∃ ℓ : ℕ, HasConnectingWalk A₀ ℓ := by
    obtain ⟨L, hW, hh, hl⟩ := hconn₁
    have hne : L ≠ [] := fun h ↦ by simp [h] at hh
    refine ⟨L.length - 1, m₁, n₁, A₁, heq₁, ⟨cfg₁⟩, L, hW, ?_, Or.inl hh, Or.inl hl⟩
    have := List.length_pos_of_ne_nil hne
    omega
  let ℓ := Nat.find hex
  have hspec : HasConnectingWalk A₀ ℓ := Nat.find_spec hex
  have hleast : ∀ ℓ' < ℓ, ¬ HasConnectingWalk A₀ ℓ' := fun ℓ' hlt ↦ Nat.find_min hex hlt
  -- Normalize the minimal-length connecting walk so that it starts at `.inl 0` (using transpose)
  have hnorm : ∃ (m n : ℕ) (A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)),
      IsBinaryMatrixEquiv A₀ A ∧ Nonempty (ZeroCornerConfig A) ∧
      ∃ (L : List (Fin (m + 2) ⊕ Fin (n + 2))),
        IsWalk (BipAdj (A.submatrix Fin.succ Fin.succ)) L ∧
        L.length = ℓ + 1 ∧
        L.head? = some (.inl 0) ∧
        (L.getLast? = some (.inl 1) ∨ L.getLast? = some (.inr 1)) := by
    obtain ⟨m, n, A, heq, ⟨cfg⟩, L, hW, hlen, hhead, hlast⟩ := hspec
    rcases hhead with hh | hh
    · exact ⟨m, n, A, heq, ⟨cfg⟩, L, hW, hlen, hh, hlast⟩
    · refine ⟨n, m, Aᵀ, .trans heq (.transpose A), ⟨cfg.transpose⟩, L.map Sum.swap,
        ?_, by simp [hlen], ?_, ?_⟩
      · have hsub : Aᵀ.submatrix Fin.succ Fin.succ = (A.submatrix Fin.succ Fin.succ)ᵀ := rfl
        rw [hsub]
        exact isWalk_map_swap hW
      · rw [List.head?_map, hh]; rfl
      · rw [List.getLast?_map]
        rcases hlast with hl | hl <;> simp [hl]
  obtain ⟨m, n, A, heq, ⟨cfg⟩, L, hW, hlen, hhead, hlast⟩ := hnorm
  let D := A.submatrix Fin.succ Fin.succ
  have hL_ne : L ≠ [] := fun h ↦ by simp [h] at hlen
  have hL0 : L[0]'(by omega) = .inl 0 := by
    rw [← List.head_eq_getElem hL_ne]
    rw [List.head?_eq_some_head hL_ne] at hhead
    exact Option.some.inj hhead
  have hLlast : L[ℓ]'(by omega) = .inl 1 ∨ L[ℓ]'(by omega) = .inr 1 := by
    have h1 : L[ℓ]'(by omega) = L.getLast hL_ne := by
      rw [List.getLast_eq_getElem hL_ne]; congr 1; omega
    rw [h1]
    rw [List.getLast?_eq_some_getLast hL_ne] at hlast
    rcases hlast with h | h
    · exact Or.inl (Option.some.inj h)
    · exact Or.inr (Option.some.inj h)
  -- Helper: any shorter walk in an equivalent ZeroCornerConfig contradicts minimality of ℓ
  have hno_short : ∀ {m' n' : ℕ} {A' : Matrix (Fin (m' + 3)) (Fin (n' + 3)) (ZMod 2)}
      (_ : IsBinaryMatrixEquiv A₀ A') (_ : ZeroCornerConfig A')
      (K : List (Fin (m' + 2) ⊕ Fin (n' + 2))),
      IsWalk (BipAdj (A'.submatrix Fin.succ Fin.succ)) K →
      K.length < ℓ + 1 →
      (K.head? = some (.inl 0) ∨ K.head? = some (.inr 0)) →
      (K.getLast? = some (.inl 1) ∨ K.getLast? = some (.inr 1)) → False := by
    intro m' n' A' heq' cfg' K hWK hKlen hKh hKl
    have hKne : K ≠ [] := fun h ↦ by rcases hKh with h' | h' <;> simp [h] at h'
    have hKpos : 1 ≤ K.length := List.length_pos_of_ne_nil hKne
    exact hleast (K.length - 1) (by omega)
      ⟨m', n', A', heq', ⟨cfg'⟩, K, hWK, by omega, hKh, hKl⟩
  -- Minimality consequences for L:
  have hno_start : ∀ i (hi : i < L.length), 0 < i →
      L[i] ≠ .inl 0 ∧ L[i] ≠ .inr 0 := by
    intro i hi hipos
    constructor <;> intro heq_u
    · refine hno_short heq cfg (L.drop i) (isWalk_drop i L hW) (by simp; omega)
        (Or.inl ?_) ?_
      · rw [List.head?_drop, List.getElem?_eq_getElem hi, heq_u]
      · rwa [List.getLast?_drop, ite_eq_right (by omega)]
    · refine hno_short heq cfg (L.drop i) (isWalk_drop i L hW) (by simp; omega)
        (Or.inr ?_) ?_
      · rw [List.head?_drop, List.getElem?_eq_getElem hi, heq_u]
      · rwa [List.getLast?_drop, ite_eq_right (by omega)]
  have hno_end : ∀ i (hi : i < L.length), i < ℓ →
      L[i] ≠ .inl 1 ∧ L[i] ≠ .inr 1 := by
    intro i hi hilt
    have htake_ne : L.take (i + 1) ≠ [] := by simp [List.take_eq_nil_iff, hL_ne]
    have htake_last : (L.take (i + 1)).getLast? = some L[i] := by
      rw [List.getLast?_eq_some_getLast htake_ne, List.getLast_eq_getElem htake_ne]
      have hlen_t : (L.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
      congr 1
      rw [List.getElem_take]; congr 1; omega
    have htake_head : (L.take (i + 1)).head? = some (.inl 0) := by
      rw [List.head?_take]; simp [hhead]
    constructor <;> intro heq_u
    · exact hno_short heq cfg (L.take (i + 1)) (isWalk_take (i + 1) L hW)
        (by rw [List.length_take_of_le (by omega)]; omega)
        (Or.inl htake_head) (Or.inl (htake_last.trans (by rw [heq_u])))
    · exact hno_short heq cfg (L.take (i + 1)) (isWalk_take (i + 1) L hW)
        (by rw [List.length_take_of_le (by omega)]; omega)
        (Or.inl htake_head) (Or.inr (htake_last.trans (by rw [heq_u])))
  have hno_adj_start : ∀ (u : Fin (m + 2) ⊕ Fin (n + 2)), (u = .inl 0 ∨ u = .inr 0) →
      ∀ i (hi : i < L.length), 2 ≤ i → ¬ BipAdj D u L[i] := by
    intro u hu i hi hi2 hadj
    have hdrop_ne : L.drop i ≠ [] := by simp; omega
    have hW' : IsWalk (BipAdj D) (u :: L.drop i) := by
      have hhd : (L.drop i).head hdrop_ne = L[i] := by
        rw [List.head_eq_getElem hdrop_ne]; simp
      cases hd : L.drop i with
      | nil => exact (hdrop_ne hd).elim
      | cons x xs =>
        have hx : x = L[i] := by rw [← hhd]; simp [hd]
        subst hx
        exact ⟨hadj, hd ▸ isWalk_drop i L hW⟩
    have hlast' : (u :: L.drop i).getLast? = L.getLast? := by
      rw [List.getLast?_cons_of_ne_nil hdrop_ne, List.getLast?_drop, ite_eq_right (by omega)]
    exact hno_short heq cfg (u :: L.drop i) hW' (by simp; omega)
      (hu.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])) (hlast' ▸ hlast)
  have hno_adj_end : ∀ (v : Fin (m + 2) ⊕ Fin (n + 2)), (v = .inl 1 ∨ v = .inr 1) →
      ∀ i (hi : i < L.length), i + 2 ≤ ℓ → ¬ BipAdj D L[i] v := by
    intro v hv i hi hi2 hadj
    have htake_ne : L.take (i + 1) ≠ [] := by simp [List.take_eq_nil_iff, hL_ne]
    have hlen_t : (L.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
    have htake_last : (L.take (i + 1)).getLast htake_ne = L[i] := by
      rw [List.getLast_eq_getElem htake_ne]
      rw [List.getElem_take]; congr 1; omega
    have hW' : IsWalk (BipAdj D) (L.take (i + 1) ++ [v]) := by
      rw [isWalk_append_nonempty _ _ htake_ne (List.cons_ne_nil v [])]
      exact ⟨isWalk_take (i + 1) L hW, by simpa [htake_last] using hadj, trivial⟩
    have hhead' : (L.take (i + 1) ++ [v]).head? = some (.inl 0) := by
      rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_take]; simp [hhead]
    have hlast' : (L.take (i + 1) ++ [v]).getLast? = some v := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v [])]; rfl
    exact hno_short heq cfg (L.take (i + 1) ++ [v]) hW'
      (by simp [hlen_t]; omega)
      (Or.inl hhead') (hv.imp (fun h ↦ hlast'.trans (by rw [h]))
        (fun h ↦ hlast'.trans (by rw [h])))
  have hno_chord : ∀ i j (hi : i < L.length) (hj : j < L.length), i + 1 < j →
      ¬ BipAdj D L[i] L[j] := by
    intro i j hi hj hij hadj
    have htake_ne : L.take (i + 1) ≠ [] := by simp [List.take_eq_nil_iff, hL_ne]
    have hdrop_ne : L.drop j ≠ [] := by simp; omega
    have hlen_t : (L.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
    have htake_last : (L.take (i + 1)).getLast htake_ne = L[i] := by
      rw [List.getLast_eq_getElem htake_ne]
      rw [List.getElem_take]; congr 1; omega
    have hdrop_head : (L.drop j).head hdrop_ne = L[j] := by
      rw [List.head_eq_getElem hdrop_ne]; simp
    have hW' : IsWalk (BipAdj D) (L.take (i + 1) ++ L.drop j) := by
      rw [isWalk_append_nonempty _ _ htake_ne hdrop_ne, htake_last, hdrop_head]
      exact ⟨isWalk_take (i + 1) L hW, hadj, isWalk_drop j L hW⟩
    have hhead' : (L.take (i + 1) ++ L.drop j).head? = some (.inl 0) := by
      rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_take]; simp [hhead]
    have hlast' : (L.take (i + 1) ++ L.drop j).getLast? = L.getLast? := by
      rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop, ite_eq_right (by omega)]
    exact hno_short heq cfg (L.take (i + 1) ++ L.drop j) hW'
      (by simp [hlen_t]; omega)
      (Or.inl hhead') (hlast' ▸ hlast)
  have hno_dup : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i] ≠ L[j] := by
    intro i j hi hj hij heq_v
    have htake_ne : L.take (i + 1) ≠ [] := by simp [List.take_eq_nil_iff, hL_ne]
    have hdrop_ne : L.drop j ≠ [] := by simp; omega
    have hlen_t : (L.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
    have htake_last : (L.take (i + 1)).getLast htake_ne = L[i] := by
      rw [List.getLast_eq_getElem htake_ne]
      rw [List.getElem_take]; congr 1; omega
    cases hd : L.drop j with
    | nil => exact (hdrop_ne hd).elim
    | cons x xs =>
      have hx : x = L[j] := by
        have h1 : (L.drop j)[0]'(by simp; omega) = L[j] := by simp
        simp only [hd, List.getElem_cons_zero] at h1
        exact h1
      have hK_walk : IsWalk (BipAdj D) (L.take (i + 1) ++ xs) := by
        cases xs with
        | nil => simpa using isWalk_take (i + 1) L hW
        | cons y ys =>
          rw [isWalk_append_nonempty _ _ htake_ne (List.cons_ne_nil y ys), htake_last]
          have hxy : BipAdj D x y := (hd ▸ isWalk_drop j L hW).1
          have hys : IsWalk (BipAdj D) (y :: ys) := (hd ▸ isWalk_drop j L hW).2
          exact ⟨isWalk_take (i + 1) L hW, by simpa [heq_v, ← hx] using hxy, hys⟩
      have hK_head : (L.take (i + 1) ++ xs).head? = some (.inl 0) := by
        rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_take]; simp [hhead]
      have hK_last : (L.take (i + 1) ++ xs).getLast? = L.getLast? := by
        cases xs with
        | nil =>
          have h1 : (L.drop j).getLast? = some x := by simp [hd]
          rw [List.getLast?_drop, ite_eq_right (by omega)] at h1
          have h2 : (L.take (i + 1)).getLast? = some L[i] := by
            rw [List.getLast?_eq_some_getLast htake_ne, htake_last]
          simpa [heq_v, ← hx, h1] using h2
        | cons y ys =>
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y ys)]
          have h1 : (L.drop j).getLast? = (y :: ys).getLast? := by
            rw [hd, List.getLast?_cons_of_ne_nil (List.cons_ne_nil y ys)]
          rw [← h1, List.getLast?_drop, ite_eq_right (by omega)]
      have hxs_len : xs.length + 1 = L.length - j := by
        have := congrArg List.length hd; simp at this; omega
      exact hno_short heq cfg (L.take (i + 1) ++ xs) hK_walk
        (by simp [hlen_t]; omega)
        (Or.inl hK_head) (hK_last ▸ hlast)
  -- Rule out ℓ = 0 and ℓ = 1
  have hℓ_ge2 : 2 ≤ ℓ := by
    by_contra hlt
    rcases (by omega : ℓ = 0 ∨ ℓ = 1) with h0 | h1
    · have hlast0 : L[0]'(by omega) = .inl 1 ∨ L[0]'(by omega) = .inr 1 := by
        simpa [h0] using hLlast
      rcases hlast0 with h | h
      · rw [hL0] at h; exact Fin.zero_ne_one (Sum.inl.inj h)
      · rw [hL0] at h; exact Sum.inl_ne_inr h
    · have hstep0 : BipAdj D L[0] L[1] := ((isWalk_iff_getElem L).mp hW) 0 (by omega)
      rw [hL0] at hstep0
      have hlast1 : L[1]'(by omega) = .inl 1 ∨ L[1]'(by omega) = .inr 1 := by
        simpa [h1] using hLlast
      rcases hlast1 with h | h
      · rw [h] at hstep0; exact hstep0
      · rw [h] at hstep0
        have h12 : A 1 2 = 0 := (cfg.hSign.eq_zero_iff 1 2).mp cfg.h12
        exact one_ne_zero (hstep0.symm.trans h12)
  -- Extract vertex L[1] = .inr c
  have hstep01 : BipAdj D L[0] L[1] := ((isWalk_iff_getElem L).mp hW) 0 (by omega)
  rw [hL0] at hstep01
  cases hL1 : L[1]'(by omega) with
  | inl _ => rw [hL1] at hstep01; exact hstep01.elim
  | inr c =>
    rw [hL1] at hstep01
    have h1q : A 1 c.succ = 1 := hstep01
    have hc0 : c ≠ 0 := fun h ↦ (hno_start 1 (by omega) (by omega)).2 (by rw [hL1, h])
    have hc1 : c ≠ 1 := fun h ↦ (hno_end 1 (by omega) (by omega)).2 (by rw [hL1, h])
    -- Split on ℓ = 2, ℓ = 3, ℓ ≥ 4
    by_cases hℓ2 : ℓ = 2
    · have hstep12 : BipAdj D L[1] L[2] := ((isWalk_iff_getElem L).mp hW) 1 (by omega)
      rw [hL1] at hstep12
      have hL2 : L[2]'(by omega) = .inl 1 := by
        have hlast2 : L[2]'(by omega) = .inl 1 ∨ L[2]'(by omega) = .inr 1 := by
          simpa [hℓ2] using hLlast
        rcases hlast2 with h | h
        · exact h
        · rw [h] at hstep12; exact hstep12.elim
      rw [hL2] at hstep12
      have h2q : A 2 c.succ = 1 := hstep12
      exact (case_len_two cfg hc0 hc1 h1q h2q).of_equiv_right heq
    · have hℓ_ge3 : 3 ≤ ℓ := by omega
      have hstep12 : BipAdj D L[1] L[2] := ((isWalk_iff_getElem L).mp hW) 1 (by omega)
      rw [hL1] at hstep12
      cases hL2 : L[2]'(by omega) with
      | inr _ => rw [hL2] at hstep12; exact hstep12.elim
      | inl r =>
        rw [hL2] at hstep12
        have hpq : A r.succ c.succ = 1 := hstep12
        have hr0 : r ≠ 0 := fun h ↦ (hno_start 2 (by omega) (by omega)).1 (by rw [hL2, h])
        have hr1 : r ≠ 1 := fun h ↦ (hno_end 2 (by omega) (by omega)).1 (by rw [hL2, h])
        have h2q : A 2 c.succ = 0 := by
          have hna := hno_adj_end (.inl 1) (Or.inl rfl) 1 (by omega) (by omega)
          rw [hL1] at hna
          change ¬ A 2 c.succ = 1 at hna
          generalize hx : A 2 c.succ = x at hna ⊢; fin_cases x
          · rfl
          · exact (hna rfl).elim
        have hp1 : A r.succ 1 = 0 := by
          have hna := hno_adj_start (.inr 0) (Or.inr rfl) 2 (by omega) (by omega)
          rw [hL2] at hna
          change ¬ A r.succ 1 = 1 at hna
          generalize hx : A r.succ 1 = x at hna ⊢; fin_cases x
          · rfl
          · exact (hna rfl).elim
        by_cases hℓ3 : ℓ = 3
        · have hstep23 : BipAdj D L[2] L[3] := ((isWalk_iff_getElem L).mp hW) 2 (by omega)
          rw [hL2] at hstep23
          have hL3 : L[3]'(by omega) = .inr 1 := by
            have hlast3 : L[3]'(by omega) = .inl 1 ∨ L[3]'(by omega) = .inr 1 := by
              simpa [hℓ3] using hLlast
            rcases hlast3 with h | h
            · rw [h] at hstep23; exact hstep23.elim
            · exact h
          rw [hL3] at hstep23
          have hp2 : A r.succ 2 = 1 := hstep23
          exact (case_len_three cfg hc0 hc1 hr0 hr1 h1q hpq hp2 h2q hp1).of_equiv_right heq
        · -- Case ℓ ≥ 4: always produces a strictly shorter connecting walk (contradiction!)
          exfalso
          have hℓ_ge4 : 4 ≤ ℓ := by omega
          have hstep23 : BipAdj D L[2] L[3] := ((isWalk_iff_getElem L).mp hW) 2 (by omega)
          rw [hL2] at hstep23
          cases hL3 : L[3]'(by omega) with
          | inl _ => rw [hL3] at hstep23; exact hstep23.elim
          | inr c₂ =>
            rw [hL3] at hstep23
            have hpq2 : A r.succ c₂.succ = 1 := hstep23
            have hc2_ne_c : c₂ ≠ c := fun h ↦ hno_dup 1 3 (by omega) (by omega) (by omega)
              (by rw [hL1, hL3, h])
            have hp2 : A r.succ 2 = 0 := by
              have hna := hno_adj_end (.inr 1) (Or.inr rfl) 2 (by omega) (by omega)
              rw [hL2] at hna
              change ¬ A r.succ 2 = 1 at hna
              generalize hx : A r.succ 2 = x at hna ⊢; fin_cases x
              · rfl
              · exact (hna rfl).elim
            have h1q2 : A 1 c₂.succ = 0 := by
              have hna := hno_chord 0 3 (by omega) (by omega) (by omega)
              rw [hL0, hL3] at hna
              change ¬ A 1 c₂.succ = 1 at hna
              generalize hx : A 1 c₂.succ = x at hna ⊢; fin_cases x
              · rfl
              · exact (hna rfl).elim
            let p : Fin (m + 3) := r.succ
            let q : Fin (n + 3) := c.succ
            let q₂ : Fin (n + 3) := c₂.succ
            have hp_ne0 : p ≠ 0 := Fin.succ_ne_zero r
            have hp_ne1 : p ≠ 1 := fun h ↦ hr0 (Fin.succ_injective _ h)
            have hp_ne2 : p ≠ 2 := fun h ↦ hr1 (Fin.succ_injective _ h)
            have hq_ne0 : q ≠ 0 := Fin.succ_ne_zero c
            have hq_ne1 : q ≠ 1 := fun h ↦ hc0 (Fin.succ_injective _ h)
            have hq_ne2 : q ≠ 2 := fun h ↦ hc1 (Fin.succ_injective _ h)
            have hq2_ne_q : q₂ ≠ q := fun h ↦ hc2_ne_c (Fin.succ_injective _ h)
            have hB2q : cfg.B 2 q = 0 := (cfg.hSign.eq_zero_iff 2 q).mpr h2q
            have hBp1 : cfg.B p 1 = 0 := (cfg.hSign.eq_zero_iff p 1).mpr hp1
            have hBp2 : cfg.B p 2 = 0 := (cfg.hSign.eq_zero_iff p 2).mpr hp2
            have hB1q_ne : cfg.B 1 q ≠ 0 := (cfg.hSign.ne_zero_iff 1 q).mpr h1q
            have hBpq_ne : cfg.B p q ≠ 0 := (cfg.hSign.ne_zero_iff p q).mpr hpq
            -- Subcase 1: B p 0 = 0 => pivot on (p, q) shortens walk by 2
            by_cases hBp0 : cfg.B p 0 = 0
            · let A' := A.binPivot p q
              let B' := cfg.B.realPivot p q
              have hB'Row : (B'.submatrix Fin.succ id).IsTotallyUnimodular := by
                have hsub : B'.submatrix Fin.succ id =
                    (cfg.B.submatrix Fin.succ id).realPivot r q := by
                  simpa [B', p] using realPivot_submatrix cfg.B Fin.succ id
                    (Fin.succ_injective _) injective_id r q
                rw [hsub]; exact cfg.hRowTU.realPivot (by simpa [p] using hBpq_ne)
              have hB'Col : (B'.submatrix id Fin.succ).IsTotallyUnimodular := by
                have hsub : B'.submatrix id Fin.succ =
                    (cfg.B.submatrix id Fin.succ).realPivot p c := by
                  simpa [B', q] using realPivot_submatrix cfg.B id Fin.succ
                    injective_id (Fin.succ_injective _) p c
                rw [hsub]; exact cfg.hColTU.realPivot (by simpa [q] using hBpq_ne)
              have hB'00 : B' 0 0 = 0 := by
                rw [show B' 0 0 = cfg.B.realPivot p q 0 0 from rfl,
                  realPivot_apply_ne _ hp_ne0.symm hq_ne0.symm, cfg.h00, hBp0]; ring
              have hB'Sign : B'.IsSigning A' := by
                refine ⟨fun i j ↦ ?_, fun i j ↦ realPivot_mod_two cfg.hSign hBpq_ne i j⟩
                cases i using Fin.cases with
                | zero =>
                  cases j using Fin.cases with
                  | zero => rw [hB'00, mem_signRange_iff]; left; rfl
                  | succ j' => exact hB'Col.isSignMatrix 0 j'
                | succ i' => exact hB'Row.isSignMatrix i' j
              let cfg' : ZeroCornerConfig A' :=
                ⟨B', hB'Sign, hB'Row, hB'Col, hB'00,
                  by rw [show B' 0 1 = cfg.B.realPivot p q 0 1 from rfl,
                      realPivot_apply_ne _ hp_ne0.symm hq_ne1.symm, hBp1, cfg.h01]; ring,
                  by rw [show B' 0 2 = cfg.B.realPivot p q 0 2 from rfl,
                      realPivot_apply_ne _ hp_ne0.symm hq_ne2.symm, hBp2, cfg.h02]; ring,
                  by rw [show B' 1 0 = cfg.B.realPivot p q 1 0 from rfl,
                      realPivot_apply_ne _ hp_ne1.symm hq_ne0.symm, hBp0, cfg.h10]; ring,
                  by rw [show B' 1 1 = cfg.B.realPivot p q 1 1 from rfl,
                      realPivot_apply_ne _ hp_ne1.symm hq_ne1.symm, hBp1, cfg.h11]; ring,
                  by rw [show B' 1 2 = cfg.B.realPivot p q 1 2 from rfl,
                      realPivot_apply_ne _ hp_ne1.symm hq_ne2.symm, hBp2, cfg.h12]; ring,
                  by rw [show B' 2 0 = cfg.B.realPivot p q 2 0 from rfl,
                      realPivot_apply_ne _ hp_ne2.symm hq_ne0.symm, hBp0, cfg.h20]; ring,
                  by rw [show B' 2 1 = cfg.B.realPivot p q 2 1 from rfl,
                      realPivot_apply_ne _ hp_ne2.symm hq_ne1.symm, hBp1, cfg.h21]; ring,
                  by rw [show B' 2 2 = cfg.B.realPivot p q 2 2 from rfl,
                      realPivot_apply_ne _ hp_ne2.symm hq_ne2.symm, hBp2, cfg.h22]; ring⟩
              have hdrop3_ne : L.drop 3 ≠ [] := by simp; omega
              have htail_walk : IsWalk (BipAdj (A'.submatrix Fin.succ Fin.succ)) (L.drop 3) := by
                refine isWalk_mono (isWalk_drop 3 L hW) fun i hi hadj ↦ ?_
                have hi1 : 3 + i < L.length := by simp at hi; omega
                have hi2 : 3 + (i + 1) < L.length := by simp at hi; omega
                have he1 : (L.drop 3)[i] = L[3 + i] := List.getElem_drop
                have he2 : (L.drop 3)[i + 1] = L[3 + (i + 1)] := List.getElem_drop
                rw [he1, he2] at hadj ⊢
                have hpres_edge : ∀ (r' : Fin (m + 2)) (c' : Fin (n + 2))
                    (ir ic : ℕ) (hir : ir < L.length) (hic : ic < L.length),
                    3 ≤ ir → 3 ≤ ic → L[ir] = .inl r' → L[ic] = .inr c' →
                    A r'.succ c'.succ = 1 → A' r'.succ c'.succ = 1 := by
                  intro r' c' ir ic hir hic hir3 hic3 hLir hLic hA_rc
                  have hr'_ne : r'.succ ≠ p := fun h ↦
                    hno_dup 2 ir (by omega) hir (by omega)
                      (by rw [hL2, hLir, Fin.succ_injective _ h])
                  have hc'_ne : c'.succ ≠ q := fun h ↦
                    hno_dup 1 ic (by omega) hic (by omega)
                      (by rw [hL1, hLic, Fin.succ_injective _ h])
                  have hAr'_q : A r'.succ q = 0 := by
                    have hna := hno_chord 1 ir (by omega) hir (by omega)
                    rw [hL1, hLir] at hna
                    change ¬ A r'.succ q = 1 at hna
                    generalize hx : A r'.succ q = x at hna ⊢; fin_cases x
                    · rfl
                    · exact (hna rfl).elim
                  rw [show A' r'.succ c'.succ = A.binPivot p q r'.succ c'.succ from rfl,
                    binPivot_apply_ne _ hr'_ne hc'_ne, hAr'_q]
                  simpa using hA_rc
                cases hu : L[3 + i] with
                | inl r' =>
                  cases hv : L[3 + (i + 1)] with
                  | inl _ => rw [hu, hv] at hadj; exact hadj.elim
                  | inr c' =>
                    rw [hu, hv] at hadj
                    exact hpres_edge r' c' (3 + i) (3 + (i + 1)) hi1 hi2 (by omega) (by omega)
                      hu hv hadj
                | inr c' =>
                  cases hv : L[3 + (i + 1)] with
                  | inr _ => rw [hu, hv] at hadj; exact hadj.elim
                  | inl r' =>
                    rw [hu, hv] at hadj
                    exact hpres_edge r' c' (3 + (i + 1)) (3 + i) hi2 hi1 (by omega) (by omega)
                      hv hu hadj
              have hnew_edge : A' 1 q₂ = 1 := by
                rw [show A' 1 q₂ = A.binPivot p q 1 q₂ from rfl,
                  binPivot_apply_ne _ hp_ne1.symm hq2_ne_q, h1q2, h1q, hpq2]
                decide
              let K := .inl 0 :: L.drop 3
              have hK_walk : IsWalk (BipAdj (A'.submatrix Fin.succ Fin.succ)) K := by
                cases hd : L.drop 3 with
                | nil => exact (hdrop3_ne hd).elim
                | cons x xs =>
                  have hx : x = .inr c₂ := by
                    have h1 : (L.drop 3)[0]'(by simp; omega) = L[3]'(by omega) := by simp
                    simp only [hd, List.getElem_cons_zero] at h1
                    exact h1.trans hL3
                  subst hx
                  rw [show K = .inl 0 :: .inr c₂ :: xs from by simp [K, hd]]
                  exact ⟨hnew_edge, hd ▸ htail_walk⟩
              have hK_last : K.getLast? = L.getLast? := by
                rw [show K = .inl 0 :: L.drop 3 from rfl,
                  List.getLast?_cons_of_ne_nil hdrop3_ne, List.getLast?_drop,
                  ite_eq_right (by omega)]
              exact hno_short (.trans heq (.pivot A p q hpq)) cfg' K hK_walk
                (by simp [K]; omega) (Or.inl rfl) (hK_last ▸ hlast)
            -- Subcase 2: B 0 q = 0 => pivot on (1, q) shortens walk by 1
            by_cases hB0q : cfg.B 0 q = 0
            · let A' := A.binPivot 1 q
              let B0 := cfg.B.realPivot 1 q
              have hB0Row : (B0.submatrix Fin.succ id).IsTotallyUnimodular := by
                have hsub : B0.submatrix Fin.succ id =
                    (cfg.B.submatrix Fin.succ id).realPivot 0 q := by
                  simpa [B0] using realPivot_submatrix cfg.B Fin.succ id
                    (Fin.succ_injective _) injective_id 0 q
                rw [hsub]; exact cfg.hRowTU.realPivot (by simpa using hB1q_ne)
              have hB0Col : (B0.submatrix id Fin.succ).IsTotallyUnimodular := by
                have hsub : B0.submatrix id Fin.succ =
                    (cfg.B.submatrix id Fin.succ).realPivot 1 c := by
                  simpa [B0, q] using realPivot_submatrix cfg.B id Fin.succ
                    injective_id (Fin.succ_injective _) 1 c
                rw [hsub]; exact cfg.hColTU.realPivot (by simpa [q] using hB1q_ne)
              have hB0_00 : B0 0 0 = 0 := by
                rw [show B0 0 0 = cfg.B.realPivot 1 q 0 0 from rfl,
                  realPivot_apply_ne _ Fin.zero_ne_one hq_ne0.symm, cfg.h00, hB0q]; ring
              have hB0Sign : B0.IsSigning A' := by
                refine ⟨fun i j ↦ ?_, fun i j ↦ realPivot_mod_two cfg.hSign hB1q_ne i j⟩
                cases i using Fin.cases with
                | zero =>
                  cases j using Fin.cases with
                  | zero => rw [hB0_00, mem_signRange_iff]; left; rfl
                  | succ j' => exact hB0Col.isSignMatrix 0 j'
                | succ i' => exact hB0Row.isSignMatrix i' j
              let s1 : SignType := if cfg.B 1 q = 1 then 1 else -1
              have hs1_val : (s1 : ℤ) = cfg.B 1 q := by
                rcases mul_self_eq_one_iff.mp (cfg.hSign.1.sq_eq_one_of_ne_zero hB1q_ne) with
                  h | h <;> simp [s1, h]
              have hs1_sq : cfg.B 1 q * cfg.B 1 q = 1 := cfg.hSign.1.sq_eq_one_of_ne_zero hB1q_ne
              let rsc : Fin (m + 3) → SignType := fun i ↦ if i = 1 then s1 else 1
              have hrsc_ne : ∀ i, rsc i ≠ 0 := fun i ↦ by
                dsimp only [rsc, s1]; split_ifs <;> decide
              let B' : Matrix (Fin (m + 3)) (Fin (n + 3)) ℤ :=
                of fun i j ↦ (rsc i : ℤ) * B0 i j * ((1 : SignType) : ℤ)
              have hB'Row : (B'.submatrix Fin.succ id).IsTotallyUnimodular :=
                hB0Row.mul_row_col_sign (fun i ↦ rsc i.succ) (fun _ ↦ 1)
              have hB'Col : (B'.submatrix id Fin.succ).IsTotallyUnimodular :=
                hB0Col.mul_row_col_sign rsc (fun _ ↦ 1)
              have hB'Sign : B'.IsSigning A' :=
                hB0Sign.mul_row_col_sign rsc (fun _ ↦ 1) hrsc_ne (fun _ ↦ by decide)
              have hrsc0 : (rsc 0 : ℤ) = 1 := by simp [rsc]
              have hrsc1 : (rsc 1 : ℤ) = cfg.B 1 q := by simp [rsc, hs1_val]
              have hrsc2 : (rsc 2 : ℤ) = 1 := by simp [rsc, (fin_one_ne_two_gr m).symm]
              let cfg' : ZeroCornerConfig A' :=
                ⟨B', hB'Sign, hB'Row, hB'Col,
                  by simp [B', hrsc0, hB0_00],
                  by simp only [B', of_apply, hrsc0, SignType.coe_one, one_mul, mul_one]
                     rw [show B0 0 1 = cfg.B.realPivot 1 q 0 1 from rfl,
                       realPivot_apply_ne _ Fin.zero_ne_one hq_ne1.symm, hB0q, cfg.h01]; ring,
                  by simp only [B', of_apply, hrsc0, SignType.coe_one, one_mul, mul_one]
                     rw [show B0 0 2 = cfg.B.realPivot 1 q 0 2 from rfl,
                       realPivot_apply_ne _ Fin.zero_ne_one hq_ne2.symm, hB0q, cfg.h02]; ring,
                  by simp only [B', of_apply, hrsc1, SignType.coe_one, mul_one]
                     rw [show B0 1 0 = cfg.B.realPivot 1 q 1 0 from rfl,
                       realPivot_apply_row cfg.B 1 hq_ne0.symm, cfg.h10, mul_one, hs1_sq],
                  by simp only [B', of_apply, hrsc1, SignType.coe_one, mul_one]
                     rw [show B0 1 1 = cfg.B.realPivot 1 q 1 1 from rfl,
                       realPivot_apply_row cfg.B 1 hq_ne1.symm, cfg.h11, mul_one, hs1_sq],
                  by simp only [B', of_apply, hrsc1, SignType.coe_one, mul_one]
                     rw [show B0 1 2 = cfg.B.realPivot 1 q 1 2 from rfl,
                       realPivot_apply_row cfg.B 1 hq_ne2.symm, cfg.h12]; ring,
                  by simp only [B', of_apply, hrsc2, SignType.coe_one, one_mul, mul_one]
                     rw [show B0 2 0 = cfg.B.realPivot 1 q 2 0 from rfl,
                       realPivot_apply_ne _ (fin_one_ne_two_gr m).symm hq_ne0.symm,
                       hB2q, cfg.h20]; ring,
                  by simp only [B', of_apply, hrsc2, SignType.coe_one, one_mul, mul_one]
                     rw [show B0 2 1 = cfg.B.realPivot 1 q 2 1 from rfl,
                       realPivot_apply_ne _ (fin_one_ne_two_gr m).symm hq_ne1.symm,
                       hB2q, cfg.h21]; ring,
                  by simp only [B', of_apply, hrsc2, SignType.coe_one, one_mul, mul_one]
                     rw [show B0 2 2 = cfg.B.realPivot 1 q 2 2 from rfl,
                       realPivot_apply_ne _ (fin_one_ne_two_gr m).symm hq_ne2.symm,
                       hB2q, cfg.h22]; ring⟩
              have hdrop2_ne : L.drop 2 ≠ [] := by simp; omega
              have htail_walk : IsWalk (BipAdj (A'.submatrix Fin.succ Fin.succ)) (L.drop 2) := by
                refine isWalk_mono (isWalk_drop 2 L hW) fun i hi hadj ↦ ?_
                have hi1 : 2 + i < L.length := by simp at hi; omega
                have hi2 : 2 + (i + 1) < L.length := by simp at hi; omega
                have he1 : (L.drop 2)[i] = L[2 + i] := List.getElem_drop
                have he2 : (L.drop 2)[i + 1] = L[2 + (i + 1)] := List.getElem_drop
                rw [he1, he2] at hadj ⊢
                have hpres_edge : ∀ (r' : Fin (m + 2)) (c' : Fin (n + 2))
                    (ir ic : ℕ) (hir : ir < L.length) (hic : ic < L.length),
                    2 ≤ ir → 2 ≤ ic → L[ir] = .inl r' → L[ic] = .inr c' →
                    A r'.succ c'.succ = 1 → A' r'.succ c'.succ = 1 := by
                  intro r' c' ir ic hir hic hir2 hic2 hLir hLic hA_rc
                  have hr'_ne : r'.succ ≠ 1 := fun h ↦
                    (hno_start ir hir (by omega)).1
                      (by rw [hLir, show r' = 0 from Fin.succ_injective _ h])
                  have hc'_ne : c'.succ ≠ q := fun h ↦
                    hno_dup 1 ic (by omega) hic (by omega)
                      (by rw [hL1, hLic, Fin.succ_injective _ h])
                  have hA1_c' : A 1 c'.succ = 0 := by
                    have hna := hno_chord 0 ic (by omega) hic (by omega)
                    rw [hL0, hLic] at hna
                    change ¬ A 1 c'.succ = 1 at hna
                    generalize hx : A 1 c'.succ = x at hna ⊢; fin_cases x
                    · rfl
                    · exact (hna rfl).elim
                  rw [show A' r'.succ c'.succ = A.binPivot 1 q r'.succ c'.succ from rfl,
                    binPivot_apply_ne _ hr'_ne hc'_ne, hA1_c']
                  simpa using hA_rc
                cases hu : L[2 + i] with
                | inl r' =>
                  cases hv : L[2 + (i + 1)] with
                  | inl _ => rw [hu, hv] at hadj; exact hadj.elim
                  | inr c' =>
                    rw [hu, hv] at hadj
                    exact hpres_edge r' c' (2 + i) (2 + (i + 1)) hi1 hi2 (by omega) (by omega)
                      hu hv hadj
                | inr c' =>
                  cases hv : L[2 + (i + 1)] with
                  | inr _ => rw [hu, hv] at hadj; exact hadj.elim
                  | inl r' =>
                    rw [hu, hv] at hadj
                    exact hpres_edge r' c' (2 + (i + 1)) (2 + i) hi2 hi1 (by omega) (by omega)
                      hv hu hadj
              have hnew_edge : A' p 1 = 1 := by
                have hA11 : A 1 1 = 1 := (cfg.hSign.ne_zero_iff 1 1).mp (by rw [cfg.h11]; decide)
                rw [show A' p 1 = A.binPivot 1 q p 1 from rfl,
                  binPivot_apply_ne _ hp_ne1 hq_ne1.symm, hp1, hpq, hA11]
                decide
              let K := .inr 0 :: L.drop 2
              have hK_walk : IsWalk (BipAdj (A'.submatrix Fin.succ Fin.succ)) K := by
                cases hd : L.drop 2 with
                | nil => exact (hdrop2_ne hd).elim
                | cons x xs =>
                  have hx : x = .inl r := by
                    have h1 : (L.drop 2)[0]'(by simp; omega) = L[2]'(by omega) := by simp
                    simp only [hd, List.getElem_cons_zero] at h1
                    exact h1.trans hL2
                  subst hx
                  rw [show K = .inr 0 :: .inl r :: xs from by simp [K, hd]]
                  exact ⟨hnew_edge, hd ▸ htail_walk⟩
              have hK_last : K.getLast? = L.getLast? := by
                rw [show K = .inr 0 :: L.drop 2 from rfl,
                  List.getLast?_cons_of_ne_nil hdrop2_ne, List.getLast?_drop,
                  ite_eq_right (by omega)]
              exact hno_short (.trans heq (.pivot A 1 q h1q)) cfg' K hK_walk
                (by simp [K]; omega) (Or.inr rfl) (hK_last ▸ hlast)
            -- Subcase 3: B p 0 ≠ 0 and B 0 q ≠ 0 => swapping (1 ↔ p) and (1 ↔ q) shortens walk by 2
            have h1q_pm : cfg.B 1 q = 1 ∨ cfg.B 1 q = -1 :=
              mul_self_eq_one_iff.mp (cfg.hSign.1.sq_eq_one_of_ne_zero hB1q_ne)
            have hpq_pm : cfg.B p q = 1 ∨ cfg.B p q = -1 :=
              mul_self_eq_one_iff.mp (cfg.hSign.1.sq_eq_one_of_ne_zero hBpq_ne)
            have h0q_pm : cfg.B 0 q = 1 ∨ cfg.B 0 q = -1 :=
              mul_self_eq_one_iff.mp (cfg.hSign.1.sq_eq_one_of_ne_zero hB0q)
            have hp0_pm : cfg.B p 0 = 1 ∨ cfg.B p 0 = -1 :=
              mul_self_eq_one_iff.mp (cfg.hSign.1.sq_eq_one_of_ne_zero hBp0)
            have h2col := (isTotallyUnimodular_iff _).mp cfg.hColTU 2 ![0, 1] ![0, c]
            rw [det_fin_two, mem_signRange_iff] at h2col
            simp only [submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
              Fin.succ_zero_eq_one, cfg.h01, cfg.h11] at h2col
            have h0q_eq : cfg.B 0 q = cfg.B 1 q := by
              rcases h1q_pm with h1 | h1 <;> rcases h0q_pm with h2 | h2 <;>
                simp [q, h1, h2] at h2col ⊢
            have h2row := (isTotallyUnimodular_iff _).mp cfg.hRowTU 2 ![0, r] ![0, q]
            rw [det_fin_two, mem_signRange_iff] at h2row
            simp only [submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
              Fin.succ_zero_eq_one, cfg.h10] at h2row
            have hpq_eq : cfg.B p q = cfg.B 1 q * cfg.B p 0 := by
              rcases h1q_pm with h1 | h1 <;> rcases hpq_pm with h2 | h2 <;>
                rcases hp0_pm with h3 | h3 <;> simp [p, q, h1, h2, h3] at h2row ⊢
            let σR : Equiv.Perm (Fin (m + 3)) := Equiv.swap 1 p
            let σC : Equiv.Perm (Fin (n + 3)) := Equiv.swap 1 q
            let σr : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 r
            let σc : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 c
            have hσR_0 : σR 0 = 0 := Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hp_ne0.symm
            have hσC_0 : σC 0 = 0 := Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hq_ne0.symm
            have hσR_1 : σR 1 = p := Equiv.swap_apply_left 1 p
            have hσC_1 : σC 1 = q := Equiv.swap_apply_left 1 q
            have hσR_2 : σR 2 = 2 :=
              Equiv.swap_apply_of_ne_of_ne (fin_one_ne_two_gr m).symm hp_ne2.symm
            have hσC_2 : σC 2 = 2 :=
              Equiv.swap_apply_of_ne_of_ne (fin_one_ne_two_gr n).symm hq_ne2.symm
            have hσR_succ : ∀ i : Fin (m + 2), σR i.succ = (σr i).succ := fun i ↦ by
              by_cases h0 : i = 0
              · subst h0; simp [σR, σr, p]
              · by_cases hr' : i = r
                · subst hr'; simp [σR, σr, p]
                · have h1 : i.succ ≠ 1 := fun h ↦ h0 (Fin.succ_injective _ h)
                  have h2 : i.succ ≠ p := fun h ↦ hr' (Fin.succ_injective _ h)
                  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h0 hr']
            have hσC_succ : ∀ j : Fin (n + 2), σC j.succ = (σc j).succ := fun j ↦ by
              by_cases h0 : j = 0
              · subst h0; simp [σC, σc, q]
              · by_cases hc' : j = c
                · subst hc'; simp [σC, σc, q]
                · have h1 : j.succ ≠ 1 := fun h ↦ h0 (Fin.succ_injective _ h)
                  have h2 : j.succ ≠ q := fun h ↦ hc' (Fin.succ_injective _ h)
                  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h0 hc']
            let A' := A.submatrix σR σC
            let B0 := cfg.B.submatrix σR σC
            let sr : SignType := if cfg.B p 0 = 1 then 1 else -1
            let sc : SignType := if cfg.B 0 q = 1 then 1 else -1
            have hsr_val : (sr : ℤ) = cfg.B p 0 := by
              rcases hp0_pm with h | h <;> simp [sr, h]
            have hsc_val : (sc : ℤ) = cfg.B 0 q := by
              rcases h0q_pm with h | h <;> simp [sc, h]
            let rsc : Fin (m + 3) → SignType := fun i ↦ if i = 1 then sr else 1
            let csc : Fin (n + 3) → SignType := fun j ↦ if j = 1 then sc else 1
            have hrsc_ne : ∀ i, rsc i ≠ 0 := fun i ↦ by dsimp only [rsc, sr]; split_ifs <;> decide
            have hcsc_ne : ∀ j, csc j ≠ 0 := fun j ↦ by dsimp only [csc, sc]; split_ifs <;> decide
            let B' : Matrix (Fin (m + 3)) (Fin (n + 3)) ℤ :=
              of fun i j ↦ (rsc i : ℤ) * B0 i j * (csc j : ℤ)
            have hB0Row : (B0.submatrix Fin.succ id).IsTotallyUnimodular := by
              have hsub : B0.submatrix Fin.succ id =
                  (cfg.B.submatrix Fin.succ id).submatrix σr σC := by
                ext i j; simp [B0, hσR_succ]
              rw [hsub]; exact cfg.hRowTU.submatrix σr σC
            have hB0Col : (B0.submatrix id Fin.succ).IsTotallyUnimodular := by
              have hsub : B0.submatrix id Fin.succ =
                  (cfg.B.submatrix id Fin.succ).submatrix σR σc := by
                ext i j; simp [B0, hσC_succ]
              rw [hsub]; exact cfg.hColTU.submatrix σR σc
            have hrsc0 : (rsc 0 : ℤ) = 1 := by simp [rsc]
            have hrsc1 : (rsc 1 : ℤ) = cfg.B p 0 := by simp [rsc, hsr_val]
            have hrsc2 : (rsc 2 : ℤ) = 1 := by simp [rsc, (fin_one_ne_two_gr m).symm]
            have hcsc0 : (csc 0 : ℤ) = 1 := by simp [csc]
            have hcsc1 : (csc 1 : ℤ) = cfg.B 0 q := by simp [csc, hsc_val]
            have hcsc2 : (csc 2 : ℤ) = 1 := by simp [csc, (fin_one_ne_two_gr n).symm]
            have hB'11 : B' 1 1 = 1 := by
              simp only [B', B0, of_apply, submatrix_apply, hrsc1, hcsc1, hσR_1, hσC_1]
              rw [hpq_eq, h0q_eq]
              rcases h1q_pm with h1 | h1 <;> rcases hp0_pm with h2 | h2 <;> simp [h1, h2]
            have hB'01 : B' 0 1 = 1 := by
              simp only [B', B0, of_apply, submatrix_apply, hrsc0, hcsc1, hσR_0, hσC_1, one_mul]
              exact cfg.hSign.1.sq_eq_one_of_ne_zero hB0q
            have hB'10 : B' 1 0 = 1 := by
              simp only [B', B0, of_apply, submatrix_apply, hrsc1, hcsc0, hσR_1, hσC_0, mul_one]
              exact cfg.hSign.1.sq_eq_one_of_ne_zero hBp0
            let cfg' : ZeroCornerConfig A' :=
              ⟨B', (cfg.hSign.submatrix σR σC).mul_row_col_sign rsc csc hrsc_ne hcsc_ne,
                hB0Row.mul_row_col_sign (fun i ↦ rsc i.succ) csc,
                hB0Col.mul_row_col_sign rsc (fun j ↦ csc j.succ),
                by simp [B', B0, hrsc0, hcsc0, hσR_0, hσC_0, cfg.h00],
                hB'01,
                by simp [B', B0, hrsc0, hcsc2, hσR_0, hσC_2, cfg.h02],
                hB'10, hB'11,
                by simp [B', B0, hrsc1, hcsc2, hσR_1, hσC_2, hBp2],
                by simp [B', B0, hrsc2, hcsc0, hσR_2, hσC_0, cfg.h20],
                by simp [B', B0, hrsc2, hcsc1, hσR_2, hσC_1, hB2q],
                by simp [B', B0, hrsc2, hcsc2, hσR_2, hσC_2, cfg.h22]⟩
            let K := (L.drop 2).map (Sum.map σr.symm σc.symm)
            have hK_walk : IsWalk (BipAdj (A'.submatrix Fin.succ Fin.succ)) K := by
              have hsub : A'.submatrix Fin.succ Fin.succ = D.submatrix σr σc := by
                ext i j; simp [A', D, hσR_succ, hσC_succ]
              rw [hsub]
              exact isWalk_map_perm σr σc (isWalk_drop 2 L hW)
            have hK_head : K.head? = some (.inl 0) := by
              rw [show K = (L.drop 2).map (Sum.map σr.symm σc.symm) from rfl,
                List.head?_map, List.head?_drop, List.getElem?_eq_getElem (by omega), hL2]
              simp [σr]
            have hK_last : K.getLast? = some (.inl 1) ∨ K.getLast? = some (.inr 1) := by
              rw [show K = (L.drop 2).map (Sum.map σr.symm σc.symm) from rfl,
                List.getLast?_map, List.getLast?_drop, ite_eq_right (by omega)]
              have hσr1 : σr.symm 1 = 1 := by
                rw [Equiv.symm_swap]
                exact Equiv.swap_apply_of_ne_of_ne
                  (fun h ↦ by simpa using congrArg Fin.val h) hr1.symm
              have hσc1 : σc.symm 1 = 1 := by
                rw [Equiv.symm_swap]
                exact Equiv.swap_apply_of_ne_of_ne
                  (fun h ↦ by simpa using congrArg Fin.val h) hc1.symm
              rcases hlast with hl | hl <;> simp [hl, hσr1, hσc1]
            exact hno_short (.trans heq (.reindex A σR σC)) cfg' K hK_walk
              (by simp [K]; omega) (Or.inl hK_head) hK_last

/-- **Gerards's Excluded-Minor Theorem for Regular Binary Matrices**: every binary matrix `A`
either admits a totally unimodular signing (`A.IsRegularBinary`) or contains the `3 × 4` Fano block
`fanoBlock` as a binary matrix minor (`IsBinaryMatrixMinor fanoBlock A`). -/
theorem isRegularBinary_or_fanoBlock_minor {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    A.IsRegularBinary ∨ IsBinaryMatrixMinor fanoBlock A := by
  classical
  suffices h : ∀ (N : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)),
      m + n = N → A.IsRegularBinary ∨ IsBinaryMatrixMinor fanoBlock A from h (m + n) A rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m n A hsz
    by_cases hreg : A.IsRegularBinary
    · exact Or.inl hreg
    right
    by_cases hprop : ∃ (m' n' : ℕ) (A' : Matrix (Fin m') (Fin n') (ZMod 2)),
        IsBinaryMatrixMinor A' A ∧ m' + n' < m + n ∧ ¬ A'.IsRegularBinary
    · obtain ⟨m', n', A', hminor, hlt, hnotreg⟩ := hprop
      rcases ih (m' + n') (by omega) A' rfl with hreg' | hfano'
      · exact (hnotreg hreg').elim
      · exact .trans hfano' hminor
    · push Not at hprop
      have hmin : IsMinimalNonRegular A := ⟨hreg, fun A' hminor hlt ↦ hprop _ _ A' hminor hlt⟩
      exact fanoBlock_minor_of_isMinimalNonRegular hmin

end GerardsMain

end Matrix
