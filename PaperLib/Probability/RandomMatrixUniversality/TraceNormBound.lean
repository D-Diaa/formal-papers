/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Sym.Sym2
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Independence.Integration

/-!
# Spectral-Norm Bounds via Discovery-Tree Trace Moments

Pure-proof development under standard Lean axioms of even-moment trace bounds and spectral-norm
upper tail bounds for real symmetric random matrices with mutually independent, centered
upper-triangular entries, via closed-walk trace expansion, four-tag discovery-tree geodesic
counting, and Markov's inequality.

## Main definitions

- `PaperLib.ProbabilityTheory.survivingWalks`: length-`2 * k` closed walks on `Fin N` visiting `t`
  distinct vertices in which every traversed undirected `Sym2 (Fin N)` edge is used at least twice.

## Main results

- `PaperLib.ProbabilityTheory.l2_opNorm_pow_two_mul_le_trace_pow_re`:
  `‖A‖ ^ (2 * k) ≤ ((A ^ (2 * k)).trace).re` for Hermitian `A : Matrix ι ι ℂ` (`Nonempty ι`).
- `PaperLib.ProbabilityTheory.trace_pow_eq_sum_closedWalks`: expansion of `(A ^ m).trace` (`1 ≤ m`)
  over closed walks `w : Fin m → ι` for any commutative semiring `R`.
- `PaperLib.ProbabilityTheory.mem_survivingWalks_iff`,
  `PaperLib.ProbabilityTheory.card_survivingWalks_le`: membership characterization and
  discovery-tree counting bound `#(survivingWalks N k t) ≤ 16 ^ k * N ^ t * (2 * k) ^ (2 * g)`.
- `PaperLib.ProbabilityTheory.integral_trace_pow_two_mul_re_le_of_moments`,
  `PaperLib.ProbabilityTheory.measureReal_l2_opNorm_gt_le_of_moments`: general non-asymptotic
  trace-moment and Markov spectral-norm tail bounds under Bernstein-type entry moment bounds.
- `PaperLib.ProbabilityTheory.integral_trace_pow_two_mul_re_le`: high-moment trace bound for
  bounded real symmetric asymptotic Wigner matrices.
- `PaperLib.ProbabilityTheory.measureReal_l2_opNorm_gt_le_of_tendsto_log_sq`,
  `PaperLib.ProbabilityTheory.measureReal_l2_opNorm_gt_le`: superpolynomial spectral-norm tail
  bounds `P.real {ω | t < ‖H ω‖} ≤ N ^ (-D)` for arbitrary threshold `t > 4 √c₂`.

## References

- Z. Füredi and J. Komlós, *The eigenvalues of random symmetric matrices*, Combinatorica 1 (1981),
  233--241, DOI:10.1007/BF02579329.
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2009, DOI:10.1017/CBO9780511801334.
- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics, vol. 132, American
  Mathematical Society, 2012, DOI:10.1090/gsm/132.
-/

noncomputable section

open Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator

namespace PaperLib.ProbabilityTheory

/-! ### Spectral trace bound and closed-walk expansion -/

private lemma l2_opNorm_eq_norm_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ‖A‖ = ‖hA.eigenvalues‖ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal, Pi.norm_def, Pi.norm_def]
  congr 1; refine Finset.sup_congr rfl fun i _ ↦ ?_
  change ‖((hA.eigenvalues i : ℝ) : ℂ)‖₊ = ‖hA.eigenvalues i‖₊
  exact Complex.nnNorm_real (hA.eigenvalues i)
private lemma re_trace_pow_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (m : ℕ) :
    ((A ^ m).trace).re = ∑ i : ι, (hA.eigenvalues i) ^ m := by
  have hpow : A ^ m = (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary)
      (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues ^ m)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_pow, Matrix.diagonal_pow]
  have htr : (A ^ m).trace = ∑ i : ι, ((hA.eigenvalues i : ℂ) ^ m) := by
    rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
    simp [Function.comp]
  simpa [Complex.re_sum, ← Complex.ofReal_pow] using congr_arg Complex.re htr

/-- For any complex Hermitian matrix on a nonempty finite index type `ι` and any `k : ℕ`, the
`(2 * k)`-th power of its Euclidean operator norm is bounded above by `((A ^ (2 * k)).trace).re`. -/
public theorem l2_opNorm_pow_two_mul_le_trace_pow_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {k : ℕ} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ‖A‖ ^ (2 * k) ≤ ((A ^ (2 * k)).trace).re := by
  rw [re_trace_pow_eq_sum_eigenvalues hA (2 * k), l2_opNorm_eq_norm_eigenvalues hA]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i ↦ |hA.eigenvalues i|) Finset.univ_nonempty
  have hnorm_le : ‖hA.eigenvalues‖ ≤ |hA.eigenvalues i₀| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ by
      rw [Real.norm_eq_abs]; exact hi₀ i (Finset.mem_univ i)
  have hpow : ‖hA.eigenvalues‖ ^ (2 * k) ≤ (hA.eigenvalues i₀) ^ (2 * k) :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm_le (2 * k)).trans_eq
      (by rw [pow_mul, sq_abs, ← pow_mul])
  exact hpow.trans (Finset.single_le_sum (f := fun i : ι ↦ (hA.eigenvalues i) ^ (2 * k))
    (fun i _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k) (Finset.mem_univ i₀))

private def cyclicNext {m : ℕ} (s : Fin m) : Fin m :=
  ⟨(s.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos s).ne')⟩
private lemma matrix_pow_apply_eq_sum_paths {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A : Matrix ι ι R) :
    ∀ (m : ℕ) (a b : ι), (A ^ (m + 1)) a b = ∑ f : Fin m → ι, ∏ s : Fin (m + 1),
      A (Fin.cons (α := fun _ ↦ ι) a f s) (Fin.snoc (α := fun _ ↦ ι) f b s)
  | 0, a, b => by
    rw [pow_one, Fintype.sum_unique, Fin.prod_univ_one, Fin.cons_zero,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last (α := fun _ ↦ ι)]
  | m + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]; simp_rw [matrix_pow_apply_eq_sum_paths A m a _]
    have hpull : ∑ c : ι, (∑ f : Fin m → ι, ∏ s : Fin (m + 1),
          A (Fin.cons (α := fun _ ↦ ι) a f s) (Fin.snoc (α := fun _ ↦ ι) f c s)) * A c b =
        ∑ p : (Fin m → ι) × ι, (∏ s : Fin (m + 1), A (Fin.cons (α := fun _ ↦ ι) a p.1 s)
            (Fin.snoc (α := fun _ ↦ ι) p.1 p.2 s)) * A p.2 b := by
      rw [Fintype.sum_prod_type_right]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    rw [hpull]
    let e : ((Fin m → ι) × ι) ≃ (Fin (m + 1) → ι) :=
      ⟨fun p ↦ Fin.snoc (α := fun _ ↦ ι) p.1 p.2, fun g ↦ (Fin.init g, g (Fin.last m)),
       fun ⟨f, c⟩ ↦ Prod.ext (Fin.init_snoc (α := fun _ ↦ ι) c f)
         (Fin.snoc_last (α := fun _ ↦ ι) c f), Fin.snoc_init_self⟩
    refine Fintype.sum_equiv e _ _ fun ⟨f, c⟩ ↦ ?_
    change (∏ s : Fin (m + 1), A (Fin.cons (α := fun _ ↦ ι) a f s)
        (Fin.snoc (α := fun _ ↦ ι) f c s)) * A c b = ∏ s : Fin (m + 2),
      A (Fin.cons (α := fun _ ↦ ι) a (Fin.snoc (α := fun _ ↦ ι) f c) s)
        (Fin.snoc (α := fun _ ↦ ι) (Fin.snoc (α := fun _ ↦ ι) f c) b s)
    symm; rw [Fin.prod_univ_castSucc, Fin.snoc_last (α := fun _ ↦ ι),
      show Fin.last (m + 1) = (Fin.last m).succ from rfl, Fin.cons_succ,
      Fin.snoc_last (α := fun _ ↦ ι)]
    refine congrArg (· * A c b) (Finset.prod_congr rfl fun s _ ↦ ?_)
    rw [Fin.snoc_castSucc (α := fun _ ↦ ι)]
    refine congrArg (A · (Fin.snoc (α := fun _ ↦ ι) f c s)) (Fin.cases (by simp) (fun i ↦ ?_) s)
    rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc (α := fun _ ↦ ι)]

/-- Expansion of `Tr(A ^ m)` (`m ≥ 1`) for a square matrix `A : Matrix ι ι R` over a commutative
semiring `R` as a sum over all closed walks `w : Fin m → ι`. -/
public theorem trace_pow_eq_sum_closedWalks {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] {m : ℕ} (hm : 1 ≤ m) (A : Matrix ι ι R) :
    (A ^ m).trace =
      ∑ w : Fin m → ι, ∏ s : Fin m, A (w s) (w ⟨(s.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [Matrix.trace]; simp_rw [Matrix.diag_apply, matrix_pow_apply_eq_sum_paths A r]
  rw [← Fintype.sum_prod_type (fun p : ι × (Fin r → ι) ↦ ∏ s : Fin (r + 1),
    A (Fin.cons (α := fun _ ↦ ι) p.1 p.2 s) (Fin.snoc (α := fun _ ↦ ι) p.2 p.1 s))]
  let e : (ι × (Fin r → ι)) ≃ (Fin (r + 1) → ι) :=
    ⟨fun p ↦ Fin.cons (α := fun _ ↦ ι) p.1 p.2, fun w ↦ (w 0, Fin.tail w),
     fun ⟨a, f⟩ ↦ Prod.ext (Fin.cons_zero (α := fun _ ↦ ι) a f)
       (Fin.tail_cons (α := fun _ ↦ ι) a f), Fin.cons_self_tail⟩
  refine Fintype.sum_equiv e _ _ fun ⟨a, f⟩ ↦ Finset.prod_congr rfl fun s _ ↦ ?_
  change A (Fin.cons (α := fun _ ↦ ι) a f s) (Fin.snoc (α := fun _ ↦ ι) f a s) =
    A (Fin.cons (α := fun _ ↦ ι) a f s) (Fin.cons (α := fun _ ↦ ι) a f (cyclicNext s))
  refine congrArg (A (Fin.cons (α := fun _ ↦ ι) a f s)) (Fin.lastCases ?_ (fun i ↦ ?_) s)
  · rw [Fin.snoc_last (α := fun _ ↦ ι), show cyclicNext (Fin.last r) = 0 by
      ext; simp [cyclicNext, Fin.val_last, Nat.mod_self], Fin.cons_zero]
  · rw [Fin.snoc_castSucc (α := fun _ ↦ ι), show cyclicNext i.castSucc = i.succ by
      ext; simp only [cyclicNext, Fin.val_castSucc, Fin.val_succ]
      exact Nat.mod_eq_of_lt (by omega), Fin.cons_succ]

/-! ### Canonical edges, surviving walks, and discovery-tree definitions -/

private def canonEdge {N : ℕ} (u v : Fin N) : {ij : Fin N × Fin N // ij.1 ≤ ij.2} :=
  if h : u ≤ v then ⟨(u, v), h⟩ else ⟨(v, u), le_of_not_ge h⟩
private lemma canonEdge_comm {N : ℕ} (u v : Fin N) : canonEdge u v = canonEdge v u := by
  by_cases h : u ≤ v <;> by_cases h' : v ≤ u
  · have : u = v := le_antisymm h h'; subst this; rfl
  · simp [canonEdge, h, h']
  · simp [canonEdge, h, h']
  · exact absurd (le_total u v) (by tauto)
private def walkUsedEdges {N m : ℕ} (w : Fin m → Fin N) :
    Finset {ij : Fin N × Fin N // ij.1 ≤ ij.2} :=
  Finset.univ.image fun s : Fin m ↦ canonEdge (w s) (w (cyclicNext s))
private def walkEdgeMult {N m : ℕ} (w : Fin m → Fin N)
    (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : ℕ :=
  (Finset.univ.filter fun s : Fin m ↦ canonEdge (w s) (w (cyclicNext s)) = e).card

/-- Closed walks of length `2 * k` on `Fin N` with exactly `t` distinct vertices where every
traversed undirected `Sym2 (Fin N)` edge is used at least twice. -/
public def survivingWalks (N k t : ℕ) : Finset (Fin (2 * k) → Fin N) :=
  Finset.univ.filter fun w ↦ (Finset.univ.image w).card = t ∧ ∀ s : Fin (2 * k),
    2 ≤ (Finset.univ.filter fun r : Fin (2 * k) ↦
      s(w r, w ⟨(r.1 + 1) % (2 * k), Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos r).ne')⟩) =
      s(w s, w ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos s).ne')⟩)).card

/-- Membership characterization of `PaperLib.ProbabilityTheory.survivingWalks` via visited vertex
cardinality and undirected `Sym2 (Fin N)` edge traversal multiplicities. -/
public theorem mem_survivingWalks_iff {N k t : ℕ} {w : Fin (2 * k) → Fin N} :
    w ∈ survivingWalks N k t ↔ (Finset.univ.image w).card = t ∧ ∀ s : Fin (2 * k),
      2 ≤ (Finset.univ.filter fun r : Fin (2 * k) ↦
        s(w r, w ⟨(r.1 + 1) % (2 * k), Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos r).ne')⟩) =
        s(w s, w ⟨(s.1 + 1) % (2 * k),
          Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos s).ne')⟩)).card := by
  simp [survivingWalks]

private lemma sum_walkEdgeMult {N m : ℕ} (w : Fin m → Fin N) :
    ∑ e ∈ walkUsedEdges w, walkEdgeMult w e = m := by
  simp_rw [walkEdgeMult, walkUsedEdges]
  rw [← Finset.card_eq_sum_card_image (f := fun s : Fin m ↦ canonEdge (w s) (w (cyclicNext s)))
    Finset.univ, Finset.card_univ, Fintype.card_fin]
private def firstPos {N m : ℕ} (w : Fin m → Fin N) (x : Fin N) : ℕ :=
  if h : (Finset.univ.filter fun s : Fin m ↦ w s = x).Nonempty then
    ((Finset.univ.filter fun s : Fin m ↦ w s = x).min' h).1 else m
private lemma firstPos_lt {N m : ℕ} (w : Fin m → Fin N) {x : Fin N}
    (hx : x ∈ Finset.univ.image w) : firstPos w x < m := by
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hx
  have hne : (Finset.univ.filter fun r : Fin m ↦ w r = x).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  simp only [firstPos, hne, ↓reduceDIte]
  exact ((Finset.univ.filter fun r : Fin m ↦ w r = x).min' hne).2
private lemma firstPos_apply {N m : ℕ} (w : Fin m → Fin N) {x : Fin N}
    (hx : x ∈ Finset.univ.image w) : w ⟨firstPos w x, firstPos_lt w hx⟩ = x := by
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hx
  have hne : (Finset.univ.filter fun r : Fin m ↦ w r = x).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  convert (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2 using 2; ext; simp [firstPos, hne]
private lemma firstPos_le {N m : ℕ} (w : Fin m → Fin N) (s : Fin m) :
    firstPos w (w s) ≤ s.1 := by
  have hne : (Finset.univ.filter fun r : Fin m ↦ w r = w s).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  simp only [firstPos, hne, ↓reduceDIte]
  exact Finset.min'_le (Finset.univ.filter fun r : Fin m ↦ w r = w s) s
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
private lemma firstPos_injOn {N m : ℕ} (w : Fin m → Fin N) :
    Set.InjOn (firstPos w) (Finset.univ.image w : Set (Fin N)) := fun x hx y hy hxy ↦ by
  rw [← firstPos_apply w hx, ← firstPos_apply w hy]; congr 1; exact Fin.ext hxy
private lemma canonEdge_eq_iff {M : ℕ} (a b c d : Fin M) :
    canonEdge a b = canonEdge c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases h1 : a ≤ b <;> by_cases h2 : c ≤ d <;>
    simp only [canonEdge, h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
  · exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h, h'⟩ ↦ by
      subst h h'; exact ⟨le_antisymm h1 h2, (le_antisymm h1 h2).symm⟩⟩
  · exact ⟨fun ⟨h, h'⟩ ↦ Or.inr ⟨h, h'⟩, fun h ↦ h.elim
      (fun ⟨h, h'⟩ ↦ by subst h h'; exact absurd h1 h2) id⟩
  · exact ⟨fun ⟨h, h'⟩ ↦ Or.inr ⟨h', h⟩, fun h ↦ h.elim
      (fun ⟨h, h'⟩ ↦ by subst h h'; exact absurd h2 h1) fun ⟨h, h'⟩ ↦ ⟨h', h⟩⟩
  · exact ⟨fun ⟨h, h'⟩ ↦ Or.inl ⟨h', h⟩, fun h ↦ h.elim (fun ⟨h, h'⟩ ↦ ⟨h', h⟩)
      fun ⟨h, h'⟩ ↦ by subst h h'; exact ⟨le_antisymm (le_of_not_ge h1) (le_of_not_ge h2),
        le_antisymm (le_of_not_ge h2) (le_of_not_ge h1)⟩⟩
private lemma sym2_eq_iff_canonEdge {M : ℕ} (a b c d : Fin M) :
    s(a, b) = s(c, d) ↔ canonEdge a b = canonEdge c d :=
  Sym2.eq_iff.trans (canonEdge_eq_iff a b c d).symm
private lemma mem_survivingWalks_iff_canonEdge {N k t : ℕ} {w : Fin (2 * k) → Fin N} :
    w ∈ survivingWalks N k t ↔
      (Finset.univ.image w).card = t ∧ ∀ e ∈ walkUsedEdges w, 2 ≤ walkEdgeMult w e := by
  rw [mem_survivingWalks_iff]
  refine and_congr_right fun _ ↦ ⟨fun h e he ↦ ?_, fun h s ↦ ?_⟩
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    simpa only [walkEdgeMult, cyclicNext, ← sym2_eq_iff_canonEdge] using h s
  · simpa only [walkEdgeMult, cyclicNext, ← sym2_eq_iff_canonEdge] using
      h (canonEdge (w s) (w (cyclicNext s))) (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
private lemma card_vertices_sub_one_le_card_edges {N m : ℕ} (hm : 1 ≤ m) (w : Fin m → Fin N) :
    (Finset.univ.image w).card - 1 ≤ (walkUsedEdges w).card := by
  let V := Finset.univ.image w; let v0 : Fin N := w ⟨0, by omega⟩
  have hv0 : v0 ∈ V := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hfp_pos (x : Fin N) (hx : x ∈ V.erase v0) : 0 < firstPos w x := by
    by_contra h0; push Not at h0
    have h1 := firstPos_apply w (Finset.mem_erase.mp hx).2
    simp only [Nat.eq_zero_of_le_zero h0] at h1; exact (Finset.mem_erase.mp hx).1 h1.symm
  let discEdge : Fin N → {ij : Fin N × Fin N // ij.1 ≤ ij.2} := fun x ↦
    if hx : x ∈ V.erase v0 then
      let s : Fin m := ⟨firstPos w x - 1,
        by have := firstPos_lt w (Finset.mem_erase.mp hx).2; omega⟩
      canonEdge (w s) (w (cyclicNext s))
    else canonEdge v0 v0
  have hinj : Set.InjOn discEdge (V.erase v0 : Set (Fin N)) := fun x hx y hy hxy ↦ by
    simp only [Finset.mem_coe] at hx hy; simp only [discEdge, hx, hy, ↓reduceDIte] at hxy
    have hxV := (Finset.mem_erase.mp hx).2; have hyV := (Finset.mem_erase.mp hy).2
    have hpx := hfp_pos x hx; have hpy := hfp_pos y hy
    have hltx := firstPos_lt w hxV; have hlty := firstPos_lt w hyV
    let sx : Fin m := ⟨firstPos w x - 1, by omega⟩; let sy : Fin m := ⟨firstPos w y - 1, by omega⟩
    have hnx : w (cyclicNext sx) = x := by
      rw [show cyclicNext sx = ⟨firstPos w x, hltx⟩ by
        ext; simp only [cyclicNext, sx]; rw [Nat.sub_add_cancel hpx, Nat.mod_eq_of_lt hltx]]
      exact firstPos_apply w hxV
    have hny : w (cyclicNext sy) = y := by
      rw [show cyclicNext sy = ⟨firstPos w y, hlty⟩ by
        ext; simp only [cyclicNext, sy]; rw [Nat.sub_add_cancel hpy, Nat.mod_eq_of_lt hlty]]
      exact firstPos_apply w hyV
    change canonEdge (w sx) (w (cyclicNext sx)) = canonEdge (w sy) (w (cyclicNext sy)) at hxy
    rw [hnx, hny, canonEdge_eq_iff] at hxy
    have h1 : firstPos w (w sx) ≤ firstPos w x - 1 := firstPos_le w sx
    have h2 : firstPos w (w sy) ≤ firstPos w y - 1 := firstPos_le w sy
    rcases hxy with ⟨_, h⟩ | ⟨hxy1, hxy2⟩
    · exact h
    · rw [hxy1] at h1; rw [← hxy2] at h2; omega
  calc V.card - 1 = (V.erase v0).card := (Finset.card_erase_of_mem hv0).symm
    _ = ((V.erase v0).image discEdge).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (walkUsedEdges w).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun x hx ↦ by
        simp only [discEdge, hx, ↓reduceDIte, walkUsedEdges]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
private lemma par_iter_le {t : ℕ} (ht : 1 ≤ t) (par : Fin t → Fin t)
    (hpar_lt : ∀ a : Fin t, 0 < a.1 → par a < a) (hpar_zero : par ⟨0, ht⟩ = ⟨0, ht⟩)
    (n : ℕ) (x : Fin t) : par^[n] x ≤ x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h0 : 0 < (par^[n] x).1
    · exact (hpar_lt _ h0).le.trans ih
    · rw [show par^[n] x = ⟨0, ht⟩ from Fin.ext (by dsimp; omega), hpar_zero]; exact Nat.zero_le _
private lemma par_iter_eq_zero {t : ℕ} (ht : 1 ≤ t) (par : Fin t → Fin t)
    (hpar_lt : ∀ a : Fin t, 0 < a.1 → par a < a) (hpar_zero : par ⟨0, ht⟩ = ⟨0, ht⟩) :
    ∀ (n : ℕ) (x : Fin t), x.1 ≤ n → par^[n] x = ⟨0, ht⟩
  | 0, x, hx => Fin.ext (by dsimp; omega)
  | n + 1, x, hx => by
    rw [Function.iterate_succ_apply]
    by_cases h0 : 0 < x.1
    · exact par_iter_eq_zero ht par hpar_lt hpar_zero n (par x)
        (Nat.le_of_lt_succ (lt_of_lt_of_le (hpar_lt x h0) hx))
    · rw [show x = ⟨0, ht⟩ from Fin.ext (by dsimp; omega), hpar_zero]
      exact par_iter_eq_zero ht par hpar_lt hpar_zero n ⟨0, ht⟩ (Nat.zero_le _)
private lemma tree_parent_leaf_bound {t : ℕ} (ht : 1 ≤ t) (par : Fin t → Fin t)
    (hpar_lt : ∀ a : Fin t, 0 < a.1 → par a < a) (hpar_zero : par ⟨0, ht⟩ = ⟨0, ht⟩)
    (R : Finset (Fin t)) :
    let U := Finset.univ.filter fun z : Fin t ↦ ∃ x ∈ R, ∃ n : Fin (t + 1), par^[n.1] x = z
    let C (u : Fin t) := (U.erase ⟨0, ht⟩).filter fun w ↦ par w = u
    ∑ u ∈ U.filter (fun u ↦ 0 < (C u).card), ((C u).card - 1) ≤ R.card := by
  intro U C
  have hiter_ge (n : ℕ) (x : Fin t) (hn : t ≤ n) : par^[n] x = ⟨0, ht⟩ :=
    par_iter_eq_zero ht par hpar_lt hpar_zero n x (le_trans (Nat.le_of_lt x.2) hn)
  have hisAnc_step {v x : Fin t} (h : ∃ n : Fin (t + 1), par^[n.1] x = v) :
      ∃ n : Fin (t + 1), par^[n.1] x = par v := by
    obtain ⟨⟨n, hn⟩, hnx⟩ := h
    by_cases h0 : 0 < v.1
    · by_cases hnt : n < t
      · exact ⟨⟨n + 1, by omega⟩, by rw [Function.iterate_succ_apply', hnx]⟩
      · have hn_eq : n = t := by omega
        dsimp only at hnx; rw [hn_eq, hiter_ge t x le_rfl] at hnx
        have : (0 : ℕ) = v.1 := congr_arg Fin.val hnx; omega
    · rw [show v = ⟨0, ht⟩ from Fin.ext (by dsimp; omega), hpar_zero]
      exact ⟨⟨t, by omega⟩, hiter_ge t x le_rfl⟩
  by_cases hR : R = ∅
  · have hU : U = ∅ := by simp [U, hR]
    simp [hU]
  · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hR
    have h0U : (⟨0, ht⟩ : Fin t) ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x0, hx0, ⟨t, by omega⟩, hiter_ge t x0 le_rfl⟩
    have hsum_C : ∑ u ∈ U, (C u).card = U.card - 1 := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := par) (s := U.erase ⟨0, ht⟩) (t := U)
        fun w hw ↦ by
          obtain ⟨_, x, hxR, hanc⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hw).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxR, hisAnc_step hanc⟩
      rw [Finset.card_erase_of_mem h0U] at h1; exact h1.symm
    let I := U.filter fun u ↦ 0 < (C u).card; let L := U.filter fun u ↦ (C u).card = 0
    have hL_sub : L ⊆ R := fun u hu ↦ by
      have hCu : (C u).card = 0 := (Finset.mem_filter.mp hu).2
      obtain ⟨_, x, hxR, ⟨n, hn⟩, hnx⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
      have hQ : ∃ m, m ≤ t ∧ par^[m] x = u := ⟨n, by omega, hnx⟩
      let m₀ := Nat.find hQ; have hm₀ : m₀ ≤ t ∧ par^[m₀] x = u := Nat.find_spec hQ
      by_cases hm0 : m₀ = 0
      · rw [hm0] at hm₀; simp only [Function.iterate_zero, id_eq] at hm₀; rwa [← hm₀.2]
      · let w : Fin t := par^[m₀ - 1] x
        have hw_par : par w = u := by
          dsimp only [w]
          rw [← Function.iterate_succ_apply' par (m₀ - 1) x, show (m₀ - 1).succ = m₀ by omega]
          exact hm₀.2
        have hw_ne0 : w ≠ ⟨0, ht⟩ := fun h0 ↦ Nat.find_min hQ (by omega : m₀ - 1 < m₀)
          ⟨by omega, by rw [← hw_par, h0, hpar_zero]; exact h0⟩
        have hpos : 0 < (C u).card := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hw_ne0, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, x, hxR, ⟨m₀ - 1, by omega⟩, rfl⟩⟩, hw_par⟩⟩
        omega
    have hUI_L : I.card + L.card = U.card := by
      simpa only [I, L, not_lt, Nat.le_zero] using
        Finset.card_filter_add_card_filter_not (s := U) (p := fun u ↦ 0 < (C u).card)
    have hsum_I : ∑ u ∈ I, (C u).card = ∑ u ∈ U, (C u).card :=
      Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot ↦ by
        simp only [I, Finset.mem_filter, hu, true_and, not_lt, Nat.le_zero] at hnot; exact hnot
    have hsub_sum : ∑ u ∈ I, ((C u).card - 1) + I.card = ∑ u ∈ I, (C u).card := by
      rw [show I.card = ∑ _u ∈ I, 1 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (Finset.mem_filter.mp hu).2
    have hL_le := Finset.card_le_card hL_sub
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨⟨0, ht⟩, h0U⟩
    change ∑ u ∈ I, ((C u).card - 1) ≤ R.card; omega

/-! ### Discovery-tree geodesic encoding for `survivingWalks` (tags in `Fin 4`) -/

section WalkEncoding
-- Step tags in `Fin 4`: `0 = first`, `1 = secondDown`, `2 = secondUp`, `3 = excess`.

private structure WalkTree (N k t : ℕ) where
  ht1 : 1 ≤ t
  w : Fin (2 * k) → Fin N
  hw : (Finset.univ.image w).card = t

namespace WalkTree
variable {N k t : ℕ} (d : WalkTree N k t)

private def first : Finset ℕ := (Finset.univ.image d.w).image (firstPos d.w)
private def iso : Fin t ≃o d.first :=
  d.first.orderIsoOfFin ((Finset.card_image_of_injOn (firstPos_injOn d.w)).trans d.hw)
private lemma iso_lt (a : Fin t) : (d.iso a).1 < 2 * k := by
  obtain ⟨x, hxV, hxa⟩ := Finset.mem_image.mp (d.iso a).2; rw [← hxa]; exact firstPos_lt d.w hxV
private def lab : Fin t → Fin N := fun a ↦ d.w ⟨(d.iso a).1, d.iso_lt a⟩
private def path : Fin (2 * k + 1) → Fin t := fun s ↦
  if hs : s.1 < 2 * k then d.iso.symm ⟨firstPos d.w (d.w ⟨s.1, hs⟩),
    Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨⟨s.1, hs⟩, Finset.mem_univ _, rfl⟩, rfl⟩⟩
  else ⟨0, d.ht1⟩
private def par (a : Fin t) : Fin t :=
  if 0 < a.1 then d.path ⟨(d.iso a).1 - 1, by have := d.iso_lt a; omega⟩ else ⟨0, d.ht1⟩
private def edge (s : Fin (2 * k)) : {ij : Fin t × Fin t // ij.1 ≤ ij.2} :=
  canonEdge (d.path ⟨s.1, by omega⟩) (d.path ⟨s.1 + 1, by omega⟩)
private def prev (s : Fin (2 * k)) : ℕ :=
  (Finset.univ.filter fun r : Fin (2 * k) ↦ r.1 < s.1 ∧ d.edge r = d.edge s).card
private abbrev tree (u v : Fin t) : Prop := (0 < v.1 ∧ d.par v = u) ∨ (0 < u.1 ∧ d.par u = v)
private def tag (s : Fin (2 * k)) : Fin 4 :=
  let u := d.path ⟨s.1, by omega⟩; let v := d.path ⟨s.1 + 1, by omega⟩
  if d.tree u v then
    if d.prev s = 0 then 0
    else if d.prev s = 1 then if 0 < u.1 ∧ d.par u = v then 1 else 2 else 3
  else 3
private abbrev anc (v x : Fin t) : Prop := ∃ n : Fin (t + 1), d.par^[n.1] x = v
private def closed (s : Fin (2 * k)) : Finset (Fin t) :=
  Finset.univ.filter fun v : Fin t ↦ 0 < v.1 ∧ ∃ r : Fin (2 * k), r.1 < s.1 ∧
    ((d.tag r = 1 ∧ d.path ⟨r.1, by omega⟩ = v) ∨ (d.tag r = 2 ∧ d.path ⟨r.1 + 1, by omega⟩ = v))
private def exTails (s : Fin (2 * k)) : Finset (Fin t) :=
  (Finset.univ.filter fun r : Fin (2 * k) ↦ r.1 < s.1 ∧ d.tag r = 3).image
    fun r : Fin (2 * k) ↦ d.path ⟨r.1, by omega⟩
private def cand (s : Fin (2 * k)) : Finset (Fin t) :=
  Finset.univ.filter fun v : Fin t ↦ 0 < v.1 ∧ d.par v = d.path ⟨s.1, by omega⟩ ∧
    v ∉ d.closed s ∧ ∃ x ∈ d.exTails s, d.anc v x
private def ex : Finset (Fin (2 * k)) := Finset.univ.filter fun s ↦ d.tag s = 3
private def br : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun s ↦ d.tag s = 2 ∧ 2 ≤ (d.cand s).card

private lemma iso_zero (hk : 1 ≤ k) : (d.iso ⟨0, d.ht1⟩).1 = 0 := by
  have h0_mem : 0 ∈ d.first := Finset.mem_image.mpr
    ⟨d.w ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩,
      Nat.eq_zero_of_le_zero (firstPos_le d.w ⟨0, by omega⟩)⟩
  have hle : (d.iso ⟨0, d.ht1⟩).1 ≤ (d.iso (d.iso.symm ⟨0, h0_mem⟩)).1 :=
    d.iso.monotone (Nat.zero_le _)
  simp only [OrderIso.apply_symm_apply] at hle; exact Nat.eq_zero_of_le_zero hle
private lemma lab_path (s : Fin (2 * k)) : d.lab (d.path ⟨s.1, by omega⟩) = d.w s := by
  simp only [lab, path, s.2, ↓reduceDIte, OrderIso.apply_symm_apply]
  exact firstPos_apply d.w (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
private lemma lab_inj : Function.Injective d.lab := fun a b hab ↦ by
  obtain ⟨x, hxV, hxa⟩ := Finset.mem_image.mp (d.iso a).2
  obtain ⟨y, hyV, hyb⟩ := Finset.mem_image.mp (d.iso b).2
  have ha : d.lab a = x := by
    dsimp only [lab]; convert firstPos_apply d.w hxV using 2; exact Fin.ext hxa.symm
  have hb : d.lab b = y := by
    dsimp only [lab]; convert firstPos_apply d.w hyV using 2; exact Fin.ext hyb.symm
  exact d.iso.injective (Subtype.ext (hxa.symm.trans (by rw [← ha, hab, hb, hyb])))
private lemma path_iso (a : Fin t) :
    d.path ⟨(d.iso a).1, by have := d.iso_lt a; omega⟩ = a := by
  have hlt := d.iso_lt a; simp only [path, hlt, ↓reduceDIte]
  apply d.iso.injective; simp only [OrderIso.apply_symm_apply]; apply Subtype.ext
  obtain ⟨x, hxV, hxa⟩ := Finset.mem_image.mp (d.iso a).2
  have hw_eq : d.w ⟨(d.iso a).1, hlt⟩ = x := by
    convert firstPos_apply d.w hxV using 2; exact Fin.ext hxa.symm
  change firstPos d.w (d.w ⟨(d.iso a).1, hlt⟩) = (d.iso a).1; rw [hw_eq]; exact hxa
private lemma path_of_eq {n : ℕ} (hn : n < 2 * k + 1) (a : Fin t) (h : n = (d.iso a).1) :
    d.path ⟨n, hn⟩ = a := by convert d.path_iso a using 2; exact Fin.ext h
private lemma path_zero (hk : 1 ≤ k) : d.path ⟨0, by omega⟩ = ⟨0, d.ht1⟩ := by
  have := d.path_iso ⟨0, d.ht1⟩; simpa [d.iso_zero hk] using this
private lemma path_lt_of_lt_iso (a : Fin t) (r : Fin (2 * k)) (hr : r.1 < (d.iso a).1) :
    d.path ⟨r.1, by omega⟩ < a := by
  rw [← d.iso.lt_iff_lt]; simp only [path, r.2, ↓reduceDIte, OrderIso.apply_symm_apply]
  exact Subtype.mk_lt_mk.mpr (lt_of_le_of_lt (firstPos_le d.w r) hr)
private lemma iso_pos (hk : 1 ≤ k) {a : Fin t} (ha : 0 < a.1) : 0 < (d.iso a).1 := by
  have h1 : (d.iso ⟨0, d.ht1⟩).1 < (d.iso a).1 := d.iso.lt_iff_lt.mpr ha
  have h0 := d.iso_zero hk; omega
private lemma par_lt (hk : 1 ≤ k) (a : Fin t) (ha : 0 < a.1) : d.par a < a := by
  simp only [par, ha, ↓reduceIte]; have hp := d.iso_pos hk ha; have hlt := d.iso_lt a
  exact d.path_lt_of_lt_iso a ⟨(d.iso a).1 - 1, by omega⟩ (by dsimp; omega)
private lemma edge_disc (hk : 1 ≤ k) {a : Fin t} (ha : 0 < a.1) :
    d.edge ⟨(d.iso a).1 - 1, by have := d.iso_lt a; omega⟩ = canonEdge (d.par a) a := by
  have hp := d.iso_pos hk ha; have hlt := d.iso_lt a; dsimp only [edge]
  rw [show d.path ⟨(d.iso a).1 - 1, by omega⟩ = d.par a by simp [par, ha],
    d.path_of_eq (by omega) a (by omega)]
private lemma tag_first_iff (hk : 1 ≤ k) (s : Fin (2 * k)) :
    d.tag s = 0 ↔ ∃ a : Fin t, 0 < a.1 ∧ s.1 + 1 = (d.iso a).1 := by
  constructor
  · intro htag; dsimp only [tag] at htag
    split_ifs at htag with hte hpc <;> try exact absurd htag (by decide)
    rcases hte with ⟨hv0, hparv⟩ | ⟨hu0, hparu⟩
    · let a := d.path ⟨s.1 + 1, by omega⟩
      have ha_pos : 0 < (d.iso a).1 := d.iso_pos hk hv0; have halt := d.iso_lt a
      let s0 : Fin (2 * k) := ⟨(d.iso a).1 - 1, by omega⟩
      have hs0_edge : d.edge s0 = d.edge s :=
        (d.edge_disc hk hv0).trans (by dsimp [edge]; rw [hparv])
      have hle : s0.1 ≤ s.1 := by
        by_contra hgt; push Not at hgt
        have hlt : s.1 + 1 < (d.iso a).1 := by dsimp [s0] at hgt; omega
        exact lt_irrefl a (d.path_lt_of_lt_iso a ⟨s.1 + 1, lt_trans hlt halt⟩ hlt)
      have hnot_lt : ¬ s0.1 < s.1 := fun hlt ↦ by
        have : 0 < d.prev s := Finset.card_pos.mpr
          ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hs0_edge⟩⟩; omega
      refine ⟨a, hv0, ?_⟩; dsimp [s0] at hle hnot_lt; omega
    · let a := d.path ⟨s.1, by omega⟩
      have ha_pos : 0 < (d.iso a).1 := d.iso_pos hk hu0; have halt := d.iso_lt a
      let s0 : Fin (2 * k) := ⟨(d.iso a).1 - 1, by omega⟩
      have hs0_lt : s0.1 < s.1 := by
        by_contra hge; push Not at hge
        exact lt_irrefl a (d.path_lt_of_lt_iso a s (by dsimp [s0] at hge; omega))
      have hs0_edge : d.edge s0 = d.edge s :=
        (d.edge_disc hk hu0).trans (by dsimp [edge]; rw [hparu, canonEdge_comm])
      have : 0 < d.prev s := Finset.card_pos.mpr
        ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0_lt, hs0_edge⟩⟩; omega
  · rintro ⟨a, ha0, hsa⟩
    have hpa : d.path ⟨s.1 + 1, by omega⟩ = a := d.path_of_eq (by omega) a hsa
    have hpu : d.path ⟨s.1, by omega⟩ = d.par a := by
      simp only [par, ha0, ↓reduceIte]; congr 1; ext; dsimp; omega
    have hte : d.tree (d.path ⟨s.1, by omega⟩) (d.path ⟨s.1 + 1, by omega⟩) :=
      Or.inl ⟨by rw [hpa]; exact ha0, by rw [hpa, hpu]⟩
    have hpc : d.prev s = 0 := by
      rw [prev, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro r _ ⟨hrs, hedge⟩
      have hr1 := d.path_lt_of_lt_iso a r (by omega)
      have hr2 := d.path_lt_of_lt_iso a ⟨r.1 + 1, by have := d.iso_lt a; omega⟩ (by dsimp; omega)
      have hmax : (d.edge s).1.2 = a := by
        dsimp only [edge]; rw [hpa, hpu, canonEdge, dite_eq_left (d.par_lt hk a ha0).le]
      have hr_lt : (d.edge r).1.2 < a := by rw [edge, canonEdge]; split_ifs <;> assumption
      rw [hedge, hmax] at hr_lt; exact lt_irrefl a hr_lt
    simp [tag, hte, hpc]
private lemma tag_first_val (hk : 1 ≤ k) (s : Fin (2 * k)) (hs : d.tag s = 0) :
    (d.path ⟨s.1 + 1, by omega⟩).1 =
      1 + (Finset.univ.filter fun r : Fin (2 * k) ↦ r.1 < s.1 ∧ d.tag r = 0).card := by
  obtain ⟨a, ha0, hsa⟩ := (d.tag_first_iff hk s).mp hs
  rw [d.path_of_eq (by omega) a hsa]
  have hcard : (Finset.univ.filter fun r : Fin (2 * k) ↦ r.1 < s.1 ∧ d.tag r = 0).card =
      (Finset.Ico 1 a.1).card := by
    refine Finset.card_bij (fun r _ ↦ (d.path ⟨r.1 + 1, by omega⟩).1) ?_ ?_ ?_
    · intro r hr; obtain ⟨hrs, hrf⟩ := (Finset.mem_filter.mp hr).2
      obtain ⟨b, hb0, hrb⟩ := (d.tag_first_iff hk r).mp hrf
      rw [d.path_of_eq (by omega) b hrb]
      exact Finset.mem_Ico.mpr ⟨hb0, d.iso.lt_iff_lt.mp (show (d.iso b).1 < (d.iso a).1 by omega)⟩
    · intro r₁ hr₁ r₂ hr₂ hEq
      obtain ⟨b₁, _, h1⟩ := (d.tag_first_iff hk r₁).mp (Finset.mem_filter.mp hr₁).2.2
      obtain ⟨b₂, _, h2⟩ := (d.tag_first_iff hk r₂).mp (Finset.mem_filter.mp hr₂).2.2
      rw [d.path_of_eq (by omega) b₁ h1, d.path_of_eq (by omega) b₂ h2] at hEq
      have : b₁ = b₂ := Fin.ext hEq; subst this; ext; omega
    · intro n hn; have h1 := (Finset.mem_Ico.mp hn).1; have h2 := (Finset.mem_Ico.mp hn).2
      let b : Fin t := ⟨n, lt_trans h2 a.2⟩
      have hb_pos : 0 < (d.iso b).1 := d.iso_pos hk (show 0 < b.1 from h1)
      have hb_lt : (d.iso b).1 < (d.iso a).1 := d.iso.lt_iff_lt.mpr h2; have hblt_m := d.iso_lt b
      refine ⟨⟨(d.iso b).1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp; omega, (d.tag_first_iff hk _).mpr ⟨b, h1, by dsimp; omega⟩⟩,
        by rw [d.path_of_eq (by omega) b (Nat.sub_add_cancel hb_pos)]⟩
  rw [hcard, Nat.card_Ico]; omega
private lemma tag_secDown (s : Fin (2 * k)) (hs : d.tag s = 1) :
    d.path ⟨s.1 + 1, by omega⟩ = d.par (d.path ⟨s.1, by omega⟩) := by
  dsimp only [tag] at hs; split_ifs at hs with h1 h2 h3 h4 <;> try exact absurd hs (by decide)
  exact h4.2.symm
private lemma canonEdge_lab_iff (u₁ v₁ u₂ v₂ : Fin t) :
    canonEdge (d.lab u₁) (d.lab v₁) = canonEdge (d.lab u₂) (d.lab v₂) ↔
      canonEdge u₁ v₁ = canonEdge u₂ v₂ := by
  rw [canonEdge_eq_iff, canonEdge_eq_iff]; simp [d.lab_inj.eq_iff]
private lemma prev_lt {r s : Fin (2 * k)} (hlt : r.1 < s.1) (heq : d.edge r = d.edge s) :
    d.prev r < d.prev s :=
  Finset.card_lt_card <| Finset.ssubset_iff_of_subset (fun q hq ↦ by
    have := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans this.1 hlt, this.2.trans heq⟩) |>.mpr
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩, by simp⟩
private lemma card_ex (hk : 1 ≤ k) (_ : t ≤ k + 1) (hw : d.w ∈ survivingWalks N k t) :
    d.ex.card = 2 * k - 2 * (t - 1) := by
  have hmult := (mem_survivingWalks_iff_canonEdge.mp hw).2
  have hstep_map (s : Fin (2 * k)) : canonEdge (d.w s) (d.w (cyclicNext s)) =
      canonEdge (d.lab (d.path ⟨s.1, by omega⟩)) (d.lab (d.path ⟨s.1 + 1, by omega⟩)) := by
    rw [d.lab_path s]
    by_cases hsm : s.1 + 1 < 2 * k
    · rw [show cyclicNext s = ⟨s.1 + 1, hsm⟩ by ext; simp [cyclicNext, Nat.mod_eq_of_lt hsm],
        d.lab_path ⟨s.1 + 1, hsm⟩]
    · have hs_eq : s.1 + 1 = 2 * k := by omega
      rw [show cyclicNext s = ⟨0, by omega⟩ by ext; simp [cyclicNext, hs_eq, Nat.mod_self],
        show d.path ⟨s.1 + 1, by omega⟩ = ⟨0, d.ht1⟩ by simp [path, hs_eq],
        ← d.path_zero hk, d.lab_path ⟨0, by omega⟩]
  have hTcard : (Finset.univ.erase (⟨0, d.ht1⟩ : Fin t)).card = t - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hfirst_c : (Finset.univ.filter fun s : Fin (2 * k) ↦ d.tag s = 0).card = t - 1 := by
    rw [← hTcard]; refine Finset.card_bij (fun s _ ↦ d.path ⟨s.1 + 1, by omega⟩) ?_ ?_ ?_
    · intro s hs; obtain ⟨a, ha0, hsa⟩ := (d.tag_first_iff hk s).mp (Finset.mem_filter.mp hs).2
      rw [d.path_of_eq (by omega) a hsa]
      exact mem_erase.mpr ⟨fun h ↦ by rw [h] at ha0; exact lt_irrefl 0 ha0, mem_univ _⟩
    · intro s₁ hs₁ s₂ hs₂ hEq
      obtain ⟨a₁, _, h1⟩ := (d.tag_first_iff hk s₁).mp (Finset.mem_filter.mp hs₁).2
      obtain ⟨a₂, _, h2⟩ := (d.tag_first_iff hk s₂).mp (Finset.mem_filter.mp hs₂).2
      rw [d.path_of_eq (by omega) a₁ h1, d.path_of_eq (by omega) a₂ h2] at hEq
      subst hEq; ext; omega
    · intro a haT
      have ha0 : 0 < a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp haT).1)
      have ha_pos : 0 < (d.iso a).1 := d.iso_pos hk ha0; have halt := d.iso_lt a
      refine ⟨⟨(d.iso a).1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (d.tag_first_iff hk _).mpr ⟨a, ha0, by dsimp; omega⟩⟩,
        d.path_of_eq (by omega) a (Nat.sub_add_cancel ha_pos)⟩
  have hsec_c :
      (Finset.univ.filter fun s : Fin (2 * k) ↦ d.tag s = 1 ∨ d.tag s = 2).card = t - 1 := by
    rw [← hTcard]; refine Finset.card_bij (fun s _ ↦ (d.edge s).1.2) ?_ ?_ ?_
    · intro s hs; have htag := (Finset.mem_filter.mp hs).2
      have hte : d.tree (d.path ⟨s.1, by omega⟩) (d.path ⟨s.1 + 1, by omega⟩) := by
        dsimp only [tag] at htag; split_ifs at htag with h1 <;> simp_all
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases hte with ⟨hv0, hparv⟩ | ⟨hu0, hparu⟩
      · rw [show (d.edge s).1.2 = d.path ⟨s.1 + 1, by omega⟩ by
          dsimp only [edge]; rw [← hparv, canonEdge, dite_eq_left (d.par_lt hk _ hv0).le]]
        intro h0; rw [h0] at hv0; exact lt_irrefl 0 hv0
      · rw [show (d.edge s).1.2 = d.path ⟨s.1, by omega⟩ by
          dsimp only [edge]
          rw [← hparu, canonEdge_comm, canonEdge, dite_eq_left (d.par_lt hk _ hu0).le]]
        intro h0; rw [h0] at hu0; exact lt_irrefl 0 hu0
    · intro s₁ hs₁ s₂ hs₂ heq_c
      have ht1' := (Finset.mem_filter.mp hs₁).2; have ht2' := (Finset.mem_filter.mp hs₂).2
      have h1 : d.prev s₁ = 1 ∧ d.tree (d.path ⟨s₁.1, by omega⟩) (d.path ⟨s₁.1 + 1, by omega⟩) := by
        dsimp only [tag] at ht1'; split_ifs at ht1' <;> simp_all
      have h2 : d.prev s₂ = 1 ∧ d.tree (d.path ⟨s₂.1, by omega⟩) (d.path ⟨s₂.1 + 1, by omega⟩) := by
        dsimp only [tag] at ht2'; split_ifs at ht2' <;> simp_all
      have hedge (s : Fin (2 * k))
          (hte : d.tree (d.path ⟨s.1, by omega⟩) (d.path ⟨s.1 + 1, by omega⟩)) :
          d.edge s = canonEdge (d.par (d.edge s).1.2) (d.edge s).1.2 := by
        rcases hte with ⟨hv0, hparv⟩ | ⟨hu0, hparu⟩
        · rw [show (d.edge s).1.2 = d.path ⟨s.1 + 1, by omega⟩ by
            dsimp only [edge]; rw [← hparv, canonEdge, dite_eq_left (d.par_lt hk _ hv0).le]]
          dsimp only [edge]; rw [hparv]
        · rw [show (d.edge s).1.2 = d.path ⟨s.1, by omega⟩ by
            dsimp only [edge]
            rw [← hparu, canonEdge_comm, canonEdge, dite_eq_left (d.par_lt hk _ hu0).le]]
          dsimp only [edge]; rw [hparu, canonEdge_comm]
      have hse : d.edge s₁ = d.edge s₂ := by rw [hedge s₁ h1.2, hedge s₂ h2.2, heq_c]
      by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := d.prev_lt hlt hse; omega
      · have := d.prev_lt hgt hse.symm; omega
    · intro a haT
      have ha0 : 0 < a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp haT).1)
      have ha_pos : 0 < (d.iso a).1 := d.iso_pos hk ha0; have halt := d.iso_lt a
      let s0 : Fin (2 * k) := ⟨(d.iso a).1 - 1, by omega⟩; have hs0_edge := d.edge_disc hk ha0
      let E := Finset.univ.filter fun s : Fin (2 * k) ↦ d.edge s = canonEdge (d.par a) a
      have hmult2 : 2 ≤ E.card := by
        rw [show E = Finset.univ.filter fun s : Fin (2 * k) ↦
              canonEdge (d.w s) (d.w (cyclicNext s)) = canonEdge (d.lab (d.par a)) (d.lab a) by
          ext s; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hstep_map, d.canonEdge_lab_iff]; rfl]
        exact hmult _ (Finset.mem_image.mpr ⟨s0, Finset.mem_univ _, by
          rw [hstep_map, d.canonEdge_lab_iff]; exact hs0_edge⟩)
      have hs0_E : s0 ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0_edge⟩
      have hE_ne : (E.erase s0).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hs0_E]; omega)
      let s1 := (E.erase s0).min' hE_ne
      have hs1_E : s1 ∈ E := (Finset.mem_erase.mp (Finset.min'_mem _ hE_ne)).2
      have hs1_edge : d.edge s1 = canonEdge (d.par a) a := (Finset.mem_filter.mp hs1_E).2
      have hs0_min : ∀ r ∈ E, s0.1 ≤ r.1 := fun r hr ↦ by
        by_contra hlt; push Not at hlt
        have h1 := d.path_lt_of_lt_iso a r (by dsimp [s0] at hlt; omega)
        have h2 := d.path_lt_of_lt_iso a ⟨r.1 + 1, by dsimp [s0] at hlt; omega⟩
          (by dsimp [s0] at hlt ⊢; omega)
        have hmax_r : (d.edge r).1.2 < a := by rw [edge, canonEdge]; split_ifs <;> assumption
        rw [(Finset.mem_filter.mp hr).2, canonEdge, dite_eq_left (d.par_lt hk a ha0).le] at hmax_r
        exact lt_irrefl a hmax_r
      have hs0_lt_s1 : s0.1 < s1.1 := lt_of_le_of_ne (hs0_min s1 hs1_E)
        (Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.min'_mem _ hE_ne)).1.symm)
      have hpc_s1 : d.prev s1 = 1 := by
        rw [prev, show (Finset.univ.filter fun r : Fin (2 * k) ↦
            r.1 < s1.1 ∧ d.edge r = d.edge s1) = {s0} by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun ⟨hrlt, hred⟩ ↦ ?_, fun h ↦ h ▸ ⟨hs0_lt_s1, hs0_edge.trans hs1_edge.symm⟩⟩
          by_contra hne; exact (not_le_of_gt hrlt) (Finset.min'_le _ r (Finset.mem_erase.mpr
            ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hred.trans hs1_edge⟩⟩)),
          Finset.card_singleton]
      have hte_s1 : d.tree (d.path ⟨s1.1, by omega⟩) (d.path ⟨s1.1 + 1, by omega⟩) := by
        have hce := hs1_edge; dsimp only [edge] at hce; rw [canonEdge_eq_iff] at hce
        rcases hce with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [h2]; exact ha0, by rw [h2, h1]⟩
        · exact Or.inr ⟨by rw [h1]; exact ha0, by rw [h1, h2]⟩
      refine ⟨s1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [tag, hte_s1, ↓reduceIte, hpc_s1, Nat.one_ne_zero]; split_ifs <;> simp
      · rw [hs1_edge, canonEdge, dite_eq_left (d.par_lt hk a ha0).le]
  let S1 := Finset.univ.filter fun s : Fin (2 * k) ↦ d.tag s = 0
  let S2 := Finset.univ.filter fun s : Fin (2 * k) ↦ d.tag s = 1 ∨ d.tag s = 2
  have hd12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
    rcases h2 with h2 | h2 <;> simp [h1] at h2
  have hd123 : Disjoint (S1 ∪ S2) d.ex := Finset.disjoint_left.mpr fun s h12 h3 ↦ by
    simp only [S1, S2, ex, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h12 h3; rcases h12 with h | h | h <;> simp [h] at h3
  have hunion : S1 ∪ S2 ∪ d.ex = Finset.univ := by
    ext s; simp only [S1, S2, ex, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    match d.tag s with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp
  have hsum : S1.card + S2.card + d.ex.card = 2 * k := by
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123,
      hunion, Finset.card_univ, Fintype.card_fin]
  change S1.card = t - 1 at hfirst_c; change S2.card = t - 1 at hsec_c; omega
private lemma tag_secUp_mem (hk : 1 ≤ k) (s : Fin (2 * k)) (hs : d.tag s = 2) :
    d.path ⟨s.1 + 1, by omega⟩ ∈ d.cand s := by
  have hpar0 : d.par ⟨0, d.ht1⟩ = ⟨0, d.ht1⟩ := by simp [par]
  have hspec : d.tree (d.path ⟨s.1, by omega⟩) (d.path ⟨s.1 + 1, by omega⟩) ∧ d.prev s = 1 ∧
      ¬ (0 < (d.path ⟨s.1, by omega⟩).1 ∧ d.par (d.path ⟨s.1, by omega⟩) =
        d.path ⟨s.1 + 1, by omega⟩) := by
    dsimp only [tag] at hs; split_ifs at hs <;> simp_all
  rcases hspec.1 with ⟨hv0, hparv⟩ | hcontra
  · let v := d.path ⟨s.1 + 1, by omega⟩
    have hv_ncl : v ∉ d.closed s := by
      intro hcl; obtain ⟨_, _, r, hrs, hcl_r⟩ := Finset.mem_filter.mp hcl
      have hr_edge : d.edge r = d.edge s := by
        rcases hcl_r with ⟨hrd, hrp⟩ | ⟨hru, hrp⟩
        · dsimp only [edge]; rw [d.tag_secDown r hrd, hrp, hparv, canonEdge_comm]
        · have hsr : d.tree (d.path ⟨r.1, by omega⟩) (d.path ⟨r.1 + 1, by omega⟩) ∧
              ¬ (0 < (d.path ⟨r.1, by omega⟩).1 ∧
                d.par (d.path ⟨r.1, by omega⟩) = d.path ⟨r.1 + 1, by omega⟩) := by
            dsimp only [tag] at hru; split_ifs at hru <;> simp_all
          rcases hsr.1 with ⟨_, hpr⟩ | hc
          · dsimp only [edge]; rw [hrp] at hpr ⊢; rw [← hpr, hparv]
          · exact absurd hc hsr.2
      have hpc_r : d.prev r = 1 := by
        rcases hcl_r with ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp only [tag] at h; split_ifs at h <;> simp_all)
      have := d.prev_lt hrs hr_edge; omega
    have hv_pos : 0 < (d.iso v).1 := d.iso_pos hk hv0; have hvlt := d.iso_lt v
    let s0 : Fin (2 * k) := ⟨(d.iso v).1 - 1, by omega⟩
    have hs0_edge : d.edge s0 = d.edge s := (d.edge_disc hk hv0).trans (by dsimp [edge]; rw [hparv])
    have hs0_lt_s : s0.1 < s.1 := by
      by_contra hge; push Not at hge
      have hne : s ≠ s0 := fun heq_s ↦ by
        have h1 := (d.tag_first_iff hk s).mpr ⟨v, hv0, by rw [heq_s]; dsimp [s0]; omega⟩
        rw [hs] at h1; exact absurd h1 (by decide)
      have hlt2 : s.1 + 1 < (d.iso v).1 := by
        have := Fin.val_ne_of_ne hne; dsimp [s0] at hge this; omega
      exact lt_irrefl v (d.path_lt_of_lt_iso v ⟨s.1 + 1, lt_trans hlt2 hvlt⟩ hlt2)
    have hstart : d.anc v (d.path ⟨(d.iso v).1, by omega⟩) :=
      ⟨⟨0, by omega⟩, by simp [d.path_iso v]⟩
    have hend : ¬ d.anc v (d.path ⟨s.1, by omega⟩) := fun ⟨n, hnx⟩ ↦ by
      have hle := hnx ▸ par_iter_le d.ht1 d.par (d.par_lt hk) hpar0 n.1 _
      rw [← hparv] at hle; exact not_lt_of_ge hle (d.par_lt hk v hv0)
    have haux : ∀ (m : ℕ) (hm : (d.iso v).1 + m ≤ s.1),
        ¬ d.anc v (d.path ⟨(d.iso v).1 + m, by omega⟩) →
        ∃ (r : ℕ) (_ : (d.iso v).1 ≤ r) (_ : r < (d.iso v).1 + m),
          d.anc v (d.path ⟨r, by omega⟩) ∧ ¬ d.anc v (d.path ⟨r + 1, by omega⟩) := fun m ↦ by
      induction m with
      | zero => intro _ hno; exact absurd hstart hno
      | succ m ih =>
        intro hm hno; by_cases hp : d.anc v (d.path ⟨(d.iso v).1 + m, by omega⟩)
        · exact ⟨(d.iso v).1 + m, Nat.le_add_right _ _, by omega, hp, hno⟩
        · obtain ⟨r, hr1, hr2, hr3, hr4⟩ := ih (by omega) hp; exact ⟨r, hr1, by omega, hr3, hr4⟩
    obtain ⟨r, hr1, hr2, hr_anc, hr_nanc⟩ :=
      haux (s.1 - (d.iso v).1) (by dsimp [s0] at hs0_lt_s; omega) (by
        rwa [show (⟨(d.iso v).1 + (s.1 - (d.iso v).1),
          by dsimp [s0] at hs0_lt_s; omega⟩ : Fin (2 * k + 1)) = ⟨s.1, by omega⟩ from
          Fin.ext (by dsimp [s0] at hs0_lt_s ⊢; omega)])
    let rf : Fin (2 * k) := ⟨r, by omega⟩
    have hr_ex : d.tag rf = 3 := by
      by_contra hne_ex
      have hte_r : d.tree (d.path ⟨rf.1, by omega⟩) (d.path ⟨rf.1 + 1, by omega⟩) := by
        dsimp only [tag] at hne_ex; split_ifs at hne_ex <;> simp_all
      have hr_edge : d.edge rf = d.edge s := by
        rcases hte_r with ⟨_, h2⟩ | ⟨_, h2⟩
        · obtain ⟨⟨n, hn⟩, hnx⟩ := hr_anc
          have hn_lt : n < t := by
            by_contra hge; have hn_eq : n = t := by omega
            have h0 := par_iter_eq_zero d.ht1 d.par (d.par_lt hk) hpar0 t
              (d.path ⟨r, by omega⟩) (Nat.le_of_lt (d.path ⟨r, by omega⟩).2)
            dsimp only at hnx; rw [hn_eq, h0] at hnx
            have : (0 : ℕ) = v.1 := congr_arg Fin.val hnx; omega
          exact absurd ⟨⟨n + 1, by omega⟩, by rw [Function.iterate_succ_apply, h2, hnx]⟩ hr_nanc
        · by_cases hrv : d.path ⟨r, by omega⟩ = v
          · dsimp only [edge, rf]; rw [← h2, hrv, hparv, canonEdge_comm]
          · obtain ⟨⟨n, hn⟩, hnx⟩ := hr_anc; cases n with
            | zero => exact absurd hnx hrv
            | succ n' =>
              rw [iterate_succ_apply, h2] at hnx; exact absurd ⟨⟨n', by omega⟩, hnx⟩ hr_nanc
      have h2 : 2 ≤ d.prev s := Finset.one_lt_card.mpr
        ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0_lt_s, hs0_edge⟩,
         rf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [rf]; omega, hr_edge⟩,
         fun h ↦ by have := congr_arg Fin.val h; dsimp [s0, rf] at this; omega⟩
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hparv, hv_ncl,
      d.path ⟨rf.1, by omega⟩, Finset.mem_image.mpr
        ⟨rf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [rf]; omega, hr_ex⟩, rfl⟩, hr_anc⟩
  · exact absurd hcontra hspec.2.2
private lemma card_br_le (hk : 1 ≤ k) (ht2 : t ≤ k + 1) (hw : d.w ∈ survivingWalks N k t) :
    d.br.card ≤ 2 * k - 2 * (t - 1) := by
  have hpar0 : d.par ⟨0, d.ht1⟩ = ⟨0, d.ht1⟩ := by simp [par]
  let R : Finset (Fin t) := d.ex.image fun r ↦ d.path ⟨r.1, Nat.lt_succ_of_lt r.2⟩
  have hRcard : R.card ≤ 2 * k - 2 * (t - 1) := Finset.card_image_le.trans (d.card_ex hk ht2 hw).le
  let U := Finset.univ.filter fun z : Fin t ↦ ∃ x ∈ R, ∃ n : Fin (t + 1), d.par^[n.1] x = z
  let C (u : Fin t) := (U.erase ⟨0, d.ht1⟩).filter fun v ↦ d.par v = u
  let I := U.filter fun u ↦ 0 < (C u).card
  have htree := tree_parent_leaf_bound d.ht1 d.par (d.par_lt hk) hpar0 R
  have hcand_sub (s : Fin (2 * k)) : d.cand s ⊆ C (d.path ⟨s.1, Nat.lt_succ_of_lt s.2⟩) := by
    intro v hv; obtain ⟨_, hv0, hparv, _, x, hx_ex, hanc⟩ := Finset.mem_filter.mp hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx_ex
    have hxR : d.path ⟨r.1, Nat.lt_succ_of_lt r.2⟩ ∈ R := Finset.mem_image.mpr
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.2⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨fun h ↦ by rw [h] at hv0; exact lt_irrefl 0 hv0,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hxR, hanc⟩⟩, hparv⟩
  have hfib (u : Fin t)
      (hne : (d.br.filter fun s ↦ d.path ⟨s.1, Nat.lt_succ_of_lt s.2⟩ = u).Nonempty) :
      u ∈ I ∧ (d.br.filter fun s ↦ d.path ⟨s.1, Nat.lt_succ_of_lt s.2⟩ = u).card ≤
        (C u).card - 1 := by
    let Su := d.br.filter fun s ↦ d.path ⟨s.1, Nat.lt_succ_of_lt s.2⟩ = u
    let sl := Su.max' hne; have hsl_Su : sl ∈ Su := Finset.max'_mem _ hne
    have h2c : 2 ≤ (d.cand sl).card := (Finset.mem_filter.mp (Finset.mem_filter.mp hsl_Su).1).2.2
    have hc_Cu : d.cand sl ⊆ C u := (Finset.mem_filter.mp hsl_Su).2 ▸ hcand_sub sl
    have huI : u ∈ I := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (d.cand sl).card)
      have hvC : v ∈ C u := hc_Cu hv
      obtain ⟨_, x, hxR, ⟨n, hn⟩, hnx⟩ :=
        Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hvC).1).2
      have hv0 : 0 < v.1 := Nat.pos_of_ne_zero
        (Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_filter.mp hvC).1).1)
      have hn_lt : n < t := by
        by_contra hge; have hn_eq : n = t := by omega
        have h0 := par_iter_eq_zero d.ht1 d.par (d.par_lt hk) hpar0 t x (Nat.le_of_lt x.2)
        dsimp only at hnx; rw [hn_eq, h0] at hnx
        have : (0 : ℕ) = v.1 := congr_arg Fin.val hnx; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxR,
        ⟨n + 1, by omega⟩, by rw [Function.iterate_succ_apply', hnx,
          (Finset.mem_filter.mp hvC).2]⟩, Finset.card_pos.mpr ⟨v, hvC⟩⟩
    refine ⟨huI, ?_⟩
    let Prev := (Su.erase sl).image fun s : Fin (2 * k) ↦ d.path ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩
    have hP_sub : Prev ⊆ C u := Finset.image_subset_iff.mpr fun s hs ↦ by
      have hsSu := (Finset.mem_erase.mp hs).2
      exact (Finset.mem_filter.mp hsSu).2 ▸ hcand_sub s (d.tag_secUp_mem hk s
        (Finset.mem_filter.mp (Finset.mem_filter.mp hsSu).1).2.1)
    have hP_disj : Disjoint Prev (d.cand sl) := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv1
      have hs_lt : s.1 < sl.1 := lt_of_le_of_ne (Finset.le_max' _ s (Finset.mem_erase.mp hs).2)
        (Fin.val_ne_of_ne (Finset.mem_erase.mp hs).1)
      have hv2' := (Finset.mem_filter.mp hv2).2
      exact hv2'.2.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2'.1, s, hs_lt,
        Or.inr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_erase.mp hs).2).1).2.1, rfl⟩⟩)
    have hP_inj : Set.InjOn (fun s : Fin (2 * k) ↦ d.path ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩)
        (Su.erase sl : Set (Fin (2 * k))) := fun s₁ hs₁ s₂ hs₂ hEq ↦ by
      by_contra hne
      have hu1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hs₁).2).1).2.1
      have hu2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hs₂).2).1).2.1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hv2 := (Finset.mem_filter.mp (d.tag_secUp_mem hk s₂ hu2)).2
        exact hv2.2.2.1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2.1, s₁, hlt, Or.inr ⟨hu1, hEq⟩⟩)
      · have hv1 := (Finset.mem_filter.mp (d.tag_secUp_mem hk s₁ hu1)).2
        exact hv1.2.2.1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1.1, s₂, hgt, Or.inr ⟨hu2, hEq.symm⟩⟩)
    have hP_card : Prev.card = Su.card - 1 := by
      rw [Finset.card_image_of_injOn hP_inj, Finset.card_erase_of_mem hsl_Su]
    have hunion : Prev.card + (d.cand sl).card ≤ (C u).card := by
      rw [← Finset.card_union_of_disjoint hP_disj]
      exact Finset.card_le_card (Finset.union_subset hP_sub hc_Cu)
    change Su.card ≤ (C u).card - 1; omega
  calc d.br.card
      = ∑ u ∈ I, (d.br.filter fun s ↦ d.path ⟨s.1, Nat.lt_succ_of_lt s.2⟩ = u).card :=
        Finset.card_eq_sum_card_fiberwise fun s hs ↦ (hfib _ ⟨s, Finset.mem_filter.mpr ⟨hs, rfl⟩⟩).1
    _ ≤ ∑ u ∈ I, ((C u).card - 1) := Finset.sum_le_sum fun u _ ↦ by
        by_cases hne : (d.br.filter fun s ↦ d.path ⟨s.1, Nat.lt_succ_of_lt s.2⟩ = u).Nonempty
        · exact (hfib u hne).2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    _ ≤ R.card := htree
    _ ≤ 2 * k - 2 * (t - 1) := hRcard
end WalkTree

variable {N k t : ℕ}
private lemma sort_get_card_filter_lt {m : ℕ} (S : Finset (Fin m)) {sf : Fin m} (hS : sf ∈ S) :
    ∃ h : (S.filter (· < sf)).card < (S.sort (· ≤ ·)).length,
      (S.sort (· ≤ ·))[((S.filter (· < sf)).card)]'h = sf := by
  let l := S.sort (· ≤ ·)
  obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp ((mem_sort (· ≤ ·)).mpr hS)
  have hnodup := S.sort_nodup (· ≤ ·); have hsorted := S.pairwise_sort (· ≤ ·)
  have hi_eq : i = (S.filter (· < sf)).card := by
    have hbij : (S.filter (· < sf)).card = (Finset.range i).card := by
      refine Finset.card_bij (fun r _ ↦ l.idxOf r) ?_ ?_ ?_
      · intro r hr; have hrlt := (Finset.mem_filter.mp hr).2
        have hlt_len : l.idxOf r < l.length :=
          List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hr).1)
        refine Finset.mem_range.mpr ?_; by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq_i | hgt_i
        · exact (ne_of_lt hrlt) (by
            rw [← List.getElem_idxOf hlt_len, ← hgi]; congr 1; exact heq_i.symm)
        · have hle := List.pairwise_iff_getElem.mp hsorted i (l.idxOf r) hi hlt_len hgt_i
          rw [hgi, List.getElem_idxOf hlt_len] at hle; exact (not_le_of_gt hrlt) hle
      · intro r₁ hr₁ r₂ hr₂ hidx
        have h1 : l.idxOf r₁ < l.length :=
          List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hr₁).1)
        have h2 : l.idxOf r₂ < l.length :=
          List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hr₂).1)
        rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]; simp only [hidx]
      · intro j hj; have hji : j < i := Finset.mem_range.mp hj
        exact ⟨l[j]'(lt_trans hji hi), Finset.mem_filter.mpr
          ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _),
            lt_of_le_of_ne (hgi ▸ List.pairwise_iff_getElem.mp hsorted j i (lt_trans hji hi) hi hji)
              fun h ↦ (ne_of_lt hji) ((List.Nodup.getElem_inj_iff hnodup).mp (h.trans hgi.symm))⟩,
          List.Nodup.idxOf_getElem hnodup j (lt_trans hji hi)⟩
    simpa using hbij.symm
  exact ⟨hi_eq ▸ hi, by simp only [← hi_eq]; exact hgi⟩
private def encodeWalk (ht1 : 1 ≤ t) (w : {w : Fin (2 * k) → Fin N // w ∈ survivingWalks N k t}) :
    (Fin t → Fin N) × (Fin (2 * k) → Fin 4) ×
      (Fin (2 * k - 2 * (t - 1)) → Fin t) × (Fin (2 * k - 2 * (t - 1)) → Fin t) :=
  let d : WalkTree N k t := ⟨ht1, w.1, (Finset.mem_filter.mp w.2).2.1⟩
  let exL := d.ex.sort (· ≤ ·); let brL := d.br.sort (· ≤ ·)
  (d.lab, d.tag,
    fun i ↦ if h : i.1 < exL.length then d.path ⟨(exL[i.1]'h).1 + 1, by omega⟩ else ⟨0, ht1⟩,
    fun i ↦ if h : i.1 < brL.length then d.path ⟨(brL[i.1]'h).1 + 1, by omega⟩ else ⟨0, ht1⟩)

private lemma encodeWalk_inj (hk : 1 ≤ k) (ht1 : 1 ≤ t) (ht2 : t ≤ k + 1) :
    Function.Injective (encodeWalk (N := N) (k := k) ht1) := by
  intro w₁ w₂ heq
  let d₁ : WalkTree N k t := ⟨ht1, w₁.1, (Finset.mem_filter.mp w₁.2).2.1⟩
  let d₂ : WalkTree N k t := ⟨ht1, w₂.1, (Finset.mem_filter.mp w₂.2).2.1⟩
  have hlab : d₁.lab = d₂.lab := congr_arg Prod.fst heq
  have htags : d₁.tag = d₂.tag := congr_arg (fun c ↦ c.2.1) heq
  have hexD : (encodeWalk ht1 w₁).2.2.1 = (encodeWalk ht1 w₂).2.2.1 := congr_arg (·.2.2.1) heq
  have hbrD : (encodeWalk ht1 w₁).2.2.2 = (encodeWalk ht1 w₂).2.2.2 := congr_arg (·.2.2.2) heq
  have hp_eq : ∀ s : ℕ, (hs : s ≤ 2 * k) → d₁.path ⟨s, by omega⟩ = d₂.path ⟨s, by omega⟩ := by
    intro s; induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs; cases s with
      | zero => exact (d₁.path_zero hk).trans (d₂.path_zero hk).symm
      | succ s =>
        let sf : Fin (2 * k) := ⟨s, by omega⟩
        have hprev (r : ℕ) (hr : r ≤ s) : d₁.path ⟨r, by omega⟩ = d₂.path ⟨r, by omega⟩ :=
          ih r (by omega) (by omega)
        have heF_one : ∀ (u₁ u₂ : WalkTree N k t), u₁.tag = u₂.tag →
            (∀ (r : ℕ) (_ : r ≤ s), u₁.path ⟨r, by omega⟩ = u₂.path ⟨r, by omega⟩) →
            ∀ a : Fin t, (u₁.iso a).1 ≤ s →
              (u₁.iso a).1 = (u₂.iso a).1 ∧ u₁.par a = u₂.par a := by
          intro u₁ u₂ htg hpr a ha; by_cases ha0 : a.1 = 0
          · have : a = ⟨0, ht1⟩ := Fin.ext ha0; subst this
            exact ⟨(u₁.iso_zero hk).trans (u₂.iso_zero hk).symm, by simp [WalkTree.par]⟩
          · have hpos : 0 < a.1 := Nat.pos_of_ne_zero ha0; have ha_pos := u₁.iso_pos hk hpos
            let r : Fin (2 * k) := ⟨(u₁.iso a).1 - 1, by omega⟩
            have hr1 : u₁.tag r = 0 := (u₁.tag_first_iff hk r).mpr ⟨a, hpos, by dsimp [r]; omega⟩
            have hr2 : u₂.tag r = 0 := htg ▸ hr1
            have hval : (u₁.path ⟨r.1 + 1, by omega⟩).1 = (u₂.path ⟨r.1 + 1, by omega⟩).1 := by
              rw [u₁.tag_first_val hk r hr1, u₂.tag_first_val hk r hr2, htg]
            have hp1 : u₁.path ⟨r.1 + 1, by omega⟩ = a :=
              u₁.path_of_eq (by omega) a (by dsimp [r]; omega)
            obtain ⟨b, _, hrb⟩ := (u₂.tag_first_iff hk r).mp hr2
            have hp2 : u₂.path ⟨r.1 + 1, by omega⟩ = b := u₂.path_of_eq (by omega) b hrb
            have hab : a = b := Fin.ext (by rw [← hp1, ← hp2]; exact hval); subst hab
            have heq_eF : (u₁.iso a).1 = (u₂.iso a).1 := by dsimp [r] at hrb; omega
            refine ⟨heq_eF, ?_⟩; simp only [WalkTree.par, hpos, ↓reduceIte, ← heq_eF]
            exact hpr _ (by omega)
        have heF_eq (a : Fin t) (ha : (d₁.iso a).1 ≤ s ∨ (d₂.iso a).1 ≤ s) :
            (d₁.iso a).1 = (d₂.iso a).1 ∧ d₁.par a = d₂.par a :=
          ha.elim (heF_one d₁ d₂ htags hprev a) fun h2 ↦
            let ⟨e1, e2⟩ := heF_one d₂ d₁ htags.symm (fun r hr ↦ (hprev r hr).symm) a h2
            ⟨e1.symm, e2.symm⟩
        have hseen (r : ℕ) (hr : r ≤ s) : (d₁.iso (d₁.path ⟨r, by omega⟩)).1 ≤ s := by
          by_contra hgt; push Not at hgt
          exact (d₁.path_lt_of_lt_iso _ ⟨r, by omega⟩ (lt_of_le_of_lt hr hgt)).ne rfl
        have hpar_iter (x : Fin t) (hx : (d₁.iso x).1 ≤ s) (n : ℕ) :
            d₁.par^[n] x = d₂.par^[n] x ∧ (d₁.iso (d₁.par^[n] x)).1 ≤ s := by
          induction n with
          | zero => exact ⟨rfl, hx⟩
          | succ n ihn =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihn.1]
            refine ⟨(heF_eq _ (Or.inl ihn.2)).2, ?_⟩
            by_cases h0 : 0 < (d₁.par^[n] x).1
            · exact le_trans (d₁.iso.monotone (d₁.par_lt hk _ h0).le) ihn.2
            · rw [show d₁.par^[n] x = ⟨0, ht1⟩ from Fin.ext (by dsimp; omega)]
              simp [WalkTree.par, d₁.iso_zero hk]
        have htag_cases : d₁.tag sf = 0 ∨ d₁.tag sf = 1 ∨ d₁.tag sf = 2 ∨ d₁.tag sf = 3 := by
          match d₁.tag sf with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp
        rcases htag_cases with htag1 | htag1 | htag1 | htag1
        · exact Fin.ext (by
            rw [d₁.tag_first_val hk sf htag1, d₂.tag_first_val hk sf (htags ▸ htag1), htags])
        · rw [d₁.tag_secDown sf htag1, d₂.tag_secDown sf (htags ▸ htag1), ← hprev s le_rfl]
          exact (heF_eq _ (Or.inl (hseen s le_rfl))).2
        · have htag2 : d₂.tag sf = 2 := htags ▸ htag1
          have hcand_eq (r : Fin (2 * k)) (hr : r.1 ≤ s) : d₁.cand r = d₂.cand r := by
            ext v
            have hcl : v ∈ d₁.closed r ↔ v ∈ d₂.closed r := by
              simp only [WalkTree.closed, Finset.mem_filter, Finset.mem_univ, true_and, htags]
              refine and_congr_right fun _ ↦ exists_congr fun q ↦ and_congr_right fun hqr ↦ ?_
              rw [hprev q.1 (by omega), hprev (q.1 + 1) (by omega)]
            have hex_iff : (∃ x ∈ d₁.exTails r, d₁.anc v x) ↔ (∃ x ∈ d₂.exTails r, d₂.anc v x) := by
              simp only [WalkTree.exTails, WalkTree.anc, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, exists_exists_and_eq_and, htags]
              refine exists_congr fun q ↦ and_congr_right fun ⟨hqr, _⟩ ↦ ?_
              rw [← hprev q.1 (by omega)]
              exact exists_congr fun n ↦ by rw [(hpar_iter _ (hseen q.1 (by omega)) n.1).1]
            simp only [WalkTree.cand, Finset.mem_filter, Finset.mem_univ, true_and, hcl,
              ← hprev r.1 hr]
            constructor
            · rintro ⟨hv0, hpar, hncl, x, hx, n, hnx⟩
              obtain ⟨q, hq, rfl⟩ := mem_image.mp hx; have hqr := (mem_filter.mp hq).2.1
              have hv_seen := hnx ▸ (hpar_iter _ (hseen q.1 (by omega)) n.1).2
              exact ⟨hv0, (heF_eq v (Or.inl hv_seen)).2 ▸ hpar, hncl, hex_iff.mp ⟨_, hx, n, hnx⟩⟩
            · rintro ⟨hv0, hpar, hncl, hanc2⟩
              obtain ⟨x, hx, n, hnx⟩ := hex_iff.mpr hanc2
              obtain ⟨q, hq, rfl⟩ := mem_image.mp hx; have hqr := (mem_filter.mp hq).2.1
              have hv_seen := hnx ▸ (hpar_iter _ (hseen q.1 (by omega)) n.1).2
              exact ⟨hv0, (heF_eq v (Or.inl hv_seen)).2.symm ▸ hpar, hncl, ⟨_, hx, n, hnx⟩⟩
          have hcsf := hcand_eq sf le_rfl; have hm1 := d₁.tag_secUp_mem hk sf htag1
          have hm2 := d₂.tag_secUp_mem hk sf htag2
          by_cases h2c : 2 ≤ (d₁.cand sf).card
          · have hlt_eq : d₁.br.filter (· < sf) = d₂.br.filter (· < sf) := by
              ext r; simp only [WalkTree.br, Finset.mem_filter, Finset.mem_univ, true_and, htags]
              exact and_congr_left fun hrs ↦ and_congr_right fun _ ↦ by
                rw [hcand_eq r (Nat.le_of_lt hrs)]
            obtain ⟨h1, hg1⟩ := sort_get_card_filter_lt d₁.br
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htag1, h2c⟩)
            obtain ⟨h2, hg2⟩ := sort_get_card_filter_lt d₂.br
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htag2, hcsf ▸ h2c⟩)
            let idx := (d₁.br.filter (· < sf)).card
            have hidx_eq : idx = (d₂.br.filter (· < sf)).card := congr_arg Finset.card hlt_eq
            have h1' : idx < (d₁.br.sort (· ≤ ·)).length := h1
            have h2' : idx < (d₂.br.sort (· ≤ ·)).length := hidx_eq ▸ h2
            have hval := congr_fun hbrD ⟨idx, lt_of_lt_of_le (by rwa [Finset.length_sort] at h1')
              (d₁.card_br_le hk ht2 w₁.2)⟩
            dsimp only [encodeWalk] at hval; rw [dite_eq_left h1', dite_eq_left h2'] at hval
            have hg2' : (d₂.br.sort (· ≤ ·))[idx]'h2' = sf := by simp only [idx, hidx_eq]; exact hg2
            change d₁.path ⟨((d₁.br.sort (· ≤ ·))[idx]'h1').1 + 1, _⟩ =
              d₂.path ⟨((d₂.br.sort (· ≤ ·))[idx]'h2').1 + 1, _⟩ at hval
            exact (congrArg d₁.path (Fin.ext (congrArg (· + 1) (congrArg Fin.val hg1.symm)))).trans
              (hval.trans (congrArg d₂.path (Fin.ext (congrArg (· + 1) (congrArg Fin.val hg2')))))
          · exact Finset.card_le_one.mp (by omega : (d₁.cand sf).card ≤ 1) _ hm1 _ (hcsf.symm ▸ hm2)
        · have hex_eq : d₁.ex = d₂.ex := by simp only [WalkTree.ex, htags]
          obtain ⟨h1, hg1⟩ := sort_get_card_filter_lt d₁.ex
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htag1⟩)
          let idx := (d₁.ex.filter (· < sf)).card
          have h1' : idx < (d₁.ex.sort (· ≤ ·)).length := h1
          have h2 : idx < (d₂.ex.sort (· ≤ ·)).length := hex_eq ▸ h1'
          have hval := congr_fun hexD ⟨idx, lt_of_lt_of_le (by rwa [Finset.length_sort] at h1)
            (d₁.card_ex hk ht2 w₁.2).le⟩
          dsimp only [encodeWalk] at hval; rw [dite_eq_left h1', dite_eq_left h2] at hval
          have hg2 : (d₂.ex.sort (· ≤ ·))[idx]'h2 = sf := by
            convert hg1 using 2; exact congrArg (fun S : Finset _ ↦ S.sort (· ≤ ·)) hex_eq.symm
          change d₁.path ⟨((d₁.ex.sort (· ≤ ·))[idx]'h1').1 + 1, _⟩ =
            d₂.path ⟨((d₂.ex.sort (· ≤ ·))[idx]'h2).1 + 1, _⟩ at hval
          exact (congrArg d₁.path (Fin.ext (congrArg (· + 1) (congrArg Fin.val hg1.symm)))).trans
            (hval.trans (congrArg d₂.path (Fin.ext (congrArg (· + 1) (congrArg Fin.val hg2)))))
  apply Subtype.ext; funext s; change d₁.w s = d₂.w s
  rw [← d₁.lab_path s, ← d₂.lab_path s, hlab, hp_eq s.1 (Nat.le_of_lt s.2)]
end WalkEncoding

/-- **Tree-geodesic counting bound**: the number of length-`2 * k` closed walks on `Fin N` with
`t` distinct vertices (`1 ≤ t ≤ k + 1`) and every traversed undirected edge used at least twice
is at most `16 ^ k * N ^ t * (2 * k) ^ (2 * (2 * k - 2 * (t - 1)))`. -/
public theorem card_survivingWalks_le {N k t : ℕ} (hk : 1 ≤ k) (ht1 : 1 ≤ t) (ht2 : t ≤ k + 1) :
    (survivingWalks N k t).card ≤
      16 ^ k * N ^ t * (2 * k) ^ (2 * (2 * k - 2 * (t - 1))) := by
  let g := 2 * k - 2 * (t - 1)
  have hle : (survivingWalks N k t).card ≤
      Fintype.card ((Fin t → Fin N) × (Fin (2 * k) → Fin 4) ×
        (Fin g → Fin t) × (Fin g → Fin t)) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective _ (encodeWalk_inj hk ht1 ht2)
  have hcode : Fintype.card
      ((Fin t → Fin N) × (Fin (2 * k) → Fin 4) × (Fin g → Fin t) × (Fin g → Fin t)) =
      16 ^ k * N ^ t * t ^ (2 * g) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [show (4 : ℕ) ^ (2 * k) = 16 ^ k by rw [pow_mul]; norm_num,
      show t ^ g * t ^ g = t ^ (2 * g) by rw [← pow_add, two_mul]]; ring
  exact hle.trans (hcode ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : t ≤ 2 * k) _))

/-! ### General high-moment trace bounds and spectral-norm tail bounds -/

private lemma walk_prod_eq_edge_prod {N m : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hreal : ∀ i j : Fin N, (A i j).im = 0) (w : Fin m → Fin N) :
    (∏ s : Fin m, A (w s) (w (cyclicNext s))) =
      ∏ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (A e.1.1 e.1.2) ^ (walkEdgeMult w e) := by
  have hentry (u v : Fin N) : A u v = A (canonEdge u v).1.1 (canonEdge u v).1.2 := by
    by_cases huv : u ≤ v
    · simp [canonEdge, huv]
    · simp only [canonEdge, huv, ↓reduceDIte]; have hh := hA.apply u v
      rw [Complex.star_def, Complex.conj_eq_iff_im.mpr (hreal v u)] at hh; exact hh.symm
  calc ∏ s : Fin m, A (w s) (w (cyclicNext s))
      = ∏ s : Fin m, A (canonEdge (w s) (w (cyclicNext s))).1.1
          (canonEdge (w s) (w (cyclicNext s))).1.2 := Finset.prod_congr rfl fun _ _ ↦ hentry _ _
    _ = ∏ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, ∏ _s ∈ Finset.univ.filter
          (fun s : Fin m ↦ canonEdge (w s) (w (cyclicNext s)) = e), A e.1.1 e.1.2 := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun s ↦ canonEdge (w s) (w (cyclicNext s)))
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ hs ↦ by
          rw [(Finset.mem_filter.mp hs).2]
    _ = ∏ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (A e.1.1 e.1.2) ^ (walkEdgeMult w e) :=
        Finset.prod_congr rfl fun _ _ ↦ by rw [Finset.prod_const, walkEdgeMult]
private lemma integrable_closedWalk_of_moments {Ω : Type*} [MeasurableSpace Ω] {N m : ℕ}
    (hm : 1 ≤ m) {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hmeas : ∀ i j, Measurable fun ω ↦ H ω i j)
    (hint : ∀ i j, Integrable (fun ω ↦ ‖H ω i j‖ ^ m) P) (w : Fin m → Fin N) :
    Integrable (fun ω ↦ ∏ s : Fin m, H ω (w s) (w (cyclicNext s))) P :=
  (integrable_finsetSum Finset.univ fun s _ ↦ hint (w s) (w (cyclicNext s))).mono'
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ ↦
      (hmeas (w s) (w (cyclicNext s))).aestronglyMeasurable)
    (.of_forall fun ω ↦ by
      rw [norm_prod]
      obtain ⟨s₀, _, hs₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
        (fun s ↦ ‖H ω (w s) (w (cyclicNext s))‖) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun s _ ↦ hs₀ s (Finset.mem_univ s)).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]) |>.trans
        (Finset.single_le_sum (fun _ _ ↦ pow_nonneg (norm_nonneg _) m) (Finset.mem_univ s₀)))
private lemma max_sq_eq {M v : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v) :
    (max M (Real.sqrt v)) ^ 2 = max (M ^ 2) v := by
  rcases le_total M (Real.sqrt v) with h | h
  · rw [max_eq_right h, Real.sq_sqrt hv, max_eq_right]
    exact (pow_le_pow_left₀ hM h 2).trans_eq (Real.sq_sqrt hv)
  · rw [max_eq_left h, max_eq_left]
    exact (Real.sq_sqrt hv).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg v) h 2)
private lemma integral_closedWalk_norm_le_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {N k t : ℕ} (hk : 1 ≤ k) {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {v M : ℝ}
    (hherm : ∀ ω, (H ω).IsHermitian) (hreal : ∀ ω (i j : Fin N), (H ω i j).im = 0)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (hindep : iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H ω p.1.1 p.1.2) P)
    (hv : 0 ≤ v) (hM : 0 ≤ M)
    (hmom : ∀ (i j : Fin N) (r : ℕ), 2 ≤ r → r ≤ 2 * k →
      ∫ ω, ‖H ω i j‖ ^ r ∂P ≤ v * M ^ (r - 2))
    {w : Fin (2 * k) → Fin N} (hw : w ∈ survivingWalks N k t) :
    ‖∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (cyclicNext s)) ∂P‖ ≤
      v ^ (t - 1) * max (M ^ 2) v ^ (k - (t - 1)) := by
  obtain ⟨hcard, hmult⟩ := mem_survivingWalks_iff_canonEdge.mp hw
  simp_rw [fun ω ↦ walk_prod_eq_edge_prod (hherm ω) (hreal ω) w]
  rw [hindep.integral_fun_prod_comp (fun e ↦ (hmeas e.1.1 e.1.2).aemeasurable)
    (fun e ↦ (continuous_pow (walkEdgeMult w e)).aestronglyMeasurable),
    (Finset.prod_subset (Finset.subset_univ _) fun e _ he ↦ by
      have h0 : walkEdgeMult w e = 0 := by
        rw [walkEdgeMult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _ hse; exact he (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hse⟩)
      simp [h0]).symm, norm_prod]
  let M' := max M (Real.sqrt v); have hM'_nn : 0 ≤ M' := le_trans hM (le_max_left _ _)
  have hv_le : v ≤ M' ^ 2 := by rw [max_sq_eq hM hv]; exact le_max_right _ _
  have hfactor (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (he : e ∈ walkUsedEdges w) :
      ‖∫ ω, H ω e.1.1 e.1.2 ^ walkEdgeMult w e ∂P‖ ≤ v * M' ^ (walkEdgeMult w e - 2) := by
    have hr_le : walkEdgeMult w e ≤ 2 * k :=
      (Finset.single_le_sum (f := walkEdgeMult w) (fun _ _ ↦ Nat.zero_le _) he).trans_eq
        (sum_walkEdgeMult w)
    calc ‖∫ ω, H ω e.1.1 e.1.2 ^ walkEdgeMult w e ∂P‖
        ≤ ∫ ω, ‖H ω e.1.1 e.1.2 ^ walkEdgeMult w e‖ ∂P := norm_integral_le_integral_norm _
      _ = ∫ ω, ‖H ω e.1.1 e.1.2‖ ^ walkEdgeMult w e ∂P := by simp_rw [norm_pow]
      _ ≤ v * M ^ (walkEdgeMult w e - 2) := hmom e.1.1 e.1.2 _ (hmult e he) hr_le
      _ ≤ v * M' ^ (walkEdgeMult w e - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM (le_max_left _ _) _) hv
  let e_cnt := (walkUsedEdges w).card
  have hprod_le : (∏ e ∈ walkUsedEdges w, ‖∫ ω, H ω e.1.1 e.1.2 ^ walkEdgeMult w e ∂P‖) ≤
      v ^ e_cnt * M' ^ (2 * k - 2 * e_cnt) := by
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfactor).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]; congr 2
    have hsum_add : (∑ e ∈ walkUsedEdges w, (walkEdgeMult w e - 2)) + 2 * e_cnt = 2 * k := by
      rw [show 2 * e_cnt = ∑ _e ∈ walkUsedEdges w, 2 by
          rw [Finset.sum_const, smul_eq_mul, mul_comm], ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun e he ↦ Nat.sub_add_cancel (hmult e he)).trans
        (sum_walkEdgeMult w)
    omega
  have he_ge : t - 1 ≤ e_cnt := hcard ▸ card_vertices_sub_one_le_card_edges (by omega : 1 ≤ 2 * k) w
  have he_le : 2 * e_cnt ≤ 2 * k :=
    (show 2 * e_cnt = ∑ _e ∈ walkUsedEdges w, 2 by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]).trans_le
      ((Finset.sum_le_sum fun e he ↦ hmult e he).trans_eq (sum_walkEdgeMult w))
  let d := e_cnt - (t - 1)
  have hstep_d : v ^ e_cnt * M' ^ (2 * k - 2 * e_cnt) ≤
      v ^ (t - 1) * M' ^ (2 * k - 2 * (t - 1)) := by
    rw [show v ^ e_cnt = v ^ (t - 1) * v ^ d by rw [← pow_add, show t - 1 + d = e_cnt by omega],
        show M' ^ (2 * k - 2 * (t - 1)) = M' ^ (2 * k - 2 * e_cnt) * M' ^ (2 * d) by
          rw [← pow_add, show 2 * k - 2 * e_cnt + 2 * d = 2 * k - 2 * (t - 1) by omega], mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hv _)
    rw [mul_comm (M' ^ (2 * k - 2 * e_cnt)), pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hv_le d) (pow_nonneg hM'_nn _)
  refine hprod_le.trans (hstep_d.trans_eq ?_)
  rw [show 2 * k - 2 * (t - 1) = 2 * (k - (t - 1)) by omega, pow_mul, max_sq_eq hM hv]

/-- **General high-moment trace bound**: let `H : Ω → Matrix (Fin N) (Fin N) ℂ` (`k ≥ 1`)
be a real symmetric random matrix with measurable, mutually independent, centered upper-triangular
entries having finite `(2 * k)`-th moments and satisfying `∫ ω, ‖H ω i j‖ ^ r ∂P ≤ v * M ^ (r - 2)`
for all `2 ≤ r ≤ 2 * k` (`0 ≤ v`, `0 ≤ M`). Then `E[Re Tr(H ^ (2 * k))]` is at most
`(k + 1) * N * (16 * max (N * v) ((2 * k) ^ 4 * max (M ^ 2) v)) ^ k`. -/
public theorem integral_trace_pow_two_mul_re_le_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} (hk : 1 ≤ k) {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {v M : ℝ}
    (hherm : ∀ ω, (H ω).IsHermitian) (hreal : ∀ ω (i j : Fin N), (H ω i j).im = 0)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (hindep : iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H ω p.1.1 p.1.2) P)
    (hmean : ∀ i j : Fin N, ∫ ω, H ω i j ∂P = 0)
    (hint : ∀ i j : Fin N, Integrable (fun ω ↦ ‖H ω i j‖ ^ (2 * k)) P)
    (hv : 0 ≤ v) (hM : 0 ≤ M)
    (hmom : ∀ (i j : Fin N) (r : ℕ), 2 ≤ r → r ≤ 2 * k →
      ∫ ω, ‖H ω i j‖ ^ r ∂P ≤ v * M ^ (r - 2)) :
    ∫ ω, ((H ω ^ (2 * k)).trace).re ∂P ≤
      ((k : ℝ) + 1) * (N : ℝ) *
        (16 * max ((N : ℝ) * v) ((2 * (k : ℝ)) ^ 4 * max (M ^ 2) v)) ^ k := by
  have hwalk_int (w : Fin (2 * k) → Fin N) :=
    integrable_closedWalk_of_moments (by omega : 1 ≤ 2 * k) hmeas hint w
  rw [show ∫ ω, ((H ω ^ (2 * k)).trace).re ∂P =
      (∑ w : Fin (2 * k) → Fin N,
        ∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (cyclicNext s)) ∂P).re by
    simp_rw [trace_pow_eq_sum_closedWalks (by omega : 1 ≤ 2 * k)]
    rw [← integral_finsetSum _ fun w _ ↦ hwalk_int w]
    exact Complex.reCLM.integral_comp_comm
      (integrable_finsetSum Finset.univ fun w _ ↦ hwalk_int w)]
  let allSurv := Finset.univ.filter fun w : Fin (2 * k) → Fin N ↦
    ∀ e ∈ walkUsedEdges w, 2 ≤ walkEdgeMult w e
  have hsum_surv : (∑ w : Fin (2 * k) → Fin N,
      ∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (cyclicNext s)) ∂P) =
      ∑ w ∈ allSurv, ∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (cyclicNext s)) ∂P :=
    (Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ by
      simp only [allSurv, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hw
      obtain ⟨e₀, he₀, hlt2⟩ := hw
      have hpos_m : 0 < walkEdgeMult w e₀ := by
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp he₀
        exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      simp_rw [fun ω ↦ walk_prod_eq_edge_prod (hherm ω) (hreal ω) w]
      rw [hindep.integral_fun_prod_comp (fun e ↦ (hmeas e.1.1 e.1.2).aemeasurable)
        (fun e ↦ (continuous_pow (walkEdgeMult w e)).aestronglyMeasurable)]
      exact Finset.prod_eq_zero (Finset.mem_univ e₀)
        (by rw [show walkEdgeMult w e₀ = 1 by omega]; simp [hmean])).symm
  rw [hsum_surv]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hpart : ∀ w ∈ allSurv,
      (Finset.univ.image w).card ∈ Finset.Icc 1 (k + 1) := fun w hw ↦ by
    have hge1 : 1 ≤ (Finset.univ.image w).card := Finset.card_pos.mpr ⟨w ⟨0, by omega⟩,
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    have h1 := card_vertices_sub_one_le_card_edges (by omega : 1 ≤ 2 * k) w
    have h2 : 2 * (walkUsedEdges w).card ≤ 2 * k :=
      (show 2 * (walkUsedEdges w).card = ∑ _e ∈ walkUsedEdges w, 2 by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]).trans_le
        ((Finset.sum_le_sum fun e he ↦ (Finset.mem_filter.mp hw).2 e he).trans_eq
          (sum_walkEdgeMult w))
    exact Finset.mem_Icc.mpr ⟨hge1, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hpart]
  set Q : ℝ := max ((N : ℝ) * v) ((2 * (k : ℝ)) ^ 4 * max (M ^ 2) v)
  have hQ_nn : 0 ≤ Q := le_trans (by positivity) (le_max_left _ _)
  have hterm (t : ℕ) (ht : t ∈ Finset.Icc 1 (k + 1)) :
      (∑ w ∈ allSurv.filter (fun w ↦ (Finset.univ.image w).card = t),
        ‖∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (cyclicNext s)) ∂P‖) ≤ (N : ℝ) * (16 * Q) ^ k := by
    have ht1 := (Finset.mem_Icc.mp ht).1; have ht2 := (Finset.mem_Icc.mp ht).2
    rw [show allSurv.filter (fun w ↦ (Finset.univ.image w).card = t) = survivingWalks N k t by
      ext w; simp only [allSurv, mem_survivingWalks_iff_canonEdge, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto]
    let r := t - 1; let j := k - r; let g := 2 * k - 2 * r
    have hsum_le : (∑ w ∈ survivingWalks N k t,
          ‖∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (cyclicNext s)) ∂P‖) ≤
        ((survivingWalks N k t).card : ℝ) * (v ^ r * max (M ^ 2) v ^ j) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun w hw ↦
        integral_closedWalk_norm_le_of_moments hk hherm hreal hmeas hindep hv hM hmom hw
    have hcard_r : ((survivingWalks N k t).card : ℝ) ≤
        16 ^ k * (N : ℝ) ^ t * (2 * (k : ℝ)) ^ (2 * g) := by
      exact_mod_cast card_survivingWalks_le (N := N) hk ht1 ht2
    have hQ_bound : ((N : ℝ) * v) ^ r * ((2 * (k : ℝ)) ^ 4 * max (M ^ 2) v) ^ j ≤ Q ^ k :=
      (mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_left _ _) r)
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) j) (by positivity)
        (pow_nonneg hQ_nn r)).trans_eq (by rw [← pow_add, show r + j = k by omega])
    calc (∑ w ∈ survivingWalks N k t,
            ‖∫ ω, ∏ s : Fin (2 * k), H ω (w s) (w (cyclicNext s)) ∂P‖)
        ≤ (16 ^ k * (N : ℝ) ^ t * (2 * (k : ℝ)) ^ (2 * g)) * (v ^ r * max (M ^ 2) v ^ j) :=
          hsum_le.trans (mul_le_mul_of_nonneg_right hcard_r (by positivity))
      _ = (N : ℝ) * 16 ^ k * (((N : ℝ) * v) ^ r * ((2 * (k : ℝ)) ^ 4 * max (M ^ 2) v) ^ j) := by
          rw [show (N : ℝ) ^ t = (N : ℝ) * (N : ℝ) ^ r by
                rw [← pow_succ', show r + 1 = t by omega],
              show 2 * g = 4 * j by omega, pow_mul ((2 * (k : ℝ))) 4 j, mul_pow (N : ℝ) v r,
              mul_pow ((2 * (k : ℝ)) ^ 4) (max (M ^ 2) v) j]; ring
      _ ≤ (N : ℝ) * 16 ^ k * Q ^ k := mul_le_mul_of_nonneg_left hQ_bound (by positivity)
      _ = (N : ℝ) * (16 * Q) ^ k := by rw [mul_pow, mul_assoc]
  exact (Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_const, Nat.card_Icc, show k + 1 + 1 - 1 = k + 1 by omega, nsmul_eq_mul]
    push_cast; ring)

/-- **General non-asymptotic Markov spectral-norm tail bound**: under the hypotheses of
`PaperLib.ProbabilityTheory.integral_trace_pow_two_mul_re_le_of_moments` with `1 ≤ N`, for every
threshold `t > 0`, `P.real {ω | t < ‖H ω‖}` is at most
`(k + 1) * N * (16 * max (N * v) ((2 * k) ^ 4 * max (M ^ 2) v) / t ^ 2) ^ k`. -/
public theorem measureReal_l2_opNorm_gt_le_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {v M t : ℝ}
    (hherm : ∀ ω, (H ω).IsHermitian) (hreal : ∀ ω (i j : Fin N), (H ω i j).im = 0)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (hindep : iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H ω p.1.1 p.1.2) P)
    (hmean : ∀ i j : Fin N, ∫ ω, H ω i j ∂P = 0)
    (hint : ∀ i j : Fin N, Integrable (fun ω ↦ ‖H ω i j‖ ^ (2 * k)) P)
    (hv : 0 ≤ v) (hM : 0 ≤ M) (ht : 0 < t)
    (hmom : ∀ (i j : Fin N) (r : ℕ), 2 ≤ r → r ≤ 2 * k →
      ∫ ω, ‖H ω i j‖ ^ r ∂P ≤ v * M ^ (r - 2)) :
    P.real {ω | t < ‖H ω‖} ≤
      ((k : ℝ) + 1) * (N : ℝ) *
        (16 * max ((N : ℝ) * v) ((2 * (k : ℝ)) ^ 4 * max (M ^ 2) v) / t ^ 2) ^ k := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hnorm_le_tr (ω : Ω) : ‖H ω‖ ^ (2 * k) ≤ ((H ω ^ (2 * k)).trace).re :=
    l2_opNorm_pow_two_mul_le_trace_pow_re (hherm ω)
  have hint_tr : Integrable (fun ω ↦ ((H ω ^ (2 * k)).trace).re) P := by
    rw [show (fun ω ↦ ((H ω ^ (2 * k)).trace).re) = fun ω ↦ (∑ w : Fin (2 * k) → Fin N,
        ∏ s : Fin (2 * k), H ω (w s) (w (cyclicNext s))).re from
      funext fun ω ↦ congr_arg Complex.re (trace_pow_eq_sum_closedWalks (by omega) (H ω))]
    exact Complex.reCLM.integrable_comp (integrable_finsetSum Finset.univ fun w _ ↦
      integrable_closedWalk_of_moments (by omega) hmeas hint w)
  have hsub : {ω | t < ‖H ω‖} ⊆ {ω | t ^ (2 * k) ≤ ((H ω ^ (2 * k)).trace).re} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    exact (pow_le_pow_left₀ ht.le hω.le (2 * k)).trans (hnorm_le_tr ω)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω ↦ (pow_nonneg (norm_nonneg (H ω)) (2 * k)).trans (hnorm_le_tr ω))
    hint_tr (t ^ (2 * k))
  have htr_le := integral_trace_pow_two_mul_re_le_of_moments hk hherm hreal hmeas hindep hmean
    hint hv hM hmom
  refine (measureReal_mono hsub).trans ?_
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (sq_pos_of_pos ht) k), mul_comm,
    ← pow_mul t 2 k]
  exact hmarkov.trans htr_le
private lemma moment_bounds_of_wigner_bound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ M : ℝ}
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (hvar_ub : ∀ i j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P ≤ c₂ / (N : ℝ))
    (hM : 0 ≤ M) (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ M) :
    (∀ (i j : Fin N) (r : ℕ), Integrable (fun ω ↦ ‖H ω i j‖ ^ r) P) ∧
    (∀ (i j : Fin N) (r : ℕ), 2 ≤ r →
      ∫ ω, ‖H ω i j‖ ^ r ∂P ≤ (c₂ / (N : ℝ)) * M ^ (r - 2)) := by
  have hint : ∀ (i j : Fin N) (r : ℕ), Integrable (fun ω ↦ ‖H ω i j‖ ^ r) P := fun i j r ↦
    Integrable.of_bound ((hmeas i j).norm.pow_const r).aestronglyMeasurable (M ^ r)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) r)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound ω i j) r)
  refine ⟨hint, fun i j r hr ↦ ?_⟩
  calc ∫ ω, ‖H ω i j‖ ^ r ∂P
      ≤ ∫ ω, M ^ (r - 2) * ‖H ω i j‖ ^ 2 ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) r)
          ((hint i j 2).const_mul _) (.of_forall fun ω ↦ by
            dsimp only; rw [show r = (r - 2) + 2 by omega, pow_add]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hbound ω i j) _) (sq_nonneg _))
    _ = M ^ (r - 2) * ∫ ω, ‖H ω i j‖ ^ 2 ∂P := integral_const_mul _ _
    _ ≤ (c₂ / (N : ℝ)) * M ^ (r - 2) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hvar_ub i j) (pow_nonneg hM _)

/-- **High-moment trace bound for bounded real symmetric asymptotic Wigner matrices**:
under `‖H ω i j‖ ≤ M` (`0 ≤ M`) and `(2 * k) ^ 4 * max (M ^ 2) (c₂ / N) ≤ c₂`, we have
`∫ ω, ((H ω ^ (2 * k)).trace).re ∂P ≤ (k + 1) * N * (16 * c₂) ^ k`. -/
public theorem integral_trace_pow_two_mul_re_le {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    (hN : 1 ≤ N) (hk : 1 ≤ k) {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {c₁ c₂ c₃ M : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hsym : IsRealSymmetricEnsemble H)
    (hM : 0 ≤ M) (hbound : ∀ ω i j, ‖H ω i j‖ ≤ M)
    (hsmall : (2 * (k : ℝ)) ^ 4 * max (M ^ 2) (c₂ / (N : ℝ)) ≤ c₂) :
    ∫ ω, ((H ω ^ (2 * k)).trace).re ∂P ≤ ((k : ℝ) + 1) * (N : ℝ) * (16 * c₂) ^ k := by
  obtain ⟨hc₁, hc₁₂, _, hherm, hmeas, hindep, _, hmean, _, _, hvar_ub⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hreal := (isRealSymmetricEnsemble_def H).mp hsym
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hint, hmom⟩ := moment_bounds_of_wigner_bound hmeas hvar_ub hM hbound
  have hle := integral_trace_pow_two_mul_re_le_of_moments hk hherm hreal hmeas hindep hmean
    (fun i j ↦ hint i j (2 * k)) (by positivity) hM (fun i j r hr _ ↦ hmom i j r hr)
  rwa [mul_div_cancel₀ c₂ hNpos.ne', max_eq_left hsmall] at hle
private lemma eventually_mul_log_add_le_rpow {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∀ᶠ x : ℝ in Filter.atTop, a * Real.log x + b ≤ x ^ α := by
  have ht := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / (2 * a) by
    positivity)), (tendsto_rpow_atTop hα).eventually_ge_atTop (2 * max b 1),
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx hxpow hx1
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1; have h1 := Metric.mem_ball.mp hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hx1) (by positivity))]
    at h1
  have h2 : a * Real.log x ≤ x ^ α / 2 :=
    (mul_le_mul_of_nonneg_left ((div_lt_iff₀ (by positivity)).mp h1).le ha.le).trans_eq
      (by field_simp [ha.ne'])
  linarith [le_max_left b 1]

/-- **Superpolynomial spectral-norm tail bound for arbitrary threshold `t > 4 √c₂` and general
entry moment growth**: if `c₂ > 0`, `t > 4 √c₂`, `D > 0`, and `M : ℕ → ℝ` is nonnegative with
`(Real.log N) ^ 2 * M N → 0` as `N → ∞`, then there exists `N₀` such that every real symmetric
random `N × N` matrix (`N ≥ N₀`) with measurable, centered, mutually independent upper-triangular
entries satisfying `∫ ω, ‖H ω i j‖ ^ r ∂P ≤ (c₂ / N) * (M N) ^ (r - 2)` for all `r ≥ 2` obeys
`P.real {ω | t < ‖H ω‖} ≤ N ^ (-D)`. -/
public theorem measureReal_l2_opNorm_gt_le_of_tendsto_log_sq {c₂ t D : ℝ} {M : ℕ → ℝ}
    (hc₂ : 0 < c₂) (ht : 4 * Real.sqrt c₂ < t) (hD : 0 < D) (hM_nn : ∀ N, 0 ≤ M N)
    (hM_lim : Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2 * M N)
      Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {H : Ω → Matrix (Fin N) (Fin N) ℂ},
        (∀ ω, (H ω).IsHermitian) → (∀ ω (i j : Fin N), (H ω i j).im = 0) →
        (∀ i j : Fin N, Measurable fun ω ↦ H ω i j) →
        iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H ω p.1.1 p.1.2) P →
        (∀ i j : Fin N, ∫ ω, H ω i j ∂P = 0) →
        (∀ (i j : Fin N) (r : ℕ), 2 ≤ r → Integrable (fun ω ↦ ‖H ω i j‖ ^ r) P) →
        (∀ (i j : Fin N) (r : ℕ), 2 ≤ r →
          ∫ ω, ‖H ω i j‖ ^ r ∂P ≤ (c₂ / (N : ℝ)) * (M N) ^ (r - 2)) →
        P.real {ω | t < ‖H ω‖} ≤ (N : ℝ) ^ (-D) := by
  have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht
  set q : ℝ := 16 * c₂ / t ^ 2; have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := by
    rw [div_lt_one (sq_pos_of_pos ht_pos)]
    have hsq := pow_lt_pow_left₀ ht (by positivity) (by norm_num : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt hc₂.le, show (4 : ℝ) ^ 2 = 16 by norm_num] at hsq
  set L : ℝ := Real.log q⁻¹; have hL_pos : 0 < L := Real.log_pos ((one_lt_inv₀ hq_pos).mpr hq_lt)
  set a : ℝ := (D + 2) / L; have ha_pos : 0 < a := by positivity
  have hM_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log (N : ℝ)) ^ 2 * M N ≤ Real.sqrt c₂ / (2 * (a + 1)) ^ 2 := by
    filter_upwards [hM_lim.eventually (Metric.ball_mem_nhds 0
      (show 0 < Real.sqrt c₂ / (2 * (a + 1)) ^ 2 by positivity))] with N hN
    have h1 := Metric.mem_ball.mp hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hM_nn N))] at h1
    exact h1.le
  have h4_ev : ∀ᶠ N : ℕ in Filter.atTop, (2 * (a + 1) * Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_mul_log_add_le_rpow (show (0 : ℝ) < 1 / 4 by norm_num)
        (show 0 < 2 * (a + 1) by positivity) (b := 0)), Filter.eventually_ge_atTop 3] with N hN hN3
    have hNpos : (0 : ℝ) < N := by positivity
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    exact (pow_le_pow_left₀ (by positivity) (by simpa using hN) 4).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num)
  have hk_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (a + 1) * Real.log (N : ℝ) + 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_mul_log_add_le_rpow
      (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < a + 1 by positivity) (b := 1))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((hM_ev.and h4_ev).and (hk_ev.and (Filter.eventually_ge_atTop 3)))
  refine ⟨N₀, fun {N} hN {Ω} _ {P} _ {H} hherm hreal hmeas hindep hmean hint hmom ↦ ?_⟩
  obtain ⟨⟨hMN, h4N⟩, ⟨hkN, hN3⟩⟩ := hN₀ N hN
  have hN1 : 1 ≤ N := (by omega); have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hlogN : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]; exact le_trans Real.exp_one_lt_d9.le (by linarith)
  let k : ℕ := Nat.ceil (a * Real.log (N : ℝ))
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have : a * Real.log (N : ℝ) ≤ 0 := Nat.ceil_eq_zero.mp h0; nlinarith
  have hk_ge : a * Real.log (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le : (k : ℝ) ≤ (a + 1) * Real.log (N : ℝ) := by
    have hlt : (k : ℝ) ≤ a * Real.log (N : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    nlinarith
  have h2kM : (2 * (k : ℝ)) ^ 4 * M N ^ 2 ≤ c₂ := by
    have h1 : (2 * (k : ℝ)) ^ 2 * M N ≤ Real.sqrt c₂ := by
      have hsq : (2 * (k : ℝ)) ^ 2 ≤ (2 * (a + 1)) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      calc (2 * (k : ℝ)) ^ 2 * M N
          ≤ (2 * (a + 1)) ^ 2 * ((Real.log (N : ℝ)) ^ 2 * M N) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsq (hM_nn N)
        _ ≤ (2 * (a + 1)) ^ 2 * (Real.sqrt c₂ / (2 * (a + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left hMN (by positivity)
        _ = Real.sqrt c₂ := by field_simp [(by positivity : (2 * (a + 1)) ^ 2 ≠ 0)]
    calc (2 * (k : ℝ)) ^ 4 * M N ^ 2 = ((2 * (k : ℝ)) ^ 2 * M N) ^ 2 := by ring
      _ ≤ (Real.sqrt c₂) ^ 2 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (hM_nn N)) h1 2
      _ = c₂ := Real.sq_sqrt hc₂.le
  have h2kv : (2 * (k : ℝ)) ^ 4 * (c₂ / (N : ℝ)) ≤ c₂ := by
    have h4k : (2 * (k : ℝ)) ^ 4 ≤ (N : ℝ) :=
      (pow_le_pow_left₀ (by positivity) (by nlinarith) 4).trans h4N
    rw [mul_div_assoc', div_le_iff₀ hNpos]; nlinarith
  have hmax_eq : max ((N : ℝ) * (c₂ / (N : ℝ)))
      ((2 * (k : ℝ)) ^ 4 * max (M N ^ 2) (c₂ / (N : ℝ))) = c₂ := by
    rw [mul_div_cancel₀ c₂ hNpos.ne', max_eq_left]
    rcases le_total (M N ^ 2) (c₂ / (N : ℝ)) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hmarkov := measureReal_l2_opNorm_gt_le_of_moments hN1 hk1 hherm hreal hmeas hindep hmean
    (fun i j ↦ hint i j (2 * k) (by omega)) (by positivity) (hM_nn N) ht_pos
    (fun i j r hr _ ↦ hmom i j r hr)
  rw [hmax_eq] at hmarkov
  have hqk : q ^ k ≤ (N : ℝ) ^ (-(D + 2)) := by
    rw [← Real.rpow_natCast q k, Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hNpos]
    refine Real.exp_le_exp.mpr ?_
    have hlogq : Real.log q = -L := by rw [show L = Real.log q⁻¹ from rfl, Real.log_inv]; ring
    have haL : (D + 2) * Real.log (N : ℝ) ≤ L * (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hk_ge hL_pos.le
      rwa [show L * (a * Real.log (N : ℝ)) = (D + 2) * Real.log (N : ℝ) by
        dsimp only [a]; field_simp [hL_pos.ne']] at h1
    rw [hlogq]; linarith
  have hk1_le : (k : ℝ) + 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith
  calc P.real {ω | t < ‖H ω‖} ≤ ((k : ℝ) + 1) * (N : ℝ) * q ^ k := hmarkov
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) * (N : ℝ) ^ (-(D + 2)) := by gcongr
    _ = (N : ℝ) ^ (-D - (1 : ℝ) / 2) := by
        rw [show (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) = (N : ℝ) ^ ((3 : ℝ) / 2) by
          conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]; norm_num, ← Real.rpow_add hNpos]; congr 1; ring
    _ ≤ (N : ℝ) ^ (-D) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- **Superpolynomial spectral-norm tail bound (`P(‖H‖ > t) ≤ N⁻ᴰ`) for arbitrary `t > 4 √c₂`**:
for every `c₂ > 0`, `t > 4 √c₂`, `φ > 0`, `B₀ ≥ 0`, and `D > 0`, there exists `N₀` such that
every real symmetric asymptotic Wigner matrix with `‖H_{ij}‖ ≤ B₀ N⁻ᵠ` satisfies
`P.real {ω | t < ‖H ω‖} ≤ N⁻ᴰ` for all `N ≥ N₀`. -/
public theorem measureReal_l2_opNorm_gt_le {c₂ t φ B₀ D : ℝ}
    (hc₂ : 0 < c₂) (ht : 4 * Real.sqrt c₂ < t) (hφ : 0 < φ) (hB₀ : 0 ≤ B₀) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
        {c₁ c₃ : ℝ},
        IsAsymptoticWignerMatrix H P c₁ c₂ c₃ → IsRealSymmetricEnsemble H →
        (∀ ω i j, ‖H ω i j‖ ≤ B₀ * (N : ℝ) ^ (-φ)) →
        P.real {ω | t < ‖H ω‖} ≤ (N : ℝ) ^ (-D) := by
  let M : ℕ → ℝ := fun N ↦ B₀ * (N : ℝ) ^ (-φ)
  have hM_nn : ∀ N, 0 ≤ M N := fun N ↦ by positivity
  have hM_lim : Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2 * M N)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x ↦ B₀ * (log x / x ^ (φ / 2)) ^ 2) Filter.atTop (nhds 0) := by
      simpa using
        ((isLittleO_log_rpow_atTop (half_pos hφ)).tendsto_div_nhds_zero.pow 2).const_mul B₀
    refine (h0.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; dsimp only [Function.comp_apply, M]
    rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (φ / 2)) 2, ← Real.rpow_mul hNpos.le,
      Nat.cast_ofNat, show φ / 2 * 2 = φ by ring, Real.rpow_neg hNpos.le, div_eq_mul_inv]; ring
  obtain ⟨N₀, hN₀⟩ := measureReal_l2_opNorm_gt_le_of_tendsto_log_sq hc₂ ht hD hM_nn hM_lim
  refine ⟨max 1 N₀, fun {N} hN {Ω} _ {P} {H} {c₁} {c₃} hW hsym hbound ↦ ?_⟩
  obtain ⟨_, _, _, hherm, hmeas, hindep, _, hmean, _, _, hvar_ub⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hreal := (isRealSymmetricEnsemble_def H).mp hsym
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨hint, hmom⟩ := moment_bounds_of_wigner_bound hmeas hvar_ub (hM_nn N) hbound
  exact hN₀ ((le_max_right 1 N₀).trans hN) hherm hreal hmeas hindep hmean
    (fun i j r _ ↦ hint i j r) hmom

/-! ### Non-vacuity sanity checks -/

example : (survivingWalks 1 1 1).Nonempty :=
  ⟨fun _ ↦ 0, mem_survivingWalks_iff.mpr ⟨by simp [Finset.image_const], fun _ ↦ by simp⟩⟩

example : ‖(0 : Matrix (Fin 1) (Fin 1) ℂ)‖ ^ (2 * 0) ≤
    (((0 : Matrix (Fin 1) (Fin 1) ℂ) ^ (2 * 0)).trace).re :=
  l2_opNorm_pow_two_mul_le_trace_pow_re Matrix.isHermitian_zero

end PaperLib.ProbabilityTheory
