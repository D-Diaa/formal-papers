module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Universal Superposition and the Kolmogorov–Arnold Representation Theorem

This module proves, under standard Lean axioms, the Kahane–Sprecher–Kolmogorov universal
monotone superposition theorem and the classical Kolmogorov–Arnold representation theorem on
compact boxes in $\mathbb{R}^n$, together with bivariate smoothness and single-ridge sharpness
witnesses.

Every multivariate continuous function $f : [0, 1]^n \to \mathbb{R}$ admits a representation
$$f(x) = \sum_{q = 0}^{2n} g\!\left(\sum_{p = 0}^{n - 1} \lambda_p \varphi_q(x_p)\right)$$
where the positive $\mathbb{Q}$-linearly independent weights $\lambda_p > 0$ and the continuous
monotone inner maps $\varphi_q : \mathbb{R} \to \mathbb{R}$ (mapping $[0, 1]$ into $[0, 1]$)
depend only on the dimension $n$, while $g : \mathbb{R} \to \mathbb{R}$ is continuous.

## Main results

- `PaperLib.KolmogorovArnold.exists_pos_linearIndependent_rat`: existence of $\mathbb{Q}$-linearly
  independent weights in $(0, 1]^n$.
- `PaperLib.KolmogorovArnold.exists_universal_monotone_superposition`: Kahane–Sprecher–Kolmogorov
  universal monotone superposition theorem on $[0, 1]^n$.
- `PaperLib.KolmogorovArnold.exists_kolmogorov_arnold_representation`: classical Kolmogorov–Arnold
  representation theorem on $[0, 1]^n$.
- `PaperLib.KolmogorovArnold.exists_kolmogorov_arnold_representation_Icc`: Kolmogorov–Arnold
  representation on arbitrary compact boxes $[a, b] \subseteq \mathbb{R}^n$ with $a \le b$.
- `PaperLib.KolmogorovArnold.exists_kolmogorov_arnold_representation_of_contDiffOn`: specialization
  to $C^k$ functions on $[0, 1]^n$.
- `PaperLib.KolmogorovArnold.mul_eq_two_term_smooth_superposition`: polarization identity
  expressing real multiplication as a two-term smooth superposition.
- `PaperLib.KolmogorovArnold.not_exists_single_continuous_ridge_mul`: impossibility of representing
  $(x_0, x_1) \mapsto x_0 x_1$ on $[0, 1]^2$ by a single continuous ridge term
  $\Phi(\varphi_0(x_0) + \varphi_1(x_1))$.

## References

- A. N. Kolmogorov, *On the representation of continuous functions of many variables by
  superposition of continuous functions of one variable and addition*, Dokl. Akad. Nauk SSSR
  114 (1957), 953–956.
- V. I. Arnold, *On functions of three variables*, Dokl. Akad. Nauk SSSR 114 (1957), 679–681.
- D. A. Sprecher, *On the structure of continuous functions of several variables*, Trans. Amer.
  Math. Soc. 115 (1965), 340–355, `doi:10.1090/s0002-9947-1965-0210852-x`.
- J.-P. Kahane, *Sur le théorème de superposition de Kolmogorov*, J. Approx. Theory 13 (1975),
  229–234, `doi:10.1016/0021-9045(75)90035-0`.
- G. G. Lorentz, M. von Golitschek, and Y. Makovoz, *Constructive Approximation: Advanced
  Problems*, Springer-Verlag, Berlin, 1996, `doi:10.1007/978-3-642-60932-9`.
- J. Braun and M. Griebel, *On a constructive proof of Kolmogorov's superposition theorem*,
  Constr. Approx. 30 (2009), 653–675, `doi:10.1007/s00365-009-9054-2`.

## Tags

Kolmogorov–Arnold superposition theorem, Hilbert's thirteenth problem, Baire category theorem,
universal approximation, neural networks
-/

public section

namespace PaperLib.KolmogorovArnold

open BoundedContinuousFunction Filter Function Metric Set Topology

/-! ### Rational Linear Independence of Positive Weights -/

section RationalLinearIndependence

/-- For every dimension $n \in \mathbb{N}$, there exist real weights
$\lambda : \mathrm{Fin}\, n \to \mathbb{R}$ with $0 < \lambda_p \le 1$ for all $p$ that are
linearly independent over $\mathbb{Q}$. -/
theorem exists_pos_linearIndependent_rat (n : ℕ) :
    ∃ lam : Fin n → ℝ, (∀ p, 0 < lam p ∧ lam p ≤ 1) ∧ LinearIndependent ℚ lam := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun p ↦ p.elim0, linearIndependent_empty_type⟩
  | succ m ih =>
    obtain ⟨lam, hlam, hli⟩ := ih
    let S : Set ℝ := (Submodule.span ℚ (range lam) : Set ℝ)
    have hS_eq : S = range (fun c : Fin m → ℚ ↦ ∑ i : Fin m, c i • lam i) := by
      ext x; exact Submodule.mem_span_range_iff_exists_fun ℚ
    have hS_cnt : S.Countable := hS_eq ▸ countable_range _
    have hnc : ¬ (Ioo (0 : ℝ) 1).Countable := by simp [Cardinal.Real.Ioo_countable_iff]
    have hex : ∃ c ∈ Ioo (0 : ℝ) 1, c ∉ S := by
      by_contra! hsub; exact hnc (hS_cnt.mono hsub)
    obtain ⟨c, ⟨hc0, hc1⟩, hcS⟩ := hex
    refine ⟨Fin.snoc lam c, fun p ↦ Fin.lastCases ?_ (fun i ↦ ?_) p, hli.finSnoc hcS⟩
    · rw [Fin.snoc_last]; exact ⟨hc0, hc1.le⟩
    · rw [Fin.snoc_castSucc]; exact hlam i

private lemma eq_of_sum_rat_mul_eq {n : ℕ} {lam : Fin n → ℝ} (hli : LinearIndependent ℚ lam)
    {r₁ r₂ : Fin n → ℚ}
    (hsum : ∑ p : Fin n, lam p * (r₁ p : ℝ) = ∑ p : Fin n, lam p * (r₂ p : ℝ)) :
    r₁ = r₂ := by
  funext p
  have h0 : ∑ i : Fin n, (r₁ i - r₂ i) • lam i = 0 := by
    have hterm : ∀ i : Fin n,
        (r₁ i - r₂ i) • lam i = lam i * (r₁ i : ℝ) - lam i * (r₂ i : ℝ) := fun i ↦ by
      rw [Rat.smul_def]; push_cast; ring
    simp_rw [hterm, Finset.sum_sub_distrib, sub_eq_zero]
    exact hsum
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (r₁ - r₂) h0 p)

end RationalLinearIndependence

/-! ### Staggered Ostrand–Kahane Bricks -/

section StaggeredBricks

private noncomputable def brickStep (N K : ℕ) : ℝ := 1 / ((N : ℝ) * (K : ℝ))

private lemma brickStep_pos {N K : ℕ} (hN : 0 < N) (hK : 0 < K) : 0 < brickStep N K := by
  unfold brickStep; positivity

private lemma mul_brickStep {N K : ℕ} (hN : 0 < N) (hK : 0 < K) :
    (N : ℝ) * (K : ℝ) * brickStep N K = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  unfold brickStep; field_simp

private lemma nat_mul_brickStep {N : ℕ} (hN : 0 < N) (K : ℕ) :
    (N : ℝ) * brickStep N K = 1 / (K : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold brickStep; field_simp

private noncomputable def brickLeft (N K : ℕ) (q : Fin N) (z : ℤ) : ℝ :=
  ((N : ℝ) * (z : ℝ) + (q.1 : ℝ)) * brickStep N K

private noncomputable def brickRight (N K : ℕ) (q : Fin N) (z : ℤ) : ℝ :=
  ((N : ℝ) * (z : ℝ) + (q.1 : ℝ) + (N : ℝ) - 1 / 2) * brickStep N K

private def zStart {N : ℕ} (q : Fin N) : ℤ := if q.1 = 0 then 0 else -1

private def zOf {N K : ℕ} (q : Fin N) (i : Fin (K + 1)) : ℤ := zStart q + (i.1 : ℤ)

private noncomputable def actLeft (N K : ℕ) (q : Fin N) (i : Fin (K + 1)) : ℝ :=
  max 0 (brickLeft N K q (zOf q i))

private noncomputable def actRight (N K : ℕ) (q : Fin N) (i : Fin (K + 1)) : ℝ :=
  min 1 (brickRight N K q (zOf q i))

private noncomputable def actBrick1D (N K : ℕ) (q : Fin N) (i : Fin (K + 1)) : Set ℝ :=
  Icc (actLeft N K q i) (actRight N K q i)

private lemma actLeft_zero {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (q : Fin N) :
    actLeft N K q 0 = 0 := by
  have hs : 0 < brickStep N K := brickStep_pos hN hK
  unfold actLeft brickLeft zOf zStart
  split_ifs with hq
  · simp [hq]
  · refine max_eq_left ?_
    have hq_lt : (q.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr q.2
    simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero, Int.cast_neg, Int.cast_one]
    nlinarith

private lemma actRight_last {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (q : Fin N) :
    actRight N K q (Fin.last K) = 1 := by
  have hN0 : 0 < N := by omega
  have hs : 0 < brickStep N K := brickStep_pos hN0 hK
  have hmul : (N : ℝ) * (K : ℝ) * brickStep N K = 1 := mul_brickStep hN0 hK
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold actRight brickRight zOf zStart
  refine min_eq_left ?_
  split_ifs with hq
  · simp only [hq, Fin.val_last, zero_add, Int.cast_natCast, CharP.cast_eq_zero, add_zero]
    nlinarith
  · have hq1 : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
    simp only [Fin.val_last, Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    nlinarith

private lemma brickRight_zOf_castSucc_bounds {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (q : Fin N) (j : Fin K) :
    0 < brickRight N K q (zOf q j.castSucc) ∧
      brickRight N K q (zOf q j.castSucc) ≤ 1 - (1 / 2) * brickStep N K := by
  have hN0 : 0 < N := by omega
  have hs : 0 < brickStep N K := brickStep_pos hN0 hK
  have hmul : (N : ℝ) * (K : ℝ) * brickStep N K = 1 := mul_brickStep hN0 hK
  have hrhs : 1 - (1 / 2) * brickStep N K = ((N : ℝ) * (K : ℝ) - 1 / 2) * brickStep N K := by
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hj_le : (j.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.2
  have hq_lt : (q.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast q.2
  rw [hrhs]
  unfold brickRight zOf zStart
  simp only [Fin.val_castSucc]
  split_ifs with hq
  · simp only [hq, zero_add, Int.cast_natCast, CharP.cast_eq_zero, add_zero]
    exact ⟨mul_pos (by nlinarith) hs, mul_le_mul_of_nonneg_right (by nlinarith) hs.le⟩
  · have hq1 : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
    simp only [Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    exact ⟨mul_pos (by nlinarith) hs, mul_le_mul_of_nonneg_right (by nlinarith) hs.le⟩

private lemma actRight_castSucc_eq {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (q : Fin N) (j : Fin K) :
    actRight N K q j.castSucc = brickRight N K q (zOf q j.castSucc) := by
  have hs : 0 < brickStep N K := brickStep_pos (by omega) hK
  have hb := (brickRight_zOf_castSucc_bounds hN hK q j).2
  exact min_eq_right (by linarith)

private lemma brickLeft_zOf_succ_eq_add {N K : ℕ} (q : Fin N) (j : Fin K) :
    brickLeft N K q (zOf q j.succ) =
      brickRight N K q (zOf q j.castSucc) + (1 / 2) * brickStep N K := by
  unfold brickLeft brickRight zOf
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, Int.cast_add,
    Int.cast_natCast]
  ring

private lemma actLeft_succ_eq {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (q : Fin N) (j : Fin K) :
    actLeft N K q j.succ = brickLeft N K q (zOf q j.succ) := by
  have hs : 0 < brickStep N K := brickStep_pos (by omega) hK
  have hb := (brickRight_zOf_castSucc_bounds hN hK q j).1
  have heq := brickLeft_zOf_succ_eq_add (K := K) q j
  exact max_eq_right (by linarith)

private lemma actRight_castSucc_lt_actLeft_succ {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (q : Fin N) (j : Fin K) :
    actRight N K q j.castSucc < actLeft N K q j.succ := by
  have hs : 0 < brickStep N K := brickStep_pos (by omega) hK
  rw [actLeft_succ_eq hN hK q j, actRight_castSucc_eq hN hK q j,
    brickLeft_zOf_succ_eq_add (K := K) q j]
  linarith

private lemma actLeft_le_actRight {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (q : Fin N) (i : Fin (K + 1)) :
    actLeft N K q i ≤ actRight N K q i := by
  have hN0 : 0 < N := by omega
  have hs : 0 < brickStep N K := brickStep_pos hN0 hK
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [actRight_last hN hK q]
    let jLast : Fin K := ⟨K - 1, by omega⟩
    have hlast : (Fin.last K : Fin (K + 1)) = jLast.succ := by ext; dsimp [jLast]; omega
    rw [hlast, actLeft_succ_eq hN hK q jLast, brickLeft_zOf_succ_eq_add]
    linarith [(brickRight_zOf_castSucc_bounds hN hK q jLast).2]
  · rw [actRight_castSucc_eq hN hK q j]
    refine max_le (brickRight_zOf_castSucc_bounds hN hK q j).1.le ?_
    unfold brickLeft brickRight; nlinarith

private lemma actLeft_mem_Icc {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (q : Fin N) (i : Fin (K + 1)) :
    actLeft N K q i ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, (actLeft_le_actRight hN hK q i).trans (min_le_left 1 _)⟩

private lemma actBrick1D_subset_Icc {N K : ℕ} (q : Fin N) (i : Fin (K + 1)) :
    actBrick1D N K q i ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦
  ⟨(le_max_left 0 _).trans ht.1, ht.2.trans (min_le_left 1 _)⟩

private lemma actRight_sub_actLeft_lt {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (q : Fin N) (i : Fin (K + 1)) :
    actRight N K q i - actLeft N K q i < 1 / (K : ℝ) := by
  have hN0 : 0 < N := by omega
  have hs : 0 < brickStep N K := brickStep_pos hN0 hK
  have hNs : (N : ℝ) * brickStep N K = 1 / (K : ℝ) := nat_mul_brickStep hN0 K
  have h1 : actRight N K q i ≤ brickRight N K q (zOf q i) := min_le_right 1 _
  have h2 : brickLeft N K q (zOf q i) ≤ actLeft N K q i := le_max_right 0 _
  have h3 : brickRight N K q (zOf q i) - brickLeft N K q (zOf q i) =
      ((N : ℝ) - 1 / 2) * brickStep N K := by unfold brickRight brickLeft; ring
  nlinarith

private lemma actLeft_succ_sub_actLeft_le {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (q : Fin N) (j : Fin K) :
    actLeft N K q j.succ - actLeft N K q j.castSucc ≤ 1 / (K : ℝ) := by
  have hN0 : 0 < N := by omega
  have hNs : (N : ℝ) * brickStep N K = 1 / (K : ℝ) := nat_mul_brickStep hN0 K
  rw [actLeft_succ_eq hN hK q j]
  have h1 : brickLeft N K q (zOf q j.castSucc) ≤ actLeft N K q j.castSucc := le_max_right 0 _
  have h2 : brickLeft N K q (zOf q j.succ) - brickLeft N K q (zOf q j.castSucc) =
      (N : ℝ) * brickStep N K := by
    unfold brickLeft zOf
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, Int.cast_add,
      Int.cast_natCast]
    ring
  linarith

private lemma strictMono_actLeft {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (q : Fin N) :
    StrictMono (actLeft N K q) :=
  Fin.strictMono_iff_lt_succ.mpr fun j ↦
    (actLeft_le_actRight hN hK q j.castSucc).trans_lt (actRight_castSucc_lt_actLeft_succ hN hK q j)

private lemma exists_zOf_of_mem_brick {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (q : Fin N) (z : ℤ) {t : ℝ} (ht01 : t ∈ Icc (0 : ℝ) 1)
    (htL : brickLeft N K q z ≤ t) (htR : t ≤ brickRight N K q z) :
    ∃ i : Fin (K + 1), t ∈ actBrick1D N K q i := by
  have hN0 : 0 < N := by omega
  have hs : 0 < brickStep N K := brickStep_pos hN0 hK
  have hmul : (N : ℝ) * (K : ℝ) * brickStep N K = 1 := mul_brickStep hN0 hK
  have hq_lt : (q.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr q.2
  have ⟨ht0, ht1⟩ := ht01
  unfold brickLeft at htL; unfold brickRight at htR
  by_cases hq : q.1 = 0
  · have hz_lo : (-1 : ℝ) < (z : ℝ) := by
      simp only [hq, CharP.cast_eq_zero, add_zero] at htR
      have hc_nn : 0 ≤ (N : ℝ) * (z : ℝ) + (N : ℝ) - 1 / 2 :=
        nonneg_of_mul_nonneg_left (ht0.trans htR) hs
      nlinarith
    have hz_nn : 0 ≤ z := by
      have hz_int : (-1 : ℤ) < z := by exact_mod_cast hz_lo
      omega
    have hz_hi : (z : ℝ) ≤ (K : ℝ) := by
      simp only [hq, CharP.cast_eq_zero, add_zero] at htL; nlinarith
    have hz_le : z ≤ (K : ℤ) := by exact_mod_cast hz_hi
    refine ⟨⟨z.toNat, by omega⟩, ?_⟩
    have hz_eq : zOf (K := K) q ⟨z.toNat, by omega⟩ = z := by unfold zOf zStart; simp [hq]; omega
    exact ⟨max_le ht0 (hz_eq.symm ▸ htL), le_min ht1 (hz_eq.symm ▸ htR)⟩
  · have hq1 : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
    have hz_lo : (-2 : ℝ) < (z : ℝ) := by
      have hc_nn : 0 ≤ (N : ℝ) * (z : ℝ) + (q.1 : ℝ) + (N : ℝ) - 1 / 2 :=
        nonneg_of_mul_nonneg_left (ht0.trans htR) hs
      nlinarith
    have hz_ge : -1 ≤ z := by
      have hz_int : (-2 : ℤ) < z := by exact_mod_cast hz_lo
      omega
    have hz_hi : (z : ℝ) < (K : ℝ) := by nlinarith
    have hz_lt : z < (K : ℤ) := by exact_mod_cast hz_hi
    refine ⟨⟨(z + 1).toNat, by omega⟩, ?_⟩
    have hz_eq : zOf (K := K) q ⟨(z + 1).toNat, by omega⟩ = z := by
      unfold zOf zStart; simp [hq]; omega
    exact ⟨max_le ht0 (hz_eq.symm ▸ htL), le_min ht1 (hz_eq.symm ▸ htR)⟩

private noncomputable def activeBox (n K : ℕ) (q : Fin (2 * n + 1)) (idx : Fin n → Fin (K + 1)) :
    Set (Fin n → ℝ) :=
  {x | ∀ p : Fin n, x p ∈ actBrick1D (2 * n + 1) K q (idx p)}

private noncomputable def boxRep (n K : ℕ) (q : Fin (2 * n + 1))
    (idx : Fin n → Fin (K + 1)) : Fin n → ℝ :=
  fun p ↦ actLeft (2 * n + 1) K q (idx p)

private lemma boxRep_mem_activeBox {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (q : Fin (2 * n + 1)) (idx : Fin n → Fin (K + 1)) :
    boxRep n K q idx ∈ activeBox n K q idx := fun p ↦
  ⟨le_rfl, actLeft_le_actRight (by omega) hK q (idx p)⟩

private lemma activeBox_nonempty {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (q : Fin (2 * n + 1)) (idx : Fin n → Fin (K + 1)) :
    (activeBox n K q idx).Nonempty :=
  ⟨boxRep n K q idx, boxRep_mem_activeBox hn hK q idx⟩

private lemma activeBox_subset_Icc {n K : ℕ} (q : Fin (2 * n + 1))
    (idx : Fin n → Fin (K + 1)) :
    activeBox n K q idx ⊆ Icc (0 : Fin n → ℝ) 1 := fun _ hx ↦
  ⟨fun p ↦ (actBrick1D_subset_Icc q (idx p) (hx p)).1,
    fun p ↦ (actBrick1D_subset_Icc q (idx p) (hx p)).2⟩

private lemma boxRep_mem_Icc {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (q : Fin (2 * n + 1)) (idx : Fin n → Fin (K + 1)) :
    boxRep n K q idx ∈ Icc (0 : Fin n → ℝ) 1 :=
  activeBox_subset_Icc q idx (boxRep_mem_activeBox hn hK q idx)

private lemma isCompact_activeBox (n K : ℕ) (q : Fin (2 * n + 1))
    (idx : Fin n → Fin (K + 1)) :
    IsCompact (activeBox n K q idx) := by
  have heq : activeBox n K q idx = Set.pi univ (fun p ↦ actBrick1D (2 * n + 1) K q (idx p)) := by
    ext x; simp [activeBox]
  exact heq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma activeBox_coord_dist_lt {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (q : Fin (2 * n + 1)) (idx : Fin n → Fin (K + 1))
    {x y : Fin n → ℝ} (hx : x ∈ activeBox n K q idx) (hy : y ∈ activeBox n K q idx) (p : Fin n) :
    |x p - y p| < 1 / (K : ℝ) := by
  have ⟨hxL, hxR⟩ := hx p; have ⟨hyL, hyR⟩ := hy p
  have hlen := actRight_sub_actLeft_lt (N := 2 * n + 1) (by omega) hK q (idx p)
  rw [abs_lt]; constructor <;> linarith

private lemma card_covering_colors_ge {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    {x : Fin n → ℝ} (hx : x ∈ Icc (0 : Fin n → ℝ) 1) :
    ∃ G : Finset (Fin (2 * n + 1)), n + 1 ≤ G.card ∧
      ∀ q ∈ G, ∃ idx : Fin n → Fin (K + 1), x ∈ activeBox n K q idx := by
  classical
  let N : ℕ := 2 * n + 1
  have hN_pos : 0 < N := by dsimp [N]; omega
  have hs : 0 < brickStep N K := brickStep_pos hN_pos hK
  let bad : Fin n → Fin N := fun p ↦
    ⟨((⌊x p / brickStep N K⌋ + 1) % (N : ℤ)).toNat, by
      have h1 := Int.emod_nonneg (⌊x p / brickStep N K⌋ + 1) (Int.natCast_ne_zero.mpr hN_pos.ne')
      have h2 := Int.emod_lt_of_pos (⌊x p / brickStep N K⌋ + 1) (Int.natCast_pos.mpr hN_pos)
      omega⟩
  let B : Finset (Fin N) := Finset.univ.image bad
  have hB_card : B.card ≤ n := Finset.card_image_le.trans_eq (by simp)
  have hcompl : Bᶜ.card + B.card = 2 * n + 1 := by simp [N]
  refine ⟨Bᶜ, by omega, fun q hq ↦ ?_⟩
  rw [Finset.mem_compl, Finset.mem_image] at hq
  push Not at hq
  have hcoord : ∀ p : Fin n, ∃ i : Fin (K + 1), x p ∈ actBrick1D N K q i := fun p ↦ by
    let fl : ℤ := ⌊x p / brickStep N K⌋
    let z : ℤ := (fl - (q.1 : ℤ)) / (N : ℤ)
    let rem : ℤ := (fl - (q.1 : ℤ)) % (N : ℤ)
    have hdiv : (N : ℤ) * z + rem = fl - (q.1 : ℤ) := Int.mul_ediv_add_emod _ _
    have hrem_nn := Int.emod_nonneg (fl - (q.1 : ℤ)) (Int.natCast_ne_zero.mpr hN_pos.ne')
    have hrem_lt := Int.emod_lt_of_pos (fl - (q.1 : ℤ)) (Int.natCast_pos.mpr hN_pos)
    have hq_lt_Z : (q.1 : ℤ) < (N : ℤ) := by exact_mod_cast q.2
    have hrem_ne : rem ≠ (N : ℤ) - 1 := fun hEq ↦ hq p (Finset.mem_univ p) (Fin.ext <| by
      have h1 : fl + 1 = (N : ℤ) * (z + 1) + (q.1 : ℤ) := by rw [mul_add, mul_one]; omega
      have hmod : (fl + 1) % (N : ℤ) = (q.1 : ℤ) := by
        rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg q.1) hq_lt_Z]
      dsimp [bad, fl]; rw [hmod]; simp)
    have hrem_le : rem + 1 ≤ (N : ℤ) - 1 := by omega
    have hfl_le : (fl : ℝ) ≤ x p / brickStep N K := Int.floor_le _
    have hlt_fl1 : x p / brickStep N K < (fl : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiv_r : (N : ℝ) * (z : ℝ) + (q.1 : ℝ) + (rem : ℝ) = (fl : ℝ) := by
      exact_mod_cast (show (N : ℤ) * z + (q.1 : ℤ) + rem = fl by omega)
    have hrem_nn_r : (0 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem_nn
    have hrem_le_r : (rem : ℝ) + 1 ≤ (N : ℝ) - 1 := by exact_mod_cast hrem_le
    have hxL : brickLeft N K q z ≤ x p := (le_div_iff₀ hs).mp (by linarith)
    have hxR : x p ≤ brickRight N K q z := (div_le_iff₀ hs).mp (by linarith)
    exact exists_zOf_of_mem_brick (by omega) hK q z ⟨hx.1 p, hx.2 p⟩ hxL hxR
  choose idx hidx using hcoord
  exact ⟨idx, hidx⟩

end StaggeredBricks

/-! ### Monotone Plateau Interpolation and Rational Perturbation -/

section MonotonePlateauInterpolation

private noncomputable def unitRamp (lo hi t : ℝ) : ℝ :=
  max 0 (min 1 ((t - lo) / (hi - lo)))

private lemma continuous_unitRamp (lo hi : ℝ) : Continuous (unitRamp lo hi) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

private lemma monotone_unitRamp {lo hi : ℝ} (h : lo < hi) : Monotone (unitRamp lo hi) :=
  fun _ _ ht ↦ max_le_max_left 0 (min_le_min_left 1
    (div_le_div_of_nonneg_right (sub_le_sub_right ht lo) (sub_pos.mpr h).le))

private lemma unitRamp_eq_zero_of_le {lo hi t : ℝ} (h : lo < hi) (ht : t ≤ lo) :
    unitRamp lo hi t = 0 := by
  have hdiv : (t - lo) / (hi - lo) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr h).le
  unfold unitRamp; rw [min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]

private lemma unitRamp_eq_one_of_ge {lo hi t : ℝ} (h : lo < hi) (ht : hi ≤ t) :
    unitRamp lo hi t = 1 := by
  have hdiv : 1 ≤ (t - lo) / (hi - lo) := (one_le_div (sub_pos.mpr h)).mpr (sub_le_sub_right ht lo)
  unfold unitRamp; rw [min_eq_left hdiv, max_eq_right zero_le_one]

private lemma unitRamp_mem_Icc (lo hi t : ℝ) : unitRamp lo hi t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

private noncomputable def plateauInterp (K : ℕ) (a b r : Fin (K + 1) → ℝ) (t : ℝ) : ℝ :=
  r 0 + ∑ j : Fin K, (r j.succ - r j.castSucc) * unitRamp (b j.castSucc) (a j.succ) t

private lemma continuous_plateauInterp (K : ℕ) (a b r : Fin (K + 1) → ℝ) :
    Continuous (plateauInterp K a b r) := by
  unfold plateauInterp
  have : ∀ j : Fin K, Continuous (unitRamp (b j.castSucc) (a j.succ)) :=
    fun j ↦ continuous_unitRamp _ _
  fun_prop

private lemma monotone_plateauInterp {K : ℕ} {a b r : Fin (K + 1) → ℝ}
    (hgap : ∀ j : Fin K, b j.castSucc < a j.succ) (hr : Monotone r) :
    Monotone (plateauInterp K a b r) := by
  intro t₁ t₂ ht; unfold plateauInterp
  gcongr with j
  · exact sub_nonneg.mpr (hr j.castSucc_le_succ)
  · exact monotone_unitRamp (hgap j) ht

private lemma sum_prefix_sub :
    ∀ (K : ℕ) (r : Fin (K + 1) → ℝ) (i : Fin (K + 1)),
      r 0 + ∑ j : Fin K, (if j.1 < i.1 then r j.succ - r j.castSucc else 0) = r i
  | 0, r, i => by rw [Fin.eq_zero i]; simp
  | K + 1, r, i => by
    rw [Fin.sum_univ_castSucc]
    let r' : Fin (K + 1) → ℝ := fun k ↦ r k.castSucc
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · have hih := sum_prefix_sub K r' (Fin.last K)
      have hsum_eq :
          (∑ j : Fin K, if j.castSucc.1 < (Fin.last (K + 1)).1 then
              r j.castSucc.succ - r j.castSucc.castSucc else 0) =
            ∑ j : Fin K, if j.1 < (Fin.last K).1 then r' j.succ - r' j.castSucc else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : j.castSucc.1 < (Fin.last (K + 1)).1 := by simp [Fin.val_castSucc]
        have h2 : j.1 < (Fin.last K).1 := j.2
        simp only [h1, h2, ↓reduceIte, r', Fin.castSucc_succ]
      have hlast_eq :
          (if (Fin.last K).1 < (Fin.last (K + 1)).1 then
              r (Fin.last K).succ - r (Fin.last K).castSucc else 0) =
            r (Fin.last (K + 1)) - r' (Fin.last K) := by
        have hl : (Fin.last K).1 < (Fin.last (K + 1)).1 := by simp
        simp only [hl, ↓reduceIte, r', Fin.succ_last]
      have h0 : r 0 = r' 0 := rfl
      rw [hsum_eq, hlast_eq, h0]
      linarith
    · have hih := sum_prefix_sub K r' i'
      have hlast : ¬ (Fin.last K).1 < i'.castSucc.1 := by
        simp only [Fin.val_last, Fin.val_castSucc]
        omega
      have hsum_eq :
          (∑ j : Fin K, if j.castSucc.1 < i'.castSucc.1 then
              r j.castSucc.succ - r j.castSucc.castSucc else 0) =
            ∑ j : Fin K, if j.1 < i'.1 then r' j.succ - r' j.castSucc else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [r', Fin.val_castSucc, Fin.castSucc_succ]
      simp only [hlast, ↓reduceIte, add_zero, hsum_eq]
      exact hih

private lemma plateauInterp_eq_on_brick {K : ℕ} {a b r : Fin (K + 1) → ℝ}
    (hab : ∀ i : Fin (K + 1), a i ≤ b i) (hgap : ∀ j : Fin K, b j.castSucc < a j.succ)
    (i : Fin (K + 1)) {t : ℝ} (ht : t ∈ Icc (a i) (b i)) :
    plateauInterp K a b r t = r i := by
  have ha_mono : Monotone a := (Fin.strictMono_iff_lt_succ.mpr fun j ↦
    (hab j.castSucc).trans_lt (hgap j)).monotone
  have hb_mono : Monotone b := (Fin.strictMono_iff_lt_succ.mpr fun j ↦
    (hgap j).trans_le (hab j.succ)).monotone
  unfold plateauInterp
  have hterm : ∀ j : Fin K,
      (r j.succ - r j.castSucc) * unitRamp (b j.castSucc) (a j.succ) t =
        if j.1 < i.1 then r j.succ - r j.castSucc else 0 := fun j ↦ by
    split_ifs with hji
    · rw [unitRamp_eq_one_of_ge (hgap j) ((ha_mono (Nat.succ_le_of_lt hji)).trans ht.1), mul_one]
    · rw [unitRamp_eq_zero_of_le (hgap j) (ht.2.trans (hb_mono (Nat.le_of_not_lt hji))), mul_zero]
  simp_rw [hterm]
  exact sum_prefix_sub K r i

private lemma plateauInterp_mem_Icc {K : ℕ} {a b r : Fin (K + 1) → ℝ}
    (hr : Monotone r) (hr0 : 0 ≤ r 0) (hr1 : r (Fin.last K) ≤ 1) (t : ℝ) :
    plateauInterp K a b r t ∈ Icc (0 : ℝ) 1 := by
  unfold plateauInterp
  have hlo : 0 ≤ ∑ j : Fin K, (r j.succ - r j.castSucc) * unitRamp (b j.castSucc) (a j.succ) t :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hr j.castSucc_le_succ)) (unitRamp_mem_Icc _ _ t).1
  have hhi : ∑ j : Fin K, (r j.succ - r j.castSucc) * unitRamp (b j.castSucc) (a j.succ) t ≤
      ∑ j : Fin K, (r j.succ - r j.castSucc) :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_right (sub_nonneg.mpr (hr j.castSucc_le_succ)) (unitRamp_mem_Icc _ _ t).2
  have htel := sum_prefix_sub K r (Fin.last K)
  have hcond : ∀ j : Fin K, (j.1 < (Fin.last K).1) = True := fun j ↦ eq_true j.2
  simp only [hcond, ↓reduceIte] at htel
  exact ⟨by linarith, by linarith⟩

private lemma mem_subinterval_or_tail :
    ∀ (K : ℕ) (a : Fin (K + 1) → ℝ) (_ : a 0 = 0) (_ : Monotone a) {t : ℝ}
      (_ : t ∈ Icc (0 : ℝ) 1),
      t ∈ Icc (a (Fin.last K)) 1 ∨ ∃ j : Fin K, t ∈ Icc (a j.castSucc) (a j.succ)
  | 0, a, ha0, _, _, ht => Or.inl ⟨ha0.symm ▸ ht.1, ht.2⟩
  | K + 1, a, ha0, hmono, t, ht => by
    by_cases hlast : a (Fin.last (K + 1)) ≤ t
    · exact Or.inl ⟨hlast, ht.2⟩
    · push Not at hlast
      by_cases hprev : a (Fin.castSucc (Fin.last K)) ≤ t
      · exact Or.inr ⟨Fin.last K, hprev, hlast.le⟩
      · push Not at hprev
        rcases mem_subinterval_or_tail K (a ∘ Fin.castSucc) ha0
            (fun i₁ i₂ hi ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hi)) ht with h1 | ⟨j, hj⟩
        · exact False.elim ((not_le_of_gt hprev) h1.1)
        · exact Or.inr ⟨j.castSucc, hj⟩

private def ratPlateauCode (N : ℕ) {K : ℕ} (q : Fin N) (i : Fin (K + 1)) : ℕ :=
  i.1 * N + q.1 + 1

private lemma ratPlateauCode_lt {N K : ℕ} (q : Fin N) (i : Fin (K + 1)) :
    ratPlateauCode N q i < (K + 1) * N + 1 := by
  have hi : i.1 ≤ K := Nat.le_of_lt_succ i.2
  have hq : q.1 + 1 ≤ N := q.2
  dsimp [ratPlateauCode]; nlinarith

private noncomputable def ratPlateauVal (N K M : ℕ) (δ : ℝ)
    (u : Fin N → C(Icc (0 : ℝ) 1, ℝ)) (hN : 2 ≤ N) (hK : 1 ≤ K)
    (q : Fin N) (i : Fin (K + 1)) : ℚ :=
  let B : ℕ := (K + 1) * N + 1
  let v : ℝ := (1 - δ) * u q ⟨actLeft N K q i, actLeft_mem_Icc hN hK q i⟩
  ((⌊(M : ℝ) * v⌋ : ℚ) * (B : ℚ) + (ratPlateauCode N q i : ℚ)) / ((M : ℚ) * (B : ℚ))

private lemma ratPlateauVal_injective {N K M : ℕ} {δ : ℝ}
    {u : Fin N → C(Icc (0 : ℝ) 1, ℝ)} (hN : 2 ≤ N) (hK : 1 ≤ K) (hM : 0 < M)
    {q₁ q₂ : Fin N} {i₁ i₂ : Fin (K + 1)}
    (heq : ratPlateauVal N K M δ u hN hK q₁ i₁ = ratPlateauVal N K M δ u hN hK q₂ i₂) :
    q₁ = q₂ ∧ i₁ = i₂ := by
  let B : ℕ := (K + 1) * N + 1
  have hMB_ne : ((M : ℚ) * (B : ℚ)) ≠ 0 := by positivity
  unfold ratPlateauVal at heq
  rw [div_eq_div_iff hMB_ne hMB_ne] at heq
  have hnum_q := mul_right_cancel₀ hMB_ne heq
  set k₁ : ℤ := ⌊(M : ℝ) * ((1 - δ) * u q₁ ⟨actLeft N K q₁ i₁, actLeft_mem_Icc hN hK q₁ i₁⟩)⌋
  set k₂ : ℤ := ⌊(M : ℝ) * ((1 - δ) * u q₂ ⟨actLeft N K q₂ i₂, actLeft_mem_Icc hN hK q₂ i₂⟩)⌋
  have hnum_z : k₁ * (B : ℤ) + (ratPlateauCode N q₁ i₁ : ℤ) =
      k₂ * (B : ℤ) + (ratPlateauCode N q₂ i₂ : ℤ) := by exact_mod_cast hnum_q
  have hc1_z : (0 : ℤ) ≤ (ratPlateauCode N q₁ i₁ : ℤ) ∧ (ratPlateauCode N q₁ i₁ : ℤ) < (B : ℤ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast ratPlateauCode_lt q₁ i₁⟩
  have hc2_z : (0 : ℤ) ≤ (ratPlateauCode N q₂ i₂ : ℤ) ∧ (ratPlateauCode N q₂ i₂ : ℤ) < (B : ℤ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast ratPlateauCode_lt q₂ i₂⟩
  have hk_eq : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | heqk | hgt
    · have : k₁ + 1 ≤ k₂ := Int.add_one_le_iff.mpr hlt; nlinarith
    · exact heqk
    · have : k₂ + 1 ≤ k₁ := Int.add_one_le_iff.mpr hgt; nlinarith
  rw [hk_eq, add_right_inj] at hnum_z
  have hcode : ratPlateauCode N q₁ i₁ = ratPlateauCode N q₂ i₂ := by exact_mod_cast hnum_z
  dsimp [ratPlateauCode] at hcode
  have hq1_lt := q₁.2; have hq2_lt := q₂.2
  have hi_eq : i₁.1 = i₂.1 := by
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heqi | hgt
    · have : i₁.1 + 1 ≤ i₂.1 := hlt; nlinarith
    · exact heqi
    · have : i₂.1 + 1 ≤ i₁.1 := hgt; nlinarith
  rw [hi_eq] at hcode
  exact ⟨Fin.ext (by omega), Fin.ext hi_eq⟩

private lemma ratPlateauVal_props {N K M : ℕ} {δ : ℝ}
    {u : Fin N → C(Icc (0 : ℝ) 1, ℝ)} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hM_ge : 2 / δ ≤ (M : ℝ))
    (hu_mem : ∀ q t, u q t ∈ Icc (0 : ℝ) 1) (hu_mono : ∀ q, Monotone (u q)) (q : Fin N) :
    Monotone (fun i ↦ (ratPlateauVal N K M δ u hN hK q i : ℝ)) ∧
      (∀ i, (ratPlateauVal N K M δ u hN hK q i : ℝ) ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, |(ratPlateauVal N K M δ u hN hK q i : ℝ) -
        u q ⟨actLeft N K q i, actLeft_mem_Icc hN hK q i⟩| ≤ (3 / 2) * δ) := by
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (div_pos two_pos hδ0) hM_ge
  have hMδ : 2 ≤ (M : ℝ) * δ := (div_le_iff₀ hδ0).mp hM_ge
  let B : ℕ := (K + 1) * N + 1
  have hB_pos_r : (0 : ℝ) < (B : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro i₁ i₂ hi
    have hact_le : (⟨actLeft N K q i₁, actLeft_mem_Icc hN hK q i₁⟩ : Icc (0 : ℝ) 1) ≤
        ⟨actLeft N K q i₂, actLeft_mem_Icc hN hK q i₂⟩ :=
      (strictMono_actLeft hN hK q).monotone hi
    have hv_le := mul_le_mul_of_nonneg_left (hu_mono q hact_le) (by linarith : 0 ≤ 1 - δ)
    have hk_le := Int.floor_mono (mul_le_mul_of_nonneg_left hv_le hM_pos_r.le)
    have hcode_le : ratPlateauCode N q i₁ ≤ ratPlateauCode N q i₂ := by
      dsimp [ratPlateauCode]; have hi_nat : i₁.1 ≤ i₂.1 := hi; nlinarith
    exact Rat.cast_mono (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) (Nat.cast_nonneg B))
        (by exact_mod_cast hcode_le)) (by positivity))
  · intro i
    set uval := u q ⟨actLeft N K q i, actLeft_mem_Icc hN hK q i⟩
    have hu01 := hu_mem q ⟨actLeft N K q i, actLeft_mem_Icc hN hK q i⟩
    set v : ℝ := (1 - δ) * uval
    have hv0 : 0 ≤ v := mul_nonneg (by linarith) hu01.1
    have hv_hi : v ≤ 1 - δ := by nlinarith [hu01.2]
    set k : ℤ := ⌊(M : ℝ) * v⌋
    have : 0 ≤ (k : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (by positivity)
    have hk_le : (k : ℝ) ≤ (M : ℝ) - 2 := (Int.floor_le _).trans (by nlinarith)
    have hc_r : 0 ≤ (ratPlateauCode N q i : ℝ) ∧ (ratPlateauCode N q i : ℝ) ≤ (B : ℝ) :=
      ⟨Nat.cast_nonneg _, (Nat.cast_lt.mpr (ratPlateauCode_lt q i)).le⟩
    have hcast : (ratPlateauVal N K M δ u hN hK q i : ℝ) =
        ((k : ℝ) * (B : ℝ) + (ratPlateauCode N q i : ℝ)) / ((M : ℝ) * (B : ℝ)) := by
      unfold ratPlateauVal; dsimp [B]; push_cast; ring
    rw [hcast]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩
  · intro i
    set uval := u q ⟨actLeft N K q i, actLeft_mem_Icc hN hK q i⟩
    have hu01 := hu_mem q ⟨actLeft N K q i, actLeft_mem_Icc hN hK q i⟩
    set v : ℝ := (1 - δ) * uval
    set k : ℤ := ⌊(M : ℝ) * v⌋
    have hk_le : (k : ℝ) ≤ (M : ℝ) * v := Int.floor_le _
    have hk_gt : (M : ℝ) * v - 1 < (k : ℝ) := sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one _)
    have hc_r : 0 ≤ (ratPlateauCode N q i : ℝ) ∧ (ratPlateauCode N q i : ℝ) ≤ (B : ℝ) :=
      ⟨Nat.cast_nonneg _, (Nat.cast_lt.mpr (ratPlateauCode_lt q i)).le⟩
    have hcast : (ratPlateauVal N K M δ u hN hK q i : ℝ) =
        ((k : ℝ) * (B : ℝ) + (ratPlateauCode N q i : ℝ)) / ((M : ℝ) * (B : ℝ)) := by
      unfold ratPlateauVal; dsimp [B]; push_cast; ring
    have hMB_pos : 0 < (M : ℝ) * (B : ℝ) := by positivity
    have hrv : |(ratPlateauVal N K M δ u hN hK q i : ℝ) - v| ≤ 1 / (M : ℝ) := by
      rw [hcast, abs_le]
      refine ⟨le_sub_iff_add_le.mpr ?_, sub_le_iff_le_add.mpr ?_⟩
      · rw [le_div_iff₀ hMB_pos]
        have haux : (-(1 / (M : ℝ)) + v) * ((M : ℝ) * (B : ℝ)) =
            ((M : ℝ) * v - 1) * (B : ℝ) := by field_simp; ring
        rw [haux]; nlinarith
      · rw [div_le_iff₀ hMB_pos]
        have haux : (1 / (M : ℝ) + v) * ((M : ℝ) * (B : ℝ)) =
            ((M : ℝ) * v + 1) * (B : ℝ) := by field_simp; ring
        rw [haux]; nlinarith
    have h1M : 1 / (M : ℝ) ≤ δ / 2 := by rw [div_le_div_iff₀ hM_pos_r two_pos]; linarith
    have hvu : |v - uval| ≤ δ := by
      have hv_eq : v - uval = -(δ * uval) := by dsimp [v]; ring
      rw [hv_eq, abs_neg, abs_of_nonneg (mul_nonneg hδ0.le hu01.1)]
      nlinarith [hu01.2]
    calc
      |(ratPlateauVal N K M δ u hN hK q i : ℝ) - uval|
          ≤ |(ratPlateauVal N K M δ u hN hK q i : ℝ) - v| + |v - uval| := abs_sub_le _ _ _
      _ ≤ δ / 2 + δ := add_le_add (hrv.trans h1M) hvu
      _ = (3 / 2) * δ := by ring

end MonotonePlateauInterpolation

/-! ### Baire Category Construction of Universal Monotone Inner Maps -/

section BaireCategoryInnerMaps

private abbrev UnitIntervalMap := C(Icc (0 : ℝ) 1, ℝ)

private def unitMonotoneSet : Set UnitIntervalMap :=
  {u | (∀ t, u t ∈ Icc (0 : ℝ) 1) ∧ Monotone u}

private instance isClosed_unitMonotoneSet : IsClosed unitMonotoneSet := by
  have heq : unitMonotoneSet =
      (⋂ t : Icc (0 : ℝ) 1, (fun u : UnitIntervalMap ↦ u t) ⁻¹' Icc 0 1) ∩
        ⋂ (t₁ : Icc (0 : ℝ) 1) (t₂ : Icc (0 : ℝ) 1) (_ : t₁ ≤ t₂),
          {u : UnitIntervalMap | u t₁ ≤ u t₂} := by
    ext u
    simp only [unitMonotoneSet, Monotone, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq]
  rw [heq]
  exact (isClosed_iInter fun t ↦ isClosed_Icc.preimage (continuous_eval_const t)).inter
    (isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_eval_const t₁) (continuous_eval_const t₂))

private noncomputable def zeroUnitMonotone : unitMonotoneSet :=
  ⟨ContinuousMap.const _ 0, ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, monotone_const⟩⟩

private noncomputable def innerSum {n N : ℕ} (lam : Fin n → ℝ)
    (ψ : Fin N → unitMonotoneSet) (q : Fin N) (x : Fin n → ℝ) : ℝ :=
  ∑ p : Fin n, lam p * (ψ q).1 (projIcc 0 1 zero_le_one (x p))

private lemma continuous_innerSum {n N : ℕ} (lam : Fin n → ℝ)
    (ψ : Fin N → unitMonotoneSet) (q : Fin N) :
    Continuous (innerSum lam ψ q) := by
  unfold innerSum
  have : ∀ p : Fin n, Continuous (fun x : Fin n → ℝ ↦
      (ψ q).1 (projIcc 0 1 zero_le_one (x p))) := fun p ↦
    (ψ q).1.continuous.comp (continuous_projIcc.comp (continuous_apply p))
  fun_prop

private lemma innerSum_sub_abs_le {n N : ℕ} {lam : Fin n → ℝ} (hlam : ∀ p, 0 ≤ lam p)
    (ψ₁ ψ₂ : Fin N → unitMonotoneSet) (q : Fin N) (x : Fin n → ℝ) :
    |innerSum lam ψ₁ q x - innerSum lam ψ₂ q x| ≤ (∑ p : Fin n, lam p) * dist ψ₁ ψ₂ := by
  unfold innerSum
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hlam p)]
  refine mul_le_mul_of_nonneg_left ?_ (hlam p)
  exact ((Real.dist_eq _ _).symm.trans_le (ContinuousMap.dist_apply_le_dist _)).trans
    (dist_le_pi_dist ψ₁ ψ₂ q)

private lemma exists_pos_sep_of_disjoint_compact {A₁ A₂ : Set ℝ}
    (hA₁ : IsCompact A₁) (hA₁_ne : A₁.Nonempty)
    (hA₂ : IsCompact A₂) (hA₂_ne : A₂.Nonempty) (hdisj : Disjoint A₁ A₂) :
    ∃ η > 0, ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, η ≤ |a₁ - a₂| := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (A₁ ×ˢ A₂) :=
    (continuous_fst.sub continuous_snd).abs.continuousOn
  obtain ⟨⟨a₁₀, a₂₀⟩, ⟨hm₁, hm₂⟩, hmin⟩ := (hA₁.prod hA₂).exists_isMinOn (hA₁_ne.prod hA₂_ne) hcont
  have hne_pt : a₁₀ ≠ a₂₀ := fun h ↦ disjoint_left.mp hdisj hm₁ (h ▸ hm₂)
  exact ⟨|a₁₀ - a₂₀|, abs_sub_pos.mpr hne_pt, fun a₁ ha₁ a₂ ha₂ ↦
    isMinOn_iff.mp hmin (a₁, a₂) ⟨ha₁, ha₂⟩⟩

private def goodScaleSet {n : ℕ} (lam : Fin n → ℝ) (K : ℕ) :
    Set (Fin (2 * n + 1) → unitMonotoneSet) :=
  {ψ | ∀ p₁ p₂ : Fin (2 * n + 1) × (Fin n → Fin (K + 1)), p₁ ≠ p₂ →
    Disjoint (innerSum lam ψ p₁.1 '' activeBox n K p₁.1 p₁.2)
      (innerSum lam ψ p₂.1 '' activeBox n K p₂.1 p₂.2)}

private lemma isOpen_goodScaleSet {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ p, 0 < lam p) {K : ℕ} (hK : 1 ≤ K) :
    IsOpen (goodScaleSet lam K) := by
  let Idx := Fin (2 * n + 1) × (Fin n → Fin (K + 1))
  have heq : goodScaleSet lam K =
      ⋂ (p₁ : Idx) (p₂ : Idx) (_ : p₁ ≠ p₂),
        {ψ : Fin (2 * n + 1) → unitMonotoneSet |
          Disjoint (innerSum lam ψ p₁.1 '' activeBox n K p₁.1 p₁.2)
            (innerSum lam ψ p₂.1 '' activeBox n K p₂.1 p₂.2)} := by
    ext ψ; simp only [goodScaleSet, mem_iInter, mem_ofPred_eq]; rfl
  rw [heq]
  refine isOpen_iInter_of_finite fun p₁ ↦ isOpen_iInter_of_finite fun p₂ ↦
    isOpen_iInter_of_finite fun _ ↦ Metric.isOpen_iff.mpr fun ψ₀ hdisj ↦ ?_
  obtain ⟨η, hη_pos, hsep⟩ := exists_pos_sep_of_disjoint_compact
    ((isCompact_activeBox n K p₁.1 p₁.2).image (continuous_innerSum lam ψ₀ p₁.1))
    ((activeBox_nonempty hn hK p₁.1 p₁.2).image _)
    ((isCompact_activeBox n K p₂.1 p₂.2).image (continuous_innerSum lam ψ₀ p₂.1))
    ((activeBox_nonempty hn hK p₂.1 p₂.2).image _) hdisj
  let L : ℝ := ∑ p : Fin n, lam p
  have hL_pos : 0 < L := Finset.sum_pos (fun p _ ↦ hlam p) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨η / (3 * L), by positivity, fun ψ hψ ↦ disjoint_left.mpr ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hy_eq⟩
  have hd : dist ψ ψ₀ < η / (3 * L) := hψ
  have he₁ := innerSum_sub_abs_le (fun p ↦ (hlam p).le) ψ ψ₀ p₁.1 x₁
  have he₂ := innerSum_sub_abs_le (fun p ↦ (hlam p).le) ψ ψ₀ p₂.1 x₂
  have hsep₀ := hsep _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
  have htri : |innerSum lam ψ₀ p₁.1 x₁ - innerSum lam ψ₀ p₂.1 x₂| ≤
      |innerSum lam ψ p₁.1 x₁ - innerSum lam ψ₀ p₁.1 x₁| +
        |innerSum lam ψ p₂.1 x₂ - innerSum lam ψ₀ p₂.1 x₂| := by
    have hsub : innerSum lam ψ₀ p₁.1 x₁ - innerSum lam ψ₀ p₂.1 x₂ =
        -(innerSum lam ψ p₁.1 x₁ - innerSum lam ψ₀ p₁.1 x₁) +
          (innerSum lam ψ p₂.1 x₂ - innerSum lam ψ₀ p₂.1 x₂) := by linarith
    exact hsub ▸ (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have hL_lt : L * dist ψ ψ₀ < η / 3 :=
    (mul_lt_mul_of_pos_left hd hL_pos).trans_eq (by field_simp [hL_pos.ne'])
  linarith

private def baireStageSet {n : ℕ} (lam : Fin n → ℝ) (m : ℕ) :
    Set (Fin (2 * n + 1) → unitMonotoneSet) :=
  ⋃ (K : ℕ) (_ : m < K), goodScaleSet lam K

private lemma isOpen_baireStageSet {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ p, 0 < lam p) (m : ℕ) :
    IsOpen (baireStageSet lam m) :=
  isOpen_iUnion fun K ↦ isOpen_iUnion fun _ ↦ isOpen_goodScaleSet hn hlam (by omega)

private lemma dense_baireStageSet {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hli : LinearIndependent ℚ lam) (m : ℕ) :
    Dense (baireStageSet lam m) := by
  rw [Metric.dense_iff]
  intro ψ₀ ε hε
  let N : ℕ := 2 * n + 1
  have hN2 : 2 ≤ N := by dsimp [N]; omega
  let F : Icc (0 : ℝ) 1 → (Fin N → ℝ) := fun t q ↦ (ψ₀ q).1 t
  have hF_uc : UniformContinuous F :=
    CompactSpace.uniformContinuous_of_continuous (continuous_pi fun q ↦ (ψ₀ q).1.continuous)
  obtain ⟨δ_uc, hδ_uc_pos, huc⟩ := Metric.uniformContinuous_iff.mp hF_uc (ε / 4) (by linarith)
  let K : ℕ := max (m + 1) (⌈1 / δ_uc⌉₊ + 1)
  have hmK : m < K := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
  have hK1 : 1 ≤ K := by omega
  have hK_uc : 1 / (K : ℝ) < δ_uc := by
    have hK_gt : 1 / δ_uc < (K : ℝ) := by
      have hceil : 1 / δ_uc ≤ (⌈1 / δ_uc⌉₊ : ℝ) := Nat.le_ceil _
      have hle : (⌈1 / δ_uc⌉₊ + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right (m + 1) _
      linarith
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < K)).mpr
      ((div_lt_iff₀ hδ_uc_pos).mp hK_gt |>.trans_eq (mul_comm _ _))
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_eps : δ ≤ ε / 4 := min_le_left _ _
  let M : ℕ := ⌈2 / δ⌉₊ + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ge : 2 / δ ≤ (M : ℝ) := (Nat.le_ceil (2 / δ)).trans (by exact_mod_cast Nat.le_succ _)
  let u₀ : Fin N → UnitIntervalMap := fun q ↦ (ψ₀ q).1
  have hu₀_mem : ∀ q t, u₀ q t ∈ Icc (0 : ℝ) 1 := fun q ↦ (ψ₀ q).2.1
  have hu₀_mono : ∀ q, Monotone (u₀ q) := fun q ↦ (ψ₀ q).2.2
  let r : Fin N → Fin (K + 1) → ℚ := ratPlateauVal N K M δ u₀ hN2 hK1
  let ψ' : Fin N → unitMonotoneSet := fun q ↦
    let rq : Fin (K + 1) → ℝ := fun i ↦ (r q i : ℝ)
    have hr_props := ratPlateauVal_props hN2 hK1 hδ_pos hδ_half hM_ge hu₀_mem hu₀_mono q
    ⟨⟨fun t : Icc (0 : ℝ) 1 ↦ plateauInterp K (actLeft N K q) (actRight N K q) rq t.1,
      (continuous_plateauInterp K _ _ rq).comp continuous_subtype_val⟩,
      ⟨fun t ↦ plateauInterp_mem_Icc hr_props.1 (hr_props.2.1 0).1
        (hr_props.2.1 (Fin.last K)).2 t.1,
       fun _ _ ht ↦ monotone_plateauInterp (actRight_castSucc_lt_actLeft_succ hN2 hK1 q)
        hr_props.1 ht⟩⟩
  refine ⟨ψ', ?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro q
    change dist (ψ' q).1 (ψ₀ q).1 < ε
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (by linarith : 0 ≤ (3 / 4) * ε)).mpr ?_)
      (by linarith)
    intro t
    rw [Real.dist_eq]
    have hr_props := ratPlateauVal_props hN2 hK1 hδ_pos hδ_half hM_ge hu₀_mem hu₀_mono q
    have h_osc : ∀ i : Fin (K + 1), |t.1 - actLeft N K q i| ≤ 1 / (K : ℝ) →
        |(ψ₀ q).1 t - (ψ₀ q).1 ⟨actLeft N K q i, actLeft_mem_Icc hN2 hK1 q i⟩| < ε / 4 := by
      intro i htd
      have hdist_t : dist t ⟨actLeft N K q i, actLeft_mem_Icc hN2 hK1 q i⟩ < δ_uc := by
        rw [Subtype.dist_eq, Real.dist_eq]; exact htd.trans_lt hK_uc
      exact (Real.dist_eq _ _).symm.trans_lt
        ((dist_le_pi_dist (F t) (F _) q).trans_lt (huc hdist_t))
    have h_plat : ∀ i : Fin (K + 1), ∀ s ∈ Icc (actLeft N K q i) (actRight N K q i),
        plateauInterp K (actLeft N K q) (actRight N K q) (fun i ↦ (r q i : ℝ)) s = (r q i : ℝ) :=
      fun i s hs ↦ plateauInterp_eq_on_brick (actLeft_le_actRight hN2 hK1 q)
        (actRight_castSucc_lt_actLeft_succ hN2 hK1 q) i hs
    rcases mem_subinterval_or_tail K (actLeft N K q)
        (actLeft_zero (by omega) hK1 q) (strictMono_actLeft hN2 hK1 q).monotone t.2 with
      htail | ⟨j, hj⟩
    · have ht_brick : t.1 ∈ Icc (actLeft N K q (Fin.last K)) (actRight N K q (Fin.last K)) := by
        rwa [actRight_last hN2 hK1 q]
      change |plateauInterp K (actLeft N K q) (actRight N K q) (fun i ↦ (r q i : ℝ)) t.1 -
          (ψ₀ q).1 t| ≤ (3 / 4) * ε
      rw [h_plat (Fin.last K) t.1 ht_brick]
      have htd : |t.1 - actLeft N K q (Fin.last K)| ≤ 1 / (K : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht_brick.1)]
        exact (sub_le_sub_right ht_brick.2 _).trans
          (actRight_sub_actLeft_lt hN2 hK1 q (Fin.last K)).le
      have h1 : |(r q (Fin.last K) : ℝ) -
          (ψ₀ q).1 ⟨actLeft N K q (Fin.last K), actLeft_mem_Icc hN2 hK1 q (Fin.last K)⟩| ≤
          (3 / 2) * δ := hr_props.2.2 (Fin.last K)
      have h2 := h_osc (Fin.last K) htd
      have htri := abs_sub_le (r q (Fin.last K) : ℝ)
        ((ψ₀ q).1 ⟨actLeft N K q (Fin.last K), actLeft_mem_Icc hN2 hK1 q (Fin.last K)⟩)
        ((ψ₀ q).1 t)
      rw [abs_sub_comm ((ψ₀ q).1 _) ((ψ₀ q).1 t)] at htri
      linarith
    · have hmono_p := monotone_plateauInterp (r := fun i ↦ (r q i : ℝ))
        (actRight_castSucc_lt_actLeft_succ hN2 hK1 q) hr_props.1
      have hp_lo : (r q j.castSucc : ℝ) ≤ (ψ' q).1 t :=
        (h_plat j.castSucc _ ⟨le_rfl, actLeft_le_actRight hN2 hK1 q j.castSucc⟩) ▸ hmono_p hj.1
      have hp_hi : (ψ' q).1 t ≤ (r q j.succ : ℝ) :=
        (h_plat j.succ _ ⟨le_rfl, actLeft_le_actRight hN2 hK1 q j.succ⟩) ▸ hmono_p hj.2
      have hstep := actLeft_succ_sub_actLeft_le hN2 hK1 q j
      have htd_lo : |t.1 - actLeft N K q j.castSucc| ≤ 1 / (K : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hj.1)]; linarith [hj.2]
      have htd_hi : |t.1 - actLeft N K q j.succ| ≤ 1 / (K : ℝ) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hj.2)]; linarith [hj.1]
      have h_osc_lo := (abs_lt.mp (h_osc j.castSucc htd_lo)).2
      have h_osc_hi := (abs_lt.mp (h_osc j.succ htd_hi)).1
      have hr_lo : -((3 / 2) * δ) ≤ (r q j.castSucc : ℝ) -
          (ψ₀ q).1 ⟨actLeft N K q j.castSucc, actLeft_mem_Icc hN2 hK1 q j.castSucc⟩ :=
        (abs_le.mp (hr_props.2.2 j.castSucc)).1
      have hr_hi : (r q j.succ : ℝ) -
          (ψ₀ q).1 ⟨actLeft N K q j.succ, actLeft_mem_Icc hN2 hK1 q j.succ⟩ ≤ (3 / 2) * δ :=
        (abs_le.mp (hr_props.2.2 j.succ)).2
      rw [abs_le]; constructor <;> linarith
  · refine mem_iUnion.mpr ⟨K, mem_iUnion.mpr ⟨hmK, fun p₁ p₂ hp_ne ↦ disjoint_left.mpr ?_⟩⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hy_eq⟩
    have hval : ∀ (q : Fin N) (idx : Fin n → Fin (K + 1)) {x : Fin n → ℝ},
        x ∈ activeBox n K q idx →
        innerSum lam ψ' q x = ∑ p : Fin n, lam p * (r q (idx p) : ℝ) := by
      intro q idx x hx; unfold innerSum
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hxp := hx p
      rw [projIcc_of_mem zero_le_one (actBrick1D_subset_Icc q (idx p) hxp)]
      congr 1
      change plateauInterp K (actLeft N K q) (actRight N K q) (fun i ↦ (r q i : ℝ)) (x p) =
        (r q (idx p) : ℝ)
      exact plateauInterp_eq_on_brick (actLeft_le_actRight hN2 hK1 q)
        (actRight_castSucc_lt_actLeft_succ hN2 hK1 q) (idx p) hxp
    rw [hval p₁.1 p₁.2 hx₁, hval p₂.1 p₂.2 hx₂] at hy_eq
    have hr_eq := congr_fun (eq_of_sum_rat_mul_eq hli hy_eq.symm)
    have hq_eq : p₁.1 = p₂.1 := (ratPlateauVal_injective hN2 hK1 hM_pos (hr_eq ⟨0, hn⟩)).1
    have hidx_eq : p₁.2 = p₂.2 := funext fun p ↦
      (ratPlateauVal_injective hN2 hK1 hM_pos (hr_eq p)).2
    exact hp_ne (Prod.ext hq_eq hidx_eq)

private lemma exists_separating_monotone_family {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ p, 0 < lam p) (hli : LinearIndependent ℚ lam) :
    ∃ φ : Fin (2 * n + 1) → ℝ → ℝ,
      (∀ q, Continuous (φ q) ∧ Monotone (φ q) ∧ ∀ t ∈ Icc (0 : ℝ) 1, φ q t ∈ Icc (0 : ℝ) 1) ∧
      ∀ m : ℕ, ∃ K > m,
        ∀ p₁ p₂ : Fin (2 * n + 1) × (Fin n → Fin (K + 1)), p₁ ≠ p₂ →
          Disjoint
            ((fun x : Fin n → ℝ ↦ ∑ p : Fin n, lam p * φ p₁.1 (x p)) '' activeBox n K p₁.1 p₁.2)
            ((fun x : Fin n → ℝ ↦ ∑ p : Fin n, lam p * φ p₂.1 (x p)) ''
              activeBox n K p₂.1 p₂.2) := by
  have hne_space : Nonempty (Fin (2 * n + 1) → unitMonotoneSet) := ⟨fun _ ↦ zeroUnitMonotone⟩
  have hdense : Dense (⋂ m : ℕ, baireStageSet lam m) :=
    dense_iInter_of_isOpen_nat (isOpen_baireStageSet hn hlam) (dense_baireStageSet hn hli)
  obtain ⟨ψ, hψ⟩ := hdense.nonempty
  refine ⟨fun q t ↦ (ψ q).1 (projIcc 0 1 zero_le_one t), fun q ↦ ?_, fun m ↦ ?_⟩
  · exact ⟨(ψ q).1.continuous.comp continuous_projIcc,
      (ψ q).2.2.comp (monotone_projIcc zero_le_one), fun _ _ ↦ (ψ q).2.1 _⟩
  · obtain ⟨K, hKm, hgood⟩ : ∃ K > m, ψ ∈ goodScaleSet lam K := by
      simpa [baireStageSet] using mem_iInter.mp hψ m
    exact ⟨K, hKm, hgood⟩

end BaireCategoryInnerMaps

/-! ### Bounded Tent Interpolation and Iterative Contraction -/

section TentExtensionAndContraction

private noncomputable def infDistTent (s : Set ℝ) (δ y : ℝ) : ℝ :=
  max 0 (1 - infDist y s / δ)

private lemma continuous_infDistTent (s : Set ℝ) (δ : ℝ) : Continuous (infDistTent s δ) :=
  continuous_const.max (continuous_const.sub ((continuous_infDist_pt s).div_const δ))

private lemma infDistTent_mem_Icc (s : Set ℝ) {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    infDistTent s δ y ∈ Icc (0 : ℝ) 1 := by
  unfold infDistTent
  have hnn : 0 ≤ infDist y s / δ := div_nonneg infDist_nonneg hδ.le
  exact ⟨le_max_left 0 _, max_le zero_le_one (by linarith)⟩

private lemma infDistTent_eq_one_of_mem {s : Set ℝ} (δ : ℝ) {y : ℝ} (hy : y ∈ s) :
    infDistTent s δ y = 1 := by
  unfold infDistTent; rw [infDist_zero_of_mem hy, zero_div, sub_zero, max_eq_right zero_le_one]

private lemma infDistTent_eq_zero_of_sep {s₁ s₂ : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    (hsep : ∀ a ∈ s₁, ∀ b ∈ s₂, 2 * δ ≤ |a - b|)
    {y : ℝ} (hy : infDistTent s₁ δ y ≠ 0) :
    infDistTent s₂ δ y = 0 := by
  have hlt : infDist y s₁ < δ := by
    by_contra! hge
    have hdiv : 1 ≤ infDist y s₁ / δ := (one_le_div hδ).mpr hge
    exact hy (max_eq_left (by linarith))
  have hex : ∃ a ∈ s₁, dist y a < δ := by
    by_contra! hall
    exact (not_le_of_gt hlt) ((le_infDist hs₁).mpr fun a ha ↦ hall a ha)
  obtain ⟨a, ha, hya⟩ := hex
  have hge₂ : δ ≤ infDist y s₂ := (le_infDist hs₂).mpr fun b hb ↦ by
    have hab : 2 * δ ≤ dist a b := (hsep a ha b hb).trans_eq (Real.dist_eq a b).symm
    have htri : dist a b ≤ dist y a + dist y b := dist_triangle_left a b y
    linarith
  have hdiv₂ : 1 ≤ infDist y s₂ / δ := (one_le_div hδ).mpr hge₂
  exact max_eq_left (by linarith)

private lemma continuous_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    fun_prop

private lemma exists_bcf_eq_on_disjoint_compact {ι : Type*} [Finite ι]
    {A : ι → Set ℝ} (hA_comp : ∀ i, IsCompact (A i)) (hA_ne : ∀ i, (A i).Nonempty)
    (hdisj : Pairwise (Disjoint on A)) {B : ℝ} (hB : 0 ≤ B)
    (c : ι → ℝ) (hc : ∀ i, |c i| ≤ B) :
    ∃ g : ℝ →ᵇ ℝ, ‖g‖ ≤ B ∧ ∀ i, ∀ y ∈ A i, g y = c i := by
  classical
  cases nonempty_fintype ι
  let Pair := {P : ι × ι // P.1 ≠ P.2}
  let D : Finset Pair := Finset.univ
  have hpair_sep : ∀ P : Pair, ∃ η > 0, ∀ a ∈ A P.1.1, ∀ b ∈ A P.1.2, η ≤ |a - b| := fun P ↦
    exists_pos_sep_of_disjoint_compact (hA_comp P.1.1) (hA_ne P.1.1) (hA_comp P.1.2) (hA_ne P.1.2)
      (hdisj P.2)
  let η : Pair → ℝ := fun P ↦ (hpair_sep P).choose
  have hη_pos : ∀ P : Pair, 0 < η P := fun P ↦ (hpair_sep P).choose_spec.1
  let δ : ℝ := if hD : D.Nonempty then D.inf' hD η / 2 else 1
  have hδ_pos : 0 < δ := by
    by_cases hD : D.Nonempty
    · simp only [δ, hD, ↓reduceDIte]
      exact half_pos ((Finset.lt_inf'_iff hD).mpr fun P _ ↦ hη_pos P)
    · simp only [δ, hD, ↓reduceDIte]; exact one_pos
  have hsep : ∀ i j : ι, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, 2 * δ ≤ |a - b| := by
    intro i j hij a ha b hb
    let P : Pair := ⟨(i, j), hij⟩
    have hmem : P ∈ D := Finset.mem_univ P
    have hD : D.Nonempty := ⟨P, hmem⟩
    have h2δ : 2 * δ = D.inf' hD η := by simp only [δ, hD, ↓reduceDIte]; ring
    have hle1 : D.inf' hD η ≤ η P := Finset.inf'_le η hmem
    have hle2 : η P ≤ |a - b| := (hpair_sep P).choose_spec.2 a ha b hb
    linarith
  let gRaw : ℝ → ℝ := fun y ↦ ∑ i : ι, c i * infDistTent (A i) δ y
  have hg_cont : Continuous gRaw :=
    continuous_sum Finset.univ fun i _ ↦ continuous_const.mul (continuous_infDistTent (A i) δ)
  have hg_bound : ∀ y : ℝ, ‖gRaw y‖ ≤ B := fun y ↦ by
    rw [Real.norm_eq_abs]
    by_cases hex : ∃ i₀ : ι, infDistTent (A i₀) δ y ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsingle : gRaw y = c i₀ * infDistTent (A i₀) δ y := by
        dsimp [gRaw]
        refine Finset.sum_eq_single i₀ (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
        rw [infDistTent_eq_zero_of_sep hδ_pos (hA_ne i₀) (hA_ne j) (hsep i₀ j hj.symm) hi₀,
          mul_zero]
      rw [hsingle, abs_mul, abs_of_nonneg (infDistTent_mem_Icc (A i₀) hδ_pos y).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (infDistTent_mem_Icc (A i₀) hδ_pos y).2).trans
        (hc i₀)
    · push Not at hex
      rw [show gRaw y = 0 from Finset.sum_eq_zero fun i _ ↦ by rw [hex i, mul_zero], abs_zero]
      exact hB
  let g : ℝ →ᵇ ℝ := ofNormedAddCommGroup gRaw hg_cont B hg_bound
  refine ⟨g, norm_ofNormedAddCommGroup_le hg_cont hB hg_bound, fun i y hy ↦ ?_⟩
  change gRaw y = c i; dsimp [gRaw]
  have h1 : infDistTent (A i) δ y = 1 := infDistTent_eq_one_of_mem δ hy
  have hne1 : infDistTent (A i) δ y ≠ 0 := by linarith
  rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim), h1,
    mul_one]
  rw [infDistTent_eq_zero_of_sep hδ_pos (hA_ne i) (hA_ne j) (hsep i j hj.symm) hne1, mul_zero]

private noncomputable def outerSuperpos {n : ℕ} (lam : Fin n → ℝ)
    (φ : Fin (2 * n + 1) → ℝ → ℝ) (hφ : ∀ q, Continuous (φ q)) (g : ℝ →ᵇ ℝ) :
    C(Icc (0 : Fin n → ℝ) 1, ℝ) where
  toFun x := ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * φ q (x.1 p))
  continuous_toFun :=
    continuous_sum Finset.univ fun q _ ↦ g.continuous.comp <|
      continuous_sum Finset.univ fun p _ ↦
        continuous_const.mul ((hφ q).comp ((continuous_apply p).comp continuous_subtype_val))

private lemma exists_contraction_step {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ)
    (φ : Fin (2 * n + 1) → ℝ → ℝ) (hφ : ∀ q, Continuous (φ q))
    (hsep : ∀ m : ℕ, ∃ K > m,
      ∀ p₁ p₂ : Fin (2 * n + 1) × (Fin n → Fin (K + 1)), p₁ ≠ p₂ →
        Disjoint
          ((fun x : Fin n → ℝ ↦ ∑ p : Fin n, lam p * φ p₁.1 (x p)) '' activeBox n K p₁.1 p₁.2)
          ((fun x : Fin n → ℝ ↦ ∑ p : Fin n, lam p * φ p₂.1 (x p)) '' activeBox n K p₂.1 p₂.2))
    (h : C(Icc (0 : Fin n → ℝ) 1, ℝ)) :
    ∃ g : ℝ →ᵇ ℝ,
      ‖g‖ ≤ ‖h‖ / (2 * n + 1 : ℝ) ∧
        ‖h - outerSuperpos lam φ hφ g‖ ≤ ((4 * n + 1 : ℝ) / (4 * n + 2 : ℝ)) * ‖h‖ := by
  classical
  let N : ℕ := 2 * n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have h4n2_pos : (0 : ℝ) < (4 * n + 2 : ℝ) := by positivity
  by_cases hh0 : ‖h‖ = 0
  · refine ⟨0, by simp [hh0], ?_⟩
    have hh_eq : h = 0 := norm_eq_zero.mp hh0
    have hout0 : outerSuperpos lam φ hφ 0 = 0 := by ext x; simp [outerSuperpos]
    simp [hh_eq, hout0]
  · have hM_pos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
    let ε : ℝ := ‖h‖ / (4 * n + 2 : ℝ)
    have hε_pos : 0 < ε := div_pos hM_pos h4n2_pos
    have hh_uc : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous h.continuous
    obtain ⟨δ_uc, hδ_uc_pos, huc⟩ := Metric.uniformContinuous_iff.mp hh_uc ε hε_pos
    obtain ⟨K, hKm, hdisj_K⟩ := hsep (⌈1 / δ_uc⌉₊ + 1)
    have hK1 : 1 ≤ K := by omega
    have h1K_lt : 1 / (K : ℝ) < δ_uc := by
      have hK_gt : 1 / δ_uc < (K : ℝ) := by
        have hceil : 1 / δ_uc ≤ (⌈1 / δ_uc⌉₊ : ℝ) := Nat.le_ceil _
        have hle : (⌈1 / δ_uc⌉₊ + 1 : ℝ) < (K : ℝ) := by exact_mod_cast hKm
        linarith
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < K)).mpr
        ((div_lt_iff₀ hδ_uc_pos).mp hK_gt |>.trans_eq (mul_comm _ _))
    let Idx := Fin N × (Fin n → Fin (K + 1))
    let yMap : Fin N → (Fin n → ℝ) → ℝ := fun q x ↦ ∑ p : Fin n, lam p * φ q (x p)
    have hy_cont : ∀ q, Continuous (yMap q) := fun q ↦ by
      have : ∀ p : Fin n, Continuous (fun x : Fin n → ℝ ↦ φ q (x p)) :=
        fun p ↦ (hφ q).comp (continuous_apply p)
      fun_prop
    let A : Idx → Set ℝ := fun P ↦ yMap P.1 '' activeBox n K P.1 P.2
    have hA_comp : ∀ P, IsCompact (A P) := fun P ↦
      (isCompact_activeBox n K P.1 P.2).image (hy_cont P.1)
    have hA_ne : ∀ P, (A P).Nonempty := fun P ↦ (activeBox_nonempty hn hK1 P.1 P.2).image _
    let c : Idx → ℝ := fun P ↦ h ⟨boxRep n K P.1 P.2, boxRep_mem_Icc hn hK1 P.1 P.2⟩ / (N : ℝ)
    have hc_bound : ∀ P, |c P| ≤ ‖h‖ / (N : ℝ) := fun P ↦ by
      dsimp [c]; rw [abs_div, abs_of_pos hN_pos]
      exact div_le_div_of_nonneg_right
        ((Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm h _)) hN_pos.le
    obtain ⟨g, hg_norm, hg_eq⟩ := exists_bcf_eq_on_disjoint_compact hA_comp hA_ne hdisj_K
      (div_nonneg (norm_nonneg h) hN_pos.le) c hc_bound
    have hg_norm' : ‖g‖ ≤ ‖h‖ / (2 * n + 1 : ℝ) := by
      dsimp [N] at hg_norm; push_cast at hg_norm; exact hg_norm
    refine ⟨g, hg_norm', (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_⟩
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    obtain ⟨G, hG_card, hG_cov⟩ := card_covering_colors_ge hn hK1 x.2
    have hGc_card : Gᶜ.card ≤ n := by
      have hcompl : Gᶜ.card + G.card = 2 * n + 1 := by simp
      omega
    have hdecomp : h x - outerSuperpos lam φ hφ g x =
        (∑ q ∈ G, (h x / (N : ℝ) - g (yMap q x.1))) +
          ∑ q ∈ Gᶜ, (h x / (N : ℝ) - g (yMap q x.1)) := by
      have hsum_h : ∑ _q : Fin N, h x / (N : ℝ) = h x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']
      have hsub_all : h x - ∑ q : Fin N, g (yMap q x.1) =
          ∑ q : Fin N, (h x / (N : ℝ) - g (yMap q x.1)) := by
        rw [Finset.sum_sub_distrib, hsum_h]
      change h x - ∑ q : Fin N, g (yMap q x.1) = _
      rw [hsub_all, ← Finset.sum_add_sum_compl G, add_comm]
    rw [hdecomp]
    have hG_sum : |∑ q ∈ G, (h x / (N : ℝ) - g (yMap q x.1))| ≤ ε := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ q ∈ G, |h x / (N : ℝ) - g (yMap q x.1)| ≤ ε / (N : ℝ) := by
        intro q hq
        obtain ⟨idx, hx_box⟩ := hG_cov q hq
        rw [hg_eq (q, idx) _ ⟨x.1, hx_box, rfl⟩]; dsimp [c]
        rw [← sub_div, abs_div, abs_of_pos hN_pos]
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        have hdist_x : dist x ⟨boxRep n K q idx, boxRep_mem_Icc hn hK1 q idx⟩ < δ_uc := by
          rw [Subtype.dist_eq, dist_pi_lt_iff hδ_uc_pos]; intro p; rw [Real.dist_eq]
          exact (activeBox_coord_dist_lt hn hK1 q idx hx_box
            (boxRep_mem_activeBox hn hK1 q idx) p).trans h1K_lt
        exact ((Real.dist_eq _ _).symm.trans_lt (huc hdist_x)).le
      have hle_sum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hle_sum
      have hG_le_N : (G.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_le_univ G).trans_eq (Fintype.card_fin N)
      have hmul_le := mul_le_mul_of_nonneg_right hG_le_N (div_nonneg hε_pos.le hN_pos.le)
      linarith [mul_div_cancel₀ ε hN_pos.ne']
    have hGc_sum : |∑ q ∈ Gᶜ, (h x / (N : ℝ) - g (yMap q x.1))| ≤
        ((2 * n : ℝ) / (N : ℝ)) * ‖h‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ q ∈ Gᶜ, |h x / (N : ℝ) - g (yMap q x.1)| ≤ 2 * ‖h‖ / (N : ℝ) := fun q _ ↦ by
        have hhx : |h x| ≤ ‖h‖ := (Real.norm_eq_abs _).symm.trans_le (h.norm_coe_le_norm x)
        have hgy : |g (yMap q x.1)| ≤ ‖h‖ / (N : ℝ) :=
          ((Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm _)).trans hg_norm
        have hhxN : |h x / (N : ℝ)| ≤ ‖h‖ / (N : ℝ) := by
          rw [abs_div, abs_of_pos hN_pos]; exact div_le_div_of_nonneg_right hhx hN_pos.le
        have htri : |h x / (N : ℝ) - g (yMap q x.1)| ≤
            |h x / (N : ℝ)| + |g (yMap q x.1)| := by
          simpa using abs_sub_le (h x / (N : ℝ)) 0 (g (yMap q x.1))
        exact htri.trans ((add_le_add hhxN hgy).trans_eq (by ring))
      have hle_sum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hle_sum
      have hGc_r : (Gᶜ.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hGc_card
      have hmul_le : (Gᶜ.card : ℝ) * (2 * ‖h‖ / (N : ℝ)) ≤ (n : ℝ) * (2 * ‖h‖ / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hGc_r (by positivity)
      have heq_rhs : (n : ℝ) * (2 * ‖h‖ / (N : ℝ)) = ((2 * n : ℝ) / (N : ℝ)) * ‖h‖ := by ring
      linarith
    have hcomb : ε + ((2 * n : ℝ) / (N : ℝ)) * ‖h‖ =
        ((4 * n + 1 : ℝ) / (4 * n + 2 : ℝ)) * ‖h‖ := by
      dsimp [ε, N]; push_cast
      have : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have h4n2 : (4 * (n : ℝ) + 2) ≠ 0 := by positivity
      field_simp; ring
    exact (abs_add_le _ _).trans ((add_le_add hG_sum hGc_sum).trans_eq hcomb)

/-- **Kahane–Sprecher–Kolmogorov Universal Monotone Superposition Theorem.**
For every dimension $n \in \mathbb{N}$, there exist positive weights
$\lambda : \mathrm{Fin}\, n \to \mathbb{R}$ and $2n + 1$ continuous monotone inner functions
$\varphi_q : \mathbb{R} \to \mathbb{R}$ mapping $[0, 1]$ into $[0, 1]$ such that every continuous
function $f : [0, 1]^n \to \mathbb{R}$ admits a continuous outer function
$g : \mathbb{R} \to \mathbb{R}$ satisfying
$f(x) = \sum_{q = 0}^{2n} g(\sum_{p = 0}^{n - 1} \lambda_p \varphi_q(x_p))$ for all
$x \in [0, 1]^n$. -/
theorem exists_universal_monotone_superposition (n : ℕ) :
    ∃ (lam : Fin n → ℝ) (φ : Fin (2 * n + 1) → ℝ → ℝ),
      (∀ p, 0 < lam p) ∧
      (∀ q, Continuous (φ q) ∧ Monotone (φ q) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, φ q t ∈ Icc (0 : ℝ) 1) ∧
      ∀ f : (Fin n → ℝ) → ℝ, ContinuousOn f (Icc 0 1) →
        ∃ g : ℝ → ℝ, Continuous g ∧
          ∀ x ∈ Icc (0 : Fin n → ℝ) 1,
            f x = ∑ q : Fin (2 * n + 1), g (∑ p : Fin n, lam p * φ q (x p)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Fin.elim0, fun _ t ↦ max 0 (min 1 t), fun p ↦ p.elim0, fun _ ↦ ?_, fun f _ ↦ ?_⟩
    · exact ⟨continuous_const.max (continuous_const.min continuous_id),
        fun _ _ ht ↦ max_le_max_left 0 (min_le_min_left 1 ht),
        fun _ _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩
    · refine ⟨fun _ ↦ f 0, continuous_const, fun x _ ↦ ?_⟩
      simp [Subsingleton.elim x 0]
  · obtain ⟨lam, hlam_bounds, hli⟩ := exists_pos_linearIndependent_rat n
    have hlam_pos : ∀ p, 0 < lam p := fun p ↦ (hlam_bounds p).1
    obtain ⟨φ, hφ_props, hsep⟩ := exists_separating_monotone_family hn hlam_pos hli
    have hφ_cont : ∀ q, Continuous (φ q) := fun q ↦ (hφ_props q).1
    refine ⟨lam, φ, hlam_pos, hφ_props, fun f hf ↦ ?_⟩
    let fI : C(Icc (0 : Fin n → ℝ) 1, ℝ) :=
      ⟨(Icc (0 : Fin n → ℝ) 1).domRestrict f, hf.domRestrict⟩
    let θ : ℝ := (4 * n + 1 : ℝ) / (4 * n + 2 : ℝ)
    have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
    have hθ_lt : θ < 1 := by dsimp [θ]; rw [div_lt_one (by positivity)]; linarith
    let stepG : C(Icc (0 : Fin n → ℝ) 1, ℝ) → (ℝ →ᵇ ℝ) := fun h ↦
      (exists_contraction_step hn lam φ hφ_cont hsep h).choose
    have hstepG : ∀ h, ‖stepG h‖ ≤ ‖h‖ / (2 * n + 1 : ℝ) ∧
        ‖h - outerSuperpos lam φ hφ_cont (stepG h)‖ ≤ θ * ‖h‖ := fun h ↦
      (exists_contraction_step hn lam φ hφ_cont hsep h).choose_spec
    let remSeq : ℕ → C(Icc (0 : Fin n → ℝ) 1, ℝ) :=
      Nat.rec fI fun _ hr ↦ hr - outerSuperpos lam φ hφ_cont (stepG hr)
    let gSeq : ℕ → (ℝ →ᵇ ℝ) := fun r ↦ stepG (remSeq r)
    have hrem_norm : ∀ r : ℕ, ‖remSeq r‖ ≤ θ ^ r * ‖fI‖ := fun r ↦ by
      induction r with
      | zero => simp [remSeq]
      | succ r ih =>
        exact ((hstepG (remSeq r)).2).trans
          ((mul_le_mul_of_nonneg_left ih hθ_nn).trans_eq (by rw [pow_succ', mul_assoc]))
    have hg_summable : Summable (fun r : ℕ ↦ ‖gSeq r‖) :=
      Summable.of_nonneg_of_le (fun r ↦ norm_nonneg _)
        (fun r ↦ ((hstepG (remSeq r)).1).trans
          ((div_le_div_of_nonneg_right (hrem_norm r) (by positivity)).trans_eq
            (mul_div_assoc _ _ _)))
        ((summable_geometric_of_lt_one hθ_nn hθ_lt).mul_right (‖fI‖ / (2 * n + 1 : ℝ)))
    let gInf : ℝ →ᵇ ℝ := ∑' r : ℕ, gSeq r
    have hg_tendsto : Tendsto (fun m : ℕ ↦ ∑ r ∈ Finset.range m, gSeq r) atTop (𝓝 gInf) :=
      (Summable.of_norm hg_summable).hasSum.tendsto_sum_nat
    refine ⟨gInf, gInf.continuous, fun x hx ↦ ?_⟩
    let xI : Icc (0 : Fin n → ℝ) 1 := ⟨x, hx⟩
    let y : Fin (2 * n + 1) → ℝ := fun q ↦ ∑ p : Fin n, lam p * φ q (x p)
    have h_eval_cont : Continuous (fun F : ℝ →ᵇ ℝ ↦ ∑ q : Fin (2 * n + 1), F (y q)) := by
      have : ∀ q : Fin (2 * n + 1), Continuous (fun F : ℝ →ᵇ ℝ ↦ F (y q)) := fun q ↦
        (LipschitzWith.mk_one fun F₁ F₂ ↦ dist_coe_le_dist (y q)).continuous
      fun_prop
    have htend₁ : Tendsto (fun m : ℕ ↦ ∑ q : Fin (2 * n + 1),
        (∑ r ∈ Finset.range m, gSeq r) (y q)) atTop (𝓝 (∑ q : Fin (2 * n + 1), gInf (y q))) :=
      (h_eval_cont.tendsto gInf).comp hg_tendsto
    have hpart_eq : ∀ m : ℕ,
        ∑ q : Fin (2 * n + 1), (∑ r ∈ Finset.range m, gSeq r) (y q) = f x - remSeq m xI := by
      intro m; induction m with
      | zero =>
        have h0 : remSeq 0 xI = f x := rfl
        simp [h0]
      | succ m ih =>
        have hsum_apply : ∀ q,
            (∑ r ∈ Finset.range (m + 1), gSeq r) (y q) =
              (∑ r ∈ Finset.range m, gSeq r) (y q) + gSeq m (y q) := fun q ↦ by
          rw [Finset.sum_range_succ]; rfl
        simp_rw [hsum_apply, Finset.sum_add_distrib, ih]
        have hrem_succ : remSeq (m + 1) xI =
            remSeq m xI - ∑ q : Fin (2 * n + 1), gSeq m (y q) := rfl
        linarith
    have hrem_tendsto : Tendsto (fun m : ℕ ↦ remSeq m xI) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m ↦ (remSeq m).norm_coe_le_norm xI |>.trans (hrem_norm m))
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).mul_const ‖fI‖)
    have htend₂ : Tendsto (fun m : ℕ ↦ ∑ q : Fin (2 * n + 1),
        (∑ r ∈ Finset.range m, gSeq r) (y q)) atTop (𝓝 (f x)) := by
      simp_rw [hpart_eq]; simpa using tendsto_const_nhds.sub hrem_tendsto
    exact tendsto_nhds_unique htend₂ htend₁

end TentExtensionAndContraction

/-! ### Classical Kolmogorov–Arnold Representation and Sharpness Witnesses -/

section ClassicalRepresentationAndSharpness

/-- **Kolmogorov–Arnold Representation Theorem on $[0, 1]^n$.**
Every continuous function $f : [0, 1]^n \to \mathbb{R}$ admits continuous univariate inner
functions $\varphi_{q, p} : \mathbb{R} \to \mathbb{R}$ and continuous univariate outer functions
$\Phi_q : \mathbb{R} \to \mathbb{R}$ ($0 \le q \le 2n$, $0 \le p < n$) such that
$f(x) = \sum_{q = 0}^{2n} \Phi_q(\sum_{p = 0}^{n - 1} \varphi_{q, p}(x_p))$ for all
$x \in [0, 1]^n$. -/
theorem exists_kolmogorov_arnold_representation (n : ℕ) {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    ∃ (φ : Fin (2 * n + 1) → Fin n → ℝ → ℝ) (Φ : Fin (2 * n + 1) → ℝ → ℝ),
      (∀ q p, Continuous (φ q p)) ∧ (∀ q, Continuous (Φ q)) ∧
      ∀ x ∈ Icc (0 : Fin n → ℝ) 1,
        f x = ∑ q : Fin (2 * n + 1), Φ q (∑ p : Fin n, φ q p (x p)) := by
  obtain ⟨lam, ψ, -, hψ, huniv⟩ := exists_universal_monotone_superposition n
  obtain ⟨g, hg, hfg⟩ := huniv f hf
  exact ⟨fun q p t ↦ lam p * ψ q t, fun _ ↦ g,
    fun q _ ↦ continuous_const.mul (hψ q).1, fun _ ↦ hg, hfg⟩

/-- **Kolmogorov–Arnold Representation Theorem on Compact Boxes $[a, b] \subseteq \mathbb{R}^n$.**
For any $a, b : \mathrm{Fin}\, n \to \mathbb{R}$ with $a \le b$ and any function
$f : (\mathrm{Fin}\, n \to \mathbb{R}) \to \mathbb{R}$ continuous on $[a, b]$, there exist
continuous univariate inner functions $\varphi_{q, p} : \mathbb{R} \to \mathbb{R}$ and continuous
univariate outer functions $\Phi_q : \mathbb{R} \to \mathbb{R}$ representing $f$ on $[a, b]$. -/
theorem exists_kolmogorov_arnold_representation_Icc (n : ℕ) {a b : Fin n → ℝ} (hab : a ≤ b)
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ (φ : Fin (2 * n + 1) → Fin n → ℝ → ℝ) (Φ : Fin (2 * n + 1) → ℝ → ℝ),
      (∀ q p, Continuous (φ q p)) ∧ (∀ q, Continuous (Φ q)) ∧
      ∀ x ∈ Icc a b,
        f x = ∑ q : Fin (2 * n + 1), Φ q (∑ p : Fin n, φ q p (x p)) := by
  let aff : (Fin n → ℝ) → (Fin n → ℝ) := fun y p ↦ a p + (b p - a p) * y p
  have haff_cont : Continuous aff := continuous_pi fun p ↦
    continuous_const.add (continuous_const.mul (continuous_apply p))
  have haff_maps : MapsTo aff (Icc 0 1) (Icc a b) := fun y hy ↦
    ⟨fun p ↦ by
       have hba := sub_nonneg.mpr (hab p)
       have hy0 : 0 ≤ y p := hy.1 p
       dsimp [aff]; nlinarith,
     fun p ↦ by
       have hba := sub_nonneg.mpr (hab p)
       have hy1 : y p ≤ 1 := hy.2 p
       dsimp [aff]; nlinarith⟩
  obtain ⟨φ₀, Φ, hφ₀_cont, hΦ_cont, hrep⟩ :=
    exists_kolmogorov_arnold_representation n (hf.comp haff_cont.continuousOn haff_maps)
  let invCoord : Fin n → ℝ → ℝ := fun p t ↦ if a p = b p then 0 else (t - a p) / (b p - a p)
  have hinv_cont : ∀ p, Continuous (invCoord p) := fun p ↦ by
    dsimp [invCoord]; split_ifs
    · exact continuous_const
    · exact (continuous_id.sub continuous_const).div_const _
  refine ⟨fun q p t ↦ φ₀ q p (invCoord p t), Φ,
    fun q p ↦ (hφ₀_cont q p).comp (hinv_cont p), hΦ_cont, fun x hx ↦ ?_⟩
  let y : Fin n → ℝ := fun p ↦ invCoord p (x p)
  have hy_mem : y ∈ Icc (0 : Fin n → ℝ) 1 := by
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · dsimp [y, invCoord]; split_ifs with hp
      · exact le_rfl
      · have hpos : 0 < b p - a p := lt_of_le_of_ne (sub_nonneg.mpr (hab p))
          (sub_ne_zero.mpr (Ne.symm hp)).symm
        exact div_nonneg (sub_nonneg.mpr (hx.1 p)) hpos.le
    · dsimp [y, invCoord]; split_ifs with hp
      · exact zero_le_one
      · have hpos : 0 < b p - a p := lt_of_le_of_ne (sub_nonneg.mpr (hab p))
          (sub_ne_zero.mpr (Ne.symm hp)).symm
        exact (div_le_one hpos).mpr (sub_le_sub_right (hx.2 p) (a p))
  have haff_y : aff y = x := by
    funext p; dsimp [aff, y, invCoord]; split_ifs with hp
    · linarith [le_antisymm (hp ▸ hx.2 p) (hx.1 p)]
    · have hne : b p - a p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
      field_simp [hne]; ring
  simpa [haff_y, Function.comp_apply, y] using hrep y hy_mem

/-- **Kolmogorov–Arnold Representation for $C^k$ Functions on $[0, 1]^n$.**
Every function $f : (\mathrm{Fin}\, n \to \mathbb{R}) \to \mathbb{R}$ that is $C^k$ on $[0, 1]^n$
admits a continuous Kolmogorov–Arnold superposition representation on $[0, 1]^n$. -/
theorem exists_kolmogorov_arnold_representation_of_contDiffOn (n : ℕ) {k : WithTop ℕ∞}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ k f (Icc 0 1)) :
    ∃ (φ : Fin (2 * n + 1) → Fin n → ℝ → ℝ) (Φ : Fin (2 * n + 1) → ℝ → ℝ),
      (∀ q p, Continuous (φ q p)) ∧ (∀ q, Continuous (Φ q)) ∧
      ∀ x ∈ Icc (0 : Fin n → ℝ) 1,
        f x = ∑ q : Fin (2 * n + 1), Φ q (∑ p : Fin n, φ q p (x p)) :=
  exists_kolmogorov_arnold_representation n hf.continuousOn

/-- Real multiplication $x_0 x_1$ decomposes constructively as a two-term smooth superposition
$(x_0 + x_1)^2 / 4 - (x_0 - x_1)^2 / 4$. -/
theorem mul_eq_two_term_smooth_superposition (x₀ x₁ : ℝ) :
    x₀ * x₁ = (x₀ + x₁) ^ 2 / 4 - (x₀ - x₁) ^ 2 / 4 := by
  ring

/-- Bivariate multiplication $(x_0, x_1) \mapsto x_0 x_1$ on $[0, 1]^2$ cannot be represented by a
single continuous ridge superposition $\Phi(\varphi_0(x_0) + \varphi_1(x_1))$, showing that a
single outer summand is insufficient even for $n = 2$. -/
theorem not_exists_single_continuous_ridge_mul :
    ¬ ∃ (Φ φ₀ φ₁ : ℝ → ℝ), Continuous Φ ∧ Continuous φ₀ ∧ Continuous φ₁ ∧
      ∀ x ∈ Icc (0 : Fin 2 → ℝ) 1, x 0 * x 1 = Φ (φ₀ (x 0) + φ₁ (x 1)) := by
  rintro ⟨Φ, φ₀, φ₁, -, hφ₀, hφ₁, hrep⟩
  have hpair : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a * b = Φ (φ₀ a + φ₁ b) := by
    intro a ha b hb
    have hmem : ![a, b] ∈ Icc (0 : Fin 2 → ℝ) 1 :=
      ⟨Fin.forall_fin_two.mpr ⟨ha.1, hb.1⟩, Fin.forall_fin_two.mpr ⟨ha.2, hb.2⟩⟩
    simpa using hrep ![a, b] hmem
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hφ₀_ne : φ₀ 0 ≠ φ₀ 1 := fun heq ↦ by
    have h01 := hpair 0 h0_mem 1 h1_mem
    have h11 := hpair 1 h1_mem 1 h1_mem
    rw [heq] at h01; linarith
  let g : ℝ → ℝ := fun s ↦ φ₀ s + φ₁ 0
  have hg_cont : Continuous g := hφ₀.add continuous_const
  let u₀ : ℝ := g 0
  let u₁ : ℝ := g 1
  have hu_ne : u₀ ≠ u₁ := fun h ↦ hφ₀_ne (add_right_cancel h)
  have huv : Icc (min u₀ u₁) (max u₀ u₁) ⊆ g '' Icc 0 1 := by
    have huIcc : uIcc u₀ u₁ ⊆ g '' uIcc 0 1 := intermediate_value_uIcc hg_cont.continuousOn
    rwa [uIcc_of_le zero_le_one] at huIcc
  have hΦ_zero : ∀ t ∈ Icc (min u₀ u₁) (max u₀ u₁), Φ t = 0 := fun t ht ↦ by
    obtain ⟨s, hs, rfl⟩ := huv ht
    linarith [hpair s hs 0 h0_mem]
  let mid : ℝ := (u₀ + u₁) / 2
  have hmid_Ioo : mid ∈ Ioo (min u₀ u₁) (max u₀ u₁) := by
    rcases lt_or_gt_of_ne hu_ne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := huv ⟨hmid_Ioo.1.le, hmid_Ioo.2.le⟩
  have hx₀_ne : x₀ ≠ 0 := by
    rintro rfl
    have hmid_eq : mid = u₀ := hx₀_eq.symm
    rcases lt_or_gt_of_ne hu_ne with hlt | hgt
    · rw [min_eq_left hlt.le] at hmid_Ioo; linarith [hmid_Ioo.1]
    · rw [max_eq_left hgt.le] at hmid_Ioo; linarith [hmid_Ioo.2]
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀.1 hx₀_ne.symm
  let ψ : ℝ → ℝ := fun s ↦ φ₀ x₀ + φ₁ s
  have hψ_cont : Continuous ψ := continuous_const.add hφ₁
  have hψ0_eq : ψ 0 = mid := hx₀_eq
  have hψ0 : ψ 0 ∈ Ioo (min u₀ u₁) (max u₀ u₁) := by rw [hψ0_eq]; exact hmid_Ioo
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.mem_nhds_iff.mp ((isOpen_Ioo.preimage hψ_cont).mem_nhds hψ0)
  let x₁ : ℝ := min 1 (δ / 2)
  have hx₁_pos : 0 < x₁ := lt_min one_pos (half_pos hδ_pos)
  have hx₁_mem : x₁ ∈ Icc (0 : ℝ) 1 := ⟨hx₁_pos.le, min_le_left 1 _⟩
  have hx₁_ball : x₁ ∈ ball 0 δ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₁_pos]
    exact (min_le_right 1 (δ / 2)).trans_lt (half_lt_self hδ_pos)
  have hψx₁ : ψ x₁ ∈ Ioo (min u₀ u₁) (max u₀ u₁) := hball hx₁_ball
  have hzero := hΦ_zero (ψ x₁) ⟨hψx₁.1.le, hψx₁.2.le⟩
  have hmul := hpair x₀ hx₀ x₁ hx₁_mem
  have hprod_pos : 0 < x₀ * x₁ := mul_pos hx₀_pos hx₁_pos
  dsimp [ψ] at hzero
  linarith

end ClassicalRepresentationAndSharpness

end PaperLib.KolmogorovArnold
