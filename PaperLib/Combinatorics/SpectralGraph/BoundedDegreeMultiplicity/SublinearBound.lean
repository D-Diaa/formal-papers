module

public import PaperLib.Combinatorics.SpectralGraph.BoundedDegreeMultiplicity.Interlacing

import PaperLib.Combinatorics.SimpleGraph.Energy
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Sublinear $j$-th Eigenvalue Multiplicity in Connected Bounded-Degree Graphs

This module proves the Jiang–Tidor–Yao–Zhang–Zhao sublinear eigenvalue multiplicity theorem: for
every $j \ge 1$ and $\Delta \in \mathbb{N}$, there is an explicit constant $C(\Delta, j) > 0$ such
that every connected $n$-vertex simple graph ($n \ge 3$, $j \le n$) of maximum degree at most
$\Delta$ has $j$-th adjacency eigenvalue multiplicity at most $C(\Delta, j)\,n / \log\log n$,
together with disconnected-matching and complete-graph sharpness witnesses.

## Main definitions

- `PaperLib.SimpleGraph.sublinearMultiplicityConst`,
  `PaperLib.SimpleGraph.halfShiftMatchingGraph`.

## Main results

- `PaperLib.SimpleGraph.Connected.card_le_of_adjEigenvalues_nonpos`.
- `PaperLib.SimpleGraph.sublinearMultiplicityConst_pos`,
  `PaperLib.SimpleGraph.log_log_pos_of_three_le`,
  `PaperLib.SimpleGraph.Connected.eigenvalueMultiplicity_le_div_log_log`.
- `PaperLib.SimpleGraph.disconnected_matching_second_eigenvalue_multiplicity`,
  `PaperLib.SimpleGraph.completeGraph_eigenvalue_neg_one_multiplicity`.

## References

- M. Haiman, C. Schildkraut, S. Zhang, and Y. Zhao, "Graphs with high second eigenvalue
  multiplicity," *Bull. Lond. Math. Soc.* 54 (2022), no. 5, 1630–1652,
  `doi:10.1112/blms.12647`.
- A. Nilli, "On the second eigenvalue of a graph," *Discrete Math.* 91 (1991), no. 2, 207–210,
  `doi:10.1016/0012-365x(91)90112-f`.
- S. Hoory, N. Linial, and A. Wigderson, "Expander graphs and their applications," *Bull. Amer.
  Math. Soc. (N.S.)* 43 (2006), no. 4, 439–561, `doi:10.1090/s0273-0979-06-01126-8`.
- Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023,
  `doi:10.1017/9781009310956`.
-/

public section

open Finset Fintype Matrix _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Nonpositive Eigenvalue Size Bound and Sublinear Multiplicity Theorem -/

section EigenvalueMultiplicityTheorem

/-- Nonpositive $j$-th eigenvalue size bound: if `G` is connected with `G.maxDegree ≤ Δ` and
`G.adjEigenvalues ⟨j - 1, _⟩ ≤ 0`, then `Fintype.card V ≤ j ^ 2 * Δ ^ 2 + 1`. -/
theorem Connected.card_le_of_adjEigenvalues_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {Δ j : ℕ}
    (hΔ : G.maxDegree ≤ Δ) (hj_pos : 1 ≤ j) (hj_le : j ≤ Fintype.card V)
    (hnonpos : G.adjEigenvalues ⟨j - 1, by omega⟩ ≤ 0) :
    Fintype.card V ≤ j ^ 2 * Δ ^ 2 + 1 := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have _ : Fintype T.edgeSet := Fintype.ofFinite _
  have hT_edges : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hT_le_G : T.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (edgeFinset_mono hTG)
  set n : ℕ := Fintype.card V
  let S_top : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < j - 1
  let S_bot : Finset (Fin n) := univ.filter fun i : Fin n ↦ j - 1 ≤ i.1
  have hpart : S_top ∪ S_bot = univ := by ext i; simp [S_top, S_bot]; omega
  have hdisj : Disjoint S_top S_bot := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [S_top, S_bot, mem_filter] at h1 h2; omega
  have hbot_nonpos : ∀ i ∈ S_bot, G.adjEigenvalues i ≤ 0 := by
    intro i hi
    have hle : (⟨j - 1, by omega⟩ : Fin n) ≤ i := (mem_filter.mp hi).2
    exact (G.adjEigenvalues_antitone hle).trans hnonpos
  have hsum_zero : ∑ i ∈ S_top, G.adjEigenvalues i + ∑ i ∈ S_bot, G.adjEigenvalues i = 0 := by
    rw [← Finset.sum_union hdisj, hpart, G.sum_adjEigenvalues_eq_zero]
  have hsq_bot : ∑ i ∈ S_bot, G.adjEigenvalues i ^ 2 ≤ (∑ i ∈ S_bot, G.adjEigenvalues i) ^ 2 := by
    have hnn : ∀ i ∈ S_bot, 0 ≤ -G.adjEigenvalues i :=
      fun i hi ↦ neg_nonneg.mpr (hbot_nonpos i hi)
    have h1 : ∑ i ∈ S_bot, (-G.adjEigenvalues i) ^ 2 ≤
        (∑ i ∈ S_bot, (-G.adjEigenvalues i)) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg hnn
    simpa [Finset.sum_neg_distrib] using h1
  have habs_le : ∀ i : Fin n, |G.adjEigenvalues i| ≤ (Δ : ℝ) := by
    intro i
    let hA := G.isHermitian_adjMatrix_real
    let σ : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin n)
    have heq : G.adjEigenvalues i = hA.eigenvalues (σ i) := by
      rw [adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    rw [heq]
    calc
      |hA.eigenvalues (σ i)| ≤ (G.adjMatrix ℝ).realSpectralRadius :=
        (G.isSymm_adjMatrix (α := ℝ)).abs_eigenvalue_le_realSpectralRadius (σ i)
      _ = G.adjSpectralRadius := G.adjSpectralRadius_def.symm
      _ ≤ G.maxDegree := G.adjSpectralRadius_le_maxDegree
      _ ≤ Δ := by exact_mod_cast hΔ
  have hcard_top : #S_top = j - 1 := by
    have heq : S_top = Finset.Iio (⟨j - 1, by omega⟩ : Fin n) := by ext i; simp [S_top, Fin.lt_def]
    rw [heq, Fin.card_Iio]
  have htop_sq : ∑ i ∈ S_top, G.adjEigenvalues i ^ 2 ≤ ((j - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2 := by
    calc
      ∑ i ∈ S_top, G.adjEigenvalues i ^ 2 =
          ∑ i ∈ S_top, |G.adjEigenvalues i| ^ 2 := by simp [sq_abs]
      _ ≤ ∑ _i ∈ S_top, (Δ : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (habs_le i) 2
      _ = ((j - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2 := by rw [Finset.sum_const, hcard_top, nsmul_eq_mul]
  have htop_sum_sq : (∑ i ∈ S_top, G.adjEigenvalues i) ^ 2 ≤
      ((j - 1 : ℕ) : ℝ) ^ 2 * (Δ : ℝ) ^ 2 := by
    have habs_sum : |∑ i ∈ S_top, G.adjEigenvalues i| ≤ ((j - 1 : ℕ) : ℝ) * (Δ : ℝ) := by
      calc
        |∑ i ∈ S_top, G.adjEigenvalues i| ≤ ∑ i ∈ S_top, |G.adjEigenvalues i| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ S_top, (Δ : ℝ) := Finset.sum_le_sum fun i _ ↦ habs_le i
        _ = ((j - 1 : ℕ) : ℝ) * (Δ : ℝ) := by rw [Finset.sum_const, hcard_top, nsmul_eq_mul]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs_sum 2
    rw [sq_abs] at hpow
    calc
      (∑ i ∈ S_top, G.adjEigenvalues i) ^ 2 ≤ (((j - 1 : ℕ) : ℝ) * (Δ : ℝ)) ^ 2 := hpow
      _ = ((j - 1 : ℕ) : ℝ) ^ 2 * (Δ : ℝ) ^ 2 := by ring
  have hbot_eq_neg_top : (∑ i ∈ S_bot, G.adjEigenvalues i) ^ 2 =
      (∑ i ∈ S_top, G.adjEigenvalues i) ^ 2 := by
    have hneg : ∑ i ∈ S_bot, G.adjEigenvalues i = -∑ i ∈ S_top, G.adjEigenvalues i := by linarith
    rw [hneg, neg_sq]
  have htotal : 2 * (G.edgeFinset.card : ℝ) ≤ (j : ℝ) ^ 2 * (Δ : ℝ) ^ 2 := by
    rw [← G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset, ← hpart, Finset.sum_union hdisj]
    have hj_ge : ((j - 1 : ℕ) : ℝ) + ((j - 1 : ℕ) : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
      have hj1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj_pos
      nlinarith
    calc
      ∑ i ∈ S_top, G.adjEigenvalues i ^ 2 + ∑ i ∈ S_bot, G.adjEigenvalues i ^ 2 ≤
          ((j - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2 + ((j - 1 : ℕ) : ℝ) ^ 2 * (Δ : ℝ) ^ 2 := by
        linarith [hsq_bot, hbot_eq_neg_top, htop_sq, htop_sum_sq]
      _ = (((j - 1 : ℕ) : ℝ) + ((j - 1 : ℕ) : ℝ) ^ 2) * (Δ : ℝ) ^ 2 := by ring
      _ ≤ (j : ℝ) ^ 2 * (Δ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hj_ge (sq_nonneg _)
  have hnat_2e : 2 * G.edgeFinset.card ≤ j ^ 2 * Δ ^ 2 := by exact_mod_cast htotal
  omega

/-- Explicit positive constant $C(\Delta, j) > 0$ in the sublinear eigenvalue-multiplicity bound:
`36 * Real.log (max (Δ + 1) 3) + 2 * j + 2`. -/
@[expose] noncomputable def sublinearMultiplicityConst (Δ j : ℕ) : ℝ :=
  36 * Real.log ((max (Δ + 1) 3 : ℕ) : ℝ) + 2 * (j : ℝ) + 2

/-- `sublinearMultiplicityConst Δ j` is strictly positive for all `Δ, j : ℕ`. -/
theorem sublinearMultiplicityConst_pos (Δ j : ℕ) :
    0 < sublinearMultiplicityConst Δ j := by
  unfold sublinearMultiplicityConst
  have hB : (1 : ℝ) < ((max (Δ + 1) 3 : ℕ) : ℝ) := by
    have : 3 ≤ max (Δ + 1) 3 := le_max_right _ _
    exact_mod_cast (by omega : 1 < max (Δ + 1) 3)
  have hlog : 0 < Real.log ((max (Δ + 1) 3 : ℕ) : ℝ) := Real.log_pos hB
  positivity

/-- For every integer `n ≥ 3`, `0 < Real.log (Real.log (n : ℝ))`. -/
theorem log_log_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.log (Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h3_le : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp_lt : Real.exp 1 < (n : ℝ) := Real.exp_one_lt_three.trans_le h3_le
  have h1_lt_log : 1 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr hexp_lt
  exact Real.log_pos h1_lt_log

private lemma pos_and_log_bounds_of_three_le {n : ℕ} (hn3 : 3 ≤ n) :
    0 < Real.log (Real.log (n : ℝ)) ∧
      (0 : ℝ) < (n : ℝ) ∧
      1 < Real.log (n : ℝ) ∧
      0 < Real.log (n : ℝ) := by
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt hn_pos_real).mpr
      (Real.exp_one_lt_three.trans_le (by exact_mod_cast hn3))
  exact ⟨log_log_pos_of_three_le hn3, hn_pos_real, hlogn_gt1, by linarith⟩

private lemma radius_pow_bound_le_div_log_log {n B r₁ r : ℕ} (hn3 : 3 ≤ n) (hB_ge3 : 3 ≤ B)
    (hLn_ge : 36 * Real.log (B : ℝ) ≤ Real.log (Real.log (n : ℝ)))
    (hr₁_eq : r₁ = Nat.floor (Real.log (Real.log (n : ℝ)) / (16 * Real.log (B : ℝ))))
    (hr_eq : r = r₁ + B ^ (2 * r₁) * Nat.ceil (Real.log (Real.log (n : ℝ))) * r₁) :
    (B : ℝ) ^ (2 * (r + 1)) ≤ (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
  set Ln : ℝ := Real.log (Real.log (n : ℝ))
  obtain ⟨hLn_pos, hn_pos_real, hlogn_gt1, hlogn_pos⟩ := pos_and_log_bounds_of_three_le hn3
  have hexp_Ln : Real.exp Ln = Real.log (n : ℝ) := Real.exp_log hlogn_pos
  have hlogB_gt1 : 1 < Real.log (B : ℝ) :=
    (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < (B : ℝ))).mpr
      (Real.exp_one_lt_three.trans_le (by exact_mod_cast hB_ge3))
  have hlogB_pos : 0 < Real.log (B : ℝ) := by linarith
  have hLn_gt36 : 36 < Ln := by nlinarith
  have hdiv_ge2 : ((2 : ℕ) : ℝ) ≤ Ln / (16 * Real.log (B : ℝ)) := by
    norm_num
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hr₁_ge2 : 2 ≤ r₁ := hr₁_eq ▸ Nat.le_floor hdiv_ge2
  have hr₁_le : (r₁ : ℝ) ≤ Ln / (16 * Real.log (B : ℝ)) :=
    hr₁_eq ▸ Nat.floor_le (by positivity)
  set Q : ℕ := B ^ (2 * r₁)
  set K : ℕ := Nat.ceil Ln
  have h2r₁_logB : (2 * (r₁ : ℝ)) * Real.log (B : ℝ) ≤ Ln / 8 := by
    have hmul := mul_le_mul_of_nonneg_right hr₁_le (by positivity : 0 ≤ 16 * Real.log (B : ℝ))
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    linarith
  have hQ_le : (Q : ℝ) ≤ Real.exp (Ln / 8) := by
    have hQ_eq : (Q : ℝ) = Real.exp ((2 * (r₁ : ℝ)) * Real.log (B : ℝ)) := by
      dsimp [Q]
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      push_cast; ring_nf
    rw [hQ_eq]
    exact Real.exp_le_exp.mpr h2r₁_logB
  have hK_le : (K : ℝ) ≤ 16 * Real.exp (Ln / 8) := by
    have hK1 : (K : ℝ) < Ln + 1 := Nat.ceil_lt_add_one hLn_pos.le
    have hexp1 : Ln / 8 + 1 ≤ Real.exp (Ln / 8) := Real.add_one_le_exp (Ln / 8)
    linarith
  have hr₁log_le : (r₁ : ℝ) * Real.log (B : ℝ) ≤ Real.exp (Ln / 8) := by
    have hexp1 : Ln / 8 + 1 ≤ Real.exp (Ln / 8) := Real.add_one_le_exp (Ln / 8)
    linarith
  have hr1_bound : 2 * ((r : ℝ) + 1) ≤ 4 * (Q : ℝ) * (K : ℝ) * (r₁ : ℝ) := by
    have hQ_ge9 : 9 ≤ Q := by
      dsimp [Q]
      calc
        9 = 3 ^ 2 := by norm_num
        _ ≤ B ^ 2 := Nat.pow_le_pow_left hB_ge3 2
        _ ≤ B ^ (2 * r₁) := Nat.pow_le_pow_right (by omega) (by omega)
    have hK_ge37 : 37 ≤ K := by
      have h36 : (36 : ℝ) < (K : ℝ) := hLn_gt36.trans_le (Nat.le_ceil Ln)
      by_contra! hlt37
      have : (K : ℝ) ≤ 36 := by exact_mod_cast Nat.le_of_lt_succ hlt37
      linarith
    have hnat : 2 * (r + 1) ≤ 4 * Q * K * r₁ := by
      rw [hr_eq]
      have hQK_pos : 1 ≤ Q * K := Nat.mul_pos (by omega) (by omega)
      nlinarith
    exact_mod_cast hnat
  have hexp_prod : 2 * ((r : ℝ) + 1) * Real.log (B : ℝ) ≤ 64 * Real.exp (3 * Ln / 8) := by
    calc
      2 * ((r : ℝ) + 1) * Real.log (B : ℝ) ≤
          (4 * (Q : ℝ) * (K : ℝ) * (r₁ : ℝ)) * Real.log (B : ℝ) :=
        mul_le_mul_of_nonneg_right hr1_bound hlogB_pos.le
      _ = 4 * (Q : ℝ) * (K : ℝ) * ((r₁ : ℝ) * Real.log (B : ℝ)) := by ring
      _ ≤ 4 * Real.exp (Ln / 8) * (16 * Real.exp (Ln / 8)) * Real.exp (Ln / 8) := by
        have h1 : 4 * (Q : ℝ) ≤ 4 * Real.exp (Ln / 8) := by linarith
        have h2 : 4 * (Q : ℝ) * (K : ℝ) ≤ 4 * Real.exp (Ln / 8) * (16 * Real.exp (Ln / 8)) :=
          mul_le_mul h1 hK_le (by positivity) (by positivity)
        exact mul_le_mul h2 hr₁log_le (by positivity) (by positivity)
      _ = 64 * (Real.exp (Ln / 8) * Real.exp (Ln / 8) * Real.exp (Ln / 8)) := by ring
      _ = 64 * Real.exp (3 * Ln / 8) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
  have h128_le_exp5 : (128 : ℝ) ≤ Real.exp (5 * Ln / 8) := by
    have hbase : (6 : ℝ) ≤ Real.exp (5 * Ln / 32) := by
      have h1 := Real.add_one_le_exp (5 * Ln / 32)
      linarith
    have hpow4 : (6 : ℝ) ^ 4 ≤ Real.exp (5 * Ln / 32) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hbase 4
    rw [← Real.exp_nat_mul] at hpow4
    have hexp_eq : ((4 : ℕ) : ℝ) * (5 * Ln / 32) = 5 * Ln / 8 := by push_cast; ring
    rw [hexp_eq] at hpow4
    linarith [show (128 : ℝ) ≤ (6 : ℝ) ^ 4 by norm_num]
  have hexp_half_logn :
      2 * ((r : ℝ) + 1) * Real.log (B : ℝ) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    have hsplit : Real.log (n : ℝ) = Real.exp (3 * Ln / 8) * Real.exp (5 * Ln / 8) := by
      rw [← Real.exp_add, show 3 * Ln / 8 + 5 * Ln / 8 = Ln by ring, hexp_Ln]
    rw [hsplit]
    nlinarith [Real.exp_pos (3 * Ln / 8)]
  have hB_le_sqrt_n :
      (B : ℝ) ^ (2 * (r + 1)) ≤ Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
    have hB_eq : (B : ℝ) ^ (2 * (r + 1)) = Real.exp (2 * ((r : ℝ) + 1) * Real.log (B : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      push_cast; ring_nf
    rw [hB_eq]
    exact Real.exp_le_exp.mpr hexp_half_logn
  have hLn_le_sqrt_n : Ln ≤ Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
    have hLn_le_half : Ln ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
      have h1 : Ln / 2 + 1 ≤ Real.exp (Ln / 2) := Real.add_one_le_exp (Ln / 2)
      have hsq : Real.log (n : ℝ) = Real.exp (Ln / 2) * Real.exp (Ln / 2) := by
        rw [← Real.exp_add, add_halves, hexp_Ln]
      nlinarith [Real.exp_pos (Ln / 2)]
    have hexp_id := Real.add_one_le_exp ((1 / 2 : ℝ) * Real.log (n : ℝ))
    linarith
  rw [le_div_iff₀ hLn_pos]
  calc
    (B : ℝ) ^ (2 * (r + 1)) * Ln ≤
        Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) *
          Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul hB_le_sqrt_n hLn_le_sqrt_n hLn_pos.le (by positivity)
    _ = Real.exp (Real.log (n : ℝ)) := by
      rw [← Real.exp_add]
      ring_nf
    _ = (n : ℝ) := Real.exp_log hn_pos_real

private lemma pruned_ball_spectralRadius_pow_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r₁ r₂ : ℕ} {V₀ S_keep : Finset V} {lam : ℝ}
    (hV₀_net : IsMetricNet G r₁ V₀) (hdisj : Disjoint S_keep V₀)
    (hv_rad : ∀ u ∈ S_keep, (ballSubgraph G (r₁ + r₂) u).adjSpectralRadius ≤ lam)
    (v : (S_keep : Set V)) :
    (ballSubgraph (G.induce (S_keep : Set V)) r₂ v).adjSpectralRadius ^ (2 * r₁) ≤
      lam ^ (2 * r₁) - 1 := by
  classical
  let W_H : Set V := (S_keep : Set V)
  let H : SimpleGraph W_H := G.induce W_H
  set r : ℕ := r₁ + r₂
  have hv_rad_le : (ballSubgraph G r v.1).adjSpectralRadius ≤ lam := hv_rad v.1 v.2
  let BG : Finset V := G.metricBallFinset v.1 r
  let BH_sub : Finset W_H := H.metricBallFinset v r₂
  let BH : Finset V := BH_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hBH_sub_BG : BH ⊆ BG := by
    intro x hx
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    rw [mem_metricBallFinset_iff] at hx' ⊢
    have hhom := (Embedding.induce (G := G) W_H).toHom.edist_le v x'
    exact (hhom.trans hx').trans (by norm_cast; omega)
  let K_keep : Finset BG := univ.filter fun x : BG ↦ x.1 ∈ BH
  let S_v : Finset BG := univ \ K_keep
  have hsdiff_Sv : (univ : Finset BG) \ S_v = K_keep := by ext x; simp [S_v]
  have hv_BG : v.1 ∈ BG := G.self_mem_metricBallFinset v.1 r
  have hv_K : (⟨v.1, hv_BG⟩ : BG) ∈ K_keep := by
    simp only [K_keep, mem_filter, mem_univ, true_and, BH, mem_map]
    exact ⟨v, H.self_mem_metricBallFinset v r₂, rfl⟩
  have hne_compl : ((univ : Finset BG) \ S_v).Nonempty := by
    rw [hsdiff_Sv]; exact ⟨⟨v.1, hv_BG⟩, hv_K⟩
  have hSv_net : IsMetricNet (ballSubgraph G r v.1) r₁ S_v := by
    rw [isMetricNet_iff]
    intro x
    by_cases hxS : x ∈ S_v
    · exact ⟨x, hxS, by simp⟩
    · have hxK : x ∈ K_keep := by simpa [S_v] using hxS
      obtain ⟨x_H, hx_H_ball, hx_H_val⟩ := mem_map.mp (mem_filter.mp hxK).2
      simp only [Function.Embedding.coeFn_mk] at hx_H_val
      rw [mem_metricBallFinset_iff] at hx_H_ball
      have hvx_G : G.edist v.1 x.1 ≤ (r₂ : ℕ∞) := by
        rw [← hx_H_val]
        exact ((Embedding.induce (G := G) W_H).toHom.edist_le v x_H).trans hx_H_ball
      obtain ⟨z₀, hz₀_V₀, hxz₀⟩ := isMetricNet_iff.mp hV₀_net x.1
      have hne_top : G.edist x.1 z₀ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hxz₀
      obtain ⟨p, hp_len⟩ := G.exists_walk_of_edist_ne_top hne_top
      have hp_le_r₁ : (p.length : ℕ∞) ≤ (r₁ : ℕ∞) := hp_len.symm ▸ hxz₀
      have hp_in_BG : ∀ y ∈ p.support, y ∈ (BG : Set V) := by
        intro y hy
        rw [Finset.mem_coe, mem_metricBallFinset_iff]
        let p_xy := p.takeUntil y hy
        have hxy : G.edist x.1 y ≤ (r₁ : ℕ∞) := by
          calc
            G.edist x.1 y ≤ p_xy.length := G.edist_le p_xy
            _ ≤ p.length := by exact_mod_cast p.length_takeUntil_le_length hy
            _ ≤ (r₁ : ℕ∞) := hp_le_r₁
        calc
          G.edist v.1 y ≤ G.edist v.1 x.1 + G.edist x.1 y := G.edist_triangle
          _ ≤ (r₂ : ℕ∞) + (r₁ : ℕ∞) := add_le_add hvx_G hxy
          _ = (r : ℕ∞) := by dsimp [r]; norm_cast; omega
      let z₀_BG : BG := ⟨z₀, hp_in_BG z₀ p.end_mem_support⟩
      have hz₀_Sv : z₀_BG ∈ S_v := by
        simp only [S_v, mem_sdiff, mem_univ, true_and, K_keep, mem_filter, BH, mem_map]
        rintro ⟨w_H, _, hw_val⟩
        simp only [Function.Embedding.coeFn_mk] at hw_val
        have hz₀_keep : z₀ ∈ S_keep := by
          have h1 : z₀_BG.1 ∈ W_H := hw_val ▸ w_H.2
          exact Finset.mem_coe.mp h1
        exact Finset.disjoint_left.mp hdisj hz₀_keep hz₀_V₀
      let p_ind := p.induce (BG : Set V) hp_in_BG
      have hp_ind_len : p_ind.length = p.length := by
        have h := congrArg Walk.length (Walk.map_induce (s := (BG : Set V)) p hp_in_BG)
        rwa [Walk.length_map] at h
      have hwalk_ball : (ballSubgraph G r v.1).edist x z₀_BG ≤ (r₁ : ℕ∞) := by
        calc
          (ballSubgraph G r v.1).edist x z₀_BG ≤ p_ind.length :=
            (ballSubgraph G r v.1).edist_le p_ind
          _ = (p.length : ℕ∞) := by rw [hp_ind_len]
          _ ≤ (r₁ : ℕ∞) := hp_le_r₁
      exact ⟨z₀_BG, hz₀_Sv, hwalk_ball⟩
  have hred := adjSpectralRadius_induce_sdiff_pow_le hSv_net hne_compl
  let compl_Sv : Set BG := (((univ : Finset BG) \ S_v : Finset BG) : Set BG)
  have ha_keep (a : compl_Sv) : a.1.1 ∈ W_H := by
    have haK : a.1 ∈ K_keep := hsdiff_Sv ▸ Finset.mem_coe.mp a.2
    obtain ⟨w_H, _, hw⟩ := mem_map.mp (mem_filter.mp haK).2
    simp only [Function.Embedding.coeFn_mk] at hw
    exact hw ▸ w_H.2
  have ha_ball (a : compl_Sv) : (⟨a.1.1, ha_keep a⟩ : W_H) ∈ BH_sub := by
    have haK : a.1 ∈ K_keep := hsdiff_Sv ▸ Finset.mem_coe.mp a.2
    obtain ⟨w_H, hw_ball, hw⟩ := mem_map.mp (mem_filter.mp haK).2
    simp only [Function.Embedding.coeFn_mk] at hw
    have heq : (⟨a.1.1, ha_keep a⟩ : W_H) = w_H := Subtype.ext hw.symm
    rwa [heq]
  have hiso_rad :
      ((ballSubgraph G r v.1).induce compl_Sv).adjSpectralRadius =
        (ballSubgraph H r₂ v).adjSpectralRadius := by
    let e_vert : compl_Sv ≃ BH_sub :=
      { toFun := fun a ↦ ⟨⟨a.1.1, ha_keep a⟩, ha_ball a⟩
        invFun := fun b ↦
          ⟨⟨b.1.1, hBH_sub_BG (mem_map.mpr ⟨b.1, b.2, rfl⟩)⟩,
            Finset.mem_coe.mpr (by
              rw [hsdiff_Sv, mem_filter]
              exact ⟨mem_univ _, mem_map.mpr ⟨b.1, b.2, rfl⟩⟩)⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
    let iso : (ballSubgraph G r v.1).induce compl_Sv ≃g ballSubgraph H r₂ v :=
      { toEquiv := e_vert
        map_rel_iff' := Iff.rfl }
    exact iso.adjSpectralRadius_eq
  rw [hiso_rad] at hred
  have hlam_pow : (ballSubgraph G r v.1).adjSpectralRadius ^ (2 * r₁) ≤ lam ^ (2 * r₁) :=
    pow_le_pow_left₀ (adjSpectralRadius_nonneg _) hv_rad_le (2 * r₁)
  change (ballSubgraph H r₂ v).adjSpectralRadius ^ (2 * r₁) ≤ lam ^ (2 * r₁) - 1
  linarith

private lemma pruned_graph_multiplicity_le_div_log_log {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {n B r₁ : ℕ} {lam : ℝ}
    (hn3 : 3 ≤ n) (hB_pos : 1 ≤ B) (hcard_le : Fintype.card W ≤ n)
    (hlam_pos : 0 < lam) (hlam_le_B : lam ≤ (B : ℝ))
    (hv_drop : ∀ v : W,
      (ballSubgraph H (B ^ (2 * r₁) * Nat.ceil (Real.log (Real.log (n : ℝ))) * r₁) v
        ).adjSpectralRadius ^ (2 * r₁) ≤ lam ^ (2 * r₁) - 1) :
    (H.eigenvalueMultiplicity lam : ℝ) ≤ (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
  set Ln : ℝ := Real.log (Real.log (n : ℝ))
  obtain ⟨hLn_pos, hn_pos_real, _hlogn_gt1, hlogn_pos⟩ := pos_and_log_bounds_of_three_le hn3
  have hexp_Ln : Real.exp Ln = Real.log (n : ℝ) := Real.exp_log hlogn_pos
  set Q : ℕ := B ^ (2 * r₁)
  set K : ℕ := Nat.ceil Ln
  set m : ℕ := Q * K
  set r₂ : ℕ := m * r₁
  by_cases hW_ne : Nonempty W
  · let v_any : W := Classical.arbitrary W
    have h1_le_lam_pow : 1 ≤ lam ^ (2 * r₁) := by
      have h0 : 0 ≤ (ballSubgraph H r₂ v_any).adjSpectralRadius ^ (2 * r₁) :=
        pow_nonneg (adjSpectralRadius_nonneg _) _
      linarith [hv_drop v_any]
    have hlam_pow_le_Q : lam ^ (2 * r₁) ≤ (Q : ℝ) := by
      dsimp [Q]
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ hlam_pos.le hlam_le_B (2 * r₁)
    let filt_H := @Finset.filter (Fin (Fintype.card W))
      (fun i ↦ H.adjEigenvalues i = lam) (Classical.decPred _) Finset.univ
    have hmult_sum_le :
        (H.eigenvalueMultiplicity lam : ℝ) * (lam ^ (2 * r₁)) ^ m ≤
          ∑ i : Fin (Fintype.card W), H.adjEigenvalues i ^ (2 * r₂) := by
      have hpow_m : (lam ^ (2 * r₁)) ^ m = lam ^ (2 * r₂) := by
        rw [← pow_mul]; dsimp [r₂]; ring_nf
      rw [hpow_m, H.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues lam,
        Finset.filter_congr_decidable]
      calc
        (#filt_H : ℝ) * lam ^ (2 * r₂) = ∑ _i ∈ filt_H, lam ^ (2 * r₂) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ filt_H, H.adjEigenvalues i ^ (2 * r₂) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
        _ ≤ ∑ i : Fin (Fintype.card W), H.adjEigenvalues i ^ (2 * r₂) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ ?_
          rw [pow_mul]
          exact pow_nonneg (sq_nonneg _) r₂
    have hmoment_le :
        ∑ i : Fin (Fintype.card W), H.adjEigenvalues i ^ (2 * r₂) ≤
          (n : ℝ) * (lam ^ (2 * r₁) - 1) ^ m := by
      calc
        ∑ i : Fin (Fintype.card W), H.adjEigenvalues i ^ (2 * r₂) ≤
            ∑ v : W, (ballSubgraph H r₂ v).adjSpectralRadius ^ (2 * r₂) :=
          sum_adjEigenvalues_pow_two_mul_le H r₂
        _ ≤ ∑ _v : W, (lam ^ (2 * r₁) - 1) ^ m := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have h2r₂ : 2 * r₂ = (2 * r₁) * m := by dsimp [r₂]; ring
          rw [h2r₂, pow_mul]
          exact pow_le_pow_left₀ (pow_nonneg (adjSpectralRadius_nonneg _) _) (hv_drop v) m
        _ = (Fintype.card W : ℝ) * (lam ^ (2 * r₁) - 1) ^ m := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (lam ^ (2 * r₁) - 1) ^ m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (pow_nonneg (by linarith) m)
    have hlam_pow_pos : 0 < (lam ^ (2 * r₁)) ^ m := by positivity
    have hratio :
        (H.eigenvalueMultiplicity lam : ℝ) ≤ (n : ℝ) * (1 - (lam ^ (2 * r₁))⁻¹) ^ m := by
      have h1 : (H.eigenvalueMultiplicity lam : ℝ) ≤
          (n : ℝ) * ((lam ^ (2 * r₁) - 1) ^ m / (lam ^ (2 * r₁)) ^ m) := by
        rw [← mul_div_assoc, le_div_iff₀ hlam_pow_pos]
        exact hmult_sum_le.trans hmoment_le
      rwa [← div_pow, show (lam ^ (2 * r₁) - 1) / lam ^ (2 * r₁) =
        1 - (lam ^ (2 * r₁))⁻¹ by field_simp] at h1
    have hexp_decay : (1 - (lam ^ (2 * r₁))⁻¹) ^ m ≤ Ln⁻¹ := by
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
        have : 0 < Q := Nat.pow_pos hB_pos
        positivity
      have hinv_ge : (Q : ℝ)⁻¹ ≤ (lam ^ (2 * r₁))⁻¹ :=
        inv_anti₀ (by linarith) hlam_pow_le_Q
      have hbase_le : 1 - (lam ^ (2 * r₁))⁻¹ ≤ Real.exp (-(Q : ℝ)⁻¹) := by
        have hexp := Real.add_one_le_exp (-(Q : ℝ)⁻¹)
        linarith
      have hbase_nn : 0 ≤ 1 - (lam ^ (2 * r₁))⁻¹ := by
        have : (lam ^ (2 * r₁))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le_lam_pow
        linarith
      calc
        (1 - (lam ^ (2 * r₁))⁻¹) ^ m ≤ Real.exp (-(Q : ℝ)⁻¹) ^ m :=
          pow_le_pow_left₀ hbase_nn hbase_le m
        _ = Real.exp (-((m : ℝ) * (Q : ℝ)⁻¹)) := by
          rw [← Real.exp_nat_mul]; ring_nf
        _ = Real.exp (-(K : ℝ)) := by
          dsimp [m]
          push_cast
          have hcancel : (Q : ℝ) * (K : ℝ) * (Q : ℝ)⁻¹ = (K : ℝ) := by field_simp [hQ_pos.ne']
          rw [hcancel]
        _ ≤ Real.exp (-Ln) := Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil Ln))
        _ = (Real.log (n : ℝ))⁻¹ := by rw [Real.exp_neg, hexp_Ln]
        _ ≤ Ln⁻¹ := by
          have hLn_le_logn : Ln ≤ Real.log (n : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos hlogn_pos]
          exact inv_anti₀ hLn_pos hLn_le_logn
    calc
      (H.eigenvalueMultiplicity lam : ℝ) ≤ (n : ℝ) * Ln⁻¹ :=
        hratio.trans (mul_le_mul_of_nonneg_left hexp_decay hn_pos_real.le)
      _ = (n : ℝ) / Ln := (div_eq_mul_inv (n : ℝ) Ln).symm
  · have hcard0 : Fintype.card W = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hW_ne)
    have hmult0 : H.eigenvalueMultiplicity lam = 0 := by
      rw [H.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues]
      exact Nat.eq_zero_of_le_zero ((Finset.card_le_univ _).trans (by simp [hcard0]))
    rw [hmult0, Nat.cast_zero]
    positivity

private lemma nonpos_multiplicity_le_div_log_log {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {Δ j : ℕ}
    (hj_pos : 1 ≤ j) (hj_le : j ≤ Fintype.card V) (hn3 : 3 ≤ Fintype.card V)
    (hΔ : G.maxDegree ≤ Δ) (hlam_nonpos : G.adjEigenvalues ⟨j - 1, by omega⟩ ≤ 0) :
    (G.eigenvalueMultiplicity (G.adjEigenvalues ⟨j - 1, by omega⟩) : ℝ) ≤
      sublinearMultiplicityConst Δ j * (Fintype.card V : ℝ) /
        Real.log (Real.log (Fintype.card V : ℝ)) := by
  set n : ℕ := Fintype.card V
  set lam : ℝ := G.adjEigenvalues ⟨j - 1, by omega⟩
  set B : ℕ := max (Δ + 1) 3
  have hB_ge3 : 3 ≤ B := le_max_right _ _
  have hΔ1_le_B : Δ + 1 ≤ B := le_max_left _ _
  set Ln : ℝ := Real.log (Real.log (n : ℝ))
  obtain ⟨hLn_pos, hn_pos_real, _hlogn_gt1, hlogn_pos⟩ := pos_and_log_bounds_of_three_le hn3
  have hn_le_jb : n ≤ j ^ 2 * Δ ^ 2 + 1 :=
    Connected.card_le_of_adjEigenvalues_nonpos hG hΔ hj_pos hj_le hlam_nonpos
  have hn_le_sq : (n : ℝ) ≤ ((j : ℝ) * (B : ℝ)) ^ 2 := by
    have h2 : j ^ 2 * Δ ^ 2 + 1 ≤ (j * B) ^ 2 := by
      have hstep : j ^ 2 * Δ ^ 2 + 1 ≤ j ^ 2 * (Δ + 1) ^ 2 := by
        have hj2 : 1 ≤ j ^ 2 := Nat.one_le_pow 2 j hj_pos
        nlinarith
      exact hstep.trans (by nlinarith [Nat.pow_le_pow_left hΔ1_le_B 2])
    exact_mod_cast hn_le_jb.trans h2
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.log ((j : ℝ) * (B : ℝ)) := by
    calc
      Real.log (n : ℝ) ≤ Real.log (((j : ℝ) * (B : ℝ)) ^ 2) :=
        Real.log_le_log hn_pos_real hn_le_sq
      _ = 2 * Real.log ((j : ℝ) * (B : ℝ)) := Real.log_pow _ 2
  have hlogj_le : Real.log (j : ℝ) ≤ (j : ℝ) := by
    have hj_r : (0 : ℝ) < (j : ℝ) := by positivity
    linarith [Real.log_le_sub_one_of_pos hj_r]
  have hLn_le_C : Ln ≤ sublinearMultiplicityConst Δ j := by
    have hLn_le_logn : Ln ≤ Real.log (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hlogn_pos]
    rw [Real.log_mul (by positivity) (by positivity)] at hlogn_le
    unfold sublinearMultiplicityConst
    change Ln ≤ 36 * Real.log (B : ℝ) + 2 * (j : ℝ) + 2
    have hlogB_pos : 0 < Real.log (B : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    linarith
  rw [le_div_iff₀ hLn_pos]
  have hmult_le_n : (G.eigenvalueMultiplicity lam : ℝ) ≤ (n : ℝ) := by
    rw [G.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues]
    exact_mod_cast (Finset.card_le_univ _).trans (by simp [n])
  calc
    (G.eigenvalueMultiplicity lam : ℝ) * Ln ≤
        (n : ℝ) * sublinearMultiplicityConst Δ j :=
      mul_le_mul hmult_le_n hLn_le_C hLn_pos.le hn_pos_real.le
    _ = sublinearMultiplicityConst Δ j * (n : ℝ) := mul_comm _ _

/-- **Sublinear $j$-th eigenvalue multiplicity in connected bounded-degree graphs**: for every
positive integer `j` and degree bound `Δ`, every connected graph `G` on `n ≥ 3` vertices (`j ≤ n`)
with `G.maxDegree ≤ Δ` has $j$-th eigenvalue multiplicity at most
`sublinearMultiplicityConst Δ j * n / Real.log (Real.log n)`. -/
theorem Connected.eigenvalueMultiplicity_le_div_log_log {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {Δ j : ℕ}
    (hj_pos : 1 ≤ j) (hj_le : j ≤ Fintype.card V) (hn3 : 3 ≤ Fintype.card V)
    (hΔ : G.maxDegree ≤ Δ) :
    (G.eigenvalueMultiplicity (G.adjEigenvalues ⟨j - 1, by omega⟩) : ℝ) ≤
      sublinearMultiplicityConst Δ j * (Fintype.card V : ℝ) /
        Real.log (Real.log (Fintype.card V : ℝ)) := by
  classical
  set n : ℕ := Fintype.card V
  set lam : ℝ := G.adjEigenvalues ⟨j - 1, by omega⟩
  set B : ℕ := max (Δ + 1) 3
  have hB_ge3 : 3 ≤ B := le_max_right _ _
  have hΔ1_le_B : Δ + 1 ≤ B := le_max_left _ _
  have hlogB_gt1 : 1 < Real.log (B : ℝ) :=
    (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < (B : ℝ))).mpr
      (Real.exp_one_lt_three.trans_le (by exact_mod_cast hB_ge3))
  have hlogB_pos : 0 < Real.log (B : ℝ) := by linarith
  set Ln : ℝ := Real.log (Real.log (n : ℝ))
  obtain ⟨hLn_pos, hn_pos_real, _hlogn_gt1, hlogn_pos⟩ := pos_and_log_bounds_of_three_le hn3
  by_cases hLn_small : Ln < 36 * Real.log (B : ℝ)
  · rw [le_div_iff₀ hLn_pos]
    have hmult_le_n : (G.eigenvalueMultiplicity lam : ℝ) ≤ (n : ℝ) := by
      rw [G.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues]
      exact_mod_cast (Finset.card_le_univ _).trans (by simp [n])
    have hC_ge : 36 * Real.log (B : ℝ) ≤ sublinearMultiplicityConst Δ j := by
      unfold sublinearMultiplicityConst
      change 36 * Real.log (B : ℝ) ≤ 36 * Real.log (B : ℝ) + 2 * (j : ℝ) + 2
      have : (0 : ℝ) ≤ 2 * (j : ℝ) + 2 := by positivity
      linarith
    calc
      (G.eigenvalueMultiplicity lam : ℝ) * Ln ≤ (n : ℝ) * (36 * Real.log (B : ℝ)) :=
        mul_le_mul hmult_le_n hLn_small.le hLn_pos.le hn_pos_real.le
      _ ≤ (n : ℝ) * sublinearMultiplicityConst Δ j :=
        mul_le_mul_of_nonneg_left hC_ge hn_pos_real.le
      _ = sublinearMultiplicityConst Δ j * (n : ℝ) := mul_comm _ _
  · push Not at hLn_small
    by_cases hlam_pos : lam ≤ 0
    · exact nonpos_multiplicity_le_div_log_log hG hj_pos hj_le hn3 hΔ hlam_pos
    · push Not at hlam_pos
      set r₁ : ℕ := Nat.floor (Ln / (16 * Real.log (B : ℝ)))
      have hdiv_ge2 : ((2 : ℕ) : ℝ) ≤ Ln / (16 * Real.log (B : ℝ)) := by
        norm_num
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hr₁_ge2 : 2 ≤ r₁ := Nat.le_floor hdiv_ge2
      have hr₁_pos : 1 ≤ r₁ := by omega
      have hlt_r₁_succ : Ln / (16 * Real.log (B : ℝ)) < (r₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      set r₂ : ℕ := B ^ (2 * r₁) * Nat.ceil Ln * r₁
      set r : ℕ := r₁ + r₂
      obtain ⟨V₀, hV₀_net, hV₀_card⟩ := Connected.exists_isMetricNet_card_le hG hr₁_pos
      let U : Finset V :=
        @Finset.filter V (fun v ↦ lam < (ballSubgraph G r v).adjSpectralRadius)
          (Classical.decPred _) Finset.univ
      have hU_card_B : (#U : ℝ) ≤ (j : ℝ) * (B : ℝ) ^ (2 * (r + 1)) := by
        have hU_card_nat : #U ≤ (j - 1) * (Δ + 1) ^ (2 * r + 1) :=
          card_high_balls_le hΔ hj_pos hj_le r
        have hp : (Δ + 1) ^ (2 * r + 1) ≤ B ^ (2 * (r + 1)) :=
          (Nat.pow_le_pow_left hΔ1_le_B _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        exact_mod_cast hU_card_nat.trans (Nat.mul_le_mul (Nat.sub_le j 1) hp)
      have hB_pow_le : (B : ℝ) ^ (2 * (r + 1)) ≤ (n : ℝ) / Ln :=
        radius_pow_bound_le_div_log_log hn3 hB_ge3 hLn_small rfl rfl
      have hV₀_real : (#V₀ : ℝ) ≤ (16 * Real.log (B : ℝ) + 1) * (n : ℝ) / Ln := by
        have hr1_pos_r : (0 : ℝ) < (r₁ : ℝ) + 1 := by positivity
        have hnat_div : (#V₀ : ℝ) ≤ (n : ℝ) / ((r₁ : ℝ) + 1) + 1 := by
          have h1 : #V₀ * (r₁ + 1) ≤ n + r₁ :=
            (Nat.le_div_iff_mul_le (by omega : 0 < r₁ + 1)).mp hV₀_card
          have h2 : (#V₀ : ℝ) * ((r₁ : ℝ) + 1) ≤ (n : ℝ) + ((r₁ : ℝ) + 1) := by
            have hcast : ((#V₀ * (r₁ + 1) : ℕ) : ℝ) ≤ ((n + r₁ : ℕ) : ℝ) := by exact_mod_cast h1
            push_cast at hcast
            linarith only [hcast]
          rw [← le_div_iff₀ hr1_pos_r, add_div, div_self hr1_pos_r.ne'] at h2
          exact h2
        have hfrac : (n : ℝ) / ((r₁ : ℝ) + 1) ≤ 16 * Real.log (B : ℝ) * (n : ℝ) / Ln := by
          rw [div_le_div_iff₀ hr1_pos_r hLn_pos]
          have h1 : Ln < ((r₁ : ℝ) + 1) * (16 * Real.log (B : ℝ)) :=
            (div_lt_iff₀ (by positivity : (0 : ℝ) < 16 * Real.log (B : ℝ))).mp hlt_r₁_succ
          have hmul := mul_le_mul_of_nonneg_left h1.le hn_pos_real.le
          linarith only [hmul]
        have hone_le : (1 : ℝ) ≤ (n : ℝ) / Ln := by
          rw [le_div_iff₀ hLn_pos, one_mul]
          have h1 : Ln ≤ Real.log (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hlogn_pos]
          have h2 : Real.log (n : ℝ) ≤ (n : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos hn_pos_real]
          linarith only [h1, h2]
        calc
          (#V₀ : ℝ) ≤ 16 * Real.log (B : ℝ) * (n : ℝ) / Ln + (n : ℝ) / Ln := by
            linarith only [hnat_div, hfrac, hone_le]
          _ = (16 * Real.log (B : ℝ) + 1) * (n : ℝ) / Ln := by ring
      let S_keep : Finset V := univ \ (V₀ ∪ U)
      set W_H : Set V := (S_keep : Set V)
      let H : SimpleGraph W_H := G.induce W_H
      have hdisj_keep : Disjoint S_keep V₀ := by
        rw [Finset.disjoint_left]
        intro x hx hxV₀
        exact (mem_sdiff.mp hx).2 (mem_union_left U hxV₀)
      have hv_rad_keep : ∀ u ∈ S_keep, (ballSubgraph G (r₁ + r₂) u).adjSpectralRadius ≤ lam := by
        intro u hu
        have hu_not_U : u ∉ U := fun h ↦ (mem_sdiff.mp hu).2 (mem_union_right V₀ h)
        by_contra! hgt
        exact hu_not_U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      have hlam_le_B : lam ≤ (B : ℝ) := by
        have _ : Nonempty V := hG.nonempty
        calc
          lam ≤ G.adjEigenvalues ⟨0, Fintype.card_pos⟩ :=
            G.adjEigenvalues_antitone
              (show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) ≤ ⟨j - 1, by omega⟩
                from Nat.zero_le _)
          _ = G.adjSpectralRadius := G.adjSpectralRadius_eq_adjEigenvalues_zero.symm
          _ ≤ (G.maxDegree : ℝ) := G.adjSpectralRadius_le_maxDegree
          _ ≤ (Δ : ℝ) := by exact_mod_cast hΔ
          _ ≤ (B : ℝ) := by exact_mod_cast (by omega : Δ ≤ B)
      have hcard_WH : Fintype.card W_H ≤ n := by
        rw [show Fintype.card W_H = #S_keep from Fintype.card_coe S_keep]
        exact Finset.card_le_univ S_keep
      have hH_mult_le : (H.eigenvalueMultiplicity lam : ℝ) ≤ (n : ℝ) / Ln :=
        pruned_graph_multiplicity_le_div_log_log H hn3 (by omega) hcard_WH hlam_pos hlam_le_B
          (pruned_ball_spectralRadius_pow_le hV₀_net hdisj_keep hv_rad_keep)
      have hinter := eigenvalueMultiplicity_le_induce_add G S_keep lam
      have hsdiff_keep : #(univ \ S_keep) ≤ #V₀ + #U := by
        have heq : univ \ S_keep = V₀ ∪ U := by ext x; simp [S_keep]
        rw [heq]
        exact Finset.card_union_le V₀ U
      have hU_real : (#U : ℝ) ≤ (j : ℝ) * ((n : ℝ) / Ln) :=
        hU_card_B.trans (mul_le_mul_of_nonneg_left hB_pow_le (by positivity))
      have htotal_nat :
          (G.eigenvalueMultiplicity lam : ℝ) ≤
            (H.eigenvalueMultiplicity lam : ℝ) + (#V₀ : ℝ) + (#U : ℝ) := by
        have hinter' : G.eigenvalueMultiplicity lam ≤
            H.eigenvalueMultiplicity lam + #(univ \ S_keep) := hinter
        have h := hinter'.trans (Nat.add_le_add_left hsdiff_keep _)
        exact_mod_cast (by omega :
          G.eigenvalueMultiplicity lam ≤ H.eigenvalueMultiplicity lam + #V₀ + #U)
      calc
        (G.eigenvalueMultiplicity lam : ℝ) ≤
            (n : ℝ) / Ln + (16 * Real.log (B : ℝ) + 1) * (n : ℝ) / Ln +
              (j : ℝ) * ((n : ℝ) / Ln) := by
          linarith only [htotal_nat, hH_mult_le, hV₀_real, hU_real]
        _ = (16 * Real.log (B : ℝ) + (j : ℝ) + 2) * (n : ℝ) / Ln := by ring
        _ ≤ sublinearMultiplicityConst Δ j * (n : ℝ) / Ln := by
          refine div_le_div_of_nonneg_right ?_ hLn_pos.le
          refine mul_le_mul_of_nonneg_right ?_ hn_pos_real.le
          unfold sublinearMultiplicityConst
          change 16 * Real.log (B : ℝ) + (j : ℝ) + 2 ≤ 36 * Real.log (B : ℝ) + 2 * (j : ℝ) + 2
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by positivity
          linarith only [hlogB_pos, hj_nn]

end EigenvalueMultiplicityTheorem

/-! ### 2. Small-$n$ Boundary Counterexample and Sharpness Witnesses -/

section CounterexamplesAndSharpness

/-- Disjoint matching on `Fin (2 * m)` pairing `i` with `(i + m) mod (2 * m)` (`m ≥ 2`): a
1-regular disconnected graph on `2 * m` vertices. -/
@[expose] def halfShiftMatchingGraph (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj i j := i ≠ j ∧ (i.1 + m = j.1 ∨ j.1 + m = i.1)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

@[grind =]
theorem halfShiftMatchingGraph_adj {m : ℕ} (i j : Fin (2 * m)) :
    (halfShiftMatchingGraph m).Adj i j ↔ i ≠ j ∧ (i.1 + m = j.1 ∨ j.1 + m = i.1) :=
  Iff.rfl

/-- Decidable adjacency on `PaperLib.SimpleGraph.halfShiftMatchingGraph m`. -/
instance instDecidableRelHalfShiftMatchingGraph (m : ℕ) :
    DecidableRel (halfShiftMatchingGraph m).Adj :=
  fun _ _ ↦ by unfold halfShiftMatchingGraph; infer_instance

/-- **Disconnected bounded-degree linear multiplicity witness**: for every `m ≥ 2`,
`halfShiftMatchingGraph m` on `2 * m` vertices has maximum degree `≤ 1`, is disconnected, and has
eigenvalue `1` of multiplicity `m = (2 * m) / 2` (linear in the number of vertices). -/
theorem disconnected_matching_second_eigenvalue_multiplicity {m : ℕ} (hm : 2 ≤ m) :
    ¬ (halfShiftMatchingGraph m).Connected ∧
      (halfShiftMatchingGraph m).maxDegree ≤ 1 ∧
      (halfShiftMatchingGraph m).eigenvalueMultiplicity 1 = m := by
  refine ⟨?_, ?_, ?_⟩
  · intro hconn
    let v₀ : Fin (2 * m) := ⟨0, by omega⟩
    let v₁ : Fin (2 * m) := ⟨1, by omega⟩
    obtain ⟨p⟩ := hconn v₀ v₁
    have hinv : ∀ {a b : Fin (2 * m)} (_ : (halfShiftMatchingGraph m).Walk a b),
        a.1 % m = b.1 % m := by
      intro a b w
      induction w with
      | nil => rfl
      | @cons x y z hxy _ ih =>
          rw [← ih]
          rcases hxy.2 with h1 | h2
          · rw [← h1, Nat.add_mod_right]
          · rw [← h2, Nat.add_mod_right]
    have hmod := hinv p
    simp [v₀, v₁, Nat.mod_eq_of_lt hm] at hmod
  · refine (halfShiftMatchingGraph m).maxDegree_le_of_forall_degree_le 1 fun i ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    let mate_val : ℕ := if i.1 < m then i.1 + m else i.1 - m
    have hmate_lt : mate_val < 2 * m := by dsimp [mate_val]; split_ifs <;> omega
    let mate : Fin (2 * m) := ⟨mate_val, hmate_lt⟩
    have hsub : (halfShiftMatchingGraph m).neighborFinset i ⊆ {mate} := by
      intro j hj
      rw [mem_neighborFinset, halfShiftMatchingGraph_adj] at hj
      rw [mem_singleton]
      ext
      dsimp [mate, mate_val]
      split_ifs with hi <;> omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [← (halfShiftMatchingGraph m).finrank_eigenspace_eq_eigenvalueMultiplicity 1]
    let ψ : (Fin m → ℝ) ≃ₗ[ℝ] (halfShiftMatchingGraph m).eigenspace 1 :=
      { toFun := fun f ↦ ⟨fun i ↦ f ⟨i.1 % m, Nat.mod_lt _ (by omega)⟩, by
          rw [mem_eigenspace_iff_sum_neighborFinset]
          intro i
          let mate_val : ℕ := if i.1 < m then i.1 + m else i.1 - m
          have hmate_lt : mate_val < 2 * m := by dsimp [mate_val]; split_ifs <;> omega
          let mate : Fin (2 * m) := ⟨mate_val, hmate_lt⟩
          have hnb : (halfShiftMatchingGraph m).neighborFinset i = {mate} := by
            ext j
            simp only [mem_neighborFinset, halfShiftMatchingGraph_adj, mem_singleton]
            constructor
            · intro hj; ext; dsimp [mate, mate_val]; split_ifs <;> omega
            · rintro rfl
              refine ⟨?_, ?_⟩
              · intro heq
                have hv := congrArg Fin.val heq
                dsimp [mate, mate_val] at hv
                split_ifs at hv <;> omega
              · dsimp [mate, mate_val]; split_ifs <;> omega
          rw [hnb, Finset.sum_singleton, one_mul]
          have hmod_eq : mate.1 % m = i.1 % m := by
            dsimp [mate, mate_val]
            split_ifs with hi
            · exact Nat.add_mod_right i.1 m
            · have hge : m ≤ i.1 := by omega
              conv_rhs => rw [← Nat.sub_add_cancel hge]
              rw [Nat.add_mod_right]
          simp [hmod_eq]⟩
        map_add' := fun f g ↦ Subtype.ext (by ext i; simp)
        map_smul' := fun c f ↦ Subtype.ext (by ext i; simp)
        invFun := fun x k ↦ x.1 ⟨k.1, by omega⟩
        left_inv := fun f ↦ by
          ext k
          simp [Nat.mod_eq_of_lt k.2]
        right_inv := fun ⟨x, hx⟩ ↦ by
          apply Subtype.ext
          ext i
          simp only
          by_cases hi : i.1 < m
          · congr 1; ext; exact Nat.mod_eq_of_lt hi
          · rw [mem_eigenspace_iff_sum_neighborFinset] at hx
            let k₀ : Fin (2 * m) := ⟨i.1 - m, by omega⟩
            have hrow := hx k₀
            have hnb : (halfShiftMatchingGraph m).neighborFinset k₀ = {i} := by
              ext j
              simp only [mem_neighborFinset, halfShiftMatchingGraph_adj, mem_singleton]
              constructor
              · intro hj; ext; dsimp [k₀] at hj; omega
              · rintro rfl
                refine ⟨fun heq ↦ ?_, Or.inl (by dsimp [k₀]; omega)⟩
                have hv := congrArg Fin.val heq; dsimp [k₀] at hv; omega
            rw [hnb, Finset.sum_singleton, one_mul] at hrow
            have hk₀_mod : i.1 % m = i.1 - m := by
              have hge : m ≤ i.1 := by omega
              have hlt : i.1 - m < m := by omega
              conv_lhs => rw [← Nat.sub_add_cancel hge]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
            simpa [k₀, hk₀_mod] using hrow.symm }
    rw [← ψ.finrank_eq, Module.finrank_fin_fun]

/-- **Connected unbounded-degree linear multiplicity witness**: for every `n ≥ 2`,
`completeGraph (Fin n)` is connected and has eigenvalue `-1` of multiplicity `n - 1` (linear in
`n`). -/
theorem completeGraph_eigenvalue_neg_one_multiplicity {n : ℕ} (hn : 2 ≤ n) :
    (completeGraph (Fin n)).Connected ∧
      (completeGraph (Fin n)).eigenvalueMultiplicity (-1) = n - 1 := by
  refine ⟨?_, ?_⟩
  · have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact Reachable.refl u
    · exact Adj.reachable huv
  · rw [← (completeGraph (Fin n)).finrank_eigenspace_eq_eigenvalueMultiplicity (-1)]
    let sumMap : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ i : Fin n, x i
        map_add' := fun x y ↦ Finset.sum_add_distrib
        map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
    have hnb : ∀ i : Fin n, (completeGraph (Fin n)).neighborFinset i = univ.erase i := by
      intro i; ext j; simp
    have hker_eq : (completeGraph (Fin n)).eigenspace (-1) = LinearMap.ker sumMap := by
      ext x
      rw [mem_eigenspace_iff_sum_neighborFinset, LinearMap.mem_ker]
      simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk, neg_one_mul]
      constructor
      · intro hx
        have h0 := hx ⟨0, by omega⟩
        rw [hnb, Finset.sum_erase_eq_sub (mem_univ _)] at h0
        linarith
      · intro hsum i
        rw [hnb, Finset.sum_erase_eq_sub (mem_univ i), hsum]
        ring
    rw [hker_eq]
    have hrange_top : LinearMap.range sumMap = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨Pi.single ⟨0, by omega⟩ r, ?_⟩
      simp [sumMap]
    have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [hrange_top, finrank_top, Module.finrank_self ℝ, Module.finrank_fin_fun] at hrn
    omega

end CounterexamplesAndSharpness

end PaperLib.SimpleGraph
