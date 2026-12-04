module

public import PaperLib.NumberTheory.Equidistribution.Dispersion.Basic

import PaperLib.NumberTheory.Equidistribution.Dispersion.SimplexCover

/-!
# Quantitative Dyadic Box-Approximation Nets on the Cube and the Torus

One-dimensional interval nets at prescribed exponential coordinate scales $w = e^{-u}$, the
dimension-free shrinkage lower bound $(1 - 1 / d)^d \ge 1 / 4$ ($d \ge 2$), the AM--GM cube
product bound, and the Litvak--Livshyts quantitative $\delta$-approximation theorem for both
large axis-parallel cube boxes $\mathcal{B}_d(\varepsilon)$ and large periodic torus boxes
$\widetilde{\mathcal{B}}_d(\varepsilon)$ at target volume $\delta = \varepsilon^{1+\gamma} / 4$.

## Main results

* `quarter_le_one_sub_inv_pow`: the dimension-free shrinkage bound $(1 - 1 / d)^d \ge 1 / 4$ for
  every integer $d \ge 2$.
* `exists_finset_cubeInterval_net`, `exists_finset_torusInterval_net`: finite one-dimensional
  interval nets of exact shrunken measure $(1 - 1 / d) e^{-u}$ covering all cube intervals
  $[a, b) \subseteq [0, 1]$ (respectively periodic torus intervals $I(a, b)$) of measure at least
  $e^{-u}$, with cardinalities bounded by $(1 + d u) e^u$ on the cube and $2 d e^u$ on the torus.
* `prod_one_add_mul_exp_le`, `one_add_eq_log_exp_mul_exp`: the $d$-fold product inequality
  $\prod_{i=1}^d ((1 + d u_i) e^{u_i}) \le (1 + \sum_i u_i)^d e^{\sum_i u_i}$ and logarithmic
  rewriting $1 + U = \ln(e \cdot e^U)$.
* `exists_isDeltaApprox_card_le`, `exists_isTorusDeltaApprox_card_le`: quantitative
  $(\varepsilon^{1+\gamma} / 4)$-approximations for $\mathcal{B}_d(\varepsilon)$ of size at most
  $7 d \ln d \, (1 + 1 / \gamma)^d (\ln(e / \varepsilon^{1+\gamma}))^d / \varepsilon^{1+\gamma}$
  and for $\widetilde{\mathcal{B}}_d(\varepsilon)$ of size at most
  $7 d \ln d \, (1 + 1 / \gamma)^d (2 d)^d / \varepsilon^{1+\gamma}$.

## References

* J. Matoušek, *Geometric Discrepancy*, Algorithms and Combinatorics 18, Springer, Berlin, 1999.
* J. Dick and F. Pillichshammer, *Digital Nets and Sequences*, Cambridge University Press, 2010.
* C. Aistleitner, A. Hinrichs, and D. Rudolf, *On the size of the largest empty box amidst a point
  set*, Discrete Appl. Math. 230 (2017), 146–150.
* D. Rudolf, *An Upper Bound of the Minimal Dispersion via Delta Covers*, in Contemporary
  Computational Mathematics, Springer, Cham, 2018, pp. 1099–1108.
* A. E. Litvak and G. V. Livshyts, *New bounds on the minimal dispersion*, J. Complexity 72
  (2022), 101648.
-/

public section

open MeasureTheory NumberTheory Set
open scoped BigOperators ENNReal

namespace PaperLib.NumberTheory.Dispersion

/-! ### 1. Shrinkage Bound, 1D Interval Nets, and AM--GM Cube Product Bound -/

section OneDimNets

/-- Dimension-free coordinate shrinkage bound: for every integer $d \ge 2$,
$(1 - 1 / d)^d \ge 1 / 4$. -/
theorem quarter_le_one_sub_inv_pow {d : ℕ} (hd : 2 ≤ d) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (d : ℝ)) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hx2_m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    set x : ℝ := (m : ℝ)
    have hx2 : (2 : ℝ) ≤ x := hx2_m
    have hx_pos : 0 < x := by linarith
    have hx1_pos : 0 < x + 1 := by linarith
    have hsq_pos : 0 < x ^ 2 - 1 := by nlinarith
    have hstep_eq : 1 - 1 / (x + 1) = (1 - 1 / x) * (1 + 1 / (x ^ 2 - 1)) := by
      field_simp [hx_pos.ne', hx1_pos.ne', hsq_pos.ne']
      ring
    have hbern : 1 + x / (x ^ 2 - 1) ≤ (1 + 1 / (x ^ 2 - 1)) ^ m := by
      have ht : (-2 : ℝ) ≤ (x ^ 2 - 1)⁻¹ := by
        have hpos : 0 < (x ^ 2 - 1)⁻¹ := inv_pos.mpr hsq_pos
        linarith
      have hb : 1 + x * (x ^ 2 - 1)⁻¹ ≤ (1 + (x ^ 2 - 1)⁻¹) ^ m := one_add_mul_le_pow ht m
      rwa [← div_eq_mul_inv, ← one_div] at hb
    have hprod_ge_one : 1 ≤ (1 - 1 / (x + 1)) * (1 + x / (x ^ 2 - 1)) := by
      have hnum : (x + 1) * (x ^ 2 - 1) ≤ x * (x ^ 2 - 1 + x) := by nlinarith
      have hden_pos : 0 < (x + 1) * (x ^ 2 - 1) := mul_pos hx1_pos hsq_pos
      have hfactor :
          (1 - 1 / (x + 1)) * (1 + x / (x ^ 2 - 1)) =
            (x * (x ^ 2 - 1 + x)) / ((x + 1) * (x ^ 2 - 1)) := by
        field_simp [hx1_pos.ne', hsq_pos.ne']
        ring
      rw [hfactor, one_le_div hden_pos]
      exact hnum
    have h1_sub_nonneg : 0 ≤ 1 - 1 / (x + 1) := by
      have hle1 : 1 / (x + 1) ≤ 1 := (div_le_one hx1_pos).mpr (by linarith)
      linarith
    have hfac_ge_one : 1 ≤ (1 - 1 / (x + 1)) * (1 + 1 / (x ^ 2 - 1)) ^ m :=
      hprod_ge_one.trans (mul_le_mul_of_nonneg_left hbern h1_sub_nonneg)
    have hbase_nonneg : 0 ≤ (1 - 1 / x) ^ m := by
      refine pow_nonneg ?_ m
      have hle1 : 1 / x ≤ 1 := (div_le_one hx_pos).mpr (by linarith)
      linarith
    have hmono : (1 - 1 / x) ^ m ≤ (1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
      have hcast : ((m + 1 : ℕ) : ℝ) = x + 1 := by simp [x]
      rw [hcast, pow_succ]
      calc (1 - 1 / x) ^ m
          = (1 - 1 / x) ^ m * 1 := (mul_one _).symm
        _ ≤ (1 - 1 / x) ^ m * ((1 - 1 / (x + 1)) * (1 + 1 / (x ^ 2 - 1)) ^ m) :=
            mul_le_mul_of_nonneg_left hfac_ge_one hbase_nonneg
        _ = (1 - 1 / (x + 1)) ^ m * (1 - 1 / (x + 1)) := by
            have hpow : (1 - 1 / (x + 1)) ^ m =
                (1 - 1 / x) ^ m * (1 + 1 / (x ^ 2 - 1)) ^ m := by
              rw [hstep_eq, mul_pow]
            rw [hpow]
            ring
    exact ih.trans hmono

private lemma exists_finset_cubePair_net {d : ℕ} {u : ℝ} (hd : 2 ≤ d) (hu : 0 ≤ u) :
    ∃ P : Finset (ℝ × ℝ),
      (P.card : ℝ) ≤ (1 + (d : ℝ) * u) * Real.exp u ∧
      (∀ p ∈ P, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 ≤ p.2 ∧
        p.2 - p.1 = (1 - 1 / (d : ℝ)) * Real.exp (-u)) ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, Real.exp (-u) ≤ b - a →
        ∃ p ∈ P, Set.Ico p.1 p.2 ⊆ Set.Ico a b := by
  classical
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  set w : ℝ := Real.exp (-u)
  have hw_pos : 0 < w := Real.exp_pos (-u)
  have hw_le_one : w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set s : ℝ := w / (d : ℝ)
  have hs_pos : 0 < s := div_pos hw_pos hd_pos
  set L : ℝ := (1 - 1 / (d : ℝ)) * w
  have hL_eq : L = w - s := by
    simp only [L, s]
    field_simp [hd_pos.ne']
  have hL_pos : 0 < L := by
    have h1d : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by linarith)
    exact mul_pos (by linarith) hw_pos
  set K : ℕ := ⌊(1 - w) / s⌋₊
  let c : ℕ → ℝ := fun k ↦ 1 - w - (k : ℝ) * s
  let P : Finset (ℝ × ℝ) := (Finset.range (K + 1)).image fun k ↦ (c k, c k + L)
  refine ⟨P, ?_, ?_, ?_⟩
  · have hK_le : (K : ℝ) ≤ (1 - w) / s :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr hw_le_one) hs_pos.le)
    have h1_sub_w : 1 - w ≤ u := by
      have hexp := Real.add_one_le_exp (-u)
      linarith
    have hcard_nat : (P.card : ℝ) ≤ (K : ℝ) + 1 := by
      have hle : P.card ≤ K + 1 := Finset.card_image_le.trans (by simp)
      exact_mod_cast hle
    have hratio : (1 - w) / s + 1 = (w + (d : ℝ) * (1 - w)) * Real.exp u := by
      have hw_inv : w⁻¹ = Real.exp u := by simp [w, Real.exp_neg]
      calc (1 - w) / (w / (d : ℝ)) + 1
          = (w + (d : ℝ) * (1 - w)) * w⁻¹ := by
            field_simp [hw_pos.ne', hd_pos.ne']
            ring
        _ = (w + (d : ℝ) * (1 - w)) * Real.exp u := by rw [hw_inv]
    calc (P.card : ℝ)
        ≤ (K : ℝ) + 1 := hcard_nat
      _ ≤ (1 - w) / s + 1 := by linarith
      _ = (w + (d : ℝ) * (1 - w)) * Real.exp u := hratio
      _ ≤ (1 + (d : ℝ) * u) * Real.exp u :=
          mul_le_mul_of_nonneg_right
            (by nlinarith [hd_pos, h1_sub_w, hw_le_one]) (Real.exp_pos u).le
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk_mem, rfl⟩
    have hk_le_K : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    have hk_real : (k : ℝ) ≤ (1 - w) / s :=
      (Nat.cast_le.mpr hk_le_K).trans
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hw_le_one) hs_pos.le))
    have hks_le : (k : ℝ) * s ≤ 1 - w := (le_div_iff₀ hs_pos).mp hk_real
    have hks_nonneg : 0 ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs_pos.le
    have hck_nonneg : 0 ≤ c k := by dsimp [c]; linarith
    have hckL_le_one : c k + L ≤ 1 := by dsimp [c]; linarith [hL_eq, hs_pos]
    exact ⟨⟨hck_nonneg, by linarith [hL_pos]⟩, ⟨by linarith [hL_pos], hckL_le_one⟩,
      by linarith [hL_pos], by ring⟩
  · intro a ha b hb hlen
    have ha_le : a ≤ 1 - w := by linarith [hb.2]
    have hdiv_nonneg : 0 ≤ (1 - w - a) / s :=
      div_nonneg (by linarith) hs_pos.le
    have hdiv_le : (1 - w - a) / s ≤ (1 - w) / s :=
      div_le_div_of_nonneg_right (by linarith [ha.1]) hs_pos.le
    set k : ℕ := ⌊(1 - w - a) / s⌋₊
    have hk_le_K : k ≤ K := Nat.floor_mono hdiv_le
    have hk_mem : (c k, c k + L) ∈ P :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_K))
    have hks_le : (k : ℝ) * s ≤ 1 - w - a :=
      (le_div_iff₀ hs_pos).mp (Nat.floor_le hdiv_nonneg)
    have hlt_ks : 1 - w - a < ((k : ℝ) + 1) * s :=
      (div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one _)
    have ha_le_ck : a ≤ c k := by dsimp [c]; linarith
    have hckL_le_b : c k + L ≤ b := by dsimp [c]; nlinarith [hL_eq, hlt_ks, hlen]
    exact ⟨(c k, c k + L), hk_mem, Set.Ico_subset_Ico ha_le_ck hckL_le_b⟩

/-- One-dimensional cube interval net: for every integer $d \ge 2$ and real $u \ge 0$, there exists
a finite family $\mathcal{I}$ of half-open intervals $[c, c') \subseteq [0, 1]$ of exact Lebesgue
measure $(1 - 1 / d) e^{-u}$ and cardinality at most $(1 + d u) e^u$ such that every interval
$[a, b) \subseteq [0, 1]$ of length $b - a \ge e^{-u}$ contains some $J \in \mathcal{I}$. -/
theorem exists_finset_cubeInterval_net {d : ℕ} {u : ℝ} (hd : 2 ≤ d) (hu : 0 ≤ u) :
    ∃ ℐ : Finset (Set ℝ),
      (ℐ.card : ℝ) ≤ (1 + (d : ℝ) * u) * Real.exp u ∧
      (∀ J ∈ ℐ, (∃ c ∈ Set.Icc (0 : ℝ) 1, ∃ c' ∈ Set.Icc (0 : ℝ) 1, c ≤ c' ∧ J = Set.Ico c c') ∧
        volume.real J = (1 - 1 / (d : ℝ)) * Real.exp (-u)) ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, Real.exp (-u) ≤ b - a →
        ∃ J ∈ ℐ, J ⊆ Set.Ico a b := by
  classical
  obtain ⟨P, hcard, hmem, hcov⟩ := exists_finset_cubePair_net hd hu
  refine ⟨P.image fun p ↦ Set.Ico p.1 p.2, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans hcard
  · intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨p, hp, rfl⟩
    rcases hmem p hp with ⟨hp1, hp2, hle, hlen⟩
    refine ⟨⟨p.1, hp1, p.2, hp2, hle, rfl⟩, ?_⟩
    rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hle), hlen]
  · intro a ha b hb hlen
    rcases hcov a ha b hb hlen with ⟨p, hp, hsub⟩
    exact ⟨Set.Ico p.1 p.2, Finset.mem_image_of_mem _ hp, hsub⟩

private lemma ceil_grid_step_bounds {M : ℕ} {a : ℝ} (hM : 1 ≤ M) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 1 - 1 / (M : ℝ)) :
    ⌈(M : ℝ) * a⌉₊ < M ∧
      a ≤ (⌈(M : ℝ) * a⌉₊ : ℝ) / (M : ℝ) ∧
      (⌈(M : ℝ) * a⌉₊ : ℝ) / (M : ℝ) < a + 1 / (M : ℝ) := by
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set k : ℕ := ⌈(M : ℝ) * a⌉₊
  have hMa_le : (M : ℝ) * a ≤ ((M - 1 : ℕ) : ℝ) := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simp [Nat.cast_sub hM]
    have h1 : (M : ℝ) * (1 - 1 / (M : ℝ)) = (M : ℝ) - 1 := by field_simp [hM_pos.ne']
    rw [hcast, ← h1]
    exact mul_le_mul_of_nonneg_left ha₁ hM_pos.le
  have hk_lt_M : k < M := by
    have hk_le : k ≤ M - 1 := Nat.ceil_le.mpr hMa_le
    omega
  have ha_le_tk : a ≤ (k : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    linarith [Nat.le_ceil ((M : ℝ) * a)]
  have htk_lt_as : (k : ℝ) / (M : ℝ) < a + 1 / (M : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (mul_nonneg hM_pos.le ha₀)
    have hdiv : (k : ℝ) / (M : ℝ) < ((M : ℝ) * a + 1) / (M : ℝ) :=
      div_lt_div_of_pos_right hlt hM_pos
    have hsplit : ((M : ℝ) * a + 1) / (M : ℝ) = a + 1 / (M : ℝ) := by field_simp [hM_pos.ne']
    exact hsplit ▸ hdiv
  exact ⟨hk_lt_M, ha_le_tk, htk_lt_as⟩

private lemma exists_finset_torusPair_net {d : ℕ} {u : ℝ} (hd : 2 ≤ d) (hu : 0 ≤ u) :
    ∃ P : Finset (ℝ × ℝ),
      (P.card : ℝ) ≤ 2 * (d : ℝ) * Real.exp u ∧
      (∀ p ∈ P, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        volume.real (torusInterval p.1 p.2) = (1 - 1 / (d : ℝ)) * Real.exp (-u)) ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-u) ≤ volume.real (torusInterval a b) →
          ∃ p ∈ P, torusInterval p.1 p.2 ⊆ torusInterval a b := by
  classical
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  set w : ℝ := Real.exp (-u)
  have hw_pos : 0 < w := Real.exp_pos (-u)
  have hw_le_one : w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set L : ℝ := (1 - 1 / (d : ℝ)) * w
  have h1d_pos : 0 < 1 / (d : ℝ) := div_pos zero_lt_one hd_pos
  have h1d_lt_one : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by linarith)
  have hL_pos : 0 < L := mul_pos (by linarith) hw_pos
  have hL_lt_one : L < 1 := by nlinarith [hw_le_one, h1d_pos]
  have hde_ge_two : 2 ≤ (d : ℝ) * Real.exp u := by
    nlinarith [Real.one_le_exp hu, hd_real]
  set M : ℕ := ⌈(d : ℝ) * Real.exp u⌉₊
  have hde_le_M : (d : ℝ) * Real.exp u ≤ (M : ℝ) := Nat.le_ceil _
  have hM_ge_two : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := hde_ge_two.trans hde_le_M
    exact_mod_cast this
  have hM_pos_nat : 0 < M := by omega
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast hM_pos_nat
  have hM_le_two_de : (M : ℝ) ≤ 2 * (d : ℝ) * Real.exp u := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (d : ℝ) * Real.exp u)
    linarith
  set s : ℝ := 1 / (M : ℝ)
  have hs_pos : 0 < s := div_pos zero_lt_one hM_pos
  have hs_le_wd : s ≤ w / (d : ℝ) := by
    rw [div_le_div_iff₀ hM_pos hd_pos, one_mul]
    have hexp_mul : Real.exp u * w = 1 := by simp [w, ← Real.exp_add]
    calc (d : ℝ) = ((d : ℝ) * Real.exp u) * w := by rw [mul_assoc, hexp_mul, mul_one]
      _ ≤ (M : ℝ) * w := mul_le_mul_of_nonneg_right hde_le_M hw_pos.le
      _ = w * (M : ℝ) := mul_comm _ _
  have hs_lt_w : s < w := by
    have hwd_lt : w / (d : ℝ) < w := (div_lt_self hw_pos (by linarith))
    exact hs_le_wd.trans_lt hwd_lt
  have hsL_le_w : s + L ≤ w := by
    have hL_sub : L = w - w / (d : ℝ) := by
      simp only [L]
      field_simp [hd_pos.ne']
    linarith
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) / (M : ℝ)
  let pairOf : ℕ → ℝ × ℝ := fun k ↦
    if t k + L ≤ 1 then (t k, t k + L) else (t k, t k + L - 1)
  let P : Finset (ℝ × ℝ) := (Finset.range M).image pairOf
  refine ⟨P, ?_, ?_, ?_⟩
  · have hcard_nat : (P.card : ℝ) ≤ (M : ℝ) := by
      have hle : P.card ≤ M := Finset.card_image_le.trans (by simp)
      exact_mod_cast hle
    exact hcard_nat.trans hM_le_two_de
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk_mem, rfl⟩
    have hk_lt_M : k < M := Finset.mem_range.mp hk_mem
    have htk_nonneg : 0 ≤ t k := div_nonneg (Nat.cast_nonneg k) hM_pos.le
    have htk_lt_one : t k < 1 := (div_lt_one hM_pos).mpr (by exact_mod_cast hk_lt_M)
    have htk_mem : t k ∈ Set.Icc (0 : ℝ) 1 := ⟨htk_nonneg, htk_lt_one.le⟩
    dsimp only [pairOf]
    split_ifs with hfit
    · have h2_mem : t k + L ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hfit⟩
      have hlt : t k < t k + L := lt_add_of_pos_right (t k) hL_pos
      refine ⟨htk_mem, h2_mem, ?_⟩
      rw [volume_real_torusInterval htk_mem h2_mem]
      simp [hlt]
    · push Not at hfit
      have h2_lt_tk : t k + L - 1 < t k := by linarith
      have h2_mem : t k + L - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨htk_mem, h2_mem, ?_⟩
      rw [volume_real_torusInterval htk_mem h2_mem]
      simp only [h2_lt_tk.not_gt, h2_lt_tk, ↓reduceIte]
      ring
  · intro a ha b hb hvol
    rw [volume_real_torusInterval ha hb] at hvol
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte] at hvol
      have ha_lt : a < 1 - s := by linarith [hb.2, hs_lt_w]
      obtain ⟨hk_lt_M, ha_le_tk, htk_lt_as⟩ :=
        ceil_grid_step_bounds (by omega : 1 ≤ M) ha.1 ha_lt.le
      set k : ℕ := ⌈(M : ℝ) * a⌉₊
      have htkL_le_b : t k + L ≤ b := by dsimp [t, s] at *; linarith [hsL_le_w, hvol]
      have hfit : t k + L ≤ 1 := htkL_le_b.trans hb.2
      refine ⟨pairOf k, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk_lt_M), ?_⟩
      simp only [pairOf, hfit, ↓reduceIte]
      rw [torusInterval_of_lt (lt_add_of_pos_right (t k) hL_pos), torusInterval_of_lt hab]
      exact Set.Ioo_subset_Ioo ha_le_tk htkL_le_b
    · have hba : b < a := by
        by_contra hle
        have heq : a = b := le_antisymm (not_lt.mp hle) (not_lt.mp hab)
        subst heq
        simp at hvol
        linarith
      simp only [hab, hba, ↓reduceIte] at hvol
      by_cases ha_near_one : 1 - s < a
      · have hL_lt_b : L < b := by linarith [hsL_le_w, hvol]
        refine ⟨pairOf 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hM_pos_nat), ?_⟩
        have ht0 : t 0 = 0 := by simp [t]
        have hfit0 : L ≤ 1 := hL_lt_one.le
        simp only [pairOf, ht0, zero_add, hfit0, ↓reduceIte]
        rw [torusInterval_of_lt hL_pos, torusInterval_of_gt hba]
        intro z hz
        exact ⟨⟨hz.1.le, (hz.2.trans hL_lt_b).le.trans hb.2⟩,
          fun hzb ↦ (hz.2.trans hL_lt_b).not_ge hzb.1⟩
      · push Not at ha_near_one
        obtain ⟨hk_lt_M, ha_le_tk, htk_lt_as⟩ :=
          ceil_grid_step_bounds (by omega : 1 ≤ M) ha.1 ha_near_one
        set k : ℕ := ⌈(M : ℝ) * a⌉₊
        refine ⟨pairOf k, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk_lt_M), ?_⟩
        dsimp only [pairOf]
        split_ifs with hfit
        · rw [torusInterval_of_lt (lt_add_of_pos_right (t k) hL_pos), torusInterval_of_gt hba]
          intro z hz
          exact ⟨⟨(ha.1.trans ha_le_tk).trans hz.1.le, hz.2.le.trans hfit⟩,
            fun hza ↦ (ha_le_tk.trans_lt hz.1).not_ge hza.2⟩
        · push Not at hfit
          have h2_lt_tk : t k + L - 1 < t k := by linarith
          have h2_le_b : t k + L - 1 ≤ b := by dsimp [t, s] at *; linarith [hsL_le_w, hvol]
          rw [torusInterval_of_gt h2_lt_tk, torusInterval_of_gt hba]
          exact Set.sdiff_subset_sdiff_right (Set.Icc_subset_Icc h2_le_b ha_le_tk)

/-- One-dimensional periodic torus interval net: for every integer $d \ge 2$ and real $u \ge 0$,
there exists a finite family $\widetilde{\mathcal{I}}$ of periodic torus intervals $I(c, c')$
($c, c' \in [0, 1]$) of exact Lebesgue measure $(1 - 1 / d) e^{-u}$ and cardinality at most
$2 d e^u$ such that every periodic torus interval $I(a, b)$ ($a, b \in [0, 1]$) of measure at
least $e^{-u}$ contains some $J \in \widetilde{\mathcal{I}}$. -/
theorem exists_finset_torusInterval_net {d : ℕ} {u : ℝ} (hd : 2 ≤ d) (hu : 0 ≤ u) :
    ∃ ℐ : Finset (Set ℝ),
      (ℐ.card : ℝ) ≤ 2 * (d : ℝ) * Real.exp u ∧
      (∀ J ∈ ℐ, (∃ c ∈ Set.Icc (0 : ℝ) 1, ∃ c' ∈ Set.Icc (0 : ℝ) 1, J = torusInterval c c') ∧
        volume.real J = (1 - 1 / (d : ℝ)) * Real.exp (-u)) ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-u) ≤ volume.real (torusInterval a b) →
          ∃ J ∈ ℐ, J ⊆ torusInterval a b := by
  classical
  obtain ⟨P, hcard, hmem, hcov⟩ := exists_finset_torusPair_net hd hu
  refine ⟨P.image fun p ↦ torusInterval p.1 p.2, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans hcard
  · intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨p, hp, rfl⟩
    rcases hmem p hp with ⟨hp1, hp2, hvol⟩
    exact ⟨⟨p.1, hp1, p.2, hp2, rfl⟩, hvol⟩
  · intro a ha b hb hvol
    rcases hcov a ha b hb hvol with ⟨p, hp, hsub⟩
    exact ⟨torusInterval p.1 p.2, Finset.mem_image_of_mem _ hp, hsub⟩

/-- AM--GM product bound for cube interval-net cardinalities: for any nonnegative coordinate scales
$u_1, \dots, u_d \ge 0$, $\prod_{i=1}^d ((1 + d u_i) e^{u_i}) \le (1 + \sum_i u_i)^d
e^{\sum_i u_i}$. -/
theorem prod_one_add_mul_exp_le {d : ℕ} {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (∏ i : Fin d, ((1 + (d : ℝ) * u i) * Real.exp (u i))) ≤
      (1 + ∑ i : Fin d, u i) ^ d * Real.exp (∑ i : Fin d, u i) := by
  set U : ℝ := ∑ i : Fin d, u i
  have hU_nonneg : 0 ≤ U := Finset.sum_nonneg fun i _ ↦ hu i
  have h1U_pos : 0 < 1 + U := by linarith
  have hratio_le :
      (∏ i : Fin d, ((1 + (d : ℝ) * u i) / (1 + U))) ≤
        ∏ i : Fin d, Real.exp (((d : ℝ) * u i - U) / (1 + U)) := by
    gcongr with i
    · exact fun i _ ↦
        div_nonneg (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg d) (hu i))) h1U_pos.le
    · have hsplit :
          (1 + (d : ℝ) * u i) / (1 + U) = ((d : ℝ) * u i - U) / (1 + U) + 1 := by
        field_simp [h1U_pos.ne']
        ring
      rw [hsplit]
      exact Real.add_one_le_exp _
  have hsum_zero : (∑ i : Fin d, ((d : ℝ) * u i - U) / (1 + U)) = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp [U]
  have hprod_le_pow : (∏ i : Fin d, (1 + (d : ℝ) * u i)) ≤ (1 + U) ^ d := by
    have hdiv : (∏ i : Fin d, (1 + (d : ℝ) * u i)) / (1 + U) ^ d ≤ 1 := by
      calc (∏ i : Fin d, (1 + (d : ℝ) * u i)) / (1 + U) ^ d
          = ∏ i : Fin d, ((1 + (d : ℝ) * u i) / (1 + U)) := by
            rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin d, Real.exp (((d : ℝ) * u i - U) / (1 + U)) := hratio_le
        _ = Real.exp (∑ i : Fin d, ((d : ℝ) * u i - U) / (1 + U)) := (Real.exp_sum _ _).symm
        _ = 1 := by rw [hsum_zero, Real.exp_zero]
    exact (div_le_one (pow_pos h1U_pos d)).mp hdiv
  calc (∏ i : Fin d, ((1 + (d : ℝ) * u i) * Real.exp (u i)))
      = (∏ i : Fin d, (1 + (d : ℝ) * u i)) * ∏ i : Fin d, Real.exp (u i) :=
        Finset.prod_mul_distrib
    _ = (∏ i : Fin d, (1 + (d : ℝ) * u i)) * Real.exp U := by rw [← Real.exp_sum]
    _ ≤ (1 + U) ^ d * Real.exp U :=
        mul_le_mul_of_nonneg_right hprod_le_pow (Real.exp_pos U).le

/-- Logarithmic identity $1 + U = \ln(e \cdot e^U)$ rewriting the linear factor $1 + U$ in
exponential form. -/
theorem one_add_eq_log_exp_mul_exp (U : ℝ) :
    1 + U = Real.log (Real.exp 1 * Real.exp U) := by
  rw [← Real.exp_add, Real.log_exp]

end OneDimNets

/-! ### 2. Quantitative Dyadic Box-Approximation Theorem -/

section BoxNet

private lemma exists_dominating_scale_of_prod_eq {d : ℕ} {ε : ℝ} {V : Finset (Fin d → ℝ)}
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hV_dom : ∀ x ∈ scaledSimplex d 1, ∃ v ∈ V, ∀ i : Fin d, x i ≤ v i)
    {ℓ : Fin d → ℝ} (hℓ₀ : ∀ i, 0 < ℓ i) (hℓ₁ : ∀ i, ℓ i ≤ 1)
    (hprod : ∏ i : Fin d, ℓ i = ε) :
    ∃ v ∈ V, ∀ i : Fin d, Real.exp (-(v i * Real.log (1 / ε))) ≤ ℓ i := by
  set Λ : ℝ := Real.log (1 / ε)
  have hΛ_pos : 0 < Λ := Real.log_pos (one_lt_one_div hε₀ hε₁)
  let x : Fin d → ℝ := fun i ↦ Real.log (1 / ℓ i) / Λ
  have hx_mem : x ∈ scaledSimplex d 1 := by
    rw [mem_scaledSimplex_iff]
    refine ⟨fun i ↦ div_nonneg (Real.log_nonneg (one_le_one_div (hℓ₀ i) (hℓ₁ i))) hΛ_pos.le, ?_⟩
    have hlog_sum : (∑ i : Fin d, Real.log (1 / ℓ i)) = Λ := by
      rw [← Real.log_prod (fun i _ ↦ one_div_ne_zero (hℓ₀ i).ne')]
      simp only [Finset.prod_div_distrib, Finset.prod_const_one, hprod, Λ]
    rw [← Finset.sum_div, hlog_sum, div_self hΛ_pos.ne']
  rcases hV_dom x hx_mem with ⟨v, hv_mem, hvx⟩
  refine ⟨v, hv_mem, fun i ↦ ?_⟩
  have hlog_le : Real.log (1 / ℓ i) ≤ v i * Λ := (div_le_iff₀ hΛ_pos).mp (hvx i)
  have hneg_le : -(v i * Λ) ≤ Real.log (ℓ i) := by
    have hinv : Real.log (1 / ℓ i) = -Real.log (ℓ i) := by rw [one_div, Real.log_inv]
    linarith
  calc Real.exp (-(v i * Λ))
      ≤ Real.exp (Real.log (ℓ i)) := Real.exp_le_exp.mpr hneg_le
    _ = ℓ i := Real.exp_log (hℓ₀ i)

private lemma simplex_scale_identities {d : ℕ} {ε γ : ℝ} (hε₀ : 0 < ε) {v : Fin d → ℝ}
    (hv : v ∈ scaledSimplex d (1 + γ)) :
    let Λ := Real.log (1 / ε)
    (∑ i : Fin d, v i * Λ) = (1 + γ) * Λ ∧
      Real.exp ((1 + γ) * Λ) = 1 / ε ^ (1 + γ) ∧
      (∏ i : Fin d, Real.exp (-(v i * Λ))) = ε ^ (1 + γ) := by
  rcases mem_scaledSimplex_iff.mp hv with ⟨_, hv_sum⟩
  set Λ : ℝ := Real.log (1 / ε)
  have hΛ_eq : Λ = -Real.log ε := by simp [Λ]
  have hsum : (∑ i : Fin d, v i * Λ) = (1 + γ) * Λ := by
    rw [← Finset.sum_mul, hv_sum]
  have hexp_pos : Real.exp ((1 + γ) * Λ) = 1 / ε ^ (1 + γ) := by
    rw [hΛ_eq, Real.rpow_def_of_pos hε₀ (1 + γ)]
    have hneg : (1 + γ) * -Real.log ε = -(Real.log ε * (1 + γ)) := by ring
    rw [hneg, Real.exp_neg, one_div]
  have hprod_neg : (∏ i : Fin d, Real.exp (-(v i * Λ))) = ε ^ (1 + γ) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, hsum, hΛ_eq, Real.rpow_def_of_pos hε₀ (1 + γ)]
    congr 1
    ring
  exact ⟨hsum, hexp_pos, hprod_neg⟩

private lemma card_biUnion_piFinset_image_le {α β γ : Type*} [DecidableEq γ]
    (V : Finset α) {d : ℕ} (P : V → Fin d → Finset β)
    (boxOf : (Fin d → β) → γ) {C : ℝ}
    (hper_v : ∀ v ∈ V.attach, (∏ i : Fin d, ((P v i).card : ℝ)) ≤ C) :
    (((V.attach.biUnion fun v ↦ (Fintype.piFinset (P v)).image boxOf).card : ℕ) : ℝ) ≤
      (V.card : ℝ) * C := by
  have hcard_nat :
      (V.attach.biUnion fun v ↦ (Fintype.piFinset (P v)).image boxOf).card ≤
        ∑ v ∈ V.attach, ∏ i : Fin d, (P v i).card := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ ↦ ?_)
    exact Finset.card_image_le.trans (by rw [Fintype.card_piFinset])
  have hcast :
      (((V.attach.biUnion fun v ↦ (Fintype.piFinset (P v)).image boxOf).card : ℕ) : ℝ) ≤
        ∑ v ∈ V.attach, ∏ i : Fin d, ((P v i).card : ℝ) := by
    exact_mod_cast hcard_nat
  calc (((V.attach.biUnion fun v ↦ (Fintype.piFinset (P v)).image boxOf).card : ℕ) : ℝ)
      ≤ ∑ v ∈ V.attach, ∏ i : Fin d, ((P v i).card : ℝ) := hcast
    _ ≤ ∑ _v ∈ V.attach, C := Finset.sum_le_sum hper_v
    _ = (V.card : ℝ) * C := by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]

/-- Quantitative dyadic box-approximation theorem on the unit cube: for every integer $d \ge 2$,
$\varepsilon \in (0, 1)$, and $\gamma > 0$, there exists a finite
$(\varepsilon^{1+\gamma} / 4)$-approximation $\mathcal{N}$ for $\mathcal{B}_d(\varepsilon)$ whose
members all have Lebesgue volume at least $\varepsilon^{1+\gamma} / 4$ and whose cardinality
satisfies $|\mathcal{N}| \le 7 d \ln d \, (1 + 1 / \gamma)^d
(\ln(e / \varepsilon^{1+\gamma}))^d / \varepsilon^{1+\gamma}$. -/
theorem exists_isDeltaApprox_card_le {d : ℕ} {ε γ : ℝ} (hd : 2 ≤ d) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hγ : 0 < γ) :
    ∃ 𝒩 : Finset (Set (Fin d → ℝ)),
      IsDeltaApprox d ε (ε ^ (1 + γ) / 4) 𝒩 ∧
      (∀ A ∈ 𝒩, ε ^ (1 + γ) / 4 ≤ volume.real A) ∧
      (𝒩.card : ℝ) ≤ 7 * (d : ℝ) * Real.log (d : ℝ) *
        ((1 + 1 / γ) ^ d * (Real.log (Real.exp 1 / ε ^ (1 + γ))) ^ d / ε ^ (1 + γ)) := by
  classical
  obtain ⟨V, hV_sub, hV_card, hV_dom⟩ := exists_finset_scaledSimplex_dominating hd hγ
  set Λ : ℝ := Real.log (1 / ε)
  have hΛ_pos : 0 < Λ := Real.log_pos (one_lt_one_div hε₀ hε₁)
  have hu_nonneg : ∀ v : V, ∀ i : Fin d, 0 ≤ v.1 i * Λ := fun v i ↦
    mul_nonneg ((mem_scaledSimplex_iff.mp (hV_sub v.2)).1 i) hΛ_pos.le
  let P : ∀ v : V, Fin d → Finset (ℝ × ℝ) := fun v i ↦
    (exists_finset_cubePair_net hd (hu_nonneg v i)).choose
  have hP : ∀ (v : V) (i : Fin d),
      ((P v i).card : ℝ) ≤ (1 + (d : ℝ) * (v.1 i * Λ)) * Real.exp (v.1 i * Λ) ∧
      (∀ p ∈ P v i, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 ≤ p.2 ∧
        p.2 - p.1 = (1 - 1 / (d : ℝ)) * Real.exp (-(v.1 i * Λ))) ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, Real.exp (-(v.1 i * Λ)) ≤ b - a →
        ∃ p ∈ P v i, Set.Ico p.1 p.2 ⊆ Set.Ico a b :=
    fun v i ↦ (exists_finset_cubePair_net hd (hu_nonneg v i)).choose_spec
  let boxOf : (Fin d → ℝ × ℝ) → Set (Fin d → ℝ) := fun f ↦
    Discrepancy.axisBox (fun i ↦ (f i).1) (fun i ↦ (f i).2)
  let 𝒩 : Finset (Set (Fin d → ℝ)) :=
    V.attach.biUnion fun v ↦ (Fintype.piFinset (P v)).image boxOf
  have hε_rpow_pos : 0 < ε ^ (1 + γ) := Real.rpow_pos_of_pos hε₀ (1 + γ)
  have hmem_props : ∀ A ∈ 𝒩,
      A ∈ BracketingCover.unanchoredBoxes d ∧ ε ^ (1 + γ) / 4 ≤ volume.real A := by
    intro A hA
    rcases Finset.mem_biUnion.mp hA with ⟨v, _, hf_img⟩
    rcases Finset.mem_image.mp hf_img with ⟨f, hf_pi, rfl⟩
    have hfi : ∀ i : Fin d, f i ∈ P v i := Fintype.mem_piFinset.mp hf_pi
    have hc_mem : (fun i ↦ (f i).1) ∈ BracketingCover.closedUnitCube d :=
      BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦ ((hP v i).2.1 (f i) (hfi i)).1
    have hc'_mem : (fun i ↦ (f i).2) ∈ BracketingCover.closedUnitCube d :=
      BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦ ((hP v i).2.1 (f i) (hfi i)).2.1
    have hle : ∀ i : Fin d, (f i).1 ≤ (f i).2 := fun i ↦ ((hP v i).2.1 (f i) (hfi i)).2.2.1
    have hlen : ∀ i : Fin d, (f i).2 - (f i).1 = (1 - 1 / (d : ℝ)) * Real.exp (-(v.1 i * Λ)) :=
      fun i ↦ ((hP v i).2.1 (f i) (hfi i)).2.2.2
    obtain ⟨_, _, hprod_neg⟩ := simplex_scale_identities hε₀ (hV_sub v.2)
    refine ⟨BracketingCover.mem_unanchoredBoxes_iff.mpr ⟨_, hc_mem, _, hc'_mem, rfl⟩, ?_⟩
    have hvol : volume.real (boxOf f) = (1 - 1 / (d : ℝ)) ^ d * ε ^ (1 + γ) := by
      dsimp only [boxOf]
      rw [Discrepancy.volume_real_axisBox hle]
      simp_rw [hlen]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hprod_neg]
    rw [hvol]
    have hq := quarter_le_one_sub_inv_pow hd
    calc ε ^ (1 + γ) / 4
        = (1 / 4 : ℝ) * ε ^ (1 + γ) := by ring
      _ ≤ (1 - 1 / (d : ℝ)) ^ d * ε ^ (1 + γ) :=
          mul_le_mul_of_nonneg_right hq hε_rpow_pos.le
  refine ⟨𝒩, isDeltaApprox_iff.mpr ⟨fun A hA ↦ (hmem_props A hA).1, ?_⟩,
    fun A hA ↦ (hmem_props A hA).2, ?_⟩
  · intro B hB
    obtain ⟨B', hB'_mem, hB'_sub, hB'_vol⟩ :=
      exists_subset_mem_unanchoredBoxes_volume_eq (by omega : 1 ≤ d) hε₀.le hB
    rcases BracketingCover.mem_unanchoredBoxes_iff.mp hB'_mem with ⟨a, ha, b, hb, rfl⟩
    have hab : ∀ i : Fin d, a i < b i := by
      intro i
      by_contra hge
      push Not at hge
      have hemp : Discrepancy.axisBox a b = ∅ :=
        BracketingCover.axisBox_eq_empty_iff.mpr ⟨i, hge⟩
      rw [hemp, measureReal_empty] at hB'_vol
      linarith
    let ℓ : Fin d → ℝ := fun i ↦ b i - a i
    have hℓ₀ : ∀ i : Fin d, 0 < ℓ i := fun i ↦ sub_pos.mpr (hab i)
    have hℓ₁ : ∀ i : Fin d, ℓ i ≤ 1 := fun i ↦ by
      have ha_i := BracketingCover.mem_closedUnitCube_iff.mp ha i
      have hb_i := BracketingCover.mem_closedUnitCube_iff.mp hb i
      dsimp [ℓ]; linarith
    have hprod_ℓ : (∏ i : Fin d, ℓ i) = ε := by
      rw [← Discrepancy.volume_real_axisBox (fun i ↦ (hab i).le), hB'_vol]
    obtain ⟨v₀, hv₀_mem, hv₀_le⟩ :=
      exists_dominating_scale_of_prod_eq hε₀ hε₁ hV_dom hℓ₀ hℓ₁ hprod_ℓ
    let v : V := ⟨v₀, hv₀_mem⟩
    have hcov_i : ∀ i : Fin d, ∃ p ∈ P v i, Set.Ico p.1 p.2 ⊆ Set.Ico (a i) (b i) := fun i ↦
      (hP v i).2.2 (a i) (BracketingCover.mem_closedUnitCube_iff.mp ha i)
        (b i) (BracketingCover.mem_closedUnitCube_iff.mp hb i) (hv₀_le i)
    let f : Fin d → ℝ × ℝ := fun i ↦ (hcov_i i).choose
    have hf_mem : f ∈ Fintype.piFinset (P v) :=
      Fintype.mem_piFinset.mpr fun i ↦ (hcov_i i).choose_spec.1
    have hf_sub : boxOf f ⊆ Discrepancy.axisBox a b := fun z hz ↦
      Discrepancy.mem_axisBox.mpr fun i ↦
        (hcov_i i).choose_spec.2 (Discrepancy.mem_axisBox.mp hz i)
    have hB₀_mem : boxOf f ∈ 𝒩 :=
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_attach V v, Finset.mem_image_of_mem boxOf hf_mem⟩
    exact ⟨boxOf f, hB₀_mem, hf_sub.trans hB'_sub, (hmem_props (boxOf f) hB₀_mem).2⟩
  · set C : ℝ := (Real.log (Real.exp 1 / ε ^ (1 + γ))) ^ d / ε ^ (1 + γ)
    have hlog_nonneg : 0 ≤ Real.log (Real.exp 1 / ε ^ (1 + γ)) := by
      have h1_le : 1 ≤ Real.exp 1 / ε ^ (1 + γ) := by
        have hε_le_one : ε ^ (1 + γ) ≤ 1 := Real.rpow_le_one hε₀.le hε₁.le (by positivity)
        have he_ge_one : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        exact (one_le_div hε_rpow_pos).mpr (hε_le_one.trans he_ge_one)
      exact Real.log_nonneg h1_le
    have hC_nonneg : 0 ≤ C := div_nonneg (pow_nonneg hlog_nonneg d) hε_rpow_pos.le
    have hper_v : ∀ v ∈ V.attach, (∏ i : Fin d, ((P v i).card : ℝ)) ≤ C := by
      intro v _
      obtain ⟨hsum_u, hexp_U, _⟩ := simplex_scale_identities hε₀ (hV_sub v.2)
      have h1U_eq : 1 + (1 + γ) * Λ = Real.log (Real.exp 1 / ε ^ (1 + γ)) := by
        rw [one_add_eq_log_exp_mul_exp ((1 + γ) * Λ), hexp_U, mul_one_div]
      calc (∏ i : Fin d, ((P v i).card : ℝ))
          ≤ ∏ i : Fin d, ((1 + (d : ℝ) * (v.1 i * Λ)) * Real.exp (v.1 i * Λ)) := by
            gcongr with i
            exact (hP v i).1
        _ ≤ (1 + ∑ i : Fin d, v.1 i * Λ) ^ d * Real.exp (∑ i : Fin d, v.1 i * Λ) :=
            prod_one_add_mul_exp_le (hu_nonneg v)
        _ = C := by
            rw [hsum_u, h1U_eq, hexp_U]
            dsimp [C]
            ring
    calc (𝒩.card : ℝ)
        ≤ (V.card : ℝ) * C := card_biUnion_piFinset_image_le V P boxOf hper_v
      _ ≤ (7 * (d : ℝ) * Real.log (d : ℝ) * (1 + 1 / γ) ^ d) * C :=
          mul_le_mul_of_nonneg_right hV_card hC_nonneg
      _ = 7 * (d : ℝ) * Real.log (d : ℝ) *
            ((1 + 1 / γ) ^ d * (Real.log (Real.exp 1 / ε ^ (1 + γ))) ^ d / ε ^ (1 + γ)) := by
          dsimp [C]
          ring

/-- Quantitative dyadic box-approximation theorem on the periodic torus: for every integer
$d \ge 2$, $\varepsilon \in (0, 1)$, and $\gamma > 0$, there exists a finite
$(\varepsilon^{1+\gamma} / 4)$-approximation $\widetilde{\mathcal{N}}$ for
$\widetilde{\mathcal{B}}_d(\varepsilon)$ whose members all have Lebesgue volume at least
$\varepsilon^{1+\gamma} / 4$ and whose cardinality satisfies $|\widetilde{\mathcal{N}}| \le
7 d \ln d \, (1 + 1 / \gamma)^d (2 d)^d / \varepsilon^{1+\gamma}$. -/
theorem exists_isTorusDeltaApprox_card_le {d : ℕ} {ε γ : ℝ} (hd : 2 ≤ d) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hγ : 0 < γ) :
    ∃ 𝒩 : Finset (Set (Fin d → ℝ)),
      IsTorusDeltaApprox d ε (ε ^ (1 + γ) / 4) 𝒩 ∧
      (∀ A ∈ 𝒩, ε ^ (1 + γ) / 4 ≤ volume.real A) ∧
      (𝒩.card : ℝ) ≤ 7 * (d : ℝ) * Real.log (d : ℝ) *
        ((1 + 1 / γ) ^ d * (2 * (d : ℝ)) ^ d / ε ^ (1 + γ)) := by
  classical
  obtain ⟨V, hV_sub, hV_card, hV_dom⟩ := exists_finset_scaledSimplex_dominating hd hγ
  set Λ : ℝ := Real.log (1 / ε)
  have hΛ_pos : 0 < Λ := Real.log_pos (one_lt_one_div hε₀ hε₁)
  have hu_nonneg : ∀ v : V, ∀ i : Fin d, 0 ≤ v.1 i * Λ := fun v i ↦
    mul_nonneg ((mem_scaledSimplex_iff.mp (hV_sub v.2)).1 i) hΛ_pos.le
  let P : ∀ v : V, Fin d → Finset (ℝ × ℝ) := fun v i ↦
    (exists_finset_torusPair_net hd (hu_nonneg v i)).choose
  have hP : ∀ (v : V) (i : Fin d),
      ((P v i).card : ℝ) ≤ 2 * (d : ℝ) * Real.exp (v.1 i * Λ) ∧
      (∀ p ∈ P v i, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        volume.real (torusInterval p.1 p.2) = (1 - 1 / (d : ℝ)) * Real.exp (-(v.1 i * Λ))) ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-(v.1 i * Λ)) ≤ volume.real (torusInterval a b) →
          ∃ p ∈ P v i, torusInterval p.1 p.2 ⊆ torusInterval a b :=
    fun v i ↦ (exists_finset_torusPair_net hd (hu_nonneg v i)).choose_spec
  let boxOf : (Fin d → ℝ × ℝ) → Set (Fin d → ℝ) := fun f ↦
    torusBox (fun i ↦ (f i).1) (fun i ↦ (f i).2)
  let 𝒩 : Finset (Set (Fin d → ℝ)) :=
    V.attach.biUnion fun v ↦ (Fintype.piFinset (P v)).image boxOf
  have hε_rpow_pos : 0 < ε ^ (1 + γ) := Real.rpow_pos_of_pos hε₀ (1 + γ)
  have hvol_torusBox_prod : ∀ a b : Fin d → ℝ,
      volume.real (torusBox a b) = ∏ i : Fin d, volume.real (torusInterval (a i) (b i)) := by
    intro a b
    rw [measureReal_def, torusBox_def, volume_pi_pi, ENNReal.toReal_prod]
    rfl
  have hmem_props : ∀ A ∈ 𝒩,
      A ∈ torusBoxes d ∧ ε ^ (1 + γ) / 4 ≤ volume.real A := by
    intro A hA
    rcases Finset.mem_biUnion.mp hA with ⟨v, _, hf_img⟩
    rcases Finset.mem_image.mp hf_img with ⟨f, hf_pi, rfl⟩
    have hfi : ∀ i : Fin d, f i ∈ P v i := Fintype.mem_piFinset.mp hf_pi
    have hc_mem : (fun i ↦ (f i).1) ∈ BracketingCover.closedUnitCube d :=
      BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦ ((hP v i).2.1 (f i) (hfi i)).1
    have hc'_mem : (fun i ↦ (f i).2) ∈ BracketingCover.closedUnitCube d :=
      BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦ ((hP v i).2.1 (f i) (hfi i)).2.1
    have hlen : ∀ i : Fin d,
        volume.real (torusInterval (f i).1 (f i).2) =
          (1 - 1 / (d : ℝ)) * Real.exp (-(v.1 i * Λ)) :=
      fun i ↦ ((hP v i).2.1 (f i) (hfi i)).2.2
    obtain ⟨_, _, hprod_neg⟩ := simplex_scale_identities hε₀ (hV_sub v.2)
    refine ⟨mem_torusBoxes_iff.mpr ⟨_, hc_mem, _, hc'_mem, rfl⟩, ?_⟩
    have hvol : volume.real (boxOf f) = (1 - 1 / (d : ℝ)) ^ d * ε ^ (1 + γ) := by
      dsimp only [boxOf]
      rw [hvol_torusBox_prod]
      simp_rw [hlen]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hprod_neg]
    rw [hvol]
    have hq := quarter_le_one_sub_inv_pow hd
    calc ε ^ (1 + γ) / 4
        = (1 / 4 : ℝ) * ε ^ (1 + γ) := by ring
      _ ≤ (1 - 1 / (d : ℝ)) ^ d * ε ^ (1 + γ) :=
          mul_le_mul_of_nonneg_right hq hε_rpow_pos.le
  refine ⟨𝒩, isTorusDeltaApprox_iff.mpr ⟨fun A hA ↦ (hmem_props A hA).1, ?_⟩,
    fun A hA ↦ (hmem_props A hA).2, ?_⟩
  · intro B hB
    obtain ⟨B', hB'_mem, hB'_sub, hB'_vol⟩ :=
      exists_subset_mem_torusBoxes_volume_eq (by omega : 1 ≤ d) hε₀.le hB
    rcases mem_torusBoxes_iff.mp hB'_mem with ⟨a, ha, b, hb, rfl⟩
    let ℓ : Fin d → ℝ := fun i ↦ volume.real (torusInterval (a i) (b i))
    have hprod_ℓ : (∏ i : Fin d, ℓ i) = ε := by
      rw [← hvol_torusBox_prod a b, hB'_vol]
    have hℓ₀ : ∀ i : Fin d, 0 < ℓ i := by
      intro i
      by_contra hle
      push Not at hle
      have hzero : ℓ i = 0 := le_antisymm hle (volume_real_torusInterval_nonneg (a i) (b i))
      have hpz : (∏ j : Fin d, ℓ j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      linarith
    have hℓ₁ : ∀ i : Fin d, ℓ i ≤ 1 := fun i ↦
      volume_real_torusInterval_le_one
        (BracketingCover.mem_closedUnitCube_iff.mp ha i)
        (BracketingCover.mem_closedUnitCube_iff.mp hb i)
    obtain ⟨v₀, hv₀_mem, hv₀_le⟩ :=
      exists_dominating_scale_of_prod_eq hε₀ hε₁ hV_dom hℓ₀ hℓ₁ hprod_ℓ
    let v : V := ⟨v₀, hv₀_mem⟩
    have hcov_i : ∀ i : Fin d,
        ∃ p ∈ P v i, torusInterval p.1 p.2 ⊆ torusInterval (a i) (b i) := fun i ↦
      (hP v i).2.2 (a i) (BracketingCover.mem_closedUnitCube_iff.mp ha i)
        (b i) (BracketingCover.mem_closedUnitCube_iff.mp hb i) (hv₀_le i)
    let f : Fin d → ℝ × ℝ := fun i ↦ (hcov_i i).choose
    have hf_mem : f ∈ Fintype.piFinset (P v) :=
      Fintype.mem_piFinset.mpr fun i ↦ (hcov_i i).choose_spec.1
    have hf_sub : boxOf f ⊆ torusBox a b := fun z hz ↦
      mem_torusBox_iff.mpr fun i ↦
        (hcov_i i).choose_spec.2 (mem_torusBox_iff.mp hz i)
    have hB₀_mem : boxOf f ∈ 𝒩 :=
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_attach V v, Finset.mem_image_of_mem boxOf hf_mem⟩
    exact ⟨boxOf f, hB₀_mem, hf_sub.trans hB'_sub, (hmem_props (boxOf f) hB₀_mem).2⟩
  · set C : ℝ := (2 * (d : ℝ)) ^ d / ε ^ (1 + γ)
    have hC_nonneg : 0 ≤ C := by positivity
    have hper_v : ∀ v ∈ V.attach, (∏ i : Fin d, ((P v i).card : ℝ)) ≤ C := by
      intro v _
      obtain ⟨hsum_u, hexp_U, _⟩ := simplex_scale_identities hε₀ (hV_sub v.2)
      calc (∏ i : Fin d, ((P v i).card : ℝ))
          ≤ ∏ i : Fin d, (2 * (d : ℝ) * Real.exp (v.1 i * Λ)) := by
            gcongr with i
            exact (hP v i).1
        _ = (2 * (d : ℝ)) ^ d * Real.exp (∑ i : Fin d, v.1 i * Λ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
        _ = C := by
            rw [hsum_u, hexp_U]
            dsimp [C]
            ring
    calc (𝒩.card : ℝ)
        ≤ (V.card : ℝ) * C := card_biUnion_piFinset_image_le V P boxOf hper_v
      _ ≤ (7 * (d : ℝ) * Real.log (d : ℝ) * (1 + 1 / γ) ^ d) * C :=
          mul_le_mul_of_nonneg_right hV_card hC_nonneg
      _ = 7 * (d : ℝ) * Real.log (d : ℝ) *
            ((1 + 1 / γ) ^ d * (2 * (d : ℝ)) ^ d / ε ^ (1 + γ)) := by
          dsimp [C]
          ring

end BoxNet

end PaperLib.NumberTheory.Dispersion
