/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianIntegration

/-!
# Trudinger–Wang Master Caccioppoli and Higher-Moment Estimates

Building on the divergence-structure integration-by-parts identities of `KHessianIntegration`,
this module establishes the Trudinger–Wang Caccioppoli and higher-moment estimates for smooth
$k$-admissible functions $u < 0$:

1. Step A (`master_caccioppoli_stepA`), the universal level-$s$ upper bound
   (`level_s_upper_bound`), and pointwise Young interpolation (`young_interp_twJ`).
2. The master Caccioppoli estimate (`master_caccioppoli_estimate`): for every $1 \le k \le N$,
   $\delta < k$, smooth $k$-admissible $u < 0$ on $U$, and cutoff $\eta \in C_c^1(U)$,
   $$
     \sum_{j=0}^k \int_{\mathrm{tsupport}\,\eta} \eta^{2k} (-u)^{\delta - k - j} |\nabla u|^{2j}
       S_{k - j}(D^2 u)
     \le C(N, k, \delta)\, L^{2k} \int_{\mathrm{tsupport}\,\eta} (-u)^\delta.
   $$
3. The higher-moment estimate (`higher_moment_estimate_ge_one`): when $-u \ge 1$ on $U$,
   for every $\varepsilon_0 > 0$ and $0 \le s < k$ with $\sigma_s = \varepsilon_0 / (2k)^s$,
   $$
     \int_{\mathrm{tsupport}\,\eta} \eta^{2s} (-u)^{k - s + \sigma_s} S_s(D^2 u)
     \le C(N, k, s, \varepsilon_0, L) \int_{\mathrm{tsupport}\,\eta} (-u)^{k + \varepsilon_0}.
   $$

## Main declarations

* `TauCeti.PDE.master_caccioppoli_stepA`, `TauCeti.PDE.level_s_upper_bound`,
  `TauCeti.PDE.young_interp_twJ`.
* `TauCeti.PDE.master_caccioppoli_estimate`, `TauCeti.PDE.higher_moment_estimate_ge_one`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped Matrix

namespace TauCeti.PDE

section Caccioppoli

variable {N : ℕ}

/-! ### Step A, Universal Level-$s$ Upper Bound, and Pointwise Young Interpolation -/

/-- Bundled smoothness, admissibility, negativity, and cutoff hypotheses for Caccioppoli bounds. -/
private def CaccOk (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin N)))
    (u η : EuclideanSpace ℝ (Fin N) → ℝ) (L : ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 3 u U ∧ (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x)) ∧
    (∀ x ∈ U, u x < 0) ∧ ContDiff ℝ 1 η ∧ (∀ x, 0 ≤ η x) ∧ HasCompactSupport η ∧
    tsupport η ⊆ U ∧ 0 ≤ L ∧ (∀ x, gradSq η x ≤ L ^ 2)

/-- **Master Caccioppoli Step A**: for $1 \le k \le N$ and $\delta < k$,
$$
  \sum_{j=0}^k J_{k, j}(\delta) \le C(N, k, \delta)\, L^2 \sum_{j=0}^{k-1} J_{k-1, j}(\delta).
$$ -/
public theorem master_caccioppoli_stepA {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {δ : ℝ} (hδk : δ < (k : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
        ∀ {u η : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u U →
          (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x)) →
          (∀ x ∈ U, u x < 0) →
          ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
          HasCompactSupport η → tsupport η ⊆ U →
          ∀ {L : ℝ}, 0 ≤ L → (∀ x, gradSq η x ≤ L ^ 2) →
            ∑ j ∈ Finset.range (k + 1), twJ η u k j δ ≤
              C * L ^ 2 * ∑ j ∈ Finset.range k, twJ η u (k - 1) j δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : ∀ m : ℕ, m < k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U u η L}, CaccOk (N := N) k U u η L →
        (∑ i ∈ Finset.range (m + 1), twJ η u k i δ) + twB η u k (m + 1) δ ≤
          C * L ^ 2 * ∑ i ∈ Finset.range (m + 1), twJ η u (k - 1) i δ := by
    intro m
    induction m with
    | zero =>
      intro _
      set c₀ : ℝ := min (k : ℝ) (((k : ℝ) - δ) / 2)
      have hc₀_pos : 0 < c₀ := lt_min hk_pos (by linarith)
      set ε₀ : ℝ := ((k : ℝ) - δ) / (2 * (k : ℝ))
      have hε₀_pos : 0 < ε₀ := div_pos (by linarith) (by positivity)
      refine ⟨(2 * (k : ℝ) * (N : ℝ) / (2 * ε₀)) / c₀, by positivity, ?_⟩
      rintro U u η L ⟨hU, hu, hu_adm, hu_neg, hη, hη_nn, hη_supp, hη_sub, _, hgrad⟩
      have hibp := one_ibp_elemSymmMatrix hk1 hU hu hu_neg hη hη_supp hη_sub δ
      have hcr := abs_twCross_le hk1 le_rfl hkN hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub
        hgrad hε₀_pos δ
      have hJ_nn := twJ_nonneg (k := k) (r := k) (j := 0) (by omega) hu_adm hu_neg hη_nn hη_sub δ
      have hB_nn := twB_nonneg (k := k) (r := k) (j := 1) (by omega) hkN hu_adm hu_neg hη_nn
        hη_sub δ
      have hcr_le : -2 * (k : ℝ) * twCross η u k 0 δ ≤ 2 * (k : ℝ) * |twCross η u k 0 δ| := by
        have := neg_le_abs (twCross η u k 0 δ)
        nlinarith
      have h2kε : 2 * (k : ℝ) * (ε₀ / 2) = ((k : ℝ) - δ) / 2 := by
        dsimp only [ε₀]; field_simp [hk_pos.ne']
      have hineq : (k : ℝ) * twJ η u k 0 δ + (((k : ℝ) - δ) / 2) * twB η u k 1 δ ≤
          (2 * (k : ℝ) * (N : ℝ) / (2 * ε₀)) * L ^ 2 * twJ η u (k - 1) 0 δ := by
        have hmul := mul_le_mul_of_nonneg_left hcr (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
        have hring : 2 * (k : ℝ) * ((N : ℝ) * L ^ 2 / (2 * ε₀) * twJ η u (k - 1) 0 δ) =
            (2 * (k : ℝ) * (N : ℝ) / (2 * ε₀)) * L ^ 2 * twJ η u (k - 1) 0 δ := by ring
        rw [mul_add, ← mul_assoc, h2kε, hring] at hmul
        linarith
      have hc0_le : c₀ * (twJ η u k 0 δ + twB η u k 1 δ) ≤
          (k : ℝ) * twJ η u k 0 δ + (((k : ℝ) - δ) / 2) * twB η u k 1 δ := by
        have h1 : c₀ * twJ η u k 0 δ ≤ (k : ℝ) * twJ η u k 0 δ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hJ_nn
        have h2 : c₀ * twB η u k 1 δ ≤ (((k : ℝ) - δ) / 2) * twB η u k 1 δ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hB_nn
        linarith
      have hdiv := (le_div_iff₀' hc₀_pos).mpr (hc0_le.trans hineq)
      rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one, Finset.sum_range_one]
      linarith [show (2 * (k : ℝ) * (N : ℝ) / (2 * ε₀)) * L ^ 2 * twJ η u (k - 1) 0 δ / c₀ =
        (2 * (k : ℝ) * (N : ℝ) / (2 * ε₀) / c₀) * L ^ 2 * twJ η u (k - 1) 0 δ by ring]
    | succ m ih =>
      intro hms
      obtain ⟨C_prev, hC_prev_nn, hprev⟩ := ih (by omega)
      set j : ℕ := m + 1
      have hj1 : 1 ≤ j := Nat.succ_pos m
      have hjk : j < k := hms
      have hgap : 0 < (k : ℝ) + (j : ℝ) - δ := by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
      set c_j : ℝ := min ((k + j : ℕ) : ℝ) (((k : ℝ) + (j : ℝ) - δ) / 2)
      have hcj_pos : 0 < c_j := lt_min (Nat.cast_pos.mpr (by omega)) (by linarith)
      set ε_j : ℝ := ((k : ℝ) + (j : ℝ) - δ) / (2 * (k : ℝ))
      have hεj_pos : 0 < ε_j := div_pos hgap (by positivity)
      set A_j : ℝ := (2 * (j : ℝ)) / c_j
      set B_j : ℝ := (2 * (k : ℝ) * (N : ℝ) / (2 * ε_j)) / c_j
      have hAj_nn : 0 ≤ A_j := by positivity
      have hBj_nn : 0 ≤ B_j := by positivity
      refine ⟨(1 + A_j) * C_prev + B_j, by positivity, ?_⟩
      rintro U u η L hok
      have ⟨hU, hu, hu_adm, hu_neg, hη, hη_nn, hη_supp, hη_sub, _, hgrad⟩ := hok
      have hmag := tw_magic_identity hj1 hjk hU hu hu_neg hη hη_supp hη_sub δ
      have hcr := abs_twCross_le hjk le_rfl hkN hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub
        hgrad hεj_pos δ
      have hJ_nn := twJ_nonneg (k := k) (r := k) (j := j) (by omega) hu_adm hu_neg hη_nn hη_sub δ
      have hB1_nn := twB_nonneg (k := k) (r := k) (j := j + 1) (by omega) hkN hu_adm hu_neg hη_nn
        hη_sub δ
      have hcr_le : -2 * (k : ℝ) * twCross η u k j δ ≤ 2 * (k : ℝ) * |twCross η u k j δ| := by
        have := neg_le_abs (twCross η u k j δ)
        nlinarith
      have h2kε : 2 * (k : ℝ) * (ε_j / 2) = ((k : ℝ) + (j : ℝ) - δ) / 2 := by
        dsimp only [ε_j]; field_simp [hk_pos.ne']
      have hineq : ((k + j : ℕ) : ℝ) * twJ η u k j δ +
          (((k : ℝ) + (j : ℝ) - δ) / 2) * twB η u k (j + 1) δ ≤
          2 * (j : ℝ) * twB η u k j δ +
          (2 * (k : ℝ) * (N : ℝ) / (2 * ε_j)) * L ^ 2 * twJ η u (k - 1) j δ := by
        have hmul := mul_le_mul_of_nonneg_left hcr (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
        have hring : 2 * (k : ℝ) * ((N : ℝ) * L ^ 2 / (2 * ε_j) * twJ η u (k - 1) j δ) =
            (2 * (k : ℝ) * (N : ℝ) / (2 * ε_j)) * L ^ 2 * twJ η u (k - 1) j δ := by ring
        rw [mul_add, ← mul_assoc, h2kε, hring] at hmul
        linarith
      have hcj_le : c_j * (twJ η u k j δ + twB η u k (j + 1) δ) ≤
          ((k + j : ℕ) : ℝ) * twJ η u k j δ +
          (((k : ℝ) + (j : ℝ) - δ) / 2) * twB η u k (j + 1) δ := by
        have h1 := mul_le_mul_of_nonneg_right
          (show c_j ≤ ((k + j : ℕ) : ℝ) from min_le_left _ _) hJ_nn
        have h2 := mul_le_mul_of_nonneg_right
          (show c_j ≤ (((k : ℝ) + (j : ℝ) - δ) / 2) from min_le_right _ _) hB1_nn
        linarith
      have hcur : twJ η u k j δ + twB η u k (j + 1) δ ≤
          A_j * twB η u k j δ + B_j * L ^ 2 * twJ η u (k - 1) j δ := by
        have hdiv := (le_div_iff₀' hcj_pos).mpr (hcj_le.trans hineq)
        have hring : (2 * (j : ℝ) * twB η u k j δ +
            (2 * (k : ℝ) * (N : ℝ) / (2 * ε_j)) * L ^ 2 * twJ η u (k - 1) j δ) / c_j =
            A_j * twB η u k j δ + B_j * L ^ 2 * twJ η u (k - 1) j δ := by
          dsimp only [A_j, B_j]; ring
        linarith
      have hpr := hprev hok
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range j, twJ η u k i δ :=
        Finset.sum_nonneg fun i _ ↦ twJ_nonneg (k := k) (r := k) (j := i) (by omega) hu_adm hu_neg
          hη_nn hη_sub δ
      have hBprev_le : twB η u k j δ ≤
          C_prev * L ^ 2 * ∑ i ∈ Finset.range j, twJ η u (k - 1) i δ := by
        have : j = m + 1 := rfl
        linarith
      have hJkm1_nn : 0 ≤ twJ η u (k - 1) j δ :=
        twJ_nonneg (k := k) (r := k - 1) (j := j) (by omega) hu_adm hu_neg hη_nn hη_sub δ
      have hsum_km1_nn : 0 ≤ ∑ i ∈ Finset.range j, twJ η u (k - 1) i δ :=
        Finset.sum_nonneg fun i _ ↦ twJ_nonneg (k := k) (r := k - 1) (j := i) (by omega) hu_adm
          hu_neg hη_nn hη_sub δ
      have hB_nn0 := twB_nonneg (k := k) (r := k) (j := j) (by omega) hkN hu_adm hu_neg hη_nn
        hη_sub δ
      have h1 : (∑ i ∈ Finset.range j, twJ η u k i δ) + (twJ η u k j δ + twB η u k (j + 1) δ) ≤
          (1 + A_j) * C_prev * L ^ 2 * (∑ i ∈ Finset.range j, twJ η u (k - 1) i δ) +
          B_j * L ^ 2 * twJ η u (k - 1) j δ := by
        have hAjB := mul_le_mul_of_nonneg_left hBprev_le hAj_nn
        have hS1 : ∑ i ∈ Finset.range j, twJ η u k i δ ≤
            C_prev * L ^ 2 * ∑ i ∈ Finset.range j, twJ η u (k - 1) i δ := by
          have : j = m + 1 := rfl; linarith
        linarith
      have h2 : (1 + A_j) * C_prev * L ^ 2 * (∑ i ∈ Finset.range j, twJ η u (k - 1) i δ) +
          B_j * L ^ 2 * twJ η u (k - 1) j δ ≤
          ((1 + A_j) * C_prev + B_j) * L ^ 2 *
            ((∑ i ∈ Finset.range j, twJ η u (k - 1) i δ) + twJ η u (k - 1) j δ) := by
        have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
        have he1 : 0 ≤ (1 + A_j) * C_prev * L ^ 2 * twJ η u (k - 1) j δ := by positivity
        have he2 : 0 ≤ B_j * L ^ 2 * ∑ i ∈ Finset.range j, twJ η u (k - 1) i δ := by positivity
        linarith
      have hr1 : ∑ i ∈ Finset.range (j + 1), twJ η u k i δ =
          (∑ i ∈ Finset.range j, twJ η u k i δ) + twJ η u k j δ := Finset.sum_range_succ _ j
      have hr2 : ∑ i ∈ Finset.range (j + 1), twJ η u (k - 1) i δ =
          (∑ i ∈ Finset.range j, twJ η u (k - 1) i δ) + twJ η u (k - 1) j δ :=
        Finset.sum_range_succ _ j
      change (∑ i ∈ Finset.range (j + 1), twJ η u k i δ) + twB η u k (j + 1) δ ≤
        ((1 + A_j) * C_prev + B_j) * L ^ 2 * ∑ i ∈ Finset.range (j + 1), twJ η u (k - 1) i δ
      rw [hr1, hr2]
      linarith
  obtain ⟨C, hC_nn, hbound⟩ := hstep (k - 1) (by omega)
  refine ⟨C, hC_nn, fun {U} hU {u η} hu hu_adm hu_neg hη hη_nn hη_supp hη_sub {L} hL hgrad ↦ ?_⟩
  have h := hbound ⟨hU, hu, hu_adm, hu_neg, hη, hη_nn, hη_supp, hη_sub, hL, hgrad⟩
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  rw [hk_eq] at h
  rw [Finset.sum_range_succ, ← twB_diag_eq_twJ hk1 η u δ]
  exact h

/-- **Universal Level-$s$ Upper Bound** (holds for ANY real exponent $\tilde{\delta}$):
for $1 \le s < k \le N$,
$$
  J_{s, 0}(\tilde{\delta}) \le C(N, s, \tilde{\delta}) \Bigl(
    \sum_{j=1}^s J_{s, j}(\tilde{\delta}) + L^2 \sum_{j=0}^{s-1} J_{s-1, j}(\tilde{\delta})
  \Bigr).
$$ -/
public theorem level_s_upper_bound {k s : ℕ} (hs1 : 1 ≤ s) (hsk : s < k) (hkN : k ≤ N) (δ' : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
        ∀ {u η : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u U →
          (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x)) →
          (∀ x ∈ U, u x < 0) →
          ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
          HasCompactSupport η → tsupport η ⊆ U →
          ∀ {L : ℝ}, 0 ≤ L → (∀ x, gradSq η x ≤ L ^ 2) →
            twJ η u s 0 δ' ≤
              C * ((∑ j ∈ Finset.Icc 1 s, twJ η u s j δ') +
                L ^ 2 * ∑ j ∈ Finset.range s, twJ η u (s - 1) j δ') := by
  have hB_bound : ∀ t : ℕ, t ≤ s - 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U u η L}, CaccOk (N := N) k U u η L →
        twB η u s (s - t) δ' ≤
          C * ((∑ j ∈ Finset.Icc 1 s, twJ η u s j δ') +
            L ^ 2 * ∑ j ∈ Finset.range s, twJ η u (s - 1) j δ') := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨1, zero_le_one, ?_⟩
      rintro U u η L ⟨_, _, hu_adm, hu_neg, _, hη_nn, _, hη_sub, _, _⟩
      rw [Nat.sub_zero, twB_diag_eq_twJ hs1, one_mul]
      have hmem : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩
      have h1 : twJ η u s s δ' ≤ ∑ j ∈ Finset.Icc 1 s, twJ η u s j δ' :=
        Finset.single_le_sum (fun j _ ↦ twJ_nonneg (k := k) (r := s) (j := j) (by omega) hu_adm
          hu_neg hη_nn hη_sub δ') hmem
      have h2 : 0 ≤ L ^ 2 * ∑ j ∈ Finset.range s, twJ η u (s - 1) j δ' :=
        mul_nonneg (sq_nonneg L) (Finset.sum_nonneg fun j _ ↦
          twJ_nonneg (k := k) (r := s - 1) (j := j) (by omega) hu_adm hu_neg hη_nn hη_sub δ')
      linarith
    | succ t ih =>
      intro ht
      obtain ⟨C_next, hC_next_nn, hnext⟩ := ih (by omega)
      set j : ℕ := s - (t + 1)
      have hj1 : 1 ≤ j := by omega
      have hjs : j < s := by omega
      have hj_succ : j + 1 = s - t := by omega
      have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by
        have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      set c₁ : ℝ := ((s + j : ℕ) : ℝ) / (2 * (j : ℝ))
      set c₂ : ℝ := (|(s : ℝ) + (j : ℝ) - δ'| + (s : ℝ)) / (2 * (j : ℝ))
      set c₃ : ℝ := ((s : ℝ) * (N : ℝ)) / (2 * (j : ℝ))
      refine ⟨c₁ + c₂ * C_next + c₃, by positivity, ?_⟩
      rintro U u η L hok
      have ⟨hU, hu, hu_adm, hu_neg, hη, hη_nn, hη_supp, hη_sub, _, hgrad⟩ := hok
      have hmag := tw_magic_identity hj1 hjs hU hu hu_neg hη hη_supp hη_sub δ'
      have hcr := abs_twCross_le hjs hsk.le hkN hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub
        hgrad one_pos δ'
      have hB1_nn := twB_nonneg (k := k) (r := s) (j := j + 1) (by omega) hkN hu_adm hu_neg hη_nn
        hη_sub δ'
      have hcr_le : 2 * (s : ℝ) * twCross η u s j δ' ≤ 2 * (s : ℝ) * |twCross η u s j δ'| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have h2jB : 2 * (j : ℝ) * twB η u s j δ' ≤
          ((s + j : ℕ) : ℝ) * twJ η u s j δ' +
          (|(s : ℝ) + (j : ℝ) - δ'| + (s : ℝ)) * twB η u s (j + 1) δ' +
          ((s : ℝ) * (N : ℝ)) * (L ^ 2 * twJ η u (s - 1) j δ') := by
        have hmul := mul_le_mul_of_nonneg_left hcr (show (0 : ℝ) ≤ 2 * (s : ℝ) by positivity)
        have hcoef : ((s : ℝ) + (j : ℝ) - δ') * twB η u s (j + 1) δ' ≤
            |(s : ℝ) + (j : ℝ) - δ'| * twB η u s (j + 1) δ' :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hB1_nn
        have hring1 : 2 * (s : ℝ) * (1 / 2 * twB η u s (j + 1) δ') =
            (s : ℝ) * twB η u s (j + 1) δ' := by ring
        have hring2 : 2 * (s : ℝ) * ((N : ℝ) * L ^ 2 / (2 * 1) * twJ η u (s - 1) j δ') =
            (s : ℝ) * (N : ℝ) * (L ^ 2 * twJ η u (s - 1) j δ') := by ring
        rw [mul_add, hring1, hring2] at hmul
        linarith
      have hdiv := (le_div_iff₀' h2j_pos).mpr h2jB
      have hsplit : (((s + j : ℕ) : ℝ) * twJ η u s j δ' +
          (|(s : ℝ) + (j : ℝ) - δ'| + (s : ℝ)) * twB η u s (j + 1) δ' +
          (s : ℝ) * (N : ℝ) * (L ^ 2 * twJ η u (s - 1) j δ')) / (2 * (j : ℝ)) =
          c₁ * twJ η u s j δ' + c₂ * twB η u s (j + 1) δ' +
          c₃ * (L ^ 2 * twJ η u (s - 1) j δ') := by
        dsimp only [c₁, c₂, c₃]; ring
      rw [hsplit] at hdiv
      set S_rhs : ℝ := (∑ i ∈ Finset.Icc 1 s, twJ η u s i δ') +
        L ^ 2 * ∑ i ∈ Finset.range s, twJ η u (s - 1) i δ'
      have hJ_sum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 s, twJ η u s i δ' :=
        Finset.sum_nonneg fun i _ ↦ twJ_nonneg (k := k) (r := s) (j := i) (by omega) hu_adm hu_neg
          hη_nn hη_sub δ'
      have hJ_prev_nn : 0 ≤ ∑ i ∈ Finset.range s, twJ η u (s - 1) i δ' :=
        Finset.sum_nonneg fun i _ ↦ twJ_nonneg (k := k) (r := s - 1) (j := i) (by omega) hu_adm
          hu_neg hη_nn hη_sub δ'
      have hJ_le : twJ η u s j δ' ≤ S_rhs := by
        have h1 : twJ η u s j δ' ≤ ∑ i ∈ Finset.Icc 1 s, twJ η u s i δ' :=
          Finset.single_le_sum (fun i _ ↦ twJ_nonneg (k := k) (r := s) (j := i) (by omega) hu_adm
            hu_neg hη_nn hη_sub δ') (Finset.mem_Icc.mpr ⟨hj1, hjs.le⟩)
        have h2 : 0 ≤ L ^ 2 * ∑ i ∈ Finset.range s, twJ η u (s - 1) i δ' :=
          mul_nonneg (sq_nonneg L) hJ_prev_nn
        linarith
      have hJp_le : L ^ 2 * twJ η u (s - 1) j δ' ≤ S_rhs := by
        have h1 : twJ η u (s - 1) j δ' ≤ ∑ i ∈ Finset.range s, twJ η u (s - 1) i δ' :=
          Finset.single_le_sum (fun i _ ↦ twJ_nonneg (k := k) (r := s - 1) (j := i) (by omega)
            hu_adm hu_neg hη_nn hη_sub δ') (Finset.mem_range.mpr hjs)
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
        linarith
      have hB1_le : twB η u s (j + 1) δ' ≤ C_next * S_rhs := by
        rw [hj_succ]
        exact hnext hok
      have h1 := mul_le_mul_of_nonneg_left hJ_le (show 0 ≤ c₁ by positivity)
      have h2 := mul_le_mul_of_nonneg_left hB1_le (show 0 ≤ c₂ by positivity)
      have h3 := mul_le_mul_of_nonneg_left hJp_le (show 0 ≤ c₃ by positivity)
      linarith
  obtain ⟨C_B1, hCB1_nn, hB1⟩ := hB_bound (s - 1) le_rfl
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  set d₁ : ℝ := (|δ' - (s : ℝ)| + (s : ℝ)) / (s : ℝ)
  set d₂ : ℝ := (N : ℝ)
  refine ⟨d₁ * C_B1 + d₂, by positivity, ?_⟩
  intro U hU u η hu hu_adm hu_neg hη hη_nn hη_supp hη_sub L hL hgrad
  have hibp := one_ibp_elemSymmMatrix hs1 hU hu hu_neg hη hη_supp hη_sub δ'
  have hcr := abs_twCross_le hs1 hsk.le hkN hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub
    hgrad one_pos δ'
  have hB1_nn := twB_nonneg (k := k) (r := s) (j := 1) (by omega) hkN hu_adm hu_neg hη_nn
    hη_sub δ'
  have hcr_le : -2 * (s : ℝ) * twCross η u s 0 δ' ≤ 2 * (s : ℝ) * |twCross η u s 0 δ'| := by
    have := neg_le_abs (twCross η u s 0 δ')
    nlinarith
  have hsJ : (s : ℝ) * twJ η u s 0 δ' ≤
      (|δ' - (s : ℝ)| + (s : ℝ)) * twB η u s 1 δ' +
      (s : ℝ) * (N : ℝ) * (L ^ 2 * twJ η u (s - 1) 0 δ') := by
    have hmul := mul_le_mul_of_nonneg_left hcr (show (0 : ℝ) ≤ 2 * (s : ℝ) by positivity)
    have hcoef : (δ' - (s : ℝ)) * twB η u s 1 δ' ≤ |δ' - (s : ℝ)| * twB η u s 1 δ' :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hB1_nn
    have hring1 : 2 * (s : ℝ) * (1 / 2 * twB η u s 1 δ') = (s : ℝ) * twB η u s 1 δ' := by ring
    have hring2 : 2 * (s : ℝ) * ((N : ℝ) * L ^ 2 / (2 * 1) * twJ η u (s - 1) 0 δ') =
        (s : ℝ) * (N : ℝ) * (L ^ 2 * twJ η u (s - 1) 0 δ') := by ring
    rw [mul_add, hring1, hring2] at hmul
    linarith
  have hdiv := (le_div_iff₀' hs_pos).mpr hsJ
  have hsplit : ((|δ' - (s : ℝ)| + (s : ℝ)) * twB η u s 1 δ' +
      (s : ℝ) * (N : ℝ) * (L ^ 2 * twJ η u (s - 1) 0 δ')) / (s : ℝ) =
      d₁ * twB η u s 1 δ' + d₂ * (L ^ 2 * twJ η u (s - 1) 0 δ') := by
    dsimp only [d₁, d₂]; field_simp [hs_pos.ne']
  rw [hsplit] at hdiv
  set S_rhs : ℝ := (∑ i ∈ Finset.Icc 1 s, twJ η u s i δ') +
    L ^ 2 * ∑ i ∈ Finset.range s, twJ η u (s - 1) i δ'
  have hB1_le : twB η u s 1 δ' ≤ C_B1 * S_rhs := by
    have hsub : s - (s - 1) = 1 := by omega
    rw [← hsub]
    exact hB1 ⟨hU, hu, hu_adm, hu_neg, hη, hη_nn, hη_supp, hη_sub, hL, hgrad⟩
  have hJ0_le : L ^ 2 * twJ η u (s - 1) 0 δ' ≤ S_rhs := by
    have h1 : twJ η u (s - 1) 0 δ' ≤ ∑ i ∈ Finset.range s, twJ η u (s - 1) i δ' :=
      Finset.single_le_sum (fun i _ ↦ twJ_nonneg (k := k) (r := s - 1) (j := i) (by omega) hu_adm
        hu_neg hη_nn hη_sub δ') (Finset.mem_range.mpr (by omega))
    have h2 : 0 ≤ ∑ i ∈ Finset.Icc 1 s, twJ η u s i δ' :=
      Finset.sum_nonneg fun i _ ↦ twJ_nonneg (k := k) (r := s) (j := i) (by omega) hu_adm hu_neg
        hη_nn hη_sub δ'
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
    linarith
  have h1 := mul_le_mul_of_nonneg_left hB1_le (show 0 ≤ d₁ by positivity)
  have h2 := mul_le_mul_of_nonneg_left hJ0_le (show 0 ≤ d₂ by positivity)
  linarith

/-- **Pointwise Young Interpolation for `twJ`**: for $1 \le j \le r < k \le N$, $s' = r - j$,
conjugate exponents $p = \frac{k - s'}{j}$, $q = \frac{k - s'}{k - r}$, any $\delta_1, \delta_2$,
and any $c > 0$,
$$
  J_{r, j}\!\left(\frac{\delta_1}{p} + \frac{\delta_2}{q}\right)
  \le c^p J_{k, k - s'}(\delta_1) + c^{-q} J_{s', 0}(\delta_2).
$$ -/
public theorem young_interp_twJ {k r j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) (hrk : r < k)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u U)
    (hu_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x))
    (hu_neg : ∀ x ∈ U, u x < 0) (hη : ContDiff ℝ 1 η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ U)
    (δ₁ δ₂ : ℝ) {c : ℝ} (hc : 0 < c) :
    twJ η u r j (δ₁ * ((j : ℝ) / ((k - (r - j) : ℕ) : ℝ)) +
        δ₂ * (((k - r : ℕ) : ℝ) / ((k - (r - j) : ℕ) : ℝ))) ≤
      c ^ (((k - (r - j) : ℕ) : ℝ) / (j : ℝ)) * twJ η u k (k - (r - j)) δ₁ +
      c ^ (-(((k - (r - j) : ℕ) : ℝ) / ((k - r : ℕ) : ℝ))) * twJ η u (r - j) 0 δ₂ := by
  set s' : ℕ := r - j
  set d : ℕ := k - s'
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkr_pos : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (d : ℝ) / (j : ℝ)
  set q : ℝ := (d : ℝ) / ((k - r : ℕ) : ℝ)
  have hp_gt1 : 1 < p := by
    dsimp only [p]
    rw [one_lt_div hj_pos]
    exact_mod_cast (show j < d by omega)
  have hq_gt1 : 1 < q := by
    dsimp only [q]
    rw [one_lt_div hkr_pos]
    exact_mod_cast (show k - r < d by omega)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt1, ?_⟩
    dsimp only [p, q]
    have hsum : (j : ℝ) + ((k - r : ℕ) : ℝ) = (d : ℝ) := by
      exact_mod_cast (by omega : j + (k - r) = d)
    field_simp [hd_pos.ne', hj_pos.ne', hkr_pos.ne']
    linarith
  set δm : ℝ := δ₁ * ((j : ℝ) / (d : ℝ)) + δ₂ * (((k - r : ℕ) : ℝ) / (d : ℝ))
  have hint_m := twJ_integrableOn hU hu hu_neg hη hη_supp hη_sub r j δm
  have hint_1 := twJ_integrableOn hU hu hu_neg hη hη_supp hη_sub k d δ₁
  have hint_2 := twJ_integrableOn hU hu hu_neg hη hη_supp hη_sub s' 0 δ₂
  have hpt : ∀ x ∈ tsupport η,
      η x ^ (2 * r) * (-u x) ^ (δm - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
        elemSymmMatrix (r - j) (euclidHessian u x) ≤
      c ^ p * (η x ^ (2 * k) * (-u x) ^ (δ₁ - (k : ℝ) - (d : ℝ)) * gradSq u x ^ d *
        elemSymmMatrix (k - d) (euclidHessian u x)) +
      c ^ (-q) * (η x ^ (2 * s') * (-u x) ^ (δ₂ - (s' : ℝ) - (0 : ℕ)) * gradSq u x ^ 0 *
        elemSymmMatrix (s' - 0) (euclidHessian u x)) := by
    intro x hx
    have hxU : x ∈ U := hη_sub hx
    have hv_pos : 0 < -u x := neg_pos.mpr (hu_neg x hxU)
    have hηx : 0 ≤ η x := hη_nn x
    have hg_nn : 0 ≤ gradSq u x := gradSq_nonneg u x
    have hS_nn : 0 ≤ elemSymmMatrix s' (euclidHessian u x) := by
      by_cases h0 : s' = 0
      · simp [h0, elemSymmMatrix_zero]
      · exact ((isKAdmissibleMatrix_iff k _).mp (hu_adm x hxU)).2 s' (by omega) (by omega)
    set A : ℝ := η x ^ (2 * k) * (-u x) ^ (δ₁ - (k : ℝ) - (d : ℝ)) * gradSq u x ^ d
    set B : ℝ := η x ^ (2 * s') * (-u x) ^ (δ₂ - (s' : ℝ))
    have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg (pow_nonneg hηx _) (Real.rpow_nonneg hv_pos.le _))
      (pow_nonneg hg_nn _)
    have hB_nn : 0 ≤ B := mul_nonneg (pow_nonneg hηx _) (Real.rpow_nonneg hv_pos.le _)
    have ha_nn : 0 ≤ c * A ^ p⁻¹ := mul_nonneg hc.le (Real.rpow_nonneg hA_nn _)
    have hb_nn : 0 ≤ c⁻¹ * B ^ q⁻¹ := mul_nonneg (inv_nonneg.mpr hc.le) (Real.rpow_nonneg hB_nn _)
    have hyoung := Real.young_inequality_of_nonneg ha_nn hb_nn hpq
    have hprod_eq : (c * A ^ p⁻¹) * (c⁻¹ * B ^ q⁻¹) =
        η x ^ (2 * r) * (-u x) ^ (δm - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j := by
      have hcc : c * A ^ p⁻¹ * (c⁻¹ * B ^ q⁻¹) = A ^ p⁻¹ * B ^ q⁻¹ := by
        field_simp [hc.ne']
      rw [hcc]
      have hA_rpow : A ^ p⁻¹ =
          (η x ^ (2 * k)) ^ p⁻¹ * ((-u x) ^ (δ₁ - (k : ℝ) - (d : ℝ))) ^ p⁻¹ *
            (gradSq u x ^ d) ^ p⁻¹ := by
        dsimp only [A]
        rw [Real.mul_rpow (mul_nonneg (pow_nonneg hηx _) (Real.rpow_nonneg hv_pos.le _))
            (pow_nonneg hg_nn _),
          Real.mul_rpow (pow_nonneg hηx _) (Real.rpow_nonneg hv_pos.le _)]
      have hB_rpow : B ^ q⁻¹ = (η x ^ (2 * s')) ^ q⁻¹ * ((-u x) ^ (δ₂ - (s' : ℝ))) ^ q⁻¹ := by
        dsimp only [B]
        exact Real.mul_rpow (pow_nonneg hηx _) (Real.rpow_nonneg hv_pos.le _)
      rw [hA_rpow, hB_rpow]
      have hη_comb : (η x ^ (2 * k)) ^ p⁻¹ * (η x ^ (2 * s')) ^ q⁻¹ = η x ^ (2 * r) := by
        rw [← Real.rpow_natCast (η x) (2 * k), ← Real.rpow_natCast (η x) (2 * s'),
          ← Real.rpow_mul hηx, ← Real.rpow_mul hηx]
        by_cases hη0 : η x = 0
        · have h1 : ((2 * k : ℕ) : ℝ) * p⁻¹ ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (inv_ne_zero (by linarith))
          rw [hη0, Real.zero_rpow h1, zero_mul, zero_pow (by omega)]
        · have hηpos : 0 < η x := lt_of_le_of_ne hηx (Ne.symm hη0)
          rw [← Real.rpow_add hηpos, ← Real.rpow_natCast (η x) (2 * r)]
          congr 1
          dsimp only [p, q]
          have hnat : 2 * k * j + 2 * s' * (k - r) = 2 * r * d := by
            have h1 : s' + j = r := Nat.sub_add_cancel hjr
            have h2 : s' + d = k := Nat.add_sub_of_le (by omega)
            have h3 : r + (k - r) = k := Nat.add_sub_of_le hrk.le
            zify at h1 h2 h3 ⊢
            nlinarith
          have hcast : ((2 * k : ℕ) : ℝ) * (j : ℝ) + ((2 * s' : ℕ) : ℝ) * ((k - r : ℕ) : ℝ) =
              ((2 * r : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hnat
          field_simp [hd_pos.ne']
          linarith
      have hv_comb : ((-u x) ^ (δ₁ - (k : ℝ) - (d : ℝ))) ^ p⁻¹ *
          ((-u x) ^ (δ₂ - (s' : ℝ))) ^ q⁻¹ = (-u x) ^ (δm - (r : ℝ) - (j : ℝ)) := by
        rw [← Real.rpow_mul hv_pos.le, ← Real.rpow_mul hv_pos.le, ← Real.rpow_add hv_pos]
        congr 1
        dsimp only [δm, p, q]
        have hs'_cast : (s' : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub hjr
        have hd_cast : (d : ℝ) = (k : ℝ) - (s' : ℝ) := Nat.cast_sub (by omega)
        have hkr_cast : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk.le
        field_simp [hd_pos.ne']
        rw [hd_cast, hkr_cast, hs'_cast]; ring
      have hg_comb : (gradSq u x ^ d) ^ p⁻¹ = gradSq u x ^ j := by
        rw [← Real.rpow_natCast (gradSq u x) d, ← Real.rpow_mul hg_nn,
          ← Real.rpow_natCast (gradSq u x) j]
        congr 1
        dsimp only [p]
        field_simp [hd_pos.ne']
      calc (η x ^ (2 * k)) ^ p⁻¹ * ((-u x) ^ (δ₁ - ↑k - ↑d)) ^ p⁻¹ * (gradSq u x ^ d) ^ p⁻¹ *
            ((η x ^ (2 * s')) ^ q⁻¹ * ((-u x) ^ (δ₂ - ↑s')) ^ q⁻¹)
          = ((η x ^ (2 * k)) ^ p⁻¹ * (η x ^ (2 * s')) ^ q⁻¹) *
            (((-u x) ^ (δ₁ - ↑k - ↑d)) ^ p⁻¹ * ((-u x) ^ (δ₂ - ↑s')) ^ q⁻¹) *
            (gradSq u x ^ d) ^ p⁻¹ := by ring
        _ = η x ^ (2 * r) * (-u x) ^ (δm - ↑r - ↑j) * gradSq u x ^ j := by
            rw [hη_comb, hv_comb, hg_comb]
    have hpow_a : (c * A ^ p⁻¹) ^ p / p ≤ c ^ p * A := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hA_nn _), ← Real.rpow_mul hA_nn,
        inv_mul_cancel₀ (by linarith : p ≠ 0), Real.rpow_one]
      exact div_le_self (mul_nonneg (Real.rpow_nonneg hc.le _) hA_nn) hp_gt1.le
    have hpow_b : (c⁻¹ * B ^ q⁻¹) ^ q / q ≤ c ^ (-q) * B := by
      rw [Real.mul_rpow (inv_nonneg.mpr hc.le) (Real.rpow_nonneg hB_nn _),
        ← Real.rpow_mul hB_nn, inv_mul_cancel₀ (by linarith : q ≠ 0), Real.rpow_one,
        Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
      exact div_le_self (mul_nonneg (Real.rpow_nonneg hc.le _) hB_nn) hq_gt1.le
    have hAB : η x ^ (2 * r) * (-u x) ^ (δm - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j ≤
        c ^ p * A + c ^ (-q) * B := by
      linarith
    have hmulS := mul_le_mul_of_nonneg_right hAB hS_nn
    have hkd : k - d = s' := by omega
    simp only [hkd, Nat.sub_zero, Nat.cast_zero, sub_zero, pow_zero, mul_one]
    dsimp only [A, B, s'] at hmulS ⊢
    linarith
  have hint_rhs : IntegrableOn
      (fun x ↦ c ^ p * (η x ^ (2 * k) * (-u x) ^ (δ₁ - (k : ℝ) - (d : ℝ)) * gradSq u x ^ d *
          elemSymmMatrix (k - d) (euclidHessian u x)) +
        c ^ (-q) * (η x ^ (2 * s') * (-u x) ^ (δ₂ - (s' : ℝ) - (0 : ℕ)) * gradSq u x ^ 0 *
          elemSymmMatrix (s' - 0) (euclidHessian u x))) (tsupport η) volume :=
    (hint_1.const_mul (c ^ p)).add (hint_2.const_mul (c ^ (-q)))
  rw [twJ_def, twJ_def, twJ_def]
  calc ∫ x in tsupport η,
        η x ^ (2 * r) * (-u x) ^ (δm - (r : ℝ) - (j : ℝ)) * gradSq u x ^ j *
          elemSymmMatrix (r - j) (euclidHessian u x) ∂volume
      ≤ ∫ x in tsupport η,
          (c ^ p * (η x ^ (2 * k) * (-u x) ^ (δ₁ - (k : ℝ) - (d : ℝ)) * gradSq u x ^ d *
            elemSymmMatrix (k - d) (euclidHessian u x)) +
          c ^ (-q) * (η x ^ (2 * s') * (-u x) ^ (δ₂ - (s' : ℝ) - (0 : ℕ)) * gradSq u x ^ 0 *
            elemSymmMatrix (s' - 0) (euclidHessian u x))) ∂volume :=
        setIntegral_mono_on hint_m hint_rhs (isClosed_tsupport _).measurableSet hpt
    _ = c ^ p * ∫ x in tsupport η,
          η x ^ (2 * k) * (-u x) ^ (δ₁ - (k : ℝ) - (d : ℝ)) * gradSq u x ^ d *
            elemSymmMatrix (k - d) (euclidHessian u x) ∂volume +
        c ^ (-q) * ∫ x in tsupport η,
          η x ^ (2 * s') * (-u x) ^ (δ₂ - (s' : ℝ) - (0 : ℕ)) * gradSq u x ^ 0 *
            elemSymmMatrix (s' - 0) (euclidHessian u x) ∂volume := by
        rw [integral_add (hint_1.const_mul _) (hint_2.const_mul _),
          integral_const_mul, integral_const_mul]

/-- Weighted version of `young_interp_twJ` with explicit $L$-scaling for
$\delta_1 = \delta_2 = \delta$. -/
private lemma young_interp_twJ_same {k r j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) (hrk : r < k)
    (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
        ∀ {u η : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u U →
          (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x)) →
          (∀ x ∈ U, u x < 0) →
          ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
          HasCompactSupport η → tsupport η ⊆ U →
          ∀ {L : ℝ}, 0 ≤ L →
            L ^ (2 * (k - r)) * twJ η u r j δ ≤
              ε * twJ η u k (k - (r - j)) δ +
                C * L ^ (2 * (k - (r - j))) * twJ η u (r - j) 0 δ := by
  set s' : ℕ := r - j
  set d : ℕ := k - s'
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkr_pos : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (d : ℝ) / (j : ℝ)
  set q : ℝ := (d : ℝ) / ((k - r : ℕ) : ℝ)
  have hp_pos : 0 < p := div_pos hd_pos hj_pos
  have hq_pos : 0 < q := div_pos hd_pos hkr_pos
  refine ⟨ε ^ (-q / p), Real.rpow_nonneg hε.le _, ?_⟩
  intro U hU u η hu hu_adm hu_neg hη hη_nn hη_supp hη_sub L hL
  by_cases hL0 : L = 0
  · have hpow0 : L ^ (2 * (k - r)) = 0 := by rw [hL0, zero_pow (by omega)]
    rw [hpow0, zero_mul]
    have h1 := twJ_nonneg (k := k) (r := k) (j := d) (by omega) hu_adm hu_neg hη_nn hη_sub δ
    have h2 := twJ_nonneg (k := k) (r := s') (j := 0) (by omega) hu_adm hu_neg hη_nn hη_sub δ
    exact add_nonneg (mul_nonneg hε.le h1)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _) (pow_nonneg hL _)) h2)
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    set c : ℝ := (ε / L ^ (2 * (k - r))) ^ p⁻¹
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hε (pow_pos hLpos _)) _
    have hy := young_interp_twJ hj1 hjr hrk hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub δ δ hc_pos
    have hδ_eq : δ * ((j : ℝ) / (d : ℝ)) + δ * (((k - r : ℕ) : ℝ) / (d : ℝ)) = δ := by
      have hsum : (j : ℝ) + ((k - r : ℕ) : ℝ) = (d : ℝ) := by
        exact_mod_cast (by omega : j + (k - r) = d)
      field_simp [hd_pos.ne']
      rw [hsum]
    rw [hδ_eq] at hy
    have hcp : c ^ p = ε / L ^ (2 * (k - r)) := by
      dsimp only [c]
      rw [← Real.rpow_mul (div_pos hε (pow_pos hLpos _)).le, inv_mul_cancel₀ hp_pos.ne',
        Real.rpow_one]
    have hcq : c ^ (-q) = ε ^ (-q / p) * L ^ (2 * ((k - r : ℕ) : ℝ) * q / p) := by
      dsimp only [c]
      rw [← Real.rpow_mul (div_pos hε (pow_pos hLpos _)).le,
        Real.div_rpow hε.le (pow_pos hLpos _).le,
        ← Real.rpow_natCast L (2 * (k - r)), ← Real.rpow_mul hLpos.le,
        div_eq_mul_inv, ← Real.rpow_neg hLpos.le]
      congr 1
      · congr 1; ring
      · congr 1; rw [Nat.cast_mul, Nat.cast_ofNat]; ring
    have hmul := mul_le_mul_of_nonneg_left hy (pow_nonneg hL (2 * (k - r)))
    rw [mul_add, hcp, hcq] at hmul
    have ht1 : L ^ (2 * (k - r)) * (ε / L ^ (2 * (k - r)) * twJ η u k d δ) =
        ε * twJ η u k d δ := by
      field_simp [(pow_pos hLpos (2 * (k - r))).ne']
    have ht2 : L ^ (2 * (k - r)) * (ε ^ (-q / p) * L ^ (2 * ((k - r : ℕ) : ℝ) * q / p) *
          twJ η u s' 0 δ) =
        ε ^ (-q / p) * L ^ (2 * d) * twJ η u s' 0 δ := by
      have hLpow : L ^ (2 * (k - r)) * L ^ (2 * ((k - r : ℕ) : ℝ) * q / p) = L ^ (2 * d) := by
        rw [← Real.rpow_natCast L (2 * (k - r)), ← Real.rpow_add hLpos,
          ← Real.rpow_natCast L (2 * d)]
        congr 1
        dsimp only [p, q]
        have hsum : ((k - r : ℕ) : ℝ) + (j : ℝ) = (d : ℝ) := by
          exact_mod_cast (by omega : k - r + j = d)
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hd_pos.ne', hj_pos.ne', hkr_pos.ne']
        nlinarith
      calc L ^ (2 * (k - r)) * (ε ^ (-q / p) * L ^ (2 * ((k - r : ℕ) : ℝ) * q / p) *
            twJ η u s' 0 δ)
          = ε ^ (-q / p) * (L ^ (2 * (k - r)) * L ^ (2 * ((k - r : ℕ) : ℝ) * q / p)) *
              twJ η u s' 0 δ := by ring
        _ = ε ^ (-q / p) * L ^ (2 * d) * twJ η u s' 0 δ := by rw [hLpow]
    linarith

/-! ### Master Caccioppoli Estimate -/

/-- **Master Caccioppoli Estimate** (Trudinger–Wang): for every $1 \le k \le N$ and
$\delta < k$, there exists $C = C(N, k, \delta) \ge 0$ such that for every smooth
$k$-admissible function $u < 0$ on $U$ and every nonnegative cutoff $\eta \in C_c^1(U)$ with
$|\nabla\eta|^2 \le L^2$,
$$
  \sum_{j=0}^k \int_{\mathrm{tsupport}\,\eta} \eta^{2k} (-u)^{\delta - k - j} |\nabla u|^{2j}
    S_{k - j}(D^2 u)
  \le C\, L^{2k} \int_{\mathrm{tsupport}\,\eta} (-u)^\delta.
$$ -/
public theorem master_caccioppoli_estimate {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {δ : ℝ} (hδk : δ < (k : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
        ∀ {u η : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u U →
          (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x)) →
          (∀ x ∈ U, u x < 0) →
          ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
          HasCompactSupport η → tsupport η ⊆ U →
          ∀ {L : ℝ}, 0 ≤ L → (∀ x, gradSq η x ≤ L ^ 2) →
            ∑ j ∈ Finset.range (k + 1), twJ η u k j δ ≤
              C * L ^ (2 * k) * ∫ x in tsupport η, (-u x) ^ δ ∂volume := by
  have hlow : ∀ s : ℕ, s < k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
        ∀ {u η : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u U →
          (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x)) →
          (∀ x ∈ U, u x < 0) →
          ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
          HasCompactSupport η → tsupport η ⊆ U →
          ∀ {L : ℝ}, 0 ≤ L → (∀ x, gradSq η x ≤ L ^ 2) →
            L ^ (2 * (k - s)) * twJ η u s 0 δ ≤
              ε * (∑ j ∈ Finset.range (k + 1), twJ η u k j δ) +
              C * L ^ (2 * k) * twJ η u 0 0 δ := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hsk ε hε
      cases s with
      | zero =>
        refine ⟨1, zero_le_one,
          fun {U} hU {u η} hu hu_adm hu_neg hη hη_nn hη_supp hη_sub {L} hL hgrad ↦ ?_⟩
        rw [Nat.sub_zero, one_mul]
        have hX_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), twJ η u k j δ :=
          Finset.sum_nonneg fun j _ ↦ twJ_nonneg (k := k) (r := k) (j := j) (by omega) hu_adm
            hu_neg hη_nn hη_sub δ
        linarith [mul_nonneg hε.le hX_nn]
      | succ s₀ =>
        set s : ℕ := s₀ + 1
        have hs1 : 1 ≤ s := Nat.succ_pos s₀
        obtain ⟨Cs, hCs_nn, hCs⟩ := level_s_upper_bound hs1 hsk hkN δ
        set M : ℝ := (Cs + 1) * ((2 * s + 1 : ℕ) : ℝ)
        have hM_pos : 0 < M := by positivity
        set ε₁ : ℝ := ε / (2 * M)
        have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
        have hterm : ∀ r j : ℕ, r ≤ s → j ≤ r → r - j < s → ∃ C : ℝ, 0 ≤ C ∧
            ∀ {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
              ∀ {u η : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u U →
                (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x)) →
                (∀ x ∈ U, u x < 0) →
                ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
                HasCompactSupport η → tsupport η ⊆ U →
                ∀ {L : ℝ}, 0 ≤ L → (∀ x, gradSq η x ≤ L ^ 2) →
                  L ^ (2 * (k - r)) * twJ η u r j δ ≤
                    (2 * ε₁) * (∑ i ∈ Finset.range (k + 1), twJ η u k i δ) +
                    C * L ^ (2 * k) * twJ η u 0 0 δ := by
          intro r j hrs hjr hdeg
          by_cases hj0 : j = 0
          · subst hj0
            obtain ⟨C0, hC0_nn, h0⟩ := ih r (by omega) (by omega) (2 * ε₁) (by positivity)
            exact ⟨C0, hC0_nn, h0⟩
          · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
            obtain ⟨Cy, hCy_nn, hy⟩ := young_interp_twJ_same (k := k) hj1 hjr (by omega) δ hε₁_pos
            obtain ⟨Csub, hCsub_nn, hsub⟩ := ih (r - j) hdeg (by omega)
              (ε₁ / (Cy + 1)) (div_pos hε₁_pos (by positivity))
            refine ⟨Cy * Csub, by positivity, ?_⟩
            intro U hU u η hu hu_adm hu_neg hη hη_nn hη_supp hη_sub L hL hgrad
            have hy1 := hy hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL
            have hsub1 := hsub hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL hgrad
            have hX_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), twJ η u k i δ :=
              Finset.sum_nonneg fun i _ ↦ twJ_nonneg (k := k) (r := k) (j := i) (by omega) hu_adm
                hu_neg hη_nn hη_sub δ
            have hsingle : twJ η u k (k - (r - j)) δ ≤
                ∑ i ∈ Finset.range (k + 1), twJ η u k i δ :=
              Finset.single_le_sum (fun i _ ↦ twJ_nonneg (k := k) (r := k) (j := i) (by omega)
                hu_adm hu_neg hη_nn hη_sub δ) (Finset.mem_range.mpr (by omega))
            have hmul_sub := mul_le_mul_of_nonneg_left hsub1 hCy_nn
            have hCy_ratio : Cy * (ε₁ / (Cy + 1)) ≤ ε₁ := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith
            have hCy_X := mul_le_mul_of_nonneg_right hCy_ratio hX_nn
            have h1 := mul_le_mul_of_nonneg_left hsingle hε₁_pos.le
            linarith
        have hsum1 : ∃ C1 : ℝ, 0 ≤ C1 ∧
            ∀ {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
              ∀ {u η : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u U →
                (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x)) →
                (∀ x ∈ U, u x < 0) →
                ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
                HasCompactSupport η → tsupport η ⊆ U →
                ∀ {L : ℝ}, 0 ≤ L → (∀ x, gradSq η x ≤ L ^ 2) →
                  ∑ j ∈ Finset.Icc 1 s, L ^ (2 * (k - s)) * twJ η u s j δ ≤
                    (s : ℝ) * (2 * ε₁) * (∑ i ∈ Finset.range (k + 1), twJ η u k i δ) +
                    C1 * L ^ (2 * k) * twJ η u 0 0 δ := by
          choose Cfun hCfun_nn hCfun using fun j (hj : j ∈ Finset.Icc 1 s) ↦
            hterm s j le_rfl (Finset.mem_Icc.mp hj).2 (by have := (Finset.mem_Icc.mp hj).1; omega)
          refine ⟨∑ j ∈ (Finset.Icc 1 s).attach, Cfun j.1 j.2,
            Finset.sum_nonneg fun j _ ↦ hCfun_nn j.1 j.2, ?_⟩
          intro U hU u η hu hu_adm hu_neg hη hη_nn hη_supp hη_sub L hL hgrad
          calc ∑ j ∈ Finset.Icc 1 s, L ^ (2 * (k - s)) * twJ η u s j δ
              = ∑ j ∈ (Finset.Icc 1 s).attach, L ^ (2 * (k - s)) * twJ η u s j.1 δ :=
                (Finset.sum_attach _ _).symm
            _ ≤ ∑ j ∈ (Finset.Icc 1 s).attach,
                  ((2 * ε₁) * (∑ i ∈ Finset.range (k + 1), twJ η u k i δ) +
                    Cfun j.1 j.2 * L ^ (2 * k) * twJ η u 0 0 δ) :=
                Finset.sum_le_sum fun j _ ↦
                  hCfun j.1 j.2 hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL hgrad
            _ = (s : ℝ) * (2 * ε₁) * (∑ i ∈ Finset.range (k + 1), twJ η u k i δ) +
                  (∑ j ∈ (Finset.Icc 1 s).attach, Cfun j.1 j.2) * L ^ (2 * k) *
                    twJ η u 0 0 δ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, Nat.card_Icc,
                  nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_mul]
                have hcard : s + 1 - 1 = s := by omega
                rw [hcard]; ring
        have hsum2 : ∃ C2 : ℝ, 0 ≤ C2 ∧
            ∀ {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
              ∀ {u η : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u U →
                (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x)) →
                (∀ x ∈ U, u x < 0) →
                ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
                HasCompactSupport η → tsupport η ⊆ U →
                ∀ {L : ℝ}, 0 ≤ L → (∀ x, gradSq η x ≤ L ^ 2) →
                  ∑ j ∈ Finset.range s, L ^ (2 * (k - (s - 1))) * twJ η u (s - 1) j δ ≤
                    (s : ℝ) * (2 * ε₁) * (∑ i ∈ Finset.range (k + 1), twJ η u k i δ) +
                    C2 * L ^ (2 * k) * twJ η u 0 0 δ := by
          choose Cfun hCfun_nn hCfun using fun j (hj : j ∈ Finset.range s) ↦
            hterm (s - 1) j (Nat.sub_le s 1) (by have := Finset.mem_range.mp hj; omega)
              (by omega)
          refine ⟨∑ j ∈ (Finset.range s).attach, Cfun j.1 j.2,
            Finset.sum_nonneg fun j _ ↦ hCfun_nn j.1 j.2, ?_⟩
          intro U hU u η hu hu_adm hu_neg hη hη_nn hη_supp hη_sub L hL hgrad
          calc ∑ j ∈ Finset.range s, L ^ (2 * (k - (s - 1))) * twJ η u (s - 1) j δ
              = ∑ j ∈ (Finset.range s).attach, L ^ (2 * (k - (s - 1))) * twJ η u (s - 1) j.1 δ :=
                (Finset.sum_attach _ _).symm
            _ ≤ ∑ j ∈ (Finset.range s).attach,
                  ((2 * ε₁) * (∑ i ∈ Finset.range (k + 1), twJ η u k i δ) +
                    Cfun j.1 j.2 * L ^ (2 * k) * twJ η u 0 0 δ) :=
                Finset.sum_le_sum fun j _ ↦
                  hCfun j.1 j.2 hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL hgrad
            _ = (s : ℝ) * (2 * ε₁) * (∑ i ∈ Finset.range (k + 1), twJ η u k i δ) +
                  (∑ j ∈ (Finset.range s).attach, Cfun j.1 j.2) * L ^ (2 * k) *
                    twJ η u 0 0 δ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, Finset.card_range,
                  nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_mul]
                ring
        obtain ⟨C1, hC1_nn, hS1⟩ := hsum1
        obtain ⟨C2, hC2_nn, hS2⟩ := hsum2
        refine ⟨Cs * (C1 + C2), by positivity, ?_⟩
        intro U hU u η hu hu_adm hu_neg hη hη_nn hη_supp hη_sub L hL hgrad
        have hlev := hCs hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL hgrad
        have h1 := hS1 hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL hgrad
        have h2 := hS2 hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL hgrad
        have hpow_eq : L ^ (2 * (k - s)) * L ^ 2 = L ^ (2 * (k - (s - 1))) := by
          rw [← pow_add]; congr 1; omega
        have hmul := mul_le_mul_of_nonneg_left hlev (pow_nonneg hL (2 * (k - s)))
        have hrw : L ^ (2 * (k - s)) * (Cs * ((∑ j ∈ Finset.Icc 1 s, twJ η u s j δ) +
            L ^ 2 * ∑ j ∈ Finset.range s, twJ η u (s - 1) j δ)) =
            Cs * ((∑ j ∈ Finset.Icc 1 s, L ^ (2 * (k - s)) * twJ η u s j δ) +
              ∑ j ∈ Finset.range s, L ^ (2 * (k - (s - 1))) * twJ η u (s - 1) j δ) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← hpow_eq]; ring
        rw [hrw] at hmul
        have hcomb := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCs_nn
        have hX_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), twJ η u k i δ :=
          Finset.sum_nonneg fun i _ ↦ twJ_nonneg (k := k) (r := k) (j := i) (by omega) hu_adm
            hu_neg hη_nn hη_sub δ
        have hcoef_le : Cs * ((s : ℝ) * (2 * ε₁) + (s : ℝ) * (2 * ε₁)) ≤ ε := by
          have h4s : Cs * ((s : ℝ) * (2 * ε₁) + (s : ℝ) * (2 * ε₁)) =
              (Cs * (2 * (s : ℝ)) / M) * ε := by
            dsimp only [ε₁]; field_simp [hM_pos.ne']; ring
          rw [h4s]
          have hfrac : Cs * (2 * (s : ℝ)) / M ≤ 1 := by
            rw [div_le_one hM_pos]
            dsimp only [M]; push_cast; nlinarith [show (0 : ℝ) ≤ (s : ℝ) by positivity]
          nlinarith
        have hX_le := mul_le_mul_of_nonneg_right hcoef_le hX_nn
        linarith
  obtain ⟨CA, hCA_nn, hA⟩ := master_caccioppoli_stepA hk1 hkN hδk
  set M_A : ℝ := (CA + 1) * ((2 * k : ℕ) : ℝ)
  have hMA_pos : 0 < M_A := by positivity
  set εA : ℝ := 1 / (4 * M_A)
  have hεA_pos : 0 < εA := div_pos one_pos (by positivity)
  have htermA : ∀ j : ℕ, j ∈ Finset.range k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
        ∀ {u η : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u U →
          (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x)) →
          (∀ x ∈ U, u x < 0) →
          ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
          HasCompactSupport η → tsupport η ⊆ U →
          ∀ {L : ℝ}, 0 ≤ L → (∀ x, gradSq η x ≤ L ^ 2) →
            L ^ 2 * twJ η u (k - 1) j δ ≤
              (2 * εA) * (∑ i ∈ Finset.range (k + 1), twJ η u k i δ) +
              C * L ^ (2 * k) * twJ η u 0 0 δ := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hpow2 : 2 * (k - (k - 1)) = 2 := by omega
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨C0, hC0_nn, h0⟩ := hlow (k - 1) (by omega) (2 * εA) (by positivity)
      refine ⟨C0, hC0_nn,
        fun {U} hU {u η} hu hu_adm hu_neg hη hη_nn hη_supp hη_sub {L} hL hgrad ↦ ?_⟩
      simpa [hpow2] using h0 hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL hgrad
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      obtain ⟨Cy, hCy_nn, hy⟩ := young_interp_twJ_same hj1 (by omega : j ≤ k - 1)
        (by omega : k - 1 < k) δ hεA_pos
      obtain ⟨Csub, hCsub_nn, hsub⟩ := hlow (k - 1 - j) (by omega)
        (εA / (Cy + 1)) (div_pos hεA_pos (by positivity))
      refine ⟨Cy * Csub, by positivity, ?_⟩
      intro U hU u η hu hu_adm hu_neg hη hη_nn hη_supp hη_sub L hL hgrad
      have hy1 := hy hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL
      rw [hpow2] at hy1
      have hsub1 := hsub hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL hgrad
      have hX_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), twJ η u k i δ :=
        Finset.sum_nonneg fun i _ ↦ twJ_nonneg (k := k) (r := k) (j := i) (by omega) hu_adm hu_neg
          hη_nn hη_sub δ
      have hsingle : twJ η u k (k - (k - 1 - j)) δ ≤
          ∑ i ∈ Finset.range (k + 1), twJ η u k i δ :=
        Finset.single_le_sum (fun i _ ↦ twJ_nonneg (k := k) (r := k) (j := i) (by omega) hu_adm
          hu_neg hη_nn hη_sub δ) (Finset.mem_range.mpr (by omega))
      have hmul_sub := mul_le_mul_of_nonneg_left hsub1 hCy_nn
      have hCy_ratio : Cy * (εA / (Cy + 1)) ≤ εA := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have hCy_X := mul_le_mul_of_nonneg_right hCy_ratio hX_nn
      have h1 := mul_le_mul_of_nonneg_left hsingle hεA_pos.le
      linarith
  choose Cfun hCfun_nn hCfun using htermA
  set Ctot : ℝ := ∑ j ∈ (Finset.range k).attach, Cfun j.1 j.2
  have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun j _ ↦ hCfun_nn j.1 j.2
  refine ⟨2 * CA * Ctot, by positivity, ?_⟩
  intro U hU u η hu hu_adm hu_neg hη hη_nn hη_supp hη_sub L hL hgrad
  have hstepA := hA hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL hgrad
  have hsum_le : L ^ 2 * ∑ j ∈ Finset.range k, twJ η u (k - 1) j δ ≤
      (k : ℝ) * (2 * εA) * (∑ i ∈ Finset.range (k + 1), twJ η u k i δ) +
      Ctot * L ^ (2 * k) * twJ η u 0 0 δ := by
    calc L ^ 2 * ∑ j ∈ Finset.range k, twJ η u (k - 1) j δ
        = ∑ j ∈ (Finset.range k).attach, L ^ 2 * twJ η u (k - 1) j.1 δ := by
          rw [Finset.mul_sum, ← Finset.sum_attach]
      _ ≤ ∑ j ∈ (Finset.range k).attach,
            ((2 * εA) * (∑ i ∈ Finset.range (k + 1), twJ η u k i δ) +
              Cfun j.1 j.2 * L ^ (2 * k) * twJ η u 0 0 δ) :=
          Finset.sum_le_sum fun j _ ↦
            hCfun j.1 j.2 hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL hgrad
      _ = (k : ℝ) * (2 * εA) * (∑ i ∈ Finset.range (k + 1), twJ η u k i δ) +
            Ctot * L ^ (2 * k) * twJ η u 0 0 δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, Finset.card_range,
            nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_mul]
          dsimp only [Ctot]; ring
  have hmul := mul_le_mul_of_nonneg_left hsum_le hCA_nn
  have hX_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), twJ η u k i δ :=
    Finset.sum_nonneg fun i _ ↦ twJ_nonneg (k := k) (r := k) (j := i) (by omega) hu_adm hu_neg
      hη_nn hη_sub δ
  have hcoef_le : CA * ((k : ℝ) * (2 * εA)) ≤ 1 / 2 := by
    have hcalc : CA * ((k : ℝ) * (2 * εA)) = (CA * (2 * (k : ℝ)) / M_A) * (1 / 4) := by
      dsimp only [εA]; field_simp [hMA_pos.ne']
    rw [hcalc]
    have hfrac : CA * (2 * (k : ℝ)) / M_A ≤ 1 := by
      rw [div_le_one hMA_pos]
      dsimp only [M_A]; push_cast; nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    linarith
  have hX_half := mul_le_mul_of_nonneg_right hcoef_le hX_nn
  rw [← twJ_zero_zero η u δ]
  linarith [show CA * L ^ 2 * ∑ j ∈ Finset.range k, twJ η u (k - 1) j δ =
    CA * (L ^ 2 * ∑ j ∈ Finset.range k, twJ η u (k - 1) j δ) by ring]

/-! ### Higher-Moment Estimate (Pure Pointwise Young, Zero Hölder) -/

/-- Monotonicity of `twJ` in the exponent $\delta$ when $-u \ge 1$ on $U$. -/
private lemma twJ_mono_delta_of_ge_one {k r j : ℕ} (hjk : r - j ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u U)
    (hu_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x))
    (hu_ge1 : ∀ x ∈ U, 1 ≤ -u x) (hη : ContDiff ℝ 1 η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ U)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    twJ η u r j δ₁ ≤ twJ η u r j δ₂ := by
  have hu_neg : ∀ x ∈ U, u x < 0 := fun x hx ↦ by linarith [hu_ge1 x hx]
  rw [twJ_def, twJ_def]
  refine setIntegral_mono_on (twJ_integrableOn hU hu hu_neg hη hη_supp hη_sub r j δ₁)
    (twJ_integrableOn hU hu hu_neg hη hη_supp hη_sub r j δ₂) (isClosed_tsupport _).measurableSet
    fun x hx ↦ ?_
  have hxU : x ∈ U := hη_sub hx
  have hS : 0 ≤ elemSymmMatrix (r - j) (euclidHessian u x) := by
    by_cases h0 : r - j = 0
    · simp [h0, elemSymmMatrix_zero]
    · exact ((isKAdmissibleMatrix_iff k _).mp (hu_adm x hxU)).2 (r - j) (by omega) hjk
  have hrpow := Real.rpow_le_rpow_of_exponent_le (hu_ge1 x hxU) (by linarith :
    δ₁ - (r : ℝ) - (j : ℝ) ≤ δ₂ - (r : ℝ) - (j : ℝ))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (pow_nonneg (hη_nn x) _))
      (pow_nonneg (gradSq_nonneg u x) _)) hS

/-- **Higher-Moment Estimate** for $-u \ge 1$ on $U$: for every $1 \le k \le N$, $s < k$,
$\varepsilon_0 > 0$, and gradient bound $L \ge 0$, setting $\sigma_s = \varepsilon_0 / (2k)^s$,
$$
  \int_{\mathrm{tsupport}\,\eta} \eta^{2s} (-u)^{k - s + \sigma_s} S_s(D^2 u)
  \le C(N, k, s, \varepsilon_0, L) \int_{\mathrm{tsupport}\,\eta} (-u)^{k + \varepsilon_0}.
$$ -/
public theorem higher_moment_estimate_ge_one {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {ε₀ L : ℝ} (hε₀ : 0 < ε₀) (hL : 0 ≤ L) :
    ∀ s : ℕ, s < k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
        ∀ {u η : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u U →
          (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x)) →
          (∀ x ∈ U, 1 ≤ -u x) →
          ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
          HasCompactSupport η → tsupport η ⊆ U →
          (∀ x, gradSq η x ≤ L ^ 2) →
            twJ η u s 0 ((k : ℝ) + ε₀ / ((2 * (k : ℝ)) ^ s)) ≤
              C * ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hsk
    cases s with
    | zero =>
      refine ⟨1, zero_le_one,
        fun {U} hU {u η} hu hu_adm hu_ge1 hη hη_nn hη_supp hη_sub hgrad ↦ ?_⟩
      simp [twJ_zero_zero]
    | succ s₀ =>
      set s : ℕ := s₀ + 1
      have hs1 : 1 ≤ s := Nat.succ_pos s₀
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2k_ge1 : (1 : ℝ) ≤ 2 * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      set σs : ℝ := ε₀ / ((2 * (k : ℝ)) ^ s)
      have hσs_pos : 0 < σs := div_pos hε₀ (pow_pos (by positivity) s)
      obtain ⟨Cs, hCs_nn, hCs⟩ := level_s_upper_bound hs1 hsk hkN ((k : ℝ) + σs)
      have hterm : ∀ r j : ℕ, r ≤ s → j ≤ r → r - j < s → ∃ C : ℝ, 0 ≤ C ∧
          ∀ {U : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U →
            ∀ {u η : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u U →
              (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x)) →
              (∀ x ∈ U, 1 ≤ -u x) →
              ContDiff ℝ 1 η → (∀ x, 0 ≤ η x) →
              HasCompactSupport η → tsupport η ⊆ U →
              (∀ x, gradSq η x ≤ L ^ 2) →
                twJ η u r j ((k : ℝ) + σs) ≤
                  C * ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume := by
        intro r j hrs hjr hdeg
        by_cases hj0 : j = 0
        · subst hj0
          obtain ⟨C0, hC0_nn, h0⟩ := ih r (by omega) (by omega)
          refine ⟨C0, hC0_nn,
            fun {U} hU {u η} hu hu_adm hu_ge1 hη hη_nn hη_supp hη_sub hgrad ↦ ?_⟩
          have hσ_le : σs ≤ ε₀ / ((2 * (k : ℝ)) ^ r) := by
            dsimp only [σs]
            exact div_le_div_of_nonneg_left hε₀.le (pow_pos (by positivity) r)
              (pow_le_pow_right₀ h2k_ge1 (by omega))
          have hmono := twJ_mono_delta_of_ge_one (k := k) (r := r) (j := 0) (by omega) hU hu
            hu_adm hu_ge1 hη hη_nn hη_supp hη_sub
            (δ₁ := (k : ℝ) + σs) (δ₂ := (k : ℝ) + ε₀ / ((2 * (k : ℝ)) ^ r)) (by linarith)
          exact hmono.trans (h0 hU hu hu_adm hu_ge1 hη hη_nn hη_supp hη_sub hgrad)
        · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
          set s' : ℕ := r - j
          set d : ℕ := k - s'
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
          have hkr_pos : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          set τ : ℝ := min (σs / (2 * (k : ℝ))) ((k : ℝ) / 2)
          have hτ_pos : 0 < τ := lt_min (div_pos hσs_pos (by positivity)) (by positivity)
          have hτ_le1 : τ ≤ σs / (2 * (k : ℝ)) := min_le_left _ _
          set δ₁ : ℝ := (k : ℝ) - τ
          have hδ₁_lt : δ₁ < (k : ℝ) := by linarith
          set δ₂ : ℝ := (k : ℝ) + ((d : ℝ) / ((k - r : ℕ) : ℝ)) * σs +
            ((j : ℝ) / ((k - r : ℕ) : ℝ)) * τ
          have hδ₂_le : δ₂ ≤ (k : ℝ) + ε₀ / ((2 * (k : ℝ)) ^ s') := by
            have hd_le : (d : ℝ) / ((k - r : ℕ) : ℝ) ≤ (k : ℝ) := by
              rw [div_le_iff₀ hkr_pos]
              have h1 : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show d ≤ k by omega)
              have h2 : (1 : ℝ) ≤ ((k - r : ℕ) : ℝ) := by
                exact_mod_cast (show 1 ≤ k - r by omega)
              nlinarith
            have hj_le : (j : ℝ) / ((k - r : ℕ) : ℝ) ≤ (k : ℝ) := by
              rw [div_le_iff₀ hkr_pos]
              have h1 : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show j ≤ k by omega)
              have h2 : (1 : ℝ) ≤ ((k - r : ℕ) : ℝ) := by
                exact_mod_cast (show 1 ≤ k - r by omega)
              nlinarith
            have hterm2 : ((j : ℝ) / ((k - r : ℕ) : ℝ)) * τ ≤ σs / 2 := by
              have hmul := mul_le_mul hj_le hτ_le1 hτ_pos.le hk_pos.le
              have hsimp : (k : ℝ) * (σs / (2 * (k : ℝ))) = σs / 2 := by
                field_simp [hk_pos.ne']
              linarith
            have hσ'_ge : 2 * (k : ℝ) * σs ≤ ε₀ / ((2 * (k : ℝ)) ^ s') := by
              have hs_pow : (2 * (k : ℝ)) ^ s = (2 * (k : ℝ)) ^ s₀ * (2 * (k : ℝ)) := by
                dsimp only [s]; rw [pow_succ]
              have hle_pow : (2 * (k : ℝ)) ^ s' ≤ (2 * (k : ℝ)) ^ s₀ :=
                pow_le_pow_right₀ h2k_ge1 (by omega)
              have h1 : 2 * (k : ℝ) * σs = ε₀ / ((2 * (k : ℝ)) ^ s₀) := by
                dsimp only [σs]; rw [hs_pow]
                have hp0 : (2 * (k : ℝ)) ^ s₀ ≠ 0 := (pow_pos (by positivity) s₀).ne'
                field_simp [hp0, hk_pos.ne']
              rw [h1]
              exact div_le_div_of_nonneg_left hε₀.le (pow_pos (by positivity) s') hle_pow
            have hterm1 : ((d : ℝ) / ((k - r : ℕ) : ℝ)) * σs ≤ (k : ℝ) * σs :=
              mul_le_mul_of_nonneg_right hd_le hσs_pos.le
            have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            dsimp only [δ₂]
            nlinarith
          obtain ⟨CMC, hCMC_nn, hMC⟩ := master_caccioppoli_estimate hk1 hkN hδ₁_lt
          obtain ⟨Csub, hCsub_nn, hsub⟩ := ih s' hdeg (by omega)
          refine ⟨CMC * L ^ (2 * k) + Csub, by positivity, ?_⟩
          intro U hU u η hu hu_adm hu_ge1 hη hη_nn hη_supp hη_sub hgrad
          have hu_neg : ∀ x ∈ U, u x < 0 := fun x hx ↦ by linarith [hu_ge1 x hx]
          have hy := young_interp_twJ hj1 hjr (by omega : r < k) hU hu hu_adm hu_neg
            hη hη_nn hη_supp hη_sub δ₁ δ₂ one_pos
          have hmid : δ₁ * ((j : ℝ) / (d : ℝ)) + δ₂ * (((k - r : ℕ) : ℝ) / (d : ℝ)) =
              (k : ℝ) + σs := by
            have hsum : (j : ℝ) + ((k - r : ℕ) : ℝ) = (d : ℝ) := by
              exact_mod_cast (by omega : j + (k - r) = d)
            dsimp only [δ₁, δ₂]
            field_simp [hd_pos.ne', hkr_pos.ne']
            nlinarith
          rw [hmid, Real.one_rpow, Real.one_rpow, one_mul, one_mul] at hy
          have hmc1 := hMC hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL hgrad
          have hsingle : twJ η u k d δ₁ ≤ ∑ i ∈ Finset.range (k + 1), twJ η u k i δ₁ :=
            Finset.single_le_sum (fun i _ ↦ twJ_nonneg (k := k) (r := k) (j := i) (by omega) hu_adm
              hu_neg hη_nn hη_sub δ₁) (Finset.mem_range.mpr (by omega))
          have h00_mono : ∫ x in tsupport η, (-u x) ^ δ₁ ∂volume ≤
              ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume := by
            rw [← twJ_zero_zero η u δ₁, ← twJ_zero_zero η u ((k : ℝ) + ε₀)]
            exact twJ_mono_delta_of_ge_one (k := k) (r := 0) (j := 0) (by omega) hU hu hu_adm
              hu_ge1 hη hη_nn hη_supp hη_sub (by linarith)
          have hfirst : twJ η u k d δ₁ ≤
              CMC * L ^ (2 * k) * ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume :=
            hsingle.trans (hmc1.trans (mul_le_mul_of_nonneg_left h00_mono (by positivity)))
          have hsecond : twJ η u s' 0 δ₂ ≤
              Csub * ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume :=
            (twJ_mono_delta_of_ge_one (k := k) (r := s') (j := 0) (by omega) hU hu hu_adm hu_ge1
              hη hη_nn hη_supp hη_sub hδ₂_le).trans
              (hsub hU hu hu_adm hu_ge1 hη hη_nn hη_supp hη_sub hgrad)
          linarith
      choose C1 hC1_nn hC1 using fun j (hj : j ∈ Finset.Icc 1 s) ↦
        hterm s j le_rfl (Finset.mem_Icc.mp hj).2 (by have := (Finset.mem_Icc.mp hj).1; omega)
      choose C2 hC2_nn hC2 using fun j (hj : j ∈ Finset.range s) ↦
        hterm (s - 1) j (Nat.sub_le s 1) (by have := Finset.mem_range.mp hj; omega) (by omega)
      set S1 : ℝ := ∑ j ∈ (Finset.Icc 1 s).attach, C1 j.1 j.2
      set S2 : ℝ := ∑ j ∈ (Finset.range s).attach, C2 j.1 j.2
      have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun j _ ↦ hC1_nn j.1 j.2
      have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun j _ ↦ hC2_nn j.1 j.2
      refine ⟨Cs * (S1 + L ^ 2 * S2), by positivity, ?_⟩
      intro U hU u η hu hu_adm hu_ge1 hη hη_nn hη_supp hη_sub hgrad
      have hu_neg : ∀ x ∈ U, u x < 0 := fun x hx ↦ by linarith [hu_ge1 x hx]
      have hlev := hCs hU hu hu_adm hu_neg hη hη_nn hη_supp hη_sub hL hgrad
      have hsum1 : ∑ j ∈ Finset.Icc 1 s, twJ η u s j ((k : ℝ) + σs) ≤
          S1 * ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume := by
        calc ∑ j ∈ Finset.Icc 1 s, twJ η u s j ((k : ℝ) + σs)
            = ∑ j ∈ (Finset.Icc 1 s).attach, twJ η u s j.1 ((k : ℝ) + σs) :=
              (Finset.sum_attach _ _).symm
          _ ≤ ∑ j ∈ (Finset.Icc 1 s).attach,
                C1 j.1 j.2 * ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume :=
              Finset.sum_le_sum fun j _ ↦
                hC1 j.1 j.2 hU hu hu_adm hu_ge1 hη hη_nn hη_supp hη_sub hgrad
          _ = S1 * ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume :=
              (Finset.sum_mul _ _ _).symm
      have hsum2 : ∑ j ∈ Finset.range s, twJ η u (s - 1) j ((k : ℝ) + σs) ≤
          S2 * ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume := by
        calc ∑ j ∈ Finset.range s, twJ η u (s - 1) j ((k : ℝ) + σs)
            = ∑ j ∈ (Finset.range s).attach, twJ η u (s - 1) j.1 ((k : ℝ) + σs) :=
              (Finset.sum_attach _ _).symm
          _ ≤ ∑ j ∈ (Finset.range s).attach,
                C2 j.1 j.2 * ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume :=
              Finset.sum_le_sum fun j _ ↦
                hC2 j.1 j.2 hU hu hu_adm hu_ge1 hη hη_nn hη_supp hη_sub hgrad
          _ = S2 * ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume :=
              (Finset.sum_mul _ _ _).symm
      have hcomb : (∑ j ∈ Finset.Icc 1 s, twJ η u s j ((k : ℝ) + σs)) +
          L ^ 2 * ∑ j ∈ Finset.range s, twJ η u (s - 1) j ((k : ℝ) + σs) ≤
          (S1 + L ^ 2 * S2) * ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume := by
        have hmul2 := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg L)
        linarith
      calc twJ η u s 0 ((k : ℝ) + σs)
          ≤ Cs * ((∑ j ∈ Finset.Icc 1 s, twJ η u s j ((k : ℝ) + σs)) +
              L ^ 2 * ∑ j ∈ Finset.range s, twJ η u (s - 1) j ((k : ℝ) + σs)) := hlev
        _ ≤ Cs * ((S1 + L ^ 2 * S2) *
              ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume) :=
            mul_le_mul_of_nonneg_left hcomb hCs_nn
        _ = Cs * (S1 + L ^ 2 * S2) *
              ∫ x in tsupport η, (-u x) ^ ((k : ℝ) + ε₀) ∂volume := by ring

end Caccioppoli

end TauCeti.PDE
