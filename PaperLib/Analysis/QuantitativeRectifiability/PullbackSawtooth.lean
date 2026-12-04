module

public import PaperLib.Analysis.QuantitativeRectifiability.HeatGraph

/-!
# Dahlberg–Kenig–Stein Pullback Sawtooth $L^2$ Estimate

This module proves the main Dahlberg–Kenig–Stein (DKS) boundary $L^2$ estimates
(`MeasureTheory.dks_sawtooth_l2_bound` and `MeasureTheory.dks_sawtooth_l2_bound_pullback`) for
harmonic functions on the regularized heat-graph domain `MeasureTheory.heatGraphMap`.
-/

open scoped BigOperators NNReal
open MeasureTheory Set Filter Topology

@[expose] public section

namespace MeasureTheory

section DKSPullback

private lemma sq_sum_le_fin_sum_sq {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (f i) ^ 2 := by
  have hnn : (0 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hinner : ∀ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 =
      (n : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j : Fin n, f j) + ∑ j : Fin n, (f j) ^ 2 := fun i ↦ by
    have hpt : ∀ j : Fin n, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 :=
      fun j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 =
      2 * ((n : ℝ) * ∑ i : Fin n, (f i) ^ 2 - (∑ i : Fin n, f i) ^ 2) := by
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [show ∑ i : Fin n, 2 * f i = 2 * ∑ i : Fin n, f i by rw [← Finset.mul_sum]]
    ring
  linarith

private lemma dks_div_pointwise_bound {n : ℕ}
    {s R M_u V uy α B c dαs rCut sCut dsCut : ℝ}
    {gi ui dαi rCutD : Fin n → ℝ}
    {dgik : Fin n → Fin n → ℝ}
    (hR : 0 < R) (hs0 : 0 ≤ s) (hs2R : s ≤ 2 * R)
    (hV_bd : |V| ≤ M_u) (hα0 : (3 / 4 : ℝ) ≤ α) (hα1 : α ≤ (5 / 4 : ℝ))
    (hB_ge : 1 ≤ B) (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (hgi_sum : ∑ k : Fin n, (gi k) ^ 2 ≤ 1)
    (hgi_abs : ∀ k, |gi k| ≤ 1)
    (hr0 : 0 ≤ rCut) (hr1 : rCut ≤ 1)
    (hsCut0 : 0 ≤ sCut) (hsCut1 : sCut ≤ 1)
    (hds_bd : |dsCut| ≤ 3 / (2 * R))
    (hds_zero : s < R → dsCut = 0)
    (hrD_bd : ∀ i, |rCutD i| ≤ 6 / R) :
    let G2 : ℝ := (∑ i : Fin n, (ui i) ^ 2) + uy ^ 2
    let Hsq : ℝ := (∑ j : Fin n, ∑ i : Fin n, (dgik j i) ^ 2) +
      (∑ i : Fin n, (dαi i) ^ 2) + dαs ^ 2
    let ψ : ℝ := rCut * sCut
    let dci : Fin n → ℝ := fun i ↦
      (2 * α * dαi i * B - α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k) / B ^ 2
    let Fi : Fin n → ℝ := fun i ↦ c * (ui i - gi i * uy)
    let Eerr : ℝ := dαs * uy + (∑ i : Fin n, dci i * (ui i - gi i * uy)) -
      c * (∑ i : Fin n, dgik i i) * uy
    2 * s * c * G2 * ψ +
    2 * s * V * Eerr * ψ +
    2 * s * V * ((α * uy) * (rCut * dsCut) + ∑ i : Fin n, Fi i * (rCutD i * sCut)) -
    V ^ 2 * (rCut * dsCut) ≤
      (33 + 132 * (n : ℝ)) * M_u ^ 2 * (s * Hsq) +
      586 * (s * G2) + (n : ℝ) / R * V ^ 2 +
      (if R ≤ s then (11 / R) * V ^ 2 else 0) := by
  intro G2 Hsq ψ dci Fi Eerr
  have hG2_nn : 0 ≤ G2 := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hH_nn : 0 ≤ Hsq :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)
  have huy_sq : uy ^ 2 ≤ G2 := by
    dsimp only [G2]; linarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg (ui i)]
  have hB_pos : 0 < B := by linarith
  have hψ_nn : 0 ≤ ψ := mul_nonneg hr0 hsCut0
  have hψ_le : ψ ≤ 1 := by
    calc rCut * sCut ≤ 1 * 1 := mul_le_mul hr1 hsCut1 hsCut0 zero_le_one
      _ = 1 := one_mul 1
  have hV_sq : V ^ 2 ≤ M_u ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hV_bd 2
  have hT1 : 2 * s * c * G2 * ψ ≤ 4 * (s * G2) := by
    have h1 : c * ψ ≤ 2 := by nlinarith
    nlinarith [mul_nonneg hs0 hG2_nn]
  have hT2 : 2 * s * V * Eerr * ψ ≤
      (33 + 132 * (n : ℝ)) * M_u ^ 2 * (s * Hsq) + 4 * (s * G2) := by
    have hE_p1 : 2 * V * (dαs * uy) ≤ M_u ^ 2 * dαs ^ 2 + G2 := by
      have h1 : 2 * V * (dαs * uy) ≤ V ^ 2 * dαs ^ 2 + uy ^ 2 := by
        nlinarith [sq_nonneg (V * dαs - uy)]
      nlinarith [sq_nonneg dαs]
    have hE_p2 : -(2 * V * (c * (∑ i : Fin n, dgik i i) * uy)) ≤
        4 * (n : ℝ) * M_u ^ 2 * (∑ j : Fin n, ∑ i : Fin n, (dgik j i) ^ 2) + G2 := by
      have h1 : -(2 * V * (c * (∑ i : Fin n, dgik i i) * uy)) ≤
          (V * c * ∑ i : Fin n, dgik i i) ^ 2 + uy ^ 2 := by
        nlinarith [sq_nonneg (V * c * (∑ i : Fin n, dgik i i) + uy)]
      have hsq_sum : (∑ i : Fin n, dgik i i) ^ 2 ≤
          (n : ℝ) * ∑ i : Fin n, (dgik i i) ^ 2 :=
        sq_sum_le_fin_sum_sq (fun i ↦ dgik i i)
      have hdiag : ∑ i : Fin n, (dgik i i) ^ 2 ≤
          ∑ j : Fin n, ∑ i : Fin n, (dgik j i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (dgik i j)) (Finset.mem_univ i)
      have hcsq : c ^ 2 ≤ 4 := by nlinarith
      have hVc : V ^ 2 * c ^ 2 ≤ 4 * M_u ^ 2 := by nlinarith
      have hsum_nn : 0 ≤ (∑ i : Fin n, dgik i i) ^ 2 := sq_nonneg _
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hbd1 : (V * c * ∑ i : Fin n, dgik i i) ^ 2 =
          V ^ 2 * c ^ 2 * (∑ i : Fin n, dgik i i) ^ 2 := by ring
      have hstep : V ^ 2 * c ^ 2 * (∑ i : Fin n, dgik i i) ^ 2 ≤
          4 * (n : ℝ) * M_u ^ 2 * ∑ j : Fin n, ∑ i : Fin n, (dgik j i) ^ 2 := by
        calc V ^ 2 * c ^ 2 * (∑ i : Fin n, dgik i i) ^ 2
            ≤ (4 * M_u ^ 2) * ((n : ℝ) * ∑ j : Fin n, ∑ i : Fin n, (dgik j i) ^ 2) :=
              mul_le_mul hVc (hsq_sum.trans (mul_le_mul_of_nonneg_left hdiag hn_nn)) hsum_nn
                (by positivity)
          _ = 4 * (n : ℝ) * M_u ^ 2 * ∑ j : Fin n, ∑ i : Fin n, (dgik j i) ^ 2 := by ring
      linarith
    have hdci_sq : ∀ i : Fin n, (dci i) ^ 2 ≤
        32 * (dαi i) ^ 2 + 128 * (n : ℝ) * ∑ k : Fin n, (dgik i k) ^ 2 := fun i ↦ by
      have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB_pos
      have hB2_ge : 1 ≤ B ^ 2 := by nlinarith
      have hnum_div : (dci i) ^ 2 ≤
          (2 * α * dαi i * B - α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 / B ^ 2 := by
        dsimp only [dci]
        rw [div_pow, ← pow_mul]
        have hB4_ge : B ^ 2 ≤ B ^ (2 * 2) := pow_le_pow_right₀ hB_ge (by norm_num)
        exact div_le_div_of_nonneg_left (sq_nonneg _) hB2_pos hB4_ge
      have hsplit : (2 * α * dαi i * B - α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 ≤
          2 * (2 * α * dαi i * B) ^ 2 +
          2 * (α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 := by
        set A1 : ℝ := 2 * α * dαi i * B
        set A2 : ℝ := α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k
        nlinarith only [sq_nonneg (A1 + A2)]
      have hp1 : 2 * (2 * α * dαi i * B) ^ 2 / B ^ 2 ≤ 32 * (dαi i) ^ 2 := by
        have heq : 2 * (2 * α * dαi i * B) ^ 2 / B ^ 2 = 8 * α ^ 2 * (dαi i) ^ 2 := by
          field_simp [hB_pos.ne']; ring
        have hα2 : α ^ 2 ≤ 4 := by nlinarith only [hα0, hα1]
        rw [heq]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hsum_gk : (∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 ≤
          4 * (n : ℝ) * ∑ k : Fin n, (dgik i k) ^ 2 := by
        have hcs := sq_sum_le_fin_sum_sq (fun k ↦ 2 * gi k * dgik i k)
        have hle : ∑ k : Fin n, (2 * gi k * dgik i k) ^ 2 ≤
            ∑ k : Fin n, 4 * (dgik i k) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hgk : (gi k) ^ 2 ≤ 1 := by
            rw [← sq_abs]
            simpa using pow_le_pow_left₀ (abs_nonneg _) (hgi_abs k) 2
          calc (2 * gi k * dgik i k) ^ 2
              = (4 * (gi k) ^ 2) * (dgik i k) ^ 2 := by ring
            _ ≤ 4 * (dgik i k) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        rw [← Finset.mul_sum] at hle
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        calc (∑ k : Fin n, 2 * gi k * dgik i k) ^ 2
            ≤ (n : ℝ) * ∑ k : Fin n, (2 * gi k * dgik i k) ^ 2 := hcs
          _ ≤ (n : ℝ) * (4 * ∑ k : Fin n, (dgik i k) ^ 2) :=
              mul_le_mul_of_nonneg_left hle hn_nn
          _ = 4 * (n : ℝ) * ∑ k : Fin n, (dgik i k) ^ 2 := by ring
      have hp2 : 2 * (α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 / B ^ 2 ≤
          128 * (n : ℝ) * ∑ k : Fin n, (dgik i k) ^ 2 := by
        have h1 : 2 * (α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 / B ^ 2 ≤
            2 * (α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 :=
          div_le_self (by positivity) hB2_ge
        have hα4 : α ^ 4 ≤ 16 := by
          have hα2 : α ^ 2 ≤ 4 := by nlinarith only [hα0, hα1]
          calc α ^ 4 = (α ^ 2) ^ 2 := by ring
            _ ≤ 4 ^ 2 := pow_le_pow_left₀ (sq_nonneg α) hα2 2
            _ = 16 := by norm_num
        have heq : 2 * (α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 =
            2 * α ^ 4 * (∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 := by ring
        have hnn : 0 ≤ (∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 := sq_nonneg _
        calc 2 * (α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 / B ^ 2
            ≤ 2 * (α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 := h1
          _ = 2 * α ^ 4 * (∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 := heq
          _ ≤ 32 * (4 * (n : ℝ) * ∑ k : Fin n, (dgik i k) ^ 2) :=
              mul_le_mul (by linarith only [hα4]) hsum_gk hnn (by norm_num)
          _ = 128 * (n : ℝ) * ∑ k : Fin n, (dgik i k) ^ 2 := by ring
      calc (dci i) ^ 2
          ≤ (2 * (2 * α * dαi i * B) ^ 2 +
              2 * (α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k) ^ 2) / B ^ 2 :=
            hnum_div.trans (div_le_div_of_nonneg_right hsplit hB2_pos.le)
        _ = 2 * (2 * α * dαi i * B) ^ 2 / B ^ 2 +
            2 * (α ^ 2 * ∑ k : Fin n, 2 * gi k * dgik i k) ^ 2 / B ^ 2 := add_div _ _ _
        _ ≤ 32 * (dαi i) ^ 2 + 128 * (n : ℝ) * ∑ k : Fin n, (dgik i k) ^ 2 :=
            add_le_add hp1 hp2
    have hE_p3 : 2 * V * (∑ i : Fin n, dci i * (ui i - gi i * uy)) ≤
        M_u ^ 2 * (32 * (∑ i : Fin n, (dαi i) ^ 2) +
          128 * (n : ℝ) * ∑ i : Fin n, ∑ k : Fin n, (dgik i k) ^ 2) + 2 * G2 := by
      have hstep : 2 * V * (∑ i : Fin n, dci i * (ui i - gi i * uy)) ≤
          V ^ 2 * (∑ i : Fin n, (dci i) ^ 2) +
            (2 * (∑ i : Fin n, (ui i) ^ 2) + 2 * (∑ i : Fin n, (gi i) ^ 2) * uy ^ 2) := by
        calc 2 * V * (∑ i : Fin n, dci i * (ui i - gi i * uy))
            = ∑ i : Fin n, 2 * V * (dci i * (ui i - gi i * uy)) := Finset.mul_sum ..
          _ ≤ ∑ i : Fin n, (V ^ 2 * (dci i) ^ 2 + (2 * (ui i) ^ 2 + 2 * (gi i) ^ 2 * uy ^ 2)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h1 : 2 * V * (dci i * (ui i - gi i * uy)) ≤
                  V ^ 2 * (dci i) ^ 2 + (ui i - gi i * uy) ^ 2 := by
                nlinarith only [sq_nonneg (V * dci i - (ui i - gi i * uy))]
              have h2 : (ui i - gi i * uy) ^ 2 ≤ 2 * (ui i) ^ 2 + 2 * (gi i) ^ 2 * uy ^ 2 := by
                nlinarith only [sq_nonneg (ui i + gi i * uy)]
              linarith only [h1, h2]
          _ = V ^ 2 * (∑ i : Fin n, (dci i) ^ 2) +
                (2 * (∑ i : Fin n, (ui i) ^ 2) + 2 * (∑ i : Fin n, (gi i) ^ 2) * uy ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      have hsum_dc : ∑ i : Fin n, (dci i) ^ 2 ≤
          32 * (∑ i : Fin n, (dαi i) ^ 2) +
            128 * (n : ℝ) * ∑ i : Fin n, ∑ k : Fin n, (dgik i k) ^ 2 := by
        calc ∑ i : Fin n, (dci i) ^ 2
            ≤ ∑ i : Fin n, (32 * (dαi i) ^ 2 +
                128 * (n : ℝ) * ∑ k : Fin n, (dgik i k) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hdci_sq i
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hdc_nn : 0 ≤ ∑ i : Fin n, (dci i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hG_part : 2 * (∑ i : Fin n, (ui i) ^ 2) +
          2 * (∑ i : Fin n, (gi i) ^ 2) * uy ^ 2 ≤ 2 * G2 := by
        dsimp only [G2]
        have hgi_uy : (∑ i : Fin n, (gi i) ^ 2) * uy ^ 2 ≤ 1 * uy ^ 2 :=
          mul_le_mul_of_nonneg_right hgi_sum (sq_nonneg uy)
        linarith only [hgi_uy]
      have hV_dc : V ^ 2 * ∑ i : Fin n, (dci i) ^ 2 ≤
          M_u ^ 2 * (32 * (∑ i : Fin n, (dαi i) ^ 2) +
            128 * (n : ℝ) * ∑ i : Fin n, ∑ k : Fin n, (dgik i k) ^ 2) :=
        mul_le_mul hV_sq hsum_dc hdc_nn (sq_nonneg M_u)
      linarith only [hstep, hV_dc, hG_part]
    have h2VE : 2 * V * Eerr ≤ (33 + 132 * (n : ℝ)) * M_u ^ 2 * Hsq + 4 * G2 := by
      have hE_exp : 2 * V * Eerr =
          2 * V * (dαs * uy) +
          2 * V * (∑ i : Fin n, dci i * (ui i - gi i * uy)) +
          -(2 * V * (c * (∑ i : Fin n, dgik i i) * uy)) := by dsimp only [Eerr]; ring
      rw [hE_exp]
      have hnn1 : 0 ≤ ∑ j : Fin n, ∑ i : Fin n, (dgik j i) ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hnn2 : 0 ≤ ∑ i : Fin n, (dαi i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hnn3 : 0 ≤ dαs ^ 2 := sq_nonneg _
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hM_nn : 0 ≤ M_u ^ 2 := sq_nonneg M_u
      have h1 : M_u ^ 2 * dαs ^ 2 ≤ (33 + 132 * (n : ℝ)) * M_u ^ 2 * dαs ^ 2 :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM_nn (by linarith only [hn_nn])) hnn3
      have h2 : 32 * M_u ^ 2 * ∑ i : Fin n, (dαi i) ^ 2 ≤
          (33 + 132 * (n : ℝ)) * M_u ^ 2 * ∑ i : Fin n, (dαi i) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hn_nn]) hM_nn) hnn2
      have h3 : 132 * (n : ℝ) * M_u ^ 2 * ∑ j : Fin n, ∑ i : Fin n, (dgik j i) ^ 2 ≤
          (33 + 132 * (n : ℝ)) * M_u ^ 2 * ∑ j : Fin n, ∑ i : Fin n, (dgik j i) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hn_nn]) hM_nn) hnn1
      dsimp only [Hsq]
      have hsum_le := add_le_add (add_le_add hE_p1 hE_p3) hE_p2
      linarith only [hsum_le, h1, h2, h3]
    have hRHS_nn : 0 ≤ (33 + 132 * (n : ℝ)) * M_u ^ 2 * Hsq + 4 * G2 := by positivity
    calc 2 * s * V * Eerr * ψ
        = s * ψ * (2 * V * Eerr) := by ring
      _ ≤ s * ψ * ((33 + 132 * (n : ℝ)) * M_u ^ 2 * Hsq + 4 * G2) :=
          mul_le_mul_of_nonneg_left h2VE (mul_nonneg hs0 hψ_nn)
      _ ≤ s * 1 * ((33 + 132 * (n : ℝ)) * M_u ^ 2 * Hsq + 4 * G2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ_le hs0) hRHS_nn
      _ = (33 + 132 * (n : ℝ)) * M_u ^ 2 * (s * Hsq) + 4 * (s * G2) := by ring
  have hT34_s : 2 * s * V * ((α * uy) * (rCut * dsCut)) - V ^ 2 * (rCut * dsCut) ≤
      2 * (s * G2) + (if R ≤ s then (11 / R) * V ^ 2 else 0) := by
    by_cases hRs : R ≤ s
    · simp only [hRs, ↓reduceIte]
      have hrcds : |rCut * dsCut| ≤ 3 / (2 * R) := by
        rw [abs_mul, abs_of_nonneg hr0]
        calc rCut * |dsCut| ≤ 1 * (3 / (2 * R)) :=
              mul_le_mul hr1 hds_bd (abs_nonneg _) zero_le_one
          _ = 3 / (2 * R) := one_mul _
      have hp4 : -(V ^ 2 * (rCut * dsCut)) ≤ (2 / R) * V ^ 2 := by
        have h1 : -(rCut * dsCut) ≤ 3 / (2 * R) := neg_le.mp ((abs_le.mp hrcds).1)
        have h2 : 3 / (2 * R) ≤ 2 / R := by
          rw [div_le_div_iff₀ (by positivity) hR]; linarith only [hR]
        calc -(V ^ 2 * (rCut * dsCut)) = -(rCut * dsCut) * V ^ 2 := by ring
          _ ≤ (2 / R) * V ^ 2 := mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg V)
      have hp3 : 2 * s * V * ((α * uy) * (rCut * dsCut)) ≤ (9 / R) * V ^ 2 + 2 * (s * G2) := by
        have hα2 : |α| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hα0, hα1]
        have hprod : 2 * s * V * ((α * uy) * (rCut * dsCut)) ≤
            (6 * s / R) * (|V| * |uy|) := by
          calc 2 * s * V * ((α * uy) * (rCut * dsCut))
              ≤ |2 * s * V * ((α * uy) * (rCut * dsCut))| := le_abs_self _
            _ = 2 * s * |V| * (|α| * |uy| * |rCut * dsCut|) := by
                rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hs0]
            _ ≤ 2 * s * |V| * (2 * |uy| * (3 / (2 * R))) := by gcongr
            _ = (6 * s / R) * (|V| * |uy|) := by field_simp [hR.ne']; ring
        have ham : 6 * s * (|V| * |uy|) ≤ 9 * V ^ 2 + s ^ 2 * uy ^ 2 := by
          have h := sq_nonneg (3 * |V| - s * |uy|)
          rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at h; linarith only [h]
        have hs2 : s ^ 2 * uy ^ 2 / R ≤ 2 * (s * G2) := by
          have hsR : s / R ≤ 2 := (div_le_iff₀ hR).mpr hs2R
          calc s ^ 2 * uy ^ 2 / R = (s / R) * (s * uy ^ 2) := by ring
            _ ≤ 2 * (s * G2) :=
                mul_le_mul hsR (mul_le_mul_of_nonneg_left huy_sq hs0)
                  (mul_nonneg hs0 (sq_nonneg uy)) (by norm_num)
        have hdiv_am : (6 * s / R) * (|V| * |uy|) ≤ (9 / R) * V ^ 2 + s ^ 2 * uy ^ 2 / R := by
          calc (6 * s / R) * (|V| * |uy|) = (6 * s * (|V| * |uy|)) / R := by ring
            _ ≤ (9 * V ^ 2 + s ^ 2 * uy ^ 2) / R := div_le_div_of_nonneg_right ham hR.le
            _ = (9 / R) * V ^ 2 + s ^ 2 * uy ^ 2 / R := by ring
        linarith only [hprod, hdiv_am, hs2]
      have h11 : (9 / R) * V ^ 2 + (2 / R) * V ^ 2 = (11 / R) * V ^ 2 := by ring
      linarith only [hp3, hp4, h11]
    · simp only [hRs, ↓reduceIte]
      rw [hds_zero (not_le.mp hRs), mul_zero, mul_zero, mul_zero, mul_zero, sub_zero, add_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg hs0 hG2_nn)
  have hT3_lat : 2 * s * V * (∑ i : Fin n, Fi i * (rCutD i * sCut)) ≤
      (n : ℝ) / R * V ^ 2 + 576 * (s * G2) := by
    rw [Finset.mul_sum]
    have hterm_i : ∀ i : Fin n,
        2 * s * V * (Fi i * (rCutD i * sCut)) ≤ (1 / R) * V ^ 2 + 72 * s * (Fi i) ^ 2 := fun i ↦ by
      have hrp_bd : |rCutD i * sCut| ≤ 6 / R := by
        rw [abs_mul, abs_of_nonneg hsCut0]
        calc |rCutD i| * sCut ≤ (6 / R) * 1 :=
              mul_le_mul (hrD_bd i) hsCut1 hsCut0 (by positivity)
          _ = 6 / R := mul_one _
      have h1 : 2 * s * V * (Fi i * (rCutD i * sCut)) ≤ (12 * s / R) * (|V| * |Fi i|) := by
        calc 2 * s * V * (Fi i * (rCutD i * sCut))
            ≤ |2 * s * V * (Fi i * (rCutD i * sCut))| := le_abs_self _
          _ = 2 * s * |V| * (|Fi i| * |rCutD i * sCut|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hs0]
          _ ≤ 2 * s * |V| * (|Fi i| * (6 / R)) := by gcongr
          _ = (12 * s / R) * (|V| * |Fi i|) := by ring
      have ham : 12 * s * (|V| * |Fi i|) ≤ V ^ 2 + 36 * s ^ 2 * (Fi i) ^ 2 := by
        have h := sq_nonneg (|V| - 6 * s * |Fi i|)
        rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at h; linarith only [h]
      have hdiv_am : (12 * s / R) * (|V| * |Fi i|) ≤
          (1 / R) * V ^ 2 + 36 * s ^ 2 * (Fi i) ^ 2 / R := by
        calc (12 * s / R) * (|V| * |Fi i|) = (12 * s * (|V| * |Fi i|)) / R := by ring
          _ ≤ (V ^ 2 + 36 * s ^ 2 * (Fi i) ^ 2) / R := div_le_div_of_nonneg_right ham hR.le
          _ = (1 / R) * V ^ 2 + 36 * s ^ 2 * (Fi i) ^ 2 / R := by ring
      have hs2 : 36 * s ^ 2 * (Fi i) ^ 2 / R ≤ 72 * s * (Fi i) ^ 2 := by
        have hsR : s / R ≤ 2 := (div_le_iff₀ hR).mpr hs2R
        calc 36 * s ^ 2 * (Fi i) ^ 2 / R = (s / R) * (36 * s * (Fi i) ^ 2) := by ring
          _ ≤ 2 * (36 * s * (Fi i) ^ 2) :=
              mul_le_mul_of_nonneg_right hsR
                (mul_nonneg (mul_nonneg (by norm_num) hs0) (sq_nonneg _))
          _ = 72 * s * (Fi i) ^ 2 := by ring
      linarith only [h1, hdiv_am, hs2]
    have hsum_Fi_sq : ∑ i : Fin n, (Fi i) ^ 2 ≤ 8 * G2 := by
      have hcsq : c ^ 2 ≤ 4 := by nlinarith only [hc0, hc2]
      have h1 : ∑ i : Fin n, (Fi i) ^ 2 ≤
          4 * (2 * (∑ i : Fin n, (ui i) ^ 2) + 2 * (∑ i : Fin n, (gi i) ^ 2) * uy ^ 2) := by
        calc ∑ i : Fin n, (Fi i) ^ 2
            ≤ ∑ i : Fin n, 4 * (2 * (ui i) ^ 2 + 2 * (gi i) ^ 2 * uy ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hsq : (ui i - gi i * uy) ^ 2 ≤ 2 * (ui i) ^ 2 + 2 * (gi i) ^ 2 * uy ^ 2 := by
                nlinarith only [sq_nonneg (ui i + gi i * uy)]
              dsimp only [Fi]; rw [mul_pow]
              exact mul_le_mul hcsq hsq (sq_nonneg _) (by norm_num)
          _ = 4 * (2 * (∑ i : Fin n, (ui i) ^ 2) + 2 * (∑ i : Fin n, (gi i) ^ 2) * uy ^ 2) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
                ← Finset.mul_sum]
      have hgi_uy : (∑ i : Fin n, (gi i) ^ 2) * uy ^ 2 ≤ 1 * uy ^ 2 :=
        mul_le_mul_of_nonneg_right hgi_sum (sq_nonneg uy)
      dsimp only [G2]; linarith only [h1, hgi_uy]
    calc ∑ i : Fin n, 2 * s * V * (Fi i * (rCutD i * sCut))
        ≤ ∑ i : Fin n, ((1 / R) * V ^ 2 + 72 * s * (Fi i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm_i i
      _ = (n : ℝ) / R * V ^ 2 + 72 * s * ∑ i : Fin n, (Fi i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ (n : ℝ) / R * V ^ 2 + 576 * (s * G2) := by
          have h72 : 72 * s * ∑ i : Fin n, (Fi i) ^ 2 ≤ 72 * s * (8 * G2) :=
            mul_le_mul_of_nonneg_left hsum_Fi_sq (mul_nonneg (by norm_num) hs0)
          linarith only [h72]
  linarith only [hT1, hT2, hT34_s, hT3_lat]

/-- Dahlberg–Kenig–Stein pullback sawtooth $L^2$ boundary estimate:
for any `L`-Lipschitz graph `A` with `L * √(2 * n) ≤ 1 / 4` and `L ≤ 1 / 4`, and any harmonic
function `u` bounded by `M_u` on `Φ(closedBall x₀ (2R) × [0, 2R])`, the bottom $L^2$ integral is
controlled by the Carleson Hessian error, the area integral of $s|\nabla u|^2$, and the top slice
$L^2$ average. -/
theorem dks_sawtooth_l2_bound (n : ℕ) :
    ∃ C_DKS : ℝ, 0 < C_DKS ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {L R ε₀ M_u : ℝ}
        {A : EuclideanSpace ℝ (Fin n) → ℝ}
        {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
        {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {Du : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {D2u : Fin (n + 1) → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        0 ≤ L → L * √(2 * (n : ℝ)) ≤ 1 / 4 → L ≤ 1 / 4 →
        0 < R → 0 < ε₀ → ε₀ ≤ R → 0 ≤ M_u →
        (∀ x y, |A x - A y| ≤ L * ‖x - y‖) →
        IsHarmonicOn n U u Du D2u →
        (∀ x' ∈ Metric.closedBall x₀ (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
          heatGraphMap n A ε₀ x' s ∈ U) →
        (∀ x' ∈ Metric.closedBall x₀ (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
          |u (heatGraphMap n A ε₀ x' s)| ≤ M_u) →
        ∫ x' in Metric.closedBall x₀ R, (u (heatGraphMap n A ε₀ x' 0)) ^ 2 ≤
          C_DKS * (L ^ 2 * M_u ^ 2 * R ^ n +
            (∫ s in (0 : ℝ)..(2 * R), ∫ x' in Metric.closedBall x₀ (2 * R),
              s * ∑ m : Fin (n + 1), (Du m (heatGraphMap n A ε₀ x' s)) ^ 2) +
            (1 / R) * ∫ s in R..(2 * R), ∫ x' in Metric.closedBall x₀ (2 * R),
              (u (heatGraphMap n A ε₀ x' s)) ^ 2) := by
  obtain ⟨C_carl, hC_carl, hcarl_ball⟩ := heatConv_hessian_carleson_ball n
  let C_DKS : ℝ := max ((33 + 132 * (n : ℝ)) * C_carl) (586 + 32 * (n : ℝ))
  refine ⟨C_DKS, lt_of_lt_of_le (by positivity : (0 : ℝ) < 586 + 32 * (n : ℝ)) (le_max_right _ _),
    ?_⟩
  intro x₀ L R ε₀ M_u A U u Du D2u hL hLn hL14 hR hε₀ hεR hMu hA hu hΦU hMu_bd
  have h2R : (0 : ℝ) ≤ 2 * R := by linarith
  have hlin : HasLinearGrowth A := hasLinearGrowth_of_lipschitz hL hA
  let Bset : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ (2 * R)
  let Iset : Set ℝ := Icc (0 : ℝ) (2 * R)
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin (n + 1)) := heatGraphMap n A ε₀
  let V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦ u (Φ x' s)
  let ui : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun i x' s ↦ Du i.castSucc (Φ x' s)
  let uy : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦ Du (Fin.last n) (Φ x' s)
  let gi : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun i x' s ↦ heatConvDx n A i x' ((s + ε₀) ^ 2)
  let α : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := heatGraphAlpha n A ε₀
  let Bfun : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦ 1 + ∑ k : Fin n, (gi k x' s) ^ 2
  let cfun : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦ (α x' s) ^ 2 / Bfun x' s
  let Fi : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun i x' s ↦ cfun x' s * (ui i x' s - gi i x' s * uy x' s)
  let rCut : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ radCut R (x' - x₀)
  let sCut : ℝ → ℝ := fun s ↦ hermiteCut (s / R)
  let dsCut : ℝ → ℝ := fun s ↦ hermiteCutDeriv (s / R) / R
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦ rCut x' * sCut s
  let dαs : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦
    2 * heatConvDt n A x' ((s + ε₀) ^ 2) +
      4 * (s + ε₀) ^ 2 * heatConvDtt n A x' ((s + ε₀) ^ 2)
  let dαi : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun i x' s ↦ 2 * (s + ε₀) * heatConvDxt n A i x' ((s + ε₀) ^ 2)
  let dgik : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun i k x' s ↦ heatConvDxx n A k i x' ((s + ε₀) ^ 2)
  let dci : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun i x' s ↦
    (2 * α x' s * dαi i x' s * Bfun x' s -
      (α x' s) ^ 2 * ∑ k : Fin n, 2 * gi k x' s * dgik i k x' s) / (Bfun x' s) ^ 2
  let dFi : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun i x' s ↦
    dci i x' s * (ui i x' s - gi i x' s * uy x' s) +
      cfun x' s * ((D2u i.castSucc i.castSucc (Φ x' s) +
        gi i x' s * D2u (Fin.last n) i.castSucc (Φ x' s)) -
        (dgik i i x' s * uy x' s +
          gi i x' s * (D2u i.castSucc (Fin.last n) (Φ x' s) +
            gi i x' s * D2u (Fin.last n) (Fin.last n) (Φ x' s))))
  let dVs : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦ α x' s * uy x' s
  let dVi : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun i x' s ↦ ui i x' s + gi i x' s * uy x' s
  let d2Vs : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦
    dαs x' s * uy x' s + (α x' s) ^ 2 * D2u (Fin.last n) (Fin.last n) (Φ x' s)
  let P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦
    (2 * s * V x' s * dVs x' s - (V x' s) ^ 2) * ψ x' s
  let dPs : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦
    (2 * s * (dVs x' s) ^ 2 + 2 * s * V x' s * d2Vs x' s) * ψ x' s +
      (2 * s * V x' s * dVs x' s - (V x' s) ^ 2) * (rCut x' * dsCut s)
  let Qi : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun i x' s ↦
    2 * s * V x' s * Fi i x' s * ψ x' s
  let dQi : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun i x' s ↦
    (2 * s * (dVi i x' s * Fi i x' s + V x' s * dFi i x' s) * rCut x' +
      2 * s * V x' s * Fi i x' s * radCutPartial R i (x' - x₀)) * sCut s
  let Eerr : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦
    dαs x' s * uy x' s +
      ∑ i : Fin n, dci i x' s * (ui i x' s - gi i x' s * uy x' s) -
      cfun x' s * (∑ i : Fin n, dgik i i x' s) * uy x' s
  let G2 : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' s ↦
    ∑ m : Fin (n + 1), (Du m (Φ x' s)) ^ 2
  -- Basic pointwise bounds on Bfun, α, gi, cfun
  have hB_ge : ∀ x' s, 1 ≤ Bfun x' s := fun x' s ↦ by
    dsimp only [Bfun]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg (gi k x' s)]
  have hB_pos : ∀ x' s, 0 < Bfun x' s := fun x' s ↦ lt_of_lt_of_le zero_lt_one (hB_ge x' s)
  have hgi_le : ∀ i x' (s : ℝ), 0 ≤ s → |gi i x' s| ≤ L := fun i x' s hs ↦
    abs_heatConvDx_le_of_lipschitz hL hA i x' (t := (s + ε₀) ^ 2) (by positivity)
  have hsum_gi_sq : ∀ x' (s : ℝ), 0 ≤ s → ∑ k : Fin n, (gi k x' s) ^ 2 ≤ 1 / 32 := by
    intro x' s hs
    have h1 : ∑ k : Fin n, (gi k x' s) ^ 2 ≤ ∑ _k : Fin n, L ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgi_le k x' s hs) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hsq : (L * √(2 * (n : ℝ))) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hLn 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hα_bd : ∀ x' (s : ℝ), 0 ≤ s → (3 / 4 : ℝ) ≤ α x' s ∧ α x' s ≤ (5 / 4 : ℝ) :=
    fun x' s hs ↦ heatGraphAlpha_bounds hL hLn hA hε₀ hs x'
  have hc_bd : ∀ x' (s : ℝ), 0 ≤ s → 0 ≤ cfun x' s ∧ cfun x' s ≤ 2 := fun x' s hs ↦ by
    have hα0 := (hα_bd x' s hs).1
    have hα1 := (hα_bd x' s hs).2
    have hB1 := hB_ge x' s
    dsimp only [cfun]
    refine ⟨div_nonneg (sq_nonneg _) (hB_pos x' s).le, ?_⟩
    rw [div_le_iff₀ (hB_pos x' s)]
    nlinarith
  -- Step 1: Continuity of all pulled-back fields on Bset ×ˢ Iset
  have hΦ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Φ p.1 p.2) (Bset ×ˢ Iset) :=
    (continuousOn_heatGraphMap hlin hε₀).mono fun p hp ↦ ⟨trivial, hp.2.1⟩
  have hpair_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2))
      (Bset ×ˢ Iset) :=
    (continuous_fst.prodMk ((continuous_snd.add continuous_const).pow 2)).continuousOn
  have hV_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ V p.1 p.2) (Bset ×ˢ Iset) :=
    hu.u_cont.comp hΦ_cont fun p hp ↦ hΦU p.1 hp.1 p.2 hp.2
  have hDu_cont : ∀ m, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Du m (Φ p.1 p.2))
      (Bset ×ˢ Iset) := fun m ↦
    (hu.Du_cont m).comp hΦ_cont fun p hp ↦ hΦU p.1 hp.1 p.2 hp.2
  have hD2u_cont : ∀ k m, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ D2u k m (Φ p.1 p.2)) (Bset ×ˢ Iset) := fun k m ↦
    (hu.D2u_cont k m).comp hΦ_cont fun p hp ↦ hΦU p.1 hp.1 p.2 hp.2
  have hpair_at : ∀ (x : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2)) (x, s) :=
    fun x s ↦ (continuous_fst.prodMk ((continuous_snd.add continuous_const).pow 2)).continuousAt
  have hgi_cont : ∀ i, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gi i p.1 p.2)
      (Bset ×ˢ Iset) := fun i ⟨x, s⟩ ⟨_, hs⟩ ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    have hτ : 0 < s + ε₀ := by linarith [hs.1]
    have ht : 0 < (s + ε₀) ^ 2 := by positivity
    exact ContinuousAt.comp
      (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2))
      (continuousAt_heatConvDx hlin i x ht) (hpair_at x s)
  have hα_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ α p.1 p.2) (Bset ×ˢ Iset) :=
    (continuousOn_heatGraphAlpha hlin hε₀).mono fun p hp ↦ ⟨trivial, hp.2.1⟩
  have hB_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Bfun p.1 p.2)
      (Bset ×ˢ Iset) :=
    continuousOn_const.add (continuousOn_finset_sum' Finset.univ _ _ fun k _ ↦ (hgi_cont k).pow 2)
  have hc_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ cfun p.1 p.2)
      (Bset ×ˢ Iset) :=
    (hα_cont.pow 2).div hB_cont fun p _ ↦ (hB_pos p.1 p.2).ne'
  have hFi_cont : ∀ i, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Fi i p.1 p.2)
      (Bset ×ˢ Iset) := fun i ↦
    hc_cont.mul ((hDu_cont i.castSucc).sub ((hgi_cont i).mul (hDu_cont (Fin.last n))))
  have hdαi_cont : ∀ i, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ dαi i p.1 p.2)
      (Bset ×ˢ Iset) := fun i ⟨x, s⟩ ⟨_, hs⟩ ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    have hτ : 0 < s + ε₀ := by linarith [hs.1]
    have ht : 0 < (s + ε₀) ^ 2 := by positivity
    have h1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ 2 * (p.2 + ε₀)) (x, s) :=
      ((continuous_snd.add continuous_const).const_mul 2).continuousAt
    have h2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        heatConvDxt n A i p.1 ((p.2 + ε₀) ^ 2)) (x, s) := by
      simpa only [Function.comp_def] using ContinuousAt.comp
        (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2))
        (continuousAt_heatConvDxt hlin i x ht) (hpair_at x s)
    exact h1.mul h2
  have hdgik_cont : ∀ i k, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ dgik i k p.1 p.2)
      (Bset ×ˢ Iset) := fun i k ⟨x, s⟩ ⟨_, hs⟩ ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    have hτ : 0 < s + ε₀ := by linarith [hs.1]
    have ht : 0 < (s + ε₀) ^ 2 := by positivity
    exact ContinuousAt.comp
      (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2))
      (continuousAt_heatConvDxx hlin k i x ht) (hpair_at x s)
  have hdαs_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ dαs p.1 p.2)
      (Bset ×ˢ Iset) := fun ⟨x, s⟩ ⟨_, hs⟩ ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    have hτ : 0 < s + ε₀ := by linarith [hs.1]
    have ht : 0 < (s + ε₀) ^ 2 := by positivity
    have h1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        heatConvDt n A p.1 ((p.2 + ε₀) ^ 2)) (x, s) := by
      simpa only [Function.comp_def] using ContinuousAt.comp
        (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2))
        (continuousAt_heatConvDt hlin x ht) (hpair_at x s)
    have h2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        heatConvDtt n A p.1 ((p.2 + ε₀) ^ 2)) (x, s) := by
      simpa only [Function.comp_def] using ContinuousAt.comp
        (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2))
        (continuousAt_heatConvDtt hlin x ht) (hpair_at x s)
    have h3 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ 4 * (p.2 + ε₀) ^ 2) (x, s) :=
      (((continuous_snd.add continuous_const).pow 2).const_mul 4).continuousAt
    exact (h1.const_mul 2).add (h3.mul h2)
  have hdci_cont : ∀ i, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ dci i p.1 p.2)
      (Bset ×ˢ Iset) := fun i ↦
    (((((hα_cont.const_mul 2).mul (hdαi_cont i)).mul hB_cont).sub
      ((hα_cont.pow 2).mul (continuousOn_finset_sum' Finset.univ _ _ fun k _ ↦
        ((hgi_cont k).const_mul 2).mul (hdgik_cont i k)))).div
      (hB_cont.pow 2) fun p _ ↦ pow_ne_zero 2 (hB_pos p.1 p.2).ne')
  have hdFi_cont : ∀ i, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ dFi i p.1 p.2)
      (Bset ×ˢ Iset) := fun i ↦
    ((hdci_cont i).mul ((hDu_cont i.castSucc).sub ((hgi_cont i).mul (hDu_cont (Fin.last n))))).add
      (hc_cont.mul (((hD2u_cont i.castSucc i.castSucc).add
        ((hgi_cont i).mul (hD2u_cont (Fin.last n) i.castSucc))).sub
        (((hdgik_cont i i).mul (hDu_cont (Fin.last n))).add
          ((hgi_cont i).mul ((hD2u_cont i.castSucc (Fin.last n)).add
            ((hgi_cont i).mul (hD2u_cont (Fin.last n) (Fin.last n))))))))
  have hdVs_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ dVs p.1 p.2)
      (Bset ×ˢ Iset) := hα_cont.mul (hDu_cont (Fin.last n))
  have hdVi_cont : ∀ i, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ dVi i p.1 p.2)
      (Bset ×ˢ Iset) := fun i ↦
    (hDu_cont i.castSucc).add ((hgi_cont i).mul (hDu_cont (Fin.last n)))
  have hd2Vs_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ d2Vs p.1 p.2)
      (Bset ×ˢ Iset) :=
    (hdαs_cont.mul (hDu_cont (Fin.last n))).add
      ((hα_cont.pow 2).mul (hD2u_cont (Fin.last n) (Fin.last n)))
  -- Step 2: Vertical derivative of P and horizontal derivative of Q_i everywhere on ℝ^n × Iset
  have hP_deriv : ∀ x' : EuclideanSpace ℝ (Fin n), ∀ s ∈ Iset,
      HasDerivAt (fun τ ↦ P x' τ) (dPs x' s) s := by
    intro x' s hs
    by_cases hx : x' ∈ Bset
    · have hτ : 0 < s + ε₀ := by linarith [hs.1]
      have hU_pt : Φ x' s ∈ U := hΦU x' hx s hs
      have hVd : HasDerivAt (fun τ ↦ V x' τ) (dVs x' s) s :=
        hasDerivAt_comp_heatGraphMap_s hlin hτ x' (hu.u_deriv _ hU_pt)
      have huyd : HasDerivAt (fun τ ↦ uy x' τ)
          (α x' s * D2u (Fin.last n) (Fin.last n) (Φ x' s)) s :=
        hasDerivAt_comp_heatGraphMap_s hlin hτ x' (hu.Du_deriv (Fin.last n) _ hU_pt)
      have hdVsd : HasDerivAt (fun τ ↦ dVs x' τ) (d2Vs x' s) s := by
        have h1 := (hasDerivAt_heatGraphAlpha_s hlin hτ x').fun_mul huyd
        convert h1 using 1; dsimp only [d2Vs, dαs]; ring
      have hsCutd : HasDerivAt sCut (dsCut s) s := by
        have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / R) (1 / R) s := (hasDerivAt_id' s).div_const R
        simpa only [Function.comp_def, sCut, dsCut, mul_one_div] using
          (hasDerivAt_hermiteCut (s / R)).comp s hdiv
      have hψd : HasDerivAt (fun τ ↦ ψ x' τ) (rCut x' * dsCut s) s := hsCutd.const_mul (rCut x')
      have hbr : HasDerivAt (fun τ ↦ 2 * τ * V x' τ * dVs x' τ - (V x' τ) ^ 2)
          (2 * s * (dVs x' s) ^ 2 + 2 * s * V x' s * d2Vs x' s) s := by
        have ht1 : HasDerivAt (fun τ ↦ 2 * τ * V x' τ) (2 * V x' s + 2 * s * dVs x' s) s := by
          convert (((hasDerivAt_id' s).const_mul 2).fun_mul hVd) using 1; ring
        have ht2 : HasDerivAt (fun τ ↦ 2 * τ * V x' τ * dVs x' τ)
            ((2 * V x' s + 2 * s * dVs x' s) * dVs x' s + 2 * s * V x' s * d2Vs x' s) s :=
          ht1.fun_mul hdVsd
        have ht3 : HasDerivAt (fun τ ↦ (V x' τ) ^ 2) (2 * V x' s * dVs x' s) s := by
          convert hVd.fun_pow 2 using 1; ring
        convert ht2.sub ht3 using 1; ring
      exact hbr.fun_mul hψd
    · have hge : (3 / 2 : ℝ) * R ≤ ‖x' - x₀‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx; push Not at hx; linarith
      have hr0 : rCut x' = 0 := radCut_of_norm_ge hR hge
      have hP0 : (fun τ ↦ P x' τ) = fun _ ↦ (0 : ℝ) := by
        ext τ; dsimp only [P, ψ]; rw [hr0, zero_mul, mul_zero]
      have hdP0 : dPs x' s = 0 := by
        dsimp only [dPs, ψ]; rw [hr0]; ring
      rw [hP0, hdP0]
      exact hasDerivAt_const s (0 : ℝ)
  have hQ_deriv : ∀ i : Fin n, ∀ s ∈ Iset, ∀ x' : EuclideanSpace ℝ (Fin n),
      HasDerivAt (fun t : ℝ ↦ Qi i (x' + t • EuclideanSpace.single i (1 : ℝ)) s)
        (dQi i x' s) 0 := by
    intro i s hs x'
    by_cases hx : ‖x' - x₀‖ < 2 * R
    · have hxB : x' ∈ Bset := Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)
      have hτ : 0 < s + ε₀ := by linarith [hs.1]
      have hU_pt : Φ x' s ∈ U := hΦU x' hxB s hs
      have hVd : HasDerivAt (fun t : ℝ ↦ V (x' + t • EuclideanSpace.single i (1 : ℝ)) s)
          (dVi i x' s) 0 :=
        hasDerivAt_comp_heatGraphMap_coord hlin i hτ x' (hu.u_deriv _ hU_pt)
      have huid : HasDerivAt (fun t : ℝ ↦ ui i (x' + t • EuclideanSpace.single i (1 : ℝ)) s)
          (D2u i.castSucc i.castSucc (Φ x' s) +
            gi i x' s * D2u (Fin.last n) i.castSucc (Φ x' s)) 0 :=
        hasDerivAt_comp_heatGraphMap_coord hlin i hτ x' (hu.Du_deriv i.castSucc _ hU_pt)
      have huyd : HasDerivAt (fun t : ℝ ↦ uy (x' + t • EuclideanSpace.single i (1 : ℝ)) s)
          (D2u i.castSucc (Fin.last n) (Φ x' s) +
            gi i x' s * D2u (Fin.last n) (Fin.last n) (Φ x' s)) 0 :=
        hasDerivAt_comp_heatGraphMap_coord hlin i hτ x' (hu.Du_deriv (Fin.last n) _ hU_pt)
      have hgid : ∀ k : Fin n,
          HasDerivAt (fun t : ℝ ↦ gi k (x' + t • EuclideanSpace.single i (1 : ℝ)) s)
            (dgik i k x' s) 0 :=
        fun k ↦ hasDerivAt_heatConvDx_coord hlin k i x' (t := (s + ε₀) ^ 2) (by positivity)
      have hαd : HasDerivAt (fun t : ℝ ↦ α (x' + t • EuclideanSpace.single i (1 : ℝ)) s)
          (dαi i x' s) 0 :=
        hasDerivAt_heatGraphAlpha_coord hlin i hτ x'
      have hBd : HasDerivAt (fun t : ℝ ↦ Bfun (x' + t • EuclideanSpace.single i (1 : ℝ)) s)
          (∑ k : Fin n, 2 * gi k x' s * dgik i k x' s) 0 := by
        have hsum : HasDerivAt
            (fun t : ℝ ↦ ∑ k : Fin n, (gi k (x' + t • EuclideanSpace.single i (1 : ℝ)) s) ^ 2)
            (∑ k : Fin n, 2 * gi k x' s * dgik i k x' s) 0 := by
          simpa using HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ by
            convert (hgid k).fun_pow 2 using 1; simp [zero_smul, add_zero]
        simpa only [Bfun] using hsum.const_add 1
      have hcd : HasDerivAt (fun t : ℝ ↦ cfun (x' + t • EuclideanSpace.single i (1 : ℝ)) s)
          (dci i x' s) 0 := by
        have hnum : HasDerivAt (fun t : ℝ ↦ (α (x' + t • EuclideanSpace.single i (1 : ℝ)) s) ^ 2)
            (2 * α x' s * dαi i x' s) 0 := by
          convert hαd.fun_pow 2 using 1; simp [zero_smul, add_zero]
        have hdiv := hnum.fun_div hBd (by simpa [zero_smul, add_zero] using (hB_pos x' s).ne')
        simpa only [cfun, dci, zero_smul, add_zero] using hdiv
      have hFid : HasDerivAt (fun t : ℝ ↦ Fi i (x' + t • EuclideanSpace.single i (1 : ℝ)) s)
          (dFi i x' s) 0 := by
        have hprod := (hgid i).fun_mul huyd
        have hdiff := huid.fun_sub hprod
        have hmul := hcd.fun_mul hdiff
        simpa only [Fi, dFi, zero_smul, add_zero] using hmul
      have hrCutd : HasDerivAt (fun t : ℝ ↦ rCut (x' + t • EuclideanSpace.single i (1 : ℝ)))
          (radCutPartial R i (x' - x₀)) 0 := by
        have h0 := hasDerivAt_radCut_coord (R := R) (x' - x₀) i
        refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only [rCut]; congr 1; abel
      have hVFd : HasDerivAt (fun t : ℝ ↦ 2 * s * V (x' + t • EuclideanSpace.single i (1 : ℝ)) s *
            Fi i (x' + t • EuclideanSpace.single i (1 : ℝ)) s)
          (2 * s * (dVi i x' s * Fi i x' s + V x' s * dFi i x' s)) 0 := by
        have h1 := ((hVd.const_mul (2 * s)).fun_mul hFid)
        convert h1 using 1; simp [zero_smul, add_zero]; ring
      have hQ1 := (hVFd.fun_mul hrCutd).mul_const (sCut s)
      convert hQ1 using 1
      · ext t; dsimp only [Qi, ψ]; ring
      · simp [dQi, zero_smul, add_zero]
    · push Not at hx
      have hge : (3 / 2 : ℝ) * R < ‖x' - x₀‖ := by linarith
      have hr0 : rCut x' = 0 := radCut_of_norm_ge hR hge.le
      have hrp0 : radCutPartial R i (x' - x₀) = 0 := radCutPartial_of_norm_gt hR i hge
      have hd0 : dQi i x' s = 0 := by
        dsimp only [dQi]; rw [hr0, hrp0]; ring
      rw [hd0]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < R / 2 by positivity)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hnorm : (3 / 2 : ℝ) * R ≤ ‖(x' + t • EuclideanSpace.single i 1) - x₀‖ := by
        have htri : ‖x' - x₀‖ - ‖t • EuclideanSpace.single i (1 : ℝ)‖ ≤
            ‖(x' + t • EuclideanSpace.single i 1) - x₀‖ := by
          have h := norm_sub_norm_le (x' - x₀) (-(t • EuclideanSpace.single i (1 : ℝ)))
          rw [norm_neg] at h
          have heq : (x' - x₀) - -(t • EuclideanSpace.single i (1 : ℝ)) =
              (x' + t • EuclideanSpace.single i 1) - x₀ := by abel
          rw [heq] at h
          exact h
        rw [norm_smul, Real.norm_eq_abs, norm_single_one, mul_one] at htri
        linarith
      dsimp only [Qi, ψ, rCut]
      rw [radCut_of_norm_ge hR hnorm, zero_mul, mul_zero]
  -- Step 3: Exact pointwise divergence identity on Bset ×ˢ Iset
  have hdiv_id : ∀ x' ∈ Bset, ∀ s ∈ Iset,
      dPs x' s + ∑ i : Fin n, dQi i x' s =
        2 * s * cfun x' s * G2 x' s * ψ x' s +
        2 * s * V x' s * Eerr x' s * ψ x' s +
        2 * s * V x' s * (dVs x' s * (rCut x' * dsCut s) +
          ∑ i : Fin n, Fi i x' s * (radCutPartial R i (x' - x₀) * sCut s)) -
        (V x' s) ^ 2 * (rCut x' * dsCut s) := by
    intro x' hx' s hs
    have hU_pt : Φ x' s ∈ U := hΦU x' hx' s hs
    have hharm : ∑ i : Fin n, D2u i.castSucc i.castSucc (Φ x' s) +
        D2u (Fin.last n) (Fin.last n) (Φ x' s) = 0 := by
      simpa only [Fin.sum_univ_castSucc] using hu.harmonic _ hU_pt
    have hsum_dFi : d2Vs x' s + ∑ i : Fin n, dFi i x' s = Eerr x' s := by
      have hterm : ∀ i : Fin n, dFi i x' s =
          dci i x' s * (ui i x' s - gi i x' s * uy x' s) -
            cfun x' s * dgik i i x' s * uy x' s +
            cfun x' s * D2u i.castSucc i.castSucc (Φ x' s) -
            cfun x' s * (gi i x' s) ^ 2 * D2u (Fin.last n) (Fin.last n) (Φ x' s) := fun i ↦ by
        have hsym := hu.D2u_symm (Fin.last n) i.castSucc _ hU_pt
        dsimp only [dFi]; rw [hsym]; ring
      simp_rw [hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      have hcancel : (α x' s) ^ 2 * D2u (Fin.last n) (Fin.last n) (Φ x' s) +
          cfun x' s * (∑ i : Fin n, D2u i.castSucc i.castSucc (Φ x' s)) -
          cfun x' s * (∑ i : Fin n, (gi i x' s) ^ 2) *
            D2u (Fin.last n) (Fin.last n) (Φ x' s) = 0 := by
        have hsum_ii : ∑ i : Fin n, D2u i.castSucc i.castSucc (Φ x' s) =
            -D2u (Fin.last n) (Fin.last n) (Φ x' s) := by linarith
        rw [hsum_ii]
        have hBne : Bfun x' s ≠ 0 := (hB_pos x' s).ne'
        have hBc : cfun x' s * Bfun x' s = (α x' s) ^ 2 := div_mul_cancel₀ _ hBne
        dsimp only [Bfun] at hBc
        linear_combination -D2u (Fin.last n) (Fin.last n) (Φ x' s) * hBc
      dsimp only [d2Vs, Eerr]
      linear_combination hcancel
    have hsum_quad : (dVs x' s) ^ 2 + ∑ i : Fin n, dVi i x' s * Fi i x' s =
        cfun x' s * G2 x' s := by
      have hq : ∀ i : Fin n, dVi i x' s * Fi i x' s =
          cfun x' s * (ui i x' s) ^ 2 - cfun x' s * (gi i x' s) ^ 2 * (uy x' s) ^ 2 := fun i ↦ by
        dsimp only [dVi, Fi]; ring
      simp_rw [hq]
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hG2_eq : G2 x' s = (∑ i : Fin n, (ui i x' s) ^ 2) + (uy x' s) ^ 2 := by
        dsimp only [G2, ui, uy]; exact Fin.sum_univ_castSucc _
      rw [hG2_eq]
      have hBne : Bfun x' s ≠ 0 := (hB_pos x' s).ne'
      have hBc : cfun x' s * Bfun x' s = (α x' s) ^ 2 := div_mul_cancel₀ _ hBne
      dsimp only [dVs, Bfun] at hBc ⊢
      linear_combination -(uy x' s) ^ 2 * hBc
    have hsum_dQi : ∑ i : Fin n, dQi i x' s =
        2 * s * (∑ i : Fin n, dVi i x' s * Fi i x' s) * ψ x' s +
        2 * s * V x' s * (∑ i : Fin n, dFi i x' s) * ψ x' s +
        2 * s * V x' s * (∑ i : Fin n, Fi i x' s * (radCutPartial R i (x' - x₀) * sCut s)) := by
      have hexp : ∀ i : Fin n, dQi i x' s =
          2 * s * (dVi i x' s * Fi i x' s) * ψ x' s +
          2 * s * V x' s * dFi i x' s * ψ x' s +
          2 * s * V x' s * (Fi i x' s * (radCutPartial R i (x' - x₀) * sCut s)) := fun i ↦ by
        dsimp only [dQi, ψ]; ring
      simp_rw [hexp]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum_dQi]
    dsimp only [dPs]
    linear_combination 2 * s * ψ x' s * hsum_quad + 2 * s * V x' s * ψ x' s * hsum_dFi
  -- Step 4: Pointwise upper bound on dPs + ∑ dQi on Bset ×ˢ Iset
  have hdiv_le : ∀ x' ∈ Bset, ∀ s ∈ Iset,
      dPs x' s + ∑ i : Fin n, dQi i x' s ≤
        (33 + 132 * (n : ℝ)) * M_u ^ 2 * (s * heatHessianSq n A ε₀ x' s) +
        586 * (s * G2 x' s) + (n : ℝ) / R * (V x' s) ^ 2 +
        (if R ≤ s then (11 / R) * (V x' s) ^ 2 else 0) := by
    intro x' hx' s hs
    rw [hdiv_id x' hx' s hs]
    have hG2_eq : G2 x' s = (∑ i : Fin n, (ui i x' s) ^ 2) + (uy x' s) ^ 2 := by
      dsimp only [G2, ui, uy]; exact Fin.sum_univ_castSucc _
    have hH_eq : heatHessianSq n A ε₀ x' s =
        (∑ j : Fin n, ∑ i : Fin n, (dgik j i x' s) ^ 2) +
        (∑ i : Fin n, (dαi i x' s) ^ 2) + (dαs x' s) ^ 2 := by
      rw [heatHessianSq_def]
      congr 2
      exact Finset.sum_comm
    rw [hG2_eq, hH_eq]
    refine dks_div_pointwise_bound hR hs.1 hs.2 (hMu_bd x' hx' s hs)
      (hα_bd x' s hs.1).1 (hα_bd x' s hs.1).2 (hB_ge x' s) (hc_bd x' s hs.1).1
      (hc_bd x' s hs.1).2 (by linarith [hsum_gi_sq x' s hs.1])
      (fun k ↦ (hgi_le k x' s hs.1).trans (by linarith))
      (radCut_nonneg _ _) (radCut_le_one _ _) (hermiteCut_nonneg _) (hermiteCut_le_one _)
      (by
        dsimp only [dsCut]; rw [abs_div, abs_of_pos hR]
        calc |hermiteCutDeriv (s / R)| / R ≤ (3 / 2) / R :=
              div_le_div_of_nonneg_right (abs_hermiteCutDeriv_le _) hR.le
          _ = 3 / (2 * R) := by ring)
      (fun hsR ↦ by
        dsimp only [dsCut]
        rw [hermiteCutDeriv_of_le_one ((div_le_one hR).mpr hsR.le), zero_div])
      (fun i ↦ abs_radCutPartial_le hR i _)
  -- Step 5: Integrate dPs + ∑ dQi over ℝ^n × [0, 2R]
  have hdPs_cont_all : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ dPs p.1 p.2)
      (Set.univ ×ˢ Iset) := by
    have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (2 * p.2 * (dVs p.1 p.2) ^ 2 + 2 * p.2 * V p.1 p.2 * d2Vs p.1 p.2) * sCut p.2)
        (Bset ×ˢ Iset) :=
      ((((continuousOn_snd.const_mul 2).mul (hdVs_cont.pow 2)).add
        (((continuousOn_snd.const_mul 2).mul hV_cont).mul hd2Vs_cont)).mul
        (continuous_hermiteCut.comp (continuous_snd.div_const R)).continuousOn)
    have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (2 * p.2 * V p.1 p.2 * dVs p.1 p.2 - (V p.1 p.2) ^ 2) * dsCut p.2) (Bset ×ˢ Iset) :=
      (((((continuousOn_snd.const_mul 2).mul hV_cont).mul hdVs_cont).sub (hV_cont.pow 2)).mul
        ((continuous_hermiteCutDeriv.comp (continuous_snd.div_const R)).div_const R).continuousOn)
    have h1' := continuousOn_mul_radCut_shift hR h1
    have h2' := continuousOn_mul_radCut_shift hR h2
    refine (h1'.add h2').congr fun p _ ↦ ?_
    dsimp only [Pi.add_apply, dPs, ψ, rCut]; ring
  have hdQi_cont_all : ∀ i : Fin n,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ dQi i p.1 p.2)
        (Set.univ ×ˢ Iset) := fun i ↦ by
    have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        2 * p.2 * (dVi i p.1 p.2 * Fi i p.1 p.2 + V p.1 p.2 * dFi i p.1 p.2) * sCut p.2)
        (Bset ×ˢ Iset) :=
      (((continuousOn_snd.const_mul 2).mul
        (((hdVi_cont i).mul (hFi_cont i)).add (hV_cont.mul (hdFi_cont i)))).mul
        (continuous_hermiteCut.comp (continuous_snd.div_const R)).continuousOn)
    have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        2 * p.2 * V p.1 p.2 * Fi i p.1 p.2 * sCut p.2) (Bset ×ˢ Iset) :=
      ((((continuousOn_snd.const_mul 2).mul hV_cont).mul (hFi_cont i)).mul
        (continuous_hermiteCut.comp (continuous_snd.div_const R)).continuousOn)
    refine ((continuousOn_mul_radCut_shift hR h1).add
      (continuousOn_mul_radCutPartial_shift hR i h2)).congr fun p _ ↦ ?_
    dsimp only [Pi.add_apply, dQi, rCut]; ring
  have hdPs_int_B : ∀ s ∈ Iset, IntegrableOn (fun x' ↦ dPs x' s) Bset := fun s hs ↦
    (hdPs_cont_all.comp (continuousOn_id.prodMk continuousOn_const)
      fun x' _ ↦ ⟨trivial, hs⟩).integrableOn_compact (isCompact_closedBall x₀ (2 * R))
  have hdQi_int_B : ∀ i : Fin n, ∀ s ∈ Iset, IntegrableOn (fun x' ↦ dQi i x' s) Bset :=
    fun i s hs ↦
      ((hdQi_cont_all i).comp (continuousOn_id.prodMk continuousOn_const)
        fun x' _ ↦ ⟨trivial, hs⟩).integrableOn_compact (isCompact_closedBall x₀ (2 * R))
  have hdQi_zero_int : ∀ i : Fin n, ∀ s ∈ Iset,
      ∫ x' : EuclideanSpace ℝ (Fin n), dQi i x' s = 0 := by
    intro i s hs
    have hQi_cont_s : Continuous (fun x' : EuclideanSpace ℝ (Fin n) ↦ Qi i x' s) := by
      have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          2 * p.2 * V p.1 p.2 * Fi i p.1 p.2 * sCut p.2) (Bset ×ˢ Iset) :=
        ((((continuousOn_snd.const_mul 2).mul hV_cont).mul (hFi_cont i)).mul
          (continuous_hermiteCut.comp (continuous_snd.div_const R)).continuousOn)
      have h1' := continuousOn_mul_radCut_shift hR h1
      have hcomp := h1'.comp
        (s := (Set.univ : Set (EuclideanSpace ℝ (Fin n))))
        (continuous_id.prodMk continuous_const).continuousOn
        fun x' _ ↦ ⟨trivial, hs⟩
      rw [← continuousOn_univ]
      exact hcomp.congr fun x' _ ↦ by dsimp only [Function.comp_def, id_eq, Qi, ψ, rCut]; ring
    have hdQi_cont_s : Continuous (fun x' : EuclideanSpace ℝ (Fin n) ↦ dQi i x' s) := by
      rw [← continuousOn_univ]
      exact (hdQi_cont_all i).comp
        (s := (Set.univ : Set (EuclideanSpace ℝ (Fin n))))
        (continuous_id.prodMk continuous_const).continuousOn
        fun x' _ ↦ ⟨trivial, hs⟩
    have hQi_supp : HasCompactSupport (fun x' ↦ Qi i x' s) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (2 * R))
        fun x' hx' ↦ by
        by_contra hnot
        rw [Metric.mem_closedBall, dist_eq_norm] at hnot; push Not at hnot
        apply hx'; dsimp only [Qi, ψ, rCut]
        rw [radCut_of_norm_ge hR (by linarith), zero_mul, mul_zero]
    have hdQi_supp : HasCompactSupport (fun x' ↦ dQi i x' s) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (2 * R))
        fun x' hx' ↦ by
        by_contra hnot
        rw [Metric.mem_closedBall, dist_eq_norm] at hnot; push Not at hnot
        apply hx'; dsimp only [dQi, rCut]
        rw [radCut_of_norm_ge hR (by linarith), radCutPartial_of_norm_gt hR i (by linarith)]
        ring
    exact integral_partial_eq_zero i (hQi_cont_s.integrable_of_hasCompactSupport hQi_supp)
      (hdQi_cont_s.integrable_of_hasCompactSupport hdQi_supp) (hQ_deriv i s hs)
  have hdQi_setInt_zero : ∀ s ∈ Iset,
      ∫ x' in Bset, ∑ i : Fin n, dQi i x' s = 0 := by
    intro s hs
    have hsupp_eq : ∀ i : Fin n, ∫ x' in Bset, dQi i x' s = ∫ x', dQi i x' s := fun i ↦ by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
      by_cases hx : x' ∈ Bset
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx]
        rw [Metric.mem_closedBall, dist_eq_norm] at hx; push Not at hx
        dsimp only [dQi, rCut]
        rw [radCut_of_norm_ge hR (by linarith), radCutPartial_of_norm_gt hR i (by linarith)]
        ring
    rw [integral_finsetSum Finset.univ fun i _ ↦ hdQi_int_B i s hs]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hsupp_eq i, hdQi_zero_int i s hs]
  -- Fubini + FTC for ∫_0^{2R} ∫_B dPs = ∫_B V(x', 0)^2 * rCut(x')
  have hdPs_int_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ dPs p.1 p.2)
      ((volume.restrict Bset).prod (volume.restrict Iset)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hdPs_cont_all.mono (Set.prod_mono (subset_univ Bset) Subset.rfl)).integrableOn_compact
      ((isCompact_closedBall x₀ (2 * R)).prod isCompact_Icc)
  have hLHS_id : ∫ x' in Bset, (V x' 0) ^ 2 * rCut x' =
      ∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, (dPs x' s + ∑ i : Fin n, dQi i x' s) := by
    have hI_eq : ∀ g : ℝ → ℝ, ∫ s in (0 : ℝ)..(2 * R), g s = ∫ s in Iset, g s := fun g ↦ by
      rw [intervalIntegral.integral_of_le h2R, ← integral_Icc_eq_integral_Ioc]
    have hRHS_eq : ∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, (dPs x' s + ∑ i : Fin n, dQi i x' s) =
        ∫ s in Iset, ∫ x' in Bset, dPs x' s := by
      rw [hI_eq]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      have hdQi_s : IntegrableOn (fun x' ↦ ∑ i : Fin n, dQi i x' s) Bset :=
        integrable_finsetSum Finset.univ fun i _ ↦ hdQi_int_B i s hs
      rw [integral_add (hdPs_int_B s hs) hdQi_s, hdQi_setInt_zero s hs, add_zero]
    rw [hRHS_eq, (integral_prod_symm _ hdPs_int_prod).symm.trans (integral_prod _ hdPs_int_prod)]
    refine setIntegral_congr_fun measurableSet_closedBall fun x' _ ↦ ?_
    rw [← hI_eq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ P x' s) (f' := fun s ↦ dPs x' s)
      (fun s hs ↦ hP_deriv x' s (by rwa [uIcc_of_le h2R] at hs))
      ((hdPs_cont_all.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨trivial, hs⟩).intervalIntegrable_of_Icc h2R)
    have hP2R : P x' (2 * R) = 0 := by
      dsimp only [P, ψ, sCut]
      rw [show 2 * R / R = 2 by field_simp [hR.ne'], hermiteCut_of_two_le le_rfl, mul_zero,
        mul_zero]
    have hP0 : P x' 0 = -((V x' 0) ^ 2 * rCut x') := by
      dsimp only [P, ψ, sCut]
      rw [zero_div, hermiteCut_zero, mul_one]; ring
    linarith
  -- Step 6: Lower bound LHS by ∫_{closedBall x₀ R} V(x', 0)^2, upper bound RHS
  have hLHS_ge : ∫ x' in Metric.closedBall x₀ R, (V x' 0) ^ 2 ≤
      ∫ x' in Bset, (V x' 0) ^ 2 * rCut x' := by
    have hsubR : Metric.closedBall x₀ R ⊆ Bset := Metric.closedBall_subset_closedBall (by linarith)
    have hV0_cont : ContinuousOn (fun x' ↦ (V x' 0) ^ 2 * rCut x') Bset :=
      ((hV_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x' hx' ↦ ⟨hx', ⟨le_rfl, h2R⟩⟩).pow 2).mul
        ((continuous_radCut R).comp (continuous_id.sub continuous_const)).continuousOn
    calc ∫ x' in Metric.closedBall x₀ R, (V x' 0) ^ 2
        = ∫ x' in Metric.closedBall x₀ R, (V x' 0) ^ 2 * rCut x' := by
          refine setIntegral_congr_fun measurableSet_closedBall fun x' hx' ↦ ?_
          rw [Metric.mem_closedBall, dist_eq_norm] at hx'
          dsimp only [rCut]; rw [radCut_of_norm_le hR hx', mul_one]
      _ ≤ ∫ x' in Bset, (V x' 0) ^ 2 * rCut x' :=
          setIntegral_mono_set (hV0_cont.integrableOn_compact (isCompact_closedBall x₀ (2 * R)))
            (Filter.Eventually.of_forall fun x' ↦ mul_nonneg (sq_nonneg _) (radCut_nonneg _ _))
            (ae_of_all _ hsubR)
  -- Continuity/integrability of the 4 RHS pieces on Bset ×ˢ Iset
  have hHess_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 * heatHessianSq n A ε₀ p.1 p.2) (Bset ×ˢ Iset) :=
    continuousOn_snd.mul ((continuousOn_heatHessianSq hlin hε₀).mono fun p hp ↦ ⟨trivial, hp.2.1⟩)
  have hG2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 * G2 p.1 p.2) (Bset ×ˢ Iset) :=
    continuousOn_snd.mul (continuousOn_finset_sum' Finset.univ _ _ fun m _ ↦ (hDu_cont m).pow 2)
  have hVsq_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (V p.1 p.2) ^ 2)
      (Bset ×ˢ Iset) := hV_cont.pow 2
  have hHess_int_B : ∀ s ∈ Iset, IntegrableOn (fun x' ↦ s * heatHessianSq n A ε₀ x' s) Bset :=
    fun s hs ↦ (hHess_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun x' hx' ↦ ⟨hx', hs⟩).integrableOn_compact (isCompact_closedBall x₀ (2 * R))
  have hG2_int_B : ∀ s ∈ Iset, IntegrableOn (fun x' ↦ s * G2 x' s) Bset :=
    fun s hs ↦ (hG2_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun x' hx' ↦ ⟨hx', hs⟩).integrableOn_compact (isCompact_closedBall x₀ (2 * R))
  have hVsq_int_B : ∀ s ∈ Iset, IntegrableOn (fun x' ↦ (V x' s) ^ 2) Bset :=
    fun s hs ↦ (hVsq_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun x' hx' ↦ ⟨hx', hs⟩).integrableOn_compact (isCompact_closedBall x₀ (2 * R))
  -- Integrate hdiv_le over x' ∈ Bset for each s ∈ Iset
  have hslice_le : ∀ s ∈ Iset,
      ∫ x' in Bset, (dPs x' s + ∑ i : Fin n, dQi i x' s) ≤
        (33 + 132 * (n : ℝ)) * M_u ^ 2 * (∫ x' in Bset, s * heatHessianSq n A ε₀ x' s) +
        586 * (∫ x' in Bset, s * G2 x' s) +
        ((n : ℝ) / R) * (∫ x' in Bset, (V x' s) ^ 2) +
        (if R ≤ s then (11 / R) * (∫ x' in Bset, (V x' s) ^ 2) else 0) := by
    intro s hs
    have hL_int : IntegrableOn (fun x' ↦ dPs x' s + ∑ i : Fin n, dQi i x' s) Bset :=
      (hdPs_int_B s hs).fun_add (integrable_finsetSum Finset.univ fun i _ ↦ hdQi_int_B i s hs)
    have hR1 := (hHess_int_B s hs).const_mul ((33 + 132 * (n : ℝ)) * M_u ^ 2)
    have hR2 := (hG2_int_B s hs).const_mul 586
    have hR3 := (hVsq_int_B s hs).const_mul ((n : ℝ) / R)
    have hR4 : IntegrableOn (fun x' ↦ if R ≤ s then (11 / R) * (V x' s) ^ 2 else 0) Bset := by
      by_cases hRs : R ≤ s
      · simp only [hRs, ↓reduceIte]; exact (hVsq_int_B s hs).const_mul (11 / R)
      · simp only [hRs, ↓reduceIte]; exact integrableOn_zero
    have hmono := setIntegral_mono_on hL_int (((hR1.fun_add hR2).fun_add hR3).fun_add hR4)
      measurableSet_closedBall fun x' hx' ↦ hdiv_le x' hx' s hs
    rw [integral_add ((hR1.fun_add hR2).fun_add hR3) hR4, integral_add (hR1.fun_add hR2) hR3,
      integral_add hR1 hR2, integral_const_mul ((33 + 132 * (n : ℝ)) * M_u ^ 2),
      integral_const_mul 586, integral_const_mul ((n : ℝ) / R)] at hmono
    have h4eq : ∫ x' in Bset, (if R ≤ s then (11 / R) * (V x' s) ^ 2 else 0) =
        if R ≤ s then (11 / R) * ∫ x' in Bset, (V x' s) ^ 2 else 0 := by
      by_cases hRs : R ≤ s
      · simp only [hRs, ↓reduceIte, integral_const_mul]
      · simp only [hRs, ↓reduceIte, integral_zero]
    rw [h4eq] at hmono
    exact hmono
  -- Integrate hslice_le over s ∈ [0, 2R]
  have hcont_int_of : ∀ {F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ},
      ContinuousOn F (Bset ×ˢ Iset) →
      IntervalIntegrable (fun s ↦ ∫ x' in Bset, F (x', s)) volume 0 (2 * R) := fun {F} hFc ↦ by
    have hprod : Integrable F ((volume.restrict Bset).prod (volume.restrict Iset)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hFc.integrableOn_compact ((isCompact_closedBall x₀ (2 * R)).prod isCompact_Icc)
    have hint_I : IntegrableOn (fun s ↦ ∫ x' in Bset, F (x', s)) Iset := hprod.integral_prod_right
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2R]
    exact hint_I.mono_set Ioc_subset_Icc_self
  have hII_L : IntervalIntegrable (fun s ↦ ∫ x' in Bset, (dPs x' s + ∑ i : Fin n, dQi i x' s))
      volume 0 (2 * R) := by
    have h0 := hcont_int_of (hdPs_cont_all.mono (Set.prod_mono (subset_univ Bset) Subset.rfl))
    refine h0.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le h2R] at hs
    have hsI : s ∈ Iset := Ioc_subset_Icc_self hs
    have hdQi_s : IntegrableOn (fun x' ↦ ∑ i : Fin n, dQi i x' s) Bset :=
      integrable_finsetSum Finset.univ fun i _ ↦ hdQi_int_B i s hsI
    rw [integral_add (hdPs_int_B s hsI) hdQi_s, hdQi_setInt_zero s hsI, add_zero]
  have hII_H := hcont_int_of hHess_cont
  have hII_G := hcont_int_of hG2_cont
  have hII_V := hcont_int_of hVsq_cont
  have hII_Vtop : IntervalIntegrable
      (fun s ↦ if R ≤ s then (11 / R) * ∫ x' in Bset, (V x' s) ^ 2 else 0) volume 0 (2 * R) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2R]
    have h1 : IntegrableOn (fun s ↦ (11 / R) * ∫ x' in Bset, (V x' s) ^ 2) (Ioc 0 (2 * R)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2R).mp (hII_V.const_mul (11 / R))
    have heq : (fun s ↦ if R ≤ s then (11 / R) * ∫ x' in Bset, (V x' s) ^ 2 else 0) =
        (Set.Ici R).indicator (fun s ↦ (11 / R) * ∫ x' in Bset, (V x' s) ^ 2) := by
      ext s; simp [Set.indicator]
    rw [heq]
    exact h1.indicator measurableSet_Ici
  have hint_top_eq : ∫ s in (0 : ℝ)..(2 * R),
        (if R ≤ s then (11 / R) * ∫ x' in Bset, (V x' s) ^ 2 else 0) =
      (11 / R) * ∫ s in R..(2 * R), ∫ x' in Bset, (V x' s) ^ 2 := by
    rw [intervalIntegral.integral_of_le h2R,
      intervalIntegral.integral_of_le (by linarith : R ≤ 2 * R),
      ← integral_const_mul]
    have heq : (fun s ↦ if R ≤ s then (11 / R) * ∫ x' in Bset, (V x' s) ^ 2 else 0) =
        (Set.Ici R).indicator (fun s ↦ (11 / R) * ∫ x' in Bset, (V x' s) ^ 2) := by
      ext s; simp [Set.indicator]
    rw [heq, setIntegral_indicator measurableSet_Ici]
    have hinter : Ioc (0 : ℝ) (2 * R) ∩ Ici R = Icc R (2 * R) := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hR h1, h2⟩, h1⟩
    rw [hinter, integral_Icc_eq_integral_Ioc]
  have htotal_le := intervalIntegral.integral_mono_on h2R hII_L
    ((((hII_H.const_mul ((33 + 132 * (n : ℝ)) * M_u ^ 2)).add (hII_G.const_mul 586)).add
      (hII_V.const_mul ((n : ℝ) / R))).add hII_Vtop) hslice_le
  rw [intervalIntegral.integral_add
      (((hII_H.const_mul ((33 + 132 * (n : ℝ)) * M_u ^ 2)).add (hII_G.const_mul 586)).add
        (hII_V.const_mul ((n : ℝ) / R))) hII_Vtop,
    intervalIntegral.integral_add
      ((hII_H.const_mul ((33 + 132 * (n : ℝ)) * M_u ^ 2)).add (hII_G.const_mul 586))
      (hII_V.const_mul ((n : ℝ) / R)),
    intervalIntegral.integral_add
      (hII_H.const_mul ((33 + 132 * (n : ℝ)) * M_u ^ 2)) (hII_G.const_mul 586),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hint_top_eq] at htotal_le
  -- Step 7: Apply lateral annulus lemma to ∫_0^{2R} ∫_B V^2
  have hlat_bound : ∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, (V x' s) ^ 2 ≤
      5 * (∫ s in R..(2 * R), ∫ x' in Bset, (V x' s) ^ 2) +
      32 * R * ∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, s * G2 x' s := by
    have hV_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (V p.1 p.2) ^ 2)
        ((volume.restrict Bset).prod (volume.restrict Iset)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hVsq_cont.integrableOn_compact ((isCompact_closedBall x₀ (2 * R)).prod isCompact_Icc)
    have hV_prod_top : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (V p.1 p.2) ^ 2)
        ((volume.restrict Bset).prod (volume.restrict (Icc R (2 * R)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hVsq_cont.mono
        (Set.prod_mono Subset.rfl (Icc_subset_Icc_left hR.le))).integrableOn_compact
        ((isCompact_closedBall x₀ (2 * R)).prod isCompact_Icc)
    have hG2_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 * G2 p.1 p.2)
        ((volume.restrict Bset).prod (volume.restrict Iset)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hG2_cont.integrableOn_compact ((isCompact_closedBall x₀ (2 * R)).prod isCompact_Icc)
    have hswap0 : ∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, (V x' s) ^ 2 =
        ∫ x' in Bset, ∫ s in (0 : ℝ)..(2 * R), (V x' s) ^ 2 := by
      rw [intervalIntegral.integral_of_le h2R, ← integral_Icc_eq_integral_Ioc,
        (integral_prod_symm _ hV_prod).symm.trans (integral_prod _ hV_prod)]
      exact setIntegral_congr_fun measurableSet_closedBall fun x' _ ↦ by
        rw [intervalIntegral.integral_of_le h2R, ← integral_Icc_eq_integral_Ioc]
    have hswapTop : ∫ s in R..(2 * R), ∫ x' in Bset, (V x' s) ^ 2 =
        ∫ x' in Bset, ∫ s in R..(2 * R), (V x' s) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith : R ≤ 2 * R),
        ← integral_Icc_eq_integral_Ioc,
        (integral_prod_symm _ hV_prod_top).symm.trans (integral_prod _ hV_prod_top)]
      exact setIntegral_congr_fun measurableSet_closedBall fun x' _ ↦ by
        rw [intervalIntegral.integral_of_le (by linarith : R ≤ 2 * R),
          ← integral_Icc_eq_integral_Ioc]
    have hswapG2 : ∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, s * G2 x' s =
        ∫ x' in Bset, ∫ s in (0 : ℝ)..(2 * R), s * G2 x' s := by
      rw [intervalIntegral.integral_of_le h2R, ← integral_Icc_eq_integral_Ioc,
        (integral_prod_symm _ hG2_prod).symm.trans (integral_prod _ hG2_prod)]
      exact setIntegral_congr_fun measurableSet_closedBall fun x' _ ↦ by
        rw [intervalIntegral.integral_of_le h2R, ← integral_Icc_eq_integral_Ioc]
    rw [hswap0, hswapTop, hswapG2]
    have hpt_ann : ∀ x' ∈ Bset,
        ∫ s in (0 : ℝ)..(2 * R), (V x' s) ^ 2 ≤
          5 * (∫ t in R..(2 * R), (V x' t) ^ 2) +
          32 * R * ∫ τ in (0 : ℝ)..(2 * R), τ * G2 x' τ := by
      intro x' hx'
      have hann := intervalIntegral_sq_le_annulus hR
        (f := fun s ↦ V x' s) (f' := fun s ↦ dVs x' s)
        (fun s hs ↦ hasDerivAt_comp_heatGraphMap_s hlin (by linarith [hs.1]) x'
          (hu.u_deriv _ (hΦU x' hx' s hs)))
        (hdVs_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hx', hs⟩)
      have hdVs_le : ∫ τ in (0 : ℝ)..(2 * R), τ * (dVs x' τ) ^ 2 ≤
          4 * ∫ τ in (0 : ℝ)..(2 * R), τ * G2 x' τ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on h2R
          (((continuousOn_id.mul ((hdVs_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun s hs ↦ ⟨hx', hs⟩).pow 2))).intervalIntegrable_of_Icc h2R)
          (((hG2_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun s hs ↦ ⟨hx', hs⟩).intervalIntegrable_of_Icc h2R).const_mul 4)
          fun τ hτ ↦ ?_
        have hα2 : (α x' τ) ^ 2 ≤ 4 := by
          have hb := hα_bd x' τ hτ.1; nlinarith only [hb]
        have huy2 : (uy x' τ) ^ 2 ≤ G2 x' τ := by
          dsimp only [G2, uy]; rw [Fin.sum_univ_castSucc]
          have hnn : 0 ≤ ∑ i : Fin n, (Du i.castSucc (Φ x' τ)) ^ 2 :=
            Finset.sum_nonneg fun i _ ↦ sq_nonneg _
          linarith only [hnn]
        have h1 : (α x' τ) ^ 2 * (uy x' τ) ^ 2 ≤ 4 * G2 x' τ :=
          mul_le_mul hα2 huy2 (sq_nonneg _) (by norm_num)
        dsimp only [dVs]; rw [mul_pow]
        calc τ * ((α x' τ) ^ 2 * (uy x' τ) ^ 2)
            ≤ τ * (4 * G2 x' τ) := mul_le_mul_of_nonneg_left h1 hτ.1
          _ = 4 * (τ * G2 x' τ) := by ring
      nlinarith only [hann, hdVs_le, hR]
    have hI_V0 : IntegrableOn (fun x' ↦ ∫ s in (0 : ℝ)..(2 * R), (V x' s) ^ 2) Bset :=
      hV_prod.integral_prod_left.congr (Filter.Eventually.of_forall fun x' ↦ by
        dsimp only; rw [intervalIntegral.integral_of_le h2R, ← integral_Icc_eq_integral_Ioc])
    have hI_Vtop : IntegrableOn (fun x' ↦ ∫ s in R..(2 * R), (V x' s) ^ 2) Bset :=
      hV_prod_top.integral_prod_left.congr (Filter.Eventually.of_forall fun x' ↦ by
        dsimp only
        rw [intervalIntegral.integral_of_le (by linarith : R ≤ 2 * R),
          ← integral_Icc_eq_integral_Ioc])
    have hI_G2 : IntegrableOn (fun x' ↦ ∫ s in (0 : ℝ)..(2 * R), s * G2 x' s) Bset :=
      hG2_prod.integral_prod_left.congr (Filter.Eventually.of_forall fun x' ↦ by
        dsimp only; rw [intervalIntegral.integral_of_le h2R, ← integral_Icc_eq_integral_Ioc])
    have hmono := setIntegral_mono_on hI_V0
      ((hI_Vtop.const_mul 5).fun_add (hI_G2.const_mul (32 * R))) measurableSet_closedBall hpt_ann
    rw [integral_add (hI_Vtop.const_mul 5) (hI_G2.const_mul (32 * R)),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  -- Step 8: Combine with heatConv_hessian_carleson_ball
  have hcarl := hcarl_ball x₀ hL hR hε₀ hεR hA
  have hn_div : ((n : ℝ) / R) * ∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, (V x' s) ^ 2 ≤
      (5 * (n : ℝ) / R) * (∫ s in R..(2 * R), ∫ x' in Bset, (V x' s) ^ 2) +
      32 * (n : ℝ) * ∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, s * G2 x' s := by
    have h1 := mul_le_mul_of_nonneg_left hlat_bound (div_nonneg (Nat.cast_nonneg n) hR.le)
    convert h1 using 1; field_simp [hR.ne']
  have hG2_int_nn : 0 ≤ ∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, s * G2 x' s :=
    intervalIntegral.integral_nonneg h2R fun s hs ↦
      integral_nonneg fun x' ↦ mul_nonneg hs.1 (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
  have hVtop_int_nn : 0 ≤ (1 / R) * ∫ s in R..(2 * R), ∫ x' in Bset, (V x' s) ^ 2 :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun s _ ↦
        integral_nonneg fun x' ↦ sq_nonneg _)
  have hLMR_nn : 0 ≤ L ^ 2 * M_u ^ 2 * R ^ n := by positivity
  have hC1 : (33 + 132 * (n : ℝ)) * C_carl ≤ C_DKS := le_max_left _ _
  have hC2 : 586 + 32 * (n : ℝ) ≤ C_DKS := le_max_right _ _
  have hC3 : 11 + 5 * (n : ℝ) ≤ C_DKS := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n]) hC2
  have hterm_carl : (33 + 132 * (n : ℝ)) * M_u ^ 2 *
      (∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, s * heatHessianSq n A ε₀ x' s) ≤
      C_DKS * (L ^ 2 * M_u ^ 2 * R ^ n) := by
    calc (33 + 132 * (n : ℝ)) * M_u ^ 2 *
            (∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, s * heatHessianSq n A ε₀ x' s)
        ≤ (33 + 132 * (n : ℝ)) * M_u ^ 2 * (C_carl * L ^ 2 * R ^ n) :=
          mul_le_mul_of_nonneg_left hcarl (by positivity)
      _ = ((33 + 132 * (n : ℝ)) * C_carl) * (L ^ 2 * M_u ^ 2 * R ^ n) := by ring
      _ ≤ C_DKS * (L ^ 2 * M_u ^ 2 * R ^ n) := mul_le_mul_of_nonneg_right hC1 hLMR_nn
  have hterm_G2 : (586 + 32 * (n : ℝ)) *
      (∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, s * G2 x' s) ≤
      C_DKS * (∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, s * G2 x' s) :=
    mul_le_mul_of_nonneg_right hC2 hG2_int_nn
  have hterm_top : (11 + 5 * (n : ℝ)) *
      ((1 / R) * ∫ s in R..(2 * R), ∫ x' in Bset, (V x' s) ^ 2) ≤
      C_DKS * ((1 / R) * ∫ s in R..(2 * R), ∫ x' in Bset, (V x' s) ^ 2) :=
    mul_le_mul_of_nonneg_right hC3 hVtop_int_nn
  have htop_rw : (5 * (n : ℝ) / R) * (∫ s in R..(2 * R), ∫ x' in Bset, (V x' s) ^ 2) +
      (11 / R) * (∫ s in R..(2 * R), ∫ x' in Bset, (V x' s) ^ 2) =
      (11 + 5 * (n : ℝ)) * ((1 / R) * ∫ s in R..(2 * R), ∫ x' in Bset, (V x' s) ^ 2) := by
    ring
  change ∫ x' in Metric.closedBall x₀ R, (V x' 0) ^ 2 ≤
    C_DKS * (L ^ 2 * M_u ^ 2 * R ^ n +
      (∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, s * G2 x' s) +
      (1 / R) * ∫ s in R..(2 * R), ∫ x' in Bset, (V x' s) ^ 2)
  linarith

/-- Combined DKS boundary $L^2$ estimate with vertical pullback into an ambient Carleson domain
`S ⊆ U`: if `s ≤ C_dist * distWeight (Φ x' s)` on `closedBall x₀ (2R) × [0, 2R]`, then the
area integral is bounded directly by `(4 / 3) * C_dist * ∫ w in S, distWeight w * |∇ u(w)|^2`. -/
theorem dks_sawtooth_l2_bound_pullback (n : ℕ) :
    ∃ C_DKS : ℝ, 0 < C_DKS ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {L R ε₀ M_u C_dist : ℝ}
        {A : EuclideanSpace ℝ (Fin n) → ℝ}
        {U S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
        {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {Du : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {D2u : Fin (n + 1) → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {distWeight : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        0 ≤ L → L * √(2 * (n : ℝ)) ≤ 1 / 4 → L ≤ 1 / 4 →
        0 < R → 0 < ε₀ → ε₀ ≤ R → 0 ≤ M_u → 0 ≤ C_dist →
        (∀ x y, |A x - A y| ≤ L * ‖x - y‖) →
        IsHarmonicOn n U u Du D2u →
        (∀ x' ∈ Metric.closedBall x₀ (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
          heatGraphMap n A ε₀ x' s ∈ U) →
        MeasurableSet S →
        (∀ x' ∈ Metric.closedBall x₀ (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
          heatGraphMap n A ε₀ x' s ∈ S) →
        (∀ x' ∈ Metric.closedBall x₀ (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
          |u (heatGraphMap n A ε₀ x' s)| ≤ M_u) →
        (∀ w, 0 ≤ distWeight w) →
        ContinuousOn distWeight U →
        (∀ x' ∈ Metric.closedBall x₀ (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
          s ≤ C_dist * distWeight (heatGraphMap n A ε₀ x' s)) →
        IntegrableOn (fun w ↦ distWeight w * ∑ m : Fin (n + 1), (Du m w) ^ 2) S →
        ∫ x' in Metric.closedBall x₀ R, (u (heatGraphMap n A ε₀ x' 0)) ^ 2 ≤
          C_DKS * (L ^ 2 * M_u ^ 2 * R ^ n +
            C_dist * (∫ w in S, distWeight w * ∑ m : Fin (n + 1), (Du m w) ^ 2) +
            (1 / R) * ∫ s in R..(2 * R), ∫ x' in Metric.closedBall x₀ (2 * R),
              (u (heatGraphMap n A ε₀ x' s)) ^ 2) := by
  obtain ⟨C0, hC0, hdks⟩ := dks_sawtooth_l2_bound n
  refine ⟨(4 / 3 : ℝ) * C0, by positivity, ?_⟩
  intro x₀ L R ε₀ M_u C_dist A U S u Du D2u distWeight hL hLn hL14 hR hε₀ hεR hMu hCd
    hA hu hΦU hS_meas hΦS hMu_bd hdw_nn hdw_cont hs_le hF_int
  have hlin : HasLinearGrowth A := hasLinearGrowth_of_lipschitz hL hA
  have h2R : (0 : ℝ) ≤ 2 * R := by linarith
  let Bset := Metric.closedBall x₀ (2 * R)
  let Iset := Icc (0 : ℝ) (2 * R)
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun w ↦ distWeight w * ∑ m : Fin (n + 1), (Du m w) ^ 2
  have hF_nn : ∀ w, 0 ≤ F w := fun w ↦
    mul_nonneg (hdw_nn w) (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
  have hF_cont : ContinuousOn F U :=
    hdw_cont.mul (continuousOn_finset_sum' Finset.univ _ _ fun m _ ↦ (hu.Du_cont m).pow 2)
  have hpull := setIntegral_pullback_vertical_le hR
    (h := heatGraphHeight n A ε₀) (α := heatGraphAlpha n A ε₀)
    ((continuousOn_heatGraphHeight hlin hε₀).mono fun p hp ↦ ⟨trivial, hp.2.1⟩)
    ((continuousOn_heatGraphAlpha hlin hε₀).mono fun p hp ↦ ⟨trivial, hp.2.1⟩)
    (fun x' _ s hs ↦ hasDerivAt_heatGraphHeight_s hlin (by linarith [hs.1]) x')
    (fun x' _ s hs ↦ (heatGraphAlpha_bounds hL hLn hA hε₀ hs.1 x').1)
    hΦU hS_meas hΦS hF_nn hF_cont hF_int
  have hΦ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatGraphMap n A ε₀ p.1 p.2)
      (Bset ×ˢ Iset) :=
    (continuousOn_heatGraphMap hlin hε₀).mono fun p hp ↦ ⟨trivial, hp.2.1⟩
  have hFΦ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ F (heatGraphMap n A ε₀ p.1 p.2)) (Bset ×ˢ Iset) :=
    hF_cont.comp hΦ_cont fun p hp ↦ hΦU p.1 hp.1 p.2 hp.2
  have hGΦ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        p.2 * ∑ m : Fin (n + 1), (Du m (heatGraphMap n A ε₀ p.1 p.2)) ^ 2) (Bset ×ˢ Iset) :=
    continuousOn_snd.mul (continuousOn_finset_sum' Finset.univ _ _ fun m _ ↦
      ((hu.Du_cont m).comp hΦ_cont fun p hp ↦ hΦU p.1 hp.1 p.2 hp.2).pow 2)
  have hII_of : ∀ {G : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}, ContinuousOn G (Bset ×ˢ Iset) →
      IntervalIntegrable (fun s ↦ ∫ x' in Bset, G (x', s)) volume 0 (2 * R) := fun {G} hGc ↦ by
    have hp : Integrable G ((volume.restrict Bset).prod (volume.restrict Iset)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hGc.integrableOn_compact ((isCompact_closedBall x₀ (2 * R)).prod isCompact_Icc)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2R]
    exact IntegrableOn.mono_set hp.integral_prod_right Ioc_subset_Icc_self
  have harea_le : ∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset,
        s * ∑ m : Fin (n + 1), (Du m (heatGraphMap n A ε₀ x' s)) ^ 2 ≤
      C_dist * ∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset, F (heatGraphMap n A ε₀ x' s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h2R (hII_of hGΦ_cont)
      ((hII_of hFΦ_cont).const_mul C_dist) fun s hs ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      ((hGΦ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x' hx' ↦ ⟨hx', hs⟩).integrableOn_compact (isCompact_closedBall x₀ (2 * R)))
      (((hFΦ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x' hx' ↦ ⟨hx', hs⟩).integrableOn_compact (isCompact_closedBall x₀ (2 * R))).const_mul
        C_dist)
      measurableSet_closedBall fun x' hx' ↦ ?_
    have h1 := hs_le x' hx' s hs
    have hnn : 0 ≤ ∑ m : Fin (n + 1), (Du m (heatGraphMap n A ε₀ x' s)) ^ 2 :=
      Finset.sum_nonneg fun m _ ↦ sq_nonneg _
    dsimp only [F]
    calc s * ∑ m : Fin (n + 1), (Du m (heatGraphMap n A ε₀ x' s)) ^ 2
        ≤ (C_dist * distWeight (heatGraphMap n A ε₀ x' s)) *
            ∑ m : Fin (n + 1), (Du m (heatGraphMap n A ε₀ x' s)) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hnn
      _ = C_dist * (distWeight (heatGraphMap n A ε₀ x' s) *
            ∑ m : Fin (n + 1), (Du m (heatGraphMap n A ε₀ x' s)) ^ 2) := by ring
  have hbase := hdks x₀ hL hLn hL14 hR hε₀ hεR hMu hA hu hΦU hMu_bd
  have hnn1 : 0 ≤ L ^ 2 * M_u ^ 2 * R ^ n := by positivity
  have hnn2 : 0 ≤ C_dist * ∫ w in S, F w :=
    mul_nonneg hCd (setIntegral_nonneg hS_meas fun w _ ↦ hF_nn w)
  have hnn3 : 0 ≤ (1 / R) * ∫ s in R..(2 * R), ∫ x' in Bset,
      (u (heatGraphMap n A ε₀ x' s)) ^ 2 :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun s _ ↦
        integral_nonneg fun x' ↦ sq_nonneg _)
  set A1 : ℝ := L ^ 2 * M_u ^ 2 * R ^ n
  set A2 : ℝ := C_dist * (∫ w in S, F w)
  set A3 : ℝ := (1 / R) * (∫ s in R..(2 * R), ∫ x' in Bset, (u (heatGraphMap n A ε₀ x' s)) ^ 2)
  have hcomb : ∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset,
        s * ∑ m : Fin (n + 1), (Du m (heatGraphMap n A ε₀ x' s)) ^ 2 ≤
      (4 / 3 : ℝ) * A2 := by
    have h1 := harea_le.trans (mul_le_mul_of_nonneg_left hpull hCd)
    simpa only [A2, mul_left_comm, mul_comm, mul_assoc] using h1
  have hstep1 : ∫ x' in Metric.closedBall x₀ R, (u (heatGraphMap n A ε₀ x' 0)) ^ 2 ≤
      C0 * (A1 + (4 / 3 : ℝ) * A2 + A3) := by
    refine hbase.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    change A1 + (∫ s in (0 : ℝ)..(2 * R), ∫ x' in Bset,
        s * ∑ m : Fin (n + 1), (Du m (heatGraphMap n A ε₀ x' s)) ^ 2) + A3 ≤
      A1 + (4 / 3 : ℝ) * A2 + A3
    linarith [hcomb]
  have hstep2 : C0 * (A1 + (4 / 3 : ℝ) * A2 + A3) ≤ (4 / 3 : ℝ) * C0 * (A1 + A2 + A3) := by
    have hsum : A1 + (4 / 3 : ℝ) * A2 + A3 ≤ (4 / 3 : ℝ) * (A1 + A2 + A3) := by
      linarith [hnn1, hnn2, hnn3]
    calc C0 * (A1 + (4 / 3 : ℝ) * A2 + A3)
        ≤ C0 * ((4 / 3 : ℝ) * (A1 + A2 + A3)) := mul_le_mul_of_nonneg_left hsum hC0.le
      _ = (4 / 3 : ℝ) * C0 * (A1 + A2 + A3) := by ring
  simpa only [A1, A2, A3, Bset, F] using hstep1.trans hstep2

end DKSPullback

end MeasureTheory
