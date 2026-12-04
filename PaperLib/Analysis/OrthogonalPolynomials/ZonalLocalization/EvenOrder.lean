module

public import PaperLib.Analysis.OrthogonalPolynomials.ZonalLocalization.Basic

/-!
# Even-Order $W^{2r,1}$ Spherical Zonal Kernel Localization (`2 ≤ d`)

Proves the $\ell^1$ Gegenbauer difference-operator recursion `iterate_gegenbauerDiffOp_l1_aux`
and the $W^{2r,1}$ localized spherical zonal kernel bound
`Polynomial.abs_tsum_sphereZonalPoly_even_le` for all dimensions `2 ≤ d` and all orders `2 * r`
with `1 ≤ r`.

## Main declarations

* `Polynomial.abs_tsum_sphereZonalPoly_even_le`: uniform $W^{2r,1}$ localization bound for `2 ≤ d`
  and `1 ≤ r`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

section EvenOrderLocalization

private lemma iterate_fwdDiff_eq_zero_of_const' {a : ℕ → ℝ} {j m : ℕ}
    (hj : 1 ≤ j) (hc : ∀ l ≤ j, a (m + l) = 0) : (fwdDiff (1 : ℕ))^[j] a m = 0 := by
  induction j generalizing m with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply', fwdDiff]; rcases j with _ | j
    · simp [hc 1 le_rfl, show a m = 0 from by simpa using hc 0 (Nat.zero_le 1)]
    · rw [ih (by omega) fun l hl ↦ by
        simpa [Nat.add_assoc, Nat.add_comm 1 l] using hc (l + 1) (by omega),
        ih (by omega) fun l hl ↦ hc l (by omega), sub_self]

private lemma iterate_gegenbauerDiffOp_l1_aux {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (r : ℕ) :
    ∀ s ≤ r, ∃ C_s > 0, ∀ (N : ℕ), 1 ≤ N → (6 * (r : ℝ) + 6) ≤ δ * (N : ℝ) →
      ∀ (a : ℕ → ℝ) (W : ℝ), 0 ≤ W →
      (∀ m : ℕ, (m : ℝ) ≤ δ * (N : ℝ) → a m = 0) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 * r → ∀ L : ℕ,
        ∑ m ∈ range L, |(fwdDiff (1 : ℕ))^[j] a m| ≤
          W * (N : ℝ) ^ (-((j - 1 : ℕ) : ℝ))) →
      (∀ m : ℕ, (m : ℝ) ≤ δ * (N : ℝ) - (s : ℝ) →
        ((gegenbauerDiffOp lam)^[s] a) m = 0) ∧
      (∀ j : ℕ, (s = 0 → 1 ≤ j) → j ≤ 2 * (r - s) → ∀ L : ℕ,
        ∑ m ∈ range L, |(fwdDiff (1 : ℕ))^[j] ((gegenbauerDiffOp lam)^[s] a) m| ≤
          C_s * W * (N : ℝ) ^ (1 - ((j + 2 * s : ℕ) : ℤ))) := by
  let Δ : (ℕ → ℝ) → (ℕ → ℝ) := fwdDiff (1 : ℕ)
  intro s; induction s with
  | zero =>
    intro _; refine ⟨1, one_pos, fun N hN _ a W _ ha0 ha_bd ↦ ⟨fun m hm ↦ ha0 m (by linarith),
      fun j hj1 hj2 L ↦ ?_⟩⟩
    have hj_pos := hj1 rfl
    have hsub : ((1 - ((j + 2 * 0 : ℕ) : ℤ) : ℤ) : ℝ) = -((j - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hj_pos]; push_cast; ring
    refine (ha_bd j hj_pos hj2 L).trans_eq ?_
    rw [one_mul, ← Real.rpow_intCast, hsub]
  | succ s ih =>
    intro hs
    obtain ⟨C_s, hCs, hbd_s⟩ := ih (by omega)
    let K : ℕ := 2 * (r - (s + 1))
    let R : ℝ := ∑ i ∈ range (K + 1), (K.choose i : ℝ) * (i ! : ℝ) * (2 / δ) ^ (i + 1)
    refine ⟨(1 / 2 + (lam / 2 + lam) * R) * C_s,
      mul_pos (by nlinarith [sum_nonneg (s := range (K + 1)) fun i _ ↦
        (by positivity : (0 : ℝ) ≤ (K.choose i : ℝ) * (i ! : ℝ) * (2 / δ) ^ (i + 1))]) hCs,
      fun N hN hNbig a W hW ha0 ha_bd ↦ ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨hb0, hb_bd⟩ := hbd_s N hN hNbig a W hW ha0 ha_bd
    set b := (gegenbauerDiffOp lam)^[s] a
    let L₀ : ℝ := δ * (N : ℝ) - (s : ℝ)
    have hKL : (δ / 2) * N + K + 2 ≤ L₀ := by
      have : (K : ℝ) + s ≤ 2 * r := by exact_mod_cast (show K + s ≤ 2 * r by omega)
      dsimp only [L₀]; linarith
    have hzero : ∀ m : ℕ, (m : ℝ) ≤ L₀ - 1 → gegenbauerDiffOp lam b m = 0 := fun m hm ↦ by
      have hm1 : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      rw [gegenbauerDiffOp_apply, hb0 m (by linarith), hb0 (m - 1) (by linarith),
        hb0 (m + 1) (by push_cast; linarith)]; ring
    refine ⟨fun m hm ↦ by
        rw [Function.iterate_succ_apply']
        exact hzero m (by dsimp only [L₀]; push_cast at hm; linarith),
      fun j _ hj L ↦ ?_⟩
    rw [Function.iterate_succ_apply']
    rcases L with _ | L'
    · simp only [range_zero, sum_empty]; positivity
    rw [sum_range_succ' (fun m ↦ |Δ^[j] (gegenbauerDiffOp lam b) m|) L']
    have hL₀_ge : (K : ℝ) + 1 ≤ L₀ - 1 := by
      have : (0 : ℝ) < (δ / 2) * N := mul_pos (half_pos hδ) hNpos
      linarith
    have hz0 : Δ^[j] (gegenbauerDiffOp lam b) 0 = 0 := by
      rcases j with _ | j
      · rw [Function.iterate_zero_apply, hzero 0 (by simp; linarith [Nat.cast_nonneg (α := ℝ) K])]
      · exact iterate_fwdDiff_eq_zero_of_const' (by omega) fun l hl ↦ by
          simpa using hzero l (by
            linarith [(by exact_mod_cast hl.trans hj : (l : ℝ) ≤ K)])
    rw [hz0, abs_zero, add_zero]
    let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + (lam + 1))
    let v₂ : ℕ → ℝ := Δ^[2] b
    have hrew : ∀ k : ℕ, Δ^[j] (gegenbauerDiffOp lam b) (k + 1) =
        -(1 / 2 : ℝ) * Δ^[j] v₂ k +
          (lam / 2) * Δ^[j] (fun n ↦ u n * v₂ n) k +
          (-lam) * Δ^[j] (fun n ↦ u n * Δ b (n + 1)) k := fun k ↦ by
      rw [← fwdDiff_iter_comp_add (1 : ℕ) (gegenbauerDiffOp lam b) 1 j k,
        show (fun n ↦ gegenbauerDiffOp lam b (n + 1)) = (-(1 / 2 : ℝ)) • v₂ +
          ((lam / 2) • (fun n ↦ u n * v₂ n) + (-lam) • (fun n ↦ u n * Δ b (n + 1))) from
          _root_.funext fun n ↦ by
            simp only [u, v₂, Δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              gegenbauerDiffOp_succ_eq hlam b n]; ring,
        fwdDiff_iter_add, fwdDiff_iter_add, fwdDiff_iter_const_smul, fwdDiff_iter_const_smul,
        fwdDiff_iter_const_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hprod_bd : ∀ (q sh : ℕ), 1 ≤ q → q + sh ≤ 2 →
        ∑ k ∈ range L', |Δ^[j] (fun n ↦ u n * Δ^[q] b (n + sh)) k| ≤
          R * C_s * W * (N : ℝ) ^ (1 - ((j + 2 * (s + 1) : ℕ) : ℤ)) := fun q sh hq1 hqsh ↦ by
      let T : ℕ → ℕ → ℝ := fun i k ↦
        (j.choose i : ℝ) * |(Δ^[i] u) k| * |(Δ^[j - i + q] b) (k + i + sh)|
      have hle_sum : ∑ k ∈ range L', |Δ^[j] (fun n ↦ u n * Δ^[q] b (n + sh)) k| ≤
          ∑ k ∈ range L', ∑ i ∈ range (j + 1), T i k := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [iterate_fwdDiff_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
        rw [fwdDiff_iter_comp_add, ← Function.iterate_add_apply, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
      rw [sum_comm] at hle_sum
      let G : ℕ → ℝ := fun i ↦
        (K.choose i : ℝ) * (i ! : ℝ) * (2 / δ) ^ (i + 1) * C_s * W *
          (N : ℝ) ^ (1 - ((j + 2 * (s + 1) : ℕ) : ℤ))
      refine hle_sum.trans <| (sum_le_sum (g := G) fun i hi ↦ ?_).trans
        ((sum_le_sum_of_subset_of_nonneg (range_mono (show j + 1 ≤ K + 1 by omega))
          (fun _ _ _ ↦ by positivity)).trans_eq (by simp only [R, G, sum_mul]))
      have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hterm_le : ∀ k : ℕ, T i k ≤
          (K.choose i : ℝ) * (i ! : ℝ) * (2 / δ) ^ (i + 1) * (N : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) *
            |(Δ^[j - i + q] b) (k + i + sh)| := fun k ↦ by
        dsimp only [T]
        by_cases hkL : ((k + i : ℕ) : ℝ) + ((j - i + 2 : ℕ) : ℝ) ≤ L₀
        · rw [iterate_fwdDiff_eq_zero_of_const' (by omega) fun l hl ↦ hb0 _ <| by
            have : (sh : ℝ) + l ≤ (j - i : ℕ) + 2 := by
              exact_mod_cast (by omega : sh + l ≤ j - i + 2)
            push_cast at hkL ⊢; linarith, abs_zero, mul_zero]
          positivity
        · push Not at hkL
          have hu_bd : |(Δ^[i] u) k| ≤
              (i ! : ℝ) * (2 / δ) ^ (i + 1) * (N : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
            have hk_lo : (δ / 2) * N ≤ (k : ℝ) + (lam + 1) := by
              have : (i : ℝ) + (j - i : ℕ) + 2 ≤ K + 2 := by
                exact_mod_cast (by omega : i + (j - i) + 2 ≤ K + 2)
              push_cast at hkL; linarith
            rw [iterate_fwdDiff_inv_add (lam := lam + 1) (by linarith), abs_div, abs_mul, abs_pow,
              abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Nat.cast_pos.mpr i.factorial_pos),
              abs_of_pos (prod_pos fun _ _ ↦ by positivity)]
            refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              ((pow_le_pow_left₀ (by positivity) hk_lo (i + 1)).trans <| by
                rw [show ((k : ℝ) + (lam + 1)) ^ (i + 1) =
                  ∏ _l ∈ range (i + 1), ((k : ℝ) + (lam + 1)) by rw [prod_const, card_range]]
                gcongr with l _; linarith [Nat.cast_nonneg (α := ℝ) l])).trans_eq ?_
            rw [mul_pow, div_eq_mul_inv, mul_inv, zpow_neg, zpow_natCast, ← inv_pow, inv_div]; ring
          have hch : (j.choose i : ℝ) ≤ K.choose i := by
            exact_mod_cast Nat.choose_le_choose i hj
          have hmul1 : (j.choose i : ℝ) * |(Δ^[i] u) k| ≤
              (K.choose i : ℝ) *
                ((i ! : ℝ) * (2 / δ) ^ (i + 1) * (N : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) :=
            mul_le_mul hch hu_bd (abs_nonneg _) (by positivity)
          refine (mul_le_mul_of_nonneg_right hmul1 (abs_nonneg _)).trans_eq ?_
          ring
      have hshift_sum : ∑ k ∈ range L', |(Δ^[j - i + q] b) (k + i + sh)| ≤
          ∑ m ∈ range (L' + i + sh), |(Δ^[j - i + q] b) m| := by
        rw [show ∑ k ∈ range L', |(Δ^[j - i + q] b) (k + i + sh)| =
            ∑ m ∈ (range L').image (· + (i + sh)), |(Δ^[j - i + q] b) m| by
          rw [sum_image (fun x _ y _ hxy ↦ by omega)]
          refine sum_congr rfl fun k _ ↦ by rw [Nat.add_assoc]]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
        intro m hm
        rcases mem_image.mp hm with ⟨k, hk, rfl⟩
        rw [mem_range] at hk ⊢; omega
      have hb_sum := hb_bd (j - i + q) (fun _ ↦ by omega) (by omega) (L' + i + sh)
      refine (sum_le_sum fun k _ ↦ hterm_le k).trans ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (hshift_sum.trans hb_sum) (by positivity)).trans ?_
      have hzpow : (N : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) *
          (N : ℝ) ^ (1 - ((j - i + q + 2 * s : ℕ) : ℤ)) ≤
          (N : ℝ) ^ (1 - ((j + 2 * (s + 1) : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hNpos.ne']
        exact zpow_le_zpow_right₀ hN1 (by omega)
      calc (K.choose i : ℝ) * (i ! : ℝ) * (2 / δ) ^ (i + 1) * (N : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) *
            (C_s * W * (N : ℝ) ^ (1 - ((j - i + q + 2 * s : ℕ) : ℤ)))
          = (K.choose i : ℝ) * (i ! : ℝ) * (2 / δ) ^ (i + 1) * C_s * W *
              ((N : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) *
                (N : ℝ) ^ (1 - ((j - i + q + 2 * s : ℕ) : ℤ))) := by ring
        _ ≤ G i := by
            dsimp only [G]; exact mul_le_mul_of_nonneg_left hzpow (by positivity)
    have hT1 : ∑ k ∈ range L', |Δ^[j] v₂ k| ≤
        C_s * W * (N : ℝ) ^ (1 - ((j + 2 * (s + 1) : ℕ) : ℤ)) := by
      have heq : ∑ k ∈ range L', |Δ^[j] v₂ k| = ∑ k ∈ range L', |Δ^[j + 2] b k| :=
        sum_congr rfl fun k _ ↦ by
          dsimp only [v₂, Δ]; rw [← Function.iterate_add_apply]
      rw [heq, show j + 2 * (s + 1) = j + 2 + 2 * s by omega]
      exact hb_bd (j + 2) (fun _ ↦ by omega) (by omega) L'
    have hT2 := hprod_bd 2 0 (by omega) le_rfl
    simp only [add_zero] at hT2
    have hT3 := hprod_bd 1 1 le_rfl le_rfl
    simp only [Function.iterate_one] at hT3
    have hsplit : ∑ k ∈ range L', |Δ^[j] (gegenbauerDiffOp lam b) (k + 1)| ≤
        (1 / 2 : ℝ) * (∑ k ∈ range L', |Δ^[j] v₂ k|) +
          (lam / 2) * (∑ k ∈ range L', |Δ^[j] (fun n ↦ u n * v₂ n) k|) +
          lam * (∑ k ∈ range L', |Δ^[j] (fun n ↦ u n * Δ b (n + 1)) k|) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun k _ ↦ ?_
      rw [hrew k]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans_eq ?_
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_mul, abs_of_pos (half_pos hlam), abs_mul, abs_neg, abs_of_pos hlam]
    nlinarith

private lemma abs_tsum_sphereZonalPoly_even_large_aux {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {δ B : ℝ} (hδ : 0 < δ) (hδB : δ < B) :
    ∃ C > 0, ∀ N : ℕ, Nat.ceil ((6 * (r : ℝ) + 6) / δ) + 1 ≤ N →
      ∀ η : ℝ → ℝ, ContDiff ℝ ((2 * r : ℕ)) η →
      (∀ t ≤ δ, η t = 0) → (∀ t ≥ B, η t = 0) →
      ∀ θ ∈ Set.Icc 0 Real.pi, 1 < (N : ℝ) * θ →
      |∑' m : ℕ, η ((m : ℝ) / (N : ℝ)) * sphereZonalPoly d m (Real.cos θ)| ≤
        C * ((range (2 * r + 1)).sup' nonempty_range_add_one
          fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) *
          (N : ℝ) ^ d / (1 + (N : ℝ) * θ) ^ (2 * r) := by
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let lam : ℝ := ((d : ℝ) - 1) / 2
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  obtain ⟨Cr, hCr_pos, hCr⟩ := iterate_gegenbauerDiffOp_l1_aux (lam := lam) hlam hδ r r le_rfl
  let B' : ℝ := B + (r : ℝ) + 2
  have hB'_pos : 0 < B' := by positivity [hδ.trans hδB]
  let C_lg : ℝ := (2 : ℝ) ^ (2 * r) * ((Real.pi ^ 2 / 2) ^ r *
    ((1 / ((d : ℝ) - 1)) * (2 + 2 * lam) * Real.exp (max (2 * lam - 1) 0) *
      B' ^ (d - 1) * Cr))
  have hClg_pos : 0 < C_lg := by
    dsimp only [C_lg]
    exact mul_pos (pow_pos two_pos _) (mul_pos (pow_pos (div_pos (sq_pos_of_pos Real.pi_pos)
      two_pos) _) (mul_pos (mul_pos (mul_pos (mul_pos (one_div_pos.mpr (by linarith))
      (by linarith)) (Real.exp_pos _)) (pow_pos hB'_pos _)) hCr_pos))
  refine ⟨C_lg, hClg_pos, fun N hN_big η hη hη₀ hηB θ hθ hNθ ↦ ?_⟩
  have hN : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let M : ℕ := Nat.ceil (B * (N : ℝ))
  let a : ℕ → ℝ := fun m ↦ η ((m : ℝ) / (N : ℝ))
  have ha_gt : ∀ m > M, a m = 0 := fun m hm ↦ hηB _ <| (le_div_iff₀ hNpos).mpr <|
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (B * (N : ℝ)) ≤ m))
  let W : ℝ := (range (2 * r + 1)).sup' nonempty_range_add_one
    fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|
  have hW_nn : 0 ≤ W := (integral_nonneg fun _ ↦ abs_nonneg _).trans
    (le_sup' (fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) (mem_range.mpr (Nat.zero_lt_succ (2 * r))))
  have hW_bd : ∀ β ≤ 2 * r, ∫ u : ℝ, |iteratedDeriv β η u| ≤ W := fun β hβ ↦
    le_sup' (fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) (mem_range.mpr (by omega))
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + (N : ℝ) * θ) ^ (2 * r)),
    tsum_eq_sum (s := range (M + 1)) fun m hm ↦ by
      rw [show η ((m : ℝ) / (N : ℝ)) = a m from rfl,
        ha_gt m (by rw [mem_range, not_lt] at hm; omega), zero_mul]]
  set S : ℝ := |∑ m ∈ range (M + 1), a m * sphereZonalPoly d m (Real.cos θ)|
  have hS0 : 0 ≤ S := abs_nonneg _
  have hM_le : (M : ℝ) + r + 1 ≤ B' * N := by
    have hceil : (M : ℝ) < B * N + 1 := Nat.ceil_lt_add_one (by positivity [hδ.trans hδB])
    dsimp only [B']; linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (r : ℝ) + 2) hN1]
  have hNbig : 6 * (r : ℝ) + 6 ≤ δ * (N : ℝ) := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans (by exact_mod_cast (by omega :
      Nat.ceil ((6 * (r : ℝ) + 6) / δ) ≤ N)))
  have ha0 : ∀ m : ℕ, (m : ℝ) ≤ δ * (N : ℝ) → a m = 0 := fun m hm ↦
    hη₀ _ ((div_le_iff₀ hNpos).mpr hm)
  have ha_fd : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * r → ∀ L : ℕ,
      ∑ m ∈ range L, |(fwdDiff (1 : ℕ))^[j] a m| ≤
        W * (N : ℝ) ^ (-((j - 1 : ℕ) : ℝ)) := fun j hj1 hj2 L ↦ by
    have hηj_int := integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB hj2
    exact (sum_abs_fwdDiff_one_comp_div_le hj1 hN L (hη.of_le (by exact_mod_cast hj2))
      hηj_int).trans ((mul_le_mul_of_nonneg_left (hW_bd j hj2)
      (Real.rpow_nonneg hNpos.le _)).trans_eq (mul_comm _ _))
  have hCr_N := (hCr N hN hNbig a W hW_nn ha0 ha_fd).2 0 (fun h ↦ absurd h (by omega))
    (by omega) (M + r + 1)
  simp only [Function.iterate_zero_apply, zero_add] at hCr_N
  have hsbp := congrArg abs
    (one_sub_pow_mul_sum_gegenbauerPoly hlam r (fun m hm ↦ ha_gt m hm) (Real.cos θ))
  rw [abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (Real.cos_le_one θ)) r)] at hsbp
  have hS_eq : S = (1 / ((d : ℝ) - 1)) *
      |∑ m ∈ range (M + 1), (2 * (m : ℝ) + 2 * lam) * a m *
        (gegenbauerPoly ℝ lam m).eval (Real.cos θ)| := by
    dsimp only [S]
    rw [← abs_of_pos (one_div_pos.mpr (by linarith : (0 : ℝ) < (d : ℝ) - 1)), ← abs_mul,
      mul_sum]
    congr 1; refine sum_congr rfl fun m _ ↦ ?_
    rw [sphereZonalPoly_of_two_le hd]; dsimp only [lam]; ring
  have hterm_geg : ∀ m ∈ range (M + r + 1),
      (2 * (m : ℝ) + 2 * lam) * |(gegenbauerPoly ℝ lam m).eval (Real.cos θ)| ≤
        (2 + 2 * lam) * Real.exp (max (2 * lam - 1) 0) * B' ^ (d - 1) *
          (N : ℝ) ^ (d - 1) := by
    intro m hm
    have hm_le : (m : ℝ) + 1 ≤ B' * (N : ℝ) :=
      (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hm) : (m : ℝ) + 1 ≤ M + r + 1).trans
        hM_le
    have h1 : (2 * (m : ℝ) + 2 * lam) ≤ (2 + 2 * lam) * ((m : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 := (abs_gegenbauerPoly_eval_cos_le hlam m θ).trans
      (eval_one_gegenbauerPoly_le_rpow hlam m)
    have h3 : ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (2 * lam - 1) =
        ((m : ℝ) + 1) ^ (2 * lam) := by
      rw [mul_comm, ← Real.rpow_add_one (by positivity : (m : ℝ) + 1 ≠ 0)]
      congr 1; ring
    have h2lam_d : 2 * lam = ((d - 1 : ℕ) : ℝ) := by
      dsimp only [lam]; rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
    have h4 : ((m : ℝ) + 1) ^ (2 * lam) ≤ B' ^ (d - 1) * (N : ℝ) ^ (d - 1) := by
      rw [h2lam_d, Real.rpow_natCast, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hm_le (d - 1)
    calc (2 * (m : ℝ) + 2 * lam) * |(gegenbauerPoly ℝ lam m).eval (Real.cos θ)|
        ≤ ((2 + 2 * lam) * ((m : ℝ) + 1)) *
            (Real.exp (max (2 * lam - 1) 0) * ((m : ℝ) + 1) ^ (2 * lam - 1)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (2 + 2 * lam) * Real.exp (max (2 * lam - 1) 0) *
            (((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (2 * lam - 1)) := by ring
      _ ≤ (2 + 2 * lam) * Real.exp (max (2 * lam - 1) 0) *
            (B' ^ (d - 1) * (N : ℝ) ^ (d - 1)) := by
          rw [h3]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (2 + 2 * lam) * Real.exp (max (2 * lam - 1) 0) * B' ^ (d - 1) *
            (N : ℝ) ^ (d - 1) := by ring
  have hsum_geg : (1 - Real.cos θ) ^ r * S ≤
      (1 / ((d : ℝ) - 1)) * (2 + 2 * lam) * Real.exp (max (2 * lam - 1) 0) *
        B' ^ (d - 1) * Cr * W * ((N : ℝ) ^ (d - 1) * (N : ℝ) ^ (1 - ((2 * r : ℕ) : ℤ))) := by
    have hd1_pos : (0 : ℝ) < 1 / ((d : ℝ) - 1) := one_div_pos.mpr (by linarith)
    let M_g : ℝ :=
      (2 + 2 * lam) * Real.exp (max (2 * lam - 1) 0) * B' ^ (d - 1) * (N : ℝ) ^ (d - 1)
    rw [hS_eq, mul_left_comm, hsbp]
    have hsum1 : |∑ m ∈ range (M + r + 1), (2 * (m : ℝ) + 2 * lam) *
        ((gegenbauerDiffOp lam)^[r] a) m * (gegenbauerPoly ℝ lam m).eval (Real.cos θ)| ≤
        (∑ m ∈ range (M + r + 1), |((gegenbauerDiffOp lam)^[r] a) m|) * M_g := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun m hm ↦ ?_
      rw [abs_mul, abs_mul, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])]
      exact (mul_le_mul_of_nonneg_left (hterm_geg m hm) (abs_nonneg _)).trans_eq' (by ring)
    have hsum2 : (∑ m ∈ range (M + r + 1), |((gegenbauerDiffOp lam)^[r] a) m|) * M_g ≤
        (Cr * W * (N : ℝ) ^ (1 - ((2 * r : ℕ) : ℤ))) * M_g :=
      mul_le_mul_of_nonneg_right hCr_N (by positivity)
    exact (mul_le_mul_of_nonneg_left (hsum1.trans hsum2) hd1_pos.le).trans_eq (by
      dsimp only [M_g]; ring)
  have h1sub : (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ := by
    have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
    have hsq := pow_le_pow_left₀
      (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (by linarith [hθ.1]))
      (Real.mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2])) 2
    linarith [Real.sin_sq_add_cos_sq (θ / 2),
      show 2 * ((2 / Real.pi) * (θ / 2)) ^ 2 = (2 / Real.pi ^ 2) * θ ^ 2 by ring]
  have hcos := pow_le_pow_left₀ (by positivity) h1sub r; rw [mul_pow, ← pow_mul] at hcos
  have hpow2r : (1 + (N : ℝ) * θ) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 * r) *
      (Real.pi ^ 2 / 2) ^ r * ((2 / Real.pi ^ 2) ^ r * θ ^ (2 * r)) := by
    have h1 : (1 + (N : ℝ) * θ) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * ((N : ℝ) * θ) ^ (2 * r) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) (2 * r)
    have hinv : (Real.pi ^ 2 / 2) ^ r * (2 / Real.pi ^ 2) ^ r = 1 := by
      rw [← mul_pow, show Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2) = 1 by
        field_simp [Real.pi_pos.ne'], one_pow]
    rw [mul_pow] at h1
    calc (1 + (N : ℝ) * θ) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * ((N : ℝ) ^ (2 * r) * θ ^ (2 * r)) := h1
      _ = (2 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 * r) *
            ((Real.pi ^ 2 / 2) ^ r * (2 / Real.pi ^ 2) ^ r) * θ ^ (2 * r) := by
          rw [hinv, mul_one]; ring
      _ = (2 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 * r) * (Real.pi ^ 2 / 2) ^ r *
            ((2 / Real.pi ^ 2) ^ r * θ ^ (2 * r)) := by ring
  have hNpow : (N : ℝ) ^ (2 * r) * ((N : ℝ) ^ (d - 1) * (N : ℝ) ^ (1 - ((2 * r : ℕ) : ℤ))) =
      (N : ℝ) ^ d := by
    rw [show (N : ℝ) ^ (2 * r) * ((N : ℝ) ^ (d - 1) * (N : ℝ) ^ (1 - ((2 * r : ℕ) : ℤ))) =
        ((N : ℝ) ^ (2 * r) * (N : ℝ) ^ (1 - ((2 * r : ℕ) : ℤ))) * (N : ℝ) ^ (d - 1) by ring,
      ← zpow_natCast (N : ℝ) (2 * r), ← zpow_add₀ hNpos.ne',
      show ((2 * r : ℕ) : ℤ) + (1 - ((2 * r : ℕ) : ℤ)) = 1 by ring, zpow_one, mul_comm,
      ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hpos_pref : 0 ≤ (2 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 * r) * (Real.pi ^ 2 / 2) ^ r :=
    mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hNpos.le _))
      (pow_nonneg (div_nonneg (sq_nonneg _) zero_le_two) _)
  calc S * (1 + (N : ℝ) * θ) ^ (2 * r)
      ≤ S * ((2 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 * r) * (Real.pi ^ 2 / 2) ^ r *
          ((2 / Real.pi ^ 2) ^ r * θ ^ (2 * r))) :=
        mul_le_mul_of_nonneg_left hpow2r hS0
    _ = (2 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 * r) * (Real.pi ^ 2 / 2) ^ r *
          (((2 / Real.pi ^ 2) ^ r * θ ^ (2 * r)) * S) := by ring
    _ ≤ (2 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 * r) * (Real.pi ^ 2 / 2) ^ r *
          ((1 - Real.cos θ) ^ r * S) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcos hS0) hpos_pref
    _ ≤ (2 : ℝ) ^ (2 * r) * (N : ℝ) ^ (2 * r) * (Real.pi ^ 2 / 2) ^ r *
          ((1 / ((d : ℝ) - 1)) * (2 + 2 * lam) * Real.exp (max (2 * lam - 1) 0) *
            B' ^ (d - 1) * Cr * W * ((N : ℝ) ^ (d - 1) *
              (N : ℝ) ^ (1 - ((2 * r : ℕ) : ℤ)))) :=
        mul_le_mul_of_nonneg_left hsum_geg hpos_pref
    _ = C_lg * W * ((N : ℝ) ^ (2 * r) * ((N : ℝ) ^ (d - 1) *
          (N : ℝ) ^ (1 - ((2 * r : ℕ) : ℤ)))) := by dsimp only [C_lg]; ring
    _ = C_lg * W * (N : ℝ) ^ d := by rw [hNpow]

/-- **$W^{2r,1}$ localized zonal kernel bound for `2 ≤ d` and even order `K = 2 * r` (`1 ≤ r`)**:
uniformly over all `N ≥ 1`, all `η ∈ C^{2r}(ℝ)` vanishing outside `(δ, B)`, and all `θ ∈ [0, π]`.
-/
theorem abs_tsum_sphereZonalPoly_even_le {d : ℕ} (hd : 2 ≤ d) {δ B : ℝ} (hδ : 0 < δ)
    (hδB : δ < B) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ η : ℝ → ℝ, ContDiff ℝ ((2 * r : ℕ)) η →
      (∀ t ≤ δ, η t = 0) → (∀ t ≥ B, η t = 0) → ∀ θ ∈ Set.Icc 0 Real.pi,
      |∑' m : ℕ, η ((m : ℝ) / (N : ℝ)) * sphereZonalPoly d m (Real.cos θ)| ≤
        C * ((range (2 * r + 1)).sup' nonempty_range_add_one
          fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) *
          (N : ℝ) ^ d / (1 + (N : ℝ) * θ) ^ (2 * r) := by
  obtain ⟨C_triv, hCtriv_pos, hCtriv⟩ := abs_tsum_sphereZonalPoly_trivial_le
    (by omega : 1 ≤ d) (hδ.trans hδB)
  obtain ⟨C_lg, hClg_pos, hClg⟩ := abs_tsum_sphereZonalPoly_even_large_aux (r := r) hd hr hδ hδB
  let N₀ : ℕ := Nat.ceil ((6 * (r : ℝ) + 6) / δ) + 1
  let C_sm : ℝ := (1 + max 1 ((N₀ : ℝ) * Real.pi)) ^ (2 * r) * (2 * C_triv)
  refine ⟨max C_sm C_lg, lt_of_lt_of_le hClg_pos (le_max_right _ _), ?_⟩
  intro N hN η hη hη₀ hηB θ hθ
  let W : ℝ := (range (2 * r + 1)).sup' nonempty_range_add_one
    fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|
  have hW_nn : 0 ≤ W := (integral_nonneg fun _ ↦ abs_nonneg _).trans
    (le_sup' (fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) (mem_range.mpr (Nat.zero_lt_succ (2 * r))))
  have hW_bd : ∀ β ≤ 2 * r, ∫ u : ℝ, |iteratedDeriv β η u| ≤ W := fun β hβ ↦
    le_sup' (fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) (mem_range.mpr (by omega))
  by_cases hcase : N < N₀ ∨ (N : ℝ) * θ ≤ 1
  · have hNθ : (N : ℝ) * θ ≤ max 1 ((N₀ : ℝ) * Real.pi) := hcase.elim
      (fun hlt ↦ (mul_le_mul (by exact_mod_cast hlt.le) hθ.2 hθ.1 (by positivity)).trans
        (le_max_right _ _))
      (fun hle ↦ hle.trans (le_max_left _ _))
    have hη_int : Integrable η := by
      simpa using integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB (Nat.zero_le (2 * r))
    have hη'_int : Integrable (deriv η) := by
      simpa [iteratedDeriv_one] using
        integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB (by omega : 1 ≤ 2 * r)
    have htr := hCtriv N hN η (hη.of_le (by norm_cast; omega)) hη_int hη'_int hηB θ
    have hi0 : ∫ t : ℝ, |η t| ≤ W := by simpa [iteratedDeriv_zero] using hW_bd 0 (Nat.zero_le _)
    have hi1 : ∫ t : ℝ, |deriv η t| ≤ W := by simpa [iteratedDeriv_one] using hW_bd 1 (by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hS : |∑' m : ℕ, η ((m : ℝ) / (N : ℝ)) * sphereZonalPoly d m (Real.cos θ)| ≤
        2 * C_triv * W * (N : ℝ) ^ d := by
      have hlin : (N : ℝ) * (∫ u : ℝ, |η u|) + ∫ u : ℝ, |deriv η u| ≤ 2 * W * (N : ℝ) := by
        nlinarith
      calc |∑' m : ℕ, η ((m : ℝ) / (N : ℝ)) * sphereZonalPoly d m (Real.cos θ)|
          ≤ C_triv * ((N : ℝ) * (∫ u : ℝ, |η u|) + ∫ u : ℝ, |deriv η u|) * (N : ℝ) ^ (d - 1) := htr
        _ ≤ C_triv * (2 * W * (N : ℝ)) * (N : ℝ) ^ (d - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlin hCtriv_pos.le) (by positivity)
        _ = 2 * C_triv * W * ((N : ℝ) * (N : ℝ) ^ (d - 1)) := by ring
        _ = 2 * C_triv * W * (N : ℝ) ^ d := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < (1 + (N : ℝ) * θ) ^ (2 * r) :=
      pow_pos (by linarith [mul_nonneg hNpos.le hθ.1]) _
    have hpow_max : (1 + (N : ℝ) * θ) ^ (2 * r) ≤ (1 + max 1 ((N₀ : ℝ) * Real.pi)) ^ (2 * r) :=
      pow_le_pow_left₀ (by linarith [mul_nonneg hNpos.le hθ.1]) (add_le_add le_rfl hNθ) (2 * r)
    rw [le_div_iff₀ hden_pos]
    exact (mul_le_mul hS hpow_max (pow_nonneg (by linarith [mul_nonneg hNpos.le hθ.1]) _)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCtriv_pos.le) hW_nn)
        (pow_nonneg hNpos.le _))).trans <|
      (show 2 * C_triv * W * (N : ℝ) ^ d * (1 + max 1 ((N₀ : ℝ) * Real.pi)) ^ (2 * r) =
          C_sm * W * (N : ℝ) ^ d by dsimp only [C_sm]; ring).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hW_nn)
          (pow_nonneg hNpos.le _))
  · push Not at hcase
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hden_nn : 0 ≤ (1 + (N : ℝ) * θ) ^ (2 * r) :=
      pow_nonneg (by linarith [mul_nonneg hNpos.le hθ.1]) _
    exact (hClg N hcase.1 η hη hη₀ hηB θ hθ hcase.2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) hW_nn) (pow_nonneg hNpos.le _)) hden_nn)

end EvenOrderLocalization

end Polynomial
