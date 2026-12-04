module

public import PaperLib.Analysis.NonlinearKineticDecoupling.CongruencingContraction

/-!
# Nested Efficient Congruencing and Critical Vinogradov Mean Values

This module completes the `p`-adic nested efficient congruencing argument and bridges it to the
critical Vinogradov mean value solution count.

## Main declarations

* `MeasureTheory.padicDecouplingConst_step_broad_narrow`: broad–narrow separation at scale `1`,
  bounding `D_k(p, N) ≤ D_k(p, N - 1) + p^2 * B_r(p, k, N; 1, 1)`.
* `MeasureTheory.padicDecouplingConst_bound`: strong induction on `k` combining the weighted
  `du / u^2` contraction step (`padicBilinearConst_contraction_step`) with broad–narrow
  separation to prove `D_k(p, N) ≤ C * p^(ε * N)` for all `ε > 0`.
* `MeasureTheory.vinogradovPowerSumCount_le_padicDecoupling`: combinatorial bridge bounding the
  critical Vinogradov solution count `J_{k(k+1)/2, k}(p^N)` by
  `D_k(p, N + 1)^(k(k + 1)) * (p^N)^(k(k + 1) / 2)`.
-/

public section

namespace MeasureTheory

/-! ### Section 1: One-Step Broad–Narrow Separation -/

/-- One-step broad–narrow separation at scale `1`: for `1 ≤ r < k` and `N ≥ 1`,
`D_k(p, N) ≤ D_k(p, N - 1) + p^2 * B_r(p, k, N; 1, 1)`. -/
theorem padicDecouplingConst_step_broad_narrow (p k r N : ℕ) [NeZero p]
    (hr1 : 1 ≤ r) (hrk : r < k) (hN : 1 ≤ N) :
    padicDecouplingConst p k N ≤
      padicDecouplingConst p k (N - 1) + (p : ℝ) ^ 2 * padicBilinearConst p k r N 1 1 := by
  set q : ℕ := k * (k + 1)
  set er : ℕ := r * (r + 1)
  have hk : 1 ≤ k := by omega
  have hqpos : 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
    have hge2 : 2 ≤ q := by
      have := Nat.mul_le_mul hk (show 2 ≤ k + 1 by omega)
      omega
    exact_mod_cast hge2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith only [hq2]
  have her_lt : er < q := Nat.mul_lt_mul'' hrk (Nat.add_lt_add_right hrk 1)
  have her_pos : 0 < er := Nat.mul_pos hr1 (Nat.succ_pos r)
  have hqer_pos : 0 < q - er := Nat.sub_pos_of_lt her_lt
  have hα_pos : (0 : ℝ) < (er : ℝ) / (q : ℝ) := by positivity
  have hβ_pos : (0 : ℝ) < ((q - er : ℕ) : ℝ) / (q : ℝ) := by positivity
  have hαβ : (er : ℝ) / (q : ℝ) + ((q - er : ℕ) : ℝ) / (q : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le her_lt.le,
      div_self (Nat.cast_ne_zero.mpr hqpos.ne')]
  have hC0 : 0 ≤ padicDecouplingConst p k (N - 1) +
      (p : ℝ) ^ 2 * padicBilinearConst p k r N 1 1 :=
    add_nonneg (padicDecouplingConst_nonneg _ _ _)
      (mul_nonneg (sq_nonneg _) (padicBilinearConst_nonneg _ _ _ _ _ _))
  apply padicDecouplingConst_le_of_forall p k N hC0
  intro f
  let G := Fin k → ZMod (p ^ (k * N))
  have hcardG : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let a : ZMod (p ^ 1) → G → ℝ :=
    fun ξ c ↦ ‖padicExt p k N (padicRestrict p k N 1 ξ f) c‖
  have ha0 : ∀ ξ c, 0 ≤ a ξ c := fun _ _ ↦ norm_nonneg _
  let M : G → ℝ := fun c ↦ (∑ ξ : ZMod (p ^ 1), a ξ c ^ q) ^ ((1 : ℝ) / (q : ℝ))
  have hM0 : ∀ c, 0 ≤ M c := fun c ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun ξ _ ↦ pow_nonneg (ha0 ξ c) q) _
  let pairs : Finset (ZMod (p ^ 1) × ZMod (p ^ 1)) :=
    Finset.univ.filter (fun z : ZMod (p ^ 1) × ZMod (p ^ 1) ↦ z.1 ≠ z.2)
  let Bterm : (ZMod (p ^ 1) × ZMod (p ^ 1)) → G → ℝ :=
    fun z c ↦ a z.1 c ^ ((er : ℝ) / (q : ℝ)) * a z.2 c ^ (((q - er : ℕ) : ℝ) / (q : ℝ))
  have hBterm0 : ∀ z c, 0 ≤ Bterm z c := fun z c ↦
    mul_nonneg (Real.rpow_nonneg (ha0 z.1 c) _) (Real.rpow_nonneg (ha0 z.2 c) _)
  have hpoint : ∀ c : G,
      ‖padicExt p k N f c‖ ≤ M c + ∑ z ∈ pairs, Bterm z c := by
    intro c
    have hsplit : padicExt p k N f c =
        ∑ ξ : ZMod (p ^ 1), padicExt p k N (padicRestrict p k N 1 ξ f) c := by
      have hf_eq : f = fun n ↦ ∑ ξ : ZMod (p ^ 1), padicRestrict p k N 1 ξ f n := by
        ext n; exact (padicRestrict_partition p k N 1 f n).symm
      conv_lhs => rw [hf_eq]
      exact padicExt_sum p k N Finset.univ (fun ξ ↦ padicRestrict p k N 1 ξ f) c
    have htri : ‖padicExt p k N f c‖ ≤ ∑ ξ : ZMod (p ^ 1), a ξ c := by
      rw [hsplit]; exact norm_sum_le _ _
    have hne : (Finset.univ : Finset (ZMod (p ^ 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    obtain ⟨ξ₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun ξ ↦ a ξ c) hne
    have hsum_split : ∑ ξ : ZMod (p ^ 1), a ξ c =
        a ξ₀ c + ∑ ξ ∈ Finset.univ.erase ξ₀, a ξ c :=
      (Finset.add_sum_erase Finset.univ (fun ξ ↦ a ξ c) (Finset.mem_univ ξ₀)).symm
    have hfirst : a ξ₀ c ≤ M c := by
      calc a ξ₀ c = (a ξ₀ c ^ q) ^ ((1 : ℝ) / (q : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (ha0 ξ₀ c),
              mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one]
        _ ≤ M c := Real.rpow_le_rpow (pow_nonneg (ha0 ξ₀ c) q)
            (Finset.single_le_sum (fun ξ _ ↦ pow_nonneg (ha0 ξ c) q) (Finset.mem_univ ξ₀))
            (by positivity)
    have hsecond : ∑ ξ ∈ Finset.univ.erase ξ₀, a ξ c ≤ ∑ z ∈ pairs, Bterm z c := by
      calc ∑ ξ ∈ Finset.univ.erase ξ₀, a ξ c
          ≤ ∑ ξ ∈ Finset.univ.erase ξ₀, Bterm (ξ, ξ₀) c := by
            refine Finset.sum_le_sum fun ξ _ ↦ ?_
            have hle : a ξ c ≤ a ξ₀ c := hmax ξ (Finset.mem_univ ξ)
            calc a ξ c
                = a ξ c ^ ((er : ℝ) / (q : ℝ)) *
                    a ξ c ^ (((q - er : ℕ) : ℝ) / (q : ℝ)) := by
                  by_cases h0 : a ξ c = 0
                  · rw [h0, Real.zero_rpow hα_pos.ne', zero_mul]
                  · rw [← Real.rpow_add (lt_of_le_of_ne (ha0 ξ c) (Ne.symm h0)), hαβ,
                      Real.rpow_one]
              _ ≤ a ξ c ^ ((er : ℝ) / (q : ℝ)) *
                    a ξ₀ c ^ (((q - er : ℕ) : ℝ) / (q : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (ha0 ξ c) hle hβ_pos.le)
                    (Real.rpow_nonneg (ha0 ξ c) _)
        _ ≤ ∑ z ∈ pairs, Bterm z c := by
            have hinj : ∑ ξ ∈ Finset.univ.erase ξ₀, Bterm (ξ, ξ₀) c =
                ∑ z ∈ (Finset.univ.erase ξ₀).image (fun ξ ↦ (ξ, ξ₀)), Bterm z c := by
              rw [Finset.sum_image]
              intro x _ y _ hxy; exact (Prod.mk.inj hxy).1
            rw [hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ ↦ hBterm0 z c)
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨ξ, hξ, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ne_of_mem_erase hξ⟩
    linarith only [htri, hsum_split, hfirst, hsecond]
  have hLHS_le : avgLpNorm (q : ℝ) (padicExt p k N f) ≤
      ((∑ c : G, (M c + ∑ z ∈ pairs, Bterm z c) ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^
        ((1 : ℝ) / (q : ℝ)) := by
    rw [avgLpNorm_eq]
    refine Real.rpow_le_rpow
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hcardG.le)
      (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun c _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hpoint c) (by positivity))
        hcardG.le)
      (by positivity)
  let F2 : Fin 2 → G → ℝ := fun i c ↦ if i = 0 then M c else ∑ z ∈ pairs, Bterm z c
  have hMink2 :
      ((∑ c : G, (M c + ∑ z ∈ pairs, Bterm z c) ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^
          ((1 : ℝ) / (q : ℝ)) ≤
        ((∑ c : G, M c ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) +
        ((∑ c : G, (∑ z ∈ pairs, Bterm z c) ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^
          ((1 : ℝ) / (q : ℝ)) := by
    have hm := avg_minkowski_le (Finset.univ : Finset (Fin 2)) hq1 F2 (fun i _ c ↦ by
      fin_cases i
      · exact hM0 c
      · exact Finset.sum_nonneg fun z _ ↦ hBterm0 z c)
    simpa [F2, Fin.sum_univ_two] using hm
  have hMinkPairs :
      ((∑ c : G, (∑ z ∈ pairs, Bterm z c) ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^
          ((1 : ℝ) / (q : ℝ)) ≤
        ∑ z ∈ pairs, ((∑ c : G, Bterm z c ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^
          ((1 : ℝ) / (q : ℝ)) :=
    avg_minkowski_le pairs hq1 Bterm (fun z _ c ↦ hBterm0 z c)
  have hMain :
      ((∑ c : G, M c ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) ≤
        padicDecouplingConst p k (N - 1) * padicFullL2Norm p k N f := by
    have hMq : ∀ c : G, M c ^ (q : ℝ) = ∑ ξ : ZMod (p ^ 1), a ξ c ^ q := by
      intro c
      dsimp only [M]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun ξ _ ↦ pow_nonneg (ha0 ξ c) q),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one]
    have hswap : (∑ c : G, M c ^ (q : ℝ)) / (Fintype.card G : ℝ) =
        ∑ ξ : ZMod (p ^ 1),
          avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N 1 ξ f)) ^ q := by
      simp_rw [hMq]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [avgLpNorm_eq, ← Real.rpow_natCast _ q,
        ← Real.rpow_mul (div_nonneg
          (Finset.sum_nonneg fun c _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hcardG.le),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Real.rpow_natCast]
    have hparab : ∑ ξ : ZMod (p ^ 1),
          avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N 1 ξ f)) ^ q ≤
        padicDecouplingConst p k (N - 1) ^ q *
          ∑ ξ : ZMod (p ^ 1), padicClassL2Norm p k N 1 ξ f ^ q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ _ ↦ ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (avgLpNorm_nonneg _ _)
        (padicDecoupling_parabolic p k N 1 hk hN ξ f) q
    have hL2q : ∑ ξ : ZMod (p ^ 1), padicClassL2Norm p k N 1 ξ f ^ q ≤
        padicFullL2Norm p k N f ^ q := by
      have hq_even : 2 ∣ q := (Nat.even_mul_succ_self k).two_dvd
      have hq_eq : 2 * (q / 2) = q := Nat.mul_div_cancel' hq_even
      have hq2_ge1 : 1 ≤ q / 2 := by omega
      have hsum_L2 : ∑ ξ : ZMod (p ^ 1), padicClassL2Norm p k N 1 ξ f ^ 2 =
          padicFullL2Norm p k N f ^ 2 := by
        have hpart := padicClassL2Norm_partition p k N 0 1 (Nat.zero_le 1) 0 f
        have hfilt : Finset.univ.filter
            (fun ξ : ZMod (p ^ 1) ↦ ξ.val % p ^ 0 = (0 : ZMod (p ^ 0)).val % p ^ 0) =
            Finset.univ := by
          ext ξ; simp [pow_zero, Nat.mod_one]
        rw [hfilt] at hpart
        rw [hpart]
        have h0 : padicClassL2Norm p k N 0 0 f = padicFullL2Norm p k N f := by
          rw [← padicFullL2Norm_restrict_eq p k N 0 hk (Nat.zero_le N) 0 f]
          congr 1; ext n; simp [padicRestrict_apply, pow_zero, Nat.mod_one]
        rw [h0]
      calc ∑ ξ : ZMod (p ^ 1), padicClassL2Norm p k N 1 ξ f ^ q
          = ∑ ξ : ZMod (p ^ 1), (padicClassL2Norm p k N 1 ξ f ^ 2) ^ (q / 2) := by
            refine Finset.sum_congr rfl fun ξ _ ↦ ?_
            rw [← pow_mul, hq_eq]
        _ ≤ (∑ ξ : ZMod (p ^ 1), padicClassL2Norm p k N 1 ξ f ^ 2) ^ (q / 2) :=
            finset_sum_pow_le_pow_sum Finset.univ hq2_ge1
              (fun ξ ↦ padicClassL2Norm p k N 1 ξ f ^ 2) (fun _ _ ↦ sq_nonneg _)
        _ = (padicFullL2Norm p k N f ^ 2) ^ (q / 2) := by rw [hsum_L2]
        _ = padicFullL2Norm p k N f ^ q := by rw [← pow_mul, hq_eq]
    have hprod : (∑ c : G, M c ^ (q : ℝ)) / (Fintype.card G : ℝ) ≤
        (padicDecouplingConst p k (N - 1) * padicFullL2Norm p k N f) ^ q := by
      rw [hswap, mul_pow]
      exact hparab.trans (mul_le_mul_of_nonneg_left hL2q
        (pow_nonneg (padicDecouplingConst_nonneg _ _ _) q))
    calc ((∑ c : G, M c ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^ ((1 : ℝ) / (q : ℝ))
        ≤ ((padicDecouplingConst p k (N - 1) * padicFullL2Norm p k N f) ^ q) ^
            ((1 : ℝ) / (q : ℝ)) :=
          Real.rpow_le_rpow
            (div_nonneg (Finset.sum_nonneg fun c _ ↦ Real.rpow_nonneg (hM0 c) _) hcardG.le)
            hprod (by positivity)
      _ = padicDecouplingConst p k (N - 1) * padicFullL2Norm p k N f := by
          rw [← Real.rpow_natCast,
            ← Real.rpow_mul (mul_nonneg (padicDecouplingConst_nonneg _ _ _)
              (padicFullL2Norm_nonneg _ _ _ _)),
            mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one]
  have hPair : ∀ z ∈ pairs,
      ((∑ c : G, Bterm z c ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) ≤
        padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f := by
    intro z hz
    have hne : z.1 ≠ z.2 := (Finset.mem_filter.mp hz).2
    have hsep : z.1.val % p ≠ z.2.val % p := by
      intro heq
      have h1 : z.1.val < p := by simpa only [pow_one] using ZMod.val_lt z.1
      have h2 : z.2.val < p := by simpa only [pow_one] using ZMod.val_lt z.2
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
      exact hne (ZMod.val_injective (p ^ 1) heq)
    have hpow : ∀ c : G, Bterm z c ^ (q : ℝ) = a z.1 c ^ er * a z.2 c ^ (q - er) := by
      intro c
      dsimp only [Bterm]
      rw [Real.mul_rpow (Real.rpow_nonneg (ha0 z.1 c) _) (Real.rpow_nonneg (ha0 z.2 c) _),
        ← Real.rpow_mul (ha0 z.1 c), ← Real.rpow_mul (ha0 z.2 c),
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
        Real.rpow_natCast, Real.rpow_natCast]
    simp_rw [hpow]
    have hbil := padicBilinear_le_padicBilinearConst p k r N 1 1 hr1 hrk hN hN f z.1 z.2 hsep
    have hL1 := padicClassL2Norm_le_full p k N 1 z.1 f
    have hL2 := padicClassL2Norm_le_full p k N 1 z.2 f
    have hfull0 := padicFullL2Norm_nonneg p k N f
    calc ((∑ c : G, a z.1 c ^ er * a z.2 c ^ (q - er)) / (Fintype.card G : ℝ)) ^
            ((1 : ℝ) / (q : ℝ))
        ≤ padicBilinearConst p k r N 1 1 *
            padicClassL2Norm p k N 1 z.1 f ^ ((er : ℝ) / (q : ℝ)) *
            padicClassL2Norm p k N 1 z.2 f ^ (((q - er : ℕ) : ℝ) / (q : ℝ)) := hbil
      _ ≤ padicBilinearConst p k r N 1 1 *
            padicFullL2Norm p k N f ^ ((er : ℝ) / (q : ℝ)) *
            padicFullL2Norm p k N f ^ (((q - er : ℕ) : ℝ) / (q : ℝ)) := by
          have hL1p := Real.rpow_le_rpow (padicClassL2Norm_nonneg _ _ _ _ _ _) hL1 hα_pos.le
          have hL2p := Real.rpow_le_rpow (padicClassL2Norm_nonneg _ _ _ _ _ _) hL2 hβ_pos.le
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hL1p (padicBilinearConst_nonneg _ _ _ _ _ _))
            hL2p
            (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
            (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hfull0 _))
      _ = padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f := by
          rw [mul_assoc]
          congr 1
          by_cases h0 : padicFullL2Norm p k N f = 0
          · rw [h0, Real.zero_rpow hα_pos.ne', zero_mul]
          · rw [← Real.rpow_add (lt_of_le_of_ne hfull0 (Ne.symm h0)), hαβ, Real.rpow_one]
  have hPairSum : ∑ z ∈ pairs,
        ((∑ c : G, Bterm z c ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) ≤
      (p : ℝ) ^ 2 * padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f := by
    have hcard_le : (pairs.card : ℝ) ≤ (p : ℝ) ^ 2 := by
      have h1 : pairs.card ≤ (Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).card :=
        Finset.card_filter_le _ _
      have h2 : (Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).card = p ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, ZMod.card, pow_one, sq]
      exact_mod_cast h1.trans_eq h2
    calc ∑ z ∈ pairs,
          ((∑ c : G, Bterm z c ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^ ((1 : ℝ) / (q : ℝ))
        ≤ ∑ _z ∈ pairs, padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f :=
          Finset.sum_le_sum hPair
      _ = (pairs.card : ℝ) * (padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) ^ 2 * (padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f) :=
          mul_le_mul_of_nonneg_right hcard_le
            (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) (padicFullL2Norm_nonneg _ _ _ _))
      _ = (p : ℝ) ^ 2 * padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f := by ring
  calc avgLpNorm (q : ℝ) (padicExt p k N f)
      ≤ ((∑ c : G, M c ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) +
          ∑ z ∈ pairs, ((∑ c : G, Bterm z c ^ (q : ℝ)) / (Fintype.card G : ℝ)) ^
            ((1 : ℝ) / (q : ℝ)) := hLHS_le.trans (hMink2.trans (add_le_add le_rfl hMinkPairs))
    _ ≤ padicDecouplingConst p k (N - 1) * padicFullL2Norm p k N f +
          (p : ℝ) ^ 2 * padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f :=
        add_le_add hMain hPairSum
    _ = (padicDecouplingConst p k (N - 1) + (p : ℝ) ^ 2 * padicBilinearConst p k r N 1 1) *
          padicFullL2Norm p k N f := by ring

/-! ### Section 2: Sharp `p`-adic Decoupling Bound -/

/-- Sharp `p`-adic decoupling bound for the moment curve: for every prime `p > k ≥ 1` and every
`ε > 0`, there exists `C > 0` such that `D_k(p, N) ≤ C * p^(ε * N)` for all `N : ℕ`. -/
theorem padicDecouplingConst_bound (p k : ℕ) [NeZero p] (hp : p.Prime)
    (hk : 1 ≤ k) (hkp : k < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, padicDecouplingConst p k N ≤ C * (p : ℝ) ^ (ε * (N : ℝ)) := by
  induction k using Nat.strong_induction_on generalizing ε with
  | ind k ih =>
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp1
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨1, zero_lt_one, fun N ↦ ?_⟩
      rw [one_mul]
      exact (padicDecouplingConst_deg_one p N).trans
        (Real.one_le_rpow hp1.le (mul_nonneg hε.le (Nat.cast_nonneg N)))
    have hk2 : 2 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    let S : Set ℝ :=
      { α : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
          padicDecouplingConst p k N ≤ C * (p : ℝ) ^ (α * (N : ℝ)) }
    have hS_ne : S.Nonempty := by
      refine ⟨1 / 2, 1, zero_lt_one, fun N ↦ ?_⟩
      rw [one_mul, show (1 / 2 : ℝ) * (N : ℝ) = (N : ℝ) / 2 by ring]
      exact padicDecouplingConst_le_pow_half p k N hk
    have hS_nonneg : ∀ α ∈ S, 0 ≤ α := by
      intro α hα
      by_contra hlt
      push Not at hlt
      rcases hα with ⟨C, _, hC⟩
      have hpos : 0 < (-α) * Real.log (p : ℝ) := mul_pos (neg_pos.mpr hlt) hlogp
      obtain ⟨N, hN⟩ := exists_nat_gt (C / ((-α) * Real.log (p : ℝ)))
      have h1 := one_le_padicDecouplingConst p k N hk
      have h2 := hC N
      have hexp : C < (p : ℝ) ^ ((-α) * (N : ℝ)) := by
        have hmul : C < (N : ℝ) * ((-α) * Real.log (p : ℝ)) := (div_lt_iff₀ hpos).mp hN
        have heq : (p : ℝ) ^ ((-α) * (N : ℝ)) =
            Real.exp ((N : ℝ) * ((-α) * Real.log (p : ℝ))) := by
          rw [Real.rpow_def_of_pos hp0]; congr 1; ring
        rw [heq]
        linarith only [hmul, Real.add_one_le_exp ((N : ℝ) * ((-α) * Real.log (p : ℝ)))]
      have h3 : C * (p : ℝ) ^ (α * (N : ℝ)) < 1 := by
        have hinv : (p : ℝ) ^ (α * (N : ℝ)) = ((p : ℝ) ^ ((-α) * (N : ℝ)))⁻¹ := by
          rw [← Real.rpow_neg hp0.le]; congr 1; ring
        rw [hinv, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hp0 _)]
        exact hexp
      linarith only [h1, h2, h3]
    have hS_bdd : BddBelow S := ⟨0, hS_nonneg⟩
    set α₀ : ℝ := sInf S
    have hα₀_nonneg : 0 ≤ α₀ := le_csInf hS_ne hS_nonneg
    have hα₀_zero : α₀ = 0 := by
      by_contra hne
      have hα₀_pos : 0 < α₀ := lt_of_le_of_ne hα₀_nonneg (Ne.symm hne)
      let Hk : ℝ := ∑ r ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (r : ℝ)
      have hHk_pos : 0 < Hk := by
        have h1mem : 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hterm : (1 : ℝ) / ((1 : ℕ) : ℝ) ≤ Hk :=
          Finset.single_le_sum (f := fun r : ℕ ↦ (1 : ℝ) / (r : ℝ))
            (fun r _ ↦ by positivity) h1mem
        have hle : (1 : ℝ) ≤ Hk := by simpa using hterm
        linarith only [hle]
      let R : ℝ := Real.exp (12 * (k : ℝ) / α₀)
      have hR_gt1 : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
      have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt1
      have hR_large : 12 * (k : ℝ) / α₀ < R := by
        linarith only [Real.add_one_le_exp (12 * (k : ℝ) / α₀)]
      let δ : ℝ := min (α₀ / (16 * (k : ℝ) * Hk)) (1 / (4 * R))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      have hδ_Hk : 8 * (k : ℝ) * Hk * δ ≤ α₀ / 2 := by
        have h1 : δ ≤ α₀ / (16 * (k : ℝ) * Hk) := min_le_left _ _
        have hden : 0 < 16 * (k : ℝ) * Hk := by positivity
        have h2 := (le_div_iff₀ hden).mp h1
        have heq : δ * (16 * (k : ℝ) * Hk) = 2 * (8 * (k : ℝ) * Hk * δ) := by ring
        linarith only [h2, heq]
      have hδ_R : δ ≤ 1 / (4 * R) := min_le_right _ _
      obtain ⟨α₁, hα₁S, hα₁_lt⟩ := Real.lt_sInf_add_pos hS_ne hδ_pos
      rcases hα₁S with ⟨C₁', _, hC₁'⟩
      let C₁ : ℝ := max 1 C₁'
      have hC₁_ge1 : 1 ≤ C₁ := le_max_left _ _
      have hD_k_bound : ∀ M : ℕ,
          padicDecouplingConst p k M ≤ C₁ * (p : ℝ) ^ ((α₀ + δ) * (M : ℝ)) := by
        intro M
        calc padicDecouplingConst p k M
            ≤ C₁' * (p : ℝ) ^ (α₁ * (M : ℝ)) := hC₁' M
          _ ≤ C₁ * (p : ℝ) ^ ((α₀ + δ) * (M : ℝ)) :=
              mul_le_mul (le_max_right _ _)
                (Real.rpow_le_rpow_of_exponent_le hp1.le
                  (mul_le_mul_of_nonneg_right hα₁_lt.le (Nat.cast_nonneg M)))
                (Real.rpow_nonneg hp0.le _) (by linarith only [hC₁_ge1])
      have hC_low_exists : ∃ C_low : ℝ, 1 ≤ C_low ∧
          ∀ r : ℕ, 1 ≤ r → r < k → ∀ M : ℕ,
            padicDecouplingConst p r M ≤ C_low * (p : ℝ) ^ (δ * (M : ℝ)) := by
        let C_of : ℕ → ℝ := fun r ↦
          if h : 1 ≤ r ∧ r < k then
            max 1 (Classical.choose (ih r h.2 h.1 (lt_trans h.2 hkp) hδ_pos))
          else 1
        refine ⟨1 + ∑ r ∈ Finset.Icc 1 (k - 1), C_of r, ?_, ?_⟩
        · have hnonneg : 0 ≤ ∑ r ∈ Finset.Icc 1 (k - 1), C_of r :=
            Finset.sum_nonneg fun r _ ↦ by
              dsimp only [C_of]
              split_ifs
              · exact le_trans zero_le_one (le_max_left _ _)
              · exact zero_le_one
          linarith only [hnonneg]
        · intro r hr1 hrk M
          have hmem : r ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨hr1, by omega⟩
          have hspec := Classical.choose_spec (ih r hrk hr1 (lt_trans hrk hkp) hδ_pos)
          have hle_Cof :
              Classical.choose (ih r hrk hr1 (lt_trans hrk hkp) hδ_pos) ≤ C_of r := by
            have hcond : 1 ≤ r ∧ r < k := ⟨hr1, hrk⟩
            simp only [C_of, hcond]
            exact le_max_right _ _
          have hCof_le : C_of r ≤ 1 + ∑ s ∈ Finset.Icc 1 (k - 1), C_of s := by
            have h1 := Finset.single_le_sum (f := C_of) (fun s _ ↦ by
              dsimp only [C_of]
              split_ifs
              · exact le_trans zero_le_one (le_max_left _ _)
              · exact zero_le_one) hmem
            linarith only [h1]
          exact (hspec.2 M).trans (mul_le_mul_of_nonneg_right (hle_Cof.trans hCof_le)
            (Real.rpow_nonneg hp0.le _))
      obtain ⟨C_low, hC_low_ge1, hD_low⟩ := hC_low_exists
      let K_const : ℝ :=
        2 * (Real.log C₁ / Real.log (p : ℝ)) + (α₀ + δ) +
          2 * Hk * (6 * (k : ℝ) * (Real.log C_low / Real.log (p : ℝ)) + ((k : ℝ) + 2))
      let N₀ : ℕ := ⌈8 * (k : ℝ) * (k : ℝ) * R⌉₊ + 1
      let β : ℝ := α₀ - 1 / (2 * R)
      have hβ_pos : 0 < β := by
        have h1 : 1 / (2 * R) < α₀ / (24 * (k : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have hmul := (div_lt_iff₀ hα₀_pos).mp hR_large
          linarith only [hmul]
        have h2 : α₀ / (24 * (k : ℝ)) ≤ α₀ / 2 := by
          refine div_le_div_of_nonneg_left hα₀_pos.le (by norm_num) ?_
          have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith only [hk2']
        dsimp only [β]; linarith only [h1, h2, hα₀_pos]
      have hstep_N : ∀ N : ℕ, N₀ ≤ N →
          ∃ m : ℕ, 1 ≤ m ∧ m < k ∧
            padicBilinearConst p k m N 1 1 ≤
              (p : ℝ) ^ (K_const + 1) * (p : ℝ) ^ (β * (N : ℝ)) := by
        intro N hN
        have hN_ge : 8 * (k : ℝ) * (k : ℝ) * R ≤ (N : ℝ) := by
          have hceil :
              8 * (k : ℝ) * (k : ℝ) * R ≤ (⌈8 * (k : ℝ) * (k : ℝ) * R⌉₊ : ℝ) :=
            Nat.le_ceil _
          have hleN : (⌈8 * (k : ℝ) * (k : ℝ) * R⌉₊ : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (show ⌈8 * (k : ℝ) * (k : ℝ) * R⌉₊ ≤ N by omega)
          exact hceil.trans hleN
        exact padicBilinearConst_contraction_step p k N hp hk2 hkp hα₀_pos hδ_pos
          hC₁_ge1 hC_low_ge1 hδ_Hk hδ_R hN_ge hD_k_bound hD_low
      let K₂ : ℝ := (p : ℝ) ^ 2 * (p : ℝ) ^ (K_const + 1)
      have hK₂_pos : 0 < K₂ := mul_pos (pow_pos hp0 2) (Real.rpow_pos_of_pos hp0 _)
      have hrec_all : ∀ N : ℕ,
          padicDecouplingConst p k N ≤
            (p : ℝ) ^ ((N₀ : ℝ) / 2) + K₂ * (N : ℝ) * (p : ℝ) ^ (β * (N : ℝ)) := by
        intro N
        induction N with
        | zero =>
          have h0 := padicDecouplingConst_le_pow_half p k 0 hk
          have h1 : (p : ℝ) ^ ((0 : ℝ) / 2) ≤ (p : ℝ) ^ ((N₀ : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hp1.le
              (div_le_div_of_nonneg_right (Nat.cast_nonneg N₀) zero_le_two)
          simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h0 ⊢
          exact h0.trans h1
        | succ N ihN =>
          by_cases hle : N + 1 ≤ N₀
          · have h1 := padicDecouplingConst_le_pow_half p k (N + 1) hk
            have h2 : (p : ℝ) ^ (((N + 1 : ℕ) : ℝ) / 2) ≤ (p : ℝ) ^ ((N₀ : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le hp1.le (by
                have hcast : ((N + 1 : ℕ) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hle
                linarith only [hcast])
            have h3 :
                0 ≤ K₂ * ((N + 1 : ℕ) : ℝ) * (p : ℝ) ^ (β * ((N + 1 : ℕ) : ℝ)) := by
              positivity
            linarith only [h1, h2, h3]
          · push Not at hle
            obtain ⟨m, hm1, hmk, hBm⟩ := hstep_N (N + 1) hle.le
            have hbn := padicDecouplingConst_step_broad_narrow p k m (N + 1) hm1 hmk
              (Nat.succ_pos N)
            rw [Nat.add_sub_cancel] at hbn
            have hpow_mono :
                (p : ℝ) ^ (β * (N : ℝ)) ≤ (p : ℝ) ^ (β * ((N + 1 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hp1.le
                (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ N) hβ_pos.le)
            have hBm' : (p : ℝ) ^ 2 * padicBilinearConst p k m (N + 1) 1 1 ≤
                K₂ * (p : ℝ) ^ (β * ((N + 1 : ℕ) : ℝ)) := by
              calc (p : ℝ) ^ 2 * padicBilinearConst p k m (N + 1) 1 1
                  ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ (K_const + 1) *
                      (p : ℝ) ^ (β * ((N + 1 : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_left hBm (sq_nonneg _)
                _ = K₂ * (p : ℝ) ^ (β * ((N + 1 : ℕ) : ℝ)) := by dsimp only [K₂]; ring
            have hN_cast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
            have hmul_le : K₂ * (N : ℝ) * (p : ℝ) ^ (β * (N : ℝ)) ≤
                K₂ * (N : ℝ) * (p : ℝ) ^ (β * ((N + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_mono (mul_nonneg hK₂_pos.le (Nat.cast_nonneg N))
            have hsum_eq : K₂ * (N : ℝ) * (p : ℝ) ^ (β * ((N + 1 : ℕ) : ℝ)) +
                K₂ * (p : ℝ) ^ (β * ((N + 1 : ℕ) : ℝ)) =
                K₂ * ((N + 1 : ℕ) : ℝ) * (p : ℝ) ^ (β * ((N + 1 : ℕ) : ℝ)) := by
              rw [hN_cast]; ring
            linarith only [hbn, ihN, hBm', hmul_le, hsum_eq]
      let η : ℝ := 1 / (4 * R)
      have hη_pos : 0 < η := by positivity
      let β₁ : ℝ := β + η
      have hβ₁_lt : β₁ < α₀ := by
        dsimp only [β₁, β, η]
        have h4 : (1 : ℝ) / (4 * R) < 1 / (2 * R) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith only [hR_pos])
        linarith only [h4]
      have hβ₁_mem : β₁ ∈ S := by
        refine ⟨(p : ℝ) ^ ((N₀ : ℝ) / 2) + K₂ / (η * Real.log (p : ℝ)), by positivity,
          fun N ↦ ?_⟩
        have hN_abs :
            (N : ℝ) ≤ (1 / (η * Real.log (p : ℝ))) * (p : ℝ) ^ (η * (N : ℝ)) := by
          have hexp : η * Real.log (p : ℝ) * (N : ℝ) ≤ (p : ℝ) ^ (η * (N : ℝ)) := by
            have heq : (p : ℝ) ^ (η * (N : ℝ)) =
                Real.exp (η * Real.log (p : ℝ) * (N : ℝ)) := by
              rw [Real.rpow_def_of_pos hp0]; congr 1; ring
            rw [heq]
            linarith only [Real.add_one_le_exp (η * Real.log (p : ℝ) * (N : ℝ))]
          have hpos : 0 < η * Real.log (p : ℝ) := mul_pos hη_pos hlogp
          calc (N : ℝ)
              = (1 / (η * Real.log (p : ℝ))) * (η * Real.log (p : ℝ) * (N : ℝ)) := by
                field_simp [hpos.ne']
            _ ≤ (1 / (η * Real.log (p : ℝ))) * (p : ℝ) ^ (η * (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
        have hpow_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (β₁ * (N : ℝ)) :=
          Real.one_le_rpow hp1.le
            (mul_nonneg (by dsimp only [β₁]; linarith only [hβ_pos, hη_pos])
              (Nat.cast_nonneg N))
        have hpow_add : (p : ℝ) ^ (η * (N : ℝ)) * (p : ℝ) ^ (β * (N : ℝ)) =
            (p : ℝ) ^ (β₁ * (N : ℝ)) := by
          rw [← Real.rpow_add hp0]; congr 1; dsimp only [β₁]; ring
        calc padicDecouplingConst p k N
            ≤ (p : ℝ) ^ ((N₀ : ℝ) / 2) + K₂ * (N : ℝ) * (p : ℝ) ^ (β * (N : ℝ)) :=
              hrec_all N
          _ ≤ (p : ℝ) ^ ((N₀ : ℝ) / 2) * (p : ℝ) ^ (β₁ * (N : ℝ)) +
              K₂ * ((1 / (η * Real.log (p : ℝ))) * (p : ℝ) ^ (η * (N : ℝ))) *
                (p : ℝ) ^ (β * (N : ℝ)) :=
              add_le_add
                (le_mul_of_one_le_right (Real.rpow_nonneg hp0.le _) hpow_ge1)
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hN_abs hK₂_pos.le) (Real.rpow_nonneg hp0.le _))
          _ = ((p : ℝ) ^ ((N₀ : ℝ) / 2) + K₂ / (η * Real.log (p : ℝ))) *
                (p : ℝ) ^ (β₁ * (N : ℝ)) := by
              have hterm2 :
                  K₂ * ((1 / (η * Real.log (p : ℝ))) * (p : ℝ) ^ (η * (N : ℝ))) *
                    (p : ℝ) ^ (β * (N : ℝ)) =
                    (K₂ / (η * Real.log (p : ℝ))) * (p : ℝ) ^ (β₁ * (N : ℝ)) := by
                rw [← hpow_add]; ring
              rw [hterm2]; ring
      have hcontra : α₀ ≤ β₁ := csInf_le hS_bdd hβ₁_mem
      linarith only [hβ₁_lt, hcontra]
    obtain ⟨α, hαS, hα_lt⟩ := Real.lt_sInf_add_pos hS_ne hε
    change α < α₀ + ε at hα_lt
    rw [hα₀_zero, zero_add] at hα_lt
    rcases hαS with ⟨C, hCpos, hC⟩
    refine ⟨C, hCpos, fun N ↦ (hC N).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1.le
        (mul_le_mul_of_nonneg_right hα_lt.le (Nat.cast_nonneg N)))
      hCpos.le

/-! ### Section 3: Combinatorial Bridge to Critical Vinogradov Mean Values -/

/-- Critical Vinogradov solution count bounded by `p`-adic decoupling at scale `N + 1`:
for prime `p > k ≥ 2` and `M = p^N`, the number of solution pairs at `s = k(k + 1) / 2` satisfies
`J_{k(k+1)/2, k}(p^N) ≤ D_k(p, N + 1)^(k(k + 1)) * (p^N)^(k(k + 1) / 2)`. -/
theorem vinogradovPowerSumCount_le_padicDecoupling (p k N : ℕ) [NeZero p]
    (hp : p.Prime) (hk2 : 2 ≤ k) (hkp : k < p) :
    ((Finset.univ.filter fun xy : (Fin (k * (k + 1) / 2) → Fin (p ^ N)) ×
        (Fin (k * (k + 1) / 2) → Fin (p ^ N)) ↦
      ∀ j : Fin k,
        ∑ i : Fin (k * (k + 1) / 2), ((xy.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) =
          ∑ i : Fin (k * (k + 1) / 2), ((xy.2 i : ℕ) + 1) ^ ((j : ℕ) + 1)).card : ℝ) ≤
      padicDecouplingConst p k (N + 1) ^ (k * (k + 1)) *
        ((p ^ N : ℕ) : ℝ) ^ (k * (k + 1) / 2) := by
  set s₀ : ℕ := k * (k + 1) / 2
  set q : ℕ := k * (k + 1)
  set M : ℕ := p ^ N
  let Q : ℕ := p ^ (k * (N + 1))
  have hk : 1 ≤ k := by omega
  have h2s₀ : 2 * s₀ = q := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have hqpos : 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have hp_pos : 0 < p := hp.pos
  have hM_pos : 1 ≤ M := Nat.one_le_pow N p hp_pos
  have hM_lt_pN1 : M < p ^ (N + 1) := by
    dsimp only [M]; rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos hp_pos N) hp.one_lt
  have hpN1_le_Q : p ^ (N + 1) ≤ Q :=
    Nat.pow_le_pow_right hp_pos (Nat.le_mul_of_pos_left (N + 1) hk)
  have hM_lt_Q : M < Q := lt_of_lt_of_le hM_lt_pN1 hpN1_le_Q
  have hsum_lt_Q : ∀ (x : Fin s₀ → Fin M) (j : Fin k),
      ∑ i : Fin s₀, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1) < Q := by
    intro x j
    have hterm : ∀ i : Fin s₀, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1) ≤ M ^ k := by
      intro i
      have h1 : (x i : ℕ) + 1 ≤ M := (x i).isLt
      have h2 : (j : ℕ) + 1 ≤ k := j.isLt
      calc ((x i : ℕ) + 1) ^ ((j : ℕ) + 1) ≤ M ^ ((j : ℕ) + 1) := Nat.pow_le_pow_left h1 _
        _ ≤ M ^ k := Nat.pow_le_pow_right hM_pos h2
    have hsum_le : ∑ i : Fin s₀, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1) ≤ s₀ * M ^ k := by
      calc ∑ i : Fin s₀, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1)
          ≤ ∑ _i : Fin s₀, M ^ k := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = s₀ * M ^ k := by simp
    have hs₀_lt : s₀ < p ^ k := by
      have h1 : 2 * s₀ ≤ 2 * (k * k) := by
        calc 2 * s₀ = q := h2s₀
          _ ≤ k * (2 * k) := Nat.mul_le_mul_left k (by omega)
          _ = 2 * (k * k) := by ring
      have h2 : k * k < p * p := Nat.mul_lt_mul'' hkp hkp
      have h3 : p * p ≤ p ^ k := by rw [← sq]; exact Nat.pow_le_pow_right hp_pos hk2
      omega
    have hMk_eq : M ^ k = p ^ (k * N) := by dsimp only [M]; rw [← pow_mul, mul_comm]
    calc ∑ i : Fin s₀, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1)
        ≤ s₀ * p ^ (k * N) := by rwa [← hMk_eq]
      _ < p ^ k * p ^ (k * N) := Nat.mul_lt_mul_of_pos_right hs₀_lt (pow_pos hp_pos _)
      _ = Q := by dsimp only [Q]; rw [← pow_add, mul_add, mul_one, add_comm]
  let f : ZMod Q → ℂ := fun n ↦ if 1 ≤ n.val ∧ n.val ≤ M then 1 else 0
  have hext_eq : ∀ c : Fin k → ZMod Q,
      padicExt p k (N + 1) f c =
        ∑ x : Fin M,
          zmodChar Q (∑ j : Fin k, c j * (((x : ℕ) + 1 : ℕ) : ZMod Q) ^ ((j : ℕ) + 1)) := by
    intro c
    rw [padicExt_apply]
    have hfilt :
        ∑ n : ZMod Q, f n * zmodChar Q (∑ j : Fin k, c j * n ^ ((j : ℕ) + 1)) =
        ∑ n ∈ Finset.univ.filter (fun n : ZMod Q ↦ 1 ≤ n.val ∧ n.val ≤ M),
          zmodChar Q (∑ j : Fin k, c j * n ^ ((j : ℕ) + 1)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [f]; split_ifs <;> simp
    rw [hfilt]
    refine (Finset.sum_nbij (fun x : Fin M ↦ (((x : ℕ) + 1 : ℕ) : ZMod Q)) ?_ ?_ ?_ ?_).symm
    · intro x _
      have hlt : (x : ℕ) + 1 < Q := lt_of_le_of_lt x.isLt hM_lt_Q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ZMod.val_natCast_of_lt hlt]
      exact ⟨Nat.succ_pos _, x.isLt⟩
    · intro x₁ _ x₂ _ h
      have hlt1 : (x₁ : ℕ) + 1 < Q := lt_of_le_of_lt x₁.isLt hM_lt_Q
      have hlt2 : (x₂ : ℕ) + 1 < Q := lt_of_le_of_lt x₂.isLt hM_lt_Q
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext (by omega)
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hn
      refine ⟨⟨n.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      simp only [Nat.sub_add_cancel hn.1, ZMod.natCast_zmod_val]
    · intro _ _; rfl
  let S_nat : (Fin s₀ → Fin M) → Fin k → ℕ :=
    fun x j ↦ ∑ i : Fin s₀, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1)
  have hmoment_complex :
      ((∑ c : Fin k → ZMod Q, ‖padicExt p k (N + 1) f c‖ ^ q : ℝ) : ℂ) =
        ((Fintype.card (Fin k → ZMod Q) : ℕ) : ℂ) *
          (((Finset.univ.filter fun xy : (Fin s₀ → Fin M) × (Fin s₀ → Fin M) ↦
            ∀ j : Fin k, S_nat xy.1 j = S_nat xy.2 j).card : ℕ) : ℂ) := by
    have hpow_expand : ∀ c : Fin k → ZMod Q,
        ((‖padicExt p k (N + 1) f c‖ ^ q : ℝ) : ℂ) =
          ∑ xy : (Fin s₀ → Fin M) × (Fin s₀ → Fin M),
            zmodChar Q (∑ j : Fin k, c j * (((S_nat xy.1 j : ℕ) : ZMod Q) -
              ((S_nat xy.2 j : ℕ) : ZMod Q))) := by
      intro c
      have h1 : ((‖padicExt p k (N + 1) f c‖ ^ q : ℝ) : ℂ) =
          padicExt p k (N + 1) f c ^ s₀ *
            (starRingEnd ℂ (padicExt p k (N + 1) f c)) ^ s₀ := by
        rw [← h2s₀, pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', mul_pow]
      have h2 : padicExt p k (N + 1) f c ^ s₀ =
          ∑ x : Fin s₀ → Fin M,
            zmodChar Q (∑ j : Fin k, c j * ((S_nat x j : ℕ) : ZMod Q)) := by
        rw [hext_eq c, Fintype.sum_pow]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← zmodChar_sum Q]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        dsimp only [S_nat]; push_cast; rfl
      have h3 : (starRingEnd ℂ (padicExt p k (N + 1) f c)) ^ s₀ =
          ∑ y : Fin s₀ → Fin M,
            zmodChar Q (-(∑ j : Fin k, c j * ((S_nat y j : ℕ) : ZMod Q))) := by
        rw [← map_pow, h2, map_sum]
        refine Finset.sum_congr rfl fun y _ ↦ (zmodChar_neg Q _).symm
      rw [h1, h2, h3, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      rw [← zmodChar_add Q]
      congr 1
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Complex.ofReal_sum]
    simp_rw [hpow_expand]
    rw [Finset.sum_comm]
    have hinner : ∀ xy : (Fin s₀ → Fin M) × (Fin s₀ → Fin M),
        ∑ c : Fin k → ZMod Q,
            zmodChar Q (∑ j : Fin k, c j * (((S_nat xy.1 j : ℕ) : ZMod Q) -
              ((S_nat xy.2 j : ℕ) : ZMod Q))) =
          if ∀ j : Fin k, S_nat xy.1 j = S_nat xy.2 j then
            ((Fintype.card (Fin k → ZMod Q) : ℕ) : ℂ) else 0 := by
      intro xy
      have hprod :
          ∑ c : Fin k → ZMod Q,
              zmodChar Q (∑ j : Fin k, c j * (((S_nat xy.1 j : ℕ) : ZMod Q) -
                ((S_nat xy.2 j : ℕ) : ZMod Q))) =
            ∏ j : Fin k, ∑ t : ZMod Q,
              zmodChar Q
                ((((S_nat xy.1 j : ℕ) : ZMod Q) - ((S_nat xy.2 j : ℕ) : ZMod Q)) * t) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [zmodChar_sum Q]
        refine Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
      rw [hprod]
      simp_rw [sum_zmodChar_mul Q]
      have hcard_eq : ((Fintype.card (Fin k → ZMod Q) : ℕ) : ℂ) = (Q : ℂ) ^ k := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
      rw [hcard_eq]
      by_cases hall : ∀ j : Fin k, S_nat xy.1 j = S_nat xy.2 j
      · simp only [hall, implies_true, ↓reduceIte, sub_self, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      · simp only [hall, ↓reduceIte]
        push Not at hall
        obtain ⟨j, hj⟩ := hall
        have hne : ((S_nat xy.1 j : ℕ) : ZMod Q) - ((S_nat xy.2 j : ℕ) : ZMod Q) ≠ 0 := by
          intro h0
          have heq := sub_eq_zero.mp h0
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (hsum_lt_Q xy.1 j),
            ZMod.val_natCast_of_lt (hsum_lt_Q xy.2 j)] at hv
          exact hj hv
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hne])
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have havg_pow : avgLpNorm (q : ℝ) (padicExt p k (N + 1) f) ^ q =
      ((Finset.univ.filter fun xy : (Fin s₀ → Fin M) × (Fin s₀ → Fin M) ↦
        ∀ j : Fin k, S_nat xy.1 j = S_nat xy.2 j).card : ℝ) := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin k → ZMod Q) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hreal : (∑ c : Fin k → ZMod Q, ‖padicExt p k (N + 1) f c‖ ^ q) =
        (Fintype.card (Fin k → ZMod Q) : ℝ) *
          ((Finset.univ.filter fun xy : (Fin s₀ → Fin M) × (Fin s₀ → Fin M) ↦
            ∀ j : Fin k, S_nat xy.1 j = S_nat xy.2 j).card : ℝ) := by
      exact_mod_cast hmoment_complex
    rw [avgLpNorm_eq, ← Real.rpow_natCast _ q,
      ← Real.rpow_mul (div_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hcard_pos.le),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one]
    simp_rw [Real.rpow_natCast]
    rw [hreal, mul_div_cancel_left₀ _ hcard_pos.ne']
  have hL2_sq : padicFullL2Norm p k (N + 1) f ^ 2 = (M : ℝ) := by
    rw [padicFullL2Norm_sq]
    have hterm : ∀ u : ZMod (p ^ (N + 1)),
        avgLpNorm ((k * (k + 1) : ℕ) : ℝ)
            (padicExt p k (N + 1) (padicRestrict p k (N + 1) (N + 1) u f)) ^ 2 =
          if 1 ≤ u.val ∧ u.val ≤ M then (1 : ℝ) else 0 := by
      intro u
      have hu_lt : u.val < p ^ (N + 1) := ZMod.val_lt u
      have hu_mod : u.val % p ^ (N + 1) = u.val := Nat.mod_eq_of_lt hu_lt
      by_cases hu : 1 ≤ u.val ∧ u.val ≤ M
      · simp only [hu, and_self, ↓reduceIte]
        let n₀ : ZMod Q := (u.val : ZMod Q)
        have hn₀_val : n₀.val = u.val :=
          ZMod.val_natCast_of_lt (lt_of_lt_of_le hu_lt hpN1_le_Q)
        have hnorm1 : ∀ c : Fin k → ZMod Q,
            ‖padicExt p k (N + 1) (padicRestrict p k (N + 1) (N + 1) u f) c‖ = 1 := by
          intro c
          rw [padicExt_apply, Finset.sum_eq_single n₀]
          · simp only [padicRestrict_apply, f, hn₀_val, hu_mod, hu, and_self, ↓reduceIte,
              one_mul, norm_zmodChar]
          · intro n _ hn
            simp only [padicRestrict_apply, f]
            split_ifs with h1 h2
            · exfalso; apply hn
              have hn_lt : n.val < p ^ (N + 1) := lt_of_le_of_lt h2.2 hM_lt_pN1
              rw [Nat.mod_eq_of_lt hn_lt, hu_mod] at h1
              exact ZMod.val_injective Q (h1.trans hn₀_val.symm)
            · simp
            · simp
          · intro h; exact absurd (Finset.mem_univ n₀) h
        have hcard_ne : (Fintype.card (Fin k → ZMod (p ^ (k * (N + 1)))) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [avgLpNorm_eq]
        simp only [hnorm1, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, div_self hcard_ne, one_pow]
      · simp only [hu, ↓reduceIte]
        have hzero : padicRestrict p k (N + 1) (N + 1) u f = 0 := by
          ext n
          simp only [padicRestrict_apply, Pi.zero_apply, f]
          split_ifs with h1 h2
          · exfalso; apply hu
            have hn_lt : n.val < p ^ (N + 1) := lt_of_le_of_lt h2.2 hM_lt_pN1
            rw [Nat.mod_eq_of_lt hn_lt, hu_mod] at h1
            rwa [← h1]
          · rfl
          · rfl
        have hnorm0 : ∀ c : Fin k → ZMod Q,
            ‖padicExt p k (N + 1) (padicRestrict p k (N + 1) (N + 1) u f) c‖ = 0 := by
          intro c; rw [hzero, padicExt_apply]; simp
        have hq_ne : ((k * (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
        rw [avgLpNorm_eq]
        simp only [hnorm0, Real.zero_rpow hq_ne, Finset.sum_const_zero, zero_div,
          Real.zero_rpow (one_div_ne_zero hq_ne), sq, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter
        (fun u : ZMod (p ^ (N + 1)) ↦ 1 ≤ u.val ∧ u.val ≤ M)).card = M := by
      have hbij := Finset.card_nbij (fun x : Fin M ↦ (((x : ℕ) + 1 : ℕ) : ZMod (p ^ (N + 1))))
        (s := Finset.univ)
        (t := Finset.univ.filter (fun u : ZMod (p ^ (N + 1)) ↦ 1 ≤ u.val ∧ u.val ≤ M))
        (fun x _ ↦ by
          have hlt : (x : ℕ) + 1 < p ^ (N + 1) := lt_of_le_of_lt x.isLt hM_lt_pN1
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            ZMod.val_natCast_of_lt hlt]
          exact ⟨Nat.succ_pos _, x.isLt⟩)
        (fun x₁ _ x₂ _ h ↦ by
          have hlt1 : (x₁ : ℕ) + 1 < p ^ (N + 1) := lt_of_le_of_lt x₁.isLt hM_lt_pN1
          have hlt2 : (x₂ : ℕ) + 1 < p ^ (N + 1) := lt_of_le_of_lt x₂.isLt hM_lt_pN1
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
          exact Fin.ext (by omega))
        (fun u hu ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨⟨u.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          simp only [Nat.sub_add_cancel hu.1, ZMod.natCast_zmod_val])
      simpa using hbij.symm
    exact_mod_cast hcard
  have hdec := avgLpNorm_padicExt_le p k (N + 1) hk f
  have hpow := pow_le_pow_left₀ (avgLpNorm_nonneg _ _) hdec q
  have hL2q : padicFullL2Norm p k (N + 1) f ^ q = (M : ℝ) ^ s₀ := by
    rw [← h2s₀, pow_mul, hL2_sq]
  rw [havg_pow, mul_pow, hL2q] at hpow
  exact hpow

end MeasureTheory
