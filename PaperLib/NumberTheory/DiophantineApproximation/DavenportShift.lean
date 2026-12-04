module

public import PaperLib.NumberTheory.DiophantineApproximation.ShiftWeights

/-!
# Davenport Shift Bucket Reduction

Combines `ShiftWeights` (grid rounding and shifted Estimates A/B) with the Evertse–Ferretti
filtration (`subspaceLogHeight_ge_of_twistedSubspaceDet_le`) and Roy–Thunder's absolute Minkowski
basis theorem (`exists_basis_twistedHeight_prod_le`) to prove `exists_davenport_shift_bucket`.
-/

public noncomputable section

open Finset Function Module Set Set.powersetCard Submodule TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators Matrix NumberField

namespace NumberField

/-! ### Private helper 5: Filtration height lower bound and small shifted basis -/

private theorem davenport_filtration_and_basis.{u}
    {K : Type u} [Field K] [NumberField K]
    {n q s : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n)
    {S : Finset (Place K)} (hS_card : S.card ≤ s) (hS_pos : 1 ≤ S.card)
    {L : Place K → Fin n → Fin n → K} {c' : Place K → Fin (extDim n q) → ℝ}
    {M Q δ c_unif C_H Gstar : ℝ}
    (hM1 : 1 ≤ M) (hQ1 : 1 < Q) (hδ : 0 < δ)
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hLnorm : ∀ v ∈ S, ∀ i, ∃ j, L v i j = 1)
    (hLM : ∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M)
    (hc'_out : ∀ v ∉ S, c' v = 0)
    (hc'_sum : ∑ v ∈ S, ∑ a : Fin (extDim n q), c' v a = 0)
    (hc_unif_pos : 0 < c_unif) (hCH_pos : 0 < C_H) (hG_pos : 0 < Gstar)
    (hG_le : Gstar ≤ Q ^ (-(δ / (2 * (n : ℝ))) / (2 * (extDim n q : ℝ))))
    {H : Submodule K (Fin (extDim n q) → K)} {M_hyp : Fin (extDim n q) → K}
    (hH_rank : Module.finrank K H = extDim n q - 1)
    (hM_ne : M_hyp ≠ 0) (hH_ker : H = LinearMap.ker (dotForm M_hyp))
    (hEstA : ∀ (F : Type u) [Field F] [NumberField F] [Algebra K F]
      (y : Fin (extDim n q) → F), y ≠ 0 →
      c_unif * Q ^ (-((extDim n q : ℝ) * davenportGrid n q δ)) * Gstar ≤
        twistedHeight (liftForms K F (wedgeQForms q L)) (liftWeights K F c') Q y)
    (hEstB : twistedSubspaceDet (wedgeQForms q L) c' Q H ≤
      C_H * Q ^ ((extDim n q : ℝ) * davenportGrid n q δ) * Gstar ^ (extDim n q - 1))
    (hQ_filt :
      Real.log (C_H * ((q.factorial : ℝ) * M ^ q) ^ (2 * extDim n q * s) *
          (1 + ∑ j ∈ Finset.range (extDim n q), absMinkowskiConst j) /
          (min c_unif 1) ^ (extDim n q)) +
        (2 * (s : ℝ)) * Real.log (((2 ^ extDim n q * (extDim n q).factorial : ℕ) : ℝ)) +
        (extDim n q : ℝ) * Real.log 2 +
        (2 * (extDim n q : ℝ) * (s : ℝ)) * Real.log ((q.factorial : ℝ) * M ^ q) +
        (s : ℝ) * Real.log (extDim n q : ℝ) / 2 ≤
      (3 * (δ / (2 * (n : ℝ))) / (16 * (extDim n q : ℝ))) * Real.log Q)
    (hQ_bas :
      ((q.factorial : ℝ) * M ^ q) ^ s * absMinkowskiConst (extDim n q - 1) * C_H /
          c_unif ^ (extDim n q - 2) ≤
        Q ^ (3 * (δ / (2 * (n : ℝ))) / (16 * (extDim n q : ℝ)))) :
    H = maxWeightSubspace (wedgeQNormForms q L) c' Q ∨
      (davenportEta n q s δ * Real.log Q ≤ Height.logHeight M_hyp / Module.finrank ℚ K ∧
        ∃ (E' : Type u) (_ : Field E') (_ : NumberField E') (_ : Algebra K E')
          (b' : Fin (extDim n q - 1) → Fin (extDim n q) → E'),
          (∀ a, b' a ∈ liftSubmodule K E' H) ∧
          LinearIndependent E' b' ∧
          ∀ a, twistedHeight (liftForms K E' (wedgeQNormForms q L))
            (liftWeights K E' c') Q (b' a) ≤ Q ^ (-davenportEta n q s δ)) := by
  classical
  let N := extDim n q
  have hN2 : 2 ≤ N := by
    dsimp only [N]; rw [extDim_eq_choose]
    have : 2 ≤ n.choose 1 := by simp; omega
    have hq_le : q ≤ n - 1 := by omega
    rcases eq_or_lt_of_le hq1 with rfl | hqgt
    · exact this
    · have h2 := Nat.choose_succ_succ (n - 1) (q - 1)
      have hn_eq : (n - 1).succ = n := by omega
      have hq_eq : (q - 1).succ = q := by omega
      rw [hn_eq, hq_eq] at h2
      have hc1 : 1 ≤ (n - 1).choose (q - 1) := Nat.choose_pos (by omega)
      have hc2 : 1 ≤ (n - 1).choose q := Nat.choose_pos (by omega)
      omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hQpos : 0 < Q := zero_lt_one.trans hQ1
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ1
  let θ : ℝ := δ / (2 * (n : ℝ))
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  let ε_grid : ℝ := davenportGrid n q δ
  have hε_pos : 0 < ε_grid := davenportGrid_pos (by omega) (by omega) hδ
  have hN2_eps : (N : ℝ) ^ 2 * ε_grid = θ / (16 * (N : ℝ)) := by
    dsimp only [ε_grid, θ, N]
    rw [davenportGrid_def]
    have hN0 : (extDim n q : ℝ) ≠ 0 := hN_pos.ne'
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hG_le1 : Gstar ≤ 1 := hG_le.trans (Real.rpow_le_one_of_one_le_of_nonpos hQ1.le
    (by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ_pos.le) (by positivity)))
  let L_norm := wedgeQNormForms q L
  let M_norm : ℝ := (q.factorial : ℝ) * M ^ q
  have hMnorm1 : 1 ≤ M_norm := one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr (Nat.factorial_pos q)) (one_le_pow₀ hM1)
  have hMnorm_pos : 0 < M_norm := zero_lt_one.trans_le hMnorm1
  have hLnorm_li : ∀ v, LinearIndependent K (L_norm v) := wedgeQNormForms_linearIndependent hL
  have hLnorm_out : ∀ v ∉ S, L_norm v = coordForms K N v :=
    fun _ hv ↦ wedgeQNormForms_out hLout hv
  have hLnorm_one : ∀ v ∈ S, ∀ a, ∃ b, L_norm v a b = 1 :=
    fun v _ a ↦ wedgeQNormForms_exists_one hL v a
  have hLnorm_ht : ∀ v ∈ S, ∀ a, twistedHeight (coordForms K N) 0 1 (L_norm v a) ≤ M_norm :=
    fun _ hv a ↦ twistedHeight_wedgeQNormForms_row_le hL hLM hv a
  by_cases hH_eq : H = maxWeightSubspace L_norm c' Q
  · exact Or.inl hH_eq
  · right
    -- Step 1: Filtration height lower bound on `M_hyp`.
    let U : Submodule K (Fin N → K) := H ⊓ maxWeightSubspace L_norm c' Q
    have hU_lt : U < H := by
      refine lt_of_le_of_ne inf_le_left fun heq ↦ hH_eq ?_
      have hH_le : H ≤ maxWeightSubspace L_norm c' Q := heq ▸ inf_le_right
      have hne_top : maxWeightSubspace L_norm c' Q ≠ ⊤ :=
        maxWeightSubspace_ne_top (by omega : 1 ≤ extDim n q) hLnorm_li hc'_out hc'_sum hQ1.le
      have hmax_le : Module.finrank K (maxWeightSubspace L_norm c' Q) ≤ N - 1 := by
        have hlt : Module.finrank K (maxWeightSubspace L_norm c' Q) <
            Module.finrank K (Fin N → K) := Submodule.finrank_lt hne_top
        rw [Module.finrank_fin_fun] at hlt
        omega
      exact Submodule.eq_of_le_of_finrank_eq hH_le
        (le_antisymm (Submodule.finrank_mono hH_le) (by rw [hH_rank]; exact hmax_le))
    have hk_le : Module.finrank K U ≤ N - 2 := by
      have hlt : Module.finrank K U < Module.finrank K H := Submodule.finrank_lt_finrank_of_lt hU_lt
      omega
    set k := Module.finrank K U
    let A_max : ℝ := 1 + ∑ j ∈ Finset.range N, absMinkowskiConst j
    have hA_max_pos : 0 < A_max := by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, absMinkowskiConst j :=
        Finset.sum_nonneg fun j _ ↦ (absMinkowskiConst_pos j).le
      dsimp only [A_max]; linarith
    let c_min : ℝ := min c_unif 1
    have hc_min_pos : 0 < c_min := lt_min hc_unif_pos zero_lt_one
    have hc_min_le1 : c_min ≤ 1 := min_le_right _ _
    have hc_min_le : c_min ≤ c_unif := min_le_left _ _
    -- Lower bound on `twistedSubspaceDet (wedgeQForms q L) c' Q U`.
    have hdet_U_low :
        (c_min ^ N / A_max) * Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) * Gstar ^ k ≤
          twistedSubspaceDet (wedgeQForms q L) c' Q U := by
      by_cases hk0 : k = 0
      · have hU_bot : U = ⊥ := Submodule.finrank_eq_zero.mp hk0
        rw [hU_bot, twistedSubspaceDet_bot, hk0]
        simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, pow_zero, mul_one]
        have h1 : c_min ^ N ≤ 1 := pow_le_one₀ hc_min_pos.le hc_min_le1
        have h2 : 1 ≤ A_max := by
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, absMinkowskiConst j :=
            Finset.sum_nonneg fun j _ ↦ (absMinkowskiConst_pos j).le
          dsimp only [A_max]; linarith
        exact (div_le_one hA_max_pos).mpr (h1.trans h2)
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        obtain ⟨E_u, _, _, _, v_u, _, hvu_li, hvu_prod⟩ :=
          exists_basis_twistedHeight_prod_le hk1 (wedgeQForms_linearIndependent hL)
            (fun _ hv ↦ wedgeQForms_out hLout hv) hc'_out hQpos (V := U) rfl
        have hprod_low : (c_unif * Q ^ (-((N : ℝ) * ε_grid)) * Gstar) ^ k ≤
            ∏ j : Fin k, twistedHeight (liftForms K E_u (wedgeQForms q L))
              (liftWeights K E_u c') Q (v_u j) := by
          calc (c_unif * Q ^ (-((N : ℝ) * ε_grid)) * Gstar) ^ k
              = ∏ _j : Fin k, (c_unif * Q ^ (-((N : ℝ) * ε_grid)) * Gstar) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ j : Fin k, twistedHeight (liftForms K E_u (wedgeQForms q L))
                  (liftWeights K E_u c') Q (v_u j) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
                  hEstA E_u (v_u j) (hvu_li.ne_zero j)
        have hpow_split : (c_unif * Q ^ (-((N : ℝ) * ε_grid)) * Gstar) ^ k =
            c_unif ^ k * Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) * Gstar ^ k := by
          have hq : (Q ^ (-((N : ℝ) * ε_grid))) ^ k =
              Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]
            congr 1; ring
          rw [mul_pow, mul_pow, hq]
        have hAk_le : absMinkowskiConst k ≤ A_max := by
          have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
          have h1 := Finset.single_le_sum (f := absMinkowskiConst)
            (fun j _ ↦ (absMinkowskiConst_pos j).le) hk_mem
          dsimp only [A_max]; linarith
        have hcmin_pow : c_min ^ N ≤ c_unif ^ k := by
          calc c_min ^ N ≤ c_min ^ k := pow_le_pow_of_le_one hc_min_pos.le hc_min_le1 (by omega)
            _ ≤ c_unif ^ k := pow_le_pow_left₀ hc_min_pos.le hc_min_le k
        have hdet_nn : 0 ≤ twistedSubspaceDet (wedgeQForms q L) c' Q U :=
          (twistedSubspaceDet_pos hQpos (wedgeQForms_linearIndependent hL) U).le
        have hcomb := hprod_low.trans hvu_prod
        rw [hpow_split] at hcomb
        have hstep : c_min ^ N * Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) * Gstar ^ k ≤
            A_max * twistedSubspaceDet (wedgeQForms q L) c' Q U := by
          calc c_min ^ N * Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) * Gstar ^ k
              ≤ c_unif ^ k * Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) * Gstar ^ k := by
                gcongr
            _ ≤ absMinkowskiConst k * twistedSubspaceDet (wedgeQForms q L) c' Q U := hcomb
            _ ≤ A_max * twistedSubspaceDet (wedgeQForms q L) c' Q U :=
                mul_le_mul_of_nonneg_right hAk_le hdet_nn
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        exact (div_le_iff₀ hA_max_pos).mpr (by linarith)
    -- Pass from `wedgeQForms` to `wedgeQNormForms` and divide.
    have hBH := (twistedSubspaceDet_wedgeQNormForms_bounds hL hLout hc'_out hLnorm hLM hM1
      hQpos H).2
    have hBU := (twistedSubspaceDet_wedgeQNormForms_bounds hL hLout hc'_out hLnorm hLM hM1
      hQpos U).1
    let C_filt : ℝ := C_H * M_norm ^ (2 * N * s) * A_max / c_min ^ N
    have hCfilt_pos : 0 < C_filt := by dsimp only [C_filt]; positivity
    let B_filt : ℝ := C_filt * Q ^ (-(7 * θ / (16 * (N : ℝ))))
    have hBfilt_pos : 0 < B_filt := by dsimp only [B_filt]; positivity
    have hratio :
        twistedSubspaceDet L_norm c' Q H ≤ B_filt * twistedSubspaceDet L_norm c' Q U := by
      have hBU_mul : twistedSubspaceDet (wedgeQForms q L) c' Q U ≤
          M_norm ^ (k * S.card) * twistedSubspaceDet L_norm c' Q U := by
        have hBpos : 0 < M_norm ^ (k * S.card) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hBU hBpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hBpos.ne', one_mul] at h1
      have hMpow_le : M_norm ^ ((N - 1) * S.card) * M_norm ^ (k * S.card) ≤
          M_norm ^ (2 * N * s) := by
        rw [← pow_add]
        refine pow_le_pow_right₀ hMnorm1 ?_
        have h1 : (N - 1) * S.card + k * S.card = (N - 1 + k) * S.card := by ring
        rw [h1]
        exact Nat.mul_le_mul (by omega) hS_card
      have hG_pow : Gstar ^ (N - 1) / Gstar ^ k ≤ Q ^ (-θ / (2 * (N : ℝ))) := by
        have hsub : N - 1 = (N - 1 - k) + k := by omega
        rw [hsub, pow_add, mul_div_cancel_right₀ _ (pow_pos hG_pos k).ne']
        have hge1 : 1 ≤ N - 1 - k := by omega
        exact (pow_le_of_le_one hG_pos.le hG_le1 (by omega : N - 1 - k ≠ 0)).trans hG_le
      have hQ_eps : Q ^ ((N : ℝ) * ε_grid) / Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) ≤
          Q ^ (θ / (16 * (N : ℝ))) := by
        rw [← Real.rpow_sub hQpos, sub_neg_eq_add]
        refine Real.rpow_le_rpow_of_exponent_le hQ1.le ?_
        have hk1_le : (k : ℝ) + 1 ≤ (N : ℝ) := by
          have : k + 1 ≤ N := by omega
          exact_mod_cast this
        calc (N : ℝ) * ε_grid + (k : ℝ) * ((N : ℝ) * ε_grid)
            = ((k : ℝ) + 1) * ((N : ℝ) * ε_grid) := by ring
          _ ≤ (N : ℝ) * ((N : ℝ) * ε_grid) :=
              mul_le_mul_of_nonneg_right hk1_le (by positivity)
          _ = (N : ℝ) ^ 2 * ε_grid := by ring
          _ = θ / (16 * (N : ℝ)) := hN2_eps
      have hdet_U_pos : 0 < twistedSubspaceDet (wedgeQForms q L) c' Q U :=
        lt_of_lt_of_le (by positivity) hdet_U_low
      have hH_div_U : twistedSubspaceDet (wedgeQForms q L) c' Q H ≤
          (C_H * A_max / c_min ^ N) * Q ^ (-(7 * θ / (16 * (N : ℝ)))) *
            twistedSubspaceDet (wedgeQForms q L) c' Q U := by
        have h1 : C_H * Q ^ ((N : ℝ) * ε_grid) * Gstar ^ (N - 1) ≤
            (C_H * A_max / c_min ^ N) * Q ^ (-(7 * θ / (16 * (N : ℝ)))) *
              ((c_min ^ N / A_max) * Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) * Gstar ^ k) := by
          have hqprod : Q ^ ((N : ℝ) * ε_grid) / Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) *
              (Gstar ^ (N - 1) / Gstar ^ k) ≤ Q ^ (-(7 * θ / (16 * (N : ℝ)))) := by
            calc Q ^ ((N : ℝ) * ε_grid) / Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) *
                  (Gstar ^ (N - 1) / Gstar ^ k)
                ≤ Q ^ (θ / (16 * (N : ℝ))) * Q ^ (-θ / (2 * (N : ℝ))) :=
                  mul_le_mul hQ_eps hG_pow (by positivity) (by positivity)
              _ = Q ^ (θ / (16 * (N : ℝ)) + -θ / (2 * (N : ℝ))) :=
                    (Real.rpow_add hQpos _ _).symm
              _ = Q ^ (-(7 * θ / (16 * (N : ℝ)))) := by congr 1; ring
          have hmul := mul_le_mul_of_nonneg_left hqprod
            (show 0 ≤ C_H * Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) * Gstar ^ k by positivity)
          have hlhs : C_H * Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) * Gstar ^ k *
              (Q ^ ((N : ℝ) * ε_grid) / Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) *
                (Gstar ^ (N - 1) / Gstar ^ k)) =
              C_H * Q ^ ((N : ℝ) * ε_grid) * Gstar ^ (N - 1) := by
            have hq0 : Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) ≠ 0 :=
              (Real.rpow_pos_of_pos hQpos _).ne'
            have hg0 : Gstar ^ k ≠ 0 := (pow_pos hG_pos k).ne'
            field_simp
          have hrhs : C_H * Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) * Gstar ^ k *
              Q ^ (-(7 * θ / (16 * (N : ℝ)))) =
              (C_H * A_max / c_min ^ N) * Q ^ (-(7 * θ / (16 * (N : ℝ)))) *
              ((c_min ^ N / A_max) * Q ^ (-((k : ℝ) * ((N : ℝ) * ε_grid))) * Gstar ^ k) := by
            have hc0 : c_min ^ N ≠ 0 := (pow_pos hc_min_pos N).ne'
            have ha0 : A_max ≠ 0 := hA_max_pos.ne'
            field_simp
          linarith
        exact hEstB.trans (h1.trans (mul_le_mul_of_nonneg_left hdet_U_low (by positivity)))
      calc twistedSubspaceDet L_norm c' Q H
          ≤ M_norm ^ ((N - 1) * S.card) * twistedSubspaceDet (wedgeQForms q L) c' Q H := by
            simpa only [hH_rank] using hBH
        _ ≤ M_norm ^ ((N - 1) * S.card) *
              ((C_H * A_max / c_min ^ N) * Q ^ (-(7 * θ / (16 * (N : ℝ)))) *
                twistedSubspaceDet (wedgeQForms q L) c' Q U) :=
            mul_le_mul_of_nonneg_left hH_div_U (by positivity)
        _ ≤ M_norm ^ ((N - 1) * S.card) *
              ((C_H * A_max / c_min ^ N) * Q ^ (-(7 * θ / (16 * (N : ℝ)))) *
                (M_norm ^ (k * S.card) * twistedSubspaceDet L_norm c' Q U)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBU_mul (by positivity))
              (by positivity)
        _ = (M_norm ^ ((N - 1) * S.card) * M_norm ^ (k * S.card)) *
              ((C_H * A_max / c_min ^ N) * Q ^ (-(7 * θ / (16 * (N : ℝ)))) *
                twistedSubspaceDet L_norm c' Q U) := by ring
        _ ≤ M_norm ^ (2 * N * s) *
              ((C_H * A_max / c_min ^ N) * Q ^ (-(7 * θ / (16 * (N : ℝ)))) *
                twistedSubspaceDet L_norm c' Q U) :=
            mul_le_mul_of_nonneg_right hMpow_le
              (mul_nonneg (by positivity) (twistedSubspaceDet_pos hQpos hLnorm_li U).le)
        _ = B_filt * twistedSubspaceDet L_norm c' Q U := by
            dsimp only [B_filt, C_filt]; ring
    have hfilt := subspaceLogHeight_ge_of_twistedSubspaceDet_le hLnorm_li hLnorm_out hc'_out
      hLnorm_one hLnorm_ht hMnorm1 hQ1.le hBfilt_pos H hratio
    have hlogB : Real.log B_filt = Real.log C_filt - (7 * θ / (16 * (N : ℝ))) * Real.log Q := by
      dsimp only [B_filt]
      rw [Real.log_mul hCfilt_pos.ne' (Real.rpow_pos_of_pos hQpos _).ne', Real.log_rpow hQpos]
      ring
    rw [hlogB] at hfilt
    have hker_ht : H.subspaceLogHeight ≤
        Real.log (N : ℝ) / 2 + Height.logHeight M_hyp / Module.finrank ℚ K := by
      rw [hH_ker]
      exact subspaceLogHeight_ker_dotForm_le hM_ne
    have hS_le_s : (S.card : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hS_card
    have hlog_Mhyp_nn : 0 ≤ Height.logHeight M_hyp / Module.finrank ℚ K := by
      rw [Height.logHeight_eq_log_mulHeight]
      exact div_nonneg (Real.log_nonneg (Height.one_le_mulHeight _)) (Nat.cast_nonneg _)
    have hC2N_ge1 : (1 : ℝ) ≤ ((2 ^ N * N.factorial : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.mul_pos (Nat.two_pow_pos N) (Nat.factorial_pos N))
    have hS_terms :
        (2 * (S.card : ℝ)) * Real.log ((2 ^ N * N.factorial : ℕ) : ℝ) +
          (N : ℝ) * Real.log 2 +
          (2 * (N : ℝ) * (S.card : ℝ)) * Real.log M_norm +
          (S.card : ℝ) * (Real.log (N : ℝ) / 2) ≤
        (2 * (s : ℝ)) * Real.log ((2 ^ N * N.factorial : ℕ) : ℝ) +
          (N : ℝ) * Real.log 2 +
          (2 * (N : ℝ) * (s : ℝ)) * Real.log M_norm +
          (s : ℝ) * Real.log (N : ℝ) / 2 := by
      have h1 : 0 ≤ Real.log ((2 ^ N * N.factorial : ℕ) : ℝ) := Real.log_nonneg hC2N_ge1
      have h2 : 0 ≤ Real.log M_norm := Real.log_nonneg hMnorm1
      have h3 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
      have ht1 : (2 * (S.card : ℝ)) * Real.log ((2 ^ N * N.factorial : ℕ) : ℝ) ≤
          (2 * (s : ℝ)) * Real.log ((2 ^ N * N.factorial : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) h1
      have ht2 : (2 * (N : ℝ) * (S.card : ℝ)) * Real.log M_norm ≤
          (2 * (N : ℝ) * (s : ℝ)) * Real.log M_norm :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hS_le_s (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))) h2
      have ht3 : (S.card : ℝ) * (Real.log (N : ℝ) / 2) ≤ (s : ℝ) * Real.log (N : ℝ) / 2 := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hS_le_s (by linarith)
      linarith
    have hS_ht_le : (S.card : ℝ) * H.subspaceLogHeight ≤
        (S.card : ℝ) * (Real.log (N : ℝ) / 2) +
          (s : ℝ) * (Height.logHeight M_hyp / Module.finrank ℚ K) := by
      have h1 := mul_le_mul_of_nonneg_left hker_ht (by positivity : (0 : ℝ) ≤ S.card)
      rw [mul_add] at h1
      have h2 : (S.card : ℝ) * (Height.logHeight M_hyp / Module.finrank ℚ K) ≤
          (s : ℝ) * (Height.logHeight M_hyp / Module.finrank ℚ K) :=
        mul_le_mul_of_nonneg_right hS_le_s hlog_Mhyp_nn
      linarith
    have hQ_filt' :
        Real.log C_filt +
          (2 * (s : ℝ)) * Real.log (((2 ^ N * N.factorial : ℕ) : ℝ)) +
          (N : ℝ) * Real.log 2 +
          (2 * (N : ℝ) * (s : ℝ)) * Real.log M_norm +
          (s : ℝ) * Real.log (N : ℝ) / 2 ≤
        (3 * θ / (16 * (N : ℝ))) * Real.log Q := hQ_filt
    have hMhyp_lower : davenportEta n q s δ * Real.log Q ≤
        Height.logHeight M_hyp / Module.finrank ℚ K := by
      have hstep : (4 * θ / (16 * (N : ℝ))) * Real.log Q ≤
          (s : ℝ) * (Height.logHeight M_hyp / Module.finrank ℚ K) := by
        have h7 : (7 * θ / (16 * (N : ℝ))) * Real.log Q -
            (3 * θ / (16 * (N : ℝ))) * Real.log Q =
            (4 * θ / (16 * (N : ℝ))) * Real.log Q := by ring
        linarith [hfilt, hS_terms, hS_ht_le, hQ_filt', h7]
      have hs1 : 1 ≤ s := hS_pos.trans hS_card
      have hs_max : (max s 1 : ℕ) = s := max_eq_left hs1
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
      have heta_eq : davenportEta n q s δ = θ / (4 * (N : ℝ) * (s : ℝ)) := by
        rw [davenportEta_def, hs_max]
        dsimp only [θ, N]
        ring
      rw [heta_eq]
      have : (θ / (4 * (N : ℝ) * (s : ℝ))) * Real.log Q =
          ((4 * θ / (16 * (N : ℝ))) * Real.log Q) / (s : ℝ) := by
        have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
        have hs0 : (s : ℝ) ≠ 0 := hs_pos.ne'
        field_simp
        ring
      rw [this]
      exact (div_le_iff₀ hs_pos).mpr (by linarith)
    -- Step 2: Small shifted basis of `H` via `exists_basis_twistedHeight_prod_le`.
    have hN1_pos : 1 ≤ N - 1 := by omega
    obtain ⟨E', _, _, _, b', hb'_mem, hb'_li, hb'_prod⟩ :=
      exists_basis_twistedHeight_prod_le hN1_pos (wedgeQForms_linearIndependent hL)
        (fun _ hv ↦ wedgeQForms_out hLout hv) hc'_out hQpos hH_rank
    refine ⟨hMhyp_lower, E', ‹_›, ‹_›, ‹_›, b', hb'_mem, hb'_li, fun a₀ ↦ ?_⟩
    have hother_low : (c_unif * Q ^ (-((N : ℝ) * ε_grid)) * Gstar) ^ (N - 2) ≤
        ∏ a ∈ Finset.univ.erase a₀,
          twistedHeight (liftForms K E' (wedgeQForms q L)) (liftWeights K E' c') Q (b' a) := by
      calc (c_unif * Q ^ (-((N : ℝ) * ε_grid)) * Gstar) ^ (N - 2)
          = ∏ _a ∈ Finset.univ.erase a₀, (c_unif * Q ^ (-((N : ℝ) * ε_grid)) * Gstar) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a₀),
              Finset.card_univ, Fintype.card_fin]
            congr 1
        _ ≤ ∏ a ∈ Finset.univ.erase a₀,
              twistedHeight (liftForms K E' (wedgeQForms q L)) (liftWeights K E' c') Q (b' a) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a _ ↦
              hEstA E' (b' a) (hb'_li.ne_zero a)
    have hprod_split :
        twistedHeight (liftForms K E' (wedgeQForms q L)) (liftWeights K E' c') Q (b' a₀) *
          (c_unif * Q ^ (-((N : ℝ) * ε_grid)) * Gstar) ^ (N - 2) ≤
        absMinkowskiConst (N - 1) *
          (C_H * Q ^ ((N : ℝ) * ε_grid) * Gstar ^ (N - 1)) := by
      calc twistedHeight (liftForms K E' (wedgeQForms q L)) (liftWeights K E' c') Q (b' a₀) *
              (c_unif * Q ^ (-((N : ℝ) * ε_grid)) * Gstar) ^ (N - 2)
          ≤ twistedHeight (liftForms K E' (wedgeQForms q L)) (liftWeights K E' c') Q (b' a₀) *
              ∏ a ∈ Finset.univ.erase a₀,
                twistedHeight (liftForms K E' (wedgeQForms q L)) (liftWeights K E' c') Q (b' a) :=
            mul_le_mul_of_nonneg_left hother_low (twistedHeight_nonneg hQpos.le _)
        _ = ∏ a : Fin (N - 1),
              twistedHeight (liftForms K E' (wedgeQForms q L)) (liftWeights K E' c') Q (b' a) :=
            Finset.mul_prod_erase Finset.univ
              (fun a : Fin (N - 1) ↦
                twistedHeight (liftForms K E' (wedgeQForms q L)) (liftWeights K E' c') Q (b' a))
              (Finset.mem_univ a₀)
        _ ≤ absMinkowskiConst (N - 1) * twistedSubspaceDet (wedgeQForms q L) c' Q H := hb'_prod
        _ ≤ absMinkowskiConst (N - 1) * (C_H * Q ^ ((N : ℝ) * ε_grid) * Gstar ^ (N - 1)) :=
            mul_le_mul_of_nonneg_left hEstB (absMinkowskiConst_pos _).le
    have hba0_hat :
        twistedHeight (liftForms K E' (wedgeQForms q L)) (liftWeights K E' c') Q (b' a₀) ≤
          (absMinkowskiConst (N - 1) * C_H / c_unif ^ (N - 2)) *
            Q ^ (-(7 * θ / (16 * (N : ℝ)))) := by
      have hden_pos : 0 < (c_unif * Q ^ (-((N : ℝ) * ε_grid)) * Gstar) ^ (N - 2) := by positivity
      have hdiv := (le_div_iff₀ hden_pos).mpr hprod_split
      refine hdiv.trans ?_
      have hpow_den : (c_unif * Q ^ (-((N : ℝ) * ε_grid)) * Gstar) ^ (N - 2) =
          c_unif ^ (N - 2) * Q ^ (-(((N - 2 : ℕ) : ℝ) * ((N : ℝ) * ε_grid))) *
            Gstar ^ (N - 2) := by
        have hq : (Q ^ (-((N : ℝ) * ε_grid))) ^ (N - 2) =
            Q ^ (-(((N - 2 : ℕ) : ℝ) * ((N : ℝ) * ε_grid))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]
          congr 1; ring
        rw [mul_pow, mul_pow, hq]
      have hG_div : Gstar ^ (N - 1) / Gstar ^ (N - 2) = Gstar := by
        have hsub : N - 1 = 1 + (N - 2) := by omega
        rw [hsub, pow_add, pow_one, mul_div_cancel_right₀ _ (pow_pos hG_pos _).ne']
      have hQ_div : Q ^ ((N : ℝ) * ε_grid) /
            Q ^ (-(((N - 2 : ℕ) : ℝ) * ((N : ℝ) * ε_grid))) ≤
            Q ^ (θ / (16 * (N : ℝ))) := by
        rw [← Real.rpow_sub hQpos, sub_neg_eq_add]
        refine Real.rpow_le_rpow_of_exponent_le hQ1.le ?_
        have hle : ((N - 2 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
          have : (N - 2) + 1 ≤ N := by omega
          exact_mod_cast this
        calc (N : ℝ) * ε_grid + ((N - 2 : ℕ) : ℝ) * ((N : ℝ) * ε_grid)
            = (((N - 2 : ℕ) : ℝ) + 1) * ((N : ℝ) * ε_grid) := by ring
          _ ≤ (N : ℝ) * ((N : ℝ) * ε_grid) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = (N : ℝ) ^ 2 * ε_grid := by ring
          _ = θ / (16 * (N : ℝ)) := hN2_eps
      have hrew : absMinkowskiConst (N - 1) *
            (C_H * Q ^ ((N : ℝ) * ε_grid) * Gstar ^ (N - 1)) /
            (c_unif * Q ^ (-((N : ℝ) * ε_grid)) * Gstar) ^ (N - 2) =
          (absMinkowskiConst (N - 1) * C_H / c_unif ^ (N - 2)) *
            ((Q ^ ((N : ℝ) * ε_grid) /
                Q ^ (-(((N - 2 : ℕ) : ℝ) * ((N : ℝ) * ε_grid)))) *
              (Gstar ^ (N - 1) / Gstar ^ (N - 2))) := by
        rw [hpow_den]
        have hc0 : c_unif ^ (N - 2) ≠ 0 := (pow_pos hc_unif_pos _).ne'
        have hq0 : Q ^ (-(((N - 2 : ℕ) : ℝ) * ((N : ℝ) * ε_grid))) ≠ 0 :=
          (Real.rpow_pos_of_pos hQpos _).ne'
        have hg0 : Gstar ^ (N - 2) ≠ 0 := (pow_pos hG_pos _).ne'
        field_simp
      rw [hrew, hG_div]
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (mul_nonneg (absMinkowskiConst_pos _).le hCH_pos.le)
          (pow_nonneg hc_unif_pos.le _))
      calc (Q ^ ((N : ℝ) * ε_grid) /
              Q ^ (-(((N - 2 : ℕ) : ℝ) * ((N : ℝ) * ε_grid)))) * Gstar
          ≤ Q ^ (θ / (16 * (N : ℝ))) * Q ^ (-θ / (2 * (N : ℝ))) :=
            mul_le_mul hQ_div hG_le hG_pos.le (by positivity)
        _ = Q ^ (θ / (16 * (N : ℝ)) + -θ / (2 * (N : ℝ))) := (Real.rpow_add hQpos _ _).symm
        _ = Q ^ (-(7 * θ / (16 * (N : ℝ)))) := by congr 1; ring
    have hnorm_b := (twistedHeight_wedgeQNormForms_bounds (E := E') hL hLout hc'_out hLnorm hLM
      hM1 hQpos (b' a₀)).2
    have hMpow_s : M_norm ^ S.card ≤ M_norm ^ s := pow_le_pow_right₀ hMnorm1 hS_card
    have heta_le : davenportEta n q s δ ≤ θ / (4 * (N : ℝ)) := by
      have hs1 : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (le_max_right s 1)
      have heta_eq : davenportEta n q s δ = θ / (4 * (N : ℝ) * ((max s 1 : ℕ) : ℝ)) := by
        rw [davenportEta_def]; dsimp only [θ, N]; ring
      rw [heta_eq]
      have hden_le : 4 * (N : ℝ) ≤ 4 * (N : ℝ) * ((max s 1 : ℕ) : ℝ) :=
        le_mul_of_one_le_right (by positivity) hs1
      exact div_le_div_of_nonneg_left hθ_pos.le (by positivity) hden_le
    calc twistedHeight (liftForms K E' L_norm) (liftWeights K E' c') Q (b' a₀)
        ≤ M_norm ^ S.card *
            twistedHeight (liftForms K E' (wedgeQForms q L)) (liftWeights K E' c') Q (b' a₀) :=
          hnorm_b
      _ ≤ M_norm ^ s *
            ((absMinkowskiConst (N - 1) * C_H / c_unif ^ (N - 2)) *
              Q ^ (-(7 * θ / (16 * (N : ℝ))))) :=
          mul_le_mul hMpow_s hba0_hat (twistedHeight_nonneg hQpos.le _) (by positivity)
      _ = (M_norm ^ s * absMinkowskiConst (N - 1) * C_H / c_unif ^ (N - 2)) *
            Q ^ (-(7 * θ / (16 * (N : ℝ)))) := by ring
      _ ≤ Q ^ (3 * θ / (16 * (N : ℝ))) * Q ^ (-(7 * θ / (16 * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_right hQ_bas (Real.rpow_nonneg hQpos.le _)
      _ = Q ^ (3 * θ / (16 * (N : ℝ)) + -(7 * θ / (16 * (N : ℝ)))) :=
          (Real.rpow_add hQpos _ _).symm
      _ = Q ^ (-(θ / (4 * (N : ℝ)))) := by congr 1; ring
      _ ≤ Q ^ (-davenportEta n q s δ) :=
          Real.rpow_le_rpow_of_exponent_le hQ1.le (neg_le_neg heta_le)

/-! ### Main Theorem: Davenport Shift Bucket Reduction -/

/-- **Davenport Shift Bucket Theorem**: for any nonzero `x ∈ K^n` satisfying
`twistedHeight L c Q x ≤ Q ^ (-δ)` at a sufficiently large scale `Q ≥ C_sh * M ^ E_sh`
(with `C_sh, E_sh` depending ONLY on `(n, s, C_c, δ)`), there exists a finite bucket datum
`(p, v₀, π, k_shift)` (fixing the shifted exterior weights `c'` independently of `Q` and `x`),
a proper `K`-subspace `V ≤ K^n` of rank `p.1 + 1` containing `x`, and its exterior hyperplane
`H = ker (dotForm M_hyp) ≤ K^N` uniquely determining `V`, such that EITHER:
- `H = maxWeightSubspace (wedgeQNormForms q L) c' Q`, OR
- `H` has large logarithmic height
  `Height.logHeight M_hyp / [K : ℚ] ≥ davenportEta n q s δ * log Q`
  AND admits a basis over an extension `E' / K` of shifted twisted height
  `≤ Q ^ (-davenportEta n q s δ)`. -/
theorem exists_davenport_shift_bucket.{u}
    {n s : ℕ} (hn : 2 ≤ n) {C_c δ : ℝ} (hCc : 1 ≤ C_c) (hδ : 0 < δ) :
    ∃ (C_sh E_sh : ℝ), 1 ≤ C_sh ∧ 0 ≤ E_sh ∧
      ∀ (K : Type u) [Field K] [NumberField K]
        (S : Finset (Place K)) (_ : S.card ≤ s)
        (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ)
        (M Q : ℝ), 1 ≤ M → C_sh * M ^ E_sh ≤ Q →
        (∀ v, LinearIndependent K (L v)) →
        (∀ v ∉ S, L v = coordForms K n v) →
        (∀ v ∈ S, ∀ i, ∃ j, L v i j = 1) →
        (∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M) →
        (∀ v ∉ S, c v = 0) →
        (∑ v ∈ S, ∑ i : Fin n, c v i = 0) →
        (∑ v ∈ S, ∑ i : Fin n, |c v i| ≤ C_c) →
        ∀ x : Fin n → K, x ≠ 0 → twistedHeight L c Q x ≤ Q ^ (-δ) →
        ∃ (p : Fin (n - 1)),
          let p' := p.1 + 1
          let q := n - p'
          let N := extDim n q
          ∃ (v₀ : Place K) (π : Equiv.Perm (Fin N)) (k_shift : Fin N → ℤ)
            (V : Submodule K (Fin n → K)) (H : Submodule K (Fin N → K)) (M_hyp : Fin N → K),
          let c' := shiftWeights (wedgeQWeights q c) v₀ π
            (fun a ↦ (k_shift a : ℝ) * davenportGrid n q δ)
          v₀ ∈ S ∧
          2 ≤ N ∧
          (∀ a, |k_shift a| ≤ (davenportBoxRadius n q C_c δ : ℤ)) ∧
          ∑ a, k_shift a = 0 ∧
          ∑ v ∈ S, ∑ a : Fin N, |c' v a| ≤ davenportWeightBound n q C_c δ ∧
          Module.finrank K V = p' ∧
          x ∈ V ∧
          (∀ u : Fin n → K, u ∈ V ↔
            ∀ (ω : Fin q → Fin n → K) (b : Fin q), ω b = u → extPlucker ω ∈ H) ∧
          M_hyp ≠ 0 ∧
          H = LinearMap.ker (dotForm M_hyp) ∧
          (H = maxWeightSubspace (wedgeQNormForms q L) c' Q ∨
            (davenportEta n q s δ * Real.log Q ≤
                Height.logHeight M_hyp / Module.finrank ℚ K ∧
              ∃ (E' : Type u) (_ : Field E') (_ : NumberField E') (_ : Algebra K E')
                (b' : Fin (N - 1) → Fin N → E'),
                (∀ a, b' a ∈ liftSubmodule K E' H) ∧
                LinearIndependent E' b' ∧
                ∀ a, twistedHeight (liftForms K E' (wedgeQNormForms q L))
                  (liftWeights K E' c') Q (b' a) ≤ Q ^ (-davenportEta n q s δ))) := by
  classical
  obtain ⟨C_cl, E_cl, hCcl1, hEcl0, hcluster_thm⟩ :=
    exists_exterior_cluster_flag.{u} (n := n) (s := s) hn hCc hδ
  let θ : ℝ := δ / (2 * (n : ℝ))
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  -- Per-`q` threshold functions (valid for all `q ∈ Finset.Icc 1 (n - 1)`).
  let c_unif_fn (q : ℕ) : ℝ :=
    extClusterLowerConst n q / (max 1 (extDim n q : ℝ)) ^ (extDim n q + 2)
  let C_H_fn (q : ℕ) : ℝ :=
    ((extDim n q - 1).factorial : ℝ) *
      ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) ^ (extDim n q - 1)
  let A_max_fn (q : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range (extDim n q), absMinkowskiConst j
  let C_G_fn (q : ℕ) : ℝ :=
    (absMinkowskiConst n * (n.factorial : ℝ) ^ s) ^ ((n - 1).choose (q - 1))
  let E_G_fn (q : ℕ) : ℝ := ((n * s * (n - 1).choose (q - 1) : ℕ) : ℝ)
  let C_filt0_fn (q : ℕ) : ℝ :=
    C_H_fn q * (q.factorial : ℝ) ^ (2 * extDim n q * s) * A_max_fn q /
      (min (c_unif_fn q) 1) ^ (extDim n q)
  let A_filt_fn (q : ℕ) : ℝ :=
    max 0 (Real.log (C_filt0_fn q)) +
      (2 * (s : ℝ)) * Real.log (((2 ^ extDim n q * (extDim n q).factorial : ℕ) : ℝ)) +
      (extDim n q : ℝ) * Real.log 2 +
      (2 * (extDim n q : ℝ) * (s : ℝ)) * Real.log (q.factorial : ℝ) +
      (s : ℝ) * Real.log (max 1 (extDim n q : ℝ)) / 2
  let E_filt_fn (q : ℕ) : ℝ := (4 * (q : ℝ) * (extDim n q : ℝ) * (s : ℝ))
  let C_bas0_fn (q : ℕ) : ℝ :=
    (q.factorial : ℝ) ^ s * absMinkowskiConst (extDim n q - 1) * C_H_fn q /
      (c_unif_fn q) ^ (extDim n q - 2)
  let E_bas_fn (q : ℕ) : ℝ := ((q * s : ℕ) : ℝ)
  let C_q_fn (q : ℕ) : ℝ :=
    (max 1 (C_G_fn q)) ^ (2 / θ) +
    Real.exp ((16 * (extDim n q : ℝ) / (3 * θ)) * A_filt_fn q) +
    (max 1 (C_bas0_fn q)) ^ (16 * (extDim n q : ℝ) / (3 * θ))
  let E_q_fn (q : ℕ) : ℝ :=
    (2 / θ) * E_G_fn q +
    (16 * (extDim n q : ℝ) / (3 * θ)) * E_filt_fn q +
    (16 * (extDim n q : ℝ) / (3 * θ)) * E_bas_fn q
  let C_sh : ℝ := max (max 2 C_cl) (∑ q ∈ Finset.range n, C_q_fn q)
  let E_sh : ℝ := E_cl + ∑ q ∈ Finset.range n, E_q_fn q
  have hC_q_nn (q : ℕ) : 0 ≤ C_q_fn q := by dsimp only [C_q_fn]; positivity
  have hE_q_nn (q : ℕ) : 0 ≤ E_q_fn q := by
    dsimp only [E_q_fn, E_G_fn, E_filt_fn, E_bas_fn]; positivity
  have hCsh1 : 1 ≤ C_sh :=
    le_trans (by norm_num) (le_trans (le_max_left 2 C_cl) (le_max_left _ _))
  have hEsh0 : 0 ≤ E_sh := add_nonneg hEcl0 (Finset.sum_nonneg fun q _ ↦ hE_q_nn q)
  refine ⟨C_sh, E_sh, hCsh1, hEsh0, ?_⟩
  intro K _ _ S hS_card L c M Q hM1 hQ_ge hL hLout hLnorm hLM hcout hcsum hcabs x hx0 hx_small
  have hQ_ge_cl : C_cl * M ^ E_cl ≤ Q := by
    have h1 : C_cl ≤ C_sh := le_trans (le_max_right 2 C_cl) (le_max_left _ _)
    have h2 : M ^ E_cl ≤ M ^ E_sh := Real.rpow_le_rpow_of_exponent_le hM1
      (by linarith [Finset.sum_nonneg fun q (_ : q ∈ Finset.range n) ↦ hE_q_nn q])
    exact (mul_le_mul h1 h2 (by positivity) (by linarith)).trans hQ_ge
  have hQ2 : 2 ≤ Q := by
    have h1 : (2 : ℝ) ≤ C_sh := le_trans (le_max_left 2 C_cl) (le_max_left _ _)
    have h2 : (1 : ℝ) ≤ M ^ E_sh := Real.one_le_rpow hM1 hEsh0
    nlinarith
  have hQ1 : 1 < Q := by linarith
  have hQpos : 0 < Q := zero_lt_one.trans hQ1
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ1
  -- Invoke `exists_exterior_cluster_flag`.
  obtain ⟨p, v₀, V, H, e, ν, hv₀, hN2, hV_rank, hxV, hH_rank, hH_char, he_li, _, hν_pos,
    hν_mono, hν_gap, hprod_ν, hν_rat, hdet_H, hcluster⟩ :=
    hcluster_thm K S hS_card L c M Q hM1 hQ_ge_cl hL hLout hLnorm hLM hcout hcsum hcabs x hx0
      hx_small
  let p' := p.1 + 1
  let q := n - p'
  let N := extDim n q
  have hN2_N : 2 ≤ N := hN2
  have hlast_lt : N - 1 < N := by omega
  have hlt_N (a : Fin (N - 1)) : a.1 < N := by omega
  have hq1 : 1 ≤ q := by dsimp only [q, p']; omega
  have hqn : q < n := by dsimp only [q, p']; omega
  have hq_mem : q ∈ Finset.range n := Finset.mem_range.mpr hqn
  have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v₀, hv₀⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hQ_ge_q : C_q_fn q * M ^ E_q_fn q ≤ Q := by
    have h1 : C_q_fn q ≤ C_sh := le_trans
      (Finset.single_le_sum (fun j _ ↦ hC_q_nn j) hq_mem) (le_max_right _ _)
    have h2 : M ^ E_q_fn q ≤ M ^ E_sh := Real.rpow_le_rpow_of_exponent_le hM1 (by
      have h3 := Finset.single_le_sum (fun j _ ↦ hE_q_nn j) hq_mem
      linarith)
    exact (mul_le_mul h1 h2 (by positivity) (by linarith)).trans hQ_ge
  -- Construct `νstar` by dampening the top entry by `Q ^ (-θ)`.
  let νstar : Fin N → ℝ := fun a ↦ if a.1 < N - 1 then ν a else ν a * Q ^ (-θ)
  have hνstar_pos (a : Fin N) : 0 < νstar a := by
    dsimp only [νstar]; split_ifs
    · exact hν_pos a
    · exact mul_pos (hν_pos a) (Real.rpow_pos_of_pos hQpos _)
  have hνstar_le (a : Fin N) : νstar a ≤ ν a := by
    dsimp only [νstar]; split_ifs
    · exact le_rfl
    · exact mul_le_of_le_one_right (hν_pos a).le
        (Real.rpow_le_one_of_one_le_of_nonpos hQ1.le (neg_nonpos.mpr hθ_pos.le))
  have hνstar_mono : Monotone νstar := by
    intro a b hab
    dsimp only [νstar]
    split_ifs with ha hb hb
    · exact hν_mono hab
    · have hb_eq : b = ⟨N - 1, hlast_lt⟩ := Fin.ext (by dsimp only; have := b.isLt; omega)
      rw [hb_eq]
      have hgap := hν_gap ⟨a.1, ha⟩
      have hmul := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hQpos.le (-θ))
      have hexp : Q ^ (δ / (n : ℝ)) * Q ^ (-θ) = Q ^ θ := by
        rw [← Real.rpow_add hQpos]; congr 1; dsimp only [θ]; ring
      have hge1 : 1 ≤ Q ^ θ := Real.one_le_rpow hQ1.le hθ_pos.le
      calc ν a ≤ Q ^ θ * ν a := le_mul_of_one_le_left (hν_pos a).le hge1
        _ = Q ^ (δ / (n : ℝ)) * ν a * Q ^ (-θ) := by rw [← hexp]; ring
        _ ≤ ν ⟨N - 1, hlast_lt⟩ * Q ^ (-θ) := hmul
    · exfalso; have : a.1 ≤ b.1 := hab; omega
    · exact mul_le_mul_of_nonneg_right (hν_mono hab) (Real.rpow_nonneg hQpos.le _)
  let B_r : ℝ := (q : ℝ) * ((n : ℝ) * C_c + 1) + θ
  have hBr_pos : 0 < B_r := by dsimp only [B_r]; positivity
  have hνstar_rat (a b : Fin N) : νstar a / νstar b ≤ Q ^ B_r := by
    have hlow : ν b * Q ^ (-θ) ≤ νstar b := by
      dsimp only [νstar]; split_ifs
      · exact mul_le_of_le_one_right (hν_pos b).le
          (Real.rpow_le_one_of_one_le_of_nonpos hQ1.le (neg_nonpos.mpr hθ_pos.le))
      · exact le_rfl
    calc νstar a / νstar b
        ≤ ν a / (ν b * Q ^ (-θ)) :=
          div_le_div₀ (hν_pos a).le (hνstar_le a)
            (mul_pos (hν_pos b) (Real.rpow_pos_of_pos hQpos _)) hlow
      _ = (ν a / ν b) * Q ^ θ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg hQpos.le, neg_neg]
      _ ≤ Q ^ ((q : ℝ) * ((n : ℝ) * C_c + 1)) * Q ^ θ :=
          mul_le_mul_of_nonneg_right (hν_rat a b) (Real.rpow_nonneg hQpos.le _)
      _ = Q ^ B_r := (Real.rpow_add hQpos _ _).symm
  -- Round `νstar` onto the zero-sum integer grid.
  let ε_grid : ℝ := davenportGrid n q δ
  have hε_pos : 0 < ε_grid := davenportGrid_pos (by omega) (by omega) hδ
  obtain ⟨hG_pos, k_shift, hk_sum, hr'_mono, hk_abs, hr'_abs, hQr'⟩ :=
    davenport_grid_rounding hN2 hQ1 hε_pos hBr_pos hνstar_pos hνstar_mono hνstar_rat
  let Gstar : ℝ := (∏ a : Fin N, νstar a) ^ ((1 : ℝ) / (N : ℝ))
  let r' : Fin N → ℝ := fun a ↦ (k_shift a : ℝ) * ε_grid
  have hr'_sum : ∑ a : Fin N, r' a = 0 := by
    dsimp only [r']
    rw [← Finset.sum_mul, ← Int.cast_sum, hk_sum, Int.cast_zero, zero_mul]
  -- Bound `Gstar ≤ Q ^ (-θ / (2 * N))`.
  have hprod_νstar : ∏ a : Fin N, νstar a = Q ^ (-θ) * ∏ a : Fin N, ν a := by
    let last : Fin N := ⟨N - 1, by omega⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ last),
      ← Finset.mul_prod_erase Finset.univ ν (Finset.mem_univ last)]
    have hlast : νstar last = ν last * Q ^ (-θ) := by simp [νstar, last]
    have hrest : ∏ a ∈ Finset.univ.erase last, νstar a =
        ∏ a ∈ Finset.univ.erase last, ν a :=
      Finset.prod_congr rfl fun a ha ↦ by
        have hlt : a.1 < N - 1 := by
          have hne : a ≠ last := (Finset.mem_erase.mp ha).1
          have : a.1 ≠ N - 1 := fun h ↦ hne (Fin.ext h)
          omega
        simp [νstar, hlt]
    rw [hlast, hrest]; ring
  have hG_le : Gstar ≤ Q ^ (-θ / (2 * (N : ℝ))) := by
    have hprod_bound : ∏ a : Fin N, ν a ≤ Q ^ (θ / 2) := by
      have h1 : (absMinkowskiConst n * ((n.factorial : ℝ) * M ^ n) ^ s) ^
            (n - 1).choose (q - 1) = C_G_fn q * M ^ E_G_fn q := by
        dsimp only [C_G_fn, E_G_fn]
        rw [Real.rpow_natCast, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul,
          ← pow_mul, ← pow_mul, mul_assoc, Nat.mul_assoc]
      have h2 : C_G_fn q * M ^ E_G_fn q ≤ Q ^ (θ / 2) := by
        have hCq_ge : (max 1 (C_G_fn q)) ^ (2 / θ) ≤ C_q_fn q := by
          dsimp only [C_q_fn]
          have : 0 ≤ Real.exp ((16 * (extDim n q : ℝ) / (3 * θ)) * A_filt_fn q) :=
            (Real.exp_pos _).le
          have : 0 ≤ (max 1 (C_bas0_fn q)) ^ (16 * (extDim n q : ℝ) / (3 * θ)) := by positivity
          linarith
        have hEq_ge : (2 / θ) * E_G_fn q ≤ E_q_fn q := by
          dsimp only [E_q_fn, E_filt_fn, E_bas_fn]
          have : 0 ≤ (16 * (extDim n q : ℝ) / (3 * θ)) *
              (4 * (q : ℝ) * (extDim n q : ℝ) * (s : ℝ)) := by positivity
          have : 0 ≤ (16 * (extDim n q : ℝ) / (3 * θ)) * ((q * s : ℕ) : ℝ) := by positivity
          linarith
        have hQ_sub : ((max 1 (C_G_fn q)) * M ^ E_G_fn q) ^ (2 / θ) ≤ Q := by
          calc ((max 1 (C_G_fn q)) * M ^ E_G_fn q) ^ (2 / θ)
              = (max 1 (C_G_fn q)) ^ (2 / θ) * (M ^ E_G_fn q) ^ (2 / θ) :=
                Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) (by positivity)
            _ = (max 1 (C_G_fn q)) ^ (2 / θ) * M ^ ((2 / θ) * E_G_fn q) := by
                rw [← Real.rpow_mul (zero_le_one.trans hM1), mul_comm (E_G_fn q)]
            _ ≤ C_q_fn q * M ^ E_q_fn q :=
                mul_le_mul hCq_ge (Real.rpow_le_rpow_of_exponent_le hM1 hEq_ge)
                  (by positivity) (hC_q_nn q)
            _ ≤ Q := hQ_ge_q
        have hrpow := Real.rpow_le_rpow (by positivity) hQ_sub (by positivity : 0 ≤ θ / 2)
        rw [← Real.rpow_mul (by positivity), show (2 / θ) * (θ / 2) = 1 by field_simp,
          Real.rpow_one] at hrpow
        exact (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)).trans hrpow
      exact hprod_ν.trans (h1.symm ▸ h2)
    have hprod_le : ∏ a : Fin N, νstar a ≤ Q ^ (-(θ / 2)) := by
      rw [hprod_νstar]
      calc Q ^ (-θ) * ∏ a : Fin N, ν a
          ≤ Q ^ (-θ) * Q ^ (θ / 2) := mul_le_mul_of_nonneg_left hprod_bound (by positivity)
        _ = Q ^ (-θ + θ / 2) := (Real.rpow_add hQpos _ _).symm
        _ = Q ^ (-(θ / 2)) := by congr 1; ring
    calc Gstar = (∏ a : Fin N, νstar a) ^ ((1 : ℝ) / (N : ℝ)) := rfl
      _ ≤ (Q ^ (-(θ / 2))) ^ ((1 : ℝ) / (N : ℝ)) :=
          Real.rpow_le_rpow (Finset.prod_nonneg fun a _ ↦ (hνstar_pos a).le) hprod_le
            (by positivity)
      _ = Q ^ (-θ / (2 * (N : ℝ))) := by
          rw [← Real.rpow_mul hQpos.le]; congr 1; ring
  -- Apply weighted partial-pivoting row elimination at `v₀`.
  let Lhat := wedgeQForms q L
  let c₀ := wedgeQWeights q c
  have hLhat_li : ∀ v, LinearIndependent K (Lhat v) := wedgeQForms_linearIndependent hL
  have hLhat_out : ∀ v ∉ S, Lhat v = coordForms K N v := fun _ hv ↦ wedgeQForms_out hLout hv
  have hc₀_out : ∀ v ∉ S, c₀ v = 0 := fun _ hv ↦ wedgeQWeights_out hcout hv
  let Mmat : Matrix (Fin N) (Fin N) K := Matrix.of fun a b ↦ Lhat v₀ a ⬝ᵥ e b
  have hMmat_det : Mmat.det ≠ 0 := by
    have hfac : Mmat = Matrix.of (Lhat v₀) * (Matrix.of e)ᵀ := by
      ext a b
      simp [Mmat, Matrix.mul_apply, dotProduct]
    rw [hfac, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (det_of_linearIndependent_rows (hLhat_li v₀))
      (det_of_linearIndependent_rows he_li)
  obtain ⟨π, hα⟩ := exists_pivoted_elim_weighted v₀ Mmat (fun a ↦ Q ^ (-c₀ v₀ a))
    hMmat_det (fun a ↦ Real.rpow_pos_of_pos hQpos _)
  let c' := shiftWeights c₀ v₀ π r'
  have hc'_out : ∀ v ∉ S, c' v = 0 := fun _ hv ↦ shiftWeights_out hv₀ hc₀_out π r' hv
  have hc'_sum : ∑ v ∈ S, ∑ a : Fin N, c' v a = 0 := by
    rw [sum_shiftWeights S c₀ hv₀ π hr'_sum, sum_wedgeQWeights hq1 S c, hcsum, mul_zero]
  have hc'_abs : ∑ v ∈ S, ∑ a : Fin N, |c' v a| ≤ davenportWeightBound n q C_c δ := by
    have h1 := sum_abs_shiftWeights_le S c₀ hv₀ π r'
    have h2 : ∑ v ∈ S, ∑ a : Fin N, |c₀ v a| ≤ ((n - 1).choose (q - 1) : ℝ) * C_c :=
      (sum_abs_wedgeQWeights_le hq1 S c).trans
        (mul_le_mul_of_nonneg_left hcabs (Nat.cast_nonneg _))
    have hNε_le : (N : ℝ) * ε_grid ≤ θ := by
      have h1 : (N : ℝ) * ε_grid = θ / (16 * (N : ℝ) ^ 2) := by
        dsimp only [ε_grid, θ, N]
        rw [davenportGrid_def]
        have hN0 : (extDim n q : ℝ) ≠ 0 := hN_pos.ne'
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rw [h1]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hden : (1 : ℝ) ≤ 16 * (N : ℝ) ^ 2 := by nlinarith
      exact div_le_self hθ_pos.le hden
    have hBr_eps : B_r + (N : ℝ) * ε_grid ≤ (q : ℝ) * ((n : ℝ) * C_c + 1) + δ := by
      have h2θ : 2 * θ ≤ δ := by
        dsimp only [θ]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have : 2 * (δ / (2 * (n : ℝ))) = δ / (n : ℝ) := by ring
        rw [this]
        exact div_le_self hδ.le (by linarith)
      dsimp only [B_r]
      linarith
    have h3 : ∑ a : Fin N, |r' a| ≤ (N : ℝ) * ((q : ℝ) * ((n : ℝ) * C_c + 1) + δ) := by
      calc ∑ a : Fin N, |r' a|
          ≤ ∑ _a : Fin N, (B_r + (N : ℝ) * ε_grid) := Finset.sum_le_sum fun a _ ↦ hr'_abs a
        _ = (N : ℝ) * (B_r + (N : ℝ) * ε_grid) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((q : ℝ) * ((n : ℝ) * C_c + 1) + δ) :=
            mul_le_mul_of_nonneg_left hBr_eps hN_pos.le
    rw [davenportWeightBound_def]
    exact (h1.trans (add_le_add h2 h3)).trans (le_max_right _ _)
  -- Verify Estimates A and B.
  have hEstA : ∀ (F : Type u) [Field F] [NumberField F] [Algebra K F]
      (y : Fin N → F), y ≠ 0 →
      c_unif_fn q * Q ^ (-((N : ℝ) * ε_grid)) * Gstar ≤
        twistedHeight (liftForms K F Lhat) (liftWeights K F c') Q y := by
    intro F _ _ _ y hy0
    obtain ⟨k, hy_mem, hcl_y⟩ := hcluster F y hy0
    have hshift := twistedHeight_shift_ge (by omega) hv₀ hLhat_li hLhat_out hc₀_out hQ1.le hα
      hr'_mono hy0 hy_mem
    have hQr'k : Q ^ (r' k) ≤ Q ^ ((N : ℝ) * ε_grid) * (ν k / Gstar) :=
      (hQr' k).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hνstar_le k) hG_pos.le) (by positivity))
    have hcomb : extClusterLowerConst n q * ν k ≤
        (max 1 (N : ℝ)) ^ (N + 2) * (Q ^ ((N : ℝ) * ε_grid) * (ν k / Gstar)) *
          twistedHeight (liftForms K F Lhat) (liftWeights K F c') Q y :=
      hcl_y.trans (hshift.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQr'k (by positivity)) (twistedHeight_nonneg hQpos.le _)))
    have hden_pos : 0 < (max 1 (N : ℝ)) ^ (N + 2) * Q ^ ((N : ℝ) * ε_grid) * (ν k / Gstar) :=
      mul_pos (mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)
        (Real.rpow_pos_of_pos hQpos _)) (div_pos (hν_pos k) hG_pos)
    have hrew : c_unif_fn q * Q ^ (-((N : ℝ) * ε_grid)) * Gstar =
        (extClusterLowerConst n q * ν k) /
          ((max 1 (N : ℝ)) ^ (N + 2) * Q ^ ((N : ℝ) * ε_grid) * (ν k / Gstar)) := by
      dsimp only [c_unif_fn, N]
      rw [Real.rpow_neg hQpos.le]
      have hm0 : (max 1 (extDim n q : ℝ)) ^ (extDim n q + 2) ≠ 0 :=
        (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _).ne'
      have hq0 : Q ^ ((extDim n q : ℝ) * ε_grid) ≠ 0 := (Real.rpow_pos_of_pos hQpos _).ne'
      have hν0 : ν k ≠ 0 := (hν_pos k).ne'
      have hg0 : Gstar ≠ 0 := hG_pos.ne'
      field_simp
    rw [hrew]
    exact (div_le_iff₀ hden_pos).mpr (by linarith)
  have hEstB : twistedSubspaceDet Lhat c' Q H ≤
      C_H_fn q * Q ^ ((N : ℝ) * ε_grid) * Gstar ^ (N - 1) := by
    have hB0 := twistedSubspaceDet_shift_hyperplane_le hN2_N hv₀ hLhat_out hc₀_out hQ1.le π
      hr'_sum hr'_mono hH_rank
    let last : Fin N := ⟨N - 1, hlast_lt⟩
    have hprod_lt : ∏ a : Fin (N - 1), ν ⟨a.1, hlt_N a⟩ =
        ∏ a ∈ Finset.univ.erase last, νstar a := by
      have h1 : ∏ a ∈ Finset.univ.erase last, νstar a =
          ∏ a ∈ Finset.univ.erase last, ν a :=
        Finset.prod_congr rfl fun a ha ↦ by
          have hne : a ≠ last := (Finset.mem_erase.mp ha).1
          have hlt : a.1 < N - 1 := by
            have : a.1 ≠ N - 1 := fun h ↦ hne (Fin.ext h)
            have := a.isLt
            omega
          simp [νstar, hlt]
      rw [h1]
      refine Finset.prod_bij (fun (a : Fin (N - 1)) _ ↦ (⟨a.1, hlt_N a⟩ : Fin N))
        (fun a _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩)
        (fun a b _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun b hb ↦ ⟨⟨b.1, by
          have hne : b ≠ last := (Finset.mem_erase.mp hb).1
          have : b.1 ≠ N - 1 := fun h ↦ hne (Fin.ext h)
          have := b.isLt
          omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hG_cancel : (νstar last / Gstar) * ∏ a : Fin (N - 1), ν ⟨a.1, hlt_N a⟩ =
        Gstar ^ (N - 1) := by
      rw [hprod_lt, div_mul_eq_mul_div, Finset.mul_prod_erase _ _ (Finset.mem_univ last)]
      have hGN : Gstar ^ N = ∏ a : Fin N, νstar a := by
        dsimp only [Gstar]
        rw [← Real.rpow_natCast,
          ← Real.rpow_mul (Finset.prod_nonneg fun a _ ↦ (hνstar_pos a).le),
          one_div_mul_cancel hN_pos.ne', Real.rpow_one]
      rw [← hGN]
      have hNsub : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hNsub, pow_succ]
      exact mul_div_cancel_right₀ _ hG_pos.ne'
    calc twistedSubspaceDet Lhat c' Q H
        ≤ Q ^ (r' last) * twistedSubspaceDet Lhat c₀ Q H := hB0
      _ ≤ (Q ^ ((N : ℝ) * ε_grid) * (νstar last / Gstar)) *
            (C_H_fn q * ∏ a : Fin (N - 1), ν ⟨a.1, hlt_N a⟩) :=
          mul_le_mul (hQr' last) hdet_H (twistedSubspaceDet_pos hQpos hLhat_li H).le
            (mul_nonneg (Real.rpow_nonneg hQpos.le _)
              (div_nonneg (hνstar_pos last).le hG_pos.le))
      _ = C_H_fn q * Q ^ ((N : ℝ) * ε_grid) *
            ((νstar last / Gstar) * ∏ a : Fin (N - 1), ν ⟨a.1, hlt_N a⟩) := by ring
      _ = C_H_fn q * Q ^ ((N : ℝ) * ε_grid) * Gstar ^ (N - 1) := by rw [hG_cancel]
  -- Represent `H = ker (dotForm M_hyp)` and verify the two scale inequalities for helper 5.
  obtain ⟨M_hyp, hM_ne, hH_ker⟩ :=
    exists_ker_dotForm_of_finrank_sub_one (by omega : 1 ≤ N) hH_rank
  have hc_unif_pos : 0 < c_unif_fn q :=
    div_pos (extClusterLowerConst_pos n q)
      (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)
  have hCH_pos : 0 < C_H_fn q := by
    dsimp only [C_H_fn]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (pow_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)) _)
  have hQ_filt :
      Real.log (C_H_fn q * ((q.factorial : ℝ) * M ^ q) ^ (2 * N * s) * A_max_fn q /
          (min (c_unif_fn q) 1) ^ N) +
        (2 * (s : ℝ)) * Real.log (((2 ^ N * N.factorial : ℕ) : ℝ)) +
        (N : ℝ) * Real.log 2 +
        (2 * (N : ℝ) * (s : ℝ)) * Real.log ((q.factorial : ℝ) * M ^ q) +
        (s : ℝ) * Real.log (N : ℝ) / 2 ≤
      (3 * θ / (16 * (N : ℝ))) * Real.log Q := by
    have hlog_lhs :
        Real.log (C_H_fn q * ((q.factorial : ℝ) * M ^ q) ^ (2 * N * s) * A_max_fn q /
            (min (c_unif_fn q) 1) ^ N) +
          (2 * (s : ℝ)) * Real.log (((2 ^ N * N.factorial : ℕ) : ℝ)) +
          (N : ℝ) * Real.log 2 +
          (2 * (N : ℝ) * (s : ℝ)) * Real.log ((q.factorial : ℝ) * M ^ q) +
          (s : ℝ) * Real.log (N : ℝ) / 2 ≤
        A_filt_fn q + E_filt_fn q * Real.log M := by
      have hAmax_pos : 0 < A_max_fn q := by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, absMinkowskiConst j :=
          Finset.sum_nonneg fun j _ ↦ (absMinkowskiConst_pos j).le
        dsimp only [A_max_fn]; linarith
      have hcmin_pos : 0 < min (c_unif_fn q) 1 := lt_min hc_unif_pos zero_lt_one
      have hCfilt0_pos : 0 < C_filt0_fn q := by
        dsimp only [C_filt0_fn]
        exact div_pos (mul_pos (mul_pos hCH_pos
          (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos q)) _)) hAmax_pos)
          (pow_pos hcmin_pos _)
      have hMpos : 0 < M := zero_lt_one.trans_le hM1
      have hsplit : C_H_fn q * ((q.factorial : ℝ) * M ^ q) ^ (2 * N * s) * A_max_fn q /
            (min (c_unif_fn q) 1) ^ N =
          C_filt0_fn q * M ^ (q * (2 * N * s)) := by
        dsimp only [C_filt0_fn, N]
        rw [mul_pow, ← pow_mul]
        ring
      rw [hsplit, Real.log_mul hCfilt0_pos.ne' (pow_pos hMpos _).ne', Real.log_pow,
        Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos q)).ne' (pow_pos hMpos q).ne',
        Real.log_pow]
      have hmaxN : max 1 (N : ℝ) = (N : ℝ) := max_eq_right (Nat.one_le_cast.mpr (by omega))
      dsimp only [A_filt_fn, E_filt_fn, N]
      rw [hmaxN]
      have h1 : Real.log (C_filt0_fn q) ≤ max 0 (Real.log (C_filt0_fn q)) := le_max_right _ _
      push_cast
      linarith
    have hCq_ge : Real.exp ((16 * (N : ℝ) / (3 * θ)) * A_filt_fn q) ≤ C_q_fn q := by
      dsimp only [C_q_fn, N]
      have : 0 ≤ (max 1 (C_G_fn q)) ^ (2 / θ) := by positivity
      have : 0 ≤ (max 1 (C_bas0_fn q)) ^ (16 * (extDim n q : ℝ) / (3 * θ)) := by positivity
      linarith
    have hEq_ge : (16 * (N : ℝ) / (3 * θ)) * E_filt_fn q ≤ E_q_fn q := by
      dsimp only [E_q_fn, E_G_fn, E_bas_fn, N]
      have : 0 ≤ (2 / θ) * ((n * s * (n - 1).choose (q - 1) : ℕ) : ℝ) := by positivity
      have : 0 ≤ (16 * (extDim n q : ℝ) / (3 * θ)) * ((q * s : ℕ) : ℝ) := by positivity
      linarith
    have hQ_sub : Real.exp ((16 * (N : ℝ) / (3 * θ)) * A_filt_fn q) *
        M ^ ((16 * (N : ℝ) / (3 * θ)) * E_filt_fn q) ≤ Q :=
      (mul_le_mul hCq_ge (Real.rpow_le_rpow_of_exponent_le hM1 hEq_ge) (by positivity)
        (hC_q_nn q)).trans hQ_ge_q
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos
      (zero_lt_one.trans_le hM1) _)) hQ_sub
    rw [Real.log_mul (Real.exp_pos _).ne'
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM1) _).ne',
      Real.log_exp, Real.log_rpow (zero_lt_one.trans_le hM1)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3 * θ / (16 * (N : ℝ)) by positivity)
    have hcancel : (3 * θ / (16 * (N : ℝ))) *
        ((16 * (N : ℝ) / (3 * θ)) * A_filt_fn q +
          (16 * (N : ℝ) / (3 * θ)) * E_filt_fn q * Real.log M) =
        A_filt_fn q + E_filt_fn q * Real.log M := by
      have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
      have hθ0 : θ ≠ 0 := hθ_pos.ne'
      field_simp
    linarith
  have hQ_bas :
      ((q.factorial : ℝ) * M ^ q) ^ s * absMinkowskiConst (N - 1) * C_H_fn q /
          (c_unif_fn q) ^ (N - 2) ≤
        Q ^ (3 * θ / (16 * (N : ℝ))) := by
    have hsplit : ((q.factorial : ℝ) * M ^ q) ^ s * absMinkowskiConst (N - 1) * C_H_fn q /
          (c_unif_fn q) ^ (N - 2) =
        C_bas0_fn q * M ^ E_bas_fn q := by
      dsimp only [C_bas0_fn, E_bas_fn, N]
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast M]
      ring
    rw [hsplit]
    have hCq_ge : (max 1 (C_bas0_fn q)) ^ (16 * (N : ℝ) / (3 * θ)) ≤ C_q_fn q := by
      dsimp only [C_q_fn, N]
      have : 0 ≤ (max 1 (C_G_fn q)) ^ (2 / θ) := by positivity
      have : 0 ≤ Real.exp ((16 * (extDim n q : ℝ) / (3 * θ)) * A_filt_fn q) :=
        (Real.exp_pos _).le
      linarith
    have hEq_ge : (16 * (N : ℝ) / (3 * θ)) * E_bas_fn q ≤ E_q_fn q := by
      dsimp only [E_q_fn, E_G_fn, E_filt_fn, N]
      have : 0 ≤ (2 / θ) * ((n * s * (n - 1).choose (q - 1) : ℕ) : ℝ) := by positivity
      have : 0 ≤ (16 * (extDim n q : ℝ) / (3 * θ)) *
          (4 * (q : ℝ) * (extDim n q : ℝ) * (s : ℝ)) := by positivity
      linarith
    have hQ_sub : ((max 1 (C_bas0_fn q)) * M ^ E_bas_fn q) ^ (16 * (N : ℝ) / (3 * θ)) ≤ Q := by
      calc ((max 1 (C_bas0_fn q)) * M ^ E_bas_fn q) ^ (16 * (N : ℝ) / (3 * θ))
          = (max 1 (C_bas0_fn q)) ^ (16 * (N : ℝ) / (3 * θ)) *
              (M ^ E_bas_fn q) ^ (16 * (N : ℝ) / (3 * θ)) :=
            Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) (by positivity)
        _ = (max 1 (C_bas0_fn q)) ^ (16 * (N : ℝ) / (3 * θ)) *
              M ^ ((16 * (N : ℝ) / (3 * θ)) * E_bas_fn q) := by
            rw [← Real.rpow_mul (zero_le_one.trans hM1), mul_comm (E_bas_fn q)]
        _ ≤ C_q_fn q * M ^ E_q_fn q :=
            mul_le_mul hCq_ge (Real.rpow_le_rpow_of_exponent_le hM1 hEq_ge) (by positivity)
              (hC_q_nn q)
        _ ≤ Q := hQ_ge_q
    have hrpow := Real.rpow_le_rpow (by positivity) hQ_sub
      (show 0 ≤ 3 * θ / (16 * (N : ℝ)) by positivity)
    rw [← Real.rpow_mul (by positivity),
      show (16 * (N : ℝ) / (3 * θ)) * (3 * θ / (16 * (N : ℝ))) = 1 by
        have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
        have hθ0 : θ ≠ 0 := hθ_pos.ne'
        field_simp,
      Real.rpow_one] at hrpow
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)).trans hrpow
  have hk_abs' : ∀ a, |k_shift a| ≤ (davenportBoxRadius n q C_c δ : ℤ) := by
    intro a
    rw [davenportBoxRadius_def]
    exact hk_abs a
  have hdich := davenport_filtration_and_basis hn hq1 hqn hS_card hS_pos hM1 hQ1 hδ hL hLout
    hLnorm hLM hc'_out hc'_sum hc_unif_pos hCH_pos hG_pos hG_le hH_rank hM_ne hH_ker
    hEstA hEstB hQ_filt hQ_bas
  exact ⟨p, v₀, π, k_shift, V, H, M_hyp, hv₀, hN2, hk_abs', hk_sum, hc'_abs, hV_rank, hxV,
    hH_char, hM_ne, hH_ker, hdich⟩

end NumberField

end
