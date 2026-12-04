module

public import PaperLib.Probability.RandomMatrixUniversality.DysonLocalBounds

/-!
# Single-Step De Giorgi Bounds and Remainder Estimates

Helper module supporting `DysonIteration`:
1. `exists_min_le_avg_Ico`, `dysonProp_shift_mulVec`, `dysonGoodTraj_shift`, `exists_degiorgi_K1`.
2. `degiorgi_level_step_det`: deterministic single-level De Giorgi Caccioppoli + Nash step.
3. `trunc_rem_and_var_le`: coarse polynomial bounds for the Caccioppoli remainder and variance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix BigOperators

namespace ProbabilityTheory

section DeGiorgiStepBounds

/-- Pigeonhole minimum on a nonempty interval `Finset.Ico a b`: some point is at most the
average of `f` over `[a, b)`. -/
theorem exists_min_le_avg_Ico {a b : ℕ} (hab : a < b) (f : ℕ → ℝ) :
    ∃ s ∈ Finset.Ico a b, f s ≤ (∑ m ∈ Finset.Ico a b, f m) / ((b - a : ℕ) : ℝ) := by
  have hne : (Finset.Ico a b).Nonempty := Finset.nonempty_Ico.mpr hab
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image (Finset.Ico a b) f hne
  refine ⟨s, hs, ?_⟩
  have hpos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
  rw [le_div_iff₀ hpos]
  calc f s * ((b - a : ℕ) : ℝ) = ∑ _m ∈ Finset.Ico a b, f s := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ m ∈ Finset.Ico a b, f m := Finset.sum_le_sum fun m hm ↦ hmin m hm

/-- Semigroup shift identity for `dysonProp *ᵥ f` starting from intermediate step `k₀ + s`. -/
theorem dysonProp_shift_mulVec {N : ℕ} (B : ℕ → Fin N → Fin N → ℝ) (h : ℝ)
    {k₀ s m : ℕ} (hsm : s ≤ m) (f : Fin N → ℝ) :
    dysonProp B h (k₀ + s) (k₀ + m) *ᵥ (dysonProp B h k₀ (k₀ + s) *ᵥ f) =
      dysonProp B h k₀ (k₀ + m) *ᵥ f := by
  rw [Matrix.mulVec_mulVec, dysonProp_comp B h (Nat.le_add_right k₀ s) (Nat.add_le_add_left hsm k₀)]

/-- Shifting a good trajectory `dysonGoodTraj` from `[k₀, k₀ + L]` to `[k₀ + s, k₀ + L]`. -/
theorem dysonGoodTraj_shift {N K k₀ L s : ℕ} {hkL : k₀ + L ≤ K} (hsL : s ≤ L)
    {δ : ℝ} {x₀ : Fin N → ℝ} {κ' δ_rig r_gap R_G : ℝ} {g : Fin K → Fin N × Fin N → ℝ}
    (htraj : dysonGoodTraj k₀ L hkL δ x₀ κ' δ_rig r_gap R_G g) :
    dysonGoodTraj (k₀ + s) (L - s) (by omega) δ x₀ κ' δ_rig r_gap R_G g := by
  rw [dysonGoodTraj_def] at htraj ⊢
  obtain ⟨hgap, hedge, hrig, hH⟩ := htraj
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m ↦ ?_⟩
  · simpa only [Nat.add_assoc] using hgap (s + m) (by omega)
  · simpa only [Nat.add_assoc] using hedge (s + m) (by omega)
  · simpa only [Nat.add_assoc] using hrig (s + m) (by omega)
  · have h1 := hH ⟨s + m.val, by omega⟩
    simpa only [Nat.add_assoc] using h1

/-- Existence of a Phase-1 De Giorgi step count `K₁ = O(log log R)` reaching `(1/2)^(degiorgiExp K₁)
≤ R^(-1/2)` while keeping `16 ^ K₁ ≤ 16 * (log R) ^ 7`. -/
theorem exists_degiorgi_K1 {R : ℝ} (hR : 3 ≤ R) :
    ∃ K₁ : ℕ,
      (1 / 2 : ℝ) ^ (degiorgiExp K₁) ≤ R ^ (-(1 / 2 : ℝ)) ∧
      (16 : ℝ) ^ K₁ ≤ 16 * (Real.log R) ^ 7 := by
  classical
  have hR_pos : 0 < R := by linarith only [hR]
  have hlogR_ge1 : 1 ≤ Real.log R := by
    have he6 : (5 / 6 : ℝ) ≤ (Real.exp (1 / 6))⁻¹ := by
      rw [← Real.exp_neg]; linarith only [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    have hexp6 : Real.exp (1 / 6) ≤ 6 / 5 := by
      have h1 := inv_anti₀ (by norm_num) he6
      rwa [inv_inv, show (5 / 6 : ℝ)⁻¹ = 6 / 5 by norm_num] at h1
    have he3 : Real.exp 1 ≤ R := by
      have h1 : Real.exp 1 ≤ (6 / 5 : ℝ) ^ 6 := by
        rw [show (1 : ℝ) = (6 : ℕ) * (1 / 6 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hexp6 6
      exact le_trans (h1.trans (by norm_num)) hR
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he3
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      linarith only [Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)]
    have h2 : Real.exp (1 / 2) < 2 := by
      have h3 := inv_strictAnti₀ (by norm_num) h1
      rwa [inv_inv, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h3
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h2
  have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ (degiorgiExp k) ≤ R ^ (-(1 / 2 : ℝ)) := by
    have htend : Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp htend (Real.log R)).exists
    refine ⟨k, ?_⟩
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_def_of_pos hR_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub, degiorgiExp_eq_pow]
    nlinarith only [hlog2_gt, hk, hlogR_ge1]
  let K₁ : ℕ := Nat.find hex
  refine ⟨K₁, Nat.find_spec hex, ?_⟩
  cases hK : K₁ with
  | zero =>
    rw [pow_zero]
    have hp : (1 : ℝ) ≤ (Real.log R) ^ 7 := one_le_pow₀ hlogR_ge1
    nlinarith only [hp]
  | succ k =>
    have hlt : R ^ (-(1 / 2 : ℝ)) < (1 / 2 : ℝ) ^ (degiorgiExp k) := by
      have hmin := Nat.find_min hex (show k < K₁ by omega)
      exact not_le.mp hmin
    have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hlt
    rw [Real.log_rpow hR_pos, Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2),
      Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hlog_lt
    have hdeg_le : degiorgiExp k ≤ Real.log R := by
      nlinarith only [hlog_lt, hlog2_gt, degiorgiExp_pos k]
    have h16_le : (16 : ℝ) ≤ (3 / 2 : ℝ) ^ 7 := by norm_num
    have hpow_k : (16 : ℝ) ^ k ≤ (Real.log R) ^ 7 := by
      calc (16 : ℝ) ^ k ≤ ((3 / 2 : ℝ) ^ 7) ^ k := pow_le_pow_left₀ (by norm_num) h16_le k
        _ = ((3 / 2 : ℝ) ^ k) ^ 7 := by rw [← pow_mul, mul_comm 7 k, pow_mul]
        _ = (degiorgiExp k) ^ 7 := by rw [degiorgiExp_eq_pow]
        _ ≤ (Real.log R) ^ 7 := pow_le_pow_left₀ (degiorgiExp_pos k).le hdeg_le 7
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hpow_k (by norm_num)

/-- Deterministic single-level De Giorgi step: combines the Caccioppoli bound on `[dgTime L k, L]`
with pigeonhole averaging on `[dgTime L k, dgTime L (k + 1))` and `degiorgi_nash_step_det` on
`[dgTime L (k + 1), L)` to deduce both the `L^∞_t L²_x` cap `E_k` and the next-level `L²_t L²_x`
integral recursion. -/
theorem degiorgi_level_step_det {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N L k K_tot : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ)) (hL_pow : 2 ^ (k + 4) ≤ L) (hk_le : k ≤ K_tot)
    {h δ_rig r_inf R_min A_scale C_E V_k ρ η_rem C_step Err_k : ℝ}
    (hh0 : 0 < h) (hδκ : δ_rig ≤ κ' / 32) (hr_inf : 0 < r_inf) (hr_κ : r_inf ≤ κ' / 100)
    (hδr : δ_rig ≤ r_inf) (hLh_lo : 2 * r_inf ≤ (L : ℝ) * h) (hR1 : 1 ≤ (N : ℝ) * r_inf)
    (hRmin1 : 1 ≤ R_min) (hRmin_le : R_min ≤ (N : ℝ) * r_inf) (hNδ : (N : ℝ) * δ_rig ≤ R_min)
    (hA : 0 < A_scale) (hCE : 8 ≤ C_E) (hVk0 : 0 ≤ V_k) (hVk1 : V_k ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hRmin_ρ : R_min / ((N : ℝ) * r_inf) ≤ ρ) (hη0 : 0 ≤ η_rem)
    (hCstep : C_step ≤ (C_E - 8) * (8 : ℝ) ^ k / r_inf)
    (hErr : Err_k ≤ (2 * ρ * V_k + η_rem) * (A_scale ^ 2 * ((N : ℝ) * r_inf)))
    {i : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    {z v : ℕ → Fin N → ℝ} {lam₁ lam₂ : ℝ}
    (hlam : lam₂ - lam₁ = A_scale / (2 : ℝ) ^ (k + 1))
    (hsm : ∀ m ∈ Finset.Ico (dgTime L k) L, StrictMono (z m))
    (hrig : ∀ m ∈ Finset.Ico (dgTime L k) L,
      ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
        (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
        |z m a - semicircleClassicalLocation N a.rev| ≤ δ_rig)
    (hI_prev :
      let z₀ : ℝ := semicircleClassicalLocation N i.rev
      let r_prev : ℝ := r_inf * (1 + (1 / 2 : ℝ) ^ k)
      ∑ m ∈ Finset.Ico (dgTime L k) L, h *
        (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ r_prev),
          max (v m x - lam₁) 0 ^ 2) ≤
        V_k * (A_scale ^ 2 * ((N : ℝ) * r_inf) * r_inf))
    (hCacc :
      let z₀ : ℝ := semicircleClassicalLocation N i.rev
      let r_prev : ℝ := r_inf * (1 + (1 / 2 : ℝ) ^ k)
      let r₁ : ℝ := r_inf * (1 + (1 / 2 : ℝ) ^ (k + 1))
      let w : ℝ := r_inf * (1 / 2 : ℝ) ^ (k + 2)
      let r₂ : ℝ := r₁ + w
      let φ := smoothBump z₀ r₁ r₂
      ∀ s n, dgTime L k ≤ s → s ≤ n → n ≤ L →
        ((∑ x : Fin N, φ (z n x) ^ 2 * max (v n x - lam₂) 0 ^ 2) -
          ∑ x : Fin N, φ (z s x) ^ 2 * max (v s x - lam₂) 0 ^ 2) +
          (1 / 2 : ℝ) * ∑ m ∈ Finset.Ico s n, h *
            (∑ x : Fin N, ∑ y : Fin N, dysonRate (z m) x y *
              (φ (z m x) * max (v m x - lam₂) 0 - φ (z m y) * max (v m y - lam₂) 0) ^ 2) ≤
          C_step * ∑ m ∈ Finset.Ico s n, h *
            (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ r_prev),
              max (v m x - lam₁) 0 ^ 2) + Err_k) :
    let z₀ : ℝ := semicircleClassicalLocation N i.rev
    let r₁ : ℝ := r_inf * (1 + (1 / 2 : ℝ) ^ (k + 1))
    let w : ℝ := r_inf * (1 / 2 : ℝ) ^ (k + 2)
    let r₂ : ℝ := r₁ + w
    let φ := smoothBump z₀ r₁ r₂
    let R : ℝ := (N : ℝ) * r_inf
    let E_k : ℝ := (C_E * (8 : ℝ) ^ k * V_k + 2 * ρ * V_k + η_rem) * (A_scale ^ 2 * R)
    let c_N : ℝ := bulkMinDensity κ' ^ 2 / 2
    let C₁ : ℝ := max 1 (2 * Real.sqrt (40 / c_N) * C_E + 4 * Real.sqrt (40 / c_N) +
      (16 / c_N) * C_E + 32 / c_N)
    let η : ℝ := (2 * Real.sqrt (40 / c_N) * (2 : ℝ) ^ K_tot + 16 / c_N) * η_rem
    (∀ n ∈ Finset.Icc (dgTime L (k + 1)) L,
      ∑ x : Fin N, φ (z n x) ^ 2 * max (v n x - lam₂) 0 ^ 2 ≤ E_k) ∧
    (∑ m ∈ Finset.Ico (dgTime L (k + 1)) L, h *
      (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ r₁),
        max (v m x - lam₂) 0 ^ 2) ≤
      (C₁ * (16 : ℝ) ^ k * V_k * Real.sqrt V_k + C₁ * (16 : ℝ) ^ k * ρ * V_k + η) *
        (A_scale ^ 2 * R * r_inf)) := by
  intro z₀ r₁ w r₂ φ R E_k c_N C₁ η
  have hκ'_pos : 0 < κ' := hκ'.1
  have hN_pos : (0 : ℝ) < N := by nlinarith only [hκ'_pos, hκN32]
  have hR_pos : 0 < R := mul_pos hN_pos hr_inf
  have hcN_pos : 0 < c_N := by
    dsimp only [c_N]; have := bulkMinDensity_pos hκ'; positivity
  have hΔlam_pos : 0 < A_scale / (2 : ℝ) ^ (k + 1) := by positivity
  have hlam12 : lam₁ < lam₂ := by linarith only [hlam, hΔlam_pos]
  let r_prev : ℝ := r_inf * (1 + (1 / 2 : ℝ) ^ k)
  let s₀ : ℕ := dgTime L k
  let s₁ : ℕ := dgTime L (k + 1)
  have hs₁_eq : s₁ = s₀ + L / 2 ^ (k + 3) := dgTime_succ L k
  have hs₁_le_L : s₁ ≤ L := by have := dgTime_le_quarter L (k + 1); omega
  have hstep_pos : 0 < L / 2 ^ (k + 3) := by
    have hpow : 2 ^ (k + 3) ≤ L := by
      have : 2 ^ (k + 3) ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.div_pos hpow (by positivity)
  have hs₀_lt_s₁ : s₀ < s₁ := by omega
  have hstep_ge : (L : ℝ) / (2 : ℝ) ^ (k + 4) ≤ ((s₁ - s₀ : ℕ) : ℝ) := by
    have hsub : s₁ - s₀ = L / 2 ^ (k + 3) := by omega
    rw [hsub]; exact dgTime_step_ge hL_pow
  have hr_w_pos : 0 < w := by dsimp only [w]; positivity
  have hr12 : r₁ < r₂ := by dsimp only [r₂]; linarith only [hr_w_pos]
  have hr2_eq : r₂ + w = r_prev := by
    dsimp only [r₂, r₁, w, r_prev]
    rw [show (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ k * (1 / 4) by ring,
      show (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) by ring]
    ring
  have hr2_le_prev : r₂ ≤ r_prev := by linarith only [hr2_eq, hr_w_pos]
  have hprev_le : r_prev ≤ 2 * r_inf := by
    dsimp only [r_prev]
    have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith only [hr_inf, hp]
  let S₃_prev : ℕ → Finset (Fin N) :=
    fun m ↦ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ r_prev)
  let X : ℕ → ℝ := fun m ↦ ∑ x : Fin N, φ (z m x) ^ 2 * max (v m x - lam₂) 0 ^ 2
  let Dir : ℕ → ℝ := fun m ↦ ∑ x : Fin N, ∑ y : Fin N, dysonRate (z m) x y *
    (φ (z m x) * max (v m x - lam₂) 0 - φ (z m y) * max (v m y - lam₂) 0) ^ 2
  have hX_nn : ∀ m, 0 ≤ X m := fun m ↦ Finset.sum_nonneg fun x _ ↦ by positivity
  have hDir_nn : ∀ m, 0 ≤ Dir m := fun m ↦ Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (dysonRate_nonneg _ x y) (sq_nonneg _)
  have hX_le_S₃ : ∀ m, X m ≤ ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2 := fun m ↦ by
    calc X m ≤ ∑ x : Fin N, if x ∈ S₃_prev m then max (v m x - lam₁) 0 ^ 2 else 0 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hx : x ∈ S₃_prev m
          · simp only [hx, ↓reduceIte]
            have hφ1 : φ (z m x) ^ 2 ≤ 1 := by
              have hm := smoothBump_mem_Icc z₀ r₁ r₂ (z m x); nlinarith only [hm.1, hm.2]
            have hq_le : max (v m x - lam₂) 0 ≤ max (v m x - lam₁) 0 :=
              max_le_max_right 0 (by linarith only [hlam12])
            have hq_sq : max (v m x - lam₂) 0 ^ 2 ≤ max (v m x - lam₁) 0 ^ 2 :=
              pow_le_pow_left₀ (le_max_right _ _) hq_le 2
            nlinarith only [hφ1, hq_sq, sq_nonneg (max (v m x - lam₂) 0)]
          · simp only [hx, ↓reduceIte]
            have hgt : r₂ ≤ |z m x - z₀| := by
              simp only [S₃_prev, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
              linarith only [hx, hr2_le_prev]
            dsimp only [φ]
            rw [smoothBump_of_le_abs hr12 hgt, zero_pow two_ne_zero, zero_mul]
      _ = ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  obtain ⟨s, hs_mem, hs_le⟩ := exists_min_le_avg_Ico hs₀_lt_s₁ (fun m ↦ h * X m)
  have hs_ge_s₀ : s₀ ≤ s := (Finset.mem_Ico.mp hs_mem).1
  have hs_lt_s₁ : s < s₁ := (Finset.mem_Ico.mp hs_mem).2
  have hsum_Ico_le : ∑ m ∈ Finset.Ico s₀ s₁, h * X m ≤
      V_k * (A_scale ^ 2 * R * r_inf) := by
    calc ∑ m ∈ Finset.Ico s₀ s₁, h * X m
        ≤ ∑ m ∈ Finset.Ico s₀ s₁, h * ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hX_le_S₃ m) hh0.le
      _ ≤ ∑ m ∈ Finset.Ico s₀ L, h * ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hs₁_le_L)
            (fun m _ _ ↦ mul_nonneg hh0.le (Finset.sum_nonneg fun x _ ↦ sq_nonneg _))
      _ ≤ V_k * (A_scale ^ 2 * R * r_inf) := hI_prev
  have hXs_le : X s ≤ 8 * (8 : ℝ) ^ k * V_k * (A_scale ^ 2 * R) := by
    have hwidth : r_inf / (2 : ℝ) ^ (k + 3) ≤ ((s₁ - s₀ : ℕ) : ℝ) * h := by
      calc r_inf / (2 : ℝ) ^ (k + 3) = (2 * r_inf) / (2 : ℝ) ^ (k + 4) := by
            rw [pow_succ]; field_simp; ring
        _ ≤ ((L : ℝ) * h) / (2 : ℝ) ^ (k + 4) :=
            div_le_div_of_nonneg_right hLh_lo (by positivity)
        _ = ((L : ℝ) / (2 : ℝ) ^ (k + 4)) * h := by ring
        _ ≤ ((s₁ - s₀ : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hstep_ge hh0.le
    have hwidth_pos : 0 < ((s₁ - s₀ : ℕ) : ℝ) * h :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < r_inf / (2 : ℝ) ^ (k + 3)) hwidth
    have hXs_mul : X s * (((s₁ - s₀ : ℕ) : ℝ) * h) ≤ V_k * (A_scale ^ 2 * R * r_inf) := by
      have h1 : h * X s * ((s₁ - s₀ : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Ico s₀ s₁, h * X m :=
        (le_div_iff₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs₀_lt_s₁))).mp hs_le
      linarith only [h1, hsum_Ico_le]
    have hXs_div : X s ≤ V_k * (A_scale ^ 2 * R * r_inf) / (r_inf / (2 : ℝ) ^ (k + 3)) :=
      calc X s ≤ V_k * (A_scale ^ 2 * R * r_inf) / (((s₁ - s₀ : ℕ) : ℝ) * h) :=
            (le_div_iff₀ hwidth_pos).mpr hXs_mul
        _ ≤ V_k * (A_scale ^ 2 * R * r_inf) / (r_inf / (2 : ℝ) ^ (k + 3)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hwidth
    have h2_le_8 : (2 : ℝ) ^ k ≤ (8 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have heq : V_k * (A_scale ^ 2 * R * r_inf) / (r_inf / (2 : ℝ) ^ (k + 3)) =
        8 * (2 : ℝ) ^ k * V_k * (A_scale ^ 2 * R) := by
      rw [pow_add]; field_simp [hr_inf.ne']; ring
    rw [heq] at hXs_div
    exact hXs_div.trans (by
      have hnn : 0 ≤ 8 * V_k * (A_scale ^ 2 * R) := by positivity
      nlinarith only [h2_le_8, hnn])
  have hCacc_sn : ∀ n, s₁ ≤ n → n ≤ L →
      X n + (1 / 2 : ℝ) * ∑ m ∈ Finset.Ico s n, h * Dir m ≤ E_k := fun n hn1 hn2 ↦ by
    have hsn : s ≤ n := le_trans hs_lt_s₁.le hn1
    have hc := hCacc s n hs_ge_s₀ hsn hn2
    have hI_sn : ∑ m ∈ Finset.Ico s n, h * ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2 ≤
        V_k * (A_scale ^ 2 * R * r_inf) := by
      calc ∑ m ∈ Finset.Ico s n, h * ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2
          ≤ ∑ m ∈ Finset.Ico s₀ L, h * ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hs_ge_s₀ hn2)
              (fun m _ _ ↦ mul_nonneg hh0.le (Finset.sum_nonneg fun x _ ↦ sq_nonneg _))
        _ ≤ V_k * (A_scale ^ 2 * R * r_inf) := hI_prev
    have hC_term : C_step * ∑ m ∈ Finset.Ico s n, h *
        ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2 ≤
        (C_E - 8) * (8 : ℝ) ^ k * V_k * (A_scale ^ 2 * R) := by
      have hI_nn : 0 ≤ ∑ m ∈ Finset.Ico s n, h * ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2 :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg hh0.le (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)
      calc C_step * ∑ m ∈ Finset.Ico s n, h * ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2
          ≤ ((C_E - 8) * (8 : ℝ) ^ k / r_inf) *
              ∑ m ∈ Finset.Ico s n, h * ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2 :=
            mul_le_mul_of_nonneg_right hCstep hI_nn
        _ ≤ ((C_E - 8) * (8 : ℝ) ^ k / r_inf) * (V_k * (A_scale ^ 2 * R * r_inf)) :=
            mul_le_mul_of_nonneg_left hI_sn (by
              have hCE8 : 0 ≤ C_E - 8 := by linarith only [hCE]
              positivity)
        _ = (C_E - 8) * (8 : ℝ) ^ k * V_k * (A_scale ^ 2 * R) := by
            field_simp [hr_inf.ne']
    dsimp only [E_k]
    linarith only [hc, hXs_le, hC_term, hErr]
  have hX_all : ∀ n ∈ Finset.Icc s₁ L, X n ≤ E_k := fun n hn ↦ by
    have h1 := hCacc_sn n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
    have h2 : 0 ≤ ∑ m ∈ Finset.Ico s n, h * Dir m :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg hh0.le (hDir_nn m)
    linarith only [h1, h2]
  have hDir_all : ∑ m ∈ Finset.Ico s₁ L, h * Dir m ≤ 2 * E_k := by
    have h1 := hCacc_sn L hs₁_le_L le_rfl
    have h2 : ∑ m ∈ Finset.Ico s₁ L, h * Dir m ≤ ∑ m ∈ Finset.Ico s L, h * Dir m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hs_lt_s₁.le)
        (fun m _ _ ↦ mul_nonneg hh0.le (hDir_nn m))
    linarith only [h1, h2, hX_nn L]
  refine ⟨hX_all, ?_⟩
  have hEk_nn : 0 ≤ E_k := by
    have hCE0 : 0 ≤ C_E := by linarith only [hCE]
    dsimp only [E_k]; positivity
  have hI_s₁ : ∑ m ∈ Finset.Ico s₁ L, h * ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2 ≤
      V_k * (A_scale ^ 2 * R * r_inf) := by
    calc ∑ m ∈ Finset.Ico s₁ L, h * ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2
        ≤ ∑ m ∈ Finset.Ico s₀ L, h * ∑ x ∈ S₃_prev m, max (v m x - lam₁) 0 ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hs₀_lt_s₁.le)
            (fun m _ _ ↦ mul_nonneg hh0.le (Finset.sum_nonneg fun x _ ↦ sq_nonneg _))
      _ ≤ V_k * (A_scale ^ 2 * R * r_inf) := hI_prev
  have hnash := degiorgi_nash_step_det hκ' hκN32 hh0 hδκ hr_inf hr_κ hr12 hr2_le_prev hprev_le
    hδr hR1 hRmin1 hRmin_le hNδ hΔlam_pos hEk_nn (by positivity) hi1 hi2 hlam
    (fun m hm ↦ hsm m (Finset.Ico_subset_Ico_left hs₀_lt_s₁.le hm))
    (fun m hm ↦ hrig m (Finset.Ico_subset_Ico_left hs₀_lt_s₁.le hm))
    (fun m hm ↦ hX_all m (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1,
      (Finset.mem_Ico.mp hm).2.le⟩))
    hDir_all hI_s₁
  have hS_le_X : ∑ m ∈ Finset.Ico s₁ L, h *
      (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ r₁),
        max (v m x - lam₂) 0 ^ 2) ≤
      ∑ m ∈ Finset.Ico s₁ L, h * X m := by
    refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ hh0.le
    calc ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ r₁),
            max (v m x - lam₂) 0 ^ 2
        = ∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ r₁),
            φ (z m x) ^ 2 * max (v m x - lam₂) 0 ^ 2 := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hle : |z m x - z₀| ≤ r₁ := (Finset.mem_filter.mp hx).2
          dsimp only [φ]
          rw [smoothBump_of_abs_le hr12 hle, one_pow, one_mul]
      _ ≤ X m := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ by positivity)
  have hsqrt_I : Real.sqrt (V_k * (A_scale ^ 2 * R * r_inf) / (N : ℝ)) =
      A_scale * r_inf * Real.sqrt V_k := by
    have heq : V_k * (A_scale ^ 2 * R * r_inf) / (N : ℝ) = (A_scale * r_inf) ^ 2 * V_k := by
      dsimp only [R]; field_simp [hN_pos.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hinv_Δ : 1 / (A_scale / (2 : ℝ) ^ (k + 1)) = 2 * (2 : ℝ) ^ k / A_scale := by
    rw [pow_succ]; field_simp [hA.ne']
  have hRmin_div_N : R_min / (N : ℝ) ≤ ρ * r_inf := by
    have h1 := (div_le_iff₀ hR_pos).mp hRmin_ρ
    dsimp only [R] at h1
    exact (div_le_iff₀ hN_pos).mpr (by linarith only [h1])
  have hsqrt_Vk_le1 : Real.sqrt V_k ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hVk1
  have hpow2_le_K : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K_tot := pow_le_pow_right₀ (by norm_num) hk_le
  have hpow2_le_16 : (2 : ℝ) ^ k ≤ (16 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hpow8_le_16 : (8 : ℝ) ^ k ≤ (16 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h2_8_eq : (2 : ℝ) ^ k * (8 : ℝ) ^ k = (16 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  have hterm1 : Real.sqrt (40 / c_N) * (1 / (A_scale / (2 : ℝ) ^ (k + 1))) * E_k *
      Real.sqrt (V_k * (A_scale ^ 2 * R * r_inf) / (N : ℝ)) ≤
      ((2 * Real.sqrt (40 / c_N) * C_E) * (16 : ℝ) ^ k * V_k * Real.sqrt V_k +
        (4 * Real.sqrt (40 / c_N)) * (16 : ℝ) ^ k * ρ * V_k +
        (2 * Real.sqrt (40 / c_N) * (2 : ℝ) ^ K_tot) * η_rem) * (A_scale ^ 2 * R * r_inf) := by
    rw [hsqrt_I, hinv_Δ]
    have hfac : Real.sqrt (40 / c_N) * (2 * (2 : ℝ) ^ k / A_scale) * E_k *
        (A_scale * r_inf * Real.sqrt V_k) =
        ((2 * Real.sqrt (40 / c_N) * C_E) * ((2 : ℝ) ^ k * (8 : ℝ) ^ k) * V_k * Real.sqrt V_k +
          (4 * Real.sqrt (40 / c_N)) * ((2 : ℝ) ^ k * Real.sqrt V_k) * ρ * V_k +
          (2 * Real.sqrt (40 / c_N)) * ((2 : ℝ) ^ k * Real.sqrt V_k) * η_rem) *
        (A_scale ^ 2 * R * r_inf) := by
      dsimp only [E_k]; field_simp [hA.ne']; ring
    rw [hfac, h2_8_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have ha : (2 : ℝ) ^ k * Real.sqrt V_k ≤ (16 : ℝ) ^ k := by
      calc (2 : ℝ) ^ k * Real.sqrt V_k ≤ (2 : ℝ) ^ k * 1 :=
            mul_le_mul_of_nonneg_left hsqrt_Vk_le1 (by positivity)
        _ = (2 : ℝ) ^ k := mul_one _
        _ ≤ (16 : ℝ) ^ k := hpow2_le_16
    have hb : (2 : ℝ) ^ k * Real.sqrt V_k ≤ (2 : ℝ) ^ K_tot := by
      calc (2 : ℝ) ^ k * Real.sqrt V_k ≤ (2 : ℝ) ^ k * 1 :=
            mul_le_mul_of_nonneg_left hsqrt_Vk_le1 (by positivity)
        _ = (2 : ℝ) ^ k := mul_one _
        _ ≤ (2 : ℝ) ^ K_tot := hpow2_le_K
    have hnn1 : 0 ≤ 4 * Real.sqrt (40 / c_N) * (ρ * V_k) := by positivity
    have hnn2 : 0 ≤ 2 * Real.sqrt (40 / c_N) * η_rem := by positivity
    nlinarith only [ha, hb, hnn1, hnn2]
  have hterm2 : (16 / c_N) * (R_min / (N : ℝ)) * E_k ≤
      (((16 / c_N) * C_E + 32 / c_N) * (16 : ℝ) ^ k * ρ * V_k + (16 / c_N) * η_rem) *
        (A_scale ^ 2 * R * r_inf) := by
    calc (16 / c_N) * (R_min / (N : ℝ)) * E_k
        ≤ (16 / c_N) * (ρ * r_inf) * E_k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hRmin_div_N (by positivity)) hEk_nn
      _ = ((16 / c_N) * C_E * (8 : ℝ) ^ k * ρ * V_k +
            (32 / c_N) * ρ * (ρ * V_k) + (16 / c_N) * ρ * η_rem) *
            (A_scale ^ 2 * R * r_inf) := by dsimp only [E_k]; ring
      _ ≤ (((16 / c_N) * C_E + 32 / c_N) * (16 : ℝ) ^ k * ρ * V_k + (16 / c_N) * η_rem) *
            (A_scale ^ 2 * R * r_inf) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (8 : ℝ) ^ k ≤ (16 : ℝ) ^ k := hpow8_le_16
          have h2 : ρ ≤ (16 : ℝ) ^ k := hρ1.trans (one_le_pow₀ (by norm_num))
          have hnn_a : 0 ≤ (16 / c_N) * C_E * (ρ * V_k) := by
            have hCE0 : 0 ≤ C_E := by linarith only [hCE]
            positivity
          have hnn_b : 0 ≤ (32 / c_N) * (ρ * V_k) := by positivity
          have hnn_c : 0 ≤ (16 / c_N) * η_rem := by positivity
          nlinarith only [h1, h2, hρ1, hnn_a, hnn_b, hnn_c]
  have hC1_ge : 2 * Real.sqrt (40 / c_N) * C_E + 4 * Real.sqrt (40 / c_N) +
      (16 / c_N) * C_E + 32 / c_N ≤ C₁ := le_max_right _ _
  have hC1_a : 2 * Real.sqrt (40 / c_N) * C_E ≤ C₁ := by
    have hnn : 0 ≤ 4 * Real.sqrt (40 / c_N) + (16 / c_N) * C_E + 32 / c_N := by
      have hCE0 : 0 ≤ C_E := by linarith only [hCE]
      positivity
    linarith only [hC1_ge, hnn]
  have hC1_b : 4 * Real.sqrt (40 / c_N) + ((16 / c_N) * C_E + 32 / c_N) ≤ C₁ := by
    have hnn : 0 ≤ 2 * Real.sqrt (40 / c_N) * C_E := by
      have hCE0 : 0 ≤ C_E := by linarith only [hCE]
      positivity
    linarith only [hC1_ge, hnn]
  calc ∑ m ∈ Finset.Ico s₁ L, h *
        (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ |z m x - z₀| ≤ r₁),
          max (v m x - lam₂) 0 ^ 2)
      ≤ ∑ m ∈ Finset.Ico s₁ L, h * X m := hS_le_X
    _ ≤ Real.sqrt (40 / c_N) * (1 / (A_scale / (2 : ℝ) ^ (k + 1))) * E_k *
          Real.sqrt (V_k * (A_scale ^ 2 * R * r_inf) / (N : ℝ)) +
        (16 / c_N) * (R_min / (N : ℝ)) * E_k := hnash
    _ ≤ (((2 * Real.sqrt (40 / c_N) * C_E) * (16 : ℝ) ^ k * V_k * Real.sqrt V_k +
          (4 * Real.sqrt (40 / c_N) + ((16 / c_N) * C_E + 32 / c_N)) *
            (16 : ℝ) ^ k * ρ * V_k + η) * (A_scale ^ 2 * R * r_inf)) := by
        dsimp only [η]; linarith only [hterm1, hterm2]
    _ ≤ (C₁ * (16 : ℝ) ^ k * V_k * Real.sqrt V_k + C₁ * (16 : ℝ) ^ k * ρ * V_k + η) *
          (A_scale ^ 2 * R * r_inf) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hnn1 : 0 ≤ (16 : ℝ) ^ k * V_k * Real.sqrt V_k := by positivity
        have hnn2 : 0 ≤ (16 : ℝ) ^ k * ρ * V_k := by positivity
        nlinarith only [hC1_a, hC1_b, hnn1, hnn2]

private lemma trunc_rem_inner_aux {N : ℕ} (hN : 1 ≤ N)
    {h sh w r_gap R_G M_v G W Γg M B_det : ℝ}
    (hh0 : 0 < h) (hsh0 : 0 ≤ sh) (hsh_sq : sh * sh = h) (hh_le_sh : h ≤ sh)
    (hw : 0 < w) (hr : 0 < r_gap) (hRG : 0 ≤ R_G) (hMv : 0 ≤ M_v)
    (hG1 : 1 ≤ G) (hW1 : 1 ≤ W) (hΓ1 : 1 ≤ Γg) (hM1 : 1 ≤ M)
    (hRG_le : R_G ≤ G) (hw_le : 1 / w ≤ W) (hr_le : 1 / r_gap ≤ Γg) (hMv_le : M_v ≤ M)
    (hB_nn : 0 ≤ B_det) (hB_le : B_det ≤ 265 * G ^ 3 * Γg ^ 2) :
    4 * (2 * M_v * M_v + 2 * M_v ^ 2) * (h / r_gap ^ 2) ^ 2 +
      M_v ^ 2 * ((4 / w) * (256 * (sh * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (5 / 2 + 2 / r_gap)) +
        (38 / w ^ 2) * (h ^ 2 / (2 * (N : ℝ)) + (h * sh) * B_det * (R_G + B_det)) +
        (300 / w ^ 3) * (h * sh) * (R_G + B_det) ^ 3) +
      2 * (4 / w) * (2 * M_v) * M_v * (R_G + 5) * (h * sh) / r_gap ^ 2 ≤
      (10 : ℝ) ^ 11 * (h * sh * G ^ 9 * W ^ 3 * Γg ^ 6 * M ^ 2) := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hG0 : 0 ≤ G := by linarith only [hG1]
  have hW0 : 0 ≤ W := by linarith only [hW1]
  have hΓ0 : 0 ≤ Γg := by linarith only [hΓ1]
  have hM0 : 0 ≤ M := by linarith only [hM1]
  have hsh3 : sh ^ 3 = h * sh := by rw [pow_succ', sq, hsh_sq, mul_comm]
  have hh2_le : h ^ 2 ≤ h * sh := by rw [sq]; exact mul_le_mul_of_nonneg_left hh_le_sh hh0.le
  have hRGB_le : R_G + B_det ≤ 266 * G ^ 3 * Γg ^ 2 := by
    have hR : R_G ≤ G ^ 3 * Γg ^ 2 :=
      (hRG_le.trans (le_self_pow₀ hG1 (by norm_num))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hΓ1))
    linarith only [hR, hB_le]
  have hinv_w2 : 1 / w ^ 2 ≤ W ^ 2 := by
    rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (by rwa [← one_div]) 2
  have hinv_w3 : 1 / w ^ 3 ≤ W ^ 3 := by
    rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (by rwa [← one_div]) 3
  have hinv_r2 : 1 / r_gap ^ 2 ≤ Γg ^ 2 := by
    rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (by rwa [← one_div]) 2
  have hinv_r4 : 1 / r_gap ^ 4 ≤ Γg ^ 4 := by
    rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (by rwa [← one_div]) 4
  have hM2 : M_v ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hMv hMv_le 2
  set P : ℝ := h * sh * G ^ 9 * W ^ 3 * Γg ^ 6 * M ^ 2
  have hP_nn : 0 ≤ P := by dsimp only [P]; positivity
  have hT1 : 4 * (2 * M_v * M_v + 2 * M_v ^ 2) * (h / r_gap ^ 2) ^ 2 ≤ 16 * P := by
    rw [show 4 * (2 * M_v * M_v + 2 * M_v ^ 2) * (h / r_gap ^ 2) ^ 2 =
      16 * (h ^ 2 * (1 / r_gap ^ 4) * M_v ^ 2) by ring]
    have h1 : h ^ 2 * (1 / r_gap ^ 4) * M_v ^ 2 ≤ h * sh * Γg ^ 6 * M ^ 2 :=
      mul_le_mul (mul_le_mul hh2_le (hinv_r4.trans (pow_le_pow_right₀ hΓ1 (by norm_num)))
        (by positivity) (by positivity)) hM2 (by positivity) (by positivity)
    have h2 : h * sh * Γg ^ 6 * M ^ 2 ≤ P := by
      have hGW : 1 ≤ G ^ 9 * W ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hG1) (one_le_pow₀ hW1)
      calc h * sh * Γg ^ 6 * M ^ 2
          ≤ (h * sh * Γg ^ 6 * M ^ 2) * (G ^ 9 * W ^ 3) :=
            le_mul_of_one_le_right (by positivity) hGW
        _ = P := by dsimp only [P]; ring
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
  have hT2 : M_v ^ 2 * ((4 / w) * (256 * (sh * R_G) ^ 3 / r_gap ^ 2 +
      h ^ 2 * (5 / 2 + 2 / r_gap))) ≤ 1044 * P := by
    have ha : 256 * (sh * R_G) ^ 3 / r_gap ^ 2 ≤ 256 * (h * sh) * G ^ 3 * Γg ^ 2 := by
      rw [mul_pow, hsh3, show 256 * (h * sh * R_G ^ 3) / r_gap ^ 2 =
        256 * (h * sh) * (R_G ^ 3 * (1 / r_gap ^ 2)) by ring]
      have hm := mul_le_mul (pow_le_pow_left₀ hRG hRG_le 3) hinv_r2 (by positivity) (by positivity)
      calc 256 * (h * sh) * (R_G ^ 3 * (1 / r_gap ^ 2))
          ≤ 256 * (h * sh) * (G ^ 3 * Γg ^ 2) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = 256 * (h * sh) * G ^ 3 * Γg ^ 2 := by ring
    have hb : h ^ 2 * (5 / 2 + 2 / r_gap) ≤ 5 * (h * sh) * G ^ 3 * Γg ^ 2 := by
      have h5 : 5 / 2 + 2 / r_gap ≤ 5 * Γg ^ 2 := by
        have h1 : (1 : ℝ) ≤ Γg ^ 2 := one_le_pow₀ hΓ1
        have h2 : 1 / r_gap ≤ Γg ^ 2 := hr_le.trans (le_self_pow₀ hΓ1 (by norm_num))
        rw [show 2 / r_gap = 2 * (1 / r_gap) by ring]; linarith only [h1, h2]
      calc h ^ 2 * (5 / 2 + 2 / r_gap) ≤ (h * sh) * (5 * Γg ^ 2) :=
            mul_le_mul hh2_le h5 (by positivity) (by positivity)
        _ ≤ (h * sh) * (5 * Γg ^ 2) * G ^ 3 :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ hG1)
        _ = 5 * (h * sh) * G ^ 3 * Γg ^ 2 := by ring
    have hc : (4 / w) * (256 * (sh * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (5 / 2 + 2 / r_gap)) ≤
        1044 * (h * sh) * G ^ 3 * W * Γg ^ 2 := by
      have hsum : 256 * (sh * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (5 / 2 + 2 / r_gap) ≤
          261 * (h * sh) * G ^ 3 * Γg ^ 2 := by linarith only [ha, hb]
      calc (4 / w) * _ = 4 * (1 / w) * _ := by ring
        _ ≤ 4 * W * (261 * (h * sh) * G ^ 3 * Γg ^ 2) :=
            mul_le_mul (by linarith only [hw_le]) hsum (by positivity) (by positivity)
        _ = 1044 * (h * sh) * G ^ 3 * W * Γg ^ 2 := by ring
    have hd : (h * sh) * G ^ 3 * W * Γg ^ 2 * M ^ 2 ≤ P := by
      have h123 := mul_le_mul (mul_le_mul (pow_le_pow_right₀ hG1 (by norm_num : 3 ≤ 9))
        (le_self_pow₀ hW1 (by norm_num : 3 ≠ 0)) (by positivity) (by positivity))
        (pow_le_pow_right₀ hΓ1 (by norm_num : 2 ≤ 6)) (by positivity) (by positivity)
      calc (h * sh) * G ^ 3 * W * Γg ^ 2 * M ^ 2
          = (h * sh * M ^ 2) * (G ^ 3 * W * Γg ^ 2) := by ring
        _ ≤ (h * sh * M ^ 2) * (G ^ 9 * W ^ 3 * Γg ^ 6) :=
            mul_le_mul_of_nonneg_left h123 (by positivity)
        _ = P := by dsimp only [P]; ring
    calc M_v ^ 2 * _ ≤ M ^ 2 * (1044 * (h * sh) * G ^ 3 * W * Γg ^ 2) :=
          mul_le_mul hM2 hc (by positivity) (by positivity)
      _ = 1044 * ((h * sh) * G ^ 3 * W * Γg ^ 2 * M ^ 2) := by ring
      _ ≤ 1044 * P := by linarith only [hd]
  have hT3 : M_v ^ 2 * ((38 / w ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
      (h * sh) * B_det * (R_G + B_det))) ≤ 3 * (10 : ℝ) ^ 6 * P := by
    have ha : h ^ 2 / (2 * (N : ℝ)) ≤ (h * sh) * G ^ 6 * Γg ^ 4 := by
      have h1 : h ^ 2 / (2 * (N : ℝ)) ≤ h ^ 2 :=
        div_le_self (sq_nonneg h) (by linarith only [hN1])
      have h2 : 1 ≤ G ^ 6 * Γg ^ 4 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hG1) (one_le_pow₀ hΓ1)
      calc h ^ 2 / (2 * (N : ℝ)) ≤ h * sh := h1.trans hh2_le
        _ ≤ (h * sh) * (G ^ 6 * Γg ^ 4) := le_mul_of_one_le_right (by positivity) h2
        _ = (h * sh) * G ^ 6 * Γg ^ 4 := by ring
    have hb : (h * sh) * B_det * (R_G + B_det) ≤ 70490 * (h * sh) * G ^ 6 * Γg ^ 4 := by
      have hm := mul_le_mul hB_le hRGB_le (by linarith only [hRG, hB_nn]) (by positivity)
      calc (h * sh) * B_det * (R_G + B_det) = (h * sh) * (B_det * (R_G + B_det)) := by ring
        _ ≤ (h * sh) * ((265 * G ^ 3 * Γg ^ 2) * (266 * G ^ 3 * Γg ^ 2)) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = 70490 * (h * sh) * G ^ 6 * Γg ^ 4 := by ring
    have hc : (38 / w ^ 2) * (h ^ 2 / (2 * (N : ℝ)) + (h * sh) * B_det * (R_G + B_det)) ≤
        3 * (10 : ℝ) ^ 6 * (h * sh) * G ^ 6 * W ^ 2 * Γg ^ 4 := by
      have hsum : h ^ 2 / (2 * (N : ℝ)) + (h * sh) * B_det * (R_G + B_det) ≤
          70491 * (h * sh) * G ^ 6 * Γg ^ 4 := by linarith only [ha, hb]
      calc (38 / w ^ 2) * _ = 38 * (1 / w ^ 2) * _ := by ring
        _ ≤ 38 * W ^ 2 * (70491 * (h * sh) * G ^ 6 * Γg ^ 4) :=
            mul_le_mul (by linarith only [hinv_w2]) hsum (by positivity) (by positivity)
        _ = 2678658 * ((h * sh) * G ^ 6 * W ^ 2 * Γg ^ 4) := by ring
        _ ≤ (3 * (10 : ℝ) ^ 6) * ((h * sh) * G ^ 6 * W ^ 2 * Γg ^ 4) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 3 * (10 : ℝ) ^ 6 * (h * sh) * G ^ 6 * W ^ 2 * Γg ^ 4 := by ring
    have hd : (h * sh) * G ^ 6 * W ^ 2 * Γg ^ 4 * M ^ 2 ≤ P := by
      have h123 := mul_le_mul (mul_le_mul (pow_le_pow_right₀ hG1 (by norm_num : 6 ≤ 9))
        (pow_le_pow_right₀ hW1 (by norm_num : 2 ≤ 3)) (by positivity) (by positivity))
        (pow_le_pow_right₀ hΓ1 (by norm_num : 4 ≤ 6)) (by positivity) (by positivity)
      calc (h * sh) * G ^ 6 * W ^ 2 * Γg ^ 4 * M ^ 2
          = (h * sh * M ^ 2) * (G ^ 6 * W ^ 2 * Γg ^ 4) := by ring
        _ ≤ (h * sh * M ^ 2) * (G ^ 9 * W ^ 3 * Γg ^ 6) :=
            mul_le_mul_of_nonneg_left h123 (by positivity)
        _ = P := by dsimp only [P]; ring
    calc M_v ^ 2 * _ ≤ M ^ 2 * (3 * (10 : ℝ) ^ 6 * (h * sh) * G ^ 6 * W ^ 2 * Γg ^ 4) :=
          mul_le_mul hM2 hc (by positivity) (by positivity)
      _ = 3 * (10 : ℝ) ^ 6 * ((h * sh) * G ^ 6 * W ^ 2 * Γg ^ 4 * M ^ 2) := by ring
      _ ≤ 3 * (10 : ℝ) ^ 6 * P := by linarith only [hd]
  have hT4 : M_v ^ 2 * ((300 / w ^ 3) * (h * sh) * (R_G + B_det) ^ 3) ≤ 6 * (10 : ℝ) ^ 9 * P := by
    have hcube : (R_G + B_det) ^ 3 ≤ (266 * G ^ 3 * Γg ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hRG, hB_nn]) hRGB_le 3
    have h1 := mul_le_mul hinv_w3 hcube (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hM2 (by positivity) (by positivity)
    calc M_v ^ 2 * ((300 / w ^ 3) * (h * sh) * (R_G + B_det) ^ 3)
        = 300 * (h * sh) * ((1 / w ^ 3) * (R_G + B_det) ^ 3 * M_v ^ 2) := by ring
      _ ≤ 300 * (h * sh) * (W ^ 3 * (266 * G ^ 3 * Γg ^ 2) ^ 3 * M ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 5646328800 * P := by dsimp only [P]; ring
      _ ≤ 6 * (10 : ℝ) ^ 9 * P := mul_le_mul_of_nonneg_right (by norm_num) hP_nn
  have hT5 : 2 * (4 / w) * (2 * M_v) * M_v * (R_G + 5) * (h * sh) / r_gap ^ 2 ≤ 96 * P := by
    rw [show 2 * (4 / w) * (2 * M_v) * M_v * (R_G + 5) * (h * sh) / r_gap ^ 2 =
      16 * (h * sh) * ((R_G + 5) * (1 / w) * (1 / r_gap ^ 2) * M_v ^ 2) by ring]
    have hR5 : R_G + 5 ≤ 6 * G ^ 9 := by
      have h1 : G ≤ G ^ 9 := le_self_pow₀ hG1 (by norm_num)
      linarith only [hRG_le, hG1, h1]
    have hW13 : 1 / w ≤ W ^ 3 := hw_le.trans (le_self_pow₀ hW1 (by norm_num))
    have hΓ26 : 1 / r_gap ^ 2 ≤ Γg ^ 6 := hinv_r2.trans (pow_le_pow_right₀ hΓ1 (by norm_num))
    have hm := mul_le_mul (mul_le_mul (mul_le_mul hR5 hW13 (by positivity) (by positivity))
      hΓ26 (by positivity) (by positivity)) hM2 (by positivity) (by positivity)
    calc 16 * (h * sh) * ((R_G + 5) * (1 / w) * (1 / r_gap ^ 2) * M_v ^ 2)
        ≤ 16 * (h * sh) * (6 * G ^ 9 * W ^ 3 * Γg ^ 6 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 96 * P := by dsimp only [P]; ring
  have hdist : M_v ^ 2 * ((4 / w) * (256 * (sh * R_G) ^ 3 / r_gap ^ 2 +
        h ^ 2 * (5 / 2 + 2 / r_gap)) +
      (38 / w ^ 2) * (h ^ 2 / (2 * (N : ℝ)) + (h * sh) * B_det * (R_G + B_det)) +
      (300 / w ^ 3) * (h * sh) * (R_G + B_det) ^ 3) =
      M_v ^ 2 * ((4 / w) * (256 * (sh * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (5 / 2 + 2 / r_gap))) +
      M_v ^ 2 * ((38 / w ^ 2) * (h ^ 2 / (2 * (N : ℝ)) + (h * sh) * B_det * (R_G + B_det))) +
      M_v ^ 2 * ((300 / w ^ 3) * (h * sh) * (R_G + B_det) ^ 3) := by ring
  rw [hdist]; linarith only [hT1, hT2, hT3, hT4, hT5, hP_nn]

private lemma trunc_var_aux {N : ℕ} (hN : 1 ≤ N)
    {w r_gap M_v W Γg M : ℝ} (hw : 0 < w) (hr : 0 < r_gap) (hMv : 0 ≤ M_v)
    (hW1 : 1 ≤ W) (hΓ1 : 1 ≤ Γg) (hM1 : 1 ≤ M)
    (hw_le : 1 / w ≤ W) (hr_le : 1 / r_gap ≤ Γg) (hMv_le : M_v ≤ M) :
    ((38 / w ^ 2) * M_v ^ 2) ^ 2 / 2 + 8 * (N : ℝ) ^ 2 * ((4 / w) * M_v ^ 2 / r_gap) ^ 2 ≤
      (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * W ^ 4 * Γg ^ 2 * M ^ 4 := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hW0 : 0 ≤ W := by linarith only [hW1]
  have hΓ0 : 0 ≤ Γg := by linarith only [hΓ1]
  have hM0 : 0 ≤ M := by linarith only [hM1]
  have hinv_w2 : 1 / w ^ 2 ≤ W ^ 2 := by
    rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (by rwa [← one_div]) 2
  have hinv_r2 : 1 / r_gap ^ 2 ≤ Γg ^ 2 := by
    rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (by rwa [← one_div]) 2
  have hM4 : M_v ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ hMv hMv_le 4
  have hA : ((38 / w ^ 2) * M_v ^ 2) ^ 2 / 2 ≤ 722 * (N : ℝ) ^ 2 * W ^ 4 * Γg ^ 2 * M ^ 4 := by
    rw [show ((38 / w ^ 2) * M_v ^ 2) ^ 2 / 2 = 722 * ((1 / w ^ 2) ^ 2 * M_v ^ 4) by ring]
    have h1 : (1 / w ^ 2) ^ 2 ≤ W ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hinv_w2 2).trans_eq (by ring)
    have h2 : 1 ≤ (N : ℝ) ^ 2 * Γg ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) (one_le_pow₀ hΓ1)
    have hm := mul_le_mul h1 hM4 (by positivity) (by positivity)
    have h3 : W ^ 4 * M ^ 4 ≤ (N : ℝ) ^ 2 * W ^ 4 * Γg ^ 2 * M ^ 4 := by
      calc W ^ 4 * M ^ 4 ≤ (W ^ 4 * M ^ 4) * ((N : ℝ) ^ 2 * Γg ^ 2) :=
            le_mul_of_one_le_right (by positivity) h2
        _ = (N : ℝ) ^ 2 * W ^ 4 * Γg ^ 2 * M ^ 4 := by ring
    calc 722 * ((1 / w ^ 2) ^ 2 * M_v ^ 4)
        ≤ 722 * ((N : ℝ) ^ 2 * W ^ 4 * Γg ^ 2 * M ^ 4) :=
          mul_le_mul_of_nonneg_left (hm.trans h3) (by norm_num)
      _ = 722 * (N : ℝ) ^ 2 * W ^ 4 * Γg ^ 2 * M ^ 4 := by ring
  have hB : 8 * (N : ℝ) ^ 2 * ((4 / w) * M_v ^ 2 / r_gap) ^ 2 ≤
      128 * (N : ℝ) ^ 2 * W ^ 4 * Γg ^ 2 * M ^ 4 := by
    rw [show 8 * (N : ℝ) ^ 2 * ((4 / w) * M_v ^ 2 / r_gap) ^ 2 =
      128 * (N : ℝ) ^ 2 * ((1 / w ^ 2) * (1 / r_gap ^ 2) * M_v ^ 4) by ring]
    have hm := mul_le_mul (mul_le_mul (hinv_w2.trans (pow_le_pow_right₀ hW1 (by norm_num : 2 ≤ 4)))
      hinv_r2 (by positivity) (by positivity)) hM4 (by positivity) (by positivity)
    calc 128 * (N : ℝ) ^ 2 * ((1 / w ^ 2) * (1 / r_gap ^ 2) * M_v ^ 4)
        ≤ 128 * (N : ℝ) ^ 2 * (W ^ 4 * Γg ^ 2 * M ^ 4) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 128 * (N : ℝ) ^ 2 * W ^ 4 * Γg ^ 2 * M ^ 4 := by ring
  have hnn : 0 ≤ (N : ℝ) ^ 2 * W ^ 4 * Γg ^ 2 * M ^ 4 := by positivity
  linarith only [hA, hB, hnn]

/-- Coarse polynomial upper bound for the per-step remainder `Rem_step` and Chebyshev variance
numerator of `prob_trunc_caccioppoli_compl_le`. -/
theorem trunc_rem_and_var_le {N : ℕ} (hN : 1 ≤ N)
    {h w r_gap R_G M_v : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hw : 0 < w) (hr : 0 < r_gap) (hRG : 0 ≤ R_G) (hMv : 0 ≤ M_v) :
    let B_det : ℝ := 5 + 2 * R_G ^ 2 / r_gap + 256 * R_G ^ 3 / r_gap ^ 2 + 2 / r_gap
    let Rem_step : ℝ :=
      (N : ℝ) * (4 * (2 * M_v * M_v + 2 * M_v ^ 2) * (h / r_gap ^ 2) ^ 2 +
        M_v ^ 2 * ((4 / w) * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 +
            h ^ 2 * (5 / 2 + 2 / r_gap)) +
          (38 / w ^ 2) * (h ^ 2 / (2 * (N : ℝ)) +
            h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
          (300 / w ^ 3) * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3) +
        2 * (4 / w) * (2 * M_v) * M_v * (R_G + 5) * h ^ ((3 : ℝ) / 2) / r_gap ^ 2)
    Rem_step ≤ (10 : ℝ) ^ 11 * (N : ℝ) * h * Real.sqrt h * (1 + R_G) ^ 9 *
        (1 + 1 / w) ^ 3 * (1 + 1 / r_gap) ^ 6 * (1 + M_v) ^ 2 ∧
    (((38 / w ^ 2) * M_v ^ 2) ^ 2 / 2 + 8 * (N : ℝ) ^ 2 * ((4 / w) * M_v ^ 2 / r_gap) ^ 2) ≤
      (10 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (1 + 1 / w) ^ 4 * (1 + 1 / r_gap) ^ 2 * (1 + M_v) ^ 4 := by
  intro B_det Rem_step
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hG1 : 1 ≤ 1 + R_G := by linarith only [hRG]
  have hW1 : 1 ≤ 1 + 1 / w := by
    have : 0 < 1 / w := by positivity
    linarith only [this]
  have hΓ1 : 1 ≤ 1 + 1 / r_gap := by
    have : 0 < 1 / r_gap := by positivity
    linarith only [this]
  have hM1 : 1 ≤ 1 + M_v := by linarith only [hMv]
  have hRG_le : R_G ≤ 1 + R_G := by linarith
  have hw_le : 1 / w ≤ 1 + 1 / w := by linarith
  have hr_le : 1 / r_gap ≤ 1 + 1 / r_gap := by linarith
  have hMv_le : M_v ≤ 1 + M_v := by linarith
  have hsh_le1 : Real.sqrt h ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hh1])
  have hh_le_sh : h ≤ Real.sqrt h := by
    have : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
    nlinarith only [this, hsh_le1, Real.sqrt_nonneg h]
  have hrpow32 : h ^ ((3 : ℝ) / 2) = h * Real.sqrt h := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hh0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hB_le : B_det ≤ 265 * (1 + R_G) ^ 3 * (1 + 1 / r_gap) ^ 2 := by
    have h1 : (5 : ℝ) ≤ 5 * (1 + R_G) ^ 3 * (1 + 1 / r_gap) ^ 2 := by
      have hge : 1 ≤ (1 + R_G) ^ 3 * (1 + 1 / r_gap) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hG1) (one_le_pow₀ hΓ1)
      have hmul := mul_le_mul_of_nonneg_left hge (by norm_num : (0 : ℝ) ≤ 5)
      linarith only [hmul, mul_assoc (5 : ℝ) ((1 + R_G) ^ 3) ((1 + 1 / r_gap) ^ 2)]
    have h2 : 2 * R_G ^ 2 / r_gap ≤ 2 * (1 + R_G) ^ 3 * (1 + 1 / r_gap) ^ 2 := by
      have ha : R_G ^ 2 ≤ (1 + R_G) ^ 3 :=
        (pow_le_pow_left₀ hRG hRG_le 2).trans (pow_le_pow_right₀ hG1 (by norm_num))
      have hb : 1 / r_gap ≤ (1 + 1 / r_gap) ^ 2 := hr_le.trans (le_self_pow₀ hΓ1 (by norm_num))
      rw [show 2 * R_G ^ 2 / r_gap = 2 * (R_G ^ 2 * (1 / r_gap)) by ring]
      have hmul := mul_le_mul ha hb (by positivity) (by positivity)
      linarith only [hmul, mul_assoc (2 : ℝ) ((1 + R_G) ^ 3) ((1 + 1 / r_gap) ^ 2)]
    have h3 : 256 * R_G ^ 3 / r_gap ^ 2 ≤ 256 * (1 + R_G) ^ 3 * (1 + 1 / r_gap) ^ 2 := by
      have ha : R_G ^ 3 ≤ (1 + R_G) ^ 3 := pow_le_pow_left₀ hRG hRG_le 3
      have hb : 1 / r_gap ^ 2 ≤ (1 + 1 / r_gap) ^ 2 := by
        rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (by rwa [← one_div]) 2
      rw [show 256 * R_G ^ 3 / r_gap ^ 2 = 256 * (R_G ^ 3 * (1 / r_gap ^ 2)) by ring]
      have hmul := mul_le_mul ha hb (by positivity) (by positivity)
      linarith only [hmul, mul_assoc (256 : ℝ) ((1 + R_G) ^ 3) ((1 + 1 / r_gap) ^ 2)]
    have h4 : 2 / r_gap ≤ 2 * (1 + R_G) ^ 3 * (1 + 1 / r_gap) ^ 2 := by
      have hb : 1 / r_gap ≤ (1 + R_G) ^ 3 * (1 + 1 / r_gap) ^ 2 :=
        (hr_le.trans (le_self_pow₀ hΓ1 (by norm_num))).trans
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hG1))
      rw [show 2 / r_gap = 2 * (1 / r_gap) by ring]
      linarith only [hb, mul_assoc (2 : ℝ) ((1 + R_G) ^ 3) ((1 + 1 / r_gap) ^ 2)]
    dsimp only [B_det]; linarith only [h1, h2, h3, h4]
  constructor
  · have hinner := trunc_rem_inner_aux hN hh0 (Real.sqrt_nonneg h) (Real.mul_self_sqrt hh0.le)
      hh_le_sh hw hr hRG hMv hG1 hW1 hΓ1 hM1 hRG_le hw_le hr_le hMv_le
      (by dsimp only [B_det]; positivity) hB_le
    dsimp only [Rem_step]; rw [hrpow32]
    refine (mul_le_mul_of_nonneg_left hinner hN_nn).trans_eq ?_
    ring
  · exact trunc_var_aux hN hw hr hMv hW1 hΓ1 hM1 hw_le hr_le hMv_le


end DeGiorgiStepBounds

end ProbabilityTheory
