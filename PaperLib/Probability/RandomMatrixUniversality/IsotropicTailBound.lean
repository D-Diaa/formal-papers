module

public import PaperLib.Probability.RandomMatrixUniversality.IsotropicGoodEvent

/-!
# Isotropic Tail Bounds and Conditional Main-Term Estimates

Provides elementary Young/Cauchy-Schwarz/Markov helpers, measurability of `isoGoodEvent`,
row-sum high-moment bounds, and the decoupled partial-expectation + row-polynomial tail estimate
`norm_integral_indicator_isoMainTerm_le` for the main isotropic recursion term.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Elementary real, complex, and measure inequalities -/

section ElementaryHelpers

/-- Elementary Young inequality for natural-number powers without `rpow`. -/
theorem pow_mul_pow_le_young {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ : 0 < θ)
    {m k : ℕ} (hk : k ≤ m) :
    x ^ (m - k) * y ^ k ≤ θ ^ k * x ^ m + θ⁻¹ ^ (m - k) * y ^ m := by
  by_cases h : y ≤ θ * x
  · have h1 : y ^ k ≤ θ ^ k * x ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hy h k
    have h2 : x ^ (m - k) * y ^ k ≤ θ ^ k * x ^ m := by
      calc x ^ (m - k) * y ^ k
          ≤ x ^ (m - k) * (θ ^ k * x ^ k) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hx _)
        _ = θ ^ k * (x ^ (m - k) * x ^ k) := by ring
        _ = θ ^ k * x ^ m := by rw [← pow_add, Nat.sub_add_cancel hk]
    exact h2.trans (le_add_of_nonneg_right (by positivity))
  · push Not at h
    have hx_le : x ≤ θ⁻¹ * y := by
      calc x = θ⁻¹ * (θ * x) := by field_simp [hθ.ne']
        _ ≤ θ⁻¹ * y := mul_le_mul_of_nonneg_left h.le (by positivity)
    have h1 : x ^ (m - k) ≤ θ⁻¹ ^ (m - k) * y ^ (m - k) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hx hx_le (m - k)
    have h2 : x ^ (m - k) * y ^ k ≤ θ⁻¹ ^ (m - k) * y ^ m := by
      calc x ^ (m - k) * y ^ k
          ≤ (θ⁻¹ ^ (m - k) * y ^ (m - k)) * y ^ k :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hy _)
        _ = θ⁻¹ ^ (m - k) * (y ^ (m - k) * y ^ k) := by ring
        _ = θ⁻¹ ^ (m - k) * y ^ m := by rw [← pow_add, Nat.sub_add_cancel hk]
    exact h2.trans (le_add_of_nonneg_left (by positivity))

/-- Elementary `(x + y)^m ≤ 2^m * (x^m + y^m)` for nonnegative reals. -/
theorem add_pow_le_two_pow_mul_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    (x + y) ^ m ≤ (2 : ℝ) ^ m * (x ^ m + y ^ m) := by
  have hmax : x + y ≤ 2 * max x y := by
    linarith [le_max_left x y, le_max_right x y]
  have hpow : (max x y) ^ m ≤ x ^ m + y ^ m := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (pow_nonneg hx _)
    · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (pow_nonneg hy _)
  calc (x + y) ^ m ≤ (2 * max x y) ^ m := pow_le_pow_left₀ (by linarith) hmax m
    _ = (2 : ℝ) ^ m * (max x y) ^ m := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ m * (x ^ m + y ^ m) := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Combined expansion and Young absorption for `Φ ^ k * (x + 8 * Φ) ^ (m - k)`. -/
theorem iso_young_absorb {x Φ θ : ℝ} (hx : 0 ≤ x) (hΦ : 0 ≤ Φ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    Φ ^ k * (x + 8 * Φ) ^ (m - k) ≤
      (2 : ℝ) ^ m * θ * x ^ m + (2 : ℝ) ^ m * (θ⁻¹ ^ m + (8 : ℝ) ^ m) * Φ ^ m := by
  have h2le : (2 : ℝ) ^ (m - k) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two (Nat.sub_le m k)
  have h8le : (8 : ℝ) ^ (m - k) ≤ (8 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le m k)
  have hθk : θ ^ k ≤ θ := by
    calc θ ^ k ≤ θ ^ 1 := pow_le_pow_of_le_one hθ0.le hθ1 hk1
      _ = θ := pow_one θ
  have hθinv1 : 1 ≤ θ⁻¹ := one_le_inv₀ hθ0 |>.mpr hθ1
  have hθinv : θ⁻¹ ^ (m - k) ≤ θ⁻¹ ^ m := pow_le_pow_right₀ hθinv1 (Nat.sub_le m k)
  have hstep1 : Φ ^ k * (x + 8 * Φ) ^ (m - k) ≤
      (2 : ℝ) ^ m * (x ^ (m - k) * Φ ^ k + (8 : ℝ) ^ m * Φ ^ m) := by
    have hadd := add_pow_le_two_pow_mul_add hx (by positivity : 0 ≤ 8 * Φ) (m - k)
    calc Φ ^ k * (x + 8 * Φ) ^ (m - k)
        ≤ Φ ^ k * ((2 : ℝ) ^ (m - k) * (x ^ (m - k) + (8 * Φ) ^ (m - k))) :=
          mul_le_mul_of_nonneg_left hadd (pow_nonneg hΦ _)
      _ = (2 : ℝ) ^ (m - k) *
            (x ^ (m - k) * Φ ^ k + (8 : ℝ) ^ (m - k) * (Φ ^ (m - k) * Φ ^ k)) := by
          rw [mul_pow]; ring
      _ = (2 : ℝ) ^ (m - k) * (x ^ (m - k) * Φ ^ k + (8 : ℝ) ^ (m - k) * Φ ^ m) := by
          rw [← pow_add, Nat.sub_add_cancel hkm]
      _ ≤ (2 : ℝ) ^ m * (x ^ (m - k) * Φ ^ k + (8 : ℝ) ^ m * Φ ^ m) :=
          mul_le_mul h2le
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right h8le (pow_nonneg hΦ _)))
            (by positivity) (by positivity)
  have hyng := pow_mul_pow_le_young hx hΦ hθ0 hkm
  have hstep2 : x ^ (m - k) * Φ ^ k ≤ θ * x ^ m + θ⁻¹ ^ m * Φ ^ m := by
    exact hyng.trans (add_le_add
      (mul_le_mul_of_nonneg_right hθk (pow_nonneg hx _))
      (mul_le_mul_of_nonneg_right hθinv (pow_nonneg hΦ _)))
  calc Φ ^ k * (x + 8 * Φ) ^ (m - k)
      ≤ (2 : ℝ) ^ m * (x ^ (m - k) * Φ ^ k + (8 : ℝ) ^ m * Φ ^ m) := hstep1
    _ ≤ (2 : ℝ) ^ m * ((θ * x ^ m + θ⁻¹ ^ m * Φ ^ m) + (8 : ℝ) ^ m * Φ ^ m) :=
        mul_le_mul_of_nonneg_left (add_le_add hstep2 le_rfl) (by positivity)
    _ = (2 : ℝ) ^ m * θ * x ^ m + (2 : ℝ) ^ m * (θ⁻¹ ^ m + (8 : ℝ) ^ m) * Φ ^ m := by ring

/-- Telescoping bound `‖x^k - y^k‖ ≤ k * B^(k - 1) * ‖x - y‖` for `‖x‖, ‖y‖ ≤ B`. -/
theorem norm_pow_sub_pow_le {x y : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (k : ℕ) :
    ‖x ^ k - y ^ k‖ ≤ (k : ℝ) * B ^ (k - 1) * ‖x - y‖ := by
  have hB : 0 ≤ B := (norm_nonneg x).trans hx
  induction k with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · have hid : x ^ (m + 2) - y ^ (m + 2) =
          x * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1) := by ring
      rw [hid]
      have h1 : ‖x * (x ^ (m + 1) - y ^ (m + 1))‖ ≤
          ((m + 1 : ℕ) : ℝ) * B ^ (m + 1) * ‖x - y‖ := by
        rw [norm_mul]
        calc ‖x‖ * ‖x ^ (m + 1) - y ^ (m + 1)‖
            ≤ B * (((m + 1 : ℕ) : ℝ) * B ^ m * ‖x - y‖) :=
              mul_le_mul hx ih (norm_nonneg _) hB
          _ = ((m + 1 : ℕ) : ℝ) * (B * B ^ m) * ‖x - y‖ := by ring
          _ = ((m + 1 : ℕ) : ℝ) * B ^ (m + 1) * ‖x - y‖ := by rw [← pow_succ']
      have h2 : ‖(x - y) * y ^ (m + 1)‖ ≤ B ^ (m + 1) * ‖x - y‖ := by
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
      calc ‖x * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1)‖
          ≤ ‖x * (x ^ (m + 1) - y ^ (m + 1))‖ + ‖(x - y) * y ^ (m + 1)‖ := norm_add_le _ _
        _ ≤ ((m + 1 : ℕ) : ℝ) * B ^ (m + 1) * ‖x - y‖ + B ^ (m + 1) * ‖x - y‖ :=
            add_le_add h1 h2
        _ = ((m + 2 : ℕ) : ℝ) * B ^ (m + 1) * ‖x - y‖ := by push_cast; ring

/-- Elementary Cauchy-Schwarz on an indicator set via AM-GM optimization (no `MemLp`/Hölder). -/
theorem integral_indicator_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {E : Set Ω} {M₂ : ℝ}
    (hE : MeasurableSet E) (_hf_nn : ∀ ω, 0 ≤ f ω)
    (hfi : Integrable (E.indicator f) P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P)
    (hM2 : ∫ ω, f ω ^ 2 ∂P ≤ M₂) (hM2_nn : 0 ≤ M₂) :
    ∫ ω, E.indicator f ω ∂P ≤ Real.sqrt (M₂ + 1) * Real.sqrt (P.real E) := by
  by_cases hPE : P.real E = 0
  · have hP0 : P E = 0 := by
      have hne : P E ≠ ⊤ := measure_ne_top P E
      rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left hne] at hPE
    have hae : E.indicator f =ᵐ[P] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hP0] with ω hω
      exact Set.indicator_of_notMem hω f
    rw [integral_congr_ae hae]
    simp only [Pi.zero_apply, integral_zero]
    positivity
  · have hPE_pos : 0 < P.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hPE)
    set a := Real.sqrt (M₂ + 1)
    set b := Real.sqrt (P.real E)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr hPE_pos
    set t := b / a
    have ht_pos : 0 < t := div_pos hb_pos ha_pos
    have hpt (ω : Ω) : E.indicator f ω ≤
        (t / 2) * f ω ^ 2 + (1 / (2 * t)) * E.indicator (fun _ ↦ (1 : ℝ)) ω := by
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, mul_one]
        have hsq : 0 ≤ (t * f ω - 1) ^ 2 := sq_nonneg _
        have h2t : 0 < 2 * t := by positivity
        have hnum : 2 * t * f ω ≤ t ^ 2 * f ω ^ 2 + 1 := by nlinarith
        rw [div_mul_eq_mul_div, one_div]
        have hcomb : t * f ω ^ 2 / 2 + (2 * t)⁻¹ = (t ^ 2 * f ω ^ 2 + 1) / (2 * t) := by
          field_simp [ht_pos.ne']
        rw [hcomb, le_div_iff₀ h2t]
        linarith
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero, add_zero]
        exact mul_nonneg (by positivity) (sq_nonneg _)
    have hind1 : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hE
    have hdom : Integrable (fun ω ↦
        (t / 2) * f ω ^ 2 + (1 / (2 * t)) * E.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      (hf2.const_mul _).add (hind1.const_mul _)
    have hint1 : ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real E := by
      rw [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one]
    calc ∫ ω, E.indicator f ω ∂P
        ≤ ∫ ω, ((t / 2) * f ω ^ 2 + (1 / (2 * t)) * E.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
          integral_mono hfi hdom hpt
      _ = (t / 2) * (∫ ω, f ω ^ 2 ∂P) + (1 / (2 * t)) * P.real E := by
          rw [integral_add (hf2.const_mul _) (hind1.const_mul _),
            integral_const_mul, integral_const_mul, hint1]
      _ ≤ (t / 2) * (M₂ + 1) + (1 / (2 * t)) * P.real E :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hM2]) (by positivity)) le_rfl
      _ = (t / 2) * a ^ 2 + (1 / (2 * t)) * b ^ 2 := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hPE_pos.le]
      _ = a * b := by dsimp only [t]; field_simp [ha_pos.ne', hb_pos.ne']; ring

/-- Elementary row-sum power bound `(1 + ∑ x, g x)^m ≤ (N + 1)^m * (1 + ∑ x, g x^m)`. -/
theorem one_add_sum_pow_le {N : ℕ} (g : Fin N → ℝ) (hg : ∀ x, 0 ≤ g x) (m : ℕ) :
    (1 + ∑ x : Fin N, g x) ^ m ≤ ((N : ℝ) + 1) ^ m * (1 + ∑ x : Fin N, g x ^ m) := by
  let h : Option (Fin N) → ℝ := Option.elim' 1 g
  have hh_nn (y : Option (Fin N)) : 0 ≤ h y := by
    cases y with
    | none => exact zero_le_one
    | some x => exact hg x
  have hsum1 : 1 + ∑ x : Fin N, g x = ∑ y : Option (Fin N), h y := by
    rw [Fintype.sum_option]; rfl
  have hsumm : 1 + ∑ x : Fin N, g x ^ m = ∑ y : Option (Fin N), h y ^ m := by
    rw [Fintype.sum_option]; simp [h]
  rw [hsum1, hsumm]
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_max_image Finset.univ h ⟨none, Finset.mem_univ _⟩
  have hcard : (Finset.univ : Finset (Option (Fin N))).card = N + 1 := by
    simp [Fintype.card_option, Fintype.card_fin]
  have hle : ∑ y : Option (Fin N), h y ≤ ((N : ℝ) + 1) * h y₀ := by
    calc ∑ y : Option (Fin N), h y
        ≤ ∑ _y : Option (Fin N), h y₀ := Finset.sum_le_sum fun y hy ↦ hy₀ y hy
      _ = ((N : ℝ) + 1) * h y₀ := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
  calc (∑ y : Option (Fin N), h y) ^ m
      ≤ (((N : ℝ) + 1) * h y₀) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun y _ ↦ hh_nn y) hle m
    _ = ((N : ℝ) + 1) ^ m * h y₀ ^ m := mul_pow _ _ _
    _ ≤ ((N : ℝ) + 1) ^ m * ∑ y : Option (Fin N), h y ^ m :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun y ↦ h y ^ m)
            (fun y _ ↦ pow_nonneg (hh_nn y) m) (Finset.mem_univ y₀))
          (by positivity)

/-- Cauchy-Schwarz `ℓ¹ ≤ √N ℓ²` for unit vectors `∑ ‖v c‖² = 1`. -/
theorem sum_norm_le_sqrt_of_sum_sq_eq_one {N : ℕ} {v : Fin N → ℂ}
    (hv : ∑ c : Fin N, ‖v c‖ ^ 2 = 1) :
    ∑ c : Fin N, ‖v c‖ ≤ Real.sqrt N := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ ↦ (1 : ℝ)) (fun c ↦ ‖v c‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hv] at hcs
  have hnn : 0 ≤ ∑ c : Fin N, ‖v c‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hcs

/-- Elementary threshold `∃ N₀, ∀ N ≥ N₀, 1 ≤ N → C * N^(-α) ≤ r` for `α, r > 0`. -/
theorem exists_nat_rpow_neg_bound {C α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → C * (N : ℝ) ^ (-α) ≤ r := by
  set C' := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨Nat.ceil ((C' / r) ^ α⁻¹) + 1, fun N hN hN1 ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hle1 : (C' / r) ^ α⁻¹ ≤ (N : ℝ) := by
    have h1 : (Nat.ceil ((C' / r) ^ α⁻¹) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : _ ≤ N)
    exact (Nat.le_ceil _).trans h1
  have hle2 : C' / r ≤ (N : ℝ) ^ α := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hle1 hα.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at hpow
  have hle3 : C' * (N : ℝ) ^ (-α) ≤ r := by
    rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hN_pos α)]
    rwa [div_le_iff₀ hr, mul_comm] at hle2
  exact (mul_le_mul_of_nonneg_right (le_max_left C 1)
    (Real.rpow_nonneg hN_pos.le _)).trans hle3

/-- Markov inequality for a `2p`-th moment on a probability space. -/
theorem measureReal_gt_le_of_norm_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℂ} {p : ℕ} (hint : Integrable (fun ω ↦ ‖f ω‖ ^ (2 * p)) P)
    {t M : ℝ} (ht : 0 < t) (hM : ∫ ω, ‖f ω‖ ^ (2 * p) ∂P ≤ M) :
    P.real {ω | t < ‖f ω‖} ≤ M / t ^ (2 * p) := by
  have htp : 0 < t ^ (2 * p) := pow_pos ht _
  have hsub : {ω | t < ‖f ω‖} ⊆ {ω | t ^ (2 * p) ≤ ‖f ω‖ ^ (2 * p)} :=
    fun ω hω ↦ pow_le_pow_left₀ ht.le (le_of_lt hω) _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ pow_nonneg (norm_nonneg (f ω)) (2 * p)) hint (t ^ (2 * p))
  have hmono : P.real {ω | t < ‖f ω‖} ≤ P.real {ω | t ^ (2 * p) ≤ ‖f ω‖ ^ (2 * p)} :=
    measureReal_mono hsub
  rw [le_div_iff₀ htp, mul_comm]
  exact (mul_le_mul_of_nonneg_left hmono htp.le).trans (hmarkov.trans hM)

end ElementaryHelpers


section MainTermBound

/-- Measurable good event combining the prior imaginary-part bound, the entrywise strong local law,
and the linear large-deviation bounds for `isoLin` and `isoRowLin`. -/
@[expose] def isoGoodEvent {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (z : ℂ) (v : Fin N → ℂ) (δ B : ℝ) : Set Ω :=
  {ω | (isoQuadMinor (H ω) ∅ z v).im ≤
         (resolventTransform (semicircleReal 0 1) z).im + B ∧
       (∀ i : Fin N, ‖minorResolvent (H ω) ∅ z i i -
         resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ δ * localLawControl N z) ∧
       (∀ i j : Fin N, i ≠ j →
         ‖minorResolvent (H ω) ∅ z i j‖ ≤ (N : ℝ) ^ δ * localLawControl N z) ∧
       (∀ i : Fin N,
         ‖isoLin (H ω) z v i‖ ≤
           (N : ℝ) ^ δ / Real.sqrt N * Real.sqrt (∑ k : Fin N, ‖isoVec (H ω) z v i k‖ ^ 2) ∧
         ‖isoRowLin (H ω) z v i‖ ≤
           (N : ℝ) ^ δ / Real.sqrt N * Real.sqrt (∑ k : Fin N, ‖isoRowVec (H ω) z v i k‖ ^ 2))}

theorem measurable_isoQuadMinor_upperMatrix {N : ℕ} (T : Finset (Fin N)) (z : ℂ)
    (v : Fin N → ℂ) :
    Measurable fun u : IsoUIdx N → ℂ ↦ isoQuadMinor (upperMatrix u) T z v := by
  simp_rw [isoQuadMinor_def]
  refine Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦ ?_
  exact (measurable_const.mul (measurable_minorResolvent_upperMatrix T z a b)).mul measurable_const

theorem measurableSet_isoGoodEvent {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (z : ℂ) (v : Fin N → ℂ) (δ B : ℝ) :
    MeasurableSet (isoGoodEvent H z v δ B) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hwu : Measurable (wignerUpper H) := (measurePreserving_wignerUpper hW).measurable
  have hG (a b : Fin N) : Measurable (fun ω ↦ minorResolvent (H ω) ∅ z a b) := by
    have heq : (fun ω ↦ minorResolvent (H ω) ∅ z a b) =
        fun ω ↦ minorResolvent (upperMatrix (wignerUpper H ω)) ∅ z a b :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]; exact (measurable_minorResolvent_upperMatrix ∅ z a b).comp hwu
  have hQ : Measurable (fun ω ↦ (isoQuadMinor (H ω) ∅ z v).im) := by
    have heq : (fun ω ↦ (isoQuadMinor (H ω) ∅ z v).im) =
        fun ω ↦ (isoQuadMinor (upperMatrix (wignerUpper H ω)) ∅ z v).im :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]; exact Complex.continuous_im.measurable.comp
      ((measurable_isoQuadMinor_upperMatrix ∅ z v).comp hwu)
  have hLin (i : Fin N) : Measurable (fun ω ↦ isoLin (H ω) z v i) := by
    have heq : (fun ω ↦ isoLin (H ω) z v i) =
        fun ω ↦ isoLin (upperMatrix (wignerUpper H ω)) z v i :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]; exact (measurable_isoLin_upperMatrix z v i).comp hwu
  have hRowLin (i : Fin N) : Measurable (fun ω ↦ isoRowLin (H ω) z v i) := by
    have heq : (fun ω ↦ isoRowLin (H ω) z v i) =
        fun ω ↦ isoRowLin (upperMatrix (wignerUpper H ω)) z v i :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]; exact (measurable_isoRowLin_upperMatrix z v i).comp hwu
  have hVec (i k : Fin N) : Measurable (fun ω ↦ isoVec (H ω) z v i k) := by
    have heq : (fun ω ↦ isoVec (H ω) z v i k) =
        fun ω ↦ isoVec (upperMatrix (wignerUpper H ω)) z v i k :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]; exact (measurable_isoVec_upperMatrix z v i k).comp hwu
  have hRowVec (i k : Fin N) : Measurable (fun ω ↦ isoRowVec (H ω) z v i k) := by
    have heq : (fun ω ↦ isoRowVec (H ω) z v i k) =
        fun ω ↦ isoRowVec (upperMatrix (wignerUpper H ω)) z v i k :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]; exact (measurable_isoRowVec_upperMatrix z v i k).comp hwu
  have heq_set : isoGoodEvent H z v δ B =
      {ω | (isoQuadMinor (H ω) ∅ z v).im ≤
          (resolventTransform (semicircleReal 0 1) z).im + B} ∩
      (⋂ i : Fin N, {ω | ‖minorResolvent (H ω) ∅ z i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ δ * localLawControl N z}) ∩
      (⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j),
          {ω | ‖minorResolvent (H ω) ∅ z i j‖ ≤ (N : ℝ) ^ δ * localLawControl N z}) ∩
      (⋂ i : Fin N,
        ({ω | ‖isoLin (H ω) z v i‖ ≤
            (N : ℝ) ^ δ / Real.sqrt N * Real.sqrt (∑ k : Fin N, ‖isoVec (H ω) z v i k‖ ^ 2)} ∩
         {ω | ‖isoRowLin (H ω) z v i‖ ≤
            (N : ℝ) ^ δ / Real.sqrt N *
              Real.sqrt (∑ k : Fin N, ‖isoRowVec (H ω) z v i k‖ ^ 2)})) := by
    ext ω; simp [isoGoodEvent, and_assoc]
  rw [heq_set]
  refine (((measurableSet_le hQ measurable_const).inter
    (MeasurableSet.iInter fun i ↦ measurableSet_le
      ((hG i i).sub measurable_const).norm measurable_const)).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hG i j).norm measurable_const)).inter
    (MeasurableSet.iInter fun i ↦
      (measurableSet_le (hLin i).norm (measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ fun k _ ↦ (hVec i k).norm.pow_const 2)))).inter
      (measurableSet_le (hRowLin i).norm (measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ fun k _ ↦ (hRowVec i k).norm.pow_const 2)))))


/-- High-moment bound for the row-sum `(1 + ∑ x, ‖H ω i x‖) ^ (2 * d)`. -/
theorem integral_row_sum_pow_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 1 ≤ N)
    (d : ℕ) (_hd : 1 ≤ d) {K : ℝ} (hK : 1 ≤ K) (i : Fin N)
    (hmom : ∀ x : Fin N,
      Integrable (fun ω ↦ ‖(Real.sqrt N : ℂ) * H ω i x‖ ^ (2 * d)) P ∧
      ∫ ω, ‖(Real.sqrt N : ℂ) * H ω i x‖ ^ (2 * d) ∂P ≤ K ^ (2 * d)) :
    Integrable (fun ω ↦ ((1 + ∑ x : Fin N, ‖H ω i x‖) ^ d) ^ 2) P ∧
      ∫ ω, ((1 + ∑ x : Fin N, ‖H ω i x‖) ^ d) ^ 2 ∂P ≤
        ((N : ℝ) + 1) ^ (2 * d + 1) * K ^ (2 * d) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hpow2 (ω : Ω) : ((1 + ∑ x : Fin N, ‖H ω i x‖) ^ d) ^ 2 =
      (1 + ∑ x : Fin N, ‖H ω i x‖) ^ (2 * d) := by rw [← pow_mul, mul_comm]
  simp_rw [hpow2]
  have hxi_int (x : Fin N) :
      Integrable (fun ω ↦ ‖H ω i x‖ ^ (2 * d)) P ∧
      ∫ ω, ‖H ω i x‖ ^ (2 * d) ∂P ≤ K ^ (2 * d) := by
    have hm := hmom x
    have hscale (ω : Ω) : ‖H ω i x‖ ^ (2 * d) ≤
        ‖(Real.sqrt N : ℂ) * H ω i x‖ ^ (2 * d) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
      have hsq1 : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
      exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hsq1) _
    have hint : Integrable (fun ω ↦ ‖H ω i x‖ ^ (2 * d)) P :=
      hm.1.mono' ((hWd.2.2.2.2.1 i x).norm.pow_const _).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hscale ω)
    exact ⟨hint, (integral_mono hint hm.1 hscale).trans hm.2⟩
  have hdom_int : Integrable (fun ω ↦ ((N : ℝ) + 1) ^ (2 * d) *
      (1 + ∑ x : Fin N, ‖H ω i x‖ ^ (2 * d))) P :=
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum _ fun x _ ↦ (hxi_int x).1)).const_mul _
  have hmeas_lhs : Measurable (fun ω ↦ (1 + ∑ x : Fin N, ‖H ω i x‖) ^ (2 * d)) :=
    (measurable_const.add
      (Finset.measurable_sum _ fun x _ ↦ (hWd.2.2.2.2.1 i x).norm)).pow_const _
  have hpt_le (ω : Ω) : (1 + ∑ x : Fin N, ‖H ω i x‖) ^ (2 * d) ≤
      ((N : ℝ) + 1) ^ (2 * d) * (1 + ∑ x : Fin N, ‖H ω i x‖ ^ (2 * d)) :=
    one_add_sum_pow_le (fun x ↦ ‖H ω i x‖) (fun _ ↦ norm_nonneg _) (2 * d)
  have hint_lhs : Integrable (fun ω ↦ (1 + ∑ x : Fin N, ‖H ω i x‖) ^ (2 * d)) P :=
    hdom_int.mono' hmeas_lhs.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg
        (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) _)]
      exact hpt_le ω)
  refine ⟨hint_lhs, (integral_mono hint_lhs hdom_int hpt_le).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _)
    (integrable_finsetSum _ fun x _ ↦ (hxi_int x).1), integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun x _ ↦ (hxi_int x).1]
  have hsum_le : 1 + ∑ x : Fin N, ∫ ω, ‖H ω i x‖ ^ (2 * d) ∂P ≤
      ((N : ℝ) + 1) * K ^ (2 * d) := by
    have hKpow : 1 ≤ K ^ (2 * d) := one_le_pow₀ hK
    calc 1 + ∑ x : Fin N, ∫ ω, ‖H ω i x‖ ^ (2 * d) ∂P
        ≤ K ^ (2 * d) + ∑ _x : Fin N, K ^ (2 * d) :=
          add_le_add hKpow (Finset.sum_le_sum fun x _ ↦ (hxi_int x).2)
      _ = ((N : ℝ) + 1) * K ^ (2 * d) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc ((N : ℝ) + 1) ^ (2 * d) * (1 + ∑ x : Fin N, ∫ ω, ‖H ω i x‖ ^ (2 * d) ∂P)
      ≤ ((N : ℝ) + 1) ^ (2 * d) * (((N : ℝ) + 1) * K ^ (2 * d)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((N : ℝ) + 1) ^ (2 * d + 1) * K ^ (2 * d) := by rw [pow_succ]; ring

/-- Decoupled bound on `∫_{E_good} Z^{(i) (p-1-a)} (Z^{(i)}*)^(p-b) isoMainTerm` combining
conditional `partialExp` cancellation on `isoGoodSet` with the row-polynomial bound on
`isoGoodSet \ E_good`. -/
theorem norm_integral_indicator_isoMainTerm_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 1 ≤ N)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹)
    {v : Fin N → ℂ} (hv : ∑ c : Fin N, ‖v c‖ ^ 2 = 1)
    {Φ : ℝ} (hΦ_lo : (Real.sqrt N)⁻¹ ≤ Φ) (hΦ_hi : Φ ≤ 1)
    (p M a b : ℕ) (hp : 1 ≤ p) (ha : a < p) (hb : b ≤ p) (i : Fin N)
    {K : ℝ} (hK : 1 ≤ K)
    (hmom : ∀ x y : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 2 * (2 * M + 2) * (2 * p) →
      Integrable (fun ω ↦ ‖(Real.sqrt N : ℂ) * H ω x y‖ ^ m) P ∧
      ∫ ω, ‖(Real.sqrt N : ℂ) * H ω x y‖ ^ m ∂P ≤ K ^ m)
    {E_good : Set Ω} (hEgood_meas : MeasurableSet E_good)
    (hsub_Gi : E_good ⊆ wignerUpper H ⁻¹' isoGoodSet H P z v Φ i)
    (hZi_le : ∀ ω ∈ E_good,
      ‖isoOffDiag (H ω) (insert i ∅) z v‖ ≤ ‖isoOffDiag (H ω) ∅ z v‖ + 8 * Φ) :
    let d_max : ℕ := (2 * M + 2) * (2 * p)
    let C_main : ℝ := ∑ k ∈ Finset.range (2 * p), isoMainTermConst M k K c₂
    let C_row : ℝ := ∑ k ∈ Finset.range (2 * p), isoRowPolyConst M k c₂
    let F : Ω → ℂ := fun ω ↦
      isoOffDiag (H ω) (insert i ∅) z v ^ (p - 1 - a) *
        star (isoOffDiag (H ω) (insert i ∅) z v) ^ (p - b) *
        isoMainTerm H P (H ω) z v M a b i
    Integrable (E_good.indicator F) P ∧
      ‖∫ ω, E_good.indicator F ω ∂P‖ ≤
        C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) *
          (∫ ω, (‖isoOffDiag (H ω) ∅ z v‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) ∂P +
            (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) +
        C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max * P.real E_goodᶜ +
        C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max *
          Real.sqrt (P.real {ω | ∃ x y : Fin N, 1 < ‖H ω x y‖}) := by
  intro d_max C_main C_row F
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc2_nn : 0 ≤ c₂ := hWd.1.le.trans hWd.2.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have h2N_ge1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
  have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN hz
  have hzim_ne : z.im ≠ 0 := hzim.ne'
  have hΦ_nn : 0 ≤ Φ := le_trans (by positivity) hΦ_lo
  have hCmain_nn : 0 ≤ C_main :=
    Finset.sum_nonneg fun k _ ↦ isoMainTermConst_nonneg M k (by linarith) hc2_nn
  have hCrow_nn : 0 ≤ C_row :=
    Finset.sum_nonneg fun k _ ↦ isoRowPolyConst_nonneg M k hc2_nn
  have hzim_ge_inv : (N : ℝ)⁻¹ ≤ z.im := by
    have h1 := (mem_localLawDomain_iff.mp hz).2.1
    have h2 : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-(1 : ℝ) + τ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hτ.1])
    rw [Real.rpow_neg_one] at h2
    exact h2.trans h1
  have hinv_im_le : z.im⁻¹ ≤ (N : ℝ) := by
    rw [← inv_inv (N : ℝ)]
    exact inv_anti₀ (by positivity) hzim_ge_inv
  have hZ_det (T : Finset (Fin N)) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
      ‖isoOffDiag A T z v‖ ≤ 2 * (N : ℝ) := by
    have h1 := norm_isoOffDiag_le hA T hzim_ne v
    rw [hv, mul_one, abs_of_pos hzim, div_eq_mul_inv] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hinv_im_le zero_le_two)
  have hwu : Measurable (wignerUpper H) := (measurePreserving_wignerUpper hW).measurable
  have hZ_meas (T : Finset (Fin N)) : Measurable (fun ω ↦ isoOffDiag (H ω) T z v) := by
    have heq : (fun ω ↦ isoOffDiag (H ω) T z v) =
        fun ω ↦ isoOffDiag (upperMatrix (wignerUpper H ω)) T z v :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]; exact (measurable_isoOffDiag_upperMatrix T z v).comp hwu
  set E_ent_set : Set Ω := {ω | ∃ x y : Fin N, 1 < ‖H ω x y‖}
  have hEent_meas : MeasurableSet E_ent_set := by
    have heq : E_ent_set = ⋃ x : Fin N, ⋃ y : Fin N, {ω | (1 : ℝ) < ‖H ω x y‖} := by
      ext ω; simp [E_ent_set]
    rw [heq]
    exact MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun y ↦
      measurableSet_lt measurable_const (hWd.2.2.2.2.1 x y).norm
  set G_i : Set Ω := wignerUpper H ⁻¹' isoGoodSet H P z v Φ i
  have hGi_meas : MeasurableSet G_i := (measurableSet_isoGoodSet H P z v Φ i).preimage hwu
  have hrow_mom_i := integral_row_sum_pow_le hW hN d_max (by dsimp only [d_max]; nlinarith) hK i
    (fun x ↦ hmom i x (2 * d_max) (by dsimp only [d_max]; nlinarith)
      (by dsimp only [d_max]; linarith))
  let Z : Ω → ℂ := fun ω ↦ isoOffDiag (H ω) ∅ z v
  let Z_i : Ω → ℂ := fun ω ↦ isoOffDiag (H ω) (insert i ∅) z v
  let g_u : (IsoUIdx N → ℂ) → ℂ := fun u ↦
    isoOffDiag (upperMatrix u) (insert i ∅) z v ^ (p - 1 - a) *
      star (isoOffDiag (upperMatrix u) (insert i ∅) z v) ^ (p - b)
  have hgu_meas : Measurable g_u :=
    ((measurable_isoOffDiag_upperMatrix (insert i ∅) z v).pow_const _).mul
      ((Complex.continuous_conj.measurable.comp
        (measurable_isoOffDiag_upperMatrix (insert i ∅) z v)).pow_const _)
  have hexp_eq : (p - 1 - a) + (p - b) = 2 * p - (a + b + 1) := by omega
  have hgu_bd (u : IsoUIdx N → ℂ) : ‖g_u u‖ ≤ (2 * (N : ℝ)) ^ (2 * p) := by
    dsimp only [g_u]
    rw [norm_mul, norm_pow, norm_pow, norm_star, ← pow_add, hexp_eq]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (hZ_det (insert i ∅) (upperMatrix u) (isHermitian_upperMatrix u)) _).trans
      (pow_le_pow_right₀ h2N_ge1 (Nat.sub_le _ _))
  have hmom_ab : ∀ x y : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ (2 * M + 2) * (a + b + 1) →
      Integrable (fun ω ↦ ‖(Real.sqrt N : ℂ) * H ω x y‖ ^ m) P ∧
      ∫ ω, ‖(Real.sqrt N : ℂ) * H ω x y‖ ^ m ∂P ≤ K ^ m := fun x y m hm1 hm2 ↦
    hmom x y m hm1 (by
      have h1 : a + b + 1 ≤ 2 * p := by omega
      nlinarith)
  let h_u : (IsoUIdx N → ℂ) → ℂ := fun u ↦
    g_u u * Set.indicator (isoGoodSet H P z v Φ i)
      (fun u' ↦ isoMainTerm H P (upperMatrix u') z v M a b i) u
  have hhu_int : Integrable h_u (Measure.pi (wignerEntryMeasures H P)) :=
    integrable_mul_indicator_isoMainTerm hW hN i hmom_ab hgu_meas hgu_bd
  have hmp := measurePreserving_wignerUpper hW
  have hcomp_eq : G_i.indicator (F) = h_u ∘ wignerUpper H := by
    funext ω
    by_cases hω : ω ∈ G_i
    · have hω' : wignerUpper H ω ∈ isoGoodSet H P z v Φ i := hω
      rw [Set.indicator_of_mem hω]
      dsimp only [Function.comp_apply, h_u, g_u, F, Z_i]
      rw [Set.indicator_of_mem hω', upperMatrix_wignerUpper (hW.isHermitian ω)]
    · have hω' : wignerUpper H ω ∉ isoGoodSet H P z v Φ i := hω
      rw [Set.indicator_of_notMem hω]
      dsimp only [Function.comp_apply, h_u]
      rw [Set.indicator_of_notMem hω', mul_zero]
  have hGi_int : Integrable (G_i.indicator (F)) P := by
    rw [hcomp_eq]; exact hmp.integrable_comp_of_integrable hhu_int
  have hEgood_int : Integrable (E_good.indicator (F)) P := by
    have heq : E_good.indicator (F) =
        E_good.indicator (G_i.indicator (F)) := by
      funext ω
      by_cases hω : ω ∈ E_good
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
          Set.indicator_of_mem (hsub_Gi hω)]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    rw [heq]; exact hGi_int.indicator hEgood_meas
  have hdiff_int : Integrable ((G_i \ E_good).indicator (F)) P := by
    have heq : (G_i \ E_good).indicator (F) =
        (G_i \ E_good).indicator (G_i.indicator (F)) := by
      funext ω
      by_cases hω : ω ∈ G_i \ E_good
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem hω.1]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    rw [heq]; exact hGi_int.indicator (hGi_meas.diff hEgood_meas)
  refine ⟨hEgood_int, ?_⟩
  -- Split `E_good.indicator = G_i.indicator - (G_i \ E_good).indicator`
  have hind_split : E_good.indicator (F) =
      fun ω ↦ G_i.indicator (F) ω -
        (G_i \ E_good).indicator (F) ω := by
    funext ω
    by_cases h1 : ω ∈ E_good
    · have h12 : ω ∉ G_i \ E_good := fun h ↦ h.2 h1
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hsub_Gi h1),
        Set.indicator_of_notMem h12, sub_zero]
    · by_cases h2 : ω ∈ G_i
      · have h21 : ω ∈ G_i \ E_good := ⟨h2, h1⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem h21, sub_self]
      · have h21 : ω ∉ G_i \ E_good := fun h ↦ h2 h.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem h21, sub_zero]
  have htri : ‖∫ ω, E_good.indicator (F) ω ∂P‖ ≤
      ‖∫ ω, G_i.indicator (F) ω ∂P‖ +
      ∫ ω, (G_i \ E_good).indicator (fun ω ↦ ‖F ω‖) ω ∂P := by
    rw [hind_split, integral_sub hGi_int hdiff_int]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun ω ↦ ?_))
    exact norm_indicator_eq_indicator_norm _ _
  -- Piece 1: `‖∫ G_i.indicator (F) ∂P‖` via `partialExp`
  have hpiece1 : ‖∫ ω, G_i.indicator (F) ω ∂P‖ ≤
      C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1) *
        (∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) ∂P +
          (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ) := by
    have hpe := integrable_and_integral_partialExp (wignerEntryMeasures H P) (upperTouchSet i)
      hhu_int
    have hgu_indep : IndepOf (upperTouchSet i) g_u := fun u w ↦ by
      have hZ := indepOf_isoOffDiag_insert z v i u w
      dsimp only at hZ
      dsimp only [g_u]
      rw [hZ]
    have hint_eq : ∫ ω, G_i.indicator (F) ω ∂P =
        ∫ u, partialExp (wignerEntryMeasures H P) (upperTouchSet i) h_u u
          ∂(Measure.pi (wignerEntryMeasures H P)) := by
      have hmap := integral_map (μ := P) (φ := wignerUpper H) (f := h_u)
        hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hhu_int.aestronglyMeasurable)
      rw [hmp.map_eq] at hmap
      rw [hpe.2, hmap]
      exact congr_arg (fun g ↦ ∫ ω, g ω ∂P) hcomp_eq
    rw [hint_eq]
    have hC_le : isoMainTermConst M (a + b) K c₂ ≤ C_main :=
      Finset.single_le_sum (f := fun k ↦ isoMainTermConst M k K c₂)
        (fun k _ ↦ isoMainTermConst_nonneg M k (by linarith) hc2_nn)
        (Finset.mem_range.mpr (by omega))
    have hpt_pe (u : IsoUIdx N → ℂ) :
        ‖partialExp (wignerEntryMeasures H P) (upperTouchSet i) h_u u‖ ≤
          (C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1)) * ‖g_u u‖ := by
      rw [show partialExp (wignerEntryMeasures H P) (upperTouchSet i) h_u u =
          g_u u * partialExp (wignerEntryMeasures H P) (upperTouchSet i)
            (fun u' ↦ Set.indicator (isoGoodSet H P z v Φ i)
              (fun u'' ↦ isoMainTerm H P (upperMatrix u'') z v M a b i) u') u from
        partialExp_mul_of_indepOf_left (wignerEntryMeasures H P) hgu_indep u, norm_mul, mul_comm]
      have hbd := norm_partialExp_indicator_isoMainTerm_le (z := z) (M := M) (a := a) (b := b)
        hW hN hK hv hΦ_lo hΦ_hi i hmom_ab u
      exact mul_le_mul_of_nonneg_right
        (hbd.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_le (by positivity)) (by positivity)))
        (norm_nonneg _)
    have hgu_norm_int : Integrable (fun u ↦ ‖g_u u‖) (Measure.pi (wignerEntryMeasures H P)) :=
      Integrable.of_bound hgu_meas.norm.aestronglyMeasurable ((2 * (N : ℝ)) ^ (2 * p))
        (.of_forall fun u ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hgu_bd u)
    have hstep1 : ‖∫ u, partialExp (wignerEntryMeasures H P) (upperTouchSet i) h_u u
          ∂(Measure.pi (wignerEntryMeasures H P))‖ ≤
        (C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1)) *
          ∫ ω, ‖Z_i ω‖ ^ (2 * p - (a + b + 1)) ∂P := by
      calc ‖∫ u, partialExp (wignerEntryMeasures H P) (upperTouchSet i) h_u u
            ∂(Measure.pi (wignerEntryMeasures H P))‖
          ≤ ∫ u, ‖partialExp (wignerEntryMeasures H P) (upperTouchSet i) h_u u‖
            ∂(Measure.pi (wignerEntryMeasures H P)) := norm_integral_le_integral_norm _
        _ ≤ ∫ u, (C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1)) * ‖g_u u‖
            ∂(Measure.pi (wignerEntryMeasures H P)) :=
            integral_mono hpe.1.norm (hgu_norm_int.const_mul _) hpt_pe
        _ = (C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1)) *
            ∫ u, ‖g_u u‖ ∂(Measure.pi (wignerEntryMeasures H P)) := integral_const_mul _ _
        _ = (C_main * (Real.sqrt N)⁻¹ * Φ ^ (a + b + 1)) *
            ∫ ω, ‖Z_i ω‖ ^ (2 * p - (a + b + 1)) ∂P := by
            congr 1
            have hmap := integral_map (μ := P) (φ := wignerUpper H) (f := fun u ↦ ‖g_u u‖)
              hmp.measurable.aemeasurable
              (by rw [hmp.map_eq]; exact hgu_norm_int.aestronglyMeasurable)
            rw [hmp.map_eq] at hmap
            rw [hmap]
            refine integral_congr_ae (.of_forall fun ω ↦ ?_)
            dsimp only [g_u, Z_i]
            rw [upperMatrix_wignerUpper (hW.isHermitian ω), norm_mul, norm_pow, norm_pow,
              norm_star, ← pow_add, hexp_eq]
    have hZi_pow_int : Integrable (fun ω ↦ ‖Z_i ω‖ ^ (2 * p - (a + b + 1))) P :=
      Integrable.of_bound ((hZ_meas (insert i ∅)).norm.pow_const _).aestronglyMeasurable
        ((2 * (N : ℝ)) ^ (2 * p))
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
          exact (pow_le_pow_left₀ (norm_nonneg _)
            (hZ_det (insert i ∅) (H ω) (hW.isHermitian ω)) _).trans
            (pow_le_pow_right₀ h2N_ge1 (Nat.sub_le _ _)))
    have hZshift_int : Integrable (fun ω ↦ (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1))) P :=
      Integrable.of_bound
        (((hZ_meas ∅).norm.add measurable_const).pow_const _).aestronglyMeasurable
        ((2 * (N : ℝ) + 8 * Φ) ^ (2 * p - (a + b + 1)))
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
          exact pow_le_pow_left₀ (by positivity)
            (add_le_add (hZ_det ∅ (H ω) (hW.isHermitian ω)) le_rfl) _)
    have hZi_split : ∫ ω, ‖Z_i ω‖ ^ (2 * p - (a + b + 1)) ∂P ≤
        ∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) ∂P +
          (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ := by
      have hdom : Integrable (fun ω ↦ (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) +
          E_goodᶜ.indicator (fun _ ↦ (2 * (N : ℝ)) ^ (2 * p)) ω) P :=
        hZshift_int.add ((integrable_const _).indicator hEgood_meas.compl)
      have hpt (ω : Ω) : ‖Z_i ω‖ ^ (2 * p - (a + b + 1)) ≤
          (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) +
            E_goodᶜ.indicator (fun _ ↦ (2 * (N : ℝ)) ^ (2 * p)) ω := by
        by_cases hω : ω ∈ E_good
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
          exact pow_le_pow_left₀ (norm_nonneg _) (hZi_le ω hω) _
        · rw [Set.indicator_of_mem (Set.mem_compl hω)]
          refine le_add_of_nonneg_of_le (pow_nonneg (by positivity) _) ?_
          exact (pow_le_pow_left₀ (norm_nonneg _)
            (hZ_det (insert i ∅) (H ω) (hW.isHermitian ω)) _).trans
            (pow_le_pow_right₀ h2N_ge1 (Nat.sub_le _ _))
      calc ∫ ω, ‖Z_i ω‖ ^ (2 * p - (a + b + 1)) ∂P
          ≤ ∫ ω, ((‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) +
              E_goodᶜ.indicator (fun _ ↦ (2 * (N : ℝ)) ^ (2 * p)) ω) ∂P :=
            integral_mono hZi_pow_int hdom hpt
        _ = ∫ ω, (‖Z ω‖ + 8 * Φ) ^ (2 * p - (a + b + 1)) ∂P +
            (2 * (N : ℝ)) ^ (2 * p) * P.real E_goodᶜ := by
            rw [integral_add hZshift_int ((integrable_const _).indicator hEgood_meas.compl),
              integral_indicator_const _ hEgood_meas.compl, smul_eq_mul,
              mul_comm (P.real E_goodᶜ)]
    exact hstep1.trans (mul_le_mul_of_nonneg_left hZi_split (by positivity))
  -- Piece 2: `∫ (G_i \ E_good).indicator (fun ω ↦ ‖F ω‖) ∂P`
  have hpiece2 : ∫ ω, (G_i \ E_good).indicator (fun ω ↦ ‖F ω‖) ω ∂P ≤
      C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max * P.real E_goodᶜ +
      C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max *
        Real.sqrt (P.real E_ent_set) := by
    have hCrow_le : isoRowPolyConst M (a + b) c₂ ≤ C_row :=
      Finset.single_le_sum (f := fun k ↦ isoRowPolyConst M k c₂)
        (fun k _ ↦ isoRowPolyConst_nonneg M k hc2_nn)
        (Finset.mem_range.mpr (by omega))
    let f_row : Ω → ℝ := fun ω ↦ (1 + ∑ x : Fin N, ‖H ω i x‖) ^ d_max
    have hfrow_nn (ω : Ω) : 0 ≤ f_row ω :=
      pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) _
    have hfrow_meas : Measurable f_row :=
      (measurable_const.add
        (Finset.measurable_sum _ fun x _ ↦ (hWd.2.2.2.2.1 i x).norm)).pow_const _
    have hfrow_int : Integrable f_row P := by
      have hdom : Integrable (fun ω ↦ 1 + f_row ω ^ 2) P :=
        (integrable_const _).add hrow_mom_i.1
      refine hdom.mono' hfrow_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hfrow_nn ω)]
      nlinarith [sq_nonneg (f_row ω - 1)]
    have hpt2 (ω : Ω) :
        (G_i \ E_good).indicator (fun ω ↦ ‖F ω‖) ω ≤
          E_goodᶜ.indicator (fun _ ↦ C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max) ω +
          (C_row * (2 * (N : ℝ)) ^ (2 * p)) * E_ent_set.indicator f_row ω := by
      by_cases hω : ω ∈ G_i \ E_good
      · rw [Set.indicator_of_mem hω]
        have hG_mem : wignerUpper H ω ∈ isoGoodSet H P z v Φ i := hω.1
        have hM_bd := norm_isoMainTerm_le_rowPoly (M := M) (a := a) (b := b) hW hN hv i hG_mem
        rw [upperMatrix_wignerUpper (hW.isHermitian ω)] at hM_bd
        have hR_ge1 : 1 ≤ 1 + ∑ x : Fin N, ‖H ω i x‖ :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        have hd_le : (2 * M + 2) * (a + b + 1) ≤ d_max :=
          Nat.mul_le_mul_left _ (by omega)
        have hM_bd2 : ‖isoMainTerm H P (H ω) z v M a b i‖ ≤ C_row * f_row ω :=
          hM_bd.trans (mul_le_mul hCrow_le (pow_le_pow_right₀ hR_ge1 hd_le)
            (by positivity) hCrow_nn)
        have hmain_bd : ‖F ω‖ ≤ C_row * (2 * (N : ℝ)) ^ (2 * p) * f_row ω := by
          dsimp only [F]
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_star, ← pow_add, hexp_eq]
          have hZbd : ‖Z_i ω‖ ^ (2 * p - (a + b + 1)) ≤ (2 * (N : ℝ)) ^ (2 * p) :=
            (pow_le_pow_left₀ (norm_nonneg _)
              (hZ_det (insert i ∅) (H ω) (hW.isHermitian ω)) _).trans
              (pow_le_pow_right₀ h2N_ge1 (Nat.sub_le _ _))
          calc ‖Z_i ω‖ ^ (2 * p - (a + b + 1)) * ‖isoMainTerm H P (H ω) z v M a b i‖
              ≤ (2 * (N : ℝ)) ^ (2 * p) * (C_row * f_row ω) :=
                mul_le_mul hZbd hM_bd2 (norm_nonneg _) (by positivity)
            _ = C_row * (2 * (N : ℝ)) ^ (2 * p) * f_row ω := by ring
        by_cases hent : ω ∈ E_ent_set
        · rw [Set.indicator_of_mem hent]
          refine hmain_bd.trans (le_add_of_nonneg_left ?_)
          by_cases hc : ω ∈ E_goodᶜ
          · rw [Set.indicator_of_mem hc]; positivity
          · rw [Set.indicator_of_notMem hc]
        · rw [Set.indicator_of_notMem hent, mul_zero, add_zero,
            Set.indicator_of_mem (Set.mem_compl hω.2)]
          have hrow_le : 1 + ∑ x : Fin N, ‖H ω i x‖ ≤ (N : ℝ) + 1 := by
            have hle1 (x : Fin N) : ‖H ω i x‖ ≤ 1 := by
              by_contra hgt; push Not at hgt; exact hent ⟨i, x, hgt⟩
            calc 1 + ∑ x : Fin N, ‖H ω i x‖
                ≤ 1 + ∑ _x : Fin N, (1 : ℝ) :=
                  add_le_add le_rfl (Finset.sum_le_sum fun x _ ↦ hle1 x)
              _ = (N : ℝ) + 1 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
                  ring
          exact hmain_bd.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) hrow_le d_max) (by positivity))
      · rw [Set.indicator_of_notMem hω]
        refine add_nonneg ?_ (mul_nonneg (by positivity) ?_)
        · by_cases hc : ω ∈ E_goodᶜ
          · rw [Set.indicator_of_mem hc]; positivity
          · rw [Set.indicator_of_notMem hc]
        · by_cases hent : ω ∈ E_ent_set
          · rw [Set.indicator_of_mem hent]; exact hfrow_nn ω
          · rw [Set.indicator_of_notMem hent]
    have hdom2 : Integrable (fun ω ↦
        E_goodᶜ.indicator (fun _ ↦ C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max) ω +
          (C_row * (2 * (N : ℝ)) ^ (2 * p)) * E_ent_set.indicator f_row ω) P :=
      ((integrable_const _).indicator hEgood_meas.compl).add
        ((hfrow_int.indicator hEent_meas).const_mul _)
    have hcs := integral_indicator_le_sqrt_mul_sqrt hEent_meas hfrow_nn
      (hfrow_int.indicator hEent_meas) hrow_mom_i.1 hrow_mom_i.2 (by positivity)
    have hsqrt_bd : Real.sqrt (((N : ℝ) + 1) ^ (2 * d_max + 1) * K ^ (2 * d_max) + 1) ≤
        ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max := by
      have hsq_eq : (((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max) ^ 2 =
          ((N : ℝ) + 1) ^ (2 * d_max + 2) * K ^ (2 * d_max) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        congr 2 <;> ring
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max),
        hsq_eq]
      refine Real.sqrt_le_sqrt ?_
      have h1_le : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (2 * d_max + 1) * K ^ (2 * d_max) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hK)
      have hpow_le : 2 * ((N : ℝ) + 1) ^ (2 * d_max + 1) ≤ ((N : ℝ) + 1) ^ (2 * d_max + 2) := by
        have heq : ((N : ℝ) + 1) ^ (2 * d_max + 2) =
            ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (2 * d_max + 1) := by
          rw [show 2 * d_max + 2 = (2 * d_max + 1) + 1 by ring, pow_succ']
        rw [heq]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc ((N : ℝ) + 1) ^ (2 * d_max + 1) * K ^ (2 * d_max) + 1
          ≤ 2 * (((N : ℝ) + 1) ^ (2 * d_max + 1) * K ^ (2 * d_max)) := by linarith
        _ = (2 * ((N : ℝ) + 1) ^ (2 * d_max + 1)) * K ^ (2 * d_max) := by ring
        _ ≤ ((N : ℝ) + 1) ^ (2 * d_max + 2) * K ^ (2 * d_max) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
    calc ∫ ω, (G_i \ E_good).indicator (fun ω ↦ ‖F ω‖) ω ∂P
        ≤ ∫ ω, (E_goodᶜ.indicator
            (fun _ ↦ C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max) ω +
            (C_row * (2 * (N : ℝ)) ^ (2 * p)) * E_ent_set.indicator f_row ω) ∂P := by
          have hnorm_int : Integrable
              ((G_i \ E_good).indicator (fun ω ↦ ‖F ω‖)) P := by
            have heq : (G_i \ E_good).indicator (fun ω ↦ ‖F ω‖) =
                fun ω ↦ ‖(G_i \ E_good).indicator (F) ω‖ :=
              funext fun ω ↦ (norm_indicator_eq_indicator_norm _ _).symm
            rw [heq]; exact hdiff_int.norm
          exact integral_mono hnorm_int hdom2 hpt2
      _ = C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max * P.real E_goodᶜ +
          (C_row * (2 * (N : ℝ)) ^ (2 * p)) * ∫ ω, E_ent_set.indicator f_row ω ∂P := by
          rw [integral_add ((integrable_const _).indicator hEgood_meas.compl)
            ((hfrow_int.indicator hEent_meas).const_mul _),
            integral_indicator_const _ hEgood_meas.compl, smul_eq_mul, mul_comm (P.real _),
            integral_const_mul]
      _ ≤ C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max * P.real E_goodᶜ +
          (C_row * (2 * (N : ℝ)) ^ (2 * p)) *
            (((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max * Real.sqrt (P.real E_ent_set)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_right hsqrt_bd (Real.sqrt_nonneg _)))
            (by positivity))
      _ = C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ d_max * P.real E_goodᶜ +
          C_row * (2 * (N : ℝ)) ^ (2 * p) * ((N : ℝ) + 1) ^ (d_max + 1) * K ^ d_max *
            Real.sqrt (P.real E_ent_set) := by ring
  exact htri.trans (by linarith)

end MainTermBound

end ProbabilityTheory
