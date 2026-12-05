module

public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Exponential Parameter Interpolation, Iterated Hölder Propagation, and Spectral Wave Packets

Analytic pillars for Carleman interpolation and quantitative unique continuation on complex Hilbert
spaces: exponential parameter optimization, iterated Hölder propagation, spectral subspaces and
positive truncated shifted operators for semibounded self-adjoint operators, hyperbolic spectral
wave packets solving `(-∂_t^2 + P + c') F_t = 0`, and abstract spectral unique continuation.

## Main declarations

* Exponential interpolation (`\label{lem:pde-carleman-exp-interp}`):
  `le_mul_rpow_of_forall_Ioo_exp_of_le_mul`, `le_mul_rpow_of_forall_Ioo_exp`,
  `exists_mul_rpow_of_forall_Ioo_exp`, `le_mul_rpow_of_forall_Ioo_exp_sq`,
  `le_mul_rpow_of_forall_Ioo_three_exp_sq`, `not_exists_mul_rpow_without_apriori_bound`.
* Iterated Hölder (`\label{lem:pde-carleman-iterated-holder}`):
  `exists_iterated_holder_bound`, `le_mul_rpow_iterated_holder_const`.
* Spectral wave packets (`\label{def:pde-carleman-spectral-wave}`,
  `\label{prop:pde-carleman-spectral-wave}`): `spectralSubspace`, `truncatedShiftedOp`,
  `spectralSinhWave`, `spectralCoshWave`, `apply_spectralSinhWave_add_smul`,
  `norm_le_norm_spectralCoshWave`, `norm_spectralCoshWave_le`, `norm_spectralSinhWave_le`.
* Spectral UCP (`\label{thm:pde-carleman-spectral-ucp}`):
  `exists_exp_bound_of_spectral_observability`, `exists_nontrivial_spectralSubspace_witness`.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped InnerProductSpace ENNReal Topology

namespace TauCeti.PDE

/-! ### Exponential parameter optimization -/

section ExponentialInterpolation

private lemma rpow_split_of_nonneg {x θ : ℝ} (hx : 0 ≤ x) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    x = x ^ θ * x ^ (1 - θ) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow hθ.1.ne', zero_mul]
  · rw [← Real.rpow_add hxpos, add_sub_cancel, Real.rpow_one]

private lemma eq_zero_of_forall_Ioo_exp_neg {p q α C h₀ : ℝ} (hp : 0 ≤ p) (hα : 0 < α)
    (hh₀ : 0 < h₀) (hb : ∀ h ∈ Ioo 0 h₀, p ≤ C * (Real.exp (-α / h) * q)) : p = 0 := by
  refine le_antisymm ?_ hp
  have hneg : Tendsto (fun n : ℕ ↦ -(α / h₀) * ((n : ℝ) + 2)) atTop atBot :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
      (neg_lt_zero.mpr (div_pos hα hh₀))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := C * q)).mul (Real.tendsto_exp_atBot.comp hneg))
    (Eventually.of_forall fun n : ℕ ↦ ?_)
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 := hb (h₀ / ((n : ℝ) + 2))
    ⟨div_pos hh₀ hn2, div_lt_self hh₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  rw [show -α / (h₀ / ((n : ℝ) + 2)) = -(α / h₀ * ((n : ℝ) + 2)) by
    field_simp [hh₀.ne', hn2.ne']] at h1; linarith

/-- Exponential parameter optimization (two-constant form) with `ν = β / (α + β)`. -/
theorem le_mul_rpow_of_forall_Ioo_exp_of_le_mul {p q r α β C₀ C h₀ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hα : 0 < α) (hβ : 0 < β) (hC₀ : 0 < C₀) (hC : 0 < C)
    (hh₀ : 0 < h₀) (hpq : p ≤ C₀ * q)
    (hbound : ∀ h ∈ Ioo 0 h₀, p ≤ C * (Real.exp (-α / h) * q + Real.exp (β / h) * r)) :
    p ≤ max (2 * C) (C₀ * Real.exp (α / h₀)) * q ^ (β / (α + β)) * r ^ (1 - β / (α + β)) := by
  set ν : ℝ := β / (α + β); have hαβ : 0 < α + β := add_pos hα hβ
  have h1ν : 1 - ν = α / (α + β) := by dsimp only [ν]; field_simp [hαβ.ne']; ring
  have h1ν_pos : 0 < 1 - ν := by rw [h1ν]; exact div_pos hα hαβ
  have hν_mem : ν ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hβ hαβ, by linarith⟩
  rcases hq.eq_or_lt with rfl | hq_pos
  · rw [le_antisymm (by simpa using hpq) hp]; positivity
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [eq_zero_of_forall_Ioo_exp_neg hp hα hh₀ fun h hh ↦ by simpa using hbound h hh]; positivity
  by_cases hqr : q ≤ r
  · have hC₀_le : C₀ ≤ max (2 * C) (C₀ * Real.exp (α / h₀)) :=
      (le_mul_of_one_le_right hC₀.le (Real.one_le_exp (div_pos hα hh₀).le)).trans (le_max_right _ _)
    calc p ≤ C₀ * (q ^ ν * q ^ (1 - ν)) := by rwa [← rpow_split_of_nonneg hq_pos.le hν_mem]
      _ ≤ C₀ * q ^ ν * r ^ (1 - ν) := by rw [mul_assoc]; gcongr
      _ ≤ _ := by gcongr
  · push Not at hqr
    have hlog : 0 < Real.log (q / r) := Real.log_pos ((one_lt_div hr_pos).mpr hqr)
    set hStar : ℝ := (α + β) / Real.log (q / r)
    by_cases hlt : hStar < h₀
    · have h1 := hbound hStar ⟨div_pos hαβ hlog, hlt⟩
      have hexp1 : Real.exp (-α / hStar) * q = q ^ ν * r ^ (1 - ν) := by
        rw [show -α / hStar = Real.log (q / r) * (-(1 - ν)) by
            rw [h1ν]; dsimp only [hStar]; field_simp [hαβ.ne', hlog.ne'],
          Real.exp_mul, Real.exp_log (div_pos hq_pos hr_pos), Real.div_rpow hq_pos.le hr_pos.le,
          Real.rpow_neg hq_pos.le, Real.rpow_neg hr_pos.le, div_eq_mul_inv, inv_inv]
        conv_lhs => rhs; rw [rpow_split_of_nonneg hq_pos.le hν_mem]
        field_simp [(Real.rpow_pos_of_pos hq_pos (1 - ν)).ne']
      have hexp2 : Real.exp (β / hStar) * r = q ^ ν * r ^ (1 - ν) := by
        rw [show β / hStar = Real.log (q / r) * ν by
            dsimp [ν, hStar]; field_simp [hαβ.ne', hlog.ne'],
          Real.exp_mul, Real.exp_log (div_pos hq_pos hr_pos), Real.div_rpow hq_pos.le hr_pos.le,
          div_eq_mul_inv]
        conv_lhs => rhs; rw [rpow_split_of_nonneg hr_pos.le hν_mem]
        field_simp [(Real.rpow_pos_of_pos hr_pos ν).ne']
      rw [hexp1, hexp2] at h1
      exact (by linarith : p ≤ 2 * C * q ^ ν * r ^ (1 - ν)).trans (by gcongr; exact le_max_left _ _)
    · push Not at hlt
      have hratio : (q / r) ^ (1 - ν) ≤ Real.exp (α / h₀) := by
        rw [Real.rpow_def_of_pos (div_pos hq_pos hr_pos)]; refine Real.exp_monotone ?_
        have h2 := mul_le_mul_of_nonneg_right
          ((le_div_iff₀ hh₀).mpr (by linarith [(le_div_iff₀ hlog).mp hlt]) :
            Real.log (q / r) ≤ (α + β) / h₀) h1ν_pos.le
        rw [h1ν, show (α + β) / h₀ * (α / (α + β)) = α / h₀ by field_simp [hαβ.ne', hh₀.ne']] at h2
        rwa [h1ν]
      have hq_eq : q = (q / r) ^ (1 - ν) * q ^ ν * r ^ (1 - ν) := by
        rw [Real.div_rpow hq_pos.le hr_pos.le]
        conv_lhs => rw [rpow_split_of_nonneg hq_pos.le hν_mem]
        field_simp [(Real.rpow_pos_of_pos hr_pos (1 - ν)).ne']
      calc p ≤ C₀ * ((q / r) ^ (1 - ν) * q ^ ν * r ^ (1 - ν)) := by rwa [← hq_eq]
        _ ≤ C₀ * (Real.exp (α / h₀) * q ^ ν * r ^ (1 - ν)) := by gcongr
        _ = (C₀ * Real.exp (α / h₀)) * q ^ ν * r ^ (1 - ν) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Normalized exponential parameter optimization with `C' = 2 * max C (C * Real.exp (α / h₀))`. -/
theorem le_mul_rpow_of_forall_Ioo_exp {p q r α β C h₀ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) (hh₀ : 0 < h₀)
    (hpq : p ≤ C * q)
    (hbound : ∀ h ∈ Ioo 0 h₀, p ≤ C * (Real.exp (-α / h) * q + Real.exp (β / h) * r)) :
    p ≤ 2 * max C (C * Real.exp (α / h₀)) * q ^ (β / (α + β)) * r ^ (1 - β / (α + β)) :=
  (le_mul_rpow_of_forall_Ioo_exp_of_le_mul hp hq hr hα hβ hC hC hh₀ hpq hbound).trans <| by
    have : max (2 * C) (C * Real.exp (α / h₀)) ≤ 2 * max C (C * Real.exp (α / h₀)) :=
      max_le (by linarith [le_max_left C (C * Real.exp (α / h₀))])
        (by linarith [le_max_right C (C * Real.exp (α / h₀)),
          show (0 : ℝ) ≤ C * Real.exp (α / h₀) by positivity])
    gcongr

/-- Uniform exponential interpolation lemma with constants independent of `p, q, r`. -/
theorem exists_mul_rpow_of_forall_Ioo_exp {α β A h₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hh₀ : 0 < h₀) :
    ∃ C' > 0, ∃ ν ∈ Ioo (0 : ℝ) 1, ∀ {p q r : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ r → p ≤ A * q →
      (∀ h ∈ Ioo 0 h₀, p ≤ Real.exp (-α / h) * q + Real.exp (β / h) * r) →
      p ≤ C' * q ^ ν * r ^ (1 - ν) :=
  ⟨max 2 (A * Real.exp (α / h₀)), by positivity, β / (α + β),
    ⟨div_pos hβ (add_pos hα hβ), (div_lt_one (add_pos hα hβ)).mpr (by linarith)⟩,
    fun hp hq hr hpq hb ↦ by
      simpa using le_mul_rpow_of_forall_Ioo_exp_of_le_mul hp hq hr hα hβ hA one_pos hh₀ hpq
        (fun h hh ↦ by simpa using hb h hh)⟩

/-- Squared-norm exponential parameter optimization for `L²` Carleman estimates. -/
theorem le_mul_rpow_of_forall_Ioo_exp_sq {p q r α β C₀ C h₀ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hα : 0 < α) (hβ : 0 < β) (hC₀ : 0 < C₀) (hC : 0 < C)
    (hh₀ : 0 < h₀) (hpq : p ≤ C₀ * q)
    (hbound : ∀ h ∈ Ioo 0 h₀,
      p ^ 2 ≤ C * (Real.exp (-(2 * α) / h) * q ^ 2 + Real.exp (2 * β / h) * r ^ 2)) :
    p ≤ Real.sqrt (max (2 * C) (C₀ ^ 2 * Real.exp (2 * α / h₀))) *
      q ^ (β / (α + β)) * r ^ (1 - β / (α + β)) := by
  have hsq := le_mul_rpow_of_forall_Ioo_exp_of_le_mul (sq_nonneg p) (sq_nonneg q) (sq_nonneg r)
    (by linarith : 0 < 2 * α) (by linarith : 0 < 2 * β) (sq_pos_of_pos hC₀) hC hh₀
    ((pow_le_pow_left₀ hp hpq 2).trans_eq (mul_pow C₀ q 2)) hbound
  rw [show (2 * β) / (2 * α + 2 * β) = β / (α + β) by field_simp [(add_pos hα hβ).ne']] at hsq
  have h2 {x y : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ y = (x ^ y) ^ 2 := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]
  exact (sq_le_sq₀ hp (by positivity)).mp <| hsq.trans_eq <| by
    rw [h2 hq, h2 hr]; ring_nf; rw [Real.sq_sqrt (by positivity)]; ring

/-- Three-weight squared-norm Carleman interpolation for `b₁ < b₂ < b₃`. -/
theorem le_mul_rpow_of_forall_Ioo_three_exp_sq {p q r b₁ b₂ b₃ C₀ C h₀ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hb₁₂ : b₁ < b₂) (hb₂₃ : b₂ < b₃)
    (hC₀ : 0 < C₀) (hC : 0 < C) (hh₀ : 0 < h₀) (hpq : p ≤ C₀ * q)
    (hbound : ∀ h ∈ Ioo 0 h₀, Real.exp (2 * b₂ / h) * p ^ 2 ≤
      C * (Real.exp (2 * b₁ / h) * q ^ 2 + Real.exp (2 * b₃ / h) * r ^ 2)) :
    p ≤ Real.sqrt (max (2 * C) (C₀ ^ 2 * Real.exp (2 * (b₂ - b₁) / h₀))) *
      q ^ ((b₃ - b₂) / (b₃ - b₁)) * r ^ (1 - (b₃ - b₂) / (b₃ - b₁)) := by
  have h1 := le_mul_rpow_of_forall_Ioo_exp_sq hp hq hr (sub_pos.mpr hb₁₂) (sub_pos.mpr hb₂₃)
    hC₀ hC hh₀ hpq fun h hh ↦ by
      have hmul := mul_le_mul_of_nonneg_left (hbound h hh) (Real.exp_pos (-(2 * b₂ / h))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      refine hmul.trans_eq ?_
      rw [show Real.exp (-(2 * (b₂ - b₁)) / h) = Real.exp (-(2 * b₂ / h)) * Real.exp (2 * b₁ / h)
            by rw [← Real.exp_add]; congr 1; ring,
          show Real.exp (2 * (b₃ - b₂) / h) = Real.exp (-(2 * b₂ / h)) * Real.exp (2 * b₃ / h)
            by rw [← Real.exp_add]; congr 1; ring]; ring
  simpa only [show b₂ - b₁ + (b₃ - b₂) = b₃ - b₁ by ring] using h1

/-- Sharpness counterexample: omitting `p ≤ C₀ * q` breaks uniform interpolation on `(0, h₀)`. -/
theorem not_exists_mul_rpow_without_apriori_bound {α β C h₀ : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    ¬ ∃ C' > 0, ∃ ν ∈ Ioo (0 : ℝ) 1, ∀ p q r : ℝ, 0 < p → 0 < q → 0 < r →
      (∀ h ∈ Ioo 0 h₀, p ≤ C * (Real.exp (-α / h) * q + Real.exp (β / h) * r)) →
      p ≤ C' * q ^ ν * r ^ (1 - ν) := by
  rintro ⟨C', hC', ν, hν, hforall⟩
  set p : ℝ := C * Real.exp (β / h₀); have hp : 0 < p := by positivity
  set q : ℝ := (p / (2 * C')) ^ (1 / ν)
  have hres := hforall p q 1 hp (Real.rpow_pos_of_pos (div_pos hp (by positivity)) _) one_pos
    fun h hh ↦ by
      have := Real.exp_monotone (div_le_div_of_nonneg_left hβ.le hh.1 hh.2.le)
      have : 0 ≤ Real.exp (-α / h) * q := by positivity
      dsimp only [p]; nlinarith
  rw [Real.one_rpow, mul_one, ← Real.rpow_mul (div_pos hp (by positivity)).le,
    one_div_mul_cancel hν.1.ne', Real.rpow_one] at hres
  have : C' * (p / (2 * C')) = p / 2 := by field_simp [hC'.ne']
  linarith

end ExponentialInterpolation

/-! ### Iterated Hölder propagation -/

section IteratedHolder

/-- Variable-exponent iterated Hölder propagation with constants independent of `A, B, D`. -/
theorem exists_iterated_holder_bound (N : ℕ) {C₀' : ℝ} (hC₀' : 0 < C₀')
    (C : Fin (N + 1) → ℝ) (hC : ∀ k, 0 < C k)
    (ν : Fin (N + 1) → ℝ) (hν : ∀ k, ν k ∈ Ioo (0 : ℝ) 1) :
    ∃ C_tilde > 0, ∃ ν_tilde ∈ Ioo (0 : ℝ) 1,
      ∀ {A B : ℝ} {D : Fin (N + 1) → ℝ}, 0 ≤ A → 0 ≤ B → (∀ k, 0 ≤ D k) →
        B ≤ C₀' * A → D 0 ≤ C 0 * A ^ (ν 0) * B ^ (1 - ν 0) →
        (∀ k : Fin N, D k.succ ≤ C k.succ * A ^ (ν k.succ) * (B + D k.castSucc) ^ (1 - ν k.succ)) →
        D (Fin.last N) ≤ C_tilde * A ^ ν_tilde * B ^ (1 - ν_tilde) := by
  induction N with
  | zero => exact ⟨C 0, hC 0, ν 0, hν 0, fun _ _ _ _ hD0 _ ↦ hD0⟩
  | succ N ih =>
    obtain ⟨K, hK, θ, hθ, hIH⟩ := ih (fun k ↦ C k.castSucc) (fun k ↦ hC k.castSucc)
      (fun k ↦ ν k.castSucc) (fun k ↦ hν k.castSucc)
    set η : ℝ := ν (Fin.last (N + 1)); have hη := hν (Fin.last (N + 1))
    set θ' : ℝ := η + θ * (1 - η); have h1θ' : 1 - θ' = (1 - θ) * (1 - η) := by dsimp [θ']; ring
    have hθ'_mem : θ' ∈ Ioo (0 : ℝ) 1 :=
      ⟨by nlinarith [hη.1, hη.2, hθ.1], by linarith [mul_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hη.2)]⟩
    refine ⟨C (Fin.last (N + 1)) * (C₀' ^ θ + K) ^ (1 - η),
      mul_pos (hC _) (Real.rpow_pos_of_pos (by positivity) _), θ', hθ'_mem,
      fun {A B D} hA hB hD hBA hD0 hstep ↦ ?_⟩
    have hprev := hIH hA hB (fun k ↦ hD k.castSucc) hBA hD0 fun k ↦ hstep k.castSucc
    have hB_le : B ≤ C₀' ^ θ * A ^ θ * B ^ (1 - θ) := by
      rw [← Real.mul_rpow hC₀'.le hA]
      exact (rpow_split_of_nonneg hB hθ).trans_le
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB hBA hθ.1.le) (Real.rpow_nonneg hB _))
    have hpow : (B + D (Fin.last N).castSucc) ^ (1 - η) ≤
        (C₀' ^ θ + K) ^ (1 - η) * A ^ (θ * (1 - η)) * B ^ ((1 - θ) * (1 - η)) := by
      have h1 := Real.rpow_le_rpow (add_nonneg hB (hD _))
        (by linarith : B + D (Fin.last N).castSucc ≤ (C₀' ^ θ + K) * (A ^ θ * B ^ (1 - θ)))
        (sub_pos.mpr hη.2).le
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
        ← Real.rpow_mul hA, ← Real.rpow_mul hB] at h1; linarith
    have hA_comb : A ^ η * A ^ (θ * (1 - η)) = A ^ θ' := by
      rcases hA.eq_or_lt with rfl | hApos
      · rw [Real.zero_rpow hη.1.ne', zero_mul, Real.zero_rpow hθ'_mem.1.ne']
      · rw [← Real.rpow_add hApos]
    have hlast := hstep (Fin.last N); rw [Fin.succ_last] at hlast
    exact (hlast.trans (mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (hC _).le (Real.rpow_nonneg hA _)))).trans_eq <| by rw [← h1θ', ← hA_comb]; ring

private lemma iterated_holder_const_step {a a' β γ C ν : ℝ}
    (hβ : 0 < β) (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hγβ : γ < β) (hC : 1 ≤ C) (hν : ν ∈ Ioo (0 : ℝ) 1)
    (hstep : a' ≤ C * β ^ ν * (a + γ) ^ (1 - ν)) :
    (a' + γ) / β ≤ 2 * C * ((a + γ) / β) ^ (1 - ν) := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν.2
  have hda : a' / β ≤ C * ((a + γ) / β) ^ (1 - ν) := by
    rw [Real.div_rpow (add_nonneg ha hγ) hβ.le, div_le_iff₀ hβ]
    refine hstep.trans_eq ?_; field_simp [(Real.rpow_pos_of_pos hβ _).ne']
    rw [mul_right_comm, ← Real.rpow_add hβ, add_sub_cancel, Real.rpow_one, mul_comm]
  have hdγ : γ / β ≤ C * ((a + γ) / β) ^ (1 - ν) :=
    ((Real.rpow_one _).symm.trans_le <| (Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hγ hβ.le)
      ((div_le_one hβ).mpr hγβ.le) h1ν.le (by linarith [hν.1])).trans
      (by gcongr; linarith)).trans <| le_mul_of_one_le_left
      (Real.rpow_nonneg (div_nonneg (add_nonneg ha hγ) hβ.le) _) hC
  rw [add_div]; linarith

/-- Constant-exponent iterated Hölder propagation in closed form. -/
theorem le_mul_rpow_iterated_holder_const {N : ℕ} {α : Fin (N + 1) → ℝ} {β γ C ν : ℝ}
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hα_nn : ∀ k, 0 ≤ α k) (hα_le : ∀ k, α k ≤ β)
    (hC : 1 ≤ C) (hν : ν ∈ Ioo (0 : ℝ) 1)
    (hstep : ∀ k : Fin N, α k.succ ≤ C * β ^ ν * (α k.castSucc + γ) ^ (1 - ν)) :
    α (Fin.last N) ≤ (2 * C) ^ (∑ j ∈ Finset.range N, (1 - ν) ^ j) *
      β ^ (1 - (1 - ν) ^ N) * (α 0 + γ) ^ ((1 - ν) ^ N) := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν.2; have hα0 : 0 ≤ α 0 := hα_nn 0
  by_cases hγβ : β ≤ γ
  · have hC' : 1 ≤ (2 * C) ^ (∑ j ∈ Finset.range N, (1 - ν) ^ j) :=
      Real.one_le_rpow (by linarith) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg h1ν.le _)
    have h1 : α (Fin.last N) ≤ β ^ (1 - (1 - ν) ^ N) * (α 0 + γ) ^ ((1 - ν) ^ N) :=
      (by rw [← Real.rpow_add hβ, sub_add_cancel, Real.rpow_one]; exact hα_le _ :
        α (Fin.last N) ≤ β ^ (1 - (1 - ν) ^ N) * β ^ ((1 - ν) ^ N)).trans (by gcongr; linarith)
    exact (h1.trans (le_mul_of_one_le_left (by positivity) hC')).trans_eq (by ring)
  · push Not at hγβ
    have hind : ∀ (m : ℕ) (hm : m ≤ N), (α ⟨m, Nat.lt_succ_of_le hm⟩ + γ) / β ≤
        (2 * C) ^ (∑ j ∈ Finset.range m, (1 - ν) ^ j) * ((α 0 + γ) / β) ^ ((1 - ν) ^ m) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hadd := iterated_holder_const_step hβ hγ (hα_nn _) hγβ hC hν (hstep ⟨m, hm⟩)
        have h1 := Real.rpow_le_rpow (div_nonneg (add_nonneg (hα_nn _) hγ) hβ.le)
          (ihm (Nat.le_of_succ_le hm)) h1ν.le
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (div_nonneg (add_nonneg hα0 hγ) hβ.le), ← pow_succ] at h1
        refine (hadd.trans (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq ?_
        rw [← mul_assoc]; nth_rw 1 [← Real.rpow_one (2 * C)]
        rw [← Real.rpow_add (by positivity),
          show 1 + (∑ j ∈ Finset.range m, (1 - ν) ^ j) * (1 - ν) =
            ∑ j ∈ Finset.range (m + 1), (1 - ν) ^ j by
            rw [Finset.sum_range_succ', pow_zero, Finset.sum_mul, add_comm]; rfl]
    have hαN := (div_le_div_of_nonneg_right
      (by linarith : α (Fin.last N) ≤ α (Fin.last N) + γ) hβ.le).trans (hind N le_rfl)
    rw [Real.div_rpow (add_nonneg hα0 hγ) hβ.le, div_le_iff₀ hβ] at hαN
    exact hαN.trans_eq <| by rw [Real.rpow_sub hβ, Real.rpow_one]; ring

end IteratedHolder

/-! ### Spectral wave series definitions and norm bounds -/

section WaveSeriesDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Convergent hyperbolic sine wave packet `F_t = ∑_{m=0}^∞ (t^{2m+1}/(2m+1)!) B^m σ`. -/
noncomputable def spectralSinhWave (B : H →L[ℂ] H) (t : ℝ) (σ : H) : H :=
  ∑' m : ℕ, ((t : ℂ) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℂ)) • (B ^ m) σ

/-- Convergent hyperbolic cosine wave packet `G_t = ∑_{m=0}^∞ (t^{2m}/(2m)!) B^m σ`. -/
noncomputable def spectralCoshWave (B : H →L[ℂ] H) (t : ℝ) (σ : H) : H :=
  ∑' m : ℕ, ((t : ℂ) ^ (2 * m) / (Nat.factorial (2 * m) : ℂ)) • (B ^ m) σ

/-- Unfolding equation for `TauCeti.PDE.spectralSinhWave`. -/
theorem spectralSinhWave_def (B : H →L[ℂ] H) (t : ℝ) (σ : H) : spectralSinhWave B t σ =
    ∑' m : ℕ, ((t : ℂ) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℂ)) • (B ^ m) σ := by rfl

/-- Unfolding equation for `TauCeti.PDE.spectralCoshWave`. -/
theorem spectralCoshWave_def (B : H →L[ℂ] H) (t : ℝ) (σ : H) : spectralCoshWave B t σ =
    ∑' m : ℕ, ((t : ℂ) ^ (2 * m) / (Nat.factorial (2 * m) : ℂ)) • (B ^ m) σ := by rfl

@[simp, grind =] theorem spectralSinhWave_zero (B : H →L[ℂ] H) (σ : H) :
    spectralSinhWave B 0 σ = 0 := by simp [spectralSinhWave_def]

@[simp, grind =] theorem spectralCoshWave_zero (B : H →L[ℂ] H) (σ : H) :
    spectralCoshWave B 0 σ = σ := by
  rw [spectralCoshWave_def, tsum_eq_single 0]
  · simp
  · intro m hm; simp [Complex.ofReal_zero, zero_pow (show 2 * m ≠ 0 by omega)]

@[simp, grind =] theorem spectralSinhWave_apply_zero (B : H →L[ℂ] H) (t : ℝ) :
    spectralSinhWave B t 0 = 0 := by simp [spectralSinhWave_def]

@[simp, grind =] theorem spectralCoshWave_apply_zero (B : H →L[ℂ] H) (t : ℝ) :
    spectralCoshWave B t 0 = 0 := by simp [spectralCoshWave_def]

private lemma real_div_natCast_smul_eq (r : ℝ) (k : ℕ) (v : H) :
    ((r : ℂ) ^ k / (Nat.factorial k : ℂ)) • v = (r ^ k / (Nat.factorial k : ℝ)) • v := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.coe_smul]

private lemma norm_pow_apply_le (B : H →L[ℂ] H) {M : ℝ} (hBM : ‖B‖ ≤ M) (σ : H) (m : ℕ) :
    ‖(B ^ m) σ‖ ≤ M ^ m * ‖σ‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    exact (B.le_opNorm _).trans <|
      (mul_le_mul hBM ih (norm_nonneg _) (le_trans (norm_nonneg B) hBM)).trans_eq (by ring)

private lemma norm_wave_term_le (B : H →L[ℂ] H) {M : ℝ} (hBM : ‖B‖ ≤ M)
    (t : ℝ) (σ : H) (k m : ℕ) : ‖((t : ℂ) ^ k / (Nat.factorial k : ℂ)) • (B ^ m) σ‖ ≤
      (|t| ^ k / (Nat.factorial k : ℝ)) * M ^ m * ‖σ‖ := by
  rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (norm_pow_apply_le B hBM σ m) (by positivity)).trans_eq (by ring)

private lemma odd_term_le_mul_even (R M C : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hC : 0 ≤ C) (m : ℕ) :
    (R ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) * M ^ m * C ≤
      R * ((R ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * M ^ m * C) := by
  have hdiv := one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m)))
    (show (Nat.factorial (2 * m) : ℝ) ≤ (Nat.factorial (2 * m + 1) : ℝ) by
      exact_mod_cast Nat.factorial_le (Nat.le_succ _))
  calc (R ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) * M ^ m * C
      = R * (R ^ (2 * m) * (1 / (Nat.factorial (2 * m + 1) : ℝ)) * M ^ m * C) := by
          rw [pow_succ]; ring
    _ ≤ R * (R ^ (2 * m) * (1 / (Nat.factorial (2 * m) : ℝ)) * M ^ m * C) := by gcongr
    _ = _ := by ring

private lemma summable_even_bound (R M C : ℝ) (hM : 0 ≤ M) :
    Summable fun m : ℕ ↦ (R ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * M ^ m * C :=
  ((Real.hasSum_cosh (R * Real.sqrt M)).summable.mul_right C).congr fun m ↦ by
    rw [mul_pow, pow_mul, pow_mul, Real.sq_sqrt hM]; ring

private lemma summable_odd_bound (R M C : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    Summable fun m : ℕ ↦ (R ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) * M ^ m * C :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (odd_term_le_mul_even R M C hR hM hC)
    ((summable_even_bound R M C hM).mul_left R)

private lemma hasDerivAt_pow_div_factorial_smul (k : ℕ) (s : ℝ) (v : H) :
    HasDerivAt (fun z : ℝ ↦ ((z : ℂ) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ)) • v)
      (((s : ℂ) ^ k / (Nat.factorial k : ℂ)) • v) s := by
  simp_rw [real_div_natCast_smul_eq]
  refine (((hasDerivAt_pow (k + 1) s).div_const
    (Nat.factorial (k + 1) : ℝ)).congr_deriv ?_).smul_const v
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma hasDerivAt_re_inner_complex {f g : ℝ → H} {f' g' : H} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ RCLike.re ⟪f s, g s⟫_ℂ)
      (RCLike.re ⟪f', g t⟫_ℂ + RCLike.re ⟪f t, g'⟫_ℂ) t := by
  have hprod := (hf.inner ℂ hg).congr_deriv (add_comm _ _)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hprod ⊢
  refine (Complex.continuous_re.continuousAt.tendsto.comp hprod).congr fun h ↦ ?_
  simp only [Function.comp_apply, RCLike.re_to_complex, smul_eq_mul, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.sub_re]

private lemma re_inner_apply_nonneg_of_nonneg {B : H →L[ℂ] H} (hB : 0 ≤ B) (v : H) :
    0 ≤ RCLike.re ⟪v, B v⟫_ℂ := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hB
  have hsym : ⟪B v, v⟫_ℂ = ⟪v, B v⟫_ℂ := hpos.isSymmetric v v
  rw [← hsym]; exact hpos.2 v

/-- Upper norm bound `‖spectralCoshWave B t σ‖ ≤ Real.cosh (t * Real.sqrt M) * ‖σ‖`. -/
theorem norm_spectralCoshWave_le {B : H →L[ℂ] H} {M t : ℝ}
    (hM : 0 ≤ M) (hBM : ‖B‖ ≤ M) (ht : 0 ≤ t) (σ : H) :
    ‖spectralCoshWave B t σ‖ ≤ Real.cosh (t * Real.sqrt M) * ‖σ‖ := by
  have hsr := summable_even_bound t M ‖σ‖ hM
  have hbd (m : ℕ) : ‖((t : ℂ) ^ (2 * m) / (Nat.factorial (2 * m) : ℂ)) • (B ^ m) σ‖ ≤
      (t ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * M ^ m * ‖σ‖ := by
    simpa [abs_of_nonneg ht] using norm_wave_term_le B hBM t σ (2 * m) m
  have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsr
  exact ((norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hbd hsr)).trans_eq <| by
    rw [Real.cosh_eq_tsum, ← tsum_mul_right]
    exact tsum_congr fun m ↦ by rw [mul_pow, pow_mul, pow_mul, Real.sq_sqrt hM]; ring

/-- Upper norm bound `‖spectralSinhWave B t σ‖ ≤ t * Real.cosh (t * Real.sqrt M) * ‖σ‖`. -/
theorem norm_spectralSinhWave_le {B : H →L[ℂ] H} {M t : ℝ}
    (hM : 0 ≤ M) (hBM : ‖B‖ ≤ M) (ht : 0 ≤ t) (σ : H) :
    ‖spectralSinhWave B t σ‖ ≤ t * Real.cosh (t * Real.sqrt M) * ‖σ‖ := by
  have hsr := (summable_even_bound t M ‖σ‖ hM).mul_left t
  have hbd (m : ℕ) : ‖((t : ℂ) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℂ)) • (B ^ m) σ‖ ≤
      t * ((t ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * M ^ m * ‖σ‖) := by
    have h1 := norm_wave_term_le B hBM t σ (2 * m + 1) m; rw [abs_of_nonneg ht] at h1
    exact h1.trans (odd_term_le_mul_even t M ‖σ‖ ht hM (norm_nonneg σ) m)
  have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsr
  exact ((norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hbd hsr)).trans_eq <| by
    rw [tsum_mul_left, Real.cosh_eq_tsum, mul_assoc, ← tsum_mul_right]
    congr 1; exact tsum_congr fun m ↦ by rw [mul_pow, pow_mul, pow_mul, Real.sq_sqrt hM]; ring

/-- Quadratic-form upper bound `RCLike.re ⟪F_t, B F_t⟫_ℂ ≤ M * ‖F_t‖ ^ 2`. -/
theorem re_inner_spectralSinhWave_le {B : H →L[ℂ] H} {M : ℝ} (hBM : ‖B‖ ≤ M) (t : ℝ) (σ : H) :
    RCLike.re ⟪spectralSinhWave B t σ, B (spectralSinhWave B t σ)⟫_ℂ ≤
      M * ‖spectralSinhWave B t σ‖ ^ 2 := by
  set v : H := spectralSinhWave B t σ
  have h1 := (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hBM (norm_nonneg v))
  exact ((RCLike.re_le_norm _).trans (norm_inner_le_norm v _)).trans <|
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg v)).trans_eq (by ring)

end WaveSeriesDef

/-! ### Spectral subspaces, truncated shifted operators, and wave-packet analysis -/

section SpectralWavePackets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The low-energy spectral subspace `V_λ = ran E((-∞, λ])` of a self-adjoint operator `P`. -/
noncomputable def spectralSubspace (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (lam : ℝ) :
    Submodule ℂ H :=
  LinearMap.range (((P.realSpectralPVM hP).proj (Iic lam) measurableSet_Iic) : H →ₗ[ℂ] H)

/-- Unfolding equation for `TauCeti.PDE.spectralSubspace`. -/
theorem spectralSubspace_def (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (lam : ℝ) :
    spectralSubspace P hP lam =
      LinearMap.range (((P.realSpectralPVM hP).proj (Iic lam) measurableSet_Iic) : H →ₗ[ℂ] H) := by
  rfl

@[simp, grind =] theorem mem_spectralSubspace_iff {P : H →ₗ.[ℂ] H} {hP : IsSelfAdjoint P}
    {lam : ℝ} {σ : H} : σ ∈ spectralSubspace P hP lam ↔
      (P.realSpectralPVM hP).proj (Iic lam) measurableSet_Iic σ = σ :=
  ⟨fun ⟨x, hx⟩ ↦ hx ▸ (P.realSpectralPVM hP).proj_apply_proj (Iic lam) measurableSet_Iic x,
   fun h ↦ ⟨σ, h⟩⟩

/-- Monotonicity of `spectralSubspace P hP lam` in the cutoff `lam`. -/
theorem spectralSubspace_mono {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {lam₁ lam₂ : ℝ}
    (h : lam₁ ≤ lam₂) : spectralSubspace P hP lam₁ ≤ spectralSubspace P hP lam₂ :=
  (P.realSpectralPVM hP).range_proj_mono (Iic_subset_Iic.mpr h)
    measurableSet_Iic measurableSet_Iic

private lemma realSpectralPVM_diag_proj {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P)
    {B : Set ℝ} (hB : MeasurableSet B) (x : H) :
    (P.realSpectralPVM hP).diag ((P.realSpectralPVM hP).proj B hB x) =
      ((P.realSpectralPVM hP).diag x).restrict B :=
  Measure.ext fun C hC ↦ by
    set E := P.realSpectralPVM hP
    rw [← E.enorm_sq_proj_apply C hC, ← mul_apply_eq_comp, E.proj_inter C B hC hB,
      E.enorm_sq_proj_apply, Measure.restrict_apply hC]

private noncomputable def idIccSymbol (a b : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun t : ℝ ↦ if t ∈ Icc a b then (t : ℂ) else 0)
    (Complex.continuous_ofReal.measurable.ite measurableSet_Icc measurable_const)
    ⟨max |a| |b|, le_trans (abs_nonneg a) (le_max_left _ _), fun t ↦ by
      split_ifs with ht
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
          by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
      · simp⟩

private lemma mem_domain_of_proj_Icc_eq_self {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {a b : ℝ}
    {σ : H} (hσ : (P.realSpectralPVM hP).proj (Icc a b) measurableSet_Icc σ = σ) :
    σ ∈ P.domain := by
  rw [P.mem_domain_iff_integrable_sq_realSpectralPVM hP, ← hσ,
    realSpectralPVM_diag_proj hP measurableSet_Icc σ]
  exact (continuous_pow 2).integrableOn_Icc

private lemma apply_eq_integral_idIccSymbol {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {a b : ℝ}
    {σ : H} (hσ : (P.realSpectralPVM hP).proj (Icc a b) measurableSet_Icc σ = σ) :
    P ⟨σ, mem_domain_of_proj_Icc_eq_self hP hσ⟩ =
      (P.realSpectralPVM hP).integral (idIccSymbol a b) σ := by
  set E := P.realSpectralPVM hP; apply ext_inner_left ℂ; intro ψ
  rw [P.inner_apply_eq_integral_realSpectralPVM hP ⟨σ, mem_domain_of_proj_Icc_eq_self hP hσ⟩ ψ]
  have hpol : E.polarizedComplexMeasure ψ σ = (E.polarizedComplexMeasure ψ σ).withDensity
      ⇑(BoundedBorelFunction.indicator (Icc a b) measurableSet_Icc 1)
      (ContinuousLinearMap.mul ℝ ℂ) := by
    conv_lhs => rw [← hσ, ← E.integral_indicator measurableSet_Icc]
    exact E.polarizedComplexMeasure_integral_right _ ψ σ
  rw [hpol, VectorMeasure.integral_withDensity_mul
    ((BoundedBorelFunction.indicator (Icc a b) measurableSet_Icc 1).integrable _),
    show (fun t : ℝ ↦ (t : ℂ) * BoundedBorelFunction.indicator (Icc a b) measurableSet_Icc 1 t) =
      ⇑(idIccSymbol a b) from funext fun t ↦ by
        dsimp [idIccSymbol]; rw [BoundedBorelFunction.ofFunction_apply]
        by_cases ht : t ∈ Icc a b <;> simp [ht],
    E.integral_polarizedComplexMeasure_eq_inner_integral]

/-- Spectral projection on `(-∞, -c')` vanishes whenever `RCLike.re ⟪ψ, P ψ⟫_ℂ ≥ -c' * ‖ψ‖ ^ 2`. -/
theorem realSpectralPVM_proj_Iio_eq_zero_of_lower_bound {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P)
    {c' : ℝ} (hlower : ∀ ψ : P.domain, -c' * ‖(ψ : H)‖ ^ 2 ≤ RCLike.re ⟪(ψ : H), P ψ⟫_ℂ) :
    (P.realSpectralPVM hP).proj (Iio (-c')) measurableSet_Iio = 0 := by
  set E := P.realSpectralPVM hP
  let s : ℕ → Set ℝ := fun n ↦ Icc (-c' - (n + 1 : ℝ)) (-c' - 1 / (n + 1 : ℝ))
  have hs : ∀ n, MeasurableSet (s n) := fun _ ↦ measurableSet_Icc
  have hunion : (⋃ n : ℕ, s n) = Iio (-c') := by
    ext r; simp only [mem_iUnion, mem_Icc, mem_Iio, s]; constructor
    · rintro ⟨n, -, hr⟩; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · intro hr; obtain ⟨n₁, hn₁⟩ := exists_nat_ge (-c' - r)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((-c' - r)⁻¹)
      have h1 : (n₁ : ℝ) ≤ max n₁ n₂ := Nat.cast_le.mpr (le_max_left _ _)
      have h2 : (n₂ : ℝ) ≤ max n₁ n₂ := Nat.cast_le.mpr (le_max_right _ _)
      have hinv : 1 / ((max n₁ n₂ : ℕ) + 1 : ℝ) < -c' - r := by
        rw [one_div]; exact (inv_lt_comm₀ (sub_pos.mpr hr) (by positivity)).mp (by linarith)
      exact ⟨max n₁ n₂, by linarith, by linarith⟩
  rw [E.proj_congr hunion.symm measurableSet_Iio (MeasurableSet.iUnion hs)]
  refine E.proj_iUnion_eq_zero s hs fun n ↦ ?_; ext x; set y : H := E.proj (s n) (hs n) x
  have hdom : y ∈ P.domain := mem_domain_of_proj_Icc_eq_self hP (E.proj_apply_proj (s n) (hs n) x)
  have hlb := hlower ⟨y, hdom⟩
  rw [P.inner_self_apply_eq_integral_realSpectralPVM hP ⟨y, hdom⟩, RCLike.re_to_complex,
    integral_complex_ofReal, Complex.ofReal_re, realSpectralPVM_diag_proj hP (hs n) x] at hlb
  have hub : ∫ t : ℝ, t ∂((E.diag x).restrict (s n)) ≤
      ∫ _ : ℝ, (-c' - 1 / (n + 1 : ℝ)) ∂((E.diag x).restrict (s n)) :=
    integral_mono_ae (continuous_id.integrableOn_Icc (μ := E.diag x)) (integrable_const _)
      ((ae_restrict_mem (hs n)).mono fun _ ht ↦ ht.2)
  rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
    ← E.norm_sq_proj_apply (s n) (hs n) x] at hub
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖y‖, hlb, hub]))

/-- Below the lower spectral threshold `-c'`, `spectralSubspace P hP lam = ⊥`. -/
theorem spectralSubspace_eq_bot_of_lt {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {c' lam : ℝ}
    (hlower : ∀ ψ : P.domain, -c' * ‖(ψ : H)‖ ^ 2 ≤ RCLike.re ⟪(ψ : H), P ψ⟫_ℂ)
    (hlam : lam < -c') : spectralSubspace P hP lam = ⊥ := by
  have hzero := (P.realSpectralPVM hP).proj_eq_zero_of_subset (fun _ ht ↦ lt_of_le_of_lt ht hlam)
    measurableSet_Iic measurableSet_Iio (realSpectralPVM_proj_Iio_eq_zero_of_lower_bound hP hlower)
  rw [eq_bot_iff]; intro σ hσ
  rw [mem_spectralSubspace_iff, hzero, zero_apply] at hσ; simpa [Submodule.mem_bot] using hσ.symm

private lemma proj_Iic_eq_proj_Icc_of_lower_bound {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {c' : ℝ}
    (hlower : ∀ ψ : P.domain, -c' * ‖(ψ : H)‖ ^ 2 ≤ RCLike.re ⟪(ψ : H), P ψ⟫_ℂ) (lam : ℝ) :
    (P.realSpectralPVM hP).proj (Iic lam) measurableSet_Iic =
      (P.realSpectralPVM hP).proj (Icc (-c') lam) measurableSet_Icc := by
  set E := P.realSpectralPVM hP
  have hIio0 := realSpectralPVM_proj_Iio_eq_zero_of_lower_bound hP hlower
  by_cases hle : -c' ≤ lam
  · have hunion : Iic lam = Iio (-c') ∪ Icc (-c') lam := by
      ext t; simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
      exact ⟨fun ht ↦ (lt_or_ge t (-c')).imp id fun h1 ↦ ⟨h1, ht⟩,
        fun h ↦ h.elim (fun h1 ↦ h1.le.trans hle) And.right⟩
    rw [E.proj_congr hunion measurableSet_Iic (measurableSet_Iio.union measurableSet_Icc),
      E.proj_union measurableSet_Iio measurableSet_Icc
        (Set.disjoint_left.mpr fun _ ht1 ht2 ↦ not_lt_of_ge ht2.1 ht1), hIio0, zero_add]
  · push Not at hle
    rw [E.proj_eq_zero_of_subset (fun _ ht ↦ lt_of_le_of_lt ht hle) measurableSet_Iic
        measurableSet_Iio hIio0,
      E.proj_congr (Icc_eq_empty (not_le.mpr hle)) measurableSet_Icc MeasurableSet.empty,
      E.proj_empty]

/-- Every vector in `spectralSubspace P hP lam` lies in `P.domain` when `P` is bounded below. -/
theorem mem_domain_of_mem_spectralSubspace {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {c' lam : ℝ}
    (hlower : ∀ ψ : P.domain, -c' * ‖(ψ : H)‖ ^ 2 ≤ RCLike.re ⟪(ψ : H), P ψ⟫_ℂ)
    {σ : H} (hσ : σ ∈ spectralSubspace P hP lam) : σ ∈ P.domain := by
  rw [mem_spectralSubspace_iff, proj_Iic_eq_proj_Icc_of_lower_bound hP hlower lam] at hσ
  exact mem_domain_of_proj_Icc_eq_self hP hσ

/-- The bounded Borel symbol `λ ↦ (λ + c') * 1_{[-c', lam]}(λ)` on `ℝ`. -/
noncomputable def truncatedShiftedSymbol (c' lam : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun t : ℝ ↦ if t ∈ Icc (-c') lam then ((t + c' : ℝ) : ℂ) else 0)
    ((Complex.continuous_ofReal.measurable.comp (measurable_id.add measurable_const)).ite
      measurableSet_Icc measurable_const)
    ⟨max (lam + c') 0, le_max_right _ _, fun t ↦ by
      split_ifs with ht
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]
        exact (by linarith [ht.2] : t + c' ≤ lam + c').trans (le_max_left _ _)
      · simp⟩

/-- Unfolding equation for `TauCeti.PDE.truncatedShiftedSymbol`. -/
theorem truncatedShiftedSymbol_def (c' lam : ℝ) : ⇑(truncatedShiftedSymbol c' lam) =
    fun t : ℝ ↦ if t ∈ Icc (-c') lam then ((t + c' : ℝ) : ℂ) else 0 :=
  funext fun _ ↦ BoundedBorelFunction.ofFunction_apply ..

@[simp, grind =] theorem truncatedShiftedSymbol_apply (c' lam t : ℝ) :
    truncatedShiftedSymbol c' lam t = if t ∈ Icc (-c') lam then ((t + c' : ℝ) : ℂ) else 0 :=
  BoundedBorelFunction.ofFunction_apply ..

/-- Bounded positive self-adjoint operator representing `P + c'` on `spectralSubspace P hP lam`. -/
noncomputable def truncatedShiftedOp (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (c' lam : ℝ) :
    H →L[ℂ] H := (P.realSpectralPVM hP).integral (truncatedShiftedSymbol c' lam)

/-- Unfolding equation for `TauCeti.PDE.truncatedShiftedOp`. -/
theorem truncatedShiftedOp_def (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (c' lam : ℝ) :
    truncatedShiftedOp P hP c' lam =
      (P.realSpectralPVM hP).integral (truncatedShiftedSymbol c' lam) := by rfl

/-- `truncatedShiftedOp P hP c' lam` is self-adjoint. -/
theorem isSelfAdjoint_truncatedShiftedOp (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (c' lam : ℝ) :
    IsSelfAdjoint (truncatedShiftedOp P hP c' lam) := by
  rw [truncatedShiftedOp_def]
  change star ((P.realSpectralPVM hP).integral (truncatedShiftedSymbol c' lam)) = _
  rw [← map_star]; congr 1; ext t
  simp only [BoundedBorelFunction.star_apply, truncatedShiftedSymbol_apply]; split_ifs <;> simp

/-- `truncatedShiftedOp P hP c' lam` is a positive bounded operator (`0 ≤ B`). -/
theorem truncatedShiftedOp_nonneg (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (c' lam : ℝ) :
    0 ≤ truncatedShiftedOp P hP c' lam := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨(isSelfAdjoint_truncatedShiftedOp P hP c' lam).isSymmetric, fun x ↦ ?_⟩
  have hsym : ⟪truncatedShiftedOp P hP c' lam x, x⟫_ℂ = ⟪x, truncatedShiftedOp P hP c' lam x⟫_ℂ :=
    (isSelfAdjoint_truncatedShiftedOp P hP c' lam).isSymmetric x x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hsym, truncatedShiftedOp_def,
    ← (P.realSpectralPVM hP).integral_diag_eq_inner_integral, RCLike.re_to_complex,
    show (fun t : ℝ ↦ truncatedShiftedSymbol c' lam t) =
      fun t : ℝ ↦ ((if t ∈ Icc (-c') lam then t + c' else 0 : ℝ) : ℂ) from
      funext fun t ↦ by rw [truncatedShiftedSymbol_apply]; split_ifs <;> simp,
    integral_complex_ofReal, Complex.ofReal_re]
  refine integral_nonneg fun t ↦ ?_; change (0 : ℝ) ≤ if t ∈ Icc (-c') lam then t + c' else 0
  split_ifs with ht
  · linarith [ht.1]
  · exact le_rfl

/-- Operator-norm bound `‖truncatedShiftedOp P hP c' lam‖ ≤ max (lam + c') 0`. -/
theorem norm_truncatedShiftedOp_le (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (c' lam : ℝ) :
    ‖truncatedShiftedOp P hP c' lam‖ ≤ max (lam + c') 0 := by
  rw [truncatedShiftedOp_def]
  refine (P.realSpectralPVM hP).norm_integral_le (le_max_right _ _) fun t ↦ ?_
  rw [truncatedShiftedSymbol_apply]; split_ifs with ht
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]
    exact (by linarith [ht.2] : t + c' ≤ lam + c').trans (le_max_left _ _)
  · simp

/-- `truncatedShiftedOp P hP c' lam` maps every vector into `spectralSubspace P hP lam`. -/
theorem truncatedShiftedOp_mem_spectralSubspace (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P)
    (c' lam : ℝ) (x : H) : truncatedShiftedOp P hP c' lam x ∈ spectralSubspace P hP lam := by
  rw [mem_spectralSubspace_iff, truncatedShiftedOp_def,
    ← (P.realSpectralPVM hP).integral_indicator measurableSet_Iic, ← mul_apply_eq_comp, ← map_mul]
  congr 2; ext t
  simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.indicator_apply,
    truncatedShiftedSymbol_apply]
  by_cases ht : t ∈ Icc (-c') lam
  · simp [ht, ht.2]
  · simp [ht]

/-- On `spectralSubspace P hP lam`, `P σ + c' • σ = truncatedShiftedOp P hP c' lam σ`. -/
theorem apply_add_smul_eq_truncatedShiftedOp {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {c' lam : ℝ}
    (hlower : ∀ ψ : P.domain, -c' * ‖(ψ : H)‖ ^ 2 ≤ RCLike.re ⟪(ψ : H), P ψ⟫_ℂ)
    {σ : H} (hσ : σ ∈ spectralSubspace P hP lam) :
    P ⟨σ, mem_domain_of_mem_spectralSubspace hP hlower hσ⟩ + (c' : ℂ) • σ =
      truncatedShiftedOp P hP c' lam σ := by
  set E := P.realSpectralPVM hP
  have hfix : E.proj (Icc (-c') lam) measurableSet_Icc σ = σ := by
    rw [← proj_Iic_eq_proj_Icc_of_lower_bound hP hlower lam]; exact mem_spectralSubspace_iff.mp hσ
  have hsym : idIccSymbol (-c') lam +
      (c' : ℂ) • BoundedBorelFunction.indicator (Icc (-c') lam) measurableSet_Icc 1 =
      truncatedShiftedSymbol c' lam := by
    ext t; simp only [BoundedBorelFunction.add_apply, BoundedBorelFunction.smul_apply,
      BoundedBorelFunction.indicator_apply, truncatedShiftedSymbol_apply, idIccSymbol,
      BoundedBorelFunction.ofFunction_apply]
    by_cases ht : t ∈ Icc (-c') lam <;> simp [ht]
  rw [apply_eq_integral_idIccSymbol hP hfix, truncatedShiftedOp_def, ← hsym, _root_.map_add,
    _root_.map_smul, E.integral_indicator, _root_.add_apply, _root_.smul_apply, hfix]

private lemma summable_spectralSinhWave_term (B : H →L[ℂ] H) (t : ℝ) (σ : H) :
    Summable fun m : ℕ ↦ ((t : ℂ) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℂ)) • (B ^ m) σ :=
  Summable.of_norm_bounded
    (summable_odd_bound |t| ‖B‖ ‖σ‖ (abs_nonneg t) (norm_nonneg B) (norm_nonneg σ))
    (fun m ↦ norm_wave_term_le B le_rfl t σ (2 * m + 1) m)

private lemma summable_spectralCoshWave_term (B : H →L[ℂ] H) (t : ℝ) (σ : H) :
    Summable fun m : ℕ ↦ ((t : ℂ) ^ (2 * m) / (Nat.factorial (2 * m) : ℂ)) • (B ^ m) σ :=
  Summable.of_norm_bounded (summable_even_bound |t| ‖B‖ ‖σ‖ (norm_nonneg B))
    (fun m ↦ norm_wave_term_le B le_rfl t σ (2 * m) m)

/-- Time derivative of `spectralSinhWave B · σ` is `spectralCoshWave B · σ`. -/
theorem hasDerivAt_spectralSinhWave (B : H →L[ℂ] H) (t : ℝ) (σ : H) :
    HasDerivAt (fun s ↦ spectralSinhWave B s σ) (spectralCoshWave B t σ) t := by
  let R : ℝ := |t| + 1; have hR : 0 < R := by dsimp [R]; positivity
  exact hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
    (u := fun m : ℕ ↦ (R ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * ‖B‖ ^ m * ‖σ‖)
    (g := fun m (s : ℝ) ↦ ((s : ℂ) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℂ)) • (B ^ m) σ)
    (g' := fun m (s : ℝ) ↦ ((s : ℂ) ^ (2 * m) / (Nat.factorial (2 * m) : ℂ)) • (B ^ m) σ)
    (summable_even_bound R ‖B‖ ‖σ‖ (norm_nonneg B))
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun m s _ ↦ hasDerivAt_pow_div_factorial_smul (2 * m) s ((B ^ m) σ))
    (fun m s hs ↦ (norm_wave_term_le B le_rfl s σ (2 * m) m).trans <| by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs; have := hs.le; gcongr)
    (Metric.mem_ball_self hR) (summable_spectralSinhWave_term B 0 σ)
    (by simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, R]; linarith)

/-- Time derivative of `spectralCoshWave B · σ` is `B (spectralSinhWave B · σ)`. -/
theorem hasDerivAt_spectralCoshWave (B : H →L[ℂ] H) (t : ℝ) (σ : H) :
    HasDerivAt (fun s ↦ spectralCoshWave B s σ) (B (spectralSinhWave B t σ)) t := by
  let R : ℝ := |t| + 1; have hR : 0 < R := by dsimp [R]; positivity
  let g' : ℕ → ℝ → H := fun m s ↦ match m with
    | 0 => 0 | k + 1 => ((s : ℂ) ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℂ)) • (B ^ (k + 1)) σ
  let u : ℕ → ℝ := fun m ↦ match m with
    | 0 => 0 | k + 1 => (R ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) * ‖B‖ ^ (k + 1) * ‖σ‖
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_odd_bound R ‖B‖ ‖σ‖ hR.le (norm_nonneg B) (norm_nonneg σ)).mul_right
      ‖B‖).congr fun k ↦ by dsimp only [u]; rw [pow_succ]; ring
  have hg'_bd (m : ℕ) (s : ℝ) (hs : |s| ≤ R) : ‖g' m s‖ ≤ u m := by
    cases m with
    | zero => simp [g', u]
    | succ k =>
      exact (norm_wave_term_le B le_rfl s σ (2 * k + 1) (k + 1)).trans (by dsimp only [u]; gcongr)
  refine (hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (u := u)
    (g := fun m (s : ℝ) ↦ ((s : ℂ) ^ (2 * m) / (Nat.factorial (2 * m) : ℂ)) • (B ^ m) σ)
    (g' := g') hu Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun m s _ ↦ by
      cases m with
      | zero => simpa [g'] using hasDerivAt_const s σ
      | succ k =>
        simpa [g', show 2 * (k + 1) = (2 * k + 1) + 1 by omega] using
          hasDerivAt_pow_div_factorial_smul (2 * k + 1) s ((B ^ (k + 1)) σ))
    (fun m s hs ↦ hg'_bd m s
      (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs; exact hs.le))
    (Metric.mem_ball_self hR) (summable_spectralCoshWave_term B 0 σ)
    (by simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, R]; linarith)).congr_deriv ?_
  have hsg' := Summable.of_norm_bounded hu fun m ↦ hg'_bd m t (by dsimp only [R]; linarith)
  rw [hsg'.tsum_eq_zero_add]; simp only [g', zero_add, spectralSinhWave_def]
  rw [B.map_tsum (summable_spectralSinhWave_term B t σ)]
  exact tsum_congr fun k ↦ by rw [ContinuousLinearMap.map_smul, ← mul_apply_eq_comp, ← pow_succ']

private lemma tsum_wave_mem_spectralSubspace {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P)
    (c' lam : ℝ) {σ : H} (hσ : σ ∈ spectralSubspace P hP lam) {c : ℕ → ℂ}
    (hsumm : Summable fun m : ℕ ↦ c m • (truncatedShiftedOp P hP c' lam ^ m) σ) :
    (∑' m : ℕ, c m • (truncatedShiftedOp P hP c' lam ^ m) σ) ∈ spectralSubspace P hP lam := by
  set E := (P.realSpectralPVM hP).proj (Iic lam) measurableSet_Iic
  rw [mem_spectralSubspace_iff, E.map_tsum hsumm]
  refine tsum_congr fun m ↦ ?_; rw [ContinuousLinearMap.map_smul]; congr 1
  cases m with
  | zero => rw [pow_zero, one_apply_eq_self]; exact mem_spectralSubspace_iff.mp hσ
  | succ k =>
    rw [pow_succ', mul_apply_eq_comp]
    exact mem_spectralSubspace_iff.mp (truncatedShiftedOp_mem_spectralSubspace P hP c' lam _)

/-- `spectralSinhWave` preserves `spectralSubspace P hP lam`. -/
theorem spectralSinhWave_mem_spectralSubspace {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P)
    (c' lam t : ℝ) {σ : H} (hσ : σ ∈ spectralSubspace P hP lam) :
    spectralSinhWave (truncatedShiftedOp P hP c' lam) t σ ∈ spectralSubspace P hP lam :=
  tsum_wave_mem_spectralSubspace hP c' lam hσ (summable_spectralSinhWave_term _ t σ)

/-- `spectralCoshWave` preserves `spectralSubspace P hP lam`. -/
theorem spectralCoshWave_mem_spectralSubspace {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P)
    (c' lam t : ℝ) {σ : H} (hσ : σ ∈ spectralSubspace P hP lam) :
    spectralCoshWave (truncatedShiftedOp P hP c' lam) t σ ∈ spectralSubspace P hP lam :=
  tsum_wave_mem_spectralSubspace hP c' lam hσ (summable_spectralCoshWave_term _ t σ)

/-- For `σ ∈ spectralSubspace P hP lam`, `spectralSinhWave` stays in `P.domain`. -/
theorem spectralSinhWave_mem_domain {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {c' lam : ℝ}
    (hlower : ∀ ψ : P.domain, -c' * ‖(ψ : H)‖ ^ 2 ≤ RCLike.re ⟪(ψ : H), P ψ⟫_ℂ)
    (t : ℝ) {σ : H} (hσ : σ ∈ spectralSubspace P hP lam) :
    spectralSinhWave (truncatedShiftedOp P hP c' lam) t σ ∈ P.domain :=
  mem_domain_of_mem_spectralSubspace hP hlower
    (spectralSinhWave_mem_spectralSubspace hP c' lam t hσ)

/-- Elliptic wave equation `P F_t + c' • F_t = B F_t = ∂_t^2 F_t` for `σ ∈ V_lam`. -/
theorem apply_spectralSinhWave_add_smul {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {c' lam : ℝ}
    (hlower : ∀ ψ : P.domain, -c' * ‖(ψ : H)‖ ^ 2 ≤ RCLike.re ⟪(ψ : H), P ψ⟫_ℂ)
    (t : ℝ) {σ : H} (hσ : σ ∈ spectralSubspace P hP lam) :
    P ⟨spectralSinhWave (truncatedShiftedOp P hP c' lam) t σ,
        spectralSinhWave_mem_domain hP hlower t hσ⟩ +
      (c' : ℂ) • spectralSinhWave (truncatedShiftedOp P hP c' lam) t σ =
      truncatedShiftedOp P hP c' lam (spectralSinhWave (truncatedShiftedOp P hP c' lam) t σ) :=
  apply_add_smul_eq_truncatedShiftedOp hP hlower
    (spectralSinhWave_mem_spectralSubspace hP c' lam t hσ)

/-- Lower norm bound `‖σ‖ ≤ ‖spectralCoshWave B t σ‖` for `0 ≤ B` and `0 ≤ t`. -/
theorem norm_le_norm_spectralCoshWave {B : H →L[ℂ] H} (hB : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t) (σ : H) :
    ‖σ‖ ≤ ‖spectralCoshWave B t σ‖ := by
  let C : ℝ → H := fun s ↦ spectralCoshWave B s σ; let S : ℝ → H := fun s ↦ spectralSinhWave B s σ
  let ψ : ℝ → ℝ := fun s ↦ RCLike.re ⟪C s, B (S s)⟫_ℂ
  have hψd (s : ℝ) : HasDerivAt ψ (‖B (S s)‖ ^ 2 + RCLike.re ⟪C s, B (C s)⟫_ℂ) s := by
    have hBS : HasDerivAt (fun r ↦ B (S r)) (B (C s)) s :=
      (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_spectralSinhWave B s σ)
    have h := hasDerivAt_re_inner_complex (hasDerivAt_spectralCoshWave B s σ) hBS
    rwa [← norm_sq_eq_re_inner (𝕜 := ℂ)] at h
  have hψ_nn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ ψ s := by
    have hm := monotone_of_deriv_nonneg (fun r ↦ (hψd r).differentiableAt) fun r ↦ by
      rw [(hψd r).deriv]; exact add_nonneg (sq_nonneg _) (re_inner_apply_nonneg_of_nonneg hB (C r))
    simpa [ψ, S] using hm hs
  have hφd (s : ℝ) : HasDerivAt (fun r ↦ ‖C r‖ ^ 2) (2 * ψ s) s := by
    have h := hasDerivAt_re_inner_complex (hasDerivAt_spectralCoshWave B s σ)
      (hasDerivAt_spectralCoshWave B s σ)
    rw [show (fun r ↦ RCLike.re ⟪C r, C r⟫_ℂ) = fun r ↦ ‖C r‖ ^ 2 from
      funext fun r ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (C r)).symm] at h
    exact h.congr_deriv <| by
      have hre : RCLike.re ⟪B (S s), C s⟫_ℂ = RCLike.re ⟪C s, B (S s)⟫_ℂ := by
        rw [← inner_conj_symm (C s) (B (S s)), RCLike.conj_re]
      dsimp only [ψ, C, S] at hre ⊢; linarith
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun r _ ↦ (hφd r).continuousAt.continuousWithinAt)
    (fun r _ ↦ (hφd r).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by rw [(hφd r).deriv]; exact mul_nonneg zero_le_two (hψ_nn r (interior_subset hr)))
  exact (sq_le_sq₀ (norm_nonneg σ) (norm_nonneg _)).mp (by simpa [C] using hm le_rfl ht ht)

private lemma energy_factor_le_exp {T c_shift c_inv M : ℝ}
    (hT : 0 < T) (hc_shift : 0 ≤ c_shift) (hc_inv : 0 ≤ c_inv) (hM : 0 ≤ M) :
    T * (((1 + c_shift) + c_inv * M) * T ^ 2 + 1) * Real.cosh (T * Real.sqrt M) ^ 2 ≤
      T * ((1 + c_shift + c_inv) * T ^ 2 + 1) * Real.exp (2 * T) * Real.exp ((2 * T + 1) * M) := by
  have hcosh_le : Real.cosh (T * Real.sqrt M) ≤ Real.exp (T * (M + 1)) :=
    (by have h0 : 0 ≤ T * Real.sqrt M := by positivity
        have := Real.exp_monotone (show -(T * Real.sqrt M) ≤ T * Real.sqrt M by linarith)
        rw [Real.cosh_eq]; linarith :
      Real.cosh (T * Real.sqrt M) ≤ Real.exp (T * Real.sqrt M)).trans
      (Real.exp_monotone (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩) hT.le))
  have hcosh_sq : Real.cosh (T * Real.sqrt M) ^ 2 ≤ Real.exp (2 * T) * Real.exp (2 * T * M) :=
    (pow_le_pow_left₀ (Real.cosh_pos _).le hcosh_le 2).trans_eq <| by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hpoly : ((1 + c_shift) + c_inv * M) * T ^ 2 + 1 ≤
      ((1 + c_shift + c_inv) * T ^ 2 + 1) * Real.exp M := by
    have h1 := Real.one_le_exp hM; have h2 : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 + c_shift by linarith) (sq_nonneg T),
      mul_nonneg hc_inv (sq_nonneg T)]
  exact ((by gcongr : _ ≤ T * (((1 + c_shift + c_inv) * T ^ 2 + 1) * Real.exp M) *
    (Real.exp (2 * T) * Real.exp (2 * T * M)))).trans_eq <| by
    rw [show T * (((1 + c_shift + c_inv) * T ^ 2 + 1) * Real.exp M) *
          (Real.exp (2 * T) * Real.exp (2 * T * M)) =
        T * ((1 + c_shift + c_inv) * T ^ 2 + 1) * Real.exp (2 * T) *
          (Real.exp (2 * T * M) * Real.exp M) by ring, ← Real.exp_add]; congr 2; ring

private lemma wave_integral_bounds {B : H →L[ℂ] H} {M T c_shift c_inv : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hBM : ‖B‖ ≤ M) (hT : 0 < T)
    (hc_shift : 0 ≤ c_shift) (hc_inv : 0 ≤ c_inv) (σ : H) :
    let I := ∫ t in (0 : ℝ)..T, ((1 + c_shift) * ‖spectralSinhWave B t σ‖ ^ 2 +
      ‖spectralCoshWave B t σ‖ ^ 2 +
      c_inv * RCLike.re ⟪spectralSinhWave B t σ, B (spectralSinhWave B t σ)⟫_ℂ)
    0 ≤ I ∧ I ≤ T * (((1 + c_shift) + c_inv * M) * T ^ 2 + 1) *
      Real.cosh (T * Real.sqrt M) ^ 2 * ‖σ‖ ^ 2 := by
  have hcS : Continuous (spectralSinhWave B · σ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_spectralSinhWave B t σ).continuousAt
  have hcC : Continuous (spectralCoshWave B · σ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_spectralCoshWave B t σ).continuousAt
  have hcf : Continuous fun t : ℝ ↦ (1 + c_shift) * ‖spectralSinhWave B t σ‖ ^ 2 +
      ‖spectralCoshWave B t σ‖ ^ 2 +
      c_inv * RCLike.re ⟪spectralSinhWave B t σ, B (spectralSinhWave B t σ)⟫_ℂ :=
    ((continuous_const.mul (hcS.norm.pow 2)).add (hcC.norm.pow 2)).add
      (continuous_const.mul (Complex.continuous_re.comp (hcS.inner (B.continuous.comp hcS))))
  refine ⟨intervalIntegral.integral_nonneg hT.le fun t _ ↦ by
    have := re_inner_apply_nonneg_of_nonneg hB (spectralSinhWave B t σ); positivity, ?_⟩
  set K : ℝ := (((1 + c_shift) + c_inv * M) * T ^ 2 + 1) * Real.cosh (T * Real.sqrt M) ^ 2 * ‖σ‖ ^ 2
  have h1 := intervalIntegral.integral_mono_on hT.le (hcf.intervalIntegrable 0 T)
    (intervalIntegrable_const (μ := volume) (c := K)) fun t ht ↦ by
      have hcm : Real.cosh (t * Real.sqrt M) ≤ Real.cosh (T * Real.sqrt M) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg ht.1 (Real.sqrt_nonneg M)),
          abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg M)
      have hS : ‖spectralSinhWave B t σ‖ ^ 2 ≤ T ^ 2 * Real.cosh (T * Real.sqrt M) ^ 2 * ‖σ‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_spectralSinhWave_le hM hBM ht.1 σ).trans
          (by gcongr; exact ht.2 : _ ≤ T * Real.cosh (T * Real.sqrt M) * ‖σ‖)) 2).trans_eq (by ring)
      have hC : ‖spectralCoshWave B t σ‖ ^ 2 ≤ Real.cosh (T * Real.sqrt M) ^ 2 * ‖σ‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_spectralCoshWave_le hM hBM ht.1 σ).trans
          (by gcongr : _ ≤ Real.cosh (T * Real.sqrt M) * ‖σ‖)) 2).trans_eq (by ring)
      have hQ := (re_inner_spectralSinhWave_le hBM t σ).trans (mul_le_mul_of_nonneg_left hS hM)
      dsimp only [K]; nlinarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  exact h1.trans_eq (by dsimp only [K]; ring)

/-- **Abstract spectral quantitative unique continuation theorem.** A spacetime Hölder
observability bound on `[0, T]` for wave packets `F_t = spectralSinhWave B t σ` (`σ ∈ V_lam`)
implies an exponential-in-`lam` spectral observability bound `‖σ‖ ≤ C_lam * obsSeminorm σ`. -/
theorem exists_exp_bound_of_spectral_observability {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P)
    {c' τ T K_obs c_shift c_inv ν : ℝ}
    (hlower : ∀ ψ : P.domain, -c' * ‖(ψ : H)‖ ^ 2 ≤ RCLike.re ⟪(ψ : H), P ψ⟫_ℂ)
    (hτ : 0 < τ) (hT : 0 < T) (hK : 0 < K_obs) (hc_shift : 0 ≤ c_shift) (hc_inv : 0 ≤ c_inv)
    (hν : ν ∈ Ioo (0 : ℝ) 1) {obsSeminorm : H → ℝ} (hobs_nn : ∀ σ : H, 0 ≤ obsSeminorm σ)
    (hobs : ∀ (lam : ℝ) (σ : H), σ ∈ spectralSubspace P hP lam →
      let B := truncatedShiftedOp P hP c' lam
      2 * τ * ‖σ‖ ^ 2 ≤ K_obs *
        (∫ t in (0 : ℝ)..T, ((1 + c_shift) * ‖spectralSinhWave B t σ‖ ^ 2 +
          ‖spectralCoshWave B t σ‖ ^ 2 +
          c_inv * RCLike.re ⟪spectralSinhWave B t σ, B (spectralSinhWave B t σ)⟫_ℂ)) ^ ν *
        (obsSeminorm σ ^ 2) ^ (1 - ν)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ lam : ℝ, ∃ C_lam > 0, C_lam ≤ c₁ * Real.exp (c₂ * lam) ∧
      ∀ σ ∈ spectralSubspace P hP lam, ‖σ‖ ≤ C_lam * obsSeminorm σ := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν.2; have hν_pos : 0 < ν := hν.1
  set A₀ : ℝ := T * ((1 + c_shift + c_inv) * T ^ 2 + 1) * Real.exp (2 * T)
  have hA₀ : 0 < A₀ := by positivity
  set c₂ : ℝ := ν * (2 * T + 1) / (2 * (1 - ν))
  set c₁ : ℝ := (K_obs * A₀ ^ ν / (2 * τ)) ^ (1 / (2 * (1 - ν))) * Real.exp (c₂ * c')
  refine ⟨c₁, mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _), c₂, by positivity,
    fun lam ↦ ?_⟩
  by_cases hlt : lam < -c'
  · refine ⟨c₁ * Real.exp (c₂ * lam), by positivity, le_rfl, fun σ hσ ↦ ?_⟩
    rw [spectralSubspace_eq_bot_of_lt hP hlower hlt, Submodule.mem_bot] at hσ
    subst hσ; simp only [norm_zero]; exact mul_nonneg (by positivity) (hobs_nn 0)
  · push Not at hlt; set M : ℝ := lam + c'; have hM_nn : 0 ≤ M := by linarith
    set E_fac : ℝ := T * (((1 + c_shift) + c_inv * M) * T ^ 2 + 1) * Real.cosh (T * Real.sqrt M) ^ 2
    have hE_pos : 0 < E_fac :=
      mul_pos (mul_pos hT (by positivity)) (sq_pos_of_pos (Real.cosh_pos _))
    set C_lam : ℝ := (K_obs * E_fac ^ ν / (2 * τ)) ^ (1 / (2 * (1 - ν)))
    have hC_pos : 0 < C_lam := Real.rpow_pos_of_pos (by positivity) _
    have hC_le : C_lam ≤ c₁ * Real.exp (c₂ * lam) := by
      have hpow := Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE_pos.le
          (energy_factor_le_exp hT hc_shift hc_inv hM_nn) hν_pos.le) hK.le)
        (show (0 : ℝ) ≤ 2 * τ by positivity)) (show (0 : ℝ) ≤ 1 / (2 * (1 - ν)) by positivity)
      refine hpow.trans_eq ?_
      rw [Real.mul_rpow hA₀.le (Real.exp_pos _).le, ← mul_assoc, mul_div_right_comm,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (Real.exp_pos _).le _),
        ← Real.exp_mul, ← Real.exp_mul]; dsimp only [c₁]
      rw [mul_assoc ((K_obs * A₀ ^ ν / (2 * τ)) ^ (1 / (2 * (1 - ν)))), ← Real.exp_add]
      congr 2; dsimp only [c₂, M]; field_simp [h1ν.ne']; ring
    refine ⟨C_lam, hC_pos, hC_le, fun σ hσ ↦ ?_⟩
    by_cases hσ0 : σ = 0
    · subst hσ0; simp only [norm_zero]; exact mul_nonneg hC_pos.le (hobs_nn 0)
    obtain ⟨hint_nn, hint_le⟩ := wave_integral_bounds (truncatedShiftedOp_nonneg P hP c' lam) hM_nn
      ((max_eq_left hM_nn) ▸ norm_truncatedShiftedOp_le P hP c' lam) hT hc_shift hc_inv σ
    have hstep1 : 2 * τ * ‖σ‖ ^ 2 ≤
        K_obs * (E_fac ^ ν * (‖σ‖ ^ 2) ^ ν) * (obsSeminorm σ ^ 2) ^ (1 - ν) := by
      rw [← Real.mul_rpow hE_pos.le (sq_nonneg ‖σ‖)]
      exact (hobs lam σ hσ).trans <| by gcongr
    have hdiv : (‖σ‖ ^ 2) ^ (1 - ν) ≤
        (K_obs * E_fac ^ ν / (2 * τ)) * (obsSeminorm σ ^ 2) ^ (1 - ν) := by
      rw [← mul_div_right_comm, le_div_iff₀ (by positivity)]
      have hcancel := le_of_mul_le_mul_right (by
        calc 2 * τ * (‖σ‖ ^ 2) ^ (1 - ν) * (‖σ‖ ^ 2) ^ ν
            = 2 * τ * ((‖σ‖ ^ 2) ^ ν * (‖σ‖ ^ 2) ^ (1 - ν)) := by ring
          _ = 2 * τ * ‖σ‖ ^ 2 := by rw [← rpow_split_of_nonneg (sq_nonneg ‖σ‖) hν]
          _ ≤ K_obs * (E_fac ^ ν * (‖σ‖ ^ 2) ^ ν) * (obsSeminorm σ ^ 2) ^ (1 - ν) := hstep1
          _ = (K_obs * E_fac ^ ν * (obsSeminorm σ ^ 2) ^ (1 - ν)) * (‖σ‖ ^ 2) ^ ν := by ring)
        (Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hσ0)) ν)
      linarith
    have hraise := Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg ‖σ‖) _) hdiv
      (show (0 : ℝ) ≤ 1 / (2 * (1 - ν)) by positivity)
    rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg (sq_nonneg _) _),
      ← Real.rpow_mul (sq_nonneg ‖σ‖), ← Real.rpow_mul (sq_nonneg (obsSeminorm σ)),
      show (1 - ν) * (1 / (2 * (1 - ν))) = (1 : ℝ) / 2 by field_simp [h1ν.ne'],
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg σ), Real.sqrt_sq (hobs_nn σ)] at hraise

end SpectralWavePackets

/-! ### Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private noncomputable def diagTwoCLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![0, v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private lemma isSelfAdjoint_diagTwoCLM : IsSelfAdjoint diagTwoCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [PiLp.inner_apply, Fin.sum_univ_two, diagTwoCLM]

/-- Non-vacuity, properness, and sharpness witness on `EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_nontrivial_spectralSubspace_witness :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∃ (P : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2)) (hP : IsSelfAdjoint P),
        spectralSubspace P hP (-1) = ⊥ ∧
        (∃ u ∈ spectralSubspace P hP (1 / 2), u ≠ 0) ∧
        (∃ v : EuclideanSpace ℂ (Fin 2), v ∉ spectralSubspace P hP (1 / 2)) ∧
        ∀ t : ℝ, 0 ≤ t → ‖spectralCoshWave (truncatedShiftedOp P hP 0 1) t
          (EuclideanSpace.basisFun (Fin 2) ℂ 1)‖ = Real.cosh t := by
  let P := diagTwoCLM.toLinearMap.toPMap ⊤
  have hP : IsSelfAdjoint P := LinearPMap.isSelfAdjoint_toPMap_top isSelfAdjoint_diagTwoCLM
  have hlower : ∀ ψ : P.domain, -(0 : ℝ) * ‖(ψ : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤
      RCLike.re ⟪(ψ : EuclideanSpace ℂ (Fin 2)), P ψ⟫_ℂ := fun ψ ↦ by
    rw [neg_zero, zero_mul]
    change 0 ≤ RCLike.re ⟪(ψ : EuclideanSpace ℂ (Fin 2)), diagTwoCLM (ψ : _)⟫_ℂ
    simp [PiLp.inner_apply, Fin.sum_univ_two, diagTwoCLM]
    nlinarith [sq_nonneg (((ψ : EuclideanSpace ℂ (Fin 2)).ofLp 1).re),
      sq_nonneg (((ψ : EuclideanSpace ℂ (Fin 2)).ofLp 1).im)]
  let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis; let Λ : Fin 2 → ℝ := ![0, 1]
  have hne (i : Fin 2) : e i ≠ 0 := fun h ↦ by
    have h1 := e.orthonormal.1 i; rw [h, norm_zero] at h1; norm_num at h1
  have hpvm : P.realSpectralPVM hP = ProjValMeasure.eigenbasisPVM e Λ :=
    LinearPMap.realSpectralPVM_eq_eigenbasisPVM hP e fun i ↦ ⟨trivial, by
      change diagTwoCLM (e i) = (Λ i : ℂ) • e i
      fin_cases i <;>
        · ext j; fin_cases j <;> simp [e, Λ, diagTwoCLM, EuclideanSpace.basisFun_apply]⟩
  refine ⟨inferInstance, P, hP, spectralSubspace_eq_bot_of_lt hP hlower (by norm_num),
    ⟨e 0, by rw [mem_spectralSubspace_iff, hpvm, ProjValMeasure.eigenbasisPVM_proj_basis]; simp [Λ],
      hne 0⟩,
    ⟨e 1, by
      rw [mem_spectralSubspace_iff, hpvm, ProjValMeasure.eigenbasisPVM_proj_basis]
      have h1 : Λ 1 ∉ Iic (1 / 2 : ℝ) := by simp [Λ]; norm_num
      simp only [h1, ↓reduceIte]; exact (hne 1).symm⟩,
    fun t _ ↦ ?_⟩
  set B := truncatedShiftedOp P hP 0 1
  have hBe1 : B (e 1) = e 1 := by
    dsimp [B]; rw [truncatedShiftedOp_def, hpvm, ProjValMeasure.integral_eigenbasisPVM_basis]
    simp [Λ]
  have hBpow (m : ℕ) : (B ^ m) (e 1) = e 1 := by
    induction m with | zero => simp | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, hBe1]
  rw [show EuclideanSpace.basisFun (Fin 2) ℂ 1 = e 1 by simp [e], spectralCoshWave_def,
    show (∑' m : ℕ, ((t : ℂ) ^ (2 * m) / (Nat.factorial (2 * m) : ℂ)) • (B ^ m) (e 1)) =
        (Real.cosh t : ℂ) • e 1 by
      simp_rw [hBpow, real_div_natCast_smul_eq, Complex.coe_smul (Real.cosh t) (e 1)]
      exact (HasSum.smul_const (Real.hasSum_cosh t) (e 1)).tsum_eq,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t),
    e.orthonormal.1 1, mul_one]

end Witnesses

end TauCeti.PDE
