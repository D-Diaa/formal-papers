module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Abstract Logarithmic Convexity in Inner Product Spaces

Formalizes the abstract Hilbert-space logarithmic convexity inequality of
Escauriaza--Kenig--Ponce--Vega (2008) in two complementary forms:
1. An **unbundled / frequency-derivative form** (`norm_sq_le_exp_mul_rpow_of_deriv`), taking
   operator images `Sf, Af, Stf : ℝ → E` directly so it applies immediately to unbounded operators.
2. A **bundled `ContinuousLinearMap` form** (`norm_sq_le_exp_mul_rpow_of_symmetric_antisymmetric`)
   for time-dependent symmetric and antisymmetric operators `S, A : ℝ → E →L[ℝ] E`.

## Main declarations

* `InnerProductSpace.norm_sq_le_exp_mul_rpow_of_deriv`: abstract EKPV logarithmic convexity in
  unbundled operator-image form.
* `InnerProductSpace.norm_sq_le_exp_mul_rpow_of_deriv_zero_source`: zero-source (`G = 0, M₂ = 0`)
  specialization.
* `InnerProductSpace.eq_zero_on_Icc_of_eq_zero_endpoints`: endpoint unique continuation on `[0, 1]`.
* `InnerProductSpace.norm_sq_le_exp_mul_rpow_of_symmetric_antisymmetric`: bundled
  `ContinuousLinearMap` EKPV logarithmic convexity theorem.
* `InnerProductSpace.witness_logConvexity_exp`: positive exact-equality witness on `ℝ`.
* `InnerProductSpace.witness_logConvexity_sharp`: sharpness witness on `ℝ`.
-/

@[expose] public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace InnerProductSpace

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Derivative of `t ↦ ‖f t‖ ^ 2` in a real inner product space. -/
private lemma hasDerivAt_norm_sq_of_hasDerivAt {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * ⟪f t, f'⟫) t := by
  have h1 := hf.inner ℝ hf
  have h_eq : (fun s ↦ ⟪f s, f s⟫) = (fun s ↦ ‖f s‖ ^ 2) :=
    funext fun s ↦ real_inner_self_eq_norm_sq (f s)
  rw [h_eq, real_inner_comm (f t) f', ← two_mul] at h1
  exact h1

/-- Derivative and two-sided bounds for `t ↦ Real.log (‖f t‖ ^ 2)` at a nonvanishing point. -/
private lemma log_norm_sq_hasDerivAt_bounds {f f' Sf Af G : ℝ → E} {M₁ M₂ s : ℝ}
    (hf : HasDerivAt f (f' s) s) (hA : ⟪f s, Af s⟫ = 0)
    (h_eq : ‖f' s - Af s - Sf s‖ ≤ M₁ * ‖f s‖ + ‖G s‖) (hG : ‖G s‖ ≤ M₂ * ‖f s‖)
    (hfs : f s ≠ 0) :
    ∃ L : ℝ, HasDerivAt (fun t ↦ Real.log (‖f t‖ ^ 2)) L s ∧
      2 * (⟪Sf s, f s⟫ / ‖f s‖ ^ 2) - 2 * (M₁ + M₂) ≤ L ∧
      L ≤ 2 * (⟪Sf s, f s⟫ / ‖f s‖ ^ 2) + 2 * (M₁ + M₂) := by
  have hH_pos : 0 < ‖f s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfs)
  have hlog_deriv := (hasDerivAt_norm_sq_of_hasDerivAt hf).log hH_pos.ne'
  let v : E := f' s - Af s - Sf s
  have hsplit : f' s = Af s + Sf s + v := by simp [v]
  have h_inner : ⟪f s, f' s⟫ = ⟪Sf s, f s⟫ + ⟪f s, v⟫ := by
    rw [hsplit, inner_add_right, inner_add_right, hA, zero_add, real_inner_comm (Sf s) (f s)]
  have hcs : |⟪f s, v⟫| ≤ (M₁ + M₂) * ‖f s‖ ^ 2 := by
    calc |⟪f s, v⟫| ≤ ‖f s‖ * ‖v‖ := abs_real_inner_le_norm (f s) v
      _ ≤ ‖f s‖ * ((M₁ + M₂) * ‖f s‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg (f s))
      _ = (M₁ + M₂) * ‖f s‖ ^ 2 := by ring
  have h_div : (2 * ⟪f s, f' s⟫) / ‖f s‖ ^ 2 =
      2 * (⟪Sf s, f s⟫ / ‖f s‖ ^ 2) + 2 * (⟪f s, v⟫ / ‖f s‖ ^ 2) := by
    rw [h_inner]; field_simp [hH_pos.ne']
  have h_low : -(M₁ + M₂) ≤ ⟪f s, v⟫ / ‖f s‖ ^ 2 :=
    (le_div_iff₀ hH_pos).mpr (by linarith [(abs_le.mp hcs).1])
  have h_hi : ⟪f s, v⟫ / ‖f s‖ ^ 2 ≤ M₁ + M₂ :=
    (div_le_iff₀ hH_pos).mpr (by linarith [(abs_le.mp hcs).2])
  exact ⟨(2 * ⟪f s, f' s⟫) / ‖f s‖ ^ 2, hlog_deriv, by linarith, by linarith⟩

/-- Derivative lower bound for the frequency quotient `N t = ⟪Sf t, f t⟫ / ‖f t‖ ^ 2` via
completing the square on `Sf s - N s • f s`. -/
private lemma freq_quotient_hasDerivAt_lower_bound {f f' Sf Af Stf G : ℝ → E} {M₀ M₁ M₂ s : ℝ}
    (hf : HasDerivAt f (f' s) s)
    (hD : HasDerivAt (fun t ↦ ⟪Sf t, f t⟫) (⟪Stf s, f s⟫ + 2 * ⟪Sf s, f' s⟫) s)
    (hA : ⟪f s, Af s⟫ = 0)
    (h_eq : ‖f' s - Af s - Sf s‖ ≤ M₁ * ‖f s‖ + ‖G s‖) (hG : ‖G s‖ ≤ M₂ * ‖f s‖)
    (h_comm : -M₀ * ‖f s‖ ^ 2 ≤ ⟪Stf s, f s⟫ + 2 * ⟪Sf s, Af s⟫)
    (hfs : f s ≠ 0) :
    ∃ N' : ℝ, HasDerivAt (fun t ↦ ⟪Sf t, f t⟫ / ‖f t‖ ^ 2) N' s ∧
      -(M₀ + (M₁ + M₂) ^ 2 / 2) ≤ N' := by
  let H : ℝ → ℝ := fun t ↦ ‖f t‖ ^ 2
  let D : ℝ → ℝ := fun t ↦ ⟪Sf t, f t⟫
  let Ns : ℝ := D s / H s
  have hH_pos : 0 < H s := sq_pos_of_pos (norm_pos_iff.mpr hfs)
  have hH_ne : H s ≠ 0 := hH_pos.ne'
  refine ⟨_, hD.div (hasDerivAt_norm_sq_of_hasDerivAt hf) hH_ne, ?_⟩
  let v : E := f' s - Af s - Sf s
  have hsplit : f' s = Af s + Sf s + v := by simp [v]
  let w : E := Sf s - Ns • f s
  have hDs : D s = Ns * H s := by simp [Ns, div_mul_cancel₀ _ hH_ne]
  have hw_sq : ‖w‖ ^ 2 = ‖Sf s‖ ^ 2 - Ns ^ 2 * H s := by
    rw [← real_inner_self_eq_norm_sq w, show w = Sf s - Ns • f s from rfl,
      inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq (Sf s),
      real_inner_self_eq_norm_sq (f s), real_inner_comm (Sf s) (f s)]
    simp only [RCLike.conj_to_real]
    change ‖Sf s‖ ^ 2 - Ns * D s - (Ns * D s - Ns * (Ns * H s)) = ‖Sf s‖ ^ 2 - Ns ^ 2 * H s
    rw [hDs]; ring
  have hw_v : ⟪w, v⟫ = ⟪Sf s, v⟫ - Ns * ⟪f s, v⟫ := by
    simp only [w, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  have h_complete_sq : 0 ≤ 2 * ‖w + (1 / 2 : ℝ) • v‖ ^ 2 := by positivity
  have h_expand_sq : 2 * ‖w + (1 / 2 : ℝ) • v‖ ^ 2 = 2 * ‖w‖ ^ 2 + 2 * ⟪w, v⟫ + ‖v‖ ^ 2 / 2 := by
    rw [← real_inner_self_eq_norm_sq (w + (1 / 2 : ℝ) • v), inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq w, real_inner_self_eq_norm_sq v, real_inner_comm w v]
    simp only [RCLike.conj_to_real]; ring
  have h_f_f' : ⟪f s, f' s⟫ = D s + ⟪f s, v⟫ := by
    rw [hsplit, inner_add_right, inner_add_right, hA, zero_add, real_inner_comm (Sf s) (f s)]
  have h_Sf_f' : ⟪Sf s, f' s⟫ = ⟪Sf s, Af s⟫ + ‖Sf s‖ ^ 2 + ⟪Sf s, v⟫ := by
    rw [hsplit, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq (Sf s)]
  have h_num_id :
      (⟪Stf s, f s⟫ + 2 * ⟪Sf s, f' s⟫) * H s - D s * (2 * ⟪f s, f' s⟫) =
        ((⟪Stf s, f s⟫ + 2 * ⟪Sf s, Af s⟫) + (2 * ‖w‖ ^ 2 + 2 * ⟪w, v⟫)) * H s := by
    rw [h_f_f', h_Sf_f', hw_sq, hw_v, hDs]; ring
  have hv_sq : ‖v‖ ^ 2 ≤ (M₁ + M₂) ^ 2 * H s := by
    have hv : ‖v‖ ≤ (M₁ + M₂) * ‖f s‖ := by linarith
    have h0 : 0 ≤ ‖v‖ := norm_nonneg v
    simpa only [H, mul_pow] using (show ‖v‖ ^ 2 ≤ ((M₁ + M₂) * ‖f s‖) ^ 2 by nlinarith)
  rw [h_num_id, le_div_iff₀ (sq_pos_of_pos hH_pos)]
  nlinarith

/-- Elementary algebraic step converting the mean-value slope bound into the logarithmic-convexity
inequality on a positive subinterval `[a, b] ⊆ (0, 1)`. -/
private lemma exp_rpow_of_log_slope_bound {M₀ M₁ M₂ a b t Ha Ht Hb : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (ha : 0 < a) (hb : b < 1) (hat : a < t) (htb : t < b)
    (hHa : 0 < Ha) (hHt : 0 < Ht) (hHb : 0 < Hb)
    (h_slopes : (Real.log Ht - Real.log Ha) / (t - a) - (Real.log Hb - Real.log Ht) / (b - t) ≤
      2 * (M₀ + (M₁ + M₂) ^ 2 / 2) * (b - a) + 4 * (M₁ + M₂)) :
    Ht ≤ Real.exp (M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2) *
      Ha ^ ((b - t) / (b - a)) * Hb ^ ((t - a) / (b - a)) := by
  have hab : a < b := hat.trans htb
  have hta : 0 < t - a := sub_pos.mpr hat
  have hbt : 0 < b - t := sub_pos.mpr htb
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_le : b - a ≤ 1 := by linarith
  set K : ℝ := M₀ + (M₁ + M₂) ^ 2 / 2
  have hK_nonneg : 0 ≤ K := by positivity
  have h_mult :=
    mul_le_mul_of_nonneg_left h_slopes (show 0 ≤ (t - a) * (b - t) / (b - a) by positivity)
  have h_lhs : (t - a) * (b - t) / (b - a) *
      ((Real.log Ht - Real.log Ha) / (t - a) - (Real.log Hb - Real.log Ht) / (b - t)) =
      Real.log Ht - (b - t) / (b - a) * Real.log Ha - (t - a) / (b - a) * Real.log Hb := by
    field_simp [hta.ne', hbt.ne', hba.ne']; ring
  have h_amgm : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((t - a) - (b - t))]
  have h_rhs1 : (t - a) * (b - t) / (b - a) * (2 * K * (b - a)) ≤ K / 2 := by
    rw [show (t - a) * (b - t) / (b - a) * (2 * K * (b - a)) =
      2 * K * ((t - a) * (b - t)) by field_simp [hba.ne']]
    have hba_sq : (b - a) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h_rhs2 : (t - a) * (b - t) / (b - a) * (4 * (M₁ + M₂)) ≤ M₁ + M₂ := by
    have h1 : (t - a) * (b - t) / (b - a) ≤ (b - a) / 4 :=
      (div_le_div_iff₀ hba (by norm_num : (0 : ℝ) < 4)).mpr (by nlinarith)
    nlinarith
  have h_const : K / 2 + (M₁ + M₂) ≤ M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2 := by
    simp only [K]; nlinarith [sq_nonneg (M₁ - M₂)]
  have h_log_bound :
      Real.log Ht ≤ (M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2) +
        Real.log Ha * ((b - t) / (b - a)) + Real.log Hb * ((t - a) / (b - a)) := by
    have h_split :
        (t - a) * (b - t) / (b - a) * (2 * K * (b - a) + 4 * (M₁ + M₂)) =
          (t - a) * (b - t) / (b - a) * (2 * K * (b - a)) +
          (t - a) * (b - t) / (b - a) * (4 * (M₁ + M₂)) := by ring
    linarith
  have h_exp := Real.exp_le_exp.mpr h_log_bound
  rw [Real.exp_log hHt, Real.exp_add, Real.exp_add,
    ← Real.rpow_def_of_pos hHa, ← Real.rpow_def_of_pos hHb] at h_exp
  exact h_exp

/-- Positive-norm subinterval form of EKPV logarithmic convexity on `[a, b] ⊆ (0, 1)`. -/
private lemma norm_sq_le_exp_mul_rpow_on_subinterval {f f' Sf Af Stf G : ℝ → E}
    {M₀ M₁ M₂ a b t : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (ha : 0 < a) (hb : b < 1) (ht : t ∈ Set.Ioo a b)
    (hf_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hD_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun u ↦ ⟪Sf u, f u⟫) (⟪Stf s, f s⟫ + 2 * ⟪Sf s, f' s⟫) s)
    (hA_anti : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ⟪f s, Af s⟫ = 0)
    (h_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖f' s - Af s - Sf s‖ ≤ M₁ * ‖f s‖ + ‖G s‖)
    (hG : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖G s‖ ≤ M₂ * ‖f s‖)
    (h_comm : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      -M₀ * ‖f s‖ ^ 2 ≤ ⟪Stf s, f s⟫ + 2 * ⟪Sf s, Af s⟫)
    (h_nz : ∀ s ∈ Set.Icc a b, f s ≠ 0) :
    ‖f t‖ ^ 2 ≤ Real.exp (M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2) *
      (‖f a‖ ^ 2) ^ ((b - t) / (b - a)) * (‖f b‖ ^ 2) ^ ((t - a) / (b - a)) := by
  let N : ℝ → ℝ := fun s ↦ ⟪Sf s, f s⟫ / ‖f s‖ ^ 2
  let ℓ : ℝ → ℝ := fun s ↦ Real.log (‖f s‖ ^ 2)
  have hab : a < b := ht.1.trans ht.2
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs ↦
    ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have hℓ_all : ∀ s ∈ Set.Icc a b,
      ∃ L : ℝ, HasDerivAt ℓ L s ∧ 2 * N s - 2 * (M₁ + M₂) ≤ L ∧ L ≤ 2 * N s + 2 * (M₁ + M₂) :=
    fun s hs ↦ log_norm_sq_hasDerivAt_bounds (hf_deriv s (hIcc_sub hs)) (hA_anti s (hIcc_sub hs))
      (h_eq s (hIcc_sub hs)) (hG s (hIcc_sub hs)) (h_nz s hs)
  have hℓ_cont : ContinuousOn ℓ (Set.Icc a b) := fun s hs ↦ by
    obtain ⟨_, hL, _, _⟩ := hℓ_all s hs; exact hL.continuousAt.continuousWithinAt
  have hN_all : ∀ s ∈ Set.Icc a b,
      ∃ N' : ℝ, HasDerivAt N N' s ∧ -(M₀ + (M₁ + M₂) ^ 2 / 2) ≤ N' :=
    fun s hs ↦ freq_quotient_hasDerivAt_lower_bound (hf_deriv s (hIcc_sub hs))
      (hD_deriv s (hIcc_sub hs)) (hA_anti s (hIcc_sub hs)) (h_eq s (hIcc_sub hs))
      (hG s (hIcc_sub hs)) (h_comm s (hIcc_sub hs)) (h_nz s hs)
  have hN_cont : ContinuousOn N (Set.Icc a b) := fun s hs ↦ by
    obtain ⟨_, hN', _⟩ := hN_all s hs; exact hN'.continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope ℓ (deriv ℓ) ht.1
    (hℓ_cont.mono (Set.Icc_subset_Icc_right ht.2.le)) fun s hs ↦ by
      obtain ⟨_, hL, _, _⟩ := hℓ_all s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩; rwa [hL.deriv]
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope ℓ (deriv ℓ) ht.2
    (hℓ_cont.mono (Set.Icc_subset_Icc_left ht.1.le)) fun s hs ↦ by
      obtain ⟨_, hL, _, _⟩ := hℓ_all s ⟨ht.1.le.trans hs.1.le, hs.2.le⟩; rwa [hL.deriv]
  have hc₁_mem : c₁ ∈ Set.Icc a b := ⟨hc₁.1.le, hc₁.2.le.trans ht.2.le⟩
  have hc₂_mem : c₂ ∈ Set.Icc a b := ⟨ht.1.le.trans hc₂.1.le, hc₂.2.le⟩
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  obtain ⟨c₃, hc₃, hslopeN⟩ := exists_hasDerivAt_eq_slope N (deriv N) hc₁₂
    (hN_cont.mono (Set.Icc_subset_Icc hc₁_mem.1 hc₂_mem.2)) fun s hs ↦ by
      obtain ⟨_, hN', _⟩ := hN_all s ⟨hc₁_mem.1.trans hs.1.le, hs.2.le.trans hc₂_mem.2⟩
      rwa [hN'.deriv]
  obtain ⟨_, hL₁, _, hL₁_hi⟩ := hℓ_all c₁ hc₁_mem
  obtain ⟨_, hL₂, hL₂_lo, _⟩ := hℓ_all c₂ hc₂_mem
  obtain ⟨_, hN₃, hN₃_lo⟩ := hN_all c₃ ⟨hc₁_mem.1.trans hc₃.1.le, hc₃.2.le.trans hc₂_mem.2⟩
  rw [hL₁.deriv] at hslope₁; rw [hL₂.deriv] at hslope₂; rw [hN₃.deriv] at hslopeN
  have hK_nonneg : 0 ≤ M₀ + (M₁ + M₂) ^ 2 / 2 := by positivity
  have hN_diff : N c₁ - N c₂ ≤ (M₀ + (M₁ + M₂) ^ 2 / 2) * (b - a) := by
    have h2 := (le_div_iff₀ (sub_pos.mpr hc₁₂)).mp (hslopeN ▸ hN₃_lo)
    have h3 : c₂ - c₁ ≤ b - a := by linarith [hc₁.1, hc₂.2]
    nlinarith
  exact exp_rpow_of_log_slope_bound hM₀ hM₁ hM₂ ha hb ht.1 ht.2
    (sq_pos_of_pos (norm_pos_iff.mpr (h_nz a ⟨le_rfl, hab.le⟩)))
    (sq_pos_of_pos (norm_pos_iff.mpr (h_nz t ⟨ht.1.le, ht.2.le⟩)))
    (sq_pos_of_pos (norm_pos_iff.mpr (h_nz b ⟨hab.le, le_rfl⟩))) (by linarith)

/-- Passing the interior subinterval inequality to the endpoints of `(a, b) ⊆ [0, 1]` via
`ε → 0⁺`. -/
private lemma limit_subinterval_rpow_bound {H : ℝ → ℝ} {C a b t : ℝ}
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hat : a < t) (htb : t < b)
    (hH_cont : ContinuousOn H (Set.Icc 0 1))
    (h_sub : ∀ ε ∈ Set.Ioo (0 : ℝ) (min (t - a) (b - t)),
      H t ≤ Real.exp C *
        H (a + ε) ^ ((b - ε - t) / (b - ε - (a + ε))) *
        H (b - ε) ^ ((t - (a + ε)) / (b - ε - (a + ε)))) :
    H t ≤ Real.exp C * H a ^ ((b - t) / (b - a)) * H b ^ ((t - a) / (b - a)) := by
  have hab : a < b := hat.trans htb
  have hδ : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr hat) (sub_pos.mpr htb)
  have h_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      H t ≤ Real.exp C *
        H (a + ε) ^ ((b - ε - t) / (b - ε - (a + ε))) *
        H (b - ε) ^ ((t - (a + ε)) / (b - ε - (a + ε))) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε using h_sub ε hε
  have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hHa : Tendsto (fun ε ↦ H (a + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (H a)) := by
    refine (hH_cont a ⟨ha0, hab.le.trans hb1⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using tendsto_const_nhds.add h0
    · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      have : ε < t - a := lt_of_lt_of_le hε.2 (min_le_left _ _)
      exact ⟨by linarith [hε.1], by linarith⟩
  have hHb : Tendsto (fun ε ↦ H (b - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (H b)) := by
    refine (hH_cont b ⟨ha0.trans hab.le, hb1⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using tendsto_const_nhds.sub h0
    · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      have : ε < b - t := lt_of_lt_of_le hε.2 (min_le_right _ _)
      exact ⟨by linarith, by linarith [hε.1]⟩
  have hden : Tendsto (fun ε : ℝ ↦ b - ε - (a + ε)) (𝓝[>] 0) (𝓝 (b - a)) := by
    simpa using (tendsto_const_nhds.sub h0).sub (tendsto_const_nhds.add h0)
  have hexp1 : Tendsto (fun ε : ℝ ↦ (b - ε - t) / (b - ε - (a + ε))) (𝓝[>] 0)
      (𝓝 ((b - t) / (b - a))) :=
    (show Tendsto (fun ε : ℝ ↦ b - ε - t) (𝓝[>] 0) (𝓝 (b - t)) by
      simpa using (tendsto_const_nhds.sub h0).sub tendsto_const_nhds).div hden (sub_pos.mpr hab).ne'
  have hexp2 : Tendsto (fun ε : ℝ ↦ (t - (a + ε)) / (b - ε - (a + ε))) (𝓝[>] 0)
      (𝓝 ((t - a) / (b - a))) :=
    (show Tendsto (fun ε : ℝ ↦ t - (a + ε)) (𝓝[>] 0) (𝓝 (t - a)) by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.add h0)).div hden (sub_pos.mpr hab).ne'
  have hr1 := hHa.rpow hexp1 (Or.inr (div_pos (sub_pos.mpr htb) (sub_pos.mpr hab)))
  have hr2 := hHb.rpow hexp2 (Or.inr (div_pos (sub_pos.mpr hat) (sub_pos.mpr hab)))
  exact ge_of_tendsto ((tendsto_const_nhds.mul hr1).mul hr2) h_ev

/-- Abstract Escauriaza--Kenig--Ponce--Vega logarithmic convexity inequality in unbundled
operator-image form.

Let `f : ℝ → E` be a curve in a real inner product space whose squared norm `‖f t‖ ^ 2` is
continuous on `[0, 1]`, with derivative `f' t` on `(0, 1)`, and let `Sf, Af, Stf, G : ℝ → E`
represent the symmetric part, antisymmetric part (`⟪f t, Af t⟫ = 0`), time derivative of the
symmetric part (`(d/dt) ⟪Sf t, f t⟫ = ⟪Stf t, f t⟫ + 2 ⟪Sf t, f' t⟫`), and inhomogeneous source
term. If `‖f' t - Af t - Sf t‖ ≤ M₁ ‖f t‖ + ‖G t‖`, `‖G t‖ ≤ M₂ ‖f t‖`, and the commutator lower
bound `-M₀ ‖f t‖ ^ 2 ≤ ⟪Stf t, f t⟫ + 2 ⟪Sf t, Af t⟫` hold on `(0, 1)` for `M₀, M₁, M₂ ≥ 0`, then
`‖f t‖ ^ 2 ≤ Real.exp (M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2) * (‖f 0‖ ^ 2) ^ (1 - t) * (‖f 1‖ ^ 2) ^ t`
for every `t ∈ [0, 1]`. -/
theorem norm_sq_le_exp_mul_rpow_of_deriv {f f' Sf Af Stf G : ℝ → E} {M₀ M₁ M₂ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hH_cont : ContinuousOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 1))
    (hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hD_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ⟪Sf s, f s⟫) (⟪Stf t, f t⟫ + 2 * ⟪Sf t, f' t⟫) t)
    (hA_anti : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ⟪f t, Af t⟫ = 0)
    (h_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖f' t - Af t - Sf t‖ ≤ M₁ * ‖f t‖ + ‖G t‖)
    (hG : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖G t‖ ≤ M₂ * ‖f t‖)
    (h_comm : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -M₀ * ‖f t‖ ^ 2 ≤ ⟪Stf t, f t⟫ + 2 * ⟪Sf t, Af t⟫) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖f t‖ ^ 2 ≤ Real.exp (M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2) *
        (‖f 0‖ ^ 2) ^ (1 - t) * (‖f 1‖ ^ 2) ^ t := by
  let H : ℝ → ℝ := fun s ↦ ‖f s‖ ^ 2
  have hexp_ge : 1 ≤ Real.exp (M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2) := Real.one_le_exp (by positivity)
  intro t ht
  by_cases hft : f t = 0
  · rw [hft, norm_zero, zero_pow two_ne_zero]; positivity
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]; nlinarith [sq_nonneg ‖f 0‖]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp only [sub_self, Real.rpow_zero, mul_one, Real.rpow_one]; nlinarith [sq_nonneg ‖f 1‖]
  have hHt_pos : 0 < H t := sq_pos_of_pos (norm_pos_iff.mpr hft)
  let SL : Set ℝ := {0} ∪ (Set.Icc 0 t ∩ H ⁻¹' {0})
  let SR : Set ℝ := {1} ∪ (Set.Icc t 1 ∩ H ⁻¹' {0})
  have hSL_ne : SL.Nonempty := ⟨0, Or.inl rfl⟩
  have hSR_ne : SR.Nonempty := ⟨1, Or.inl rfl⟩
  have hSL_bdd : BddAbove SL := ⟨t, by rintro s (rfl | ⟨hs, _⟩); exacts [ht0.le, hs.2]⟩
  have hSR_bdd : BddBelow SR := ⟨t, by rintro s (rfl | ⟨hs, _⟩); exacts [ht1.le, hs.1]⟩
  have hSL_closed : IsClosed SL := isClosed_singleton.union <|
    (hH_cont.mono (Set.Icc_subset_Icc_right ht1.le)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hSR_closed : IsClosed SR := isClosed_singleton.union <|
    (hH_cont.mono (Set.Icc_subset_Icc_left ht0.le)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  let a : ℝ := sSup SL
  let b : ℝ := sInf SR
  have ha_mem : a ∈ SL := hSL_closed.csSup_mem hSL_ne hSL_bdd
  have hb_mem : b ∈ SR := hSR_closed.csInf_mem hSR_ne hSR_bdd
  have ha0 : 0 ≤ a := le_csSup hSL_bdd (Or.inl rfl)
  have hb1 : b ≤ 1 := csInf_le hSR_bdd (Or.inl rfl)
  have ha_le_t : a ≤ t := csSup_le hSL_ne fun s hs ↦ by
    rcases hs with rfl | ⟨hs, _⟩; exacts [ht0.le, hs.2]
  have ht_le_b : t ≤ b := le_csInf hSR_ne fun s hs ↦ by
    rcases hs with rfl | ⟨hs, _⟩; exacts [ht1.le, hs.1]
  have hat : a < t := lt_of_le_of_ne ha_le_t fun h ↦ by
    rw [h] at ha_mem
    rcases ha_mem with h0 | ⟨_, h0⟩; exacts [ht0.ne' h0, hHt_pos.ne' h0]
  have htb : t < b := lt_of_le_of_ne ht_le_b fun h ↦ by
    rw [← h] at hb_mem
    rcases hb_mem with h1 | ⟨_, h0⟩; exacts [ht1.ne h1, hHt_pos.ne' h0]
  have hab : a < b := hat.trans htb
  have h_nz_open : ∀ s ∈ Set.Ioo a b, f s ≠ 0 := by
    intro s hs hfs
    have hHs : H s = 0 := by simp [H, hfs]
    rcases le_or_gt s t with hst | hts
    · exact hs.1.not_ge (le_csSup hSL_bdd (Or.inr ⟨⟨ha0.trans hs.1.le, hst⟩, hHs⟩))
    · exact hs.2.not_ge (csInf_le hSR_bdd (Or.inr ⟨⟨hts.le, hs.2.le.trans hb1⟩, hHs⟩))
  have h_lim := limit_subinterval_rpow_bound ha0 hb1 hat htb hH_cont fun ε hε ↦ by
    have hε1 : ε < t - a := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < b - t := lt_of_lt_of_le hε.2 (min_le_right _ _)
    exact norm_sq_le_exp_mul_rpow_on_subinterval hM₀ hM₁ hM₂
      (by linarith [hε.1]) (by linarith [hε.1]) ⟨by linarith, by linarith⟩
      hf_deriv hD_deriv hA_anti h_eq hG h_comm
      fun s hs ↦ h_nz_open s ⟨by linarith [hs.1, hε.1], by linarith [hs.2, hε.1]⟩
  have ha_eq : a = 0 := by
    rcases ha_mem with h0 | ⟨_, hHa0⟩
    · exact h0
    · exfalso
      have hp : 0 < (b - t) / (b - a) := div_pos (sub_pos.mpr htb) (sub_pos.mpr hab)
      have hHa0' : ‖f a‖ ^ 2 = 0 := hHa0
      rw [hHa0', Real.zero_rpow hp.ne', mul_zero, zero_mul] at h_lim
      exact hHt_pos.not_ge h_lim
  have hb_eq : b = 1 := by
    rcases hb_mem with h1 | ⟨_, hHb0⟩
    · exact h1
    · exfalso
      have hp : 0 < (t - a) / (b - a) := div_pos (sub_pos.mpr hat) (sub_pos.mpr hab)
      have hHb0' : ‖f b‖ ^ 2 = 0 := hHb0
      rw [hHb0', Real.zero_rpow hp.ne', mul_zero] at h_lim
      exact hHt_pos.not_ge h_lim
  rw [ha_eq, hb_eq] at h_lim
  simpa only [sub_zero, div_one] using h_lim

/-- Zero-source specialization (`G = 0`, `M₂ = 0`) of `norm_sq_le_exp_mul_rpow_of_deriv`. -/
theorem norm_sq_le_exp_mul_rpow_of_deriv_zero_source {f f' Sf Af Stf : ℝ → E} {M₀ M₁ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hH_cont : ContinuousOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 1))
    (hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hD_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ⟪Sf s, f s⟫) (⟪Stf t, f t⟫ + 2 * ⟪Sf t, f' t⟫) t)
    (hA_anti : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ⟪f t, Af t⟫ = 0)
    (h_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖f' t - Af t - Sf t‖ ≤ M₁ * ‖f t‖)
    (h_comm : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -M₀ * ‖f t‖ ^ 2 ≤ ⟪Stf t, f t⟫ + 2 * ⟪Sf t, Af t⟫) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖f t‖ ^ 2 ≤ Real.exp (M₀ + M₁ + M₁ ^ 2) *
        (‖f 0‖ ^ 2) ^ (1 - t) * (‖f 1‖ ^ 2) ^ t := by
  have h := norm_sq_le_exp_mul_rpow_of_deriv (G := fun _ ↦ (0 : E)) (M₂ := 0)
    hM₀ hM₁ le_rfl hH_cont hf_deriv hD_deriv hA_anti
    (fun t ht ↦ by simpa using h_eq t ht) (fun t _ ↦ by simp) h_comm
  simpa only [add_zero, zero_pow two_ne_zero] using h

/-- Endpoint unique continuation corollary: under the hypotheses of
`norm_sq_le_exp_mul_rpow_of_deriv`, if `f` vanishes at either endpoint `0` or `1`, then `f`
vanishes identically on `[0, 1]`. -/
theorem eq_zero_on_Icc_of_eq_zero_endpoints {f f' Sf Af Stf G : ℝ → E} {M₀ M₁ M₂ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hH_cont : ContinuousOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 1))
    (hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hD_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ⟪Sf s, f s⟫) (⟪Stf t, f t⟫ + 2 * ⟪Sf t, f' t⟫) t)
    (hA_anti : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ⟪f t, Af t⟫ = 0)
    (h_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖f' t - Af t - Sf t‖ ≤ M₁ * ‖f t‖ + ‖G t‖)
    (hG : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖G t‖ ≤ M₂ * ‖f t‖)
    (h_comm : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -M₀ * ‖f t‖ ^ 2 ≤ ⟪Stf t, f t⟫ + 2 * ⟪Sf t, Af t⟫)
    (h_end : f 0 = 0 ∨ f 1 = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
  have hbound := norm_sq_le_exp_mul_rpow_of_deriv hM₀ hM₁ hM₂ hH_cont hf_deriv hD_deriv
    hA_anti h_eq hG h_comm
  have h_open : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖f s‖ ^ 2 = 0 := by
    intro s hs
    have hle := hbound s ⟨hs.1.le, hs.2.le⟩
    have hzero : Real.exp (M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2) *
        (‖f 0‖ ^ 2) ^ (1 - s) * (‖f 1‖ ^ 2) ^ s = 0 := by
      rcases h_end with h0 | h1
      · rw [h0, norm_zero, zero_pow two_ne_zero, Real.zero_rpow (sub_pos.mpr hs.2).ne',
          mul_zero, zero_mul]
      · rw [h1, norm_zero, zero_pow two_ne_zero, Real.zero_rpow hs.1.ne', mul_zero]
    exact le_antisymm (hzero ▸ hle) (sq_nonneg _)
  have hZ_closed : IsClosed (Set.Icc (0 : ℝ) 1 ∩ (fun s ↦ ‖f s‖ ^ 2) ⁻¹' {0}) :=
    hH_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 ∩ (fun s ↦ ‖f s‖ ^ 2) ⁻¹' {0} :=
    fun s hs ↦ ⟨⟨hs.1.le, hs.2.le⟩, h_open s hs⟩
  have hcl : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 ∩ (fun s ↦ ‖f s‖ ^ 2) ⁻¹' {0} := by
    simpa only [closure_Ioo zero_ne_one] using closure_minimal hsub hZ_closed
  intro t ht
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hcl ht).2)

end Unbundled

section BundledCLM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bundled `ContinuousLinearMap` form of the Escauriaza--Kenig--Ponce--Vega logarithmic convexity
inequality for time-dependent symmetric `S` and antisymmetric `A` with commutator lower bound
`-M₀ * ‖f t‖ ^ 2 ≤ ⟪(S_t t + (S t).comp (A t) - (A t).comp (S t)) (f t), f t⟫`. -/
theorem norm_sq_le_exp_mul_rpow_of_symmetric_antisymmetric
    {S S_t A : ℝ → E →L[ℝ] E} {f f' G : ℝ → E} {M₀ M₁ M₂ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hS_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt S (S_t t) t)
    (hS_symm : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : E, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hA_anti : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : E, ⟪A t x, y⟫ = -⟪x, A t y⟫)
    (h_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖f' t - A t (f t) - S t (f t)‖ ≤ M₁ * ‖f t‖ + ‖G t‖)
    (hG : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖G t‖ ≤ M₂ * ‖f t‖)
    (h_comm : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -M₀ * ‖f t‖ ^ 2 ≤ ⟪(S_t t + (S t).comp (A t) - (A t).comp (S t)) (f t), f t⟫) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖f t‖ ^ 2 ≤ Real.exp (M₀ + M₁ + M₂ + M₁ ^ 2 + M₂ ^ 2) *
        (‖f 0‖ ^ 2) ^ (1 - t) * (‖f 1‖ ^ 2) ^ t := by
  refine norm_sq_le_exp_mul_rpow_of_deriv
    (Sf := fun t ↦ S t (f t)) (Af := fun t ↦ A t (f t)) (Stf := fun t ↦ S_t t (f t))
    hM₀ hM₁ hM₂ (hf_cont.norm.pow 2) hf_deriv ?_ ?_ h_eq hG ?_
  · intro t ht
    have hD := ((hS_deriv t ht).clm_apply (hf_deriv t ht)).inner ℝ (hf_deriv t ht)
    have hval : ⟪S t (f t), f' t⟫ + ⟪S_t t (f t) + S t (f' t), f t⟫ =
        ⟪S_t t (f t), f t⟫ + 2 * ⟪S t (f t), f' t⟫ := by
      rw [inner_add_left, hS_symm t ht (f' t) (f t), real_inner_comm (S t (f t)) (f' t)]; ring
    rwa [hval] at hD
  · intro t ht
    have h1 := hA_anti t ht (f t) (f t)
    rw [real_inner_comm (f t) (A t (f t))] at h1
    linarith
  · intro t ht
    have h_id : ⟪(S_t t + (S t).comp (A t) - (A t).comp (S t)) (f t), f t⟫ =
        ⟪S_t t (f t), f t⟫ + 2 * ⟪S t (f t), A t (f t)⟫ := by
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, inner_sub_left,
        inner_add_left]
      rw [hS_symm t ht (A t (f t)) (f t), real_inner_comm (S t (f t)) (A t (f t)),
        hA_anti t ht (S t (f t)) (f t)]
      ring
    rw [← h_id]
    exact h_comm t ht

end BundledCLM

section Witnesses

/-- Positive exact-equality witness on `ℝ`: for every `c : ℝ`, `t ↦ Real.exp (c * t)` satisfies
the hypotheses of `norm_sq_le_exp_mul_rpow_of_symmetric_antisymmetric` with `M₀ = M₁ = M₂ = 0`
and attains exact logarithmic-convexity equality on `[0, 1]`. -/
theorem witness_logConvexity_exp (c : ℝ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Real.exp (c * t)‖ ^ 2 =
        Real.exp (0 + 0 + 0 + 0 ^ 2 + 0 ^ 2) *
          (‖Real.exp (c * 0)‖ ^ 2) ^ (1 - t) * (‖Real.exp (c * 1)‖ ^ 2) ^ t := by
  let S : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ c • ContinuousLinearMap.id ℝ ℝ
  let S_t : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
  let A : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
  let f : ℝ → ℝ := fun t ↦ Real.exp (c * t)
  let f' : ℝ → ℝ := fun t ↦ c * Real.exp (c * t)
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖f t‖ ^ 2 ≤ Real.exp (0 + 0 + 0 + 0 ^ 2 + 0 ^ 2) *
        (‖f 0‖ ^ 2) ^ (1 - t) * (‖f 1‖ ^ 2) ^ t := by
    refine norm_sq_le_exp_mul_rpow_of_symmetric_antisymmetric (S := S) (S_t := S_t) (A := A)
      (f := f) (f' := f') (G := fun _ ↦ 0) le_rfl le_rfl le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · intro t _
      have hmul : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      simpa [f, f', mul_comm] using hmul.exp
    · intro t _; exact hasDerivAt_const t (c • ContinuousLinearMap.id ℝ ℝ)
    · intro _ _ x y
      simp only [S, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
    · intro _ _ x y; simp [A]
    · intro t _; simp [f, f', S, A]
    · intro _ _; simp
    · intro t _; simp [S_t, A, S]
  intro t ht
  refine le_antisymm (hle t ht) ?_
  have hpos : ∀ s : ℝ, ‖Real.exp (c * s)‖ ^ 2 = Real.exp (2 * (c * s)) := fun s ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]; push_cast; rfl
  rw [hpos t, hpos 0, hpos 1]
  simp only [add_zero, zero_pow two_ne_zero, Real.exp_zero, one_mul, mul_zero, mul_one,
    Real.one_rpow, ← Real.exp_mul]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- Sharpness witness on `ℝ`: `f t = Real.exp (-(t - 1 / 2) ^ 2)` satisfies the symmetric-operator
EKPV hypotheses with `M₀ = 2`, `M₁ = 0`, `M₂ = 0`, whereas pure logarithmic convexity without the
commutator term fails strictly at `t = 1 / 2`. -/
theorem witness_logConvexity_sharp :
    let f : ℝ → ℝ := fun t ↦ Real.exp (-(t - 1 / 2) ^ 2)
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖f t‖ ^ 2 ≤ Real.exp 2 * (‖f 0‖ ^ 2) ^ (1 - t) * (‖f 1‖ ^ 2) ^ t) ∧
    ¬ (‖f (1 / 2)‖ ^ 2 ≤
        (‖f 0‖ ^ 2) ^ (1 - (1 / 2 : ℝ)) * (‖f 1‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  intro f
  let S : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ (-2 * (t - 1 / 2)) • ContinuousLinearMap.id ℝ ℝ
  let S_t : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let A : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
  let f' : ℝ → ℝ := fun t ↦ -2 * (t - 1 / 2) * f t
  refine ⟨?_, ?_⟩
  · have hbound := norm_sq_le_exp_mul_rpow_of_symmetric_antisymmetric
      (S := S) (S_t := S_t) (A := A) (f := f) (f' := f') (G := fun _ ↦ 0)
      (M₀ := 2) (M₁ := 0) (M₂ := 0) (by norm_num) le_rfl le_rfl
      (Real.continuous_exp.comp (((continuous_id.sub continuous_const).pow 2).neg)).continuousOn
      (fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
        have hpoly : HasDerivAt (fun s : ℝ ↦ -(s - 1 / 2) ^ 2) (-2 * (t - 1 / 2)) t := by
          convert (h1.pow 2).neg using 1; ring
        simpa [f, f', mul_comm] using hpoly.exp)
      (fun t _ ↦ (show HasDerivAt (fun s : ℝ ↦ -2 * (s - 1 / 2)) (-2 : ℝ) t by
        simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul (-2 : ℝ)).smul_const _)
      (fun _ _ _ _ ↦ by
        simp only [S, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real])
      (fun _ _ _ _ ↦ by simp [A]) (fun _ _ ↦ by simp [f', S, A]) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by
        simp only [S_t, S, A, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
          add_zero, sub_zero, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, le_refl])
    simpa only [add_zero, zero_pow two_ne_zero] using hbound
  · intro hle
    have hf_half : ‖f (1 / 2)‖ ^ 2 = 1 := by simp [f]
    have hf_end : ∀ s : ℝ, s = 0 ∨ s = 1 → ‖f s‖ ^ 2 = Real.exp (-1 / 2) := by
      rintro s (rfl | rfl) <;>
        · simp only [f, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
          congr 1; norm_num
    rw [hf_half, hf_end 0 (.inl rfl), hf_end 1 (.inr rfl), ← Real.exp_mul, ← Real.exp_mul,
      ← Real.exp_add] at hle
    have hlt : Real.exp (-1 / 2 * (1 - (1 / 2 : ℝ)) + -1 / 2 * (1 / 2 : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

end Witnesses

end InnerProductSpace
