module

public import PaperLib.MeasureTheory.Function.VariableExponent.LogHolder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# McShane–Whitney Global $\mathcal{P}^{\log}$ Extension

This module establishes the global $\log$-Hölder extension theorem for variable exponents in the
class $\mathcal{P}^{\log}(\Omega)$ on arbitrary nonempty subsets `Ω ⊆ E` of a normed additive
commutative group `E`.

Specifically, it proves:
1. **Logarithmic decay weight**: `z ↦ c / Real.log (Real.exp 1 + ‖z‖)` (`0 ≤ c`) is locally
   $\log$-Hölder continuous on `Set.univ` with constant `2 * c`.
2. **McShane–Whitney infimal-convolution extension**: for any nonempty subset `Ω ⊆ E` and locally
   $\log$-Hölder function `α : E → ℝ` on `Ω` with constant `c`, the infimal convolution
   `β(z) = ⨅ x : Ω, (α x + ω (dist z x))` with modulus `ω(t) = c / Real.log (Real.exp 1 + t⁻¹)`
   (`t > 0`) agrees with `α` on `Ω` and is locally $\log$-Hölder continuous on `Set.univ` with the
   same constant `c`.
3. **Global $\mathcal{P}^{\log}$ extension theorem**: every bounded exponent
   `p ∈ \mathcal{P}^{\log}(Ω)` on a nonempty subset `Ω ⊆ E` with `1 ≤ pMinus ≤ p ≤ pPlus` on `Ω`
   extends to `pExt ∈ \mathcal{P}^{\log}(E)` agreeing with `p` on `Ω`, satisfying
   `pMinus ≤ pExt z ≤ pPlus` everywhere on `E`, with reciprocal decay limit clamped to
   `max pPlus⁻¹ (min pMinus⁻¹ p_inf_inv)` and $\log$-Hölder constant `2 * c`.

## Main declarations

* `MeasureTheory.isLogHolderOnWith_decay_weight`: local $\log$-Hölder continuity of the decay
  profile `z ↦ c / Real.log (Real.exp 1 + ‖z‖)` with constant `2 * c`.
* `MeasureTheory.isLogHolderOnWith_inf_dist_modulus`: McShane–Whitney infimal-convolution
  extension preserving the exact local $\log$-Hölder constant `c`.
* `MeasureTheory.exists_memPLogOnWith_univ_extension`: quantitative global
  $\mathcal{P}^{\log}(E)$ extension preserving two-sided bounds `1 ≤ pMinus ≤ pExt ≤ pPlus`.
* `MeasureTheory.exists_memPLog_extension_of_memPLogOn`: qualitative global
  $\mathcal{P}^{\log}(E)$ extension from nonempty subsets `Ω ⊆ E`.

## References

* L. Diening, P. Harjulehto, P. Hästö, M. Růžička, *Lebesgue and Sobolev Spaces with Variable
  Exponents*, Lecture Notes in Mathematics 2017, Springer, 2011, Section 4.1
* E. J. McShane, *Extension of range of functions*, Bull. Amer. Math. Soc. **40** (1934),
  837–842.
* H. Whitney, *Analytic extensions of differentiable functions defined in closed sets*, Trans.
  Amer. Math. Soc. **36** (1934), 63–89.
-/

public noncomputable section

open Filter Metric Set Topology

namespace MeasureTheory

section PLogExtension

private lemma one_le_log_exp_one_add {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ Real.log (Real.exp 1 + t) := by
  simpa only [Real.log_exp] using
    Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_pos (1 : ℝ)])

private lemma log_exp_one_add_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < Real.log (Real.exp 1 + t) :=
  zero_lt_one.trans_le (one_le_log_exp_one_add ht)

private lemma abs_max_sub_max_le (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_sub_le_iff]
  constructor
  · rcases le_total a₁ b₁ with h | h
    · rw [max_eq_right h]
      exact (sub_le_sub_left (le_max_right a₂ b₂) b₁).trans
        ((le_abs_self (b₁ - b₂)).trans (le_max_right |a₁ - a₂| |b₁ - b₂|))
    · rw [max_eq_left h]
      exact (sub_le_sub_left (le_max_left a₂ b₂) a₁).trans
        ((le_abs_self (a₁ - a₂)).trans (le_max_left |a₁ - a₂| |b₁ - b₂|))
  · rcases le_total a₂ b₂ with h | h
    · rw [max_eq_right h]
      exact (sub_le_sub_left (le_max_right a₁ b₁) b₂).trans
        ((le_abs_self (b₂ - b₁)).trans
          ((abs_sub_comm b₂ b₁).le.trans (le_max_right |a₁ - a₂| |b₁ - b₂|)))
    · rw [max_eq_left h]
      exact (sub_le_sub_left (le_max_left a₁ b₁) a₂).trans
        ((le_abs_self (a₂ - a₁)).trans
          ((abs_sub_comm a₂ a₁).le.trans (le_max_left |a₁ - a₂| |b₁ - b₂|)))

private lemma abs_min_sub_min_le (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_sub_le_iff]
  constructor
  · rcases le_total a₂ b₂ with h | h
    · rw [min_eq_left h]
      exact (sub_le_sub_right (min_le_left a₁ b₁) a₂).trans
        ((le_abs_self (a₁ - a₂)).trans (le_max_left |a₁ - a₂| |b₁ - b₂|))
    · rw [min_eq_right h]
      exact (sub_le_sub_right (min_le_right a₁ b₁) b₂).trans
        ((le_abs_self (b₁ - b₂)).trans (le_max_right |a₁ - a₂| |b₁ - b₂|))
  · rcases le_total a₁ b₁ with h | h
    · rw [min_eq_left h]
      exact (sub_le_sub_right (min_le_left a₂ b₂) a₁).trans
        ((le_abs_self (a₂ - a₁)).trans
          ((abs_sub_comm a₂ a₁).le.trans (le_max_left |a₁ - a₂| |b₁ - b₂|)))
    · rw [min_eq_right h]
      exact (sub_le_sub_right (min_le_right a₂ b₂) b₁).trans
        ((le_abs_self (b₂ - b₁)).trans
          ((abs_sub_comm b₂ b₁).le.trans (le_max_right |a₁ - a₂| |b₁ - b₂|)))

/-- The logarithmic decay weight `z ↦ c / Real.log (Real.exp 1 + ‖z‖)` (`0 ≤ c`) is locally
$\log$-Hölder continuous on `Set.univ` with constant `2 * c`. -/
theorem isLogHolderOnWith_decay_weight {E : Type*} [SeminormedAddCommGroup E]
    {c : ℝ} (hc : 0 ≤ c) :
    IsLogHolderOnWith (fun z : E ↦ c / Real.log (Real.exp 1 + ‖z‖)) Set.univ (2 * c) := by
  rw [isLogHolderOnWith_iff]
  refine ⟨by positivity, fun z _ w _ ↦ ?_⟩
  let ψ : E → ℝ := fun x ↦ c / Real.log (Real.exp 1 + ‖x‖)
  change |ψ z - ψ w| ≤ (2 * c) / Real.log (Real.exp 1 + (dist z w)⁻¹)
  have hlog_d_pos : 0 < Real.log (Real.exp 1 + (dist z w)⁻¹) :=
    log_exp_one_add_pos (inv_nonneg.2 dist_nonneg)
  rcases eq_or_ne (dist z w) 0 with hd0 | hd_ne
  · have hnorm_eq : ‖z‖ = ‖w‖ := by
      have h := abs_norm_sub_norm_le z w
      rw [← dist_eq_norm, hd0] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    simp only [ψ, hnorm_eq, sub_self, abs_zero]
    exact div_nonneg (by positivity) hlog_d_pos.le
  have hd_pos : 0 < dist z w := lt_of_le_of_ne dist_nonneg (Ne.symm hd_ne)
  rcases lt_or_ge (dist z w) 1 with hd_lt1 | hd_ge1
  · -- Small distance `0 < dist z w < 1`: `1 / log(e + t)` is `(1 / e)`-Lipschitz on `[0, ∞)`.
    have hinv_diff : |1 / Real.log (Real.exp 1 + ‖z‖) - 1 / Real.log (Real.exp 1 + ‖w‖)| ≤
        dist z w / Real.exp 1 := by
      have hlip_nonneg : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          1 / Real.log (Real.exp 1 + a) - 1 / Real.log (Real.exp 1 + b) ≤
            (b - a) / Real.exp 1 := by
        intro a b ha hab
        have hla : 1 ≤ Real.log (Real.exp 1 + a) := one_le_log_exp_one_add ha
        have hlb : 1 ≤ Real.log (Real.exp 1 + b) := one_le_log_exp_one_add (ha.trans hab)
        have hpa : 0 < Real.exp 1 + a := by linarith [Real.exp_pos (1 : ℝ)]
        have hpb : 0 < Real.exp 1 + b := by linarith [Real.exp_pos (1 : ℝ)]
        have hlog_sub : Real.log (Real.exp 1 + b) - Real.log (Real.exp 1 + a) ≤
            (b - a) / Real.exp 1 := by
          rw [← Real.log_div hpb.ne' hpa.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos hpb hpa)
          have h2 : (Real.exp 1 + b) / (Real.exp 1 + a) - 1 = (b - a) / (Real.exp 1 + a) := by
            field_simp [hpa.ne']; ring
          rw [h2] at h1
          exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.2 hab) (Real.exp_pos 1)
            (by linarith))
        have hprod : 1 ≤ Real.log (Real.exp 1 + a) * Real.log (Real.exp 1 + b) :=
          one_le_mul_of_one_le_of_one_le hla hlb
        rw [div_sub_div _ _ (zero_lt_one.trans_le hla).ne' (zero_lt_one.trans_le hlb).ne',
          one_mul, mul_one]
        exact (div_le_self (sub_nonneg.2 (Real.log_le_log hpa (by linarith))) hprod).trans
          hlog_sub
      rcases le_total ‖z‖ ‖w‖ with hzw | hwz
      · have hnonneg : 0 ≤ 1 / Real.log (Real.exp 1 + ‖z‖) -
            1 / Real.log (Real.exp 1 + ‖w‖) :=
          sub_nonneg.2 (one_div_le_one_div_of_le (log_exp_one_add_pos (norm_nonneg z))
            (Real.log_le_log (by linarith [Real.exp_pos (1 : ℝ), norm_nonneg z]) (by linarith)))
        rw [abs_of_nonneg hnonneg]
        exact (hlip_nonneg (norm_nonneg z) hzw).trans
          (div_le_div_of_nonneg_right ((le_abs_self _).trans
            (abs_sub_comm ‖z‖ ‖w‖ ▸ dist_eq_norm z w ▸ abs_norm_sub_norm_le z w))
            (Real.exp_pos 1).le)
      · have hnonneg : 0 ≤ 1 / Real.log (Real.exp 1 + ‖w‖) -
            1 / Real.log (Real.exp 1 + ‖z‖) :=
          sub_nonneg.2 (one_div_le_one_div_of_le (log_exp_one_add_pos (norm_nonneg w))
            (Real.log_le_log (by linarith [Real.exp_pos (1 : ℝ), norm_nonneg w]) (by linarith)))
        rw [abs_sub_comm, abs_of_nonneg hnonneg]
        exact (hlip_nonneg (norm_nonneg w) hwz).trans
          (div_le_div_of_nonneg_right ((le_abs_self _).trans
            (dist_eq_norm z w ▸ abs_norm_sub_norm_le z w)) (Real.exp_pos 1).le)
    have hψ_sub : |ψ z - ψ w| ≤ c * (dist z w / Real.exp 1) := by
      have heq : ψ z - ψ w =
          c * (1 / Real.log (Real.exp 1 + ‖z‖) - 1 / Real.log (Real.exp 1 + ‖w‖)) := by
        dsimp [ψ]; ring
      rw [heq, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hinv_diff hc
    -- For `u = (dist z w)⁻¹ > 1`, `log(e + u) ≤ e + u - 1 ≤ e * u`.
    have hu_gt1 : 1 < (dist z w)⁻¹ := (one_lt_inv₀ hd_pos).2 hd_lt1
    have he_gt1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hlog_le : Real.log (Real.exp 1 + (dist z w)⁻¹) ≤ Real.exp 1 * (dist z w)⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos
        (by positivity : 0 < Real.exp 1 + (dist z w)⁻¹)
      nlinarith
    have hsmall : dist z w / Real.exp 1 ≤ 2 / Real.log (Real.exp 1 + (dist z w)⁻¹) := by
      rw [le_div_iff₀ hlog_d_pos]
      have hmul : (dist z w / Real.exp 1) * Real.log (Real.exp 1 + (dist z w)⁻¹) ≤ 1 := by
        calc (dist z w / Real.exp 1) * Real.log (Real.exp 1 + (dist z w)⁻¹)
            ≤ (dist z w / Real.exp 1) * (Real.exp 1 * (dist z w)⁻¹) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = 1 := by field_simp [(Real.exp_pos 1).ne', hd_pos.ne']
      linarith
    exact hψ_sub.trans ((mul_le_mul_of_nonneg_left hsmall hc).trans_eq (by ring))
  · -- Large distance `dist z w ≥ 1`: `0 ≤ ψ ≤ c` and `log(e + (dist z w)⁻¹) ≤ 2`.
    have hψz0 : 0 ≤ ψ z := div_nonneg hc (log_exp_one_add_pos (norm_nonneg z)).le
    have hψw0 : 0 ≤ ψ w := div_nonneg hc (log_exp_one_add_pos (norm_nonneg w)).le
    have hψz_le : ψ z ≤ c := div_le_self hc (one_le_log_exp_one_add (norm_nonneg z))
    have hψw_le : ψ w ≤ c := div_le_self hc (one_le_log_exp_one_add (norm_nonneg w))
    have habs_le : |ψ z - ψ w| ≤ c := by rw [abs_sub_le_iff]; constructor <;> linarith
    have hinv_le1 : (dist z w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge1
    have hlog_le2 : Real.log (Real.exp 1 + (dist z w)⁻¹) ≤ 2 := by
      have h1 : Real.exp 1 + (dist z w)⁻¹ ≤ Real.exp 1 + 1 := by linarith
      have h2 : Real.log (Real.exp 1 + 1) = 1 + Real.log (1 + (Real.exp 1)⁻¹) := by
        have heq : Real.exp 1 + 1 = Real.exp 1 * (1 + (Real.exp 1)⁻¹) := by
          field_simp [(Real.exp_pos 1).ne']
        rw [heq, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have h3 : Real.log (1 + (Real.exp 1)⁻¹) ≤ (Real.exp 1)⁻¹ := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (Real.exp 1)⁻¹)]
      have h4 : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
      linarith [Real.log_le_log (by positivity) h1]
    refine habs_le.trans ?_
    rw [le_div_iff₀ hlog_d_pos]
    nlinarith

private lemma monotoneOn_mul_log_exp_add_inv :
    MonotoneOn (fun u : ℝ ↦ u * Real.log (Real.exp 1 + u⁻¹)) (Set.Ioi 0) := by
  let φ : ℝ → ℝ := fun u ↦ u * Real.log (Real.exp 1 + u⁻¹)
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt φ (Real.log (Real.exp 1 + u⁻¹) - (Real.exp 1 * u + 1)⁻¹) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp 1 + x⁻¹) (-(u ^ 2)⁻¹) u :=
      (hasDerivAt_inv hu_pos.ne').const_add (Real.exp 1)
    have hpe : 0 < Real.exp 1 + u⁻¹ := by positivity
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.exp 1 + x⁻¹))
        (-(u ^ 2)⁻¹ / (Real.exp 1 + u⁻¹)) u := h1.log hpe.ne'
    have h3 := (hasDerivAt_id' u).mul h2
    convert h3 using 1
    have hpe' : Real.exp 1 * u + 1 ≠ 0 := by positivity
    simp only [one_mul]
    field_simp [hu_pos.ne', hpe.ne', hpe']
    ring
  have hcont : ContinuousOn φ (Set.Ioi 0) := fun u hu ↦
    (hderiv u hu).continuousAt.continuousWithinAt
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0 : ℝ)) hcont
    (fun (u : ℝ) hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt)
    (fun (u : ℝ) hu ↦ ?_)
  have hu_pos : 0 < u := interior_subset hu
  have hlog : 1 ≤ Real.log (Real.exp 1 + u⁻¹) := one_le_log_exp_one_add (inv_nonneg.2 hu_pos.le)
  have hinv : (Real.exp 1 * u + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [mul_pos (Real.exp_pos 1) hu_pos])
  linarith

/-- McShane–Whitney infimal-convolution extension of a locally $\log$-Hölder continuous function
from a nonempty subset `Ω ⊆ E` to all of `E`, preserving the exact $\log$-Hölder constant `c`. -/
theorem isLogHolderOnWith_inf_dist_modulus {E : Type*} [MetricSpace E]
    {α : E → ℝ} {Ω : Set E} {c : ℝ} (hΩ : Ω.Nonempty) (hα : IsLogHolderOnWith α Ω c) :
    let ω : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else c / Real.log (Real.exp 1 + t⁻¹)
    let β : E → ℝ := fun z ↦ ⨅ x : Ω, (α x + ω (dist z x))
    Set.EqOn β α Ω ∧ IsLogHolderOnWith β Set.univ c := by
  intro ω β
  have hc : 0 ≤ c := hα.nonneg
  have : Nonempty Ω := hΩ.to_subtype
  have hω_zero : ω 0 = 0 := by simp [ω]
  have hω_nonneg : ∀ t : ℝ, 0 ≤ ω t := fun t ↦ by
    dsimp [ω]; split_ifs with ht
    · exact le_rfl
    · exact div_nonneg hc (log_exp_one_add_pos (inv_nonneg.2 (not_le.1 ht).le)).le
  have hω_mono : Monotone ω := by
    intro t₁ t₂ ht
    dsimp [ω]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact div_nonneg hc (log_exp_one_add_pos (inv_nonneg.2 (not_le.1 h₂).le)).le
    · linarith
    · have ht₁ : 0 < t₁ := not_le.1 h₁
      have ht₂ : 0 < t₂ := not_le.1 h₂
      have hinv : t₂⁻¹ ≤ t₁⁻¹ := (inv_le_inv₀ ht₂ ht₁).2 ht
      exact div_le_div_of_nonneg_left hc (log_exp_one_add_pos (inv_nonneg.2 ht₂.le))
        (Real.log_le_log (by positivity) (by linarith))
  have hω_subadd : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → ω (u + v) ≤ ω u + ω v := by
    intro u v hu hv
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp [hω_zero]
    rcases eq_or_lt_of_le hv with rfl | hv_pos
    · simp [hω_zero]
    have huv_pos : 0 < u + v := add_pos hu_pos hv_pos
    have hslope : ∀ {s t : ℝ}, 0 < s → s ≤ t → s * ω t ≤ t * ω s := by
      intro s t hs hst
      have ht : 0 < t := hs.trans_le hst
      have hφ := monotoneOn_mul_log_exp_add_inv hs ht hst
      have hls : 0 < Real.log (Real.exp 1 + s⁻¹) := log_exp_one_add_pos (inv_nonneg.2 hs.le)
      have hlt : 0 < Real.log (Real.exp 1 + t⁻¹) := log_exp_one_add_pos (inv_nonneg.2 ht.le)
      have hωs : ω s = c / Real.log (Real.exp 1 + s⁻¹) :=
        ite_eq_right_iff.mpr fun h ↦ (not_le.2 hs h).elim
      have hωt : ω t = c / Real.log (Real.exp 1 + t⁻¹) :=
        ite_eq_right_iff.mpr fun h ↦ (not_le.2 ht h).elim
      rw [hωs, hωt, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hls, div_mul_eq_mul_div,
        div_le_iff₀ hlt]
      calc s * c * Real.log (Real.exp 1 + s⁻¹)
          = c * (s * Real.log (Real.exp 1 + s⁻¹)) := by ring
        _ ≤ c * (t * Real.log (Real.exp 1 + t⁻¹)) := mul_le_mul_of_nonneg_left hφ hc
        _ = t * c * Real.log (Real.exp 1 + t⁻¹) := by ring
    have h1 := hslope hu_pos (by linarith : u ≤ u + v)
    have h2 := hslope hv_pos (by linarith : v ≤ u + v)
    have hsum : (u + v) * ω (u + v) ≤ (u + v) * (ω u + ω v) := by linarith
    exact le_of_mul_le_mul_left hsum huv_pos
  have hα_ω : ∀ x y : Ω, |α x - α y| ≤ ω (dist (x : E) y) := by
    intro x y
    rcases eq_or_ne (x : E) y with hxy | hne
    · simp [hxy, hω_zero]
    · have hd : 0 < dist (x : E) y := dist_pos.2 hne
      rw [show ω (dist (x : E) y) = c / Real.log (Real.exp 1 + (dist (x : E) y)⁻¹) from
        ite_eq_right_iff.mpr fun h ↦ (not_le.2 hd h).elim]
      exact hα.abs_sub_le x.2 y.2
  have hbdd : ∀ z : E, BddBelow (Set.range fun x : Ω ↦ α x + ω (dist z x)) := by
    intro z
    obtain ⟨x₀⟩ := ‹Nonempty Ω›
    refine ⟨α x₀ - ω (dist z x₀), ?_⟩
    rintro _ ⟨x, rfl⟩
    have htri : ω (dist (x : E) x₀) ≤ ω (dist z x) + ω (dist z x₀) := by
      have hd : dist (x : E) x₀ ≤ dist z x + dist z x₀ := by
        rw [dist_comm z x]; exact dist_triangle (x : E) z (x₀ : E)
      exact (hω_mono hd).trans (hω_subadd dist_nonneg dist_nonneg)
    have hosc : α x₀ - α x ≤ ω (dist (x : E) x₀) :=
      (abs_sub_comm (α x) (α x₀) ▸ le_abs_self (α x₀ - α x)).trans (hα_ω x x₀)
    linarith
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · refine (ciInf_le (hbdd z) ⟨z, hz⟩).trans_eq ?_
      simp [hω_zero]
    · refine le_ciInf fun x ↦ ?_
      have hosc : α z - α x ≤ ω (dist (x : E) z) :=
        (abs_sub_comm (α x) (α z) ▸ le_abs_self (α z - α x)).trans (hα_ω x ⟨z, hz⟩)
      rw [dist_comm] at hosc
      linarith
  · rw [isLogHolderOnWith_iff]
    refine ⟨hc, fun z _ w _ ↦ ?_⟩
    have hsub : ∀ u v : E, β u - β v ≤ ω (dist u v) := by
      intro u v
      have hle : β u - ω (dist u v) ≤ β v := by
        refine le_ciInf fun x ↦ sub_le_iff_le_add.2 ((ciInf_le (hbdd u) x).trans ?_)
        have htri : ω (dist u x) ≤ ω (dist u v) + ω (dist v x) :=
          (hω_mono (dist_triangle u v x)).trans (hω_subadd dist_nonneg dist_nonneg)
        linarith
      linarith
    have habs : |β z - β w| ≤ ω (dist z w) :=
      abs_sub_le_iff.2 ⟨hsub z w, dist_comm w z ▸ hsub w z⟩
    refine habs.trans ?_
    dsimp [ω]
    split_ifs with hd
    · exact div_nonneg hc (log_exp_one_add_pos (inv_nonneg.2 dist_nonneg)).le
    · exact le_rfl

/-- **McShane–Whitney global $\mathcal{P}^{\log}$ extension theorem**: every bounded exponent
`p ∈ \mathcal{P}^{\log}(Ω)` on a nonempty subset `Ω ⊆ E` with `1 ≤ pMinus ≤ p ≤ pPlus` on `Ω`
extends to a global exponent `pExt ∈ \mathcal{P}^{\log}(E)` agreeing with `p` on `Ω`, bounded
between `pMinus` and `pPlus` everywhere on `E`, with reciprocal limit clamped to
`max pPlus⁻¹ (min pMinus⁻¹ p_inf_inv)` and $\log$-Hölder constant `2 * c`. -/
theorem exists_memPLogOnWith_univ_extension {E : Type*} [NormedAddCommGroup E]
    {p : E → ℝ} {Ω : Set E} {p_inf_inv c pMinus pPlus : ℝ}
    (hΩ : Ω.Nonempty) (hp : MemPLogOnWith p Ω p_inf_inv c) (hpm : 1 ≤ pMinus)
    (hbdd : ∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) :
    ∃ pExt : E → ℝ, Set.EqOn pExt p Ω ∧
      (∀ z : E, pMinus ≤ pExt z ∧ pExt z ≤ pPlus) ∧
      MemPLogOnWith pExt Set.univ (max pPlus⁻¹ (min pMinus⁻¹ p_inf_inv)) (2 * c) := by
  have hx₀ := hΩ.choose_spec
  have hpm_pos : 0 < pMinus := zero_lt_one.trans_le hpm
  have hpm_le_pP : pMinus ≤ pPlus := (hbdd _ hx₀).1.trans (hbdd _ hx₀).2
  have hpP_pos : 0 < pPlus := hpm_pos.trans_le hpm_le_pP
  have hinv_le : pPlus⁻¹ ≤ pMinus⁻¹ := inv_anti₀ hpm_pos hpm_le_pP
  have hc : 0 ≤ c := hp.nonneg
  let α : E → ℝ := fun x ↦ (p x)⁻¹
  let ω : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else c / Real.log (Real.exp 1 + t⁻¹)
  let β : E → ℝ := fun z ↦ ⨅ x : Ω, (α x + ω (dist z x))
  obtain ⟨hβ_eq, hβ_log⟩ := isLogHolderOnWith_inf_dist_modulus hΩ hp.isLogHolderOnWith
  let ψ : E → ℝ := fun z ↦ c / Real.log (Real.exp 1 + ‖z‖)
  have hψ_nn : ∀ z : E, 0 ≤ ψ z := fun z ↦
    div_nonneg hc (log_exp_one_add_pos (norm_nonneg z)).le
  have hψ_log : IsLogHolderOnWith ψ Set.univ (2 * c) := isLogHolderOnWith_decay_weight hc
  let α₁ : E → ℝ := fun z ↦ max (p_inf_inv - ψ z) (min (p_inf_inv + ψ z) (β z))
  let clamp : ℝ → ℝ := fun t ↦ max pPlus⁻¹ (min pMinus⁻¹ t)
  let αExt : E → ℝ := fun z ↦ clamp (α₁ z)
  let pExt : E → ℝ := fun z ↦ (αExt z)⁻¹
  have hclamp_lip : ∀ s t : ℝ, |clamp s - clamp t| ≤ |s - t| := by
    intro s t
    refine (abs_max_sub_max_le _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_min_sub_min_le _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have hclamp_bounds : ∀ t : ℝ, pPlus⁻¹ ≤ clamp t ∧ clamp t ≤ pMinus⁻¹ := fun t ↦
    ⟨le_max_left _ _, max_le hinv_le (min_le_left _ _)⟩
  have hα₁_eq : Set.EqOn α₁ α Ω := by
    intro x hx
    have hdec := hp.hasLogHolderDecayOnWith.abs_sub_le hx
    rw [abs_sub_le_iff] at hdec
    have hlo : p_inf_inv - ψ x ≤ α x := by linarith [hdec.2]
    have hhi : α x ≤ p_inf_inv + ψ x := by linarith [hdec.1]
    have hβx : β x = α x := hβ_eq hx
    dsimp only [α₁]
    rw [hβx, min_eq_right hhi, max_eq_right hlo]
  have hαExt_eq : Set.EqOn αExt α Ω := by
    intro x hx
    have hpx := hbdd x hx
    have hpx_pos : 0 < p x := hpm_pos.trans_le hpx.1
    have hα_lo : pPlus⁻¹ ≤ α x := inv_anti₀ hpx_pos hpx.2
    have hα_hi : α x ≤ pMinus⁻¹ := inv_anti₀ hpm_pos hpx.1
    dsimp only [αExt, clamp]
    rw [hα₁_eq hx, min_eq_right hα_hi, max_eq_right hα_lo]
  have hpExt_bounds : ∀ z : E, pMinus ≤ pExt z ∧ pExt z ≤ pPlus := by
    intro z
    obtain ⟨hlo, hhi⟩ := hclamp_bounds (α₁ z)
    have hα_pos : 0 < αExt z := (inv_pos.2 hpP_pos).trans_le hlo
    have h1 : pMinus ≤ pExt z := by
      simpa only [pExt, inv_inv] using inv_anti₀ hα_pos hhi
    have h2 : pExt z ≤ pPlus := by
      simpa only [pExt, inv_inv] using inv_anti₀ (inv_pos.2 hpP_pos) hlo
    exact ⟨h1, h2⟩
  have hαExt_log : IsLogHolderOnWith αExt Set.univ (2 * c) := by
    rw [isLogHolderOnWith_iff]
    refine ⟨by positivity, fun z _ w _ ↦ (hclamp_lip (α₁ z) (α₁ w)).trans ?_⟩
    refine (abs_max_sub_max_le _ _ _ _).trans (max_le ?_ ?_)
    · simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using
        hψ_log.abs_sub_le (mem_univ z) (mem_univ w)
    · refine (abs_min_sub_min_le _ _ _ _).trans (max_le ?_ ?_)
      · simpa only [add_sub_add_comm, zero_add, sub_self] using
          hψ_log.abs_sub_le (mem_univ z) (mem_univ w)
      · exact (hβ_log.mono_const (by linarith : c ≤ 2 * c)).abs_sub_le
          (mem_univ z) (mem_univ w)
  have hαExt_decay :
      HasLogHolderDecayOnWith αExt Set.univ (max pPlus⁻¹ (min pMinus⁻¹ p_inf_inv)) (2 * c) := by
    rw [hasLogHolderDecayOnWith_iff]
    refine ⟨by positivity, fun z _ ↦ (hclamp_lip (α₁ z) p_inf_inv).trans ?_⟩
    have hlo : p_inf_inv - ψ z ≤ α₁ z := le_max_left _ _
    have hhi : α₁ z ≤ p_inf_inv + ψ z :=
      max_le (by linarith [hψ_nn z]) (min_le_left _ _)
    have habs : |α₁ z - p_inf_inv| ≤ ψ z := by rw [abs_sub_le_iff]; constructor <;> linarith
    exact habs.trans (div_le_div_of_nonneg_right (by linarith)
      (log_exp_one_add_pos (norm_nonneg z)).le)
  refine ⟨pExt, fun x hx ↦ ?_, hpExt_bounds, ?_⟩
  · dsimp only [pExt]
    rw [hαExt_eq hx]
    exact inv_inv (p x)
  · rw [memPLogOnWith_iff, isGloballyLogHolderOnWith_iff]
    have hpExt_inv : (fun z : E ↦ (pExt z)⁻¹) = αExt := funext fun z ↦ inv_inv (αExt z)
    rw [hpExt_inv]
    exact ⟨fun z _ ↦ hpm.trans (hpExt_bounds z).1, hαExt_log, hαExt_decay⟩

/-- Qualitative $\mathcal{P}^{\log}$ extension from a nonempty subset `Ω ⊆ E` to `E`, preserving
two-sided exponent bounds `1 ≤ pMinus ≤ pExt ≤ pPlus`. -/
theorem exists_memPLog_extension_of_memPLogOn {E : Type*} [NormedAddCommGroup E]
    {p : E → ℝ} {Ω : Set E} {pMinus pPlus : ℝ}
    (hΩ : Ω.Nonempty) (hp : MemPLogOn p Ω) (hpm : 1 ≤ pMinus)
    (hbdd : ∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) :
    ∃ pExt : E → ℝ, Set.EqOn pExt p Ω ∧
      (∀ z : E, pMinus ≤ pExt z ∧ pExt z ≤ pPlus) ∧ MemPLog pExt := by
  rw [memPLogOn_iff] at hp
  obtain ⟨p_inf_inv, c, hp_with⟩ := hp
  obtain ⟨pExt, heq, hbounds, hpExt⟩ :=
    exists_memPLogOnWith_univ_extension hΩ hp_with hpm hbdd
  exact ⟨pExt, heq, hbounds, hpExt.memPLog⟩

end PLogExtension

end MeasureTheory
