module

public import Mathlib.Analysis.MellinTransform

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Split-Ray Zeta Integrals, Matrix Theta Inversion, and Cuspidal Entireness

Analytic continuation and functional equations of standard matrix zeta integrals via the split-ray
method at `t = 1`. For `H : ℝ → ℂ` of rapid exponential decay on `[1, ∞)`, the upper-ray zeta
integral `upperZetaRay H s = ∫ t in Ioi 1, H t * t ^ (s - 1)` converges absolutely and defines an
entire function on `ℂ`, uniformly bounded on every closed vertical strip and vanishing as
`Re(s) → -∞`.

For a pair `(Θ, Θdual)` satisfying the matrix Poisson theta inversion identity
`Θ t + R₀ = t ^ (-κ) * (Θdual t⁻¹ + Rinf)` (`κ > 0`), splitting `mellin Θ s` (`κ < Re(s)`) at
`t = 1` and inverting `(0, 1]` via `t ↦ t⁻¹` yields `meromorphicSplitZeta κ R₀ Rinf Θ Θdual s`,
giving meromorphic continuation to `ℂ \ {0, κ}`, the global functional equation under `s ↦ κ - s`,
and simple polar obstructions when `R₀ ≠ 0` or `Rinf ≠ 0`. Cuspidal boundary vanishing
`R₀ = Rinf = 0` at rank `κ = n` with unitary shift `s ↦ s + (n - 1) / 2` gives global entireness
and the `s ↔ 1 - s` functional equation, witnessed on rank-`2` self-dual, rank-`3`
contragredient-distinct, and rank-`2` non-cuspidal polar kernels.

## Main declarations

- `Automorphic.AdelicMatrixZeta.HasRapidUpperDecay`, `Automorphic.AdelicMatrixZeta.upperZetaRay`,
  `Automorphic.AdelicMatrixZeta.integrableOn_upperZetaRay`,
  `Automorphic.AdelicMatrixZeta.differentiable_upperZetaRay`,
  `Automorphic.AdelicMatrixZeta.exists_norm_upperZetaRay_le_of_strip`
- `Automorphic.AdelicMatrixZeta.IsMatrixThetaPair`,
  `Automorphic.AdelicMatrixZeta.IsMatrixThetaPair.symm`,
  `Automorphic.AdelicMatrixZeta.meromorphicSplitZeta`,
  `Automorphic.AdelicMatrixZeta.mellin_eq_meromorphicSplitZeta`,
  `Automorphic.AdelicMatrixZeta.meromorphicSplitZeta_func_eq`
- `Automorphic.AdelicMatrixZeta.cuspidalSplitZeta`,
  `Automorphic.AdelicMatrixZeta.unitaryCuspidalZeta`,
  `Automorphic.AdelicMatrixZeta.differentiable_unitaryCuspidalZeta`,
  `Automorphic.AdelicMatrixZeta.unitaryCuspidalZeta_func_eq`
- `Automorphic.AdelicMatrixZeta.cuspidalThetaTwo`,
  `Automorphic.AdelicMatrixZeta.cuspidalThetaThree`,
  `Automorphic.AdelicMatrixZeta.cuspidalThetaThreeDual`,
  `Automorphic.AdelicMatrixZeta.noncuspidalThetaTwo`

- R. Godement and H. Jacquet (1972), *Zeta Functions of Simple Algebras*, Lecture Notes in
  Mathematics, Vol. 260, Springer, §§12–13 (Theorem 12.2 and Theorem 13.8), paired 1-to-1:
  - `\label{def:split-zeta-upper-ray}` / `\label{prop:split-zeta-rapid-decay-closure}`:
    `HasRapidUpperDecay`, `upperZetaRay`, `upperZetaRay_eq_mellin_indicator`,
    `HasRapidUpperDecay.add`, `HasRapidUpperDecay.mul_ofReal_log`, `upperZetaRay_cpow_mul`.
  - `\label{thm:split-zeta-upper-ray-entire}`: `integrableOn_upperZetaRay`,
    `norm_upperZetaRay_re_add_im`, `exists_norm_upperZetaRay_le_of_strip`,
    `tendsto_upperZetaRay_re_atBot`, `hasDerivAt_upperZetaRay`, `differentiable_upperZetaRay`.
  - `\label{def:split-zeta-matrix-theta-pair}` / `\label{lem:split-zeta-inversion-integrals}`:
    `IsMatrixThetaPair`, `IsMatrixThetaPair.symm`, `meromorphicSplitZeta`,
    `integral_Ioi_one_cpow_neg_sub_one`, `integral_Ioc_zero_one_cpow_sub_one`,
    `integral_Ioc_zero_one_inv_cpow_eq_upperZetaRay`.
  - `\label{thm:split-zeta-meromorphic-continuation}`: `mellinConvergent_of_isMatrixThetaPair`,
    `mellin_eq_meromorphicSplitZeta`, `differentiableAt_meromorphicSplitZeta`,
    `meromorphicSplitZeta_func_eq`, `tendsto_sub_mul_meromorphicSplitZeta_nhdsNE_kappa`,
    `not_differentiableAt_meromorphicSplitZeta_kappa`.
  - `\label{def:split-zeta-cuspidal}` / `\label{thm:split-zeta-cuspidal-entire}`:
    `cuspidalSplitZeta`, `unitaryCuspidalZeta`, `differentiable_cuspidalSplitZeta`,
    `differentiable_unitaryCuspidalZeta`, `exists_norm_unitaryCuspidalZeta_le_of_strip`,
    `unitaryCuspidalZeta_eq_mellin`, `unitaryCuspidalZeta_func_eq`.
  - `\label{thm:split-zeta-concrete-producers}`: `cuspidalThetaTwo`,
    `isMatrixThetaPair_cuspidalThetaTwo`, `re_unitaryCuspidalZeta_two_one_pos`,
    `cuspidalThetaThree`, `cuspidalThetaThreeDual`, `isMatrixThetaPair_cuspidalThetaThree`,
    `cuspidalThetaThree_ne_dual`, `unitaryCuspidalZeta_three_ne_dual`, `noncuspidalThetaTwo`,
    `isMatrixThetaPair_noncuspidalThetaTwo`,
    `not_differentiableAt_meromorphicSplitZeta_noncuspidalTwo_two`.
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace Automorphic.AdelicMatrixZeta

/-! ### Rapid upper-ray decay and the upper zeta ray integral -/
/-- Continuity on `[1, ∞)` together with exponential decay `‖H t‖ ≤ C * exp (-c * t)` (`C, c > 0`)
on `[1, ∞)`. -/
def HasRapidUpperDecay (H : ℝ → ℂ) : Prop :=
  ContinuousOn H (Set.Ici 1) ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖H t‖ ≤ C * Real.exp (-c * t)

/-- Characterization of `HasRapidUpperDecay` by continuity on `[1, ∞)` and exponential decay. -/
@[scoped simp] theorem hasRapidUpperDecay_iff {H : ℝ → ℂ} :
    HasRapidUpperDecay H ↔ ContinuousOn H (Set.Ici 1) ∧
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖H t‖ ≤ C * Real.exp (-c * t) := Iff.rfl

/-- Continuity on `[1, ∞)` extracted from `HasRapidUpperDecay`. -/
theorem HasRapidUpperDecay.continuousOn {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) :
    ContinuousOn H (Set.Ici 1) := hH.1

/-- Continuity on `(1, ∞)` extracted from `HasRapidUpperDecay`. -/
theorem HasRapidUpperDecay.continuousOn_Ioi {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) :
    ContinuousOn H (Set.Ioi 1) := hH.1.mono Set.Ioi_subset_Ici_self

/-- Exponential upper bound on `[1, ∞)` extracted from `HasRapidUpperDecay`. -/
theorem HasRapidUpperDecay.exists_norm_le_exp {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖H t‖ ≤ C * Real.exp (-c * t) := hH.2

/-- The upper-ray zeta integral `I⁺(H, s) = ∫ t in (1, ∞), H(t) * t ^ (s - 1)`. -/
noncomputable def upperZetaRay (H : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), H t * (t : ℂ) ^ (s - 1)

/-- Identification of `upperZetaRay H s` with the Mellin transform of `(Ioi 1).indicator H`. -/
theorem upperZetaRay_eq_mellin_indicator (H : ℝ → ℂ) (s : ℂ) :
    upperZetaRay H s = mellin ((Set.Ioi 1).indicator H) s := by
  rw [mellin]
  simp_rw [← Set.indicator_smul, smul_eq_mul]
  rw [MeasureTheory.integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi zero_le_one), upperZetaRay]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm (H t) ((t : ℂ) ^ (s - 1))

/-! ### Vector-space and logarithmic closure of rapid upper decay -/
/-- The zero function has rapid upper decay on `[1, ∞)`. -/
theorem hasRapidUpperDecay_zero : HasRapidUpperDecay 0 :=
  ⟨continuousOn_const, 1, 1, zero_lt_one, zero_lt_one, fun _ _ ↦ by simp [(Real.exp_pos _).le]⟩

/-- Pointwise negation preserves `HasRapidUpperDecay`. -/
theorem HasRapidUpperDecay.neg {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) :
    HasRapidUpperDecay (-H) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := hH.2
  exact ⟨hH.1.neg, C, c, hC, hc, fun t ht ↦ (norm_neg (H t)).le.trans (hbound t ht)⟩

/-- Pointwise left multiplication by a complex constant preserves `HasRapidUpperDecay`. -/
theorem HasRapidUpperDecay.const_mul {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) (a : ℂ) :
    HasRapidUpperDecay (fun t : ℝ ↦ a * H t) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := hH.2
  refine ⟨continuousOn_const.mul hH.1, (‖a‖ + 1) * C, c, by positivity, hc, fun t ht ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (by linarith) (hbound t ht) (norm_nonneg _) (by positivity)

/-- Pointwise addition preserves `HasRapidUpperDecay`. -/
theorem HasRapidUpperDecay.add {H₁ H₂ : ℝ → ℂ} (h₁ : HasRapidUpperDecay H₁)
    (h₂ : HasRapidUpperDecay H₂) : HasRapidUpperDecay (H₁ + H₂) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hb₁⟩ := h₁.2
  obtain ⟨C₂, c₂, hC₂, hc₂, hb₂⟩ := h₂.2
  refine ⟨h₁.1.add h₂.1, C₁ + C₂, min c₁ c₂, add_pos hC₁ hC₂, lt_min hc₁ hc₂, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have he₁ : Real.exp (-c₁ * t) ≤ Real.exp (-min c₁ c₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ c₂])
  have he₂ : Real.exp (-c₂ * t) ≤ Real.exp (-min c₁ c₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ c₂])
  calc ‖(H₁ + H₂) t‖
      ≤ C₁ * Real.exp (-c₁ * t) + C₂ * Real.exp (-c₂ * t) :=
        (norm_add_le _ _).trans (add_le_add (hb₁ t ht) (hb₂ t ht))
    _ ≤ C₁ * Real.exp (-min c₁ c₂ * t) + C₂ * Real.exp (-min c₁ c₂ * t) := by gcongr
    _ = (C₁ + C₂) * Real.exp (-min c₁ c₂ * t) := (add_mul C₁ C₂ _).symm

/-- Pointwise subtraction preserves `HasRapidUpperDecay`. -/
theorem HasRapidUpperDecay.sub {H₁ H₂ : ℝ → ℂ} (h₁ : HasRapidUpperDecay H₁)
    (h₂ : HasRapidUpperDecay H₂) : HasRapidUpperDecay (H₁ - H₂) :=
  sub_eq_add_neg H₁ H₂ ▸ h₁.add h₂.neg

/-- Multiplication by `t ↦ (Real.log t : ℂ)` preserves `HasRapidUpperDecay`. -/
theorem HasRapidUpperDecay.mul_ofReal_log {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) :
    HasRapidUpperDecay (fun t : ℝ ↦ H t * (Real.log t : ℂ)) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := hH.2
  have hcont_log : ContinuousOn (fun t : ℝ ↦ (Real.log t : ℂ)) (Set.Ici 1) :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono
      fun _ ht ↦ Set.mem_compl_singleton_iff.mpr (zero_lt_one.trans_le ht).ne')
  refine ⟨hH.1.mul hcont_log, C * (2 / c), c / 2, by positivity, half_pos hc, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht
  have ht_le_exp : Real.log t ≤ (2 / c) * Real.exp (c / 2 * t) := by
    have ht_exp : t ≤ (2 / c) * Real.exp (c / 2 * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [Real.add_one_le_exp (c / 2 * t)]
    exact (by linarith [Real.log_le_sub_one_of_pos ht_pos] : Real.log t ≤ t).trans ht_exp
  calc ‖H t * (Real.log t : ℂ)‖
      = ‖H t‖ * Real.log t := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg]
    _ ≤ (C * Real.exp (-c * t)) * ((2 / c) * Real.exp (c / 2 * t)) :=
        mul_le_mul (hbound t ht) ht_le_exp hlog_nonneg (by positivity)
    _ = C * (2 / c) * (Real.exp (-c * t) * Real.exp (c / 2 * t)) := by ring
    _ = C * (2 / c) * Real.exp (-(c / 2) * t) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma continuousOn_ofReal_cpow_Ioi (w : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ w) (Set.Ioi (1 : ℝ)) :=
  continuousOn_of_forall_continuousAt fun t ht ↦
    Complex.continuousAt_ofReal_cpow_const t w (Or.inr (zero_lt_one.trans ht).ne')

private lemma integrable_indicator_Ioi_zero_iff {T : Set ℝ} (hT : MeasurableSet T)
    (hsub : T ⊆ Set.Ioi (0 : ℝ)) (g : ℝ → ℂ) :
    Integrable (T.indicator g) (volume.restrict (Set.Ioi (0 : ℝ))) ↔ IntegrableOn g T := by
  rw [integrable_indicator_iff hT, IntegrableOn, Measure.restrict_restrict_of_subset hsub,
    ← IntegrableOn]

private lemma Ioi_eq_Ioc_union_Ioi {a b : ℝ} (hab : a ≤ b) :
    Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := by
  ext x
  simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
  exact ⟨fun hx ↦ (le_or_gt x b).imp_left fun hxb ↦ ⟨hx, hxb⟩,
    fun h ↦ h.elim And.left hab.trans_lt⟩

private lemma integrableOn_exp_neg_mul_rpow_Ioi {c : ℝ} (hc : 0 < c) (m : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t) * t ^ m) (Set.Ioi (1 : ℝ)) := by
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    ((isLittleO_exp_neg_mul_rpow_atTop hc (-m - 2)).def zero_lt_one)
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  rw [Ioi_eq_Ioc_union_Ioi hR1, integrableOn_union]
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    refine ContinuousOn.integrableOn_compact isCompact_Icc
      ((Continuous.continuousOn (by fun_prop)).mul ?_)
    exact continuousOn_of_forall_continuousAt fun t ht ↦
      Real.continuousAt_rpow_const t m (Or.inl (zero_lt_one.trans_le ht.1).ne')
  · have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-c * t) * t ^ m)
        (volume.restrict (Set.Ioi R)) := by
      refine ContinuousOn.aestronglyMeasurable
        ((Continuous.continuousOn (by fun_prop)).mul ?_) measurableSet_Ioi
      exact continuousOn_of_forall_continuousAt fun t ht ↦
        Real.continuousAt_rpow_const t m (Or.inl (hR_pos.trans ht).ne')
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR_pos).mono' hmeas ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := hR_pos.trans ht
    have hle := hR₀ t ((le_max_left R₀ 1).trans ht.le)
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)] at hle
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht_pos.le m))]
    calc Real.exp (-c * t) * t ^ m
        ≤ t ^ (-m - 2) * t ^ m := by gcongr
      _ = t ^ ((-m - 2) + m) := (Real.rpow_add ht_pos (-m - 2) m).symm
      _ = t ^ (-2 : ℝ) := by
          congr 1
          ring

/-- Global integrability of `t ↦ H t * t ^ (s - 1)` on `(1, ∞)` for all `s : ℂ`. -/
theorem integrableOn_upperZetaRay {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) (s : ℂ) :
    IntegrableOn (fun t : ℝ ↦ H t * (t : ℂ) ^ (s - 1)) (Set.Ioi (1 : ℝ)) := by
  obtain ⟨C, c, _, hc, hbound⟩ := hH.2
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ H t * (t : ℂ) ^ (s - 1))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (hH.continuousOn_Ioi.mul (continuousOn_ofReal_cpow_Ioi (s - 1))).aestronglyMeasurable
      measurableSet_Ioi
  refine ((integrableOn_exp_neg_mul_rpow_Ioi hc (s.re - 1)).const_mul C).mono' hmeas ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
  have ht_pos : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.sub_re, Complex.one_re,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound t ht.le) (Real.rpow_nonneg ht_pos.le _)

/-- `upperZetaRay` vanishes on the zero kernel. -/
@[scoped simp] theorem upperZetaRay_zero (s : ℂ) : upperZetaRay 0 s = 0 := by simp [upperZetaRay]

/-- `upperZetaRay` commutes with negation. -/
theorem upperZetaRay_neg (H : ℝ → ℂ) (s : ℂ) :
    upperZetaRay (-H) s = -upperZetaRay H s := by
  simp only [upperZetaRay, Pi.neg_apply, neg_mul, integral_neg]

/-- `upperZetaRay` commutes with complex scalar multiplication. -/
theorem upperZetaRay_const_mul (a : ℂ) (H : ℝ → ℂ) (s : ℂ) :
    upperZetaRay (fun t : ℝ ↦ a * H t) s = a * upperZetaRay H s := by
  simp only [upperZetaRay, mul_assoc, integral_const_mul]

/-- Additivity of `upperZetaRay` for kernels with rapid upper decay. -/
theorem upperZetaRay_add {H₁ H₂ : ℝ → ℂ} (h₁ : HasRapidUpperDecay H₁)
    (h₂ : HasRapidUpperDecay H₂) (s : ℂ) :
    upperZetaRay (H₁ + H₂) s = upperZetaRay H₁ s + upperZetaRay H₂ s := by
  simp only [upperZetaRay, Pi.add_apply, add_mul]
  exact integral_add (integrableOn_upperZetaRay h₁ s) (integrableOn_upperZetaRay h₂ s)

/-- Subtractivity of `upperZetaRay` for kernels with rapid upper decay. -/
theorem upperZetaRay_sub {H₁ H₂ : ℝ → ℂ} (h₁ : HasRapidUpperDecay H₁)
    (h₂ : HasRapidUpperDecay H₂) (s : ℂ) :
    upperZetaRay (H₁ - H₂) s = upperZetaRay H₁ s - upperZetaRay H₂ s := by
  simp only [upperZetaRay, Pi.sub_apply, sub_mul]
  exact integral_sub (integrableOn_upperZetaRay h₁ s) (integrableOn_upperZetaRay h₂ s)

/-- Complex power shift identity `I⁺(t ^ a * H, s) = I⁺(H, s + a)`. -/
theorem upperZetaRay_cpow_mul (H : ℝ → ℂ) (a s : ℂ) :
    upperZetaRay (fun t : ℝ ↦ (t : ℂ) ^ a * H t) s = upperZetaRay H (s + a) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
  dsimp only
  rw [mul_comm ((t : ℂ) ^ a) (H t), mul_assoc, ← Complex.cpow_add _ _ ht_ne]
  congr 2
  ring

/-! ### Global entireness, vertical-strip bounds, and left-half-plane vanishing -/
/-- The indicator `(Ioi 1).indicator H` is Mellin convergent on all of `ℂ` under rapid decay. -/
theorem mellinConvergent_indicator_of_hasRapidUpperDecay {H : ℝ → ℂ}
    (hH : HasRapidUpperDecay H) (s : ℂ) :
    MellinConvergent ((Set.Ioi 1).indicator H) s := by
  rw [MellinConvergent, IntegrableOn]
  simp_rw [← Set.indicator_smul, smul_eq_mul]
  rw [integrable_indicator_Ioi_zero_iff measurableSet_Ioi (Set.Ioi_subset_Ioi zero_le_one)]
  exact (integrableOn_upperZetaRay hH s).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi

/-- Integrability of the real norm majorant `t ↦ ‖H t‖ * t ^ (σ - 1)` on `(1, ∞)`. -/
theorem integrableOn_norm_upperZetaRay {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) (σ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ ‖H t‖ * t ^ (σ - 1)) (Set.Ioi (1 : ℝ)) := by
  have hn : IntegrableOn (fun t : ℝ ↦ ‖H t * (t : ℂ) ^ ((σ : ℂ) - 1)‖) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_upperZetaRay hH (σ : ℂ)).norm
  refine hn.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]

/-- Triangle inequality bound `‖upperZetaRay H s‖ ≤ ∫ t in (1, ∞), ‖H t‖ * t ^ (s.re - 1)`. -/
theorem norm_upperZetaRay_le (H : ℝ → ℂ) (s : ℂ) :
    ‖upperZetaRay H s‖ ≤ ∫ t in Set.Ioi (1 : ℝ), ‖H t‖ * t ^ (s.re - 1) := by
  refine (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht),
    Complex.sub_re, Complex.one_re]

/-- Vertical-line norm bound `‖upperZetaRay H (σ + I * y)‖ ≤ ∫ t in (1, ∞), ‖H t‖ * t ^ (σ - 1)`. -/
theorem norm_upperZetaRay_re_add_im (H : ℝ → ℂ) (σ y : ℝ) :
    ‖upperZetaRay H ((σ : ℂ) + Complex.I * (y : ℂ))‖ ≤
      ∫ t in Set.Ioi (1 : ℝ), ‖H t‖ * t ^ (σ - 1) := by
  simpa using norm_upperZetaRay_le H ((σ : ℂ) + Complex.I * (y : ℂ))

/-- Monotonicity of the real majorant `σ ↦ ∫ t in (1, ∞), ‖H t‖ * t ^ (σ - 1)`. -/
theorem upperZetaRay_majorant_mono {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) {σ₁ σ₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) :
    (∫ t in Set.Ioi (1 : ℝ), ‖H t‖ * t ^ (σ₁ - 1)) ≤
      ∫ t in Set.Ioi (1 : ℝ), ‖H t‖ * t ^ (σ₂ - 1) :=
  setIntegral_mono_on (integrableOn_norm_upperZetaRay hH σ₁)
    (integrableOn_norm_upperZetaRay hH σ₂) measurableSet_Ioi fun _ ht ↦ by
      gcongr
      exact ht.le

/-- Uniform norm bound on every right-bounded half-plane `{s : ℂ | s.re ≤ σ}`. -/
theorem exists_norm_upperZetaRay_le_of_re_le {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) (σ : ℝ) :
    ∃ B > 0, ∀ s : ℂ, s.re ≤ σ → ‖upperZetaRay H s‖ ≤ B := by
  let M : ℝ := ∫ t in Set.Ioi (1 : ℝ), ‖H t‖ * t ^ (σ - 1)
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  refine ⟨M + 1, by linarith, fun s hs ↦ ?_⟩
  exact (norm_upperZetaRay_le H s).trans ((upperZetaRay_majorant_mono hH hs).trans (by linarith))

/-- Uniform norm bound on every closed vertical strip `σ₁ ≤ s.re ≤ σ₂`. -/
theorem exists_norm_upperZetaRay_le_of_strip {H : ℝ → ℂ} (hH : HasRapidUpperDecay H)
    (σ₁ σ₂ : ℝ) (hσ : σ₁ ≤ σ₂) :
    ∃ B > 0, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖upperZetaRay H s‖ ≤ B := by
  let M₁ : ℝ := ∫ t in Set.Ioi (1 : ℝ), ‖H t‖ * t ^ (σ₁ - 1)
  let M₂ : ℝ := ∫ t in Set.Ioi (1 : ℝ), ‖H t‖ * t ^ (σ₂ - 1)
  have hM₁ : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have hM_le : M₁ ≤ M₂ := upperZetaRay_majorant_mono hH hσ
  refine ⟨M₂ + 1, by linarith, fun s hs₁ hs₂ ↦ ?_⟩
  have h_mid := upperZetaRay_majorant_mono hH hs₁
  have h_top := (norm_upperZetaRay_le H s).trans (upperZetaRay_majorant_mono hH hs₂)
  linarith

/-- Vanishing of `upperZetaRay H s` as `s.re → -∞`. -/
theorem tendsto_upperZetaRay_re_atBot {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) :
    Tendsto (upperZetaRay H) (Filter.comap Complex.re Filter.atBot) (𝓝 0) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := hH.2
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (2 * C)
  let a : ℝ := 1 + δ
  have ha1 : 1 < a := lt_add_of_pos_right 1 (div_pos hε (mul_pos two_pos hC))
  have ha_pos : 0 < a := zero_lt_one.trans ha1
  let K : ℝ := (∫ t in Set.Ioi (1 : ℝ), ‖H t‖ * t ^ ((1 : ℝ) - 1)) + 1
  have htend : Tendsto (fun σ : ℝ ↦ a ^ (σ - 1) * K) Filter.atBot (𝓝 0) := by
    have h1 : Tendsto (fun σ : ℝ ↦ -(σ - 1)) Filter.atBot Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop.comp (Filter.tendsto_atBot_add_const_right _ (-1) tendsto_id)
    have h2 : Tendsto (fun u : ℝ ↦ a ^ (-u)) Filter.atTop (𝓝 0) := by
      refine (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (Real.log_pos ha1)))).congr' (Eventually.of_forall fun u ↦ ?_)
      simp only [Function.comp_apply, id_eq, Real.rpow_def_of_pos ha_pos]
      ring_nf
    have h3 := (h2.comp h1).mul_const K
    rw [zero_mul] at h3
    exact h3.congr fun σ ↦ by rw [Function.comp_apply, neg_neg]
  rw [Filter.eventually_comap]
  filter_upwards [(tendsto_order.mp htend).2 (ε / 2) (half_pos hε),
    Filter.eventually_le_atBot (1 : ℝ)] with σ hσ_tail hσ1 s hs_re
  rw [dist_zero_right]
  have hint := integrableOn_norm_upperZetaRay hH σ
  have hint1 := integrableOn_norm_upperZetaRay hH 1
  have h_left : ∫ t in Set.Ioc (1 : ℝ) a, ‖H t‖ * t ^ (σ - 1) ≤ ε / 2 := by
    have hle_const : ∀ t ∈ Set.Ioc (1 : ℝ) a, ‖H t‖ * t ^ (σ - 1) ≤ C := fun t ht ↦ by
      have hHe : ‖H t‖ ≤ C := (hbound t ht.1.le).trans
        (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [ht.1.le, hc])))
      have hpow : t ^ (σ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (by linarith)
      exact (mul_le_mul hHe hpow (Real.rpow_nonneg (zero_lt_one.trans ht.1).le _) hC.le).trans_eq
        (mul_one C)
    calc ∫ t in Set.Ioc (1 : ℝ) a, ‖H t‖ * t ^ (σ - 1)
        ≤ ∫ _ in Set.Ioc (1 : ℝ) a, C := setIntegral_mono_on
          (hint.mono_set Set.Ioc_subset_Ioi_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hle_const
      _ = ε / 2 := by
          rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le ha1.le, smul_eq_mul,
            show a - 1 = ε / (2 * C) from add_sub_cancel_left 1 δ]
          field_simp [hC.ne']
  have h_right : ∫ t in Set.Ioi a, ‖H t‖ * t ^ (σ - 1) ≤ a ^ (σ - 1) * K := by
    calc ∫ t in Set.Ioi a, ‖H t‖ * t ^ (σ - 1)
        ≤ ∫ t in Set.Ioi a, a ^ (σ - 1) * (‖H t‖ * t ^ ((1 : ℝ) - 1)) := by
          refine setIntegral_mono_on (hint.mono_set (Set.Ioi_subset_Ioi ha1.le))
            ((hint1.mono_set (Set.Ioi_subset_Ioi ha1.le)).const_mul _) measurableSet_Ioi
            fun t ht ↦ ?_
          have hpow := Real.rpow_le_rpow_of_nonpos ha_pos ht.le (by linarith : σ - 1 ≤ 0)
          rw [sub_self, Real.rpow_zero, mul_one, mul_comm]
          gcongr
      _ = a ^ (σ - 1) * ∫ t in Set.Ioi a, ‖H t‖ * t ^ ((1 : ℝ) - 1) := integral_const_mul _ _
      _ ≤ a ^ (σ - 1) * K := by
          gcongr
          have hsub_int := setIntegral_mono_set hint1
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
              mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _))
            (Eventually.of_forall (Set.Ioi_subset_Ioi ha1.le))
          linarith
  calc ‖upperZetaRay H s‖
      ≤ (∫ t in Set.Ioc (1 : ℝ) a, ‖H t‖ * t ^ (σ - 1)) +
          ∫ t in Set.Ioi a, ‖H t‖ * t ^ (σ - 1) := by
        rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi ha1.le)),
          ← Ioi_eq_Ioc_union_Ioi ha1.le, ← hs_re]
        exact norm_upperZetaRay_le H s
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h_left (h_right.trans_lt hσ_tail)
    _ = ε := add_halves ε

/-- Differentiation under the integral sign for `upperZetaRay H` at any `s₀ : ℂ`. -/
theorem hasDerivAt_upperZetaRay {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) (s₀ : ℂ) :
    HasDerivAt (upperZetaRay H)
      (upperZetaRay (fun t : ℝ ↦ H t * (Real.log t : ℂ)) s₀) s₀ := by
  obtain ⟨C, c, _, hc, hbound⟩ := hH.2
  let F : ℂ → ℝ → ℂ := fun z t ↦ H t * (t : ℂ) ^ (z - 1)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ H t * (Real.log t : ℂ) * (t : ℂ) ^ (z - 1)
  let bound : ℝ → ℝ := fun t ↦ C * (Real.exp (-c * t) * t ^ (s₀.re + 1))
  have hF_meas : ∀ᶠ z : ℂ in 𝓝 s₀,
      AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    Eventually.of_forall fun z ↦
      (hH.continuousOn_Ioi.mul (continuousOn_ofReal_cpow_Ioi (z - 1))).aestronglyMeasurable
        measurableSet_Ioi
  have h_bound : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (1 : ℝ)),
      ∀ z ∈ Metric.ball s₀ 1, ‖F' z t‖ ≤ bound t := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz ↦ ?_
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hlog_le : Real.log t ≤ t ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      linarith [Real.log_le_sub_one_of_pos ht_pos]
    have hz_re : z.re - 1 ≤ s₀.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre := (Complex.re_le_norm (z - s₀)).trans hz.le
      rw [Complex.sub_re] at hre
      linarith
    have hpow_le : t ^ (z.re - 1) ≤ t ^ s₀.re := Real.rpow_le_rpow_of_exponent_le ht.le hz_re
    calc ‖F' z t‖
        = ‖H t‖ * (Real.log t * t ^ (z.re - 1)) := by
          dsimp only [F']
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
            Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.sub_re, Complex.one_re, mul_assoc]
      _ ≤ (C * Real.exp (-c * t)) * (t ^ (1 : ℝ) * t ^ s₀.re) := by
          gcongr
          exact hbound t ht.le
      _ = bound t := by
          dsimp only [bound]
          rw [mul_comm (t ^ (1 : ℝ)) (t ^ s₀.re), ← Real.rpow_add ht_pos s₀.re 1, mul_assoc]
  have h_diff : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (1 : ℝ)),
      ∀ z ∈ Metric.ball s₀ 1, HasDerivAt (fun w : ℂ ↦ F w t) (F' z t) z := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht z _ ↦ ?_
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hcpow : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1))
        ((t : ℂ) ^ (z - 1) * (Real.log t : ℂ)) z := by
      convert ((hasDerivAt_id' z).sub_const (1 : ℂ)).const_cpow (Or.inl ht_ne) using 1
      rw [Complex.ofReal_log ht_pos.le]
      ring
    convert hcpow.const_mul (H t) using 1
    dsimp only [F']
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    hF_meas (integrableOn_upperZetaRay hH s₀)
    (integrableOn_upperZetaRay hH.mul_ofReal_log s₀).aestronglyMeasurable h_bound
    ((integrableOn_exp_neg_mul_rpow_Ioi hc (s₀.re + 1)).const_mul C) h_diff).2

/-- Global entireness of `upperZetaRay H` on all of `ℂ` under `HasRapidUpperDecay H`. -/
theorem differentiable_upperZetaRay {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) :
    Differentiable ℂ (upperZetaRay H) := fun s ↦ (hasDerivAt_upperZetaRay hH s).differentiableAt

/-- Formula for the complex derivative of `upperZetaRay H` at any `s : ℂ`. -/
theorem deriv_upperZetaRay {H : ℝ → ℂ} (hH : HasRapidUpperDecay H) (s : ℂ) :
    deriv (upperZetaRay H) s = upperZetaRay (fun t : ℝ ↦ H t * (Real.log t : ℂ)) s :=
  (hasDerivAt_upperZetaRay hH s).deriv

/-! ### Matrix Poisson theta pairs and split-ray inversion at `t = 1` -/
/-- A pair of kernels `(Θ, Θdual)` on `(0, ∞)` of rapid upper decay satisfying the matrix Poisson
theta inversion relation `Θ t + R₀ = t ^ (-κ) * (Θdual t⁻¹ + Rinf)` with weight `κ > 0`. -/
def IsMatrixThetaPair (κ : ℝ) (R₀ Rinf : ℂ) (Θ Θdual : ℝ → ℂ) : Prop :=
  0 < κ ∧ ContinuousOn Θ (Set.Ioi 0) ∧ ContinuousOn Θdual (Set.Ioi 0) ∧
    HasRapidUpperDecay Θ ∧ HasRapidUpperDecay Θdual ∧
    ∀ t : ℝ, 0 < t → Θ t + R₀ = (t : ℂ) ^ (-(κ : ℂ)) * (Θdual t⁻¹ + Rinf)

/-- Equivalence characterization of `IsMatrixThetaPair`. -/
@[scoped simp] theorem isMatrixThetaPair_iff {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ} :
    IsMatrixThetaPair κ R₀ Rinf Θ Θdual ↔
      0 < κ ∧ ContinuousOn Θ (Set.Ioi 0) ∧ ContinuousOn Θdual (Set.Ioi 0) ∧
        HasRapidUpperDecay Θ ∧ HasRapidUpperDecay Θdual ∧
        ∀ t : ℝ, 0 < t → Θ t + R₀ = (t : ℂ) ^ (-(κ : ℂ)) * (Θdual t⁻¹ + Rinf) := Iff.rfl

/-- Positivity `0 < κ` of the matrix theta weight. -/
theorem IsMatrixThetaPair.pos {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) : 0 < κ := h.1

/-- Continuity of `Θ` on `(0, ∞)`. -/
theorem IsMatrixThetaPair.continuousOn {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) : ContinuousOn Θ (Set.Ioi 0) := h.2.1

/-- Continuity of `Θdual` on `(0, ∞)`. -/
theorem IsMatrixThetaPair.continuousOn_dual {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) : ContinuousOn Θdual (Set.Ioi 0) := h.2.2.1

/-- Rapid upper decay of `Θ` on `[1, ∞)`. -/
theorem IsMatrixThetaPair.rapidDecay {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) : HasRapidUpperDecay Θ := h.2.2.2.1

/-- Rapid upper decay of `Θdual` on `[1, ∞)`. -/
theorem IsMatrixThetaPair.rapidDecay_dual {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) : HasRapidUpperDecay Θdual := h.2.2.2.2.1

/-- Pointwise matrix Poisson theta inversion identity for `t > 0`. -/
theorem IsMatrixThetaPair.theta_eq {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) {t : ℝ} (ht : 0 < t) :
    Θ t + R₀ = (t : ℂ) ^ (-(κ : ℂ)) * (Θdual t⁻¹ + Rinf) := h.2.2.2.2.2 t ht

/-- Explicit formula for `Θ t` (`t > 0`) in terms of `Θdual t⁻¹` and boundary terms. -/
theorem IsMatrixThetaPair.apply_eq {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) {t : ℝ} (ht : 0 < t) :
    Θ t = (t : ℂ) ^ (-(κ : ℂ)) * (Θdual t⁻¹ + Rinf) - R₀ := eq_sub_of_add_eq (h.theta_eq ht)

/-- Balance relation `Θ 1 + R₀ = Θdual 1 + Rinf` at the split point `t = 1`. -/
theorem IsMatrixThetaPair.eval_one {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) : Θ 1 + R₀ = Θdual 1 + Rinf := by
  simpa using h.theta_eq zero_lt_one

/-- The meromorphic split zeta function
`upperZetaRay Θ s + upperZetaRay Θdual (κ - s) - R₀ / s - Rinf / (κ - s)`. -/
noncomputable def meromorphicSplitZeta (κ : ℝ) (R₀ Rinf : ℂ) (Θ Θdual : ℝ → ℂ) (s : ℂ) : ℂ :=
  upperZetaRay Θ s + upperZetaRay Θdual ((κ : ℂ) - s) - R₀ / s - Rinf / ((κ : ℂ) - s)

/-- Symmetry of `IsMatrixThetaPair` under `(Θ, Θdual, R₀, Rinf) ↦ (Θdual, Θ, Rinf, R₀)`. -/
theorem IsMatrixThetaPair.symm {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) :
    IsMatrixThetaPair κ Rinf R₀ Θdual Θ := by
  refine ⟨h.pos, h.continuousOn_dual, h.continuousOn, h.rapidDecay_dual, h.rapidDecay,
    fun t ht ↦ ?_⟩
  have hinv := h.theta_eq (inv_pos.mpr ht)
  rw [inv_inv] at hinv
  have hprod : (t : ℂ) ^ (-(κ : ℂ)) * ((t⁻¹ : ℝ) : ℂ) ^ (-(κ : ℂ)) = 1 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow ht.le,
      ← Complex.ofReal_cpow (inv_nonneg.mpr ht.le), ← Complex.ofReal_mul, Real.inv_rpow ht.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos ht (-κ)).ne', Complex.ofReal_one]
  calc Θdual t + Rinf
      = ((t : ℂ) ^ (-(κ : ℂ)) * ((t⁻¹ : ℝ) : ℂ) ^ (-(κ : ℂ))) * (Θdual t + Rinf) := by
        rw [hprod, one_mul]
    _ = (t : ℂ) ^ (-(κ : ℂ)) * (Θ t⁻¹ + R₀) := by rw [mul_assoc, ← hinv]

/-- Complex scalar multiplication on `IsMatrixThetaPair`. -/
theorem IsMatrixThetaPair.const_mul {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) (a : ℂ) :
    IsMatrixThetaPair κ (a * R₀) (a * Rinf) (fun t ↦ a * Θ t) (fun t ↦ a * Θdual t) := by
  refine ⟨h.pos, continuousOn_const.mul h.continuousOn, continuousOn_const.mul h.continuousOn_dual,
    h.rapidDecay.const_mul a, h.rapidDecay_dual.const_mul a, fun t ht ↦ ?_⟩
  rw [← mul_add, h.theta_eq ht]
  ring

/-- Pointwise addition of two `IsMatrixThetaPair`s of the same weight `κ`. -/
theorem IsMatrixThetaPair.add {κ : ℝ} {R₀ Rinf S₀ Sinf : ℂ} {Θ Θdual Φ Φdual : ℝ → ℂ}
    (h₁ : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) (h₂ : IsMatrixThetaPair κ S₀ Sinf Φ Φdual) :
    IsMatrixThetaPair κ (R₀ + S₀) (Rinf + Sinf) (Θ + Φ) (Θdual + Φdual) := by
  refine ⟨h₁.pos, h₁.continuousOn.add h₂.continuousOn,
    h₁.continuousOn_dual.add h₂.continuousOn_dual, h₁.rapidDecay.add h₂.rapidDecay,
    h₁.rapidDecay_dual.add h₂.rapidDecay_dual, fun t ht ↦ ?_⟩
  simp only [Pi.add_apply]
  linear_combination h₁.theta_eq ht + h₂.theta_eq ht

/-- Evaluation of the upper-ray power integral `∫ t in (1, ∞), t ^ (-s - 1) = 1 / s`
for `0 < s.re`. -/
theorem integral_Ioi_one_cpow_neg_sub_one {s : ℂ} (hs : 0 < s.re) :
    (∫ t : ℝ in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1)) = 1 / s := by
  have ha : (-s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  rw [integral_Ioi_cpow_of_lt ha zero_lt_one]
  simp only [Complex.ofReal_one, sub_add_cancel, Complex.one_cpow, neg_div_neg_eq]

/-- Evaluation of the lower-ray power integral `∫ t in (0, 1], t ^ (s - κ - 1) = -1 / (κ - s)`
for `κ < s.re`. -/
theorem integral_Ioc_zero_one_cpow_sub_one {κ : ℝ} {s : ℂ} (hs : κ < s.re) :
    (∫ t : ℝ in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - (κ : ℂ) - 1)) = -(1 / ((κ : ℂ) - s)) := by
  have hm := (hasMellin_cpow_Ioc (-(κ : ℂ)) (s := s) (by
    simp only [Complex.neg_re, Complex.ofReal_re]
    linarith)).2
  rw [mellin] at hm
  simp_rw [← Set.indicator_smul, smul_eq_mul] at hm
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self] at hm
  have hcongr : (∫ t : ℝ in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-(κ : ℂ))) =
      ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - (κ : ℂ) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.1.ne')]
    congr 1
    ring
  rw [← hcongr, hm]
  have hne : (κ : ℂ) - s ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hne' : s + -(κ : ℂ) ≠ 0 := fun h0 ↦ hne (by linear_combination -h0)
  field_simp [hne, hne']
  ring

private lemma ae_ne_one_Ioi : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), t ≠ 1 :=
  ae_iff.mpr (by simp)

private lemma ae_Ioc_inv_indicator_eq (H : ℝ → ℂ) (κ : ℝ) (s : ℂ) :
    (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • ((t : ℂ) ^ (-(κ : ℂ)) • ((Set.Ioi 1).indicator H) t⁻¹))
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
    (Set.Ioc 0 1).indicator (fun t : ℝ ↦ H t⁻¹ * (t : ℂ) ^ (s - (κ : ℂ) - 1)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_ne_one_Ioi] with t ht ht1
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · have hm_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, hlt.le⟩
    rw [Set.indicator_of_mem ((one_lt_inv₀ ht).mpr hlt), Set.indicator_of_mem hm_Ioc,
      ← mul_assoc, ← Complex.cpow_add _ _ ht_ne, show s - 1 + -(κ : ℂ) = s - (κ : ℂ) - 1 by ring,
      mul_comm]
  · rw [Set.indicator_of_notMem (fun hm : 1 < t⁻¹ ↦ hm.not_ge (inv_le_one_of_one_le₀ hgt.le)),
      Set.indicator_of_notMem (fun hm : t ∈ Set.Ioc 0 1 ↦ hgt.not_ge hm.2), mul_zero, mul_zero]

/-- Multiplicative inversion `t ↦ t⁻¹` identifies integrability on `(0, 1]` with upper-ray
integrability on `(1, ∞)`. -/
theorem integrableOn_Ioc_zero_one_inv_cpow_iff {H : ℝ → ℂ} (κ : ℝ) (s : ℂ) :
    IntegrableOn (fun t : ℝ ↦ H t⁻¹ * (t : ℂ) ^ (s - (κ : ℂ) - 1)) (Set.Ioc (0 : ℝ) 1) ↔
      IntegrableOn (fun t : ℝ ↦ H t * (t : ℂ) ^ (((κ : ℂ) - s) - 1)) (Set.Ioi (1 : ℝ)) := by
  have h1 := (integrable_indicator_Ioi_zero_iff (T := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
    Set.Ioc_subset_Ioi_self (fun t : ℝ ↦ H t⁻¹ * (t : ℂ) ^ (s - (κ : ℂ) - 1))).symm
  have h2 : Integrable
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • ((t : ℂ) ^ (-(κ : ℂ)) • ((Set.Ioi 1).indicator H) t⁻¹))
      (volume.restrict (Set.Ioi (0 : ℝ))) ↔
      MellinConvergent ((Set.Ioi 1).indicator H) ((κ : ℂ) - s) := by
    change MellinConvergent (fun t : ℝ ↦ (t : ℂ) ^ (-(κ : ℂ)) • ((Set.Ioi 1).indicator H) t⁻¹) s ↔ _
    rw [MellinConvergent.cpow_smul]
    have hrpow : MellinConvergent (fun t : ℝ ↦ ((Set.Ioi 1).indicator H) (t ^ (-1 : ℝ)))
        (s + -(κ : ℂ)) ↔ MellinConvergent ((Set.Ioi 1).indicator H) ((s + -(κ : ℂ)) / (-1 : ℝ)) :=
      MellinConvergent.comp_rpow (by norm_num : (-1 : ℝ) ≠ 0)
    have hcongr : MellinConvergent (fun t : ℝ ↦ ((Set.Ioi 1).indicator H) t⁻¹) (s + -(κ : ℂ)) ↔
        MellinConvergent (fun t : ℝ ↦ ((Set.Ioi 1).indicator H) (t ^ (-1 : ℝ))) (s + -(κ : ℂ)) := by
      refine integrableOn_congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [Real.rpow_neg_one]
    have hexp : (s + -(κ : ℂ)) / ((-1 : ℝ) : ℂ) = (κ : ℂ) - s := by
      push_cast
      ring
    rw [hcongr, hrpow, hexp]
  have h3 : MellinConvergent ((Set.Ioi 1).indicator H) ((κ : ℂ) - s) ↔
      IntegrableOn (fun t : ℝ ↦ H t * (t : ℂ) ^ (((κ : ℂ) - s) - 1)) (Set.Ioi (1 : ℝ)) := by
    rw [MellinConvergent, IntegrableOn]
    simp_rw [← Set.indicator_smul, smul_eq_mul]
    rw [integrable_indicator_Ioi_zero_iff measurableSet_Ioi (Set.Ioi_subset_Ioi zero_le_one)]
    exact integrableOn_congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
  rw [h1, ← integrable_congr (ae_Ioc_inv_indicator_eq H κ s), h2, h3]

/-- Exact change-of-variables `∫ t in (0, 1], H(t⁻¹) * t ^ (s - κ - 1) = upperZetaRay H (κ - s)`. -/
theorem integral_Ioc_zero_one_inv_cpow_eq_upperZetaRay (H : ℝ → ℂ) (κ : ℝ) (s : ℂ) :
    (∫ t : ℝ in Set.Ioc (0 : ℝ) 1, H t⁻¹ * (t : ℂ) ^ (s - (κ : ℂ) - 1)) =
      upperZetaRay H ((κ : ℂ) - s) := by
  have hm : mellin (fun t : ℝ ↦ (t : ℂ) ^ (-(κ : ℂ)) • ((Set.Ioi 1).indicator H) t⁻¹) s =
      upperZetaRay H ((κ : ℂ) - s) := by
    rw [mellin_cpow_smul, mellin_comp_inv, show -(s + -(κ : ℂ)) = (κ : ℂ) - s by ring,
      ← upperZetaRay_eq_mellin_indicator]
  rw [← hm, mellin, integral_congr_ae (ae_Ioc_inv_indicator_eq H κ s),
    MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self]

/-! ### Mellin convergence, meromorphic continuation, functional equation, and polar residues -/
private lemma hasMellin_theta_aux {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) {s : ℂ} (hs : κ < s.re) :
    HasMellin Θ s (meromorphicSplitZeta κ R₀ Rinf Θ Θdual s) := by
  have hs0 : 0 < s.re := h.pos.trans hs
  have hsκ : 0 < s.re + (-(κ : ℂ)).re := by
    simp only [Complex.neg_re, Complex.ofReal_re]
    linarith
  have hm1 : HasMellin ((Set.Ioi 1).indicator Θ) s (upperZetaRay Θ s) :=
    ⟨mellinConvergent_indicator_of_hasRapidUpperDecay h.rapidDecay s,
      (upperZetaRay_eq_mellin_indicator Θ s).symm⟩
  have hm2 : HasMellin
      (fun t : ℝ ↦ (t : ℂ) ^ (-(κ : ℂ)) • ((Set.Ioi 1).indicator Θdual) t⁻¹) s
      (upperZetaRay Θdual ((κ : ℂ) - s)) := by
    refine ⟨?_, ?_⟩
    · rw [MellinConvergent, IntegrableOn, integrable_congr (ae_Ioc_inv_indicator_eq Θdual κ s),
        integrable_indicator_Ioi_zero_iff (T := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
          Set.Ioc_subset_Ioi_self, integrableOn_Ioc_zero_one_inv_cpow_iff]
      exact integrableOn_upperZetaRay h.rapidDecay_dual ((κ : ℂ) - s)
    · rw [mellin_cpow_smul, mellin_comp_inv, show -(s + -(κ : ℂ)) = (κ : ℂ) - s by ring,
        ← upperZetaRay_eq_mellin_indicator]
  have hm3 : HasMellin
      (fun t : ℝ ↦ R₀ • (Set.Ioc 0 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) t) s (R₀ / s) := by
    simpa only [(hasMellin_one_Ioc hs0).2, smul_eq_mul, mul_one_div] using
      hasMellin_const_smul (hasMellin_one_Ioc hs0).1 R₀
  have hm4 : HasMellin
      (fun t : ℝ ↦ Rinf • (Set.Ioc 0 1).indicator (fun u : ℝ ↦ (u : ℂ) ^ (-(κ : ℂ))) t) s
      (Rinf / (s + -(κ : ℂ))) := by
    simpa only [(hasMellin_cpow_Ioc (-(κ : ℂ)) hsκ).2, smul_eq_mul, mul_one_div] using
      hasMellin_const_smul (hasMellin_cpow_Ioc (-(κ : ℂ)) hsκ).1 Rinf
  have hcomb := hasMellin_add (hasMellin_sub (hasMellin_add hm1.1 hm2.1).1 hm3.1).1 hm4.1
  rw [(hasMellin_sub (hasMellin_add hm1.1 hm2.1).1 hm3.1).2, (hasMellin_add hm1.1 hm2.1).2,
    hm1.2, hm2.2, hm3.2, hm4.2] at hcomb
  have hae : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) •
      ((((Set.Ioi 1).indicator Θ t + (t : ℂ) ^ (-(κ : ℂ)) • ((Set.Ioi 1).indicator Θdual) t⁻¹) -
        R₀ • (Set.Ioc 0 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) t) +
        Rinf • (Set.Ioc 0 1).indicator (fun u : ℝ ↦ (u : ℂ) ^ (-(κ : ℂ))) t))
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • Θ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_ne_one_Ioi] with t ht ht1
    congr 1
    simp only [smul_eq_mul]
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · have hm_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, hlt.le⟩
      rw [Set.indicator_of_notMem (fun hm : 1 < t ↦ hlt.not_ge hm.le),
        Set.indicator_of_mem ((one_lt_inv₀ ht).mpr hlt), Set.indicator_of_mem hm_Ioc,
        Set.indicator_of_mem hm_Ioc, h.apply_eq ht]
      ring
    · rw [Set.indicator_of_mem hgt,
        Set.indicator_of_notMem (fun hm : 1 < t⁻¹ ↦ hm.not_ge (inv_le_one_of_one_le₀ hgt.le)),
        Set.indicator_of_notMem (fun hm : t ∈ Set.Ioc 0 1 ↦ hgt.not_ge hm.2),
        Set.indicator_of_notMem (fun hm : t ∈ Set.Ioc 0 1 ↦ hgt.not_ge hm.2)]
      ring
  refine ⟨hcomb.1.congr hae, ?_⟩
  rw [mellin, ← integral_congr_ae hae]
  change mellin _ s = _
  rw [hcomb.2, meromorphicSplitZeta]
  have hne : (κ : ℂ) - s ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hne' : s + -(κ : ℂ) ≠ 0 := fun h0 ↦ hne (by linear_combination -h0)
  field_simp [hne, hne']
  ring

/-- Absolute Mellin convergence `MellinConvergent Θ s` on the open right half-plane `κ < s.re`. -/
theorem mellinConvergent_of_isMatrixThetaPair {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) {s : ℂ} (hs : κ < s.re) :
    MellinConvergent Θ s := (hasMellin_theta_aux h hs).1

/-- Split-ray identity `mellin Θ s = meromorphicSplitZeta κ R₀ Rinf Θ Θdual s` for `κ < s.re`. -/
theorem mellin_eq_meromorphicSplitZeta {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) {s : ℂ} (hs : κ < s.re) :
    mellin Θ s = meromorphicSplitZeta κ R₀ Rinf Θ Θdual s := (hasMellin_theta_aux h hs).2

/-- Bundled `HasMellin` form of the split-ray decomposition on `κ < s.re`. -/
theorem hasMellin_meromorphicSplitZeta {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) {s : ℂ} (hs : κ < s.re) :
    HasMellin Θ s (meromorphicSplitZeta κ R₀ Rinf Θ Θdual s) := hasMellin_theta_aux h hs

/-- Complex differentiability of `meromorphicSplitZeta` away from `s = 0` and `s = κ`. -/
theorem differentiableAt_meromorphicSplitZeta {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) {s : ℂ} (hs₀ : s ≠ 0) (hsκ : s ≠ (κ : ℂ)) :
    DifferentiableAt ℂ (meromorphicSplitZeta κ R₀ Rinf Θ Θdual) s := by
  have hd1 := differentiable_upperZetaRay h.rapidDecay s
  have hd2 := (differentiable_upperZetaRay h.rapidDecay_dual ((κ : ℂ) - s)).comp s
    ((differentiableAt_const (κ : ℂ)).sub differentiableAt_id)
  have hd3 := (differentiableAt_const R₀).div differentiableAt_id hs₀
  have hd4 := (differentiableAt_const Rinf).div
    ((differentiableAt_const (κ : ℂ)).sub differentiableAt_id) (sub_ne_zero.mpr hsκ.symm)
  exact ((hd1.add hd2).sub hd3).sub hd4

/-- Holomorphicity of `meromorphicSplitZeta` on the punctured plane `({0, (κ : ℂ)} : Set ℂ)ᶜ`. -/
theorem differentiableOn_meromorphicSplitZeta {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) :
    DifferentiableOn ℂ (meromorphicSplitZeta κ R₀ Rinf Θ Θdual) ({0, (κ : ℂ)} : Set ℂ)ᶜ := by
  intro s hs
  rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  exact (differentiableAt_meromorphicSplitZeta h hs.1 hs.2).differentiableWithinAt

/-- Global functional equation `Z(κ - s) = Z_dual(s)` of `meromorphicSplitZeta` for all `s : ℂ`. -/
theorem meromorphicSplitZeta_func_eq (κ : ℝ) (R₀ Rinf : ℂ) (Θ Θdual : ℝ → ℂ) (s : ℂ) :
    meromorphicSplitZeta κ R₀ Rinf Θ Θdual ((κ : ℂ) - s) =
      meromorphicSplitZeta κ Rinf R₀ Θdual Θ s := by
  simp only [meromorphicSplitZeta, sub_sub_cancel]
  ring

/-- Residue limit `((κ : ℂ) - s) * meromorphicSplitZeta κ R₀ Rinf Θ Θdual s → -Rinf` as
`s → κ` (`s ≠ κ`). -/
theorem tendsto_sub_mul_meromorphicSplitZeta_nhdsNE_kappa {κ : ℝ} {R₀ Rinf : ℂ}
    {Θ Θdual : ℝ → ℂ} (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) :
    Tendsto (fun s : ℂ ↦ ((κ : ℂ) - s) * meromorphicSplitZeta κ R₀ Rinf Θ Θdual s)
      (nhdsWithin (κ : ℂ) {(κ : ℂ)}ᶜ) (𝓝 (-Rinf)) := by
  have hκ0 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.pos.ne'
  let hol : ℂ → ℂ := fun s ↦ upperZetaRay Θ s + upperZetaRay Θdual ((κ : ℂ) - s) - R₀ / s
  have hhol_cont : ContinuousAt hol (κ : ℂ) :=
    ((differentiable_upperZetaRay h.rapidDecay (κ : ℂ)).continuousAt.add
      ((differentiable_upperZetaRay h.rapidDecay_dual ((κ : ℂ) - (κ : ℂ))).comp (κ : ℂ)
        ((differentiableAt_const (κ : ℂ)).sub differentiableAt_id)).continuousAt).sub
      (continuousAt_const.div continuousAt_id hκ0)
  have hsub_cont : ContinuousAt (fun s : ℂ ↦ (κ : ℂ) - s) (κ : ℂ) :=
    (continuous_const.sub continuous_id).continuousAt
  have hlim : Tendsto (fun s : ℂ ↦ ((κ : ℂ) - s) * hol s - Rinf) (𝓝 (κ : ℂ)) (𝓝 (-Rinf)) := by
    simpa [sub_self, zero_mul, zero_sub] using (hsub_cont.tendsto.mul hhol_cont.tendsto).sub_const
      Rinf
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : (κ : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs).symm
  dsimp only [hol, meromorphicSplitZeta]
  field_simp [hne]

/-- Polar obstruction at `s = κ`: if `Rinf ≠ 0`, `meromorphicSplitZeta` is not continuous at `κ`. -/
theorem not_continuousAt_meromorphicSplitZeta_kappa {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) (hR : Rinf ≠ 0) :
    ¬ ContinuousAt (meromorphicSplitZeta κ R₀ Rinf Θ Θdual) (κ : ℂ) := by
  intro hcont
  have hsub_cont : ContinuousAt (fun s : ℂ ↦ (κ : ℂ) - s) (κ : ℂ) :=
    (continuous_const.sub continuous_id).continuousAt
  have hfull : Tendsto (fun s : ℂ ↦ ((κ : ℂ) - s) * meromorphicSplitZeta κ R₀ Rinf Θ Θdual s)
      (𝓝 (κ : ℂ)) (𝓝 0) := by
    simpa [sub_self, zero_mul] using hsub_cont.tendsto.mul hcont.tendsto
  have hneBot : (nhdsWithin (κ : ℂ) {(κ : ℂ)}ᶜ).NeBot := NormedField.nhdsNE_neBot (κ : ℂ)
  exact hR (neg_eq_zero.mp (tendsto_nhds_unique
    (tendsto_sub_mul_meromorphicSplitZeta_nhdsNE_kappa h) (hfull.mono_left nhdsWithin_le_nhds)))

/-- Polar obstruction at `s = κ`: if `Rinf ≠ 0`, `meromorphicSplitZeta` is not differentiable
at `κ`. -/
theorem not_differentiableAt_meromorphicSplitZeta_kappa {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) (hR : Rinf ≠ 0) :
    ¬ DifferentiableAt ℂ (meromorphicSplitZeta κ R₀ Rinf Θ Θdual) (κ : ℂ) :=
  fun hd ↦ not_continuousAt_meromorphicSplitZeta_kappa h hR hd.continuousAt

/-- Residue limit `s * meromorphicSplitZeta κ R₀ Rinf Θ Θdual s → -R₀` as `s → 0` (`s ≠ 0`). -/
theorem tendsto_mul_meromorphicSplitZeta_nhdsNE_zero {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) :
    Tendsto (fun s : ℂ ↦ s * meromorphicSplitZeta κ R₀ Rinf Θ Θdual s)
      (nhdsWithin 0 {0}ᶜ) (𝓝 (-R₀)) := by
  have hκ0 : (κ : ℂ) - 0 ≠ 0 := by
    rw [sub_zero]
    exact Complex.ofReal_ne_zero.mpr h.pos.ne'
  let hol : ℂ → ℂ :=
    fun s ↦ upperZetaRay Θ s + upperZetaRay Θdual ((κ : ℂ) - s) - Rinf / ((κ : ℂ) - s)
  have hhol_cont : ContinuousAt hol 0 :=
    ((differentiable_upperZetaRay h.rapidDecay 0).continuousAt.add
      ((differentiable_upperZetaRay h.rapidDecay_dual ((κ : ℂ) - 0)).comp 0
        ((differentiableAt_const (κ : ℂ)).sub differentiableAt_id)).continuousAt).sub
      (continuousAt_const.div (continuous_const.sub continuous_id).continuousAt hκ0)
  have hid_cont : ContinuousAt (fun s : ℂ ↦ s) 0 := continuous_id.continuousAt
  have hlim : Tendsto (fun s : ℂ ↦ s * hol s - R₀) (𝓝 0) (𝓝 (-R₀)) := by
    simpa [zero_mul, zero_sub] using (hid_cont.tendsto.mul hhol_cont.tendsto).sub_const R₀
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
  dsimp only [hol, meromorphicSplitZeta]
  field_simp [hne]
  ring

/-- Polar obstruction at `s = 0`: if `R₀ ≠ 0`, `meromorphicSplitZeta` is not continuous at `0`. -/
theorem not_continuousAt_meromorphicSplitZeta_zero {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) (hR : R₀ ≠ 0) :
    ¬ ContinuousAt (meromorphicSplitZeta κ R₀ Rinf Θ Θdual) 0 := by
  intro hcont
  have hid_cont : ContinuousAt (fun s : ℂ ↦ s) 0 := continuous_id.continuousAt
  have hfull : Tendsto (fun s : ℂ ↦ s * meromorphicSplitZeta κ R₀ Rinf Θ Θdual s)
      (𝓝 0) (𝓝 0) := by
    simpa [zero_mul] using hid_cont.tendsto.mul hcont.tendsto
  have hneBot : (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ).NeBot := NormedField.nhdsNE_neBot (0 : ℂ)
  exact hR (neg_eq_zero.mp (tendsto_nhds_unique
    (tendsto_mul_meromorphicSplitZeta_nhdsNE_zero h) (hfull.mono_left nhdsWithin_le_nhds)))

/-- Polar obstruction at `s = 0`: if `R₀ ≠ 0`, `meromorphicSplitZeta` is not differentiable
at `0`. -/
theorem not_differentiableAt_meromorphicSplitZeta_zero {κ : ℝ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ R₀ Rinf Θ Θdual) (hR : R₀ ≠ 0) :
    ¬ DifferentiableAt ℂ (meromorphicSplitZeta κ R₀ Rinf Θ Θdual) 0 :=
  fun hd ↦ not_continuousAt_meromorphicSplitZeta_zero h hR hd.continuousAt

/-! ### Cuspidal entireness and rank-`n` unitary shift -/
/-- The cuspidal split zeta integral `upperZetaRay Θ s + upperZetaRay Θdual (κ - s)` when
`R₀ = Rinf = 0`. -/
noncomputable def cuspidalSplitZeta (κ : ℝ) (Θ Θdual : ℝ → ℂ) (s : ℂ) : ℂ :=
  upperZetaRay Θ s + upperZetaRay Θdual ((κ : ℂ) - s)

/-- `cuspidalSplitZeta` coincides with `meromorphicSplitZeta` at `R₀ = Rinf = 0`. -/
@[scoped simp] theorem cuspidalSplitZeta_eq_meromorphicSplitZeta (κ : ℝ) (Θ Θdual : ℝ → ℂ) (s : ℂ) :
    meromorphicSplitZeta κ 0 0 Θ Θdual s = cuspidalSplitZeta κ Θ Θdual s := by
  simp [meromorphicSplitZeta, cuspidalSplitZeta]

/-- The rank-`n` unitary-normalized cuspidal zeta integral
`cuspidalSplitZeta n Θ Θdual (s + (n - 1) / 2)`. -/
noncomputable def unitaryCuspidalZeta (n : ℕ) (Θ Θdual : ℝ → ℂ) (s : ℂ) : ℂ :=
  cuspidalSplitZeta (n : ℝ) Θ Θdual (s + ((n : ℂ) - 1) / 2)

/-- At rank `n = 1`, the unitary shift `(n - 1) / 2` vanishes. -/
@[scoped simp] theorem unitaryCuspidalZeta_one (Θ Θdual : ℝ → ℂ) (s : ℂ) :
    unitaryCuspidalZeta 1 Θ Θdual s = cuspidalSplitZeta 1 Θ Θdual s := by
  simp [unitaryCuspidalZeta]

/-- Any `IsMatrixThetaPair` of natural weight `κ = (n : ℝ)` satisfies `1 ≤ n`. -/
theorem one_le_of_isMatrixThetaPair_nat {n : ℕ} {R₀ Rinf : ℂ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair (n : ℝ) R₀ Rinf Θ Θdual) : 1 ≤ n :=
  Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp h.pos.ne')

/-- Global entireness of `cuspidalSplitZeta κ Θ Θdual` on `ℂ` under rapid upper decay. -/
theorem differentiable_cuspidalSplitZeta {Θ Θdual : ℝ → ℂ} (hΘ : HasRapidUpperDecay Θ)
    (hΘdual : HasRapidUpperDecay Θdual) (κ : ℝ) :
    Differentiable ℂ (cuspidalSplitZeta κ Θ Θdual) := fun s ↦
  (differentiable_upperZetaRay hΘ s).add
    ((differentiable_upperZetaRay hΘdual ((κ : ℂ) - s)).comp s
      ((differentiableAt_const (κ : ℂ)).sub differentiableAt_id))

/-- Global entireness of `cuspidalSplitZeta` for a cuspidal matrix theta pair (`R₀ = Rinf = 0`). -/
theorem IsMatrixThetaPair.differentiable_cuspidalSplitZeta {κ : ℝ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ 0 0 Θ Θdual) :
    Differentiable ℂ (cuspidalSplitZeta κ Θ Θdual) :=
  Automorphic.AdelicMatrixZeta.differentiable_cuspidalSplitZeta h.rapidDecay h.rapidDecay_dual κ

/-- Uniform boundedness of `cuspidalSplitZeta` on every closed vertical strip `σ₁ ≤ s.re ≤ σ₂`. -/
theorem exists_norm_cuspidalSplitZeta_le_of_strip {Θ Θdual : ℝ → ℂ}
    (hΘ : HasRapidUpperDecay Θ) (hΘdual : HasRapidUpperDecay Θdual) (κ σ₁ σ₂ : ℝ) :
    ∃ B > 0, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖cuspidalSplitZeta κ Θ Θdual s‖ ≤ B := by
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_norm_upperZetaRay_le_of_re_le hΘ σ₂
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_norm_upperZetaRay_le_of_re_le hΘdual (κ - σ₁)
  refine ⟨B₁ + B₂, add_pos hB₁ hB₂, fun s hs₁ hs₂ ↦ ?_⟩
  have hdual_re : ((κ : ℂ) - s).re ≤ κ - σ₁ := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  exact (norm_add_le _ _).trans (add_le_add (hb₁ s hs₂) (hb₂ ((κ : ℂ) - s) hdual_re))

/-- Right half-plane Mellin identity `mellin Θ s = cuspidalSplitZeta κ Θ Θdual s`
for `κ < s.re`. -/
theorem mellin_eq_cuspidalSplitZeta {κ : ℝ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair κ 0 0 Θ Θdual) {s : ℂ} (hs : κ < s.re) :
    mellin Θ s = cuspidalSplitZeta κ Θ Θdual s := by
  rw [mellin_eq_meromorphicSplitZeta h hs, cuspidalSplitZeta_eq_meromorphicSplitZeta]

/-- Global functional equation of `cuspidalSplitZeta` under `s ↦ κ - s`. -/
theorem cuspidalSplitZeta_func_eq (κ : ℝ) (Θ Θdual : ℝ → ℂ) (s : ℂ) :
    cuspidalSplitZeta κ Θ Θdual ((κ : ℂ) - s) = cuspidalSplitZeta κ Θdual Θ s := by
  simp only [cuspidalSplitZeta, sub_sub_cancel, add_comm]

/-- Global entireness of the rank-`n` unitary cuspidal zeta integral on all of `ℂ`. -/
theorem differentiable_unitaryCuspidalZeta {n : ℕ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair (n : ℝ) 0 0 Θ Θdual) :
    Differentiable ℂ (unitaryCuspidalZeta n Θ Θdual) := fun s ↦
  (h.differentiable_cuspidalSplitZeta (s + ((n : ℂ) - 1) / 2)).comp s
    (differentiableAt_id.add (differentiableAt_const _))

/-- Uniform boundedness of `unitaryCuspidalZeta n Θ Θdual` on every closed vertical strip
`σ₁ ≤ s.re ≤ σ₂`. -/
theorem exists_norm_unitaryCuspidalZeta_le_of_strip {n : ℕ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair (n : ℝ) 0 0 Θ Θdual) (σ₁ σ₂ : ℝ) :
    ∃ B > 0, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖unitaryCuspidalZeta n Θ Θdual s‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := exists_norm_cuspidalSplitZeta_le_of_strip h.rapidDecay h.rapidDecay_dual
    (n : ℝ) (σ₁ + ((n : ℝ) - 1) / 2) (σ₂ + ((n : ℝ) - 1) / 2)
  refine ⟨B, hB, fun s hs₁ hs₂ ↦ hb (s + ((n : ℂ) - 1) / 2) ?_ ?_⟩
  · simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re,
      Complex.one_re]
    linarith
  · simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re,
      Complex.one_re]
    linarith

/-- Mellin convergence of `Θ` at `s + (n - 1) / 2` for `(n + 1) / 2 < s.re`. -/
theorem mellinConvergent_unitary_shift {n : ℕ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair (n : ℝ) 0 0 Θ Θdual) {s : ℂ} (hs : ((n : ℝ) + 1) / 2 < s.re) :
    MellinConvergent Θ (s + ((n : ℂ) - 1) / 2) := by
  refine mellinConvergent_of_isMatrixThetaPair h ?_
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re,
    Complex.one_re]
  linarith

/-- Right half-plane Mellin identity `unitaryCuspidalZeta n Θ Θdual s = mellin Θ (s + (n - 1) / 2)`
for `(n + 1) / 2 < s.re`. -/
theorem unitaryCuspidalZeta_eq_mellin {n : ℕ} {Θ Θdual : ℝ → ℂ}
    (h : IsMatrixThetaPair (n : ℝ) 0 0 Θ Θdual) {s : ℂ} (hs : ((n : ℝ) + 1) / 2 < s.re) :
    unitaryCuspidalZeta n Θ Θdual s = mellin Θ (s + ((n : ℂ) - 1) / 2) := by
  symm
  refine mellin_eq_cuspidalSplitZeta h ?_
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re,
    Complex.one_re]
  linarith

/-- Unitary functional equation `Z_unit(1 - s) = Z_unit_dual(s)` for all `s : ℂ`. -/
theorem unitaryCuspidalZeta_func_eq (n : ℕ) (Θ Θdual : ℝ → ℂ) (s : ℂ) :
    unitaryCuspidalZeta n Θ Θdual (1 - s) = unitaryCuspidalZeta n Θdual Θ s := by
  rw [unitaryCuspidalZeta, unitaryCuspidalZeta]
  have harg : (1 - s) + ((n : ℂ) - 1) / 2 = ((n : ℝ) : ℂ) - (s + ((n : ℂ) - 1) / 2) := by
    rw [Complex.ofReal_natCast]
    ring
  rw [harg, cuspidalSplitZeta_func_eq]

/-- Symmetry at the unitary critical center `s = 1 / 2`. -/
theorem unitaryCuspidalZeta_half (n : ℕ) (Θ Θdual : ℝ → ℂ) :
    unitaryCuspidalZeta n Θ Θdual (1 / 2) = unitaryCuspidalZeta n Θdual Θ (1 / 2) := by
  have h := unitaryCuspidalZeta_func_eq n Θ Θdual (1 / 2)
  rwa [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at h

/-! ### Explicit rank-`2` self-dual, rank-`3` non-self-dual, and non-cuspidal polar producers -/
private lemma continuousOn_exp_bessel_kernel (k : ℕ) (a b : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (((t ^ k)⁻¹ * Real.exp (-Real.pi * (a * t + b * t⁻¹)) : ℝ) : ℂ))
      (Set.Ioi 0) := by
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Ioi 0) :=
    continuousOn_inv₀.mono fun t (ht : 0 < t) ↦ ht.ne'
  have hpow_inv : ContinuousOn (fun t : ℝ ↦ (t ^ k)⁻¹) (Set.Ioi 0) :=
    (continuousOn_id.pow k).inv₀ fun t (ht : 0 < t) ↦ pow_ne_zero k ht.ne'
  exact hpow_inv.mul (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul
      ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hinv))))

private lemma hasRapidUpperDecay_exp_bessel_kernel (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    HasRapidUpperDecay
      (fun t : ℝ ↦ (((t ^ k)⁻¹ * Real.exp (-Real.pi * (a * t + b * t⁻¹)) : ℝ) : ℂ)) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (((t ^ k)⁻¹ * Real.exp (-Real.pi * (a * t + b * t⁻¹)) : ℝ) : ℂ))
      (Set.Ici 1) :=
    (continuousOn_exp_bessel_kernel k a b).mono (fun t (ht : 1 ≤ t) ↦ zero_lt_one.trans_le ht)
  refine ⟨hcont, 1, a * Real.pi, zero_lt_one, mul_pos ha Real.pi_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hinv_le : (t ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht)
  have hexp_le : Real.exp (-Real.pi * (a * t + b * t⁻¹)) ≤ Real.exp (-(a * Real.pi) * t) := by
    apply Real.exp_le_exp.mpr
    have hbt : 0 ≤ b * t⁻¹ := mul_nonneg hb (inv_nonneg.mpr ht_pos.le)
    nlinarith [Real.pi_pos]
  rw [Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg ht_pos.le k)) (Real.exp_pos _).le), one_mul]
  exact (mul_le_mul hinv_le hexp_le (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)

private lemma re_upperZetaRay_ofReal_eq {H : ℝ → ℝ}
    (hH : HasRapidUpperDecay (fun t ↦ (H t : ℂ))) (σ : ℝ) :
    (upperZetaRay (fun t ↦ (H t : ℂ)) (σ : ℂ)).re =
      ∫ t in Set.Ioi (1 : ℝ), H t * t ^ (σ - 1) := by
  have hint := integrableOn_upperZetaRay hH (σ : ℂ)
  rw [upperZetaRay, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := zero_lt_one.trans ht
  rw [Complex.reCLM_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow ht_pos.le, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

private lemma integrableOn_ofReal_nonneg_upperZetaRay {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 1 < t → 0 ≤ f t) (hH : HasRapidUpperDecay (fun t ↦ (f t : ℂ))) (σ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ f t * t ^ (σ - 1)) (Set.Ioi (1 : ℝ)) := by
  refine (integrableOn_norm_upperZetaRay hH σ).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Complex.norm_real, Real.norm_of_nonneg (hf t ht)]

private lemma le_setIntegral_Ioi_of_le_on_Ioc {g : ℝ → ℝ} {a b m : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hint : IntegrableOn g (Set.Ioi (1 : ℝ))) (hnn : ∀ t : ℝ, 1 < t → 0 ≤ g t)
    (hlow : ∀ t ∈ Set.Ioc a b, m ≤ g t) :
    (b - a) * m ≤ ∫ t in Set.Ioi (1 : ℝ), g t := by
  have hsub : Set.Ioc a b ⊆ Set.Ioi (1 : ℝ) := fun t ht ↦ ha.trans_lt ht.1
  calc (b - a) * m
      = ∫ _ in Set.Ioc a b, m := by
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
    _ ≤ ∫ t in Set.Ioc a b, g t := setIntegral_mono_on
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hint.mono_set hsub)
        measurableSet_Ioc hlow
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), g t := setIntegral_mono_set hint
        ((ae_restrict_mem measurableSet_Ioi).mono hnn) (Eventually.of_forall hsub)

/-- Explicit rank-`2` self-dual cuspidal theta kernel `Θ₂(t) = t⁻¹ * exp (-π * (t + t⁻¹))`. -/
noncomputable def cuspidalThetaTwo (t : ℝ) : ℂ :=
  ((t⁻¹ * Real.exp (-Real.pi * (t + t⁻¹)) : ℝ) : ℂ)

/-- Rapid upper decay of `cuspidalThetaTwo` on `[1, ∞)` with decay rate `π`. -/
theorem hasRapidUpperDecay_cuspidalThetaTwo : HasRapidUpperDecay cuspidalThetaTwo := by
  have heq : cuspidalThetaTwo =
      fun t : ℝ ↦ (((t ^ 1)⁻¹ * Real.exp (-Real.pi * (1 * t + 1 * t⁻¹)) : ℝ) : ℂ) :=
    funext fun t ↦ by simp [cuspidalThetaTwo]
  exact heq ▸ hasRapidUpperDecay_exp_bessel_kernel 1 zero_lt_one zero_le_one

/-- Weight-`2` inversion `cuspidalThetaTwo t = t ^ (-2) * cuspidalThetaTwo t⁻¹` for `t > 0`. -/
theorem cuspidalThetaTwo_inversion {t : ℝ} (ht : 0 < t) :
    cuspidalThetaTwo t = (t : ℂ) ^ (-(2 : ℂ)) * cuspidalThetaTwo t⁻¹ := by
  have hcpow : (t : ℂ) ^ (-(2 : ℂ)) = ((t ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [show -(2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow ht.le]
  rw [hcpow, cuspidalThetaTwo, cuspidalThetaTwo, ← Complex.ofReal_mul]
  congr 1
  rw [inv_inv, Real.rpow_neg ht.le, Real.rpow_two, add_comm t⁻¹ t]
  field_simp [ht.ne']

/-- `cuspidalThetaTwo` forms a self-dual cuspidal `IsMatrixThetaPair` of rank `n = 2`. -/
theorem isMatrixThetaPair_cuspidalThetaTwo :
    IsMatrixThetaPair ((2 : ℕ) : ℝ) 0 0 cuspidalThetaTwo cuspidalThetaTwo := by
  have heq : cuspidalThetaTwo =
      fun t : ℝ ↦ (((t ^ 1)⁻¹ * Real.exp (-Real.pi * (1 * t + 1 * t⁻¹)) : ℝ) : ℂ) :=
    funext fun t ↦ by simp [cuspidalThetaTwo]
  have hcont : ContinuousOn cuspidalThetaTwo (Set.Ioi 0) :=
    heq ▸ continuousOn_exp_bessel_kernel 1 1 1
  refine ⟨by norm_num, hcont, hcont, hasRapidUpperDecay_cuspidalThetaTwo,
    hasRapidUpperDecay_cuspidalThetaTwo, fun t ht ↦ ?_⟩
  simpa using cuspidalThetaTwo_inversion ht

/-- Global entireness of the rank-`2` unitary zeta function of `cuspidalThetaTwo`. -/
theorem differentiable_unitaryCuspidalZeta_two :
    Differentiable ℂ (unitaryCuspidalZeta 2 cuspidalThetaTwo cuspidalThetaTwo) :=
  differentiable_unitaryCuspidalZeta isMatrixThetaPair_cuspidalThetaTwo

/-- Self-dual unitary functional equation at `n = 2` for `cuspidalThetaTwo`. -/
theorem unitaryCuspidalZeta_two_func_eq (s : ℂ) :
    unitaryCuspidalZeta 2 cuspidalThetaTwo cuspidalThetaTwo (1 - s) =
      unitaryCuspidalZeta 2 cuspidalThetaTwo cuspidalThetaTwo s :=
  unitaryCuspidalZeta_func_eq 2 cuspidalThetaTwo cuspidalThetaTwo s

/-- Strict positivity `0 < (unitaryCuspidalZeta 2 cuspidalThetaTwo cuspidalThetaTwo 1).re` on the
edge line `s = 1`. -/
theorem re_unitaryCuspidalZeta_two_one_pos :
    0 < (unitaryCuspidalZeta 2 cuspidalThetaTwo cuspidalThetaTwo 1).re := by
  have hshift : (1 : ℂ) + (((2 : ℕ) : ℂ) - 1) / 2 = ((3 / 2 : ℝ) : ℂ) := by norm_num
  have hdual_shift : (((2 : ℕ) : ℝ) : ℂ) - ((3 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  let f₂ : ℝ → ℝ := fun t ↦ t⁻¹ * Real.exp (-Real.pi * (t + t⁻¹))
  have hf₂_eq : cuspidalThetaTwo = fun t ↦ (f₂ t : ℂ) := rfl
  rw [unitaryCuspidalZeta, cuspidalSplitZeta, hshift, hdual_shift, Complex.add_re, hf₂_eq,
    re_upperZetaRay_ofReal_eq hasRapidUpperDecay_cuspidalThetaTwo (3 / 2),
    re_upperZetaRay_ofReal_eq hasRapidUpperDecay_cuspidalThetaTwo (1 / 2)]
  have hnonneg2 : 0 ≤ ∫ t in Set.Ioi (1 : ℝ), f₂ t * t ^ ((1 / 2 : ℝ) - 1) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
      have ht_pos : 0 < t := zero_lt_one.trans ht
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr ht_pos.le) (Real.exp_pos _).le)
        (Real.rpow_nonneg ht_pos.le _)
  have hint1 := integrableOn_ofReal_nonneg_upperZetaRay
    (fun t ht ↦ mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans ht).le) (Real.exp_pos _).le)
    hasRapidUpperDecay_cuspidalThetaTwo (3 / 2)
  have hlow := le_setIntegral_Ioi_of_le_on_Ioc le_rfl one_le_two hint1
    (fun t ht ↦ by
      have ht_pos : 0 < t := zero_lt_one.trans ht
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr ht_pos.le) (Real.exp_pos _).le)
        (Real.rpow_nonneg ht_pos.le _))
    (m := (1 / 2 : ℝ) * Real.exp (-3 * Real.pi)) fun t ht ↦ by
      have hinv_ge : (1 / 2 : ℝ) ≤ t⁻¹ :=
        one_div (2 : ℝ) ▸ inv_anti₀ (zero_lt_one.trans ht.1) ht.2
      have hexp_ge : Real.exp (-3 * Real.pi) ≤ Real.exp (-Real.pi * (t + t⁻¹)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, ht.2, inv_le_one_of_one_le₀ ht.1.le])
      have hpow_ge : 1 ≤ t ^ ((3 / 2 : ℝ) - 1) := Real.one_le_rpow ht.1.le (by norm_num)
      exact (mul_one _).symm.trans_le (mul_le_mul
        (mul_le_mul hinv_ge hexp_ge (Real.exp_pos _).le (by positivity)) hpow_ge zero_le_one
        (mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans ht.1).le) (Real.exp_pos _).le))
  have hm_pos : 0 < (2 - 1 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-3 * Real.pi)) := by positivity
  linarith

/-- Nonvanishing `unitaryCuspidalZeta 2 cuspidalThetaTwo cuspidalThetaTwo 1 ≠ 0`. -/
theorem unitaryCuspidalZeta_two_one_ne_zero :
    unitaryCuspidalZeta 2 cuspidalThetaTwo cuspidalThetaTwo 1 ≠ 0 :=
  fun h0 ↦ re_unitaryCuspidalZeta_two_one_pos.ne' (Complex.zero_re ▸ congr_arg Complex.re h0)

/-- Explicit rank-`3` cuspidal kernel `Θ₃(t) = t⁻¹ * exp (-π * (2 * t + t⁻¹))`. -/
noncomputable def cuspidalThetaThree (t : ℝ) : ℂ :=
  ((t⁻¹ * Real.exp (-Real.pi * (2 * t + t⁻¹)) : ℝ) : ℂ)

/-- Contragredient rank-`3` dual kernel `Θ₃dual(t) = (t ^ 2)⁻¹ * exp (-π * (t + 2 * t⁻¹))`. -/
noncomputable def cuspidalThetaThreeDual (t : ℝ) : ℂ :=
  (((t ^ 2)⁻¹ * Real.exp (-Real.pi * (t + 2 * t⁻¹)) : ℝ) : ℂ)

/-- Rapid upper decay of `cuspidalThetaThree` on `[1, ∞)` with decay rate `2 * π`. -/
theorem hasRapidUpperDecay_cuspidalThetaThree : HasRapidUpperDecay cuspidalThetaThree := by
  have heq : cuspidalThetaThree =
      fun t : ℝ ↦ (((t ^ 1)⁻¹ * Real.exp (-Real.pi * (2 * t + 1 * t⁻¹)) : ℝ) : ℂ) :=
    funext fun t ↦ by simp [cuspidalThetaThree]
  exact heq ▸ hasRapidUpperDecay_exp_bessel_kernel 1 zero_lt_two zero_le_one

/-- Rapid upper decay of `cuspidalThetaThreeDual` on `[1, ∞)` with decay rate `π`. -/
theorem hasRapidUpperDecay_cuspidalThetaThreeDual : HasRapidUpperDecay cuspidalThetaThreeDual := by
  have heq : cuspidalThetaThreeDual =
      fun t : ℝ ↦ (((t ^ 2)⁻¹ * Real.exp (-Real.pi * (1 * t + 2 * t⁻¹)) : ℝ) : ℂ) :=
    funext fun t ↦ by simp [cuspidalThetaThreeDual]
  exact heq ▸ hasRapidUpperDecay_exp_bessel_kernel 2 zero_lt_one zero_le_two

/-- Weight-`3` inversion `cuspidalThetaThree t = t ^ (-3) * cuspidalThetaThreeDual t⁻¹`
for `t > 0`. -/
theorem cuspidalThetaThree_inversion {t : ℝ} (ht : 0 < t) :
    cuspidalThetaThree t = (t : ℂ) ^ (-(3 : ℂ)) * cuspidalThetaThreeDual t⁻¹ := by
  have hcpow : (t : ℂ) ^ (-(3 : ℂ)) = ((t ^ (-3 : ℝ) : ℝ) : ℂ) := by
    rw [show -(3 : ℂ) = ((-3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow ht.le]
  rw [hcpow, cuspidalThetaThree, cuspidalThetaThreeDual, ← Complex.ofReal_mul]
  congr 1
  have hrpow3 : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ :=
    Real.rpow_neg ht.le 3 ▸ congr_arg Inv.inv (Real.rpow_natCast t 3)
  rw [hrpow3, inv_inv, show -Real.pi * (t⁻¹ + 2 * t) = -Real.pi * (2 * t + t⁻¹) by ring]
  field_simp [ht.ne']

/-- `(cuspidalThetaThree, cuspidalThetaThreeDual)` forms a cuspidal `IsMatrixThetaPair` of rank
`n = 3`. -/
theorem isMatrixThetaPair_cuspidalThetaThree :
    IsMatrixThetaPair ((3 : ℕ) : ℝ) 0 0 cuspidalThetaThree cuspidalThetaThreeDual := by
  have heq₁ : cuspidalThetaThree =
      fun t : ℝ ↦ (((t ^ 1)⁻¹ * Real.exp (-Real.pi * (2 * t + 1 * t⁻¹)) : ℝ) : ℂ) :=
    funext fun t ↦ by simp [cuspidalThetaThree]
  have heq₂ : cuspidalThetaThreeDual =
      fun t : ℝ ↦ (((t ^ 2)⁻¹ * Real.exp (-Real.pi * (1 * t + 2 * t⁻¹)) : ℝ) : ℂ) :=
    funext fun t ↦ by simp [cuspidalThetaThreeDual]
  refine ⟨by norm_num, heq₁ ▸ continuousOn_exp_bessel_kernel 1 2 1,
    heq₂ ▸ continuousOn_exp_bessel_kernel 2 1 2, hasRapidUpperDecay_cuspidalThetaThree,
    hasRapidUpperDecay_cuspidalThetaThreeDual, fun t ht ↦ ?_⟩
  simpa using cuspidalThetaThree_inversion ht

private lemma thetaThree_real_lt_dual_of_one_lt {t : ℝ} (ht : 1 < t) :
    t⁻¹ * Real.exp (-Real.pi * (2 * t + t⁻¹)) <
      (t ^ 2)⁻¹ * Real.exp (-Real.pi * (t + 2 * t⁻¹)) := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hpoly : 0 < (t - 1) * ((Real.pi - 1) * t + Real.pi) :=
    mul_pos (sub_pos.mpr ht) (by nlinarith [Real.pi_gt_three])
  have hident : t * (Real.pi * (t - t⁻¹) + 1 - t) = (t - 1) * ((Real.pi - 1) * t + Real.pi) := by
    field_simp [ht_pos.ne']
    ring
  have hexp_gt : t < Real.exp (Real.pi * (t - t⁻¹)) :=
    (by linarith [show 0 < Real.pi * (t - t⁻¹) + 1 - t by nlinarith] :
      t < Real.pi * (t - t⁻¹) + 1).trans_le (Real.add_one_le_exp (Real.pi * (t - t⁻¹)))
  have hmul := mul_lt_mul_of_pos_right hexp_gt
    (by positivity : 0 < (t ^ 2)⁻¹ * Real.exp (-Real.pi * (2 * t + t⁻¹)))
  have hlhs : t * ((t ^ 2)⁻¹ * Real.exp (-Real.pi * (2 * t + t⁻¹))) =
      t⁻¹ * Real.exp (-Real.pi * (2 * t + t⁻¹)) := by field_simp [ht_pos.ne']
  have hrhs : Real.exp (Real.pi * (t - t⁻¹)) * ((t ^ 2)⁻¹ * Real.exp (-Real.pi * (2 * t + t⁻¹))) =
      (t ^ 2)⁻¹ * Real.exp (-Real.pi * (t + 2 * t⁻¹)) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rwa [hlhs, hrhs] at hmul

/-- Non-self-duality `cuspidalThetaThree ≠ cuspidalThetaThreeDual` (witnessed at `t = 2`). -/
theorem cuspidalThetaThree_ne_dual : cuspidalThetaThree ≠ cuspidalThetaThreeDual := by
  intro heq
  have h2 := congr_arg (fun f : ℝ → ℂ ↦ (f 2).re) heq
  simp only [cuspidalThetaThree, cuspidalThetaThreeDual, Complex.ofReal_re] at h2
  exact (thetaThree_real_lt_dual_of_one_lt one_lt_two).ne h2

/-- Global entireness of the rank-`3` unitary zeta function of `(cuspidalThetaThree,
cuspidalThetaThreeDual)`. -/
theorem differentiable_unitaryCuspidalZeta_three :
    Differentiable ℂ (unitaryCuspidalZeta 3 cuspidalThetaThree cuspidalThetaThreeDual) :=
  differentiable_unitaryCuspidalZeta isMatrixThetaPair_cuspidalThetaThree

/-- Strict separation of the rank-`3` unitary zeta function from its contragredient dual
at `s = 2`. -/
theorem re_unitaryCuspidalZeta_three_two_lt_dual :
    (unitaryCuspidalZeta 3 cuspidalThetaThree cuspidalThetaThreeDual 2).re <
      (unitaryCuspidalZeta 3 cuspidalThetaThreeDual cuspidalThetaThree 2).re := by
  have hshift : (2 : ℂ) + (((3 : ℕ) : ℂ) - 1) / 2 = ((3 : ℝ) : ℂ) := by norm_num
  have hdual_shift : (((3 : ℕ) : ℝ) : ℂ) - ((3 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by norm_num
  let f₃ : ℝ → ℝ := fun t ↦ t⁻¹ * Real.exp (-Real.pi * (2 * t + t⁻¹))
  let g₃ : ℝ → ℝ := fun t ↦ (t ^ 2)⁻¹ * Real.exp (-Real.pi * (t + 2 * t⁻¹))
  have hf₃_eq : cuspidalThetaThree = fun t ↦ (f₃ t : ℂ) := rfl
  have hg₃_eq : cuspidalThetaThreeDual = fun t ↦ (g₃ t : ℂ) := rfl
  rw [unitaryCuspidalZeta, unitaryCuspidalZeta, cuspidalSplitZeta, cuspidalSplitZeta,
    hshift, hdual_shift, Complex.add_re, Complex.add_re, hf₃_eq, hg₃_eq,
    re_upperZetaRay_ofReal_eq hasRapidUpperDecay_cuspidalThetaThree 3,
    re_upperZetaRay_ofReal_eq hasRapidUpperDecay_cuspidalThetaThreeDual 0,
    re_upperZetaRay_ofReal_eq hasRapidUpperDecay_cuspidalThetaThreeDual 3,
    re_upperZetaRay_ofReal_eq hasRapidUpperDecay_cuspidalThetaThree 0]
  have hf_nn : ∀ t : ℝ, 1 < t → 0 ≤ f₃ t := fun t ht ↦
    mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans ht).le) (Real.exp_pos _).le
  have hg_nn : ∀ t : ℝ, 1 < t → 0 ≤ g₃ t := fun t _ ↦
    mul_nonneg (inv_nonneg.mpr (sq_nonneg t)) (Real.exp_pos _).le
  have hf3_int := integrableOn_ofReal_nonneg_upperZetaRay hf_nn
    hasRapidUpperDecay_cuspidalThetaThree 3
  have hg3_int := integrableOn_ofReal_nonneg_upperZetaRay hg_nn
    hasRapidUpperDecay_cuspidalThetaThreeDual 3
  have hf0_int := integrableOn_ofReal_nonneg_upperZetaRay hf_nn
    hasRapidUpperDecay_cuspidalThetaThree 0
  have hg0_int := integrableOn_ofReal_nonneg_upperZetaRay hg_nn
    hasRapidUpperDecay_cuspidalThetaThreeDual 0
  have hdiff_int : IntegrableOn
      (fun t : ℝ ↦ (g₃ t - f₃ t) * (t ^ ((3 : ℝ) - 1) - t ^ ((0 : ℝ) - 1)))
      (Set.Ioi (1 : ℝ)) := ((hg3_int.sub hf3_int).sub (hg0_int.sub hf0_int)).congr_fun
      (fun _ _ ↦ by
        simp only [Pi.sub_apply]
        ring) measurableSet_Ioi
  have hdiff_eq :
      ((∫ t in Set.Ioi (1 : ℝ), g₃ t * t ^ ((3 : ℝ) - 1)) +
        ∫ t in Set.Ioi (1 : ℝ), f₃ t * t ^ ((0 : ℝ) - 1)) -
      ((∫ t in Set.Ioi (1 : ℝ), f₃ t * t ^ ((3 : ℝ) - 1)) +
        ∫ t in Set.Ioi (1 : ℝ), g₃ t * t ^ ((0 : ℝ) - 1)) =
      ∫ t in Set.Ioi (1 : ℝ), (g₃ t - f₃ t) * (t ^ ((3 : ℝ) - 1) - t ^ ((0 : ℝ) - 1)) := by
    have h1 := integral_sub hg3_int hf3_int
    have h2 := integral_sub hg0_int hf0_int
    have h3 := integral_sub (hg3_int.sub hf3_int) (hg0_int.sub hf0_int)
    simp only [Pi.sub_apply] at h3
    have h4 : ∫ t in Set.Ioi (1 : ℝ),
        (g₃ t * t ^ ((3 : ℝ) - 1) - f₃ t * t ^ ((3 : ℝ) - 1)) -
          (g₃ t * t ^ ((0 : ℝ) - 1) - f₃ t * t ^ ((0 : ℝ) - 1)) =
        ∫ t in Set.Ioi (1 : ℝ), (g₃ t - f₃ t) * (t ^ ((3 : ℝ) - 1) - t ^ ((0 : ℝ) - 1)) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    linarith
  let m : ℝ := (1 / 9 : ℝ) * (7 / 3 : ℝ) * Real.exp (-7 * Real.pi) * (7 / 2 : ℝ)
  have hlow := le_setIntegral_Ioi_of_le_on_Ioc one_le_two (by norm_num : (2 : ℝ) ≤ 3) hdiff_int
    (fun t ht ↦ mul_nonneg (sub_nonneg.mpr (thetaThree_real_lt_dual_of_one_lt ht).le)
      (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le ht.le (by norm_num))))
    (m := m) fun t ht ↦ by
      have ht_pos : 0 < t := zero_lt_two.trans ht.1
      have hg_sub_f : g₃ t - f₃ t = (t ^ 2)⁻¹ * (Real.exp (Real.pi * (t - t⁻¹)) - t) *
          Real.exp (-Real.pi * (2 * t + t⁻¹)) := by
        dsimp only [f₃, g₃]
        have hexp_id : Real.exp (Real.pi * (t - t⁻¹)) * Real.exp (-Real.pi * (2 * t + t⁻¹)) =
            Real.exp (-Real.pi * (t + 2 * t⁻¹)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have ht_sq : (t ^ 2)⁻¹ * t = t⁻¹ := by field_simp [ht_pos.ne']
        rw [← hexp_id, ← ht_sq]
        ring
      have hsq_ge : (1 / 9 : ℝ) ≤ (t ^ 2)⁻¹ :=
        one_div (9 : ℝ) ▸ inv_anti₀ (by positivity) (by nlinarith [ht.1, ht.2])
      have hexp_gap : (7 / 3 : ℝ) ≤ Real.exp (Real.pi * (t - t⁻¹)) - t := by
        have h1 := Real.add_one_le_exp (Real.pi * (t - t⁻¹))
        have h_ti : Real.pi * t⁻¹ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left
          (one_div (2 : ℝ) ▸ inv_anti₀ zero_lt_two ht.1.le) Real.pi_pos.le
        have hrew : Real.pi * (t - t⁻¹) + 1 - t = (Real.pi - 1) * t - Real.pi * t⁻¹ + 1 := by ring
        nlinarith [Real.pi_gt_three, ht.1]
      have hexp_tail : Real.exp (-7 * Real.pi) ≤ Real.exp (-Real.pi * (2 * t + t⁻¹)) :=
        Real.exp_le_exp.mpr
          (by nlinarith [Real.pi_pos, ht.2, inv_le_one_of_one_le₀ (by linarith [ht.1] : 1 ≤ t)])
      have hgap_gf : (1 / 9 : ℝ) * (7 / 3 : ℝ) * Real.exp (-7 * Real.pi) ≤ g₃ t - f₃ t := by
        rw [hg_sub_f]
        exact mul_le_mul (mul_le_mul hsq_ge hexp_gap (by positivity) (inv_nonneg.mpr (sq_nonneg t)))
          hexp_tail (Real.exp_pos _).le (by positivity)
      have hgap_pow : (7 / 2 : ℝ) ≤ t ^ ((3 : ℝ) - 1) - t ^ ((0 : ℝ) - 1) := by
        rw [show t ^ ((3 : ℝ) - 1) = t ^ 2 by norm_num,
          show t ^ ((0 : ℝ) - 1) = t⁻¹ by norm_num [Real.rpow_neg_one]]
        nlinarith [ht.1, one_div (2 : ℝ) ▸ inv_anti₀ zero_lt_two ht.1.le]
      exact mul_le_mul hgap_gf hgap_pow (by positivity)
        (sub_nonneg.mpr (thetaThree_real_lt_dual_of_one_lt (one_lt_two.trans ht.1)).le)
  have hm_pos : 0 < (3 - 2 : ℝ) * m := by positivity
  dsimp only [f₃, g₃] at hdiff_eq hlow
  linarith

/-- Non-coincidence of the rank-`3` unitary zeta integral and its contragredient dual. -/
theorem unitaryCuspidalZeta_three_ne_dual :
    unitaryCuspidalZeta 3 cuspidalThetaThree cuspidalThetaThreeDual ≠
      unitaryCuspidalZeta 3 cuspidalThetaThreeDual cuspidalThetaThree :=
  fun heq ↦ re_unitaryCuspidalZeta_three_two_lt_dual.ne (congr_arg (fun F : ℂ → ℂ ↦ (F 2).re) heq)

/-- Explicit rank-`2` non-cuspidal polar kernel
`Θ_nc(t) = ((t ^ 2)⁻¹ - 1) * (exp (-t) / (exp (-t) + exp (-t⁻¹)))` with `R₀ = Rinf = 1`. -/
noncomputable def noncuspidalThetaTwo (t : ℝ) : ℂ :=
  ((((t ^ 2)⁻¹ - 1) * (Real.exp (-t) / (Real.exp (-t) + Real.exp (-t⁻¹))) : ℝ) : ℂ)

private lemma continuousOn_noncuspidalThetaTwo :
    ContinuousOn noncuspidalThetaTwo (Set.Ioi 0) := by
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Ioi 0) :=
    continuousOn_inv₀.mono fun t (ht : 0 < t) ↦ ht.ne'
  have hsq_inv : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹ - 1) (Set.Ioi 0) :=
    ((continuousOn_id.pow 2).inv₀ fun t (ht : 0 < t) ↦ pow_ne_zero 2 ht.ne').sub continuousOn_const
  have hnum : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
    Real.continuous_exp.comp_continuousOn continuousOn_id.neg
  have hden : ContinuousOn (fun t : ℝ ↦ Real.exp (-t) + Real.exp (-t⁻¹)) (Set.Ioi 0) :=
    hnum.add (Real.continuous_exp.comp_continuousOn hinv.neg)
  exact hsq_inv.mul (hnum.div hden fun _ _ ↦ (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')

/-- Rapid upper decay of `noncuspidalThetaTwo` on `[1, ∞)` with decay rate `1`. -/
theorem hasRapidUpperDecay_noncuspidalThetaTwo : HasRapidUpperDecay noncuspidalThetaTwo := by
  refine ⟨continuousOn_noncuspidalThetaTwo.mono (fun t (ht : 1 ≤ t) ↦ zero_lt_one.trans_le ht),
    Real.exp 1, 1, Real.exp_pos 1, zero_lt_one, fun t ht ↦ ?_⟩
  have hinv_le : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have habs_fac : |(t ^ 2)⁻¹ - 1| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hinv_le)]
    linarith [inv_nonneg.mpr (sq_nonneg t)]
  have hden_ge : Real.exp (-1) ≤ Real.exp (-t) + Real.exp (-t⁻¹) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-t⁻¹) :=
      Real.exp_le_exp.mpr (by linarith [inv_le_one_of_one_le₀ ht])
    linarith [Real.exp_pos (-t)]
  have hden_pos : 0 < Real.exp (-t) + Real.exp (-t⁻¹) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hfrac_pos : 0 < Real.exp (-t) / (Real.exp (-t) + Real.exp (-t⁻¹)) :=
    div_pos (Real.exp_pos _) hden_pos
  have hfrac_le : Real.exp (-t) / (Real.exp (-t) + Real.exp (-t⁻¹)) ≤
      Real.exp 1 * Real.exp (-1 * t) := by
    rw [div_le_iff₀ hden_pos]
    calc Real.exp (-t)
        = Real.exp 1 * Real.exp (-1 * t) * Real.exp (-1) := by
          rw [mul_right_comm, ← Real.exp_add 1 (-1), add_neg_cancel, Real.exp_zero, one_mul,
            neg_one_mul]
      _ ≤ Real.exp 1 * Real.exp (-1 * t) * (Real.exp (-t) + Real.exp (-t⁻¹)) := by gcongr
  rw [noncuspidalThetaTwo, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hfrac_pos]
  exact (mul_le_mul habs_fac hfrac_le hfrac_pos.le zero_le_one).trans_eq (one_mul _)

/-- `noncuspidalThetaTwo` forms a concrete rank-`2` `IsMatrixThetaPair` with nonzero boundary
residues `R₀ = Rinf = 1`. -/
theorem isMatrixThetaPair_noncuspidalThetaTwo :
    IsMatrixThetaPair ((2 : ℕ) : ℝ) 1 1 noncuspidalThetaTwo noncuspidalThetaTwo := by
  refine ⟨by norm_num, continuousOn_noncuspidalThetaTwo, continuousOn_noncuspidalThetaTwo,
    hasRapidUpperDecay_noncuspidalThetaTwo, hasRapidUpperDecay_noncuspidalThetaTwo, fun t ht ↦ ?_⟩
  have hcpow : (t : ℂ) ^ (-(((2 : ℕ) : ℝ) : ℂ)) = (((t ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [show -(((2 : ℕ) : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow ht.le, Real.rpow_neg ht.le, Real.rpow_two]
  rw [hcpow, noncuspidalThetaTwo, noncuspidalThetaTwo]
  have hden1 : Real.exp (-t) + Real.exp (-t⁻¹) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  push_cast
  rw [inv_inv]
  have hreal : ((t ^ 2)⁻¹ - 1) * (Real.exp (-t) / (Real.exp (-t) + Real.exp (-t⁻¹))) + 1 =
      (t ^ 2)⁻¹ * (((t⁻¹ ^ 2)⁻¹ - 1) *
        (Real.exp (-t⁻¹) / (Real.exp (-t⁻¹) + Real.exp (-t))) + 1) := by
    rw [add_comm (Real.exp (-t⁻¹)) (Real.exp (-t))]
    field_simp [ht.ne', hden1]
    ring
  exact mod_cast hreal

/-- Sharpness witness at `s = 2`: `meromorphicSplitZeta` of `noncuspidalThetaTwo` fails to be
differentiable at `s = 2`. -/
theorem not_differentiableAt_meromorphicSplitZeta_noncuspidalTwo_two :
    ¬ DifferentiableAt ℂ
      (meromorphicSplitZeta ((2 : ℕ) : ℝ) 1 1 noncuspidalThetaTwo noncuspidalThetaTwo) 2 := by
  simpa using not_differentiableAt_meromorphicSplitZeta_kappa
    isMatrixThetaPair_noncuspidalThetaTwo one_ne_zero

/-- Sharpness witness at `s = 0`: `meromorphicSplitZeta` of `noncuspidalThetaTwo` fails to be
differentiable at `s = 0`. -/
theorem not_differentiableAt_meromorphicSplitZeta_noncuspidalTwo_zero :
    ¬ DifferentiableAt ℂ
      (meromorphicSplitZeta ((2 : ℕ) : ℝ) 1 1 noncuspidalThetaTwo noncuspidalThetaTwo) 0 :=
  not_differentiableAt_meromorphicSplitZeta_zero
    isMatrixThetaPair_noncuspidalThetaTwo one_ne_zero

end Automorphic.AdelicMatrixZeta
