module

public import PaperLib.Analysis.Sobolev.HomogeneousBiharmonic
public import PaperLib.Analysis.Sobolev.SecondOrderComplex

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.ENNReal.Holder
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Critical Weighted Rellich–Sobolev Inequality, Optimal Constant, and `H²` Continuity

This module establishes the critical weighted Rellich–Sobolev inequality on the real homogeneous
second-order Sobolev space `BiharmonicSchrodinger.DotH2 E` and weighted integrability and
Lipschitz continuity on the complex inhomogeneous Bessel-potential space `H^{2}(E, ℂ)` over any
finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E ≥ 5` with
`0 ≤ b ≤ 4`:

1. **Critical weighted Rellich–Sobolev exponent `rellichSobolevExp`**:
   `p(n, b) = 2 * (n - b) / (n - 4)`, endpoint identities at `b = 0` and `b = 4`, and bounds
   `2 ≤ p(n, b) ≤ 2 n / (n - 4)`.
2. **Inequality, optimal constant, and dilation invariance on `DotH2 E`**:
   Hölder interpolation between `DotH2.toRellichLp` (`b = 4`) and `DotH2.toCriticalLp` (`b = 0`)
   proves integrability and bounds `∫ ‖x‖ ^ (-b) * |u x| ^ p ≤ K * ‖u‖ ^ p`. Defining
   `rellichSobolevOptimalConst E b` as the supremum of the Rayleigh quotient over nonzero
   `u : DotH2 E`, we prove `BddAbove`, strict positivity, the sharp inequality, and invariance
   under `DotH2.dilate`.
3. **Weighted integrability and quantitative Lipschitz continuity on `H^{2}(E, ℂ)`**:
   via the real/imaginary `W^{2,2}` decomposition, we prove
   `integrable_weightedRellichSobolev_of_h2`, the quantitative difference bound
   `abs_weightedRellichSobolev_sub_le`, and continuity `continuous_weightedRellichSobolev_of_h2`
   in the `H^{2}(E, ℂ)` norm.

## Main declarations

* `BiharmonicSchrodinger.rellichSobolevExp`, `BiharmonicSchrodinger.rellichSobolevExp_def`,
  `BiharmonicSchrodinger.rellichSobolevExp_zero`, `BiharmonicSchrodinger.rellichSobolevExp_four`,
  `BiharmonicSchrodinger.two_le_rellichSobolevExp`,
  `BiharmonicSchrodinger.two_lt_rellichSobolevExp`,
  `BiharmonicSchrodinger.rellichSobolevExp_pos`,
  `BiharmonicSchrodinger.rellichSobolevExp_le_critical`
* `BiharmonicSchrodinger.DotH2.integrable_weightedRellichSobolev`,
  `BiharmonicSchrodinger.DotH2.exists_const_integral_weightedRellichSobolev_le`
* `BiharmonicSchrodinger.rellichSobolevOptimalConst`,
  `BiharmonicSchrodinger.rellichSobolevOptimalConst_def`,
  `BiharmonicSchrodinger.rellichSobolevOptimalConst_eq_sSup`,
  `BiharmonicSchrodinger.rellichSobolevOptimalConst_bddAbove`,
  `BiharmonicSchrodinger.rellichSobolevOptimalConst_pos`
* `BiharmonicSchrodinger.DotH2.integral_weightedRellichSobolev_le_optimal`,
  `BiharmonicSchrodinger.DotH2.integral_weightedRellichSobolev_dilate`,
  `BiharmonicSchrodinger.DotH2.weightedRellichSobolev_dilate`
* `BiharmonicSchrodinger.integrable_weightedRellichSobolev_of_h2`,
  `BiharmonicSchrodinger.abs_weightedRellichSobolev_sub_le`,
  `BiharmonicSchrodinger.continuous_weightedRellichSobolev_of_h2`
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter MeasureTheory Metric Module PaperLib.Analysis.Sobolev Set TopologicalSpace
open scoped BesselPotentialSpace Distributions ENNReal Real

section Exponent

/-- The critical weighted Rellich–Sobolev exponent `p(n, b) = 2 (n - b) / (n - 4)`. -/
def rellichSobolevExp (n : ℕ) (b : ℝ) : ℝ :=
  2 * ((n : ℝ) - b) / ((n : ℝ) - 4)

/-- Definitional unfolding of `BiharmonicSchrodinger.rellichSobolevExp`. -/
theorem rellichSobolevExp_def (n : ℕ) (b : ℝ) :
    rellichSobolevExp n b = 2 * ((n : ℝ) - b) / ((n : ℝ) - 4) := by
  rw [rellichSobolevExp]

/-- At `b = 0`, `rellichSobolevExp n 0` reduces to the critical Sobolev exponent `2 n / (n - 4)`.
-/
@[simp]
theorem rellichSobolevExp_zero (n : ℕ) :
    rellichSobolevExp n 0 = 2 * (n : ℝ) / ((n : ℝ) - 4) := by
  simp [rellichSobolevExp_def]

/-- At `b = 4` (for `5 ≤ n`), `rellichSobolevExp n 4` reduces to `2`. -/
theorem rellichSobolevExp_four {n : ℕ} (hn : 5 ≤ n) : rellichSobolevExp n 4 = 2 := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn4 : (n : ℝ) - 4 ≠ 0 := by linarith
  rw [rellichSobolevExp_def]; field_simp [hn4]

/-- For `5 ≤ n` and `b ≤ 4`, `2 ≤ rellichSobolevExp n b`. -/
theorem two_le_rellichSobolevExp {n : ℕ} (hn : 5 ≤ n) {b : ℝ} (hb4 : b ≤ 4) :
    2 ≤ rellichSobolevExp n b := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [rellichSobolevExp_def, le_div_iff₀ (by linarith)]; linarith

/-- For `5 ≤ n` and `b < 4`, `2 < rellichSobolevExp n b`. -/
theorem two_lt_rellichSobolevExp {n : ℕ} (hn : 5 ≤ n) {b : ℝ} (hb4 : b < 4) :
    2 < rellichSobolevExp n b := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [rellichSobolevExp_def, lt_div_iff₀ (by linarith)]; linarith

/-- For `5 ≤ n` and `b ≤ 4`, `0 < rellichSobolevExp n b`. -/
theorem rellichSobolevExp_pos {n : ℕ} (hn : 5 ≤ n) {b : ℝ} (hb4 : b ≤ 4) :
    0 < rellichSobolevExp n b :=
  lt_of_lt_of_le two_pos (two_le_rellichSobolevExp hn hb4)

/-- For `5 ≤ n` and `0 ≤ b`, `rellichSobolevExp n b ≤ 2 n / (n - 4)`. -/
theorem rellichSobolevExp_le_critical {n : ℕ} (hn : 5 ≤ n) {b : ℝ} (hb0 : 0 ≤ b) :
    rellichSobolevExp n b ≤ 2 * (n : ℝ) / ((n : ℝ) - 4) := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [rellichSobolevExp_def]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

end Exponent

section RealDotH2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma holder_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q₁ q₂ : ℝ} (hpq : Real.HolderConjugate q₁ q₂) {F G : α → ℝ}
    (hF_nn : ∀ x, 0 ≤ F x) (hG_nn : ∀ x, 0 ≤ G x)
    (hF_meas : AEStronglyMeasurable F μ) (hG_meas : AEStronglyMeasurable G μ)
    (hF_int : Integrable (fun x ↦ F x ^ q₁) μ) (hG_int : Integrable (fun x ↦ G x ^ q₂) μ) :
    Integrable (fun x ↦ F x * G x) μ ∧
    ∫ x, F x * G x ∂μ ≤ (∫ x, F x ^ q₁ ∂μ) ^ (1 / q₁) * (∫ x, G x ^ q₂ ∂μ) ^ (1 / q₂) := by
  have hq₁_pos : 0 < q₁ := hpq.pos
  have hq₂_pos : 0 < q₂ := hpq.symm.pos
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal q₁) (ENNReal.ofReal q₂) :=
    ENNReal.holderConjugate_iff.2 <| by
      rw [← ENNReal.ofReal_inv_of_pos hq₁_pos, ← ENNReal.ofReal_inv_of_pos hq₂_pos,
        ← ENNReal.ofReal_add (inv_nonneg.2 hq₁_pos.le) (inv_nonneg.2 hq₂_pos.le),
        hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
  have hF_mem : MemLp F (ENNReal.ofReal q₁) μ := by
    rw [← integrable_norm_rpow_iff hF_meas (ENNReal.ofReal_pos.2 hq₁_pos).ne'
      ENNReal.ofReal_ne_top]
    exact hF_int.congr (.of_forall fun x ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal hq₁_pos.le, Real.norm_of_nonneg (hF_nn x)])
  have hG_mem : MemLp G (ENNReal.ofReal q₂) μ := by
    rw [← integrable_norm_rpow_iff hG_meas (ENNReal.ofReal_pos.2 hq₂_pos).ne'
      ENNReal.ofReal_ne_top]
    exact hG_int.congr (.of_forall fun x ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal hq₂_pos.le, Real.norm_of_nonneg (hG_nn x)])
  exact ⟨hF_mem.integrable_mul hG_mem,
    integral_mul_le_Lp_mul_Lq_of_nonneg hpq (.of_forall hF_nn) (.of_forall hG_nn) hF_mem hG_mem⟩

private lemma dotH2_weightedRellichSobolev_bound (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : DotH2 E,
      Integrable (fun x : E ↦
        ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ rellichSobolevExp (Module.finrank ℝ E) b)
        volume ∧
      ∫ x : E,
        ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ rellichSobolevExp (Module.finrank ℝ E) b ≤
          K * ‖u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  let n : ℕ := Module.finrank ℝ E
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  set pcrit : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 4)
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (n : ℝ) - 4 := by linarith
  have hpcrit_pos : 0 < pcrit := by dsimp [pcrit]; positivity
  have hpcrit_ne : ENNReal.ofReal pcrit ≠ 0 := (ENNReal.ofReal_pos.2 hpcrit_pos).ne'
  have hint_crit : ∀ u : DotH2 E,
      Integrable (fun x : E ↦ |DotH2.toCriticalLp hn u x| ^ pcrit) volume := fun u ↦ by
    have h := (Lp.memLp (DotH2.toCriticalLp hn u)).integrable_norm_rpow
      hpcrit_ne ENNReal.ofReal_ne_top
    have hpcrit_nn : 0 ≤ 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) :=
      hpcrit_pos.le
    dsimp only [pcrit, n] at h ⊢
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hpcrit_nn] using h
  have hnorm_crit : ∀ u : DotH2 E,
      ∫ x : E, |DotH2.toCriticalLp hn u x| ^ pcrit = ‖DotH2.toCriticalLp hn u‖ ^ pcrit :=
    fun u ↦ by
      have h := Lp.integral_norm_rpow_eq_norm_rpow hpcrit_ne ENNReal.ofReal_ne_top
        (DotH2.toCriticalLp hn u)
      have hpcrit_nn : 0 ≤ 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) :=
        hpcrit_pos.le
      dsimp only [pcrit, n] at h ⊢
      simpa only [ENNReal.toReal_ofReal hpcrit_nn, Real.norm_eq_abs] using h
  rcases eq_or_lt_of_le hb0 with rfl | hb0_lt
  · obtain ⟨C, hCpos, hC⟩ := DotH2.exists_const_norm_toCriticalLp_le (E := E) hn
    refine ⟨C ^ pcrit, Real.rpow_pos_of_pos hCpos _, fun u ↦ ?_⟩
    have hp0 : p = pcrit := rellichSobolevExp_zero n
    have hae0 : (fun x : E ↦ ‖x‖ ^ (-(0 : ℝ)) * |DotH2.toCriticalLp hn u x| ^ p) =ᵐ[volume]
        fun x : E ↦ |DotH2.toCriticalLp hn u x| ^ pcrit :=
      .of_forall fun x ↦ by dsimp only; rw [hp0]; simp
    refine ⟨(hint_crit u).congr hae0.symm, ?_⟩
    rw [integral_congr_ae hae0, hnorm_crit u, hp0]
    exact (Real.rpow_le_rpow (norm_nonneg _) (hC u) hpcrit_pos.le).trans_eq
      (Real.mul_rpow hCpos.le (norm_nonneg u))
  · rcases eq_or_lt_of_le hb4 with rfl | hb4_lt
    · have hp4 : p = 2 := rellichSobolevExp_four hn
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      refine ⟨16 / ((n : ℝ) ^ 2 * ((n : ℝ) - 4) ^ 2), by positivity, fun u ↦ ?_⟩
      have hpt : (fun x : E ↦ (DotH2.toCriticalLp hn u x) ^ 2 / ‖x‖ ^ 4) =
          (fun x : E ↦ ‖x‖ ^ (-(4 : ℝ)) * |DotH2.toCriticalLp hn u x| ^ p) := by
        ext x; dsimp only; rw [hp4]
        rcases eq_or_ne x 0 with rfl | hx
        · simp [Real.zero_rpow (by norm_num : (-(4 : ℝ)) ≠ 0)]
        · have hpow4 : ‖x‖ ^ (4 : ℝ) = ‖x‖ ^ 4 := by norm_cast
          rw [Real.rpow_neg (norm_pos_iff.2 hx).le, Real.rpow_two, hpow4, sq_abs,
            div_eq_mul_inv, mul_comm]
      refine ⟨hpt ▸ DotH2.integrable_value_sq_div_norm_pow_four hn u, ?_⟩
      rw [← hpt, hp4, Real.rpow_two]
      exact DotH2.integral_value_sq_div_norm_pow_four_le hn u
    · set q₁ : ℝ := 4 / b
      set q₂ : ℝ := 4 / (4 - b)
      have h4b : 0 < 4 - b := sub_pos.2 hb4_lt
      have hpq : Real.HolderConjugate q₁ q₂ := Real.holderConjugate_iff.2
        ⟨(one_lt_div hb0_lt).2 hb4_lt, by dsimp [q₁, q₂]; field_simp [hb0_lt.ne', h4b.ne']; ring⟩
      have hq₁_pos : 0 < q₁ := hpq.pos
      have hq₂_pos : 0 < q₂ := hpq.symm.pos
      have hp_pos : 0 < p := rellichSobolevExp_pos hn hb4_lt.le
      have hexp_sum : 2 / q₁ + pcrit / q₂ = p := by
        dsimp [p, rellichSobolevExp, pcrit, q₁, q₂, n] at hn4 ⊢
        field_simp [hn4.ne', hb0_lt.ne', h4b.ne']; ring
      have h2q₁_pos : 0 < 2 / q₁ := div_pos two_pos hq₁_pos
      obtain ⟨CS, hCSpos, hCS⟩ := DotH2.exists_const_norm_toCriticalLp_le (E := E) hn
      set CR : ℝ := 16 / ((n : ℝ) ^ 2 * ((n : ℝ) - 4) ^ 2)
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hCRpos : 0 < CR := by dsimp [CR]; positivity
      refine ⟨CR ^ (1 / q₁) * CS ^ (pcrit / q₂),
        mul_pos (Real.rpow_pos_of_pos hCRpos _) (Real.rpow_pos_of_pos hCSpos _), fun u ↦ ?_⟩
      set F : E → ℝ := fun x ↦ (|DotH2.toCriticalLp hn u x| / ‖x‖ ^ 2) ^ (2 / q₁)
      set G : E → ℝ := fun x ↦ |DotH2.toCriticalLp hn u x| ^ (pcrit / q₂)
      have hFG_eq : (fun x : E ↦ F x * G x) =
          (fun x : E ↦ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p) := by
        ext x; dsimp [F, G]
        rcases eq_or_ne x 0 with rfl | hx
        · simp [Real.zero_rpow h2q₁_pos.ne', Real.zero_rpow (neg_ne_zero.2 hb0_lt.ne')]
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
          rcases eq_or_ne (DotH2.toCriticalLp hn u x) 0 with hu0 | hu0
          · simp [hu0, Real.zero_rpow h2q₁_pos.ne', Real.zero_rpow hp_pos.ne']
          · have habs : 0 < |DotH2.toCriticalLp hn u x| := abs_pos.2 hu0
            have hnorm_pow : (‖x‖ ^ 2) ^ (2 / q₁) = ‖x‖ ^ b := by
              rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le]
              congr 1; dsimp [q₁]; field_simp [hb0_lt.ne']; ring
            calc (|DotH2.toCriticalLp hn u x| / ‖x‖ ^ 2) ^ (2 / q₁) *
                  |DotH2.toCriticalLp hn u x| ^ (pcrit / q₂)
                = (|DotH2.toCriticalLp hn u x| ^ (2 / q₁) / (‖x‖ ^ 2) ^ (2 / q₁)) *
                    |DotH2.toCriticalLp hn u x| ^ (pcrit / q₂) := by
                  rw [Real.div_rpow habs.le (sq_nonneg _)]
              _ = ((‖x‖ ^ 2) ^ (2 / q₁))⁻¹ *
                    (|DotH2.toCriticalLp hn u x| ^ (2 / q₁) *
                      |DotH2.toCriticalLp hn u x| ^ (pcrit / q₂)) := by
                  rw [div_eq_inv_mul]; ring
              _ = ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p := by
                  rw [hnorm_pow, ← Real.rpow_neg hxpos.le, ← Real.rpow_add habs, hexp_sum]
      have hFp_eq : (fun x : E ↦ F x ^ q₁) =
          (fun x : E ↦ (DotH2.toCriticalLp hn u x) ^ 2 / ‖x‖ ^ 4) := by
        ext x; dsimp [F]
        rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) (sq_nonneg _)),
          div_mul_cancel₀ _ hq₁_pos.ne', Real.rpow_two, div_pow, sq_abs, ← pow_mul]
      have hGq_eq : (fun x : E ↦ G x ^ q₂) =
          (fun x : E ↦ |DotH2.toCriticalLp hn u x| ^ pcrit) := by
        ext x; dsimp [G]
        rw [← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hq₂_pos.ne']
      obtain ⟨hint_fg, hholder⟩ := holder_integral_mul_le hpq
        (fun x ↦ Real.rpow_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _)) _)
        (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (((Lp.aestronglyMeasurable (DotH2.toCriticalLp hn u)).norm.aemeasurable.div
          (continuous_norm.pow 2).aemeasurable |>.pow_const (2 / q₁)).aestronglyMeasurable)
        ((Lp.aestronglyMeasurable (DotH2.toCriticalLp hn u)).norm.aemeasurable.pow_const
          (pcrit / q₂) |>.aestronglyMeasurable)
        (hFp_eq ▸ DotH2.integrable_value_sq_div_norm_pow_four hn u)
        (hGq_eq ▸ hint_crit u)
      refine ⟨hFG_eq ▸ hint_fg, ?_⟩
      rw [← hFG_eq]
      rcases eq_or_ne u 0 with rfl | hu
      · have h0 : (DotH2.toCriticalLp hn (0 : DotH2 E) : E → ℝ) =ᵐ[volume] 0 := by
          rw [map_zero]; exact Lp.coeFn_zero _ _ _
        rw [integral_eq_zero_of_ae (h0.mono fun x hx ↦ by
            dsimp [F, G]; rw [hx]; simp [Real.zero_rpow h2q₁_pos.ne']),
          norm_zero, Real.zero_rpow hp_pos.ne', mul_zero]
      · have h1 : (∫ x : E, F x ^ q₁) ^ (1 / q₁) ≤ (CR * ‖u‖ ^ 2) ^ (1 / q₁) := by
          rw [hFp_eq]
          exact Real.rpow_le_rpow
            (integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) 4))
            (DotH2.integral_value_sq_div_norm_pow_four_le hn u) (by positivity)
        have h2 : (∫ x : E, G x ^ q₂) ^ (1 / q₂) ≤ ((CS * ‖u‖) ^ pcrit) ^ (1 / q₂) := by
          rw [hGq_eq, hnorm_crit u]
          exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_le_rpow (norm_nonneg _) (hCS u) hpcrit_pos.le) (by positivity)
        calc ∫ x : E, F x * G x
            ≤ (∫ x : E, F x ^ q₁) ^ (1 / q₁) * (∫ x : E, G x ^ q₂) ^ (1 / q₂) := hholder
          _ ≤ (CR * ‖u‖ ^ 2) ^ (1 / q₁) * ((CS * ‖u‖) ^ pcrit) ^ (1 / q₂) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg (integral_nonneg fun _ ↦
              Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _) _)
              (Real.rpow_nonneg (mul_nonneg hCRpos.le (sq_nonneg _)) _)
          _ = (CR ^ (1 / q₁) * CS ^ (pcrit / q₂)) *
              (‖u‖ ^ (2 / q₁) * ‖u‖ ^ (pcrit / q₂)) := by
            rw [Real.mul_rpow hCRpos.le (sq_nonneg _), ← Real.rpow_natCast ‖u‖ 2,
              ← Real.rpow_mul (norm_nonneg u),
              ← Real.rpow_mul (mul_nonneg hCSpos.le (norm_nonneg u)),
              Real.mul_rpow hCSpos.le (norm_nonneg u)]
            simp only [Nat.cast_ofNat, mul_one_div]; ring
          _ = (CR ^ (1 / q₁) * CS ^ (pcrit / q₂)) * ‖u‖ ^ p := by
            rw [← Real.rpow_add (norm_pos_iff.2 hu), hexp_sum]

namespace DotH2

/-- **Integrability of the critical weighted Rellich–Sobolev integrand on `DotH2 E`**:
for `5 ≤ finrank ℝ E`, `0 ≤ b ≤ 4`, and `u : DotH2 E`, the function
`x ↦ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ rellichSobolevExp (finrank ℝ E) b` is integrable. -/
theorem integrable_weightedRellichSobolev (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) (u : DotH2 E) :
    Integrable (fun x : E ↦
      ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ rellichSobolevExp (Module.finrank ℝ E) b)
      volume :=
  (dotH2_weightedRellichSobolev_bound (E := E) hn hb0 hb4).choose_spec.2 u |>.1

/-- **Critical weighted Rellich–Sobolev inequality on `DotH2 E` with finite constant**:
for `5 ≤ finrank ℝ E` and `0 ≤ b ≤ 4`, there exists `K > 0` depending only on `E` and `b` such
that `∫ x, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p ≤ K * ‖u‖ ^ p` for all `u : DotH2 E`. -/
theorem exists_const_integral_weightedRellichSobolev_le (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : DotH2 E,
      ∫ x : E,
        ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ rellichSobolevExp (Module.finrank ℝ E) b ≤
          K * ‖u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b := by
  obtain ⟨K, hKpos, hK⟩ := dotH2_weightedRellichSobolev_bound (E := E) hn hb0 hb4
  exact ⟨K, hKpos, fun u ↦ (hK u).2⟩

end DotH2

end RealDotH2

section OptimalConst

/-- **Optimal critical weighted Rellich–Sobolev constant `K_opt(E, b)`**: the supremum of the
Rayleigh quotient `(∫ x, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p) / ‖u‖ ^ p` over all
nonzero `u : DotH2 E` when `5 ≤ finrank ℝ E` and `0 ≤ b ≤ 4`, and `0` outside this range. -/
def rellichSobolevOptimalConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : ℝ) : ℝ :=
  if h : 5 ≤ Module.finrank ℝ E ∧ 0 ≤ b ∧ b ≤ 4 then
    sSup { r : ℝ | ∃ u : DotH2 E, u ≠ 0 ∧
      r = (∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp h.1 u x| ^
            rellichSobolevExp (Module.finrank ℝ E) b) /
          ‖u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b }
  else 0

/-- Definitional unfolding of `BiharmonicSchrodinger.rellichSobolevOptimalConst`. -/
theorem rellichSobolevOptimalConst_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : ℝ) :
    rellichSobolevOptimalConst E b =
      if h : 5 ≤ Module.finrank ℝ E ∧ 0 ≤ b ∧ b ≤ 4 then
        sSup { r : ℝ | ∃ u : DotH2 E, u ≠ 0 ∧
          r = (∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp h.1 u x| ^
                rellichSobolevExp (Module.finrank ℝ E) b) /
              ‖u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b }
      else 0 := by
  rw [rellichSobolevOptimalConst]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In the critical regime `5 ≤ finrank ℝ E` and `0 ≤ b ≤ 4`, `rellichSobolevOptimalConst E b`
equals the supremum of the weighted Rellich–Sobolev Rayleigh quotient over nonzero `u : DotH2 E`.
-/
theorem rellichSobolevOptimalConst_eq_sSup (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    rellichSobolevOptimalConst E b =
      sSup { r : ℝ | ∃ u : DotH2 E, u ≠ 0 ∧
        r = (∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^
              rellichSobolevExp (Module.finrank ℝ E) b) /
            ‖u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b } := by
  rw [rellichSobolevOptimalConst_def]
  split_ifs with h
  · rfl
  · exact (h ⟨hn, hb0, hb4⟩).elim

/-- The set of weighted Rellich–Sobolev Rayleigh quotients over nonzero `u : DotH2 E` is bounded
above when `5 ≤ finrank ℝ E` and `0 ≤ b ≤ 4`. -/
theorem rellichSobolevOptimalConst_bddAbove (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    BddAbove { r : ℝ | ∃ u : DotH2 E, u ≠ 0 ∧
      r = (∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^
            rellichSobolevExp (Module.finrank ℝ E) b) /
          ‖u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b } := by
  obtain ⟨K, _, hK⟩ := DotH2.exists_const_integral_weightedRellichSobolev_le (E := E) hn hb0 hb4
  refine ⟨K, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 hu) _)).2 (hK u)

/-- Strict positivity of the optimal critical weighted Rellich–Sobolev constant (`5 ≤ finrank ℝ E`,
`0 ≤ b ≤ 4`). -/
theorem rellichSobolevOptimalConst_pos (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    0 < rellichSobolevOptimalConst E b := by
  obtain ⟨e₀, he₀, -⟩ :=
    TauCeti.exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (E := E) ∅
      (by rw [Finset.card_empty]; exact Nat.lt_of_lt_of_le (by norm_num) hn)
  let bump : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨bump, bump.contDiff, bump.hasCompactSupport, fun _ _ ↦ trivial⟩
  let u : DotH2 E := DotH2.ofTestFunctionₗ φ
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h0 := DotH2.ofTestFunctionₗ_injective hn (hu0.trans (map_zero _).symm)
    have hval := congrArg (fun ψ : 𝓓((⊤ : Opens E), ℝ) ↦ (ψ : E → ℝ) 0) h0
    have h1 : (φ : E → ℝ) 0 = 1 :=
      bump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp only [h1, FunLike.coe_zero, Pi.zero_apply] at hval
    exact one_ne_zero hval
  let z₀ : E := (1 / 2 : ℝ) • e₀
  have hz₀_norm : ‖z₀‖ = 1 / 2 := by simp [z₀, norm_smul, he₀]
  let U : Set E := Metric.ball z₀ (1 / 4)
  let c : ℝ := min ((1 / 4 : ℝ) ^ (-b)) ((3 / 4 : ℝ) ^ (-b))
  have hc_pos : 0 < c :=
    lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hae_u := DotH2.toCriticalLp_ofTestFunctionₗ_ae hn φ
  have hae_bump : (fun x : E ↦
        ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ rellichSobolevExp (Module.finrank ℝ E) b) =ᵐ[
        volume]
      fun x : E ↦ ‖x‖ ^ (-b) * |bump x| ^ rellichSobolevExp (Module.finrank ℝ E) b :=
    hae_u.mono fun x hx ↦ by dsimp only [u]; rw [hx]; rfl
  have hint_bump : Integrable (fun x : E ↦
      ‖x‖ ^ (-b) * |bump x| ^ rellichSobolevExp (Module.finrank ℝ E) b) volume :=
    (DotH2.integrable_weightedRellichSobolev hn hb0 hb4 u).congr hae_bump
  have hU_real_pos : 0 < volume.real U := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨z₀, Metric.mem_ball_self (by norm_num)⟩).ne'
    measure_ball_lt_top.ne
  have hbound_U : ∀ x ∈ U,
      c ≤ ‖x‖ ^ (-b) * |bump x| ^ rellichSobolevExp (Module.finrank ℝ E) b := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx_lower : 1 / 4 ≤ ‖x‖ := by
      linarith [norm_sub_norm_le z₀ x, norm_sub_rev z₀ x, hz₀_norm]
    have hx_top : ‖x‖ ≤ 3 / 4 := by linarith [norm_le_insert' x z₀]
    rw [bump.one_of_mem_closedBall (Metric.mem_closedBall.2 (by rw [dist_zero_right]; linarith)),
      abs_one, Real.one_rpow, mul_one]
    by_cases hneg : 0 ≤ -b
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hx_lower hneg)
    · push Not at hneg
      exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos
        (lt_of_lt_of_le (by norm_num) hx_lower) hx_top hneg.le)
  have hint_pos : 0 < ∫ x : E,
      ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ rellichSobolevExp (Module.finrank ℝ E) b := by
    rw [integral_congr_ae hae_bump]
    have hset_le : ∫ x in U, c ≤
        ∫ x in U, ‖x‖ ^ (-b) * |bump x| ^ rellichSobolevExp (Module.finrank ℝ E) b :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        hint_bump.integrableOn Metric.isOpen_ball.measurableSet hbound_U
    rw [setIntegral_const, smul_eq_mul] at hset_le
    exact (mul_pos hU_real_pos hc_pos).trans_le (hset_le.trans
      (setIntegral_le_integral hint_bump (.of_forall fun x ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (Real.rpow_nonneg (abs_nonneg _) _))))
  rw [rellichSobolevOptimalConst_eq_sSup hn hb0 hb4]
  exact (div_pos hint_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hu_ne) _)).trans_le
    (le_csSup (rellichSobolevOptimalConst_bddAbove hn hb0 hb4) ⟨u, hu_ne, rfl⟩)

namespace DotH2

/-- **Sharp critical weighted Rellich–Sobolev inequality on `DotH2 E`**:
for `5 ≤ finrank ℝ E`, `0 ≤ b ≤ 4`, and every `u : DotH2 E`,
`∫ x, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p ≤ rellichSobolevOptimalConst E b * ‖u‖ ^ p`. -/
theorem integral_weightedRellichSobolev_le_optimal (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) (u : DotH2 E) :
    ∫ x : E,
      ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ rellichSobolevExp (Module.finrank ℝ E) b ≤
        rellichSobolevOptimalConst E b * ‖u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b := by
  have hp_pos := rellichSobolevExp_pos hn hb4
  rcases eq_or_ne u 0 with rfl | hu
  · let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
    have h0 : (DotH2.toCriticalLp hn (0 : DotH2 E) : E → ℝ) =ᵐ[volume] 0 := by
      rw [map_zero]; exact Lp.coeFn_zero _ _ _
    rw [integral_eq_zero_of_ae (h0.mono fun x hx ↦ by simp [Real.zero_rpow hp_pos.ne']),
      norm_zero, Real.zero_rpow hp_pos.ne', mul_zero]
  · rw [rellichSobolevOptimalConst_eq_sSup hn hb0 hb4,
      ← div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 hu) _)]
    exact le_csSup (rellichSobolevOptimalConst_bddAbove hn hb0 hb4) ⟨u, hu, rfl⟩

/-- **Scaling invariance of the weighted Rellich–Sobolev integral under `DotH2.dilate`**:
for `r > 0`, `∫ x, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (DotH2.dilate r hr u) x| ^ p` equals
`∫ x, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p`. -/
theorem integral_weightedRellichSobolev_dilate (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (_hb0 : 0 ≤ b) (_hb4 : b ≤ 4) {r : ℝ} (hr : 0 < r) (u : DotH2 E) :
    ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (DotH2.dilate r hr u) x| ^
        rellichSobolevExp (Module.finrank ℝ E) b =
      ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^
        rellichSobolevExp (Module.finrank ℝ E) b := by
  let n : ℕ := Module.finrank ℝ E
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (n : ℝ) - 4 := by linarith
  have hexp : (((n : ℝ) - 4) / 2) * p = (n : ℝ) - b := by
    dsimp [p, rellichSobolevExp, n] at hn4 ⊢; field_simp [hn4.ne']
  have hae : (fun x : E ↦
      ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (DotH2.dilate r hr u) x| ^ p) =ᵐ[volume]
      fun x : E ↦ r ^ (n : ℝ) * (‖r • x‖ ^ (-b) * |DotH2.toCriticalLp hn u (r • x)| ^ p) := by
    filter_upwards [DotH2.toCriticalLp_dilate_ae hn hr u] with x hx
    rw [hx, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
      Real.mul_rpow (Real.rpow_nonneg hr.le _) (abs_nonneg _), ← Real.rpow_mul hr.le, hexp]
    have hxnorm : ‖x‖ = r⁻¹ * ‖r • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_cancel_left₀ hr.ne']
    conv_lhs => rw [hxnorm]
    rw [Real.mul_rpow (inv_nonneg.2 hr.le) (norm_nonneg _), Real.inv_rpow hr.le,
      Real.rpow_neg hr.le, inv_inv]
    calc (r ^ b * ‖r • x‖ ^ (-b)) * (r ^ ((n : ℝ) - b) * |DotH2.toCriticalLp hn u (r • x)| ^ p)
        = (r ^ b * r ^ ((n : ℝ) - b)) *
            (‖r • x‖ ^ (-b) * |DotH2.toCriticalLp hn u (r • x)| ^ p) := by ring
      _ = r ^ (n : ℝ) * (‖r • x‖ ^ (-b) * |DotH2.toCriticalLp hn u (r • x)| ^ p) := by
          rw [← Real.rpow_add hr, add_sub_cancel]
  rw [integral_congr_ae hae, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume
      (fun y : E ↦ ‖y‖ ^ (-b) * |DotH2.toCriticalLp hn u y| ^ p) r (hR := hr.le),
    smul_eq_mul, ← Real.rpow_natCast r n,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hr _).ne']

/-- **Scaling invariance of the weighted Rellich–Sobolev Rayleigh quotient under `DotH2.dilate`**.
-/
theorem weightedRellichSobolev_dilate (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) {r : ℝ} (hr : 0 < r) (u : DotH2 E) :
    (∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (DotH2.dilate r hr u) x| ^
        rellichSobolevExp (Module.finrank ℝ E) b) /
      ‖DotH2.dilate r hr u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b =
    (∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^
        rellichSobolevExp (Module.finrank ℝ E) b) /
      ‖u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b := by
  rw [DotH2.integral_weightedRellichSobolev_dilate hn hb0 hb4 hr u, DotH2.norm_dilate hr u]

end DotH2

end OptimalConst

section ComplexLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma add_rpow_le_two_rpow {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hm hp.le
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow two_pos.le (le_max_of_le_left ha)
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        gcongr
        rcases le_total a b with hle | hle
        · rw [max_eq_right hle]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hb p]

private lemma integrable_weightedRellichSobolev_loose (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) (u : H^{2}(E, ℂ)) :
    Integrable (fun x : E ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b) volume ∧
    ∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b ≤
      2 ^ (rellichSobolevExp (Module.finrank ℝ E) b + 1) * rellichSobolevOptimalConst E b *
        ‖sobolevH2Laplacian u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b := by
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hp_pos : 0 < p := rellichSobolevExp_pos hn hb4
  obtain ⟨w_re, w_im, hre, him, _, _, hnorm_sq⟩ := exists_re_im_wkp_of_besselH2 u
  let u_re : DotH2 E := DotH2.ofWkp w_re
  let u_im : DotH2 E := DotH2.ofWkp w_im
  have hae_re := (DotH2.toCriticalLp_ofWkp_ae hn w_re).trans (Filter.EventuallyEq.symm hre)
  have hae_im := (DotH2.toCriticalLp_ofWkp_ae hn w_im).trans (Filter.EventuallyEq.symm him)
  have hint_re := DotH2.integrable_weightedRellichSobolev hn hb0 hb4 u_re
  have hint_im := DotH2.integrable_weightedRellichSobolev hn hb0 hb4 u_im
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) volume :=
    ((continuous_norm.aemeasurable.pow_const (-b)).mul
      ((Lp.aestronglyMeasurable (sobolevH2Value u)).norm.aemeasurable.pow_const
        p)).aestronglyMeasurable
  have hdom_pt : (fun x : E ↦ ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) ≤ᵐ[volume]
      fun x : E ↦ 2 ^ p * (‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u_re x| ^ p +
        ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u_im x| ^ p) := by
    filter_upwards [hae_re, hae_im] with x hxr hxi
    have hnorm_le : ‖sobolevH2Value u x‖ ≤
        |(sobolevH2Value u x).re| + |(sobolevH2Value u x).im| := by
      simpa [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (sobolevH2Value u x)
    have hpow_le : ‖sobolevH2Value u x‖ ^ p ≤
        2 ^ p * (|(sobolevH2Value u x).re| ^ p + |(sobolevH2Value u x).im| ^ p) :=
      (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp_pos.le).trans
        (add_rpow_le_two_rpow hp_pos (abs_nonneg _) (abs_nonneg _))
    rw [hxr, hxi]
    calc ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p
        ≤ ‖x‖ ^ (-b) * (2 ^ p * (|(sobolevH2Value u x).re| ^ p +
            |(sobolevH2Value u x).im| ^ p)) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (norm_nonneg x) _)
      _ = 2 ^ p * (‖x‖ ^ (-b) * |(sobolevH2Value u x).re| ^ p +
            ‖x‖ ^ (-b) * |(sobolevH2Value u x).im| ^ p) := by ring
  have hint_dom : Integrable
      (fun x : E ↦ 2 ^ p * (‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u_re x| ^ p +
        ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u_im x| ^ p)) volume :=
    (hint_re.add hint_im).const_mul (2 ^ p)
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) volume :=
    hint_dom.mono' hmeas (hdom_pt.mono fun x hx ↦ by
      rwa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
        (Real.rpow_nonneg (norm_nonneg _) _))])
  refine ⟨hint, ?_⟩
  have hure_norm : ‖u_re‖ ≤ ‖sobolevH2Laplacian u‖ := by
    rw [← DotH2.norm_laplacian, DotH2.laplacian_ofWkp, LinearIsometryEquiv.norm_map]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (by nlinarith [sq_nonneg ‖TauCeti.Wkp.weakLaplacianCLM w_im‖])
  have huim_norm : ‖u_im‖ ≤ ‖sobolevH2Laplacian u‖ := by
    rw [← DotH2.norm_laplacian, DotH2.laplacian_ofWkp, LinearIsometryEquiv.norm_map]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (by nlinarith [sq_nonneg ‖TauCeti.Wkp.weakLaplacianCLM w_re‖])
  have hK_nonneg : 0 ≤ rellichSobolevOptimalConst E b :=
    (rellichSobolevOptimalConst_pos hn hb0 hb4).le
  calc ∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p
      ≤ ∫ x : E, 2 ^ p * (‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u_re x| ^ p +
          ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u_im x| ^ p) :=
        integral_mono_ae hint hint_dom hdom_pt
    _ = 2 ^ p * ((∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u_re x| ^ p) +
          (∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u_im x| ^ p)) := by
        rw [integral_const_mul, integral_add hint_re hint_im]
    _ ≤ 2 ^ p * (rellichSobolevOptimalConst E b * ‖u_re‖ ^ p +
          rellichSobolevOptimalConst E b * ‖u_im‖ ^ p) := by
        gcongr
        · exact DotH2.integral_weightedRellichSobolev_le_optimal hn hb0 hb4 u_re
        · exact DotH2.integral_weightedRellichSobolev_le_optimal hn hb0 hb4 u_im
    _ ≤ 2 ^ p * (rellichSobolevOptimalConst E b * ‖sobolevH2Laplacian u‖ ^ p +
          rellichSobolevOptimalConst E b * ‖sobolevH2Laplacian u‖ ^ p) := by gcongr
    _ = 2 ^ (p + 1) * rellichSobolevOptimalConst E b * ‖sobolevH2Laplacian u‖ ^ p := by
        rw [Real.rpow_add two_pos, Real.rpow_one]; ring

/-- **Integrability of the critical weighted Rellich–Sobolev integrand on `H^{2}(E, ℂ)`**:
for `5 ≤ finrank ℝ E`, `0 ≤ b ≤ 4`, and `u : H^{2}(E, ℂ)`, the function
`x ↦ ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp (finrank ℝ E) b` is integrable. -/
theorem integrable_weightedRellichSobolev_of_h2 (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) (u : H^{2}(E, ℂ)) :
    Integrable (fun x : E ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b) volume :=
  (integrable_weightedRellichSobolev_loose hn hb0 hb4 u).1

private lemma abs_rpow_sub_rpow_le_sum {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ p - y ^ p| ≤ p * (x + y) ^ (p - 1) * |x - y| := by
  suffices h : ∀ a c : ℝ, 0 ≤ a → a ≤ c → c ^ p - a ^ p ≤ p * (a + c) ^ (p - 1) * (c - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy), abs_sub_comm (x ^ p) (y ^ p),
        abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hx hxy (zero_le_one.trans hp)))]
      exact h x y hx hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hyx),
        abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hy hyx (zero_le_one.trans hp))), add_comm]
      exact h y x hy hyx
  intro a c ha hac
  rcases eq_or_lt_of_le hac with rfl | hlt
  · simp
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [Real.zero_rpow (zero_lt_one.trans_le hp).ne', sub_zero, zero_add, sub_zero]
      calc c ^ p = c ^ ((p - 1) + 1) := by ring_nf
        _ = 1 * (c ^ (p - 1) * c) := by rw [Real.rpow_add_one hlt.ne', one_mul]
        _ ≤ p * (c ^ (p - 1) * c) :=
          mul_le_mul_of_nonneg_right hp (mul_nonneg (Real.rpow_nonneg hlt.le _) hlt.le)
        _ = p * c ^ (p - 1) * c := by ring
    · obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ p) hlt
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ha_pos.trans_le ht.1).ne')
        fun t ht ↦ (Real.hasDerivAt_rpow_const
          (Or.inl (ha_pos.trans_le ht.1.le).ne')).differentiableAt.differentiableWithinAt
      rw [(Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans hξ.1).ne')).deriv,
        eq_div_iff (sub_pos.2 hlt).ne'] at hderiv
      rw [← hderiv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (ha_pos.trans hξ.1).le (by linarith [hξ.2]) (sub_nonneg.2 hp))
        (zero_le_one.trans hp)) (sub_nonneg.2 hlt.le)

private lemma rpow_add_rpow_le_add_rpow {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ p + y ^ p ≤ (x + y) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hsum0 | hsum_pos
  · simp [show x = 0 by linarith, show y = 0 by linarith, Real.zero_rpow hp_pos.ne']
  · have h1 : (x / (x + y)) ^ p ≤ x / (x + y) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg hx hsum_pos.le) ((div_le_one hsum_pos).2 (by linarith)) zero_le_one hp
    have h2 : (y / (x + y)) ^ p ≤ y / (x + y) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg hy hsum_pos.le) ((div_le_one hsum_pos).2 (by linarith)) zero_le_one hp
    have hmul : ∀ a : ℝ, 0 ≤ a → (a / (x + y)) ^ p * (x + y) ^ p = a ^ p := fun a ha ↦ by
      rw [← Real.mul_rpow (div_nonneg ha hsum_pos.le) hsum_pos.le, div_mul_cancel₀ _ hsum_pos.ne']
    rw [← hmul x hx, ← hmul y hy, ← add_mul]
    calc ((x / (x + y)) ^ p + (y / (x + y)) ^ p) * (x + y) ^ p
        ≤ (x / (x + y) + y / (x + y)) * (x + y) ^ p :=
          mul_le_mul_of_nonneg_right (add_le_add h1 h2) (Real.rpow_nonneg hsum_pos.le _)
      _ = (x + y) ^ p := by rw [← add_div, div_self hsum_pos.ne', one_mul]

/-- **Quantitative Lipschitz estimate for the critical weighted Rellich–Sobolev functional on
`H^{2}(E, ℂ)`** (`5 ≤ finrank ℝ E`, `0 ≤ b ≤ 4`). -/
theorem abs_weightedRellichSobolev_sub_le (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : H^{2}(E, ℂ),
      |(∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b) -
        (∫ x : E,
          ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b)| ≤
        C * (‖sobolevH2Laplacian u‖ + ‖sobolevH2Laplacian v‖) ^
            (rellichSobolevExp (Module.finrank ℝ E) b - 1) *
          ‖sobolevH2Laplacian (u - v)‖ := by
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hp2 : 2 ≤ p := two_le_rellichSobolevExp hn hb4
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have hp_sub_pos : 0 < p - 1 := by linarith
  set K₀ : ℝ := 2 ^ (p + 1) * rellichSobolevOptimalConst E b
  have hK₀_pos : 0 < K₀ :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (rellichSobolevOptimalConst_pos hn hb0 hb4)
  set q₁ : ℝ := p / (p - 1)
  have hpq : Real.HolderConjugate q₁ p := Real.holderConjugate_iff.2
    ⟨by dsimp [q₁]; rw [one_lt_div hp_sub_pos]; linarith,
      by dsimp [q₁]; field_simp [hp_sub_pos.ne', hp_pos.ne']; ring⟩
  refine ⟨p * 2 ^ (p - 1) * K₀, by positivity, fun u v ↦ ?_⟩
  have hint_u := integrable_weightedRellichSobolev_of_h2 hn hb0 hb4 u
  have hint_v := integrable_weightedRellichSobolev_of_h2 hn hb0 hb4 v
  have hint_uv := integrable_weightedRellichSobolev_of_h2 hn hb0 hb4 (u - v)
  have hbound_u := (integrable_weightedRellichSobolev_loose hn hb0 hb4 u).2
  have hbound_v := (integrable_weightedRellichSobolev_loose hn hb0 hb4 v).2
  have hbound_uv := (integrable_weightedRellichSobolev_loose hn hb0 hb4 (u - v)).2
  set F : E → ℝ := fun x ↦
    ‖x‖ ^ (-b * (p - 1) / p) * (‖sobolevH2Value u x‖ + ‖sobolevH2Value v x‖) ^ (p - 1)
  set G : E → ℝ := fun x ↦ ‖x‖ ^ (-b / p) * ‖sobolevH2Value (u - v) x‖
  have hFq_eq : (fun x : E ↦ F x ^ q₁) =
      (fun x : E ↦ ‖x‖ ^ (-b) * (‖sobolevH2Value u x‖ + ‖sobolevH2Value v x‖) ^ p) := by
    ext x; dsimp [F]
    rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _)
        (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _),
      ← Real.rpow_mul (norm_nonneg x),
      ← Real.rpow_mul (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    congr 2 <;> (dsimp [q₁]; field_simp [hp_sub_pos.ne', hp_pos.ne'])
  have hGp_eq : (fun x : E ↦ G x ^ p) =
      (fun x : E ↦ ‖x‖ ^ (-b) * ‖sobolevH2Value (u - v) x‖ ^ p) := by
    ext x; dsimp [G]
    rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _),
      ← Real.rpow_mul (norm_nonneg x), div_mul_cancel₀ _ hp_pos.ne']
  have hsum_dom : ∀ x : E, ‖x‖ ^ (-b) * (‖sobolevH2Value u x‖ + ‖sobolevH2Value v x‖) ^ p ≤
      2 ^ p * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p +
        ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p) := fun x ↦
    (mul_le_mul_of_nonneg_left (add_rpow_le_two_rpow hp_pos (norm_nonneg _) (norm_nonneg _))
      (Real.rpow_nonneg (norm_nonneg x) _)).trans_eq (by ring)
  have hint_sum : Integrable
      (fun x : E ↦ ‖x‖ ^ (-b) * (‖sobolevH2Value u x‖ + ‖sobolevH2Value v x‖) ^ p) volume :=
    ((hint_u.add hint_v).const_mul (2 ^ p)).mono'
      (((continuous_norm.aemeasurable.pow_const (-b)).mul
        (((Lp.aestronglyMeasurable (sobolevH2Value u)).norm.add
          (Lp.aestronglyMeasurable (sobolevH2Value v)).norm).aemeasurable.pow_const
          p)).aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
          (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _))]
        exact hsum_dom x)
  obtain ⟨hFG_raw, hholder⟩ := holder_integral_mul_le hpq
    (fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
      (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _))
    (fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _))
    (((continuous_norm.aemeasurable.pow_const (-b * (p - 1) / p)).mul
      (((Lp.aestronglyMeasurable (sobolevH2Value u)).norm.add
        (Lp.aestronglyMeasurable (sobolevH2Value v)).norm).aemeasurable.pow_const
        (p - 1))).aestronglyMeasurable)
    (((continuous_norm.aemeasurable.pow_const (-b / p)).mul
      (Lp.aestronglyMeasurable (sobolevH2Value (u - v))).norm.aemeasurable).aestronglyMeasurable)
    (hFq_eq ▸ hint_sum) (hGp_eq ▸ hint_uv)
  have hpt_diff : ∀ᵐ x : E ∂volume,
      |(‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) - (‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p)| ≤
        p * (F x * G x) := by
    have hae_sub : (sobolevH2Value (u - v) : E → ℂ) =ᵐ[volume]
        fun x ↦ sobolevH2Value u x - sobolevH2Value v x := by rw [map_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [hae_sub] with x hx
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    have hsplit : ‖x‖ ^ (-b) = ‖x‖ ^ (-b * (p - 1) / p) * ‖x‖ ^ (-b / p) := by
      rcases eq_or_ne x 0 with rfl | hx0
      · by_cases hb_eq : b = 0
        · simp [hb_eq]
        · simp only [norm_zero, Real.zero_rpow (neg_ne_zero.2 hb_eq),
            Real.zero_rpow (div_ne_zero (neg_ne_zero.2 hb_eq) hp_pos.ne'), mul_zero]
      · rw [← Real.rpow_add (norm_pos_iff.2 hx0)]; congr 1; field_simp [hp_pos.ne']; ring
    have h1 := (abs_rpow_sub_rpow_le_sum hp1 (norm_nonneg (sobolevH2Value u x))
      (norm_nonneg (sobolevH2Value v x))).trans (mul_le_mul_of_nonneg_left
      (hx.symm ▸ abs_norm_sub_norm_le (sobolevH2Value u x) (sobolevH2Value v x)) (by positivity))
    exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (norm_nonneg x) _)).trans_eq
      (by dsimp [F, G]; rw [hsplit]; ring)
  have hsum_int_le : ∫ x : E, ‖x‖ ^ (-b) * (‖sobolevH2Value u x‖ + ‖sobolevH2Value v x‖) ^ p ≤
      2 ^ p * K₀ * (‖sobolevH2Laplacian u‖ + ‖sobolevH2Laplacian v‖) ^ p := by
    calc ∫ x : E, ‖x‖ ^ (-b) * (‖sobolevH2Value u x‖ + ‖sobolevH2Value v x‖) ^ p
        ≤ ∫ x : E, 2 ^ p * (‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p +
            ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p) :=
          integral_mono_ae hint_sum ((hint_u.add hint_v).const_mul (2 ^ p)) (.of_forall hsum_dom)
      _ = 2 ^ p * ((∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) +
            (∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p)) := by
          rw [integral_const_mul, integral_add hint_u hint_v]
      _ ≤ 2 ^ p * (K₀ * ‖sobolevH2Laplacian u‖ ^ p + K₀ * ‖sobolevH2Laplacian v‖ ^ p) := by gcongr
      _ = 2 ^ p * K₀ * (‖sobolevH2Laplacian u‖ ^ p + ‖sobolevH2Laplacian v‖ ^ p) := by ring
      _ ≤ 2 ^ p * K₀ * (‖sobolevH2Laplacian u‖ + ‖sobolevH2Laplacian v‖) ^ p := by
          gcongr; exact rpow_add_rpow_le_add_rpow hp1 (norm_nonneg _) (norm_nonneg _)
  have hF_int_le : (∫ x : E, F x ^ q₁) ^ (1 / q₁) ≤
      (2 ^ p * K₀) ^ ((p - 1) / p) *
        (‖sobolevH2Laplacian u‖ + ‖sobolevH2Laplacian v‖) ^ (p - 1) := by
    rw [hFq_eq, show 1 / q₁ = (p - 1) / p by dsimp [q₁]; field_simp [hp_sub_pos.ne', hp_pos.ne']]
    calc (∫ x : E, ‖x‖ ^ (-b) * (‖sobolevH2Value u x‖ + ‖sobolevH2Value v x‖) ^ p) ^ ((p - 1) / p)
        ≤ (2 ^ p * K₀ *
            (‖sobolevH2Laplacian u‖ + ‖sobolevH2Laplacian v‖) ^ p) ^ ((p - 1) / p) :=
          Real.rpow_le_rpow (integral_nonneg fun x ↦
            mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
              (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _))
            hsum_int_le (by positivity)
      _ = (2 ^ p * K₀) ^ ((p - 1) / p) *
            (‖sobolevH2Laplacian u‖ + ‖sobolevH2Laplacian v‖) ^ (p - 1) := by
          rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg two_pos.le _) hK₀_pos.le)
              (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _),
            ← Real.rpow_mul (add_nonneg (norm_nonneg _) (norm_nonneg _)),
            mul_div_cancel₀ _ hp_pos.ne']
  have hG_int_le : (∫ x : E, G x ^ p) ^ (1 / p) ≤ K₀ ^ (1 / p) * ‖sobolevH2Laplacian (u - v)‖ := by
    rw [hGp_eq]
    calc (∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value (u - v) x‖ ^ p) ^ (1 / p)
        ≤ (K₀ * ‖sobolevH2Laplacian (u - v)‖ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun x ↦
            mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))
            hbound_uv (by positivity)
      _ = K₀ ^ (1 / p) * ‖sobolevH2Laplacian (u - v)‖ := by
          rw [Real.mul_rpow hK₀_pos.le (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hconst_eq : p * ((2 ^ p * K₀) ^ ((p - 1) / p) * K₀ ^ (1 / p)) = p * 2 ^ (p - 1) * K₀ := by
    rw [Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hK₀_pos.le,
      ← Real.rpow_mul two_pos.le, mul_div_cancel₀ _ hp_pos.ne',
      mul_assoc ((2 : ℝ) ^ (p - 1)), ← Real.rpow_add hK₀_pos,
      show (p - 1) / p + 1 / p = 1 by field_simp [hp_pos.ne']; ring, Real.rpow_one]
    ring
  calc |(∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) -
          (∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p)|
      = |∫ x : E, ((‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) -
          (‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p))| := by rw [← integral_sub hint_u hint_v]
    _ ≤ ∫ x : E, |(‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) -
          (‖x‖ ^ (-b) * ‖sobolevH2Value v x‖ ^ p)| := abs_integral_le_integral_abs
    _ ≤ ∫ x : E, p * (F x * G x) :=
        integral_mono_ae (hint_u.sub hint_v).abs (hFG_raw.const_mul p) hpt_diff
    _ = p * ∫ x : E, F x * G x := integral_const_mul p _
    _ ≤ p * ((∫ x : E, F x ^ q₁) ^ (1 / q₁) * (∫ x : E, G x ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hholder hp_pos.le
    _ ≤ p * (((2 ^ p * K₀) ^ ((p - 1) / p) *
            (‖sobolevH2Laplacian u‖ + ‖sobolevH2Laplacian v‖) ^ (p - 1)) *
          (K₀ ^ (1 / p) * ‖sobolevH2Laplacian (u - v)‖)) := by gcongr
    _ = p * 2 ^ (p - 1) * K₀ *
          (‖sobolevH2Laplacian u‖ + ‖sobolevH2Laplacian v‖) ^ (p - 1) *
          ‖sobolevH2Laplacian (u - v)‖ := by rw [← hconst_eq]; ring

/-- **Continuity of the critical weighted Rellich–Sobolev functional on `H^{2}(E, ℂ)`**
(`5 ≤ finrank ℝ E`, `0 ≤ b ≤ 4`). -/
theorem continuous_weightedRellichSobolev_of_h2 (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    Continuous (fun u : H^{2}(E, ℂ) ↦
      ∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b) := by
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hp_sub : 0 ≤ p - 1 := by linarith [two_le_rellichSobolevExp hn hb4]
  obtain ⟨C, hCpos, hLip⟩ := abs_weightedRellichSobolev_sub_le (E := E) hn hb0 hb4
  rw [continuous_iff_continuousAt]; intro u₀
  rw [Metric.continuousAt_iff]; intro ε hε
  let M : ℝ :=
    C * (2 * ‖sobolevH2Laplacian u₀‖ + 4 * Real.pi ^ 2) ^ (p - 1) * (4 * Real.pi ^ 2) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun {u} hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u - u₀‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have huε : ‖u - u₀‖ < ε / M := lt_of_lt_of_le hu (min_le_right _ _)
  have hlap_diff : ‖sobolevH2Laplacian (u - u₀)‖ ≤ 4 * Real.pi ^ 2 * ‖u - u₀‖ :=
    norm_sobolevH2Laplacian_le (u - u₀)
  have hlap_u : ‖sobolevH2Laplacian u‖ ≤ ‖sobolevH2Laplacian u₀‖ + 4 * Real.pi ^ 2 := by
    have htri := norm_add_le (sobolevH2Laplacian u₀) (sobolevH2Laplacian (u - u₀))
    rw [← map_add, add_sub_cancel] at htri
    nlinarith [Real.pi_pos]
  have hsum_le : (‖sobolevH2Laplacian u‖ + ‖sobolevH2Laplacian u₀‖) ^ (p - 1) ≤
      (2 * ‖sobolevH2Laplacian u₀‖ + 4 * Real.pi ^ 2) ^ (p - 1) :=
    Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith) hp_sub
  calc |(∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ p) -
          (∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u₀ x‖ ^ p)|
      ≤ C * (‖sobolevH2Laplacian u‖ + ‖sobolevH2Laplacian u₀‖) ^ (p - 1) *
          ‖sobolevH2Laplacian (u - u₀)‖ := hLip u u₀
    _ ≤ C * (2 * ‖sobolevH2Laplacian u₀‖ + 4 * Real.pi ^ 2) ^ (p - 1) *
          (4 * Real.pi ^ 2 * ‖u - u₀‖) := by gcongr
    _ ≤ M * ‖u - u₀‖ := by dsimp [M]; nlinarith [norm_nonneg (u - u₀)]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left huε hM_pos
    _ = ε := mul_div_cancel₀ _ hM_pos.ne'

end ComplexLipschitz

end BiharmonicSchrodinger
