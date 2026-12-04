module

public import PaperLib.Analysis.FractionalSobolev.CosineGagliardo
public import PaperLib.Analysis.FractionalSobolev.HerbstSubordination

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Sharp Relativistic Fractional Hardy Inequality on Real Fractional Sobolev Spaces

For a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E` and
fractional order `0 < s < 1` in the subcritical regime `2 * s < N`, this module proves Herbst's
sharp relativistic fractional Hardy inequality (I. W. Herbst, *Comm. Math. Phys.* **53** (1977),
285--294) on `PaperLib.RealFracSobolev E s` under standard Lean axioms, building on the sharp
constant `herbstHardyConst` and Gaussian Riesz subordination identities from
`PaperLib.Analysis.FractionalSobolev.HerbstSubordination`:

1. **Sharp lower-integral, Bochner, cosine-Gagliardo, and subset fractional Hardy inequalities**:
   combining Schur's test with homogeneous weight `‖y‖ ^ (-(N / 2 + s))`, Plancherel `L²` duality,
   absolute-value contraction (`RealFracSobolev.abs`), and monotone convergence yields
   `lintegral_sq_div_norm_rpow_le`, subcritical Lebesgue integrability
   `integrable_sq_div_norm_rpow`, the Bochner inequality `herbst_hardy_inequality`, the
   cosine-normalized nonlocal difference-quotient form `herbst_hardy_cosineGagliardo`, and the
   subset restriction `herbst_hardy_setIntegral`.
2. **Bilinear fractional Hardy pairing**:
   pointwise domination and `ENNReal` Cauchy--Schwarz yield `integrable_mul_div_norm_rpow`,
   `abs_integral_mul_div_norm_rpow_le`, and `abs_setIntegral_mul_div_norm_rpow_le` with sharp
   constant `(herbstHardyConst (Module.finrank ℝ E) s)⁻¹`.
3. **Domain-authentic positivity witness and critical/supercritical borderline failure**:
   we construct an active nonzero witness in `RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (1 / 2)`
   with strictly positive Hardy integral and fractional seminorm
   (`exists_pos_herbst_hardy_euclidean_three`), and prove that whenever `1 ≤ Module.finrank ℝ E`
   and `Module.finrank ℝ E ≤ 2 * s`, there exists a nonzero `u ∈ RealFracSobolev E s` for which
   `x ↦ (u x) ^ 2 / ‖x‖ ^ (2 * s)` fails to be Lebesgue integrable
   (`exists_not_integrable_sq_div_norm_rpow_of_finrank_le`).

## Main declarations

* `TauCeti.RealFracSobolev.lintegral_sq_div_norm_rpow_le`,
  `TauCeti.RealFracSobolev.integrable_sq_div_norm_rpow`,
  `TauCeti.RealFracSobolev.herbst_hardy_inequality`,
  `TauCeti.RealFracSobolev.herbst_hardy_cosineGagliardo`,
  `TauCeti.RealFracSobolev.herbst_hardy_setIntegral`:
  sharp fractional Hardy inequality in lower-integral, Bochner, cosine-Gagliardo, and subset forms.
* `TauCeti.RealFracSobolev.integrable_mul_div_norm_rpow`,
  `TauCeti.RealFracSobolev.abs_integral_mul_div_norm_rpow_le`,
  `TauCeti.RealFracSobolev.abs_setIntegral_mul_div_norm_rpow_le`:
  integrability and sharp Cauchy--Schwarz bounds for the bilinear Hardy pairing.
* `TauCeti.RealFracSobolev.exists_pos_herbst_hardy_euclidean_three`,
  `TauCeti.RealFracSobolev.exists_not_integrable_sq_div_norm_rpow_of_finrank_le`:
  relativistic `ℝ³` positivity witness and critical/supercritical non-integrability witness.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

/-! ### 1. Schur–Plancherel proof of the sharp lower-integral Herbst–Hardy inequality -/

section CoreProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem ennreal_le_of_mul_le_mul_left {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul] at h1

/-- **Sharp lower-integral Herbst--Hardy inequality** on `RealFracSobolev E s`:
for `0 < s < 1` and `2 * s < Module.finrank ℝ E`,
`ENNReal.ofReal (herbstHardyConst (finrank ℝ E) s) * ∫⁻ x, ofReal ((u x)² / ‖x‖^{2s})`
is bounded above by `ENNReal.ofReal u.fracSeminormSq`. -/
theorem lintegral_sq_div_norm_rpow_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) (u : RealFracSobolev E s) :
    ENNReal.ofReal (herbstHardyConst (Module.finrank ℝ E) s) *
        (∫⁻ x : E, ENNReal.ofReal ((u x) ^ 2 / ‖x‖ ^ (2 * s))) ≤
      ENNReal.ofReal u.fracSeminormSq := by
  have : Nontrivial E :=
    Module.finrank_pos_iff.mp ((Nat.cast_pos (α := ℝ)).mp (by linarith))
  set n : ℕ := Module.finrank ℝ E
  set N : ℝ := (n : ℝ)
  have hΛ_pos : 0 < herbstHardyConst n s := herbstHardyConst_pos hs₀ hNs
  let v : RealFracSobolev E s := TauCeti.RealFracSobolev.abs hs₀ hs₁ u
  have hv_le : v.fracSeminormSq ≤ u.fracSeminormSq := fracSeminormSq_abs_le hs₀ hs₁ u
  let v₀ : E → ℝ := fun x ↦ |(Lp.aestronglyMeasurable v.toLp).mk v.toLp x|
  have hv₀_meas : Measurable v₀ :=
    continuous_abs.measurable.comp (Lp.aestronglyMeasurable v.toLp).measurable_mk
  have hv₀_nn : ∀ x : E, 0 ≤ v₀ x := fun _ ↦ _root_.abs_nonneg _
  have hv₀_ae_u : v₀ =ᵐ[volume] fun x : E ↦ |u x| := by
    filter_upwards [(Lp.aestronglyMeasurable v.toLp).ae_eq_mk, abs_toLp_ae hs₀ hs₁ u]
      with x hmk habs
    dsimp only [v₀]
    rw [← hmk, habs, _root_.abs_abs, coe_apply]
  have hv₀_ae_v : v₀ =ᵐ[volume] fun x : E ↦ v x := by
    filter_upwards [(Lp.aestronglyMeasurable v.toLp).ae_eq_mk, abs_nonneg_ae hs₀ hs₁ u]
      with x hmk hnn
    dsimp only [v₀]
    rw [← hmk, ← coe_apply, _root_.abs_of_nonneg hnn]
  let A : ℕ → Set E := fun k ↦
    {x : E | ((k : ℝ) + 1)⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ (k : ℝ) + 1 ∧ v₀ x ≤ (k : ℝ) + 1}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    (measurableSet_le measurable_const measurable_norm).inter
      ((measurableSet_le measurable_norm measurable_const).inter
        (measurableSet_le hv₀_meas measurable_const))
  have hA_sub : ∀ k : ℕ, A k ⊆ closedBall (0 : E) ((k : ℝ) + 1) := fun k x hx ↦ by
    simpa [mem_closedBall, dist_zero_right] using hx.2.1
  let g : ℕ → E → ℝ := fun k ↦ (A k).indicator (fun x ↦ v₀ x * ‖x‖ ^ (-s))
  let h : ℕ → E → ℝ := fun k x ↦ g k x * ‖x‖ ^ (-s)
  have hbound_k : ∀ k : ℕ,
      ENNReal.ofReal (herbstHardyConst n s) *
        (∫⁻ x : E, ENNReal.ofReal ((g k x) ^ 2)) ≤ ENNReal.ofReal u.fracSeminormSq := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hg_meas : Measurable (g k) :=
      (hv₀_meas.mul (measurable_norm.pow_const (-s))).indicator (hA_meas k)
    have hh_meas : Measurable (h k) := hg_meas.mul (measurable_norm.pow_const (-s))
    have hg_nn : ∀ x : E, 0 ≤ g k x := fun x ↦ by
      dsimp only [g]
      by_cases hx : x ∈ A k
      · rw [indicator_of_mem hx]; exact mul_nonneg (hv₀_nn x) (Real.rpow_nonneg (norm_nonneg x) _)
      · rw [indicator_of_notMem hx]
    have hh_nn : ∀ x : E, 0 ≤ h k x := fun x ↦
      mul_nonneg (hg_nn x) (Real.rpow_nonneg (norm_nonneg x) _)
    have hg_zero : g k 0 = 0 := by
      have h0not : (0 : E) ∉ A k := fun hm ↦ by
        have := hm.1; rw [norm_zero] at this; linarith [inv_pos.mpr hk1]
      exact indicator_of_notMem h0not _
    set Mg : ℝ := ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ s
    set Mh : ℝ := Mg * ((k : ℝ) + 1) ^ s
    have hMg_nn : 0 ≤ Mg := by dsimp only [Mg]; positivity
    have hMh_nn : 0 ≤ Mh := by dsimp only [Mh]; positivity
    have hB_meas : MeasurableSet (closedBall (0 : E) ((k : ℝ) + 1)) :=
      isClosed_closedBall.measurableSet
    let Bind : E → ℝ := (closedBall (0 : E) ((k : ℝ) + 1)).indicator fun _ ↦ (1 : ℝ)
    have hB_int : Integrable Bind volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator hB_meas
    have hB_mem2 : MemLp Bind 2 volume :=
      memLp_indicator_const 2 hB_meas.nullMeasurableSet (1 : ℝ)
        (Or.inr measure_closedBall_lt_top.ne)
    have hg_le_B : ∀ x : E, ‖g k x‖ ≤ Mg * Bind x := fun x ↦ by
      rw [Real.norm_of_nonneg (hg_nn x)]
      by_cases hx : x ∈ A k
      · dsimp only [Bind, g]
        rw [indicator_of_mem (hA_sub k hx), mul_one, indicator_of_mem hx]
        have hrpow : ‖x‖ ^ (-s) ≤ ((k : ℝ) + 1) ^ s := by
          have h1 := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hk1) hx.1
            (neg_nonpos.mpr hs₀.le)
          rwa [Real.inv_rpow hk1.le, ← Real.rpow_neg hk1.le, neg_neg] at h1
        exact mul_le_mul hx.2.2 hrpow (by positivity) hk1.le
      · have hgx : g k x = 0 := indicator_of_notMem hx _
        rw [hgx]
        by_cases hxb : x ∈ closedBall (0 : E) ((k : ℝ) + 1) <;>
          simp [Bind, hxb, hMg_nn]
    have hh_le_B : ∀ x : E, ‖h k x‖ ≤ Mh * Bind x := fun x ↦ by
      rw [Real.norm_of_nonneg (hh_nn x)]
      by_cases hx : x ∈ A k
      · dsimp only [Bind, h]
        rw [indicator_of_mem (hA_sub k hx), mul_one]
        have hrpow : ‖x‖ ^ (-s) ≤ ((k : ℝ) + 1) ^ s := by
          have h1 := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hk1) hx.1
            (neg_nonpos.mpr hs₀.le)
          rwa [Real.inv_rpow hk1.le, ← Real.rpow_neg hk1.le, neg_neg] at h1
        have hgx_le : g k x ≤ Mg := by
          have hbx := hg_le_B x
          dsimp only [Bind] at hbx
          rwa [Real.norm_of_nonneg (hg_nn x), indicator_of_mem (hA_sub k hx), mul_one] at hbx
        exact mul_le_mul hgx_le hrpow (by positivity) hMg_nn
      · have hgx : g k x = 0 := indicator_of_notMem hx _
        rw [show h k x = 0 by simp [h, hgx]]
        by_cases hxb : x ∈ closedBall (0 : E) ((k : ℝ) + 1) <;>
          simp [Bind, hxb, hMh_nn]
    have hg_mem2 : MemLp (g k) 2 volume :=
      (hB_mem2.const_mul Mg).mono hg_meas.aestronglyMeasurable
        (.of_forall fun x ↦ (hg_le_B x).trans (Real.le_norm_self _))
    have hgsq_int : Integrable (fun x : E ↦ (g k x) ^ 2) volume := hg_mem2.integrable_sq
    have hh_int : Integrable (h k) volume :=
      (hB_int.const_mul Mh).mono' hh_meas.aestronglyMeasurable (.of_forall hh_le_B)
    have hh_mem2 : MemLp (h k) 2 volume :=
      (hB_mem2.const_mul Mh).mono hh_meas.aestronglyMeasurable
        (.of_forall fun x ↦ (hh_le_B x).trans (Real.le_norm_self _))
    -- Schur estimate for `h k`
    set μP : Measure (E × E) := (volume : Measure E).prod volume
    let K₁ : E × E → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal ((g k p.1) ^ 2 * ‖p.1‖ ^ (N / 2 - s) *
        (‖p.1 - p.2‖ ^ (-(N - 2 * s)) * ‖p.2‖ ^ (-(N / 2 + s))))
    have hK₁_meas : Measurable K₁ := by
      refine ENNReal.measurable_ofReal.comp ?_
      exact (((hg_meas.comp measurable_fst).pow_const 2).mul
        (measurable_fst.norm.pow_const _)).mul
        (((measurable_fst.sub measurable_snd).norm.pow_const _).mul
          (measurable_snd.norm.pow_const _))
    have hpt_schur : ∀ p : E × E,
        ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal (h k p.1 * h k p.2 / ‖p.1 - p.2‖ ^ (N - 2 * s)) ≤
          K₁ p + K₁ p.swap := fun ⟨x, y⟩ ↦ by
      by_cases hxy : x = y
      · subst hxy
        rw [sub_self, norm_zero, Real.zero_rpow (by linarith : N - 2 * s ≠ 0),
          div_zero, ENNReal.ofReal_zero, mul_zero]
        exact zero_le
      · by_cases hx0 : x = 0
        · subst hx0; simp [h, hg_zero]
        · by_cases hy0 : y = 0
          · subst hy0; simp [h, hg_zero]
          · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
            have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
            have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
            dsimp only [K₁, Prod.swap_prod_mk]
            rw [← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            set α : ℝ := g k x * (‖x‖ / ‖y‖) ^ (N / 4)
            set β : ℝ := g k y * (‖y‖ / ‖x‖) ^ (N / 4)
            have hαβ : α * β = g k x * g k y := by
              dsimp only [α, β]
              have hmul_rpow : (‖x‖ / ‖y‖) ^ (N / 4) * (‖y‖ / ‖x‖) ^ (N / 4) = 1 := by
                rw [← Real.mul_rpow (div_nonneg hx_pos.le hy_pos.le)
                  (div_nonneg hy_pos.le hx_pos.le),
                  div_mul_div_cancel₀ hy_pos.ne', div_self hx_pos.ne', Real.one_rpow]
              calc g k x * (‖x‖ / ‖y‖) ^ (N / 4) * (g k y * (‖y‖ / ‖x‖) ^ (N / 4))
                  = g k x * g k y * ((‖x‖ / ‖y‖) ^ (N / 4) * (‖y‖ / ‖x‖) ^ (N / 4)) := by ring
                _ = g k x * g k y := by rw [hmul_rpow, mul_one]
            have hcs : 2 * (g k x * g k y) ≤ α ^ 2 + β ^ 2 := by
              rw [← hαβ]; nlinarith [sq_nonneg (α - β)]
            have hw_nn : 0 ≤ ‖x‖ ^ (-s) * ‖y‖ ^ (-s) * ‖x - y‖ ^ (-(N - 2 * s)) := by positivity
            have hlhs_eq : 2 * (h k x * h k y / ‖x - y‖ ^ (N - 2 * s)) =
                2 * (g k x * g k y) * (‖x‖ ^ (-s) * ‖y‖ ^ (-s) * ‖x - y‖ ^ (-(N - 2 * s))) := by
              dsimp only [h]
              rw [div_eq_mul_inv, ← Real.rpow_neg hxy_pos.le]
              ring
            have ht1 : α ^ 2 * (‖x‖ ^ (-s) * ‖y‖ ^ (-s) * ‖x - y‖ ^ (-(N - 2 * s))) =
                (g k x) ^ 2 * ‖x‖ ^ (N / 2 - s) *
                  (‖x - y‖ ^ (-(N - 2 * s)) * ‖y‖ ^ (-(N / 2 + s))) := by
              dsimp only [α]
              rw [mul_pow, ← Real.rpow_natCast ((‖x‖ / ‖y‖) ^ (N / 4)) 2,
                ← Real.rpow_mul (div_nonneg hx_pos.le hy_pos.le),
                show N / 4 * (2 : ℕ) = N / 2 by push_cast; ring,
                Real.div_rpow hx_pos.le hy_pos.le, div_eq_mul_inv, ← Real.rpow_neg hy_pos.le]
              have hx_p : ‖x‖ ^ (N / 2) * ‖x‖ ^ (-s) = ‖x‖ ^ (N / 2 - s) := by
                rw [← Real.rpow_add hx_pos, ← sub_eq_add_neg]
              have hy_p : ‖y‖ ^ (-(N / 2)) * ‖y‖ ^ (-s) = ‖y‖ ^ (-(N / 2 + s)) := by
                rw [← Real.rpow_add hy_pos]; congr 1; ring
              calc (g k x) ^ 2 * (‖x‖ ^ (N / 2) * ‖y‖ ^ (-(N / 2))) *
                    (‖x‖ ^ (-s) * ‖y‖ ^ (-s) * ‖x - y‖ ^ (-(N - 2 * s)))
                  = (g k x) ^ 2 * (‖x‖ ^ (N / 2) * ‖x‖ ^ (-s)) *
                      (‖x - y‖ ^ (-(N - 2 * s)) * (‖y‖ ^ (-(N / 2)) * ‖y‖ ^ (-s))) := by ring
                _ = (g k x) ^ 2 * ‖x‖ ^ (N / 2 - s) *
                      (‖x - y‖ ^ (-(N - 2 * s)) * ‖y‖ ^ (-(N / 2 + s))) := by rw [hx_p, hy_p]
            have ht2 : β ^ 2 * (‖x‖ ^ (-s) * ‖y‖ ^ (-s) * ‖x - y‖ ^ (-(N - 2 * s))) =
                (g k y) ^ 2 * ‖y‖ ^ (N / 2 - s) *
                  (‖y - x‖ ^ (-(N - 2 * s)) * ‖x‖ ^ (-(N / 2 + s))) := by
              dsimp only [β]
              rw [mul_pow, ← Real.rpow_natCast ((‖y‖ / ‖x‖) ^ (N / 4)) 2,
                ← Real.rpow_mul (div_nonneg hy_pos.le hx_pos.le),
                show N / 4 * (2 : ℕ) = N / 2 by push_cast; ring,
                Real.div_rpow hy_pos.le hx_pos.le, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le,
                norm_sub_rev x y]
              have hy_p : ‖y‖ ^ (N / 2) * ‖y‖ ^ (-s) = ‖y‖ ^ (N / 2 - s) := by
                rw [← Real.rpow_add hy_pos, ← sub_eq_add_neg]
              have hx_p : ‖x‖ ^ (-(N / 2)) * ‖x‖ ^ (-s) = ‖x‖ ^ (-(N / 2 + s)) := by
                rw [← Real.rpow_add hx_pos]; congr 1; ring
              calc (g k y) ^ 2 * (‖y‖ ^ (N / 2) * ‖x‖ ^ (-(N / 2))) *
                    (‖x‖ ^ (-s) * ‖y‖ ^ (-s) * ‖y - x‖ ^ (-(N - 2 * s)))
                  = (g k y) ^ 2 * (‖y‖ ^ (N / 2) * ‖y‖ ^ (-s)) *
                      (‖y - x‖ ^ (-(N - 2 * s)) * (‖x‖ ^ (-(N / 2)) * ‖x‖ ^ (-s))) := by ring
                _ = (g k y) ^ 2 * ‖y‖ ^ (N / 2 - s) *
                      (‖y - x‖ ^ (-(N - 2 * s)) * ‖x‖ ^ (-(N / 2 + s))) := by rw [hy_p, hx_p]
            rw [hlhs_eq, ← ht1, ← ht2, ← add_mul]
            exact mul_le_mul_of_nonneg_right hcs hw_nn
    have hK₁_eval :
        ENNReal.ofReal (TauCeti.rieszPotentialConst n (2 * s)) * (∫⁻ p : E × E, K₁ p ∂μP) =
          ENNReal.ofReal ((herbstHardyConst n s)⁻¹ * ∫ x : E, (g k x) ^ 2) := by
      rw [lintegral_prod _ hK₁_meas.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hinner_x : ∀ x : E,
          ENNReal.ofReal (TauCeti.rieszPotentialConst n (2 * s)) * (∫⁻ y : E, K₁ (x, y)) =
            ENNReal.ofReal ((herbstHardyConst n s)⁻¹ * (g k x) ^ 2) := fun x ↦ by
        by_cases hx0 : x = 0
        · subst hx0; simp [K₁, hg_zero]
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hpull : ∀ y : E, K₁ (x, y) =
              ENNReal.ofReal ((g k x) ^ 2 * ‖x‖ ^ (N / 2 - s)) *
                ENNReal.ofReal (‖x - y‖ ^ (-(N - 2 * s)) * ‖y‖ ^ (-(N / 2 + s))) :=
            fun _ ↦ ENNReal.ofReal_mul (by positivity)
          simp_rw [hpull]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            mul_left_comm (ENNReal.ofReal (TauCeti.rieszPotentialConst n (2 * s))),
            rieszConst_mul_lintegral_schur_weight hs₀ hNs hx0,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hx_cancel : ‖x‖ ^ (N / 2 - s) * ‖x‖ ^ (-(N / 2 - s)) = 1 := by
            rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
          calc (g k x) ^ 2 * ‖x‖ ^ (N / 2 - s) *
                ((herbstHardyConst n s)⁻¹ * ‖x‖ ^ (-(N / 2 - s)))
              = (herbstHardyConst n s)⁻¹ * (g k x) ^ 2 *
                  (‖x‖ ^ (N / 2 - s) * ‖x‖ ^ (-(N / 2 - s))) := by ring
            _ = (herbstHardyConst n s)⁻¹ * (g k x) ^ 2 := by rw [hx_cancel, mul_one]
      simp_rw [hinner_x]
      rw [← ofReal_integral_eq_lintegral_ofReal (hgsq_int.const_mul _)
        (.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr hΛ_pos.le) (sq_nonneg _)),
        integral_const_mul]
    have hK₂_eq : (∫⁻ p : E × E, K₁ p.swap ∂μP) = ∫⁻ p : E × E, K₁ p ∂μP :=
      Measure.measurePreserving_swap.lintegral_comp hK₁_meas
    have hschur :
        (∫⁻ ξ : E, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (-(2 * s)) *
            ‖𝓕 (fun x : E ↦ (h k x : ℂ)) ξ‖ ^ 2)) ≤
          ENNReal.ofReal ((herbstHardyConst n s)⁻¹ * ∫ x : E, (g k x) ^ 2) := by
      rw [lintegral_fourier_riesz_energy hh_meas hh_nn hh_int hs₀ hNs]
      refine ennreal_le_of_mul_le_mul_left
        (by norm_num : ENNReal.ofReal (2 : ℝ) ≠ 0) ENNReal.ofReal_ne_top ?_
      rw [mul_left_comm (ENNReal.ofReal (2 : ℝ)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (TauCeti.rieszPotentialConst n (2 * s)) *
              (∫⁻ p : E × E, ENNReal.ofReal 2 *
                ENNReal.ofReal (h k p.1 * h k p.2 / ‖p.1 - p.2‖ ^ (N - 2 * s)) ∂μP)
          ≤ ENNReal.ofReal (TauCeti.rieszPotentialConst n (2 * s)) *
              (∫⁻ p : E × E, (K₁ p + K₁ p.swap) ∂μP) := by
              gcongr with p; exact hpt_schur p
        _ = ENNReal.ofReal (TauCeti.rieszPotentialConst n (2 * s)) * (∫⁻ p : E × E, K₁ p ∂μP) +
              ENNReal.ofReal (TauCeti.rieszPotentialConst n (2 * s)) *
                (∫⁻ p : E × E, K₁ p.swap ∂μP) := by
              rw [lintegral_add_left hK₁_meas, mul_add]
        _ = ENNReal.ofReal 2 *
              ENNReal.ofReal ((herbstHardyConst n s)⁻¹ * ∫ x : E, (g k x) ^ 2) := by
              rw [hK₂_eq, hK₁_eval, ← two_mul, ENNReal.ofReal_ofNat]
    -- Plancherel `L²` duality + `ENNReal` Cauchy–Schwarz
    have hhℂ_int : Integrable (fun x : E ↦ (h k x : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hh_int
    have hhℂ_mem2 : MemLp (fun x : E ↦ (h k x : ℂ)) 2 volume :=
      Complex.ofRealCLM.comp_memLp' hh_mem2
    set H : Lp ℂ 2 (volume : Measure E) := hhℂ_mem2.toLp _
    have hplanch : ⟪v.fourierLp, (𝓕 H : Lp ℂ 2 (volume : Measure E))⟫_ℂ =
        ⟪Complex.ofRealCLM.compLp v.toLp, H⟫_ℂ := by
      rw [v.fourierLp_def]
      exact (Lp.fourierTransformₗᵢ E ℂ).inner_map_map (Complex.ofRealCLM.compLp v.toLp) H
    have hspatial : RCLike.re ⟪Complex.ofRealCLM.compLp v.toLp, H⟫_ℂ =
        ∫ x : E, (g k x) ^ 2 := by
      rw [L2.inner_def, RCLike.re_to_complex]
      change Complex.reCLM (∫ x : E, ⟪(Complex.ofRealCLM.compLp v.toLp) x, H x⟫_ℂ) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp v.toLp, hhℂ_mem2.coeFn_toLp, hv₀_ae_v]
        with x hvx hhx hv₀x
      rw [hvx, hhx, ← coe_apply, ← hv₀x]
      simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply, RCLike.inner_apply,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp only [h, g]
      by_cases hx : x ∈ A k
      · rw [indicator_of_mem hx]; ring
      · simp [hx]
    have hfreq_le : (∫ x : E, (g k x) ^ 2) ≤
        ∫ ξ : E, ‖v.fourierLp ξ‖ * ‖𝓕 (fun x : E ↦ (h k x : ℂ)) ξ‖ := by
      rw [← hspatial, ← hplanch, L2.inner_def, RCLike.re_to_complex]
      calc (∫ ξ : E, ⟪v.fourierLp ξ, (𝓕 H : Lp ℂ 2 (volume : Measure E)) ξ⟫_ℂ).re
          ≤ ‖∫ ξ : E, ⟪v.fourierLp ξ, (𝓕 H : Lp ℂ 2 (volume : Measure E)) ξ⟫_ℂ‖ :=
            Complex.re_le_norm _
        _ ≤ ∫ ξ : E, ‖⟪v.fourierLp ξ, (𝓕 H : Lp ℂ 2 (volume : Measure E)) ξ⟫_ℂ‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ ξ : E, ‖v.fourierLp ξ‖ * ‖(𝓕 H : Lp ℂ 2 (volume : Measure E)) ξ‖ := by
            refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
            dsimp only
            rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
        _ = ∫ ξ : E, ‖v.fourierLp ξ‖ * ‖𝓕 (fun x : E ↦ (h k x : ℂ)) ξ‖ := by
            refine integral_congr_ae ((hhℂ_int.coeFn_fourier_toLp hhℂ_mem2).mono fun ξ hξ ↦ ?_)
            dsimp only [H] at hξ ⊢
            rw [hξ]
    set Ik : ℝ := ∫ x : E, (g k x) ^ 2
    have hIk_nn : 0 ≤ Ik := integral_nonneg fun _ ↦ sq_nonneg _
    have hint_prod_ξ : Integrable
        (fun ξ : E ↦ ‖v.fourierLp ξ‖ * ‖𝓕 (fun x : E ↦ (h k x : ℂ)) ξ‖) volume := by
      refine ((Lp.memLp v.fourierLp).norm.integrable_mul
        (Lp.memLp (𝓕 H : Lp ℂ 2 (volume : Measure E))).norm).congr ?_
      filter_upwards [hhℂ_int.coeFn_fourier_toLp hhℂ_mem2] with ξ hξ
      dsimp only [H] at hξ ⊢
      simp [hξ]
    let F₁ : E → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ s * ‖v.fourierLp ξ‖)
    let F₂ : E → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (-s) * ‖𝓕 (fun x : E ↦ (h k x : ℂ)) ξ‖)
    have hF₁_meas : AEMeasurable F₁ volume := by
      refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
      exact (((measurable_const.mul measurable_norm).pow_const s).aemeasurable).mul
        (Lp.aestronglyMeasurable v.fourierLp).norm.aemeasurable
    have hF₂_meas : AEMeasurable F₂ volume := by
      refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
      exact ((measurable_const.mul measurable_norm).pow_const (-s)).mul
        hhℂ_int.continuous_fourier.measurable.norm
    have hzero_ξ : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    have hlhs_cs : ENNReal.ofReal Ik ≤ ∫⁻ ξ : E, F₁ ξ * F₂ ξ := by
      calc ENNReal.ofReal Ik
          ≤ ENNReal.ofReal (∫ ξ : E, ‖v.fourierLp ξ‖ * ‖𝓕 (fun x : E ↦ (h k x : ℂ)) ξ‖) :=
            ENNReal.ofReal_le_ofReal hfreq_le
        _ = ∫⁻ ξ : E, ENNReal.ofReal
              (‖v.fourierLp ξ‖ * ‖𝓕 (fun x : E ↦ (h k x : ℂ)) ξ‖) :=
            ofReal_integral_eq_lintegral_ofReal hint_prod_ξ
              (.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ∫⁻ ξ : E, F₁ ξ * F₂ ξ := by
            refine lintegral_congr_ae (hzero_ξ.mono fun ξ hξ ↦ ?_)
            dsimp only [F₁, F₂]
            have h2p : 0 < 2 * Real.pi * ‖ξ‖ :=
              mul_pos (mul_pos zero_lt_two Real.pi_pos) (norm_pos_iff.mpr hξ)
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hcanc : (2 * Real.pi * ‖ξ‖) ^ s * (2 * Real.pi * ‖ξ‖) ^ (-s) = 1 := by
              rw [← Real.rpow_add h2p, add_neg_cancel, Real.rpow_zero]
            calc ‖v.fourierLp ξ‖ * ‖𝓕 (fun x : E ↦ (h k x : ℂ)) ξ‖
                = ((2 * Real.pi * ‖ξ‖) ^ s * (2 * Real.pi * ‖ξ‖) ^ (-s)) *
                    (‖v.fourierLp ξ‖ * ‖𝓕 (fun x : E ↦ (h k x : ℂ)) ξ‖) := by rw [hcanc, one_mul]
              _ = (2 * Real.pi * ‖ξ‖) ^ s * ‖v.fourierLp ξ‖ *
                    ((2 * Real.pi * ‖ξ‖) ^ (-s) * ‖𝓕 (fun x : E ↦ (h k x : ℂ)) ξ‖) := by ring
    have hF₁_sq : (∫⁻ ξ : E, F₁ ξ ^ (2 : ℝ)) ≤ ENNReal.ofReal u.fracSeminormSq := by
      have hint_vf : Integrable
          (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖v.fourierLp ξ‖ ^ 2) volume := by
        refine ((Lp.memLp v.weightedFourier).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [weightedFourier_ae hs₀.le v] with ξ hξ
        rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
          Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        congr 2; ring
      have heq : (∫⁻ ξ : E, F₁ ξ ^ (2 : ℝ)) = ENNReal.ofReal v.fracSeminormSq := by
        rw [fracSeminormSq_eq_integral hs₀.le v,
          ofReal_integral_eq_lintegral_ofReal hint_vf (.of_forall fun _ ↦ by positivity)]
        refine lintegral_congr fun ξ ↦ ?_
        dsimp only [F₁]
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow,
          ← Real.rpow_natCast ((2 * Real.pi * ‖ξ‖) ^ s) 2,
          ← Real.rpow_mul (by positivity), show s * (2 : ℕ) = 2 * s by push_cast; ring]
      rw [heq]
      exact ENNReal.ofReal_le_ofReal hv_le
    have hF₂_sq : (∫⁻ ξ : E, F₂ ξ ^ (2 : ℝ)) ≤
        ENNReal.ofReal ((herbstHardyConst n s)⁻¹ * Ik) := by
      refine (lintegral_congr_ae (hzero_ξ.mono fun ξ hξ ↦ ?_)).le.trans hschur
      dsimp only [F₂]
      have h2p : 0 < 2 * Real.pi * ‖ξ‖ :=
        mul_pos (mul_pos zero_lt_two Real.pi_pos) (norm_pos_iff.mpr hξ)
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow,
        ← Real.rpow_natCast ((2 * Real.pi * ‖ξ‖) ^ (-s)) 2, ← Real.rpow_mul h2p.le,
        show -s * (2 : ℕ) = -(2 * s) by push_cast; ring]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hF₁_meas hF₂_meas
    have hsq_enn : ENNReal.ofReal (Ik ^ 2) ≤
        ENNReal.ofReal (u.fracSeminormSq * ((herbstHardyConst n s)⁻¹ * Ik)) := by
      have h1 : (ENNReal.ofReal Ik) ^ (2 : ℕ) ≤
          ((∫⁻ ξ : E, F₁ ξ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫⁻ ξ : E, F₂ ξ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) :=
        pow_le_pow_left₀ zero_le (hlhs_cs.trans hholder) 2
      rw [← ENNReal.ofReal_pow hIk_nn, mul_pow] at h1
      have hrp : ∀ z : ℝ≥0∞, (z ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = z := fun z ↦ by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show (1 : ℝ) / 2 * (2 : ℕ) = 1 by push_cast; ring, ENNReal.rpow_one]
      rw [hrp, hrp] at h1
      exact h1.trans ((mul_le_mul' hF₁_sq hF₂_sq).trans_eq
        (ENNReal.ofReal_mul (fracSeminormSq_nonneg u)).symm)
    have hsq_real : Ik ^ 2 ≤ u.fracSeminormSq * ((herbstHardyConst n s)⁻¹ * Ik) :=
      (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (fracSeminormSq_nonneg u)
          (mul_nonneg (inv_nonneg.mpr hΛ_pos.le) hIk_nn))).mp hsq_enn
    have hIk_bound : herbstHardyConst n s * Ik ≤ u.fracSeminormSq := by
      rcases eq_or_lt_of_le hIk_nn with h0 | hIk_pos
      · rw [← h0, mul_zero]; exact fracSeminormSq_nonneg u
      · have hdiv : Ik ≤ u.fracSeminormSq * (herbstHardyConst n s)⁻¹ := by
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hdiv hΛ_pos.le
        rwa [← mul_assoc, mul_comm (herbstHardyConst n s) u.fracSeminormSq, mul_assoc,
          mul_inv_cancel₀ hΛ_pos.ne', mul_one] at hmul
    rw [← ofReal_integral_eq_lintegral_ofReal hgsq_int (.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul hΛ_pos.le]
    exact ENNReal.ofReal_le_ofReal hIk_bound
  -- Pass `k → ∞` via monotone convergence (`lintegral_iSup`)
  have hmono_A : Monotone A := fun i j hij x hx ↦ by
    have hij_r : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    exact ⟨(inv_anti₀ hi_pos hij_r).trans hx.1, hx.2.1.trans hij_r, hx.2.2.trans hij_r⟩
  have hmono_g : Monotone fun k : ℕ ↦ fun x : E ↦ ENNReal.ofReal ((g k x) ^ 2) := by
    intro i j hij x
    dsimp only [g]
    by_cases hxi : x ∈ A i
    · rw [indicator_of_mem hxi, indicator_of_mem (hmono_A hij hxi)]
    · rw [indicator_of_notMem hxi, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hmeas_gk : ∀ k : ℕ, Measurable fun x : E ↦ ENNReal.ofReal ((g k x) ^ 2) := fun k ↦
    ENNReal.measurable_ofReal.comp
      (((hv₀_meas.mul (measurable_norm.pow_const (-s))).indicator (hA_meas k)).pow_const 2)
  have hzero_x : ∀ᵐ x : E ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hae_lim : (fun x : E ↦ ENNReal.ofReal ((u x) ^ 2 / ‖x‖ ^ (2 * s))) =ᵐ[volume]
      fun x : E ↦ ⨆ k : ℕ, ENNReal.ofReal ((g k x) ^ 2) := by
    filter_upwards [hzero_x, hv₀_ae_u] with x hx0 hvu
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have htarget : (u x) ^ 2 / ‖x‖ ^ (2 * s) = (v₀ x * ‖x‖ ^ (-s)) ^ 2 := by
      have hvsq : v₀ x ^ 2 = (u x) ^ 2 := by rw [hvu, sq_abs]
      rw [mul_pow, hvsq, ← Real.rpow_natCast (‖x‖ ^ (-s)) 2, ← Real.rpow_mul hx_pos.le,
        show -s * (2 : ℕ) = -(2 * s) by push_cast; ring, Real.rpow_neg hx_pos.le, div_eq_mul_inv]
    rw [htarget]
    refine le_antisymm ?_ ?_
    · let k₀ : ℕ := max (max ⌈‖x‖⁻¹⌉₊ ⌈‖x‖⌉₊) ⌈v₀ x⌉₊
      have hmem : x ∈ A k₀ := by
        have h1 : ‖x‖⁻¹ ≤ (k₀ : ℝ) + 1 := by
          have : ⌈‖x‖⁻¹⌉₊ ≤ k₀ := (le_max_left _ _).trans (le_max_left _ _)
          have hr : (⌈‖x‖⁻¹⌉₊ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast this
          linarith [Nat.le_ceil ‖x‖⁻¹]
        have h2 : ‖x‖ ≤ (k₀ : ℝ) + 1 := by
          have : ⌈‖x‖⌉₊ ≤ k₀ := (le_max_right _ _).trans (le_max_left _ _)
          have hr : (⌈‖x‖⌉₊ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast this
          linarith [Nat.le_ceil ‖x‖]
        have h3 : v₀ x ≤ (k₀ : ℝ) + 1 := by
          have : ⌈v₀ x⌉₊ ≤ k₀ := le_max_right _ _
          have hr : (⌈v₀ x⌉₊ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast this
          linarith [Nat.le_ceil (v₀ x)]
        refine ⟨?_, h2, h3⟩
        have hinv := inv_anti₀ (inv_pos.mpr hx_pos) h1
        rwa [inv_inv] at hinv
      have hgk₀ : g k₀ x = v₀ x * ‖x‖ ^ (-s) := indicator_of_mem hmem _
      exact hgk₀ ▸ le_iSup (fun k : ℕ ↦ ENNReal.ofReal ((g k x) ^ 2)) k₀
    · refine iSup_le fun k ↦ ?_
      dsimp only [g]
      by_cases hxk : x ∈ A k
      · rw [indicator_of_mem hxk]
      · rw [indicator_of_notMem hxk, zero_pow two_ne_zero, ENNReal.ofReal_zero]
        exact zero_le
  rw [lintegral_congr_ae hae_lim, lintegral_iSup hmeas_gk hmono_g, ENNReal.mul_iSup]
  exact iSup_le hbound_k

end CoreProof

/-! ### 2. Bochner, cosine-Gagliardo, subset, and bilinear Hardy inequalities -/

section Consequences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Subcritical fractional Hardy integrability**: for `0 < s < 1`,
`2 * s < Module.finrank ℝ E`, and `u : RealFracSobolev E s`, `x ↦ (u x) ^ 2 / ‖x‖ ^ (2 * s)` is
Lebesgue integrable on `E`. -/
theorem integrable_sq_div_norm_rpow {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) (u : RealFracSobolev E s) :
    Integrable (fun x : E ↦ (u x) ^ 2 / ‖x‖ ^ (2 * s)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : E ↦ (u x) ^ 2 / ‖x‖ ^ (2 * s)) volume :=
    ((Lp.aestronglyMeasurable u.toLp).pow 2).div₀
      (measurable_norm.pow_const (2 * s)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _))]
  have hΛ_pos : 0 < herbstHardyConst (Module.finrank ℝ E) s := herbstHardyConst_pos hs₀ hNs
  set c : ℝ≥0∞ := ENNReal.ofReal (herbstHardyConst (Module.finrank ℝ E) s)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hΛ_pos).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : c⁻¹ * (c * ∫⁻ x : E, ENNReal.ofReal ((u x) ^ 2 / ‖x‖ ^ (2 * s))) ≤
      c⁻¹ * ENNReal.ofReal u.fracSeminormSq := by
    gcongr
    exact lintegral_sq_div_norm_rpow_le hs₀ hs₁ hNs u
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc0))
    ENNReal.ofReal_lt_top)

/-- **Herbst's sharp relativistic fractional Hardy inequality** on `RealFracSobolev E s`:
for `0 < s < 1` and `2 * s < Module.finrank ℝ E`,
`herbstHardyConst (Module.finrank ℝ E) s * ∫ x, (u x)² / ‖x‖^{2s} ≤ u.fracSeminormSq`. -/
theorem herbst_hardy_inequality {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) (u : RealFracSobolev E s) :
    herbstHardyConst (Module.finrank ℝ E) s *
      (∫ x : E, (u x) ^ 2 / ‖x‖ ^ (2 * s)) ≤ u.fracSeminormSq := by
  have hΛ_pos : 0 < herbstHardyConst (Module.finrank ℝ E) s := herbstHardyConst_pos hs₀ hNs
  have hint := integrable_sq_div_norm_rpow hs₀ hs₁ hNs u
  have hof : ENNReal.ofReal (herbstHardyConst (Module.finrank ℝ E) s *
      ∫ x : E, (u x) ^ 2 / ‖x‖ ^ (2 * s)) ≤ ENNReal.ofReal u.fracSeminormSq := by
    rw [ENNReal.ofReal_mul hΛ_pos.le,
      ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _))]
    exact lintegral_sq_div_norm_rpow_le hs₀ hs₁ hNs u
  exact (ENNReal.ofReal_le_ofReal_iff (fracSeminormSq_nonneg u)).mp hof

/-- **Cosine-normalized nonlocal Gagliardo form of Herbst's fractional Hardy inequality**:
for `0 < s < 1` and `2 * s < Module.finrank ℝ E`,
`herbstHardyConst (finrank ℝ E) s * ∫ x, (u x)² / ‖x‖^{2s}` is bounded above by
`(cosineGagliardoConst E s / 2) * ∫ p, (u p.1 - u p.2)² / ‖p.1 - p.2‖^{N + 2s}`. -/
theorem herbst_hardy_cosineGagliardo {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) (u : RealFracSobolev E s) :
    herbstHardyConst (Module.finrank ℝ E) s *
        (∫ x : E, (u x) ^ 2 / ‖x‖ ^ (2 * s)) ≤
      (cosineGagliardoConst E s / 2) *
        ∫ p : E × E, (u p.1 - u p.2) ^ 2 /
          ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂((volume : Measure E).prod volume) := by
  have : Nontrivial E :=
    Module.finrank_pos_iff.mp ((Nat.cast_pos (α := ℝ)).mp (by linarith))
  rw [← fracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ u]
  exact herbst_hardy_inequality hs₀ hs₁ hNs u

/-- **Subset form of Herbst's fractional Hardy inequality**: for `0 < s < 1`,
`2 * s < Module.finrank ℝ E`, any set `Ω : Set E`, and `u : RealFracSobolev E s`,
`herbstHardyConst (Module.finrank ℝ E) s * ∫ x in Ω, (u x)² / ‖x‖^{2s} ≤ u.fracSeminormSq`. -/
theorem herbst_hardy_setIntegral {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) (Ω : Set E) (u : RealFracSobolev E s) :
    herbstHardyConst (Module.finrank ℝ E) s *
      (∫ x in Ω, (u x) ^ 2 / ‖x‖ ^ (2 * s)) ≤ u.fracSeminormSq := by
  have hΛ_pos : 0 < herbstHardyConst (Module.finrank ℝ E) s := herbstHardyConst_pos hs₀ hNs
  have hint := integrable_sq_div_norm_rpow hs₀ hs₁ hNs u
  have hset : (∫ x in Ω, (u x) ^ 2 / ‖x‖ ^ (2 * s)) ≤ ∫ x : E, (u x) ^ 2 / ‖x‖ ^ (2 * s) :=
    setIntegral_le_integral hint
      (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _))
  exact (mul_le_mul_of_nonneg_left hset hΛ_pos.le).trans
    (herbst_hardy_inequality hs₀ hs₁ hNs u)

/-- **Bilinear fractional Hardy integrability**: for `0 < s < 1`,
`2 * s < Module.finrank ℝ E`, and `u w : RealFracSobolev E s`,
`x ↦ u x * w x / ‖x‖ ^ (2 * s)` is Lebesgue integrable on `E`. -/
theorem integrable_mul_div_norm_rpow {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) (u w : RealFracSobolev E s) :
    Integrable (fun x : E ↦ u x * w x / ‖x‖ ^ (2 * s)) volume := by
  have hu := integrable_sq_div_norm_rpow hs₀ hs₁ hNs u
  have hw := integrable_sq_div_norm_rpow hs₀ hs₁ hNs w
  have hmeas : AEStronglyMeasurable (fun x : E ↦ u x * w x / ‖x‖ ^ (2 * s)) volume :=
    ((Lp.aestronglyMeasurable u.toLp).mul (Lp.aestronglyMeasurable w.toLp)).div₀
      (measurable_norm.pow_const (2 * s)).aestronglyMeasurable
  refine ((hu.add hw).const_mul (1 / 2)).mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_mul,
    _root_.abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  have h2 : 2 * (|u x| * |w x|) ≤ (u x) ^ 2 + (w x) ^ 2 := by
    nlinarith [sq_nonneg (|u x| - |w x|), sq_abs (u x), sq_abs (w x)]
  have hdiv : |u x| * |w x| / ‖x‖ ^ (2 * s) ≤
      (1 / 2) * (((u x) ^ 2 + (w x) ^ 2) / ‖x‖ ^ (2 * s)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg x) _)
  simpa [add_div] using hdiv

private theorem integral_abs_mul_div_norm_rpow_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) (u w : RealFracSobolev E s) :
    (∫ x : E, |u x * w x / ‖x‖ ^ (2 * s)|) ≤
      (herbstHardyConst (Module.finrank ℝ E) s)⁻¹ *
        Real.sqrt u.fracSeminormSq * Real.sqrt w.fracSeminormSq := by
  set n : ℕ := Module.finrank ℝ E
  have hΛ_pos : 0 < herbstHardyConst n s := herbstHardyConst_pos hs₀ hNs
  have hint_abs : Integrable (fun x : E ↦ |u x * w x / ‖x‖ ^ (2 * s)|) volume :=
    (integrable_mul_div_norm_rpow hs₀ hs₁ hNs u w).norm
  let f₁ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|u x| / ‖x‖ ^ s)
  let f₂ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|w x| / ‖x‖ ^ s)
  have hf₁_meas : AEMeasurable f₁ volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Lp.aestronglyMeasurable u.toLp).norm.aemeasurable.div
        (measurable_norm.pow_const s).aemeasurable)
  have hf₂_meas : AEMeasurable f₂ volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Lp.aestronglyMeasurable w.toLp).norm.aemeasurable.div
        (measurable_norm.pow_const s).aemeasurable)
  have hpt : ∀ x : E,
      ENNReal.ofReal |u x * w x / ‖x‖ ^ (2 * s)| = f₁ x * f₂ x := fun x ↦ by
    dsimp only [f₁, f₂]
    rw [← ENNReal.ofReal_mul
      (div_nonneg (_root_.abs_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _))]
    congr 1
    rw [abs_div, abs_mul, _root_.abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
      div_mul_div_comm, ← sq (‖x‖ ^ s), ← Real.rpow_natCast (‖x‖ ^ s) 2,
      ← Real.rpow_mul (norm_nonneg x), show s * (2 : ℕ) = 2 * s by push_cast; ring]
  have hf_sq : ∀ z : RealFracSobolev E s,
      (∫⁻ x : E, ENNReal.ofReal (|z x| / ‖x‖ ^ s) ^ (2 : ℝ)) ≤
        ENNReal.ofReal ((herbstHardyConst n s)⁻¹ * z.fracSeminormSq) := fun z ↦ by
    have heq : ∀ x : E, ENNReal.ofReal (|z x| / ‖x‖ ^ s) ^ (2 : ℝ) =
        ENNReal.ofReal ((z x) ^ 2 / ‖x‖ ^ (2 * s)) := fun x ↦ by
      rw [ENNReal.rpow_two,
        ← ENNReal.ofReal_pow
          (div_nonneg (_root_.abs_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _)),
        div_pow, sq_abs, ← Real.rpow_natCast (‖x‖ ^ s) 2, ← Real.rpow_mul (norm_nonneg x),
        show s * (2 : ℕ) = 2 * s by push_cast; ring]
    simp_rw [heq]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_div_norm_rpow hs₀ hs₁ hNs z)
      (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hh := herbst_hardy_inequality hs₀ hs₁ hNs z
    have hmul := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hΛ_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hΛ_pos.ne', one_mul] at hmul
  have hlhs : ENNReal.ofReal (∫ x : E, |u x * w x / ‖x‖ ^ (2 * s)|) ≤
      (∫⁻ x : E, f₁ x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫⁻ x : E, f₂ x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_abs (.of_forall fun _ ↦ _root_.abs_nonneg _)]
    simp_rw [hpt]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hf₁_meas hf₂_meas
  have hsq_enn : ENNReal.ofReal ((∫ x : E, |u x * w x / ‖x‖ ^ (2 * s)|) ^ 2) ≤
      ENNReal.ofReal (((herbstHardyConst n s)⁻¹ *
        Real.sqrt u.fracSeminormSq * Real.sqrt w.fracSeminormSq) ^ 2) := by
    have h1 := pow_le_pow_left₀ zero_le hlhs 2
    rw [← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ _root_.abs_nonneg _), mul_pow] at h1
    have hrp : ∀ z : ℝ≥0∞, (z ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = z := fun z ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 : ℝ) / 2 * (2 : ℕ) = 1 by push_cast; ring, ENNReal.rpow_one]
    rw [hrp, hrp] at h1
    refine h1.trans ((mul_le_mul' (hf_sq u) (hf_sq w)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hΛ_pos.le) (fracSeminormSq_nonneg u))]
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt (fracSeminormSq_nonneg u),
      Real.sq_sqrt (fracSeminormSq_nonneg w)]
    ring
  have hrhs_nn : 0 ≤ (herbstHardyConst n s)⁻¹ *
      Real.sqrt u.fracSeminormSq * Real.sqrt w.fracSeminormSq :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hΛ_pos.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  exact le_of_sq_le_sq
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hsq_enn) hrhs_nn

/-- **Sharp Cauchy--Schwarz bound for the bilinear fractional Hardy pairing**:
for `0 < s < 1`, `2 * s < Module.finrank ℝ E`, and `u w : RealFracSobolev E s`,
`|∫ x, u x * w x / ‖x‖^{2s}| ≤`
`(herbstHardyConst (finrank ℝ E) s)⁻¹ * √u.fracSeminormSq * √w.fracSeminormSq`. -/
theorem abs_integral_mul_div_norm_rpow_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) (u w : RealFracSobolev E s) :
    |∫ x : E, u x * w x / ‖x‖ ^ (2 * s)| ≤
      (herbstHardyConst (Module.finrank ℝ E) s)⁻¹ *
        Real.sqrt u.fracSeminormSq * Real.sqrt w.fracSeminormSq :=
  (abs_integral_le_integral_abs).trans (integral_abs_mul_div_norm_rpow_le hs₀ hs₁ hNs u w)

/-- **Subset Cauchy--Schwarz bound for the bilinear fractional Hardy pairing**:
for `0 < s < 1`, `2 * s < Module.finrank ℝ E`, any `Ω : Set E`, and `u w : RealFracSobolev E s`,
`|∫ x in Ω, u x * w x / ‖x‖^{2s}| ≤`
`(herbstHardyConst (finrank ℝ E) s)⁻¹ * √u.fracSeminormSq * √w.fracSeminormSq`. -/
theorem abs_setIntegral_mul_div_norm_rpow_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) (Ω : Set E) (u w : RealFracSobolev E s) :
    |∫ x in Ω, u x * w x / ‖x‖ ^ (2 * s)| ≤
      (herbstHardyConst (Module.finrank ℝ E) s)⁻¹ *
        Real.sqrt u.fracSeminormSq * Real.sqrt w.fracSeminormSq := by
  have hint_abs : Integrable (fun x : E ↦ |u x * w x / ‖x‖ ^ (2 * s)|) volume :=
    (integrable_mul_div_norm_rpow hs₀ hs₁ hNs u w).norm
  exact (abs_integral_le_integral_abs).trans
    ((setIntegral_le_integral hint_abs (.of_forall fun _ ↦ _root_.abs_nonneg _)).trans
      (integral_abs_mul_div_norm_rpow_le hs₀ hs₁ hNs u w))

end Consequences

/-! ### 3. Domain-authentic positivity witness and critical/supercritical sharpness -/

section Witnesses

/-- **Active relativistic fractional Hardy witness in `ℝ³` at `s = 1 / 2`**:
there exists a nonzero `u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (1 / 2)` with
`0 < ∫ x, (u x) ^ 2 / ‖x‖ ^ (2 * (1 / 2 : ℝ))` and `0 < u.fracSeminormSq`. -/
theorem exists_pos_herbst_hardy_euclidean_three :
    ∃ u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (1 / 2),
      u ≠ 0 ∧
        0 < ∫ x : EuclideanSpace ℝ (Fin 3), (u x) ^ 2 / ‖x‖ ^ (2 * (1 / 2 : ℝ)) ∧
        0 < u.fracSeminormSq := by
  let E₃ := EuclideanSpace ℝ (Fin 3)
  let b : ContDiffBump (0 : E₃) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  let u : RealFracSobolev E₃ (1 / 2) := ofCompactSupport b.contDiff b.hasCompactSupport
  have hae : (u : E₃ → ℝ) =ᵐ[volume] b := ofCompactSupport_toLp_ae b.contDiff b.hasCompactSupport
  have hs₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hs₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hNs : 2 * (1 / 2 : ℝ) < (Module.finrank ℝ E₃ : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hint := integrable_sq_div_norm_rpow hs₀ hs₁ hNs u
  let S : Set E₃ := ball (0 : E₃) 1 \ {0}
  have hS_meas : MeasurableSet S := isOpen_ball.measurableSet.diff (measurableSet_singleton 0)
  have hS_vol : volume S = volume (ball (0 : E₃) 1) := measure_sdiff_null (measure_singleton 0)
  have hS_pos : (0 : ℝ) < volume.real S := by
    rw [Measure.real, hS_vol]
    exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E₃) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hint_pos : 0 < ∫ x : E₃, (u x) ^ 2 / ‖x‖ ^ (2 * (1 / 2 : ℝ)) := by
    have hlow : volume.real S ≤ ∫ x in S, (u x) ^ 2 / ‖x‖ ^ (2 * (1 / 2 : ℝ)) := by
      have hconst : volume.real S = ∫ _ in S, (1 : ℝ) := by simp
      rw [hconst]
      have hS_fin : volume S ≠ ⊤ := hS_vol ▸ measure_ball_lt_top.ne
      refine integral_mono_ae (integrableOn_const hS_fin) hint.integrableOn ?_
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hS_meas] with x hux ⟨hx_ball, hx0⟩
      rw [hux, b.one_of_mem_closedBall (ball_subset_closedBall hx_ball), one_pow,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, Real.rpow_one]
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_lt : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx_ball
      exact one_le_div hx_pos |>.mpr hx_lt.le
    exact hS_pos.trans_le (hlow.trans (setIntegral_le_integral hint
      (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _))))
  have hu_ne : u ≠ 0 := by
    intro h0
    have hz : ∫ x : E₃, (u x) ^ 2 / ‖x‖ ^ (2 * (1 / 2 : ℝ)) = 0 := by
      rw [h0]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E₃)] with x hx
      rw [coe_apply, toLp_zero, hx, Pi.zero_apply, zero_pow two_ne_zero, zero_div]
    linarith
  have hsemi_pos : 0 < u.fracSeminormSq :=
    (mul_pos (herbstHardyConst_pos hs₀ hNs) hint_pos).trans_le
      (herbst_hardy_inequality hs₀ hs₁ hNs u)
  exact ⟨u, hu_ne, hint_pos, hsemi_pos⟩

/-- **Critical and supercritical failure of the fractional Hardy inequality (`dim E ≤ 2s`)**:
whenever `1 ≤ Module.finrank ℝ E` and `Module.finrank ℝ E ≤ 2 * s`, there exists a nonzero smooth
compactly supported element `u : RealFracSobolev E s` such that
`x ↦ (u x) ^ 2 / ‖x‖ ^ (2 * s)` is *not* Lebesgue integrable on `E`. -/
theorem exists_not_integrable_sq_div_norm_rpow_of_finrank_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) {s : ℝ}
    (hNs : (Module.finrank ℝ E : ℝ) ≤ 2 * s) :
    ∃ u : RealFracSobolev E s,
      u ≠ 0 ∧ ¬ Integrable (fun x : E ↦ (u x) ^ 2 / ‖x‖ ^ (2 * s)) volume := by
  have : Nontrivial E := Module.finrank_pos_iff.mp hd
  let b : ContDiffBump (0 : E) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let u : RealFracSobolev E s := ofCompactSupport b.contDiff b.hasCompactSupport
  have hae : (u : E → ℝ) =ᵐ[volume] b := ofCompactSupport_toLp_ae b.contDiff b.hasCompactSupport
  have hu_ne : u ≠ 0 := by
    intro h0
    have hb_pos : 0 < ∫ x : E, (b x) ^ 2 := by
      have hint_b : Integrable (fun x : E ↦ (b x) ^ 2) volume :=
        (b.continuous.pow 2).integrable_of_hasCompactSupport
          (b.hasCompactSupport.comp_left (zero_pow two_ne_zero))
      have hball_pos : (0 : ℝ) < volume.real (ball (0 : E) (1 / 2)) :=
        ENNReal.toReal_pos (measure_ball_pos volume (0 : E) (by norm_num)).ne'
          measure_ball_lt_top.ne
      refine hball_pos.trans_le ?_
      calc volume.real (ball (0 : E) (1 / 2)) = ∫ _ in ball (0 : E) (1 / 2), (1 : ℝ) := by simp
        _ ≤ ∫ x in ball (0 : E) (1 / 2), (b x) ^ 2 := by
            refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              hint_b.integrableOn isOpen_ball.measurableSet fun x hx ↦ ?_
            rw [b.one_of_mem_closedBall (ball_subset_closedBall hx)]; norm_num
        _ ≤ ∫ x : E, (b x) ^ 2 := setIntegral_le_integral hint_b (.of_forall fun _ ↦ sq_nonneg _)
    have hub_eq : ∫ x : E, (u x) ^ 2 = ∫ x : E, (b x) ^ 2 :=
      integral_congr_ae (hae.mono fun x hx ↦ congrArg (· ^ 2) hx)
    have hu0 : ∫ x : E, (u x) ^ 2 = 0 := by
      rw [h0]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx
      rw [coe_apply, toLp_zero, hx, Pi.zero_apply, zero_pow two_ne_zero]
    linarith
  refine ⟨u, hu_ne, fun hint ↦ ?_⟩
  have hint_ball : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-(2 * s))) (ball (0 : E) (1 / 2)) volume := by
    refine hint.integrableOn.congr ?_
    filter_upwards [ae_restrict_of_ae hae,
      ae_restrict_mem isOpen_ball.measurableSet] with x hux hx_ball
    rw [hux, b.one_of_mem_closedBall (ball_subset_closedBall hx_ball), one_pow,
      one_div, Real.rpow_neg (norm_nonneg x)]
  have hlt := (TauCeti.integrableOn_norm_rpow_ball_iff (mu := (volume : Measure E))
    (s := -(2 * s)) (by norm_num : (0 : ℝ) < 1 / 2)).mp hint_ball
  linarith

end Witnesses

end TauCeti.RealFracSobolev
