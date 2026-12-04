module

public import PaperLib.MeasureTheory.OptimalTransport.LaguerreCellCalculus.FacetContinuity
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IntermediateValue

/-!
# First-Order Calculus and Jacobian Structure of Laguerre Power Cells

Differentiability, explicit boundary-integral Fréchet derivative formulas, $C^1$-regularity on
the positive-mass configuration space $\Omega_N$, and exact kernel/range characterization of the
intercept Jacobian $G(q)_i = D_c M_i(c, y)[q]$ for semi-discrete Laguerre cells.

## Main declarations

- `MeasureTheory.hasFDerivAt_cellMass`, `MeasureTheory.hasFDerivAt_cellMoment`: exact Fréchet
  derivative formulas for $M_i$ and $B_i$ at every $(c, y) \in \Omega_N$.
- `MeasureTheory.fderiv_cellMass_apply`, `MeasureTheory.fderiv_cellMoment_apply`: explicit
  directional derivative identities matching `fderiv ℝ`.
- `MeasureTheory.contDiffOn_cellMass`, `MeasureTheory.contDiffOn_cellMoment`,
  `MeasureTheory.contDiffOn_cellBarycenter`: $C^1$-regularity of cell masses, moments, and
  barycenters on $\Omega_N$.
- `MeasureTheory.zeroSumSubspace`: the codimension-one hyperplane $\{z \in \mathbb{R}^N \mid
  \sum_i z_i = 0\}$.
- `MeasureTheory.cellMassInterceptJacobian`: the linear map $G(q)_i = DM_i(c, y)[q, 0]$.
- `MeasureTheory.cellMassInterceptJacobian_symmetric`,
  `MeasureTheory.sum_cellMassInterceptJacobian_eq_zero`,
  `MeasureTheory.ker_cellMassInterceptJacobian`,
  `MeasureTheory.range_cellMassInterceptJacobian`: symmetry, zero column-sum, exact kernel
  $\mathrm{span}\{(1, \ldots, 1)\}$, and exact range $\{z \mid \sum_i z_i = 0\}$ on $\Omega_N$.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Upgrading Continuous Directional Derivatives to Fréchet Derivatives -/

/-- If `F : X → Y` has continuous candidate derivative `L : X → (X →L[ℝ] Y)` on an open set `U`
and directional derivative `L x h` at `0` along every direction `h` at every `x ∈ U`, then
`HasFDerivAt F (L x) x` for all `x ∈ U`. -/
private lemma hasFDerivAt_of_continuousOn_directional_deriv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU : IsOpen U) {F : X → Y} {L : X → (X →L[ℝ] Y)}
    (hL_cont : ContinuousOn L U)
    (hdir : ∀ x ∈ U, ∀ h : X, HasDerivAt (fun t : ℝ ↦ F (x + t • h)) (L x h) 0)
    {x₀ : X} (hx₀ : x₀ ∈ U) :
    HasFDerivAt F (L x₀) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hL_at : ContinuousAt L x₀ := hL_cont.continuousAt (hU.mem_nhds hx₀)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨δ₂, hδ₂_pos, hδ₂_cont⟩ := Metric.continuousAt_iff.mp hL_at ε hε
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  filter_upwards [Metric.ball_mem_nhds (0 : X) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hseg_U : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • h ∈ U := fun t ht ↦ by
    apply hδ₁_ball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)
      _ = ‖h‖ := one_mul _
      _ < δ₁ := lt_of_lt_of_le hh (min_le_left _ _)
  let g : ℝ → Y := fun t ↦ F (x₀ + t • h) - t • L x₀ h
  let g' : ℝ → Y := fun t ↦ (L (x₀ + t • h) - L x₀) h
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := fun t ht ↦ by
    have hF_t : HasDerivAt (fun s : ℝ ↦ F (x₀ + s • h)) (L (x₀ + t • h) h) t := by
      have h0 := hdir (x₀ + t • h) (hseg_U t ht) h
      have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
      have h0' : HasDerivAt (fun s : ℝ ↦ F (x₀ + t • h + s • h))
          (L (x₀ + t • h) h) (t - t) := by
        simpa [sub_self] using h0
      have hcomp := HasDerivAt.scomp (h := fun s : ℝ ↦ s - t) t h0' hsub
      simp only [one_smul] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      simp only [Function.comp_apply, sub_smul, add_sub_cancel, add_assoc]
    have hlin : HasDerivAt (fun s : ℝ ↦ s • L x₀ h) (L x₀ h) t := by
      simpa using (hasDerivAt_id t).smul_const (L x₀ h)
    exact (hF_t.sub hlin).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ ≤ ε * ‖h‖ := fun t ht ↦ by
    have hdist : dist (x₀ + t • h) x₀ < δ₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg h)
        _ = ‖h‖ := one_mul _
        _ < δ₂ := lt_of_lt_of_le hh (min_le_right _ _)
    have hLop : ‖L (x₀ + t • h) - L x₀‖ ≤ ε := by
      rw [← dist_eq_norm]; exact (hδ₂_cont hdist).le
    calc
      ‖(L (x₀ + t • h) - L x₀) h‖ ≤ ‖L (x₀ + t • h) - L x₀‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ h
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hLop (norm_nonneg h)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hbound
  have hg1 : g 1 - g 0 = F (x₀ + h) - F x₀ - L x₀ h := by
    dsimp [g]; simp [sub_eq_add_neg]; abel
  rwa [hg1] at hmvt

/-! ### Directional Derivative Formula for General Weighted Cell Integrals -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

omit [Nontrivial E] in
/-- Helper for directional differentiability of `p ↦ ∫ x in affinePowerCell p.1 p.2 i, f x • ψ x`
at `(c, y) ∈ posMassConfigs f N` along any direction `(q, v)`. -/
private lemma hasDerivAt_cellIntegral_general {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {f : E → ℝ}
    (hf : IsSubgaussianPositiveDensity f) {N : ℕ}
    {c : Fin N → ℝ} {y : Fin N → E} (hcy : (c, y) ∈ posMassConfigs f N)
    (i : Fin N) (q : Fin N → ℝ) (v : Fin N → E)
    {ψ : E → G} (hψ_cont : Continuous ψ) {k : ℕ} {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ_bd : ∀ x : E, ‖ψ x‖ ≤ Cψ * (1 + ‖x‖) ^ k) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ x in affinePowerCell (c + ε • q) (y + ε • v) i, f x • ψ x ∂volume)
      (∑ j ∈ Finset.univ.erase i,
        ∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
          ((((q i - q j) + ⟪x, v i - v j⟫) / ‖y i - y j‖) * f x) • ψ x
            ∂μHE[Module.finrank ℝ E - 1])
      0 := by
  have hy_inj : Function.Injective y := mem_distinctSites_iff.mp (mem_posMassConfigs_iff.mp hcy).1
  obtain ⟨C, α, hC, hα, hbound⟩ := (isSubgaussianPositiveDensity_iff.mp hf).2.2.2
  have hfψ_int : Integrable (fun x : E ↦ f x • ψ x) volume := by
    have hdom : Integrable (fun x : E ↦ Cψ * (2 ^ k : ℝ) * (f x + ‖x‖ ^ k * f x)) volume :=
      (hf.integrable.add (hf.integrable_norm_pow_mul k)).const_mul (Cψ * (2 ^ k : ℝ))
    refine Integrable.mono' hdom (hf.continuous.smul hψ_cont).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hf.nonneg x)]
    have hpow : (1 + ‖x‖) ^ k ≤ (2 ^ k : ℝ) * (1 + ‖x‖ ^ k) := by
      have hle : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
        rcases le_total 1 ‖x‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      have h1 := pow_le_pow_left₀ (by positivity) hle k
      have h2 : (max 1 ‖x‖) ^ k ≤ 1 + ‖x‖ ^ k := by
        rcases le_total 1 ‖x‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg x) k]
      calc (1 + ‖x‖) ^ k ≤ (2 * max 1 ‖x‖) ^ k := h1
        _ = 2 ^ k * (max 1 ‖x‖) ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (1 + ‖x‖ ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc
      f x * ‖ψ x‖ ≤ f x * (Cψ * (1 + ‖x‖) ^ k) :=
        mul_le_mul_of_nonneg_left (hψ_bd x) (hf.nonneg x)
      _ ≤ f x * (Cψ * ((2 ^ k : ℝ) * (1 + ‖x‖ ^ k))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hCψ) (hf.nonneg x)
      _ = Cψ * (2 ^ k : ℝ) * (f x + ‖x‖ ^ k * f x) := by ring
  let H_ind (ε : ℝ) (j : Fin N) (x : E) : ℝ :=
    if ⟪x, (y + ε • v) j⟫ + (c + ε • q) j ≤ ⟪x, (y + ε • v) i⟫ + (c + ε • q) i then 1 else 0
  have hprod_eq : ∀ (ε : ℝ) (x : E),
      (∏ j : Fin N, H_ind ε j x) • (f x • ψ x) =
        (affinePowerCell (c + ε • q) (y + ε • v) i).indicator (fun x ↦ f x • ψ x) x := by
    intro ε x
    by_cases hx : x ∈ affinePowerCell (c + ε • q) (y + ε • v) i
    · have h1 : ∀ j : Fin N, H_ind ε j x = 1 := fun j ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_affinePowerCell_iff.mp hx j) h
      rw [Finset.prod_eq_one (fun j _ ↦ h1 j), one_smul, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simp only [mem_affinePowerCell_iff, not_forall, not_le] at hx
      obtain ⟨j₀, hj₀⟩ := hx
      have h0 : H_ind ε j₀ x = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hj₀)
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0, zero_smul]
  have hH_meas : ∀ (ε : ℝ) (j : Fin N), Measurable (H_ind ε j) := fun ε j ↦ by
    have hclosed : IsClosed {x : E |
        ⟪x, (y + ε • v) j⟫ + (c + ε • q) j ≤ ⟪x, (y + ε • v) i⟫ + (c + ε • q) i} :=
      isClosed_le ((continuous_id.inner continuous_const).add continuous_const)
        ((continuous_id.inner continuous_const).add continuous_const)
    exact (measurable_const.ite hclosed.measurableSet measurable_const)
  -- Per-facet summand function `R ε j x` from `prod_sub_prod_fin`:
  let R (ε : ℝ) (j : Fin N) (x : E) : ℝ :=
    (∏ l ∈ Finset.univ.filter (· < j), H_ind ε l x) *
      (∏ l ∈ Finset.univ.filter (j < ·), H_ind 0 l x)
  have hR_bound : ∀ (ε : ℝ) (j : Fin N) (x : E), 0 ≤ R ε j x ∧ R ε j x ≤ 1 := by
    intro ε j x
    have hH01 : ∀ (ε' : ℝ) (l : Fin N), 0 ≤ H_ind ε' l x ∧ H_ind ε' l x ≤ 1 := fun ε' l ↦ by
      dsimp [H_ind]; split_ifs <;> norm_num
    have h1_nn : 0 ≤ ∏ l ∈ Finset.univ.filter (· < j), H_ind ε l x :=
      Finset.prod_nonneg fun l _ ↦ (hH01 ε l).1
    have h1_le : ∏ l ∈ Finset.univ.filter (· < j), H_ind ε l x ≤ 1 :=
      Finset.prod_le_one₀ (fun l _ ↦ (hH01 ε l).1) (fun l _ ↦ (hH01 ε l).2)
    have h2_nn : 0 ≤ ∏ l ∈ Finset.univ.filter (j < ·), H_ind 0 l x :=
      Finset.prod_nonneg fun l _ ↦ (hH01 0 l).1
    have h2_le : ∏ l ∈ Finset.univ.filter (j < ·), H_ind 0 l x ≤ 1 :=
      Finset.prod_le_one₀ (fun l _ ↦ (hH01 0 l).1) (fun l _ ↦ (hH01 0 l).2)
    exact ⟨mul_nonneg h1_nn h2_nn, by nlinarith⟩
  have hR_meas : ∀ (ε : ℝ) (j : Fin N), Measurable (R ε j) := fun ε j ↦
    (Finset.measurable_prod _ fun l _ ↦ hH_meas ε l).mul
      (Finset.measurable_prod _ fun l _ ↦ hH_meas 0 l)
  -- Rewrite the difference quotient via `prod_sub_prod_fin`:
  have hdiff_eq : ∀ ε : ℝ,
      (∫ x in affinePowerCell (c + ε • q) (y + ε • v) i, f x • ψ x ∂volume) -
        (∫ x in affinePowerCell c y i, f x • ψ x ∂volume) =
        ∑ j ∈ Finset.univ.erase i,
          ∫ x : E, ((H_ind ε j x - H_ind 0 j x) * R ε j x) • (f x • ψ x) ∂volume := by
    intro ε
    have h1 := integral_indicator (isClosed_affinePowerCell (c + ε • q) (y + ε • v) i).measurableSet
      (f := fun x ↦ f x • ψ x) (μ := volume)
    have h0 := integral_indicator (isClosed_affinePowerCell c y i).measurableSet
      (f := fun x ↦ f x • ψ x) (μ := volume)
    rw [← h1, ← h0]
    have hint_ε : Integrable
        ((affinePowerCell (c + ε • q) (y + ε • v) i).indicator (fun x ↦ f x • ψ x)) volume :=
      hfψ_int.indicator (isClosed_affinePowerCell _ _ i).measurableSet
    have hint_0 : Integrable
        ((affinePowerCell c y i).indicator (fun x ↦ f x • ψ x)) volume :=
      hfψ_int.indicator (isClosed_affinePowerCell _ _ i).measurableSet
    rw [← integral_sub hint_ε hint_0]
    have hterm_int : ∀ j : Fin N,
        Integrable (fun x : E ↦ ((H_ind ε j x - H_ind 0 j x) * R ε j x) • (f x • ψ x)) volume :=
      fun j ↦ by
        refine Integrable.mono' (hfψ_int.norm.const_mul 2)
          ((((hH_meas ε j).sub (hH_meas 0 j)).mul (hR_meas ε j)).aestronglyMeasurable.smul
            (hf.continuous.smul hψ_cont).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hHdiff : |H_ind ε j x - H_ind 0 j x| ≤ 2 := by
          have h1 : |H_ind ε j x| ≤ 1 := by dsimp [H_ind]; split_ifs <;> norm_num
          have h2 : |H_ind 0 j x| ≤ 1 := by dsimp [H_ind]; split_ifs <;> norm_num
          linarith [abs_sub (H_ind ε j x) (H_ind 0 j x)]
        have hRabs : |R ε j x| ≤ 1 := by
          rw [abs_of_nonneg (hR_bound ε j x).1]; exact (hR_bound ε j x).2
        have hmul : |H_ind ε j x - H_ind 0 j x| * |R ε j x| ≤ 2 := by
          nlinarith [abs_nonneg (R ε j x)]
        exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    rw [← integral_finsetSum _ fun j _ ↦ hterm_int j]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have h0' : (affinePowerCell c y i).indicator (fun x ↦ f x • ψ x) x =
        (∏ j : Fin N, H_ind 0 j x) • (f x • ψ x) := by
      simpa using (hprod_eq 0 x).symm
    rw [← hprod_eq ε x, h0', ← sub_smul, prod_sub_prod_fin, Finset.sum_smul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : H_ind ε i x - H_ind 0 i x = 0 := by simp [H_ind]
    simp [hdiag, R, mul_assoc]
  -- Now use `hasDerivAt_iff_tendsto_slope_zero`:
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_smul, add_zero]
  have hslope_eq : (fun ε : ℝ ↦
      ε⁻¹ • ((∫ x in affinePowerCell (c + ε • q) (y + ε • v) i, f x • ψ x ∂volume) -
        (∫ x in affinePowerCell c y i, f x • ψ x ∂volume))) =
      fun ε : ℝ ↦ ∑ j ∈ Finset.univ.erase i,
        ε⁻¹ • ∫ x : E, ((H_ind ε j x - H_ind 0 j x) * R ε j x) • (f x • ψ x) ∂volume := by
    funext ε
    rw [hdiff_eq ε, Finset.smul_sum]
  rw [hslope_eq]
  have htendsto_sum : ∀ (s : Finset (Fin N)) {F : Fin N → ℝ → G} {L : Fin N → G},
      (∀ a ∈ s, Tendsto (F a) (𝓝[≠] 0) (𝓝 (L a))) →
      Tendsto (fun t ↦ ∑ a ∈ s, F a t) (𝓝[≠] 0) (𝓝 (∑ a ∈ s, L a)) := by
    intro s F L hFL
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hFL a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hFL b (Finset.mem_insert_of_mem hb))
  refine htendsto_sum (Finset.univ.erase i) fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hne : y i - y j ≠ 0 := sub_ne_zero.mpr (hy_inj.ne hij)
  have hnorm_pos : 0 < ‖y i - y j‖ := norm_pos_iff.mpr hne
  let u : E := ‖y i - y j‖⁻¹ • (y i - y j)
  have hu : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  let t₀ : ℝ := -(c i - c j) / ‖y i - y j‖
  let denom (ε : ℝ) : ℝ := ‖y i - y j‖ + ε * ⟪u, v i - v j⟫
  let t_eps (ε : ℝ) (z : (ℝ ∙ u)ᗮ) : ℝ :=
    -((c i - c j) + ε * (q i - q j) + ε * ⟪(z : E), v i - v j⟫) / denom ε
  have hdenom0 : denom 0 = ‖y i - y j‖ := by simp [denom]
  -- Choose `δ > 0` so `|ε| < δ` implies `denom ε > ‖y i - y j‖ / 2` and `|ε| ≤ 1`:
  let δ : ℝ := min 1 (‖y i - y j‖ / (2 * (|⟪u, v i - v j⟫| + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hdenom_lb : ∀ ε : ℝ, |ε| < δ → ‖y i - y j‖ / 2 < denom ε := fun ε hε ↦ by
    have h1 : |ε| < ‖y i - y j‖ / (2 * (|⟪u, v i - v j⟫| + 1)) :=
      lt_of_lt_of_le hε (min_le_right _ _)
    have h2 : |ε * ⟪u, v i - v j⟫| < ‖y i - y j‖ / 2 := by
      rw [abs_mul]
      have h3 : |ε| * (|⟪u, v i - v j⟫| + 1) < ‖y i - y j‖ / 2 := by
        have hpos' : (0 : ℝ) < |⟪u, v i - v j⟫| + 1 := by positivity
        have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (|⟪u, v i - v j⟫| + 1) by positivity)).mp h1
        linarith
      nlinarith [abs_nonneg ε]
    have := neg_abs_le (ε * ⟪u, v i - v j⟫)
    dsimp [denom]; linarith
  -- Convert the target facet integral to `(ℝ ∙ u)ᗮ`:
  rw [setIntegral_facet_eq_integral_orth c (hy_inj.ne hij)]
  -- For `ε ≠ 0` with `|ε| < δ`, compute the inner `t`-integral via `integral_Ici_sub_Ici'` and
  -- `smul_integral_comp_mul_add`:
  let G_inner (ε : ℝ) (z : (ℝ ∙ u)ᗮ) : G :=
    let Δ : ℝ := (t₀ - t_eps ε z) / ε
    Δ • ∫ s in (0 : ℝ)..1,
      let t : ℝ := t_eps ε z + s * (t₀ - t_eps ε z)
      let x : E := t • u + (z : E)
      R ε j x • (f x • ψ x)
  have hslice_eq : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
      ε⁻¹ • (∫ x : E, ((H_ind ε j x - H_ind 0 j x) * R ε j x) • (f x • ψ x) ∂volume) =
        ∫ z : (ℝ ∙ u)ᗮ, G_inner ε z ∂volume := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos),
      self_mem_nhdsWithin] with ε hε_ball hε_ne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε_ball
    have hdp : 0 < denom ε := lt_trans (half_pos hnorm_pos) (hdenom_lb ε hε_ball)
    have hint_all : Integrable
        (fun x : E ↦ ((H_ind ε j x - H_ind 0 j x) * R ε j x) • (f x • ψ x)) volume := by
      refine Integrable.mono' (hfψ_int.norm.const_mul 2)
        ((((hH_meas ε j).sub (hH_meas 0 j)).mul (hR_meas ε j)).aestronglyMeasurable.smul
          (hf.continuous.smul hψ_cont).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hHdiff : |H_ind ε j x - H_ind 0 j x| ≤ 2 := by
        have h1 : |H_ind ε j x| ≤ 1 := by dsimp [H_ind]; split_ifs <;> norm_num
        have h2 : |H_ind 0 j x| ≤ 1 := by dsimp [H_ind]; split_ifs <;> norm_num
        linarith [abs_sub (H_ind ε j x) (H_ind 0 j x)]
      have hRabs : |R ε j x| ≤ 1 := by
        rw [abs_of_nonneg (hR_bound ε j x).1]; exact (hR_bound ε j x).2
      have hmul : |H_ind ε j x - H_ind 0 j x| * |R ε j x| ≤ 2 := by
        nlinarith [abs_nonneg (R ε j x)]
      exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    rw [integral_eq_integral_orthogonal_integral_real hu hint_all, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hz_orth : ⟪(z : E), y i - y j⟫ = 0 := by
      have h1 : ⟪(z : E), u⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2
      have h2 : y i - y j = ‖y i - y j‖ • u := by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      rw [h2, real_inner_smul_right, h1, mul_zero]
    have hHε_iff : ∀ t : ℝ,
        (⟪t • u + (z : E), (y + ε • v) j⟫ + (c + ε • q) j ≤
          ⟪t • u + (z : E), (y + ε • v) i⟫ + (c + ε • q) i) ↔ t_eps ε z ≤ t := fun t ↦ by
      have hexp : (⟪t • u + (z : E), (y + ε • v) i⟫ + (c + ε • q) i) -
          (⟪t • u + (z : E), (y + ε • v) j⟫ + (c + ε • q) j) =
          t * denom ε + ((c i - c j) + ε * (q i - q j) + ε * ⟪(z : E), v i - v j⟫) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsub_y : (y i + ε • v i) - (y j + ε • v j) = (y i - y j) + ε • (v i - v j) := by
          rw [smul_sub]; abel
        have h1 : ⟪t • u + (z : E), y i + ε • v i⟫ - ⟪t • u + (z : E), y j + ε • v j⟫ =
            ⟪t • u + (z : E), (y i - y j) + ε • (v i - v j)⟫ := by
          rw [← inner_sub_right, hsub_y]
        have hu_y : ⟪u, y i - y j⟫ = ‖y i - y j‖ := by
          dsimp [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
            inv_mul_cancel_left₀ hnorm_pos.ne']
        have h2 : ⟪t • u + (z : E), (y i - y j) + ε • (v i - v j)⟫ =
            t * denom ε + ε * ⟪(z : E), v i - v j⟫ := by
          have ha : ⟪t • u, y i - y j⟫ = t * ‖y i - y j‖ := by
            rw [real_inner_smul_left, hu_y]
          have hb : ⟪t • u, ε • (v i - v j)⟫ = t * (ε * ⟪u, v i - v j⟫) := by
            rw [real_inner_smul_left, real_inner_smul_right]
          have hc : ⟪(z : E), ε • (v i - v j)⟫ = ε * ⟪(z : E), v i - v j⟫ :=
            real_inner_smul_right _ _ _
          rw [inner_add_left, inner_add_right, inner_add_right, ha, hb, hz_orth, hc]
          dsimp [denom]; ring
        linarith
      dsimp [t_eps]
      rw [div_le_iff₀ hdp]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hexp ⊢
      constructor <;> intro h <;> linarith
    have hH0_iff : ∀ t : ℝ,
        (⟪t • u + (z : E), (y + (0 : ℝ) • v) j⟫ + (c + (0 : ℝ) • q) j ≤
          ⟪t • u + (z : E), (y + (0 : ℝ) • v) i⟫ + (c + (0 : ℝ) • q) i) ↔ t₀ ≤ t := fun t ↦ by
      have hexp : (⟪t • u + (z : E), (y + (0 : ℝ) • v) i⟫ + (c + (0 : ℝ) • q) i) -
          (⟪t • u + (z : E), (y + (0 : ℝ) • v) j⟫ + (c + (0 : ℝ) • q) j) =
          t * ‖y i - y j‖ + (c i - c j) := by
        simp only [zero_smul, add_zero]
        have hu_y : ⟪u, y i - y j⟫ = ‖y i - y j‖ := by
          dsimp [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
            inv_mul_cancel_left₀ hnorm_pos.ne']
        have h1 : ⟪t • u + (z : E), y i⟫ - ⟪t • u + (z : E), y j⟫ =
            t * ‖y i - y j‖ := by
          rw [← inner_sub_right, inner_add_left, real_inner_smul_left, hu_y, hz_orth, add_zero]
        linarith
      dsimp [t₀]
      rw [div_le_iff₀ hnorm_pos]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hexp ⊢
      constructor <;> intro h <;> linarith
    let g_line (t : ℝ) : G := R ε j (t • u + (z : E)) • (f (t • u + (z : E)) • ψ (t • u + (z : E)))
    have hg_line_int : Integrable g_line volume := by
      have hdom : Integrable (fun t : ℝ ↦
          C * Cψ * (1 + ‖(z : E)‖) ^ k * ((1 + |t|) ^ k * Real.exp (-α * t ^ 2))) volume := by
        have h0 := integrable_exp_neg_mul_norm_sq (E := ℝ) hα
        have hk := integrable_norm_pow_mul_exp_neg_mul_norm_sq (E := ℝ) k hα
        have h1 : Integrable (fun t : ℝ ↦ (2 ^ k : ℝ) * (1 + |t| ^ k) * Real.exp (-α * t ^ 2))
            volume := by
          refine ((h0.add hk).const_mul (2 ^ k : ℝ)).congr (Eventually.of_forall fun t ↦ ?_)
          simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs]
          ring
        refine Integrable.mono' (h1.const_mul (C * Cψ * (1 + ‖(z : E)‖) ^ k))
          ((((continuous_const.add continuous_abs).pow k).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).const_mul _
              |>.aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hpow : (1 + |t|) ^ k ≤ (2 ^ k : ℝ) * (1 + |t| ^ k) := by
          have hle : 1 + |t| ≤ 2 * max 1 |t| := by
            rcases le_total 1 |t| with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h]; linarith
          have ha := pow_le_pow_left₀ (by positivity) hle k
          have hb : (max 1 |t|) ^ k ≤ 1 + |t| ^ k := by
            rcases le_total 1 |t| with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg t) k]
          calc (1 + |t|) ^ k ≤ (2 * max 1 |t|) ^ k := ha
            _ = 2 ^ k * (max 1 |t|) ^ k := mul_pow _ _ _
            _ ≤ 2 ^ k * (1 + |t| ^ k) := mul_le_mul_of_nonneg_left hb (by positivity)
        have hnonneg : 0 ≤ C * Cψ * (1 + ‖(z : E)‖) ^ k * Real.exp (-α * t ^ 2) := by positivity
        nlinarith
      have hmeas : AEStronglyMeasurable g_line volume := by
        have hline_cont : Continuous (fun t : ℝ ↦ t • u + (z : E)) :=
          (continuous_id.smul continuous_const).add continuous_const
        exact ((hR_meas ε j).comp hline_cont.measurable).aestronglyMeasurable.smul
          ((hf.continuous.comp hline_cont).smul (hψ_cont.comp hline_cont)).aestronglyMeasurable
      refine Integrable.mono' hdom hmeas (Eventually.of_forall fun t ↦ ?_)
      dsimp [g_line]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hR_bound ε j _).1,
        Real.norm_of_nonneg (hf.nonneg _)]
      have horth : ⟪t • u, (z : E)⟫ = 0 := by
        rw [real_inner_smul_left, real_inner_comm,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2, mul_zero]
      have hpyth : ‖t • u + (z : E)‖ ^ 2 = t ^ 2 + ‖(z : E)‖ ^ 2 := by
        rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hu,
          mul_one, sq_abs]
      have hf_le : f (t • u + (z : E)) ≤ C * Real.exp (-α * t ^ 2) :=
        (hbound _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          rw [hpyth]; nlinarith [sq_nonneg ‖(z : E)‖])) hC.le)
      have hnorm_le : 1 + ‖t • u + (z : E)‖ ≤ (1 + ‖(z : E)‖) * (1 + |t|) := by
        have htri : ‖t • u + (z : E)‖ ≤ |t| + ‖(z : E)‖ := by
          calc ‖t • u + (z : E)‖ ≤ ‖t • u‖ + ‖(z : E)‖ := norm_add_le _ _
            _ = |t| + ‖(z : E)‖ := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
        nlinarith [abs_nonneg t, norm_nonneg (z : E)]
      have hψ_le : ‖ψ (t • u + (z : E))‖ ≤ Cψ * ((1 + ‖(z : E)‖) ^ k * (1 + |t|) ^ k) := by
        calc ‖ψ (t • u + (z : E))‖ ≤ Cψ * (1 + ‖t • u + (z : E)‖) ^ k := hψ_bd _
          _ ≤ Cψ * ((1 + ‖(z : E)‖) * (1 + |t|)) ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm_le k) hCψ
          _ = Cψ * ((1 + ‖(z : E)‖) ^ k * (1 + |t|) ^ k) := by rw [mul_pow]
      calc
        R ε j (t • u + (z : E)) * (f (t • u + (z : E)) * ‖ψ (t • u + (z : E))‖)
          ≤ 1 * (f (t • u + (z : E)) * ‖ψ (t • u + (z : E))‖) :=
            mul_le_mul_of_nonneg_right (hR_bound ε j _).2 (mul_nonneg (hf.nonneg _) (norm_nonneg _))
        _ ≤ C * Real.exp (-α * t ^ 2) * (Cψ * ((1 + ‖(z : E)‖) ^ k * (1 + |t|) ^ k)) := by
            rw [one_mul]; exact mul_le_mul hf_le hψ_le (norm_nonneg _) (by positivity)
        _ = C * Cψ * (1 + ‖(z : E)‖) ^ k * ((1 + |t|) ^ k * Real.exp (-α * t ^ 2)) := by ring
    have hsplit_t : (∫ t : ℝ, ((H_ind ε j (t • u + (z : E)) - H_ind 0 j (t • u + (z : E))) *
        R ε j (t • u + (z : E))) • (f (t • u + (z : E)) • ψ (t • u + (z : E))) ∂volume) =
        ∫ t in t_eps ε z..t₀, g_line t := by
      have hind_eq : (fun t : ℝ ↦ ((H_ind ε j (t • u + (z : E)) - H_ind 0 j (t • u + (z : E))) *
          R ε j (t • u + (z : E))) • (f (t • u + (z : E)) • ψ (t • u + (z : E)))) =
          fun t : ℝ ↦ (Ici (t_eps ε z)).indicator g_line t - (Ici t₀).indicator g_line t := by
        ext t
        have h1 : H_ind ε j (t • u + (z : E)) • g_line t =
            (Ici (t_eps ε z)).indicator g_line t := by
          by_cases h : t_eps ε z ≤ t
          · have h1' : H_ind ε j (t • u + (z : E)) = 1 :=
              ite_eq_left_iff.mpr fun h' ↦ absurd ((hHε_iff t).mpr h) h'
            rw [h1', one_smul, Set.indicator_of_mem h]
          · have h0' : H_ind ε j (t • u + (z : E)) = 0 :=
              ite_eq_right_iff.mpr fun h' ↦ absurd ((hHε_iff t).mp h') h
            rw [h0', zero_smul, Set.indicator_of_notMem h]
        have h0 : H_ind 0 j (t • u + (z : E)) • g_line t = (Ici t₀).indicator g_line t := by
          by_cases h : t₀ ≤ t
          · have h1' : H_ind 0 j (t • u + (z : E)) = 1 :=
              ite_eq_left_iff.mpr fun h' ↦ absurd ((hH0_iff t).mpr h) h'
            rw [h1', one_smul, Set.indicator_of_mem h]
          · have h0' : H_ind 0 j (t • u + (z : E)) = 0 :=
              ite_eq_right_iff.mpr fun h' ↦ absurd ((hH0_iff t).mp h') h
            rw [h0', zero_smul, Set.indicator_of_notMem h]
        have hsub_s : ((H_ind ε j (t • u + (z : E)) - H_ind 0 j (t • u + (z : E))) *
            R ε j (t • u + (z : E))) • (f (t • u + (z : E)) • ψ (t • u + (z : E))) =
            H_ind ε j (t • u + (z : E)) • g_line t - H_ind 0 j (t • u + (z : E)) • g_line t := by
          rw [sub_mul, sub_smul]
          exact congrArg₂ (· - ·) (mul_smul _ _ _) (mul_smul _ _ _)
        rw [hsub_s, h1, h0]
      rw [hind_eq, integral_sub (hg_line_int.indicator measurableSet_Ici)
        (hg_line_int.indicator measurableSet_Ici), integral_indicator measurableSet_Ici,
        integral_indicator measurableSet_Ici,
        intervalIntegral.integral_Ici_sub_Ici' hg_line_int.integrableOn hg_line_int.integrableOn]
    have hcomp_t : (∫ t in t_eps ε z..t₀, g_line t) =
        (t₀ - t_eps ε z) • ∫ s in (0 : ℝ)..1, g_line (t_eps ε z + s * (t₀ - t_eps ε z)) := by
      have hsub := intervalIntegral.smul_integral_comp_mul_add (f := g_line) (a := (0 : ℝ))
        (b := (1 : ℝ)) (t₀ - t_eps ε z) (t_eps ε z)
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hsub
      rw [← hsub]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      congr 1; ring
    change ε⁻¹ • (∫ t : ℝ, ((H_ind ε j (t • u + (z : E)) - H_ind 0 j (t • u + (z : E))) *
      R ε j (t • u + (z : E))) • (f (t • u + (z : E)) • ψ (t • u + (z : E))) ∂volume) = _
    rw [hsplit_t, hcomp_t, smul_smul, inv_mul_eq_div]
  refine Filter.Tendsto.congr' (hslice_eq.mono fun _ h ↦ h.symm) ?_
  -- Dominated convergence for `G_inner ε z` as `ε → 0` (`ε ≠ 0`):
  -- First compute the algebraic formula for `(t₀ - t_eps ε z) / ε`:
  have hΔ_eq : ∀ ε : ℝ, ε ≠ 0 → |ε| < δ → ∀ z : (ℝ ∙ u)ᗮ,
      (t₀ - t_eps ε z) / ε =
        ((q i - q j) + ⟪t₀ • u + (z : E), v i - v j⟫) / denom ε := by
    intro ε hε_ne hε_ball z
    have hdp : 0 < denom ε := lt_trans (half_pos hnorm_pos) (hdenom_lb ε hε_ball)
    have h1 : t₀ - t_eps ε z =
        ε * ((q i - q j) + t₀ * ⟪u, v i - v j⟫ + ⟪(z : E), v i - v j⟫) / denom ε := by
      dsimp [t_eps, denom]
      have ht0_mul : t₀ * ‖y i - y j‖ = -(c i - c j) := by
        dsimp [t₀]; exact div_mul_cancel₀ _ hnorm_pos.ne'
      rw [sub_div' (hdp.ne')]
      congr 1
      have : t₀ * (‖y i - y j‖ + ε * ⟪u, v i - v j⟫) =
          -(c i - c j) + t₀ * (ε * ⟪u, v i - v j⟫) := by
        rw [mul_add, ht0_mul]
      linarith
    have hinn : ⟪t₀ • u + (z : E), v i - v j⟫ = t₀ * ⟪u, v i - v j⟫ + ⟪(z : E), v i - v j⟫ := by
      rw [inner_add_left, real_inner_smul_left]
    rw [h1, div_right_comm, mul_div_cancel_left₀ _ hε_ne, hinn]
    ring
  let B_lin : ℝ := (|q i - q j| + |t₀| * ‖v i - v j‖ + ‖v i - v j‖) / (‖y i - y j‖ / 2)
  have hB_nn : 0 ≤ B_lin := by positivity
  let Mdom : ℝ := C * Cψ * B_lin * (1 + |t₀| + B_lin + 1) ^ k
  have hMdom_nn : 0 ≤ Mdom := by positivity
  -- Reusable bounds for `|(t₀ - t_eps ε z) / ε|` and the integrand on `s ∈ (0, 1]`:
  have hΔ_bd_aux : ∀ {ε : ℝ}, ε ≠ 0 → |ε| < δ → ∀ z : (ℝ ∙ u)ᗮ,
      |((q i - q j) + ⟪t₀ • u + (z : E), v i - v j⟫) / denom ε| ≤ B_lin * (1 + ‖(z : E)‖) := by
    intro ε _ hε_ball z
    have hdp_lb := hdenom_lb ε hε_ball
    have hdp : 0 < denom ε := lt_trans (half_pos hnorm_pos) hdp_lb
    rw [abs_div, abs_of_pos hdp]
    have hnum : |(q i - q j) + ⟪t₀ • u + (z : E), v i - v j⟫| ≤
        (|q i - q j| + |t₀| * ‖v i - v j‖ + ‖v i - v j‖) * (1 + ‖(z : E)‖) := by
      have h1 := abs_add_le (q i - q j) ⟪t₀ • u + (z : E), v i - v j⟫
      have h2 : |⟪t₀ • u + (z : E), v i - v j⟫| ≤ ‖t₀ • u + (z : E)‖ * ‖v i - v j‖ :=
        abs_real_inner_le_norm _ _
      have h3 : ‖t₀ • u + (z : E)‖ ≤ |t₀| + ‖(z : E)‖ := by
        calc ‖t₀ • u + (z : E)‖ ≤ ‖t₀ • u‖ + ‖(z : E)‖ := norm_add_le _ _
          _ = |t₀| + ‖(z : E)‖ := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
      have h4 : |⟪t₀ • u + (z : E), v i - v j⟫| ≤ (|t₀| + ‖(z : E)‖) * ‖v i - v j‖ :=
        h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
      have h5 : (|q i - q j| + |t₀| * ‖v i - v j‖ + ‖v i - v j‖) * (1 + ‖(z : E)‖) =
          |q i - q j| + (|t₀| + ‖(z : E)‖) * ‖v i - v j‖ +
            (|q i - q j| * ‖(z : E)‖ + |t₀| * ‖v i - v j‖ * ‖(z : E)‖ + ‖v i - v j‖) := by ring
      have h6 : 0 ≤ |q i - q j| * ‖(z : E)‖ + |t₀| * ‖v i - v j‖ * ‖(z : E)‖ + ‖v i - v j‖ := by
        positivity
      linarith
    calc
      |(q i - q j) + ⟪t₀ • u + (z : E), v i - v j⟫| / denom ε
        ≤ ((|q i - q j| + |t₀| * ‖v i - v j‖ + ‖v i - v j‖) * (1 + ‖(z : E)‖)) /
            (‖y i - y j‖ / 2) :=
          div_le_div₀ (by positivity) hnum (half_pos hnorm_pos) hdp_lb.le
      _ = B_lin * (1 + ‖(z : E)‖) := by dsimp [B_lin]; ring
  have hslice_pt_bd : ∀ {ε : ℝ}, ε ≠ 0 → |ε| < δ → ∀ (z : (ℝ ∙ u)ᗮ) {s : ℝ},
      s ∈ Ioc (0 : ℝ) 1 →
      ‖R ε j ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
        (f ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
          ψ ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)))‖ ≤
      C * Cψ * (1 + |t₀| + B_lin + 1) ^ k *
        ((1 + ‖(z : E)‖) ^ k * Real.exp (-α * ‖(z : E)‖ ^ 2)) := by
    intro ε hε_ne hε_ball z s hs
    have hε_le1 : |ε| ≤ 1 := (lt_of_lt_of_le hε_ball (min_le_left _ _)).le
    have htdiff_bd : |t₀ - t_eps ε z| ≤ B_lin * (1 + ‖(z : E)‖) := by
      have h1 : |t₀ - t_eps ε z| = |ε| * |(t₀ - t_eps ε z) / ε| := by
        rw [← abs_mul, mul_div_cancel₀ _ hε_ne]
      rw [h1, hΔ_eq ε hε_ne hε_ball z]
      calc |ε| * |((q i - q j) + ⟪t₀ • u + (z : E), v i - v j⟫) / denom ε|
          ≤ 1 * (B_lin * (1 + ‖(z : E)‖)) :=
            mul_le_mul hε_le1 (hΔ_bd_aux hε_ne hε_ball z) (abs_nonneg _) zero_le_one
        _ = B_lin * (1 + ‖(z : E)‖) := one_mul _
    set t : ℝ := t_eps ε z + s * (t₀ - t_eps ε z)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hR_bound ε j _).1,
      Real.norm_of_nonneg (hf.nonneg _)]
    have horth : ⟪t • u, (z : E)⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_comm,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2, mul_zero]
    have hpyth : ‖t • u + (z : E)‖ ^ 2 = ‖t • u‖ ^ 2 + ‖(z : E)‖ ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    have hnorm_ge : ‖(z : E)‖ ^ 2 ≤ ‖t • u + (z : E)‖ ^ 2 := by
      linarith [sq_nonneg ‖t • u‖]
    have hf_le : f (t • u + (z : E)) ≤ C * Real.exp (-α * ‖(z : E)‖ ^ 2) :=
      (hbound _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le)
    have ht_bd : |t| ≤ |t₀| + B_lin * (1 + ‖(z : E)‖) := by
      have h1 : t = t₀ - (1 - s) * (t₀ - t_eps ε z) := by dsimp [t]; ring
      rw [h1]
      have h2 := abs_sub t₀ ((1 - s) * (t₀ - t_eps ε z))
      have h1s_nn : 0 ≤ 1 - s := by linarith [hs.2]
      have h2' : |t₀ - (1 - s) * (t₀ - t_eps ε z)| ≤ |t₀| + (1 - s) * |t₀ - t_eps ε z| := by
        rwa [abs_mul, abs_of_nonneg h1s_nn] at h2
      have h3 : (1 - s) * |t₀ - t_eps ε z| ≤ 1 * |t₀ - t_eps ε z| :=
        mul_le_mul_of_nonneg_right (by linarith [hs.1]) (abs_nonneg _)
      linarith
    have hx_bd : 1 + ‖t • u + (z : E)‖ ≤ (1 + |t₀| + B_lin + 1) * (1 + ‖(z : E)‖) := by
      have htri : ‖t • u + (z : E)‖ ≤ |t| + ‖(z : E)‖ := by
        calc ‖t • u + (z : E)‖ ≤ ‖t • u‖ + ‖(z : E)‖ := norm_add_le _ _
          _ = |t| + ‖(z : E)‖ := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
      nlinarith [norm_nonneg (z : E), abs_nonneg t₀, hB_nn]
    have hψ_le : ‖ψ (t • u + (z : E))‖ ≤
        Cψ * ((1 + |t₀| + B_lin + 1) ^ k * (1 + ‖(z : E)‖) ^ k) := by
      calc ‖ψ (t • u + (z : E))‖ ≤ Cψ * (1 + ‖t • u + (z : E)‖) ^ k := hψ_bd _
        _ ≤ Cψ * ((1 + |t₀| + B_lin + 1) * (1 + ‖(z : E)‖)) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx_bd k) hCψ
        _ = Cψ * ((1 + |t₀| + B_lin + 1) ^ k * (1 + ‖(z : E)‖) ^ k) := by rw [mul_pow]
    calc
      R ε j (t • u + (z : E)) * (f (t • u + (z : E)) * ‖ψ (t • u + (z : E))‖)
        ≤ 1 * (f (t • u + (z : E)) * ‖ψ (t • u + (z : E))‖) :=
          mul_le_mul_of_nonneg_right (hR_bound ε j _).2
            (mul_nonneg (hf.nonneg _) (norm_nonneg _))
      _ ≤ (C * Real.exp (-α * ‖(z : E)‖ ^ 2)) *
            (Cψ * ((1 + |t₀| + B_lin + 1) ^ k * (1 + ‖(z : E)‖) ^ k)) := by
          rw [one_mul]; exact mul_le_mul hf_le hψ_le (norm_nonneg _) (by positivity)
      _ = C * Cψ * (1 + |t₀| + B_lin + 1) ^ k *
            ((1 + ‖(z : E)‖) ^ k * Real.exp (-α * ‖(z : E)‖ ^ 2)) := by ring
  -- Use `k + 1` in the polynomial envelope for `(1 + ‖z‖) ^ (k + 1)`:
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z : (ℝ ∙ u)ᗮ ↦ Mdom * ((1 + ‖(z : E)‖) ^ (k + 1) * Real.exp (-α * ‖(z : E)‖ ^ 2))) ?_ ?_
    ((integrable_orth_poly_exp (k + 1) hα).const_mul Mdom) ?_
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos),
      self_mem_nhdsWithin] with ε hε_ball hε_ne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε_ball
    have hΔ_cont : Continuous (fun z : (ℝ ∙ u)ᗮ ↦ (t₀ - t_eps ε z) / ε) := by
      have ht_cont : Continuous (fun z : (ℝ ∙ u)ᗮ ↦ t_eps ε z) :=
        (((continuous_const.add
          (continuous_const.mul (continuous_subtype_val.inner continuous_const))).neg)).div_const _
      exact (continuous_const.sub ht_cont).div_const ε
    have hjoint_meas : Measurable (fun sz : ℝ × (ℝ ∙ u)ᗮ ↦
        let t : ℝ := t_eps ε sz.2 + sz.1 * (t₀ - t_eps ε sz.2)
        let x : E := t • u + (sz.2 : E)
        R ε j x • (f x • ψ x)) := by
      have ht_cont : Continuous (fun sz : ℝ × (ℝ ∙ u)ᗮ ↦
          t_eps ε sz.2 + sz.1 * (t₀ - t_eps ε sz.2)) := by
        have hte : Continuous (fun sz : ℝ × (ℝ ∙ u)ᗮ ↦ t_eps ε sz.2) :=
          (((continuous_const.add (continuous_const.mul
            ((continuous_subtype_val.comp continuous_snd).inner continuous_const))).neg)).div_const
            _
        exact hte.add (continuous_fst.mul (continuous_const.sub hte))
      have hx_cont : Continuous (fun sz : ℝ × (ℝ ∙ u)ᗮ ↦
          (t_eps ε sz.2 + sz.1 * (t₀ - t_eps ε sz.2)) • u + (sz.2 : E)) :=
        (ht_cont.smul continuous_const).add (continuous_subtype_val.comp continuous_snd)
      exact ((hR_meas ε j).comp hx_cont.measurable).smul
        ((hf.continuous.comp hx_cont).smul (hψ_cont.comp hx_cont)).measurable
    have hint_meas : StronglyMeasurable (fun z : (ℝ ∙ u)ᗮ ↦
        ∫ s in (0 : ℝ)..1,
          R ε j ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
            (f ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
              ψ ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)))) := by
      have heq_int : (fun z : (ℝ ∙ u)ᗮ ↦
          ∫ s in (0 : ℝ)..1,
            R ε j ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
              (f ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
                ψ ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)))) =
          fun z : (ℝ ∙ u)ᗮ ↦
            ∫ s in Ioc (0 : ℝ) 1,
              R ε j ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
                (f ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
                  ψ ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E))) :=
        funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one
      rw [heq_int]
      exact hjoint_meas.stronglyMeasurable.integral_prod_left'
    exact hΔ_cont.aestronglyMeasurable.smul hint_meas.aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos),
      self_mem_nhdsWithin] with ε hε_ball hε_ne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε_ball
    refine Eventually.of_forall fun z ↦ ?_
    dsimp [G_inner]
    rw [norm_smul, Real.norm_eq_abs, hΔ_eq ε hε_ne hε_ball z]
    have hΔ_bd := hΔ_bd_aux hε_ne hε_ball z
    have hint_bd : ‖∫ s in (0 : ℝ)..1,
        R ε j ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
          (f ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
            ψ ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)))‖ ≤
        C * Cψ * (1 + |t₀| + B_lin + 1) ^ k *
          ((1 + ‖(z : E)‖) ^ k * Real.exp (-α * ‖(z : E)‖ ^ 2)) := by
      have hpt : ∀ s ∈ uIoc (0 : ℝ) 1,
          ‖R ε j ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
            (f ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
              ψ ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)))‖ ≤
          C * Cψ * (1 + |t₀| + B_lin + 1) ^ k *
            ((1 + ‖(z : E)‖) ^ k * Real.exp (-α * ‖(z : E)‖ ^ 2)) := fun s hs ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hs
        exact hslice_pt_bd hε_ne hε_ball z hs
      simpa [sub_zero, abs_of_nonneg zero_le_one] using
        intervalIntegral.norm_integral_le_of_norm_le_const hpt
    calc
      |((q i - q j) + ⟪t₀ • u + (z : E), v i - v j⟫) / denom ε| * ‖∫ s in (0 : ℝ)..1, _‖
        ≤ (B_lin * (1 + ‖(z : E)‖)) *
            (C * Cψ * (1 + |t₀| + B_lin + 1) ^ k *
              ((1 + ‖(z : E)‖) ^ k * Real.exp (-α * ‖(z : E)‖ ^ 2))) :=
          mul_le_mul hΔ_bd hint_bd (norm_nonneg _) (by positivity)
      _ = Mdom * ((1 + ‖(z : E)‖) ^ (k + 1) * Real.exp (-α * ‖(z : E)‖ ^ 2)) := by
          dsimp [Mdom]; rw [pow_succ]; ring
  · -- Pointwise a.e. limit in `z : (ℝ ∙ u)ᗮ` using `volume_orth_ridge_eq_zero`:
    have hnull : volume (⋃ (l : Fin N) (_ : l ≠ i) (_ : l ≠ j),
        {z : (ℝ ∙ u)ᗮ | ⟪t₀ • u + (z : E), y i - y l⟫ + (c i - c l) = 0}) = 0 := by
      refine measure_iUnion_null fun l ↦ measure_iUnion_null fun hli ↦
        measure_iUnion_null fun hlj ↦ ?_
      exact volume_orth_ridge_eq_zero hf hcy hij hli.symm hlj.symm
    have hae : ∀ᵐ z : (ℝ ∙ u)ᗮ ∂volume,
        ∀ l : Fin N, l ≠ i → l ≠ j → ⟪t₀ • u + (z : E), y i - y l⟫ + (c i - c l) ≠ 0 := by
      rw [ae_iff]
      refine measure_mono_null ?_ hnull
      intro z hz
      simp only [Set.mem_ofPred_eq, not_forall, Classical.not_not] at hz
      obtain ⟨l, hli, hlj, heq⟩ := hz
      exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hli, Set.mem_iUnion.mpr ⟨hlj, heq⟩⟩⟩
    filter_upwards [hae] with z hz
    set x₀ : E := t₀ • u + (z : E)
    have hΔ_lim : Tendsto (fun ε : ℝ ↦ (t₀ - t_eps ε z) / ε) (𝓝[≠] 0)
        (𝓝 (((q i - q j) + ⟪x₀, v i - v j⟫) / ‖y i - y j‖)) := by
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ ((q i - q j) + ⟪x₀, v i - v j⟫) / denom ε) 0 := by
        refine ContinuousAt.div continuousAt_const
          (continuous_const.add (continuous_id.mul continuous_const)).continuousAt ?_
        rw [hdenom0]; exact hnorm_pos.ne'
      have hlim0 : Tendsto (fun ε : ℝ ↦ ((q i - q j) + ⟪x₀, v i - v j⟫) / denom ε) (𝓝[≠] 0)
          (𝓝 (((q i - q j) + ⟪x₀, v i - v j⟫) / ‖y i - y j‖)) := by
        simpa [hdenom0] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      refine hlim0.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos),
        self_mem_nhdsWithin] with ε hε_ball hε_ne
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε_ball
      exact (hΔ_eq ε hε_ne hε_ball z).symm
    have hte_lim : Tendsto (fun ε : ℝ ↦ t_eps ε z) (𝓝[≠] 0) (𝓝 t₀) := by
      have hcont : ContinuousAt (fun ε : ℝ ↦ t_eps ε z) 0 := by
        refine ContinuousAt.div
          (((continuous_const.add (continuous_id.mul continuous_const)).add
            (continuous_id.mul continuous_const)).neg).continuousAt
          (continuous_const.add (continuous_id.mul continuous_const)).continuousAt ?_
        rw [hdenom0]; exact hnorm_pos.ne'
      simpa [t_eps, t₀, hdenom0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hon_ij : ⟪x₀, y i⟫ + c i = ⟪x₀, y j⟫ + c j := by
      have hz_orth : ⟪(z : E), y i - y j⟫ = 0 := by
        have h1 : ⟪(z : E), u⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2
        have h2 : y i - y j = ‖y i - y j‖ • u := by
          dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        rw [h2, real_inner_smul_right, h1, mul_zero]
      have hu_y : ⟪u, y i - y j⟫ = ‖y i - y j‖ := by
        dsimp [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
          inv_mul_cancel_left₀ hnorm_pos.ne']
      have h1 : ⟪x₀, y i - y j⟫ + (c i - c j) = 0 := by
        dsimp [x₀, t₀]
        rw [inner_add_left, real_inner_smul_left, hu_y, hz_orth, add_zero,
          div_mul_cancel₀ _ hnorm_pos.ne']
        ring
      rw [inner_sub_right] at h1; linarith
    -- Identify the limit of `∫ s in 0..1, R ε j (x_s) • (f x_s • ψ x_s)`:
    have htarget_eq : (affinePowerCell c y i ∩ affinePowerCell c y j).indicator
        (fun x ↦ ((((q i - q j) + ⟪x, v i - v j⟫) / ‖y i - y j‖) * f x) • ψ x) x₀ =
        (((q i - q j) + ⟪x₀, v i - v j⟫) / ‖y i - y j‖) •
          ((affinePowerCell c y i ∩ affinePowerCell c y j).indicator
            (fun x ↦ f x • ψ x) x₀) := by
      by_cases hx : x₀ ∈ affinePowerCell c y i ∩ affinePowerCell c y j
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_smul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
    rw [htarget_eq]
    refine hΔ_lim.smul ?_
    have hR_lim_val : ∀ s ∈ Icc (0 : ℝ) 1,
        Tendsto (fun ε : ℝ ↦
            R ε j ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
              (f ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
                ψ ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E))))
          (𝓝[≠] 0)
          (𝓝 ((affinePowerCell c y i ∩ affinePowerCell c y j).indicator
            (fun x ↦ f x • ψ x) x₀)) := fun s _ ↦ by
      have hx_lim : Tendsto (fun ε : ℝ ↦ (t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E))
          (𝓝[≠] 0) (𝓝 x₀) := by
        have ht_lim : Tendsto (fun ε : ℝ ↦ t_eps ε z + s * (t₀ - t_eps ε z)) (𝓝[≠] 0) (𝓝 t₀) := by
          have h1 := hte_lim.add ((tendsto_const_nhds (x := s)).mul
            ((tendsto_const_nhds (x := t₀)).sub hte_lim))
          simpa [sub_self, mul_zero, add_zero] using h1
        exact (ht_lim.smul tendsto_const_nhds).add tendsto_const_nhds
      have hval_lim : Tendsto (fun ε : ℝ ↦
          f ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) •
            ψ ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)))
          (𝓝[≠] 0) (𝓝 (f x₀ • ψ x₀)) :=
        (hf.continuous.continuousAt.tendsto.comp hx_lim).smul
          (hψ_cont.continuousAt.tendsto.comp hx_lim)
      have hH_const : ∀ l : Fin N, l ≠ j →
          ∀ᶠ ε : ℝ in 𝓝[≠] 0,
            H_ind ε l ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) = H_ind 0 l x₀ ∧
            H_ind 0 l ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) = H_ind 0 l x₀ := by
        intro l hlj
        by_cases hli : l = i
        · subst hli; exact Eventually.of_forall fun _ ↦ ⟨by simp [H_ind], by simp [H_ind]⟩
        · have hne_l := hz l hli hlj
          have hne_ineq : ⟪x₀, y l⟫ + c l ≠ ⟪x₀, y i⟫ + c i := fun heq ↦ hne_l (by
            rw [inner_sub_right]; linarith)
          have hlim_diff_ε : Tendsto (fun ε : ℝ ↦
              (⟪(t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E), (y + ε • v) i⟫ + (c + ε • q) i) -
              (⟪(t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E), (y + ε • v) l⟫ + (c + ε • q) l))
              (𝓝[≠] 0) (𝓝 ((⟪x₀, y i⟫ + c i) - (⟪x₀, y l⟫ + c l))) := by
            have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[≠] 0) (𝓝 0) :=
              tendsto_id.mono_left nhdsWithin_le_nhds
            have hy_i : Tendsto (fun ε : ℝ ↦ (y + ε • v) i) (𝓝[≠] 0) (𝓝 (y i)) := by
              simpa [zero_smul, add_zero] using
                (tendsto_const_nhds (x := y i)).add (hid.smul (tendsto_const_nhds (x := v i)))
            have hy_l : Tendsto (fun ε : ℝ ↦ (y + ε • v) l) (𝓝[≠] 0) (𝓝 (y l)) := by
              simpa [zero_smul, add_zero] using
                (tendsto_const_nhds (x := y l)).add (hid.smul (tendsto_const_nhds (x := v l)))
            have hc_i : Tendsto (fun ε : ℝ ↦ (c + ε • q) i) (𝓝[≠] 0) (𝓝 (c i)) := by
              simpa [zero_mul, add_zero] using
                (tendsto_const_nhds (x := c i)).add (hid.mul (tendsto_const_nhds (x := q i)))
            have hc_l : Tendsto (fun ε : ℝ ↦ (c + ε • q) l) (𝓝[≠] 0) (𝓝 (c l)) := by
              simpa [zero_mul, add_zero] using
                (tendsto_const_nhds (x := c l)).add (hid.mul (tendsto_const_nhds (x := q l)))
            exact ((hx_lim.inner hy_i).add hc_i).sub ((hx_lim.inner hy_l).add hc_l)
          have hlim_diff_0 : Tendsto (fun ε : ℝ ↦
              (⟪(t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E), y i⟫ + c i) -
              (⟪(t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E), y l⟫ + c l))
              (𝓝[≠] 0) (𝓝 ((⟪x₀, y i⟫ + c i) - (⟪x₀, y l⟫ + c l))) :=
            ((hx_lim.inner tendsto_const_nhds).add tendsto_const_nhds).sub
              ((hx_lim.inner tendsto_const_nhds).add tendsto_const_nhds)
          rcases lt_or_gt_of_ne hne_ineq with hlt | hgt
          · filter_upwards [hlim_diff_ε.eventually (Ioi_mem_nhds (sub_pos.mpr hlt)),
              hlim_diff_0.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))] with ε hε1 hε0
            simp only [H_ind, zero_smul, add_zero]
            have hle1 : ⟪(t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E), (y + ε • v) l⟫ +
                (c + ε • q) l ≤
                ⟪(t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E), (y + ε • v) i⟫ +
                (c + ε • q) i := by linarith
            have hle0 : ⟪(t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E), y l⟫ + c l ≤
                ⟪(t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E), y i⟫ + c i := by linarith
            simp only [hle1, hle0, hlt.le, ↓reduceIte, and_self]
          · filter_upwards [hlim_diff_ε.eventually (Iio_mem_nhds (sub_neg.mpr hgt)),
              hlim_diff_0.eventually (Iio_mem_nhds (sub_neg.mpr hgt))] with ε hε1 hε0
            simp only [H_ind, zero_smul, add_zero]
            have hnle1 : ¬ (⟪(t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E), (y + ε • v) l⟫ +
                (c + ε • q) l ≤
                ⟪(t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E), (y + ε • v) i⟫ +
                (c + ε • q) i) := by linarith
            have hnle0 : ¬ (⟪(t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E), y l⟫ + c l ≤
                ⟪(t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E), y i⟫ + c i) := by linarith
            have hnlex : ¬ (⟪x₀, y l⟫ + c l ≤ ⟪x₀, y i⟫ + c i) := not_le.mpr hgt
            simp only [hnle1, hnle0, hnlex, ↓reduceIte, and_self]
      have hR_ev : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
          R ε j ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) =
            (∏ l ∈ Finset.univ.erase j, H_ind 0 l x₀) := by
        have hall' : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ∀ l : Fin N, l ≠ j →
            H_ind ε l ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) = H_ind 0 l x₀ ∧
            H_ind 0 l ((t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) = H_ind 0 l x₀ := by
          rw [Filter.eventually_all]
          intro l
          by_cases hlj : l ≠ j
          · filter_upwards [hH_const l hlj] with ε hε _; exact hε
          · exact Eventually.of_forall fun _ h ↦ absurd h hlj
        filter_upwards [hall'] with ε hε
        dsimp [R]
        rw [Finset.prod_congr rfl fun l hl ↦ (hε l (Finset.mem_filter.mp hl).2.ne).1,
          Finset.prod_congr rfl fun l hl ↦ (hε l (Finset.mem_filter.mp hl).2.ne').2]
        rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun l _ h1 h2 ↦ lt_asymm h1 h2)]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, ne_iff_lt_or_gt, and_true]
      have hprod_ind : (∏ l ∈ Finset.univ.erase j, H_ind 0 l x₀) • (f x₀ • ψ x₀) =
          (affinePowerCell c y i ∩ affinePowerCell c y j).indicator (fun x ↦ f x • ψ x) x₀ := by
        have hj1 : H_ind 0 j x₀ = 1 := by
          simp only [H_ind, zero_smul, add_zero, hon_ij.symm.le, ↓reduceIte]
        have hmul : ∏ l ∈ Finset.univ.erase j, H_ind 0 l x₀ = ∏ l : Fin N, H_ind 0 l x₀ := by
          rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ H_ind 0 l x₀) (Finset.mem_univ j),
            hj1, one_mul]
        rw [hmul]
        by_cases hi : x₀ ∈ affinePowerCell c y i
        · have hij_mem : x₀ ∈ affinePowerCell c y i ∩ affinePowerCell c y j :=
            ⟨hi, mem_affinePowerCell_iff.mpr fun l ↦ hon_ij ▸ mem_affinePowerCell_iff.mp hi l⟩
          simpa [Set.indicator_of_mem hi, Set.indicator_of_mem hij_mem] using hprod_eq 0 x₀
        · have hij_not : x₀ ∉ affinePowerCell c y i ∩ affinePowerCell c y j := fun h ↦ hi h.1
          simpa [Set.indicator_of_notMem hi, Set.indicator_of_notMem hij_not] using hprod_eq 0 x₀
      rw [← hprod_ind]
      refine (tendsto_const_nhds.smul hval_lim).congr' ?_
      filter_upwards [hR_ev] with ε hε
      rw [hε]
    -- Dominated convergence over `s ∈ (0, 1]` for fixed `z`:
    have hconst_int : (affinePowerCell c y i ∩ affinePowerCell c y j).indicator
        (fun x ↦ f x • ψ x) x₀ =
        ∫ _s in Ioc (0 : ℝ) 1,
          (affinePowerCell c y i ∩ affinePowerCell c y j).indicator (fun x ↦ f x • ψ x) x₀ := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hconst_int]
    let M_z : ℝ := C * Cψ * (1 + |t₀| + B_lin + 1) ^ k *
      ((1 + ‖(z : E)‖) ^ k * Real.exp (-α * ‖(z : E)‖ ^ 2))
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ M_z) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) ?_
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)] with ε _
      have hs_cont : Continuous (fun s : ℝ ↦ (t_eps ε z + s * (t₀ - t_eps ε z)) • u + (z : E)) :=
        ((continuous_const.add (continuous_id.mul continuous_const)).smul continuous_const).add
          continuous_const
      exact ((hR_meas ε j).comp hs_cont.measurable).aestronglyMeasurable.smul
        ((hf.continuous.comp hs_cont).smul (hψ_cont.comp hs_cont)).aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos),
        self_mem_nhdsWithin] with ε hε_ball hε_ne
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε_ball
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hslice_pt_bd hε_ne hε_ball z hs
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hR_lim_val s ⟨hs.1.le, hs.2⟩

/-! ### Fréchet Derivatives and $C^1$-Regularity on $\Omega_N$ -/

omit [Nontrivial E] in
/-- Exact Fréchet derivative of `cellMass f · · i` on `posMassConfigs f N`. -/
theorem hasFDerivAt_cellMass {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ}
    {p : (Fin N → ℝ) × (Fin N → E)} (hp : p ∈ posMassConfigs f N) (i : Fin N) :
    HasFDerivAt (fun q : (Fin N → ℝ) × (Fin N → E) ↦ cellMass f q.1 q.2 i)
      (cellMassDerivCLM f p.1 p.2 i) p := by
  refine hasFDerivAt_of_continuousOn_directional_deriv (isOpen_posMassConfigs hf N)
    (continuousOn_cellMassDerivCLM hf N i) ?_ hp
  intro ⟨c, y⟩ hcy ⟨q, v⟩
  have hgen := hasDerivAt_cellIntegral_general hf hcy i q v
    (ψ := fun _ : E ↦ (1 : ℝ)) continuous_const (k := 0) (Cψ := 1) zero_le_one
    (fun _ ↦ by simp)
  have hfn : (fun ε : ℝ ↦ cellMass f ((c, y) + ε • (q, v)).1 ((c, y) + ε • (q, v)).2 i) =
      fun ε : ℝ ↦ ∫ x in affinePowerCell (c + ε • q) (y + ε • v) i, f x • (1 : ℝ) ∂volume := by
    ext ε; rw [cellMass_def]; simp [smul_eq_mul]
  rw [hfn, cellMassDerivCLM_apply hf c (mem_posMassConfigs_iff.mp hcy).1 i (q, v)]
  simpa [smul_eq_mul, mul_one] using hgen

omit [Nontrivial E] in
/-- Explicit directional evaluation of `fderiv ℝ (fun q ↦ cellMass f q.1 q.2 i)` on
`posMassConfigs f N`. -/
theorem fderiv_cellMass_apply {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ}
    {c : Fin N → ℝ} {y : Fin N → E} (hcy : (c, y) ∈ posMassConfigs f N) (i : Fin N)
    (q : Fin N → ℝ) (v : Fin N → E) :
    fderiv ℝ (fun p : (Fin N → ℝ) × (Fin N → E) ↦ cellMass f p.1 p.2 i) (c, y) (q, v) =
      ∑ j ∈ Finset.univ.erase i,
        ∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
          (((q i - q j) + ⟪x, v i - v j⟫) / ‖y i - y j‖) * f x
            ∂μHE[Module.finrank ℝ E - 1] := by
  rw [(hasFDerivAt_cellMass hf hcy i).fderiv,
    cellMassDerivCLM_apply hf c (mem_posMassConfigs_iff.mp hcy).1 i (q, v)]

omit [Nontrivial E] in
/-- Exact Fréchet derivative of `cellMoment f · · i` on `posMassConfigs f N`. -/
theorem hasFDerivAt_cellMoment {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ}
    {p : (Fin N → ℝ) × (Fin N → E)} (hp : p ∈ posMassConfigs f N) (i : Fin N) :
    HasFDerivAt (fun q : (Fin N → ℝ) × (Fin N → E) ↦ cellMoment f q.1 q.2 i)
      (cellMomentDerivCLM f p.1 p.2 i) p := by
  refine hasFDerivAt_of_continuousOn_directional_deriv (isOpen_posMassConfigs hf N)
    (continuousOn_cellMomentDerivCLM hf N i) ?_ hp
  intro ⟨c, y⟩ hcy ⟨q, v⟩
  have hgen := hasDerivAt_cellIntegral_general hf hcy i q v
    (ψ := fun x : E ↦ x) continuous_id (k := 1) (Cψ := 1) zero_le_one
    (fun x ↦ by rw [one_mul, pow_one]; linarith)
  have hfn : (fun ε : ℝ ↦ cellMoment f ((c, y) + ε • (q, v)).1 ((c, y) + ε • (q, v)).2 i) =
      fun ε : ℝ ↦ ∫ x in affinePowerCell (c + ε • q) (y + ε • v) i, f x • x ∂volume := by
    ext ε; rw [cellMoment_def]; rfl
  rw [hfn, cellMomentDerivCLM_apply hf c (mem_posMassConfigs_iff.mp hcy).1 i (q, v)]
  exact hgen

omit [Nontrivial E] in
/-- Explicit directional evaluation of `fderiv ℝ (fun q ↦ cellMoment f q.1 q.2 i)` on
`posMassConfigs f N`. -/
theorem fderiv_cellMoment_apply {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ}
    {c : Fin N → ℝ} {y : Fin N → E} (hcy : (c, y) ∈ posMassConfigs f N) (i : Fin N)
    (q : Fin N → ℝ) (v : Fin N → E) :
    fderiv ℝ (fun p : (Fin N → ℝ) × (Fin N → E) ↦ cellMoment f p.1 p.2 i) (c, y) (q, v) =
      ∑ j ∈ Finset.univ.erase i,
        ∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
          ((((q i - q j) + ⟪x, v i - v j⟫) / ‖y i - y j‖) * f x) • x
            ∂μHE[Module.finrank ℝ E - 1] := by
  rw [(hasFDerivAt_cellMoment hf hcy i).fderiv,
    cellMomentDerivCLM_apply hf c (mem_posMassConfigs_iff.mp hcy).1 i (q, v)]

omit [Nontrivial E] in
/-- The cell mass map `(c, y) ↦ cellMass f c y i` is `C^1` on `posMassConfigs f N`. -/
theorem contDiffOn_cellMass {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) (N : ℕ) (i : Fin N) :
    ContDiffOn ℝ 1 (fun p : (Fin N → ℝ) × (Fin N → E) ↦ cellMass f p.1 p.2 i)
      (posMassConfigs f N) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_posMassConfigs hf N)]
  refine ⟨fun p hp ↦ (hasFDerivAt_cellMass hf hp i).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_cellMassDerivCLM hf N i).congr fun p hp ↦
    (hasFDerivAt_cellMass hf hp i).fderiv

omit [Nontrivial E] in
/-- The cell first-moment map `(c, y) ↦ cellMoment f c y i` is `C^1` on `posMassConfigs f N`. -/
theorem contDiffOn_cellMoment {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) (N : ℕ)
    (i : Fin N) :
    ContDiffOn ℝ 1 (fun p : (Fin N → ℝ) × (Fin N → E) ↦ cellMoment f p.1 p.2 i)
      (posMassConfigs f N) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_posMassConfigs hf N)]
  refine ⟨fun p hp ↦ (hasFDerivAt_cellMoment hf hp i).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_cellMomentDerivCLM hf N i).congr fun p hp ↦
    (hasFDerivAt_cellMoment hf hp i).fderiv

omit [Nontrivial E] in
/-- The cell barycenter map `(c, y) ↦ cellBarycenter f c y i` is `C^1` on `posMassConfigs f N`. -/
theorem contDiffOn_cellBarycenter {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) (N : ℕ)
    (i : Fin N) :
    ContDiffOn ℝ 1 (fun p : (Fin N → ℝ) × (Fin N → E) ↦ cellBarycenter f p.1 p.2 i)
      (posMassConfigs f N) := by
  have hinv : ContDiffOn ℝ 1 (fun p : (Fin N → ℝ) × (Fin N → E) ↦ (cellMass f p.1 p.2 i)⁻¹)
      (posMassConfigs f N) :=
    (contDiffOn_cellMass hf N i).inv fun p hp ↦ ((mem_posMassConfigs_iff.mp hp).2 i).ne'
  refine (hinv.smul (contDiffOn_cellMoment hf N i)).congr fun p hp ↦ ?_
  rw [cellBarycenter_of_cellMass_ne_zero ((mem_posMassConfigs_iff.mp hp).2 i).ne']
  rfl

/-! ### Intercept Jacobian Structure on $\Omega_N$ -/

/-- The zero-sum codimension-one subspace $\{z \in \mathbb{R}^N \mid \sum_i z_i = 0\}$. -/
def zeroSumSubspace (N : ℕ) : Submodule ℝ (Fin N → ℝ) where
  carrier := {z | ∑ i : Fin N, z i = 0}
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    linarith
  zero_mem' := by simp
  smul_mem' a x hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [hx, mul_zero]

/-- Membership characterization for `zeroSumSubspace`. -/
@[simp]
theorem mem_zeroSumSubspace_iff {N : ℕ} {z : Fin N → ℝ} :
    z ∈ zeroSumSubspace N ↔ ∑ i : Fin N, z i = 0 :=
  Iff.rfl

/-- The intercept Jacobian linear map `G : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)` at `(c, y)`,
defined coordinatewise by `G q i = cellMassDerivCLM f c y i (q, 0)`. -/
noncomputable def cellMassInterceptJacobian (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun q i := cellMassDerivCLM f c y i (q, 0)
  map_add' q₁ q₂ := by
    ext i
    have : (q₁ + q₂, (0 : Fin N → E)) = (q₁, 0) + (q₂, 0) := by ext <;> simp
    rw [this, map_add, Pi.add_apply]
  map_smul' a q := by
    ext i
    have : (a • q, (0 : Fin N → E)) = a • (q, 0) := by ext <;> simp
    rw [this, map_smul, Pi.smul_apply, RingHom.id_apply]

omit [Nontrivial E] in
/-- Explicit facet-integral formula for `cellMassInterceptJacobian f c y q i`. -/
theorem cellMassInterceptJacobian_apply {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ}
    (c : Fin N → ℝ) {y : Fin N → E} (hy : y ∈ distinctSites N E) (q : Fin N → ℝ) (i : Fin N) :
    cellMassInterceptJacobian f c y q i =
      ∑ j ∈ Finset.univ.erase i,
        (∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
          f x / ‖y i - y j‖ ∂μHE[Module.finrank ℝ E - 1]) * (q i - q j) := by
  change cellMassDerivCLM f c y i (q, 0) = _
  rw [cellMassDerivCLM_apply hf c hy i (q, 0)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hyij : y i ≠ y j := (mem_distinctSites_iff.mp hy).ne hji.symm
  have h0 : IntegrableOn (fun x : E ↦ f x / ‖y i - y j‖)
      (affinePowerCell c y i ∩ affinePowerCell c y j) μHE[Module.finrank ℝ E - 1] := by
    refine ((integrableOn_facet_norm_pow_mul hf c hyij 0).const_mul ‖y i - y j‖⁻¹).congr
      (Eventually.of_forall fun x ↦ ?_)
    simp [div_eq_mul_inv, mul_comm]
  rw [mul_comm, ← integral_const_mul]
  refine setIntegral_congr_fun ((isClosed_affinePowerCell c y i).measurableSet.inter
    (isClosed_affinePowerCell c y j).measurableSet) fun x _ ↦ ?_
  simp only [Pi.zero_apply, sub_zero, inner_zero_right, add_zero]
  ring

omit [Nontrivial E] in
/-- `cellMassInterceptJacobian f c y` agrees with the partial Fréchet derivative in `c` on
`posMassConfigs f N`. -/
theorem cellMassInterceptJacobian_eq_fderiv {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} {c : Fin N → ℝ} {y : Fin N → E} (hcy : (c, y) ∈ posMassConfigs f N)
    (q : Fin N → ℝ) (i : Fin N) :
    cellMassInterceptJacobian f c y q i =
      fderiv ℝ (fun p : (Fin N → ℝ) × (Fin N → E) ↦ cellMass f p.1 p.2 i) (c, y) (q, 0) := by
  change cellMassDerivCLM f c y i (q, 0) = _
  rw [(hasFDerivAt_cellMass hf hcy i).fderiv]

/-- Conductance weight `g_{ij}` integrating `f x / ‖y i - y j‖` on `P_i ∩ P_j`. -/
private noncomputable def facetConductance (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E)
    (i j : Fin N) : ℝ :=
  ∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
    f x / ‖y i - y j‖ ∂μHE[Module.finrank ℝ E - 1]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma facetConductance_symm (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E)
    (i j : Fin N) : facetConductance f c y i j = facetConductance f c y j i := by
  dsimp [facetConductance]
  rw [Set.inter_comm]
  congr 1; ext x; rw [norm_sub_rev]

omit [Nontrivial E] in
private lemma facetConductance_nonneg {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ}
    (c : Fin N → ℝ) (y : Fin N → E) (i j : Fin N) :
    0 ≤ facetConductance f c y i j :=
  setIntegral_nonneg
    ((isClosed_affinePowerCell c y i).measurableSet.inter
      (isClosed_affinePowerCell c y j).measurableSet)
    fun x _ ↦ div_nonneg (hf.nonneg x) (norm_nonneg _)

omit [Nontrivial E] in
/-- Symmetry of the intercept Jacobian: `∑ i, p i * G q i = ∑ i, q i * G p i`. -/
theorem cellMassInterceptJacobian_symmetric {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} (c : Fin N → ℝ) {y : Fin N → E} (hy : y ∈ distinctSites N E) (p q : Fin N → ℝ) :
    ∑ i : Fin N, p i * cellMassInterceptJacobian f c y q i =
      ∑ i : Fin N, q i * cellMassInterceptJacobian f c y p i := by
  have hsum_erase : ∀ (i : Fin N) (g : Fin N → ℝ),
      (∑ j : Fin N, if i = j then (0 : ℝ) else g j) = ∑ j ∈ Finset.univ.erase i, g j :=
    fun i g ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then (0 : ℝ) else g j)
        (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  have hbilin : ∀ u v : Fin N → ℝ,
      ∑ i : Fin N, u i * cellMassInterceptJacobian f c y v i =
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          facetConductance f c y i j * (u i - u j) * (v i - v j) := fun u v ↦ by
    have hexpand : ∀ u v : Fin N → ℝ,
        ∑ i : Fin N, u i * cellMassInterceptJacobian f c y v i =
          ∑ i : Fin N, ∑ j : Fin N,
            if i = j then 0 else facetConductance f c y i j * u i * (v i - v j) := fun u v ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cellMassInterceptJacobian_apply hf c hy v i, Finset.mul_sum, hsum_erase]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [facetConductance]; ring
    have hswap : (∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else facetConductance f c y i j * u i * (v i - v j)) =
        ∑ i : Fin N, ∑ j : Fin N,
          if i = j then (0 : ℝ) else facetConductance f c y i j * (-u j) * (v i - v j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · have hji : j ≠ i := Ne.symm hij
        simp only [hji, hij, ↓reduceIte]
        rw [facetConductance_symm f c y j i]; ring
    have hsum2 : 2 * (∑ i : Fin N, u i * cellMassInterceptJacobian f c y v i) =
        ∑ i : Fin N, ∑ j : Fin N,
          if i = j then (0 : ℝ) else facetConductance f c y i j * (u i - u j) * (v i - v j) := by
      rw [two_mul, hexpand u v]
      nth_rw 2 [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]; ring
    have hrhs : (∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else facetConductance f c y i j * (u i - u j) * (v i - v j)) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          facetConductance f c y i j * (u i - u j) * (v i - v j) :=
      Finset.sum_congr rfl fun i _ ↦ hsum_erase i _
    linarith
  rw [hbilin p q, hbilin q p]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

omit [Nontrivial E] in
/-- Zero column sum of the intercept Jacobian: `∑ i, G q i = 0`. -/
theorem sum_cellMassInterceptJacobian_eq_zero {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} (c : Fin N → ℝ) {y : Fin N → E} (hy : y ∈ distinctSites N E) (q : Fin N → ℝ) :
    ∑ i : Fin N, cellMassInterceptJacobian f c y q i = 0 := by
  have hsym := cellMassInterceptJacobian_symmetric hf c hy (fun _ ↦ 1) q
  have hconst : cellMassInterceptJacobian f c y (fun _ ↦ 1) = 0 := by
    ext i
    rw [cellMassInterceptJacobian_apply hf c hy (fun _ ↦ 1) i]
    simp
  simp only [one_mul, hconst, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hsym
  exact hsym

omit [Nontrivial E] in
/-- Parallel-projection graph connectivity for positive-mass Laguerre partitions: for any
nontrivial bipartition `A ⊔ B = Fin N`, there exist `i ∈ A` and `j ∈ B` whose shared facet
`P_i ∩ P_j` has positive `μHE[d - 1]`-measure (hence positive conductance `g_{ij} > 0`). -/
private lemma exists_pos_facetConductance_across_cut {f : E → ℝ}
    (hf : IsSubgaussianPositiveDensity f) {N : ℕ} {c : Fin N → ℝ} {y : Fin N → E}
    (hcy : (c, y) ∈ posMassConfigs f N) {A B : Finset (Fin N)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    (hcover : ∀ k : Fin N, k ∈ A ∨ k ∈ B) :
    ∃ i ∈ A, ∃ j ∈ B, 0 < facetConductance f c y i j := by
  have ⟨hy_mem, hpos_mass⟩ := mem_posMassConfigs_iff.mp hcy
  have hy_inj : Function.Injective y := mem_distinctSites_iff.mp hy_mem
  obtain ⟨i₀, hi₀⟩ := hA
  obtain ⟨j₀, hj₀⟩ := hB
  have hi₀j₀ : i₀ ≠ j₀ := fun h ↦ Finset.disjoint_left.mp hdisj hi₀ (h ▸ hj₀)
  obtain ⟨a, ha⟩ :=
    (cellMass_pos_iff_nonempty_openAffinePowerCell hf c hy_mem i₀).mp (hpos_mass i₀)
  obtain ⟨b, hb⟩ :=
    (cellMass_pos_iff_nonempty_openAffinePowerCell hf c hy_mem j₀).mp (hpos_mass j₀)
  have hab_ne : b - a ≠ 0 := by
    intro h0
    have heq : b = a := sub_eq_zero.mp h0
    exact Set.disjoint_left.mp (disjoint_openAffinePowerCell c y hi₀j₀) ha (heq ▸ hb)
  have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr hab_ne
  let u : E := ‖b - a‖⁻¹ • (b - a)
  have hu : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hba_pos.le),
      inv_mul_cancel₀ hba_pos.ne']
  let UA : Set E := ⋃ i ∈ A, affinePowerCell c y i
  let UB : Set E := ⋃ j ∈ B, affinePowerCell c y j
  have hUA_closed : IsClosed UA :=
    isClosed_biUnion_finset fun i _ ↦ isClosed_affinePowerCell c y i
  have hUB_closed : IsClosed UB :=
    isClosed_biUnion_finset fun j _ ↦ isClosed_affinePowerCell c y j
  have hcover_E : ∀ x : E, x ∈ UA ∨ x ∈ UB := fun x ↦ by
    have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos i₀)⟩
    have hx : x ∈ ⋃ k : Fin N, affinePowerCell c y k := by
      rw [iUnion_affinePowerCell c y]; trivial
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    rcases hcover k with hkA | hkB
    · exact Or.inl (Set.mem_biUnion hkA hk)
    · exact Or.inr (Set.mem_biUnion hkB hk)
  have ha_not_UB : a ∉ UB := by
    intro h
    obtain ⟨j, hjB, hj⟩ := Set.mem_iUnion₂.mp h
    have hne : j ≠ i₀ := fun heq ↦ Finset.disjoint_left.mp hdisj hi₀ (heq ▸ hjB)
    have hlt := mem_openAffinePowerCell_iff.mp ha j hne
    have hle := mem_affinePowerCell_iff.mp hj i₀
    linarith
  have hb_not_UA : b ∉ UA := by
    intro h
    obtain ⟨i, hiA, hi⟩ := Set.mem_iUnion₂.mp h
    have hne : i ≠ j₀ := fun heq ↦ Finset.disjoint_left.mp hdisj hiA (heq ▸ hj₀)
    have hlt := mem_openAffinePowerCell_iff.mp hb i hne
    have hle := mem_affinePowerCell_iff.mp hi j₀
    linarith
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp hUB_closed.isOpen_compl a ha_not_UB
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.isOpen_iff.mp hUA_closed.isOpen_compl b hb_not_UA
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  -- Parallel-lines connectedness: for every `z ∈ ball (0 : (ℝ ∙ u)ᗮ) r`,
  -- there is `t ∈ [0, ‖b - a‖]` such that `a + z + t • u ∈ UA ∩ UB`:
  let π : E → (ℝ ∙ u)ᗮ := fun x ↦ (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (x - a)
  have hπ_lip : LipschitzWith 1 π := by
    have hsub_lip : LipschitzWith 1 (fun x : E ↦ x - a) :=
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by simp [dist_eq_norm]
    have hcomp := ((ℝ ∙ u)ᗮ.lipschitzWith_orthogonalProjectionOnto).comp hsub_lip
    rw [one_mul] at hcomp
    exact hcomp
  have hball_sub : Metric.ball (0 : (ℝ ∙ u)ᗮ) r ⊆ π '' (UA ∩ UB) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzn : ‖(z : E)‖ < r := hz
    let γ : ℝ → E := fun t ↦ a + (z : E) + t • u
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    let SA : Set ℝ := γ ⁻¹' UA
    let SB : Set ℝ := γ ⁻¹' UB
    have h0_not_SB : (0 : ℝ) ∉ SB := fun h0B ↦ by
      have hnotB : γ 0 ∉ UB := by
        apply hr₁_ball
        rw [Metric.mem_ball, dist_eq_norm]
        dsimp [γ]; simp only [zero_smul, add_zero, add_sub_cancel_left]
        exact lt_of_lt_of_le hzn (min_le_left _ _)
      exact hnotB h0B
    have hL_not_SA : ‖b - a‖ ∉ SA := fun hLA ↦ by
      have hγL : γ ‖b - a‖ = b + (z : E) := by
        dsimp [γ, u]; rw [smul_smul, mul_inv_cancel₀ hba_pos.ne', one_smul]; abel
      have hnotA : γ ‖b - a‖ ∉ UA := by
        apply hr₂_ball
        rw [Metric.mem_ball, dist_eq_norm, hγL, add_sub_cancel_left]
        exact lt_of_lt_of_le hzn (min_le_right _ _)
      exact hnotA hLA
    have hnonempty : (Icc (0 : ℝ) ‖b - a‖ ∩ (SA ∩ SB)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hconn := isPreconnected_iff_subset_of_disjoint_closed.mp
        (isConnected_Icc hba_pos.le).isPreconnected
      have hsub_union : Icc (0 : ℝ) ‖b - a‖ ⊆ SA ∪ SB := fun t _ ↦ hcover_E (γ t)
      rcases hconn SA SB (hUA_closed.preimage hγ_cont) (hUB_closed.preimage hγ_cont)
          hsub_union hemp with hsubA | hsubB
      · exact hL_not_SA (hsubA ⟨hba_pos.le, le_rfl⟩)
      · exact h0_not_SB (hsubB ⟨le_rfl, hba_pos.le⟩)
    obtain ⟨t, _, htA, htB⟩ := hnonempty
    refine ⟨γ t, ⟨htA, htB⟩, ?_⟩
    dsimp [π, γ]
    have hdiff : a + (z : E) + t • u - a = (z : E) + t • u := by abel
    rw [hdiff, map_add, map_smul]
    have hz_proj : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (z : E) = z :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z
    have hu_proj : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto u = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact Submodule.mem_span_singleton_self u
    rw [hz_proj, hu_proj, smul_zero, add_zero]
  -- Measure lower bound via `LipschitzWith.hausdorffMeasure_image_le`:
  have hfinrank_orth : Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    have hspan : Module.finrank ℝ (ℝ ∙ u) = 1 :=
      finrank_span_singleton (show u ≠ 0 by intro h0; simp [h0] at hu)
    omega
  have hball_pos : 0 < μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Metric.ball (0 : (ℝ ∙ u)ᗮ) r) := by
    have hvol_pos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : (ℝ ∙ u)ᗮ) r) :=
      Metric.measure_ball_pos volume (0 : (ℝ ∙ u)ᗮ) hr_pos
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hfinrank_orth] at hvol_pos
    by_contra hle
    have h0 : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Metric.ball (0 : (ℝ ∙ u)ᗮ) r) = 0 :=
      le_antisymm (not_lt.mp hle) zero_le
    rw [← MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff] at h0
    exact hvol_pos.ne' h0
  have hUAUB_pos : 0 < μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (UA ∩ UB) := by
    have hlip_le := hπ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (Module.finrank ℝ E - 1))
      (UA ∩ UB)
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hlip_le
    exact lt_of_lt_of_le hball_pos ((measure_mono hball_sub).trans hlip_le)
  have hUAUB_eq : UA ∩ UB = ⋃ i ∈ A, ⋃ j ∈ B, (affinePowerCell c y i ∩ affinePowerCell c y j) := by
    ext x
    simp only [UA, UB, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i, hiA, hxi⟩, ⟨j, hjB, hxj⟩⟩
      exact ⟨i, hiA, j, hjB, hxi, hxj⟩
    · rintro ⟨i, hiA, j, hjB, hxi, hxj⟩
      exact ⟨⟨i, hiA, hxi⟩, ⟨j, hjB, hxj⟩⟩
  -- Hence some pair `i ∈ A, j ∈ B` has `μHE[d - 1](P_i ∩ P_j) > 0`:
  have hex_pair : ∃ i ∈ A, ∃ j ∈ B,
      0 < μHE[Module.finrank ℝ E - 1] (affinePowerCell c y i ∩ affinePowerCell c y j) := by
    by_contra hnone
    push Not at hnone
    have hzero : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (UA ∩ UB) = 0 := by
      rw [hUAUB_eq]
      refine measure_biUnion_null_iff A.countable_toSet |>.mpr fun i hiA ↦ ?_
      refine measure_biUnion_null_iff B.countable_toSet |>.mpr fun j hjB ↦ ?_
      rw [← MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff]
      exact le_antisymm (hnone i hiA j hjB) zero_le
    exact hUAUB_pos.ne' hzero
  obtain ⟨i, hiA, j, hjB, hmeas_pos⟩ := hex_pair
  refine ⟨i, hiA, j, hjB, ?_⟩
  have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj hiA (h ▸ hjB)
  have hyij : y i ≠ y j := hy_inj.ne hij
  have hnorm_pos : 0 < ‖y i - y j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyij)
  have hint : IntegrableOn (fun x : E ↦ f x / ‖y i - y j‖)
      (affinePowerCell c y i ∩ affinePowerCell c y j) μHE[Module.finrank ℝ E - 1] := by
    refine ((integrableOn_facet_norm_pow_mul hf c hyij 0).const_mul ‖y i - y j‖⁻¹).congr
      (Eventually.of_forall fun x ↦ ?_)
    simp [div_eq_mul_inv, mul_comm]
  exact setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x ↦ div_nonneg (hf.nonneg x) (norm_nonneg _)) hint |>.mpr (by
      have hsupp : Function.support (fun x : E ↦ f x / ‖y i - y j‖) = Set.univ := by
        ext x
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact div_ne_zero (hf.pos x).ne' hnorm_pos.ne'
      rw [hsupp, Set.univ_inter]
      exact hmeas_pos)

omit [Nontrivial E] in
/-- Exact kernel characterization of the intercept Jacobian on `posMassConfigs f N`:
`ker G = span {(1, ..., 1)}`. -/
theorem ker_cellMassInterceptJacobian {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} [NeZero N] {c : Fin N → ℝ} {y : Fin N → E} (hcy : (c, y) ∈ posMassConfigs f N) :
    LinearMap.ker (cellMassInterceptJacobian f c y) = ℝ ∙ (fun _ : Fin N ↦ (1 : ℝ)) := by
  have hy_mem := (mem_posMassConfigs_iff.mp hcy).1
  have hsum_erase : ∀ (i : Fin N) (g : Fin N → ℝ),
      (∑ j : Fin N, if i = j then (0 : ℝ) else g j) = ∑ j ∈ Finset.univ.erase i, g j :=
    fun i g ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then (0 : ℝ) else g j)
        (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  ext q
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hGq
    -- Quadratic form `∑ i, q i * G q i = (1/2) * ∑ i, ∑ j ≠ i, g_{ij} * (q i - q j)^2 = 0`:
    have hquad : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        facetConductance f c y i j * (q i - q j) ^ 2 = 0 := by
      have h0 : ∑ i : Fin N, q i * cellMassInterceptJacobian f c y q i = 0 := by
        simp [hGq]
      have hexp : 2 * (∑ i : Fin N, q i * cellMassInterceptJacobian f c y q i) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            facetConductance f c y i j * (q i - q j) ^ 2 := by
        have hstep1 : ∑ i : Fin N, q i * cellMassInterceptJacobian f c y q i =
            ∑ i : Fin N, ∑ j : Fin N,
              if i = j then (0 : ℝ) else facetConductance f c y i j * q i * (q i - q j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [cellMassInterceptJacobian_apply hf c hy_mem q i, Finset.mul_sum, hsum_erase]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [facetConductance]; ring
        have hswap : (∑ i : Fin N, ∑ j : Fin N,
            if i = j then (0 : ℝ) else facetConductance f c y i j * q i * (q i - q j)) =
            ∑ i : Fin N, ∑ j : Fin N,
              if i = j then (0 : ℝ) else facetConductance f c y i j * (-q j) * (q i - q j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp [hij]
          · have hji : j ≠ i := Ne.symm hij
            simp only [hji, hij, ↓reduceIte]
            rw [facetConductance_symm f c y j i]; ring
        rw [two_mul, hstep1]
        nth_rw 2 [hswap]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← hsum_erase i]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]; ring
      linarith
    have hpair_eq : ∀ i j : Fin N, i ≠ j → 0 < facetConductance f c y i j → q i = q j := by
      intro i j hij hpos
      have houter := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦
          mul_nonneg (facetConductance_nonneg hf c y a b) (sq_nonneg _)).mp
        hquad i (Finset.mem_univ i)
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (facetConductance_nonneg hf c y i b) (sq_nonneg _)).mp
        houter j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      have hsq0 : (q i - q j) ^ 2 = 0 := (mul_eq_zero.mp hinner).resolve_left hpos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    -- Show `q` is constant using `exists_pos_facetConductance_across_cut`:
    let i₀ : Fin N := 0
    refine ⟨q i₀, ?_⟩
    let A : Finset (Fin N) := Finset.univ.filter (fun k ↦ q k = q i₀)
    let B : Finset (Fin N) := Finset.univ.filter (fun k ↦ q k ≠ q i₀)
    have hB_empty : B = ∅ := by
      by_contra hne
      have hA_ne : A.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
      have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hcov : ∀ k : Fin N, k ∈ A ∨ k ∈ B := fun k ↦ by
        by_cases h : q k = q i₀
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      obtain ⟨i, hiA, j, hjB, hpos⟩ :=
        exists_pos_facetConductance_across_cut hf hcy hA_ne hB_ne hdisj hcov
      have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj hiA (h ▸ hjB)
      have hqi := (Finset.mem_filter.mp hiA).2
      have hqj := (Finset.mem_filter.mp hjB).2
      exact hqj ((hpair_eq i j hij hpos).symm.trans hqi)
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    by_contra hne
    have hkB : k ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hne⟩
    rw [hB_empty] at hkB
    exact Finset.notMem_empty k hkB
  · rintro ⟨a, rfl⟩
    ext i
    rw [cellMassInterceptJacobian_apply hf c hy_mem _ i]
    simp

omit [Nontrivial E] in
/-- Exact range characterization of the intercept Jacobian on `posMassConfigs f N`:
`range G = zeroSumSubspace N = {z | ∑ i, z i = 0}`. -/
theorem range_cellMassInterceptJacobian {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} [NeZero N] {c : Fin N → ℝ} {y : Fin N → E} (hcy : (c, y) ∈ posMassConfigs f N) :
    LinearMap.range (cellMassInterceptJacobian f c y) = zeroSumSubspace N := by
  have hy_mem := (mem_posMassConfigs_iff.mp hcy).1
  have hle : LinearMap.range (cellMassInterceptJacobian f c y) ≤ zeroSumSubspace N := by
    rintro _ ⟨q, rfl⟩
    exact sum_cellMassInterceptJacobian_eq_zero hf c hy_mem q
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hrk := (cellMassInterceptJacobian f c y).finrank_range_add_finrank_ker
  have hker : Module.finrank ℝ (LinearMap.ker (cellMassInterceptJacobian f c y)) = 1 := by
    rw [ker_cellMassInterceptJacobian hf hcy]
    refine finrank_span_singleton fun h0 ↦ ?_
    have := congrFun h0 (0 : Fin N)
    simp at this
  let sumLin : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i : Fin N, LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i
  have hsum_ker : zeroSumSubspace N = LinearMap.ker sumLin := by
    ext z
    simp [sumLin, mem_zeroSumSubspace_iff, LinearMap.mem_ker, LinearMap.sum_apply]
  have hsum_surj : Function.Surjective sumLin := by
    intro a
    refine ⟨Pi.single (0 : Fin N) a, ?_⟩
    simp [sumLin]
  have hsum_rk := sumLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsum_surj, finrank_top, Module.finrank_self, ← hsum_ker] at hsum_rk
  have hfin_tot : Module.finrank ℝ (Fin N → ℝ) = N := by simp
  omega

end MeasureTheory
