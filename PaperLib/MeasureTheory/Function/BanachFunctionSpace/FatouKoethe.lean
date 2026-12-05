module

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Solid

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.LpSeminorm.AeEq

/-!
# Sequential Fatou Property, Köthe Duality, Lorentz–Luxemburg Theorem, and Ball Banach Spaces

This module develops the sequential Fatou property, Köthe (`α`-)duality with Closed-Graph
automatic continuity, the Lorentz–Luxemburg Köthe biduality theorem, and metric ball Banach
function spaces over `ℝ` or `ℂ` (`[RCLike 𝕜]`):

* `PaperLib.MeasureTheory.HasSequentialFatouProperty`: sequential monotone Fatou convergence in
  norm, instantiated on `Lp 𝕜 p μ` (`1 ≤ p ≤ ∞`) and `WeightedLpOne 𝕜 μ w`, together with the norm
  Fatou lower-limit lemma `PaperLib.MeasureTheory.HasSequentialFatouProperty.exists_liminf_le` on
  solid BF-spaces.
* `PaperLib.MeasureTheory.MemKoetheDual`, `PaperLib.MeasureTheory.koetheMulCLM`, and
  `PaperLib.MeasureTheory.KoetheDual`: the Köthe dual of a solid BF-space on a second-countable
  locally compact Hausdorff Borel space, automatic continuity of multiplication `f ↦ h * ι f` into
  `Lp 𝕜 1 μ` via the Closed Graph Theorem, Banach space completeness, solid BF-space structure, and
  unconditional Fatou saturation (`PaperLib.MeasureTheory.hasSequentialFatouProperty_koetheDual`).
* `PaperLib.MeasureTheory.evalKoetheBidualCLM`,
  `PaperLib.MeasureTheory.hasSequentialFatouProperty_iff_bijective_isometry_evalKoetheBidualCLM`,
  and `PaperLib.MeasureTheory.koetheBidualEquiv`: canonical norm-nonincreasing evaluation into the
  Köthe bidual and the **Lorentz–Luxemburg theorem** characterizing `HasSequentialFatouProperty` by
  isometric coincidence with the Köthe bidual.
* `PaperLib.MeasureTheory.IsBallBanachFunctionSpace`: ball Banach function spaces on pseudometric
  measure spaces, instantiated on proper Borel spaces for solid BF-spaces with compact indicators,
  unweighted `Lp 𝕜 p μ` (`1 ≤ p ≤ ∞`), and continuous-weight `WeightedLpOne 𝕜 μ w`.

## Main declarations

* `PaperLib.MeasureTheory.HasSequentialFatouProperty`,
  `PaperLib.MeasureTheory.hasSequentialFatouProperty_iff`,
  `PaperLib.MeasureTheory.hasSequentialFatouProperty_lp`,
  `PaperLib.MeasureTheory.hasSequentialFatouProperty_weightedLpOne`,
  `PaperLib.MeasureTheory.HasSequentialFatouProperty.exists_liminf_le`
* `PaperLib.MeasureTheory.MemKoetheDual`, `PaperLib.MeasureTheory.memKoetheDual_iff`,
  `PaperLib.MeasureTheory.koetheMulCLM`, `PaperLib.MeasureTheory.KoetheDual`,
  `PaperLib.MeasureTheory.koetheDualToAEEqFunLM`,
  `PaperLib.MeasureTheory.instIsSolidBFSpaceKoetheDual`,
  `PaperLib.MeasureTheory.hasSequentialFatouProperty_koetheDual`
* `PaperLib.MeasureTheory.evalKoetheBidualCLM`,
  `PaperLib.MeasureTheory.norm_evalKoetheBidualCLM_le`,
  `PaperLib.MeasureTheory.hasSequentialFatouProperty_iff_bijective_isometry_evalKoetheBidualCLM`,
  `PaperLib.MeasureTheory.koetheBidualEquiv`
* `PaperLib.MeasureTheory.IsBallBanachFunctionSpace`,
  `PaperLib.MeasureTheory.isBallBanachFunctionSpace_iff`,
  `PaperLib.MeasureTheory.IsSolidBFSpace.isBallBanachFunctionSpace_of_properSpace`,
  `PaperLib.MeasureTheory.instIsBallBanachFunctionSpaceLp`,
  `PaperLib.MeasureTheory.instIsBallBanachFunctionSpaceWeightedLpOne`
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Sequential Fatou Property -/

/-- A normed function space `(E, ι)` satisfies the *sequential Fatou property* if every norm-bounded
sequence `(f n)` in `E` representing `μ`-a.e. nonnegative monotone increasing real profiles `r n`
converging `μ`-a.e. to an `AEStronglyMeasurable` profile `r_lim` admits a limit vector `f_lim : E`
representing `r_lim` `μ`-a.e. with `‖f n‖ → ‖f_lim‖`. -/
def HasSequentialFatouProperty {𝕜 α E : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) : Prop :=
  ∀ ⦃f : ℕ → E⦄ ⦃r : ℕ → α → ℝ⦄ ⦃r_lim : α → ℝ⦄,
    AEStronglyMeasurable r_lim μ →
    (∀ n, (ι (f n) : α → 𝕜) =ᵐ[μ] fun x ↦ (r n x : 𝕜)) →
    (∀ᵐ x ∂μ, (∀ n, 0 ≤ r n x) ∧ Monotone (fun n ↦ r n x) ∧
      Tendsto (fun n ↦ r n x) atTop (𝓝 (r_lim x))) →
    BddAbove (Set.range fun n ↦ ‖f n‖) →
    ∃ f_lim : E, (ι f_lim : α → 𝕜) =ᵐ[μ] (fun x ↦ (r_lim x : 𝕜)) ∧
      Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 ‖f_lim‖)

theorem hasSequentialFatouProperty_def {𝕜 α E : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) :
    HasSequentialFatouProperty ι = ∀ ⦃f : ℕ → E⦄ ⦃r : ℕ → α → ℝ⦄ ⦃r_lim : α → ℝ⦄,
      AEStronglyMeasurable r_lim μ →
      (∀ n, (ι (f n) : α → 𝕜) =ᵐ[μ] fun x ↦ (r n x : 𝕜)) →
      (∀ᵐ x ∂μ, (∀ n, 0 ≤ r n x) ∧ Monotone (fun n ↦ r n x) ∧
        Tendsto (fun n ↦ r n x) atTop (𝓝 (r_lim x))) →
      BddAbove (Set.range fun n ↦ ‖f n‖) →
      ∃ f_lim : E, (ι f_lim : α → 𝕜) =ᵐ[μ] (fun x ↦ (r_lim x : 𝕜)) ∧
        Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 ‖f_lim‖) := by rfl

@[grind =]
theorem hasSequentialFatouProperty_iff {𝕜 α E : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) :
    HasSequentialFatouProperty ι ↔ ∀ ⦃f : ℕ → E⦄ ⦃r : ℕ → α → ℝ⦄ ⦃r_lim : α → ℝ⦄,
      AEStronglyMeasurable r_lim μ →
      (∀ n, (ι (f n) : α → 𝕜) =ᵐ[μ] fun x ↦ (r n x : 𝕜)) →
      (∀ᵐ x ∂μ, (∀ n, 0 ≤ r n x) ∧ Monotone (fun n ↦ r n x) ∧
        Tendsto (fun n ↦ r n x) atTop (𝓝 (r_lim x))) →
      BddAbove (Set.range fun n ↦ ‖f n‖) →
      ∃ f_lim : E, (ι f_lim : α → 𝕜) =ᵐ[μ] (fun x ↦ (r_lim x : 𝕜)) ∧
        Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 ‖f_lim‖) := by rw [hasSequentialFatouProperty_def]

section FatouInstances

variable (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- For every `1 ≤ p ≤ ∞`, `Lp 𝕜 p μ` satisfies `HasSequentialFatouProperty`. -/
theorem hasSequentialFatouProperty_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    HasSequentialFatouProperty (lpToAEEqFunLM 𝕜 μ p) := by
  intro f r r_lim hr_meas hr_eq hr_lim hbdd
  have hr_all : ∀ᵐ x ∂μ, ∀ n, (f n : α → 𝕜) x = (r n x : 𝕜) := ae_all_iff.mpr hr_eq
  have hmono_norm : Monotone (fun n ↦ ‖f n‖) := fun n m hnm ↦ by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hr_all, hr_lim] with x hfx hx
    rw [hfx n, hfx m, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (hx.1 n), abs_of_nonneg (hx.1 m)]
    exact hx.2.1 hnm
  let M : ℝ := ⨆ n, ‖f n‖
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg (f 0)) (le_ciSup hbdd 0)
  have h_tendsto_M : Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 M) := tendsto_atTop_ciSup hmono_norm hbdd
  let g_lim : α → 𝕜 := fun x ↦ (r_lim x : 𝕜)
  have hg_meas : AEStronglyMeasurable g_lim μ :=
    RCLike.continuous_ofReal.comp_aestronglyMeasurable hr_meas
  have h_ae_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (f n : α → 𝕜) x) atTop (𝓝 (g_lim x)) := by
    filter_upwards [hr_all, hr_lim] with x hfx hx
    exact ((RCLike.continuous_ofReal (K := 𝕜).continuousAt.tendsto).comp hx.2.2).congr
      fun n ↦ (hfx n).symm
  have h_fatou : eLpNorm g_lim p μ ≤ ENNReal.ofReal M := by
    calc eLpNorm g_lim p μ
        ≤ atTop.liminf (fun n ↦ eLpNorm (f n : α → 𝕜) p μ) :=
          Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ Lp.aestronglyMeasurable (f n))
            g_lim hg_meas h_ae_tendsto
      _ = atTop.liminf (fun n ↦ ENNReal.ofReal ‖f n‖) := by
          congr 1; ext n; rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (f n))]
      _ = ENNReal.ofReal M :=
          ((ENNReal.continuous_ofReal.tendsto M).comp h_tendsto_M).liminf_eq
  have hg_mem : MemLp g_lim p μ := h_fatou.trans_lt ENNReal.ofReal_lt_top
  let f_lim : Lp 𝕜 p μ := hg_mem.toLp g_lim
  have hf_le_M : ‖f_lim‖ ≤ M := by
    rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal hM_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h_fatou
  have hM_le_f : M ≤ ‖f_lim‖ := ciSup_le fun n ↦ by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hr_all, hr_lim, hg_mem.coeFn_toLp] with x hfx hx hgx
    have hr_lim_ge : r n x ≤ r_lim x :=
      ge_of_tendsto hx.2.2 (eventually_atTop.mpr ⟨n, fun m hnm ↦ hx.2.1 hnm⟩)
    rw [hfx n, hgx, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (hx.1 n), abs_of_nonneg (le_trans (hx.1 n) hr_lim_ge)]
    exact hr_lim_ge
  have h_eq_M : ‖f_lim‖ = M := le_antisymm hf_le_M hM_le_f
  exact ⟨f_lim, hg_mem.coeFn_toLp, h_eq_M ▸ h_tendsto_M⟩

/-- For any measurable strictly positive weight `w : α → ℝ`, `WeightedLpOne 𝕜 μ w` satisfies
`HasSequentialFatouProperty`. -/
theorem hasSequentialFatouProperty_weightedLpOne {w : α → ℝ} (hw_meas : Measurable w)
    (hw_pos : ∀ x, 0 < w x) :
    HasSequentialFatouProperty (weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos) := by
  intro f r r_lim hr_meas hr_eq hr_lim hbdd
  let ν : Measure α := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous μ _
  have hqmp := quasiMeasurePreserving_id_withDensity μ hw_meas hw_pos
  have hr_eq_ν : ∀ n, ((f n).toLp : α → 𝕜) =ᵐ[ν] fun x ↦ (r n x : 𝕜) := fun n ↦
    hνμ.ae_eq <| (coeFn_weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos (f n)).symm.trans (hr_eq n)
  obtain ⟨g_lim, hg_ae_ν, hg_norm⟩ :=
    hasSequentialFatouProperty_lp 𝕜 ν 1 (hr_meas.mono_ac hνμ) hr_eq_ν (hνμ.ae_le hr_lim) hbdd
  refine ⟨⟨g_lim⟩, ?_, hg_norm⟩
  refine (coeFn_weightedLpOneToAEEqFunLM 𝕜 μ hw_meas hw_pos ⟨g_lim⟩).trans ?_
  change (g_lim : α → 𝕜) =ᵐ[μ] fun x ↦ (r_lim x : 𝕜)
  simpa only [Function.comp_id, coeFn_lpToAEEqFunLM] using hqmp.ae_eq_comp hg_ae_ν

end FatouInstances

/-! ### Norm Fatou Lower-Limit Lemma on Solid BF-Spaces -/

section SolidBFFatouLiminf

variable {𝕜 α E : Type*} [RCLike 𝕜] [TopologicalSpace α] [LocallyCompactSpace α]
  [SigmaCompactSpace α] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **Norm Fatou lemma for pointwise lower limits** in a solid BF-space satisfying
`HasSequentialFatouProperty` on a `σ`-compact locally compact space: for any sequence `(g n)` in
`E` with `‖g n‖ ≤ M` and nonnegative measurable representatives `w n =ᵐ[μ] ‖ι (g n)‖`, the
monotone sequence of tail infima `z k x = ⨅ m, w (k + m) x` converges `μ`-a.e. to a finite limit
represented in `E` with norm at most `M`. -/
theorem HasSequentialFatouProperty.exists_liminf_le (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    (hFatou : HasSequentialFatouProperty ι) {g : ℕ → E} {M : ℝ} (hM : ∀ n, ‖g n‖ ≤ M)
    {w : ℕ → α → ℝ} (hw_meas : ∀ n, Measurable (w n)) (hw_nonneg : ∀ n x, 0 ≤ w n x)
    (hw_ae : ∀ n, w n =ᵐ[μ] fun x ↦ ‖(ι (g n)) x‖) :
    ∃ (z_lim : α → ℝ) (g_lim : E),
      Measurable z_lim ∧
      (∀ᵐ x ∂μ, Tendsto (fun k ↦ ⨅ m : ℕ, w (k + m) x) atTop (𝓝 (z_lim x))) ∧
      (ι g_lim : α → 𝕜) =ᵐ[μ] (fun x ↦ (z_lim x : 𝕜)) ∧
      ‖g_lim‖ ≤ M := by
  let z : ℕ → α → ℝ := fun k x ↦ ⨅ m : ℕ, w (k + m) x
  have hz_meas (k : ℕ) : Measurable (z k) := Measurable.iInf fun m ↦ hw_meas (k + m)
  have hz_bdd (k : ℕ) (x : α) : BddBelow (Set.range fun m : ℕ ↦ w (k + m) x) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact hw_nonneg (k + m) x⟩
  have hz_nonneg (k : ℕ) (x : α) : 0 ≤ z k x := le_ciInf fun m ↦ hw_nonneg (k + m) x
  have hz_le_w (k : ℕ) (x : α) : z k x ≤ w k x := by
    simpa only [add_zero] using ciInf_le (hz_bdd k x) 0
  have hz_mono (x : α) : Monotone (fun k ↦ z k x) := fun k₁ k₂ hk ↦
    le_ciInf fun m ↦ by
      have heq : k₂ + m = k₁ + (k₂ - k₁ + m) := by omega
      rw [heq]; exact ciInf_le (hz_bdd k₁ x) (k₂ - k₁ + m)
  have hz_aesm (k : ℕ) : AEStronglyMeasurable (fun x ↦ (z k x : 𝕜)) μ :=
    RCLike.continuous_ofReal.comp_aestronglyMeasurable (hz_meas k).aestronglyMeasurable
  let z_cls (k : ℕ) : α →ₘ[μ] 𝕜 := AEEqFun.mk (fun x ↦ (z k x : 𝕜)) (hz_aesm k)
  have hzk_dom (k : ℕ) : ∀ᵐ x ∂μ, ‖(z_cls k) x‖ ≤ ‖(ι (g k)) x‖ := by
    filter_upwards [AEEqFun.coeFn_mk (fun x ↦ (z k x : 𝕜)) (hz_aesm k), hw_ae k] with x hx hwk
    rw [hx, RCLike.norm_ofReal, abs_of_nonneg (hz_nonneg k x), ← hwk]
    exact hz_le_w k x
  let q : ℕ → E := fun k ↦ IsSolidBFSpace.lift (ι := ι) (g k) (z_cls k) (hzk_dom k)
  have hq_ae (k : ℕ) : (ι (q k) : α → 𝕜) =ᵐ[μ] fun x ↦ (z k x : 𝕜) := by
    rw [IsSolidBFSpace.apply_lift]; exact AEEqFun.coeFn_mk _ _
  have hq_norm (k : ℕ) : ‖q k‖ ≤ M := (IsSolidBFSpace.norm_lift_le _ _ _).trans (hM k)
  let z_enn : α → ℝ≥0∞ := fun x ↦ ⨆ k : ℕ, ENNReal.ofReal (z k x)
  have hz_enn_meas : Measurable z_enn := Measurable.iSup fun k ↦ (hz_meas k).ennreal_ofReal
  let Kx : CompactExhaustion α := CompactExhaustion.choice α
  have hz_enn_lt_top_K (m : ℕ) : ∀ᵐ x ∂μ.restrict (Kx m), z_enn x < ∞ := by
    obtain ⟨C, hC, hbound⟩ := IsBFSpace.compact_l1_bound (ι := ι) (Kx.isCompact m)
    have hl_le (k : ℕ) : ∫⁻ x in Kx m, ENNReal.ofReal (z k x) ∂μ ≤ ENNReal.ofReal (C * M) := by
      have hqi : Integrable (ι (q k)) (μ.restrict (Kx m)) :=
        IsBFSpace.integrableOn_isCompact ι (q k) (Kx.isCompact m)
      have heq : ∫⁻ x in Kx m, ENNReal.ofReal (z k x) ∂μ = ∫⁻ x in Kx m, ‖(ι (q k)) x‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (hq_ae k)] with x hx
        rw [← ofReal_norm, hx, RCLike.norm_ofReal, abs_of_nonneg (hz_nonneg k x)]
      rw [heq, ← ENNReal.ofReal_toReal hqi.2.ne,
        ← integral_norm_eq_lintegral_eNorm hqi.aestronglyMeasurable]
      exact ENNReal.ofReal_le_ofReal <|
        (hbound (q k)).trans (mul_le_mul_of_nonneg_left (hq_norm k) hC.le)
    have hmct : ∫⁻ x in Kx m, z_enn x ∂μ =
        ⨆ k : ℕ, ∫⁻ x in Kx m, ENNReal.ofReal (z k x) ∂μ :=
      lintegral_iSup (fun k ↦ (hz_meas k).ennreal_ofReal)
        (fun _ _ hk x ↦ ENNReal.ofReal_le_ofReal (hz_mono x hk))
    refine ae_lt_top hz_enn_meas ?_
    rw [hmct]; exact ((iSup_le hl_le).trans_lt ENNReal.ofReal_lt_top).ne
  have hz_enn_lt_top : ∀ᵐ x ∂μ, z_enn x < ∞ := by
    have huniv : μ = μ.restrict (⋃ m, Kx m) := by rw [Kx.iUnion_eq, Measure.restrict_univ]
    rw [huniv, ae_restrict_iUnion_iff]; exact hz_enn_lt_top_K
  let z_lim : α → ℝ := fun x ↦ (z_enn x).toReal
  have hz_lim_meas : Measurable z_lim := hz_enn_meas.ennreal_toReal
  have hz_tendsto : ∀ᵐ x ∂μ, Tendsto (fun k ↦ z k x) atTop (𝓝 (z_lim x)) := by
    filter_upwards [hz_enn_lt_top] with x hx
    have h1 : Tendsto (fun k ↦ ENNReal.ofReal (z k x)) atTop (𝓝 (z_enn x)) :=
      tendsto_atTop_iSup fun _ _ hk ↦ ENNReal.ofReal_le_ofReal (hz_mono x hk)
    exact ((ENNReal.continuousAt_toReal hx.ne).tendsto.comp h1).congr
      fun k ↦ ENNReal.toReal_ofReal (hz_nonneg k x)
  obtain ⟨g_lim, hg_ae, hg_tendsto⟩ := hFatou hz_lim_meas.aestronglyMeasurable hq_ae
    (hz_tendsto.mono fun x hx ↦ ⟨fun k ↦ hz_nonneg k x, hz_mono x, hx⟩)
    ⟨M, by rintro _ ⟨k, rfl⟩; exact hq_norm k⟩
  exact ⟨z_lim, g_lim, hz_lim_meas, hz_tendsto, hg_ae, le_of_tendsto' hg_tendsto hq_norm⟩

end SolidBFFatouLiminf

/-! ### Köthe Dual (`α`-Dual) Carrier and Algebraic Structure -/

section KoetheDualCarrier

variable {𝕜 α E : Type*} [RCLike 𝕜] [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Membership in the *Köthe dual* (or *`α`-dual* / *associate space*) of `(E, ι)`: `h` is locally
`μ`-integrable and `x ↦ h x * (ι f) x` is globally `μ`-integrable for every `f : E`. -/
@[expose] def MemKoetheDual (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) (h : α →ₘ[μ] 𝕜) : Prop :=
  LocallyIntegrable h μ ∧ ∀ f : E, Integrable (fun x ↦ h x * (ι f) x) μ

theorem memKoetheDual_def (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) (h : α →ₘ[μ] 𝕜) :
    MemKoetheDual ι h = (LocallyIntegrable h μ ∧ ∀ f : E, Integrable (fun x ↦ h x * (ι f) x) μ) :=
  rfl

@[grind =]
theorem memKoetheDual_iff (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) (h : α →ₘ[μ] 𝕜) :
    MemKoetheDual ι h ↔ LocallyIntegrable h μ ∧ ∀ f : E, Integrable (fun x ↦ h x * (ι f) x) μ :=
  Iff.rfl

/-- Zero belongs to `MemKoetheDual ι`. -/
theorem MemKoetheDual.zero (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) : MemKoetheDual ι 0 :=
  ⟨(integrable_zero α 𝕜 μ).locallyIntegrable.congr AEEqFun.coeFn_zero.symm, fun _ ↦
    (integrable_zero α 𝕜 μ).congr <| (AEEqFun.coeFn_zero (α := α) (β := 𝕜) (μ := μ)).mono
      fun _ hx ↦ by simp only [hx, Pi.zero_apply, zero_mul]⟩

/-- Closure of `MemKoetheDual ι` under addition. -/
theorem MemKoetheDual.add {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} {h₁ h₂ : α →ₘ[μ] 𝕜}
    (hh₁ : MemKoetheDual ι h₁) (hh₂ : MemKoetheDual ι h₂) : MemKoetheDual ι (h₁ + h₂) :=
  ⟨(hh₁.1.add hh₂.1).congr (AEEqFun.coeFn_add h₁ h₂).symm, fun f ↦
    ((hh₁.2 f).add (hh₂.2 f)).congr <| (AEEqFun.coeFn_add h₁ h₂).mono
      fun _ hx ↦ by simp only [hx, Pi.add_apply, add_mul]⟩

/-- Closure of `MemKoetheDual ι` under negation. -/
theorem MemKoetheDual.neg {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} {h : α →ₘ[μ] 𝕜}
    (hh : MemKoetheDual ι h) : MemKoetheDual ι (-h) :=
  ⟨hh.1.neg.congr (AEEqFun.coeFn_neg h).symm, fun f ↦
    (hh.2 f).neg.congr <| (AEEqFun.coeFn_neg h).mono
      fun _ hx ↦ by simp only [hx, Pi.neg_apply, neg_mul]⟩

/-- Closure of `MemKoetheDual ι` under `𝕜`-scalar multiplication. -/
theorem MemKoetheDual.smul {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} (c : 𝕜) {h : α →ₘ[μ] 𝕜}
    (hh : MemKoetheDual ι h) : MemKoetheDual ι (c • h) :=
  ⟨(hh.1.smul c).congr (AEEqFun.coeFn_smul c h).symm, fun f ↦
    ((hh.2 f).smul c).congr <| (AEEqFun.coeFn_smul c h).mono
      fun _ hx ↦ by simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]⟩

/-- The *Köthe dual* (or *`α`-dual* / *associate space*) of a solid BF-space `(E, ι)`, consisting
of all classes `val : α →ₘ[μ] 𝕜` satisfying `MemKoetheDual ι val`. -/
@[ext]
structure KoetheDual (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) where
  /-- Underlying `μ`-almost everywhere equivalence class. -/
  val : α →ₘ[μ] 𝕜
  /-- Proof that `val` belongs to the Köthe dual of `(E, ι)`. -/
  property : MemKoetheDual ι val

/-- Function coercion on `KoetheDual ι` via its underlying `AEEqFun`. -/
instance instCoeFunKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} : CoeFun (KoetheDual ι) (fun _ ↦ α → 𝕜) :=
  ⟨fun h ↦ h.val⟩

/-- Zero element of `KoetheDual ι`. -/
instance instZeroKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} : Zero (KoetheDual ι) :=
  ⟨⟨0, MemKoetheDual.zero ι⟩⟩

/-- Addition on `KoetheDual ι`. -/
instance instAddKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} : Add (KoetheDual ι) :=
  ⟨fun h₁ h₂ ↦ ⟨h₁.val + h₂.val, h₁.property.add h₂.property⟩⟩

/-- Negation on `KoetheDual ι`. -/
instance instNegKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} : Neg (KoetheDual ι) :=
  ⟨fun h ↦ ⟨-h.val, h.property.neg⟩⟩

/-- Subtraction on `KoetheDual ι`. -/
instance instSubKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} : Sub (KoetheDual ι) :=
  ⟨fun h₁ h₂ ↦ ⟨h₁.val - h₂.val, by rw [sub_eq_add_neg]; exact h₁.property.add h₂.property.neg⟩⟩

/-- Natural-number scalar multiplication on `KoetheDual ι`. -/
instance instSMulNatKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} : SMul ℕ (KoetheDual ι) :=
  ⟨fun n h ↦ ⟨n • h.val, by rw [← Nat.cast_smul_eq_nsmul 𝕜 n h.val]; exact h.property.smul _⟩⟩

/-- Integer scalar multiplication on `KoetheDual ι`. -/
instance instSMulIntKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} : SMul ℤ (KoetheDual ι) :=
  ⟨fun n h ↦ ⟨n • h.val, by rw [← Int.cast_smul_eq_zsmul 𝕜 n h.val]; exact h.property.smul _⟩⟩

/-- `𝕜`-scalar multiplication on `KoetheDual ι`. -/
instance instSMulKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} : SMul 𝕜 (KoetheDual ι) :=
  ⟨fun c h ↦ ⟨c • h.val, h.property.smul c⟩⟩

@[simp, grind =] theorem KoetheDual.val_zero {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} :
    (0 : KoetheDual ι).val = 0 := rfl

@[simp, grind =] theorem KoetheDual.val_add {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} (h₁ h₂ : KoetheDual ι) :
    (h₁ + h₂).val = h₁.val + h₂.val := rfl

@[simp, grind =] theorem KoetheDual.val_neg {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} (h : KoetheDual ι) :
    (-h).val = -h.val := rfl

@[simp, grind =] theorem KoetheDual.val_sub {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} (h₁ h₂ : KoetheDual ι) :
    (h₁ - h₂).val = h₁.val - h₂.val := rfl

@[simp, grind =] theorem KoetheDual.val_smul {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} (c : 𝕜)
    (h : KoetheDual ι) : (c • h).val = c • h.val := rfl

end KoetheDualCarrier

/-! ### Closed-Graph Automatic Continuity and Köthe Dual Norm -/

section CompactExhaustionAE

variable {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α] [SecondCountableTopology α]
  [MeasurableSpace α] {μ : Measure α}

/-- Local-to-global `μ`-almost everywhere principle along a compact exhaustion of `α`. -/
private lemma ae_of_forall_isCompact_restrict {P : α → Prop}
    (h : ∀ K : Set α, IsCompact K → ∀ᵐ x ∂μ.restrict K, P x) : ∀ᵐ x ∂μ, P x := by
  let Kx : CompactExhaustion α := CompactExhaustion.choice α
  have huniv : μ = μ.restrict (⋃ m, Kx m) := by rw [Kx.iUnion_eq, Measure.restrict_univ]
  rw [huniv, ae_restrict_iUnion_iff]
  exact fun m ↦ h (Kx m) (Kx.isCompact m)

end CompactExhaustionAE

section KoetheClosedGraph

variable {𝕜 α E : Type*} [RCLike 𝕜] [TopologicalSpace α] [LocallyCompactSpace α]
  [SecondCountableTopology α] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Algebraic `𝕜`-linear map `f ↦ (h * ι f)` into `Lp 𝕜 1 μ` for `hh : MemKoetheDual ι h`. -/
private def koetheMulLM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) {h : α →ₘ[μ] 𝕜} (hh : MemKoetheDual ι h) :
    E →ₗ[𝕜] Lp 𝕜 1 μ where
  toFun f := (memLp_one_iff_integrable.mpr (hh.2 f)).toLp (fun x ↦ h x * (ι f) x)
  map_add' f₁ f₂ := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [AEEqFun.coeFn_add (ι f₁) (ι f₂)] with x hx
    simp only [map_add, hx, Pi.add_apply, mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [AEEqFun.coeFn_smul c (ι f)] with x hx
    simp only [map_smul, hx, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- **Closed-Graph automatic continuity of Köthe multiplication**: for every `h` satisfying
`hh : MemKoetheDual ι h`, the multiplication map `f ↦ h * ι f` is a continuous `𝕜`-linear operator
`E →L[𝕜] Lp 𝕜 1 μ`. -/
def koetheMulCLM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {h : α →ₘ[μ] 𝕜} (hh : MemKoetheDual ι h) : E →L[𝕜] Lp 𝕜 1 μ where
  toLinearMap := koetheMulLM ι hh
  cont := (koetheMulLM ι hh).continuous_of_seq_closed_graph fun u f y hu hTu ↦ by
    refine Lp.ext (ae_of_forall_isCompact_restrict fun K hKc ↦ ?_)
    have hR : Tendsto (fun n ↦ restrictCompactToL1CLM ι hKc (u n)) atTop
        (𝓝 (restrictCompactToL1CLM ι hKc f)) :=
      ((restrictCompactToL1CLM ι hKc).continuous.tendsto f).comp hu
    obtain ⟨φ, hφ, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hR).exists_seq_tendsto_ae
    have hTu_φ : Tendsto (fun j ↦ koetheMulLM ι hh (u (φ j))) atTop (𝓝 y) :=
      hTu.comp hφ.tendsto_atTop
    obtain ⟨ψ, hψ, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hTu_φ).exists_seq_tendsto_ae
    have hu_ae : ∀ᵐ x ∂μ.restrict K, ∀ k,
        (restrictCompactToL1CLM ι hKc (u (φ (ψ k))) : α → 𝕜) x = (ι (u (φ (ψ k)))) x :=
      ae_all_iff.mpr fun k ↦ coeFn_restrictCompactToL1CLM ι hKc (u (φ (ψ k)))
    have hT_ae : ∀ᵐ x ∂μ.restrict K, ∀ k,
        (koetheMulLM ι hh (u (φ (ψ k))) : α → 𝕜) x = h x * (ι (u (φ (ψ k)))) x :=
      ae_restrict_of_ae <| ae_all_iff.mpr fun k ↦
        (memLp_one_iff_integrable.mpr (hh.2 (u (φ (ψ k))))).coeFn_toLp
    filter_upwards [hφ_ae, ae_restrict_of_ae hψ_ae,
      coeFn_restrictCompactToL1CLM ι hKc f, hu_ae, hT_ae,
      ae_restrict_of_ae (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (hh.2 f)))]
      with x hlim_u hlim_T hRf hRu hRT hTf
    have hlim₁ : Tendsto (fun k ↦ h x * (ι (u (φ (ψ k)))) x) atTop (𝓝 (h x * (ι f) x)) := by
      have hsub : Tendsto (fun k ↦ (ι (u (φ (ψ k)))) x) atTop (𝓝 ((ι f) x)) := by
        have h1 := hlim_u.comp hψ.tendsto_atTop
        rw [hRf] at h1; exact h1.congr fun k ↦ hRu k
      exact ((continuous_const.mul continuous_id).tendsto _).comp hsub
    exact (tendsto_nhds_unique (hlim_T.congr fun k ↦ hRT k) hlim₁).trans hTf.symm

theorem koetheMulCLM_def (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {h : α →ₘ[μ] 𝕜} (hh : MemKoetheDual ι h) (f : E) :
    koetheMulCLM ι hh f = (memLp_one_iff_integrable.mpr (hh.2 f)).toLp (fun x ↦ h x * (ι f) x) :=
  by rfl

/-- Almost-everywhere formula for `koetheMulCLM`. -/
theorem coeFn_koetheMulCLM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {h : α →ₘ[μ] 𝕜} (hh : MemKoetheDual ι h) (f : E) :
    (koetheMulCLM ι hh f : α → 𝕜) =ᵐ[μ] fun x ↦ h x * (ι f) x := by
  rw [koetheMulCLM_def]; exact MemLp.coeFn_toLp _

/-- Exact `L¹(μ)` norm identity for `koetheMulCLM`. -/
@[simp, grind =]
theorem norm_koetheMulCLM_apply (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {h : α →ₘ[μ] 𝕜} (hh : MemKoetheDual ι h) (f : E) :
    ‖koetheMulCLM ι hh f‖ = ∫ x, ‖h x * (ι f) x‖ ∂μ := by
  rw [koetheMulCLM_def, Lp.norm_toLp,
    eLpNorm_one_eq_lintegral_eNorm (hh.2 f).aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm (hh.2 f).aestronglyMeasurable]

/-- Operator-norm Hölder inequality for Köthe dual elements. -/
theorem norm_koetheMulCLM_apply_le (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    {h : α →ₘ[μ] 𝕜} (hh : MemKoetheDual ι h) (f : E) :
    ∫ x, ‖h x * (ι f) x‖ ∂μ ≤ ‖koetheMulCLM ι hh‖ * ‖f‖ := by
  rw [← norm_koetheMulCLM_apply ι hh f]; exact (koetheMulCLM ι hh).le_opNorm f

/-- Operator norm `‖h‖ = ‖koetheMulCLM ι h.property‖` on `KoetheDual ι`. -/
instance instNormKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι] :
    Norm (KoetheDual ι) := ⟨fun h ↦ ‖koetheMulCLM ι h.property‖⟩

/-- Metric distance on `KoetheDual ι`. -/
instance instDistKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι] :
    Dist (KoetheDual ι) := ⟨fun h₁ h₂ ↦ ‖-h₁ + h₂‖⟩

/-- Extended metric distance on `KoetheDual ι`. -/
instance instEDistKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι] :
    EDist (KoetheDual ι) := ⟨fun h₁ h₂ ↦ ENNReal.ofReal (dist h₁ h₂)⟩

theorem KoetheDual.norm_def {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι]
    (h : KoetheDual ι) : ‖h‖ = ‖koetheMulCLM ι h.property‖ := by rfl

private lemma koetheMulCLM_zero (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι] :
    koetheMulCLM ι (0 : KoetheDual ι).property = 0 := by
  ext f; rw [zero_apply]; refine (coeFn_koetheMulCLM ι (0 : KoetheDual ι).property f).trans ?_
  filter_upwards [AEEqFun.coeFn_zero (α := α) (β := 𝕜) (μ := μ), Lp.coeFn_zero 𝕜 1 μ] with x hx h0
  change ((0 : KoetheDual ι).val : α → 𝕜) x * (ι f) x = (0 : Lp 𝕜 1 μ) x
  rw [KoetheDual.val_zero, hx, h0, Pi.zero_apply, zero_mul]

private lemma koetheMulCLM_add (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    (h₁ h₂ : KoetheDual ι) : koetheMulCLM ι (h₁ + h₂).property =
      koetheMulCLM ι h₁.property + koetheMulCLM ι h₂.property := by
  ext f
  filter_upwards [coeFn_koetheMulCLM ι (h₁ + h₂).property f,
    Lp.coeFn_add (koetheMulCLM ι h₁.property f) (koetheMulCLM ι h₂.property f),
    coeFn_koetheMulCLM ι h₁.property f, coeFn_koetheMulCLM ι h₂.property f,
    AEEqFun.coeFn_add h₁.val h₂.val] with x h₁₂ hadd ha hb hsum
  simp only [add_apply, h₁₂, hadd, ha, hb, KoetheDual.val_add, hsum, Pi.add_apply, add_mul]

private lemma koetheMulCLM_neg (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    (h : KoetheDual ι) : koetheMulCLM ι (-h).property = -koetheMulCLM ι h.property := by
  ext f
  filter_upwards [coeFn_koetheMulCLM ι (-h).property f, Lp.coeFn_neg (koetheMulCLM ι h.property f),
    coeFn_koetheMulCLM ι h.property f, AEEqFun.coeFn_neg h.val] with x hn hneg ha hcoe
  simp only [neg_apply, hn, hneg, ha, KoetheDual.val_neg, hcoe, Pi.neg_apply, neg_mul]

private lemma koetheMulCLM_smul (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    (c : 𝕜) (h : KoetheDual ι) :
    koetheMulCLM ι (c • h).property = c • koetheMulCLM ι h.property := by
  ext f
  filter_upwards [coeFn_koetheMulCLM ι (c • h).property f,
    Lp.coeFn_smul c (koetheMulCLM ι h.property f), coeFn_koetheMulCLM ι h.property f,
    AEEqFun.coeFn_smul c h.val] with x hc hsmul ha hcoe
  simp only [smul_apply, hc, hsmul, ha, KoetheDual.val_smul, hcoe, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

end KoetheClosedGraph

section SolidUnitHullHelper

variable {𝕜 α E : Type*} [RCLike 𝕜] [TopologicalSpace α] [LocallyCompactSpace α]
  [SecondCountableTopology α] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Convexity and closedness of the unit-ball solid lattice hull inside `Lp ℝ 2 (μ.restrict K)`
when `HasSequentialFatouProperty ι` holds. -/
private lemma convex_and_isClosed_unitSolidHullL2 (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜))
    [IsSolidBFSpace 𝕜 μ ι] (hFatou : HasSequentialFatouProperty ι) (K : Set α) :
    Convex ℝ {v : Lp ℝ 2 (μ.restrict K) |
      ∃ g : E, ‖g‖ ≤ 1 ∧ ∀ᵐ x ∂μ.restrict K, |v x| ≤ ‖(ι g) x‖} ∧
    IsClosed {v : Lp ℝ 2 (μ.restrict K) |
      ∃ g : E, ‖g‖ ≤ 1 ∧ ∀ᵐ x ∂μ.restrict K, |v x| ≤ ‖(ι g) x‖} := by
  set ν := μ.restrict K
  refine ⟨?_, ?_⟩
  · intro v₁ ⟨g₁, hg₁, hv₁⟩ v₂ ⟨g₂, hg₂, hv₂⟩ a b ha hb hab
    have hdom_abs (g : E) : ∀ᵐ x ∂μ,
        ‖AEEqFun.mk (fun x ↦ (‖(ι g) x‖ : 𝕜))
          (RCLike.continuous_ofReal.comp_aestronglyMeasurable
            (AEEqFun.aestronglyMeasurable (ι g)).norm) x‖ ≤ ‖(ι g) x‖ := by
      filter_upwards [AEEqFun.coeFn_mk (fun x ↦ (‖(ι g) x‖ : 𝕜))
        (RCLike.continuous_ofReal.comp_aestronglyMeasurable
          (AEEqFun.aestronglyMeasurable (ι g)).norm)] with x hx
      rw [hx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    let g₁p : E := IsSolidBFSpace.lift (ι := ι) g₁ _ (hdom_abs g₁)
    let g₂p : E := IsSolidBFSpace.lift (ι := ι) g₂ _ (hdom_abs g₂)
    have hg₁p_ae : (ι g₁p : α → 𝕜) =ᵐ[μ] fun x ↦ (‖(ι g₁) x‖ : 𝕜) := by
      rw [IsSolidBFSpace.apply_lift]; exact AEEqFun.coeFn_mk _ _
    have hg₂p_ae : (ι g₂p : α → 𝕜) =ᵐ[μ] fun x ↦ (‖(ι g₂) x‖ : 𝕜) := by
      rw [IsSolidBFSpace.apply_lift]; exact AEEqFun.coeFn_mk _ _
    let g : E := (a : 𝕜) • g₁p + (b : 𝕜) • g₂p
    have hg_norm : ‖g‖ ≤ 1 := calc
      ‖(a : 𝕜) • g₁p + (b : 𝕜) • g₂p‖ ≤ ‖(a : 𝕜) • g₁p‖ + ‖(b : 𝕜) • g₂p‖ := norm_add_le _ _
      _ = a * ‖g₁p‖ + b * ‖g₂p‖ := by
          rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left ((IsSolidBFSpace.norm_lift_le _ _ _).trans hg₁) ha)
          (mul_le_mul_of_nonneg_left ((IsSolidBFSpace.norm_lift_le _ _ _).trans hg₂) hb)
      _ = 1 := by linarith
    refine ⟨g, hg_norm, ?_⟩
    filter_upwards [Lp.coeFn_add (a • v₁) (b • v₂), Lp.coeFn_smul a v₁, Lp.coeFn_smul b v₂,
      hv₁, hv₂, ae_restrict_of_ae (AEEqFun.coeFn_add ((a : 𝕜) • ι g₁p) ((b : 𝕜) • ι g₂p)),
      ae_restrict_of_ae (AEEqFun.coeFn_smul (a : 𝕜) (ι g₁p)),
      ae_restrict_of_ae (AEEqFun.coeFn_smul (b : 𝕜) (ι g₂p)),
      ae_restrict_of_ae hg₁p_ae, ae_restrict_of_ae hg₂p_ae]
      with x hadd hsa hsb hv₁x hv₂x hg_add hga hgb hg₁x hg₂x
    have hg_val : (ι g) x = ((a * ‖(ι g₁) x‖ + b * ‖(ι g₂) x‖ : ℝ) : 𝕜) := by
      change (ι ((a : 𝕜) • g₁p + (b : 𝕜) • g₂p)) x = _
      rw [map_add, map_smul, map_smul, hg_add, Pi.add_apply, hga, hgb, Pi.smul_apply,
        Pi.smul_apply, hg₁x, hg₂x, smul_eq_mul, smul_eq_mul]
      push_cast; rfl
    have hnn : 0 ≤ a * ‖(ι g₁) x‖ + b * ‖(ι g₂) x‖ :=
      add_nonneg (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (norm_nonneg _))
    rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hg_val, RCLike.norm_ofReal, abs_of_nonneg hnn]
    calc |a * v₁ x + b * v₂ x| ≤ |a * v₁ x| + |b * v₂ x| := abs_add_le _ _
      _ = a * |v₁ x| + b * |v₂ x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ‖(ι g₁) x‖ + b * ‖(ι g₂) x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hv₁x ha) (mul_le_mul_of_nonneg_left hv₂x hb)
  · refine IsSeqClosed.isClosed fun vseq v hvC hv_lim ↦ ?_
    obtain ⟨φ, _, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hv_lim).exists_seq_tendsto_ae
    choose gseq hg_norm hv_dom using fun j ↦ hvC (φ j)
    let w : ℕ → α → ℝ := fun j x ↦
      max 0 (((AEEqFun.aestronglyMeasurable (ι (gseq j))).norm.aemeasurable).mk _ x)
    have hw_meas (j : ℕ) : Measurable (w j) :=
      measurable_const.max
        ((AEEqFun.aestronglyMeasurable (ι (gseq j))).norm.aemeasurable).measurable_mk
    have hw_nonneg (j : ℕ) (x : α) : 0 ≤ w j x := le_max_left _ _
    have hw_ae (j : ℕ) : w j =ᵐ[μ] fun x ↦ ‖(ι (gseq j)) x‖ := by
      filter_upwards [((AEEqFun.aestronglyMeasurable (ι (gseq j))).norm.aemeasurable).ae_eq_mk]
        with x hx
      dsimp only [w]; rw [← hx, max_eq_right (norm_nonneg _)]
    obtain ⟨z_lim, g_lim, _, hz_tendsto, hg_lim_ae, hg_lim_norm⟩ :=
      hFatou.exists_liminf_le ι hg_norm hw_meas hw_nonneg hw_ae
    refine ⟨g_lim, hg_lim_norm, ?_⟩
    have hv_dom_all : ∀ᵐ x ∂ν, ∀ j, |(vseq (φ j) : α → ℝ) x| ≤ w j x :=
      ae_all_iff.mpr fun j ↦ by
        filter_upwards [hv_dom j, ae_restrict_of_ae (hw_ae j)] with x hvx hwx; rwa [hwx]
    filter_upwards [hφ_ae, hv_dom_all, ae_restrict_of_ae hz_tendsto,
      ae_restrict_of_ae hg_lim_ae] with x hvx hdomx hzx hgx
    have hz_nonneg : 0 ≤ z_lim x :=
      ge_of_tendsto hzx (Eventually.of_forall fun k ↦ le_ciInf fun m ↦ hw_nonneg (k + m) x)
    rw [hgx, RCLike.norm_ofReal, abs_of_nonneg hz_nonneg]
    have habs_lim : Tendsto (fun j ↦ |(vseq (φ j) : α → ℝ) x|) atTop (𝓝 |(v : α → ℝ) x|) :=
      continuous_abs.continuousAt.tendsto.comp hvx
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp habs_lim) ε hε
    have hle_zJ : |(v : α → ℝ) x| - ε ≤ ⨅ m : ℕ, w (J + m) x := le_ciInf fun m ↦ by
      have hd := hJ (J + m) (Nat.le_add_right J m)
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1, hdomx (J + m)]
    have hzJ_le : (⨅ m : ℕ, w (J + m) x) ≤ z_lim x :=
      ge_of_tendsto hzx (eventually_atTop.mpr ⟨J, fun k hk ↦ le_ciInf fun m ↦ by
        have heq : k + m = J + (k - J + m) := by omega
        rw [heq]; exact ciInf_le ⟨0, by rintro _ ⟨r, rfl⟩; exact hw_nonneg (J + r) x⟩ (k - J + m)⟩)
    linarith

end SolidUnitHullHelper

/-! ### Banach Space Structure, Fatou Saturation, and Lorentz–Luxemburg Biduality -/

section KoetheBanachTheory

variable {𝕜 α E : Type*} [RCLike 𝕜] [TopologicalSpace α] [LocallyCompactSpace α]
  [T2Space α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Compact `L¹` estimate for elements of `KoetheDual ι` when `E` has compact indicators. -/
private lemma koetheDual_setIntegral_norm_le (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] {K : Set α} (hKc : IsCompact K) :
    ∃ e : E, (∀ᵐ x ∂μ, (ι e) x = K.indicator (fun _ ↦ (1 : 𝕜)) x) ∧
      ∀ h : KoetheDual ι, ∫ x in K, ‖h x‖ ∂μ ≤ ‖e‖ * ‖h‖ := by
  obtain ⟨e, he⟩ := HasCompactIndicators.compact_indicator_mem (ι := ι) hKc
  refine ⟨e, he, fun h ↦ ?_⟩
  have heq : ∫ x in K, ‖h x‖ ∂μ = ∫ x, ‖h x * (ι e) x‖ ∂μ := by
    rw [← integral_indicator hKc.isClosed.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [he] with x hx
    by_cases hxK : x ∈ K
    · simp only [Set.indicator_of_mem hxK, hx, mul_one]
    · simp only [Set.indicator_of_notMem hxK, hx, mul_zero, norm_zero]
  rw [heq, mul_comm]; exact norm_koetheMulCLM_apply_le ι h.property e

/-- When `(E, ι)` contains compact indicators, `KoetheDual ι` is a `NormedAddCommGroup`. -/
instance instNormedAddCommGroupKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] : NormedAddCommGroup (KoetheDual ι) where
  add_assoc a b c := KoetheDual.ext (add_assoc a.val b.val c.val)
  zero_add a := KoetheDual.ext (zero_add a.val)
  add_zero a := KoetheDual.ext (add_zero a.val)
  nsmul n a := n • a
  nsmul_zero a := KoetheDual.ext (zero_smul ℕ a.val)
  nsmul_succ n a := KoetheDual.ext (succ_nsmul a.val n)
  zsmul n a := n • a
  zsmul_zero' a := KoetheDual.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := KoetheDual.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := KoetheDual.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := KoetheDual.ext (neg_add_cancel a.val)
  add_comm a b := KoetheDual.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := KoetheDual.ext (sub_eq_add_neg a.val b.val)
  dist_self a := by
    change ‖koetheMulCLM ι (-a + a).property‖ = 0
    have h0 : -a + a = (0 : KoetheDual ι) := KoetheDual.ext (neg_add_cancel a.val)
    rw [h0, koetheMulCLM_zero, norm_zero]
  dist_comm a b := by
    change ‖koetheMulCLM ι (-a + b).property‖ = ‖koetheMulCLM ι (-b + a).property‖
    have hneg : -a + b = -(-b + a) := KoetheDual.ext <| by
      simp only [KoetheDual.val_add, KoetheDual.val_neg]; abel
    rw [hneg, koetheMulCLM_neg, norm_neg]
  dist_triangle a b c := by
    change ‖koetheMulCLM ι (-a + c).property‖ ≤
      ‖koetheMulCLM ι (-a + b).property‖ + ‖koetheMulCLM ι (-b + c).property‖
    have hsum : -a + c = (-a + b) + (-b + c) := KoetheDual.ext <| by
      simp only [KoetheDual.val_add, KoetheDual.val_neg]; abel
    rw [hsum, koetheMulCLM_add]; exact norm_add_le _ _
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {a b} h := by
    change ‖-a + b‖ = 0 at h
    set d : KoetheDual ι := -a + b
    have hd0 : d.val = 0 := AEEqFun.ext <| ae_of_forall_isCompact_restrict fun K hKc ↦ by
      obtain ⟨e, _, hbound⟩ := koetheDual_setIntegral_norm_le ι hKc
      have hint : IntegrableOn (fun x ↦ ‖d x‖) K μ := (d.property.1.integrableOn_isCompact hKc).norm
      have hle : ∫ x in K, ‖d x‖ ∂μ ≤ 0 := by simpa only [h, mul_zero] using hbound d
      have h_eq0 : (fun x ↦ ‖d x‖) =ᵐ[μ.restrict K] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hint).mp
          (le_antisymm hle (integral_nonneg fun _ ↦ norm_nonneg _))
      filter_upwards [h_eq0, ae_restrict_of_ae (AEEqFun.coeFn_zero (α := α) (β := 𝕜) (μ := μ))]
        with x hx h0
      rw [h0, Pi.zero_apply]; exact norm_eq_zero.mp hx
    have h_ab : -a.val + b.val = 0 := hd0
    exact KoetheDual.ext <| neg_add_eq_zero.mp h_ab
  dist_eq _ _ := rfl

/-- Normed `𝕜`-vector space structure on `KoetheDual ι`. -/
instance instNormedSpaceKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] : NormedSpace 𝕜 (KoetheDual ι) where
  one_smul a := KoetheDual.ext (one_smul 𝕜 a.val)
  mul_smul c d a := KoetheDual.ext (mul_smul c d a.val)
  smul_zero c := KoetheDual.ext (smul_zero c)
  smul_add c a b := KoetheDual.ext (smul_add c a.val b.val)
  add_smul c d a := KoetheDual.ext (add_smul c d a.val)
  zero_smul a := KoetheDual.ext (zero_smul 𝕜 a.val)
  norm_smul_le c h := by
    change ‖koetheMulCLM ι (c • h).property‖ ≤ ‖c‖ * ‖koetheMulCLM ι h.property‖
    rw [koetheMulCLM_smul]; exact norm_smul_le c _

/-- Canonical `𝕜`-linear inclusion `KoetheDual ι →ₗ[𝕜] (α →ₘ[μ] 𝕜)`. -/
@[expose] def koetheDualToAEEqFunLM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] : KoetheDual ι →ₗ[𝕜] (α →ₘ[μ] 𝕜) where
  toFun h := h.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem koetheDualToAEEqFunLM_def (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] (h : KoetheDual ι) : koetheDualToAEEqFunLM ι h = h.val := rfl

@[simp, grind =]
theorem koetheDualToAEEqFunLM_apply (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] (h : KoetheDual ι) : koetheDualToAEEqFunLM ι h = h.val := rfl

/-- Completeness (`CompleteSpace`) of `KoetheDual ι` when `(E, ι)` contains compact indicators. -/
instance instCompleteSpaceKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] : CompleteSpace (KoetheDual ι) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let Kx : CompactExhaustion α := CompactExhaustion.choice α
  have hK_meas (m : ℕ) : MeasurableSet (Kx m) := (Kx.isCompact m).isClosed.measurableSet
  let uK (m : ℕ) (n : ℕ) : Lp 𝕜 1 (μ.restrict (Kx m)) :=
    (memLp_one_iff_integrable.mpr
      ((u n).property.1.integrableOn_isCompact (Kx.isCompact m))).toLp (u n)
  have huK_cauchy (m : ℕ) : CauchySeq (uK m) := by
    obtain ⟨e, _, hbound⟩ := koetheDual_setIntegral_norm_le ι (Kx.isCompact m)
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / (‖e‖ + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    have hdist : dist (uK m n) (uK m k) =
        ∫ x in Kx m, ‖((u n - u k : KoetheDual ι) : α → 𝕜) x‖ ∂μ := by
      have hd_int : Integrable ((u n - u k : KoetheDual ι) : α → 𝕜) (μ.restrict (Kx m)) :=
        (u n - u k).property.1.integrableOn_isCompact (Kx.isCompact m)
      rw [dist_eq_norm, Lp.norm_def, integral_norm_eq_lintegral_eNorm hd_int.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      congr 1; refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (uK m n) (uK m k),
        MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
          ((u n).property.1.integrableOn_isCompact (Kx.isCompact m))),
        MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
          ((u k).property.1.integrableOn_isCompact (Kx.isCompact m))),
        ae_restrict_of_ae (AEEqFun.coeFn_sub (u n).val (u k).val)] with x hsub hn_ae hk_ae hcoe
      change ‖((uK m n - uK m k : Lp 𝕜 1 _) : α → 𝕜) x‖ₑ =
        ‖((u n).val - (u k).val : α →ₘ[μ] 𝕜) x‖ₑ
      rw [hsub, Pi.sub_apply, hn_ae, hk_ae, hcoe, Pi.sub_apply]
    calc dist (uK m n) (uK m k)
        ≤ ‖e‖ * ‖u n - u k‖ := by rw [hdist]; exact hbound (u n - u k)
      _ ≤ (‖e‖ + 1) * dist (u n) (u k) := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖e‖ + 1) * (ε / (‖e‖ + 1)) := mul_lt_mul_of_pos_left (hN n hn k hk) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  choose a ha_lim using fun m ↦ cauchySeq_tendsto_of_complete (huK_cauchy m)
  have hconv_m (m : ℕ) : Tendsto
      (fun n ↦ eLpNorm ((u n : α → 𝕜) - (a m : α → 𝕜)) 1 (μ.restrict (Kx m))) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (uK m) (a m)).mp (ha_lim m)).congr fun n ↦
      eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub EventuallyEq.rfl)
  have hcompat (k m : ℕ) : (a k : α → 𝕜) =ᵐ[μ.restrict (Kx k ∩ Kx m)] a m := by
    rcases le_total k m with hkm | hmk
    · rw [inter_eq_left.mpr (Kx.subset hkm)]
      exact ae_eq_of_tendsto_eLpNorm_sub one_ne_zero (Measure.restrict_mono (Kx.subset hkm) le_rfl)
        (hconv_m k) (hconv_m m)
    · rw [inter_eq_right.mpr (Kx.subset hmk)]
      exact (ae_eq_of_tendsto_eLpNorm_sub one_ne_zero (Measure.restrict_mono (Kx.subset hmk) le_rfl)
        (hconv_m m) (hconv_m k)).symm
  obtain ⟨v, hva⟩ :=
    TauCeti.exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter (μ := μ) hK_meas hcompat
  have hv_loc : LocallyIntegrable v μ := locallyIntegrable_iff.mpr fun K hKc ↦ by
    obtain ⟨m, hKm⟩ := Kx.exists_superset_of_isCompact hKc
    have ha_int : Integrable (a m : α → 𝕜) (μ.restrict (Kx m)) :=
      memLp_one_iff_integrable.mp (Lp.memLp (a m))
    exact (ha_int.congr (hva m).symm).mono_measure (Measure.restrict_mono hKm le_rfl)
  let h₀ : α →ₘ[μ] 𝕜 := AEEqFun.mk v hv_loc.aestronglyMeasurable
  have hh₀_v : (h₀ : α → 𝕜) =ᵐ[μ] v := AEEqFun.coeFn_mk v hv_loc.aestronglyMeasurable
  have hTu_cauchy (f : E) : CauchySeq (fun n ↦ koetheMulCLM ι (u n).property f) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / (‖f‖ + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    have hsub : koetheMulCLM ι (u n).property f - koetheMulCLM ι (u k).property f =
        koetheMulCLM ι (u n - u k).property f := by
      rw [sub_eq_add_neg (u n) (u k), koetheMulCLM_add, koetheMulCLM_neg, add_apply, neg_apply,
        sub_eq_add_neg]
    calc dist (koetheMulCLM ι (u n).property f) (koetheMulCLM ι (u k).property f)
        = ‖koetheMulCLM ι (u n - u k).property f‖ := by rw [dist_eq_norm, hsub]
      _ ≤ ‖u n - u k‖ * ‖f‖ := (koetheMulCLM ι (u n - u k).property).le_opNorm f
      _ ≤ dist (u n) (u k) * (‖f‖ + 1) := by
          rw [dist_eq_norm]; exact mul_le_mul le_rfl (by linarith) (norm_nonneg _) (norm_nonneg _)
      _ < (ε / (‖f‖ + 1)) * (‖f‖ + 1) := mul_lt_mul_of_pos_right (hN n hn k hk) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  choose uf huf_lim using fun f ↦ cauchySeq_tendsto_of_complete (hTu_cauchy f)
  have huf_ae (f : E) : (uf f : α → 𝕜) =ᵐ[μ] fun x ↦ h₀ x * (ι f) x := by
    refine ae_of_forall_isCompact_restrict fun K hKc ↦ ?_
    obtain ⟨m, hKm⟩ := Kx.exists_superset_of_isCompact hKc
    refine ae_mono (Measure.restrict_mono hKm le_rfl) ?_
    obtain ⟨φ, hφ, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (ha_lim m)).exists_seq_tendsto_ae
    obtain ⟨ψ, hψ, hψ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp ((huf_lim f).comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
    have hu_ae : ∀ᵐ x ∂μ.restrict (Kx m),
        ∀ j, (uK m (φ (ψ j)) : α → 𝕜) x = (u (φ (ψ j)) : α → 𝕜) x :=
      ae_all_iff.mpr fun j ↦ MemLp.coeFn_toLp _
    have hT_ae : ∀ᵐ x ∂μ.restrict (Kx m), ∀ j,
        (koetheMulCLM ι (u (φ (ψ j))).property f : α → 𝕜) x = (u (φ (ψ j)) : α → 𝕜) x * (ι f) x :=
      ae_restrict_of_ae <| ae_all_iff.mpr fun j ↦ coeFn_koetheMulCLM ι (u (φ (ψ j))).property f
    filter_upwards [hφ_ae, ae_restrict_of_ae hψ_ae, hva m, ae_restrict_of_ae hh₀_v, hu_ae, hT_ae]
      with x hlim_a hlim_uf hvx hh₀x hu_x hT_x
    have h1 : Tendsto (fun j ↦ (u (φ (ψ j)) : α → 𝕜) x * (ι f) x) atTop (𝓝 (h₀ x * (ι f) x)) := by
      have hsub : Tendsto (fun j ↦ (u (φ (ψ j)) : α → 𝕜) x) atTop (𝓝 (h₀ x)) := by
        have h := hlim_a.comp hψ.tendsto_atTop
        rw [← hvx, ← hh₀x] at h; exact h.congr fun j ↦ hu_x j
      exact ((continuous_id.mul continuous_const).tendsto _).comp hsub
    exact tendsto_nhds_unique (hlim_uf.congr fun j ↦ hT_x j) h1
  have hh₀_mem : MemKoetheDual ι h₀ := ⟨hv_loc.congr hh₀_v.symm, fun f ↦
    (memLp_one_iff_integrable.mp (Lp.memLp (uf f))).congr (huf_ae f)⟩
  let h_lim : KoetheDual ι := ⟨h₀, hh₀_mem⟩
  have h_mul_eq (f : E) : koetheMulCLM ι h_lim.property f = uf f :=
    Lp.ext <| (coeFn_koetheMulCLM ι h_lim.property f).trans (huf_ae f).symm
  refine ⟨h_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u n - h_lim‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound (koetheMulCLM ι (u n - h_lim).property)
      (half_pos hε).le fun f ↦ ?_
    have h_tend : Tendsto (fun k ↦ ‖koetheMulCLM ι (u n - u k).property f‖) atTop
        (𝓝 ‖koetheMulCLM ι (u n - h_lim).property f‖) := by
      have h_sub_eq (b : KoetheDual ι) : koetheMulCLM ι (u n - b).property f =
          koetheMulCLM ι (u n).property f - koetheMulCLM ι b.property f := by
        rw [sub_eq_add_neg (u n) b, koetheMulCLM_add, koetheMulCLM_neg, add_apply, neg_apply,
          sub_eq_add_neg]
      simp_rw [h_sub_eq]; rw [h_mul_eq f]
      exact continuous_norm.continuousAt.tendsto.comp (tendsto_const_nhds.sub (huf_lim f))
    refine le_of_tendsto h_tend (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    calc ‖koetheMulCLM ι (u n - u k).property f‖
        ≤ ‖u n - u k‖ * ‖f‖ := (koetheMulCLM ι (u n - u k).property).le_opNorm f
      _ ≤ (ε / 2) * ‖f‖ := by
          rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_right (hN n hn k hk).le (norm_nonneg f)
  linarith

/-- When `(E, ι)` contains compact indicators, `(KoetheDual ι, koetheDualToAEEqFunLM ι)` is a
solid BF-space. -/
instance instIsSolidBFSpaceKoetheDual {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] :
    IsSolidBFSpace 𝕜 μ (koetheDualToAEEqFunLM ι) where
  injective _ _ h := KoetheDual.ext h
  locallyIntegrable h := h.property.1
  compact_l1_bound {K} hKc := by
    obtain ⟨e, _, hbound⟩ := koetheDual_setIntegral_norm_le ι hKc
    exact ⟨max ‖e‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun h ↦
      (hbound h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h))⟩
  solid g f hdom := by
    have hf_loc : LocallyIntegrable f μ := g.property.1.mono f.aestronglyMeasurable hdom
    have hf_int (x : E) : Integrable (fun y ↦ f y * (ι x) y) μ :=
      (g.property.2 x).mono (f.aestronglyMeasurable.mul (AEEqFun.aestronglyMeasurable (ι x)))
        (hdom.mono fun y hy ↦ by
          rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    refine ⟨⟨f, hf_loc, hf_int⟩, rfl, ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g)
      fun x ↦ ?_⟩
    rw [norm_koetheMulCLM_apply]
    refine (integral_mono_ae (hf_int x).norm (g.property.2 x).norm ?_).trans
      (norm_koetheMulCLM_apply_le ι g.property x)
    exact hdom.mono fun y hy ↦ by
      dsimp only; rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- Every `KoetheDual ι` automatically contains all compact indicators when `μ` is finite on
compacts. -/
instance instHasCompactIndicatorsKoetheDual [IsFiniteMeasureOnCompacts μ]
    {ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)} [IsSolidBFSpace 𝕜 μ ι] [HasCompactIndicators 𝕜 μ ι] :
    HasCompactIndicators 𝕜 μ (koetheDualToAEEqFunLM ι) where
  compact_indicator_mem {K} hKc := by
    have hKm : MeasurableSet K := hKc.isClosed.measurableSet
    let ind : α → 𝕜 := K.indicator fun _ ↦ (1 : 𝕜)
    have hind_meas : AEStronglyMeasurable ind μ := aestronglyMeasurable_const.indicator hKm
    let h₀ : α →ₘ[μ] 𝕜 := AEEqFun.mk ind hind_meas
    have hh₀ : (h₀ : α → 𝕜) =ᵐ[μ] ind := AEEqFun.coeFn_mk ind hind_meas
    have hind_int : Integrable ind μ := by
      have : IsFiniteMeasure (μ.restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
      exact (integrable_indicator_iff hKm).mpr (integrable_const (1 : 𝕜))
    have hh₀_mem : MemKoetheDual ι h₀ := ⟨hind_int.locallyIntegrable.congr hh₀.symm, fun f ↦ by
      refine ((integrable_indicator_iff hKm).mpr
        (IsBFSpace.integrableOn_isCompact ι f hKc)).congr ?_
      filter_upwards [hh₀] with x hx
      by_cases hxK : x ∈ K
      · simp only [hx, ind, Set.indicator_of_mem hxK, one_mul]
      · simp only [hx, ind, Set.indicator_of_notMem hxK, zero_mul]⟩
    exact ⟨⟨h₀, hh₀_mem⟩, hh₀⟩

/-- **Unconditional Fatou saturation of the Köthe dual**: `KoetheDual ι` always satisfies
`HasSequentialFatouProperty`, even when `(E, ι)` itself does not. -/
theorem hasSequentialFatouProperty_koetheDual (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] :
    HasSequentialFatouProperty (koetheDualToAEEqFunLM ι) := by
  intro h r r_lim hr_meas hr_eq hr_lim hbdd
  have hr_all : ∀ᵐ x ∂μ, ∀ n, ((h n).val : α → 𝕜) x = (r n x : 𝕜) := ae_all_iff.mpr hr_eq
  have hmono_norm : Monotone (fun n ↦ ‖h n‖) := fun n m hnm ↦ by
    refine IsSolidBFSpace.norm_le_of_ae_norm_le (koetheDualToAEEqFunLM ι) ?_
    filter_upwards [hr_all, hr_lim] with x hnx hx
    change ‖((h n).val : α → 𝕜) x‖ ≤ ‖((h m).val : α → 𝕜) x‖
    rw [hnx n, hnx m, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (hx.1 n), abs_of_nonneg (hx.1 m)]
    exact hx.2.1 hnm
  let M : ℝ := ⨆ n, ‖h n‖
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg (h 0)) (le_ciSup hbdd 0)
  have h_tendsto_M : Tendsto (fun n ↦ ‖h n‖) atTop (𝓝 M) := tendsto_atTop_ciSup hmono_norm hbdd
  let g_lim : α → 𝕜 := fun x ↦ (r_lim x : 𝕜)
  have hg_meas : AEStronglyMeasurable g_lim μ :=
    RCLike.continuous_ofReal.comp_aestronglyMeasurable hr_meas
  let h₀ : α →ₘ[μ] 𝕜 := AEEqFun.mk g_lim hg_meas
  have hh₀ : (h₀ : α → 𝕜) =ᵐ[μ] g_lim := AEEqFun.coeFn_mk g_lim hg_meas
  have hr_lim_nonneg : ∀ᵐ x ∂μ, 0 ≤ r_lim x :=
    hr_lim.mono fun _ hx ↦ ge_of_tendsto hx.2.2 (Eventually.of_forall hx.1)
  have h_prod_bound (f : E) :
      ∫⁻ x, ‖h₀ x * (ι f) x‖ₑ ∂μ ≤ ENNReal.ofReal (M * ‖f‖) := by
    have hl_n (n : ℕ) : ∫⁻ x, ENNReal.ofReal (r n x * ‖(ι f) x‖) ∂μ ≤ ENNReal.ofReal (M * ‖f‖) := by
      have heq : ∫⁻ x, ENNReal.ofReal (r n x * ‖(ι f) x‖) ∂μ =
          ∫⁻ x, ‖((h n).val : α → 𝕜) x * (ι f) x‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hr_eq n, hr_lim] with x hnx hx
        have hnx' : ((h n).val : α → 𝕜) x = (r n x : 𝕜) := hnx
        rw [← ofReal_norm, norm_mul, hnx', RCLike.norm_ofReal, abs_of_nonneg (hx.1 n)]
      rw [heq, ← ENNReal.ofReal_toReal ((h n).property.2 f).2.ne,
        ← integral_norm_eq_lintegral_eNorm ((h n).property.2 f).aestronglyMeasurable]
      exact ENNReal.ofReal_le_ofReal <| (norm_koetheMulCLM_apply_le ι (h n).property f).trans
        (mul_le_mul_of_nonneg_right (le_ciSup hbdd n) (norm_nonneg f))
    have hl_sup : ∫⁻ x, ‖h₀ x * (ι f) x‖ₑ ∂μ =
        ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (r n x * ‖(ι f) x‖) ∂μ := by
      have hae_sup : (fun x ↦ ‖h₀ x * (ι f) x‖ₑ) =ᵐ[μ]
          fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (r n x * ‖(ι f) x‖) := by
        filter_upwards [hh₀, hr_lim, hr_lim_nonneg] with x hh₀x hx hr0
        rw [← ofReal_norm, norm_mul, hh₀x, RCLike.norm_ofReal, abs_of_nonneg hr0]
        exact tendsto_nhds_unique
          ((ENNReal.continuous_ofReal.tendsto _).comp (hx.2.2.mul_const ‖(ι f) x‖))
          (tendsto_atTop_iSup fun i j hij ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (hx.2.1 hij) (norm_nonneg _)))
      rw [lintegral_congr_ae hae_sup]
      refine lintegral_iSup' (fun n ↦ ?_) ?_
      · have hrm : AEStronglyMeasurable (fun x ↦ r n x) μ :=
          (RCLike.continuous_re.comp_aestronglyMeasurable
            (AEEqFun.aestronglyMeasurable (h n).val)).congr
            ((hr_eq n).mono fun x hx ↦ by
              have hx' : ((h n).val : α → 𝕜) x = (r n x : 𝕜) := hx
              dsimp only; rw [hx', RCLike.ofReal_re])
        exact ((hrm.mul (AEEqFun.aestronglyMeasurable (ι f)).norm).aemeasurable).ennreal_ofReal
      · filter_upwards [hr_lim] with x hx i j hij
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hx.2.1 hij) (norm_nonneg _))
    rw [hl_sup]; exact iSup_le hl_n
  have hh₀_int (f : E) : Integrable (fun x ↦ h₀ x * (ι f) x) μ :=
    ⟨(AEEqFun.aestronglyMeasurable h₀).mul (AEEqFun.aestronglyMeasurable (ι f)),
      hasFiniteIntegral_iff_eNorm.mpr ((h_prod_bound f).trans_lt ENNReal.ofReal_lt_top)⟩
  have hh₀_loc : LocallyIntegrable h₀ μ := locallyIntegrable_iff.mpr fun K hKc ↦ by
    obtain ⟨e, he⟩ := HasCompactIndicators.compact_indicator_mem (ι := ι) hKc
    refine (integrable_indicator_iff hKc.isClosed.measurableSet).mp <| (hh₀_int e).congr ?_
    filter_upwards [he] with x hx
    by_cases hxK : x ∈ K
    · simp only [hx, Set.indicator_of_mem hxK, mul_one]
    · simp only [hx, Set.indicator_of_notMem hxK, mul_zero]
  let h_lim : KoetheDual ι := ⟨h₀, hh₀_loc, hh₀_int⟩
  have hle_M : ‖h_lim‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun f ↦ ?_
    rw [norm_koetheMulCLM_apply, integral_norm_eq_lintegral_eNorm (hh₀_int f).aestronglyMeasurable,
      ← ENNReal.toReal_ofReal (mul_nonneg hM_nonneg (norm_nonneg f))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h_prod_bound f)
  have hM_le : M ≤ ‖h_lim‖ := ciSup_le fun n ↦ by
    refine IsSolidBFSpace.norm_le_of_ae_norm_le (koetheDualToAEEqFunLM ι) ?_
    filter_upwards [hr_all, hr_lim, hh₀] with x hnx hx hh₀x
    have hr_ge : r n x ≤ r_lim x :=
      ge_of_tendsto hx.2.2 (eventually_atTop.mpr ⟨n, fun m hnm ↦ hx.2.1 hnm⟩)
    change ‖((h n).val : α → 𝕜) x‖ ≤ ‖h₀ x‖
    rw [hnx n, hh₀x, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (hx.1 n), abs_of_nonneg (le_trans (hx.1 n) hr_ge)]
    exact hr_ge
  have h_eq : ‖h_lim‖ = M := le_antisymm hle_M hM_le
  exact ⟨h_lim, hh₀, h_eq ▸ h_tendsto_M⟩

/-! ### Köthe Bidual Evaluation and the Lorentz–Luxemburg Theorem -/

/-- Every `f : E` defines an element of the Köthe bidual `KoetheDual (koetheDualToAEEqFunLM ι)`. -/
private lemma memKoetheDual_bidual (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] (f : E) :
    MemKoetheDual (koetheDualToAEEqFunLM ι) (ι f) :=
  ⟨IsBFSpace.locallyIntegrable (ι := ι) f, fun h ↦ by
    simpa only [koetheDualToAEEqFunLM_apply, mul_comm ((ι f) _)] using h.property.2 f⟩

variable [IsFiniteMeasureOnCompacts μ]

/-- Canonical norm-nonincreasing `𝕜`-linear evaluation map from `E` into its Köthe bidual
`KoetheDual (koetheDualToAEEqFunLM ι)`. -/
def evalKoetheBidualCLM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] :
    E →L[𝕜] KoetheDual (koetheDualToAEEqFunLM ι) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨ι f, memKoetheDual_bidual ι f⟩
      map_add' := fun f g ↦ KoetheDual.ext (map_add ι f g)
      map_smul' := fun c f ↦ KoetheDual.ext (map_smul ι c f) }
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun h ↦ ?_
      rw [norm_koetheMulCLM_apply]
      have hcomm : (∫ x, ‖(ι f) x * (koetheDualToAEEqFunLM ι h) x‖ ∂μ) =
          ∫ x, ‖h x * (ι f) x‖ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only [koetheDualToAEEqFunLM_apply]; rw [mul_comm])
      rw [hcomm, mul_comm]; exact norm_koetheMulCLM_apply_le ι h.property f

@[simp, grind =]
theorem val_evalKoetheBidualCLM (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] (f : E) :
    (evalKoetheBidualCLM ι f).val = ι f := by rfl

/-- Injectivity of canonical Köthe bidual evaluation. -/
theorem evalKoetheBidualCLM_injective (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] :
    Function.Injective (evalKoetheBidualCLM ι) := fun _ _ h ↦
  IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) (congrArg KoetheDual.val h)

/-- Canonical evaluation into the Köthe bidual is norm-nonincreasing (`‖J f‖ ≤ ‖f‖`). -/
theorem norm_evalKoetheBidualCLM_apply_le (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] (f : E) :
    ‖evalKoetheBidualCLM ι f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le (evalKoetheBidualCLM ι)
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) f

theorem norm_evalKoetheBidualCLM_le (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] : ‖evalKoetheBidualCLM ι‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Upgrade a separating vector `w₂ ∈ Lp ℝ 2 (μ.restrict K)` on the unit solid hull to an element
`h_dual : KoetheDual ι` of norm at most `α₀`. -/
private lemma exists_koetheDual_of_l2_separator (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜))
    [IsSolidBFSpace 𝕜 μ ι] {K : Set α} (hKc : IsCompact K)
    (w₂ : Lp ℝ 2 (μ.restrict K)) {α₀ : ℝ} (hα₀_pos : 0 < α₀)
    (hsep : ∀ v : Lp ℝ 2 (μ.restrict K),
      (∃ g : E, ‖g‖ ≤ 1 ∧ ∀ᵐ x ∂μ.restrict K, |v x| ≤ ‖(ι g) x‖) →
        ∫ x in K, w₂ x * v x ∂μ < α₀) :
    ∃ h_dual : KoetheDual ι, ‖h_dual‖ ≤ α₀ ∧
      (h_dual : α → 𝕜) =ᵐ[μ] K.indicator fun x ↦ ((|(w₂ : α → ℝ) x| : ℝ) : 𝕜) := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  let h_raw : α → 𝕜 := K.indicator fun x ↦ ((|(w₂ : α → ℝ) x| : ℝ) : 𝕜)
  have hw₂_meas_K : AEStronglyMeasurable (w₂ : α → ℝ) (μ.restrict K) := Lp.aestronglyMeasurable w₂
  have hh_raw_meas : AEStronglyMeasurable h_raw μ := by
    have hind : K.indicator (fun x ↦ ((|(w₂ : α → ℝ) x| : ℝ) : 𝕜)) = h_raw := rfl
    rw [← hind, aestronglyMeasurable_indicator_iff hKm]
    exact (RCLike.continuous_ofReal.comp continuous_abs).comp_aestronglyMeasurable hw₂_meas_K
  let h₀ : α →ₘ[μ] 𝕜 := AEEqFun.mk h_raw hh_raw_meas
  have hh₀ : (h₀ : α → 𝕜) =ᵐ[μ] h_raw := AEEqFun.coeFn_mk h_raw hh_raw_meas
  have hw₂_int_K : Integrable (w₂ : α → ℝ) (μ.restrict K) :=
    memLp_one_iff_integrable.mp ((Lp.memLp w₂).mono_exponent one_le_two)
  have hh₀_loc : LocallyIntegrable h₀ μ :=
    ((integrable_indicator_iff hKm).mpr
      ((RCLike.ofRealCLM (K := 𝕜)).integrable_comp
        hw₂_int_K.abs)).locallyIntegrable.congr hh₀.symm
  let w₂_mk : α → ℝ := hw₂_meas_K.aemeasurable.mk (w₂ : α → ℝ)
  have hw₂_mk_ae : (w₂ : α → ℝ) =ᵐ[μ.restrict K] w₂_mk := hw₂_meas_K.aemeasurable.ae_eq_mk
  let sgn_w : α → ℝ := fun x ↦ if 0 ≤ w₂_mk x then 1 else -1
  have hsgn_meas : Measurable sgn_w := Measurable.ite
    (measurableSet_le measurable_const hw₂_meas_K.aemeasurable.measurable_mk)
    measurable_const measurable_const
  have hsgn_abs (x : α) : |sgn_w x| = 1 := by dsimp only [sgn_w]; split_ifs <;> simp
  have h_unit_bound {g : E} (hg1 : ‖g‖ ≤ 1) :
      ∫⁻ x, ‖h₀ x * (ι g) x‖ₑ ∂μ ≤ ENNReal.ofReal α₀ := by
    have hg_min_meas (M : ℕ) :
        AEStronglyMeasurable (fun x ↦ min ‖(ι g) x‖ (M : ℝ)) (μ.restrict K) :=
      (continuous_norm.min continuous_const).comp_aestronglyMeasurable
        (AEEqFun.aestronglyMeasurable (ι g)).restrict
    have hM_bound (M : ℕ) :
        ∫⁻ x in K, ENNReal.ofReal (|(w₂ : α → ℝ) x| * min ‖(ι g) x‖ (M : ℝ)) ∂μ ≤
          ENNReal.ofReal α₀ := by
      let vM : α → ℝ := fun x ↦ sgn_w x * min ‖(ι g) x‖ (M : ℝ)
      have hvM_meas : AEStronglyMeasurable vM (μ.restrict K) :=
        hsgn_meas.aestronglyMeasurable.mul (hg_min_meas M)
      have hvM_mem : MemLp vM 2 (μ.restrict K) :=
        MemLp.of_bound hvM_meas (M : ℝ) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, hsgn_abs x, one_mul,
            abs_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg M))]; exact min_le_right _ _)
      have hvM_C : ∃ g' : E, ‖g'‖ ≤ 1 ∧
          ∀ᵐ x ∂μ.restrict K, |(hvM_mem.toLp vM : α → ℝ) x| ≤ ‖(ι g') x‖ :=
        ⟨g, hg1, by
          filter_upwards [hvM_mem.coeFn_toLp] with x hx
          rw [hx, abs_mul, hsgn_abs x, one_mul,
            abs_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg M))]; exact min_le_left _ _⟩
      have h_int_vM :
          Integrable (fun x ↦ (w₂ : α → ℝ) x * (hvM_mem.toLp vM : α → ℝ) x) (μ.restrict K) :=
        (L2.integrable_inner (𝕜 := ℝ) w₂ (hvM_mem.toLp vM)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have h_ae_prod : (fun x ↦ |(w₂ : α → ℝ) x| * min ‖(ι g) x‖ (M : ℝ)) =ᵐ[μ.restrict K]
          fun x ↦ (w₂ : α → ℝ) x * (hvM_mem.toLp vM : α → ℝ) x := by
        filter_upwards [hw₂_mk_ae, hvM_mem.coeFn_toLp] with x hwx hvx
        rw [hvx]; dsimp only [vM, sgn_w]; rw [← mul_assoc, hwx]
        split_ifs with h0
        · rw [mul_one, abs_of_nonneg h0]
        · push Not at h0; rw [mul_neg_one, abs_of_neg h0]
      have h_int_abs := h_int_vM.congr h_ae_prod.symm
      have hl_toReal :
          (∫⁻ x in K, ENNReal.ofReal (|(w₂ : α → ℝ) x| * min ‖(ι g) x‖ (M : ℝ)) ∂μ).toReal ≤
            α₀ := by
        rw [← integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun x ↦
            mul_nonneg (abs_nonneg _) (le_min (norm_nonneg _) (Nat.cast_nonneg M)))
          h_int_abs.aestronglyMeasurable, integral_congr_ae h_ae_prod]
        exact (hsep _ hvM_C).le
      have hl_ne_top :
          ∫⁻ x in K, ENNReal.ofReal (|(w₂ : α → ℝ) x| * min ‖(ι g) x‖ (M : ℝ)) ∂μ ≠ ∞ := by
        refine ne_of_eq_of_ne (lintegral_congr fun x ↦ ?_) h_int_abs.2.ne
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_min (norm_nonneg _) (Nat.cast_nonneg M)))]
      exact ENNReal.ofReal_toReal hl_ne_top ▸ ENNReal.ofReal_le_ofReal hl_toReal
    have hl_eq : ∫⁻ x, ‖h₀ x * (ι g) x‖ₑ ∂μ =
        ∫⁻ x in K, ENNReal.ofReal (|(w₂ : α → ℝ) x| * ‖(ι g) x‖) ∂μ := by
      rw [← lintegral_indicator hKm]; refine lintegral_congr_ae ?_
      filter_upwards [hh₀] with x hh₀x
      by_cases hxK : x ∈ K
      · simp only [hh₀x, h_raw, Set.indicator_of_mem hxK, ← ofReal_norm, norm_mul,
          RCLike.norm_ofReal, abs_abs]
      · simp only [hh₀x, h_raw, Set.indicator_of_notMem hxK, zero_mul, eNorm_zero]
    have hsup (x : α) : ENNReal.ofReal (|(w₂ : α → ℝ) x| * ‖(ι g) x‖) =
        ⨆ M : ℕ, ENNReal.ofReal (|(w₂ : α → ℝ) x| * min ‖(ι g) x‖ (M : ℝ)) := by
      apply le_antisymm
      · obtain ⟨M, hM⟩ := exists_nat_ge ‖(ι g) x‖
        refine le_trans ?_
          (le_iSup (fun m : ℕ ↦ ENNReal.ofReal (|(w₂ : α → ℝ) x| * min ‖(ι g) x‖ (m : ℝ))) M)
        rw [min_eq_left hM]
      · exact iSup_le fun M ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))
    rw [hl_eq]; simp_rw [hsup]
    have hmct := lintegral_iSup' (μ := μ.restrict K)
      (fun M ↦ (((continuous_abs.comp_aestronglyMeasurable hw₂_meas_K).mul
        (hg_min_meas M)).aemeasurable).ennreal_ofReal)
      (Eventually.of_forall fun _ _ _ hij ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (min_le_min_left _ (Nat.cast_le.mpr hij)) (abs_nonneg _)))
    exact hmct.trans_le (iSup_le hM_bound)
  have hh₀_prod_bound (g : E) :
      ∫⁻ x, ‖h₀ x * (ι g) x‖ₑ ∂μ ≤ ENNReal.ofReal (α₀ * ‖g‖) := by
    by_cases hg0 : ‖g‖ = 0
    · rw [norm_eq_zero.mp hg0, norm_zero, mul_zero, ENNReal.ofReal_zero, map_zero]
      have hzero : (fun x ↦ ‖h₀ x * (0 : α →ₘ[μ] 𝕜) x‖ₑ) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [AEEqFun.coeFn_zero (α := α) (β := 𝕜) (μ := μ)] with x hx; simp [hx]
      rw [lintegral_congr_ae hzero, lintegral_zero]
    · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
      let g₁ : E := ((‖g‖ : 𝕜))⁻¹ • g
      have hg₁_norm : ‖g₁‖ ≤ 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hg_pos, inv_mul_cancel₀ hg_pos.ne']
      have hscale : ∫⁻ x, ‖h₀ x * (ι g) x‖ₑ ∂μ =
          ENNReal.ofReal ‖g‖ * ∫⁻ x, ‖h₀ x * (ι g₁) x‖ₑ ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae ?_
        filter_upwards [AEEqFun.coeFn_smul ((‖g‖ : 𝕜))⁻¹ (ι g)] with x hx
        dsimp only [g₁]
        rw [map_smul, hx, Pi.smul_apply, smul_eq_mul, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg g), norm_mul, norm_mul, norm_mul, norm_inv,
          RCLike.norm_ofReal, abs_of_pos hg_pos]
        congr 1
        calc ‖h₀ x‖ * ‖(ι g) x‖ = ‖(ι g) x‖ * ‖h₀ x‖ * (‖g‖⁻¹ * ‖g‖) := by
              rw [inv_mul_cancel₀ hg_pos.ne', mul_one, mul_comm]
          _ = ‖g‖ * (‖h₀ x‖ * (‖g‖⁻¹ * ‖(ι g) x‖)) := by ring
      rw [hscale, mul_comm α₀ ‖g‖, ENNReal.ofReal_mul (norm_nonneg g)]
      exact mul_le_mul_of_nonneg_left (h_unit_bound hg₁_norm) zero_le
  have hh₀_int (g : E) : Integrable (fun x ↦ h₀ x * (ι g) x) μ :=
    ⟨(AEEqFun.aestronglyMeasurable h₀).mul (AEEqFun.aestronglyMeasurable (ι g)),
      hasFiniteIntegral_iff_eNorm.mpr ((hh₀_prod_bound g).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨⟨h₀, hh₀_loc, hh₀_int⟩, ?_, hh₀⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hα₀_pos.le fun g ↦ ?_
  rw [norm_koetheMulCLM_apply, integral_norm_eq_lintegral_eNorm (hh₀_int g).aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (mul_nonneg hα₀_pos.le (norm_nonneg g))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh₀_prod_bound g)

/-- Core Hahn–Banach step of the Lorentz–Luxemburg theorem: if `HasSequentialFatouProperty ι` holds
and `u` lies in the unit ball of the Köthe bidual, every compactly-supported height truncation has
`E`-norm at most `1`. -/
private lemma norm_truncation_le_one_of_bidual_le_one (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜))
    [IsSolidBFSpace 𝕜 μ ι] [HasCompactIndicators 𝕜 μ ι] (hFatou : HasSequentialFatouProperty ι)
    {u : KoetheDual (koetheDualToAEEqFunLM ι)} (hu_norm : ‖u‖ ≤ 1)
    {K : Set α} (hKc : IsCompact K) (N : ℕ) {f_N : E}
    (hf_N : (ι f_N : α → 𝕜) =ᵐ[μ] K.indicator fun x ↦ ((min ‖u x‖ (N : ℝ) : ℝ) : 𝕜)) :
    ‖f_N‖ ≤ 1 := by
  by_contra! hgt
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  set ν := μ.restrict K
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  let rN : α → ℝ := K.indicator fun x ↦ min ‖u x‖ (N : ℝ)
  have hrN_meas : AEStronglyMeasurable rN μ :=
    ((continuous_norm.min continuous_const).comp_aestronglyMeasurable
      (AEEqFun.aestronglyMeasurable u.val)).indicator hKm
  have hrN_mem2 : MemLp rN 2 ν :=
    MemLp.of_bound hrN_meas.restrict (N : ℝ) (Eventually.of_forall fun x ↦ by
      by_cases hxK : x ∈ K
      · simp [rN, Set.indicator_of_mem hxK,
          abs_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg N))]
      · simp [rN, Set.indicator_of_notMem hxK])
  let v₀ : Lp ℝ 2 ν := hrN_mem2.toLp rN
  set C : Set (Lp ℝ 2 ν) := {v : Lp ℝ 2 ν | ∃ g : E, ‖g‖ ≤ 1 ∧ ∀ᵐ x ∂ν, |v x| ≤ ‖(ι g) x‖}
  have hv₀_notMem : v₀ ∉ C := by
    rintro ⟨g, hg1, hg_dom⟩
    have hdom_global : ∀ᵐ x ∂μ, ‖(ι f_N) x‖ ≤ ‖(ι g) x‖ := by
      have hK_dom : ∀ᵐ x ∂μ, x ∈ K → rN x ≤ ‖(ι g) x‖ :=
        (ae_restrict_iff' hKm).mp <| (hrN_mem2.coeFn_toLp.symm.mono fun _ hx ↦ hx).mp <|
          hg_dom.mono fun x hx hvx ↦ by
            have hr0 : 0 ≤ rN x := by
              by_cases hxK : x ∈ K
              · simp [rN, Set.indicator_of_mem hxK, le_min (norm_nonneg _) (Nat.cast_nonneg N)]
              · simp [rN, Set.indicator_of_notMem hxK]
            rwa [← hvx, abs_of_nonneg hr0] at hx
      filter_upwards [hf_N, hK_dom] with x hfx hxK_imp
      by_cases hxK : x ∈ K
      · have hr0 : 0 ≤ min ‖u x‖ (N : ℝ) := le_min (norm_nonneg _) (Nat.cast_nonneg N)
        rw [hfx, Set.indicator_of_mem hxK, RCLike.norm_ofReal, abs_of_nonneg hr0]
        simpa only [rN, Set.indicator_of_mem hxK] using hxK_imp hxK
      · rw [hfx, Set.indicator_of_notMem hxK, norm_zero]; exact norm_nonneg _
    exact not_le_of_gt hgt ((IsSolidBFSpace.norm_le_of_ae_norm_le ι hdom_global).trans hg1)
  obtain ⟨hC_conv, hC_closed⟩ := convex_and_isClosed_unitSolidHullL2 ι hFatou K
  obtain ⟨φ, α₀, hφ_lt, hα₀_lt⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hv₀_notMem
  have hα₀_pos : 0 < α₀ := by
    refine (map_zero φ).symm.trans_lt (hφ_lt 0 ⟨0, by simp, ?_⟩)
    filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
    rw [hx, Pi.zero_apply, abs_zero]; exact norm_nonneg _
  let w₂ : Lp ℝ 2 ν := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).symm φ
  have hφ_int (v : Lp ℝ 2 ν) : φ v = ∫ x, w₂ x * v x ∂ν := by
    calc φ v = inner ℝ w₂ v := InnerProductSpace.toDual_symm_apply.symm
      _ = ∫ x, inner ℝ (w₂ x) (v x) ∂ν := L2.inner_def w₂ v
      _ = ∫ x, w₂ x * v x ∂ν := integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  obtain ⟨h_dual, hh_norm_le, hh₀⟩ := exists_koetheDual_of_l2_separator ι hKc w₂ hα₀_pos
    fun v hvC ↦ by rw [← hφ_int]; exact hφ_lt v hvC
  have hφ_v₀_le : φ v₀ ≤ ∫ x, ‖u x * h_dual x‖ ∂μ := by
    have hv₀_int : Integrable (fun x ↦ (w₂ : α → ℝ) x * (v₀ : α → ℝ) x) ν :=
      (L2.integrable_inner (𝕜 := ℝ) w₂ v₀).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have huh_int : Integrable (fun x ↦ ‖u x * h_dual x‖) μ := (u.property.2 h_dual).norm
    have huh_K : ∫ x, ‖u x * h_dual x‖ ∂μ = ∫ x, |(w₂ : α → ℝ) x| * ‖u x‖ ∂ν := by
      rw [← integral_indicator hKm]; refine integral_congr_ae ?_
      filter_upwards [hh₀] with x hh₀x
      by_cases hxK : x ∈ K
      · simp only [Set.indicator_of_mem hxK, norm_mul, mul_comm ‖u x‖]
        change ‖(h_dual : α → 𝕜) x‖ * ‖u x‖ = _; rw [hh₀x]; simp [Set.indicator_of_mem hxK]
      · simp only [Set.indicator_of_notMem hxK]
        change ‖u x * (h_dual : α → 𝕜) x‖ = 0; rw [hh₀x]; simp [Set.indicator_of_notMem hxK]
    have huh_K_int : Integrable (fun x ↦ |(w₂ : α → ℝ) x| * ‖u x‖) ν := by
      refine (integrable_indicator_iff hKm).mp <| huh_int.congr ?_
      filter_upwards [hh₀] with x hh₀x
      by_cases hxK : x ∈ K
      · rw [hh₀x]; simp [Set.indicator_of_mem hxK, mul_comm]
      · rw [hh₀x]; simp [Set.indicator_of_notMem hxK]
    rw [hφ_int, huh_K]; refine integral_mono_ae hv₀_int huh_K_int ?_
    filter_upwards [hrN_mem2.coeFn_toLp, ae_restrict_mem hKm] with x hvx hxK
    have hr0 : 0 ≤ min ‖u x‖ (N : ℝ) := le_min (norm_nonneg _) (Nat.cast_nonneg N)
    calc (w₂ : α → ℝ) x * (v₀ : α → ℝ) x ≤ |(w₂ : α → ℝ) x * (v₀ : α → ℝ) x| := le_abs_self _
      _ = |(w₂ : α → ℝ) x| * min ‖u x‖ (N : ℝ) := by
          rw [abs_mul, hvx]; simp only [rN, Set.indicator_of_mem hxK, abs_of_nonneg hr0]
      _ ≤ |(w₂ : α → ℝ) x| * ‖u x‖ := mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
  have hpair_le : ∫ x, ‖u x * h_dual x‖ ∂μ ≤ α₀ :=
    (norm_koetheMulCLM_apply_le (koetheDualToAEEqFunLM ι) u.property h_dual).trans <|
      (mul_le_mul hu_norm hh_norm_le (norm_nonneg h_dual) zero_le_one).trans (by linarith)
  linarith

/-- Bidual saturation under `HasSequentialFatouProperty`: every `u` in the Köthe bidual lifts to
`f : E` with `ι f = u.val` and `‖f‖ ≤ ‖u‖`. -/
private lemma exists_lift_le_of_hasSequentialFatouProperty (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜))
    [IsSolidBFSpace 𝕜 μ ι] [HasCompactIndicators 𝕜 μ ι] (hFatou : HasSequentialFatouProperty ι)
    (u : KoetheDual (koetheDualToAEEqFunLM ι)) :
    ∃ f : E, ι f = u.val ∧ ‖f‖ ≤ ‖u‖ := by
  by_cases hu0 : ‖u‖ = 0
  · rw [norm_eq_zero.mp hu0]; exact ⟨0, map_zero ι, by simp⟩
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
  let u₁ : KoetheDual (koetheDualToAEEqFunLM ι) := ((‖u‖ : 𝕜))⁻¹ • u
  have hu₁_norm : ‖u₁‖ ≤ 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  let Kx : CompactExhaustion α := CompactExhaustion.choice α
  let r : ℕ → α → ℝ := fun n ↦ (Kx n).indicator fun x ↦ min ‖u₁ x‖ (n : ℝ)
  have hr_meas (n : ℕ) : AEStronglyMeasurable (r n) μ :=
    ((continuous_norm.min continuous_const).comp_aestronglyMeasurable
      (AEEqFun.aestronglyMeasurable u₁.val)).indicator (Kx.isCompact n).isClosed.measurableSet
  have hf_ex (n : ℕ) : ∃ f_n : E, (ι f_n : α → 𝕜) =ᵐ[μ] fun x ↦ (r n x : 𝕜) := by
    obtain ⟨e_n, he_n⟩ := HasCompactIndicators.compact_indicator_mem (ι := ι) (Kx.isCompact n)
    have hdom : ∀ᵐ x ∂μ,
        ‖AEEqFun.mk (fun x ↦ (r n x : 𝕜))
          (RCLike.continuous_ofReal.comp_aestronglyMeasurable (hr_meas n)) x‖ ≤
          ‖(ι ((n : 𝕜) • e_n)) x‖ := by
      rw [map_smul]
      filter_upwards [AEEqFun.coeFn_mk (fun x ↦ (r n x : 𝕜))
        (RCLike.continuous_ofReal.comp_aestronglyMeasurable (hr_meas n)),
        AEEqFun.coeFn_smul (n : 𝕜) (ι e_n), he_n] with x hrx hsmul hex
      rw [hrx, hsmul, Pi.smul_apply, hex]
      by_cases hxK : x ∈ Kx n
      · simp only [r, Set.indicator_of_mem hxK, RCLike.norm_ofReal,
          abs_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg n)), smul_eq_mul, mul_one,
          norm_natCast, min_le_right]
      · simp only [r, Set.indicator_of_notMem hxK, RCLike.ofReal_zero, norm_zero, smul_zero,
          le_refl]
    refine ⟨IsSolidBFSpace.lift (ι := ι) ((n : 𝕜) • e_n) _ hdom, ?_⟩
    rw [IsSolidBFSpace.apply_lift]; exact AEEqFun.coeFn_mk _ _
  choose f_seq hf_seq_ae using hf_ex
  have hf_seq_norm (n : ℕ) : ‖f_seq n‖ ≤ 1 := by
    refine norm_truncation_le_one_of_bidual_le_one ι hFatou hu₁_norm (Kx.isCompact n) n ?_
    filter_upwards [hf_seq_ae n] with x hfx; rw [hfx]; by_cases hxK : x ∈ Kx n <;> simp [r, hxK]
  have hr_props : ∀ x : α, (∀ n, 0 ≤ r n x) ∧ Monotone (fun n ↦ r n x) ∧
      Tendsto (fun n ↦ r n x) atTop (𝓝 ‖u₁ x‖) := fun x ↦ by
    refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · by_cases hxK : x ∈ Kx n
      · simp [r, Set.indicator_of_mem hxK, le_min (norm_nonneg _) (Nat.cast_nonneg n)]
      · simp [r, Set.indicator_of_notMem hxK]
    · by_cases hxi : x ∈ Kx i
      · simp only [r, Set.indicator_of_mem hxi, Set.indicator_of_mem (Kx.subset hij hxi)]
        exact min_le_min_left _ (Nat.cast_le.mpr hij)
      · by_cases hxj : x ∈ Kx j
        · simp [r, Set.indicator_of_notMem hxi, Set.indicator_of_mem hxj,
            le_min (norm_nonneg _) (Nat.cast_nonneg j)]
        · simp [r, Set.indicator_of_notMem hxi, Set.indicator_of_notMem hxj]
    · obtain ⟨m₁, hm₁⟩ := Kx.exists_mem x
      obtain ⟨m₂, hm₂⟩ := exists_nat_ge ‖u₁ x‖
      refine tendsto_atTop_of_eventually_const (i₀ := max m₁ m₂) fun n hn ↦ ?_
      have hxK : x ∈ Kx n := Kx.subset (le_of_max_le_left hn) hm₁
      have hle_n : ‖u₁ x‖ ≤ (n : ℝ) := hm₂.trans (Nat.cast_le.mpr (le_of_max_le_right hn))
      simp [r, Set.indicator_of_mem hxK, min_eq_left hle_n]
  obtain ⟨g₁, hg₁_ae, hg₁_tend⟩ :=
    hFatou (AEEqFun.aestronglyMeasurable u₁.val).norm hf_seq_ae
      (Eventually.of_forall hr_props) ⟨1, by rintro _ ⟨n, rfl⟩; exact hf_seq_norm n⟩
  have hg₁_norm : ‖g₁‖ ≤ 1 := le_of_tendsto' hg₁_tend hf_seq_norm
  obtain ⟨f₁, hf₁_eq, hf₁_norm⟩ := IsSolidBFSpace.solid (ι := ι) g₁ u₁.val (by
    filter_upwards [hg₁_ae] with x hgx; rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)])
  refine ⟨(‖u‖ : 𝕜) • f₁, ?_, ?_⟩
  · rw [map_smul, hf₁_eq]
    change (‖u‖ : 𝕜) • (((‖u‖ : 𝕜))⁻¹ • u.val) = u.val
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hu_pos.ne'), one_smul]
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hu_pos]
    exact mul_le_of_le_one_right hu_pos.le (hf₁_norm.trans hg₁_norm)

/-- **Lorentz–Luxemburg Theorem**: a solid BF-space `(E, ι)` containing all compact indicators on a
second-countable locally compact Hausdorff Borel space satisfies `HasSequentialFatouProperty` if
and only if the canonical evaluation
`evalKoetheBidualCLM ι : E →L[𝕜] KoetheDual (koetheDualToAEEqFunLM ι)` is surjective and isometric.
-/
theorem hasSequentialFatouProperty_iff_bijective_isometry_evalKoetheBidualCLM
    (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι] [HasCompactIndicators 𝕜 μ ι] :
    HasSequentialFatouProperty ι ↔
      Function.Surjective (evalKoetheBidualCLM ι) ∧ Isometry (evalKoetheBidualCLM ι) := by
  refine ⟨fun hFatou ↦ ?_, fun ⟨hsurj, hiso⟩ ↦ ?_⟩
  · refine ⟨fun u ↦ ?_, AddMonoidHomClass.isometry_of_norm _ fun f₀ ↦ ?_⟩
    · obtain ⟨f, hf_eq, _⟩ := exists_lift_le_of_hasSequentialFatouProperty ι hFatou u
      exact ⟨f, KoetheDual.ext hf_eq⟩
    · obtain ⟨f, hf_eq, hf_le⟩ :=
        exists_lift_le_of_hasSequentialFatouProperty ι hFatou (evalKoetheBidualCLM ι f₀)
      have hff₀ : f = f₀ := IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι) hf_eq
      exact le_antisymm (norm_evalKoetheBidualCLM_apply_le ι f₀) (hff₀ ▸ hf_le)
  · let Φ : E ≃ₗᵢ[𝕜] KoetheDual (koetheDualToAEEqFunLM ι) :=
      LinearIsometryEquiv.ofSurjective
        { toLinearMap := (evalKoetheBidualCLM ι).toLinearMap
          norm_map' := hiso.norm_map_of_map_zero (map_zero _) } hsurj
    intro f r r_lim hr_meas hr_eq hr_lim hbdd
    have hΦ_eq : ∀ n,
        (koetheDualToAEEqFunLM (koetheDualToAEEqFunLM ι) (Φ (f n)) : α → 𝕜) =ᵐ[μ]
          fun x ↦ (r n x : 𝕜) := fun n ↦ hr_eq n
    have hbdd_Φ : BddAbove (Set.range fun n ↦ ‖Φ (f n)‖) := by simpa only [Φ.norm_map] using hbdd
    obtain ⟨u_lim, hu_ae, hu_tend⟩ :=
      hasSequentialFatouProperty_koetheDual (koetheDualToAEEqFunLM ι) hr_meas hΦ_eq hr_lim hbdd_Φ
    refine ⟨Φ.symm u_lim, ?_, ?_⟩
    · have hval : ι (Φ.symm u_lim) = u_lim.val := by
        change (Φ (Φ.symm u_lim)).val = u_lim.val; rw [Φ.apply_symm_apply]
      rw [hval]; exact hu_ae
    · rw [Φ.symm.norm_map]; simpa only [Φ.norm_map] using hu_tend

/-- Isometric equivalence `E ≃ₗᵢ[𝕜] KoetheDual (koetheDualToAEEqFunLM ι)` induced by the
Lorentz–Luxemburg theorem when `HasSequentialFatouProperty ι` holds. -/
def koetheBidualEquiv (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] (hFatou : HasSequentialFatouProperty ι) :
    E ≃ₗᵢ[𝕜] KoetheDual (koetheDualToAEEqFunLM ι) :=
  let h := (hasSequentialFatouProperty_iff_bijective_isometry_evalKoetheBidualCLM ι).mp hFatou
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (evalKoetheBidualCLM ι).toLinearMap
      norm_map' := h.2.norm_map_of_map_zero (map_zero _) } h.1

@[simp, grind =]
theorem koetheBidualEquiv_apply (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι]
    [HasCompactIndicators 𝕜 μ ι] (hFatou : HasSequentialFatouProperty ι) (f : E) :
    koetheBidualEquiv ι hFatou f = evalKoetheBidualCLM ι f := by rfl

end KoetheBanachTheory

/-! ### Ball Banach Function Spaces on Pseudometric Measure Spaces -/

/-- A *ball Banach function space* over a pseudometric measure space `(α, μ)` (Sawano, Ho, Yang,
and Yang, 2017): a `𝕜`-Banach space `(E, ι)` injecting `𝕜`-linearly into `α →ₘ[μ] 𝕜` that is solid,
satisfies `HasSequentialFatouProperty`, and contains the scalar indicator of every open metric ball
of positive radius. -/
class IsBallBanachFunctionSpace (𝕜 : Type*) [RCLike 𝕜] {α E : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] (μ : Measure α) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) : Prop where
  /-- Injectivity of `ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)`. -/
  injective : Function.Injective ι
  /-- Solidity under `μ`-almost everywhere modulus domination. -/
  solid (g : E) (f : α →ₘ[μ] 𝕜) : (∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(ι g) x‖) → ∃ f' : E, ι f' = f ∧ ‖f'‖ ≤ ‖g‖
  /-- Sequential Fatou property. -/
  fatou : HasSequentialFatouProperty ι
  /-- Every open metric ball of positive radius has its scalar indicator in `E`. -/
  ball_indicator_mem (x : α) (r : ℝ) (hr : 0 < r) :
    ∃ e : E, ∀ᵐ y ∂μ, (ι e) y = (Metric.ball x r).indicator (fun _ ↦ (1 : 𝕜)) y

section BallBanachFunctionSpaceAPI

variable {𝕜 α E : Type*} [RCLike 𝕜] [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Explicit characterization of `IsBallBanachFunctionSpace`. -/
@[grind =]
theorem isBallBanachFunctionSpace_iff (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) :
    IsBallBanachFunctionSpace 𝕜 μ ι ↔
      Function.Injective ι ∧
      (∀ (g : E) (f : α →ₘ[μ] 𝕜), (∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(ι g) x‖) →
        ∃ f' : E, ι f' = f ∧ ‖f'‖ ≤ ‖g‖) ∧
      HasSequentialFatouProperty ι ∧
      (∀ (x : α) (r : ℝ), 0 < r →
        ∃ e : E, ∀ᵐ y ∂μ, (ι e) y = (Metric.ball x r).indicator (fun _ ↦ (1 : 𝕜)) y) :=
  ⟨fun h ↦ ⟨h.injective, h.solid, h.fatou, h.ball_indicator_mem⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- On a proper Borel pseudometric space, every solid BF-space containing all compact indicators
and satisfying `HasSequentialFatouProperty` is a ball Banach function space. -/
theorem IsSolidBFSpace.isBallBanachFunctionSpace_of_properSpace [ProperSpace α] [BorelSpace α]
    (ι : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) [IsSolidBFSpace 𝕜 μ ι] [HasCompactIndicators 𝕜 μ ι]
    (hFatou : HasSequentialFatouProperty ι) :
    IsBallBanachFunctionSpace 𝕜 μ ι where
  injective := IsBFSpace.injective (𝕜 := 𝕜) (μ := μ) (ι := ι)
  solid := IsSolidBFSpace.solid
  fatou := hFatou
  ball_indicator_mem x r _ := by
    obtain ⟨e, he⟩ :=
      HasCompactIndicators.compact_indicator_mem (ι := ι) (isCompact_closedBall x r)
    have hbm : MeasurableSet (Metric.ball x r) := Metric.isOpen_ball.measurableSet
    refine ⟨indicatorMem ι hbm e, ?_⟩
    filter_upwards [coeFn_indicatorMem ι hbm e, he] with y hy hey
    by_cases hyb : y ∈ Metric.ball x r
    · have hycb : y ∈ Metric.closedBall x r := Metric.ball_subset_closedBall hyb
      rw [hy, Set.indicator_of_mem hyb, hey, Set.indicator_of_mem hycb, Set.indicator_of_mem hyb]
    · rw [hy, Set.indicator_of_notMem hyb, Set.indicator_of_notMem hyb]

end BallBanachFunctionSpaceAPI

section BallBanachFunctionSpaceInstances

variable (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [PseudoMetricSpace α] [ProperSpace α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasureOnCompacts μ]

/-- On a proper Borel pseudometric space with finite measure on compacts, `Lp 𝕜 p μ` (`1 ≤ p ≤ ∞`)
is a ball Banach function space. -/
instance instIsBallBanachFunctionSpaceLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBallBanachFunctionSpace 𝕜 μ (lpToAEEqFunLM 𝕜 μ p) where
  injective := IsLuxemburgZaanenBFSpace.injective (𝕜 := 𝕜) (μ := μ)
  solid := IsLuxemburgZaanenBFSpace.solid
  fatou := hasSequentialFatouProperty_lp 𝕜 μ p
  ball_indicator_mem x r _ :=
    ⟨indicatorConstLp p (Metric.isOpen_ball (x := x) (ε := r)).measurableSet
        measure_ball_ne_top (1 : 𝕜),
      indicatorConstLp_coeFn (p := p)
        (hs := (Metric.isOpen_ball (x := x) (ε := r)).measurableSet)
        (hμs := measure_ball_ne_top)⟩

/-- On a proper Borel pseudometric space with finite measure on compacts, `WeightedLpOne 𝕜 μ w` for
any continuous strictly positive weight `w : α → ℝ` is a ball Banach function space. -/
instance instIsBallBanachFunctionSpaceWeightedLpOne {w : α → ℝ}
    (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) :
    IsBallBanachFunctionSpace 𝕜 μ (weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos) where
  injective := weightedLpOneToAEEqFunLM_injective 𝕜 μ hw_cont.measurable hw_pos
  solid := WeightedLpOne.solid hw_cont.measurable hw_pos
  fatou := hasSequentialFatouProperty_weightedLpOne 𝕜 μ hw_cont.measurable hw_pos
  ball_indicator_mem x r _ := by
    have : IsSolidBFSpace 𝕜 μ (weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos) :=
      instIsSolidBFSpaceWeightedLpOne hw_cont hw_pos
    obtain ⟨e, he⟩ := WeightedLpOne.compact_indicator_mem (𝕜 := 𝕜) (μ := μ) hw_cont hw_pos
      Metric.isClosed_closedBall.measurableSet (isCompact_closedBall x r)
    have hbm : MeasurableSet (Metric.ball x r) := Metric.isOpen_ball.measurableSet
    refine ⟨indicatorMem (weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos) hbm e, ?_⟩
    filter_upwards [
      coeFn_indicatorMem (weightedLpOneToAEEqFunLM 𝕜 μ hw_cont.measurable hw_pos) hbm e, he]
      with y hy hey
    by_cases hyb : y ∈ Metric.ball x r
    · have hycb : y ∈ Metric.closedBall x r := Metric.ball_subset_closedBall hyb
      rw [hy, Set.indicator_of_mem hyb, hey, Set.indicator_of_mem hycb, Set.indicator_of_mem hyb]
    · rw [hy, Set.indicator_of_notMem hyb, Set.indicator_of_notMem hyb]

end BallBanachFunctionSpaceInstances

end PaperLib.MeasureTheory
