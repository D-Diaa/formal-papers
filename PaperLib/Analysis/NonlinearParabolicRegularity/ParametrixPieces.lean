module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannAtlas
public import PaperLib.Analysis.NonlinearParabolicRegularity.ChartSobolev
public import PaperLib.Analysis.NonlinearParabolicRegularity.ChartNeumann
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCurry
import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceGreen

/-!
# Parametrix Building Blocks and Interior Pieces

Defines `CollarGridConfig`, normalized collar partition weights `gridPartWeight`,
chart pullback/pushforward operators, and interior whole-space parametrix pieces
with exact PDE commutator identities and lower-order `O(λ^{-1/2} + λ⁻¹)` bounds.
-/

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open PaperLib.PDE
open PaperLib.Analysis.NonlinearParabolicRegularity (NormalCollarChart NormalCollarBounds)
open scoped ContDiff ENNReal RealInnerProductSpace Distributions

namespace TauCeti.PDE

public section

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Collar Grid Configuration and Normalized Partition Weights -/

section CollarGrid

/-- A fine collar covering configuration for a fixed `NeumannAtlas` at grid scale `δ > 0`
and metric oscillation tolerance `ε > 0`. -/
structure CollarGridConfig {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) (δ ε : ℝ) where
  /-- Positive collar grid spacing. -/
  hδ : 0 < δ
  /-- Positive metric oscillation tolerance. -/
  hε : 0 < ε
  /-- Finite set of active collar grid indices in each boundary chart. -/
  S : Fin A.nBdy → Finset (Fin N → ℤ)
  /-- Active collar grid indices lie in the nonnegative normal half-lattice `m₀ ≥ 0`. -/
  hnonneg : ∀ j, ∀ m ∈ S j, 0 ≤ m ⟨0, hN⟩
  /-- Active grid centers lie inside the collar domain `(A.chart j).W`. -/
  hcenter : ∀ j, ∀ m ∈ S j,
    gridCenter δ m ∈ ((A.chart j).W : Set (EuclideanSpace ℝ (Fin N)))
  /-- Active grid cutoff supports lie inside `(A.chart j).W`. -/
  hsupp : ∀ j, ∀ m ∈ S j,
    tsupport (gridEta δ m) ⊆ ((A.chart j).W : Set (EuclideanSpace ℝ (Fin N)))
  /-- Metric oscillation on each active cutoff support is at most `ε`. -/
  hosc : ∀ j, ∀ m ∈ S j, ∀ y ∈ tsupport (gridEta δ m),
    ‖(A.chart j).metricOp y - (A.chart j).metricOp (gridCenter δ m)‖ ≤ ε
  /-- Unnormalized grid weights sum to at least `1` on `(A.chart j).Ψ '' tsupport (A.χBdy j)`. -/
  hsum_ge : ∀ j, ∀ y ∈ (A.chart j).Ψ '' tsupport (A.χBdy j), 0 ≤ y ⟨0, hN⟩ →
    1 ≤ ∑ m ∈ S j, gridWeight δ m y

/-- Normalized collar partition weight `gridWeight δ m y / ∑_{m' ∈ S j} gridWeight δ m' y`.
Never differentiated; multiplies only the right-hand side `f`. -/
def gridPartWeight {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (j : Fin A.nBdy) (m : Fin N → ℤ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  gridWeight δ m y / ∑ m' ∈ cfg.S j, gridWeight δ m' y

theorem measurable_gridPartWeight {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (j : Fin A.nBdy) (m : Fin N → ℤ) :
    Measurable (gridPartWeight cfg j m) :=
  (contDiff_gridWeight δ m).continuous.measurable.div
    (Finset.measurable_sum (cfg.S j) fun m' _ => (contDiff_gridWeight δ m').continuous.measurable)

theorem gridPartWeight_nonneg {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (j : Fin A.nBdy) (m : Fin N → ℤ) (y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ gridPartWeight cfg j m y :=
  div_nonneg (gridWeight_nonneg δ m y) (Finset.sum_nonneg fun m' _ => gridWeight_nonneg δ m' y)

theorem sum_gridPartWeight_le_one {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (j : Fin A.nBdy) (y : EuclideanSpace ℝ (Fin N)) :
    ∑ m ∈ cfg.S j, gridPartWeight cfg j m y ≤ 1 := by
  simp only [gridPartWeight, ← Finset.sum_div]
  by_cases h0 : ∑ m' ∈ cfg.S j, gridWeight δ m' y = 0
  · rw [h0, div_zero]; exact zero_le_one
  · rw [div_self h0]

theorem gridPartWeight_le_one {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (j : Fin A.nBdy) {m : Fin N → ℤ} (hm : m ∈ cfg.S j) (y : EuclideanSpace ℝ (Fin N)) :
    gridPartWeight cfg j m y ≤ 1 :=
  (Finset.single_le_sum (fun m' _ => gridPartWeight_nonneg cfg j m' y) hm).trans
    (sum_gridPartWeight_le_one cfg j y)

theorem sum_gridPartWeight_eq_one {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (j : Fin A.nBdy) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (A.chart j).Ψ '' tsupport (A.χBdy j)) (hy0 : 0 ≤ y ⟨0, hN⟩) :
    ∑ m ∈ cfg.S j, gridPartWeight cfg j m y = 1 := by
  simp only [gridPartWeight, ← Finset.sum_div]
  have hge : 1 ≤ ∑ m' ∈ cfg.S j, gridWeight δ m' y := cfg.hsum_ge j y hy hy0
  exact div_self (by linarith)

@[simp]
theorem gridEta_mul_gridPartWeight {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (j : Fin A.nBdy) (m : Fin N → ℤ) (y : EuclideanSpace ℝ (Fin N)) :
    gridEta δ m y * gridPartWeight cfg j m y = gridPartWeight cfg j m y := by
  by_cases hw : gridWeight δ m y = 0
  · simp [gridPartWeight, hw]
  · have hmem : y ∈ tsupport (gridWeight δ m) := subset_tsupport _ hw
    have h1 : gridEta δ m y = 1 :=
      interior_subset (tsupport_gridWeight_subset_interior_gridEta δ m hmem)
    rw [h1, one_mul]

end CollarGrid

/-! ### Section 2: Generic Spatial/Cylinder Operators and Chart Pushforward/Pullback -/

section SpatialAndChartOps

theorem ae_comp_cyl_of_cov {N k : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {L c : ℝ}
    (h : TauCeti.Wkp.IsChangeOfVariables k U V Φ L c) (T : ℝ)
    {P : EuclideanSpace ℝ (Fin N) × ℝ → Prop}
    (hP : ∀ᵐ z ∂parabolicCylinderMeasure V.1 T, P z) :
    ∀ᵐ z ∂parabolicCylinderMeasure U.1 T, P (Φ z.1, z.2) := by
  classical
  obtain ⟨S, hsub, hSm, hS0⟩ := exists_measurable_superset_of_null hP
  have hS_ae : ∀ᵐ z ∂parabolicCylinderMeasure V.1 T, z ∉ S := by
    rw [ae_iff]; simp only [not_not]; exact hS0
  have hS_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∀ᵐ y ∂volume.restrict V.1, (y, t) ∉ S :=
    Measure.ae_ae_of_ae_prod
      ((measurePreserving_swap_parabolicCylinderMeasure V.1 T).quasiMeasurePreserving.ae hS_ae)
  let Φext : Euc N → Euc N := (U : Set (Euc N)).piecewise Φ fun _ => 0
  have hΦm : Measurable Φext :=
    ContinuousOn.measurable_piecewise h.differentiableOn.continuousOn continuousOn_const
      U.isOpen.measurableSet
  have hS'_meas : MeasurableSet {w : ℝ × Euc N | (Φext w.2, w.1) ∉ S} :=
    (hSm.preimage ((hΦm.comp measurable_snd).prodMk measurable_fst)).compl
  have hS'_prod : ∀ᵐ w ∂(volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict U.1),
      (Φext w.2, w.1) ∉ S :=
    (Measure.ae_prod_iff_ae_ae hS'_meas).2 <| by
      filter_upwards [hS_slice] with t ht
      filter_upwards [h.ae_comp ht, ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
      have hpeq : Φext x = Φ x := Set.piecewise_eq_of_mem _ _ _ (hxU : x ∈ (U : Set (Euc N)))
      simpa [hpeq] using hx
  have hS'_cyl : ∀ᵐ z ∂parabolicCylinderMeasure U.1 T, (Φext z.1, z.2) ∉ S := by
    have hsw := (Measure.measurePreserving_swap (μ := volume.restrict U.1)
      (ν := volume.restrict (Ioo (0 : ℝ) T))).quasiMeasurePreserving.ae hS'_prod
    rw [parabolicCylinderMeasure_def]; exact hsw
  have hqmp_fst : QuasiMeasurePreserving Prod.fst (parabolicCylinderMeasure U.1 T)
      (volume.restrict U.1) := by
    rw [parabolicCylinderMeasure_def]; exact Measure.quasiMeasurePreserving_fst
  filter_upwards [hS'_cyl, hqmp_fst.ae (ae_restrict_mem U.isOpen.measurableSet)] with z hz hzU
  have hpeq : Φext z.1 = Φ z.1 := Set.piecewise_eq_of_mem _ _ _ (hzU : z.1 ∈ (U : Set (Euc N)))
  rw [hpeq] at hz
  by_contra hnot
  exact hz (hsub hnot)

theorem ae_mem_cyl_fst {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ) :
    ∀ᵐ z ∂parabolicCylinderMeasure U.1 T, z.1 ∈ U.1 := by
  have hqmp : QuasiMeasurePreserving Prod.fst (parabolicCylinderMeasure U.1 T)
      (volume.restrict U.1) := by
    rw [parabolicCylinderMeasure_def]; exact Measure.quasiMeasurePreserving_fst
  exact hqmp.ae (ae_restrict_mem U.isOpen.measurableSet)

private lemma memLp_applyBddCLMSpace {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U V : Opens (Euc N)) (p : ℝ≥0∞)
    {B : Euc N → E →L[ℝ] ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hBm : AEStronglyMeasurable B (volume.restrict U.1))
    (hBb : ∀ᵐ x ∂volume.restrict U.1, ‖B x‖ ≤ M)
    (u : Lp E p (volume.restrict U.1)) :
    MemLp (U.1.indicator (fun x => B x (u x))) p (volume.restrict V.1) ∧
      eLpNorm (U.1.indicator (fun x => B x (u x))) p (volume.restrict V.1) ≤
        ENNReal.ofReal M * eLpNorm u p (volume.restrict U.1) := by
  have hasm : AEStronglyMeasurable (fun x => B x (u x)) (volume.restrict U.1) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hBm.prodMk (Lp.aestronglyMeasurable u))
  have hleU : eLpNorm (fun x => B x (u x)) p (volume.restrict U.1) ≤
      ENNReal.ofReal M * eLpNorm u p (volume.restrict U.1) := by
    calc eLpNorm (fun x => B x (u x)) p (volume.restrict U.1)
        ≤ eLpNorm (M • (u : Euc N → E)) p (volume.restrict U.1) :=
          eLpNorm_mono_ae hasm (hBb.mono fun x hx => by
            rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM]
            exact ((B x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
      _ = ‖M‖ₑ * eLpNorm u p (volume.restrict U.1) :=
          eLpNorm_const_smul M (u : Euc N → E) p _
      _ = ENNReal.ofReal M * eLpNorm u p (volume.restrict U.1) := by rw [Real.eNorm_eq_ofReal hM]
  have hmemU : MemLp (fun x => B x (u x)) p (volume.restrict U.1) :=
    hleU.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u))
  have hmemV : MemLp (U.1.indicator (fun x => B x (u x))) p (volume.restrict V.1) :=
    ((memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2 hmemU).restrict V.1
  have h1 : eLpNorm (U.1.indicator (fun x => B x (u x))) p (volume.restrict V.1) ≤
      eLpNorm (fun x => B x (u x)) p (volume.restrict U.1) := by
    calc eLpNorm (U.1.indicator (fun x => B x (u x))) p (volume.restrict V.1)
        ≤ eLpNorm (U.1.indicator (fun x => B x (u x))) p volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (fun x => B x (u x)) p (volume.restrict U.1) :=
          eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet
  exact ⟨hmemV, h1.trans hleU⟩

/-- Pointwise application of a bounded measurable CLM family `B : ℝ^N → E →L[ℝ] ℝ` on `U`,
extended by zero to `V`. -/
def applyBddCLMSpaceL {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U V : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {B : EuclideanSpace ℝ (Fin N) → E →L[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hBm : AEStronglyMeasurable B (volume.restrict U.1))
    (hBb : ∀ᵐ x ∂volume.restrict U.1, ‖B x‖ ≤ M) :
    Lp E p (volume.restrict U.1) →L[ℝ] Lp ℝ p (volume.restrict V.1) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        (memLp_applyBddCLMSpace U V p hM hBm hBb u).1.toLp (U.1.indicator (fun x => B x (u x)))
      map_add' := fun u v => Lp.ext <| by
        filter_upwards [(memLp_applyBddCLMSpace U V p hM hBm hBb (u + v)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_applyBddCLMSpace U V p hM hBm hBb u).1.toLp _)
            ((memLp_applyBddCLMSpace U V p hM hBm hBb v).1.toLp _),
          (memLp_applyBddCLMSpace U V p hM hBm hBb u).1.coeFn_toLp,
          (memLp_applyBddCLMSpace U V p hM hBm hBb v).1.coeFn_toLp,
          ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 (Lp.coeFn_add u v))]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ U.1
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
            h5 hx, Pi.add_apply, map_add]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
            add_zero]
      map_smul' := fun c u => Lp.ext <| by
        filter_upwards [(memLp_applyBddCLMSpace U V p hM hBm hBb (c • u)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_applyBddCLMSpace U V p hM hBm hBb u).1.toLp _),
          (memLp_applyBddCLMSpace U V p hM hBm hBb u).1.coeFn_toLp,
          ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 (Lp.coeFn_smul c u))]
          with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ U.1
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4 hx, Pi.smul_apply, map_smul]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero] }
    M fun u => by
      change ‖(memLp_applyBddCLMSpace U V p hM hBm hBb u).1.toLp _‖ ≤ M * ‖u‖
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_applyBddCLMSpace U V p hM hBm hBb u).1.coeFn_toLp]
      calc (eLpNorm (U.1.indicator (fun x => B x (u x))) p (volume.restrict V.1)).toReal
          ≤ (ENNReal.ofReal M * eLpNorm u p (volume.restrict U.1)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne (Lp.eLpNorm_ne_top u))
              (memLp_applyBddCLMSpace U V p hM hBm hBb u).2
        _ = M * (eLpNorm u p (volume.restrict U.1)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

theorem coeFn_applyBddCLMSpaceL {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U V : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {B : EuclideanSpace ℝ (Fin N) → E →L[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hBm : AEStronglyMeasurable B (volume.restrict U.1))
    (hBb : ∀ᵐ x ∂volume.restrict U.1, ‖B x‖ ≤ M) (u : Lp E p (volume.restrict U.1)) :
    (applyBddCLMSpaceL U V p hM hBm hBb u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict V.1] U.1.indicator (fun x => B x (u x)) :=
  (memLp_applyBddCLMSpace U V p hM hBm hBb u).1.coeFn_toLp

theorem opNorm_applyBddCLMSpaceL_le {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U V : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {B : EuclideanSpace ℝ (Fin N) → E →L[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hBm : AEStronglyMeasurable B (volume.restrict U.1))
    (hBb : ∀ᵐ x ∂volume.restrict U.1, ‖B x‖ ≤ M) :
    ‖applyBddCLMSpaceL U V p hM hBm hBb‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

/-- Restriction of vector-valued `L^p(V; E)` functions to an open subset `U ≤ V`. -/
def restrictVecSpaceL {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Opens (EuclideanSpace ℝ (Fin N))} (hUV : U ≤ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp E p (volume.restrict V.1) →L[ℝ] Lp E p (volume.restrict U.1) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ((Lp.memLp u).mono_measure (Measure.restrict_mono hUV le_rfl)).toLp u
      map_add' := fun u v => Lp.ext <| by
        filter_upwards [((Lp.memLp (u + v)).mono_measure
            (Measure.restrict_mono hUV le_rfl)).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp u).mono_measure (Measure.restrict_mono hUV le_rfl)).toLp u)
            (((Lp.memLp v).mono_measure (Measure.restrict_mono hUV le_rfl)).toLp v),
          ((Lp.memLp u).mono_measure (Measure.restrict_mono hUV le_rfl)).coeFn_toLp,
          ((Lp.memLp v).mono_measure (Measure.restrict_mono hUV le_rfl)).coeFn_toLp,
          ae_restrict_of_ae_restrict_of_subset hUV (Lp.coeFn_add u v)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c u => Lp.ext <| by
        filter_upwards [((Lp.memLp (c • u)).mono_measure
            (Measure.restrict_mono hUV le_rfl)).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp u).mono_measure (Measure.restrict_mono hUV le_rfl)).toLp u),
          ((Lp.memLp u).mono_measure (Measure.restrict_mono hUV le_rfl)).coeFn_toLp,
          ae_restrict_of_ae_restrict_of_subset hUV (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    1 fun u => by
      change ‖((Lp.memLp u).mono_measure (Measure.restrict_mono hUV le_rfl)).toLp u‖ ≤
        1 * ‖u‖
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae ((Lp.memLp u).mono_measure (Measure.restrict_mono hUV le_rfl)).coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl))

theorem coeFn_restrictVecSpaceL {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Opens (EuclideanSpace ℝ (Fin N))} (hUV : U ≤ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : Lp E p (volume.restrict V.1)) :
    (restrictVecSpaceL hUV p u : EuclideanSpace ℝ (Fin N) → E) =ᵐ[volume.restrict U.1] u :=
  ((Lp.memLp u).mono_measure (Measure.restrict_mono hUV le_rfl)).coeFn_toLp

theorem opNorm_restrictVecSpaceL_le {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U V : Opens (EuclideanSpace ℝ (Fin N))} (hUV : U ≤ V) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ‖restrictVecSpaceL (E := E) hUV p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_compLpL_le_of_opNorm {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {M : ℝ} (hM : ‖L‖ ≤ M) (u : Lp X p μ) :
    ‖L.compLpL p μ u‖ ≤ M * ‖u‖ :=
  ((L.compLpL p μ).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (L.norm_compLpL_le.trans hM) (norm_nonneg u))

theorem opNorm_compCovSpaceL_le {N k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U V : Opens (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {L c : ℝ}
    (h : TauCeti.Wkp.IsChangeOfVariables k U V Φ L c) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖compCovSpaceL (E := E) h p‖ ≤ (((ENNReal.ofReal c)⁻¹) ^ (1 / p).toReal).toReal :=
  ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg (norm_compCovSpaceL_le h p)

theorem opNorm_compCovCylL_le {N k : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {L c : ℝ}
    (h : TauCeti.Wkp.IsChangeOfVariables k U V Φ L c) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖compCovCylL h T p‖ ≤ (((ENNReal.ofReal c)⁻¹) ^ (1 / p).toReal).toReal :=
  ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg (norm_compCovCylL_le h T p)

/-- Pullback of a cylinder `L^p(Ω × (0, T))` function weighted by `χ` to the upper half-space
via a collar chart. -/
def chartPullbackCylL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (T : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {χ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hχm : AEStronglyMeasurable χ (volume.restrict Ω.1))
    (hχb : ∀ᵐ x ∂volume.restrict Ω.1, ‖χ x‖ ≤ B) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure
        (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T) :=
  (mulExtZeroCylL (C.W ⊓ upperHalfSpaceOpen N hN) (upperHalfSpaceOpen N hN) T p
      (ψ := fun _ => (1 : ℝ)) zero_le_one aestronglyMeasurable_const
      (ae_of_all _ fun _ => by simp)).comp
    ((compCovCylL (normalCollar_cov_halfSpace_to_domain CB) T p).comp
      (mulExtZeroCylL Ω (C.U ⊓ Ω) T p hB hχm hχb))

private lemma chartPullbackCylL_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (T : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {χ : Euc N → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hχm : AEStronglyMeasurable χ (volume.restrict Ω.1))
    (hχb : ∀ᵐ x ∂volume.restrict Ω.1, ‖χ x‖ ≤ B)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    chartPullbackCylL C CB T p hB hχm hχb f =
      mulExtZeroCylL (C.W ⊓ upperHalfSpaceOpen N hN) (upperHalfSpaceOpen N hN) T p
        (ψ := fun _ => (1 : ℝ)) zero_le_one aestronglyMeasurable_const
        (ae_of_all _ fun _ => by simp)
        (compCovCylL (normalCollar_cov_halfSpace_to_domain CB) T p
          (mulExtZeroCylL Ω (C.U ⊓ Ω) T p hB hχm hχb f)) := rfl

theorem coeFn_chartPullbackCylL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (T : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {χ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hχm : AEStronglyMeasurable χ (volume.restrict Ω.1))
    (hχb : ∀ᵐ x ∂volume.restrict Ω.1, ‖χ x‖ ≤ B)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    (chartPullbackCylL C CB T p hB hχm hχb f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure
        (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T]
        fun z => (C.W ⊓ upperHalfSpaceOpen N hN : Opens (EuclideanSpace ℝ (Fin N))).1.indicator
          (fun y => χ (C.Φ y) * f (C.Φ y, z.2)) z.1 := by
  let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  let H := upperHalfSpaceOpen N hN
  let g1 := mulExtZeroCylL Ω UΩ T p hB hχm hχb f
  let g2 := compCovCylL (normalCollar_cov_halfSpace_to_domain CB) T p g1
  rw [chartPullbackCylL_apply]
  have h1 := coeFn_mulExtZeroCylL WH H T p (ψ := fun _ => (1 : ℝ)) zero_le_one
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) g2
  have h2 := coeFn_compCovCylL (normalCollar_cov_halfSpace_to_domain CB) T p g1
  have h3_UΩ : (g1 : Euc N × ℝ → ℝ) =ᵐ[parabolicCylinderMeasure UΩ.1 T]
      fun z => χ z.1 * f z := by
    filter_upwards [coeFn_mulExtZeroCylL Ω UΩ T p hB hχm hχb f, ae_mem_cyl_fst UΩ T]
      with z hz hzm
    rw [hz, Set.indicator_of_mem hzm.2]
  have h23 : (g2 : Euc N × ℝ → ℝ) =ᵐ[parabolicCylinderMeasure WH.1 T]
      fun z => χ (C.Φ z.1) * f (C.Φ z.1, z.2) := by
    filter_upwards [h2,
      ae_comp_cyl_of_cov (normalCollar_cov_halfSpace_to_domain CB) T h3_UΩ] with z hz1 hz2
    rw [hz1, hz2]
  have hS_meas : MeasurableSet (WH.1 ×ˢ (univ : Set ℝ)) :=
    WH.isOpen.measurableSet.prod MeasurableSet.univ
  have hprod_eq : (volume.prod (volume.restrict (Ioo (0 : ℝ) T))).restrict
      (WH.1 ×ˢ (univ : Set ℝ)) = parabolicCylinderMeasure WH.1 T := by
    rw [parabolicCylinderMeasure_def, ← Measure.prod_restrict, Measure.restrict_univ]
  have hH_le : parabolicCylinderMeasure H.1 T ≤
      volume.prod (volume.restrict (Ioo (0 : ℝ) T)) := by
    rw [parabolicCylinderMeasure_def]; exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have h23' : ∀ᵐ z ∂(volume.prod (volume.restrict (Ioo (0 : ℝ) T))).restrict
      (WH.1 ×ˢ (univ : Set ℝ)), g2 z = χ (C.Φ z.1) * f (C.Φ z.1, z.2) := by
    rw [hprod_eq]; exact h23
  have h23_H : ∀ᵐ z ∂parabolicCylinderMeasure H.1 T,
      z.1 ∈ WH.1 → g2 z = χ (C.Φ z.1) * f (C.Φ z.1, z.2) :=
    Filter.Eventually.mono (ae_mono hH_le ((ae_restrict_iff' hS_meas).1 h23')) fun z hz hx =>
      hz ⟨hx, trivial⟩
  filter_upwards [h1, h23_H] with z hz1 hz2
  rw [hz1]
  by_cases hx : z.1 ∈ (WH : Set (Euc N))
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (s := WH.1) hx, one_mul, hz2 hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (s := WH.1) hx]

theorem norm_chartPullbackCylL_le {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (hcL : CB.cLower = 1 / 2)
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {χ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hχm : AEStronglyMeasurable χ (volume.restrict Ω.1))
    (hχb : ∀ᵐ x ∂volume.restrict Ω.1, ‖χ x‖ ≤ B)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    ‖chartPullbackCylL C CB T p hB hχm hχb f‖ ≤
      (((ENNReal.ofReal (1 / 2 : ℝ))⁻¹) ^ (1 / p).toReal).toReal * B * ‖f‖ := by
  let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  rw [chartPullbackCylL_apply]
  have h1 := norm_mulExtZeroCylL_le WH (upperHalfSpaceOpen N hN) T p (ψ := fun _ => (1 : ℝ))
    zero_le_one aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
    (compCovCylL (normalCollar_cov_halfSpace_to_domain CB) T p
      (mulExtZeroCylL Ω UΩ T p hB hχm hχb f))
  rw [one_mul] at h1
  have h2 := norm_compCovCylL_le (normalCollar_cov_halfSpace_to_domain CB) T p
    (mulExtZeroCylL Ω UΩ T p hB hχm hχb f)
  have h3 := norm_mulExtZeroCylL_le Ω UΩ T p hB hχm hχb f
  exact (h1.trans h2).trans <|
    (mul_le_mul_of_nonneg_left h3 ENNReal.toReal_nonneg).trans_eq (by rw [hcL]; ring)

/-- Spatial pushforward from `L^p(H)` to `L^p(Ω)` via a collar chart and compactly supported
cutoff `ζ`. -/
def chartPushforwardSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ) (hζ_supp : tsupport ζ ⊆ C.W.1) :
    Lp ℝ p (volume.restrict
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      Lp ℝ p (volume.restrict Ω.1) :=
  let hB := exists_bound_of_hasCompactSupport_continuous
    (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp).continuous
    (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp)
  (mulExtZeroSpaceL (C.U ⊓ Ω) Ω p hB.choose_spec.1
      (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp).continuous.aestronglyMeasurable
      (ae_of_all _ hB.choose_spec.2)).comp
    ((compCovSpaceL (normalCollar_cov_domain_to_halfSpace CB) p).comp
      (restrictVecSpaceL (inf_le_right : C.W ⊓ upperHalfSpaceOpen N hN ≤ _) p))

private lemma chartPushforwardSpaceL_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ζ : Euc N → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ C.W.1)
    (u : Lp ℝ p (volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N)))) :
    chartPushforwardSpaceL C CB p hζ_sm hζ_cpt hζ_supp u =
      let hB := exists_bound_of_hasCompactSupport_continuous
        (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp).continuous
        (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp)
      mulExtZeroSpaceL (C.U ⊓ Ω) Ω p hB.choose_spec.1
        (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp).continuous.aestronglyMeasurable
        (ae_of_all _ hB.choose_spec.2)
        (compCovSpaceL (normalCollar_cov_domain_to_halfSpace CB) p
          (restrictVecSpaceL (inf_le_right : C.W ⊓ upperHalfSpaceOpen N hN ≤ _) p u)) := rfl

theorem coeFn_chartPushforwardSpaceL {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ) (hζ_supp : tsupport ζ ⊆ C.W.1)
    (u : Lp ℝ p (volume.restrict
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))))) :
    (chartPushforwardSpaceL C CB p hζ_sm hζ_cpt hζ_supp u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict Ω.1]
        (C.U ⊓ Ω : Opens (EuclideanSpace ℝ (Fin N))).1.indicator
          (fun x => ζ (C.Ψ x) * u (C.Ψ x)) := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  let hB := exists_bound_of_hasCompactSupport_continuous
    (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp).continuous
    (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp)
  rw [chartPushforwardSpaceL_apply]
  have h1 := coeFn_mulExtZeroSpaceL UΩ Ω p hB.choose_spec.1
    (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp).continuous.aestronglyMeasurable
    (ae_of_all _ hB.choose_spec.2)
    (compCovSpaceL (normalCollar_cov_domain_to_halfSpace CB) p
      (restrictVecSpaceL (inf_le_right : WH ≤ _) p u))
  have h2 := ae_restrict_of_ae (s := Ω.1) ((ae_restrict_iff' UΩ.isOpen.measurableSet).1
    (coeFn_compCovSpaceL (normalCollar_cov_domain_to_halfSpace CB) p
      (restrictVecSpaceL (inf_le_right : WH ≤ _) p u)))
  have h3 := ae_restrict_of_ae (s := Ω.1) ((ae_restrict_iff' UΩ.isOpen.measurableSet).1
    ((normalCollar_cov_domain_to_halfSpace CB).ae_comp
      (coeFn_restrictVecSpaceL (inf_le_right : WH ≤ _) p u)))
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1]
  by_cases hxUΩ : x ∈ (UΩ : Set (Euc N))
  · rw [Set.indicator_of_mem hxUΩ, Set.indicator_of_mem (s := UΩ.1) hxUΩ,
      chartCutoffDom_apply_of_mem C ζ hxUΩ.1, hx2 hxUΩ, hx3 hxUΩ]
  · rw [Set.indicator_of_notMem hxUΩ, Set.indicator_of_notMem (s := UΩ.1) hxUΩ]

/-- Cylinder pushforward from `L^p(H × (0, T))` to `L^p(Ω × (0, T))` via a collar chart and
cutoff `ζ`. -/
def chartPushforwardCylL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (T : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ) (hζ_supp : tsupport ζ ⊆ C.W.1) :
    Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure Ω.1 T) :=
  let hB := exists_bound_of_hasCompactSupport_continuous
    (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp).continuous
    (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp)
  (mulExtZeroCylL (C.U ⊓ Ω) Ω T p hB.choose_spec.1
      (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp).continuous.aestronglyMeasurable
      (ae_of_all _ hB.choose_spec.2)).comp
    ((compCovCylL (normalCollar_cov_domain_to_halfSpace CB) T p).comp
      (mulExtZeroCylL (upperHalfSpaceOpen N hN) (C.W ⊓ upperHalfSpaceOpen N hN) T p
        (ψ := fun _ => (1 : ℝ)) zero_le_one aestronglyMeasurable_const
        (ae_of_all _ fun _ => by simp)))

private lemma chartPushforwardCylL_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (T : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ζ : Euc N → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ C.W.1)
    (g : Lp ℝ p (parabolicCylinderMeasure (upperHalfSpaceOpen N hN : Set (Euc N)) T)) :
    chartPushforwardCylL C CB T p hζ_sm hζ_cpt hζ_supp g =
      let hB := exists_bound_of_hasCompactSupport_continuous
        (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp).continuous
        (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp)
      mulExtZeroCylL (C.U ⊓ Ω) Ω T p hB.choose_spec.1
        (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp).continuous.aestronglyMeasurable
        (ae_of_all _ hB.choose_spec.2)
        (compCovCylL (normalCollar_cov_domain_to_halfSpace CB) T p
          (mulExtZeroCylL (upperHalfSpaceOpen N hN) (C.W ⊓ upperHalfSpaceOpen N hN) T p
            (ψ := fun _ => (1 : ℝ)) zero_le_one aestronglyMeasurable_const
            (ae_of_all _ fun _ => by simp) g)) := rfl

theorem coeFn_chartPushforwardCylL {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) (T : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ) (hζ_supp : tsupport ζ ⊆ C.W.1)
    (g : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    (chartPushforwardCylL C CB T p hζ_sm hζ_cpt hζ_supp g :
        EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure Ω.1 T]
        fun z => (C.U ⊓ Ω : Opens (EuclideanSpace ℝ (Fin N))).1.indicator
          (fun x => ζ (C.Ψ x) * g (C.Ψ x, z.2)) z.1 := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  let H := upperHalfSpaceOpen N hN
  let hB := exists_bound_of_hasCompactSupport_continuous
    (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp).continuous
    (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp)
  let g1 := mulExtZeroCylL H WH T p (ψ := fun _ => (1 : ℝ)) zero_le_one
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) g
  let g2 := compCovCylL (normalCollar_cov_domain_to_halfSpace CB) T p g1
  rw [chartPushforwardCylL_apply]
  have h1 := coeFn_mulExtZeroCylL UΩ Ω T p hB.choose_spec.1
    (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp).continuous.aestronglyMeasurable
    (ae_of_all _ hB.choose_spec.2) g2
  have h2 := coeFn_compCovCylL (normalCollar_cov_domain_to_halfSpace CB) T p g1
  have h3_WH : (g1 : Euc N × ℝ → ℝ) =ᵐ[parabolicCylinderMeasure WH.1 T] g := by
    filter_upwards [coeFn_mulExtZeroCylL H WH T p (ψ := fun _ => (1 : ℝ)) zero_le_one
      aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) g, ae_mem_cyl_fst WH T]
      with z hz hzm
    rw [hz, Set.indicator_of_mem hzm.2, one_mul]
  have h23 : (g2 : Euc N × ℝ → ℝ) =ᵐ[parabolicCylinderMeasure UΩ.1 T]
      fun z => g (C.Ψ z.1, z.2) := by
    filter_upwards [h2,
      ae_comp_cyl_of_cov (normalCollar_cov_domain_to_halfSpace CB) T h3_WH] with z hz1 hz2
    rw [hz1, hz2]
  have hS_meas : MeasurableSet (UΩ.1 ×ˢ (univ : Set ℝ)) :=
    UΩ.isOpen.measurableSet.prod MeasurableSet.univ
  have hprod_eq : (volume.prod (volume.restrict (Ioo (0 : ℝ) T))).restrict
      (UΩ.1 ×ˢ (univ : Set ℝ)) = parabolicCylinderMeasure UΩ.1 T := by
    rw [parabolicCylinderMeasure_def, ← Measure.prod_restrict, Measure.restrict_univ]
  have hΩ_le : parabolicCylinderMeasure Ω.1 T ≤
      volume.prod (volume.restrict (Ioo (0 : ℝ) T)) := by
    rw [parabolicCylinderMeasure_def]; exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have h23' : ∀ᵐ z ∂(volume.prod (volume.restrict (Ioo (0 : ℝ) T))).restrict
      (UΩ.1 ×ˢ (univ : Set ℝ)), g2 z = g (C.Ψ z.1, z.2) := by
    rw [hprod_eq]; exact h23
  have h23_Ω : ∀ᵐ z ∂parabolicCylinderMeasure Ω.1 T,
      z.1 ∈ UΩ.1 → g2 z = g (C.Ψ z.1, z.2) :=
    Filter.Eventually.mono (ae_mono hΩ_le ((ae_restrict_iff' hS_meas).1 h23')) fun z hz hx =>
      hz ⟨hx, trivial⟩
  filter_upwards [h1, h23_Ω] with z hz1 hz2
  rw [hz1]
  by_cases hx : z.1 ∈ (UΩ : Set (Euc N))
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (s := UΩ.1) hx,
      chartCutoffDom_apply_of_mem C ζ hx.1, hz2 hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (s := UΩ.1) hx]

theorem valueL_comp_chartPushforwardWkp2L {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ) (hζ_supp : tsupport ζ ⊆ C.W.1)
    (w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2) :
    wkp2ValL Ω p (chartPushforwardWkp2L C CB hpt hζ_sm hζ_cpt hζ_supp w) =
      chartPushforwardSpaceL C CB p hζ_sm hζ_cpt hζ_supp
        (wkp2ValL (upperHalfSpaceOpen N hN) p w) := by
  refine Lp.ext ?_
  rw [wkp2ValL_apply, wkp2ValL_apply]
  exact (value_chartPushforwardWkp2L_ae C CB hpt hζ_sm hζ_cpt hζ_supp w).trans
    (coeFn_chartPushforwardSpaceL C CB p hζ_sm hζ_cpt hζ_supp (TauCeti.Wkp.value 2 w)).symm

theorem curryCylOpenL_chartPushforwardCylL {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2) {T : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ) (hζ_supp : tsupport ζ ⊆ C.W.1)
    (g : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    (chartPushforwardSpaceL C CB p hζ_sm hζ_cpt hζ_supp).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T))
        (curryCylOpenL (upperHalfSpaceOpen N hN) T p g) =
      curryCylOpenL Ω T p (chartPushforwardCylL C CB T p hζ_sm hζ_cpt hζ_supp g) := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  refine eq_curryCylOpenL_of_ae_slice hpt ?_
  have hcyl := slice_ae_of_ae_eq_parabolicCylinderMeasure
    (coeFn_chartPushforwardCylL C CB T p hζ_sm hζ_cpt hζ_supp g)
  filter_upwards [(chartPushforwardSpaceL C CB p hζ_sm hζ_cpt hζ_supp).coeFn_compLpL
      (curryCylOpenL (upperHalfSpaceOpen N hN) T p g),
    coeFn_curryCylOpenL hpt g, hcyl] with t ht1 ht2 ht3
  rw [ht1]
  have h2_cov : ∀ᵐ x ∂volume.restrict Ω.1, x ∈ UΩ.1 →
      (curryCylOpenL (upperHalfSpaceOpen N hN) T p g t : Euc N → ℝ) (C.Ψ x) = g (C.Ψ x, t) :=
    ae_restrict_of_ae ((ae_restrict_iff' UΩ.isOpen.measurableSet).1
      ((normalCollar_cov_domain_to_halfSpace CB).ae_comp
        (ae_restrict_of_ae_restrict_of_subset (inf_le_right : WH ≤ _) ht2)))
  filter_upwards [coeFn_chartPushforwardSpaceL C CB p hζ_sm hζ_cpt hζ_supp _, h2_cov, ht3]
    with x hx1 hx2 hx3
  rw [hx1, hx3]
  by_cases hx : x ∈ (UΩ : Set (Euc N))
  · rw [Set.indicator_of_mem (s := UΩ.1) hx, Set.indicator_of_mem (s := UΩ.1) hx, hx2 hx]
  · rw [Set.indicator_of_notMem (s := UΩ.1) hx, Set.indicator_of_notMem (s := UΩ.1) hx]

private lemma valueL_comp_mulExtZeroWkp2L {N : ℕ} (U V : Opens (Euc N)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ψ : Euc N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hsupp : V.1 ∩ tsupport ψ ⊆ U.1) {B : ℝ} (hB : 0 ≤ B)
    (hψb : ∀ᵐ x ∂volume.restrict U.1, ‖ψ x‖ ≤ B) (u : TauCeti.Wkp volume U p 2) :
    wkp2ValL V p (mulExtZeroWkp2L U V p hψ hcpt hsupp u) =
      mulExtZeroSpaceL U V p hB hψ.continuous.aestronglyMeasurable hψb (wkp2ValL U p u) := by
  refine Lp.ext ?_
  rw [wkp2ValL_apply, wkp2ValL_apply]
  exact (value_mulExtZeroWkp2L_ae U V p hψ hcpt hsupp u).trans
    (coeFn_mulExtZeroSpaceL U V p hB hψ.continuous.aestronglyMeasurable hψb
      (TauCeti.Wkp.value 2 u)).symm

/-- Invertible linear map `DΨ(Φ y)` packaged as a `ContinuousLinearEquiv` at `y ∈ C.W`. -/
def fderivPsiEquivAux {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ C.W.1) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ContinuousLinearEquiv.equivOfInverse (fderiv ℝ C.Ψ (C.Φ y)) (fderiv ℝ C.Φ y)
    (fun v => congrArg (fun L : Euc N →L[ℝ] Euc N => L v) (C.fderiv_Φ_comp_fderiv_Ψ hy))
    (fun v => congrArg (fun L : Euc N →L[ℝ] Euc N => L v) (C.fderiv_Ψ_comp_fderiv_Φ hy))

@[simp]
theorem fderivPsiEquivAux_comp_adjoint {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ C.W.1) :
    ((fderivPsiEquivAux C hy : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
      (fderivPsiEquivAux C hy :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) = C.metricOp y :=
  ContinuousLinearMap.ext fun v => (C.metricOp_apply y v).symm

theorem norm_fderivPsiEquivAux_symm_le {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ C.W.1) :
    ‖((fderivPsiEquivAux C hy).symm :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤ CB.L :=
  CB.norm_fderiv_Φ_le (by norm_num) hy

theorem trace_comp_hess_mulCpt_pointwise {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hAsym : (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).IsSymmetric)
    (c : ℝ) (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gψ gu : EuclideanSpace ℝ (Fin N)) (u : ℝ)
    (D2ψ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (A ∘L (c • H + (innerSL ℝ gψ).smulRight gu +
          (innerSL ℝ gu).smulRight gψ + u • D2ψ)) =
      c * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (A ∘L H) + 2 * ⟪A gψ, gu⟫_ℝ +
        u * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (A ∘L D2ψ) := by
  have hcomp : A ∘L (c • H + (innerSL ℝ gψ).smulRight gu + (innerSL ℝ gu).smulRight gψ +
        u • D2ψ) =
      c • (A ∘L H) + (A ∘L (innerSL ℝ gψ).smulRight gu) +
        (A ∘L (innerSL ℝ gu).smulRight gψ) + u • (A ∘L D2ψ) := by
    ext v; simp [map_smul]
  rw [hcomp]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, smul_eq_mul, trace_comp_smulRight]
  have hs : ⟪gψ, A gu⟫_ℝ = ⟪A gψ, gu⟫_ℝ := (hAsym gψ gu).symm
  rw [hs, real_inner_comm gu (A gψ)]
  ring

theorem norm_laplacian_Psi_le {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ C.U.1) :
    ‖Laplacian.laplacian C.Ψ x‖ ≤ (N : ℝ) * CB.L := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis C.Ψ b]
  calc ‖∑ i : Fin N, iteratedFDeriv ℝ 2 C.Ψ x ![b i, b i]‖
      ≤ ∑ i : Fin N, ‖iteratedFDeriv ℝ 2 C.Ψ x ![b i, b i]‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, CB.L := Finset.sum_le_sum fun i _ => by
        have h1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 C.Ψ x) ![b i, b i]
        have hprod : ∏ j : Fin 2, ‖(![b i, b i] : Fin 2 → Euc N) j‖ = 1 := by
          simp [Fin.prod_univ_two, b.orthonormal.1 i]
        rw [hprod, mul_one] at h1
        exact h1.trans (CB.hΨ_deriv 2 (by omega) le_rfl x hx)
    _ = (N : ℝ) * CB.L := by simp

theorem norm_metricOp_le {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (CB : NormalCollarBounds C 2)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ C.W.1) :
    ‖C.metricOp y‖ ≤ CB.L ^ 2 :=
  CB.norm_metricOp_le (by norm_num) hy

/-- Gradient vanishes outside the topological support of `ψ`. -/
theorem lsu_tsupp_grad_subset {N : ℕ} (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    tsupport (gradient ψ) ⊆ tsupport ψ :=
  closure_minimal (fun x hx => by
    by_contra hnot
    have hev : ψ =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin N) → ℝ) :=
      Filter.mem_of_superset ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot) fun y hy =>
        image_eq_zero_of_notMem_tsupport hy
    have hgrad : gradient ψ x = 0 := by
      rw [gradient, Filter.EventuallyEq.fderiv_eq hev]
      simp
    exact hx hgrad) (isClosed_tsupport ψ)

private lemma hasCompactSupport_gradient {N : ℕ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hcpt : HasCompactSupport ψ) : HasCompactSupport (gradient ψ) :=
  HasCompactSupport.of_support_subset_isCompact hcpt.isCompact
    (subset_tsupport _ |>.trans (lsu_tsupp_grad_subset ψ))

/-- Second derivative `fderiv ℝ (gradient ψ)` vanishes outside `tsupport ψ`. -/
theorem tsupport_fderiv_gradient_subset {N : ℕ} (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    tsupport (fderiv ℝ (gradient ψ)) ⊆ tsupport ψ :=
  closure_minimal (fun x hx => by
    by_contra hnot
    have hev : gradient ψ =ᶠ[𝓝 x] (0 : Euc N → Euc N) :=
      Filter.mem_of_superset ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot) fun y hy =>
        image_eq_zero_of_notMem_tsupport fun hy' => hy (lsu_tsupp_grad_subset ψ hy')
    have hfd : fderiv ℝ (gradient ψ) x = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hev]; simp
    exact hx hfd) (isClosed_tsupport ψ)

private lemma hasCompactSupport_fderiv_gradient {N : ℕ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hcpt : HasCompactSupport ψ) : HasCompactSupport (fderiv ℝ (gradient ψ)) :=
  HasCompactSupport.of_support_subset_isCompact hcpt.isCompact
    (subset_tsupport _ |>.trans (tsupport_fderiv_gradient_subset ψ))

/-- Laplacian vanishes outside `tsupport ψ`. -/
theorem tsupport_laplacian_subset {N : ℕ} (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    tsupport (Laplacian.laplacian ψ) ⊆ tsupport ψ :=
  closure_minimal (fun x hx => by
    by_contra hnot
    have hev : ψ =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin N) → ℝ) :=
      Filter.mem_of_superset ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot) fun y hy =>
        image_eq_zero_of_notMem_tsupport hy
    have hlap : Laplacian.laplacian ψ x = 0 := by
      let b := EuclideanSpace.basisFun (Fin N) ℝ
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ψ b]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev 2).eq_of_nhds]
      change (iteratedFDeriv ℝ 2 (fun _ : Euc N => (0 : ℝ)) x) ![b i, b i] = 0
      rw [iteratedFDeriv_const_of_ne (by decide)]
      simp
    exact hx hlap) (isClosed_tsupport ψ)

private lemma hasCompactSupport_laplacian {N : ℕ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hcpt : HasCompactSupport ψ) : HasCompactSupport (Laplacian.laplacian ψ) :=
  HasCompactSupport.of_support_subset_isCompact hcpt.isCompact
    (subset_tsupport _ |>.trans (tsupport_laplacian_subset ψ))

end SpatialAndChartOps

/-! ### Section 3: Interior Parametrix Pieces and Defect Bounds -/

section InteriorPieces

/-- Interior piece right-hand side `χInt i · f` extended by zero to `ℝ^N × (0, T)`. -/
def intPieceRHSL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) :=
  let hB := exists_bound_of_hasCompactSupport_continuous (A.hχInt_smooth i).continuous
    (A.hχInt_cpt i)
  (extZeroCylOpenL Ω T p).comp
    (smulBddLpL (parabolicCylinderMeasure Ω.1 T) p hB.choose_spec.1
      ((A.hχInt_smooth i).continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hB.choose_spec.2 z.1))

private lemma intPieceRHSL_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    intPieceRHSL A T p i f =
      let hB := exists_bound_of_hasCompactSupport_continuous (A.hχInt_smooth i).continuous
        (A.hχInt_cpt i)
      extZeroCylOpenL Ω T p
        (smulBddLpL (parabolicCylinderMeasure Ω.1 T) p hB.choose_spec.1
          ((A.hχInt_smooth i).continuous.comp continuous_fst).aestronglyMeasurable
          (ae_of_all _ fun z => hB.choose_spec.2 z.1) f) := rfl

private def intPieceEtaSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt) :
    Lp ℝ p (volume.restrict (Set.univ : Set (Euc N))) →L[ℝ]
      Lp ℝ p (volume.restrict Ω.1) :=
  let hB := exists_bound_of_hasCompactSupport_continuous (A.hηInt_smooth i).continuous
    (A.hηInt_cpt i)
  (smulBddLpL (volume.restrict Ω.1) p hB.choose_spec.1
      (A.hηInt_smooth i).continuous.aestronglyMeasurable (ae_of_all _ hB.choose_spec.2)).comp
    (restrictSpaceL Ω p)

private lemma coeFn_intPieceEtaSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt)
    (u : Lp ℝ p (volume.restrict (Set.univ : Set (Euc N)))) :
    (intPieceEtaSpaceL A p i u : Euc N → ℝ) =ᵐ[volume.restrict Ω.1]
      fun x => A.ηInt i x * u x := by
  let hB := exists_bound_of_hasCompactSupport_continuous (A.hηInt_smooth i).continuous
    (A.hηInt_cpt i)
  have h1 := coeFn_smulBddLpL (volume.restrict Ω.1) p hB.choose_spec.1
    (A.hηInt_smooth i).continuous.aestronglyMeasurable (ae_of_all _ hB.choose_spec.2)
    (restrictSpaceL Ω p u)
  filter_upwards [h1, coeFn_restrictSpaceL Ω p u] with x hx1 hx2
  change (smulBddLpL (volume.restrict Ω.1) p hB.choose_spec.1
    (A.hηInt_smooth i).continuous.aestronglyMeasurable (ae_of_all _ hB.choose_spec.2)
    (restrictSpaceL Ω p u) : Euc N → ℝ) x = _
  rw [hx1, smul_eq_mul, hx2]

/-- Interior cutoff multiplication by `ηInt i` from `ℝ^N × (0, T)` to `Ω × (0, T)`. -/
def intPieceEtaCylL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt) :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure Ω.1 T) :=
  let hB := exists_bound_of_hasCompactSupport_continuous (A.hηInt_smooth i).continuous
    (A.hηInt_cpt i)
  (smulBddLpL (parabolicCylinderMeasure Ω.1 T) p hB.choose_spec.1
      ((A.hηInt_smooth i).continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hB.choose_spec.2 z.1)).comp
    (restrictCylOpenL Ω T p)

private lemma coeFn_intPieceEtaCylL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt)
    (g : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)) :
    (intPieceEtaCylL A T p i g : Euc N × ℝ → ℝ) =ᵐ[parabolicCylinderMeasure Ω.1 T]
      fun z => A.ηInt i z.1 * g z := by
  let hB := exists_bound_of_hasCompactSupport_continuous (A.hηInt_smooth i).continuous
    (A.hηInt_cpt i)
  have h1 := coeFn_smulBddLpL (parabolicCylinderMeasure Ω.1 T) p hB.choose_spec.1
    ((A.hηInt_smooth i).continuous.comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun z => hB.choose_spec.2 z.1) (restrictCylOpenL Ω T p g)
  filter_upwards [h1, coeFn_restrictCylOpenL Ω T p g] with z hz1 hz2
  change (smulBddLpL (parabolicCylinderMeasure Ω.1 T) p hB.choose_spec.1
    ((A.hηInt_smooth i).continuous.comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun z => hB.choose_spec.2 z.1) (restrictCylOpenL Ω T p g) :
    Euc N × ℝ → ℝ) z = _
  rw [hz1, smul_eq_mul, hz2]; rfl

/-- Cylinder component of interior parametrix piece `i`. -/
def intPieceCyl {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) (T lam : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (i : Fin A.nInt) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure Ω.1 T) :=
  (intPieceEtaCylL A T p i).comp
    ((wholeSpaceResolventCyl N T lam p hpt).comp (intPieceRHSL A T p i))

private lemma intPieceCyl_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (T lam : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (i : Fin A.nInt) (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    intPieceCyl A T lam p hpt i f =
      intPieceEtaCylL A T p i (wholeSpaceResolventCyl N T lam p hpt (intPieceRHSL A T p i f)) :=
  rfl

/-- Time-derivative component of interior parametrix piece `i`. -/
def intPieceDt {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) (i : Fin A.nInt) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure Ω.1 T) :=
  (intPieceEtaCylL A T p i).comp
    ((wholeSpaceResolventDt N T lam hlam p hpt).comp (intPieceRHSL A T p i))

private lemma intPieceDt_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) (i : Fin A.nInt) (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    intPieceDt A T lam hlam p hpt i f =
      intPieceEtaCylL A T p i
        (wholeSpaceResolventDt N T lam hlam p hpt (intPieceRHSL A T p i f)) := rfl

/-- Bochner `W^{1,p}` component of interior parametrix piece `i`. -/
def intPieceTm {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) (i : Fin A.nInt) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      BochnerW1p T p (Lp ℝ p (volume.restrict Ω.1)) :=
  (bochnerW1pMapL T p (intPieceEtaSpaceL A p i)).comp
    ((wholeSpaceResolventTm N T lam hlam p hpt).comp (intPieceRHSL A T p i))

private lemma intPieceTm_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) (i : Fin A.nInt) (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    intPieceTm A T lam hlam p hpt i f =
      bochnerW1pMapL T p (intPieceEtaSpaceL A p i)
        (wholeSpaceResolventTm N T lam hlam p hpt (intPieceRHSL A T p i f)) := rfl

/-- Spatial `W^{2,p}(Ω)` component of interior parametrix piece `i`. -/
def intPieceSp {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) (i : Fin A.nInt) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((mulExtZeroWkp2L (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i) (A.hηInt_cpt i)
      (fun _ _ => Set.mem_univ _)).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
    ((wholeSpaceResolventSp N T lam hlam p hpt).comp (intPieceRHSL A T p i))

private lemma clm_comp_comp_apply {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Z →L[ℝ] W) (M : Y →L[ℝ] Z) (K : X →L[ℝ] Y) (x : X) :
    (L.comp (M.comp K)) x = L (M (K x)) := rfl

private lemma clm_add_comp_comp_apply {X Y Z₁ Z₂ W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L₁ : Z₁ →L[ℝ] W) (M₁ : Y →L[ℝ] Z₁) (L₂ : Z₂ →L[ℝ] W) (M₂ : Y →L[ℝ] Z₂)
    (K : X →L[ℝ] Y) (x : X) :
    ((L₁.comp (M₁.comp K)) + (L₂.comp (M₂.comp K))) x = L₁ (M₁ (K x)) + L₂ (M₂ (K x)) := rfl

private lemma curryCylOpenL_intPieceEta {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (i : Fin A.nInt)
    (g : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)) :
    (intPieceEtaSpaceL A p i).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (curryCylL N T p g) =
      curryCylOpenL Ω T p (intPieceEtaCylL A T p i g) := by
  refine eq_curryCylOpenL_of_ae_slice hpt ?_
  have hcyl := slice_ae_of_ae_eq_parabolicCylinderMeasure (coeFn_intPieceEtaCylL A T p i g)
  filter_upwards [(intPieceEtaSpaceL A p i).coeFn_compLpL (curryCylL N T p g),
    coeFn_curryCylL hpt g, hcyl] with t ht1 ht2 ht3
  rw [ht1]
  have h2Ω := ae_restrict_of_ae_restrict_of_subset (Set.subset_univ Ω.1) ht2
  filter_upwards [coeFn_intPieceEtaSpaceL A p i (curryCylL N T p g t), h2Ω, ht3]
    with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]

theorem bochnerW1pValue_intPieceTm {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) (i : Fin A.nInt)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bochnerW1pValue (intPieceTm A T lam hlam p hpt.ne i f) =
      curryCylOpenL Ω T p (intPieceCyl A T lam p hpt.ne i f) := by
  have h1 := bochnerW1pValue_bochnerW1pMapL (intPieceEtaSpaceL A p i)
    (wholeSpaceResolventTm N T lam hlam p hpt.ne (intPieceRHSL A T p i f))
  have h2 := bochnerW1pValue_wholeSpaceResolventTm hlam hp1 hpt (intPieceRHSL A T p i f)
  have h3 := curryCylOpenL_intPieceEta A hpt.ne i
    (wholeSpaceResolventCyl N T lam p hpt.ne (intPieceRHSL A T p i f))
  exact (congrArg bochnerW1pValue (intPieceTm_apply A T lam hlam p hpt.ne i f)).trans
    (h1.trans ((congrArg ((intPieceEtaSpaceL A p i).compLpL p (volume.restrict (Ioo (0 : ℝ) T)))
      h2).trans
      (h3.trans (congrArg (curryCylOpenL Ω T p) (intPieceCyl_apply A T lam p hpt.ne i f)).symm)))

theorem bochnerW1pDeriv_intPieceTm {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) (i : Fin A.nInt)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bochnerW1pDeriv (intPieceTm A T lam hlam p hpt.ne i f) =
      curryCylOpenL Ω T p (intPieceDt A T lam hlam p hpt.ne i f) := by
  have h1 := bochnerW1pDeriv_bochnerW1pMapL (intPieceEtaSpaceL A p i)
    (wholeSpaceResolventTm N T lam hlam p hpt.ne (intPieceRHSL A T p i f))
  have h2 := bochnerW1pDeriv_wholeSpaceResolventTm hlam hp1 hpt (intPieceRHSL A T p i f)
  have h3 := curryCylOpenL_intPieceEta A hpt.ne i
    (wholeSpaceResolventDt N T lam hlam p hpt.ne (intPieceRHSL A T p i f))
  exact (congrArg bochnerW1pDeriv (intPieceTm_apply A T lam hlam p hpt.ne i f)).trans
    (h1.trans ((congrArg ((intPieceEtaSpaceL A p i).compLpL p (volume.restrict (Ioo (0 : ℝ) T)))
      h2).trans
      (h3.trans (congrArg (curryCylOpenL Ω T p)
        (intPieceDt_apply A T lam hlam p hpt.ne i f)).symm)))

theorem valueL_compLpL_intPieceSp {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) (i : Fin A.nInt)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    (wkp2ValL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (intPieceSp A T lam hlam p hpt.ne i f) =
      curryCylOpenL Ω T p (intPieceCyl A T lam p hpt.ne i f) := by
  let fI := intPieceRHSL A T p i f
  let uSp := wholeSpaceResolventSp N T lam hlam p hpt.ne fI
  let uCyl := wholeSpaceResolventCyl N T lam p hpt.ne fI
  have hsp_eq : intPieceSp A T lam hlam p hpt.ne i f =
      (mulExtZeroWkp2L (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i) (A.hηInt_cpt i)
        (fun _ _ => Set.mem_univ _)).compLpL p (volume.restrict (Ioo (0 : ℝ) T)) uSp :=
    clm_comp_comp_apply
      ((mulExtZeroWkp2L (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i) (A.hηInt_cpt i)
        (fun _ _ => Set.mem_univ _)).compLpL p (volume.restrict (Ioo (0 : ℝ) T)))
      (wholeSpaceResolventSp N T lam hlam p hpt.ne) (intPieceRHSL A T p i) f
  refine (congrArg ((wkp2ValL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))) hsp_eq).trans ?_
  refine (eq_curryCylOpenL_of_ae_slice hpt.ne ?_).trans
    (congrArg (curryCylOpenL Ω T p) (intPieceCyl_apply A T lam p hpt.ne i f)).symm
  have hcur : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (TauCeti.Wkp.value 2 (uSp t) : Euc N → ℝ)
        =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
        fun x => (uCyl : Euc N × ℝ → ℝ) (x, t) := by
    have h0 := (wkp2ValL (⊤ : Opens (Euc N)) p).coeFn_compLpL
      (wholeSpaceResolventSp N T lam hlam p hpt.ne fI)
    have h0' : (curryCylL N T p (wholeSpaceResolventCyl N T lam p hpt.ne fI) :
          ℝ → Lp ℝ p (volume.restrict (Set.univ : Set (Euc N))))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t => wkp2ValL (⊤ : Opens (Euc N)) p (uSp t) :=
      (valueL_compLpL_wholeSpaceResolventSp hlam hp1 hpt fI) ▸ h0
    filter_upwards [h0', coeFn_curryCylL hpt.ne uCyl] with t ht1 ht2
    have ht1' : (curryCylL N T p uCyl t : Euc N → ℝ) =
        (TauCeti.Wkp.value 2 (uSp t) : Euc N → ℝ) :=
      congrArg (fun g : Lp ℝ p (volume.restrict (Set.univ : Set (Euc N))) => (g : Euc N → ℝ))
        (ht1.trans (wkp2ValL_apply (uSp t)))
    exact ht1' ▸ ht2
  have hcyl := slice_ae_of_ae_eq_parabolicCylinderMeasure (coeFn_intPieceEtaCylL A T p i uCyl)
  filter_upwards [(wkp2ValL Ω p).coeFn_compLpL
      ((mulExtZeroWkp2L (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i) (A.hηInt_cpt i)
        (fun _ _ => Set.mem_univ _)).compLpL p (volume.restrict (Ioo (0 : ℝ) T)) uSp),
    (mulExtZeroWkp2L (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i) (A.hηInt_cpt i)
      (fun _ _ => Set.mem_univ _)).coeFn_compLpL uSp,
    hcur, hcyl] with t h1 h2 h3 h4
  rw [h1, h2, wkp2ValL_apply]
  have hu_t := ae_restrict_of_ae_restrict_of_subset (Set.subset_univ Ω.1) h3
  filter_upwards [value_mulExtZeroWkp2L_ae (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i)
    (A.hηInt_cpt i) (fun _ _ => Set.mem_univ _) (uSp t), hu_t, h4] with x hx1 hx2 hx3
  rw [hx1, hx3]
  simp only [Opens.coe_top, Set.indicator_univ, hx2]

theorem bochnerW1pHasTraceZero_intPieceTm {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤) (i : Fin A.nInt)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bochnerW1pHasTraceZero (intPieceTm A T lam hlam p hpt.ne i f) 0 := by
  let U := bochnerW1pMapL T p (intPieceEtaSpaceL A p i)
    (wholeSpaceResolventTm N T lam hlam p hpt.ne (intPieceRHSL A T p i f))
  have h0 : bochnerW1pHasTraceZero U (intPieceEtaSpaceL A p i 0) :=
    bochnerW1pHasTraceZero_bochnerW1pMapL (intPieceEtaSpaceL A p i)
      (bochnerW1pHasTraceZero_wholeSpaceResolventTm hT hlam hp1 hpt (intPieceRHSL A T p i f))
  have h0' : bochnerW1pHasTraceZero U 0 :=
    Eq.subst (motive := fun x => bochnerW1pHasTraceZero U x)
      (map_zero (intPieceEtaSpaceL A p i)) h0
  exact Eq.subst (motive := fun V => bochnerW1pHasTraceZero V 0)
    (intPieceTm_apply A T lam hlam p hpt.ne i f).symm h0'

theorem isNeumannCompatibleW2p_intPieceSp {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω.1) (A : NeumannAtlas hN Ω) {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (i : Fin A.nInt)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      IsNeumannCompatibleW2p Ω p (intPieceSp A T lam hlam p hpt i f t) := by
  let uSp := wholeSpaceResolventSp N T lam hlam p hpt (intPieceRHSL A T p i f)
  have hsp_eq : intPieceSp A T lam hlam p hpt i f =
      (mulExtZeroWkp2L (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i) (A.hηInt_cpt i)
        (fun _ _ => Set.mem_univ _)).compLpL p (volume.restrict (Ioo (0 : ℝ) T)) uSp :=
    clm_comp_comp_apply
      ((mulExtZeroWkp2L (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i) (A.hηInt_cpt i)
        (fun _ _ => Set.mem_univ _)).compLpL p (volume.restrict (Ioo (0 : ℝ) T)))
      (wholeSpaceResolventSp N T lam hlam p hpt) (intPieceRHSL A T p i) f
  refine Eq.subst (motive := fun U : Lp (TauCeti.Wkp volume Ω p 2) p
      (volume.restrict (Ioo (0 : ℝ) T)) =>
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), IsNeumannCompatibleW2p Ω p (U t))
    hsp_eq.symm ?_
  filter_upwards [(mulExtZeroWkp2L (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i) (A.hηInt_cpt i)
      (fun _ _ => Set.mem_univ _)).coeFn_compLpL uSp] with t ht
  refine Eq.subst (motive := fun w => IsNeumannCompatibleW2p Ω p w) ht.symm ?_
  refine isNeumannCompatibleW2p_interior hΩ (A.hηInt_cpt i).isCompact (A.hηInt_supp i) ?_
  filter_upwards [value_mulExtZeroWkp2L_ae (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i)
    (A.hηInt_cpt i) (fun _ _ => Set.mem_univ _) (uSp t)] with x hx hxK
  rw [hx]
  simp only [Opens.coe_top, Set.indicator_univ, image_eq_zero_of_notMem_tsupport hxK, zero_mul]

private lemma continuous_gradient_of_contDiff {N : ℕ} {ψ : Euc N → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : Continuous (gradient ψ) :=
  (InnerProductSpace.toDual ℝ (Euc N)).symm.continuous.comp (hψ.continuous_fderiv (by simp))

private def intPieceErrGradSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt) :
    Lp (Euc N) p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) →L[ℝ]
      Lp ℝ p (volume.restrict Ω.1) :=
  let g : Euc N → (Euc N →L[ℝ] ℝ) :=
    fun x => (2 : ℝ) • innerSL ℝ (gradient (A.ηInt i) x)
  have hg_cont : Continuous g :=
    ((innerSL ℝ (E := Euc N)).continuous.comp
      (continuous_gradient_of_contDiff (A.hηInt_smooth i))).const_smul (2 : ℝ)
  have hg_cpt : HasCompactSupport g :=
    (hasCompactSupport_gradient (A.hηInt_cpt i)).comp_left
      (g := fun v : Euc N => (2 : ℝ) • innerSL ℝ v) (by simp)
  let hB := exists_bound_of_hasCompactSupport_continuous hg_cont hg_cpt
  applyBddCLMSpaceL (⊤ : Opens (Euc N)) Ω p hB.choose_spec.1
    hg_cont.aestronglyMeasurable (ae_of_all _ hB.choose_spec.2)

private lemma intPieceErrGradSpaceL_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt)
    (u : Lp (Euc N) p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N)))) :
    intPieceErrGradSpaceL A p i u =
      let g : Euc N → (Euc N →L[ℝ] ℝ) :=
        fun x => (2 : ℝ) • innerSL ℝ (gradient (A.ηInt i) x)
      have hg_cont : Continuous g :=
        ((innerSL ℝ (E := Euc N)).continuous.comp
          (continuous_gradient_of_contDiff (A.hηInt_smooth i))).const_smul (2 : ℝ)
      have hg_cpt : HasCompactSupport g :=
        (hasCompactSupport_gradient (A.hηInt_cpt i)).comp_left
          (g := fun v : Euc N => (2 : ℝ) • innerSL ℝ v) (by simp)
      let hB := exists_bound_of_hasCompactSupport_continuous hg_cont hg_cpt
      applyBddCLMSpaceL (⊤ : Opens (Euc N)) Ω p hB.choose_spec.1
        hg_cont.aestronglyMeasurable (ae_of_all _ hB.choose_spec.2) u := rfl

private lemma coeFn_intPieceErrGradSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt)
    (u : Lp (Euc N) p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N)))) :
    (intPieceErrGradSpaceL A p i u : Euc N → ℝ) =ᵐ[volume.restrict Ω.1]
      fun x => 2 * ⟪gradient (A.ηInt i) x, u x⟫_ℝ := by
  rw [intPieceErrGradSpaceL_apply]
  let g : Euc N → (Euc N →L[ℝ] ℝ) :=
    fun x => (2 : ℝ) • innerSL ℝ (gradient (A.ηInt i) x)
  have hg_cont : Continuous g :=
    ((innerSL ℝ (E := Euc N)).continuous.comp
      (continuous_gradient_of_contDiff (A.hηInt_smooth i))).const_smul (2 : ℝ)
  have hg_cpt : HasCompactSupport g :=
    (hasCompactSupport_gradient (A.hηInt_cpt i)).comp_left
      (g := fun v : Euc N => (2 : ℝ) • innerSL ℝ v) (by simp)
  let hB := exists_bound_of_hasCompactSupport_continuous hg_cont hg_cpt
  filter_upwards [coeFn_applyBddCLMSpaceL (⊤ : Opens (Euc N)) Ω p hB.choose_spec.1
    hg_cont.aestronglyMeasurable (ae_of_all _ hB.choose_spec.2) u] with x hx
  have hxtop : x ∈ (⊤ : Opens (Euc N)).1 := trivial
  rw [hx, Set.indicator_of_mem hxtop]
  simp only [g, smul_apply, innerSL_apply_apply, smul_eq_mul]

private def intPieceErrValSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt) :
    Lp ℝ p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) →L[ℝ]
      Lp ℝ p (volume.restrict Ω.1) :=
  have hlap_cont : Continuous (Laplacian.laplacian (A.ηInt i)) :=
    ((A.hηInt_smooth i).of_le (by simp)).continuous_laplacian
  have hlap_cpt : HasCompactSupport (Laplacian.laplacian (A.ηInt i)) :=
    hasCompactSupport_laplacian (A.hηInt_cpt i)
  let hB := exists_bound_of_hasCompactSupport_continuous hlap_cont hlap_cpt
  mulExtZeroSpaceL (⊤ : Opens (Euc N)) Ω p hB.choose_spec.1
    hlap_cont.aestronglyMeasurable (ae_of_all _ hB.choose_spec.2)

private lemma intPieceErrValSpaceL_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt)
    (u : Lp ℝ p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N)))) :
    intPieceErrValSpaceL A p i u =
      have hlap_cont : Continuous (Laplacian.laplacian (A.ηInt i)) :=
        ((A.hηInt_smooth i).of_le (by simp)).continuous_laplacian
      have hlap_cpt : HasCompactSupport (Laplacian.laplacian (A.ηInt i)) :=
        hasCompactSupport_laplacian (A.hηInt_cpt i)
      let hB := exists_bound_of_hasCompactSupport_continuous hlap_cont hlap_cpt
      mulExtZeroSpaceL (⊤ : Opens (Euc N)) Ω p hB.choose_spec.1
        hlap_cont.aestronglyMeasurable (ae_of_all _ hB.choose_spec.2) u := rfl

private lemma coeFn_intPieceErrValSpaceL {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt)
    (u : Lp ℝ p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N)))) :
    (intPieceErrValSpaceL A p i u : Euc N → ℝ) =ᵐ[volume.restrict Ω.1]
      fun x => Laplacian.laplacian (A.ηInt i) x * u x := by
  rw [intPieceErrValSpaceL_apply]
  have hlap_cont : Continuous (Laplacian.laplacian (A.ηInt i)) :=
    ((A.hηInt_smooth i).of_le (by simp)).continuous_laplacian
  have hlap_cpt : HasCompactSupport (Laplacian.laplacian (A.ηInt i)) :=
    hasCompactSupport_laplacian (A.hηInt_cpt i)
  let hB := exists_bound_of_hasCompactSupport_continuous hlap_cont hlap_cpt
  filter_upwards [coeFn_mulExtZeroSpaceL (⊤ : Opens (Euc N)) Ω p hB.choose_spec.1
    hlap_cont.aestronglyMeasurable (ae_of_all _ hB.choose_spec.2) u] with x hx
  rw [hx]
  simp only [Opens.coe_top, Set.indicator_univ]

/-- Lower-order commutator defect of interior parametrix piece `i` in `L^p(0, T; L^p(Ω))`. -/
def intPieceErrCurried {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) (i : Fin A.nInt) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp (Lp ℝ p (volume.restrict Ω.1)) p (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((intPieceErrGradSpaceL A p i).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
    (((wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
      ((wholeSpaceResolventSp N T lam hlam p hpt).comp (intPieceRHSL A T p i))) +
  ((intPieceErrValSpaceL A p i).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
    (((wkp2ValL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
      ((wholeSpaceResolventSp N T lam hlam p hpt).comp (intPieceRHSL A T p i)))

private lemma intPiece_laplacian_commutator {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin A.nInt)
    (u : TauCeti.Wkp volume (⊤ : Opens (Euc N)) p 2) :
    wkpWeakLaplacianL Ω p (mulExtZeroWkp2L (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i)
        (A.hηInt_cpt i) (fun _ _ => Set.mem_univ _) u) =
      intPieceEtaSpaceL A p i (wkpWeakLaplacianUnivL N p u) +
        intPieceErrGradSpaceL A p i (wkp2GradL (⊤ : Opens (Euc N)) p u) +
        intPieceErrValSpaceL A p i (wkp2ValL (⊤ : Opens (Euc N)) p u) := by
  refine Lp.ext ?_
  rw [wkpWeakLaplacianL_apply]
  have hmul_lap := ae_restrict_of_ae_restrict_of_subset (Set.subset_univ Ω.1)
    (wkpWeakLaplacian_mulCptWkp2L_ae (⊤ : Opens (Euc N)) p (A.hηInt_smooth i) (A.hηInt_cpt i) u)
  have hlap_u := ae_restrict_of_ae_restrict_of_subset (Set.subset_univ Ω.1)
    (coeFn_wkpWeakLaplacianUnivL u)
  filter_upwards [wkpWeakLaplacian_mulExtZeroWkp2L_ae (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i)
      (A.hηInt_cpt i) (fun _ _ => Set.mem_univ _) u, hmul_lap, hlap_u,
    Lp.coeFn_add (intPieceEtaSpaceL A p i (wkpWeakLaplacianUnivL N p u) +
      intPieceErrGradSpaceL A p i (wkp2GradL (⊤ : Opens (Euc N)) p u))
      (intPieceErrValSpaceL A p i (wkp2ValL (⊤ : Opens (Euc N)) p u)),
    Lp.coeFn_add (intPieceEtaSpaceL A p i (wkpWeakLaplacianUnivL N p u))
      (intPieceErrGradSpaceL A p i (wkp2GradL (⊤ : Opens (Euc N)) p u)),
    coeFn_intPieceEtaSpaceL A p i (wkpWeakLaplacianUnivL N p u),
    coeFn_intPieceErrGradSpaceL A p i (wkp2GradL (⊤ : Opens (Euc N)) p u),
    coeFn_intPieceErrValSpaceL A p i (wkp2ValL (⊤ : Opens (Euc N)) p u)]
    with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h4, Pi.add_apply, h5, Pi.add_apply, h6, h7, h8]
  simp only [Opens.coe_top, Set.indicator_univ]
  rw [h2, h3, wkp2GradL_apply, wkp2ValL_apply]
  ring

/-- Pointwise composition commutes with `compLpL`. -/
theorem compLpL_comp_eq {α E X Y : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (M : E →L[ℝ] X) (u : Lp E p μ) :
    (L.comp M).compLpL p μ u = L.compLpL p μ (M.compLpL p μ u) := by
  refine Lp.ext ?_
  filter_upwards [(L.comp M).coeFn_compLpL u, L.coeFn_compLpL (M.compLpL p μ u),
    M.coeFn_compLpL u] with t h1 h2 h3
  rw [h1, h2, h3, ContinuousLinearMap.comp_apply]

/-- Pointwise commutator decomposition lifts to `compLpL`. -/
theorem compLpL_add_add_eq {α E X Y : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (M : E →L[ℝ] X) (S₁ S₂ S₃ : E →L[ℝ] Y)
    (hpt : ∀ e : E, L (M e) = S₁ e + S₂ e + S₃ e) (u : Lp E p μ) :
    L.compLpL p μ (M.compLpL p μ u) =
      S₁.compLpL p μ u + (S₂.compLpL p μ u + S₃.compLpL p μ u) := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLpL (M.compLpL p μ u), M.coeFn_compLpL u,
    Lp.coeFn_add (S₁.compLpL p μ u) (S₂.compLpL p μ u + S₃.compLpL p μ u),
    Lp.coeFn_add (S₂.compLpL p μ u) (S₃.compLpL p μ u),
    S₁.coeFn_compLpL u, S₂.coeFn_compLpL u, S₃.coeFn_compLpL u]
    with t h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, Pi.add_apply, h4, Pi.add_apply, h5, h6, h7, hpt (u t), add_assoc]

/-- Abstract PDE commutator cancellation
`S a₀ + λ • S b₀ - (S c₀ + e) + e = S (a₀ + λ • b₀ - c₀)`. -/
theorem clm_pde_sub_add {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : X →L[ℝ] Y) {d v l e : Y}
    {a₀ b₀ c₀ : X} {lam : ℝ} (hd : d = S a₀) (hv : v = S b₀) (hl : l = S c₀ + e) :
    d + lam • v - l + e = S (a₀ + lam • b₀ - c₀) := by
  rw [hd, hv, hl, ← map_smul, ← map_add, map_sub]
  abel

theorem intPiece_pde {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) (i : Fin A.nInt)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bochnerW1pDeriv (intPieceTm A T lam hlam p hpt.ne i f) +
        lam • bochnerW1pValue (intPieceTm A T lam hlam p hpt.ne i f) -
        (wkpWeakLaplacianL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (intPieceSp A T lam hlam p hpt.ne i f) +
        intPieceErrCurried A T lam hlam p hpt.ne i f =
      curryCylOpenL Ω T p (intPieceEtaCylL A T p i (intPieceRHSL A T p i f)) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let fI := intPieceRHSL A T p i f
  let uTm := wholeSpaceResolventTm N T lam hlam p hpt.ne fI
  let uSp := wholeSpaceResolventSp N T lam hlam p hpt.ne fI
  let S := (intPieceEtaSpaceL A p i).compLpL p ν
  have htm_d : bochnerW1pDeriv (intPieceTm A T lam hlam p hpt.ne i f) =
      S (bochnerW1pDeriv uTm) :=
    (congrArg bochnerW1pDeriv (intPieceTm_apply A T lam hlam p hpt.ne i f)).trans
      (bochnerW1pDeriv_bochnerW1pMapL (intPieceEtaSpaceL A p i) uTm)
  have htm_v : bochnerW1pValue (intPieceTm A T lam hlam p hpt.ne i f) =
      S (bochnerW1pValue uTm) :=
    (congrArg bochnerW1pValue (intPieceTm_apply A T lam hlam p hpt.ne i f)).trans
      (bochnerW1pValue_bochnerW1pMapL (intPieceEtaSpaceL A p i) uTm)
  have hlap_eq : (wkpWeakLaplacianL Ω p).compLpL p ν
        (intPieceSp A T lam hlam p hpt.ne i f) =
      S ((wkpWeakLaplacianUnivL N p).compLpL p ν uSp) +
        intPieceErrCurried A T lam hlam p hpt.ne i f := by
    have h1 := compLpL_add_add_eq (μ := ν) (p := p) (wkpWeakLaplacianL Ω p)
      (mulExtZeroWkp2L (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i) (A.hηInt_cpt i)
        (fun _ _ => Set.mem_univ _))
      ((intPieceEtaSpaceL A p i).comp (wkpWeakLaplacianUnivL N p))
      ((intPieceErrGradSpaceL A p i).comp (wkp2GradL (⊤ : Opens (Euc N)) p))
      ((intPieceErrValSpaceL A p i).comp (wkp2ValL (⊤ : Opens (Euc N)) p))
      (fun u => intPiece_laplacian_commutator A i u) uSp
    have hsp_eq : intPieceSp A T lam hlam p hpt.ne i f =
        (mulExtZeroWkp2L (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i) (A.hηInt_cpt i)
          (fun _ _ => Set.mem_univ _)).compLpL p ν uSp :=
      clm_comp_comp_apply
        ((mulExtZeroWkp2L (⊤ : Opens (Euc N)) Ω p (A.hηInt_smooth i) (A.hηInt_cpt i)
          (fun _ _ => Set.mem_univ _)).compLpL p ν)
        (wholeSpaceResolventSp N T lam hlam p hpt.ne) (intPieceRHSL A T p i) f
    have herr_eq : intPieceErrCurried A T lam hlam p hpt.ne i f =
        (intPieceErrGradSpaceL A p i).compLpL p ν
          ((wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p ν uSp) +
        (intPieceErrValSpaceL A p i).compLpL p ν
          ((wkp2ValL (⊤ : Opens (Euc N)) p).compLpL p ν uSp) :=
      clm_add_comp_comp_apply
        ((intPieceErrGradSpaceL A p i).compLpL p ν)
        ((wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p ν)
        ((intPieceErrValSpaceL A p i).compLpL p ν)
        ((wkp2ValL (⊤ : Opens (Euc N)) p).compLpL p ν)
        ((wholeSpaceResolventSp N T lam hlam p hpt.ne).comp (intPieceRHSL A T p i)) f
    have h2 : (((intPieceEtaSpaceL A p i).comp (wkpWeakLaplacianUnivL N p)).compLpL p ν uSp) +
        ((((intPieceErrGradSpaceL A p i).comp (wkp2GradL (⊤ : Opens (Euc N)) p)).compLpL p ν
            uSp) +
          (((intPieceErrValSpaceL A p i).comp (wkp2ValL (⊤ : Opens (Euc N)) p)).compLpL p ν
            uSp)) =
        S ((wkpWeakLaplacianUnivL N p).compLpL p ν uSp) +
          intPieceErrCurried A T lam hlam p hpt.ne i f :=
      congrArg₂ (· + ·)
        (compLpL_comp_eq (intPieceEtaSpaceL A p i) (wkpWeakLaplacianUnivL N p) uSp)
        ((congrArg₂ (· + ·)
          (compLpL_comp_eq (intPieceErrGradSpaceL A p i) (wkp2GradL (⊤ : Opens (Euc N)) p) uSp)
          (compLpL_comp_eq (intPieceErrValSpaceL A p i)
            (wkp2ValL (⊤ : Opens (Euc N)) p) uSp)).trans herr_eq.symm)
    exact (congrArg ((wkpWeakLaplacianL Ω p).compLpL p ν) hsp_eq).trans (h1.trans h2)
  exact (clm_pde_sub_add S htm_d htm_v hlap_eq).trans
    ((congrArg S (wholeSpaceResolvent_pde hlam hp1 hpt fI)).trans
      (curryCylOpenL_intPieceEta A hpt.ne i fI))

theorem exists_norm_intPieceErr_le {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (i : Fin A.nInt) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)),
      ‖intPieceErrCurried A T lam hlam p hpt.ne i f‖ ≤
        C * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ := by
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_grad_wholeSpaceResolventSp_le N hp1 hpt
  let hBχ := exists_bound_of_hasCompactSupport_continuous (A.hχInt_smooth i).continuous
    (A.hχInt_cpt i)
  let Bχ := hBχ.choose
  have hBχ0 : 0 ≤ Bχ := hBχ.choose_spec.1
  let Mg := ‖intPieceErrGradSpaceL A p i‖
  let Mv := ‖intPieceErrValSpaceL A p i‖
  let C : ℝ := (Mg * Cg + Mv) * Bχ + 1
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun {T lam} hlam f => ?_⟩
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let fI := intPieceRHSL A T p i f
  let uSp := wholeSpaceResolventSp N T lam hlam p hpt.ne fI
  have hfI : ‖fI‖ ≤ Bχ * ‖f‖ := by
    let g0 := smulBddLpL (parabolicCylinderMeasure Ω.1 T) p hBχ0
      ((A.hχInt_smooth i).continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hBχ.choose_spec.2 z.1) f
    refine (le_of_eq (congrArg norm (intPieceRHSL_apply A T p i f))).trans ?_
    have h1 := ((extZeroCylOpenL Ω T p).le_opNorm g0).trans
      (mul_le_mul_of_nonneg_right (norm_extZeroCylOpenL_le Ω T p) (norm_nonneg g0))
    rw [one_mul] at h1
    exact h1.trans (norm_smulBddLpL_le (parabolicCylinderMeasure Ω.1 T) p hBχ0
      ((A.hχInt_smooth i).continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hBχ.choose_spec.2 z.1) f)
  have h1 : ‖((intPieceErrGradSpaceL A p i).compLpL p ν)
      (((wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p ν) uSp)‖ ≤
        Mg * (Cg * lam ^ (-1 / 2 : ℝ) * ‖fI‖) :=
    (norm_compLpL_le_of_opNorm (intPieceErrGradSpaceL A p i) le_rfl _).trans
      (mul_le_mul_of_nonneg_left (hCg hlam fI) (norm_nonneg _))
  have h2_val : ‖((wkp2ValL (⊤ : Opens (Euc N)) p).compLpL p ν) uSp‖ ≤
      lam⁻¹ * ‖fI‖ := by
    let uCyl := wholeSpaceResolventCyl N T lam p hpt.ne fI
    refine (le_of_eq (congrArg norm
      (valueL_compLpL_wholeSpaceResolventSp hlam hp1 hpt fI))).trans ?_
    have hc := ((curryCylL N T p).le_opNorm uCyl).trans
      (mul_le_mul_of_nonneg_right (norm_curryCylL_le N T p hpt.ne) (norm_nonneg uCyl))
    rw [one_mul] at hc
    exact hc.trans (((wholeSpaceResolventCyl N T lam p hpt.ne).le_opNorm fI).trans
      (mul_le_mul_of_nonneg_right (norm_wholeSpaceResolventCyl_le hlam hpt.ne) (norm_nonneg fI)))
  have h2 : ‖((intPieceErrValSpaceL A p i).compLpL p ν)
      (((wkp2ValL (⊤ : Opens (Euc N)) p).compLpL p ν) uSp)‖ ≤ Mv * (lam⁻¹ * ‖fI‖) :=
    (norm_compLpL_le_of_opNorm (intPieceErrValSpaceL A p i) le_rfl _).trans
      (mul_le_mul_of_nonneg_left h2_val (norm_nonneg _))
  have hpow : 0 ≤ lam ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hlam.le _
  have hinv : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam.le
  have h3a : Mg * (Cg * lam ^ (-1 / 2 : ℝ) * ‖fI‖) ≤
      Mg * Cg * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖fI‖ := by
    have hle : lam ^ (-1 / 2 : ℝ) ≤ lam ^ (-1 / 2 : ℝ) + lam⁻¹ := le_add_of_nonneg_right hinv
    have hnn : 0 ≤ Mg * Cg := mul_nonneg (norm_nonneg _) hCg0.le
    calc Mg * (Cg * lam ^ (-1 / 2 : ℝ) * ‖fI‖)
        = (Mg * Cg) * lam ^ (-1 / 2 : ℝ) * ‖fI‖ := by ring
      _ ≤ (Mg * Cg) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖fI‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hnn) (norm_nonneg _)
  have h3b : Mv * (lam⁻¹ * ‖fI‖) ≤ Mv * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖fI‖ := by
    have hle : lam⁻¹ ≤ lam ^ (-1 / 2 : ℝ) + lam⁻¹ := le_add_of_nonneg_left hpow
    calc Mv * (lam⁻¹ * ‖fI‖) = Mv * lam⁻¹ * ‖fI‖ := by ring
      _ ≤ Mv * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖fI‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) (norm_nonneg _)
  have herr_eq : intPieceErrCurried A T lam hlam p hpt.ne i f =
      (intPieceErrGradSpaceL A p i).compLpL p ν
        ((wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p ν uSp) +
      (intPieceErrValSpaceL A p i).compLpL p ν
        ((wkp2ValL (⊤ : Opens (Euc N)) p).compLpL p ν uSp) :=
    clm_add_comp_comp_apply
      ((intPieceErrGradSpaceL A p i).compLpL p ν)
      ((wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p ν)
      ((intPieceErrValSpaceL A p i).compLpL p ν)
      ((wkp2ValL (⊤ : Opens (Euc N)) p).compLpL p ν)
      ((wholeSpaceResolventSp N T lam hlam p hpt.ne).comp (intPieceRHSL A T p i)) f
  refine (le_of_eq (congrArg norm herr_eq)).trans ?_
  calc ‖((intPieceErrGradSpaceL A p i).compLpL p ν)
          (((wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p ν) uSp) +
        ((intPieceErrValSpaceL A p i).compLpL p ν)
          (((wkp2ValL (⊤ : Opens (Euc N)) p).compLpL p ν) uSp)‖
      ≤ ‖((intPieceErrGradSpaceL A p i).compLpL p ν)
          (((wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p ν) uSp)‖ +
        ‖((intPieceErrValSpaceL A p i).compLpL p ν)
          (((wkp2ValL (⊤ : Opens (Euc N)) p).compLpL p ν) uSp)‖ := norm_add_le _ _
    _ ≤ Mg * (Cg * lam ^ (-1 / 2 : ℝ) * ‖fI‖) + Mv * (lam⁻¹ * ‖fI‖) :=
        add_le_add h1 h2
    _ ≤ (Mg * Cg + Mv) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖fI‖ :=
        (add_le_add h3a h3b).trans_eq (by ring)
    _ ≤ (Mg * Cg + Mv) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * (Bχ * ‖f‖) :=
        mul_le_mul_of_nonneg_left hfI (by positivity)
    _ ≤ C * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ := by
        have hle : (Mg * Cg + Mv) * Bχ ≤ C := by dsimp only [C]; linarith
        calc (Mg * Cg + Mv) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * (Bχ * ‖f‖)
            = ((Mg * Cg + Mv) * Bχ) * ((lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖) := by ring
          _ ≤ C * ((lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = C * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ := by ring

theorem coeFn_intPieceMain {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin A.nInt)
    (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)) :
    (intPieceEtaCylL A T p i (intPieceRHSL A T p i f) :
        EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T]
        fun z => A.χInt i z.1 * f z := by
  let hBχ := exists_bound_of_hasCompactSupport_continuous (A.hχInt_smooth i).continuous
    (A.hχInt_cpt i)
  have hΩ_le : parabolicCylinderMeasure Ω.1 T ≤
      parabolicCylinderMeasure (Set.univ : Set (Euc N)) T := by
    rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
    exact Measure.prod_mono (Measure.restrict_mono (Set.subset_univ _) le_rfl) le_rfl
  have h2_univ : (intPieceRHSL A T p i f : Euc N × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (Set.univ : Set (Euc N)) T]
        ((Ω : Set (Euc N)) ×ˢ Set.univ).indicator
          (smulBddLpL (parabolicCylinderMeasure Ω.1 T) p hBχ.choose_spec.1
            ((A.hχInt_smooth i).continuous.comp continuous_fst).aestronglyMeasurable
            (ae_of_all _ fun z => hBχ.choose_spec.2 z.1) f : Euc N × ℝ → ℝ) := by
    rw [intPieceRHSL_apply]
    exact coeFn_extZeroCylOpenL Ω T p _
  have h3 := coeFn_smulBddLpL (parabolicCylinderMeasure Ω.1 T) p hBχ.choose_spec.1
    ((A.hχInt_smooth i).continuous.comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun z => hBχ.choose_spec.2 z.1) f
  filter_upwards [coeFn_intPieceEtaCylL A T p i (intPieceRHSL A T p i f),
    ae_mono hΩ_le h2_univ, h3, ae_mem_cyl_fst Ω T] with z hz1 hz2 hz3 hzΩ
  have hz_mem : z ∈ (Ω : Set (Euc N)) ×ˢ (Set.univ : Set ℝ) := ⟨hzΩ, trivial⟩
  rw [hz1, hz2, Set.indicator_of_mem hz_mem, hz3, smul_eq_mul, ← mul_assoc]
  by_cases h0 : A.χInt i z.1 = 0
  · simp [h0]
  · have hη1 : A.ηInt i z.1 = 1 := interior_subset (A.hηInt_one i (subset_tsupport _ h0))
    rw [hη1, one_mul]; rfl

end InteriorPieces

end
end TauCeti.PDE
