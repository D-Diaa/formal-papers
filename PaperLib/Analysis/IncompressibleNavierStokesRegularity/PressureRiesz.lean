module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.TensorDensity
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Riesz-Transform Pressure Construction for $L^4_{t,x}$ Leray–Hopf Weak Solutions

Constructs the global Calderón–Zygmund pressure
$\pi = -\sum_{i,j=0}^2 \mathrm{Re}\bigl(\partial_i \partial_j \Delta^{-1}(u_i u_j)\bigr)$
for a Leray–Hopf weak solution $u$ on $\mathbb{R}^3 \times (0, T)$ satisfying $u \in L^4_{t,x}$,
proving joint space-time measurability, $L^2$ and $L^{3/2}$ space-time integrability, and the
slice-wise self-adjoint pairing identity needed for the full distributional momentum equation.

## Main declarations
* `hessianRealCLM`: real $L^2(\mathbb{R}^3)$ Hessian Fourier multiplier
  $\mathrm{Re}(\partial_i \partial_j \Delta^{-1}(\cdot))$.
* `inner_hessianRealCLM`: symmetry of `hessianRealCLM i j` on $L^2(\mathbb{R}^3; \mathbb{R})$.
* `exists_eLpNorm_hessianRealCLM_le`: $L^p$ boundedness of `hessianRealCLM` for $1 < p < \infty$.
* `exists_subseq_ae_slice_tendsto_l2`: extraction of a subsequence converging in $L^2(\mathbb{R}^3)$
  on almost every time slice from $L^2(\mathbb{R}^3 \times \mathbb{R})$ convergence.
* `exists_sliceLift`: lifting of a bounded operator on $L^2(\mathbb{R}^3)$ to $L^2(\mathbb{R}^3
  \times \mathbb{R})$ acting slice-by-slice in space.
* `memLp_slab_of_lerayHopf_l4`: $L^2$, $L^4$, $L^3$, and quadratic $L^2$ integrability on the slab.
* `exists_rieszPressure_of_lerayHopf_l4`: existence of the jointly measurable pressure $\pi$ in
  $L^2 \cap L^{3/2}$ satisfying the slice Hessian pairing identity.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

/-! ### Real Hessian multiplier on $L^2(\mathbb{R}^3)$ -/

/-- The real $L^2(\mathbb{R}^3)$ Hessian Fourier multiplier
$f \mapsto \mathrm{Re}\bigl(T_{m_{e_i, e_j}}(f)\bigr)$, where
$m_{e_i, e_j}(\xi) = \xi_i \xi_j / \|\xi\|^2$. -/
def hessianRealCLM (i j : Fin 3) :
    Lp ℝ 2 (volume : Measure Vec3) →L[ℝ] Lp ℝ 2 (volume : Measure Vec3) :=
  (Complex.reCLM.compLpL 2 (volume : Measure Vec3)).comp
    (((Lp.fourierMultiplierCLM ℂ
      (TauCeti.hessianSymbolLp (single i (1 : ℝ)) (single j (1 : ℝ)))).restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3)))

lemma hessianRealCLM_def (i j : Fin 3) :
    hessianRealCLM i j =
      (Complex.reCLM.compLpL 2 (volume : Measure Vec3)).comp
        (((Lp.fourierMultiplierCLM ℂ
          (TauCeti.hessianSymbolLp (single i (1 : ℝ)) (single j (1 : ℝ)))).restrictScalars ℝ).comp
          (Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3))) := rfl

lemma hessianRealCLM_apply (i j : Fin 3) (f : Lp ℝ 2 (volume : Measure Vec3)) :
    hessianRealCLM i j f =
      Complex.reCLM.compLpL 2 (volume : Measure Vec3)
        (Lp.fourierMultiplierCLM ℂ
          (TauCeti.hessianSymbolLp (single i (1 : ℝ)) (single j (1 : ℝ)))
          (Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) f)) := rfl

/-- `hessianRealCLM i j` is symmetric with respect to the real $L^2(\mathbb{R}^3)$ inner product. -/
theorem inner_hessianRealCLM (i j : Fin 3) (f g : Lp ℝ 2 (volume : Measure Vec3)) :
    ⟪hessianRealCLM i j f, g⟫ = ⟪f, hessianRealCLM i j g⟫ := by
  set M := Lp.fourierMultiplierCLM (E := Vec3) ℂ
    (TauCeti.hessianSymbolLp (single i (1 : ℝ)) (single j (1 : ℝ)))
  set fc := Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) f
  set gc := Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) g
  have hL : ⟪hessianRealCLM i j f, g⟫ = (inner ℂ gc (M fc)).re := by
    rw [L2.inner_def, L2.inner_def, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
        (L2.integrable_inner (𝕜 := ℂ) gc (M fc))]
    refine integral_congr_ae ?_
    filter_upwards [Complex.reCLM.coeFn_compLpL (M fc),
      Complex.ofRealCLM.coeFn_compLpL g] with x hx1 hx2
    rw [hessianRealCLM_apply, hx1, hx2]
    simp [RCLike.inner_apply, Complex.mul_re, mul_comm]
  have hR : ⟪f, hessianRealCLM i j g⟫ = (inner ℂ (M gc) fc).re := by
    rw [L2.inner_def, L2.inner_def, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
        (L2.integrable_inner (𝕜 := ℂ) (M gc) fc)]
    refine integral_congr_ae ?_
    filter_upwards [Complex.reCLM.coeFn_compLpL (M gc),
      Complex.ofRealCLM.coeFn_compLpL f] with x hx1 hx2
    rw [hessianRealCLM_apply, hx1, hx2]
    simp [RCLike.inner_apply, Complex.mul_re, mul_comm]
  have hadj : ContinuousLinearMap.adjoint M = M := by
    rw [Lp.adjoint_fourierMultiplierCLM, TauCeti.star_hessianSymbolLp]
  rw [hL, hR, ← ContinuousLinearMap.adjoint_inner_right M gc fc, hadj]

/-- Calderón–Zygmund $L^p$ bound for `hessianRealCLM` for every $1 < p < \infty$. -/
theorem exists_eLpNorm_hessianRealCLM_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ (i j : Fin 3) (f : Lp ℝ 2 (volume : Measure Vec3)),
      eLpNorm (hessianRealCLM i j f) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := Vec3) (F := ℂ) hp hp_top
  refine ⟨C * C, fun i j f ↦ ?_⟩
  set fc := Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) f
  set Mf := Lp.fourierMultiplierCLM ℂ
    (TauCeti.hessianSymbolLp (single i (1 : ℝ)) (single j (1 : ℝ))) fc
  have hre : eLpNorm (hessianRealCLM i j f) p volume ≤ eLpNorm Mf p volume := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable (hessianRealCLM i j f)) ?_
    filter_upwards [Complex.reCLM.coeFn_compLpL Mf] with x hx
    rw [hessianRealCLM_apply, hx, Complex.reCLM_apply, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm (Mf x)
  have hriesz : Mf = -TauCeti.rieszTransform ℂ (single i (1 : ℝ))
      (TauCeti.rieszTransform ℂ (single j (1 : ℝ)) fc) := by
    rw [TauCeti.rieszTransform_rieszTransform_apply, neg_neg]
  have hMf : eLpNorm Mf p volume =
      eLpNorm (TauCeti.rieszTransform ℂ (single i (1 : ℝ))
        (TauCeti.rieszTransform ℂ (single j (1 : ℝ)) fc)) p volume := by
    rw [hriesz]
    exact (eLpNorm_congr_ae (Lp.coeFn_neg _)).trans (eLpNorm_neg _ p volume)
  have hfc : eLpNorm fc p volume = eLpNorm f p volume := by
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable fc) (Lp.aestronglyMeasurable f) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL f] with x hx
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  have hnorm_single : ∀ k : Fin 3, (‖single k (1 : ℝ)‖₊ : ℝ≥0∞) = 1 := fun k ↦ by
    have h1 : ‖single k (1 : ℝ)‖ = 1 := by simp
    have h2 : ‖single k (1 : ℝ)‖₊ = 1 := NNReal.eq h1
    rw [h2, ENNReal.coe_one]
  have h1 := hC (single i (1 : ℝ)) (TauCeti.rieszTransform ℂ (single j (1 : ℝ)) fc)
  have h2 := hC (single j (1 : ℝ)) fc
  rw [hnorm_single i, mul_one] at h1
  rw [hnorm_single j, mul_one] at h2
  calc eLpNorm (hessianRealCLM i j f) p volume
      ≤ eLpNorm Mf p volume := hre
    _ = eLpNorm (TauCeti.rieszTransform ℂ (single i (1 : ℝ))
          (TauCeti.rieszTransform ℂ (single j (1 : ℝ)) fc)) p volume := hMf
    _ ≤ (C : ℝ≥0∞) * eLpNorm (TauCeti.rieszTransform ℂ (single j (1 : ℝ)) fc) p volume := h1
    _ ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) * eLpNorm fc p volume) := by gcongr
    _ = ((C * C : ℝ≥0) : ℝ≥0∞) * eLpNorm f p volume := by rw [hfc, ENNReal.coe_mul, mul_assoc]

/-! ### Product-measure helpers and subsequence extraction -/

private lemma ae_ae_swap_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : α × β → Prop} (h : ∀ᵐ z ∂μ.prod ν, p z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) :=
  Measure.ae_ae_of_ae_prod <|
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h

/-- Given a sequence in $L^2(\mathbb{R}^3 \times \mathbb{R})$ converging to $g$, there exists a
strictly increasing subsequence converging to $g$ in $L^2(\mathbb{R}^3)$ on almost every time
slice $t \in \mathbb{R}$. -/
theorem exists_subseq_ae_slice_tendsto_l2 {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → Spacetime3 → E} {g : Spacetime3 → E}
    (hf : ∀ n, MemLp (f n) 2 (volume : Measure Spacetime3))
    (hg : MemLp g 2 (volume : Measure Spacetime3))
    (htend : Tendsto (fun n ↦ eLpNorm (fun z ↦ f n z - g z) 2 (volume : Measure Spacetime3))
      atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ t : ℝ ∂volume,
        Tendsto (fun k ↦ ∫ x : Vec3, ‖f (ns k) (x, t) - g (x, t)‖ ^ 2) atTop (𝓝 0) := by
  let d : ℕ → Spacetime3 → E := fun n z ↦ f n z - g z
  have hd_mem : ∀ n, MemLp (d n) 2 (volume : Measure Spacetime3) := fun n ↦ (hf n).sub hg
  let φ : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ∫⁻ x : Vec3, ‖d n (x, t)‖ₑ ^ (2 : ℝ) ∂volume
  have hφ_meas : ∀ n, AEMeasurable (φ n) volume := fun n ↦ by
    have hmeas : AEMeasurable (fun z : Spacetime3 ↦ ‖d n z‖ₑ ^ (2 : ℝ))
        ((volume : Measure Vec3).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact (hd_mem n).aestronglyMeasurable.eNorm.pow_const (2 : ℝ)
    exact hmeas.lintegral_prod_left'
  have hφ_int : ∀ n, ∫⁻ t : ℝ, φ n t ∂volume =
      eLpNorm (d n) 2 (volume : Measure Spacetime3) ^ 2 := by
    intro n
    have hmeas : AEMeasurable (fun z : Spacetime3 ↦ ‖d n z‖ₑ ^ (2 : ℝ))
        ((volume : Measure Vec3).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact (hd_mem n).aestronglyMeasurable.eNorm.pow_const (2 : ℝ)
    have hprod : ∫⁻ t : ℝ, φ n t ∂volume =
        ∫⁻ z : Spacetime3, ‖d n z‖ₑ ^ (2 : ℝ) ∂volume := by
      rw [Measure.volume_eq_prod]
      exact (lintegral_prod_symm _ hmeas).symm
    rw [hprod, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hd_mem n).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have htend_sq : Tendsto (fun n ↦ ∫⁻ t : ℝ, φ n t ∂volume) atTop (𝓝 0) := by
    simp_rw [hφ_int]
    have hcomp : Tendsto (fun n ↦ eLpNorm (d n) 2 (volume : Measure Spacetime3) ^ 2)
        atTop (𝓝 ((0 : ℝ≥0∞) ^ 2)) :=
      ((ENNReal.continuous_pow 2).tendsto (0 : ℝ≥0∞)).comp htend
    simpa using hcomp
  have hstep : ∀ (k N : ℕ), ∃ m, N < m ∧ ∫⁻ t : ℝ, φ m t ∂volume < (1 / 2 : ℝ≥0∞) ^ k := by
    intro k N
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ k :=
      ENNReal.pow_pos (ENNReal.div_pos one_ne_zero (by norm_num)) k
    have hev : ∀ᶠ n in atTop, ∫⁻ t : ℝ, φ n t ∂volume < (1 / 2 : ℝ≥0∞) ^ k :=
      htend_sq.eventually (Iio_mem_nhds hpos)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    exact ⟨max (N + 1) M, lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _),
      hM _ (le_max_right _ _)⟩
  choose next hnext_gt hnext_lt using hstep
  let ns : ℕ → ℕ := Nat.rec (next 0 0) (fun k prev ↦ next (k + 1) prev)
  have hns_mono : StrictMono ns :=
    strictMono_nat_of_lt_succ fun k ↦ hnext_gt (k + 1) (ns k)
  have hns_lt : ∀ k, ∫⁻ t : ℝ, φ (ns k) t ∂volume < (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    cases k with
    | zero => exact hnext_lt 0 0
    | succ k => exact hnext_lt (k + 1) (ns k)
  have htsum_ne_top : ∫⁻ t : ℝ, (∑' k, φ (ns k) t) ∂volume ≠ ⊤ := by
    rw [lintegral_tsum fun k ↦ hφ_meas (ns k)]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (fun k ↦ (hns_lt k).le))
    rw [ENNReal.tsum_geometric]
    norm_num
  have hae_fin : ∀ᵐ t : ℝ ∂volume, ∑' k, φ (ns k) t < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun k ↦ hφ_meas (ns k)) htsum_ne_top
  have hae_slice : ∀ᵐ t : ℝ ∂volume, ∀ k,
      Integrable (fun x : Vec3 ↦ ‖d (ns k) (x, t)‖ ^ 2) volume := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hint : Integrable (fun z : Spacetime3 ↦ ‖d (ns k) z‖ ^ 2)
        ((volume : Measure Vec3).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact (hd_mem (ns k)).norm.integrable_sq
    exact hint.prod_left_ae
  refine ⟨ns, hns_mono, ?_⟩
  filter_upwards [hae_fin, hae_slice] with t ht_fin ht_int
  have hsumm : Summable (fun k ↦ (φ (ns k) t).toReal) :=
    ENNReal.summable_toReal ht_fin.ne
  have htoReal : Tendsto (fun k ↦ (φ (ns k) t).toReal) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have heq : ∀ k, ∫ x : Vec3, ‖d (ns k) (x, t)‖ ^ 2 = (φ (ns k) t).toReal := fun k ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (ht_int k).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  simpa only [d, heq] using htoReal

/-! ### Lifting bounded spatial $L^2$ operators to space-time $L^2$ -/

private abbrev topVec3 : Opens Vec3 := ⊤

private abbrev topReal : Opens ℝ := ⊤

private abbrev topSpacetime3 : Opens Spacetime3 := ⊤

private lemma topSpacetime3_eq_prod :
    (topSpacetime3 : Set Spacetime3) = (topVec3 : Set Vec3) ×ˢ (topReal : Set ℝ) := by
  ext z; simp

private theorem denseRange_ambientToLp_spacetime :
    DenseRange (TestFunction.ambientToLp 2 (volume : Measure Spacetime3) :
      𝓓(topSpacetime3, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure Spacetime3)) := by
  intro f
  refine (Metric.mem_closure_iff).2 fun ε hε ↦ ?_
  have hε4 : (ENNReal.ofReal (ε / 4)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨g, hgc, hfg, hg_cont, _⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε4
  set K : Set Spacetime3 := tsupport g
  have hK : IsCompact K := hgc
  set M : ℝ := ((volume (cthickening (1 : ℝ) K)) ^ (1 / 2 : ℝ)).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hvol_ne_top : volume (cthickening (1 : ℝ) K) ≠ ⊤ := hK.cthickening.measure_ne_top
  set η : ℝ := (ε / 4) / (M + 1)
  have hη_pos : 0 < η := div_pos (by linarith) (by linarith)
  obtain ⟨φ, hφK, hφdist⟩ := hg_cont.exists_testFunction_dist_le (Ω := topSpacetime3) hK
    Subset.rfl one_pos (subset_univ _) hη_pos
  refine ⟨TestFunction.ambientToLp 2 (volume : Measure Spacetime3) φ, mem_range_self φ, ?_⟩
  have hφ_eLp : eLpNorm (g - ⇑φ) 2 (volume : Measure Spacetime3) ≤ ENNReal.ofReal (ε / 4) := by
    have hbd := eLpNorm_sub_le_of_dist_bdd (volume : Measure Spacetime3)
      (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
      isClosed_cthickening.measurableSet.nullMeasurableSet
      hη_pos.le (hg_cont.sub φ.continuous).aestronglyMeasurable
      (fun z ↦ by rw [dist_comm]; exact hφdist z)
      (fun z hz ↦ self_subset_cthickening K (subset_tsupport g hz))
      (fun z hz ↦ hφK (subset_tsupport φ hz))
    refine hbd.trans ?_
    have hM_eq : (volume (cthickening (1 : ℝ) K)) ^ (1 / (2 : ℝ≥0∞).toReal) =
        ENNReal.ofReal M := by
      simp only [ENNReal.toReal_ofNat, M]
      exact (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol_ne_top)).symm
    rw [hM_eq, ← ENNReal.ofReal_mul hη_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul : η * M ≤ η * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
    refine hmul.trans ?_
    simp [η, div_mul_cancel₀ _ (by linarith : M + 1 ≠ 0)]
  have htot : eLpNorm (⇑f - ⇑φ) 2 (volume : Measure Spacetime3) ≤ ENNReal.ofReal (ε / 2) := by
    have htri : ⇑f - ⇑φ = (⇑f - g) + (g - ⇑φ) := by ext z; simp
    rw [htri]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    refine (add_le_add hfg hφ_eLp).trans ?_
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hdist : dist f (TestFunction.ambientToLp 2 (volume : Measure Spacetime3) φ) ≤ ε / 2 := by
    rw [Lp.dist_edist, Lp.edist_def]
    have hcongr : eLpNorm (⇑f - ⇑(TestFunction.ambientToLp 2 (volume : Measure Spacetime3) φ))
        2 (volume : Measure Spacetime3) =
        eLpNorm (⇑f - ⇑φ) 2 (volume : Measure Spacetime3) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [TestFunction.coeFn_ambientToLp (p := 2)
        (ν := (volume : Measure Spacetime3)) φ] with z hz
      simp [hz]
    rw [hcongr]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le htot
  linarith

private lemma memLp_mul_snd_fst (ψ : 𝓓(topReal, ℝ)) (g : Lp ℝ 2 (volume : Measure Vec3)) :
    MemLp (fun z : Spacetime3 ↦ ψ z.2 * g z.1) 2 (volume : Measure Spacetime3) := by
  have hψ_mem : MemLp (fun t : ℝ ↦ ψ t) 2 (volume : Measure ℝ) :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hmeas : AEStronglyMeasurable (fun z : Spacetime3 ↦ ψ z.2 * g z.1)
      (volume : Measure Spacetime3) := by
    have h1 : AEStronglyMeasurable (fun z : Spacetime3 ↦ ψ z.2)
        ((volume : Measure Vec3).prod (volume : Measure ℝ)) :=
      (ψ.continuous.comp continuous_snd).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z : Spacetime3 ↦ g z.1)
        ((volume : Measure Vec3).prod (volume : Measure ℝ)) :=
      (Lp.aestronglyMeasurable g).comp_fst
    rw [Measure.volume_eq_prod]
    exact h1.mul h2
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas]
  simp only [ENNReal.toReal_ofNat]
  rw [Measure.volume_eq_prod]
  have hprod : ∫⁻ z : Spacetime3, ‖ψ z.2 * g z.1‖ₑ ^ (2 : ℝ)
      ∂((volume : Measure Vec3).prod (volume : Measure ℝ)) =
      (∫⁻ x : Vec3, ‖g x‖ₑ ^ (2 : ℝ) ∂volume) * (∫⁻ t : ℝ, ‖ψ t‖ₑ ^ (2 : ℝ) ∂volume) := by
    have hcongr : (fun z : Spacetime3 ↦ ‖ψ z.2 * g z.1‖ₑ ^ (2 : ℝ)) =
        fun z : Spacetime3 ↦ ‖g z.1‖ₑ ^ (2 : ℝ) * ‖ψ z.2‖ₑ ^ (2 : ℝ) := by
      ext z
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm]
    rw [hcongr]
    exact lintegral_prod_mul ((Lp.aestronglyMeasurable g).eNorm.pow_const (2 : ℝ))
      (ψ.continuous.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))
  rw [hprod]
  have hg_lt : ∫⁻ x : Vec3, ‖g x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    have := (Lp.memLp g).eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable g)] at this
    simpa using this
  have hψ_lt : ∫⁻ t : ℝ, ‖ψ t‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    have := hψ_mem.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hψ_mem.aestronglyMeasurable] at this
    simpa using this
  exact ENNReal.mul_lt_top hg_lt hψ_lt

private lemma ae_slice_memLp_of_memLp {F : Spacetime3 → ℝ}
    (hF : MemLp F 2 (volume : Measure Spacetime3)) :
    ∀ᵐ t : ℝ ∂volume, MemLp (fun x : Vec3 ↦ F (x, t)) 2 (volume : Measure Vec3) := by
  have hint : Integrable (fun z : Spacetime3 ↦ ‖F z‖ ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact hF.norm.integrable_sq
  have hae_meas : ∀ᵐ t : ℝ ∂volume,
      AEStronglyMeasurable (fun x : Vec3 ↦ F (x, t)) (volume : Measure Vec3) := by
    have hF' : AEStronglyMeasurable F ((volume : Measure Vec3).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]; exact hF.aestronglyMeasurable
    obtain ⟨g, hg_meas, hFg⟩ := hF'
    filter_upwards [ae_ae_swap_of_ae_prod hFg] with t ht
    exact ⟨fun x ↦ g (x, t),
      hg_meas.comp_measurable (measurable_id.prodMk measurable_const), ht⟩
  filter_upwards [hae_meas, hint.prod_left_ae] with t ht_meas ht_int
  exact (memLp_two_iff_integrable_sq_norm ht_meas).mpr ht_int

private lemma norm_sq_eq_integral_prod_symm (P : Lp ℝ 2 (volume : Measure Spacetime3)) :
    ‖P‖ ^ 2 = ∫ t : ℝ, ∫ x : Vec3, ‖P (x, t)‖ ^ 2 := by
  set fP : Spacetime3 → ℝ := ⇑P
  have hint : Integrable (fun z : Spacetime3 ↦ ‖fP z‖ ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (Lp.memLp P).norm.integrable_sq
  have h1 : ‖P‖ ^ 2 = ∫ z : Spacetime3, ‖fP z‖ ^ 2 ∂volume := by
    have h2 := MemLp.norm_toLp_sq (Lp.memLp P)
    rw [Lp.toLp_coeFn] at h2
    exact h2
  rw [h1, Measure.volume_eq_prod, integral_prod_symm _ hint]

private lemma norm_le_of_ae_slice_eq
    (T : Lp ℝ 2 (volume : Measure Vec3) →L[ℝ] Lp ℝ 2 (volume : Measure Vec3))
    {G P : Lp ℝ 2 (volume : Measure Spacetime3)}
    (hslice : ∀ᵐ t : ℝ ∂volume,
      ∃ hGt : MemLp (fun x : Vec3 ↦ G (x, t)) 2 (volume : Measure Vec3),
        (fun x : Vec3 ↦ P (x, t)) =ᵐ[volume] T (hGt.toLp _)) :
    ‖P‖ ≤ ‖T‖ * ‖G‖ := by
  have hsq : ‖P‖ ^ 2 ≤ (‖T‖ * ‖G‖) ^ 2 := by
    rw [norm_sq_eq_integral_prod_symm P, mul_pow, norm_sq_eq_integral_prod_symm G,
      ← integral_const_mul]
    have hintP : Integrable (fun t : ℝ ↦ ∫ x : Vec3, ‖P (x, t)‖ ^ 2) volume := by
      have hint : Integrable (fun z : Spacetime3 ↦ ‖P z‖ ^ 2)
          ((volume : Measure Vec3).prod (volume : Measure ℝ)) := by
        rw [← Measure.volume_eq_prod]; exact (Lp.memLp P).norm.integrable_sq
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using hint.integral_norm_prod_right
    have hintG : Integrable (fun t : ℝ ↦ ‖T‖ ^ 2 * ∫ x : Vec3, ‖G (x, t)‖ ^ 2) volume := by
      have hint : Integrable (fun z : Spacetime3 ↦ ‖G z‖ ^ 2)
          ((volume : Measure Vec3).prod (volume : Measure ℝ)) := by
        rw [← Measure.volume_eq_prod]; exact (Lp.memLp G).norm.integrable_sq
      have hG0 : Integrable (fun t : ℝ ↦ ∫ x : Vec3, ‖G (x, t)‖ ^ 2) volume := by
        simpa [Real.norm_of_nonneg (sq_nonneg _)] using hint.integral_norm_prod_right
      exact hG0.const_mul _
    refine integral_mono_ae hintP hintG ?_
    filter_upwards [hslice] with t ⟨hGt, hPt⟩
    have h1 : ∫ x : Vec3, ‖P (x, t)‖ ^ 2 = ‖T (hGt.toLp _)‖ ^ 2 := by
      have hc : ∫ x : Vec3, ‖P (x, t)‖ ^ 2 = ∫ x : Vec3, ‖T (hGt.toLp _) x‖ ^ 2 :=
        integral_congr_ae (hPt.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      rw [hc]
      have h2 := MemLp.norm_toLp_sq (Lp.memLp (T (hGt.toLp _)))
      rw [Lp.toLp_coeFn] at h2
      exact h2.symm
    have h2 : ∫ x : Vec3, ‖G (x, t)‖ ^ 2 = ‖hGt.toLp _‖ ^ 2 := (MemLp.norm_toLp_sq hGt).symm
    rw [h1, h2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  have hnonneg : 0 ≤ ‖T‖ * ‖G‖ := mul_nonneg (norm_nonneg T) (norm_nonneg G)
  nlinarith [norm_nonneg P, sq_nonneg (‖P‖ - ‖T‖ * ‖G‖)]

private lemma exists_sliceLift_prod
    (T : Lp ℝ 2 (volume : Measure Vec3) →L[ℝ] Lp ℝ 2 (volume : Measure Vec3))
    (ψ : 𝓓(topReal, ℝ)) (φ : 𝓓(topVec3, ℝ)) :
    ∃ P : Lp ℝ 2 (volume : Measure Spacetime3),
      ∀ᵐ t : ℝ ∂volume,
        ∃ hGt : MemLp (fun x : Vec3 ↦
            (TestFunction.ambientToLp 2 (volume : Measure Spacetime3)
              (TestFunction.prodSMulCLM ψ topSpacetime3_eq_prod.symm.subset φ) :
                Spacetime3 → ℝ) (x, t))
            2 (volume : Measure Vec3),
          (fun x : Vec3 ↦ P (x, t)) =ᵐ[volume] T (hGt.toLp _) := by
  let g₀ : Lp ℝ 2 (volume : Measure Vec3) :=
    T (TestFunction.ambientToLp 2 (volume : Measure Vec3) φ)
  have hmemP := memLp_mul_snd_fst ψ g₀
  refine ⟨hmemP.toLp _, ?_⟩
  let f := TestFunction.prodSMulCLM ψ topSpacetime3_eq_prod.symm.subset φ
  have hP_ae : ∀ᵐ t : ℝ ∂volume,
      (fun x : Vec3 ↦ hmemP.toLp _ (x, t)) =ᵐ[volume] fun x : Vec3 ↦ ψ t * g₀ x := by
    have h1 : hmemP.toLp _ =ᵐ[(volume : Measure Vec3).prod (volume : Measure ℝ)]
        fun z : Spacetime3 ↦ ψ z.2 * g₀ z.1 := by
      rw [← Measure.volume_eq_prod]; exact hmemP.coeFn_toLp
    exact ae_ae_swap_of_ae_prod h1
  have hG_ae : ∀ᵐ t : ℝ ∂volume,
      (fun x : Vec3 ↦ (TestFunction.ambientToLp 2 (volume : Measure Spacetime3) f :
        Spacetime3 → ℝ) (x, t)) =ᵐ[volume] fun x : Vec3 ↦ ψ t * φ x := by
    have h1 : (TestFunction.ambientToLp 2 (volume : Measure Spacetime3) f :
        Spacetime3 → ℝ) =ᵐ[(volume : Measure Vec3).prod (volume : Measure ℝ)]
        fun z : Spacetime3 ↦ ψ z.2 * φ z.1 := by
      rw [← Measure.volume_eq_prod]
      exact (TestFunction.coeFn_ambientToLp (p := 2) (ν := (volume : Measure Spacetime3)) f).trans
        (Eventually.of_forall fun z ↦ by simp [f, TestFunction.prodSMulCLM_apply])
    exact ae_ae_swap_of_ae_prod h1
  filter_upwards [ae_slice_memLp_of_memLp
      (Lp.memLp (TestFunction.ambientToLp 2 (volume : Measure Spacetime3) f)),
    hP_ae, hG_ae] with t hGt hPt hGt_eq
  refine ⟨hGt, ?_⟩
  have htoLp : hGt.toLp _ = ψ t • TestFunction.ambientToLp 2 (volume : Measure Vec3) φ := by
    apply Lp.ext
    filter_upwards [hGt.coeFn_toLp, hGt_eq, Lp.coeFn_smul (ψ t)
      (TestFunction.ambientToLp 2 (volume : Measure Vec3) φ),
      TestFunction.coeFn_ambientToLp (p := 2) (ν := (volume : Measure Vec3)) φ]
      with x h1 h2 h3 h4
    rw [h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul]
  rw [htoLp, map_smul]
  filter_upwards [hPt, Lp.coeFn_smul (ψ t) g₀] with x hx1 hx2
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul]

private lemma exists_sliceLift_zero
    (T : Lp ℝ 2 (volume : Measure Vec3) →L[ℝ] Lp ℝ 2 (volume : Measure Vec3)) :
    ∃ P : Lp ℝ 2 (volume : Measure Spacetime3),
      ∀ᵐ t : ℝ ∂volume,
        ∃ hGt : MemLp (fun x : Vec3 ↦
            ((0 : Lp ℝ 2 (volume : Measure Spacetime3)) : Spacetime3 → ℝ) (x, t))
            2 (volume : Measure Vec3),
          (fun x : Vec3 ↦ P (x, t)) =ᵐ[volume] T (hGt.toLp _) := by
  refine ⟨0, ?_⟩
  have h0 : ∀ᵐ t : ℝ ∂volume,
      (fun x : Vec3 ↦ ((0 : Lp ℝ 2 (volume : Measure Spacetime3)) : Spacetime3 → ℝ) (x, t))
        =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    have h1 : ((0 : Lp ℝ 2 (volume : Measure Spacetime3)) : Spacetime3 → ℝ) =ᵐ[
        (volume : Measure Vec3).prod (volume : Measure ℝ)] 0 := by
      rw [← Measure.volume_eq_prod]; exact Lp.coeFn_zero ℝ 2 volume
    exact ae_ae_swap_of_ae_prod h1
  filter_upwards [ae_slice_memLp_of_memLp
      (Lp.memLp (0 : Lp ℝ 2 (volume : Measure Spacetime3))), h0] with t hGt ht0
  refine ⟨hGt, ?_⟩
  have hzero_lp : hGt.toLp _ = 0 := by
    apply Lp.ext
    filter_upwards [hGt.coeFn_toLp, ht0, Lp.coeFn_zero ℝ 2 (volume : Measure Vec3)]
      with x h1 h2 h3
    rw [h1]
    exact h2.trans h3.symm
  rw [hzero_lp, map_zero]
  filter_upwards [ht0, Lp.coeFn_zero ℝ 2 (volume : Measure Vec3)] with x h1 h2
  exact h1.trans h2.symm

private lemma exists_sliceLift_add
    (T : Lp ℝ 2 (volume : Measure Vec3) →L[ℝ] Lp ℝ 2 (volume : Measure Vec3))
    {u₁ u₂ P₁ P₂ : Lp ℝ 2 (volume : Measure Spacetime3)}
    (h₁ : ∀ᵐ t : ℝ ∂volume,
      ∃ h1t : MemLp (fun x : Vec3 ↦ u₁ (x, t)) 2 (volume : Measure Vec3),
        (fun x : Vec3 ↦ P₁ (x, t)) =ᵐ[volume] T (h1t.toLp _))
    (h₂ : ∀ᵐ t : ℝ ∂volume,
      ∃ h2t : MemLp (fun x : Vec3 ↦ u₂ (x, t)) 2 (volume : Measure Vec3),
        (fun x : Vec3 ↦ P₂ (x, t)) =ᵐ[volume] T (h2t.toLp _)) :
    ∀ᵐ t : ℝ ∂volume,
      ∃ hGt : MemLp (fun x : Vec3 ↦ (u₁ + u₂) (x, t)) 2 (volume : Measure Vec3),
        (fun x : Vec3 ↦ (P₁ + P₂) (x, t)) =ᵐ[volume] T (hGt.toLp _) := by
  have hP_add : ∀ᵐ t : ℝ ∂volume,
      (fun x : Vec3 ↦ (P₁ + P₂) (x, t)) =ᵐ[volume] fun x ↦ P₁ (x, t) + P₂ (x, t) := by
    have h1 : ⇑(P₁ + P₂) =ᵐ[(volume : Measure Vec3).prod (volume : Measure ℝ)] ⇑P₁ + ⇑P₂ := by
      rw [← Measure.volume_eq_prod]; exact Lp.coeFn_add P₁ P₂
    exact ae_ae_swap_of_ae_prod h1
  have hu_add : ∀ᵐ t : ℝ ∂volume,
      (fun x : Vec3 ↦ (u₁ + u₂) (x, t)) =ᵐ[volume] fun x ↦ u₁ (x, t) + u₂ (x, t) := by
    have h1 : ⇑(u₁ + u₂) =ᵐ[(volume : Measure Vec3).prod (volume : Measure ℝ)] ⇑u₁ + ⇑u₂ := by
      rw [← Measure.volume_eq_prod]; exact Lp.coeFn_add u₁ u₂
    exact ae_ae_swap_of_ae_prod h1
  filter_upwards [ae_slice_memLp_of_memLp (Lp.memLp (u₁ + u₂)), h₁, h₂, hP_add, hu_add]
    with t hGt ⟨h1t, hP1t⟩ ⟨h2t, hP2t⟩ hPa hua
  refine ⟨hGt, ?_⟩
  have htoLp : hGt.toLp _ = h1t.toLp _ + h2t.toLp _ := by
    apply Lp.ext
    filter_upwards [hGt.coeFn_toLp, hua, Lp.coeFn_add (h1t.toLp _) (h2t.toLp _),
      h1t.coeFn_toLp, h2t.coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.add_apply, h4, h5]
  rw [htoLp, map_add]
  filter_upwards [hPa, hP1t, hP2t,
    Lp.coeFn_add (T (h1t.toLp _)) (T (h2t.toLp _))] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, Pi.add_apply]

private lemma exists_sliceLift_smul
    (T : Lp ℝ 2 (volume : Measure Vec3) →L[ℝ] Lp ℝ 2 (volume : Measure Vec3))
    (c : ℝ) {u P : Lp ℝ 2 (volume : Measure Spacetime3)}
    (hu : ∀ᵐ t : ℝ ∂volume,
      ∃ ht : MemLp (fun x : Vec3 ↦ u (x, t)) 2 (volume : Measure Vec3),
        (fun x : Vec3 ↦ P (x, t)) =ᵐ[volume] T (ht.toLp _)) :
    ∀ᵐ t : ℝ ∂volume,
      ∃ hGt : MemLp (fun x : Vec3 ↦ (c • u) (x, t)) 2 (volume : Measure Vec3),
        (fun x : Vec3 ↦ (c • P) (x, t)) =ᵐ[volume] T (hGt.toLp _) := by
  have hP_smul : ∀ᵐ t : ℝ ∂volume,
      (fun x : Vec3 ↦ (c • P) (x, t)) =ᵐ[volume] fun x ↦ c * P (x, t) := by
    have h1 : ⇑(c • P) =ᵐ[(volume : Measure Vec3).prod (volume : Measure ℝ)] c • ⇑P := by
      rw [← Measure.volume_eq_prod]; exact Lp.coeFn_smul c P
    exact ae_ae_swap_of_ae_prod h1
  have hu_smul : ∀ᵐ t : ℝ ∂volume,
      (fun x : Vec3 ↦ (c • u) (x, t)) =ᵐ[volume] fun x ↦ c * u (x, t) := by
    have h1 : ⇑(c • u) =ᵐ[(volume : Measure Vec3).prod (volume : Measure ℝ)] c • ⇑u := by
      rw [← Measure.volume_eq_prod]; exact Lp.coeFn_smul c u
    exact ae_ae_swap_of_ae_prod h1
  filter_upwards [ae_slice_memLp_of_memLp (Lp.memLp (c • u)), hu, hP_smul, hu_smul]
    with t hGt ⟨ht, hPt⟩ hPs hus
  refine ⟨hGt, ?_⟩
  have htoLp : hGt.toLp _ = c • ht.toLp _ := by
    apply Lp.ext
    filter_upwards [hGt.coeFn_toLp, hus, Lp.coeFn_smul c (ht.toLp _), ht.coeFn_toLp]
      with x h1 h2 h3 h4
    rw [h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul]
  rw [htoLp, map_smul]
  filter_upwards [hPs, hPt, Lp.coeFn_smul c (T (ht.toLp _))] with x h1 h2 h3
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul]

private lemma exists_sliceLift_tensorSpan
    (T : Lp ℝ 2 (volume : Measure Vec3) →L[ℝ] Lp ℝ 2 (volume : Measure Vec3))
    {g : 𝓓(topSpacetime3, ℝ)}
    (hg : g ∈ Submodule.span ℝ (range fun p : 𝓓(topReal, ℝ) × 𝓓(topVec3, ℝ) ↦
      TestFunction.prodSMulCLM p.1 topSpacetime3_eq_prod.symm.subset p.2)) :
    ∃ P : Lp ℝ 2 (volume : Measure Spacetime3),
      ∀ᵐ t : ℝ ∂volume,
        ∃ hGt : MemLp (fun x : Vec3 ↦
            (TestFunction.ambientToLp 2 (volume : Measure Spacetime3) g : Spacetime3 → ℝ) (x, t))
            2 (volume : Measure Vec3),
          (fun x : Vec3 ↦ P (x, t)) =ᵐ[volume] T (hGt.toLp _) := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨⟨ψ, φ⟩, rfl⟩
    exact exists_sliceLift_prod T ψ φ
  | zero =>
    simpa only [map_zero] using exists_sliceLift_zero T
  | add x y _ _ ihx ihy =>
    obtain ⟨Px, hPx⟩ := ihx
    obtain ⟨Py, hPy⟩ := ihy
    exact ⟨Px + Py, by simpa only [map_add] using exists_sliceLift_add T hPx hPy⟩
  | smul c x _ ihx =>
    obtain ⟨Px, hPx⟩ := ihx
    exact ⟨c • Px, by simpa only [map_smul] using exists_sliceLift_smul T c hPx⟩

private lemma norm_sub_le_of_ae_slice_eq
    (T : Lp ℝ 2 (volume : Measure Vec3) →L[ℝ] Lp ℝ 2 (volume : Measure Vec3))
    {u₁ u₂ P₁ P₂ : Lp ℝ 2 (volume : Measure Spacetime3)}
    (h₁ : ∀ᵐ t : ℝ ∂volume,
      ∃ h1t : MemLp (fun x : Vec3 ↦ u₁ (x, t)) 2 (volume : Measure Vec3),
        (fun x : Vec3 ↦ P₁ (x, t)) =ᵐ[volume] T (h1t.toLp _))
    (h₂ : ∀ᵐ t : ℝ ∂volume,
      ∃ h2t : MemLp (fun x : Vec3 ↦ u₂ (x, t)) 2 (volume : Measure Vec3),
        (fun x : Vec3 ↦ P₂ (x, t)) =ᵐ[volume] T (h2t.toLp _)) :
    ‖P₁ - P₂‖ ≤ ‖T‖ * ‖u₁ - u₂‖ := by
  refine norm_le_of_ae_slice_eq T ?_
  have hPsub : ∀ᵐ t : ℝ ∂volume,
      (fun x : Vec3 ↦ (P₁ - P₂) (x, t)) =ᵐ[volume] fun x ↦ P₁ (x, t) - P₂ (x, t) := by
    have h1 : ⇑(P₁ - P₂) =ᵐ[(volume : Measure Vec3).prod (volume : Measure ℝ)] ⇑P₁ - ⇑P₂ := by
      rw [← Measure.volume_eq_prod]; exact Lp.coeFn_sub P₁ P₂
    exact ae_ae_swap_of_ae_prod h1
  have husub : ∀ᵐ t : ℝ ∂volume,
      (fun x : Vec3 ↦ (u₁ - u₂) (x, t)) =ᵐ[volume] fun x ↦ u₁ (x, t) - u₂ (x, t) := by
    have h1 : ⇑(u₁ - u₂) =ᵐ[(volume : Measure Vec3).prod (volume : Measure ℝ)] ⇑u₁ - ⇑u₂ := by
      rw [← Measure.volume_eq_prod]; exact Lp.coeFn_sub u₁ u₂
    exact ae_ae_swap_of_ae_prod h1
  filter_upwards [ae_slice_memLp_of_memLp (Lp.memLp (u₁ - u₂)), h₁, h₂, hPsub, husub]
    with t hGt ⟨h1t, hP1t⟩ ⟨h2t, hP2t⟩ hPs huS
  refine ⟨hGt, ?_⟩
  have htoLp : hGt.toLp _ = h1t.toLp _ - h2t.toLp _ := by
    apply Lp.ext
    filter_upwards [hGt.coeFn_toLp, huS, Lp.coeFn_sub (h1t.toLp _) (h2t.toLp _),
      h1t.coeFn_toLp, h2t.coeFn_toLp] with x ha hb hc hd he
    rw [ha, hb, hc, Pi.sub_apply, hd, he]
  rw [htoLp, map_sub]
  filter_upwards [hPs, hP1t, hP2t,
    Lp.coeFn_sub (T (h1t.toLp _)) (T (h2t.toLp _))] with x ha hb hc hd
  rw [ha, hb, hc, hd, Pi.sub_apply]

/-- Any bounded linear operator `T` on $L^2(\mathbb{R}^3; \mathbb{R})$ lifts to act slice-by-slice
on any $F \in L^2(\mathbb{R}^3 \times \mathbb{R}; \mathbb{R})$, preserving joint space-time
measurability and $L^2$ integrability. -/
theorem exists_sliceLift
    (T : Lp ℝ 2 (volume : Measure Vec3) →L[ℝ] Lp ℝ 2 (volume : Measure Vec3))
    (F : Lp ℝ 2 (volume : Measure Spacetime3)) :
    ∃ P : Lp ℝ 2 (volume : Measure Spacetime3),
      ∀ᵐ t : ℝ ∂volume,
        ∃ hFt : MemLp (fun x : Vec3 ↦ F (x, t)) 2 (volume : Measure Vec3),
          (fun x : Vec3 ↦ P (x, t)) =ᵐ[volume] T (hFt.toLp _) := by
  let S : Submodule ℝ 𝓓(topSpacetime3, ℝ) :=
    Submodule.span ℝ (range fun p : 𝓓(topReal, ℝ) × 𝓓(topVec3, ℝ) ↦
      TestFunction.prodSMulCLM p.1 topSpacetime3_eq_prod.symm.subset p.2)
  have hS_dense : Dense (S : Set 𝓓(topSpacetime3, ℝ)) :=
    TestFunction.dense_span_prodSMulCLM topSpacetime3_eq_prod
  let ι : 𝓓(topSpacetime3, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure Spacetime3) :=
    TestFunction.ambientToLp 2 (volume : Measure Spacetime3)
  have himg_dense : Dense (ι '' (S : Set 𝓓(topSpacetime3, ℝ))) :=
    denseRange_ambientToLp_spacetime.dense_image ι.continuous hS_dense
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (himg_dense F)
  choose f hf_mem hf_eq using hu_mem
  choose P hP0 using fun n ↦ exists_sliceLift_tensorSpan T (hf_mem n)
  have hP : ∀ n, ∀ᵐ t : ℝ ∂volume,
      ∃ hnt : MemLp (fun x : Vec3 ↦ u n (x, t)) 2 (volume : Measure Vec3),
        (fun x : Vec3 ↦ P n (x, t)) =ᵐ[volume] T (hnt.toLp _) := fun n ↦ by
    have heq : TestFunction.ambientToLp 2 (volume : Measure Spacetime3) (f n) = u n := hf_eq n
    simpa only [heq] using hP0 n
  have hP_cauchy : CauchySeq P := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hu_cauchy := hu_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hu_cauchy
    obtain ⟨N, hN⟩ := hu_cauchy (ε / (‖T‖ + 1)) (div_pos hε (by linarith [norm_nonneg T]))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := norm_sub_le_of_ae_slice_eq T (hP m) (hP n)
    have h2 : ‖u m - u n‖ < ε / (‖T‖ + 1) := by simpa [dist_eq_norm] using hN m hm n hn
    calc ‖P m - P n‖ ≤ ‖T‖ * ‖u m - u n‖ := h1
      _ ≤ (‖T‖ + 1) * ‖u m - u n‖ := by gcongr; linarith
      _ < (‖T‖ + 1) * (ε / (‖T‖ + 1)) :=
          mul_lt_mul_of_pos_left h2 (by linarith [norm_nonneg T])
      _ = ε := mul_div_cancel₀ ε (by linarith [norm_nonneg T])
  obtain ⟨Plim, hPlim_tend⟩ := cauchySeq_tendsto_of_complete hP_cauchy
  have to_eLp : ∀ (v : ℕ → Lp ℝ 2 (volume : Measure Spacetime3))
      (w : Lp ℝ 2 (volume : Measure Spacetime3)),
      Tendsto v atTop (𝓝 w) →
      Tendsto (fun n ↦ eLpNorm (fun z ↦ v n z - w z) 2 (volume : Measure Spacetime3))
        atTop (𝓝 0) := fun v w hvw ↦ by
    have hnorm : Tendsto (fun n ↦ ‖v n - w‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hvw
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal ‖v n - w‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    refine hofReal.congr fun n ↦ ?_
    rw [ofReal_norm, Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (v n) w] with z hz
    rw [hz, Pi.sub_apply]
  have hu_eLp := to_eLp u F hu_tend
  obtain ⟨ns₁, hns₁_mono, hae_u⟩ := exists_subseq_ae_slice_tendsto_l2
    (fun n ↦ Lp.memLp (u n)) (Lp.memLp F) hu_eLp
  have hP_eLp := to_eLp (fun k ↦ P (ns₁ k)) Plim (hPlim_tend.comp hns₁_mono.tendsto_atTop)
  obtain ⟨ns₂, hns₂_mono, hae_P⟩ := exists_subseq_ae_slice_tendsto_l2
    (fun k ↦ Lp.memLp (P (ns₁ k))) (Lp.memLp Plim) hP_eLp
  let ns : ℕ → ℕ := ns₁ ∘ ns₂
  refine ⟨Plim, ?_⟩
  have hP_all : ∀ᵐ t : ℝ ∂volume, ∀ k,
      ∃ hkt : MemLp (fun x : Vec3 ↦ u (ns k) (x, t)) 2 (volume : Measure Vec3),
        (fun x : Vec3 ↦ P (ns k) (x, t)) =ᵐ[volume] T (hkt.toLp _) :=
    ae_all_iff.mpr fun k ↦ hP (ns k)
  filter_upwards [ae_slice_memLp_of_memLp (Lp.memLp F), ae_slice_memLp_of_memLp (Lp.memLp Plim),
    hP_all, hae_u, hae_P] with t hFt hPt hPkt hut hPt_tend
  refine ⟨hFt, ?_⟩
  choose hkt hPkt_eq using hPkt
  have hut_lp : Tendsto (fun k ↦ (hkt k).toLp _) atTop (𝓝 (hFt.toLp _)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsq : Tendsto (fun k ↦ ∫ x : Vec3, ‖u (ns k) (x, t) - F (x, t)‖ ^ 2) atTop (𝓝 0) :=
      hut.comp hns₂_mono.tendsto_atTop
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : ‖(hkt k).toLp _ - hFt.toLp _‖ ^ 2 =
        ∫ x : Vec3, ‖u (ns k) (x, t) - F (x, t)‖ ^ 2 := by
      rw [← MemLp.toLp_sub (hkt k) hFt, MemLp.norm_toLp_sq]
      rfl
    have hlt : ‖(hkt k).toLp _ - hFt.toLp _‖ ^ 2 < ε ^ 2 := by
      rw [hsub]
      have h1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
      exact h1
    nlinarith [norm_nonneg ((hkt k).toLp _ - hFt.toLp _)]
  have hPt_lp : Tendsto (fun k ↦ T ((hkt k).toLp _)) atTop (𝓝 (hPt.toLp _)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hPt_tend (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : ‖T ((hkt k).toLp _) - hPt.toLp _‖ ^ 2 =
        ∫ x : Vec3, ‖P (ns k) (x, t) - Plim (x, t)‖ ^ 2 := by
      have h1 : ‖T ((hkt k).toLp _) - hPt.toLp _‖ ^ 2 =
          ∫ x : Vec3, ‖(T ((hkt k).toLp _) - hPt.toLp _) x‖ ^ 2 := by
        have h2 := MemLp.norm_toLp_sq (Lp.memLp (T ((hkt k).toLp _) - hPt.toLp _))
        rw [Lp.toLp_coeFn] at h2
        exact h2
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (T ((hkt k).toLp _)) (hPt.toLp _), hPkt_eq k,
        hPt.coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3]
    have hlt : ‖T ((hkt k).toLp _) - hPt.toLp _‖ ^ 2 < ε ^ 2 := by
      rw [hsub]
      have h1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
      exact h1
    nlinarith [norm_nonneg (T ((hkt k).toLp _) - hPt.toLp _)]
  have hT_tend : Tendsto (fun k ↦ T ((hkt k).toLp _)) atTop (𝓝 (T (hFt.toLp _))) :=
    (T.continuous.tendsto _).comp hut_lp
  have heq : hPt.toLp _ = T (hFt.toLp _) := tendsto_nhds_unique hPt_lp hT_tend
  rw [← heq]
  exact hPt.coeFn_toLp.symm

/-! ### Slab integrability and Riesz pressure construction -/

/-- A Leray–Hopf weak solution with $\|u\|^4 \in L^1(\mathbb{R}^3 \times (0, T))$ satisfies
$u \in L^2$, $u \in L^4$, $\|u\|^3 \in L^1$, and $u_i u_j \in L^2$ on
$\mathbb{R}^3 \times (0, T)$. -/
theorem memLp_slab_of_lerayHopf_l4 {T : ℝ} {u₀ : Vec3 → Vec3} {u : Spacetime3 → Vec3}
    (hu : IsLerayHopfWeakSolution T u₀ u)
    (hl4 : IntegrableOn (fun z ↦ ‖u z‖ ^ 4) (univ ×ˢ Ioo 0 T) volume) :
    MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
      MemLp u 4 (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (univ ×ˢ Ioo 0 T) volume ∧
      ∀ i j : Fin 3, MemLp (fun z ↦ u z i * u z j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)) := by
  rw [isLerayHopfWeakSolution_def] at hu
  rcases hu with ⟨hT, -, -, hu_meas, -, -, -, E₀, G, hE₀, hslice, -, -, -, -⟩
  have hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)) := by
    refine (memLp_two_iff_integrable_sq_norm hu_meas).mpr ?_
    refine ⟨(hu_meas.norm.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hprod_rest : volume.restrict (univ ×ˢ Ioo 0 T) =
        (volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod_rest]
    have hmeas_sq : AEMeasurable (fun z : Spacetime3 ↦ ENNReal.ofReal (‖u z‖ ^ 2))
        ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
      rw [← hprod_rest]
      exact (hu_meas.norm.pow 2).aemeasurable.ennreal_ofReal
    rw [lintegral_prod_symm _ hmeas_sq]
    have hbound : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
        ∫⁻ x : Vec3, ENNReal.ofReal (‖u (x, t)‖ ^ 2) ∂volume ≤ ENNReal.ofReal E₀ := by
      filter_upwards [hslice] with t ⟨ht_lp, ht_le, _⟩
      have hint_t : Integrable (fun x : Vec3 ↦ ‖u (x, t)‖ ^ 2) volume := ht_lp.norm.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ht_le
    refine lt_of_le_of_lt (lintegral_mono_ae hbound) ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
  have hu4 : MemLp u 4 (volume.restrict (univ ×ˢ Ioo 0 T)) := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hu_meas]
    simp only [ENNReal.toReal_ofNat]
    have h1 := hl4.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)] at h1
    refine lt_of_eq_of_lt (lintegral_congr fun z ↦ ?_) h1
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_cast
  have hu3 : IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (univ ×ˢ Ioo 0 T) volume := by
    have hdom : Integrable (fun z ↦ (‖u z‖ ^ 2 + ‖u z‖ ^ 4) / 2)
        (volume.restrict (univ ×ˢ Ioo 0 T)) :=
      (hu2.norm.integrable_sq.add hl4).div_const 2
    refine hdom.mono' (hu_meas.norm.pow 3) (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖u z‖ ^ 2 - ‖u z‖), norm_nonneg (u z)]
  have hquad : ∀ i j : Fin 3,
      MemLp (fun z ↦ u z i * u z j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)) := fun i j ↦ by
    have hmeas_ij : AEStronglyMeasurable (fun z ↦ u z i * u z j)
        (volume.restrict (univ ×ˢ Ioo 0 T)) :=
      ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hu_meas).mul
        ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hu_meas)
    refine (memLp_two_iff_integrable_sq hmeas_ij).mpr (hl4.mono' (hmeas_ij.pow 2) ?_)
    refine Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have hi : |u z i| ≤ ‖u z‖ := PiLp.norm_apply_le (u z) i
    have hj : |u z j| ≤ ‖u z‖ := PiLp.norm_apply_le (u z) j
    have hi2 : (u z i) ^ 2 ≤ ‖u z‖ ^ 2 := by
      rw [← sq_abs (u z i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    have hj2 : (u z j) ^ 2 ≤ ‖u z‖ ^ 2 := by
      rw [← sq_abs (u z j)]
      exact pow_le_pow_left₀ (abs_nonneg _) hj 2
    calc (u z i) ^ 2 * (u z j) ^ 2 ≤ ‖u z‖ ^ 2 * ‖u z‖ ^ 2 :=
          mul_le_mul hi2 hj2 (sq_nonneg _) (sq_nonneg _)
      _ = ‖u z‖ ^ 4 := by ring
  exact ⟨hu2, hu4, hu3, hquad⟩

/-- Existence of the Calderón–Zygmund pressure $\pi = -\sum_{i,j} \mathrm{Re}(\partial_i
\partial_j \Delta^{-1}(u_i u_j))$ on $\mathbb{R}^3 \times (0, T)$, with joint space-time
measurability, $L^2$ and $L^{3/2}$ space-time integrability, and the slice-wise Hessian pairing
identity. -/
theorem exists_rieszPressure_of_lerayHopf_l4 {T : ℝ} {u₀ : Vec3 → Vec3} {u : Spacetime3 → Vec3}
    (hu : IsLerayHopfWeakSolution T u₀ u)
    (hl4 : IntegrableOn (fun z ↦ ‖u z‖ ^ 4) (univ ×ˢ Ioo 0 T) volume) :
    ∃ π : Spacetime3 → ℝ,
      AEStronglyMeasurable π (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
      MemLp π 2 (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
      IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (univ ×ˢ Ioo 0 T) volume ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        MemLp (fun x : Vec3 ↦ π (x, t)) 2 (volume : Measure Vec3) ∧
        (∀ i j : Fin 3, MemLp (fun x : Vec3 ↦ u (x, t) i * u (x, t) j) 2 (volume : Measure Vec3)) ∧
        ∀ g : Lp ℝ 2 (volume : Measure Vec3),
          ∫ x : Vec3, π (x, t) * g x =
            -∑ i : Fin 3, ∑ j : Fin 3,
              ∫ x : Vec3, (u (x, t) i * u (x, t) j) * hessianRealCLM i j g x := by
  obtain ⟨_, _, hu3, hquad⟩ := memLp_slab_of_lerayHopf_l4 hu hl4
  set Q : Set Spacetime3 := univ ×ˢ Ioo 0 T
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ.prod measurableSet_Ioo
  let Fext : Fin 3 → Fin 3 → Spacetime3 → ℝ := fun i j ↦ Q.indicator (fun z ↦ u z i * u z j)
  have hFext_mem : ∀ i j, MemLp (Fext i j) 2 (volume : Measure Spacetime3) := fun i j ↦
    (memLp_indicator_iff_restrict hQ_meas.nullMeasurableSet).mpr (hquad i j)
  let Flp : Fin 3 → Fin 3 → Lp ℝ 2 (volume : Measure Spacetime3) :=
    fun i j ↦ (hFext_mem i j).toLp (Fext i j)
  have hlift : ∀ i j : Fin 3, ∃ P : Lp ℝ 2 (volume : Measure Spacetime3),
      ∀ᵐ t : ℝ ∂volume,
        ∃ hFt : MemLp (fun x : Vec3 ↦ Flp i j (x, t)) 2 (volume : Measure Vec3),
          (fun x : Vec3 ↦ P (x, t)) =ᵐ[volume] (-hessianRealCLM i j) (hFt.toLp _) :=
    fun i j ↦ exists_sliceLift (-hessianRealCLM i j) (Flp i j)
  choose P hP using hlift
  let πlp : Lp ℝ 2 (volume : Measure Spacetime3) := ∑ i : Fin 3, ∑ j : Fin 3, P i j
  let π : Spacetime3 → ℝ := fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, P i j z
  have hπ_ae_lp : π =ᵐ[volume] ⇑πlp := by
    have h1 := Lp.coeFn_finsetSum Finset.univ fun i : Fin 3 ↦ ∑ j : Fin 3, P i j
    have h2 : ∀ i : Fin 3, ⇑(∑ j : Fin 3, P i j) =ᵐ[volume] fun z ↦ ∑ j : Fin 3, P i j z :=
      fun i ↦ by
        filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j : Fin 3 ↦ P i j] with z hz
        simpa using hz
    filter_upwards [h1, ae_all_iff.mpr h2] with z hz1 hz2
    simp only [π, πlp, hz1, Finset.sum_apply, hz2]
  have hπ_mem_vol : MemLp π 2 (volume : Measure Spacetime3) := (Lp.memLp πlp).ae_eq hπ_ae_lp.symm
  have hπ_mem_Q : MemLp π 2 (volume.restrict Q) := hπ_mem_vol.restrict Q
  have hπ_meas : AEStronglyMeasurable π (volume.restrict Q) := hπ_mem_Q.aestronglyMeasurable
  have hFlp_slice : ∀ i j : Fin 3, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
      (fun x : Vec3 ↦ Flp i j (x, t)) =ᵐ[volume] fun x ↦ u (x, t) i * u (x, t) j := by
    intro i j
    have h1 : ⇑(Flp i j) =ᵐ[(volume : Measure Vec3).prod (volume : Measure ℝ)] Fext i j := by
      rw [← Measure.volume_eq_prod]; exact (hFext_mem i j).coeFn_toLp
    have h2 := ae_ae_swap_of_ae_prod h1
    have h3 : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
        (fun x : Vec3 ↦ Flp i j (x, t)) =ᵐ[volume] fun x ↦ Fext i j (x, t) :=
      ae_restrict_of_ae h2
    filter_upwards [h3, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    filter_upwards [ht] with x hx
    rw [hx]
    simp [Fext, Q, ht_mem]
  have hp32_gt : (1 : ℝ≥0∞) < ENNReal.ofReal (3 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hp32_ne_top : ENNReal.ofReal (3 / 2 : ℝ) ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  obtain ⟨C, hC⟩ := exists_eLpNorm_hessianRealCLM_le hp32_gt hp32_ne_top
  have hprod_rest : volume.restrict Q =
      (volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hcont_rpow : Continuous (fun r : ℝ ↦ r ^ (3 / 2 : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hP_32 : ∀ i j : Fin 3,
      IntegrableOn (fun z ↦ ‖P i j z‖ ^ (3 / 2 : ℝ)) Q volume := by
    intro i j
    have hmeas_p : AEStronglyMeasurable (fun z ↦ ‖P i j z‖ ^ (3 / 2 : ℝ)) (volume.restrict Q) :=
      hcont_rpow.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (P i j)).restrict.norm
    refine ⟨hmeas_p, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)]
    rw [hprod_rest]
    have hmeas_e : AEMeasurable (fun z : Spacetime3 ↦ ENNReal.ofReal (‖P i j z‖ ^ (3 / 2 : ℝ)))
        ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
      rw [← hprod_rest]; exact hmeas_p.aemeasurable.ennreal_ofReal
    rw [lintegral_prod_symm _ hmeas_e]
    have hbound : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
        ∫⁻ x : Vec3, ENNReal.ofReal (‖P i j (x, t)‖ ^ (3 / 2 : ℝ)) ∂volume ≤
          ((C : ℝ≥0∞) ^ (3 / 2 : ℝ)) *
            ∫⁻ x : Vec3, ENNReal.ofReal (‖u (x, t)‖ ^ 3) ∂volume := by
      filter_upwards [ae_restrict_of_ae (hP i j), hFlp_slice i j] with t ⟨hFt, hPt⟩ hFslice
      have hLHS : ∫⁻ x : Vec3, ENNReal.ofReal (‖P i j (x, t)‖ ^ (3 / 2 : ℝ)) ∂volume =
          eLpNorm (hessianRealCLM i j (hFt.toLp _)) (ENNReal.ofReal (3 / 2 : ℝ)) volume ^
            (3 / 2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) hp32_ne_top
          (Lp.aestronglyMeasurable _)]
        rw [ENNReal.toReal_ofReal (by norm_num), ← ENNReal.rpow_mul,
          one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
        refine lintegral_congr_ae ?_
        filter_upwards [hPt, Lp.coeFn_neg (hessianRealCLM i j (hFt.toLp _))] with x hx1 hx2
        rw [hx1, neg_apply, hx2, Pi.neg_apply, norm_neg, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      have hRHS_step : eLpNorm (hFt.toLp _) (ENNReal.ofReal (3 / 2 : ℝ)) volume ^ (3 / 2 : ℝ) ≤
          ∫⁻ x : Vec3, ENNReal.ofReal (‖u (x, t)‖ ^ 3) ∂volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) hp32_ne_top
          (Lp.aestronglyMeasurable _)]
        rw [ENNReal.toReal_ofReal (by norm_num), ← ENNReal.rpow_mul,
          one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
        refine lintegral_mono_ae ?_
        filter_upwards [hFt.coeFn_toLp, hFslice] with x hx1 hx2
        rw [hx1, hx2, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖u (x, t) i * u (x, t) j‖ ≤ ‖u (x, t)‖ ^ 2 := by
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul (PiLp.norm_apply_le (u (x, t)) i) (PiLp.norm_apply_le (u (x, t)) j)
            (abs_nonneg _) (norm_nonneg _)
        calc ‖u (x, t) i * u (x, t) j‖ ^ (3 / 2 : ℝ)
            ≤ (‖u (x, t)‖ ^ 2) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
          _ = ‖u (x, t)‖ ^ 3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
              norm_num
      rw [hLHS]
      calc eLpNorm (hessianRealCLM i j (hFt.toLp _)) (ENNReal.ofReal (3 / 2 : ℝ)) volume ^
              (3 / 2 : ℝ)
          ≤ ((C : ℝ≥0∞) * eLpNorm (hFt.toLp _) (ENNReal.ofReal (3 / 2 : ℝ)) volume) ^
              (3 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (hC i j (hFt.toLp _)) (by norm_num)
        _ = (C : ℝ≥0∞) ^ (3 / 2 : ℝ) *
              eLpNorm (hFt.toLp _) (ENNReal.ofReal (3 / 2 : ℝ)) volume ^ (3 / 2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ ≤ (C : ℝ≥0∞) ^ (3 / 2 : ℝ) *
              ∫⁻ x : Vec3, ENNReal.ofReal (‖u (x, t)‖ ^ 3) ∂volume := by gcongr
    refine lt_of_le_of_lt (lintegral_mono_ae hbound) ?_
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)]
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top) ?_
    have hmeas_u3 : AEMeasurable (fun z : Spacetime3 ↦ ENNReal.ofReal (‖u z‖ ^ 3))
        ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
      rw [← hprod_rest]
      exact hu3.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [← lintegral_prod_symm _ hmeas_u3, ← hprod_rest]
    have hfin := hu3.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)] at hfin
    exact hfin
  have hπ_32 : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) Q volume := by
    have hsum_int : IntegrableOn
        (fun z ↦ (9 : ℝ) ^ (3 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ‖P i j z‖ ^ (3 / 2 : ℝ))
        Q volume :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hP_32 i j).const_mul _
    refine hsum_int.mono' (hcont_rpow.comp_aestronglyMeasurable hπ_meas.norm)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have habs : |π z| ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖P i j z‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      simpa [Real.norm_eq_abs] using Finset.abs_sum_le_sum_abs (fun j ↦ P i j z) Finset.univ
    have hmax : ∃ p : Fin 3 × Fin 3,
        ∀ q : Fin 3 × Fin 3, ‖P q.1 q.2 z‖ ≤ ‖P p.1 p.2 z‖ :=
      Finite.exists_max fun q : Fin 3 × Fin 3 ↦ ‖P q.1 q.2 z‖
    obtain ⟨⟨i₀, j₀⟩, hmax⟩ := hmax
    have hle9 : ∑ i : Fin 3, ∑ j : Fin 3, ‖P i j z‖ ≤ 9 * ‖P i₀ j₀ z‖ := by
      calc ∑ i : Fin 3, ∑ j : Fin 3, ‖P i j z‖
          ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖P i₀ j₀ z‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hmax (i, j)
        _ = 9 * ‖P i₀ j₀ z‖ := by simp; ring
    have hrpow : |π z| ^ (3 / 2 : ℝ) ≤ (9 * ‖P i₀ j₀ z‖) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) (habs.trans hle9) (by norm_num)
    refine hrpow.trans ?_
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hinner_le : ‖P i₀ j₀ z‖ ^ (3 / 2 : ℝ) ≤ ∑ j : Fin 3, ‖P i₀ j z‖ ^ (3 / 2 : ℝ) :=
      Finset.single_le_sum (f := fun j : Fin 3 ↦ ‖P i₀ j z‖ ^ (3 / 2 : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ j₀)
    have houter_le : (∑ j : Fin 3, ‖P i₀ j z‖ ^ (3 / 2 : ℝ)) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ‖P i j z‖ ^ (3 / 2 : ℝ) :=
      Finset.single_le_sum (f := fun i : Fin 3 ↦ ∑ j : Fin 3, ‖P i j z‖ ^ (3 / 2 : ℝ))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i₀)
    exact hinner_le.trans houter_le
  have hpair : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
      MemLp (fun x : Vec3 ↦ π (x, t)) 2 (volume : Measure Vec3) ∧
      (∀ i j : Fin 3, MemLp (fun x : Vec3 ↦ u (x, t) i * u (x, t) j) 2 (volume : Measure Vec3)) ∧
      ∀ g : Lp ℝ 2 (volume : Measure Vec3),
        ∫ x : Vec3, π (x, t) * g x =
          -∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x : Vec3, (u (x, t) i * u (x, t) j) * hessianRealCLM i j g x := by
    have hP_all : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
        ∀ i j : Fin 3,
          ∃ hFt : MemLp (fun x : Vec3 ↦ Flp i j (x, t)) 2 (volume : Measure Vec3),
            (fun x : Vec3 ↦ P i j (x, t)) =ᵐ[volume] (-hessianRealCLM i j) (hFt.toLp _) :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_restrict_of_ae (hP i j)
    have hF_all : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
        ∀ i j : Fin 3,
          (fun x : Vec3 ↦ Flp i j (x, t)) =ᵐ[volume] fun x ↦ u (x, t) i * u (x, t) j :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hFlp_slice i j
    filter_upwards [ae_restrict_of_ae (ae_slice_memLp_of_memLp hπ_mem_vol), hP_all, hF_all]
      with t hπt hPt hFt_eq
    have huij_mem : ∀ i j : Fin 3,
        MemLp (fun x : Vec3 ↦ u (x, t) i * u (x, t) j) 2 (volume : Measure Vec3) := fun i j ↦ by
      obtain ⟨hFt, _⟩ := hPt i j
      exact hFt.ae_eq (hFt_eq i j)
    refine ⟨hπt, huij_mem, fun g ↦ ?_⟩
    have hP_int : ∀ i j : Fin 3, Integrable (fun x : Vec3 ↦ P i j (x, t) * g x) volume := by
      intro i j
      obtain ⟨hFt, hPij⟩ := hPt i j
      have hPij_mem : MemLp (fun x : Vec3 ↦ P i j (x, t)) 2 (volume : Measure Vec3) :=
        (Lp.memLp ((-hessianRealCLM i j) (hFt.toLp _))).ae_eq hPij.symm
      exact hPij_mem.integrable_mul (Lp.memLp g)
    have hsum_int : ∫ x : Vec3, π (x, t) * g x =
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Vec3, P i j (x, t) * g x := by
      simp only [π, Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hP_int i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact integral_finsetSum _ fun j _ ↦ hP_int i j
    rw [hsum_int, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨hFt, hPij⟩ := hPt i j
    have h1 : ∫ x : Vec3, P i j (x, t) * g x = -⟪hessianRealCLM i j (hFt.toLp _), g⟫ := by
      rw [L2.inner_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hPij, Lp.coeFn_neg (hessianRealCLM i j (hFt.toLp _))] with x hx1 hx2
      rw [hx1, neg_apply, hx2, Pi.neg_apply]
      simp [mul_comm]
    rw [h1, inner_hessianRealCLM, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hFt.coeFn_toLp, hFt_eq i j] with x hx1 hx2
    rw [hx1, hx2]
    simp [mul_comm]
  exact ⟨π, hπ_meas, hπ_mem_Q, hπ_32, hpair⟩

end IncompressibleNavierStokes
