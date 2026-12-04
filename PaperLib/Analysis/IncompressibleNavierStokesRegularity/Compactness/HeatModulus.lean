module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Spatial and Temporal Moduli for the $L^{9/8}$ Heat Duhamel Potential

Quantitative spatial translation modulus, temporal Hölder modulus, slice-to-$L^{9/8}$
measurability, and joint Arzelà–Ascoli / Fréchet–Kolmogorov compactness for the heat
Duhamel potential
$$W(t) = \int_{t_0}^{t} e^{(t - s)\Delta} F(s)\,ds \in L^{9/8}(\mathbb{R}^3; \mathbb{R}^3)$$
with forcing $F \in L^{3/2}((t_0, T); L^{9/8}(\mathbb{R}^3; \mathbb{R}^3))$.

## Main declarations
* `IncompressibleNavierStokes.p98`
* `IncompressibleNavierStokes.aestronglyMeasurable_toLp_slice`
* `IncompressibleNavierStokes.heatDuhamelLp`
* `IncompressibleNavierStokes.norm_heatDuhamelLp_le`
* `IncompressibleNavierStokes.exists_spatial_modulus_heatDuhamelLp`
* `IncompressibleNavierStokes.exists_temporal_modulus_heatDuhamelLp`
* `IncompressibleNavierStokes.continuousOn_heatDuhamelLp`
* `IncompressibleNavierStokes.exists_subseq_tendstoUniformly_heatDuhamelLp`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Convolution

/-! ### The exponent $p = 9/8$ -/

/-- The spatial integrability exponent $p = 9/8$ used in the invading-slab compactness theorem. -/
def p98 : ℝ≥0∞ := ENNReal.ofReal (9 / 8)

lemma p98_def : p98 = ENNReal.ofReal (9 / 8) := rfl

@[simp] lemma p98_toReal : p98.toReal = 9 / 8 :=
  ENNReal.toReal_ofReal (by norm_num)

lemma p98_ne_zero : p98 ≠ 0 := by
  dsimp [p98]; simp [ENNReal.ofReal_eq_zero]

lemma p98_ne_top : p98 ≠ ∞ := ENNReal.ofReal_ne_top

lemma one_le_p98 : (1 : ℝ≥0∞) ≤ p98 := by
  dsimp [p98]
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

instance instFactOneLeP98 : Fact ((1 : ℝ≥0∞) ≤ p98) := ⟨one_le_p98⟩

instance instFactP98NeTop : Fact (p98 ≠ ∞) := ⟨p98_ne_top⟩

/-! ### Slice-to-$L^{9/8}$ measurability -/

private lemma aestronglyMeasurable_of_aestronglyMeasurable_dist_borel
    {α Y : Type*} [MeasurableSpace α] {μ : Measure α}
    [MetricSpace Y] [SecondCountableTopology Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {g : α → Y} (hd : ∀ y : Y, AEStronglyMeasurable (fun s ↦ dist (g s) y) μ) :
    AEStronglyMeasurable g μ := by
  classical
  obtain ⟨d, hd_dense⟩ := exists_dense_seq Y
  let φ : ℕ → α → ℝ := fun k ↦ (hd (d k)).mk (fun s ↦ dist (g s) (d k))
  have hφ_m : ∀ k, Measurable (φ k) := fun k ↦ (hd (d k)).stronglyMeasurable_mk.measurable
  have hφ_ae : ∀ᵐ s ∂μ, ∀ k, dist (g s) (d k) = φ k s :=
    ae_all_iff.mpr fun k ↦ (hd (d k)).ae_eq_mk
  let bad : Set α := {s | ¬ ∀ k, dist (g s) (d k) = φ k s}
  let N : Set α := toMeasurable μ bad
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ bad
  have hN_zero : μ N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hφ_ae
  let y₀ : Y := Classical.arbitrary Y
  let g' : α → Y := fun s ↦ if s ∈ N then y₀ else g s
  have hgg' : g =ᵐ[μ] g' := by
    filter_upwards [compl_mem_ae_iff.mpr hN_zero] with s hs
    have hs' : s ∉ N := hs
    simp [g', hs']
  have hdist_m : ∀ k : ℕ, Measurable (fun s ↦ dist (g' s) (d k)) := fun k ↦ by
    have heq : (fun s ↦ dist (g' s) (d k)) =
        fun s ↦ if s ∈ N then dist y₀ (d k) else φ k s := by
      funext s
      by_cases hs : s ∈ N
      · simp [g', hs]
      · have hs_good : ∀ j, dist (g s) (d j) = φ j s := by
          by_contra h
          exact hs (subset_toMeasurable μ bad h)
        simp [g', hs, hs_good k]
    rw [heq]
    exact Measurable.ite hN_meas measurable_const (hφ_m k)
  have hg'_m : Measurable g' := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hbasis : U = ⋃ k : ℕ, ⋃ (q : ℚ) (_ : 0 < (q : ℝ) ∧ ball (d k) (q : ℝ) ⊆ U),
        ball (d k) (q : ℝ) := by
      ext y
      constructor
      · intro hy
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hy
        obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn (div_pos hr (show (0 : ℝ) < 2 by norm_num))
        have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq0
        obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp (hd_dense.closure_eq ▸ mem_univ y)
          (q : ℝ) hq_pos
        refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr
          ⟨q, mem_iUnion.mpr ⟨⟨hq_pos, ?_⟩, ?_⟩⟩⟩
        · intro z hz
          exact hball (by
            rw [mem_ball] at hz ⊢
            have h1 : dist z y ≤ dist z (d k) + dist (d k) y := dist_triangle z (d k) y
            rw [dist_comm (d k) y] at h1
            linarith [mem_ball.mp hz, hk])
        · simpa [mem_ball] using hk
      · intro hy
        simp only [mem_iUnion] at hy
        obtain ⟨k, q, ⟨_, hsub⟩, hyb⟩ := hy
        exact hsub hyb
    rw [hbasis, preimage_iUnion]
    refine MeasurableSet.iUnion fun k ↦ ?_
    rw [preimage_iUnion]
    refine MeasurableSet.iUnion fun q ↦ ?_
    rw [preimage_iUnion]
    refine MeasurableSet.iUnion fun _ ↦ ?_
    exact (hdist_m k) measurableSet_Iio
  exact hg'_m.aestronglyMeasurable.congr hgg'.symm

/-- If $F : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ is jointly a.e.-strongly measurable
and $g(s) \in L^{9/8}(\mathbb{R}^3; \mathbb{R}^3)$ represents the slice $F(\cdot, s)$ for almost
every $s \in I$, then $s \mapsto g(s)$ is a.e.-strongly measurable on $I$. -/
theorem aestronglyMeasurable_toLp_slice {I : Set ℝ} {F : Spacetime3 → Vec3}
    {g : ℝ → Lp Vec3 p98 (volume : Measure Vec3)}
    (hF : AEStronglyMeasurable F ((volume : Measure Vec3).prod (volume.restrict I)))
    (hg : ∀ᵐ s ∂volume.restrict I, (g s : Vec3 → Vec3) =ᵐ[volume] fun x ↦ F (x, s)) :
    AEStronglyMeasurable g (volume.restrict I) := by
  refine @aestronglyMeasurable_of_aestronglyMeasurable_dist_borel ℝ
    (Lp Vec3 p98 (volume : Measure Vec3))
    _ (volume.restrict I) _ _ _ (borel (Lp Vec3 p98 (volume : Measure Vec3)))
    (@BorelSpace.mk (Lp Vec3 p98 (volume : Measure Vec3)) _
      (borel (Lp Vec3 p98 (volume : Measure Vec3))) rfl)
    g fun y ↦ ?_
  have hF_swap :
      AEStronglyMeasurable (fun p : ℝ × Vec3 ↦ F (p.2, p.1) - (y : Vec3 → Vec3) p.2)
      ((volume.restrict I).prod (volume : Measure Vec3)) :=
    hF.prod_swap.sub ((Lp.aestronglyMeasurable y).comp_snd)
  have hnorm_m : AEStronglyMeasurable
      (fun s ↦ (eLpNorm (fun x ↦ F (x, s) - (y : Vec3 → Vec3) x) p98 volume).toReal)
      (volume.restrict I) :=
    (ENNReal.measurable_toReal.comp_aemeasurable
      (hF_swap.eLpNorm_prod_right (p := p98)).aemeasurable).aestronglyMeasurable
  refine hnorm_m.congr (hg.mono fun s hs ↦ ?_)
  dsimp only
  rw [dist_eq_norm, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (g s) y, hs] with x hsub hgs
  rw [hsub, Pi.sub_apply, hgs]

/-! ### Heat semigroup and convolution identities on $L^{9/8}(\mathbb{R}^3; \mathbb{R}^3)$ -/

/-- The heat contraction semigroup on $L^{9/8}(\mathbb{R}^3; \mathbb{R}^3)$. -/
def heatSG : TauCeti.Semigroups.ContractionSemigroup (Lp Vec3 p98 (volume : Measure Vec3)) :=
  TauCeti.heatSemigroup (E := Vec3) (F := Vec3) p98_ne_top

lemma norm_heatSG_realOperator_le (τ : ℝ) (g : Lp Vec3 p98 (volume : Measure Vec3)) :
    ‖heatSG.toStronglyContinuousSemigroup.realOperator τ g‖ ≤ ‖g‖ :=
  (heatSG.toStronglyContinuousSemigroup.realOperator τ).le_opNorm g |>.trans
    (mul_le_of_le_one_left (norm_nonneg g) (heatSG.contracting_real τ))

lemma heatSG_realOperator_eq_convolutionLp {τ : ℝ} (hτ : 0 < τ) :
    heatSG.toStronglyContinuousSemigroup.realOperator τ =
      TauCeti.convolutionLp (E := Vec3) (F := Vec3) p98_ne_top (TauCeti.heatKernel τ) volume := by
  have hne : τ.toNNReal ≠ 0 := by
    intro h
    have hle : τ ≤ 0 := Real.toNNReal_eq_zero.mp h
    linarith
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  have happly := TauCeti.heatSemigroup_apply (E := Vec3) (F := Vec3) p98_ne_top hne
  rw [Real.coe_toNNReal τ hτ.le] at happly
  exact happly

lemma continuous_heatSG_realOperator :
    Continuous (fun p : ℝ × Lp Vec3 p98 (volume : Measure Vec3) ↦
      heatSG.toStronglyContinuousSemigroup.realOperator p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, g₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have horb := heatSG.toStronglyContinuousSemigroup.continuous_realOperator_apply g₀
  obtain ⟨δ₁, hδ₁, hτ⟩ := Metric.continuousAt_iff.mp (horb.continuousAt (x := τ₀))
    (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), ?_⟩
  rintro ⟨τ, g⟩ hdist
  have h1 : dist τ τ₀ < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have h2 : dist g g₀ < ε / 2 := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  rw [dist_eq_norm]
  let S := heatSG.toStronglyContinuousSemigroup.realOperator
  have hsplit : S τ g - S τ₀ g₀ = S τ (g - g₀) + (S τ g₀ - S τ₀ g₀) := by
    rw [map_sub]; abel
  calc ‖S τ g - S τ₀ g₀‖
      = ‖S τ (g - g₀) + (S τ g₀ - S τ₀ g₀)‖ := by rw [hsplit]
    _ ≤ ‖S τ (g - g₀)‖ + ‖S τ g₀ - S τ₀ g₀‖ := norm_add_le _ _
    _ ≤ ‖g - g₀‖ + dist (S τ g₀) (S τ₀ g₀) := by
        rw [← dist_eq_norm (S τ g₀)]
        exact add_le_add (norm_heatSG_realOperator_le τ (g - g₀)) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using h2) (hτ h1)
    _ = ε := add_halves ε

private lemma translateLp_convolutionLp (h : Vec3) {k : Vec3 → ℝ} (hk : Integrable k volume)
    (g : Lp Vec3 p98 (volume : Measure Vec3)) :
    (volume : Measure Vec3).translateLp p98 h
        (TauCeti.convolutionLp (E := Vec3) (F := Vec3) p98_ne_top k volume g) =
      TauCeti.convolutionLp (E := Vec3) (F := Vec3) p98_ne_top
        (fun z ↦ k (z + h)) volume g := by
  have hk_sh : Integrable (fun z ↦ k (z + h)) volume := hk.comp_add_right h
  rw [TauCeti.convolutionLp_apply p98_ne_top hk g,
    TauCeti.convolutionLp_apply p98_ne_top hk_sh g]
  let T := (volume : Measure Vec3).translateLp (F := Vec3) p98 h
  rw [← T.coe_toLinearIsometry, ← LinearIsometry.integral_comp_comm]
  refine (integral_add_right_eq_self
    (fun y ↦ T.toLinearIsometry
      (k y • (volume : Measure Vec3).translateLp p98 (-y) g)) h).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [T, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [map_smul, ← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add]
  have heq' : h + -(z + h) = -z := by abel
  congr 1
  simp only [heq']

private lemma convolutionLp_sub {k₁ k₂ : Vec3 → ℝ} (hk₁ : Integrable k₁ volume)
    (hk₂ : Integrable k₂ volume) (g : Lp Vec3 p98 (volume : Measure Vec3)) :
    TauCeti.convolutionLp (E := Vec3) (F := Vec3) p98_ne_top k₁ volume g -
        TauCeti.convolutionLp (E := Vec3) (F := Vec3) p98_ne_top k₂ volume g =
      TauCeti.convolutionLp (E := Vec3) (F := Vec3) p98_ne_top (k₁ - k₂) volume g := by
  rw [TauCeti.convolutionLp_apply p98_ne_top hk₁ g,
    TauCeti.convolutionLp_apply p98_ne_top hk₂ g,
    TauCeti.convolutionLp_apply p98_ne_top (hk₁.sub hk₂) g,
    ← integral_sub (TauCeti.integrable_smul_translateLp p98_ne_top hk₁ g)
      (TauCeti.integrable_smul_translateLp p98_ne_top hk₂ g)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [sub_smul]

/-! ### Kernel $L^1$ spatial and temporal moduli -/

private lemma exists_integral_abs_heatKernel_add_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ}, 0 < τ → ∀ h : Vec3,
      ∫ x : Vec3, |TauCeti.heatKernel τ (x + h) - TauCeti.heatKernel τ x| ≤
        C * ‖h‖ ^ (1 / 2 : ℝ) * τ ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := Vec3) 1
  let C₁ : ℝ := max C₀ 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  let C : ℝ := Real.sqrt (2 * C₁)
  refine ⟨C, Real.sqrt_pos.mpr (by positivity), fun {τ} hτ h ↦ ?_⟩
  have hk_int : Integrable (TauCeti.heatKernel τ : Vec3 → ℝ) volume :=
    TauCeti.integrable_heatKernel hτ
  have hk_sh : Integrable (fun x : Vec3 ↦ TauCeti.heatKernel τ (x + h)) volume :=
    hk_int.comp_add_right h
  let I : ℝ := ∫ x : Vec3, |TauCeti.heatKernel τ (x + h) - TauCeti.heatKernel τ x|
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  have hI_le_two : I ≤ 2 := by
    have htri : ∀ x : Vec3, |TauCeti.heatKernel τ (x + h) - TauCeti.heatKernel τ x| ≤
        TauCeti.heatKernel τ (x + h) + TauCeti.heatKernel τ x := fun x ↦ by
      have hp1 := (TauCeti.heatKernel_pos hτ (x + h)).le
      have hp2 := (TauCeti.heatKernel_pos hτ x).le
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp1, abs_of_nonneg hp2])
    calc I ≤ ∫ x : Vec3, (TauCeti.heatKernel τ (x + h) + TauCeti.heatKernel τ x) :=
          integral_mono ((hk_sh.sub hk_int).abs) (hk_sh.add hk_int) htri
      _ = (∫ x : Vec3, TauCeti.heatKernel τ (x + h)) + ∫ x : Vec3, TauCeti.heatKernel τ x :=
          integral_add hk_sh hk_int
      _ = 1 + 1 := by
          rw [integral_add_right_eq_self _ h, TauCeti.integral_heatKernel hτ]
      _ = 2 := by norm_num
  have hI_le_lin : I ≤ C₁ * ‖h‖ * τ ^ (-(1 / 2 : ℝ)) := by
    have hcd : ContDiff ℝ 1 (TauCeti.heatKernel τ : Vec3 → ℝ) :=
      TauCeti.contDiff_heatKernel τ
    have heLp := hcd.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv (mu := volume)
      (p := 1) le_rfl h
    have hsub_int : Integrable (fun x : Vec3 ↦
        TauCeti.heatKernel τ (x + h) - TauCeti.heatKernel τ x) volume := hk_sh.sub hk_int
    have hfd_int : Integrable (fderiv ℝ (TauCeti.heatKernel τ : Vec3 → ℝ)) volume := by
      have h1 := TauCeti.integrable_iteratedFDeriv_heatKernel (E := Vec3) hτ 1
      refine (h1.norm).mono' (hcd.continuous_fderiv one_ne_zero).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_iteratedFDeriv_one]
    have heLp_lhs : (eLpNorm (fun x : Vec3 ↦
        TauCeti.heatKernel τ (x + h) - TauCeti.heatKernel τ x) 1 volume).toReal = I := by
      rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hsub_int.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
    have heLp_rhs : (eLpNorm (fderiv ℝ (TauCeti.heatKernel τ : Vec3 → ℝ)) 1 volume).toReal =
        ∫ x : Vec3, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : Vec3 → ℝ) x‖ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hfd_int.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hfd_int.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun x ↦
        (norm_iteratedFDeriv_one (TauCeti.heatKernel τ : Vec3 → ℝ)).symm)
    have hfin : ‖h‖ₑ *
        eLpNorm (fderiv ℝ (TauCeti.heatKernel τ : Vec3 → ℝ)) 1 volume ≠ ∞ := by
      refine ENNReal.mul_ne_top eNorm_ne_top ?_
      rw [eLpNorm_one_eq_lintegral_eNorm hfd_int.aestronglyMeasurable]
      exact hfd_int.2.ne
    have hto := ENNReal.toReal_mono hfin heLp
    rw [ENNReal.toReal_mul, toReal_eNorm, heLp_lhs, heLp_rhs] at hto
    have hC1 : ∫ x : Vec3, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : Vec3 → ℝ) x‖ ≤
        C₁ * τ ^ (-(1 / 2 : ℝ)) := by
      have h0 := hC₀ τ hτ
      have hpow_eq : (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) := by ring
      rw [Nat.cast_one, hpow_eq] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1)
        (Real.rpow_nonneg hτ.le _))
    calc I ≤ ‖h‖ *
            ∫ x : Vec3, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : Vec3 → ℝ) x‖ := hto
      _ ≤ ‖h‖ * (C₁ * τ ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hC1 (norm_nonneg h)
      _ = C₁ * ‖h‖ * τ ^ (-(1 / 2 : ℝ)) := by ring
  have hprod : I ^ 2 ≤ 2 * (C₁ * ‖h‖ * τ ^ (-(1 / 2 : ℝ))) := by
    rw [sq]
    exact mul_le_mul hI_le_two hI_le_lin hI_nn zero_le_two
  calc I = Real.sqrt (I ^ 2) := (Real.sqrt_sq hI_nn).symm
    _ ≤ Real.sqrt (2 * (C₁ * ‖h‖ * τ ^ (-(1 / 2 : ℝ)))) := Real.sqrt_le_sqrt hprod
    _ = Real.sqrt (2 * C₁ * (‖h‖ * τ ^ (-(1 / 2 : ℝ)))) := by ring_nf
    _ = C * Real.sqrt (‖h‖ * τ ^ (-(1 / 2 : ℝ))) :=
        Real.sqrt_mul (by positivity) _
    _ = C * (Real.sqrt ‖h‖ * Real.sqrt (τ ^ (-(1 / 2 : ℝ)))) := by
        rw [Real.sqrt_mul (norm_nonneg h)]
    _ = C * ‖h‖ ^ (1 / 2 : ℝ) * τ ^ (-(1 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hτ.le]
        norm_num [mul_assoc]

private lemma exists_integral_abs_heatKernel_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ₁ τ₂ : ℝ}, 0 < τ₁ → τ₁ ≤ τ₂ →
      ∫ x : Vec3, |TauCeti.heatKernel τ₂ x - TauCeti.heatKernel τ₁ x| ≤
        C * (τ₂ - τ₁) ^ (1 / 4 : ℝ) * τ₁ ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := Vec3) 0 le_rfl
  let C : ℝ := max 2 ((2 : ℝ) ^ (3 / 4 : ℝ) * C₂ ^ (1 / 4 : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le two_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun {τ₁ τ₂} hτ₁ hle ↦ ?_⟩
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hle
  let I : ℝ := ∫ x : Vec3, |TauCeti.heatKernel τ₂ x - TauCeti.heatKernel τ₁ x|
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  have hk₁ : Integrable (TauCeti.heatKernel τ₁ : Vec3 → ℝ) volume :=
    TauCeti.integrable_heatKernel hτ₁
  have hk₂ : Integrable (TauCeti.heatKernel τ₂ : Vec3 → ℝ) volume :=
    TauCeti.integrable_heatKernel hτ₂
  have hI_le_two : I ≤ 2 := by
    have htri : ∀ x : Vec3, |TauCeti.heatKernel τ₂ x - TauCeti.heatKernel τ₁ x| ≤
        TauCeti.heatKernel τ₂ x + TauCeti.heatKernel τ₁ x := fun x ↦ by
      have hp1 := (TauCeti.heatKernel_pos hτ₁ x).le
      have hp2 := (TauCeti.heatKernel_pos hτ₂ x).le
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp2, abs_of_nonneg hp1])
    calc I ≤ ∫ x : Vec3, (TauCeti.heatKernel τ₂ x + TauCeti.heatKernel τ₁ x) :=
          integral_mono ((hk₂.sub hk₁).abs) (hk₂.add hk₁) htri
      _ = (∫ x : Vec3, TauCeti.heatKernel τ₂ x) + ∫ x : Vec3, TauCeti.heatKernel τ₁ x :=
          integral_add hk₂ hk₁
      _ = 1 + 1 := by rw [TauCeti.integral_heatKernel hτ₂, TauCeti.integral_heatKernel hτ₁]
      _ = 2 := by norm_num
  have hδ_nn : 0 ≤ τ₂ - τ₁ := sub_nonneg.mpr hle
  by_cases hbig : τ₂ ≤ 2 * τ₁
  · have hlin : I ≤ C₂ * (τ₂ - τ₁) * τ₁⁻¹ := by
      have h0 := hC₂ τ₁ τ₂ hτ₁ hle hbig
      have heq_int : I = ∫ x : Vec3,
          ‖iteratedFDeriv ℝ 0 (TauCeti.heatKernel τ₂) x -
            iteratedFDeriv ℝ 0 (TauCeti.heatKernel τ₁) x‖ * ‖x‖ ^ (0 : ℝ) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.rpow_zero, mul_one]
        have heq_norm : ‖iteratedFDeriv ℝ 0 (TauCeti.heatKernel τ₂) x -
            iteratedFDeriv ℝ 0 (TauCeti.heatKernel τ₁) x‖ =
            |TauCeti.heatKernel τ₂ x - TauCeti.heatKernel τ₁ x| := by
          let e := continuousMultilinearCurryFin0 ℝ Vec3 ℝ
          have : iteratedFDeriv ℝ 0 (TauCeti.heatKernel τ₂) x -
              iteratedFDeriv ℝ 0 (TauCeti.heatKernel τ₁) x =
              e.symm (TauCeti.heatKernel τ₂ x - TauCeti.heatKernel τ₁ x) := by
            ext v; simp [e]
          rw [this, e.symm.norm_map, Real.norm_eq_abs]
        exact heq_norm.symm
      rw [heq_int]
      have hexp : ((0 : ℝ) - (0 : ℕ) - 2) / 2 = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one] at h0
      exact h0
    have hsplit : I = I ^ (3 / 4 : ℝ) * I ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add' hI_nn (by norm_num)]
      norm_num
    calc I = I ^ (3 / 4 : ℝ) * I ^ (1 / 4 : ℝ) := hsplit
      _ ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * (C₂ * (τ₂ - τ₁) * τ₁⁻¹) ^ (1 / 4 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow hI_nn hI_le_two (by norm_num))
            (Real.rpow_le_rpow hI_nn hlin (by norm_num))
            (Real.rpow_nonneg hI_nn _) (Real.rpow_nonneg zero_le_two _)
      _ = (2 : ℝ) ^ (3 / 4 : ℝ) *
            ((C₂ ^ (1 / 4 : ℝ) * (τ₂ - τ₁) ^ (1 / 4 : ℝ)) *
              (τ₁⁻¹) ^ (1 / 4 : ℝ)) := by
          rw [Real.mul_rpow (mul_nonneg hC₂_pos.le hδ_nn) (inv_nonneg.mpr hτ₁.le),
            Real.mul_rpow hC₂_pos.le hδ_nn]
      _ = ((2 : ℝ) ^ (3 / 4 : ℝ) * C₂ ^ (1 / 4 : ℝ)) *
            (τ₂ - τ₁) ^ (1 / 4 : ℝ) * τ₁ ^ (-(1 / 4 : ℝ)) := by
          rw [Real.inv_rpow hτ₁.le, ← Real.rpow_neg hτ₁.le]; ring
      _ ≤ C * (τ₂ - τ₁) ^ (1 / 4 : ℝ) * τ₁ ^ (-(1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ_nn _))
            (Real.rpow_nonneg hτ₁.le _)
  · push Not at hbig
    have hratio : 1 ≤ (τ₂ - τ₁) / τ₁ := by
      rw [one_le_div hτ₁]; linarith
    have hpow : (1 : ℝ) ≤ (τ₂ - τ₁) ^ (1 / 4 : ℝ) * τ₁ ^ (-(1 / 4 : ℝ)) := by
      have h1 : (1 : ℝ) ≤ ((τ₂ - τ₁) / τ₁) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow hratio (by norm_num)
      rwa [Real.div_rpow hδ_nn hτ₁.le, div_eq_mul_inv, ← Real.rpow_neg hτ₁.le] at h1
    calc I ≤ 2 := hI_le_two
      _ = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * ((τ₂ - τ₁) ^ (1 / 4 : ℝ) * τ₁ ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow zero_le_two
      _ = 2 * (τ₂ - τ₁) ^ (1 / 4 : ℝ) * τ₁ ^ (-(1 / 4 : ℝ)) := by ring
      _ ≤ C * (τ₂ - τ₁) ^ (1 / 4 : ℝ) * τ₁ ^ (-(1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ_nn _))
            (Real.rpow_nonneg hτ₁.le _)

/-! ### The $L^{9/8}$-valued Duhamel integral -/

/-- The Banach-valued heat Duhamel potential
$W(t) = \int_{t_0}^{t} e^{(t - s)\Delta} F(s)\,ds \in L^{9/8}(\mathbb{R}^3; \mathbb{R}^3)$. -/
def heatDuhamelLp (t₀ : ℝ) (F : ℝ → Lp Vec3 p98 (volume : Measure Vec3)) (t : ℝ) :
    Lp Vec3 p98 (volume : Measure Vec3) :=
  ∫ s in Ioo t₀ t, heatSG.toStronglyContinuousSemigroup.realOperator (t - s) (F s)

lemma heatDuhamelLp_def (t₀ : ℝ) (F : ℝ → Lp Vec3 p98 (volume : Measure Vec3)) (t : ℝ) :
    heatDuhamelLp t₀ F t =
      ∫ s in Ioo t₀ t, heatSG.toStronglyContinuousSemigroup.realOperator (t - s) (F s) := rfl

private lemma aestronglyMeasurable_heatSG_sub {I : Set ℝ}
    {F : ℝ → Lp Vec3 p98 (volume : Measure Vec3)}
    (hF : AEStronglyMeasurable F (volume.restrict I)) (t : ℝ) :
    AEStronglyMeasurable
      (fun s ↦ heatSG.toStronglyContinuousSemigroup.realOperator (t - s) (F s))
      (volume.restrict I) :=
  continuous_heatSG_realOperator.comp_aestronglyMeasurable
    ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hF)

private lemma integral_norm_rpow_holder_const {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → Lp Vec3 p98 (volume : Measure Vec3)}
    (hF_m : AEStronglyMeasurable F (volume.restrict (Ioo a b)))
    (hF_int : IntegrableOn (fun s ↦ ‖F s‖ ^ (3 / 2 : ℝ)) (Ioo a b) volume) :
    IntegrableOn (fun s ↦ ‖F s‖) (Ioo a b) volume ∧
      (∫ s in Ioo a b, ‖F s‖) ≤
        (b - a) ^ (1 / 3 : ℝ) *
          (∫ s in Ioo a b, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  let ν := (volume : Measure ℝ).restrict (Ioo a b)
  have hfin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have h32 : MemLp (fun s ↦ ‖F s‖) (ENNReal.ofReal (3 / 2)) ν := by
    refine (integrable_norm_rpow_iff hF_m.norm (by simp [ENNReal.ofReal_eq_zero])
      ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hF_int.integrable
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 3) ν := memLp_const 1
  have hpq : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) h1 h32
  have h1_int : ∫ s in Ioo a b, (1 : ℝ) ^ (3 : ℝ) = b - a := by
    simp [Real.volume_real_Ioo_of_le hab]
  simp only [one_mul] at hhold
  rw [h1_int, show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] at hhold
  have h_one_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact ⟨h32.integrable h_one_le, hhold⟩

private lemma integral_sub_rpow_neg_quarter_mul_norm_le {t₀ t : ℝ} (ht : t₀ ≤ t)
    {F : ℝ → Lp Vec3 p98 (volume : Measure Vec3)}
    (hF_m : AEStronglyMeasurable F (volume.restrict (Ioo t₀ t)))
    (hF_int : IntegrableOn (fun s ↦ ‖F s‖ ^ (3 / 2 : ℝ)) (Ioo t₀ t) volume) :
    IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 4 : ℝ)) * ‖F s‖) (Ioo t₀ t) volume ∧
      (∫ s in Ioo t₀ t, (t - s) ^ (-(1 / 4 : ℝ)) * ‖F s‖) ≤
        (4 : ℝ) ^ (1 / 3 : ℝ) * (t - t₀) ^ (1 / 12 : ℝ) *
          (∫ s in Ioo t₀ t, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  let ν := (volume : Measure ℝ).restrict (Ioo t₀ t)
  have h32 : MemLp (fun s ↦ ‖F s‖) (ENNReal.ofReal (3 / 2)) ν := by
    refine (integrable_norm_rpow_iff hF_m.norm (by simp [ENNReal.ofReal_eq_zero])
      ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hF_int.integrable
  have hsing_ii : IntervalIntegrable (fun s ↦ (t - s) ^ (-(3 / 4 : ℝ))) volume t₀ t :=
    TauCeti.intervalIntegrable_sub_rpow (by norm_num : -(1 : ℝ) < -(3 / 4 : ℝ)) t₀ t
  have hsing_int : IntegrableOn (fun s ↦ (t - s) ^ (-(3 / 4 : ℝ))) (Ioo t₀ t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hsing_ii
  have hsing_val : ∫ s in Ioo t₀ t, (t - s) ^ (-(3 / 4 : ℝ)) =
      4 * (t - t₀) ^ (1 / 4 : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      TauCeti.integral_sub_rpow (by norm_num : -(1 : ℝ) < -(3 / 4 : ℝ)) t₀ t]
    have h1 : -(3 / 4 : ℝ) + 1 = 1 / 4 := by norm_num
    rw [h1]; ring
  have hw_m : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-(1 / 4 : ℝ))) ν :=
    ((continuous_const.sub continuous_id).measurable.pow_const _).aestronglyMeasurable
  have hw_mem : MemLp (fun s ↦ (t - s) ^ (-(1 / 4 : ℝ))) (ENNReal.ofReal 3) ν := by
    refine (integrable_norm_rpow_iff hw_m (by simp)
      ENNReal.ofReal_ne_top).1 ?_
    refine hsing_int.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
      Real.norm_of_nonneg (Real.rpow_nonneg hts _), ← Real.rpow_mul hts]
    norm_num
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal 3) (ENNReal.ofReal (3 / 2)) 1 := ⟨by
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hint_prod : Integrable (fun s ↦ (t - s) ^ (-(1 / 4 : ℝ)) * ‖F s‖) ν :=
    hw_mem.integrable_mul h32
  have hpq : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hw_mem h32
  have hcube : ∫ s in Ioo t₀ t, ((t - s) ^ (-(1 / 4 : ℝ))) ^ (3 : ℝ) =
      4 * (t - t₀) ^ (1 / 4 : ℝ) := by
    rw [← hsing_val]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [← Real.rpow_mul (sub_nonneg.mpr hs.2.le)]
    norm_num
  rw [hcube, show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num,
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg (sub_nonneg.mpr ht) _),
    ← Real.rpow_mul (sub_nonneg.mpr ht),
    show (1 / 4 : ℝ) * (1 / 3 : ℝ) = 1 / 12 by norm_num] at hhold
  exact ⟨hint_prod, by simpa [mul_assoc] using hhold⟩

/-- Bochner integrability of the Duhamel integrand on $(t_0, t)$ for $t \in [t_0, T]$. -/
theorem integrableOn_heatDuhamel_integrand {t₀ T : ℝ}
    {F : ℝ → Lp Vec3 p98 (volume : Measure Vec3)}
    (hF_m : AEStronglyMeasurable F (volume.restrict (Ioo t₀ T)))
    (hF_int : IntegrableOn (fun s ↦ ‖F s‖ ^ (3 / 2 : ℝ)) (Ioo t₀ T) volume)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    IntegrableOn (fun s ↦ heatSG.toStronglyContinuousSemigroup.realOperator (t - s) (F s))
      (Ioo t₀ t) volume := by
  have hsub : Ioo t₀ t ⊆ Ioo t₀ T := Ioo_subset_Ioo_right ht.2
  have hF_m' := hF_m.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hnorm := (integral_norm_rpow_holder_const ht.1 hF_m' (hF_int.mono_set hsub)).1
  exact hnorm.mono' (aestronglyMeasurable_heatSG_sub hF_m' t)
    (Eventually.of_forall fun s ↦ norm_heatSG_realOperator_le (t - s) (F s))

/-- Uniform $L^{9/8}$ norm bound on $[t_0, T]$ for the heat Duhamel potential. -/
theorem norm_heatDuhamelLp_le {t₀ T : ℝ} {F : ℝ → Lp Vec3 p98 (volume : Measure Vec3)}
    (hF_m : AEStronglyMeasurable F (volume.restrict (Ioo t₀ T)))
    (hF_int : IntegrableOn (fun s ↦ ‖F s‖ ^ (3 / 2 : ℝ)) (Ioo t₀ T) volume)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ‖heatDuhamelLp t₀ F t‖ ≤
      (T - t₀) ^ (1 / 3 : ℝ) *
        (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  have hsub : Ioo t₀ t ⊆ Ioo t₀ T := Ioo_subset_Ioo_right ht.2
  have hF_m' := hF_m.mono_measure (Measure.restrict_mono hsub le_rfl)
  obtain ⟨hnorm_int, hnorm_le⟩ :=
    integral_norm_rpow_holder_const ht.1 hF_m' (hF_int.mono_set hsub)
  have hmono_int : ∫ s in Ioo t₀ t, ‖F s‖ ^ (3 / 2 : ℝ) ≤
      ∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ) :=
    setIntegral_mono_set hF_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
  have hnn_int : 0 ≤ ∫ s in Ioo t₀ t, ‖F s‖ ^ (3 / 2 : ℝ) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  calc ‖heatDuhamelLp t₀ F t‖
      ≤ ∫ s in Ioo t₀ t,
          ‖heatSG.toStronglyContinuousSemigroup.realOperator (t - s) (F s)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioo t₀ t, ‖F s‖ :=
        integral_mono (integrableOn_heatDuhamel_integrand hF_m hF_int ht).norm hnorm_int
          fun s ↦ norm_heatSG_realOperator_le (t - s) (F s)
    _ ≤ (t - t₀) ^ (1 / 3 : ℝ) *
          (∫ s in Ioo t₀ t, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
        hnorm_le
    _ ≤ (T - t₀) ^ (1 / 3 : ℝ) *
          (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (by linarith [ht.2]) (by norm_num))
          (Real.rpow_le_rpow hnn_int hmono_int (by norm_num))
          (Real.rpow_nonneg hnn_int _) (Real.rpow_nonneg (by linarith [ht.1, ht.2]) _)

/-- Quantitative spatial $L^{9/8}$ translation modulus for the heat Duhamel potential, with
universal constant independent of $t_0, T, F, t, h$. -/
theorem exists_spatial_modulus_heatDuhamelLp :
    ∃ C_x : ℝ, 0 < C_x ∧ ∀ {t₀ T : ℝ} {F : ℝ → Lp Vec3 p98 (volume : Measure Vec3)},
      AEStronglyMeasurable F (volume.restrict (Ioo t₀ T)) →
      IntegrableOn (fun s ↦ ‖F s‖ ^ (3 / 2 : ℝ)) (Ioo t₀ T) volume →
      ∀ {t : ℝ}, t ∈ Icc t₀ T → ∀ h : Vec3,
        ‖(volume : Measure Vec3).translateLp p98 h (heatDuhamelLp t₀ F t) -
            heatDuhamelLp t₀ F t‖ ≤
          C_x * (T - t₀) ^ (1 / 12 : ℝ) * ‖h‖ ^ (1 / 2 : ℝ) *
            (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  obtain ⟨Ck, hCk_pos, hCk⟩ := exists_integral_abs_heatKernel_add_sub_le
  refine ⟨Ck * (4 : ℝ) ^ (1 / 3 : ℝ), by positivity,
    fun {t₀ T F} hF_m hF_int {t} ht h ↦ ?_⟩
  have hsub : Ioo t₀ t ⊆ Ioo t₀ T := Ioo_subset_Ioo_right ht.2
  have hF_m' := hF_m.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hint := integrableOn_heatDuhamel_integrand hF_m hF_int ht
  let Tr : Lp Vec3 p98 (volume : Measure Vec3) →L[ℝ]
      Lp Vec3 p98 (volume : Measure Vec3) :=
    ((volume : Measure Vec3).translateLp p98 h).toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id ℝ _
  have hcomm : (volume : Measure Vec3).translateLp p98 h (heatDuhamelLp t₀ F t) -
      heatDuhamelLp t₀ F t =
      ∫ s in Ioo t₀ t,
        ((volume : Measure Vec3).translateLp p98 h
          (heatSG.toStronglyContinuousSemigroup.realOperator (t - s) (F s)) -
          heatSG.toStronglyContinuousSemigroup.realOperator (t - s) (F s)) := by
    simpa [Tr, heatDuhamelLp] using (Tr.integral_comp_comm hint).symm
  obtain ⟨hw_int, hw_le⟩ :=
    integral_sub_rpow_neg_quarter_mul_norm_le ht.1 hF_m' (hF_int.mono_set hsub)
  have hpt : ∀ᵐ s ∂volume.restrict (Ioo t₀ t),
      ‖(volume : Measure Vec3).translateLp p98 h
          (heatSG.toStronglyContinuousSemigroup.realOperator (t - s) (F s)) -
          heatSG.toStronglyContinuousSemigroup.realOperator (t - s) (F s)‖ ≤
        (Ck * ‖h‖ ^ (1 / 2 : ℝ)) * ((t - s) ^ (-(1 / 4 : ℝ)) * ‖F s‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hk := TauCeti.integrable_heatKernel (E := Vec3) hts
    rw [heatSG_realOperator_eq_convolutionLp hts, translateLp_convolutionLp h hk (F s),
      convolutionLp_sub (hk.comp_add_right h) hk (F s)]
    refine ((TauCeti.convolutionLp p98_ne_top _ volume).le_opNorm (F s)).trans ?_
    refine (mul_le_mul_of_nonneg_right (TauCeti.norm_convolutionLp_le p98_ne_top _)
      (norm_nonneg _)).trans ?_
    have habs : ∫ y : Vec3, ‖TauCeti.heatKernel (t - s) (y + h) -
        TauCeti.heatKernel (t - s) y‖ =
        ∫ y : Vec3, |TauCeti.heatKernel (t - s) (y + h) - TauCeti.heatKernel (t - s) y| := by
      simp [Real.norm_eq_abs]
    rw [show (fun z : Vec3 ↦ TauCeti.heatKernel (t - s) (z + h)) - TauCeti.heatKernel (t - s) =
        fun z ↦ TauCeti.heatKernel (t - s) (z + h) - TauCeti.heatKernel (t - s) z from rfl, habs]
    calc (∫ y : Vec3, |TauCeti.heatKernel (t - s) (y + h) - TauCeti.heatKernel (t - s) y|) *
            ‖F s‖
        ≤ (Ck * ‖h‖ ^ (1 / 2 : ℝ) * (t - s) ^ (-(1 / 4 : ℝ))) * ‖F s‖ :=
          mul_le_mul_of_nonneg_right (hCk hts h) (norm_nonneg _)
      _ = (Ck * ‖h‖ ^ (1 / 2 : ℝ)) * ((t - s) ^ (-(1 / 4 : ℝ)) * ‖F s‖) := by ring
  have hmono_int : ∫ s in Ioo t₀ t, ‖F s‖ ^ (3 / 2 : ℝ) ≤
      ∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ) :=
    setIntegral_mono_set hF_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
  have hnn_int : 0 ≤ ∫ s in Ioo t₀ t, ‖F s‖ ^ (3 / 2 : ℝ) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hTt_nn : 0 ≤ T - t₀ := by linarith [ht.1, ht.2]
  rw [hcomm]
  calc ‖∫ s in Ioo t₀ t,
          ((volume : Measure Vec3).translateLp p98 h
            (heatSG.toStronglyContinuousSemigroup.realOperator (t - s) (F s)) -
            heatSG.toStronglyContinuousSemigroup.realOperator (t - s) (F s))‖
      ≤ ∫ s in Ioo t₀ t,
          (Ck * ‖h‖ ^ (1 / 2 : ℝ)) * ((t - s) ^ (-(1 / 4 : ℝ)) * ‖F s‖) :=
        norm_integral_le_of_norm_le (hw_int.const_mul _) hpt
    _ = (Ck * ‖h‖ ^ (1 / 2 : ℝ)) *
          ∫ s in Ioo t₀ t, (t - s) ^ (-(1 / 4 : ℝ)) * ‖F s‖ :=
        integral_const_mul _ _
    _ ≤ (Ck * ‖h‖ ^ (1 / 2 : ℝ)) *
          ((4 : ℝ) ^ (1 / 3 : ℝ) * (t - t₀) ^ (1 / 12 : ℝ) *
            (∫ s in Ioo t₀ t, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hw_le (by positivity)
    _ ≤ (Ck * ‖h‖ ^ (1 / 2 : ℝ)) *
          ((4 : ℝ) ^ (1 / 3 : ℝ) * (T - t₀) ^ (1 / 12 : ℝ) *
            (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul ?_ (Real.rpow_le_rpow hnn_int hmono_int (by norm_num))
          (Real.rpow_nonneg hnn_int _) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (by linarith [ht.2]) (by norm_num))
          (by positivity)
    _ = Ck * (4 : ℝ) ^ (1 / 3 : ℝ) * (T - t₀) ^ (1 / 12 : ℝ) * ‖h‖ ^ (1 / 2 : ℝ) *
          (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by ring

private lemma norm_heatDuhamelLp_sub_of_le {C_k : ℝ} (hCk_pos : 0 < C_k)
    (hCk : ∀ {τ₁ τ₂ : ℝ}, 0 < τ₁ → τ₁ ≤ τ₂ →
      ∫ x : Vec3, |TauCeti.heatKernel τ₂ x - TauCeti.heatKernel τ₁ x| ≤
        C_k * (τ₂ - τ₁) ^ (1 / 4 : ℝ) * τ₁ ^ (-(1 / 4 : ℝ)))
    {t₀ T : ℝ} {F : ℝ → Lp Vec3 p98 (volume : Measure Vec3)}
    (hF_m : AEStronglyMeasurable F (volume.restrict (Ioo t₀ T)))
    (hF_int : IntegrableOn (fun s ↦ ‖F s‖ ^ (3 / 2 : ℝ)) (Ioo t₀ T) volume)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) (ht₂ : t₂ ∈ Icc t₀ T)
    (hle : t₁ ≤ t₂) :
    ‖heatDuhamelLp t₀ F t₂ - heatDuhamelLp t₀ F t₁‖ ≤
      max 1 (C_k * (4 : ℝ) ^ (1 / 3 : ℝ)) *
        ((t₂ - t₁) ^ (1 / 3 : ℝ) +
          (T - t₀) ^ (1 / 12 : ℝ) * (t₂ - t₁) ^ (1 / 4 : ℝ)) *
        (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  let S := heatSG.toStronglyContinuousSemigroup.realOperator
  have hsub₁ : Ioo t₀ t₁ ⊆ Ioo t₀ T := Ioo_subset_Ioo_right ht₁.2
  have hsub₂ : Ioo t₀ t₂ ⊆ Ioo t₀ T := Ioo_subset_Ioo_right ht₂.2
  have hsub12 : Ioo t₁ t₂ ⊆ Ioo t₀ T := Ioo_subset_Ioo ht₁.1 ht₂.2
  have hint₂ := integrableOn_heatDuhamel_integrand hF_m hF_int ht₂
  have hint₁ := integrableOn_heatDuhamel_integrand hF_m hF_int ht₁
  have hsplit_set : ∫ s in Ioo t₀ t₂, S (t₂ - s) (F s) =
      (∫ s in Ioo t₀ t₁, S (t₂ - s) (F s)) +
        ∫ s in Ioo t₁ t₂, S (t₂ - s) (F s) := by
    have hdisj : Disjoint (Ioo t₀ t₁) (Ioo t₁ t₂) :=
      Set.disjoint_left.mpr fun s hs1 hs2 ↦ lt_asymm hs1.2 hs2.1
    have h1 := setIntegral_union hdisj measurableSet_Ioo
      (hint₂.mono_set (Ioo_subset_Ioo_right hle))
      (hint₂.mono_set (Ioo_subset_Ioo_left ht₁.1))
    rw [← h1]
    refine setIntegral_congr_set ?_
    have hdiff_sub : Ioo t₀ t₂ \ (Ioo t₀ t₁ ∪ Ioo t₁ t₂) ⊆ {t₁} := by
      intro s ⟨⟨h1, h2⟩, hnu⟩
      simp only [mem_union, mem_Ioo, not_or] at hnu
      rcases lt_trichotomy s t₁ with hlt | rfl | hgt
      · exact False.elim (hnu.1 ⟨h1, hlt⟩)
      · exact mem_singleton s
      · exact False.elim (hnu.2 ⟨hgt, h2⟩)
    have hsub_u : Ioo t₀ t₁ ∪ Ioo t₁ t₂ ⊆ Ioo t₀ t₂ :=
      union_subset (Ioo_subset_Ioo_right hle) (Ioo_subset_Ioo_left ht₁.1)
    exact ae_eq_set.mpr
      ⟨measure_mono_null hdiff_sub (measure_singleton t₁),
        measure_mono_null (sdiff_subset_iff.mpr (by simpa using hsub_u)) measure_empty⟩
  have hdiff_eq : heatDuhamelLp t₀ F t₂ - heatDuhamelLp t₀ F t₁ =
      (∫ s in Ioo t₀ t₁, (S (t₂ - s) (F s) - S (t₁ - s) (F s))) +
        ∫ s in Ioo t₁ t₂, S (t₂ - s) (F s) := by
    dsimp only [heatDuhamelLp, S] at hsplit_set ⊢
    rw [hsplit_set, integral_sub (hint₂.mono_set (Ioo_subset_Ioo_right hle)) hint₁]
    abel
  have hnn_T : 0 ≤ ∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hTt_nn : 0 ≤ T - t₀ := by linarith [ht₁.1, ht₁.2]
  -- Tail term on `(t₁, t₂)`.
  have htail : ‖∫ s in Ioo t₁ t₂, S (t₂ - s) (F s)‖ ≤
      (t₂ - t₁) ^ (1 / 3 : ℝ) *
        (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
    obtain ⟨hn_int, hn_le⟩ := integral_norm_rpow_holder_const hle
      (hF_m.mono_measure (Measure.restrict_mono hsub12 le_rfl)) (hF_int.mono_set hsub12)
    have hmono : ∫ s in Ioo t₁ t₂, ‖F s‖ ^ (3 / 2 : ℝ) ≤
        ∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ) :=
      setIntegral_mono_set hF_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub12.eventuallySubset
    have hnn12 : 0 ≤ ∫ s in Ioo t₁ t₂, ‖F s‖ ^ (3 / 2 : ℝ) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc ‖∫ s in Ioo t₁ t₂, S (t₂ - s) (F s)‖
        ≤ ∫ s in Ioo t₁ t₂, ‖F s‖ :=
          norm_integral_le_of_norm_le hn_int
            (Eventually.of_forall fun s ↦ norm_heatSG_realOperator_le (t₂ - s) (F s))
      _ ≤ (t₂ - t₁) ^ (1 / 3 : ℝ) *
            (∫ s in Ioo t₁ t₂, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := hn_le
      _ ≤ (t₂ - t₁) ^ (1 / 3 : ℝ) *
            (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn12 hmono (by norm_num))
            (Real.rpow_nonneg (sub_nonneg.mpr hle) _)
  -- Kernel difference term on `(t₀, t₁)`.
  have hmain : ‖∫ s in Ioo t₀ t₁, (S (t₂ - s) (F s) - S (t₁ - s) (F s))‖ ≤
      C_k * (4 : ℝ) ^ (1 / 3 : ℝ) * (T - t₀) ^ (1 / 12 : ℝ) *
        (t₂ - t₁) ^ (1 / 4 : ℝ) *
        (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
    obtain ⟨hw_int, hw_le⟩ := integral_sub_rpow_neg_quarter_mul_norm_le ht₁.1
      (hF_m.mono_measure (Measure.restrict_mono hsub₁ le_rfl)) (hF_int.mono_set hsub₁)
    have hpt : ∀ᵐ s ∂volume.restrict (Ioo t₀ t₁),
        ‖S (t₂ - s) (F s) - S (t₁ - s) (F s)‖ ≤
          (C_k * (t₂ - t₁) ^ (1 / 4 : ℝ)) * ((t₁ - s) ^ (-(1 / 4 : ℝ)) * ‖F s‖) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hτ₁ : 0 < t₁ - s := sub_pos.mpr hs.2
      have hτ₁₂ : t₁ - s ≤ t₂ - s := sub_le_sub_right hle s
      have hτ₂ : 0 < t₂ - s := hτ₁.trans_le hτ₁₂
      have hk₁ := TauCeti.integrable_heatKernel (E := Vec3) hτ₁
      have hk₂ := TauCeti.integrable_heatKernel (E := Vec3) hτ₂
      dsimp only [S]
      rw [heatSG_realOperator_eq_convolutionLp hτ₂, heatSG_realOperator_eq_convolutionLp hτ₁,
        convolutionLp_sub hk₂ hk₁ (F s)]
      refine ((TauCeti.convolutionLp p98_ne_top _ volume).le_opNorm (F s)).trans ?_
      refine (mul_le_mul_of_nonneg_right (TauCeti.norm_convolutionLp_le p98_ne_top _)
        (norm_nonneg _)).trans ?_
      have hsub_eq : (t₂ - s) - (t₁ - s) = t₂ - t₁ := by ring
      have habs := hCk hτ₁ hτ₁₂
      rw [hsub_eq] at habs
      have hnorm_eq :
          ∫ y : Vec3, ‖(TauCeti.heatKernel (E := Vec3) (t₂ - s) -
            TauCeti.heatKernel (E := Vec3) (t₁ - s)) y‖ =
          ∫ y : Vec3, |TauCeti.heatKernel (t₂ - s) y - TauCeti.heatKernel (t₁ - s) y| := by
        simp [Real.norm_eq_abs]
      rw [hnorm_eq]
      calc (∫ y : Vec3, |TauCeti.heatKernel (t₂ - s) y - TauCeti.heatKernel (t₁ - s) y|) *
              ‖F s‖
          ≤ (C_k * (t₂ - t₁) ^ (1 / 4 : ℝ) * (t₁ - s) ^ (-(1 / 4 : ℝ))) * ‖F s‖ :=
            mul_le_mul_of_nonneg_right habs (norm_nonneg _)
        _ = (C_k * (t₂ - t₁) ^ (1 / 4 : ℝ)) *
              ((t₁ - s) ^ (-(1 / 4 : ℝ)) * ‖F s‖) := by ring
    have hmono : ∫ s in Ioo t₀ t₁, ‖F s‖ ^ (3 / 2 : ℝ) ≤
        ∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ) :=
      setIntegral_mono_set hF_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub₁.eventuallySubset
    have hnn1 : 0 ≤ ∫ s in Ioo t₀ t₁, ‖F s‖ ^ (3 / 2 : ℝ) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hδ_nn : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
    calc ‖∫ s in Ioo t₀ t₁, (S (t₂ - s) (F s) - S (t₁ - s) (F s))‖
        ≤ ∫ s in Ioo t₀ t₁, (C_k * (t₂ - t₁) ^ (1 / 4 : ℝ)) *
            ((t₁ - s) ^ (-(1 / 4 : ℝ)) * ‖F s‖) :=
          norm_integral_le_of_norm_le (hw_int.const_mul _) hpt
      _ = (C_k * (t₂ - t₁) ^ (1 / 4 : ℝ)) *
            ∫ s in Ioo t₀ t₁, (t₁ - s) ^ (-(1 / 4 : ℝ)) * ‖F s‖ :=
          integral_const_mul _ _
      _ ≤ (C_k * (t₂ - t₁) ^ (1 / 4 : ℝ)) *
            ((4 : ℝ) ^ (1 / 3 : ℝ) * (t₁ - t₀) ^ (1 / 12 : ℝ) *
              (∫ s in Ioo t₀ t₁, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ ≤ (C_k * (t₂ - t₁) ^ (1 / 4 : ℝ)) *
            ((4 : ℝ) ^ (1 / 3 : ℝ) * (T - t₀) ^ (1 / 12 : ℝ) *
              (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul ?_ (Real.rpow_le_rpow hnn1 hmono (by norm_num))
            (Real.rpow_nonneg hnn1 _) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (sub_nonneg.mpr ht₁.1) (by linarith [ht₁.2]) (by norm_num))
            (by positivity)
      _ = C_k * (4 : ℝ) ^ (1 / 3 : ℝ) * (T - t₀) ^ (1 / 12 : ℝ) *
            (t₂ - t₁) ^ (1 / 4 : ℝ) *
            (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by ring
  let M : ℝ := max 1 (C_k * (4 : ℝ) ^ (1 / 3 : ℝ))
  let R : ℝ := (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
  have hR_nn : 0 ≤ R := Real.rpow_nonneg hnn_T _
  have hδ_nn : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
  rw [hdiff_eq]
  calc ‖(∫ s in Ioo t₀ t₁, (S (t₂ - s) (F s) - S (t₁ - s) (F s))) +
          ∫ s in Ioo t₁ t₂, S (t₂ - s) (F s)‖
      ≤ ‖∫ s in Ioo t₀ t₁, (S (t₂ - s) (F s) - S (t₁ - s) (F s))‖ +
          ‖∫ s in Ioo t₁ t₂, S (t₂ - s) (F s)‖ := norm_add_le _ _
    _ ≤ C_k * (4 : ℝ) ^ (1 / 3 : ℝ) * (T - t₀) ^ (1 / 12 : ℝ) *
            (t₂ - t₁) ^ (1 / 4 : ℝ) * R +
          (t₂ - t₁) ^ (1 / 3 : ℝ) * R := add_le_add hmain htail
    _ ≤ M * ((T - t₀) ^ (1 / 12 : ℝ) * (t₂ - t₁) ^ (1 / 4 : ℝ)) * R +
          M * (t₂ - t₁) ^ (1 / 3 : ℝ) * R := by
        refine add_le_add ?_ ?_
        · rw [show C_k * (4 : ℝ) ^ (1 / 3 : ℝ) * (T - t₀) ^ (1 / 12 : ℝ) *
              (t₂ - t₁) ^ (1 / 4 : ℝ) * R =
              (C_k * (4 : ℝ) ^ (1 / 3 : ℝ)) *
                ((T - t₀) ^ (1 / 12 : ℝ) * (t₂ - t₁) ^ (1 / 4 : ℝ)) * R by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hR_nn
        · rw [show (t₂ - t₁) ^ (1 / 3 : ℝ) * R =
              1 * (t₂ - t₁) ^ (1 / 3 : ℝ) * R by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ_nn _)) hR_nn
    _ = M * ((t₂ - t₁) ^ (1 / 3 : ℝ) +
          (T - t₀) ^ (1 / 12 : ℝ) * (t₂ - t₁) ^ (1 / 4 : ℝ)) * R := by ring

/-- Quantitative temporal Hölder modulus for the heat Duhamel potential on $[t_0, T]$, with
universal constant independent of $t_0, T, F, t_1, t_2$. -/
theorem exists_temporal_modulus_heatDuhamelLp :
    ∃ C_t : ℝ, 0 < C_t ∧ ∀ {t₀ T : ℝ} {F : ℝ → Lp Vec3 p98 (volume : Measure Vec3)},
      AEStronglyMeasurable F (volume.restrict (Ioo t₀ T)) →
      IntegrableOn (fun s ↦ ‖F s‖ ^ (3 / 2 : ℝ)) (Ioo t₀ T) volume →
      ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc t₀ T → t₂ ∈ Icc t₀ T →
        ‖heatDuhamelLp t₀ F t₂ - heatDuhamelLp t₀ F t₁‖ ≤
          C_t * (|t₂ - t₁| ^ (1 / 3 : ℝ) +
              (T - t₀) ^ (1 / 12 : ℝ) * |t₂ - t₁| ^ (1 / 4 : ℝ)) *
            (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  obtain ⟨Ck, hCk_pos, hCk⟩ := exists_integral_abs_heatKernel_sub_le
  refine ⟨max 1 (Ck * (4 : ℝ) ^ (1 / 3 : ℝ)), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun {t₀ T F} hF_m hF_int {t₁ t₂} ht₁ ht₂ ↦ ?_⟩
  rcases le_total t₁ t₂ with hle | hle
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using
      norm_heatDuhamelLp_sub_of_le hCk_pos hCk hF_m hF_int ht₁ ht₂ hle
  · rw [← norm_neg, neg_sub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact norm_heatDuhamelLp_sub_of_le hCk_pos hCk hF_m hF_int ht₂ ht₁ hle

/-- Continuity of $t \mapsto W(t)$ on $[t_0, T]$ in $L^{9/8}(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem continuousOn_heatDuhamelLp {t₀ T : ℝ}
    {F : ℝ → Lp Vec3 p98 (volume : Measure Vec3)}
    (hF_m : AEStronglyMeasurable F (volume.restrict (Ioo t₀ T)))
    (hF_int : IntegrableOn (fun s ↦ ‖F s‖ ^ (3 / 2 : ℝ)) (Ioo t₀ T) volume) :
    ContinuousOn (heatDuhamelLp t₀ F) (Icc t₀ T) := by
  obtain ⟨C_t, hCt_pos, hCt⟩ := exists_temporal_modulus_heatDuhamelLp
  let R : ℝ := (∫ s in Ioo t₀ T, ‖F s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
  let ω : ℝ → ℝ := fun r ↦ C_t * (|r| ^ (1 / 3 : ℝ) +
    (T - t₀) ^ (1 / 12 : ℝ) * |r| ^ (1 / 4 : ℝ)) * R
  have hω_zero : Tendsto ω (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ |r| ^ (1 / 3 : ℝ)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ |r| ^ (1 / 3 : ℝ)) :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp continuous_abs
      simpa using hc.tendsto 0
    have h2 : Tendsto (fun r : ℝ ↦ |r| ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ |r| ^ (1 / 4 : ℝ)) :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).comp continuous_abs
      simpa using hc.tendsto 0
    simpa [ω] using ((h1.add (h2.const_mul _)).const_mul C_t).mul_const R
  intro t₁ ht₁
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hω⟩ := Metric.tendsto_nhds_nhds.mp hω_zero ε hε
  refine ⟨δ, hδ, fun t₂ ht₂ hdist ↦ ?_⟩
  rw [dist_eq_norm]
  refine (hCt hF_m hF_int ht₁ ht₂).trans_lt ?_
  have hmem : dist (t₂ - t₁) 0 < δ := by simpa [Real.dist_eq] using hdist
  have hlt := hω hmem
  rw [Real.dist_eq, sub_zero] at hlt
  exact (le_abs_self _).trans_lt hlt

/-! ### Joint Fréchet–Kolmogorov / Arzelà–Ascoli compactness -/

/-- **Uniform-in-time $L^{9/8}$ compactness for heat Duhamel potentials**: any sequence of forcing
terms $F_k \in L^{3/2}((t_0, 0); L^{9/8}(\mathbb{R}^3))$ with uniform norm bound whose Duhamel
potentials vanish a.e. outside $B_{3a/2}$ at every $t \in [-a^2, 0]$ admits a strictly increasing
subsequence converging uniformly on $[-a^2, 0]$ in $L^{9/8}(\mathbb{R}^3)$. -/
theorem exists_subseq_tendstoUniformly_heatDuhamelLp {a t₀ M_F : ℝ}
    (ht₀ : t₀ ≤ -(a ^ 2)) (hMF : 0 ≤ M_F)
    {F : ℕ → ℝ → Lp Vec3 p98 (volume : Measure Vec3)}
    (hF_m : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Ioo t₀ 0)))
    (hF_int : ∀ k, IntegrableOn (fun s ↦ ‖F k s‖ ^ (3 / 2 : ℝ)) (Ioo t₀ 0) volume)
    (hF_bd : ∀ k, (∫ s in Ioo t₀ 0, ‖F k s‖ ^ (3 / 2 : ℝ)) ≤ M_F)
    (hsupp : ∀ k, ∀ t ∈ Icc (-(a ^ 2)) 0,
      ∀ᵐ x ∂volume, x ∉ unitBall (3 * a / 2) →
        (heatDuhamelLp t₀ (F k) t : Vec3 → Vec3) x = 0) :
    ∃ (φ : ℕ → ℕ) (g : C(Icc (-(a ^ 2)) 0, Lp Vec3 p98 (volume : Measure Vec3))),
      StrictMono φ ∧
        TendstoUniformly
          (fun k (t : Icc (-(a ^ 2)) 0) ↦ heatDuhamelLp t₀ (F (φ k)) t.1) g atTop := by
  let K : Set ℝ := Icc (-(a ^ 2)) 0
  have hK_sub : K ⊆ Icc t₀ 0 := Icc_subset_Icc_left ht₀
  let G : ℕ → C(K, Lp Vec3 p98 (volume : Measure Vec3)) := fun k ↦
    ⟨fun t ↦ heatDuhamelLp t₀ (F k) t.1,
      ((continuousOn_heatDuhamelLp (hF_m k) (hF_int k)).mono hK_sub).comp_continuous
        continuous_subtype_val fun t ↦ t.2⟩
  obtain ⟨C_t, hCt_pos, hCt⟩ := exists_temporal_modulus_heatDuhamelLp
  obtain ⟨C_x, hCx_pos, hCx⟩ := exists_spatial_modulus_heatDuhamelLp
  have ht₀_neg : 0 ≤ 0 - t₀ := by nlinarith [sq_nonneg a]
  let R₀ : ℝ := M_F ^ (2 / 3 : ℝ)
  have hR₀_nn : 0 ≤ R₀ := Real.rpow_nonneg hMF _
  have hFk_rpow :
      ∀ k, (∫ s in Ioo t₀ 0, ‖F k s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤ R₀ :=
    fun k ↦ Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (hF_bd k) (by norm_num)
  -- Equicontinuity in `C(K, Lp Vec3 p98 volume)`.
  have hequi : Equicontinuous (fun k ↦ ⇑(G k)) := by
    intro t₁
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let ω : ℝ → ℝ := fun r ↦ C_t * (|r| ^ (1 / 3 : ℝ) +
      (0 - t₀) ^ (1 / 12 : ℝ) * |r| ^ (1 / 4 : ℝ)) * R₀
    have hω_zero : Tendsto ω (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ |r| ^ (1 / 3 : ℝ)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ ↦ |r| ^ (1 / 3 : ℝ)) :=
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp continuous_abs
        simpa using hc.tendsto 0
      have h2 : Tendsto (fun r : ℝ ↦ |r| ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ ↦ |r| ^ (1 / 4 : ℝ)) :=
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).comp continuous_abs
        simpa using hc.tendsto 0
      simpa [ω] using ((h1.add (h2.const_mul _)).const_mul C_t).mul_const R₀
    obtain ⟨δ, hδ, hω⟩ := Metric.tendsto_nhds_nhds.mp hω_zero ε hε
    refine ⟨δ, hδ, fun t₂ hdist k ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    dsimp only [G, ContinuousMap.coe_mk]
    have h1 := hCt (hF_m k) (hF_int k) (hK_sub t₁.2) (hK_sub t₂.2)
    have h2 : C_t * (|t₂.1 - t₁.1| ^ (1 / 3 : ℝ) +
          (0 - t₀) ^ (1 / 12 : ℝ) * |t₂.1 - t₁.1| ^ (1 / 4 : ℝ)) *
          (∫ s in Ioo t₀ 0, ‖F k s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
          ω (t₂.1 - t₁.1) :=
      mul_le_mul_of_nonneg_left (hFk_rpow k) (by positivity)
    have hlt := hω (by simpa [Subtype.dist_eq, Real.dist_eq] using hdist)
    rw [Real.dist_eq, sub_zero] at hlt
    exact (h1.trans h2).trans_lt ((le_abs_self _).trans_lt hlt)
  -- Pointwise relative compactness via Fréchet–Kolmogorov in `Lp Vec3 p98 volume`.
  have hpt_cpt : ∀ t : K,
      ∃ Q : Set (Lp Vec3 p98 (volume : Measure Vec3)), IsCompact Q ∧ ∀ k, G k t ∈ Q := by
    intro t
    let S : Set (Lp Vec3 p98 (volume : Measure Vec3)) := Set.range (fun k ↦ G k t)
    refine ⟨closure S, ?_, fun k ↦ subset_closure (mem_range_self k)⟩
    refine TauCeti.isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl p98_ne_top
      (s := unitBall (3 * a / 2)) isBounded_ball ?_
      (M := ENNReal.ofReal ((0 - t₀) ^ (1 / 3 : ℝ) * R₀)) ENNReal.ofReal_ne_top ?_ ?_
    · rintro f ⟨k, rfl⟩
      exact hsupp k t.1 t.2
    · rintro f ⟨k, rfl⟩
      have hnorm : ‖G k t‖ ≤ (0 - t₀) ^ (1 / 3 : ℝ) * R₀ :=
        (norm_heatDuhamelLp_le (hF_m k) (hF_int k) (hK_sub t.2)).trans
          (mul_le_mul_of_nonneg_left (hFk_rpow k) (Real.rpow_nonneg ht₀_neg _))
      rw [← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hnorm
    · intro ε hε
      let K_x : ℝ := C_x * (0 - t₀) ^ (1 / 12 : ℝ) * R₀ + 1
      have hKx_pos : 0 < K_x := by positivity
      obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
        by_cases htop : ε = ∞
        · exact ⟨1, one_pos, htop ▸ le_top⟩
        · exact ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' htop),
            (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans
              (by rw [ENNReal.ofReal_toReal htop])⟩
      let δ : ℝ := (η / K_x) ^ 2
      have hδ_pos : 0 < δ := sq_pos_of_pos (div_pos hη_pos hKx_pos)
      refine ⟨δ, hδ_pos, ?_⟩
      rintro f ⟨k, rfl⟩ h hh
      rw [← Measure.enorm_translateLp_sub h (G k t)]
      have hbd : ‖(volume : Measure Vec3).translateLp p98 h (G k t) - G k t‖ ≤ η := by
        have h1 := hCx (hF_m k) (hF_int k) (hK_sub t.2) h
        have h2 : C_x * (0 - t₀) ^ (1 / 12 : ℝ) * ‖h‖ ^ (1 / 2 : ℝ) *
            (∫ s in Ioo t₀ 0, ‖F k s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
            (C_x * (0 - t₀) ^ (1 / 12 : ℝ) * R₀) * ‖h‖ ^ (1 / 2 : ℝ) := by
          calc C_x * (0 - t₀) ^ (1 / 12 : ℝ) * ‖h‖ ^ (1 / 2 : ℝ) *
                (∫ s in Ioo t₀ 0, ‖F k s‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
              ≤ C_x * (0 - t₀) ^ (1 / 12 : ℝ) * ‖h‖ ^ (1 / 2 : ℝ) * R₀ :=
                mul_le_mul_of_nonneg_left (hFk_rpow k) (by positivity)
            _ = (C_x * (0 - t₀) ^ (1 / 12 : ℝ) * R₀) * ‖h‖ ^ (1 / 2 : ℝ) := by ring
        have hh_sq : ‖h‖ ^ (1 / 2 : ℝ) ≤ η / K_x := by
          rw [← Real.sqrt_eq_rpow]
          exact (Real.sqrt_le_sqrt hh.le).trans_eq
            (Real.sqrt_sq (div_nonneg hη_pos.le hKx_pos.le))
        calc ‖(volume : Measure Vec3).translateLp p98 h (G k t) - G k t‖
            ≤ (C_x * (0 - t₀) ^ (1 / 12 : ℝ) * R₀) * ‖h‖ ^ (1 / 2 : ℝ) := h1.trans h2
          _ ≤ K_x * (η / K_x) :=
              mul_le_mul (by dsimp [K_x]; linarith) hh_sq (Real.rpow_nonneg (norm_nonneg _) _)
                hKx_pos.le
          _ = η := mul_div_cancel₀ η hKx_pos.ne'
      calc ‖(volume : Measure Vec3).translateLp p98 h (G k t) - G k t‖ₑ
          = ENNReal.ofReal ‖(volume : Measure Vec3).translateLp p98 h (G k t) - G k t‖ := by
            rw [ofReal_norm]
        _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hbd
        _ ≤ ε := hη_le
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨g, -, φ, hφ, hlim⟩ := (ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (f := G) hequi hpt_cpt).tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  refine ⟨φ, g, hφ, ?_⟩
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim

end IncompressibleNavierStokes

end
