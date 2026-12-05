module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.PressurePoisson
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ParabolicScaling
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy.LocalEnergy
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SuitabilityScaling
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Distribution.TestFunction.FourierSeries
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Unit-Ball Pressure Poisson Identity and Local Energy Bounds

Ports the slicewise distributional pressure Poisson identity and the Caffarelli–Kohn–Nirenberg
local energy inequality from $\mathbb{R}^3 \times (-1, 0)$ to suitable weak solutions defined on
the unit space-time ball $B_1(0) \times (-1, 0)$, and deduces uniform interior-cylinder energy
bounds on $\overline{B}_{3/4}(0) \times [-(3/4)^2, 0]$.

## Main declarations
* `IncompressibleNavierStokes.ae_slice_pressure_poisson_unitBall`
* `IncompressibleNavierStokes.unitBallLocalEnergyConst`
* `IncompressibleNavierStokes.unitBallLocalEnergyConst_pos`
* `IncompressibleNavierStokes.scaledEnergyA_add_scaledDirichletE_half_le_unitBall`
* `IncompressibleNavierStokes.unitBall_interior_subcyl_energy_bound`

## Source correspondence
* Unit-ball localizations of `ScaledEnergy/PressurePoisson.lean` and
  `ScaledEnergy/LocalEnergy.lean`.
-/

public section
noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter InnerProductSpace TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform Gradient Laplacian LineDeriv
  RealInnerProductSpace Topology

/-! ### Unit-ball domain helpers -/

private lemma unitParabolicCyl_subset_unitBall_slab {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    unitParabolicCyl r ⊆ euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) 0 := by
  rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub]
  exact Set.prod_mono (ball_subset_ball hr1) (Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl)

private lemma hasSliceL2BoundOn_origin_of_unitBall {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : HasSliceL2BoundOn u (0, 0) r := by
  obtain ⟨_, _, _, _, _, _, _, _, E₀, _, hE₀, hslice, _, _, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  refine hasSliceL2BoundOn_iff.mpr ⟨E₀, hE₀, ?_⟩; rw [zero_sub]
  refine (ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl) hslice).mono fun t ⟨hlp, hle, _⟩ ↦
    ⟨hlp.mono_measure (Measure.restrict_mono (ball_subset_ball hr1) le_rfl),
      (setIntegral_mono_set hlp.norm.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (ball_subset_ball hr1).eventuallySubset).trans hle⟩

private lemma integrableOn_unitParabolicCyl_norm_pow_three_of_unitBall
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (unitParabolicCyl ρ) volume := by
  obtain ⟨_, _, hu_m, _, _, _, _, _, _, H, _, hslice, _, hH_int, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hsub : parabolicCyl (0, 0) ρ ⊆ euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) 0 := by
    rw [← unitParabolicCyl_def]; exact unitParabolicCyl_subset_unitBall_slab hρ.le hρ1
  have hu_mρ := hu_m.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h103 := integrableOn_parabolicCyl_norm_rpow_ten_div_three hρ hu_mρ
    (hasSliceL2BoundOn_origin_of_unitBall hsw hρ hρ1) (hH_int.mono_set hsub)
    (by
      rw [zero_sub]; exact (ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl) hslice).mono
        fun _ ht ↦ ht.2.2.mono (ball_subset_ball hρ1))
  have : IsFiniteMeasure (volume.restrict (parabolicCyl (0, 0) ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_parabolicCyl_lt_top _ _⟩
  have hm103 : MemLp u (ENNReal.ofReal (10 / 3)) (volume.restrict (parabolicCyl (0, 0) ρ)) :=
    (integrable_norm_rpow_iff hu_mρ (by norm_num) ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact h103)
  simpa [unitParabolicCyl_def, IntegrableOn, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
    Real.rpow_ofNat] using (hm103.mono_exponent
      (ENNReal.ofReal_le_ofReal (by norm_num : (3 : ℝ) ≤ 10 / 3))).integrable_norm_rpow
      (by norm_num) ENNReal.ofReal_ne_top

/-! ### Slicewise pressure Poisson equation on unit-ball solutions -/

private lemma tsupport_gradient_subset (f : Vec3 → ℝ) : tsupport (∇ f) ⊆ tsupport f :=
  closure_minimal (fun _ hx ↦ by_contra fun h ↦ hx (TauCeti.gradient_of_notMem_tsupport h))
    (isClosed_tsupport f)

private lemma testFun_sum_apply {Ω : Opens Vec3} {ι : Type*} (s : Finset ι)
    (f : ι → 𝓓(Ω, ℝ)) (x : Vec3) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction <;> simp [*]

private lemma gradient_testFun_apply {Ω : Opens Vec3} (φ : 𝓓(Ω, ℝ)) (x : Vec3) (i : Fin 3) :
    ∇ (φ : Vec3 → ℝ) x i = ∂_{(single i (1 : ℝ) : Vec3)} φ x := by
  rw [show ∇ (φ : Vec3 → ℝ) x i = ⟪∇ (φ : Vec3 → ℝ) x, single i (1 : ℝ)⟫ by
      rw [PiLp.inner_apply]; simp,
    inner_gradient_left, TestFunction.lineDerivOp_apply_eq_fderiv]

private lemma testFun_laplacian_eq_sum {Ω : Opens Vec3} (φ : 𝓓(Ω, ℝ)) (x : Vec3) :
    Δ (φ : Vec3 → ℝ) x =
      ∑ i : Fin 3, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)} φ) x := by
  rw [← TestFunction.laplacianCLM_apply φ x,
    LineDeriv.laplacianCLM_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ) φ, testFun_sum_apply]
  simp only [EuclideanSpace.basisFun_apply]

private lemma ae_slice_pressure_poisson_single_unitBall {u : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π)
    {ρ : ℝ} (hρ1 : ρ ≤ 1) (φ : 𝓓(⟨ball (0 : Vec3) ρ, isOpen_ball⟩, ℝ)) :
    ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
      (∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t)) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (u (x, t) i * u (x, t) j) = 0 := by
  obtain ⟨_, _, hu_m, hπ_m, hπ_int, _, _, hdiv, E₀, H, _, hslice, hH_m, hH_int, hmom, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hQ_eq : unitBall (2 * (1 / 2 : ℝ)) ×ˢ Ioo (-1 : ℝ) 0 = parabolicCyl (0, 0) 1 := by
    rw [parabolicCyl_def, unitBall_def, euclidBall_def, zero_sub, one_pow,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  have hB_eq : unitBall (2 * (1 / 2 : ℝ)) = euclidBall (0 : Vec3) 1 := by
    rw [unitBall_def, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  have hu_m1 : AEStronglyMeasurable u (volume.restrict (parabolicCyl (0, 0) 1)) := by
    rwa [parabolicCyl_def, zero_sub, one_pow]
  have hH_m1 : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) 1)) := by
    rwa [parabolicCyl_def, zero_sub, one_pow]
  have hH_int1 : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) 1) volume := by
    rwa [parabolicCyl_def, zero_sub, one_pow]
  have hb_int := integrableOn_parabolicCyl_convectiveForce_rpow zero_lt_one hu_m1 hH_m1
    (hasSliceL2BoundOn_origin_of_unitBall hsw zero_lt_one le_rfl) hH_int1
    (by rw [zero_sub, one_pow]; exact hslice.mono fun _ ht ↦ ht.2.2)
  have hφ_sub : tsupport (φ : Vec3 → ℝ) ⊆ unitBall (2 * (1 / 2 : ℝ)) := by
    rw [hB_eq, euclidBall_def]; exact φ.tsupport_subset.trans (ball_subset_ball hρ1)
  have hpois := ae_integral_pressure_mul_laplacian_eq_convectiveForce (a := 1 / 2) (t₁ := -1)
    (t₂ := 0) (E₀ := E₀) (hQ_eq ▸ hu_m1) (hQ_eq ▸ hH_m1) (by rwa [hB_eq]) (by rwa [hB_eq])
    (hQ_eq ▸ hH_int1) (hQ_eq ▸ hb_int)
    (by rw [hB_eq]; exact (hdiv.and hslice).mono fun t ⟨hd, hlp, hle, hG⟩ ↦ ⟨hd, hlp, hle, hG⟩)
    (by rwa [hB_eq]) φ.contDiff φ.hasCompactSupport hφ_sub
  have hH_prod : Integrable (fun z ↦ velGradNormSq (H z))
      ((volume.restrict (euclidBall (0 : Vec3) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 0))) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hH_int
    exact hH_int
  have hH_sl := ((integrable_prod_iff' hH_prod.aestronglyMeasurable).mp hH_prod).1
  have hgrad_cd : ContDiff ℝ ∞ (∇ (φ : Vec3 → ℝ)) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (φ.contDiff.fderiv_right (by simp))
  have hgrad_cs : HasCompactSupport (∇ (φ : Vec3 → ℝ)) :=
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset _)
  have hgrad_sub : tsupport (∇ (φ : Vec3 → ℝ)) ⊆ euclidBall (0 : Vec3) 1 :=
    (tsupport_gradient_subset _).trans (by rw [← hB_eq]; exact hφ_sub)
  filter_upwards [hpois, hdiv, hslice, hH_sl] with t hpt hdt hst hHt
  rw [hB_eq] at hpt
  have hibp := integral_convPairing_eq_neg_integral_inner_convectiveForce
    (isOpen_euclidBall 0 1) hdt hst.2.2 hst.1 (memLp_velGrad_of_hasWeakVelGradOn hst.2.2 hHt)
    hgrad_cd hgrad_cs hgrad_sub
  have hpt_eq : (∫ x in euclidBall (0 : Vec3) 1, π (x, t) * Δ (φ : Vec3 → ℝ) x) =
      ∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : Δ (φ : Vec3 → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (by rw [← hB_eq]; exact hφ_sub (TauCeti.tsupport_laplacian_subset _ hm))
      rw [h0, mul_zero]]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hu_ij (i j : Fin 3) :
      IntegrableOn (fun x ↦ u (x, t) i * u (x, t) j) (euclidBall (0 : Vec3) 1) volume := by
    have hm := hst.1.aestronglyMeasurable
    refine hst.1.norm.integrable_sq.mono'
      (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm).mul
        ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (PiLp.norm_apply_le (u (x, t)) i) (PiLp.norm_apply_le (u (x, t)) j)
          (abs_nonneg _) (norm_nonneg _))
  have hconv_term (i j : Fin 3) :
      IntegrableOn (fun x ↦ ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
        (u (x, t) i * u (x, t) j)) (euclidBall (0 : Vec3) 1) volume := by
    let dφ := ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)
    let dφ1 : 𝓓(⟨euclidBall (0 : Vec3) 1, isOpen_euclidBall 0 1⟩, ℝ) :=
      ⟨dφ, dφ.contDiff, dφ.hasCompactSupport, dφ.tsupport_subset.trans (ball_subset_ball hρ1)⟩
    exact (dφ1.integrable_smul (hu_ij i j).locallyIntegrableOn).integrableOn
  have hconv_eq :
      (∫ x in euclidBall (0 : Vec3) 1,
        convPairing (u (x, t)) (fun i j ↦ ∇ (fun y ↦ ∇ (φ : Vec3 → ℝ) y i) x j)) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
          (u (x, t) i * u (x, t) j) := by
    have hpt_pair (x : Vec3) :
        convPairing (u (x, t)) (fun i j ↦ ∇ (fun y ↦ ∇ (φ : Vec3 → ℝ) y i) x j) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
              (u (x, t) i * u (x, t) j) := by
      rw [convPairing_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hgi : (fun y ↦ ∇ (φ : Vec3 → ℝ) y i) =
          ((∂_{(single i (1 : ℝ) : Vec3)} φ :
            𝓓(⟨ball (0 : Vec3) ρ, isOpen_ball⟩, ℝ)) : Vec3 → ℝ) :=
        funext fun y ↦ gradient_testFun_apply φ y i
      rw [hgi, gradient_testFun_apply (∂_{(single i (1 : ℝ) : Vec3)} φ) x j,
        TestFunction.lineDerivOp_comm φ]; ring
    simp_rw [hpt_pair]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hconv_term i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hconv_term i j]
    refine Finset.sum_congr rfl fun j _ ↦ setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx ↦ by
        let dφ := ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (ball_subset_ball hρ1 (dφ.tsupport_subset hm)), zero_mul]
  change _ = -∫ x in euclidBall (0 : Vec3) 1, ⟪convectiveForce u H (x, t), ∇ (φ : Vec3 → ℝ) x⟫
    at hibp
  linarith [hpt_eq, hpt, hibp, hconv_eq]

/-! ### Countable Fourier-series upgrade on concentric balls -/

private def evalVec3CLM (v : Vec3) : (Vec3 →L[ℝ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ L v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖v‖ (fun L ↦ by simpa [mul_comm] using L.le_opNorm v)

private def dirDerivSupportedCLM (K : Compacts Vec3) (v : Vec3) :
    𝓓_{K}(Vec3, ℂ) →L[ℂ] 𝓓_{K}(Vec3, ℂ) :=
  (ContDiffMapSupportedIn.postcompCLM (evalVec3CLM v)).comp
    (ContDiffMapSupportedIn.fderivCLM ℂ ⊤ ⊤)

private lemma dirDerivSupportedCLM_apply (K : Compacts Vec3) (v : Vec3)
    (ψ : 𝓓_{K}(Vec3, ℂ)) (x : Vec3) :
    dirDerivSupportedCLM K v ψ x = fderiv ℝ (ψ : Vec3 → ℂ) x v := by
  simp only [dirDerivSupportedCLM, ContinuousLinearMap.comp_apply,
    ContDiffMapSupportedIn.postcompCLM_apply, Function.comp_apply,
    ContDiffMapSupportedIn.fderivCLM_apply_of_le ℂ ψ (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤)]
  rfl

private def clmPartTestFun {ρ : ℝ} {K : Compacts Vec3} (L : ℂ →L[ℝ] ℝ)
    (hK : (K : Set Vec3) ⊆ ball (0 : Vec3) ρ) (ψ : 𝓓_{K}(Vec3, ℂ)) :
    𝓓(⟨ball (0 : Vec3) ρ, isOpen_ball⟩, ℝ) :=
  ⟨fun x ↦ L (ψ x), L.contDiff.comp ψ.contDiff, ψ.hasCompactSupport.comp_left L.map_zero,
    (tsupport_comp_subset L.map_zero (ψ : Vec3 → ℂ)).trans (ψ.tsupport_subset.trans hK)⟩

private lemma lineDerivOp_lineDerivOp_clmPartTestFun {ρ : ℝ} {K : Compacts Vec3}
    (L : ℂ →L[ℝ] ℝ) (hK : (K : Set Vec3) ⊆ ball (0 : Vec3) ρ) (ψ : 𝓓_{K}(Vec3, ℂ))
    (v u : Vec3) (x : Vec3) :
    ∂_{v} (∂_{u} (clmPartTestFun L hK ψ)) x =
      L (dirDerivSupportedCLM K v (dirDerivSupportedCLM K u ψ) x) := by
  let du : 𝓓(⟨ball (0 : Vec3) ρ, isOpen_ball⟩, ℝ) := ∂_{u} (clmPartTestFun L hK ψ)
  have hfun : (du : Vec3 → ℝ) = fun y ↦ L (dirDerivSupportedCLM K u ψ y) := funext fun y ↦ by
    have hd1 := L.hasFDerivAt.comp y (ψ.contDiff.differentiable (by simp) y).hasFDerivAt
    rw [TestFunction.lineDerivOp_apply_eq_fderiv, dirDerivSupportedCLM_apply]
    exact congr_arg (fun f : Vec3 →L[ℝ] ℝ ↦ f u) hd1.fderiv
  have hd := L.hasFDerivAt.comp x
    ((dirDerivSupportedCLM K u ψ).contDiff.differentiable (by simp) x).hasFDerivAt
  change ∂_{v} du x = L (dirDerivSupportedCLM K v (dirDerivSupportedCLM K u ψ) x)
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, hfun, dirDerivSupportedCLM_apply]
  exact congr_arg (fun f : Vec3 →L[ℝ] ℝ ↦ f v) hd.fderiv

private def complexPoissonCLM (K : Compacts Vec3) (w : Vec3 → Vec3) (p : Vec3 → ℝ) :
    𝓓_{K}(Vec3, ℂ) →L[ℂ] ℂ :=
  (∑ i : Fin 3,
    (ContDiffMapSupportedIn.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume
      (fun x ↦ (p x : ℂ))).comp
      ((dirDerivSupportedCLM K (single i (1 : ℝ))).comp
        (dirDerivSupportedCLM K (single i (1 : ℝ))))) +
  ∑ i : Fin 3, ∑ j : Fin 3,
    (ContDiffMapSupportedIn.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume
      (fun x ↦ ((w x i * w x j : ℝ) : ℂ))).comp
      ((dirDerivSupportedCLM K (single i (1 : ℝ))).comp
        (dirDerivSupportedCLM K (single j (1 : ℝ))))

private lemma clm_complexPoissonCLM_eq {ρ : ℝ} {K : Compacts Vec3} (L : ℂ →L[ℝ] ℝ)
    (hK : (K : Set Vec3) ⊆ ball (0 : Vec3) ρ) {w : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hp : IntegrableOn p K volume)
    (hw : ∀ i j : Fin 3, IntegrableOn (fun x ↦ w x i * w x j) K volume)
    (ψ : 𝓓_{K}(Vec3, ℂ)) :
    L (complexPoissonCLM K w p ψ) =
      (∫ x, Δ (clmPartTestFun L hK ψ : Vec3 → ℝ) x * p x) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)}
            (clmPartTestFun L hK ψ)) x * (w x i * w x j) := by
  have hpC : IntegrableOn (fun x ↦ (p x : ℂ)) K volume := Complex.ofRealCLM.integrable_comp hp
  have hterm {f : Vec3 → ℝ} (hf : IntegrableOn f K volume) (η : 𝓓_{K}(Vec3, ℂ)) :
      L (ContDiffMapSupportedIn.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume
          (fun x ↦ (f x : ℂ)) η) = ∫ x, L (η x) * f x := by
    have hfC : IntegrableOn (fun x ↦ (f x : ℂ)) K volume := Complex.ofRealCLM.integrable_comp hf
    rw [ContDiffMapSupportedIn.integralAgainstBilinCLM_eq_integral hfC,
      ← L.integral_comp_comm (η.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hfC)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show (ContinuousLinearMap.mul ℂ ℂ) (η x) (f x : ℂ) = f x • η x by
      simp [Complex.real_smul, mul_comm], L.map_smul, smul_eq_mul, mul_comm]
  simp only [complexPoissonCLM, add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sum]
  congr 1
  · have hlap_int (i : Fin 3) :
        Integrable (fun x ↦ ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)}
          (clmPartTestFun L hK ψ)) x * p x) volume := by
      have hint := ((dirDerivSupportedCLM K (single i (1 : ℝ))
        (dirDerivSupportedCLM K (single i (1 : ℝ)) ψ)).integrable_bilin
        (ContinuousLinearMap.mul ℂ ℂ) hpC)
      refine (L.integrable_comp hint).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [show (ContinuousLinearMap.mul ℂ ℂ)
          (dirDerivSupportedCLM K (single i (1 : ℝ))
            (dirDerivSupportedCLM K (single i (1 : ℝ)) ψ) x) (p x : ℂ) =
          p x • dirDerivSupportedCLM K (single i (1 : ℝ))
            (dirDerivSupportedCLM K (single i (1 : ℝ)) ψ) x by
        simp [Complex.real_smul, mul_comm], L.map_smul, smul_eq_mul, mul_comm,
        lineDerivOp_lineDerivOp_clmPartTestFun]
    have hcongr (i : Fin 3) :
        L (ContDiffMapSupportedIn.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume
          (fun x ↦ (p x : ℂ)) (dirDerivSupportedCLM K (single i (1 : ℝ))
            (dirDerivSupportedCLM K (single i (1 : ℝ)) ψ))) =
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single i (1 : ℝ) : Vec3)}
            (clmPartTestFun L hK ψ)) x * p x := by
      rw [hterm hp]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [lineDerivOp_lineDerivOp_clmPartTestFun])
    simp_rw [hcongr]; rw [← integral_finsetSum _ fun i _ ↦ hlap_int i]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [testFun_laplacian_eq_sum, Finset.sum_mul])
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm (hw i j)]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [lineDerivOp_lineDerivOp_clmPartTestFun])

private lemma ae_slice_pi_integrableOn_ball_unitBall {u : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π)
    {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
      IntegrableOn (fun x ↦ π (x, t)) (ball (0 : Vec3) ρ) volume := by
  obtain ⟨_, _, _, hπ_m, hπ_int, _, _, _, _⟩ := isSuitableWeakSolutionOn_iff.mp hsw
  have hsub := Set.prod_mono (ball_subset_ball hρ1 : ball (0 : Vec3) ρ ⊆ euclidBall 0 1)
    (Subset.rfl : Ioo (-1 : ℝ) 0 ⊆ Ioo (-1) 0)
  have hfin : volume (ball (0 : Vec3) ρ ×ˢ Ioo (-1 : ℝ) 0) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioo_lt_top
  have hπ_ball : IntegrableOn π (ball (0 : Vec3) ρ ×ˢ Ioo (-1 : ℝ) 0) volume :=
    ((integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).add (hπ_int.mono_set hsub)).mono'
      (hπ_m.mono_measure (Measure.restrict_mono hsub le_rfl)) (Eventually.of_forall fun z ↦ by
        rw [Pi.add_apply, Real.norm_eq_abs]
        rcases le_or_gt |π z| 1 with h1 | h1
        · linarith [Real.rpow_nonneg (abs_nonneg (π z)) (3 / 2 : ℝ)]
        · linarith [Real.rpow_one |π z| ▸
            Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num : (1 : ℝ) ≤ 3 / 2)])
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hπ_ball
  exact ((integrable_prod_iff' hπ_ball.aestronglyMeasurable).mp hπ_ball).1

private lemma ae_slice_pressure_poisson_on_compact_unitBall {u : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π)
    {ρ : ℝ} (hρ1 : ρ ≤ 1) (K₀ K : Compacts Vec3) (hK : (K : Set Vec3) ⊆ ball (0 : Vec3) ρ)
    (χ : 𝓓_{K}(Vec3, ℂ)) (hχ : EqOn χ 1 K₀)
    (L : Submodule ℤ Vec3) [DiscreteTopology L] [IsZLattice ℝ L]
    (hKL : ∀ x ∈ K, ∀ ℓ : L, x + ℓ ∈ K → ℓ = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
      ∀ φ : 𝓓(⟨ball (0 : Vec3) ρ, isOpen_ball⟩, ℝ),
        tsupport (φ : Vec3 → ℝ) ⊆ K₀ →
        (∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t)) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
              (u (x, t) i * u (x, t) j) = 0 := by
  have : Countable (ZLattice.dual L) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hslice, _, _, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hu_sl : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0), ∀ i j : Fin 3,
      IntegrableOn (fun x ↦ u (x, t) i * u (x, t) j) (ball (0 : Vec3) ρ) volume := by
    filter_upwards [hslice] with t ht i j
    have hm := ht.1.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (ball_subset_ball hρ1) le_rfl)
    refine (ht.1.norm.integrable_sq.mono_measure
      (Measure.restrict_mono (ball_subset_ball hρ1) le_rfl)).mono'
      (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm).mul
        ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (PiLp.norm_apply_le (u (x, t)) i) (PiLp.norm_apply_le (u (x, t)) j)
          (abs_nonneg _) (norm_nonneg _))
  filter_upwards [ae_slice_pi_integrableOn_ball_unitBall hsw hρ1, hu_sl,
    ae_all_iff.mpr fun m : ZLattice.dual L ↦ ae_slice_pressure_poisson_single_unitBall hsw hρ1
      (clmPartTestFun Complex.reCLM hK (χ.modulate m)),
    ae_all_iff.mpr fun m : ZLattice.dual L ↦ ae_slice_pressure_poisson_single_unitBall hsw hρ1
      (clmPartTestFun Complex.imCLM hK (χ.modulate m))]
    with t hπt hut hret himt φ hφK₀
  have hsuppC : Function.support (fun x ↦ (φ x : ℂ)) ⊆ K := fun x hx ↦ by
    by_contra hxK
    have hχ0 := χ.zero_on_compl hxK
    have hχ1 := hχ (hφK₀ (subset_tsupport (φ : Vec3 → ℝ)
      fun h0 : φ x = 0 ↦ hx (Complex.ofReal_eq_zero.mpr h0)))
    rw [Pi.zero_apply] at hχ0; rw [Pi.one_apply] at hχ1
    exact one_ne_zero (hχ1.symm.trans hχ0)
  let φC : 𝓓_{K}(Vec3, ℂ) :=
    ContDiffMapSupportedIn.of_support_subset (Complex.ofRealCLM.contDiff.comp φ.contDiff) hsuppC
  have hχφ : EqOn χ 1 (Function.support (φC : Vec3 → ℂ)) := fun x hx ↦
    hχ (hφK₀ (subset_tsupport (φ : Vec3 → ℝ)
      fun h0 : φ x = 0 ↦ hx (by change (φ x : ℂ) = 0; exact Complex.ofReal_eq_zero.mpr h0)))
  let P := complexPoissonCLM K (fun x ↦ u (x, t)) (fun x ↦ π (x, t))
  have hT_mod (m : ZLattice.dual L) : P (χ.modulate m) = 0 := Complex.ext
    (by rw [Complex.zero_re, ← Complex.reCLM_apply, clm_complexPoissonCLM_eq Complex.reCLM hK
          (hπt.mono_set hK) (fun i j ↦ (hut i j).mono_set hK), hret m])
    (by rw [Complex.zero_im, ← Complex.imCLM_apply, clm_complexPoissonCLM_eq Complex.imCLM hK
          (hπt.mono_set hK) (fun i j ↦ (hut i j).mono_set hK), himt m])
  have hmap := (ContDiffMapSupportedIn.hasSum_fourier_smul_modulate L φC χ hKL hχφ).map
    P P.continuous
  let coeff (m : ZLattice.dual L) : ℂ := (ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (φC : Vec3 → ℂ) m
  change HasSum (fun m : ZLattice.dual L ↦ P (coeff m • χ.modulate m)) _ at hmap
  rw [show (fun m : ZLattice.dual L ↦ P (coeff m • χ.modulate m)) = 0 from funext fun m ↦ by
    rw [map_smul, hT_mod m, smul_zero, Pi.zero_apply]] at hmap
  have hre_zero := congr_arg Complex.reCLM (hmap.unique hasSum_zero)
  rw [map_zero, clm_complexPoissonCLM_eq Complex.reCLM hK (hπt.mono_set hK)
    (fun i j ↦ (hut i j).mono_set hK), show clmPartTestFun Complex.reCLM hK φC = φ by
      ext x; exact Complex.ofReal_re (φ x)] at hre_zero
  exact hre_zero

/-- Slicewise distributional pressure Poisson equation on $B_\rho(0)$ ($0 < \rho \le 1$) for a
suitable weak solution on $B_1(0) \times (-1, 0)$: for almost every $t \in (-1, 0)$,
$\pi(\cdot, t)$ is locally integrable on $B_\rho(0)$ and satisfies
$\int \Delta\varphi(x)\,\pi(x, t)\,dx + \sum_{i,j} \int \partial_i\partial_j\varphi(x)\,
u_i(x, t) u_j(x, t)\,dx = 0$ simultaneously for all $\varphi \in \mathcal{D}(B_\rho(0))$. -/
theorem ae_slice_pressure_poisson_unitBall {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
      LocallyIntegrableOn (fun x ↦ π (x, t)) (ball (0 : Vec3) ρ) volume ∧
      ∀ φ : 𝓓(⟨ball (0 : Vec3) ρ, isOpen_ball⟩, ℝ),
        (∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t)) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
              (u (x, t) i * u (x, t) j) = 0 := by
  let r (n : ℕ) : ℝ := (1 - 1 / ((n : ℝ) + 2)) * ρ
  let s (n : ℕ) : ℝ := (1 - 1 / ((n : ℝ) + 3)) * ρ
  let K₀ (n : ℕ) : Compacts Vec3 := ⟨closedBall 0 (r n), isCompact_closedBall 0 (r n)⟩
  let K (n : ℕ) : Compacts Vec3 := ⟨closedBall 0 (s n), isCompact_closedBall 0 (s n)⟩
  have hrs (n : ℕ) : r n < s n := by
    dsimp only [r, s]
    have hdiv : 1 / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 2) :=
      div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
    exact mul_lt_mul_of_pos_right (by linarith) hρ
  have hsρ (n : ℕ) : s n < ρ :=
    mul_lt_of_lt_one_left hρ (sub_lt_self _ (by positivity))
  have hstep (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
      ∀ φ : 𝓓(⟨ball (0 : Vec3) ρ, isOpen_ball⟩, ℝ), tsupport (φ : Vec3 → ℝ) ⊆ K₀ n →
        (∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t)) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
              (u (x, t) i * u (x, t) j) = 0 := by
    obtain ⟨χ, hχ⟩ := ContDiffMapSupportedIn.exists_eqOn_one_of_subset_interior
      (K := K₀ n) (K' := K n)
      ((closedBall_subset_ball (hrs n)).trans
        (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall))
    obtain ⟨L, hD, hZ, hKL⟩ :=
      ZLattice.exists_forall_add_mem_eq_zero_of_isBounded (K n).isCompact.isBounded
    exact @ae_slice_pressure_poisson_on_compact_unitBall u π hsw ρ hρ1 (K₀ n) (K n)
      (closedBall_subset_ball (hsρ n)) χ hχ L hD hZ
      (fun x hx ℓ hadd ↦ Subtype.ext (hKL x hx ℓ.1 ℓ.2 hadd))
  filter_upwards [ae_slice_pi_integrableOn_ball_unitBall hsw hρ1, ae_all_iff.mpr hstep]
    with t hπt hall
  refine ⟨hπt.locallyIntegrableOn, fun φ ↦ ?_⟩
  have hcover : tsupport (φ : Vec3 → ℝ) ⊆ ⋃ n : ℕ, ball (0 : Vec3) (r n) := fun x hx ↦ by
    have hxρ : dist x (0 : Vec3) < ρ := mem_ball.mp (φ.tsupport_subset hx)
    have hdiff : 0 < ρ - dist x (0 : Vec3) := sub_pos.mpr hxρ
    obtain ⟨n, hn⟩ := exists_nat_gt (ρ / (ρ - dist x (0 : Vec3)))
    refine mem_iUnion.mpr ⟨n, mem_ball.mpr ?_⟩
    have hinv : 1 / ((n : ℝ) + 2) < (ρ - dist x (0 : Vec3)) / ρ := by
      rw [div_lt_div_iff₀ (by positivity) hρ, one_mul]
      linarith [(div_lt_iff₀ hdiff).mp (by linarith : ρ / (ρ - dist x (0 : Vec3)) < (n : ℝ) + 2)]
    dsimp only [r]; nlinarith [(lt_div_iff₀ hρ).mp hinv]
  obtain ⟨S, hS⟩ := φ.hasCompactSupport.elim_finite_subcover
    (fun n : ℕ ↦ ball (0 : Vec3) (r n)) (fun _ ↦ isOpen_ball) hcover
  refine hall (S.sup id) φ fun x hx ↦ ?_
  obtain ⟨n, hnS, hxn⟩ := mem_iUnion₂.mp (hS hx)
  have hnN : n ≤ S.sup id := Finset.le_sup (f := id) hnS
  have h2 : (n : ℝ) + 2 ≤ ((S.sup id : ℕ) : ℝ) + 2 := by
    exact_mod_cast Nat.add_le_add_right hnN 2
  have hr_le : r n ≤ r (S.sup id) := mul_le_mul_of_nonneg_right
    (by linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 2) h2]) hρ.le
  exact closedBall_subset_closedBall hr_le (ball_subset_closedBall hxn)

/-! ### Unit-ball local energy inequality -/

private def unitSpatialBump : ContDiffBump (0 : Vec3) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private def unitTemporalBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

private lemma exists_unitSpatialBump_bounds :
    ∃ K : ℝ, 0 < K ∧ (∀ x : Vec3, ‖∇ (unitSpatialBump : Vec3 → ℝ) x‖ ≤ K) ∧
      ∀ x : Vec3, |Δ (unitSpatialBump : Vec3 → ℝ) x| ≤ K := by
  have hb : ContDiff ℝ ∞ (unitSpatialBump : Vec3 → ℝ) := unitSpatialBump.contDiff
  obtain ⟨C₁, hC₁⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (unitSpatialBump.hasCompactSupport.fderiv (𝕜 := ℝ))
  obtain ⟨C₂, hC₂⟩ := ((hb.of_le (by simp)).continuous_laplacian).bounded_above_of_compact_support
    (unitSpatialBump.hasCompactSupport.mono'
      ((subset_tsupport _).trans (TauCeti.tsupport_laplacian_subset _)))
  refine ⟨max (max C₁ C₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [gradient, LinearIsometryEquiv.norm_map]
    exact (hC₁ x).trans ((le_max_left C₁ C₂).trans (le_max_left _ 1))
  · simpa only [Real.norm_eq_abs] using (hC₂ x).trans ((le_max_right C₁ C₂).trans (le_max_left _ 1))

private lemma exists_unitTemporalBump_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, |deriv (unitTemporalBump : ℝ → ℝ) s| ≤ K := by
  have hb : ContDiff ℝ ∞ (unitTemporalBump : ℝ → ℝ) := unitTemporalBump.contDiff
  obtain ⟨C, hC⟩ := (hb.continuous_deriv (by simp)).bounded_above_of_compact_support
    unitTemporalBump.hasCompactSupport.deriv
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s ↦ by
    simpa only [Real.norm_eq_abs] using (hC s).trans (le_max_left _ 1)⟩

private def unitBallCutoff (ρ : ℝ) (z : Spacetime3) : ℝ :=
  unitSpatialBump (ρ⁻¹ • z.1) * unitTemporalBump ((ρ ^ 2)⁻¹ * z.2)

private lemma unitBallCutoff_tsupport_subset_ball_prod {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (unitBallCutoff ρ) ⊆
      closedBall (0 : Vec3) (3 / 4 * ρ) ×ˢ closedBall (0 : ℝ) (3 / 4 * ρ ^ 2) := by
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  refine closure_minimal (fun w hw ↦ ?_) (isClosed_closedBall.prod isClosed_closedBall)
  have hx_ne : unitSpatialBump (ρ⁻¹ • w.1) ≠ 0 := fun h0 ↦ hw (by simp [unitBallCutoff, h0])
  have ht_ne : unitTemporalBump ((ρ ^ 2)⁻¹ * w.2) ≠ 0 := fun h0 ↦ hw (by simp [unitBallCutoff, h0])
  have hx_lt : ‖ρ⁻¹ • w.1‖ < (3 / 4 : ℝ) := by
    have hmem := unitSpatialBump.support_eq ▸ Function.mem_support.mpr hx_ne
    simpa only [unitSpatialBump, mem_ball_zero_iff] using hmem
  have ht_lt : |(ρ ^ 2)⁻¹ * w.2| < (3 / 4 : ℝ) := by
    have hmem := unitTemporalBump.support_eq ▸ Function.mem_support.mpr ht_ne
    simpa only [unitTemporalBump, mem_ball_zero_iff, Real.norm_eq_abs] using hmem
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_lt_iff₀ hρ] at hx_lt
  rw [abs_mul, abs_of_pos (inv_pos.mpr hρ2), inv_mul_lt_iff₀ hρ2] at ht_lt
  exact ⟨mem_closedBall_zero_iff.mpr (by linarith),
    mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; linarith)⟩

private lemma unitBallCutoff_admissible {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    IsLocalEnergyCutoffOn (euclidBall 0 1) (-1) (unitBallCutoff ρ) := by
  have hsub := unitBallCutoff_tsupport_subset_ball_prod hρ
  refine isLocalEnergyCutoffOn_iff.mpr ⟨(unitSpatialBump.contDiff.comp
      (contDiff_fst.const_smul ρ⁻¹)).mul
    (unitTemporalBump.contDiff.comp (contDiff_const.mul contDiff_snd)),
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Vec3) (3 / 4 * ρ)).prod
        (isCompact_closedBall (0 : ℝ) (3 / 4 * ρ ^ 2))) ((subset_tsupport _).trans hsub),
    fun z hz ↦ ?_, fun z ↦ mul_nonneg unitSpatialBump.nonneg unitTemporalBump.nonneg⟩
  have hx := mem_closedBall_zero_iff.mp (hsub hz).1
  have ht := (hsub hz).2; rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at ht
  exact ⟨mem_euclidBall_iff.mpr (by rw [dist_zero_right]; linarith),
    mem_Ioi.mpr (by nlinarith [ht.1])⟩

private lemma unitBallCutoff_eq_one_of_mem {ρ : ℝ} (hρ : 0 < ρ) {z : Spacetime3}
    (hx : z.1 ∈ ball (0 : Vec3) (ρ / 2)) (ht : z.2 ∈ Ioo (-((ρ / 2) ^ 2)) 0) :
    unitBallCutoff ρ z = 1 := by
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hx1 : unitSpatialBump (ρ⁻¹ • z.1) = 1 :=
    unitSpatialBump.one_of_mem_closedBall <| mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_le_iff₀ hρ]
      change ‖z.1‖ ≤ ρ * (1 / 2); linarith [mem_ball_zero_iff.mp hx]
  have ht1 : unitTemporalBump ((ρ ^ 2)⁻¹ * z.2) = 1 :=
    unitTemporalBump.one_of_mem_closedBall <| mem_closedBall_zero_iff.mpr <| by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hρ2), inv_mul_le_iff₀ hρ2, abs_le]
      change -(ρ ^ 2 * (1 / 4)) ≤ z.2 ∧ z.2 ≤ ρ ^ 2 * (1 / 4)
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  simp [unitBallCutoff, hx1, ht1]

private lemma unitBallCutoff_laplacian_eq (ρ : ℝ) (z : Spacetime3) :
    Δ (fun x ↦ unitBallCutoff ρ (x, z.2)) z.1 =
      unitTemporalBump ((ρ ^ 2)⁻¹ * z.2) *
        ((ρ⁻¹) ^ 2 * Δ (unitSpatialBump : Vec3 → ℝ) (ρ⁻¹ • z.1)) := by
  have hfn : (fun x ↦ unitBallCutoff ρ (x, z.2)) =
      unitTemporalBump ((ρ ^ 2)⁻¹ * z.2) • fun x ↦ unitSpatialBump (ρ⁻¹ • x) :=
    funext fun x ↦ by simp [unitBallCutoff, mul_comm, smul_eq_mul]
  have hcd : ContDiffAt ℝ 2 (fun x : Vec3 ↦ (unitSpatialBump : Vec3 → ℝ) (ρ⁻¹ • x)) z.1 :=
    ((unitSpatialBump.contDiff (n := 2)).comp (contDiff_id.const_smul ρ⁻¹)).contDiffAt
  rw [hfn, laplacian_smul _ hcd, TauCeti.laplacian_comp_smul_right]; simp [smul_eq_mul]

private lemma unitBallCutoff_gradient_eq (ρ : ℝ) (z : Spacetime3) :
    ∇ (fun x ↦ unitBallCutoff ρ (x, z.2)) z.1 =
      (unitTemporalBump ((ρ ^ 2)⁻¹ * z.2) * ρ⁻¹) •
        ∇ (unitSpatialBump : Vec3 → ℝ) (ρ⁻¹ • z.1) := by
  apply ext_inner_right ℝ; intro v
  rw [gradient, gradient, inner_smul_left, RCLike.conj_to_real, toDual_symm_apply,
    toDual_symm_apply]
  have h1 := (unitSpatialBump.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    (ρ⁻¹ • z.1)).hasFDerivAt.comp z.1 (ρ⁻¹ • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt
  have hd : HasFDerivAt (fun x ↦ unitBallCutoff ρ (x, z.2))
      (unitTemporalBump ((ρ ^ 2)⁻¹ * z.2) •
        ((fderiv ℝ (unitSpatialBump : Vec3 → ℝ) (ρ⁻¹ • z.1)).comp
          (ρ⁻¹ • ContinuousLinearMap.id ℝ Vec3))) z.1 := by
    simpa [unitBallCutoff, mul_comm, smul_eq_mul] using
      h1.const_mul (unitTemporalBump ((ρ ^ 2)⁻¹ * z.2))
  rw [hd.fderiv]; simp [mul_assoc, mul_left_comm, mul_comm]

private lemma unitBallCutoff_timeDeriv_eq (ρ : ℝ) (z : Spacetime3) :
    deriv (fun s ↦ unitBallCutoff ρ (z.1, s)) z.2 =
      unitSpatialBump (ρ⁻¹ • z.1) *
        ((ρ ^ 2)⁻¹ * deriv unitTemporalBump ((ρ ^ 2)⁻¹ * z.2)) := by
  have hd_t : DifferentiableAt ℝ (unitTemporalBump : ℝ → ℝ) ((ρ ^ 2)⁻¹ * z.2) :=
    unitTemporalBump.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _
  have hd_lin : DifferentiableAt ℝ (fun s : ℝ ↦ (ρ ^ 2)⁻¹ * s) z.2 :=
    differentiableAt_id.const_mul _
  have hd_comp : DifferentiableAt ℝ (fun s : ℝ ↦ (unitTemporalBump : ℝ → ℝ) ((ρ ^ 2)⁻¹ * s)) z.2 :=
    hd_t.comp z.2 hd_lin
  change deriv (fun s ↦ unitSpatialBump (ρ⁻¹ • z.1) * unitTemporalBump ((ρ ^ 2)⁻¹ * s)) z.2 = _
  rw [deriv_const_mul _ hd_comp,
    show (fun s : ℝ ↦ (unitTemporalBump : ℝ → ℝ) ((ρ ^ 2)⁻¹ * s)) =
      (unitTemporalBump : ℝ → ℝ) ∘ fun s ↦ (ρ ^ 2)⁻¹ * s from rfl,
    deriv_comp z.2 hd_t hd_lin, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one,
    mul_comm (deriv (unitTemporalBump : ℝ → ℝ) _)]

private lemma unitBallCutoff_deriv_bounds {ρ : ℝ} (hρ : 0 < ρ) (z : Spacetime3) :
    let Kx := exists_unitSpatialBump_bounds.choose
    let Kt := exists_unitTemporalBump_bound.choose
    |deriv (fun s ↦ unitBallCutoff ρ (z.1, s)) z.2| ≤ Kt * (ρ ^ 2)⁻¹ ∧
    |Δ (fun x ↦ unitBallCutoff ρ (x, z.2)) z.1| ≤ Kx * (ρ ^ 2)⁻¹ ∧
    ‖∇ (fun x ↦ unitBallCutoff ρ (x, z.2)) z.1‖ ≤ Kx * ρ⁻¹ := by
  intro Kx Kt
  have hKx := exists_unitSpatialBump_bounds.choose_spec
  have hKt := exists_unitTemporalBump_bound.choose_spec
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  refine ⟨?_, ?_, ?_⟩
  · rw [unitBallCutoff_timeDeriv_eq, abs_mul, abs_mul, abs_of_nonneg unitSpatialBump.nonneg,
      abs_of_pos (inv_pos.mpr hρ2)]
    exact (mul_le_mul unitSpatialBump.le_one
      (mul_le_mul_of_nonneg_left (hKt.2 _) (inv_nonneg.mpr hρ2.le))
      (by positivity) zero_le_one).trans_eq (by ring)
  · rw [unitBallCutoff_laplacian_eq, abs_mul, abs_mul, abs_of_nonneg unitTemporalBump.nonneg,
      abs_of_nonneg (sq_nonneg ρ⁻¹), inv_pow]
    exact (mul_le_mul unitTemporalBump.le_one
      (mul_le_mul_of_nonneg_left (hKx.2.2 _) (inv_nonneg.mpr hρ2.le))
      (by positivity) zero_le_one).trans_eq (by ring)
  · rw [unitBallCutoff_gradient_eq, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg unitTemporalBump.nonneg, abs_of_pos (inv_pos.mpr hρ)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right unitTemporalBump.le_one (inv_nonneg.mpr hρ.le))
      (hKx.2.1 _) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Universal constant in `scaledEnergyA_add_scaledDirichletE_half_le_unitBall`. -/
def unitBallLocalEnergyConst : ℝ :=
  let Kx := exists_unitSpatialBump_bounds.choose
  let Kt := exists_unitTemporalBump_bound.choose
  3 * max ((Kt + Kx) * volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ)) (2 * Kx)

/-- Positivity of `unitBallLocalEnergyConst`. -/
theorem unitBallLocalEnergyConst_pos : 0 < unitBallLocalEnergyConst := by
  have hKx := exists_unitSpatialBump_bounds.choose_spec.1
  dsimp only [unitBallLocalEnergyConst]; positivity

private lemma holder_norm_sq_unitParabolicCyl_ball {u : Spacetime3 → Vec3} {ρ : ℝ} (hρ : 0 < ρ)
    (hu_m : AEStronglyMeasurable u (volume.restrict (unitParabolicCyl ρ)))
    (hu_l3 : IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (unitParabolicCyl ρ) volume) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (unitParabolicCyl ρ) volume ∧
      (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 2) ≤
        volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ) * ρ ^ 3 *
          scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) := by
  let Q := unitParabolicCyl ρ; let μQ := volume.restrict Q
  have : IsFiniteMeasure μQ := ⟨by
    dsimp only [μQ, Q]; rw [Measure.restrict_apply_univ, unitParabolicCyl_def]
    exact volume_parabolicCyl_lt_top _ _⟩
  have hm3 : MemLp u 3 μQ := (integrable_norm_rpow_iff hu_m (by norm_num) (by norm_num)).mp
    (by simp_rw [show (3 : ℝ≥0∞).toReal = (3 : ℕ) by norm_num, Real.rpow_natCast]; exact hu_l3)
  have hu2_int : Integrable (fun z ↦ ‖u z‖ ^ 2) μQ := by
    simpa [Real.rpow_ofNat] using
      (hm3.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_norm_rpow
        (by norm_num) (by norm_num)
  refine ⟨hu2_int, ?_⟩
  have hf_mem : MemLp (fun z ↦ ‖u z‖ ^ 2) (ENNReal.ofReal (3 / 2)) μQ :=
    (integrable_norm_rpow_iff ((continuous_pow 2).comp_aestronglyMeasurable hu_m.norm)
      (by norm_num) ENNReal.ofReal_ne_top).1 (by
      simp_rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2),
        Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast ‖u _‖ 2,
        ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast]; exact hu_l3)
  have h1_mem : MemLp (fun _ : Spacetime3 ↦ (1 : ℝ)) (ENNReal.ofReal 3) μQ := memLp_const 1
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate (3 / 2 : ℝ) 3)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ ↦ zero_le_one)
    hf_mem h1_mem
  have hpow : (fun z ↦ (‖u z‖ ^ 2) ^ (3 / 2 : ℝ)) = fun z ↦ ‖u z‖ ^ 3 := funext fun z ↦ by
    rw [← Real.rpow_natCast ‖u z‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [show (fun z ↦ ‖u z‖ ^ 2 * 1) = fun z ↦ ‖u z‖ ^ 2 from funext fun _ ↦ mul_one _,
    hpow, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num,
    show ∫ z in Q, ‖u z‖ ^ 3 = ρ ^ 2 * scaledL3VelC u (0, 0) ρ by
      rw [scaledL3VelC_apply, ← unitParabolicCyl_def, mul_inv_cancel_left₀ (sq_pos_of_pos hρ).ne'],
    show ∫ _ in Q, (1 : ℝ) ^ (3 : ℝ) = ρ ^ 5 * volume.real (ball (0 : Vec3) 1) by
      simp [smul_eq_mul, Q, volume_real_unitParabolicCyl hρ.le]] at hhold
  refine hhold.trans_eq ?_
  have hρ2 : (ρ ^ 2) ^ (2 / 3 : ℝ) = ρ ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]; norm_num
  have hρ5 : (ρ ^ 5) ^ (1 / 3 : ℝ) = ρ ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ρ 5, ← Real.rpow_mul hρ.le]; norm_num
  have hρ_exp : ρ ^ (4 / 3 : ℝ) * ρ ^ (5 / 3 : ℝ) = ρ ^ 3 := by
    rw [← Real.rpow_add hρ, show (4 / 3 : ℝ) + 5 / 3 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [Real.mul_rpow (sq_nonneg ρ) (scaledL3VelC_nonneg u (0, 0) ρ),
    Real.mul_rpow (pow_nonneg hρ.le 5) measureReal_nonneg, hρ2, hρ5, ← hρ_exp]; ring

private lemma holder_norm_mul_abs_unitParabolicCyl_ball
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hu_m : AEStronglyMeasurable u (volume.restrict (unitParabolicCyl ρ)))
    (hπ_m : AEStronglyMeasurable π (volume.restrict (unitParabolicCyl ρ)))
    (hu_l3 : IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (unitParabolicCyl ρ) volume)
    (hπ_l32 : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (unitParabolicCyl ρ) volume) :
    IntegrableOn (fun z ↦ ‖u z‖ * |π z|) (unitParabolicCyl ρ) volume ∧
      (∫ z in unitParabolicCyl ρ, ‖u z‖ * |π z|) ≤
        ρ ^ 2 * scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
          scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ) := by
  let Q := unitParabolicCyl ρ; let μQ := volume.restrict Q
  have hpq : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hu_mem : MemLp (fun z ↦ ‖u z‖) (ENNReal.ofReal 3) μQ :=
    (integrable_norm_rpow_iff hu_m.norm (by norm_num) ENNReal.ofReal_ne_top).1 (by
      simp_rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
        show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_of_nonneg (norm_nonneg _)]
      exact hu_l3)
  have hπ_mem : MemLp (fun z ↦ |π z|) (ENNReal.ofReal (3 / 2)) μQ :=
    (integrable_norm_rpow_iff (continuous_abs.comp_aestronglyMeasurable hπ_m)
      (by norm_num) ENNReal.ofReal_ne_top).1 (by
      simp_rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.norm_eq_abs, abs_abs]
      exact hπ_l32)
  have hconj := hpq.ennrealOfReal
  refine ⟨hu_mem.integrable_mul hπ_mem, ?_⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hu_mem hπ_mem
  rw [show ∫ z in Q, ‖u z‖ ^ (3 : ℝ) = ρ ^ 2 * scaledL3VelC u (0, 0) ρ by
      simp_rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      rw [scaledL3VelC_apply, ← unitParabolicCyl_def, mul_inv_cancel_left₀ (sq_pos_of_pos hρ).ne'],
    show ∫ z in Q, |π z| ^ (3 / 2 : ℝ) = ρ ^ 2 * scaledPressureD π (0, 0) ρ by
      rw [scaledPressureD_apply, ← unitParabolicCyl_def,
        mul_inv_cancel_left₀ (sq_pos_of_pos hρ).ne'],
    show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hhold
  refine hhold.trans_eq ?_
  have hρ13 : (ρ ^ 2) ^ (1 / 3 : ℝ) = ρ ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]; norm_num
  have hρ23 : (ρ ^ 2) ^ (2 / 3 : ℝ) = ρ ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]; norm_num
  have hρ_exp : ρ ^ (2 / 3 : ℝ) * ρ ^ (4 / 3 : ℝ) = ρ ^ 2 := by
    rw [← Real.rpow_add hρ, show (2 / 3 : ℝ) + 4 / 3 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [Real.mul_rpow (sq_nonneg ρ) (scaledL3VelC_nonneg u (0, 0) ρ),
    Real.mul_rpow (sq_nonneg ρ) (scaledPressureD_nonneg π (0, 0) ρ), hρ13, hρ23, ← hρ_exp]; ring

private lemma localEnergyRHS_bound_on_unitBall_slab {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : t ≤ 0)
    (hu_m : AEStronglyMeasurable u (volume.restrict (euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) 0)))
    (hπ_m : AEStronglyMeasurable π (volume.restrict (euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) 0)))
    (hu_l3 : IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (unitParabolicCyl ρ) volume)
    (hπ_l32 : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (unitParabolicCyl ρ) volume)
    (hρ1 : ρ ≤ 1) :
    let Kx := exists_unitSpatialBump_bounds.choose
    let Kt := exists_unitTemporalBump_bound.choose
    let φ := unitBallCutoff ρ
    (∫ z in euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) t,
      (‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z))) ≤
      (Kt + Kx) * (ρ ^ 2)⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 2) +
        Kx * ρ⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3) +
        2 * Kx * ρ⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ * |π z|) := by
  intro Kx Kt φ
  have hKx := exists_unitSpatialBump_bounds.choose_spec
  have hKt := exists_unitTemporalBump_bound.choose_spec
  have hsubQ := unitParabolicCyl_subset_unitBall_slab hρ.le hρ1
  have hu2_int := (holder_norm_sq_unitParabolicCyl_ball hρ
    (hu_m.mono_measure (Measure.restrict_mono hsubQ le_rfl)) hu_l3).1
  have huπ_int := (holder_norm_mul_abs_unitParabolicCyl_ball hρ
    (hu_m.mono_measure (Measure.restrict_mono hsubQ le_rfl))
    (hπ_m.mono_measure (Measure.restrict_mono hsubQ le_rfl)) hu_l3 hπ_l32).1
  let maj (z : Spacetime3) : ℝ :=
    (Kt + Kx) * (ρ ^ 2)⁻¹ * ‖u z‖ ^ 2 + Kx * ρ⁻¹ * ‖u z‖ ^ 3 + 2 * Kx * ρ⁻¹ * (‖u z‖ * |π z|)
  have hmaj_intQ : IntegrableOn maj (unitParabolicCyl ρ) volume :=
    ((hu2_int.const_mul _).add (hu_l3.const_mul _)).add (huπ_int.const_mul _)
  let rhs (z : Spacetime3) : ℝ :=
    ‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
      ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z)
  have hrhs_zero : ∀ z ∈ euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) t,
      z ∉ unitParabolicCyl ρ → rhs z = 0 := fun z hz hnot ↦ by
    have hnot_ts : z ∉ tsupport φ := fun hm ↦ hnot <| by
      have hsub := unitBallCutoff_tsupport_subset_ball_prod hρ hm
      have hx := mem_closedBall_zero_iff.mp hsub.1
      have htb := mem_closedBall_zero_iff.mp hsub.2; rw [Real.norm_eq_abs, abs_le] at htb
      exact mem_unitParabolicCyl_iff.mpr
        ⟨by linarith, by nlinarith [sq_pos_of_pos hρ, htb.1], hz.2.2.trans_le ht⟩
    have hev : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
    have hev_x : (fun x ↦ φ (x, z.2)) =ᶠ[𝓝 z.1] 0 :=
      hev.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
    have hev_s : (fun s ↦ φ (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
      hev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
    have hdt0 : deriv (fun s ↦ φ (z.1, s)) z.2 = 0 := by rw [hev_s.deriv_eq]; simp
    have hx_not := notMem_tsupport_iff_eventuallyEq.mpr hev_x
    dsimp only [rhs]
    rw [hdt0,
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx_not (TauCeti.tsupport_laplacian_subset _ hm),
      TauCeti.gradient_of_notMem_tsupport hx_not]; simp
  have hrhs_le (z : Spacetime3) : |rhs z| ≤ maj z := by
    obtain ⟨hdt, hlap, hgr⟩ := unitBallCutoff_deriv_bounds hρ z
    have hKx_pos := hKx.1
    have hinner : |⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫| ≤ Kx * ρ⁻¹ * ‖u z‖ :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hgr (norm_nonneg _)).trans_eq (mul_comm _ _))
    have h1 : |‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1)| ≤
        (Kt + Kx) * (ρ ^ 2)⁻¹ * ‖u z‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hdt hlap))
        (sq_nonneg _)).trans_eq (by ring)
    have h2 : |⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z)| ≤
        Kx * ρ⁻¹ * ‖u z‖ ^ 3 + 2 * Kx * ρ⁻¹ * (‖u z‖ * |π z|) := by
      rw [abs_mul]
      exact (mul_le_mul hinner ((abs_add_le _ _).trans (by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg zero_le_two]))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by dsimp only [maj]; linarith)
  have hsub_t : euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) t ⊆ euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) 0 :=
    Set.prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl ht)
  have hu_mt := hu_m.mono_measure (Measure.restrict_mono hsub_t le_rfl)
  have hπ_mt := hπ_m.mono_measure (Measure.restrict_mono hsub_t le_rfl)
  have hdt_c : Continuous fun z : Spacetime3 ↦ deriv (fun s ↦ φ (z.1, s)) z.2 := by
    simp_rw [φ, unitBallCutoff_timeDeriv_eq]
    exact (unitSpatialBump.continuous.comp (continuous_fst.const_smul ρ⁻¹)).mul
      (continuous_const.mul ((unitTemporalBump.contDiff (n := 1)).continuous_deriv le_rfl |>.comp
        (continuous_const.mul continuous_snd)))
  have hgr_c : Continuous fun z : Spacetime3 ↦ ∇ (fun x ↦ φ (x, z.2)) z.1 := by
    simp_rw [φ, unitBallCutoff_gradient_eq]
    exact ((unitTemporalBump.continuous.comp (continuous_const.mul continuous_snd)).mul
      continuous_const).smul (((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
        ((unitSpatialBump.contDiff (n := 1)).continuous_fderiv (by simp))).comp
        (continuous_fst.const_smul ρ⁻¹))
  have hlap_c : Continuous fun z : Spacetime3 ↦ Δ (fun x ↦ φ (x, z.2)) z.1 := by
    simp_rw [φ, unitBallCutoff_laplacian_eq]
    exact (unitTemporalBump.continuous.comp (continuous_const.mul continuous_snd)).mul
      (continuous_const.mul ((unitSpatialBump.contDiff (n := 2)).continuous_laplacian.comp
        (continuous_fst.const_smul ρ⁻¹)))
  have hrhs_m : AEStronglyMeasurable rhs
      (volume.restrict (euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) t)) :=
    (((continuous_pow 2).comp_aestronglyMeasurable hu_mt.norm).mul
      (hdt_c.aestronglyMeasurable.add hlap_c.aestronglyMeasurable)).add
      ((hu_mt.inner hgr_c.aestronglyMeasurable).mul
        (((continuous_pow 2).comp_aestronglyMeasurable hu_mt.norm).add (hπ_mt.const_mul 2)))
  have hmaj_ind : Integrable ((unitParabolicCyl ρ).indicator maj)
      (volume.restrict (euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) t)) :=
    (hmaj_intQ.integrable_indicator (measurableSet_parabolicCyl _ _)).integrableOn
  have hrhs_int : IntegrableOn rhs (euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) t) volume :=
    hmaj_ind.mono' hrhs_m ((ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioo)).mono
      fun z hz ↦ by
        by_cases hQ : z ∈ unitParabolicCyl ρ
        · rw [indicator_of_mem hQ, Real.norm_eq_abs]; exact hrhs_le z
        · rw [indicator_of_notMem hQ, hrhs_zero z hz hQ, norm_zero])
  have hmaj_nn (z : Spacetime3) : 0 ≤ maj z := by
    dsimp only [maj]; have h1 := hKt.1; have h2 := hKx.1; positivity
  calc ∫ z in euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) t, rhs z
      ≤ ∫ z in euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) t, (unitParabolicCyl ρ).indicator maj z :=
        integral_mono_ae hrhs_int hmaj_ind
          ((ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioo)).mono fun z hz ↦ by
            by_cases hQ : z ∈ unitParabolicCyl ρ
            · rw [indicator_of_mem hQ]; exact (le_abs_self _).trans (hrhs_le z)
            · rw [indicator_of_notMem hQ, hrhs_zero z hz hQ])
    _ ≤ ∫ z, (unitParabolicCyl ρ).indicator maj z :=
        setIntegral_le_integral (hmaj_intQ.integrable_indicator (measurableSet_parabolicCyl _ _))
          (Eventually.of_forall fun z ↦ indicator_nonneg (fun w _ ↦ hmaj_nn w) z)
    _ = ∫ z in unitParabolicCyl ρ, maj z := integral_indicator (measurableSet_parabolicCyl _ _)
    _ = _ := by
        dsimp only [maj]
        have h1 : IntegrableOn (fun z ↦ (Kt + Kx) * (ρ ^ 2)⁻¹ * ‖u z‖ ^ 2)
            (unitParabolicCyl ρ) volume := hu2_int.const_mul _
        have h2 : IntegrableOn (fun z ↦ Kx * ρ⁻¹ * ‖u z‖ ^ 3)
            (unitParabolicCyl ρ) volume := hu_l3.const_mul _
        have h3 : IntegrableOn (fun z ↦ 2 * Kx * ρ⁻¹ * (‖u z‖ * |π z|))
            (unitParabolicCyl ρ) volume := huπ_int.const_mul _
        have h12 : IntegrableOn
            (fun z ↦ (Kt + Kx) * (ρ ^ 2)⁻¹ * ‖u z‖ ^ 2 + Kx * ρ⁻¹ * ‖u z‖ ^ 3)
            (unitParabolicCyl ρ) volume := h1.add h2
        rw [integral_add h12 h3, integral_add h1 h2,
          integral_const_mul, integral_const_mul, integral_const_mul]

/-- Caffarelli–Kohn–Nirenberg local energy estimate for a suitable weak solution on the unit ball
$B_1(0) \times (-1, 0)$: for every $0 < \rho \le 1$,
$A(u; (0, 0), \rho/2) + E(u; (0, 0), \rho/2) \le c_1 (C(u; (0, 0), \rho)^{2/3} +
C(u; (0, 0), \rho) + C(u; (0, 0), \rho)^{1/3} D(\pi; (0, 0), \rho)^{2/3})$. -/
theorem scaledEnergyA_add_scaledDirichletE_half_le_unitBall
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    scaledEnergyA u (0, 0) (ρ / 2) + scaledDirichletE u (0, 0) (ρ / 2) ≤
      unitBallLocalEnergyConst *
        (scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) + scaledL3VelC u (0, 0) ρ +
          scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
            scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ)) := by
  obtain ⟨_, _, hu_m, hπ_m, hπ_int, _, _, _, _, H, _, hslice, _, hH_int, _, hlocE⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hρ2_pos : 0 < ρ / 2 := half_pos hρ
  have hρ2_le1 : ρ / 2 ≤ 1 := by linarith
  have hsubQ := unitParabolicCyl_subset_unitBall_slab hρ.le hρ1
  have hu_l3 := integrableOn_unitParabolicCyl_norm_pow_three_of_unitBall hsw hρ hρ1
  have hπ_l32 : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (unitParabolicCyl ρ) volume :=
    hπ_int.mono_set hsubQ
  let Kx := exists_unitSpatialBump_bounds.choose
  let Kt := exists_unitTemporalBump_bound.choose
  let φ := unitBallCutoff ρ
  let R : ℝ := (Kt + Kx) * (ρ ^ 2)⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 2) +
    Kx * ρ⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3) +
    2 * Kx * ρ⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ * |π z|)
  have hKx := exists_unitSpatialBump_bounds.choose_spec
  have hKt := exists_unitTemporalBump_bound.choose_spec
  have hae_loc := ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by nlinarith) le_rfl) :
      Ioo (-((ρ / 2) ^ 2)) 0 ⊆ Ioc (-1) 0)
    (hlocE φ (unitBallCutoff_admissible hρ hρ1))
  have hae_sl := ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl : Ioo (-((ρ / 2) ^ 2)) 0 ⊆ Ioo (-1) 0) hslice
  have hae_good : ∀ᵐ t ∂volume.restrict (Ioo (-((ρ / 2) ^ 2)) 0),
      (∫ x in euclidBall 0 (ρ / 2), ‖u (x, t)‖ ^ 2) ≤ R ∧
      2 * (∫ z in ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) t,
        velGradNormSq (H z)) ≤ R := by
    refine ((hae_loc.and hae_sl).and (ae_restrict_mem measurableSet_Ioo)).mono
      fun t ⟨⟨hineq, hlp, _, _⟩, ht⟩ ↦ ?_
    have hRHS : (∫ z in euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) t,
        (‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
          ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z))) ≤ R :=
      localEnergyRHS_bound_on_unitBall_slab hρ ht.2.le hu_m hπ_m hu_l3 hπ_l32 hρ1
    have hleR := hineq.trans hRHS
    have hφ_nn : ∀ z, 0 ≤ φ z := (unitBallCutoff_admissible hρ hρ1).2.2.2
    have hφ_le1 (z : Spacetime3) : φ z ≤ 1 :=
      (mul_le_mul_of_nonneg_right unitSpatialBump.le_one unitTemporalBump.nonneg).trans
        (by rw [one_mul]; exact unitTemporalBump.le_one)
    have ht1 : 0 ≤ ∫ x in euclidBall 0 1, ‖u (x, t)‖ ^ 2 * φ (x, t) :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ mul_nonneg (sq_nonneg _) (hφ_nn _)
    have ht2 : 0 ≤ ∫ z in euclidBall 0 1 ×ˢ Ioo (-1) t, velGradNormSq (H z) * φ z :=
      setIntegral_nonneg (measurableSet_ball.prod measurableSet_Ioo) fun _ _ ↦
        mul_nonneg (velGradNormSq_nonneg _) (hφ_nn _)
    have hu_int_φ : IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 2 * φ (x, t)) (euclidBall 0 1) volume :=
      hlp.norm.integrable_sq.mono'
        (((continuous_pow 2).comp_aestronglyMeasurable hlp.aestronglyMeasurable.norm).mul
          ((unitBallCutoff_admissible hρ hρ1).1.continuous.comp
            (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hφ_nn _))]
          exact mul_le_of_le_one_right (sq_nonneg _) (hφ_le1 _))
    have hA_t : (∫ x in euclidBall 0 (ρ / 2), ‖u (x, t)‖ ^ 2) ≤
        ∫ x in euclidBall 0 1, ‖u (x, t)‖ ^ 2 * φ (x, t) :=
      (setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        have hφ1 : φ (x, t) = 1 := unitBallCutoff_eq_one_of_mem hρ hx ht
        rw [hφ1, mul_one]).trans_le
        (setIntegral_mono_set hu_int_φ (Eventually.of_forall fun _ ↦
          mul_nonneg (sq_nonneg _) (hφ_nn _)) (ball_subset_ball hρ2_le1).eventuallySubset)
    have hH_t := hH_int.mono_set (Set.prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl ht.2.le))
    have hH_int_t : IntegrableOn (fun z ↦ velGradNormSq (H z) * φ z)
        (euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) t) volume :=
      hH_t.mono' (hH_t.aestronglyMeasurable.mul
          (unitBallCutoff_admissible hρ hρ1).1.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (velGradNormSq_nonneg _) (hφ_nn _))]
          exact mul_le_of_le_one_right (velGradNormSq_nonneg _) (hφ_le1 z))
    have hsub_t : ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) t ⊆
        euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) t :=
      Set.prod_mono (ball_subset_ball hρ2_le1) (Ioo_subset_Ioo (by nlinarith) le_rfl)
    have hE_t :
        (∫ z in ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) t, velGradNormSq (H z)) ≤
          ∫ z in euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1) t, velGradNormSq (H z) * φ z :=
      (setIntegral_congr_fun (measurableSet_ball.prod measurableSet_Ioo) fun z hz ↦ by
        have hφ1 : φ z = 1 := unitBallCutoff_eq_one_of_mem hρ hz.1 ⟨hz.2.1, hz.2.2.trans ht.2⟩
        rw [hφ1, mul_one]).trans_le
        (setIntegral_mono_set hH_int_t (Eventually.of_forall fun _ ↦
          mul_nonneg (velGradNormSq_nonneg _) (hφ_nn _)) hsub_t.eventuallySubset)
    exact ⟨by linarith [hleR, hA_t, ht2], by linarith [hleR, hE_t, ht1]⟩
  have hR_nn : 0 ≤ R := by
    have h1 : 0 ≤ ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_parabolicCyl _ _) fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3 :=
      setIntegral_nonneg (measurableSet_parabolicCyl _ _) fun _ _ ↦ pow_nonneg (norm_nonneg _) 3
    have h3 : 0 ≤ ∫ z in unitParabolicCyl ρ, ‖u z‖ * |π z| :=
      setIntegral_nonneg (measurableSet_parabolicCyl _ _) fun _ _ ↦
        mul_nonneg (norm_nonneg _) (abs_nonneg _)
    have hKx_nn := hKx.1.le; have hKt_nn := hKt.1.le
    dsimp only [R]; rw [unitParabolicCyl_def]; positivity
  have hA_le : scaledEnergyA u (0, 0) (ρ / 2) ≤ 2 * ρ⁻¹ * R := by
    rw [scaledEnergyA_le_iff hρ2_pos (hasSliceL2BoundOn_origin_of_unitBall hsw hρ2_pos hρ2_le1)]
    refine ⟨by positivity, ?_⟩; rw [zero_sub]
    exact hae_good.mono fun t ht ↦ (mul_le_mul_of_nonneg_left ht.1
      (inv_nonneg.mpr hρ2_pos.le)).trans_eq (by field_simp [hρ.ne'])
  have hE_le : scaledDirichletE u (0, 0) (ρ / 2) ≤ ρ⁻¹ * R := by
    have hex_seq (n : ℕ) : ∃ t ∈ Ioo (-((ρ / 2) ^ 2) / ((n : ℝ) + 2)) 0,
        2 * (∫ z in ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) t,
          velGradNormSq (H z)) ≤ R := by
      have hsub_n : Ioo (-((ρ / 2) ^ 2) / ((n : ℝ) + 2)) 0 ⊆ Ioo (-((ρ / 2) ^ 2)) 0 :=
        Ioo_subset_Ioo (by
          rw [neg_div, neg_le_neg_iff]
          exact div_le_self (sq_pos_of_pos hρ2_pos).le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          le_rfl
      have hvol_pos : 0 < volume (Ioo (-((ρ / 2) ^ 2) / ((n : ℝ) + 2)) 0) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by
          rw [neg_div, sub_neg_eq_add, zero_add]
          exact div_pos (sq_pos_of_pos hρ2_pos) (by positivity))
      have : Filter.NeBot (ae (volume.restrict (Ioo (-((ρ / 2) ^ 2) / ((n : ℝ) + 2)) 0))) :=
        ae_neBot.mpr fun h0 ↦ hvol_pos.ne'
          (by simpa using congr_arg (fun μ : Measure ℝ ↦ μ Set.univ) h0)
      obtain ⟨t, ht_good, ht_mem⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub_n hae_good).and
        (ae_restrict_mem measurableSet_Ioo)).exists
      exact ⟨t, ht_mem, ht_good.2⟩
    choose t_seq ht_mem ht_le using hex_seq
    have ht_tendsto : Tendsto t_seq atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        tendsto_const_nhds (fun n ↦ (ht_mem n).1.le) (fun n ↦ (ht_mem n).2.le)
    have hH_int_half := hH_int.mono_set (unitParabolicCyl_subset_unitBall_slab hρ2_pos.le hρ2_le1)
    have hlim : Tendsto
        (fun n ↦ ∫ z in ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) (t_seq n),
          velGradNormSq (H z)) atTop
        (𝓝 (∫ z in unitParabolicCyl (ρ / 2), velGradNormSq (H z))) := by
      have hrewrite (n : ℕ) :
          (∫ z in ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) (t_seq n),
            velGradNormSq (H z)) = ∫ z in unitParabolicCyl (ρ / 2),
          (ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) (t_seq n)).indicator
            (fun z ↦ velGradNormSq (H z)) z := by
        rw [setIntegral_indicator (measurableSet_ball.prod measurableSet_Ioo),
          inter_eq_right.mpr (by
            rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub]
            exact Set.prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl (ht_mem n).2.le))]
      simp_rw [hrewrite]
      refine tendsto_integral_of_dominated_convergence (fun z ↦ velGradNormSq (H z))
        (fun n ↦ hH_int_half.aestronglyMeasurable.indicator
          (measurableSet_ball.prod measurableSet_Ioo))
        hH_int_half (fun n ↦ Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) (t_seq n)
          · rw [indicator_of_mem hz, Real.norm_of_nonneg (velGradNormSq_nonneg _)]
          · rw [indicator_of_notMem hz, norm_zero]; exact velGradNormSq_nonneg _)
        ((ae_restrict_mem (measurableSet_parabolicCyl _ _)).mono fun z hz ↦ ?_)
      rw [← unitParabolicCyl_def, mem_unitParabolicCyl_iff] at hz
      refine tendsto_const_nhds.congr'
        ((ht_tendsto.eventually (Ioi_mem_nhds hz.2.2)).mono fun n hn ↦ ?_)
      have hmem : z ∈ ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) (t_seq n) :=
        ⟨mem_ball_zero_iff.mpr hz.1, hz.2.1, hn⟩
      exact (indicator_of_mem hmem (fun z ↦ velGradNormSq (H z))).symm
    have h2E_le := le_of_tendsto (hlim.const_mul 2) (Eventually.of_forall ht_le)
    have hE_eq : scaledDirichletE u (0, 0) (ρ / 2) =
        (ρ / 2)⁻¹ * ∫ z in unitParabolicCyl (ρ / 2), velGradNormSq (H z) := by
      rw [unitParabolicCyl_def]
      exact scaledDirichletE_eq_of_hasWeakVelGradOn hH_int_half (by
        rw [zero_sub]; exact hae_sl.mono fun _ ht ↦ ht.2.2.mono (ball_subset_ball hρ2_le1))
    rw [hE_eq]
    calc (ρ / 2)⁻¹ * ∫ z in unitParabolicCyl (ρ / 2), velGradNormSq (H z)
        = ρ⁻¹ * (2 * ∫ z in unitParabolicCyl (ρ / 2), velGradNormSq (H z)) := by
          field_simp [hρ.ne']
      _ ≤ ρ⁻¹ * R := mul_le_mul_of_nonneg_left h2E_le (inv_nonneg.mpr hρ.le)
  have hu_mQ := hu_m.mono_measure (Measure.restrict_mono hsubQ le_rfl)
  have hπ_mQ := hπ_m.mono_measure (Measure.restrict_mono hsubQ le_rfl)
  have h1 := (holder_norm_sq_unitParabolicCyl_ball hρ hu_mQ hu_l3).2
  have h2 : ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3 = ρ ^ 2 * scaledL3VelC u (0, 0) ρ := by
    rw [scaledL3VelC_apply, ← unitParabolicCyl_def, mul_inv_cancel_left₀ (sq_pos_of_pos hρ).ne']
  have h3 := (holder_norm_mul_abs_unitParabolicCyl_ball hρ hu_mQ hπ_mQ hu_l3 hπ_l32).2
  let M := max ((Kt + Kx) * volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ)) (2 * Kx)
  have hM1 : (Kt + Kx) * volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ) ≤ M := le_max_left _ _
  have hM2 : Kx ≤ M := (by linarith [hKx.1] : Kx ≤ 2 * Kx).trans (le_max_right _ _)
  have hM3 : 2 * Kx ≤ M := le_max_right _ _
  have hρR : ρ⁻¹ * R ≤ M * (scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) + scaledL3VelC u (0, 0) ρ +
      scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) * scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ)) := by
    have hKx_nn := hKx.1.le; have hKt_nn := hKt.1.le
    have ht1 : ρ⁻¹ * ((Kt + Kx) * (ρ ^ 2)⁻¹ * ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 2) ≤
        M * scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
        (inv_nonneg.mpr hρ.le)).trans
        ((by field_simp [hρ.ne'] : _ = (Kt + Kx) * volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ) *
          scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ)).trans_le
          (mul_le_mul_of_nonneg_right hM1 (Real.rpow_nonneg (scaledL3VelC_nonneg _ _ _) _)))
    have ht2 : ρ⁻¹ * (Kx * ρ⁻¹ * ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3) ≤
        M * scaledL3VelC u (0, 0) ρ := by
      rw [h2, show ρ⁻¹ * (Kx * ρ⁻¹ * (ρ ^ 2 * scaledL3VelC u (0, 0) ρ)) =
        Kx * scaledL3VelC u (0, 0) ρ by field_simp [hρ.ne']]
      exact mul_le_mul_of_nonneg_right hM2 (scaledL3VelC_nonneg _ _ _)
    have ht3 : ρ⁻¹ * (2 * Kx * ρ⁻¹ * ∫ z in unitParabolicCyl ρ, ‖u z‖ * |π z|) ≤
        M * (scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
          scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ)) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
        (inv_nonneg.mpr hρ.le)).trans
        ((by field_simp [hρ.ne'] : _ = 2 * Kx * (scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
          scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ))).trans_le
          (mul_le_mul_of_nonneg_right hM3
            (mul_nonneg (Real.rpow_nonneg (scaledL3VelC_nonneg _ _ _) _)
              (Real.rpow_nonneg (scaledPressureD_nonneg _ _ _) _))))
    dsimp only [R]; linarith
  calc scaledEnergyA u (0, 0) (ρ / 2) + scaledDirichletE u (0, 0) (ρ / 2)
      ≤ 3 * (ρ⁻¹ * R) := by linarith
    _ ≤ _ := by
        rw [show unitBallLocalEnergyConst = 3 * M from rfl, mul_assoc]
        exact mul_le_mul_of_nonneg_left hρR (by norm_num)

/-! ### Uniform interior cylinder energy bounds -/

/-- Uniform interior-cylinder energy bound for suitable weak solutions on $B_1(0) \times (-1, 0)$:
given $M \ge 0$, there exists $K \ge 0$ depending only on $M$ such that for any suitable weak
solution $(u, \pi)$ on $B_1(0) \times (-1, 0)$ with $C(u; (0, 0), 1) + D(\pi; (0, 0), 1) \le M$
and any $w \in \overline{B}_{3/4}(0) \times [-(3/4)^2, 0]$, $u$ has a slice $L^2$ bound on
$Q(w, 1/16)$ and $A(u; w, 1/16) + C(u; w, 1/16) + D(\pi; w, 1/16) + E(u; w, 1/16) \le K$. -/
theorem unitBall_interior_subcyl_energy_bound {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ},
        IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π →
        scaledL3VelC u (0, 0) 1 + scaledPressureD π (0, 0) 1 ≤ M →
        ∀ w ∈ closedBall (0 : Vec3) (3 / 4) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
          HasSliceL2BoundOn u w (1 / 16) ∧
            scaledEnergyA u w (1 / 16) + scaledL3VelC u w (1 / 16) +
              scaledPressureD π w (1 / 16) + scaledDirichletE u w (1 / 16) ≤ K := by
  let c₁ := unitBallLocalEnergyConst
  let K : ℝ := c₁ * ((64 * M) ^ (2 / 3 : ℝ) + 64 * M +
    (64 * M) ^ (1 / 3 : ℝ) * (64 * M) ^ (2 / 3 : ℝ)) + 256 * M
  have hc₁ : 0 ≤ c₁ := unitBallLocalEnergyConst_pos.le
  refine ⟨K, by positivity, fun {u π} hsw hCD w hw ↦ ?_⟩
  have hw1 : ‖w.1‖ ≤ 3 / 4 := mem_closedBall_zero_iff.mp hw.1
  have hw2_lo : -(3 / 4 : ℝ) ^ 2 ≤ w.2 := hw.2.1
  have hw2_hi : w.2 ≤ 0 := hw.2.2
  have hlam : (0 : ℝ) < 1 / 8 := by norm_num
  let u_tr (z : Spacetime3) : Vec3 := u (translateSpacetime w z)
  let π_tr (z : Spacetime3) : ℝ := π (translateSpacetime w z)
  let u' := rescaleVel (1 / 8) u_tr
  let π' := rescalePress (1 / 8) π_tr
  have hsubΩ : euclidBall (0 : Vec3) 1 ⊆
      (fun x : Vec3 ↦ (1 / 8 : ℝ) • x) ⁻¹' ((fun x ↦ x + w.1) ⁻¹' euclidBall 0 1) := fun x hx ↦ by
    rw [mem_preimage, mem_preimage, mem_euclidBall_iff, dist_zero_right]
    rw [mem_euclidBall_iff, dist_zero_right] at hx
    exact (norm_add_le _ _).trans_lt
      (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)
  have hsw' : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u' π' :=
    ((hsw.translate w).rescale hlam).mono isOpen_ball hsubΩ (by norm_num) (by nlinarith)
      (by nlinarith)
  have hAE_le := scaledEnergyA_add_scaledDirichletE_half_le_unitBall hsw' zero_lt_one le_rfl
  have h0_sc : parabolicPointScale (1 / 8) (0, 0) = (0, 0) := by
    ext <;> simp [parabolicPointScale_def]
  have h0_tr : translateSpacetime w (0, 0) = w := by ext <;> simp [translateSpacetime_def]
  have hL2 : HasSliceL2BoundOn u w (1 / 16) := by
    have h1 := (hasSliceL2BoundOn_rescaleVel_iff hlam u_tr (0, 0) (1 / 2)).mp
      (hasSliceL2BoundOn_origin_of_unitBall hsw' (by norm_num) (by norm_num))
    rw [h0_sc, show (1 / 8 : ℝ) * (1 / 2) = 1 / 16 by norm_num] at h1
    rwa [← h0_tr, ← hasSliceL2BoundOn_translate_iff u w (0, 0) (1 / 16)]
  have hA_eq : scaledEnergyA u' (0, 0) (1 / 2) = scaledEnergyA u w (1 / 16) := by
    rw [scaledEnergyA_rescaleVel hlam, h0_sc, show (1 / 8 : ℝ) * (1 / 2) = 1 / 16 by norm_num,
      scaledEnergyA_translate, h0_tr]
  have hE_eq : scaledDirichletE u' (0, 0) (1 / 2) = scaledDirichletE u w (1 / 16) := by
    rw [scaledDirichletE_rescaleVel hlam, h0_sc, show (1 / 8 : ℝ) * (1 / 2) = 1 / 16 by norm_num,
      scaledDirichletE_translate, h0_tr]
  have hC1_eq : scaledL3VelC u' (0, 0) 1 = scaledL3VelC u w (1 / 8) := by
    rw [scaledL3VelC_rescaleVel hlam, h0_sc, mul_one, scaledL3VelC_translate, h0_tr]
  have hD1_eq : scaledPressureD π' (0, 0) 1 = scaledPressureD π w (1 / 8) := by
    rw [scaledPressureD_rescalePress hlam, h0_sc, mul_one, scaledPressureD_translate, h0_tr]
  have hu_l3_1 : IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (parabolicCyl (0, 0) 1) volume :=
    unitParabolicCyl_def 1 ▸
      integrableOn_unitParabolicCyl_norm_pow_three_of_unitBall hsw zero_lt_one le_rfl
  obtain ⟨_, _, _, _, hπ_int, _, _, _, _⟩ := isSuitableWeakSolutionOn_iff.mp hsw
  have hπ_1 : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (parabolicCyl (0, 0) 1) volume :=
    unitParabolicCyl_def 1 ▸
      hπ_int.mono_set (unitParabolicCyl_subset_unitBall_slab zero_le_one le_rfl)
  have hsub8 : parabolicCyl w (1 / 8) ⊆ parabolicCyl (0, 0) 1 :=
    parabolicCyl_subset_parabolicCyl (by rw [dist_zero_right]; linarith) (by nlinarith) hw2_hi
  have hsub16 :=
    (parabolicCyl_mono w (by norm_num) (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8)).trans hsub8
  have hC_bound {r : ℝ} (hsub : parabolicCyl w r ⊆ parabolicCyl (0, 0) 1) :
      scaledL3VelC u w r ≤ r⁻¹ ^ 2 * scaledL3VelC u (0, 0) 1 := by
    rw [scaledL3VelC_apply, scaledL3VelC_apply]
    exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set hu_l3_1
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3) hsub.eventuallySubset)
      (by positivity)).trans_eq (by rw [one_pow, inv_one, one_mul, inv_pow])
  have hD_bound {r : ℝ} (hsub : parabolicCyl w r ⊆ parabolicCyl (0, 0) 1) :
      scaledPressureD π w r ≤ r⁻¹ ^ 2 * scaledPressureD π (0, 0) 1 := by
    rw [scaledPressureD_apply, scaledPressureD_apply]
    exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set hπ_1
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsub.eventuallySubset)
      (by positivity)).trans_eq (by rw [one_pow, inv_one, one_mul, inv_pow])
  have hC8 : scaledL3VelC u' (0, 0) 1 ≤ 64 * M := by
    rw [hC1_eq]; linarith [hC_bound hsub8, scaledPressureD_nonneg π (0, 0) 1,
      show ((1 / 8 : ℝ)⁻¹) ^ 2 = 64 by norm_num]
  have hD8 : scaledPressureD π' (0, 0) 1 ≤ 64 * M := by
    rw [hD1_eq]; linarith [hD_bound hsub8, scaledL3VelC_nonneg u (0, 0) 1,
      show ((1 / 8 : ℝ)⁻¹) ^ 2 = 64 by norm_num]
  have hC16 : scaledL3VelC u w (1 / 16) ≤ 256 * scaledL3VelC u (0, 0) 1 := by
    linarith [hC_bound hsub16, show ((1 / 16 : ℝ)⁻¹) ^ 2 = 256 by norm_num]
  have hD16 : scaledPressureD π w (1 / 16) ≤ 256 * scaledPressureD π (0, 0) 1 := by
    linarith [hD_bound hsub16, show ((1 / 16 : ℝ)⁻¹) ^ 2 = 256 by norm_num]
  have hC'_nn := scaledL3VelC_nonneg u' (0, 0) 1
  have hD'_nn := scaledPressureD_nonneg π' (0, 0) 1
  have hmul_rpow : scaledL3VelC u' (0, 0) 1 ^ (1 / 3 : ℝ) *
      scaledPressureD π' (0, 0) 1 ^ (2 / 3 : ℝ) ≤
      (64 * M) ^ (1 / 3 : ℝ) * (64 * M) ^ (2 / 3 : ℝ) :=
    mul_le_mul (Real.rpow_le_rpow hC'_nn hC8 (by norm_num))
      (Real.rpow_le_rpow hD'_nn hD8 (by norm_num))
      (Real.rpow_nonneg hD'_nn _) (Real.rpow_nonneg (by positivity) _)
  have hAE_bound : scaledEnergyA u w (1 / 16) + scaledDirichletE u w (1 / 16) ≤
      c₁ * ((64 * M) ^ (2 / 3 : ℝ) + 64 * M +
        (64 * M) ^ (1 / 3 : ℝ) * (64 * M) ^ (2 / 3 : ℝ)) := by
    rw [← hA_eq, ← hE_eq]
    exact hAE_le.trans (mul_le_mul_of_nonneg_left (by
      linarith [Real.rpow_le_rpow hC'_nn hC8 (by norm_num : (0 : ℝ) ≤ 2 / 3)]) hc₁)
  exact ⟨hL2, by dsimp only [K]; linarith⟩

end IncompressibleNavierStokes
end
