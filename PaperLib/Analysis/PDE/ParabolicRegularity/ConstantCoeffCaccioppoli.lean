module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Sobolev.CubeMorrey
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Parabolic Caccioppoli Energy Estimates and Bootstrap for Constant-Coefficient Drift Systems

This module establishes parabolic Caccioppoli energy estimates and higher-order interior pointwise
regularity (`C^2_x` and `C^1_t`) via iterated Caccioppoli bootstrapping and three-dimensional
Sobolev embedding for smooth `L^2` solutions of linear constant-coefficient parabolic
drift-diffusion systems
$$\partial_t U - \Delta_x U - \sum_{\ell=1}^{3} A_\ell (\partial_{e_\ell} U) = 0$$
on spacetime cylinders $B_R(0) \times (a, b) \subset \mathbb{R}^3 \times \mathbb{R}$.

## Main declarations

* `PDE.Parabolic.exists_constCoeffDrift_caccioppoli`: parabolic Caccioppoli energy estimate on
  concentric cylinders with constants independent of the solution and drift matrices.
* `PDE.Parabolic.exists_classical_constCoeffDrift_c2_bound`: iterated Caccioppoli bootstrap
  combined with 3D $H^2 \hookrightarrow L^\infty$ Sobolev embedding yielding interior $C^2_x$ and
  $C^1_t$ pointwise bounds from the outer $L^2$ norm.
-/

public section

noncomputable section

namespace PDE.Parabolic

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Distributions ENNReal NNReal

/-! ### Section 1: Spacetime Derivative Calculus and Norm Helpers -/

section CalculusHelpers

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private instance instIsAddHaarMeasureProd : (volume : Measure (Vec3 × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure Vec3) (volume : Measure ℝ)

private abbrev e3 (i : Fin 3) : Vec3 := EuclideanSpace.single i (1 : ℝ)

private lemma e3_eq_basisFun (i : Fin 3) : e3 i = EuclideanSpace.basisFun (Fin 3) ℝ i := by
  simp [e3, EuclideanSpace.basisFun_apply]

private lemma continuous_mul_of_tsupport_subset {E : Type*} [TopologicalSpace E]
    {U : Set E} (hU : IsOpen U) {f g : E → ℝ} (hf : Continuous f) (hg : ContinuousOn g U)
    (hts : tsupport f ⊆ U) : Continuous fun x ↦ f x * g x := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ U
  · exact (hf.continuousOn.mul hg).continuousAt (hU.mem_nhds hx)
  · refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.EventuallyEq.symm ?_)
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds (fun h ↦ hx (hts h))] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private lemma integrable_mul_of_tsupport_subset {E : Type*} [TopologicalSpace E]
    [MeasureSpace E] [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {U : Set E} (hU : IsOpen U) {f g : E → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hg : ContinuousOn g U)
    (hts : tsupport f ⊆ U) : Integrable (fun x ↦ f x * g x) :=
  (continuous_mul_of_tsupport_subset hU hf hg hts).integrable_of_hasCompactSupport hfc.mul_right

private lemma integrableOn_integral_prod_right {s : Set Vec3} {t : Set ℝ} {f : Vec3 × ℝ → ℝ}
    (hf : IntegrableOn f (s ×ˢ t) volume) : IntegrableOn (fun y ↦ ∫ x in s, f (x, y)) t volume := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
  exact hf.integral_prod_right

private lemma setIntegral_prod_symm_vol {s : Set Vec3} {t : Set ℝ} {f : Vec3 × ℝ → ℝ}
    (hf : IntegrableOn f (s ×ˢ t) volume) : ∫ z in s ×ˢ t, f z = ∫ y in t, ∫ x in s, f (x, y) := by
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap]
  refine setIntegral_prod (fun z : ℝ × Vec3 ↦ f z.swap) ?_
  rw [IntegrableOn, ← Measure.prod_restrict]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf; exact hf.swap

private lemma fderiv_slice_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Vec3 × ℝ → F} {x : Vec3} {t : ℝ} (hU : DifferentiableAt ℝ U (x, t)) (v : Vec3) :
    fderiv ℝ (fun y ↦ U (y, t)) x v = fderiv ℝ U (x, t) (v, 0) := by
  have hslice : HasFDerivAt (fun y : Vec3 ↦ (y, t)) (inl ℝ Vec3 ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact congrArg (· v) (hU.hasFDerivAt.comp x hslice).fderiv

private lemma deriv_slice_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Vec3 × ℝ → F} {x : Vec3} {t : ℝ} (hU : DifferentiableAt ℝ U (x, t)) :
    deriv (fun s ↦ U (x, s)) t = fderiv ℝ U (x, t) (0, 1) := by
  have hslice : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact (hU.hasFDerivAt.comp_hasDerivAt t hslice).deriv

private lemma continuousOn_deriv_slice_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (Vec3 × ℝ)} (hΩ : IsOpen Ω) {U : Vec3 × ℝ → F} (hU : ContDiffOn ℝ ∞ U Ω) :
    ContinuousOn (fun p : Vec3 × ℝ ↦ deriv (fun τ ↦ U (p.1, τ)) p.2) Ω :=
  ((hU.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const).congr fun p hp ↦
    deriv_slice_snd ((hU.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp))

private lemma continuousOn_fderiv_slice_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (Vec3 × ℝ)} (hΩ : IsOpen Ω) {U : Vec3 × ℝ → F} (hU : ContDiffOn ℝ ∞ U Ω) (v : Vec3) :
    ContinuousOn (fun p : Vec3 × ℝ ↦ fderiv ℝ (fun y ↦ U (y, p.2)) p.1 v) Ω :=
  ((hU.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const).congr fun p hp ↦
    fderiv_slice_fst ((hU.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)) v

private lemma fderiv_apply_comm_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → F} (hf : ContDiffOn ℝ 2 f Ω) {z : E} (hz : z ∈ Ω) (v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) z w = fderiv ℝ (fun y ↦ fderiv ℝ f y w) z v := by
  have hca : ContDiffAt ℝ 2 f z := hf.contDiffAt (hΩ.mem_nhds hz)
  have hdf := (hca.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.fderiv_clm_apply_const_apply hdf, TauCeti.fderiv_clm_apply_const_apply hdf]
  exact (hca.isSymmSndFDerivAt (by simp)).eq w v

private lemma laplacian_slice_eq_sum_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (Vec3 × ℝ)} (hΩ : IsOpen Ω) {U : Vec3 × ℝ → F} (hU : ContDiffOn ℝ 2 U Ω)
    {z : Vec3 × ℝ} (hz : z ∈ Ω) :
    Δ (fun y ↦ U (y, z.2)) z.1 =
      ∑ i : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ U w (e3 i, 0)) z (e3 i, 0) := by
  have hsc : ContDiffAt ℝ 2 (fun y : Vec3 ↦ U (y, z.2)) z.1 :=
    (hU.contDiffAt (hΩ.mem_nhds hz)).comp z.1 (contDiffAt_id.prodMk contDiffAt_const)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
    ((hsc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e3_eq_basisFun]
  have heq : (fun y ↦ fderiv ℝ (fun y' ↦ U (y', z.2)) y (e3 i)) =ᶠ[𝓝 z.1]
      fun y ↦ fderiv ℝ U (y, z.2) (e3 i, 0) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
      (hΩ.mem_nhds hz)] with y hy
    exact fderiv_slice_fst ((hU.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)) (e3 i)
  rw [heq.fderiv_eq]
  exact fderiv_slice_fst ((((hU.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)) (e3 i)

private lemma contDiffOn_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {U : E → F} (hU : ContDiffOn ℝ ∞ U Ω) (w : E) :
    ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ U z w) Ω :=
  (hU.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

private lemma isClassicalSol_fderiv_apply {m : ℕ} {Ω : Set (Vec3 × ℝ)} (hΩ : IsOpen Ω)
    {A : Fin 3 → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))}
    {U : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)} (hU : ContDiffOn ℝ ∞ U Ω)
    (hPDE : ∀ z ∈ Ω, deriv (fun s ↦ U (z.1, s)) z.2 - Δ (fun y ↦ U (y, z.2)) z.1 -
      ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (e3 ℓ)) = 0) (w : Vec3 × ℝ) :
    ∀ z ∈ Ω, deriv (fun s ↦ fderiv ℝ U (z.1, s) w) z.2 - Δ (fun y ↦ fderiv ℝ U (y, z.2) w) z.1 -
      ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ fderiv ℝ U (y, z.2) w) z.1 (e3 ℓ)) = 0 := by
  intro z hz
  have hUw := contDiffOn_fderiv_apply hΩ hU w
  have hU2 : ContDiffOn ℝ 2 U Ω := hU.of_le (by simp)
  set F : Vec3 × ℝ → EuclideanSpace ℝ (Fin m) := fun p ↦ fderiv ℝ U p (0, 1) -
    (∑ i : Fin 3, fderiv ℝ (fun q ↦ fderiv ℝ U q (e3 i, 0)) p (e3 i, 0)) -
    ∑ ℓ : Fin 3, A ℓ (fderiv ℝ U p (e3 ℓ, 0))
  have hFd0 : fderiv ℝ F z w = 0 := by
    have heq : F =ᶠ[𝓝 z] fun _ ↦ (0 : EuclideanSpace ℝ (Fin m)) := by
      filter_upwards [hΩ.mem_nhds hz] with p hp
      have hd := (hU.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
      have h1 := hPDE p hp
      rw [deriv_slice_snd hd, laplacian_slice_eq_sum_fderiv hΩ hU2 hp] at h1
      simpa only [F, fderiv_slice_fst hd] using h1
    simp [heq.fderiv_eq]
  have hd1 : ∀ v, DifferentiableAt ℝ (fun p ↦ fderiv ℝ U p v) z := fun v ↦
    ((contDiffOn_fderiv_apply hΩ hU v).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hd_lap : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ U q (e3 i, 0)) p (e3 i, 0)) z :=
    fun i ↦ ((contDiffOn_fderiv_apply hΩ (contDiffOn_fderiv_apply hΩ hU (e3 i, 0))
      (e3 i, 0)).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hFdiff : fderiv ℝ F z w =
      fderiv ℝ (fun p ↦ fderiv ℝ U p (0, 1)) z w -
        (∑ i : Fin 3,
          fderiv ℝ (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ U q (e3 i, 0)) p (e3 i, 0)) z w) -
        ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun p ↦ fderiv ℝ U p (e3 ℓ, 0)) z w) := by
    have hsub : HasFDerivAt F
        ((fderiv ℝ (fun p ↦ fderiv ℝ U p (0, 1)) z -
          ∑ i : Fin 3, fderiv ℝ (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ U q (e3 i, 0)) p (e3 i, 0)) z) -
          ∑ ℓ : Fin 3, fderiv ℝ (fun p ↦ A ℓ (fderiv ℝ U p (e3 ℓ, 0))) z) z :=
      ((hd1 (0, 1)).hasFDerivAt.sub (HasFDerivAt.fun_sum fun i _ ↦ (hd_lap i).hasFDerivAt)).sub
        (HasFDerivAt.fun_sum fun ℓ _ ↦ ((A ℓ).differentiableAt.comp z (hd1 _)).hasFDerivAt)
    rw [hsub.fderiv]; simp only [sub_apply, sum_apply]; congr 1
    exact Finset.sum_congr rfl fun ℓ _ ↦
      congrArg (· w) ((A ℓ).hasFDerivAt.comp z (hd1 _).hasFDerivAt).fderiv
  rw [deriv_slice_snd (hd1 w), laplacian_slice_eq_sum_fderiv hΩ (hUw.of_le (by simp)) hz]
  simp_rw [fderiv_slice_fst (hd1 w)]
  rw [← hFd0, hFdiff]; congr 1
  · congr 1
    · exact fderiv_apply_comm_of_contDiffOn hΩ hU2 hz w (0, 1)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ U q w) p (e3 i, 0)) =ᶠ[𝓝 z]
          fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ U q (e3 i, 0)) p w := by
        filter_upwards [hΩ.mem_nhds hz] with p hp using
          fderiv_apply_comm_of_contDiffOn hΩ hU2 hp w (e3 i, 0)
      rw [heq.fderiv_eq]
      exact fderiv_apply_comm_of_contDiffOn hΩ
        ((contDiffOn_fderiv_apply hΩ hU (e3 i, 0)).of_le (by simp)) hz w (e3 i, 0)
  · exact Finset.sum_congr rfl fun ℓ _ ↦
      congrArg (A ℓ) (fderiv_apply_comm_of_contDiffOn hΩ hU2 hz w (e3 ℓ, 0))

private lemma opNorm_le_sum_e3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Vec3) F) :
    ‖L‖ ≤ ∑ α : Fin k → Fin 3, ‖L (fun j ↦ e3 (α j))‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = fun j ↦ ∑ a : Fin 3, (v j a) • e3 a := funext fun j ↦ by
    simpa only [e3_eq_basisFun, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v j)).symm
  have hmap : L v = ∑ α : Fin k → Fin 3, (∏ j : Fin k, v j (α j)) • L (fun j ↦ e3 (α j)) := by
    conv_lhs => rw [hv]
    change L.toMultilinearMap (fun j ↦ ∑ a : Fin 3, (v j a) • e3 a) = _
    rw [L.toMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ L.map_smul_univ (fun j ↦ v j (α j)) (fun j ↦ e3 (α j))
  rw [hmap]
  calc ‖∑ α : Fin k → Fin 3, (∏ j : Fin k, v j (α j)) • L (fun j ↦ e3 (α j))‖
      ≤ ∑ α : Fin k → Fin 3, (∏ j : Fin k, ‖v j‖) * ‖L (fun j ↦ e3 (α j))‖ :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun α _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          gcongr with j _; simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v j) (α j)
    _ = (∑ α : Fin k → Fin 3, ‖L (fun j ↦ e3 (α j))‖) * ∏ j : Fin k, ‖v j‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private def spatialDirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ k : ℕ, (Fin k → Fin 3) → (Vec3 × ℝ → F) → Vec3 × ℝ → F
  | 0, _, U => U
  | k + 1, α, U => fun z ↦ fderiv ℝ (spatialDirDeriv k (Fin.tail α) U) z (e3 (α 0), 0)

private lemma contDiffOn_spatialDirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (Vec3 × ℝ)} (hΩ : IsOpen Ω) :
    ∀ (k : ℕ) (α : Fin k → Fin 3) {U : Vec3 × ℝ → F},
      ContDiffOn ℝ ∞ U Ω → ContDiffOn ℝ ∞ (spatialDirDeriv k α U) Ω
  | 0, _, _, hU => hU
  | k + 1, α, _, hU =>
      contDiffOn_fderiv_apply hΩ (contDiffOn_spatialDirDeriv hΩ k (Fin.tail α) hU) (e3 (α 0), 0)

private lemma isClassicalSol_spatialDirDeriv {m : ℕ} {Ω : Set (Vec3 × ℝ)} (hΩ : IsOpen Ω)
    {A : Fin 3 → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))} :
    ∀ (k : ℕ) (α : Fin k → Fin 3) {U : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)},
      ContDiffOn ℝ ∞ U Ω →
      (∀ z ∈ Ω, deriv (fun s ↦ U (z.1, s)) z.2 - Δ (fun y ↦ U (y, z.2)) z.1 -
        ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (e3 ℓ)) = 0) →
      ∀ z ∈ Ω, deriv (fun s ↦ spatialDirDeriv k α U (z.1, s)) z.2 -
        Δ (fun y ↦ spatialDirDeriv k α U (y, z.2)) z.1 -
        ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ spatialDirDeriv k α U (y, z.2)) z.1 (e3 ℓ)) = 0
  | 0, _, _, _, hPDE => hPDE
  | k + 1, α, _, hU, hPDE =>
      isClassicalSol_fderiv_apply hΩ (contDiffOn_spatialDirDeriv hΩ k (Fin.tail α) hU)
        (isClassicalSol_spatialDirDeriv hΩ k (Fin.tail α) hU hPDE) (e3 (α 0), 0)

private lemma iteratedFDeriv_slice_apply_e3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (Vec3 × ℝ)} (hΩ : IsOpen Ω) :
    ∀ (k : ℕ) (α : Fin k → Fin 3) {U : Vec3 × ℝ → F}, ContDiffOn ℝ ∞ U Ω →
      ∀ {x : Vec3} {t : ℝ}, (x, t) ∈ Ω →
        iteratedFDeriv ℝ k (fun y ↦ U (y, t)) x (fun j ↦ e3 (α j)) = spatialDirDeriv k α U (x, t)
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, α, U, hU, x, t, hxt => by
      have hslice : ContDiffAt ℝ ∞ (fun y : Vec3 ↦ U (y, t)) x :=
        (hU.contDiffAt (hΩ.mem_nhds hxt)).comp x (contDiffAt_id.prodMk contDiffAt_const)
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun y : Vec3 ↦ U (y, t))) x :=
        hslice.differentiableAt_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
      rw [hd.iteratedFDeriv_succ_apply_left']
      have heq : (fun y ↦ iteratedFDeriv ℝ k (fun y' ↦ U (y', t)) y (Fin.tail fun j ↦ e3 (α j))) =ᶠ[
          𝓝 x] fun y ↦ spatialDirDeriv k (Fin.tail α) U (y, t) := by
        filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
          (hΩ.mem_nhds hxt)] with y hy
        exact iteratedFDeriv_slice_apply_e3 hΩ k (Fin.tail α) hU hy
      rw [heq.fderiv_eq]
      exact fderiv_slice_fst (((contDiffOn_spatialDirDeriv hΩ k (Fin.tail α) hU).contDiffAt
        (hΩ.mem_nhds hxt)).differentiableAt (by simp)) (e3 (α 0))

end CalculusHelpers

/-! ### Section 2: Classical Parabolic Caccioppoli Energy Estimate -/

section Caccioppoli

private lemma hasDerivAt_caccioppoli_energy {m : ℕ} {R a b C₂ : ℝ} {χx : Vec3 → ℝ} {χt : ℝ → ℝ}
    (hχx_cd : ContDiff ℝ ∞ χx) (hχx_rng : range χx ⊆ Icc 0 1)
    (hχx_cpt : HasCompactSupport χx) (hχx_ts : tsupport χx ⊆ ball 0 R)
    (hχt_cd : ContDiff ℝ ∞ χt) (hχt_rng : range χt ⊆ Icc 0 1) (hC₂ : ∀ t, ‖deriv χt t‖ ≤ C₂)
    {U : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)} (hU : ContDiffOn ℝ ∞ U (ball 0 R ×ˢ Ioo a b))
    {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (fun t ↦ ∫ x : Vec3, χx x * χt t * ‖U (x, t)‖ ^ 2)
      (∫ x : Vec3, (χx x * deriv χt s * ‖U (x, s)‖ ^ 2 +
        χx x * χt s * (2 * ⟪U (x, s), deriv (fun τ ↦ U (x, τ)) s⟫_ℝ))) s := by
  set Ω : Set (Vec3 × ℝ) := ball 0 R ×ˢ Ioo a b
  have hΩ : IsOpen Ω := isOpen_ball.prod isOpen_Ioo
  have hχx_mem : ∀ x, χx x ∈ Icc (0 : ℝ) 1 := fun x ↦ hχx_rng (mem_range_self x)
  have hχt_mem : ∀ t, χt t ∈ Icc (0 : ℝ) 1 := fun t ↦ hχt_rng (mem_range_self t)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 isOpen_Ioo s hs
  have hK_cpt : IsCompact (tsupport χx ×ˢ closedBall s (δ / 2)) :=
    hχx_cpt.isCompact.prod (isCompact_closedBall s (δ / 2))
  have hK_sub : tsupport χx ×ˢ closedBall s (δ / 2) ⊆ Ω := fun p hp ↦
    ⟨hχx_ts hp.1, hδ_sub (closedBall_subset_ball (half_lt_self hδ_pos) hp.2)⟩
  obtain ⟨B₁, hB₁⟩ := hK_cpt.exists_bound_of_continuousOn (hU.continuousOn.mono hK_sub)
  obtain ⟨B₂, hB₂⟩ := hK_cpt.exists_bound_of_continuousOn
    ((continuousOn_deriv_slice_snd hΩ hU).mono hK_sub)
  set B : ℝ := max C₂ 0 * max B₁ 0 ^ 2 + 2 * max B₁ 0 * max B₂ 0
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ x ↦ χx x * χt τ * ‖U (x, τ)‖ ^ 2)
    (F' := fun τ x ↦ χx x * deriv χt τ * ‖U (x, τ)‖ ^ 2 +
      χx x * χt τ * (2 * ⟪U (x, τ), deriv (fun τ' ↦ U (x, τ')) τ⟫_ℝ))
    (bound := (tsupport χx).indicator fun _ ↦ B)
    (ball_mem_nhds s (half_pos hδ_pos)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [ball_mem_nhds s (half_pos hδ_pos)] with τ hτ
    have hτIoo : τ ∈ Ioo a b := hδ_sub (ball_subset_ball (half_le_self hδ_pos.le) hτ)
    have hg : ContinuousOn (fun x : Vec3 ↦ χt τ * ‖U (x, τ)‖ ^ 2) (ball 0 R) :=
      continuousOn_const.mul ((hU.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hτIoo⟩).norm.pow 2)
    exact ((show (fun x : Vec3 ↦ χx x * (χt τ * ‖U (x, τ)‖ ^ 2)) =
        fun x ↦ χx x * χt τ * ‖U (x, τ)‖ ^ 2 by funext x; ring) ▸
      continuous_mul_of_tsupport_subset isOpen_ball hχx_cd.continuous hg
        hχx_ts).aestronglyMeasurable
  · have hg : ContinuousOn (fun x : Vec3 ↦ χt s * ‖U (x, s)‖ ^ 2) (ball 0 R) :=
      continuousOn_const.mul ((hU.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hs⟩).norm.pow 2)
    exact (integrable_mul_of_tsupport_subset isOpen_ball hχx_cd.continuous hχx_cpt hg hχx_ts).congr
      (ae_of_all _ fun x ↦ (mul_assoc _ _ _).symm)
  · have hU_s : ContinuousOn (fun x : Vec3 ↦ U (x, s)) (ball 0 R) :=
      hU.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
    have hUt_s : ContinuousOn (fun x : Vec3 ↦ deriv (fun τ' ↦ U (x, τ')) s) (ball 0 R) :=
      (continuousOn_deriv_slice_snd hΩ hU).comp
        (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
    have hg : ContinuousOn (fun x : Vec3 ↦ deriv χt s * ‖U (x, s)‖ ^ 2 +
        χt s * (2 * ⟪U (x, s), deriv (fun τ' ↦ U (x, τ')) s⟫_ℝ)) (ball 0 R) :=
      (continuousOn_const.mul (hU_s.norm.pow 2)).add
        (continuousOn_const.mul (continuousOn_const.mul (hU_s.inner hUt_s)))
    exact ((show (fun x : Vec3 ↦ χx x * (deriv χt s * ‖U (x, s)‖ ^ 2 +
        χt s * (2 * ⟪U (x, s), deriv (fun τ' ↦ U (x, τ')) s⟫_ℝ))) =
        fun x ↦ χx x * deriv χt s * ‖U (x, s)‖ ^ 2 +
          χx x * χt s * (2 * ⟪U (x, s), deriv (fun τ' ↦ U (x, τ')) s⟫_ℝ) by funext x; ring) ▸
      continuous_mul_of_tsupport_subset isOpen_ball hχx_cd.continuous hg
        hχx_ts).aestronglyMeasurable
  · refine ae_of_all _ fun x τ hτ ↦ ?_
    by_cases hx : x ∈ tsupport χx
    · rw [indicator_of_mem hx, Real.norm_eq_abs]
      have hmem : (x, τ) ∈ tsupport χx ×ˢ closedBall s (δ / 2) := ⟨hx, ball_subset_closedBall hτ⟩
      have h1 : ‖U (x, τ)‖ ≤ max B₁ 0 := (hB₁ (x, τ) hmem).trans (le_max_left _ _)
      have h2 : ‖deriv (fun τ' ↦ U (x, τ')) τ‖ ≤ max B₂ 0 :=
        (hB₂ (x, τ) hmem).trans (le_max_left _ _)
      have h3 : |deriv χt τ| ≤ max C₂ 0 := (Real.norm_eq_abs _ ▸ hC₂ τ).trans (le_max_left _ _)
      have hχx0 := (hχx_mem x).1; have hχx1 := (hχx_mem x).2
      have hχt0 := (hχt_mem τ).1; have hχt1 := (hχt_mem τ).2
      have hinner : |⟪U (x, τ), deriv (fun τ' ↦ U (x, τ')) τ⟫_ℝ| ≤ max B₁ 0 * max B₂ 0 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _))
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg hχx0, abs_of_nonneg (sq_nonneg ‖U (x, τ)‖)]
        exact (by gcongr :
          χx x * |deriv χt τ| * ‖U (x, τ)‖ ^ 2 ≤ 1 * max C₂ 0 * max B₁ 0 ^ 2).trans_eq (by ring)
      · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hχx0, abs_of_nonneg hχt0,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact (by gcongr :
          χx x * χt τ * (2 * |⟪U (x, τ), deriv (fun τ' ↦ U (x, τ')) τ⟫_ℝ|) ≤
            1 * 1 * (2 * (max B₁ 0 * max B₂ 0))).trans_eq (by ring)
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  · exact (integrableOn_const hχx_cpt.isCompact.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport χx).measurableSet
  · refine ae_of_all _ fun x τ hτ ↦ ?_
    by_cases hx : x ∈ tsupport χx
    · have hdU0 : DifferentiableAt ℝ U (x, τ) :=
        (hU.contDiffAt (hΩ.mem_nhds (hK_sub ⟨hx, ball_subset_closedBall hτ⟩))).differentiableAt
          (by simp)
      have hslice : HasDerivAt (fun τ' : ℝ ↦ (x, τ')) (0, 1) τ :=
        (hasDerivAt_const τ x).prodMk (hasDerivAt_id' τ)
      have hdU : HasDerivAt (fun τ' ↦ U (x, τ')) (deriv (fun τ' ↦ U (x, τ')) τ) τ :=
        (hdU0.hasFDerivAt.comp_hasDerivAt τ hslice).differentiableAt.hasDerivAt
      have hnorm : HasDerivAt (fun τ' ↦ ‖U (x, τ')‖ ^ 2)
          (2 * ⟪U (x, τ), deriv (fun τ' ↦ U (x, τ')) τ⟫_ℝ) τ := by
        simpa only [real_inner_self_eq_norm_sq, real_inner_comm (deriv _ τ) (U (x, τ)),
          two_mul] using hdU.inner ℝ hdU
      exact (((hχt_cd.differentiable (by simp) τ).hasDerivAt).const_mul (χx x)).mul hnorm
    · simpa only [image_eq_zero_of_notMem_tsupport hx, zero_mul, add_zero] using
        hasDerivAt_const τ (0 : ℝ)

private lemma caccioppoli_slice_diff_ineq {m : ℕ} {R a b M C₁ C₂ : ℝ} {χx : Vec3 → ℝ} {χt : ℝ → ℝ}
    (hχx_cd : ContDiff ℝ ∞ χx) (hχx_rng : range χx ⊆ Icc 0 1)
    (hχx_cpt : HasCompactSupport χx) (hχx_ts : tsupport χx ⊆ ball 0 R)
    (hχt_rng : range χt ⊆ Icc 0 1)
    (hC₁ : ∀ x, ‖Δ χx x‖ ≤ C₁) (hC₂ : ∀ t, ‖deriv χt t‖ ≤ C₂)
    {A : Fin 3 → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))} (hA : ∀ ℓ, ‖A ℓ‖ ≤ M)
    {U : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)} (hU : ContDiffOn ℝ ∞ U (ball 0 R ×ˢ Ioo a b))
    (hPDE : ∀ z ∈ ball (0 : Vec3) R ×ˢ Ioo a b,
      deriv (fun s ↦ U (z.1, s)) z.2 - Δ (fun y ↦ U (y, z.2)) z.1 -
        ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (e3 ℓ)) = 0)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    (∫ x : Vec3, (χx x * deriv χt s * ‖U (x, s)‖ ^ 2 +
        χx x * χt s * (2 * ⟪U (x, s), deriv (fun τ ↦ U (x, τ)) s⟫_ℝ))) +
      χt s * ∫ x : Vec3, χx x * ∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ U (y, s)) x (e3 i)‖ ^ 2 ≤
      (max C₁ 0 + max C₂ 0 + 3 * M ^ 2 + 1) * ∫ x in tsupport χx, ‖U (x, s)‖ ^ 2 := by
  have hχx_mem : ∀ x, χx x ∈ Icc (0 : ℝ) 1 := fun x ↦ hχx_rng (mem_range_self x)
  have hχt_mem : ∀ t, χt t ∈ Icc (0 : ℝ) 1 := fun t ↦ hχt_rng (mem_range_self t)
  have hU_s : ContDiffOn ℝ 2 (fun y : Vec3 ↦ U (y, s)) (ball 0 R) :=
    (hU.of_le (by simp)).comp (contDiffOn_id.prodMk contDiffOn_const) fun y hy ↦ ⟨hy, hs⟩
  have hnsq_s : ContDiffOn ℝ 2 (fun y : Vec3 ↦ ‖U (y, s)‖ ^ 2) (ball 0 R) := hU_s.norm_sq ℝ
  let φx : 𝓓(⟨ball (0 : Vec3) R, isOpen_ball⟩, ℝ) := ⟨χx, hχx_cd.of_le (by simp), hχx_cpt, hχx_ts⟩
  have hgreen : ∫ x : Vec3, Δ χx x * ‖U (x, s)‖ ^ 2 =
      ∫ x : Vec3, χx x * Δ (fun y ↦ ‖U (y, s)‖ ^ 2) x := by
    simpa [φx, smul_eq_mul] using
      hnsq_s.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φx
  have hpt : ∀ x : Vec3,
      χx x * deriv χt s * ‖U (x, s)‖ ^ 2 +
        χx x * χt s * (2 * ⟪U (x, s), deriv (fun τ ↦ U (x, τ)) s⟫_ℝ) +
        χt s * (χx x * ∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ U (y, s)) x (e3 i)‖ ^ 2) ≤
      χx x * deriv χt s * ‖U (x, s)‖ ^ 2 +
        χt s * (χx x * Δ (fun y ↦ ‖U (y, s)‖ ^ 2) x) +
        (3 * M ^ 2) * (χx x * ‖U (x, s)‖ ^ 2) := by
    intro x
    by_cases hx : x ∈ tsupport χx
    · have hxB : x ∈ ball (0 : Vec3) R := hχx_ts hx
      have hχx0 := (hχx_mem x).1; have hχt0 := (hχt_mem s).1; have hχt1 := (hχt_mem s).2
      have hpde_x : deriv (fun τ ↦ U (x, τ)) s =
          Δ (fun y ↦ U (y, s)) x + ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ U (y, s)) x (e3 ℓ)) := by
        have := hPDE (x, s) ⟨hxB, hs⟩; exact sub_eq_zero.1 (by rwa [sub_sub] at this)
      have hlap_nsq : Δ (fun y ↦ ‖U (y, s)‖ ^ 2) x =
          2 * ∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ U (y, s)) x (e3 i)‖ ^ 2 +
            2 * ⟪U (x, s), Δ (fun y ↦ U (y, s)) x⟫_ℝ := by
        simpa only [← e3_eq_basisFun] using
          (hU_s.contDiffAt (isOpen_ball.mem_nhds hxB)).laplacian_norm_sq
            (EuclideanSpace.basisFun (Fin 3) ℝ)
      have hdrift : 2 * ⟪U (x, s), ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ U (y, s)) x (e3 ℓ))⟫_ℝ ≤
          (∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ U (y, s)) x (e3 i)‖ ^ 2) +
            3 * M ^ 2 * ‖U (x, s)‖ ^ 2 := by
        rw [inner_sum, Finset.mul_sum]
        calc ∑ ℓ : Fin 3, 2 * ⟪U (x, s), A ℓ (fderiv ℝ (fun y ↦ U (y, s)) x (e3 ℓ))⟫_ℝ
            ≤ ∑ ℓ : Fin 3,
                (‖fderiv ℝ (fun y ↦ U (y, s)) x (e3 ℓ)‖ ^ 2 + M ^ 2 * ‖U (x, s)‖ ^ 2) :=
              Finset.sum_le_sum fun ℓ _ ↦ by
                have hcs : ⟪U (x, s), A ℓ (fderiv ℝ (fun y ↦ U (y, s)) x (e3 ℓ))⟫_ℝ ≤
                    M * ‖U (x, s)‖ * ‖fderiv ℝ (fun y ↦ U (y, s)) x (e3 ℓ)‖ :=
                  (real_inner_le_norm _ _).trans <|
                    (mul_le_mul_of_nonneg_left (((A ℓ).le_opNorm _).trans
                      (mul_le_mul_of_nonneg_right (hA ℓ) (norm_nonneg _)))
                      (norm_nonneg _)).trans_eq (by ring)
                nlinarith [sq_nonneg (M * ‖U (x, s)‖ - ‖fderiv ℝ (fun y ↦ U (y, s)) x (e3 ℓ)‖)]
          _ = (∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ U (y, s)) x (e3 i)‖ ^ 2) +
                3 * M ^ 2 * ‖U (x, s)‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
      have hstep : 2 * ⟪U (x, s), deriv (fun τ ↦ U (x, τ)) s⟫_ℝ +
          ∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ U (y, s)) x (e3 i)‖ ^ 2 ≤
          Δ (fun y ↦ ‖U (y, s)‖ ^ 2) x + 3 * M ^ 2 * ‖U (x, s)‖ ^ 2 := by
        rw [hpde_x, inner_add_right, mul_add]; linarith
      have hmul := mul_le_mul_of_nonneg_left hstep (mul_nonneg hχx0 hχt0)
      have : 0 ≤ 3 * M ^ 2 * (χx x * ‖U (x, s)‖ ^ 2) := by positivity
      nlinarith
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_nsq : Integrable (fun x : Vec3 ↦ χx x * ‖U (x, s)‖ ^ 2) :=
    integrable_mul_of_tsupport_subset isOpen_ball hχx_cd.continuous hχx_cpt
      (hU_s.continuousOn.norm.pow 2) hχx_ts
  have hint_Δnsq : Integrable (fun x : Vec3 ↦ χx x * Δ (fun y ↦ ‖U (y, s)‖ ^ 2) x) :=
    integrable_mul_of_tsupport_subset isOpen_ball hχx_cd.continuous hχx_cpt
      (hnsq_s.continuousOn_laplacian isOpen_ball) hχx_ts
  have hint_Δχ : Integrable (fun x : Vec3 ↦ Δ χx x * ‖U (x, s)‖ ^ 2) :=
    integrable_mul_of_tsupport_subset isOpen_ball
      (hχx_cd.of_le (by simp)).continuous_laplacian hχx_cpt.laplacian
      (hU_s.continuousOn.norm.pow 2) ((TauCeti.tsupport_laplacian_subset χx).trans hχx_ts)
  have hint_grad : Integrable (fun x : Vec3 ↦
      χx x * ∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ U (y, s)) x (e3 i)‖ ^ 2) :=
    integrable_mul_of_tsupport_subset isOpen_ball hχx_cd.continuous hχx_cpt
      (continuousOn_finsetSum _ fun i _ ↦
        (((hU_s.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).clm_apply
          continuousOn_const).norm).pow 2) hχx_ts
  have hint_dt : Integrable (fun x : Vec3 ↦
      χx x * deriv χt s * ‖U (x, s)‖ ^ 2 +
        χx x * χt s * (2 * ⟪U (x, s), deriv (fun τ ↦ U (x, τ)) s⟫_ℝ)) := by
    have hUt_s : ContinuousOn (fun x : Vec3 ↦ deriv (fun τ' ↦ U (x, τ')) s) (ball 0 R) :=
      (continuousOn_deriv_slice_snd (isOpen_ball.prod isOpen_Ioo) hU).comp
        (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
    have hg : ContinuousOn (fun x : Vec3 ↦ deriv χt s * ‖U (x, s)‖ ^ 2 +
        χt s * (2 * ⟪U (x, s), deriv (fun τ ↦ U (x, τ)) s⟫_ℝ)) (ball 0 R) :=
      (continuousOn_const.mul (hU_s.continuousOn.norm.pow 2)).add
        (continuousOn_const.mul (continuousOn_const.mul (hU_s.continuousOn.inner hUt_s)))
    exact (integrable_mul_of_tsupport_subset isOpen_ball hχx_cd.continuous hχx_cpt hg hχx_ts).congr
      (ae_of_all _ fun x ↦ by ring)
  have hint_F : Integrable ((tsupport χx).indicator fun x : Vec3 ↦ ‖U (x, s)‖ ^ 2) :=
    ((hU_s.continuousOn.norm.pow 2).mono hχx_ts).integrableOn_compact
      hχx_cpt.isCompact |>.integrable_indicator (isClosed_tsupport χx).measurableSet
  have hint_χdt : Integrable (fun x : Vec3 ↦ χx x * deriv χt s * ‖U (x, s)‖ ^ 2) := by
    simpa only [mul_assoc, mul_left_comm] using hint_nsq.const_mul (deriv χt s)
  set Fs : ℝ := ∫ x in tsupport χx, ‖U (x, s)‖ ^ 2
  have hFs_nn : 0 ≤ Fs :=
    setIntegral_nonneg (isClosed_tsupport χx).measurableSet fun _ _ ↦ sq_nonneg _
  have hFs_eq : Fs = ∫ x : Vec3, (tsupport χx).indicator (fun y ↦ ‖U (y, s)‖ ^ 2) x :=
    (integral_indicator (isClosed_tsupport χx).measurableSet).symm
  calc (∫ x : Vec3, (χx x * deriv χt s * ‖U (x, s)‖ ^ 2 +
          χx x * χt s * (2 * ⟪U (x, s), deriv (fun τ ↦ U (x, τ)) s⟫_ℝ))) +
        χt s * ∫ x : Vec3, χx x * ∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ U (y, s)) x (e3 i)‖ ^ 2
      ≤ ∫ x : Vec3, (χx x * deriv χt s * ‖U (x, s)‖ ^ 2 +
          χt s * (χx x * Δ (fun y ↦ ‖U (y, s)‖ ^ 2) x) +
          (3 * M ^ 2) * (χx x * ‖U (x, s)‖ ^ 2)) := by
        rw [← integral_const_mul, ← integral_add hint_dt (hint_grad.const_mul _)]
        exact integral_mono (hint_dt.add (hint_grad.const_mul _))
          ((hint_χdt.add (hint_Δnsq.const_mul _)).add (hint_nsq.const_mul _)) hpt
    _ = (∫ x : Vec3, χx x * deriv χt s * ‖U (x, s)‖ ^ 2) +
          χt s * (∫ x : Vec3, Δ χx x * ‖U (x, s)‖ ^ 2) +
          (3 * M ^ 2) * (∫ x : Vec3, χx x * ‖U (x, s)‖ ^ 2) := by
        have h1 := integral_add (hint_χdt.add (hint_Δnsq.const_mul (χt s)))
          (hint_nsq.const_mul (3 * M ^ 2))
        have h2 := integral_add hint_χdt (hint_Δnsq.const_mul (χt s))
        dsimp only [Pi.add_apply] at h1 h2
        rw [h1, h2, integral_const_mul, integral_const_mul, hgreen]
    _ ≤ (max C₂ 0 * Fs) + (max C₁ 0 * Fs) + (3 * M ^ 2 * Fs) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · rw [hFs_eq, ← integral_const_mul]
          refine integral_mono hint_χdt (hint_F.const_mul _) fun x ↦ ?_
          by_cases hx : x ∈ tsupport χx
          · rw [indicator_of_mem hx]
            have h1 : deriv χt s ≤ max C₂ 0 :=
              (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC₂ s).trans (le_max_left _ _))
            exact mul_le_mul_of_nonneg_right
              (by nlinarith [(hχx_mem x).1, (hχx_mem x).2, le_max_right C₂ 0]) (sq_nonneg _)
          · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
        · have hΔ : ∫ x : Vec3, Δ χx x * ‖U (x, s)‖ ^ 2 ≤ max C₁ 0 * Fs := by
            rw [hFs_eq, ← integral_const_mul]
            refine integral_mono hint_Δχ (hint_F.const_mul _) fun x ↦ ?_
            by_cases hx : x ∈ tsupport χx
            · rw [indicator_of_mem hx]
              exact mul_le_mul_of_nonneg_right
                ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC₁ x).trans (le_max_left _ _)))
                (sq_nonneg _)
            · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport
                (fun h ↦ hx (TauCeti.tsupport_laplacian_subset χx h))]
          exact (mul_le_mul_of_nonneg_left hΔ (hχt_mem s).1).trans
            ((mul_le_mul_of_nonneg_right (hχt_mem s).2
              (mul_nonneg (le_max_right _ _) hFs_nn)).trans_eq (one_mul _))
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hFs_eq]; refine integral_mono hint_nsq hint_F fun x ↦ ?_
          by_cases hx : x ∈ tsupport χx
          · rw [indicator_of_mem hx]; exact mul_le_of_le_one_left (sq_nonneg _) (hχx_mem x).2
          · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
    _ ≤ (max C₁ 0 + max C₂ 0 + 3 * M ^ 2 + 1) * Fs := by nlinarith

/-- **Parabolic Caccioppoli energy estimate on concentric cylinders.**
For any `0 < r < R`, `a < a' < b`, and `M ≥ 0`, there exists a positive constant `C` (depending
only on `r, R, a, a', b, M`) such that every smooth `L²` solution `U` of
`∂_t U - Δ_x U - ∑ ℓ, A ℓ (∂_{e_ℓ} U) = 0` on `ball 0 R ×ˢ Ioo a b` with `∀ ℓ, ‖A ℓ‖ ≤ M`
satisfies uniform spatial `L²` slice bounds on `Ico a' b` and `L²` spatial gradient bounds on
`ball 0 r ×ˢ Ioo a' b`. -/
theorem exists_constCoeffDrift_caccioppoli {m : ℕ} {r R a a' b M : ℝ}
    (hr : 0 < r) (hrR : r < R) (haa' : a < a') (ha'b : a' < b) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (A : Fin 3 → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
      (∀ ℓ, ‖A ℓ‖ ≤ M) →
      ∀ (U : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin m)),
        ContDiffOn ℝ ∞ U (ball 0 R ×ˢ Ioo a b) →
        IntegrableOn (fun z ↦ ‖U z‖ ^ 2) (ball 0 R ×ˢ Ioo a b) →
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Ioo a b,
          deriv (fun s ↦ U (z.1, s)) z.2 - Δ (fun y ↦ U (y, z.2)) z.1 -
            ∑ ℓ : Fin 3,
              A ℓ (fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (EuclideanSpace.single ℓ 1)) = 0) →
        (∀ t ∈ Ico a' b,
          ∫ x in ball 0 r, ‖U (x, t)‖ ^ 2 ≤ C * ∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2) ∧
        IntegrableOn (fun z ↦ ∑ i : Fin 3,
          ‖fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (EuclideanSpace.single i 1)‖ ^ 2)
          (ball 0 r ×ˢ Ioo a' b) ∧
        ∫ z in ball 0 r ×ˢ Ioo a' b,
          ∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (EuclideanSpace.single i 1)‖ ^ 2 ≤
          C * ∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2 := by
  let bx : ContDiffBump (0 : Vec3) := ⟨r, (r + R) / 2, hr, by linarith⟩
  set χx : Vec3 → ℝ := ⇑bx
  have hχx_cd : ContDiff ℝ ∞ χx := bx.contDiff
  have hχx_rng : range χx ⊆ Icc 0 1 := by rintro _ ⟨x, rfl⟩; exact ⟨bx.nonneg, bx.le_one⟩
  have hχx_cpt : HasCompactSupport χx := bx.hasCompactSupport
  have hχx_ts : tsupport χx ⊆ ball 0 R :=
    bx.tsupport_eq.subset.trans (closedBall_subset_ball (by dsimp [bx]; linarith))
  have hχx_one_ball : ∀ x ∈ ball (0 : Vec3) r, χx x = 1 := fun x hx ↦
    bx.one_of_mem_closedBall (ball_subset_closedBall hx)
  set t₀ : ℝ := (a + a') / 2
  have hat₀ : a < t₀ := by simp only [t₀]; linarith
  have ht₀a' : t₀ < a' := by simp only [t₀]; linarith
  obtain ⟨χt, hχt_cd, hχt_rng, hχt_one, hχt_cpt, hχt_ts⟩ :=
    (isCompact_Icc (a := a') (b := b + 1)).exists_contDiff_cutoff (U := Ioo t₀ (b + 2)) isOpen_Ioo
      (fun s hs ↦ ⟨lt_of_lt_of_le ht₀a' hs.1, by linarith [hs.2]⟩)
  have hχx_mem : ∀ x, χx x ∈ Icc (0 : ℝ) 1 := fun x ↦ hχx_rng (mem_range_self x)
  have hχt_mem : ∀ t, χt t ∈ Icc (0 : ℝ) 1 := fun t ↦ hχt_rng (mem_range_self t)
  obtain ⟨C₁, hC₁⟩ := (hχx_cd.of_le (by simp)).continuous_laplacian.bounded_above_of_compact_support
    hχx_cpt.laplacian
  obtain ⟨C₂, hC₂⟩ := (hχt_cd.continuous_deriv (by simp)).bounded_above_of_compact_support
    hχt_cpt.deriv
  set C : ℝ := max C₁ 0 + max C₂ 0 + 3 * M ^ 2 + M + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max C₁ 0 := le_max_right _ _; have : 0 ≤ max C₂ 0 := le_max_right _ _; positivity
  refine ⟨C, hC_pos, fun A hA U hU hUint hPDE ↦ ?_⟩
  set Ω : Set (Vec3 × ℝ) := ball 0 R ×ˢ Ioo a b
  have hΩ : IsOpen Ω := isOpen_ball.prod isOpen_Ioo
  have hχt_zero : χt t₀ = 0 := by
    by_contra hne; exact lt_irrefl t₀ (hχt_ts (subset_tsupport χt hne)).1
  have hχt_one_Ico : ∀ s ∈ Ico a' b, χt s = 1 := fun s hs ↦
    interior_subset (hχt_one ⟨hs.1, by linarith [hs.2]⟩)
  set E : ℝ → ℝ := fun t ↦ ∫ x : Vec3, χx x * χt t * ‖U (x, t)‖ ^ 2
  set G : ℝ → ℝ := fun t ↦
    χt t * ∫ x : Vec3, χx x * ∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ U (y, t)) x (e3 i)‖ ^ 2
  set F : ℝ → ℝ := fun t ↦ ∫ x in tsupport χx, ‖U (x, t)‖ ^ 2
  set E' : ℝ → ℝ := fun s ↦ ∫ x : Vec3, (χx x * deriv χt s * ‖U (x, s)‖ ^ 2 +
    χx x * χt s * (2 * ⟪U (x, s), deriv (fun τ ↦ U (x, τ)) s⟫_ℝ))
  set g : Vec3 × ℝ → ℝ := fun z ↦ ∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (e3 i)‖ ^ 2
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_cont_Ω : ContinuousOn g Ω :=
    continuousOn_finsetSum _ fun i _ ↦ ((continuousOn_fderiv_slice_fst hΩ hU (e3 i)).norm).pow 2
  have hG_int_on : ∀ t < b, t₀ ≤ t → IntegrableOn G (Icc t₀ t) := fun t htb ht₀t ↦ by
    have hK_sub : tsupport χx ×ˢ Icc t₀ t ⊆ Ω := fun p hp ↦
      ⟨hχx_ts hp.1, ⟨lt_of_lt_of_le hat₀ hp.2.1, lt_of_le_of_lt hp.2.2 htb⟩⟩
    have hG_prod : IntegrableOn (fun p : Vec3 × ℝ ↦ χt p.2 * (χx p.1 * g p))
        (tsupport χx ×ˢ Icc t₀ t) :=
      (((hχt_cd.continuous.comp continuous_snd).continuousOn).mul
        (((hχx_cd.continuous.comp continuous_fst).continuousOn).mul
          (hg_cont_Ω.mono hK_sub))).integrableOn_compact (hχx_cpt.isCompact.prod isCompact_Icc)
    refine (integrableOn_integral_prod_right hG_prod).congr_fun (fun s _ ↦ ?_) measurableSet_Icc
    dsimp only
    rw [show G s = ∫ x : Vec3, χt s * (χx x * g (x, s)) from (integral_const_mul _ _).symm]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hslice_and_partial : ∀ t ∈ Ico a' b,
      E t + ∫ s in t₀..t, G s ≤ C * ∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2 := by
    intro t ht
    have ht₀t : t₀ ≤ t := le_of_lt (lt_of_lt_of_le ht₀a' ht.1)
    have hIcc_sub : Icc t₀ t ⊆ Ioo a b := fun s hs ↦
      ⟨lt_of_lt_of_le hat₀ hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hK_cpt : IsCompact (tsupport χx ×ˢ Icc t₀ t) := hχx_cpt.isCompact.prod isCompact_Icc
    have hK_sub : tsupport χx ×ˢ Icc t₀ t ⊆ Ω := fun p hp ↦ ⟨hχx_ts hp.1, hIcc_sub hp.2⟩
    have hE'_prod : IntegrableOn (fun p : Vec3 × ℝ ↦
        χx p.1 * deriv χt p.2 * ‖U p‖ ^ 2 +
          χx p.1 * χt p.2 * (2 * ⟪U p, deriv (fun τ ↦ U (p.1, τ)) p.2⟫_ℝ))
        (tsupport χx ×ˢ Icc t₀ t) := by
      have hU_c := hU.continuousOn.mono hK_sub
      have hUt_c := (continuousOn_deriv_slice_snd hΩ hU).mono hK_sub
      exact (((((hχx_cd.continuous.comp continuous_fst).continuousOn.mul
        ((hχt_cd.continuous_deriv (by simp)).comp continuous_snd).continuousOn).mul
        (hU_c.norm.pow 2))).add
        (((hχx_cd.continuous.comp continuous_fst).continuousOn.mul
          (hχt_cd.continuous.comp continuous_snd).continuousOn).mul
          (continuousOn_const.mul (hU_c.inner hUt_c)))).integrableOn_compact hK_cpt
    have hE'_int : IntervalIntegrable E' volume t₀ t := by
      refine IntegrableOn.intervalIntegrable ?_; rw [uIcc_of_le ht₀t]
      refine (integrableOn_integral_prod_right hE'_prod).congr_fun (fun s _ ↦ ?_) measurableSet_Icc
      dsimp only [E']; exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx]
    have hG_int : IntervalIntegrable G volume t₀ t := by
      refine IntegrableOn.intervalIntegrable ?_; rw [uIcc_of_le ht₀t]; exact hG_int_on t ht.2 ht₀t
    have hF_prod : IntegrableOn (fun p : Vec3 × ℝ ↦ ‖U p‖ ^ 2) (tsupport χx ×ˢ Icc t₀ t) :=
      ((hU.continuousOn.mono hK_sub).norm.pow 2).integrableOn_compact hK_cpt
    have hF_int : IntervalIntegrable F volume t₀ t := by
      refine IntegrableOn.intervalIntegrable ?_; rw [uIcc_of_le ht₀t]
      exact integrableOn_integral_prod_right hF_prod
    have hFTC : ∫ s in t₀..t, E' s = E t - E t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hasDerivAt_caccioppoli_energy hχx_cd hχx_rng hχx_cpt hχx_ts hχt_cd hχt_rng
          hC₂ hU (hIcc_sub (by rwa [uIcc_of_le ht₀t] at hs))) hE'_int
    have hsum_le : ∫ s in t₀..t, (E' s + G s) ≤ ∫ s in t₀..t, C * F s :=
      intervalIntegral.integral_mono_on ht₀t (hE'_int.add hG_int) (hF_int.const_mul C) fun s hs ↦
        (caccioppoli_slice_diff_ineq hχx_cd hχx_rng hχx_cpt hχx_ts hχt_rng hC₁ hC₂ hA hU hPDE
          (hIcc_sub hs)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
            (setIntegral_nonneg (isClosed_tsupport χx).measurableSet fun _ _ ↦ sq_nonneg _))
    rw [intervalIntegral.integral_add hE'_int hG_int, hFTC, show E t₀ = 0 by simp [E, hχt_zero],
      sub_zero, intervalIntegral.integral_const_mul] at hsum_le
    refine hsum_le.trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
    rw [intervalIntegral.integral_of_le ht₀t, setIntegral_congr_set Ioc_ae_eq_Icc,
      (setIntegral_prod_symm_vol hF_prod).symm]
    exact setIntegral_mono_set hUint (ae_of_all _ fun _ ↦ sq_nonneg _) hK_sub.eventuallySubset
  have hslice : ∀ t ∈ Ico a' b,
      ∫ x in ball 0 r, ‖U (x, t)‖ ^ 2 ≤ C * ∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2 := by
    intro t ht
    have ht₀t : t₀ ≤ t := le_of_lt (lt_of_lt_of_le ht₀a' ht.1)
    have hG_nn : 0 ≤ ∫ s in t₀..t, G s :=
      intervalIntegral.integral_nonneg (μ := volume) ht₀t fun s _ ↦
        mul_nonneg (hχt_mem s).1 <| integral_nonneg fun x ↦ mul_nonneg (hχx_mem x).1 (hg_nn (x, s))
    have hU_t : ContinuousOn (fun y : Vec3 ↦ ‖U (y, t)‖ ^ 2) (ball 0 R) :=
      (hU.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun y hy ↦ ⟨hy, ⟨lt_of_lt_of_le haa' ht.1, ht.2⟩⟩).norm.pow 2
    have hball_le_E : ∫ x in ball 0 r, ‖U (x, t)‖ ^ 2 ≤ E t := by
      rw [← integral_indicator measurableSet_ball,
        show E t = ∫ x : Vec3, χx x * ‖U (x, t)‖ ^ 2 by simp [E, hχt_one_Ico t ht]]
      refine integral_mono
        (((hU_t.mono (closedBall_subset_ball hrR)).integrableOn_compact
          (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
          |>.integrable_indicator measurableSet_ball)
        (integrable_mul_of_tsupport_subset isOpen_ball hχx_cd.continuous hχx_cpt hU_t hχx_ts)
        fun x ↦ ?_
      by_cases hx : x ∈ ball (0 : Vec3) r
      · simp [indicator_of_mem hx, hχx_one_ball x hx]
      · simp [indicator_of_notMem hx, mul_nonneg (hχx_mem x).1 (sq_nonneg _)]
    linarith [hslice_and_partial t ht]
  have hgrad_partial : ∀ t ∈ Ioo a' b,
      ∫ z in ball 0 r ×ˢ Ioo a' t, g z ≤ C * ∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2 := by
    intro t ht
    have hE_nn : 0 ≤ E t := integral_nonneg fun x ↦
      mul_nonneg (mul_nonneg (hχx_mem x).1 (hχt_mem t).1) (sq_nonneg _)
    have hG_le : ∫ s in t₀..t, G s ≤ C * ∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2 := by
      linarith [hslice_and_partial t ⟨ht.1.le, ht.2⟩]
    have hg_cont : ContinuousOn g (closedBall 0 r ×ˢ Icc a' t) :=
      hg_cont_Ω.mono fun p hp ↦ ⟨closedBall_subset_ball hrR hp.1,
        ⟨lt_of_lt_of_le haa' hp.2.1, lt_of_le_of_lt hp.2.2 ht.2⟩⟩
    have hg_int : IntegrableOn g (ball 0 r ×ˢ Ioo a' t) :=
      (hg_cont.integrableOn_compact ((isCompact_closedBall 0 r).prod isCompact_Icc)).mono_set
        (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
    have hG_int_Ioc : IntegrableOn G (Ioc t₀ t) :=
      (hG_int_on t ht.2 (lt_trans ht₀a' ht.1).le).mono_set Ioc_subset_Icc_self
    rw [setIntegral_prod_symm_vol hg_int]
    have hstep1 : ∫ s in Ioo a' t, ∫ x in ball 0 r, g (x, s) ≤ ∫ s in Ioo a' t, G s := by
      refine setIntegral_mono_on (integrableOn_integral_prod_right hg_int)
        (hG_int_Ioc.mono_set fun s hs ↦ ⟨lt_trans ht₀a' hs.1, hs.2.le⟩) isOpen_Ioo.measurableSet
        fun s hs ↦ ?_
      rw [show G s = ∫ x : Vec3, χx x * g (x, s) by
        simp [G, g, hχt_one_Ico s ⟨hs.1.le, lt_trans hs.2 ht.2⟩],
        ← integral_indicator measurableSet_ball]
      refine integral_mono
        (((hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, Ioo_subset_Icc_self hs⟩).integrableOn_compact
            (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
            |>.integrable_indicator measurableSet_ball)
        (integrable_mul_of_tsupport_subset isOpen_ball hχx_cd.continuous hχx_cpt
          (hg_cont_Ω.comp (continuousOn_id.prodMk continuousOn_const)
            fun y hy ↦ ⟨hy, ⟨lt_trans haa' hs.1, lt_trans hs.2 ht.2⟩⟩) hχx_ts) fun x ↦ ?_
      by_cases hx : x ∈ ball (0 : Vec3) r
      · simp [indicator_of_mem hx, hχx_one_ball x hx]
      · simp [indicator_of_notMem hx, mul_nonneg (hχx_mem x).1 (hg_nn (x, s))]
    have hstep2 : ∫ s in Ioo a' t, G s ≤ ∫ s in Ioc t₀ t, G s :=
      setIntegral_mono_set hG_int_Ioc
        (ae_of_all _ fun s ↦ mul_nonneg (hχt_mem s).1 <| integral_nonneg fun x ↦
          mul_nonneg (hχx_mem x).1 (hg_nn (x, s)))
        (Eventually.of_forall fun s hs ↦ ⟨lt_trans ht₀a' hs.1, hs.2.le⟩)
    rw [intervalIntegral.integral_of_le (lt_trans ht₀a' ht.1).le] at hG_le
    exact (hstep1.trans hstep2).trans hG_le
  set tseq : ℕ → ℝ := fun k ↦ b - (b - a') / ((k : ℝ) + 2)
  have htseq_mem : ∀ k : ℕ, tseq k ∈ Ioo a' b := fun k ↦ by
    have hdiv_pos : 0 < (b - a') / ((k : ℝ) + 2) :=
      div_pos (sub_pos.2 ha'b) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hdiv_lt : (b - a') / ((k : ℝ) + 2) < b - a' :=
      div_lt_self (sub_pos.2 ha'b) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by dsimp [tseq]; linarith, by dsimp [tseq]; linarith⟩
  have htseq_mono : Monotone tseq := fun k l hkl ↦ by
    dsimp [tseq]
    have h1 : (b - a') / ((l : ℝ) + 2) ≤ (b - a') / ((k : ℝ) + 2) :=
      div_le_div_of_nonneg_left (sub_nonneg.2 ha'b.le)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith [Nat.cast_le (α := ℝ).2 hkl])
    linarith
  have hUnion :
      (⋃ k : ℕ, ball (0 : Vec3) r ×ˢ Ioo a' (tseq k)) = ball (0 : Vec3) r ×ˢ Ioo a' b := by
    ext ⟨x, s⟩; simp only [mem_iUnion, mem_prod, mem_Ioo]
    refine ⟨fun ⟨k, hx, ha's, hst⟩ ↦ ⟨hx, ha's, lt_trans hst (htseq_mem k).2⟩,
      fun ⟨hx, ha's, hsb⟩ ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - a') / (b - s))
    refine ⟨k, hx, ha's, ?_⟩; dsimp [tseq]
    have h1 : (b - a') / (b - s) < (k : ℝ) + 2 := lt_trans hk (by linarith)
    rw [div_lt_iff₀ (sub_pos.2 hsb)] at h1
    have hdiv : (b - a') / ((k : ℝ) + 2) < b - s := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hRHS_nn : 0 ≤ C * ∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2 :=
    mul_nonneg hC_pos.le (setIntegral_nonneg hΩ.measurableSet fun _ _ ↦ sq_nonneg _)
  have hlint_le : ∫⁻ z in ball 0 r ×ˢ Ioo a' b, ENNReal.ofReal (g z) ≤
      ENNReal.ofReal (C * ∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2) := by
    rw [← hUnion]
    have hmono_set : Monotone (fun k : ℕ ↦ ball (0 : Vec3) r ×ˢ Ioo a' (tseq k)) :=
      fun k l hkl ↦ prod_mono subset_rfl (Ioo_subset_Ioo_right (htseq_mono hkl))
    rw [MeasureTheory.setLIntegral_iUnion_of_directed _ hmono_set.directed_le]
    refine iSup_le fun k ↦ ?_
    have htk := htseq_mem k
    have hK_sub : closedBall (0 : Vec3) r ×ˢ Icc a' (tseq k) ⊆ Ω := fun p hp ↦
      ⟨closedBall_subset_ball hrR hp.1, ⟨lt_of_lt_of_le haa' hp.2.1, lt_of_le_of_lt hp.2.2 htk.2⟩⟩
    have hg_int_k : IntegrableOn g (ball 0 r ×ˢ Ioo a' (tseq k)) :=
      ((hg_cont_Ω.mono hK_sub).integrableOn_compact
        ((isCompact_closedBall 0 r).prod isCompact_Icc)).mono_set
        (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int_k (ae_of_all _ hg_nn)]
    exact ENNReal.ofReal_le_ofReal (hgrad_partial (tseq k) htk)
  have hg_int_full : IntegrableOn g (ball 0 r ×ˢ Ioo a' b) := by
    refine ⟨(hg_cont_Ω.mono (prod_mono (ball_subset_ball hrR.le)
      (Ioo_subset_Ioo_left haa'.le))).aestronglyMeasurable
        (isOpen_ball.prod isOpen_Ioo).measurableSet, ?_⟩
    rw [HasFiniteIntegral, show (fun z ↦ ‖g z‖ₑ) = fun z ↦ ENNReal.ofReal (g z) by
      funext z; rw [← ofReal_norm, Real.norm_of_nonneg (hg_nn z)]]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hslice, hg_int_full, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
    ofReal_integral_eq_lintegral_ofReal hg_int_full (ae_of_all _ hg_nn)]
  exact hlint_le

end Caccioppoli

/-! ### Section 3: Iterated Caccioppoli Bootstrap and 3D Sobolev Embedding -/

section Bootstrap

private lemma exists_spatialDirDeriv_slice_l2_bound {m : ℕ} {r R a a' b M : ℝ}
    (hr : 0 < r) (hrR : r < R) (haa' : a < a') (ha'b : a' < b) (hM : 0 ≤ M) :
    ∀ k : ℕ, ∃ Ck > 0, ∀ (A : Fin 3 → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
      (∀ ℓ, ‖A ℓ‖ ≤ M) →
      ∀ (U : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)),
        ContDiffOn ℝ ∞ U (ball 0 R ×ˢ Ioo a b) →
        IntegrableOn (fun z ↦ ‖U z‖ ^ 2) (ball 0 R ×ˢ Ioo a b) →
        (∀ z ∈ ball (0 : Vec3) R ×ˢ Ioo a b,
          deriv (fun s ↦ U (z.1, s)) z.2 - Δ (fun y ↦ U (y, z.2)) z.1 -
            ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (e3 ℓ)) = 0) →
        ∀ α : Fin k → Fin 3,
          (IntegrableOn (fun z ↦ ‖spatialDirDeriv k α U z‖ ^ 2)
            (ball 0 ((r + R) / 2) ×ˢ Ioo ((a + a') / 2) b)) ∧
          (∀ t ∈ Ico a' b, ∫ x in ball 0 r, ‖spatialDirDeriv k α U (x, t)‖ ^ 2 ≤
            Ck * ∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2)
  | 0 => by
      obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_constCoeffDrift_caccioppoli (m := m) hr hrR haa' ha'b hM
      refine ⟨C₀, hC₀_pos, fun A hA U hU hUint hPDE _ ↦ ⟨?_, (hC₀ A hA U hU hUint hPDE).1⟩⟩
      exact hUint.mono_set (prod_mono (ball_subset_ball (by linarith))
        (Ioo_subset_Ioo_left (by linarith)))
  | k + 1 => by
      set r₂ : ℝ := (r + 2 * R) / 3; set a₂ : ℝ := (2 * a + a') / 3
      have hr₂ : 0 < r₂ := by dsimp [r₂]; linarith
      have hr₂R : r₂ < R := by dsimp [r₂]; linarith
      have haa₂ : a < a₂ := by dsimp [a₂]; linarith
      have ha₂b : a₂ < b := by dsimp [a₂]; linarith
      obtain ⟨Ck, hCk_pos, hCk⟩ := exists_spatialDirDeriv_slice_l2_bound hr₂ hr₂R haa₂ ha₂b hM k
      obtain ⟨C_grad, hCg_pos, hCg⟩ := exists_constCoeffDrift_caccioppoli (m := m)
        (r := (r + R) / 2) (R := r₂) (a := a₂) (a' := (a + a') / 2) (b := b)
        (by linarith) (by dsimp [r₂]; linarith) (by dsimp [a₂]; linarith) (by linarith) hM
      obtain ⟨C_sl, hCsl_pos, hCsl⟩ := exists_constCoeffDrift_caccioppoli (m := m)
        (r := r) (R := (r + R) / 2) (a := (a + a') / 2) (a' := a') (b := b)
        hr (by linarith) (by linarith) ha'b hM
      have hba₂ : 0 < b - a₂ := sub_pos.2 ha₂b
      refine ⟨C_sl * (C_grad * ((b - a₂) * Ck)), by positivity, fun A hA U hU hUint hPDE α ↦ ?_⟩
      set Ω : Set (Vec3 × ℝ) := ball 0 R ×ˢ Ioo a b
      have hΩ : IsOpen Ω := isOpen_ball.prod isOpen_Ioo
      set W := spatialDirDeriv k (Fin.tail α) U
      have hW_cd : ContDiffOn ℝ ∞ W Ω := contDiffOn_spatialDirDeriv hΩ k (Fin.tail α) hU
      have hW_pde := isClassicalSol_spatialDirDeriv hΩ k (Fin.tail α) hU hPDE
      have hW_int : IntegrableOn (fun z ↦ ‖W z‖ ^ 2) (ball 0 r₂ ×ˢ Ioo a₂ b) :=
        (hCk A hA U hU hUint hPDE (Fin.tail α)).1.mono_set
          (prod_mono (ball_subset_ball (by dsimp [r₂]; linarith))
            (Ioo_subset_Ioo_left (by dsimp [a₂]; linarith)))
      have hΩ₂_sub : ball (0 : Vec3) r₂ ×ˢ Ioo a₂ b ⊆ Ω :=
        prod_mono (ball_subset_ball hr₂R.le) (Ioo_subset_Ioo_left haa₂.le)
      have hCg_W := hCg A hA W (hW_cd.mono hΩ₂_sub) hW_int (fun z hz ↦ hW_pde z (hΩ₂_sub hz))
      set Qm : Set (Vec3 × ℝ) := ball 0 ((r + R) / 2) ×ˢ Ioo ((a + a') / 2) b
      have hQm_open : IsOpen Qm := isOpen_ball.prod isOpen_Ioo
      have hQm_sub : Qm ⊆ Ω :=
        prod_mono (ball_subset_ball (by linarith)) (Ioo_subset_Ioo_left (by linarith))
      have hα_le : ∀ z ∈ Qm, ‖spatialDirDeriv (k + 1) α U z‖ ^ 2 ≤
          ∑ i : Fin 3, ‖fderiv ℝ (fun y ↦ W (y, z.2)) z.1 (e3 i)‖ ^ 2 := fun z hz ↦ by
        have heq : spatialDirDeriv (k + 1) α U z = fderiv ℝ (fun y ↦ W (y, z.2)) z.1 (e3 (α 0)) :=
          (fderiv_slice_fst ((hW_cd.contDiffAt (hΩ.mem_nhds (hQm_sub hz))).differentiableAt
            (by simp)) (e3 (α 0))).symm
        rw [heq]
        exact Finset.single_le_sum
          (fun i _ ↦ sq_nonneg ‖fderiv ℝ (fun y ↦ W (y, z.2)) z.1 (e3 i)‖) (Finset.mem_univ (α 0))
      have hα_cd : ContDiffOn ℝ ∞ (spatialDirDeriv (k + 1) α U) Ω :=
        contDiffOn_spatialDirDeriv hΩ (k + 1) α hU
      have hα_int : IntegrableOn (fun z ↦ ‖spatialDirDeriv (k + 1) α U z‖ ^ 2) Qm :=
        hCg_W.2.1.mono'
          (((hα_cd.continuousOn.mono hQm_sub).norm.pow 2).aestronglyMeasurable
            hQm_open.measurableSet)
          (ae_restrict_of_forall_mem hQm_open.measurableSet fun z hz ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hα_le z hz)
      have hW_l2_le : ∫ z in ball 0 r₂ ×ˢ Ioo a₂ b, ‖W z‖ ^ 2 ≤
          (b - a₂) * Ck * ∫ z in Ω, ‖U z‖ ^ 2 := by
        rw [setIntegral_prod_symm_vol hW_int]
        calc ∫ s in Ioo a₂ b, ∫ x in ball 0 r₂, ‖W (x, s)‖ ^ 2
            ≤ ∫ _ in Ioo a₂ b, (Ck * ∫ z in Ω, ‖U z‖ ^ 2) :=
              setIntegral_mono_on (integrableOn_integral_prod_right hW_int)
                (integrableOn_const (by simp [Real.volume_Ioo])) isOpen_Ioo.measurableSet
                fun s hs ↦ (hCk A hA U hU hUint hPDE (Fin.tail α)).2 s ⟨hs.1.le, hs.2⟩
          _ = (b - a₂) * Ck * ∫ z in Ω, ‖U z‖ ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, max_eq_left hba₂.le]; ring
      have hα_l2_le : ∫ z in Qm, ‖spatialDirDeriv (k + 1) α U z‖ ^ 2 ≤
          C_grad * ((b - a₂) * Ck) * ∫ z in Ω, ‖U z‖ ^ 2 :=
        (setIntegral_mono_on hα_int hCg_W.2.1 hQm_open.measurableSet hα_le).trans <|
          hCg_W.2.2.trans ((mul_le_mul_of_nonneg_left hW_l2_le hCg_pos.le).trans_eq (by ring))
      have hCsl_α := (hCsl A hA (spatialDirDeriv (k + 1) α U) (hα_cd.mono hQm_sub) hα_int
        (fun z hz ↦ isClassicalSol_spatialDirDeriv hΩ (k + 1) α hU hPDE z (hQm_sub hz))).1
      exact ⟨hα_int, fun t ht ↦ (hCsl_α t ht).trans
        ((mul_le_mul_of_nonneg_left hα_l2_le hCsl_pos.le).trans_eq (by ring))⟩

/-- **Iterated Caccioppoli bootstrap and 3D Sobolev interior $C^2_x / C^1_t$ bound.**
For `0 < r < R`, `a < a' ≤ b' < b`, and `M ≥ 0`, there exists `C > 0` (independent of `U` and `A`)
such that every smooth `L²` solution `U` of `∂_t U - Δ_x U - ∑ ℓ, A ℓ (∂_{e_ℓ} U) = 0` on
`ball 0 R ×ˢ Ioo a b` with `∀ ℓ, ‖A ℓ‖ ≤ M` satisfies
`‖U(x, t)‖ + ‖D_x U(x, t)‖ + ‖D_x^2 U(x, t)‖ + ‖∂_t U(x, t)‖ ≤ C * ‖U‖_{L^2(ball 0 R ×ˢ Ioo a b)}`
for all `(x, t) ∈ closedBall 0 r ×ˢ Icc a' b'`. -/
theorem exists_classical_constCoeffDrift_c2_bound {m : ℕ} {r R a a' b' b M : ℝ}
    (hr : 0 < r) (hrR : r < R) (haa' : a < a') (ha'b' : a' ≤ b') (hb'b : b' < b) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (A : Fin 3 → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
      (∀ ℓ, ‖A ℓ‖ ≤ M) →
      ∀ (U : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin m)),
        ContDiffOn ℝ ∞ U (ball 0 R ×ˢ Ioo a b) →
        IntegrableOn (fun z ↦ ‖U z‖ ^ 2) (ball 0 R ×ˢ Ioo a b) →
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Ioo a b,
          deriv (fun s ↦ U (z.1, s)) z.2 - Δ (fun y ↦ U (y, z.2)) z.1 -
            ∑ ℓ : Fin 3,
              A ℓ (fderiv ℝ (fun y ↦ U (y, z.2)) z.1 (EuclideanSpace.single ℓ 1)) = 0) →
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r, ∀ t ∈ Icc a' b',
          ‖U (x, t)‖ + ‖fderiv ℝ (fun y ↦ U (y, t)) x‖ +
            ‖iteratedFDeriv ℝ 2 (fun y ↦ U (y, t)) x‖ + ‖deriv (fun s ↦ U (x, s)) t‖ ≤
            C * (∫ z in ball 0 R ×ˢ Ioo a b, ‖U z‖ ^ 2) ^ (1 / 2 : ℝ) := by
  set r₁ : ℝ := (r + R) / 2; set r₂ : ℝ := (r + 3 * R) / 4; set a₁ : ℝ := (a + a') / 2
  have hrr₁ : r < r₁ := by dsimp [r₁]; linarith
  have hr₁r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂R : r₂ < R := by dsimp [r₂]; linarith
  have haa₁ : a < a₁ := by dsimp [a₁]; linarith
  have ha₁a' : a₁ < a' := by dsimp [a₁]; linarith
  have ha'b : a' < b := lt_of_le_of_lt ha'b' hb'b
  have ha₁b : a₁ < b := lt_trans ha₁a' ha'b
  choose C_fn hC_pos hC_fn using
    exists_spatialDirDeriv_slice_l2_bound (m := m) (lt_trans hr hrr₁) hr₁r₂ ha₁a' ha'b hM
  choose D_fn hD_pos hD_fn using exists_spatialDirDeriv_slice_l2_bound (m := m)
    (lt_trans (lt_trans hr hrr₁) hr₁r₂) hr₂R haa₁ ha₁b hM
  have hdim : (Module.finrank ℝ Vec3 : ℝ) < (2 : ℕ) * (2 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  obtain ⟨CSob, hCSob_pos, hCSob⟩ :=
    TauCeti.exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_closedBall
      (E := Vec3) (F := EuclideanSpace ℝ (Fin m)) (μ := volume) 0 hr (l := 2) (p := 2)
      (by norm_num) hdim
  have hba₁ : 0 < b - a₁ := sub_pos.2 ha₁b
  set C_in : ℝ := ∑ k ∈ Finset.range 3, ((9 : ℝ) ^ k) * C_fn k
  set D_out : ℝ := (b - a₁) * ∑ j ∈ Finset.range 3, D_fn j
  have hCin_pos : 0 < C_in :=
    Finset.sum_pos (fun k _ ↦ mul_pos (by positivity) (hC_pos k)) (by simp)
  have hDout_pos : 0 < D_out := mul_pos hba₁ (Finset.sum_pos (fun j _ ↦ hD_pos j) (by simp))
  set K_sob : ℝ := (3 * CSob * (C_in * D_out)) ^ (1 / 2 : ℝ)
  have hKsob_pos : 0 < K_sob := Real.rpow_pos_of_pos (by positivity) _
  set C_tot : ℝ := (1 + 3 + 9 + (3 * 9 + 3 * M)) * K_sob
  refine ⟨C_tot, by positivity, fun A hA U hU hUint hPDE x hx t ht ↦ ?_⟩
  set Ω : Set (Vec3 × ℝ) := ball 0 R ×ˢ Ioo a b
  have hΩ : IsOpen Ω := isOpen_ball.prod isOpen_Ioo
  set Ω₂ : Set (Vec3 × ℝ) := ball 0 r₂ ×ˢ Ioo a₁ b
  have hΩ₂ : IsOpen Ω₂ := isOpen_ball.prod isOpen_Ioo
  have hΩ₂_sub : Ω₂ ⊆ Ω := prod_mono (ball_subset_ball hr₂R.le) (Ioo_subset_Ioo_left haa₁.le)
  set I_U : ℝ := ∫ z in Ω, ‖U z‖ ^ 2
  have hIU_nn : 0 ≤ I_U := setIntegral_nonneg hΩ.measurableSet fun _ _ ↦ sq_nonneg _
  have ht_Ico : t ∈ Ico a' b := ⟨ht.1, lt_of_le_of_lt ht.2 hb'b⟩
  have ht_Ioo : t ∈ Ioo a b := ⟨lt_of_lt_of_le haa' ht.1, ht_Ico.2⟩
  have hcb_sub : closedBall (0 : Vec3) r ⊆ ball 0 r₁ := closedBall_subset_ball hrr₁
  have hsob_sol : ∀ (V : Vec3 × ℝ → EuclideanSpace ℝ (Fin m)),
      ContDiffOn ℝ ∞ V Ω₂ → IntegrableOn (fun z ↦ ‖V z‖ ^ 2) Ω₂ →
      (∀ z ∈ Ω₂, deriv (fun s ↦ V (z.1, s)) z.2 - Δ (fun y ↦ V (y, z.2)) z.1 -
        ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ V (y, z.2)) z.1 (e3 ℓ)) = 0) →
      ∫ z in Ω₂, ‖V z‖ ^ 2 ≤ D_out * I_U → ‖V (x, t)‖ ≤ K_sob * I_U ^ (1 / 2 : ℝ) := by
    intro V hV hVint hVpde hVle
    set vt : Vec3 → EuclideanSpace ℝ (Fin m) := fun y ↦ V (y, t)
    have ht_a₁ : t ∈ Ioo a₁ b := ⟨lt_of_lt_of_le ha₁a' ht.1, ht_Ico.2⟩
    have hvt_cd : ContDiffOn ℝ 2 vt (closedBall 0 r) :=
      ((hV.of_le (by simp)).comp (contDiffOn_id.prodMk contDiffOn_const)
        fun y hy ↦ ⟨ball_subset_ball hr₁r₂.le (hcb_sub hy), ht_a₁⟩)
    have hsum_vt : ∑ k ∈ Finset.range 3,
        ∫ y in closedBall 0 r, ‖iteratedFDeriv ℝ k vt y‖ ^ (2 : ℝ) ≤
        3 * (C_in * (D_out * I_U)) := by
      have hk_le : ∀ k ∈ Finset.range 3,
          ∫ y in closedBall 0 r, ‖iteratedFDeriv ℝ k vt y‖ ^ (2 : ℝ) ≤ C_in * (D_out * I_U) := by
        intro k hk
        have hk2 : k ≤ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hint_k :
            IntegrableOn (fun y ↦ ‖iteratedFDeriv ℝ k vt y‖ ^ (2 : ℝ)) (closedBall 0 r) :=
          TauCeti.integrableOn_norm_iteratedFDeriv_rpow_of_isCompact_convex
            (isCompact_closedBall 0 r) (convex_closedBall 0 r)
            ⟨0, mem_interior.2 ⟨ball 0 r, ball_subset_closedBall, isOpen_ball, mem_ball_self hr⟩⟩
            hvt_cd hk2 (by norm_num)
        have hpt : ∀ y ∈ closedBall (0 : Vec3) r,
            ‖iteratedFDeriv ℝ k vt y‖ ^ (2 : ℝ) ≤
              ((3 : ℝ) ^ k) * ∑ β : Fin k → Fin 3, ‖spatialDirDeriv k β V (y, t)‖ ^ 2 := by
          intro y hy; rw [Real.rpow_two]
          have hyΩ₂ : (y, t) ∈ Ω₂ := ⟨ball_subset_ball hr₁r₂.le (hcb_sub hy), ht_a₁⟩
          have h1 : ‖iteratedFDeriv ℝ k vt y‖ ≤
              ∑ β : Fin k → Fin 3, ‖spatialDirDeriv k β V (y, t)‖ :=
            (opNorm_le_sum_e3 _).trans (le_of_eq <| Finset.sum_congr rfl fun β _ ↦ by
              rw [iteratedFDeriv_slice_apply_e3 hΩ₂ k β hV hyΩ₂])
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Fin 3))
            (fun _ ↦ (1 : ℝ)) (fun β ↦ ‖spatialDirDeriv k β V (y, t)‖)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one] at hcs
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
        have hsum_int : ∀ β : Fin k → Fin 3,
            IntegrableOn (fun y ↦ ‖spatialDirDeriv k β V (y, t)‖ ^ 2) (closedBall 0 r) := fun β ↦
          ((((contDiffOn_spatialDirDeriv hΩ₂ k β hV).continuousOn.comp
            (continuousOn_id.prodMk continuousOn_const)
            fun y hy ↦ ⟨ball_subset_ball hr₁r₂.le (hcb_sub hy), ht_a₁⟩).norm.pow
            2).integrableOn_compact (isCompact_closedBall 0 r))
        have hstep1 : ∫ y in closedBall 0 r, ‖iteratedFDeriv ℝ k vt y‖ ^ (2 : ℝ) ≤
            ((3 : ℝ) ^ k) * ∑ β : Fin k → Fin 3,
              ∫ y in ball 0 r₁, ‖spatialDirDeriv k β V (y, t)‖ ^ 2 := by
          calc ∫ y in closedBall 0 r, ‖iteratedFDeriv ℝ k vt y‖ ^ (2 : ℝ)
              ≤ ∫ y in closedBall 0 r,
                  ((3 : ℝ) ^ k) * ∑ β : Fin k → Fin 3, ‖spatialDirDeriv k β V (y, t)‖ ^ 2 :=
                setIntegral_mono_on hint_k
                  ((integrable_finsetSum _ fun β _ ↦ hsum_int β).const_mul _)
                  measurableSet_closedBall hpt
            _ = ((3 : ℝ) ^ k) * ∑ β : Fin k → Fin 3,
                  ∫ y in closedBall 0 r, ‖spatialDirDeriv k β V (y, t)‖ ^ 2 := by
                rw [integral_const_mul, integral_finsetSum _ fun β _ ↦ hsum_int β]
            _ ≤ ((3 : ℝ) ^ k) * ∑ β : Fin k → Fin 3,
                  ∫ y in ball 0 r₁, ‖spatialDirDeriv k β V (y, t)‖ ^ 2 := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦ ?_) (by positivity)
                have hint_r₁ : IntegrableOn (fun y ↦ ‖spatialDirDeriv k β V (y, t)‖ ^ 2)
                    (ball 0 r₁) :=
                  ((((contDiffOn_spatialDirDeriv hΩ₂ k β hV).continuousOn.comp
                    (continuousOn_id.prodMk continuousOn_const)
                    fun y hy ↦ ⟨closedBall_subset_ball hr₁r₂ hy, ht_a₁⟩).norm.pow
                    2).integrableOn_compact (isCompact_closedBall 0 r₁)).mono_set
                    ball_subset_closedBall
                exact setIntegral_mono_set hint_r₁ (ae_of_all _ fun _ ↦ sq_nonneg _)
                  hcb_sub.eventuallySubset
        set I_V : ℝ := ∫ z in Ω₂, ‖V z‖ ^ 2
        have hIV_nn : 0 ≤ I_V := setIntegral_nonneg hΩ₂.measurableSet fun _ _ ↦ sq_nonneg _
        have hCin_le : ((9 : ℝ) ^ k) * C_fn k ≤ C_in :=
          Finset.single_le_sum (fun i _ ↦ mul_nonneg (by positivity) (hC_pos i).le) hk
        have hstep2 : ((3 : ℝ) ^ k) * ∑ β : Fin k → Fin 3,
            ∫ y in ball 0 r₁, ‖spatialDirDeriv k β V (y, t)‖ ^ 2 ≤ C_in * I_V := by
          calc ((3 : ℝ) ^ k) * ∑ β : Fin k → Fin 3,
                ∫ y in ball 0 r₁, ‖spatialDirDeriv k β V (y, t)‖ ^ 2
              ≤ ((3 : ℝ) ^ k) * ∑ _ : Fin k → Fin 3, (C_fn k * I_V) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun β _ ↦ (hC_fn k A hA V hV hVint hVpde β).2 t ht_Ico)
                  (by positivity)
            _ = (((9 : ℝ) ^ k) * C_fn k) * I_V := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
                rw [show (9 : ℝ) ^ k = (3 : ℝ) ^ k * (3 : ℝ) ^ k by rw [← mul_pow]; norm_num]; ring
            _ ≤ C_in * I_V := mul_le_mul_of_nonneg_right hCin_le hIV_nn
        exact (hstep1.trans hstep2).trans (mul_le_mul_of_nonneg_left hVle hCin_pos.le)
      calc ∑ k ∈ Finset.range 3, ∫ y in closedBall 0 r, ‖iteratedFDeriv ℝ k vt y‖ ^ (2 : ℝ)
          ≤ ∑ _ ∈ Finset.range 3, (C_in * (D_out * I_U)) := Finset.sum_le_sum hk_le
        _ = 3 * (C_in * (D_out * I_U)) := by simp [Finset.sum_const]
    have hsq_le : ‖V (x, t)‖ ^ (2 : ℝ) ≤ (3 * CSob * (C_in * D_out)) * I_U :=
      (hCSob vt hvt_cd x hx).trans
        ((mul_le_mul_of_nonneg_left hsum_vt hCSob_pos.le).trans_eq (by ring))
    have hrpow := Real.rpow_le_rpow (by positivity) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (by positivity) hIU_nn] at hrpow
    exact hrpow
  have hout_l2 : ∀ (j : ℕ) (hj : j ≤ 2) (α : Fin j → Fin 3),
      IntegrableOn (fun z ↦ ‖spatialDirDeriv j α U z‖ ^ 2) Ω₂ ∧
        ∫ z in Ω₂, ‖spatialDirDeriv j α U z‖ ^ 2 ≤ D_out * I_U := by
    intro j hj α
    have h := hD_fn j A hA U hU hUint hPDE α
    have hint := h.1.mono_set (prod_mono (ball_subset_ball (by linarith : r₂ ≤ (r₂ + R) / 2))
      (Ioo_subset_Ioo_left (by linarith : (a + a₁) / 2 ≤ a₁)))
    refine ⟨hint, ?_⟩
    have hDj : D_fn j ≤ ∑ i ∈ Finset.range 3, D_fn i :=
      Finset.single_le_sum (fun i _ ↦ (hD_pos i).le) (Finset.mem_range.2 (by omega))
    rw [setIntegral_prod_symm_vol hint]
    calc ∫ s in Ioo a₁ b, ∫ y in ball 0 r₂, ‖spatialDirDeriv j α U (y, s)‖ ^ 2
        ≤ ∫ _ in Ioo a₁ b, (D_fn j * I_U) :=
          setIntegral_mono_on (integrableOn_integral_prod_right hint)
            (integrableOn_const (by simp [Real.volume_Ioo])) isOpen_Ioo.measurableSet
            fun s hs ↦ h.2 s ⟨hs.1.le, hs.2⟩
      _ = ((b - a₁) * D_fn j) * I_U := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, max_eq_left hba₁.le]; ring
      _ ≤ D_out * I_U :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDj hba₁.le) hIU_nn
  have hpt_dir : ∀ (j : ℕ) (hj : j ≤ 2) (α : Fin j → Fin 3),
      ‖spatialDirDeriv j α U (x, t)‖ ≤ K_sob * I_U ^ (1 / 2 : ℝ) := fun j hj α ↦
    hsob_sol (spatialDirDeriv j α U) ((contDiffOn_spatialDirDeriv hΩ j α hU).mono hΩ₂_sub)
      (hout_l2 j hj α).1
      (fun z hz ↦ isClassicalSol_spatialDirDeriv hΩ j α hU hPDE z (hΩ₂_sub hz)) (hout_l2 j hj α).2
  have hxΩ : (x, t) ∈ Ω := ⟨closedBall_subset_ball hrR hx, ht_Ioo⟩
  have hU_le : ‖U (x, t)‖ ≤ K_sob * I_U ^ (1 / 2 : ℝ) := hpt_dir 0 (by omega) Fin.elim0
  have hDU_le : ‖fderiv ℝ (fun y ↦ U (y, t)) x‖ ≤ 3 * (K_sob * I_U ^ (1 / 2 : ℝ)) := by
    rw [← norm_iteratedFDeriv_one]
    calc ‖iteratedFDeriv ℝ 1 (fun y ↦ U (y, t)) x‖
        ≤ ∑ α : Fin 1 → Fin 3, ‖spatialDirDeriv 1 α U (x, t)‖ :=
          (opNorm_le_sum_e3 _).trans (le_of_eq <| Finset.sum_congr rfl fun α _ ↦ by
            rw [iteratedFDeriv_slice_apply_e3 hΩ 1 α hU hxΩ])
      _ ≤ ∑ _ : Fin 1 → Fin 3, (K_sob * I_U ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum fun α _ ↦ hpt_dir 1 (by omega) α
      _ = 3 * (K_sob * I_U ^ (1 / 2 : ℝ)) := by simp [Finset.sum_const]
  have hD2U_le : ‖iteratedFDeriv ℝ 2 (fun y ↦ U (y, t)) x‖ ≤ 9 * (K_sob * I_U ^ (1 / 2 : ℝ)) := by
    calc ‖iteratedFDeriv ℝ 2 (fun y ↦ U (y, t)) x‖
        ≤ ∑ α : Fin 2 → Fin 3, ‖spatialDirDeriv 2 α U (x, t)‖ :=
          (opNorm_le_sum_e3 _).trans (le_of_eq <| Finset.sum_congr rfl fun α _ ↦ by
            rw [iteratedFDeriv_slice_apply_e3 hΩ 2 α hU hxΩ])
      _ ≤ ∑ _ : Fin 2 → Fin 3, (K_sob * I_U ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum fun α _ ↦ hpt_dir 2 (by omega) α
      _ = 9 * (K_sob * I_U ^ (1 / 2 : ℝ)) := by simp [Finset.sum_const]
  have hdtU_le : ‖deriv (fun s ↦ U (x, s)) t‖ ≤
      (3 * 9 + 3 * M) * (K_sob * I_U ^ (1 / 2 : ℝ)) := by
    have hpde_xt : deriv (fun s ↦ U (x, s)) t =
        Δ (fun y ↦ U (y, t)) x + ∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ U (y, t)) x (e3 ℓ)) := by
      have := hPDE (x, t) hxΩ; exact sub_eq_zero.1 (by rwa [sub_sub] at this)
    rw [hpde_xt]
    have hlap_le : ‖Δ (fun y ↦ U (y, t)) x‖ ≤ 3 * ‖iteratedFDeriv ℝ 2 (fun y ↦ U (y, t)) x‖ := by
      have h1 := TauCeti.norm_laplacian_le (fun y : Vec3 ↦ U (y, t)) x
      rwa [finrank_euclideanSpace_fin, Nat.cast_ofNat, ← norm_iteratedFDeriv_one,
        norm_iteratedFDeriv_fderiv] at h1
    have hdr_le : ‖∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ U (y, t)) x (e3 ℓ))‖ ≤
        (3 * M) * (K_sob * I_U ^ (1 / 2 : ℝ)) := by
      calc ‖∑ ℓ : Fin 3, A ℓ (fderiv ℝ (fun y ↦ U (y, t)) x (e3 ℓ))‖
          ≤ ∑ ℓ : Fin 3, M * ‖fderiv ℝ (fun y ↦ U (y, t)) x (e3 ℓ)‖ :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun ℓ _ ↦
              ((A ℓ).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA ℓ) (norm_nonneg _))
        _ ≤ ∑ _ : Fin 3, M * (K_sob * I_U ^ (1 / 2 : ℝ)) :=
            Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
              (by rw [fderiv_slice_fst
                    ((hU.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by simp)) (e3 ℓ)]
                  exact hpt_dir 1 (by omega) (fun _ ↦ ℓ)) hM
        _ = (3 * M) * (K_sob * I_U ^ (1 / 2 : ℝ)) := by simp [Finset.sum_const]; ring
    exact (norm_add_le _ _).trans
      ((add_le_add (hlap_le.trans (mul_le_mul_of_nonneg_left hD2U_le (by norm_num)))
        hdr_le).trans_eq (by ring))
  calc ‖U (x, t)‖ + ‖fderiv ℝ (fun y ↦ U (y, t)) x‖ +
        ‖iteratedFDeriv ℝ 2 (fun y ↦ U (y, t)) x‖ + ‖deriv (fun s ↦ U (x, s)) t‖
      ≤ C_tot * I_U ^ (1 / 2 : ℝ) := by dsimp [C_tot]; linarith

end Bootstrap

end PDE.Parabolic
