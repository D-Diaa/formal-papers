module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Space-time mollification of the distributional Navier–Stokes equations

This file establishes the smooth space-time mollification calculus and the pointwise mollified
Navier–Stokes equations for a distributional solution `(u, G, π)` on `ℝ³ × (0, T)` with
`u`, `u ⊗ u`, `G`, `π ∈ L²(ℝ³ × (0, T))`.

## Main results

* `IncompressibleNavierStokes.exists_pos_le_snd_of_isLocalEnergyCutoffOn`: every admissible local
  energy cutoff `φ` on `ℝ³ × (0, ∞)` vanishes for times `t < δ` for some `δ > 0`.
* `IncompressibleNavierStokes.fderiv_mollified_vel_eq_mollified_velGrad`: spatial derivatives of
  the space-time mollification `u_ρ` agree pointwise with the mollified weak gradient `G_ρ`.
* `IncompressibleNavierStokes.spatialDiv_mollified_vel_eq_zero`: `u_ρ` is pointwise
  divergence-free.
* `IncompressibleNavierStokes.mollified_momentum_pde`: on the interior slab
  `ρ.rOut < z.2 < T - ρ.rOut`, `(u_ρ, G_ρ, F_ρ, π_ρ)` solves the mollified Navier–Stokes
  momentum equation pointwise.
* `IncompressibleNavierStokes.mollified_divFree_cubic_identity`: integration-by-parts identity
  relating `2 ∑_{i,j} u_ρ^i u_ρ^j G_ρ^{ij} φ` to `-‖u_ρ‖² ⟪u_ρ, ∇ φ⟫`.
-/

noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap EuclideanSpace InnerProductSpace
open scoped Convolution Gradient Laplacian RealInnerProductSpace

namespace IncompressibleNavierStokes

private def coordCLM (i : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i

local instance : Measure.IsAddHaarMeasure (volume : Measure Spacetime3) :=
  Measure.prod.instIsAddHaarMeasure volume volume

/-! ### Basic calculus, compact support, and convolution helpers -/

/-- The open space-time slab `ℝ³ × (0, T)` is measurable. -/
public theorem measurableSet_slab (T : ℝ) :
    MeasurableSet (univ ×ˢ Ioo (0 : ℝ) T : Set Spacetime3) :=
  MeasurableSet.univ.prod measurableSet_Ioo

/-- Volume restricted to the slab `ℝ³ × (0, T)` factors as spatial volume times restricted time
volume. -/
public theorem prod_restrict_slab (T : ℝ) :
    (volume : Measure Spacetime3).restrict (univ ×ˢ Ioo (0 : ℝ) T) =
      (volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- Extending an `L²` function on `ℝ³ × (0, T)` by zero outside the slab gives an `L²`
function on all of `ℝ³ × ℝ`. -/
public theorem memLp_indicator_slab {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {f : Spacetime3 → E} (hf : MemLp f 2 (volume.restrict (univ ×ˢ Ioo 0 T))) :
    MemLp ((univ ×ˢ Ioo 0 T).indicator f) 2 (volume : Measure Spacetime3) :=
  (memLp_indicator_iff_restrict (measurableSet_slab T).nullMeasurableSet).mpr hf

/-- Space-time mollification of an `L²` slab function extended by zero is `C^∞` on
`ℝ³ × ℝ`. -/
public theorem contDiff_mollify_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (ρ : ContDiffBump (0 : Spacetime3)) {f : Spacetime3 → E}
    (hf : MemLp f 2 (volume.restrict (univ ×ˢ Ioo 0 T))) :
    ContDiff ℝ (⊤ : ℕ∞)
      (ρ.normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
        ((univ ×ˢ Ioo 0 T).indicator f)) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed
    ((memLp_indicator_slab hf).locallyIntegrable one_le_two)

/-- Fréchet derivative of a space-time mollified `L²` slab function. -/
public theorem fderiv_mollify_slab_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (ρ : ContDiffBump (0 : Spacetime3)) {f : Spacetime3 → E}
    (hf : MemLp f 2 (volume.restrict (univ ×ˢ Ioo 0 T))) (z v : Spacetime3) :
    fderiv ℝ
        (ρ.normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
          ((univ ×ˢ Ioo 0 T).indicator f)) z v =
      ∫ w in univ ×ˢ Ioo 0 T,
        fderiv ℝ (ρ.normed (volume : Measure Spacetime3)) (z - w) v • f w := by
  rw [← convolution_flip]
  rw [ρ.hasCompactSupport_normed.fderiv_convolution_right_apply (lsmul ℝ ℝ).flip
    ((memLp_indicator_slab hf).locallyIntegrable one_le_two) ρ.contDiff_normed z v]
  rw [convolution_def, ← integral_indicator (measurableSet_slab T)]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  by_cases hw : w ∈ (univ ×ˢ Ioo 0 T : Set Spacetime3) <;> simp [hw]

/-- Evaluating the `i`-th coordinate of a mollified `Vec3`-valued field commutes with
mollification. -/
public theorem mollify_coord_eq {T : ℝ} (ρ : ContDiffBump (0 : Spacetime3))
    {u : Spacetime3 → Vec3} (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (i : Fin 3) (z : Spacetime3) :
    (ρ.normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
        ((univ ×ˢ Ioo 0 T).indicator u)) z i =
      (ρ.normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
        ((univ ×ˢ Ioo 0 T).indicator (fun w ↦ u w i))) z := by
  have hex : ConvolutionExistsAt (ρ.normed (volume : Measure Spacetime3))
      ((univ ×ˢ Ioo 0 T).indicator u) z (lsmul ℝ ℝ) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) ρ.continuous_normed
      ((memLp_indicator_slab hu2).locallyIntegrable one_le_two) z
  have hcomm := (coordCLM i).convolution_lsmul_comp_comm hex
  have hind : (fun w ↦ coordCLM i ((univ ×ˢ Ioo 0 T).indicator u w)) =
      (univ ×ˢ Ioo 0 T).indicator (fun w ↦ u w i) := by
    ext w; by_cases hw : w ∈ (univ ×ˢ Ioo 0 T : Set Spacetime3) <;> simp [hw, coordCLM]
  rw [← hind, hcomm]
  rfl

/-- Spatial Fréchet derivative of a space-time function at fixed time. -/
public theorem fderiv_slice_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Spacetime3 → E} {z : Spacetime3} (hg : DifferentiableAt ℝ g z) (v : Vec3) :
    fderiv ℝ (fun x ↦ g (x, z.2)) z.1 v = fderiv ℝ g z (v, 0) := by
  have hcomp : (fun x ↦ g (x, z.2)) = g ∘ fun x ↦ (id x, z.2) := rfl
  have hfd := hg.hasFDerivAt.comp z.1
    ((hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) z.2 z.1))
  rw [hcomp, hfd.fderiv]
  simp

/-- Time derivative of a space-time function at fixed spatial point. -/
public theorem deriv_slice_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Spacetime3 → E} {z : Spacetime3} (hg : DifferentiableAt ℝ g z) :
    deriv (fun s ↦ g (z.1, s)) z.2 = fderiv ℝ g z (0, 1) := by
  have hcomp : (fun s ↦ g (z.1, s)) = g ∘ fun s ↦ (z.1, id s) := rfl
  have hfd := hg.hasFDerivAt.comp z.2
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))
  rw [hcomp, ← fderiv_apply_one_eq_deriv, hfd.fderiv]
  simp

private lemma fderiv_comp_sub_left {k : Spacetime3 → ℝ} {z w : Spacetime3}
    (hk : DifferentiableAt ℝ k (z - w)) (v : Spacetime3) :
    fderiv ℝ (fun y ↦ k (z - y)) w v = -fderiv ℝ k (z - w) v := by
  have hcomp : (fun y ↦ k (z - y)) = k ∘ HSub.hSub z := rfl
  have hfd := hk.hasFDerivAt.comp w
    ((hasFDerivAt_const (𝕜 := ℝ) z w).sub (hasFDerivAt_id (𝕜 := ℝ) w))
  rw [hcomp, hfd.fderiv]
  simp

/-- A fixed-time spatial slice of a compactly supported space-time function has compact
support. -/
public theorem hasCompactSupport_slice_fst {φ : Spacetime3 → ℝ} (hφ : HasCompactSupport φ)
    (t : ℝ) : HasCompactSupport (fun x : Vec3 ↦ φ (x, t)) := by
  refine HasCompactSupport.of_support_subset_isCompact (hφ.isCompact.image continuous_fst) ?_
  intro x hx
  exact ⟨(x, t), subset_tsupport φ hx, rfl⟩

/-- Directional Fréchet derivative of a compactly supported scalar function has compact
support. -/
public theorem hasCompactSupport_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : HasCompactSupport φ) (v : E) :
    HasCompactSupport (fun x ↦ fderiv ℝ φ x v) :=
  hφ.fderiv_apply (𝕜 := ℝ) v

/-- A finite sum of compactly supported functions has compact support. -/
public theorem hasCompactSupport_finset_sum {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  | @insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Fixed-time spatial slice of a smooth space-time function is smooth. -/
public theorem contDiff_slice_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Spacetime3 → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 ↦ φ (x, t)) :=
  hφ.comp (contDiff_id.prodMk contDiff_const)

/-- Fixed-space temporal slice of a smooth space-time function is smooth. -/
public theorem contDiff_slice_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Spacetime3 → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Vec3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ φ (x, s)) :=
  hφ.comp (contDiff_const.prodMk contDiff_id)

/-- Directional Fréchet derivative of a smooth scalar function is smooth. -/
public theorem contDiff_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v : E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ φ x v) :=
  (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- Squared Euclidean norm on `Vec3` written as the sum of squared coordinates. -/
public theorem norm_sq_vec3 (v : Vec3) : ‖v‖ ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Inner product with the gradient expanded in standard basis directional derivatives. -/
public theorem inner_grad_eq_sum_fderiv (f : Vec3 → ℝ) (x v : Vec3) :
    ⟪v, ∇ f x⟫ = ∑ j : Fin 3, v j * fderiv ℝ f x (single j 1) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ∇ f x j = ⟪∇ f x, single j (1 : ℝ)⟫ := by
    rw [PiLp.inner_apply]; simp
  rw [RCLike.inner_apply, conj_trivial, hj, inner_gradient_left, mul_comm]

/-- Spatial Laplacian of a smooth space-time function expanded as sum of second directional
derivatives. -/
public theorem spatialLaplacian_eq_sum_fderiv {φ : Spacetime3 → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (z : Spacetime3) :
    Δ (fun x ↦ φ (x, z.2)) z.1 =
      ∑ j : Fin 3, fderiv ℝ (fun w ↦ fderiv ℝ φ w (single j 1, 0)) z (single j 1, 0) := by
  have hφx := contDiff_slice_fst hφ z.2
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun x ↦ φ (x, z.2))) z.1 :=
    (hφx.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp) z.1
  let b := basisFun (Fin 3) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hd2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbj : b j = single j (1 : ℝ) := by simp [b]
  rw [hbj]
  have heq : (fun y ↦ fderiv ℝ (fun x ↦ φ (x, z.2)) y (single j 1)) =
      fun y ↦ fderiv ℝ φ (y, z.2) (single j 1, 0) := by
    ext y
    exact fderiv_slice_fst (hφ.differentiable (by simp) (y, z.2)) (single j 1)
  rw [heq]
  exact fderiv_slice_fst ((contDiff_fderiv_apply hφ (single j 1, 0)).differentiable (by simp) z)
    (single j 1)

/-- Spatial integration by parts on `ℝ³` when the left factor has compact support. -/
public theorem integral_mul_fderiv_eq_neg_of_cs_left {f g : Vec3 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hf_cs : HasCompactSupport f) (v : Vec3) :
    ∫ x : Vec3, f x * fderiv ℝ g x v = -∫ x : Vec3, fderiv ℝ f x v * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((contDiff_fderiv_apply hf v).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_fderiv_apply hf_cs v).mul_right))
    ((hf.continuous.mul (contDiff_fderiv_apply hg v).continuous).integrable_of_hasCompactSupport
      hf_cs.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hf_cs.mul_right)
    (fun x _ ↦ hf.differentiable (by simp) x)
    (fun x _ ↦ hg.differentiable (by simp) x)

/-- Spatial integration by parts on `ℝ³` when the right factor has compact support. -/
public theorem integral_mul_fderiv_eq_neg_of_cs_right {f g : Vec3 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_cs : HasCompactSupport g) (v : Vec3) :
    ∫ x : Vec3, f x * fderiv ℝ g x v = -∫ x : Vec3, fderiv ℝ f x v * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((contDiff_fderiv_apply hf v).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hg_cs.mul_left)
    ((hf.continuous.mul (contDiff_fderiv_apply hg v).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hg_cs v).mul_left)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hg_cs.mul_left)
    (fun x _ ↦ hf.differentiable (by simp) x)
    (fun x _ ↦ hg.differentiable (by simp) x)

private lemma memLp_fderiv_kernel_sub {T : ℝ} (ρ : ContDiffBump (0 : Spacetime3))
    (z v : Spacetime3) :
    MemLp (fun w : Spacetime3 ↦ fderiv ℝ (ρ.normed (volume : Measure Spacetime3)) (z - w) v) 2
      (volume.restrict (univ ×ˢ Ioo 0 T)) :=
  (((contDiff_fderiv_apply ρ.contDiff_normed v).continuous.comp
    (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
    ((hasCompactSupport_fderiv_apply ρ.hasCompactSupport_normed v).comp_homeomorph
      (Homeomorph.subLeft z))).restrict _

private lemma fderiv_kernel_slice_sub (ρ : ContDiffBump (0 : Spacetime3)) (z : Spacetime3)
    (t : ℝ) (x : Vec3) (j : Fin 3) :
    fderiv ℝ (fun y : Vec3 ↦ ρ.normed (volume : Measure Spacetime3) (z.1 - y, z.2 - t)) x
        (single j 1) =
      -fderiv ℝ (ρ.normed (volume : Measure Spacetime3)) (z - (x, t)) (single j 1, 0) := by
  have hdiff : DifferentiableAt ℝ (fun w : Spacetime3 ↦ ρ.normed volume (z - w)) (x, t) :=
    ((ρ.contDiff_normed (n := (1 : ℕ∞))).differentiable one_ne_zero (z - (x, t))).comp (x, t)
      ((differentiableAt_const z).sub differentiableAt_id)
  have hcomp : (fun y : Vec3 ↦ ρ.normed (volume : Measure Spacetime3) (z.1 - y, z.2 - t)) =
      fun y ↦ (fun w ↦ ρ.normed (volume : Measure Spacetime3) (z - w)) (y, t) := rfl
  rw [hcomp, fderiv_slice_fst hdiff,
    fderiv_comp_sub_left ((ρ.contDiff_normed (n := (1 : ℕ∞))).differentiable one_ne_zero _)]

/-! ### Cutoff support separation and mollified PDE identities -/

/-- Every admissible local energy cutoff `φ` on `ℝ³ × (0, ∞)` is supported in
`{z | δ ≤ z.2}` for some `δ > 0`. -/
public theorem exists_pos_le_snd_of_isLocalEnergyCutoffOn {φ : Spacetime3 → ℝ}
    (hφ : IsLocalEnergyCutoffOn univ 0 φ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ tsupport φ, δ ≤ z.2 := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ :=
      hφ.2.1.isCompact.exists_isMinOn hne continuous_snd.continuousOn
    have hz₀_pos : 0 < z₀.2 := (hφ.2.2.1 hz₀).2
    exact ⟨z₀.2, hz₀_pos, fun z hz ↦ hmin hz⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun z hz ↦ (hne ▸ hz).elim⟩

/-- Spatial derivatives of the space-time mollified velocity equal the mollified weak gradient
everywhere on `ℝ³ × ℝ`. -/
public theorem fderiv_mollified_vel_eq_mollified_velGrad {T : ℝ} {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x ↦ u (x, t)) 2 volume ∧
        HasWeakVelGradOn univ (fun x ↦ u (x, t)) (fun x ↦ G (x, t)))
    (hG_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ i j, MemLp (fun x ↦ G (x, t) i j) 2 volume)
    (ρ : ContDiffBump (0 : Spacetime3)) (z : Spacetime3) (i j : Fin 3) :
    fderiv ℝ (fun x ↦ (ρ.normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
        ((univ ×ˢ Ioo 0 T).indicator u)) (x, z.2) i) z.1 (single j 1) =
      (ρ.normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
        ((univ ×ˢ Ioo 0 T).indicator (fun w ↦ G w i j))) z := by
  let k : Spacetime3 → ℝ := ρ.normed (volume : Measure Spacetime3)
  let Q : Set Spacetime3 := univ ×ˢ Ioo 0 T
  have hui : MemLp (fun w ↦ u w i) 2 (volume.restrict Q) := (coordCLM i).comp_memLp' hu2
  have hfun_eq : (fun x ↦ (k ⋆[lsmul ℝ ℝ, volume] (Q.indicator u)) (x, z.2) i) =
      fun x ↦ (k ⋆[lsmul ℝ ℝ, volume] (Q.indicator (fun w ↦ u w i))) (x, z.2) := by
    ext x; exact mollify_coord_eq ρ hu2 i (x, z.2)
  rw [hfun_eq, fderiv_slice_fst ((contDiff_mollify_slab ρ hui).differentiable (by simp) z),
    fderiv_mollify_slab_apply ρ hui]
  have hintL : Integrable
      (fun w : Spacetime3 ↦ fderiv ℝ k (z - w) (single j 1, 0) * u w i)
      ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
    rw [← prod_restrict_slab T]
    exact (memLp_fderiv_kernel_sub (T := T) ρ z (single j 1, 0)).integrable_mul hui
  have hintR : Integrable (fun w : Spacetime3 ↦ k (z - w) * G w i j)
      ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
    rw [← prod_restrict_slab T]
    have hkc : Continuous (fun w : Spacetime3 ↦ k (z - w)) :=
      ρ.continuous_normed.comp (continuous_const.sub continuous_id)
    have hkcs : HasCompactSupport (fun w : Spacetime3 ↦ k (z - w)) :=
      ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft z)
    exact ((hkc.memLp_of_hasCompactSupport (p := 2) hkcs).restrict _).integrable_mul (hG2 i j)
  have hRHS : (k ⋆[lsmul ℝ ℝ, volume] (Q.indicator (fun w ↦ G w i j))) z =
      ∫ w in Q, k (z - w) * G w i j := by
    rw [← convolution_flip, convolution_def, ← integral_indicator (measurableSet_slab T)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ Q <;> simp [Q, hw]
  rw [hRHS, prod_restrict_slab T,
    show (fun w : Spacetime3 ↦ fderiv ℝ k (z - w) (single j 1, 0) • u w i) =
      fun w ↦ fderiv ℝ k (z - w) (single j 1, 0) * u w i from rfl,
    integral_prod_symm _ hintL, integral_prod_symm _ hintR]
  refine integral_congr_ae ?_
  filter_upwards [hslice, hG_slice] with t ⟨hut, hGt⟩ hGt_lp
  let η : Vec3 → ℝ := fun x ↦ k (z.1 - x, z.2 - t)
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η :=
    ρ.contDiff_normed.comp ((contDiff_const.sub contDiff_id).prodMk contDiff_const)
  have hη_cs : HasCompactSupport η :=
    hasCompactSupport_slice_fst (ρ.hasCompactSupport_normed.comp_homeomorph
      (Homeomorph.subLeft z)) t
  have hibp := hGt.2.2 i η hη_smooth hη_cs (subset_univ _)
  simp only [Measure.restrict_univ] at hibp
  have hint_a : Integrable (fun x : Vec3 ↦ u (x, t) i • ∇ η x) volume := by
    refine integrable_piLp_iff.mpr fun m ↦ ?_
    have hcoord : (fun x : Vec3 ↦ (u (x, t) i • ∇ η x) m) =
        fun x ↦ u (x, t) i * fderiv ℝ η x (single m 1) := by
      ext x
      have hm : ∇ η x m = ⟪∇ η x, single m (1 : ℝ)⟫ := by rw [PiLp.inner_apply]; simp
      rw [PiLp.smul_apply, smul_eq_mul, hm, inner_gradient_left]
    rw [hcoord]
    exact ((coordCLM i).comp_memLp' hut).integrable_mul
      ((contDiff_fderiv_apply hη_smooth (single m 1)).continuous.memLp_of_hasCompactSupport
        (p := 2) (hasCompactSupport_fderiv_apply hη_cs (single m 1)))
  have hint_b : Integrable (fun x : Vec3 ↦ η x • WithLp.toLp 2 (G (x, t) i)) volume := by
    refine integrable_piLp_iff.mpr fun m ↦ ?_
    have hcoord : (fun x : Vec3 ↦ (η x • WithLp.toLp 2 (G (x, t) i)) m) =
        fun x ↦ η x * G (x, t) i m := funext fun _ ↦ rfl
    rw [hcoord]
    exact (hη_smooth.continuous.memLp_of_hasCompactSupport (p := 2) hη_cs).integrable_mul
      (hGt_lp i m)
  have hj := congrArg (fun v : Vec3 ↦ v j) hibp
  rw [PiLp.neg_apply, eval_integral_piLp (integrable_piLp_iff.mp hint_a) j,
    eval_integral_piLp (integrable_piLp_iff.mp hint_b) j] at hj
  have hA : ∫ x : Vec3, (u (x, t) i • ∇ η x) j =
      -∫ x : Vec3, fderiv ℝ k (z - (x, t)) (single j 1, 0) * u (x, t) i := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hm : ∇ η x j = ⟪∇ η x, single j (1 : ℝ)⟫ := by rw [PiLp.inner_apply]; simp
    rw [PiLp.smul_apply, smul_eq_mul, hm, inner_gradient_left, fderiv_kernel_slice_sub ρ z t x j]
    ring
  have hB : ∫ x : Vec3, (η x • WithLp.toLp 2 (G (x, t) i)) j =
      ∫ x : Vec3, k (z - (x, t)) * G (x, t) i j := rfl
  rw [hA, hB] at hj
  linarith

/-- The space-time mollification of a slicewise divergence-free velocity field is pointwise
divergence-free everywhere on `ℝ³ × ℝ`. -/
public theorem spatialDiv_mollified_vel_eq_zero {T : ℝ} {u : Spacetime3 → Vec3}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hdiv : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      IsDistributionalDivFreeOn univ (fun x ↦ u (x, t)))
    (ρ : ContDiffBump (0 : Spacetime3)) (z : Spacetime3) :
    spatialDiv (fun x ↦ (ρ.normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
        ((univ ×ˢ Ioo 0 T).indicator u)) (x, z.2)) z.1 = 0 := by
  let k : Spacetime3 → ℝ := ρ.normed (volume : Measure Spacetime3)
  let Q : Set Spacetime3 := univ ×ˢ Ioo 0 T
  have hui : ∀ i, MemLp (fun w ↦ u w i) 2 (volume.restrict Q) :=
    fun i ↦ (coordCLM i).comp_memLp' hu2
  have hint : ∀ i : Fin 3, Integrable
      (fun w : Spacetime3 ↦ fderiv ℝ k (z - w) (single i 1, 0) * u w i)
      ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := fun i ↦ by
    rw [← prod_restrict_slab T]
    exact (memLp_fderiv_kernel_sub (T := T) ρ z (single i 1, 0)).integrable_mul (hui i)
  rw [spatialDiv_apply]
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun x ↦ (k ⋆[lsmul ℝ ℝ, volume] (Q.indicator u)) (x, z.2) i) z.1
          (single i 1) =
        ∫ w : Spacetime3, fderiv ℝ k (z - w) (single i 1, 0) * u w i
          ∂((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
    intro i
    have hfun : (fun x ↦ (k ⋆[lsmul ℝ ℝ, volume] (Q.indicator u)) (x, z.2) i) =
        fun x ↦ (k ⋆[lsmul ℝ ℝ, volume] (Q.indicator (fun w ↦ u w i))) (x, z.2) := by
      ext x; exact mollify_coord_eq ρ hu2 i (x, z.2)
    rw [hfun, fderiv_slice_fst ((contDiff_mollify_slab ρ (hui i)).differentiable (by simp) z),
      fderiv_mollify_slab_apply ρ (hui i), prod_restrict_slab T]
    rfl
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← integral_finsetSum _ fun i _ ↦ hint i,
    integral_prod_symm _ (integrable_finsetSum _ fun i _ ↦ hint i)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hdiv] with t ht
  let η : Vec3 → ℝ := fun x ↦ k (z.1 - x, z.2 - t)
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η :=
    ρ.contDiff_normed.comp ((contDiff_const.sub contDiff_id).prodMk contDiff_const)
  have hη_cs : HasCompactSupport η :=
    hasCompactSupport_slice_fst (ρ.hasCompactSupport_normed.comp_homeomorph
      (Homeomorph.subLeft z)) t
  have hcongr :
      (fun x : Vec3 ↦ ∑ i : Fin 3, fderiv ℝ k (z - (x, t)) (single i 1, 0) * u (x, t) i) =
        fun x ↦ -⟪u (x, t), ∇ η x⟫ := by
    ext x
    rw [inner_grad_eq_sum_fderiv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_kernel_slice_sub ρ z t x i]; ring
  rw [hcongr, integral_neg]
  have h0 := ht.2 η hη_smooth hη_cs (subset_univ _)
  simp only [Measure.restrict_univ] at h0
  rw [h0, neg_zero, Pi.zero_apply]

/-- Pointwise mollified Navier–Stokes momentum equation on the interior slab
`ρ.rOut < z.2 < T - ρ.rOut`. -/
public theorem mollified_momentum_pde {T : ℝ} {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hquad : ∀ i j, MemLp (fun z ↦ u z i * u z j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hπ2 : MemLp π 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hmom : IsDistributionalMomentumOn univ 0 T u G π)
    (ρ : ContDiffBump (0 : Spacetime3)) {z : Spacetime3}
    (hz1 : ρ.rOut < z.2) (hz2 : z.2 < T - ρ.rOut) (i : Fin 3) :
    let k := ρ.normed (volume : Measure Spacetime3)
    let Q : Set Spacetime3 := univ ×ˢ Ioo 0 T
    let u_ρ := k ⋆[lsmul ℝ ℝ, volume] (Q.indicator u)
    let G_ρ : Fin 3 → Fin 3 → Spacetime3 → ℝ :=
      fun a b ↦ k ⋆[lsmul ℝ ℝ, volume] (Q.indicator (fun w ↦ G w a b))
    let F_ρ : Fin 3 → Fin 3 → Spacetime3 → ℝ :=
      fun a b ↦ k ⋆[lsmul ℝ ℝ, volume] (Q.indicator (fun w ↦ u w a * u w b))
    let π_ρ := k ⋆[lsmul ℝ ℝ, volume] (Q.indicator π)
    deriv (fun s ↦ u_ρ (z.1, s) i) z.2 -
        (∑ j : Fin 3, fderiv ℝ (fun x ↦ G_ρ i j (x, z.2)) z.1 (single j 1)) +
        (∑ j : Fin 3, fderiv ℝ (fun x ↦ F_ρ i j (x, z.2)) z.1 (single j 1)) +
        fderiv ℝ (fun x ↦ π_ρ (x, z.2)) z.1 (single i 1) = 0 := by
  intro k Q u_ρ G_ρ F_ρ π_ρ
  have hui : MemLp (fun w ↦ u w i) 2 (volume.restrict Q) := (coordCLM i).comp_memLp' hu2
  let η : Spacetime3 → ℝ := fun w ↦ k (z - w)
  let ψ : Spacetime3 → Vec3 := fun w ↦ η w • single i (1 : ℝ)
  have hk_diff : ∀ w, DifferentiableAt ℝ k w :=
    fun w ↦ (ρ.contDiff_normed (n := (1 : ℕ∞))).differentiable one_ne_zero w
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η :=
    ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hη_cs : HasCompactSupport η :=
    ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft z)
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := hη_smooth.smul contDiff_const
  have hψ_cs : HasCompactSupport ψ := hη_cs.smul_right
  have hψ_sub : tsupport ψ ⊆ Q := by
    intro w hw
    have hwη : w ∈ tsupport (k ∘ Homeomorph.subLeft z) :=
      tsupport_smul_subset_left η (fun _ ↦ single i (1 : ℝ)) hw
    have hmem : z - w ∈ tsupport k := by
      rw [tsupport_comp_eq_preimage (g := k) (Homeomorph.subLeft z)] at hwη
      exact hwη
    rw [ρ.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at hmem
    have h2 : |z.2 - w.2| ≤ ρ.rOut := by
      calc |z.2 - w.2| = ‖(z - w).2‖ := rfl
        _ ≤ ‖z - w‖ := norm_snd_le (z - w)
        _ ≤ ρ.rOut := hmem
    rw [abs_le] at h2
    exact ⟨trivial, by linarith, by linarith⟩
  have hmom_eq := ((isDistributionalMomentumOn_def univ 0 T u G π).mp hmom ψ
    hψ_smooth hψ_cs hψ_sub).2
  have hdt_ψ : ∀ w, timeDerivSpacetime ψ w =
      (-fderiv ℝ k (z - w) (0, 1)) • single i (1 : ℝ) := fun w ↦ by
    rw [timeDerivSpacetime_apply,
      deriv_slice_snd (hψ_smooth.differentiable (by simp) w)]
    have hfd := (hη_smooth.differentiable (by simp) w).hasFDerivAt.smul_const (single i (1 : ℝ))
    rw [hfd.fderiv, ContinuousLinearMap.smulRight_apply, fderiv_comp_sub_left (hk_diff (z - w))]
  have hdx_ψ : ∀ w m j, spatialVelGrad ψ w m j =
      if m = i then -fderiv ℝ k (z - w) (single j 1, 0) else 0 := fun w m j ↦ by
    rw [spatialVelGrad_apply]
    have hj : ∇ (fun x ↦ ψ (x, w.2) m) w.1 j =
        ⟪∇ (fun x ↦ ψ (x, w.2) m) w.1, single j (1 : ℝ)⟫ := by
      rw [PiLp.inner_apply]; simp
    rw [hj, inner_gradient_left]
    by_cases hm : m = i
    · subst hm
      have hfun : (fun x ↦ ψ (x, w.2) m) = fun x ↦ η (x, w.2) := by
        ext x; simp [ψ, EuclideanSpace.single]
      rw [ite_eq_left rfl, hfun, fderiv_slice_fst (hη_smooth.differentiable (by simp) w),
        fderiv_comp_sub_left (hk_diff (z - w))]
    · have hfun : (fun x ↦ ψ (x, w.2) m) = fun _ ↦ (0 : ℝ) := by
        ext x; simp [ψ, EuclideanSpace.single, hm]
      rw [ite_eq_right hm, hfun]; simp
  have hdiv_ψ : ∀ w, spatialDiv (fun x ↦ ψ (x, w.2)) w.1 =
      -fderiv ℝ k (z - w) (single i 1, 0) := fun w ↦ by
    rw [spatialDiv_apply, Finset.sum_eq_single i]
    · have hfun : (fun x ↦ ψ (x, w.2) i) = fun x ↦ η (x, w.2) := by
        ext x; simp [ψ, EuclideanSpace.single]
      rw [hfun, fderiv_slice_fst (hη_smooth.differentiable (by simp) w),
        fderiv_comp_sub_left (hk_diff (z - w))]
    · intro m _ hmi
      have hfun : (fun x ↦ ψ (x, w.2) m) = fun _ ↦ (0 : ℝ) := by
        ext x; simp [ψ, EuclideanSpace.single, hmi]
      rw [hfun]; simp
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hk_mem : ∀ v : Spacetime3,
      MemLp (fun w : Spacetime3 ↦ fderiv ℝ k (z - w) v) 2 (volume.restrict Q) :=
    fun v ↦ memLp_fderiv_kernel_sub (T := T) ρ z v
  have hpoint : ∀ w, -⟪u w, timeDerivSpacetime ψ w⟫ +
        velGradPairing (G w) (spatialVelGrad ψ w) -
        convPairing (u w) (spatialVelGrad ψ w) -
        π w * spatialDiv (fun x ↦ ψ (x, w.2)) w.1 =
      fderiv ℝ k (z - w) (0, 1) * u w i -
        (∑ j : Fin 3, fderiv ℝ k (z - w) (single j 1, 0) * G w i j) +
        (∑ j : Fin 3, fderiv ℝ k (z - w) (single j 1, 0) * (u w i * u w j)) +
        fderiv ℝ k (z - w) (single i 1, 0) * π w := fun w ↦ by
    have h1 : -⟪u w, timeDerivSpacetime ψ w⟫ = fderiv ℝ k (z - w) (0, 1) * u w i := by
      rw [hdt_ψ, real_inner_smul_right, PiLp.inner_apply]
      simp [RCLike.inner_apply, mul_comm]
    have h2 : velGradPairing (G w) (spatialVelGrad ψ w) =
        -∑ j : Fin 3, fderiv ℝ k (z - w) (single j 1, 0) * G w i j := by
      rw [velGradPairing_apply, Finset.sum_eq_single i]
      · simp_rw [hdx_ψ]; simp [Finset.sum_neg_distrib, mul_comm]
      · intro m _ hmi
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hdx_ψ, ite_eq_right hmi, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have h3 : convPairing (u w) (spatialVelGrad ψ w) =
        -∑ j : Fin 3, fderiv ℝ k (z - w) (single j 1, 0) * (u w i * u w j) := by
      rw [convPairing_apply, Finset.sum_eq_single i]
      · simp_rw [hdx_ψ]; simp [Finset.sum_neg_distrib, mul_comm]
      · intro m _ hmi
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hdx_ψ, ite_eq_right hmi, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [h1, h2, h3, hdiv_ψ]
    ring
  have hi1 : IntegrableOn (fun w ↦ fderiv ℝ k (z - w) (0, 1) * u w i) Q volume :=
    (hk_mem (0, 1)).integrable_mul hui
  have hi2j : ∀ j : Fin 3,
      IntegrableOn (fun w ↦ fderiv ℝ k (z - w) (single j 1, 0) * G w i j) Q volume := fun j ↦
    (hk_mem (single j 1, 0)).integrable_mul (hG2 i j)
  have hi3j : ∀ j : Fin 3,
      IntegrableOn (fun w ↦ fderiv ℝ k (z - w) (single j 1, 0) * (u w i * u w j)) Q volume :=
    fun j ↦ (hk_mem (single j 1, 0)).integrable_mul (hquad i j)
  have hi2 : IntegrableOn (fun w ↦ ∑ j : Fin 3, fderiv ℝ k (z - w) (single j 1, 0) * G w i j)
      Q volume := integrable_finsetSum _ fun j _ ↦ hi2j j
  have hi3 : IntegrableOn
      (fun w ↦ ∑ j : Fin 3, fderiv ℝ k (z - w) (single j 1, 0) * (u w i * u w j)) Q volume :=
    integrable_finsetSum _ fun j _ ↦ hi3j j
  have hi4 : IntegrableOn (fun w ↦ fderiv ℝ k (z - w) (single i 1, 0) * π w) Q volume :=
    (hk_mem (single i 1, 0)).integrable_mul hπ2
  have hi12 : IntegrableOn (fun w ↦ fderiv ℝ k (z - w) (0, 1) * u w i -
      ∑ j : Fin 3, fderiv ℝ k (z - w) (single j 1, 0) * G w i j) Q volume := hi1.sub hi2
  have hi123 : IntegrableOn (fun w ↦ fderiv ℝ k (z - w) (0, 1) * u w i -
      (∑ j : Fin 3, fderiv ℝ k (z - w) (single j 1, 0) * G w i j) +
      ∑ j : Fin 3, fderiv ℝ k (z - w) (single j 1, 0) * (u w i * u w j)) Q volume :=
    hi12.add hi3
  simp_rw [hpoint] at hmom_eq
  rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_sub hi1 hi2,
    integral_finsetSum _ fun j _ ↦ hi2j j, integral_finsetSum _ fun j _ ↦ hi3j j] at hmom_eq
  have ht_eq : deriv (fun s ↦ u_ρ (z.1, s) i) z.2 =
      ∫ w in Q, fderiv ℝ k (z - w) (0, 1) * u w i := by
    have hfun : (fun s ↦ u_ρ (z.1, s) i) =
        fun s ↦ (k ⋆[lsmul ℝ ℝ, volume] (Q.indicator (fun w ↦ u w i))) (z.1, s) := by
      ext s; exact mollify_coord_eq ρ hu2 i (z.1, s)
    rw [hfun, deriv_slice_snd ((contDiff_mollify_slab ρ hui).differentiable (by simp) z),
      fderiv_mollify_slab_apply ρ hui]
    rfl
  have hG_eq : ∀ j : Fin 3, fderiv ℝ (fun x ↦ G_ρ i j (x, z.2)) z.1 (single j 1) =
      ∫ w in Q, fderiv ℝ k (z - w) (single j 1, 0) * G w i j := fun j ↦ by
    rw [fderiv_slice_fst ((contDiff_mollify_slab ρ (hG2 i j)).differentiable (by simp) z),
      fderiv_mollify_slab_apply ρ (hG2 i j)]
    rfl
  have hF_eq : ∀ j : Fin 3, fderiv ℝ (fun x ↦ F_ρ i j (x, z.2)) z.1 (single j 1) =
      ∫ w in Q, fderiv ℝ k (z - w) (single j 1, 0) * (u w i * u w j) := fun j ↦ by
    rw [fderiv_slice_fst ((contDiff_mollify_slab ρ (hquad i j)).differentiable (by simp) z),
      fderiv_mollify_slab_apply ρ (hquad i j)]
    rfl
  have hπ_eq : fderiv ℝ (fun x ↦ π_ρ (x, z.2)) z.1 (single i 1) =
      ∫ w in Q, fderiv ℝ k (z - w) (single i 1, 0) * π w := by
    rw [fderiv_slice_fst ((contDiff_mollify_slab ρ hπ2).differentiable (by simp) z),
      fderiv_mollify_slab_apply ρ hπ2]
    rfl
  rw [ht_eq, hπ_eq]
  simp_rw [hG_eq, hF_eq]
  exact hmom_eq

/-! ### Mollified cubic integration-by-parts identity -/

/-- Divergence-free cubic integration by parts for the mollified velocity field on
`ℝ³ × (0, t)`, relating `2 ∫ (∑_{i,j} u_ρ^i u_ρ^j G_ρ^{ij}) φ` to
`-∫ ‖u_ρ‖² ⟪u_ρ, ∇ φ⟫`. -/
public theorem mollified_divFree_cubic_identity {T t : ℝ} {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hdiv : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      IsDistributionalDivFreeOn univ (fun x ↦ u (x, s)))
    (hslice : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      MemLp (fun x ↦ u (x, s)) 2 volume ∧
        HasWeakVelGradOn univ (fun x ↦ u (x, s)) (fun x ↦ G (x, s)))
    (hG_slice : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ∀ i j, MemLp (fun x ↦ G (x, s) i j) 2 volume)
    (ρ : ContDiffBump (0 : Spacetime3)) {φ : Spacetime3 → ℝ}
    (hφ : IsLocalEnergyCutoffOn univ 0 φ) :
    let k := ρ.normed (volume : Measure Spacetime3)
    let Q : Set Spacetime3 := univ ×ˢ Ioo 0 T
    let u_ρ := k ⋆[lsmul ℝ ℝ, volume] (Q.indicator u)
    let G_ρ : Fin 3 → Fin 3 → Spacetime3 → ℝ :=
      fun a b ↦ k ⋆[lsmul ℝ ℝ, volume] (Q.indicator (fun w ↦ G w a b))
    2 * ∫ z in univ ×ˢ Ioo 0 t,
        (∑ i : Fin 3, ∑ j : Fin 3, (u_ρ z i * u_ρ z j) * G_ρ i j z) * φ z =
      -∫ z in univ ×ˢ Ioo 0 t,
        ‖u_ρ z‖ ^ 2 * ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ := by
  intro k Q u_ρ G_ρ
  have hu_sm : ContDiff ℝ (⊤ : ℕ∞) u_ρ := contDiff_mollify_slab ρ hu2
  have hui_sm : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ u_ρ z i) :=
    fun i ↦ (coordCLM i).contDiff.comp hu_sm
  have hG_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (G_ρ i j) :=
    fun i j ↦ contDiff_mollify_slab ρ (hG2 i j)
  have hnorm_sm : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ‖u_ρ z‖ ^ 2) := by
    have heq : (fun z ↦ ‖u_ρ z‖ ^ 2) = fun z ↦ ∑ i : Fin 3, (u_ρ z i) ^ 2 :=
      funext fun z ↦ norm_sq_vec3 (u_ρ z)
    rw [heq]
    exact ContDiff.sum fun i _ ↦ (hui_sm i).pow 2
  have hLHS_int : Integrable
      (fun z : Spacetime3 ↦
        (∑ i : Fin 3, ∑ j : Fin 3, (u_ρ z i * u_ρ z j) * G_ρ i j z) * φ z)
      ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 t))) := by
    rw [← prod_restrict_slab t]
    exact (((Continuous.mul
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (((hui_sm i).continuous.mul (hui_sm j).continuous).mul (hG_sm i j).continuous))
      hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left).integrableOn)
  have hRHS_int : Integrable
      (fun z : Spacetime3 ↦ ‖u_ρ z‖ ^ 2 * ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫)
      ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 t))) := by
    rw [← prod_restrict_slab t]
    have hcongr :
        (fun z : Spacetime3 ↦ ‖u_ρ z‖ ^ 2 * ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) =
          fun z ↦ ‖u_ρ z‖ ^ 2 *
            ∑ j : Fin 3, u_ρ z j * fderiv ℝ φ z (single j 1, 0) := by
      ext z
      rw [inner_grad_eq_sum_fderiv]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_slice_fst (hφ.1.differentiable (by simp) z)]
    rw [hcongr]
    have hcs : HasCompactSupport (fun z : Spacetime3 ↦ ‖u_ρ z‖ ^ 2 *
        ∑ j : Fin 3, u_ρ z j * fderiv ℝ φ z (single j 1, 0)) :=
      (hasCompactSupport_finset_sum fun j _ ↦
        (hasCompactSupport_fderiv_apply hφ.2.1 (single j 1, 0)).mul_left).mul_left
    exact ((hnorm_sm.continuous.mul (continuous_finsetSum _ fun j _ ↦
      (hui_sm j).continuous.mul
        (contDiff_fderiv_apply hφ.1 (single j 1, 0)).continuous)).integrable_of_hasCompactSupport
      hcs).integrableOn
  rw [prod_restrict_slab t, integral_prod_symm _ hLHS_int, integral_prod_symm _ hRHS_int,
    ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_neg]
  have hφs_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ φ (x, s)) := contDiff_slice_fst hφ.1 s
  have hφs_cs : HasCompactSupport (fun x ↦ φ (x, s)) := hasCompactSupport_slice_fst hφ.2.1 s
  have hns_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ‖u_ρ (x, s)‖ ^ 2) :=
    contDiff_slice_fst hnorm_sm s
  have huis_sm : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ u_ρ (x, s) j) :=
    fun j ↦ contDiff_slice_fst (hui_sm j) s
  have hfderiv_norm : ∀ (x : Vec3) (j : Fin 3),
      fderiv ℝ (fun y ↦ ‖u_ρ (y, s)‖ ^ 2) x (single j 1) =
        ∑ i : Fin 3, 2 * u_ρ (x, s) i * G_ρ i j (x, s) := fun x j ↦ by
    have heq : (fun y ↦ ‖u_ρ (y, s)‖ ^ 2) = fun y ↦ ∑ i : Fin 3, (u_ρ (y, s) i) ^ 2 :=
      funext fun y ↦ norm_sq_vec3 (u_ρ (y, s))
    rw [heq, fderiv_fun_sum fun i _ ↦ ((huis_sm i).pow 2).differentiable (by simp) x, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfd := ((huis_sm i).differentiable (by simp) x).hasFDerivAt.pow 2
    rw [hfd.fderiv, smul_apply, smul_eq_mul, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
      fderiv_mollified_vel_eq_mollified_velGrad hu2 hG2 hslice hG_slice ρ (x, s) i j]
  have hLHS_point : ∀ x : Vec3,
      2 * ((∑ i : Fin 3, ∑ j : Fin 3,
          (u_ρ (x, s) i * u_ρ (x, s) j) * G_ρ i j (x, s)) * φ (x, s)) =
        ∑ j : Fin 3, (u_ρ (x, s) j * φ (x, s)) *
          fderiv ℝ (fun y ↦ ‖u_ρ (y, s)‖ ^ 2) x (single j 1) := fun x ↦ by
    simp_rw [hfderiv_norm, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_j : ∀ j : Fin 3, Integrable
      (fun x : Vec3 ↦ (u_ρ (x, s) j * φ (x, s)) *
        fderiv ℝ (fun y ↦ ‖u_ρ (y, s)‖ ^ 2) x (single j 1)) volume := fun j ↦
    (((huis_sm j).continuous.mul hφs_sm.continuous).mul
      (contDiff_fderiv_apply hns_sm (single j 1)).continuous).integrable_of_hasCompactSupport
      (hφs_cs.mul_left.mul_right)
  have hint_j' : ∀ j : Fin 3, Integrable
      (fun x : Vec3 ↦ fderiv ℝ (fun y ↦ u_ρ (y, s) j * φ (y, s)) x (single j 1) *
        ‖u_ρ (x, s)‖ ^ 2) volume := fun j ↦
    ((contDiff_fderiv_apply ((huis_sm j).mul hφs_sm) (single j 1)).continuous.mul
      hns_sm.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_fderiv_apply hφs_cs.mul_left (single j 1)).mul_right)
  simp_rw [hLHS_point]
  rw [integral_finsetSum _ fun j _ ↦ hint_j j]
  have hibp_j : ∀ j : Fin 3,
      ∫ x : Vec3, (u_ρ (x, s) j * φ (x, s)) *
          fderiv ℝ (fun y ↦ ‖u_ρ (y, s)‖ ^ 2) x (single j 1) =
        -∫ x : Vec3, fderiv ℝ (fun y ↦ u_ρ (y, s) j * φ (y, s)) x (single j 1) *
          ‖u_ρ (x, s)‖ ^ 2 := fun j ↦
    integral_mul_fderiv_eq_neg_of_cs_left ((huis_sm j).mul hφs_sm) hns_sm hφs_cs.mul_left
      (single j 1)
  simp_rw [hibp_j, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun j _ ↦ hint_j' j, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  rw [inner_grad_eq_sum_fderiv, Finset.mul_sum]
  have hprod_j : ∀ j : Fin 3,
      fderiv ℝ (fun y ↦ u_ρ (y, s) j * φ (y, s)) x (single j 1) =
        fderiv ℝ (fun y ↦ u_ρ (y, s) j) x (single j 1) * φ (x, s) +
          u_ρ (x, s) j * fderiv ℝ (fun y ↦ φ (y, s)) x (single j 1) := fun j ↦ by
    rw [fderiv_fun_mul ((huis_sm j).differentiable (by simp) x)
      (hφs_sm.differentiable (by simp) x)]
    simp [mul_comm, add_comm]
  have hdiv0 : ∑ j : Fin 3, fderiv ℝ (fun y ↦ u_ρ (y, s) j) x (single j 1) = 0 := by
    have h := spatialDiv_mollified_vel_eq_zero hu2 hdiv ρ (x, s)
    rwa [spatialDiv_apply] at h
  have hfirst :
      (∑ j : Fin 3, fderiv ℝ (fun y ↦ u_ρ (y, s) j) x (single j 1) * φ (x, s) *
          ‖u_ρ (x, s)‖ ^ 2) = 0 := by
    simp_rw [mul_assoc, ← Finset.sum_mul, hdiv0, zero_mul]
  simp_rw [hprod_j, add_mul, Finset.sum_add_distrib]
  rw [hfirst, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end IncompressibleNavierStokes

end
