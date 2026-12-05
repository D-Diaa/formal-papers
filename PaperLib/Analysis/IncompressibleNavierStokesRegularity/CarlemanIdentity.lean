module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Smooth Parabolic Carleman Identities on Three-Dimensional Space-Time

This module establishes the master weighted $L^2$ Carleman inequality for the three-dimensional
forward heat operator $\partial_t - \Delta_x$ on compactly supported smooth functions:

1. **Global smooth scalar Carleman inequality** (`carleman_master_smooth_global`):
   for $u \in C_c^\infty(\mathbb{R}^3 \times \mathbb{R})$ and $\Phi, \mu \in
   C^\infty(\mathbb{R}^3 \times \mathbb{R})$, setting $g = e^\Phi u$ and
   $q = \|\nabla_x \Phi\|^2 + \partial_t \Phi$,
   $$
   \iint \bigl(4 \langle D^2_x \Phi \, \nabla_x g, \nabla_x g \rangle + 2 \mu \|\nabla_x g\|^2
   + P(\Phi, \mu) g^2\bigr)
   \le \iint e^{2\Phi} (\partial_t u - \Delta_x u)^2,
   $$
   where $P(\Phi, \mu) = q_t + 2 \nabla_x \Phi \cdot \nabla_x q - \Delta_x^2 \Phi - 2 \mu q
   - \mu^2 - \Delta_x \mu$.
2. **Localized scalar Carleman inequality** (`carleman_master_smooth`):
   same inequality when $\Phi, \mu \in C^\infty(U)$ on an open set $U \supseteq
   \mathrm{tsupport}(u)$.
3. **Vector-valued Carleman inequality** (`carleman_master_smooth_vec3`):
   converts the conjugated estimate back to $(u, \nabla_x u)$ for vector fields
   $u \in C_c^\infty(\mathbb{R}^3 \times \mathbb{R}; \mathbb{R}^3)$ via any continuous
   $0 \le \theta \le c_{\mathrm{grad}}$ on $U$.

## Main declarations

* `IncompressibleNavierStokes.stPd`, `IncompressibleNavierStokes.stLap`,
  `IncompressibleNavierStokes.stGradSq`, `IncompressibleNavierStokes.stHessQuad`,
  `IncompressibleNavierStokes.carlemanPot`
* `IncompressibleNavierStokes.carleman_master_smooth_global`
* `IncompressibleNavierStokes.carleman_master_smooth`
* `IncompressibleNavierStokes.carleman_master_smooth_vec3`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

/-! ### Coordinate partial derivatives on `Spacetime3` -/

/-- Spatial coordinate unit vector $(e_j, 0) \in \mathbb{R}^3 \times \mathbb{R}$. -/
def stBasisX (j : Fin 3) : Spacetime3 := (EuclideanSpace.single j 1, 0)

@[simp] lemma stBasisX_fst (j : Fin 3) : (stBasisX j).1 = EuclideanSpace.single j 1 := rfl

@[simp] lemma stBasisX_snd (j : Fin 3) : (stBasisX j).2 = 0 := rfl

lemma stBasisX_def (j : Fin 3) : stBasisX j = (EuclideanSpace.single j 1, 0) := rfl

/-- Temporal unit vector $(0, 1) \in \mathbb{R}^3 \times \mathbb{R}$. -/
def stBasisT : Spacetime3 := (0, 1)

@[simp] lemma stBasisT_fst : stBasisT.1 = 0 := rfl

@[simp] lemma stBasisT_snd : stBasisT.2 = 1 := rfl

lemma stBasisT_def : stBasisT = (0, 1) := rfl

/-- Directional Fréchet derivative of a scalar space-time function $f$ in direction $v$. -/
def stPd (v : Spacetime3) (f : Spacetime3 → ℝ) (z : Spacetime3) : ℝ :=
  fderiv ℝ f z v

lemma stPd_def (v : Spacetime3) (f : Spacetime3 → ℝ) (z : Spacetime3) :
    stPd v f z = fderiv ℝ f z v := rfl

/-- Coordinate spatial Laplacian $\sum_{j=0}^2 \partial_{x_j}^2 f$ on space-time. -/
def stLap (f : Spacetime3 → ℝ) (z : Spacetime3) : ℝ :=
  ∑ j : Fin 3, stPd (stBasisX j) (stPd (stBasisX j) f) z

lemma stLap_def (f : Spacetime3 → ℝ) (z : Spacetime3) :
    stLap f z = ∑ j : Fin 3, stPd (stBasisX j) (stPd (stBasisX j) f) z := rfl

/-- Coordinate spatial gradient squared norm $\sum_{j=0}^2 (\partial_{x_j} f)^2$. -/
def stGradSq (f : Spacetime3 → ℝ) (z : Spacetime3) : ℝ :=
  ∑ j : Fin 3, (stPd (stBasisX j) f z) ^ 2

lemma stGradSq_def (f : Spacetime3 → ℝ) (z : Spacetime3) :
    stGradSq f z = ∑ j : Fin 3, (stPd (stBasisX j) f z) ^ 2 := rfl

/-- Coordinate spatial Hessian quadratic form
$\sum_{i,j=0}^2 (\partial_{x_i}\partial_{x_j} \Phi)(\partial_{x_i} g)(\partial_{x_j} g)$. -/
def stHessQuad (Φ g : Spacetime3 → ℝ) (z : Spacetime3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    stPd (stBasisX i) (stPd (stBasisX j) Φ) z * stPd (stBasisX i) g z * stPd (stBasisX j) g z

private lemma hasCompactSupport_sq_real {f : Spacetime3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun z ↦ f z ^ 2) := by
  change HasCompactSupport ((fun x : ℝ ↦ x ^ 2) ∘ f)
  exact hf.comp_left (by simp)

private lemma hasCompactSupport_sum_fun {ι : Type*} (s : Finset ι) {f : ι → Spacetime3 → ℝ}
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun z ↦ ∑ i ∈ s, f i z) := by
  have h := HasCompactSupport.finset_sum hf
  convert h using 1
  ext z
  simp

private lemma integral_sum_fin3 {f : Fin 3 → Spacetime3 → ℝ}
    (hf : ∀ i : Fin 3, Integrable (f i) volume) :
    ∫ z, (∑ i : Fin 3, f i z) = ∑ i : Fin 3, ∫ z, f i z :=
  integral_finsetSum Finset.univ fun i _ ↦ hf i

private lemma int_add {f g : Spacetime3 → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) : Integrable (fun z ↦ f z + g z) volume := hf.add hg

private lemma int_sub {f g : Spacetime3 → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) : Integrable (fun z ↦ f z - g z) volume := hf.sub hg

private lemma int_neg {f : Spacetime3 → ℝ} (hf : Integrable f volume) :
    Integrable (fun z ↦ -f z) volume := hf.neg

private lemma int_cmul {f : Spacetime3 → ℝ} (c : ℝ) (hf : Integrable f volume) :
    Integrable (fun z ↦ c * f z) volume := hf.const_mul c

lemma stPd_zero (v : Spacetime3) : stPd v (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  ext z; simp [stPd]

lemma stLap_zero : stLap (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  ext z; simp [stLap, stPd_zero]

lemma stGradSq_zero : stGradSq (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  ext z; simp [stGradSq, stPd_zero]

lemma stPd_contDiff {n m : WithTop ℕ∞} {f : Spacetime3 → ℝ} (hf : ContDiff ℝ n f)
    (hmn : m + 1 ≤ n) (v : Spacetime3) : ContDiff ℝ m (stPd v f) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

lemma stPd_contDiff_top {f : Spacetime3 → ℝ} (hf : ContDiff ℝ ∞ f) (v : Spacetime3) :
    ContDiff ℝ ∞ (stPd v f) :=
  stPd_contDiff hf (by simp) v

lemma stLap_contDiff_top {f : Spacetime3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (stLap f) :=
  ContDiff.sum fun _ _ ↦ stPd_contDiff_top (stPd_contDiff_top hf _) _

lemma stGradSq_contDiff_top {f : Spacetime3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (stGradSq f) :=
  ContDiff.sum fun _ _ ↦ (stPd_contDiff_top hf _).pow 2

lemma stPd_hasCompactSupport {f : Spacetime3 → ℝ} (hf : HasCompactSupport f) (v : Spacetime3) :
    HasCompactSupport (stPd v f) :=
  hf.fderiv_apply (𝕜 := ℝ) v

lemma stLap_hasCompactSupport {f : Spacetime3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (stLap f) :=
  hasCompactSupport_sum_fun Finset.univ fun j _ ↦
    stPd_hasCompactSupport (stPd_hasCompactSupport hf (stBasisX j)) (stBasisX j)

lemma stPd_add {f g : Spacetime3 → ℝ} {z : Spacetime3} (v : Spacetime3)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    stPd v (fun w ↦ f w + g w) z = stPd v f z + stPd v g z := by
  simp [stPd, fderiv_fun_add hf hg]

lemma stPd_sub {f g : Spacetime3 → ℝ} {z : Spacetime3} (v : Spacetime3)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    stPd v (fun w ↦ f w - g w) z = stPd v f z - stPd v g z := by
  simp [stPd, fderiv_fun_sub hf hg]

lemma stPd_neg {f : Spacetime3 → ℝ} {z : Spacetime3} (v : Spacetime3) :
    stPd v (fun w ↦ -f w) z = -stPd v f z := by
  simp [stPd, fderiv_fun_neg]

lemma stPd_const_mul {f : Spacetime3 → ℝ} {z : Spacetime3} (v : Spacetime3) (c : ℝ)
    (hf : DifferentiableAt ℝ f z) :
    stPd v (fun w ↦ c * f w) z = c * stPd v f z := by
  simp [stPd, fderiv_const_mul hf]

lemma stPd_mul {f g : Spacetime3 → ℝ} {z : Spacetime3} (v : Spacetime3)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    stPd v (fun w ↦ f w * g w) z = stPd v f z * g z + f z * stPd v g z := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) z v = _
  rw [h]
  simp only [stPd, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma stPd_sq {f : Spacetime3 → ℝ} {z : Spacetime3} (v : Spacetime3)
    (hf : DifferentiableAt ℝ f z) :
    stPd v (fun w ↦ f w ^ 2) z = 2 * f z * stPd v f z := by
  have h : (fun w ↦ f w ^ 2) = fun w ↦ f w * f w := funext fun w ↦ sq (f w)
  rw [h, stPd_mul v hf hf]; ring

lemma stPd_exp {f : Spacetime3 → ℝ} {z : Spacetime3} (v : Spacetime3)
    (hf : DifferentiableAt ℝ f z) :
    stPd v (fun w ↦ Real.exp (f w)) z = Real.exp (f z) * stPd v f z := by
  have h := ((Real.hasDerivAt_exp (f z)).comp_hasFDerivAt z hf.hasFDerivAt).fderiv
  change fderiv ℝ (Real.exp ∘ f) z v = _
  rw [h]
  simp only [stPd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

lemma stPd_comm {f : Spacetime3 → ℝ} (hf : ContDiff ℝ 2 f) (v w z : Spacetime3) :
    stPd v (stPd w f) z = stPd w (stPd v f) z := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have h1 : stPd v (stPd w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
    change fderiv ℝ (fun y ↦ fderiv ℝ f y w) z v = _
    rw [fderiv_clm_apply hf1 (differentiableAt_const w)]
    simp
  have h2 : stPd w (stPd v f) z = fderiv ℝ (fderiv ℝ f) z w v := by
    change fderiv ℝ (fun y ↦ fderiv ℝ f y v) z w = _
    rw [fderiv_clm_apply hf1 (differentiableAt_const v)]
    simp
  rw [h1, h2]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

lemma stPd_eventuallyEq {f g : Spacetime3 → ℝ} {z : Spacetime3} (v : Spacetime3)
    (h : f =ᶠ[𝓝 z] g) : stPd v f =ᶠ[𝓝 z] stPd v g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hy ↦ congrArg (fun L ↦ L v) hy

lemma stPd_congr_nhds {f g : Spacetime3 → ℝ} {z : Spacetime3} (v : Spacetime3)
    (h : f =ᶠ[𝓝 z] g) : stPd v f z = stPd v g z :=
  (stPd_eventuallyEq v h).eq_of_nhds

lemma stLap_eventuallyEq {f g : Spacetime3 → ℝ} {z : Spacetime3}
    (h : f =ᶠ[𝓝 z] g) : stLap f =ᶠ[𝓝 z] stLap g := by
  have hj : ∀ j : Fin 3,
      stPd (stBasisX j) (stPd (stBasisX j) f) =ᶠ[𝓝 z]
        stPd (stBasisX j) (stPd (stBasisX j) g) := fun j ↦
    stPd_eventuallyEq (stBasisX j) (stPd_eventuallyEq (stBasisX j) h)
  filter_upwards [hj 0, hj 1, hj 2] with w h0 h1 h2
  simp only [stLap, Fin.sum_univ_three, h0, h1, h2]

lemma stGradSq_eventuallyEq {f g : Spacetime3 → ℝ} {z : Spacetime3}
    (h : f =ᶠ[𝓝 z] g) : stGradSq f =ᶠ[𝓝 z] stGradSq g := by
  have hj : ∀ j : Fin 3, stPd (stBasisX j) f =ᶠ[𝓝 z] stPd (stBasisX j) g := fun j ↦
    stPd_eventuallyEq (stBasisX j) h
  filter_upwards [hj 0, hj 1, hj 2] with w h0 h1 h2
  simp only [stGradSq, Fin.sum_univ_three, h0, h1, h2]

lemma stPd_zero_of_notMem_tsupport {f : Spacetime3 → ℝ} {z : Spacetime3} (v : Spacetime3)
    (hz : z ∉ tsupport f) : stPd v f z = 0 := by
  have h0 : f =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hz
  rw [stPd_congr_nhds v h0, stPd_zero]

lemma integral_stPd_eq_zero {f : Spacetime3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (v : Spacetime3) :
    ∫ z, stPd v f z = 0 := by
  rw [Measure.volume_eq_prod]
  exact @TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport Spacetime3 ℝ _ _ _ _ _ _ _
    ((volume : Measure Vec3).prod (volume : Measure ℝ))
    (Measure.prod.instIsAddHaarMeasure volume volume) f hf hfc v

lemma integral_mul_stPd_eq_neg {f g : Spacetime3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport f ∨ HasCompactSupport g) (v : Spacetime3) :
    ∫ z, f z * stPd v g z = -∫ z, stPd v f z * g z := by
  have hfgc : HasCompactSupport (fun z ↦ f z * g z) :=
    hsupp.elim (fun h ↦ h.mul_right) (fun h ↦ h.mul_left)
  have h1 : Integrable (fun z ↦ stPd v f z * g z) volume :=
    ((stPd_contDiff hf (m := 0) (by norm_num) v).continuous.mul
      hg.continuous).integrable_of_hasCompactSupport
        (hsupp.elim (fun h ↦ (stPd_hasCompactSupport h v).mul_right) (fun h ↦ h.mul_left))
  have h2 : Integrable (fun z ↦ f z * stPd v g z) volume :=
    (hf.continuous.mul
      (stPd_contDiff hg (m := 0) (by norm_num) v).continuous).integrable_of_hasCompactSupport
        (hsupp.elim (fun h ↦ h.mul_right) (fun h ↦ (stPd_hasCompactSupport h v).mul_left))
  have h0 : ∫ z, stPd v (fun w ↦ f w * g w) z = 0 :=
    integral_stPd_eq_zero (hf.mul hg) hfgc v
  have hrew : (fun z ↦ stPd v (fun w ↦ f w * g w) z) =
      fun z ↦ stPd v f z * g z + f z * stPd v g z := funext fun z ↦
    stPd_mul v (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)
  rw [hrew, integral_add h1 h2] at h0
  linarith

/-! ### Link between `stPd`, `stLap`, `deriv`, `gradient`, and `Δ` -/

lemma stPd_eT_eq_deriv {f : Spacetime3 → ℝ} {z : Spacetime3} (hf : DifferentiableAt ℝ f z) :
    stPd stBasisT f z = deriv (fun s ↦ f (z.1, s)) z.2 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (z.1, s)) stBasisT z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt z.2 h1).deriv.symm

lemma stPd_eX_eq_fderiv_slice {f : Spacetime3 → ℝ} {z : Spacetime3}
    (hf : DifferentiableAt ℝ f z) (j : Fin 3) :
    stPd (stBasisX j) f z = fderiv ℝ (fun y ↦ f (y, z.2)) z.1 (EuclideanSpace.single j 1) := by
  have h1 : HasFDerivAt (fun y : Vec3 ↦ (y, z.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  exact congrArg (fun L ↦ L (EuclideanSpace.single j 1)) (hf.hasFDerivAt.comp z.1 h1).fderiv.symm

lemma stPd_eX_eq_gradient {f : Spacetime3 → ℝ} {z : Spacetime3} (hf : DifferentiableAt ℝ f z)
    (j : Fin 3) :
    stPd (stBasisX j) f z = ∇ (fun y ↦ f (y, z.2)) z.1 j := by
  rw [stPd_eX_eq_fderiv_slice hf j]
  have hdiff : DifferentiableAt ℝ (fun y ↦ f (y, z.2)) z.1 :=
    hf.comp z.1 ((differentiableAt_id).prodMk (differentiableAt_const z.2))
  have hg := hdiff.hasGradientAt.hasFDerivAt.fderiv
  rw [hg, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
  simp

lemma stGradSq_eq_norm_gradient_sq {f : Spacetime3 → ℝ} {z : Spacetime3}
    (hf : DifferentiableAt ℝ f z) :
    stGradSq f z = ‖∇ (fun y ↦ f (y, z.2)) z.1‖ ^ 2 := by
  rw [stGradSq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stPd_eX_eq_gradient hf j, Real.norm_eq_abs, sq_abs]

lemma stLap_eq_laplacian_slice {f : Spacetime3 → ℝ} (hf : ContDiff ℝ 2 f) (z : Spacetime3) :
    stLap f z = Δ (fun y ↦ f (y, z.2)) z.1 := by
  have hslice : ContDiff ℝ 2 (fun y : Vec3 ↦ f (y, z.2)) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
    ((hslice.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z.1)
  rw [hlap, stLap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbj : EuclideanSpace.basisFun (Fin 3) ℝ j = EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [EuclideanSpace.basisFun_apply]
  rw [hbj]
  have hf1 : DifferentiableAt ℝ (stPd (stBasisX j) f) z :=
    (stPd_contDiff hf (m := 1) (by norm_num) (stBasisX j)).differentiable one_ne_zero z
  rw [stPd_eX_eq_fderiv_slice hf1 j]
  have hfun : (fun y : Vec3 ↦ stPd (stBasisX j) f (y, z.2)) =
      fun y : Vec3 ↦ fderiv ℝ (fun x ↦ f (x, z.2)) y (EuclideanSpace.single j 1) :=
    funext fun y ↦ stPd_eX_eq_fderiv_slice (hf.differentiable (by norm_num) (y, z.2)) j
  rw [hfun]

/-! ### Global smooth master Carleman identity -/

private lemma carleman_term1 {g : Spacetime3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    2 * ∫ z, (-stLap g z) * stPd stBasisT g z = 0 := by
  have h1 : (fun z ↦ (-stLap g z) * stPd stBasisT g z) =
      fun z ↦ ∑ j : Fin 3,
        -(stPd (stBasisX j) (stPd (stBasisX j) g) z * stPd stBasisT g z) := by
    ext z; simp only [stLap, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  have hint : ∀ j : Fin 3,
      Integrable (fun z ↦ -(stPd (stBasisX j) (stPd (stBasisX j) g) z * stPd stBasisT g z))
        volume := fun j ↦
    (((stPd_contDiff_top (stPd_contDiff_top hg (stBasisX j)) (stBasisX j)).continuous.mul
      (stPd_contDiff_top hg stBasisT).continuous).neg).integrable_of_hasCompactSupport
        ((stPd_hasCompactSupport hgc stBasisT).mul_left.neg)
  rw [h1, integral_sum_fin3 hint]
  suffices ∀ j : Fin 3,
      ∫ z, -(stPd (stBasisX j) (stPd (stBasisX j) g) z * stPd stBasisT g z) = 0 by
    simp [this]
  intro j
  rw [integral_neg]
  have hibp := integral_mul_stPd_eq_neg (stPd_contDiff_top hg stBasisT |>.of_le (by simp))
    (stPd_contDiff_top hg (stBasisX j) |>.of_le (by simp))
    (Or.inl (stPd_hasCompactSupport hgc stBasisT)) (stBasisX j)
  have hcomm : (fun z ↦ stPd (stBasisX j) (stPd stBasisT g) z * stPd (stBasisX j) g z) =
      fun z ↦ (1 / 2 : ℝ) * stPd stBasisT (fun w ↦ stPd (stBasisX j) g w ^ 2) z := by
    ext z
    rw [stPd_comm (hg.of_le (by simp)) (stBasisX j) stBasisT z,
      stPd_sq stBasisT ((stPd_contDiff_top hg (stBasisX j)).differentiable (by simp) z)]
    ring
  have hzero : ∫ z, stPd (stBasisX j) (stPd stBasisT g) z * stPd (stBasisX j) g z = 0 := by
    rw [hcomm, integral_const_mul,
      integral_stPd_eq_zero (((stPd_contDiff_top hg (stBasisX j)).pow 2).of_le (by simp))
        (hasCompactSupport_sq_real (stPd_hasCompactSupport hgc (stBasisX j))) stBasisT, mul_zero]
  have hswap : ∫ z, stPd (stBasisX j) (stPd (stBasisX j) g) z * stPd stBasisT g z =
      ∫ z, stPd stBasisT g z * stPd (stBasisX j) (stPd (stBasisX j) g) z := by
    congr 1; ext z; ring
  rw [hswap, hibp, hzero, neg_zero, neg_zero]

private lemma carleman_term2 {q g : Spacetime3 → ℝ} (hq : ContDiff ℝ ∞ q)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    2 * ∫ z, (-q z * g z) * stPd stBasisT g z = ∫ z, stPd stBasisT q z * g z ^ 2 := by
  have hrew : (fun z ↦ (-q z * g z) * stPd stBasisT g z) =
      fun z ↦ (-1 / 2 : ℝ) * (q z * stPd stBasisT (fun w ↦ g w ^ 2) z) := by
    ext z; rw [stPd_sq stBasisT (hg.differentiable (by simp) z)]; ring
  rw [hrew, integral_const_mul,
    integral_mul_stPd_eq_neg (hq.of_le (by simp)) ((hg.pow 2).of_le (by simp))
      (Or.inr (hasCompactSupport_sq_real hgc)) stBasisT]
  ring

private lemma carleman_term3a_step {Φ g : Spacetime3 → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (i j : Fin 3) :
    ∫ z, stPd (stBasisX i) (stPd (stBasisX i) g) z *
        (stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) =
      -(∫ z, stPd (stBasisX i) (stPd (stBasisX j) Φ) z * stPd (stBasisX i) g z *
          stPd (stBasisX j) g z) +
        (1 / 2 : ℝ) * (∫ z, stPd (stBasisX j) (stPd (stBasisX j) Φ) z *
          (stPd (stBasisX i) g z) ^ 2) := by
  have h1 := integral_mul_stPd_eq_neg
    (((stPd_contDiff_top hΦ (stBasisX j)).mul (stPd_contDiff_top hg (stBasisX j))).of_le (by simp))
    ((stPd_contDiff_top hg (stBasisX i)).of_le (by simp))
    (Or.inr (stPd_hasCompactSupport hgc (stBasisX i))) (stBasisX i)
  have hswap : ∫ z, stPd (stBasisX i) (stPd (stBasisX i) g) z *
        (stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) =
      ∫ z, (stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) *
        stPd (stBasisX i) (stPd (stBasisX i) g) z := by
    congr 1; ext z; ring
  rw [hswap, h1]
  have hleib : (fun z ↦ stPd (stBasisX i)
        (fun w ↦ stPd (stBasisX j) Φ w * stPd (stBasisX j) g w) z * stPd (stBasisX i) g z) =
      fun z ↦ stPd (stBasisX i) (stPd (stBasisX j) Φ) z * stPd (stBasisX i) g z *
          stPd (stBasisX j) g z +
        (1 / 2 : ℝ) * (stPd (stBasisX j) Φ z *
          stPd (stBasisX j) (fun w ↦ (stPd (stBasisX i) g w) ^ 2) z) := by
    ext z
    rw [stPd_mul (stBasisX i) ((stPd_contDiff_top hΦ (stBasisX j)).differentiable (by simp) z)
        ((stPd_contDiff_top hg (stBasisX j)).differentiable (by simp) z),
      stPd_comm (hg.of_le (by simp)) (stBasisX i) (stBasisX j) z,
      stPd_sq (stBasisX j) ((stPd_contDiff_top hg (stBasisX i)).differentiable (by simp) z)]
    ring
  have hintA : Integrable (fun z ↦ stPd (stBasisX i) (stPd (stBasisX j) Φ) z *
      stPd (stBasisX i) g z * stPd (stBasisX j) g z) volume :=
    (((stPd_contDiff_top (stPd_contDiff_top hΦ (stBasisX j)) (stBasisX i)).continuous.mul
      (stPd_contDiff_top hg (stBasisX i)).continuous).mul
      (stPd_contDiff_top hg (stBasisX j)).continuous).integrable_of_hasCompactSupport
        ((stPd_hasCompactSupport hgc (stBasisX j)).mul_left)
  have hintB : Integrable (fun z ↦ (1 / 2 : ℝ) * (stPd (stBasisX j) Φ z *
      stPd (stBasisX j) (fun w ↦ (stPd (stBasisX i) g w) ^ 2) z)) volume :=
    (continuous_const.mul ((stPd_contDiff_top hΦ (stBasisX j)).continuous.mul
      (stPd_contDiff_top ((stPd_contDiff_top hg (stBasisX i)).pow 2)
        (stBasisX j)).continuous)).integrable_of_hasCompactSupport
        (((stPd_hasCompactSupport (hasCompactSupport_sq_real
          (stPd_hasCompactSupport hgc (stBasisX i))) (stBasisX j)).mul_left).mul_left)
  rw [hleib, integral_add hintA hintB, integral_const_mul,
    integral_mul_stPd_eq_neg ((stPd_contDiff_top hΦ (stBasisX j)).of_le (by simp))
      (((stPd_contDiff_top hg (stBasisX i)).pow 2).of_le (by simp))
      (Or.inr (hasCompactSupport_sq_real (stPd_hasCompactSupport hgc (stBasisX i)))) (stBasisX j)]
  ring

private lemma carleman_term3a {Φ g : Spacetime3 → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    2 * ∫ z, (-stLap g z) * (2 * ∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) =
      4 * (∫ z, stHessQuad Φ g z) - 2 * (∫ z, stLap Φ z * stGradSq g z) := by
  have hexp : (fun z ↦ (-stLap g z) * (2 * ∑ j : Fin 3, stPd (stBasisX j) Φ z *
        stPd (stBasisX j) g z)) =
      fun z ↦ -2 * ∑ i : Fin 3, ∑ j : Fin 3,
        stPd (stBasisX i) (stPd (stBasisX i) g) z *
          (stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) := by
    ext z; simp only [stLap, Fin.sum_univ_three]; ring
  have hint_ij : ∀ i j : Fin 3,
      Integrable (fun z ↦ stPd (stBasisX i) (stPd (stBasisX i) g) z *
        (stPd (stBasisX j) Φ z * stPd (stBasisX j) g z)) volume := fun i j ↦
    ((stPd_contDiff_top (stPd_contDiff_top hg (stBasisX i)) (stBasisX i)).continuous.mul
      ((stPd_contDiff_top hΦ (stBasisX j)).continuous.mul
        (stPd_contDiff_top hg (stBasisX j)).continuous)).integrable_of_hasCompactSupport
          ((stPd_hasCompactSupport (stPd_hasCompactSupport hgc (stBasisX i))
            (stBasisX i)).mul_right)
  have hint_i : ∀ i : Fin 3,
      Integrable (fun z ↦ ∑ j : Fin 3, stPd (stBasisX i) (stPd (stBasisX i) g) z *
        (stPd (stBasisX j) Φ z * stPd (stBasisX j) g z)) volume := fun i ↦
    (ContDiff.sum fun j _ ↦
      (stPd_contDiff_top (stPd_contDiff_top hg (stBasisX i)) (stBasisX i)).mul
        ((stPd_contDiff_top hΦ (stBasisX j)).mul
          (stPd_contDiff_top hg (stBasisX j)))).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_sum_fun Finset.univ fun j _ ↦
              (stPd_hasCompactSupport (stPd_hasCompactSupport hgc (stBasisX i))
                (stBasisX i)).mul_right)
  rw [hexp, integral_const_mul, integral_sum_fin3 hint_i]
  have hsum_j : ∀ i : Fin 3, ∫ z, ∑ j : Fin 3, stPd (stBasisX i) (stPd (stBasisX i) g) z *
        (stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) =
      ∑ j : Fin 3, (-(∫ z, stPd (stBasisX i) (stPd (stBasisX j) Φ) z *
          stPd (stBasisX i) g z * stPd (stBasisX j) g z) +
        (1 / 2 : ℝ) * (∫ z, stPd (stBasisX j) (stPd (stBasisX j) Φ) z *
          (stPd (stBasisX i) g z) ^ 2)) := fun i ↦ by
    rw [integral_sum_fin3 (hint_ij i)]
    exact Finset.sum_congr rfl fun j _ ↦ carleman_term3a_step hΦ hg hgc i j
  simp_rw [hsum_j, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hhess : ∫ z, stHessQuad Φ g z =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ z, stPd (stBasisX i) (stPd (stBasisX j) Φ) z *
        stPd (stBasisX i) g z * stPd (stBasisX j) g z := by
    have h1 : ∀ i j : Fin 3, Integrable (fun z ↦ stPd (stBasisX i) (stPd (stBasisX j) Φ) z *
        stPd (stBasisX i) g z * stPd (stBasisX j) g z) volume := fun i j ↦
      (((stPd_contDiff_top (stPd_contDiff_top hΦ (stBasisX j)) (stBasisX i)).continuous.mul
        (stPd_contDiff_top hg (stBasisX i)).continuous).mul
        (stPd_contDiff_top hg (stBasisX j)).continuous).integrable_of_hasCompactSupport
          ((stPd_hasCompactSupport hgc (stBasisX j)).mul_left)
    have h2 : ∀ i : Fin 3, Integrable (fun z ↦ ∑ j : Fin 3,
        stPd (stBasisX i) (stPd (stBasisX j) Φ) z * stPd (stBasisX i) g z *
          stPd (stBasisX j) g z) volume := fun i ↦
      (ContDiff.sum fun j _ ↦
        ((stPd_contDiff_top (stPd_contDiff_top hΦ (stBasisX j)) (stBasisX i)).mul
          (stPd_contDiff_top hg (stBasisX i))).mul
          (stPd_contDiff_top hg (stBasisX j))).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_sum_fun Finset.univ fun j _ ↦
              (stPd_hasCompactSupport hgc (stBasisX j)).mul_left)
    simp only [stHessQuad]
    rw [integral_sum_fin3 h2]
    exact Finset.sum_congr rfl fun i _ ↦ integral_sum_fin3 (h1 i)
  have hlapgrad : ∫ z, stLap Φ z * stGradSq g z =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ z, stPd (stBasisX j) (stPd (stBasisX j) Φ) z *
        (stPd (stBasisX i) g z) ^ 2 := by
    have hrew2 : (fun z ↦ stLap Φ z * stGradSq g z) =
        fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          stPd (stBasisX j) (stPd (stBasisX j) Φ) z * (stPd (stBasisX i) g z) ^ 2 := by
      ext z; simp only [stLap, stGradSq, Finset.sum_mul, Finset.mul_sum]
    have h1 : ∀ i j : Fin 3, Integrable (fun z ↦ stPd (stBasisX j) (stPd (stBasisX j) Φ) z *
        (stPd (stBasisX i) g z) ^ 2) volume := fun i j ↦
      ((stPd_contDiff_top (stPd_contDiff_top hΦ (stBasisX j)) (stBasisX j)).continuous.mul
        ((stPd_contDiff_top hg (stBasisX i)).pow 2).continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_sq_real (stPd_hasCompactSupport hgc (stBasisX i))).mul_left)
    have h2 : ∀ i : Fin 3, Integrable (fun z ↦ ∑ j : Fin 3,
        stPd (stBasisX j) (stPd (stBasisX j) Φ) z * (stPd (stBasisX i) g z) ^ 2) volume :=
      fun i ↦
        (ContDiff.sum fun j _ ↦
          (stPd_contDiff_top (stPd_contDiff_top hΦ (stBasisX j)) (stBasisX j)).mul
            ((stPd_contDiff_top hg (stBasisX i)).pow 2)).continuous.integrable_of_hasCompactSupport
              (hasCompactSupport_sum_fun Finset.univ fun j _ ↦
                (hasCompactSupport_sq_real (stPd_hasCompactSupport hgc (stBasisX i))).mul_left)
    rw [hrew2, integral_sum_fin3 h2]
    exact Finset.sum_congr rfl fun i _ ↦ integral_sum_fin3 (h1 i)
  rw [hhess, hlapgrad]; ring

private lemma carleman_mul_lap_identity {h g : Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    2 * ∫ z, (-stLap g z) * (h z * g z) =
      2 * (∫ z, h z * stGradSq g z) - (∫ z, stLap h z * g z ^ 2) := by
  have hstep : ∀ i : Fin 3,
      ∫ z, -(stPd (stBasisX i) (stPd (stBasisX i) g) z * (h z * g z)) =
        (∫ z, h z * (stPd (stBasisX i) g z) ^ 2) -
          (1 / 2 : ℝ) * (∫ z, stPd (stBasisX i) (stPd (stBasisX i) h) z * g z ^ 2) :=
    fun i ↦ by
      rw [integral_neg]
      have h1 := integral_mul_stPd_eq_neg ((hh.mul hg).of_le (by simp))
        ((stPd_contDiff_top hg (stBasisX i)).of_le (by simp)) (Or.inl hgc.mul_left) (stBasisX i)
      have hswap : ∫ z, stPd (stBasisX i) (stPd (stBasisX i) g) z * (h z * g z) =
          ∫ z, (h z * g z) * stPd (stBasisX i) (stPd (stBasisX i) g) z := by
        congr 1; ext z; ring
      rw [hswap, h1, neg_neg]
      have hleib : (fun z ↦ stPd (stBasisX i) (fun w ↦ h w * g w) z * stPd (stBasisX i) g z) =
          fun z ↦ h z * (stPd (stBasisX i) g z) ^ 2 +
            (1 / 2 : ℝ) * (stPd (stBasisX i) h z * stPd (stBasisX i) (fun w ↦ g w ^ 2) z) := by
        ext z
        rw [stPd_mul (stBasisX i) (hh.differentiable (by simp) z) (hg.differentiable (by simp) z),
          stPd_sq (stBasisX i) (hg.differentiable (by simp) z)]
        ring
      have hint1 : Integrable (fun z ↦ h z * (stPd (stBasisX i) g z) ^ 2) volume :=
        (hh.continuous.mul
          ((stPd_contDiff_top hg (stBasisX i)).pow 2).continuous).integrable_of_hasCompactSupport
            ((hasCompactSupport_sq_real (stPd_hasCompactSupport hgc (stBasisX i))).mul_left)
      have hint2 : Integrable (fun z ↦ (1 / 2 : ℝ) * (stPd (stBasisX i) h z *
          stPd (stBasisX i) (fun w ↦ g w ^ 2) z)) volume :=
        (continuous_const.mul ((stPd_contDiff_top hh (stBasisX i)).continuous.mul
          (stPd_contDiff_top (hg.pow 2) (stBasisX i)).continuous)).integrable_of_hasCompactSupport
            (((stPd_hasCompactSupport (hasCompactSupport_sq_real hgc)
              (stBasisX i)).mul_left).mul_left)
      rw [hleib, integral_add hint1 hint2, integral_const_mul,
        integral_mul_stPd_eq_neg ((stPd_contDiff_top hh (stBasisX i)).of_le (by simp))
          ((hg.pow 2).of_le (by simp)) (Or.inr (hasCompactSupport_sq_real hgc)) (stBasisX i)]
      ring
  have hrew : (fun z ↦ (-stLap g z) * (h z * g z)) =
      fun z ↦ ∑ i : Fin 3, -(stPd (stBasisX i) (stPd (stBasisX i) g) z * (h z * g z)) := by
    ext z; simp only [stLap, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  have hint_main : ∀ i : Fin 3,
      Integrable (fun z ↦ -(stPd (stBasisX i) (stPd (stBasisX i) g) z * (h z * g z))) volume :=
    fun i ↦
      (((stPd_contDiff_top (stPd_contDiff_top hg (stBasisX i)) (stBasisX i)).continuous.mul
        (hh.continuous.mul hg.continuous)).neg).integrable_of_hasCompactSupport
          ((hgc.mul_left).mul_left.neg)
  rw [hrew, integral_sum_fin3 hint_main]
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hgrad : ∫ z, h z * stGradSq g z =
      ∑ i : Fin 3, ∫ z, h z * (stPd (stBasisX i) g z) ^ 2 := by
    have hr : (fun z ↦ h z * stGradSq g z) =
        fun z ↦ ∑ i : Fin 3, h z * (stPd (stBasisX i) g z) ^ 2 := by
      ext z; simp only [stGradSq, Finset.mul_sum]
    have hi : ∀ i : Fin 3, Integrable (fun z ↦ h z * (stPd (stBasisX i) g z) ^ 2) volume :=
      fun i ↦
        (hh.continuous.mul
          ((stPd_contDiff_top hg (stBasisX i)).pow 2).continuous).integrable_of_hasCompactSupport
            ((hasCompactSupport_sq_real (stPd_hasCompactSupport hgc (stBasisX i))).mul_left)
    rw [hr, integral_sum_fin3 hi]
  have hlap : ∫ z, stLap h z * g z ^ 2 =
      ∑ i : Fin 3, ∫ z, stPd (stBasisX i) (stPd (stBasisX i) h) z * g z ^ 2 := by
    have hr : (fun z ↦ stLap h z * g z ^ 2) =
        fun z ↦ ∑ i : Fin 3, stPd (stBasisX i) (stPd (stBasisX i) h) z * g z ^ 2 := by
      ext z; simp only [stLap, Finset.sum_mul]
    have hi : ∀ i : Fin 3,
        Integrable (fun z ↦ stPd (stBasisX i) (stPd (stBasisX i) h) z * g z ^ 2) volume :=
      fun i ↦
        ((stPd_contDiff_top (stPd_contDiff_top hh (stBasisX i)) (stBasisX i)).continuous.mul
          (hg.pow 2).continuous).integrable_of_hasCompactSupport
            ((hasCompactSupport_sq_real hgc).mul_left)
    rw [hr, integral_sum_fin3 hi]
  rw [hgrad, hlap]; ring

private lemma carleman_term4 {Φ q g : Spacetime3 → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hq : ContDiff ℝ ∞ q) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    2 * ∫ z, (-q z * g z) *
        (2 * (∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) + stLap Φ z * g z) =
      2 * ∫ z, (∑ j : Fin 3, stPd (stBasisX j) q z * stPd (stBasisX j) Φ z) * g z ^ 2 := by
  have hstep : ∀ j : Fin 3,
      ∫ z, q z * stPd (stBasisX j) Φ z * stPd (stBasisX j) (fun w ↦ g w ^ 2) z =
        -∫ z, (stPd (stBasisX j) q z * stPd (stBasisX j) Φ z +
            q z * stPd (stBasisX j) (stPd (stBasisX j) Φ) z) * g z ^ 2 := fun j ↦ by
    rw [integral_mul_stPd_eq_neg ((hq.mul (stPd_contDiff_top hΦ (stBasisX j))).of_le (by simp))
      ((hg.pow 2).of_le (by simp)) (Or.inr (hasCompactSupport_sq_real hgc)) (stBasisX j)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [stPd_mul (stBasisX j) (hq.differentiable (by simp) z)
      ((stPd_contDiff_top hΦ (stBasisX j)).differentiable (by simp) z)]
  have hrew : (fun z ↦ (-q z * g z) *
        (2 * (∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) + stLap Φ z * g z)) =
      fun z ↦ -(∑ j : Fin 3, q z * stPd (stBasisX j) Φ z *
          stPd (stBasisX j) (fun w ↦ g w ^ 2) z) - q z * stLap Φ z * g z ^ 2 := by
    ext z
    have hsq : ∀ j : Fin 3, stPd (stBasisX j) (fun w ↦ g w ^ 2) z =
        2 * g z * stPd (stBasisX j) g z := fun j ↦
      stPd_sq (stBasisX j) (hg.differentiable (by simp) z)
    simp_rw [hsq]
    have hmul : (-q z * g z) * (2 * ∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) =
        -(∑ j : Fin 3, q z * stPd (stBasisX j) Φ z * (2 * g z * stPd (stBasisX j) g z)) := by
      rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linear_combination hmul
  have hintA_j : ∀ j : Fin 3, Integrable (fun z ↦ q z * stPd (stBasisX j) Φ z *
      stPd (stBasisX j) (fun w ↦ g w ^ 2) z) volume := fun j ↦
    ((hq.continuous.mul (stPd_contDiff_top hΦ (stBasisX j)).continuous).mul
      (stPd_contDiff_top (hg.pow 2) (stBasisX j)).continuous).integrable_of_hasCompactSupport
        ((stPd_hasCompactSupport (hasCompactSupport_sq_real hgc) (stBasisX j)).mul_left)
  have hintA : Integrable (fun z ↦ ∑ j : Fin 3, q z * stPd (stBasisX j) Φ z *
      stPd (stBasisX j) (fun w ↦ g w ^ 2) z) volume :=
    (ContDiff.sum fun j _ ↦
      (hq.mul (stPd_contDiff_top hΦ (stBasisX j))).mul
        (stPd_contDiff_top (hg.pow 2) (stBasisX j))).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_sum_fun Finset.univ fun j _ ↦
            (stPd_hasCompactSupport (hasCompactSupport_sq_real hgc) (stBasisX j)).mul_left)
  have hintB : Integrable (fun z ↦ q z * stLap Φ z * g z ^ 2) volume :=
    ((hq.continuous.mul (stLap_contDiff_top hΦ).continuous).mul
      (hg.pow 2).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_sq_real hgc).mul_left)
  rw [hrew, integral_sub (int_neg hintA) hintB, integral_neg, integral_sum_fin3 hintA_j]
  simp_rw [hstep, Finset.sum_neg_distrib, neg_neg]
  have hsum : ∑ j : Fin 3, ∫ z, (stPd (stBasisX j) q z * stPd (stBasisX j) Φ z +
        q z * stPd (stBasisX j) (stPd (stBasisX j) Φ) z) * g z ^ 2 =
      (∫ z, (∑ j : Fin 3, stPd (stBasisX j) q z * stPd (stBasisX j) Φ z) * g z ^ 2) +
        (∫ z, q z * stLap Φ z * g z ^ 2) := by
    have hi : ∀ j : Fin 3, Integrable (fun z ↦
        (stPd (stBasisX j) q z * stPd (stBasisX j) Φ z +
          q z * stPd (stBasisX j) (stPd (stBasisX j) Φ) z) * g z ^ 2) volume := fun j ↦
      ((((stPd_contDiff_top hq (stBasisX j)).continuous.mul
          (stPd_contDiff_top hΦ (stBasisX j)).continuous).add
        (hq.continuous.mul
          (stPd_contDiff_top (stPd_contDiff_top hΦ (stBasisX j))
            (stBasisX j)).continuous)).mul
        (hg.pow 2).continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_sq_real hgc).mul_left)
    have hqφ : Integrable (fun z ↦
        (∑ j : Fin 3, stPd (stBasisX j) q z * stPd (stBasisX j) Φ z) * g z ^ 2) volume :=
      (((ContDiff.sum fun j _ ↦
          (stPd_contDiff_top hq (stBasisX j)).mul
            (stPd_contDiff_top hΦ (stBasisX j))).continuous).mul
        (hg.pow 2).continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_sq_real hgc).mul_left)
    rw [← integral_sum_fin3 hi, ← integral_add hqφ hintB]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [stLap, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [hsum]; ring

/-- The Carleman potential coefficient
$P(\Phi, \mu) = q_t + 2 \nabla_x \Phi \cdot \nabla_x q - \Delta_x^2 \Phi - 2 \mu q - \mu^2 -
\Delta_x \mu$, where $q = \|\nabla_x \Phi\|^2 + \partial_t \Phi$. -/
def carlemanPot (Φ μ : Spacetime3 → ℝ) (z : Spacetime3) : ℝ :=
  let q : Spacetime3 → ℝ := fun w ↦ stGradSq Φ w + stPd stBasisT Φ w
  stPd stBasisT q z + 2 * (∑ j : Fin 3, stPd (stBasisX j) q z * stPd (stBasisX j) Φ z) -
    stLap (stLap Φ) z - 2 * μ z * q z - μ z ^ 2 - stLap μ z

lemma carlemanPot_def (Φ μ : Spacetime3 → ℝ) (z : Spacetime3) :
    carlemanPot Φ μ z =
      let q : Spacetime3 → ℝ := fun w ↦ stGradSq Φ w + stPd stBasisT Φ w
      stPd stBasisT q z + 2 * (∑ j : Fin 3, stPd (stBasisX j) q z * stPd (stBasisX j) Φ z) -
        stLap (stLap Φ) z - 2 * μ z * q z - μ z ^ 2 - stLap μ z := rfl

lemma carlemanPot_congr_nhds {Φ₁ Φ₂ μ₁ μ₂ : Spacetime3 → ℝ} {z : Spacetime3}
    (hΦ : Φ₁ =ᶠ[𝓝 z] Φ₂) (hμ : μ₁ =ᶠ[𝓝 z] μ₂) :
    carlemanPot Φ₁ μ₁ z = carlemanPot Φ₂ μ₂ z := by
  have hq : (fun w ↦ stGradSq Φ₁ w + stPd stBasisT Φ₁ w) =ᶠ[𝓝 z]
      fun w ↦ stGradSq Φ₂ w + stPd stBasisT Φ₂ w :=
    (stGradSq_eventuallyEq hΦ).add (stPd_eventuallyEq stBasisT hΦ)
  have hqt : stPd stBasisT (fun w ↦ stGradSq Φ₁ w + stPd stBasisT Φ₁ w) z =
      stPd stBasisT (fun w ↦ stGradSq Φ₂ w + stPd stBasisT Φ₂ w) z :=
    stPd_congr_nhds stBasisT hq
  have hqx : ∀ j : Fin 3,
      stPd (stBasisX j) (fun w ↦ stGradSq Φ₁ w + stPd stBasisT Φ₁ w) z *
          stPd (stBasisX j) Φ₁ z =
        stPd (stBasisX j) (fun w ↦ stGradSq Φ₂ w + stPd stBasisT Φ₂ w) z *
          stPd (stBasisX j) Φ₂ z := fun j ↦ by
    rw [stPd_congr_nhds (stBasisX j) hq, stPd_congr_nhds (stBasisX j) hΦ]
  have hlap2 : stLap (stLap Φ₁) z = stLap (stLap Φ₂) z :=
    (stLap_eventuallyEq (stLap_eventuallyEq hΦ)).eq_of_nhds
  have hlapμ : stLap μ₁ z = stLap μ₂ z := (stLap_eventuallyEq hμ).eq_of_nhds
  simp only [carlemanPot, hqt, hlap2, hlapμ, hμ.eq_of_nhds, hq.eq_of_nhds,
    Fin.sum_univ_three, hqx]

private lemma carleman_conjugate_pointwise {u Φ : Spacetime3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hΦ : ContDiff ℝ ∞ Φ) (z : Spacetime3) :
    let g : Spacetime3 → ℝ := fun w ↦ Real.exp (Φ w) * u w
    let q : Spacetime3 → ℝ := fun w ↦ stGradSq Φ w + stPd stBasisT Φ w
    Real.exp (Φ z) * (stPd stBasisT u z - stLap u z) =
      (-stLap g z - q z * g z) +
        (stPd stBasisT g z + 2 * (∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) +
          stLap Φ z * g z) := by
  intro g q
  have hg : ContDiff ℝ ∞ g := (Real.contDiff_exp.comp hΦ).mul hu
  have hexp_neg_diff : ∀ w, DifferentiableAt ℝ (fun y ↦ Real.exp (-Φ y)) w := fun w ↦
    (hΦ.neg.differentiable (by simp) w).exp
  have hu_eq : u = fun w ↦ Real.exp (-Φ w) * g w := funext fun w ↦ by
    simp [g, Real.exp_neg]
  have hd_eΦ : ∀ v w, stPd v (fun y ↦ Real.exp (-Φ y)) w =
      -Real.exp (-Φ w) * stPd v Φ w := fun v w ↦ by
    rw [stPd_exp v (hΦ.neg.differentiable (by simp) w), stPd_neg]; ring
  have hdt : stPd stBasisT u z =
      Real.exp (-Φ z) * (stPd stBasisT g z - stPd stBasisT Φ z * g z) := by
    conv_lhs => rw [hu_eq]
    rw [stPd_mul stBasisT (hexp_neg_diff z) (hg.differentiable (by simp) z), hd_eΦ]
    ring
  have hdxx : ∀ j : Fin 3, stPd (stBasisX j) (stPd (stBasisX j) u) z =
      Real.exp (-Φ z) * (stPd (stBasisX j) (stPd (stBasisX j) g) z -
        2 * stPd (stBasisX j) Φ z * stPd (stBasisX j) g z +
        ((stPd (stBasisX j) Φ z) ^ 2 -
          stPd (stBasisX j) (stPd (stBasisX j) Φ) z) * g z) := fun j ↦ by
    have h1 : stPd (stBasisX j) u = fun w ↦
        Real.exp (-Φ w) * (stPd (stBasisX j) g w - stPd (stBasisX j) Φ w * g w) := by
      ext w; conv_lhs => rw [hu_eq]
      rw [stPd_mul (stBasisX j) (hexp_neg_diff w) (hg.differentiable (by simp) w), hd_eΦ]
      ring
    rw [h1, stPd_mul (stBasisX j) (hexp_neg_diff z)
      (((stPd_contDiff_top hg (stBasisX j)).sub
        ((stPd_contDiff_top hΦ (stBasisX j)).mul hg)).differentiable (by simp) z),
      hd_eΦ, stPd_sub (stBasisX j) ((stPd_contDiff_top hg (stBasisX j)).differentiable (by simp) z)
        (((stPd_contDiff_top hΦ (stBasisX j)).mul hg).differentiable (by simp) z),
      stPd_mul (stBasisX j) ((stPd_contDiff_top hΦ (stBasisX j)).differentiable (by simp) z)
        (hg.differentiable (by simp) z)]
    ring
  have hlap_u : stLap u z = Real.exp (-Φ z) * (stLap g z -
      2 * (∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) +
      (stGradSq Φ z - stLap Φ z) * g z) := by
    simp only [stLap, stGradSq, hdxx]
    rw [← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hmul2 : ∑ j : Fin 3, 2 * stPd (stBasisX j) Φ z * stPd (stBasisX j) g z =
        2 * ∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul2]
  rw [hdt, hlap_u]
  have hexp_cancel : Real.exp (Φ z) * Real.exp (-Φ z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  dsimp only [q]
  linear_combination (stPd stBasisT g z - stPd stBasisT Φ z * g z - stLap g z +
    2 * ∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z -
    (stGradSq Φ z - stLap Φ z) * g z) * hexp_cancel

private lemma carleman_cross_integral {Φ μ g : Spacetime3 → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hμ : ContDiff ℝ ∞ μ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    let q : Spacetime3 → ℝ := fun z ↦ stGradSq Φ z + stPd stBasisT Φ z
    let S : Spacetime3 → ℝ := fun z ↦ -stLap g z - q z * g z
    let A : Spacetime3 → ℝ := fun z ↦
      stPd stBasisT g z + 2 * (∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) +
        stLap Φ z * g z
    ∫ z, (4 * stHessQuad Φ g z + 2 * μ z * stGradSq g z + carlemanPot Φ μ z * g z ^ 2) =
      ∫ z, (2 * S z * A z + 2 * μ z * g z * S z - μ z ^ 2 * g z ^ 2) := by
  intro q S A
  have hq : ContDiff ℝ ∞ q := (stGradSq_contDiff_top hΦ).add (stPd_contDiff_top hΦ stBasisT)
  have hφg_sum : ContDiff ℝ ∞
      (fun z ↦ ∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) :=
    ContDiff.sum fun j _ ↦
      (stPd_contDiff_top hΦ (stBasisX j)).mul (stPd_contDiff_top hg (stBasisX j))
  have hφg_supp : HasCompactSupport
      (fun z ↦ ∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) :=
    hasCompactSupport_sum_fun Finset.univ fun j _ ↦
      (stPd_hasCompactSupport hgc (stBasisX j)).mul_left
  have hI_S_t : Integrable (fun z ↦ (-stLap g z) * stPd stBasisT g z) volume :=
    ((stLap_contDiff_top hg).continuous.neg.mul
      (stPd_contDiff_top hg stBasisT).continuous).integrable_of_hasCompactSupport
        ((stPd_hasCompactSupport hgc stBasisT).mul_left)
  have hI_q_t : Integrable (fun z ↦ (-q z * g z) * stPd stBasisT g z) volume :=
    ((hq.continuous.neg.mul hg.continuous).mul
      (stPd_contDiff_top hg stBasisT).continuous).integrable_of_hasCompactSupport
        ((stPd_hasCompactSupport hgc stBasisT).mul_left)
  have hI_lap_a : Integrable (fun z ↦ (-stLap g z) *
      (2 * ∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z)) volume :=
    ((stLap_contDiff_top hg).continuous.neg.mul
      (continuous_const.mul hφg_sum.continuous)).integrable_of_hasCompactSupport
        (hφg_supp.mul_left.mul_left)
  have hI_lap_b : Integrable (fun z ↦ (-stLap g z) * (stLap Φ z * g z)) volume :=
    ((stLap_contDiff_top hg).continuous.neg.mul
      ((stLap_contDiff_top hΦ).continuous.mul hg.continuous)).integrable_of_hasCompactSupport
        (hgc.mul_left.mul_left)
  have hI_q_sp : Integrable (fun z ↦ (-q z * g z) *
      (2 * (∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) +
        stLap Φ z * g z)) volume :=
    ((hq.continuous.neg.mul hg.continuous).mul
      ((continuous_const.mul hφg_sum.continuous).add
        ((stLap_contDiff_top hΦ).continuous.mul hg.continuous))).integrable_of_hasCompactSupport
          (hgc.mul_left.mul_right)
  have hI_mu_lap : Integrable (fun z ↦ (-stLap g z) * (μ z * g z)) volume :=
    ((stLap_contDiff_top hg).continuous.neg.mul
      (hμ.continuous.mul hg.continuous)).integrable_of_hasCompactSupport (hgc.mul_left.mul_left)
  have hI_mu_q : Integrable (fun z ↦ (2 * μ z * q z + μ z ^ 2) * g z ^ 2) volume :=
    ((((continuous_const.mul hμ.continuous).mul hq.continuous).add (hμ.pow 2).continuous).mul
      (hg.pow 2).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_sq_real hgc).mul_left)
  have hrhs_eval : ∫ z, (2 * S z * A z + 2 * μ z * g z * S z - μ z ^ 2 * g z ^ 2) =
      4 * (∫ z, stHessQuad Φ g z) + 2 * (∫ z, μ z * stGradSq g z) +
        (∫ z, stPd stBasisT q z * g z ^ 2) +
        2 * (∫ z, (∑ j : Fin 3, stPd (stBasisX j) q z * stPd (stBasisX j) Φ z) * g z ^ 2) -
        (∫ z, stLap (stLap Φ) z * g z ^ 2) - (∫ z, (2 * μ z * q z + μ z ^ 2) * g z ^ 2) -
        (∫ z, stLap μ z * g z ^ 2) := by
    have hsplit : (fun z ↦ 2 * S z * A z + 2 * μ z * g z * S z - μ z ^ 2 * g z ^ 2) =
        fun z ↦ 2 * ((-stLap g z) * stPd stBasisT g z) + 2 * ((-q z * g z) * stPd stBasisT g z) +
          2 * ((-stLap g z) * (2 * ∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z)) +
          2 * ((-stLap g z) * (stLap Φ z * g z)) +
          2 * ((-q z * g z) * (2 * (∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) +
            stLap Φ z * g z)) +
          2 * ((-stLap g z) * (μ z * g z)) - (2 * μ z * q z + μ z ^ 2) * g z ^ 2 := by
      ext z; dsimp only [S, A]; ring
    have hA1 := int_cmul 2 hI_S_t
    have hA2 := int_add hA1 (int_cmul 2 hI_q_t)
    have hA3 := int_add hA2 (int_cmul 2 hI_lap_a)
    have hA4 := int_add hA3 (int_cmul 2 hI_lap_b)
    have hA5 := int_add hA4 (int_cmul 2 hI_q_sp)
    have hA6 := int_add hA5 (int_cmul 2 hI_mu_lap)
    rw [hsplit, integral_sub hA6 hI_mu_q,
      integral_add hA5 (int_cmul 2 hI_mu_lap),
      integral_add hA4 (int_cmul 2 hI_q_sp),
      integral_add hA3 (int_cmul 2 hI_lap_b),
      integral_add hA2 (int_cmul 2 hI_lap_a),
      integral_add hA1 (int_cmul 2 hI_q_t),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    rw [carleman_term1 hg hgc, carleman_term2 hq hg hgc, carleman_term3a hΦ hg hgc,
      carleman_mul_lap_identity (stLap_contDiff_top hΦ) hg hgc,
      carleman_term4 hΦ hq hg hgc, carleman_mul_lap_identity hμ hg hgc]
    ring
  rw [hrhs_eval]
  have h1 : Integrable (fun z ↦ stHessQuad Φ g z) volume :=
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      ((stPd_contDiff_top (stPd_contDiff_top hΦ (stBasisX j)) (stBasisX i)).mul
        (stPd_contDiff_top hg (stBasisX i))).mul
        (stPd_contDiff_top hg (stBasisX j))).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_sum_fun Finset.univ fun _ _ ↦
            hasCompactSupport_sum_fun Finset.univ fun j _ ↦
              (stPd_hasCompactSupport hgc (stBasisX j)).mul_left)
  have h2 : Integrable (fun z ↦ μ z * stGradSq g z) volume :=
    (hμ.continuous.mul (stGradSq_contDiff_top hg).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_sum_fun Finset.univ fun j _ ↦
        hasCompactSupport_sq_real (stPd_hasCompactSupport hgc (stBasisX j))).mul_left)
  have h3 : Integrable (fun z ↦ stPd stBasisT q z * g z ^ 2) volume :=
    ((stPd_contDiff_top hq stBasisT).continuous.mul
      (hg.pow 2).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_sq_real hgc).mul_left)
  have h4 : Integrable (fun z ↦ (∑ j : Fin 3, stPd (stBasisX j) q z * stPd (stBasisX j) Φ z) *
      g z ^ 2) volume :=
    (((ContDiff.sum fun j _ ↦
        (stPd_contDiff_top hq (stBasisX j)).mul
          (stPd_contDiff_top hΦ (stBasisX j))).continuous).mul
      (hg.pow 2).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_sq_real hgc).mul_left)
  have h5 : Integrable (fun z ↦ stLap (stLap Φ) z * g z ^ 2) volume :=
    ((stLap_contDiff_top (stLap_contDiff_top hΦ)).continuous.mul
      (hg.pow 2).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_sq_real hgc).mul_left)
  have h6 : Integrable (fun z ↦ stLap μ z * g z ^ 2) volume :=
    ((stLap_contDiff_top hμ).continuous.mul
      (hg.pow 2).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_sq_real hgc).mul_left)
  have hlhs_rew : (fun z ↦ 4 * stHessQuad Φ g z + 2 * μ z * stGradSq g z +
        carlemanPot Φ μ z * g z ^ 2) =
      fun z ↦ (4 * stHessQuad Φ g z + 2 * (μ z * stGradSq g z)) +
        (stPd stBasisT q z * g z ^ 2 +
          2 * ((∑ j : Fin 3, stPd (stBasisX j) q z * stPd (stBasisX j) Φ z) * g z ^ 2) -
          stLap (stLap Φ) z * g z ^ 2 - (2 * μ z * q z + μ z ^ 2) * g z ^ 2 -
          stLap μ z * g z ^ 2) := by
    ext z; simp only [carlemanPot, q]; ring
  have hL1 := int_add (int_cmul 4 h1) (int_cmul 2 h2)
  have hR1 := int_add h3 (int_cmul 2 h4)
  have hR2 := int_sub hR1 h5
  have hR3 := int_sub hR2 hI_mu_q
  have hR4 := int_sub hR3 h6
  rw [hlhs_rew, integral_add hL1 hR4,
    integral_add (int_cmul 4 h1) (int_cmul 2 h2),
    integral_sub hR3 h6, integral_sub hR2 hI_mu_q, integral_sub hR1 h5,
    integral_add h3 (int_cmul 2 h4),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

/-- **Global smooth scalar master Carleman inequality** for $\partial_t - \Delta_x$ on
$\mathbb{R}^3 \times \mathbb{R}$. -/
theorem carleman_master_smooth_global {u Φ μ : Spacetime3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (hΦ : ContDiff ℝ ∞ Φ) (hμ : ContDiff ℝ ∞ μ) :
    let g : Spacetime3 → ℝ := fun z ↦ Real.exp (Φ z) * u z
    ∫ z, (4 * stHessQuad Φ g z + 2 * μ z * stGradSq g z + carlemanPot Φ μ z * g z ^ 2) ≤
      ∫ z, Real.exp (2 * Φ z) * (stPd stBasisT u z - stLap u z) ^ 2 := by
  intro g
  have hg : ContDiff ℝ ∞ g := (Real.contDiff_exp.comp hΦ).mul hu
  have hgc : HasCompactSupport g := huc.mul_left
  let q : Spacetime3 → ℝ := fun z ↦ stGradSq Φ z + stPd stBasisT Φ z
  have hq : ContDiff ℝ ∞ q := (stGradSq_contDiff_top hΦ).add (stPd_contDiff_top hΦ stBasisT)
  let S : Spacetime3 → ℝ := fun z ↦ -stLap g z - q z * g z
  let A : Spacetime3 → ℝ := fun z ↦
    stPd stBasisT g z + 2 * (∑ j : Fin 3, stPd (stBasisX j) Φ z * stPd (stBasisX j) g z) +
      stLap Φ z * g z
  have hS : ContDiff ℝ ∞ S := (stLap_contDiff_top hg).neg.sub (hq.mul hg)
  have hSc : HasCompactSupport S := (stLap_hasCompactSupport hgc).neg.sub hgc.mul_left
  have hA : ContDiff ℝ ∞ A :=
    ((stPd_contDiff_top hg stBasisT).add (contDiff_const.mul (ContDiff.sum fun j _ ↦
      (stPd_contDiff_top hΦ (stBasisX j)).mul (stPd_contDiff_top hg (stBasisX j))))).add
      ((stLap_contDiff_top hΦ).mul hg)
  have hAc : HasCompactSupport A :=
    ((stPd_hasCompactSupport hgc stBasisT).add
      ((hasCompactSupport_sum_fun Finset.univ fun j _ ↦
        (stPd_hasCompactSupport hgc (stBasisX j)).mul_left).mul_left)).add
      hgc.mul_left
  have hrhs_eq : (fun z ↦ Real.exp (2 * Φ z) * (stPd stBasisT u z - stLap u z) ^ 2) =
      fun z ↦ (S z + A z) ^ 2 := funext fun z ↦ by
    have hc := carleman_conjugate_pointwise hu hΦ z
    dsimp only [g, q] at hc
    rw [← hc, mul_pow, ← Real.exp_nat_mul]; ring_nf
  rw [hrhs_eq, carleman_cross_integral hΦ hμ hg hgc]
  refine integral_mono ?_ ?_ fun z ↦ by nlinarith [sq_nonneg (S z - μ z * g z), sq_nonneg (A z)]
  · exact ((((continuous_const.mul hS.continuous).mul hA.continuous).add
      (((continuous_const.mul hμ.continuous).mul hg.continuous).mul hS.continuous)).sub
      ((hμ.pow 2).continuous.mul (hg.pow 2).continuous)).integrable_of_hasCompactSupport
        ((((hSc.mul_left).mul_right).add (hSc.mul_left)).sub
          ((hasCompactSupport_sq_real hgc).mul_left))
  · exact ((hS.add hA).pow 2).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_sq_real (hSc.add hAc))

/-! ### Localized smooth Carleman inequality on an open domain -/

/-- **Localized smooth scalar master Carleman inequality**: the smooth weights $\Phi, \mu$ need
only be $C^\infty$ on an open set $U$ containing $\mathrm{tsupport}(u)$. -/
theorem carleman_master_smooth {U : Set Spacetime3} (hU : IsOpen U) {u Φ μ : Spacetime3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (hsupp : tsupport u ⊆ U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hμ : ContDiffOn ℝ ∞ μ U) :
    let g : Spacetime3 → ℝ := fun z ↦ Real.exp (Φ z) * u z
    ∫ z, (4 * stHessQuad Φ g z + 2 * μ z * stGradSq g z + carlemanPot Φ μ z * g z ^ 2) ≤
      ∫ z, Real.exp (2 * Φ z) * (stPd stBasisT u z - stLap u z) ^ 2 := by
  intro g
  obtain ⟨χ, hχ, -, hχ1, -, hχU⟩ :=
    huc.isCompact.exists_contDiff_cutoff_eventuallyEq_one hU hsupp
  let Φ' : Spacetime3 → ℝ := fun z ↦ χ z * Φ z
  let μ' : Spacetime3 → ℝ := fun z ↦ χ z * μ z
  have hΦ' : ContDiff ℝ ∞ Φ' := hΦ.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU
  have hμ' : ContDiff ℝ ∞ μ' := hμ.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU
  let g' : Spacetime3 → ℝ := fun z ↦ Real.exp (Φ' z) * u z
  have hmain := carleman_master_smooth_global hu huc hΦ' hμ'
  have hlhs_eq : (fun z ↦ 4 * stHessQuad Φ g z + 2 * μ z * stGradSq g z +
        carlemanPot Φ μ z * g z ^ 2) =
      fun z ↦ 4 * stHessQuad Φ' g' z + 2 * μ' z * stGradSq g' z +
        carlemanPot Φ' μ' z * g' z ^ 2 := funext fun z ↦ by
    by_cases hz : z ∈ tsupport u
    · have hΦeq : Φ' =ᶠ[𝓝 z] Φ := (hχ1 z hz).mono fun w hw ↦ by simp [Φ', hw]
      have hμeq : μ' =ᶠ[𝓝 z] μ := (hχ1 z hz).mono fun w hw ↦ by simp [μ', hw]
      have hgeq : g' =ᶠ[𝓝 z] g := hΦeq.mono fun w hw ↦ by simp [g, g', hw]
      have hhess : stHessQuad Φ g z = stHessQuad Φ' g' z := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [stPd_congr_nhds (stBasisX i) (stPd_eventuallyEq (stBasisX j) hΦeq.symm),
          stPd_congr_nhds (stBasisX i) hgeq.symm, stPd_congr_nhds (stBasisX j) hgeq.symm]
      rw [hhess, (stGradSq_eventuallyEq hgeq).eq_of_nhds,
        carlemanPot_congr_nhds hΦeq.symm hμeq.symm, hμeq.eq_of_nhds, hgeq.eq_of_nhds]
    · have hu0 : u =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hz
      have hg0 : g =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := hu0.mono fun w hw ↦ by simp [g, hw]
      have hg'0 : g' =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := hu0.mono fun w hw ↦ by simp [g', hw]
      have hdg : ∀ j : Fin 3, stPd (stBasisX j) g z = 0 := fun j ↦ by
        rw [stPd_congr_nhds (stBasisX j) hg0, stPd_zero]
      have hdg' : ∀ j : Fin 3, stPd (stBasisX j) g' z = 0 := fun j ↦ by
        rw [stPd_congr_nhds (stBasisX j) hg'0, stPd_zero]
      simp [stHessQuad, stGradSq, hdg, hdg', hg0.eq_of_nhds, hg'0.eq_of_nhds]
  have hrhs_eq : (fun z ↦ Real.exp (2 * Φ z) * (stPd stBasisT u z - stLap u z) ^ 2) =
      fun z ↦ Real.exp (2 * Φ' z) * (stPd stBasisT u z - stLap u z) ^ 2 := funext fun z ↦ by
    by_cases hz : z ∈ tsupport u
    · have hΦz : Φ' z = Φ z := by simp [Φ', (hχ1 z hz).self_of_nhds]
      rw [hΦz]
    · have hu0 : u =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hz
      have ht0 : stPd stBasisT u z = 0 := stPd_zero_of_notMem_tsupport stBasisT hz
      have hlap0 : stLap u z = 0 := by
        rw [(stLap_eventuallyEq hu0).eq_of_nhds, stLap_zero]
      simp [ht0, hlap0]
  rw [hlhs_eq, hrhs_eq]
  exact hmain

/-! ### Vector-valued Carleman inequality in terms of $(u, \nabla_x u)$ -/

lemma continuousOn_stPd_of_contDiffOn {U : Set Spacetime3} (hU : IsOpen U)
    {f : Spacetime3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (v : Spacetime3) :
    ContinuousOn (stPd v f) U := by
  intro z hz
  have hf1 : ContDiffAt ℝ 1 f z := (hf.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  exact ((hf1.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
    continuousAt_const).continuousWithinAt

lemma continuousOn_stGradSq_of_contDiffOn {U : Set Spacetime3} (hU : IsOpen U)
    {f : Spacetime3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (stGradSq f) U := by
  have h : ∀ j : Fin 3, ContinuousOn (fun z ↦ (stPd (stBasisX j) f z) ^ 2) U := fun j ↦
    (continuousOn_stPd_of_contDiffOn hU hf (stBasisX j)).pow 2
  have heq : stGradSq f = fun z ↦
      ((stPd (stBasisX 0) f z) ^ 2 + (stPd (stBasisX 1) f z) ^ 2) +
        (stPd (stBasisX 2) f z) ^ 2 := funext fun z ↦ by
    simp only [stGradSq, Fin.sum_univ_three]
  rw [heq]
  exact ((h 0).add (h 1)).add (h 2)

/-- **Vector-valued smooth Carleman inequality** for $u \in C_c^\infty(\mathbb{R}^3 \times
\mathbb{R}; \mathbb{R}^3)$ supported in an open set $U$, converted directly into an estimate on
$(u, \nabla_x u)$ via any continuous $0 \le \theta \le c_{\mathrm{grad}}$. -/
theorem carleman_master_smooth_vec3 {U : Set Spacetime3} (hU : IsOpen U)
    {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hsupp : tsupport u ⊆ U)
    {Φ μ cGrad cPot θ : Spacetime3 → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hμ : ContDiffOn ℝ ∞ μ U)
    (hcPot_cont : ContinuousOn cPot U) (hθ_cont : ContinuousOn θ U)
    (hhess : ∀ z ∈ U, ∀ v : Fin 3 → ℝ,
      cGrad z * (∑ j : Fin 3, (v j) ^ 2) ≤
        4 * (∑ i : Fin 3, ∑ j : Fin 3, stPd (stBasisX i) (stPd (stBasisX j) Φ) z * v i * v j) +
          2 * μ z * (∑ j : Fin 3, (v j) ^ 2))
    (hpot : ∀ z ∈ U, cPot z ≤ carlemanPot Φ μ z)
    (hθ_nonneg : ∀ z ∈ U, 0 ≤ θ z) (hθ_le : ∀ z ∈ U, θ z ≤ cGrad z) :
    ∫ z, Real.exp (2 * Φ z) *
        ((θ z / 2) * velGradNormSq (spatialVelGrad u z) +
          (cPot z - θ z * stGradSq Φ z) * ‖u z‖ ^ 2) ≤
      ∫ z, Real.exp (2 * Φ z) *
        ‖timeDerivSpacetime u z - Δ (fun y ↦ u (y, z.2)) z.1‖ ^ 2 := by
  obtain ⟨χ, hχ, -, hχ1, -, hχU⟩ :=
    huc.isCompact.exists_contDiff_cutoff_eventuallyEq_one hU hsupp
  let Φ' : Spacetime3 → ℝ := fun z ↦ χ z * Φ z
  let μ' : Spacetime3 → ℝ := fun z ↦ χ z * μ z
  have hΦ' : ContDiff ℝ ∞ Φ' := hΦ.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU
  have hμ' : ContDiff ℝ ∞ μ' := hμ.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU
  have huk_cd : ∀ k : Fin 3, ContDiff ℝ ∞ (fun w ↦ u w k) := fun k ↦ by
    change ContDiff ℝ ∞ ((EuclideanSpace.proj k) ∘ u)
    exact (EuclideanSpace.proj k).contDiff.comp hu
  have huk_cs : ∀ k : Fin 3, HasCompactSupport (fun w ↦ u w k) := fun k ↦ by
    change HasCompactSupport ((fun v : Vec3 ↦ v k) ∘ u)
    exact huc.comp_left (by simp)
  have huk_sub : ∀ k : Fin 3, tsupport (fun w ↦ u w k) ⊆ tsupport u := fun k ↦ by
    change tsupport ((fun v : Vec3 ↦ v k) ∘ u) ⊆ tsupport u
    exact tsupport_comp_subset (by simp) u
  have hlhs_int_k : ∀ k : Fin 3, Integrable (fun z ↦ Real.exp (2 * Φ z) *
      ((θ z / 2) * stGradSq (fun w ↦ u w k) z +
        (cPot z - θ z * stGradSq Φ z) * (u z k) ^ 2)) volume := fun k ↦ by
    let uk : Spacetime3 → ℝ := fun w ↦ u w k
    have huk := huk_cd k
    have hukc := huk_cs k
    have huksupp : tsupport uk ⊆ U := (huk_sub k).trans hsupp
    have hcont : Continuous (fun z ↦ Real.exp (2 * Φ z) *
        ((θ z / 2) * stGradSq uk z + (cPot z - θ z * stGradSq Φ z) * (uk z) ^ 2)) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ U
      · have hU_nhds : U ∈ 𝓝 z := hU.mem_nhds hz
        exact ((Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul hΦ.continuousOn)).continuousAt hU_nhds).mul
          ((((hθ_cont.div_const 2).continuousAt hU_nhds).mul
            (stGradSq_contDiff_top huk).continuous.continuousAt).add
            (((hcPot_cont.sub (hθ_cont.mul
              (continuousOn_stGradSq_of_contDiffOn hU hΦ))).continuousAt hU_nhds).mul
              (huk.pow 2).continuous.continuousAt))
      · have hz' : z ∉ tsupport uk := fun h ↦ hz (huksupp h)
        have hu0 : uk =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hz'
        have h0 : (fun w ↦ Real.exp (2 * Φ w) * ((θ w / 2) * stGradSq uk w +
            (cPot w - θ w * stGradSq Φ w) * (uk w) ^ 2)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hu0, stGradSq_eventuallyEq hu0] with w hw hgw
          simp [hw, hgw, stGradSq_zero]
        exact continuousAt_const.congr h0.symm
    exact hcont.integrable_of_hasCompactSupport
      ((((hasCompactSupport_sum_fun Finset.univ fun j _ ↦
          hasCompactSupport_sq_real (stPd_hasCompactSupport hukc (stBasisX j))).mul_left).add
        ((hasCompactSupport_sq_real hukc).mul_left)).mul_left)
  have hcoord : ∀ k : Fin 3,
      ∫ z, Real.exp (2 * Φ z) *
          ((θ z / 2) * stGradSq (fun w ↦ u w k) z +
            (cPot z - θ z * stGradSq Φ z) * (u z k) ^ 2) ≤
        ∫ z, Real.exp (2 * Φ z) *
          (stPd stBasisT (fun w ↦ u w k) z - stLap (fun w ↦ u w k) z) ^ 2 := fun k ↦ by
    let uk : Spacetime3 → ℝ := fun w ↦ u w k
    have huk := huk_cd k
    have hukc := huk_cs k
    have huksupp : tsupport uk ⊆ U := (huk_sub k).trans hsupp
    let gk : Spacetime3 → ℝ := fun z ↦ Real.exp (Φ z) * uk z
    let gk' : Spacetime3 → ℝ := fun z ↦ Real.exp (Φ' z) * uk z
    have hgk' : ContDiff ℝ ∞ gk' := (Real.contDiff_exp.comp hΦ').mul huk
    have hgk'c : HasCompactSupport gk' := hukc.mul_left
    have hstep := carleman_master_smooth hU huk hukc huksupp hΦ hμ
    refine le_trans ?_ hstep
    have hpt : ∀ z : Spacetime3,
        Real.exp (2 * Φ z) *
            ((θ z / 2) * stGradSq uk z + (cPot z - θ z * stGradSq Φ z) * (uk z) ^ 2) ≤
          4 * stHessQuad Φ gk z + 2 * μ z * stGradSq gk z + carlemanPot Φ μ z * gk z ^ 2 := by
      intro z
      by_cases hz : z ∈ tsupport uk
      · have hzU : z ∈ U := huksupp hz
        have hΦd : DifferentiableAt ℝ Φ z :=
          (hΦ.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have hukd : DifferentiableAt ℝ uk z := huk.differentiable (by simp) z
        have hdgk : ∀ j : Fin 3, stPd (stBasisX j) gk z = Real.exp (Φ z) *
            (stPd (stBasisX j) uk z + stPd (stBasisX j) Φ z * uk z) := fun j ↦ by
          rw [stPd_mul (stBasisX j) hΦd.exp hukd, stPd_exp (stBasisX j) hΦd]; ring
        have hgrad_lb : (1 / 2 : ℝ) * Real.exp (2 * Φ z) * stGradSq uk z -
            stGradSq Φ z * Real.exp (2 * Φ z) * (uk z) ^ 2 ≤ stGradSq gk z := by
          simp only [stGradSq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [hdgk j, mul_pow, ← Real.exp_nat_mul]
          have hexp_pos : 0 ≤ Real.exp ((2 : ℕ) * Φ z) := le_of_lt (Real.exp_pos _)
          have h2 : (2 : ℕ) * Φ z = 2 * Φ z := by norm_num
          rw [h2] at hexp_pos ⊢
          nlinarith [sq_nonneg (stPd (stBasisX j) uk z + 2 * stPd (stBasisX j) Φ z * uk z)]
        have hhess_z : cGrad z * stGradSq gk z ≤
            4 * stHessQuad Φ gk z + 2 * μ z * stGradSq gk z :=
          hhess z hzU (fun j ↦ stPd (stBasisX j) gk z)
        have hgrad_nn : 0 ≤ stGradSq gk z := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
        have hgk_sq : gk z ^ 2 = Real.exp (2 * Φ z) * (uk z) ^ 2 := by
          dsimp only [gk]; rw [mul_pow, ← Real.exp_nat_mul]; norm_num
        have h1 : θ z * stGradSq gk z ≤ cGrad z * stGradSq gk z :=
          mul_le_mul_of_nonneg_right (hθ_le z hzU) hgrad_nn
        have h2 : cPot z * gk z ^ 2 ≤ carlemanPot Φ μ z * gk z ^ 2 :=
          mul_le_mul_of_nonneg_right (hpot z hzU) (sq_nonneg _)
        have h3 : θ z * ((1 / 2 : ℝ) * Real.exp (2 * Φ z) * stGradSq uk z -
            stGradSq Φ z * Real.exp (2 * Φ z) * (uk z) ^ 2) ≤ θ z * stGradSq gk z :=
          mul_le_mul_of_nonneg_left hgrad_lb (hθ_nonneg z hzU)
        have h4 : Real.exp (2 * Φ z) *
            (θ z / 2 * stGradSq uk z + (cPot z - θ z * stGradSq Φ z) * (uk z) ^ 2) =
            θ z * ((1 / 2 : ℝ) * Real.exp (2 * Φ z) * stGradSq uk z -
              stGradSq Φ z * Real.exp (2 * Φ z) * (uk z) ^ 2) +
            cPot z * (Real.exp (2 * Φ z) * (uk z) ^ 2) := by ring
        rw [h4, hgk_sq]
        rw [hgk_sq] at h2
        linarith
      · have hu0 : uk =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hz
        have hg0 : gk =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := hu0.mono fun w hw ↦ by simp [gk, hw]
        have hduk : ∀ j : Fin 3, stPd (stBasisX j) uk z = 0 := fun j ↦
          stPd_zero_of_notMem_tsupport (stBasisX j) hz
        have hdgk : ∀ j : Fin 3, stPd (stBasisX j) gk z = 0 := fun j ↦ by
          rw [stPd_congr_nhds (stBasisX j) hg0, stPd_zero]
        simp [stHessQuad, stGradSq, hduk, hdgk, hu0.eq_of_nhds, hg0.eq_of_nhds]
    have hrhs_int : Integrable (fun z ↦ 4 * stHessQuad Φ gk z + 2 * μ z * stGradSq gk z +
        carlemanPot Φ μ z * gk z ^ 2) volume := by
      have heq : (fun z ↦ 4 * stHessQuad Φ gk z + 2 * μ z * stGradSq gk z +
            carlemanPot Φ μ z * gk z ^ 2) =
          fun z ↦ 4 * stHessQuad Φ' gk' z + 2 * μ' z * stGradSq gk' z +
            carlemanPot Φ' μ' z * gk' z ^ 2 := funext fun z ↦ by
        by_cases hz : z ∈ tsupport uk
        · have hzu : z ∈ tsupport u := huk_sub k hz
          have hΦeq : Φ' =ᶠ[𝓝 z] Φ := (hχ1 z hzu).mono fun w hw ↦ by simp [Φ', hw]
          have hμeq : μ' =ᶠ[𝓝 z] μ := (hχ1 z hzu).mono fun w hw ↦ by simp [μ', hw]
          have hgeq : gk' =ᶠ[𝓝 z] gk := hΦeq.mono fun w hw ↦ by simp [gk, gk', hw]
          have hhess : stHessQuad Φ gk z = stHessQuad Φ' gk' z := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [stPd_congr_nhds (stBasisX i) (stPd_eventuallyEq (stBasisX j) hΦeq.symm),
              stPd_congr_nhds (stBasisX i) hgeq.symm, stPd_congr_nhds (stBasisX j) hgeq.symm]
          rw [hhess, (stGradSq_eventuallyEq hgeq).eq_of_nhds,
            carlemanPot_congr_nhds hΦeq.symm hμeq.symm, hμeq.eq_of_nhds, hgeq.eq_of_nhds]
        · have hu0 : uk =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hz
          have hg0 : gk =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := hu0.mono fun w hw ↦ by simp [gk, hw]
          have hg'0 : gk' =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
            hu0.mono fun w hw ↦ by simp [gk', hw]
          have hdg : ∀ j : Fin 3, stPd (stBasisX j) gk z = 0 := fun j ↦ by
            rw [stPd_congr_nhds (stBasisX j) hg0, stPd_zero]
          have hdg' : ∀ j : Fin 3, stPd (stBasisX j) gk' z = 0 := fun j ↦ by
            rw [stPd_congr_nhds (stBasisX j) hg'0, stPd_zero]
          simp [stHessQuad, stGradSq, hdg, hdg', hg0.eq_of_nhds, hg'0.eq_of_nhds]
      rw [heq]
      have hq' : ContDiff ℝ ∞ (fun w ↦ stGradSq Φ' w + stPd stBasisT Φ' w) :=
        (stGradSq_contDiff_top hΦ').add (stPd_contDiff_top hΦ' stBasisT)
      have hpot' : ContDiff ℝ ∞ (carlemanPot Φ' μ') :=
        ((((((stPd_contDiff_top hq' stBasisT).add (contDiff_const.mul (ContDiff.sum fun j _ ↦
          (stPd_contDiff_top hq' (stBasisX j)).mul (stPd_contDiff_top hΦ' (stBasisX j))))).sub
          (stLap_contDiff_top (stLap_contDiff_top hΦ'))).sub
          ((contDiff_const.mul hμ').mul hq')).sub (hμ'.pow 2)).sub (stLap_contDiff_top hμ'))
      have hcont' : Continuous (fun z ↦ 4 * stHessQuad Φ' gk' z + 2 * μ' z * stGradSq gk' z +
          carlemanPot Φ' μ' z * gk' z ^ 2) :=
        ((continuous_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
          ((stPd_contDiff_top (stPd_contDiff_top hΦ' (stBasisX j)) (stBasisX i)).mul
            (stPd_contDiff_top hgk' (stBasisX i))).mul
            (stPd_contDiff_top hgk' (stBasisX j))).continuous).add
          ((continuous_const.mul hμ'.continuous).mul (stGradSq_contDiff_top hgk').continuous)).add
          (hpot'.continuous.mul (hgk'.pow 2).continuous)
      have hcs' : HasCompactSupport (fun z ↦
          4 * stHessQuad Φ' gk' z + 2 * μ' z * stGradSq gk' z +
            carlemanPot Φ' μ' z * gk' z ^ 2) :=
        (((hasCompactSupport_sum_fun Finset.univ fun _ _ ↦
            hasCompactSupport_sum_fun Finset.univ fun j _ ↦
              (stPd_hasCompactSupport hgk'c (stBasisX j)).mul_left).mul_left).add
          ((hasCompactSupport_sum_fun Finset.univ fun j _ ↦
            hasCompactSupport_sq_real (stPd_hasCompactSupport hgk'c (stBasisX j))).mul_left)).add
          ((hasCompactSupport_sq_real hgk'c).mul_left)
      exact hcont'.integrable_of_hasCompactSupport hcs'
    exact integral_mono (hlhs_int_k k) hrhs_int hpt
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hcoord k
  have hrhs_int_k : ∀ k : Fin 3, Integrable (fun z ↦ Real.exp (2 * Φ z) *
      (stPd stBasisT (fun w ↦ u w k) z - stLap (fun w ↦ u w k) z) ^ 2) volume := fun k ↦ by
    let uk : Spacetime3 → ℝ := fun w ↦ u w k
    have huk := huk_cd k
    have hukc := huk_cs k
    have heq : (fun z ↦ Real.exp (2 * Φ z) * (stPd stBasisT uk z - stLap uk z) ^ 2) =
        fun z ↦ Real.exp (2 * Φ' z) * (stPd stBasisT uk z - stLap uk z) ^ 2 :=
      funext fun z ↦ by
        by_cases hz : z ∈ tsupport uk
        · have hΦz : Φ' z = Φ z := by simp [Φ', (hχ1 z (huk_sub k hz)).self_of_nhds]
          rw [hΦz]
        · have hu0 : uk =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hz
          have ht0 : stPd stBasisT uk z = 0 := stPd_zero_of_notMem_tsupport stBasisT hz
          have hlap0 : stLap uk z = 0 := by
            rw [(stLap_eventuallyEq hu0).eq_of_nhds, stLap_zero]
          simp [ht0, hlap0]
    rw [heq]
    have hcont_r : Continuous (fun z ↦
        Real.exp (2 * Φ' z) * (stPd stBasisT uk z - stLap uk z) ^ 2) :=
      (Real.contDiff_exp.comp (contDiff_const.mul hΦ')).continuous.mul
        (((stPd_contDiff_top huk stBasisT).sub (stLap_contDiff_top huk)).pow 2).continuous
    exact hcont_r.integrable_of_hasCompactSupport
      ((hasCompactSupport_sq_real ((stPd_hasCompactSupport hukc stBasisT).sub
        (stLap_hasCompactSupport hukc))).mul_left)
  rw [← integral_sum_fin3 hlhs_int_k, ← integral_sum_fin3 hrhs_int_k] at hsum
  have hlhs_sum : (fun z ↦ ∑ k : Fin 3, Real.exp (2 * Φ z) *
        ((θ z / 2) * stGradSq (fun w ↦ u w k) z +
          (cPot z - θ z * stGradSq Φ z) * (u z k) ^ 2)) =
      fun z ↦ Real.exp (2 * Φ z) *
        ((θ z / 2) * velGradNormSq (spatialVelGrad u z) +
          (cPot z - θ z * stGradSq Φ z) * ‖u z‖ ^ 2) := funext fun z ↦ by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1; congr 1
    · congr 1
      simp only [velGradNormSq_apply, spatialVelGrad_apply, stGradSq]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [stPd_eX_eq_gradient ((huk_cd k).differentiable (by simp) z) j]
    · congr 1
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs]
  have hrhs_sum : (fun z ↦ ∑ k : Fin 3, Real.exp (2 * Φ z) *
        (stPd stBasisT (fun w ↦ u w k) z - stLap (fun w ↦ u w k) z) ^ 2) =
      fun z ↦ Real.exp (2 * Φ z) *
        ‖timeDerivSpacetime u z - Δ (fun y ↦ u (y, z.2)) z.1‖ ^ 2 := funext fun z ↦ by
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have huk := huk_cd k
    have ht : stPd stBasisT (fun w ↦ u w k) z = timeDerivSpacetime u z k := by
      rw [stPd_eT_eq_deriv (huk.differentiable (by simp) z), timeDerivSpacetime_apply]
      have hd : HasDerivAt (fun s : ℝ ↦ u (z.1, s)) (deriv (fun s ↦ u (z.1, s)) z.2) z.2 :=
        ((hu.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z.2).hasDerivAt
      exact ((EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt z.2 hd).deriv
    have hlap : stLap (fun w ↦ u w k) z = (Δ (fun y ↦ u (y, z.2)) z.1) k := by
      rw [stLap_eq_laplacian_slice (huk.of_le (by simp)) z]
      have hslice : ContDiffAt ℝ 2 (fun y : Vec3 ↦ u (y, z.2)) z.1 :=
        ((hu.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
      exact hslice.laplacian_CLM_comp_left (l := EuclideanSpace.proj k)
    rw [ht, hlap, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rwa [hlhs_sum, hrhs_sum] at hsum

end IncompressibleNavierStokes

end
