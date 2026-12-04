module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import PaperLib.Analysis.EllipticBoundaryContinuity.ExteriorCone
public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelPotential
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport
import TauCeti.Topology.Instances.Real.TSupport

/-!
# Smooth Star-Shaped Domains, Polar Gauss--Green Theorem, and Uniform Cone Geometry

This module defines smooth star-shaped domains `MeasureTheory.SmoothStarDomain` in $\mathbb{R}^3$
parametrized by a smooth positive-homogeneous degree-$0$ radius function
$\rho : \mathbb{R}^3 \setminus \{0\} \to [r_{\min}, r_{\max}]$ with angular derivative bound
$\|\mathrm{D}\rho(\theta)\| \le M$ on $S^2$.

## Main declarations

* `MeasureTheory.SmoothStarDomain`: smooth star-shaped domain with explicit geometric parameters
  `(rMin, rMax, M)`.
* `MeasureTheory.SmoothStarDomain.gauge`, `MeasureTheory.SmoothStarDomain.openSet`,
  `MeasureTheory.SmoothStarDomain.outwardNormal`, `MeasureTheory.SmoothStarDomain.surfaceMeasure`:
  radial gauge $\phi(x) = \|x\| / \rho(x)$, open domain $\{x \mid \phi(x) < 1\}$, smooth outward
  unit normal $\nu_D = \nabla\phi / \|\nabla\phi\|$, and pushforward surface measure $\sigma_D$.
* `MeasureTheory.SmoothStarDomain.gaussGreen`: $C^1(\mathbb{R}^3)$ Gauss--Green divergence theorem
  proved via polar coordinates (`TauCeti.integral_eq_integral_toSphere_integral_Ioi`) and the
  one-dimensional Du Bois--Reymond lemma.
* `MeasureTheory.SmoothStarDomain.gaussGreen_of_contDiffOn`: extension of Gauss--Green to vector
  fields $F \in C^1(D) \cap C^0(\overline{D})$ with $\mathrm{div}\,F \in L^1(D)$ via inner radial
  dilations $D_t = t D \uparrow D$.
* `MeasureTheory.SmoothStarDomain.hasExteriorConeAt`: uniform exterior cone condition at every
  $Q \in \partial D$ depending only on `(rMin, M)`.
* `MeasureTheory.SmoothStarDomain.bdryMap_dist_lower`,
  `MeasureTheory.SmoothStarDomain.bdryMap_dist_upper`: global bi-Lipschitz equivalence between
  $S^2$ and $\partial D$.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set Topology InnerProductSpace ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

section GradientIdentity

/-- Pointwise inner product of `gradReal φ x` with any vector `v` equals `fderiv ℝ φ x v`. -/
lemma inner_gradReal_eq_fderiv (φ : Euclid3 → ℝ) (x v : Euclid3) :
    ⟪gradReal φ x, v⟫_ℝ = fderiv ℝ φ x v := by
  have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradReal_apply,
    partialDerivReal_apply, map_smul, smul_eq_mul]

/-- `gradReal φ x` agrees with Mathlib's `gradient φ x`. -/
lemma gradReal_eq_gradient (φ : Euclid3 → ℝ) (x : Euclid3) :
    gradReal φ x = gradient φ x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradReal_eq_fderiv, gradient, InnerProductSpace.toDual_symm_apply]

/-- `‖gradReal φ x‖ = ‖fderiv ℝ φ x‖`. -/
lemma norm_gradReal_eq_norm_fderiv (φ : Euclid3 → ℝ) (x : Euclid3) :
    ‖gradReal φ x‖ = ‖fderiv ℝ φ x‖ := by
  have h : fderiv ℝ φ x = innerSL ℝ (gradReal φ x) := by
    ext v; rw [innerSL_apply_apply, inner_gradReal_eq_fderiv]
  rw [h, innerSL_apply_norm]

/-- `gradReal` is smooth on an open set where `φ` is smooth. -/
lemma contDiffOn_gradReal {m n : ℕ∞ω} {s : Set Euclid3} (hs : IsOpen s)
    {φ : Euclid3 → ℝ} (hφ : ContDiffOn ℝ n φ s) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (gradReal φ) s := by
  have hfd : ContDiffOn ℝ m (fderiv ℝ φ) s :=
    (hφ.fderivWithin hs.uniqueDiffOn hmn).congr fun x hx ↦ (fderivWithin_of_isOpen hs hx).symm
  have hpi : ContDiffOn ℝ m (fun x (j : Fin 3) ↦ gradReal φ x j) s := by
    refine contDiffOn_pi.mpr fun j ↦ ?_
    have hfun : (fun x ↦ gradReal φ x j) =
        (apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ φ := by
      ext x; simp [gradReal_apply, partialDerivReal_apply]
    rw [hfun]
    exact (apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffOn hfd
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn hpi

/-- Pointwise divergence of a scalar multiple of a $C^1$ vector field. -/
lemma fderivDivergence_smul_at {η : Euclid3 → ℝ} {F : Euclid3 → Euclid3} {x : Euclid3}
    (hη : DifferentiableAt ℝ η x) (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ η y • F y) x =
      ⟪gradReal η x, F x⟫_ℝ + η x * fderivDivergence F x := by
  have hterm : ∀ j : Fin 3,
      fderiv ℝ (fun y ↦ η y * F y j) x (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ η x (EuclideanSpace.single j (1 : ℝ)) * F x j +
          η x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hF)
    rw [(hη.hasFDerivAt.fun_mul hFj.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradReal_apply,
    partialDerivReal_apply, mul_comm]

/-- `fderivDivergence F` agrees with `divReal F`. -/
lemma fderivDivergence_eq_divReal (F : Euclid3 → Euclid3) (x : Euclid3) :
    fderivDivergence F x = divReal F x := by
  rw [fderivDivergence_apply, divReal_apply]; rfl

/-- Continuous divergence of a $C^1$ vector field on $\mathbb{R}^3$. -/
lemma continuous_fderivDivergence_of_contDiff {F : Euclid3 → Euclid3} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  rw [fderivDivergence_def]
  simp_rw [Fin.sum_univ_three]
  have hc : ∀ j : Fin 3,
      Continuous (fun x ↦ fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j (1 : ℝ))) :=
    fun j ↦ ((EuclideanSpace.proj j).contDiff.comp hF).continuous_fderiv one_ne_zero
      |>.clm_apply continuous_const
  exact ((hc 0).add (hc 1)).add (hc 2)

/-- Integral of `fderivDivergence F` vanishes for compactly supported $C^1$ fields. -/
private lemma integral_fderivDivergence_eq_zero_compact {F : Euclid3 → Euclid3}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (fderivDivergence F) ∧ ∫ x, fderivDivergence F x = 0 := by
  let e : Euclid3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦ e (F (e.symm u))
  have hf : ContDiff ℝ 1 f := e.contDiff.comp (hF.comp e.symm.contDiff)
  have hfc : HasCompactSupport f := by
    change HasCompactSupport ((e ∘ F) ∘ e.toHomeomorph.symm)
    exact (hc.comp_left (map_zero e)).comp_homeomorph e.toHomeomorph.symm
  obtain ⟨hfi, hfz⟩ := MeasureTheory.integral_divergence_eq_zero hf hfc
  have hdiv_eq : ∀ u : Fin 3 → ℝ,
      (∑ j : Fin 3, fderiv ℝ f u (Pi.single j 1) j) = fderivDivergence F (e.symm u) := by
    intro u; rw [fderivDivergence_apply]
    have hfd : DifferentiableAt ℝ f u := hf.differentiable one_ne_zero u
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hproj : HasFDerivAt (pj ∘ f) (pj.comp (fderiv ℝ f u)) u :=
      pj.hasFDerivAt.comp u hfd.hasFDerivAt
    let qj : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj j
    have hF_j : DifferentiableAt ℝ (qj ∘ F) (e.symm u) :=
      (qj.contDiff.comp hF).differentiable one_ne_zero (e.symm u)
    have hchain : HasFDerivAt (pj ∘ f)
        ((fderiv ℝ (qj ∘ F) (e.symm u)).comp e.symm.toContinuousLinearMap) u :=
      hF_j.hasFDerivAt.comp u e.symm.hasFDerivAt
    have happ := DFunLike.congr_fun (hproj.unique hchain) (Pi.single j 1)
    have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext k; simp [e]
    simpa [pj, qj, Function.comp_def, ContinuousLinearMap.comp_apply, hsingle] using happ
  let me : (Fin 3 → ℝ) ≃ᵐ Euclid3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving me volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hme_eq : ∀ u : Fin 3 → ℝ, me u = e.symm u := fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rw [← hmp.integrable_comp_emb me.measurableEmbedding]
    exact hfi.congr (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, hme_eq, hdiv_eq])
  · rw [← hmp.integral_comp me.measurableEmbedding]
    simpa only [Function.comp_def, hme_eq, ← hdiv_eq] using hfz

end GradientIdentity

section SmoothStarDomainDef

/-- A smooth star-shaped domain in $\mathbb{R}^3$ centered at the origin, determined by a
positive-homogeneous degree-$0$ smooth radius function $\rho : \mathbb{R}^3 \setminus \{0\} \to
[r_{\min}, r_{\max}]$ with angular derivative bound $\|\mathrm{D}\rho(\theta)\| \le M$ for
$\|\theta\| = 1$. -/
structure SmoothStarDomain where
  /-- Positive-homogeneous degree-$0$ radial boundary function on $\mathbb{R}^3 \setminus \{0\}$. -/
  ρ : Euclid3 → ℝ
  /-- Uniform positive lower bound on $\rho$. -/
  rMin : ℝ
  /-- Uniform upper bound on $\rho$. -/
  rMax : ℝ
  /-- Uniform bound on $\|\mathrm{D}\rho(\theta)\|$ for $\|\theta\| = 1$. -/
  M : ℝ
  /-- Positivity of `rMin`. -/
  hrMin_pos : 0 < rMin
  /-- Ordering `rMin ≤ rMax`. -/
  hrMin_le_rMax : rMin ≤ rMax
  /-- Nonnegativity of `M`. -/
  hM_nonneg : 0 ≤ M
  /-- Smoothness of `ρ` away from the origin. -/
  hρ_contDiffOn : ContDiffOn ℝ ∞ ρ ({(0 : Euclid3)}ᶜ)
  /-- Positive homogeneity of degree $0$: `ρ (t • x) = ρ x` for `t > 0`, `x ≠ 0`. -/
  hρ_hom : ∀ t : ℝ, 0 < t → ∀ x : Euclid3, x ≠ 0 → ρ (t • x) = ρ x
  /-- Lower bound `rMin ≤ ρ x` for `x ≠ 0`. -/
  hρ_lo : ∀ x : Euclid3, x ≠ 0 → rMin ≤ ρ x
  /-- Upper bound `ρ x ≤ rMax` for `x ≠ 0`. -/
  hρ_hi : ∀ x : Euclid3, x ≠ 0 → ρ x ≤ rMax
  /-- Angular gradient bound `‖fderiv ℝ ρ θ‖ ≤ M` for `‖θ‖ = 1`. -/
  hρ_fderiv : ∀ θ : Euclid3, ‖θ‖ = 1 → ‖fderiv ℝ ρ θ‖ ≤ M

namespace SmoothStarDomain

variable (D : SmoothStarDomain)

/-- Positive upper bound `0 < D.rMax`. -/
lemma rMax_pos : 0 < D.rMax := D.hrMin_pos.trans_le D.hrMin_le_rMax

/-- Positivity of `D.ρ x` for `x ≠ 0`. -/
lemma ρ_pos {x : Euclid3} (hx : x ≠ 0) : 0 < D.ρ x :=
  D.hrMin_pos.trans_le (D.hρ_lo x hx)

/-- Nonvanishing of `D.ρ x` for `x ≠ 0`. -/
lemma ρ_ne_zero {x : Euclid3} (hx : x ≠ 0) : D.ρ x ≠ 0 := (D.ρ_pos hx).ne'

/-- `D.ρ` is differentiable at every `x ≠ 0`. -/
lemma differentiableAt_ρ {x : Euclid3} (hx : x ≠ 0) : DifferentiableAt ℝ D.ρ x :=
  (D.hρ_contDiffOn.differentiableOn (by simp) x hx).differentiableAt
    (isOpen_compl_singleton.mem_nhds hx)

/-- Scaling of `fderiv ℝ D.ρ` under positive dilations:
`fderiv ℝ D.ρ (t • x) = t⁻¹ • fderiv ℝ D.ρ x`. -/
lemma fderiv_ρ_smul {t : ℝ} (ht : 0 < t) {x : Euclid3} (hx : x ≠ 0) :
    fderiv ℝ D.ρ (t • x) = t⁻¹ • fderiv ℝ D.ρ x := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  have hev : (fun y : Euclid3 ↦ D.ρ (t • y)) =ᶠ[𝓝 x] D.ρ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact D.hρ_hom t ht y hy
  have hcomp : HasFDerivAt (fun y : Euclid3 ↦ D.ρ (t • y))
      ((fderiv ℝ D.ρ (t • x)).comp (t • ContinuousLinearMap.id ℝ Euclid3)) x :=
    (D.differentiableAt_ρ htx).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul t)
  have h1 : (fderiv ℝ D.ρ (t • x)).comp (t • ContinuousLinearMap.id ℝ Euclid3) =
      fderiv ℝ D.ρ x := by
    rw [← hcomp.fderiv, hev.fderiv_eq]
  ext v
  have h2 := DFunLike.congr_fun h1 (t⁻¹ • v)
  simp only [comp_apply, smul_apply, id_apply, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
    map_smul] at h2
  simpa only [smul_apply] using h2

/-- Scaling of `gradReal D.ρ` under positive dilations. -/
lemma gradReal_ρ_smul {t : ℝ} (ht : 0 < t) {x : Euclid3} (hx : x ≠ 0) :
    gradReal D.ρ (t • x) = t⁻¹ • gradReal D.ρ x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_smul_left, inner_gradReal_eq_fderiv, inner_gradReal_eq_fderiv,
    D.fderiv_ρ_smul ht hx, smul_apply, smul_eq_mul, conj_trivial]

/-- Norm bound `‖fderiv ℝ D.ρ x‖ ≤ D.M / ‖x‖` for every `x ≠ 0`. -/
lemma norm_fderiv_ρ_le {x : Euclid3} (hx : x ≠ 0) :
    ‖fderiv ℝ D.ρ x‖ ≤ D.M / ‖x‖ := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set θ : Euclid3 := ‖x‖⁻¹ • x
  have hθ : ‖θ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
  have hθ0 : θ ≠ 0 := by intro h0; rw [h0, norm_zero] at hθ; norm_num at hθ
  have hx_eq : x = ‖x‖ • θ := by
    simp [θ, smul_smul, mul_inv_cancel₀ hxn.ne']
  conv_lhs => rw [hx_eq, D.fderiv_ρ_smul hxn hθ0]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (D.hρ_fderiv θ hθ) hxn.le

/-- Euler's radial identity for degree-$0$ homogeneous `D.ρ`: `fderiv ℝ D.ρ x x = 0`. -/
lemma fderiv_ρ_self_eq_zero {x : Euclid3} (hx : x ≠ 0) : fderiv ℝ D.ρ x x = 0 := by
  have hev : (fun t : ℝ ↦ D.ρ (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ D.ρ x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact D.hρ_hom t ht x hx
  have h1 : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 : HasDerivAt (fun t : ℝ ↦ D.ρ (t • x)) (fderiv ℝ D.ρ ((1 : ℝ) • x) x) 1 :=
    (D.differentiableAt_ρ (by simpa using hx)).hasFDerivAt.comp_hasDerivAt 1 h1
  have h3 : HasDerivAt (fun t : ℝ ↦ D.ρ (t • x)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (D.ρ x)).congr_of_eventuallyEq hev
  simpa using h2.unique h3

/-- Orthogonality of `gradReal D.ρ x` and `x` for `x ≠ 0`. -/
lemma inner_gradReal_ρ_self_eq_zero {x : Euclid3} (hx : x ≠ 0) :
    ⟪gradReal D.ρ x, x⟫_ℝ = 0 := by
  rw [inner_gradReal_eq_fderiv, D.fderiv_ρ_self_eq_zero hx]

/-- Lipschitz bound on `D.ρ` along any segment staying at distance `≥ c > 0` from the origin. -/
lemma abs_ρ_sub_le_on_segment {x y : Euclid3} {c : ℝ} (hc : 0 < c)
    (hnorm : ∀ z ∈ segment ℝ x y, c ≤ ‖z‖) :
    |D.ρ x - D.ρ y| ≤ (D.M / c) * ‖x - y‖ := by
  have hsub : segment ℝ x y ⊆ ({(0 : Euclid3)}ᶜ) := fun z hz h0 ↦ by
    have := hnorm z hz; rw [h0, norm_zero] at this; linarith
  have h1 := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := D.ρ) (f' := fderiv ℝ D.ρ) (C := D.M / c)
    (fun z hz ↦ (D.differentiableAt_ρ (hsub hz)).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ (D.norm_fderiv_ρ_le (hsub hz)).trans
      (div_le_div_of_nonneg_left D.hM_nonneg hc (hnorm z hz)))
    (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
  simpa only [Real.norm_eq_abs] using h1

/-- Radial gauge $\phi(x) = \|x\| / \rho(x)$ (zero at $0$). -/
def gauge (x : Euclid3) : ℝ := ‖x‖ / D.ρ x

/-- Evaluation of `SmoothStarDomain.gauge`. -/
lemma gauge_apply (x : Euclid3) : D.gauge x = ‖x‖ / D.ρ x := by rfl

@[simp] lemma gauge_zero : D.gauge 0 = 0 := by
  rw [gauge_apply, norm_zero, zero_div]

lemma gauge_nonneg (x : Euclid3) : 0 ≤ D.gauge x := by
  by_cases hx : x = 0
  · rw [hx, gauge_zero]
  · exact div_nonneg (norm_nonneg x) (D.ρ_pos hx).le

lemma gauge_smul {t : ℝ} (ht : 0 < t) (x : Euclid3) : D.gauge (t • x) = t * D.gauge x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [gauge_apply, gauge_apply, norm_smul, Real.norm_of_nonneg ht.le, D.hρ_hom t ht x hx,
      mul_div_assoc]

lemma gauge_le_div_rMin (x : Euclid3) : D.gauge x ≤ ‖x‖ / D.rMin := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [gauge_apply]
    exact div_le_div_of_nonneg_left (norm_nonneg x) D.hrMin_pos (D.hρ_lo x hx)

lemma div_rMax_le_gauge (x : Euclid3) : ‖x‖ / D.rMax ≤ D.gauge x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [gauge_apply]
    exact div_le_div_of_nonneg_left (norm_nonneg x) (D.ρ_pos hx) (D.hρ_hi x hx)

lemma contDiffOn_gauge : ContDiffOn ℝ ∞ D.gauge ({(0 : Euclid3)}ᶜ) := by
  have hnorm : ContDiffOn ℝ ∞ (fun x : Euclid3 ↦ ‖x‖) ({(0 : Euclid3)}ᶜ) :=
    fun x hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt
  exact hnorm.div D.hρ_contDiffOn fun x hx ↦ D.ρ_ne_zero hx

lemma continuous_gauge : Continuous D.gauge := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε * D.rMin, mul_pos hε D.hrMin_pos, fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    rw [gauge_zero, Real.dist_eq, sub_zero, abs_of_nonneg (D.gauge_nonneg y)]
    calc D.gauge y ≤ ‖y‖ / D.rMin := D.gauge_le_div_rMin y
      _ < (ε * D.rMin) / D.rMin := div_lt_div_of_pos_right hy D.hrMin_pos
      _ = ε := mul_div_cancel_right₀ ε D.hrMin_pos.ne'
  · exact D.contDiffOn_gauge.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hx)

lemma differentiableAt_gauge {x : Euclid3} (hx : x ≠ 0) : DifferentiableAt ℝ D.gauge x :=
  (D.contDiffOn_gauge.differentiableOn (by simp) x hx).differentiableAt
    (isOpen_compl_singleton.mem_nhds hx)

/-- Explicit formula for `gradReal D.gauge x` at `x ≠ 0`:
$\nabla\phi(x) = \rho(x)^{-1} (\|x\|^{-1} x) - (\|x\| / \rho(x)^2) \nabla\rho(x)$. -/
lemma gradReal_gauge_eq {x : Euclid3} (hx : x ≠ 0) :
    gradReal D.gauge x =
      (D.ρ x)⁻¹ • (‖x‖⁻¹ • x) - (‖x‖ / D.ρ x ^ 2) • gradReal D.ρ x := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : HasFDerivAt (fun y : Euclid3 ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hcomp := (Real.hasDerivAt_sqrt (pow_pos hxn 2).ne').comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have heq : (Real.sqrt ∘ fun y : Euclid3 ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ := by
      ext y; exact Real.sqrt_sq (norm_nonneg y)
    rw [heq, Real.sqrt_sq hxn.le] at hcomp
    convert hcomp using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
    field_simp [hxn.ne']; ring
  have hinv := (hasDerivAt_inv (D.ρ_ne_zero hx)).comp_hasFDerivAt x
    (D.differentiableAt_ρ hx).hasFDerivAt
  have hprod := hnorm.fun_mul hinv
  dsimp only [Function.comp_apply] at hprod
  have hgauge_eq : D.gauge = fun y : Euclid3 ↦ ‖y‖ * (D.ρ y)⁻¹ := by
    ext y; rw [gauge_apply, div_eq_mul_inv]
  rw [← hgauge_eq] at hprod
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradReal_eq_fderiv, hprod.fderiv, inner_sub_left, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_gradReal_eq_fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, conj_trivial]
  have hρne : D.ρ x ≠ 0 := D.ρ_ne_zero hx
  field_simp [hρne]; ring

/-- `gradReal D.gauge` is homogeneous of degree $0$ along positive rays. -/
lemma gradReal_gauge_smul {t : ℝ} (ht : 0 < t) {x : Euclid3} (hx : x ≠ 0) :
    gradReal D.gauge (t • x) = gradReal D.gauge x := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  rw [D.gradReal_gauge_eq htx, D.gradReal_gauge_eq hx, D.hρ_hom t ht x hx,
    D.gradReal_ρ_smul ht hx, norm_smul, Real.norm_of_nonneg ht.le]
  have h1 : (t * ‖x‖)⁻¹ • (t • x) = ‖x‖⁻¹ • x := by
    rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  have h2 : (t * ‖x‖ / D.ρ x ^ 2) • (t⁻¹ • gradReal D.ρ x) =
      (‖x‖ / D.ρ x ^ 2) • gradReal D.ρ x := by
    rw [smul_smul]; congr 1; field_simp [ht.ne']
  rw [h1, h2]

/-- Euler's radial identity for degree-$1$ homogeneous `D.gauge`:
`⟪x, gradReal D.gauge x⟫ = D.gauge x`. -/
lemma inner_self_gradReal_gauge {x : Euclid3} (hx : x ≠ 0) :
    ⟪x, gradReal D.gauge x⟫_ℝ = D.gauge x := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [D.gradReal_gauge_eq hx, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (gradReal D.ρ x) x,
    D.inner_gradReal_ρ_self_eq_zero hx, mul_zero, sub_zero, gauge_apply]
  field_simp [hxn]

/-- Pythagorean norm formula for `gradReal D.gauge x` ($x \ne 0$):
$\|\nabla\phi(x)\|^2 = \rho(x)^{-2} + \|x\|^2 \|\nabla\rho(x)\|^2 / \rho(x)^4$. -/
lemma norm_gradReal_gauge_sq {x : Euclid3} (hx : x ≠ 0) :
    ‖gradReal D.gauge x‖ ^ 2 =
      (D.ρ x)⁻¹ ^ 2 + (‖x‖ / D.ρ x ^ 2) ^ 2 * ‖gradReal D.ρ x‖ ^ 2 := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
  have horth : ⟪(D.ρ x)⁻¹ • (‖x‖⁻¹ • x),
      (‖x‖ / D.ρ x ^ 2) • gradReal D.ρ x⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_left, inner_smul_right,
      real_inner_comm (gradReal D.ρ x) x, D.inner_gradReal_ρ_self_eq_zero hx]
    simp
  rw [D.gradReal_gauge_eq hx, norm_sub_sq_real, horth, mul_zero, sub_zero, norm_smul, hunit,
    mul_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (D.ρ_pos hx).le),
    Real.norm_of_nonneg (div_nonneg hxn.le (sq_nonneg _)), mul_pow]

lemma norm_gradReal_gauge_ge {x : Euclid3} (hx : x ≠ 0) :
    D.rMax⁻¹ ≤ ‖gradReal D.gauge x‖ := by
  have hsq : (D.rMax⁻¹) ^ 2 ≤ ‖gradReal D.gauge x‖ ^ 2 := by
    rw [D.norm_gradReal_gauge_sq hx]
    have h2 : (D.rMax⁻¹) ^ 2 ≤ (D.ρ x)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr D.rMax_pos.le)
        (inv_anti₀ (D.ρ_pos hx) (D.hρ_hi x hx)) 2
    nlinarith [sq_nonneg (‖x‖ / D.ρ x ^ 2), sq_nonneg ‖gradReal D.ρ x‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

lemma norm_gradReal_gauge_pos {x : Euclid3} (hx : x ≠ 0) : 0 < ‖gradReal D.gauge x‖ :=
  (inv_pos.mpr D.rMax_pos).trans_le (D.norm_gradReal_gauge_ge hx)

lemma norm_gradReal_gauge_le {x : Euclid3} (hx : x ≠ 0) :
    ‖gradReal D.gauge x‖ ≤ Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2 := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hρ : D.rMin ≤ D.ρ x := D.hρ_lo x hx
  have hgradρ : ‖x‖ * ‖gradReal D.ρ x‖ ≤ D.M := by
    rw [norm_gradReal_eq_norm_fderiv]
    calc ‖x‖ * ‖fderiv ℝ D.ρ x‖ ≤ ‖x‖ * (D.M / ‖x‖) :=
          mul_le_mul_of_nonneg_left (D.norm_fderiv_ρ_le hx) hxn.le
      _ = D.M := mul_div_cancel₀ D.M hxn.ne'
  have hsq :
      ‖gradReal D.gauge x‖ ^ 2 ≤ (Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2) ^ 2 := by
    rw [D.norm_gradReal_gauge_sq hx, div_pow (Real.sqrt _),
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h1 : (D.ρ x)⁻¹ ^ 2 ≤ D.rMin⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (D.ρ_pos hx).le) (inv_anti₀ D.hrMin_pos hρ) 2
    have h2 : (‖x‖ / D.ρ x ^ 2) ^ 2 * ‖gradReal D.ρ x‖ ^ 2 ≤ D.M ^ 2 / D.rMin ^ 4 := by
      rw [show (‖x‖ / D.ρ x ^ 2) ^ 2 * ‖gradReal D.ρ x‖ ^ 2 =
        (‖x‖ * ‖gradReal D.ρ x‖) ^ 2 / D.ρ x ^ 4 by ring]
      have hnum : (‖x‖ * ‖gradReal D.ρ x‖) ^ 2 ≤ D.M ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hxn.le (norm_nonneg _)) hgradρ 2
      have hden : D.rMin ^ 4 ≤ D.ρ x ^ 4 := pow_le_pow_left₀ D.hrMin_pos.le hρ 4
      calc (‖x‖ * ‖gradReal D.ρ x‖) ^ 2 / D.ρ x ^ 4
          ≤ D.M ^ 2 / D.ρ x ^ 4 := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ D.M ^ 2 / D.rMin ^ 4 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos D.hrMin_pos 4) hden
    have hsum : D.rMin⁻¹ ^ 2 + D.M ^ 2 / D.rMin ^ 4 =
        (D.rMin ^ 2 + D.M ^ 2) / (D.rMin ^ 2) ^ 2 := by field_simp [D.hrMin_pos.ne']
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hsq

/-- The open star-shaped domain $D = \{x \in \mathbb{R}^3 \mid \phi(x) < 1\}$. -/
def openSet : Set Euclid3 := {x : Euclid3 | D.gauge x < 1}

lemma mem_openSet_iff {x : Euclid3} : x ∈ D.openSet ↔ D.gauge x < 1 := by rfl

lemma mem_openSet_iff_norm_lt {x : Euclid3} (hx : x ≠ 0) :
    x ∈ D.openSet ↔ ‖x‖ < D.ρ x := by
  rw [mem_openSet_iff, gauge_apply, div_lt_one (D.ρ_pos hx)]

lemma zero_mem_openSet : (0 : Euclid3) ∈ D.openSet := by
  rw [mem_openSet_iff, gauge_zero]; exact zero_lt_one

lemma isOpen_openSet : IsOpen D.openSet :=
  isOpen_Iio.preimage D.continuous_gauge

lemma ball_rMin_subset : ball (0 : Euclid3) D.rMin ⊆ D.openSet := fun x hx ↦ by
  rw [mem_ball_zero_iff] at hx
  rw [mem_openSet_iff]
  calc D.gauge x ≤ ‖x‖ / D.rMin := D.gauge_le_div_rMin x
    _ < D.rMin / D.rMin := div_lt_div_of_pos_right hx D.hrMin_pos
    _ = 1 := div_self D.hrMin_pos.ne'

lemma openSet_subset_ball_rMax : D.openSet ⊆ ball (0 : Euclid3) D.rMax := fun x hx ↦ by
  rw [mem_ball_zero_iff]
  have h1 := (D.div_rMax_le_gauge x).trans_lt hx
  rwa [div_lt_one D.rMax_pos] at h1

lemma isBounded_openSet : Bornology.IsBounded D.openSet :=
  isBounded_ball.subset D.openSet_subset_ball_rMax

lemma closure_openSet_eq : closure D.openSet = {x : Euclid3 | D.gauge x ≤ 1} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x hx ↦ le_of_lt (D.mem_openSet_iff.mp hx))
      (isClosed_Iic.preimage D.continuous_gauge)
  · intro x hx
    rw [mem_ofPred_eq] at hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact subset_closure hlt
    · rw [Metric.mem_closure_iff]
      intro ε hε
      have hne : x ≠ 0 := by intro h0; rw [h0, gauge_zero] at heq; norm_num at heq
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hne
      set t : ℝ := max (1 / 2) (1 - ε / (2 * ‖x‖))
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have ht_lt : t < 1 := max_lt (by norm_num) (by linarith [div_pos hε (mul_pos two_pos hxn)])
      refine ⟨t • x, ?_, ?_⟩
      · rw [mem_openSet_iff, D.gauge_smul ht_pos, heq, mul_one]; exact ht_lt
      · rw [dist_eq_norm, show x - t • x = (1 - t) • x by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt.le)]
        have h1mt : 1 - t ≤ ε / (2 * ‖x‖) := by
          linarith [le_max_right (1 / 2 : ℝ) (1 - ε / (2 * ‖x‖))]
        calc (1 - t) * ‖x‖ ≤ (ε / (2 * ‖x‖)) * ‖x‖ :=
              mul_le_mul_of_nonneg_right h1mt hxn.le
          _ = ε / 2 := by field_simp [hxn.ne']
          _ < ε := half_lt_self hε

lemma frontier_openSet_eq : frontier D.openSet = {x : Euclid3 | D.gauge x = 1} := by
  rw [D.isOpen_openSet.frontier_eq, D.closure_openSet_eq]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_openSet_iff, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

lemma isCompact_closure_openSet : IsCompact (closure D.openSet) :=
  (isCompact_closedBall (0 : Euclid3) D.rMax).of_isClosed_subset isClosed_closure
    (closure_minimal (D.openSet_subset_ball_rMax.trans ball_subset_closedBall) isClosed_closedBall)

lemma isCompact_frontier_openSet : IsCompact (frontier D.openSet) :=
  D.isCompact_closure_openSet.of_isClosed_subset isClosed_frontier frontier_subset_closure

lemma frontier_subset_compl_zero : frontier D.openSet ⊆ ({(0 : Euclid3)}ᶜ) := fun x hx h0 ↦ by
  rw [D.frontier_openSet_eq, mem_ofPred_eq, h0, gauge_zero] at hx
  norm_num at hx

lemma norm_eq_ρ_of_mem_frontier {x : Euclid3} (hx : x ∈ frontier D.openSet) :
    ‖x‖ = D.ρ x := by
  have hne : x ≠ 0 := D.frontier_subset_compl_zero hx
  rw [D.frontier_openSet_eq, mem_ofPred_eq, gauge_apply,
    div_eq_one_iff_eq (D.ρ_ne_zero hne)] at hx
  exact hx

lemma norm_ge_rMin_of_mem_frontier {x : Euclid3} (hx : x ∈ frontier D.openSet) :
    D.rMin ≤ ‖x‖ := by
  rw [D.norm_eq_ρ_of_mem_frontier hx]
  exact D.hρ_lo x (D.frontier_subset_compl_zero hx)

lemma norm_le_rMax_of_mem_frontier {x : Euclid3} (hx : x ∈ frontier D.openSet) :
    ‖x‖ ≤ D.rMax := by
  rw [D.norm_eq_ρ_of_mem_frontier hx]
  exact D.hρ_hi x (D.frontier_subset_compl_zero hx)

/-- Positive radial dilation `t • D` of a `SmoothStarDomain`. -/
def scale {t : ℝ} (ht : 0 < t) : SmoothStarDomain where
  ρ := fun x ↦ t * D.ρ x
  rMin := t * D.rMin
  rMax := t * D.rMax
  M := t * D.M
  hrMin_pos := mul_pos ht D.hrMin_pos
  hrMin_le_rMax := mul_le_mul_of_nonneg_left D.hrMin_le_rMax ht.le
  hM_nonneg := mul_nonneg ht.le D.hM_nonneg
  hρ_contDiffOn := contDiffOn_const.mul D.hρ_contDiffOn
  hρ_hom := fun s hs x hx ↦ by rw [D.hρ_hom s hs x hx]
  hρ_lo := fun x hx ↦ mul_le_mul_of_nonneg_left (D.hρ_lo x hx) ht.le
  hρ_hi := fun x hx ↦ mul_le_mul_of_nonneg_left (D.hρ_hi x hx) ht.le
  hρ_fderiv := fun θ hθ ↦ by
    have hθ0 : θ ≠ 0 := by intro h0; rw [h0, norm_zero] at hθ; norm_num at hθ
    have hfd : fderiv ℝ (fun y ↦ t * D.ρ y) θ = t • fderiv ℝ D.ρ θ :=
      ((D.differentiableAt_ρ hθ0).hasFDerivAt.const_mul t).fderiv
    rw [hfd, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (D.hρ_fderiv θ hθ) ht.le

lemma scale_gauge_eq {t : ℝ} (ht : 0 < t) (x : Euclid3) :
    (D.scale ht).gauge x = D.gauge x / t := by
  simp only [gauge_apply, scale]
  ring

lemma scale_openSet_eq {t : ℝ} (ht : 0 < t) :
    (D.scale ht).openSet = {x : Euclid3 | D.gauge x < t} := by
  ext x
  rw [mem_openSet_iff, D.scale_gauge_eq ht, div_lt_one ht, mem_ofPred_eq]

lemma closure_scale_subset_openSet {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    closure (D.scale ht0).openSet ⊆ D.openSet := fun x hx ↦ by
  rw [(D.scale ht0).closure_openSet_eq, mem_ofPred_eq, D.scale_gauge_eq ht0,
    div_le_one ht0] at hx
  exact hx.trans_lt ht1

lemma gradReal_scale_gauge {t : ℝ} (ht : 0 < t) {x : Euclid3} (hx : x ≠ 0) :
    gradReal (D.scale ht).gauge x = t⁻¹ • gradReal D.gauge x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_smul_left, inner_gradReal_eq_fderiv, inner_gradReal_eq_fderiv, conj_trivial]
  have hfun : (D.scale ht).gauge = fun y ↦ t⁻¹ * D.gauge y := by
    ext y; rw [D.scale_gauge_eq ht, div_eq_inv_mul]
  rw [hfun, ((D.differentiableAt_gauge hx).hasFDerivAt.const_mul t⁻¹).fderiv, smul_apply,
    smul_eq_mul]

/-! ### Boundary parametrization, outward unit normal, and surface measure -/

/-- Radial boundary parametrization $\theta \mapsto \rho(\theta)\theta$ from $S^2$ to
$\partial D$. -/
def bdryMap (θ : sphere (0 : Euclid3) 1) : Euclid3 := D.ρ θ • (θ : Euclid3)

lemma bdryMap_apply (θ : sphere (0 : Euclid3) 1) :
    D.bdryMap θ = D.ρ θ • (θ : Euclid3) := by rfl

lemma sphere_ne_zero (θ : sphere (0 : Euclid3) 1) : (θ : Euclid3) ≠ 0 := by
  intro h0
  have h1 : ‖(θ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  rw [h0, norm_zero] at h1
  norm_num at h1

lemma bdryMap_mem_frontier (θ : sphere (0 : Euclid3) 1) :
    D.bdryMap θ ∈ frontier D.openSet := by
  have hθ0 : (θ : Euclid3) ≠ 0 := sphere_ne_zero θ
  have hθ1 : ‖(θ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  rw [D.frontier_openSet_eq, mem_ofPred_eq, bdryMap_apply, D.gauge_smul (D.ρ_pos hθ0),
    gauge_apply, hθ1, mul_one_div_cancel (D.ρ_ne_zero hθ0)]

lemma continuous_bdryMap : Continuous D.bdryMap := by
  have hρc : Continuous fun θ : sphere (0 : Euclid3) 1 ↦ D.ρ θ :=
    D.hρ_contDiffOn.continuousOn.comp_continuous continuous_subtype_val sphere_ne_zero
  exact hρc.smul continuous_subtype_val

lemma injective_bdryMap : Function.Injective D.bdryMap := by
  intro θ₁ θ₂ h
  have h1 : ‖D.bdryMap θ₁‖ = D.ρ θ₁ := by
    rw [bdryMap_apply, norm_smul, Real.norm_of_nonneg (D.ρ_pos (sphere_ne_zero θ₁)).le,
      mem_sphere_zero_iff_norm.mp θ₁.2, mul_one]
  have h2 : ‖D.bdryMap θ₂‖ = D.ρ θ₂ := by
    rw [bdryMap_apply, norm_smul, Real.norm_of_nonneg (D.ρ_pos (sphere_ne_zero θ₂)).le,
      mem_sphere_zero_iff_norm.mp θ₂.2, mul_one]
  have hρ_eq : D.ρ θ₁ = D.ρ θ₂ := by rw [← h1, ← h2, h]
  have hsmul : D.ρ θ₁ • (θ₁ : Euclid3) = D.ρ θ₁ • (θ₂ : Euclid3) := by
    simpa only [bdryMap_apply, hρ_eq] using h
  exact Subtype.ext (smul_right_injective Euclid3 (D.ρ_ne_zero (sphere_ne_zero θ₁)) hsmul)

lemma range_bdryMap : range D.bdryMap = frontier D.openSet := by
  apply Subset.antisymm
  · rintro _ ⟨θ, rfl⟩; exact D.bdryMap_mem_frontier θ
  · intro x hx
    have hne : x ≠ 0 := D.frontier_subset_compl_zero hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hne
    refine ⟨⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
        inv_mul_cancel₀ hxn.ne']⟩, ?_⟩
    rw [bdryMap_apply]
    change D.ρ (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x) = x
    rw [D.hρ_hom ‖x‖⁻¹ (inv_pos.mpr hxn) x hne, ← D.norm_eq_ρ_of_mem_frontier hx,
      smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]

lemma measurableEmbedding_bdryMap : MeasurableEmbedding D.bdryMap :=
  (D.continuous_bdryMap.isClosedEmbedding D.injective_bdryMap).measurableEmbedding

/-- Global lower bi-Lipschitz bound for `D.bdryMap`:
`D.rMin * ‖θ₁ - θ₂‖ ≤ ‖D.bdryMap θ₁ - D.bdryMap θ₂‖`. -/
lemma bdryMap_dist_lower (θ₁ θ₂ : sphere (0 : Euclid3) 1) :
    D.rMin * ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ ≤
      ‖D.bdryMap θ₁ - D.bdryMap θ₂‖ := by
  have h1 : ‖(θ₁ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₁.2
  have h2 : ‖(θ₂ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₂.2
  have hρ1 : D.rMin ≤ D.ρ θ₁ := D.hρ_lo θ₁ (sphere_ne_zero θ₁)
  have hρ2 : D.rMin ≤ D.ρ θ₂ := D.hρ_lo θ₂ (sphere_ne_zero θ₂)
  have hid : ‖D.bdryMap θ₁ - D.bdryMap θ₂‖ ^ 2 =
      (D.ρ θ₁ - D.ρ θ₂) ^ 2 +
        D.ρ θ₁ * D.ρ θ₂ * ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ ^ 2 := by
    rw [bdryMap_apply, bdryMap_apply, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (D.ρ_pos (sphere_ne_zero θ₁)).le,
      Real.norm_of_nonneg (D.ρ_pos (sphere_ne_zero θ₂)).le, h1, h2, mul_one, mul_one,
      inner_smul_left, inner_smul_right, conj_trivial]
    ring
  have hsq : (D.rMin * ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖) ^ 2 ≤
      ‖D.bdryMap θ₁ - D.bdryMap θ₂‖ ^ 2 := by
    rw [hid, mul_pow]
    have hprod : D.rMin ^ 2 ≤ D.ρ θ₁ * D.ρ θ₂ := by nlinarith [D.hrMin_pos]
    nlinarith [sq_nonneg (D.ρ θ₁ - D.ρ θ₂),
      sq_nonneg ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Global upper bi-Lipschitz bound for `D.bdryMap`:
`‖D.bdryMap θ₁ - D.bdryMap θ₂‖ ≤ (2 * D.M + 2 * D.rMax) * ‖θ₁ - θ₂‖`. -/
lemma bdryMap_dist_upper (θ₁ θ₂ : sphere (0 : Euclid3) 1) :
    ‖D.bdryMap θ₁ - D.bdryMap θ₂‖ ≤
      (2 * D.M + 2 * D.rMax) * ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ := by
  have h1 : ‖(θ₁ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₁.2
  have h2 : ‖(θ₂ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₂.2
  have hρ_diff : |D.ρ θ₁ - D.ρ θ₂| ≤
      (2 * D.M + D.rMax) * ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ := by
    by_cases hle : ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ ≤ 1
    · have hseg :
          ∀ z ∈ segment ℝ (θ₁ : Euclid3) (θ₂ : Euclid3), (1 / 2 : ℝ) ≤ ‖z‖ := by
        rintro z ⟨a, b, ha, hb, hab, rfl⟩
        have hsq :
            (1 / 2 : ℝ) ^ 2 ≤ ‖a • (θ₁ : Euclid3) + b • (θ₂ : Euclid3)‖ ^ 2 := by
          have hin : 2 * ⟪(θ₁ : Euclid3), (θ₂ : Euclid3)⟫_ℝ =
              2 - ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ ^ 2 := by
            rw [norm_sub_sq_real, h1, h2]; ring
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb, h1, h2, mul_one, mul_one, inner_smul_left, inner_smul_right,
            conj_trivial]
          have hnorm_sq : ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg ((θ₁ : Euclid3) - (θ₂ : Euclid3))]
          have h4ab : 4 * a * b ≤ 1 := by nlinarith [sq_nonneg (a - b)]
          nlinarith
        exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
      have hlip := D.abs_ρ_sub_le_on_segment (by norm_num : (0 : ℝ) < 1 / 2) hseg
      rw [show D.M / (1 / 2 : ℝ) = 2 * D.M by ring] at hlip
      nlinarith [D.rMax_pos, norm_nonneg ((θ₁ : Euclid3) - (θ₂ : Euclid3))]
    · push Not at hle
      have habs : |D.ρ θ₁ - D.ρ θ₂| ≤ D.rMax := by
        rw [abs_le]
        constructor <;> linarith [D.ρ_pos (sphere_ne_zero θ₁), D.ρ_pos (sphere_ne_zero θ₂),
          D.hρ_hi θ₁ (sphere_ne_zero θ₁), D.hρ_hi θ₂ (sphere_ne_zero θ₂)]
      nlinarith [D.hM_nonneg, D.rMax_pos]
  have hsplit : D.bdryMap θ₁ - D.bdryMap θ₂ =
      (D.ρ θ₁ - D.ρ θ₂) • (θ₁ : Euclid3) +
        D.ρ θ₂ • ((θ₁ : Euclid3) - (θ₂ : Euclid3)) := by
    simp only [bdryMap_apply, sub_smul, smul_sub]; abel
  calc ‖D.bdryMap θ₁ - D.bdryMap θ₂‖
      ≤ ‖(D.ρ θ₁ - D.ρ θ₂) • (θ₁ : Euclid3)‖ +
          ‖D.ρ θ₂ • ((θ₁ : Euclid3) - (θ₂ : Euclid3))‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ = |D.ρ θ₁ - D.ρ θ₂| + D.ρ θ₂ * ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, h1, mul_one,
          Real.norm_of_nonneg (D.ρ_pos (sphere_ne_zero θ₂)).le]
    _ ≤ (2 * D.M + D.rMax) * ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ +
          D.rMax * ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ := by
        gcongr; exact D.hρ_hi θ₂ (sphere_ne_zero θ₂)
    _ = (2 * D.M + 2 * D.rMax) * ‖(θ₁ : Euclid3) - (θ₂ : Euclid3)‖ := by ring

/-- Outward unit normal vector field $\nu_D(x) = \nabla\phi(x) / \|\nabla\phi(x)\|$ on
$\mathbb{R}^3 \setminus \{0\}$ (and $0$ at the origin). -/
def outwardNormal (x : Euclid3) : Euclid3 :=
  ‖gradReal D.gauge x‖⁻¹ • gradReal D.gauge x

lemma outwardNormal_apply (x : Euclid3) :
    D.outwardNormal x = ‖gradReal D.gauge x‖⁻¹ • gradReal D.gauge x := by rfl

lemma outwardNormal_smul {t : ℝ} (ht : 0 < t) {x : Euclid3} (hx : x ≠ 0) :
    D.outwardNormal (t • x) = D.outwardNormal x := by
  rw [outwardNormal_apply, outwardNormal_apply, D.gradReal_gauge_smul ht hx]

lemma norm_outwardNormal {x : Euclid3} (hx : x ≠ 0) : ‖D.outwardNormal x‖ = 1 := by
  have hpos : 0 < ‖gradReal D.gauge x‖ := D.norm_gradReal_gauge_pos hx
  rw [outwardNormal_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

lemma contDiffOn_outwardNormal : ContDiffOn ℝ ∞ D.outwardNormal ({(0 : Euclid3)}ᶜ) := by
  have hgrad : ContDiffOn ℝ ∞ (gradReal D.gauge) ({(0 : Euclid3)}ᶜ) :=
    contDiffOn_gradReal isOpen_compl_singleton D.contDiffOn_gauge (by simp)
  have hnorm : ContDiffOn ℝ ∞ (fun x ↦ ‖gradReal D.gauge x‖) ({(0 : Euclid3)}ᶜ) :=
    fun x hx ↦
      (contDiffAt_norm ℝ (norm_pos_iff.mp (D.norm_gradReal_gauge_pos hx))).comp_contDiffWithinAt
        x (hgrad x hx)
  exact (hnorm.inv fun x hx ↦ (D.norm_gradReal_gauge_pos hx).ne').smul hgrad

lemma scale_outwardNormal {t : ℝ} (ht : 0 < t) {x : Euclid3} (hx : x ≠ 0) :
    (D.scale ht).outwardNormal x = D.outwardNormal x := by
  rw [outwardNormal_apply, outwardNormal_apply, D.gradReal_scale_gauge ht hx, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_inv, inv_inv, smul_smul]
  congr 1
  field_simp [ht.ne', (D.norm_gradReal_gauge_pos hx).ne']

/-- Uniform star-shapedness lower bound on $\langle x, \nu_D(x) \rangle$ on $\partial D$. -/
lemma inner_self_outwardNormal_ge {x : Euclid3} (hx : x ∈ frontier D.openSet) :
    D.rMin ^ 2 / Real.sqrt (D.rMin ^ 2 + D.M ^ 2) ≤ ⟪x, D.outwardNormal x⟫_ℝ := by
  have hne : x ≠ 0 := D.frontier_subset_compl_zero hx
  have hgx : D.gauge x = 1 := by rwa [D.frontier_openSet_eq] at hx
  rw [outwardNormal_apply, inner_smul_right, D.inner_self_gradReal_gauge hne, hgx, mul_one]
  have hle := D.norm_gradReal_gauge_le hne
  have hinv := inv_anti₀ (D.norm_gradReal_gauge_pos hne) hle
  rwa [inv_div] at hinv

/-- Surface area Jacobian $J_\rho(\theta) = \rho(\theta)^3 \|\nabla\phi(\theta)\|$ on $S^2$. -/
def surfaceJacobian (θ : sphere (0 : Euclid3) 1) : ℝ :=
  D.ρ θ ^ 3 * ‖gradReal D.gauge θ‖

lemma surfaceJacobian_apply (θ : sphere (0 : Euclid3) 1) :
    D.surfaceJacobian θ = D.ρ θ ^ 3 * ‖gradReal D.gauge θ‖ := by rfl

lemma continuous_surfaceJacobian : Continuous D.surfaceJacobian := by
  have hρc : Continuous fun θ : sphere (0 : Euclid3) 1 ↦ D.ρ θ :=
    D.hρ_contDiffOn.continuousOn.comp_continuous continuous_subtype_val sphere_ne_zero
  have hgc : Continuous fun θ : sphere (0 : Euclid3) 1 ↦ gradReal D.gauge θ :=
    (contDiffOn_gradReal (m := 0) isOpen_compl_singleton D.contDiffOn_gauge
      (by simp)).continuousOn.comp_continuous continuous_subtype_val sphere_ne_zero
  exact (hρc.pow 3).mul hgc.norm

lemma surfaceJacobian_ge (θ : sphere (0 : Euclid3) 1) :
    D.rMin ^ 3 / D.rMax ≤ D.surfaceJacobian θ := by
  have hθ0 := sphere_ne_zero θ
  rw [surfaceJacobian_apply, div_eq_mul_inv]
  exact mul_le_mul (pow_le_pow_left₀ D.hrMin_pos.le (D.hρ_lo θ hθ0) 3)
    (D.norm_gradReal_gauge_ge hθ0) (inv_nonneg.mpr D.rMax_pos.le)
    (pow_nonneg (D.ρ_pos hθ0).le 3)

lemma surfaceJacobian_pos (θ : sphere (0 : Euclid3) 1) : 0 < D.surfaceJacobian θ :=
  (div_pos (pow_pos D.hrMin_pos 3) D.rMax_pos).trans_le (D.surfaceJacobian_ge θ)

lemma surfaceJacobian_le (θ : sphere (0 : Euclid3) 1) :
    D.surfaceJacobian θ ≤ D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2 := by
  have hθ0 := sphere_ne_zero θ
  rw [surfaceJacobian_apply, mul_div_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (D.ρ_pos hθ0).le (D.hρ_hi θ hθ0) 3)
    (D.norm_gradReal_gauge_le hθ0) (norm_nonneg _) (pow_nonneg D.rMax_pos.le 3)

lemma scale_surfaceJacobian {t : ℝ} (ht : 0 < t) (θ : sphere (0 : Euclid3) 1) :
    (D.scale ht).surfaceJacobian θ = t ^ 2 * D.surfaceJacobian θ := by
  have hθ0 := sphere_ne_zero θ
  rw [surfaceJacobian_apply, surfaceJacobian_apply, D.gradReal_scale_gauge ht hθ0, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  change (t * D.ρ θ) ^ 3 * (t⁻¹ * ‖gradReal D.gauge θ‖) =
    t ^ 2 * (D.ρ θ ^ 3 * ‖gradReal D.gauge θ‖)
  field_simp [ht.ne']

/-- Surface measure $\sigma_D$ on $\partial D$, defined as the pushforward of
$J_\rho(\theta)\,d\sigma_{S^2}(\theta)$ along $\theta \mapsto \rho(\theta)\theta$. -/
def surfaceMeasure : Measure Euclid3 :=
  Measure.map D.bdryMap
    (((volume : Measure Euclid3).toSphere).withDensity
      fun θ ↦ ENNReal.ofReal (D.surfaceJacobian θ))

lemma isFiniteMeasure_toSphere3 : IsFiniteMeasure (volume : Measure Euclid3).toSphere :=
  ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩

lemma isFiniteMeasure_surfaceMeasure : IsFiniteMeasure D.surfaceMeasure := by
  have : IsFiniteMeasure (volume : Measure Euclid3).toSphere := isFiniteMeasure_toSphere3
  refine ⟨?_⟩
  rw [surfaceMeasure, Measure.map_apply D.measurableEmbedding_bdryMap.measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set C_J := D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2
  calc ∫⁻ θ, ENNReal.ofReal (D.surfaceJacobian θ) ∂(volume : Measure Euclid3).toSphere
      ≤ ∫⁻ _ : sphere (0 : Euclid3) 1, ENNReal.ofReal C_J
          ∂(volume : Measure Euclid3).toSphere :=
        lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (D.surfaceJacobian_le θ)
    _ = ENNReal.ofReal C_J * (volume : Measure Euclid3).toSphere univ := by rw [lintegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma surfaceMeasure_compl_frontier : D.surfaceMeasure (frontier D.openSet)ᶜ = 0 := by
  rw [surfaceMeasure, Measure.map_apply D.measurableEmbedding_bdryMap.measurable
    isClosed_frontier.measurableSet.compl]
  have hpre : D.bdryMap ⁻¹' (frontier D.openSet)ᶜ = ∅ := by
    ext θ; simp [D.bdryMap_mem_frontier θ]
  rw [hpre, measure_empty]

/-- Integration formula for `D.surfaceMeasure` in terms of `toSphere`. -/
lemma integral_surfaceMeasure (f : Euclid3 → ℝ) :
    ∫ x, f x ∂D.surfaceMeasure =
      ∫ θ : sphere (0 : Euclid3) 1,
        D.surfaceJacobian θ * f (D.bdryMap θ) ∂(volume : Measure Euclid3).toSphere := by
  rw [surfaceMeasure, D.measurableEmbedding_bdryMap.integral_map,
    integral_withDensity_eq_integral_toReal_smul
      D.continuous_surfaceJacobian.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (D.surfaceJacobian_pos θ).le, smul_eq_mul]

/-- Lower Lebesgue integral formula for `D.surfaceMeasure` in terms of `toSphere`. -/
lemma lintegral_surfaceMeasure {f : Euclid3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂D.surfaceMeasure =
      ∫⁻ θ : sphere (0 : Euclid3) 1,
        ENNReal.ofReal (D.surfaceJacobian θ) * f (D.bdryMap θ)
          ∂(volume : Measure Euclid3).toSphere := by
  rw [surfaceMeasure, D.measurableEmbedding_bdryMap.lintegral_map]
  change ∫⁻ θ, (f ∘ D.bdryMap) θ ∂_ = _
  rw [lintegral_withDensity_eq_lintegral_mul _
    D.continuous_surfaceJacobian.measurable.ennreal_ofReal
    (hf.comp D.continuous_bdryMap.measurable)]
  rfl

lemma integrable_surfaceMeasure_of_continuousOn {f : Euclid3 → ℝ}
    (hf : ContinuousOn f (frontier D.openSet)) :
    Integrable f D.surfaceMeasure := by
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  obtain ⟨C, hC⟩ := D.isCompact_frontier_openSet.exists_bound_of_continuousOn hf
  have hrestrict : D.surfaceMeasure.restrict (frontier D.openSet) = D.surfaceMeasure :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr D.surfaceMeasure_compl_frontier)
  have hmeas : AEStronglyMeasurable f D.surfaceMeasure := by
    rw [← hrestrict]; exact hf.aestronglyMeasurable isClosed_frontier.measurableSet
  have hbd : ∀ᵐ x ∂D.surfaceMeasure, ‖f x‖ ≤ C :=
    (ae_iff.mpr D.surfaceMeasure_compl_frontier).mono fun x hx ↦ hC x hx
  exact Integrable.of_bound hmeas C hbd

lemma setIntegral_frontier_eq_integral_surfaceMeasure (f : Euclid3 → ℝ) :
    ∫ x in frontier D.openSet, f x ∂D.surfaceMeasure = ∫ x, f x ∂D.surfaceMeasure := by
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr D.surfaceMeasure_compl_frontier)]

/-! ### Polar-coordinate Gauss--Green divergence theorem -/

private lemma continuous_integral_toSphere_param {h : ℝ → sphere (0 : Euclid3) 1 → ℝ}
    (hh : Continuous (Function.uncurry h)) :
    Continuous fun s : ℝ ↦ ∫ θ : sphere (0 : Euclid3) 1, h s θ
      ∂(volume : Measure Euclid3).toSphere := by
  let σ := (volume : Measure Euclid3).toSphere
  have : IsFiniteMeasure σ := isFiniteMeasure_toSphere3
  rw [continuous_iff_continuousAt]; intro s₀
  have hcomp : IsCompact (Icc (s₀ - 1) (s₀ + 1) ×ˢ (univ : Set (sphere (0 : Euclid3) 1))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hh.continuousOn
  have hcontOn : ContinuousOn (fun s ↦ ∫ θ, h s θ ∂σ) (Icc (s₀ - 1) (s₀ + 1)) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ C) (fun s _ ↦ ?_) (fun s hs ↦ ?_)
      (integrable_const C) (ae_of_all _ fun θ ↦ ?_)
    · exact (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact ae_of_all _ fun θ ↦ hC (s, θ) ⟨hs, mem_univ _⟩
    · exact (hh.comp (continuous_id.prodMk continuous_const)).continuousOn
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma integral_toSphere_integral_Ioc_swap {h : sphere (0 : Euclid3) 1 → ℝ → ℝ}
    (hh : Continuous (Function.uncurry h)) :
    ∫ θ : sphere (0 : Euclid3) 1, (∫ s in (0 : ℝ)..1, h θ s)
        ∂(volume : Measure Euclid3).toSphere =
      ∫ s in (0 : ℝ)..1, (∫ θ : sphere (0 : Euclid3) 1, h θ s
        ∂(volume : Measure Euclid3).toSphere) := by
  let σ := (volume : Measure Euclid3).toSphere
  have : IsFiniteMeasure σ := isFiniteMeasure_toSphere3
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hcomp : IsCompact ((univ : Set (sphere (0 : Euclid3) 1)) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hh.continuousOn
  have hint : Integrable (Function.uncurry h) (σ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine Integrable.of_bound hh.aestronglyMeasurable C ?_
    have hae : ∀ᵐ p ∂(σ.prod (volume.restrict (Ioc (0 : ℝ) 1))),
        p.2 ∈ Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    exact hae.mono fun p hp ↦ hC p ⟨mem_univ _, Ioc_subset_Icc_self hp⟩
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact MeasureTheory.integral_integral_swap hint

/-- **$C^1(\mathbb{R}^3)$ Gauss--Green divergence theorem on a `SmoothStarDomain`.**
For every $F \in C^1(\mathbb{R}^3; \mathbb{R}^3)$,
$$\int_D \mathrm{div}\,F(x)\,dx =
  \int_{\partial D} \langle F(x), \nu_D(x)\rangle\,d\sigma_D(x).$$ -/
theorem gaussGreen {F : Euclid3 → Euclid3} (hF : ContDiff ℝ 1 F) :
    ∫ x in D.openSet, fderivDivergence F x =
      ∫ x, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.surfaceMeasure := by
  let σ := (volume : Measure Euclid3).toSphere
  have : IsFiniteMeasure σ := isFiniteMeasure_toSphere3
  let g : Euclid3 → ℝ := fderivDivergence F
  have hg_cont : Continuous g := continuous_fderivDivergence_of_contDiff hF
  have hρc : Continuous fun θ : sphere (0 : Euclid3) 1 ↦ D.ρ θ :=
    D.hρ_contDiffOn.continuousOn.comp_continuous continuous_subtype_val sphere_ne_zero
  have hgc : Continuous fun θ : sphere (0 : Euclid3) 1 ↦ gradReal D.gauge θ :=
    (contDiffOn_gradReal (m := 0) isOpen_compl_singleton D.contDiffOn_gauge
      (by simp)).continuousOn.comp_continuous continuous_subtype_val sphere_ne_zero
  let hΦ : ℝ → sphere (0 : Euclid3) 1 → ℝ := fun s θ ↦
    s ^ 2 * D.ρ θ ^ 3 * ⟪F (s • D.bdryMap θ), gradReal D.gauge θ⟫_ℝ
  let hγ : ℝ → sphere (0 : Euclid3) 1 → ℝ := fun s θ ↦
    s ^ 2 * D.ρ θ ^ 3 * g (s • D.bdryMap θ)
  have hhΦ_cont : Continuous (Function.uncurry hΦ) :=
    ((continuous_fst.pow 2).mul ((hρc.comp continuous_snd).pow 3)).mul
      ((hF.continuous.comp
        (continuous_fst.smul (D.continuous_bdryMap.comp continuous_snd))).inner (𝕜 := ℝ)
        (hgc.comp continuous_snd))
  have hhγ_cont : Continuous (Function.uncurry hγ) :=
    ((continuous_fst.pow 2).mul ((hρc.comp continuous_snd).pow 3)).mul
      (hg_cont.comp (continuous_fst.smul (D.continuous_bdryMap.comp continuous_snd)))
  let Φ : ℝ → ℝ := fun s ↦ ∫ θ : sphere (0 : Euclid3) 1, hΦ s θ ∂σ
  let γ : ℝ → ℝ := fun s ↦ ∫ θ : sphere (0 : Euclid3) 1, hγ s θ ∂σ
  let Ψ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, γ t
  have hΦ_cont : Continuous Φ := continuous_integral_toSphere_param hhΦ_cont
  have hγ_cont : Continuous γ := continuous_integral_toSphere_param hhγ_cont
  have hΨ_deriv : ∀ s : ℝ, HasDerivAt Ψ (γ s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hγ_cont.intervalIntegrable _ _)
      (hγ_cont.stronglyMeasurableAtFilter _ _) hγ_cont.continuousAt
  have hΨ_cont : Continuous Ψ :=
    Differentiable.continuous fun s ↦ (hΨ_deriv s).differentiableAt
  have hkey : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo (0 : ℝ) 1 →
      ∫ s, deriv ψ s • (Φ s - Ψ s) = 0 := by
    intro ψ hψ hψs
    have hsupp_ψ : ∀ s, s ∉ Ioo (0 : ℝ) 1 → ψ s = 0 := fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hψs hm)
    have hsupp_dψ : ∀ s, s ∉ Ioo (0 : ℝ) 1 → deriv ψ s = 0 := fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hψs (tsupport_deriv_subset hm))
    have hts_comp : IsCompact (tsupport ψ) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
    obtain ⟨a, ha0, ha_le⟩ : ∃ a : ℝ, 0 < a ∧ ∀ s ∈ tsupport ψ, a ≤ s := by
      by_cases hne : (tsupport ψ).Nonempty
      · obtain ⟨a, ha_mem, ha_min⟩ := hts_comp.exists_isMinOn hne continuousOn_id
        exact ⟨a, (hψs ha_mem).1, fun s hs ↦ ha_min hs⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        exact ⟨1 / 2, by norm_num, fun s hs ↦ by rw [hne] at hs; exact False.elim hs⟩
    obtain ⟨b, hb1, hb_ge⟩ : ∃ b : ℝ, b < 1 ∧ ∀ s ∈ tsupport ψ, s ≤ b := by
      by_cases hne : (tsupport ψ).Nonempty
      · obtain ⟨b, hb_mem, hb_max⟩ := hts_comp.exists_isMaxOn hne continuousOn_id
        exact ⟨b, (hψs hb_mem).2, fun s hs ↦ hb_max hs⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        exact ⟨1 / 2, by norm_num, fun s hs ↦ by rw [hne] at hs; exact False.elim hs⟩
    let η : Euclid3 → ℝ := fun x ↦ ψ (D.gauge x)
    have hη_zero_near0 : ∀ x ∈ ball (0 : Euclid3) (a * D.rMin), η x = 0 := fun x hx ↦ by
      rw [mem_ball_zero_iff] at hx
      dsimp only [η]
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      have h1 : a ≤ D.gauge x := ha_le _ hm
      have h2 : D.gauge x < a := calc D.gauge x ≤ ‖x‖ / D.rMin := D.gauge_le_div_rMin x
        _ < (a * D.rMin) / D.rMin := div_lt_div_of_pos_right hx D.hrMin_pos
        _ = a := mul_div_cancel_right₀ a D.hrMin_pos.ne'
      linarith
    have hη_cd : ContDiff ℝ ∞ η := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x = 0
      · subst hx
        have hev : η =ᶠ[𝓝 (0 : Euclid3)] fun _ ↦ (0 : ℝ) :=
          eventually_of_mem (ball_mem_nhds 0 (mul_pos ha0 D.hrMin_pos)) hη_zero_near0
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · exact hψ.contDiffAt.comp x
          (D.contDiffOn_gauge.contDiffAt (isOpen_compl_singleton.mem_nhds hx))
    let G : Euclid3 → Euclid3 := fun x ↦ η x • F x
    have hG_cd : ContDiff ℝ 1 G := (hη_cd.of_le (by simp)).smul hF
    have hG_comp : HasCompactSupport G := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Euclid3) D.rMax) fun x hx ↦ ?_
      rw [Function.mem_support] at hx
      rw [mem_closedBall_zero_iff]
      by_contra! hgt
      have h0 : η x = 0 := by
        dsimp only [η]
        refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
        have h1 : D.gauge x ≤ b := hb_ge _ hm
        have h2 : 1 < D.gauge x := calc
          (1 : ℝ) = D.rMax / D.rMax := (div_self D.rMax_pos.ne').symm
          _ < ‖x‖ / D.rMax := div_lt_div_of_pos_right hgt D.rMax_pos
          _ ≤ D.gauge x := D.div_rMax_le_gauge x
        linarith
      exact hx (by simp [G, h0])
    obtain ⟨hGi, hGz⟩ := integral_fderivDivergence_eq_zero_compact hG_cd hG_comp
    have hpol := TauCeti.integral_eq_integral_toSphere_integral_Ioi (μ := volume)
      (fderivDivergence G) hGi
    rw [hGz, finrank_euclideanSpace_fin] at hpol
    have hdivG_pt : ∀ (θ : sphere (0 : Euclid3) 1) (r : ℝ), 0 < r →
        fderivDivergence G (r • (θ : Euclid3)) =
          deriv ψ (r / D.ρ θ) * ⟪F (r • (θ : Euclid3)), gradReal D.gauge θ⟫_ℝ +
            ψ (r / D.ρ θ) * g (r • (θ : Euclid3)) := by
      intro θ r hr
      have hθ0 := sphere_ne_zero θ
      have hθ1 : ‖(θ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hrθ0 : r • (θ : Euclid3) ≠ 0 := smul_ne_zero hr.ne' hθ0
      have hgauge_eq : D.gauge (r • (θ : Euclid3)) = r / D.ρ θ := by
        rw [D.gauge_smul hr, gauge_apply, hθ1, mul_one_div]
      have hgrad_η : gradReal η (r • (θ : Euclid3)) =
          deriv ψ (r / D.ρ θ) • gradReal D.gauge θ := by
        have hcomp : HasFDerivAt η
            (deriv ψ (D.gauge (r • (θ : Euclid3))) •
              fderiv ℝ D.gauge (r • (θ : Euclid3)))
            (r • (θ : Euclid3)) :=
          (hψ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt _
            (D.differentiableAt_gauge hrθ0).hasFDerivAt
        refine ext_inner_right ℝ fun v ↦ ?_
        rw [inner_gradReal_eq_fderiv, hcomp.fderiv, smul_apply, smul_eq_mul,
          inner_smul_left, conj_trivial, hgauge_eq, ← D.gradReal_gauge_smul hr hθ0,
          inner_gradReal_eq_fderiv]
      rw [fderivDivergence_smul_at ((hη_cd.differentiable (by simp)) _)
        ((hF.differentiable one_ne_zero) _), hgrad_η, inner_smul_left, conj_trivial,
        real_inner_comm (F (r • (θ : Euclid3))) (gradReal D.gauge θ)]
      simp only [η, hgauge_eq, g]
    have hray : ∀ θ : sphere (0 : Euclid3) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • fderivDivergence G (r • (θ : Euclid3))) =
          ∫ s in (0 : ℝ)..1, (deriv ψ s * hΦ s θ + ψ s * hγ s θ) := by
      intro θ
      have hρpos : 0 < D.ρ θ := D.ρ_pos (sphere_ne_zero θ)
      have hzero_ge : ∀ r, r ∈ Ioi (0 : ℝ) \ Ioc 0 (D.ρ θ) →
          r ^ (3 - 1) • fderivDivergence G (r • (θ : Euclid3)) = 0 := by
        intro r ⟨hr0, hrn⟩
        have hnot : r / D.ρ θ ∉ Ioo (0 : ℝ) 1 := fun hm ↦
          hm.2.not_gt ((one_lt_div hρpos).mpr (by by_contra! hle; exact hrn ⟨hr0, hle⟩))
        rw [hdivG_pt θ r hr0, hsupp_ψ _ hnot, hsupp_dψ _ hnot]; simp
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun _ (hr : _ ∈ Ioc (0 : ℝ) (D.ρ θ)) ↦ hr.1) hzero_ge,
        ← intervalIntegral.integral_of_le hρpos.le]
      let fθ : ℝ → ℝ := fun r ↦ (r / D.ρ θ) ^ 2 * D.ρ θ ^ 2 *
        (deriv ψ (r / D.ρ θ) *
          ⟪F ((r / D.ρ θ) • D.bdryMap θ), gradReal D.gauge θ⟫_ℝ +
          ψ (r / D.ρ θ) * g ((r / D.ρ θ) • D.bdryMap θ))
      have hcongr : ∀ r ∈ uIoc (0 : ℝ) (D.ρ θ),
          r ^ (3 - 1) • fderivDivergence G (r • (θ : Euclid3)) = fθ r := by
        intro r hr; rw [uIoc_of_le hρpos.le] at hr
        have hsm : (r / D.ρ θ) • D.bdryMap θ = r • (θ : Euclid3) := by
          rw [bdryMap_apply, smul_smul, div_mul_cancel₀ r hρpos.ne']
        rw [hdivG_pt θ r hr.1]; dsimp [fθ]; rw [hsm]
        field_simp [hρpos.ne']
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr)]
      have hsub := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
        (c := D.ρ θ) fθ hρpos.ne'
      rw [zero_mul, one_mul, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hρpos.ne'] at hsub
      rw [← hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [fθ, hΦ, hγ]; rw [mul_div_cancel_right₀ s hρpos.ne']; field_simp [hρpos.ne']
    have hpol1 : ∫ θ : sphere (0 : Euclid3) 1,
        (∫ s in (0 : ℝ)..1, (deriv ψ s * hΦ s θ + ψ s * hγ s θ)) ∂σ = 0 :=
      (integral_congr_ae (ae_of_all _ hray)).symm.trans hpol.symm
    have hsw_cont : Continuous (Function.uncurry fun (θ : sphere (0 : Euclid3) 1) (s : ℝ) ↦
        deriv ψ s * hΦ s θ + ψ s * hγ s θ) :=
      (((hψ.continuous_deriv (by simp)).comp continuous_snd).mul
        (hhΦ_cont.comp continuous_swap)).add
        ((hψ.continuous.comp continuous_snd).mul (hhγ_cont.comp continuous_swap))
    have hpol2 : ∫ s in (0 : ℝ)..1, (deriv ψ s * Φ s + ψ s * γ s) = 0 := by
      rw [integral_toSphere_integral_Ioc_swap hsw_cont] at hpol1
      refine (intervalIntegral.integral_congr fun s _ ↦ ?_).symm.trans hpol1
      have hiΦ : Integrable (fun θ ↦ hΦ s θ) σ :=
        (hhΦ_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hiγ : Integrable (fun θ ↦ hγ s θ) σ :=
        (hhγ_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_add (hiΦ.const_mul _) (hiγ.const_mul _),
        integral_const_mul, integral_const_mul]
    have hiΨ : IntervalIntegrable (fun s ↦ deriv ψ s * Ψ s + ψ s * γ s) volume 0 1 :=
      (((hψ.continuous_deriv (by simp)).mul hΨ_cont).add
        (hψ.continuous.mul hγ_cont)).intervalIntegrable 0 1
    have hibp : ∫ s in (0 : ℝ)..1, (deriv ψ s * Ψ s + ψ s * γ s) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hψ.differentiable (by simp) s).hasDerivAt.mul (hΨ_deriv s)) hiΨ]
      simp only [Pi.mul_apply, hsupp_ψ 1 (fun h ↦ h.2.ne rfl), hsupp_ψ 0 (fun h ↦ h.1.ne rfl),
        zero_mul, sub_self]
    have hiΦ : IntervalIntegrable (fun s ↦ deriv ψ s * Φ s + ψ s * γ s) volume 0 1 :=
      (((hψ.continuous_deriv (by simp)).mul hΦ_cont).add
        (hψ.continuous.mul hγ_cont)).intervalIntegrable 0 1
    have hdiff01 : ∫ s in (0 : ℝ)..1, deriv ψ s * (Φ s - Ψ s) = 0 := by
      have hsub : (fun s ↦ deriv ψ s * (Φ s - Ψ s)) =
          fun s ↦ (deriv ψ s * Φ s + ψ s * γ s) - (deriv ψ s * Ψ s + ψ s * γ s) := by
        ext s; ring
      rw [hsub, intervalIntegral.integral_sub hiΦ hiΨ, hpol2, hibp, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (0 : ℝ) 1) fun s hs ↦ by
      simp [hsupp_dψ s fun hm ↦ hs ⟨hm.1, hm.2.le⟩]]
    simpa [smul_eq_mul, intervalIntegral.integral_of_le zero_le_one] using hdiff01
  obtain ⟨c, hc⟩ := (hΦ_cont.sub hΨ_cont).continuousOn.mono (subset_univ _)
    |>.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero hkey
  have hcl : EqOn (Φ - Ψ) (fun _ ↦ c) (closure (Ioo (0 : ℝ) 1)) :=
    hc.of_subset_closure (hΦ_cont.sub hΨ_cont).continuousOn continuousOn_const
      subset_closure subset_rfl
  rw [closure_Ioo zero_ne_one] at hcl
  have hc0 : c = 0 := by
    have h0 := hcl (left_mem_Icc.mpr zero_le_one)
    simp only [Pi.sub_apply, Φ, Ψ, hΦ, zero_pow two_ne_zero, zero_mul, integral_zero,
      intervalIntegral.integral_same, sub_self] at h0
    exact h0.symm
  have h1_eq : Φ 1 = Ψ 1 := sub_eq_zero.mp ((hcl (right_mem_Icc.mpr zero_le_one)).trans hc0)
  have hΨ1 : Ψ 1 = ∫ x in D.openSet, g x := by
    have hint_g : Integrable (D.openSet.indicator g) volume := by
      rw [integrable_indicator_iff D.isOpen_openSet.measurableSet]
      exact (hg_cont.continuousOn.integrableOn_compact D.isCompact_closure_openSet).mono_set
        subset_closure
    rw [← integral_indicator D.isOpen_openSet.measurableSet,
      TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_g, finrank_euclideanSpace_fin]
    have hray_g : ∀ θ : sphere (0 : Euclid3) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • D.openSet.indicator g (r • (θ : Euclid3))) =
          ∫ t in (0 : ℝ)..1, hγ t θ := by
      intro θ; have hθ0 := sphere_ne_zero θ
      have hθ1 : ‖(θ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hρpos : 0 < D.ρ θ := D.ρ_pos hθ0
      have hzero_ge : ∀ r, r ∈ Ioi (0 : ℝ) \ Ioo 0 (D.ρ θ) →
          r ^ (3 - 1) • D.openSet.indicator g (r • (θ : Euclid3)) = 0 := by
        intro r ⟨hr0, hrn⟩
        have hnot : r • (θ : Euclid3) ∉ D.openSet := by
          rw [D.mem_openSet_iff_norm_lt (smul_ne_zero hr0.ne' hθ0), norm_smul,
            Real.norm_of_nonneg hr0.le, hθ1, mul_one, D.hρ_hom r hr0 θ hθ0]
          exact not_lt.mpr (by by_contra! hlt; exact hrn ⟨hr0, hlt⟩)
        rw [indicator_of_notMem hnot, smul_zero]
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioo_subset_Ioi_self hzero_ge, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hρpos.le]
      let gθ : ℝ → ℝ := fun r ↦
        (r / D.ρ θ) ^ 2 * D.ρ θ ^ 2 * g ((r / D.ρ θ) • D.bdryMap θ)
      have hcongr : ∀ r ∈ Ioo (0 : ℝ) (D.ρ θ),
          r ^ (3 - 1) • D.openSet.indicator g (r • (θ : Euclid3)) = gθ r := by
        intro r hr
        have hmem : r • (θ : Euclid3) ∈ D.openSet := by
          rw [D.mem_openSet_iff_norm_lt (smul_ne_zero hr.1.ne' hθ0), norm_smul,
            Real.norm_of_nonneg hr.1.le, hθ1, mul_one, D.hρ_hom r hr.1 θ hθ0]; exact hr.2
        have hsm : (r / D.ρ θ) • D.bdryMap θ = r • (θ : Euclid3) := by
          rw [bdryMap_apply, smul_smul, div_mul_cancel₀ r hρpos.ne']
        rw [indicator_of_mem hmem]; dsimp [gθ]; rw [hsm]
        field_simp [hρpos.ne']
      rw [intervalIntegral.integral_of_le hρpos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo hcongr,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hρpos.le]
      have hsub := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
        (c := D.ρ θ) gθ hρpos.ne'
      rw [zero_mul, one_mul, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hρpos.ne'] at hsub
      rw [← hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [gθ, hγ]; rw [mul_div_cancel_right₀ t hρpos.ne']; field_simp [hρpos.ne']
    have hγ_sw : Continuous (Function.uncurry fun (θ : sphere (0 : Euclid3) 1) (t : ℝ) ↦
        hγ t θ) := hhγ_cont.comp continuous_swap
    rw [integral_congr_ae (ae_of_all _ hray_g), integral_toSphere_integral_Ioc_swap hγ_sw]
  have hΦ1 : Φ 1 = ∫ x, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.surfaceMeasure := by
    rw [D.integral_surfaceMeasure]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    have hθ0 := sphere_ne_zero θ
    have hν : D.outwardNormal (D.bdryMap θ) = D.outwardNormal θ := by
      rw [bdryMap_apply, D.outwardNormal_smul (D.ρ_pos hθ0) hθ0]
    simp only [hΦ, one_pow, one_mul, one_smul, surfaceJacobian_apply, hν, outwardNormal_apply,
      inner_smul_right]
    field_simp [(D.norm_gradReal_gauge_pos hθ0).ne']
  exact hΨ1.symm.trans (h1_eq.symm.trans hΦ1)

/-- **Gauss--Green divergence theorem for $C^1(D) \cap C^0(\overline{D})$ fields with
$\mathrm{div}\,F \in L^1(D)$**, obtained by exhausting $D$ with inner radial dilations
$D_t = t D$ ($t \uparrow 1$). -/
theorem gaussGreen_of_contDiffOn {F : Euclid3 → Euclid3}
    (hFc : ContDiffOn ℝ 1 F D.openSet) (hFcont : ContinuousOn F (closure D.openSet))
    (hFdiv : IntegrableOn (fderivDivergence F) D.openSet volume) :
    ∫ x in D.openSet, fderivDivergence F x =
      ∫ x, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.surfaceMeasure := by
  let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [t]; linarith
  have ht_lt : ∀ n, t n < 1 := fun n ↦ by
    dsimp [t]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have ht_tend : Tendsto t atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) =
          (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) ∘ (· + 1) := by
        ext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    simpa [t] using tendsto_const_nhds.sub h0
  let σ := (volume : Measure Euclid3).toSphere
  have : IsFiniteMeasure σ := isFiniteMeasure_toSphere3
  have hstep : ∀ n : ℕ,
      ∫ x in (D.scale (ht_pos n)).openSet, fderivDivergence F x =
        ∫ θ : sphere (0 : Euclid3) 1,
          (t n) ^ 2 * D.surfaceJacobian θ *
            ⟪F (t n • D.bdryMap θ), D.outwardNormal (D.bdryMap θ)⟫_ℝ ∂σ := by
    intro n
    set a : ℝ := (t n + 1) / 2
    set b : ℝ := (t n + 3) / 4
    have hta : t n < a := by dsimp [a]; linarith [ht_lt n]
    have hab : a < b := by dsimp [a, b]; linarith [ht_lt n]
    have hb1 : b < 1 := by dsimp [b]; linarith [ht_lt n]
    have ha_pos : 0 < a := (ht_pos n).trans hta
    let η : ℝ → ℝ := fun s ↦ 1 - Real.smoothTransition ((s - a) / (b - a))
    have hη_cd : ContDiff ℝ ∞ η :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const (b - a)))
    have hη_one : ∀ s ≤ a, η s = 1 := fun s hs ↦ by
      have hle : (s - a) / (b - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      dsimp only [η]; rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]
    have hη_zero : ∀ s ≥ b, η s = 0 := fun s hs ↦ by
      have hge : 1 ≤ (s - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
      dsimp only [η]; rw [Real.smoothTransition.one_of_one_le hge, sub_self]
    let χ : Euclid3 → ℝ := fun x ↦ η (D.gauge x)
    have hχ_cd : ContDiff ℝ ∞ χ := by
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hx : x = 0
      · subst hx
        have hev : χ =ᶠ[𝓝 (0 : Euclid3)] fun _ ↦ (1 : ℝ) := by
          filter_upwards [ball_mem_nhds (0 : Euclid3) (mul_pos ha_pos D.hrMin_pos)] with y hy
          rw [mem_ball_zero_iff] at hy
          refine hη_one _ ?_
          calc D.gauge y ≤ ‖y‖ / D.rMin := D.gauge_le_div_rMin y
            _ ≤ (a * D.rMin) / D.rMin := div_le_div_of_nonneg_right hy.le D.hrMin_pos.le
            _ = a := mul_div_cancel_right₀ a D.hrMin_pos.ne'
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · exact hη_cd.contDiffAt.comp x
          (D.contDiffOn_gauge.contDiffAt (isOpen_compl_singleton.mem_nhds hx))
    let Fn : Euclid3 → Euclid3 := D.openSet.indicator fun x ↦ χ x • F x
    have hFn_cd : ContDiff ℝ 1 Fn := by
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hx : D.gauge x < 1
      · have hev : Fn =ᶠ[𝓝 x] fun y ↦ χ y • F y := by
          filter_upwards [D.isOpen_openSet.mem_nhds hx] with y hy
          exact indicator_of_mem hy _
        exact ((hχ_cd.of_le (by simp)).contDiffAt.smul
          (hFc.contDiffAt (D.isOpen_openSet.mem_nhds hx))).congr_of_eventuallyEq hev
      · push Not at hx
        have hev : Fn =ᶠ[𝓝 x] fun _ ↦ (0 : Euclid3) := by
          filter_upwards [(isOpen_Ioi.preimage D.continuous_gauge).mem_nhds
            (hb1.trans_le hx)] with y hy
          dsimp only [Fn]
          by_cases hyD : y ∈ D.openSet
          · rw [indicator_of_mem hyD]; simp [χ, hη_zero (D.gauge y) hy.le]
          · exact indicator_of_notMem hyD _
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hFn_eq_near : ∀ x, D.gauge x < a → Fn =ᶠ[𝓝 x] F := fun x hx ↦ by
      filter_upwards [(isOpen_Iio.preimage D.continuous_gauge).mem_nhds hx] with y hy
      have hyD : y ∈ D.openSet := hy.trans (hab.trans hb1)
      dsimp only [Fn]; rw [indicator_of_mem hyD]; simp [χ, hη_one (D.gauge y) hy.le]
    have hgg := (D.scale (ht_pos n)).gaussGreen hFn_cd
    rw [(D.scale (ht_pos n)).integral_surfaceMeasure] at hgg
    have hlhs : ∫ x in (D.scale (ht_pos n)).openSet, fderivDivergence Fn x =
        ∫ x in (D.scale (ht_pos n)).openSet, fderivDivergence F x := by
      refine setIntegral_congr_fun (D.scale (ht_pos n)).isOpen_openSet.measurableSet fun x hx ↦ ?_
      rw [D.scale_openSet_eq (ht_pos n), mem_ofPred_eq] at hx
      have hev := hFn_eq_near x (hx.trans hta)
      rw [fderivDivergence_apply, fderivDivergence_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hevj : (fun y ↦ Fn y j) =ᶠ[𝓝 x] fun y ↦ F y j :=
        hev.mono fun y hy ↦ congrArg (fun v : Euclid3 ↦ v j) hy
      rw [hevj.fderiv_eq]
    rw [hlhs] at hgg
    refine hgg.trans (integral_congr_ae (ae_of_all _ fun θ ↦ ?_))
    have hbm_eq : (D.scale (ht_pos n)).bdryMap θ = t n • D.bdryMap θ := by
      simp only [bdryMap_apply, scale, smul_smul]
    have hgauge_bm : D.gauge (t n • D.bdryMap θ) = t n := by
      have h1 : D.gauge (D.bdryMap θ) = 1 := by
        have hm := D.bdryMap_mem_frontier θ; rwa [D.frontier_openSet_eq, mem_ofPred_eq] at hm
      rw [D.gauge_smul (ht_pos n), h1, mul_one]
    have hFn_bm : Fn (t n • D.bdryMap θ) = F (t n • D.bdryMap θ) :=
      (hFn_eq_near _ (hgauge_bm.trans_lt hta)).eq_of_nhds
    have hν_eq : (D.scale (ht_pos n)).outwardNormal (t n • D.bdryMap θ) =
        D.outwardNormal (D.bdryMap θ) := by
      have hbm0 : D.bdryMap θ ≠ 0 := D.frontier_subset_compl_zero (D.bdryMap_mem_frontier θ)
      rw [D.scale_outwardNormal (ht_pos n) (smul_ne_zero (ht_pos n).ne' hbm0),
        D.outwardNormal_smul (ht_pos n) hbm0]
    dsimp only; rw [hbm_eq, hFn_bm, hν_eq, D.scale_surfaceJacobian (ht_pos n) θ]
  have hlhs_tend : Tendsto (fun n ↦ ∫ x in (D.scale (ht_pos n)).openSet, fderivDivergence F x)
      atTop (𝓝 (∫ x in D.openSet, fderivDivergence F x)) := by
    have heq : ∀ n, ∫ x in (D.scale (ht_pos n)).openSet, fderivDivergence F x =
        ∫ x in D.openSet,
          (D.scale (ht_pos n)).openSet.indicator (fderivDivergence F) x := fun n ↦ by
      rw [setIntegral_indicator (D.scale (ht_pos n)).isOpen_openSet.measurableSet,
        inter_eq_right.mpr (subset_closure.trans (D.closure_scale_subset_openSet (ht_pos n)
          (ht_lt n)))]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖fderivDivergence F x‖)
      (fun n ↦ hFdiv.aestronglyMeasurable.indicator
        (D.scale (ht_pos n)).isOpen_openSet.measurableSet) hFdiv.norm
      (fun n ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ (D.scale (ht_pos n)).openSet <;> simp [hx]) ?_
    filter_upwards [ae_restrict_mem D.isOpen_openSet.measurableSet] with x hx
    have hev : ∀ᶠ n in atTop, x ∈ (D.scale (ht_pos n)).openSet :=
      (ht_tend.eventually (Ioi_mem_nhds hx)).mono fun n hn ↦ by
        rw [D.scale_openSet_eq (ht_pos n), mem_ofPred_eq]; exact hn
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn _).symm)
  have hrhs_tend : Tendsto
      (fun n ↦ ∫ θ : sphere (0 : Euclid3) 1,
        (t n) ^ 2 * D.surfaceJacobian θ *
          ⟪F (t n • D.bdryMap θ), D.outwardNormal (D.bdryMap θ)⟫_ℝ ∂σ)
      atTop (𝓝 (∫ θ : sphere (0 : Euclid3) 1,
        D.surfaceJacobian θ *
          ⟪F (D.bdryMap θ), D.outwardNormal (D.bdryMap θ)⟫_ℝ ∂σ)) := by
    obtain ⟨CF, hCF⟩ := D.isCompact_closure_openSet.exists_bound_of_continuousOn hFcont
    set CJ := D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2
    have hCF_nn : 0 ≤ CF := (norm_nonneg (F 0)).trans (hCF 0 (subset_closure D.zero_mem_openSet))
    have hCJ_nn : 0 ≤ CJ := by positivity [D.hrMin_pos, D.rMax_pos]
    have hνc : Continuous fun θ : sphere (0 : Euclid3) 1 ↦ D.outwardNormal (D.bdryMap θ) :=
      D.contDiffOn_outwardNormal.continuousOn.comp_continuous D.continuous_bdryMap
        (fun θ ↦ D.frontier_subset_compl_zero (D.bdryMap_mem_frontier θ))
    have hmem_cl : ∀ n (θ : sphere (0 : Euclid3) 1),
        t n • D.bdryMap θ ∈ closure D.openSet := by
      intro n θ
      rw [D.closure_openSet_eq, mem_ofPred_eq, D.gauge_smul (ht_pos n)]
      have h1 : D.gauge (D.bdryMap θ) = 1 := by
        have hm := D.bdryMap_mem_frontier θ; rwa [D.frontier_openSet_eq, mem_ofPred_eq] at hm
      rw [h1, mul_one]; exact (ht_lt n).le
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ CJ * CF) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ae_of_all _ fun θ ↦ ?_) (ae_of_all _ fun θ ↦ ?_)
    · have hFc_n : Continuous fun θ : sphere (0 : Euclid3) 1 ↦ F (t n • D.bdryMap θ) :=
        hFcont.comp_continuous ((continuous_const (y := t n)).smul D.continuous_bdryMap)
          (hmem_cl n)
      exact (((continuous_const.mul D.continuous_surfaceJacobian).mul
        (hFc_n.inner (𝕜 := ℝ) hνc))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (D.surfaceJacobian_pos θ).le]
      have htn_sq : (t n) ^ 2 ≤ 1 := by nlinarith [ht_pos n, ht_lt n]
      have hbm0 := D.frontier_subset_compl_zero (D.bdryMap_mem_frontier θ)
      have hin : |⟪F (t n • D.bdryMap θ), D.outwardNormal (D.bdryMap θ)⟫_ℝ| ≤ CF := by
        calc |⟪F (t n • D.bdryMap θ), D.outwardNormal (D.bdryMap θ)⟫_ℝ|
            ≤ ‖F (t n • D.bdryMap θ)‖ * ‖D.outwardNormal (D.bdryMap θ)‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖F (t n • D.bdryMap θ)‖ := by rw [D.norm_outwardNormal hbm0, mul_one]
          _ ≤ CF := hCF _ (hmem_cl n θ)
      calc (t n) ^ 2 * D.surfaceJacobian θ *
            |⟪F (t n • D.bdryMap θ), D.outwardNormal (D.bdryMap θ)⟫_ℝ|
          ≤ 1 * CJ * CF := by
            gcongr
            · exact (D.surfaceJacobian_pos θ).le
            · exact D.surfaceJacobian_le θ
        _ = CJ * CF := by rw [one_mul]
    · have hwithin : Tendsto (fun n ↦ t n • D.bdryMap θ) atTop
          (𝓝[closure D.openSet] (D.bdryMap θ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using ht_tend.smul_const (D.bdryMap θ))
          (Eventually.of_forall fun n ↦ hmem_cl n θ)
      have hF_tend := (hFcont (D.bdryMap θ)
        (frontier_subset_closure (D.bdryMap_mem_frontier θ))).tendsto.comp hwithin
      have hsq_tend : Tendsto (fun n ↦ (t n) ^ 2 * D.surfaceJacobian θ) atTop
          (𝓝 (D.surfaceJacobian θ)) := by
        simpa using (ht_tend.pow 2).mul_const (D.surfaceJacobian θ)
      exact hsq_tend.mul (hF_tend.inner tendsto_const_nhds)
  rw [D.integral_surfaceMeasure]
  exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun n ↦ (hstep n).symm)

/-! ### Uniform exterior cone condition -/

/-- Uniform exterior cone cosine parameter $\kappa = L_\rho / \sqrt{1 + L_\rho^2} < 1$ with
$L_\rho = 2 M / r_{\min}$. -/
def coneCosine : ℝ := (2 * D.M / D.rMin) / Real.sqrt (1 + (2 * D.M / D.rMin) ^ 2)

lemma coneCosine_lt_one : D.coneCosine < 1 := by
  set L : ℝ := 2 * D.M / D.rMin
  have hL : 0 ≤ L := by positivity [D.hM_nonneg, D.hrMin_pos]
  rw [coneCosine, div_lt_one (Real.sqrt_pos.mpr (by positivity))]
  calc L = Real.sqrt (L ^ 2) := (Real.sqrt_sq hL).symm
    _ < Real.sqrt (1 + L ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg L) (by linarith)

/-- Every frontier point $Q \in \partial D$ satisfies `HasExteriorConeAt` with unit radial axis
$\theta_0 = Q / \|Q\|$, cosine bound `D.coneCosine < 1`, and radius `D.rMin / 2`, depending
only on `(D.rMin, D.M)`. -/
theorem hasExteriorConeAt {Q : Euclid3} (hQ : Q ∈ frontier D.openSet) :
    TauCeti.PDE.HasExteriorConeAt D.openSet Q (‖Q‖⁻¹ • Q) D.coneCosine (D.rMin / 2) := by
  have hQ0 : Q ≠ 0 := D.frontier_subset_compl_zero hQ
  have hQn : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hQr : D.rMin ≤ ‖Q‖ := D.norm_ge_rMin_of_mem_frontier hQ
  have hQρ : ‖Q‖ = D.ρ Q := D.norm_eq_ρ_of_mem_frontier hQ
  set θ₀ : Euclid3 := ‖Q‖⁻¹ • Q
  have hθ₀_norm : ‖θ₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hQn.le), inv_mul_cancel₀ hQn.ne']
  rw [TauCeti.PDE.hasExteriorConeAt_def]
  refine ⟨hθ₀_norm, D.coneCosine_lt_one, half_pos D.hrMin_pos, fun x hx ↦ ?_⟩
  set L : ℝ := 2 * D.M / D.rMin
  have hL_nn : 0 ≤ L := by positivity [D.hM_nonneg, D.hrMin_pos]
  set t : ℝ := ⟪x - Q, θ₀⟫_ℝ
  by_contra! hgt
  have hκ_nn : 0 ≤ D.coneCosine := by
    rw [coneCosine]; exact div_nonneg hL_nn (Real.sqrt_nonneg _)
  have ht_pos : 0 < t := (mul_nonneg hκ_nn (norm_nonneg _)).trans_lt hgt
  set y : Euclid3 := Q + t • θ₀
  set w : Euclid3 := x - y
  have hx_eq : x = y + w := by simp [w]
  have hy_eq : y = (‖Q‖ + t) • θ₀ := by
    have hQ_sm : Q = ‖Q‖ • θ₀ := by simp [θ₀, smul_smul, mul_inv_cancel₀ hQn.ne']
    rw [show y = Q + t • θ₀ from rfl]; conv_lhs => rw [hQ_sm]
    rw [add_smul]
  have hy_norm : ‖y‖ = ‖Q‖ + t := by
    rw [hy_eq, norm_smul, Real.norm_of_nonneg (by linarith), hθ₀_norm, mul_one]
  have hw_orth : ⟪w, θ₀⟫_ℝ = 0 := by
    have hwy : w = (x - Q) - t • θ₀ := by simp [w, y]; abel
    rw [hwy, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hθ₀_norm]; simp [t]
  have hpyth : ‖x - Q‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
    have h1 : x - Q = t • θ₀ + w := by simp [w, y]; abel
    rw [h1, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, hθ₀_norm, mul_one,
      inner_smul_left, real_inner_comm w θ₀, hw_orth]; simp
  have hxQ_le : ‖x - Q‖ ≤ D.rMin / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx.2
  have hw_le : ‖w‖ ≤ D.rMin / 2 :=
    le_of_pow_le_pow_left₀ two_ne_zero (half_pos D.hrMin_pos).le
      (by nlinarith [sq_nonneg t, sq_nonneg ‖x - Q‖, norm_nonneg (x - Q), half_pos D.hrMin_pos])
  have hseg : ∀ z ∈ segment ℝ x y, D.rMin / 2 ≤ ‖z‖ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hz_eq : a • x + b • y = y + a • w := by
      have : a • x + b • y = (a + b) • y + a • w := by rw [hx_eq, smul_add, add_smul]; abel
      rw [this, hab, one_smul]
    rw [hz_eq]
    have hnorm_sub : ‖y‖ - ‖a • w‖ ≤ ‖y + a • w‖ := by
      have := norm_sub_le (y + a • w) (a • w); rw [add_sub_cancel_right] at this; linarith
    have haw : ‖a • w‖ ≤ D.rMin / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ha]
      exact (mul_le_mul (by linarith) hw_le (norm_nonneg w) zero_le_one).trans_eq (one_mul _)
    linarith [hy_norm]
  have hρ_diff := D.abs_ρ_sub_le_on_segment (half_pos D.hrMin_pos) hseg
  rw [show D.M / (D.rMin / 2) = L by dsimp [L]; ring] at hρ_diff
  have hρy : D.ρ y = ‖Q‖ := by
    have hQt_pos : 0 < (‖Q‖ + t) / ‖Q‖ := div_pos (by linarith) hQn
    have hy_Q : y = ((‖Q‖ + t) / ‖Q‖) • Q := by
      rw [hy_eq, show θ₀ = ‖Q‖⁻¹ • Q from rfl, smul_smul, div_eq_mul_inv]
    rw [hy_Q, D.hρ_hom _ hQt_pos Q hQ0, hQρ]
  have hx_ne : x ≠ 0 := by
    have := hseg x (left_mem_segment ℝ x y)
    intro h0; rw [h0, norm_zero] at this; linarith [D.hrMin_pos]
  have hx_le_ρ : ‖x‖ ≤ D.ρ x := by
    have hxcl := hx.1
    rwa [D.closure_openSet_eq, mem_ofPred_eq, gauge_apply, div_le_one (D.ρ_pos hx_ne)] at hxcl
  have ht_le_norm : ‖Q‖ + t ≤ ‖x‖ := by
    have h1 : ⟪x, θ₀⟫_ℝ = ‖Q‖ + t := by
      have hQθ : ⟪Q, θ₀⟫_ℝ = ‖Q‖ := by
        rw [show θ₀ = ‖Q‖⁻¹ • Q from rfl, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hQn.ne']
      linarith [inner_sub_left (𝕜 := ℝ) x Q θ₀]
    calc ‖Q‖ + t = ⟪x, θ₀⟫_ℝ := h1.symm
      _ ≤ ‖x‖ * ‖θ₀‖ := real_inner_le_norm x θ₀
      _ = ‖x‖ := by rw [hθ₀_norm, mul_one]
  have ht_le_Lw : t ≤ L * ‖w‖ := by linarith [(le_abs_self _).trans hρ_diff]
  have ht_sq : t ^ 2 ≤ L ^ 2 * ‖w‖ ^ 2 := by
    have := pow_le_pow_left₀ ht_pos.le ht_le_Lw 2; rwa [mul_pow] at this
  have h1L_sq : (1 + L ^ 2) * t ^ 2 ≤ L ^ 2 * ‖x - Q‖ ^ 2 := by nlinarith
  have hκ_sq : (D.coneCosine * ‖x - Q‖) ^ 2 < t ^ 2 :=
    pow_lt_pow_left₀ hgt (mul_nonneg hκ_nn (norm_nonneg _)) two_ne_zero
  have hκ_val : D.coneCosine ^ 2 = L ^ 2 / (1 + L ^ 2) := by
    rw [coneCosine, div_pow, Real.sq_sqrt (by positivity)]
  rw [mul_pow, hκ_val] at hκ_sq
  have hstrict : L ^ 2 * ‖x - Q‖ ^ 2 < (1 + L ^ 2) * t ^ 2 := by
    have := (div_mul_eq_mul_div (L ^ 2) (1 + L ^ 2) (‖x - Q‖ ^ 2)).symm.trans_lt hκ_sq
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + L ^ 2)] at this; linarith
  linarith

end SmoothStarDomain

end SmoothStarDomainDef

end MeasureTheory

end

