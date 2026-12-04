module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SolenoidalBasis

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Finite-Dimensional Galerkin ODE System for 3D Incompressible Navier–Stokes

Given an $L^2$-orthonormal sequence $\{e_k\}_{k \in \mathbb{N}} \subset
C_{c,\sigma}^\infty(\mathbb{R}^3; \mathbb{R}^3)$ of smooth compactly supported divergence-free
vector fields and initial data $u_0 \in L^2(\mathbb{R}^3; \mathbb{R}^3)$, this module constructs
for every truncation level $m \in \mathbb{N}$ the exact global Galerkin approximation

$$u_m(x, t) = \sum_{k=0}^{m-1} c_{m,k}(t)\, e_k(x)$$

solving the projected Navier–Stokes ODE system on $[0, \infty)$:

$$c'_{m,k}(t) = -\int_{\mathbb{R}^3} \nabla u_m(x, t) : \nabla e_k(x)\, dx
  + \int_{\mathbb{R}^3} (u_m(x, t) \otimes u_m(x, t)) : \nabla e_k(x)\, dx,
  \qquad c_{m,k}(0) = \int_{\mathbb{R}^3} \langle u_0(x), e_k(x) \rangle\, dx.$$

Global existence is obtained by multiplying the quadratic Galerkin vector field by a smooth radial
bump cutoff equal to $1$ on a ball strictly containing the initial energy sphere, solving the
resulting globally Lipschitz autonomous ODE via `ODE.globalSolution`, and using convective
self-cancellation (`integral_convPairing_self_eq_zero`) to show that $\|c_m(t)\|^2$ is
non-increasing on $[0, \infty)$ so the trajectory never reaches the cutoff region.

## Main declarations

* `IncompressibleNavierStokes.exists_galerkin_solutions`: existence of the full family of Galerkin
  coefficient trajectories $c_{m,k}(t)$ satisfying the exact energy identity, the Galerkin weak
  momentum identity on $\mathbb{R}^3 \times (0, T)$, and uniform modewise time equicontinuity on
  $[0, T]$.
-/

@[expose] public section

open MeasureTheory Set Filter Topology EuclideanSpace
open scoped ContDiff RealInnerProductSpace Gradient NNReal

namespace IncompressibleNavierStokes

/-! ### Elementary calculus, compact support, Cauchy–Schwarz, and product-integral helpers -/

private lemma fderiv_coord_single_eq_gradient_gal (f : Vec3 → ℝ)
    (x : Vec3) (j : Fin 3) : fderiv ℝ f x (single j 1) = ∇ f x j := by
  have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
    (y := fderiv ℝ f x) (x := single j 1)
  rw [show ((InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ f x)) = ∇ f x from rfl] at h1
  rw [← h1, EuclideanSpace.inner_single_right]; simp

private lemma contDiff_grad_coord {w : Vec3 → Vec3} (hw : ContDiff ℝ ∞ w) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x ↦ ∇ (fun y ↦ w y i) x j) :=
  (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp
    (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hw).gradient_right (by simp))

private lemma hasCompactSupport_grad_coord {w : Vec3 → Vec3} (hw_cs : HasCompactSupport w)
    (i j : Fin 3) : HasCompactSupport (fun x ↦ ∇ (fun y ↦ w y i) x j) := by
  refine HasCompactSupport.of_support_subset_isCompact hw_cs fun x hx ↦ ?_
  by_contra hnot
  have hnot_i : x ∉ tsupport (fun y ↦ w y i) := fun hm ↦
    hnot (tsupport_comp_subset (g := fun v : Vec3 ↦ v i) (by simp) w hm)
  have h0 : ∇ (fun y ↦ w y i) x j = 0 := by
    rw [TauCeti.gradient_of_notMem_tsupport hnot_i]; simp
  exact hx h0

private lemma hasCompactSupport_fun_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    {s : Finset ι} {f : ι → α → β} (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  have h : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
  rw [h]
  exact HasCompactSupport.finset_sum hf

private lemma hasCompactSupport_const_mul {f : Vec3 → ℝ} (c : ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ c * f x) :=
  HasCompactSupport.of_support_subset_isCompact hf fun x hx ↦
    subset_tsupport f fun h0 ↦ hx (by simp [h0])

private lemma hasCompactSupport_pow_two {f : Vec3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ f x ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hf fun x hx ↦
    subset_tsupport f fun h0 ↦ hx (by simp [h0])

private lemma hasCompactSupport_inner_left {f g : Vec3 → Vec3} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ ⟪f x, g x⟫) :=
  HasCompactSupport.of_support_subset_isCompact hf fun x hx ↦
    subset_tsupport f fun h0 ↦ hx (by simp [h0])

private lemma hasCompactSupport_inner_right {f g : Vec3 → Vec3} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x ↦ ⟪f x, g x⟫) :=
  HasCompactSupport.of_support_subset_isCompact hg fun x hx ↦
    subset_tsupport g fun h0 ↦ hx (by simp [h0])

private lemma integrable_of_continuous_hasCompactSupport {f : Vec3 → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport hcs

private lemma integrableOn_univ_prod_Ioo_of_continuous_support {f : Spacetime3 → ℝ}
    {K : Set Vec3} {t : ℝ} (hf_cont : Continuous f) (hK : IsCompact K)
    (hf_zero : ∀ x s, x ∉ K → f (x, s) = 0) :
    IntegrableOn f (Set.univ ×ˢ Set.Ioo 0 t) volume := by
  have h1 : IntegrableOn f (K ×ˢ Set.Ioo 0 t) volume :=
    (hf_cont.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)).mono_set
      (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
  have h2 : IntegrableOn f (Kᶜ ×ˢ Set.Ioo 0 t) volume := by
    refine (integrableOn_zero (μ := volume) (s := Kᶜ ×ˢ Set.Ioo 0 t)).congr_fun ?_
      (hK.isClosed.isOpen_compl.measurableSet.prod measurableSet_Ioo)
    intro z hz
    exact (hf_zero z.1 z.2 hz.1).symm
  have hunion : (Set.univ : Set Vec3) ×ˢ Set.Ioo 0 t =
      (K ×ˢ Set.Ioo 0 t) ∪ (Kᶜ ×ˢ Set.Ioo 0 t) := by
    ext ⟨x, s⟩
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_compl_iff]
    tauto
  rw [hunion]
  exact h1.union h2

private lemma setIntegral_univ_prod_Ioo_eq {f : Spacetime3 → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntegrableOn f (Set.univ ×ˢ Set.Ioo 0 t) volume) :
    ∫ z in Set.univ ×ˢ Set.Ioo 0 t, f z = ∫ s in (0 : ℝ)..t, ∫ x, f (x, s) := by
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  have hvol : (volume : Measure Spacetime3) = volume.prod volume := rfl
  rw [hvol] at hf ⊢
  rw [IntegrableOn, ← Measure.prod_restrict] at hf
  rw [← Measure.prod_restrict, integral_prod_symm f hf, Measure.restrict_univ]

/-- Elementary Young-optimization Cauchy–Schwarz inequality for nonnegative integrable majorants. -/
private lemma abs_integral_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h f g : α → ℝ} (hh : Integrable h μ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hbound : ∀ x, |h x| ≤ Real.sqrt (f x) * Real.sqrt (g x)) :
    |∫ x, h x ∂μ| ≤ Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, g x ∂μ) := by
  have hA : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf0
  have hB : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg0
  have hyoung : ∀ lam : ℝ, 0 < lam →
      |∫ x, h x ∂μ| ≤ (lam / 2) * (∫ x, f x ∂μ) + (1 / (2 * lam)) * (∫ x, g x ∂μ) := by
    intro lam hlam
    have hpt : ∀ x, |h x| ≤ (lam / 2) * f x + (1 / (2 * lam)) * g x := fun x ↦ by
      have hsq : 0 ≤ (Real.sqrt lam * Real.sqrt (f x) -
          Real.sqrt lam⁻¹ * Real.sqrt (g x)) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt lam * Real.sqrt lam⁻¹ = 1 := by
        rw [← Real.sqrt_mul hlam.le, mul_inv_cancel₀ hlam.ne', Real.sqrt_one]
      have h1 : (Real.sqrt lam * Real.sqrt (f x)) ^ 2 = lam * f x := by
        rw [mul_pow, Real.sq_sqrt hlam.le, Real.sq_sqrt (hf0 x)]
      have h2 : (Real.sqrt lam⁻¹ * Real.sqrt (g x)) ^ 2 = lam⁻¹ * g x := by
        rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hlam.le), Real.sq_sqrt (hg0 x)]
      have h3 : 2 * (Real.sqrt (f x) * Real.sqrt (g x)) ≤ lam * f x + lam⁻¹ * g x := by
        nlinarith [hsq, hmul, h1, h2]
      have h4 : (1 / (2 * lam)) * g x = lam⁻¹ / 2 * g x := by field_simp [hlam.ne']
      linarith [hbound x, h3, h4]
    have hle : ∫ x, |h x| ∂μ ≤ ∫ x, ((lam / 2) * f x + (1 / (2 * lam)) * g x) ∂μ :=
      integral_mono hh.norm ((hf.const_mul _).add (hg.const_mul _)) hpt
    rw [integral_add (hf.const_mul _) (hg.const_mul _),
      integral_const_mul, integral_const_mul] at hle
    exact (abs_integral_le_integral_abs (f := h)).trans hle
  set A := ∫ x, f x ∂μ
  set B := ∫ x, g x ∂μ
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    by_contra hpos
    push Not at hpos
    have hB_pos : 0 < B := by
      by_contra hB0
      have hBeq : B = 0 := le_antisymm (not_lt.mp hB0) hB
      have := hyoung 1 one_pos
      rw [hA0, hBeq] at this; linarith
    have hlam : 0 < B / |∫ x, h x ∂μ| := div_pos hB_pos hpos
    have hle := hyoung (B / |∫ x, h x ∂μ|) hlam
    rw [hA0, mul_zero, zero_add] at hle
    have hcalc : 1 / (2 * (B / |∫ x, h x ∂μ|)) * B = |∫ x, h x ∂μ| / 2 := by
      field_simp [hB_pos.ne', hpos.ne']
    rw [hcalc] at hle
    linarith
  · by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]
      by_contra hpos
      push Not at hpos
      have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hlam : 0 < |∫ x, h x ∂μ| / A := div_pos hpos hA_pos
      have hle := hyoung (|∫ x, h x ∂μ| / A) hlam
      rw [hB0, mul_zero, add_zero] at hle
      have hcalc : |∫ x, h x ∂μ| / A / 2 * A = |∫ x, h x ∂μ| / 2 := by
        field_simp [hA_pos.ne']
      rw [hcalc] at hle
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hlam : 0 < Real.sqrt B / Real.sqrt A :=
        div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)
      have hle := hyoung (Real.sqrt B / Real.sqrt A) hlam
      have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
      have hsB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
      have hsA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hsB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      have hcalc : Real.sqrt B / Real.sqrt A / 2 * A +
          1 / (2 * (Real.sqrt B / Real.sqrt A)) * B = Real.sqrt A * Real.sqrt B := by
        field_simp [hsA_ne, hsB_ne]
        nlinarith [hsA, hsB]
      rwa [hcalc] at hle

private lemma abs_velGradPairing_le_sqrt (G H : VelGrad3) :
    |velGradPairing G H| ≤ Real.sqrt (velGradNormSq G) * Real.sqrt (velGradNormSq H) := by
  let g : EuclideanSpace ℝ (Fin 3 × Fin 3) := WithLp.toLp 2 fun p ↦ G p.1 p.2
  let h : EuclideanSpace ℝ (Fin 3 × Fin 3) := WithLp.toLp 2 fun p ↦ H p.1 p.2
  have hinner : velGradPairing G H = ⟪g, h⟫ := by
    rw [velGradPairing_apply, PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [g, h, mul_comm]
  have hng : ‖g‖ = Real.sqrt (velGradNormSq G) := by
    rw [PiLp.norm_eq_of_L2, velGradNormSq_apply, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [g]
  have hnh : ‖h‖ = Real.sqrt (velGradNormSq H) := by
    rw [PiLp.norm_eq_of_L2, velGradNormSq_apply, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [h]
  rw [hinner, ← hng, ← hnh]
  exact abs_real_inner_le_norm g h

private lemma abs_convPairing_le {v : Vec3} {H : VelGrad3} {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ i j, |H i j| ≤ M) : |convPairing v H| ≤ 3 * M * ‖v‖ ^ 2 := by
  rw [convPairing_apply]
  have h1 : |∑ i : Fin 3, ∑ j : Fin 3, v i * v j * H i j| ≤
      ∑ i : Fin 3, ∑ j : Fin 3, |v i| * |v j| * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hH i j) (by positivity)
  have h2 : ∑ i : Fin 3, ∑ j : Fin 3, |v i| * |v j| * M =
      M * (|v 0| + |v 1| + |v 2|) ^ 2 := by
    simp only [Fin.sum_univ_three]; ring
  have h3 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp
  have h4 : (|v 0| + |v 1| + |v 2|) ^ 2 ≤ 3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
    nlinarith [sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 1| - |v 2|), sq_nonneg (|v 2| - |v 0|),
      sq_abs (v 0), sq_abs (v 1), sq_abs (v 2)]
  calc |∑ i : Fin 3, ∑ j : Fin 3, v i * v j * H i j|
      ≤ M * (|v 0| + |v 1| + |v 2|) ^ 2 := h2 ▸ h1
    _ ≤ M * (3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := mul_le_mul_of_nonneg_left h4 hM
    _ = 3 * M * ‖v‖ ^ 2 := by rw [h3]; ring

/-! ### Finite-dimensional Galerkin field and ODE construction -/

section FixedLevel

variable {e : ℕ → Vec3 → Vec3} {m : ℕ}

private noncomputable def galerkinField (e : ℕ → Vec3 → Vec3) {m : ℕ}
    (c : EuclideanSpace ℝ (Fin m)) (x : Vec3) : Vec3 :=
  ∑ j : Fin m, c j • e j x

private lemma contDiff_galerkinField
    (he_cd : ∀ k, ContDiff ℝ ∞ (e k)) (c : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ ∞ (galerkinField e c) :=
  ContDiff.sum fun j _ ↦ (contDiff_const (c := c j)).fun_smul (he_cd j)

private lemma hasCompactSupport_galerkinField
    (he_cs : ∀ k, HasCompactSupport (e k)) (c : EuclideanSpace ℝ (Fin m)) :
    HasCompactSupport (galerkinField e c) :=
  hasCompactSupport_fun_sum fun j _ ↦
    HasCompactSupport.of_support_subset_isCompact (he_cs j) fun x hx ↦
      subset_tsupport (e j) fun h0 ↦ hx (by simp [h0])

private lemma spatialDiv_galerkinField
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (c : EuclideanSpace ℝ (Fin m)) (x : Vec3) :
    spatialDiv (galerkinField e c) x = 0 := by
  rw [spatialDiv_apply]
  have hterm : ∀ i : Fin 3, fderiv ℝ (fun y ↦ galerkinField e c y i) x (single i 1) =
      ∑ j : Fin m, c j * fderiv ℝ (fun y ↦ e j y i) x (single i 1) := fun i ↦ by
    have heq : (fun y ↦ galerkinField e c y i) = fun y ↦ ∑ j : Fin m, c j * e j y i := by
      ext y; simp [galerkinField]
    have hdj : ∀ j : Fin m, DifferentiableAt ℝ (fun y ↦ e j y i) x := fun j ↦
      ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (he_prop j).1).differentiable (by simp) x
    have hd : ∀ j : Fin m, DifferentiableAt ℝ (fun y ↦ c j * e j y i) x :=
      fun j ↦ (hdj j).const_mul (c j)
    rw [heq, fderiv_fun_sum fun j _ ↦ hd j, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_const_mul (hdj j), FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  have hdivj := (he_prop j).2.2 x
  rw [spatialDiv_apply] at hdivj
  rw [hdivj, mul_zero]

private lemma gradient_galerkinField
    (he_cd : ∀ k, ContDiff ℝ ∞ (e k)) (c : EuclideanSpace ℝ (Fin m)) (x : Vec3) (i j : Fin 3) :
    ∇ (fun y ↦ galerkinField e c y i) x j = ∑ k : Fin m, c k * ∇ (fun y ↦ e k y i) x j := by
  rw [← fderiv_coord_single_eq_gradient_gal _ x j]
  have heq : (fun y ↦ galerkinField e c y i) = fun y ↦ ∑ k : Fin m, c k * e k y i := by
    ext y; simp [galerkinField]
  have hdk : ∀ k : Fin m, Differentiable ℝ (fun y ↦ e k y i) := fun k ↦
    ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (he_cd k)).differentiable (by simp)
  have hd : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ c k * e k y i) x :=
    fun k ↦ (hdk k x).const_mul (c k)
  rw [heq, fderiv_fun_sum fun k _ ↦ hd k, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_const_mul (hdk k x), FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    fderiv_coord_single_eq_gradient_gal _ x j]

private lemma integral_inner_galerkinField
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (he_orth : ∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0)
    (c : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    ∫ x, ⟪galerkinField e c x, e k x⟫ = c k := by
  have hint : ∀ j : Fin m, Integrable (fun x ↦ c j * ⟪e j x, e k x⟫) volume := fun j ↦
    integrable_of_continuous_hasCompactSupport
      (((he_prop j).1.continuous.inner (he_prop k).1.continuous).const_mul _)
      (hasCompactSupport_const_mul _ (hasCompactSupport_inner_left (he_prop j).2.1))
  have hpt : ∀ x, ⟪galerkinField e c x, e k x⟫ = ∑ j : Fin m, c j * ⟪e j x, e k x⟫ := fun x ↦ by
    simp only [galerkinField, sum_inner, real_inner_smul_left]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  simp_rw [integral_const_mul, he_orth]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
    simp [hne]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma integral_norm_sq_galerkinField
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (he_orth : ∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0)
    (c : EuclideanSpace ℝ (Fin m)) :
    ∫ x, ‖galerkinField e c x‖ ^ 2 = ‖c‖ ^ 2 := by
  have hint : ∀ k : Fin m, Integrable (fun x ↦ c k * ⟪galerkinField e c x, e k x⟫) volume :=
    fun k ↦ integrable_of_continuous_hasCompactSupport
      (((contDiff_galerkinField (fun j ↦ (he_prop j).1) c).continuous.inner
        (he_prop k).1.continuous).const_mul _)
      (hasCompactSupport_const_mul _ (hasCompactSupport_inner_right (he_prop k).2.1))
  have hpt : ∀ x, ‖galerkinField e c x‖ ^ 2 =
      ∑ k : Fin m, c k * ⟪galerkinField e c x, e k x⟫ := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq]
    have h1 : ⟪galerkinField e c x, galerkinField e c x⟫ =
        ⟪galerkinField e c x, ∑ k : Fin m, c k • e k x⟫ := rfl
    rw [h1, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  simp_rw [integral_const_mul, integral_inner_galerkinField he_prop he_orth c]
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma bessel_sq_le {u₀ : Vec3 → Vec3} (hu₀_lp : MemLp u₀ 2 volume)
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (he_orth : ∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0) :
    let c₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k : Fin m ↦ ∫ x, ⟪u₀ x, e k x⟫
    ‖c₀‖ ^ 2 ≤ ∫ x, ‖u₀ x‖ ^ 2 := by
  intro c₀
  have hu₀_sq : Integrable (fun x ↦ ‖u₀ x‖ ^ 2) volume := hu₀_lp.norm.integrable_sq
  have he_lp : ∀ k : Fin m, MemLp (e k) 2 volume := fun k ↦
    (he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1
  have hinner_int : ∀ k : Fin m, Integrable (fun x ↦ ⟪u₀ x, e k x⟫) volume := fun k ↦ by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (hu₀_lp.toLp u₀) ((he_lp k).toLp (e k))
    refine h1.congr ?_
    filter_upwards [hu₀_lp.coeFn_toLp, (he_lp k).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  have hcross : Integrable (fun x ↦ ⟪u₀ x, galerkinField e c₀ x⟫) volume := by
    have heq : (fun x ↦ ⟪u₀ x, galerkinField e c₀ x⟫) =
        fun x ↦ ∑ k : Fin m, c₀ k * ⟪u₀ x, e k x⟫ := by
      ext x; simp [galerkinField, inner_sum, real_inner_smul_right]
    rw [heq]
    exact integrable_finsetSum _ fun k _ ↦ (hinner_int k).const_mul _
  have hgal_sq : Integrable (fun x ↦ ‖galerkinField e c₀ x‖ ^ 2) volume :=
    integrable_of_continuous_hasCompactSupport
      (((contDiff_galerkinField (fun j ↦ (he_prop j).1) c₀).continuous.norm).pow 2)
      (hasCompactSupport_pow_two
        (hasCompactSupport_galerkinField (fun j ↦ (he_prop j).2.1) c₀).norm)
  have hdiff_nonneg : 0 ≤ ∫ x, ‖u₀ x - galerkinField e c₀ x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ x, ‖u₀ x - galerkinField e c₀ x‖ ^ 2 =
      ‖u₀ x‖ ^ 2 - 2 * ⟪u₀ x, galerkinField e c₀ x⟫ + ‖galerkinField e c₀ x‖ ^ 2 := fun x ↦ by
    rw [norm_sub_sq_real]
  simp_rw [hexp] at hdiff_nonneg
  have h12 : Integrable (fun x ↦ ‖u₀ x‖ ^ 2 - 2 * ⟪u₀ x, galerkinField e c₀ x⟫) volume :=
    hu₀_sq.sub (hcross.const_mul 2)
  rw [integral_add h12 hgal_sq, integral_sub hu₀_sq (hcross.const_mul 2), integral_const_mul,
    integral_norm_sq_galerkinField he_prop he_orth c₀] at hdiff_nonneg
  have hcross_val : ∫ x, ⟪u₀ x, galerkinField e c₀ x⟫ = ‖c₀‖ ^ 2 := by
    have heq : (fun x ↦ ⟪u₀ x, galerkinField e c₀ x⟫) =
        fun x ↦ ∑ k : Fin m, c₀ k * ⟪u₀ x, e k x⟫ := by
      ext x; simp [galerkinField, inner_sum, real_inner_smul_right]
    rw [heq, integral_finsetSum _ fun k _ ↦ (hinner_int k).const_mul _]
    simp_rw [integral_const_mul]
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc₀k : c₀ k = ∫ x, ⟪u₀ x, e k x⟫ := rfl
    rw [← hc₀k, Real.norm_eq_abs, sq_abs, sq]
  linarith

/-- Viscous stiffness matrix $A_{k,j} = \int_{\mathbb{R}^3} \nabla e_j : \nabla e_k\,dx$. -/
private noncomputable def galerkinStiff (e : ℕ → Vec3 → Vec3) {m : ℕ} (k j : Fin m) : ℝ :=
  ∫ x, velGradPairing (fun a b ↦ ∇ (fun y ↦ e j y a) x b) (fun a b ↦ ∇ (fun y ↦ e k y a) x b)

/-- Convective trilinear tensor
$B_{k,i,j} = \int_{\mathbb{R}^3} \sum_{a,b} (e_i)_a (e_j)_b \partial_b (e_k)_a\,dx$. -/
private noncomputable def galerkinConv (e : ℕ → Vec3 → Vec3) {m : ℕ} (k i j : Fin m) : ℝ :=
  ∫ x, ∑ a : Fin 3, ∑ b : Fin 3, e i x a * e j x b * ∇ (fun y ↦ e k y a) x b

/-- The unmodified quadratic Galerkin ODE vector field $F_m(c)$. -/
private noncomputable def galerkinRHS (e : ℕ → Vec3 → Vec3) {m : ℕ}
    (c : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k : Fin m ↦
    -(∑ j : Fin m, galerkinStiff e k j * c j) +
      ∑ i : Fin m, ∑ j : Fin m, galerkinConv e k i j * c i * c j

private lemma contDiff_galerkinRHS (e : ℕ → Vec3 → Vec3) (m : ℕ) :
    ContDiff ℝ ∞ (galerkinRHS e (m := m)) := by
  have hlin : ContDiff ℝ ∞ (EuclideanSpace.equiv (Fin m) ℝ).symm :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.contDiff
  have hproj : ∀ j : Fin m, ContDiff ℝ ∞ (fun c : EuclideanSpace ℝ (Fin m) ↦ c j) := fun j ↦
    (proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff
  have hcoord : ContDiff ℝ ∞ (fun c : EuclideanSpace ℝ (Fin m) ↦ fun k : Fin m ↦
      -(∑ j : Fin m, galerkinStiff e k j * c j) +
        ∑ i : Fin m, ∑ j : Fin m, galerkinConv e k i j * c i * c j) := by
    rw [contDiff_pi]
    intro k
    refine (ContDiff.sum fun j _ ↦ contDiff_const.mul (hproj j)).neg.add ?_
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (contDiff_const.mul (hproj i)).mul (hproj j)
  exact hlin.comp hcoord

private lemma integral_velGradPairing_galerkinField
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (c : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    ∫ x, velGradPairing (fun a b ↦ ∇ (fun y ↦ galerkinField e c y a) x b)
        (fun a b ↦ ∇ (fun y ↦ e k y a) x b) =
      ∑ j : Fin m, galerkinStiff e k j * c j := by
  have he_cd : ∀ r, ContDiff ℝ ∞ (e r) := fun r ↦ (he_prop r).1
  have hstiff_int : ∀ j : Fin m, Integrable (fun x ↦
      c j * velGradPairing (fun a b ↦ ∇ (fun y ↦ e j y a) x b)
        (fun a b ↦ ∇ (fun y ↦ e k y a) x b)) volume := fun j ↦
    integrable_of_continuous_hasCompactSupport
      (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
        continuous_finsetSum _ fun b _ ↦
          (contDiff_grad_coord (he_cd j) a b).continuous.mul
            (contDiff_grad_coord (he_cd k) a b).continuous))
      (hasCompactSupport_const_mul _ (hasCompactSupport_fun_sum fun a _ ↦
        hasCompactSupport_fun_sum fun b _ ↦
          (hasCompactSupport_grad_coord (he_prop j).2.1 a b).mul_right))
  have hpt : ∀ x, velGradPairing (fun a b ↦ ∇ (fun y ↦ galerkinField e c y a) x b)
        (fun a b ↦ ∇ (fun y ↦ e k y a) x b) =
      ∑ j : Fin m, c j * velGradPairing (fun a b ↦ ∇ (fun y ↦ e j y a) x b)
        (fun a b ↦ ∇ (fun y ↦ e k y a) x b) := fun x ↦ by
    simp_rw [velGradPairing_apply, gradient_galerkinField he_cd, Finset.sum_mul, Finset.mul_sum]
    calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ j : Fin m,
            c j * ∇ (fun y ↦ e j y a) x b * ∇ (fun y ↦ e k y a) x b
        = ∑ a : Fin 3, ∑ j : Fin m, ∑ b : Fin 3,
            c j * ∇ (fun y ↦ e j y a) x b * ∇ (fun y ↦ e k y a) x b :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ j : Fin m, ∑ a : Fin 3, ∑ b : Fin 3,
            c j * (∇ (fun y ↦ e j y a) x b * ∇ (fun y ↦ e k y a) x b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ ↦ hstiff_int j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, galerkinStiff, mul_comm]

private lemma galerkinRHS_apply_eq_integrals
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (c : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    galerkinRHS e c k =
      -(∫ x, velGradPairing (fun a b ↦ ∇ (fun y ↦ galerkinField e c y a) x b)
          (fun a b ↦ ∇ (fun y ↦ e k y a) x b)) +
        ∫ x, convPairing (galerkinField e c x) (fun a b ↦ ∇ (fun y ↦ e k y a) x b) := by
  have he_cd : ∀ r, ContDiff ℝ ∞ (e r) := fun r ↦ (he_prop r).1
  have hstiff_eq := integral_velGradPairing_galerkinField he_prop c k
  have hconv_int : ∀ i j : Fin m, Integrable (fun x ↦
      c i * c j * ∑ a : Fin 3, ∑ b : Fin 3, e i x a * e j x b * ∇ (fun y ↦ e k y a) x b)
        volume := fun i j ↦
    integrable_of_continuous_hasCompactSupport
      (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
        continuous_finsetSum _ fun b _ ↦
          (((proj a : Vec3 →L[ℝ] ℝ).continuous.comp (he_cd i).continuous).mul
            ((proj b : Vec3 →L[ℝ] ℝ).continuous.comp (he_cd j).continuous)).mul
              (contDiff_grad_coord (he_cd k) a b).continuous))
      (hasCompactSupport_const_mul _ (hasCompactSupport_fun_sum fun a _ ↦
        hasCompactSupport_fun_sum fun b _ ↦
          (hasCompactSupport_grad_coord (he_prop k).2.1 a b).mul_left))
  have hconv_eq : ∫ x, convPairing (galerkinField e c x) (fun a b ↦ ∇ (fun y ↦ e k y a) x b) =
      ∑ i : Fin m, ∑ j : Fin m, galerkinConv e k i j * c i * c j := by
    have hpt : ∀ x, convPairing (galerkinField e c x) (fun a b ↦ ∇ (fun y ↦ e k y a) x b) =
        ∑ i : Fin m, ∑ j : Fin m, c i * c j *
          ∑ a : Fin 3, ∑ b : Fin 3, e i x a * e j x b * ∇ (fun y ↦ e k y a) x b := fun x ↦ by
      rw [convPairing_apply]
      have hcoord : ∀ a : Fin 3, galerkinField e c x a = ∑ i : Fin m, c i * e i x a := fun a ↦ by
        simp [galerkinField]
      have hstep : ∀ a b : Fin 3,
          galerkinField e c x a * galerkinField e c x b * ∇ (fun y ↦ e k y a) x b =
            ∑ i : Fin m, ∑ j : Fin m,
              c i * e i x a * (c j * e j x b) * ∇ (fun y ↦ e k y a) x b := fun a b ↦ by
        rw [hcoord a, hcoord b, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hstep]
      calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin m, ∑ j : Fin m,
              c i * e i x a * (c j * e j x b) * ∇ (fun y ↦ e k y a) x b
          = ∑ a : Fin 3, ∑ i : Fin m, ∑ b : Fin 3, ∑ j : Fin m,
              c i * e i x a * (c j * e j x b) * ∇ (fun y ↦ e k y a) x b :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ i : Fin m, ∑ a : Fin 3, ∑ b : Fin 3, ∑ j : Fin m,
              c i * e i x a * (c j * e j x b) * ∇ (fun y ↦ e k y a) x b := Finset.sum_comm
        _ = ∑ i : Fin m, ∑ a : Fin 3, ∑ j : Fin m, ∑ b : Fin 3,
              c i * e i x a * (c j * e j x b) * ∇ (fun y ↦ e k y a) x b :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin m, c i * c j *
              ∑ a : Fin 3, ∑ b : Fin 3, e i x a * e j x b * ∇ (fun y ↦ e k y a) x b := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hconv_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hconv_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, galerkinConv]; ring
  change -(∑ j : Fin m, galerkinStiff e k j * c j) +
      ∑ i : Fin m, ∑ j : Fin m, galerkinConv e k i j * c i * c j = _
  rw [hstiff_eq, hconv_eq]

private lemma inner_galerkinRHS_self
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (c : EuclideanSpace ℝ (Fin m)) :
    ⟪galerkinRHS e c, c⟫ =
      -∫ x, velGradNormSq (fun a b ↦ ∇ (fun y ↦ galerkinField e c y a) x b) := by
  have he_cd : ∀ r, ContDiff ℝ ∞ (e r) := fun r ↦ (he_prop r).1
  have he_cs : ∀ r, HasCompactSupport (e r) := fun r ↦ (he_prop r).2.1
  have hu_cd : ContDiff ℝ ∞ (galerkinField e c) := contDiff_galerkinField he_cd c
  have hu_cs : HasCompactSupport (galerkinField e c) := hasCompactSupport_galerkinField he_cs c
  have hu_div : ∀ x, spatialDiv (galerkinField e c) x = 0 := spatialDiv_galerkinField he_prop c
  rw [PiLp.inner_apply]
  have hterm : ∀ k : Fin m, ⟪galerkinRHS e c k, c k⟫ =
      -(∫ x, c k * velGradPairing (fun a b ↦ ∇ (fun y ↦ galerkinField e c y a) x b)
          (fun a b ↦ ∇ (fun y ↦ e k y a) x b)) +
        ∫ x, c k * convPairing (galerkinField e c x) (fun a b ↦ ∇ (fun y ↦ e k y a) x b) := by
    intro k
    rw [RCLike.inner_apply, conj_trivial, galerkinRHS_apply_eq_integrals he_prop c k,
      mul_add, mul_neg, integral_const_mul, integral_const_mul]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hv_int : ∀ k : Fin m, Integrable (fun x ↦
      c k * velGradPairing (fun a b ↦ ∇ (fun y ↦ galerkinField e c y a) x b)
        (fun a b ↦ ∇ (fun y ↦ e k y a) x b)) volume := fun k ↦
    integrable_of_continuous_hasCompactSupport
      (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
        continuous_finsetSum _ fun b _ ↦
          (contDiff_grad_coord hu_cd a b).continuous.mul
            (contDiff_grad_coord (he_cd k) a b).continuous))
      (hasCompactSupport_const_mul _ (hasCompactSupport_fun_sum fun a _ ↦
        hasCompactSupport_fun_sum fun b _ ↦
          (hasCompactSupport_grad_coord (he_cs k) a b).mul_left))
  have hc_int : ∀ k : Fin m, Integrable (fun x ↦
      c k * convPairing (galerkinField e c x) (fun a b ↦ ∇ (fun y ↦ e k y a) x b)) volume :=
    fun k ↦ integrable_of_continuous_hasCompactSupport
      (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
        continuous_finsetSum _ fun b _ ↦
          (((proj a : Vec3 →L[ℝ] ℝ).continuous.comp hu_cd.continuous).mul
            ((proj b : Vec3 →L[ℝ] ℝ).continuous.comp hu_cd.continuous)).mul
              (contDiff_grad_coord (he_cd k) a b).continuous))
      (hasCompactSupport_const_mul _ (hasCompactSupport_fun_sum fun a _ ↦
        hasCompactSupport_fun_sum fun b _ ↦
          (hasCompactSupport_grad_coord (he_cs k) a b).mul_left))
  rw [← integral_finsetSum _ fun k _ ↦ hv_int k, ← integral_finsetSum _ fun k _ ↦ hc_int k]
  have h1 : (fun x ↦ ∑ k : Fin m,
        c k * velGradPairing (fun a b ↦ ∇ (fun y ↦ galerkinField e c y a) x b)
          (fun a b ↦ ∇ (fun y ↦ e k y a) x b)) =
      fun x ↦ velGradNormSq (fun a b ↦ ∇ (fun y ↦ galerkinField e c y a) x b) := by
    ext x
    simp_rw [velGradPairing_apply, velGradNormSq_apply, Finset.mul_sum]
    calc ∑ k : Fin m, ∑ a : Fin 3, ∑ b : Fin 3,
            c k * (∇ (fun y ↦ galerkinField e c y a) x b * ∇ (fun y ↦ e k y a) x b)
        = ∑ a : Fin 3, ∑ k : Fin m, ∑ b : Fin 3,
            c k * (∇ (fun y ↦ galerkinField e c y a) x b * ∇ (fun y ↦ e k y a) x b) :=
          Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin m,
            c k * (∇ (fun y ↦ galerkinField e c y a) x b * ∇ (fun y ↦ e k y a) x b) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ b : Fin 3, (∇ (fun y ↦ galerkinField e c y a) x b) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [sq, gradient_galerkinField he_cd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (fun x ↦ ∑ k : Fin m,
        c k * convPairing (galerkinField e c x) (fun a b ↦ ∇ (fun y ↦ e k y a) x b)) =
      fun x ↦ convPairing (galerkinField e c x)
        (fun a b ↦ ∇ (fun y ↦ galerkinField e c y a) x b) := by
    ext x
    simp_rw [convPairing_apply, Finset.mul_sum]
    calc ∑ k : Fin m, ∑ a : Fin 3, ∑ b : Fin 3,
            c k * (galerkinField e c x a * galerkinField e c x b * ∇ (fun y ↦ e k y a) x b)
        = ∑ a : Fin 3, ∑ k : Fin m, ∑ b : Fin 3,
            c k * (galerkinField e c x a * galerkinField e c x b * ∇ (fun y ↦ e k y a) x b) :=
          Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin m,
            c k * (galerkinField e c x a * galerkinField e c x b * ∇ (fun y ↦ e k y a) x b) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ b : Fin 3,
            galerkinField e c x a * galerkinField e c x b *
              ∇ (fun y ↦ galerkinField e c y a) x b := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [gradient_galerkinField he_cd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2, integral_convPairing_self_eq_zero hu_cd hu_cs hu_div, add_zero]

private lemma integrableOn_velGradNormSq_galerkinField
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    {cm : ℝ → EuclideanSpace ℝ (Fin m)} (hcm_cont : Continuous cm) (t : ℝ) :
    IntegrableOn
      (fun z : Spacetime3 ↦
        velGradNormSq (spatialVelGrad (fun w ↦ galerkinField e (cm w.2) w.1) z))
      (Set.univ ×ˢ Set.Ioo 0 t) volume := by
  let K : Set Vec3 := ⋃ j : Fin m, tsupport (e j)
  have hK : IsCompact K := isCompact_iUnion fun j ↦ (he_prop j).2.1
  have hcoord : ∀ a b : Fin 3, Continuous (fun z : Spacetime3 ↦
      spatialVelGrad (fun w ↦ galerkinField e (cm w.2) w.1) z a b) := fun a b ↦ by
    have hsum : (fun z : Spacetime3 ↦
          spatialVelGrad (fun w ↦ galerkinField e (cm w.2) w.1) z a b) =
        fun z ↦ ∑ k : Fin m, cm z.2 k * ∇ (fun y ↦ e k y a) z.1 b := by
      ext z
      exact gradient_galerkinField (fun r ↦ (he_prop r).1) (cm z.2) z.1 a b
    rw [hsum]
    exact continuous_finsetSum _ fun k _ ↦
      ((proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.comp
        (hcm_cont.comp continuous_snd)).mul
        ((contDiff_grad_coord (he_prop k).1 a b).continuous.comp continuous_fst)
  have hcont : Continuous (fun z : Spacetime3 ↦
      velGradNormSq (spatialVelGrad (fun w ↦ galerkinField e (cm w.2) w.1) z)) :=
    continuous_finsetSum _ fun a _ ↦
      continuous_finsetSum _ fun b _ ↦ (hcoord a b).pow 2
  have hzero : ∀ x s, x ∉ K →
      velGradNormSq (spatialVelGrad (fun w ↦ galerkinField e (cm w.2) w.1) (x, s)) = 0 := by
    intro x s hx
    rw [velGradNormSq_apply]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hg : spatialVelGrad (fun w ↦ galerkinField e (cm w.2) w.1) (x, s) a b =
        ∑ k : Fin m, cm s k * ∇ (fun y ↦ e k y a) x b :=
      gradient_galerkinField (fun r ↦ (he_prop r).1) (cm s) x a b
    rw [hg]
    have h0 : ∑ k : Fin m, cm s k * ∇ (fun y ↦ e k y a) x b = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hxk : x ∉ tsupport (e k) := fun hm ↦ hx (Set.mem_iUnion.mpr ⟨k, hm⟩)
      have hxka : x ∉ tsupport (fun y ↦ e k y a) := fun hm ↦
        hxk (tsupport_comp_subset (g := fun u : Vec3 ↦ u a) (by simp) (e k) hm)
      rw [TauCeti.gradient_of_notMem_tsupport hxka]; simp
    rw [h0, zero_pow two_ne_zero]
  exact integrableOn_univ_prod_Ioo_of_continuous_support hcont hK hzero

/-- Smooth cutoff ODE solution at fixed truncation level $m$. -/
private lemma exists_galerkin_level_solution {T : ℝ} {u₀ : Vec3 → Vec3}
    (hu₀_lp : MemLp u₀ 2 volume)
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (he_orth : ∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0) (m : ℕ) :
    ∃ cm : ℝ → EuclideanSpace ℝ (Fin m),
      Continuous cm ∧
      (∀ k : Fin m, cm 0 k = ∫ x, ⟪u₀ x, e k x⟫) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt cm (galerkinRHS e (cm t)) t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖cm t‖ ^ 2 ≤ ∫ x, ‖u₀ x‖ ^ 2) ∧
      (∀ t ∈ Set.Icc 0 T,
        ‖cm t‖ ^ 2 +
          2 * ∫ z in Set.univ ×ˢ Set.Ioo 0 t,
            velGradNormSq (spatialVelGrad (fun w ↦ galerkinField e (cm w.2) w.1) z) =
          ‖cm 0‖ ^ 2) := by
  let E₀ : ℝ := ∫ x, ‖u₀ x‖ ^ 2
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let c₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k : Fin m ↦ ∫ x, ⟪u₀ x, e k x⟫
  have hc₀_le : ‖c₀‖ ^ 2 ≤ E₀ := bessel_sq_le hu₀_lp he_prop he_orth
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
    { rIn := Real.sqrt (E₀ + 1)
      rOut := Real.sqrt (E₀ + 2)
      rIn_pos := Real.sqrt_pos.mpr (by linarith)
      rIn_lt_rOut := Real.sqrt_lt_sqrt (by linarith) (by linarith) }
  let v : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun c ↦ b c • galerkinRHS e c
  have hv_cd : ContDiff ℝ 1 v :=
    (b.contDiff (n := 1)).smul ((contDiff_galerkinRHS e m).of_le (by simp))
  have hv_cs : HasCompactSupport v := b.hasCompactSupport.smul_right
  have hdf_cont : Continuous (fderiv ℝ v) := hv_cd.continuous_fderiv one_ne_zero
  have hdf_cs : HasCompactSupport (fderiv ℝ v) := hv_cs.fderiv ℝ
  obtain ⟨C, hC⟩ := hdf_cs.exists_bound_of_continuous hdf_cont
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hv_lip : LipschitzWith K v := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hv_cd.differentiable one_ne_zero) fun c ↦ ?_
    change ‖fderiv ℝ v c‖ ≤ max C 0
    exact (hC c).trans (le_max_left C 0)
  let cm : ℝ → EuclideanSpace ℝ (Fin m) := ODE.globalSolution v hv_lip c₀
  have hcm_cont : Continuous cm := ODE.continuous_globalSolution_apply v hv_lip c₀
  have hcm0 : cm 0 = c₀ := ODE.globalSolution_zero v hv_lip c₀
  have hcm_deriv : ∀ t, HasDerivAt cm (v (cm t)) t := ODE.hasDerivAt_globalSolution v hv_lip c₀
  have hnorm_deriv : ∀ t, HasDerivAt (fun s ↦ ‖cm s‖ ^ 2)
      (-2 * b (cm t) *
        ∫ x, velGradNormSq (fun a b ↦ ∇ (fun y ↦ galerkinField e (cm t) y a) x b)) t := by
    intro t
    have hd1 : HasDerivAt (fun s ↦ ⟪cm s, cm s⟫) (⟪cm t, v (cm t)⟫ + ⟪v (cm t), cm t⟫) t :=
      (hcm_deriv t).inner ℝ (hcm_deriv t)
    have hval : ⟪cm t, v (cm t)⟫ + ⟪v (cm t), cm t⟫ =
        -2 * b (cm t) *
          ∫ x, velGradNormSq (fun a b ↦ ∇ (fun y ↦ galerkinField e (cm t) y a) x b) := by
      rw [real_inner_comm (cm t) (v (cm t))]
      dsimp only [v]
      rw [real_inner_smul_right, ← real_inner_comm (cm t) (galerkinRHS e (cm t)),
        inner_galerkinRHS_self he_prop (cm t)]
      ring
    rw [hval] at hd1
    exact hd1.congr_of_eventuallyEq (.of_forall fun s ↦ (real_inner_self_eq_norm_sq (cm s)).symm)
  have hdiss_cont : Continuous (fun s ↦
      ∫ x, velGradNormSq (fun a b ↦ ∇ (fun y ↦ galerkinField e (cm s) y a) x b)) := by
    have heq : (fun s ↦ ∫ x, velGradNormSq (fun a b ↦ ∇ (fun y ↦ galerkinField e (cm s) y a) x b)) =
        fun s ↦ -⟪galerkinRHS e (cm s), cm s⟫ := by
      ext s; rw [inner_galerkinRHS_self he_prop (cm s), neg_neg]
    rw [heq]
    exact (((contDiff_galerkinRHS e m).continuous.comp hcm_cont).inner hcm_cont).neg
  have hrhs_cont : Continuous (fun s ↦ -2 * b (cm s) *
      ∫ x, velGradNormSq (fun a b ↦ ∇ (fun y ↦ galerkinField e (cm s) y a) x b)) :=
    (continuous_const.mul (b.continuous.comp hcm_cont)).mul hdiss_cont
  have hnorm_le : ∀ t : ℝ, 0 ≤ t → ‖cm t‖ ^ 2 ≤ ‖c₀‖ ^ 2 := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hnorm_deriv s) (hrhs_cont.intervalIntegrable 0 t)
    have hnonpos : ∫ s in (0 : ℝ)..t, (-2 * b (cm s) *
        ∫ x, velGradNormSq (fun a b ↦ ∇ (fun y ↦ galerkinField e (cm s) y a) x b)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_nonpos measurableSet_Ioc fun s _ ↦ ?_
      have hb0 : 0 ≤ b (cm s) := b.nonneg
      have hd0 : 0 ≤ ∫ x, velGradNormSq (fun a b ↦ ∇ (fun y ↦ galerkinField e (cm s) y a) x b) :=
        integral_nonneg fun _ ↦ velGradNormSq_nonneg _
      nlinarith
    rw [hcm0] at hftc
    linarith
  have hb_one : ∀ t : ℝ, 0 ≤ t → b (cm t) = 1 := by
    intro t ht
    refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le ((hnorm_le t ht).trans (by linarith))
  have hv_eq : ∀ t : ℝ, 0 ≤ t → v (cm t) = galerkinRHS e (cm t) := fun t ht ↦ by
    dsimp only [v]; rw [hb_one t ht, one_smul]
  refine ⟨cm, hcm_cont, fun k ↦ by rw [hcm0], fun t ht ↦ ?_,
    fun t ht ↦ (hnorm_le t ht).trans hc₀_le, fun t ht ↦ ?_⟩
  · rw [← hv_eq t ht]; exact hcm_deriv t
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hnorm_deriv s) (hrhs_cont.intervalIntegrable 0 t)
    have hcongr : ∫ s in (0 : ℝ)..t, (-2 * b (cm s) *
          ∫ x, velGradNormSq (fun a b ↦ ∇ (fun y ↦ galerkinField e (cm s) y a) x b)) =
        -2 * ∫ s in (0 : ℝ)..t,
          ∫ x, velGradNormSq (fun a b ↦ ∇ (fun y ↦ galerkinField e (cm s) y a) x b) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      rw [hb_one s hs.1]; ring
    rw [hcongr] at hftc
    have hprod := setIntegral_univ_prod_Ioo_eq ht.1
      (integrableOn_velGradNormSq_galerkinField he_prop hcm_cont t)
    have hsame : ∫ s in (0 : ℝ)..t, ∫ x,
        velGradNormSq (spatialVelGrad (fun w ↦ galerkinField e (cm w.2) w.1) (x, s)) =
        ∫ s in (0 : ℝ)..t, ∫ x,
          velGradNormSq (fun a b ↦ ∇ (fun y ↦ galerkinField e (cm s) y a) x b) := rfl
    rw [hprod, hsame]
    linarith [hftc]

/-- Weak momentum identity at fixed level `m` and mode `kf : Fin m`. -/
private lemma galerkin_weak_momentum {T : ℝ} (hT : 0 < T)
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (he_orth : ∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0)
    {cm : ℝ → EuclideanSpace ℝ (Fin m)} (hcm_cont : Continuous cm)
    (hcm_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt cm (galerkinRHS e (cm t)) t)
    (kf : Fin m) {η : ℝ → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_sub : tsupport η ⊆ Set.Ioo 0 T) :
    let u : Spacetime3 → Vec3 := fun w ↦ galerkinField e (cm w.2) w.1
    ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
      (-⟪u z, deriv η z.2 • e kf z.1⟫ +
        velGradPairing (spatialVelGrad u z)
          (fun i j ↦ η z.2 * ∇ (fun y ↦ e kf y i) z.1 j) -
        convPairing (u z) (fun i j ↦ η z.2 * ∇ (fun y ↦ e kf y i) z.1 j)) = 0 := by
  intro u
  have hη0 : η 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ (lt_irrefl (0 : ℝ)) (hη_sub hm).1
  have hηT : η T = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ (lt_irrefl T) (hη_sub hm).2
  let hproj_clm : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := proj kf
  have hcoord_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun t ↦ cm t kf) (galerkinRHS e (cm s) kf) s := fun s hs ↦
    hproj_clm.hasFDerivAt.comp_hasDerivAt s (hcm_deriv s hs.1)
  have hprod_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun t ↦ cm t kf * η t)
        (galerkinRHS e (cm s) kf * η s + cm s kf * deriv η s) s := fun s hs ↦
    (hcoord_deriv s hs).mul (hη_cd.differentiable (by simp) s).hasDerivAt
  have hcont_integrand : Continuous (fun s ↦
      galerkinRHS e (cm s) kf * η s + cm s kf * deriv η s) :=
    ((hproj_clm.continuous.comp ((contDiff_galerkinRHS e m).continuous.comp hcm_cont)).mul
      hη_cd.continuous).add
      ((hproj_clm.continuous.comp hcm_cont).mul (hη_cd.continuous_deriv (by simp)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hprod_deriv s (by rwa [Set.uIcc_of_le hT.le] at hs))
    (hcont_integrand.intervalIntegrable 0 T)
  rw [hηT, hη0, mul_zero, mul_zero, sub_self] at hftc
  have hneg_zero : ∫ s in (0 : ℝ)..T,
      (-cm s kf * deriv η s - galerkinRHS e (cm s) kf * η s) = 0 := by
    have hrew : (fun s ↦ -cm s kf * deriv η s - galerkinRHS e (cm s) kf * η s) =
        fun s ↦ -(galerkinRHS e (cm s) kf * η s + cm s kf * deriv η s) := by
      ext s; ring
    rw [hrew, intervalIntegral.integral_neg, hftc, neg_zero]
  let g : Spacetime3 → ℝ := fun z ↦
    -⟪u z, deriv η z.2 • e kf z.1⟫ +
      velGradPairing (spatialVelGrad u z) (fun i j ↦ η z.2 * ∇ (fun y ↦ e kf y i) z.1 j) -
      convPairing (u z) (fun i j ↦ η z.2 * ∇ (fun y ↦ e kf y i) z.1 j)
  have hslice : ∀ s : ℝ, ∫ x, g (x, s) =
      -cm s kf * deriv η s - galerkinRHS e (cm s) kf * η s := by
    intro s
    have he_cd : ∀ r, ContDiff ℝ ∞ (e r) := fun r ↦ (he_prop r).1
    have he_cs : ∀ r, HasCompactSupport (e r) := fun r ↦ (he_prop r).2.1
    have hu_cd : ContDiff ℝ ∞ (galerkinField e (cm s)) := contDiff_galerkinField he_cd (cm s)
    have hint1 : Integrable (fun x ↦ -⟪u (x, s), deriv η s • e kf x⟫) volume :=
      integrable_of_continuous_hasCompactSupport
        (continuous_neg.comp (hu_cd.continuous.inner (𝕜 := ℝ)
          ((he_cd kf).continuous.const_smul (deriv η s))))
        ((hasCompactSupport_inner_right (HasCompactSupport.of_support_subset_isCompact (he_cs kf)
          fun x hx ↦ subset_tsupport (e kf) fun h0 ↦ hx (by simp [h0]))).neg)
    have hint2 : Integrable (fun x ↦ velGradPairing (spatialVelGrad u (x, s))
          (fun i j ↦ η s * ∇ (fun y ↦ e kf y i) x j)) volume :=
      integrable_of_continuous_hasCompactSupport
        (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          (contDiff_grad_coord hu_cd i j).continuous.mul
            (continuous_const.mul (contDiff_grad_coord (he_cd kf) i j).continuous))
        (hasCompactSupport_fun_sum fun i _ ↦ hasCompactSupport_fun_sum fun j _ ↦
          (hasCompactSupport_const_mul _ (hasCompactSupport_grad_coord (he_cs kf) i j)).mul_left)
    have hint3 : Integrable (fun x ↦ convPairing (u (x, s))
          (fun i j ↦ η s * ∇ (fun y ↦ e kf y i) x j)) volume :=
      integrable_of_continuous_hasCompactSupport
        (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp hu_cd.continuous).mul
            ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp hu_cd.continuous)).mul
              (continuous_const.mul (contDiff_grad_coord (he_cd kf) i j).continuous))
        (hasCompactSupport_fun_sum fun i _ ↦ hasCompactSupport_fun_sum fun j _ ↦
          (hasCompactSupport_const_mul _ (hasCompactSupport_grad_coord (he_cs kf) i j)).mul_left)
    have hint12 : Integrable (fun x ↦ -⟪u (x, s), deriv η s • e kf x⟫ +
        velGradPairing (spatialVelGrad u (x, s))
          (fun i j ↦ η s * ∇ (fun y ↦ e kf y i) x j)) volume := hint1.add hint2
    dsimp only [g]
    rw [integral_sub hint12 hint3, integral_add hint1 hint2]
    have ht1 : ∫ x, -⟪u (x, s), deriv η s • e kf x⟫ = -cm s kf * deriv η s := by
      have hrew : (fun x ↦ -⟪u (x, s), deriv η s • e kf x⟫) =
          fun x ↦ (-deriv η s) * ⟪galerkinField e (cm s) x, e kf x⟫ := by
        ext x; dsimp only [u]; rw [real_inner_smul_right]; ring
      rw [hrew, integral_const_mul, integral_inner_galerkinField he_prop he_orth (cm s) kf]; ring
    have ht2 : ∫ x, velGradPairing (spatialVelGrad u (x, s))
          (fun i j ↦ η s * ∇ (fun y ↦ e kf y i) x j) =
        η s * ∫ x, velGradPairing (fun i j ↦ ∇ (fun y ↦ galerkinField e (cm s) y i) x j)
          (fun i j ↦ ∇ (fun y ↦ e kf y i) x j) := by
      have hrew : (fun x ↦ velGradPairing (spatialVelGrad u (x, s))
            (fun i j ↦ η s * ∇ (fun y ↦ e kf y i) x j)) =
          fun x ↦ η s * velGradPairing (fun i j ↦ ∇ (fun y ↦ galerkinField e (cm s) y i) x j)
            (fun i j ↦ ∇ (fun y ↦ e kf y i) x j) := by
        ext x
        simp only [velGradPairing_apply, spatialVelGrad_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [u]; ring
      rw [hrew, integral_const_mul]
    have ht3 : ∫ x, convPairing (u (x, s)) (fun i j ↦ η s * ∇ (fun y ↦ e kf y i) x j) =
        η s * ∫ x, convPairing (galerkinField e (cm s) x)
          (fun i j ↦ ∇ (fun y ↦ e kf y i) x j) := by
      have hrew : (fun x ↦ convPairing (u (x, s)) (fun i j ↦ η s * ∇ (fun y ↦ e kf y i) x j)) =
          fun x ↦ η s * convPairing (galerkinField e (cm s) x)
            (fun i j ↦ ∇ (fun y ↦ e kf y i) x j) := by
        ext x
        simp only [convPairing_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [u]; ring
      rw [hrew, integral_const_mul]
    rw [ht1, ht2, ht3, galerkinRHS_apply_eq_integrals he_prop (cm s) kf]; ring
  have hg_cont : Continuous g := by
    have hu_cont : Continuous u :=
      continuous_finsetSum _ fun j _ ↦
        ((proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.comp
          (hcm_cont.comp continuous_snd)).smul
          ((he_prop j).1.continuous.comp continuous_fst)
    have hgrad_cont : ∀ i j : Fin 3, Continuous (fun z : Spacetime3 ↦
        spatialVelGrad u z i j) := fun i j ↦ by
      have hsum : (fun z : Spacetime3 ↦ spatialVelGrad u z i j) =
          fun z ↦ ∑ r : Fin m, cm z.2 r * ∇ (fun y ↦ e r y i) z.1 j := by
        ext z
        exact gradient_galerkinField (fun r ↦ (he_prop r).1) (cm z.2) z.1 i j
      rw [hsum]
      exact continuous_finsetSum _ fun r _ ↦
        ((proj r : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.comp
          (hcm_cont.comp continuous_snd)).mul
          ((contDiff_grad_coord (he_prop r).1 i j).continuous.comp continuous_fst)
    have ht1 : Continuous (fun z : Spacetime3 ↦ -⟪u z, deriv η z.2 • e kf z.1⟫) :=
      (hu_cont.inner (((hη_cd.continuous_deriv (by simp)).comp continuous_snd).smul
        ((he_prop kf).1.continuous.comp continuous_fst))).neg
    have ht2 : Continuous (fun z : Spacetime3 ↦
        velGradPairing (spatialVelGrad u z) (fun i j ↦ η z.2 * ∇ (fun y ↦ e kf y i) z.1 j)) :=
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (hgrad_cont i j).mul
          ((hη_cd.continuous.comp continuous_snd).mul
            ((contDiff_grad_coord (he_prop kf).1 i j).continuous.comp continuous_fst))
    have ht3 : Continuous (fun z : Spacetime3 ↦
        convPairing (u z) (fun i j ↦ η z.2 * ∇ (fun y ↦ e kf y i) z.1 j)) :=
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp hu_cont).mul
          ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp hu_cont)).mul
            ((hη_cd.continuous.comp continuous_snd).mul
              ((contDiff_grad_coord (he_prop kf).1 i j).continuous.comp continuous_fst))
    exact (ht1.add ht2).sub ht3
  have hg_zero : ∀ x s, x ∉ tsupport (e kf) → g (x, s) = 0 := by
    intro x s hx
    have he0 : e kf x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hgrad0 : ∀ i j : Fin 3, ∇ (fun y ↦ e kf y i) x j = 0 := fun i j ↦ by
      have hxi : x ∉ tsupport (fun y ↦ e kf y i) := fun hm ↦
        hx (tsupport_comp_subset (g := fun v : Vec3 ↦ v i) (by simp) (e kf) hm)
      rw [TauCeti.gradient_of_notMem_tsupport hxi]; simp
    dsimp only [g]
    simp [he0, hgrad0, velGradPairing_apply, convPairing_apply]
  have hg_int : IntegrableOn g (Set.univ ×ˢ Set.Ioo 0 T) volume :=
    integrableOn_univ_prod_Ioo_of_continuous_support hg_cont (he_prop kf).2.1 hg_zero
  change ∫ z in Set.univ ×ˢ Set.Ioo 0 T, g z = 0
  rw [setIntegral_univ_prod_Ioo_eq hT.le hg_int]
  simp_rw [hslice]
  exact hneg_zero

private lemma abs_galerkin_visc_le
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (c : EuclideanSpace ℝ (Fin m)) (kf : Fin m) :
    |∫ x, velGradPairing (fun i j ↦ ∇ (fun y ↦ galerkinField e c y i) x j)
        (fun i j ↦ ∇ (fun y ↦ e kf y i) x j)| ≤
      Real.sqrt (∫ x, velGradNormSq (fun i j ↦ ∇ (fun y ↦ e kf y i) x j)) *
        Real.sqrt (∫ x, velGradNormSq (fun i j ↦ ∇ (fun y ↦ galerkinField e c y i) x j)) := by
  have hu_cd := contDiff_galerkinField (fun r ↦ (he_prop r).1) c
  have hu_cs := hasCompactSupport_galerkinField (fun r ↦ (he_prop r).2.1) c
  have hpair_int : Integrable (fun x ↦
      velGradPairing (fun i j ↦ ∇ (fun y ↦ galerkinField e c y i) x j)
        (fun i j ↦ ∇ (fun y ↦ e kf y i) x j)) volume :=
    integrable_of_continuous_hasCompactSupport
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (contDiff_grad_coord hu_cd i j).continuous.mul
          (contDiff_grad_coord (he_prop kf).1 i j).continuous)
      (hasCompactSupport_fun_sum fun i _ ↦ hasCompactSupport_fun_sum fun j _ ↦
        (hasCompactSupport_grad_coord (he_prop kf).2.1 i j).mul_left)
  have hdu_int : Integrable (fun x ↦
      velGradNormSq (fun i j ↦ ∇ (fun y ↦ galerkinField e c y i) x j)) volume :=
    integrable_of_continuous_hasCompactSupport
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (contDiff_grad_coord hu_cd i j).continuous.pow 2)
      (hasCompactSupport_fun_sum fun i _ ↦ hasCompactSupport_fun_sum fun j _ ↦
        hasCompactSupport_pow_two (hasCompactSupport_grad_coord hu_cs i j))
  have hdk_int : Integrable (fun x ↦
      velGradNormSq (fun i j ↦ ∇ (fun y ↦ e kf y i) x j)) volume :=
    integrable_of_continuous_hasCompactSupport
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (contDiff_grad_coord (he_prop kf).1 i j).continuous.pow 2)
      (hasCompactSupport_fun_sum fun i _ ↦ hasCompactSupport_fun_sum fun j _ ↦
        hasCompactSupport_pow_two (hasCompactSupport_grad_coord (he_prop kf).2.1 i j))
  have hcs := abs_integral_le_sqrt_mul_sqrt hpair_int hdu_int hdk_int
    (fun _ ↦ velGradNormSq_nonneg _) (fun _ ↦ velGradNormSq_nonneg _)
    (fun x ↦ abs_velGradPairing_le_sqrt _ _)
  rwa [mul_comm] at hcs

private lemma abs_galerkin_conv_le {Mk : ℝ} (hMk0 : 0 ≤ Mk)
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (he_orth : ∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0)
    (c : EuclideanSpace ℝ (Fin m)) (kf : Fin m)
    (hMk : ∀ x i j, |∇ (fun y ↦ e kf y i) x j| ≤ Mk) :
    |∫ x, convPairing (galerkinField e c x) (fun i j ↦ ∇ (fun y ↦ e kf y i) x j)| ≤
      3 * Mk * ‖c‖ ^ 2 := by
  have hu_cd := contDiff_galerkinField (fun r ↦ (he_prop r).1) c
  have hu_cs := hasCompactSupport_galerkinField (fun r ↦ (he_prop r).2.1) c
  have hconv_int : Integrable (fun x ↦
      convPairing (galerkinField e c x) (fun i j ↦ ∇ (fun y ↦ e kf y i) x j)) volume :=
    integrable_of_continuous_hasCompactSupport
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp hu_cd.continuous).mul
          ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp hu_cd.continuous)).mul
            (contDiff_grad_coord (he_prop kf).1 i j).continuous)
      (hasCompactSupport_fun_sum fun i _ ↦ hasCompactSupport_fun_sum fun j _ ↦
        (hasCompactSupport_grad_coord (he_prop kf).2.1 i j).mul_left)
  have hnorm_int : Integrable (fun x ↦ ‖galerkinField e c x‖ ^ 2) volume :=
    integrable_of_continuous_hasCompactSupport
      (hu_cd.continuous.norm.pow 2) (hasCompactSupport_pow_two hu_cs.norm)
  calc |∫ x, convPairing (galerkinField e c x) (fun i j ↦ ∇ (fun y ↦ e kf y i) x j)|
      ≤ ∫ x, |convPairing (galerkinField e c x) (fun i j ↦ ∇ (fun y ↦ e kf y i) x j)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, 3 * Mk * ‖galerkinField e c x‖ ^ 2 :=
        integral_mono hconv_int.norm (hnorm_int.const_mul _) fun x ↦
          abs_convPairing_le hMk0 (hMk x)
    _ = 3 * Mk * ‖c‖ ^ 2 := by
        rw [integral_const_mul, integral_norm_sq_galerkinField he_prop he_orth]

/-- Uniform modewise equicontinuity increment bound at fixed level `m` and mode `kf : Fin m`. -/
private lemma galerkin_mode_increment_le {T E₀ Mk : ℝ} (hT : 0 < T) (hMk0 : 0 ≤ Mk)
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (he_orth : ∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0)
    {cm : ℝ → EuclideanSpace ℝ (Fin m)} (hcm_cont : Continuous cm)
    (hcm_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt cm (galerkinRHS e (cm t)) t)
    (hcm_le : ∀ t : ℝ, 0 ≤ t → ‖cm t‖ ^ 2 ≤ E₀)
    (hcm_energy : ‖cm T‖ ^ 2 + 2 * ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
      velGradNormSq (spatialVelGrad (fun w ↦ galerkinField e (cm w.2) w.1) z) = ‖cm 0‖ ^ 2)
    (kf : Fin m) (hMk : ∀ x i j, |∇ (fun y ↦ e kf y i) x j| ≤ Mk)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a ≤ b) :
    let Dk : ℝ := Real.sqrt (∫ x, velGradNormSq (fun i j ↦ ∇ (fun y ↦ e kf y i) x j))
    |cm b kf - cm a kf| ≤
      Dk * Real.sqrt (E₀ / 2) * Real.sqrt (b - a) + 3 * Mk * E₀ * (b - a) := by
  intro Dk
  have hDk : 0 ≤ Dk := Real.sqrt_nonneg _
  let hproj_clm : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := proj kf
  have hcd : ∀ τ ∈ Set.uIcc a b,
      HasDerivAt (fun r ↦ cm r kf) (galerkinRHS e (cm τ) kf) τ := fun τ hτ ↦ by
    rw [Set.uIcc_of_le hab] at hτ
    exact hproj_clm.hasFDerivAt.comp_hasDerivAt τ (hcm_deriv τ (ha.1.trans hτ.1))
  have hF_cont : Continuous (fun τ ↦ galerkinRHS e (cm τ) kf) :=
    hproj_clm.continuous.comp ((contDiff_galerkinRHS e m).continuous.comp hcm_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcd (hF_cont.intervalIntegrable a b)
  rw [← hftc]
  let visc : ℝ → ℝ := fun τ ↦
    ∫ x, velGradPairing (fun i j ↦ ∇ (fun y ↦ galerkinField e (cm τ) y i) x j)
      (fun i j ↦ ∇ (fun y ↦ e kf y i) x j)
  let conv : ℝ → ℝ := fun τ ↦
    ∫ x, convPairing (galerkinField e (cm τ) x) (fun i j ↦ ∇ (fun y ↦ e kf y i) x j)
  let diss : ℝ → ℝ := fun τ ↦
    ∫ x, velGradNormSq (fun i j ↦ ∇ (fun y ↦ galerkinField e (cm τ) y i) x j)
  have hF_split : ∀ τ, galerkinRHS e (cm τ) kf = -visc τ + conv τ := fun τ ↦
    galerkinRHS_apply_eq_integrals he_prop (cm τ) kf
  have hvisc_cont : Continuous visc := by
    have heq : visc = fun τ ↦ ∑ j : Fin m, galerkinStiff e kf j * cm τ j :=
      funext fun τ ↦ integral_velGradPairing_galerkinField he_prop (cm τ) kf
    rw [heq]
    exact continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.comp hcm_cont)
  have hconv_cont : Continuous conv := by
    have heq : conv = fun τ ↦ galerkinRHS e (cm τ) kf + visc τ := funext fun τ ↦ by
      linarith [hF_split τ]
    rw [heq]
    exact hF_cont.add hvisc_cont
  have hdiss_cont : Continuous diss := by
    have heq : diss = fun τ ↦ -⟪galerkinRHS e (cm τ), cm τ⟫ := funext fun τ ↦ by
      rw [inner_galerkinRHS_self he_prop (cm τ), neg_neg]
    rw [heq]
    exact (((contDiff_galerkinRHS e m).continuous.comp hcm_cont).inner hcm_cont).neg
  have hvisc_pt : ∀ τ, |visc τ| ≤ Dk * Real.sqrt (diss τ) :=
    fun τ ↦ abs_galerkin_visc_le he_prop (cm τ) kf
  have hconv_pt : ∀ τ, 0 ≤ τ → |conv τ| ≤ 3 * Mk * E₀ := fun τ hτ ↦
    (abs_galerkin_conv_le hMk0 he_prop he_orth (cm τ) kf hMk).trans
      (mul_le_mul_of_nonneg_left (hcm_le τ hτ) (by positivity))
  have hdiss_int_le : ∫ τ in a..b, diss τ ≤ E₀ / 2 := by
    have hdiss_nonneg : ∀ τ, 0 ≤ diss τ := fun τ ↦ integral_nonneg fun _ ↦ velGradNormSq_nonneg _
    have h1 : ∫ τ in a..b, diss τ ≤ ∫ τ in (0 : ℝ)..T, diss τ := by
      have h_ab : ∫ τ in (0 : ℝ)..T, diss τ =
          (∫ τ in (0 : ℝ)..a, diss τ) + (∫ τ in a..b, diss τ) + (∫ τ in b..T, diss τ) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hdiss_cont.intervalIntegrable 0 a) (hdiss_cont.intervalIntegrable a b),
          intervalIntegral.integral_add_adjacent_intervals
          (hdiss_cont.intervalIntegrable 0 b) (hdiss_cont.intervalIntegrable b T)]
      have h0a : 0 ≤ ∫ τ in (0 : ℝ)..a, diss τ :=
        intervalIntegral.integral_nonneg ha.1 fun τ _ ↦ hdiss_nonneg τ
      have hbT : 0 ≤ ∫ τ in b..T, diss τ :=
        intervalIntegral.integral_nonneg hb.2 fun τ _ ↦ hdiss_nonneg τ
      linarith
    have hprod := setIntegral_univ_prod_Ioo_eq hT.le
      (integrableOn_velGradNormSq_galerkinField he_prop hcm_cont T)
    have hsame : ∫ s in (0 : ℝ)..T, ∫ x,
        velGradNormSq (spatialVelGrad (fun w ↦ galerkinField e (cm w.2) w.1) (x, s)) =
        ∫ τ in (0 : ℝ)..T, diss τ := rfl
    have h0le : ‖cm 0‖ ^ 2 ≤ E₀ := hcm_le 0 le_rfl
    have hTnn : 0 ≤ ‖cm T‖ ^ 2 := sq_nonneg _
    have h2 : ∫ τ in (0 : ℝ)..T, diss τ ≤ E₀ / 2 := by
      rw [hprod, hsame] at hcm_energy
      linarith
    exact h1.trans h2
  have hvisc_int : |∫ τ in a..b, visc τ| ≤ Dk * Real.sqrt (E₀ / 2) * Real.sqrt (b - a) := by
    rw [intervalIntegral.integral_of_le hab]
    have hcs := abs_integral_le_sqrt_mul_sqrt (μ := volume.restrict (Set.Ioc a b))
      (h := visc) (f := fun _ ↦ Dk ^ 2) (g := diss)
      (hvisc_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hdiss_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (fun _ ↦ sq_nonneg _)
      (fun _ ↦ integral_nonneg fun _ ↦ velGradNormSq_nonneg _)
      (fun τ ↦ by rw [Real.sqrt_sq hDk]; exact hvisc_pt τ)
    have hf_val : ∫ _ in Set.Ioc a b, Dk ^ 2 = Dk ^ 2 * (b - a) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]
    have hg_val : ∫ τ in Set.Ioc a b, diss τ = ∫ τ in a..b, diss τ :=
      (intervalIntegral.integral_of_le hab).symm
    rw [hf_val, hg_val, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hDk] at hcs
    calc |∫ τ in Set.Ioc a b, visc τ|
        ≤ Dk * Real.sqrt (b - a) * Real.sqrt (∫ τ in a..b, diss τ) := hcs
      _ ≤ Dk * Real.sqrt (b - a) * Real.sqrt (E₀ / 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiss_int_le) (by positivity)
      _ = Dk * Real.sqrt (E₀ / 2) * Real.sqrt (b - a) := by ring
  have hconv_int : |∫ τ in a..b, conv τ| ≤ 3 * Mk * E₀ * (b - a) := by
    rw [intervalIntegral.integral_of_le hab]
    calc |∫ τ in Set.Ioc a b, conv τ|
        ≤ ∫ τ in Set.Ioc a b, |conv τ| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Set.Ioc a b, (3 * Mk * E₀) := by
          refine setIntegral_mono_on
            (hconv_cont.abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun τ hτ ↦ ?_
          exact hconv_pt τ (ha.1.trans hτ.1.le)
      _ = 3 * Mk * E₀ * (b - a) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]
  have hsplit_int : ∫ τ in a..b, galerkinRHS e (cm τ) kf =
      -(∫ τ in a..b, visc τ) + ∫ τ in a..b, conv τ := by
    simp_rw [hF_split]
    have hneg : IntervalIntegrable (fun τ ↦ -visc τ) volume a b :=
      hvisc_cont.neg.intervalIntegrable a b
    rw [intervalIntegral.integral_add hneg (hconv_cont.intervalIntegrable a b),
      intervalIntegral.integral_neg]
  rw [hsplit_int]
  calc |-(∫ τ in a..b, visc τ) + ∫ τ in a..b, conv τ|
      ≤ |∫ τ in a..b, visc τ| + |∫ τ in a..b, conv τ| := by
        simpa [abs_neg] using abs_add_le (-(∫ τ in a..b, visc τ)) (∫ τ in a..b, conv τ)
    _ ≤ Dk * Real.sqrt (E₀ / 2) * Real.sqrt (b - a) + 3 * Mk * E₀ * (b - a) :=
        add_le_add hvisc_int hconv_int

end FixedLevel

/-! ### Packaged Galerkin family with energy identity, weak equation, and equicontinuity -/

/-- Existence of the full sequence of Galerkin coefficient trajectories $c_{m,k}(t)$ for the
3D incompressible Navier–Stokes equations on $[0, T]$, satisfying:
1. truncation $c_{m,k}(t) = 0$ for $k \ge m$,
2. time continuity of every mode $t \mapsto c_{m,k}(t)$,
3. exact initial projection $c_{m,k}(0) = \int \langle u_0, e_k \rangle$ for $k < m$,
4. exact $L^2$ spatial norm identity and uniform energy bound $\sum_{k<m} c_{m,k}(t)^2 \le
   \|u_0\|_{L^2}^2$,
5. exact Galerkin energy identity on $[0, t]$ for every $t \in [0, T]$,
6. exact spatial gradient formula,
7. exact Galerkin weak momentum identity for every mode $k < m$ and every scalar temporal test
   function $\eta \in C_c^\infty((0, T))$,
8. modewise uniform $1/2$-Hölder / Lipschitz time equicontinuity on $[0, T]$ independent of $m$. -/
theorem exists_galerkin_solutions {T : ℝ} (hT : 0 < T) {u₀ : Vec3 → Vec3}
    (hu₀_lp : MemLp u₀ 2 volume) {e : ℕ → Vec3 → Vec3}
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0)
    (he_orth : ∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0) :
    ∃ c : ℕ → ℕ → ℝ → ℝ,
      let u : ℕ → Spacetime3 → Vec3 := fun m z ↦ ∑ k ∈ Finset.range m, c m k z.2 • e k z.1
      (∀ m k t, m ≤ k → c m k t = 0) ∧
      (∀ m k, Continuous (c m k)) ∧
      (∀ m k, k < m → c m k 0 = ∫ x, ⟪u₀ x, e k x⟫) ∧
      (∀ m t, ∑ k ∈ Finset.range m, c m k t ^ 2 = ∫ x, ‖u m (x, t)‖ ^ 2) ∧
      (∀ m t, 0 ≤ t → ∑ k ∈ Finset.range m, c m k t ^ 2 ≤ ∫ x, ‖u₀ x‖ ^ 2) ∧
      (∀ m, ∀ t ∈ Set.Icc 0 T,
        (∑ k ∈ Finset.range m, c m k t ^ 2) +
          2 * ∫ z in Set.univ ×ˢ Set.Ioo 0 t, velGradNormSq (spatialVelGrad (u m) z) =
        ∑ k ∈ Finset.range m, c m k 0 ^ 2) ∧
      (∀ m z i j, spatialVelGrad (u m) z i j =
        ∑ k ∈ Finset.range m, c m k z.2 * ∇ (fun y ↦ e k y i) z.1 j) ∧
      (∀ m k, k < m → ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Set.Ioo 0 T →
        ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
          (-⟪u m z, deriv η z.2 • e k z.1⟫ +
            velGradPairing (spatialVelGrad (u m) z)
              (fun i j ↦ η z.2 * ∇ (fun y ↦ e k y i) z.1 j) -
            convPairing (u m z) (fun i j ↦ η z.2 * ∇ (fun y ↦ e k y i) z.1 j)) = 0) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        |c m k t - c m k s| ≤ C * (Real.sqrt |t - s| + |t - s|)) := by
  choose cm hcm_cont hcm0 hcm_deriv hcm_le hcm_energy using
    fun m : ℕ ↦ exists_galerkin_level_solution (T := T) (e := e) hu₀_lp he_prop he_orth m
  let c : ℕ → ℕ → ℝ → ℝ := fun m k t ↦ if hk : k < m then cm m t ⟨k, hk⟩ else 0
  have hu_eq : ∀ m, (fun z : Spacetime3 ↦ ∑ k ∈ Finset.range m, c m k z.2 • e k z.1) =
      fun z ↦ galerkinField e (cm m z.2) z.1 := by
    intro m; funext z
    dsimp only [galerkinField]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ c m k z.2 • e k z.1) m]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [c, j.isLt]
  have hsum_sq : ∀ m t, ∑ k ∈ Finset.range m, c m k t ^ 2 = ‖cm m t‖ ^ 2 := by
    intro m t
    rw [PiLp.norm_sq_eq_of_L2, ← Fin.sum_univ_eq_sum_range (fun k ↦ c m k t ^ 2) m]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [c, j.isLt]
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m k t hmk
    simp [c, not_lt.mpr hmk]
  · intro m k
    by_cases hk : k < m
    · have heq : c m k = fun t ↦ cm m t ⟨k, hk⟩ := by ext t; simp [c, hk]
      rw [heq]
      exact (proj ⟨k, hk⟩ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.comp (hcm_cont m)
    · have heq : c m k = fun _ ↦ 0 := by ext t; simp [c, hk]
      rw [heq]
      exact continuous_const
  · intro m k hk
    simp [c, hk, hcm0 m ⟨k, hk⟩]
  · intro m t
    rw [hsum_sq m t, ← integral_norm_sq_galerkinField he_prop he_orth (cm m t)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hpt := congrFun (hu_eq m) (x, t)
    dsimp only at hpt ⊢
    rw [hpt]
  · intro m t ht
    rw [hsum_sq m t]
    exact hcm_le m t ht
  · intro m t ht
    rw [hsum_sq m t, hsum_sq m 0]
    dsimp only
    rw [hu_eq m]
    exact hcm_energy m t ht
  · intro m z i j
    dsimp only
    rw [hu_eq m, spatialVelGrad_apply]
    dsimp only
    rw [gradient_galerkinField (fun r ↦ (he_prop r).1)]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ c m k z.2 * ∇ (fun y ↦ e k y i) z.1 j) m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [c, k.isLt]
  · intro m k hk η hη_cd _ hη_sub
    have hpt : ∀ z : Spacetime3,
        ∑ r ∈ Finset.range m, c m r z.2 • e r z.1 = galerkinField e (cm m z.2) z.1 :=
      fun z ↦ congrFun (hu_eq m) z
    dsimp only
    rw [hu_eq m]
    simp_rw [hpt]
    exact galerkin_weak_momentum hT he_prop he_orth (hcm_cont m) (hcm_deriv m) ⟨k, hk⟩ hη_cd hη_sub
  · intro k
    let E₀ : ℝ := ∫ x, ‖u₀ x‖ ^ 2
    have hE₀ : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
    let Dk : ℝ := Real.sqrt (∫ x, velGradNormSq (fun a b ↦ ∇ (fun y ↦ e k y a) x b))
    have hgrad_ek_bdd : ∀ a b : Fin 3, ∃ M : ℝ, ∀ x, |∇ (fun y ↦ e k y a) x b| ≤ M := fun a b ↦ by
      obtain ⟨M, hM⟩ :=
        (hasCompactSupport_grad_coord (he_prop k).2.1 a b).exists_bound_of_continuous
          (contDiff_grad_coord (he_prop k).1 a b).continuous
      exact ⟨M, fun x ↦ by simpa [Real.norm_eq_abs] using hM x⟩
    choose Mab hMab using hgrad_ek_bdd
    let Mk : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty
      fun p : Fin 3 × Fin 3 ↦ Mab p.1 p.2)
    have hMk0 : 0 ≤ Mk := le_max_left _ _
    have hMk : ∀ x a b, |∇ (fun y ↦ e k y a) x b| ≤ Mk := fun x a b ↦
      (hMab a b x).trans ((Finset.le_sup' (fun p : Fin 3 × Fin 3 ↦ Mab p.1 p.2)
        (Finset.mem_univ (a, b))).trans (le_max_right _ _))
    let C : ℝ := max (Dk * Real.sqrt (E₀ / 2)) (3 * Mk * E₀)
    have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
    refine ⟨C, hC0, fun m s hs t ht ↦ ?_⟩
    by_cases hk : k < m
    swap
    · simp only [c, hk, ↓reduceDIte, sub_self, abs_zero]; positivity
    have hord : ∀ a b : ℝ, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b →
        |c m k b - c m k a| ≤ C * (Real.sqrt (b - a) + (b - a)) := fun a b ha hb hab ↦ by
      have hcm_eq : ∀ τ, c m k τ = cm m τ ⟨k, hk⟩ := fun τ ↦ by simp [c, hk]
      rw [hcm_eq b, hcm_eq a]
      have hinc := galerkin_mode_increment_le hT hMk0 he_prop he_orth (hcm_cont m) (hcm_deriv m)
        (hcm_le m) (hcm_energy m T ⟨hT.le, le_rfl⟩) ⟨k, hk⟩ hMk ha hb hab
      calc |cm m b ⟨k, hk⟩ - cm m a ⟨k, hk⟩|
          ≤ Dk * Real.sqrt (E₀ / 2) * Real.sqrt (b - a) + 3 * Mk * E₀ * (b - a) := hinc
        _ ≤ C * Real.sqrt (b - a) + C * (b - a) :=
            add_le_add
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hab))
        _ = C * (Real.sqrt (b - a) + (b - a)) := by ring
    rcases le_total s t with hst | hts
    · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hord s t hs ht hst
    · rw [abs_sub_comm (c m k t), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hord t s ht hs hts

end IncompressibleNavierStokes

end
