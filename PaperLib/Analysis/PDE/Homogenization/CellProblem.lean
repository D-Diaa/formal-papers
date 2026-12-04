module

public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Periodic Elliptic Homogenization: Potential-Gradient Closure, Fluxes, and Corrector Space

Develops the periodic potential-gradient closure and Lax–Milgram cell problem for divergence-form
periodic elliptic homogenization on $Q = [0, 1]^d \subset \mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`):

1. **Smooth and $H^1_{\mathrm{loc}}$ $\mathbb{Z}^d$-periodic gradients**:
   the $L^2(Q; \mathbb{R}^d)$ subspace `smoothPeriodicGradRange d` of smooth $\mathbb{Z}^d$-periodic
   gradients, its norm closure `periodicGradSubmodule d`, and its exact characterization via weak
   gradients of $\mathbb{Z}^d$-periodic locally $H^1$ potentials (`IsPeriodicH1`).
2. **Coercive periodic weights, Lax–Milgram cell corrector, and divergence-free periodic flux**:
   `IsCoercivePeriodicWeight`, the continuous linear corrector-gradient operator
   `cellCorrectorGradCLM w` / `cellCorrectorGrad w ξ` solving the Euler–Lagrange orthogonality
   identity on `periodicGradSubmodule d`, and the $\mathbb{Z}^d$-periodic flux `cellFlux w ξ`
   with distributional divergence zero on $\mathbb{R}^d$.

## Main declarations

- `PaperLib.PeriodicHomogenization.isZPeriodic_gradient`,
  `PaperLib.PeriodicHomogenization.memLp_gradient_unitCube`,
  `PaperLib.PeriodicHomogenization.integral_unitCube_gradient_eq_zero`,
  `PaperLib.PeriodicHomogenization.gradient_periodize`.
- `PaperLib.PeriodicHomogenization.smoothPeriodicGradRange`,
  `PaperLib.PeriodicHomogenization.periodicGradSubmodule`,
  `PaperLib.PeriodicHomogenization.integral_unitCube_eq_zero_of_mem_periodicGradSubmodule`.
- `PaperLib.PeriodicHomogenization.IsPeriodicH1`,
  `PaperLib.PeriodicHomogenization.isPeriodicH1_of_contDiff`,
  `PaperLib.PeriodicHomogenization.IsPeriodicH1.toLp_mem_periodicGradSubmodule`,
  `PaperLib.PeriodicHomogenization.exists_isPeriodicH1_of_mem_periodicGradSubmodule`,
  `PaperLib.PeriodicHomogenization.mem_periodicGradSubmodule_iff_exists_isPeriodicH1`.
- `PaperLib.PeriodicHomogenization.IsCoercivePeriodicWeight`,
  `PaperLib.PeriodicHomogenization.IsCoercivePeriodicWeight.of_continuous`,
  `PaperLib.PeriodicHomogenization.isCoercivePeriodicWeight_const`,
  `PaperLib.PeriodicHomogenization.cellCorrectorGradCLM`,
  `PaperLib.PeriodicHomogenization.cellCorrectorGrad`,
  `PaperLib.PeriodicHomogenization.integral_unitCube_cellCorrectorGrad_orthog`,
  `PaperLib.PeriodicHomogenization.norm_cellCorrectorGrad_le`,
  `PaperLib.PeriodicHomogenization.eq_cellCorrectorGrad_of_orthog`.
- `PaperLib.PeriodicHomogenization.cellFlux`,
  `PaperLib.PeriodicHomogenization.cellFlux_eq_sub_zLatticeVec_floor`,
  `PaperLib.PeriodicHomogenization.isZPeriodic_cellFlux`,
  `PaperLib.PeriodicHomogenization.cellFlux_ae_eq_unitCube`,
  `PaperLib.PeriodicHomogenization.memLp_cellFlux_unitCube`,
  `PaperLib.PeriodicHomogenization.integral_cellFlux_inner_gradient_eq_zero`.

## References

- A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic Structures*,
  American Mathematical Society, Providence, RI, 2011, `doi:10.1090/chel/374`.
- D. Cioranescu and P. Donato, *An Introduction to Homogenization*, Oxford University Press,
  1999, `doi:10.1093/oso/9780198565543.001.0001`.
- V. V. Jikov, S. M. Kozlov, and O. A. Oleinik, *Homogenization of Differential Operators and
  Integral Functionals*, Springer, 1994, `doi:10.1007/978-3-642-84659-5`.
- G. Nguetseng, *A General Convergence Result for a Functional Related to the Theory of
  Homogenization*, SIAM J. Math. Anal. **20** (1989), no. 3, 608–623,
  `doi:10.1137/0520043`.
- G. Allaire, *Homogenization and Two-Scale Convergence*, SIAM J. Math. Anal. **23** (1992),
  no. 6, 1482–1518, `doi:10.1137/0523084`.
-/

public section

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

namespace PaperLib.PeriodicHomogenization

/-! ### 1. Smooth & Sobolev $\mathbb{Z}^d$-Periodic Gradients -/

section PeriodicGradients
variable {d : ℕ}

private lemma openUnitCube_ae_eq_unitCube (d : ℕ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} =ᵐ[volume] unitCubeIcc d := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}
  have hsub : U ⊆ unitCubeIcc d := fun _ hx ↦
    mem_unitCubeIcc_iff.mpr fun i ↦ Ioo_subset_Icc_self (hx i)
  have hmU : MeasurableSet U := by
    have hpre : U = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) := by
      ext x; simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
    rw [hpre]; exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage
      (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
  have hvolU : volume U = 1 := by
    have hpre : U = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) := by
      ext x; simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
    rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]; simp
  rw [ae_eq_set]
  refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, ?_⟩
  rw [measure_sdiff hsub hmU.nullMeasurableSet (by rw [hvolU]; exact ENNReal.one_ne_top),
    volume_unitCubeIcc, hvolU, tsub_self]

private lemma memLp_unitCube_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (unitCubeIcc d)) := by
  obtain ⟨C, hC⟩ := (isCompact_unitCubeIcc d).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem (measurableSet_unitCubeIcc d) hC)

private lemma integral_norm_sq_eq_lp_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : Lp E 2 (volume.restrict (unitCubeIcc d))) :
    ∫ y in unitCubeIcc d, ‖f y‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← @real_inner_self_eq_norm_sq _ _ _ f, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ (real_inner_self_eq_norm_sq (f y)).symm)

private lemma integrable_unitCube_norm_mul {E : Type*} [NormedAddCommGroup E]
    (f g : Lp E 2 (volume.restrict (unitCubeIcc d))) :
    Integrable (fun y ↦ ‖f y‖ * ‖g y‖) (volume.restrict (unitCubeIcc d)) := by
  refine (L2.integrable_inner ((Lp.memLp f).norm.toLp (fun y ↦ ‖f y‖))
    ((Lp.memLp g).norm.toLp (fun y ↦ ‖g y‖))).congr ?_
  filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with y hyf hyg
  change ⟪((Lp.memLp f).norm.toLp _) y, ((Lp.memLp g).norm.toLp _) y⟫_ℝ = ‖f y‖ * ‖g y‖
  rw [hyf, hyg, real_inner_eq_re_inner, RCLike.re_to_real, mul_comm]; rfl

private lemma integral_unitCube_norm_mul_le {E : Type*} [NormedAddCommGroup E]
    (f g : Lp E 2 (volume.restrict (unitCubeIcc d))) :
    ∫ y in unitCubeIcc d, ‖f y‖ * ‖g y‖ ≤ ‖f‖ * ‖g‖ := by
  let fn : Lp ℝ 2 (volume.restrict (unitCubeIcc d)) := (Lp.memLp f).norm.toLp (fun y ↦ ‖f y‖)
  let gn : Lp ℝ 2 (volume.restrict (unitCubeIcc d)) := (Lp.memLp g).norm.toLp (fun y ↦ ‖g y‖)
  have hfn : ‖fn‖ = ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable f)]
  have hgn : ‖gn‖ = ‖g‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable g)]
  have heq : ∫ y in unitCubeIcc d, ‖f y‖ * ‖g y‖ = ⟪fn, gn⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with y hyf hyg
    change ‖f y‖ * ‖g y‖ = ⟪fn y, gn y⟫_ℝ
    rw [hyf, hyg, real_inner_eq_re_inner, RCLike.re_to_real, mul_comm]; rfl
  rw [heq, ← hfn, ← hgn]; exact real_inner_le_norm fn gn

/-- Classical gradient of a $\mathbb{Z}^d$-periodic scalar function is $\mathbb{Z}^d$-periodic. -/
theorem isZPeriodic_gradient {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hper : IsZPeriodic φ) :
    IsZPeriodic (∇ φ) :=
  hper.fderiv.comp (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm

/-- For $C^1$ $\varphi$, the gradient $\nabla \varphi$ belongs to $L^2(Q; \mathbb{R}^d)$. -/
theorem memLp_gradient_unitCube {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    MemLp (∇ φ) 2 (volume.restrict (unitCubeIcc d)) :=
  memLp_unitCube_of_continuous (hφ.continuous_gradient one_ne_zero) 2

/-- Every $C^1$ $\mathbb{Z}^d$-periodic function has zero-mean gradient on $Q = [0, 1]^d$. -/
theorem integral_unitCube_gradient_eq_zero {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hper : IsZPeriodic φ) :
    ∫ y in unitCubeIcc d, ∇ φ y = 0 := by
  refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _
    ((memLp_gradient_unitCube hφ).integrable one_le_two) fun v ↦ ?_
  have hv : ∀ y, ⟪v, ∇ φ y⟫_ℝ = ∑ k : Fin d, v k * fderiv ℝ φ y (EuclideanSpace.single k 1) := by
    intro y; rw [inner_gradient_right, RCLike.conj_to_real]
    have hsum : v = ∑ k : Fin d, v k • EuclideanSpace.single k (1 : ℝ) := by
      have hr := ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' v).symm
      simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using hr
    conv_lhs => rw [hsum]; simp [map_sum, map_smul, smul_eq_mul]
  simp_rw [hv]
  rw [integral_finsetSum _ fun k _ ↦ (((hφ.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).const_mul (v k)).continuousOn.integrableOn_compact (isCompact_unitCubeIcc d)]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [integral_const_mul, integral_unitCube_fderiv_single_eq_zero hφ hper k, mul_zero]

/-- For a compactly supported $C^1$ function $\psi$, gradient commutes with
$\mathbb{Z}^d$-periodization: $\nabla(\mathrm{Per}\,\psi) = \mathrm{Per}(\nabla \psi)$. -/
theorem gradient_periodize {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) :
    ∇ (periodize ψ) = periodize (∇ ψ) := by
  ext1 y
  obtain ⟨S₁, hzero₁, hsum₁⟩ :=
    exists_finset_periodize_eq_sum hsupp (isBounded_ball (x := y) (r := 1))
  obtain ⟨S₂, hzero₂, hsum₂⟩ :=
    exists_finset_periodize_eq_sum hsupp.gradient (isBounded_ball (x := y) (r := 1))
  classical
  let S := S₁ ∪ S₂
  have hev : periodize ψ =ᶠ[𝓝 y] fun z ↦ ∑ k ∈ S, ψ (z + zLatticeVec k) := by
    filter_upwards [ball_mem_nhds y zero_lt_one] with z hz
    rw [hsum₁ z hz]
    exact Finset.sum_subset Finset.subset_union_left fun k _ hkS₁ ↦ hzero₁ z hz k hkS₁
  have hsum_g : periodize (∇ ψ) y = ∑ k ∈ S, ∇ ψ (y + zLatticeVec k) := by
    rw [hsum₂ y (mem_ball_self zero_lt_one)]
    exact Finset.sum_subset Finset.subset_union_right fun k _ hkS₂ ↦
      hzero₂ y (mem_ball_self zero_lt_one) k hkS₂
  rw [hev.gradient_eq, hsum_g, gradient]
  have hdiff : ∀ k ∈ S, DifferentiableAt ℝ (fun z ↦ ψ (z + zLatticeVec k)) y := fun k _ ↦
    (hψ.differentiable one_ne_zero (y + zLatticeVec k)).comp y
      (differentiableAt_id.add (differentiableAt_const _))
  have hfd : fderiv ℝ (fun z ↦ ∑ k ∈ S, ψ (z + zLatticeVec k)) y =
      ∑ k ∈ S, fderiv ℝ ψ (y + zLatticeVec k) := by
    rw [fderiv_fun_sum hdiff]
    exact Finset.sum_congr rfl fun k _ ↦ fderiv_comp_add_right (zLatticeVec k)
  rw [hfd, map_sum]; rfl

/-- Submodule of $L^2(Q; \mathbb{R}^d)$ of $L^2(Q)$ classes of gradients $\nabla \varphi$
of smooth $\mathbb{Z}^d$-periodic functions $\varphi \in C^\infty(\mathbb{R}^d)$. -/
@[expose] noncomputable def smoothPeriodicGradRange (d : ℕ) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))) where
  carrier := {G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)) |
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ ∧ IsZPeriodic φ ∧ G =ᵐ[volume.restrict (unitCubeIcc d)] ∇ φ}
  zero_mem' := ⟨0, contDiff_const, isZPeriodic_const 0, by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))]
      with x _; simp⟩
  add_mem' := by
    rintro G₁ G₂ ⟨φ₁, hφ₁, hp₁, hae₁⟩ ⟨φ₂, hφ₂, hp₂, hae₂⟩
    refine ⟨φ₁ + φ₂, hφ₁.add hφ₂, hp₁.add hp₂, ?_⟩
    have hgd : ∇ (φ₁ + φ₂) = ∇ φ₁ + ∇ φ₂ := by
      ext1 x; simp only [gradient, Pi.add_apply,
        fderiv_add (hφ₁.differentiable (by simp) x) (hφ₂.differentiable (by simp) x), map_add]
    filter_upwards [Lp.coeFn_add G₁ G₂, hae₁, hae₂] with x hx h₁ h₂
    rw [hx, Pi.add_apply, h₁, h₂, hgd, Pi.add_apply]
  smul_mem' := by
    rintro c G ⟨φ, hφ, hp, hae⟩
    refine ⟨c • φ, hφ.const_smul c, (isZPeriodic_const c).smul hp, ?_⟩
    have hgd : ∇ (c • φ) = c • ∇ φ := by
      ext1 x; simp only [gradient, Pi.smul_apply, fderiv_const_smul_field, map_smul]
    filter_upwards [Lp.coeFn_smul c G, hae] with x hx h₁
    rw [hx, Pi.smul_apply, h₁, hgd, Pi.smul_apply]

lemma smoothPeriodicGradRange_def (d : ℕ) :
    (smoothPeriodicGradRange d :
        Set (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)))) =
      {G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)) |
        ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ ∞ φ ∧ IsZPeriodic φ ∧ G =ᵐ[volume.restrict (unitCubeIcc d)] ∇ φ} := rfl

@[grind =]
lemma mem_smoothPeriodicGradRange_iff
    {G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))} :
    G ∈ smoothPeriodicGradRange d ↔
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ φ ∧ IsZPeriodic φ ∧ G =ᵐ[volume.restrict (unitCubeIcc d)] ∇ φ := Iff.rfl

/-- For smooth $\mathbb{Z}^d$-periodic $\varphi$, `[∇ φ]` lies in `smoothPeriodicGradRange d`. -/
theorem toLp_gradient_mem_smoothPeriodicGradRange {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hper : IsZPeriodic φ)
    (hLp : MemLp (∇ φ) 2 (volume.restrict (unitCubeIcc d))) :
    hLp.toLp (∇ φ) ∈ smoothPeriodicGradRange d := ⟨φ, hφ, hper, hLp.coeFn_toLp⟩

/-- The $\mathbb{Z}^d$-periodic potential-gradient space $G_{\mathrm{per}}(Q) \subset
L^2(Q; \mathbb{R}^d)$, defined as the $L^2(Q; \mathbb{R}^d)$-norm closure of
`smoothPeriodicGradRange d`. -/
@[expose] noncomputable def periodicGradSubmodule (d : ℕ) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))) :=
  (smoothPeriodicGradRange d).topologicalClosure

lemma periodicGradSubmodule_def (d : ℕ) :
    periodicGradSubmodule d = (smoothPeriodicGradRange d).topologicalClosure := rfl

/-- `smoothPeriodicGradRange d` is contained in `periodicGradSubmodule d`. -/
theorem le_periodicGradSubmodule (d : ℕ) :
    smoothPeriodicGradRange d ≤ periodicGradSubmodule d :=
  (smoothPeriodicGradRange d).le_topologicalClosure

/-- `periodicGradSubmodule d` is closed in $L^2(Q; \mathbb{R}^d)$. -/
theorem isClosed_periodicGradSubmodule (d : ℕ) :
    IsClosed (periodicGradSubmodule d :
      Set (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)))) :=
  (smoothPeriodicGradRange d).isClosed_topologicalClosure

/-- As a closed subspace of $L^2(Q; \mathbb{R}^d)$, `periodicGradSubmodule d` is complete. -/
instance instCompleteSpacePeriodicGradSubmodule (d : ℕ) :
    CompleteSpace (periodicGradSubmodule d) :=
  (isClosed_periodicGradSubmodule d).completeSpace_coe

/-- For smooth $\mathbb{Z}^d$-periodic $\varphi$, `[∇ φ]` lies in `periodicGradSubmodule d`. -/
theorem toLp_gradient_mem_periodicGradSubmodule {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hper : IsZPeriodic φ)
    (hLp : MemLp (∇ φ) 2 (volume.restrict (unitCubeIcc d))) :
    hLp.toLp (∇ φ) ∈ periodicGradSubmodule d :=
  le_periodicGradSubmodule d (toLp_gradient_mem_smoothPeriodicGradRange hφ hper hLp)

/-- Every vector field $H \in G_{\mathrm{per}}(Q)$ is $L^2(Q)$-orthogonal to constant vectors. -/
theorem integral_unitCube_inner_const_eq_zero_of_mem_periodicGradSubmodule
    {H : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))}
    (hH : H ∈ periodicGradSubmodule d) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ y in unitCubeIcc d, ⟪v, H y⟫_ℝ = 0 := by
  let Vc : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)) :=
    (memLp_const v).toLp (fun _ ↦ v)
  have hpair : ∀ G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)),
      ⟪Vc, G⟫_ℝ = ∫ y in unitCubeIcc d, ⟪v, G y⟫_ℝ := fun G ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ((memLp_const (p := 2) v).coeFn_toLp.mono fun y hy ↦ ?_)
    have hv' : Vc y = v := hy; change ⟪Vc y, G y⟫_ℝ = ⟪v, G y⟫_ℝ; rw [hv']
  rw [← hpair H]
  have hker : (smoothPeriodicGradRange d : Set _) ⊆ {G | ⟪Vc, G⟫_ℝ = 0} := by
    rintro G ⟨φ, hφ, hper, hae⟩
    rw [Set.mem_ofPred_eq, hpair G, integral_congr_ae (hae.mono fun y hy ↦ by rw [hy]),
      integral_inner ((memLp_gradient_unitCube (hφ.of_le (by simp))).integrable one_le_two),
      integral_unitCube_gradient_eq_zero (hφ.of_le (by simp)) hper, inner_zero_right]
  have hcl : IsClosed {G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)) |
      ⟪Vc, G⟫_ℝ = 0} := isClosed_eq ((innerSL ℝ Vc).continuous) continuous_const
  rw [periodicGradSubmodule_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hH
  exact closure_minimal hker hcl hH

/-- Every element $H \in G_{\mathrm{per}}(Q)$ has zero Bochner integral over $Q = [0, 1]^d$. -/
theorem integral_unitCube_eq_zero_of_mem_periodicGradSubmodule
    {H : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))}
    (hH : H ∈ periodicGradSubmodule d) :
    ∫ y in unitCubeIcc d, H y = 0 :=
  integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ ((Lp.memLp H).integrable one_le_two)
    (integral_unitCube_inner_const_eq_zero_of_mem_periodicGradSubmodule hH)

/-- Predicate asserting that $(\varphi, g)$ is a $\mathbb{Z}^d$-periodic locally $H^1$
potential-gradient pair on $\mathbb{R}^d$: both $\varphi$ and $g$ are $\mathbb{Z}^d$-periodic and
square-integrable on $Q = [0, 1]^d$, and $g$ is the distributional gradient of $\varphi$ on
$\mathbb{R}^d$. -/
def IsPeriodicH1 (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsZPeriodic φ ∧ IsZPeriodic g ∧
    MemLp φ 2 (volume.restrict (unitCubeIcc d)) ∧
    MemLp g 2 (volume.restrict (unitCubeIcc d)) ∧
    ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ v : EuclideanSpace ℝ (Fin d),
        ∫ x, φ x * ⟪v, ∇ ψ x⟫_ℝ = - ∫ x, ψ x * ⟪v, g x⟫_ℝ

lemma isPeriodicH1_def (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsPeriodicH1 φ g ↔
      IsZPeriodic φ ∧ IsZPeriodic g ∧
        MemLp φ 2 (volume.restrict (unitCubeIcc d)) ∧
        MemLp g 2 (volume.restrict (unitCubeIcc d)) ∧
        ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ∀ v : EuclideanSpace ℝ (Fin d),
            ∫ x, φ x * ⟪v, ∇ ψ x⟫_ℝ = - ∫ x, ψ x * ⟪v, g x⟫_ℝ := Iff.rfl

@[grind =]
lemma isPeriodicH1_iff (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsPeriodicH1 φ g ↔
      IsZPeriodic φ ∧ IsZPeriodic g ∧
        MemLp φ 2 (volume.restrict (unitCubeIcc d)) ∧
        MemLp g 2 (volume.restrict (unitCubeIcc d)) ∧
        ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ∀ v : EuclideanSpace ℝ (Fin d),
            ∫ x, φ x * ⟪v, ∇ ψ x⟫_ℝ = - ∫ x, ψ x * ⟪v, g x⟫_ℝ := Iff.rfl

/-- Equivalence of `IsPeriodicH1` with the vector-valued Bochner distributional gradient
identity $\int_{\mathbb{R}^d} \varphi(x)\,\nabla \psi(x)\,\mathrm{d}x =
-\int_{\mathbb{R}^d} \psi(x)\,g(x)\,\mathrm{d}x$. -/
theorem isPeriodicH1_iff_bochner (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsPeriodicH1 φ g ↔
      IsZPeriodic φ ∧ IsZPeriodic g ∧
        MemLp φ 2 (volume.restrict (unitCubeIcc d)) ∧
        MemLp g 2 (volume.restrict (unitCubeIcc d)) ∧
        ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ∫ x, φ x • ∇ ψ x = - ∫ x, ψ x • g x := by
  refine and_congr_right fun hφ_per ↦ and_congr_right fun hg_per ↦
    and_congr_right fun hφ_Lp ↦ and_congr_right fun hg_Lp ↦ ?_
  have hint_lhs : ∀ {ψ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x ↦ φ x • ∇ ψ x) volume := fun {ψ} hψ hsupp ↦ by
    have hloc := hφ_per.locallyIntegrable_of_integrableOn_unitCube (hφ_Lp.integrable one_le_two)
    have hcont := (hψ.of_le (by simp)).continuous_gradient one_ne_zero
    obtain ⟨C, hC⟩ := hsupp.gradient.exists_bound_of_continuous hcont
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) fun x hx ↦ by
      by_contra hnot; exact hx (by simp [gradient_of_notMem_tsupport hnot])).mp ?_
    exact Integrable.mono' ((hloc.integrableOn_isCompact hsupp.isCompact).norm.const_mul C)
      ((hloc.integrableOn_isCompact hsupp.isCompact).aestronglyMeasurable.smul
        hcont.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hint_rhs : ∀ {ψ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x ↦ ψ x • g x) volume := fun {ψ} hψ hsupp ↦ by
    have hloc := hg_per.locallyIntegrable_of_integrableOn_unitCube (hg_Lp.integrable one_le_two)
    obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hψ.continuous
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) fun x hx ↦ by
      by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp ?_
    exact Integrable.mono' ((hloc.integrableOn_isCompact hsupp.isCompact).norm.const_mul C)
      (hψ.continuous.aestronglyMeasurable.smul
        (hloc.integrableOn_isCompact hsupp.isCompact).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  constructor
  · intro h ψ hψ hsupp
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [← integral_inner (hint_lhs hψ hsupp), inner_neg_right, ← integral_inner (hint_rhs hψ hsupp)]
    simpa only [inner_smul_right] using h ψ hψ hsupp v
  · intro h ψ hψ hsupp v
    have hv := congrArg (fun u ↦ ⟪v, u⟫_ℝ) (h ψ hψ hsupp)
    rw [← integral_inner (hint_lhs hψ hsupp), inner_neg_right,
      ← integral_inner (hint_rhs hψ hsupp)] at hv
    simpa only [inner_smul_right] using hv

/-- Every smooth $\mathbb{Z}^d$-periodic function $\varphi \in C^\infty(\mathbb{R}^d)$ satisfies
`IsPeriodicH1 φ (∇ φ)`. -/
theorem isPeriodicH1_of_contDiff {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hper : IsZPeriodic φ) :
    IsPeriodicH1 φ (∇ φ) := by
  refine ⟨hper, isZPeriodic_gradient hper, memLp_unitCube_of_continuous hφ.continuous 2,
    memLp_gradient_unitCube (hφ.of_le (by simp)), fun ψ hψ hsupp v ↦ ?_⟩
  have hweak := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
    (Ω := (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    (hφ.of_le (by simp)).contDiffOn
  let ψT : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    ⟨ψ, hψ, hsupp, subset_univ _⟩
  have hid := (hweak.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul ψT
  have hlhs : ∀ x, lineDeriv ℝ (ψT : EuclideanSpace ℝ (Fin d) → ℝ) x v • φ x =
      φ x * ⟪v, ∇ ψ x⟫_ℝ := fun x ↦ by
    change lineDeriv ℝ ψ x v * φ x = φ x * ⟪v, ∇ ψ x⟫_ℝ
    rw [(hψ.differentiable (by simp) x).lineDeriv_eq_fderiv, inner_gradient_right,
      RCLike.conj_to_real, mul_comm]
  have hrhs : ∀ x, (ψT : EuclideanSpace ℝ (Fin d) → ℝ) x • innerSL ℝ (∇ φ x) v =
      ψ x * ⟪v, ∇ φ x⟫_ℝ := fun x ↦ by
    change ψ x * ⟪∇ φ x, v⟫_ℝ = ψ x * ⟪v, ∇ φ x⟫_ℝ; rw [real_inner_comm]
  simpa only [hlhs, hrhs] using hid

private lemma hasWeakFDerivOn_of_isPeriodicH1 {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsPeriodicH1 φ g) :
    HasWeakFDerivOn volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) φ
      (fun x ↦ innerSL ℝ (g x)) := by
  obtain ⟨hφ_per, hg_per, hφ_Lp, hg_Lp, hweak⟩ := h
  have hφ_loc : LocallyIntegrable φ volume :=
    hφ_per.locallyIntegrable_of_integrableOn_unitCube (hφ_Lp.integrable one_le_two)
  have hg_loc : LocallyIntegrable g volume :=
    hg_per.locallyIntegrable_of_integrableOn_unitCube (hg_Lp.integrable one_le_two)
  rw [hasWeakFDerivOn_iff]; intro v
  have hgv_loc : LocallyIntegrable (fun x ↦ innerSL ℝ (g x) v) volume :=
    locallyIntegrableOn_univ.mp (((innerSL ℝ v).locallyIntegrableOn_comp
      (hg_loc.locallyIntegrableOn univ)).congr (ae_of_all _ fun x ↦ by
        exact (real_inner_comm v (g x)).symm))
  refine (hasWeakLineDerivOn_iff (locallyIntegrableOn_univ.mpr hφ_loc)
    (locallyIntegrableOn_univ.mpr hgv_loc)).mpr fun ψ hψ hsupp _ ↦ ?_
  have hid := hweak ψ hψ hsupp v
  have hlhs : ∀ x, lineDeriv ℝ ψ x v • φ x = φ x * ⟪v, ∇ ψ x⟫_ℝ := fun x ↦ by
    change lineDeriv ℝ ψ x v * φ x = _
    rw [(hψ.differentiable (by simp) x).lineDeriv_eq_fderiv, inner_gradient_right,
      RCLike.conj_to_real, mul_comm]
  have hrhs : ∀ x, ψ x • innerSL ℝ (g x) v = ψ x * ⟪v, g x⟫_ℝ := fun x ↦ by
    change ψ x * ⟪g x, v⟫_ℝ = _; rw [real_inner_comm]
  simpa only [hlhs, hrhs] using hid

/-- If $(\varphi, g)$ satisfies `IsPeriodicH1 φ g`, then the $L^2(Q; \mathbb{R}^d)$ class of $g$
belongs to `periodicGradSubmodule d`. -/
theorem IsPeriodicH1.toLp_mem_periodicGradSubmodule {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsPeriodicH1 φ g)
    (hg : MemLp g 2 (volume.restrict (unitCubeIcc d))) :
    hg.toLp g ∈ periodicGradSubmodule d := by
  have hw := hasWeakFDerivOn_of_isPeriodicH1 h
  obtain ⟨hφ_per, hg_per, hφ_Lp, _, _⟩ := h
  have hφ_loc : LocallyIntegrable φ volume :=
    hφ_per.locallyIntegrable_of_integrableOn_unitCube (hφ_Lp.integrable one_le_two)
  have hg_loc : LocallyIntegrable g volume :=
    hg_per.locallyIntegrable_of_integrableOn_unitCube (hg.integrable one_le_two)
  have hU_loc : LocallyIntegrable (fun x ↦ innerSL ℝ (g x)) volume :=
    locallyIntegrableOn_univ.mp ((InnerProductSpace.toDualMap ℝ
      (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap.locallyIntegrableOn_comp
        (hg_loc.locallyIntegrableOn univ))
  rw [periodicGradSubmodule_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff]
  intro ε hε
  let B : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, y i ∈ Set.Icc (-1 : ℝ) 2}
  have hB : IsCompact B := by
    have hpre : B = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 2) := by
      ext x; simp only [B, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
    rw [hpre]
    exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hgB_Lp : MemLp (B.indicator g) 2 volume :=
    (memLp_indicator_iff_restrict hB.measurableSet.nullMeasurableSet).mpr
      (hg_per.memLp_of_isBounded hg hB.isBounded)
  let bump : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨1 / (2 * ((n : ℝ) + 2)), 1 / ((n : ℝ) + 2), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith⟩
  obtain ⟨n, hn⟩ := ((TauCeti.tendsto_eLpNorm_normed_convolution_sub (phi := bump)
    ENNReal.ofNat_ne_top
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by dsimp [bump]; push_cast; ring) hgB_Lp).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := (bump n).normed volume
  let φₙ : EuclideanSpace ℝ (Fin d) → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  let gₙ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hφₙ_cd : ContDiff ℝ ∞ φₙ :=
    (bump n).hasCompactSupport_normed.contDiff_convolution_left _ (bump n).contDiff_normed hφ_loc
  have hgrad_eq : ∇ φₙ = gₙ := by
    ext1 x; refine ext_inner_right ℝ fun v ↦ ?_; rw [inner_gradient_left]
    have hfd := hw.fderiv_convolution_right hφ_loc hU_loc ρ (bump n).contDiff_normed
      (bump n).hasCompactSupport_normed x (fun _ _ ↦ trivial)
    rw [convolution_flip, convolution_flip] at hfd
    change (fderiv ℝ φₙ x) v = ⟪gₙ x, v⟫_ℝ; rw [hfd]
    have hInt : Integrable (fun t ↦ ρ t • innerSL ℝ (g (x - t))) volume :=
      ((bump n).hasCompactSupport_normed.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
        ((bump n).continuous_normed (μ := volume)) hU_loc x).integrable
    have hgInt : Integrable (fun t ↦ ρ t • g (x - t)) volume :=
      ((bump n).hasCompactSupport_normed.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
        ((bump n).continuous_normed (μ := volume)) hg_loc x).integrable
    simp only [gₙ, convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [ContinuousLinearMap.integral_apply hInt, real_inner_comm, ← integral_inner hgInt]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      simp [inner_smul_right, real_inner_comm])
  have hgₙ_B : ∀ x ∈ unitCubeIcc d,
      gₙ x = (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] B.indicator g) x := fun x hx ↦ by
    simp only [gₙ, convolution_def, ContinuousLinearMap.lsmul_apply]; congr 1 with t
    by_cases ht : ρ t = 0
    · simp [ht]
    · have htnorm : ‖t‖ ≤ 1 := (mem_ball_zero_iff.mp (by
        rwa [← (bump n).support_normed_eq (μ := volume)])).le.trans
        (by change 1 / ((n : ℝ) + 2) ≤ 1; rw [div_le_one (by positivity)]; linarith)
      have hsubB : x - t ∈ B := fun i ↦ by
        have hti := abs_le.mp ((PiLp.norm_apply_le t i).trans htnorm)
        have hxi := mem_unitCubeIcc_iff.mp hx i
        exact ⟨by simp only [PiLp.sub_apply]; linarith [hxi.1, hti.2],
               by simp only [PiLp.sub_apply]; linarith [hxi.2, hti.1]⟩
      rw [Set.indicator_of_mem hsubB]
  have hsub_ae : g - ∇ φₙ =ᵐ[volume.restrict (unitCubeIcc d)]
      -(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] B.indicator g - B.indicator g) := by
    rw [hgrad_eq]; filter_upwards [ae_restrict_mem (measurableSet_unitCubeIcc d)] with x hxQ
    have hxB : x ∈ B := fun i ↦ by
      have hxi := mem_unitCubeIcc_iff.mp hxQ i; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    simp only [Pi.sub_apply, Pi.neg_apply, neg_sub, Set.indicator_of_mem hxB, ← hgₙ_B x hxQ]
  let hgrad_Lp := memLp_gradient_unitCube (hφₙ_cd.of_le (by simp))
  refine ⟨hgrad_Lp.toLp (∇ φₙ), toLp_gradient_mem_smoothPeriodicGradRange hφₙ_cd
    (hφ_per.convolution_right _ volume _) hgrad_Lp, ?_⟩
  rw [dist_eq_norm, ← MemLp.toLp_sub hg hgrad_Lp, Lp.norm_toLp, eLpNorm_congr_ae hsub_ae,
    eLpNorm_neg]
  exact ENNReal.toReal_lt_of_lt_ofReal
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hn)

private lemma poincare_unitCube_zero_mean :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 φ →
      ∫ y in unitCubeIcc d, φ y = 0 →
      ∫ x in unitCubeIcc d, ‖φ x‖ ^ 2 ≤ K * ∫ x in unitCubeIcc d, ‖∇ φ x‖ ^ 2 := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab i ↦
    convex_Ioo 0 1 (hx i) (hy i) ha hb hab
  have hU_bd : Bornology.IsBounded U :=
    (isCompact_unitCubeIcc d).isBounded.subset fun _ hx ↦ mem_unitCubeIcc_iff.mpr fun i ↦
      Ioo_subset_Icc_self (hx i)
  have hU_ne : (volume : Measure (EuclideanSpace ℝ (Fin d))) U ≠ 0 := by
    rw [measure_congr (openUnitCube_ae_eq_unitCube d), volume_unitCubeIcc]; exact one_ne_zero
  let C : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
    diam U ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) / volume.real U
  refine ⟨C ^ 2, sq_nonneg C, fun φ hφ hmean ↦ ?_⟩
  have havg : ⨍ y in U, φ y = 0 := by
    rw [setAverage_eq, setIntegral_congr_set (openUnitCube_ae_eq_unitCube d), hmean, smul_zero]
  have hpw := TauCeti.setIntegral_norm_sub_setAverage_sq_le_of_convex
    (μ := volume) hU_conv hU_bd hφ Subset.rfl hU_ne
  rw [havg] at hpw; simp only [sub_zero] at hpw
  rw [← setIntegral_congr_set (openUnitCube_ae_eq_unitCube d),
    ← setIntegral_congr_set (openUnitCube_ae_eq_unitCube d)]
  have hnorm_fd : ∀ x, ‖fderiv ℝ φ x‖ = ‖∇ φ x‖ := fun x ↦ by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  simpa only [hnorm_fd] using hpw

/-- Every $G \in G_{\mathrm{per}}(Q)$ is realized by a $\mathbb{Z}^d$-periodic locally $H^1$
pair $(\varphi, g)$ with $\int_Q \varphi = 0$ and $[g] = G$ in $L^2(Q; \mathbb{R}^d)$. -/
theorem exists_isPeriodicH1_of_mem_periodicGradSubmodule
    {G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))}
    (hG : G ∈ periodicGradSubmodule d) :
    ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hg : MemLp g 2 (volume.restrict (unitCubeIcc d))),
      IsPeriodicH1 φ g ∧ (∫ y in unitCubeIcc d, φ y = 0) ∧ hg.toLp g = G := by
  rw [periodicGradSubmodule_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hG
  have hex : ∀ n : ℕ, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ ∧ IsZPeriodic φ ∧ (∫ y in unitCubeIcc d, φ y = 0) ∧
      ∀ hφ1 : ContDiff ℝ 1 φ,
        ‖(memLp_gradient_unitCube hφ1).toLp (∇ φ) - G‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨Gn, ⟨φ₀, hφ₀, hp₀, hae₀⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp hG (1 / ((n : ℝ) + 1)) (by positivity)
    let c : ℝ := ∫ y in unitCubeIcc d, φ₀ y
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ₀ x - c
    have hmean : ∫ y in unitCubeIcc d, φ y = 0 := by
      have hi : IntegrableOn φ₀ (unitCubeIcc d) volume :=
        hφ₀.continuous.continuousOn.integrableOn_compact (isCompact_unitCubeIcc d)
      simp only [φ]
      rw [integral_sub hi
          (integrableOn_const (by rw [volume_unitCubeIcc]; exact ENNReal.one_ne_top)),
        setIntegral_const, Measure.real, volume_unitCubeIcc, ENNReal.toReal_one, one_smul, sub_self]
    refine ⟨φ, hφ₀.sub contDiff_const, hp₀.sub (isZPeriodic_const c), hmean, fun hφ1 ↦ ?_⟩
    have hGn_eq : (memLp_gradient_unitCube hφ1).toLp (∇ φ) = Gn := by
      rw [Lp.ext_iff]
      filter_upwards [(memLp_gradient_unitCube hφ1).coeFn_toLp, hae₀] with x hx h₀
      have hfd : ∇ φ x = ∇ φ₀ x := by simp [gradient, φ, fderiv_sub_const]
      rw [hx, h₀, hfd]
    rw [← hGn_eq, dist_eq_norm] at hdist
    rwa [norm_sub_rev] at hdist
  choose φSeq hφ_cd hφ_per hφ_mean hG_close using hex
  let GSeq : ℕ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)) := fun n ↦
    (memLp_gradient_unitCube ((hφ_cd n).of_le (by simp))).toLp (∇ (φSeq n))
  have hG_lim : Tendsto GSeq atTop (nhds G) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hG_close n ((hφ_cd n).of_le (by simp))).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let ΦSeq : ℕ → Lp ℝ 2 (volume.restrict (unitCubeIcc d)) := fun n ↦
    (memLp_unitCube_of_continuous (hφ_cd n).continuous 2).toLp (φSeq n)
  obtain ⟨K, hK0, hPW⟩ := poincare_unitCube_zero_mean (d := d)
  have hΦ_cauchy : CauchySeq ΦSeq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hG_lim.cauchySeq
      (ε / (Real.sqrt K + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff_mean : ∫ y in unitCubeIcc d, (φSeq m - φSeq n) y = 0 := by
      change ∫ y in unitCubeIcc d, (φSeq m y - φSeq n y) = 0
      rw [integral_sub
        ((hφ_cd m).continuous.continuousOn.integrableOn_compact (isCompact_unitCubeIcc d))
        ((hφ_cd n).continuous.continuousOn.integrableOn_compact (isCompact_unitCubeIcc d)),
        hφ_mean m, hφ_mean n, sub_self]
    have hbound := hPW (φSeq m - φSeq n) (((hφ_cd m).sub (hφ_cd n)).of_le (by simp)) hdiff_mean
    have hlhs : ∫ x in unitCubeIcc d, ‖(φSeq m - φSeq n) x‖ ^ 2 = ‖ΦSeq m - ΦSeq n‖ ^ 2 := by
      rw [← integral_norm_sq_eq_lp_norm_sq (ΦSeq m - ΦSeq n)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ΦSeq m) (ΦSeq n),
        (memLp_unitCube_of_continuous (hφ_cd m).continuous 2).coeFn_toLp,
        (memLp_unitCube_of_continuous (hφ_cd n).continuous 2).coeFn_toLp] with x hx hm' hn'
      have hm'' : ΦSeq m x = φSeq m x := hm'; have hn'' : ΦSeq n x = φSeq n x := hn'
      change ‖φSeq m x - φSeq n x‖ ^ 2 = ‖(ΦSeq m - ΦSeq n) x‖ ^ 2
      rw [hx, Pi.sub_apply, hm'', hn'']
    have hrhs : ∫ x in unitCubeIcc d, ‖∇ (φSeq m - φSeq n) x‖ ^ 2 = ‖GSeq m - GSeq n‖ ^ 2 := by
      have hgd : ∇ (φSeq m - φSeq n) = ∇ (φSeq m) - ∇ (φSeq n) := by
        ext1 x
        simp only [gradient, Pi.sub_apply, fderiv_sub ((hφ_cd m).differentiable (by simp) x)
          ((hφ_cd n).differentiable (by simp) x), map_sub]
      rw [← integral_norm_sq_eq_lp_norm_sq (GSeq m - GSeq n)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (GSeq m) (GSeq n),
        (memLp_gradient_unitCube ((hφ_cd m).of_le (by simp))).coeFn_toLp,
        (memLp_gradient_unitCube ((hφ_cd n).of_le (by simp))).coeFn_toLp] with x hx hm' hn'
      have hm'' : GSeq m x = ∇ (φSeq m) x := hm'
      have hn'' : GSeq n x = ∇ (φSeq n) x := hn'
      change ‖∇ (φSeq m - φSeq n) x‖ ^ 2 = ‖(GSeq m - GSeq n) x‖ ^ 2
      rw [hx, Pi.sub_apply, hm'', hn'', hgd, Pi.sub_apply]
    rw [hlhs, hrhs, ← Real.sq_sqrt hK0, ← mul_pow] at hbound
    have hle : ‖ΦSeq m - ΦSeq n‖ ≤ Real.sqrt K * ‖GSeq m - GSeq n‖ :=
      le_of_sq_le_sq hbound (by positivity)
    rw [dist_eq_norm]
    calc ‖ΦSeq m - ΦSeq n‖
        ≤ (Real.sqrt K + 1) * dist (GSeq m) (GSeq n) := by
          rw [dist_eq_norm]; nlinarith [norm_nonneg (GSeq m - GSeq n)]
      _ < (Real.sqrt K + 1) * (ε / (Real.sqrt K + 1)) :=
          mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨Φ, hΦ_lim⟩ := cauchySeq_tendsto_of_complete hΦ_cauchy
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := unitPeriodicExtend Φ
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := unitPeriodicExtend G
  have hφ_ae : φ =ᵐ[volume.restrict (unitCubeIcc d)] Φ :=
    unitPeriodicExtend_ae_eq_restrict_unitCubeIcc Φ
  have hg_ae : g =ᵐ[volume.restrict (unitCubeIcc d)] G :=
    unitPeriodicExtend_ae_eq_restrict_unitCubeIcc G
  have hφ_Lp : MemLp φ 2 (volume.restrict (unitCubeIcc d)) := (Lp.memLp Φ).ae_eq hφ_ae.symm
  have hg_Lp : MemLp g 2 (volume.restrict (unitCubeIcc d)) := (Lp.memLp G).ae_eq hg_ae.symm
  have htoLp_g : hg_Lp.toLp g = G := by rw [Lp.ext_iff]; exact hg_Lp.coeFn_toLp.trans hg_ae
  have hmean_φ : ∫ y in unitCubeIcc d, φ y = 0 := by
    let oneLp : Lp ℝ 2 (volume.restrict (unitCubeIcc d)) := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    have hpair : ∀ F : Lp ℝ 2 (volume.restrict (unitCubeIcc d)),
        ⟪oneLp, F⟫_ℝ = ∫ y in unitCubeIcc d, F y := fun F ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ((memLp_const (p := 2) (1 : ℝ)).coeFn_toLp.mono fun y hy ↦ ?_)
      have h1 : oneLp y = 1 := hy; change ⟪oneLp y, F y⟫_ℝ = F y
      rw [h1]; simp
    have hlim1 : Tendsto (fun n ↦ ⟪oneLp, ΦSeq n⟫_ℝ) atTop (nhds ⟪oneLp, Φ⟫_ℝ) :=
      ((innerSL ℝ oneLp).continuous.tendsto Φ).comp hΦ_lim
    have hseq0 : ∀ n, ⟪oneLp, ΦSeq n⟫_ℝ = 0 := fun n ↦ by
      rw [hpair, integral_congr_ae
        (memLp_unitCube_of_continuous (hφ_cd n).continuous 2).coeFn_toLp, hφ_mean n]
    simp_rw [hseq0] at hlim1; rw [integral_congr_ae hφ_ae, ← hpair Φ]
    exact tendsto_nhds_unique hlim1 tendsto_const_nhds
  refine ⟨φ, g, hg_Lp, ⟨isZPeriodic_unitPeriodicExtend Φ, isZPeriodic_unitPeriodicExtend G,
    hφ_Lp, hg_Lp,
    fun ψ hψ hsupp v ↦ ?_⟩, hmean_φ, htoLp_g⟩
  let η : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪v, ∇ ψ x⟫_ℝ
  have hη_cont : Continuous η :=
    continuous_const.inner ((hψ.of_le (by simp)).continuous_gradient one_ne_zero)
  have hη_supp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ by
      by_contra hnot
      have h0 : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
      exact hx (by simp [η, gradient, h0])
  have hfold_φ : ∫ x, φ x * η x = ∫ x in unitCubeIcc d, periodize η x * φ x := by
    simpa only [mul_comm] using (integral_unitCube_periodize_mul_eq_integral hη_supp hη_cont
      (isZPeriodic_unitPeriodicExtend Φ) (hφ_Lp.integrable one_le_two)).symm
  have hfold_g : ∫ x, ψ x * ⟪v, g x⟫_ℝ = ∫ x in unitCubeIcc d, periodize ψ x * ⟪v, g x⟫_ℝ :=
    (integral_unitCube_periodize_mul_eq_integral hsupp hψ.continuous
      ((isZPeriodic_const v).inner (isZPeriodic_unitPeriodicExtend G))
      ((hg_Lp.const_inner v).integrable one_le_two)).symm
  have hfold_n : ∀ n, ∫ x in unitCubeIcc d, periodize η x * φSeq n x =
      - ∫ x in unitCubeIcc d, periodize ψ x * ⟪v, ∇ (φSeq n) x⟫_ℝ := fun n ↦ by
    have hp_n := (isPeriodicH1_of_contDiff (hφ_cd n) (hφ_per n)).2.2.2.2 ψ hψ hsupp v
    have hf1 : ∫ x, φSeq n x * η x = ∫ x in unitCubeIcc d, periodize η x * φSeq n x := by
      simpa only [mul_comm] using (integral_unitCube_periodize_mul_eq_integral hη_supp hη_cont
        (hφ_per n) ((memLp_unitCube_of_continuous (hφ_cd n).continuous 2).integrable
          one_le_two)).symm
    have hf2 : ∫ x, ψ x * ⟪v, ∇ (φSeq n) x⟫_ℝ =
        ∫ x in unitCubeIcc d, periodize ψ x * ⟪v, ∇ (φSeq n) x⟫_ℝ :=
      (integral_unitCube_periodize_mul_eq_integral hsupp hψ.continuous
        ((isZPeriodic_const v).inner (isZPeriodic_gradient (hφ_per n)))
        (((memLp_gradient_unitCube ((hφ_cd n).of_le (by simp))).const_inner v).integrable
          one_le_two)).symm
    rw [← hf1, ← hf2]; exact hp_n
  have hPη_cont : Continuous (periodize η) := by
    have hgrad_cd : ContDiff ℝ ∞ (∇ ψ) :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
        (hψ.fderiv_right (by simp))
    exact (contDiff_periodize hη_supp (contDiff_const.inner ℝ hgrad_cd)).continuous
  let Q₁ : Lp ℝ 2 (volume.restrict (unitCubeIcc d)) :=
    (memLp_unitCube_of_continuous hPη_cont 2).toLp (periodize η)
  let Q₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)) :=
    (memLp_unitCube_of_continuous
      ((contDiff_periodize hsupp hψ).continuous.smul continuous_const) 2).toLp
      (fun x ↦ periodize ψ x • v)
  have hlim_lhs : Tendsto (fun n ↦ ∫ x in unitCubeIcc d, periodize η x * φSeq n x) atTop
      (nhds (∫ x in unitCubeIcc d, periodize η x * φ x)) := by
    have h1 : Tendsto (fun n ↦ ⟪Q₁, ΦSeq n⟫_ℝ) atTop (nhds ⟪Q₁, Φ⟫_ℝ) :=
      ((innerSL ℝ Q₁).continuous.tendsto Φ).comp hΦ_lim
    have heq_n : ∀ n, ⟪Q₁, ΦSeq n⟫_ℝ = ∫ x in unitCubeIcc d, periodize η x * φSeq n x := fun n ↦ by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(memLp_unitCube_of_continuous hPη_cont 2).coeFn_toLp,
        (memLp_unitCube_of_continuous (hφ_cd n).continuous 2).coeFn_toLp] with x hq hf
      have hq' : Q₁ x = periodize η x := hq; have hf' : ΦSeq n x = φSeq n x := hf
      change ⟪Q₁ x, ΦSeq n x⟫_ℝ = periodize η x * φSeq n x
      rw [hq', hf', real_inner_eq_re_inner, RCLike.re_to_real, mul_comm]; rfl
    have heq_lim : ⟪Q₁, Φ⟫_ℝ = ∫ x in unitCubeIcc d, periodize η x * φ x := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(memLp_unitCube_of_continuous hPη_cont 2).coeFn_toLp, hφ_ae] with x hq hf
      have hq' : Q₁ x = periodize η x := hq; have hf' : Φ x = φ x := hf.symm
      change ⟪Q₁ x, Φ x⟫_ℝ = periodize η x * φ x
      rw [hq', hf', real_inner_eq_re_inner, RCLike.re_to_real, mul_comm]; rfl
    simpa only [heq_n, heq_lim] using h1
  have hlim_rhs : Tendsto (fun n ↦ - ∫ x in unitCubeIcc d, periodize ψ x * ⟪v, ∇ (φSeq n) x⟫_ℝ)
      atTop (nhds (- ∫ x in unitCubeIcc d, periodize ψ x * ⟪v, g x⟫_ℝ)) := by
    refine Filter.Tendsto.neg ?_
    have h2 : Tendsto (fun n ↦ ⟪Q₂, GSeq n⟫_ℝ) atTop (nhds ⟪Q₂, G⟫_ℝ) :=
      ((innerSL ℝ Q₂).continuous.tendsto G).comp hG_lim
    have heq_n2 : ∀ n, ⟪Q₂, GSeq n⟫_ℝ =
        ∫ x in unitCubeIcc d, periodize ψ x * ⟪v, ∇ (φSeq n) x⟫_ℝ := fun n ↦ by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      have hQ₂_cont : Continuous (fun x ↦ periodize ψ x • v) :=
        (contDiff_periodize hsupp hψ).continuous.smul continuous_const
      filter_upwards [(memLp_unitCube_of_continuous hQ₂_cont 2).coeFn_toLp,
        (memLp_gradient_unitCube ((hφ_cd n).of_le (by simp))).coeFn_toLp] with x hq hg'
      have hq' : Q₂ x = periodize ψ x • v := hq
      have hg'' : GSeq n x = ∇ (φSeq n) x := hg'
      change ⟪Q₂ x, GSeq n x⟫_ℝ = periodize ψ x * ⟪v, ∇ (φSeq n) x⟫_ℝ
      rw [hq', hg'', inner_smul_left, RCLike.conj_to_real]
    have heq_lim2 : ⟪Q₂, G⟫_ℝ = ∫ x in unitCubeIcc d, periodize ψ x * ⟪v, g x⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      have hQ₂_cont : Continuous (fun x ↦ periodize ψ x • v) :=
        (contDiff_periodize hsupp hψ).continuous.smul continuous_const
      filter_upwards [(memLp_unitCube_of_continuous hQ₂_cont 2).coeFn_toLp, hg_ae] with x hq hg'
      have hq' : Q₂ x = periodize ψ x • v := hq; have hg'' : G x = g x := hg'.symm
      change ⟪Q₂ x, G x⟫_ℝ = periodize ψ x * ⟪v, g x⟫_ℝ
      rw [hq', hg'', inner_smul_left, RCLike.conj_to_real]
    exact Filter.Tendsto.congr (fun n ↦ heq_n2 n) (heq_lim2 ▸ h2)
  rw [hfold_φ, hfold_g]
  exact tendsto_nhds_unique hlim_lhs (by simpa only [← hfold_n] using hlim_rhs)

/-- Exact characterization of $G_{\mathrm{per}}(Q)$ as the $L^2(Q; \mathbb{R}^d)$ classes of
weak gradients of $\mathbb{Z}^d$-periodic $H^1_{\mathrm{loc}}(\mathbb{R}^d)$ potentials. -/
theorem mem_periodicGradSubmodule_iff_exists_isPeriodicH1
    {G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))} :
    G ∈ periodicGradSubmodule d ↔
      ∃ φ g, IsPeriodicH1 φ g ∧ G =ᵐ[volume.restrict (unitCubeIcc d)] g := by
  constructor
  · intro hG
    obtain ⟨φ, g, hg, hH1, _, htoLp⟩ := exists_isPeriodicH1_of_mem_periodicGradSubmodule hG
    exact ⟨φ, g, hH1, htoLp ▸ hg.coeFn_toLp⟩
  · rintro ⟨φ, g, hH1, hae⟩
    have hg := hH1.2.2.2.1
    have hEq : G = hg.toLp g := by rw [Lp.ext_iff]; exact hae.trans hg.coeFn_toLp.symm
    rw [hEq]; exact hH1.toLp_mem_periodicGradSubmodule hg

end PeriodicGradients

/-! ### 2. Coercive Periodic Weights, Cell Corrector Gradient, and Divergence-Free Flux -/

section CellProblemAndFlux
variable {d : ℕ}

/-- A scalar weight $w : \mathbb{R}^d \to \mathbb{R}$ is a coercive $\mathbb{Z}^d$-periodic weight
if it is $\mathbb{Z}^d$-periodic, strongly measurable on $Q$, and uniformly bounded above and away
from zero ($0 < \alpha \le w(y) \le \beta$ for all $y \in \mathbb{R}^d$). -/
def IsCoercivePeriodicWeight (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsZPeriodic w ∧ AEStronglyMeasurable w (volume.restrict (unitCubeIcc d)) ∧
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ y, α ≤ w y ∧ w y ≤ β

lemma isCoercivePeriodicWeight_def (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCoercivePeriodicWeight w ↔
      IsZPeriodic w ∧ AEStronglyMeasurable w (volume.restrict (unitCubeIcc d)) ∧
        ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ y, α ≤ w y ∧ w y ≤ β := Iff.rfl

@[grind =]
lemma isCoercivePeriodicWeight_iff (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCoercivePeriodicWeight w ↔
      IsZPeriodic w ∧ AEStronglyMeasurable w (volume.restrict (unitCubeIcc d)) ∧
        ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ y, α ≤ w y ∧ w y ≤ β := Iff.rfl

/-- Every continuous $\mathbb{Z}^d$-periodic weight taking strictly positive values is coercive. -/
theorem IsCoercivePeriodicWeight.of_continuous {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hper : IsZPeriodic w) (hcont : Continuous w) (hpos : ∀ y, 0 < w y) :
    IsCoercivePeriodicWeight w := by
  obtain ⟨ymin, _, hmin⟩ :=
    (isCompact_unitCubeIcc d).exists_isMinOn (nonempty_unitCubeIcc d) hcont.continuousOn
  obtain ⟨ymax, hymax, hmax⟩ :=
    (isCompact_unitCubeIcc d).exists_isMaxOn (nonempty_unitCubeIcc d) hcont.continuousOn
  refine ⟨hper, hcont.aestronglyMeasurable, w ymin, w ymax, hpos ymin, hmin hymax, fun y ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin d) := y - zLatticeVec (fun i ↦ ⌊y i⌋)
  have hzQ : z ∈ unitCubeIcc d := mem_unitCubeIcc_iff.mpr fun i ↦ by
    simp only [z, PiLp.sub_apply, zLatticeVec_apply, Set.mem_Icc]
    exact ⟨by linarith [Int.floor_le (y i)], by linarith [Int.lt_floor_add_one (y i)]⟩
  rw [← hper.apply_sub_zLatticeVec y (fun i ↦ ⌊y i⌋)]; exact ⟨hmin hzQ, hmax hzQ⟩

/-- Any positive constant $c > 0$ defines a coercive $\mathbb{Z}^d$-periodic weight. -/
theorem isCoercivePeriodicWeight_const {c : ℝ} (hc : 0 < c) :
    IsCoercivePeriodicWeight (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  ⟨isZPeriodic_const c, aestronglyMeasurable_const, c, c, hc, le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

private lemma integrable_unitCube_weight_mul_inner {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w)
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 (volume.restrict (unitCubeIcc d)))
    (hg : MemLp g 2 (volume.restrict (unitCubeIcc d))) :
    Integrable (fun y ↦ w y * ⟪f y, g y⟫_ℝ) (volume.restrict (unitCubeIcc d)) := by
  obtain ⟨_, hmeas, α, β, hα, _, hbd⟩ := hw
  have hinner : Integrable (fun y ↦ ⟪f y, g y⟫_ℝ) (volume.restrict (unitCubeIcc d)) := by
    refine (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y hyf hyg
    change ⟪(hf.toLp f) y, (hg.toLp g) y⟫_ℝ = ⟪f y, g y⟫_ℝ; rw [hyf, hyg]
  refine (hinner.bdd_mul hmeas (c := β) (ae_of_all _ fun y ↦ ?_)).congr
    (ae_of_all _ fun y ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_pos (hα.trans_le (hbd y).1)]; exact (hbd y).2
  · change w y * ⟪f y, g y⟫_ℝ = w y * ⟪f y, g y⟫_ℝ; rfl

private noncomputable def cellBilin {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) :
    periodicGradSubmodule d →L[ℝ] periodicGradSubmodule d →L[ℝ] ℝ := by
  let α := Classical.choose hw.2.2
  let β := Classical.choose (Classical.choose_spec hw.2.2)
  have hβ_spec := Classical.choose_spec (Classical.choose_spec hw.2.2)
  have hα_pos : 0 < α := hβ_spec.1
  have hβ_nn : 0 ≤ β := hα_pos.le.trans hβ_spec.2.1
  have hbd : ∀ y, α ≤ w y ∧ w y ≤ β := hβ_spec.2.2
  refine LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun G H : periodicGradSubmodule d ↦ ∫ y in unitCubeIcc d, w y * ⟪G.1 y, H.1 y⟫_ℝ)
    (fun G₁ G₂ H ↦ by
      rw [← integral_add (integrable_unitCube_weight_mul_inner hw (Lp.memLp G₁.1) (Lp.memLp H.1))
        (integrable_unitCube_weight_mul_inner hw (Lp.memLp G₂.1) (Lp.memLp H.1))]
      refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add G₁.1 G₂.1] with y hy
      have hy' : (G₁ + G₂).1 y = G₁.1 y + G₂.1 y := hy
      change w y * ⟪(G₁ + G₂).1 y, H.1 y⟫_ℝ = w y * ⟪G₁.1 y, H.1 y⟫_ℝ + w y * ⟪G₂.1 y, H.1 y⟫_ℝ
      rw [hy', inner_add_left, mul_add])
    (fun c G H ↦ by
      simp only [smul_eq_mul, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c G.1] with y hy
      have hy' : (c • G).1 y = c • G.1 y := hy
      change w y * ⟪(c • G).1 y, H.1 y⟫_ℝ = c * (w y * ⟪G.1 y, H.1 y⟫_ℝ)
      rw [hy', inner_smul_left, RCLike.conj_to_real]; ring)
    (fun G H₁ H₂ ↦ by
      rw [← integral_add (integrable_unitCube_weight_mul_inner hw (Lp.memLp G.1) (Lp.memLp H₁.1))
        (integrable_unitCube_weight_mul_inner hw (Lp.memLp G.1) (Lp.memLp H₂.1))]
      refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add H₁.1 H₂.1] with y hy
      have hy' : (H₁ + H₂).1 y = H₁.1 y + H₂.1 y := hy
      change w y * ⟪G.1 y, (H₁ + H₂).1 y⟫_ℝ = w y * ⟪G.1 y, H₁.1 y⟫_ℝ + w y * ⟪G.1 y, H₂.1 y⟫_ℝ
      rw [hy', inner_add_right, mul_add])
    (fun c G H ↦ by
      simp only [smul_eq_mul, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c H.1] with y hy
      have hy' : (c • H).1 y = c • H.1 y := hy
      change w y * ⟪G.1 y, (c • H).1 y⟫_ℝ = c * (w y * ⟪G.1 y, H.1 y⟫_ℝ)
      rw [hy', inner_smul_right]; ring)) β fun G H ↦ ?_
  change ‖∫ y in unitCubeIcc d, w y * ⟪G.1 y, H.1 y⟫_ℝ‖ ≤ β * ‖G‖ * ‖H‖
  calc ‖∫ y in unitCubeIcc d, w y * ⟪G.1 y, H.1 y⟫_ℝ‖
      ≤ ∫ y in unitCubeIcc d, ‖w y * ⟪G.1 y, H.1 y⟫_ℝ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in unitCubeIcc d, β * (‖G.1 y‖ * ‖H.1 y‖) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((integrable_unitCube_norm_mul G.1 H.1).const_mul β) (ae_of_all _ fun y ↦ ?_)
        change ‖w y * ⟪G.1 y, H.1 y⟫_ℝ‖ ≤ β * (‖G.1 y‖ * ‖H.1 y‖)
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hα_pos.trans_le (hbd y).1)]
        exact mul_le_mul (hbd y).2 (norm_inner_le_norm _ _) (norm_nonneg _) hβ_nn
    _ = β * ∫ y in unitCubeIcc d, ‖G.1 y‖ * ‖H.1 y‖ := integral_const_mul _ _
    _ ≤ β * (‖G.1‖ * ‖H.1‖) :=
        mul_le_mul_of_nonneg_left (integral_unitCube_norm_mul_le G.1 H.1) hβ_nn
    _ = β * ‖G‖ * ‖H‖ := by rw [Submodule.norm_coe, Submodule.norm_coe, mul_assoc]

private lemma isCoercive_cellBilin {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) : IsCoercive (cellBilin hw) := by
  let α := Classical.choose hw.2.2
  have hβ_spec := Classical.choose_spec (Classical.choose_spec hw.2.2)
  refine ⟨α, hβ_spec.1, fun G ↦ ?_⟩
  have hle : α * ∫ y in unitCubeIcc d, ‖G.1 y‖ ^ 2 ≤ cellBilin hw G G := by
    rw [← integral_const_mul]
    refine integral_mono (((L2.integrable_inner G.1 G.1).congr (ae_of_all _ fun y ↦
      real_inner_self_eq_norm_sq (G.1 y))).const_mul α)
      (integrable_unitCube_weight_mul_inner hw (Lp.memLp G.1) (Lp.memLp G.1)) fun y ↦ ?_
    dsimp only; rw [real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (hβ_spec.2.2 y).1 (sq_nonneg _)
  rwa [integral_norm_sq_eq_lp_norm_sq G.1, Submodule.norm_coe, sq, ← mul_assoc] at hle

private noncomputable def cellRhsCLM {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (periodicGradSubmodule d) := by
  let α := Classical.choose hw.2.2
  let β := Classical.choose (Classical.choose_spec hw.2.2)
  have hβ_spec := Classical.choose_spec (Classical.choose_spec hw.2.2)
  have hα_pos : 0 < α := hβ_spec.1
  have hβ_nn : 0 ≤ β := hα_pos.le.trans hβ_spec.2.1
  have hbd : ∀ y, α ≤ w y ∧ w y ≤ β := hβ_spec.2.2
  refine LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun (ξ : EuclideanSpace ℝ (Fin d)) (H : periodicGradSubmodule d) ↦
      - ∫ y in unitCubeIcc d, w y * ⟪ξ, H.1 y⟫_ℝ)
    (fun ξ₁ ξ₂ H ↦ by
      have hi₁ := integrable_unitCube_weight_mul_inner hw (memLp_const ξ₁) (Lp.memLp H.1)
      have hi₂ := integrable_unitCube_weight_mul_inner hw (memLp_const ξ₂) (Lp.memLp H.1)
      change - ∫ y in unitCubeIcc d, w y * ⟪ξ₁ + ξ₂, H.1 y⟫_ℝ =
        (- ∫ y in unitCubeIcc d, w y * ⟪ξ₁, H.1 y⟫_ℝ) +
          (- ∫ y in unitCubeIcc d, w y * ⟪ξ₂, H.1 y⟫_ℝ)
      rw [← neg_add, ← integral_add hi₁ hi₂]
      congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [inner_add_left, mul_add]))
    (fun c ξ H ↦ by
      simp only [smul_eq_mul, mul_neg, ← integral_const_mul]; congr 1
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      change w y * ⟪c • ξ, H.1 y⟫_ℝ = c * (w y * ⟪ξ, H.1 y⟫_ℝ)
      rw [inner_smul_left, RCLike.conj_to_real]; ring)
    (fun ξ H₁ H₂ ↦ by
      have hi₁ := integrable_unitCube_weight_mul_inner hw (memLp_const ξ) (Lp.memLp H₁.1)
      have hi₂ := integrable_unitCube_weight_mul_inner hw (memLp_const ξ) (Lp.memLp H₂.1)
      change - ∫ y in unitCubeIcc d, w y * ⟪ξ, (H₁ + H₂).1 y⟫_ℝ =
        (- ∫ y in unitCubeIcc d, w y * ⟪ξ, H₁.1 y⟫_ℝ) +
          (- ∫ y in unitCubeIcc d, w y * ⟪ξ, H₂.1 y⟫_ℝ)
      rw [← neg_add, ← integral_add hi₁ hi₂]; congr 1; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add H₁.1 H₂.1] with y hy
      have hy' : (H₁ + H₂).1 y = H₁.1 y + H₂.1 y := hy
      change w y * ⟪ξ, (H₁ + H₂).1 y⟫_ℝ = w y * ⟪ξ, H₁.1 y⟫_ℝ + w y * ⟪ξ, H₂.1 y⟫_ℝ
      rw [hy', inner_add_right, mul_add])
    (fun c ξ H ↦ by
      simp only [smul_eq_mul, mul_neg, ← integral_const_mul]; congr 1
      refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c H.1] with y hy
      have hy' : (c • H).1 y = c • H.1 y := hy
      change w y * ⟪ξ, (c • H).1 y⟫_ℝ = c * (w y * ⟪ξ, H.1 y⟫_ℝ); rw [hy', inner_smul_right]; ring))
    β fun ξ H ↦ ?_
  let ξLp : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)) :=
    (memLp_const ξ).toLp (fun _ ↦ ξ)
  have hξ_norm : ‖ξLp‖ ≤ ‖ξ‖ := by
    rw [Lp.norm_toLp, eLpNorm_const' (p := (2 : ℝ≥0∞)) ξ two_ne_zero ENNReal.ofNat_ne_top]; simp
  change ‖- ∫ y in unitCubeIcc d, w y * ⟪ξ, H.1 y⟫_ℝ‖ ≤ β * ‖ξ‖ * ‖H‖; rw [norm_neg]
  calc ‖∫ y in unitCubeIcc d, w y * ⟪ξ, H.1 y⟫_ℝ‖
      ≤ ∫ y in unitCubeIcc d, ‖w y * ⟪ξ, H.1 y⟫_ℝ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in unitCubeIcc d, β * (‖ξLp y‖ * ‖H.1 y‖) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((integrable_unitCube_norm_mul ξLp H.1).const_mul β) ?_
        filter_upwards [(memLp_const (p := 2) ξ).coeFn_toLp] with y hy
        have hy' : ξLp y = ξ := hy
        change ‖w y * ⟪ξ, H.1 y⟫_ℝ‖ ≤ β * (‖ξLp y‖ * ‖H.1 y‖)
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hα_pos.trans_le (hbd y).1), hy']
        exact mul_le_mul (hbd y).2 (norm_inner_le_norm _ _) (norm_nonneg _) hβ_nn
    _ = β * ∫ y in unitCubeIcc d, ‖ξLp y‖ * ‖H.1 y‖ := integral_const_mul _ _
    _ ≤ β * (‖ξLp‖ * ‖H.1‖) :=
        mul_le_mul_of_nonneg_left (integral_unitCube_norm_mul_le ξLp H.1) hβ_nn
    _ ≤ β * ‖ξ‖ * ‖H‖ := by
        rw [Submodule.norm_coe, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hξ_norm (norm_nonneg _)) hβ_nn

/-- Continuous $\mathbb{R}$-linear operator $\xi \mapsto g_\xi \in L^2(Q; \mathbb{R}^d)$ sending
each macroscopic slope $\xi \in \mathbb{R}^d$ to its cell-problem corrector gradient in
`periodicGradSubmodule d` (and $0$ when `¬ IsCoercivePeriodicWeight w`). -/
noncomputable def cellCorrectorGradCLM (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)) := by
  classical
  exact if hw : IsCoercivePeriodicWeight w then
    (periodicGradSubmodule d).subtypeL.comp
      (((isCoercive_cellBilin hw).continuousLinearEquivOfBilin.symm :
          periodicGradSubmodule d →L[ℝ] periodicGradSubmodule d).comp
        (((InnerProductSpace.toDual ℝ
            (periodicGradSubmodule d)).symm.toContinuousLinearEquiv.toContinuousLinearMap :
            StrongDual ℝ (periodicGradSubmodule d) →L[ℝ] periodicGradSubmodule d).comp
          (cellRhsCLM hw)))
  else 0

/-- The cell-problem corrector gradient $g_\xi \in L^2(Q; \mathbb{R}^d)$ associated with weight
$w$ and slope $\xi \in \mathbb{R}^d$ (defaulting to $0$ if `¬ IsCoercivePeriodicWeight w`). -/
@[expose] noncomputable def cellCorrectorGrad (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)) :=
  cellCorrectorGradCLM w ξ

lemma cellCorrectorGrad_def (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    cellCorrectorGrad w ξ = cellCorrectorGradCLM w ξ := rfl

@[simp, grind =]
lemma cellCorrectorGradCLM_apply (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    cellCorrectorGradCLM w ξ = cellCorrectorGrad w ξ := rfl

/-- When `w` is not a coercive periodic weight, `cellCorrectorGrad w ξ = 0`. -/
theorem cellCorrectorGrad_of_not_isCoercivePeriodicWeight {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ¬ IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d)) :
    cellCorrectorGrad w ξ = 0 := by
  classical
  rw [cellCorrectorGrad_def, cellCorrectorGradCLM, dite_eq_right_of_eq_false (eq_false hw)]
  rfl

/-- `cellCorrectorGrad w ξ` belongs to `periodicGradSubmodule d`. -/
theorem cellCorrectorGrad_mem_periodicGradSubmodule (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    cellCorrectorGrad w ξ ∈ periodicGradSubmodule d := by
  classical
  by_cases hw : IsCoercivePeriodicWeight w
  · rw [cellCorrectorGrad_def, cellCorrectorGradCLM, dite_eq_left_of_eq_true (eq_true hw)]
    exact Subtype.prop _
  · rw [cellCorrectorGrad_of_not_isCoercivePeriodicWeight hw]
    exact (periodicGradSubmodule d).zero_mem

@[simp]
lemma cellCorrectorGrad_zero (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    cellCorrectorGrad w 0 = 0 := map_zero (cellCorrectorGradCLM w)

lemma cellCorrectorGrad_add (w : EuclideanSpace ℝ (Fin d) → ℝ) (ξ η : EuclideanSpace ℝ (Fin d)) :
    cellCorrectorGrad w (ξ + η) = cellCorrectorGrad w ξ + cellCorrectorGrad w η :=
  map_add (cellCorrectorGradCLM w) ξ η

lemma cellCorrectorGrad_sub (w : EuclideanSpace ℝ (Fin d) → ℝ) (ξ η : EuclideanSpace ℝ (Fin d)) :
    cellCorrectorGrad w (ξ - η) = cellCorrectorGrad w ξ - cellCorrectorGrad w η :=
  map_sub (cellCorrectorGradCLM w) ξ η

lemma cellCorrectorGrad_smul (w : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    cellCorrectorGrad w (c • ξ) = c • cellCorrectorGrad w ξ :=
  map_smul (cellCorrectorGradCLM w) c ξ

/-- The corrector gradient `cellCorrectorGrad w ξ` has zero average over $Q = [0, 1]^d$. -/
theorem integral_unitCube_cellCorrectorGrad_eq_zero (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∫ y in unitCubeIcc d, cellCorrectorGrad w ξ y = 0 :=
  integral_unitCube_eq_zero_of_mem_periodicGradSubmodule
    (cellCorrectorGrad_mem_periodicGradSubmodule w ξ)

/-- **Euler–Lagrange orthogonality of the cell-problem corrector gradient**:
$\int_Q w(y)\,\langle \xi + g_\xi(y), H(y) \rangle\,\mathrm{d}y = 0$ for every
$H \in G_{\mathrm{per}}(Q)$. -/
theorem integral_unitCube_cellCorrectorGrad_orthog {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d))
    {H : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))}
    (hH : H ∈ periodicGradSubmodule d) :
    ∫ y in unitCubeIcc d, w y * ⟪ξ + cellCorrectorGrad w ξ y, H y⟫_ℝ = 0 := by
  let HV : periodicGradSubmodule d := ⟨H, hH⟩
  let uV : periodicGradSubmodule d :=
    (isCoercive_cellBilin hw).continuousLinearEquivOfBilin.symm
      ((InnerProductSpace.toDual ℝ (periodicGradSubmodule d)).symm (cellRhsCLM hw ξ))
  have hu_eq : cellCorrectorGrad w ξ = uV.1 := by
    classical
    rw [cellCorrectorGrad_def, cellCorrectorGradCLM, dite_eq_left_of_eq_true (eq_true hw)]
    rfl
  have hLM : cellBilin hw uV HV = cellRhsCLM hw ξ HV := by
    rw [← (isCoercive_cellBilin hw).continuousLinearEquivOfBilin_apply]
    simp only [uV, ContinuousLinearEquiv.apply_symm_apply]
    exact InnerProductSpace.toDual_symm_apply
  change ∫ y in unitCubeIcc d, w y * ⟪ξ + cellCorrectorGrad w ξ y, HV.1 y⟫_ℝ = 0; rw [hu_eq]
  have hsplit : ∫ y in unitCubeIcc d, w y * ⟪ξ + uV.1 y, HV.1 y⟫_ℝ =
      (∫ y in unitCubeIcc d, w y * ⟪ξ, HV.1 y⟫_ℝ) +
        ∫ y in unitCubeIcc d, w y * ⟪uV.1 y, HV.1 y⟫_ℝ := by
    rw [← integral_add (integrable_unitCube_weight_mul_inner hw (memLp_const ξ) (Lp.memLp HV.1))
      (integrable_unitCube_weight_mul_inner hw (Lp.memLp uV.1) (Lp.memLp HV.1))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change w y * ⟪ξ + uV.1 y, HV.1 y⟫_ℝ = w y * ⟪(fun _ ↦ ξ) y, HV.1 y⟫_ℝ + w y * ⟪uV.1 y, HV.1 y⟫_ℝ
    rw [inner_add_left, mul_add]
  have hL : cellBilin hw uV HV = ∫ y in unitCubeIcc d, w y * ⟪uV.1 y, HV.1 y⟫_ℝ := rfl
  have hR : cellRhsCLM hw ξ HV = - ∫ y in unitCubeIcc d, w y * ⟪ξ, HV.1 y⟫_ℝ := rfl
  rw [hsplit, ← hL, hLM, hR, add_neg_cancel]

/-- **Quantitative coercivity norm bound on the cell-problem corrector gradient**:
$\|g_\xi\|_{L^2(Q; \mathbb{R}^d)} \le (\beta / \alpha)\,\|\xi\|$. -/
theorem norm_cellCorrectorGrad_le {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) {α β : ℝ} (hα : 0 < α)
    (hbd : ∀ y, α ≤ w y ∧ w y ≤ β) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖cellCorrectorGrad w ξ‖ ≤ (β / α) * ‖ξ‖ := by
  let g := cellCorrectorGrad w ξ
  have hβ : 0 ≤ β := hα.le.trans ((hbd 0).1.trans (hbd 0).2)
  by_cases hg0 : ‖g‖ = 0
  · rw [show ‖cellCorrectorGrad w ξ‖ = 0 from hg0]
    exact mul_nonneg (div_nonneg hβ hα.le) (norm_nonneg ξ)
  · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    have horth := integral_unitCube_cellCorrectorGrad_orthog hw ξ
      (cellCorrectorGrad_mem_periodicGradSubmodule w ξ)
    have hi1 : Integrable (fun y ↦ w y * ⟪ξ, g y⟫_ℝ) (volume.restrict (unitCubeIcc d)) :=
      (integrable_unitCube_weight_mul_inner hw (memLp_const ξ) (Lp.memLp g)).congr
        (ae_of_all _ fun _ ↦ rfl)
    have hi2 : Integrable (fun y ↦ w y * ⟪g y, g y⟫_ℝ) (volume.restrict (unitCubeIcc d)) :=
      (integrable_unitCube_weight_mul_inner hw (Lp.memLp g) (Lp.memLp g)).congr
        (ae_of_all _ fun _ ↦ rfl)
    have hsplit : (∫ y in unitCubeIcc d, w y * ⟪ξ, g y⟫_ℝ) +
        ∫ y in unitCubeIcc d, w y * ⟪g y, g y⟫_ℝ = 0 := by
      rw [← integral_add hi1 hi2]
      refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans horth
      change w y * ⟪ξ, g y⟫_ℝ + w y * ⟪g y, g y⟫_ℝ = w y * ⟪ξ + g y, g y⟫_ℝ
      rw [inner_add_left, mul_add]
    have hsq_eq : ∫ y in unitCubeIcc d, w y * ‖g y‖ ^ 2 =
        - ∫ y in unitCubeIcc d, w y * ⟪ξ, g y⟫_ℝ := by
      have hcongr : ∫ y in unitCubeIcc d, w y * ‖g y‖ ^ 2 =
          ∫ y in unitCubeIcc d, w y * ⟪g y, g y⟫_ℝ :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          change w y * ‖g y‖ ^ 2 = w y * ⟪g y, g y⟫_ℝ; rw [real_inner_self_eq_norm_sq])
      linarith
    have hlow : α * ‖g‖ ^ 2 ≤ ∫ y in unitCubeIcc d, w y * ‖g y‖ ^ 2 := by
      rw [← integral_norm_sq_eq_lp_norm_sq g, ← integral_const_mul]
      exact integral_mono
        (((L2.integrable_inner g g).congr (ae_of_all _ fun y ↦
          real_inner_self_eq_norm_sq (g y))).const_mul α)
        (hi2.congr (ae_of_all _ fun y ↦ by
          change w y * ⟪g y, g y⟫_ℝ = w y * ‖g y‖ ^ 2; rw [real_inner_self_eq_norm_sq]))
        fun y ↦ mul_le_mul_of_nonneg_right (hbd y).1 (sq_nonneg _)
    have hup : - ∫ y in unitCubeIcc d, w y * ⟪ξ, g y⟫_ℝ ≤ β * ‖ξ‖ * ‖g‖ := by
      have h1 : - ∫ y in unitCubeIcc d, w y * ⟪ξ, g y⟫_ℝ ≤
          ∫ y in unitCubeIcc d, ‖w y * ⟪ξ, g y⟫_ℝ‖ :=
        (neg_le_abs _).trans (by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
      let ξLp : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)) :=
        (memLp_const ξ).toLp (fun _ ↦ ξ)
      have hξ_norm : ‖ξLp‖ ≤ ‖ξ‖ := by
        rw [Lp.norm_toLp, eLpNorm_const' (p := (2 : ℝ≥0∞)) ξ two_ne_zero ENNReal.ofNat_ne_top]
        simp
      have h2 : ∫ y in unitCubeIcc d, ‖w y * ⟪ξ, g y⟫_ℝ‖ ≤
          ∫ y in unitCubeIcc d, β * (‖ξLp y‖ * ‖g y‖) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((integrable_unitCube_norm_mul ξLp g).const_mul β) ?_
        filter_upwards [(memLp_const (p := 2) ξ).coeFn_toLp] with y hy
        have hy' : ξLp y = ξ := hy
        change ‖w y * ⟪ξ, g y⟫_ℝ‖ ≤ β * (‖ξLp y‖ * ‖g y‖)
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hα.trans_le (hbd y).1), hy']
        exact mul_le_mul (hbd y).2 (norm_inner_le_norm _ _) (norm_nonneg _) hβ
      calc - ∫ y in unitCubeIcc d, w y * ⟪ξ, g y⟫_ℝ
          ≤ ∫ y in unitCubeIcc d, β * (‖ξLp y‖ * ‖g y‖) := h1.trans h2
        _ = β * ∫ y in unitCubeIcc d, ‖ξLp y‖ * ‖g y‖ := integral_const_mul _ _
        _ ≤ β * (‖ξLp‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_left (integral_unitCube_norm_mul_le ξLp g) hβ
        _ ≤ β * ‖ξ‖ * ‖g‖ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hξ_norm (norm_nonneg _)) hβ
    have hmul : α * ‖g‖ ^ 2 ≤ β * ‖ξ‖ * ‖g‖ := hlow.trans (hsq_eq ▸ hup)
    have hmul' : α * ‖g‖ ≤ β * ‖ξ‖ := by
      have hdiv : α * ‖g‖ * ‖g‖ ≤ (β * ‖ξ‖) * ‖g‖ := by
        linarith [hmul, show α * ‖g‖ ^ 2 = α * ‖g‖ * ‖g‖ by ring]
      exact le_of_mul_le_mul_right hdiv hg_pos
    change ‖g‖ ≤ (β / α) * ‖ξ‖
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith

/-- Uniqueness of the cell-problem corrector gradient in `periodicGradSubmodule d`. -/
theorem eq_cellCorrectorGrad_of_orthog {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d))
    {G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d))}
    (hG : G ∈ periodicGradSubmodule d)
    (horth : ∀ H ∈ periodicGradSubmodule d,
      ∫ y in unitCubeIcc d, w y * ⟪ξ + G y, H y⟫_ℝ = 0) :
    G = cellCorrectorGrad w ξ := by
  let D : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (unitCubeIcc d)) :=
    G - cellCorrectorGrad w ξ
  have hD : D ∈ periodicGradSubmodule d :=
    (periodicGradSubmodule d).sub_mem hG (cellCorrectorGrad_mem_periodicGradSubmodule w ξ)
  have hdiff : ∫ y in unitCubeIcc d, w y * ⟪D y, D y⟫_ℝ = 0 := by
    have hsub : (∫ y in unitCubeIcc d, w y * ⟪ξ + G y, D y⟫_ℝ) -
        ∫ y in unitCubeIcc d, w y * ⟪ξ + cellCorrectorGrad w ξ y, D y⟫_ℝ = 0 :=
      sub_eq_zero.mpr ((horth D hD).trans (integral_unitCube_cellCorrectorGrad_orthog hw ξ hD).symm)
    have h1 : Integrable (fun y ↦ w y * ⟪ξ + G y, D y⟫_ℝ) (volume.restrict (unitCubeIcc d)) :=
      (integrable_unitCube_weight_mul_inner hw ((memLp_const ξ).add (Lp.memLp G))
        (Lp.memLp D)).congr (ae_of_all _ fun _ ↦ rfl)
    have h2 : Integrable (fun y ↦ w y * ⟪ξ + cellCorrectorGrad w ξ y, D y⟫_ℝ)
        (volume.restrict (unitCubeIcc d)) :=
      (integrable_unitCube_weight_mul_inner hw
        ((memLp_const ξ).add (Lp.memLp (cellCorrectorGrad w ξ))) (Lp.memLp D)).congr
        (ae_of_all _ fun _ ↦ rfl)
    rw [← integral_sub h1 h2] at hsub
    refine (integral_congr_ae ?_).symm.trans hsub
    filter_upwards [Lp.coeFn_sub G (cellCorrectorGrad w ξ)] with y hy
    have hy' : D y = G y - cellCorrectorGrad w ξ y := hy
    change w y * ⟪ξ + G y, D y⟫_ℝ - w y * ⟪ξ + cellCorrectorGrad w ξ y, D y⟫_ℝ = w y * ⟪D y, D y⟫_ℝ
    simp only [hy', ← mul_sub, ← inner_sub_left, add_sub_add_left_eq_sub]
  obtain ⟨α, hα, hcoer⟩ := isCoercive_cellBilin hw
  have hle := hcoer ⟨D, hD⟩
  change α * ‖(⟨D, hD⟩ : periodicGradSubmodule d)‖ * ‖(⟨D, hD⟩ : periodicGradSubmodule d)‖ ≤
    ∫ y in unitCubeIcc d, w y * ⟪D y, D y⟫_ℝ at hle
  rw [hdiff] at hle
  have hsq : α * ‖(⟨D, hD⟩ : periodicGradSubmodule d)‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖(⟨D, hD⟩ : periodicGradSubmodule d)‖ = 0 := by
    by_contra hne
    have hpos : 0 < α * ‖(⟨D, hD⟩ : periodicGradSubmodule d)‖ ^ 2 :=
      mul_pos hα (sq_pos_iff.mpr hne)
    linarith [hsq, hpos]
  have hnormD : ‖D‖ = 0 := by simpa [Submodule.norm_coe] using hnorm0
  exact sub_eq_zero.mp (norm_eq_zero.mp hnormD)

/-- The $\mathbb{Z}^d$-periodic corrector flux $p_\xi(x) = w(x - \lfloor x \rfloor)
(\xi + g_\xi(x - \lfloor x \rfloor))$ extending $y \mapsto w(y)(\xi + g_\xi(y))$ periodically
from $[0, 1)^d$ to all of $\mathbb{R}^d$. -/
@[expose] noncomputable def cellFlux (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  unitPeriodicExtend (fun y ↦ w y • (ξ + cellCorrectorGrad w ξ y))

lemma cellFlux_def (w : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    cellFlux w ξ x = unitPeriodicExtend (fun y ↦ w y • (ξ + cellCorrectorGrad w ξ y)) x := rfl

/-- Explicit floor-wrapping formula for `cellFlux` into `unitCubeIco d`. -/
theorem cellFlux_eq_sub_zLatticeVec_floor (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ x : EuclideanSpace ℝ (Fin d)) :
    cellFlux w ξ x =
      (fun y ↦ w y • (ξ + cellCorrectorGrad w ξ y)) (x - zLatticeVec (fun i ↦ ⌊x i⌋)) := by
  rw [cellFlux_def, unitPeriodicExtend_def]
  rfl

/-- `cellFlux w ξ` is $\mathbb{Z}^d$-periodic on $\mathbb{R}^d$. -/
theorem isZPeriodic_cellFlux (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : IsZPeriodic (cellFlux w ξ) :=
  isZPeriodic_unitPeriodicExtend _

/-- On $Q = [0, 1]^d$, `cellFlux w ξ` agrees a.e. with $y \mapsto w(y)(\xi + g_\xi(y))$. -/
theorem cellFlux_ae_eq_unitCube (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    cellFlux w ξ =ᵐ[volume.restrict (unitCubeIcc d)]
      fun y ↦ w y • (ξ + cellCorrectorGrad w ξ y) :=
  unitPeriodicExtend_ae_eq_restrict_unitCubeIcc _

/-- For a coercive $\mathbb{Z}^d$-periodic weight $w$, `cellFlux w ξ` lies in
$L^2(Q; \mathbb{R}^d)$. -/
theorem memLp_cellFlux_unitCube {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d)) :
    MemLp (cellFlux w ξ) 2 (volume.restrict (unitCubeIcc d)) := by
  obtain ⟨_, hmeas, α, β, hα, _, hbd⟩ := hw
  have hsum : MemLp (fun y ↦ ξ + cellCorrectorGrad w ξ y) 2 (volume.restrict (unitCubeIcc d)) :=
    (memLp_const ξ).add (Lp.memLp (cellCorrectorGrad w ξ))
  have hsmul : MemLp (fun y ↦ w y • (ξ + cellCorrectorGrad w ξ y)) 2
      (volume.restrict (unitCubeIcc d)) :=
    hsum.of_le_mul (c := β) (hmeas.smul hsum.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hα.trans_le (hbd y).1)]
        exact mul_le_mul_of_nonneg_right (hbd y).2 (norm_nonneg _))
  exact hsmul.ae_eq (cellFlux_ae_eq_unitCube w ξ).symm

/-- **Global distributional divergence-freeness of `cellFlux` on $\mathbb{R}^d$**:
$\int_{\mathbb{R}^d} \langle p_\xi(x), \nabla \psi(x) \rangle\,\mathrm{d}x = 0$ for every
$\psi \in C_c^\infty(\mathbb{R}^d)$. -/
theorem integral_cellFlux_inner_gradient_eq_zero {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ∫ x, ⟪cellFlux w ξ x, ∇ ψ x⟫_ℝ = 0 := by
  have hp_per : IsZPeriodic (cellFlux w ξ) := isZPeriodic_cellFlux w ξ
  have hp_int : IntegrableOn (cellFlux w ξ) (unitCubeIcc d) volume :=
    (memLp_cellFlux_unitCube hw ξ).integrable one_le_two
  have hp_loc : LocallyIntegrable (cellFlux w ξ) volume :=
    hp_per.locallyIntegrable_of_integrableOn_unitCube hp_int
  have hgrad_cont := (hψ.of_le (by simp)).continuous_gradient one_ne_zero
  have hPcd : ContDiff ℝ ∞ (periodize (∇ ψ)) :=
    contDiff_periodize hsupp.gradient ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
        (hψ.fderiv_right (by simp)))
  have hfold : ∫ x, ⟪cellFlux w ξ x, ∇ ψ x⟫_ℝ =
      ∫ y in unitCubeIcc d, ⟪cellFlux w ξ y, periodize (∇ ψ) y⟫_ℝ := by
    have hcoord : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪x, y⟫_ℝ = ∑ i : Fin d, y i * x i :=
      fun x y ↦ by simp [PiLp.inner_apply]
    simp_rw [hcoord]
    have hi_glob : ∀ i : Fin d, Integrable (fun x ↦ ∇ ψ x i * cellFlux w ξ x i) volume :=
      fun i ↦ by
        have hc : Continuous (fun x ↦ ∇ ψ x i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hgrad_cont
        have hs : HasCompactSupport (fun x ↦ ∇ ψ x i) :=
          HasCompactSupport.of_support_subset_isCompact hsupp.gradient.isCompact fun x hx ↦
            subset_tsupport (∇ ψ) fun h0 ↦ hx (by simp [h0])
        obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
        refine (integrableOn_iff_integrable_of_support_subset
          (s := tsupport (fun x ↦ ∇ ψ x i)) fun x hx ↦ by
            by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp ?_
        have hpi : IntegrableOn (fun x ↦ cellFlux w ξ x i)
            (tsupport (fun x ↦ ∇ ψ x i)) volume :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
            (hp_loc.integrableOn_isCompact hs.isCompact)
        exact Integrable.mono' (hpi.norm.const_mul C) (hc.aestronglyMeasurable.mul
          hpi.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
    have hi_cube : ∀ i : Fin d,
        IntegrableOn (fun y ↦ periodize (∇ ψ) y i * cellFlux w ξ y i) (unitCubeIcc d) volume :=
      fun i ↦ by
        have hc : Continuous (fun y ↦ periodize (∇ ψ) y i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hPcd.continuous
        obtain ⟨C, hC⟩ := (isCompact_unitCubeIcc d).exists_bound_of_continuousOn hc.continuousOn
        have hpi : IntegrableOn (fun y ↦ cellFlux w ξ y i) (unitCubeIcc d) volume :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hp_int
        exact hpi.bdd_mul hc.aestronglyMeasurable (ae_restrict_of_forall_mem
          (measurableSet_unitCubeIcc d) fun y hy ↦ by simpa [Real.norm_eq_abs] using hC y hy)
    rw [integral_finsetSum _ fun i _ ↦ hi_glob i, integral_finsetSum _ fun i _ ↦ hi_cube i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : Continuous (fun x ↦ ∇ ψ x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hgrad_cont
    have hs : HasCompactSupport (fun x ↦ ∇ ψ x i) :=
      HasCompactSupport.of_support_subset_isCompact hsupp.gradient.isCompact fun x hx ↦
        subset_tsupport (∇ ψ) fun h0 ↦ hx (by simp [h0])
    have hfi : ∫ x, (fun y ↦ ∇ ψ y i) x * (fun y ↦ cellFlux w ξ y i) x =
        ∫ y in unitCubeIcc d, periodize (fun z ↦ ∇ ψ z i) y * (fun z ↦ cellFlux w ξ z i) y :=
      (integral_unitCube_periodize_mul_eq_integral hs hc
        (hp_per.comp (fun v ↦ v i)) ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hp_int)).symm
    rw [hfi]
    refine setIntegral_congr_fun (measurableSet_unitCubeIcc d) fun y hy ↦ ?_
    obtain ⟨S, hzero, hsum⟩ := exists_finset_periodize_eq_sum hsupp.gradient
      (isCompact_unitCubeIcc d).isBounded
    have hsum_i : periodize (fun x ↦ ∇ ψ x i) y = ∑ k ∈ S, ∇ ψ (y + zLatticeVec k) i := by
      rw [periodize_def]
      exact tsum_eq_sum fun k hk ↦ by
        change ∇ ψ (y + zLatticeVec k) i = 0; rw [hzero y hy k hk]; rfl
    rw [hsum_i, hsum y hy]; simp [Finset.sum_apply]
  rw [hfold, ← gradient_periodize (hψ.of_le (by simp)) hsupp]
  have hPψ_cd : ContDiff ℝ ∞ (periodize ψ) := contDiff_periodize hsupp hψ
  let HPψ := (memLp_gradient_unitCube (hPψ_cd.of_le (by simp))).toLp (∇ (periodize ψ))
  have hae : (fun y ↦ ⟪cellFlux w ξ y, ∇ (periodize ψ) y⟫_ℝ) =ᵐ[volume.restrict (unitCubeIcc d)]
      fun y ↦ w y * ⟪ξ + cellCorrectorGrad w ξ y, HPψ y⟫_ℝ := by
    filter_upwards [cellFlux_ae_eq_unitCube w ξ,
      (memLp_gradient_unitCube (hPψ_cd.of_le (by simp))).coeFn_toLp] with y hyf hyh
    have hyf' : cellFlux w ξ y = w y • (ξ + cellCorrectorGrad w ξ y) := hyf
    have hyh' : HPψ y = ∇ (periodize ψ) y := hyh
    change ⟪cellFlux w ξ y, ∇ (periodize ψ) y⟫_ℝ = w y * ⟪ξ + cellCorrectorGrad w ξ y, HPψ y⟫_ℝ
    rw [hyf', ← hyh', inner_smul_left, RCLike.conj_to_real]
  rw [integral_congr_ae hae]
  exact integral_unitCube_cellCorrectorGrad_orthog hw ξ
    (toLp_gradient_mem_periodicGradSubmodule hPψ_cd (isZPeriodic_periodize ψ) _)

end CellProblemAndFlux

end PaperLib.PeriodicHomogenization
