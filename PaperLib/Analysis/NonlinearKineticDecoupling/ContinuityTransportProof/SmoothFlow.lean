module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.FriedrichsLp

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.InitialCondition
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Smooth Characteristic Flows and Classical Solutions of the Continuity Equation

Constructs exact smooth compactly supported solutions $u \in C^\infty(\mathbb{R} \times
\mathbb{R}^d)$ of the linear continuity equation $\partial_t u + \mathrm{div}_x(B u) = 0$ on
$[0, T] \times \mathbb{R}^d$ for smooth compactly supported velocity fields
$B \in C_c^\infty(\mathbb{R} \times \mathbb{R}^d; \mathbb{R}^d)$ and initial data
$u_0 \in C_c^\infty(\mathbb{R}^d)$.

Autonomizing $B$ as $V(t, x) = (1, B(t, x))$ yields a globally Lipschitz $C^\infty$ vector field
whose global flow $\Gamma$ (`ODE.globalSolution`) generates smooth forward and backward spatial
characteristics $\Phi(t, y)$ and $\Psi(t, x)$. Defining
$u(t, x) = u_0(\Psi(t, x)) \exp(-\int_0^t \mathrm{div}_x B(s, X(t, x, s))\, ds)$ along backward
characteristics avoids Jacobian determinant differentiation: differentiating along forward
characteristics directly yields the pointwise PDE
$\partial_t u + \langle B, \nabla_x u \rangle + (\mathrm{div}_x B) u = 0$, the weak
distributional formulation, and uniform $L^q$ Grönwall bounds for every $1 \le q \le \infty$.

## Main declarations

- `MeasureTheory.ContinuityTransportProof.exists_smooth_continuity_solution`: existence of a
  smooth compactly supported classical and weak solution $u$ of
  $\partial_t u + \mathrm{div}_x(B u) = 0$ with initial datum $u(0) = u_0$ and uniform $L^q$
  exponential bounds for all $1 \le q \le \infty$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Topology

namespace MeasureTheory.ContinuityTransportProof

section FlowHelpers

private lemma exists_lipschitzWith_of_contDiff_hasCompactSupport {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  have hfc : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hcs : HasCompactSupport (fderiv ℝ f) := hf_cs.fderiv ℝ
  obtain ⟨C, hC⟩ := hfc.bounded_above_of_compact_support hcs
  refine ⟨Real.toNNReal C, lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero)
    fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
  exact (hC x).trans (le_max_left C 0)

private lemma exists_norm_bound_of_continuous_hasCompactSupport {E F : Type*}
    [TopologicalSpace E] [NormedAddCommGroup F]
    {f : E → F} (hf : Continuous f) (hf_cs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hf_cs
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

private lemma autonomized_lipschitzWith {d : ℕ}
    {B : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry B))
    (hB_cs : HasCompactSupport (Function.uncurry B)) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ((1 : ℝ), B p.1 p.2)) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiff_hasCompactSupport
    (hB_cd.of_le (by simp)) hB_cs
  refine ⟨K, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact hK.dist_le_mul p q

private lemma globalSolution_autonomized_fst {d : ℕ}
    {B : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hV_lip : LipschitzWith K (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ((1 : ℝ), B p.1 p.2)))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (ODE.globalSolution (fun q ↦ ((1 : ℝ), B q.1 q.2)) hV_lip p τ).1 = p.1 + τ := by
  have hsol := ODE.globalSolution_eq_integral
    (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ((1 : ℝ), B q.1 q.2)) hV_lip p τ
  have hfst := congrArg Prod.fst hsol
  have hcont : Continuous fun s : ℝ ↦
      ((1 : ℝ), B (ODE.globalSolution (fun q ↦ ((1 : ℝ), B q.1 q.2)) hV_lip p s).1
        (ODE.globalSolution (fun q ↦ ((1 : ℝ), B q.1 q.2)) hV_lip p s).2) :=
    hV_lip.continuous.comp (ODE.continuous_globalSolution_apply _ hV_lip p)
  have hint := ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))
    (hcont.intervalIntegrable (μ := (volume : Measure ℝ)) 0 τ)
  rw [ContinuousLinearMap.coe_fst'] at hint
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hint
  rw [Prod.fst_add, ← hint] at hfst
  exact hfst

private lemma spatialDiv_contDiff {d : ℕ}
    {B : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry B)) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, fderiv ℝ (B p.1) p.2 (EuclideanSpace.single i 1) i) := by
  refine ContDiff.sum fun i _ ↦ ?_
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry B)) :=
    hB_cd.fderiv_right (by simp)
  have happ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (Function.uncurry B) p (0, EuclideanSpace.single i 1)) :=
    hfd.clm_apply contDiff_const
  have hproj : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i)
          (fderiv ℝ (Function.uncurry B) p (0, EuclideanSpace.single i 1))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp happ
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i)
          (fderiv ℝ (Function.uncurry B) p (0, EuclideanSpace.single i 1))) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (B p.1) p.2 (EuclideanSpace.single i 1) i := funext fun p ↦ by
    have hdiff : HasFDerivAt (Function.uncurry B) (fderiv ℝ (Function.uncurry B) p) p :=
      (hB_cd.differentiable (by simp) p).hasFDerivAt
    have hslice := hdiff.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
    have hslice' : HasFDerivAt (B p.1)
        ((fderiv ℝ (Function.uncurry B) p).comp
          ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) p.2 := by
      simpa [Function.comp_def] using hslice
    simpa [EuclideanSpace.coe_proj] using
      (congrArg (fun L ↦ L (EuclideanSpace.single i 1) i) hslice'.fderiv).symm
  rwa [heq] at hproj

end FlowHelpers

section ClassicalCalculusHelpers

private lemma fderiv_spacetime_apply {d : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (q : ℝ × EuclideanSpace ℝ (Fin d))
    (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ f q (c, w) =
      c * deriv (fun t ↦ f (t, q.2)) q.1 + fderiv ℝ (fun x ↦ f (q.1, x)) q.2 w := by
  have hd := (hf.differentiable one_ne_zero q).hasFDerivAt
  have h1 : deriv (fun t ↦ f (t, q.2)) q.1 = fderiv ℝ f q (1, 0) :=
    (hd.comp_hasDerivAt q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have h2 : fderiv ℝ (fun x ↦ f (q.1, x)) q.2 w = fderiv ℝ f q (0, w) := by
    have hfx := hd.comp q.2
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))
    simpa [Function.comp_def] using congrArg (fun L ↦ L w) hfx.fderiv
  have hdecomp : (c, w) = c • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) + (0, w) := by
    ext <;> simp
  rw [h1, h2, hdecomp, map_add, map_smul, smul_eq_mul]

private lemma sum_coord_fderiv_eq_fderiv_apply {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (_hg : DifferentiableAt ℝ g x) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, v i * fderiv ℝ g x (EuclideanSpace.single i 1) = fderiv ℝ g x v := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma integral_spatial_div_mul_eq_zero {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : ContDiff ℝ 1 b)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) (hg_cs : HasCompactSupport g) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        (fderiv ℝ g x (b x) +
          (∑ i : Fin d, fderiv ℝ b x (EuclideanSpace.single i 1) i) * g x) = 0 := by
  have hprod_cd : ∀ i : Fin d,
      ContDiff ℝ 1 (fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) i (b x)) * g x) :=
    fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb).mul hg
  have hprod_cs : ∀ i : Fin d, HasCompactSupport (fun x ↦ b x i * g x) := fun i ↦
    hg_cs.mul_left
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ g x (b x) +
        (∑ i : Fin d, fderiv ℝ b x (EuclideanSpace.single i 1) i) * g x =
      ∑ i : Fin d, fderiv ℝ (fun z ↦ b z i * g z) x (EuclideanSpace.single i 1) := fun x ↦ by
    have hterm : ∀ i : Fin d,
        fderiv ℝ (fun z ↦ b z i * g z) x (EuclideanSpace.single i 1) =
          fderiv ℝ b x (EuclideanSpace.single i 1) i * g x +
            b x i * fderiv ℝ g x (EuclideanSpace.single i 1) := fun i ↦ by
      have hbi : HasFDerivAt (fun z ↦ b z i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ b x)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
          (hb.differentiable one_ne_zero x).hasFDerivAt
      have hgx : HasFDerivAt g (fderiv ℝ g x) x := (hg.differentiable one_ne_zero x).hasFDerivAt
      have hmul : HasFDerivAt (fun z ↦ b z i * g z)
          (b x i • fderiv ℝ g x +
            g x • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ b x))) x :=
        hbi.mul hgx
      have happ := congrArg (fun L ↦ L (EuclideanSpace.single i 1)) hmul.fderiv
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
        smul_eq_mul] at happ
      rw [happ]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_coord_fderiv_eq_fderiv_apply (hg.differentiable one_ne_zero x) (b x), add_comm]
  simp_rw [hpt]
  have hint : ∀ i : Fin d,
      Integrable (fun x ↦ fderiv ℝ (fun z ↦ b z i * g z) x (EuclideanSpace.single i 1)) volume :=
    fun i ↦ TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hprod_cd i) (hprod_cs i) _
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  exact Finset.sum_eq_zero fun i _ ↦
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hprod_cd i) (hprod_cs i) _

private lemma smooth_weak_continuity_of_pointwise_pde {d : ℕ} {T : ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry B))
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u))
    (hpde : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      deriv (fun s ↦ u s x) t + fderiv ℝ (u t) x (B t x) +
        (∑ i : Fin d, fderiv ℝ (B t) x (EuclideanSpace.single i 1) i) * u t x = 0)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2))
      (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2))) = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu_cd.of_le (by simp)
  have hB1 : ContDiff ℝ 1 (Function.uncurry B) := hB_cd.of_le (by simp)
  have hhaar : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hzero_fderiv : ∀ {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 1 g →
      ∀ v : ℝ × EuclideanSpace ℝ (Fin d),
        IntegrableOn (fun q ↦ fderiv ℝ (fun p ↦ g p * φ p) q v)
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
          ∫ q in Set.Ioo 0 T ×ˢ Set.univ, fderiv ℝ (fun p ↦ g p * φ p) q v = 0 := by
    intro g hg v
    have hcd : ContDiff ℝ 1 (fun p ↦ g p * φ p) := hg.mul hφ1
    have hcs : HasCompactSupport (fun p ↦ g p * φ p) := hφ.hasCompactSupport.mul_left
    refine ⟨(TauCeti.integrable_fderiv_apply_of_hasCompactSupport hcd hcs v).integrableOn, ?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ by
      have hnt : q ∉ tsupport (fun p ↦ g p * φ p) := fun hm ↦
        hq (hφ.tsupport_subset (tsupport_mul_subset_right hm))
      rw [fderiv_of_notMem_tsupport ℝ hnt, zero_apply]]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hcd hcs v
  have hpt : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
      u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2) =
      fderiv ℝ (fun p ↦ Function.uncurry u p * φ p) q (1, 0) +
        ∑ i : Fin d,
          fderiv ℝ (fun p ↦ (Function.uncurry u p * Function.uncurry B p i) * φ p) q
            (0, EuclideanSpace.single i 1) := fun q ↦ by
    have htime : fderiv ℝ (fun p ↦ Function.uncurry u p * φ p) q (1, 0) =
        deriv (fun s ↦ u s q.2) q.1 * φ q + u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 := by
      have hmul : HasFDerivAt (fun p ↦ Function.uncurry u p * φ p)
          (Function.uncurry u q • fderiv ℝ φ q + φ q • fderiv ℝ (Function.uncurry u) q) q :=
        (hu1.differentiable one_ne_zero q).hasFDerivAt.mul
          (hφ1.differentiable one_ne_zero q).hasFDerivAt
      have happ := congrArg (fun L ↦ L ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) hmul.fderiv
      have hu_t := fderiv_spacetime_apply hu1 q 1 0
      have hφ_t := fderiv_spacetime_apply hφ1 q 1 0
      simp only [one_mul, map_zero, add_zero] at hu_t hφ_t
      simp only [add_apply, smul_apply, smul_eq_mul] at happ
      rw [happ, hu_t, hφ_t]
      change u q.1 q.2 * deriv (fun t ↦ φ (t, q.2)) q.1 + φ q * deriv (fun t ↦ u t q.2) q.1 =
        deriv (fun s ↦ u s q.2) q.1 * φ q + u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1
      ring
    have hspace : ∀ i : Fin d,
        fderiv ℝ (fun p ↦ (Function.uncurry u p * Function.uncurry B p i) * φ p) q
            (0, EuclideanSpace.single i 1) =
          (fderiv ℝ (u q.1) q.2 (EuclideanSpace.single i 1) * B q.1 q.2 i +
            u q.1 q.2 * fderiv ℝ (B q.1) q.2 (EuclideanSpace.single i 1) i) * φ q +
          (u q.1 q.2 * B q.1 q.2 i) *
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single i 1) := fun i ↦ by
      have hBi : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          EuclideanSpace.proj (𝕜 := ℝ) i (Function.uncurry B p)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB1
      have huBi : ContDiff ℝ 1 (fun p ↦ Function.uncurry u p * Function.uncurry B p i) :=
        hu1.mul hBi
      have hmul : HasFDerivAt (fun p ↦ (Function.uncurry u p * Function.uncurry B p i) * φ p)
          ((Function.uncurry u q * Function.uncurry B q i) • fderiv ℝ φ q +
            φ q • fderiv ℝ (fun p ↦ Function.uncurry u p * Function.uncurry B p i) q) q :=
        (huBi.differentiable one_ne_zero q).hasFDerivAt.mul
          (hφ1.differentiable one_ne_zero q).hasFDerivAt
      have happ := congrArg (fun L ↦ L ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) hmul.fderiv
      have hφ_x := fderiv_spacetime_apply hφ1 q 0 (EuclideanSpace.single i 1)
      have huBi_x := fderiv_spacetime_apply huBi q 0 (EuclideanSpace.single i 1)
      simp only [zero_mul, zero_add] at hφ_x huBi_x
      have hprod_x : fderiv ℝ (fun x ↦ u q.1 x * B q.1 x i) q.2 (EuclideanSpace.single i 1) =
          fderiv ℝ (u q.1) q.2 (EuclideanSpace.single i 1) * B q.1 q.2 i +
            u q.1 q.2 * fderiv ℝ (B q.1) q.2 (EuclideanSpace.single i 1) i := by
        have hu_s : HasFDerivAt (u q.1) (fderiv ℝ (u q.1) q.2) q.2 :=
          ((hu1.comp (contDiff_const.prodMk contDiff_id)).differentiable
            one_ne_zero q.2).hasFDerivAt
        have hB_s : HasFDerivAt (fun x ↦ B q.1 x i)
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (B q.1) q.2)) q.2 :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q.2
            ((hB1.comp (contDiff_const.prodMk contDiff_id)).differentiable
              one_ne_zero q.2).hasFDerivAt
        have hmul_s : HasFDerivAt (fun x ↦ u q.1 x * B q.1 x i)
            (u q.1 q.2 • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (B q.1) q.2)) +
              B q.1 q.2 i • fderiv ℝ (u q.1) q.2) q.2 :=
          hu_s.mul hB_s
        have hp := congrArg (fun L ↦ L (EuclideanSpace.single i 1)) hmul_s.fderiv
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
          smul_eq_mul] at hp
        rw [hp]; ring
      simp only [add_apply, smul_apply, smul_eq_mul] at happ
      change (fderiv ℝ (fun p ↦ Function.uncurry u p * Function.uncurry B p i * φ p) q)
          (0, EuclideanSpace.single i 1) =
        Function.uncurry u q * Function.uncurry B q i *
            (fderiv ℝ φ q) (0, EuclideanSpace.single i 1) +
          φ q * (fderiv ℝ (fun p ↦ Function.uncurry u p * Function.uncurry B p i) q)
            (0, EuclideanSpace.single i 1) at happ
      rw [happ, huBi_x, hφ_x]
      change Function.uncurry u q * Function.uncurry B q i *
          (fderiv ℝ (fun x ↦ φ (q.1, x)) q.2) (EuclideanSpace.single i 1) +
        φ q * (fderiv ℝ (fun x ↦ u q.1 x * B q.1 x i) q.2) (EuclideanSpace.single i 1) = _
      rw [hprod_x]
      change u q.1 q.2 * B q.1 q.2 i *
          (fderiv ℝ (fun x ↦ φ (q.1, x)) q.2) (EuclideanSpace.single i 1) +
        φ q * ((fderiv ℝ (u q.1) q.2) (EuclideanSpace.single i 1) * B q.1 q.2 i +
          u q.1 q.2 * ((fderiv ℝ (B q.1) q.2) (EuclideanSpace.single i 1)) i) = _
      ring
    have hsum_u : ∑ i : Fin d, B q.1 q.2 i * fderiv ℝ (u q.1) q.2 (EuclideanSpace.single i 1) =
        fderiv ℝ (u q.1) q.2 (B q.1 q.2) :=
      sum_coord_fderiv_eq_fderiv_apply
        ((hu1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero q.2) (B q.1 q.2)
    have hsum_φ : ∑ i : Fin d,
        (u q.1 q.2 * B q.1 q.2 i) *
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single i 1) =
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2) := by
      have hdiff_φ : DifferentiableAt ℝ (fun x ↦ φ (q.1, x)) q.2 := by
        have hcomp : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (q.1, x)) :=
          hφ1.comp ((contDiff_const (c := q.1)).prodMk contDiff_id)
        exact hcomp.differentiable one_ne_zero q.2
      have h := sum_coord_fderiv_eq_fderiv_apply hdiff_φ (u q.1 q.2 • B q.1 q.2)
      simpa [PiLp.smul_apply, smul_eq_mul] using h
    rw [htime]
    simp_rw [hspace, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_φ]
    have hcomm : ∑ i : Fin d, fderiv ℝ (u q.1) q.2 (EuclideanSpace.single i 1) * B q.1 q.2 i =
        fderiv ℝ (u q.1) q.2 (B q.1 q.2) := by
      rw [← hsum_u]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]
    have hp := hpde q.1 q.2
    linear_combination -φ q * hp
  simp_rw [hpt]
  have h1 := hzero_fderiv hu1 (1, 0)
  have h2 : ∀ i : Fin d,
      IntegrableOn (fun q ↦ fderiv ℝ (fun p ↦ (Function.uncurry u p * Function.uncurry B p i) * φ p)
          q (0, EuclideanSpace.single i 1)) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          fderiv ℝ (fun p ↦ (Function.uncurry u p * Function.uncurry B p i) * φ p) q
            (0, EuclideanSpace.single i 1) = 0 := fun i ↦
    hzero_fderiv (hu1.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB1))
      (0, EuclideanSpace.single i 1)
  have hsum_int : IntegrableOn (fun q ↦ ∑ i : Fin d,
      fderiv ℝ (fun p ↦ (Function.uncurry u p * Function.uncurry B p i) * φ p) q
        (0, EuclideanSpace.single i 1)) (Set.Ioo 0 T ×ˢ Set.univ) volume :=
    integrable_finsetSum Finset.univ (fun i _ ↦ (h2 i).1)
  refine ⟨h1.1.add hsum_int, ?_⟩
  rw [integral_add h1.1 hsum_int, h1.2, zero_add,
    integral_finsetSum Finset.univ (fun i _ ↦ (h2 i).1)]
  exact Finset.sum_eq_zero fun i _ ↦ (h2 i).2

end ClassicalCalculusHelpers

section LpEnergyHelpers

private lemma integral_gronwall_continuous_le {T : ℝ} (hT : 0 < T)
    {y k : ℝ → ℝ} {c : ℝ}
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hk_int : IntegrableOn k (Set.Ioo 0 T) volume)
    (hk_nn : ∀ t ∈ Set.Ioo 0 T, 0 ≤ k t)
    (hgron : ∀ t ∈ Set.Icc 0 T, y t ≤ c + ∫ s in Set.Ioo 0 t, k s * y s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    y t ≤ c * Real.exp (∫ s in Set.Ioo 0 t, k s) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  have hky_int : IntegrableOn (fun s ↦ k s * y s) (Set.Ioo 0 T) volume := by
    refine (hk_int.norm.const_mul (max B 0)).mono'
      (hk_int.aestronglyMeasurable.mul
        ((hy_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul, mul_comm (max B 0)]
    exact mul_le_mul_of_nonneg_left
      ((hB s (Set.Ioo_subset_Icc_self hs)).trans (le_max_left B 0)) (norm_nonneg _)
  have hk_ii : IntervalIntegrable k volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hk_int
  have hky_ii : IntervalIntegrable (fun s ↦ k s * y s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hky_int
  set H : ℝ → ℝ := fun r ↦ c + ∫ s in (0 : ℝ)..r, k s * y s
  set K : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, k s
  set G : ℝ → ℝ := fun r ↦ H r * Real.exp (-K r)
  set V : ℝ → ℝ := fun s ↦ k s * (y s - H s) * Real.exp (-K s)
  have hH_eq : ∀ r ∈ Set.Icc 0 T, H r = c + ∫ s in Set.Ioo 0 r, k s * y s := fun r hr ↦ by
    simp only [H, intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo]
  have hK_eq : ∀ r ∈ Set.Icc 0 T, K r = ∫ s in Set.Ioo 0 r, k s := fun r hr ↦ by
    simp only [K, intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo]
  have ht_mem : t ∈ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT.le]; exact ht
  have hk_t : IntervalIntegrable k volume 0 t :=
    hk_ii.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht_mem)
  have hky_t : IntervalIntegrable (fun s ↦ k s * y s) volume 0 t :=
    hky_ii.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht_mem)
  have hH_ac : AbsolutelyContinuousOnInterval H 0 t :=
    ((contDiff_const (c := c)).contDiffOn.absolutelyContinuousOnInterval).add
      (hky_t.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc)
  have hK_ac : AbsolutelyContinuousOnInterval K 0 t :=
    hk_t.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc
  have hφ_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * Real.exp (-p.2)) :=
    contDiff_fst.mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have hG_ac : AbsolutelyContinuousOnInterval G 0 t :=
    (AbsolutelyContinuousOnInterval.prodMk hH_ac hK_ac).comp_of_contDiffAt
      (fun _ _ ↦ hφ_cd.contDiffAt)
  have hder : ∀ᵐ s, s ∈ Set.uIoc 0 t → HasDerivAt G (V s) s := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hky_t,
      IntervalIntegrable.ae_hasDerivAt_integral hk_t] with s hsH hsK hmem
    have hmem' : s ∈ Set.uIcc 0 t := Set.uIoc_subset_uIcc hmem
    have hdH : HasDerivAt H (k s * y s) s := (hsH hmem' 0 Set.left_mem_uIcc).const_add c
    have hdK : HasDerivAt K (k s) s := hsK hmem' 0 Set.left_mem_uIcc
    have hdE : HasDerivAt (fun r ↦ Real.exp (-K r)) (Real.exp (-K s) * (-k s)) s :=
      hdK.neg.exp
    convert hdH.mul hdE using 1; dsimp only [V]; ring
  have hftc := hG_ac.integral_eq_sub_of_ae_hasDerivAt hder
  have hG0 : G 0 = c := by simp [G, H, K]
  have hint_le : ∫ s in (0 : ℝ)..t, V s ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_T : s ∈ Set.Ioo 0 T := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have hyH : y s - H s ≤ 0 := by
      rw [hH_eq s (Set.Ioo_subset_Icc_self hs_T)]
      linarith [hgron s (Set.Ioo_subset_Icc_self hs_T)]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hk_nn s hs_T) hyH) (Real.exp_pos _).le
  have hGt : G t ≤ c := by linarith [hftc, hG0, hint_le]
  have hHt : H t ≤ c * Real.exp (K t) := by
    have h1 := mul_le_mul_of_nonneg_right hGt (Real.exp_pos (K t)).le
    have h2 : G t * Real.exp (K t) = H t := by
      simp only [G, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  rw [hH_eq t ht, hK_eq t ht] at hHt
  linarith [hgron t ht]

private lemma rpow_smooth_balance {d : ℕ} {T : ℝ} (hT : 0 < T)
    {B : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry B))
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u))
    {R : ℝ} (hR : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R → u t x = 0)
    (hpde : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      deriv (fun s ↦ u s x) t + fderiv ℝ (u t) x (B t x) +
        (∑ i : Fin d, fderiv ℝ (B t) x (EuclideanSpace.single i 1) i) * u t x = 0)
    {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ x : EuclideanSpace ℝ (Fin d), |u t x| ^ p =
      (∫ x : EuclideanSpace ℝ (Fin d), |u 0 x| ^ p) +
        (1 - p) * ∫ s in Set.Ioo 0 t,
          ∫ x : EuclideanSpace ℝ (Fin d),
            (∑ i : Fin d, fderiv ℝ (B s) x (EuclideanSpace.single i 1) i) * |u s x| ^ p := by
  set divB : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    ∑ i : Fin d, fderiv ℝ (B s) x (EuclideanSpace.single i 1) i
  have hdiv_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry divB) := spatialDiv_contDiff hB_cd
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu_cd.of_le (by simp)
  have hB1 : ContDiff ℝ 1 (Function.uncurry B) := hB_cd.of_le (by simp)
  have hK_cpt : IsCompact (Set.Icc 0 T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨Mu, hMu⟩ := hK_cpt.exists_bound_of_continuousOn hu_cd.continuous.continuousOn
  obtain ⟨Md, hMd⟩ := hK_cpt.exists_bound_of_continuousOn hdiv_cd.continuous.continuousOn
  set M₀ : ℝ := max Mu 0
  set M₁ : ℝ := max Md 0
  have hMu_le : ∀ s ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), |u s x| ≤ M₀ := by
    intro s hs x
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact (hMu (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)
    · rw [hR s hs x hx, abs_zero]; exact le_max_right _ _
  have hMd_le : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      |divB s x| ≤ M₁ := fun s hs x hx ↦ (hMd (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)
  -- Regularized smooth renormalizers `η_δ(r) = (r^2 + δ^2)^(p/2) - δ^p` for `δ > 0`.
  set η : ℕ → ℝ → ℝ := fun n r ↦
    (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2) - (((n : ℝ) + 1)⁻¹) ^ p
  have hδ_pos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n ↦ by positivity
  have hδ_le : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hη_zero : ∀ n : ℕ, η n 0 = 0 := fun n ↦ by
    simp only [η, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [← Real.rpow_natCast (((n : ℝ) + 1)⁻¹) 2, ← Real.rpow_mul (hδ_pos n).le]
    have h2p : ((2 : ℕ) : ℝ) * (p / 2) = p := by norm_num; ring
    rw [h2p, sub_self]
  have hη_deriv : ∀ (n : ℕ) (r : ℝ),
      HasDerivAt (η n) (p * r * (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2 - 1)) r := fun n r ↦ by
    have hpos : 0 < r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2 := by positivity
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (((n : ℝ) + 1)⁻¹ ^ 2)
    have h2 : HasDerivAt (fun z : ℝ ↦
          (z ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2) - (((n : ℝ) + 1)⁻¹) ^ p)
        ((2 * r) * (p / 2) * (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2 - 1)) r :=
      (h1.rpow_const (p := p / 2) (Or.inl hpos.ne')).sub_const ((((n : ℝ) + 1)⁻¹) ^ p)
    exact h2.congr_deriv (by ring)
  have hη_cd : ∀ n : ℕ, ContDiff ℝ 1 (η n) := fun n ↦ by
    have hbase : ContDiff ℝ 1 (fun r : ℝ ↦ r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) :=
      (contDiff_id.pow 2).add contDiff_const
    exact (hbase.rpow_const_of_ne fun r ↦ (by positivity : (0 : ℝ) < _).ne').sub contDiff_const
  have hdη_cont : ∀ n : ℕ, Continuous (deriv (η n)) := fun n ↦ by
    have heq : deriv (η n) = fun r ↦ p * r * (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2 - 1) :=
      funext fun r ↦ (hη_deriv n r).deriv
    rw [heq]
    exact (continuous_const.mul continuous_id).mul
      (((continuous_pow 2).add continuous_const).rpow_const fun r ↦
        Or.inl (by positivity : (0 : ℝ) < r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2).ne')
  -- For each `n`, prove the exact regularized identity on `[0, t]`.
  have hreg_eq : ∀ n : ℕ,
      (∫ x : EuclideanSpace ℝ (Fin d), η n (u t x)) -
        (∫ x : EuclideanSpace ℝ (Fin d), η n (u 0 x)) =
      ∫ s in Set.Ioo 0 t, ∫ x : EuclideanSpace ℝ (Fin d),
        divB s x * (η n (u s x) - u s x * deriv (η n) (u s x)) := fun n ↦ by
    set Y : ℝ → ℝ := fun s ↦ ∫ x : EuclideanSpace ℝ (Fin d), η n (u s x)
    set g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
      deriv (η n) (u s x) * deriv (fun r ↦ u r x) s
    have hηu_cd : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ η n (u p.1 p.2)) :=
      (hη_cd n).comp hu1
    have hηu_supp : ∀ s ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
        x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R → η n (u s x) = 0 := fun s hs x hx ↦ by
      rw [hR s hs x hx, hη_zero n]
    have hηu_cs : ∀ s ∈ Set.Icc 0 T, HasCompactSupport (fun x ↦ η n (u s x)) := fun s hs ↦
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
        by_contra hnot; exact hx (hηu_supp s hs x hnot)
    have hY_eq_ball : ∀ s ∈ Set.Icc 0 T,
        Y s = ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, η n (u s x) := fun s hs ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hηu_supp s hs x hx).symm
    have hdu_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun r ↦ u r p.2) p.1) := by
      have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun r ↦ u r p.2) p.1) =
          fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0) := funext fun p ↦ by
        have h := fderiv_spacetime_apply hu1 p 1 0
        simp only [one_mul, map_zero, add_zero] at h
        exact h.symm
      rw [heq]
      exact (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hg_cont : Continuous (Function.uncurry g) :=
      ((hdη_cont n).comp hu_cd.continuous).mul hdu_cont
    have hg_zero : ∀ s ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
        x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R → g s x = 0 := fun s hs x hx ↦ by
      have hev : (fun r ↦ u r x) =ᶠ[nhds s] 0 := Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds hs) fun r hr ↦ hR r (Set.Ioo_subset_Icc_self hr) x hx
      have hd0 : deriv (fun r ↦ u r x) s = 0 := by rw [hev.deriv_eq]; simp
      simp [g, hd0]
    have hY_deriv : ∀ s ∈ Set.Ioo 0 T,
        HasDerivAt Y (∫ x : EuclideanSpace ℝ (Fin d), g s x) s := fun s hs ↦ by
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo s hs
      obtain ⟨Mg, hMg⟩ := hK_cpt.exists_bound_of_continuousOn hg_cont.continuousOn
      have hdiff_ball : HasDerivAt
          (fun r ↦ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, η n (u r x))
          (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, g s x) s := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun r x ↦ η n (u r x)) (F' := g) (bound := fun _ ↦ max Mg 0)
          (s := ball s ε) (μ := volume.restrict (closedBall 0 R))
          (ball_mem_nhds s hε_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
        · exact Eventually.of_forall fun r ↦
            (hηu_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · exact (hηu_cd.continuous.comp
            (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 R)
        · exact (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx r hr
          exact (hMg (r, x) ⟨Set.Ioo_subset_Icc_self (hε_sub hr), hx⟩).trans (le_max_left _ _)
        · have : IsFiniteMeasure (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) :=
            ⟨by simp [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top]⟩
          exact integrable_const _
        · filter_upwards [] with x r _
          have hu_r : HasDerivAt (fun τ ↦ u τ x) (deriv (fun τ ↦ u τ x) r) r :=
            ((hu1.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
              one_ne_zero r).hasDerivAt
          have hη_r : HasDerivAt (η n) (deriv (η n) (u r x)) (u r x) :=
            ((hη_cd n).differentiable one_ne_zero (u r x)).hasDerivAt
          exact hη_r.comp r hu_r
      have hEq_ev : Y =ᶠ[nhds s]
          fun r ↦ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, η n (u r x) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦
          hY_eq_ball r (Set.Ioo_subset_Icc_self hr)
      have hInt_eq : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, g s x =
          ∫ x : EuclideanSpace ℝ (Fin d), g s x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hg_zero s hs x hx
      rw [hInt_eq] at hdiff_ball
      exact hdiff_ball.congr_of_eventuallyEq hEq_ev
    have hY_cont : ContinuousOn Y (Set.Icc 0 T) := by
      have hY_cont_ball : ContinuousOn
          (fun r ↦ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, η n (u r x))
          (Set.Icc 0 T) :=
        (ContDiff.parametric_integral (μ := volume) (isCompact_closedBall 0 R) Subset.rfl
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top.ne
          hηu_cd).continuous.continuousOn
      exact hY_cont_ball.congr hY_eq_ball
    have hg_int_eq : ∀ s ∈ Set.Ioo 0 T,
        ∫ x : EuclideanSpace ℝ (Fin d), g s x =
          ∫ x : EuclideanSpace ℝ (Fin d),
            divB s x * (η n (u s x) - u s x * deriv (η n) (u s x)) := fun s hs ↦ by
      have hdiv_zero := integral_spatial_div_mul_eq_zero
        (hB1.comp ((contDiff_const (c := s)).prodMk contDiff_id))
        ((hη_cd n).comp (hu1.comp ((contDiff_const (c := s)).prodMk contDiff_id)))
        (hηu_cs s (Set.Ioo_subset_Icc_self hs))
      have hpt_g : ∀ x : EuclideanSpace ℝ (Fin d),
          g s x + (fderiv ℝ (fun z ↦ η n (u s z)) x (B s x) + divB s x * η n (u s x)) =
            divB s x * (η n (u s x) - u s x * deriv (η n) (u s x)) := fun x ↦ by
        have hcomp : fderiv ℝ (fun z ↦ η n (u s z)) x (B s x) =
            deriv (η n) (u s x) * fderiv ℝ (u s) x (B s x) := by
          have hux : HasFDerivAt (u s) (fderiv ℝ (u s) x) x :=
            ((hu1.comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable
              one_ne_zero x).hasFDerivAt
          have hηx : HasDerivAt (η n) (deriv (η n) (u s x)) (u s x) :=
            ((hη_cd n).differentiable one_ne_zero (u s x)).hasDerivAt
          have hc : HasFDerivAt (fun z ↦ η n (u s z))
              (deriv (η n) (u s x) • fderiv ℝ (u s) x) x :=
            hηx.comp_hasFDerivAt x hux
          rw [hc.fderiv, smul_apply, smul_eq_mul]
        rw [hcomp]
        have hp_eq := hpde s x
        dsimp only [g, divB]
        linear_combination deriv (η n) (u s x) * hp_eq
      have hint_g : Integrable (fun x ↦ g s x) volume :=
        (hg_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
            by_contra hnot; exact hx (hg_zero s hs x hnot))
      have hint_div : Integrable (fun x ↦
          fderiv ℝ (fun z ↦ η n (u s z)) x (B s x) + divB s x * η n (u s x)) volume := by
        have hηs : ContDiff ℝ 1 (fun z ↦ η n (u s z)) :=
          (hη_cd n).comp (hu1.comp (contDiff_const.prodMk contDiff_id))
        have hBs : ContDiff ℝ 1 (B s) := hB1.comp (contDiff_const.prodMk contDiff_id)
        have h1 : Integrable (fun x ↦ fderiv ℝ (fun z ↦ η n (u s z)) x (B s x)) volume := by
          refine ((hηs.continuous_fderiv one_ne_zero).clm_apply
            hBs.continuous).integrable_of_hasCompactSupport ?_
          exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
            fun x hx ↦ by
            by_contra hnot
            apply hx
            have hnot_ts : x ∉ tsupport (fun z ↦ η n (u s z)) := fun hm ↦
              hnot (closure_minimal (fun z hz ↦ by
                by_contra hzn; exact hz (hηu_supp s (Set.Ioo_subset_Icc_self hs) z hzn))
                isClosed_closedBall hm)
            change fderiv ℝ (fun z ↦ η n (u s z)) x (B s x) = 0
            rw [fderiv_of_notMem_tsupport ℝ hnot_ts, zero_apply]
        have h2 : Integrable (fun x ↦ divB s x * η n (u s x)) volume :=
          ((hdiv_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
            hηs.continuous).integrable_of_hasCompactSupport
            (hηu_cs s (Set.Ioo_subset_Icc_self hs)).mul_left
        exact h1.add h2
      have hadd := integral_add hint_g hint_div
      have hdiv_zero' : ∫ x : EuclideanSpace ℝ (Fin d),
          (fderiv ℝ (fun z ↦ η n (u s z)) x (B s x) + divB s x * η n (u s x)) = 0 := hdiv_zero
      rw [hdiv_zero', add_zero] at hadd
      rw [← hadd]
      exact integral_congr_ae (Eventually.of_forall hpt_g)
    have hrhs_cont : ContinuousOn
        (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin d),
          divB s x * (η n (u s x) - u s x * deriv (η n) (u s x))) (Set.Icc 0 T) := by
      have hfn_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          divB q.1 q.2 * (η n (u q.1 q.2) - u q.1 q.2 * deriv (η n) (u q.1 q.2))) :=
        hdiv_cd.continuous.mul
          (((hη_cd n).continuous.comp hu_cd.continuous).sub
            (hu_cd.continuous.mul ((hdη_cont n).comp hu_cd.continuous)))
      have hball_cont : ContinuousOn
          (fun s ↦ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            divB s x * (η n (u s x) - u s x * deriv (η n) (u s x))) (Set.Icc 0 T) :=
        (ContDiff.parametric_integral (μ := volume) (isCompact_closedBall 0 R) Subset.rfl
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top.ne
          (f := fun (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦
            divB s x * (η n (u s x) - u s x * deriv (η n) (u s x)))
          ((contDiff_zero (𝕜 := ℝ) (E := ℝ × EuclideanSpace ℝ (Fin d))).mpr
            hfn_cont)).continuous.continuousOn
      refine hball_cont.congr fun s hs ↦ ?_
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hR s hs x hx, hη_zero n, zero_mul, sub_self, mul_zero]).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hY_cont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ by
        have hs' : s ∈ Set.Ioo 0 T := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
        rw [← hg_int_eq s hs']
        exact hY_deriv s hs')
      ((hrhs_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo] at hftc
    exact hftc.symm
  -- Pointwise bounds and limits as `n → ∞` (`δ_n = (n + 1)⁻¹ → 0⁺`).
  have hη_tendsto : ∀ r : ℝ, Tendsto (fun n : ℕ ↦ η n r) atTop (𝓝 (|r| ^ p)) := fun r ↦ by
    have hδ0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hterm1 : Tendsto (fun n : ℕ ↦ (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2))
        atTop (𝓝 ((r ^ 2 + (0 : ℝ) ^ 2) ^ (p / 2))) :=
      (tendsto_const_nhds.add (hδ0.pow 2)).rpow_const (Or.inr (by linarith))
    have hterm2 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) :=
      hδ0.rpow_const (Or.inr (by linarith))
    have hlim : (r ^ 2 + (0 : ℝ) ^ 2) ^ (p / 2) - (0 : ℝ) ^ p = |r| ^ p := by
      rw [zero_pow two_ne_zero, add_zero, Real.zero_rpow (by linarith), sub_zero,
        ← sq_abs r, ← Real.rpow_natCast |r| 2, ← Real.rpow_mul (abs_nonneg r)]
      have h2p : ((2 : ℕ) : ℝ) * (p / 2) = p := by norm_num; ring
      rw [h2p]
    have hsub := hterm1.sub hterm2
    rw [hlim] at hsub
    exact hsub
  have hη_bound : ∀ (n : ℕ) (r : ℝ), |r| ≤ M₀ →
      |η n r| ≤ (M₀ ^ 2 + 1) ^ (p / 2) + 1 := fun n r hr ↦ by
    have h1 : 0 ≤ (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2) :=
      Real.rpow_nonneg (by positivity) _
    have h2 : (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2) ≤ (M₀ ^ 2 + 1) ^ (p / 2) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      have hr2 : r ^ 2 ≤ M₀ ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
      have hδ2 : ((n : ℝ) + 1)⁻¹ ^ 2 ≤ 1 := by nlinarith [hδ_pos n, hδ_le n]
      linarith
    have h3 : 0 ≤ (((n : ℝ) + 1)⁻¹) ^ p := Real.rpow_nonneg (hδ_pos n).le _
    have h4 : (((n : ℝ) + 1)⁻¹) ^ p ≤ 1 :=
      Real.rpow_le_one (hδ_pos n).le (hδ_le n) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hdef_tendsto : ∀ r : ℝ,
      Tendsto (fun n : ℕ ↦ η n r - r * deriv (η n) r) atTop (𝓝 ((1 - p) * |r| ^ p)) := fun r ↦ by
    have hδ0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hr_deriv : ∀ n : ℕ, r * deriv (η n) r =
        p * r ^ 2 * (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2 - 1) := fun n ↦ by
      rw [(hη_deriv n r).deriv]; ring
    by_cases hr0 : r = 0
    · subst hr0
      simp only [hη_zero, zero_mul, sub_zero, abs_zero, Real.zero_rpow (by linarith : p ≠ 0),
        mul_zero]
      exact tendsto_const_nhds
    · have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
      have hterm2 : Tendsto (fun n : ℕ ↦ r * deriv (η n) r) atTop (𝓝 (p * |r| ^ p)) := by
        simp_rw [hr_deriv]
        have hlim : p * r ^ 2 * (r ^ 2 + (0 : ℝ) ^ 2) ^ (p / 2 - 1) = p * |r| ^ p := by
          rw [zero_pow two_ne_zero, add_zero, ← sq_abs r, ← Real.rpow_natCast |r| 2,
            ← Real.rpow_mul (abs_nonneg r), mul_assoc, ← Real.rpow_add (abs_pos.mpr hr0)]
          have hexp : ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * (p / 2 - 1) = p := by norm_num; ring
          rw [hexp]
        have hbase_t : Tendsto (fun n : ℕ ↦ r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) atTop
            (𝓝 (r ^ 2 + (0 : ℝ) ^ 2)) :=
          tendsto_const_nhds.add (hδ0.pow 2)
        have hne0 : r ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
        have hmul_t : Tendsto
            (fun n : ℕ ↦ (p * r ^ 2) * (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2 - 1))
            atTop (𝓝 ((p * r ^ 2) * (r ^ 2 + (0 : ℝ) ^ 2) ^ (p / 2 - 1))) :=
          tendsto_const_nhds.mul (hbase_t.rpow_const (Or.inl hne0))
        rw [hlim] at hmul_t
        exact hmul_t
      have hsub := (hη_tendsto r).sub hterm2
      rw [show (1 - p) * |r| ^ p = |r| ^ p - p * |r| ^ p by ring]
      exact hsub
  have hdef_bound : ∀ (n : ℕ) (r : ℝ), |r| ≤ M₀ →
      |η n r - r * deriv (η n) r| ≤ (p + 1) * (M₀ ^ 2 + 1) ^ (p / 2) + 1 := fun n r hr ↦ by
    have hbase_pos : 0 < r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2 := by positivity
    have hbase_le : r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2 ≤ M₀ ^ 2 + 1 := by
      have hr2 : r ^ 2 ≤ M₀ ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
      have hδ2 : ((n : ℝ) + 1)⁻¹ ^ 2 ≤ 1 := by nlinarith [hδ_pos n, hδ_le n]
      linarith
    have hr_d_nonneg : 0 ≤ r * deriv (η n) r := by
      rw [(hη_deriv n r).deriv]
      have : r * (p * r * (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2 - 1)) =
          p * r ^ 2 * (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2 - 1) := by ring
      rw [this]; positivity
    have hr_d_le : r * deriv (η n) r ≤ p * (M₀ ^ 2 + 1) ^ (p / 2) := by
      rw [(hη_deriv n r).deriv]
      have heq : r * (p * r * (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2 - 1)) =
          p * (r ^ 2 * (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2 - 1)) := by ring
      rw [heq]
      have hmul_le : r ^ 2 * (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2 - 1) ≤
          (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2) := by
        have hstep : r ^ 2 * (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2 - 1) ≤
            (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) * (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (p / 2 - 1) := by
          gcongr; linarith [sq_nonneg (((n : ℝ) + 1)⁻¹)]
        refine hstep.trans_eq ?_
        conv_lhs => arg 1; rw [← Real.rpow_one (r ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2)]
        rw [← Real.rpow_add hbase_pos]; ring_nf
      exact mul_le_mul_of_nonneg_left
        (hmul_le.trans (Real.rpow_le_rpow hbase_pos.le hbase_le (by linarith))) (by linarith)
    have hη_b := hη_bound n r hr
    rw [abs_le] at hη_b ⊢
    constructor <;> linarith
  -- Pass to the limit `n → ∞` on both sides via dominated convergence.
  have hlim_slice : ∀ s ∈ Set.Icc 0 T,
      Tendsto (fun n : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin d), η n (u s x))
        atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin d), |u s x| ^ p)) := fun s hs ↦ by
    have hball_eq : ∀ n : ℕ, ∫ x : EuclideanSpace ℝ (Fin d), η n (u s x) =
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, η n (u s x) := fun n ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hR s hs x hx, hη_zero n]).symm
    have hlim_ball : ∫ x : EuclideanSpace ℝ (Fin d), |u s x| ^ p =
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |u s x| ^ p :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hR s hs x hx, abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]).symm
    simp_rw [hball_eq]; rw [hlim_ball]
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) :=
      ⟨by simp [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top]⟩
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (M₀ ^ 2 + 1) ^ (p / 2) + 1)
      (fun n ↦ ((hη_cd n).continuous.comp
        (hu_cd.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using hη_bound n (u s x) (hMu_le s hs x))
      (Eventually.of_forall fun x ↦ hη_tendsto (u s x))
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ioo 0 t, ∫ x : EuclideanSpace ℝ (Fin d),
        divB s x * (η n (u s x) - u s x * deriv (η n) (u s x)))
      atTop (𝓝 ((1 - p) * ∫ s in Set.Ioo 0 t,
        ∫ x : EuclideanSpace ℝ (Fin d), divB s x * |u s x| ^ p)) := by
    have hinner : ∀ s ∈ Set.Ioo 0 t,
        Tendsto (fun n : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
            divB s x * (η n (u s x) - u s x * deriv (η n) (u s x)))
          atTop (𝓝 ((1 - p) * ∫ x : EuclideanSpace ℝ (Fin d), divB s x * |u s x| ^ p)) := by
      intro s hs
      have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have heq_n : ∀ n : ℕ, ∫ x : EuclideanSpace ℝ (Fin d),
            divB s x * (η n (u s x) - u s x * deriv (η n) (u s x)) =
          ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            divB s x * (η n (u s x) - u s x * deriv (η n) (u s x)) := fun n ↦
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hR s hs_T x hx, hη_zero n, zero_mul, sub_self, mul_zero]).symm
      have heq_lim : (1 - p) * ∫ x : EuclideanSpace ℝ (Fin d), divB s x * |u s x| ^ p =
          ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            divB s x * ((1 - p) * |u s x| ^ p) := by
        rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hR s hs_T x hx, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), mul_zero, mul_zero]]
        exact setIntegral_congr_fun isClosed_closedBall.measurableSet fun x _ ↦ by ring
      simp_rw [heq_n]; rw [heq_lim]
      have : IsFiniteMeasure (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) :=
        ⟨by simp [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top]⟩
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ M₁ * ((p + 1) * (M₀ ^ 2 + 1) ^ (p / 2) + 1))
        (fun n ↦ ((hdiv_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (((hη_cd n).continuous.comp
            (hu_cd.continuous.comp (continuous_const.prodMk continuous_id))).sub
            ((hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
              ((hdη_cont n).comp
                (hu_cd.continuous.comp
                  (continuous_const.prodMk continuous_id)))))).aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ by
          filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMd_le s hs_T x hx)
            (hdef_bound n (u s x) (hMu_le s hs_T x)) (abs_nonneg _) (le_max_right _ _))
        (Eventually.of_forall fun x ↦ tendsto_const_nhds.mul (hdef_tendsto (u s x)))
    have hvol_fin : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) < ⊤ :=
      (isCompact_closedBall 0 R).measure_lt_top
    have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 t)) := ⟨by simp⟩
    have houter : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ioo 0 t, ∫ x : EuclideanSpace ℝ (Fin d),
          divB s x * (η n (u s x) - u s x * deriv (η n) (u s x)))
        atTop (𝓝 (∫ s in Set.Ioo 0 t,
          (1 - p) * ∫ x : EuclideanSpace ℝ (Fin d), divB s x * |u s x| ^ p)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) *
          (M₁ * ((p + 1) * (M₀ ^ 2 + 1) ^ (p / 2) + 1))) ?_ (integrable_const _) ?_ ?_
      · intro n
        have hfn_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            divB q.1 q.2 * (η n (u q.1 q.2) - u q.1 q.2 * deriv (η n) (u q.1 q.2))) :=
          hdiv_cd.continuous.mul
            (((hη_cd n).continuous.comp hu_cd.continuous).sub
              (hu_cd.continuous.mul ((hdη_cont n).comp hu_cd.continuous)))
        have hball_cont : Continuous (fun s ↦
            ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              divB s x * (η n (u s x) - u s x * deriv (η n) (u s x))) :=
          (ContDiff.parametric_integral (μ := volume) (isCompact_closedBall 0 R) Subset.rfl
            hvol_fin.ne
            (f := fun (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦
              divB s x * (η n (u s x) - u s x * deriv (η n) (u s x)))
            ((contDiff_zero (𝕜 := ℝ) (E := ℝ × EuclideanSpace ℝ (Fin d))).mpr
              hfn_cont)).continuous
        refine hball_cont.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hR s hs_T x hx, hη_zero n, zero_mul, sub_self, mul_zero]
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hR s hs_T x hx, hη_zero n, zero_mul, sub_self, mul_zero]]
        calc ‖∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
                divB s x * (η n (u s x) - u s x * deriv (η n) (u s x))‖
            ≤ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
                ‖divB s x * (η n (u s x) - u s x * deriv (η n) (u s x))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
                M₁ * ((p + 1) * (M₀ ^ 2 + 1) ^ (p / 2) + 1) := by
              refine setIntegral_mono_on ?_ (integrableOn_const hvol_fin.ne)
                isClosed_closedBall.measurableSet fun x hx ↦ ?_
              · exact (((hdiv_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
                  (((hη_cd n).continuous.comp
                    (hu_cd.continuous.comp (continuous_const.prodMk continuous_id))).sub
                    ((hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
                      ((hdη_cont n).comp
                        (hu_cd.continuous.comp
                          (continuous_const.prodMk
                            continuous_id)))))).norm.continuousOn).integrableOn_compact
                  (isCompact_closedBall 0 R)
              · rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (hMd_le s hs_T x hx)
                  (hdef_bound n (u s x) (hMu_le s hs_T x)) (abs_nonneg _) (le_max_right _ _)
          _ = volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) *
                (M₁ * ((p + 1) * (M₀ ^ 2 + 1) ^ (p / 2) + 1)) := by
              rw [setIntegral_const, smul_eq_mul]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hinner s hs
    simpa [integral_const_mul] using houter
  have hlim_lhs : Tendsto (fun n : ℕ ↦
        (∫ x : EuclideanSpace ℝ (Fin d), η n (u t x)) -
          (∫ x : EuclideanSpace ℝ (Fin d), η n (u 0 x)))
      atTop (𝓝 ((∫ x : EuclideanSpace ℝ (Fin d), |u t x| ^ p) -
        (∫ x : EuclideanSpace ℝ (Fin d), |u 0 x| ^ p))) :=
    (hlim_slice t ht).sub (hlim_slice 0 ⟨le_rfl, hT.le⟩)
  have hlim_lhs' : Tendsto (fun n : ℕ ↦
        (∫ x : EuclideanSpace ℝ (Fin d), η n (u t x)) -
          (∫ x : EuclideanSpace ℝ (Fin d), η n (u 0 x)))
      atTop (𝓝 ((1 - p) * ∫ s in Set.Ioo 0 t,
        ∫ x : EuclideanSpace ℝ (Fin d), divB s x * |u s x| ^ p)) :=
    hlim_rhs.congr fun n ↦ (hreg_eq n).symm
  have heq := tendsto_nhds_unique hlim_lhs hlim_lhs'
  linarith

private lemma eLpNorm_le_of_classical_continuity {d : ℕ} {T : ℝ} (hT : 0 < T)
    {B : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry B))
    {D : ℝ → ℝ} (hD_int : IntegrableOn D (Set.Ioo 0 T) volume)
    (hD_nn : ∀ t ∈ Set.Ioo 0 T, 0 ≤ D t)
    (hdiv_le : ∀ t ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      |∑ i : Fin d, fderiv ℝ (B t) x (EuclideanSpace.single i 1) i| ≤ D t)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u))
    {R : ℝ} (hR : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R → u t x = 0)
    (hpde : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      deriv (fun s ↦ u s x) t + fderiv ℝ (u t) x (B t x) +
        (∑ i : Fin d, fderiv ℝ (B t) x (EuclideanSpace.single i 1) i) * u t x = 0)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    eLpNorm (u t) q volume ≤
      ENNReal.ofReal (Real.exp ((1 - 1 / q.toReal) * ∫ s in Set.Ioo 0 t, D s)) *
        eLpNorm (u 0) q volume := by
  set p : ℝ := q.toReal
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hp1 : 1 ≤ p := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hq_top hq1
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  set Y : ℝ → ℝ := fun s ↦ ∫ x : EuclideanSpace ℝ (Fin d), |u s x| ^ p
  have hY_cont : ContinuousOn Y (Set.Icc 0 T) := by
    have hcont_abs : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ |u q.1 q.2| ^ p) :=
      hu_cd.continuous.abs.rpow_const fun _ ↦ Or.inr hp_pos.le
    have hball_cont : Continuous (fun s ↦
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |u s x| ^ p) :=
      (ContDiff.parametric_integral (μ := volume) (isCompact_closedBall 0 R) Subset.rfl
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top.ne
        (f := fun (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦ |u s x| ^ p)
        ((contDiff_zero (𝕜 := ℝ)).mpr hcont_abs)).continuous
    refine hball_cont.continuousOn.congr fun s hs ↦ ?_
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hR s hs x hx, abs_zero, Real.zero_rpow hp_pos.ne']).symm
  have hgron : ∀ s ∈ Set.Icc 0 T, Y s ≤ Y 0 + ∫ r in Set.Ioo 0 s, ((p - 1) * D r) * Y r := by
    intro s hs
    have hbal := rpow_smooth_balance hT hB_cd hu_cd hR hpde hp1 hs
    change Y s = Y 0 + (1 - p) * ∫ r in Set.Ioo 0 s,
      ∫ x : EuclideanSpace ℝ (Fin d),
        (∑ i : Fin d, fderiv ℝ (B r) x (EuclideanSpace.single i 1) i) * |u r x| ^ p at hbal
    rw [hbal]
    have hle : (1 - p) * ∫ r in Set.Ioo 0 s,
          ∫ x : EuclideanSpace ℝ (Fin d),
            (∑ i : Fin d, fderiv ℝ (B r) x (EuclideanSpace.single i 1) i) * |u r x| ^ p ≤
        ∫ r in Set.Ioo 0 s, ((p - 1) * D r) * Y r := by
      rw [← integral_const_mul]
      have hdiv_cd := spatialDiv_contDiff hB_cd
      have hint_lhs : IntegrableOn (fun r ↦ (1 - p) * ∫ x : EuclideanSpace ℝ (Fin d),
            (∑ i : Fin d, fderiv ℝ (B r) x (EuclideanSpace.single i 1) i) * |u r x| ^ p)
          (Set.Ioo 0 s) volume := by
        have hfn : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            (∑ i : Fin d, fderiv ℝ (B q.1) q.2 (EuclideanSpace.single i 1) i) * |u q.1 q.2| ^ p) :=
          hdiv_cd.continuous.mul (hu_cd.continuous.abs.rpow_const fun _ ↦ Or.inr hp_pos.le)
        have hbc : Continuous (fun r ↦ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            (∑ i : Fin d, fderiv ℝ (B r) x (EuclideanSpace.single i 1) i) * |u r x| ^ p) :=
          (ContDiff.parametric_integral (μ := volume) (isCompact_closedBall 0 R) Subset.rfl
            (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top.ne
            (f := fun (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦
              (∑ i : Fin d, fderiv ℝ (B r) x (EuclideanSpace.single i 1) i) * |u r x| ^ p)
            ((contDiff_zero (𝕜 := ℝ)).mpr hfn)).continuous
        refine ((hbc.continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self).const_mul (1 - p)).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hr_T : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2.le.trans hs.2⟩
        congr 1
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hR r hr_T x hx, abs_zero, Real.zero_rpow hp_pos.ne', mul_zero]
      have hint_rhs : IntegrableOn (fun r ↦ ((p - 1) * D r) * Y r) (Set.Ioo 0 s) volume := by
        obtain ⟨BY, hBY⟩ := isCompact_Icc.exists_bound_of_continuousOn hY_cont
        have hD_s : IntegrableOn D (Set.Ioo 0 s) volume :=
          hD_int.mono_set (Set.Ioo_subset_Ioo_right hs.2)
        refine ((hD_s.const_mul (p - 1)).norm.const_mul (max BY 0)).mono'
          (((hD_s.const_mul (p - 1)).aestronglyMeasurable).mul
            ((hY_cont.mono (Set.Ioo_subset_Icc_self.trans
              (Set.Icc_subset_Icc_right hs.2))).aestronglyMeasurable measurableSet_Ioo)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [norm_mul, mul_comm (max BY 0)]
        exact mul_le_mul_of_nonneg_left
          ((hBY r ⟨hr.1.le, hr.2.le.trans hs.2⟩).trans (le_max_left BY 0)) (norm_nonneg _)
      refine setIntegral_mono_ae_restrict hint_lhs hint_rhs ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr_T : r ∈ Set.Ioo 0 T := ⟨hr.1, lt_of_lt_of_le hr.2 hs.2⟩
      have hr_cc : r ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hr_T
      rw [← integral_const_mul, ← integral_const_mul]
      have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          (1 - p) * ((∑ i : Fin d, fderiv ℝ (B r) x (EuclideanSpace.single i 1) i) * |u r x| ^ p))
          volume := by
        refine (continuous_const.mul
          ((hdiv_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
            ((hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).abs.rpow_const
              fun _ ↦ Or.inr hp_pos.le))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
            by_contra hnot
            have h0 : u r x = 0 := hR r hr_cc x hnot
            exact hx (by simp [h0, Real.zero_rpow hp_pos.ne']))
      have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ((p - 1) * D r) * |u r x| ^ p)
          volume := by
        refine (continuous_const.mul
          ((hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).abs.rpow_const
            fun _ ↦ Or.inr hp_pos.le)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
            by_contra hnot
            have h0 : u r x = 0 := hR r hr_cc x hnot
            exact hx (by simp [h0, Real.zero_rpow hp_pos.ne']))
      refine integral_mono hint1 hint2 fun x ↦ ?_
      have hdiv_neg : -(∑ i : Fin d, fderiv ℝ (B r) x (EuclideanSpace.single i 1) i) ≤ D r :=
        (neg_le_abs _).trans (hdiv_le r hr_T x)
      have hcoef : (1 - p) * (∑ i : Fin d, fderiv ℝ (B r) x (EuclideanSpace.single i 1) i) ≤
          (p - 1) * D r := by
        have h1 : (1 - p) * (∑ i : Fin d, fderiv ℝ (B r) x (EuclideanSpace.single i 1) i) =
            (p - 1) * (-(∑ i : Fin d, fderiv ℝ (B r) x (EuclideanSpace.single i 1) i)) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hdiv_neg (by linarith)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (abs_nonneg _) _)
    linarith
  have hY_le : Y t ≤ Y 0 * Real.exp ((p - 1) * ∫ s in Set.Ioo 0 t, D s) := by
    have h := integral_gronwall_continuous_le hT hY_cont (hD_int.const_mul (p - 1))
      (fun s hs ↦ mul_nonneg (by linarith) (hD_nn s hs)) hgron ht
    simpa [integral_const_mul] using h
  -- Convert `Y t ≤ Y 0 * exp((p - 1) ∫ D)` into the `eLpNorm` inequality.
  have hY_eq_eLp : ∀ s ∈ Set.Icc 0 T,
      eLpNorm (u s) q volume = ENNReal.ofReal ((Y s) ^ (1 / p)) := fun s hs ↦ by
    have hu_meas : AEStronglyMeasurable (u s) volume :=
      (hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hu_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |u s x| ^ p) volume :=
      ((hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).abs.rpow_const
        fun _ ↦ Or.inr hp_pos.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
          by_contra hnot
          have h0 : u s x = 0 := hR s hs x hnot
          exact hx (by simp [h0, Real.zero_rpow hp_pos.ne']))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hu_meas]
    have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖u s x‖ₑ ^ p = ENNReal.ofReal (Y s) := by
      rw [ofReal_integral_eq_lintegral_ofReal hu_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
  rw [hY_eq_eLp t ht, hY_eq_eLp 0 ⟨le_rfl, hT.le⟩,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hY0_nn : 0 ≤ Y 0 := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hYt_nn : 0 ≤ Y t := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc (Y t) ^ (1 / p)
      ≤ (Y 0 * Real.exp ((p - 1) * ∫ s in Set.Ioo 0 t, D s)) ^ (1 / p) :=
        Real.rpow_le_rpow hYt_nn hY_le (by positivity)
    _ = (Y 0) ^ (1 / p) * (Real.exp ((p - 1) * ∫ s in Set.Ioo 0 t, D s)) ^ (1 / p) :=
        Real.mul_rpow hY0_nn (Real.exp_pos _).le
    _ = Real.exp ((1 - 1 / p) * ∫ s in Set.Ioo 0 t, D s) * (Y 0) ^ (1 / p) := by
        rw [← Real.exp_mul, mul_comm ((Y 0) ^ (1 / p))]
        congr 2
        field_simp

end LpEnergyHelpers

section SmoothContinuityExistence

/-- Existence of a smooth compactly supported classical and weak solution of the continuity
equation $\partial_t u + \mathrm{div}_x(B u) = 0$ on $[0, T] \times \mathbb{R}^d$ for smooth
compactly supported velocity fields $B$ and initial data $u_0$, with uniform exponential $L^q$
bounds for all $1 \le q \le \infty$. -/
theorem exists_smooth_continuity_solution {d : ℕ} {T : ℝ} (hT : 0 < T)
    {B : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry B))
    (hB_cs : HasCompactSupport (Function.uncurry B))
    {D : ℝ → ℝ} (hD_int : IntegrableOn D (Set.Ioo 0 T) volume)
    (hD_nn : ∀ t ∈ Set.Ioo 0 T, 0 ≤ D t)
    (hdiv_le : ∀ t ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      |∑ i : Fin d, fderiv ℝ (B t) x (EuclideanSpace.single i 1) i| ≤ D t)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_cd : ContDiff ℝ (⊤ : ℕ∞) u₀)
    (hu₀_cs : HasCompactSupport u₀) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u) ∧
      (∀ t ∈ Set.Icc 0 T, HasCompactSupport (u t)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), u 0 x = u₀ x) ∧
      (∀ (q : ℝ≥0∞), 1 ≤ q → ∀ t ∈ Set.Icc 0 T,
        eLpNorm (u t) q volume ≤
          ENNReal.ofReal (Real.exp ((1 - 1 / q.toReal) * ∫ s in Set.Ioo 0 t, D s)) *
            eLpNorm u₀ q volume) ∧
      (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • B q.1 q.2))) = 0) := by
  -- Step 1: Autonomize `B` and build the smooth global flow `Γ`.
  set V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ((1 : ℝ), B p.1 p.2)
  have hV_cd : ContDiff ℝ (⊤ : ℕ∞) V := contDiff_const.prodMk hB_cd
  obtain ⟨K, hV_lip⟩ := autonomized_lipschitzWith hB_cd hB_cs
  set Γ : (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ → ℝ × EuclideanSpace ℝ (Fin d) :=
    ODE.globalSolution V hV_lip
  have hΓ_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ Γ p.1 p.2) := by
    have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = (⊤ : ℕ∞) := by
      rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
    have h := ODE.contDiff_globalSolution (n := (⊤ : ℕ∞)) V hV_lip (by simpa [htop] using hV_cd)
    simpa [htop] using h
  have hΓ_fst : ∀ p τ, (Γ p τ).1 = p.1 + τ := fun p τ ↦
    globalSolution_autonomized_fst hV_lip p τ
  set Φ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t y ↦ (Γ (0, y) t).2
  set Ψ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t x ↦ (Γ (t, x) (-t)).2
  set X : ℝ × EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun p s ↦ (Γ p (s - p.1)).2
  have hΓ_Φ : ∀ t y, Γ (0, y) t = (t, Φ t y) := fun t y ↦ by
    ext
    · simpa using hΓ_fst (0, y) t
    · rfl
  have hΓ_Ψ : ∀ t x, Γ (t, x) (-t) = (0, Ψ t x) := fun t x ↦ by
    ext
    · simpa [add_neg_cancel] using hΓ_fst (t, x) (-t)
    · rfl
  have hΨ_Φ : ∀ t y, Ψ t (Φ t y) = y := fun t y ↦ by
    have h := ODE.globalSolution_add V hV_lip (0, y) t (-t)
    have hz : ODE.globalSolution V hV_lip (0, y) (t + -t) = (0, y) := by
      rw [add_neg_cancel, ODE.globalSolution_zero]
    change ODE.globalSolution V hV_lip (0, y) (t + -t) = Γ (Γ (0, y) t) (-t) at h
    rw [hz, hΓ_Φ t y] at h
    exact (congrArg Prod.snd h).symm
  have hΦ_Ψ : ∀ t x, Φ t (Ψ t x) = x := fun t x ↦ by
    have h := ODE.globalSolution_add V hV_lip (t, x) (-t) t
    have hz : ODE.globalSolution V hV_lip (t, x) (-t + t) = (t, x) := by
      rw [neg_add_cancel, ODE.globalSolution_zero]
    change ODE.globalSolution V hV_lip (t, x) (-t + t) = Γ (Γ (t, x) (-t)) t at h
    rw [hz, hΓ_Ψ t x] at h
    exact (congrArg Prod.snd h).symm
  have hX_Φ : ∀ t y s, X (t, Φ t y) s = Φ s y := fun t y s ↦ by
    have h := ODE.globalSolution_add V hV_lip (0, y) t (s - t)
    change ODE.globalSolution V hV_lip (0, y) (t + (s - t)) = Γ (Γ (0, y) t) (s - t) at h
    rw [add_sub_cancel, hΓ_Φ t y] at h
    exact (congrArg Prod.snd h).symm
  -- Step 2: Define the explicit smooth characteristic solution `u`.
  set divB : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s z ↦
    ∑ i : Fin d, fderiv ℝ (B s) z (EuclideanSpace.single i 1) i
  have hdiv_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry divB) := spatialDiv_contDiff hB_cd
  set Idiv : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ∫ s in (0 : ℝ)..p.1, divB s (X p s)
  set u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    u₀ (Ψ t x) * Real.exp (-Idiv (t, x))
  -- Step 3: Smoothness of `u` via `ContDiff.parametric_integral`.
  have hΨ_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Ψ) := by
    have harg : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p, -p.1)) :=
      contDiff_id.prodMk contDiff_fst.neg
    exact contDiff_snd.comp (hΓ_cd.comp harg)
  have hIdiv_eq : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
      Idiv p = ∫ r in Set.Icc (0 : ℝ) 1, p.1 * divB (r * p.1) (X p (r * p.1)) := fun p ↦ by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
    have h := intervalIntegral.smul_integral_comp_mul_right
      (f := fun s ↦ divB s (X p s)) (a := (0 : ℝ)) (b := 1) p.1
    simpa [smul_eq_mul, zero_mul, one_mul] using h.symm
  have hIdiv_cd : ContDiff ℝ (⊤ : ℕ∞) Idiv := by
    have hX_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ X q.1 (q.2 * q.1.1)) := by
      have harg : ContDiff ℝ (⊤ : ℕ∞)
          (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ (q.1, q.2 * q.1.1 - q.1.1)) :=
        contDiff_fst.prodMk ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).sub
          (contDiff_fst.comp contDiff_fst))
      exact contDiff_snd.comp (hΓ_cd.comp harg)
    have hint_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦
          q.1.1 * divB (q.2 * q.1.1) (X q.1 (q.2 * q.1.1))) :=
      (contDiff_fst.comp contDiff_fst).mul
        (hdiv_cd.comp ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk hX_cd))
    have hpar : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ∫ r in Set.Icc (0 : ℝ) 1, p.1 * divB (r * p.1) (X p (r * p.1))) :=
      ContDiff.parametric_integral (μ := volume) (s₀ := Set.Icc (0 : ℝ) 1) (k := Set.Icc (0 : ℝ) 1)
        isCompact_Icc Subset.rfl measure_Icc_lt_top.ne
        (f := fun (p : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) ↦
          p.1 * divB (r * p.1) (X p (r * p.1)))
        hint_cd
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ∫ r in Set.Icc (0 : ℝ) 1, p.1 * divB (r * p.1) (X p (r * p.1))) = Idiv :=
      funext fun p ↦ (hIdiv_eq p).symm
    rwa [heq] at hpar
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u) :=
    (hu₀_cd.comp hΨ_cd).mul (Real.contDiff_exp.comp hIdiv_cd.neg)
  -- Step 4: Initial condition `u 0 x = u₀ x`.
  have hu_zero : ∀ x : EuclideanSpace ℝ (Fin d), u 0 x = u₀ x := fun x ↦ by
    have hΨ0 : Ψ 0 x = x := by
      have hz : ODE.globalSolution V hV_lip (0, x) (-0) = (0, x) := by
        rw [neg_zero, ODE.globalSolution_zero]
      exact congrArg Prod.snd hz
    simp [u, Idiv, hΨ0]
  -- Step 5: Uniform compact support on `[0, T]`.
  obtain ⟨CB, hCB0, hCB⟩ := exists_norm_bound_of_continuous_hasCompactSupport
    hB_cd.continuous hB_cs
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d)) |>.mp
    hu₀_cs.isBounded
  set R : ℝ := R₀ + T * CB
  have hΨ_drift : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), ‖Ψ t x - x‖ ≤ |t| * CB := fun t x ↦ by
    have hsol := ODE.globalSolution_eq_integral V hV_lip (t, x) (-t)
    have hsnd := congrArg Prod.snd hsol
    have hcont : Continuous fun s : ℝ ↦ V (Γ (t, x) s) :=
      hV_lip.continuous.comp (ODE.continuous_globalSolution_apply V hV_lip (t, x))
    have hint := ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
      (hcont.intervalIntegrable (μ := (volume : Measure ℝ)) 0 (-t))
    change (∫ s in (0 : ℝ)..(-t), B (Γ (t, x) s).1 (Γ (t, x) s).2) =
      (∫ s in (0 : ℝ)..(-t), V (Γ (t, x) s)).2 at hint
    have hsub : Ψ t x - x = ∫ s in (0 : ℝ)..(-t), B (Γ (t, x) s).1 (Γ (t, x) s).2 := by
      have hψ_eq : Ψ t x = (ODE.globalSolution V hV_lip (t, x) (-t)).2 := rfl
      rw [hψ_eq, hsnd]
      change x + (∫ s in (0 : ℝ)..(-t), V (Γ (t, x) s)).2 - x =
        ∫ s in (0 : ℝ)..(-t), B (Γ (t, x) s).1 (Γ (t, x) s).2
      rw [← hint, add_sub_cancel_left]
    rw [hsub]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := CB)
      (a := (0 : ℝ)) (b := -t) (f := fun s ↦ B (Γ (t, x) s).1 (Γ (t, x) s).2)
      (fun s _ ↦ hCB ((Γ (t, x) s).1, (Γ (t, x) s).2))
    simpa [abs_neg, mul_comm, sub_zero] using hnorm
  have hR_supp : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R → u t x = 0 := fun t ht x hx ↦ by
    have hΨ_not : Ψ t x ∉ tsupport u₀ := fun hmem ↦ by
      have hnorm_Ψ : ‖Ψ t x‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hmem)
      have hdrift : ‖Ψ t x - x‖ ≤ T * CB := by
        calc ‖Ψ t x - x‖ ≤ |t| * CB := hΨ_drift t x
          _ = t * CB := by rw [abs_of_nonneg ht.1]
          _ ≤ T * CB := mul_le_mul_of_nonneg_right ht.2 hCB0
      have hnorm_x : ‖x‖ ≤ R := by
        calc ‖x‖ = ‖Ψ t x - (Ψ t x - x)‖ := by abel_nf
          _ ≤ ‖Ψ t x‖ + ‖Ψ t x - x‖ := norm_sub_le _ _
          _ ≤ R₀ + T * CB := add_le_add hnorm_Ψ hdrift
      exact hx (mem_closedBall_zero_iff.mpr hnorm_x)
    simp [u, image_eq_zero_of_notMem_tsupport hΨ_not]
  have hu_cs : ∀ t ∈ Set.Icc 0 T, HasCompactSupport (u t) := fun t ht ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
      by_contra hnot; exact hx (hR_supp t ht x hnot)
  -- Step 6: Pointwise classical continuity PDE via forward characteristics.
  have hpde : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      deriv (fun s ↦ u s x) t + fderiv ℝ (u t) x (B t x) + divB t x * u t x = 0 := by
    intro t x
    set y : EuclideanSpace ℝ (Fin d) := Ψ t x
    have hΦy_t : Φ t y = x := hΦ_Ψ t x
    have halong : ∀ r : ℝ, u r (Φ r y) =
        u₀ y * Real.exp (-∫ s in (0 : ℝ)..r, divB s (Φ s y)) := fun r ↦ by
      simp only [u, Idiv, hΨ_Φ r y, hX_Φ r y]
    -- Derivative of `r ↦ u r (Φ r y)` via the explicit exponential formula.
    have hΦ_cont : Continuous (fun s : ℝ ↦ Φ s y) :=
      continuous_snd.comp (ODE.continuous_globalSolution_apply V hV_lip (0, y))
    have hdivΦ_cont : Continuous (fun s : ℝ ↦ divB s (Φ s y)) :=
      hdiv_cd.continuous.comp (continuous_id.prodMk hΦ_cont)
    have hd_rhs : HasDerivAt (fun r : ℝ ↦ u r (Φ r y))
        (-divB t (Φ t y) * u t (Φ t y)) t := by
      have hint_d : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, divB s (Φ s y))
          (divB t (Φ t y)) t :=
        intervalIntegral.integral_hasDerivAt_right (hdivΦ_cont.intervalIntegrable 0 t)
          (hdivΦ_cont.stronglyMeasurableAtFilter _ _) hdivΦ_cont.continuousAt
      have hexp_d := (hint_d.neg.exp).const_mul (u₀ y)
      rw [show (fun r : ℝ ↦ u r (Φ r y)) =
          fun r ↦ u₀ y * Real.exp (-∫ s in (0 : ℝ)..r, divB s (Φ s y)) from funext halong]
      have h0 : u t (Φ t y) = u₀ y * Real.exp (-∫ s in (0 : ℝ)..t, divB s (Φ s y)) := halong t
      rw [h0]
      refine hexp_d.congr_deriv ?_
      change u₀ y * (Real.exp (-∫ s in (0 : ℝ)..t, divB s (Φ s y)) * -divB t (Φ t y)) =
        -divB t (Φ t y) * (u₀ y * Real.exp (-∫ s in (0 : ℝ)..t, divB s (Φ s y)))
      ring
    -- Derivative of `r ↦ u r (Φ r y)` via multivariable chain rule.
    have hΓ_d : HasDerivAt (fun r : ℝ ↦ Γ (0, y) r) (1, B t (Φ t y)) t := by
      have h := ODE.hasDerivAt_globalSolution V hV_lip (0, y) t
      change HasDerivAt (Γ (0, y)) (V (Γ (0, y) t)) t at h
      rw [hΓ_Φ t y] at h
      exact h
    have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu_cd.of_le (by simp)
    have hd_lhs : HasDerivAt (fun r : ℝ ↦ u r (Φ r y))
        (deriv (fun s ↦ u s x) t + fderiv ℝ (u t) x (B t x)) t := by
      have hΓ_d' : HasDerivAt (fun r : ℝ ↦ (r, Φ r y)) (1, B t x) t := by
        have hfn : (fun r : ℝ ↦ (r, Φ r y)) = fun r : ℝ ↦ Γ (0, y) r :=
          funext fun r ↦ (hΓ_Φ r y).symm
        rw [hfn, ← hΦy_t]
        exact hΓ_d
      have hcomp := (hu1.differentiable one_ne_zero (t, Φ t y)).hasFDerivAt.comp_hasDerivAt t hΓ_d'
      rw [hΦy_t] at hcomp
      have hsp := fderiv_spacetime_apply hu1 (t, x) 1 (B t x)
      simp only [one_mul] at hsp
      rw [hsp] at hcomp
      exact hcomp.congr_deriv rfl
    have heq_d := hd_lhs.unique hd_rhs
    rw [hΦy_t] at heq_d
    linarith
  -- Step 7: Uniform `L^q` bounds for all `1 ≤ q ≤ ∞`.
  have hLp_bound : ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ t ∈ Set.Icc 0 T,
      eLpNorm (u t) q volume ≤
        ENNReal.ofReal (Real.exp ((1 - 1 / q.toReal) * ∫ s in Set.Ioo 0 t, D s)) *
          eLpNorm u₀ q volume := by
    intro q hq1 t ht
    by_cases hq_top : q = ⊤
    · subst hq_top
      have hcoef : (1 : ℝ) - 1 / (⊤ : ℝ≥0∞).toReal = 1 := by simp
      rw [hcoef, one_mul]
      obtain ⟨Cu₀, _, hCu₀⟩ := exists_norm_bound_of_continuous_hasCompactSupport
        hu₀_cd.continuous hu₀_cs
      have hu₀_mem : MemLp u₀ ⊤ volume :=
        memLp_top_of_bound hu₀_cd.continuous.aestronglyMeasurable Cu₀ (Eventually.of_forall hCu₀)
      have hM_u₀ : ∀ z : EuclideanSpace ℝ (Fin d),
          ‖u₀ z‖ ≤ (eLpNorm u₀ ⊤ volume).toReal := fun z ↦ by
        have hcont : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ ‖u₀ w‖ :=
          hu₀_cd.continuous.norm
        have hae : ∀ᵐ w ∂volume, ‖u₀ w‖ ≤ (eLpNorm u₀ ⊤ volume).toReal := by
          filter_upwards [ae_le_eLpNormEssSup (f := u₀) (μ := volume)] with w hw
          rw [← eLpNorm_exponent_top hu₀_mem.aestronglyMeasurable] at hw
          exact (ENNReal.ofReal_le_iff_le_toReal hu₀_mem.eLpNorm_lt_top.ne).mp
            (by rwa [ofReal_norm])
        by_contra hlt
        push Not at hlt
        have hopen : IsOpen
            {w : EuclideanSpace ℝ (Fin d) | (eLpNorm u₀ ⊤ volume).toReal < ‖u₀ w‖} :=
          isOpen_lt continuous_const hcont
        have hpos : 0 < volume {w | (eLpNorm u₀ ⊤ volume).toReal < ‖u₀ w‖} :=
          hopen.measure_pos volume ⟨z, hlt⟩
        have hzero : volume {w | (eLpNorm u₀ ⊤ volume).toReal < ‖u₀ w‖} = 0 :=
          measure_mono_null (fun w hw ↦ not_le_of_gt hw) (ae_iff.mp hae)
        exact hpos.ne' hzero
      have hexp_bound : ∀ x : EuclideanSpace ℝ (Fin d),
          Real.exp (-Idiv (t, x)) ≤ Real.exp (∫ s in Set.Ioo 0 t, D s) := fun x ↦ by
        refine Real.exp_le_exp.mpr ?_
        have hdivX_cont : Continuous (fun s : ℝ ↦ divB s (X (t, x) s)) :=
          hdiv_cd.continuous.comp (continuous_id.prodMk
            (continuous_snd.comp ((ODE.continuous_globalSolution_apply V hV_lip (t, x)).comp
              (continuous_id.sub continuous_const))))
        have hI_eq : Idiv (t, x) = ∫ s in Set.Ioo 0 t, divB s (X (t, x) s) := by
          dsimp only [Idiv]
          rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
        rw [hI_eq, ← integral_neg]
        refine setIntegral_mono_ae_restrict
          (hdivX_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).neg
          (hD_int.mono_set (Set.Ioo_subset_Ioo_right ht.2)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (neg_le_abs _).trans (hdiv_le s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩ (X (t, x) s))
      have hpt_bound : ∀ x : EuclideanSpace ℝ (Fin d),
          ‖u t x‖ ≤
            Real.exp (∫ s in Set.Ioo 0 t, D s) * (eLpNorm u₀ ⊤ volume).toReal := fun x ↦ by
        dsimp only [u]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul (hexp_bound x) (hM_u₀ (Ψ t x)) (abs_nonneg _) (Real.exp_pos _).le
      have hut_meas : AEStronglyMeasurable (u t) volume :=
        (hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have htop_le : eLpNorm (u t) ⊤ volume ≤
          ENNReal.ofReal
            (Real.exp (∫ s in Set.Ioo 0 t, D s) * (eLpNorm u₀ ⊤ volume).toReal) := by
        rw [eLpNorm_exponent_top hut_meas]
        exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hpt_bound)
      refine htop_le.trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_toReal hu₀_mem.eLpNorm_lt_top.ne]
    · have h := eLpNorm_le_of_classical_continuity hT hB_cd hD_int hD_nn hdiv_le
        hu_cd hR_supp hpde hq1 hq_top ht
      simpa [funext hu_zero] using h
  -- Step 8: Weak continuity equation.
  refine ⟨u, hu_cd, hu_cs, hu_zero, hLp_bound, fun φ hφ ↦
    smooth_weak_continuity_of_pointwise_pde hB_cd hu_cd hpde φ hφ⟩

end SmoothContinuityExistence

end MeasureTheory.ContinuityTransportProof
