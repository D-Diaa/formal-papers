/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.PickBound
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SectionContinuity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Cheng–Yau–Li Completeness and Compact-Sublevel Equivalence

On a hyperbolic affine sphere `(M, g)` of dimension `n ≥ 1`, proves both completeness directions:
1. **Properness implies Riemannian completeness**
   (`IsHyperbolicAffineSphere.completeSpace_of_isProperMap`):
   from global convex section graphs (Theorem D + Theorem B), establishes Li–Cheng–Yau's global
   gradient bound `‖∇u‖ ≤ K * u` for `u(q) = ν p₀ (f q)` (exact Pick-vanishing identity
   for `n = 1`, and maximum principle on `(2 u p - u)^{2(n-1)} ‖∇u‖²` via Bochner and
   traceless Pick for `n ≥ 2`). Integrating along nearly minimizing `C¹` curves bounds `u`
   `dist p₀ ·`, so every metric closed ball lies in a compact sublevel closure, giving
   `ProperSpace M` and hence `CompleteSpace M`.
2. **Riemannian completeness implies compact section sublevels**
   (`IsHyperbolicAffineSphere.forall_isCompact_of_completeSpace`):
   if some sublevel closure fails to be compact, Theorem C yields a minimal non-compact threshold
   `C* > lam⁻¹`. Integrating the radial Blaschke speed identity along `s ↦ ψ (s • x)` on
   `[1/2, 1]` and bounding the endpoint conormal by `mul_conormal_imm_le_exp` yields a uniform
   distance bound on `U_{C*}`, contradicting non-compactness via Hopf–Rinow.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
  TauCeti.Manifold Topology
open scoped Bundle ContDiff ENNReal Manifold

noncomputable section

namespace TauCeti

section GradientCalculus

variable {n : ℕ} {M V : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Metric-compatibility identity: `⟪∇(‖∇u‖²), X⟫ = 2 Hess u (∇u, X)`. -/
private lemma inner_mgradient_norm_sq_mgradient_eq_two_mul_hessian
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)]
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u) (p : M)
    (X : TangentSpace (𝓡 n) p) :
    inner ℝ (mgradient (𝓡 n) (fun q ↦ ‖mgradient (𝓡 n) u q‖ ^ 2) p) X =
      2 * hessian (𝓡 n) u p (mgradient (𝓡 n) u p) X := by
  have _ : IsManifold (𝓡 n) (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡 n) 2 M)
  have hG : MDiffAt (T% (mgradient (𝓡 n) u)) p :=
    (contMDiffAt_mgradient (n := 1) ((hu p).of_le (by simp))).mdifferentiableAt (by simp)
  have hm := (isMetricCompatible_leviCivitaConnection (𝓡 n)).mvfderiv_inner_eq
    (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) X) hG hG
  have hfn : (fun q ↦ inner ℝ (mgradient (𝓡 n) u q) (mgradient (𝓡 n) u q)) =
      fun q ↦ ‖mgradient (𝓡 n) u q‖ ^ 2 := funext fun q ↦ real_inner_self_eq_norm_sq _
  rw [hfn, FiberBundle.extend_apply_self, ← inner_mgradient (I := 𝓡 n) X] at hm
  dsimp only at hm
  rw [FiberBundle.extend_apply_self, real_inner_comm (mgradient (𝓡 n) u p)] at hm
  rw [hessian_symm p ((hu p).of_le (by simp)), hessian_def,
    real_inner_comm (mgradient (𝓡 n) u p)]
  linarith

/-- Vector formula for `∇(‖∇u‖²)` when `u = φ ∘ f` on a hyperbolic affine sphere:
`∇(‖∇u‖²) = 2 A(∇u, ∇u) + (2 λ u) ∇u`. -/
private lemma mgradient_norm_sq_mgradient_comp_imm
    [T2Space M] {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (φ : StrongDual ℝ V) (p : M) :
    mgradient (𝓡 n) (fun q ↦ ‖mgradient (𝓡 n) (fun r ↦ φ (f r)) q‖ ^ 2) p =
      (2 : ℝ) • hS.pickTensor p (mgradient (𝓡 n) (fun r ↦ φ (f r)) p)
          (mgradient (𝓡 n) (fun r ↦ φ (f r)) p) +
        (2 * lam * φ (f p)) • mgradient (𝓡 n) (fun r ↦ φ (f r)) p := by
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) := hS.isContMDiffRiemannianBundle
  let u : M → ℝ := fun q ↦ φ (f q)
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u := φ.contDiff.contMDiff.comp hS.contMDiff_imm
  apply ext_inner_right ℝ
  intro X
  rw [inner_mgradient_norm_sq_mgradient_eq_two_mul_hessian hu p X,
    hS.hessian_comp_imm φ p (mgradient (𝓡 n) u p) X]
  have hdu : ∀ v : TangentSpace (𝓡 n) p,
      φ (mvfderiv (𝓡 n) f p v) = inner ℝ (mgradient (𝓡 n) u p) v := fun v ↦ by
    rw [inner_mgradient (I := 𝓡 n) (f := u) v]
    exact (φ.mvfderiv_comp_apply ((hS.contMDiff_imm p).mdifferentiableAt (by simp)) v).symm
  rw [hdu, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hsymm :
      inner ℝ (mgradient (𝓡 n) u p) (hS.pickTensor p (mgradient (𝓡 n) u p) X) =
        inner ℝ (hS.pickTensor p (mgradient (𝓡 n) u p) (mgradient (𝓡 n) u p)) X := by
    rw [real_inner_comm, hS.inner_pickTensor_symm p (mgradient (𝓡 n) u p) X, real_inner_comm]
  rw [hsymm]
  ring

/-- In dimension `n = 1`, the traceless Pick tensor vanishes identically. -/
private lemma pickTensor_eq_zero_of_dim_one
    {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn1 : n = 1)
    (p : M) (X Y : TangentSpace (𝓡 n) p) :
    hS.pickTensor p X Y = 0 := by
  subst hn1
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : M ↦ TangentSpace (𝓡 1) x) := hS.isContMDiffRiemannianBundle
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 1) p)
  have hdim1 : Module.finrank ℝ (TangentSpace (𝓡 1) p) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
  let i₀ : Fin (Module.finrank ℝ (TangentSpace (𝓡 1) p)) := ⟨0, by omega⟩
  have huniq : ∀ i : Fin (Module.finrank ℝ (TangentSpace (𝓡 1) p)), i = i₀ := fun i ↦
    Fin.ext (by omega)
  let e : TangentSpace (𝓡 1) p := b i₀
  have hrepr : ∀ v : TangentSpace (𝓡 1) p, v = inner ℝ e v • e := fun v ↦ by
    have h1 := (b.sum_repr' v).symm
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (huniq i) hi)
      (fun h ↦ absurd (Finset.mem_univ i₀) h)] at h1
    simpa only [real_inner_comm e v] using h1
  have htr : inner ℝ e (hS.pickTensor p X e) = 0 := by
    have h1 := LinearMap.trace_eq_sum_inner (hS.pickTensor p X).toLinearMap b
    rw [hS.trace_pickTensor p X, Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (huniq i) hi)
      (fun h ↦ absurd (Finset.mem_univ i₀) h)] at h1
    simpa only [ContinuousLinearMap.coe_coe] using h1.symm
  apply ext_inner_right ℝ
  intro Z
  rw [inner_zero_left]
  conv_lhs => rw [hrepr Y, hrepr Z]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm e (hS.pickTensor p X e), htr]
  ring

/-- Pure algebraic cancellation at the maximum point for the `n ≥ 2` Li–Cheng–Yau estimate. -/
private lemma max_point_algebra_bound
    {nr kr lam uq S hq lapH : ℝ} (hn_pos : 0 < nr) (hn1_pos : 0 < nr - 1)
    (hkr : kr = 2 * (nr - 1)) (hhq_pos : 0 < hq)
    (hsecond : S ^ 2 * lapH - kr * (kr + 1) * hq ^ 2 - kr * nr * lam * uq * S * hq ≤ 0)
    (hboch_ge : (nr / (nr - 1)) * (kr * hq - 2 * lam * uq * S) ^ 2 ≤ S ^ 2 * lapH) :
    hq ≤ (nr * (nr + 3) / (nr - 1)) * lam * uq * S := by
  have hdrop : (nr / (nr - 1)) * (kr ^ 2 * hq ^ 2 - 4 * kr * lam * uq * S * hq) ≤
      (nr / (nr - 1)) * (kr * hq - 2 * lam * uq * S) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (div_pos hn_pos hn1_pos).le
    nlinarith only [sq_nonneg (2 * lam * uq * S)]
  have hcomb : (nr / (nr - 1)) * (kr ^ 2 * hq ^ 2 - 4 * kr * lam * uq * S * hq) -
      kr * (kr + 1) * hq ^ 2 - kr * nr * lam * uq * S * hq ≤ 0 := by
    linarith only [hsecond, hboch_ge, hdrop]
  have hid : (nr / (nr - 1)) * (kr ^ 2 * hq ^ 2 - 4 * kr * lam * uq * S * hq) -
      kr * (kr + 1) * hq ^ 2 - kr * nr * lam * uq * S * hq =
      2 * (nr - 1) * hq ^ 2 - 2 * nr * (nr + 3) * lam * uq * S * hq := by
    rw [hkr]
    field_simp [hn1_pos.ne']
    ring
  have hquad : 2 * (nr - 1) * hq ^ 2 - 2 * nr * (nr + 3) * lam * uq * S * hq ≤ 0 := by
    linarith only [hcomb, hid]
  have hmul : hq * (2 * (nr - 1)) ≤ 2 * nr * (nr + 3) * lam * uq * S := by
    nlinarith only [hquad, hhq_pos]
  have hdiv := (le_div_iff₀ (show (0 : ℝ) < 2 * (nr - 1) by linarith only [hn1_pos])).mpr hmul
  have hsimp : 2 * nr * (nr + 3) * lam * uq * S / (2 * (nr - 1)) =
      (nr * (nr + 3) / (nr - 1)) * lam * uq * S := by
    field_simp [hn1_pos.ne']
  linarith only [hdiv, hsimp]

end GradientCalculus

section ProperImpliesComplete

variable {n : ℕ} {M V : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}

omit [FiniteDimensional ℝ V] in
/-- When `sectionMap p₀` is a global diffeomorphism with convex height `F = u ∘ ψ`, every
sublevel `{q | ν p₀ (f q) < C}` (`C > lam⁻¹`) is connected and coincides with
`sectionSublevel f ν p₀ C`. -/
theorem IsHyperbolicAffineSphere.sectionSublevel_eq_setOf_lt_of_global
    (hS : IsHyperbolicAffineSphere n f ν lam) (p₀ : M)
    {ψ : LinearMap.ker (ν p₀).toLinearMap → M}
    (hψ_sm : ContMDiff 𝓘(ℝ, LinearMap.ker (ν p₀).toLinearMap) (𝓡 n) ∞ ψ)
    (hψ_l : ∀ p : M, ψ (hS.sectionMap p₀ p) = p)
    (hF_conv : ConvexOn ℝ univ (fun y ↦ ν p₀ (f (ψ y))))
    {C : ℝ} (hC : lam⁻¹ < C) :
    sectionSublevel f ν p₀ C = {q : M | ν p₀ (f q) < C} := by
  refine Subset.antisymm (connectedComponentIn_subset _ _) fun q hq ↦ ?_
  let H := LinearMap.ker (ν p₀).toLinearMap
  let F : H → ℝ := fun y ↦ ν p₀ (f (ψ y))
  let y : H := hS.sectionMap p₀ q
  have hψ0 : ψ 0 = p₀ := by rw [← hS.sectionMap_self p₀, hψ_l p₀]
  have hF0 : F 0 = lam⁻¹ := by dsimp only [F]; rw [hψ0, hS.conormal_imm p₀]
  have hFy : F y = ν p₀ (f q) := by dsimp only [F, y]; rw [hψ_l q]
  have hsub :
      (fun t : ℝ ↦ ψ (t • y)) '' Icc (0 : ℝ) 1 ⊆ {r : M | ν p₀ (f r) < C} := by
    rintro _ ⟨t, ht, rfl⟩
    have hc : F (t • y) ≤ (1 - t) * F 0 + t * F y := by
      have h := (hF_conv.2 (mem_univ (0 : H)) (mem_univ y))
        (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
      simpa only [smul_zero, zero_add, smul_eq_mul] using h
    change F (t • y) < C
    have hlt : (1 - t) * F 0 + t * F y < C := by
      rw [hF0, hFy]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · have h1 : (1 - t) * lam⁻¹ ≤ (1 - t) * C :=
          mul_le_mul_of_nonneg_left hC.le (by linarith [ht.2])
        have h2 : t * ν p₀ (f q) < t * C := mul_lt_mul_of_pos_left hq ht_pos
        linarith
    exact hc.trans_lt hlt
  have hconn : IsPreconnected ((fun t : ℝ ↦ ψ (t • y)) '' Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).isPreconnected.image (fun t ↦ ψ (t • y))
      (hψ_sm.continuous.comp (continuous_id.smul continuous_const)).continuousOn
  have hp0_mem : p₀ ∈ (fun t : ℝ ↦ ψ (t • y)) '' Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hψ0]⟩
  have hq_mem : q ∈ (fun t : ℝ ↦ ψ (t • y)) '' Icc (0 : ℝ) 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [y, hψ_l q]⟩
  exact hconn.subset_connectedComponentIn hp0_mem hsub hq_mem

/-- Case `n = 1` of the global gradient bound: Pick vanishing yields `‖∇u‖ ≤ √lam * u`. -/
private lemma norm_mgradient_le_dim_one
    [ConnectedSpace M]
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn1 : n = 1) (p₀ : M)
    (hcomp : ∀ C : ℝ, lam⁻¹ < C → IsCompact (closure (sectionSublevel f ν p₀ C))) :
    ∀ p : M,
      ‖mgradient (𝓡 n) (fun q ↦ ν p₀ (f q)) p‖ ≤ Real.sqrt lam * ν p₀ (f p) := by
  subst hn1
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : M ↦ TangentSpace (𝓡 1) x) := hS.isContMDiffRiemannianBundle
  let _ : IsManifold (𝓡 1) (2 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨_, _, hu_ge, ψ, hψ_sm, hψ_l, _, _⟩ :=
    hS.globalSectionGraph_of_forall_isCompact le_rfl p₀ hcomp
  let u : M → ℝ := fun q ↦ ν p₀ (f q)
  have hu_sm : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ u :=
    (ν p₀).contDiff.contMDiff.comp hS.contMDiff_imm
  have hu_pos : ∀ q : M, 0 < u q := fun q ↦ (inv_pos.mpr hS.lam_pos).trans_le (hu_ge q)
  let h : M → ℝ := fun q ↦ ‖mgradient (𝓡 1) u q‖ ^ 2
  have hh_sm : ContMDiff (𝓡 1) 𝓘(ℝ) 2 h :=
    contMDiff_norm_sq_mgradient (n := 2) (hu_sm.of_le (by simp))
  let hlam_u2 : M → ℝ := fun q ↦ lam * u q ^ 2
  have hlam_sm : ContMDiff (𝓡 1) 𝓘(ℝ) 2 hlam_u2 :=
    contMDiff_const.mul ((hu_sm.of_le (by simp)).pow 2)
  let g : M → ℝ := fun q ↦ h q - hlam_u2 q
  have hg_sm : ContMDiff (𝓡 1) 𝓘(ℝ) 1 g :=
    (hh_sm.of_le (by simp)).sub (hlam_sm.of_le (by simp))
  have hgrad_g : ∀ q : M, mgradient (𝓡 1) g q = 0 := fun q ↦ by
    have h1 : mgradient (𝓡 1) h q = (2 * lam * u q) • mgradient (𝓡 1) u q := by
      have hv := mgradient_norm_sq_mgradient_comp_imm hS (ν p₀) q
      rw [pickTensor_eq_zero_of_dim_one hS rfl q, smul_zero, zero_add] at hv
      exact hv
    have h2 : mgradient (𝓡 1) hlam_u2 q = (2 * lam * u q) • mgradient (𝓡 1) u q := by
      have hd : HasDerivAt (fun t : ℝ ↦ lam * t ^ 2) (2 * lam * u q) (u q) :=
        ((hasDerivAt_pow 2 (u q)).const_mul lam).congr_deriv (by ring)
      exact mgradient_comp_hasDerivAt (I := 𝓡 1) (f := u) (g := fun t : ℝ ↦ lam * t ^ 2) hd
        ((hu_sm q).mdifferentiableAt (by simp))
    apply ext_inner_right ℝ
    intro X
    rw [inner_zero_left, inner_mgradient (I := 𝓡 1) X]
    have hsub : mvfderiv (𝓡 1) g q = mvfderiv (𝓡 1) h q - mvfderiv (𝓡 1) hlam_u2 q :=
      mvfderiv_sub ((hh_sm q).mdifferentiableAt (by simp))
        ((hlam_sm q).mdifferentiableAt (by simp))
    rw [hsub, sub_apply,
      ← inner_mgradient (I := 𝓡 1) (f := h) X,
      ← inner_mgradient (I := 𝓡 1) (f := hlam_u2) X, h1, h2, sub_self]
  let G : LinearMap.ker (ν p₀).toLinearMap → ℝ := g ∘ ψ
  have hG_diff : Differentiable ℝ G :=
    (contMDiff_iff_contDiff.mp (hg_sm.comp (hψ_sm.of_le (by simp)))).differentiable one_ne_zero
  have hG_fderiv : ∀ y : LinearMap.ker (ν p₀).toLinearMap, fderiv ℝ G y = 0 := fun y ↦ by
    ext v
    rw [zero_apply]
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
    have hfd : HasFDerivAt G (fderiv ℝ G y) (y + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact (hG_diff y).hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ G (y + t • v)) (fderiv ℝ G y v) 0 :=
      hfd.comp_hasDerivAt 0 hline
    let γ : ℝ → M := fun t ↦ ψ (y + t • v)
    have hγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ 0 :=
      (hψ_sm _).comp 0 ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ g (γ t))
        (mvfderiv (𝓡 1) g (γ 0) (curveVelocity (𝓡 1) γ 0)) 0 :=
      hasDerivAt_comp_curve ((hg_sm (γ 0)).mdifferentiableAt one_ne_zero)
        (hasMFDerivAt_curveVelocity (hγ_sm.mdifferentiableAt (by simp)))
    have hmv : mvfderiv (𝓡 1) g (γ 0) = 0 :=
      (mgradient_eq_zero_iff (I := 𝓡 1)).mp (hgrad_g (γ 0))
    rw [hmv, zero_apply] at h2
    exact h1.unique h2
  have hψ0 : ψ 0 = p₀ := by rw [← hS.sectionMap_self p₀, hψ_l p₀]
  have hmin_p₀ : IsLocalMin u p₀ :=
    Filter.Eventually.of_forall fun q ↦ by
      change u p₀ ≤ u q; dsimp only [u]; rw [hS.conormal_imm p₀]; exact hu_ge q
  have hgrad_p₀ : mgradient (𝓡 1) u p₀ = 0 :=
    (mgradient_eq_zero_iff (I := 𝓡 1)).mpr
      (mem_criticalPoints.mp (hmin_p₀.mem_criticalPoints (I := 𝓡 1)))
  have hgp₀ : g p₀ ≤ 0 := by
    dsimp only [g, h, hlam_u2]
    rw [hgrad_p₀, norm_zero, zero_pow two_ne_zero, zero_sub]
    nlinarith only [hS.lam_pos, sq_nonneg (u p₀)]
  intro p
  have hconst : g p = g p₀ := by
    have hc := is_const_of_fderiv_eq_zero hG_diff hG_fderiv (hS.sectionMap p₀ p) 0
    simpa only [G, Function.comp_apply, hψ_l p, hψ0] using hc
  have hsq : ‖mgradient (𝓡 1) u p‖ ^ 2 ≤ (Real.sqrt lam * u p) ^ 2 := by
    have hle : h p ≤ lam * u p ^ 2 := by
      dsimp only [g, hlam_u2] at hconst; linarith only [hconst, hgp₀]
    rw [mul_pow, Real.sq_sqrt hS.lam_pos.le]
    exact hle
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg lam) (hu_pos p).le)] at hrt

/-- Case `2 ≤ n` of the global gradient bound via the maximum principle on
`(2 u p - u)^{2(n-1)} ‖∇u‖²`. -/
private lemma norm_mgradient_le_dim_ge_two
    [ConnectedSpace M]
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn2 : 2 ≤ n) (p₀ : M)
    (hcomp : ∀ C : ℝ, lam⁻¹ < C → IsCompact (closure (sectionSublevel f ν p₀ C))) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ p : M, ‖mgradient (𝓡 n) (fun q ↦ ν p₀ (f q)) p‖ ≤ K * ν p₀ (f p) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) := hS.isContMDiffRiemannianBundle
  let _ : IsManifold (𝓡 n) (2 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hn : 1 ≤ n := by omega
  obtain ⟨_, _, hu_ge, ψ, hψ_sm, hψ_l, _, hF_conv⟩ :=
    hS.globalSectionGraph_of_forall_isCompact hn p₀ hcomp
  let u : M → ℝ := fun q ↦ ν p₀ (f q)
  have hu_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u :=
    (ν p₀).contDiff.contMDiff.comp hS.contMDiff_imm
  have hu_pos : ∀ q : M, 0 < u q := fun q ↦ (inv_pos.mpr hS.lam_pos).trans_le (hu_ge q)
  let h : M → ℝ := fun q ↦ ‖mgradient (𝓡 n) u q‖ ^ 2
  have hh_sm : ContMDiff (𝓡 n) 𝓘(ℝ) 2 h :=
    contMDiff_norm_sq_mgradient (n := 2) (hu_sm.of_le (by simp))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  let k : ℕ := 2 * (n - 1)
  have hk2 : 2 ≤ k := by omega
  have hkr : (k : ℝ) = 2 * ((n : ℝ) - 1) := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa only [Nat.cast_one] using Nat.cast_sub hn
    dsimp only [k]
    rw [Nat.cast_mul, Nat.cast_ofNat, hsub]
  let K : ℝ := Real.sqrt (2 ^ (k + 2) * ((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam)
  refine ⟨K, Real.sqrt_nonneg _, fun p ↦ ?_⟩
  by_cases hhp : h p = 0
  · have hz : ‖mgradient (𝓡 n) u p‖ = 0 := by
      dsimp only [h] at hhp; exact sq_eq_zero_iff.mp hhp
    rw [hz]
    exact mul_nonneg (Real.sqrt_nonneg _) (hu_pos p).le
  have hhp_pos : 0 < h p := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hhp)
  let C : ℝ := 2 * u p
  have hC_gt : lam⁻¹ < C := by
    dsimp only [C]; linarith only [hu_ge p, inv_pos.mpr hS.lam_pos]
  let U : Set M := sectionSublevel f ν p₀ C
  have hU_eq : U = {r : M | u r < C} :=
    hS.sectionSublevel_eq_setOf_lt_of_global p₀ hψ_sm hψ_l hF_conv hC_gt
  have hpU : p ∈ U := by rw [hU_eq]; change u p < 2 * u p; linarith only [hu_pos p]
  let ψ_pow : ℝ → ℝ := fun t ↦ (C - t) ^ k
  let f_pow : M → ℝ := ψ_pow ∘ u
  let Φ : M → ℝ := f_pow * h
  have hψ_cd : ContDiff ℝ 2 ψ_pow := (contDiff_const.sub contDiff_id).pow k
  have hf_sm : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f_pow :=
    hψ_cd.contMDiff.comp (hu_sm.of_le (by simp))
  have hΦ_sm : ContMDiff (𝓡 n) 𝓘(ℝ) 2 Φ := hf_sm.mul hh_sm
  obtain ⟨q, hq_cl, hq_max⟩ :=
    (hcomp C hC_gt).exists_isMaxOn ⟨p, subset_closure hpU⟩ hΦ_sm.continuous.continuousOn
  have hΦp : Φ p = u p ^ k * h p := by
    dsimp only [Φ, f_pow, ψ_pow, C, Pi.mul_apply, Function.comp_apply]
    ring
  have hΦp_pos : 0 < Φ p := by rw [hΦp]; exact mul_pos (pow_pos (hu_pos p) k) hhp_pos
  have hΦq_ge : Φ p ≤ Φ q := hq_max (subset_closure hpU)
  have hΦq_pos : 0 < Φ q := hΦp_pos.trans_le hΦq_ge
  have huq_le : u q ≤ C := hS.closure_sectionSublevel_le p₀ hq_cl
  let S : ℝ := C - u q
  have hS_pos : 0 < S := by
    by_contra hle; push Not at hle
    have hS0 : S = 0 := le_antisymm hle (sub_nonneg.mpr huq_le)
    have hΦ0 : Φ q = 0 := by
      change S ^ k * h q = 0
      rw [hS0, zero_pow (by omega : k ≠ 0), zero_mul]
    linarith only [hΦq_pos, hΦ0]
  have hhq_pos : 0 < h q := by
    by_contra hle; push Not at hle
    have hhq0 : h q = 0 := le_antisymm hle (sq_nonneg _)
    have hΦ0 : Φ q = 0 := by change S ^ k * h q = 0; rw [hhq0, mul_zero]
    linarith only [hΦq_pos, hΦ0]
  have hqU : q ∈ U := by
    rw [hU_eq]; change u q < C; dsimp only [S] at hS_pos; linarith only [hS_pos]
  have hlocMax : IsLocalMax Φ q :=
    hq_max.isLocalMax (mem_of_superset ((hS.isOpen_sectionSublevel p₀ C).mem_nhds hqU)
      subset_closure)
  let X : TangentSpace (𝓡 n) q := mgradient (𝓡 n) u q
  have hX_ne : X ≠ 0 := fun h0 ↦ by
    have hzero : h q = 0 := by
      dsimp only [h]; change ‖X‖ ^ 2 = 0; rw [h0, norm_zero, zero_pow two_ne_zero]
    linarith only [hhq_pos, hzero]
  have hX_norm_sq : ‖X‖ ^ 2 = h q := rfl
  -- Derivatives of `ψ_pow t = (C - t) ^ k`
  have hd1 : ∀ t : ℝ, HasDerivAt ψ_pow (-(k : ℝ) * (C - t) ^ (k - 1)) t := fun t ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ C - r) (-1) t :=
      (hasDerivAt_const t C).sub (hasDerivAt_id' t) |>.congr_deriv (by ring)
    exact ((hasDerivAt_pow k (C - t)).comp t hsub).congr_deriv (by ring)
  have hderiv1 : deriv ψ_pow = fun t : ℝ ↦ -(k : ℝ) * (C - t) ^ (k - 1) :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : HasDerivAt (deriv ψ_pow) ((k : ℝ) * ((k : ℝ) - 1) * S ^ (k - 2)) (u q) := by
    rw [hderiv1]
    have hsub : HasDerivAt (fun r : ℝ ↦ C - r) (-1) (u q) :=
      (hasDerivAt_const (u q) C).sub (hasDerivAt_id' (u q)) |>.congr_deriv (by ring)
    have hpow := ((hasDerivAt_pow (k - 1) S).comp (u q) hsub).const_mul (-(k : ℝ))
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa only [Nat.cast_one] using Nat.cast_sub (by omega : 1 ≤ k)
    have hk2_eq : k - 1 - 1 = k - 2 := by omega
    rw [hk1_cast, hk2_eq] at hpow
    exact hpow.congr_deriv (by ring)
  -- First-order optimality: `S • ∇h q = (k * h q) • X`
  have hgrad_f : mgradient (𝓡 n) f_pow q = (-(k : ℝ) * S ^ (k - 1)) • X :=
    mgradient_comp_hasDerivAt (I := 𝓡 n) (f := u) (g := ψ_pow) (hd1 (u q))
      ((hu_sm q).mdifferentiableAt (by simp))
  have hgrad_Φ : mgradient (𝓡 n) Φ q = 0 :=
    (mgradient_eq_zero_iff (I := 𝓡 n)).mpr
      (mem_criticalPoints.mp (hlocMax.mem_criticalPoints (I := 𝓡 n)))
  have hfirst_raw : S ^ k • mgradient (𝓡 n) h q +
      (h q * (-(k : ℝ) * S ^ (k - 1))) • X = 0 := by
    have hm := congrFun (mgradient_mul (I := 𝓡 n)
      (hf_sm.mdifferentiable (by simp)) (hh_sm.mdifferentiable (by simp))) q
    change mgradient (𝓡 n) Φ q =
      f_pow q • mgradient (𝓡 n) h q + h q • mgradient (𝓡 n) f_pow q at hm
    rw [hgrad_Φ, hgrad_f, smul_smul] at hm
    exact hm.symm
  have hSk_eq : S ^ k = S ^ (k - 1) * S := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hSk1_eq : S ^ (k - 1) = S ^ (k - 2) * S := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
  have hSk_eq2 : S ^ k = S ^ (k - 2) * S ^ 2 := by rw [hSk_eq, hSk1_eq]; ring
  have hS_grad_h : S • mgradient (𝓡 n) h q = ((k : ℝ) * h q) • X := by
    have hfactor :
        S ^ (k - 1) • (S • mgradient (𝓡 n) h q - ((k : ℝ) * h q) • X) = 0 := by
      rw [smul_sub, smul_smul, smul_smul, ← hSk_eq]
      have h1 : (S ^ (k - 1) * ((k : ℝ) * h q)) = -(h q * (-(k : ℝ) * S ^ (k - 1))) := by ring
      rw [h1, neg_smul, sub_neg_eq_add]
      exact hfirst_raw
    have hzero := (smul_eq_zero.mp hfactor).resolve_left (pow_pos hS_pos (k - 1)).ne'
    exact sub_eq_zero.mp hzero
  -- Extract `2 * S * ⟪A(X, X), X⟫ = k * h q ^ 2 - 2 * lam * u q * S * h q`
  have hpick_inner : 2 * S * inner ℝ (hS.pickTensor q X X) X =
      (k : ℝ) * h q ^ 2 - 2 * lam * u q * S * h q := by
    have hv := mgradient_norm_sq_mgradient_comp_imm hS (ν p₀) q
    have hinner := congrArg (fun v : TangentSpace (𝓡 n) q ↦ inner ℝ v X) hS_grad_h
    rw [real_inner_smul_left, real_inner_smul_left, hv, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hX_norm_sq]
      at hinner
    change S * (2 * inner ℝ (hS.pickTensor q X X) X + 2 * lam * u q * h q) =
      (k : ℝ) * h q * h q at hinner
    linarith only [hinner]
  have hinner_grad : S * inner ℝ X (mgradient (𝓡 n) h q) = (k : ℝ) * h q ^ 2 := by
    have h1 :
        inner ℝ X (S • mgradient (𝓡 n) h q) = inner ℝ X (((k : ℝ) * h q) • X) :=
      congrArg (inner ℝ X) hS_grad_h
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hX_norm_sq]
      at h1
    linarith only [h1]
  -- Second-order optimality: `laplaceBeltrami Φ q ≤ 0`
  have hlap_Φ : laplaceBeltrami (𝓡 n) Φ q ≤ 0 :=
    laplaceBeltrami_nonpos_of_isLocalMax (hΦ_sm q) hlocMax
  rw [laplaceBeltrami_mul (I := 𝓡 n) hf_sm hh_sm q] at hlap_Φ
  have hlap_f : laplaceBeltrami (𝓡 n) f_pow q =
      -(k : ℝ) * S ^ (k - 1) * ((n : ℝ) * lam * u q) +
        (k : ℝ) * ((k : ℝ) - 1) * S ^ (k - 2) * h q := by
    rw [laplaceBeltrami_comp (I := 𝓡 n) isOpen_univ hψ_cd.contDiffOn
      (hu_sm.of_le (by simp)) (fun _ ↦ mem_univ _) q,
      (hd1 (u q)).deriv, hd2.deriv, hS.laplaceBeltrami_comp_imm (ν p₀) q]
  have hcross : 2 * inner ℝ (mgradient (𝓡 n) f_pow q) (mgradient (𝓡 n) h q) =
      S ^ (k - 2) * (-2 * (k : ℝ) ^ 2 * h q ^ 2) := by
    rw [hgrad_f, real_inner_smul_left, hSk1_eq]
    have hrew : 2 * (-(k : ℝ) * (S ^ (k - 2) * S) * inner ℝ X (mgradient (𝓡 n) h q)) =
        -2 * (k : ℝ) * S ^ (k - 2) * (S * inner ℝ X (mgradient (𝓡 n) h q)) := by ring
    rw [hrew, hinner_grad]
    ring
  have hsecond : S ^ 2 * laplaceBeltrami (𝓡 n) h q -
      (k : ℝ) * ((k : ℝ) + 1) * h q ^ 2 -
      (k : ℝ) * (n : ℝ) * lam * u q * S * h q ≤ 0 := by
    have hrew : f_pow q * laplaceBeltrami (𝓡 n) h q +
        2 * inner ℝ (mgradient (𝓡 n) f_pow q) (mgradient (𝓡 n) h q) +
        h q * laplaceBeltrami (𝓡 n) f_pow q =
        S ^ (k - 2) * (S ^ 2 * laplaceBeltrami (𝓡 n) h q -
          (k : ℝ) * ((k : ℝ) + 1) * h q ^ 2 -
          (k : ℝ) * (n : ℝ) * lam * u q * S * h q) := by
      change S ^ k * laplaceBeltrami (𝓡 n) h q + _ + _ = _
      rw [hSk_eq2, hcross, hlap_f, hSk1_eq]
      ring
    exact nonpos_of_mul_nonpos_right (by linarith only [hlap_Φ, hrew]) (pow_pos hS_pos (k - 2))
  -- Substitute Bochner + traceless Pick lower bound into `hsecond`
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) q)
  have hboch_ge : ((n : ℝ) / ((n : ℝ) - 1)) *
      ((k : ℝ) * h q - 2 * lam * u q * S) ^ 2 ≤ S ^ 2 * laplaceBeltrami (𝓡 n) h q := by
    have hboch := hS.laplaceBeltrami_norm_sq_mgradient_comp_imm (ν p₀) q b
    have hpick := hS.traceless_pick_sq_ge hn2 q b hX_ne
    have hlap_ge : 4 * (((n : ℝ) / ((n : ℝ) - 1)) *
        inner ℝ (hS.pickTensor q X X) X ^ 2 / ‖X‖ ^ 4) ≤
        laplaceBeltrami (𝓡 n) h q := by
      have hpos1 : 0 ≤ 2 * lam * h q :=
        mul_nonneg (mul_nonneg zero_le_two hS.lam_pos.le) (sq_nonneg _)
      have hpos2 : 0 ≤ 2 * (n : ℝ) * lam ^ 2 * u q ^ 2 := by positivity
      change _ ≤ laplaceBeltrami (𝓡 n) (fun r ↦ ‖mgradient (𝓡 n) u r‖ ^ 2) q
      rw [hboch]
      change _ ≤ 2 * lam * h q + 2 * (n : ℝ) * lam ^ 2 * u q ^ 2 +
        4 * ∑ i, ‖hS.pickTensor q X (b i)‖ ^ 2
      linarith only [hpick, hpos1, hpos2]
    have hmul := mul_le_mul_of_nonneg_left hlap_ge (sq_nonneg S)
    have hEq : S ^ 2 * (4 * (((n : ℝ) / ((n : ℝ) - 1)) *
        inner ℝ (hS.pickTensor q X X) X ^ 2 / ‖X‖ ^ 4)) =
        ((n : ℝ) / ((n : ℝ) - 1)) * ((k : ℝ) * h q - 2 * lam * u q * S) ^ 2 := by
      have hX4 : ‖X‖ ^ 4 = h q ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hX_norm_sq]
      have hsq_id : S ^ 2 * (4 * inner ℝ (hS.pickTensor q X X) X ^ 2) =
          (2 * S * inner ℝ (hS.pickTensor q X X) X) ^ 2 := by ring
      rw [hX4]
      have hdiv : ((k : ℝ) * h q ^ 2 - 2 * lam * u q * S * h q) ^ 2 / h q ^ 2 =
          ((k : ℝ) * h q - 2 * lam * u q * S) ^ 2 := by
        field_simp [hhq_pos.ne']
      calc S ^ 2 * (4 * (((n : ℝ) / ((n : ℝ) - 1)) *
            inner ℝ (hS.pickTensor q X X) X ^ 2 / h q ^ 2))
          = ((n : ℝ) / ((n : ℝ) - 1)) *
              (S ^ 2 * (4 * inner ℝ (hS.pickTensor q X X) X ^ 2) / h q ^ 2) := by ring
        _ = ((n : ℝ) / ((n : ℝ) - 1)) *
              ((2 * S * inner ℝ (hS.pickTensor q X X) X) ^ 2 / h q ^ 2) := by rw [hsq_id]
        _ = ((n : ℝ) / ((n : ℝ) - 1)) *
              (((k : ℝ) * h q ^ 2 - 2 * lam * u q * S * h q) ^ 2 / h q ^ 2) := by
            rw [hpick_inner]
        _ = ((n : ℝ) / ((n : ℝ) - 1)) * ((k : ℝ) * h q - 2 * lam * u q * S) ^ 2 := by
            rw [hdiv]
    linarith only [hmul, hEq]
  have hhq_bound : h q ≤ ((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam * u q * S :=
    max_point_algebra_bound hn_pos hn1_pos hkr hhq_pos hsecond hboch_ge
  -- Deduce `h p ≤ K² (u p)²` from `Φ p ≤ Φ q`
  have hS_le : S ≤ 2 * u p := by dsimp only [S, C]; linarith only [hu_pos q]
  have hΦq_le : Φ q ≤ 2 ^ (k + 2) * ((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam *
      u p ^ (k + 2) := by
    have h1 :
        Φ q ≤ S ^ k * (((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam * u q * S) := by
      change S ^ k * h q ≤ _
      exact mul_le_mul_of_nonneg_left hhq_bound (pow_pos hS_pos k).le
    have h2 : S ^ (k + 1) ≤ (2 * u p) ^ (k + 1) := pow_le_pow_left₀ hS_pos.le hS_le (k + 1)
    have h3 : S ^ (k + 1) * u q ≤ (2 * u p) ^ (k + 2) := by
      calc S ^ (k + 1) * u q ≤ (2 * u p) ^ (k + 1) * (2 * u p) :=
            mul_le_mul h2 huq_le (hu_pos q).le
              (pow_nonneg (by linarith only [hu_pos p]) (k + 1))
        _ = (2 * u p) ^ (k + 2) := by rw [← pow_succ]
    have hcoef : 0 ≤ ((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam := by
      have : 0 < (n : ℝ) + 3 := by linarith only [hn_pos]
      exact mul_nonneg (div_nonneg (mul_nonneg hn_pos.le this.le) hn1_pos.le) hS.lam_pos.le
    calc Φ q
        ≤ (((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam) * (S ^ (k + 1) * u q) := by
          have hpow : S ^ k * (((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam * u q * S) =
              (((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam) * (S ^ (k + 1) * u q) := by
            rw [pow_succ]; ring
          linarith only [h1, hpow]
      _ ≤ (((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam) * (2 * u p) ^ (k + 2) :=
          mul_le_mul_of_nonneg_left h3 hcoef
      _ = 2 ^ (k + 2) * ((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam *
            u p ^ (k + 2) := by
          rw [mul_pow]; ring
  have hhp_le : h p ≤ K ^ 2 * u p ^ 2 := by
    have hK_nn : 0 ≤ 2 ^ (k + 2) * ((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam := by
      have : 0 < (n : ℝ) + 3 := by linarith only [hn_pos]
      exact mul_nonneg (mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg hn_pos.le this.le) hn1_pos.le)) hS.lam_pos.le
    have hKsq : K ^ 2 = 2 ^ (k + 2) * ((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam :=
      Real.sq_sqrt hK_nn
    have hmul : u p ^ k * h p ≤ u p ^ k * (K ^ 2 * u p ^ 2) := by
      rw [hKsq]
      have hpow : u p ^ k * (2 ^ (k + 2) * ((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam *
          u p ^ 2) = 2 ^ (k + 2) * ((n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) - 1)) * lam *
          u p ^ (k + 2) := by rw [pow_add]; ring
      linarith only [hΦp, hΦq_ge, hΦq_le, hpow]
    exact le_of_mul_le_mul_left hmul (pow_pos (hu_pos p) k)
  have hrt := Real.sqrt_le_sqrt (show ‖mgradient (𝓡 n) u p‖ ^ 2 ≤ (K * u p) ^ 2 by
    rw [mul_pow]; exact hhp_le)
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (hu_pos p).le)] at hrt

/-- **Li–Cheng–Yau global gradient estimate** for `u(q) = ν p₀ (f q)` when all sublevels have
compact closure: there exists `K ≥ 0` such that `‖∇u q‖ ≤ K * u q` for every `q : M`. -/
private lemma exists_norm_mgradient_le_mul_of_forall_isCompact
    [ConnectedSpace M]
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) (p₀ : M)
    (hcomp : ∀ C : ℝ, lam⁻¹ < C → IsCompact (closure (sectionSublevel f ν p₀ C))) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ p : M, ‖mgradient (𝓡 n) (fun q ↦ ν p₀ (f q)) p‖ ≤ K * ν p₀ (f p) := by
  by_cases hn1 : n = 1
  · exact ⟨Real.sqrt lam, Real.sqrt_nonneg lam, norm_mgradient_le_dim_one hS hn1 p₀ hcomp⟩
  · exact norm_mgradient_le_dim_ge_two hS (by omega) p₀ hcomp

/-- **Direction 1 (Properness implies completeness)**: on a connected hyperbolic affine sphere
of dimension `n ≥ 1`, if the immersion `f : M → V` is proper, then `(M, g)` is complete. -/
theorem IsHyperbolicAffineSphere.completeSpace_of_isProperMap
    [ConnectedSpace M] [IsRiemannianManifold (𝓡 n) M]
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n)
    (hprop : IsProperMap f) :
    CompleteSpace M := by
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) := hS.isContMDiffRiemannianBundle
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  obtain ⟨p₀⟩ := (inferInstance : Nonempty M)
  have hcomp := hS.forall_isCompact_of_isProperMap hn p₀ hprop
  obtain ⟨_, _, hu_ge, ψ, hψ_sm, hψ_l, _, hF_conv⟩ :=
    hS.globalSectionGraph_of_forall_isCompact hn p₀ hcomp
  obtain ⟨K, hK_nn, hgrad⟩ :=
    exists_norm_mgradient_le_mul_of_forall_isCompact hS hn p₀ hcomp
  let u : M → ℝ := fun q ↦ ν p₀ (f q)
  have hu_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u :=
    (ν p₀).contDiff.contMDiff.comp hS.contMDiff_imm
  have hu_pos : ∀ q : M, 0 < u q := fun q ↦ (inv_pos.mpr hS.lam_pos).trans_le (hu_ge q)
  -- Integrate `‖∇u‖ ≤ K u` along nearly minimizing `C¹` curves to get
  -- `u p ≤ lam⁻¹ * exp (K * (dist p₀ p + 1))`.
  have hu_exp : ∀ p : M, u p ≤ lam⁻¹ * Real.exp (K * (dist p₀ p + 1)) := fun p ↦ by
    let r : ℝ := dist p₀ p + 1
    have hr : dist p₀ p < r := by dsimp only [r]; linarith
    have hr_pos : 0 < r := by dsimp only [r]; linarith [dist_nonneg (x := p₀) (y := p)]
    obtain ⟨γ, hγ0, hγ1, hγ_sm, hlen⟩ :=
      IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := 𝓡 n) hr
    have hlog_cd : ContDiffOn ℝ 1 (fun t : ℝ ↦ Real.log (u (γ t))) (Icc 0 1) := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (u ∘ γ) (Icc 0 1) :=
        (hu_sm.of_le (by simp)).comp_contMDiffOn hγ_sm
      exact (contMDiffOn_iff_contDiffOn.mp h1).log fun t _ ↦ (hu_pos (γ t)).ne'
    let g' : ℝ → ℝ := derivWithin (fun t : ℝ ↦ Real.log (u (γ t))) (Icc 0 1)
    have hg'_cont : ContinuousOn g' (Icc 0 1) :=
      hlog_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hg'_int : IntervalIntegrable g' volume 0 1 :=
      hg'_cont.intervalIntegrable_of_Icc zero_le_one
    have hlog_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.log (u (γ s))) (g' t) t ∧
          g' t ≤ K * ‖curveVelocityWithin (𝓡 n) γ (Icc 0 1) t‖ := fun t ht ↦ by
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 γ t := hγ_sm.contMDiffAt hnhds
      have hdu : HasDerivAt (u ∘ γ)
          (mvfderiv (𝓡 n) u (γ t) (curveVelocity (𝓡 n) γ t)) t :=
        TauCeti.Manifold.hasDerivAt_comp_curve ((hu_sm (γ t)).mdifferentiableAt (by simp))
          (hasMFDerivAt_curveVelocity (hγ_at.mdifferentiableAt one_ne_zero))
      have hdlog : HasDerivAt (fun s : ℝ ↦ Real.log (u (γ s)))
          (mvfderiv (𝓡 n) u (γ t) (curveVelocity (𝓡 n) γ t) / u (γ t)) t :=
        hdu.log (hu_pos (γ t)).ne'
      have hg'_eq : g' t = mvfderiv (𝓡 n) u (γ t) (curveVelocity (𝓡 n) γ t) / u (γ t) := by
        dsimp only [g']
        rw [derivWithin_of_mem_nhds hnhds, hdlog.deriv]
      refine ⟨hg'_eq.symm ▸ hdlog, ?_⟩
      rw [hg'_eq, curveVelocityWithin_of_mem_nhds hnhds,
        ← inner_mgradient (I := 𝓡 n) (f := u) (curveVelocity (𝓡 n) γ t)]
      have hcs : inner ℝ (mgradient (𝓡 n) u (γ t)) (curveVelocity (𝓡 n) γ t) ≤
          ‖mgradient (𝓡 n) u (γ t)‖ * ‖curveVelocity (𝓡 n) γ t‖ :=
        real_inner_le_norm _ _
      have hbd : ‖mgradient (𝓡 n) u (γ t)‖ * ‖curveVelocity (𝓡 n) γ t‖ ≤
          K * u (γ t) * ‖curveVelocity (𝓡 n) γ t‖ :=
        mul_le_mul_of_nonneg_right (hgrad (γ t)) (norm_nonneg _)
      rw [div_le_iff₀ (hu_pos (γ t))]
      nlinarith only [hcs, hbd]
    have hftc : ∫ t in (0 : ℝ)..1, g' t = Real.log (u p) - Real.log (u p₀) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        hlog_cd.continuousOn (fun t ht ↦ (hlog_deriv t ht).1) hg'_int
      simpa only [hγ0, hγ1] using h
    have hU01 : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) :=
      uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)
    have hspeed_cont : ContinuousOn
        (fun t : ℝ ↦ ‖curveVelocityWithin (𝓡 n) γ (Icc 0 1) t‖) (Icc 0 1) :=
      hγ_sm.continuousOn_norm_curveVelocityWithin hU01
    have hspeed_int : IntervalIntegrable
        (fun t : ℝ ↦ K * ‖curveVelocityWithin (𝓡 n) γ (Icc 0 1) t‖) volume 0 1 :=
      (continuousOn_const.mul hspeed_cont).intervalIntegrable_of_Icc zero_le_one
    have hmono : ∫ t in (0 : ℝ)..1, g' t ≤
        ∫ t in (0 : ℝ)..1, K * ‖curveVelocityWithin (𝓡 n) γ (Icc 0 1) t‖ :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hg'_int hspeed_int
        fun t ht ↦ (hlog_deriv t ht).2
    have hlen_eq : pathELength (𝓡 n) γ 0 1 =
        ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖curveVelocityWithin (𝓡 n) γ (Icc 0 1) t‖) :=
      hγ_sm.pathELength_eq_ofReal_integral_norm_curveVelocityWithin Subset.rfl
    have hint_le :
        ∫ t in (0 : ℝ)..1, ‖curveVelocityWithin (𝓡 n) γ (Icc 0 1) t‖ ≤ r := by
      rw [hlen_eq] at hlen
      exact ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hlen).le
    have hlog_le : Real.log (u p) - Real.log lam⁻¹ ≤ K * r := by
      have hu0 : u p₀ = lam⁻¹ := hS.conormal_imm p₀
      rw [hu0] at hftc
      rw [intervalIntegral.integral_const_mul] at hmono
      have hmul := mul_le_mul_of_nonneg_left hint_le hK_nn
      linarith only [hftc, hmono, hmul]
    have hexp := Real.exp_le_exp.mpr
      (show Real.log (u p) ≤ Real.log lam⁻¹ + K * r by linarith only [hlog_le])
    rw [Real.exp_log (hu_pos p), Real.exp_add, Real.exp_log (inv_pos.mpr hS.lam_pos)] at hexp
    exact hexp
  -- Every closed ball lies inside a compact sublevel closure, so `M` is proper, hence complete.
  let _ : ProperSpace M := ⟨fun x R ↦ by
    let C : ℝ := lam⁻¹ * Real.exp (K * (dist p₀ x + max R 0 + 1)) + 1
    have hC_gt : lam⁻¹ < C := by
      dsimp only [C]
      have harg : 0 ≤ K * (dist p₀ x + max R 0 + 1) :=
        mul_nonneg hK_nn (by linarith [dist_nonneg (x := p₀) (y := x), le_max_right R 0])
      have hexp : 1 ≤ Real.exp (K * (dist p₀ x + max R 0 + 1)) := Real.one_le_exp harg
      nlinarith only [hexp, inv_pos.mpr hS.lam_pos]
    have hsub : Metric.closedBall x R ⊆ closure (sectionSublevel f ν p₀ C) := by
      intro q hq
      apply subset_closure
      rw [hS.sectionSublevel_eq_setOf_lt_of_global p₀ hψ_sm hψ_l hF_conv hC_gt]
      have hdist : dist p₀ q ≤ dist p₀ x + max R 0 := by
        have h1 : dist q x ≤ R := Metric.mem_closedBall.mp hq
        have h2 : dist p₀ q ≤ dist p₀ x + dist x q := dist_triangle p₀ x q
        rw [dist_comm] at h1
        linarith only [h1, h2, le_max_left R 0]
      have hexp_le : Real.exp (K * (dist p₀ q + 1)) ≤
          Real.exp (K * (dist p₀ x + max R 0 + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hdist]) hK_nn)
      have huq : u q ≤ lam⁻¹ * Real.exp (K * (dist p₀ x + max R 0 + 1)) :=
        (hu_exp q).trans (mul_le_mul_of_nonneg_left hexp_le (inv_pos.mpr hS.lam_pos).le)
      change u q < C
      dsimp only [C]
      linarith only [huq]
    exact (hcomp C hC_gt).of_isClosed_subset Metric.isClosed_closedBall hsub⟩
  exact complete_of_proper

end ProperImpliesComplete

section CompleteImpliesCompactSublevels

variable {n : ℕ} {M V : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}

/-- **Direction 2 (Completeness implies compact section sublevels)**: on a complete hyperbolic
affine sphere of dimension `n ≥ 1`, every section sublevel closure
`closure (sectionSublevel f ν p₀ C)` (`C > lam⁻¹`) is compact. -/
theorem IsHyperbolicAffineSphere.forall_isCompact_of_completeSpace
    [CompleteSpace M] [IsRiemannianManifold (𝓡 n) M]
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) (p₀ : M) :
    ∀ C : ℝ, lam⁻¹ < C → IsCompact (closure (sectionSublevel f ν p₀ C)) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) := hS.isContMDiffRiemannianBundle
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  by_contra hnot
  obtain ⟨C_star, hC_star_gt, hnot_comp, hlt_comp, _, hΩ_o, hconv, hbds,
      ψ, hψ_sm, hψ_l, hψ_r⟩ :=
    hS.sectionGraph_sup_of_not_forall_isCompact hn p₀ hnot
  let H := LinearMap.ker (ν p₀).toLinearMap
  let proj := hS.sectionMap p₀
  let U := sectionSublevel f ν p₀ C_star
  let Ω := proj '' U
  let F : H → ℝ := fun y ↦ ν p₀ (f (ψ y))
  have h0_Ω : (0 : H) ∈ Ω :=
    ⟨p₀, hS.mem_sectionSublevel_self p₀ hC_star_gt, hS.sectionMap_self p₀⟩
  have hψ0 : ψ 0 = p₀ := by
    have := hψ_l p₀ (hS.mem_sectionSublevel_self p₀ hC_star_gt)
    rwa [hS.sectionMap_self p₀] at this
  have hF0 : F 0 = lam⁻¹ := by dsimp only [F]; rw [hψ0, hS.conormal_imm p₀]
  have hF_conv : ConvexOn ℝ Ω F :=
    hS.sectionGraph_convexOn p₀ hΩ_o hconv hψ_sm (fun y hy ↦ (hψ_r y hy).2)
      fun y hy ↦ (inv_pos.mpr hS.lam_pos).trans_le (hbds _ (hψ_r y hy).1).1
  have hF_cd : ContDiffOn ℝ ∞ F Ω := by
    have h1 : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ F Ω :=
      ((ν p₀).contDiff.contMDiff (n := ∞)).comp_contMDiffOn
        (hS.contMDiff_imm.comp_contMDiffOn hψ_sm)
    exact contMDiffOn_iff_contDiffOn.mp h1
  -- Halfway sublevel closure is compact, hence lies in a metric ball of radius `D`.
  let C_half : ℝ := (lam⁻¹ + C_star) / 2
  have hC_half_gt : lam⁻¹ < C_half := by dsimp only [C_half]; linarith only [hC_star_gt]
  have hC_half_lt : C_half < C_star := by dsimp only [C_half]; linarith only [hC_star_gt]
  have hK_half : IsCompact (closure (sectionSublevel f ν p₀ C_half)) :=
    hlt_comp C_half hC_half_gt hC_half_lt
  obtain ⟨D₀, hD₀⟩ := hK_half.isBounded.subset_closedBall p₀
  let D : ℝ := max D₀ 0
  have hK_half_dist :
      ∀ q ∈ closure (sectionSublevel f ν p₀ C_half), dist p₀ q ≤ D := fun q hq ↦ by
    have h1 : dist q p₀ ≤ D₀ := Metric.mem_closedBall.mp (hD₀ hq)
    rw [dist_comm] at h1
    exact h1.trans (le_max_left D₀ 0)
  let α : ℝ := Real.sqrt lam + Real.sqrt ((n : ℝ) * ((n : ℝ) + 1) * lam)
  have hα_pos : 0 < α :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hS.lam_pos) (Real.sqrt_nonneg _)
  have hU_half : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (1 / 2 : ℝ) 1) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc (by norm_num))
  -- Uniform distance bound on `U` via radial energy integration on `[1/2, 1]` and `PickBound`.
  have hU_dist : ∀ p ∈ U, dist p₀ p ≤ (4 / 3 : ℝ) * (D + α / lam) := fun p hp ↦ by
    let x : H := proj p
    have hx_Ω : x ∈ Ω := ⟨p, hp, rfl⟩
    have hψx : ψ x = p := hψ_l p hp
    have hFx_lt : F x < C_star := by dsimp only [F]; rw [hψx]; exact sectionSublevel_lt p₀ hp
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ Ω := fun s hs ↦ by
      have h1 := hconv h0_Ω hx_Ω (a := 1 - s) (b := s) (by linarith [hs.2]) hs.1 (by ring)
      simpa only [smul_zero, zero_add] using h1
    let γ : ℝ → M := fun s ↦ ψ (s • x)
    have hγ_half_mem : γ (1 / 2) ∈ sectionSublevel f ν p₀ C_half := by
      have hsub : γ '' Icc (0 : ℝ) (1 / 2) ⊆ {q : M | ν p₀ (f q) < C_half} := by
        rintro _ ⟨s, hs, rfl⟩
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
        have hc : F (s • x) ≤ (1 - s) * F 0 + s * F x := by
          have h1 := (hF_conv.2 h0_Ω hx_Ω) (a := 1 - s) (b := s) (by linarith [hs1.2]) hs1.1
            (by ring)
          simpa only [smul_zero, zero_add, smul_eq_mul] using h1
        change F (s • x) < C_half
        rw [hF0] at hc
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · linarith only [hc, hC_half_gt]
        · have h1 : s * F x < s * C_star := mul_lt_mul_of_pos_left hFx_lt hs_pos
          have h2 : (1 - s) * lam⁻¹ + s * C_star ≤ C_half := by
            dsimp only [C_half]; nlinarith only [hs.2, hC_star_gt]
          linarith only [hc, h1, h2]
      have hconn : IsPreconnected (γ '' Icc (0 : ℝ) (1 / 2)) :=
        (convex_Icc (0 : ℝ) (1 / 2)).isPreconnected.image γ
          (hψ_sm.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
            fun s hs ↦ hseg s ⟨hs.1, hs.2.trans (by norm_num)⟩)
      have hp0_mem : p₀ ∈ γ '' Icc (0 : ℝ) (1 / 2) :=
        ⟨0, ⟨le_rfl, by norm_num⟩, by dsimp only [γ]; rw [zero_smul, hψ0]⟩
      exact hconn.subset_connectedComponentIn hp0_mem hsub
        ⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
    have hd_half : dist p₀ (γ (1 / 2)) ≤ D := hK_half_dist _ (subset_closure hγ_half_mem)
    -- Radial curve `γ` is smooth on `[1/2, 1]` and its energy is controlled by `log (lam * w p)`.
    have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Icc (1 / 2) 1) :=
      hψ_sm.comp (contMDiff_id.smul contMDiff_const).contMDiffOn
        fun s hs ↦ hseg s ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩
    let φ : ℝ → ℝ := fun s ↦ F (s • x)
    let g : ℝ → ℝ := fun s ↦ Real.log (φ s - s * deriv φ s)
    have hg_val : ∀ s ∈ Icc (1 / 2 : ℝ) 1,
        φ s - s * deriv φ s = (lam ^ 2 * ν (γ s) (f p₀))⁻¹ ∧
          0 < φ s - s * deriv φ s ∧
          HasDerivAt g (deriv g s) s ∧
          ContinuousAt (deriv g) s := fun s hs ↦ by
      have hsΩ : s • x ∈ Ω :=
        hseg s ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩
      have hray_cd : ContDiff ℝ ∞ (fun r : ℝ ↦ r • x) := contDiff_id.smul contDiff_const
      have hφ_at : ContDiffAt ℝ ∞ φ s :=
        ContDiffAt.comp (g := F) s (hF_cd.contDiffAt (hΩ_o.mem_nhds hsΩ)) hray_cd.contDiffAt
      have hφ_deriv : deriv φ s = fderiv ℝ F (s • x) x := by
        have hline : HasDerivAt (fun r : ℝ ↦ r • x) x s := by
          simpa only [one_smul] using (hasDerivAt_id' s).smul_const x
        exact (((hF_cd.contDiffAt (hΩ_o.mem_nhds hsΩ)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt s hline).deriv
      have hleg := hS.sectionGraph_legendre_id p₀ hΩ_o hψ_sm (fun y hy ↦ (hψ_r y hy).2) hsΩ
      have hsm : fderiv ℝ F (s • x) (s • x) = s * deriv φ s := by
        rw [map_smul, smul_eq_mul, hφ_deriv]
      rw [hsm] at hleg
      have hval : φ s - s * deriv φ s = (lam ^ 2 * ν (γ s) (f p₀))⁻¹ :=
        eq_inv_of_mul_eq_one_right hleg
      have hw_pos : 0 < ν (γ s) (f p₀) :=
        (inv_pos.mpr hS.lam_pos).trans_le (hbds _ (hψ_r _ hsΩ).1).1
      have hpos : 0 < φ s - s * deriv φ s := by
        rw [hval]; exact inv_pos.mpr (mul_pos (sq_pos_of_pos hS.lam_pos) hw_pos)
      have hsub_at : ContDiffAt ℝ 2 (fun r : ℝ ↦ φ r - r * deriv φ r) s :=
        (hφ_at.of_le (by simp)).sub
          (contDiffAt_id.mul (hφ_at.derivWithin (m := 2) (by simp)))
      have hg_at : ContDiffAt ℝ 2 g s := hsub_at.log hpos.ne'
      have hdg_cont : ContinuousAt (deriv g) s :=
        (hg_at.derivWithin (m := 1) (by norm_num)).continuousAt
      exact ⟨hval, hpos, (hg_at.differentiableAt (by norm_num)).hasDerivAt, hdg_cont⟩
    have hspeed_le : ∀ s ∈ Icc (1 / 2 : ℝ) 1,
        ‖curveVelocity (𝓡 n) γ s‖ ^ 2 ≤ (2 / lam) * (-deriv g s) := fun s hs ↦ by
      have hs_pos : (0 : ℝ) < s := lt_of_lt_of_le (by norm_num) hs.1
      have hsΩ : s • x ∈ Ω := hseg s ⟨hs_pos.le, hs.2⟩
      have hw_pos : 0 < ν (γ s) (f p₀) :=
        (inv_pos.mpr hS.lam_pos).trans_le (hbds _ (hψ_r _ hsΩ).1).1
      have hspd := hS.sectionGraph_radial_speed_sq p₀ hΩ_o hψ_sm (fun y hy ↦ (hψ_r y hy).2)
        hs_pos hsΩ hw_pos
      change ‖curveVelocity (𝓡 n) γ s‖ ^ 2 = -(lam * s)⁻¹ * deriv g s at hspd
      have hinv_pos : 0 < (lam * s)⁻¹ := inv_pos.mpr (mul_pos hS.lam_pos hs_pos)
      have hneg_nn : 0 ≤ -deriv g s := by
        have hnn : 0 ≤ (lam * s)⁻¹ * (-deriv g s) := by
          have : -(lam * s)⁻¹ * deriv g s = (lam * s)⁻¹ * (-deriv g s) := by ring
          rw [← this, ← hspd]; exact sq_nonneg _
        exact nonneg_of_mul_nonneg_right hnn hinv_pos
      have hinv_le : (lam * s)⁻¹ ≤ 2 / lam := by
        rw [inv_le_iff_one_le_mul₀ (mul_pos hS.lam_pos hs_pos)]
        have : 2 / lam * (lam * s) = 2 * s := by field_simp [hS.lam_pos.ne']
        linarith only [this, hs.1]
      have hmul := mul_le_mul_of_nonneg_right hinv_le hneg_nn
      linarith only [hspd, hmul]
    have hdg_int : IntervalIntegrable (deriv g) volume (1 / 2) 1 :=
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num))
        fun s hs ↦ (hg_val s hs).2.2.2.continuousWithinAt
    have hspd_int : IntervalIntegrable (fun s : ℝ ↦ ‖curveVelocity (𝓡 n) γ s‖ ^ 2)
        volume (1 / 2) 1 :=
      (hγ_sm.of_le (by simp)).intervalIntegrable_norm_curveVelocity_sq hU_half
        (by rw [uIcc_of_le (by norm_num)])
    have hftc : ∫ s in (1 / 2 : ℝ)..1, deriv g s = g 1 - g (1 / 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
        (fun s hs ↦ (hg_val s hs).2.2.1.continuousAt.continuousWithinAt)
        (fun s hs ↦ (hg_val s ⟨hs.1.le, hs.2.le⟩).2.2.1) hdg_int
    have henergy_le : energy (𝓡 n) γ (1 / 2) 1 ≤ (α / lam) * dist p₀ p := by
      have hint_le : ∫ s in (1 / 2 : ℝ)..1, ‖curveVelocity (𝓡 n) γ s‖ ^ 2 ≤
          ∫ s in (1 / 2 : ℝ)..1, (2 / lam) * (-deriv g s) :=
        intervalIntegral.integral_mono_on (by norm_num) hspd_int
          (hdg_int.neg.const_mul (2 / lam)) hspeed_le
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hftc] at hint_le
      have hhalf_val : g (1 / 2) = -Real.log (lam ^ 2 * ν (γ (1 / 2)) (f p₀)) := by
        dsimp only [g]
        rw [(hg_val (1 / 2) ⟨le_rfl, by norm_num⟩).1, Real.log_inv]
      have hone_val : g 1 = -Real.log (lam ^ 2 * ν p (f p₀)) := by
        have hγ1 : γ 1 = p := by dsimp only [γ]; rw [one_smul, hψx]
        dsimp only [g]
        rw [(hg_val 1 ⟨by norm_num, le_rfl⟩).1, hγ1, Real.log_inv]
      have hw_half : lam⁻¹ ≤ ν (γ (1 / 2)) (f p₀) :=
        (hbds _ (hψ_r _ (hseg (1 / 2) ⟨by norm_num, by norm_num⟩)).1).1
      have hw_p_pos : 0 < ν p (f p₀) := (inv_pos.mpr hS.lam_pos).trans_le (hbds p hp).1
      have hlog_half : Real.log lam ≤ Real.log (lam ^ 2 * ν (γ (1 / 2)) (f p₀)) := by
        refine Real.log_le_log hS.lam_pos ?_
        have h1 := mul_le_mul_of_nonneg_left hw_half (sq_nonneg lam)
        have h2 : lam ^ 2 * lam⁻¹ = lam := by field_simp [hS.lam_pos.ne']
        linarith only [h1, h2]
      have hlog_one : Real.log (lam ^ 2 * ν p (f p₀)) =
          Real.log lam + Real.log (lam * ν p (f p₀)) := by
        rw [show lam ^ 2 * ν p (f p₀) = lam * (lam * ν p (f p₀)) by ring,
          Real.log_mul hS.lam_pos.ne' (mul_pos hS.lam_pos hw_p_pos).ne']
      have hlog_p : Real.log (lam * ν p (f p₀)) ≤ α * dist p₀ p := by
        have hexp := hS.mul_conormal_imm_le_exp hn p₀ p
        have h1 := Real.log_le_log (mul_pos hS.lam_pos hw_p_pos) hexp
        rwa [Real.log_exp] at h1
      have hdiff : -(g 1 - g (1 / 2)) ≤ α * dist p₀ p := by
        rw [hhalf_val, hone_val, hlog_one]; linarith only [hlog_half, hlog_p]
      rw [energy_def]
      have h2 : (2 / lam) * (-(g 1 - g (1 / 2))) / 2 = lam⁻¹ * (-(g 1 - g (1 / 2))) := by
        field_simp [hS.lam_pos.ne']
      have h3 : lam⁻¹ * (α * dist p₀ p) = (α / lam) * dist p₀ p := by ring
      have h4 := mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr hS.lam_pos).le
      linarith only [hint_le, h2, h3, h4]
    -- Convert radial energy bound to distance bound and apply AM-GM.
    have hlen_le : pathELength (𝓡 n) γ (1 / 2) 1 ≤
        ENNReal.ofReal (Real.sqrt ((α / lam) * dist p₀ p)) := by
      have h1 := (hγ_sm.of_le (by simp)).pathELength_le_ofReal_sqrt_energy
        (a := 1 / 2) (b := 1) Subset.rfl
      have h2 : 2 * (1 - (1 / 2 : ℝ)) * energy (𝓡 n) γ (1 / 2) 1 =
          energy (𝓡 n) γ (1 / 2) 1 := by ring
      rw [h2] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt henergy_le))
    have hdist_seg : dist (γ (1 / 2)) p ≤ Real.sqrt ((α / lam) * dist p₀ p) := by
      have hγ1 : γ 1 = p := by dsimp only [γ]; rw [one_smul, hψx]
      have hne_top : pathELength (𝓡 n) γ (1 / 2) 1 ≠ ⊤ :=
        (hlen_le.trans_lt ENNReal.ofReal_lt_top).ne
      have hd1 := IsRiemannianManifold.dist_le_toReal_pathELength (I := 𝓡 n)
        (hγ_sm.of_le (by simp)) rfl hγ1 (by norm_num) hne_top
      have hd2 :
          (pathELength (𝓡 n) γ (1 / 2) 1).toReal ≤ Real.sqrt ((α / lam) * dist p₀ p) := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen_le
        rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
      exact hd1.trans hd2
    have hamgm :
        Real.sqrt ((α / lam) * dist p₀ p) ≤ α / lam + (1 / 4 : ℝ) * dist p₀ p := by
      have hnn : 0 ≤ α / lam + (1 / 4 : ℝ) * dist p₀ p :=
        add_nonneg (div_pos hα_pos hS.lam_pos).le (mul_nonneg (by norm_num) dist_nonneg)
      have hsq : (α / lam) * dist p₀ p ≤ (α / lam + (1 / 4 : ℝ) * dist p₀ p) ^ 2 := by
        nlinarith only [sq_nonneg (α / lam - (1 / 4 : ℝ) * dist p₀ p),
          mul_nonneg (div_pos hα_pos hS.lam_pos).le (dist_nonneg (x := p₀) (y := p))]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hnn] at hrt
    have htri : dist p₀ p ≤ dist p₀ (γ (1 / 2)) + dist (γ (1 / 2)) p :=
      dist_triangle p₀ (γ (1 / 2)) p
    linarith only [hd_half, hdist_seg, hamgm, htri]
  -- `closure U` lies in a closed metric ball, which is compact by Hopf–Rinow, contradiction!
  let _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace (I := 𝓡 n)
  have hcl_sub : closure U ⊆ Metric.closedBall p₀ ((4 / 3 : ℝ) * (D + α / lam)) :=
    closure_minimal (fun p hp ↦ by
      rw [Metric.mem_closedBall, dist_comm]
      exact hU_dist p hp) Metric.isClosed_closedBall
  exact hnot_comp ((isCompact_closedBall p₀ _).of_isClosed_subset isClosed_closure hcl_sub)

end CompleteImpliesCompactSublevels

end TauCeti

end
