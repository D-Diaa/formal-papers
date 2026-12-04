module

public import PaperLib.Analysis.PDE.SemilinearNeumannProof.DefiningCharts

import PaperLib.Analysis.PDE.SemilinearNeumannProof.UnboundedPartition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Phragmén–Lindelöf Neumann Barriers and Unbounded-Domain Parabolic Maximum Principle

This module establishes the global Phragmén–Lindelöf weak maximum principle, uniqueness,
exponentially weighted $C^0$ contraction, and localized tail comparison estimates for classical
parabolic Neumann subsolutions on arbitrary (possibly unbounded) open domains
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with uniformly $C^{3,\alpha}$ defining-function
boundary (`TauCeti.PDE.HasCkHolderDefiningBoundary`).

1. **Boundary Hopf sign lemma** (`nonneg_inner_outwardNormal_of_isMaxOn_defining`): at any boundary
   point $x_0 \in \partial\Omega$ where a $C^1(\mathbb{R}^d)$ function attains its maximum over
   $\overline{\Omega}$, the outward normal derivative is nonnegative.
2. **Global quadratic-growth Neumann barrier** (`exists_unbounded_neumann_barrier`): constructs a
   global $C^2(\mathbb{R}^d)$ barrier $\Phi(x) = (1 + \|x\|^2) e^{3 \rho(x)}$ satisfying
   $c_0 (1 + \|x\|^2) \le \Phi(x) \le C_0 (1 + \|x\|^2)$, $\|\nabla\Phi(x)\| \le C_1 \Phi(x)$,
   $|\Delta\Phi(x)| \le C_2 \Phi(x)$, and $\langle \nabla\Phi(q), -\nu_{\mathrm{in}}(q) \rangle > 0$
   for every $q \in \partial\Omega$.
3. **Unified Phragmén–Lindelöf Neumann comparison** (`le_of_parabolic_neumann_barrier`,
   `le_of_parabolic_neumann_subsolution`, `abs_le_of_parabolic_neumann_subsolution`, and
   `exists_local_tail_comparison_parabolic_neumann`): yields a priori global bounds, uniqueness,
   $e^{-\lambda t}$-weighted $C^0$ contraction, and locally uniform Cauchy tail estimates.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal

open TauCeti.PDE

namespace PaperLib.PDE

/-! ### Section 1: Boundary Spatial-Maximum Outward-Normal Sign Lemma -/

section BoundaryHopfSign

private lemma inner_gradient_eq_fderiv' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x v : E) :
    ⟪gradient f x, v⟫_ℝ = fderiv ℝ f x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- At any boundary point $x_0 \in \partial\Omega$ of a domain with
`HasCkHolderDefiningBoundary`, if a $C^1(\mathbb{R}^d)$ function $v$ attains its maximum over
$\overline{\Omega}$ at $x_0$, then its outward normal derivative is nonnegative:
$\langle \nabla v(x_0), -\nu_{\mathrm{in}}(x_0) \rangle \ge 0$. -/
theorem nonneg_inner_outwardNormal_of_isMaxOn_defining {d k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 1 v)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω)
    (hmax : IsMaxOn v (closure Ω) x₀) :
    0 ≤ ⟪gradient v x₀, -inwardUnitNormal Ω x₀⟫_ℝ := by
  obtain ⟨_, _, ⟨ε, hε, hray⟩, _⟩ :=
    hasInwardUnitNormalAt_iff.mp (hΩ.hasInwardUnitNormalAt hx₀)
  let νin := inwardUnitNormal Ω x₀
  let γc : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x₀ + s • νin
  have hγ0 : γc 0 = x₀ := by simp [γc]
  have hγ_deriv : HasDerivAt γc νin 0 := by
    simpa [γc] using (hasDerivAt_const (0 : ℝ) x₀).fun_add ((hasDerivAt_id 0).smul_const νin)
  have hloc_max : IsLocalMaxOn (v ∘ γc) (Ici 0) 0 := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hε] with s hs hs_ici
    rcases eq_or_lt_of_le (mem_Ici.mp hs_ici) with rfl | hs_pos
    · exact le_rfl
    · simp only [Function.comp_apply, hγ0]
      exact isMaxOn_iff.mp hmax (γc s) (subset_closure (hray s ⟨hs_pos, hs⟩))
  have hd_vγ : HasDerivAt (v ∘ γc) ⟪gradient v x₀, νin⟫_ℝ 0 := by
    have hd_v : HasFDerivAt v (fderiv ℝ v x₀) (γc 0) := by
      rw [hγ0]; exact (hv.differentiable one_ne_zero x₀).hasFDerivAt
    exact (hd_v.comp_hasDerivAt 0 hγ_deriv).congr_deriv (inner_gradient_eq_fderiv' v x₀ νin).symm
  have hle0 := hloc_max.hasDerivWithinAt_Ici_nonpos hd_vγ.hasDerivWithinAt
  rw [inner_neg_right]
  linarith

end BoundaryHopfSign

/-! ### Section 2: Global Quadratic-Growth Neumann Barrier -/

section UnboundedBarrier

private def vertCoordCLM' (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := @verticalCoord d
      map_add' := verticalCoord_add
      map_smul' := fun r x ↦ by by_cases hd : 0 < d <;> simp [verticalCoord_def, hd] }

private lemma norm_vertCoordCLM'_le (d : ℕ) : ‖vertCoordCLM' d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  change |verticalCoord x| ≤ ‖x‖
  by_cases hd : 0 < d
  · rw [verticalCoord_apply_of_pos hd]
    exact PiLp.norm_apply_le x ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  · simp [verticalCoord_def, hd]

private lemma norm_fderiv_smul_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → ℝ} {L : E → (E →L[ℝ] F)} {x : E}
    (hu : DifferentiableAt ℝ u x) (hL : DifferentiableAt ℝ L x) :
    ‖fderiv ℝ (fun y ↦ u y • L y) x‖ ≤ ‖fderiv ℝ u x‖ * ‖L x‖ + |u x| * ‖fderiv ℝ L x‖ := by
  have hd : HasFDerivAt (fun y ↦ u y • L y)
      (u x • fderiv ℝ L x + (fderiv ℝ u x).smulRight (L x)) x :=
    hu.hasFDerivAt.smul hL.hasFDerivAt
  rw [hd.fderiv]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(fderiv ℝ u x).smulRight (L x)‖ ≤ ‖fderiv ℝ u x‖ * ‖L x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    calc |fderiv ℝ u x v| * ‖L x‖
        = ‖fderiv ℝ u x v‖ * ‖L x‖ := by rw [Real.norm_eq_abs]
      _ ≤ (‖fderiv ℝ u x‖ * ‖v‖) * ‖L x‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _)
      _ = ‖fderiv ℝ u x‖ * ‖L x‖ * ‖v‖ := by ring
  have h2 : ‖u x • fderiv ℝ L x‖ = |u x| * ‖fderiv ℝ L x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  linarith

private lemma norm_fderiv_mul_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ‖fderiv ℝ (fun y ↦ u y * v y) x‖ ≤ |u x| * ‖fderiv ℝ v x‖ + |v x| * ‖fderiv ℝ u x‖ := by
  have hd := hu.hasFDerivAt.fun_mul hv.hasFDerivAt
  rw [hd.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma norm_fderiv2_mul_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y * v y)) x‖ ≤
      |u x| * ‖fderiv ℝ (fderiv ℝ v) x‖ +
      2 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ v x‖ +
      |v x| * ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  have heq : fderiv ℝ (fun y ↦ u y * v y) =
      fun y ↦ u y • fderiv ℝ v y + v y • fderiv ℝ u y := funext fun y ↦
    ((hu.differentiable (by norm_num) y).hasFDerivAt.fun_mul
      (hv.differentiable (by norm_num) y).hasFDerivAt).fderiv
  rw [heq]
  have hu1 : DifferentiableAt ℝ u x := hu.differentiable (by norm_num) x
  have hv1 : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
  have hdu1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by norm_num)).differentiable one_ne_zero x
  have hdv1 : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (by norm_num)).differentiable one_ne_zero x
  have hfd : fderiv ℝ (fun y ↦ u y • fderiv ℝ v y + v y • fderiv ℝ u y) x =
      fderiv ℝ (fun y ↦ u y • fderiv ℝ v y) x + fderiv ℝ (fun y ↦ v y • fderiv ℝ u y) x :=
    ((hu1.smul hdv1).hasFDerivAt.add (hv1.smul hdu1).hasFDerivAt).fderiv
  rw [hfd]
  have h1 := norm_fderiv_smul_clm_le hu1 hdv1
  have h2 := norm_fderiv_smul_clm_le hv1 hdu1
  have htri := norm_add_le (fderiv ℝ (fun y ↦ u y • fderiv ℝ v y) x)
    (fderiv ℝ (fun y ↦ v y • fderiv ℝ u y) x)
  linarith

private lemma abs_laplacian_le_dim_mul_norm_fderiv2 {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    |Δ f x| ≤ (d : ℝ) * ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf]
  have hclm : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) = fderiv ℝ (fderiv ℝ f) x (b i) (b i) :=
    fun i ↦ by
      rw [fderiv_clm_apply hf (differentiableAt_const (b i))]
      simp
  simp_rw [hclm]
  calc |∑ i : Fin d, fderiv ℝ (fderiv ℝ f) x (b i) (b i)|
      ≤ ∑ i : Fin d, |fderiv ℝ (fderiv ℝ f) x (b i) (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖fderiv ℝ (fderiv ℝ f) x‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hbi : ‖b i‖ = 1 := b.norm_eq_one i
        calc |fderiv ℝ (fderiv ℝ f) x (b i) (b i)|
            = ‖fderiv ℝ (fderiv ℝ f) x (b i) (b i)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (fderiv ℝ f) x (b i)‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖b i‖) * ‖b i‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by rw [hbi, mul_one, mul_one]
    _ = (d : ℝ) * ‖fderiv ℝ (fderiv ℝ f) x‖ := by simp

private lemma neg_vertCoord_fderiv_invFun_outwardNormal_ge {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d)
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω)
    {δ ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} {z₀ : EuclideanSpace ℝ (Fin d)}
    (Φ : StraightenedBoundaryChart δ (definingDomainBundle Ω) ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ frontier Ω) (hw : ‖Φ.invFun q‖ < ρ₁) :
    (2 / 3 : ℝ) ≤ -(vertCoordCLM' d (fderiv ℝ Φ.invFun q (-inwardUnitNormal Ω q))) := by
  let ν := -inwardUnitNormal Ω q
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, norm_neg]; exact hΩ.norm_inwardUnitNormal hq
  let w := Φ.invFun q
  have hto_w : Φ.toFun w = q := Φ.right_inv q
  have hvw : verticalCoord w = 0 :=
    (Φ.mem_boundary_iff w hw).mp (by rw [hto_w, definingDomainBundle_boundarySet]; exact hq)
  let v : EuclideanSpace ℝ (Fin d) := fderiv ℝ Φ.invFun q ν
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  have htan0 : ∀ i : Fin d, i ≠ lastIdx → v i = 0 := fun i hi ↦ by
    let piL : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    let ui : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ piL (Φ.invFun x)
    have hui_diff : DifferentiableAt ℝ ui (Φ.toFun w) :=
      (piL.contDiff.comp (Φ.contDiff_invFun.of_le (by norm_num))).differentiable one_ne_zero _
    have hcomp : ui ∘ Φ.toFun = piL := funext fun z ↦ by simp [ui, Φ.left_inv]
    have hvert : fderiv ℝ (ui ∘ Φ.toFun) w (verticalBasisVec hd) = 0 := by
      rw [hcomp, ContinuousLinearMap.fderiv]
      change (verticalBasisVec hd) i = 0
      have hi_lt : i.1 < d - 1 := by
        have h1 := i.2
        have h2 : i.1 ≠ d - 1 := fun heq ↦ hi (Fin.ext heq)
        omega
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin (d - 1)) ↦ z ⟨i.1, hi_lt⟩)
        (tangentialCoord_verticalBasisVec hd)
      simpa [tangentialCoord_apply] using h0
    have hneu := (Φ.neumann_iff hd w hw hvw ui hui_diff).mpr hvert
    rw [hto_w, definingDomainBundle_outwardNormal, inner_gradient_eq_fderiv'] at hneu
    have hd_ui : HasFDerivAt ui (piL.comp (fderiv ℝ Φ.invFun q)) q :=
      piL.hasFDerivAt.comp q
        (Φ.contDiff_invFun.differentiable (by norm_num) q).hasFDerivAt
    rw [hd_ui.fderiv, ContinuousLinearMap.comp_apply] at hneu
    exact hneu
  have hnorm_v : ‖v‖ = |verticalCoord v| := by
    rw [verticalCoord_apply_of_pos hd, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖v i‖ ^ 2 = ‖v lastIdx‖ ^ 2 := by
      rw [Finset.sum_eq_single lastIdx]
      · intro i _ hi; simp [htan0 i hi]
      · intro h; exact absurd (Finset.mem_univ lastIdx) h
    rw [hsum, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  have hcomp_id : fderiv ℝ Φ.toFun w v = ν := by
    have hd_to : HasFDerivAt Φ.toFun (fderiv ℝ Φ.toFun w) (Φ.invFun q) :=
      (Φ.contDiff_toFun.differentiable (by norm_num) w).hasFDerivAt
    have hd_inv : HasFDerivAt Φ.invFun (fderiv ℝ Φ.invFun q) q :=
      (Φ.contDiff_invFun.differentiable (by norm_num) q).hasFDerivAt
    have hcomp := hd_to.comp q hd_inv
    have hfun : Φ.toFun ∘ Φ.invFun = id := funext Φ.right_inv
    rw [hfun] at hcomp
    have heq := hcomp.unique (hasFDerivAt_id q)
    exact congrArg (fun L ↦ L ν) heq
  have hge : (2 / 3 : ℝ) ≤ |verticalCoord v| := by
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) * ‖v‖ := by
      calc (1 : ℝ) = ‖ν‖ := hν_norm.symm
        _ = ‖fderiv ℝ Φ.toFun w v‖ := by rw [hcomp_id]
        _ ≤ ‖fderiv ℝ Φ.toFun w‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (3 / 2 : ℝ) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (Φ.norm_fderiv_toFun w) (norm_nonneg _)
    rw [hnorm_v] at h1
    linarith
  -- Determine the sign via the inward ray `q + s • inwardUnitNormal Ω q ∈ Ω` for small `s > 0`.
  obtain ⟨_, _, ⟨ε, hε, hray⟩, _⟩ :=
    hasInwardUnitNormalAt_iff.mp (hΩ.hasInwardUnitNormalAt hq)
  let g : ℝ → ℝ := fun s ↦ verticalCoord (Φ.invFun (q + s • inwardUnitNormal Ω q))
  have hg0 : g 0 = 0 := by simp [g, w, hvw]
  have hcont_inv : Continuous (fun s : ℝ ↦ Φ.invFun (q + s • inwardUnitNormal Ω q)) :=
    Φ.contDiff_invFun.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hev_lt : ∀ᶠ s in 𝓝 (0 : ℝ), ‖Φ.invFun (q + s • inwardUnitNormal Ω q)‖ < ρ₁ := by
    have hopen : IsOpen ((fun s : ℝ ↦ Φ.invFun (q + s • inwardUnitNormal Ω q)) ⁻¹' ball 0 ρ₁) :=
      isOpen_ball.preimage hcont_inv
    have hmem : (0 : ℝ) ∈ (fun s : ℝ ↦ Φ.invFun (q + s • inwardUnitNormal Ω q)) ⁻¹' ball 0 ρ₁ := by
      simpa [mem_ball, dist_zero_right] using hw
    filter_upwards [hopen.mem_nhds hmem] with s hs
    simpa [mem_ball, dist_zero_right] using hs
  have hloc_min : IsLocalMinOn g (Ici 0) 0 := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [hev_lt, Iio_mem_nhds hε] with s hs_lt hs_eps hs_ici
    rcases eq_or_lt_of_le (mem_Ici.mp hs_ici) with rfl | hs_pos
    · exact le_rfl
    · rw [hg0]
      have hmem_int : Φ.toFun (Φ.invFun (q + s • inwardUnitNormal Ω q)) ∈
          (definingDomainBundle Ω).interiorSet := by
        rw [Φ.right_inv, definingDomainBundle_interiorSet]
        exact hray s ⟨hs_pos, hs_eps⟩
      exact ((Φ.mem_interior_iff _ hs_lt).mp hmem_int).le
  have hd_g : HasDerivAt g (-(vertCoordCLM' d v)) 0 := by
    have hd_ray : HasDerivAt (fun s : ℝ ↦ q + s • inwardUnitNormal Ω q)
        (inwardUnitNormal Ω q) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) q).fun_add
        ((hasDerivAt_id 0).smul_const (inwardUnitNormal Ω q))
    have hd_inv : HasFDerivAt Φ.invFun (fderiv ℝ Φ.invFun q)
        (q + (0 : ℝ) • inwardUnitNormal Ω q) := by
      simpa using (Φ.contDiff_invFun.differentiable (by norm_num) q).hasFDerivAt
    have hd_c := ((vertCoordCLM' d).hasFDerivAt.comp _ hd_inv).comp_hasDerivAt 0 hd_ray
    refine hd_c.congr_deriv ?_
    have hin_eq : inwardUnitNormal Ω q = -ν := by simp [ν]
    simp only [ContinuousLinearMap.comp_apply, hin_eq, map_neg, v]
  have hnonneg : 0 ≤ -(vertCoordCLM' d v) :=
    hloc_min.hasDerivWithinAt_Ici_nonneg hd_g.hasDerivWithinAt
  have hvc_eq : vertCoordCLM' d v = verticalCoord v := rfl
  rw [hvc_eq] at hnonneg ⊢
  rw [abs_of_nonpos (by linarith)] at hge
  exact hge

private lemma exists_global_c2_neumann_aux {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d)
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1) :
    ∃ (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (B₀ B₁ B₂ : ℝ),
      0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ContDiff ℝ 2 ρ ∧
      (∀ x, |ρ x| ≤ B₀) ∧
      (∀ x, ‖fderiv ℝ ρ x‖ ≤ B₁) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ ρ) x‖ ≤ B₂) ∧
      (∀ q ∈ frontier Ω, (2 / 3 : ℝ) ≤ ⟪gradient ρ q, -inwardUnitNormal Ω q⟫_ℝ) := by
  obtain ⟨ρ₁, K₂, K_δ, K₂_inv, K_δ_inv, hρ₁, hK₂, hKδ, hK₂i, hKδi, hcharts⟩ :=
    exists_uniform_straightened_charts_of_defining hΩ hα.1 hα.2
  set r : ℝ := min (ρ₁ / 4) 1
  have hr : 0 < r := lt_min (by positivity) zero_lt_one
  have h4r : 4 * r ≤ ρ₁ := by
    have : r ≤ ρ₁ / 4 := min_le_left _ _
    linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hopen : IsOpen (definingDomainBundle Ω).interiorSet := by
    rw [definingDomainBundle_interiorSet]; exact hΩ.isOpen
  have hbdry_eq : (definingDomainBundle Ω).boundarySet =
      frontier (definingDomainBundle Ω).interiorSet := by simp
  obtain ⟨_, _, _, hP_all⟩ := exists_unboundedNeumannPartition hd hα.1 hα.2.le hopen hbdry_eq
    hK₂i hKδi hcharts
  obtain ⟨P, _, _⟩ := hP_all r hr hr1 h4r
  let term : (j : Fin d → ℤ) → j ∈ P.bdryIdx → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j hj x ↦ P.eta j x * (-vertCoordCLM' d ((P.chart j hj).invFun x))
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ bdryTsum P fun j hj ↦ term j hj x
  have hterm_c2 : ∀ j (hj : j ∈ P.bdryIdx), ContDiff ℝ 2 (term j hj) := fun j hj ↦
    (P.contDiff_eta j).mul ((vertCoordCLM' d).contDiff.comp (P.chart j hj).contDiff_invFun).neg
  have hlocal_eq : ∀ x₀ : EuclideanSpace ℝ (Fin d),
      ∃ S : Finset (Fin d → ℤ),
        (∀ j ∈ S, j ∈ P.bdryIdx) ∧ S.card ≤ P.overlapPair ∧
        ∀ y ∈ ball x₀ r,
          ρ y = ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ term j hj y) (fun _ ↦ 0) := fun x₀ ↦ by
    obtain ⟨S, hS, hcard, hScov⟩ := P.overlap_ball x₀
    refine ⟨S, hS, hcard, fun y hy ↦ ?_⟩
    exact bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦ by
      by_cases hne : P.eta j y ≠ 0
      · have hts : y ∈ tsupport (P.zeta j hj) := subset_tsupport _ (by
          rw [Function.mem_support, P.zeta_eq_one_on_tsupport j hj y (subset_tsupport _ hne)]
          norm_num)
        exact absurd (hScov j hj y (ball_subset_closedBall hy) hts) hjS
      · rw [not_not] at hne; simp [term, hne]
  have hρ_c2 : ContDiff ℝ 2 ρ := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    obtain ⟨S, _, _, hEq⟩ := hlocal_eq x₀
    have hev : ρ =ᶠ[𝓝 x₀] fun y ↦ ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
        (fun hj ↦ term j hj y) (fun _ ↦ 0) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball x₀ r, ball_mem_nhds x₀ hr, hEq⟩
    refine (ContDiff.contDiffAt (ContDiff.sum fun j _ ↦ ?_)).congr_of_eventuallyEq hev
    by_cases hj : j ∈ P.bdryIdx
    · simpa only [hj, ↓reduceDIte] using hterm_c2 j hj
    · simpa only [hj, ↓reduceDIte] using contDiff_const
  -- Uniform C^0, C^1, C^2 bounds for each term on `ℝ^d`
  have hterm_b0 : ∀ j (hj : j ∈ P.bdryIdx) (x : EuclideanSpace ℝ (Fin d)),
      |term j hj x| ≤ r / 2 := fun j hj x ↦ by
    by_cases hne : P.eta j x ≠ 0
    · have hts : x ∈ tsupport (P.eta j) := subset_tsupport _ hne
      have hinv := P.tsupport_eta_inv_subset j hj x hts
      have hvc : |-vertCoordCLM' d ((P.chart j hj).invFun x)| ≤ r / 2 := by
        rw [abs_neg]
        calc |vertCoordCLM' d ((P.chart j hj).invFun x)|
            = ‖vertCoordCLM' d ((P.chart j hj).invFun x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖vertCoordCLM' d‖ * ‖(P.chart j hj).invFun x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (r / 2) := mul_le_mul (norm_vertCoordCLM'_le d) hinv (norm_nonneg _) zero_le_one
          _ = r / 2 := one_mul _
      have heta_abs : |P.eta j x| ≤ 1 :=
        abs_le.mpr ⟨by linarith [P.eta_nonneg j x], P.eta_le_one j x⟩
      dsimp only [term]
      rw [abs_mul]
      calc |P.eta j x| * |-vertCoordCLM' d ((P.chart j hj).invFun x)|
          ≤ 1 * (r / 2) := mul_le_mul heta_abs hvc (abs_nonneg _) zero_le_one
        _ = r / 2 := one_mul _
    · rw [not_not] at hne; simp only [term, hne, zero_mul, abs_zero]; positivity
  have hvc_fd1 : ∀ j (hj : j ∈ P.bdryIdx) (x : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (fun y ↦ -vertCoordCLM' d ((P.chart j hj).invFun y)) x‖ ≤ 2 := fun j hj x ↦ by
    have hd1 : HasFDerivAt (fun y ↦ -vertCoordCLM' d ((P.chart j hj).invFun y))
        (-((vertCoordCLM' d).comp (fderiv ℝ (P.chart j hj).invFun x))) x :=
      ((vertCoordCLM' d).hasFDerivAt.comp x
        ((P.chart j hj).contDiff_invFun.differentiable (by norm_num) x).hasFDerivAt).neg
    rw [hd1.fderiv, norm_neg]
    calc ‖(vertCoordCLM' d).comp (fderiv ℝ (P.chart j hj).invFun x)‖
        ≤ ‖vertCoordCLM' d‖ * ‖fderiv ℝ (P.chart j hj).invFun x‖ := opNorm_comp_le _ _
      _ ≤ 1 * 2 := mul_le_mul (norm_vertCoordCLM'_le d)
          ((P.chart j hj).norm_fderiv_invFun x) (norm_nonneg _) zero_le_one
      _ = 2 := one_mul _
  have hvc_fd2 : ∀ j (hj : j ∈ P.bdryIdx) (x : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ -vertCoordCLM' d ((P.chart j hj).invFun y))) x‖ ≤ K₂_inv :=
    fun j hj x ↦ by
      have heq : fderiv ℝ (fun y ↦ -vertCoordCLM' d ((P.chart j hj).invFun y)) =
          fun y ↦ -((vertCoordCLM' d).comp (fderiv ℝ (P.chart j hj).invFun y)) := funext fun y ↦
        (((vertCoordCLM' d).hasFDerivAt.comp y
          ((P.chart j hj).contDiff_invFun.differentiable (by norm_num) y).hasFDerivAt).neg).fderiv
      rw [heq]
      let Lcomp : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
        -(ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) ℝ (vertCoordCLM' d))
      have hd2 : HasFDerivAt (fun y ↦ Lcomp (fderiv ℝ (P.chart j hj).invFun y))
          (Lcomp.comp (fderiv ℝ (fderiv ℝ (P.chart j hj).invFun) x)) x :=
        Lcomp.hasFDerivAt.comp x
          (((P.chart j hj).contDiff_invFun.fderiv_right (by norm_num)).differentiable
            one_ne_zero x).hasFDerivAt
      have hLcomp_norm : ‖Lcomp‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
        rw [one_mul]
        simp only [Lcomp, neg_apply, compL_apply, norm_neg]
        calc ‖(vertCoordCLM' d).comp T‖ ≤ ‖vertCoordCLM' d‖ * ‖T‖ := opNorm_comp_le _ _
          _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right (norm_vertCoordCLM'_le d) (norm_nonneg _)
          _ = ‖T‖ := one_mul _
      have hfun_eq : (fun y ↦ -((vertCoordCLM' d).comp (fderiv ℝ (P.chart j hj).invFun y))) =
          fun y ↦ Lcomp (fderiv ℝ (P.chart j hj).invFun y) := funext fun y ↦ by
        simp [Lcomp]
      rw [hfun_eq, hd2.fderiv]
      calc ‖Lcomp.comp (fderiv ℝ (fderiv ℝ (P.chart j hj).invFun) x)‖
          ≤ ‖Lcomp‖ * ‖fderiv ℝ (fderiv ℝ (P.chart j hj).invFun) x‖ := opNorm_comp_le _ _
        _ ≤ 1 * K₂_inv := mul_le_mul hLcomp_norm
            ((P.chart j hj).norm_fderiv2_invFun x) (norm_nonneg _) zero_le_one
        _ = K₂_inv := one_mul _
  have hterm_b1 : ∀ j (hj : j ∈ P.bdryIdx) (x : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (term j hj) x‖ ≤ 2 + (r / 2) * P.etaC2Const := fun j hj x ↦ by
    by_cases hts : x ∈ tsupport (P.eta j)
    · have hinv := P.tsupport_eta_inv_subset j hj x hts
      have hvc : |-vertCoordCLM' d ((P.chart j hj).invFun x)| ≤ r / 2 := by
        rw [abs_neg]
        calc |vertCoordCLM' d ((P.chart j hj).invFun x)|
            = ‖vertCoordCLM' d ((P.chart j hj).invFun x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖vertCoordCLM' d‖ * ‖(P.chart j hj).invFun x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (r / 2) := mul_le_mul (norm_vertCoordCLM'_le d) hinv (norm_nonneg _) zero_le_one
          _ = r / 2 := one_mul _
      have heta_abs : |P.eta j x| ≤ 1 :=
        abs_le.mpr ⟨by linarith [P.eta_nonneg j x], P.eta_le_one j x⟩
      have hv_c2 : ContDiff ℝ 2 (fun y ↦ -vertCoordCLM' d ((P.chart j hj).invFun y)) :=
        ((vertCoordCLM' d).contDiff.comp (P.chart j hj).contDiff_invFun).neg
      have h1 := norm_fderiv_mul_le' ((P.contDiff_eta j).differentiable (by norm_num) x)
        (hv_c2.differentiable (by norm_num) x)
      have h2 := mul_le_mul heta_abs (hvc_fd1 j hj x) (norm_nonneg _) zero_le_one
      have h3 := mul_le_mul hvc (P.norm_fderiv_eta j x) (norm_nonneg _) (by positivity)
      dsimp only [term]; linarith
    · have hev : term j hj =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (P.eta j)).isOpen_compl.mem_nhds hts] with y hy
        simp [term, image_eq_zero_of_notMem_tsupport hy]
      rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      have := P.etaC2Const_nonneg; positivity
  have hterm_b2 : ∀ j (hj : j ∈ P.bdryIdx) (x : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (fderiv ℝ (term j hj)) x‖ ≤
        K₂_inv + 4 * P.etaC2Const + (r / 2) * P.etaC2Const := fun j hj x ↦ by
    by_cases hts : x ∈ tsupport (P.eta j)
    · have hinv := P.tsupport_eta_inv_subset j hj x hts
      have hvc : |-vertCoordCLM' d ((P.chart j hj).invFun x)| ≤ r / 2 := by
        rw [abs_neg]
        calc |vertCoordCLM' d ((P.chart j hj).invFun x)|
            = ‖vertCoordCLM' d ((P.chart j hj).invFun x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖vertCoordCLM' d‖ * ‖(P.chart j hj).invFun x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (r / 2) := mul_le_mul (norm_vertCoordCLM'_le d) hinv (norm_nonneg _) zero_le_one
          _ = r / 2 := one_mul _
      have heta_abs : |P.eta j x| ≤ 1 :=
        abs_le.mpr ⟨by linarith [P.eta_nonneg j x], P.eta_le_one j x⟩
      have hv_c2 : ContDiff ℝ 2 (fun y ↦ -vertCoordCLM' d ((P.chart j hj).invFun y)) :=
        ((vertCoordCLM' d).contDiff.comp (P.chart j hj).contDiff_invFun).neg
      have h1 := norm_fderiv2_mul_le' (P.contDiff_eta j) hv_c2 x
      have h2 := mul_le_mul heta_abs (hvc_fd2 j hj x) (norm_nonneg _) zero_le_one
      have h3 := mul_le_mul (P.norm_fderiv_eta j x) (hvc_fd1 j hj x)
        (norm_nonneg _) P.etaC2Const_nonneg
      have h4 := mul_le_mul hvc (P.norm_fderiv2_eta j x) (norm_nonneg _) (by positivity)
      dsimp only [term]; linarith
    · have hev : term j hj =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (P.eta j)).isOpen_compl.mem_nhds hts] with y hy
        simp [term, image_eq_zero_of_notMem_tsupport hy]
      have hev1 : fderiv ℝ (term j hj) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hev.eventuallyEq_nhds] with y hy
        rw [hy.fderiv_eq, fderiv_zero, Pi.zero_apply]
      rw [hev1.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      have := P.etaC2Const_nonneg; positivity
  set B₀ : ℝ := (P.overlapPair : ℝ) * (r / 2)
  set B₁ : ℝ := (P.overlapPair : ℝ) * (2 + (r / 2) * P.etaC2Const)
  set B₂ : ℝ := (P.overlapPair : ℝ) * (K₂_inv + 4 * P.etaC2Const + (r / 2) * P.etaC2Const)
  have hηC2 := P.etaC2Const_nonneg
  refine ⟨ρ, B₀, B₁, B₂, by positivity, by positivity, by positivity, hρ_c2,
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨S, hS, hcard, hEq⟩ := hlocal_eq x
    rw [hEq x (mem_ball_self hr)]
    calc |∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ term j hj x) (fun _ ↦ 0)|
        ≤ ∑ j ∈ S, |@dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ term j hj x) (fun _ ↦ 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S, (r / 2) := Finset.sum_le_sum fun j hjS ↦ by
          have hj := hS j hjS; simp only [hj, ↓reduceDIte]; exact hterm_b0 j hj x
      _ = (S.card : ℝ) * (r / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  · obtain ⟨S, hS, hcard, hEq⟩ := hlocal_eq x
    have hev : ρ =ᶠ[𝓝 x] fun y ↦ ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
        (fun hj ↦ term j hj y) (fun _ ↦ 0) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball x r, ball_mem_nhds x hr, hEq⟩
    have hd_sum : HasFDerivAt (fun y ↦ ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
          (fun hj ↦ term j hj y) (fun _ ↦ 0))
        (∑ j ∈ S, fderiv ℝ (fun y ↦ @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
          (fun hj ↦ term j hj y) (fun _ ↦ 0)) x) x :=
      HasFDerivAt.fun_sum fun j hjS ↦ by
        have hj := hS j hjS
        simp only [hj, ↓reduceDIte]
        exact ((hterm_c2 j hj).differentiable (by norm_num) x).hasFDerivAt
    rw [hev.fderiv_eq, hd_sum.fderiv]
    calc ‖∑ j ∈ S, fderiv ℝ (fun y ↦ @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ term j hj y) (fun _ ↦ 0)) x‖
        ≤ ∑ j ∈ S, ‖fderiv ℝ (fun y ↦ @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ term j hj y) (fun _ ↦ 0)) x‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ S, (2 + (r / 2) * P.etaC2Const) := Finset.sum_le_sum fun j hjS ↦ by
          have hj := hS j hjS; simp only [hj, ↓reduceDIte]; exact hterm_b1 j hj x
      _ = (S.card : ℝ) * (2 + (r / 2) * P.etaC2Const) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B₁ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  · obtain ⟨S, hS, hcard, hEq⟩ := hlocal_eq x
    have hev : ρ =ᶠ[𝓝 x] fun y ↦ ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
        (fun hj ↦ term j hj y) (fun _ ↦ 0) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball x r, ball_mem_nhds x hr, hEq⟩
    have hev1 : fderiv ℝ ρ =ᶠ[𝓝 x] fun y ↦ ∑ j ∈ S, fderiv ℝ (fun z ↦
        @dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ term j hj z) (fun _ ↦ 0)) y := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq]
      exact (HasFDerivAt.fun_sum fun j hjS ↦ by
        have hj := hS j hjS; simp only [hj, ↓reduceDIte]
        exact ((hterm_c2 j hj).differentiable (by norm_num) y).hasFDerivAt).fderiv
    have hd_sum2 : HasFDerivAt
        (fun y ↦ ∑ j ∈ S, fderiv ℝ (fun z ↦
          @dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ term j hj z) (fun _ ↦ 0)) y)
        (∑ j ∈ S, fderiv ℝ (fderiv ℝ (fun z ↦
          @dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ term j hj z) (fun _ ↦ 0))) x) x :=
      HasFDerivAt.fun_sum fun j hjS ↦ by
        have hj := hS j hjS; simp only [hj, ↓reduceDIte]
        exact (((hterm_c2 j hj).fderiv_right (by norm_num)).differentiable
          one_ne_zero x).hasFDerivAt
    rw [hev1.fderiv_eq, hd_sum2.fderiv]
    calc ‖∑ j ∈ S, fderiv ℝ (fderiv ℝ (fun z ↦
            @dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ term j hj z) (fun _ ↦ 0))) x‖
        ≤ ∑ j ∈ S, ‖fderiv ℝ (fderiv ℝ (fun z ↦
            @dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ term j hj z) (fun _ ↦ 0))) x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ S, (K₂_inv + 4 * P.etaC2Const + (r / 2) * P.etaC2Const) :=
          Finset.sum_le_sum fun j hjS ↦ by
            have hj := hS j hjS; simp only [hj, ↓reduceDIte]; exact hterm_b2 j hj x
      _ = (S.card : ℝ) * (K₂_inv + 4 * P.etaC2Const + (r / 2) * P.etaC2Const) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B₂ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  · -- Boundary flux lower bound `≥ 2/3` at `q ∈ frontier Ω`
    obtain ⟨S, hS, _, hScov⟩ := P.overlap_ball q
    have hEq : ∀ y ∈ ball q r, ρ y = ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
        (fun hj ↦ term j hj y) (fun _ ↦ 0) := fun y hy ↦
      bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦ by
        by_cases hne : P.eta j y ≠ 0
        · have hts : y ∈ tsupport (P.zeta j hj) := subset_tsupport _ (by
            rw [Function.mem_support, P.zeta_eq_one_on_tsupport j hj y (subset_tsupport _ hne)]
            norm_num)
          exact absurd (hScov j hj y (ball_subset_closedBall hy) hts) hjS
        · rw [not_not] at hne; simp [term, hne]
    have hev : ρ =ᶠ[𝓝 q] fun y ↦ ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
        (fun hj ↦ term j hj y) (fun _ ↦ 0) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball q r, ball_mem_nhds q hr, hEq⟩
    have hd_sum : HasFDerivAt (fun y ↦ ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
          (fun hj ↦ term j hj y) (fun _ ↦ 0))
        (∑ j ∈ S, fderiv ℝ (fun y ↦ @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
          (fun hj ↦ term j hj y) (fun _ ↦ 0)) q) q :=
      HasFDerivAt.fun_sum fun j hjS ↦ by
        have hj := hS j hjS; simp only [hj, ↓reduceDIte]
        exact ((hterm_c2 j hj).differentiable (by norm_num) q).hasFDerivAt
    let ν := -inwardUnitNormal Ω q
    rw [inner_gradient_eq_fderiv', hev.fderiv_eq, hd_sum.fderiv, FunLike.coe_sum, Finset.sum_apply]
    have hterm_ge : ∀ j ∈ S, (2 / 3 : ℝ) * P.eta j q ≤
        fderiv ℝ (fun y ↦ @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
          (fun hj ↦ term j hj y) (fun _ ↦ 0)) q ν := fun j hjS ↦ by
      have hj := hS j hjS
      simp only [hj, ↓reduceDIte]
      by_cases hts : q ∈ tsupport (P.eta j)
      · have hinv := P.tsupport_eta_inv_subset j hj q hts
        have hw_lt : ‖(P.chart j hj).invFun q‖ < ρ₁ := by linarith
        have hvc0 : verticalCoord ((P.chart j hj).invFun q) = 0 :=
          ((P.chart j hj).mem_boundary_iff _ hw_lt).mp
            (by rw [(P.chart j hj).right_inv, definingDomainBundle_boundarySet]; exact hq)
        have hvc0' : -vertCoordCLM' d ((P.chart j hj).invFun q) = 0 := by
          change -verticalCoord ((P.chart j hj).invFun q) = 0; rw [hvc0, neg_zero]
        have hd_t : HasFDerivAt (term j hj)
            (P.eta j q • fderiv ℝ (fun y ↦ -vertCoordCLM' d ((P.chart j hj).invFun y)) q +
              (-vertCoordCLM' d ((P.chart j hj).invFun q)) • fderiv ℝ (P.eta j) q) q :=
          ((P.contDiff_eta j).differentiable (by norm_num) q).hasFDerivAt.fun_mul
            ((((vertCoordCLM' d).contDiff.comp (P.chart j hj).contDiff_invFun).neg).differentiable
              (by norm_num) q).hasFDerivAt
        rw [hd_t.fderiv, _root_.add_apply, _root_.smul_apply,
          _root_.smul_apply, hvc0', zero_smul, add_zero, smul_eq_mul]
        have hd_vc : HasFDerivAt (fun y ↦ -vertCoordCLM' d ((P.chart j hj).invFun y))
            (-((vertCoordCLM' d).comp (fderiv ℝ (P.chart j hj).invFun q))) q :=
          ((vertCoordCLM' d).hasFDerivAt.comp q
            ((P.chart j hj).contDiff_invFun.differentiable (by norm_num) q).hasFDerivAt).neg
        rw [hd_vc.fderiv, _root_.neg_apply, ContinuousLinearMap.comp_apply]
        have hge := neg_vertCoord_fderiv_invFun_outwardNormal_ge hd hΩ (P.chart j hj) hq hw_lt
        have hnn := P.eta_nonneg j q
        nlinarith
      · have hev0 : term j hj =ᶠ[𝓝 q] 0 := by
          filter_upwards [(isClosed_tsupport (P.eta j)).isOpen_compl.mem_nhds hts] with y hy
          simp [term, image_eq_zero_of_notMem_tsupport hy]
        have hη0 : P.eta j q = 0 := image_eq_zero_of_notMem_tsupport hts
        rw [hev0.fderiv_eq, fderiv_zero, Pi.zero_apply, _root_.zero_apply, hη0,
          mul_zero]
    have hsum_eta : ∑ j ∈ S, P.eta j q = 1 := by
      have h0 : P.eta0 q = 0 :=
        P.eta0_eq_zero_of_dist_bdry_lt q q (by rw [definingDomainBundle_boundarySet]; exact hq)
          (by rw [sub_self, norm_zero]; positivity)
      have hsum1 := P.sum_eta_eq_one q
        (by rw [definingDomainBundle_interiorSet]; exact frontier_subset_closure hq)
      rw [h0, zero_add] at hsum1
      rw [tsum_eq_sum (s := S)] at hsum1
      · refine (Finset.sum_congr rfl fun j hjS ↦ ?_).symm.trans hsum1
        simp [hS j hjS]
      · intro j hjS
        by_cases hj : j ∈ P.bdryIdx
        · simp only [hj, ↓reduceIte]
          by_contra hne
          have hts : q ∈ tsupport (P.zeta j hj) := subset_tsupport _ (by
            rw [Function.mem_support, P.zeta_eq_one_on_tsupport j hj q (subset_tsupport _ hne)]
            norm_num)
          exact hjS (hScov j hj q (mem_closedBall_self hr.le) hts)
        · simp [hj]
    calc (2 / 3 : ℝ) = (2 / 3 : ℝ) * ∑ j ∈ S, P.eta j q := by rw [hsum_eta, mul_one]
      _ = ∑ j ∈ S, (2 / 3 : ℝ) * P.eta j q := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum hterm_ge

/-- **Global quadratic-growth Neumann barrier**: every open domain $\Omega \subseteq \mathbb{R}^d$
($d \ge 1$) with `HasCkHolderDefiningBoundary 3 α r₀ M Ω` ($0 < \alpha < 1$) admits a global
$C^2(\mathbb{R}^d)$ barrier $\Phi$ with quadratic growth at infinity, linear derivative/Laplacian
bounds in $\Phi$, and strictly positive outward normal derivative on $\partial\Omega$. -/
theorem exists_unbounded_neumann_barrier {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d)
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1) :
    ∃ (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (c₀ C₀ C₁ C₂ : ℝ),
      0 < c₀ ∧ 0 < C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ContDiff ℝ 2 Φ ∧
      (∀ x, c₀ * (1 + ‖x‖ ^ 2) ≤ Φ x ∧ Φ x ≤ C₀ * (1 + ‖x‖ ^ 2)) ∧
      (∀ x, ‖gradient Φ x‖ ≤ C₁ * Φ x) ∧
      (∀ x, |Δ Φ x| ≤ C₂ * Φ x) ∧
      (∀ q ∈ frontier Ω, 0 < ⟪gradient Φ q, -inwardUnitNormal Ω q⟫_ℝ) := by
  obtain ⟨ρ, B₀, B₁, B₂, hB₀, hB₁, hB₂, hρ_c2, hρ0, hρ1, hρ2, hρ_bdry⟩ :=
    exists_global_c2_neumann_aux hd hΩ hα
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (3 * ρ x)
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ g x * h x
  have hg_eq : g = fun x ↦ 1 + ⟪x, x⟫_ℝ := funext fun x ↦ by
    simp [g]
  have hg_c2 : ContDiff ℝ 2 g := by
    rw [hg_eq]; exact contDiff_const.add (contDiff_id.inner ℝ contDiff_id)
  have hh_c2 : ContDiff ℝ 2 h := (contDiff_const.mul hρ_c2).exp
  have hΦ_c2 : ContDiff ℝ 2 Φ := hg_c2.mul hh_c2
  have hg_fd : ∀ x, fderiv ℝ g x = (2 : ℝ) • innerSL ℝ x := fun x ↦ by
    have hd1 := (hasFDerivAt_const (1 : ℝ) x).fun_add
      ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x))
    have hg_eq' : g = fun i ↦ 1 + ⟪id i, id i⟫_ℝ := hg_eq
    rw [hg_eq', hd1.fderiv]
    ext v
    simp only [zero_add, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      id_eq, innerSL_apply_apply, smul_eq_mul, real_inner_comm v x]
    ring
  have hg_fd_norm : ∀ x, ‖fderiv ℝ g x‖ ≤ g x := fun x ↦ by
    rw [hg_fd x, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hin : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
      rw [innerSL_apply_apply, Real.norm_eq_abs]
      exact abs_real_inner_le_norm x v
    dsimp only [g]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have hg_fd2_norm : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ 2 := fun x ↦ by
    have heq : fderiv ℝ g = ((2 : ℝ) • innerSL ℝ) := funext hg_fd
    rw [heq, ContinuousLinearMap.fderiv, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hin : ‖innerSL ℝ (E := EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ ?_
      rw [innerSL_apply_apply, Real.norm_eq_abs]
      exact abs_real_inner_le_norm v w
    linarith
  have hh_pos : ∀ x, 0 < h x := fun x ↦ Real.exp_pos _
  have hh_fd : ∀ x, fderiv ℝ h x = (3 * h x) • fderiv ℝ ρ x := fun x ↦ by
    have hd1 : HasFDerivAt (fun y ↦ 3 * ρ y) ((3 : ℝ) • fderiv ℝ ρ x) x :=
      ((hρ_c2.differentiable (by norm_num) x).hasFDerivAt).const_mul 3
    have hd2 : HasFDerivAt h (h x • ((3 : ℝ) • fderiv ℝ ρ x)) x := hd1.exp
    rw [hd2.fderiv, smul_smul, mul_comm]
  have hh_fd_norm : ∀ x, ‖fderiv ℝ h x‖ ≤ (3 * B₁) * h x := fun x ↦ by
    rw [hh_fd x, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (hρ1 x) (by positivity : 0 ≤ 3 * h x)
    linarith
  have hh_fd2_norm : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ (9 * B₁ ^ 2 + 3 * B₂) * h x := fun x ↦ by
    have heq : fderiv ℝ h = fun y ↦ (3 * h y) • fderiv ℝ ρ y := funext hh_fd
    rw [heq]
    have h1 := norm_fderiv_smul_clm_le
      ((hh_c2.differentiable (by norm_num) x).const_mul 3)
      ((hρ_c2.fderiv_right (by norm_num)).differentiable one_ne_zero x)
    have h3h : ‖fderiv ℝ (fun y ↦ 3 * h y) x‖ ≤ (9 * B₁) * h x := by
      have hd := ((hh_c2.differentiable (by norm_num) x).hasFDerivAt).const_mul 3
      rw [hd.fderiv, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      linarith [hh_fd_norm x]
    have h3h_abs : |3 * h x| = 3 * h x := abs_of_pos (by positivity)
    rw [h3h_abs] at h1
    have h2 := mul_le_mul h3h (hρ1 x) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (hρ2 x) (by positivity : 0 ≤ 3 * h x)
    nlinarith
  set c₀ : ℝ := Real.exp (-3 * B₀)
  set C₀ : ℝ := Real.exp (3 * B₀)
  set C₁ : ℝ := 1 + 3 * B₁
  set C₂ : ℝ := (d : ℝ) * (2 + 6 * B₁ + 9 * B₁ ^ 2 + 3 * B₂)
  refine ⟨Φ, c₀, C₀, C₁, C₂, Real.exp_pos _, Real.exp_pos _, by positivity, by positivity,
    hΦ_c2, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun q hq ↦ ?_⟩
  · have hg_pos : 0 < g x := by dsimp [g]; positivity
    have hρ_bd := abs_le.mp (hρ0 x)
    have hlo : c₀ ≤ h x := Real.exp_le_exp.mpr (by linarith)
    have hhi : h x ≤ C₀ := Real.exp_le_exp.mpr (by linarith)
    constructor
    · calc c₀ * (1 + ‖x‖ ^ 2) = g x * c₀ := by dsimp [g]; ring
        _ ≤ g x * h x := mul_le_mul_of_nonneg_left hlo hg_pos.le
    · calc g x * h x ≤ g x * C₀ := mul_le_mul_of_nonneg_left hhi hg_pos.le
        _ = C₀ * (1 + ‖x‖ ^ 2) := by dsimp [g]; ring
  · rw [gradient, LinearIsometryEquiv.norm_map]
    have hg_pos : 0 < g x := by dsimp [g]; positivity
    have h1 := norm_fderiv_mul_le'
      (hg_c2.differentiable (by norm_num) x) (hh_c2.differentiable (by norm_num) x)
    have hg_abs : |g x| = g x := abs_of_pos hg_pos
    have hh_abs : |h x| = h x := abs_of_pos (hh_pos x)
    rw [hg_abs, hh_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left (hh_fd_norm x) hg_pos.le
    have h3 := mul_le_mul_of_nonneg_left (hg_fd_norm x) (hh_pos x).le
    dsimp only [Φ, C₁]
    nlinarith
  · refine (abs_laplacian_le_dim_mul_norm_fderiv2
      ((hΦ_c2.fderiv_right (by norm_num)).differentiable one_ne_zero x)).trans ?_
    have hg_pos : 0 < g x := by dsimp [g]; positivity
    have h1 := norm_fderiv2_mul_le' hg_c2 hh_c2 x
    have hg_abs : |g x| = g x := abs_of_pos hg_pos
    have hh_abs : |h x| = h x := abs_of_pos (hh_pos x)
    have hg_ge1 : 1 ≤ g x := by dsimp [g]; linarith [sq_nonneg ‖x‖]
    rw [hg_abs, hh_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left (hh_fd2_norm x) hg_pos.le
    have h3 := mul_le_mul (hg_fd_norm x) (hh_fd_norm x) (norm_nonneg _) hg_pos.le
    have h4 := mul_le_mul_of_nonneg_left (hg_fd2_norm x) (hh_pos x).le
    have hfd2_le : ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ (2 + 6 * B₁ + 9 * B₁ ^ 2 + 3 * B₂) * Φ x := by
      dsimp only [Φ]
      nlinarith [hh_pos x]
    exact (mul_le_mul_of_nonneg_left hfd2_le (Nat.cast_nonneg d)).trans_eq (by dsimp [C₂]; ring)
  · let ν := -inwardUnitNormal Ω q
    have hν_norm : ‖ν‖ = 1 := by
      simp only [ν, norm_neg]; exact hΩ.norm_inwardUnitNormal hq
    have hd_Φ : HasFDerivAt Φ (g q • fderiv ℝ h q + h q • fderiv ℝ g q) q :=
      (hg_c2.differentiable (by norm_num) q).hasFDerivAt.fun_mul
        (hh_c2.differentiable (by norm_num) q).hasFDerivAt
    rw [inner_gradient_eq_fderiv', hd_Φ.fderiv, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      hh_fd q, _root_.smul_apply, smul_eq_mul, ← inner_gradient_eq_fderiv']
    have h1 : |fderiv ℝ g q ν| ≤ g q := by
      calc |fderiv ℝ g q ν| = ‖fderiv ℝ g q ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ g q‖ * ‖ν‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ g q‖ := by rw [hν_norm, mul_one]
        _ ≤ g q := hg_fd_norm q
    have h2 : -g q ≤ fderiv ℝ g q (-inwardUnitNormal Ω q) := (abs_le.mp h1).1
    have h3 : (2 / 3 : ℝ) ≤ ⟪gradient ρ q, -inwardUnitNormal Ω q⟫_ℝ := hρ_bdry q hq
    have hg_pos : 0 < g q := by dsimp [g]; positivity
    have hh_p : 0 < h q := hh_pos q
    have h4 : 2 * g q * h q ≤ g q * (3 * h q * ⟪gradient ρ q, -inwardUnitNormal Ω q⟫_ℝ) := by
      nlinarith [mul_pos hg_pos hh_p]
    have h5 : -(g q * h q) ≤ h q * fderiv ℝ g q (-inwardUnitNormal Ω q) := by
      nlinarith
    nlinarith [mul_pos hg_pos hh_p]

end UnboundedBarrier

/-! ### Section 3: Unified Phragmén–Lindelöf Neumann Comparison Principle -/

section PhragmenLindelofComparison

private lemma gradient_sub_apply'' {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y - g y) x = gradient f x - gradient g x := by
  ext i
  rw [PiLp.sub_apply, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
    gradient_apply_eq_fderiv, (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv, sub_apply]

private lemma gradient_const_mul'' {d : ℕ} (κ : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ κ * f y) x = κ • gradient f x := by
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
    (hf.hasFDerivAt.const_mul κ).fderiv, smul_apply, smul_eq_mul]

/-- **Core Phragmén–Lindelöf Neumann barrier comparison theorem**: for any classical parabolic
subsolution $u$ (with $C^2(\mathbb{R}^d)$ spatial slices $U(t)$ agreeing with $u(t)$ on
$\overline{\Omega}$) bounded above on $[0, T] \times \overline{\Omega}$, satisfying the
homogeneous (or nonpositive) outward Neumann condition on $(0, T] \times \partial\Omega$ and the
one-sided differential inequality
$\partial_t u - a \Delta U + \langle b, \nabla U \rangle \le M_c u + e^{\lambda t} M_f$
whenever $u > 0$, if $u(0, x) \le A + B \Phi(x)$ on $\overline{\Omega}$ then
$e^{-\lambda t} u(t, x) \le \max(A, M_f / (\lambda - M_c)) + B e^{\mu t} \Phi(x)$
throughout $[0, T] \times \overline{\Omega}$ with $\mu = a C_2 + M_b C_1 + 1$. -/
theorem le_of_parabolic_neumann_barrier {d : ℕ} {α r₀ M T a Mb Mc lam A B Mf : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C₀ C₁ C₂ : ℝ}
    (hc₀ : 0 < c₀) (hΦ_c2 : ContDiff ℝ 2 Φ)
    (hΦ_grow : ∀ x, c₀ * (1 + ‖x‖ ^ 2) ≤ Φ x ∧ Φ x ≤ C₀ * (1 + ‖x‖ ^ 2))
    (hΦ_grad : ∀ x, ‖gradient Φ x‖ ≤ C₁ * Φ x)
    (hΦ_lap : ∀ x, |Δ Φ x| ≤ C₂ * Φ x)
    (hΦ_bdry : ∀ q ∈ frontier Ω, 0 < ⟪gradient Φ q, -inwardUnitNormal Ω q⟫_ℝ)
    (_hT : 0 < T) (ha : 0 < a) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc) (hlam : Mc < lam)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hMf : 0 ≤ Mf)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ‖b t x‖ ≤ Mb)
    {u U dt_u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closure Ω))
    (hu_bdd : ∃ Mu : ℝ, ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, u t x ≤ Mu)
    (hU_eq : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, U t x = u t x)
    (hU_c2 : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (U t))
    (hu_tdiff : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω,
      HasDerivWithinAt (fun s ↦ u s x) (dt_u t x) (Icc 0 T) t)
    (hu_pde : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, 0 < u t x →
      dt_u t x - a * Δ (U t) x + ⟪b t x, gradient (U t) x⟫_ℝ ≤
        Mc * u t x + Real.exp (lam * t) * (Mf + B * Φ x))
    (hu_bc : ∀ t ∈ Ioc 0 T, ∀ q ∈ frontier Ω,
      ⟪gradient (U t) q, -inwardUnitNormal Ω q⟫_ℝ ≤ 0)
    (hu₀ : ∀ x ∈ closure Ω, u 0 x ≤ A + B * Φ x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      Real.exp (-lam * t) * u t x ≤
        max A (Mf / (lam - Mc)) + B * Real.exp ((a * C₂ + Mb * C₁ + 2) * t) * Φ x := by
  set μ : ℝ := a * C₂ + Mb * C₁ + 2
  have hΦ_pos : ∀ y, 0 < Φ y := fun y ↦ lt_of_lt_of_le (by positivity) (hΦ_grow y).1
  have hC₁_nn : 0 ≤ C₁ := by
    have h1 := (norm_nonneg (gradient Φ 0)).trans (hΦ_grad 0)
    exact nonneg_of_mul_nonneg_left h1 (hΦ_pos 0)
  have hC₂_nn : 0 ≤ C₂ := by
    have h1 := (abs_nonneg (Δ Φ 0)).trans (hΦ_lap 0)
    exact nonneg_of_mul_nonneg_left h1 (hΦ_pos 0)
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hlam_pos : 0 < lam := lt_of_le_of_lt hMc hlam
  obtain ⟨Mu, hMu⟩ := hu_bdd
  intro t ht x hx
  set K_rhs : ℝ := max A (Mf / (lam - Mc))
  have hK_nn : 0 ≤ K_rhs := le_trans hA (le_max_left _ _)
  -- Reduce to showing for every `ε > 0`, `w_ε(t, x) ≤ K_rhs`.
  suffices hε_all : ∀ ε : ℝ, 0 < ε →
      Real.exp (-lam * t) * u t x - (B + ε) * Real.exp (μ * t) * Φ x ≤ K_rhs by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    set EμΦ := Real.exp (μ * t) * Φ x
    have hEμΦ_pos : 0 < EμΦ := mul_pos (Real.exp_pos _) (hΦ_pos x)
    have h1 := hε_all (δ / (2 * EμΦ)) (by positivity)
    have hmul : (δ / (2 * EμΦ)) * EμΦ = δ / 2 := by
      have hne : EμΦ ≠ 0 := hEμΦ_pos.ne'
      field_simp [hne]
    have h2 : Real.exp (-lam * t) * u t x ≤ K_rhs + B * EμΦ + δ / 2 := by
      dsimp only [EμΦ] at hmul ⊢
      linarith
    linarith
  intro ε hε
  set β : ℝ := B + ε
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  let w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ Real.exp (-lam * p.1) * u p.1 p.2 - β * Real.exp (μ * p.1) * Φ p.2
  have hw_cont : ContinuousOn w (Icc 0 T ×ˢ closure Ω) := by
    have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (-lam * p.1)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    have h2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        β * Real.exp (μ * p.1) * Φ p.2) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
        (hΦ_c2.continuous.comp continuous_snd)
    exact (h1.continuousOn.mul hu_cont).sub h2.continuousOn
  -- Choose `R` large enough that `w(s, y) ≤ w(t, x)` for all `‖y‖ > R` and `s ∈ [0, T]`.
  set M_cap : ℝ := max (max Mu 0) (max (-w (t, x)) 0) + 1
  have hMcap_pos : 0 < M_cap := by
    have : 0 ≤ max (max Mu 0) (max (-w (t, x)) 0) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    dsimp [M_cap]; linarith
  set R : ℝ := max ‖x‖ (Real.sqrt (2 * M_cap / (β * c₀)) + 1)
  have hR_ge_x : ‖x‖ ≤ R := le_max_left _ _
  have hR_ge_sq : Real.sqrt (2 * M_cap / (β * c₀)) + 1 ≤ R := le_max_right _ _
  have hK_cpt : IsCompact (Icc 0 T ×ˢ (closure Ω ∩ closedBall 0 R)) :=
    isCompact_Icc.prod ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).inter_left
      isClosed_closure)
  have htx_mem : (t, x) ∈ Icc 0 T ×ˢ (closure Ω ∩ closedBall 0 R) :=
    ⟨ht, hx, by simpa [mem_closedBall, dist_zero_right] using hR_ge_x⟩
  have hw_cont_K : ContinuousOn w (Icc 0 T ×ˢ (closure Ω ∩ closedBall 0 R)) :=
    hw_cont.mono (Set.prod_mono Subset.rfl inter_subset_left)
  obtain ⟨⟨t₀, x₀⟩, hp₀_mem, hp₀_max_K⟩ := hK_cpt.exists_isMaxOn ⟨(t, x), htx_mem⟩ hw_cont_K
  have hw_le_max : w (t, x) ≤ w (t₀, x₀) := isMaxOn_iff.mp hp₀_max_K (t, x) htx_mem
  -- Show `(t₀, x₀)` is a global maximum of `w` over ALL of `Icc 0 T ×ˢ closure Ω`.
  have hp₀_max : IsMaxOn w (Icc 0 T ×ˢ closure Ω) (t₀, x₀) := by
    rw [isMaxOn_iff]
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    by_cases hyR : ‖y‖ ≤ R
    · exact isMaxOn_iff.mp hp₀_max_K (s, y)
        ⟨hs, hy, by simpa [mem_closedBall, dist_zero_right] using hyR⟩
    · push Not at hyR
      have hsq_lt : 2 * M_cap / (β * c₀) < 1 + ‖y‖ ^ 2 := by
        have h1 : Real.sqrt (2 * M_cap / (β * c₀)) < ‖y‖ := by linarith
        have h2 : (Real.sqrt (2 * M_cap / (β * c₀))) ^ 2 < ‖y‖ ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * M_cap / (β * c₀))]) h1
        rw [Real.sq_sqrt (by positivity)] at h2
        linarith
      have hΦ_gt : 2 * M_cap / β < Φ y := by
        have h1 := mul_lt_mul_of_pos_left hsq_lt hc₀
        have h2 : c₀ * (2 * M_cap / (β * c₀)) = 2 * M_cap / β := by
          have hc₀_ne : c₀ ≠ 0 := hc₀.ne'
          have hβ_ne : β ≠ 0 := hβ_pos.ne'
          field_simp [hc₀_ne, hβ_ne]
        linarith [(hΦ_grow y).1]
      have hβΦ_gt : 2 * M_cap < β * Real.exp (μ * s) * Φ y := by
        have h1 : 1 ≤ Real.exp (μ * s) := Real.one_le_exp (mul_nonneg hμ_pos.le hs.1)
        have h2 : 2 * M_cap < β * Φ y := by
          have := mul_lt_mul_of_pos_left hΦ_gt hβ_pos
          rwa [mul_div_cancel₀ _ hβ_pos.ne'] at this
        have h3 : β * Φ y ≤ β * Real.exp (μ * s) * Φ y := by
          nlinarith [hΦ_pos y]
        linarith
      have hexp_le1 : Real.exp (-lam * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hlam_pos])
      have hu_le_cap : Real.exp (-lam * s) * u s y ≤ M_cap := by
        have h1 : u s y ≤ max Mu 0 := (hMu s hs y hy).trans (le_max_left _ _)
        have h2 : Real.exp (-lam * s) * u s y ≤ 1 * max Mu 0 := by
          have hexp_pos : 0 < Real.exp (-lam * s) := Real.exp_pos _
          calc Real.exp (-lam * s) * u s y
              ≤ Real.exp (-lam * s) * max Mu 0 :=
                mul_le_mul_of_nonneg_left h1 hexp_pos.le
            _ ≤ 1 * max Mu 0 := mul_le_mul_of_nonneg_right hexp_le1 (le_max_right _ _)
        have h3 : max Mu 0 ≤ max (max Mu 0) (max (-w (t, x)) 0) := le_max_left _ _
        dsimp [M_cap]; linarith
      have hw_lt : w (s, y) ≤ w (t, x) := by
        have hneg : -w (t, x) ≤ M_cap :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by dsimp [M_cap]; linarith)
        dsimp only [w]; linarith
      exact hw_lt.trans hw_le_max
  -- Analyze the global maximizer `(t₀, x₀) ∈ Icc 0 T ×ˢ closure Ω`.
  have ht₀_mem : t₀ ∈ Icc 0 T := hp₀_mem.1
  have hx₀_cl : x₀ ∈ closure Ω := hp₀_mem.2.1
  suffices hmax_le : w (t₀, x₀) ≤ K_rhs from hw_le_max.trans hmax_le
  rcases eq_or_lt_of_le ht₀_mem.1 with ht₀_zero | ht₀_pos
  · -- Case 1: `t₀ = 0`
    rw [← ht₀_zero]
    dsimp only [w]
    simp only [mul_zero, Real.exp_zero, one_mul, mul_one]
    have h0 := hu₀ x₀ hx₀_cl
    have hA_le : A ≤ K_rhs := le_max_left _ _
    have hΦp := hΦ_pos x₀
    dsimp only [β]
    nlinarith
  · -- `t₀ ∈ Ioc 0 T`
    have ht₀_ioc : t₀ ∈ Ioc 0 T := ⟨ht₀_pos, ht₀_mem.2⟩
    set E₀ : ℝ := Real.exp (-lam * t₀)
    set F₀ : ℝ := β * Real.exp (μ * t₀)
    have hE₀_pos : 0 < E₀ := Real.exp_pos _
    have hF₀_pos : 0 < F₀ := mul_pos hβ_pos (Real.exp_pos _)
    let v_slice : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ E₀ * U t₀ y - F₀ * Φ y
    have hv_slice_c2 : ContDiff ℝ 2 v_slice :=
      (contDiff_const.mul (hU_c2 t₀ ht₀_ioc)).sub (contDiff_const.mul hΦ_c2)
    have hv_slice_eq_w : ∀ y ∈ closure Ω, v_slice y = w (t₀, y) := fun y hy ↦ by
      dsimp only [v_slice, w, E₀, F₀]
      rw [hU_eq t₀ ht₀_ioc y hy]
    have hv_slice_max : IsMaxOn v_slice (closure Ω) x₀ := by
      rw [isMaxOn_iff]
      intro y hy
      rw [hv_slice_eq_w y hy, hv_slice_eq_w x₀ hx₀_cl]
      exact isMaxOn_iff.mp hp₀_max (t₀, y) ⟨ht₀_mem, hy⟩
    by_cases hx₀_fr : x₀ ∈ frontier Ω
    · -- Case 2: Lateral boundary `x₀ ∈ frontier Ω` (contradicts strict outward-flux barrier)
      have hsign := nonneg_inner_outwardNormal_of_isMaxOn_defining hΩ
        (hv_slice_c2.of_le (by norm_num)) hx₀_fr hv_slice_max
      have hd_U : DifferentiableAt ℝ (U t₀) x₀ :=
        (hU_c2 t₀ ht₀_ioc).differentiable (by norm_num) x₀
      have hd_Φ : DifferentiableAt ℝ Φ x₀ := hΦ_c2.differentiable (by norm_num) x₀
      have hgrad_v : gradient v_slice x₀ = E₀ • gradient (U t₀) x₀ - F₀ • gradient Φ x₀ := by
        dsimp only [v_slice]
        rw [gradient_sub_apply'' (hd_U.const_mul _) (hd_Φ.const_mul _),
          gradient_const_mul'' _ hd_U, gradient_const_mul'' _ hd_Φ]
      rw [hgrad_v, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hsign
      have hU_bc := hu_bc t₀ ht₀_ioc x₀ hx₀_fr
      have hΦ_b := hΦ_bdry x₀ hx₀_fr
      nlinarith
    · -- Case 3: Interior point `x₀ ∈ Ω`
      have hx₀_int : x₀ ∈ Ω := by
        by_contra hnot
        exact hx₀_fr ⟨hx₀_cl, by rwa [hΩ.isOpen.interior_eq]⟩
      rcases le_or_gt (u t₀ x₀) 0 with hu_nonpos | hu_pos
      · have hΦp := hΦ_pos x₀
        have hw_nonpos : w (t₀, x₀) ≤ 0 := by
          dsimp only [w]; nlinarith [hE₀_pos, hF₀_pos]
        exact hw_nonpos.trans hK_nn
      · -- Spatial local max at `x₀ ∈ Ω`
        have hloc_sp : IsLocalMax v_slice x₀ := by
          filter_upwards [hΩ.isOpen.mem_nhds hx₀_int] with y hy
          exact isMaxOn_iff.mp hv_slice_max y (subset_closure hy)
        have hgrad_v0 : gradient v_slice x₀ = 0 := by
          ext i
          rw [PiLp.zero_apply, gradient_apply_eq_fderiv, hloc_sp.fderiv_eq_zero, zero_apply]
        have hlap_v_nonpos : Δ v_slice x₀ ≤ 0 :=
          TauCeti.laplacian_nonpos_of_isLocalMax hv_slice_c2.contDiffAt hloc_sp
        have hd_U : DifferentiableAt ℝ (U t₀) x₀ :=
          (hU_c2 t₀ ht₀_ioc).differentiable (by norm_num) x₀
        have hd_Φ : DifferentiableAt ℝ Φ x₀ := hΦ_c2.differentiable (by norm_num) x₀
        have hgrad_rel : E₀ • gradient (U t₀) x₀ = F₀ • gradient Φ x₀ := by
          have hg := hgrad_v0
          dsimp only [v_slice] at hg
          rw [gradient_sub_apply'' (hd_U.const_mul _) (hd_Φ.const_mul _),
            gradient_const_mul'' _ hd_U, gradient_const_mul'' _ hd_Φ, sub_eq_zero] at hg
          exact hg
        have hlap_rel : E₀ * Δ (U t₀) x₀ ≤ F₀ * Δ Φ x₀ := by
          have hv_eq2 : v_slice = E₀ • U t₀ + (-F₀) • Φ := by
            ext y; simp [v_slice, Pi.add_apply, Pi.smul_apply]; ring
          have hlap_add : Δ v_slice x₀ = Δ (E₀ • U t₀) x₀ + Δ ((-F₀) • Φ) x₀ := by
            rw [hv_eq2]
            exact ((hU_c2 t₀ ht₀_ioc).const_smul E₀).contDiffAt.laplacian_add
              (hΦ_c2.const_smul (-F₀)).contDiffAt
          rw [hlap_add, InnerProductSpace.laplacian_smul E₀ (hU_c2 t₀ ht₀_ioc).contDiffAt,
            InnerProductSpace.laplacian_smul (-F₀) hΦ_c2.contDiffAt,
            smul_eq_mul, smul_eq_mul, neg_mul] at hlap_v_nonpos
          linarith
        -- Left time derivative at `t₀` on `Iic t₀`
        let vt : ℝ → ℝ := fun s ↦ w (s, x₀)
        have hvt_max : IsLocalMaxOn vt (Iic t₀) t₀ := by
          filter_upwards [Icc_mem_nhdsLE ht₀_pos] with s hs
          exact isMaxOn_iff.mp hp₀_max (s, x₀) ⟨⟨hs.1, hs.2.trans ht₀_mem.2⟩, hx₀_cl⟩
        have hd_vt : HasDerivWithinAt vt
            ((-lam * E₀ * u t₀ x₀ + E₀ * dt_u t₀ x₀) - μ * F₀ * Φ x₀) (Iic t₀) t₀ := by
          have hd_exp1 : HasDerivWithinAt (fun s ↦ Real.exp (-lam * s))
              (-lam * E₀) (Iic t₀) t₀ := by
            have h1 := (((hasDerivAt_id t₀).const_mul (-lam)).exp).hasDerivWithinAt (s := Iic t₀)
            exact h1.congr_deriv (by dsimp [E₀]; ring)
          have hd_u_iic : HasDerivWithinAt (fun s ↦ u s x₀) (dt_u t₀ x₀) (Iic t₀) t₀ := by
            have h1 := (hu_tdiff t₀ ht₀_ioc x₀ hx₀_int).mono
              (show Icc 0 t₀ ⊆ Icc 0 T from Icc_subset_Icc_right ht₀_mem.2)
            exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE ht₀_pos)
          have hd_exp2 : HasDerivWithinAt (fun s ↦ β * Real.exp (μ * s) * Φ x₀)
              (μ * F₀ * Φ x₀) (Iic t₀) t₀ := by
            have h1 := (((((hasDerivAt_id t₀).const_mul μ).exp).const_mul β).mul_const
              (Φ x₀)).hasDerivWithinAt (s := Iic t₀)
            exact h1.congr_deriv (by dsimp [F₀]; ring)
          exact (hd_exp1.mul hd_u_iic).sub hd_exp2
        have hdt_nonneg : 0 ≤ (-lam * E₀ * u t₀ x₀ + E₀ * dt_u t₀ x₀) - μ * F₀ * Φ x₀ :=
          hvt_max.hasDerivWithinAt_Iic_nonneg hd_vt
        -- Combine with PDE inequality and barrier differential inequality
        have hdrift_rel : E₀ * ⟪b t₀ x₀, gradient (U t₀) x₀⟫_ℝ =
            F₀ * ⟪b t₀ x₀, gradient Φ x₀⟫_ℝ := by
          rw [← real_inner_smul_right, hgrad_rel, real_inner_smul_right]
        have hdrift_Φ : |⟪b t₀ x₀, gradient Φ x₀⟫_ℝ| ≤ Mb * C₁ * Φ x₀ := by
          calc |⟪b t₀ x₀, gradient Φ x₀⟫_ℝ|
              ≤ ‖b t₀ x₀‖ * ‖gradient Φ x₀‖ := abs_real_inner_le_norm _ _
            _ ≤ Mb * (C₁ * Φ x₀) := mul_le_mul (hb t₀ ht₀_ioc x₀ hx₀_int) (hΦ_grad x₀)
                (norm_nonneg _) hMb
            _ = Mb * C₁ * Φ x₀ := by ring
        have hpde := hu_pde t₀ ht₀_ioc x₀ hx₀_int hu_pos
        have hpde_E : E₀ * (dt_u t₀ x₀ - a * Δ (U t₀) x₀ + ⟪b t₀ x₀, gradient (U t₀) x₀⟫_ℝ) ≤
            E₀ * (Mc * u t₀ x₀ + Real.exp (lam * t₀) * (Mf + B * Φ x₀)) :=
          mul_le_mul_of_nonneg_left hpde hE₀_pos.le
        have hE_cancel : E₀ * Real.exp (lam * t₀) = 1 := by
          dsimp only [E₀]; rw [← Real.exp_add]; simp
        have hE_rhs : E₀ * (Mc * u t₀ x₀ + Real.exp (lam * t₀) * (Mf + B * Φ x₀)) =
            Mc * (E₀ * u t₀ x₀) + Mf + B * Φ x₀ := by
          calc E₀ * (Mc * u t₀ x₀ + Real.exp (lam * t₀) * (Mf + B * Φ x₀))
              = Mc * (E₀ * u t₀ x₀) + (E₀ * Real.exp (lam * t₀)) * (Mf + B * Φ x₀) := by ring
            _ = Mc * (E₀ * u t₀ x₀) + Mf + B * Φ x₀ := by rw [hE_cancel, one_mul]; ring
        have hbar_gt : B * Φ x₀ < μ * F₀ * Φ x₀ - a * (F₀ * Δ Φ x₀) +
            F₀ * ⟪b t₀ x₀, gradient Φ x₀⟫_ℝ := by
          have h1 : -(a * C₂ * Φ x₀) ≤ -a * Δ Φ x₀ := by
            have hle := (abs_le.mp (hΦ_lap x₀)).2
            have hmul := mul_le_mul_of_nonneg_left hle ha.le
            linarith only [hmul]
          have h2 : -(Mb * C₁ * Φ x₀) ≤ ⟪b t₀ x₀, gradient Φ x₀⟫_ℝ := (abs_le.mp hdrift_Φ).1
          have h3 : 2 * Φ x₀ ≤ μ * Φ x₀ - a * Δ Φ x₀ + ⟪b t₀ x₀, gradient Φ x₀⟫_ℝ := by
            have hμ_def : μ * Φ x₀ = a * C₂ * Φ x₀ + Mb * C₁ * Φ x₀ + 2 * Φ x₀ := by
              dsimp only [μ]; ring
            linarith only [h1, h2, hμ_def]
          have h4 : F₀ * (2 * Φ x₀) ≤ F₀ * (μ * Φ x₀ - a * Δ Φ x₀ +
              ⟪b t₀ x₀, gradient Φ x₀⟫_ℝ) := mul_le_mul_of_nonneg_left h3 hF₀_pos.le
          have hexp_ge1 : 1 ≤ Real.exp (μ * t₀) := Real.one_le_exp (by positivity)
          have hB_lt_F₀ : B < F₀ := by
            have h1' : B < β := by dsimp only [β]; linarith only [hε]
            have h2' : β ≤ F₀ := le_mul_of_one_le_right hβ_pos.le hexp_ge1
            exact lt_of_lt_of_le h1' h2'
          have h5 : B * Φ x₀ < F₀ * (2 * Φ x₀) := by
            have hlt := mul_lt_mul_of_pos_right hB_lt_F₀ (hΦ_pos x₀)
            have hpos' := mul_pos hF₀_pos (hΦ_pos x₀)
            linarith only [hlt, hpos']
          have h6 : F₀ * (μ * Φ x₀ - a * Δ Φ x₀ + ⟪b t₀ x₀, gradient Φ x₀⟫_ℝ) =
              μ * F₀ * Φ x₀ - a * (F₀ * Δ Φ x₀) + F₀ * ⟪b t₀ x₀, gradient Φ x₀⟫_ℝ := by ring
          linarith only [h4, h5, h6]
        have hlap_a : a * (E₀ * Δ (U t₀) x₀) ≤ a * (F₀ * Δ Φ x₀) :=
          mul_le_mul_of_nonneg_left hlap_rel ha.le
        have hexp_lhs :
            E₀ * (dt_u t₀ x₀ - a * Δ (U t₀) x₀ + ⟪b t₀ x₀, gradient (U t₀) x₀⟫_ℝ) =
              E₀ * dt_u t₀ x₀ - a * (E₀ * Δ (U t₀) x₀) +
                E₀ * ⟪b t₀ x₀, gradient (U t₀) x₀⟫_ℝ := by ring
        have hkey : (lam - Mc) * (E₀ * u t₀ x₀) ≤ Mf := by
          have hcomb : E₀ * dt_u t₀ x₀ - a * (E₀ * Δ (U t₀) x₀) +
              E₀ * ⟪b t₀ x₀, gradient (U t₀) x₀⟫_ℝ ≤
              Mc * (E₀ * u t₀ x₀) + Mf + B * Φ x₀ := by linarith only [hpde_E, hE_rhs, hexp_lhs]
          have hmul_lam : (lam - Mc) * (E₀ * u t₀ x₀) =
              lam * E₀ * u t₀ x₀ - Mc * (E₀ * u t₀ x₀) := by ring
          linarith only [hdt_nonneg, hlap_a, hdrift_rel, hcomb, hbar_gt, hmul_lam]
        have hdiv : E₀ * u t₀ x₀ ≤ Mf / (lam - Mc) :=
          (le_div_iff₀ (sub_pos.mpr hlam)).mpr (by linarith only [hkey])
        have hle_K : E₀ * u t₀ x₀ ≤ K_rhs := hdiv.trans (le_max_right _ _)
        have hFΦ_pos : 0 < F₀ * Φ x₀ := mul_pos hF₀_pos (hΦ_pos x₀)
        dsimp only [w]
        have hsub : E₀ * u t₀ x₀ - F₀ * Φ x₀ ≤ K_rhs := by linarith only [hle_K, hFΦ_pos]
        simpa only [E₀, F₀] using hsub

/-- **One-sided unbounded parabolic Neumann weak maximum principle** (`B = 0` specialization of
`le_of_parabolic_neumann_barrier`, hiding the auxiliary barrier $\Phi$). -/
theorem le_of_parabolic_neumann_subsolution {d : ℕ} {α r₀ M T a Mb Mc lam A Mf : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d)
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    (hT : 0 < T) (ha : 0 < a) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc) (hlam : Mc < lam)
    (hA : 0 ≤ A) (hMf : 0 ≤ Mf)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ‖b t x‖ ≤ Mb)
    {u U dt_u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closure Ω))
    (hu_bdd : ∃ Mu : ℝ, ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, u t x ≤ Mu)
    (hU_eq : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, U t x = u t x)
    (hU_c2 : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (U t))
    (hu_tdiff : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω,
      HasDerivWithinAt (fun s ↦ u s x) (dt_u t x) (Icc 0 T) t)
    (hu_pde : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, 0 < u t x →
      dt_u t x - a * Δ (U t) x + ⟪b t x, gradient (U t) x⟫_ℝ ≤
        Mc * u t x + Real.exp (lam * t) * Mf)
    (hu_bc : ∀ t ∈ Ioc 0 T, ∀ q ∈ frontier Ω,
      ⟪gradient (U t) q, -inwardUnitNormal Ω q⟫_ℝ ≤ 0)
    (hu₀ : ∀ x ∈ closure Ω, u 0 x ≤ A) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      Real.exp (-lam * t) * u t x ≤ max A (Mf / (lam - Mc)) := by
  obtain ⟨Φ, c₀, C₀, C₁, C₂, hc₀, _, _, _, hΦ_c2, hΦ_grow, hΦ_grad, hΦ_lap, hΦ_bdry⟩ :=
    exists_unbounded_neumann_barrier hd hΩ hα
  intro t ht x hx
  have h1 := le_of_parabolic_neumann_barrier hΩ hc₀ hΦ_c2 hΦ_grow hΦ_grad hΦ_lap hΦ_bdry
    hT ha hMb hMc hlam hA le_rfl hMf hb hu_cont hu_bdd hU_eq hU_c2 hu_tdiff
    (fun s hs y hy hpos ↦ by simpa using hu_pde s hs y hy hpos) hu_bc
    (fun y hy ↦ by simpa using hu₀ y hy) t ht x hx
  simpa using h1

/-- **Two-sided unbounded parabolic Neumann weak maximum principle** yielding a priori global
bounds, uniqueness, and $e^{-\lambda t}$-weighted $C^0$ contraction estimates. -/
theorem abs_le_of_parabolic_neumann_subsolution {d : ℕ} {α r₀ M T a Mb Mc lam A Mf : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d)
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    (hT : 0 < T) (ha : 0 < a) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc) (hlam : Mc < lam)
    (hA : 0 ≤ A) (hMf : 0 ≤ Mf)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ‖b t x‖ ≤ Mb)
    {u U dt_u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closure Ω))
    (hu_bdd : ∃ Mu : ℝ, ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, |u t x| ≤ Mu)
    (hU_eq : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, U t x = u t x)
    (hU_c2 : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (U t))
    (hu_tdiff : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω,
      HasDerivWithinAt (fun s ↦ u s x) (dt_u t x) (Icc 0 T) t)
    (hu_pde : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω,
      |dt_u t x - a * Δ (U t) x + ⟪b t x, gradient (U t) x⟫_ℝ| ≤
        Mc * |u t x| + Real.exp (lam * t) * Mf)
    (hu_bc : ∀ t ∈ Ioc 0 T, ∀ q ∈ frontier Ω,
      ⟪gradient (U t) q, -inwardUnitNormal Ω q⟫_ℝ = 0)
    (hu₀ : ∀ x ∈ closure Ω, |u 0 x| ≤ A) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      Real.exp (-lam * t) * |u t x| ≤ max A (Mf / (lam - Mc)) := by
  obtain ⟨Mu, hMu⟩ := hu_bdd
  have hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      Real.exp (-lam * t) * u t x ≤ max A (Mf / (lam - Mc)) :=
    le_of_parabolic_neumann_subsolution hd hΩ hα hT ha hMb hMc hlam hA hMf hb hu_cont
      ⟨Mu, fun t ht x hx ↦ (abs_le.mp (hMu t ht x hx)).2⟩ hU_eq hU_c2 hu_tdiff
      (fun t ht x hx hupos ↦ by
        have h1 := (abs_le.mp (hu_pde t ht x hx)).2
        rwa [abs_of_pos hupos] at h1)
      (fun t ht q hq ↦ (hu_bc t ht q hq).le)
      (fun x hx ↦ (abs_le.mp (hu₀ x hx)).2)
  have hneg : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      Real.exp (-lam * t) * (-u t x) ≤ max A (Mf / (lam - Mc)) := by
    refine le_of_parabolic_neumann_subsolution hd hΩ hα hT ha hMb hMc hlam hA hMf hb
      (u := fun t x ↦ -u t x) (U := fun t x ↦ -U t x) (dt_u := fun t x ↦ -dt_u t x)
      hu_cont.neg ⟨Mu, fun t ht x hx ↦ by linarith [(abs_le.mp (hMu t ht x hx)).1]⟩
      (fun t ht x hx ↦ by rw [hU_eq t ht x hx])
      (fun t ht ↦ (hU_c2 t ht).neg)
      (fun t ht x hx ↦ (hu_tdiff t ht x hx).neg)
      (fun t ht x hx hneg_pos ↦ ?_)
      (fun t ht q hq ↦ ?_)
      (fun x hx ↦ by linarith [(abs_le.mp (hu₀ x hx)).1])
    · have hlap_neg : Δ (fun y ↦ -U t y) x = -Δ (U t) x := by
        have heq : (fun y ↦ -U t y) = (-1 : ℝ) • U t := by ext y; simp
        rw [heq, InnerProductSpace.laplacian_smul (-1 : ℝ) (hU_c2 t ht).contDiffAt]
        simp
      have hgrad_neg : gradient (fun y ↦ -U t y) x = -gradient (U t) x := by
        have heq : (fun y ↦ -U t y) = fun y ↦ (-1 : ℝ) * U t y := by ext y; simp
        rw [heq, gradient_const_mul'' (-1 : ℝ) ((hU_c2 t ht).differentiable (by norm_num) x)]
        simp
      rw [hlap_neg, hgrad_neg, inner_neg_right]
      have h1 := (abs_le.mp (hu_pde t ht x hx)).1
      rw [abs_of_neg (by linarith)] at h1
      linarith
    · have hgrad_neg : gradient (fun y ↦ -U t y) q = -gradient (U t) q := by
        have heq : (fun y ↦ -U t y) = fun y ↦ (-1 : ℝ) * U t y := by ext y; simp
        rw [heq, gradient_const_mul'' (-1 : ℝ) ((hU_c2 t ht).differentiable (by norm_num) q)]
        simp
      rw [hgrad_neg, inner_neg_left, hu_bc t ht q hq, neg_zero]
  intro t ht x hx
  have hexp_pos : 0 < Real.exp (-lam * t) := Real.exp_pos _
  have h1 := hpos t ht x hx
  have h2 := hneg t ht x hx
  rcases le_or_gt 0 (u t x) with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_neg h]; exact h2

/-- **Localized Phragmén–Lindelöf tail comparison**: produces a uniform constant `C_tail > 0`
(depending only on `Ω, a, Mb, T`) such that for any $R > 0$ and any bounded classical solution
$u$ with $|u(0, x)| \le A$ on $\overline{B(0, R)} \cap \overline{\Omega}$,
$|u(0, x)| \le M_{\mathrm{init}}$ globally, $|\mathcal{L} u| \le M_c |u| + M_{f,\mathrm{loc}}$
on $\overline{B(0, R)} \cap \Omega$, and $|\mathcal{L} u| \le M_c |u| + M_{f,\mathrm{glob}}$
globally, one has
$e^{-\lambda t} |u(t, x)| \le \max(A, M_{f,\mathrm{loc}}/(\lambda - M_c))
  + C_{\mathrm{tail}} \frac{\max(M_{\mathrm{init}}, M_{f,\mathrm{glob}})}{1 + R^2}
    (1 + \|x\|^2)$
for all $(t, x) \in [0, T] \times \overline{\Omega}$. -/
theorem exists_local_tail_comparison_parabolic_neumann {d : ℕ} {α r₀ M T a Mb : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d)
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    (hT : 0 < T) (ha : 0 < a) (hMb : 0 ≤ Mb) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ {Mc lam R A M_init Mf_loc Mf_glob : ℝ}
        {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {u U dt_u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
        0 ≤ Mc → Mc < lam → 0 < R → 0 ≤ A → 0 ≤ M_init → 0 ≤ Mf_loc → 0 ≤ Mf_glob →
        (∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ‖b t x‖ ≤ Mb) →
        ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closure Ω) →
        (∃ Mu : ℝ, ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, |u t x| ≤ Mu) →
        (∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, U t x = u t x) →
        (∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (U t)) →
        (∀ t ∈ Ioc 0 T, ∀ x ∈ Ω,
          HasDerivWithinAt (fun s ↦ u s x) (dt_u t x) (Icc 0 T) t) →
        (∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ‖x‖ ≤ R →
          |dt_u t x - a * Δ (U t) x + ⟪b t x, gradient (U t) x⟫_ℝ| ≤ Mc * |u t x| + Mf_loc) →
        (∀ t ∈ Ioc 0 T, ∀ x ∈ Ω,
          |dt_u t x - a * Δ (U t) x + ⟪b t x, gradient (U t) x⟫_ℝ| ≤ Mc * |u t x| + Mf_glob) →
        (∀ t ∈ Ioc 0 T, ∀ q ∈ frontier Ω,
          ⟪gradient (U t) q, -inwardUnitNormal Ω q⟫_ℝ = 0) →
        (∀ x ∈ closure Ω, ‖x‖ ≤ R → |u 0 x| ≤ A) →
        (∀ x ∈ closure Ω, |u 0 x| ≤ M_init) →
        ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
          Real.exp (-lam * t) * |u t x| ≤
            max A (Mf_loc / (lam - Mc)) +
              C_tail * (max M_init Mf_glob / (1 + R ^ 2)) * (1 + ‖x‖ ^ 2) := by
  obtain ⟨Φ, c₀, C₀, C₁, C₂, hc₀, hC₀, hC₁, hC₂, hΦ_c2, hΦ_grow, hΦ_grad, hΦ_lap, hΦ_bdry⟩ :=
    exists_unbounded_neumann_barrier hd hΩ hα
  set μ : ℝ := a * C₂ + Mb * C₁ + 2
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  set C_tail : ℝ := (C₀ / c₀) * Real.exp (μ * T)
  refine ⟨C_tail, by positivity, ?_⟩
  intro Mc lam R A M_init Mf_loc Mf_glob b u U dt_u hMc hlam hR hA hMinit hMfloc hMfglob
    hb hu_cont hu_bdd hU_eq hU_c2 hu_tdiff hu_pde_loc hu_pde_glob hu_bc hu₀_loc hu₀_glob
  obtain ⟨Mu, hMu⟩ := hu_bdd
  have hlam_pos : 0 < lam := lt_of_le_of_lt hMc hlam
  set M_glob : ℝ := max M_init Mf_glob
  have hMglob_nn : 0 ≤ M_glob := le_trans hMinit (le_max_left _ _)
  set B : ℝ := M_glob / (c₀ * (1 + R ^ 2))
  have hB_nn : 0 ≤ B := by positivity
  have hΦ_nn : ∀ x, 0 ≤ Φ x := fun x ↦
    (mul_nonneg hc₀.le (by positivity)).trans (hΦ_grow x).1
  have hBΦ_ge : ∀ x, R < ‖x‖ → M_glob ≤ B * Φ x := fun x hxR ↦ by
    have hsq : 1 + R ^ 2 ≤ 1 + ‖x‖ ^ 2 := by nlinarith
    have hΦ_ge : c₀ * (1 + R ^ 2) ≤ Φ x :=
      (mul_le_mul_of_nonneg_left hsq hc₀.le).trans (hΦ_grow x).1
    have h1 := mul_le_mul_of_nonneg_left hΦ_ge hB_nn
    have hne : c₀ * (1 + R ^ 2) ≠ 0 := by positivity
    have h2 : B * (c₀ * (1 + R ^ 2)) = M_glob := by
      dsimp only [B]; field_simp [hne]
    linarith
  have hinit_bound : ∀ x ∈ closure Ω, |u 0 x| ≤ A + B * Φ x := fun x hx ↦ by
    by_cases hxR : ‖x‖ ≤ R
    · exact (hu₀_loc x hx hxR).trans (le_add_of_nonneg_right (mul_nonneg hB_nn (hΦ_nn x)))
    · push Not at hxR
      have hMle : M_init ≤ B * Φ x := (le_max_left _ _).trans (hBΦ_ge x hxR)
      exact (hu₀_glob x hx).trans (by linarith)
  have hpde_bound : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω,
      |dt_u t x - a * Δ (U t) x + ⟪b t x, gradient (U t) x⟫_ℝ| ≤
        Mc * |u t x| + Real.exp (lam * t) * (Mf_loc + B * Φ x) := fun t ht x hx ↦ by
    have hexp_ge1 : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hlam_pos.le ht.1.le)
    have hnn_rhs : 0 ≤ Mf_loc + B * Φ x := add_nonneg hMfloc (mul_nonneg hB_nn (hΦ_nn x))
    have hscale : Mf_loc + B * Φ x ≤ Real.exp (lam * t) * (Mf_loc + B * Φ x) := by
      nlinarith
    by_cases hxR : ‖x‖ ≤ R
    · have h1 := hu_pde_loc t ht x hx hxR
      have h2 : 0 ≤ B * Φ x := mul_nonneg hB_nn (hΦ_nn x)
      linarith
    · push Not at hxR
      have h1 := hu_pde_glob t ht x hx
      have h2 : Mf_glob ≤ B * Φ x := (le_max_right _ _).trans (hBΦ_ge x hxR)
      linarith
  have hpos := le_of_parabolic_neumann_barrier hΩ hc₀ hΦ_c2 hΦ_grow hΦ_grad hΦ_lap hΦ_bdry
    hT ha hMb hMc hlam hA hB_nn hMfloc hb hu_cont
    ⟨Mu, fun t ht x hx ↦ (abs_le.mp (hMu t ht x hx)).2⟩ hU_eq hU_c2 hu_tdiff
    (fun t ht x hx hupos ↦ by
      have h1 := (abs_le.mp (hpde_bound t ht x hx)).2
      rwa [abs_of_pos hupos] at h1)
    (fun t ht q hq ↦ (hu_bc t ht q hq).le)
    (fun x hx ↦ (abs_le.mp (hinit_bound x hx)).2)
  have hneg := le_of_parabolic_neumann_barrier hΩ hc₀ hΦ_c2 hΦ_grow hΦ_grad hΦ_lap hΦ_bdry
    hT ha hMb hMc hlam hA hB_nn hMfloc hb
    (u := fun t x ↦ -u t x) (U := fun t x ↦ -U t x) (dt_u := fun t x ↦ -dt_u t x)
    hu_cont.neg ⟨Mu, fun t ht x hx ↦ by linarith [(abs_le.mp (hMu t ht x hx)).1]⟩
    (fun t ht x hx ↦ by rw [hU_eq t ht x hx])
    (fun t ht ↦ (hU_c2 t ht).neg)
    (fun t ht x hx ↦ (hu_tdiff t ht x hx).neg)
    (fun t ht x hx hneg_pos ↦ by
      have hlap_neg : Δ (fun y ↦ -U t y) x = -Δ (U t) x := by
        have heq : (fun y ↦ -U t y) = (-1 : ℝ) • U t := by ext y; simp
        rw [heq, InnerProductSpace.laplacian_smul (-1 : ℝ) (hU_c2 t ht).contDiffAt]
        simp
      have hgrad_neg : gradient (fun y ↦ -U t y) x = -gradient (U t) x := by
        have heq : (fun y ↦ -U t y) = fun y ↦ (-1 : ℝ) * U t y := by ext y; simp
        rw [heq, gradient_const_mul'' (-1 : ℝ) ((hU_c2 t ht).differentiable (by norm_num) x)]
        simp
      rw [hlap_neg, hgrad_neg, inner_neg_right]
      have h1 := (abs_le.mp (hpde_bound t ht x hx)).1
      rw [abs_of_neg (by linarith)] at h1
      linarith)
    (fun t ht q hq ↦ by
      have hgrad_neg : gradient (fun y ↦ -U t y) q = -gradient (U t) q := by
        have heq : (fun y ↦ -U t y) = fun y ↦ (-1 : ℝ) * U t y := by ext y; simp
        rw [heq, gradient_const_mul'' (-1 : ℝ) ((hU_c2 t ht).differentiable (by norm_num) q)]
        simp
      rw [hgrad_neg, inner_neg_left, hu_bc t ht q hq, neg_zero])
    (fun x hx ↦ by linarith [(abs_le.mp (hinit_bound x hx)).1])
  intro t ht x hx
  have htail_le : B * Real.exp (μ * t) * Φ x ≤
      C_tail * (M_glob / (1 + R ^ 2)) * (1 + ‖x‖ ^ 2) := by
    have hexp_le : Real.exp (μ * t) ≤ Real.exp (μ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hμ_pos.le)
    have hΦ_le := (hΦ_grow x).2
    have h1 : B * Real.exp (μ * t) * Φ x ≤
        B * Real.exp (μ * T) * (C₀ * (1 + ‖x‖ ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hB_nn) hΦ_le
        (hΦ_nn x) (by positivity)
    refine h1.trans_eq ?_
    have hc₀_ne : c₀ ≠ 0 := hc₀.ne'
    have hR_ne : 1 + R ^ 2 ≠ 0 := by positivity
    dsimp only [B, C_tail]
    field_simp [hc₀_ne, hR_ne]
  have h1 := hpos t ht x hx
  have h2 := hneg t ht x hx
  rcases le_or_gt 0 (u t x) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg h]; linarith

end PhragmenLindelofComparison

end PaperLib.PDE

end
