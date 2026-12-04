module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.RealMaxwellBridge
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Symmetry

/-!
# Whole-Space Anisotropic Curl--Div $\mathbf{H}^1$ Regularity

This module proves the whole-space anisotropic curl--div $\mathbf{H}^1(\mathbb{R}^3)$ regularity
estimate used after flattening and reflection across a $C^{1,1}$ boundary:

* **Whole-space Helmholtz $H^2$ solver** (`exists_helmholtz_h2_solution`): for every
  $f \in L^2(\mathbb{R}^3)$, solving $(I - \Delta) u = f$ in $H^1(\mathbb{R}^3)$ yields
  $u \in H^2(\mathbb{R}^3)$ with symmetric weak second derivatives bounded by $2 \|f\|_{L^2}$,
  strong identity $f = u - \Delta u$ a.e., and differentiated weak PDE
  $(I - \Delta)(\partial_m u) = \partial_m f$.
* **Whole-space Helmholtz decomposition** (`exists_weakPartialDeriv_of_wholeSpace_curl_step`):
  decomposes $W = W_{\mathrm{reg}} + \nabla p$ with $W_{\mathrm{reg}} \in \mathbf{H}^1$ bounded
  by $\|W\|_{L^2} + \|H\|_{L^2}$ and $\|\nabla p\|_{L^2} \le 18 \|W\|_{L^2}$.
* **Whole-space anisotropic curl--div regularity**
  (`exists_weakPartialDeriv_of_wholeSpace_anisotropic_curlDiv`): if $B$ is uniformly elliptic and
  globally bounded Lipschitz on $\mathbb{R}^3$, then $\nabla \times W = H \in L^2$ and
  $\mathrm{div}(B W) = G \in L^2$ weakly on $\mathbb{R}^3$ imply
  $\partial_l W_j \in L^2(\mathbb{R}^3)$ with quantitative $L^2$ bound depending only on the
  ellipticity and Lipschitz constants of $B$.
* **Isotropic specialization** (`exists_weakPartialDeriv_of_wholeSpace_curlDiv`): $B = I$.
-/

noncomputable section

namespace MeasureTheory

open Filter Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix NNReal

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section WholeSpaceHelmholtzH2

private abbrev topEuclid3 : Opens Euclid3 := ⊤

private lemma measure_restrict_top_euclid3 :
    (volume : Measure Euclid3).restrict (topEuclid3 : Set Euclid3) = volume := by
  simp [topEuclid3]

private lemma ae_of_ae_top {p : Euclid3 → Prop}
    (h : ∀ᵐ x ∂(volume.restrict (topEuclid3 : Set Euclid3)), p x) :
    ∀ᵐ x ∂volume, p x := by
  rwa [measure_restrict_top_euclid3] at h

private lemma memLp_of_restrict_top {E : Type*} [NormedAddCommGroup E] {f : Euclid3 → E}
    (h : MemLp f 2 (volume.restrict (topEuclid3 : Set Euclid3))) : MemLp f 2 volume := by
  rwa [measure_restrict_top_euclid3] at h

private lemma memLp_of_lp_top {E : Type*} [NormedAddCommGroup E]
    (u : Lp E 2 (volume.restrict (topEuclid3 : Set Euclid3))) :
    MemLp (u : Euclid3 → E) 2 volume :=
  memLp_of_restrict_top (Lp.memLp u)

private lemma eLpNorm_restrict_top_eq {E : Type*} [NormedAddCommGroup E] (f : Euclid3 → E) :
    eLpNorm f 2 (volume.restrict (topEuclid3 : Set Euclid3)) = eLpNorm f 2 volume := by
  rw [measure_restrict_top_euclid3]

private lemma lpNorm_lp_top_eq {E : Type*} [NormedAddCommGroup E]
    (u : Lp E 2 (volume.restrict (topEuclid3 : Set Euclid3))) :
    lpNorm (u : Euclid3 → E) 2 volume = ‖u‖ := by
  rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_restrict_top_eq]

private lemma integrable_of_restrict_top {E : Type*} [NormedAddCommGroup E] {f : Euclid3 → E}
    (h : Integrable f (volume.restrict (topEuclid3 : Set Euclid3))) : Integrable f volume := by
  rwa [measure_restrict_top_euclid3] at h

private lemma setIntegral_top_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Euclid3 → E) :
    (∫ x in (topEuclid3 : Set Euclid3), f x) = ∫ x, f x := by
  rw [measure_restrict_top_euclid3]

private lemma memLp_fin3_sum {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {f : Fin 3 → Euclid3 → E} (hf : ∀ i, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i : Fin 3, f i x) 2 μ := by
  have heq : (fun x ↦ ∑ i : Fin 3, f i x) = fun x ↦ (f 0 x + f 1 x) + f 2 x := by
    ext x; simp [Fin.sum_univ_three]
  rw [heq]; exact ((hf 0).add (hf 1)).add (hf 2)

private lemma integrable_fin3_sum {μ : Measure Euclid3} {f : Fin 3 → Euclid3 → ℝ}
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i : Fin 3, f i x) μ := by
  have heq : (fun x ↦ ∑ i : Fin 3, f i x) = fun x ↦ (f 0 x + f 1 x) + f 2 x := by
    ext x; simp [Fin.sum_univ_three]
  rw [heq]; exact ((hf 0).add (hf 1)).add (hf 2)

private lemma integral_fin3_sum {μ : Measure Euclid3} {f : Fin 3 → Euclid3 → ℝ}
    (hf : ∀ i, Integrable (f i) μ) :
    (∫ x, ∑ i : Fin 3, f i x ∂μ) = ∑ i : Fin 3, ∫ x, f i x ∂μ := by
  have heq : (fun x ↦ ∑ i : Fin 3, f i x) = fun x ↦ (f 0 x + f 1 x) + f 2 x := by
    ext x; simp [Fin.sum_univ_three]
  have h01 : Integrable (fun x ↦ f 0 x + f 1 x) μ := (hf 0).add (hf 1)
  rw [heq, integral_add h01 (hf 2), integral_add (hf 0) (hf 1), Fin.sum_univ_three]

private lemma lpNorm_fun_add_le {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {f g : Euclid3 → E} (hf : MemLp f 2 μ) :
    lpNorm (fun x ↦ f x + g x) 2 μ ≤ lpNorm f 2 μ + lpNorm g 2 μ :=
  lpNorm_add_le hf (g := g) one_le_two

private lemma lpNorm_fun_sub_le {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {f g : Euclid3 → E} (hf : MemLp f 2 μ) :
    lpNorm (fun x ↦ f x - g x) 2 μ ≤ lpNorm f 2 μ + lpNorm g 2 μ := by
  simpa [sub_eq_add_neg, lpNorm_neg] using lpNorm_fun_add_le hf (g := fun x ↦ -g x)

private lemma inner_mulVec_split (M : Matrix (Fin 3) (Fin 3) ℝ) (w r g v : Euclid3)
    (h : ∀ j : Fin 3, w j = r j + g j) :
    ⟪WithLp.toLp 2 (M *ᵥ WithLp.ofLp w), v⟫_ℝ =
      matrixBilinearForm M v g + ∑ i : Fin 3, ∑ j : Fin 3, (M i j * r j) * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matrixBilinearForm_apply,
    dotProduct, Matrix.mulVec, Fin.sum_univ_three, h 0, h 1, h 2]
  ring

private lemma dotProduct_congr_fin3 {a a' b : Euclid3} {c : Fin 3 → ℝ}
    (ha : a = a') (hb : ∀ l : Fin 3, b l = c l) :
    WithLp.ofLp a ⬝ᵥ WithLp.ofLp b = ∑ l : Fin 3, c l * a' l := by
  rw [ha]
  simp only [dotProduct, Fin.sum_univ_three, hb 0, hb 1, hb 2]
  ring

private lemma curl_decomp_0 {w w' v d0 d1 d2 b1 b2 a1 a2 g1 g2 gp : ℝ}
    (hw : w' = w) (hstr : w' = v - (d0 + d1 + d2)) (hp : gp = -(d0 + b1 + b2))
    (hg1 : g1 = a1 - d1) (hg2 : g2 = d2 - a2) (hs1 : a1 = b1) (hs2 : a2 = b2) :
    w = v + (g1 - g2) + gp := by
  rw [← hw, hstr, hp, hg1, hg2, hs1, hs2]; ring

private lemma curl_decomp_1 {w w' v d0 d1 d2 b0 b2 a0 a2 g1 g2 gp : ℝ}
    (hw : w' = w) (hstr : w' = v - (d0 + d1 + d2)) (hp : gp = -(b0 + d1 + b2))
    (hg1 : g1 = a2 - d2) (hg2 : g2 = d0 - a0) (hs1 : a2 = b2) (hs2 : a0 = b0) :
    w = v + (g1 - g2) + gp := by
  rw [← hw, hstr, hp, hg1, hg2, hs1, hs2]; ring

private lemma curl_decomp_2 {w w' v d0 d1 d2 b0 b1 a0 a1 g1 g2 gp : ℝ}
    (hw : w' = w) (hstr : w' = v - (d0 + d1 + d2)) (hp : gp = -(b0 + b1 + d2))
    (hg1 : g1 = a0 - d0) (hg2 : g2 = d1 - a1) (hs1 : a0 = b0) (hs2 : a1 = b1) :
    w = v + (g1 - g2) + gp := by
  rw [← hw, hstr, hp, hg1, hg2, hs1, hs2]; ring

private lemma inner_single_one_real (v : Euclid3) (j : Fin 3) :
    ⟪v, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = v j := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma norm_single_one_euclid3 (j : Fin 3) :
    ‖(EuclideanSpace.single j (1 : ℝ) : Euclid3)‖ = 1 := by
  rw [PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ), norm_one]

private lemma lpNorm_eq_norm_toLp {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {f : Euclid3 → E} (hf : MemLp f 2 μ) : lpNorm f 2 μ = ‖hf.toLp f‖ := by
  rw [Lp.norm_def, ← toReal_eLpNorm]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae hf.coeFn_toLp.symm)

private lemma lpNorm_proj_le {μ : Measure Euclid3} {u : Euclid3 → Euclid3} (hu : MemLp u 2 μ)
    (j : Fin 3) :
    lpNorm (fun x ↦ u x j) 2 μ ≤ lpNorm u 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top
    (eLpNorm_mono_ae
      ((EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        hu.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (u x) j))

private lemma gradient_eq_classicalGradReal (φ : Euclid3 → ℝ) (x : Euclid3) :
    _root_.gradient φ x = classicalGradReal φ x := by
  ext j
  rw [classicalGradReal_apply, partialDerivReal_apply, ← inner_single_one_real]
  exact inner_gradient_left

private lemma partialDerivReal_comm_contDiff (i j : Fin 3) {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Euclid3) :
    partialDerivReal i (partialDerivReal j φ) x = partialDerivReal j (partialDerivReal i φ) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.contDiffAt (x := x)).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hstep : ∀ a b : Fin 3, partialDerivReal a (partialDerivReal b φ) x =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have hb : partialDerivReal b φ = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single b 1) :=
      funext fun y ↦ partialDerivReal_apply b φ y
    rw [partialDerivReal_apply, hb, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hstep i j, hstep j i]
  exact ((hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq _ _

private lemma memLp_energyIntegrand_helmholtz :
    MemLp (fun x : Euclid3 ↦ energyIntegrand
      ((fun _ : Euclid3 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) x)
      ((0 : Euclid3 → Euclid3) x)
      ((fun _ : Euclid3 ↦ (1 : ℝ)) x)) ⊤
      (volume.restrict (topEuclid3 : Set Euclid3)) := by
  have h1 := uniformlyEllipticOn_const_one_one (X := Euclid3) (n := Fin 3) Set.univ
  exact memLp_energyIntegrand_of_bounds h1.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx η ξ ↦ h1.upper_bound hx η ξ) (beta := 0) (fun _ _ ↦ by simp)
    (gamma := 1) (fun _ _ ↦ by simp)

private lemma energyFormH1_helmholtz_eq (u v : W1p volume topEuclid3 2) :
    energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1) u v =
      energyFormH1 (fun _ ↦ 1) 0 0 u v + ⟪W1p.value u, W1p.value v⟫_ℝ := by
  have h := energyFormH1_mass_sub_const memLp_energyIntegrand_helmholtz 1 u v
  have h0 : (fun _ : Euclid3 ↦ (1 : ℝ) - 1) = 0 := by ext; simp
  rw [h0, one_mul] at h
  linarith

private lemma energyFormH1_helmholtz_self (u : W1p volume topEuclid3 2) :
    energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1) u u = ‖u‖ ^ 2 := by
  rw [energyFormH1_helmholtz_eq, energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  ring

private lemma isWeakSolutionDirichlet_lap_of_helmholtz
    {f : Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))}
    {u : W1p0 volume topEuclid3 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ 1) f u) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (f - W1p.value (u : W1p volume topEuclid3 2)) u := by
  rw [isWeakSolutionDirichlet_iff]
  intro v
  have hv := hu.energyFormH1_eq_dirichletForcing v
  rw [energyFormH1_helmholtz_eq, dirichletForcing_apply] at hv
  rw [← dirichletForcing_apply_eq_setIntegral, dirichletForcing_apply, inner_sub_left]
  linarith

private lemma hasWeakLineDerivOn_coord_of_w1p (u : W1p volume topEuclid3 2) (m : Fin 3) :
    HasWeakLineDerivOn volume topEuclid3 (W1p.value u)
      (fun x ↦ W1p.gradient u x m) (EuclideanSpace.single m 1) := by
  have h := (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (EuclideanSpace.single m 1)
  exact h.congr_ae_deriv (Eventually.of_forall fun x ↦ by
    simp [innerSL_apply_apply, inner_single_one_real])

private lemma integral_weakLineDeriv_test_eq {u w : Euclid3 → ℝ} {m : Fin 3}
    (h : HasWeakLineDerivOn volume topEuclid3 u w (EuclideanSpace.single m 1))
    (φ : 𝓓(topEuclid3, ℝ)) :
    ∫ x, w x * φ x = -∫ x, u x * partialDerivReal m φ x := by
  have h1 := (hasWeakLineDerivOn_iff_testFunction.mp h).2.2.2 φ
  have hline : ∀ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single m 1) =
      partialDerivReal m φ x := fun x ↦ by
    rw [partialDerivReal_apply]
    exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  have hL : (∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single m 1) • u x) =
      ∫ x, u x * partialDerivReal m φ x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [hline x, smul_eq_mul, mul_comm])
  have hR : (∫ x, (φ : Euclid3 → ℝ) x • w x) = ∫ x, w x * φ x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [hL, hR] at h1
  linarith

private lemma mk_w1p0_of_hasWeakLineDerivOn
    {u : Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))}
    {du : Fin 3 → Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))}
    (h : ∀ l : Fin 3, HasWeakLineDerivOn volume topEuclid3 u (du l) (EuclideanSpace.single l 1)) :
    ∃ U : W1p0 volume topEuclid3 2,
      W1p.value (U : W1p volume topEuclid3 2) = u ∧
      ∀ l : Fin 3, (fun x ↦ W1p.gradient (U : W1p volume topEuclid3 2) x l) =ᵐ[volume] du l := by
  let gfn : Euclid3 → Euclid3 := fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ du l x
  have hg_eq : gfn =
      fun x ↦ ∑ l : Fin 3, (du l x) • (EuclideanSpace.single l (1 : ℝ) : Euclid3) := by
    ext x i
    simp only [gfn, Fin.sum_univ_three]
    fin_cases i <;> simp
  have hg_mem : MemLp gfn 2 (volume.restrict (topEuclid3 : Set Euclid3)) := by
    rw [hg_eq]
    exact memLp_fin3_sum fun l ↦
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single l (1 : ℝ) : Euclid3)).comp_memLp' (Lp.memLp (du l))
  let g : Lp Euclid3 2 (volume.restrict (topEuclid3 : Set Euclid3)) := hg_mem.toLp gfn
  have hwf : HasWeakFDerivOn volume topEuclid3 u (fun x ↦ innerSL ℝ (g x)) := by
    refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.hasWeakFDerivOn_of_forall
      (Lp.locallyIntegrableOn u one_le_two) fun l ↦ ?_
    have hbasis : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis l =
        (EuclideanSpace.single l (1 : ℝ) : Euclid3) := by
      ext i; simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    rw [hbasis]
    refine (h l).congr_ae_deriv ?_
    filter_upwards [hg_mem.coeFn_toLp] with x hx
    rw [innerSL_apply_apply, inner_single_one_real, hx]
  let U0 : W1p volume topEuclid3 2 := W1p.mk u g hwf
  refine ⟨⟨U0, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top U0⟩, W1p.value_mk u g hwf, fun l ↦ ?_⟩
  filter_upwards [ae_of_ae_top hg_mem.coeFn_toLp] with x hx
  change (W1p.gradient U0 x) l = du l x
  rw [W1p.gradient_mk, hx]

private lemma exists_w1p0_of_gradient_hasWeakLineDerivOn
    (u : W1p volume topEuclid3 2) (m : Fin 3)
    (d2 : Fin 3 → Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3)))
    (hd2 : ∀ l : Fin 3, HasWeakLineDerivOn volume topEuclid3
      (fun x ↦ W1p.gradient u x m) (d2 l) (EuclideanSpace.single l 1)) :
    ∃ U : W1p0 volume topEuclid3 2,
      W1p.value (U : W1p volume topEuclid3 2) =ᵐ[volume] (fun x ↦ W1p.gradient u x m) ∧
      ∀ l : Fin 3, (fun x ↦ W1p.gradient (U : W1p volume topEuclid3 2) x l) =ᵐ[volume] d2 l := by
  have hgm : MemLp (fun x ↦ W1p.gradient u x m) 2
      (volume.restrict (topEuclid3 : Set Euclid3)) :=
    (EuclideanSpace.proj m : Euclid3 →L[ℝ] ℝ).comp_memLp' (Lp.memLp (W1p.gradient u))
  let gm : Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3)) :=
    hgm.toLp (fun x ↦ W1p.gradient u x m)
  have hwd_gm : ∀ l : Fin 3, HasWeakLineDerivOn volume topEuclid3 gm (d2 l)
      (EuclideanSpace.single l 1) :=
    fun l ↦ (hd2 l).congr_ae hgm.coeFn_toLp.symm
  obtain ⟨U, hU_val, hU_grad⟩ := mk_w1p0_of_hasWeakLineDerivOn (u := gm) (du := d2) hwd_gm
  refine ⟨U, ?_, hU_grad⟩
  rw [hU_val]
  exact ae_of_ae_top hgm.coeFn_toLp

private lemma w1p_gradient_neg_add3 (a b c : W1p0 volume topEuclid3 2) :
    (fun x ↦ W1p.gradient ((-(a + b + c) : W1p0 volume topEuclid3 2) :
      W1p volume topEuclid3 2) x) =ᵐ[volume]
      fun x ↦ -(W1p.gradient (a : W1p volume topEuclid3 2) x +
        W1p.gradient (b : W1p volume topEuclid3 2) x +
        W1p.gradient (c : W1p volume topEuclid3 2) x) := by
  let ga := W1p.gradient (a : W1p volume topEuclid3 2)
  let gb := W1p.gradient (b : W1p volume topEuclid3 2)
  let gc := W1p.gradient (c : W1p volume topEuclid3 2)
  have hp_eq : W1p.gradient ((-(a + b + c) : W1p0 volume topEuclid3 2) :
      W1p volume topEuclid3 2) = -(ga + gb + gc) := by
    have hcoe : ((-(a + b + c) : W1p0 volume topEuclid3 2) : W1p volume topEuclid3 2) =
        -((a : W1p volume topEuclid3 2) + (b : W1p volume topEuclid3 2) +
          (c : W1p volume topEuclid3 2)) := by
      simp only [Submodule.coe_neg, Submodule.coe_add]
    rw [← W1p.gradientL_apply, hcoe, map_neg, map_add, map_add,
      W1p.gradientL_apply, W1p.gradientL_apply, W1p.gradientL_apply]
  rw [hp_eq]
  filter_upwards [ae_of_ae_top (Lp.coeFn_neg (ga + gb + gc)),
    ae_of_ae_top (Lp.coeFn_add (ga + gb) gc),
    ae_of_ae_top (Lp.coeFn_add ga gb)] with x hx1 hx2 hx3
  calc (-(ga + gb + gc)) x = -((ga + gb + gc) x) := hx1
    _ = -((ga + gb) x + gc x) := by rw [hx2]; rfl
    _ = -(ga x + gb x + gc x) := by rw [hx3]; rfl

private lemma w1p_gradient_sub (a b : W1p0 volume topEuclid3 2) :
    (fun x ↦ W1p.gradient ((a - b : W1p0 volume topEuclid3 2) :
      W1p volume topEuclid3 2) x) =ᵐ[volume]
      fun x ↦ W1p.gradient (a : W1p volume topEuclid3 2) x -
        W1p.gradient (b : W1p volume topEuclid3 2) x := by
  let ga := W1p.gradient (a : W1p volume topEuclid3 2)
  let gb := W1p.gradient (b : W1p volume topEuclid3 2)
  have hsub : W1p.gradient ((a - b : W1p0 volume topEuclid3 2) : W1p volume topEuclid3 2) =
      ga - gb := by
    rw [← W1p.gradientL_apply, Submodule.coe_sub, map_sub,
      W1p.gradientL_apply, W1p.gradientL_apply]
  rw [hsub]
  exact ae_of_ae_top (Lp.coeFn_sub ga gb)

private lemma helmholtz_h2_strong_eq
    {f : Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))}
    {u : W1p0 volume topEuclid3 2}
    {d2u : Fin 3 → Fin 3 → Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))}
    (hu_lap : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0
      (f - W1p.value (u : W1p volume topEuclid3 2)) u)
    (hd2_wd : ∀ m l : Fin 3, HasWeakLineDerivOn volume topEuclid3
      (fun x ↦ W1p.gradient (u : W1p volume topEuclid3 2) x m) (d2u m l)
      (EuclideanSpace.single l 1)) :
    (f : Euclid3 → ℝ) =ᵐ[volume] fun x ↦ W1p.value (u : W1p volume topEuclid3 2) x -
      (d2u 0 0 x + d2u 1 1 x + d2u 2 2 x) := by
  let f_lap : Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3)) :=
    f - W1p.value (u : W1p volume topEuclid3 2)
  have hzero : ∀ᵐ x ∂volume, x ∈ (Set.univ : Set Euclid3) →
      (f x - (W1p.value (u : W1p volume topEuclid3 2) x -
        (d2u 0 0 x + d2u 1 1 x + d2u 2 2 x))) = 0 := by
    have hloc : LocallyIntegrableOn
        (fun x ↦ f x - (W1p.value (u : W1p volume topEuclid3 2) x -
          (d2u 0 0 x + d2u 1 1 x + d2u 2 2 x))) Set.univ volume := by
      have hm1 := memLp_of_lp_top f
      have hm2 := memLp_of_lp_top (W1p.value (u : W1p volume topEuclid3 2))
      have hmd (l : Fin 3) := memLp_of_lp_top (d2u l l)
      exact ((hm1.sub (hm2.sub (((hmd 0).add (hmd 1)).add (hmd 2)))).locallyIntegrable
        one_le_two).locallyIntegrableOn Set.univ
    refine isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun φ hφ_cd hφ_cs hφ_sub ↦ ?_
    let φD : 𝓓(topEuclid3, ℝ) := ⟨φ, hφ_cd, hφ_cs, hφ_sub⟩
    have htest := hu_lap.energyFormH1_ofTestFunctionₗ φD
    rw [energyFormH1_one_zero_zero_apply, setIntegral_top_eq, setIntegral_top_eq] at htest
    have hφ_mem : MemLp φ 2 volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs
    have hL : (∫ x, WithLp.ofLp (W1p.gradient (W1p.ofTestFunctionₗ volume topEuclid3 2 φD) x) ⬝ᵥ
        WithLp.ofLp (W1p.gradient (u : W1p volume topEuclid3 2) x)) =
        -(∫ x, (d2u 0 0 x + d2u 1 1 x + d2u 2 2 x) * φ x) := by
      have h1 : (∫ x, WithLp.ofLp (W1p.gradient (W1p.ofTestFunctionₗ volume topEuclid3 2 φD) x) ⬝ᵥ
          WithLp.ofLp (W1p.gradient (u : W1p volume topEuclid3 2) x)) =
          ∫ x, ∑ l : Fin 3, W1p.gradient (u : W1p volume topEuclid3 2) x l *
            partialDerivReal l φ x := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φD] with x hx
        exact dotProduct_congr_fin3 (hx.trans (gradient_eq_classicalGradReal φD x)) fun _ ↦ rfl
      rw [h1, integral_fin3_sum]
      · have hterm : ∀ l : Fin 3,
            (∫ x, W1p.gradient (u : W1p volume topEuclid3 2) x l * partialDerivReal l φ x) =
              -∫ x, d2u l l x * φ x := fun l ↦ by
          have hl := integral_weakLineDeriv_test_eq (hd2_wd l l) φD
          change (∫ x, d2u l l x * φ x) =
            -∫ x, W1p.gradient (u : W1p volume topEuclid3 2) x l * partialDerivReal l φ x at hl
          linarith
        simp_rw [hterm, Fin.sum_univ_three]
        have hint (l : Fin 3) : Integrable (fun x ↦ d2u l l x * φ x) volume :=
          (memLp_of_lp_top (d2u l l)).integrable_mul hφ_mem
        have hsum_int : (∫ x, (d2u 0 0 x + d2u 1 1 x + d2u 2 2 x) * φ x) =
            (∫ x, d2u 0 0 x * φ x) + (∫ x, d2u 1 1 x * φ x) + (∫ x, d2u 2 2 x * φ x) := by
          simp only [add_mul]
          have h01 : Integrable (fun x ↦ d2u 0 0 x * φ x + d2u 1 1 x * φ x) volume :=
            (hint 0).add (hint 1)
          rw [integral_add h01 (hint 2), integral_add (hint 0) (hint 1)]
        linarith
      · intro l
        have hm : MemLp (fun x ↦ W1p.gradient (u : W1p volume topEuclid3 2) x l) 2 volume :=
          (EuclideanSpace.proj l : Euclid3 →L[ℝ] ℝ).comp_memLp'
            (memLp_of_lp_top (W1p.gradient (u : W1p volume topEuclid3 2)))
        exact hm.integrable_mul
          ((contDiff_partialDerivReal l hφ_cd).continuous.memLp_of_hasCompactSupport (p := 2)
            (hasCompactSupport_partialDerivReal l hφ_cs))
    have hf_int : Integrable (fun x ↦ f x * φ x) volume :=
      (memLp_of_lp_top f).integrable_mul hφ_mem
    have hu_int : Integrable (fun x ↦ W1p.value (u : W1p volume topEuclid3 2) x * φ x) volume :=
      (memLp_of_lp_top (W1p.value (u : W1p volume topEuclid3 2))).integrable_mul hφ_mem
    have hR : (∫ x, f_lap x * φ x) =
        (∫ x, f x * φ x) - ∫ x, W1p.value (u : W1p volume topEuclid3 2) x * φ x := by
      have hae : (f_lap : Euclid3 → ℝ) =ᵐ[volume]
          fun x ↦ f x - W1p.value (u : W1p volume topEuclid3 2) x :=
        ae_of_ae_top (Lp.coeFn_sub f (W1p.value (u : W1p volume topEuclid3 2)))
      have hcongr : (∫ x, f_lap x * φ x) =
          ∫ x, (f x * φ x - W1p.value (u : W1p volume topEuclid3 2) x * φ x) :=
        integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx, sub_mul])
      rw [hcongr, integral_sub hf_int hu_int]
    change (∫ x, WithLp.ofLp (W1p.gradient (W1p.ofTestFunctionₗ volume topEuclid3 2 φD) x) ⬝ᵥ
      WithLp.ofLp (W1p.gradient (u : W1p volume topEuclid3 2) x)) = ∫ x, f_lap x * φ x at htest
    rw [hL, hR] at htest
    have hd_int : Integrable (fun x ↦ (d2u 0 0 x + d2u 1 1 x + d2u 2 2 x) * φ x) volume :=
      (((memLp_of_lp_top (d2u 0 0)).add (memLp_of_lp_top (d2u 1 1))).add
        (memLp_of_lp_top (d2u 2 2))).integrable_mul hφ_mem
    have hfu_int : Integrable
        (fun x ↦ f x * φ x - W1p.value (u : W1p volume topEuclid3 2) x * φ x) volume :=
      hf_int.sub hu_int
    have heq : (fun x ↦ φ x • (f x - (W1p.value (u : W1p volume topEuclid3 2) x -
          (d2u 0 0 x + d2u 1 1 x + d2u 2 2 x)))) =
        fun x ↦ (f x * φ x - W1p.value (u : W1p volume topEuclid3 2) x * φ x) +
          (d2u 0 0 x + d2u 1 1 x + d2u 2 2 x) * φ x := by
      ext x; simp only [smul_eq_mul]; ring
    rw [heq, integral_add hfu_int hd_int, integral_sub hf_int hu_int]
    linarith
  exact hzero.mono fun x hx ↦ sub_eq_zero.mp (hx (mem_univ x))

private lemma helmholtz_h2_diff_eq
    {f : Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))}
    {u : W1p0 volume topEuclid3 2}
    {du : Fin 3 → W1p0 volume topEuclid3 2}
    {d2u : Fin 3 → Fin 3 → Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ 1) f u)
    (hdu_val : ∀ m : Fin 3, W1p.value (du m : W1p volume topEuclid3 2) =ᵐ[volume]
      fun x ↦ W1p.gradient (u : W1p volume topEuclid3 2) x m)
    (hdu_grad : ∀ m l : Fin 3,
      (fun x ↦ W1p.gradient (du m : W1p volume topEuclid3 2) x l) =ᵐ[volume] d2u m l)
    (hd2_wd : ∀ m l : Fin 3, HasWeakLineDerivOn volume topEuclid3
      (fun x ↦ W1p.gradient (u : W1p volume topEuclid3 2) x m) (d2u m l)
      (EuclideanSpace.single l 1))
    (hd2_symm : ∀ m l : Fin 3, (d2u m l : Euclid3 → ℝ) =ᵐ[volume] d2u l m)
    (m : Fin 3) (φ : 𝓓(topEuclid3, ℝ)) :
    energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1) (du m : W1p volume topEuclid3 2)
      (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) = -∫ x, f x * partialDerivReal m φ x := by
  let φm : 𝓓(topEuclid3, ℝ) :=
    ⟨partialDerivReal m φ, contDiff_partialDerivReal m φ.contDiff,
      hasCompactSupport_partialDerivReal m φ.hasCompactSupport, subset_univ _⟩
  have htest_m := hu.energyFormH1_ofTestFunctionₗ φm
  rw [energyFormH1_helmholtz_eq, energyFormH1_one_zero_zero_apply, L2.inner_def,
    setIntegral_top_eq, setIntegral_top_eq, setIntegral_top_eq] at htest_m
  rw [energyFormH1_helmholtz_eq, energyFormH1_one_zero_zero_apply, L2.inner_def,
    setIntegral_top_eq, setIntegral_top_eq]
  have hval_du : (∫ x, ⟪W1p.value (du m : W1p volume topEuclid3 2) x,
      W1p.value (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) x⟫_ℝ) =
      -∫ x, ⟪W1p.value (u : W1p volume topEuclid3 2) x,
        W1p.value (W1p.ofTestFunctionₗ volume topEuclid3 2 φm) x⟫_ℝ := by
    have hL : (∫ x, ⟪W1p.value (du m : W1p volume topEuclid3 2) x,
        W1p.value (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) x⟫_ℝ) =
        ∫ x, W1p.gradient (u : W1p volume topEuclid3 2) x m * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hdu_val m,
        W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ] with x hx1 hx2
      exact (congrArg₂ (inner ℝ) hx1 hx2).trans (mul_comm _ _)
    have hR : (∫ x, ⟪W1p.value (u : W1p volume topEuclid3 2) x,
        W1p.value (W1p.ofTestFunctionₗ volume topEuclid3 2 φm) x⟫_ℝ) =
        ∫ x, W1p.value (u : W1p volume topEuclid3 2) x * partialDerivReal m φ x := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φm] with x hx
      exact (congrArg (inner ℝ _) hx).trans (mul_comm _ _)
    have hibp := integral_weakLineDeriv_test_eq
      (hasWeakLineDerivOn_coord_of_w1p (u : W1p volume topEuclid3 2) m) φ
    exact hL.trans (hibp.trans (congrArg Neg.neg hR.symm))
  have hgrad_du : (∫ x, WithLp.ofLp (W1p.gradient (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) x) ⬝ᵥ
      WithLp.ofLp (W1p.gradient (du m : W1p volume topEuclid3 2) x)) =
      -∫ x, WithLp.ofLp (W1p.gradient (W1p.ofTestFunctionₗ volume topEuclid3 2 φm) x) ⬝ᵥ
        WithLp.ofLp (W1p.gradient (u : W1p volume topEuclid3 2) x) := by
    have hL : (∫ x, WithLp.ofLp (W1p.gradient (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) x) ⬝ᵥ
        WithLp.ofLp (W1p.gradient (du m : W1p volume topEuclid3 2) x)) =
        ∑ l : Fin 3, ∫ x, d2u m l x * partialDerivReal l φ x := by
      have h1 : (∫ x, WithLp.ofLp (W1p.gradient (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) x) ⬝ᵥ
          WithLp.ofLp (W1p.gradient (du m : W1p volume topEuclid3 2) x)) =
          ∫ x, ∑ l : Fin 3, d2u m l x * partialDerivReal l φ x := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ,
          hdu_grad m 0, hdu_grad m 1, hdu_grad m 2] with x hx h0 h1 h2
        exact dotProduct_congr_fin3 (hx.trans (gradient_eq_classicalGradReal φ x))
          (fun l ↦ by fin_cases l <;> assumption)
      rw [h1, integral_fin3_sum]
      intro l
      exact (memLp_of_lp_top (d2u m l)).integrable_mul
        ((contDiff_partialDerivReal l φ.contDiff).continuous.memLp_of_hasCompactSupport (p := 2)
          (hasCompactSupport_partialDerivReal l φ.hasCompactSupport))
    have hR : (∫ x, WithLp.ofLp (W1p.gradient (W1p.ofTestFunctionₗ volume topEuclid3 2 φm) x) ⬝ᵥ
        WithLp.ofLp (W1p.gradient (u : W1p volume topEuclid3 2) x)) =
        ∑ l : Fin 3, ∫ x, W1p.gradient (u : W1p volume topEuclid3 2) x l *
          partialDerivReal l (partialDerivReal m φ) x := by
      have h1 : (∫ x, WithLp.ofLp (W1p.gradient (W1p.ofTestFunctionₗ volume topEuclid3 2 φm) x) ⬝ᵥ
          WithLp.ofLp (W1p.gradient (u : W1p volume topEuclid3 2) x)) =
          ∫ x, ∑ l : Fin 3, W1p.gradient (u : W1p volume topEuclid3 2) x l *
            partialDerivReal l (partialDerivReal m φ) x := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φm] with x hx
        exact dotProduct_congr_fin3 (hx.trans (gradient_eq_classicalGradReal φm x)) fun _ ↦ rfl
      rw [h1, integral_fin3_sum]
      intro l
      have hm : MemLp (fun x ↦ W1p.gradient (u : W1p volume topEuclid3 2) x l) 2 volume :=
        (EuclideanSpace.proj l : Euclid3 →L[ℝ] ℝ).comp_memLp'
          (memLp_of_lp_top (W1p.gradient (u : W1p volume topEuclid3 2)))
      exact hm.integrable_mul
        ((contDiff_partialDerivReal l φm.contDiff).continuous.memLp_of_hasCompactSupport (p := 2)
          (hasCompactSupport_partialDerivReal l φm.hasCompactSupport))
    have hsum : (∑ l : Fin 3, ∫ x, d2u m l x * partialDerivReal l φ x) =
        -(∑ l : Fin 3, ∫ x, W1p.gradient (u : W1p volume topEuclid3 2) x l *
          partialDerivReal l (partialDerivReal m φ) x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      let φl : 𝓓(topEuclid3, ℝ) :=
        ⟨partialDerivReal l φ, contDiff_partialDerivReal l φ.contDiff,
          hasCompactSupport_partialDerivReal l φ.hasCompactSupport, subset_univ _⟩
      have hsym : (∫ x, d2u m l x * partialDerivReal l φ x) =
          ∫ x, d2u l m x * φl x :=
        integral_congr_ae ((hd2_symm m l).mono fun x hx ↦ congrArg (· * partialDerivReal l φ x) hx)
      exact hsym.trans ((integral_weakLineDeriv_test_eq (hd2_wd l m) φl).trans
        (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦
          congrArg (W1p.gradient (u : W1p volume topEuclid3 2) x l * ·)
            (partialDerivReal_comm_contDiff m l φ.contDiff x)))))
    exact hL.trans (hsum.trans (congrArg Neg.neg hR.symm))
  exact (congrArg₂ HAdd.hAdd hgrad_du hval_du).trans
    ((neg_add _ _).symm.trans (congrArg Neg.neg htest_m))

private lemma helmholtz_solution_h2_bounds
    {f : Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))}
    {u : W1p0 volume topEuclid3 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ 1) f u) :
    ‖(u : W1p volume topEuclid3 2)‖ ≤ ‖f‖ ∧
    ∃ d2u : Fin 3 → Fin 3 → Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3)),
      (∀ m l : Fin 3, ‖d2u m l‖ ≤ 2 * ‖f‖) ∧
      (∀ m l : Fin 3, HasWeakLineDerivOn volume topEuclid3
        (fun x ↦ W1p.gradient (u : W1p volume topEuclid3 2) x m) (d2u m l)
        (EuclideanSpace.single l 1)) := by
  have hu_norm : ‖(u : W1p volume topEuclid3 2)‖ ≤ ‖f‖ := by
    have hle := norm_le_of_isWeakSolutionDirichlet (C := 1) one_pos
      (fun w ↦ by
        rw [one_mul]; exact (energyFormH1_helmholtz_self (w : W1p volume topEuclid3 2)).ge)
      hu
    simpa [Submodule.norm_coe] using hle
  have hu_lap := isWeakSolutionDirichlet_lap_of_helmholtz hu
  have hf_lap_norm : ‖f - W1p.value (u : W1p volume topEuclid3 2)‖ ≤ 2 * ‖f‖ := by
    have hval : ‖W1p.value (u : W1p volume topEuclid3 2)‖ ≤ ‖f‖ :=
      (W1p.norm_value_le _).trans hu_norm
    have htri := norm_sub_le f (W1p.value (u : W1p volume topEuclid3 2))
    linarith
  have hA1 : ∀ ξ : Euclid3, (1 : ℝ) * ‖ξ‖ ^ 2 ≤
      WithLp.ofLp ξ ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp ξ) := fun ξ ↦ by
    rw [one_mul, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have hd2_ex : ∀ m l : Fin 3,
      ∃ G : Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3)),
        ‖G‖ ≤ 2 * ‖f‖ ∧
        HasWeakLineDerivOn volume topEuclid3
          (fun x ↦ W1p.gradient (u : W1p volume topEuclid3 2) x m) G
          (EuclideanSpace.single l 1) := by
    intro m l
    obtain ⟨G, hG_norm, hG_wd⟩ :=
      UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient one_pos hA1 hu_lap
        (EuclideanSpace.single m 1) (EuclideanSpace.single l 1)
    rw [norm_single_one_euclid3, norm_single_one_euclid3, one_mul, one_mul, div_one] at hG_norm
    refine ⟨G, hG_norm.trans hf_lap_norm, hG_wd.congr_ae (Eventually.of_forall fun x ↦ ?_)⟩
    exact inner_single_one_real _ m
  choose d2u hd2_norm hd2_wd using hd2_ex
  exact ⟨hu_norm, d2u, hd2_norm, hd2_wd⟩

private lemma helmholtz_h2_symm
    {u : W1p0 volume topEuclid3 2}
    {d2u : Fin 3 → Fin 3 → Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))}
    (hd2_wd : ∀ m l : Fin 3, HasWeakLineDerivOn volume topEuclid3
      (fun x ↦ W1p.gradient (u : W1p volume topEuclid3 2) x m) (d2u m l)
      (EuclideanSpace.single l 1))
    (m l : Fin 3) :
    (d2u m l : Euclid3 → ℝ) =ᵐ[volume] d2u l m := by
  have hcomm : HasWeakLineDerivOn volume topEuclid3
      (fun x ↦ W1p.gradient (u : W1p volume topEuclid3 2) x l)
      (d2u m l) (EuclideanSpace.single m 1) := by
    have h1 : HasWeakLineDerivOn volume topEuclid3
        (fun x ↦ ⟪W1p.gradient (u : W1p volume topEuclid3 2) x, EuclideanSpace.single m 1⟫_ℝ)
        (d2u m l) (EuclideanSpace.single l 1) :=
      (hd2_wd m l).congr_ae (Eventually.of_forall fun x ↦ (inner_single_one_real _ m).symm)
    exact (W1p.hasWeakLineDerivOn_inner_gradient_comm h1).congr_ae
      (Eventually.of_forall fun x ↦ inner_single_one_real _ l)
  have hwd1 := (hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn isOpen_univ m).mpr
    hcomm
  have hwd2 := (hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn isOpen_univ m).mpr
    (hd2_wd l m)
  simpa [Measure.restrict_univ] using hwd1.ae_eq isOpen_univ hwd2

private lemma exists_helmholtz_weak_solution
    (f : Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))) :
    ∃ u : W1p0 volume topEuclid3 2, IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ 1) f u := by
  have h1 : UniformlyEllipticOn (topEuclid3 : Set Euclid3)
      (fun _ : Euclid3 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 1 :=
    uniformlyEllipticOn_const_one_one (topEuclid3 : Set Euclid3)
  obtain ⟨u, hu, -⟩ := h1.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound
    (Omega := topEuclid3) (b := (0 : Euclid3 → Euclid3)) (c := fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 1) (fun _ _ ↦ by simp)
    (delta := 1) (fun _ _ ↦ le_rfl) (by norm_num) f
  exact ⟨u, hu⟩

/-- Whole-space Helmholtz $H^2$ solver: for $f \in L^2(\mathbb{R}^3)$, solves $(I - \Delta) u = f$
with symmetric weak second derivatives bounded by $2 \|f\|_{L^2}$, strong equation
$f = u - \Delta u$ a.e., and differentiated weak equation for each $\partial_m u$. -/
private lemma exists_helmholtz_h2_solution
    (f : Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))) :
    ∃ (u : W1p0 volume topEuclid3 2)
      (du : Fin 3 → W1p0 volume topEuclid3 2)
      (d2u : Fin 3 → Fin 3 → Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))),
      IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ 1) f u ∧
      ‖(u : W1p volume topEuclid3 2)‖ ≤ ‖f‖ ∧
      (∀ m : Fin 3, W1p.value (du m : W1p volume topEuclid3 2) =ᵐ[volume]
        fun x ↦ W1p.gradient (u : W1p volume topEuclid3 2) x m) ∧
      (∀ m l : Fin 3, (fun x ↦ W1p.gradient (du m : W1p volume topEuclid3 2) x l) =ᵐ[volume]
        d2u m l) ∧
      (∀ m l : Fin 3, ‖d2u m l‖ ≤ 2 * ‖f‖) ∧
      (∀ m l : Fin 3, (d2u m l : Euclid3 → ℝ) =ᵐ[volume] d2u l m) ∧
      ((f : Euclid3 → ℝ) =ᵐ[volume] fun x ↦ W1p.value (u : W1p volume topEuclid3 2) x -
        (d2u 0 0 x + d2u 1 1 x + d2u 2 2 x)) ∧
      (∀ m : Fin 3, ∀ φ : 𝓓(topEuclid3, ℝ),
        energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1) (du m : W1p volume topEuclid3 2)
          (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) =
          -∫ x, f x * partialDerivReal m φ x) :=
  (exists_helmholtz_weak_solution f).elim fun u hu ↦
    let hreg := helmholtz_solution_h2_bounds hu
    hreg.2.elim fun d2u hd2 ↦
      let hu_lap := isWeakSolutionDirichlet_lap_of_helmholtz hu
      let hd2_symm := helmholtz_h2_symm hd2.2
      (Classical.axiomOfChoice fun m : Fin 3 ↦
        exists_w1p0_of_gradient_hasWeakLineDerivOn (u : W1p volume topEuclid3 2) m (d2u m)
          (hd2.2 m)).elim fun du hdu ↦
        ⟨u, du, d2u, hu, hreg.1, fun m ↦ (hdu m).1, fun m l ↦ (hdu m).2 l, hd2.1, hd2_symm,
          helmholtz_h2_strong_eq hu_lap hd2.2,
          fun m φ ↦ helmholtz_h2_diff_eq hu (fun m ↦ (hdu m).1) (fun m l ↦ (hdu m).2 l)
            hd2.2 hd2_symm m φ⟩

private lemma exists_weakPartialDeriv_of_wholeSpace_curl_step
    {W H : Euclid3 → Euclid3} (hcurl : HasRealWeakCurlOn Set.univ W H) :
    ∃ (W_reg : Fin 3 → Euclid3 → ℝ) (dW_reg : Fin 3 → Fin 3 → Euclid3 → ℝ)
      (p : W1p0 volume topEuclid3 2),
      (∀ j : Fin 3, (fun x ↦ W x j) =ᵐ[volume]
        fun x ↦ W_reg j x + W1p.gradient (p : W1p volume topEuclid3 2) x j) ∧
      (∀ j l : Fin 3, HasMultiIndexWeakDeriv Set.univ (unitMultiIndex l)
        (W_reg j) (dW_reg j l)) ∧
      (∀ j : Fin 3, MemLp (W_reg j) 2 volume ∧
        lpNorm (W_reg j) 2 volume ≤ lpNorm W 2 volume + 2 * lpNorm H 2 volume) ∧
      (∀ j l : Fin 3, MemLp (dW_reg j l) 2 volume ∧
        lpNorm (dW_reg j l) 2 volume ≤ lpNorm W 2 volume + 4 * lpNorm H 2 volume) ∧
      ‖W1p.gradient (p : W1p volume topEuclid3 2)‖ ≤ 18 * lpNorm W 2 volume := by
  have hW_mem : MemLp W 2 volume := by simpa [Measure.restrict_univ] using hcurl.1
  have hH_mem : MemLp H 2 volume := by simpa [Measure.restrict_univ] using hcurl.2.1
  have hWj_mem (j : Fin 3) : MemLp (fun x ↦ W x j) 2
      (volume.restrict (topEuclid3 : Set Euclid3)) := by
    rw [measure_restrict_top_euclid3]
    exact (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).comp_memLp' hW_mem
  have hHj_mem (j : Fin 3) : MemLp (fun x ↦ H x j) 2
      (volume.restrict (topEuclid3 : Set Euclid3)) := by
    rw [measure_restrict_top_euclid3]
    exact (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).comp_memLp' hH_mem
  let wLp (j : Fin 3) := (hWj_mem j).toLp _
  let hLp (j : Fin 3) := (hHj_mem j).toLp _
  have hwLp_norm (j : Fin 3) : ‖wLp j‖ ≤ lpNorm W 2 volume := by
    rw [← lpNorm_eq_norm_toLp (hWj_mem j), measure_restrict_top_euclid3]
    exact lpNorm_proj_le hW_mem j
  have hhLp_norm (j : Fin 3) : ‖hLp j‖ ≤ lpNorm H 2 volume := by
    rw [← lpNorm_eq_norm_toLp (hHj_mem j), measure_restrict_top_euclid3]
    exact lpNorm_proj_le hH_mem j
  have hsol_ex : ∀ j : Fin 3,
      ∃ (u : W1p0 volume topEuclid3 2)
        (du : Fin 3 → W1p0 volume topEuclid3 2)
        (d2u : Fin 3 → Fin 3 → Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3))),
        IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ 1) (wLp j) u ∧
        ‖(u : W1p volume topEuclid3 2)‖ ≤ ‖wLp j‖ ∧
        (∀ m : Fin 3, W1p.value (du m : W1p volume topEuclid3 2) =ᵐ[volume]
          fun x ↦ W1p.gradient (u : W1p volume topEuclid3 2) x m) ∧
        (∀ m l : Fin 3, (fun x ↦ W1p.gradient (du m : W1p volume topEuclid3 2) x l) =ᵐ[volume]
          d2u m l) ∧
        (∀ m l : Fin 3, ‖d2u m l‖ ≤ 2 * ‖wLp j‖) ∧
        (∀ m l : Fin 3, (d2u m l : Euclid3 → ℝ) =ᵐ[volume] d2u l m) ∧
        ((wLp j : Euclid3 → ℝ) =ᵐ[volume] fun x ↦ W1p.value (u : W1p volume topEuclid3 2) x -
          (d2u 0 0 x + d2u 1 1 x + d2u 2 2 x)) ∧
        (∀ m : Fin 3, ∀ φ : 𝓓(topEuclid3, ℝ),
          energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1) (du m : W1p volume topEuclid3 2)
            (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) =
            -∫ x, wLp j x * partialDerivReal m φ x) :=
    fun j ↦ exists_helmholtz_h2_solution (wLp j)
  choose Φ dΦ d2Φ _ hΦ_norm hdΦ_val hdΦ_grad hd2Φ_norm hd2Φ_symm hΦ_str hdΦ_eq using hsol_ex
  let p : W1p0 volume topEuclid3 2 := -(dΦ 0 0 + dΦ 1 1 + dΦ 2 2)
  let Ψ : Fin 3 → W1p0 volume topEuclid3 2 :=
    ![dΦ 2 1 - dΦ 1 2, dΦ 0 2 - dΦ 2 0, dΦ 1 0 - dΦ 0 1]
  have hΨ_sol : ∀ k : Fin 3, IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ 1) (hLp k) (Ψ k) := by
    intro k
    rw [isWeakSolutionDirichlet_iff_forall_testFunction memLp_energyIntegrand_helmholtz]
    intro φ
    rw [setIntegral_top_eq]
    have htest_k : ∀ j₁ m₁ j₂ m₂ : Fin 3,
        energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1)
          ((dΦ j₁ m₁ - dΦ j₂ m₂ : W1p0 volume topEuclid3 2) : W1p volume topEuclid3 2)
          (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) =
          ∫ x, (W x j₂ * partialDerivReal m₂ φ x - W x j₁ * partialDerivReal m₁ φ x) := by
      intro j₁ m₁ j₂ m₂
      have hsub : ((dΦ j₁ m₁ - dΦ j₂ m₂ : W1p0 volume topEuclid3 2) : W1p volume topEuclid3 2) =
          (dΦ j₁ m₁ : W1p volume topEuclid3 2) - (dΦ j₂ m₂ : W1p volume topEuclid3 2) := rfl
      rw [hsub, energyFormH1_sub_left memLp_energyIntegrand_helmholtz,
        hdΦ_eq j₁ m₁ φ, hdΦ_eq j₂ m₂ φ]
      have hint (j m : Fin 3) : Integrable (fun x ↦ W x j * partialDerivReal m φ x) volume :=
        ((EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).comp_memLp' hW_mem).integrable_mul
          ((contDiff_partialDerivReal m φ.contDiff).continuous.memLp_of_hasCompactSupport (p := 2)
            (hasCompactSupport_partialDerivReal m φ.hasCompactSupport))
      have heq (j m : Fin 3) : (∫ x, wLp j x * partialDerivReal m φ x) =
          ∫ x, W x j * partialDerivReal m φ x :=
        integral_congr_ae
          ((ae_of_ae_top (hWj_mem j).coeFn_toLp).mono fun x hx ↦ by dsimp only [wLp]; rw [hx])
      rw [heq j₁ m₁, heq j₂ m₂, integral_sub (hint j₂ m₂) (hint j₁ m₁)]
      ring
    have hR : (∫ x, hLp k x * φ x) = ∫ x, H x k * φ x :=
      integral_congr_ae
        ((ae_of_ae_top (hHj_mem k).coeFn_toLp).mono fun x hx ↦ by dsimp only [hLp]; rw [hx])
    rw [hR]
    let Φ_test : Euclid3 → Euclid3 := fun x ↦ (φ x) • (EuclideanSpace.single k (1 : ℝ) : Euclid3)
    have hΦ_test : IsSmoothCompactRealVec3TestOn Set.univ Φ_test := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        have hfn : (fun x ↦ Φ_test x j) = φ := by ext x; simp [Φ_test]
        rw [hfn]; exact ⟨φ.hasCompactSupport, φ.contDiff, subset_univ _⟩
      · have hfn : (fun x ↦ Φ_test x j) = fun _ ↦ 0 := by
          ext x; simp [Φ_test, hjk]
        rw [hfn]
        exact ⟨HasCompactSupport.zero, contDiff_const, subset_univ _⟩
    have hcurl_k := hcurl.2.2 Φ_test hΦ_test
    rw [Measure.restrict_univ] at hcurl_k
    have hcurl_R : (∫ x, ⟪H x, Φ_test x⟫_ℝ) = ∫ x, H x k * φ x := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [Φ_test, inner_smul_right, inner_single_one_real, mul_comm]
    rw [← hcurl_R, ← hcurl_k]
    fin_cases k
    · change energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1)
        ((dΦ 2 1 - dΦ 1 2 : W1p0 volume topEuclid3 2) : W1p volume topEuclid3 2)
        (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) = _
      rw [htest_k]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hc0 : (fun y ↦ Φ_test y 0) = φ := by ext y; simp [Φ_test]
      have hc1 : (fun y ↦ Φ_test y 1) = fun _ ↦ 0 := by ext y; simp [Φ_test]
      have hc2 : (fun y ↦ Φ_test y 2) = fun _ ↦ 0 := by ext y; simp [Φ_test]
      simp [PiLp.inner_apply, Fin.sum_univ_three, classicalCurlReal_apply_zero,
        classicalCurlReal_apply_one, classicalCurlReal_apply_two, hc0, hc1, hc2, mul_comm]
      ring
    · change energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1)
        ((dΦ 0 2 - dΦ 2 0 : W1p0 volume topEuclid3 2) : W1p volume topEuclid3 2)
        (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) = _
      rw [htest_k]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hc0 : (fun y ↦ Φ_test y 0) = fun _ ↦ 0 := by ext y; simp [Φ_test]
      have hc1 : (fun y ↦ Φ_test y 1) = φ := by ext y; simp [Φ_test]
      have hc2 : (fun y ↦ Φ_test y 2) = fun _ ↦ 0 := by ext y; simp [Φ_test]
      simp [PiLp.inner_apply, Fin.sum_univ_three, classicalCurlReal_apply_zero,
        classicalCurlReal_apply_one, classicalCurlReal_apply_two, hc0, hc1, hc2, mul_comm]
      ring
    · change energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1)
        ((dΦ 1 0 - dΦ 0 1 : W1p0 volume topEuclid3 2) : W1p volume topEuclid3 2)
        (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) = _
      rw [htest_k]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hc0 : (fun y ↦ Φ_test y 0) = fun _ ↦ 0 := by ext y; simp [Φ_test]
      have hc1 : (fun y ↦ Φ_test y 1) = fun _ ↦ 0 := by ext y; simp [Φ_test]
      have hc2 : (fun y ↦ Φ_test y 2) = φ := by ext y; simp [Φ_test]
      simp [PiLp.inner_apply, Fin.sum_univ_three, classicalCurlReal_apply_zero,
        classicalCurlReal_apply_one, classicalCurlReal_apply_two, hc0, hc1, hc2, mul_comm]
      ring
  have hΨ_reg : ∀ k : Fin 3,
      ‖(Ψ k : W1p volume topEuclid3 2)‖ ≤ lpNorm H 2 volume ∧
      ∃ d2Ψ : Fin 3 → Fin 3 → Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3)),
        (∀ m l : Fin 3, ‖d2Ψ m l‖ ≤ 2 * lpNorm H 2 volume) ∧
        (∀ m l : Fin 3, HasWeakLineDerivOn volume topEuclid3
          (fun x ↦ W1p.gradient (Ψ k : W1p volume topEuclid3 2) x m) (d2Ψ m l)
          (EuclideanSpace.single l 1)) := by
    intro k
    obtain ⟨hnorm_k, d2Ψ, hd2Ψ_norm, hd2Ψ_wd⟩ := helmholtz_solution_h2_bounds (hΨ_sol k)
    refine ⟨hnorm_k.trans (hhLp_norm k), d2Ψ, fun m l ↦ ?_, hd2Ψ_wd⟩
    linarith [hd2Ψ_norm m l, hhLp_norm k]
  have hΨ_norm (k : Fin 3) : ‖(Ψ k : W1p volume topEuclid3 2)‖ ≤ lpNorm H 2 volume := (hΨ_reg k).1
  choose d2Ψ hd2Ψ_norm hd2Ψ_wd using fun k ↦ (hΨ_reg k).2
  let W_reg : Fin 3 → Euclid3 → ℝ :=
    ![fun x ↦ W1p.value (Φ 0 : W1p volume topEuclid3 2) x +
        (W1p.gradient (Ψ 2 : W1p volume topEuclid3 2) x 1 -
          W1p.gradient (Ψ 1 : W1p volume topEuclid3 2) x 2),
      fun x ↦ W1p.value (Φ 1 : W1p volume topEuclid3 2) x +
        (W1p.gradient (Ψ 0 : W1p volume topEuclid3 2) x 2 -
          W1p.gradient (Ψ 2 : W1p volume topEuclid3 2) x 0),
      fun x ↦ W1p.value (Φ 2 : W1p volume topEuclid3 2) x +
        (W1p.gradient (Ψ 1 : W1p volume topEuclid3 2) x 0 -
          W1p.gradient (Ψ 0 : W1p volume topEuclid3 2) x 1)]
  let dW_reg : Fin 3 → Fin 3 → Euclid3 → ℝ := fun j l ↦ match j with
    | 0 => fun x ↦ W1p.gradient (Φ 0 : W1p volume topEuclid3 2) x l + (d2Ψ 2 1 l x - d2Ψ 1 2 l x)
    | 1 => fun x ↦ W1p.gradient (Φ 1 : W1p volume topEuclid3 2) x l + (d2Ψ 0 2 l x - d2Ψ 2 0 l x)
    | 2 => fun x ↦ W1p.gradient (Φ 2 : W1p volume topEuclid3 2) x l + (d2Ψ 1 0 l x - d2Ψ 0 1 l x)
  have hgrad_p : ∀ j : Fin 3, (fun x ↦ W1p.gradient (p : W1p volume topEuclid3 2) x j) =ᵐ[volume]
      fun x ↦ -(d2Φ 0 0 j x + d2Φ 1 1 j x + d2Φ 2 2 j x) := by
    intro j
    filter_upwards [w1p_gradient_neg_add3 (dΦ 0 0) (dΦ 1 1) (dΦ 2 2),
      hdΦ_grad 0 0 j, hdΦ_grad 1 1 j, hdΦ_grad 2 2 j] with x hx h0 h1' h2'
    exact (congrArg (fun v : Euclid3 ↦ v j) hx).trans
      (by simp only [PiLp.neg_apply, PiLp.add_apply, h0, h1', h2'])
  have hgrad_Ψ_sub : ∀ (a b c d m : Fin 3),
      (fun x ↦ W1p.gradient ((dΦ a b - dΦ c d : W1p0 volume topEuclid3 2) :
        W1p volume topEuclid3 2) x m) =ᵐ[volume]
        fun x ↦ d2Φ a b m x - d2Φ c d m x := by
    intro a b c d m
    filter_upwards [w1p_gradient_sub (dΦ a b) (dΦ c d),
      hdΦ_grad a b m, hdΦ_grad c d m] with x hx h1 h2
    exact (congrArg (fun v : Euclid3 ↦ v m) hx).trans (by simp only [PiLp.sub_apply, h1, h2])
  have hdecomp : ∀ j : Fin 3, (fun x ↦ W x j) =ᵐ[volume]
      fun x ↦ W_reg j x + W1p.gradient (p : W1p volume topEuclid3 2) x j := by
    intro j
    have hwj_ae := ae_of_ae_top (hWj_mem j).coeFn_toLp
    fin_cases j
    · filter_upwards [hwj_ae, hΦ_str 0, hgrad_p 0, hgrad_Ψ_sub 1 0 0 1 1, hgrad_Ψ_sub 0 2 2 0 2,
        hd2Φ_symm 1 0 1, hd2Φ_symm 2 0 2] with x hwx hstr hp h21 h12 hs1 hs2
      exact curl_decomp_0 hwx hstr hp h21 h12 hs1 hs2
    · filter_upwards [hwj_ae, hΦ_str 1, hgrad_p 1, hgrad_Ψ_sub 2 1 1 2 2, hgrad_Ψ_sub 1 0 0 1 0,
        hd2Φ_symm 2 1 2, hd2Φ_symm 0 1 0] with x hwx hstr hp h02 h20 hs1 hs2
      exact curl_decomp_1 hwx hstr hp h02 h20 hs1 hs2
    · filter_upwards [hwj_ae, hΦ_str 2, hgrad_p 2, hgrad_Ψ_sub 0 2 2 0 0, hgrad_Ψ_sub 2 1 1 2 1,
        hd2Φ_symm 0 2 0, hd2Φ_symm 1 2 1] with x hwx hstr hp h10 h01 hs1 hs2
      exact curl_decomp_2 hwx hstr hp h10 h01 hs1 hs2
  have hwd_reg : ∀ j l : Fin 3,
      HasMultiIndexWeakDeriv Set.univ (unitMultiIndex l) (W_reg j) (dW_reg j l) := by
    intro j l
    have hstep : ∀ a b₁ m₁ b₂ m₂ : Fin 3,
        HasMultiIndexWeakDeriv Set.univ (unitMultiIndex l)
          (fun x ↦ W1p.value (Φ a : W1p volume topEuclid3 2) x +
            (W1p.gradient (Ψ b₁ : W1p volume topEuclid3 2) x m₁ -
              W1p.gradient (Ψ b₂ : W1p volume topEuclid3 2) x m₂))
          (fun x ↦ W1p.gradient (Φ a : W1p volume topEuclid3 2) x l +
            (d2Ψ b₁ m₁ l x - d2Ψ b₂ m₂ l x)) := fun a b₁ m₁ b₂ m₂ ↦ by
      have h1 := (hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn isOpen_univ l).mpr
        (hasWeakLineDerivOn_coord_of_w1p (Φ a : W1p volume topEuclid3 2) l)
      have h2 := (hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn isOpen_univ l).mpr
        (hd2Ψ_wd b₁ m₁ l)
      have h3 := (hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn isOpen_univ l).mpr
        (hd2Ψ_wd b₂ m₂ l)
      exact h1.add (h2.sub h3)
    fin_cases j
    · exact hstep 0 2 1 1 2
    · exact hstep 1 0 2 2 0
    · exact hstep 2 1 0 0 1
  have hW_reg_bd : ∀ j : Fin 3, MemLp (W_reg j) 2 volume ∧
      lpNorm (W_reg j) 2 volume ≤ lpNorm W 2 volume + 2 * lpNorm H 2 volume := by
    intro j
    have hstep : ∀ a b₁ m₁ b₂ m₂ : Fin 3,
        MemLp (fun x ↦ W1p.value (Φ a : W1p volume topEuclid3 2) x +
            (W1p.gradient (Ψ b₁ : W1p volume topEuclid3 2) x m₁ -
              W1p.gradient (Ψ b₂ : W1p volume topEuclid3 2) x m₂)) 2 volume ∧
        lpNorm (fun x ↦ W1p.value (Φ a : W1p volume topEuclid3 2) x +
            (W1p.gradient (Ψ b₁ : W1p volume topEuclid3 2) x m₁ -
              W1p.gradient (Ψ b₂ : W1p volume topEuclid3 2) x m₂)) 2 volume ≤
          lpNorm W 2 volume + 2 * lpNorm H 2 volume := fun a b₁ m₁ b₂ m₂ ↦ by
      have hm0 := memLp_of_lp_top (W1p.value (Φ a : W1p volume topEuclid3 2))
      have hm1 : MemLp (fun x ↦ W1p.gradient (Ψ b₁ : W1p volume topEuclid3 2) x m₁) 2 volume :=
        (EuclideanSpace.proj m₁ : Euclid3 →L[ℝ] ℝ).comp_memLp'
          (memLp_of_lp_top (W1p.gradient (Ψ b₁ : W1p volume topEuclid3 2)))
      have hm2 : MemLp (fun x ↦ W1p.gradient (Ψ b₂ : W1p volume topEuclid3 2) x m₂) 2 volume :=
        (EuclideanSpace.proj m₂ : Euclid3 →L[ℝ] ℝ).comp_memLp'
          (memLp_of_lp_top (W1p.gradient (Ψ b₂ : W1p volume topEuclid3 2)))
      have hn0 : lpNorm (W1p.value (Φ a : W1p volume topEuclid3 2) : Euclid3 → ℝ) 2 volume ≤
          lpNorm W 2 volume := by
        rw [lpNorm_lp_top_eq]
        exact ((W1p.norm_value_le _).trans (hΦ_norm a)).trans (hwLp_norm a)
      have hn1 : lpNorm (fun x ↦ W1p.gradient (Ψ b₁ : W1p volume topEuclid3 2) x m₁) 2 volume ≤
          lpNorm H 2 volume := by
        refine (lpNorm_proj_le (memLp_of_lp_top (W1p.gradient (Ψ b₁ : W1p volume topEuclid3 2)))
          m₁).trans ?_
        rw [lpNorm_lp_top_eq]
        exact (W1p.norm_gradient_le _).trans (hΨ_norm b₁)
      have hn2 : lpNorm (fun x ↦ W1p.gradient (Ψ b₂ : W1p volume topEuclid3 2) x m₂) 2 volume ≤
          lpNorm H 2 volume := by
        refine (lpNorm_proj_le (memLp_of_lp_top (W1p.gradient (Ψ b₂ : W1p volume topEuclid3 2)))
          m₂).trans ?_
        rw [lpNorm_lp_top_eq]
        exact (W1p.norm_gradient_le _).trans (hΨ_norm b₂)
      refine ⟨hm0.add (hm1.sub hm2), ?_⟩
      have h12 := lpNorm_fun_sub_le hm1
        (g := fun x ↦ W1p.gradient (Ψ b₂ : W1p volume topEuclid3 2) x m₂)
      have htot := lpNorm_fun_add_le hm0
        (g := fun x ↦ W1p.gradient (Ψ b₁ : W1p volume topEuclid3 2) x m₁ -
          W1p.gradient (Ψ b₂ : W1p volume topEuclid3 2) x m₂)
      linarith
    fin_cases j
    · exact hstep 0 2 1 1 2
    · exact hstep 1 0 2 2 0
    · exact hstep 2 1 0 0 1
  have hdW_reg_bd : ∀ j l : Fin 3, MemLp (dW_reg j l) 2 volume ∧
      lpNorm (dW_reg j l) 2 volume ≤ lpNorm W 2 volume + 4 * lpNorm H 2 volume := by
    intro j l
    have hstep : ∀ a b₁ m₁ b₂ m₂ : Fin 3,
        MemLp (fun x ↦ W1p.gradient (Φ a : W1p volume topEuclid3 2) x l +
            (d2Ψ b₁ m₁ l x - d2Ψ b₂ m₂ l x)) 2 volume ∧
        lpNorm (fun x ↦ W1p.gradient (Φ a : W1p volume topEuclid3 2) x l +
            (d2Ψ b₁ m₁ l x - d2Ψ b₂ m₂ l x)) 2 volume ≤
          lpNorm W 2 volume + 4 * lpNorm H 2 volume := fun a b₁ m₁ b₂ m₂ ↦ by
      have hm0 : MemLp (fun x ↦ W1p.gradient (Φ a : W1p volume topEuclid3 2) x l) 2 volume :=
        (EuclideanSpace.proj l : Euclid3 →L[ℝ] ℝ).comp_memLp'
          (memLp_of_lp_top (W1p.gradient (Φ a : W1p volume topEuclid3 2)))
      have hm1 := memLp_of_lp_top (d2Ψ b₁ m₁ l)
      have hm2 := memLp_of_lp_top (d2Ψ b₂ m₂ l)
      have hn0 : lpNorm (fun x ↦ W1p.gradient (Φ a : W1p volume topEuclid3 2) x l) 2 volume ≤
          lpNorm W 2 volume := by
        refine (lpNorm_proj_le (memLp_of_lp_top (W1p.gradient (Φ a : W1p volume topEuclid3 2)))
          l).trans ?_
        rw [lpNorm_lp_top_eq]
        exact ((W1p.norm_gradient_le _).trans (hΦ_norm a)).trans (hwLp_norm a)
      have hn1 : lpNorm (d2Ψ b₁ m₁ l : Euclid3 → ℝ) 2 volume ≤ 2 * lpNorm H 2 volume := by
        rw [lpNorm_lp_top_eq]; exact hd2Ψ_norm b₁ m₁ l
      have hn2 : lpNorm (d2Ψ b₂ m₂ l : Euclid3 → ℝ) 2 volume ≤ 2 * lpNorm H 2 volume := by
        rw [lpNorm_lp_top_eq]; exact hd2Ψ_norm b₂ m₂ l
      refine ⟨hm0.add (hm1.sub hm2), ?_⟩
      have h12 := lpNorm_fun_sub_le hm1 (g := (d2Ψ b₂ m₂ l : Euclid3 → ℝ))
      have htot := lpNorm_fun_add_le hm0 (g := fun x ↦ d2Ψ b₁ m₁ l x - d2Ψ b₂ m₂ l x)
      linarith
    fin_cases j
    · exact hstep 0 2 1 1 2
    · exact hstep 1 0 2 2 0
    · exact hstep 2 1 0 0 1
  have hp_grad_bd : ‖W1p.gradient (p : W1p volume topEuclid3 2)‖ ≤ 18 * lpNorm W 2 volume := by
    have hcomp (j : Fin 3) : lpNorm (fun x ↦ W1p.gradient (p : W1p volume topEuclid3 2) x j) 2
        volume ≤ 6 * lpNorm W 2 volume := by
      have hmd (a : Fin 3) := memLp_of_lp_top (d2Φ a a j)
      have hnd (a : Fin 3) : lpNorm (d2Φ a a j : Euclid3 → ℝ) 2 volume ≤ 2 * lpNorm W 2 volume := by
        rw [lpNorm_lp_top_eq]
        exact (hd2Φ_norm a a j).trans (by linarith [hwLp_norm a])
      rw [← toReal_eLpNorm, eLpNorm_congr_ae (hgrad_p j), toReal_eLpNorm]
      change lpNorm (-(fun x ↦ d2Φ 0 0 j x + d2Φ 1 1 j x + d2Φ 2 2 j x)) 2 volume ≤ _
      rw [lpNorm_neg]
      have h01 : MemLp (fun x ↦ d2Φ 0 0 j x + d2Φ 1 1 j x) 2 volume := (hmd 0).add (hmd 1)
      have h1 := lpNorm_fun_add_le h01 (g := (d2Φ 2 2 j : Euclid3 → ℝ))
      have h2 := lpNorm_fun_add_le (hmd 0) (g := (d2Φ 1 1 j : Euclid3 → ℝ))
      linarith [hnd 0, hnd 1, hnd 2]
    let pTerm (j : Fin 3) (x : Euclid3) : Euclid3 :=
      (W1p.gradient (p : W1p volume topEuclid3 2) x j) • (EuclideanSpace.single j (1 : ℝ) : Euclid3)
    have hsum_eq : (W1p.gradient (p : W1p volume topEuclid3 2) : Euclid3 → Euclid3) =
        fun x ↦ (pTerm 0 x + pTerm 1 x) + pTerm 2 x := by
      ext x i
      simp only [pTerm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp
    have hproj_mem (j : Fin 3) :
        MemLp (fun x ↦ W1p.gradient (p : W1p volume topEuclid3 2) x j) 2 volume :=
      (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).comp_memLp'
        (memLp_of_lp_top (W1p.gradient (p : W1p volume topEuclid3 2)))
    have hmp (j : Fin 3) : MemLp (pTerm j) 2 volume :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single j (1 : ℝ) : Euclid3)).comp_memLp' (hproj_mem j)
    have hnp (j : Fin 3) : lpNorm (pTerm j) 2 volume ≤ 6 * lpNorm W 2 volume := by
      have hpt : ∀ x, ‖pTerm j x‖ = ‖W1p.gradient (p : W1p volume topEuclid3 2) x j‖ := fun x ↦ by
        simp only [pTerm, norm_smul, norm_single_one_euclid3, mul_one]
      have heq : lpNorm (pTerm j) 2 volume =
          lpNorm (fun x ↦ W1p.gradient (p : W1p volume topEuclid3 2) x j) 2 volume := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
          (hmp j).aestronglyMeasurable (hproj_mem j).aestronglyMeasurable
          (Eventually.of_forall hpt))
      rw [heq]; exact hcomp j
    rw [← lpNorm_lp_top_eq, hsum_eq]
    have h01 : MemLp (fun x ↦ pTerm 0 x + pTerm 1 x) 2 volume := (hmp 0).add (hmp 1)
    have h1 := lpNorm_fun_add_le h01 (g := pTerm 2)
    have h2 := lpNorm_fun_add_le (hmp 0) (g := pTerm 1)
    linarith [hnp 0, hnp 1, hnp 2]
  exact ⟨W_reg, dW_reg, p, hdecomp, hwd_reg, hW_reg_bd, hdW_reg_bd, hp_grad_bd⟩

private lemma anisotropic_div_eq_for_potential
    {B : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam C_B L_B : ℝ}
    (hB_ell : TauCeti.PDE.UniformlyEllipticOn Set.univ B lam Lam)
    (hCB : 0 ≤ C_B) (hLB : 0 ≤ L_B)
    (hB_bd : ∀ y i j, |B y i j| ≤ C_B)
    (hB_lip : ∀ y₁ y₂ i j, |B y₁ i j - B y₂ i j| ≤ L_B * ‖y₁ - y₂‖)
    {W H : Euclid3 → Euclid3} {G : Euclid3 → ℝ}
    {W_reg : Fin 3 → Euclid3 → ℝ} {dW_reg : Fin 3 → Fin 3 → Euclid3 → ℝ}
    {p : W1p0 volume topEuclid3 2}
    (hdiv : HasRealWeakDivOn Set.univ
      (fun y ↦ WithLp.toLp 2 (B y *ᵥ WithLp.ofLp (W y))) G)
    (hdecomp : ∀ j : Fin 3, (fun x ↦ W x j) =ᵐ[volume]
      fun x ↦ W_reg j x + W1p.gradient (p : W1p volume topEuclid3 2) x j)
    (hwd_reg : ∀ j l : Fin 3, HasMultiIndexWeakDeriv Set.univ (unitMultiIndex l)
      (W_reg j) (dW_reg j l))
    (hW_reg_bd : ∀ j : Fin 3, MemLp (W_reg j) 2 volume ∧
      lpNorm (W_reg j) 2 volume ≤ lpNorm W 2 volume + 2 * lpNorm H 2 volume)
    (hdW_reg_bd : ∀ j l : Fin 3, MemLp (dW_reg j l) 2 volume ∧
      lpNorm (dW_reg j l) 2 volume ≤ lpNorm W 2 volume + 4 * lpNorm H 2 volume) :
    ∃ f_p : Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3)),
      IsWeakSolutionDirichlet B 0 0 f_p p ∧
      ‖f_p‖ ≤ 9 * (L_B + C_B) * (lpNorm W 2 volume + 4 * lpNorm H 2 volume) +
        lpNorm G 2 volume := by
  have hB_meas : AEStronglyMeasurable B (volume.restrict (topEuclid3 : Set Euclid3)) := by
    have hcont : Continuous (fun y (i j : Fin 3) ↦ B y i j) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      exact (LipschitzWith.of_dist_le_mul (K := L_B.toNNReal) fun x y ↦ by
        simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_B hLB] using
          hB_lip x y i j).continuous
    exact hcont.aestronglyMeasurable
  have hcoeff : MemLp (fun x : Euclid3 ↦ energyIntegrand (B x)
      ((0 : Euclid3 → Euclid3) x) ((0 : Euclid3 → ℝ) x)) ⊤
      (volume.restrict (topEuclid3 : Set Euclid3)) :=
    memLp_energyIntegrand_of_bounds hB_ell.upper_nonneg hB_meas
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _x hx η ξ ↦ hB_ell.upper_bound hx η ξ) (beta := 0) (fun _ _ ↦ by simp)
      (gamma := 0) (fun _ _ ↦ by simp)
  have hG_mem : MemLp G 2 volume := by simpa [Measure.restrict_univ] using hdiv.2.1
  have hdB_info (i j l : Fin 3) :=
    hasMultiIndexWeakDeriv_partialDerivReal_of_lipschitzOn isOpen_univ hLB
      (fun x _ y _ ↦ hB_lip x y i j) l
  let term (i j : Fin 3) (x : Euclid3) : ℝ :=
    partialDerivReal i (fun y ↦ B y i j) x * W_reg j x + B x i j * dW_reg j i x
  have hterm_mem_bd (i j : Fin 3) : MemLp (term i j) 2 volume ∧
      lpNorm (term i j) 2 volume ≤
        (L_B + C_B) * (lpNorm W 2 volume + 4 * lpNorm H 2 volume) := by
    have hB_cont : Continuous (fun y ↦ B y i j) :=
      (LipschitzWith.of_dist_le_mul (K := L_B.toNNReal) fun x y ↦ by
        simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_B hLB] using
          hB_lip x y i j).continuous
    have hdB_meas : AEStronglyMeasurable (partialDerivReal i (fun y ↦ B y i j)) volume := by
      simpa [Measure.restrict_univ] using (hdB_info i j i).2.1.aestronglyMeasurable
    have hm1 : MemLp (fun x ↦ partialDerivReal i (fun y ↦ B y i j) x * W_reg j x) 2 volume :=
      ((hW_reg_bd j).1.norm.const_mul L_B).mono'
        (hdB_meas.mul (hW_reg_bd j).1.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((hdB_info i j i).2.2 x (mem_univ x)) (abs_nonneg _))
    have hm2 : MemLp (fun x ↦ B x i j * dW_reg j i x) 2 volume :=
      ((hdW_reg_bd j i).1.norm.const_mul C_B).mono'
        (hB_cont.aestronglyMeasurable.mul (hdW_reg_bd j i).1.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hB_bd x i j) (abs_nonneg _))
    have hn1 : lpNorm (fun x ↦ partialDerivReal i (fun y ↦ B y i j) x * W_reg j x) 2 volume ≤
        L_B * lpNorm (W_reg j) 2 volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      have hle : eLpNorm (fun x ↦ partialDerivReal i (fun y ↦ B y i j) x * W_reg j x) 2 volume ≤
          eLpNorm (L_B • W_reg j) 2 volume :=
        eLpNorm_mono_ae hm1.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hLB, abs_mul]
          exact mul_le_mul_of_nonneg_right ((hdB_info i j i).2.2 x (mem_univ x)) (abs_nonneg _))
      have h1 := ENNReal.toReal_mono ((hW_reg_bd j).1.const_smul L_B).eLpNorm_ne_top hle
      simpa only [toReal_eLpNorm, Real.nnNorm_of_nonneg hLB, NNReal.coe_mk] using
        h1.trans_eq (lpNorm_const_smul L_B (W_reg j) volume (p := 2))
    have hn2 : lpNorm (fun x ↦ B x i j * dW_reg j i x) 2 volume ≤
        C_B * lpNorm (dW_reg j i) 2 volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      have hle : eLpNorm (fun x ↦ B x i j * dW_reg j i x) 2 volume ≤
          eLpNorm (C_B • dW_reg j i) 2 volume :=
        eLpNorm_mono_ae hm2.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hCB, abs_mul]
          exact mul_le_mul_of_nonneg_right (hB_bd x i j) (abs_nonneg _))
      have h1 := ENNReal.toReal_mono ((hdW_reg_bd j i).1.const_smul C_B).eLpNorm_ne_top hle
      simpa only [toReal_eLpNorm, Real.nnNorm_of_nonneg hCB, NNReal.coe_mk] using
        h1.trans_eq (lpNorm_const_smul C_B (dW_reg j i) volume (p := 2))
    refine ⟨hm1.add hm2, ?_⟩
    have htri := lpNorm_fun_add_le hm1 (g := fun x ↦ B x i j * dW_reg j i x)
    have hH0 : 0 ≤ lpNorm H 2 volume := lpNorm_nonneg
    have hW1 : L_B * lpNorm (W_reg j) 2 volume ≤
        L_B * (lpNorm W 2 volume + 4 * lpNorm H 2 volume) :=
      mul_le_mul_of_nonneg_left ((hW_reg_bd j).2.trans (by linarith)) hLB
    have hW2 : C_B * lpNorm (dW_reg j i) 2 volume ≤
        C_B * (lpNorm W 2 volume + 4 * lpNorm H 2 volume) :=
      mul_le_mul_of_nonneg_left (hdW_reg_bd j i).2 hCB
    linarith
  let D_reg : Euclid3 → ℝ := fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, term i j x
  have hD_mem : MemLp D_reg 2 volume :=
    memLp_fin3_sum fun i ↦ memLp_fin3_sum fun j ↦ (hterm_mem_bd i j).1
  have hD_norm : lpNorm D_reg 2 volume ≤
      9 * (L_B + C_B) * (lpNorm W 2 volume + 4 * lpNorm H 2 volume) := by
    have hsum3 {f : Fin 3 → Euclid3 → ℝ} (hf : ∀ a, MemLp (f a) 2 volume) :
        lpNorm (fun x ↦ ∑ a : Fin 3, f a x) 2 volume ≤ ∑ a : Fin 3, lpNorm (f a) 2 volume := by
      have heq : (fun x ↦ ∑ a : Fin 3, f a x) = fun x ↦ (f 0 x + f 1 x) + f 2 x := by
        ext x; simp [Fin.sum_univ_three]
      rw [heq, Fin.sum_univ_three]
      have h01 : MemLp (fun x ↦ f 0 x + f 1 x) 2 volume := (hf 0).add (hf 1)
      have h1 := lpNorm_fun_add_le h01 (g := f 2)
      have h2 := lpNorm_fun_add_le (hf 0) (g := f 1)
      linarith
    have houter := hsum3 (f := fun i x ↦ ∑ j : Fin 3, term i j x)
      (fun i ↦ memLp_fin3_sum fun j ↦ (hterm_mem_bd i j).1)
    have hinner (i : Fin 3) : lpNorm (fun x ↦ ∑ j : Fin 3, term i j x) 2 volume ≤
        3 * ((L_B + C_B) * (lpNorm W 2 volume + 4 * lpNorm H 2 volume)) := by
      have hi := hsum3 (f := fun j ↦ term i j) (fun j ↦ (hterm_mem_bd i j).1)
      have hb : (∑ j : Fin 3, lpNorm (term i j) 2 volume) ≤
          ∑ _j : Fin 3, (L_B + C_B) * (lpNorm W 2 volume + 4 * lpNorm H 2 volume) :=
        Finset.sum_le_sum fun j _ ↦ (hterm_mem_bd i j).2
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hi.trans hb
    have htot : (∑ i : Fin 3, lpNorm (fun x ↦ ∑ j : Fin 3, term i j x) 2 volume) ≤
        ∑ _i : Fin 3, 3 * ((L_B + C_B) * (lpNorm W 2 volume + 4 * lpNorm H 2 volume)) :=
      Finset.sum_le_sum fun i _ ↦ hinner i
    have h1 := houter.trans htot
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h1
    change lpNorm D_reg 2 volume ≤ _ at h1
    linarith
  have hRHS_mem : MemLp (fun x ↦ D_reg x - G x) 2
      (volume.restrict (topEuclid3 : Set Euclid3)) := by
    rw [measure_restrict_top_euclid3]; exact hD_mem.sub hG_mem
  let f_p := hRHS_mem.toLp _
  refine ⟨f_p, ?_, ?_⟩
  · rw [isWeakSolutionDirichlet_iff_forall_testFunction hcoeff]
    intro φ
    rw [energyFormH1_zero_zero_eq_setIntegral, setIntegral_top_eq, setIntegral_top_eq]
    have hdiv_φ := hdiv.2.2 φ ⟨φ.hasCompactSupport, φ.contDiff, subset_univ _⟩
    rw [Measure.restrict_univ] at hdiv_φ
    have hW_split : (∫ x, ⟪WithLp.toLp 2 (B x *ᵥ WithLp.ofLp (W x)),
          classicalGradReal φ x⟫_ℝ) =
        (∫ x, matrixBilinearForm (B x)
          (W1p.gradient (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) x)
          (W1p.gradient (p : W1p volume topEuclid3 2) x)) +
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, (B x i j * W_reg j x) * partialDerivReal i φ x := by
      have hterm_int (i j : Fin 3) :
          Integrable (fun x ↦ (B x i j * W_reg j x) * partialDerivReal i φ x) volume := by
        have hB_cont : Continuous (fun y ↦ B y i j) :=
          (LipschitzWith.of_dist_le_mul (K := L_B.toNNReal) fun x y ↦ by
            simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_B hLB] using
              hB_lip x y i j).continuous
        have hm : MemLp (fun x ↦ B x i j * W_reg j x) 2 volume :=
          ((hW_reg_bd j).1.norm.const_mul C_B).mono'
            (hB_cont.aestronglyMeasurable.mul (hW_reg_bd j).1.aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hB_bd x i j) (abs_nonneg _))
        exact hm.integrable_mul
          ((contDiff_partialDerivReal i φ.contDiff).continuous.memLp_of_hasCompactSupport (p := 2)
            (hasCompactSupport_partialDerivReal i φ.hasCompactSupport))
      have hp_int : Integrable (fun x ↦ matrixBilinearForm (B x)
          (W1p.gradient (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) x)
          (W1p.gradient (p : W1p volume topEuclid3 2) x)) volume := by
        have h1 := integrable_of_restrict_top (integrable_energyIntegrand_jetField hcoeff
          (p : W1p volume topEuclid3 2) (W1p.ofTestFunctionₗ volume topEuclid3 2 φ))
        simpa [energyIntegrand_apply, jetField_apply, Pi.zero_apply] using h1
      have hsum_int : Integrable (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          (B x i j * W_reg j x) * partialDerivReal i φ x) volume :=
        integrable_fin3_sum fun i ↦ integrable_fin3_sum fun j ↦ hterm_int i j
      have hcongr : (∫ x, ⟪WithLp.toLp 2 (B x *ᵥ WithLp.ofLp (W x)),
            classicalGradReal φ x⟫_ℝ) =
          ∫ x, (matrixBilinearForm (B x)
            (W1p.gradient (W1p.ofTestFunctionₗ volume topEuclid3 2 φ) x)
            (W1p.gradient (p : W1p volume topEuclid3 2) x) +
            ∑ i : Fin 3, ∑ j : Fin 3, (B x i j * W_reg j x) * partialDerivReal i φ x) := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ,
          hdecomp 0, hdecomp 1, hdecomp 2] with x hφg h0 h1 h2
        have hpt := inner_mulVec_split (B x) (W x) (WithLp.toLp 2 fun j ↦ W_reg j x)
          (W1p.gradient (p : W1p volume topEuclid3 2) x) (classicalGradReal φ x)
          (fun j ↦ by fin_cases j <;> assumption)
        have hpt' : ⟪WithLp.toLp 2 (B x *ᵥ WithLp.ofLp (W x)), classicalGradReal φ x⟫_ℝ =
            matrixBilinearForm (B x) (classicalGradReal φ x)
              (W1p.gradient (p : W1p volume topEuclid3 2) x) +
            ∑ i : Fin 3, ∑ j : Fin 3, (B x i j * W_reg j x) * partialDerivReal i φ x := by
          simpa only [classicalGradReal_apply, WithLp.ofLp_toLp] using hpt
        exact hpt'.trans (congrArg (fun v ↦
          matrixBilinearForm (B x) v (W1p.gradient (p : W1p volume topEuclid3 2) x) +
            ∑ i : Fin 3, ∑ j : Fin 3, (B x i j * W_reg j x) * partialDerivReal i φ x)
          (hφg.trans (gradient_eq_classicalGradReal φ x)).symm)
      rw [hcongr, integral_add hp_int hsum_int, integral_fin3_sum fun i ↦
        integrable_fin3_sum fun j ↦ hterm_int i j]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ integral_fin3_sum fun j ↦ hterm_int i j
    have hreg_int : (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x, (B x i j * W_reg j x) * partialDerivReal i φ x) =
        -∫ x, D_reg x * φ x := by
      have hterm_ibp (i j : Fin 3) :
          (∫ x, (B x i j * W_reg j x) * partialDerivReal i φ x) =
            -∫ x, term i j x * φ x := by
        have hmul := hasMultiIndexWeakDeriv_mul_of_lipschitzOn isOpen_univ i hLB
          (fun x _ y _ ↦ hB_lip x y i j) (hwd_reg j i)
        have h1 := hmul.2.2 φ ⟨φ.hasCompactSupport, φ.contDiff, subset_univ _⟩
        simpa [Measure.restrict_univ, multiIndexPartialDeriv_unitMultiIndex,
          multiIndexAbs_unitMultiIndex, term] using h1
      have hφm : MemLp φ 2 volume :=
        φ.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport
      have hterm_φ (i j : Fin 3) : Integrable (fun x ↦ term i j x * φ x) volume :=
        (hterm_mem_bd i j).1.integrable_mul hφm
      simp_rw [hterm_ibp, Finset.sum_neg_distrib]
      have hinner_eq (i : Fin 3) : (∑ j : Fin 3, ∫ x, term i j x * φ x) =
          ∫ x, ∑ j : Fin 3, term i j x * φ x :=
        (integral_fin3_sum fun j ↦ hterm_φ i j).symm
      simp_rw [hinner_eq]
      rw [← integral_fin3_sum fun i ↦ integrable_fin3_sum fun j ↦ hterm_φ i j]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [D_reg, Finset.sum_mul]
    have hRHS_eq : (∫ x, f_p x * φ x) = (∫ x, D_reg x * φ x) - ∫ x, G x * φ x := by
      have hae := ae_of_ae_top hRHS_mem.coeFn_toLp
      have h1 : (∫ x, f_p x * φ x) = ∫ x, (D_reg x * φ x - G x * φ x) :=
        integral_congr_ae (hae.mono fun x hx ↦ by dsimp only [f_p]; rw [hx, sub_mul])
      have hφm : MemLp φ 2 volume :=
        φ.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport
      have hDm : Integrable (fun x ↦ D_reg x * φ x) volume := hD_mem.integrable_mul hφm
      have hGm : Integrable (fun x ↦ G x * φ x) volume := hG_mem.integrable_mul hφm
      rw [h1, integral_sub hDm hGm]
    rw [hW_split, hreg_int] at hdiv_φ
    rw [hRHS_eq]
    linarith [hdiv_φ]
  · rw [← lpNorm_eq_norm_toLp hRHS_mem, measure_restrict_top_euclid3]
    have hsub := lpNorm_fun_sub_le hD_mem (g := G)
    linarith

private lemma anisotropic_final_bound_real {lam C_B L_B K nW nH nG nf ng nreg nd2 : ℝ}
    (hlam : 0 < lam) (hCB : 0 ≤ C_B) (hLB : 0 ≤ L_B) (hK : 0 ≤ K)
    (hW0 : 0 ≤ nW) (hH0 : 0 ≤ nH) (hG0 : 0 ≤ nG)
    (hreg : nreg ≤ nW + 4 * nH)
    (hf : nf ≤ 9 * (L_B + C_B) * (nW + 4 * nH) + nG)
    (hg : ng ≤ 18 * nW)
    (hd2 : nd2 ≤ (nf + K * ng) / lam) :
    nreg + nd2 ≤ (4 + (36 * (C_B + L_B) + 18 * K + 1) / lam) * (nW + nH + nG) := by
  let S := nW + nH + nG
  have hKp : K * ng ≤ 18 * K * S := by
    calc K * ng ≤ K * (18 * nW) := mul_le_mul_of_nonneg_left hg hK
      _ = 18 * K * nW := by ring
      _ ≤ 18 * K * S := mul_le_mul_of_nonneg_left (by dsimp only [S]; linarith) (by positivity)
  have hfp1 : 9 * (L_B + C_B) * (nW + 4 * nH) ≤ 36 * (C_B + L_B) * S := by
    calc 9 * (L_B + C_B) * (nW + 4 * nH)
        ≤ 9 * (L_B + C_B) * (4 * S) :=
          mul_le_mul_of_nonneg_left (by dsimp only [S]; linarith) (by linarith)
      _ = 36 * (C_B + L_B) * S := by ring
  have hnum : nf + K * ng ≤ (36 * (C_B + L_B) + 18 * K + 1) * S := by
    have hexp : (36 * (C_B + L_B) + 18 * K + 1) * S =
        36 * (C_B + L_B) * S + 18 * K * S + 1 * S := by ring
    dsimp only [S] at hexp ⊢
    linarith
  have hdiv : nd2 ≤ ((36 * (C_B + L_B) + 18 * K + 1) / lam) * S := by
    refine hd2.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum hlam.le
  have hC : (4 + (36 * (C_B + L_B) + 18 * K + 1) / lam) * S =
      4 * S + ((36 * (C_B + L_B) + 18 * K + 1) / lam) * S := by ring
  dsimp only [S] at hC hdiv ⊢
  linarith

/-- **Whole-space anisotropic curl--div $\mathbf{H}^1$ regularity**: if $B$ is uniformly elliptic
and globally bounded Lipschitz on $\mathbb{R}^3$, then every $W \in L^2(\mathbb{R}^3; \mathbb{R}^3)$
with $\nabla \times W = H \in L^2$ and $\mathrm{div}(B W) = G \in L^2$ weakly on $\mathbb{R}^3$
admits weak partial derivatives $\partial_l W_j \in L^2(\mathbb{R}^3)$ bounded by
$C(\|W\|_{L^2} + \|H\|_{L^2} + \|G\|_{L^2})$, where $C$ depends only on
$(\lambda, \Lambda, K, C_B, L_B)$. -/
public theorem exists_weakPartialDeriv_of_wholeSpace_anisotropic_curlDiv
    {B : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam C_B L_B : ℝ} {K : ℝ≥0}
    (hB_ell : TauCeti.PDE.UniformlyEllipticOn Set.univ B lam Lam)
    (hB_lip_form : LipschitzWith K fun y ↦ TauCeti.PDE.matrixBilinearForm (B y))
    (hCB : 0 ≤ C_B) (hLB : 0 ≤ L_B)
    (hB_bd : ∀ y i j, |B y i j| ≤ C_B)
    (hB_lip : ∀ y₁ y₂ i j, |B y₁ i j - B y₂ i j| ≤ L_B * ‖y₁ - y₂‖) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (W H : Euclid3 → Euclid3) (G : Euclid3 → ℝ),
        HasRealWeakCurlOn Set.univ W H →
        HasRealWeakDivOn Set.univ (fun y ↦ WithLp.toLp 2 (B y *ᵥ WithLp.ofLp (W y))) G →
        ∃ dW : Fin 3 → Fin 3 → Euclid3 → ℝ,
          (∀ j l : Fin 3, HasMultiIndexWeakDeriv Set.univ (unitMultiIndex l)
            (fun y ↦ W y j) (dW j l)) ∧
          (∀ j l : Fin 3, MemLp (dW j l) 2 volume) ∧
          (∀ j l : Fin 3, lpNorm (dW j l) 2 volume ≤
            C * (lpNorm W 2 volume + lpNorm H 2 volume + lpNorm G 2 volume)) := by
  have hlam : 0 < lam := hB_ell.pos
  let C : ℝ := 4 + (36 * (C_B + L_B) + 18 * (K : ℝ) + 1) / lam
  refine ⟨C, by positivity, fun W H G hcurl hdiv ↦ ?_⟩
  obtain ⟨W_reg, dW_reg, p, hdecomp, hwd_reg, hW_reg_bd, hdW_reg_bd, hp_grad_bd⟩ :=
    exists_weakPartialDeriv_of_wholeSpace_curl_step hcurl
  obtain ⟨f_p, hp_sol, hf_p_norm⟩ := anisotropic_div_eq_for_potential hB_ell hCB hLB hB_bd hB_lip
    hdiv hdecomp hwd_reg hW_reg_bd hdW_reg_bd
  have hd2p_ex : ∀ jl : Fin 3 × Fin 3,
      ∃ G2 : Lp ℝ 2 (volume.restrict (topEuclid3 : Set Euclid3)),
        ‖G2‖ ≤ (‖f_p‖ + (K : ℝ) * ‖W1p.gradient (p : W1p volume topEuclid3 2)‖) / lam ∧
        HasWeakLineDerivOn volume topEuclid3
          (fun x ↦ W1p.gradient (p : W1p volume topEuclid3 2) x jl.1) G2
          (EuclideanSpace.single jl.2 1) := by
    intro ⟨j, l⟩
    obtain ⟨G2, hG2_norm, hG2_wd⟩ :=
      hB_ell.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith hB_lip_form hp_sol
        (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)
    rw [norm_single_one_euclid3, norm_single_one_euclid3, one_mul, one_mul] at hG2_norm
    exact ⟨G2, hG2_norm, hG2_wd.congr_ae (Eventually.of_forall fun x ↦ inner_single_one_real _ j)⟩
  obtain ⟨d2p, hd2p⟩ := Classical.axiomOfChoice hd2p_ex
  refine ⟨fun j l x ↦ dW_reg j l x + d2p (j, l) x, fun j l ↦ ?_, fun j l ↦ ?_, fun j l ↦ ?_⟩
  · have h1 := hwd_reg j l
    have h2 := (hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn isOpen_univ l).mpr
      (hd2p (j, l)).2
    have hsum_ae :
        (W_reg j + fun x ↦ W1p.gradient (p : W1p volume topEuclid3 2) x j) =ᵐ[volume.restrict
          Set.univ] fun y ↦ W y j := by
      rw [Measure.restrict_univ]
      exact (hdecomp j).symm
    exact (h1.add h2).congr_ae hsum_ae EventuallyEq.rfl
  · exact (hdW_reg_bd j l).1.add (memLp_of_lp_top (d2p (j, l)))
  · have htri := lpNorm_fun_add_le (hdW_reg_bd j l).1 (g := (d2p (j, l) : Euclid3 → ℝ))
    have hn2 : lpNorm (d2p (j, l) : Euclid3 → ℝ) 2 volume ≤
        (‖f_p‖ + (K : ℝ) * ‖W1p.gradient (p : W1p volume topEuclid3 2)‖) / lam := by
      rw [lpNorm_lp_top_eq]
      exact (hd2p (j, l)).1
    exact htri.trans (anisotropic_final_bound_real hlam hCB hLB K.2 lpNorm_nonneg lpNorm_nonneg
      lpNorm_nonneg (hdW_reg_bd j l).2 hf_p_norm hp_grad_bd hn2)

/-- Isotropic ($B = I$) specialization of whole-space curl--div $\mathbf{H}^1$ regularity,
used directly on interior cutoff charts. -/
public theorem exists_weakPartialDeriv_of_wholeSpace_curlDiv :
    ∃ C : ℝ, 0 < C ∧
      ∀ (W H : Euclid3 → Euclid3) (G : Euclid3 → ℝ),
        HasRealWeakCurlOn Set.univ W H →
        HasRealWeakDivOn Set.univ W G →
        ∃ dW : Fin 3 → Fin 3 → Euclid3 → ℝ,
          (∀ j l : Fin 3, HasMultiIndexWeakDeriv Set.univ (unitMultiIndex l)
            (fun y ↦ W y j) (dW j l)) ∧
          (∀ j l : Fin 3, MemLp (dW j l) 2 volume) ∧
          (∀ j l : Fin 3, lpNorm (dW j l) 2 volume ≤
            C * (lpNorm W 2 volume + lpNorm H 2 volume + lpNorm G 2 volume)) := by
  obtain ⟨C, hC, hmain⟩ := exists_weakPartialDeriv_of_wholeSpace_anisotropic_curlDiv
    (B := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) (C_B := 1) (L_B := 0) (K := 0)
    (uniformlyEllipticOn_const_one_one Set.univ) (LipschitzWith.const _) zero_le_one le_rfl
    (fun _ i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]) (fun _ _ _ _ ↦ by simp)
  refine ⟨C, hC, fun W H G hcurl hdiv ↦ hmain W H G hcurl ?_⟩
  simpa [Matrix.one_mulVec] using hdiv

end WholeSpaceHelmholtzH2

end MeasureTheory
