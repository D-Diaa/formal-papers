module

public import PaperLib.Analysis.PDE.EricksenLeslie.SobolevWirtinger

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville

/-!
# Wood's Harmonic-Map Chirality Theorem on the Two-Sphere

Proof (under standard Lean axioms) of Wood's harmonic-map chirality theorem on $\mathbb{S}^2$
(Wood 1977; Eells & Lemaire 1978, Section 11): every smooth harmonic map $d : \mathbb{S}^2 \to
\mathbb{S}^2$ is either holomorphic ($E_{\bar{\partial}}(d) = 0$) or anti-holomorphic
($E_\partial(d) = 0$), together with the anti-holomorphic equatorial reflection witness
`PaperLib.EricksenLeslie.sphereReflMap`.

## Main declarations

- `PaperLib.EricksenLeslie.sphereReflMap` (`_def`, `_apply_zero`, `_apply_one`, `_apply_two`),
  `PaperLib.EricksenLeslie.isSmoothSphereHarmonic_sphereReflMap`,
  `PaperLib.EricksenLeslie.sphereHolEnergy_sphereReflMap`,
  `PaperLib.EricksenLeslie.sphereDirichletEnergy_sphereReflMap`,
  `PaperLib.EricksenLeslie.sphereAntiHolEnergy_sphereReflMap`,
  `PaperLib.EricksenLeslie.sphereJacobianIntegral_sphereReflMap`: equatorial reflection harmonic map
  $\omega_{\mathrm{refl}}(x_1, x_2, x_3) = (x_1, x_2, -x_3)$ with $E_\partial = 0$,
  $E_{\bar{\partial}} = 4\pi$, and $\mathcal{J}_{\mathbb{S}^2} = -4\pi$.
- `PaperLib.EricksenLeslie.isSmoothSphereHarmonic_chirality`: every smooth harmonic map
  $d : \mathbb{S}^2 \to \mathbb{S}^2$ satisfies $E_{\bar{\partial}}(d) = 0 \lor E_\partial(d) = 0$.

## References

- J. Eells & L. Lemaire, *A Report on Harmonic Maps*, Bull. London Math. Soc. **10** (1978),
  no. 1, 1–68, `doi:10.1112/blms/10.1.1`.
- J. Eells & C. Wood, *Harmonic maps from surfaces to complex projective spaces*, Adv. Math.
  **49** (1983), no. 3, 217–263, `doi:10.1016/0001-8708(83)90062-2`.
- F. Hélein, *Harmonic Maps, Conservation Laws and Moving Frames*, Cambridge University Press,
  2002, `doi:10.1017/cbo9780511543036`.
- F. Lin & C. Wang, *The Analysis of Harmonic Maps and Their Heat Flows*, World Scientific,
  2008, `doi:10.1142/6679`.
- P. M. Topping, *Rigidity in the harmonic map heat flow*, J. Differential Geom. **45** (1997),
  no. 3, 593–610, `doi:10.4310/jdg/1214459844`.
-/

public section

namespace PaperLib.EricksenLeslie

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

/-! ### Equatorial reflection harmonic map (anti-holomorphic degree $-1$ witness) -/

/-- Equatorial reflection map $\omega_{\mathrm{refl}}(x_1, x_2, x_3) := (x_1, x_2, -x_3)$ on
$\mathbb{R}^3$. -/
@[expose] noncomputable def sphereReflMap (x : Vec3) : Vec3 := WithLp.toLp 2 ![x 0, x 1, -(x 2)]

/-- Definitional equation for `sphereReflMap`. -/
lemma sphereReflMap_def (x : Vec3) : sphereReflMap x = WithLp.toLp 2 ![x 0, x 1, -(x 2)] := rfl

/-- First coordinate of `sphereReflMap`. -/
@[simp, grind =] lemma sphereReflMap_apply_zero (x : Vec3) : sphereReflMap x 0 = x 0 := rfl

/-- Second coordinate of `sphereReflMap`. -/
@[simp, grind =] lemma sphereReflMap_apply_one (x : Vec3) : sphereReflMap x 1 = x 1 := rfl

/-- Third coordinate of `sphereReflMap`. -/
@[simp, grind =] lemma sphereReflMap_apply_two (x : Vec3) : sphereReflMap x 2 = -(x 2) := rfl

private noncomputable def sphereReflCLM : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := sphereReflMap
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_neg] }

private lemma norm_sphereReflMap (x : Vec3) : ‖sphereReflMap x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, sphereReflMap_apply_zero,
    sphereReflMap_apply_one, sphereReflMap_apply_two]; ring

private lemma sphereGrad_neg_coord2 (x : Vec3) (i : Fin 3) :
    sphereGrad (fun y : Vec3 ↦ -(y 2)) x i = -sphereGrad (fun y : Vec3 ↦ y 2) x i := by
  have hcp : ∀ j : Fin 3, coordPartialDeriv j (fun y : Vec3 ↦ -(y 2)) x =
      -(if j = 2 then (1 : ℝ) else 0) := fun j ↦ by
    rw [coordPartialDeriv_apply, show (fun y : Vec3 ↦ -(y 2)) =
      ⇑(-(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) from rfl, ContinuousLinearMap.fderiv]
    fin_cases j <;> simp
  simp only [sphereGrad_apply, hcp, coordPartialDeriv_coord_eq, Fin.sum_univ_three]; ring

private lemma sphereLaplacian_neg_coord2 (x : Vec3) :
    sphereLaplacian (fun y : Vec3 ↦ -(y 2)) x = 2 * x 2 := by
  have h1 : ∀ j : Fin 3, coordPartialDeriv j (fun y : Vec3 ↦ -(y 2)) =
      fun _ ↦ -(if j = 2 then (1 : ℝ) else 0) := fun j ↦ funext fun _ ↦ by
    rw [coordPartialDeriv_apply, show (fun w : Vec3 ↦ -(w 2)) =
      ⇑(-(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) from rfl, ContinuousLinearMap.fderiv]
    fin_cases j <;> simp
  rw [sphereLaplacian_apply]; simp [h1]

private lemma sphereVecGrad_sphereReflMap (i : Fin 3) (x : Vec3) :
    sphereVecGrad i sphereReflMap x = sphereReflMap (sphereVecGrad i sphereIdMap x) := by
  ext α; fin_cases α
  · simp [sphereVecGrad_apply, sphereIdMap_apply]
  · simp [sphereVecGrad_apply, sphereIdMap_apply]
  · simp only [Fin.reduceFinMk, sphereVecGrad_apply, sphereReflMap_apply_two, sphereIdMap_apply,
      sphereGrad_neg_coord2]

/-- The equatorial reflection `sphereReflMap` is a smooth spherical harmonic map. -/
theorem isSmoothSphereHarmonic_sphereReflMap : IsSmoothSphereHarmonic sphereReflMap := by
  rw [isSmoothSphereHarmonic_def]
  refine ⟨sphereReflCLM.contDiff.contDiffOn,
    fun z hz ↦ by rw [norm_sphereReflMap, mem_sphere_zero_iff_norm.mp hz], fun z hz ↦ ?_⟩
  have hgsq : sphereVecGradNormSq sphereReflMap z = 2 := by
    rw [sphereVecGradNormSq_apply]
    simp_rw [sphereVecGrad_sphereReflMap, norm_sphereReflMap, ← sphereVecGradNormSq_apply]
    exact sphereVecGradNormSq_sphereIdMap hz
  rw [sphereTension_apply, hgsq]
  ext α; fin_cases α
  · simp [sphereVecLaplacian_apply, sphereLaplacian_coord]
  · simp [sphereVecLaplacian_apply, sphereLaplacian_coord]
  · simp [sphereVecLaplacian_apply, sphereLaplacian_neg_coord2]

/-- The equatorial reflection `sphereReflMap` has vanishing holomorphic energy $E_\partial = 0$. -/
theorem sphereHolEnergy_sphereReflMap : sphereHolEnergy sphereReflMap = 0 := by
  have hae : ∀ᵐ z ∂sphereMeasure2, ∀ i : Fin 3,
      weakSphereGrad sphereReflMap i z.1 = sphereVecGrad i sphereReflMap z.1 :=
    ae_all_iff.mpr fun i ↦ weakSphereGrad_ae_eq_sphereVecGrad isOpen_univ (Set.subset_univ _)
      sphereReflCLM.contDiff.contDiffOn i
  rw [sphereHolEnergy_def, integral_congr_ae (hae.mono fun z hz ↦ Finset.sum_eq_zero fun i _ ↦ ?_),
    integral_zero, mul_zero]
  have hn := (mem_sphere_zero_one_three_iff z.1).mp z.2
  rw [show weakSphereGrad sphereReflMap i z.1 -
      crossProd3 (sphereReflMap z.1) (sphereAngDeriv sphereReflMap i z.1) = 0 by
    ext α; (fin_cases i <;> fin_cases α <;>
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        sphereReflMap_apply_zero, sphereReflMap_apply_one, sphereReflMap_apply_two,
        sphereAngDeriv_zero, sphereAngDeriv_one, sphereAngDeriv_two,
        crossProd3_apply_zero, crossProd3_apply_one, crossProd3_apply_two, hz,
        sphereVecGrad_sphereReflMap, sphereVecGrad_apply, sphereIdMap_apply, sphereGrad_coord,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq] <;>
      ring_nf) <;> linarith, norm_zero, zero_pow two_ne_zero]

/-- The equatorial reflection `sphereReflMap` has Dirichlet energy $4\pi$. -/
theorem sphereDirichletEnergy_sphereReflMap :
    sphereDirichletEnergy sphereReflMap = 4 * Real.pi := by
  have hae : ∀ᵐ z ∂sphereMeasure2, ∀ i : Fin 3,
      weakSphereGrad sphereReflMap i z.1 = sphereVecGrad i sphereReflMap z.1 :=
    ae_all_iff.mpr fun i ↦ weakSphereGrad_ae_eq_sphereVecGrad isOpen_univ (Set.subset_univ _)
      sphereReflCLM.contDiff.contDiffOn i
  have hae2 : (fun z : Metric.sphere (0 : Vec3) 1 ↦ ∑ i : Fin 3,
      ‖weakSphereGrad sphereReflMap i z.1‖ ^ 2) =ᵐ[sphereMeasure2] fun _ ↦ (2 : ℝ) :=
    hae.mono fun z hz ↦ by
      dsimp only
      simp_rw [hz, sphereVecGrad_sphereReflMap, norm_sphereReflMap, ← sphereVecGradNormSq_apply]
      exact sphereVecGradNormSq_sphereIdMap z.2
  rw [sphereDirichletEnergy_def, integral_congr_ae hae2, integral_sphereMeasure2_const]; ring

/-- The equatorial reflection `sphereReflMap` has anti-holomorphic energy
$E_{\bar{\partial}}(\omega_{\mathrm{refl}}) = 4\pi$. -/
theorem sphereAntiHolEnergy_sphereReflMap : sphereAntiHolEnergy sphereReflMap = 4 * Real.pi := by
  linarith [sphereDirichletEnergy_eq_hol_add_antiHol
    isSmoothSphereHarmonic_sphereReflMap.memSphereMapH1,
    sphereDirichletEnergy_sphereReflMap, sphereHolEnergy_sphereReflMap]

/-- The equatorial reflection `sphereReflMap` has Jacobian integral
$\mathcal{J}_{\mathbb{S}^2}(\omega_{\mathrm{refl}}) = -4\pi$. -/
theorem sphereJacobianIntegral_sphereReflMap :
    sphereJacobianIntegral sphereReflMap = -(4 * Real.pi) := by
  rw [sphereJacobianIntegral_eq_hol_sub_antiHol isSmoothSphereHarmonic_sphereReflMap.memSphereMapH1,
    sphereHolEnergy_sphereReflMap, sphereAntiHolEnergy_sphereReflMap, zero_sub]

/-! ### Private real partial derivatives on $\mathbb{C}$ and stereographic geometry -/

section ChiralityProof

private noncomputable abbrev W0 : Set Vec3 := ({(0 : Vec3)}ᶜ : Set Vec3)

private lemma isOpen_W0 : IsOpen W0 := isClosed_singleton.isOpen_compl

private noncomputable def pderivDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℂ) (f : ℂ → E) (z : ℂ) : E := fderiv ℝ f z v

local notation "pderivX" => pderivDir 1

local notation "pderivY" => pderivDir Complex.I

private lemma contDiffOn_pderivDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℂ) {k : ℕ} {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E}
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f U) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (pderivDir v f) U :=
  (ContinuousLinearMap.apply ℝ E v).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hU (m := (k : WithTop ℕ∞)) (by norm_cast))

private lemma contDiff_pderivDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℂ) {f : ℂ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pderivDir v f) :=
  (ContinuousLinearMap.apply ℝ E v).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))

private lemma pderiv_comm_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} (hf : ContDiffOn ℝ 2 f U) {z : ℂ} (hz : z ∈ U) :
    pderivX (pderivY f) z = pderivY (pderivX f) z := by
  have hca : ContDiffAt ℝ 2 f z := hf.contDiffAt (hU.mem_nhds hz)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hca.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have hclm : ∀ v : ℂ, HasFDerivAt (fun w ↦ fderiv ℝ f w v)
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ f) z)) z := fun v ↦ by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp z hdf.hasFDerivAt
  rw [show pderivDir Complex.I f = fun w ↦ fderiv ℝ f w Complex.I from rfl,
    show pderivDir 1 f = fun w ↦ fderiv ℝ f w 1 from rfl, pderivDir, pderivDir,
    (hclm Complex.I).fderiv, (hclm 1).fderiv]
  exact (hca.isSymmSndFDerivAt (by simp) Complex.I 1).symm

private lemma pderivX_re (z : ℂ) : pderivX Complex.re z = 1 := by
  rw [pderivDir, show Complex.re = ⇑Complex.reCLM from rfl, Complex.reCLM.fderiv]; simp

private lemma pderivY_re (z : ℂ) : pderivY Complex.re z = 0 := by
  rw [pderivDir, show Complex.re = ⇑Complex.reCLM from rfl, Complex.reCLM.fderiv]; simp

private lemma pderivX_im (z : ℂ) : pderivX Complex.im z = 0 := by
  rw [pderivDir, show Complex.im = ⇑Complex.imCLM from rfl, Complex.imCLM.fderiv]; simp

private lemma pderivY_im (z : ℂ) : pderivY Complex.im z = 1 := by
  rw [pderivDir, show Complex.im = ⇑Complex.imCLM from rfl, Complex.imCLM.fderiv]; simp

private lemma pderivDir_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℂ) (c : E) (z : ℂ) : pderivDir v (fun _ ↦ c) z = 0 := by simp [pderivDir]

private lemma pderivDir_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℂ)
    {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pderivDir v (fun w ↦ f w + g w) z = pderivDir v f z + pderivDir v g z := by
  simp [pderivDir, fderiv_fun_add hf hg]

private lemma pderivDir_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℂ)
    {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pderivDir v (fun w ↦ f w - g w) z = pderivDir v f z - pderivDir v g z := by
  simp [pderivDir, fderiv_fun_sub hf hg]

private lemma pderivDir_mul (v : ℂ) {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pderivDir v (fun w ↦ f w * g w) z = f z * pderivDir v g z + g z * pderivDir v f z := by
  simp [pderivDir, fderiv_fun_mul hf hg, smul_eq_mul]

private lemma pderivDir_const_mul (v : ℂ) (c : ℝ) {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) : pderivDir v (fun w ↦ c * f w) z = c * pderivDir v f z := by
  rw [pderivDir_mul v (differentiableAt_const c) hf, pderivDir_const, mul_zero, add_zero]

private lemma pderivDir_sq (v : ℂ) {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    pderivDir v (fun w ↦ f w ^ 2) z = 2 * f z * pderivDir v f z := by
  rw [show (fun w ↦ f w ^ 2) = fun w ↦ f w * f w from funext fun _ ↦ sq _,
    pderivDir_mul v hf hf]; ring

private lemma pderivDir_div (v : ℂ) {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hg0 : g z ≠ 0) :
    pderivDir v (fun w ↦ f w / g w) z =
      (pderivDir v f z * g z - f z * pderivDir v g z) / g z ^ 2 := by
  have hdiv : DifferentiableAt ℝ (fun w ↦ f w / g w) z := by
    simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hg0)
  have hev : (fun w ↦ (f w / g w) * g w) =ᶠ[𝓝 z] f :=
    (hg.continuousAt.eventually_ne hg0).mono fun _ hw ↦ div_mul_cancel₀ _ hw
  have h1 : pderivDir v f z =
      (f z / g z) * pderivDir v g z + g z * pderivDir v (fun w ↦ f w / g w) z := by
    rw [pderivDir, ← hev.fderiv_eq]; exact pderivDir_mul v hdiv hg
  field_simp [hg0] at h1 ⊢; linarith

private lemma pderivDir_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℂ)
    {c : ℂ → ℝ} {f : ℂ → E} {z : ℂ} (hc : DifferentiableAt ℝ c z) (hf : DifferentiableAt ℝ f z) :
    pderivDir v (fun w ↦ c w • f w) z = c z • pderivDir v f z + pderivDir v c z • f z := by
  change (fderiv ℝ (c • f) z) v = _
  rw [(hc.hasFDerivAt.smul hf.hasFDerivAt).fderiv]; simp [pderivDir]

private lemma pderivDir_inner (v : ℂ) {f g : ℂ → Vec3} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pderivDir v (fun w ↦ ⟪f w, g w⟫) z = ⟪f z, pderivDir v g z⟫ + ⟪pderivDir v f z, g z⟫ := by
  rw [pderivDir, (hf.hasFDerivAt.inner ℝ hg.hasFDerivAt).fderiv]; simp [pderivDir]

private lemma pderivDir_finset_sum {ι : Type*} (v : ℂ) (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    pderivDir v (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, pderivDir v (f i) z := by
  simp_rw [pderivDir]; rw [fderiv_fun_sum hf, FunLike.coe_sum, Finset.sum_apply]

private lemma pderivDir_proj (v : ℂ) (f : ℂ → Vec3) (i : Fin 3) (z : ℂ)
    (hf : DifferentiableAt ℝ f z) : pderivDir v (fun w ↦ f w i) z = pderivDir v f z i := by
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f) z v = _
  rw [fderiv_comp z (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hf,
    (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv]; rfl

private lemma hasFDerivAt_complexMk {U V : ℂ → ℝ} {z : ℂ}
    (hU : DifferentiableAt ℝ U z) (hV : DifferentiableAt ℝ V z) :
    HasFDerivAt (fun w ↦ (U w : ℂ) + (V w : ℂ) * Complex.I)
      ((fderiv ℝ U z).smulRight (1 : ℂ) + (fderiv ℝ V z).smulRight Complex.I) z := by
  have heq : (fun w ↦ (U w : ℂ) + (V w : ℂ) * Complex.I) =
      fun w ↦ U w • (1 : ℂ) + V w • Complex.I := funext fun w ↦ by simp [Complex.real_smul]
  rw [heq]
  exact (hU.hasFDerivAt.smul_const (1 : ℂ)).add (hV.hasFDerivAt.smul_const Complex.I)

/-- Cauchy–Riemann criterion for `φ(z) = U(z) + i V(z) : ℂ → ℂ`. -/
private lemma differentiableAt_complex_of_cauchyRiemann {U V : ℂ → ℝ} {z : ℂ}
    (hU : DifferentiableAt ℝ U z) (hV : DifferentiableAt ℝ V z)
    (hcr1 : pderivX U z = pderivY V z) (hcr2 : pderivY U z = -(pderivX V z)) :
    DifferentiableAt ℂ (fun w ↦ (U w : ℂ) + (V w : ℂ) * Complex.I) z := by
  have hf := hasFDerivAt_complexMk hU hV
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hf.differentiableAt, ?_⟩
  dsimp [pderivDir] at hcr1 hcr2
  rw [hf.fderiv]
  apply Complex.ext <;> simp [Complex.real_smul, hcr1, hcr2]

/-! ### Stereographic parameterization $\sigma : \mathbb{C} \to \mathbb{S}^2 \setminus \{-e_3\}$ -/

private noncomputable def stereoDenom (z : ℂ) : ℝ := 1 + z.re ^ 2 + z.im ^ 2

private lemma stereoDenom_ge_one (z : ℂ) : 1 ≤ stereoDenom z := by
  dsimp [stereoDenom]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma stereoDenom_pos (z : ℂ) : 0 < stereoDenom z :=
  zero_lt_one.trans_le (stereoDenom_ge_one z)

private lemma contDiff_stereoDenom : ContDiff ℝ ∞ stereoDenom :=
  (contDiff_const.add (Complex.reCLM.contDiff.pow 2)).add (Complex.imCLM.contDiff.pow 2)

private noncomputable def stereo (z : ℂ) : Vec3 :=
  WithLp.toLp 2
    ![2 * z.re / stereoDenom z, 2 * z.im / stereoDenom z,
      (1 - z.re ^ 2 - z.im ^ 2) / stereoDenom z]

private lemma contDiff_stereo : ContDiff ℝ ∞ stereo := by
  have hd : ∀ z, stereoDenom z ≠ 0 := fun z ↦ (stereoDenom_pos z).ne'
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (contDiff_const.mul Complex.reCLM.contDiff).div contDiff_stereoDenom hd
  · exact (contDiff_const.mul Complex.imCLM.contDiff).div contDiff_stereoDenom hd
  · exact ((contDiff_const.sub (Complex.reCLM.contDiff.pow 2)).sub
      (Complex.imCLM.contDiff.pow 2)).div contDiff_stereoDenom hd

private lemma stereo_mem_sphere (z : ℂ) : stereo z ∈ Metric.sphere (0 : Vec3) 1 := by
  rw [mem_sphere_zero_one_three_iff]
  have hd : stereoDenom z ≠ 0 := (stereoDenom_pos z).ne'
  dsimp [stereo, stereoDenom]; field_simp [hd]; ring

private lemma stereo_mem_W0 (z : ℂ) : stereo z ∈ W0 :=
  sphere_subset_compl_zero (stereo_mem_sphere z)

private lemma pderivDir_stereoDenom (v : ℂ) (z : ℂ) :
    pderivDir v stereoDenom z = 2 * z.re * pderivDir v Complex.re z +
      2 * z.im * pderivDir v Complex.im z := by
  have hre : DifferentiableAt ℝ Complex.re z := Complex.reCLM.differentiableAt
  have him : DifferentiableAt ℝ Complex.im z := Complex.imCLM.differentiableAt
  rw [show stereoDenom = fun w : ℂ ↦ 1 + w.re ^ 2 + w.im ^ 2 from rfl,
    pderivDir_add v ((differentiableAt_const _).fun_add (hre.fun_pow 2)) (him.fun_pow 2),
    pderivDir_add v (differentiableAt_const _) (hre.fun_pow 2), pderivDir_const,
    pderivDir_sq v hre, pderivDir_sq v him]
  ring

private lemma pderivDir_stereo_coords (z : ℂ) :
    (pderivX stereo z 0 = 2 * (1 - z.re ^ 2 + z.im ^ 2) / stereoDenom z ^ 2 ∧
     pderivX stereo z 1 = -4 * z.re * z.im / stereoDenom z ^ 2 ∧
     pderivX stereo z 2 = -4 * z.re / stereoDenom z ^ 2) ∧
    (pderivY stereo z 0 = -4 * z.re * z.im / stereoDenom z ^ 2 ∧
     pderivY stereo z 1 = 2 * (1 + z.re ^ 2 - z.im ^ 2) / stereoDenom z ^ 2 ∧
     pderivY stereo z 2 = -4 * z.im / stereoDenom z ^ 2) := by
  have hs : DifferentiableAt ℝ stereo z := contDiff_stereo.differentiable (by simp) z
  have hd : DifferentiableAt ℝ stereoDenom z := contDiff_stereoDenom.differentiable (by simp) z
  have hd0 : stereoDenom z ≠ 0 := (stereoDenom_pos z).ne'
  have hre : DifferentiableAt ℝ Complex.re z := Complex.reCLM.differentiableAt
  have him : DifferentiableAt ℝ Complex.im z := Complex.imCLM.differentiableAt
  have hd_sub : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w.re ^ 2 - w.im ^ 2) z :=
    ((differentiableAt_const (1 : ℝ)).fun_sub (hre.fun_pow 2)).fun_sub (him.fun_pow 2)
  have hdir_d : ∀ (v : ℂ), pderivDir v stereoDenom z =
      2 * z.re * pderivDir v Complex.re z + 2 * z.im * pderivDir v Complex.im z :=
    fun v ↦ pderivDir_stereoDenom v z
  have h1 : ∀ (v : ℂ) (c : ℝ) (g : ℂ → ℝ) (hg : DifferentiableAt ℝ g z),
      pderivDir v (fun w ↦ (c * g w) / stereoDenom w) z =
        (c * pderivDir v g z * stereoDenom z - c * g z * pderivDir v stereoDenom z) /
          stereoDenom z ^ 2 := fun v c g hg ↦ by
    rw [pderivDir_div v (hg.const_mul c) hd hd0, pderivDir_const_mul v c hg]
  have h2 : ∀ (v : ℂ), pderivDir v (fun w ↦ (1 - w.re ^ 2 - w.im ^ 2) / stereoDenom w) z =
      ((-(2 * z.re * pderivDir v Complex.re z + 2 * z.im * pderivDir v Complex.im z)) *
          stereoDenom z - (1 - z.re ^ 2 - z.im ^ 2) * pderivDir v stereoDenom z) /
        stereoDenom z ^ 2 := fun v ↦ by
    rw [pderivDir_div v hd_sub hd hd0,
      pderivDir_sub v ((differentiableAt_const _).fun_sub (hre.fun_pow 2)) (him.fun_pow 2),
      pderivDir_sub v (differentiableAt_const _) (hre.fun_pow 2), pderivDir_const,
      pderivDir_sq v hre, pderivDir_sq v him]; ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [← pderivDir_proj 1 stereo 0 z hs,
      show (fun w ↦ stereo w 0) = fun w ↦ (2 * w.re) / stereoDenom w from rfl,
      h1 1 2 Complex.re hre, hdir_d 1, pderivX_re, pderivX_im]
    dsimp [stereoDenom]; ring
  · rw [← pderivDir_proj 1 stereo 1 z hs,
      show (fun w ↦ stereo w 1) = fun w ↦ (2 * w.im) / stereoDenom w from rfl,
      h1 1 2 Complex.im him, hdir_d 1, pderivX_im, pderivX_re]
    dsimp [stereoDenom]; ring
  · rw [← pderivDir_proj 1 stereo 2 z hs,
      show (fun w ↦ stereo w 2) = fun w ↦ (1 - w.re ^ 2 - w.im ^ 2) / stereoDenom w from rfl,
      h2 1, hdir_d 1, pderivX_re, pderivX_im]
    dsimp [stereoDenom]; ring
  · rw [← pderivDir_proj Complex.I stereo 0 z hs,
      show (fun w ↦ stereo w 0) = fun w ↦ (2 * w.re) / stereoDenom w from rfl,
      h1 Complex.I 2 Complex.re hre, hdir_d Complex.I, pderivY_re, pderivY_im]
    dsimp [stereoDenom]; ring
  · rw [← pderivDir_proj Complex.I stereo 1 z hs,
      show (fun w ↦ stereo w 1) = fun w ↦ (2 * w.im) / stereoDenom w from rfl,
      h1 Complex.I 2 Complex.im him, hdir_d Complex.I, pderivY_im, pderivY_re]
    dsimp [stereoDenom]; ring
  · rw [← pderivDir_proj Complex.I stereo 2 z hs,
      show (fun w ↦ stereo w 2) = fun w ↦ (1 - w.re ^ 2 - w.im ^ 2) / stereoDenom w from rfl,
      h2 Complex.I, hdir_d Complex.I, pderivY_re, pderivY_im]
    dsimp [stereoDenom]; ring

private lemma stereo_frame_identities (z : ℂ) :
    ‖pderivX stereo z‖ ^ 2 = 4 / stereoDenom z ^ 2 ∧
    ‖pderivY stereo z‖ ^ 2 = 4 / stereoDenom z ^ 2 ∧
    ⟪pderivX stereo z, pderivY stereo z⟫ = 0 ∧
    ⟪stereo z, pderivX stereo z⟫ = 0 ∧
    ⟪stereo z, pderivY stereo z⟫ = 0 ∧
    crossProd3 (stereo z) (pderivX stereo z) = pderivY stereo z ∧
    crossProd3 (stereo z) (pderivY stereo z) = -(pderivX stereo z) := by
  obtain ⟨⟨hx0, hx1, hx2⟩, ⟨hy0, hy1, hy2⟩⟩ := pderivDir_stereo_coords z
  have hd : stereoDenom z ≠ 0 := (stereoDenom_pos z).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first
      | (rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
          hx0, hx1, hx2, hy0, hy1, hy2])
      | (rw [PiLp.inner_apply]; simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
          hx0, hx1, hx2, hy0, hy1, hy2, stereo])
      | (ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          crossProd3_apply_zero, crossProd3_apply_one, crossProd3_apply_two, PiLp.neg_apply,
          hx0, hx1, hx2, hy0, hy1, hy2, stereo, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val])) <;>
    (dsimp [stereoDenom] at hd ⊢; field_simp [hd]; ring)

private lemma stereo_completeness (z : ℂ) (i k : Fin 3) :
    (stereoDenom z / 2) ^ 2 *
        (pderivX stereo z i * pderivX stereo z k + pderivY stereo z i * pderivY stereo z k) +
      stereo z i * stereo z k = if i = k then 1 else 0 := by
  obtain ⟨⟨hx0, hx1, hx2⟩, ⟨hy0, hy1, hy2⟩⟩ := pderivDir_stereo_coords z
  have hd : stereoDenom z ≠ 0 := (stereoDenom_pos z).ne'
  fin_cases i <;> fin_cases k <;>
    (simp [hx0, hx1, hx2, hy0, hy1, hy2, stereo]; dsimp [stereoDenom] at hd ⊢; field_simp [hd];
      ring)

private lemma stereo_laplacian_coord (z : ℂ) (i : Fin 3) :
    pderivX (pderivX (fun w ↦ stereo w i)) z + pderivY (pderivY (fun w ↦ stereo w i)) z =
      -(8 / stereoDenom z ^ 2) * stereo z i := by
  have hdx : ∀ w, pderivX (fun ζ ↦ stereo ζ i) w = pderivX stereo w i := fun w ↦
    pderivDir_proj 1 stereo i w (contDiff_stereo.differentiable (by simp) w)
  have hdy : ∀ w, pderivY (fun ζ ↦ stereo ζ i) w = pderivY stereo w i := fun w ↦
    pderivDir_proj Complex.I stereo i w (contDiff_stereo.differentiable (by simp) w)
  rw [funext hdx, funext hdy]
  have hd : DifferentiableAt ℝ stereoDenom z := contDiff_stereoDenom.differentiable (by simp) z
  have hd2 : DifferentiableAt ℝ (fun w ↦ stereoDenom w ^ 2) z := hd.fun_pow 2
  have hd0 : stereoDenom z ≠ 0 := (stereoDenom_pos z).ne'
  have hd20 : stereoDenom z ^ 2 ≠ 0 := pow_ne_zero 2 hd0
  have hre : DifferentiableAt ℝ Complex.re z := Complex.reCLM.differentiableAt
  have him : DifferentiableAt ℝ Complex.im z := Complex.imCLM.differentiableAt
  have hdx_d2 : pderivDir 1 (fun w ↦ stereoDenom w ^ 2) z = 4 * z.re * stereoDenom z := by
    rw [pderivDir_sq 1 hd, pderivDir_stereoDenom, pderivX_re, pderivX_im]; ring
  have hdy_d2 : pderivDir Complex.I (fun w ↦ stereoDenom w ^ 2) z = 4 * z.im * stereoDenom z := by
    rw [pderivDir_sq Complex.I hd, pderivDir_stereoDenom, pderivY_re, pderivY_im]; ring
  have hcross : ∀ v : ℂ, pderivDir v (fun w ↦ (-4 * w.re * w.im) / stereoDenom w ^ 2) z =
      ((-4 * z.re * pderivDir v Complex.im z - 4 * z.im * pderivDir v Complex.re z) *
        stereoDenom z ^ 2 - (-4 * z.re * z.im) * pderivDir v (fun w ↦ stereoDenom w ^ 2) z) /
        (stereoDenom z ^ 2) ^ 2 := fun v ↦ by
    rw [pderivDir_div v ((hre.const_mul (-4)).fun_mul him) hd2 hd20,
      pderivDir_mul v (hre.const_mul (-4)) him, pderivDir_const_mul v (-4) hre]; ring
  have hdiag : ∀ (v : ℂ) (s : ℝ), s ^ 2 = 1 →
      pderivDir v (fun w ↦ 2 * (1 - s * w.re ^ 2 + s * w.im ^ 2) / stereoDenom w ^ 2) z =
      (2 * (-2 * s * z.re * pderivDir v Complex.re z +
          2 * s * z.im * pderivDir v Complex.im z) * stereoDenom z ^ 2 -
        2 * (1 - s * z.re ^ 2 + s * z.im ^ 2) * pderivDir v (fun w ↦ stereoDenom w ^ 2) z) /
        (stereoDenom z ^ 2) ^ 2 := fun v s _ ↦ by
    have ha := ((differentiableAt_const (1 : ℝ)).fun_sub ((hre.fun_pow 2).const_mul s)).fun_add
      ((him.fun_pow 2).const_mul s)
    rw [pderivDir_div v (ha.const_mul 2) hd2 hd20, pderivDir_const_mul v 2 ha,
      pderivDir_add v ((differentiableAt_const _).fun_sub ((hre.fun_pow 2).const_mul s))
        ((him.fun_pow 2).const_mul s),
      pderivDir_sub v (differentiableAt_const _) ((hre.fun_pow 2).const_mul s), pderivDir_const,
      pderivDir_const_mul v s (hre.fun_pow 2), pderivDir_const_mul v s (him.fun_pow 2),
      pderivDir_sq v hre, pderivDir_sq v him]; ring
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [funext fun w ↦ (pderivDir_stereo_coords w).1.1,
      funext fun w ↦ (pderivDir_stereo_coords w).2.1,
      show (fun w ↦ 2 * (1 - w.re ^ 2 + w.im ^ 2) / stereoDenom w ^ 2) =
        fun w ↦ 2 * (1 - (1 : ℝ) * w.re ^ 2 + (1 : ℝ) * w.im ^ 2) / stereoDenom w ^ 2 from by
        funext w; ring,
      hdiag 1 1 (one_pow 2), hcross Complex.I, hdx_d2, hdy_d2, pderivX_re, pderivX_im,
      pderivY_re, pderivY_im]
    dsimp [stereo, stereoDenom] at hd0 ⊢; field_simp [hd0]; ring
  · simp only [Fin.mk_one]
    rw [funext fun w ↦ (pderivDir_stereo_coords w).1.2.1,
      funext fun w ↦ (pderivDir_stereo_coords w).2.2.1,
      show (fun w ↦ 2 * (1 + w.re ^ 2 - w.im ^ 2) / stereoDenom w ^ 2) =
        fun w ↦ 2 * (1 - (-1 : ℝ) * w.re ^ 2 + (-1 : ℝ) * w.im ^ 2) / stereoDenom w ^ 2 from by
        funext w; ring,
      hcross 1, hdiag Complex.I (-1) (by norm_num), hdx_d2, hdy_d2, pderivX_re, pderivX_im,
      pderivY_re, pderivY_im]
    dsimp [stereo, stereoDenom] at hd0 ⊢; field_simp [hd0]; ring
  · simp only [Fin.reduceFinMk]
    rw [funext fun w ↦ (pderivDir_stereo_coords w).1.2.2,
      funext fun w ↦ (pderivDir_stereo_coords w).2.2.2,
      pderivDir_div 1 (hre.const_mul (-4)) hd2 hd20,
      pderivDir_div Complex.I (him.const_mul (-4)) hd2 hd20,
      pderivDir_const_mul 1 (-4) hre, pderivDir_const_mul Complex.I (-4) him,
      hdx_d2, hdy_d2, pderivX_re, pderivY_im]
    dsimp [stereo, stereoDenom] at hd0 ⊢; field_simp [hd0]; ring

/-! ### Chain rule between `sphereGrad` / `sphereLaplacian` and stereographic coordinates -/

private lemma clm_apply_vec3 (L : Vec3 →L[ℝ] ℝ) (v : Vec3) :
    L v = ∑ i : Fin 3, v i * L (EuclideanSpace.single i 1) := by
  have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i 1 := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [hv]
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [L.map_smul, smul_eq_mul]

private lemma pderiv_comp_stereo_scalar {g : Vec3 → ℝ} (hg : ContDiffOn ℝ 1 g W0) (z : ℂ) :
    pderivX (g ∘ stereo) z = ∑ i : Fin 3, sphereGrad g (stereo z) i * pderivX stereo z i ∧
    pderivY (g ∘ stereo) z = ∑ i : Fin 3, sphereGrad g (stereo z) i * pderivY stereo z i := by
  have hgd : DifferentiableAt ℝ g (stereo z) :=
    (hg.contDiffAt (isOpen_W0.mem_nhds (stereo_mem_W0 z))).differentiableAt (by simp)
  have hsd : DifferentiableAt ℝ stereo z := contDiff_stereo.differentiable (by simp) z
  obtain ⟨_, _, _, hsx, hsy, _, _⟩ := stereo_frame_identities z
  have hdir : ∀ (v : ℂ), ⟪stereo z, pderivDir v stereo z⟫ = 0 →
      pderivDir v (g ∘ stereo) z =
        ∑ i : Fin 3, sphereGrad g (stereo z) i * pderivDir v stereo z i := fun v hv ↦ by
    rw [PiLp.inner_apply] at hv
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hv
    rw [pderivDir, fderiv_comp z hgd hsd, ContinuousLinearMap.comp_apply,
      clm_apply_vec3 (fderiv ℝ g (stereo z))]
    simp_rw [← coordPartialDeriv_apply, sphereGrad_apply, Fin.sum_univ_three]
    dsimp [pderivDir] at hv ⊢
    linear_combination (coordPartialDeriv 0 g (stereo z) * stereo z 0 +
      coordPartialDeriv 1 g (stereo z) * stereo z 1 +
      coordPartialDeriv 2 g (stereo z) * stereo z 2) * hv
  exact ⟨hdir 1 hsx, hdir Complex.I hsy⟩

private lemma sphereGrad_stereo_eq {g : Vec3 → ℝ} (hg : ContDiffOn ℝ 1 g W0) (z : ℂ) (k : Fin 3) :
    sphereGrad g (stereo z) k = (stereoDenom z / 2) ^ 2 *
      (pderivX (g ∘ stereo) z * pderivX stereo z k +
        pderivY (g ∘ stereo) z * pderivY stereo z k) := by
  obtain ⟨hx, hy⟩ := pderiv_comp_stereo_scalar hg z
  have htan := sphereGrad_inner_self g (stereo_mem_sphere z)
  rw [PiLp.inner_apply] at htan
  have hsum : ∑ i : Fin 3, sphereGrad g (stereo z) i *
      ((stereoDenom z / 2) ^ 2 *
        (pderivX stereo z i * pderivX stereo z k + pderivY stereo z i * pderivY stereo z k) +
      stereo z i * stereo z k) = sphereGrad g (stereo z) k := by
    simp_rw [stereo_completeness z _ k]; fin_cases k <;> simp [Fin.sum_univ_three]
  rw [hx, hy]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at htan hsum ⊢
  linear_combination -hsum + stereo z k * htan

private lemma sphereVecGrad_stereo_eq {d : Vec3 → Vec3} (hd : ContDiffOn ℝ 1 d W0) (z : ℂ)
    (k : Fin 3) :
    sphereVecGrad k d (stereo z) = (stereoDenom z / 2) ^ 2 •
      (pderivX stereo z k • pderivX (d ∘ stereo) z +
        pderivY stereo z k • pderivY (d ∘ stereo) z) := by
  have hf : DifferentiableAt ℝ (d ∘ stereo) z :=
    ((hd.contDiffAt (isOpen_W0.mem_nhds (stereo_mem_W0 z))).differentiableAt (by simp)).comp z
      (contDiff_stereo.differentiable (by simp) z)
  ext α
  have hdα : ContDiffOn ℝ 1 (fun y ↦ d y α) W0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp hd (Set.mapsTo_univ _ _)
  rw [sphereVecGrad_apply, sphereGrad_stereo_eq hdα z k, PiLp.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← pderivDir_proj 1 (d ∘ stereo) α z hf, ← pderivDir_proj Complex.I (d ∘ stereo) α z hf]
  rw [show (fun w ↦ (d ∘ stereo) w α) = ((fun y ↦ d y α) ∘ stereo) from rfl]; ring

private lemma norm_sq_pderiv_comp_stereo {d : Vec3 → Vec3} (hd : ContDiffOn ℝ 1 d W0) (z : ℂ) :
    ‖pderivX (d ∘ stereo) z‖ ^ 2 + ‖pderivY (d ∘ stereo) z‖ ^ 2 =
      (4 / stereoDenom z ^ 2) * sphereVecGradNormSq d (stereo z) := by
  have hden : stereoDenom z ≠ 0 := (stereoDenom_pos z).ne'
  obtain ⟨hnx, hny, hxy, _, _, _, _⟩ := stereo_frame_identities z
  rw [sphereVecGradNormSq_apply]
  have hsum : (∑ k : Fin 3, ‖sphereVecGrad k d (stereo z)‖ ^ 2) =
      (stereoDenom z / 2) ^ 2 *
        (‖pderivX (d ∘ stereo) z‖ ^ 2 + ‖pderivY (d ∘ stereo) z‖ ^ 2) := by
    simp_rw [sphereVecGrad_stereo_eq hd z, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Finset.mul_sum, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have hx_sum : (∑ k : Fin 3, pderivX stereo z k ^ 2) = 4 / stereoDenom z ^ 2 := by
      simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hnx
    have hy_sum : (∑ k : Fin 3, pderivY stereo z k ^ 2) = 4 / stereoDenom z ^ 2 := by
      simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hny
    have hxy_sum : (∑ k : Fin 3,
        2 * (pderivX stereo z k * (pderivY stereo z k *
          ⟪pderivX (d ∘ stereo) z, pderivY (d ∘ stereo) z⟫))) = 0 := by
      rw [PiLp.inner_apply] at hxy
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hxy ⊢
      linear_combination 2 * ⟪pderivX (d ∘ stereo) z, pderivY (d ∘ stereo) z⟫ * hxy
    rw [hx_sum, hy_sum, hxy_sum]; field_simp [hden]; ring
  rw [hsum]; field_simp [hden]; ring

private lemma laplacian_comp_stereo_scalar {g : Vec3 → ℝ} (hg : ContDiffOn ℝ 2 g W0) (z : ℂ) :
    pderivX (pderivX (g ∘ stereo)) z + pderivY (pderivY (g ∘ stereo)) z =
      (4 / stereoDenom z ^ 2) * sphereLaplacian g (stereo z) := by
  have hg1 : ContDiffOn ℝ 1 g W0 := hg.of_le (by norm_num)
  let h : Fin 3 → Vec3 → ℝ := fun k y ↦ sphereGrad g y k
  have hh1 : ∀ k, ContDiffOn ℝ 1 (h k) W0 := fun k ↦ contDiffOn_sphereGrad_c1 isOpen_W0 hg k
  have hhd : ∀ k, DifferentiableAt ℝ (h k ∘ stereo) z := fun k ↦
    (((hh1 k).contDiffAt (isOpen_W0.mem_nhds (stereo_mem_W0 z))).differentiableAt (by simp)).comp
      z (contDiff_stereo.differentiable (by simp) z)
  have hsdx : ∀ k, DifferentiableAt ℝ (fun w ↦ pderivX stereo w k) z := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp z
      ((contDiff_pderivDir 1 contDiff_stereo).differentiable (by simp) z)
  have hsdy : ∀ k, DifferentiableAt ℝ (fun w ↦ pderivY stereo w k) z := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp z
      ((contDiff_pderivDir Complex.I contDiff_stereo).differentiable (by simp) z)
  have hgx_eq : pderivX (g ∘ stereo) = fun w ↦ ∑ k : Fin 3, (h k ∘ stereo) w * pderivX stereo w k :=
    funext fun w ↦ (pderiv_comp_stereo_scalar hg1 w).1
  have hgy_eq : pderivY (g ∘ stereo) = fun w ↦ ∑ k : Fin 3, (h k ∘ stereo) w * pderivY stereo w k :=
    funext fun w ↦ (pderiv_comp_stereo_scalar hg1 w).2
  rw [hgx_eq, hgy_eq]
  rw [pderivDir_finset_sum 1 Finset.univ fun k _ ↦ (hhd k).fun_mul (hsdx k),
    pderivDir_finset_sum Complex.I Finset.univ fun k _ ↦ (hhd k).fun_mul (hsdy k),
    ← Finset.sum_add_distrib]
  have hterm : ∀ k : Fin 3,
      pderivDir 1 (fun w ↦ (h k ∘ stereo) w * pderivX stereo w k) z +
        pderivDir Complex.I (fun w ↦ (h k ∘ stereo) w * pderivY stereo w k) z =
      (4 / stereoDenom z ^ 2) * sphereGrad (h k) (stereo z) k -
        (8 / stereoDenom z ^ 2) * (h k (stereo z) * stereo z k) := fun k ↦ by
    rw [pderivDir_mul 1 (hhd k) (hsdx k), pderivDir_mul Complex.I (hhd k) (hsdy k)]
    have hlap_s := stereo_laplacian_coord z k
    have hsx_proj : (fun w ↦ pderivX stereo w k) = pderivX (fun w ↦ stereo w k) :=
      funext fun w ↦ (pderivDir_proj 1 stereo k w (contDiff_stereo.differentiable (by simp) w)).symm
    have hsy_proj : (fun w ↦ pderivY stereo w k) = pderivY (fun w ↦ stereo w k) :=
      funext fun w ↦
        (pderivDir_proj Complex.I stereo k w (contDiff_stereo.differentiable (by simp) w)).symm
    rw [hsx_proj, hsy_proj]
    have hsg' : pderivX (h k ∘ stereo) z * pderivX stereo z k +
        pderivY (h k ∘ stereo) z * pderivY stereo z k =
        (4 / stereoDenom z ^ 2) * sphereGrad (h k) (stereo z) k := by
      rw [sphereGrad_stereo_eq (hh1 k) z k]; field_simp [(stereoDenom_pos z).ne']; ring
    dsimp only [Function.comp_apply] at hsg' ⊢
    linear_combination h k (stereo z) * hlap_s + hsg'
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sphereLaplacian_eq_sum_sphereGrad_on_sphere isOpen_W0 hg (stereo_mem_W0 z)
      (stereo_mem_sphere z)]
  have htan := sphereGrad_inner_self g (stereo_mem_sphere z)
  rw [PiLp.inner_apply] at htan
  have htan0 : (∑ k : Fin 3, h k (stereo z) * stereo z k) = 0 := by
    simp only [h, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at htan ⊢; linarith
  rw [htan0, mul_zero, sub_zero]

private lemma harmonic_planar_pde {d : Vec3 → Vec3} (hd : IsSmoothSphereHarmonic d) :
    let f : ℂ → Vec3 := d ∘ stereo
    ContDiff ℝ ∞ f ∧
    (∀ z : ℂ, ‖f z‖ = 1) ∧
    (∀ z : ℂ, pderivX (pderivX f) z + pderivY (pderivY f) z +
      (‖pderivX f z‖ ^ 2 + ‖pderivY f z‖ ^ 2) • f z = 0) := by
  intro f
  obtain ⟨hd_cd, hd_norm, hd_ten⟩ := (isSmoothSphereHarmonic_def d).mp hd
  have hcf : ContDiff ℝ ∞ f := hd_cd.comp_contDiff contDiff_stereo stereo_mem_W0
  refine ⟨hcf, fun z ↦ hd_norm (stereo z) (stereo_mem_sphere z), fun z ↦ ?_⟩
  have hdfx : DifferentiableAt ℝ (pderivX f) z :=
    (contDiff_pderivDir 1 hcf).differentiable (by simp) z
  have hdfy : DifferentiableAt ℝ (pderivY f) z :=
    (contDiff_pderivDir Complex.I hcf).differentiable (by simp) z
  rw [norm_sq_pderiv_comp_stereo (hd_cd.of_le (by simp)) z]
  ext α
  have hdα : ContDiffOn ℝ 2 (fun y ↦ d y α) W0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp (hd_cd.of_le (by simp))
      (Set.mapsTo_univ _ _)
  have hpx : pderivX (fun w ↦ f w α) = fun w ↦ pderivX f w α :=
    funext fun w ↦ pderivDir_proj 1 f α w (hcf.differentiable (by simp) w)
  have hpy : pderivY (fun w ↦ f w α) = fun w ↦ pderivY f w α :=
    funext fun w ↦ pderivDir_proj Complex.I f α w (hcf.differentiable (by simp) w)
  have hpxx : pderivX (pderivX f) z α = pderivX (pderivX (fun w ↦ f w α)) z := by
    rw [← pderivDir_proj 1 (pderivX f) α z hdfx, hpx]
  have hpyy : pderivY (pderivY f) z α = pderivY (pderivY (fun w ↦ f w α)) z := by
    rw [← pderivDir_proj Complex.I (pderivY f) α z hdfy, hpy]
  have hlap := laplacian_comp_stereo_scalar hdα z
  have hten := congrArg (fun v : Vec3 ↦ v α) (hd_ten (stereo z) (stereo_mem_sphere z))
  simp only [sphereTension_apply, sphereVecLaplacian_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.zero_apply] at hten
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hpxx, hpyy]
  change pderivX (pderivX ((fun y ↦ d y α) ∘ stereo)) z +
      pderivY (pderivY ((fun y ↦ d y α) ∘ stereo)) z +
      4 / stereoDenom z ^ 2 * sphereVecGradNormSq d (stereo z) * d (stereo z) α = 0
  rw [hlap]; linear_combination (4 / stereoDenom z ^ 2) * hten

/-! ### Step A: Vanishing of the Hopf differential via Liouville's theorem -/

private lemma unit_map_pderiv_orth {f : ℂ → Vec3} (hcf : ContDiff ℝ ∞ f)
    (hnorm : ∀ z : ℂ, ‖f z‖ = 1) (z : ℂ) :
    ⟪f z, pderivX f z⟫ = 0 ∧ ⟪f z, pderivY f z⟫ = 0 := by
  have hc : (fun ζ ↦ ⟪f ζ, f ζ⟫) = fun _ ↦ (1 : ℝ) := funext fun ζ ↦ by
    rw [real_inner_self_eq_norm_sq, hnorm ζ, one_pow]
  have hdf := hcf.differentiable (by simp) z
  have hdx := congrArg (fun g ↦ pderivX g z) hc
  rw [pderivDir_inner 1 hdf hdf, pderivDir_const, real_inner_comm (f z) (pderivX f z)] at hdx
  have hdy := congrArg (fun g ↦ pderivY g z) hc
  rw [pderivDir_inner Complex.I hdf hdf, pderivDir_const,
    real_inner_comm (f z) (pderivY f z)] at hdy
  exact ⟨by linarith, by linarith⟩

private lemma planar_weak_conformality {d : Vec3 → Vec3} (hd : IsSmoothSphereHarmonic d) (z : ℂ) :
    let f : ℂ → Vec3 := d ∘ stereo
    ‖pderivX f z‖ ^ 2 = ‖pderivY f z‖ ^ 2 ∧ ⟪pderivX f z, pderivY f z⟫ = 0 := by
  set f : ℂ → Vec3 := d ∘ stereo
  obtain ⟨hcf, hnorm, hpde⟩ := harmonic_planar_pde hd
  let U : ℂ → ℝ := fun w ↦ ⟪pderivX f w, pderivX f w⟫ - ⟪pderivY f w, pderivY f w⟫
  let V : ℂ → ℝ := fun w ↦ -(2 * ⟪pderivX f w, pderivY f w⟫)
  let Φ : ℂ → ℂ := fun w ↦ (U w : ℂ) + (V w : ℂ) * Complex.I
  have hcfx : ContDiff ℝ ∞ (pderivX f) := contDiff_pderivDir 1 hcf
  have hcfy : ContDiff ℝ ∞ (pderivY f) := contDiff_pderivDir Complex.I hcf
  have hcomm : ∀ w, pderivX (pderivY f) w = pderivY (pderivX f) w := fun w ↦
    pderiv_comm_on isOpen_univ (hcf.contDiffOn.of_le (by simp)) (Set.mem_univ w)
  have hΦ_hol : Differentiable ℂ Φ := fun w ↦ by
    obtain ⟨hfx_o, hfy_o⟩ := unit_map_pderiv_orth hcf hnorm w
    have hlx : ⟪pderivX (pderivX f) w + pderivY (pderivY f) w, pderivX f w⟫ = 0 := by
      have h0 := congrArg (fun v ↦ ⟪v, pderivX f w⟫) (hpde w)
      rwa [inner_add_left, real_inner_smul_left, hfx_o, mul_zero, add_zero, inner_zero_left] at h0
    have hly : ⟪pderivX (pderivX f) w + pderivY (pderivY f) w, pderivY f w⟫ = 0 := by
      have h0 := congrArg (fun v ↦ ⟪v, pderivY f w⟫) (hpde w)
      rwa [inner_add_left, real_inner_smul_left, hfy_o, mul_zero, add_zero, inner_zero_left] at h0
    have hdfx := hcfx.differentiable (by simp) w
    have hdfy := hcfy.differentiable (by simp) w
    have hU_diff : DifferentiableAt ℝ U w := (hdfx.inner ℝ hdfx).fun_sub (hdfy.inner ℝ hdfy)
    have hV_diff : DifferentiableAt ℝ V w := ((hdfx.inner ℝ hdfy).const_mul 2).neg
    have hU_dir : ∀ v : ℂ, pderivDir v U w =
        2 * ⟪pderivDir v (pderivX f) w, pderivX f w⟫ -
          2 * ⟪pderivDir v (pderivY f) w, pderivY f w⟫ := fun v ↦ by
      dsimp [U]
      rw [pderivDir_sub v (hdfx.inner ℝ hdfx) (hdfy.inner ℝ hdfy), pderivDir_inner v hdfx hdfx,
        pderivDir_inner v hdfy hdfy, real_inner_comm (pderivDir v (pderivX f) w) (pderivX f w),
        real_inner_comm (pderivDir v (pderivY f) w) (pderivY f w)]; ring
    have hV_dir : ∀ v : ℂ, pderivDir v V w =
        -(2 * (⟪pderivX f w, pderivDir v (pderivY f) w⟫ +
          ⟪pderivDir v (pderivX f) w, pderivY f w⟫)) := fun v ↦ by
      have hV' : V = fun ζ ↦ (-2 : ℝ) * ⟪pderivX f ζ, pderivY f ζ⟫ := funext fun _ ↦ by
        dsimp [V]; ring
      rw [hV', pderivDir_const_mul v (-2) (hdfx.inner ℝ hdfy), pderivDir_inner v hdfx hdfy]; ring
    refine differentiableAt_complex_of_cauchyRiemann hU_diff hV_diff ?_ ?_
    · rw [hU_dir 1, hV_dir Complex.I, hcomm w,
        real_inner_comm (pderivY (pderivY f) w) (pderivX f w)]
      rw [inner_add_left] at hlx; linarith
    · rw [hU_dir Complex.I, hV_dir 1, hcomm w,
        real_inner_comm (pderivY (pderivX f) w) (pderivX f w)]
      rw [inner_add_left] at hly; linarith
  have hgsq_cont : Continuous (fun p : Metric.sphere (0 : Vec3) 1 ↦ sphereVecGradNormSq d p.1) := by
    simp_rw [sphereVecGradNormSq_apply]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have hc : Continuous (fun p : Metric.sphere (0 : Vec3) 1 ↦ sphereVecGrad i d p.1) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ by
        have hdα : ContDiffOn ℝ 1 (fun y ↦ d y α) W0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp
            (((isSmoothSphereHarmonic_def d).mp hd).1.of_le (by simp))
            (Set.mapsTo_univ _ _)
        simpa [sphereVecGrad_apply] using
          continuous_sphereGrad_on_sphere isOpen_W0 sphere_subset_compl_zero hdα i)
    exact hc.norm.pow 2
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hgsq_cont.continuousOn
  set B : ℝ := max M 0
  have hgsq_le : ∀ w : ℂ, sphereVecGradNormSq d (stereo w) ≤ B := fun w ↦ by
    have h1 := hM ⟨stereo w, stereo_mem_sphere w⟩ (Set.mem_univ _)
    rw [Real.norm_eq_abs, sphereVecGradNormSq_apply,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← sphereVecGradNormSq_apply] at h1
    exact h1.trans (le_max_left M 0)
  have hΦ_bound : ∀ w : ℂ, ‖Φ w‖ ≤ 8 * B / stereoDenom w ^ 2 := fun w ↦ by
    have hnsq :=
      norm_sq_pderiv_comp_stereo (((isSmoothSphereHarmonic_def d).mp hd).1.of_le (by simp)) w
    have hUw : |U w| ≤ ‖pderivX f w‖ ^ 2 + ‖pderivY f w‖ ^ 2 := by
      dsimp [U]; simp_rw [real_inner_self_eq_norm_sq]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖pderivX f w‖],
        by nlinarith [sq_nonneg ‖pderivY f w‖]⟩
    have hVw : |V w| ≤ ‖pderivX f w‖ ^ 2 + ‖pderivY f w‖ ^ 2 := by
      dsimp [V]; rw [abs_neg, abs_mul, abs_of_pos two_pos]
      have hcs := abs_real_inner_le_norm (pderivX f w) (pderivY f w)
      nlinarith [sq_nonneg (‖pderivX f w‖ - ‖pderivY f w‖)]
    have htri : ‖Φ w‖ ≤ |U w| + |V w| := by
      dsimp [Φ]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    calc ‖Φ w‖ ≤ |U w| + |V w| := htri
      _ ≤ 2 * (‖pderivX f w‖ ^ 2 + ‖pderivY f w‖ ^ 2) := by linarith
      _ = 8 * sphereVecGradNormSq d (stereo w) / stereoDenom w ^ 2 := by
          change 2 * (‖pderivX (d ∘ stereo) w‖ ^ 2 + ‖pderivY (d ∘ stereo) w‖ ^ 2) = _
          rw [hnsq]; ring
      _ ≤ 8 * B / stereoDenom w ^ 2 :=
          div_le_div_of_nonneg_right (by linarith [hgsq_le w]) (pow_pos (stereoDenom_pos w) 2).le
  have hΦ_bdd : Bornology.IsBounded (Set.range Φ) := by
    rw [Metric.isBounded_range_iff]; refine ⟨16 * B, fun w₁ w₂ ↦ ?_⟩
    have hd1 : ∀ w, ‖Φ w‖ ≤ 8 * B := fun w ↦
      (hΦ_bound w).trans (div_le_self (by positivity) (one_le_pow₀ (stereoDenom_ge_one w)))
    linarith [dist_le_norm_add_norm (Φ w₁) (Φ w₂), hd1 w₁, hd1 w₂]
  have hΦ_const : ∀ w : ℂ, Φ w = Φ z := fun w ↦ hΦ_hol.apply_eq_apply_of_bounded hΦ_bdd w z
  have hΦ_zero : Φ z = 0 := by
    apply norm_le_zero_iff.mp
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * B / ε)
    have hdN : 1 + (N : ℝ) ≤ stereoDenom ((N : ℂ) + 1) := by
      dsimp [stereoDenom]; simp; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have h1 := hΦ_bound ((N : ℂ) + 1)
    rw [hΦ_const ((N : ℂ) + 1)] at h1
    have hN' : 8 * B < ε * (N : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN]
    exact h1.trans <| (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (hdN.trans (le_self_pow₀ (stereoDenom_ge_one _) two_ne_zero))).trans
      (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hre0 : U z = 0 := by simpa [Φ] using congrArg Complex.re hΦ_zero
  have him0 : V z = 0 := by simpa [Φ] using congrArg Complex.im hΦ_zero
  dsimp [U, V] at hre0 him0; simp_rw [real_inner_self_eq_norm_sq] at hre0
  exact ⟨by linarith, by linarith⟩

/-! ### Step B: Local harmonicity in target stereographic chart and analytic dichotomy -/

private noncomputable def flipYZ (v : Vec3) : Vec3 := WithLp.toLp 2 ![v 0, -(v 1), -(v 2)]

private noncomputable def flipYZCLM : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := flipYZ
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [flipYZ] <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [flipYZ, mul_neg] }

private lemma norm_flipYZ (v : Vec3) : ‖flipYZ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, flipYZ]

private lemma flipYZ_involutive (v : Vec3) : flipYZ (flipYZ v) = v := by
  ext i; fin_cases i <;> simp [flipYZ]

private lemma flipYZ_crossProd3 (a b : Vec3) :
    crossProd3 (flipYZ a) (flipYZ b) = flipYZ (crossProd3 a b) := by
  ext i; fin_cases i <;> simp [flipYZ] <;> ring

private lemma flipYZ_pderiv (f : ℂ → Vec3) (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    pderivX (flipYZ ∘ f) z = flipYZ (pderivX f z) ∧
    pderivY (flipYZ ∘ f) z = flipYZ (pderivY f z) := by
  have hdf := hf.differentiable (by simp) z
  refine ⟨?_, ?_⟩
  · change fderiv ℝ (⇑flipYZCLM ∘ f) z 1 = _
    rw [fderiv_comp z flipYZCLM.differentiableAt hdf, flipYZCLM.fderiv]; rfl
  · change fderiv ℝ (⇑flipYZCLM ∘ f) z Complex.I = _
    rw [fderiv_comp z flipYZCLM.differentiableAt hdf, flipYZCLM.fderiv]; rfl

private noncomputable def stereoInvU (f : ℂ → Vec3) (z : ℂ) : ℝ := f z 0 / (1 + f z 2)

private noncomputable def stereoInvV (f : ℂ → Vec3) (z : ℂ) : ℝ := f z 1 / (1 + f z 2)

private noncomputable def stereoInvC (f : ℂ → Vec3) (z : ℂ) : ℂ :=
  (stereoInvU f z : ℂ) + (stereoInvV f z : ℂ) * Complex.I

private lemma clm_apply_complex (L : ℂ →L[ℝ] Vec3) (w : ℂ) :
    L w = w.re • L 1 + w.im • L Complex.I := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hw]; rw [L.map_add, L.map_smul, L.map_smul]

private lemma pderiv_comp_stereoInvC {G : ℂ → Vec3} {f : ℂ → Vec3} {z : ℂ}
    (hG : DifferentiableAt ℝ G (stereoInvC f z))
    (hud : DifferentiableAt ℝ (stereoInvU f) z) (hvd : DifferentiableAt ℝ (stereoInvV f) z) :
    pderivX (G ∘ stereoInvC f) z =
      pderivX (stereoInvU f) z • pderivX G (stereoInvC f z) +
        pderivX (stereoInvV f) z • pderivY G (stereoInvC f z) ∧
    pderivY (G ∘ stereoInvC f) z =
      pderivY (stereoInvU f) z • pderivX G (stereoInvC f z) +
        pderivY (stereoInvV f) z • pderivY G (stereoInvC f z) := by
  have hfd_ζ := hasFDerivAt_complexMk hud hvd
  have hζd : DifferentiableAt ℝ (stereoInvC f) z := hfd_ζ.differentiableAt
  have hdef : stereoInvC f = fun w ↦ (stereoInvU f w : ℂ) + (stereoInvV f w : ℂ) * Complex.I := rfl
  refine ⟨?_, ?_⟩
  · rw [pderivDir, fderiv_comp z hG hζd, ContinuousLinearMap.comp_apply, clm_apply_complex,
      hdef, hfd_ζ.fderiv]
    simp [pderivDir, Complex.real_smul]
  · rw [pderivDir, fderiv_comp z hG hζd, ContinuousLinearMap.comp_apply, clm_apply_complex,
      hdef, hfd_ζ.fderiv]
    simp [pderivDir, Complex.real_smul]

private lemma cr_or_anticr_of_conformal {ux uy vx vy : ℝ}
    (he1 : ux ^ 2 + vx ^ 2 = uy ^ 2 + vy ^ 2) (he2 : ux * uy + vx * vy = 0) :
    (ux ^ 2 + uy ^ 2 = vx ^ 2 + vy ^ 2) ∧ (ux * vx + uy * vy = 0) := by
  have hprod : ((ux - vy) ^ 2 + (uy + vx) ^ 2) * ((ux + vy) ^ 2 + (uy - vx) ^ 2) = 0 := by
    linear_combination (ux ^ 2 + vx ^ 2 - uy ^ 2 - vy ^ 2) * he1 + 4 * (ux * uy + vx * vy) * he2
  rcases mul_eq_zero.mp hprod with h1 | h2
  · have ha : ux = vy := by nlinarith [sq_nonneg (ux - vy), sq_nonneg (uy + vx)]
    have hb : uy = -vx := by nlinarith [sq_nonneg (ux - vy), sq_nonneg (uy + vx)]
    exact ⟨by rw [ha, hb]; ring, by rw [ha, hb]; ring⟩
  · have ha : ux = -vy := by nlinarith [sq_nonneg (ux + vy), sq_nonneg (uy - vx)]
    have hb : uy = vx := by nlinarith [sq_nonneg (ux + vy), sq_nonneg (uy - vx)]
    exact ⟨by rw [ha, hb]; ring, by rw [ha, hb]; ring⟩

private lemma stereo_lin_indep {a b : ℝ} {ζ : ℂ}
    (h : a • pderivX stereo ζ + b • pderivY stereo ζ = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨hnx, hny, hxy, _, _, _, _⟩ := stereo_frame_identities ζ
  have hne : 4 / stereoDenom ζ ^ 2 ≠ 0 :=
    (div_pos (by norm_num) (pow_pos (stereoDenom_pos _) 2)).ne'
  have h1 := congrArg (fun q ↦ ⟪q, pderivX stereo ζ⟫) h
  have h2 := congrArg (fun q ↦ ⟪q, pderivY stereo ζ⟫) h
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hnx, hny, hxy,
    inner_zero_left, mul_zero, zero_add] at h1 h2
  rw [real_inner_comm (pderivX stereo ζ) (pderivY stereo ζ), hxy, mul_zero, add_zero] at h1
  exact ⟨(mul_eq_zero.mp h1).resolve_right hne, (mul_eq_zero.mp h2).resolve_right hne⟩

private lemma stereoInv_identities {f : ℂ → Vec3} (hcf : ContDiff ℝ ∞ f)
    (hnorm : ∀ z : ℂ, ‖f z‖ = 1) {B : Set ℂ} (hB_open : IsOpen B)
    (hpos : ∀ z ∈ B, 0 < 1 + f z 2) :
    ContDiffOn ℝ ∞ (stereoInvU f) B ∧ ContDiffOn ℝ ∞ (stereoInvV f) B ∧
    ContDiffOn ℝ ∞ (stereoInvC f) B ∧ (∀ z ∈ B, stereo (stereoInvC f z) = f z) ∧
    (∀ z ∈ B,
      pderivX f z = pderivX (stereoInvU f) z • pderivX stereo (stereoInvC f z) +
        pderivX (stereoInvV f) z • pderivY stereo (stereoInvC f z) ∧
      pderivY f z = pderivY (stereoInvU f) z • pderivX stereo (stereoInvC f z) +
        pderivY (stereoInvV f) z • pderivY stereo (stereoInvC f z)) := by
  have hden_ne : ∀ z ∈ B, 1 + f z 2 ≠ 0 := fun z hz ↦ (hpos z hz).ne'
  have hf_coord : ∀ i : Fin 3, ContDiff ℝ ∞ (fun z ↦ f z i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hcf
  have hu_cd : ContDiffOn ℝ ∞ (stereoInvU f) B :=
    (hf_coord 0).contDiffOn.div (contDiffOn_const.add (hf_coord 2).contDiffOn) hden_ne
  have hv_cd : ContDiffOn ℝ ∞ (stereoInvV f) B :=
    (hf_coord 1).contDiffOn.div (contDiffOn_const.add (hf_coord 2).contDiffOn) hden_ne
  have hζ_cd : ContDiffOn ℝ ∞ (stereoInvC f) B :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hu_cd).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hv_cd).mul contDiffOn_const)
  have hre : ∀ z, (stereoInvC f z).re = stereoInvU f z := fun z ↦ by simp [stereoInvC]
  have him : ∀ z, (stereoInvC f z).im = stereoInvV f z := fun z ↦ by simp [stereoInvC]
  have hDζ : ∀ z ∈ B, stereoDenom (stereoInvC f z) = 2 / (1 + f z 2) := fun z hz ↦ by
    have hn := (mem_sphere_zero_one_three_iff (f z)).mp (mem_sphere_zero_iff_norm.mpr (hnorm z))
    dsimp [stereoDenom]; rw [hre z, him z]; dsimp [stereoInvU, stereoInvV]
    field_simp [hden_ne z hz]; linear_combination hn
  have hf_eq : ∀ z ∈ B, stereo (stereoInvC f z) = f z := fun z hz ↦ by
    have hn := (mem_sphere_zero_one_three_iff (f z)).mp (mem_sphere_zero_iff_norm.mpr (hnorm z))
    have hd := hden_ne z hz
    ext i; fin_cases i
    · dsimp [stereo]; rw [hDζ z hz, hre z]; dsimp [stereoInvU]; field_simp [hd]
    · dsimp [stereo]; rw [hDζ z hz, him z]; dsimp [stereoInvV]; field_simp [hd]
    · dsimp [stereo]; rw [hDζ z hz, hre z, him z]; dsimp [stereoInvU, stereoInvV]
      field_simp [hd]; linear_combination -hn
  refine ⟨hu_cd, hv_cd, hζ_cd, hf_eq, fun z hz ↦ ?_⟩
  have hfev : stereo ∘ stereoInvC f =ᶠ[𝓝 z] f :=
    Filter.eventuallyEq_of_mem (hB_open.mem_nhds hz) hf_eq
  have hud : DifferentiableAt ℝ (stereoInvU f) z :=
    (hu_cd.contDiffAt (hB_open.mem_nhds hz)).differentiableAt (by simp)
  have hvd : DifferentiableAt ℝ (stereoInvV f) z :=
    (hv_cd.contDiffAt (hB_open.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨hx, hy⟩ := pderiv_comp_stereoInvC (contDiff_stereo.differentiable (by simp) _) hud hvd
  exact ⟨by rwa [pderivDir, ← hfev.fderiv_eq], by rwa [pderivDir, ← hfev.fderiv_eq]⟩

private lemma stereoInv_conf_and_harmonic {f : ℂ → Vec3}
    (hcf : ContDiff ℝ ∞ f) (hnorm : ∀ z : ℂ, ‖f z‖ = 1)
    (hpde : ∀ z : ℂ, pderivX (pderivX f) z + pderivY (pderivY f) z +
      (‖pderivX f z‖ ^ 2 + ‖pderivY f z‖ ^ 2) • f z = 0)
    (hconf : ∀ z : ℂ, ‖pderivX f z‖ ^ 2 = ‖pderivY f z‖ ^ 2 ∧ ⟪pderivX f z, pderivY f z⟫ = 0)
    {B : Set ℂ} (hB_open : IsOpen B) (hpos : ∀ z ∈ B, 0 < 1 + f z 2) :
    ∀ z ∈ B,
      (pderivX (stereoInvU f) z ^ 2 + pderivX (stereoInvV f) z ^ 2 =
        pderivY (stereoInvU f) z ^ 2 + pderivY (stereoInvV f) z ^ 2) ∧
      (pderivX (stereoInvU f) z * pderivY (stereoInvU f) z +
        pderivX (stereoInvV f) z * pderivY (stereoInvV f) z = 0) ∧
      (pderivX (pderivX (stereoInvU f)) z + pderivY (pderivY (stereoInvU f)) z = 0) ∧
      (pderivX (pderivX (stereoInvV f)) z + pderivY (pderivY (stereoInvV f)) z = 0) := by
  obtain ⟨hu_cd, hv_cd, _, hf_eq, hf_chain⟩ := stereoInv_identities hcf hnorm hB_open hpos
  intro z hz
  obtain ⟨hfx, hfy⟩ := hf_chain z hz
  obtain ⟨hnx, hny, hxy, _, _, _, _⟩ := stereo_frame_identities (stereoInvC f z)
  obtain ⟨hc1, hc2⟩ := hconf z
  have hfac_pos : 0 < 4 / stereoDenom (stereoInvC f z) ^ 2 :=
    div_pos (by norm_num) (pow_pos (stereoDenom_pos _) 2)
  have hnorm_chain : ∀ {a b : ℝ},
      ‖a • pderivX stereo (stereoInvC f z) + b • pderivY stereo (stereoInvC f z)‖ ^ 2 =
        (4 / stereoDenom (stereoInvC f z) ^ 2) * (a ^ 2 + b ^ 2) := fun {a b} ↦ by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hxy, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hnx, hny]; ring
  have hnx' := (congrArg (‖·‖ ^ 2) hfx).trans hnorm_chain
  have hny' := (congrArg (‖·‖ ^ 2) hfy).trans hnorm_chain
  have hxy' : ⟪pderivX f z, pderivY f z⟫ = (4 / stereoDenom (stereoInvC f z) ^ 2) *
      (pderivX (stereoInvU f) z * pderivY (stereoInvU f) z +
        pderivX (stereoInvV f) z * pderivY (stereoInvV f) z) := by
    rw [hfx, hfy, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hnx, hny, hxy]
    rw [real_inner_comm (pderivX stereo (stereoInvC f z)) (pderivY stereo (stereoInvC f z)), hxy]
    ring
  have he1 : pderivX (stereoInvU f) z ^ 2 + pderivX (stereoInvV f) z ^ 2 =
      pderivY (stereoInvU f) z ^ 2 + pderivY (stereoInvV f) z ^ 2 :=
    mul_left_cancel₀ hfac_pos.ne' (by linarith)
  have he2 : pderivX (stereoInvU f) z * pderivY (stereoInvU f) z +
      pderivX (stereoInvV f) z * pderivY (stereoInvV f) z = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left hfac_pos.ne'
  obtain ⟨he3, he4⟩ := cr_or_anticr_of_conformal he1 he2
  have hfx_ev : pderivX f =ᶠ[𝓝 z]
      fun w ↦ pderivX (stereoInvU f) w • (pderivX stereo ∘ stereoInvC f) w +
        pderivX (stereoInvV f) w • (pderivY stereo ∘ stereoInvC f) w :=
    Filter.eventuallyEq_of_mem (hB_open.mem_nhds hz) fun w hw ↦ (hf_chain w hw).1
  have hfy_ev : pderivY f =ᶠ[𝓝 z]
      fun w ↦ pderivY (stereoInvU f) w • (pderivX stereo ∘ stereoInvC f) w +
        pderivY (stereoInvV f) w • (pderivY stereo ∘ stereoInvC f) w :=
    Filter.eventuallyEq_of_mem (hB_open.mem_nhds hz) fun w hw ↦ (hf_chain w hw).2
  have hcd1 : ∀ {g : ℂ → ℝ}, ContDiffOn ℝ ∞ g B → ∀ v : ℂ, DifferentiableAt ℝ (pderivDir v g) z :=
    fun hg v ↦ ((contDiffOn_pderivDir v hB_open (hg.of_le (by simp)) (k := 1)).contDiffAt
      (hB_open.mem_nhds hz)).differentiableAt (by simp)
  have hud : DifferentiableAt ℝ (stereoInvU f) z :=
    (hu_cd.contDiffAt (hB_open.mem_nhds hz)).differentiableAt (by simp)
  have hvd : DifferentiableAt ℝ (stereoInvV f) z :=
    (hv_cd.contDiffAt (hB_open.mem_nhds hz)).differentiableAt (by simp)
  have hζd : DifferentiableAt ℝ (stereoInvC f) z := (hasFDerivAt_complexMk hud hvd).differentiableAt
  have hsx_cd := contDiff_pderivDir 1 contDiff_stereo
  have hsy_cd := contDiff_pderivDir Complex.I contDiff_stereo
  have hsx_ζd : DifferentiableAt ℝ (pderivX stereo ∘ stereoInvC f) z :=
    (hsx_cd.differentiable (by simp) _).comp z hζd
  have hsy_ζd : DifferentiableAt ℝ (pderivY stereo ∘ stereoInvC f) z :=
    (hsy_cd.differentiable (by simp) _).comp z hζd
  have hcomm_s : pderivX (pderivY stereo) (stereoInvC f z) =
      pderivY (pderivX stereo) (stereoInvC f z) :=
    pderiv_comm_on isOpen_univ (contDiff_stereo.contDiffOn.of_le (by simp)) (Set.mem_univ _)
  have hsx_ch := pderiv_comp_stereoInvC (hsx_cd.differentiable (by simp) _) hud hvd
  have hsy_ch := pderiv_comp_stereoInvC (hsy_cd.differentiable (by simp) _) hud hvd
  have hhess : ∀ (v : ℂ) (hv_eq : pderivDir v f =ᶠ[𝓝 z]
      fun w ↦ pderivDir v (stereoInvU f) w • (pderivX stereo ∘ stereoInvC f) w +
        pderivDir v (stereoInvV f) w • (pderivY stereo ∘ stereoInvC f) w)
      (hchx : pderivDir v (pderivX stereo ∘ stereoInvC f) z =
        pderivDir v (stereoInvU f) z • pderivX (pderivX stereo) (stereoInvC f z) +
          pderivDir v (stereoInvV f) z • pderivY (pderivX stereo) (stereoInvC f z))
      (hchy : pderivDir v (pderivY stereo ∘ stereoInvC f) z =
        pderivDir v (stereoInvU f) z • pderivX (pderivY stereo) (stereoInvC f z) +
          pderivDir v (stereoInvV f) z • pderivY (pderivY stereo) (stereoInvC f z)),
      pderivDir v (pderivDir v f) z =
        pderivDir v (pderivDir v (stereoInvU f)) z • pderivX stereo (stereoInvC f z) +
          pderivDir v (pderivDir v (stereoInvV f)) z • pderivY stereo (stereoInvC f z) +
          (pderivDir v (stereoInvU f) z ^ 2) • pderivX (pderivX stereo) (stereoInvC f z) +
          (2 * pderivDir v (stereoInvU f) z * pderivDir v (stereoInvV f) z) •
            pderivY (pderivX stereo) (stereoInvC f z) +
          (pderivDir v (stereoInvV f) z ^ 2) • pderivY (pderivY stereo) (stereoInvC f z) := by
    intro v hv_eq hchx hchy
    rw [pderivDir, hv_eq.fderiv_eq]; change pderivDir v _ z = _
    rw [pderivDir_add v ((hcd1 hu_cd v).fun_smul hsx_ζd) ((hcd1 hv_cd v).fun_smul hsy_ζd),
      pderivDir_smul v (hcd1 hu_cd v) hsx_ζd, pderivDir_smul v (hcd1 hv_cd v) hsy_ζd,
      hchx, hchy, hcomm_s]
    ext i; simp only [Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hfxx := hhess 1 hfx_ev hsx_ch.1 hsy_ch.1
  have hfyy := hhess Complex.I hfy_ev hsx_ch.2 hsy_ch.2
  have hslap : pderivX (pderivX stereo) (stereoInvC f z) +
      pderivY (pderivY stereo) (stereoInvC f z) =
      (-(8 / stereoDenom (stereoInvC f z) ^ 2)) • f z := by
    rw [← hf_eq z hz]; ext i
    have hpx : (fun w ↦ pderivX stereo w i) = pderivX (fun w ↦ stereo w i) :=
      funext fun w ↦ (pderivDir_proj 1 stereo i w (contDiff_stereo.differentiable (by simp) w)).symm
    have hpy : (fun w ↦ pderivY stereo w i) = pderivY (fun w ↦ stereo w i) :=
      funext fun w ↦
        (pderivDir_proj Complex.I stereo i w (contDiff_stereo.differentiable (by simp) w)).symm
    rw [PiLp.add_apply,
      ← pderivDir_proj 1 (pderivX stereo) i (stereoInvC f z) (hsx_cd.differentiable (by simp) _),
      ← pderivDir_proj Complex.I (pderivY stereo) i (stereoInvC f z)
        (hsy_cd.differentiable (by simp) _),
      hpx, hpy, stereo_laplacian_coord, PiLp.smul_apply, smul_eq_mul]
  have hnsq_f : ‖pderivX f z‖ ^ 2 + ‖pderivY f z‖ ^ 2 =
      (8 / stereoDenom (stereoInvC f z) ^ 2) *
        (pderivX (stereoInvU f) z ^ 2 + pderivY (stereoInvU f) z ^ 2) := by
    rw [hnx', hny']; linear_combination -(4 / stereoDenom (stereoInvC f z) ^ 2) * he3
  have hlin : (pderivX (pderivX (stereoInvU f)) z + pderivY (pderivY (stereoInvU f)) z) •
      pderivX stereo (stereoInvC f z) +
      (pderivX (pderivX (stereoInvV f)) z + pderivY (pderivY (stereoInvV f)) z) •
        pderivY stereo (stereoInvC f z) = 0 := by
    have hp := hpde z; rw [hfxx, hfyy, hnsq_f] at hp
    have hquad : (pderivX (stereoInvU f) z ^ 2 + pderivY (stereoInvU f) z ^ 2) •
        pderivX (pderivX stereo) (stereoInvC f z) +
        (2 * (pderivX (stereoInvU f) z * pderivX (stereoInvV f) z +
          pderivY (stereoInvU f) z * pderivY (stereoInvV f) z)) •
          pderivY (pderivX stereo) (stereoInvC f z) +
        (pderivX (stereoInvV f) z ^ 2 + pderivY (stereoInvV f) z ^ 2) •
          pderivY (pderivY stereo) (stereoInvC f z) +
        ((8 / stereoDenom (stereoInvC f z) ^ 2) *
          (pderivX (stereoInvU f) z ^ 2 + pderivY (stereoInvU f) z ^ 2)) • f z = 0 := by
      rw [he4, mul_zero, zero_smul, add_zero, ← he3, ← smul_add, hslap, smul_smul]
      ext i; simp; ring
    ext i
    have hpi := congrArg (fun w : Vec3 ↦ w i) hp
    have hqi := congrArg (fun w : Vec3 ↦ w i) hquad
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_zero,
      Pi.zero_apply] at hpi hqi ⊢; linarith
  exact ⟨he1, he2, (stereo_lin_indep hlin).1, (stereo_lin_indep hlin).2⟩

private noncomputable def conjGradC (g : ℂ → ℝ) (z : ℂ) : ℂ :=
  Complex.ofReal (pderivX g z) + Complex.ofReal (-(pderivY g z)) * Complex.I

private lemma analyticOnNhd_conjGrad {g : ℂ → ℝ} {B : Set ℂ} (hB_open : IsOpen B)
    (hg : ContDiffOn ℝ ∞ g B)
    (hharm : ∀ z ∈ B, pderivX (pderivX g) z + pderivY (pderivY g) z = 0) :
    AnalyticOnNhd ℂ (conjGradC g) B := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hB_open
  have hxd : DifferentiableAt ℝ (pderivX g) z :=
    ((contDiffOn_pderivDir 1 hB_open (hg.of_le (by simp)) (k := 1)).contDiffAt
      (hB_open.mem_nhds hz)).differentiableAt (by simp)
  have hyd : DifferentiableAt ℝ (pderivY g) z :=
    ((contDiffOn_pderivDir Complex.I hB_open (hg.of_le (by simp)) (k := 1)).contDiffAt
      (hB_open.mem_nhds hz)).differentiableAt (by simp)
  have hneg : (-pderivY g) = fun w ↦ (-1 : ℝ) * pderivY g w := funext fun _ ↦ by simp
  refine (differentiableAt_complex_of_cauchyRiemann hxd hyd.neg ?_ ?_).differentiableWithinAt
  · rw [hneg, pderivDir_const_mul Complex.I (-1) hyd]; linarith [hharm z hz]
  · rw [hneg, pderivDir_const_mul 1 (-1) hyd]
    rw [pderiv_comm_on hB_open (hg.of_le (by simp)) hz]; ring

/-- Local ball dichotomy for any smooth weakly conformal planar harmonic map into $\mathbb{S}^2$
with $1 + f_2 > 0$ at the center. -/
private lemma local_ball_dichotomy_pos {f : ℂ → Vec3}
    (hcf : ContDiff ℝ ∞ f) (hnorm : ∀ z : ℂ, ‖f z‖ = 1)
    (hpde : ∀ z : ℂ, pderivX (pderivX f) z + pderivY (pderivY f) z +
      (‖pderivX f z‖ ^ 2 + ‖pderivY f z‖ ^ 2) • f z = 0)
    (hconf : ∀ z : ℂ, ‖pderivX f z‖ ^ 2 = ‖pderivY f z‖ ^ 2 ∧ ⟪pderivX f z, pderivY f z⟫ = 0)
    {z₀ : ℂ} (hpos₀ : 0 < 1 + f z₀ 2) :
    ∃ δ > 0,
      ((∀ z ∈ Metric.ball z₀ δ, pderivX f z + crossProd3 (f z) (pderivY f z) = 0) ∨
        (∀ z ∈ Metric.ball z₀ δ, pderivX f z - crossProd3 (f z) (pderivY f z) = 0)) ∧
      (∀ w ∈ Metric.ball z₀ δ,
        (∀ᶠ ζ in 𝓝 w, pderivX f ζ = 0 ∧ pderivY f ζ = 0) →
          ∀ z ∈ Metric.ball z₀ δ, pderivX f z = 0 ∧ pderivY f z = 0) := by
  have hc_pos : Continuous (fun z : ℂ ↦ 1 + f z 2) :=
    continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp hcf.continuous)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hc_pos) z₀ hpos₀
  have hB_open : IsOpen (Metric.ball z₀ δ) := Metric.isOpen_ball
  have hB_pre : IsPreconnected (Metric.ball z₀ δ) := (convex_ball z₀ δ).isPreconnected
  obtain ⟨hu_cd, hv_cd, _, hf_eq, hf_chain⟩ := stereoInv_identities hcf hnorm hB_open hδ
  have hch := stereoInv_conf_and_harmonic hcf hnorm hpde hconf hB_open hδ
  let ψu : ℂ → ℂ := conjGradC (stereoInvU f)
  let ψv : ℂ → ℂ := conjGradC (stereoInvV f)
  have hψu_an : AnalyticOnNhd ℂ ψu (Metric.ball z₀ δ) :=
    analyticOnNhd_conjGrad hB_open hu_cd fun z hz ↦ (hch z hz).2.2.1
  have hψv_an : AnalyticOnNhd ℂ ψv (Metric.ball z₀ δ) :=
    analyticOnNhd_conjGrad hB_open hv_cd fun z hz ↦ (hch z hz).2.2.2
  let g₁ : ℂ → ℂ := fun z ↦ ψu z + Complex.I * ψv z
  let g₂ : ℂ → ℂ := fun z ↦ ψu z - Complex.I * ψv z
  have hg₁_an : AnalyticOnNhd ℂ g₁ (Metric.ball z₀ δ) :=
    hψu_an.add (analyticOnNhd_const.mul hψv_an)
  have hg₂_an : AnalyticOnNhd ℂ g₂ (Metric.ball z₀ δ) :=
    hψu_an.sub (analyticOnNhd_const.mul hψv_an)
  have hmul0 : ∀ z ∈ Metric.ball z₀ δ, g₁ z * g₂ z = 0 := fun z hz ↦ by
    obtain ⟨he1, he2, _, _⟩ := hch z hz
    apply Complex.ext <;> simp [g₁, g₂, ψu, ψv, conjGradC]
    · linear_combination he1
    · linear_combination -2 * he2
  have hcross_fy : ∀ z ∈ Metric.ball z₀ δ, crossProd3 (f z) (pderivY f z) =
      (-(pderivY (stereoInvV f) z)) • pderivX stereo (stereoInvC f z) +
        pderivY (stereoInvU f) z • pderivY stereo (stereoInvC f z) := fun z hz ↦ by
    obtain ⟨_, _, _, _, _, hcx, hcy⟩ := stereo_frame_identities (stereoInvC f z)
    rw [← hf_eq z hz, (hf_chain z hz).2]
    ext i
    have hcx_i := congrArg (fun v : Vec3 ↦ v i) hcx
    have hy_i := congrArg (fun v : Vec3 ↦ v i) hcy
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.neg_apply, crossProd3_apply_zero, crossProd3_apply_one,
        crossProd3_apply_two] at hcx_i hy_i ⊢
       linear_combination pderivY (stereoInvU f) z * hcx_i + pderivY (stereoInvV f) z * hy_i)
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · rcases hg₁_an.eq_zero_or_eq_zero_of_mul_eq_zero hg₂_an hmul0 hB_pre with h1 | h2
    · refine Or.inr fun z hz ↦ ?_
      have hre := congrArg Complex.re (h1 z hz); have him := congrArg Complex.im (h1 z hz)
      simp [g₁, ψu, ψv, conjGradC] at hre him
      rw [(hf_chain z hz).1, hcross_fy z hz]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply]
      linear_combination (pderivX stereo (stereoInvC f z) i) * hre +
        (pderivY stereo (stereoInvC f z) i) * him
    · refine Or.inl fun z hz ↦ ?_
      have hre := congrArg Complex.re (h2 z hz); have him := congrArg Complex.im (h2 z hz)
      simp [g₂, ψu, ψv, conjGradC] at hre him
      rw [(hf_chain z hz).1, hcross_fy z hz]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_zero,
        Pi.zero_apply]
      linear_combination (pderivX stereo (stereoInvC f z) i) * hre -
        (pderivY stereo (stereoInvC f z) i) * him
  · intro w hw hev z hz
    have hev_uv : ∀ᶠ ζ in 𝓝 w, ψu ζ = 0 ∧ ψv ζ = 0 :=
      (hev.and (hB_open.mem_nhds hw)).mono fun ζ ⟨⟨hfx0, hfy0⟩, hζB⟩ ↦ by
        obtain ⟨hfx, hfy⟩ := hf_chain ζ hζB
        obtain ⟨hux0, hvx0⟩ := stereo_lin_indep (hfx.symm.trans hfx0)
        obtain ⟨huy0, hvy0⟩ := stereo_lin_indep (hfy.symm.trans hfy0)
        exact ⟨by simp [ψu, conjGradC, hux0, huy0], by simp [ψv, conjGradC, hvx0, hvy0]⟩
    have hψ_z : ∀ (g : ℂ → ℝ), (∀ᶠ ζ in 𝓝 w, conjGradC g ζ = 0) →
        AnalyticOnNhd ℂ (conjGradC g) (Metric.ball z₀ δ) →
        pderivX g z = 0 ∧ pderivY g z = 0 := fun g hev_g han_g ↦ by
      have hz0 := han_g.eqOn_zero_of_preconnected_of_eventuallyEq_zero hB_pre hw hev_g hz
      exact ⟨by simpa [conjGradC] using congrArg Complex.re hz0, by
        linarith [show -(pderivY g z) = (conjGradC g z).im by simp [conjGradC],
          show (conjGradC g z).im = 0 from congrArg Complex.im hz0]⟩
    obtain ⟨hux0, huy0⟩ := hψ_z (stereoInvU f) (hev_uv.mono fun _ h ↦ h.1) hψu_an
    obtain ⟨hvx0, hvy0⟩ := hψ_z (stereoInvV f) (hev_uv.mono fun _ h ↦ h.2) hψv_an
    rw [(hf_chain z hz).1, (hf_chain z hz).2, hux0, huy0, hvx0, hvy0]; simp

/-- Local ball dichotomy at an arbitrary point $z_0 \in \mathbb{C}$ (removing the $1 + f_2 > 0$
chart restriction via `flipYZ` when $1 + f_2(z_0) \le 0$). -/
private lemma local_ball_dichotomy_any {d : Vec3 → Vec3} (hd : IsSmoothSphereHarmonic d) (z₀ : ℂ) :
    let f : ℂ → Vec3 := d ∘ stereo
    ∃ δ > 0,
      ((∀ z ∈ Metric.ball z₀ δ, pderivX f z + crossProd3 (f z) (pderivY f z) = 0) ∨
        (∀ z ∈ Metric.ball z₀ δ, pderivX f z - crossProd3 (f z) (pderivY f z) = 0)) ∧
      (∀ w ∈ Metric.ball z₀ δ,
        (∀ᶠ ζ in 𝓝 w, pderivX f ζ = 0 ∧ pderivY f ζ = 0) →
          ∀ z ∈ Metric.ball z₀ δ, pderivX f z = 0 ∧ pderivY f z = 0) := by
  set f : ℂ → Vec3 := d ∘ stereo
  obtain ⟨hcf, hnorm, hpde⟩ := harmonic_planar_pde hd
  have hconf := planar_weak_conformality hd
  by_cases hpos : 0 < 1 + f z₀ 2
  · exact local_ball_dichotomy_pos hcf hnorm hpde hconf hpos
  · let g : ℂ → Vec3 := flipYZ ∘ f
    have hcg : ContDiff ℝ ∞ g := flipYZCLM.contDiff.comp hcf
    have hnorm_g : ∀ z, ‖g z‖ = 1 := fun z ↦ by dsimp [g]; rw [norm_flipYZ, hnorm z]
    have hpd_g : ∀ z, pderivX g z = flipYZ (pderivX f z) ∧ pderivY g z = flipYZ (pderivY f z) :=
      flipYZ_pderiv f hcf
    have hpde_g : ∀ z, pderivX (pderivX g) z + pderivY (pderivY g) z +
        (‖pderivX g z‖ ^ 2 + ‖pderivY g z‖ ^ 2) • g z = 0 := fun z ↦ by
      have hgxx : pderivX (pderivX g) z = flipYZ (pderivX (pderivX f) z) := by
        rw [funext fun w ↦ (hpd_g w).1]
        exact (flipYZ_pderiv (pderivX f) (contDiff_pderivDir 1 hcf) z).1
      have hgyy : pderivY (pderivY g) z = flipYZ (pderivY (pderivY f) z) := by
        rw [funext fun w ↦ (hpd_g w).2]
        exact (flipYZ_pderiv (pderivY f) (contDiff_pderivDir Complex.I hcf) z).2
      rw [hgxx, hgyy, (hpd_g z).1, (hpd_g z).2, norm_flipYZ, norm_flipYZ]
      change flipYZCLM (pderivX (pderivX f) z) + flipYZCLM (pderivY (pderivY f) z) +
        (‖pderivX f z‖ ^ 2 + ‖pderivY f z‖ ^ 2) • flipYZCLM (f z) = 0
      rw [← map_smul, ← map_add, ← map_add, hpde z, map_zero]
    have hconf_g : ∀ z, ‖pderivX g z‖ ^ 2 = ‖pderivY g z‖ ^ 2 ∧ ⟪pderivX g z, pderivY g z⟫ = 0 :=
      fun z ↦ by
        rw [(hpd_g z).1, (hpd_g z).2, norm_flipYZ, norm_flipYZ]
        refine ⟨(hconf z).1, ?_⟩
        have hi := (hconf z).2; rw [PiLp.inner_apply] at hi ⊢
        simp [Fin.sum_univ_three, flipYZ] at hi ⊢; linarith
    have hpos_g : 0 < 1 + g z₀ 2 := by dsimp [g, flipYZ]; linarith
    obtain ⟨δ, hδ_pos, hdich_g, hzero_g⟩ :=
      local_ball_dichotomy_pos hcg hnorm_g hpde_g hconf_g hpos_g
    refine ⟨δ, hδ_pos, ?_, ?_⟩
    · rcases hdich_g with h1 | h2
      · refine Or.inl fun z hz ↦ ?_
        have h := congrArg flipYZ (h1 z hz); dsimp [g] at h
        change flipYZCLM (pderivX (flipYZ ∘ f) z + crossProd3 _ _) = flipYZCLM 0 at h
        rwa [map_add, map_zero, (hpd_g z).1, (hpd_g z).2, flipYZ_crossProd3,
          show ⇑flipYZCLM = flipYZ from rfl, flipYZ_involutive, flipYZ_involutive] at h
      · refine Or.inr fun z hz ↦ ?_
        have h := congrArg flipYZ (h2 z hz); dsimp [g] at h
        change flipYZCLM (pderivX (flipYZ ∘ f) z - crossProd3 _ _) = flipYZCLM 0 at h
        rwa [map_sub, map_zero, (hpd_g z).1, (hpd_g z).2, flipYZ_crossProd3,
          show ⇑flipYZCLM = flipYZ from rfl, flipYZ_involutive, flipYZ_involutive] at h
    · intro w hw hev z hz
      have hev' : ∀ᶠ ζ in 𝓝 w, pderivX g ζ = 0 ∧ pderivY g ζ = 0 := hev.mono fun ζ ⟨h1, h2⟩ ↦ by
        rw [(hpd_g ζ).1, (hpd_g ζ).2, h1, h2]; exact ⟨flipYZCLM.map_zero, flipYZCLM.map_zero⟩
      obtain ⟨hz1, hz2⟩ := hzero_g w hw hev' z hz
      have h1 := congrArg flipYZ hz1; have h2 := congrArg flipYZ hz2
      rw [(hpd_g z).1, flipYZ_involutive, show flipYZ 0 = 0 from flipYZCLM.map_zero] at h1
      rw [(hpd_g z).2, flipYZ_involutive, show flipYZ 0 = 0 from flipYZCLM.map_zero] at h2
      exact ⟨h1, h2⟩

/-! ### Step C: Global connectedness and vanishing of conformal energy on $\mathbb{S}^2$ -/

private lemma global_planar_chirality {d : Vec3 → Vec3} (hd : IsSmoothSphereHarmonic d) :
    (∀ z : ℂ, pderivX (d ∘ stereo) z + crossProd3 ((d ∘ stereo) z) (pderivY (d ∘ stereo) z) = 0) ∨
      ∀ z : ℂ,
        pderivX (d ∘ stereo) z - crossProd3 ((d ∘ stereo) z) (pderivY (d ∘ stereo) z) = 0 := by
  set f : ℂ → Vec3 := d ∘ stereo
  obtain ⟨hcf, hnorm, _⟩ := harmonic_planar_pde hd
  let Hplus : ℂ → Vec3 := fun z ↦ pderivX f z + crossProd3 (f z) (pderivY f z)
  let Hminus : ℂ → Vec3 := fun z ↦ pderivX f z - crossProd3 (f z) (pderivY f z)
  let Uplus : Set ℂ := interior {z | Hplus z = 0}
  let Uminus : Set ℂ := interior {z | Hminus z = 0}
  have hcover : Uplus ∪ Uminus = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨δ, hδ, hdich, _⟩ := local_ball_dichotomy_any hd z
    rcases hdich with h1 | h2
    · exact Or.inl (mem_interior.mpr ⟨Metric.ball z δ, h1, Metric.isOpen_ball,
        Metric.mem_ball_self hδ⟩)
    · exact Or.inr (mem_interior.mpr ⟨Metric.ball z δ, h2, Metric.isOpen_ball,
        Metric.mem_ball_self hδ⟩)
  have hboth_imp_zero : ∀ z, Hplus z = 0 → Hminus z = 0 → pderivX f z = 0 ∧ pderivY f z = 0 :=
    fun z hp hm ↦ by
      have hfx0 : pderivX f z = 0 := by
        ext i; have hp_i := congrArg (fun v : Vec3 ↦ v i) hp
        have hm_i := congrArg (fun v : Vec3 ↦ v i) hm
        simp only [Hplus, Hminus, PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_zero,
          Pi.zero_apply] at hp_i hm_i ⊢; linarith
      have hcr0 : crossProd3 (f z) (pderivY f z) = 0 := by simpa [Hplus, hfx0] using hp
      have hnsq : ‖crossProd3 (f z) (pderivY f z)‖ ^ 2 =
          ‖f z‖ ^ 2 * ‖pderivY f z‖ ^ 2 - ⟪f z, pderivY f z⟫ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three,
          Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, crossProd3_apply_zero,
          crossProd3_apply_one, crossProd3_apply_two]; ring
      rw [hcr0, norm_zero, hnorm z, (unit_map_pderiv_orth hcf hnorm z).2] at hnsq
      exact ⟨hfx0, norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
  let W : Set ℂ := Uplus ∩ Uminus
  have hW_open : IsOpen W := isOpen_interior.inter isOpen_interior
  have hW_closed : IsClosed W := by
    rw [← closure_subset_iff_isClosed]; intro z₁ hz₁
    obtain ⟨δ, hδ, _, hzero⟩ := local_ball_dichotomy_any hd z₁
    obtain ⟨w, hwW, hdist⟩ := Metric.mem_closure_iff.mp hz₁ δ hδ
    have hev : ∀ᶠ ζ in 𝓝 w, pderivX (d ∘ stereo) ζ = 0 ∧ pderivY (d ∘ stereo) ζ = 0 :=
      Filter.eventually_of_mem (hW_open.mem_nhds hwW) fun ζ ⟨hζp, hζm⟩ ↦
        hboth_imp_zero ζ (interior_subset hζp) (interior_subset hζm)
    have hball0 := hzero w (by rwa [Metric.mem_ball, dist_comm]) hev
    exact ⟨mem_interior.mpr ⟨Metric.ball z₁ δ, fun z hz ↦ by
        simp [Hplus, f, (hball0 z hz).1, (hball0 z hz).2], Metric.isOpen_ball,
        Metric.mem_ball_self hδ⟩,
      mem_interior.mpr ⟨Metric.ball z₁ δ, fun z hz ↦ by
        simp [Hminus, f, (hball0 z hz).1, (hball0 z hz).2], Metric.isOpen_ball,
        Metric.mem_ball_self hδ⟩⟩
  rcases isClopen_iff.mp ⟨hW_closed, hW_open⟩ with hW_emp | hW_univ
  · have hUp_closed : IsClosed Uplus := by
      have hcompl : Uplus = Uminusᶜ := by
        ext z; constructor
        · intro hzp hzm; have : z ∈ W := ⟨hzp, hzm⟩; rw [hW_emp] at this; exact this
        · intro hzm; exact (hcover.symm ▸ Set.mem_univ z).resolve_right hzm
      rw [hcompl]; exact isOpen_interior.isClosed_compl
    rcases isClopen_iff.mp ⟨hUp_closed, isOpen_interior⟩ with hUp_emp | hUp_univ
    · refine Or.inr fun z ↦ ?_
      have hz : z ∈ Uplus ∪ Uminus := hcover.symm ▸ Set.mem_univ z
      rw [hUp_emp, Set.empty_union] at hz; exact interior_subset hz
    · exact Or.inl fun z ↦ interior_subset (hUp_univ.symm ▸ Set.mem_univ z)
  · exact Or.inl fun z ↦ interior_subset ((hW_univ.symm ▸ Set.mem_univ z).1)

private lemma sphereAngDeriv_stereo_eq {d : Vec3 → Vec3} (hd : IsSmoothSphereHarmonic d)
    (z : ℂ) (i : Fin 3)
    (hwg : ∀ k : Fin 3, weakSphereGrad d k (stereo z) = sphereVecGrad k d (stereo z)) :
    sphereAngDeriv d i (stereo z) = (stereoDenom z / 2) ^ 2 •
      ((-(pderivY stereo z i)) • pderivX (d ∘ stereo) z +
        pderivX stereo z i • pderivY (d ∘ stereo) z) := by
  obtain ⟨_, _, _, _, _, hcx, hcy⟩ := stereo_frame_identities z
  have hsvg : ∀ k : Fin 3, weakSphereGrad d k (stereo z) = (stereoDenom z / 2) ^ 2 •
      (pderivX stereo z k • pderivX (d ∘ stereo) z +
        pderivY stereo z k • pderivY (d ∘ stereo) z) := fun k ↦ by
    rw [hwg k, sphereVecGrad_stereo_eq
      (((isSmoothSphereHarmonic_def d).mp hd).1.of_le (by simp)) z k]
  have h1 := congrArg (fun v : Vec3 ↦ v i) hcx
  have h2 := congrArg (fun v : Vec3 ↦ v i) hcy
  ext α
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, crossProd3_apply_zero,
      crossProd3_apply_one, crossProd3_apply_two, PiLp.neg_apply] at h1 h2
     simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sphereAngDeriv_zero, sphereAngDeriv_one,
      sphereAngDeriv_two, hsvg, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
     linear_combination (stereoDenom z / 2) ^ 2 *
      (-(pderivX (d ∘ stereo) z α) * h1 - pderivY (d ∘ stereo) z α * h2))

private lemma bac_cab_unit_orth {u v : Vec3} (hu : ‖u‖ = 1) (huv : ⟪u, v⟫ = 0) :
    crossProd3 u (crossProd3 u v) = -v := by
  have hn : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 :=
    (mem_sphere_zero_one_three_iff u).mp (mem_sphere_zero_iff_norm.mpr hu)
  rw [PiLp.inner_apply] at huv
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at huv
  ext α; fin_cases α <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.neg_apply,
      crossProd3_apply_zero, crossProd3_apply_one, crossProd3_apply_two])
  · linear_combination u 0 * huv - v 0 * hn
  · linear_combination u 1 * huv - v 1 * hn
  · linear_combination u 2 * huv - v 2 * hn

private lemma cr_ang_of_planar_chirality {d : Vec3 → Vec3} (hd : IsSmoothSphereHarmonic d)
    {s : ℝ} (hs : s ^ 2 = 1) {z : ℂ} (i : Fin 3)
    (hwg : ∀ k : Fin 3, weakSphereGrad d k (stereo z) = sphereVecGrad k d (stereo z))
    (hchir : pderivX (d ∘ stereo) z +
      s • crossProd3 ((d ∘ stereo) z) (pderivY (d ∘ stereo) z) = 0) :
    crossProd3 (d (stereo z)) (sphereAngDeriv d i (stereo z)) =
      (-s) • weakSphereGrad d i (stereo z) := by
  obtain ⟨hcf, hnorm, _⟩ := harmonic_planar_pde hd
  have hfy_orth : ⟪(d ∘ stereo) z, pderivY (d ∘ stereo) z⟫ = 0 :=
    (unit_map_pderiv_orth hcf hnorm z).2
  have hcr_fx : crossProd3 (d (stereo z)) (pderivX (d ∘ stereo) z) =
      s • pderivY (d ∘ stereo) z := by
    have hc := congrArg (crossProd3 ((d ∘ stereo) z)) hchir
    have hlin : crossProd3 ((d ∘ stereo) z)
        (pderivX (d ∘ stereo) z + s • crossProd3 ((d ∘ stereo) z) (pderivY (d ∘ stereo) z)) =
        crossProd3 ((d ∘ stereo) z) (pderivX (d ∘ stereo) z) +
          s • crossProd3 ((d ∘ stereo) z)
            (crossProd3 ((d ∘ stereo) z) (pderivY (d ∘ stereo) z)) := by
      ext α; fin_cases α <;> (simp; ring)
    rw [hlin, crossProd3_zero_right, bac_cab_unit_orth (hnorm z) hfy_orth] at hc
    ext α; have hα := congrArg (fun v : Vec3 ↦ v α) hc
    simp only [Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply] at hα ⊢; linarith
  have hcr_fy : crossProd3 (d (stereo z)) (pderivY (d ∘ stereo) z) =
      (-s) • pderivX (d ∘ stereo) z := by
    ext α; have hα := congrArg (fun v : Vec3 ↦ v α) hchir
    simp only [Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_zero,
      Pi.zero_apply] at hα ⊢
    linear_combination s * hα - crossProd3 (d (stereo z)) (pderivY (d ∘ stereo) z) α * hs
  rw [sphereAngDeriv_stereo_eq hd z i hwg, hwg i,
    sphereVecGrad_stereo_eq (((isSmoothSphereHarmonic_def d).mp hd).1.of_le (by simp)) z i]
  ext α
  have h1 := congrArg (fun v : Vec3 ↦ v α) hcr_fx
  have h2 := congrArg (fun v : Vec3 ↦ v α) hcr_fy
  fin_cases α <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, crossProd3_apply_zero, crossProd3_apply_one, crossProd3_apply_two] at h1 h2 ⊢
     linear_combination (stereoDenom z / 2) ^ 2 *
       (-(pderivY stereo z i) * h1 + pderivX stereo z i * h2))

end ChiralityProof

/-- **Wood's harmonic-map chirality theorem on $\mathbb{S}^2$** (Wood 1977; Eells & Lemaire 1978,
Section 11): every smooth harmonic map $d : \mathbb{S}^2 \to \mathbb{S}^2$ is either
holomorphic ($E_{\bar{\partial}}(d) = 0$) or anti-holomorphic ($E_\partial(d) = 0$). -/
theorem isSmoothSphereHarmonic_chirality {d : Vec3 → Vec3} (hd : IsSmoothSphereHarmonic d) :
    sphereAntiHolEnergy d = 0 ∨ sphereHolEnergy d = 0 := by
  have hwg_ae : ∀ᵐ p : Metric.sphere (0 : Vec3) 1 ∂sphereMeasure2,
      ∀ k : Fin 3, weakSphereGrad d k p.1 = sphereVecGrad k d p.1 :=
    ae_all_iff.mpr fun k ↦ weakSphereGrad_ae_eq_sphereVecGrad isOpen_W0 sphere_subset_compl_zero
      (((isSmoothSphereHarmonic_def d).mp hd).1.of_le (by simp)) k
  let sp : Metric.sphere (0 : Vec3) 1 := ⟨-northPole, by simp⟩
  have hne_sp : ∀ᵐ p : Metric.sphere (0 : Vec3) 1 ∂sphereMeasure2, p ≠ sp := by
    rw [ae_iff (μ := sphereMeasure2)]
    simpa [Set.ofPred_eq_eq_singleton] using sphereMeasure2_singleton sp
  have hsurj : ∀ p : Metric.sphere (0 : Vec3) 1, p ≠ sp → ∃ z : ℂ, stereo z = p.1 := fun p hp ↦ by
    have hn := (mem_sphere_zero_one_three_iff p.1).mp p.2
    have hp2_gt : -1 < p.1 2 := by
      refine lt_of_le_of_ne (by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]) fun h ↦
        hp (Subtype.ext ?_)
      have h0 : p.1 0 = 0 := by nlinarith [sq_nonneg (p.1 1)]
      have h1 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 0)]
      ext i; fin_cases i <;> simp [sp, h0, h1, ← h]
    have hden : 1 + p.1 2 ≠ 0 := by linarith
    let z : ℂ := ⟨p.1 0 / (1 + p.1 2), p.1 1 / (1 + p.1 2)⟩
    have hDz : stereoDenom z = 2 / (1 + p.1 2) := by
      dsimp [stereoDenom, z]; field_simp [hden]; linear_combination hn
    refine ⟨z, ?_⟩; ext i; fin_cases i
    · dsimp [stereo, z]; rw [hDz]; field_simp [hden]
    · dsimp [stereo, z]; rw [hDz]; field_simp [hden]
    · dsimp [stereo, z]; rw [hDz]; field_simp [hden]; linear_combination -hn
  rcases global_planar_chirality hd with hplus | hminus
  · refine Or.inl ?_
    rw [sphereAntiHolEnergy_def, integral_congr_ae ((hwg_ae.and hne_sp).mono fun p ⟨hwg, hp⟩ ↦
      Finset.sum_eq_zero fun i _ ↦ ?_), integral_zero, mul_zero]
    obtain ⟨z, hz⟩ := hsurj p hp
    have hcr := cr_ang_of_planar_chirality hd (s := 1) (by norm_num) i
      (fun k ↦ by rw [hz]; exact hwg k) (by simpa using hplus z)
    rw [← hz, hcr, neg_one_smul, add_neg_cancel, norm_zero, zero_pow two_ne_zero]
  · refine Or.inr ?_
    rw [sphereHolEnergy_def, integral_congr_ae ((hwg_ae.and hne_sp).mono fun p ⟨hwg, hp⟩ ↦
      Finset.sum_eq_zero fun i _ ↦ ?_), integral_zero, mul_zero]
    obtain ⟨z, hz⟩ := hsurj p hp
    have hcr := cr_ang_of_planar_chirality hd (s := -1) (by norm_num) i
      (fun k ↦ by rw [hz]; exact hwg k) (by simpa [sub_eq_add_neg] using hminus z)
    rw [← hz, hcr, neg_neg, one_smul, sub_self, norm_zero, zero_pow two_ne_zero]

end PaperLib.EricksenLeslie

end
