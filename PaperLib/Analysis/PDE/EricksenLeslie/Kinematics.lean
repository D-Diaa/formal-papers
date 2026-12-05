module

public import PaperLib.Analysis.PDE.EricksenLeslie.TangentialCalculus

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Spherical Velocity Kinematics, Korn–Bochner Identity, Sharp Poincaré, and Sobolev Interpolation

Tangential velocity gradients, Levi-Civita covariant derivatives, rate-of-strain and vorticity
tensors, spherical directional transport and covariant convection, weakly divergence-free tangent
$L^2$ velocity fields, iterated $\mathrm{SO}(3)$ Killing derivatives, and Killing $H^k$ / $C^k$
norms on $\mathbb{S}^2$, with the pointwise Weitzenböck relation, integral Korn–Bochner identity,
strain rigidity, sharp Poincaré inequalities, Killing-rotation sharpness, Killing Sobolev
interpolation, and exponential $H^k$ decay transfer under standard Lean axioms.

## Main declarations

- `PaperLib.EricksenLeslie.sphereDiv`, `PaperLib.EricksenLeslie.sphereVelGrad`,
  `PaperLib.EricksenLeslie.sphereVelGradNormSq`, `PaperLib.EricksenLeslie.sphereCovDeriv`,
  `PaperLib.EricksenLeslie.sphereCovDerivNormSq`, `PaperLib.EricksenLeslie.sphereStrain`,
  `PaperLib.EricksenLeslie.sphereVorticity`, `PaperLib.EricksenLeslie.sphereStrainNormSq`,
  `PaperLib.EricksenLeslie.sphereDirTransport`, `PaperLib.EricksenLeslie.sphereConvect`,
  `PaperLib.EricksenLeslie.IsDivFreeTangentL2`, `PaperLib.EricksenLeslie.killingDerivVec`,
  `PaperLib.EricksenLeslie.iteratedKillingDeriv`, `PaperLib.EricksenLeslie.sphereHkNormSq`,
  `PaperLib.EricksenLeslie.sphereCkNorm`, `PaperLib.EricksenLeslie.rotVelocityField`
- `PaperLib.EricksenLeslie.integral_eq_zero_of_isDivFreeTangentL2`,
  `PaperLib.EricksenLeslie.sphereCovDerivNormSq_add_norm_sq_eq`,
  `PaperLib.EricksenLeslie.integral_sphereStrainNormSq_eq_half_covDeriv`,
  `PaperLib.EricksenLeslie.sphereL2NormSq_le_integral_sphereCovDerivNormSq`,
  `PaperLib.EricksenLeslie.sphereHkNormSq_le_sqrt_four_pi_mul`,
  `PaperLib.EricksenLeslie.exists_exp_hk_decay_of_l2_decay_and_ck_bound`

## References

- L. Evans, *Partial Differential Equations*, American Mathematical Society, 2010,
  doi:10.1090/gsm/019.
- M.-C. Hong, *Global existence of solutions of the simplified Ericksen–Leslie system in
  dimension two*, Calc. Var. Partial Differential Equations **40** (2010), no. 1–2, 15–36,
  doi:10.1007/s00526-010-0331-5.
- F. Lin & C. Liu, *Partial regularity of the dynamic system modeling the flow of liquid
  crystals*, Discrete Contin. Dyn. Syst. **2** (1996), no. 1, 1–22, doi:10.3934/dcds.1996.2.1.
- F.-H. Lin & C. Liu, *Existence of Solutions for the Ericksen-Leslie System*, Arch. Ration.
  Mech. Anal. **154** (2000), no. 2, 135–156, doi:10.1007/s002050000102.
- V. G. Maz’ja, *Sobolev Spaces*, Springer Berlin Heidelberg, 1985,
  doi:10.1007/978-3-662-09922-3.
- M. E. Taylor, *Partial Differential Equations I*, Springer New York, 2010,
  doi:10.1007/978-1-4419-7055-8.
- M. Wang & W. Wang, *Global existence of weak solution for the 2-D Ericksen–Leslie system*,
  Calc. Var. Partial Differential Equations **51** (2013), no. 3–4, 915–962,
  doi:10.1007/s00526-013-0700-y.
-/

public section

namespace PaperLib.EricksenLeslie

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

private noncomputable abbrev S2 := Metric.sphere (0 : Vec3) 1

private lemma diffAt_c1 {W : Set Vec3} (hW : IsOpen W) {f : Vec3 → ℝ} (hf : ContDiffOn ℝ 1 f W)
    {x : Vec3} (hx : x ∈ W) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero

private lemma proj_cd {n : WithTop ℕ∞} {W : Set Vec3} {u : Vec3 → Vec3}
    (hu : ContDiffOn ℝ n u W) (i : Fin 3) : ContDiffOn ℝ n (fun y ↦ u y i) W :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hu (Set.mapsTo_univ _ _)

private lemma cont_sph {E : Type*} [TopologicalSpace E] {W : Set Vec3} (hW_sub : S2 ⊆ W)
    {f : Vec3 → E} (hf : ContinuousOn f W) : Continuous (fun z : S2 ↦ f z.1) :=
  hf.comp_continuous continuous_subtype_val fun z ↦ hW_sub z.2

private lemma cont_coord (i : Fin 3) : Continuous (fun z : S2 ↦ z.1 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val

private lemma int_sph {f : S2 → ℝ} (hf : Continuous f) : Integrable f sphereMeasure2 :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma int_sum_sph {ι : Type*} (s : Finset ι) {f : ι → S2 → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ z, (∑ i ∈ s, f i z) ∂sphereMeasure2) = ∑ i ∈ s, ∫ z, f i z ∂sphereMeasure2 :=
  integral_finsetSum s fun i hi ↦ int_sph (hf i hi)

private lemma sum_sq_nonneg {f : Fin 3 → Fin 3 → ℝ} :
    0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, f i j ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma norm_sq_vec3 (v : Vec3) : ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma inner_vec3 (u v : Vec3) : ⟪u, v⟫ = ∑ i : Fin 3, u i * v i := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, mul_comm]

/-! ### Spherical kinematic operators and algebraic decompositions -/

/-- Tangential spherical divergence $\mathrm{div}_{\mathbb{S}^2} u(x) =
\sum_{i=1}^3 (\nabla_{\mathbb{S}^2} u_i(x))_i$. -/
noncomputable def sphereDiv (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, sphereGrad (fun y ↦ u y i) x i

lemma sphereDiv_def (u : Vec3 → Vec3) :
    sphereDiv u = fun x ↦ ∑ i : Fin 3, sphereGrad (fun y ↦ u y i) x i := by rfl

@[grind =] lemma sphereDiv_apply (u : Vec3 → Vec3) (x : Vec3) :
    sphereDiv u x = ∑ i : Fin 3, sphereGrad (fun y ↦ u y i) x i := by rfl

/-- Ambient tangential velocity gradient $(\underline{D} u)_{ij}(x) =
(\nabla_{\mathbb{S}^2} u_i(x))_j$. -/
noncomputable def sphereVelGrad (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) : ℝ :=
  sphereGrad (fun y ↦ u y i) x j

lemma sphereVelGrad_def (u : Vec3 → Vec3) :
    sphereVelGrad u = fun x i j ↦ sphereGrad (fun y ↦ u y i) x j := by rfl

@[grind =] lemma sphereVelGrad_apply (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    sphereVelGrad u x i j = sphereGrad (fun y ↦ u y i) x j := by rfl

/-- Squared Frobenius norm $|\underline{D} u(x)|^2 = \sum_{i,j=1}^3 (\underline{D} u)_{ij}(x)^2$. -/
noncomputable def sphereVelGradNormSq (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, sphereVelGrad u x i j ^ 2

lemma sphereVelGradNormSq_def (u : Vec3 → Vec3) :
    sphereVelGradNormSq u = fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, sphereVelGrad u x i j ^ 2 := by rfl

@[grind =] lemma sphereVelGradNormSq_apply (u : Vec3 → Vec3) (x : Vec3) :
    sphereVelGradNormSq u x = ∑ i : Fin 3, ∑ j : Fin 3, sphereVelGrad u x i j ^ 2 := by rfl

/-- Nonnegativity $0 \le |\underline{D} u(x)|^2$. -/
theorem sphereVelGradNormSq_nonneg (u : Vec3 → Vec3) (x : Vec3) : 0 ≤ sphereVelGradNormSq u x :=
  sum_sq_nonneg

/-- Intrinsic Levi-Civita covariant derivative $(D_{g_0} u)_{ij}(x) =
(\underline{D} u)_{ij}(x) + x_i u_j(x)$. -/
noncomputable def sphereCovDeriv (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) : ℝ :=
  sphereVelGrad u x i j + x i * u x j

lemma sphereCovDeriv_def (u : Vec3 → Vec3) :
    sphereCovDeriv u = fun x i j ↦ sphereVelGrad u x i j + x i * u x j := by rfl

@[grind =] lemma sphereCovDeriv_apply (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    sphereCovDeriv u x i j = sphereVelGrad u x i j + x i * u x j := by rfl

/-- Squared Frobenius norm $|D_{g_0} u(x)|^2 = \sum_{i,j=1}^3 (D_{g_0} u)_{ij}(x)^2$. -/
noncomputable def sphereCovDerivNormSq (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, sphereCovDeriv u x i j ^ 2

lemma sphereCovDerivNormSq_def (u : Vec3 → Vec3) : sphereCovDerivNormSq u =
    fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, sphereCovDeriv u x i j ^ 2 := by rfl

@[grind =] lemma sphereCovDerivNormSq_apply (u : Vec3 → Vec3) (x : Vec3) :
    sphereCovDerivNormSq u x = ∑ i : Fin 3, ∑ j : Fin 3, sphereCovDeriv u x i j ^ 2 := by rfl

/-- Nonnegativity $0 \le |D_{g_0} u(x)|^2$. -/
theorem sphereCovDerivNormSq_nonneg (u : Vec3 → Vec3) (x : Vec3) :
    0 ≤ sphereCovDerivNormSq u x := sum_sq_nonneg

/-- Symmetric rate-of-strain tensor $A_{ij}(u)(x) =
\frac{1}{2}((\underline{D} u)_{ij}(x) + (\underline{D} u)_{ji}(x))$. -/
noncomputable def sphereStrain (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (sphereVelGrad u x i j + sphereVelGrad u x j i)

lemma sphereStrain_def (u : Vec3 → Vec3) : sphereStrain u =
    fun x i j ↦ (1 / 2 : ℝ) * (sphereVelGrad u x i j + sphereVelGrad u x j i) := by rfl

@[grind =] lemma sphereStrain_apply (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    sphereStrain u x i j = (1 / 2 : ℝ) * (sphereVelGrad u x i j + sphereVelGrad u x j i) := by rfl

/-- Skew-symmetric vorticity tensor $\Omega_{ij}(u)(x) =
\frac{1}{2}((\underline{D} u)_{ij}(x) - (\underline{D} u)_{ji}(x))$. -/
noncomputable def sphereVorticity (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (sphereVelGrad u x i j - sphereVelGrad u x j i)

lemma sphereVorticity_def (u : Vec3 → Vec3) : sphereVorticity u =
    fun x i j ↦ (1 / 2 : ℝ) * (sphereVelGrad u x i j - sphereVelGrad u x j i) := by rfl

@[grind =] lemma sphereVorticity_apply (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    sphereVorticity u x i j =
      (1 / 2 : ℝ) * (sphereVelGrad u x i j - sphereVelGrad u x j i) := by rfl

/-- Squared Frobenius norm $\|A(u)(x)\|_F^2 = \sum_{i,j=1}^3 A_{ij}(u)(x)^2$. -/
noncomputable def sphereStrainNormSq (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, sphereStrain u x i j ^ 2

lemma sphereStrainNormSq_def (u : Vec3 → Vec3) :
    sphereStrainNormSq u = fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, sphereStrain u x i j ^ 2 := by rfl

@[grind =] lemma sphereStrainNormSq_apply (u : Vec3 → Vec3) (x : Vec3) :
    sphereStrainNormSq u x = ∑ i : Fin 3, ∑ j : Fin 3, sphereStrain u x i j ^ 2 := by rfl

/-- Nonnegativity $0 \le \|A(u)(x)\|_F^2$. -/
theorem sphereStrainNormSq_nonneg (u : Vec3 → Vec3) (x : Vec3) : 0 ≤ sphereStrainNormSq u x :=
  sum_sq_nonneg

/-- Matrix-vector action $(A(u)(x) v)_i = \sum_{j=1}^3 A_{ij}(u)(x) v_j$. -/
noncomputable def sphereStrainMulVec (u : Vec3 → Vec3) (x v : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, sphereStrain u x i j * v j

lemma sphereStrainMulVec_def (u : Vec3 → Vec3) (x v : Vec3) : sphereStrainMulVec u x v =
    WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, sphereStrain u x i j * v j := by rfl

@[simp, grind =] lemma sphereStrainMulVec_apply (u : Vec3 → Vec3) (x v : Vec3) (i : Fin 3) :
    sphereStrainMulVec u x v i = ∑ j : Fin 3, sphereStrain u x i j * v j := by rfl

/-- Matrix-vector action $(\Omega(u)(x) v)_i = \sum_{j=1}^3 \Omega_{ij}(u)(x) v_j$. -/
noncomputable def sphereVorticityMulVec (u : Vec3 → Vec3) (x v : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, sphereVorticity u x i j * v j

lemma sphereVorticityMulVec_def (u : Vec3 → Vec3) (x v : Vec3) : sphereVorticityMulVec u x v =
    WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, sphereVorticity u x i j * v j := by rfl

@[simp, grind =] lemma sphereVorticityMulVec_apply (u : Vec3 → Vec3) (x v : Vec3) (i : Fin 3) :
    sphereVorticityMulVec u x v i = ∑ j : Fin 3, sphereVorticity u x i j * v j := by rfl

/-- Spherical directional transport $((u \cdot \nabla_{\mathbb{S}^2}) d)_\alpha(x) =
\langle u(x), \nabla_{\mathbb{S}^2} d_\alpha(x)\rangle$. -/
noncomputable def sphereDirTransport (u d : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun α ↦ ⟪u x, sphereGrad (fun y ↦ d y α) x⟫

lemma sphereDirTransport_def (u d : Vec3 → Vec3) (x : Vec3) : sphereDirTransport u d x =
    WithLp.toLp 2 fun α ↦ ⟪u x, sphereGrad (fun y ↦ d y α) x⟫ := by rfl

@[simp, grind =] lemma sphereDirTransport_apply (u d : Vec3 → Vec3) (x : Vec3) (α : Fin 3) :
    sphereDirTransport u d x α = ⟪u x, sphereGrad (fun y ↦ d y α) x⟫ := by rfl

/-- Tangential covariant convection $(D_u u)(x) =
\Pi_{T_x \mathbb{S}^2}((u \cdot \nabla_{\mathbb{S}^2}) u(x))$. -/
noncomputable def sphereConvect (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  tangentProj x (sphereDirTransport u u x)

lemma sphereConvect_def (u : Vec3 → Vec3) :
    sphereConvect u = fun x ↦ tangentProj x (sphereDirTransport u u x) := by rfl

@[grind =] lemma sphereConvect_apply (u : Vec3 → Vec3) (x : Vec3) :
    sphereConvect u x = tangentProj x (sphereDirTransport u u x) := by rfl

/-- Symmetry $A_{ij}(u)(x) = A_{ji}(u)(x)$ of the spherical rate-of-strain tensor. -/
theorem sphereStrain_symm (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    sphereStrain u x i j = sphereStrain u x j i := by simp only [sphereStrain_apply]; ring

/-- Skew-symmetry $\Omega_{ij}(u)(x) = -\Omega_{ji}(u)(x)$ of the spherical vorticity tensor. -/
theorem sphereVorticity_skew (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    sphereVorticity u x i j = -sphereVorticity u x j i := by simp only [sphereVorticity_apply]; ring

/-- Symmetric/skew decomposition $(\underline{D} u)_{ij}(x) =
A_{ij}(u)(x) + \Omega_{ij}(u)(x)$. -/
theorem sphereVelGrad_eq_strain_add_vorticity (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    sphereVelGrad u x i j = sphereStrain u x i j + sphereVorticity u x i j := by
  simp only [sphereStrain_apply, sphereVorticity_apply]; ring

/-- Trace identity $\sum_{i=1}^3 A_{ii}(u)(x) = \mathrm{div}_{\mathbb{S}^2} u(x)$. -/
theorem trace_sphereStrain_eq_sphereDiv (u : Vec3 → Vec3) (x : Vec3) :
    (∑ i : Fin 3, sphereStrain u x i i) = sphereDiv u x := by
  simp only [sphereDiv_apply, sphereStrain_apply, sphereVelGrad_apply, Fin.sum_univ_three]; ring

/-- Skew-orthogonality $\langle \Omega(u)(x) v, v\rangle = 0$ of the vorticity action. -/
theorem inner_sphereVorticityMulVec_self (u : Vec3 → Vec3) (x v : Vec3) :
    ⟪sphereVorticityMulVec u x v, v⟫ = 0 := by
  simp only [inner_vec3, Fin.sum_univ_three, sphereVorticityMulVec_apply, sphereVorticity_apply]
  ring

private lemma cont_velGrad {W : Set Vec3} (hW_open : IsOpen W) (hW_sub : S2 ⊆ W)
    {u : Vec3 → Vec3} (hu : ContDiffOn ℝ 1 u W) (i j : Fin 3) :
    Continuous (fun z : S2 ↦ sphereVelGrad u z.1 i j) :=
  continuous_sphereGrad_on_sphere hW_open hW_sub (proj_cd hu i) j

private lemma int_norm_sq {W : Set Vec3} (hW_sub : S2 ⊆ W) {u : Vec3 → Vec3}
    (hu : ContinuousOn u W) : Integrable (fun z : S2 ↦ ‖u z.1‖ ^ 2) sphereMeasure2 :=
  int_sph ((cont_sph hW_sub hu).norm.pow 2)

private lemma int_velGradNormSq {W : Set Vec3} (hW_open : IsOpen W) (hW_sub : S2 ⊆ W)
    {u : Vec3 → Vec3} (hu : ContDiffOn ℝ 1 u W) :
    Integrable (fun z : S2 ↦ sphereVelGradNormSq u z.1) sphereMeasure2 :=
  int_sph (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (cont_velGrad hW_open hW_sub hu i j).pow 2)

/-! ### Weakly divergence-free tangent $L^2$ fields and orthogonality identities -/

/-- Weakly divergence-free tangent $L^2$ velocity field on $\mathbb{S}^2$:
$u|_{\mathbb{S}^2} \in L^2(\mathbb{S}^2; \mathbb{R}^3)$, $\langle u(z), z\rangle = 0$ a.e., and
$\int_{\mathbb{S}^2} \langle u(z), \nabla_{\mathbb{S}^2} \varphi(z)\rangle\,dv_0(z) = 0$ for all
$\varphi \in C^\infty(\mathbb{R}^3; \mathbb{R})$. -/
def IsDivFreeTangentL2 (u : Vec3 → Vec3) : Prop :=
  MemLp (fun z : Metric.sphere (0 : Vec3) 1 ↦ u z.1) 2 sphereMeasure2 ∧
  (∀ᵐ z : Metric.sphere (0 : Vec3) 1 ∂sphereMeasure2, ⟪u z.1, z.1⟫ = 0) ∧
  ∀ φ : Vec3 → ℝ, ContDiff ℝ ∞ φ →
    (∫ z : Metric.sphere (0 : Vec3) 1, ⟪u z.1, sphereGrad φ z.1⟫ ∂sphereMeasure2) = 0

@[grind =] lemma isDivFreeTangentL2_iff (u : Vec3 → Vec3) :
    IsDivFreeTangentL2 u ↔
      MemLp (fun z : Metric.sphere (0 : Vec3) 1 ↦ u z.1) 2 sphereMeasure2 ∧
      (∀ᵐ z : Metric.sphere (0 : Vec3) 1 ∂sphereMeasure2, ⟪u z.1, z.1⟫ = 0) ∧
      ∀ φ : Vec3 → ℝ, ContDiff ℝ ∞ φ →
        (∫ z : Metric.sphere (0 : Vec3) 1, ⟪u z.1, sphereGrad φ z.1⟫ ∂sphereMeasure2) = 0 :=
  by rfl

/-- Gradient orthogonality $\int_{\mathbb{S}^2} \langle \nabla_{\mathbb{S}^2} f(z), u(z)\rangle\,
dv_0(z) = 0$ for $f \in C^1(W)$ and $C^1$ tangent divergence-free $u$ on $\mathbb{S}^2$. -/
theorem integral_inner_sphereGrad_eq_zero {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {f : Vec3 → ℝ} {u : Vec3 → Vec3}
    (hf : ContDiffOn ℝ 1 f W) (hu : ContDiffOn ℝ 1 u W)
    (htan : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ⟪u z, z⟫ = 0)
    (hdiv : ∀ z ∈ Metric.sphere (0 : Vec3) 1, sphereDiv u z = 0) :
    (∫ z : Metric.sphere (0 : Vec3) 1, ⟪sphereGrad f z.1, u z.1⟫ ∂sphereMeasure2) = 0 := by
  have hu1 := proj_cd hu; have hpr : ∀ i, ContDiffOn ℝ 1 (fun y ↦ f y * u y i) W := fun i ↦
    hf.mul (hu1 i)
  have hsum : (∫ z : S2, (∑ i, sphereGrad (fun y ↦ f y * u y i) z.1 i) ∂sphereMeasure2) = 0 := by
    rw [int_sum_sph Finset.univ fun i _ ↦ continuous_sphereGrad_on_sphere hW_open hW_sub (hpr i) i,
      Finset.sum_congr rfl fun i _ ↦ integral_sphereGrad_eq_two_mul i hW_open hW_sub (hpr i),
      ← Finset.mul_sum, ← int_sum_sph Finset.univ (f := fun i z ↦ z.1 i * (f z.1 * u z.1 i))
        fun i _ ↦ (cont_coord i).mul ((cont_sph hW_sub hf.continuousOn).mul
          (cont_sph hW_sub (hu1 i).continuousOn))]
    have hr0 : ∀ z : S2, (∑ i, z.1 i * (f z.1 * u z.1 i)) = 0 := fun z ↦ by
      have hz := htan z.1 z.2; simp only [inner_vec3, Fin.sum_univ_three] at hz ⊢
      linear_combination f z.1 * hz
    simp_rw [hr0, integral_zero, mul_zero]
  have hpt : ∀ z : S2, (∑ i, sphereGrad (fun y ↦ f y * u y i) z.1 i) =
      ⟪sphereGrad f z.1, u z.1⟫ := fun z ↦ by
    have hd0 := hdiv z.1 z.2; rw [sphereDiv_apply] at hd0
    simp_rw [fun i ↦ sphereGrad_mul (diffAt_c1 hW_open hf (hW_sub z.2))
      (diffAt_c1 hW_open (hu1 i) (hW_sub z.2)) i,
      Finset.sum_add_distrib, ← Finset.mul_sum, hd0, mul_zero, zero_add]
    rw [inner_vec3]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simpa only [hpt] using hsum

/-- Convection skew-symmetry $\int_{\mathbb{S}^2} \langle (D_u u)(z), u(z)\rangle\,dv_0(z) = 0$
for $C^1$ tangent divergence-free $u$ on $\mathbb{S}^2$. -/
theorem integral_inner_sphereConvect_self_eq_zero {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {u : Vec3 → Vec3} (hu : ContDiffOn ℝ 1 u W)
    (htan : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ⟪u z, z⟫ = 0)
    (hdiv : ∀ z ∈ Metric.sphere (0 : Vec3) 1, sphereDiv u z = 0) :
    (∫ z : Metric.sphere (0 : Vec3) 1,
      ⟪sphereConvect u z.1, u z.1⟫ ∂sphereMeasure2) = 0 := by
  have hu1 := proj_cd hu
  let f : Vec3 → ℝ := fun y ↦ (1 / 2 : ℝ) * ∑ α : Fin 3, u y α * u y α
  have hpt : ∀ z : S2, ⟪sphereConvect u z.1, u z.1⟫ = ⟪sphereGrad f z.1, u z.1⟫ := fun z ↦ by
    have hdu : ∀ α, DifferentiableAt ℝ (fun y ↦ u y α) z.1 := fun α ↦
      diffAt_c1 hW_open (hu1 α) (hW_sub z.2)
    have hgf : ∀ i, sphereGrad f z.1 i =
        ∑ α, u z.1 α * sphereGrad (fun y ↦ u y α) z.1 i := fun i ↦ by
      have hs : DifferentiableAt ℝ (fun y ↦ ∑ α : Fin 3, u y α * u y α) z.1 :=
        DifferentiableAt.fun_sum fun α _ ↦ (hdu α).fun_mul (hdu α)
      have h1 := sphereGrad_mul (differentiableAt_const (1 / 2 : ℝ)) hs i
      rw [sphereGrad_const, PiLp.zero_apply, mul_zero, add_zero,
        sphereGrad_finset_sum_apply Finset.univ (fun α _ ↦ (hdu α).fun_mul (hdu α)) i] at h1
      rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [sphereGrad_mul (hdu α) (hdu α) i]; ring
    rw [sphereConvect_apply, tangentProj_apply, inner_sub_left, real_inner_smul_left,
      real_inner_comm (u z.1) z.1, htan z.1 z.2, mul_zero, sub_zero]
    simp only [inner_vec3, Fin.sum_univ_three, sphereDirTransport_apply, hgf]; ring
  simp_rw [hpt]; exact integral_inner_sphereGrad_eq_zero hW_open hW_sub
    (contDiffOn_const.mul (ContDiffOn.sum fun α _ ↦ (hu1 α).mul (hu1 α))) hu htan hdiv

/-- Automatic zero mean $\int_{\mathbb{S}^2} u(z)\,dv_0(z) = 0$ for every
$u \in L^2_\sigma(\mathbb{S}^2; T\mathbb{S}^2)$. -/
theorem integral_eq_zero_of_isDivFreeTangentL2 {u : Vec3 → Vec3} (hu : IsDivFreeTangentL2 u) :
    (∫ z : Metric.sphere (0 : Vec3) 1, u z.1 ∂sphereMeasure2) = 0 := by
  rcases (isDivFreeTangentL2_iff u).mp hu with ⟨hmem, htan, hweak⟩
  ext i; rw [PiLp.zero_apply]
  change EuclideanSpace.proj (𝕜 := ℝ) i (∫ z : S2, u z.1 ∂sphereMeasure2) = 0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hmem.integrable one_le_two)]
  have hae : (fun z : S2 ↦ u z.1 i) =ᵐ[sphereMeasure2]
      fun z ↦ ⟪u z.1, sphereGrad (fun y : Vec3 ↦ y i) z.1⟫ := by
    filter_upwards [htan] with z hz
    simp only [inner_vec3, sphereGrad_coord, Fin.sum_univ_three] at hz ⊢
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      ↓reduceIte, Fin.reduceEq] <;> first
      | linear_combination z.1 0 * hz | linear_combination z.1 1 * hz
      | linear_combination z.1 2 * hz
  rw [show (fun z : S2 ↦ EuclideanSpace.proj (𝕜 := ℝ) i (u z.1)) = fun z ↦ u z.1 i from rfl,
    integral_congr_ae hae]
  exact hweak (fun y : Vec3 ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- The zero vector field belongs to $L^2_\sigma(\mathbb{S}^2; T\mathbb{S}^2)$. -/
theorem isDivFreeTangentL2_zero : IsDivFreeTangentL2 (fun _ : Vec3 ↦ (0 : Vec3)) :=
  ⟨MemLp.zero, Eventually.of_forall fun _ ↦ inner_zero_left _, fun _ _ ↦ by simp⟩

/-- The constant vector field $u \equiv e_3$ does not belong to
$L^2_\sigma(\mathbb{S}^2; T\mathbb{S}^2)$. -/
theorem not_isDivFreeTangentL2_const_northPole :
    ¬ IsDivFreeTangentL2 (fun _ : Vec3 ↦ northPole) := fun h ↦ by
  have hc := congrArg (fun v : Vec3 ↦ v 2) (integral_eq_zero_of_isDivFreeTangentL2 h)
  rw [integral_const, sphereMeasure2_real_univ] at hc
  simp only [PiLp.smul_apply, smul_eq_mul, northPole_apply, ↓reduceIte, mul_one,
    PiLp.zero_apply] at hc; linarith [Real.pi_pos]

/-! ### Pointwise Weitzenböck relation and strain lower bound -/

/-- Normal contraction $\sum_{i=1}^3 z_i (\underline{D} u)_{ij}(z) = -u_j(z)$ on $\mathbb{S}^2$
for any $C^1$ tangent field $u$. -/
theorem sum_mul_sphereVelGrad_eq_neg {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {u : Vec3 → Vec3} (hu : ContDiffOn ℝ 1 u W)
    (htan : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ⟪u z, z⟫ = 0)
    {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) (j : Fin 3) :
    (∑ i : Fin 3, z i * sphereVelGrad u z i j) = -(u z j) := by
  have hu1 := proj_cd hu
  have hg0 : ∀ y ∈ S2, (∑ i, u y i * y i) = 0 := fun y hy ↦ by
    simpa only [inner_vec3] using htan y hy
  have hgrad0 := sphereGrad_eq_zero_on_sphere hW_open hW_sub
    (ContDiffOn.sum fun i _ ↦ (hu1 i).mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn)
    hg0 hz j
  have hdu : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) z := fun i ↦
    diffAt_c1 hW_open (hu1 i) (hW_sub hz)
  have hdy : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Vec3 ↦ y i) z := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  rw [show (fun x ↦ ∑ i : Fin 3, u x i * (EuclideanSpace.proj (𝕜 := ℝ) i) x) =
        fun x ↦ ∑ i : Fin 3, u x i * x i from rfl,
    sphereGrad_finset_sum_apply Finset.univ (fun i _ ↦ (hdu i).fun_mul (hdy i)) j] at hgrad0
  have hterm : ∀ i : Fin 3, sphereGrad (fun y ↦ u y i * y i) z j =
      u z i * sphereGrad (fun y : Vec3 ↦ y i) z j + z i * sphereGrad (fun y ↦ u y i) z j :=
    fun i ↦ sphereGrad_mul (hdu i) (hdy i) j
  simp_rw [hterm, sphereGrad_coord] at hgrad0
  have hgz := hg0 z hz; simp only [Fin.sum_univ_three, sphereVelGrad_apply] at hgrad0 hgz ⊢
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ↓reduceIte, Fin.reduceEq] at hgrad0 ⊢ <;> first
    | linear_combination hgrad0 + z 0 * hgz | linear_combination hgrad0 + z 1 * hgz
    | linear_combination hgrad0 + z 2 * hgz

/-- Pointwise Weitzenböck norm identity $|D_{g_0} u(z)|^2 + \|u(z)\|^2 = |\underline{D} u(z)|^2$
on $\mathbb{S}^2$ for any $C^1$ tangent field $u$. -/
theorem sphereCovDerivNormSq_add_norm_sq_eq {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {u : Vec3 → Vec3} (hu : ContDiffOn ℝ 1 u W)
    (htan : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ⟪u z, z⟫ = 0)
    {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    sphereCovDerivNormSq u z + ‖u z‖ ^ 2 = sphereVelGradNormSq u z := by
  have hnorm := (mem_sphere_zero_one_three_iff z).mp hz
  have hc := sum_mul_sphereVelGrad_eq_neg hW_open hW_sub hu htan hz
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
  rw [sphereCovDerivNormSq_apply, sphereVelGradNormSq_apply, norm_sq_vec3]
  simp only [Fin.sum_univ_three, sphereCovDeriv_apply] at hc0 hc1 hc2 ⊢
  linear_combination 2 * u z 0 * hc0 + 2 * u z 1 * hc1 + 2 * u z 2 * hc2 +
    (u z 0 ^ 2 + u z 1 ^ 2 + u z 2 ^ 2) * hnorm

/-- Pointwise strain lower bound $\frac{1}{2}\|u(z)\|^2 \le \|A(u)(z)\|_F^2$ on $\mathbb{S}^2$
for any $C^1$ tangent field $u$. -/
theorem half_norm_sq_le_sphereStrainNormSq {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {u : Vec3 → Vec3} (hu : ContDiffOn ℝ 1 u W)
    (htan : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ⟪u z, z⟫ = 0)
    {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    (1 / 2 : ℝ) * ‖u z‖ ^ 2 ≤ sphereStrainNormSq u z := by
  have hnorm := (mem_sphere_zero_one_three_iff z).mp hz
  have htan' := htan z hz; simp only [inner_vec3, Fin.sum_univ_three] at htan'
  have hrad : ∀ i, (∑ j, sphereVelGrad u z i j * z j) = 0 := fun i ↦ by
    simpa only [inner_vec3, sphereVelGrad_apply] using sphereGrad_inner_self (fun y ↦ u y i) hz
  have hnc := sum_mul_sphereVelGrad_eq_neg hW_open hW_sub hu htan hz
  have hr0 := hrad 0; have hr1 := hrad 1; have hr2 := hrad 2
  have hc0 := hnc 0; have hc1 := hnc 1; have hc2 := hnc 2
  have hnn : 0 ≤ ∑ i, ∑ j,
      (sphereStrain u z i j + (1 / 2 : ℝ) * (z i * u z j + u z i * z j)) ^ 2 := sum_sq_nonneg
  have hid : (∑ i, ∑ j, (sphereStrain u z i j + (1 / 2 : ℝ) * (z i * u z j + u z i * z j)) ^ 2) =
      sphereStrainNormSq u z - (1 / 2 : ℝ) * ‖u z‖ ^ 2 := by
    rw [sphereStrainNormSq_apply, norm_sq_vec3]
    simp only [Fin.sum_univ_three, sphereStrain_apply] at hr0 hr1 hr2 hc0 hc1 hc2 ⊢
    linear_combination u z 0 * (hc0 + hr0) + u z 1 * (hc1 + hr1) + u z 2 * (hc2 + hr2) +
      (1 / 2 : ℝ) * (u z 0 ^ 2 + u z 1 ^ 2 + u z 2 ^ 2) * hnorm +
      (1 / 2 : ℝ) * (u z 0 * z 0 + u z 1 * z 1 + u z 2 * z 2) * htan'
  linarith

/-! ### Integral Korn–Bochner identity, strain rigidity, and sharp Poincaré inequalities -/

/-- Integral Korn–Bochner identity $\int_{\mathbb{S}^2} \|A(u)(z)\|_F^2\,dv_0(z) =
\frac{1}{2}\int_{\mathbb{S}^2} |D_{g_0} u(z)|^2\,dv_0(z)$ for $C^2$ tangent divergence-free
velocity fields $u$ on $\mathbb{S}^2$. -/
theorem integral_sphereStrainNormSq_eq_half_covDeriv {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {u : Vec3 → Vec3} (hu : ContDiffOn ℝ 2 u W)
    (htan : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ⟪u z, z⟫ = 0)
    (hdiv : ∀ z ∈ Metric.sphere (0 : Vec3) 1, sphereDiv u z = 0) :
    (∫ z : Metric.sphere (0 : Vec3) 1, sphereStrainNormSq u z.1 ∂sphereMeasure2) =
      (1 / 2 : ℝ) *
        ∫ z : Metric.sphere (0 : Vec3) 1, sphereCovDerivNormSq u z.1 ∂sphereMeasure2 := by
  have hu_c1 : ContDiffOn ℝ 1 u W := hu.of_le (by norm_num)
  have hu2 := proj_cd hu; have hu1 := proj_cd hu_c1
  have hvg_c1 : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ sphereVelGrad u y i j) W := fun i j ↦
    contDiffOn_sphereGrad_c1 hW_open (hu2 i) j
  have hvg_c := cont_velGrad hW_open hW_sub hu_c1
  have hpr : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ u y i * sphereVelGrad u y j i) W := fun i j ↦
    (hu1 i).mul (hvg_c1 j i)
  have hpt : ∀ z : S2, (∑ i, ∑ j, sphereGrad (fun y ↦ u y i * sphereVelGrad u y j i) z.1 j) =
      (∑ i, ∑ j, sphereVelGrad u z.1 i j * sphereVelGrad u z.1 j i) - ‖u z.1‖ ^ 2 := fun z ↦ by
    have hgd : ∀ i, (∑ j, sphereGrad (fun y ↦ sphereVelGrad u y j j) z.1 i) = 0 := fun i ↦ by
      have h0 := sphereGrad_eq_zero_on_sphere hW_open hW_sub
        (ContDiffOn.sum fun j _ ↦ hvg_c1 j j) hdiv z.2 i
      rwa [sphereGrad_finset_sum_apply Finset.univ
        (fun j _ ↦ diffAt_c1 hW_open (hvg_c1 j j) (hW_sub z.2)) i] at h0
    have hij : ∀ i, (∑ j, sphereGrad (fun y ↦ sphereVelGrad u y j i) z.1 j) = -(u z.1 i) :=
      fun i ↦ by
        simp_rw [fun j ↦ show sphereGrad (fun y ↦ sphereVelGrad u y j i) z.1 j =
            sphereGrad (fun y ↦ sphereVelGrad u y j j) z.1 i -
              z.1 i * sphereVelGrad u z.1 j j + z.1 j * sphereVelGrad u z.1 j i by
            have hc := sphereGrad_comm_on hW_open (hu2 j) (hW_sub z.2) i j
            simp only [sphereVelGrad_apply]; linarith,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hgd i,
          show (∑ j, sphereVelGrad u z.1 j j) = sphereDiv u z.1 from rfl, hdiv z.1 z.2,
          mul_zero, sub_zero, zero_add]
        exact sum_mul_sphereVelGrad_eq_neg hW_open hW_sub hu_c1 htan z.2 i
    simp_rw [fun i j ↦ show sphereGrad (fun y ↦ u y i * sphereVelGrad u y j i) z.1 j =
        u z.1 i * sphereGrad (fun y ↦ sphereVelGrad u y j i) z.1 j +
          sphereVelGrad u z.1 j i * sphereVelGrad u z.1 i j by
        rw [sphereGrad_mul (diffAt_c1 hW_open (hu1 i) (hW_sub z.2))
          (diffAt_c1 hW_open (hvg_c1 j i) (hW_sub z.2)) j]; rfl,
      Finset.sum_add_distrib, ← Finset.mul_sum, hij, norm_sq_vec3]
    simp only [Fin.sum_univ_three]; ring
  have hlhs : (∫ z : S2, (∑ i, ∑ j, sphereGrad (fun y ↦ u y i * sphereVelGrad u y j i) z.1 j)
      ∂sphereMeasure2) = -2 * sphereL2NormSq u := by
    rw [int_sum_sph Finset.univ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_sphereGrad_on_sphere hW_open hW_sub (hpr i j) j]
    have hstep : ∀ i : Fin 3, (∫ z : S2,
        (∑ j, sphereGrad (fun y ↦ u y i * sphereVelGrad u y j i) z.1 j) ∂sphereMeasure2) =
        2 * ∫ z : S2, -(u z.1 i ^ 2) ∂sphereMeasure2 := fun i ↦ by
      rw [int_sum_sph Finset.univ fun j _ ↦
          continuous_sphereGrad_on_sphere hW_open hW_sub (hpr i j) j,
        Finset.sum_congr rfl fun j _ ↦ integral_sphereGrad_eq_two_mul j hW_open hW_sub (hpr i j),
        ← Finset.mul_sum, ← int_sum_sph Finset.univ
          (f := fun j z ↦ z.1 j * (u z.1 i * sphereVelGrad u z.1 j i)) fun j _ ↦
          (cont_coord j).mul ((cont_sph hW_sub (hu1 i).continuousOn).mul (hvg_c j i))]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      have hnc := sum_mul_sphereVelGrad_eq_neg hW_open hW_sub hu_c1 htan z.2 i
      simp only [Fin.sum_univ_three] at hnc ⊢; linear_combination u z.1 i * hnc
    rw [Finset.sum_congr rfl fun i _ ↦ hstep i, ← Finset.mul_sum, ← int_sum_sph Finset.univ
      (f := fun i z ↦ -(u z.1 i ^ 2)) fun i _ ↦ ((cont_sph hW_sub (hu1 i).continuousOn).pow 2).neg]
    simp_rw [Finset.sum_neg_distrib, ← norm_sq_vec3, integral_neg, ← sphereL2NormSq_apply]; ring
  have hic : Integrable (fun z : S2 ↦ ∑ i, ∑ j, sphereVelGrad u z.1 i j * sphereVelGrad u z.1 j i)
      sphereMeasure2 := int_sph (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (hvg_c i j).mul (hvg_c j i))
  have hiv := int_velGradNormSq hW_open hW_sub hu_c1
  have hin := int_norm_sq hW_sub hu_c1.continuousOn
  have hcross : (∫ z : S2, (∑ i, ∑ j, sphereVelGrad u z.1 i j * sphereVelGrad u z.1 j i)
      ∂sphereMeasure2) = -sphereL2NormSq u := by
    simp_rw [hpt] at hlhs; rw [integral_sub hic hin, ← sphereL2NormSq_apply] at hlhs; linarith
  have hcov : (∫ z : S2, sphereCovDerivNormSq u z.1 ∂sphereMeasure2) =
      (∫ z : S2, sphereVelGradNormSq u z.1 ∂sphereMeasure2) - sphereL2NormSq u := by
    simp_rw [fun z : S2 ↦ show sphereCovDerivNormSq u z.1 =
      sphereVelGradNormSq u z.1 - ‖u z.1‖ ^ 2 by
      linarith [sphereCovDerivNormSq_add_norm_sq_eq hW_open hW_sub hu_c1 htan z.2]]
    rw [integral_sub hiv hin, sphereL2NormSq_apply]
  simp_rw [fun z : S2 ↦ show sphereStrainNormSq u z.1 = (1 / 2 : ℝ) * sphereVelGradNormSq u z.1 +
      (1 / 2 : ℝ) * ∑ i, ∑ j, sphereVelGrad u z.1 i j * sphereVelGrad u z.1 j i by
    simp only [sphereStrainNormSq_apply, sphereVelGradNormSq_apply, sphereStrain_apply,
      Fin.sum_univ_three]; ring]
  rw [integral_add (hiv.const_mul _) (hic.const_mul _), integral_const_mul, integral_const_mul,
    hcross, hcov]; ring

/-- Strain rigidity: if a $C^1$ tangent vector field $u$ on $\mathbb{S}^2$ has vanishing
rate-of-strain tensor $A(u)(z) = 0$ at $z \in \mathbb{S}^2$, then $u(z) = 0$. -/
theorem eq_zero_of_sphereStrain_eq_zero {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {u : Vec3 → Vec3} (hu : ContDiffOn ℝ 1 u W)
    (htan : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ⟪u z, z⟫ = 0)
    {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1)
    (hstrain : ∀ i j : Fin 3, sphereStrain u z i j = 0) : u z = 0 := by
  have hle := half_norm_sq_le_sphereStrainNormSq hW_open hW_sub hu htan hz
  have hs0 : sphereStrainNormSq u z = 0 := by
    simp only [sphereStrainNormSq_apply, hstrain, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- Sharp intrinsic Poincaré inequality $\|u\|_{L^2(\mathbb{S}^2)}^2 \le
\int_{\mathbb{S}^2} |D_{g_0} u(z)|^2\,dv_0(z)$ for $C^2$ tangent divergence-free $u$. -/
theorem sphereL2NormSq_le_integral_sphereCovDerivNormSq {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {u : Vec3 → Vec3} (hu : ContDiffOn ℝ 2 u W)
    (htan : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ⟪u z, z⟫ = 0)
    (hdiv : ∀ z ∈ Metric.sphere (0 : Vec3) 1, sphereDiv u z = 0) :
    sphereL2NormSq u ≤
      ∫ z : Metric.sphere (0 : Vec3) 1, sphereCovDerivNormSq u z.1 ∂sphereMeasure2 := by
  have hu_c1 : ContDiffOn ℝ 1 u W := hu.of_le (by norm_num)
  have hint_s : Integrable (fun z : S2 ↦ sphereStrainNormSq u z.1) sphereMeasure2 :=
    int_sph (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul ((cont_velGrad hW_open hW_sub hu_c1 i j).add
        (cont_velGrad hW_open hW_sub hu_c1 j i))).pow 2)
  have hle := integral_mono ((int_norm_sq hW_sub hu_c1.continuousOn).const_mul _) hint_s
    fun z ↦ half_norm_sq_le_sphereStrainNormSq hW_open hW_sub hu_c1 htan z.2
  rw [integral_const_mul, ← sphereL2NormSq_apply,
    integral_sphereStrainNormSq_eq_half_covDeriv hW_open hW_sub hu htan hdiv] at hle; linarith

/-- Sharp ambient Poincaré inequality $2\|u\|_{L^2(\mathbb{S}^2)}^2 \le
\int_{\mathbb{S}^2} |\underline{D} u(z)|^2\,dv_0(z)$ for $C^2$ tangent divergence-free $u$. -/
theorem two_mul_sphereL2NormSq_le_integral_sphereVelGradNormSq {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {u : Vec3 → Vec3} (hu : ContDiffOn ℝ 2 u W)
    (htan : ∀ z ∈ Metric.sphere (0 : Vec3) 1, ⟪u z, z⟫ = 0)
    (hdiv : ∀ z ∈ Metric.sphere (0 : Vec3) 1, sphereDiv u z = 0) :
    2 * sphereL2NormSq u ≤
      ∫ z : Metric.sphere (0 : Vec3) 1, sphereVelGradNormSq u z.1 ∂sphereMeasure2 := by
  have hu_c1 : ContDiffOn ℝ 1 u W := hu.of_le (by norm_num)
  have hcov_int : Integrable (fun z : S2 ↦ sphereCovDerivNormSq u z.1) sphereMeasure2 :=
    int_sph (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((cont_velGrad hW_open hW_sub hu_c1 i j).add ((cont_coord i).mul
        (cont_sph hW_sub (proj_cd hu_c1 j).continuousOn))).pow 2)
  have heq : (∫ z : S2, sphereVelGradNormSq u z.1 ∂sphereMeasure2) =
      (∫ z : S2, sphereCovDerivNormSq u z.1 ∂sphereMeasure2) + sphereL2NormSq u := by
    rw [sphereL2NormSq_apply, ← integral_add hcov_int (int_norm_sq hW_sub hu_c1.continuousOn)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦
      (sphereCovDerivNormSq_add_norm_sq_eq hW_open hW_sub hu_c1 htan z.2).symm)
  linarith [sphereL2NormSq_le_integral_sphereCovDerivNormSq hW_open hW_sub hu htan hdiv]

/-! ### Killing-rotation sharpness and non-tangential counterexample -/

/-- Rotational Killing velocity field $u_{\mathrm{rot}}(x) = (-x_2, x_1, 0)$ in $\mathbb{R}^3$. -/
noncomputable def rotVelocityField (x : Vec3) : Vec3 := WithLp.toLp 2 ![-x 1, x 0, 0]

lemma rotVelocityField_def (x : Vec3) : rotVelocityField x = WithLp.toLp 2 ![-x 1, x 0, 0] := by rfl

@[simp, grind =] lemma rotVelocityField_apply (x : Vec3) (i : Fin 3) :
    rotVelocityField x i = ![-x 1, x 0, 0] i := by rfl

/-- Smoothness $u_{\mathrm{rot}} \in C^\infty(\mathbb{R}^3; \mathbb{R}^3)$ of the rotational
Killing field. -/
@[fun_prop] theorem rotVelocityField_contDiff : ContDiff ℝ ∞ rotVelocityField := by
  let L : Vec3 →L[ℝ] Vec3 :=
    -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) 1)
  have heq : rotVelocityField = ⇑L := by funext x; ext i; fin_cases i <;> simp [L]
  rw [heq]; exact L.contDiff

/-- Everywhere orthogonality $\langle u_{\mathrm{rot}}(x), x\rangle = 0$ in $\mathbb{R}^3$. -/
theorem rotVelocityField_inner_self (x : Vec3) : ⟪rotVelocityField x, x⟫ = 0 := by
  simp only [inner_vec3, Fin.sum_univ_three, rotVelocityField_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma sphereGrad_neg_coord (α : Fin 3) (x : Vec3) (i : Fin 3) :
    sphereGrad (fun y : Vec3 ↦ -y α) x i = -((if i = α then 1 else 0) - x α * x i) := by
  have h1 : ∀ a : Fin 3, coordPartialDeriv a (fun y : Vec3 ↦ -y α) x =
      -(if a = α then 1 else 0) := fun a ↦ by
    rw [show (fun y : Vec3 ↦ -y α) = ⇑(-(EuclideanSpace.proj (𝕜 := ℝ) α)) from rfl,
      coordPartialDeriv_apply, (-(EuclideanSpace.proj (𝕜 := ℝ) α)).fderiv]
    fin_cases a <;> fin_cases α <;> simp
  simp only [sphereGrad_apply, h1, Fin.sum_univ_three]
  fin_cases α <;> fin_cases i <;> simp <;> ring

/-- Everywhere vanishing divergence $\mathrm{div}_{\mathbb{S}^2} u_{\mathrm{rot}}(x) = 0$ in
$\mathbb{R}^3$. -/
theorem rotVelocityField_sphereDiv (x : Vec3) : sphereDiv rotVelocityField x = 0 := by
  rw [sphereDiv_apply, Fin.sum_univ_three,
    show (fun y : Vec3 ↦ rotVelocityField y 0) = fun y ↦ -y 1 from rfl,
    show (fun y : Vec3 ↦ rotVelocityField y 1) = fun y ↦ y 0 from rfl,
    show (fun y : Vec3 ↦ rotVelocityField y 2) = fun _ ↦ 0 from rfl,
    sphereGrad_neg_coord, sphereGrad_coord, sphereGrad_const, PiLp.zero_apply]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, zero_sub, one_ne_zero, add_zero]; ring

/-- The rotational Killing field belongs to $L^2_\sigma(\mathbb{S}^2; T\mathbb{S}^2)$. -/
theorem rotVelocityField_isDivFreeTangentL2 : IsDivFreeTangentL2 rotVelocityField := by
  refine ⟨(rotVelocityField_contDiff.continuous.comp
      continuous_subtype_val).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    Eventually.of_forall fun z ↦ rotVelocityField_inner_self z.1, fun φ hφ ↦ ?_⟩
  simpa only [real_inner_comm] using integral_inner_sphereGrad_eq_zero isOpen_univ
    (Set.subset_univ _) (hφ.of_le (by simp)).contDiffOn
    (rotVelocityField_contDiff.of_le (by simp)).contDiffOn
    (fun z _ ↦ rotVelocityField_inner_self z) (fun z _ ↦ rotVelocityField_sphereDiv z)

/-- The rotational Killing field does not vanish $dv_0$-almost everywhere on $\mathbb{S}^2$. -/
theorem rotVelocityField_not_ae_zero :
    ¬ (fun z : Metric.sphere (0 : Vec3) 1 ↦ rotVelocityField z.1) =ᵐ[sphereMeasure2] 0 := by
  intro hae
  have h1 := congrArg (fun f : S2 → Vec3 ↦ f ⟨eastPole, eastPole_mem_sphere⟩ 1)
    ((Continuous.ae_eq_iff_eq sphereMeasure2
      (rotVelocityField_contDiff.continuous.comp continuous_subtype_val) continuous_const).mp hae)
  simp at h1

private lemma int_coord_sq (i : Fin 3) : Integrable (fun z : S2 ↦ z.1 i ^ 2) sphereMeasure2 :=
  int_sph ((cont_coord i).pow 2)

private lemma int_coord_sq_eq (i : Fin 3) :
    (∫ z : S2, z.1 i ^ 2 ∂sphereMeasure2) = 4 * Real.pi / 3 := by
  have hibp := integral_sphereGrad_eq_two_mul i isOpen_univ (Set.subset_univ _)
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
  simp_rw [show (⇑(EuclideanSpace.proj (𝕜 := ℝ) i)) = fun y : Vec3 ↦ y i from rfl,
    fun z : S2 ↦ show sphereGrad (fun y : Vec3 ↦ y i) z.1 i = 1 - z.1 i ^ 2 by
      rw [sphereGrad_coord]; simp [sq], ← sq] at hibp
  rw [integral_sub (integrable_const (1 : ℝ)) (int_coord_sq i), integral_sphereMeasure2_const]
    at hibp; linarith

/-- Exact $L^2$ norm $\|u_{\mathrm{rot}}\|_{L^2(\mathbb{S}^2)}^2 = \frac{8\pi}{3}$. -/
theorem rotVelocityField_L2_eq : sphereL2NormSq rotVelocityField = 8 * Real.pi / 3 := by
  rw [sphereL2NormSq_apply]
  simp_rw [fun z : S2 ↦ show ‖rotVelocityField z.1‖ ^ 2 = z.1 0 ^ 2 + z.1 1 ^ 2 by
    rw [norm_sq_vec3]; simp only [Fin.sum_univ_three, rotVelocityField_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring]
  rw [integral_add (int_coord_sq 0) (int_coord_sq 1), int_coord_sq_eq 0, int_coord_sq_eq 1]; ring

/-- Exact ambient velocity-gradient integral
$\int_{\mathbb{S}^2} |\underline{D} u_{\mathrm{rot}}(z)|^2\,dv_0(z) = \frac{16\pi}{3}$. -/
theorem rotVelocityField_velGrad_eq :
    (∫ z : Metric.sphere (0 : Vec3) 1,
      sphereVelGradNormSq rotVelocityField z.1 ∂sphereMeasure2) = 16 * Real.pi / 3 := by
  simp_rw [fun z : S2 ↦ show sphereVelGradNormSq rotVelocityField z.1 = 1 + z.1 2 ^ 2 by
    have hnorm := (mem_sphere_zero_one_three_iff z.1).mp z.2
    simp only [sphereVelGradNormSq_apply, Fin.sum_univ_three, sphereVelGrad_apply,
      show (fun y : Vec3 ↦ rotVelocityField y 0) = fun y ↦ -y 1 from rfl,
      show (fun y : Vec3 ↦ rotVelocityField y 1) = fun y ↦ y 0 from rfl,
      show (fun y : Vec3 ↦ rotVelocityField y 2) = fun _ ↦ 0 from rfl,
      sphereGrad_neg_coord, sphereGrad_coord, sphereGrad_const, PiLp.zero_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]
    linear_combination (z.1 0 ^ 2 + z.1 1 ^ 2 - 1) * hnorm]
  rw [integral_add (integrable_const (1 : ℝ)) (int_coord_sq 2), integral_sphereMeasure2_const,
    int_coord_sq_eq 2]; ring

/-- Exact Levi-Civita covariant-derivative integral
$\int_{\mathbb{S}^2} |D_{g_0} u_{\mathrm{rot}}(z)|^2\,dv_0(z) = \frac{8\pi}{3}$. -/
theorem rotVelocityField_covDeriv_eq :
    (∫ z : Metric.sphere (0 : Vec3) 1,
      sphereCovDerivNormSq rotVelocityField z.1 ∂sphereMeasure2) = 8 * Real.pi / 3 := by
  have hu_c1 : ContDiffOn ℝ 1 rotVelocityField Set.univ :=
    (rotVelocityField_contDiff.of_le (by simp)).contDiffOn
  simp_rw [fun z : S2 ↦ show sphereCovDerivNormSq rotVelocityField z.1 =
    sphereVelGradNormSq rotVelocityField z.1 - ‖rotVelocityField z.1‖ ^ 2 by
    linarith [sphereCovDerivNormSq_add_norm_sq_eq isOpen_univ (Set.subset_univ _) hu_c1
      (fun y _ ↦ rotVelocityField_inner_self y) z.2]]
  rw [integral_sub (int_velGradNormSq isOpen_univ (Set.subset_univ _) hu_c1)
      (int_norm_sq (Set.subset_univ _) hu_c1.continuousOn),
    ← sphereL2NormSq_apply, rotVelocityField_velGrad_eq, rotVelocityField_L2_eq]; ring

/-- Non-tangential counterexample: the constant smooth field $u \equiv e_3$ satisfies
$\mathrm{div}_{\mathbb{S}^2} u = 0$ and $\int_{\mathbb{S}^2} \|A(u)\|_F^2\,dv_0 = 0$ while
$\|u\|_{L^2(\mathbb{S}^2)}^2 = 4\pi > 0$. -/
theorem const_northPole_non_tangential_counterexample :
    ContDiff ℝ ∞ (fun _ : Vec3 ↦ northPole) ∧
    (∀ x : Vec3, sphereDiv (fun _ : Vec3 ↦ northPole) x = 0) ∧
    (∫ z : Metric.sphere (0 : Vec3) 1,
      sphereStrainNormSq (fun _ : Vec3 ↦ northPole) z.1 ∂sphereMeasure2) = 0 ∧
    sphereL2NormSq (fun _ : Vec3 ↦ northPole) = 4 * Real.pi ∧
    0 < sphereL2NormSq (fun _ : Vec3 ↦ northPole) := by
  have hL2 : sphereL2NormSq (fun _ : Vec3 ↦ northPole) = 4 * Real.pi := by
    rw [sphereL2NormSq_apply]; simp
  exact ⟨contDiff_const, fun x ↦ by simp [sphereDiv_apply],
    by simp [sphereStrainNormSq_apply, sphereStrain_apply, sphereVelGrad_apply],
    hL2, by linarith [Real.pi_pos]⟩

/-! ### Iterated Killing derivatives, $H^k$ / $C^k$ norms, and Sobolev interpolation -/

/-- Vector $\mathrm{SO}(3)$ Killing rotational derivative $(L_{ij} u)_\alpha(x) =
(L_{ij} u_\alpha)(x)$. -/
noncomputable def killingDerivVec (i j : Fin 3) (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun α ↦ killingDerivScalar i j (fun y ↦ u y α) x

lemma killingDerivVec_def (i j : Fin 3) (u : Vec3 → Vec3) (x : Vec3) : killingDerivVec i j u x =
    WithLp.toLp 2 fun α ↦ killingDerivScalar i j (fun y ↦ u y α) x := by rfl

@[simp, grind =] lemma killingDerivVec_apply (i j : Fin 3) (u : Vec3 → Vec3) (x : Vec3)
    (α : Fin 3) : killingDerivVec i j u x α = killingDerivScalar i j (fun y ↦ u y α) x := by rfl

/-- Iterated vector Killing derivative $L^w u$ along a word $w \in (\{0, 1, 2\}^2)^*$. -/
noncomputable def iteratedKillingDeriv : List (Fin 3 × Fin 3) → (Vec3 → Vec3) → Vec3 → Vec3
  | [], u => u
  | (i, j) :: w, u => killingDerivVec i j (iteratedKillingDeriv w u)

@[simp, grind =] lemma iteratedKillingDeriv_nil (u : Vec3 → Vec3) :
    iteratedKillingDeriv [] u = u := by rfl

@[simp, grind =] lemma iteratedKillingDeriv_cons (i j : Fin 3) (w : List (Fin 3 × Fin 3))
    (u : Vec3 → Vec3) :
    iteratedKillingDeriv ((i, j) :: w) u = killingDerivVec i j (iteratedKillingDeriv w u) := by rfl

/-- Composition law $L^{w_1 w_2} u = L^{w_1}(L^{w_2} u)$ for iterated Killing derivatives. -/
lemma iteratedKillingDeriv_append (w₁ w₂ : List (Fin 3 × Fin 3)) (u : Vec3 → Vec3) :
    iteratedKillingDeriv (w₁ ++ w₂) u =
      iteratedKillingDeriv w₁ (iteratedKillingDeriv w₂ u) := by
  induction w₁ with | nil => rfl | cons p w ih => cases p with | mk i j => simp [ih]

/-- Intrinsic Killing Sobolev squared norm $\|u\|_{H^k(\mathbb{S}^2)}^2 =
\sum_{m=0}^k 2^{-m} \sum_{|w|=m} \|L^w u\|_{L^2(\mathbb{S}^2)}^2$. -/
noncomputable def sphereHkNormSq (k : ℕ) (u : Vec3 → Vec3) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ m *
    ∑ w : Fin m → Fin 3 × Fin 3, sphereL2NormSq (iteratedKillingDeriv (List.ofFn w) u)

lemma sphereHkNormSq_def (k : ℕ) (u : Vec3 → Vec3) :
    sphereHkNormSq k u = ∑ m ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ m *
      ∑ w : Fin m → Fin 3 × Fin 3, sphereL2NormSq (iteratedKillingDeriv (List.ofFn w) u) := by rfl

@[grind =] lemma sphereHkNormSq_apply (k : ℕ) (u : Vec3 → Vec3) :
    sphereHkNormSq k u = ∑ m ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ m *
      ∑ w : Fin m → Fin 3 × Fin 3, sphereL2NormSq (iteratedKillingDeriv (List.ofFn w) u) := by rfl

/-- Nonnegativity $0 \le \|u\|_{H^k(\mathbb{S}^2)}^2$. -/
theorem sphereHkNormSq_nonneg (k : ℕ) (u : Vec3 → Vec3) : 0 ≤ sphereHkNormSq k u := by
  rw [sphereHkNormSq_apply]; exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ sphereL2NormSq_nonneg _)

/-- Intrinsic Killing $C^k(\mathbb{S}^2)$ norm $\|u\|_{C^k(\mathbb{S}^2)} =
\sum_{m=0}^k \sum_{|w|=m} \sup_{z \in \mathbb{S}^2} \|(L^w u)(z)\|$. -/
noncomputable def sphereCkNorm (k : ℕ) (u : Vec3 → Vec3) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), ∑ w : Fin m → Fin 3 × Fin 3,
    ⨆ z : Metric.sphere (0 : Vec3) 1, ‖iteratedKillingDeriv (List.ofFn w) u z.1‖

lemma sphereCkNorm_def (k : ℕ) (u : Vec3 → Vec3) :
    sphereCkNorm k u = ∑ m ∈ Finset.range (k + 1), ∑ w : Fin m → Fin 3 × Fin 3,
      ⨆ z : Metric.sphere (0 : Vec3) 1, ‖iteratedKillingDeriv (List.ofFn w) u z.1‖ := by rfl

@[grind =] lemma sphereCkNorm_apply (k : ℕ) (u : Vec3 → Vec3) :
    sphereCkNorm k u = ∑ m ∈ Finset.range (k + 1), ∑ w : Fin m → Fin 3 × Fin 3,
      ⨆ z : Metric.sphere (0 : Vec3) 1, ‖iteratedKillingDeriv (List.ofFn w) u z.1‖ := by rfl

/-- Nonnegativity $0 \le \|u\|_{C^k(\mathbb{S}^2)}$ for all $k \in \mathbb{N}$ and
$u : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem sphereCkNorm_nonneg (k : ℕ) (u : Vec3 → Vec3) : 0 ≤ sphereCkNorm k u := by
  rw [sphereCkNorm_apply]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Monotonicity $\|u\|_{C^{k_1}(\mathbb{S}^2)} \le \|u\|_{C^{k_2}(\mathbb{S}^2)}$ for
$k_1 \le k_2$. -/
@[gcongr] theorem sphereCkNorm_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (u : Vec3 → Vec3) :
    sphereCkNorm k₁ u ≤ sphereCkNorm k₂ u := by
  rw [sphereCkNorm_apply, sphereCkNorm_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hk 1))
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _

private lemma kv_cd {W : Set Vec3} (hW_open : IsOpen W) {k : ℕ} (i j : Fin 3) {u : Vec3 → Vec3}
    (hu : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u W) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (killingDerivVec i j u) W := by
  have heq : killingDerivVec i j u = fun x ↦ ∑ α : Fin 3,
      (-(x j) * coordPartialDeriv i (fun y ↦ u y α) x +
        x i * coordPartialDeriv j (fun y ↦ u y α) x) • EuclideanSpace.single α (1 : ℝ) := by
    funext x; ext β; fin_cases β <;>
      simp [Fin.sum_univ_three, killingDerivVec_apply, killingDerivScalar_apply]
  rw [heq]; refine ContDiffOn.sum fun α _ ↦ ?_
  exact (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.neg.mul
      (contDiffOn_coordPartialDeriv_local i hW_open (proj_cd hu α))).add
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.mul
      (contDiffOn_coordPartialDeriv_local j hW_open (proj_cd hu α)))).smul contDiffOn_const

private lemma ikd_cd {W : Set Vec3} (hW_open : IsOpen W) (w : List (Fin 3 × Fin 3)) {k : ℕ}
    {u : Vec3 → Vec3} (hu : ContDiffOn ℝ ((k + w.length : ℕ) : WithTop ℕ∞) u W) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (iteratedKillingDeriv w u) W := by
  induction w generalizing k with
  | nil => simpa using hu
  | cons p w ih => cases p with | mk i j =>
    simp only [List.length_cons, iteratedKillingDeriv_cons] at hu ⊢
    exact kv_cd hW_open i j (ih (k := k + 1) (by convert hu using 2; omega))

private lemma ikd_sub {W : Set Vec3} (hW_open : IsOpen W) (w : List (Fin 3 × Fin 3))
    {f g : Vec3 → Vec3} (hf : ContDiffOn ℝ (w.length : WithTop ℕ∞) f W)
    (hg : ContDiffOn ℝ (w.length : WithTop ℕ∞) g W) :
    ∀ x ∈ W, iteratedKillingDeriv w (fun y ↦ f y - g y) x =
      iteratedKillingDeriv w f x - iteratedKillingDeriv w g x := by
  induction w with
  | nil => intro _ _; rfl
  | cons p w ih => cases p with | mk i j =>
    intro x hx; simp only [List.length_cons, iteratedKillingDeriv_cons] at hf hg ⊢
    have hfw := ikd_cd hW_open w (k := 1) (by convert hf using 2; omega)
    have hgw := ikd_cd hW_open w (k := 1) (by convert hg using 2; omega)
    have heq : iteratedKillingDeriv w (fun z ↦ f z - g z) =ᶠ[𝓝 x]
        fun y ↦ iteratedKillingDeriv w f y - iteratedKillingDeriv w g y :=
      Filter.eventuallyEq_of_mem (hW_open.mem_nhds hx)
        (ih (hf.of_le (by norm_cast; omega)) (hg.of_le (by norm_cast; omega)))
    ext α; simp only [killingDerivVec_apply, PiLp.sub_apply, killingDerivScalar_apply]
    have hcp : ∀ a : Fin 3,
        coordPartialDeriv a (fun y ↦ iteratedKillingDeriv w (fun z ↦ f z - g z) y α) x =
        coordPartialDeriv a (fun y ↦ iteratedKillingDeriv w f y α) x -
          coordPartialDeriv a (fun y ↦ iteratedKillingDeriv w g y α) x := fun a ↦ by
      rw [coordPartialDeriv_apply, coordPartialDeriv_apply, coordPartialDeriv_apply,
        Filter.EventuallyEq.fderiv_eq (heq.mono fun y hy ↦ congrArg (fun v : Vec3 ↦ v α) hy)]
      change fderiv ℝ ((fun y ↦ iteratedKillingDeriv w f y α) -
          (fun y ↦ iteratedKillingDeriv w g y α)) x _ = _
      rw [fderiv_sub (diffAt_c1 hW_open (proj_cd hfw α) hx)
        (diffAt_c1 hW_open (proj_cd hgw α) hx), sub_apply]
    rw [hcp i, hcp j]; ring

private lemma bddAbove_norm_sph {f : S2 → Vec3} (hf : Continuous f) :
    BddAbove (Set.range fun z : S2 ↦ ‖f z‖) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z (Set.mem_univ z)⟩

/-- Triangle inequality $\|f - g\|_{C^k(\mathbb{S}^2)} \le
\|f\|_{C^k(\mathbb{S}^2)} + \|g\|_{C^k(\mathbb{S}^2)}$ for $f, g \in C^k(W; \mathbb{R}^3)$. -/
theorem sphereCkNorm_sub_le {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {k : ℕ} {f g : Vec3 → Vec3}
    (hf : ContDiffOn ℝ (k : WithTop ℕ∞) f W) (hg : ContDiffOn ℝ (k : WithTop ℕ∞) g W) :
    sphereCkNorm k (fun x ↦ f x - g x) ≤ sphereCkNorm k f + sphereCkNorm k g := by
  rw [sphereCkNorm_apply, sphereCkNorm_apply, sphereCkNorm_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [Finset.mem_range] at hm; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have hmk : ((List.ofFn w).length : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by
    rw [List.length_ofFn]; exact_mod_cast Nat.le_of_lt_succ hm
  have hbf := bddAbove_norm_sph (cont_sph hW_sub
    (ikd_cd hW_open (List.ofFn w) (k := 0) (by simpa using hf.of_le hmk)).continuousOn)
  have hbg := bddAbove_norm_sph (cont_sph hW_sub
    (ikd_cd hW_open (List.ofFn w) (k := 0) (by simpa using hg.of_le hmk)).continuousOn)
  refine Real.iSup_le (fun z ↦ ?_) (add_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
    (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
  rw [ikd_sub hW_open (List.ofFn w) (hf.of_le hmk) (hg.of_le hmk) z.1 (hW_sub z.2)]
  exact (norm_sub_le _ _).trans (add_le_add (le_ciSup hbf z) (le_ciSup hbg z))

private lemma killingDerivScalar_inner (i j : Fin 3) {W : Set Vec3} (hW_open : IsOpen W)
    {u v : Vec3 → Vec3} (hu : ContDiffOn ℝ 1 u W) (hv : ContDiffOn ℝ 1 v W)
    {z : Vec3} (hz : z ∈ W) :
    killingDerivScalar i j (fun y ↦ ⟪u y, v y⟫) z =
      ⟪killingDerivVec i j u z, v z⟫ + ⟪u z, killingDerivVec i j v z⟫ := by
  have hcp : ∀ a : Fin 3, coordPartialDeriv a (fun y ↦ ⟪u y, v y⟫) z = ∑ α : Fin 3,
      (u z α * coordPartialDeriv a (fun y ↦ v y α) z +
        v z α * coordPartialDeriv a (fun y ↦ u y α) z) := fun a ↦ by
    simp_rw [inner_vec3, coordPartialDeriv_finset_sum Finset.univ a
      fun α _ ↦ (diffAt_c1 hW_open (proj_cd hu α) hz).fun_mul (diffAt_c1 hW_open (proj_cd hv α) hz)]
    exact Finset.sum_congr rfl fun α _ ↦ coordPartialDeriv_mul_eq a
      (diffAt_c1 hW_open (proj_cd hu α) hz) (diffAt_c1 hW_open (proj_cd hv α) hz)
  rw [killingDerivScalar_apply, hcp i, hcp j, inner_vec3, inner_vec3]
  simp only [Fin.sum_univ_three, killingDerivVec_apply, killingDerivScalar_apply]; ring

private lemma int_inner_ikd {W : Set Vec3} (hW_open : IsOpen W) (hW_sub : S2 ⊆ W)
    (w : List (Fin 3 × Fin 3)) {u v : Vec3 → Vec3}
    (hu : ContDiffOn ℝ (w.length : WithTop ℕ∞) u W)
    (hv : ContDiffOn ℝ (w.length : WithTop ℕ∞) v W) :
    (∫ z : S2, ⟪iteratedKillingDeriv w u z.1, v z.1⟫ ∂sphereMeasure2) = (-1 : ℝ) ^ w.length *
      ∫ z : S2, ⟪u z.1, iteratedKillingDeriv w.reverse v z.1⟫ ∂sphereMeasure2 := by
  induction w generalizing v with
  | nil => simp
  | cons p w ih => cases p with | mk i j =>
    simp only [List.length_cons, iteratedKillingDeriv_cons, List.reverse_cons] at hu hv ⊢
    have huw := ikd_cd hW_open w (k := 1) (by convert hu using 2; omega)
    have hv1 : ContDiffOn ℝ 1 v W := hv.of_le (by norm_cast; omega)
    have hstep : (∫ z : S2, ⟪killingDerivVec i j (iteratedKillingDeriv w u) z.1, v z.1⟫
        ∂sphereMeasure2) = -(∫ z : S2,
          ⟪iteratedKillingDeriv w u z.1, killingDerivVec i j v z.1⟫ ∂sphereMeasure2) := by
      have hie : (fun y ↦ ⟪iteratedKillingDeriv w u y, v y⟫) = fun y ↦
          ∑ α : Fin 3, iteratedKillingDeriv w u y α * v y α := funext fun y ↦ inner_vec3 _ _
      have h0 := integral_killingDerivScalar_eq_zero i j hW_open hW_sub
        (hie ▸ ContDiffOn.sum fun α _ ↦ (proj_cd huw α).mul (proj_cd hv1 α))
      simp_rw [fun z : S2 ↦ killingDerivScalar_inner i j hW_open huw hv1 (hW_sub z.2)] at h0
      rw [integral_add (int_sph ((cont_sph hW_sub (kv_cd hW_open (k := 0) i j
          (by simpa using huw)).continuousOn).inner (cont_sph hW_sub hv1.continuousOn)))
        (int_sph ((cont_sph hW_sub huw.continuousOn).inner (cont_sph hW_sub
          (kv_cd hW_open (k := 0) i j (by simpa using hv1)).continuousOn)))] at h0; linarith
    rw [hstep, ih (hu.of_le (by norm_cast; omega)) (kv_cd hW_open i j (by simpa using hv)),
      iteratedKillingDeriv_append, iteratedKillingDeriv_cons, iteratedKillingDeriv_nil, pow_succ]
    ring

private def doubleWord (m : ℕ) (w : Fin m → Fin 3 × Fin 3) : Fin (2 * m) → Fin 3 × Fin 3 :=
  fun i ↦ if h : i.1 < m then w ⟨m - 1 - i.1, by omega⟩ else w ⟨i.1 - m, by omega⟩

private lemma ofFn_doubleWord (m : ℕ) (w : Fin m → Fin 3 × Fin 3) :
    List.ofFn (doubleWord m w) = (List.ofFn w).reverse ++ List.ofFn w := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_ofFn, doubleWord]; by_cases him : i < m
  · simp [him, List.getElem_append_left, List.getElem_reverse]
  · simp [him, List.getElem_append_right (show (List.ofFn w).reverse.length ≤ i by simp; omega)]

/-- Killing Sobolev interpolation inequality
$\|f\|_{H^k(\mathbb{S}^2)}^2 \le
\sqrt{4\pi}\,\|f\|_{L^2(\mathbb{S}^2)}\,\|f\|_{C^{2k}(\mathbb{S}^2)}$
for every $k \in \mathbb{N}$ and $f \in C^{2k}(W; \mathbb{R}^3)$. -/
theorem sphereHkNormSq_le_sqrt_four_pi_mul {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {k : ℕ} {f : Vec3 → Vec3}
    (hf : ContDiffOn ℝ ((2 * k : ℕ) : WithTop ℕ∞) f W) :
    sphereHkNormSq k f ≤
      Real.sqrt (4 * Real.pi) * Real.sqrt (sphereL2NormSq f) * sphereCkNorm (2 * k) f := by
  have hf_cont := cont_sph hW_sub hf.continuousOn
  set K := Real.sqrt (4 * Real.pi) * Real.sqrt (sphereL2NormSq f); have hK_nn : 0 ≤ K := by
    positivity
  have hcs : (∫ z : S2, ‖f z.1‖ ∂sphereMeasure2) ≤ K := by
    have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := sphereMeasure2)
      (f := fun _ : S2 ↦ (1 : ℝ)) (g := fun z ↦ ‖f z.1‖) (memLp_const 1)
      (hf_cont.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp only [one_mul, one_pow, integral_sphereMeasure2_const, mul_one, ← sphereL2NormSq_apply]
      at hsq
    dsimp only [K]
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hsq
  have hterm : ∀ m ∈ Finset.range (k + 1), ∀ w : Fin m → Fin 3 × Fin 3,
      sphereL2NormSq (iteratedKillingDeriv (List.ofFn w) f) ≤ K *
        ⨆ z : S2, ‖iteratedKillingDeriv (List.ofFn (doubleWord m w)) f z.1‖ := fun m hm w ↦ by
    have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have h2m : ((2 * m : ℕ) : WithTop ℕ∞) ≤ ((2 * k : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.mul_le_mul_left 2 hmk
    have hfw : ContDiffOn ℝ ((List.ofFn w).length : WithTop ℕ∞)
        (iteratedKillingDeriv (List.ofFn w) f) W := by
      rw [List.length_ofFn]; exact ikd_cd hW_open (List.ofFn w)
        (by rw [List.length_ofFn, ← two_mul]; exact hf.of_le h2m)
    have hibp := int_inner_ikd hW_open hW_sub (List.ofFn w) (hf.of_le (by
      rw [List.length_ofFn]; exact_mod_cast hmk.trans (Nat.le_mul_of_pos_left k two_pos))) hfw
    rw [← iteratedKillingDeriv_append, ← ofFn_doubleWord m w] at hibp
    have hdw := cont_sph hW_sub (ikd_cd hW_open (List.ofFn (doubleWord m w)) (k := 0)
      (by rw [zero_add, List.length_ofFn]; exact hf.of_le h2m)).continuousOn
    have h1 : sphereL2NormSq (iteratedKillingDeriv (List.ofFn w) f) =
        ‖∫ z : S2, ⟪f z.1, iteratedKillingDeriv (List.ofFn (doubleWord m w)) f z.1⟫
          ∂sphereMeasure2‖ := by
      rw [← abs_of_nonneg (sphereL2NormSq_nonneg _), sphereL2NormSq_apply]
      simpa only [real_inner_self_eq_norm_sq, List.length_ofFn, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, Real.norm_eq_abs] using congrArg abs hibp
    rw [h1]; refine ((norm_integral_le_integral_norm _).trans (integral_mono
      (int_sph (hf_cont.inner hdw).norm) ((int_sph hf_cont.norm).mul_const _) fun z ↦
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (le_ciSup (bddAbove_norm_sph hdw) z) (norm_nonneg _)))).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hcs (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
  have hinj : ∀ m, Function.Injective (doubleWord m) := fun m w₁ w₂ h ↦ by
    funext j; have hj := congrFun h ⟨m + j.1, by omega⟩
    simp only [doubleWord, show ¬ (m + j.1 < m) by omega, ↓reduceDIte] at hj
    simpa [Nat.add_sub_cancel_left] using hj
  rw [sphereHkNormSq_apply, sphereCkNorm_apply, Finset.mul_sum]
  calc ∑ m ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ m *
        ∑ w : Fin m → Fin 3 × Fin 3, sphereL2NormSq (iteratedKillingDeriv (List.ofFn w) f)
      ≤ ∑ m ∈ Finset.range (k + 1), K * ∑ u : Fin (2 * m) → Fin 3 × Fin 3,
          ⨆ z : S2, ‖iteratedKillingDeriv (List.ofFn u) f z.1‖ := Finset.sum_le_sum fun m hm ↦ by
        refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sphereL2NormSq_nonneg _)
          (pow_le_one₀ (by norm_num) (by norm_num))).trans
          ((Finset.sum_le_sum fun w _ ↦ hterm m hm w).trans ?_)
        rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hK_nn
        rw [← Finset.sum_image (f := fun u : Fin (2 * m) → Fin 3 × Fin 3 ↦
            ⨆ z : S2, ‖iteratedKillingDeriv (List.ofFn u) f z.1‖)
          (g := doubleWord m) fun _ _ _ _ h ↦ hinj m h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
    _ = ∑ n ∈ (Finset.range (k + 1)).image (2 * ·), K * ∑ u : Fin n → Fin 3 × Fin 3,
          ⨆ z : S2, ‖iteratedKillingDeriv (List.ofFn u) f z.1‖ := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ by omega]
    _ ≤ ∑ n ∈ Finset.range (2 * k + 1), K * ∑ u : Fin n → Fin 3 × Fin 3,
          ⨆ z : S2, ‖iteratedKillingDeriv (List.ofFn u) f z.1‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
          rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          rw [Finset.mem_range] at hm ⊢; omega) fun _ _ _ ↦ mul_nonneg hK_nn
          (Finset.sum_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _)

/-- Exponential $H^k(\mathbb{S}^2)$ decay transfer: uniform $C^{2k}(\mathbb{S}^2)$ bounds and
exponential $L^2(\mathbb{S}^2)$ decay imply exponential $H^k(\mathbb{S}^2)$ decay and
convergence of both $H^k$ squared norms to $0$ as $t \to +\infty$. -/
theorem exists_exp_hk_decay_of_l2_decay_and_ck_bound {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {k : ℕ} {u d : ℝ → Vec3 → Vec3}
    {dInf : Vec3 → Vec3} {T₁ C₁ C₂ M : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hu_reg : ∀ t ≥ T₁, ContDiffOn ℝ ((2 * k : ℕ) : WithTop ℕ∞) (u t) W)
    (hd_reg : ∀ t ≥ T₁,
      ContDiffOn ℝ ((2 * k : ℕ) : WithTop ℕ∞) (fun x ↦ d t x - dInf x) W)
    (hu_ck : ∀ t ≥ T₁, sphereCkNorm (2 * k) (u t) ≤ M)
    (hd_ck : ∀ t ≥ T₁, sphereCkNorm (2 * k) (fun x ↦ d t x - dInf x) ≤ M)
    (hl2 : ∀ t ≥ T₁,
      Real.sqrt (sphereL2NormSq (u t)) + Real.sqrt (sphereL2NormSq (fun x ↦ d t x - dInf x)) ≤
        C₁ * Real.exp (-C₂ * t)) :
    (∃ K₁ > 0, ∃ K₂ > 0, ∀ t ≥ T₁,
      Real.sqrt (sphereHkNormSq k (u t)) +
          Real.sqrt (sphereHkNormSq k (fun x ↦ d t x - dInf x)) ≤
        K₁ * Real.exp (-K₂ * t)) ∧
    Tendsto (fun t ↦ sphereHkNormSq k (u t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ sphereHkNormSq k (fun x ↦ d t x - dInf x)) atTop (𝓝 0) := by
  have hM : 0 ≤ M := (sphereCkNorm_nonneg (2 * k) (u T₁)).trans (hu_ck T₁ le_rfl)
  set A : ℝ := Real.sqrt (4 * Real.pi) * C₁ * (M + 1); have hA_pos : 0 < A := by positivity
  have hsq : ∀ f : ℝ → Vec3 → Vec3,
      (∀ t ≥ T₁, ContDiffOn ℝ ((2 * k : ℕ) : WithTop ℕ∞) (f t) W) →
      (∀ t ≥ T₁, sphereCkNorm (2 * k) (f t) ≤ M) →
      (∀ t ≥ T₁, Real.sqrt (sphereL2NormSq (f t)) ≤ C₁ * Real.exp (-C₂ * t)) →
      ∀ t ≥ T₁, sphereHkNormSq k (f t) ≤ A * Real.exp (-C₂ * t) := fun f hr hc hl t ht ↦ by
    have h1 := sphereHkNormSq_le_sqrt_four_pi_mul hW_open hW_sub (hr t ht)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hl t ht) (Real.sqrt_nonneg (4 * Real.pi)))
      ((hc t ht).trans (by linarith : M ≤ M + 1)) (sphereCkNorm_nonneg _ _) (by positivity)
    exact (h1.trans h2).trans_eq (by dsimp only [A]; ring)
  have hu_sq := hsq u hu_reg hu_ck fun t ht ↦
    le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (hl2 t ht)
  have hd_sq := hsq (fun t x ↦ d t x - dInf x) hd_reg hd_ck fun t ht ↦
    le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (hl2 t ht)
  have hexp : Tendsto (fun t : ℝ ↦ A * Real.exp (-C₂ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hC₂) tendsto_id)).const_mul A
  refine ⟨⟨2 * Real.sqrt A + 1, by positivity, C₂ / 2, half_pos hC₂, fun t ht ↦ ?_⟩,
    squeeze_zero' (Eventually.of_forall fun t ↦ sphereHkNormSq_nonneg k (u t))
      (eventually_ge_atTop T₁ |>.mono hu_sq) hexp,
    squeeze_zero' (Eventually.of_forall fun t ↦ sphereHkNormSq_nonneg k (fun x ↦ d t x - dInf x))
      (eventually_ge_atTop T₁ |>.mono hd_sq) hexp⟩
  have hrt : Real.sqrt (A * Real.exp (-C₂ * t)) = Real.sqrt A * Real.exp (-(C₂ / 2) * t) := by
    rw [Real.sqrt_mul hA_pos.le, show -C₂ * t = -(C₂ / 2) * t + -(C₂ / 2) * t by ring,
      Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  have h1 := (Real.sqrt_le_sqrt (hu_sq t ht)).trans_eq hrt
  have h2 := (Real.sqrt_le_sqrt (hd_sq t ht)).trans_eq hrt
  linarith [Real.exp_pos (-(C₂ / 2) * t)]

end PaperLib.EricksenLeslie
