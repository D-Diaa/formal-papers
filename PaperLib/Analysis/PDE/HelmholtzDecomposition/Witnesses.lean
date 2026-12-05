/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HelmholtzDecomposition.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Sharpness and Counterexample Witnesses for 3D Helmholtz–Hodge Decomposition

Explicit textbook-general sharpness witnesses and counterexamples accompanying
`PaperLib.Analysis.PDE.HelmholtzDecomposition.Basic` (all results proved under standard Lean
axioms):

1. **Sign sharpness of Helmholtz–Hodge decomposition**: the pure-gradient witness
   `helmholtzSignWitnessField` ($\nabla(\chi(x)\,x_0)$), which satisfies
   `∇ Φ_F + curl A_F = -F` everywhere and refutes the positive-sign identity
   $F(x) = +\nabla \Phi_F(x) + \mathrm{curl}\,A_F(x)$ on the entire unit ball $B(0, 1)$.
2. **Iterated Biot–Savart exponent sharpness**: the smooth compactly supported divergence-free
   swirl field `localizedSwirlVel` agreeing with solid-body rotation $(-x_1, x_0, 0)$ on
   $B(0, 1)$, simultaneously refuting $v = \mathcal{B}^{k+1}(\mathrm{curl}^k v)$ for every
   $k \in \mathbb{N}$.
3. **Failure of $O(\|y\|^{-1})$ decay for 3D Coulomb integrability**: a shifted-ball
   non-integrability criterion, the scalar witness $(1 + \|y\|^2)^{-1/2} \|x - y\|^{-1}$, and the
   smooth bounded divergence-free field `radialLogCurlField` with $O(\|y\|^{-1})$ decay whose
   Newtonian convolution diverges everywhere.

## Main definitions

* `PaperLib.PDE.unitBump3D`: canonical radial `ContDiffBump` on `Vec3` (`rIn = 1`, `rOut = 2`).
* `PaperLib.PDE.helmholtzSignWitnessPot`, `PaperLib.PDE.helmholtzSignWitnessField`: smooth
  compactly supported scalar potential and pure-gradient sign-sharpness field.
* `PaperLib.PDE.localizedSwirlPot`, `PaperLib.PDE.localizedSwirlVel`: localized smooth solenoidal
  swirl potential and velocity field agreeing with solid-body rotation on $B(0, 1)$.
* `PaperLib.PDE.radialLogCurlField`: smooth divergence-free vector field with $O(\|y\|^{-1})$
  decay whose Newtonian convolution fails to exist everywhere.

## Main results

* `PaperLib.PDE.unitBump3D_rIn`, `PaperLib.PDE.unitBump3D_rOut`: inner and outer radii of
  `unitBump3D`.
* `PaperLib.PDE.pos_grad_add_curl_helmholtzSignWitnessField`,
  `PaperLib.PDE.helmholtzSignWitnessField_ne_pos_grad_add_curl`: sign-reversal identity and
  pointwise refutation of the positive-sign Helmholtz–Hodge formula on $B(0, 1)$.
* `PaperLib.PDE.spatialDiv_localizedSwirlVel`, `PaperLib.PDE.localizedSwirlVel_eq_of_mem_ball`,
  `PaperLib.PDE.vecCurl_localizedSwirlVel_eq_of_mem_ball`,
  `PaperLib.PDE.laplacian_localizedSwirlVel_eq_zero_of_mem_ball`: solenoidal, rotational, and
  harmonic properties of `localizedSwirlVel` on $B(0, 1)$.
* `PaperLib.PDE.localizedSwirlVel_ne_iteratedBiotSavartOp_succ`: simultaneous off-by-one exponent
  sharpness refuting $v = \mathcal{B}^{k+1}(\mathrm{curl}^k v)$ for every $k \in \mathbb{N}$.
* `PaperLib.PDE.not_integrable_of_inv_sq_lower_bound_on_ball`,
  `PaperLib.PDE.not_integrable_inv_sqrt_one_add_norm_sq_mul_inv_norm_sub`,
  `PaperLib.PDE.norm_radialLogCurlField_le_one`, `PaperLib.PDE.norm_radialLogCurlField_le`,
  `PaperLib.PDE.not_integrable_inv_norm_sub_smul_radialLogCurlField`,
  `PaperLib.PDE.not_convolutionExistsAt_newtonianKernel_radialLogCurlField`: shifted-ball
  non-integrability criterion and failure of 3D Coulomb convolution under $O(\|y\|^{-1})$ decay.

## References

* C. Amrouche, C. Bernardi, M. Dauge, and V. Girault, *Vector potentials in three-dimensional
  non-smooth domains*, Math. Methods Appl. Sci. **21** (1998), no. 9, 823–864,
  DOI `10.1002/(sici)1099-1476(199806)21:9<823::aid-mma976>3.0.co;2-b`.
* A. Linke, *On the role of the Helmholtz decomposition in mixed methods for incompressible flows
  and a new variational crime*, Comput. Methods Appl. Mech. Engrg. **268** (2013), 782–800,
  DOI `10.1016/j.cma.2013.10.011`.
* V. Girault and P.-A. Raviart, *Finite Element Methods for Navier-Stokes Equations*, Springer Ser.
  Comput. Math., Springer, 1986, ISBN `9783642648885`, DOI `10.1007/978-3-642-61623-5`.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*,
  Springer Tracts Nat. Philos., Springer, 1994, ISBN `9781475738681`,
  DOI `10.1007/978-1-4757-3866-7`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open ContinuousLinearMap EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace
  MeasureTheory Metric Set
open scoped ContDiff Convolution Gradient Laplacian RealInnerProductSpace Topology

/-! ### Standard 3D radial bump function -/

section Bump

/-- Standard smooth radial bump function on $\mathbb{R}^3$ equal to $1$ on $\overline{B}(0, 1)$
and supported inside $B(0, 2)$. -/
def unitBump3D : ContDiffBump (0 : Vec3) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

@[simp, grind =] lemma unitBump3D_rIn : unitBump3D.rIn = 1 := by rfl

@[simp, grind =] lemma unitBump3D_rOut : unitBump3D.rOut = 2 := by rfl

end Bump

/-! ### Local congruence helpers -/

section LocalHelpers

private lemma gradient_coord_eq_fderiv' (φ : Vec3 → ℝ) (y : Vec3) (i : Fin 3) :
    ∇ φ y i = fderiv ℝ φ y (single i 1) := by
  have hi : ∇ φ y i = ⟪∇ φ y, single i 1⟫_ℝ := by rw [PiLp.inner_apply]; simp
  rw [hi, inner_gradient_left]

private lemma gradient_eq_of_eventuallyEq {f g : Vec3 → ℝ} {x : Vec3} (h : f =ᶠ[𝓝 x] g) :
    ∇ f x = ∇ g x := by
  ext i; rw [gradient_coord_eq_fderiv', gradient_coord_eq_fderiv', h.fderiv_eq]

private lemma vecCurl_eq_of_eventuallyEq {u v : Vec3 → Vec3} {x : Vec3} (h : u =ᶠ[𝓝 x] v) :
    vecCurl u x = vecCurl v x := by
  ext m; rw [vecCurl_apply, vecCurl_apply]
  have h1 : (fun y ↦ u y (curlIndexPair m).2) =ᶠ[𝓝 x] fun y ↦ v y (curlIndexPair m).2 :=
    h.mono fun _ hy ↦ congr_arg (· (curlIndexPair m).2) hy
  have h2 : (fun y ↦ u y (curlIndexPair m).1) =ᶠ[𝓝 x] fun y ↦ v y (curlIndexPair m).1 :=
    h.mono fun _ hy ↦ congr_arg (· (curlIndexPair m).1) hy
  rw [h1.fderiv_eq, h2.fderiv_eq]

private lemma fderiv_proj_apply (i j : Fin 3) (x : Vec3) :
    fderiv ℝ (fun y : Vec3 ↦ y i) x (single j 1) = if i = j then 1 else 0 := by
  rw [show (fun y : Vec3 ↦ y i) = ⇑(proj i : Vec3 →L[ℝ] ℝ) from rfl, ContinuousLinearMap.fderiv]
  by_cases hij : i = j <;> simp [hij]

private lemma fderiv_neg_proj_apply (i j : Fin 3) (x : Vec3) :
    fderiv ℝ (fun y : Vec3 ↦ -y i) x (single j 1) = if i = j then -1 else 0 := by
  rw [show (fun y : Vec3 ↦ -y i) = -⇑(proj i : Vec3 →L[ℝ] ℝ) from rfl, fderiv_neg,
    ContinuousLinearMap.fderiv]
  by_cases hij : i = j <;> simp [hij]

private lemma vecCurl_smul_single_two {φ : Vec3 → ℝ} (x : Vec3) :
    vecCurl (fun y ↦ φ y • single (2 : Fin 3) (1 : ℝ)) x =
      WithLp.toLp 2 ![fderiv ℝ φ x (single 1 1), -fderiv ℝ φ x (single 0 1), 0] := by
  ext m; fin_cases m <;> simp [vecCurl_apply]

private lemma contDiff_smul_single_two {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun y : Vec3 ↦ φ y • single (2 : Fin 3) (1 : ℝ)) :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (single (2 : Fin 3) (1 : ℝ))).contDiff.comp hφ

private lemma hasCompactSupport_smul_single_two {φ : Vec3 → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun y : Vec3 ↦ φ y • single (2 : Fin 3) (1 : ℝ)) :=
  hφ.comp_left (g := fun t : ℝ ↦ t • single (2 : Fin 3) (1 : ℝ)) (zero_smul ℝ _)

private lemma hasFDerivAt_norm_sq_vec3 (x : Vec3) :
    HasFDerivAt (fun y : Vec3 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  simpa [real_inner_self_eq_norm_sq] using
    ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv
      (by ext w; simp [real_inner_comm]; ring)

private lemma fderiv_norm_sq_vec3_single (x : Vec3) (i : Fin 3) :
    fderiv ℝ (fun y : Vec3 ↦ ‖y‖ ^ 2) x (single i 1) = 2 * x i := by
  rw [(hasFDerivAt_norm_sq_vec3 x).fderiv]; simp [PiLp.inner_apply]

end LocalHelpers

/-! ### Sign sharpness of the 3D Helmholtz–Hodge decomposition -/

section SignSharpness

/-- Smooth compactly supported scalar potential $\psi(x) = \chi(x)\,x_0$ equal to $x_0$ on
$B(0, 1)$, used to build an explicit sign-sharpness witness on $B(0, 1)$. -/
def helmholtzSignWitnessPot (x : Vec3) : ℝ := unitBump3D x * x 0

lemma helmholtzSignWitnessPot_def :
    helmholtzSignWitnessPot = fun x : Vec3 ↦ unitBump3D x * x 0 := by rfl

@[simp, grind =] lemma helmholtzSignWitnessPot_apply (x : Vec3) :
    helmholtzSignWitnessPot x = unitBump3D x * x 0 := by rfl

/-- `helmholtzSignWitnessPot` is $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_helmholtzSignWitnessPot : ContDiff ℝ ∞ helmholtzSignWitnessPot :=
  unitBump3D.contDiff.mul (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff

/-- `helmholtzSignWitnessPot` has compact support. -/
theorem hasCompactSupport_helmholtzSignWitnessPot : HasCompactSupport helmholtzSignWitnessPot :=
  unitBump3D.hasCompactSupport.mul_right

/-- On $B(0, 1)$, `helmholtzSignWitnessPot x = x 0`. -/
theorem helmholtzSignWitnessPot_eq_of_mem_ball {x : Vec3} (hx : x ∈ ball 0 1) :
    helmholtzSignWitnessPot x = x 0 := by
  rw [helmholtzSignWitnessPot_apply, unitBump3D.one_of_mem_closedBall (ball_subset_closedBall hx),
    one_mul]

/-- Explicit smooth compactly supported pure-gradient vector field $F = \nabla(\chi(x)\,x_0)$
serving as a sign-sharpness witness on $B(0, 1)$. -/
def helmholtzSignWitnessField (x : Vec3) : Vec3 := ∇ helmholtzSignWitnessPot x

lemma helmholtzSignWitnessField_def :
    helmholtzSignWitnessField = ∇ helmholtzSignWitnessPot := by rfl

@[simp, grind =] lemma helmholtzSignWitnessField_apply (x : Vec3) :
    helmholtzSignWitnessField x = ∇ helmholtzSignWitnessPot x := by rfl

/-- `helmholtzSignWitnessField` is $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_helmholtzSignWitnessField : ContDiff ℝ ∞ helmholtzSignWitnessField :=
  contDiff_helmholtzSignWitnessPot.gradient_right le_rfl

/-- `helmholtzSignWitnessField` has compact support. -/
theorem hasCompactSupport_helmholtzSignWitnessField :
    HasCompactSupport helmholtzSignWitnessField :=
  hasCompactSupport_helmholtzSignWitnessPot.gradient

/-- On $B(0, 1)$, `helmholtzSignWitnessField` equals the constant unit vector $e_0$. -/
theorem helmholtzSignWitnessField_eq_of_mem_ball {x : Vec3} (hx : x ∈ ball 0 1) :
    helmholtzSignWitnessField x = single (0 : Fin 3) (1 : ℝ) := by
  have hev : helmholtzSignWitnessPot =ᶠ[𝓝 x] fun y : Vec3 ↦ y 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hy ↦
      helmholtzSignWitnessPot_eq_of_mem_ball hy
  ext i
  rw [helmholtzSignWitnessField_apply, gradient_eq_of_eventuallyEq hev, gradient_coord_eq_fderiv',
    fderiv_proj_apply]
  fin_cases i <;> simp

/-- `helmholtzSignWitnessField` is irrotational everywhere on $\mathbb{R}^3$. -/
theorem vecCurl_helmholtzSignWitnessField (x : Vec3) :
    vecCurl helmholtzSignWitnessField x = 0 :=
  vecCurl_gradient_eq_zero (contDiff_helmholtzSignWitnessPot.of_le (by simp)) x

/-- The Helmholtz vector potential of `helmholtzSignWitnessField` vanishes identically. -/
theorem helmholtzVectorPotential_helmholtzSignWitnessField :
    helmholtzVectorPotential helmholtzSignWitnessField = 0 := by
  rw [helmholtzVectorPotential_def,
    show vecCurl helmholtzSignWitnessField = 0 from funext vecCurl_helmholtzSignWitnessField,
    coulombPotential3D_zero]

/-- The Helmholtz scalar potential of `helmholtzSignWitnessField` equals `-helmholtzSignWitnessPot`
identically on $\mathbb{R}^3$. -/
theorem helmholtzScalarPotential_helmholtzSignWitnessField :
    helmholtzScalarPotential helmholtzSignWitnessField = -helmholtzSignWitnessPot :=
  helmholtzScalarPotential_gradient_eq_neg
    (contDiff_helmholtzSignWitnessPot.of_le (by simp)) hasCompactSupport_helmholtzSignWitnessPot

/-- Evaluating $+\nabla \Phi_F + \mathrm{curl}\,A_F$ on `helmholtzSignWitnessField` yields $-F(x)$
at every $x \in \mathbb{R}^3$. -/
theorem pos_grad_add_curl_helmholtzSignWitnessField (x : Vec3) :
    ∇ (helmholtzScalarPotential helmholtzSignWitnessField) x +
        vecCurl (helmholtzVectorPotential helmholtzSignWitnessField) x =
      -helmholtzSignWitnessField x := by
  rw [helmholtzScalarPotential_helmholtzSignWitnessField,
    helmholtzVectorPotential_helmholtzSignWitnessField, vecCurl_zero, add_zero]
  ext i
  rw [gradient_coord_eq_fderiv', fderiv_neg, neg_apply, PiLp.neg_apply,
    helmholtzSignWitnessField_apply, gradient_coord_eq_fderiv']

/-- Pointwise sign sharpness on $B(0, 1)$: for every $x \in B(0, 1)$, `helmholtzSignWitnessField`
satisfies $F(x) = e_0 \ne -e_0 = +\nabla \Phi_F(x) + \mathrm{curl}\,A_F(x)$. -/
theorem helmholtzSignWitnessField_ne_pos_grad_add_curl {x : Vec3} (hx : x ∈ ball 0 1) :
    helmholtzSignWitnessField x ≠
      ∇ (helmholtzScalarPotential helmholtzSignWitnessField) x +
        vecCurl (helmholtzVectorPotential helmholtzSignWitnessField) x := by
  rw [pos_grad_add_curl_helmholtzSignWitnessField, helmholtzSignWitnessField_eq_of_mem_ball hx]
  intro h
  have h0 := congr_arg (fun v : Vec3 ↦ v 0) h
  simp only [PiLp.single_eq_same, PiLp.neg_apply] at h0
  linarith

end SignSharpness

/-! ### Localized smooth solenoidal swirl velocity and iterated Biot–Savart sharpness -/

section LocalizedSwirl

/-- Compactly supported scalar stream function $\varphi(x) = -\chi(x)\,\|x\|^2 / 2$, agreeing with
$-\|x\|^2 / 2$ on the open unit ball $B(0, 1)$. -/
def localizedSwirlPot (x : Vec3) : ℝ := -(unitBump3D x * (‖x‖ ^ 2 / 2))

lemma localizedSwirlPot_def :
    localizedSwirlPot = fun x : Vec3 ↦ -(unitBump3D x * (‖x‖ ^ 2 / 2)) := by rfl

@[simp, grind =] lemma localizedSwirlPot_apply (x : Vec3) :
    localizedSwirlPot x = -(unitBump3D x * (‖x‖ ^ 2 / 2)) := by rfl

/-- `localizedSwirlPot` is $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_localizedSwirlPot : ContDiff ℝ ∞ localizedSwirlPot :=
  (unitBump3D.contDiff.mul ((contDiff_norm_sq ℝ).div_const 2)).neg

/-- `localizedSwirlPot` has compact support. -/
theorem hasCompactSupport_localizedSwirlPot : HasCompactSupport localizedSwirlPot :=
  unitBump3D.hasCompactSupport.mul_right.neg

/-- On $B(0, 1)$, `localizedSwirlPot x = -(‖x‖ ^ 2 / 2)`. -/
theorem localizedSwirlPot_eq_of_mem_ball {x : Vec3} (hx : x ∈ ball 0 1) :
    localizedSwirlPot x = -(‖x‖ ^ 2 / 2) := by
  rw [localizedSwirlPot_apply, unitBump3D.one_of_mem_closedBall (ball_subset_closedBall hx),
    one_mul]

/-- Smooth compactly supported divergence-free swirl velocity $v = \mathrm{curl}(\varphi\,e_2)$,
agreeing with solid-body rotation $(-x_1, x_0, 0)$ on $B(0, 1)$. -/
def localizedSwirlVel (x : Vec3) : Vec3 :=
  vecCurl (fun y ↦ localizedSwirlPot y • single (2 : Fin 3) (1 : ℝ)) x

lemma localizedSwirlVel_def :
    localizedSwirlVel =
      vecCurl (fun y ↦ localizedSwirlPot y • single (2 : Fin 3) (1 : ℝ)) := by rfl

@[simp, grind =] lemma localizedSwirlVel_apply (x : Vec3) :
    localizedSwirlVel x =
      vecCurl (fun y ↦ localizedSwirlPot y • single (2 : Fin 3) (1 : ℝ)) x := by rfl

/-- `localizedSwirlVel` is $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_localizedSwirlVel : ContDiff ℝ ∞ localizedSwirlVel :=
  (contDiff_smul_single_two contDiff_localizedSwirlPot).vecCurl (by simp)

/-- `localizedSwirlVel` has compact support. -/
theorem hasCompactSupport_localizedSwirlVel : HasCompactSupport localizedSwirlVel :=
  (hasCompactSupport_smul_single_two hasCompactSupport_localizedSwirlPot).vecCurl

/-- `localizedSwirlVel` is divergence-free everywhere on $\mathbb{R}^3$. -/
theorem spatialDiv_localizedSwirlVel (x : Vec3) : spatialDiv localizedSwirlVel x = 0 :=
  spatialDiv_vecCurl_eq_zero
    ((contDiff_smul_single_two contDiff_localizedSwirlPot).of_le (by simp)) x

/-- On $B(0, 1)$, `localizedSwirlVel` equals solid-body rotation $x \mapsto (-x_1, x_0, 0)$. -/
theorem localizedSwirlVel_eq_of_mem_ball {x : Vec3} (hx : x ∈ ball 0 1) :
    localizedSwirlVel x = WithLp.toLp 2 ![-x 1, x 0, 0] := by
  have hev : localizedSwirlPot =ᶠ[𝓝 x] fun y : Vec3 ↦ -(‖y‖ ^ 2 / 2) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hy ↦
      localizedSwirlPot_eq_of_mem_ball hy
  have hfderiv : ∀ i : Fin 3, fderiv ℝ localizedSwirlPot x (single i 1) = -x i := fun i ↦ by
    rw [hev.fderiv_eq,
      show (fun y : Vec3 ↦ -(‖y‖ ^ 2 / 2)) = -((1 / 2 : ℝ) • fun y : Vec3 ↦ ‖y‖ ^ 2) by
        ext y; simp [div_eq_mul_inv, mul_comm],
      fderiv_neg, fderiv_const_smul (hasFDerivAt_norm_sq_vec3 x).differentiableAt]
    simp only [neg_apply, smul_apply, smul_eq_mul, fderiv_norm_sq_vec3_single]; ring
  rw [localizedSwirlVel_apply, vecCurl_smul_single_two, hfderiv 1, hfderiv 0, neg_neg]

/-- On $B(0, 1)$, the vorticity $\mathrm{curl}\,v$ of `localizedSwirlVel` is $(0, 0, 2)$. -/
theorem vecCurl_localizedSwirlVel_eq_of_mem_ball {x : Vec3} (hx : x ∈ ball 0 1) :
    vecCurl localizedSwirlVel x = single (2 : Fin 3) (2 : ℝ) := by
  have hev : localizedSwirlVel =ᶠ[𝓝 x] fun y : Vec3 ↦ WithLp.toLp 2 ![-y 1, y 0, 0] :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hy ↦
      localizedSwirlVel_eq_of_mem_ball hy
  have h0 : (fun y : Vec3 ↦ (WithLp.toLp 2 ![-y 1, y 0, (0 : ℝ)]) 0) = fun y ↦ -y 1 := rfl
  have h1 : (fun y : Vec3 ↦ (WithLp.toLp 2 ![-y 1, y 0, (0 : ℝ)]) 1) = fun y ↦ y 0 := rfl
  have h2 : (fun y : Vec3 ↦ (WithLp.toLp 2 ![-y 1, y 0, (0 : ℝ)]) 2) = fun _ ↦ 0 := rfl
  rw [vecCurl_eq_of_eventuallyEq hev]; ext m; fin_cases m
  · change vecCurl (fun y : Vec3 ↦ WithLp.toLp 2 ![-y 1, y 0, 0]) x 0 =
      (single (2 : Fin 3) (2 : ℝ)) 0
    rw [vecCurl_apply, curlIndexPair_zero, h2, h1, fderiv_proj_apply]; simp
  · change vecCurl (fun y : Vec3 ↦ WithLp.toLp 2 ![-y 1, y 0, 0]) x 1 =
      (single (2 : Fin 3) (2 : ℝ)) 1
    rw [vecCurl_apply, curlIndexPair_one, h0, h2, fderiv_neg_proj_apply]; simp
  · change vecCurl (fun y : Vec3 ↦ WithLp.toLp 2 ![-y 1, y 0, 0]) x 2 =
      (single (2 : Fin 3) (2 : ℝ)) 2
    rw [vecCurl_apply, curlIndexPair_two, h1, h0, fderiv_proj_apply, fderiv_neg_proj_apply]
    norm_num

/-- On $B(0, 1)$, `localizedSwirlVel` is harmonic ($\Delta v = 0$). -/
theorem laplacian_localizedSwirlVel_eq_zero_of_mem_ball {x : Vec3} (hx : x ∈ ball 0 1) :
    Δ localizedSwirlVel x = 0 := by
  rw [laplacian_eq_neg_vecCurl_vecCurl (contDiff_localizedSwirlVel.of_le (by simp))
    spatialDiv_localizedSwirlVel x]
  have hev : vecCurl localizedSwirlVel =ᶠ[𝓝 x] fun _ : Vec3 ↦ single (2 : Fin 3) (2 : ℝ) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hy ↦
      vecCurl_localizedSwirlVel_eq_of_mem_ball hy
  rw [vecCurl_eq_of_eventuallyEq hev, vecCurl_const, neg_zero]

end LocalizedSwirl

section IteratedBiotSavartSharpness

private lemma localizedSwirlVel_ne_biotSavartOp :
    ∃ x, localizedSwirlVel x ≠ biotSavartOp localizedSwirlVel x := by
  refine exists_ne_biotSavartOp_of_vecCurl_ne (contDiff_localizedSwirlVel.of_le (by simp))
    hasCompactSupport_localizedSwirlVel spatialDiv_localizedSwirlVel (x := 0) ?_
  rw [vecCurl_localizedSwirlVel_eq_of_mem_ball (mem_ball_self zero_lt_one),
    localizedSwirlVel_eq_of_mem_ball (mem_ball_self zero_lt_one)]
  intro h
  have h2 := congr_arg (fun v : Vec3 ↦ v 2) h
  simp only [PiLp.single_eq_same, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h2
  norm_num at h2

/-- Off-by-one exponent sharpness for every $k \in \mathbb{N}$: `localizedSwirlVel` refutes
$v = \mathcal{B}^{k+1}(\mathrm{curl}^k v)$ simultaneously for all $k \in \mathbb{N}$. -/
theorem localizedSwirlVel_ne_iteratedBiotSavartOp_succ (k : ℕ) :
    ∃ x, localizedSwirlVel x ≠
      iteratedBiotSavartOp (k + 1) (iteratedVecCurl k localizedSwirlVel) x := by
  have heq := iteratedBiotSavartOp_succ_iteratedVecCurl_eq_biotSavartOp (k := k)
    (contDiff_localizedSwirlVel.of_le (by simp))
    hasCompactSupport_localizedSwirlVel spatialDiv_localizedSwirlVel
  obtain ⟨x, hx⟩ := localizedSwirlVel_ne_biotSavartOp
  exact ⟨x, by rwa [heq]⟩

end IteratedBiotSavartSharpness

/-! ### Failure of $O(\|y\|^{-1})$ decay for 3D Coulomb and Biot–Savart integrability -/

section CoulombDecaySharpness

/-- Shifted-ball non-integrability criterion on $\mathbb{R}^3$: if there exist $c > 0$ and
$R_0 \in \mathbb{R}$ such that for every $R \ge R_0$ there is a ball $B(a, R) \subset \mathbb{R}^3$
on which $\|f(y)\| \ge c / R^2$, then $f$ is not Lebesgue-integrable on $\mathbb{R}^3$. -/
theorem not_integrable_of_inv_sq_lower_bound_on_ball {F : Type*} [NormedAddCommGroup F]
    {f : Vec3 → F} {c R₀ : ℝ} (hc : 0 < c)
    (hbd : ∀ R ≥ R₀, ∃ a : Vec3, ∀ y ∈ ball a R, c / R ^ 2 ≤ ‖f y‖) :
    ¬ Integrable f volume := by
  intro hf
  let I : ℝ := ∫ y : Vec3, ‖f y‖
  let v₀ : ℝ := Real.pi * 4 / 3
  have hv₀_pos : 0 < v₀ := by positivity
  have hcv_pos : 0 < c * v₀ := mul_pos hc hv₀_pos
  let R : ℝ := max (max R₀ 1) ((I + 1) / (c * v₀))
  have hR_one : 1 ≤ R := (le_max_right R₀ 1).trans (le_max_left _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_one
  obtain ⟨a, ha⟩ := hbd R ((le_max_left R₀ 1).trans (le_max_left _ _))
  have hvol : volume.real (ball a R) = R ^ 3 * v₀ := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR_pos.le, ENNReal.toReal_ofReal hv₀_pos.le]
  have hle1 : ∫ _ in ball a R, (c / R ^ 2) ≤ ∫ y in ball a R, ‖f y‖ :=
    setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hf.norm.integrableOn
      measurableSet_ball ha
  have hle2 : ∫ y in ball a R, ‖f y‖ ≤ I :=
    setIntegral_le_integral hf.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hlhs : ∫ _ in ball a R, (c / R ^ 2) = c * v₀ * R := by
    rw [setIntegral_const, smul_eq_mul, hvol]
    have hRne : R ≠ 0 := hR_pos.ne'; field_simp [hRne]
  have hmul : I + 1 ≤ c * v₀ * R := (div_le_iff₀' hcv_pos).mp (le_max_right _ _)
  linarith

private lemma ball_geometry_estimate {x y : Vec3} {R : ℝ} (hR1 : 1 ≤ R) (hRx : ‖x‖ < R)
    (hy : y ∈ ball ((2 * R) • single (0 : Fin 3) (1 : ℝ)) R) :
    R < y 0 ∧ ‖y‖ < 3 * R ∧ 1 + ‖y‖ ^ 2 ≤ 10 * R ^ 2 ∧ 0 < ‖x - y‖ ∧ ‖x - y‖ < 4 * R := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  set cR : Vec3 := (2 * R) • single (0 : Fin 3) (1 : ℝ)
  have hcR_norm : ‖cR‖ = 2 * R := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hR_pos]), PiLp.norm_single]; norm_num
  have hdist : ‖y - cR‖ < R := by simpa [mem_ball, dist_eq_norm] using hy
  have hcoord_le : |y 0 - 2 * R| ≤ ‖y - cR‖ := by simpa [cR] using PiLp.norm_apply_le (y - cR) 0
  have hy0 : R < y 0 := by linarith [neg_le_abs (y 0 - 2 * R)]
  have hynorm : ‖y‖ < 3 * R := by
    have htri : ‖y‖ ≤ ‖y - cR‖ + ‖cR‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - cR) cR
    linarith
  have hsq : 1 + ‖y‖ ^ 2 ≤ 10 * R ^ 2 := by
    have : 1 ≤ R ^ 2 := by nlinarith
    have : ‖y‖ ^ 2 ≤ (3 * R) ^ 2 := by nlinarith [norm_nonneg y]
    nlinarith
  have hxy_ne : x - y ≠ 0 := fun h0 ↦ by
    have hx0 : x 0 ≤ ‖x‖ := (le_abs_self _).trans (PiLp.norm_apply_le x 0)
    have hxy0 : x 0 = y 0 := congr_arg (fun v : Vec3 ↦ v 0) (sub_eq_zero.mp h0)
    linarith
  exact ⟨hy0, hynorm, hsq, norm_pos_iff.mpr hxy_ne, lt_of_le_of_lt (norm_sub_le x y) (by linarith)⟩

/-- Scalar witness for failure of $O(\|y\|^{-1})$ Coulomb integrability on $\mathbb{R}^3$:
for every $x \in \mathbb{R}^3$, $y \mapsto (1 + \|y\|^2)^{-1/2} \|x - y\|^{-1}$ is not integrable on
$\mathbb{R}^3$. -/
theorem not_integrable_inv_sqrt_one_add_norm_sq_mul_inv_norm_sub (x : Vec3) :
    ¬ Integrable (fun y : Vec3 ↦ (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖x - y‖⁻¹) volume := by
  refine not_integrable_of_inv_sq_lower_bound_on_ball (c := (1 / 16 : ℝ))
    (R₀ := max (‖x‖ + 1) 1) (by norm_num) fun R hR ↦ ?_
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hRx : ‖x‖ < R := lt_of_lt_of_le (lt_add_one ‖x‖) ((le_max_left _ _).trans hR)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨(2 * R) • single (0 : Fin 3) (1 : ℝ), fun y hy ↦ ?_⟩
  obtain ⟨_, _, hsq, hxy_pos, hxy_lt⟩ := ball_geometry_estimate hR1 hRx hy
  have h16 : 1 + ‖y‖ ^ 2 ≤ (4 * R) ^ 2 := by nlinarith
  have hrpow1 : (4 * R)⁻¹ ≤ (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    have hmono := Real.rpow_le_rpow_of_nonpos (by positivity) h16 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have h4R : ((4 * R) ^ 2) ^ (-(1 / 2 : ℝ)) = (4 * R)⁻¹ := by
      rw [show (4 * R) ^ 2 = (4 * R) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul (by linarith [hR_pos]),
        show (2 : ℝ) * -(1 / 2 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    rwa [h4R] at hmono
  have hinv : (4 * R)⁻¹ ≤ ‖x - y‖⁻¹ := (inv_le_inv₀ (by positivity) hxy_pos).mpr hxy_lt.le
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 / 16 : ℝ) / R ^ 2 = (4 * R)⁻¹ * (4 * R)⁻¹ := by field_simp; ring
    _ ≤ (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖x - y‖⁻¹ :=
        mul_le_mul hrpow1 hinv (by positivity) (by positivity)

/-- Smooth divergence-free vector field on $\mathbb{R}^3$ given by the curl of the radial
logarithmic potential $\ln(1 + \|z\|^2)\,e_2$, explicitly
$(2 y_1 / (1 + \|y\|^2), -2 y_0 / (1 + \|y\|^2), 0)$. It decays as $O(\|y\|^{-1})$ at infinity,
yet fails to be Coulomb-integrable against $\|x - y\|^{-1}$ at every $x \in \mathbb{R}^3$. -/
def radialLogCurlField (y : Vec3) : Vec3 :=
  vecCurl (fun z ↦ Real.log (1 + ‖z‖ ^ 2) • single (2 : Fin 3) (1 : ℝ)) y

lemma radialLogCurlField_def :
    radialLogCurlField =
      vecCurl (fun z ↦ Real.log (1 + ‖z‖ ^ 2) • single (2 : Fin 3) (1 : ℝ)) := by rfl

@[simp, grind =] lemma radialLogCurlField_apply (y : Vec3) :
    radialLogCurlField y =
      vecCurl (fun z ↦ Real.log (1 + ‖z‖ ^ 2) • single (2 : Fin 3) (1 : ℝ)) y := by rfl

private lemma contDiff_log_one_add_norm_sq :
    ContDiff ℝ ∞ (fun z : Vec3 ↦ Real.log (1 + ‖z‖ ^ 2)) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).log fun _ ↦ by positivity

/-- Explicit coordinate formula for `radialLogCurlField`:
$F(y) = (2 y_1 / (1 + \|y\|^2), -2 y_0 / (1 + \|y\|^2), 0)$. -/
theorem radialLogCurlField_eq (y : Vec3) :
    radialLogCurlField y =
      WithLp.toLp 2 ![2 * y 1 / (1 + ‖y‖ ^ 2), -(2 * y 0 / (1 + ‖y‖ ^ 2)), 0] := by
  have hfd : ∀ i : Fin 3,
      fderiv ℝ (fun z : Vec3 ↦ Real.log (1 + ‖z‖ ^ 2)) y (single i 1) =
        2 * y i / (1 + ‖y‖ ^ 2) := fun i ↦ by
    have hden : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
    have hinner : HasFDerivAt (fun z : Vec3 ↦ 1 + ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
      have h := (hasFDerivAt_const (1 : ℝ) y).add (hasFDerivAt_norm_sq_vec3 y)
      rwa [zero_add] at h
    have hlog := (Real.hasDerivAt_log hden).comp_hasFDerivAt y hinner
    have hcomp : (Real.log ∘ fun z : Vec3 ↦ 1 + ‖z‖ ^ 2) =
        fun z : Vec3 ↦ Real.log (1 + ‖z‖ ^ 2) := rfl
    rw [hcomp] at hlog; rw [hlog.fderiv]
    simp [div_eq_mul_inv, PiLp.inner_apply, mul_comm]
  rw [radialLogCurlField_apply, vecCurl_smul_single_two, hfd 1, hfd 0]

/-- `radialLogCurlField` is $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_radialLogCurlField : ContDiff ℝ ∞ radialLogCurlField :=
  (contDiff_smul_single_two contDiff_log_one_add_norm_sq).vecCurl (by simp)

/-- `radialLogCurlField` is divergence-free everywhere on $\mathbb{R}^3$. -/
theorem spatialDiv_radialLogCurlField (y : Vec3) : spatialDiv radialLogCurlField y = 0 :=
  spatialDiv_vecCurl_eq_zero
    ((contDiff_smul_single_two contDiff_log_one_add_norm_sq).of_le (by simp)) y

private lemma norm_radialLogCurlField_sq_le (y : Vec3) :
    ‖radialLogCurlField y‖ ^ 2 ≤ (2 * ‖y‖ / (1 + ‖y‖ ^ 2)) ^ 2 := by
  have hsum : y 0 ^ 2 + y 1 ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : ‖y 0‖ ^ 2 = y 0 ^ 2 := by simp
    have h1 : ‖y 1‖ ^ 2 = y 1 ^ 2 := by simp
    linarith [sq_nonneg ‖y 2‖]
  rw [radialLogCurlField_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  let w : Vec3 := WithLp.toLp 2 ![2 * y 1 / (1 + ‖y‖ ^ 2), -(2 * y 0 / (1 + ‖y‖ ^ 2)), (0 : ℝ)]
  have hval : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 =
      (2 * y 1 / (1 + ‖y‖ ^ 2)) ^ 2 + (2 * y 0 / (1 + ‖y‖ ^ 2)) ^ 2 := by
    have h0 : w 0 = 2 * y 1 / (1 + ‖y‖ ^ 2) := rfl
    have h1 : w 1 = -(2 * y 0 / (1 + ‖y‖ ^ 2)) := rfl
    have h2 : w 2 = 0 := rfl
    rw [h0, h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, norm_zero, sq_abs, sq_abs, neg_sq]
    ring
  change ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 ≤ _
  rw [hval, div_pow, div_pow, div_pow, ← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg (1 + ‖y‖ ^ 2))

/-- Uniform pointwise bound: `‖radialLogCurlField y‖ ≤ 1` for every $y \in \mathbb{R}^3$. -/
theorem norm_radialLogCurlField_le_one (y : Vec3) : ‖radialLogCurlField y‖ ≤ 1 := by
  have h2y : 2 * ‖y‖ / (1 + ‖y‖ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (‖y‖ - 1)]
  exact (le_of_sq_le_sq (norm_radialLogCurlField_sq_le y) (by positivity)).trans h2y

/-- Exact $O(\|y\|^{-1})$ decay bound: for every nonzero $y \in \mathbb{R}^3$,
`‖radialLogCurlField y‖ ≤ 2 / ‖y‖`. -/
theorem norm_radialLogCurlField_le {y : Vec3} (hy : y ≠ 0) :
    ‖radialLogCurlField y‖ ≤ 2 / ‖y‖ := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  refine (le_of_sq_le_sq (norm_radialLogCurlField_sq_le y) (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) hyn]; nlinarith

/-- Smooth solenoidal witness for failure of $O(\|y\|^{-1})$ Coulomb integrability: for every
$x \in \mathbb{R}^3$, $y \mapsto \|x - y\|^{-1} \cdot \mathrm{radialLogCurlField}(y)$ is not
integrable on $\mathbb{R}^3$. -/
theorem not_integrable_inv_norm_sub_smul_radialLogCurlField (x : Vec3) :
    ¬ Integrable (fun y : Vec3 ↦ ‖x - y‖⁻¹ • radialLogCurlField y) volume := by
  refine not_integrable_of_inv_sq_lower_bound_on_ball (c := (1 / 20 : ℝ))
    (R₀ := max (‖x‖ + 1) 1) (by norm_num) fun R hR ↦ ?_
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hRx : ‖x‖ < R := lt_of_lt_of_le (lt_add_one ‖x‖) ((le_max_left _ _).trans hR)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨(2 * R) • single (0 : Fin 3) (1 : ℝ), fun y hy ↦ ?_⟩
  obtain ⟨hy0, _, hsq, hxy_pos, hxy_lt⟩ := ball_geometry_estimate hR1 hRx hy
  have hy0_pos : 0 < y 0 := lt_trans hR_pos hy0
  have hfield_ge : (1 / 5 : ℝ) / R ≤ ‖radialLogCurlField y‖ := by
    have hcoord : |radialLogCurlField y 1| ≤ ‖radialLogCurlField y‖ :=
      PiLp.norm_apply_le (radialLogCurlField y) 1
    have hval : |radialLogCurlField y 1| = 2 * y 0 / (1 + ‖y‖ ^ 2) := by
      rw [radialLogCurlField_eq]
      have hpos : 0 ≤ 2 * y 0 / (1 + ‖y‖ ^ 2) := by positivity
      simp [abs_neg, abs_of_nonneg hpos]
    rw [hval] at hcoord
    refine le_trans ?_ hcoord
    rw [div_le_div_iff₀ hR_pos (by positivity)]; nlinarith
  have hinv : (4 * R)⁻¹ ≤ ‖x - y‖⁻¹ := (inv_le_inv₀ (by positivity) hxy_pos).mpr hxy_lt.le
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 20 : ℝ) / R ^ 2 = (4 * R)⁻¹ * ((1 / 5 : ℝ) / R) := by field_simp; ring
    _ ≤ ‖x - y‖⁻¹ * ‖radialLogCurlField y‖ :=
        mul_le_mul hinv hfield_ge (by positivity) (by positivity)

/-- At every point $x \in \mathbb{R}^3$, the convolution of the 3D Newtonian kernel $G_3$ with
`radialLogCurlField` fails to exist in the Bochner sense. -/
theorem not_convolutionExistsAt_newtonianKernel_radialLogCurlField (x : Vec3) :
    ¬ ConvolutionExistsAt (TauCeti.newtonianKernel 3) radialLogCurlField x (lsmul ℝ ℝ) volume := by
  intro hconv
  apply not_integrable_inv_norm_sub_smul_radialLogCurlField x
  have hswap : Integrable (fun y : Vec3 ↦ (4 * Real.pi * ‖x - y‖)⁻¹ • radialLogCurlField y)
      volume := by
    refine (hconv.comp_sub_left x).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [lsmul_apply]
    rw [sub_sub_cancel, TauCeti.newtonianKernel_three]
  refine (hswap.smul (4 * Real.pi)).congr (Eventually.of_forall fun y ↦ ?_)
  rw [Pi.smul_apply, smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end CoulombDecaySharpness

end PaperLib.PDE

end
