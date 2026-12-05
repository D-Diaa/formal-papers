/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.AxisymmetricEuler
public import PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Five-Dimensional Axisymmetric Laplacian and Relative-Vorticity Euler Systems

Planar symplectic rotation and perpendicular gradient operators on $\mathbb{R}^2$, the 5D
axisymmetric Laplacian $\Delta_5 \psi = \partial_{rr} \psi + \frac{3}{r}\partial_r \psi +
\partial_{zz} \psi$, its exact bridges to the azimuthal stream operator, Grad–Shafranov operator,
no-swirl vorticity, rescaled inner coordinates, and the 5D Euclidean Laplacian on
`EuclideanSpace ℝ (Fin 5)`, together with axisymmetric relative-vorticity Euler PDE systems,
travelling/translating reductions, and non-vacuity witnesses.

All results are proved under standard Lean axioms.

## Main declarations

* `VortexRing.perpVec`, `VortexRing.planarGrad`, `VortexRing.perpGrad`, `VortexRing.perpGradDot`,
  `VortexRing.perpGradDot_comp_right`.
* `VortexRing.planarLaplacian`, `VortexRing.laplacianFive`, `VortexRing.axisymmetricStreamOp`,
  `VortexRing.rescaledLaplacianFive`, `VortexRing.laplacianFive_mul`,
  `VortexRing.axisymmetricStreamOp_mul_fst`, `VortexRing.gradShafranovOp_mul_fst_sq`,
  `VortexRing.noSwirlVorticity_of_relativeStream`, `VortexRing.laplacianFive_rescale_translate`.
* `VortexRing.cyl5Radius`, `VortexRing.cyl5Coords`, `VortexRing.liftFiveDim`,
  `VortexRing.laplacian_liftFiveDim`.
* `VortexRing.travellingEulerOp`, `VortexRing.eulerTransportOp`, `VortexRing.eulerEllipticOp`,
  `VortexRing.IsAxisymmetricRelativeEulerOn`, `VortexRing.IsTravellingVortexRingOn`,
  `VortexRing.IsTranslatingAxisymmetricEulerOn`,
  `VortexRing.isAxisymmetricRelativeEulerOn_of_travellingVortexRing`,
  `VortexRing.isTravellingVortexRingOn_of_semilinear`,
  `VortexRing.isAxisymmetricRelativeEulerOn_of_translating`, and quadratic non-vacuity witnesses.
-/

public section

noncomputable section

namespace VortexRing

open EuclideanSpace Filter InnerProductSpace Set TauCeti.PDE Topology
open scoped Laplacian

/-! ### 1. Planar symplectic rotation and gradient operators on `ℝ × ℝ` -/

/-- Counterclockwise $\pi/2$ planar symplectic rotation $(v_1, v_2)^\perp = (-v_2, v_1)$. -/
def perpVec (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

theorem perpVec_def : perpVec = fun v ↦ (-v.2, v.1) := by rfl

theorem perpVec_apply (v : ℝ × ℝ) : perpVec v = (-v.2, v.1) := by rfl

@[simp] theorem perpVec_fst (v : ℝ × ℝ) : (perpVec v).1 = -v.2 := by rfl

@[simp] theorem perpVec_snd (v : ℝ × ℝ) : (perpVec v).2 = v.1 := by rfl

@[simp] theorem perpVec_perpVec (v : ℝ × ℝ) : perpVec (perpVec v) = -v := by ext <;> simp

@[simp] theorem perpVec_add (u v : ℝ × ℝ) : perpVec (u + v) = perpVec u + perpVec v := by
  ext <;> simp; ring

@[simp] theorem perpVec_smul (c : ℝ) (v : ℝ × ℝ) : perpVec (c • v) = c • perpVec v := by
  ext <;> simp

@[simp] theorem perpVec_neg (v : ℝ × ℝ) : perpVec (-v) = -perpVec v := by ext <;> simp

@[simp] theorem perpVec_sub (u v : ℝ × ℝ) : perpVec (u - v) = perpVec u - perpVec v := by
  ext <;> simp; ring

@[simp] theorem perpVec_zero : perpVec (0 : ℝ × ℝ) = 0 := by ext <;> simp

@[simp] theorem norm_perpVec (v : ℝ × ℝ) : ‖perpVec v‖ = ‖v‖ := by
  rw [perpVec_apply, Prod.norm_def, Prod.norm_def, norm_neg, max_comm]

theorem dot_perpVec_self (v : ℝ × ℝ) : v.1 * (perpVec v).1 + v.2 * (perpVec v).2 = 0 := by
  simp; ring

/-- Meridional planar gradient $\nabla f(r, z) = (\partial_r f(r, z), \partial_z f(r, z))$. -/
def planarGrad (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (partialRho f x, partialZ f x)

theorem planarGrad_def : planarGrad = fun f x ↦ (partialRho f x, partialZ f x) := by rfl

theorem planarGrad_apply (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    planarGrad f x = (partialRho f x, partialZ f x) := by rfl

@[simp] theorem planarGrad_fst (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    (planarGrad f x).1 = partialRho f x := by rfl

@[simp] theorem planarGrad_snd (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    (planarGrad f x).2 = partialZ f x := by rfl

/-- Symplectic perpendicular gradient
$\nabla^\perp f(r, z) = (-\partial_z f(r, z), \partial_r f(r, z))$. -/
def perpGrad (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (-partialZ f x, partialRho f x)

theorem perpGrad_def : perpGrad = fun f x ↦ (-partialZ f x, partialRho f x) := by rfl

theorem perpGrad_apply (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    perpGrad f x = (-partialZ f x, partialRho f x) := by rfl

@[simp] theorem perpGrad_fst (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    (perpGrad f x).1 = -partialZ f x := by rfl

@[simp] theorem perpGrad_snd (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    (perpGrad f x).2 = partialRho f x := by rfl

theorem perpGrad_eq_perpVec_planarGrad (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    perpGrad f x = perpVec (planarGrad f x) := by rfl

/-- Planar symplectic pairing (Poisson bracket)
$\nabla^\perp f \cdot \nabla g = (-\partial_z f)\,\partial_r g + \partial_r f\,\partial_z g$. -/
def perpGradDot (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (-partialZ f x) * partialRho g x + partialRho f x * partialZ g x

theorem perpGradDot_def :
    perpGradDot = fun f g x ↦ (-partialZ f x) * partialRho g x + partialRho f x * partialZ g x := by
  rfl

theorem perpGradDot_apply (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    perpGradDot f g x = (-partialZ f x) * partialRho g x + partialRho f x * partialZ g x := by rfl

@[simp] theorem perpGradDot_self (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : perpGradDot f f x = 0 := by
  rw [perpGradDot_apply]; ring

theorem perpGradDot_antisymm (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    perpGradDot f g x = -perpGradDot g f x := by rw [perpGradDot_apply, perpGradDot_apply]; ring

@[simp] theorem perpGradDot_const_left (c : ℝ) (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    perpGradDot (fun _ ↦ c) g x = 0 := by simp [perpGradDot_apply, partialRho_def, partialZ_def]

@[simp] theorem perpGradDot_const_right (f : ℝ × ℝ → ℝ) (c : ℝ) (x : ℝ × ℝ) :
    perpGradDot f (fun _ ↦ c) x = 0 := by simp [perpGradDot_apply, partialRho_def, partialZ_def]

/-- Functional dependence annihilates the planar Poisson bracket:
$\nabla^\perp f \cdot \nabla(F \circ f) = 0$. -/
theorem perpGradDot_comp_right {f : ℝ × ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F (f x)) :
    perpGradDot f (F ∘ f) x = 0 := by
  have hr : partialRho (F ∘ f) x = deriv F (f x) * partialRho f x :=
    (hF.hasDerivAt.comp x.1 (hasDerivAt_partialRho_slice hf)).deriv
  have hz : partialZ (F ∘ f) x = deriv F (f x) * partialZ f x :=
    (hF.hasDerivAt.comp x.2 (hasDerivAt_partialZ_slice hf)).deriv
  rw [perpGradDot_apply, hr, hz]; ring

/-! ### 2. Planar and five-dimensional axisymmetric Laplacians -/

private lemma partialRho_neg (f : ℝ × ℝ → ℝ) : partialRho (-f) = -partialRho f :=
  funext fun _ ↦ deriv.neg

private lemma partialZ_neg (f : ℝ × ℝ → ℝ) : partialZ (-f) = -partialZ f :=
  funext fun _ ↦ deriv.neg

private lemma partialRho_smul (c : ℝ) (f : ℝ × ℝ → ℝ) : partialRho (c • f) = c • partialRho f :=
  funext fun _ ↦ deriv_const_mul_field c

private lemma partialZ_smul (c : ℝ) (f : ℝ × ℝ → ℝ) : partialZ (c • f) = c • partialZ f :=
  funext fun _ ↦ deriv_const_mul_field c

private lemma partialRho_mul {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialRho (fun p ↦ f p * g p) x = partialRho f x * g x + f x * partialRho g x := by
  rw [partialRho_def]
  exact ((hasDerivAt_partialRho_slice hf).fun_mul (hasDerivAt_partialRho_slice hg)).deriv

private lemma partialZ_mul {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialZ (fun p ↦ f p * g p) x = partialZ f x * g x + f x * partialZ g x := by
  rw [partialZ_def]
  exact ((hasDerivAt_partialZ_slice hf).fun_mul (hasDerivAt_partialZ_slice hg)).deriv

private lemma partialRho_partialRho_add {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    partialRho (partialRho (f + g)) x =
      partialRho (partialRho f) x + partialRho (partialRho g) x := by
  have hev : (fun r ↦ partialRho (f + g) (r, x.2)) =ᶠ[𝓝 x.1]
      fun r ↦ partialRho f (r, x.2) + partialRho g (r, x.2) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      ((hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).and
        (hg.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))))] with r ⟨hfr, hgr⟩
    exact partialRho_add (hfr.differentiableAt (by norm_num)) (hgr.differentiableAt (by norm_num))
  rw [partialRho_def, hev.deriv_eq]
  exact ((hasDerivAt_partialRho_slice ((contDiffAt_partialRho hf
    (by norm_num)).differentiableAt one_ne_zero)).fun_add (hasDerivAt_partialRho_slice
    ((contDiffAt_partialRho hg (by norm_num)).differentiableAt one_ne_zero))).deriv

private lemma partialZ_partialZ_add {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    partialZ (partialZ (f + g)) x = partialZ (partialZ f) x + partialZ (partialZ g) x := by
  have hev : (fun z ↦ partialZ (f + g) (x.1, z)) =ᶠ[𝓝 x.2]
      fun z ↦ partialZ f (x.1, z) + partialZ g (x.1, z) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).tendsto.eventually
      ((hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).and
        (hg.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))))] with z ⟨hfz, hgz⟩
    exact partialZ_add (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num))
  rw [partialZ_def, hev.deriv_eq]
  exact ((hasDerivAt_partialZ_slice ((contDiffAt_partialZ hf
    (by norm_num)).differentiableAt one_ne_zero)).fun_add (hasDerivAt_partialZ_slice
    ((contDiffAt_partialZ hg (by norm_num)).differentiableAt one_ne_zero))).deriv

private lemma partialRho_partialRho_mul {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    partialRho (partialRho (fun p ↦ f p * g p)) x =
      partialRho (partialRho f) x * g x + 2 * (partialRho f x * partialRho g x) +
        f x * partialRho (partialRho g) x := by
  have hev : (fun r ↦ partialRho (fun p ↦ f p * g p) (r, x.2)) =ᶠ[𝓝 x.1]
      fun r ↦ partialRho f (r, x.2) * g (r, x.2) + f (r, x.2) * partialRho g (r, x.2) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      ((hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).and
        (hg.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))))] with r ⟨hfr, hgr⟩
    exact partialRho_mul (hfr.differentiableAt (by norm_num)) (hgr.differentiableAt (by norm_num))
  rw [partialRho_def, hev.deriv_eq,
    (((hasDerivAt_partialRho_slice ((contDiffAt_partialRho hf (by norm_num)).differentiableAt
      one_ne_zero)).fun_mul (hasDerivAt_partialRho_slice (hg.differentiableAt (by norm_num))))
      |>.fun_add ((hasDerivAt_partialRho_slice (hf.differentiableAt (by norm_num))).fun_mul
        (hasDerivAt_partialRho_slice ((contDiffAt_partialRho hg (by norm_num)).differentiableAt
          one_ne_zero)))).deriv]; ring

private lemma partialZ_partialZ_mul {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    partialZ (partialZ (fun p ↦ f p * g p)) x =
      partialZ (partialZ f) x * g x + 2 * (partialZ f x * partialZ g x) +
        f x * partialZ (partialZ g) x := by
  have hev : (fun z ↦ partialZ (fun p ↦ f p * g p) (x.1, z)) =ᶠ[𝓝 x.2]
      fun z ↦ partialZ f (x.1, z) * g (x.1, z) + f (x.1, z) * partialZ g (x.1, z) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).tendsto.eventually
      ((hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).and
        (hg.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))))] with z ⟨hfz, hgz⟩
    exact partialZ_mul (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num))
  rw [partialZ_def, hev.deriv_eq,
    (((hasDerivAt_partialZ_slice ((contDiffAt_partialZ hf (by norm_num)).differentiableAt
      one_ne_zero)).fun_mul (hasDerivAt_partialZ_slice (hg.differentiableAt (by norm_num))))
      |>.fun_add ((hasDerivAt_partialZ_slice (hf.differentiableAt (by norm_num))).fun_mul
        (hasDerivAt_partialZ_slice ((contDiffAt_partialZ hg (by norm_num)).differentiableAt
          one_ne_zero)))).deriv]; ring

/-- Planar Laplacian $\Delta f(r, z) = \partial_{rr} f(r, z) + \partial_{zz} f(r, z)$. -/
def planarLaplacian (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  partialRho (partialRho f) x + partialZ (partialZ f) x

theorem planarLaplacian_def (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    planarLaplacian f x = partialRho (partialRho f) x + partialZ (partialZ f) x := by rfl

@[simp] theorem planarLaplacian_const (c : ℝ) (x : ℝ × ℝ) :
    planarLaplacian (fun _ ↦ c) x = 0 := by simp [planarLaplacian_def, partialRho_def, partialZ_def]

theorem planarLaplacian_neg (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    planarLaplacian (-f) x = -planarLaplacian f x := by
  rw [planarLaplacian_def, partialRho_neg, partialZ_neg, partialRho_neg, partialZ_neg,
    Pi.neg_apply, Pi.neg_apply, planarLaplacian_def]; ring

theorem planarLaplacian_smul (c : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    planarLaplacian (c • f) x = c * planarLaplacian f x := by
  rw [planarLaplacian_def, partialRho_smul, partialZ_smul, partialRho_smul, partialZ_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, planarLaplacian_def]; ring

theorem planarLaplacian_add {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    planarLaplacian (f + g) x = planarLaplacian f x + planarLaplacian g x := by
  rw [planarLaplacian_def, partialRho_partialRho_add hf hg, partialZ_partialZ_add hf hg,
    planarLaplacian_def, planarLaplacian_def]; ring

theorem planarLaplacian_sub {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    planarLaplacian (f - g) x = planarLaplacian f x - planarLaplacian g x := by
  have hgn : ContDiffAt ℝ 2 (-g) x := hg.neg
  rw [sub_eq_add_neg, planarLaplacian_add hf hgn, planarLaplacian_neg, sub_eq_add_neg]

/-- Five-dimensional axisymmetric Laplacian
$\Delta_5 \psi(r, z) = \partial_{rr} \psi + \frac{3}{r} \partial_r \psi + \partial_{zz} \psi$. -/
def laplacianFive (ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  partialRho (partialRho ψ) x + (3 / x.1) * partialRho ψ x + partialZ (partialZ ψ) x

theorem laplacianFive_def (ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    laplacianFive ψ x =
      partialRho (partialRho ψ) x + (3 / x.1) * partialRho ψ x + partialZ (partialZ ψ) x := by rfl

@[simp] theorem laplacianFive_const (c : ℝ) (x : ℝ × ℝ) : laplacianFive (fun _ ↦ c) x = 0 := by
  simp [laplacianFive_def, partialRho_def, partialZ_def]

theorem laplacianFive_neg (ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    laplacianFive (-ψ) x = -laplacianFive ψ x := by
  rw [laplacianFive_def, partialRho_neg, partialZ_neg, partialRho_neg, partialZ_neg,
    Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, laplacianFive_def]; ring

theorem laplacianFive_smul (c : ℝ) (ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    laplacianFive (c • ψ) x = c * laplacianFive ψ x := by
  rw [laplacianFive_def, partialRho_smul, partialZ_smul, partialRho_smul, partialZ_smul,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    laplacianFive_def]; ring

theorem laplacianFive_add {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacianFive (f + g) x = laplacianFive f x + laplacianFive g x := by
  rw [laplacianFive_def, partialRho_partialRho_add hf hg, partialZ_partialZ_add hf hg,
    partialRho_add (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    laplacianFive_def, laplacianFive_def]; ring

theorem laplacianFive_sub {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacianFive (f - g) x = laplacianFive f x - laplacianFive g x := by
  have hgn : ContDiffAt ℝ 2 (-g) x := hg.neg
  rw [sub_eq_add_neg, laplacianFive_add hf hgn, laplacianFive_neg, sub_eq_add_neg]

theorem laplacianFive_translateZ (ψ : ℝ × ℝ → ℝ) (z₀ : ℝ) (x : ℝ × ℝ) :
    laplacianFive (fun p ↦ ψ (p.1, p.2 - z₀)) x = laplacianFive ψ (x.1, x.2 - z₀) := by
  have hz : partialZ (fun p ↦ ψ (p.1, p.2 - z₀)) = fun p ↦ partialZ ψ (p.1, p.2 - z₀) :=
    funext fun p ↦ deriv_comp_sub_const (fun z ↦ ψ (p.1, z)) z₀ p.2
  have hzz : partialZ (fun p ↦ partialZ ψ (p.1, p.2 - z₀)) x =
      partialZ (partialZ ψ) (x.1, x.2 - z₀) :=
    deriv_comp_sub_const (fun z ↦ partialZ ψ (x.1, z)) z₀ x.2
  rw [laplacianFive_def, hz, hzz, laplacianFive_def]; rfl

theorem laplacianFive_rescale (ψ : ℝ × ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (x : ℝ × ℝ) :
    laplacianFive (fun p ↦ ψ (a * p.1, a * p.2)) x =
      a ^ 2 * laplacianFive ψ (a * x.1, a * x.2) := by
  have hr : partialRho (fun p ↦ ψ (a * p.1, a * p.2)) =
      fun p ↦ a * partialRho ψ (a * p.1, a * p.2) :=
    funext fun p ↦ deriv_comp_mul_left a (fun r ↦ ψ (r, a * p.2)) p.1
  have hz : partialZ (fun p ↦ ψ (a * p.1, a * p.2)) =
      fun p ↦ a * partialZ ψ (a * p.1, a * p.2) :=
    funext fun p ↦ deriv_comp_mul_left a (fun z ↦ ψ (a * p.1, z)) p.2
  have hrr : partialRho (fun p ↦ a * partialRho ψ (a * p.1, a * p.2)) x =
      a ^ 2 * partialRho (partialRho ψ) (a * x.1, a * x.2) := by
    rw [partialRho_def, deriv_const_mul_field,
      deriv_comp_mul_left a (fun r ↦ partialRho ψ (r, a * x.2)) x.1, partialRho_def]; ring
  have hzz : partialZ (fun p ↦ a * partialZ ψ (a * p.1, a * p.2)) x =
      a ^ 2 * partialZ (partialZ ψ) (a * x.1, a * x.2) := by
    rw [partialZ_def, deriv_const_mul_field,
      deriv_comp_mul_left a (fun z ↦ partialZ ψ (a * x.1, z)) x.2, partialZ_def]; ring
  rw [laplacianFive_def, hr, hz, hrr, hzz, laplacianFive_def]; field_simp [ha]

/-- Leibniz product rule for the five-dimensional axisymmetric Laplacian:
$\Delta_5(f g) = (\Delta_5 f) g + f (\Delta_5 g) + 2 \nabla f \cdot \nabla g$. -/
theorem laplacianFive_mul {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacianFive (fun p ↦ f p * g p) x =
      laplacianFive f x * g x + f x * laplacianFive g x +
        2 * (partialRho f x * partialRho g x + partialZ f x * partialZ g x) := by
  rw [laplacianFive_def, partialRho_partialRho_mul hf hg, partialZ_partialZ_mul hf hg,
    partialRho_mul (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    laplacianFive_def, laplacianFive_def]; ring

/-- Azimuthal stream-function elliptic operator
$\mathcal{L}_{\mathrm{ax}} \psi_\theta = \partial_{rr} \psi_\theta + r^{-1} \partial_r \psi_\theta
- r^{-2} \psi_\theta + \partial_{zz} \psi_\theta$. -/
def axisymmetricStreamOp (ψθ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  partialRho (partialRho ψθ) x + partialRho ψθ x / x.1 - ψθ x / x.1 ^ 2 +
    partialZ (partialZ ψθ) x

theorem axisymmetricStreamOp_def (ψθ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    axisymmetricStreamOp ψθ x =
      partialRho (partialRho ψθ) x + partialRho ψθ x / x.1 - ψθ x / x.1 ^ 2 +
        partialZ (partialZ ψθ) x := by rfl

/-- Exact intertwining $\mathcal{L}_{\mathrm{ax}}(r \psi) = r \Delta_5 \psi$. -/
theorem axisymmetricStreamOp_mul_fst {ψ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hx : x.1 ≠ 0) (hψ : ContDiffAt ℝ 2 ψ x) :
    axisymmetricStreamOp (fun p ↦ p.1 * ψ p) x = x.1 * laplacianFive ψ x := by
  have hfst : ContDiffAt ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) x := contDiff_fst.contDiffAt
  have hr1 : partialRho (Prod.fst : ℝ × ℝ → ℝ) = fun _ ↦ 1 :=
    funext fun _ ↦ by simp [partialRho_def]
  have hz1 : partialZ (Prod.fst : ℝ × ℝ → ℝ) = fun _ ↦ 0 :=
    funext fun _ ↦ by simp [partialZ_def]
  rw [axisymmetricStreamOp_def, partialRho_partialRho_mul hfst hψ, partialZ_partialZ_mul hfst hψ,
    partialRho_mul (hfst.differentiableAt (by norm_num)) (hψ.differentiableAt (by norm_num)),
    hr1, hz1, laplacianFive_def]
  simp only [partialRho_def, partialZ_def, deriv_const]; field_simp [hx]; ring

/-- Exact intertwining $\Delta^*(r^2 \psi) = r^2 \Delta_5 \psi$ with the Grad–Shafranov
operator. -/
theorem gradShafranovOp_mul_fst_sq {ψ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hx : x.1 ≠ 0) (hψ : ContDiffAt ℝ 2 ψ x) :
    gradShafranovOp (fun p ↦ p.1 ^ 2 * ψ p) x = x.1 ^ 2 * laplacianFive ψ x := by
  have hsq : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ p.1 ^ 2) x := (contDiff_fst.pow 2).contDiffAt
  have hr_eq : partialRho (fun p : ℝ × ℝ ↦ p.1 ^ 2) = fun p ↦ 2 * p.1 := funext fun p ↦ by
    rw [partialRho_def, (hasDerivAt_pow 2 p.1).deriv]; simp [pow_one]
  have hz_eq : partialZ (fun p : ℝ × ℝ ↦ p.1 ^ 2) = fun _ ↦ 0 :=
    funext fun _ ↦ by simp [partialZ_def]
  have hrr_eq : partialRho (fun p : ℝ × ℝ ↦ 2 * p.1) x = 2 := by
    rw [partialRho_def]; exact (by simpa using ((hasDerivAt_id' x.1).const_mul (2 : ℝ)) :
      HasDerivAt (fun r : ℝ ↦ 2 * r) 2 x.1).deriv
  rw [gradShafranovOp_def, partialRho_partialRho_mul hsq hψ, partialZ_partialZ_mul hsq hψ,
    partialRho_mul (hsq.differentiableAt (by norm_num)) (hψ.differentiableAt (by norm_num)),
    hr_eq, hz_eq, hrr_eq, laplacianFive_def]
  simp only [partialZ_def, deriv_const]; field_simp [hx]; ring

/-- Azimuthal vorticity of a no-swirl poloidal flow with Stokes stream function $r^2 \psi$:
$\partial_z u_r - \partial_r u_z = -r \Delta_5 \psi$. -/
theorem noSwirlVorticity_of_relativeStream {ψ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hx : x.1 ≠ 0) (hψ : ContDiffAt ℝ 2 ψ x) :
    partialZ (poloidalURho (fun p ↦ p.1 ^ 2 * ψ p)) x -
      partialRho (poloidalUZ (fun p ↦ p.1 ^ 2 * ψ p)) x = -x.1 * laplacianFive ψ x := by
  have hsq : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 ^ 2) := contDiff_fst.pow 2
  have hr_eq (p : ℝ × ℝ) : partialRho (fun q : ℝ × ℝ ↦ q.1 ^ 2) p = 2 * p.1 := by
    rw [partialRho_def, (hasDerivAt_pow 2 p.1).deriv]; simp [pow_one]
  have hz_eq (p : ℝ × ℝ) : partialZ (fun q : ℝ × ℝ ↦ q.1 ^ 2) p = 0 := by simp [partialZ_def]
  have huR_ev : (fun z ↦ poloidalURho (fun p ↦ p.1 ^ 2 * ψ p) (x.1, z)) =ᶠ[𝓝 x.2]
      fun z ↦ -x.1 * partialZ ψ (x.1, z) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).tendsto.eventually
      (hψ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))] with z hz
    simp only [id_eq] at hz
    rw [poloidalURho_def, partialZ_mul (hsq.contDiffAt.differentiableAt (by norm_num))
      (hz.differentiableAt (by norm_num)), hz_eq]; field_simp [hx]; ring
  have huZ_ev : (fun r ↦ poloidalUZ (fun p ↦ p.1 ^ 2 * ψ p) (r, x.2)) =ᶠ[𝓝 x.1]
      fun r ↦ 2 * ψ (r, x.2) + r * partialRho ψ (r, x.2) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      (hψ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))), eventually_ne_nhds hx] with r hr hr0
    simp only [id_eq] at hr
    rw [poloidalUZ_def, partialRho_mul (hsq.contDiffAt.differentiableAt (by norm_num))
      (hr.differentiableAt (by norm_num)), hr_eq]; field_simp [hr0]
  have hd_uR : partialZ (poloidalURho (fun p ↦ p.1 ^ 2 * ψ p)) x =
      -x.1 * partialZ (partialZ ψ) x := by
    rw [partialZ_def, huR_ev.deriv_eq, deriv_const_mul_field, partialZ_def]
  have hd_uZ : partialRho (poloidalUZ (fun p ↦ p.1 ^ 2 * ψ p)) x =
      3 * partialRho ψ x + x.1 * partialRho (partialRho ψ) x := by
    rw [partialRho_def, huZ_ev.deriv_eq]
    have h1 := (hasDerivAt_partialRho_slice (hψ.differentiableAt (by norm_num))).const_mul (2 : ℝ)
    have h2 := (hasDerivAt_id' x.1).fun_mul (hasDerivAt_partialRho_slice
      ((contDiffAt_partialRho hψ (by norm_num)).differentiableAt one_ne_zero))
    rw [(h1.fun_add h2).deriv]; ring
  rw [hd_uR, hd_uZ, laplacianFive_def]; field_simp [hx]; ring

/-- Five-dimensional axisymmetric Laplacian in inner rescaled coordinates around $(r_0, z_0)$ at
scale $\varepsilon$:
$\Delta_{5, r_0, \varepsilon} \psi(y) = \partial_{y_1 y_1} \psi + \partial_{y_2 y_2} \psi +
\frac{3 \varepsilon}{r_0 + \varepsilon y_1} \partial_{y_1} \psi$. -/
def rescaledLaplacianFive (r₀ ε : ℝ) (ψ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  partialRho (partialRho ψ) y + partialZ (partialZ ψ) y +
    (3 * ε / (r₀ + ε * y.1)) * partialRho ψ y

theorem rescaledLaplacianFive_def (r₀ ε : ℝ) (ψ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    rescaledLaplacianFive r₀ ε ψ y =
      partialRho (partialRho ψ) y + partialZ (partialZ ψ) y +
        (3 * ε / (r₀ + ε * y.1)) * partialRho ψ y := by rfl

private lemma deriv_comp_sub_div (f : ℝ → ℝ) (a ε s : ℝ) :
    deriv (fun t ↦ f ((t - a) / ε)) s = ε⁻¹ * deriv f ((s - a) / ε) := by
  have h1 : (fun t ↦ f ((t - a) / ε)) = fun t ↦ (fun u ↦ f (ε⁻¹ * u)) (t - a) :=
    funext fun t ↦ by rw [div_eq_inv_mul]
  rw [h1, deriv_comp_sub_const (fun u ↦ f (ε⁻¹ * u)) a s,
    deriv_comp_mul_left ε⁻¹ f (s - a), div_eq_inv_mul, smul_eq_mul]

/-- Transformation of $\Delta_5$ under amplitude scaling $r_j^{-1}$ and inner coordinate change
$y = ((r - r_j)/\varepsilon_j, (z - z_j)/\varepsilon_j)$. -/
theorem laplacianFive_rescale_translate {rⱼ zⱼ εⱼ : ℝ} {ψ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hrⱼ : rⱼ ≠ 0) (hεⱼ : εⱼ ≠ 0) (hx : x.1 ≠ 0) :
    laplacianFive (fun p ↦ rⱼ⁻¹ * ψ ((p.1 - rⱼ) / εⱼ, (p.2 - zⱼ) / εⱼ)) x =
      (rⱼ * εⱼ ^ 2)⁻¹ *
        rescaledLaplacianFive rⱼ εⱼ ψ ((x.1 - rⱼ) / εⱼ, (x.2 - zⱼ) / εⱼ) := by
  have hr : partialRho (fun p ↦ rⱼ⁻¹ * ψ ((p.1 - rⱼ) / εⱼ, (p.2 - zⱼ) / εⱼ)) =
      fun p ↦ rⱼ⁻¹ * εⱼ⁻¹ * partialRho ψ ((p.1 - rⱼ) / εⱼ, (p.2 - zⱼ) / εⱼ) :=
    funext fun p ↦ by
      rw [partialRho_def, deriv_const_mul_field,
        deriv_comp_sub_div (fun u ↦ ψ (u, (p.2 - zⱼ) / εⱼ)) rⱼ εⱼ p.1, partialRho_def]; ring
  have hz : partialZ (fun p ↦ rⱼ⁻¹ * ψ ((p.1 - rⱼ) / εⱼ, (p.2 - zⱼ) / εⱼ)) =
      fun p ↦ rⱼ⁻¹ * εⱼ⁻¹ * partialZ ψ ((p.1 - rⱼ) / εⱼ, (p.2 - zⱼ) / εⱼ) :=
    funext fun p ↦ by
      rw [partialZ_def, deriv_const_mul_field,
        deriv_comp_sub_div (fun u ↦ ψ ((p.1 - rⱼ) / εⱼ, u)) zⱼ εⱼ p.2, partialZ_def]; ring
  have hrr : partialRho (partialRho (fun p ↦ rⱼ⁻¹ * ψ ((p.1 - rⱼ) / εⱼ, (p.2 - zⱼ) / εⱼ))) x =
      rⱼ⁻¹ * εⱼ⁻¹ ^ 2 * partialRho (partialRho ψ) ((x.1 - rⱼ) / εⱼ, (x.2 - zⱼ) / εⱼ) := by
    rw [hr, partialRho_def, deriv_const_mul_field,
      deriv_comp_sub_div (fun u ↦ partialRho ψ (u, (x.2 - zⱼ) / εⱼ)) rⱼ εⱼ x.1, partialRho_def]
    ring
  have hzz : partialZ (partialZ (fun p ↦ rⱼ⁻¹ * ψ ((p.1 - rⱼ) / εⱼ, (p.2 - zⱼ) / εⱼ))) x =
      rⱼ⁻¹ * εⱼ⁻¹ ^ 2 * partialZ (partialZ ψ) ((x.1 - rⱼ) / εⱼ, (x.2 - zⱼ) / εⱼ) := by
    rw [hz, partialZ_def, deriv_const_mul_field,
      deriv_comp_sub_div (fun u ↦ partialZ ψ ((x.1 - rⱼ) / εⱼ, u)) zⱼ εⱼ x.2, partialZ_def]; ring
  have hlin : rⱼ + εⱼ * ((x.1 - rⱼ) / εⱼ) = x.1 := by field_simp [hεⱼ]; ring
  rw [laplacianFive_def, hrr, hzz, hr, rescaledLaplacianFive_def]
  dsimp only; rw [hlin]; field_simp [hrⱼ, hεⱼ, hx]; ring

/-! ### 3. Five-dimensional Euclidean axisymmetric lifting -/

/-- Five-dimensional cylindrical radius
$r_5(Y) = \sqrt{Y_0^2 + Y_1^2 + Y_2^2 + Y_3^2}$ on `EuclideanSpace ℝ (Fin 5)`. -/
def cyl5Radius (Y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2)

theorem cyl5Radius_def (Y : EuclideanSpace ℝ (Fin 5)) :
    cyl5Radius Y = Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2) := by rfl

theorem cyl5Radius_nonneg (Y : EuclideanSpace ℝ (Fin 5)) : 0 ≤ cyl5Radius Y := Real.sqrt_nonneg _

theorem cyl5Radius_sq (Y : EuclideanSpace ℝ (Fin 5)) :
    cyl5Radius Y ^ 2 = Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2 := Real.sq_sqrt (by positivity)

/-- Five-dimensional axisymmetric meridional coordinates $(r_5(Y), Y_4) \in \mathbb{R}^2$. -/
def cyl5Coords (Y : EuclideanSpace ℝ (Fin 5)) : ℝ × ℝ := (cyl5Radius Y, Y 4)

theorem cyl5Coords_def : cyl5Coords = fun Y ↦ (cyl5Radius Y, Y 4) := by rfl

@[simp] theorem cyl5Coords_apply (Y : EuclideanSpace ℝ (Fin 5)) :
    cyl5Coords Y = (cyl5Radius Y, Y 4) := by rfl

/-- Axisymmetric lifting of a meridional function $f : \mathbb{R}^2 \to \mathbb{R}$ to
`EuclideanSpace ℝ (Fin 5)`. -/
def liftFiveDim (f : ℝ × ℝ → ℝ) (Y : EuclideanSpace ℝ (Fin 5)) : ℝ := f (cyl5Coords Y)

theorem liftFiveDim_def : liftFiveDim = fun f Y ↦ f (cyl5Coords Y) := by rfl

@[simp] theorem liftFiveDim_apply (f : ℝ × ℝ → ℝ) (Y : EuclideanSpace ℝ (Fin 5)) :
    liftFiveDim f Y = f (cyl5Coords Y) := by rfl

private def vec5Proj (i : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma vec5Proj_apply (i : Fin 5) (Y : EuclideanSpace ℝ (Fin 5)) : vec5Proj i Y = Y i := rfl

private def cyl5RadiusFDeriv (Y : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  (Y 0 / cyl5Radius Y) • vec5Proj 0 + (Y 1 / cyl5Radius Y) • vec5Proj 1 +
    (Y 2 / cyl5Radius Y) • vec5Proj 2 + (Y 3 / cyl5Radius Y) • vec5Proj 3

private lemma contDiffAt_cyl5Radius {Y : EuclideanSpace ℝ (Fin 5)} (hρ : cyl5Radius Y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) cyl5Radius Y := by
  have hpos : Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2 ≠ 0 := fun h0 ↦
    hρ (by rw [cyl5Radius_def, h0, Real.sqrt_zero])
  have hp (i : Fin 5) : ContDiff ℝ (⊤ : ℕ∞) (fun Z : EuclideanSpace ℝ (Fin 5) ↦ Z i) :=
    (vec5Proj i).contDiff
  exact (Real.contDiffAt_sqrt hpos).comp Y
    (((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)).add ((hp 3).pow 2)).contDiffAt

private lemma contDiffAt_cyl5Coords {Y : EuclideanSpace ℝ (Fin 5)} (hρ : cyl5Radius Y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) cyl5Coords Y :=
  (contDiffAt_cyl5Radius hρ).prodMk (vec5Proj 4).contDiff.contDiffAt

private lemma hasFDerivAt_cyl5Radius {Y : EuclideanSpace ℝ (Fin 5)} (hρ : cyl5Radius Y ≠ 0) :
    HasFDerivAt cyl5Radius (cyl5RadiusFDeriv Y) Y := by
  have hpos : Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2 ≠ 0 := by
    linarith [cyl5Radius_sq Y, sq_pos_of_pos ((cyl5Radius_nonneg Y).lt_of_ne' hρ)]
  have hsq (i : Fin 5) : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 5) ↦ Z i ^ 2)
      ((2 * Y i) • vec5Proj i) Y := by
    have hp : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 5) ↦ Z i) (vec5Proj i) Y :=
      (vec5Proj i).hasFDerivAt
    simpa [Function.comp_def, pow_one, mul_comm] using
      (hasDerivAt_pow 2 (Y i)).comp_hasFDerivAt Y hp
  have hsum := (((hsq 0).add (hsq 1)).add (hsq 2)).add (hsq 3)
  refine ((Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt Y hsum).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp [cyl5RadiusFDeriv, vec5Proj_apply, cyl5Radius_def]
  field_simp [show Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2) ≠ 0 from hρ]

private lemma cyl5RadiusFDeriv_basis {Y : EuclideanSpace ℝ (Fin 5)} (i : Fin 5) :
    cyl5RadiusFDeriv Y (EuclideanSpace.basisFun (Fin 5) ℝ i) =
      if i = 4 then 0 else Y i / cyl5Radius Y := by
  fin_cases i <;> simp [cyl5RadiusFDeriv, vec5Proj_apply, EuclideanSpace.basisFun_apply]

private lemma fderiv_liftFiveDim_apply {f : ℝ × ℝ → ℝ} {Z : EuclideanSpace ℝ (Fin 5)}
    (hρ : cyl5Radius Z ≠ 0) (hf : DifferentiableAt ℝ f (cyl5Coords Z)) (i : Fin 5) :
    fderiv ℝ (liftFiveDim f) Z (EuclideanSpace.basisFun (Fin 5) ℝ i) =
      if i = 4 then partialZ f (cyl5Coords Z)
      else partialRho f (cyl5Coords Z) * (Z i / cyl5Radius Z) := by
  have hcyl : HasFDerivAt cyl5Coords ((cyl5RadiusFDeriv Z).prod (vec5Proj 4)) Z :=
    (hasFDerivAt_cyl5Radius hρ).prodMk (vec5Proj 4).hasFDerivAt
  have hfd : HasFDerivAt (liftFiveDim f)
      ((fderiv ℝ f (cyl5Coords Z)).comp ((cyl5RadiusFDeriv Z).prod (vec5Proj 4))) Z := by
    rw [liftFiveDim_def]; exact hf.hasFDerivAt.comp Z hcyl
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    cyl5RadiusFDeriv_basis, vec5Proj_apply]
  have hlin (u w : ℝ) : fderiv ℝ f (cyl5Coords Z) (u, w) =
      u * partialRho f (cyl5Coords Z) + w * partialZ f (cyl5Coords Z) := by
    rw [show (u, w) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← partialRho_eq_fderiv hf, ← partialZ_eq_fderiv hf]
  rw [hlin]; fin_cases i <;> simp [EuclideanSpace.basisFun_apply, mul_comm]

private lemma fderiv_liftFiveDim_radial {f : ℝ × ℝ → ℝ} {Y : EuclideanSpace ℝ (Fin 5)}
    (hρ : cyl5Radius Y ≠ 0) (hf : ContDiffAt ℝ 2 f (cyl5Coords Y)) {i : Fin 5} (hi : i ≠ 4) :
    fderiv ℝ (fun Z ↦ fderiv ℝ (liftFiveDim f) Z (EuclideanSpace.basisFun (Fin 5) ℝ i)) Y
      (EuclideanSpace.basisFun (Fin 5) ℝ i) =
      partialRho (partialRho f) (cyl5Coords Y) * (Y i / cyl5Radius Y) ^ 2 +
        partialRho f (cyl5Coords Y) * (cyl5Radius Y ^ 2 - Y i ^ 2) / cyl5Radius Y ^ 3 := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have hnhds : ∀ᶠ Z in 𝓝 Y, cyl5Radius Z ≠ 0 ∧ ContDiffAt ℝ 2 f (cyl5Coords Z) :=
    ((contDiffAt_cyl5Radius hρ).continuousAt.eventually_ne hρ).and
      ((contDiffAt_cyl5Coords hρ).continuousAt.eventually
        (hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))))
  have hev : (fun Z ↦ fderiv ℝ (liftFiveDim f) Z (b i)) =ᶠ[𝓝 Y]
      fun Z ↦ partialRho f (cyl5Coords Z) * (Z i * (cyl5Radius Z)⁻¹) :=
    hnhds.mono fun Z ⟨hZρ, hZf⟩ ↦ by
      dsimp only [b]
      rw [fderiv_liftFiveDim_apply hZρ (hZf.differentiableAt (by norm_num)) i,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi, div_eq_mul_inv]
  have hfr_diff := (contDiffAt_partialRho hf (by norm_num)).differentiableAt one_ne_zero
  have hcyl : HasFDerivAt cyl5Coords ((cyl5RadiusFDeriv Y).prod (vec5Proj 4)) Y :=
    (hasFDerivAt_cyl5Radius hρ).prodMk (vec5Proj 4).hasFDerivAt
  have h1 := hfr_diff.hasFDerivAt.comp Y hcyl
  have h2 := (vec5Proj i).hasFDerivAt.fun_mul
    ((hasDerivAt_inv hρ).comp_hasFDerivAt Y (hasFDerivAt_cyl5Radius hρ))
  rw [((h1.fun_mul h2).congr_of_eventuallyEq hev).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    vec5Proj_apply, cyl5RadiusFDeriv_basis, ite_eq_right_iff.mpr fun h ↦ absurd h hi, smul_eq_mul,
    Function.comp_apply]
  have hbii : b i i = 1 := by simp [b, EuclideanSpace.basisFun_apply]
  have hbi4 : b i 4 = 0 := by simp [b, EuclideanSpace.basisFun_apply, hi.symm]
  rw [hbii, hbi4]
  have hlin : fderiv ℝ (partialRho f) (cyl5Coords Y) (Y i / cyl5Radius Y, 0) =
      (Y i / cyl5Radius Y) * partialRho (partialRho f) (cyl5Coords Y) := by
    rw [show (Y i / cyl5Radius Y, (0 : ℝ)) = (Y i / cyl5Radius Y) • ((1 : ℝ), (0 : ℝ)) by
      ext <;> simp, map_smul, smul_eq_mul, ← partialRho_eq_fderiv hfr_diff]
  rw [hlin]; field_simp [hρ]; ring

private lemma fderiv_liftFiveDim_axial {f : ℝ × ℝ → ℝ} {Y : EuclideanSpace ℝ (Fin 5)}
    (hρ : cyl5Radius Y ≠ 0) (hf : ContDiffAt ℝ 2 f (cyl5Coords Y)) :
    fderiv ℝ (fun Z ↦ fderiv ℝ (liftFiveDim f) Z (EuclideanSpace.basisFun (Fin 5) ℝ 4)) Y
      (EuclideanSpace.basisFun (Fin 5) ℝ 4) = partialZ (partialZ f) (cyl5Coords Y) := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have hnhds : ∀ᶠ Z in 𝓝 Y, cyl5Radius Z ≠ 0 ∧ ContDiffAt ℝ 2 f (cyl5Coords Z) :=
    ((contDiffAt_cyl5Radius hρ).continuousAt.eventually_ne hρ).and
      ((contDiffAt_cyl5Coords hρ).continuousAt.eventually
        (hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))))
  have hev : (fun Z ↦ fderiv ℝ (liftFiveDim f) Z (b 4)) =ᶠ[𝓝 Y]
      fun Z ↦ partialZ f (cyl5Coords Z) :=
    hnhds.mono fun Z ⟨hZρ, hZf⟩ ↦ by
      dsimp only [b]
      rw [fderiv_liftFiveDim_apply hZρ (hZf.differentiableAt (by norm_num)) 4]; simp
  have hfz_diff := (contDiffAt_partialZ hf (by norm_num)).differentiableAt one_ne_zero
  have hcyl : HasFDerivAt cyl5Coords ((cyl5RadiusFDeriv Y).prod (vec5Proj 4)) Y :=
    (hasFDerivAt_cyl5Radius hρ).prodMk (vec5Proj 4).hasFDerivAt
  rw [((hfz_diff.hasFDerivAt.comp Y hcyl).congr_of_eventuallyEq hev).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, vec5Proj_apply,
    cyl5RadiusFDeriv_basis, ↓reduceIte]
  have hb44 : b 4 4 = 1 := by simp [b, EuclideanSpace.basisFun_apply]
  rw [hb44, ← partialZ_eq_fderiv hfz_diff]

/-- **5D Euclidean Laplacian bridge**: off the symmetry axis (`cyl5Radius Y ≠ 0`), if $f$ is $C^2$
at `cyl5Coords Y`, then the 5D Euclidean Laplacian of `liftFiveDim f` equals
`laplacianFive f (cyl5Coords Y)`. -/
theorem laplacian_liftFiveDim {f : ℝ × ℝ → ℝ} {Y : EuclideanSpace ℝ (Fin 5)}
    (hρ : cyl5Radius Y ≠ 0) (hf : ContDiffAt ℝ 2 f (cyl5Coords Y)) :
    Δ (liftFiveDim f) Y = laplacianFive f (cyl5Coords Y) := by
  have hf_fd : DifferentiableAt ℝ (fderiv ℝ (liftFiveDim f)) Y := by
    rw [liftFiveDim_def]
    exact ((hf.comp Y ((contDiffAt_cyl5Coords hρ).of_le (by simp))).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf_fd, Fin.sum_univ_five,
    fderiv_liftFiveDim_radial hρ hf (by decide), fderiv_liftFiveDim_radial hρ hf (by decide),
    fderiv_liftFiveDim_radial hρ hf (by decide), fderiv_liftFiveDim_radial hρ hf (by decide),
    fderiv_liftFiveDim_axial hρ hf, laplacianFive_def, cyl5Coords_apply]
  field_simp [hρ]
  linear_combination
    (partialRho (partialRho f) (cyl5Radius Y, Y 4) * cyl5Radius Y -
      partialRho f (cyl5Radius Y, Y 4)) * (-cyl5Radius_sq Y)

/-! ### 4. Axisymmetric relative-vorticity Euler PDE systems -/

/-- Travelling vortex-ring advection operator
$\nabla^\perp(r^2 (\Psi - \alpha |\log \varepsilon|)) \cdot \nabla W$. -/
def travellingEulerOp (α ε : ℝ) (W Ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  perpGradDot (fun p ↦ p.1 ^ 2 * (Ψ p - α * |Real.log ε|)) W x

theorem travellingEulerOp_def (α ε : ℝ) (W Ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    travellingEulerOp α ε W Ψ x =
      perpGradDot (fun p ↦ p.1 ^ 2 * (Ψ p - α * |Real.log ε|)) W x := by rfl

/-- Translating rescaled axisymmetric relative-vorticity transport operator
$|\log \varepsilon|\, r\, \partial_\tau W +
\nabla^\perp(r^2 (\Psi - \alpha_0 |\log \varepsilon|)) \cdot \nabla W$. -/
def eulerTransportOp (α₀ ε : ℝ) (W Ψ : ℝ × ℝ → ℝ → ℝ) (x : ℝ × ℝ) (t : ℝ) : ℝ :=
  |Real.log ε| * x.1 * deriv (fun s ↦ W x s) t +
    perpGradDot (fun p ↦ p.1 ^ 2 * (Ψ p t - α₀ * |Real.log ε|)) (fun p ↦ W p t) x

theorem eulerTransportOp_def (α₀ ε : ℝ) (W Ψ : ℝ × ℝ → ℝ → ℝ) (x : ℝ × ℝ) (t : ℝ) :
    eulerTransportOp α₀ ε W Ψ x t =
      |Real.log ε| * x.1 * deriv (fun s ↦ W x s) t +
        perpGradDot (fun p ↦ p.1 ^ 2 * (Ψ p t - α₀ * |Real.log ε|)) (fun p ↦ W p t) x := by rfl

/-- Elliptic Biot–Savart residual $\Delta_5 \Psi + W$. -/
def eulerEllipticOp (W Ψ : ℝ × ℝ → ℝ → ℝ) (x : ℝ × ℝ) (t : ℝ) : ℝ :=
  laplacianFive (fun p ↦ Ψ p t) x + W x t

theorem eulerEllipticOp_def (W Ψ : ℝ × ℝ → ℝ → ℝ) (x : ℝ × ℝ) (t : ℝ) :
    eulerEllipticOp W Ψ x t = laplacianFive (fun p ↦ Ψ p t) x + W x t := by rfl

/-- Classical solution of the axisymmetric no-swirl relative-vorticity Euler system
$r \partial_t \omega + \nabla^\perp(r^2 \psi) \cdot \nabla \omega = 0$, $-\Delta_5 \psi = \omega$
on `meridionalHalfPlane ×ˢ I`. -/
def IsAxisymmetricRelativeEulerOn (I : Set ℝ) (ω ψ : ℝ × ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ ω x t) meridionalHalfPlane) ∧
  (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ ψ x t) meridionalHalfPlane) ∧
  (∀ x ∈ meridionalHalfPlane, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ ω x s) t) ∧
  (∀ x ∈ meridionalHalfPlane, ∀ t ∈ I, x.1 * deriv (fun s ↦ ω x s) t +
    perpGradDot (fun p ↦ p.1 ^ 2 * ψ p t) (fun p ↦ ω p t) x = 0) ∧
  (∀ x ∈ meridionalHalfPlane, ∀ t ∈ I, -laplacianFive (fun p ↦ ψ p t) x = ω x t)

theorem isAxisymmetricRelativeEulerOn_def (I : Set ℝ) (ω ψ : ℝ × ℝ → ℝ → ℝ) :
    IsAxisymmetricRelativeEulerOn I ω ψ ↔
      (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ ω x t) meridionalHalfPlane) ∧
      (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ ψ x t) meridionalHalfPlane) ∧
      (∀ x ∈ meridionalHalfPlane, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ ω x s) t) ∧
      (∀ x ∈ meridionalHalfPlane, ∀ t ∈ I, x.1 * deriv (fun s ↦ ω x s) t +
        perpGradDot (fun p ↦ p.1 ^ 2 * ψ p t) (fun p ↦ ω p t) x = 0) ∧
      (∀ x ∈ meridionalHalfPlane, ∀ t ∈ I, -laplacianFive (fun p ↦ ψ p t) x = ω x t) := by rfl

@[simp] theorem isAxisymmetricRelativeEulerOn_iff (I : Set ℝ) (ω ψ : ℝ × ℝ → ℝ → ℝ) :
    IsAxisymmetricRelativeEulerOn I ω ψ ↔
      (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ ω x t) meridionalHalfPlane) ∧
      (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ ψ x t) meridionalHalfPlane) ∧
      (∀ x ∈ meridionalHalfPlane, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ ω x s) t) ∧
      (∀ x ∈ meridionalHalfPlane, ∀ t ∈ I, x.1 * deriv (fun s ↦ ω x s) t +
        perpGradDot (fun p ↦ p.1 ^ 2 * ψ p t) (fun p ↦ ω p t) x = 0) ∧
      (∀ x ∈ meridionalHalfPlane, ∀ t ∈ I, -laplacianFive (fun p ↦ ψ p t) x = ω x t) := by rfl

/-- Classical travelling vortex-ring profile with axial speed $c$ on `meridionalHalfPlane`:
$\nabla^\perp(r^2 (\Psi_0 - c / 2)) \cdot \nabla W_0 = 0$ and $-\Delta_5 \Psi_0 = W_0$. -/
def IsTravellingVortexRingOn (c : ℝ) (W₀ Ψ₀ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 W₀ meridionalHalfPlane ∧ ContDiffOn ℝ 2 Ψ₀ meridionalHalfPlane ∧
  (∀ x ∈ meridionalHalfPlane, perpGradDot (fun p ↦ p.1 ^ 2 * (Ψ₀ p - c / 2)) W₀ x = 0) ∧
  (∀ x ∈ meridionalHalfPlane, -laplacianFive Ψ₀ x = W₀ x)

theorem isTravellingVortexRingOn_def (c : ℝ) (W₀ Ψ₀ : ℝ × ℝ → ℝ) :
    IsTravellingVortexRingOn c W₀ Ψ₀ ↔
      ContDiffOn ℝ 2 W₀ meridionalHalfPlane ∧ ContDiffOn ℝ 2 Ψ₀ meridionalHalfPlane ∧
      (∀ x ∈ meridionalHalfPlane, perpGradDot (fun p ↦ p.1 ^ 2 * (Ψ₀ p - c / 2)) W₀ x = 0) ∧
      (∀ x ∈ meridionalHalfPlane, -laplacianFive Ψ₀ x = W₀ x) := by rfl

@[simp] theorem isTravellingVortexRingOn_iff (c : ℝ) (W₀ Ψ₀ : ℝ × ℝ → ℝ) :
    IsTravellingVortexRingOn c W₀ Ψ₀ ↔
      ContDiffOn ℝ 2 W₀ meridionalHalfPlane ∧ ContDiffOn ℝ 2 Ψ₀ meridionalHalfPlane ∧
      (∀ x ∈ meridionalHalfPlane, perpGradDot (fun p ↦ p.1 ^ 2 * (Ψ₀ p - c / 2)) W₀ x = 0) ∧
      (∀ x ∈ meridionalHalfPlane, -laplacianFive Ψ₀ x = W₀ x) := by rfl

/-- Classical solution of the translating rescaled axisymmetric Euler system on
`meridionalHalfPlane ×ˢ I`. -/
def IsTranslatingAxisymmetricEulerOn (r₀ ε : ℝ) (I : Set ℝ) (W Ψ : ℝ × ℝ → ℝ → ℝ) : Prop :=
  (∀ τ ∈ I, ContDiffOn ℝ 2 (fun x ↦ W x τ) meridionalHalfPlane) ∧
  (∀ τ ∈ I, ContDiffOn ℝ 2 (fun x ↦ Ψ x τ) meridionalHalfPlane) ∧
  (∀ x ∈ meridionalHalfPlane, ∀ τ ∈ I, DifferentiableAt ℝ (fun s ↦ W x s) τ) ∧
  (∀ x ∈ meridionalHalfPlane, ∀ τ ∈ I, eulerTransportOp r₀⁻¹ ε W Ψ x τ = 0) ∧
  (∀ x ∈ meridionalHalfPlane, ∀ τ ∈ I, eulerEllipticOp W Ψ x τ = 0)

theorem isTranslatingAxisymmetricEulerOn_def (r₀ ε : ℝ) (I : Set ℝ) (W Ψ : ℝ × ℝ → ℝ → ℝ) :
    IsTranslatingAxisymmetricEulerOn r₀ ε I W Ψ ↔
      (∀ τ ∈ I, ContDiffOn ℝ 2 (fun x ↦ W x τ) meridionalHalfPlane) ∧
      (∀ τ ∈ I, ContDiffOn ℝ 2 (fun x ↦ Ψ x τ) meridionalHalfPlane) ∧
      (∀ x ∈ meridionalHalfPlane, ∀ τ ∈ I, DifferentiableAt ℝ (fun s ↦ W x s) τ) ∧
      (∀ x ∈ meridionalHalfPlane, ∀ τ ∈ I, eulerTransportOp r₀⁻¹ ε W Ψ x τ = 0) ∧
      (∀ x ∈ meridionalHalfPlane, ∀ τ ∈ I, eulerEllipticOp W Ψ x τ = 0) := by rfl

@[simp] theorem isTranslatingAxisymmetricEulerOn_iff (r₀ ε : ℝ) (I : Set ℝ) (W Ψ : ℝ × ℝ → ℝ → ℝ) :
    IsTranslatingAxisymmetricEulerOn r₀ ε I W Ψ ↔
      (∀ τ ∈ I, ContDiffOn ℝ 2 (fun x ↦ W x τ) meridionalHalfPlane) ∧
      (∀ τ ∈ I, ContDiffOn ℝ 2 (fun x ↦ Ψ x τ) meridionalHalfPlane) ∧
      (∀ x ∈ meridionalHalfPlane, ∀ τ ∈ I, DifferentiableAt ℝ (fun s ↦ W x s) τ) ∧
      (∀ x ∈ meridionalHalfPlane, ∀ τ ∈ I, eulerTransportOp r₀⁻¹ ε W Ψ x τ = 0) ∧
      (∀ x ∈ meridionalHalfPlane, ∀ τ ∈ I, eulerEllipticOp W Ψ x τ = 0) := by rfl

private lemma perpGradDot_translateZ (f g : ℝ × ℝ → ℝ) (a : ℝ) (x : ℝ × ℝ) :
    perpGradDot (fun p ↦ f (p.1, p.2 - a)) (fun p ↦ g (p.1, p.2 - a)) x =
      perpGradDot f g (x.1, x.2 - a) := by
  have hzf : partialZ (fun p ↦ f (p.1, p.2 - a)) x = partialZ f (x.1, x.2 - a) :=
    deriv_comp_sub_const (fun z ↦ f (x.1, z)) a x.2
  have hzg : partialZ (fun p ↦ g (p.1, p.2 - a)) x = partialZ g (x.1, x.2 - a) :=
    deriv_comp_sub_const (fun z ↦ g (x.1, z)) a x.2
  rw [perpGradDot_apply, perpGradDot_apply, hzf, hzg]; rfl

private lemma perpGradDot_sub_const_mul_fst_sq {Ψ W : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {α : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ x) :
    perpGradDot (fun p ↦ p.1 ^ 2 * (Ψ p - α)) W x =
      perpGradDot (fun p ↦ p.1 ^ 2 * Ψ p) W x - 2 * α * x.1 * partialZ W x := by
  have hr1 : partialRho (fun p ↦ p.1 ^ 2 * (Ψ p - α)) x =
      2 * x.1 * (Ψ x - α) + x.1 ^ 2 * partialRho Ψ x :=
    (by simpa [pow_one] using ((hasDerivAt_pow 2 x.1).fun_mul
      ((hasDerivAt_partialRho_slice hΨ).sub_const α)) :
        HasDerivAt (fun r ↦ r ^ 2 * (Ψ (r, x.2) - α)) _ x.1).deriv
  have hr2 : partialRho (fun p ↦ p.1 ^ 2 * Ψ p) x = 2 * x.1 * Ψ x + x.1 ^ 2 * partialRho Ψ x :=
    (by simpa [pow_one] using ((hasDerivAt_pow 2 x.1).fun_mul (hasDerivAt_partialRho_slice hΨ)) :
      HasDerivAt (fun r ↦ r ^ 2 * Ψ (r, x.2)) _ x.1).deriv
  have hz1 : partialZ (fun p ↦ p.1 ^ 2 * (Ψ p - α)) x = x.1 ^ 2 * partialZ Ψ x :=
    (((hasDerivAt_partialZ_slice hΨ).sub_const α).const_mul (x.1 ^ 2)).deriv
  have hz2 : partialZ (fun p ↦ p.1 ^ 2 * Ψ p) x = x.1 ^ 2 * partialZ Ψ x :=
    ((hasDerivAt_partialZ_slice hΨ).const_mul (x.1 ^ 2)).deriv
  rw [perpGradDot_apply, perpGradDot_apply, hr1, hr2, hz1, hz2]; ring

/-- Every travelling vortex-ring profile $(W_0, \Psi_0)$ of speed $c$ yields a global classical
solution of the axisymmetric relative-vorticity Euler system via axial translation
$(r, z) \mapsto (r, z - c t)$. -/
theorem isAxisymmetricRelativeEulerOn_of_travellingVortexRing {c : ℝ} {W₀ Ψ₀ : ℝ × ℝ → ℝ}
    (h : IsTravellingVortexRingOn c W₀ Ψ₀) :
    IsAxisymmetricRelativeEulerOn Set.univ
      (fun p t ↦ W₀ (p.1, p.2 - c * t)) (fun p t ↦ Ψ₀ (p.1, p.2 - c * t)) := by
  rcases h with ⟨hW₀, hΨ₀, htr, hell⟩
  have hshift (t : ℝ) : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, p.2 - c * t)) meridionalHalfPlane :=
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
  refine ⟨fun t _ ↦ hW₀.comp (hshift t) fun _ hp ↦ hp,
    fun t _ ↦ hΨ₀.comp (hshift t) fun _ hp ↦ hp, ?_, ?_, ?_⟩
  · intro x hx t _
    have hpt : (x.1, x.2 - c * t) ∈ meridionalHalfPlane := hx
    have hdiff := (hW₀.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hpt)).differentiableAt
      (by norm_num)
    have hlin : HasDerivAt (fun s ↦ x.2 - c * s) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x.2
    exact ((hasDerivAt_partialZ_slice hdiff).comp t hlin).differentiableAt
  · intro x hx t _
    let pt : ℝ × ℝ := (x.1, x.2 - c * t)
    have hpt : pt ∈ meridionalHalfPlane := hx
    have hWdiff := (hW₀.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hpt)).differentiableAt
      (by norm_num)
    have hΨdiff := (hΨ₀.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hpt)).differentiableAt
      (by norm_num)
    have hlin : HasDerivAt (fun s ↦ x.2 - c * s) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x.2
    have hdt : deriv (fun s ↦ W₀ (x.1, x.2 - c * s)) t = partialZ W₀ pt * (-c) := by
      simpa [Function.comp_def] using ((hasDerivAt_partialZ_slice hWdiff).comp t hlin).deriv
    have htr_pt := htr pt hpt
    rw [perpGradDot_sub_const_mul_fst_sq hΨdiff] at htr_pt
    have hpg := perpGradDot_translateZ (fun p ↦ p.1 ^ 2 * Ψ₀ p) W₀ (c * t) x
    rw [hdt, hpg]; linarith
  · intro x hx t _
    dsimp only; rw [laplacianFive_translateZ]; exact hell (x.1, x.2 - c * t) hx

/-- Any $C^2$ solution of $-\Delta_5 \Psi_0 = f(r^2(\Psi_0 - c / 2))$ on `meridionalHalfPlane`
yields a travelling vortex-ring profile of speed $c$. -/
theorem isTravellingVortexRingOn_of_semilinear {c : ℝ} {Ψ₀ : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hΨ₀ : ContDiffOn ℝ 2 Ψ₀ meridionalHalfPlane) (hf : ContDiff ℝ 2 f)
    (heq : ∀ x ∈ meridionalHalfPlane, -laplacianFive Ψ₀ x = f (x.1 ^ 2 * (Ψ₀ x - c / 2))) :
    IsTravellingVortexRingOn c (fun x ↦ f (x.1 ^ 2 * (Ψ₀ x - c / 2))) Ψ₀ := by
  have hg : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.1 ^ 2 * (Ψ₀ p - c / 2)) meridionalHalfPlane :=
    ((contDiff_fst.pow 2).contDiffOn).mul (hΨ₀.sub contDiffOn_const)
  refine ⟨hf.comp_contDiffOn hg, hΨ₀, fun x hx ↦ ?_, heq⟩
  exact perpGradDot_comp_right
    ((hg.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hx)).differentiableAt (by norm_num))
    (hf.contDiffAt.differentiableAt (by norm_num))

/-- Every classical solution of the translating rescaled axisymmetric Euler system yields a
classical solution of the axisymmetric relative-vorticity Euler system via the coordinate change
$(r, z, t) \mapsto (r, z - 2 r_0^{-1} |\log \varepsilon| t, |\log \varepsilon| t)$. -/
theorem isAxisymmetricRelativeEulerOn_of_translating {r₀ ε : ℝ} {I : Set ℝ}
    {W Ψ : ℝ × ℝ → ℝ → ℝ}
    (h : IsTranslatingAxisymmetricEulerOn r₀ ε I W Ψ)
    (hW_diff : ∀ x ∈ meridionalHalfPlane, ∀ τ ∈ I,
      DifferentiableAt ℝ (Function.uncurry W) (x, τ)) :
    IsAxisymmetricRelativeEulerOn {t | |Real.log ε| * t ∈ I}
      (fun p t ↦ W (p.1, p.2 - 2 * r₀⁻¹ * |Real.log ε| * t) (|Real.log ε| * t))
      (fun p t ↦ Ψ (p.1, p.2 - 2 * r₀⁻¹ * |Real.log ε| * t) (|Real.log ε| * t)) := by
  rcases h with ⟨hW, hΨ, _, htr, hell⟩
  let L : ℝ := |Real.log ε|
  let v : ℝ := 2 * r₀⁻¹ * L
  have hshift (t : ℝ) : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, p.2 - v * t)) meridionalHalfPlane :=
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
  have hγ (x : ℝ × ℝ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ ((x.1, x.2 - v * s), L * s)) (((0, -v), L)) t := by
    have hz : HasDerivAt (fun s : ℝ ↦ x.2 - v * s) (-v) t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_sub x.2
    have hτ : HasDerivAt (fun s : ℝ ↦ L * s) L t := by simpa using (hasDerivAt_id t).const_mul L
    exact ((hasDerivAt_const t x.1).prodMk hz).prodMk hτ
  refine ⟨fun t ht ↦ (hW (L * t) ht).comp (hshift t) fun _ hp ↦ hp,
    fun t ht ↦ (hΨ (L * t) ht).comp (hshift t) fun _ hp ↦ hp, ?_, ?_, ?_⟩
  · intro x hx t ht
    exact ((hW_diff (x.1, x.2 - v * t) hx (L * t) ht).hasFDerivAt.comp_hasDerivAt t
      (hγ x t)).differentiableAt
  · intro x hx t ht
    let pt : ℝ × ℝ := (x.1, x.2 - v * t)
    have hpt : pt ∈ meridionalHalfPlane := hx
    have hfd := (hW_diff pt hpt (L * t) ht).hasFDerivAt
    have h1z : HasDerivAt (fun z : ℝ ↦ ((pt.1, z), L * t)) (((0, 1), 0)) pt.2 :=
      ((hasDerivAt_const pt.2 pt.1).prodMk (hasDerivAt_id pt.2)).prodMk (hasDerivAt_const pt.2 _)
    have hdz : fderiv ℝ (Function.uncurry W) (pt, L * t) ((0, 1), 0) =
        partialZ (fun p ↦ W p (L * t)) pt := (hfd.comp_hasDerivAt pt.2 h1z).deriv.symm
    have h1τ : HasDerivAt (fun s : ℝ ↦ (pt, s)) (((0, 0), 1)) (L * t) :=
      (hasDerivAt_const (L * t) pt).prodMk (hasDerivAt_id (L * t))
    have hdτ : fderiv ℝ (Function.uncurry W) (pt, L * t) ((0, 0), 1) =
        deriv (fun s ↦ W pt s) (L * t) := (hfd.comp_hasDerivAt (L * t) h1τ).deriv.symm
    have hdt : deriv (fun s ↦ W (x.1, x.2 - v * s) (L * s)) t =
        -v * partialZ (fun p ↦ W p (L * t)) pt + L * deriv (fun s ↦ W pt s) (L * t) := by
      have hcomp := (hfd.comp_hasDerivAt t (hγ x t)).deriv
      change deriv (fun s ↦ W (x.1, x.2 - v * s) (L * s)) t = _ at hcomp
      rw [hcomp, show (((0 : ℝ), -v), L) = (-v) • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) +
          L • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hdz, hdτ]
    have hΨdiff := ((hΨ (L * t) ht).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hpt)).differentiableAt (by norm_num)
    have htr_pt := htr pt hpt (L * t) ht
    rw [eulerTransportOp_def, perpGradDot_sub_const_mul_fst_sq hΨdiff] at htr_pt
    have hpg := perpGradDot_translateZ (fun p ↦ p.1 ^ 2 * Ψ p (L * t))
      (fun p ↦ W p (L * t)) (v * t) x
    dsimp only; rw [hdt, hpg]; dsimp only [pt, v, L] at htr_pt ⊢; linarith
  · intro x hx t ht
    dsimp only; rw [laplacianFive_translateZ (fun p ↦ Ψ p (L * t)) (v * t) x]
    have h0 := hell (x.1, x.2 - v * t) hx (L * t) ht
    rw [eulerEllipticOp_def] at h0; linarith

/-! ### 5. Nontrivial non-vacuity witnesses -/

/-- Zero profile witness for `IsTravellingVortexRingOn`. -/
theorem isTravellingVortexRingOn_zero (c : ℝ) :
    IsTravellingVortexRingOn c (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨contDiffOn_const, contDiffOn_const, fun _ _ ↦ perpGradDot_const_right _ 0 _,
    fun x _ ↦ by simp [laplacianFive_const]⟩

/-- Nontrivial constant-vorticity quadratic witness for `IsTravellingVortexRingOn`:
$\Psi_0(r, z) = -z^2 / 2$, $W_0(r, z) = 1$ solves $-\Delta_5 \Psi_0 = 1$ for every speed $c$. -/
theorem isTravellingVortexRingOn_quadratic (c : ℝ) :
    IsTravellingVortexRingOn c (fun _ ↦ 1) (fun p ↦ -p.2 ^ 2 / 2) := by
  have hΨ₀ : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ -p.2 ^ 2 / 2) meridionalHalfPlane :=
    (((contDiff_snd.pow 2).neg).div_const 2).contDiffOn
  refine ⟨contDiffOn_const, hΨ₀, fun x _ ↦ perpGradDot_const_right _ 1 x, fun x _ ↦ ?_⟩
  have hr : partialRho (fun p : ℝ × ℝ ↦ -p.2 ^ 2 / 2) = fun _ ↦ 0 :=
    funext fun _ ↦ by simp [partialRho_def]
  have hz : partialZ (fun p : ℝ × ℝ ↦ -p.2 ^ 2 / 2) = fun p ↦ -p.2 := funext fun p ↦ by
    rw [partialZ_def]
    exact (by convert ((hasDerivAt_pow 2 p.2).neg.div_const (2 : ℝ)) using 1; ring :
      HasDerivAt (fun z : ℝ ↦ -z ^ 2 / 2) (-p.2) p.2).deriv
  have hzz : partialZ (fun p : ℝ × ℝ ↦ -p.2) x = -1 := by
    rw [partialZ_def]; exact (hasDerivAt_id x.2).neg.deriv
  rw [laplacianFive_def, hr, hz, hzz]; simp [partialRho_def]

/-- Nontrivial non-zero relative-vorticity witness for `IsAxisymmetricRelativeEulerOn` obtained
from the quadratic travelling profile $\Psi_0(r, z) = -z^2 / 2$, $W_0 = 1$. -/
theorem isAxisymmetricRelativeEulerOn_quadratic (c : ℝ) :
    IsAxisymmetricRelativeEulerOn Set.univ
      (fun _ _ ↦ 1) (fun p t ↦ -(p.2 - c * t) ^ 2 / 2) :=
  isAxisymmetricRelativeEulerOn_of_travellingVortexRing (isTravellingVortexRingOn_quadratic c)

end VortexRing

end
end
