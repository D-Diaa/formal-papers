module

public import PaperLib.Analysis.Calculus.ContravariantTensorLie
public import PaperLib.Analysis.PDE.RelaxedMagnetohydrodynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# MHD Spacetime Lie Derivatives, Momentum Linearization, Material Primitives, and Field Lines

This module develops four reusable analytical and geometric pillars of three-dimensional
incompressible ideal magnetohydrodynamics (MHD) on `Vec3 = EuclideanSpace ℝ (Fin 3)` and
`Mat3 = Matrix (Fin 3) (Fin 3) ℝ`:

- Componentwise magnetic directional differentiation `magneticDeriv` ($D_B f = B \cdot \nabla f$),
  exact commutation $D_t(D_B f) = D_B(D_t f)$ on $C^2$ Banach-valued spacetime fields under
  Faraday--Ohm induction, and spacetime material and magnetic Lie derivatives on vectors,
  $1$-forms, and contravariant $2$-tensors (`materialLieVec`, `materialLieOneForm`,
  `materialLieTensor2`, `magneticLieVec`, `magneticLieOneForm`, `magneticLieTensor2`).
- Nonlinear MHD momentum operator `mhdMomentumOp`
  ($\mathcal{M}(v, B) = \partial_t v + \mathrm{div}(v \otimes v - B \otimes B)$) and linearized
  MHD force `linearizedMHDForce`
  ($\mathcal{F}_{v, B}(w, b) = \partial_t w + \mathrm{div}[2(v \odot w - B \odot b)]$), proving
  both the exact single-stage variation
  $\mathcal{M}(v + w, B + b) - \mathcal{M}(v, B) = \mathcal{F}_{v, B}(w, b) +
  \mathrm{div}(w \otimes w - b \otimes b)$ and the exact two-stage corrector-principal splitting.
- Zero-mean unit-periodic antiderivative operator `periodicZeroMeanPrimitive` and localized
  iterated material primitive `iterMaterialPrimitive`, proving differentiation, periodicity, zero
  mean, and the exact telescoping material-derivative identity
  $D_t \mathfrak{a}_{n+1} = \alpha_0(t / \tau_a)\,a + (-1)^n \tau_a^{n+1} \alpha_{n+1}(t / \tau_a)
  \,D_t^{n+1} a$.
- Integral curves of the magnetic field at fixed physical time (`IsMagneticFieldLine`), chain-rule
  differentiation along field lines, and the two-way directional increment bound
  $\|g(\Gamma(s)) - g(\Gamma(r))\| \le \min(2 M_0,\,M_B |s - r|)$.

## Main declarations

- `IdealMHD.magneticDeriv`, `IdealMHD.IsFaradayOhm.transportDeriv_magneticDeriv_comm`,
  `IdealMHD.materialLieVec`, `IdealMHD.materialLieOneForm`, `IdealMHD.materialLieTensor2`,
  `IdealMHD.magneticLieVec`, `IdealMHD.magneticLieOneForm`, `IdealMHD.magneticLieTensor2`,
  `IdealMHD.isSymm_materialLieTensor2`, `IdealMHD.isSymm_magneticLieTensor2`.
- `IdealMHD.mhdMomentumOp`, `IdealMHD.linearizedMHDForce`,
  `IdealMHD.mhdMomentumOp_add_sub`, `IdealMHD.linearizedMHDForce_add_sub`,
  `IdealMHD.mhdMomentumOp_twoStage_sub`.
- `IdealMHD.periodicZeroMeanPrimitive`, `IdealMHD.hasDerivAt_periodicZeroMeanPrimitive`,
  `IdealMHD.integral_periodicZeroMeanPrimitive_eq_zero`,
  `IdealMHD.periodic_periodicZeroMeanPrimitive`,
  `IdealMHD.iterMaterialPrimitive`, `IdealMHD.transportDeriv_iterMaterialPrimitive`.
- `IdealMHD.IsMagneticFieldLine`, `IdealMHD.hasDerivAt_comp_magneticFieldLine`,
  `IdealMHD.norm_sub_comp_magneticFieldLine_le_min`,
  `IdealMHD.beltrami_isMagneticFieldLine_witness`.

## Source correspondence

- `\label{def:mml-lie-ops}`: `IdealMHD.magneticDeriv`, `IdealMHD.materialLieVec`,
  `IdealMHD.materialLieOneForm`, `IdealMHD.materialLieTensor2`, `IdealMHD.magneticLieVec`,
  `IdealMHD.magneticLieOneForm`, `IdealMHD.magneticLieTensor2`.
- `\label{thm:mml-transport-magnetic-comm}`:
  `IdealMHD.IsFaradayOhm.transportDeriv_magneticDeriv_comm`,
  `IdealMHD.isSymm_materialLieTensor2`, `IdealMHD.isSymm_magneticLieTensor2`.
- `\label{def:mml-momentum-force}`: `IdealMHD.mhdMomentumOp`, `IdealMHD.linearizedMHDForce`.
- `\label{thm:mml-momentum-variation}`: `IdealMHD.mhdMomentumOp_add_sub`,
  `IdealMHD.linearizedMHDForce_add_sub`, `IdealMHD.mhdMomentumOp_twoStage_sub`.
- `\label{def:mml-primitives}`: `IdealMHD.periodicZeroMeanPrimitive`,
  `IdealMHD.iterMaterialPrimitive`.
- `\label{thm:mml-primitive-telescope}`: `IdealMHD.hasDerivAt_periodicZeroMeanPrimitive`,
  `IdealMHD.integral_periodicZeroMeanPrimitive_eq_zero`,
  `IdealMHD.periodic_periodicZeroMeanPrimitive`,
  `IdealMHD.transportDeriv_iterMaterialPrimitive`.
- `\label{def:mml-field-line}`: `IdealMHD.IsMagneticFieldLine`.
- `\label{thm:mml-field-line-increment}`: `IdealMHD.hasDerivAt_comp_magneticFieldLine`,
  `IdealMHD.norm_sub_comp_magneticFieldLine_le_min`,
  `IdealMHD.beltrami_isMagneticFieldLine_witness`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric PDE Set TopologicalSpace VectorCalculus3D
open scoped ContDiff InnerProductSpace Matrix Topology

namespace IdealMHD

/-! ### 1. Componentwise Magnetic Differentiation, Commutation, and Spacetime Lie Derivatives -/

/-- Componentwise magnetic directional derivative $(D_B f)(x, t) = (B(\cdot, t) \cdot \nabla
f(\cdot, t))(x)$ on a Banach-valued spacetime field $f : \mathbb{R}^3 \to \mathbb{R} \to F$. -/
def magneticDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Vec3 → ℝ → Vec3) (f : Vec3 → ℝ → F) (x : Vec3) (t : ℝ) : F :=
  dirDerivSpace3D (fun y ↦ B y t) (fun y ↦ f y t) x

lemma magneticDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Vec3 → ℝ → Vec3) (f : Vec3 → ℝ → F) :
    magneticDeriv B f = fun x t ↦ dirDerivSpace3D (fun y ↦ B y t) (fun y ↦ f y t) x := by rfl

@[simp, grind =] lemma magneticDeriv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Vec3 → ℝ → Vec3) (f : Vec3 → ℝ → F) (x : Vec3) (t : ℝ) :
    magneticDeriv B f x t = dirDerivSpace3D (fun y ↦ B y t) (fun y ↦ f y t) x := by rfl

/-- Spacetime material Lie derivative $\mathcal{D}_t F = \partial_t F + [v, F]$ of a vector field
along $v$. -/
def materialLieVec (v F : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  timeDeriv F x t + lieBracketVec3D (fun y ↦ v y t) (fun y ↦ F y t) x

lemma materialLieVec_def (v F : Vec3 → ℝ → Vec3) :
    materialLieVec v F =
      fun x t ↦ timeDeriv F x t + lieBracketVec3D (fun y ↦ v y t) (fun y ↦ F y t) x := by rfl

@[simp, grind =] lemma materialLieVec_apply (v F : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    materialLieVec v F x t =
      timeDeriv F x t + lieBracketVec3D (fun y ↦ v y t) (fun y ↦ F y t) x := by rfl

/-- Spacetime material Lie derivative $\mathcal{D}^1_t \Theta = \partial_t \Theta +
\mathcal{L}^1_v \Theta$ of a $1$-form proxy along $v$. -/
def materialLieOneForm (v Θ : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  timeDeriv Θ x t + lieDerivOneForm3D (fun y ↦ v y t) (fun y ↦ Θ y t) x

lemma materialLieOneForm_def (v Θ : Vec3 → ℝ → Vec3) :
    materialLieOneForm v Θ =
      fun x t ↦ timeDeriv Θ x t + lieDerivOneForm3D (fun y ↦ v y t) (fun y ↦ Θ y t) x := by rfl

@[simp, grind =] lemma materialLieOneForm_apply (v Θ : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    materialLieOneForm v Θ x t =
      timeDeriv Θ x t + lieDerivOneForm3D (fun y ↦ v y t) (fun y ↦ Θ y t) x := by rfl

/-- Spacetime material Lie derivative $\mathcal{D}^{\mathrm{ten}}_t T(x, t) = \partial_t T(x, t) +
(\mathcal{L}_v T)(x, t)$ of a contravariant $2$-tensor field along $v$. -/
def materialLieTensor2 (v : Vec3 → ℝ → Vec3) (T : Vec3 → ℝ → Mat3) (x : Vec3) (t : ℝ) : Mat3 :=
  Matrix.of (fun i j ↦ deriv (fun s ↦ T x s i j) t) +
    lieDerivTensor23D (fun y ↦ v y t) (fun y ↦ T y t) x

lemma materialLieTensor2_def (v : Vec3 → ℝ → Vec3) (T : Vec3 → ℝ → Mat3) :
    materialLieTensor2 v T =
      fun x t ↦ Matrix.of (fun i j ↦ deriv (fun s ↦ T x s i j) t) +
        lieDerivTensor23D (fun y ↦ v y t) (fun y ↦ T y t) x := by rfl

@[simp, grind =] lemma materialLieTensor2_apply (v : Vec3 → ℝ → Vec3) (T : Vec3 → ℝ → Mat3)
    (x : Vec3) (t : ℝ) (i j : Fin 3) :
    materialLieTensor2 v T x t i j =
      deriv (fun s ↦ T x s i j) t + lieDerivTensor23D (fun y ↦ v y t) (fun y ↦ T y t) x i j := by
  rfl

/-- Spacetime magnetic Lie derivative $\mathcal{L}_B F(x, t) = [B(\cdot, t), F(\cdot, t)](x)$ of a
vector field. -/
def magneticLieVec (B F : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  lieBracketVec3D (fun y ↦ B y t) (fun y ↦ F y t) x

lemma magneticLieVec_def (B F : Vec3 → ℝ → Vec3) :
    magneticLieVec B F = fun x t ↦ lieBracketVec3D (fun y ↦ B y t) (fun y ↦ F y t) x := by rfl

@[simp, grind =] lemma magneticLieVec_apply (B F : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    magneticLieVec B F x t = lieBracketVec3D (fun y ↦ B y t) (fun y ↦ F y t) x := by rfl

/-- Spacetime magnetic Lie derivative $\mathcal{L}^1_B \Theta(x, t)$ of a $1$-form proxy. -/
def magneticLieOneForm (B Θ : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  lieDerivOneForm3D (fun y ↦ B y t) (fun y ↦ Θ y t) x

lemma magneticLieOneForm_def (B Θ : Vec3 → ℝ → Vec3) :
    magneticLieOneForm B Θ =
      fun x t ↦ lieDerivOneForm3D (fun y ↦ B y t) (fun y ↦ Θ y t) x := by rfl

@[simp, grind =] lemma magneticLieOneForm_apply (B Θ : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    magneticLieOneForm B Θ x t = lieDerivOneForm3D (fun y ↦ B y t) (fun y ↦ Θ y t) x := by rfl

/-- Spacetime magnetic Lie derivative $\mathcal{L}_B T(x, t)$ of a contravariant $2$-tensor. -/
def magneticLieTensor2 (B : Vec3 → ℝ → Vec3) (T : Vec3 → ℝ → Mat3) (x : Vec3) (t : ℝ) : Mat3 :=
  lieDerivTensor23D (fun y ↦ B y t) (fun y ↦ T y t) x

lemma magneticLieTensor2_def (B : Vec3 → ℝ → Vec3) (T : Vec3 → ℝ → Mat3) :
    magneticLieTensor2 B T =
      fun x t ↦ lieDerivTensor23D (fun y ↦ B y t) (fun y ↦ T y t) x := by rfl

@[simp, grind =] lemma magneticLieTensor2_apply (B : Vec3 → ℝ → Vec3) (T : Vec3 → ℝ → Mat3)
    (x : Vec3) (t : ℝ) :
    magneticLieTensor2 B T x t = lieDerivTensor23D (fun y ↦ B y t) (fun y ↦ T y t) x := by rfl

/-- Symmetry preservation of `materialLieTensor2`. -/
theorem isSymm_materialLieTensor2 (v : Vec3 → ℝ → Vec3) {T : Vec3 → ℝ → Mat3}
    (hT : ∀ y s, (T y s).IsSymm) (x : Vec3) (t : ℝ) :
    (materialLieTensor2 v T x t).IsSymm := by
  have hdt : (Matrix.of fun i j : Fin 3 ↦ deriv (fun s ↦ T x s i j) t).IsSymm := by
    ext i j
    have heq : (fun s ↦ T x s j i) = fun s ↦ T x s i j := by
      ext s
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hT x s) i) j
    simp [Matrix.transpose_apply, heq]
  exact hdt.add (isSymm_lieDerivTensor23D (fun y ↦ v y t) (fun y ↦ hT y t) x)

/-- Symmetry preservation of `magneticLieTensor2`. -/
theorem isSymm_magneticLieTensor2 (B : Vec3 → ℝ → Vec3) {T : Vec3 → ℝ → Mat3} {t : ℝ}
    (hT : ∀ y, (T y t).IsSymm) (x : Vec3) :
    (magneticLieTensor2 B T x t).IsSymm :=
  isSymm_lieDerivTensor23D (fun y ↦ B y t) hT x

private lemma hasDerivAt_timeSlice_c1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → ℝ → F} (hf : ContDiff ℝ 1 (Function.uncurry f)) (x : Vec3) (t : ℝ) :
    HasDerivAt (fun s ↦ f x s) (timeDeriv f x t) t := by
  rw [timeDeriv_apply]
  exact ((hf.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable
    one_ne_zero t).hasDerivAt

private lemma contDiff_uncurry_transportDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : Vec3 → ℝ → Vec3} {f : Vec3 → ℝ → F}
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (transportDeriv v f)) := by
  have hdt_eq : Function.uncurry (timeDeriv f) =
      fun w ↦ fderiv ℝ (Function.uncurry f) w ((0 : Vec3), (1 : ℝ)) := by
    ext ⟨x, t⟩
    dsimp [Function.uncurry]
    rw [timeDeriv_apply]
    have hd := (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiable one_ne_zero (x, t)
    change deriv (Function.uncurry f ∘ Prod.mk x) t = _
    simpa using (hd.hasFDerivAt.comp_hasDerivAt t
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).hasDerivAt).deriv
  have hdt : ContDiff ℝ 1 (Function.uncurry (timeDeriv f)) := by
    rw [hdt_eq]
    exact (ContinuousLinearMap.apply ℝ F ((0 : Vec3), (1 : ℝ))).contDiff.comp
      (hf.fderiv_right (m := 1) (by norm_num))
  have hpd_eq (k : Fin 3) :
      (Function.uncurry fun x t ↦ partialDeriv3D k (fun y ↦ f y t) x) =
        fun w ↦ fderiv ℝ (Function.uncurry f) w (basisVec3D k, (0 : ℝ)) := by
    ext ⟨x, t⟩
    have hd := (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiable one_ne_zero (x, t)
    have hcomp := (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv
    dsimp [Function.uncurry]
    rw [partialDeriv3D_apply]
    change fderiv ℝ (Function.uncurry f ∘ fun y ↦ (y, t)) x (basisVec3D k) = _
    rw [hcomp]; rfl
  have hterm (k : Fin 3) : ContDiff ℝ 1
      (fun w : Vec3 × ℝ ↦ v w.1 w.2 k • partialDeriv3D k (fun y ↦ f y w.2) w.1) := by
    have hvk : ContDiff ℝ 1 (fun w : Vec3 × ℝ ↦ v w.1 w.2 k) :=
      (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hv
    have hpk : ContDiff ℝ 1 (Function.uncurry fun x t ↦ partialDeriv3D k (fun y ↦ f y t) x) := by
      rw [hpd_eq k]
      exact (ContinuousLinearMap.apply ℝ F (basisVec3D k, (0 : ℝ))).contDiff.comp
        (hf.fderiv_right (m := 1) (by norm_num))
    exact hvk.smul hpk
  have htot_eq : Function.uncurry (transportDeriv v f) =
      Function.uncurry (timeDeriv f) +
        fun w ↦ ∑ k : Fin 3, v w.1 w.2 k • partialDeriv3D k (fun y ↦ f y w.2) w.1 := by
    ext ⟨x, t⟩
    simp [Function.uncurry, transportDeriv_apply, dirDerivSpace3D_apply]
  rw [htot_eq]
  exact hdt.add (ContDiff.sum fun k _ ↦ hterm k)

private lemma contDiff_uncurry_magneticDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Vec3 → ℝ → Vec3} {f : Vec3 → ℝ → F}
    (hB : ContDiff ℝ 1 (Function.uncurry B)) (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (magneticDeriv B f)) := by
  have hpd_eq (k : Fin 3) :
      (Function.uncurry fun x t ↦ partialDeriv3D k (fun y ↦ f y t) x) =
        fun w ↦ fderiv ℝ (Function.uncurry f) w (basisVec3D k, (0 : ℝ)) := by
    ext ⟨x, t⟩
    have hd := (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiable one_ne_zero (x, t)
    have hcomp := (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv
    dsimp [Function.uncurry]
    rw [partialDeriv3D_apply]
    change fderiv ℝ (Function.uncurry f ∘ fun y ↦ (y, t)) x (basisVec3D k) = _
    rw [hcomp]; rfl
  have hterm (k : Fin 3) : ContDiff ℝ 1
      (fun w : Vec3 × ℝ ↦ B w.1 w.2 k • partialDeriv3D k (fun y ↦ f y w.2) w.1) := by
    have hBk : ContDiff ℝ 1 (fun w : Vec3 × ℝ ↦ B w.1 w.2 k) :=
      (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hB
    have hpk : ContDiff ℝ 1 (Function.uncurry fun x t ↦ partialDeriv3D k (fun y ↦ f y t) x) := by
      rw [hpd_eq k]
      exact (ContinuousLinearMap.apply ℝ F (basisVec3D k, (0 : ℝ))).contDiff.comp
        (hf.fderiv_right (m := 1) (by norm_num))
    exact hBk.smul hpk
  have htot_eq : Function.uncurry (magneticDeriv B f) =
      fun w ↦ ∑ k : Fin 3, B w.1 w.2 k • partialDeriv3D k (fun y ↦ f y w.2) w.1 := by
    ext ⟨x, t⟩
    simp [Function.uncurry, magneticDeriv_apply, dirDerivSpace3D_apply]
  rw [htot_eq]
  exact ContDiff.sum fun k _ ↦ hterm k

/-- **Material–magnetic commutation**: for any $C^1$ Faraday--Ohm pair $(v, B)$ and any $C^2$
Banach-valued spacetime field $f : \mathbb{R}^3 \to \mathbb{R} \to F$,
$D_t(D_B f)(x, t) = D_B(D_t f)(x, t)$. -/
theorem IsFaradayOhm.transportDeriv_magneticDeriv_comm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v B : Vec3 → ℝ → Vec3} (hFO : IsFaradayOhm v B)
    {f : Vec3 → ℝ → F} (hf : ContDiff ℝ 2 (Function.uncurry f)) (x : Vec3) (t : ℝ) :
    transportDeriv v (magneticDeriv B f) x t = magneticDeriv B (transportDeriv v f) x t := by
  rcases (isFaradayOhm_iff v B).mp hFO with ⟨hv, hB, -, -, -⟩
  have hz_plus : ContDiff ℝ 1 (Function.uncurry (elsasserPlus v B)) := by
    rw [elsasserPlus_def]; exact hv.add hB
  have hcomm := transportDeriv_sub_comm hz_plus hv hf x t
  have h_plus_decomp (g : Vec3 → ℝ → F) (y : Vec3) (s : ℝ) :
      transportDeriv (elsasserPlus v B) g y s =
        transportDeriv v g y s + magneticDeriv B g y s := by
    simp only [transportDeriv_apply, magneticDeriv_apply, dirDerivSpace3D_apply,
      elsasserPlus_apply, PiLp.add_apply, add_smul, Finset.sum_add_distrib, add_assoc]
  have hdt_f : ContDiff ℝ 1 (Function.uncurry (transportDeriv v f)) :=
      contDiff_uncurry_transportDeriv hv hf
  have hdB_f : ContDiff ℝ 1 (Function.uncurry (magneticDeriv B f)) :=
      contDiff_uncurry_magneticDeriv hB hf
  have h_lin_add :
      transportDeriv v (fun y s ↦ transportDeriv v f y s + magneticDeriv B f y s) x t =
        transportDeriv v (transportDeriv v f) x t +
          transportDeriv v (magneticDeriv B f) x t := by
    have ht1 := hasDerivAt_timeSlice_c1 hdt_f x t
    have ht2 := hasDerivAt_timeSlice_c1 hdB_f x t
    have hdt_add : timeDeriv (fun y s ↦ transportDeriv v f y s + magneticDeriv B f y s) x t =
        timeDeriv (transportDeriv v f) x t + timeDeriv (magneticDeriv B f) x t := by
      rw [timeDeriv_apply]
      exact (ht1.add ht2).deriv
    have hs1 : DifferentiableAt ℝ (fun y ↦ transportDeriv v f y t) x :=
      (hdt_f.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
    have hs2 : DifferentiableAt ℝ (fun y ↦ magneticDeriv B f y t) x :=
      (hdB_f.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
    have hpd_add (k : Fin 3) :
        partialDeriv3D k (fun y ↦ transportDeriv v f y t + magneticDeriv B f y t) x =
          partialDeriv3D k (fun y ↦ transportDeriv v f y t) x +
            partialDeriv3D k (fun y ↦ magneticDeriv B f y t) x := by
      rw [partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
        fderiv_fun_add hs1 hs2, add_apply]
    rw [transportDeriv_apply, transportDeriv_apply, transportDeriv_apply,
      dirDerivSpace3D_apply, dirDerivSpace3D_apply, dirDerivSpace3D_apply, hdt_add]
    simp only [hpd_add, smul_add, Finset.sum_add_distrib]
    abel
  have hrhs_zero :
      timeDeriv v x t - timeDeriv (elsasserPlus v B) x t +
        lieBracketVec3D (fun z ↦ elsasserPlus v B z t) (fun z ↦ v z t) x = 0 := by
    have htv := hasDerivAt_timeSlice_c1 hv x t
    have htB := hasDerivAt_timeSlice_c1 hB x t
    have hdt_plus : timeDeriv (elsasserPlus v B) x t = timeDeriv v x t + timeDeriv B x t := by
      rw [timeDeriv_apply, elsasserPlus_def]
      exact (htv.add htB).deriv
    have hsv (i : Fin 3) : DifferentiableAt ℝ (fun z ↦ v z t i) x :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x
        ((hv.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x)
    have hsB (i : Fin 3) : DifferentiableAt ℝ (fun z ↦ B z t i) x :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x
        ((hB.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x)
    have hlie : lieBracketVec3D (fun z ↦ elsasserPlus v B z t) (fun z ↦ v z t) x =
        -lieBracketVec3D (fun z ↦ v z t) (fun z ↦ B z t) x := by
      ext i
      have hp_add (k : Fin 3) :
          partialDeriv3D k (fun z ↦ v z t i + B z t i) x =
            partialDeriv3D k (fun z ↦ v z t i) x + partialDeriv3D k (fun z ↦ B z t i) x := by
        rw [partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
          fderiv_fun_add (hsv i) (hsB i), add_apply]
      simp only [lieBracketVec3D_apply, convect3D_apply, elsasserPlus_apply, PiLp.sub_apply,
        PiLp.add_apply, PiLp.neg_apply, Fin.sum_univ_three, hp_add 0, hp_add 1, hp_add 2]
      ring
    have hind := hFO.timeDeriv_add_lieBracketVec3D_eq_zero x t
    rw [hdt_plus, hlie]
    ext i
    have hi := congrArg (fun w : Vec3 ↦ w i) hind
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply] at hi ⊢
    linarith
  have hlhs_eq :
      transportDeriv (elsasserPlus v B) (transportDeriv v f) x t -
        transportDeriv v (transportDeriv (elsasserPlus v B) f) x t =
        magneticDeriv B (transportDeriv v f) x t - transportDeriv v (magneticDeriv B f) x t := by
    have h1 : transportDeriv (elsasserPlus v B) (transportDeriv v f) x t =
        transportDeriv v (transportDeriv v f) x t + magneticDeriv B (transportDeriv v f) x t :=
      h_plus_decomp (transportDeriv v f) x t
    have h2 : transportDeriv (elsasserPlus v B) f =
        fun y s ↦ transportDeriv v f y s + magneticDeriv B f y s := by
      ext y s; rw [h_plus_decomp]
    rw [h1, h2, h_lin_add]
    abel
  rw [hlhs_eq, dirDerivSpace3D_apply] at hcomm
  simp only [hrhs_zero, PiLp.zero_apply, zero_smul, Finset.sum_const_zero] at hcomm
  exact (sub_eq_zero.mp hcomm).symm

/-! ### 2. Nonlinear MHD Momentum Operator and Linearized Force Decomposition -/

/-- Nonlinear incompressible MHD momentum operator
$\mathcal{M}(v, B)(x, t) = \partial_t v(x, t) + \mathrm{div}(v \otimes v - B \otimes B)(x, t)$. -/
def mhdMomentumOp (v B : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  timeDeriv v x t +
    matDiv3D (fun y ↦ outerProd3D (v y t) (v y t) - outerProd3D (B y t) (B y t)) x

lemma mhdMomentumOp_def (v B : Vec3 → ℝ → Vec3) :
    mhdMomentumOp v B = fun x t ↦ timeDeriv v x t +
      matDiv3D (fun y ↦ outerProd3D (v y t) (v y t) - outerProd3D (B y t) (B y t)) x := by rfl

@[simp, grind =] lemma mhdMomentumOp_apply (v B : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    mhdMomentumOp v B x t = timeDeriv v x t +
      matDiv3D (fun y ↦ outerProd3D (v y t) (v y t) - outerProd3D (B y t) (B y t)) x := by rfl

/-- Linearized MHD momentum force operator
$\mathcal{F}_{v, B}(w, b)(x, t) = \partial_t w(x, t) + \mathrm{div}\bigl(2(v \odot w -
B \odot b)\bigr)(x, t)$. -/
def linearizedMHDForce (v B w b : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  timeDeriv w x t + matDiv3D
    (fun y ↦ (2 : ℝ) • (symOuterProd3D (v y t) (w y t) - symOuterProd3D (B y t) (b y t))) x

lemma linearizedMHDForce_def (v B w b : Vec3 → ℝ → Vec3) :
    linearizedMHDForce v B w b = fun x t ↦ timeDeriv w x t + matDiv3D
      (fun y ↦ (2 : ℝ) • (symOuterProd3D (v y t) (w y t) - symOuterProd3D (B y t) (b y t))) x := by
  rfl

@[simp, grind =] lemma linearizedMHDForce_apply (v B w b : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    linearizedMHDForce v B w b x t = timeDeriv w x t + matDiv3D
      (fun y ↦ (2 : ℝ) • (symOuterProd3D (v y t) (w y t) - symOuterProd3D (B y t) (b y t))) x := by
  rfl

private lemma matDiv3D_add_at {M₁ M₂ : Vec3 → Mat3} {x : Vec3}
    (hM₁ : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ M₁ y i j) x)
    (hM₂ : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ M₂ y i j) x) :
    matDiv3D (fun y ↦ M₁ y + M₂ y) x = matDiv3D M₁ x + matDiv3D M₂ x := by
  ext i
  rw [matDiv3D_apply, PiLp.add_apply, matDiv3D_apply, matDiv3D_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.add_apply]
  rw [partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
    fderiv_fun_add (hM₁ i j) (hM₂ i j), add_apply]

private lemma matDiv3D_sub_at {M₁ M₂ : Vec3 → Mat3} {x : Vec3}
    (hM₁ : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ M₁ y i j) x)
    (hM₂ : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ M₂ y i j) x) :
    matDiv3D (fun y ↦ M₁ y - M₂ y) x = matDiv3D M₁ x - matDiv3D M₂ x := by
  ext i
  rw [matDiv3D_apply, PiLp.sub_apply, matDiv3D_apply, matDiv3D_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply]
  rw [partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
    fderiv_fun_sub (hM₁ i j) (hM₂ i j), sub_apply]

private lemma diffAt_outer_diff {u₁ u₂ w₁ w₂ : Vec3 → Vec3} {x : Vec3}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (hw₁ : DifferentiableAt ℝ w₁ x) (hw₂ : DifferentiableAt ℝ w₂ x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ (outerProd3D (u₁ y) (u₂ y) - outerProd3D (w₁ y) (w₂ y)) i j) x := by
  have c (f : Vec3 → Vec3) (hf : DifferentiableAt ℝ f x) (k : Fin 3) :
      DifferentiableAt ℝ (fun y ↦ f y k) x :=
    (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hf
  simp only [Matrix.sub_apply, outerProd3D_apply]
  exact ((c u₁ hu₁ i).fun_mul (c u₂ hu₂ j)).fun_sub ((c w₁ hw₁ i).fun_mul (c w₂ hw₂ j))

private lemma diffAt_two_symOuter_diff {u₁ u₂ w₁ w₂ : Vec3 → Vec3} {x : Vec3}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (hw₁ : DifferentiableAt ℝ w₁ x) (hw₂ : DifferentiableAt ℝ w₂ x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦
      ((2 : ℝ) • (symOuterProd3D (u₁ y) (u₂ y) - symOuterProd3D (w₁ y) (w₂ y))) i j) x := by
  have c (f : Vec3 → Vec3) (hf : DifferentiableAt ℝ f x) (k : Fin 3) :
      DifferentiableAt ℝ (fun y ↦ f y k) x :=
    (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hf
  have heq : (fun y ↦
      ((2 : ℝ) • (symOuterProd3D (u₁ y) (u₂ y) - symOuterProd3D (w₁ y) (w₂ y))) i j) =
      fun y ↦ (u₁ y i * u₂ y j + u₂ y i * u₁ y j) - (w₁ y i * w₂ y j + w₂ y i * w₁ y j) := by
    ext y
    simp only [Matrix.smul_apply, Matrix.sub_apply, symOuterProd3D_apply, smul_eq_mul]
    ring
  rw [heq]
  exact (((c u₁ hu₁ i).fun_mul (c u₂ hu₂ j)).fun_add
    ((c u₂ hu₂ i).fun_mul (c u₁ hu₁ j))).fun_sub
    (((c w₁ hw₁ i).fun_mul (c w₂ hw₂ j)).fun_add ((c w₂ hw₂ i).fun_mul (c w₁ hw₁ j)))

/-- **Exact single-stage MHD momentum variation**: for $C^1$ spacetime fields $v, B, w, b$,
$\mathcal{M}(v + w, B + b) - \mathcal{M}(v, B) = \mathcal{F}_{v, B}(w, b) +
\mathrm{div}(w \otimes w - b \otimes b)$. -/
theorem mhdMomentumOp_add_sub {v B w b : Vec3 → ℝ → Vec3}
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (hB : ContDiff ℝ 1 (Function.uncurry B))
    (hw : ContDiff ℝ 1 (Function.uncurry w)) (hb : ContDiff ℝ 1 (Function.uncurry b))
    (x : Vec3) (t : ℝ) :
    mhdMomentumOp (fun y s ↦ v y s + w y s) (fun y s ↦ B y s + b y s) x t -
      mhdMomentumOp v B x t =
      linearizedMHDForce v B w b x t +
        matDiv3D (fun y ↦ outerProd3D (w y t) (w y t) - outerProd3D (b y t) (b y t)) x := by
  have htv := hasDerivAt_timeSlice_c1 hv x t
  have htw := hasDerivAt_timeSlice_c1 hw x t
  have hdt_add : timeDeriv (fun y s ↦ v y s + w y s) x t = timeDeriv v x t + timeDeriv w x t := by
    rw [timeDeriv_apply]
    exact (htv.add htw).deriv
  have hsv : DifferentiableAt ℝ (fun y ↦ v y t) x :=
    (hv.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  have hsB : DifferentiableAt ℝ (fun y ↦ B y t) x :=
    (hB.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  have hsw : DifferentiableAt ℝ (fun y ↦ w y t) x :=
    (hw.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  have hsb : DifferentiableAt ℝ (fun y ↦ b y t) x :=
    (hb.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  let Mold : Vec3 → Mat3 := fun y ↦ outerProd3D (v y t) (v y t) - outerProd3D (B y t) (B y t)
  let Mlin : Vec3 → Mat3 :=
    fun y ↦ (2 : ℝ) • (symOuterProd3D (v y t) (w y t) - symOuterProd3D (B y t) (b y t))
  let Mquad : Vec3 → Mat3 := fun y ↦ outerProd3D (w y t) (w y t) - outerProd3D (b y t) (b y t)
  have hmat_eq : (fun y ↦ outerProd3D (v y t + w y t) (v y t + w y t) -
        outerProd3D (B y t + b y t) (B y t + b y t)) =
      fun y ↦ (Mold y + Mlin y) + Mquad y := by
    ext y i j
    simp only [Mold, Mlin, Mquad, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      outerProd3D_apply, symOuterProd3D_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hd_old : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ Mold y i j) x :=
    diffAt_outer_diff hsv hsv hsB hsB
  have hd_lin : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ Mlin y i j) x :=
    diffAt_two_symOuter_diff hsv hsw hsB hsb
  have hd_quad : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ Mquad y i j) x :=
    diffAt_outer_diff hsw hsw hsb hsb
  have hd_old_lin : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ (Mold y + Mlin y) i j) x :=
    fun i j ↦ (hd_old i j).fun_add (hd_lin i j)
  rw [mhdMomentumOp_apply, mhdMomentumOp_apply, linearizedMHDForce_apply, hdt_add, hmat_eq,
    matDiv3D_add_at hd_old_lin hd_quad, matDiv3D_add_at hd_old hd_lin]
  abel

/-- **Linearized MHD force shift**: shifting the background by $(w^c, b^c)$ changes
$\mathcal{F}_{v, B}(w^p, b^p)$ by $\mathrm{div}[2(w^c \odot w^p - b^c \odot b^p)]$. -/
theorem linearizedMHDForce_add_sub {v B wc bc wp bp : Vec3 → ℝ → Vec3}
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (hB : ContDiff ℝ 1 (Function.uncurry B))
    (hwc : ContDiff ℝ 1 (Function.uncurry wc)) (hbc : ContDiff ℝ 1 (Function.uncurry bc))
    (hwp : ContDiff ℝ 1 (Function.uncurry wp)) (hbp : ContDiff ℝ 1 (Function.uncurry bp))
    (x : Vec3) (t : ℝ) :
    linearizedMHDForce (fun y s ↦ v y s + wc y s) (fun y s ↦ B y s + bc y s) wp bp x t -
      linearizedMHDForce v B wp bp x t =
      matDiv3D (fun y ↦
        (2 : ℝ) • (symOuterProd3D (wc y t) (wp y t) - symOuterProd3D (bc y t) (bp y t))) x := by
  have hsv : DifferentiableAt ℝ (fun y ↦ v y t) x :=
    (hv.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  have hsB : DifferentiableAt ℝ (fun y ↦ B y t) x :=
    (hB.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  have hswc : DifferentiableAt ℝ (fun y ↦ wc y t) x :=
    (hwc.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  have hsbc : DifferentiableAt ℝ (fun y ↦ bc y t) x :=
    (hbc.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  have hswp : DifferentiableAt ℝ (fun y ↦ wp y t) x :=
    (hwp.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  have hsbp : DifferentiableAt ℝ (fun y ↦ bp y t) x :=
    (hbp.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  have hmat_eq : (fun y ↦ (2 : ℝ) • (symOuterProd3D (v y t + wc y t) (wp y t) -
        symOuterProd3D (B y t + bc y t) (bp y t))) =
      fun y ↦ (2 : ℝ) • (symOuterProd3D (v y t) (wp y t) - symOuterProd3D (B y t) (bp y t)) +
        (2 : ℝ) • (symOuterProd3D (wc y t) (wp y t) - symOuterProd3D (bc y t) (bp y t)) := by
    ext y i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, symOuterProd3D_apply,
      PiLp.add_apply, smul_eq_mul]
    ring
  rw [linearizedMHDForce_apply, linearizedMHDForce_apply, hmat_eq,
    matDiv3D_add_at (diffAt_two_symOuter_diff hsv hswp hsB hsbp)
      (diffAt_two_symOuter_diff hswc hswp hsbc hsbp)]
  abel

/-- **Exact two-stage corrector–principal momentum decomposition**: composing a corrector increment
$(w^c, b^c)$ over $(v, B)$ with a principal increment $(w^p, b^p)$ over $(v + w^c, B + b^c)$
absorbs cross interactions into $\mathcal{F}_{v + w^c, B + b^c}(w^p, b^p)$ without double
counting. -/
theorem mhdMomentumOp_twoStage_sub {v B wc bc wp bp : Vec3 → ℝ → Vec3}
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (hB : ContDiff ℝ 1 (Function.uncurry B))
    (hwc : ContDiff ℝ 1 (Function.uncurry wc)) (hbc : ContDiff ℝ 1 (Function.uncurry bc))
    (hwp : ContDiff ℝ 1 (Function.uncurry wp)) (hbp : ContDiff ℝ 1 (Function.uncurry bp))
    (x : Vec3) (t : ℝ) :
    mhdMomentumOp (fun y s ↦ (v y s + wc y s) + wp y s)
      (fun y s ↦ (B y s + bc y s) + bp y s) x t - mhdMomentumOp v B x t =
      (linearizedMHDForce v B wc bc x t +
        matDiv3D (fun y ↦ outerProd3D (wc y t) (wc y t) - outerProd3D (bc y t) (bc y t)) x) +
      (linearizedMHDForce (fun y s ↦ v y s + wc y s) (fun y s ↦ B y s + bc y s) wp bp x t +
        matDiv3D (fun y ↦ outerProd3D (wp y t) (wp y t) - outerProd3D (bp y t) (bp y t)) x) := by
  have hv_wc : ContDiff ℝ 1 (Function.uncurry fun y s ↦ v y s + wc y s) := hv.add hwc
  have hB_bc : ContDiff ℝ 1 (Function.uncurry fun y s ↦ B y s + bc y s) := hB.add hbc
  have h1 := mhdMomentumOp_add_sub hv hB hwc hbc x t
  have h2 := mhdMomentumOp_add_sub hv_wc hB_bc hwp hbp x t
  have htel : mhdMomentumOp (fun y s ↦ (v y s + wc y s) + wp y s)
      (fun y s ↦ (B y s + bc y s) + bp y s) x t - mhdMomentumOp v B x t =
      (mhdMomentumOp (fun y s ↦ v y s + wc y s) (fun y s ↦ B y s + bc y s) x t -
        mhdMomentumOp v B x t) +
      (mhdMomentumOp (fun y s ↦ (v y s + wc y s) + wp y s)
        (fun y s ↦ (B y s + bc y s) + bp y s) x t -
        mhdMomentumOp (fun y s ↦ v y s + wc y s) (fun y s ↦ B y s + bc y s) x t) := by
    abel
  rw [htel, h1, h2]

/-! ### 3. Zero-Mean Periodic Primitives and Iterated Material Antiderivative Telescoping -/

/-- Zero-mean $1$-periodic primitive operator
$(\partial_\tau^{-1} \alpha)(\tau) = \int_0^\tau \alpha(s)\,ds - \int_0^1 \bigl(\int_0^u
\alpha(s)\,ds\bigr)\,du$. -/
def periodicZeroMeanPrimitive (α : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..τ, α s) - ∫ u in (0 : ℝ)..1, (∫ s in (0 : ℝ)..u, α s)

lemma periodicZeroMeanPrimitive_def (α : ℝ → ℝ) (τ : ℝ) :
    periodicZeroMeanPrimitive α τ =
      (∫ s in (0 : ℝ)..τ, α s) - ∫ u in (0 : ℝ)..1, (∫ s in (0 : ℝ)..u, α s) := by rfl

/-- Fundamental theorem of calculus for `periodicZeroMeanPrimitive`: for continuous $\alpha$,
$(\partial_\tau^{-1} \alpha)'(\tau) = \alpha(\tau)$. -/
theorem hasDerivAt_periodicZeroMeanPrimitive {α : ℝ → ℝ} (hα : Continuous α) (τ : ℝ) :
    HasDerivAt (periodicZeroMeanPrimitive α) (α τ) τ := by
  have hint : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, α s) (α τ) τ :=
    intervalIntegral.integral_hasDerivAt_right (hα.intervalIntegrable 0 τ)
      (hα.stronglyMeasurableAtFilter volume (𝓝 τ)) hα.continuousAt
  have heq : periodicZeroMeanPrimitive α =
      fun x ↦ (∫ s in (0 : ℝ)..x, α s) - ∫ u in (0 : ℝ)..1, (∫ s in (0 : ℝ)..u, α s) :=
    funext (periodicZeroMeanPrimitive_def α)
  rw [heq]
  exact hint.sub_const (∫ u in (0 : ℝ)..1, (∫ s in (0 : ℝ)..u, α s))

/-- Every continuous function $\alpha$ has zero unit-period mean under `periodicZeroMeanPrimitive`:
$\int_0^1 (\partial_\tau^{-1} \alpha)(\tau)\,d\tau = 0$. -/
theorem integral_periodicZeroMeanPrimitive_eq_zero {α : ℝ → ℝ} (hα : Continuous α) :
    ∫ τ in (0 : ℝ)..1, periodicZeroMeanPrimitive α τ = 0 := by
  have hprim_cont : Continuous (fun τ ↦ ∫ s in (0 : ℝ)..τ, α s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hα.intervalIntegrable a b) 0
  simp_rw [periodicZeroMeanPrimitive_def]
  rw [intervalIntegral.integral_sub (hprim_cont.intervalIntegrable 0 1) intervalIntegrable_const]
  simp

/-- If $\alpha$ is continuous, $1$-periodic, and mean-zero on $[0, 1]$, then
`periodicZeroMeanPrimitive α` is $1$-periodic. -/
theorem periodic_periodicZeroMeanPrimitive {α : ℝ → ℝ} (hα : Continuous α)
    (hper : Function.Periodic α 1) (hmean : ∫ s in (0 : ℝ)..1, α s = 0) :
    Function.Periodic (periodicZeroMeanPrimitive α) 1 := by
  intro τ
  rw [periodicZeroMeanPrimitive_def, periodicZeroMeanPrimitive_def, sub_left_inj]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hα.intervalIntegrable 0 τ) (hα.intervalIntegrable τ (τ + 1))).symm
  have hshift : ∫ s in τ..(τ + 1), α s = ∫ s in (0 : ℝ)..1, α s := by
    simpa [zero_add] using hper.intervalIntegral_add_eq τ 0
  rw [hsplit, hshift, hmean, add_zero]

/-- Localized iterated material antiderivative expansion
$\mathfrak{a}_{j_0}(x, t) = \sum_{j=0}^{j_0 - 1} (-1)^j \tau_a^{j+1} \alpha_{j+1}(t / \tau_a)\,
(D_t^j a)(x, t)$. -/
def iterMaterialPrimitive (v : Vec3 → ℝ → Vec3) (τ_a : ℝ) (α : ℕ → ℝ → ℝ) (j_0 : ℕ)
    (a : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range j_0,
    (-1 : ℝ) ^ j * τ_a ^ (j + 1) * α (j + 1) (t / τ_a) * ((transportDeriv v)^[j] a) x t

lemma iterMaterialPrimitive_def (v : Vec3 → ℝ → Vec3) (τ_a : ℝ) (α : ℕ → ℝ → ℝ) (j_0 : ℕ)
    (a : Vec3 → ℝ → ℝ) :
    iterMaterialPrimitive v τ_a α j_0 a = fun x t ↦
      ∑ j ∈ Finset.range j_0,
        (-1 : ℝ) ^ j * τ_a ^ (j + 1) * α (j + 1) (t / τ_a) * ((transportDeriv v)^[j] a) x t := by
  rfl

@[simp, grind =] lemma iterMaterialPrimitive_apply (v : Vec3 → ℝ → Vec3) (τ_a : ℝ) (α : ℕ → ℝ → ℝ)
    (j_0 : ℕ) (a : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    iterMaterialPrimitive v τ_a α j_0 a x t =
      ∑ j ∈ Finset.range j_0,
        (-1 : ℝ) ^ j * τ_a ^ (j + 1) * α (j + 1) (t / τ_a) * ((transportDeriv v)^[j] a) x t := by
  rfl

private lemma transportDeriv_temporal_profile_mul (v : Vec3 → ℝ → Vec3) (τ_a : ℝ)
    {φ φ' : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    {g : Vec3 → ℝ → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) (c : ℝ) (x : Vec3) (t : ℝ) :
    transportDeriv v (fun y s ↦ c * φ (s / τ_a) * g y s) x t =
      c * τ_a⁻¹ * φ' (t / τ_a) * g x t + c * φ (t / τ_a) * transportDeriv v g x t := by
  have hscale : HasDerivAt (fun s : ℝ ↦ s / τ_a) τ_a⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const τ_a⁻¹
  have hφ_t : HasDerivAt (fun s : ℝ ↦ c * φ (s / τ_a)) (c * (φ' (t / τ_a) * τ_a⁻¹)) t :=
    ((hφ (t / τ_a)).comp t hscale).const_mul c
  have hg_t := hasDerivAt_timeSlice_c1 hg x t
  have hdt : timeDeriv (fun y s ↦ c * φ (s / τ_a) * g y s) x t =
      c * (φ' (t / τ_a) * τ_a⁻¹) * g x t + c * φ (t / τ_a) * timeDeriv g x t := by
    rw [timeDeriv_apply]
    exact (hφ_t.mul hg_t).deriv
  have hg_x : DifferentiableAt ℝ (fun y ↦ g y t) x :=
    (hg.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  have hpd (k : Fin 3) :
      partialDeriv3D k (fun y ↦ c * φ (t / τ_a) * g y t) x =
        c * φ (t / τ_a) * partialDeriv3D k (fun y ↦ g y t) x := by
    rw [partialDeriv3D_apply, fderiv_const_mul hg_x, smul_apply, smul_eq_mul,
      ← partialDeriv3D_apply]
  simp only [transportDeriv_apply, dirDerivSpace3D_apply, hdt, hpd, smul_eq_mul, Fin.sum_univ_three]
  ring

private lemma transportDeriv_sum_range (v : Vec3 → ℝ → Vec3) (F : ℕ → Vec3 → ℝ → ℝ) (x : Vec3)
    (t : ℝ) :
    ∀ m : ℕ,
      (∀ j < m, DifferentiableAt ℝ (fun s ↦ F j x s) t) →
      (∀ j < m, DifferentiableAt ℝ (fun y ↦ F j y t) x) →
      DifferentiableAt ℝ (fun s ↦ ∑ j ∈ Finset.range m, F j x s) t ∧
      DifferentiableAt ℝ (fun y ↦ ∑ j ∈ Finset.range m, F j y t) x ∧
      transportDeriv v (fun y s ↦ ∑ j ∈ Finset.range m, F j y s) x t =
        ∑ j ∈ Finset.range m, transportDeriv v (F j) x t
  | 0, _, _ => by
      refine ⟨?_, ?_, ?_⟩
      · simp
      · simp
      · simp [transportDeriv_apply, timeDeriv_apply, dirDerivSpace3D_apply, partialDeriv3D_apply]
  | m + 1, ht, hx => by
      obtain ⟨hG_t, hG_x, htr_G⟩ := transportDeriv_sum_range v F x t m
        (fun j hj ↦ ht j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hx j (Nat.lt_succ_of_lt hj))
      have hFm_t : DifferentiableAt ℝ (fun s ↦ F m x s) t := ht m (Nat.lt_succ_self m)
      have hFm_x : DifferentiableAt ℝ (fun y ↦ F m y t) x := hx m (Nat.lt_succ_self m)
      let G : Vec3 → ℝ → ℝ := fun y s ↦ ∑ j ∈ Finset.range m, F j y s
      have hsum_eq : (fun y s ↦ ∑ j ∈ Finset.range (m + 1), F j y s) =
          fun y s ↦ G y s + F m y s := by
        ext y s; exact Finset.sum_range_succ (fun j ↦ F j y s) m
      refine ⟨?_, ?_, ?_⟩
      · simpa [G, Finset.sum_range_succ] using hG_t.fun_add hFm_t
      · simpa [G, Finset.sum_range_succ] using hG_x.fun_add hFm_x
      · rw [hsum_eq, Finset.sum_range_succ, ← htr_G]
        have hdt : timeDeriv (fun y s ↦ G y s + F m y s) x t =
            timeDeriv G x t + timeDeriv (F m) x t := by
          simp only [timeDeriv_apply, G]
          exact (hG_t.hasDerivAt.add hFm_t.hasDerivAt).deriv
        have hpd (k : Fin 3) :
            partialDeriv3D k (fun y ↦ G y t + F m y t) x =
              partialDeriv3D k (fun y ↦ G y t) x + partialDeriv3D k (fun y ↦ F m y t) x := by
          rw [partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
            fderiv_fun_add hG_x hFm_x, add_apply]
        simp only [transportDeriv_apply, dirDerivSpace3D_apply, hdt, hpd, smul_add,
          Finset.sum_add_distrib]
        abel

/-- **Exact telescoping material-derivative identity**: for $n \in \mathbb{N}$, $\tau_a \ne 0$,
a primitive chain $\alpha_{j+1}' = \alpha_j$ ($0 \le j \le n$), and $D_t^j a \in C^1$
($0 \le j \le n$),
$D_t(\mathfrak{a}_{n+1})(x, t) = \alpha_0(t / \tau_a)\,a(x, t) + (-1)^n \tau_a^{n+1}
\alpha_{n+1}(t / \tau_a)\,(D_t^{n+1} a)(x, t)$. -/
theorem transportDeriv_iterMaterialPrimitive (v : Vec3 → ℝ → Vec3) {τ_a : ℝ} (hτ : τ_a ≠ 0)
    (α : ℕ → ℝ → ℝ) (n : ℕ) (hα : ∀ j ≤ n, ∀ s, HasDerivAt (α (j + 1)) (α j s) s)
    {a : Vec3 → ℝ → ℝ} (ha : ∀ j ≤ n, ContDiff ℝ 1 (Function.uncurry ((transportDeriv v)^[j] a)))
    (x : Vec3) (t : ℝ) :
    transportDeriv v (iterMaterialPrimitive v τ_a α (n + 1) a) x t =
      α 0 (t / τ_a) * a x t +
        (-1 : ℝ) ^ n * τ_a ^ (n + 1) * α (n + 1) (t / τ_a) *
          ((transportDeriv v)^[n + 1] a) x t := by
  let term (j : ℕ) : Vec3 → ℝ → ℝ := fun y s ↦
    (-1 : ℝ) ^ j * τ_a ^ (j + 1) * α (j + 1) (s / τ_a) * ((transportDeriv v)^[j] a) y s
  have hscale : HasDerivAt (fun s : ℝ ↦ s / τ_a) τ_a⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const τ_a⁻¹
  have hterm_t : ∀ j < n + 1, DifferentiableAt ℝ (fun s ↦ term j x s) t := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp hj
    have h1 : DifferentiableAt ℝ (fun s ↦ (-1 : ℝ) ^ j * τ_a ^ (j + 1) * α (j + 1) (s / τ_a)) t :=
      (((hα j hj' (t / τ_a)).comp t hscale).const_mul _).differentiableAt
    have h2 : DifferentiableAt ℝ (fun s ↦ ((transportDeriv v)^[j] a) x s) t :=
      ((ha j hj').comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t
    exact h1.fun_mul h2
  have hterm_x : ∀ j < n + 1, DifferentiableAt ℝ (fun y ↦ term j y t) x := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp hj
    have h2 : DifferentiableAt ℝ (fun y ↦ ((transportDeriv v)^[j] a) y t) x :=
      ((ha j hj').comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
    exact h2.const_mul ((-1 : ℝ) ^ j * τ_a ^ (j + 1) * α (j + 1) (t / τ_a))
  have hlin := (transportDeriv_sum_range v term x t (n + 1) hterm_t hterm_x).2.2
  rw [iterMaterialPrimitive_def, hlin]
  let ψ (j : ℕ) : ℝ := (-1 : ℝ) ^ j * τ_a ^ j * α j (t / τ_a) * ((transportDeriv v)^[j] a) x t
  have hstep : ∀ j ∈ Finset.range (n + 1), transportDeriv v (term j) x t = ψ j - ψ (j + 1) := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have htr := transportDeriv_temporal_profile_mul v τ_a (hα j hj') (ha j hj')
      ((-1 : ℝ) ^ j * τ_a ^ (j + 1)) x t
    dsimp [term] at htr ⊢
    rw [htr]
    have hiter : transportDeriv v ((transportDeriv v)^[j] a) x t =
        ((transportDeriv v)^[j + 1] a) x t := by
      rw [Function.iterate_succ_apply']
    have hpow_tau : τ_a ^ (j + 1) * τ_a⁻¹ = τ_a ^ j := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hτ, mul_one]
    dsimp [ψ]
    rw [hiter]
    calc
      (-1 : ℝ) ^ j * τ_a ^ (j + 1) * τ_a⁻¹ * α j (t / τ_a) * ((transportDeriv v)^[j] a) x t +
          (-1 : ℝ) ^ j * τ_a ^ (j + 1) * α (j + 1) (t / τ_a) *
            ((transportDeriv v)^[j + 1] a) x t
        = (-1 : ℝ) ^ j * (τ_a ^ (j + 1) * τ_a⁻¹) * α j (t / τ_a) *
            ((transportDeriv v)^[j] a) x t -
          (-1 : ℝ) ^ (j + 1) * τ_a ^ (j + 1) * α (j + 1) (t / τ_a) *
            ((transportDeriv v)^[j + 1] a) x t := by
          rw [pow_succ (-1 : ℝ) j]
          ring
      _ = (-1 : ℝ) ^ j * τ_a ^ j * α j (t / τ_a) * ((transportDeriv v)^[j] a) x t -
          (-1 : ℝ) ^ (j + 1) * τ_a ^ (j + 1) * α (j + 1) (t / τ_a) *
            ((transportDeriv v)^[j + 1] a) x t := by
          rw [hpow_tau]
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub' ψ (n + 1)]
  dsimp [ψ]
  rw [pow_succ (-1 : ℝ) n]
  simp only [pow_zero, one_mul]
  ring

/-! ### 4. Magnetic Field Lines and Two-Way Directional Increment Bounds -/

/-- A curve $\Gamma : \mathbb{R} \to \mathbb{R}^3$ is an integral curve (magnetic field line) of
$B$ at physical time $t$ if $\Gamma'(s) = B(\Gamma(s), t)$ for all $s \in \mathbb{R}$. -/
def IsMagneticFieldLine (B : Vec3 → ℝ → Vec3) (t : ℝ) (Γ : ℝ → Vec3) : Prop :=
  ∀ s : ℝ, HasDerivAt Γ (B (Γ s) t) s

lemma isMagneticFieldLine_def (B : Vec3 → ℝ → Vec3) (t : ℝ) (Γ : ℝ → Vec3) :
    IsMagneticFieldLine B t Γ = ∀ s : ℝ, HasDerivAt Γ (B (Γ s) t) s := by rfl

@[simp, grind =] lemma isMagneticFieldLine_iff (B : Vec3 → ℝ → Vec3) (t : ℝ) (Γ : ℝ → Vec3) :
    IsMagneticFieldLine B t Γ ↔ ∀ s : ℝ, HasDerivAt Γ (B (Γ s) t) s := Iff.rfl

/-- **Chain rule along a magnetic field line**: if $\Gamma$ is a magnetic field line of $B$ at time
$t$ and $y \mapsto g(y, t)$ is differentiable at $\Gamma(s)$, then $u \mapsto g(\Gamma(u), t)$ has
derivative $(D_B g)(\Gamma(s), t)$ at $s$, without requiring spatial differentiability of $B$. -/
theorem hasDerivAt_comp_magneticFieldLine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Vec3 → ℝ → Vec3} {t : ℝ} {Γ : ℝ → Vec3} (hΓ : IsMagneticFieldLine B t Γ)
    {g : Vec3 → ℝ → F} {s : ℝ} (hg : DifferentiableAt ℝ (fun y ↦ g y t) (Γ s)) :
    HasDerivAt (fun u ↦ g (Γ u) t) (magneticDeriv B g (Γ s) t) s := by
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt s (hΓ s)
  have hdecomp : B (Γ s) t = ∑ k : Fin 3, B (Γ s) t k • basisVec3D k := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three, basisVec3D_apply]
    fin_cases i <;> simp
  have hval : fderiv ℝ (fun y ↦ g y t) (Γ s) (B (Γ s) t) = magneticDeriv B g (Γ s) t := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    simp only [ContinuousLinearMap.map_smul, magneticDeriv_apply, dirDerivSpace3D_apply,
      partialDeriv3D_apply]
  rwa [hval] at hcomp

/-- **Two-way directional increment bound along a magnetic field line**: if $\Gamma$ is a magnetic
field line of $B$ at time $t$, $y \mapsto g(y, t)$ is everywhere differentiable, $\|g(x, t)\| \le
M_0$, and $\|(D_B g)(x, t)\| \le M_B$, then
$\|g(\Gamma(s), t) - g(\Gamma(r), t)\| \le \min(2 M_0,\, M_B |s - r|)$ for all $s, r \in
\mathbb{R}$. -/
theorem norm_sub_comp_magneticFieldLine_le_min {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Vec3 → ℝ → Vec3} {t : ℝ} {Γ : ℝ → Vec3} (hΓ : IsMagneticFieldLine B t Γ)
    {g : Vec3 → ℝ → F} (hg : ∀ x : Vec3, DifferentiableAt ℝ (fun y ↦ g y t) x)
    {M₀ M_B : ℝ} (hM₀ : ∀ x : Vec3, ‖g x t‖ ≤ M₀)
    (hMB : ∀ x : Vec3, ‖magneticDeriv B g x t‖ ≤ M_B) (s r : ℝ) :
    ‖g (Γ s) t - g (Γ r) t‖ ≤ min (2 * M₀) (M_B * |s - r|) := by
  refine le_min ?_ ?_
  · calc
      ‖g (Γ s) t - g (Γ r) t‖ ≤ ‖g (Γ s) t‖ + ‖g (Γ r) t‖ := norm_sub_le _ _
      _ ≤ M₀ + M₀ := add_le_add (hM₀ (Γ s)) (hM₀ (Γ r))
      _ = 2 * M₀ := by ring
  · let φ : ℝ → F := fun u ↦ g (Γ u) t
    let φ' : ℝ → F := fun u ↦ magneticDeriv B g (Γ u) t
    have hφ : ∀ u : ℝ, HasDerivAt φ (φ' u) u :=
      fun u ↦ hasDerivAt_comp_magneticFieldLine hΓ (hg (Γ u))
    have hbd : ∀ u : ℝ, ‖φ' u‖ ≤ M_B := fun u ↦ hMB (Γ u)
    rcases le_total r s with hrs | hsr
    · have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (a := r) (b := s)
        (fun u _ ↦ (hφ u).hasDerivWithinAt) (fun u _ ↦ hbd u) s ⟨hrs, le_rfl⟩
      have habs : |s - r| = s - r := abs_of_nonneg (sub_nonneg.mpr hrs)
      simpa [φ, habs] using hseg
    · have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (a := s) (b := r)
        (fun u _ ↦ (hφ u).hasDerivWithinAt) (fun u _ ↦ hbd u) r ⟨hsr, le_rfl⟩
      have habs : |s - r| = r - s := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsr)]
      rw [norm_sub_rev]
      simpa [φ, habs] using hseg

/-- **Non-vacuity witness**: the straight horizontal line $\Gamma(s) = s\,e_2$ is a non-constant
integral curve of `beltramiMagneticField` at every time $t \in \mathbb{R}$. -/
theorem beltrami_isMagneticFieldLine_witness (t : ℝ) :
    IsMagneticFieldLine beltramiMagneticField t (fun s ↦ s • basisVec3D 1) ∧
      ((1 : ℝ) • basisVec3D 1 : Vec3) ≠ (0 : ℝ) • basisVec3D 1 := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · have hB_eq : beltramiMagneticField (s • basisVec3D 1) t = basisVec3D 1 := by
      ext i
      have hs2 : (s • basisVec3D 1 : Vec3) 2 = 0 := by simp [basisVec3D_apply]
      fin_cases i
      · simp [beltramiMagneticField_apply_zero, hs2, basisVec3D_apply]
      · simp [beltramiMagneticField_apply_one, hs2, basisVec3D_apply]
      · simp [beltramiMagneticField_apply_two, basisVec3D_apply]
    rw [hB_eq]
    simpa using (hasDerivAt_id s).smul_const (basisVec3D 1)
  · intro h
    have h1 := congrArg (fun v : Vec3 ↦ v 1) h
    simp [basisVec3D_apply] at h1

end IdealMHD
