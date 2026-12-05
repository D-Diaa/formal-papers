module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesOperators
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev

import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry

/-!
# Continuous Two- and Three-Dimensional Sobolev Stokes Cochain Complexes

Develops continuous 2D and 3D Sobolev Stokes cochain complexes on open subsets of
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)` on canonical `TauCeti.PDE` carriers:
second-order weak partials `w22PartialDerivL` with $L^2$ Schwarz symmetry, constant $H^2$ fields
`constW22`, 2D scalar-to-vector curl `sobolevCurl2DL`, 3D weak curl `sobolevCurlL`, the complete
Hilbert graph space `SobolevH1Curl Ω` (`sobolevH1CurlValL`, `sobolevH1CurlOpL`), $H^2$ gradient
`sobolevGradH2L`, exact cochain identities `sobolevDivL ∘ sobolevCurl2DL = 0`,
`sobolevH1CurlOpL ∘ sobolevGradH2L = 0`, and `sobolevDivL ∘ sobolevH1CurlOpL = 0`, and unit-ball
rigid-rotation and radial-dilation witnesses.

## Main declarations

- **Second-order weak partials**: `FiniteElement.w22PartialDerivL`, `FiniteElement.constW22`,
  `FiniteElement.w1pPartialDerivL_w22PartialDerivL_comm`,
  `FiniteElement.sobolevH1VecValueL_injective`.
- **2D Stokes complex**: `FiniteElement.sobolevCurl2DL`, `FiniteElement.sobolevDivL_sobolevCurl2DL`,
  `FiniteElement.sobolevDivL_comp_sobolevCurl2DL`, `FiniteElement.constW22_mem_ker_sobolevCurl2DL`.
- **3D Stokes complex & $H^1(\mathrm{curl}, \Omega)$**: `FiniteElement.sobolevCurlL`,
  `FiniteElement.sobolevH1CurlSubmodule`, `FiniteElement.SobolevH1Curl`,
  `FiniteElement.sobolevH1CurlValL`, `FiniteElement.sobolevH1CurlOpL`,
  `FiniteElement.sobolevGradH2L`, `FiniteElement.sobolevH1CurlOpL_comp_sobolevGradH2L`,
  `FiniteElement.sobolevDivL_sobolevH1CurlOpL`, `FiniteElement.sobolevDivL_comp_sobolevH1CurlOpL`.
- **Unit-ball witnesses**: `FiniteElement.unitBallOpens3`, `FiniteElement.coordW1p`,
  `FiniteElement.rotationSobolevH1Curl`,
  `FiniteElement.sobolevH1CurlOpL_rotationSobolevH1Curl_ne_zero`,
  `FiniteElement.dilationSobolevH1Vec`,
  `FiniteElement.dilationSobolevH1Vec_notMem_range_sobolevH1CurlOpL`.
-/

public section

noncomputable section

namespace FiniteElement

open Bornology LineDeriv MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

section PiLpHelpers

private theorem piLp2_ext {Y : Type*} {u v : PiLp 2 (fun _ : Fin 2 ↦ Y)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  PiLp.ext fun i ↦ by fin_cases i <;> assumption

private theorem piLp3_ext {Y : Type*} {u v : PiLp 2 (fun _ : Fin 3 ↦ Y)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v :=
  PiLp.ext fun i ↦ by fin_cases i <;> assumption

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

private def piLpMkL {d : ℕ} (T : Fin d → X →L[ℝ] Y) : X →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ T i x
      map_add' := fun x y ↦ PiLp.ext fun i ↦ map_add (T i) x y
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ map_smul (T i) c x }
    (∑ i : Fin d, ‖T i‖) fun x ↦ by
      refine le_of_sq_le_sq ?_
        (mul_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (T i)) (norm_nonneg x))
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
      exact (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (T i x)).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
          (Finset.sum_le_sum fun i _ ↦ (T i).le_opNorm x) 2)

private def withLpProdInlL (A B : Type*) [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B] : A →L[ℝ] WithLp 2 (A × B) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ WithLp.toLp 2 (a, 0)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; simp
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; simp }
    1 fun _ ↦ by simp

end PiLpHelpers

/-! ### 1. Second-Order Weak Partial Derivatives and Constant $H^2$ Functions -/

section SecondOrderPartials

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The `i`-th weak partial derivative `∂_i : W^{2,2}(Ω) →L[ℝ] W^{1,2}(Ω)` on `Ω`. -/
def w22PartialDerivL (i : Fin d) : Wkp volume Ω 2 2 →L[ℝ] W1p volume Ω 2 :=
  wkpLineDerivL (Ω := Ω) 1 (EuclideanSpace.single i (1 : ℝ))

theorem w22PartialDerivL_def (i : Fin d) :
    w22PartialDerivL (Ω := Ω) i = wkpLineDerivL (Ω := Ω) 1 (EuclideanSpace.single i (1 : ℝ)) := by
  rfl

/-- `w1pPartialDerivL i v` is the weak line derivative of `W1p.value v` along `e_i`. -/
theorem hasWeakLineDerivOn_w1pPartialDerivL (i : Fin d) (v : W1p volume Ω 2) :
    HasWeakLineDerivOn volume Ω (W1p.value v) (w1pPartialDerivL i v)
      (EuclideanSpace.single i (1 : ℝ)) := by
  have h1 : HasWeakLineDerivOn volume Ω (W1p.value v)
      (fun x ↦ ⟪W1p.gradient v x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)
      (EuclideanSpace.single i (1 : ℝ)) := by
    simpa only [innerSL_apply_apply] using
      (W1p.hasWeakFDerivOn v).hasWeakLineDerivOn (EuclideanSpace.single i (1 : ℝ))
  exact h1.congr_ae_deriv ((w1pPartialDerivL_apply_ae i v).mono fun _ hx ↦ hx.symm)

/-- `W1p.value (w22PartialDerivL i u)` is the weak derivative of `Wkp.value 2 u` along `e_i`. -/
theorem hasWeakLineDerivOn_w22PartialDerivL (i : Fin d) (u : Wkp volume Ω 2 2) :
    HasWeakLineDerivOn volume Ω (Wkp.value 2 u) (W1p.value (w22PartialDerivL i u))
      (EuclideanSpace.single i (1 : ℝ)) := by
  have h := hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) 1 (EuclideanSpace.single i (1 : ℝ)) u
  rwa [Wkp.value_one (wkpLineDerivL (Ω := Ω) 1 (EuclideanSpace.single i (1 : ℝ)) u)] at h

/-- The $L^2$ value of `w22PartialDerivL i u` agrees with `w1pPartialDerivL i` on `lowerOrder`. -/
@[grind =]
theorem value_w22PartialDerivL (i : Fin d) (u : Wkp volume Ω 2 2) :
    W1p.value (w22PartialDerivL i u) = w1pPartialDerivL i (Wkp.lowerOrder 1 u) := by
  have h1 := hasWeakLineDerivOn_w22PartialDerivL i u; rw [← Wkp.value_lowerOrder_one u] at h1
  exact Lp.ext (h1.ae_eq (hasWeakLineDerivOn_w1pPartialDerivL i (Wkp.lowerOrder 1 u)))

/-- **Schwarz symmetry of second weak partial derivatives in $L^2(\Omega)$**. -/
theorem w1pPartialDerivL_w22PartialDerivL_comm (i j : Fin d) (u : Wkp volume Ω 2 2) :
    w1pPartialDerivL i (w22PartialDerivL j u) = w1pPartialDerivL j (w22PartialDerivL i u) :=
  Lp.ext (((hasWeakLineDerivOn_w22PartialDerivL j u).comm
    (hasWeakLineDerivOn_w1pPartialDerivL i (w22PartialDerivL j u))
    (hasWeakLineDerivOn_w22PartialDerivL i u)).ae_eq
    (hasWeakLineDerivOn_w1pPartialDerivL j (w22PartialDerivL i u)))

/-- If `Wkp.value 2 u` is a.e. constant on `Ω`, then `w22PartialDerivL i u = 0`. -/
theorem w22PartialDerivL_eq_zero_of_value_ae_eq_const (i : Fin d) {u : Wkp volume Ω 2 2} {c : ℝ}
    (hu : (Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c) :
    w22PartialDerivL i u = 0 := by
  symm; rw [w22PartialDerivL_def]
  let z0 : Wkp volume Ω 2 1 := (0 : W1p volume Ω 2)
  refine eq_wkpLineDerivL_of_hasWeakLineDerivOn (d := z0)
    (((hasWeakLineDerivOn_const c).congr_ae hu.symm).congr_ae_deriv ?_)
  rw [show Wkp.value 1 z0 = 0 by
    rw [show z0 = 0 from rfl, ← Wkp.valueL_apply, ContinuousLinearMap.map_zero]]
  exact (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).symm

/-- Constant scalar function `c` viewed in `W^{2,2}(Ω)` on a finite-measure open set `Ω`. -/
def constW22 (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    Wkp volume Ω 2 2 :=
  Wkp.mk 0 (constW1p hfin c : Wkp volume Ω 2 1) 0 <| by
    rw [Wkp.iteratedGradient_zero (constW1p hfin c : Wkp volume Ω 2 1), gradient_constW1p]
    exact (hasWeakFDerivOn_zero.congr_ae (Lp.coeFn_zero _ 2 _).symm).congr_ae_deriv
      (Lp.coeFn_zero _ 2 _).symm

@[simp, grind =]
theorem lowerOrder_constW22 (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    Wkp.lowerOrder 1 (constW22 hfin c) = constW1p hfin c :=
  Wkp.lowerOrder_mk 0 (constW1p hfin c : Wkp volume Ω 2 1) 0 _

@[simp, grind =]
theorem iteratedGradient_constW22 (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (c : ℝ) : Wkp.iteratedGradient 1 (constW22 hfin c) = 0 :=
  Wkp.iteratedGradient_mk 0 (constW1p hfin c : Wkp volume Ω 2 1) 0 _

/-- Almost everywhere on `Ω`, `Wkp.value 2 (constW22 hfin c)` equals `c`. -/
theorem value_constW22_ae (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    (Wkp.value 2 (constW22 hfin c) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c := by
  rw [Wkp.value_succ 1 (constW22 hfin c), lowerOrder_constW22,
    Wkp.value_one (constW1p hfin c : Wkp volume Ω 2 1)]
  exact value_constW1p_ae hfin c

/-- Weak partial derivatives of constant `W^{2,2}(Ω)` functions vanish. -/
@[grind =]
theorem w22PartialDerivL_constW22 (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (i : Fin d) (c : ℝ) : w22PartialDerivL i (constW22 hfin c) = 0 :=
  w22PartialDerivL_eq_zero_of_value_ae_eq_const i (value_constW22_ae hfin c)

/-- `sobolevH1VecValueL : H¹(Ω; ℝ^d) → L²(Ω; ℝ^d)` is injective. -/
theorem sobolevH1VecValueL_injective :
    Function.Injective (sobolevH1VecValueL (Ω := Ω)) := fun _ _ huv ↦
  PiLp.ext fun i ↦ W1p.ext_value <| by
    simpa only [sobolevH1VecValueL_apply] using congrArg (fun w ↦ w i) huv
end SecondOrderPartials

/-! ### 2. Continuous 2D Sobolev Stokes Complex -/
section StokesComplex2D

/-- 2D scalar-to-vector weak curl `curl₂D : W^{2,2}(Ω) →L[ℝ] H¹(Ω; ℝ²)`, `ψ ↦ (∂₁ ψ, -∂₀ ψ)`. -/
def sobolevCurl2DL {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    Wkp volume Ω 2 2 →L[ℝ] SobolevH1Vec Ω :=
  piLpMkL ![w22PartialDerivL (Ω := Ω) 1, -w22PartialDerivL (Ω := Ω) 0]

variable {Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}

theorem sobolevCurl2DL_def (ψ : Wkp volume Ω₂ 2 2) :
    sobolevCurl2DL ψ = WithLp.toLp 2 ![w22PartialDerivL 1 ψ, -w22PartialDerivL 0 ψ] :=
  piLp2_ext (by rfl) (by rfl)

@[simp, grind =]
theorem sobolevCurl2DL_apply_zero (ψ : Wkp volume Ω₂ 2 2) :
    sobolevCurl2DL ψ 0 = w22PartialDerivL 1 ψ := by rfl

@[simp, grind =]
theorem sobolevCurl2DL_apply_one (ψ : Wkp volume Ω₂ 2 2) :
    sobolevCurl2DL ψ 1 = -w22PartialDerivL 0 ψ := by rfl
attribute [local irreducible] sobolevCurl2DL

/-- Pointwise 2D Stokes cochain identity: `div (curl₂D ψ) = 0` in `L²(Ω₂)`. -/
theorem sobolevDivL_sobolevCurl2DL (ψ : Wkp volume Ω₂ 2 2) :
    sobolevDivL (sobolevCurl2DL ψ) = 0 := by
  rw [sobolevDivL_apply, Fin.sum_univ_two, sobolevCurl2DL_apply_zero, sobolevCurl2DL_apply_one,
    map_neg, w1pPartialDerivL_w22PartialDerivL_comm 0 1 ψ, add_neg_cancel]

/-- Operator-level 2D continuous Stokes cochain identity: `div ∘ curl₂D = 0`. -/
theorem sobolevDivL_comp_sobolevCurl2DL :
    (sobolevDivL (Ω := Ω₂)).comp (sobolevCurl2DL (Ω := Ω₂)) = 0 :=
  ContinuousLinearMap.ext sobolevDivL_sobolevCurl2DL

/-- The range of `sobolevCurl2DL` is contained in the kernel of `sobolevDivL`. -/
theorem range_sobolevCurl2DL_le_ker_sobolevDivL :
    (sobolevCurl2DL (Ω := Ω₂)).range ≤ (sobolevDivL (Ω := Ω₂)).ker := by
  rintro _ ⟨ψ, rfl⟩; exact sobolevDivL_sobolevCurl2DL ψ

/-- Any `ψ ∈ W^{2,2}(Ω₂)` a.e. constant on `Ω₂` lies in `(sobolevCurl2DL (Ω := Ω₂)).ker`. -/
theorem mem_ker_sobolevCurl2DL_of_value_ae_eq_const {ψ : Wkp volume Ω₂ 2 2} {c : ℝ}
    (hψ : (Wkp.value 2 ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ c) :
    ψ ∈ (sobolevCurl2DL (Ω := Ω₂)).ker := by
  change sobolevCurl2DL ψ = 0; refine piLp2_ext ?_ ?_
  · rw [sobolevCurl2DL_apply_zero]; exact w22PartialDerivL_eq_zero_of_value_ae_eq_const 1 hψ
  · rw [sobolevCurl2DL_apply_one]; change -w22PartialDerivL 0 ψ = 0
    rw [w22PartialDerivL_eq_zero_of_value_ae_eq_const 0 hψ, neg_zero]

/-- The 2D weak curl vanishes on constant `W^{2,2}(Ω₂)` functions. -/
theorem sobolevCurl2DL_constW22 (hfin : volume (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) < ⊤)
    (c : ℝ) : sobolevCurl2DL (constW22 hfin c) = 0 :=
  mem_ker_sobolevCurl2DL_of_value_ae_eq_const (value_constW22_ae hfin c)

/-- Constant `W^{2,2}(Ω₂)` functions on finite-measure `Ω₂` lie in `(sobolevCurl2DL).ker`. -/
theorem constW22_mem_ker_sobolevCurl2DL
    (hfin : volume (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) < ⊤) (c : ℝ) :
    constW22 hfin c ∈ (sobolevCurl2DL (Ω := Ω₂)).ker :=
  sobolevCurl2DL_constW22 hfin c
end StokesComplex2D

/-! ### 3. Continuous 3D Sobolev Stokes Complex and `SobolevH1Curl` -/

section StokesComplex3D

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}

/-- Weak 3D curl `curl : H¹(Ω; ℝ³) →L[ℝ] L²(Ω; ℝ³)`,
`(∂₁ v₂ - ∂₂ v₁, ∂₂ v₀ - ∂₀ v₂, ∂₀ v₁ - ∂₁ v₀)`. -/
def sobolevCurlL : SobolevH1Vec Ω →L[ℝ]
    PiLp 2 (fun _ : Fin 3 ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :=
  let pr := PiLp.proj 2 (fun _ : Fin 3 ↦ W1p volume Ω 2)
  piLpMkL ![(w1pPartialDerivL 1).comp (pr 2) - (w1pPartialDerivL 2).comp (pr 1),
    (w1pPartialDerivL 2).comp (pr 0) - (w1pPartialDerivL 0).comp (pr 2),
    (w1pPartialDerivL 0).comp (pr 1) - (w1pPartialDerivL 1).comp (pr 0)]

theorem sobolevCurlL_def (v : SobolevH1Vec Ω) :
    sobolevCurlL v = WithLp.toLp 2 ![w1pPartialDerivL 1 (v 2) - w1pPartialDerivL 2 (v 1),
      w1pPartialDerivL 2 (v 0) - w1pPartialDerivL 0 (v 2),
      w1pPartialDerivL 0 (v 1) - w1pPartialDerivL 1 (v 0)] :=
  piLp3_ext (by rfl) (by rfl) (by rfl)

@[simp, grind =]
theorem sobolevCurlL_apply_zero (v : SobolevH1Vec Ω) :
    sobolevCurlL v 0 = w1pPartialDerivL 1 (v 2) - w1pPartialDerivL 2 (v 1) := by rfl

@[simp, grind =]
theorem sobolevCurlL_apply_one (v : SobolevH1Vec Ω) :
    sobolevCurlL v 1 = w1pPartialDerivL 2 (v 0) - w1pPartialDerivL 0 (v 2) := by rfl

@[simp, grind =]
theorem sobolevCurlL_apply_two (v : SobolevH1Vec Ω) :
    sobolevCurlL v 2 = w1pPartialDerivL 0 (v 1) - w1pPartialDerivL 1 (v 0) := by rfl

attribute [local irreducible] sobolevCurlL

/-- The weak 3D curl vanishes on constant `SobolevH1Vec` vector fields. -/
@[simp, grind =]
theorem sobolevCurlL_constW1pVec (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 3))) < ⊤)
    (c : EuclideanSpace ℝ (Fin 3)) : sobolevCurlL (constW1pVec hfin c) = 0 :=
  piLp3_ext (by simp) (by simp) (by simp)

/-- Graph submodule realizing `H¹(curl, Ω) = {v ∈ H¹(Ω; ℝ³) : curl v ∈ H¹(Ω; ℝ³)}` inside
`WithLp 2 (SobolevH1Vec Ω × SobolevH1Vec Ω)` as the kernel of `(v, w) ↦ curl v - value w`. -/
def sobolevH1CurlSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    Submodule ℝ (WithLp 2 (SobolevH1Vec Ω × SobolevH1Vec Ω)) :=
  ((sobolevCurlL (Ω := Ω)).comp (WithLp.fstL 2 ℝ (SobolevH1Vec Ω) (SobolevH1Vec Ω)) -
    (sobolevH1VecValueL (Ω := Ω)).comp (WithLp.sndL 2 ℝ (SobolevH1Vec Ω) (SobolevH1Vec Ω))).ker

theorem sobolevH1CurlSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    sobolevH1CurlSubmodule Ω =
      ((sobolevCurlL (Ω := Ω)).comp (WithLp.fstL 2 ℝ (SobolevH1Vec Ω) (SobolevH1Vec Ω)) -
        (sobolevH1VecValueL (Ω := Ω)).comp
          (WithLp.sndL 2 ℝ (SobolevH1Vec Ω) (SobolevH1Vec Ω))).ker := by rfl

@[simp, grind =]
theorem mem_sobolevH1CurlSubmodule_iff (p : WithLp 2 (SobolevH1Vec Ω × SobolevH1Vec Ω)) :
    p ∈ sobolevH1CurlSubmodule Ω ↔ sobolevCurlL p.fst = sobolevH1VecValueL p.snd := by
  rw [sobolevH1CurlSubmodule_def, LinearMap.mem_ker]
  change sobolevCurlL p.fst - sobolevH1VecValueL p.snd = 0 ↔ _; exact sub_eq_zero

/-- `sobolevH1CurlSubmodule Ω` is closed in `WithLp 2 (SobolevH1Vec Ω × SobolevH1Vec Ω)`. -/
theorem isClosed_sobolevH1CurlSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    IsClosed (sobolevH1CurlSubmodule Ω : Set (WithLp 2 (SobolevH1Vec Ω × SobolevH1Vec Ω))) :=
  ContinuousLinearMap.isClosed_ker _

/-- `sobolevH1CurlSubmodule Ω` is a complete Hilbert space. -/
instance instCompleteSpaceSobolevH1CurlSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    CompleteSpace (sobolevH1CurlSubmodule Ω) :=
  (isClosed_sobolevH1CurlSubmodule Ω).completeSpace_coe

/-- Hilbert space `H¹(curl, Ω) = {v ∈ H¹(Ω; ℝ³) : curl v ∈ H¹(Ω; ℝ³)}` with `ℓ²`-graph norm. -/
abbrev SobolevH1Curl (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : Type :=
  ↥(sobolevH1CurlSubmodule Ω)

/-- Continuous linear field projection `H¹(curl, Ω) →L[ℝ] H¹(Ω; ℝ³)` sending `u` to `u.1.fst`. -/
def sobolevH1CurlValL : SobolevH1Curl Ω →L[ℝ] SobolevH1Vec Ω :=
  (WithLp.fstL 2 ℝ (SobolevH1Vec Ω) (SobolevH1Vec Ω)).comp (sobolevH1CurlSubmodule Ω).subtypeL

theorem sobolevH1CurlValL_def :
    sobolevH1CurlValL (Ω := Ω) = (WithLp.fstL 2 ℝ (SobolevH1Vec Ω) (SobolevH1Vec Ω)).comp
      (sobolevH1CurlSubmodule Ω).subtypeL := by rfl

theorem sobolevH1CurlValL_apply (u : SobolevH1Curl Ω) : sobolevH1CurlValL u = u.1.fst := by rfl

@[simp, grind =]
theorem sobolevH1CurlValL_mk (v w : SobolevH1Vec Ω)
    (h : WithLp.toLp 2 (v, w) ∈ sobolevH1CurlSubmodule Ω) :
    sobolevH1CurlValL ⟨WithLp.toLp 2 (v, w), h⟩ = v := by rfl

/-- Continuous linear `H¹`-valued curl `H¹(curl, Ω) →L[ℝ] H¹(Ω; ℝ³)` sending `u` to `u.1.snd`. -/
def sobolevH1CurlOpL : SobolevH1Curl Ω →L[ℝ] SobolevH1Vec Ω :=
  (WithLp.sndL 2 ℝ (SobolevH1Vec Ω) (SobolevH1Vec Ω)).comp (sobolevH1CurlSubmodule Ω).subtypeL

theorem sobolevH1CurlOpL_def :
    sobolevH1CurlOpL (Ω := Ω) = (WithLp.sndL 2 ℝ (SobolevH1Vec Ω) (SobolevH1Vec Ω)).comp
      (sobolevH1CurlSubmodule Ω).subtypeL := by rfl

theorem sobolevH1CurlOpL_apply (u : SobolevH1Curl Ω) : sobolevH1CurlOpL u = u.1.snd := by rfl

@[simp, grind =]
theorem sobolevH1CurlOpL_mk (v w : SobolevH1Vec Ω)
    (h : WithLp.toLp 2 (v, w) ∈ sobolevH1CurlSubmodule Ω) :
    sobolevH1CurlOpL ⟨WithLp.toLp 2 (v, w), h⟩ = w := by rfl

attribute [local irreducible] sobolevH1CurlSubmodule sobolevH1CurlValL sobolevH1CurlOpL

/-- Compatibility of the lifted `H¹` curl with weak `L²` curl: `value (curl u) = curl (val u)`. -/
theorem sobolevH1VecValueL_sobolevH1CurlOpL (u : SobolevH1Curl Ω) :
    sobolevH1VecValueL (sobolevH1CurlOpL u) = sobolevCurlL (sobolevH1CurlValL u) := by
  rw [sobolevH1CurlOpL_apply, sobolevH1CurlValL_apply]
  exact ((mem_sobolevH1CurlSubmodule_iff u.1).mp u.2).symm

/-- Squared graph norm identity on `SobolevH1Curl Ω`. -/
theorem norm_sobolevH1Curl_sq_eq (u : SobolevH1Curl Ω) :
    ‖u‖ ^ 2 = ‖sobolevH1CurlValL u‖ ^ 2 + ‖sobolevH1CurlOpL u‖ ^ 2 := by
  rw [sobolevH1CurlValL_apply, sobolevH1CurlOpL_apply]; exact WithLp.prod_norm_sq_eq_of_L2 u.1

/-- Two elements of `SobolevH1Curl Ω` are equal as soon as their underlying `H¹` fields agree. -/
@[ext]
theorem SobolevH1Curl.ext {u₁ u₂ : SobolevH1Curl Ω}
    (h : sobolevH1CurlValL u₁ = sobolevH1CurlValL u₂) : u₁ = u₂ := by
  have hop : sobolevH1CurlOpL u₁ = sobolevH1CurlOpL u₂ :=
    sobolevH1VecValueL_injective <| (sobolevH1VecValueL_sobolevH1CurlOpL u₁).trans
      ((congrArg (fun v ↦ sobolevCurlL v) h).trans (sobolevH1VecValueL_sobolevH1CurlOpL u₂).symm)
  rcases u₁ with ⟨⟨⟨v₁, w₁⟩⟩, hu₁⟩; rcases u₂ with ⟨⟨⟨v₂, w₂⟩⟩, hu₂⟩
  have hv := (sobolevH1CurlValL_mk v₁ w₁ hu₁).symm.trans (h.trans (sobolevH1CurlValL_mk v₂ w₂ hu₂))
  have hw :=
    (sobolevH1CurlOpL_mk v₁ w₁ hu₁).symm.trans (hop.trans (sobolevH1CurlOpL_mk v₂ w₂ hu₂))
  subst hv; subst hw; rfl

/-- The field projection `sobolevH1CurlValL : H¹(curl, Ω) → H¹(Ω; ℝ³)` is injective. -/
theorem sobolevH1CurlValL_injective :
    Function.Injective (fun u : SobolevH1Curl Ω ↦ sobolevH1CurlValL u) :=
  fun _ _ ↦ SobolevH1Curl.ext

/-- `v ∈ H¹(Ω; ℝ³)` lifts to `SobolevH1Curl Ω` iff `sobolevCurlL v ∈ range sobolevH1VecValueL`. -/
theorem exists_sobolevH1Curl_iff (v : SobolevH1Vec Ω) :
    (∃ u : SobolevH1Curl Ω, sobolevH1CurlValL u = v) ↔
      sobolevCurlL v ∈ Set.range (sobolevH1VecValueL (Ω := Ω)) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨sobolevH1CurlOpL u, hu ▸ sobolevH1VecValueL_sobolevH1CurlOpL u⟩,
    fun ⟨w, hw⟩ ↦ ?_⟩
  have hmem := (mem_sobolevH1CurlSubmodule_iff (WithLp.toLp 2 (v, w))).mpr hw.symm
  exact ⟨⟨WithLp.toLp 2 (v, w), hmem⟩, sobolevH1CurlValL_mk v w hmem⟩

private theorem gradH2_mem_sobolevH1CurlSubmodule (φ : Wkp volume Ω 2 2) :
    WithLp.toLp 2 (WithLp.toLp 2 fun i : Fin 3 ↦ w22PartialDerivL i φ,
      (0 : SobolevH1Vec Ω)) ∈ sobolevH1CurlSubmodule Ω := by
  rw [mem_sobolevH1CurlSubmodule_iff]
  change sobolevCurlL (WithLp.toLp 2 fun i : Fin 3 ↦ w22PartialDerivL i φ) =
    sobolevH1VecValueL (0 : SobolevH1Vec Ω)
  rw [ContinuousLinearMap.map_zero]; refine piLp3_ext ?_ ?_ ?_
  · rw [sobolevCurlL_apply_zero]
    exact sub_eq_zero.mpr (w1pPartialDerivL_w22PartialDerivL_comm 1 2 φ)
  · rw [sobolevCurlL_apply_one]
    exact sub_eq_zero.mpr (w1pPartialDerivL_w22PartialDerivL_comm 2 0 φ)
  · rw [sobolevCurlL_apply_two]
    exact sub_eq_zero.mpr (w1pPartialDerivL_w22PartialDerivL_comm 0 1 φ)

/-- The 3D weak gradient `∇ : W^{2,2}(Ω) →L[ℝ] H¹(curl, Ω)` sending `φ` to `(∇φ, 0)`. -/
def sobolevGradH2L : Wkp volume Ω 2 2 →L[ℝ] SobolevH1Curl Ω :=
  ((withLpProdInlL (SobolevH1Vec Ω) (SobolevH1Vec Ω)).comp
    (piLpMkL fun i : Fin 3 ↦ w22PartialDerivL (Ω := Ω) i)).codRestrict
    (sobolevH1CurlSubmodule Ω) gradH2_mem_sobolevH1CurlSubmodule

theorem sobolevGradH2L_def (φ : Wkp volume Ω 2 2) :
    (sobolevGradH2L φ : WithLp 2 (SobolevH1Vec Ω × SobolevH1Vec Ω)) =
      WithLp.toLp 2
        (WithLp.toLp 2 ![w22PartialDerivL 0 φ, w22PartialDerivL 1 φ, w22PartialDerivL 2 φ], 0) :=
  WithLp.ofLp_injective 2 (Prod.ext (piLp3_ext (by rfl) (by rfl) (by rfl)) rfl)

attribute [local irreducible] sobolevGradH2L

theorem sobolevH1CurlValL_sobolevGradH2L (φ : Wkp volume Ω 2 2) :
    sobolevH1CurlValL (sobolevGradH2L φ) =
      WithLp.toLp 2 ![w22PartialDerivL 0 φ, w22PartialDerivL 1 φ, w22PartialDerivL 2 φ] := by
  rw [sobolevH1CurlValL_apply, sobolevGradH2L_def]; rfl

@[simp, grind =]
theorem sobolevH1CurlValL_sobolevGradH2L_apply (φ : Wkp volume Ω 2 2) (i : Fin 3) :
    sobolevH1CurlValL (sobolevGradH2L φ) i = w22PartialDerivL i φ := by
  rw [sobolevH1CurlValL_sobolevGradH2L]; fin_cases i <;> rfl

/-- First 3D continuous Stokes cochain identity on elements: `curl (∇φ) = 0` in `H¹(Ω; ℝ³)`. -/
theorem sobolevH1CurlOpL_sobolevGradH2L (φ : Wkp volume Ω 2 2) :
    sobolevH1CurlOpL (sobolevGradH2L φ) = 0 := by
  rw [sobolevH1CurlOpL_apply, sobolevGradH2L_def]; rfl

/-- Operator-level first 3D Stokes cochain identity: `sobolevH1CurlOpL ∘ sobolevGradH2L = 0`. -/
theorem sobolevH1CurlOpL_comp_sobolevGradH2L :
    (sobolevH1CurlOpL (Ω := Ω)).comp (sobolevGradH2L (Ω := Ω)) = 0 :=
  ContinuousLinearMap.ext sobolevH1CurlOpL_sobolevGradH2L

/-- The range of `sobolevGradH2L` is contained in the kernel of `sobolevH1CurlOpL`. -/
theorem range_sobolevGradH2L_le_ker_sobolevH1CurlOpL :
    (sobolevGradH2L (Ω := Ω)).range ≤ (sobolevH1CurlOpL (Ω := Ω)).ker := by
  rintro _ ⟨φ, rfl⟩; exact sobolevH1CurlOpL_sobolevGradH2L φ

/-- The `H²` gradient vanishes on constant `W^{2,2}(Ω)` functions. -/
theorem sobolevGradH2L_constW22 (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 3))) < ⊤)
    (c : ℝ) : sobolevGradH2L (constW22 hfin c) = 0 := by
  apply SobolevH1Curl.ext; rw [ContinuousLinearMap.map_zero]; refine PiLp.ext fun i ↦ ?_
  rw [sobolevH1CurlValL_sobolevGradH2L_apply]; exact w22PartialDerivL_constW22 hfin i c

private theorem integral_testFunction_w1pPartialDerivL {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))} (i : Fin d) (z : W1p volume U 2) (φ : 𝓓(U, ℝ)) :
    ∫ x, (φ : _ → ℝ) x • w1pPartialDerivL i z x =
      -∫ x, ((∂_{EuclideanSpace.single i (1 : ℝ)} φ : 𝓓(U, ℝ)) : _ → ℝ) x • W1p.value z x := by
  have h := (hasWeakLineDerivOn_w1pPartialDerivL i z).integral_lineDeriv_smul_eq_neg_integral_smul φ
  simp only [TestFunction.lineDerivOp_apply] at h ⊢; linarith

private theorem setIntegral_testFunction_eq_integral {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))} (ψ : 𝓓(U, ℝ)) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))), (ψ : _ → ℝ) x • h x =
      ∫ x, (ψ : _ → ℝ) x • h x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm), zero_smul]

private theorem integral_testFunction_lp_sub {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ : 𝓓(U, ℝ)) (f g : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) :
    ∫ x, (ψ : _ → ℝ) x • ((f - g : Lp ℝ 2 _) : _ → ℝ) x =
      (∫ x, (ψ : _ → ℝ) x • f x) - ∫ x, (ψ : _ → ℝ) x • g x := by
  rw [← setIntegral_testFunction_eq_integral ψ, ← setIntegral_testFunction_eq_integral ψ f,
    ← setIntegral_testFunction_eq_integral ψ g,
    ← integral_sub ((ψ.integrable_smul (Lp.locallyIntegrableOn f Fact.out)).integrableOn)
      ((ψ.integrable_smul (Lp.locallyIntegrableOn g Fact.out)).integrableOn)]
  exact integral_congr_ae ((Lp.coeFn_sub f g).mono fun _ hx ↦ by
    dsimp only; rw [hx, Pi.sub_apply, smul_sub])

private theorem integral_testFunction_lp_sum3 {U : Opens (EuclideanSpace ℝ (Fin 3))}
    (ψ : 𝓓(U, ℝ)) (f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∫ x, (ψ : _ → ℝ) x • ((∑ i : Fin 3, f i : Lp ℝ 2 _) : _ → ℝ) x =
      ∑ i : Fin 3, ∫ x, (ψ : _ → ℝ) x • f i x := by
  rw [← setIntegral_testFunction_eq_integral ψ]
  simp_rw [← setIntegral_testFunction_eq_integral ψ (f _)]
  rw [← integral_finsetSum Finset.univ
    fun i _ ↦ (ψ.integrable_smul (Lp.locallyIntegrableOn (f i) Fact.out)).integrableOn]
  exact integral_congr_ae ((Lp.coeFn_fun_finsetSum Finset.univ f).mono fun _ hx ↦ by
    dsimp only; rw [hx, Finset.smul_sum])

private theorem integral_testFunction_w1pPartialDerivL_diff {U : Opens (EuclideanSpace ℝ (Fin 3))}
    (a b c : Fin 3) (w_a v_c v_b : W1p volume U 2)
    (hw : W1p.value w_a = w1pPartialDerivL b v_c - w1pPartialDerivL c v_b) (φ : 𝓓(U, ℝ)) :
    ∫ x, (φ : _ → ℝ) x • w1pPartialDerivL a w_a x =
      (∫ x, ((∂_{EuclideanSpace.single b (1 : ℝ)}
          (∂_{EuclideanSpace.single a (1 : ℝ)} φ) : 𝓓(U, ℝ)) : _ → ℝ) x • W1p.value v_c x) -
      ∫ x, ((∂_{EuclideanSpace.single c (1 : ℝ)}
          (∂_{EuclideanSpace.single a (1 : ℝ)} φ) : 𝓓(U, ℝ)) : _ → ℝ) x • W1p.value v_b x := by
  rw [integral_testFunction_w1pPartialDerivL a w_a φ, hw, integral_testFunction_lp_sub,
    integral_testFunction_w1pPartialDerivL b v_c, integral_testFunction_w1pPartialDerivL c v_b]
  ring

/-- Second 3D continuous Stokes cochain identity on elements: `div (curl u) = 0` in `L²(Ω)`. -/
theorem sobolevDivL_sobolevH1CurlOpL (u : SobolevH1Curl Ω) :
    sobolevDivL (sobolevH1CurlOpL u) = 0 := by
  let v := sobolevH1CurlValL u; let w := sobolevH1CurlOpL u
  have hvw0 : W1p.value (w 0) = w1pPartialDerivL 1 (v 2) - w1pPartialDerivL 2 (v 1) := by
    simpa only [sobolevH1VecValueL_apply, sobolevCurlL_apply_zero] using
      congrArg (fun z ↦ z 0) (sobolevH1VecValueL_sobolevH1CurlOpL u)
  have hvw1 : W1p.value (w 1) = w1pPartialDerivL 2 (v 0) - w1pPartialDerivL 0 (v 2) := by
    simpa only [sobolevH1VecValueL_apply, sobolevCurlL_apply_one] using
      congrArg (fun z ↦ z 1) (sobolevH1VecValueL_sobolevH1CurlOpL u)
  have hvw2 : W1p.value (w 2) = w1pPartialDerivL 0 (v 1) - w1pPartialDerivL 1 (v 0) := by
    simpa only [sobolevH1VecValueL_apply, sobolevCurlL_apply_two] using
      congrArg (fun z ↦ z 2) (sobolevH1VecValueL_sobolevH1CurlOpL u)
  have hweak : HasWeakLineDerivOn volume Ω (0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      (sobolevDivL w : EuclideanSpace ℝ (Fin 3) → ℝ) (EuclideanSpace.single 0 (1 : ℝ)) := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, locallyIntegrableOn_zero, Lp.locallyIntegrableOn _ Fact.out, fun φ ↦ ?_⟩
    simp only [Pi.zero_apply, smul_zero, integral_zero, zero_eq_neg]
    let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    have hcomm : ∀ (a b c : Fin 3),
        (fun x ↦ ((∂_{e a} (∂_{e b} φ) : 𝓓(Ω, ℝ)) : _ → ℝ) x • W1p.value (v c) x) =
          fun x ↦ ((∂_{e b} (∂_{e a} φ) : 𝓓(Ω, ℝ)) : _ → ℝ) x • W1p.value (v c) x :=
      fun a b c ↦ funext fun x ↦ by
        simp only [TestFunction.lineDerivOp_apply, TestFunction.lineDeriv_lineDerivOp_comm φ]
    rw [sobolevDivL_apply, integral_testFunction_lp_sum3, Fin.sum_univ_three,
      integral_testFunction_w1pPartialDerivL_diff 0 1 2 (w 0) (v 2) (v 1) hvw0 φ,
      integral_testFunction_w1pPartialDerivL_diff 1 2 0 (w 1) (v 0) (v 2) hvw1 φ,
      integral_testFunction_w1pPartialDerivL_diff 2 0 1 (w 2) (v 1) (v 0) hvw2 φ,
      hcomm 1 0 2, hcomm 2 0 1, hcomm 2 1 0]
    ring
  exact Lp.ext <| hweak.ae_eq <| hasWeakLineDerivOn_zero.congr_ae_deriv
    (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))).symm

/-- Operator-level second 3D Stokes cochain identity: `sobolevDivL ∘ sobolevH1CurlOpL = 0`. -/
theorem sobolevDivL_comp_sobolevH1CurlOpL :
    (sobolevDivL (Ω := Ω)).comp (sobolevH1CurlOpL (Ω := Ω)) = 0 :=
  ContinuousLinearMap.ext sobolevDivL_sobolevH1CurlOpL

/-- The range of `sobolevH1CurlOpL` is contained in the kernel of `sobolevDivL`. -/
theorem range_sobolevH1CurlOpL_le_ker_sobolevDivL :
    (sobolevH1CurlOpL (Ω := Ω)).range ≤ (sobolevDivL (Ω := Ω)).ker := by
  rintro _ ⟨u, rfl⟩; exact sobolevDivL_sobolevH1CurlOpL u

end StokesComplex3D

/-! ### 4. Concrete Positive and Negative Witnesses on the 3D Open Unit Ball -/

section UnitBallWitnesses

/-- The open Euclidean unit ball `Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1` as an `Opens`. -/
def unitBallOpens3 : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩

theorem unitBallOpens3_def :
    unitBallOpens3 = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ := by rfl

@[simp, grind =]
theorem coe_unitBallOpens3 :
    (unitBallOpens3 : Set (EuclideanSpace ℝ (Fin 3))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by rfl

/-- The 3D open unit ball `unitBallOpens3` is bounded. -/
theorem isBounded_unitBallOpens3 : IsBounded (unitBallOpens3 : Set (EuclideanSpace ℝ (Fin 3))) :=
  Metric.isBounded_ball

/-- The 3D open unit ball `unitBallOpens3` has finite Lebesgue measure. -/
theorem volume_unitBallOpens3_lt_top :
    volume (unitBallOpens3 : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ :=
  isBounded_unitBallOpens3.measure_lt_top

/-- On bounded open `Ω ⊆ ℝ^d`, the `j`-th Cartesian coordinate `x ↦ x j` in `W^{1,2}(Ω)`. -/
def coordW1p {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (j : Fin d) : W1p volume Ω 2 :=
  (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2) hΩ
    (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))).choose

theorem coordW1p_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (j : Fin d) :
    coordW1p hΩ j = (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2) hΩ
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))).choose := by rfl

/-- Almost everywhere on `Ω`, `coordW1p hΩ j` evaluates to `x ↦ x j`. -/
theorem value_coordW1p_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (j : Fin d) :
    (W1p.value (coordW1p hΩ j) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ x j := by
  rw [coordW1p_def]
  filter_upwards [(W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2) hΩ
    (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))).choose_spec.1] with x hx
  rw [hx, innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp

/-- Almost everywhere on `Ω`, `W1p.gradient (coordW1p hΩ j)` equals `e_j`. -/
theorem gradient_coordW1p_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (j : Fin d) :
    (W1p.gradient (coordW1p hΩ j) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ EuclideanSpace.single j (1 : ℝ) := by
  rw [coordW1p_def]
  filter_upwards [(W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2) hΩ
    (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))).choose_spec.2] with x hx
  rw [hx]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm_apply_apply _

@[simp]
theorem w1pPartialDerivL_coordW1p {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i j : Fin d) :
    w1pPartialDerivL i (coordW1p hΩ j) =
      W1p.value (constW1p hΩ.measure_lt_top (if i = j then (1 : ℝ) else 0)) := by
  apply Lp.ext
  filter_upwards [w1pPartialDerivL_apply_ae i (coordW1p hΩ j), gradient_coordW1p_ae hΩ j,
    value_constW1p_ae hΩ.measure_lt_top (if i = j then (1 : ℝ) else 0)] with x h1 h2 h3
  rw [h1, h2, h3, EuclideanSpace.inner_single_right, PiLp.single_apply]; split_ifs <;> simp

private theorem value_constW1p_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    W1p.value (constW1p hfin 0) = 0 := by
  apply Lp.ext
  filter_upwards [value_constW1p_ae hfin 0, Lp.coeFn_zero ℝ 2 _] with x h1 h2; rw [h1, h2]; rfl

private theorem value_constW1p_add {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (a b : ℝ) :
    W1p.value (constW1p hfin a) + W1p.value (constW1p hfin b) =
      W1p.value (constW1p hfin (a + b)) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (W1p.value (constW1p hfin a)) (W1p.value (constW1p hfin b)),
    value_constW1p_ae hfin a, value_constW1p_ae hfin b, value_constW1p_ae hfin (a + b)]
    with x hx ha hb hab
  rw [hx, Pi.add_apply, ha, hb, hab]

/-- Linear rigid-rotation vector field `x ↦ (-x₁, x₀, 0)` in `SobolevH1Vec unitBallOpens3`. -/
def rotationSobolevH1Vec : SobolevH1Vec unitBallOpens3 :=
  WithLp.toLp 2 ![-coordW1p isBounded_unitBallOpens3 1, coordW1p isBounded_unitBallOpens3 0, 0]

theorem rotationSobolevH1Vec_def :
    rotationSobolevH1Vec = WithLp.toLp 2 ![
      -coordW1p isBounded_unitBallOpens3 1, coordW1p isBounded_unitBallOpens3 0, 0] := by rfl

private theorem rotation_apply_zero :
    rotationSobolevH1Vec 0 = -coordW1p isBounded_unitBallOpens3 1 := by
  rw [rotationSobolevH1Vec_def]; rfl

private theorem rotation_apply_one :
    rotationSobolevH1Vec 1 = coordW1p isBounded_unitBallOpens3 0 := by
  rw [rotationSobolevH1Vec_def]; rfl

private theorem rotation_apply_two : rotationSobolevH1Vec 2 = 0 := by
  rw [rotationSobolevH1Vec_def]; rfl

/-- Almost everywhere on `Metric.ball 0 1`, `rotationSobolevH1Vec` evaluates to `(-x 1, x 0, 0)`. -/
theorem value_rotationSobolevH1Vec_ae :
    ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
      sobolevH1VecValueL rotationSobolevH1Vec 0 x = -x 1 ∧
      sobolevH1VecValueL rotationSobolevH1Vec 1 x = x 0 ∧
      sobolevH1VecValueL rotationSobolevH1Vec 2 x = 0 := by
  rw [← coe_unitBallOpens3, sobolevH1VecValueL_apply rotationSobolevH1Vec 0,
    sobolevH1VecValueL_apply rotationSobolevH1Vec 1,
    sobolevH1VecValueL_apply rotationSobolevH1Vec 2, rotation_apply_zero, rotation_apply_one,
    rotation_apply_two, ← W1p.valueL_apply (-coordW1p isBounded_unitBallOpens3 1), map_neg,
    W1p.valueL_apply, ← W1p.valueL_apply (0 : W1p volume unitBallOpens3 2), map_zero]
  filter_upwards [Lp.coeFn_neg (W1p.value (coordW1p isBounded_unitBallOpens3 1)),
    value_coordW1p_ae isBounded_unitBallOpens3 1, value_coordW1p_ae isBounded_unitBallOpens3 0,
    Lp.coeFn_zero ℝ 2 (volume.restrict (unitBallOpens3 : Set (EuclideanSpace ℝ (Fin 3))))]
    with x hneg h1 h0 h0z
  exact ⟨by rw [hneg, Pi.neg_apply, h1], h0, h0z⟩

private theorem sobolevCurlL_rotation_zero :
    sobolevCurlL rotationSobolevH1Vec 0 = sobolevH1VecValueL
      (constW1pVec volume_unitBallOpens3_lt_top (EuclideanSpace.single (2 : Fin 3) (2 : ℝ))) 0 := by
  have hs0 : (EuclideanSpace.single (2 : Fin 3) (2 : ℝ)) 0 = 0 := by simp
  rw [sobolevCurlL_apply_zero, sobolevH1VecValueL_apply, constW1pVec_apply, rotation_apply_two,
    rotation_apply_one, hs0, ContinuousLinearMap.map_zero, w1pPartialDerivL_coordW1p]
  simp [value_constW1p_zero]

private theorem sobolevCurlL_rotation_one :
    sobolevCurlL rotationSobolevH1Vec 1 = sobolevH1VecValueL
      (constW1pVec volume_unitBallOpens3_lt_top (EuclideanSpace.single (2 : Fin 3) (2 : ℝ))) 1 := by
  have hs1 : (EuclideanSpace.single (2 : Fin 3) (2 : ℝ)) 1 = 0 := by simp
  rw [sobolevCurlL_apply_one, sobolevH1VecValueL_apply, constW1pVec_apply, rotation_apply_zero,
    rotation_apply_two, hs1, ContinuousLinearMap.map_neg, ContinuousLinearMap.map_zero,
    w1pPartialDerivL_coordW1p]; simp [value_constW1p_zero]

private theorem sobolevCurlL_rotation_two :
    sobolevCurlL rotationSobolevH1Vec 2 = sobolevH1VecValueL
      (constW1pVec volume_unitBallOpens3_lt_top (EuclideanSpace.single (2 : Fin 3) (2 : ℝ))) 2 := by
  have hs2 : (EuclideanSpace.single (2 : Fin 3) (2 : ℝ)) 2 = 2 := by simp
  rw [sobolevCurlL_apply_two, sobolevH1VecValueL_apply, constW1pVec_apply, rotation_apply_one,
    rotation_apply_zero, hs2, ContinuousLinearMap.map_neg, sub_neg_eq_add,
    w1pPartialDerivL_coordW1p, w1pPartialDerivL_coordW1p]
  simp only [↓reduceIte]
  simpa only [one_add_one_eq_two] using value_constW1p_add volume_unitBallOpens3_lt_top 1 1

/-- The weak curl of `rotationSobolevH1Vec` on the unit ball is the constant vector `(0, 0, 2)`. -/
theorem sobolevCurlL_rotationSobolevH1Vec :
    sobolevCurlL rotationSobolevH1Vec =
      sobolevH1VecValueL
        (constW1pVec volume_unitBallOpens3_lt_top (EuclideanSpace.single (2 : Fin 3) (2 : ℝ))) :=
  piLp3_ext sobolevCurlL_rotation_zero sobolevCurlL_rotation_one sobolevCurlL_rotation_two

/-- **Positive witness on `Metric.ball 0 1`**: the linear rigid-rotation field `(-x₁, x₀, 0)`
lifted to `SobolevH1Curl unitBallOpens3` with curl `(0, 0, 2)`. -/
def rotationSobolevH1Curl : SobolevH1Curl unitBallOpens3 :=
  ⟨WithLp.toLp 2 (rotationSobolevH1Vec,
    constW1pVec volume_unitBallOpens3_lt_top (EuclideanSpace.single (2 : Fin 3) (2 : ℝ))),
    (mem_sobolevH1CurlSubmodule_iff _).mpr sobolevCurlL_rotationSobolevH1Vec⟩

theorem rotationSobolevH1Curl_def :
    (rotationSobolevH1Curl : WithLp 2
      (SobolevH1Vec unitBallOpens3 × SobolevH1Vec unitBallOpens3)) =
      WithLp.toLp 2 (rotationSobolevH1Vec,
        constW1pVec volume_unitBallOpens3_lt_top (EuclideanSpace.single (2 : Fin 3) (2 : ℝ))) := by
  rfl

@[simp]
theorem sobolevH1CurlValL_rotationSobolevH1Curl :
    sobolevH1CurlValL rotationSobolevH1Curl = rotationSobolevH1Vec := by
  rw [sobolevH1CurlValL_apply, rotationSobolevH1Curl_def]; rfl

@[simp]
theorem sobolevH1CurlOpL_rotationSobolevH1Curl :
    sobolevH1CurlOpL rotationSobolevH1Curl =
      constW1pVec volume_unitBallOpens3_lt_top (EuclideanSpace.single (2 : Fin 3) (2 : ℝ)) := by
  rw [sobolevH1CurlOpL_apply, rotationSobolevH1Curl_def]; rfl

private theorem constW1p_unitBallOpens3_ne_zero {c : ℝ} (hc : c ≠ 0) :
    constW1p volume_unitBallOpens3_lt_top c ≠ 0 := fun h0 ↦ by
  have hnorm := norm_constW1p_sq volume_unitBallOpens3_lt_top c
  rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
  have hvol_pos : 0 < (volume (unitBallOpens3 : Set (EuclideanSpace ℝ (Fin 3)))).toReal :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one).ne'
      volume_unitBallOpens3_lt_top.ne
  linarith [mul_pos (sq_pos_of_ne_zero hc) hvol_pos]

/-- `rotationSobolevH1Curl` has nonzero curl `(0, 0, 2)`, and both the field and its curl are
divergence-free. -/
theorem sobolevH1CurlOpL_rotationSobolevH1Curl_ne_zero :
    sobolevH1CurlOpL rotationSobolevH1Curl ≠ 0 ∧
      sobolevDivL (sobolevH1CurlValL rotationSobolevH1Curl) = 0 ∧
      sobolevDivL (sobolevH1CurlOpL rotationSobolevH1Curl) = 0 := by
  refine ⟨fun h0 ↦ constW1p_unitBallOpens3_ne_zero two_ne_zero ?_, ?_,
    sobolevDivL_sobolevH1CurlOpL rotationSobolevH1Curl⟩
  · have h2 := congrArg (fun v : SobolevH1Vec unitBallOpens3 ↦ v 2) h0
    simpa only [sobolevH1CurlOpL_rotationSobolevH1Curl, constW1pVec_apply, PiLp.single_apply,
      ↓reduceIte, PiLp.zero_apply] using h2
  · rw [sobolevH1CurlValL_rotationSobolevH1Curl, sobolevDivL_apply, Fin.sum_univ_three,
      rotationSobolevH1Vec_def]
    change w1pPartialDerivL 0 (-coordW1p isBounded_unitBallOpens3 1) +
        w1pPartialDerivL 1 (coordW1p isBounded_unitBallOpens3 0) + w1pPartialDerivL 2 0 = 0
    rw [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_zero, w1pPartialDerivL_coordW1p,
      w1pPartialDerivL_coordW1p]; simp [value_constW1p_zero]

/-- `SobolevH1Curl unitBallOpens3` is a nontrivial Hilbert space. -/
instance instNontrivialSobolevH1CurlUnitBall : Nontrivial (SobolevH1Curl unitBallOpens3) :=
  ⟨⟨rotationSobolevH1Curl, 0, fun h ↦ sobolevH1CurlOpL_rotationSobolevH1Curl_ne_zero.1 <| by
    rw [h]; exact map_zero (sobolevH1CurlOpL (Ω := unitBallOpens3))⟩⟩

/-- Linear radial-dilation vector field `x ↦ (x₀, x₁, x₂)` in `SobolevH1Vec unitBallOpens3`. -/
def dilationSobolevH1Vec : SobolevH1Vec unitBallOpens3 :=
  WithLp.toLp 2 ![coordW1p isBounded_unitBallOpens3 0, coordW1p isBounded_unitBallOpens3 1,
    coordW1p isBounded_unitBallOpens3 2]

theorem dilationSobolevH1Vec_def :
    dilationSobolevH1Vec = WithLp.toLp 2 ![coordW1p isBounded_unitBallOpens3 0,
      coordW1p isBounded_unitBallOpens3 1, coordW1p isBounded_unitBallOpens3 2] := by rfl

/-- On `Metric.ball 0 1`, `dilationSobolevH1Vec` evaluates a.e. to `(x 0, x 1, x 2)`. -/
theorem value_dilationSobolevH1Vec_ae :
    ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
      sobolevH1VecValueL dilationSobolevH1Vec 0 x = x 0 ∧
      sobolevH1VecValueL dilationSobolevH1Vec 1 x = x 1 ∧
      sobolevH1VecValueL dilationSobolevH1Vec 2 x = x 2 := by
  rw [← coe_unitBallOpens3, sobolevH1VecValueL_apply dilationSobolevH1Vec 0,
    sobolevH1VecValueL_apply dilationSobolevH1Vec 1,
    sobolevH1VecValueL_apply dilationSobolevH1Vec 2, dilationSobolevH1Vec_def]
  filter_upwards [value_coordW1p_ae isBounded_unitBallOpens3 0,
    value_coordW1p_ae isBounded_unitBallOpens3 1,
    value_coordW1p_ae isBounded_unitBallOpens3 2] with x h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- Weak divergence of `dilationSobolevH1Vec` on the unit ball equals the nonzero constant `3`. -/
theorem sobolevDivL_dilationSobolevH1Vec :
    sobolevDivL dilationSobolevH1Vec = W1p.value (constW1p volume_unitBallOpens3_lt_top 3) ∧
      sobolevDivL dilationSobolevH1Vec ≠ 0 := by
  have heq : sobolevDivL dilationSobolevH1Vec =
      W1p.value (constW1p volume_unitBallOpens3_lt_top 3) := by
    rw [sobolevDivL_apply, Fin.sum_univ_three, dilationSobolevH1Vec_def]
    change w1pPartialDerivL 0 (coordW1p isBounded_unitBallOpens3 0) +
        w1pPartialDerivL 1 (coordW1p isBounded_unitBallOpens3 1) +
        w1pPartialDerivL 2 (coordW1p isBounded_unitBallOpens3 2) = _
    rw [w1pPartialDerivL_coordW1p, w1pPartialDerivL_coordW1p, w1pPartialDerivL_coordW1p]
    simp only [↓reduceIte]; rw [value_constW1p_add, value_constW1p_add]; norm_num
  refine ⟨heq, fun h0 ↦ constW1p_unitBallOpens3_ne_zero (by norm_num : (3 : ℝ) ≠ 0) ?_⟩
  exact W1p.ext_value (by rw [← heq, h0, ← W1p.valueL_apply, map_zero])

/-- **Negative witness on `Metric.ball 0 1`**: the linear dilation field `(x₀, x₁, x₂)` in
`SobolevH1Vec unitBallOpens3` has divergence `3 ≠ 0`, hence lies outside
`Set.range sobolevH1CurlOpL`. -/
theorem dilationSobolevH1Vec_notMem_range_sobolevH1CurlOpL :
    dilationSobolevH1Vec ∉ Set.range (sobolevH1CurlOpL (Ω := unitBallOpens3)) := by
  rintro ⟨u, hu⟩
  exact sobolevDivL_dilationSobolevH1Vec.2 (by rw [← hu, sobolevDivL_sobolevH1CurlOpL])
end UnitBallWitnesses
end FiniteElement
end
