module

public import PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.PolygonalElement
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weak Functions, Discrete Weak Gradients, and Commuting Projections

This module develops the functional-analytic and polynomial-space framework of Weak Galerkin
(WG) finite element methods on simple planar polygonal elements `T : PolygonalElement N`:

1. **Weak functions & vector polynomial test spaces**:
   `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.WeakFunction`
   representing interior-boundary function pairs `v = {v_0, v_b}`, the canonical trace embedding
   `WeakFunction.ofFun`, the vector-valued polynomial space `vecPolySubmodule r`
   ($[P_r(\mathbb{R}^2)]^2$), the elementwise $L^2(T^\circ)$ inner product `cellVecInner`, and the
   inner-product cell space `VecPolyCell T hne r`.
2. **Continuous weak gradient pairing & discrete weak gradient operator**:
   `weakGradPairing T v φ` implementing $-(v_0, \nabla \cdot \boldsymbol{\varphi})_{T^\circ} +
   \langle v_b, \boldsymbol{\varphi} \cdot \mathbf{n} \rangle_{\partial T}$, and the discrete weak
   gradient `discreteWeakGrad hne r v : VecPolyCell T hne r` defined via orthonormal basis
   expansion in $L^2(T^\circ)$ with uniqueness (`eq_discreteWeakGrad`), linearity
   (`discreteWeakGrad_add`, `discreteWeakGrad_smul`), the integration-by-parts identity
   `inner_discreteWeakGrad_eq_grad_add_boundary`, and the commuting $L^2$-projection identity
   `discreteWeakGrad_ofFun_eq_proj` ($\nabla_{w,r,T}\{u, u|_{\partial T}\} = Q_r \nabla u$).

## Main declarations

* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.WeakFunction`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.WeakFunction.ofFun`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.vecPolySubmodule`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.vecPolyEquivProd`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.cellVecInner`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.cellVecNormSq`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.gradVec`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.divVec`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.VecPolyCell`.
* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.weakGradPairing`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.IsWeakGradIntegrable`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.discreteWeakGrad`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.inner_discreteWeakGrad_eq`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.eq_discreteWeakGrad`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.discreteWeakGrad_zero`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.discreteWeakGrad_add`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.discreteWeakGrad_smul`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.integral_divVec_eq_sum_edgeIntegral`,
  `inner_discreteWeakGrad_eq_grad_add_boundary`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.discreteWeakGrad_ofFun_eq_proj`.
-/

public section

open _root_.FiniteElement

namespace PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin

open MeasureTheory Set
open scoped InnerProductSpace

/-! ### 1. Weak Function Space and Vector Polynomial Test Space -/

/-- A weak function `v = {v_0, v_b}` on a planar polygonal element, consisting of an interior
scalar component `val₀` on `T°` and an independent boundary scalar component `valB` on `∂T`. -/
@[ext]
structure WeakFunction where
  /-- Interior scalar component `v_0` on `T°`. -/
  val₀ : Vec2 → ℝ
  /-- Boundary scalar component `v_b` on `∂T`. -/
  valB : Vec2 → ℝ

namespace WeakFunction

instance instZero : Zero WeakFunction where
  zero := ⟨0, 0⟩

instance instAdd : Add WeakFunction where
  add u v := ⟨u.val₀ + v.val₀, u.valB + v.valB⟩

instance instNeg : Neg WeakFunction where
  neg u := ⟨-u.val₀, -u.valB⟩

instance instSub : Sub WeakFunction where
  sub u v := ⟨u.val₀ - v.val₀, u.valB - v.valB⟩

instance instSMul : SMul ℝ WeakFunction where
  smul c u := ⟨c • u.val₀, c • u.valB⟩

@[simp, grind =]
theorem zero_val₀ : (0 : WeakFunction).val₀ = 0 := rfl

@[simp, grind =]
theorem zero_valB : (0 : WeakFunction).valB = 0 := rfl

@[simp, grind =]
theorem add_val₀ (u v : WeakFunction) : (u + v).val₀ = u.val₀ + v.val₀ := rfl

@[simp, grind =]
theorem add_valB (u v : WeakFunction) : (u + v).valB = u.valB + v.valB := rfl

@[simp, grind =]
theorem neg_val₀ (u : WeakFunction) : (-u).val₀ = -u.val₀ := rfl

@[simp, grind =]
theorem neg_valB (u : WeakFunction) : (-u).valB = -u.valB := rfl

@[simp, grind =]
theorem sub_val₀ (u v : WeakFunction) : (u - v).val₀ = u.val₀ - v.val₀ := rfl

@[simp, grind =]
theorem sub_valB (u v : WeakFunction) : (u - v).valB = u.valB - v.valB := rfl

@[simp, grind =]
theorem smul_val₀ (c : ℝ) (u : WeakFunction) : (c • u).val₀ = c • u.val₀ := rfl

@[simp, grind =]
theorem smul_valB (c : ℝ) (u : WeakFunction) : (c • u).valB = c • u.valB := rfl

instance instAddCommGroup : AddCommGroup WeakFunction where
  add_assoc a b c := by ext x <;> simp [add_assoc]
  zero_add a := by ext x <;> simp
  add_zero a := by ext x <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x <;> simp
  add_comm a b := by ext x <;> simp [add_comm]
  sub_eq_add_neg a b := by ext x <;> simp [sub_eq_add_neg]

instance instModule : Module ℝ WeakFunction where
  one_smul a := by ext x <;> simp
  mul_smul c d a := by ext x <;> simp <;> ring
  smul_zero c := by ext x <;> simp
  smul_add c a b := by ext x <;> simp <;> ring
  add_smul c d a := by ext x <;> simp <;> ring
  zero_smul a := by ext x <;> simp

/-- Canonical embedding `u ↦ {u, u}` identifying a classical function `u` with the weak function
whose interior and boundary components both equal `u`. -/
@[expose] def ofFun (u : Vec2 → ℝ) : WeakFunction :=
  ⟨u, u⟩

theorem ofFun_def (u : Vec2 → ℝ) : ofFun u = ⟨u, u⟩ := rfl

@[simp, grind =]
theorem ofFun_val₀ (u : Vec2 → ℝ) : (ofFun u).val₀ = u := rfl

@[simp, grind =]
theorem ofFun_valB (u : Vec2 → ℝ) : (ofFun u).valB = u := rfl

@[simp]
theorem ofFun_zero : ofFun 0 = 0 := rfl

theorem ofFun_add (u v : Vec2 → ℝ) : ofFun (u + v) = ofFun u + ofFun v := rfl

theorem ofFun_smul (c : ℝ) (u : Vec2 → ℝ) : ofFun (c • u) = c • ofFun u := rfl

end WeakFunction

/-- Submodule `[P_r(ℝ²)]^2` of vector-valued polynomial functions on `Vec2` of total degree at
most `r` in each coordinate. -/
noncomputable def vecPolySubmodule (r : ℕ) : Submodule ℝ (Vec2 → Vec2) where
  carrier := {φ | (fun x ↦ φ x 0) ∈ Module.polyFunSubmodule Vec2 r ∧
    (fun x ↦ φ x 1) ∈ Module.polyFunSubmodule Vec2 r}
  zero_mem' := ⟨(Module.polyFunSubmodule Vec2 r).zero_mem,
    (Module.polyFunSubmodule Vec2 r).zero_mem⟩
  add_mem' hφ hψ :=
    ⟨(Module.polyFunSubmodule Vec2 r).add_mem hφ.1 hψ.1,
      (Module.polyFunSubmodule Vec2 r).add_mem hφ.2 hψ.2⟩
  smul_mem' c {_} hφ :=
    ⟨(Module.polyFunSubmodule Vec2 r).smul_mem c hφ.1,
      (Module.polyFunSubmodule Vec2 r).smul_mem c hφ.2⟩

theorem mem_vecPolySubmodule_iff {r : ℕ} {φ : Vec2 → Vec2} :
    φ ∈ vecPolySubmodule r ↔
      (fun x ↦ φ x 0) ∈ Module.polyFunSubmodule Vec2 r ∧
      (fun x ↦ φ x 1) ∈ Module.polyFunSubmodule Vec2 r := by rfl

/-- Linear equivalence between `vecPolySubmodule r` and
`Module.polyFunSubmodule Vec2 r × Module.polyFunSubmodule Vec2 r`. -/
noncomputable def vecPolyEquivProd (r : ℕ) :
    vecPolySubmodule r ≃ₗ[ℝ]
      Module.polyFunSubmodule Vec2 r × Module.polyFunSubmodule Vec2 r where
  toFun φ := ⟨⟨fun x ↦ φ.1 x 0, φ.2.1⟩, ⟨fun x ↦ φ.1 x 1, φ.2.2⟩⟩
  invFun p := ⟨fun x ↦ !₂[p.1.1 x, p.2.1 x], by
    have h0 : (fun x ↦ (!₂[p.1.1 x, p.2.1 x] : Vec2) 0) = p.1.1 := funext fun _ ↦ rfl
    have h1 : (fun x ↦ (!₂[p.1.1 x, p.2.1 x] : Vec2) 1) = p.2.1 := funext fun _ ↦ rfl
    exact ⟨h0 ▸ p.1.2, h1 ▸ p.2.2⟩⟩
  left_inv φ := by
    ext x i
    fin_cases i <;> rfl
  right_inv p := by
    ext x <;> rfl
  map_add' _ _ := by
    ext x <;> rfl
  map_smul' _ _ := by
    ext x <;> rfl

instance instFiniteDimensionalVecPolySubmodule (r : ℕ) :
    FiniteDimensional ℝ (vecPolySubmodule r) :=
  LinearEquiv.finiteDimensional (vecPolyEquivProd r).symm

/-- Euclidean gradient vector field `∇u(x) = (∂₀ u(x), ∂₁ u(x))` of a scalar function `u`. -/
@[expose] noncomputable def gradVec (u : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  !₂[fderiv ℝ u x (EuclideanSpace.single 0 1), fderiv ℝ u x (EuclideanSpace.single 1 1)]

theorem gradVec_def (u : Vec2 → ℝ) (x : Vec2) :
    gradVec u x =
      !₂[fderiv ℝ u x (EuclideanSpace.single 0 1), fderiv ℝ u x (EuclideanSpace.single 1 1)] := rfl

/-- Scalar divergence `∇ · φ(x) = ∂₀ φ₀(x) + ∂₁ φ₁(x)` of a vector field `φ : Vec2 → Vec2`. -/
@[expose] noncomputable def divVec (φ : Vec2 → Vec2) (x : Vec2) : ℝ :=
  fderiv ℝ (fun y ↦ φ y 0) x (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ φ y 1) x (EuclideanSpace.single 1 1)

theorem divVec_def (φ : Vec2 → Vec2) (x : Vec2) :
    divVec φ x =
      fderiv ℝ (fun y ↦ φ y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ φ y 1) x (EuclideanSpace.single 1 1) := rfl

section CellInner

variable {N : ℕ}

/-- Elementwise $L^2(T^\circ)$ vector inner product `(φ, ψ)_{T°} = ∫_{T°} ⟪φ(x), ψ(x)⟫ dx`. -/
@[expose] noncomputable def cellVecInner (T : PolygonalElement N) (φ ψ : Vec2 → Vec2) : ℝ :=
  ∫ x in T.interiorSet, ⟪φ x, ψ x⟫_ℝ

theorem cellVecInner_def (T : PolygonalElement N) (φ ψ : Vec2 → Vec2) :
    cellVecInner T φ ψ = ∫ x in T.interiorSet, ⟪φ x, ψ x⟫_ℝ := rfl

/-- Squared elementwise $L^2(T^\circ)$ vector norm `‖φ‖_{T°}^2 = ∫_{T°} ‖φ(x)‖^2 dx`. -/
@[expose] noncomputable def cellVecNormSq (T : PolygonalElement N) (φ : Vec2 → Vec2) : ℝ :=
  ∫ x in T.interiorSet, ‖φ x‖ ^ 2

theorem cellVecNormSq_def (T : PolygonalElement N) (φ : Vec2 → Vec2) :
    cellVecNormSq T φ = ∫ x in T.interiorSet, ‖φ x‖ ^ 2 := rfl

theorem cellVecInner_self_eq_normSq (T : PolygonalElement N) (φ : Vec2 → Vec2) :
    cellVecInner T φ φ = cellVecNormSq T φ := by
  simp [cellVecInner_def, cellVecNormSq_def]

theorem cellVecInner_comm (T : PolygonalElement N) (φ ψ : Vec2 → Vec2) :
    cellVecInner T φ ψ = cellVecInner T ψ φ := by
  simp only [cellVecInner_def, real_inner_comm]

theorem cellVecInner_nonneg_self (T : PolygonalElement N) (φ : Vec2 → Vec2) :
    0 ≤ cellVecInner T φ φ := by
  rw [cellVecInner_self_eq_normSq, cellVecNormSq_def]
  exact setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun x _ ↦ sq_nonneg _

theorem cellVecInner_eq_zero_iff_of_nonempty {T : PolygonalElement N}
    (hne : T.interiorSet.Nonempty) {r : ℕ} {φ : vecPolySubmodule r} :
    cellVecInner T φ.1 φ.1 = 0 ↔ φ = 0 := by
  constructor
  · intro h0
    rw [cellVecInner_self_eq_normSq, cellVecNormSq_def] at h0
    have hcont0 : Continuous (fun x ↦ φ.1 x 0) :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule φ.2.1).1.continuous
    have hcont1 : Continuous (fun x ↦ φ.1 x 1) :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule φ.2.2).1.continuous
    have hcont_norm : Continuous (fun x ↦ ‖φ.1 x‖ ^ 2) := by
      have heq : (fun x ↦ ‖φ.1 x‖ ^ 2) = fun x ↦ (φ.1 x 0) ^ 2 + (φ.1 x 1) ^ 2 := by
        ext x
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq]
      rw [heq]
      exact (hcont0.pow 2).add (hcont1.pow 2)
    have hint : IntegrableOn (fun x ↦ ‖φ.1 x‖ ^ 2) T.interiorSet volume :=
      hcont_norm.continuousOn.integrableOn_compact T.isBounded_interiorSet.isCompact_closure
        |>.mono_set subset_closure
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint).mp h0
    have hzero_on : ∀ x ∈ T.interiorSet, ‖φ.1 x‖ ^ 2 = 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' T.isOpen_interiorSet.measurableSet] at hae
      intro x hx
      by_contra hne0
      have hpos : 0 < ‖φ.1 x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne0)
      have hopen : IsOpen (T.interiorSet ∩ {y | 0 < ‖φ.1 y‖ ^ 2}) :=
        T.isOpen_interiorSet.inter (isOpen_lt continuous_const hcont_norm)
      have hmeas_pos : 0 < volume (T.interiorSet ∩ {y | 0 < ‖φ.1 y‖ ^ 2}) :=
        hopen.measure_pos volume ⟨x, hx, hpos⟩
      have hsub_null : T.interiorSet ∩ {y | 0 < ‖φ.1 y‖ ^ 2} ⊆
          {y | ¬(y ∈ T.interiorSet → ‖φ.1 y‖ ^ 2 = 0)} := fun y hy h ↦ hy.2.ne' (h hy.1)
      exact hmeas_pos.ne' (measure_mono_null hsub_null (ae_iff.mp hae))
    have hint_int : (interior T.interiorSet).Nonempty := by
      rwa [T.isOpen_interiorSet.interior_eq]
    have h0_comp0 : (fun x ↦ φ.1 x 0) = 0 :=
      polyFunSubmodule_eq_zero_of_eqOn_zero hint_int φ.2.1 fun x hx ↦ by
        have h := hzero_on x hx
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simp only [Real.norm_eq_abs, sq_abs] at h
        nlinarith [sq_nonneg (φ.1 x 0), sq_nonneg (φ.1 x 1)]
    have h0_comp1 : (fun x ↦ φ.1 x 1) = 0 :=
      polyFunSubmodule_eq_zero_of_eqOn_zero hint_int φ.2.2 fun x hx ↦ by
        have h := hzero_on x hx
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simp only [Real.norm_eq_abs, sq_abs] at h
        nlinarith [sq_nonneg (φ.1 x 0), sq_nonneg (φ.1 x 1)]
    ext x i
    fin_cases i
    · exact congrFun h0_comp0 x
    · exact congrFun h0_comp1 x
  · rintro rfl
    simp [cellVecInner_def]

end CellInner

/-! ### 2. Continuous Weak Gradient Pairing and Discrete Weak Gradient -/

section DiscreteWeakGrad

variable {N : ℕ}

/-- Weak gradient pairing functional on a polygonal element `T`:
`-(v_0, ∇ · φ)_{T°} + ⟨v_b, φ · n⟩_{∂T}`. -/
noncomputable def weakGradPairing (T : PolygonalElement N) (v : WeakFunction)
    (φ : Vec2 → Vec2) : ℝ :=
  -(∫ x in T.interiorSet, v.val₀ x * divVec φ x) +
    ∑ i : Fin N, edgeIntegral T.poly i (fun x ↦ v.valB x * ⟪φ x, T.outNormal i⟫_ℝ)

theorem weakGradPairing_def (T : PolygonalElement N) (v : WeakFunction) (φ : Vec2 → Vec2) :
    weakGradPairing T v φ =
      -(∫ x in T.interiorSet, v.val₀ x * divVec φ x) +
        ∑ i : Fin N, edgeIntegral T.poly i (fun x ↦ v.valB x * ⟪φ x, T.outNormal i⟫_ℝ) := by rfl

/-- Integrability of `v = {v_0, v_b}` on `T` ensuring `weakGradPairing T v` is linear in smooth
and polynomial vector test functions. -/
structure IsWeakGradIntegrable (T : PolygonalElement N) (v : WeakFunction) : Prop where
  /-- `v_0` is integrable on `T°`. -/
  integrable_val₀ : IntegrableOn v.val₀ T.interiorSet volume
  /-- `v_b` is interval-integrable along every edge of `T`. -/
  intervalIntegrable_valB : ∀ i : Fin N,
    IntervalIntegrable (fun t ↦ v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i)))
      volume 0 1

private lemma vec2_eq_basis_sum (w : Vec2) :
    w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

private lemma continuous_of_coords {Φ : Vec2 → Vec2}
    (h0 : Continuous (fun x ↦ Φ x 0)) (h1 : Continuous (fun x ↦ Φ x 1)) :
    Continuous Φ := by
  have heq : Φ = fun x ↦ (Φ x 0) • EuclideanSpace.single 0 1 +
      (Φ x 1) • EuclideanSpace.single 1 1 :=
    funext fun x ↦ vec2_eq_basis_sum (Φ x)
  rw [heq]
  exact (h0.smul continuous_const).add (h1.smul continuous_const)

private lemma contDiff_of_coords {Φ : Vec2 → Vec2}
    (h0 : ContDiff ℝ 1 (fun x ↦ Φ x 0)) (h1 : ContDiff ℝ 1 (fun x ↦ Φ x 1)) :
    ContDiff ℝ 1 Φ := by
  have heq : Φ = fun x ↦ (Φ x 0) • EuclideanSpace.single 0 1 +
      (Φ x 1) • EuclideanSpace.single 1 1 :=
    funext fun x ↦ vec2_eq_basis_sum (Φ x)
  rw [heq]
  exact (h0.smul contDiff_const).add (h1.smul contDiff_const)

private lemma continuous_vecPoly {r : ℕ} (φ : vecPolySubmodule r) : Continuous φ.1 :=
  continuous_of_coords
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule φ.2.1).1.continuous
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule φ.2.2).1.continuous

private lemma continuous_divVec_vecPoly {r : ℕ} (φ : vecPolySubmodule r) :
    Continuous (divVec φ.1) := by
  have hd0 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule φ.2.1).2
  have hd1 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule φ.2.2).2
  unfold divVec
  exact (hd0.clm_apply continuous_const).add (hd1.clm_apply continuous_const)

private lemma divVec_add_vecPoly {r : ℕ} (φ ψ : vecPolySubmodule r) (x : Vec2) :
    divVec (φ.1 + ψ.1) x = divVec φ.1 x + divVec ψ.1 x := by
  have hd0 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule φ.2.1).1 x
  have he0 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule ψ.2.1).1 x
  have hd1 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule φ.2.2).1 x
  have he1 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule ψ.2.2).1 x
  simp only [divVec_def, Pi.add_apply]
  have h0 : fderiv ℝ (fun y ↦ φ.1 y 0 + ψ.1 y 0) x =
      fderiv ℝ (fun y ↦ φ.1 y 0) x + fderiv ℝ (fun y ↦ ψ.1 y 0) x := fderiv_add hd0 he0
  have h1 : fderiv ℝ (fun y ↦ φ.1 y 1 + ψ.1 y 1) x =
      fderiv ℝ (fun y ↦ φ.1 y 1) x + fderiv ℝ (fun y ↦ ψ.1 y 1) x := fderiv_add hd1 he1
  change fderiv ℝ (fun y ↦ φ.1 y 0 + ψ.1 y 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ φ.1 y 1 + ψ.1 y 1) x (EuclideanSpace.single 1 1) = _
  rw [h0, h1, add_apply, add_apply]
  ring

private lemma divVec_smul_vecPoly {r : ℕ} (c : ℝ) (φ : vecPolySubmodule r) (x : Vec2) :
    divVec (c • φ.1) x = c * divVec φ.1 x := by
  have hd0 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule φ.2.1).1 x
  have hd1 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule φ.2.2).1 x
  simp only [divVec_def, Pi.smul_apply]
  have h0 : fderiv ℝ (fun y ↦ c • φ.1 y 0) x = c • fderiv ℝ (fun y ↦ φ.1 y 0) x :=
    fderiv_const_smul hd0 c
  have h1 : fderiv ℝ (fun y ↦ c • φ.1 y 1) x = c • fderiv ℝ (fun y ↦ φ.1 y 1) x :=
    fderiv_const_smul hd1 c
  change fderiv ℝ (fun y ↦ c • φ.1 y 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ c • φ.1 y 1) x (EuclideanSpace.single 1 1) = _
  rw [h0, h1, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The weak gradient pairing of `v` as an `ℝ`-linear functional on `vecPolySubmodule r`. -/
noncomputable def weakGradLinearMap (T : PolygonalElement N) {v : WeakFunction}
    (hv : IsWeakGradIntegrable T v) (r : ℕ) : vecPolySubmodule r →ₗ[ℝ] ℝ where
  toFun φ := weakGradPairing T v φ.1
  map_add' φ ψ := by
    simp only [weakGradPairing_def, Submodule.coe_add]
    have hdiv_int (χ : vecPolySubmodule r) :
        IntegrableOn (fun x ↦ v.val₀ x * divVec χ.1 x) T.interiorSet volume := by
      have hbdd := (T.isBounded_interiorSet.isCompact_closure.image
        (continuous_divVec_vecPoly χ).norm).bddAbove
      obtain ⟨M, hM⟩ := hbdd
      have hswap : (fun x ↦ v.val₀ x * divVec χ.1 x) = fun x ↦ divVec χ.1 x * v.val₀ x :=
        funext fun x ↦ mul_comm _ _
      rw [hswap]
      refine hv.integrable_val₀.bdd_mul (c := M)
        (continuous_divVec_vecPoly χ).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem T.isOpen_interiorSet.measurableSet] with x hx
      exact hM ⟨x, subset_closure hx, rfl⟩
    have hint0 : (∫ x in T.interiorSet, v.val₀ x * divVec (φ.1 + ψ.1) x) =
        (∫ x in T.interiorSet, v.val₀ x * divVec φ.1 x) +
          (∫ x in T.interiorSet, v.val₀ x * divVec ψ.1 x) := by
      have heq : (fun x ↦ v.val₀ x * divVec (φ.1 + ψ.1) x) =
          fun x ↦ v.val₀ x * divVec φ.1 x + v.val₀ x * divVec ψ.1 x := by
        ext x; rw [divVec_add_vecPoly, mul_add]
      rw [heq, integral_add (hdiv_int φ) (hdiv_int ψ)]
    have hedge (i : Fin N) :
        edgeIntegral T.poly i (fun x ↦ v.valB x * ⟪(φ.1 + ψ.1) x, T.outNormal i⟫_ℝ) =
          edgeIntegral T.poly i (fun x ↦ v.valB x * ⟪φ.1 x, T.outNormal i⟫_ℝ) +
            edgeIntegral T.poly i (fun x ↦ v.valB x * ⟪ψ.1 x, T.outNormal i⟫_ℝ) := by
      have heq : (fun x ↦ v.valB x * ⟪(φ.1 + ψ.1) x, T.outNormal i⟫_ℝ) =
          fun x ↦ v.valB x * ⟪φ.1 x, T.outNormal i⟫_ℝ + v.valB x * ⟪ψ.1 x, T.outNormal i⟫_ℝ := by
        ext x; simp [inner_add_left, mul_add]
      have hint_e (χ : vecPolySubmodule r) :
          IntervalIntegrable
            (fun t ↦ (fun x ↦ v.valB x * ⟪χ.1 x, T.outNormal i⟫_ℝ)
              ((1 - t) • T.poly i + t • T.poly (finRotate N i))) volume 0 1 := by
        have hc : Continuous (fun t : ℝ ↦
            ⟪χ.1 ((1 - t) • T.poly i + t • T.poly (finRotate N i)), T.outNormal i⟫_ℝ) :=
          ((continuous_vecPoly χ).comp
            (((continuous_const.sub continuous_id').smul continuous_const).add
              (continuous_id'.smul continuous_const))).inner continuous_const
        simpa [mul_comm] using (hv.intervalIntegrable_valB i).continuousOn_mul hc.continuousOn
      rw [heq, edgeIntegral_add T.poly i (hint_e φ) (hint_e ψ)]
    rw [hint0]
    simp_rw [hedge, Finset.sum_add_distrib]
    ring
  map_smul' c φ := by
    simp only [weakGradPairing_def, Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
    have h0 : (∫ x in T.interiorSet, v.val₀ x * divVec (c • φ.1) x) =
        c * ∫ x in T.interiorSet, v.val₀ x * divVec φ.1 x := by
      have heq : (fun x ↦ v.val₀ x * divVec (c • φ.1) x) =
          fun x ↦ c * (v.val₀ x * divVec φ.1 x) := by
        ext x; rw [divVec_smul_vecPoly]; ring
      rw [heq, integral_const_mul]
    have he (i : Fin N) :
        edgeIntegral T.poly i (fun x ↦ v.valB x * ⟪(c • φ.1) x, T.outNormal i⟫_ℝ) =
          c * edgeIntegral T.poly i (fun x ↦ v.valB x * ⟪φ.1 x, T.outNormal i⟫_ℝ) := by
      have heq : (fun x ↦ v.valB x * ⟪(c • φ.1) x, T.outNormal i⟫_ℝ) =
          fun x ↦ c * (v.valB x * ⟪φ.1 x, T.outNormal i⟫_ℝ) := by
        ext x; simp [inner_smul_left]; ring
      rw [heq, edgeIntegral_const_mul]
    rw [h0]
    simp_rw [he, ← Finset.mul_sum]
    ring

/-- Vector polynomial space `[P_r(ℝ²)]^2` equipped with the $L^2(T^\circ)$ inner product on a
simple polygonal element `T` with nonempty open interior `hne`. -/
@[ext]
structure VecPolyCell (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (r : ℕ) where
  /-- Underlying vector polynomial function on `Vec2`. -/
  toFun : Vec2 → Vec2
  /-- Membership in `vecPolySubmodule r`. -/
  mem_vecPoly : toFun ∈ vecPolySubmodule r

namespace VecPolyCell

instance instCoeFun (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (r : ℕ) :
    CoeFun (VecPolyCell T hne r) (fun _ ↦ Vec2 → Vec2) where
  coe φ := φ.toFun

instance instZero (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (r : ℕ) :
    Zero (VecPolyCell T hne r) where
  zero := ⟨0, (vecPolySubmodule r).zero_mem⟩

instance instAdd (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (r : ℕ) :
    Add (VecPolyCell T hne r) where
  add φ ψ := ⟨φ.toFun + ψ.toFun, (vecPolySubmodule r).add_mem φ.mem_vecPoly ψ.mem_vecPoly⟩

instance instNeg (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (r : ℕ) :
    Neg (VecPolyCell T hne r) where
  neg φ := ⟨-φ.toFun, (vecPolySubmodule r).neg_mem φ.mem_vecPoly⟩

instance instSub (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (r : ℕ) :
    Sub (VecPolyCell T hne r) where
  sub φ ψ := ⟨φ.toFun - ψ.toFun, (vecPolySubmodule r).sub_mem φ.mem_vecPoly ψ.mem_vecPoly⟩

instance instSMul (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (r : ℕ) :
    SMul ℝ (VecPolyCell T hne r) where
  smul c φ := ⟨c • φ.toFun, (vecPolySubmodule r).smul_mem c φ.mem_vecPoly⟩

@[simp]
theorem zero_apply {T : PolygonalElement N} {hne : T.interiorSet.Nonempty} {r : ℕ}
    (x : Vec2) : (0 : VecPolyCell T hne r) x = 0 := rfl

@[simp]
theorem add_apply {T : PolygonalElement N} {hne : T.interiorSet.Nonempty} {r : ℕ}
    (φ ψ : VecPolyCell T hne r) (x : Vec2) : (φ + ψ) x = φ x + ψ x := rfl

@[simp]
theorem neg_apply {T : PolygonalElement N} {hne : T.interiorSet.Nonempty} {r : ℕ}
    (φ : VecPolyCell T hne r) (x : Vec2) : (-φ) x = -φ x := rfl

@[simp]
theorem sub_apply {T : PolygonalElement N} {hne : T.interiorSet.Nonempty} {r : ℕ}
    (φ ψ : VecPolyCell T hne r) (x : Vec2) : (φ - ψ) x = φ x - ψ x := rfl

@[simp]
theorem smul_apply {T : PolygonalElement N} {hne : T.interiorSet.Nonempty} {r : ℕ}
    (c : ℝ) (φ : VecPolyCell T hne r) (x : Vec2) : (c • φ) x = c • φ x := rfl

instance instAddCommGroup (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (r : ℕ) :
    AddCommGroup (VecPolyCell T hne r) where
  add_assoc a b c := by ext x; simp [add_assoc]
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; simp
  add_comm a b := by ext x; simp [add_comm]
  sub_eq_add_neg a b := by ext x; simp [sub_eq_add_neg]

instance instModule (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (r : ℕ) :
    Module ℝ (VecPolyCell T hne r) where
  one_smul a := by ext x; simp
  mul_smul c d a := by ext x; simp [mul_smul]
  smul_zero c := by ext x; simp
  smul_add c a b := by ext x; simp [smul_add]
  add_smul c d a := by ext x; simp [add_smul]
  zero_smul a := by ext x; simp

/-- View a `VecPolyCell T hne r` as a subtype element of `vecPolySubmodule r`. -/
def toSubmodule (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (r : ℕ) :
    VecPolyCell T hne r ≃ₗ[ℝ] vecPolySubmodule r where
  toFun φ := ⟨φ.toFun, φ.mem_vecPoly⟩
  invFun φ := ⟨φ.1, φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional (T : PolygonalElement N) (hne : T.interiorSet.Nonempty) (r : ℕ) :
    FiniteDimensional ℝ (VecPolyCell T hne r) :=
  LinearEquiv.finiteDimensional (toSubmodule T hne r).symm

/-- Inner product space core on `VecPolyCell T hne r` induced by `cellVecInner T`. -/
@[instance_reducible]
noncomputable def innerProductCore (T : PolygonalElement N)
    (hne : T.interiorSet.Nonempty) (r : ℕ) :
    InnerProductSpace.Core ℝ (VecPolyCell T hne r) where
  inner φ ψ := cellVecInner T φ.toFun ψ.toFun
  conj_inner_symm φ ψ := by simp [cellVecInner_comm]
  re_inner_nonneg φ := by simpa using cellVecInner_nonneg_self T φ.toFun
  definite φ h0 := by
    have hsub : toSubmodule T hne r φ = 0 :=
      (cellVecInner_eq_zero_iff_of_nonempty hne).mp h0
    exact (toSubmodule T hne r).map_eq_zero_iff.mp hsub
  add_left φ₁ φ₂ ψ := by
    simp only [cellVecInner_def]
    have hadd : ∀ x, (φ₁ + φ₂).toFun x = φ₁.toFun x + φ₂.toFun x := fun _ ↦ rfl
    simp_rw [hadd, inner_add_left]
    have hint1 : IntegrableOn (fun x ↦ ⟪φ₁.toFun x, ψ.toFun x⟫_ℝ) T.interiorSet volume :=
      ((continuous_vecPoly ⟨φ₁.toFun, φ₁.mem_vecPoly⟩).inner
        (continuous_vecPoly ⟨ψ.toFun, ψ.mem_vecPoly⟩)).continuousOn.integrableOn_compact
        T.isBounded_interiorSet.isCompact_closure |>.mono_set subset_closure
    have hint2 : IntegrableOn (fun x ↦ ⟪φ₂.toFun x, ψ.toFun x⟫_ℝ) T.interiorSet volume :=
      ((continuous_vecPoly ⟨φ₂.toFun, φ₂.mem_vecPoly⟩).inner
        (continuous_vecPoly ⟨ψ.toFun, ψ.mem_vecPoly⟩)).continuousOn.integrableOn_compact
        T.isBounded_interiorSet.isCompact_closure |>.mono_set subset_closure
    exact integral_add hint1 hint2
  smul_left φ ψ c := by
    simp only [cellVecInner_def]
    have hsmul : ∀ x, (c • φ).toFun x = c • φ.toFun x := fun _ ↦ rfl
    simp_rw [hsmul, inner_smul_left, conj_trivial]
    exact integral_const_mul c _

noncomputable instance instNormedAddCommGroup (T : PolygonalElement N)
    (hne : T.interiorSet.Nonempty) (r : ℕ) :
    NormedAddCommGroup (VecPolyCell T hne r) :=
  (innerProductCore T hne r).toNormedAddCommGroup

noncomputable instance instInnerProductSpace (T : PolygonalElement N)
    (hne : T.interiorSet.Nonempty) (r : ℕ) :
    InnerProductSpace ℝ (VecPolyCell T hne r) :=
  InnerProductSpace.ofCore (innerProductCore T hne r).toCore

theorem inner_eq_cellVecInner {T : PolygonalElement N} {hne : T.interiorSet.Nonempty} {r : ℕ}
    (φ ψ : VecPolyCell T hne r) :
    ⟪φ, ψ⟫_ℝ = cellVecInner T φ.toFun ψ.toFun := by rfl

end VecPolyCell

/-- **Discrete weak gradient operator** `∇_{w,r,T} : WeakFunction → VecPolyCell T hne r`: for any
polygonal element `T` with nonempty interior and polynomial degree `r : ℕ`,
`discreteWeakGrad hne r v` is the unique vector polynomial in `[P_r(ℝ²)]^2` satisfying
`(∇_{w,r,T} v, φ)_{T°} = -(v_0, ∇ · φ)_{T°} + ⟨v_b, φ · n⟩_{∂T}` for all `φ ∈ [P_r(ℝ²)]^2`. -/
noncomputable def discreteWeakGrad {T : PolygonalElement N} (hne : T.interiorSet.Nonempty)
    (r : ℕ) (v : WeakFunction) : VecPolyCell T hne r :=
  let b := stdOrthonormalBasis ℝ (VecPolyCell T hne r)
  ∑ j, weakGradPairing T v (b j).toFun • b j

/-- Characteristic variational identity for `discreteWeakGrad`:
`(∇_{w,r,T} v, φ)_{T°} = weakGradPairing T v φ` for every `φ ∈ VecPolyCell T hne r`. -/
theorem inner_discreteWeakGrad_eq {T : PolygonalElement N} (hne : T.interiorSet.Nonempty)
    (r : ℕ) {v : WeakFunction} (hv : IsWeakGradIntegrable T v) (φ : VecPolyCell T hne r) :
    cellVecInner T (discreteWeakGrad hne r v).toFun φ.toFun = weakGradPairing T v φ.toFun := by
  let b := stdOrthonormalBasis ℝ (VecPolyCell T hne r)
  let f : VecPolyCell T hne r →ₗ[ℝ] ℝ :=
    (weakGradLinearMap T hv r).comp (VecPolyCell.toSubmodule T hne r).toLinearMap
  rw [← VecPolyCell.inner_eq_cellVecInner]
  change ⟪∑ j, f (b j) • b j, φ⟫_ℝ = f φ
  calc ⟪∑ j, f (b j) • b j, φ⟫_ℝ
    _ = ∑ j, f (b j) * ⟪b j, φ⟫_ℝ := by
        simp [sum_inner, real_inner_smul_left]
    _ = ∑ j, f (⟪b j, φ⟫_ℝ • b j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
    _ = f (∑ j, ⟪b j, φ⟫_ℝ • b j) := (map_sum f _ _).symm
    _ = f (∑ j, b.repr φ j • b j) := by
        simp_rw [← b.repr_apply_apply]
    _ = f φ := by rw [b.sum_repr φ]

/-- Uniqueness of the discrete weak gradient: any `g ∈ VecPolyCell T hne r` satisfying the weak
gradient identity against all `φ ∈ VecPolyCell T hne r` equals `discreteWeakGrad hne r v`. -/
theorem eq_discreteWeakGrad {T : PolygonalElement N} (hne : T.interiorSet.Nonempty)
    (r : ℕ) {v : WeakFunction} (hv : IsWeakGradIntegrable T v) (g : VecPolyCell T hne r)
    (hg : ∀ φ : VecPolyCell T hne r, cellVecInner T g.toFun φ.toFun = weakGradPairing T v φ.toFun) :
    g = discreteWeakGrad hne r v := by
  apply ext_inner_right ℝ
  intro φ
  rw [VecPolyCell.inner_eq_cellVecInner, VecPolyCell.inner_eq_cellVecInner,
    hg φ, inner_discreteWeakGrad_eq hne r hv φ]

@[simp]
theorem discreteWeakGrad_zero {T : PolygonalElement N} (hne : T.interiorSet.Nonempty) (r : ℕ) :
    discreteWeakGrad hne r 0 = 0 := by
  simp [discreteWeakGrad, weakGradPairing, edgeIntegral_def]

theorem discreteWeakGrad_add {T : PolygonalElement N} (hne : T.interiorSet.Nonempty)
    (r : ℕ) {u v : WeakFunction}
    (hu : IsWeakGradIntegrable T u) (hv : IsWeakGradIntegrable T v) :
    discreteWeakGrad hne r (u + v) =
      discreteWeakGrad hne r u + discreteWeakGrad hne r v := by
  have huv : IsWeakGradIntegrable T (u + v) :=
    ⟨hu.integrable_val₀.add hv.integrable_val₀,
      fun i ↦ (hu.intervalIntegrable_valB i).add (hv.intervalIntegrable_valB i)⟩
  symm
  refine eq_discreteWeakGrad hne r huv _ fun φ ↦ ?_
  have hlin : cellVecInner T (discreteWeakGrad hne r u + discreteWeakGrad hne r v).toFun φ.toFun =
      cellVecInner T (discreteWeakGrad hne r u).toFun φ.toFun +
        cellVecInner T (discreteWeakGrad hne r v).toFun φ.toFun := by
    rw [← VecPolyCell.inner_eq_cellVecInner, inner_add_left,
      VecPolyCell.inner_eq_cellVecInner, VecPolyCell.inner_eq_cellVecInner]
  rw [hlin, inner_discreteWeakGrad_eq hne r hu φ, inner_discreteWeakGrad_eq hne r hv φ]
  simp only [weakGradPairing_def, WeakFunction.add_val₀, WeakFunction.add_valB, Pi.add_apply]
  have hdiv_int (w : WeakFunction) (hw : IsWeakGradIntegrable T w) :
      IntegrableOn (fun x ↦ w.val₀ x * divVec φ.toFun x) T.interiorSet volume := by
    obtain ⟨M, hM⟩ := (T.isBounded_interiorSet.isCompact_closure.image
      (continuous_divVec_vecPoly ⟨φ.toFun, φ.mem_vecPoly⟩).norm).bddAbove
    have hswap : (fun x ↦ w.val₀ x * divVec φ.toFun x) =
        fun x ↦ divVec φ.toFun x * w.val₀ x :=
      funext fun x ↦ mul_comm _ _
    rw [hswap]
    refine hw.integrable_val₀.bdd_mul (c := M)
      (continuous_divVec_vecPoly ⟨φ.toFun, φ.mem_vecPoly⟩).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem T.isOpen_interiorSet.measurableSet] with x hx
    exact hM ⟨x, subset_closure hx, rfl⟩
  have hint0 : (∫ x in T.interiorSet, (u.val₀ x + v.val₀ x) * divVec φ.toFun x) =
      (∫ x in T.interiorSet, u.val₀ x * divVec φ.toFun x) +
        (∫ x in T.interiorSet, v.val₀ x * divVec φ.toFun x) := by
    have heq : (fun x ↦ (u.val₀ x + v.val₀ x) * divVec φ.toFun x) =
        fun x ↦ u.val₀ x * divVec φ.toFun x + v.val₀ x * divVec φ.toFun x := by
      ext x; ring
    rw [heq, integral_add (hdiv_int u hu) (hdiv_int v hv)]
  have hedge (i : Fin N) :
      edgeIntegral T.poly i (fun x ↦ (u.valB x + v.valB x) * ⟪φ.toFun x, T.outNormal i⟫_ℝ) =
        edgeIntegral T.poly i (fun x ↦ u.valB x * ⟪φ.toFun x, T.outNormal i⟫_ℝ) +
          edgeIntegral T.poly i (fun x ↦ v.valB x * ⟪φ.toFun x, T.outNormal i⟫_ℝ) := by
    have heq : (fun x ↦ (u.valB x + v.valB x) * ⟪φ.toFun x, T.outNormal i⟫_ℝ) =
        fun x ↦ u.valB x * ⟪φ.toFun x, T.outNormal i⟫_ℝ +
          v.valB x * ⟪φ.toFun x, T.outNormal i⟫_ℝ := by
      ext x; ring
    have hint_e (w : WeakFunction) (hw : IsWeakGradIntegrable T w) :
        IntervalIntegrable
          (fun t ↦ (fun x ↦ w.valB x * ⟪φ.toFun x, T.outNormal i⟫_ℝ)
            ((1 - t) • T.poly i + t • T.poly (finRotate N i))) volume 0 1 := by
      have hc : Continuous (fun t : ℝ ↦
          ⟪φ.toFun ((1 - t) • T.poly i + t • T.poly (finRotate N i)), T.outNormal i⟫_ℝ) :=
        ((continuous_vecPoly ⟨φ.toFun, φ.mem_vecPoly⟩).comp
          (((continuous_const.sub continuous_id').smul continuous_const).add
            (continuous_id'.smul continuous_const))).inner continuous_const
      simpa [mul_comm] using (hw.intervalIntegrable_valB i).continuousOn_mul hc.continuousOn
    rw [heq, edgeIntegral_add T.poly i (hint_e u hu) (hint_e v hv)]
  rw [hint0]
  simp_rw [hedge, Finset.sum_add_distrib]
  ring

theorem discreteWeakGrad_smul {T : PolygonalElement N} (hne : T.interiorSet.Nonempty)
    (r : ℕ) (c : ℝ) {v : WeakFunction} (hv : IsWeakGradIntegrable T v) :
    discreteWeakGrad hne r (c • v) = c • discreteWeakGrad hne r v := by
  have hcv : IsWeakGradIntegrable T (c • v) :=
    ⟨hv.integrable_val₀.const_mul c, fun i ↦ (hv.intervalIntegrable_valB i).const_mul c⟩
  symm
  refine eq_discreteWeakGrad hne r hcv _ fun φ ↦ ?_
  have hlin : cellVecInner T (c • discreteWeakGrad hne r v).toFun φ.toFun =
      c * cellVecInner T (discreteWeakGrad hne r v).toFun φ.toFun := by
    rw [← VecPolyCell.inner_eq_cellVecInner, inner_smul_left, RCLike.conj_to_real,
      VecPolyCell.inner_eq_cellVecInner]
  rw [hlin, inner_discreteWeakGrad_eq hne r hv φ]
  simp only [weakGradPairing_def, WeakFunction.smul_val₀, WeakFunction.smul_valB, Pi.smul_apply,
    smul_eq_mul]
  have h0 : (∫ x in T.interiorSet, c * v.val₀ x * divVec φ.toFun x) =
      c * ∫ x in T.interiorSet, v.val₀ x * divVec φ.toFun x := by
    have heq : (fun x ↦ c * v.val₀ x * divVec φ.toFun x) =
        fun x ↦ c * (v.val₀ x * divVec φ.toFun x) := by
      ext x; ring
    rw [heq, integral_const_mul]
  have he (i : Fin N) :
      edgeIntegral T.poly i (fun x ↦ c * v.valB x * ⟪φ.toFun x, T.outNormal i⟫_ℝ) =
        c * edgeIntegral T.poly i (fun x ↦ v.valB x * ⟪φ.toFun x, T.outNormal i⟫_ℝ) := by
    have heq : (fun x ↦ c * v.valB x * ⟪φ.toFun x, T.outNormal i⟫_ℝ) =
        fun x ↦ c * (v.valB x * ⟪φ.toFun x, T.outNormal i⟫_ℝ) := by
      ext x; ring
    rw [heq, edgeIntegral_const_mul]
  rw [h0]
  simp_rw [he, ← Finset.mul_sum]
  ring

/-- Edge-by-edge Gauss–Green divergence formula on a simple polygonal element `T`:
for any `C¹` vector field `Φ : Vec2 → Vec2`,
`∫_{T°} divVec Φ = ∑ i, edgeIntegral T.poly i (⟪Φ ·, n_i⟫)`. -/
theorem integral_divVec_eq_sum_edgeIntegral (T : PolygonalElement N)
    {Φ : Vec2 → Vec2} (hΦ : ContDiff ℝ 1 Φ) :
    (∫ x in T.interiorSet, divVec Φ x) =
      ∑ i : Fin N, edgeIntegral T.poly i (fun x ↦ ⟪Φ x, T.outNormal i⟫_ℝ) := by
  simpa only [divVec_def, PolygonalElement.outNormal_def] using T.gauss_green Φ hΦ

private lemma contDiff_vecPoly {r : ℕ} (φ : vecPolySubmodule r) : ContDiff ℝ 1 φ.1 :=
  contDiff_of_coords
    (analyticOnNhd_of_mem_polyFunSubmodule φ.2.1).contDiff
    (analyticOnNhd_of_mem_polyFunSubmodule φ.2.2).contDiff

private lemma divVec_smul_field {u : Vec2 → ℝ} (hu : ContDiff ℝ 1 u)
    {φ : Vec2 → Vec2} (hφ : ContDiff ℝ 1 φ) (x : Vec2) :
    divVec (fun y ↦ u y • φ y) x = ⟪gradVec u x, φ x⟫_ℝ + u x * divVec φ x := by
  have hu_diff : DifferentiableAt ℝ u x := (hu.differentiable one_ne_zero) x
  have hφ_diff : DifferentiableAt ℝ φ x := (hφ.differentiable one_ne_zero) x
  have hφ0_diff : DifferentiableAt ℝ (fun y ↦ φ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp x hφ_diff
  have hφ1_diff : DifferentiableAt ℝ (fun y ↦ φ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp x hφ_diff
  have hm0 : fderiv ℝ (fun y ↦ u y * φ y 0) x =
      u x • fderiv ℝ (fun y ↦ φ y 0) x + φ x 0 • fderiv ℝ u x :=
    fderiv_mul hu_diff hφ0_diff
  have hm1 : fderiv ℝ (fun y ↦ u y * φ y 1) x =
      u x • fderiv ℝ (fun y ↦ φ y 1) x + φ x 1 • fderiv ℝ u x :=
    fderiv_mul hu_diff hφ1_diff
  simp only [divVec_def, gradVec_def, PiLp.inner_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    RCLike.inner_apply, conj_trivial]
  change fderiv ℝ (fun y ↦ u y * φ y 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ u y * φ y 1) x (EuclideanSpace.single 1 1) = _
  rw [hm0, hm1]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- **Integration-by-parts formula for the discrete weak gradient**: for any `v = {v_0, v_b}` with
`v_0` of class `C¹` and `v_b` edge-integrable,
`(∇_{w,r,T} v, φ)_{T°} = (∇v_0, φ)_{T°} + ⟨v_b - v_0, φ · n⟩_{∂T}` for all `φ ∈ [P_r(ℝ²)]^2`. -/
theorem inner_discreteWeakGrad_eq_grad_add_boundary {T : PolygonalElement N}
    (hne : T.interiorSet.Nonempty) (r : ℕ) {v : WeakFunction}
    (hv₀ : ContDiff ℝ 1 v.val₀)
    (hvB : ∀ i : Fin N,
      IntervalIntegrable (fun t ↦ v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i)))
        volume 0 1)
    (φ : VecPolyCell T hne r) :
    cellVecInner T (discreteWeakGrad hne r v).toFun φ.toFun =
      cellVecInner T (gradVec v.val₀) φ.toFun +
        ∑ i : Fin N, edgeIntegral T.poly i
          (fun x ↦ (v.valB x - v.val₀ x) * ⟪φ.toFun x, T.outNormal i⟫_ℝ) := by
  have hv_int : IsWeakGradIntegrable T v :=
    ⟨hv₀.continuous.continuousOn.integrableOn_compact
      T.isBounded_interiorSet.isCompact_closure |>.mono_set subset_closure, hvB⟩
  rw [inner_discreteWeakGrad_eq hne r hv_int φ, weakGradPairing_def, cellVecInner_def]
  have hprod_cd : ContDiff ℝ 1 (fun y ↦ v.val₀ y • φ.toFun y) :=
    hv₀.smul (contDiff_vecPoly ⟨φ.toFun, φ.mem_vecPoly⟩)
  have hgg := integral_divVec_eq_sum_edgeIntegral T hprod_cd
  have hdiv_split : (∫ x in T.interiorSet, divVec (fun y ↦ v.val₀ y • φ.toFun y) x) =
      (∫ x in T.interiorSet, ⟪gradVec v.val₀ x, φ.toFun x⟫_ℝ) +
        (∫ x in T.interiorSet, v.val₀ x * divVec φ.toFun x) := by
    have heq : (fun x ↦ divVec (fun y ↦ v.val₀ y • φ.toFun y) x) =
        fun x ↦ ⟪gradVec v.val₀ x, φ.toFun x⟫_ℝ + v.val₀ x * divVec φ.toFun x :=
      funext (divVec_smul_field hv₀ (contDiff_vecPoly ⟨φ.toFun, φ.mem_vecPoly⟩))
    have hint1 : IntegrableOn (fun x ↦ ⟪gradVec v.val₀ x, φ.toFun x⟫_ℝ) T.interiorSet volume := by
      have hcg : Continuous (gradVec v.val₀) :=
        continuous_of_coords
          ((hv₀.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          ((hv₀.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      exact (hcg.inner (continuous_vecPoly
        ⟨φ.toFun, φ.mem_vecPoly⟩)).continuousOn.integrableOn_compact
        T.isBounded_interiorSet.isCompact_closure |>.mono_set subset_closure
    have hint2 : IntegrableOn (fun x ↦ v.val₀ x * divVec φ.toFun x) T.interiorSet volume :=
      (hv₀.continuous.mul
        (continuous_divVec_vecPoly ⟨φ.toFun, φ.mem_vecPoly⟩)).continuousOn.integrableOn_compact
        T.isBounded_interiorSet.isCompact_closure |>.mono_set subset_closure
    rw [heq, integral_add hint1 hint2]
  rw [hdiv_split] at hgg
  have hedge_split : (∑ i : Fin N, edgeIntegral T.poly i
      (fun x ↦ ⟪v.val₀ x • φ.toFun x, T.outNormal i⟫_ℝ)) =
      (∑ i : Fin N, edgeIntegral T.poly i (fun x ↦ v.valB x * ⟪φ.toFun x, T.outNormal i⟫_ℝ)) -
        (∑ i : Fin N, edgeIntegral T.poly i
          (fun x ↦ (v.valB x - v.val₀ x) * ⟪φ.toFun x, T.outNormal i⟫_ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : Continuous (fun t : ℝ ↦
        (fun x ↦ v.val₀ x * ⟪φ.toFun x, T.outNormal i⟫_ℝ)
          ((1 - t) • T.poly i + t • T.poly (finRotate N i))) :=
      (hv₀.continuous.comp
        (((continuous_const.sub continuous_id').smul continuous_const).add
          (continuous_id'.smul continuous_const))).mul
        (((continuous_vecPoly ⟨φ.toFun, φ.mem_vecPoly⟩).comp
          (((continuous_const.sub continuous_id').smul continuous_const).add
            (continuous_id'.smul continuous_const))).inner continuous_const)
    have hcb : IntervalIntegrable (fun t : ℝ ↦
        (fun x ↦ v.valB x * ⟪φ.toFun x, T.outNormal i⟫_ℝ)
          ((1 - t) • T.poly i + t • T.poly (finRotate N i))) volume 0 1 := by
      have hcφ : Continuous (fun t : ℝ ↦
          ⟪φ.toFun ((1 - t) • T.poly i + t • T.poly (finRotate N i)), T.outNormal i⟫_ℝ) :=
        ((continuous_vecPoly ⟨φ.toFun, φ.mem_vecPoly⟩).comp
          (((continuous_const.sub continuous_id').smul continuous_const).add
            (continuous_id'.smul continuous_const))).inner continuous_const
      simpa [mul_comm] using (hvB i).continuousOn_mul hcφ.continuousOn
    have hdiff_fn : (fun x ↦ (v.valB x - v.val₀ x) * ⟪φ.toFun x, T.outNormal i⟫_ℝ) =
        fun x ↦ v.valB x * ⟪φ.toFun x, T.outNormal i⟫_ℝ -
          v.val₀ x * ⟪φ.toFun x, T.outNormal i⟫_ℝ :=
      funext fun x ↦ sub_mul _ _ _
    rw [hdiff_fn, edgeIntegral_sub T.poly i hcb (hc.intervalIntegrable (μ := volume) 0 1)]
    simp only [inner_smul_left, conj_trivial]
    ring
  rw [hedge_split] at hgg
  linarith

/-- **Commuting $L^2$-projection identity**: for any `C¹` function `u`, the discrete weak gradient
of `WeakFunction.ofFun u = {u, u|_{\partial T}}` equals the $L^2(T^\circ)$ projection of `∇u` onto
`[P_r(ℝ²)]^2`: `(∇_{w,r,T} {u, u}, φ)_{T°} = (∇u, φ)_{T°}` for all `φ ∈ [P_r(ℝ²)]^2`. -/
theorem discreteWeakGrad_ofFun_eq_proj {T : PolygonalElement N}
    (hne : T.interiorSet.Nonempty) (r : ℕ) {u : Vec2 → ℝ} (hu : ContDiff ℝ 1 u)
    (φ : VecPolyCell T hne r) :
    cellVecInner T (discreteWeakGrad hne r (WeakFunction.ofFun u)).toFun φ.toFun =
      cellVecInner T (gradVec u) φ.toFun := by
  have huB : ∀ i : Fin N,
      IntervalIntegrable (fun t ↦ (WeakFunction.ofFun u).valB
        ((1 - t) • T.poly i + t • T.poly (finRotate N i))) volume 0 1 := by
    intro i
    exact (hu.continuous.comp
      (((continuous_const.sub continuous_id').smul continuous_const).add
        (continuous_id'.smul continuous_const))).intervalIntegrable 0 1
  rw [inner_discreteWeakGrad_eq_grad_add_boundary hne r hu huB φ]
  simp [WeakFunction.ofFun_val₀, WeakFunction.ofFun_valB, edgeIntegral_def]

end DiscreteWeakGrad

end PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin
