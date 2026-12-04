module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import PaperLib.Geometry.Lorentzian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Klainerman Commuting Vector Fields and Flat Tensorial Calculus

This module develops the flat Lorentzian tensor calculus and the algebra of Klainerman commuting
vector fields on `(1 + n)`-dimensional Minkowski space `ℝ × EuclideanSpace ℝ (Fin n)` under
standard Lean axioms:

* Coordinates `coord`, standard basis vectors `basisVec`, spatial radius `spatialRadius`, and
  retarded optical coordinate `retardedQ` on `Spacetime n`.
* The flat Minkowski bilinear form `minkowskiBilinCLM` of signature `(-, +, …, +)` together with
  its bundled smooth nondegenerate metric `minkowskiMetric`, future time orientation
  `minkowskiTimeOrientation`, Lorentzian `(n, 1)` signature `isLorentzianMetric_minkowskiMetric`,
  and global causality `isCausalSpacetime_minkowskiTimeOrientation` on `TauCeti.Manifold`
  carriers.
* Covariant multilinear tensor fields `TensorField n k F`, the flat connection `covDeriv` and
  directional covariant derivative `covDerivDir`, the multilinear evaluation Leibniz rule
  `fderiv_eval_tensorField`, symmetry of second covariant derivatives `covDeriv_covDeriv_swap`,
  and the coordinate Euclidean norm `tensorNorm` with Minkowski triangle inequality and sharp
  Cauchy--Schwarz evaluation bound `norm_eval_le_tensorNorm`.
* The Klainerman generator alphabet `KlainermanGen n` (spacetime translations, Lorentz rotations
  and boosts, and radial scaling), affine vector fields `genVecField`, tensorial and scalar Lie
  derivatives `lieDeriv` and `scalarLieDeriv`, word-iterated Lie derivatives `lieDerivWord` and
  `scalarLieDerivWord`, conformal Killing action `lieDeriv_minkowskiTensor`, exact commutation
  with the flat connection `lieDeriv_covDeriv_comm` and `lieDerivWord_covDeriv_comm`, Lie bracket
  closure `exists_genVecField_lieBracket_closure`, and the mask-indexed ordered subword Leibniz
  rules `lieDerivWord_smul` and `scalarLieDerivWord_mul`.

## Main declarations

* `KlainermanWave.Spacetime`, `KlainermanWave.basisVec`, `KlainermanWave.coord`,
  `KlainermanWave.spatialRadius`, `KlainermanWave.retardedQ`
* `KlainermanWave.minkowskiSign`, `KlainermanWave.loweredCoord`,
  `KlainermanWave.minkowskiBilinCLM`, `KlainermanWave.minkowskiMetric`,
  `KlainermanWave.minkowskiTimeOrientation`, `KlainermanWave.isLorentzianMetric_minkowskiMetric`,
  `KlainermanWave.isCausalSpacetime_minkowskiTimeOrientation`
* `KlainermanWave.TensorVal`, `KlainermanWave.TensorField`, `KlainermanWave.minkowskiTensor`,
  `KlainermanWave.covDerivDir`, `KlainermanWave.covDeriv`,
  `KlainermanWave.fderiv_eval_tensorField`, `KlainermanWave.covDeriv_covDeriv_swap`,
  `KlainermanWave.tensorNormSq`, `KlainermanWave.tensorNorm`,
  `KlainermanWave.tensorNorm_add_le`, `KlainermanWave.norm_eval_le_tensorNorm`
* `KlainermanWave.KlainermanGen`, `KlainermanWave.genVecField`, `KlainermanWave.lieDeriv`,
  `KlainermanWave.lieDerivWord`, `KlainermanWave.scalarLieDeriv`,
  `KlainermanWave.scalarLieDerivWord`, `KlainermanWave.lieDeriv_minkowskiTensor`,
  `KlainermanWave.lieDeriv_covDeriv_comm`, `KlainermanWave.lieDerivWord_covDeriv_comm`,
  `KlainermanWave.covDerivDir_covDerivDir_genVecField`,
  `KlainermanWave.vecFieldBracket`, `KlainermanWave.exists_genVecField_lieBracket_closure`,
  `KlainermanWave.maskSubword`, `KlainermanWave.lieDerivWord_smul`,
  `KlainermanWave.scalarLieDerivWord_mul`
-/

public section

noncomputable section

open Bundle Filter Finset Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace KlainermanWave

/-! ### 1. Spacetime, Standard Basis, Coordinates, and Optical Radius -/

/-- Flat `(1 + n)`-dimensional Minkowski spacetime `ℝ × EuclideanSpace ℝ (Fin n)`, with time
coordinate `p.1 : ℝ` and spatial coordinate `p.2 : EuclideanSpace ℝ (Fin n)`. -/
abbrev Spacetime (n : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin n)

/-- The standard spacetime basis `e_0, e_1, …, e_n` of `Spacetime n`, sending `0` to `(1, 0)` and
`Fin.succ i` to `(0, EuclideanSpace.single i 1)`. -/
def basisVec (n : ℕ) : Fin (n + 1) → Spacetime n :=
  Fin.cases ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
    (fun i ↦ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))

theorem basisVec_def (n : ℕ) :
    basisVec n = Fin.cases ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
      (fun i ↦ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) := by rfl

@[simp]
theorem basisVec_zero (n : ℕ) :
    basisVec n 0 = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) := by rfl

@[simp]
theorem basisVec_succ (n : ℕ) (i : Fin n) :
    basisVec n (Fin.succ i) = ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Every standard basis vector of `Spacetime n` has unit norm. -/
@[simp]
theorem norm_basisVec (n : ℕ) (μ : Fin (n + 1)) : ‖basisVec n μ‖ = 1 := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp [Prod.norm_def]
  · simp [Prod.norm_def, PiLp.norm_single]

/-- Continuous linear coordinate projections `x^0, x^1, …, x^n` on `Spacetime n`. -/
def coord (n : ℕ) : Fin (n + 1) → (Spacetime n →L[ℝ] ℝ) :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)))
    (fun i ↦ (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))))

theorem coord_def (n : ℕ) :
    coord n = Fin.cases (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)))
      (fun i ↦ (EuclideanSpace.proj i).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))) := by rfl

@[simp]
theorem coord_zero_apply {n : ℕ} (p : Spacetime n) : coord n 0 p = p.1 := by rfl

@[simp]
theorem coord_succ_apply {n : ℕ} (i : Fin n) (p : Spacetime n) :
    coord n (Fin.succ i) p = p.2 i := by rfl

/-- Duality between coordinate projections `coord` and standard basis vectors `basisVec`. -/
@[simp]
theorem coord_basisVec {n : ℕ} (μ ν : Fin (n + 1)) :
    coord n μ (basisVec n ν) = if μ = ν then 1 else 0 := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν
  · simp
  · simp [(Fin.succ_ne_zero j).symm]
  · simp [Fin.succ_ne_zero]
  · rcases eq_or_ne i j with rfl | hij <;> simp [Fin.succ_inj, *]

/-- Expansion of any spacetime vector in the standard coordinate basis `basisVec`. -/
theorem spacetime_eq_sum_coord_basisVec {n : ℕ} (p : Spacetime n) :
    ∑ μ : Fin (n + 1), coord n μ p • basisVec n μ = p := by
  rw [Fin.sum_univ_succ]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · ext j
    simp [Prod.snd_sum, Pi.single_apply]

/-- Euclidean spatial radius `r(t, x) = ‖x‖` on `Spacetime n`. -/
def spatialRadius (n : ℕ) (p : Spacetime n) : ℝ := ‖p.2‖

theorem spatialRadius_def (n : ℕ) : spatialRadius n = fun p ↦ ‖p.2‖ := by rfl

@[simp]
theorem spatialRadius_apply {n : ℕ} (p : Spacetime n) : spatialRadius n p = ‖p.2‖ := by rfl

/-- The spatial radius `spatialRadius` is everywhere nonnegative. -/
theorem spatialRadius_nonneg {n : ℕ} (p : Spacetime n) : 0 ≤ spatialRadius n p :=
  norm_nonneg p.2

/-- Retarded optical coordinate `q(t, x) = ‖x‖ - t` measuring signed distance to the outgoing
light cone. -/
def retardedQ (n : ℕ) (p : Spacetime n) : ℝ := ‖p.2‖ - p.1

theorem retardedQ_def (n : ℕ) : retardedQ n = fun p ↦ ‖p.2‖ - p.1 := by rfl

@[simp]
theorem retardedQ_apply {n : ℕ} (p : Spacetime n) : retardedQ n p = ‖p.2‖ - p.1 := by rfl

/-! ### 2. Minkowski Metric and `TauCeti.Manifold` Lorentzian Bridge -/

/-- Diagonal Minkowski signature signs `η_{00} = -1` and `η_{ii} = +1` for `i ≥ 1`. -/
def minkowskiSign (n : ℕ) : Fin (n + 1) → ℝ := Fin.cases (-1) (fun _ ↦ 1)

theorem minkowskiSign_def (n : ℕ) : minkowskiSign n = Fin.cases (-1) (fun _ ↦ 1) := by rfl

@[simp] theorem minkowskiSign_zero {n : ℕ} : minkowskiSign n 0 = -1 := by rfl

@[simp]
theorem minkowskiSign_succ {n : ℕ} (i : Fin n) : minkowskiSign n (Fin.succ i) = 1 := by rfl

@[simp]
theorem minkowskiSign_sq {n : ℕ} (μ : Fin (n + 1)) :
    minkowskiSign n μ * minkowskiSign n μ = 1 := by
  refine Fin.cases ?_ (fun _ ↦ ?_) μ <;> norm_num

/-- Metric-lowered linear coordinates `x_β = η_{ββ} x^β` (`x_0 = -t`, `x_i = x^i`). -/
def loweredCoord (n : ℕ) (β : Fin (n + 1)) : Spacetime n →L[ℝ] ℝ :=
  minkowskiSign n β • coord n β

theorem loweredCoord_def (n : ℕ) (β : Fin (n + 1)) :
    loweredCoord n β = minkowskiSign n β • coord n β := by rfl

@[simp]
theorem loweredCoord_zero_apply {n : ℕ} (p : Spacetime n) : loweredCoord n 0 p = -p.1 := by
  simp [loweredCoord]

@[simp]
theorem loweredCoord_succ_apply {n : ℕ} (i : Fin n) (p : Spacetime n) :
    loweredCoord n (Fin.succ i) p = p.2 i := by
  simp [loweredCoord]

private lemma loweredCoord_basisVec {n : ℕ} (α β : Fin (n + 1)) :
    loweredCoord n α (basisVec n β) = if α = β then minkowskiSign n α else 0 := by
  simp only [loweredCoord, smul_apply, coord_basisVec, smul_eq_mul]
  split_ifs <;> ring

private lemma loweredCoord_basisVec_comm {n : ℕ} (α β : Fin (n + 1)) :
    loweredCoord n α (basisVec n β) = loweredCoord n β (basisVec n α) := by
  rcases eq_or_ne α β with rfl | h
  · rfl
  · simp [loweredCoord_basisVec, h, h.symm]

/-- The flat Minkowski continuous bilinear form `(u, v) ↦ -u^0 v^0 + ⟪u_x, v_x⟫_ℝ` on
`Spacetime n`. -/
def minkowskiBilinCLM (n : ℕ) : Spacetime n →L[ℝ] Spacetime n →L[ℝ] ℝ :=
  ∑ μ : Fin (n + 1), (loweredCoord n μ).smulRight (coord n μ)

theorem minkowskiBilinCLM_def (n : ℕ) :
    minkowskiBilinCLM n = ∑ μ : Fin (n + 1), (loweredCoord n μ).smulRight (coord n μ) := by rfl

/-- Diagonal coordinate sum expansion of `minkowskiBilinCLM`. -/
theorem minkowskiBilinCLM_eq_sum {n : ℕ} (u v : Spacetime n) :
    minkowskiBilinCLM n u v =
      ∑ μ : Fin (n + 1), minkowskiSign n μ * coord n μ u * coord n μ v := by
  simp [minkowskiBilinCLM, loweredCoord, mul_assoc]

@[simp]
theorem minkowskiBilinCLM_apply {n : ℕ} (u v : Spacetime n) :
    minkowskiBilinCLM n u v =
      -u.1 * v.1 + @inner ℝ (EuclideanSpace ℝ (Fin n)) _ u.2 v.2 := by
  rw [minkowskiBilinCLM_eq_sum, Fin.sum_univ_succ, PiLp.inner_apply]
  simp [mul_comm]

/-- Symmetry of the Minkowski bilinear form. -/
theorem minkowskiBilinCLM_comm {n : ℕ} (u v : Spacetime n) :
    minkowskiBilinCLM n u v = minkowskiBilinCLM n v u := by
  simp only [minkowskiBilinCLM_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma minkowskiBilinCLM_basisVec_left {n : ℕ} (μ : Fin (n + 1)) (v : Spacetime n) :
    minkowskiBilinCLM n (basisVec n μ) v = loweredCoord n μ v := by
  rw [minkowskiBilinCLM_eq_sum]
  simp [coord_basisVec, loweredCoord]

/-- Evaluation of `minkowskiBilinCLM` on pairs of standard basis vectors. -/
theorem minkowskiBilinCLM_basisVec {n : ℕ} (μ ν : Fin (n + 1)) :
    minkowskiBilinCLM n (basisVec n μ) (basisVec n ν) =
      if μ = ν then minkowskiSign n μ else 0 := by
  rw [minkowskiBilinCLM_basisVec_left, loweredCoord_basisVec]

/-- The flat Minkowski metric `-dt² + dx²` on `Spacetime n` bundled as a smooth symmetric
nondegenerate metric section on `𝓘(ℝ, Spacetime n)`. -/
def minkowskiMetric (n : ℕ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Spacetime n)) (M := Spacetime n) where
  toContMDiffSection :=
    { toFun := fun p : Spacetime n ↦
        (minkowskiBilinCLM n :
          TangentSpace 𝓘(ℝ, Spacetime n) p →L[ℝ] TangentSpace 𝓘(ℝ, Spacetime n) p →L[ℝ] ℝ)
      contMDiff_toFun := fun p₀ ↦ (contMDiffAt_section_iff p₀).2 <|
        (contMDiffAt_const (c := minkowskiBilinCLM n)).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun p ↦ by
            refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
            let b : TangentSpace 𝓘(ℝ, Spacetime n) p →L[ℝ]
                TangentSpace 𝓘(ℝ, Spacetime n) p →L[ℝ] ℝ := minkowskiBilinCLM n
            change ((trivializationAt (Spacetime n →L[ℝ] Spacetime n →L[ℝ] ℝ)
              (fun y ↦ TangentSpace 𝓘(ℝ, Spacetime n) y →L[ℝ]
                TangentSpace 𝓘(ℝ, Spacetime n) y →L[ℝ] ℝ) p₀)
              ⟨p, b⟩).2 v w = minkowskiBilinCLM n v w
            simp only [hom_trivializationAt_apply]
            rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
            simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
              LinearMap.id_apply]
            have hsymm (u : Spacetime n) :
                (trivializationAt (Spacetime n) (TangentSpace 𝓘(ℝ, Spacetime n)) p₀).symm p u =
                  u := by
              have h := (trivializationAt (Spacetime n) (TangentSpace 𝓘(ℝ, Spacetime n))
                p₀).symm_apply_apply_mk
                (by simp : p ∈ (trivializationAt (Spacetime n)
                  (TangentSpace 𝓘(ℝ, Spacetime n)) p₀).baseSet)
                (u : TangentSpace 𝓘(ℝ, Spacetime n) p)
              rwa [trivializationAt_model_space_apply] at h
            rw [hsymm v, hsymm w]; rfl }
  symm _ := ⟨fun v w ↦ minkowskiBilinCLM_comm v w⟩
  nondegenerate _ := by
    have hleft : ∀ v' : Spacetime n, (∀ w : Spacetime n, minkowskiBilinCLM n v' w = 0) →
        v' = 0 := fun v' hv ↦ by
      have h1 : v'.1 = 0 := by
        have h := hv (1, 0)
        simp only [minkowskiBilinCLM_apply, inner_zero_right] at h; linarith
      have h2 : v'.2 = 0 := by
        have h := hv (0, v'.2)
        simpa only [minkowskiBilinCLM_apply, mul_zero, zero_add, inner_self_eq_zero] using h
      exact Prod.ext h1 h2
    refine ⟨fun v hv ↦ hleft v hv, fun v hv ↦ ?_⟩
    let v' : Spacetime n := v
    exact hleft v' fun w ↦ (minkowskiBilinCLM_comm v' w).trans (hv w)

@[simp]
theorem minkowskiMetric_apply {n : ℕ} (p : Spacetime n)
    (v w : TangentSpace 𝓘(ℝ, Spacetime n) p) :
    minkowskiMetric n p v w = minkowskiBilinCLM n v w := by rfl

/-- Standard future time orientation `∂_t = (1, 0)` on `(1 + n)`-dimensional Minkowski space. -/
def minkowskiTimeOrientation (n : ℕ) :
    TauCeti.Manifold.TimeOrientation (minkowskiMetric n) where
  timeField :=
    { toFun := fun p : Spacetime n ↦
        (((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) : TangentSpace 𝓘(ℝ, Spacetime n) p)
      contMDiff_toFun := fun p₀ ↦ (contMDiffAt_section_iff p₀).2 <|
        (contMDiffAt_const (c := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun p ↦ by
            change ((trivializationAt (Spacetime n) (TangentSpace 𝓘(ℝ, Spacetime n)) p₀)
              ⟨p, (((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) :
                TangentSpace 𝓘(ℝ, Spacetime n) p)⟩).2 =
              ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
            rw [trivializationAt_model_space_apply]) }
  timelike p := by
    rw [minkowskiMetric_apply]
    change minkowskiBilinCLM n (1, 0) (1, 0) < 0
    simp

@[simp]
theorem minkowskiTimeOrientation_apply {n : ℕ} (p : Spacetime n) :
    (minkowskiTimeOrientation n p : Spacetime n) = (1, 0) := by rfl

/-- Flat `(1 + n)`-dimensional Minkowski space `minkowskiMetric n` has Lorentzian signature
`(n, 1)` at every spacetime point. -/
theorem isLorentzianMetric_minkowskiMetric (n : ℕ) :
    TauCeti.Manifold.IsLorentzianMetric n (minkowskiMetric n) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro p
  let Qtime : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Bspace : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.mk₂ ℝ (fun x y ↦ @inner ℝ (EuclideanSpace ℝ (Fin n)) _ x y)
      (fun x y z ↦ inner_add_left x y z) (fun c x y ↦ real_inner_smul_left x y c)
      (fun x y z ↦ inner_add_right x y z) (fun c x y ↦ real_inner_smul_right x y c)
  let Qspace : QuadraticForm ℝ (EuclideanSpace ℝ (Fin n)) := Bspace.toQuadraticMap
  let Q₀ : QuadraticForm ℝ (Spacetime n) := (-Qtime).prod Qspace
  let e : (minkowskiMetric n p).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := LinearEquiv.refl ℝ (Spacetime n)
      map_app' := fun v ↦ by
        let v' : Spacetime n := v
        change -(v'.1 * v'.1) + ⟪v'.2, v'.2⟫_ℝ = minkowskiBilinCLM n v' v'
        rw [minkowskiBilinCLM_apply]; ring }
  have hpd_time : Qtime.PosDef := fun r hr ↦ mul_self_pos.mpr hr
  have hneg_time : sigNeg Qtime = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qtime).mp hpd_time).1
  have hpos_time : sigPos Qtime = 1 := by
    have hnd : Qtime.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qtime).mp hpd_time).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qtime hnd
    rw [hneg_time, Module.finrank_self] at hsum; omega
  have hpd_space : Qspace.PosDef := fun x hx ↦ real_inner_self_pos.mpr hx
  have hneg_space : sigNeg Qspace = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qspace).mp hpd_space).1
  have hpos_space : sigPos Qspace = n := by
    have hnd : Qspace.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qspace).mp hpd_space).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qspace hnd
    rw [hneg_space, finrank_euclideanSpace_fin] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos_space, hneg_time, zero_add]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hpos_time, hneg_space, add_zero]

/-- Flat `(1 + n)`-dimensional Minkowski space equipped with `minkowskiTimeOrientation n` is a
causal spacetime (admitting no closed future-pointing causal curves). -/
theorem isCausalSpacetime_minkowskiTimeOrientation (n : ℕ) :
    TauCeti.Manifold.IsCausalSpacetime (minkowskiTimeOrientation n) := by
  rw [TauCeti.Manifold.isCausalSpacetime_iff_no_closed_futureCausalCurve]
  intro γ a b hγ hab
  have hstrict : (γ a).1 < (γ b).1 := by
    refine hγ.induction_on (P := fun u v ↦ (γ u).1 < (γ v).1) ?_
      (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
    intro u v huv hsm hvel
    have hderiv : ∀ t ∈ Icc u v, 0 < derivWithin (fun s ↦ (γ s).1) (Icc u v) t := by
      intro t ht
      have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Spacetime n) γ (Icc u v) t :=
        hsm.mdifferentiableOn (by simp) t ht
      have h := ((TauCeti.Manifold.isFutureCausalVector_iff _ _ _).mp (hvel t ht)).2
      rw [minkowskiMetric_apply, minkowskiTimeOrientation_apply,
        TauCeti.Manifold.curveVelocityWithin_eq_derivWithin, minkowskiBilinCLM_apply,
        inner_zero_left, add_zero] at h
      have hhd1 : HasDerivWithinAt (fun s ↦ (γ s).1)
          (derivWithin γ (Icc u v) t).1 (Icc u v) t :=
        hmd.differentiableWithinAt.hasDerivWithinAt.fst
      rw [hhd1.derivWithin (uniqueDiffOn_Icc huv t ht)]
      linarith
    have hdiff : DifferentiableOn ℝ (fun s ↦ (γ s).1) (Icc u v) :=
      (contMDiffOn_iff_contDiffOn.mp hsm).fst.differentiableOn (by simp)
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc u v) hdiff.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hderiv t (Ioo_subset_Icc_self ht)
    exact hmono (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
  exact hstrict.ne (congrArg Prod.fst hab)

/-! ### 3. Covariant Tensor Fields, Flat Connection `covDeriv`, and Coordinate Norm -/

/-- Space of continuous `k`-covariant `F`-valued multilinear forms on `Spacetime n`. -/
abbrev TensorVal (n k : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Spacetime n) F

/-- Smooth or rough `k`-covariant `F`-valued tensor fields on `Spacetime n`. -/
abbrev TensorField (n k : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  Spacetime n → TensorVal n k F

/-- The flat Minkowski metric viewed as a constant `2`-covariant `ℝ`-valued tensor field on
`Spacetime n`. -/
def minkowskiTensor (n : ℕ) : TensorField n 2 ℝ :=
  fun _ ↦
    (((continuousMultilinearCurryFin1 ℝ (Spacetime n) ℝ).symm.toContinuousLinearEquiv :
      (Spacetime n →L[ℝ] ℝ) →L[ℝ] TensorVal n 1 ℝ).comp (minkowskiBilinCLM n)).uncurryLeft

theorem minkowskiTensor_def (n : ℕ) :
    minkowskiTensor n = fun _ ↦
      (((continuousMultilinearCurryFin1 ℝ (Spacetime n) ℝ).symm.toContinuousLinearEquiv :
        (Spacetime n →L[ℝ] ℝ) →L[ℝ] TensorVal n 1 ℝ).comp
        (minkowskiBilinCLM n)).uncurryLeft := by rfl

@[simp]
theorem minkowskiTensor_apply {n : ℕ} (p : Spacetime n) (v : Fin 2 → Spacetime n) :
    minkowskiTensor n p v = minkowskiBilinCLM n (v 0) (v 1) := by rfl

section CovDeriv

variable {n k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Directional flat covariant derivative `∇_X T` of a `k`-covariant tensor field `T` along a
vector `X : Spacetime n`. -/
def covDerivDir (X : Spacetime n) (T : TensorField n k F) : TensorField n k F :=
  fun p ↦ fderiv ℝ T p X

theorem covDerivDir_def (X : Spacetime n) (T : TensorField n k F) :
    covDerivDir X T = fun p ↦ fderiv ℝ T p X := by rfl

@[simp]
theorem covDerivDir_apply (X : Spacetime n) (T : TensorField n k F) (p : Spacetime n) :
    covDerivDir X T p = fderiv ℝ T p X := by rfl

/-- Total flat covariant derivative `∇ T` of a `k`-covariant tensor field `T`, placing the
differentiation direction in slot `0`. -/
def covDeriv (T : TensorField n k F) : TensorField n (k + 1) F :=
  fun p ↦ (fderiv ℝ T p).uncurryLeft

theorem covDeriv_def (T : TensorField n k F) :
    covDeriv T = fun p ↦ (fderiv ℝ T p).uncurryLeft := by rfl

@[simp]
theorem covDeriv_apply (T : TensorField n k F) (p : Spacetime n)
    (v : Fin (k + 1) → Spacetime n) :
    covDeriv T p v = (fderiv ℝ T p (v 0)) (Fin.tail v) := by rfl

private def uncurryLeftCLE :
    (Spacetime n →L[ℝ] TensorVal n k F) ≃L[ℝ] TensorVal n (k + 1) F :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ Spacetime n) F).symm
    |>.toContinuousLinearEquiv

private lemma covDeriv_eq_comp (T : TensorField n k F) :
    covDeriv T = (uncurryLeftCLE (n := n) (k := k) (F := F)) ∘ fderiv ℝ T := rfl

private lemma fderiv_covDeriv_apply (T : TensorField n k F) (p X Y : Spacetime n)
    (v : Fin k → Spacetime n) :
    (fderiv ℝ (covDeriv T) p X) (Fin.cons Y v) = (fderiv ℝ (fderiv ℝ T) p X Y) v := by
  rw [covDeriv_eq_comp, (uncurryLeftCLE (n := n) (k := k) (F := F)).comp_fderiv]
  rfl

/-- Additivity of `covDeriv` at a point of differentiability. -/
theorem covDeriv_add {T S : TensorField n k F} {p : Spacetime n}
    (hT : DifferentiableAt ℝ T p) (hS : DifferentiableAt ℝ S p) :
    covDeriv (T + S) p = covDeriv T p + covDeriv S p := by
  ext v; simp [covDeriv_apply, fderiv_add hT hS]

/-- Subtraction linearity of `covDeriv` at a point of differentiability. -/
theorem covDeriv_sub {T S : TensorField n k F} {p : Spacetime n}
    (hT : DifferentiableAt ℝ T p) (hS : DifferentiableAt ℝ S p) :
    covDeriv (T - S) p = covDeriv T p - covDeriv S p := by
  ext v; simp [covDeriv_apply, fderiv_sub hT hS]

/-- Homogeneity of `covDeriv` under constant real scalar multiplication. -/
theorem covDeriv_smul_const (c : ℝ) (T : TensorField n k F) :
    covDeriv (c • T) = c • covDeriv T := by
  ext p v; simp [covDeriv_apply, fderiv_const_smul_field]

/-- Product rule for `covDeriv` under multiplication by a differentiable scalar function. -/
theorem covDeriv_smul_scalar {f : Spacetime n → ℝ} {T : TensorField n k F} {p : Spacetime n}
    (hf : DifferentiableAt ℝ f p) (hT : DifferentiableAt ℝ T p)
    (v : Fin (k + 1) → Spacetime n) :
    covDeriv (fun q ↦ f q • T q) p v =
      (fderiv ℝ f p (v 0)) • T p (Fin.tail v) + f p • covDeriv T p v := by
  have hfd : fderiv ℝ (fun q ↦ f q • T q) p =
      f p • fderiv ℝ T p + (fderiv ℝ f p).smulRight (T p) :=
    (hf.hasFDerivAt.smul hT.hasFDerivAt).fderiv
  simp only [covDeriv_apply, hfd, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  exact add_comm _ _

/-- If `T` is `C^{m + 1}` on `Spacetime n`, then `covDeriv T` is `C^m`. -/
theorem contDiff_covDeriv {m : WithTop ℕ∞} {T : TensorField n k F}
    (hT : ContDiff ℝ (m + 1) T) :
    ContDiff ℝ m (covDeriv T) := by
  rw [covDeriv_eq_comp]
  exact (uncurryLeftCLE (n := n) (k := k) (F := F)).contDiff.comp (hT.fderiv_right le_rfl)

/-- The flat connection annihilates the Minkowski metric tensor (`∇ m = 0`). -/
@[simp]
theorem covDeriv_minkowskiTensor (n : ℕ) : covDeriv (minkowskiTensor n) = 0 := by
  ext p v; simp [covDeriv_apply, minkowskiTensor_def]

/-- Leibniz rule for differentiating the multilinear evaluation `q ↦ T q (V_0 q, …, V_{k-1} q)`
along a vector `X : Spacetime n`. -/
theorem fderiv_eval_tensorField {T : TensorField n k F}
    {V : Fin k → Spacetime n → Spacetime n} {p : Spacetime n}
    (hT : DifferentiableAt ℝ T p) (hV : ∀ i, DifferentiableAt ℝ (V i) p) (X : Spacetime n) :
    fderiv ℝ (fun q ↦ T q (fun i ↦ V i q)) p X =
      covDeriv T p (Fin.cons X (fun i ↦ V i p)) +
        ∑ i : Fin k, T p (Function.update (fun j ↦ V j p) i (fderiv ℝ (V i) p X)) := by
  have h := (hT.hasFDerivAt.continuousMultilinearMap_apply
    (fun i ↦ (hV i).hasFDerivAt)).fderiv
  rw [h]; simp [covDeriv_apply]

/-- Flat torsion- and curvature-freeness: second covariant derivatives of a `C^2` tensor field
commute (`∇²_{X, Y} T = ∇²_{Y, X} T`). -/
theorem covDeriv_covDeriv_swap {T : TensorField n k F} {p : Spacetime n}
    (hT : ContDiffAt ℝ 2 T p) (X Y : Spacetime n) (v : Fin k → Spacetime n) :
    covDeriv (covDeriv T) p (Fin.cons X (Fin.cons Y v)) =
      covDeriv (covDeriv T) p (Fin.cons Y (Fin.cons X v)) := by
  simp only [covDeriv_apply, Fin.cons_zero, Fin.tail_cons, fderiv_covDeriv_apply]
  rw [hT.isSymmSndFDerivAt (by simp) X Y]

/-! #### Coordinate Euclidean Tensor Norm -/

/-- Squared Euclidean coordinate norm `∑_{α} ‖T_p(e_{α_0}, …, e_{α_{k-1}})‖²` of a `k`-covariant
tensor field `T` at `p`. -/
def tensorNormSq (T : TensorField n k F) (p : Spacetime n) : ℝ :=
  ∑ α : Fin k → Fin (n + 1), ‖T p (fun i ↦ basisVec n (α i))‖ ^ 2

theorem tensorNormSq_def (T : TensorField n k F) (p : Spacetime n) :
    tensorNormSq T p = ∑ α : Fin k → Fin (n + 1), ‖T p (fun i ↦ basisVec n (α i))‖ ^ 2 := by rfl

/-- Euclidean coordinate norm `|T|_p = √(tensorNormSq T p)` of a `k`-covariant tensor field `T`
at `p`. -/
def tensorNorm (T : TensorField n k F) (p : Spacetime n) : ℝ :=
  Real.sqrt (tensorNormSq T p)

theorem tensorNorm_def (T : TensorField n k F) (p : Spacetime n) :
    tensorNorm T p = Real.sqrt (tensorNormSq T p) := by rfl

/-- Nonnegativity of `tensorNormSq`. -/
theorem tensorNormSq_nonneg (T : TensorField n k F) (p : Spacetime n) :
    0 ≤ tensorNormSq T p :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `tensorNorm`. -/
theorem tensorNorm_nonneg (T : TensorField n k F) (p : Spacetime n) :
    0 ≤ tensorNorm T p :=
  Real.sqrt_nonneg _

/-- Squaring `tensorNorm` recovers `tensorNormSq`. -/
theorem tensorNorm_sq_eq (T : TensorField n k F) (p : Spacetime n) :
    tensorNorm T p ^ 2 = tensorNormSq T p :=
  Real.sq_sqrt (tensorNormSq_nonneg T p)

@[simp]
theorem tensorNorm_zero (p : Spacetime n) : tensorNorm (0 : TensorField n k F) p = 0 := by
  simp [tensorNorm, tensorNormSq]

@[simp]
theorem tensorNorm_neg (T : TensorField n k F) (p : Spacetime n) :
    tensorNorm (-T) p = tensorNorm T p := by
  simp [tensorNorm, tensorNormSq]

/-- Positive homogeneity of `tensorNorm` under scalar multiplication. -/
theorem tensorNorm_smul (c : ℝ) (T : TensorField n k F) (p : Spacetime n) :
    tensorNorm (c • T) p = |c| * tensorNorm T p := by
  have hsq : tensorNormSq (c • T) p = c ^ 2 * tensorNormSq T p := by
    simp only [tensorNormSq, Pi.smul_apply, smul_apply, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [tensorNorm, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← tensorNorm]

private def tensorCoordProfile (T : TensorField n k F) (p : Spacetime n) :
    EuclideanSpace ℝ (Fin k → Fin (n + 1)) :=
  WithLp.toLp 2 fun α ↦ ‖T p (fun i ↦ basisVec n (α i))‖

private lemma norm_tensorCoordProfile (T : TensorField n k F) (p : Spacetime n) :
    ‖tensorCoordProfile T p‖ = tensorNorm T p := by
  rw [EuclideanSpace.norm_eq, tensorNorm, tensorNormSq]
  simp [tensorCoordProfile]

/-- Minkowski triangle inequality for `tensorNorm`. -/
theorem tensorNorm_add_le (T S : TensorField n k F) (p : Spacetime n) :
    tensorNorm (T + S) p ≤ tensorNorm T p + tensorNorm S p := by
  rw [← norm_tensorCoordProfile T p, ← norm_tensorCoordProfile S p]
  refine le_trans ?_ (norm_add_le (tensorCoordProfile T p) (tensorCoordProfile S p))
  rw [EuclideanSpace.norm_eq, tensorNorm]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun α _ ↦ ?_)
  simp only [PiLp.add_apply, tensorCoordProfile, Real.norm_eq_abs, sq_abs, Pi.add_apply,
    add_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

/-- Every basis component of `T p` is bounded in norm by `tensorNorm T p`. -/
theorem norm_eval_basisVec_le_tensorNorm (T : TensorField n k F) (p : Spacetime n)
    (α : Fin k → Fin (n + 1)) :
    ‖T p (fun i ↦ basisVec n (α i))‖ ≤ tensorNorm T p := by
  rw [tensorNorm]
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum
    (f := fun β : Fin k → Fin (n + 1) ↦ ‖T p (fun i ↦ basisVec n (β i))‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)

private lemma sum_coord_sq_eq {n : ℕ} (u : Spacetime n) :
    ∑ μ : Fin (n + 1), coord n μ u ^ 2 = u.1 ^ 2 + ‖u.2‖ ^ 2 := by
  rw [Fin.sum_univ_succ, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp

/-- Sharp Cauchy--Schwarz bound on multilinear tensor evaluation in terms of `tensorNorm` and the
Euclidean spacetime norms `√((v_i^0)² + ‖v_{i, x}‖²)` of the input vectors. -/
theorem norm_eval_le_tensorNorm (T : TensorField n k F) (p : Spacetime n)
    (v : Fin k → Spacetime n) :
    ‖T p v‖ ≤
      (∏ i : Fin k, Real.sqrt ((v i).1 ^ 2 + ‖(v i).2‖ ^ 2)) * tensorNorm T p := by
  have hv : v = fun i ↦ ∑ μ : Fin (n + 1), coord n μ (v i) • basisVec n μ :=
    funext fun i ↦ (spacetime_eq_sum_coord_basisVec (v i)).symm
  have hexp : T p v = ∑ α : Fin k → Fin (n + 1),
      (∏ i : Fin k, coord n (α i) (v i)) • T p (fun i ↦ basisVec n (α i)) := by
    conv_lhs => rw [hv]
    rw [ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun α _ ↦
      (T p).map_smul_univ (fun i ↦ coord n (α i) (v i)) (fun i ↦ basisVec n (α i))
  let w : EuclideanSpace ℝ (Fin k → Fin (n + 1)) :=
    WithLp.toLp 2 fun α ↦ |∏ i : Fin k, coord n (α i) (v i)|
  have hw_norm : ‖w‖ = ∏ i : Fin k, Real.sqrt ((v i).1 ^ 2 + ‖(v i).2‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ α : Fin k → Fin (n + 1), ‖w α‖ ^ 2) =
        ∏ i : Fin k, ((v i).1 ^ 2 + ‖(v i).2‖ ^ 2) := by
      calc
        (∑ α : Fin k → Fin (n + 1), ‖w α‖ ^ 2)
            = ∑ α : Fin k → Fin (n + 1), ∏ i : Fin k, coord n (α i) (v i) ^ 2 :=
              Finset.sum_congr rfl fun α _ ↦ by simp [w, sq_abs, Finset.prod_pow]
        _ = ∏ i : Fin k, ∑ μ : Fin (n + 1), coord n μ (v i) ^ 2 :=
              (Fintype.prod_sum fun i μ ↦ coord n μ (v i) ^ 2).symm
        _ = ∏ i : Fin k, ((v i).1 ^ 2 + ‖(v i).2‖ ^ 2) :=
              Finset.prod_congr rfl fun i _ ↦ sum_coord_sq_eq (v i)
    rw [hsum, Real.sqrt_prod _ fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  calc
    ‖T p v‖ ≤ ∑ α : Fin k → Fin (n + 1),
        ‖(∏ i : Fin k, coord n (α i) (v i)) • T p (fun i ↦ basisVec n (α i))‖ := by
          rw [hexp]; exact norm_sum_le _ _
    _ = ⟪w, tensorCoordProfile T p⟫_ℝ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp [w, tensorCoordProfile, norm_smul, Finset.abs_prod, mul_comm]
    _ ≤ ‖w‖ * ‖tensorCoordProfile T p‖ := real_inner_le_norm _ _
    _ = (∏ i : Fin k, Real.sqrt ((v i).1 ^ 2 + ‖(v i).2‖ ^ 2)) * tensorNorm T p := by
          rw [hw_norm, norm_tensorCoordProfile]

end CovDeriv

/-! ### 4. Klainerman Vector Fields, Lie Derivatives, and Subword Leibniz Rule -/

/-- Generators of the Klainerman commuting vector field algebra on `(1 + n)`-dimensional Minkowski
space: translations `∂_μ`, Lorentz boosts and spatial rotations `Ω_{αβ}`, and scaling `S`. -/
inductive KlainermanGen (n : ℕ) : Type
  /-- Spacetime coordinate translation `∂_μ = e_μ`. -/
  | trans (μ : Fin (n + 1))
  /-- Infinitesimal Lorentz transformation `Ω_{αβ} = x_β ∂_α - x_α ∂_β`. -/
  | lorentz (α β : Fin (n + 1))
  /-- Radial spacetime scaling `S = t ∂_t + x^i ∂_i`. -/
  | scaling
  deriving DecidableEq

/-- Finite enumeration of the Klainerman generator alphabet `KlainermanGen n`. -/
instance instFintypeKlainermanGen (n : ℕ) : Fintype (KlainermanGen n) :=
  Fintype.ofEquiv (Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 1)) ⊕ Unit)
    { toFun
        | Sum.inl μ => .trans μ
        | Sum.inr (Sum.inl (α, β)) => .lorentz α β
        | Sum.inr (Sum.inr ()) => .scaling
      invFun
        | .trans μ => Sum.inl μ
        | .lorentz α β => Sum.inr (Sum.inl (α, β))
        | .scaling => Sum.inr (Sum.inr ())
      left_inv := fun x ↦ by rcases x with μ | ⟨⟨α, β⟩ | ⟨⟩⟩ <;> rfl
      right_inv := fun Z ↦ by cases Z <;> rfl }

/-- Constant translation component of a Klainerman generator `Z`. -/
def genConstPart (n : ℕ) : KlainermanGen n → Spacetime n
  | .trans μ => basisVec n μ
  | .lorentz _ _ => 0
  | .scaling => 0

@[simp]
theorem genConstPart_trans {n : ℕ} (μ : Fin (n + 1)) :
    genConstPart n (.trans μ) = basisVec n μ := by rfl

@[simp]
theorem genConstPart_lorentz {n : ℕ} (α β : Fin (n + 1)) :
    genConstPart n (.lorentz α β) = 0 := by rfl

@[simp]
theorem genConstPart_scaling {n : ℕ} : genConstPart n .scaling = 0 := by rfl

/-- Homogeneous continuous linear part `p ↦ (∂Z) p` of a Klainerman generator `Z`. -/
def genLinMap (n : ℕ) : KlainermanGen n → (Spacetime n →L[ℝ] Spacetime n)
  | .trans _ => 0
  | .lorentz α β =>
      (loweredCoord n β).smulRight (basisVec n α) -
        (loweredCoord n α).smulRight (basisVec n β)
  | .scaling => ContinuousLinearMap.id ℝ (Spacetime n)

@[simp]
theorem genLinMap_trans {n : ℕ} (μ : Fin (n + 1)) : genLinMap n (.trans μ) = 0 := by rfl

@[simp]
theorem genLinMap_lorentz_apply {n : ℕ} (α β : Fin (n + 1)) (p : Spacetime n) :
    genLinMap n (.lorentz α β) p =
      loweredCoord n β p • basisVec n α - loweredCoord n α p • basisVec n β := by rfl

@[simp]
theorem genLinMap_scaling {n : ℕ} :
    genLinMap n .scaling = ContinuousLinearMap.id ℝ (Spacetime n) := by rfl

/-- Affine spacetime vector field associated with a Klainerman generator `Z`. -/
def genVecField (n : ℕ) (Z : KlainermanGen n) (p : Spacetime n) : Spacetime n :=
  genConstPart n Z + genLinMap n Z p

theorem genVecField_def (n : ℕ) (Z : KlainermanGen n) :
    genVecField n Z = fun p ↦ genConstPart n Z + genLinMap n Z p := by rfl

@[simp]
theorem genVecField_trans {n : ℕ} (μ : Fin (n + 1)) (p : Spacetime n) :
    genVecField n (.trans μ) p = basisVec n μ := by simp [genVecField]

@[simp]
theorem genVecField_scaling {n : ℕ} (p : Spacetime n) :
    genVecField n .scaling p = p := by simp [genVecField]

/-- General coordinate formula for any Lorentz generator `Ω_{αβ}`. -/
theorem genVecField_lorentz {n : ℕ} (α β : Fin (n + 1)) (p : Spacetime n) :
    genVecField n (.lorentz α β) p =
      loweredCoord n β p • basisVec n α - loweredCoord n α p • basisVec n β := by
  simp [genVecField]

@[simp]
theorem genVecField_lorentz_zero_zero {n : ℕ} (p : Spacetime n) :
    genVecField n (.lorentz 0 0) p = 0 := by simp [genVecField]

/-- Hyperbolic boost evaluation `Ω_{0, j+1}(t, x) = x^{j+1} e_0 + t e_{j+1}`. -/
@[simp]
theorem genVecField_lorentz_zero_succ {n : ℕ} (j : Fin n) (p : Spacetime n) :
    genVecField n (.lorentz 0 (Fin.succ j)) p =
      p.2 j • basisVec n 0 + p.1 • basisVec n (Fin.succ j) := by
  simp [genVecField, sub_neg_eq_add]

@[simp]
theorem genVecField_lorentz_succ_zero {n : ℕ} (i : Fin n) (p : Spacetime n) :
    genVecField n (.lorentz (Fin.succ i) 0) p =
      -(p.1 • basisVec n (Fin.succ i)) - p.2 i • basisVec n 0 := by
  simp [genVecField, neg_smul]

/-- Spatial rotation evaluation `Ω_{i+1, j+1}(t, x) = x^{j+1} e_{i+1} - x^{i+1} e_{j+1}`. -/
@[simp]
theorem genVecField_lorentz_succ_succ {n : ℕ} (i j : Fin n) (p : Spacetime n) :
    genVecField n (.lorentz (Fin.succ i) (Fin.succ j)) p =
      p.2 j • basisVec n (Fin.succ i) - p.2 i • basisVec n (Fin.succ j) := by
  simp [genVecField]

/-- Every Klainerman generator vector field is smooth of arbitrary order `m`. -/
theorem contDiff_genVecField {n : ℕ} (Z : KlainermanGen n) {m : WithTop ℕ∞} :
    ContDiff ℝ m (genVecField n Z) :=
  contDiff_const.add (genLinMap n Z).contDiff

/-- The Fréchet derivative of `genVecField n Z` at every point equals `genLinMap n Z`. -/
@[simp]
theorem fderiv_genVecField {n : ℕ} (Z : KlainermanGen n) (p : Spacetime n) :
    fderiv ℝ (genVecField n Z) p = genLinMap n Z := by
  simp [genVecField_def]

section LieDeriv

variable {n k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def algebraicLieEndo (Z : KlainermanGen n) :
    TensorVal n k F →L[ℝ] TensorVal n k F :=
  ∑ i : Fin k,
    ContinuousMultilinearMap.compContinuousLinearMapL
      (Function.update (fun _ : Fin k ↦ ContinuousLinearMap.id ℝ (Spacetime n)) i
        (genLinMap n Z))

private lemma algebraicLieEndo_apply (Z : KlainermanGen n) (M : TensorVal n k F)
    (v : Fin k → Spacetime n) :
    algebraicLieEndo Z M v =
      ∑ i : Fin k, M (Function.update v i (genLinMap n Z (v i))) := by
  simp only [algebraicLieEndo, sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMapL_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg M ?_
  ext j : 1
  rcases eq_or_ne j i with rfl | hji <;> simp [*]

/-- Tensorial Lie derivative `𝓛_Z T` of a `k`-covariant tensor field `T` along a Klainerman
generator `Z`. -/
def lieDeriv (Z : KlainermanGen n) (T : TensorField n k F) : TensorField n k F :=
  fun p ↦ fderiv ℝ T p (genVecField n Z p) + algebraicLieEndo Z (T p)

theorem lieDeriv_def (Z : KlainermanGen n) (T : TensorField n k F) :
    lieDeriv Z T = fun p ↦
      fderiv ℝ T p (genVecField n Z p) +
        (∑ i : Fin k, ContinuousMultilinearMap.compContinuousLinearMapL
          (Function.update (fun _ : Fin k ↦ ContinuousLinearMap.id ℝ (Spacetime n)) i
            (genLinMap n Z))) (T p) := by rfl

@[simp]
theorem lieDeriv_apply (Z : KlainermanGen n) (T : TensorField n k F) (p : Spacetime n)
    (v : Fin k → Spacetime n) :
    lieDeriv Z T p v =
      (fderiv ℝ T p (genVecField n Z p)) v +
        ∑ i : Fin k, T p (Function.update v i (genLinMap n Z (v i))) := by
  simp [lieDeriv, algebraicLieEndo_apply]

/-- Directional Lie derivative `Z f` of a vector- or scalar-valued function `f` along `Z`. -/
def scalarLieDeriv (Z : KlainermanGen n) (f : Spacetime n → F) (p : Spacetime n) : F :=
  fderiv ℝ f p (genVecField n Z p)

theorem scalarLieDeriv_def (Z : KlainermanGen n) (f : Spacetime n → F) :
    scalarLieDeriv Z f = fun p ↦ fderiv ℝ f p (genVecField n Z p) := by rfl

@[simp]
theorem scalarLieDeriv_apply (Z : KlainermanGen n) (f : Spacetime n → F) (p : Spacetime n) :
    scalarLieDeriv Z f p = fderiv ℝ f p (genVecField n Z p) := by rfl

/-- Iterated tensorial Lie derivative `𝓛_{Z_1} ⋯ 𝓛_{Z_m} T` indexed by a word of Klainerman
generators. -/
def lieDerivWord : List (KlainermanGen n) → TensorField n k F → TensorField n k F
  | [], T => T
  | Z :: I, T => lieDeriv Z (lieDerivWord I T)

@[simp] theorem lieDerivWord_nil (T : TensorField n k F) : lieDerivWord [] T = T := by rfl

@[simp]
theorem lieDerivWord_cons (Z : KlainermanGen n) (I : List (KlainermanGen n))
    (T : TensorField n k F) :
    lieDerivWord (Z :: I) T = lieDeriv Z (lieDerivWord I T) := by rfl

/-- Iterated scalar Lie derivative `Z_1 ⋯ Z_m f` indexed by a word of Klainerman generators. -/
def scalarLieDerivWord : List (KlainermanGen n) → (Spacetime n → F) → Spacetime n → F
  | [], f => f
  | Z :: I, f => scalarLieDeriv Z (scalarLieDerivWord I f)

@[simp]
theorem scalarLieDerivWord_nil (f : Spacetime n → F) : scalarLieDerivWord [] f = f := by rfl

@[simp]
theorem scalarLieDerivWord_cons (Z : KlainermanGen n) (I : List (KlainermanGen n))
    (f : Spacetime n → F) :
    scalarLieDerivWord (Z :: I) f = scalarLieDeriv Z (scalarLieDerivWord I f) := by rfl

/-- Smoothness loss of one order under `lieDeriv Z`. -/
theorem contDiff_lieDeriv {m : WithTop ℕ∞} (Z : KlainermanGen n) {T : TensorField n k F}
    (hT : ContDiff ℝ (m + 1) T) :
    ContDiff ℝ m (lieDeriv Z T) :=
  ((hT.fderiv_right le_rfl).clm_apply (contDiff_genVecField Z)).add
    ((algebraicLieEndo (k := k) (F := F) Z).contDiff.comp (hT.of_le le_self_add))

/-- Smoothness preservation of `C^∞` tensor fields under `lieDerivWord I`. -/
theorem contDiff_lieDerivWord_infty (I : List (KlainermanGen n)) {T : TensorField n k F}
    (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (lieDerivWord I T) := by
  induction I with
  | nil => exact hT
  | cons Z I ih =>
      have heq : (∞ : WithTop ℕ∞) + 1 = ∞ := rfl
      exact contDiff_lieDeriv Z (heq ▸ ih)

private lemma contDiff_lieDerivWord_nat :
    ∀ (I : List (KlainermanGen n)) {m : ℕ} {T : TensorField n k F},
      ContDiff ℝ ((m + I.length : ℕ) : WithTop ℕ∞) T →
        ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (lieDerivWord I T)
  | [], _, _, hT => by simpa using hT
  | Z :: I, m, T, hT => by
      have hEq1 : ((m + 1 + I.length : ℕ) : WithTop ℕ∞) =
          ((m + (Z :: I).length : ℕ) : WithTop ℕ∞) := by
        congr 1; simp only [List.length_cons]; omega
      have ih := contDiff_lieDerivWord_nat I (hEq1.symm ▸ hT)
      have hEq2 : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
      exact contDiff_lieDeriv Z (hEq2 ▸ ih)

/-- Smoothness loss of one order under `scalarLieDeriv Z`. -/
theorem contDiff_scalarLieDeriv {m : WithTop ℕ∞} (Z : KlainermanGen n) {f : Spacetime n → F}
    (hf : ContDiff ℝ (m + 1) f) :
    ContDiff ℝ m (scalarLieDeriv Z f) :=
  (hf.fderiv_right le_rfl).clm_apply (contDiff_genVecField Z)

/-- Smoothness preservation of `C^∞` functions under `scalarLieDerivWord I`. -/
theorem contDiff_scalarLieDerivWord_infty (I : List (KlainermanGen n)) {f : Spacetime n → F}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scalarLieDerivWord I f) := by
  induction I with
  | nil => exact hf
  | cons Z I ih =>
      have heq : (∞ : WithTop ℕ∞) + 1 = ∞ := rfl
      exact contDiff_scalarLieDeriv Z (heq ▸ ih)

/-! #### Conformal Killing Property -/

/-- Conformal Killing factor `c_Z` of a Klainerman generator (`2` on `scaling`, `0` on
translations and Lorentz generators). -/
def conformalFactor {n : ℕ} : KlainermanGen n → ℝ
  | .trans _ => 0
  | .lorentz _ _ => 0
  | .scaling => 2

@[simp]
theorem conformalFactor_trans {n : ℕ} (μ : Fin (n + 1)) :
    conformalFactor (.trans μ : KlainermanGen n) = 0 := by rfl

@[simp]
theorem conformalFactor_lorentz {n : ℕ} (α β : Fin (n + 1)) :
    conformalFactor (.lorentz α β : KlainermanGen n) = 0 := by rfl

@[simp]
theorem conformalFactor_scaling {n : ℕ} :
    conformalFactor (.scaling : KlainermanGen n) = 2 := by rfl

/-- Word product `∏_{Z ∈ I} (-c_Z)` governing iterated Lie derivatives of the inverse Minkowski
metric. -/
def invConformalWordFactor {n : ℕ} (I : List (KlainermanGen n)) : ℝ :=
  (I.map (fun Z ↦ -conformalFactor Z)).prod

@[simp]
theorem invConformalWordFactor_nil {n : ℕ} :
    invConformalWordFactor ([] : List (KlainermanGen n)) = 1 := by rfl

@[simp]
theorem invConformalWordFactor_cons {n : ℕ} (Z : KlainermanGen n)
    (I : List (KlainermanGen n)) :
    invConformalWordFactor (Z :: I) = -conformalFactor Z * invConformalWordFactor I := by rfl

/-- Every Klainerman generator is conformal Killing for the Minkowski metric tensor:
`𝓛_Z m = conformalFactor Z • m` (`0` for translations and Lorentz fields, `2 • m` for scaling). -/
theorem lieDeriv_minkowskiTensor {n : ℕ} (Z : KlainermanGen n) :
    lieDeriv Z (minkowskiTensor n) = fun p ↦ conformalFactor Z • minkowskiTensor n p := by
  ext p v
  have hf0 : fderiv ℝ (minkowskiTensor n) p = 0 := by simp [minkowskiTensor_def]
  rw [lieDeriv_apply, hf0, Fin.sum_univ_two]
  simp only [zero_apply, zero_add, smul_apply, minkowskiTensor_apply, smul_eq_mul,
    Function.update_self]
  have h01 : Function.update v 0 (genLinMap n Z (v 0)) 1 = v 1 :=
    Function.update_of_ne (by decide) _ _
  have h10 : Function.update v 1 (genLinMap n Z (v 1)) 0 = v 0 :=
    Function.update_of_ne (by decide) _ _
  rw [h01, h10]
  cases Z with
  | trans μ => simp
  | scaling =>
      simp only [genLinMap_scaling, ContinuousLinearMap.id_apply, conformalFactor_scaling]
      ring
  | lorentz α β =>
      simp only [genLinMap_lorentz_apply, conformalFactor_lorentz, zero_mul, map_sub, map_smul,
        sub_apply, smul_apply, smul_eq_mul]
      rw [minkowskiBilinCLM_comm (v 0) (basisVec n α),
        minkowskiBilinCLM_comm (v 0) (basisVec n β)]
      simp only [minkowskiBilinCLM_basisVec_left]
      ring

/-! #### Exact Commutation of `lieDeriv` and `covDeriv` -/

/-- Exact commutation `𝓛_Z (∇ T) = ∇ (𝓛_Z T)` on `C^2` covariant tensor fields, reflecting
vanishing second derivatives of all affine Klainerman vector fields. -/
theorem lieDeriv_covDeriv_comm {T : TensorField n k F} (hT : ContDiff ℝ 2 T)
    (Z : KlainermanGen n) :
    lieDeriv Z (covDeriv T) = covDeriv (lieDeriv Z T) := by
  ext p w
  rw [(Fin.cons_self_tail w).symm]
  set X : Spacetime n := w 0
  set v : Fin k → Spacetime n := Fin.tail w
  have hT_diff : DifferentiableAt ℝ T p := hT.contDiffAt.differentiableAt two_ne_zero
  have hT'_diff : DifferentiableAt ℝ (fderiv ℝ T) p :=
    (hT.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hz : HasFDerivAt (genVecField n Z) (genLinMap n Z) p := by
    simpa [genVecField_def] using
      (hasFDerivAt_const (genConstPart n Z) p).fun_add (genLinMap n Z).hasFDerivAt
  have hf1 : HasFDerivAt (fun q ↦ fderiv ℝ T q (genVecField n Z q))
      ((fderiv ℝ T p).comp (genLinMap n Z) +
        (fderiv ℝ (fderiv ℝ T) p).flip (genVecField n Z p)) p :=
    hT'_diff.hasFDerivAt.clm_apply hz
  have hf2 : HasFDerivAt (fun q ↦ algebraicLieEndo Z (T q))
      ((algebraicLieEndo (k := k) (F := F) Z).comp (fderiv ℝ T p)) p :=
    (algebraicLieEndo (k := k) (F := F) Z).hasFDerivAt.comp p hT_diff.hasFDerivAt
  have hfd : fderiv ℝ (lieDeriv Z T) p =
      ((fderiv ℝ T p).comp (genLinMap n Z) +
        (fderiv ℝ (fderiv ℝ T) p).flip (genVecField n Z p)) +
        (algebraicLieEndo (k := k) (F := F) Z).comp (fderiv ℝ T p) :=
    (hf1.fun_add hf2).fderiv
  let w₀ : Fin (k + 1) → Spacetime n := Fin.cons X v
  have hw₀0 : w₀ 0 = X := rfl
  have hw₀t : Fin.tail w₀ = v := by ext i : 1; rfl
  change lieDeriv Z (covDeriv T) p w₀ = covDeriv (lieDeriv Z T) p w₀
  rw [covDeriv_apply, hw₀0, hw₀t, hfd, lieDeriv_apply, fderiv_covDeriv_apply, Fin.sum_univ_succ]
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    algebraicLieEndo_apply]
  have hsymm : (fderiv ℝ (fderiv ℝ T) p (genVecField n Z p) X) v =
      (fderiv ℝ (fderiv ℝ T) p X (genVecField n Z p)) v := by
    rw [hT.contDiffAt.isSymmSndFDerivAt (by simp) (genVecField n Z p) X]
  have h0 : covDeriv T p (Function.update w₀ 0 (genLinMap n Z (w₀ 0))) =
      (fderiv ℝ T p (genLinMap n Z X)) v := by
    simp [w₀, covDeriv_apply]
  have hsucc : ∀ i : Fin k,
      covDeriv T p (Function.update w₀ i.succ (genLinMap n Z (w₀ i.succ))) =
      (fderiv ℝ T p X) (Function.update v i (genLinMap n Z (v i))) := fun i ↦ by
    dsimp only [w₀]
    rw [Fin.cons_succ, ← Fin.cons_update, covDeriv_apply, Fin.cons_zero, Fin.tail_cons]
  simp only [hsymm, h0, hsucc]
  abel

/-- Word-iterated commutation `𝓛_I (∇ T) = ∇ (𝓛_I T)` for any Klainerman word `I` and any
`C^{|I| + 1}` covariant tensor field `T`. -/
theorem lieDerivWord_covDeriv_comm {T : TensorField n k F} {I : List (KlainermanGen n)}
    (hT : ContDiff ℝ ((I.length + 1 : ℕ) : WithTop ℕ∞) T) :
    lieDerivWord I (covDeriv T) = covDeriv (lieDerivWord I T) := by
  induction I with
  | nil => rfl
  | cons Z I ih =>
      have hle : ((I.length + 1 : ℕ) : WithTop ℕ∞) ≤
          (((Z :: I).length + 1 : ℕ) : WithTop ℕ∞) := by
        norm_cast; simp
      have h2 : ContDiff ℝ 2 (lieDerivWord I T) := by
        have hEq : ((2 + I.length : ℕ) : WithTop ℕ∞) =
            (((Z :: I).length + 1 : ℕ) : WithTop ℕ∞) := by
          congr 1; simp only [List.length_cons]; omega
        exact contDiff_lieDerivWord_nat I (hEq.symm ▸ hT)
      rw [lieDerivWord_cons, ih (hT.of_le hle), lieDeriv_covDeriv_comm h2 Z, lieDerivWord_cons]

/-- Lie differentiation along a coordinate translation `∂_μ` equals flat covariant differentiation
along `basisVec n μ`. -/
theorem lieDeriv_trans_eq_covDeriv (μ : Fin (n + 1)) (T : TensorField n k F)
    (p : Spacetime n) (v : Fin k → Spacetime n) :
    lieDeriv (.trans μ) T p v = covDeriv T p (Fin.cons (basisVec n μ) v) := by
  have hz : ∑ i : Fin k, T p (Function.update v i 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (T p).map_coord_zero i (Function.update_self i 0 v)
  simp [lieDeriv_apply, covDeriv_apply, hz]

/-- Decomposition of the directional covariant derivative `∇_{Z_p} T` into the tensorial Lie
derivative `𝓛_Z T` minus the algebraic slot-rotation sum. -/
theorem covDerivDir_genVecField_apply (Z : KlainermanGen n) (T : TensorField n k F)
    (p : Spacetime n) (v : Fin k → Spacetime n) :
    covDerivDir (genVecField n Z p) T p v =
      lieDeriv Z T p v - ∑ i : Fin k, T p (Function.update v i (genLinMap n Z (v i))) := by
  simp [covDerivDir_apply, lieDeriv_apply]

/-- Directional derivative along `W` of `q ↦ ∇_{Z_q} T_q`, expressed strictly in terms of
`∇_W (𝓛_Z T)` and `∇_W T` with algebraically rotated tensor slots. -/
theorem covDerivDir_covDerivDir_genVecField {T : TensorField n k F} {p : Spacetime n}
    (hT : DifferentiableAt ℝ T p) (hT' : DifferentiableAt ℝ (fderiv ℝ T) p)
    (Z : KlainermanGen n) (W : Spacetime n) (v : Fin k → Spacetime n) :
    covDerivDir W (fun q ↦ covDerivDir (genVecField n Z q) T q) p v =
      covDeriv (lieDeriv Z T) p (Fin.cons W v) -
        ∑ i : Fin k, covDeriv T p (Fin.cons W (Function.update v i (genLinMap n Z (v i)))) := by
  have hd_dir : DifferentiableAt ℝ (fun q ↦ covDerivDir (genVecField n Z q) T q) p :=
    hT'.clm_apply
      (((contDiff_genVecField (m := 1) Z).differentiable one_ne_zero).differentiableAt)
  have hd_alg : DifferentiableAt ℝ (fun q ↦ algebraicLieEndo Z (T q)) p :=
    (algebraicLieEndo (k := k) (F := F) Z).differentiableAt.comp p hT
  have heq : (fun q ↦ covDerivDir (genVecField n Z q) T q) =
      fun q ↦ lieDeriv Z T q - algebraicLieEndo Z (T q) := by
    ext q u; simp [covDerivDir_apply, lieDeriv, add_sub_cancel_right]
  have hd_lie : DifferentiableAt ℝ (lieDeriv Z T) p := hd_dir.add hd_alg
  have hf_alg : fderiv ℝ (fun q ↦ algebraicLieEndo (k := k) (F := F) Z (T q)) p =
      (algebraicLieEndo (k := k) (F := F) Z).comp (fderiv ℝ T p) :=
    ((algebraicLieEndo (k := k) (F := F) Z).hasFDerivAt.comp p hT.hasFDerivAt).fderiv
  rw [heq, covDerivDir_apply, fderiv_fun_sub hd_lie hd_alg, hf_alg]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, covDeriv_apply, Fin.cons_zero,
    Fin.tail_cons, algebraicLieEndo_apply]

/-- Specialization of `covDerivDir_covDerivDir_genVecField` to globally `C^2` tensor fields. -/
theorem covDerivDir_covDerivDir_genVecField_of_contDiff {T : TensorField n k F}
    (hT : ContDiff ℝ 2 T) (Z : KlainermanGen n) (p W : Spacetime n)
    (v : Fin k → Spacetime n) :
    covDerivDir W (fun q ↦ covDerivDir (genVecField n Z q) T q) p v =
      covDeriv (lieDeriv Z T) p (Fin.cons W v) -
        ∑ i : Fin k, covDeriv T p (Fin.cons W (Function.update v i (genLinMap n Z (v i)))) :=
  covDerivDir_covDerivDir_genVecField
    (hT.contDiffAt.differentiableAt two_ne_zero)
    ((hT.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    Z W v

end LieDeriv

/-! #### Vector-Field Lie Bracket Closure -/

/-- Pointwise Lie bracket `[X, Y](p) = dY_p(X(p)) - dX_p(Y(p))` of two vector fields on
`Spacetime n`. -/
def vecFieldBracket {n : ℕ} (X Y : Spacetime n → Spacetime n) (p : Spacetime n) : Spacetime n :=
  fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p)

theorem vecFieldBracket_def {n : ℕ} (X Y : Spacetime n → Spacetime n) :
    vecFieldBracket X Y = fun p ↦ fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p) := by rfl

@[simp]
theorem vecFieldBracket_apply {n : ℕ} (X Y : Spacetime n → Spacetime n) (p : Spacetime n) :
    vecFieldBracket X Y p = fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p) := by rfl

/-- The Lie bracket `[Z, e_μ]` of any Klainerman vector field `Z` with a constant basis field
`e_μ` is the constant vector `-genLinMap n Z (basisVec n μ)`. -/
theorem vecFieldBracket_genVecField_basisVec {n : ℕ} (Z : KlainermanGen n)
    (μ : Fin (n + 1)) (p : Spacetime n) :
    vecFieldBracket (genVecField n Z) (fun _ ↦ basisVec n μ) p =
      -genLinMap n Z (basisVec n μ) := by
  simp [vecFieldBracket]

private def InKlainermanSpan (n : ℕ) (V : Spacetime n → Spacetime n) : Prop :=
  ∃ c : KlainermanGen n → ℝ, ∀ p, V p = ∑ W : KlainermanGen n, c W • genVecField n W p

private lemma inKlainermanSpan_gen {n : ℕ} (W₀ : KlainermanGen n) :
    InKlainermanSpan n (genVecField n W₀) :=
  ⟨fun W ↦ if W = W₀ then 1 else 0, fun p ↦ by simp⟩

private lemma inKlainermanSpan_zero {n : ℕ} : InKlainermanSpan n (fun _ ↦ 0) :=
  ⟨0, fun p ↦ by simp⟩

private lemma inKlainermanSpan_smul {n : ℕ} (r : ℝ) {V : Spacetime n → Spacetime n}
    (hV : InKlainermanSpan n V) :
    InKlainermanSpan n (fun p ↦ r • V p) := by
  rcases hV with ⟨c, hc⟩
  exact ⟨fun W ↦ r * c W, fun p ↦ by simp [hc p, Finset.smul_sum, mul_smul]⟩

private lemma inKlainermanSpan_add {n : ℕ} {U V : Spacetime n → Spacetime n}
    (hU : InKlainermanSpan n U) (hV : InKlainermanSpan n V) :
    InKlainermanSpan n (fun p ↦ U p + V p) := by
  rcases hU with ⟨c₁, hc₁⟩; rcases hV with ⟨c₂, hc₂⟩
  exact ⟨fun W ↦ c₁ W + c₂ W, fun p ↦ by simp [hc₁ p, hc₂ p, add_smul, Finset.sum_add_distrib]⟩

private lemma inKlainermanSpan_sub {n : ℕ} {U V : Spacetime n → Spacetime n}
    (hU : InKlainermanSpan n U) (hV : InKlainermanSpan n V) :
    InKlainermanSpan n (fun p ↦ U p - V p) := by
  rcases hU with ⟨c₁, hc₁⟩; rcases hV with ⟨c₂, hc₂⟩
  exact ⟨fun W ↦ c₁ W - c₂ W, fun p ↦ by simp [hc₁ p, hc₂ p, sub_smul, Finset.sum_sub_distrib]⟩

private lemma inKlainermanSpan_const {n : ℕ} (u : Spacetime n) :
    InKlainermanSpan n (fun _ ↦ u) := by
  have hsum : ∀ s : Finset (Fin (n + 1)),
      InKlainermanSpan n (fun _ ↦ ∑ ν ∈ s, coord n ν u • basisVec n ν) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using inKlainermanSpan_zero
    | @insert a s ha ih =>
        have hstep : (fun _ : Spacetime n ↦ ∑ ν ∈ insert a s, coord n ν u • basisVec n ν) =
            fun p ↦ coord n a u • genVecField n (.trans a) p +
              ∑ ν ∈ s, coord n ν u • basisVec n ν := by
          ext p : 1; simp [Finset.sum_insert ha]
        rw [hstep]
        exact inKlainermanSpan_add (inKlainermanSpan_smul _ (inKlainermanSpan_gen _)) ih
  simpa only [spacetime_eq_sum_coord_basisVec] using hsum Finset.univ

private lemma lorentz_comm_identity {n : ℕ} (α₁ β₁ α₂ β₂ : Fin (n + 1)) (p : Spacetime n) :
    genLinMap n (.lorentz α₂ β₂) (genLinMap n (.lorentz α₁ β₁) p) -
      genLinMap n (.lorentz α₁ β₁) (genLinMap n (.lorentz α₂ β₂) p) =
      loweredCoord n β₁ (basisVec n β₂) • genVecField n (.lorentz α₁ α₂) p +
        loweredCoord n α₁ (basisVec n α₂) • genVecField n (.lorentz β₁ β₂) p -
        loweredCoord n α₂ (basisVec n β₁) • genVecField n (.lorentz α₁ β₂) p -
        loweredCoord n β₂ (basisVec n α₁) • genVecField n (.lorentz β₁ α₂) p := by
  simp only [genLinMap_lorentz_apply, genVecField_lorentz, map_sub, map_smul, smul_sub, smul_smul]
  rw [loweredCoord_basisVec_comm β₂ β₁, loweredCoord_basisVec_comm α₂ α₁,
    loweredCoord_basisVec_comm β₁ α₂, loweredCoord_basisVec_comm α₁ β₂]
  ext : 1
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  · ext j
    simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring

/-- Exact Lie algebra closure: the commutator `[Z₁, Z₂]` of any two Klainerman generators is a
constant real linear combination of Klainerman generators. -/
theorem exists_genVecField_lieBracket_closure {n : ℕ} (Z₁ Z₂ : KlainermanGen n) :
    ∃ c : KlainermanGen n → ℝ, ∀ p : Spacetime n,
      vecFieldBracket (genVecField n Z₁) (genVecField n Z₂) p =
        ∑ W : KlainermanGen n, c W • genVecField n W p := by
  change InKlainermanSpan n (vecFieldBracket (genVecField n Z₁) (genVecField n Z₂))
  have hbr : vecFieldBracket (genVecField n Z₁) (genVecField n Z₂) =
      fun p ↦ (genLinMap n Z₂ (genConstPart n Z₁) - genLinMap n Z₁ (genConstPart n Z₂)) +
        (genLinMap n Z₂ (genLinMap n Z₁ p) - genLinMap n Z₁ (genLinMap n Z₂ p)) := by
    ext p : 1; simp only [vecFieldBracket_apply, fderiv_genVecField, genVecField, map_add]; abel
  rw [hbr]
  refine inKlainermanSpan_add (inKlainermanSpan_const _) ?_
  cases Z₁ with
  | trans _ => simpa using inKlainermanSpan_zero
  | scaling => simpa using inKlainermanSpan_zero
  | lorentz α₁ β₁ =>
      cases Z₂ with
      | trans _ => simpa using inKlainermanSpan_zero
      | scaling => simpa using inKlainermanSpan_zero
      | lorentz α₂ β₂ =>
          rw [funext (lorentz_comm_identity α₁ β₁ α₂ β₂)]
          exact inKlainermanSpan_sub
            (inKlainermanSpan_sub
              (inKlainermanSpan_add
                (inKlainermanSpan_smul _ (inKlainermanSpan_gen _))
                (inKlainermanSpan_smul _ (inKlainermanSpan_gen _)))
              (inKlainermanSpan_smul _ (inKlainermanSpan_gen _)))
            (inKlainermanSpan_smul _ (inKlainermanSpan_gen _))

/-! #### Mask-Indexed Ordered Subword Leibniz Rule -/

/-- Ordered subword of `I` selecting the positions `i : Fin I.length` where `m i = b`, preserving
the left-to-right operator order. -/
def maskSubword {α : Type*} : (I : List α) → (Fin I.length → Bool) → Bool → List α
  | [], _, _ => []
  | a :: I, m, b =>
      if m 0 = b then a :: maskSubword I (fun i ↦ m i.succ) b
      else maskSubword I (fun i ↦ m i.succ) b

@[simp]
theorem maskSubword_nil {α : Type*} (m : Fin ([] : List α).length → Bool) (b : Bool) :
    maskSubword [] m b = [] := by rfl

theorem maskSubword_cons {α : Type*} (a : α) (I : List α)
    (m : Fin (a :: I).length → Bool) (b : Bool) :
    maskSubword (a :: I) m b =
      if m 0 = b then a :: maskSubword I (fun i ↦ m i.succ) b
      else maskSubword I (fun i ↦ m i.succ) b := by rfl

@[simp]
theorem maskSubword_const_false_true {α : Type*} (I : List α) :
    maskSubword I (fun _ ↦ false) true = [] := by
  induction I with | nil => rfl | cons _ _ ih => simp [maskSubword, ih]

@[simp]
theorem maskSubword_const_false_false {α : Type*} (I : List α) :
    maskSubword I (fun _ ↦ false) false = I := by
  induction I with | nil => rfl | cons _ _ ih => simp [maskSubword, ih]

@[simp]
theorem maskSubword_const_true_true {α : Type*} (I : List α) :
    maskSubword I (fun _ ↦ true) true = I := by
  induction I with | nil => rfl | cons _ _ ih => simp [maskSubword, ih]

@[simp]
theorem maskSubword_const_true_false {α : Type*} (I : List α) :
    maskSubword I (fun _ ↦ true) false = [] := by
  induction I with | nil => rfl | cons _ _ ih => simp [maskSubword, ih]

/-- Every masked subword of `I` has length at most `I.length`. -/
theorem maskSubword_length_le {α : Type*} (I : List α) (m : Fin I.length → Bool) (b : Bool) :
    (maskSubword I m b).length ≤ I.length := by
  induction I with
  | nil => simp
  | cons a I ih =>
      rw [maskSubword_cons]; split_ifs
      · exact Nat.succ_le_succ (ih (fun i ↦ m i.succ))
      · exact Nat.le_succ_of_le (ih (fun i ↦ m i.succ))

/-- Complementary masked subwords partition the length of `I`. -/
theorem maskSubword_length_add {α : Type*} (I : List α) (m : Fin I.length → Bool) :
    (maskSubword I m true).length + (maskSubword I m false).length = I.length := by
  induction I with
  | nil => simp
  | cons a I ih =>
      have h := ih (fun i ↦ m i.succ)
      cases hm : m 0 <;> simp [maskSubword, hm] <;> omega

/-- The `false`-subword equals `I` if and only if the mask is identically `false`. -/
theorem maskSubword_false_eq_self_iff {α : Type*} (I : List α) (m : Fin I.length → Bool) :
    maskSubword I m false = I ↔ ∀ i : Fin I.length, m i = false := by
  induction I with
  | nil => simp
  | cons a I ih =>
      constructor
      · intro h
        cases hm0 : m 0
        · simp only [maskSubword_cons, hm0, ↓reduceIte, List.cons.injEq] at h
          exact Fin.cases hm0 ((ih (fun i ↦ m i.succ)).mp h.2)
        · simp only [maskSubword_cons, hm0, Bool.true_eq_false, ↓reduceIte] at h
          have hlen := maskSubword_length_le I (fun i ↦ m i.succ) false
          rw [h] at hlen; simp at hlen
      · intro hall
        simp [maskSubword_cons, hall 0, (ih (fun i ↦ m i.succ)).mpr (fun i ↦ hall i.succ)]

private lemma maskSubword_true_length_pos {α : Type*} :
    ∀ (I : List α) (m : Fin I.length → Bool) (i : Fin I.length),
      m i = true → 0 < (maskSubword I m true).length
  | [], _, i, _ => Fin.elim0 i
  | a :: I, m, i, hi => by
      cases hm0 : m 0
      · refine Fin.cases (fun h0 ↦ by rw [hm0] at h0; cases h0) (fun j hj ↦ ?_) i hi
        simp only [maskSubword_cons, hm0, Bool.false_eq_true, ↓reduceIte]
        exact maskSubword_true_length_pos I (fun k ↦ m k.succ) j hj
      · simp [maskSubword_cons, hm0]

/-- Any mask not identically `false` strictly decreases the length of the `false`-subword. -/
theorem maskSubword_false_length_lt_of_ne {α : Type*} {I : List α} {m : Fin I.length → Bool}
    (hm : m ≠ fun _ ↦ false) :
    (maskSubword I m false).length < I.length := by
  have hex : ∃ i : Fin I.length, m i = true := by
    by_contra! hall; exact hm (funext fun i ↦ by simpa using hall i)
  rcases hex with ⟨i, hi⟩
  have hpos := maskSubword_true_length_pos I m i hi
  have hadd := maskSubword_length_add I m
  omega

section Leibniz

variable {n k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Single-generator Leibniz rule for `lieDeriv` on a scalar-multiplied tensor field `f • T`. -/
theorem lieDeriv_smul (Z : KlainermanGen n) {f : Spacetime n → ℝ} {T : TensorField n k F}
    {p : Spacetime n} (hf : DifferentiableAt ℝ f p) (hT : DifferentiableAt ℝ T p) :
    lieDeriv Z (fun q ↦ f q • T q) p =
      scalarLieDeriv Z f p • T p + f p • lieDeriv Z T p := by
  have hfd : fderiv ℝ (fun q ↦ f q • T q) p =
      f p • fderiv ℝ T p + (fderiv ℝ f p).smulRight (T p) :=
    (hf.hasFDerivAt.smul hT.hasFDerivAt).fderiv
  ext v
  simp only [lieDeriv_apply, scalarLieDeriv_apply, hfd, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_add, Finset.smul_sum]
  abel

private lemma lieDeriv_finset_sum {ι : Type*} (s : Finset ι) (Z : KlainermanGen n)
    {A : ι → TensorField n k F} {p : Spacetime n}
    (hA : ∀ i ∈ s, DifferentiableAt ℝ (A i) p) :
    lieDeriv Z (fun q ↦ ∑ i ∈ s, A i q) p = ∑ i ∈ s, lieDeriv Z (A i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => ext v; simp [lieDeriv_apply]
  | @insert a s ha ih =>
      have ha_diff : DifferentiableAt ℝ (A a) p := hA a (Finset.mem_insert_self a s)
      have hs_diff : DifferentiableAt ℝ (fun q ↦ ∑ i ∈ s, A i q) p :=
        DifferentiableAt.fun_sum fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
      have hcongr : (fun q ↦ ∑ i ∈ insert a s, A i q) = fun q ↦ A a q + ∑ i ∈ s, A i q := by
        ext q v; simp [Finset.sum_insert ha]
      have hfd : fderiv ℝ (fun q ↦ A a q + ∑ i ∈ s, A i q) p =
          fderiv ℝ (A a) p + fderiv ℝ (fun q ↦ ∑ i ∈ s, A i q) p :=
        (ha_diff.hasFDerivAt.fun_add hs_diff.hasFDerivAt).fderiv
      ext v
      rw [hcongr, Finset.sum_insert ha, add_apply,
        ← ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))]
      simp only [lieDeriv_apply, hfd, add_apply, Finset.sum_add_distrib]
      abel

private lemma scalarLieDeriv_mul (Z : KlainermanGen n) {f g : Spacetime n → ℝ} {p : Spacetime n}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    scalarLieDeriv Z (fun q ↦ f q * g q) p =
      scalarLieDeriv Z f p * g p + f p * scalarLieDeriv Z g p := by
  have hfd : fderiv ℝ (fun q ↦ f q * g q) p = f p • fderiv ℝ g p + g p • fderiv ℝ f p :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [scalarLieDeriv_apply, hfd, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma scalarLieDeriv_finset_sum {ι : Type*} (s : Finset ι) (Z : KlainermanGen n)
    {A : ι → Spacetime n → ℝ} {p : Spacetime n}
    (hA : ∀ i ∈ s, DifferentiableAt ℝ (A i) p) :
    scalarLieDeriv Z (fun q ↦ ∑ i ∈ s, A i q) p = ∑ i ∈ s, scalarLieDeriv Z (A i) p := by
  have hfd : fderiv ℝ (fun q ↦ ∑ i ∈ s, A i q) p = ∑ i ∈ s, fderiv ℝ (A i) p :=
    (HasFDerivAt.fun_sum fun i hi ↦ (hA i hi).hasFDerivAt).fderiv
  simp only [scalarLieDeriv_apply, hfd, sum_apply]

/-- Ordered subword Leibniz rule for iterated Klainerman Lie derivatives `lieDerivWord I` on a
smooth scalar multiple `f • T`. -/
theorem lieDerivWord_smul (I : List (KlainermanGen n))
    {f : Spacetime n → ℝ} {T : TensorField n k F}
    (hf : ContDiff ℝ ∞ f) (hT : ContDiff ℝ ∞ T) (p : Spacetime n) :
    lieDerivWord I (fun q ↦ f q • T q) p =
      ∑ m : Fin I.length → Bool,
        scalarLieDerivWord (maskSubword I m true) f p •
          lieDerivWord (maskSubword I m false) T p := by
  induction I generalizing p with
  | nil =>
      dsimp only [List.length_nil]
      rw [Fintype.sum_unique]; simp
  | cons Z I ih =>
      rw [lieDerivWord_cons, funext ih]
      have hdiff_term : ∀ m' : Fin I.length → Bool,
          DifferentiableAt ℝ
            (fun q ↦ scalarLieDerivWord (maskSubword I m' true) f q •
              lieDerivWord (maskSubword I m' false) T q) p := fun m' ↦
        (contDiff_scalarLieDerivWord_infty _ hf).differentiable (by simp) p |>.smul
          ((contDiff_lieDerivWord_infty _ hT).differentiable (by simp) p)
      rw [lieDeriv_finset_sum Finset.univ Z (fun m' _ ↦ hdiff_term m')]
      have hstep : ∀ m' : Fin I.length → Bool,
          lieDeriv Z (fun q ↦ scalarLieDerivWord (maskSubword I m' true) f q •
            lieDerivWord (maskSubword I m' false) T q) p =
          scalarLieDerivWord (Z :: maskSubword I m' true) f p •
            lieDerivWord (maskSubword I m' false) T p +
          scalarLieDerivWord (maskSubword I m' true) f p •
            lieDerivWord (Z :: maskSubword I m' false) T p := fun m' ↦
        lieDeriv_smul Z
          ((contDiff_scalarLieDerivWord_infty _ hf).differentiable (by simp) p)
          ((contDiff_lieDerivWord_infty _ hT).differentiable (by simp) p)
      simp_rw [hstep, Finset.sum_add_distrib]
      symm
      dsimp only [List.length_cons]
      rw [← (Fin.consEquiv (fun _ : Fin (I.length + 1) ↦ Bool)).sum_comp,
        Fintype.sum_prod_type, Fintype.sum_bool]
      simp [Fin.consEquiv, maskSubword_cons]

/-- Ordered subword Leibniz rule for iterated scalar Klainerman derivatives `scalarLieDerivWord I`
acting on the product `f * g` of two smooth scalar functions. -/
theorem scalarLieDerivWord_mul (I : List (KlainermanGen n))
    {f g : Spacetime n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Spacetime n) :
    scalarLieDerivWord I (fun q ↦ f q * g q) p =
      ∑ m : Fin I.length → Bool,
        scalarLieDerivWord (maskSubword I m true) f p *
          scalarLieDerivWord (maskSubword I m false) g p := by
  induction I generalizing p with
  | nil =>
      dsimp only [List.length_nil]
      rw [Fintype.sum_unique]; simp
  | cons Z I ih =>
      rw [scalarLieDerivWord_cons, funext ih]
      have hdiff_term : ∀ m' : Fin I.length → Bool,
          DifferentiableAt ℝ
            (fun q ↦ scalarLieDerivWord (maskSubword I m' true) f q *
              scalarLieDerivWord (maskSubword I m' false) g q) p := fun m' ↦
        (contDiff_scalarLieDerivWord_infty _ hf).differentiable (by simp) p |>.mul
          ((contDiff_scalarLieDerivWord_infty _ hg).differentiable (by simp) p)
      rw [scalarLieDeriv_finset_sum Finset.univ Z (fun m' _ ↦ hdiff_term m')]
      have hstep : ∀ m' : Fin I.length → Bool,
          scalarLieDeriv Z (fun q ↦ scalarLieDerivWord (maskSubword I m' true) f q *
            scalarLieDerivWord (maskSubword I m' false) g q) p =
          scalarLieDerivWord (Z :: maskSubword I m' true) f p *
            scalarLieDerivWord (maskSubword I m' false) g p +
          scalarLieDerivWord (maskSubword I m' true) f p *
            scalarLieDerivWord (Z :: maskSubword I m' false) g p := fun m' ↦
        scalarLieDeriv_mul Z
          ((contDiff_scalarLieDerivWord_infty _ hf).differentiable (by simp) p)
          ((contDiff_scalarLieDerivWord_infty _ hg).differentiable (by simp) p)
      simp_rw [hstep, Finset.sum_add_distrib]
      symm
      dsimp only [List.length_cons]
      rw [← (Fin.consEquiv (fun _ : Fin (I.length + 1) ↦ Bool)).sum_comp,
        Fintype.sum_prod_type, Fintype.sum_bool]
      simp [Fin.consEquiv, maskSubword_cons]

end Leibniz

end KlainermanWave
