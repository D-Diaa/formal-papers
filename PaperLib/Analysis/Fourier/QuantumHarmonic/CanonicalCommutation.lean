module

public import PaperLib.Analysis.Fourier.QuantumHarmonic.EuclideanWeyl

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Canonical Commutation Relations, Heisenberg Uncertainty, and the Heisenberg Central Extension

Develops the position and momentum quadrature operators, bosonic ladder operators on Schwartz
space, Heisenberg uncertainty, Weyl displacement commutation, and the unitary Heisenberg central
extension on Euclidean phase space.

## Main declarations

* `QuantumHarmonic.quadratureQOp`, `QuantumHarmonic.quadraturePOp`,
  `QuantumHarmonic.annihilationSchwartz`, `QuantumHarmonic.creationSchwartz`,
  `QuantumHarmonic.harmonicOscillatorOp`: quadrature, ladder, and harmonic oscillator operators on
  Schwartz space `𝓢(EuclideanSpace ℝ ι, ℂ)`.
* `QuantumHarmonic.quadratureQOp_comm_quadraturePOp`,
  `QuantumHarmonic.annihilationSchwartz_comm_creationSchwartz`: canonical commutation relations
  `[q̂ᵢ, p̂ⱼ] = i δᵢⱼ I` and `[âᵢ, âⱼ†] = δᵢⱼ I` on Schwartz space.
* `QuantumHarmonic.heisenberg_uncertainty`: Heisenberg uncertainty inequality on Schwartz space.
* `QuantumHarmonic.heisenbergDisplaceQ`, `QuantumHarmonic.heisenbergDisplaceP`,
  `QuantumHarmonic.heisenbergDisplaceQ_comm_heisenbergDisplaceP`,
  `QuantumHarmonic.heisenbergDisplace_commute_of_inner_two_pi_mul_int`,
  `QuantumHarmonic.heisenbergDisplace_scaled_basis_commute`: quadrature displacements and their
  Weyl commutation law on `L²(ℝ^ι)`.
* `QuantumHarmonic.EuclideanHeisenbergGroup`, `QuantumHarmonic.heisenbergPhaseIncl`,
  `QuantumHarmonic.heisenbergProj`, `QuantumHarmonic.heisenbergExactSequence`,
  `QuantumHarmonic.euclideanHeisenbergOp`, `QuantumHarmonic.euclideanHeisenbergOp_mul`:
  the central extension `1 → U(1) → H_s → ℝ^{2n} → 0` and its unitary representation.
-/

public section
noncomputable section

namespace QuantumHarmonic

open scoped BigOperators ComplexConjugate FourierTransform InnerProductSpace SchwartzMap
open Complex MeasureTheory Metaplectic

/-! ### 1. Quadrature, Ladder, and Harmonic Oscillator Operators on Schwartz Space -/

section SchwartzCCR

section SchwartzOps

variable {ι : Type*} [Fintype ι]

/-- Position quadrature operator `(q̂ᵢ f)(x) = xᵢ f(x)` on `𝓢(ℝ^ι, ℂ)`. -/
def quadratureQOp (i : ι) :
    𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ ι ↦ (x i : ℂ))

theorem quadratureQOp_def (i : ι) :
    quadratureQOp i =
      SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ ι ↦ (x i : ℂ)) := by rfl

@[simp]
theorem quadratureQOp_apply (i : ι) (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (x : EuclideanSpace ℝ ι) :
    quadratureQOp i f x = (x i : ℂ) * f x := by
  have hclm : Function.HasTemperateGrowth (fun y : EuclideanSpace ℝ ι ↦ (y i : ℂ)) :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
  rw [quadratureQOp_def, SchwartzMap.smulLeftCLM_apply_apply hclm, smul_eq_mul]

/-- Momentum quadrature operator `(p̂ᵢ f)(x) = -i ∂ᵢ f(x)` on `𝓢(ℝ^ι, ℂ)`. -/
def quadraturePOp (i : ι) :
    𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  -Complex.I •
    ((SchwartzMap.evalCLM ℂ (EuclideanSpace ℝ ι) ℂ
        (EuclideanSpace.basisFun ι ℝ i)).comp
      (SchwartzMap.fderivCLM ℂ (EuclideanSpace ℝ ι) ℂ))

theorem quadraturePOp_def (i : ι) :
    quadraturePOp i =
      -Complex.I •
        ((SchwartzMap.evalCLM ℂ (EuclideanSpace ℝ ι) ℂ
            (EuclideanSpace.basisFun ι ℝ i)).comp
          (SchwartzMap.fderivCLM ℂ (EuclideanSpace ℝ ι) ℂ)) := by rfl

@[simp]
theorem quadraturePOp_apply (i : ι) (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (x : EuclideanSpace ℝ ι) :
    quadraturePOp i f x = -Complex.I * fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i) := by
  rw [quadraturePOp_def]
  change -Complex.I *
      ((SchwartzMap.fderivCLM ℂ (EuclideanSpace ℝ ι) ℂ f x)
        (EuclideanSpace.basisFun ι ℝ i)) = _
  rw [SchwartzMap.fderivCLM_apply]

/-- Bosonic annihilation operator `âᵢ = (q̂ᵢ + i p̂ᵢ) / √2` on `𝓢(ℝ^ι, ℂ)`. -/
def annihilationSchwartz (i : ι) :
    𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (quadratureQOp i + Complex.I • quadraturePOp i)

theorem annihilationSchwartz_def (i : ι) :
    annihilationSchwartz i =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (quadratureQOp i + Complex.I • quadraturePOp i) := by rfl

@[simp]
theorem annihilationSchwartz_apply (i : ι) (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (x : EuclideanSpace ℝ ι) :
    annihilationSchwartz i f x =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        ((x i : ℂ) * f x + fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i)) := by
  rw [annihilationSchwartz_def]
  change ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
      (quadratureQOp i f x + Complex.I * quadraturePOp i f x) = _
  rw [quadratureQOp_apply, quadraturePOp_apply]
  linear_combination
    -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i)) * Complex.I_sq

/-- Bosonic creation operator `âᵢ† = (q̂ᵢ - i p̂ᵢ) / √2` on `𝓢(ℝ^ι, ℂ)`. -/
def creationSchwartz (i : ι) :
    𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (quadratureQOp i - Complex.I • quadraturePOp i)

theorem creationSchwartz_def (i : ι) :
    creationSchwartz i =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (quadratureQOp i - Complex.I • quadraturePOp i) := by rfl

@[simp]
theorem creationSchwartz_apply (i : ι) (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (x : EuclideanSpace ℝ ι) :
    creationSchwartz i f x =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        ((x i : ℂ) * f x - fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i)) := by
  rw [creationSchwartz_def]
  change ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
      (quadratureQOp i f x - Complex.I * quadraturePOp i f x) = _
  rw [quadratureQOp_apply, quadraturePOp_apply]
  linear_combination
    (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i)) * Complex.I_sq

end SchwartzOps

/-- Harmonic oscillator Hamiltonian `H = ∑ᵢ âᵢ† âᵢ + |ι| / 2` on `𝓢(ℝ^ι, ℂ)`. -/
def harmonicOscillatorOp (ι : Type*) [Fintype ι] :
    𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  (∑ i : ι, (creationSchwartz i).comp (annihilationSchwartz i)) +
    ((Fintype.card ι : ℂ) / 2) • ContinuousLinearMap.id ℂ _

theorem harmonicOscillatorOp_def (ι : Type*) [Fintype ι] :
    harmonicOscillatorOp ι =
      (∑ i : ι, (creationSchwartz i).comp (annihilationSchwartz i)) +
        ((Fintype.card ι : ℂ) / 2) • ContinuousLinearMap.id ℂ _ := by rfl

section SchwartzRelations

variable {ι : Type*} [Fintype ι]

@[simp]
theorem harmonicOscillatorOp_apply (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (x : EuclideanSpace ℝ ι) :
    harmonicOscillatorOp ι f x =
      (∑ i : ι, creationSchwartz i (annihilationSchwartz i f) x) +
        ((Fintype.card ι : ℂ) / 2) * f x := by
  rw [harmonicOscillatorOp_def]
  change ((∑ i : ι, (creationSchwartz i).comp (annihilationSchwartz i)) f x) +
      ((Fintype.card ι : ℂ) / 2) * f x = _
  simp

/-- Canonical commutation relation `[q̂ᵢ, p̂ⱼ] = i δᵢⱼ I` on Schwartz space. -/
theorem quadratureQOp_comm_quadraturePOp [DecidableEq ι] (i j : ι)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    quadratureQOp i (quadraturePOp j f) - quadraturePOp j (quadratureQOp i f) =
      if i = j then Complex.I • f else 0 := by
  ext x
  simp only [sub_apply, quadratureQOp_apply, quadraturePOp_apply]
  let L₁ : EuclideanSpace ℝ ι →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (y i : ℂ)) L₁ x := L₁.hasFDerivAt
  have h2 : HasFDerivAt (f : EuclideanSpace ℝ ι → ℂ) (fderiv ℝ f x) x := f.hasFDerivAt x
  have hmul := h1.mul h2
  have hfun : (⇑(quadratureQOp i f) : EuclideanSpace ℝ ι → ℂ) =
      (fun y : EuclideanSpace ℝ ι ↦ (y i : ℂ)) * ⇑f :=
    funext fun y ↦ quadratureQOp_apply i f y
  have hfd : fderiv ℝ (⇑(quadratureQOp i f)) x =
      (fun y : EuclideanSpace ℝ ι ↦ (y i : ℂ)) x • fderiv ℝ (⇑f) x + f x • L₁ := by
    rw [hfun]
    convert hmul.fderiv
  rw [hfd]
  have hL1 : L₁ (EuclideanSpace.basisFun ι ℝ j) =
      ((if i = j then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    change ((EuclideanSpace.basisFun ι ℝ j i : ℝ) : ℂ) = _
    have hdot : EuclideanSpace.basisFun ι ℝ j i =
        ⟪EuclideanSpace.basisFun ι ℝ i, EuclideanSpace.basisFun ι ℝ j⟫_ℝ := by
      rw [EuclideanSpace.basisFun_inner]
    rw [hdot, orthonormal_iff_ite.mp (EuclideanSpace.basisFun ι ℝ).orthonormal i j]
  simp only [add_apply, smul_apply, smul_eq_mul, hL1]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Complex.ofReal_one, mul_one, smul_apply, smul_eq_mul]
    ring
  · simp only [hij, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_apply]
    ring

/-- Position quadratures commute: `[q̂ᵢ, q̂ⱼ] = 0` on Schwartz space. -/
private lemma quadratureQOp_comm_self (i j : ι) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    quadratureQOp i (quadratureQOp j f) - quadratureQOp j (quadratureQOp i f) = 0 := by
  ext x; simp [mul_left_comm]

/-- Momentum quadratures commute: `[p̂ᵢ, p̂ⱼ] = 0` on Schwartz space by symmetry of second
derivatives. -/
private lemma quadraturePOp_comm_self (i j : ι) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    quadraturePOp i (quadraturePOp j f) - quadraturePOp j (quadraturePOp i f) = 0 := by
  ext x
  simp only [sub_apply, zero_apply, quadraturePOp_apply]
  let ei := EuclideanSpace.basisFun ι ℝ i
  let ej := EuclideanSpace.basisFun ι ℝ j
  have hC2 : ContDiff ℝ 2 (f : EuclideanSpace ℝ ι → ℂ) := f.smooth 2
  have hcomm : ∀ (u v : EuclideanSpace ℝ ι),
      fderiv ℝ (fun y ↦ fderiv ℝ (⇑f) y u) x v =
        fderiv ℝ (fun y ↦ fderiv ℝ (⇑f) y v) x u := by
    intro u v
    have hfd_fderiv :
        ∀ w, fderiv ℝ (fun y ↦ fderiv ℝ (⇑f) y w) x =
          ((ContinuousLinearMap.apply ℝ ℂ w).comp
            (fderiv ℝ (fderiv ℝ (⇑f)) x)) := fun w ↦ by
      have hf2 : DifferentiableAt ℝ (fderiv ℝ (⇑f)) x :=
        (hC2.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
      exact ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp x hf2.hasFDerivAt).fderiv
    have hsym : (fderiv ℝ (fderiv ℝ (⇑f)) x v) u = (fderiv ℝ (fderiv ℝ (⇑f)) x u) v :=
      (hC2.contDiffAt.isSymmSndFDerivAt (by simp)).eq v u
    simp only [hfd_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact hsym
  have hderiv_j : ∀ (g : 𝓢(EuclideanSpace ℝ ι, ℂ)),
      fderiv ℝ (fun y ↦ -Complex.I * fderiv ℝ (⇑g) y ej) x ei =
        -Complex.I * fderiv ℝ (fun y ↦ fderiv ℝ (⇑g) y ej) x ei := fun g ↦ by
    have hf2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (⇑g) y ej) x := by
      have hg2 : ContDiff ℝ 2 (g : EuclideanSpace ℝ ι → ℂ) := g.smooth 2
      exact (ContinuousLinearMap.apply ℝ ℂ ej).differentiableAt.comp x
        ((hg2.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
    have hc := ((ContinuousLinearMap.lsmul ℂ ℂ (-Complex.I)).restrictScalars ℝ).hasFDerivAt.comp x
      hf2.hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℂ ↦ L ei) hc.fderiv
  have hfn_i : (⇑(quadraturePOp i f) : EuclideanSpace ℝ ι → ℂ) =
      fun y ↦ -Complex.I * fderiv ℝ (⇑f) y ei := funext fun y ↦ quadraturePOp_apply i f y
  have hfn_j : (⇑(quadraturePOp j f) : EuclideanSpace ℝ ι → ℂ) =
      fun y ↦ -Complex.I * fderiv ℝ (⇑f) y ej := funext fun y ↦ quadraturePOp_apply j f y
  rw [hfn_j, hfn_i]
  have hi := hderiv_j f
  have hj : fderiv ℝ (fun y ↦ -Complex.I * fderiv ℝ (⇑f) y ei) x ej =
      -Complex.I * fderiv ℝ (fun y ↦ fderiv ℝ (⇑f) y ei) x ej := by
    have hf2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (⇑f) y ei) x :=
      (ContinuousLinearMap.apply ℝ ℂ ei).differentiableAt.comp x
        ((hC2.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
    have hc := ((ContinuousLinearMap.lsmul ℂ ℂ (-Complex.I)).restrictScalars ℝ).hasFDerivAt.comp x
      hf2.hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℂ ↦ L ej) hc.fderiv
  rw [hi, hj, hcomm ej ei]
  ring

/-- Bosonic ladder canonical commutation relation `[âᵢ, âⱼ†] = δᵢⱼ I` on Schwartz space. -/
theorem annihilationSchwartz_comm_creationSchwartz [DecidableEq ι] (i j : ι)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    annihilationSchwartz i (creationSchwartz j f) -
        creationSchwartz j (annihilationSchwartz i f) =
      if i = j then f else 0 := by
  have hqq : quadratureQOp i (quadratureQOp j f) = quadratureQOp j (quadratureQOp i f) :=
    sub_eq_zero.mp (quadratureQOp_comm_self i j f)
  have hpp : quadraturePOp i (quadraturePOp j f) = quadraturePOp j (quadraturePOp i f) :=
    sub_eq_zero.mp (quadraturePOp_comm_self i j f)
  have hqp := quadratureQOp_comm_quadraturePOp i j f
  have hpq := quadratureQOp_comm_quadraturePOp j i f
  have hinv : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    simp
  ext x
  have hqqx := congrArg (fun φ : 𝓢(EuclideanSpace ℝ ι, ℂ) ↦ φ x) hqq
  have hppx := congrArg (fun φ : 𝓢(EuclideanSpace ℝ ι, ℂ) ↦ φ x) hpp
  have hqpx := congrArg (fun φ : 𝓢(EuclideanSpace ℝ ι, ℂ) ↦ φ x) hqp
  have hpqx := congrArg (fun φ : 𝓢(EuclideanSpace ℝ ι, ℂ) ↦ φ x) hpq
  simp only [sub_apply, annihilationSchwartz_def, creationSchwartz_def, smul_apply, add_apply,
    map_smul, map_add, map_sub, smul_eq_mul]
  have hleft :
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        (quadratureQOp i (quadratureQOp j f) x +
          Complex.I * quadraturePOp i (quadratureQOp j f) x) -
        Complex.I * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
          (quadratureQOp i (quadraturePOp j f) x +
            Complex.I * quadraturePOp i (quadraturePOp j f) x))) -
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        (quadratureQOp j (quadratureQOp i f) x -
          Complex.I * quadraturePOp j (quadratureQOp i f) x) +
        Complex.I * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
          (quadratureQOp j (quadraturePOp i f) x -
            Complex.I * quadraturePOp j (quadraturePOp i f) x))) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
        (-Complex.I *
            (quadratureQOp i (quadraturePOp j f) x - quadraturePOp j (quadratureQOp i f) x) -
          Complex.I *
            (quadratureQOp j (quadraturePOp i f) x - quadraturePOp i (quadratureQOp j f) x)) := by
    rw [hqqx, hppx]
    ring
  rw [hleft, hinv]
  simp only [sub_apply] at hqpx hpqx
  rw [hqpx, hpqx]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, smul_apply, smul_eq_mul]
    linear_combination -(f x) * Complex.I_sq
  · simp [hij, eq_comm]

private lemma schwartz_integral_fderiv_eq_zero (g : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (v : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι, fderiv ℝ g x v = 0 := by
  have hF := congrArg (fun φ : 𝓢(EuclideanSpace ℝ ι, ℂ) ↦ φ 0)
    (SchwartzMap.fourier_lineDerivOp_eq g v)
  have hLHS : (𝓕 (LineDeriv.lineDerivOp v g : 𝓢(EuclideanSpace ℝ ι, ℂ))) 0 =
      ∫ x : EuclideanSpace ℝ ι, fderiv ℝ g x v := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hRHS : ((2 * Real.pi * Complex.I : ℂ) •
      SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) (𝓕 g)) 0 = 0 := by
    have hfun : (inner ℝ · v : EuclideanSpace ℝ ι → ℝ) = ⇑(innerSL ℝ v) :=
      funext fun x ↦ (real_inner_comm x v).symm
    have htg : Function.HasTemperateGrowth (inner ℝ · v : EuclideanSpace ℝ ι → ℝ) :=
      hfun ▸ (innerSL ℝ v).hasTemperateGrowth
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg]
    simp
  rw [hLHS, hRHS] at hF
  exact hF

private lemma schwartz_uncertainty_im_identity (i : ι) (μq : ℝ)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    let qf : 𝓢(EuclideanSpace ℝ ι, ℂ) := quadratureQOp i f - (μq : ℂ) • f
    let pf : 𝓢(EuclideanSpace ℝ ι, ℂ) := quadraturePOp i f
    2 * (⟪qf.toLp 2 volume, pf.toLp 2 volume⟫_ℂ).im = ‖f.toLp 2 volume‖ ^ 2 := by
  intro qf pf
  let cf : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f
  let prodSch : 𝓢(EuclideanSpace ℝ ι, ℂ) := SchwartzMap.smulLeftCLM ℂ (cf : _ → ℂ) qf
  let ei : EuclideanSpace ℝ ι := EuclideanSpace.basisFun ι ℝ i
  have h0 : ∫ x : EuclideanSpace ℝ ι, fderiv ℝ prodSch x ei = 0 :=
    schwartz_integral_fderiv_eq_zero prodSch ei
  have hprod_fun : (prodSch : EuclideanSpace ℝ ι → ℂ) =
      fun y ↦ star (f y) * (((y i - μq : ℝ) : ℂ) * f y) := by
    ext y
    rw [SchwartzMap.smulLeftCLM_apply_apply cf.hasTemperateGrowth]
    simp only [cf, SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, starRingEnd_apply, smul_eq_mul, qf, sub_apply, quadratureQOp_apply,
      smul_apply]
    push_cast
    ring
  have hderiv : ∀ x : EuclideanSpace ℝ ι, fderiv ℝ prodSch x ei =
      star (fderiv ℝ f x ei) * ((x i - μq : ℝ) : ℂ) * f x +
        (star (f x) * f x + star (f x) * (((x i - μq : ℝ) : ℂ) * fderiv ℝ f x ei)) := by
    intro x
    have hf_dx : HasFDerivAt (f : EuclideanSpace ℝ ι → ℂ) (fderiv ℝ f x) x := f.hasFDerivAt x
    have hcf_dx : HasFDerivAt (fun y ↦ star (f y))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hf_dx
    let Lq : EuclideanSpace ℝ ι →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
    have hq_dx : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ((y i - μq : ℝ) : ℂ)) Lq x := by
      have hsub : (fun y : EuclideanSpace ℝ ι ↦ ((y i - μq : ℝ) : ℂ)) =
          fun y ↦ Lq y - (μq : ℂ) := by
        ext y
        simp [Lq]
      rw [hsub]
      exact Lq.hasFDerivAt.sub_const _
    have hqf_dx := hq_dx.mul hf_dx
    have hmul := hcf_dx.mul hqf_dx
    have hfd : fderiv ℝ prodSch x =
        star (f x) • (((x i - μq : ℝ) : ℂ) • fderiv ℝ f x + f x • Lq) +
          (((x i - μq : ℝ) : ℂ) * f x) •
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) := by
      rw [hprod_fun]
      convert hmul.fderiv
    rw [hfd]
    have hLq : Lq ei = 1 := by
      change ((ei i : ℝ) : ℂ) = 1
      have hdot : ei i = ⟪ei, ei⟫_ℝ := by rw [EuclideanSpace.basisFun_inner]
      have h1 : ⟪ei, ei⟫_ℝ = 1 := by simp [ei]
      rw [hdot, h1, Complex.ofReal_one]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply, hLq, mul_one]
    ring
  have hderiv_eq : (fun x : EuclideanSpace ℝ ι ↦ fderiv ℝ prodSch x ei) =
      fun x : EuclideanSpace ℝ ι ↦
        ((‖f x‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * (star (pf x) * qf x - star (qf x) * pf x) := by
    ext x
    rw [hderiv x]
    have hnorm : star (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hqf_x : qf x = ((x i - μq : ℝ) : ℂ) * f x := by
      simp only [qf, sub_apply, quadratureQOp_apply, smul_apply, smul_eq_mul]
      push_cast
      ring
    have hpf_x : pf x = -Complex.I * fderiv ℝ f x ei := quadraturePOp_apply i f x
    have hpf_star : star (pf x) = Complex.I * star (fderiv ℝ f x ei) := by
      rw [hpf_x, star_mul', star_neg, Complex.star_def, Complex.conj_I, neg_neg, mul_comm]
    have hqf_star : star (qf x) = ((x i - μq : ℝ) : ℂ) * star (f x) := by
      rw [hqf_x, star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [hnorm, hpf_star, hqf_star, hqf_x, hpf_x]
    linear_combination (star (fderiv ℝ f x ei) * ((x i - μq : ℝ) : ℂ) * f x +
      ((x i - μq : ℝ) : ℂ) * star (f x) * fderiv ℝ f x ei) * Complex.I_sq
  have hint_norm : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖f x‖ ^ 2) volume :=
    (f.memLp 2 volume).norm.integrable_sq
  have hint_f : Integrable (fun x : EuclideanSpace ℝ ι ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hint_norm
  have hL2_qf_pf : ⟪qf.toLp 2 volume, pf.toLp 2 volume⟫_ℂ =
      ∫ x : EuclideanSpace ℝ ι, star (qf x) * pf x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [qf.coeFn_toLp 2 volume, pf.coeFn_toLp 2 volume] with x h1 h2
    simp only [RCLike.inner_apply, h1, h2, starRingEnd_apply, mul_comm]
  have hL2_pf_qf : ⟪pf.toLp 2 volume, qf.toLp 2 volume⟫_ℂ =
      ∫ x : EuclideanSpace ℝ ι, star (pf x) * qf x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [pf.coeFn_toLp 2 volume, qf.coeFn_toLp 2 volume] with x h1 h2
    simp only [RCLike.inner_apply, h1, h2, starRingEnd_apply, mul_comm]
  have hint1 : Integrable (fun x : EuclideanSpace ℝ ι ↦ star (pf x) * qf x) volume := by
    refine (L2.integrable_inner (pf.toLp 2 volume) (qf.toLp 2 volume)).congr ?_
    filter_upwards [pf.coeFn_toLp 2 volume, qf.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  have hint2 : Integrable (fun x : EuclideanSpace ℝ ι ↦ star (qf x) * pf x) volume := by
    refine (L2.integrable_inner (qf.toLp 2 volume) (pf.toLp 2 volume)).congr ?_
    filter_upwards [qf.coeFn_toLp 2 volume, pf.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  have hnorm_eq : ((‖f.toLp 2 volume‖ ^ 2 : ℝ) : ℂ) =
      ∫ x : EuclideanSpace ℝ ι, ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    have hre : ‖f.toLp 2 volume‖ ^ 2 = ∫ x : EuclideanSpace ℝ ι, ‖f x‖ ^ 2 := by
      have hinner : ((‖f.toLp 2 volume‖ ^ 2 : ℝ) : ℂ) =
          ⟪f.toLp 2 volume, f.toLp 2 volume⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      have hinner_re := congrArg Complex.re hinner
      simp only [Complex.ofReal_re] at hinner_re
      rw [hinner_re, MeasureTheory.L2.inner_def]
      have hae : (fun x : EuclideanSpace ℝ ι ↦
          ⟪(f.toLp 2 volume) x, (f.toLp 2 volume) x⟫_ℂ) =ᵐ[volume]
          fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [f.coeFn_toLp 2 volume] with x hx
        rw [hx, RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
      rw [integral_congr_ae hae]
      have hcomm := congrArg Complex.re (Complex.ofRealCLM.integral_comp_comm hint_norm)
      simpa using hcomm
    rw [hre]
    simpa using (Complex.ofRealCLM.integral_comp_comm hint_norm).symm
  have hsub := integral_sub hint_f ((hint1.sub hint2).const_mul Complex.I)
  have h0' : (∫ x : EuclideanSpace ℝ ι, ((‖f x‖ ^ 2 : ℝ) : ℂ)) -
      ∫ x : EuclideanSpace ℝ ι, Complex.I * (star (pf x) * qf x - star (qf x) * pf x) = 0 := by
    rw [← h0, hderiv_eq]
    simpa [Pi.sub_apply] using hsub.symm
  rw [integral_const_mul, integral_sub hint1 hint2] at h0'
  rw [← hL2_pf_qf, ← hL2_qf_pf, ← hnorm_eq] at h0'
  have hconj : ⟪pf.toLp 2 volume, qf.toLp 2 volume⟫_ℂ =
      starRingEnd ℂ ⟪qf.toLp 2 volume, pf.toLp 2 volume⟫_ℂ :=
    (inner_conj_symm _ _).symm
  have him : Complex.I * (⟪pf.toLp 2 volume, qf.toLp 2 volume⟫_ℂ -
      ⟪qf.toLp 2 volume, pf.toLp 2 volume⟫_ℂ) =
      ((2 * (⟪qf.toLp 2 volume, pf.toLp 2 volume⟫_ℂ).im : ℝ) : ℂ) := by
    rw [hconj, Complex.ext_iff]
    simp [Complex.conj_re, Complex.conj_im]
    ring
  rw [him] at h0'
  have hre := congrArg Complex.re h0'
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith

/-- **Heisenberg uncertainty relation** on Schwartz space `𝓢(ℝ^ι, ℂ)`:
for arbitrary centering shifts `μq, μp : ℝ`, `‖(q̂ᵢ - μq) f‖₂² · ‖(p̂ᵢ - μp) f‖₂² ≥ ‖f‖₂⁴ / 4`. -/
theorem heisenberg_uncertainty (i : ι) (μq μp : ℝ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ‖f.toLp 2 volume‖ ^ 4 / 4 ≤
      ‖(quadratureQOp i f - (μq : ℂ) • f).toLp 2 volume‖ ^ 2 *
        ‖(quadraturePOp i f - (μp : ℂ) • f).toLp 2 volume‖ ^ 2 := by
  let qf : 𝓢(EuclideanSpace ℝ ι, ℂ) := quadratureQOp i f - (μq : ℂ) • f
  let pf0 : 𝓢(EuclideanSpace ℝ ι, ℂ) := quadraturePOp i f
  let pf : 𝓢(EuclideanSpace ℝ ι, ℂ) := quadraturePOp i f - (μp : ℂ) • f
  have hshift : (⟪qf.toLp 2 volume, pf.toLp 2 volume⟫_ℂ).im =
      (⟪qf.toLp 2 volume, pf0.toLp 2 volume⟫_ℂ).im := by
    have hpf : pf.toLp 2 volume = pf0.toLp 2 volume - (μp : ℂ) • f.toLp 2 volume := by
      apply Lp.ext
      filter_upwards [pf.coeFn_toLp 2 volume,
        Lp.coeFn_sub (pf0.toLp 2 volume) ((μp : ℂ) • f.toLp 2 volume),
        pf0.coeFn_toLp 2 volume,
        Lp.coeFn_smul (μp : ℂ) (f.toLp 2 volume),
        f.coeFn_toLp 2 volume] with x h1 h2 h3 h4 h5
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 h4
      rw [h1, h2, h3, h4, h5]
      rfl
    have hqf_real : (⟪qf.toLp 2 volume, f.toLp 2 volume⟫_ℂ).im = 0 := by
      have hint_c : Integrable (fun x : EuclideanSpace ℝ ι ↦
          (((x i - μq : ℝ) * ‖f x‖ ^ 2 : ℝ) : ℂ)) volume := by
        refine (L2.integrable_inner (f.toLp 2 volume) (qf.toLp 2 volume)).congr ?_
        filter_upwards [f.coeFn_toLp 2 volume, qf.coeFn_toLp 2 volume] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, starRingEnd_apply]
        have hqf_x : qf x = ((x i - μq : ℝ) : ℂ) * f x := by
          simp [qf, quadratureQOp_apply]; ring
        have hmul : star (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        rw [hqf_x]
        calc ((x i - μq : ℝ) : ℂ) * f x * star (f x)
            = ((x i - μq : ℝ) : ℂ) * (star (f x) * f x) := by ring
          _ = (((x i - μq : ℝ) * ‖f x‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]; push_cast; rfl
      have hinner : ⟪qf.toLp 2 volume, f.toLp 2 volume⟫_ℂ =
          ∫ x : EuclideanSpace ℝ ι, (((x i - μq : ℝ) * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [qf.coeFn_toLp 2 volume, f.coeFn_toLp 2 volume] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, starRingEnd_apply]
        have hqf_x : qf x = ((x i - μq : ℝ) : ℂ) * f x := by
          simp [qf, quadratureQOp_apply]; ring
        have hmul : star (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        rw [hqf_x, star_mul', Complex.star_def, Complex.conj_ofReal]
        calc f x * (((x i - μq : ℝ) : ℂ) * star (f x))
            = ((x i - μq : ℝ) : ℂ) * (star (f x) * f x) := by ring
          _ = (((x i - μq : ℝ) * ‖f x‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]; push_cast; rfl
      have him := Complex.imCLM.integral_comp_comm hint_c
      have him0 : ∫ x : EuclideanSpace ℝ ι,
          Complex.imCLM (((x i - μq : ℝ) * ‖f x‖ ^ 2 : ℝ) : ℂ) = 0 := by
        simp_rw [Complex.imCLM_apply, Complex.ofReal_im]
        exact integral_zero _ _
      rw [him0] at him
      rw [hinner]
      exact him.symm
    rw [hpf, inner_sub_right, inner_smul_right, Complex.sub_im, Complex.mul_im, hqf_real]
    simp
  have hid := schwartz_uncertainty_im_identity i μq f
  dsimp only at hid
  rw [← hshift] at hid
  have hcs : |((⟪qf.toLp 2 volume, pf.toLp 2 volume⟫_ℂ).im)| ≤
      ‖qf.toLp 2 volume‖ * ‖pf.toLp 2 volume‖ :=
    (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
  have hsq : ‖f.toLp 2 volume‖ ^ 2 ≤ 2 * (‖qf.toLp 2 volume‖ * ‖pf.toLp 2 volume‖) := by
    have habs : (‖f.toLp 2 volume‖ ^ 2 : ℝ) =
        2 * |((⟪qf.toLp 2 volume, pf.toLp 2 volume⟫_ℂ).im)| := by
      have : 0 ≤ ‖f.toLp 2 volume‖ ^ 2 := by positivity
      rw [← hid, abs_of_nonneg (by linarith)]
    linarith
  have h4 : (‖f.toLp 2 volume‖ ^ 2) ^ 2 ≤
      (2 * (‖qf.toLp 2 volume‖ * ‖pf.toLp 2 volume‖)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsq 2
  linarith

end SchwartzRelations

end SchwartzCCR

/-! ### 2. Quadrature Displacements and the Heisenberg Central Extension -/

section QuadratureDisplacements

variable {ι : Type*} [Fintype ι]

/-- Quantum `q`-quadrature displacement `D̂_q(v) = exp(i v q̂)` on `L²(ℝ^ι)`. -/
def heisenbergDisplaceQ (v : EuclideanSpace ℝ ι) :
    EuclideanWeylHilbert ι ≃ₗᵢ[ℂ] EuclideanWeylHilbert ι :=
  Metaplectic.modulateLp 2 ((2 * Real.pi)⁻¹ • v)

theorem heisenbergDisplaceQ_def (v : EuclideanSpace ℝ ι) :
    heisenbergDisplaceQ v = Metaplectic.modulateLp 2 ((2 * Real.pi)⁻¹ • v) := by rfl

@[simp]
theorem heisenbergDisplaceQ_apply (v : EuclideanSpace ℝ ι) (f : EuclideanWeylHilbert ι) :
    heisenbergDisplaceQ v f = Metaplectic.modulateLp 2 ((2 * Real.pi)⁻¹ • v) f := by rfl

/-- Quantum `p`-quadrature displacement `D̂_p(u) = exp(-i u p̂)` on `L²(ℝ^ι)`. -/
def heisenbergDisplaceP (u : EuclideanSpace ℝ ι) :
    EuclideanWeylHilbert ι ≃ₗᵢ[ℂ] EuclideanWeylHilbert ι :=
  Metaplectic.translateLp 2 u

theorem heisenbergDisplaceP_def (u : EuclideanSpace ℝ ι) :
    heisenbergDisplaceP u = Metaplectic.translateLp 2 u := by rfl

@[simp]
theorem heisenbergDisplaceP_apply (u : EuclideanSpace ℝ ι) (f : EuclideanWeylHilbert ι) :
    heisenbergDisplaceP u f = Metaplectic.translateLp 2 u f := by rfl

/-- Quantum Weyl commutation relation `D̂_q(v) D̂_p(u) = exp(i ⟪u, v⟫) D̂_p(u) D̂_q(v)`. -/
theorem heisenbergDisplaceQ_comm_heisenbergDisplaceP (v u : EuclideanSpace ℝ ι)
    (f : EuclideanWeylHilbert ι) :
    heisenbergDisplaceQ v (heisenbergDisplaceP u f) =
      Complex.exp (Complex.I * (⟪u, v⟫_ℝ : ℂ)) •
        heisenbergDisplaceP u (heisenbergDisplaceQ v f) := by
  apply Lp.ext
  filter_upwards [Metaplectic.coeFn_modulateLp 2 ((2 * Real.pi)⁻¹ • v) (heisenbergDisplaceP u f),
    Metaplectic.coeFn_translateLp 2 u f,
    Lp.coeFn_smul (Complex.exp (Complex.I * (⟪u, v⟫_ℝ : ℂ)))
      (heisenbergDisplaceP u (heisenbergDisplaceQ v f)),
    Metaplectic.coeFn_translateLp 2 u (heisenbergDisplaceQ v f),
    (measurePreserving_sub_right volume u).quasiMeasurePreserving.ae_eq_comp
      (Metaplectic.coeFn_modulateLp 2 ((2 * Real.pi)⁻¹ • v) f)]
    with t h1 h2 h3 h4 h5
  simp only [heisenbergDisplaceQ_def, heisenbergDisplaceP_def, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply] at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, h4, h5, Metaplectic.modulateChar_def, Metaplectic.modulateChar_def,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_comm u v]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- Commuting displacement sublattice criterion: when `⟪u, v⟫ ∈ 2π ℤ`, `D̂_q(v)` and `D̂_p(u)`
commute on `L²(ℝ^ι)`. -/
theorem heisenbergDisplace_commute_of_inner_two_pi_mul_int {v u : EuclideanSpace ℝ ι} {k : ℤ}
    (hk : ⟪u, v⟫_ℝ = 2 * Real.pi * (k : ℝ)) (f : EuclideanWeylHilbert ι) :
    heisenbergDisplaceQ v (heisenbergDisplaceP u f) =
      heisenbergDisplaceP u (heisenbergDisplaceQ v f) := by
  rw [heisenbergDisplaceQ_comm_heisenbergDisplaceP, hk]
  have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) = 1 := by
    have harg : Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, one_smul]

/-- Commutation of modular quadrature displacements `D̂_q(√(2π) λ⁻¹ eᵢ)` and
`D̂_p(√(2π) λ eᵢ)` for any `λ ≠ 0`. -/
theorem heisenbergDisplace_scaled_basis_commute (i : ι) {lam : ℝ} (hlam : lam ≠ 0)
    (f : EuclideanWeylHilbert ι) :
    let e := EuclideanSpace.basisFun ι ℝ i
    heisenbergDisplaceQ ((Real.sqrt (2 * Real.pi) * lam⁻¹) • e)
        (heisenbergDisplaceP ((Real.sqrt (2 * Real.pi) * lam) • e) f) =
      heisenbergDisplaceP ((Real.sqrt (2 * Real.pi) * lam) • e)
        (heisenbergDisplaceQ ((Real.sqrt (2 * Real.pi) * lam⁻¹) • e) f) := by
  intro e
  apply heisenbergDisplace_commute_of_inner_two_pi_mul_int (k := 1)
  rw [real_inner_smul_left, real_inner_smul_right,
    show ⟪e, e⟫_ℝ = 1 by simp [e]]
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  calc (Real.sqrt (2 * Real.pi) * lam) * (Real.sqrt (2 * Real.pi) * lam⁻¹ * 1)
      = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * (lam * lam⁻¹) := by ring
    _ = 2 * Real.pi * ((1 : ℤ) : ℝ) := by rw [hsq, mul_inv_cancel₀ hlam]; ring

end QuadratureDisplacements

/-- The Euclidean Heisenberg central extension group `H_s` with underlying set
`Circle × EuclideanSpace ℝ (ι ⊕ ι)` and group law governed by the Schrödinger-Weyl multiplier
`schrodingerWeylMultiplier s`. -/
@[ext]
structure EuclideanHeisenbergGroup (s : ℝ) (ι : Type*) [Fintype ι] where
  /-- Central `U(1)` phase factor. -/
  phase : Circle
  /-- Phase-space displacement vector in `ℝ^{2n}`. -/
  vec : EuclideanSpace ℝ (ι ⊕ ι)

/-- Group instance on `EuclideanHeisenbergGroup s ι` with multiplication
`(λ₁, z₁) * (λ₂, z₂) = (λ₁ λ₂ m_s(z₁, z₂), z₁ + z₂)`. -/
instance instGroupEuclideanHeisenbergGroup (s : ℝ) (ι : Type*) [Fintype ι] :
    Group (EuclideanHeisenbergGroup s ι) where
  one := ⟨1, 0⟩
  mul a b := ⟨a.phase * b.phase *
    schrodingerWeylMultiplier s (Multiplicative.ofAdd a.vec) (Multiplicative.ofAdd b.vec),
    a.vec + b.vec⟩
  inv a := ⟨a.phase⁻¹, -a.vec⟩
  mul_assoc a b c := by
    refine EuclideanHeisenbergGroup.ext ?_ (add_assoc a.vec b.vec c.vec)
    change a.phase * b.phase *
        schrodingerWeylMultiplier s (Multiplicative.ofAdd a.vec) (Multiplicative.ofAdd b.vec) *
        c.phase *
        schrodingerWeylMultiplier s (Multiplicative.ofAdd (a.vec + b.vec))
          (Multiplicative.ofAdd c.vec) =
      a.phase * (b.phase * c.phase *
        schrodingerWeylMultiplier s (Multiplicative.ofAdd b.vec) (Multiplicative.ofAdd c.vec)) *
        schrodingerWeylMultiplier s (Multiplicative.ofAdd a.vec)
          (Multiplicative.ofAdd (b.vec + c.vec))
    have hphase :
        schrodingerWeylMultiplier s (Multiplicative.ofAdd a.vec) (Multiplicative.ofAdd b.vec) *
          schrodingerWeylMultiplier s (Multiplicative.ofAdd (a.vec + b.vec))
            (Multiplicative.ofAdd c.vec) =
        schrodingerWeylMultiplier s (Multiplicative.ofAdd b.vec) (Multiplicative.ofAdd c.vec) *
          schrodingerWeylMultiplier s (Multiplicative.ofAdd a.vec)
            (Multiplicative.ofAdd (b.vec + c.vec)) := by
      simp only [schrodingerWeylMultiplier_apply, toAdd_ofAdd,
        Metaplectic.symplecticForm_add_left, Metaplectic.symplecticForm_add_right, ← Circle.exp_add]
      congr 1
      ring
    calc a.phase * b.phase *
          schrodingerWeylMultiplier s (Multiplicative.ofAdd a.vec) (Multiplicative.ofAdd b.vec) *
          c.phase *
          schrodingerWeylMultiplier s (Multiplicative.ofAdd (a.vec + b.vec))
            (Multiplicative.ofAdd c.vec)
        = a.phase * (b.phase * c.phase) *
            (schrodingerWeylMultiplier s
                (Multiplicative.ofAdd a.vec) (Multiplicative.ofAdd b.vec) *
              schrodingerWeylMultiplier s
                (Multiplicative.ofAdd (a.vec + b.vec)) (Multiplicative.ofAdd c.vec)) := by
            ac_rfl
      _ = a.phase * (b.phase * c.phase) *
            (schrodingerWeylMultiplier s
                (Multiplicative.ofAdd b.vec) (Multiplicative.ofAdd c.vec) *
              schrodingerWeylMultiplier s
                (Multiplicative.ofAdd a.vec) (Multiplicative.ofAdd (b.vec + c.vec))) := by
            rw [hphase]
      _ = _ := by ac_rfl
  one_mul a := by
    refine EuclideanHeisenbergGroup.ext ?_ (zero_add a.vec)
    change 1 * a.phase *
        schrodingerWeylMultiplier s
          (Multiplicative.ofAdd (0 : EuclideanSpace ℝ (ι ⊕ ι)))
          (Multiplicative.ofAdd a.vec) = a.phase
    simp [schrodingerWeylMultiplier_apply]
  mul_one a := by
    refine EuclideanHeisenbergGroup.ext ?_ (add_zero a.vec)
    change a.phase * 1 *
        schrodingerWeylMultiplier s
          (Multiplicative.ofAdd a.vec)
          (Multiplicative.ofAdd (0 : EuclideanSpace ℝ (ι ⊕ ι))) = a.phase
    simp [schrodingerWeylMultiplier_apply]
  inv_mul_cancel a := by
    refine EuclideanHeisenbergGroup.ext ?_ (neg_add_cancel a.vec)
    change a.phase⁻¹ * a.phase *
        schrodingerWeylMultiplier s
          (Multiplicative.ofAdd (-a.vec)) (Multiplicative.ofAdd a.vec) = 1
    simp [schrodingerWeylMultiplier_apply]

namespace EuclideanHeisenbergGroup

@[simp]
theorem one_phase (s : ℝ) (ι : Type*) [Fintype ι] :
    (1 : EuclideanHeisenbergGroup s ι).phase = 1 := by rfl

@[simp]
theorem one_vec (s : ℝ) (ι : Type*) [Fintype ι] :
    (1 : EuclideanHeisenbergGroup s ι).vec = 0 := by rfl

@[simp]
theorem mul_phase {s : ℝ} {ι : Type*} [Fintype ι] (a b : EuclideanHeisenbergGroup s ι) :
    (a * b).phase = a.phase * b.phase *
      schrodingerWeylMultiplier s (Multiplicative.ofAdd a.vec) (Multiplicative.ofAdd b.vec) := by
  rfl

@[simp]
theorem mul_vec {s : ℝ} {ι : Type*} [Fintype ι] (a b : EuclideanHeisenbergGroup s ι) :
    (a * b).vec = a.vec + b.vec := by rfl

@[simp]
theorem inv_phase {s : ℝ} {ι : Type*} [Fintype ι] (a : EuclideanHeisenbergGroup s ι) :
    a⁻¹.phase = a.phase⁻¹ := by rfl

@[simp]
theorem inv_vec {s : ℝ} {ι : Type*} [Fintype ι] (a : EuclideanHeisenbergGroup s ι) :
    a⁻¹.vec = -a.vec := by rfl

end EuclideanHeisenbergGroup

/-- Central inclusion `U(1) →* EuclideanHeisenbergGroup s ι`. -/
def heisenbergPhaseIncl (s : ℝ) (ι : Type*) [Fintype ι] :
    Circle →* EuclideanHeisenbergGroup s ι where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' c₁ c₂ := by
    refine EuclideanHeisenbergGroup.ext ?_ (add_zero (0 : EuclideanSpace ℝ (ι ⊕ ι))).symm
    change c₁ * c₂ =
      c₁ * c₂ * schrodingerWeylMultiplier s
        (Multiplicative.ofAdd (0 : EuclideanSpace ℝ (ι ⊕ ι)))
        (Multiplicative.ofAdd (0 : EuclideanSpace ℝ (ι ⊕ ι)))
    simp [schrodingerWeylMultiplier_apply]

theorem heisenbergPhaseIncl_def (s : ℝ) (ι : Type*) [Fintype ι] (c : Circle) :
    heisenbergPhaseIncl s ι c = ⟨c, 0⟩ := by rfl

@[simp]
theorem heisenbergPhaseIncl_apply (s : ℝ) (ι : Type*) [Fintype ι] (c : Circle) :
    heisenbergPhaseIncl s ι c = ⟨c, 0⟩ := by rfl

/-- Quotient projection `EuclideanHeisenbergGroup s ι →* EuclideanWeylPhase ι`. -/
def heisenbergProj (s : ℝ) (ι : Type*) [Fintype ι] :
    EuclideanHeisenbergGroup s ι →* EuclideanWeylPhase ι where
  toFun g := Multiplicative.ofAdd g.vec
  map_one' := rfl
  map_mul' a b := by
    change Multiplicative.ofAdd (a.vec + b.vec) =
      Multiplicative.ofAdd a.vec * Multiplicative.ofAdd b.vec
    rw [ofAdd_add]

theorem heisenbergProj_def (s : ℝ) (ι : Type*) [Fintype ι]
    (g : EuclideanHeisenbergGroup s ι) :
    heisenbergProj s ι g = Multiplicative.ofAdd g.vec := by rfl

@[simp]
theorem heisenbergProj_apply (s : ℝ) (ι : Type*) [Fintype ι]
    (g : EuclideanHeisenbergGroup s ι) :
    heisenbergProj s ι g = Multiplicative.ofAdd g.vec := by rfl

section HeisenbergOps

variable {ι : Type*} [Fintype ι]

/-- Short exact sequence `1 → U(1) → H_s → ℝ^{2n} → 0` for `EuclideanHeisenbergGroup s ι`. -/
theorem heisenbergExactSequence (s : ℝ) :
    Function.Injective (heisenbergPhaseIncl s ι) ∧
      Function.Surjective (heisenbergProj s ι) ∧
      MonoidHom.ker (heisenbergProj s ι) = (heisenbergPhaseIncl s ι).range := by
  refine ⟨?_, ?_, ?_⟩
  · intro c₁ c₂ h
    simpa [heisenbergPhaseIncl_apply] using congrArg EuclideanHeisenbergGroup.phase h
  · intro z
    exact ⟨⟨1, z.toAdd⟩, by simp⟩
  · ext g
    simp only [MonoidHom.mem_ker, MonoidHom.mem_range, heisenbergProj_apply,
      heisenbergPhaseIncl_apply]
    constructor
    · intro h
      refine ⟨g.phase, EuclideanHeisenbergGroup.ext rfl ?_⟩
      change 0 = g.vec
      simpa using congrArg Multiplicative.toAdd h.symm
    · rintro ⟨c, rfl⟩
      rfl

/-- Unitary operator representing `(λ, z) ∈ EuclideanHeisenbergGroup s ι` on `L²(ℝ^ι)`:
`U_s(λ, z) = λ • schrodingerWeylOp s (ofAdd z)`. -/
def euclideanHeisenbergOp (s : ℝ) (g : EuclideanHeisenbergGroup s ι) :
    EuclideanWeylHilbert ι →L[ℂ] EuclideanWeylHilbert ι :=
  (g.phase : ℂ) • schrodingerWeylOp s (Multiplicative.ofAdd g.vec)

theorem euclideanHeisenbergOp_def (s : ℝ) (g : EuclideanHeisenbergGroup s ι) :
    euclideanHeisenbergOp s g =
      (g.phase : ℂ) • schrodingerWeylOp s (Multiplicative.ofAdd g.vec) := by rfl

@[simp]
theorem euclideanHeisenbergOp_apply (s : ℝ) (g : EuclideanHeisenbergGroup s ι)
    (f : EuclideanWeylHilbert ι) :
    euclideanHeisenbergOp s g f =
      (g.phase : ℂ) • schrodingerWeylOp s (Multiplicative.ofAdd g.vec) f := by rfl

/-- The identity element of `EuclideanHeisenbergGroup s ι` acts as the identity operator. -/
theorem euclideanHeisenbergOp_one (s : ℝ) :
    euclideanHeisenbergOp s (1 : EuclideanHeisenbergGroup s ι) =
      ContinuousLinearMap.id ℂ (EuclideanWeylHilbert ι) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  change ((1 : Circle) : ℂ) • schrodingerWeylOp s (1 : EuclideanWeylPhase ι) f = f
  rw [Circle.coe_one, one_smul, (isUnitaryProjectiveRep_schrodingerWeyl s).map_one_apply]

/-- `euclideanHeisenbergOp s` lifts the projective Schrödinger-Weyl representation to a genuine
operator homomorphism on `EuclideanHeisenbergGroup s ι`. -/
theorem euclideanHeisenbergOp_mul (s : ℝ) (a b : EuclideanHeisenbergGroup s ι) :
    euclideanHeisenbergOp s (a * b) =
      euclideanHeisenbergOp s a * euclideanHeisenbergOp s b := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  change ((a * b).phase : ℂ) •
      schrodingerWeylOp s (Multiplicative.ofAdd (a.vec + b.vec)) f =
    (a.phase : ℂ) • schrodingerWeylOp s (Multiplicative.ofAdd a.vec)
      ((b.phase : ℂ) • schrodingerWeylOp s (Multiplicative.ofAdd b.vec) f)
  have hmul := (isUnitaryProjectiveRep_schrodingerWeyl s).map_mul_apply
    (Multiplicative.ofAdd a.vec) (Multiplicative.ofAdd b.vec) f
  have hadd : Multiplicative.ofAdd a.vec * Multiplicative.ofAdd b.vec =
      Multiplicative.ofAdd (a.vec + b.vec) := (ofAdd_add a.vec b.vec).symm
  rw [hadd] at hmul
  have hphase : ((a * b).phase : ℂ) = (a.phase : ℂ) * (b.phase : ℂ) *
      (schrodingerWeylMultiplier s (Multiplicative.ofAdd a.vec)
        (Multiplicative.ofAdd b.vec) : ℂ) := by
    change ((a.phase * b.phase *
      schrodingerWeylMultiplier s (Multiplicative.ofAdd a.vec)
        (Multiplicative.ofAdd b.vec) : Circle) : ℂ) = _
    simp [Circle.coe_mul]
  rw [map_smul, hmul, smul_smul, smul_smul, hphase]

end HeisenbergOps

end QuantumHarmonic

end
