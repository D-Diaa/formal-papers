module

public import PaperLib.Analysis.SpecialFunctions.OrnsteinUhlenbeck
public import PaperLib.Probability.Control.ExitTimeVerification

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Controlled Elliptic Operators and First-Order PhiBE Surrogate Approximation

Matrix-diffusion controlled second-order elliptic operators, first-order Physics-informed Bellman
Equation (PhiBE) surrogate drift and diffusion coefficients extracted from discrete-time transition
kernels, the optimal-PhiBE value equation, the canonical `O(Δt)` spatial `C¹`/`C²` PhiBE surrogate
error predicate (`HasFirstOrderPhiBEBound`, corresponding to the first-order moment-expansion
bounds of Zhu, Zhang, and Zhang (2025)), and an unconditional one-dimensional linear-Gaussian
(controlled Ornstein–Uhlenbeck) realization establishing `HasFirstOrderPhiBEBound` under standard
Lean axioms.

## Main declarations

* `ProbabilityTheory.controlledEllipticOp`, `_def`, `_apply`,
  `_mul_transpose_eq_homEllipticOp`, `_eq_sum`, `_const`, `_zero`, `_neg`, `_smul`, `_add`, `_sub`:
  second-order controlled generator with explicit matrix diffusion
  `cov : E → A → Matrix (Fin d) (Fin d) ℝ`.
* `ProbabilityTheory.phiBEDrift`, `_def`, `_apply`, `_zero_dt`, `_dirac`: first-order PhiBE
  surrogate drift `(Δt)⁻¹ ∫ (s' - s) dρ(s' | s, a)`.
* `ProbabilityTheory.phiBEDiffusion`, `_def`, `_apply`, `_zero_dt`, `_dirac`, `_symm`,
  `_posSemidef`: first-order PhiBE surrogate diffusion
  `(Δt)⁻¹ ∫ (s' - s)(s' - s)ᵀ dρ(s' | s, a)`.
* `ProbabilityTheory.IsOptimalPhiBESolution`, `_iff`, `exists_isOptimalPhiBESolution_const`,
  `exists_not_isOptimalPhiBESolution`: optimal-PhiBE Bellman equation and witnesses.
* `ProbabilityTheory.HasFirstOrderPhiBEBound`, `_iff`,
  `exists_not_hasFirstOrderPhiBEBound_nonSmooth`: canonical first-order `O(Δt)` spatial
  `C¹`/`C²` surrogate approximation predicate and regularity sharpness witness.
* `ProbabilityTheory.ouPhiBEKernel`, `_def`, `instIsProbabilityMeasureOuPhiBEKernel`,
  `phiBEDrift_ouPhiBEKernel`, `phiBEDiffusion_ouPhiBEKernel`,
  `exists_hasFirstOrderPhiBEBound_ouPhiBEKernel`: unconditional 1D controlled Ornstein–Uhlenbeck
  verification under standard Lean axioms.
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal NNReal Gradient Matrix RealInnerProductSpace

/-! ### Controlled second-order elliptic operator with explicit diffusion matrix -/

section EllipticOp

variable {d d' : ℕ} {A : Type*}
variable (b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
variable (cov : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d) ℝ)

/-- Controlled second-order elliptic generator
`(ℒ_{b,cov} V)(s, a) = ⟪b(s, a), ∇ V(s)⟫_ℝ + (1 / 2) tr(cov(s, a) ∇² V(s))`. -/
def controlledEllipticOp (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  ⟪b s a, gradient V s⟫_ℝ + (1 / 2 : ℝ) * Matrix.trace (cov s a * hessianMatrix V s)

theorem controlledEllipticOp_def (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    controlledEllipticOp b cov V = fun s a ↦
      ⟪b s a, gradient V s⟫_ℝ + (1 / 2 : ℝ) * Matrix.trace (cov s a * hessianMatrix V s) := by
  ext s a; rw [controlledEllipticOp]

@[simp, grind =] theorem controlledEllipticOp_apply (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (a : A) :
    controlledEllipticOp b cov V s a =
      ⟪b s a, gradient V s⟫_ℝ + (1 / 2 : ℝ) * Matrix.trace (cov s a * hessianMatrix V s) := by
  rw [controlledEllipticOp]

/-- When `cov(s, a) = σ(s, a) σ(s, a)ᵀ`, `controlledEllipticOp` coincides with the zero-discount
`homEllipticOp` of `ExitTimeVerification`. -/
theorem controlledEllipticOp_mul_transpose_eq_homEllipticOp
    (σ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (s : EuclideanSpace ℝ (Fin d)) (a : A) :
    controlledEllipticOp b (fun s' a' ↦ σ s' a' * (σ s' a')ᵀ) V s a =
      homEllipticOp b σ 0 a V s := by
  rw [controlledEllipticOp_apply, homEllipticOp_apply, zero_mul, sub_zero]

/-- Coordinate sum representation of `controlledEllipticOp` at a `C²` point `s`. -/
theorem controlledEllipticOp_eq_sum {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 2 V s) (a : A) :
    controlledEllipticOp b cov V s a =
      (∑ i : Fin d, b s a i * gradient V s i) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, cov s a i j * hessianMatrix V s i j := by
  rw [controlledEllipticOp_apply]
  congr 1
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · congr 1
    dsimp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : hessianMatrix V s j i = hessianMatrix V s i j := by
      rw [← Matrix.transpose_apply (hessianMatrix V s) i j, hessianMatrix_transpose hV]
    rw [hsymm]

/-- Evaluation of `controlledEllipticOp` on a constant scalar function yields `0`. -/
theorem controlledEllipticOp_const (c : ℝ) (s : EuclideanSpace ℝ (Fin d)) (a : A) :
    controlledEllipticOp b cov (fun _ ↦ c) s a = 0 := by
  rw [controlledEllipticOp_apply, gradient,
    show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) s = 0 from fderiv_const_apply c,
    map_zero, hessianMatrix_const]
  simp

/-- Evaluation of `controlledEllipticOp` on the zero function yields `0`. -/
theorem controlledEllipticOp_zero (s : EuclideanSpace ℝ (Fin d)) (a : A) :
    controlledEllipticOp b cov 0 s a = 0 :=
  controlledEllipticOp_const b cov 0 s a

/-- Pointwise negation compatibility of `controlledEllipticOp`. -/
theorem controlledEllipticOp_neg (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (a : A) :
    controlledEllipticOp b cov (-V) s a = -controlledEllipticOp b cov V s a := by
  rw [controlledEllipticOp_apply, controlledEllipticOp_apply, TauCeti.gradient_neg,
    hessianMatrix_neg, inner_neg_right, Matrix.mul_neg, Matrix.trace_neg]
  ring

/-- Pointwise scalar multiplication compatibility of `controlledEllipticOp`. -/
theorem controlledEllipticOp_smul (r : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (a : A) :
    controlledEllipticOp b cov (r • V) s a = r * controlledEllipticOp b cov V s a := by
  rw [controlledEllipticOp_apply, controlledEllipticOp_apply, TauCeti.gradient_const_smul,
    conj_trivial, hessianMatrix_smul, real_inner_smul_right, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- Pointwise additivity of `controlledEllipticOp` at points where both functions are `C²`. -/
theorem controlledEllipticOp_add {V₁ V₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : EuclideanSpace ℝ (Fin d)} (h₁ : ContDiffAt ℝ 2 V₁ s) (h₂ : ContDiffAt ℝ 2 V₂ s)
    (a : A) :
    controlledEllipticOp b cov (V₁ + V₂) s a =
      controlledEllipticOp b cov V₁ s a + controlledEllipticOp b cov V₂ s a := by
  rw [controlledEllipticOp_apply, controlledEllipticOp_apply, controlledEllipticOp_apply,
    TauCeti.gradient_add (h₁.differentiableAt two_ne_zero) (h₂.differentiableAt two_ne_zero),
    hessianMatrix_add h₁ h₂, inner_add_right, Matrix.mul_add, Matrix.trace_add]
  ring

/-- Pointwise subtractivity of `controlledEllipticOp` at points where both functions are `C²`. -/
theorem controlledEllipticOp_sub {V₁ V₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : EuclideanSpace ℝ (Fin d)} (h₁ : ContDiffAt ℝ 2 V₁ s) (h₂ : ContDiffAt ℝ 2 V₂ s)
    (a : A) :
    controlledEllipticOp b cov (V₁ - V₂) s a =
      controlledEllipticOp b cov V₁ s a - controlledEllipticOp b cov V₂ s a := by
  rw [sub_eq_add_neg, controlledEllipticOp_add b cov h₁ (show ContDiffAt ℝ 2 (-V₂) s from h₂.neg) a,
    controlledEllipticOp_neg, ← sub_eq_add_neg]

end EllipticOp

/-! ### First-order PhiBE surrogate coefficients and optimal-PhiBE equation -/

section PhiBESurrogate

variable {d : ℕ} {A : Type*}

/-- First-order PhiBE surrogate drift
`b̂(s, a) = (Δt)⁻¹ ∫ (s' - s) dρ_{Δt}(s' | s, a)` extracted from a transition kernel `ρ`. -/
def phiBEDrift (ρ : EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (s : EuclideanSpace ℝ (Fin d)) (a : A) : EuclideanSpace ℝ (Fin d) :=
  dt⁻¹ • ∫ s', (s' - s) ∂(ρ s a)

theorem phiBEDrift_def
    (ρ : EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d))) (dt : ℝ) :
    phiBEDrift ρ dt = fun s a ↦ dt⁻¹ • ∫ s', (s' - s) ∂(ρ s a) := by
  ext s a; rw [phiBEDrift]

@[simp, grind =] theorem phiBEDrift_apply
    (ρ : EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d))) (dt : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (a : A) :
    phiBEDrift ρ dt s a = dt⁻¹ • ∫ s', (s' - s) ∂(ρ s a) := by
  rw [phiBEDrift]

/-- At `dt = 0`, `phiBEDrift` vanishes identically. -/
theorem phiBEDrift_zero_dt
    (ρ : EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d)) (a : A) :
    phiBEDrift ρ 0 s a = 0 := by
  rw [phiBEDrift_apply, inv_zero, zero_smul]

/-- For the stationary Dirac transition kernel `s' ↦ Measure.dirac s'`, `phiBEDrift` vanishes. -/
theorem phiBEDrift_dirac (dt : ℝ) (s : EuclideanSpace ℝ (Fin d)) (a : A) :
    phiBEDrift (fun s' _ ↦ Measure.dirac s') dt s a = 0 := by
  rw [phiBEDrift_apply, integral_dirac, sub_self, smul_zero]

/-- First-order PhiBE surrogate diffusion covariance rate
`cov̂(s, a) = (Δt)⁻¹ ∫ (s' - s)(s' - s)ᵀ dρ_{Δt}(s' | s, a)`. -/
def phiBEDiffusion (ρ : EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (s : EuclideanSpace ℝ (Fin d)) (a : A) : Matrix (Fin d) (Fin d) ℝ :=
  dt⁻¹ • Matrix.of fun i j ↦ ∫ s', (s' i - s i) * (s' j - s j) ∂(ρ s a)

theorem phiBEDiffusion_def
    (ρ : EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d))) (dt : ℝ) :
    phiBEDiffusion ρ dt = fun s a ↦
      dt⁻¹ • Matrix.of fun i j ↦ ∫ s', (s' i - s i) * (s' j - s j) ∂(ρ s a) := by
  ext s a i j; rw [phiBEDiffusion]

@[simp, grind =] theorem phiBEDiffusion_apply
    (ρ : EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d))) (dt : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (a : A) (i j : Fin d) :
    phiBEDiffusion ρ dt s a i j =
      dt⁻¹ * ∫ s', (s' i - s i) * (s' j - s j) ∂(ρ s a) := by
  rw [phiBEDiffusion, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- At `dt = 0`, `phiBEDiffusion` vanishes identically. -/
theorem phiBEDiffusion_zero_dt
    (ρ : EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d)) (a : A) :
    phiBEDiffusion ρ 0 s a = 0 := by
  ext i j; rw [phiBEDiffusion_apply, Matrix.zero_apply, inv_zero, zero_mul]

/-- For the stationary Dirac transition kernel `s' ↦ Measure.dirac s'`, `phiBEDiffusion`
vanishes identically. -/
theorem phiBEDiffusion_dirac (dt : ℝ) (s : EuclideanSpace ℝ (Fin d)) (a : A) :
    phiBEDiffusion (fun s' _ ↦ Measure.dirac s') dt s a = 0 := by
  ext i j
  simp [phiBEDiffusion_apply, integral_dirac]

/-- Symmetry of `phiBEDiffusion ρ dt s a` for every kernel `ρ`. -/
theorem phiBEDiffusion_symm
    (ρ : EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (s : EuclideanSpace ℝ (Fin d)) (a : A) :
    (phiBEDiffusion ρ dt s a).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, phiBEDiffusion_apply, phiBEDiffusion_apply]
  congr 1; exact integral_congr_ae (ae_of_all _ fun s' ↦ mul_comm _ _)

/-- Positive semidefiniteness of `phiBEDiffusion ρ dt s a` when `0 ≤ dt` and the coordinate
displacements `s' ↦ s' i - s i` lie in `L²(ρ s a)`. -/
theorem phiBEDiffusion_posSemidef
    {ρ : EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d))}
    {dt : ℝ} (hdt : 0 ≤ dt) {s : EuclideanSpace ℝ (Fin d)} {a : A}
    (hL2 : ∀ i : Fin d, MemLp (fun s' : EuclideanSpace ℝ (Fin d) ↦ s' i - s i) 2 (ρ s a)) :
    (phiBEDiffusion ρ dt s a).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (phiBEDiffusion_symm ρ dt s a)) fun v ↦ ?_
  simp only [star_trivial]
  have hint : ∀ i j : Fin d,
      Integrable (fun s' : EuclideanSpace ℝ (Fin d) ↦
        (v i * (s' i - s i)) * (v j * (s' j - s j))) (ρ s a) := fun i j ↦
    ((hL2 i).const_mul (v i)).integrable_mul ((hL2 j).const_mul (v j))
  have hsum_int : ∀ i : Fin d,
      Integrable (fun s' : EuclideanSpace ℝ (Fin d) ↦
        ∑ j : Fin d, (v i * (s' i - s i)) * (v j * (s' j - s j))) (ρ s a) := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j
  have hdot : dotProduct v (phiBEDiffusion ρ dt s a *ᵥ v) =
      dt⁻¹ * ∫ s', (∑ i : Fin d, v i * (s' i - s i)) ^ 2 ∂(ρ s a) := by
    simp only [dotProduct, Matrix.mulVec, phiBEDiffusion_apply]
    calc ∑ i : Fin d, v i * ∑ j : Fin d, dt⁻¹ *
          (∫ s', (s' i - s i) * (s' j - s j) ∂(ρ s a)) * v j
      _ = ∑ i : Fin d, ∑ j : Fin d,
            dt⁻¹ * ∫ s', (v i * (s' i - s i)) * (v j * (s' j - s j)) ∂(ρ s a) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          calc v i * (dt⁻¹ * (∫ s', (s' i - s i) * (s' j - s j) ∂(ρ s a)) * v j)
            _ = dt⁻¹ * ((v i * v j) * ∫ s', (s' i - s i) * (s' j - s j) ∂(ρ s a)) := by ring
            _ = dt⁻¹ * ∫ s', (v i * v j) * ((s' i - s i) * (s' j - s j)) ∂(ρ s a) := by
                rw [integral_const_mul]
            _ = dt⁻¹ * ∫ s', (v i * (s' i - s i)) * (v j * (s' j - s j)) ∂(ρ s a) := by
                congr 2; ext s'; ring
      _ = dt⁻¹ * ∑ i : Fin d,
            ∫ s', ∑ j : Fin d, (v i * (s' i - s i)) * (v j * (s' j - s j)) ∂(ρ s a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, integral_finsetSum Finset.univ fun j _ ↦ hint i j]
      _ = dt⁻¹ * ∫ s', (∑ i : Fin d, v i * (s' i - s i)) ^ 2 ∂(ρ s a) := by
          rw [← integral_finsetSum Finset.univ fun i _ ↦ hsum_int i]
          congr 1; refine integral_congr_ae (ae_of_all _ fun s' ↦ ?_)
          dsimp only; rw [sq, Finset.sum_mul_sum]
  rw [hdot]
  exact mul_nonneg (inv_nonneg.mpr hdt) (integral_nonneg fun s' ↦ sq_nonneg _)

/-- Optimal-PhiBE value equation: `β V(s) = sup_{a ∈ A} {r(s, a) + ℒ_{b̂, cov̂} V(s, a)}` for
every state `s`, together with pointwise boundedness above over `A`. -/
def IsOptimalPhiBESolution
    (ρ : EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d)))
    (r : EuclideanSpace ℝ (Fin d) → A → ℝ) (dt β : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ s : EuclideanSpace ℝ (Fin d),
    BddAbove (Set.range fun a : A ↦
      r s a + controlledEllipticOp (phiBEDrift ρ dt) (phiBEDiffusion ρ dt) V s a) ∧
    β * V s = sSup (Set.range fun a : A ↦
      r s a + controlledEllipticOp (phiBEDrift ρ dt) (phiBEDiffusion ρ dt) V s a)

@[simp, grind =] theorem isOptimalPhiBESolution_iff
    {ρ : EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d))}
    {r : EuclideanSpace ℝ (Fin d) → A → ℝ} {dt β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsOptimalPhiBESolution ρ r dt β V ↔ ∀ s : EuclideanSpace ℝ (Fin d),
      BddAbove (Set.range fun a : A ↦
        r s a + controlledEllipticOp (phiBEDrift ρ dt) (phiBEDiffusion ρ dt) V s a) ∧
      β * V s = sSup (Set.range fun a : A ↦
        r s a + controlledEllipticOp (phiBEDrift ρ dt) (phiBEDiffusion ρ dt) V s a) := by
  rw [IsOptimalPhiBESolution]

/-- Positive witness for `IsOptimalPhiBESolution` on `EuclideanSpace ℝ (Fin 2)` with binary
actions `Bool`, Dirac transitions, and non-constant action reward `fun _ a ↦ if a then 2 else 1`. -/
theorem exists_isOptimalPhiBESolution_const :
    ∃ (ρ : EuclideanSpace ℝ (Fin 2) → Bool → Measure (EuclideanSpace ℝ (Fin 2)))
      (r : EuclideanSpace ℝ (Fin 2) → Bool → ℝ) (dt β : ℝ)
      (V : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < dt ∧ 0 < β ∧ IsOptimalPhiBESolution ρ r dt β V := by
  refine ⟨fun s _ ↦ Measure.dirac s, fun _ a ↦ if a then 2 else 1, 1, 1, fun _ ↦ 2,
    one_pos, one_pos, fun s ↦ ?_⟩
  have hrange : (Set.range fun a : Bool ↦
      (if a then (2 : ℝ) else 1) +
        controlledEllipticOp (phiBEDrift (fun s' _ ↦ Measure.dirac s') 1)
          (phiBEDiffusion (fun s' _ ↦ Measure.dirac s') 1) (fun _ ↦ 2) s a) = {1, 2} := by
    ext x; simp only [Set.mem_range, Bool.exists_bool, controlledEllipticOp_const, add_zero,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm;
      exact Or.inl h.symm; exact Or.inr h.symm]
  rw [hrange, one_mul]
  dsimp only
  have hbdd : BddAbove ({1, 2} : Set ℝ) := ⟨2, fun x hx ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num⟩
  refine ⟨hbdd, le_antisymm (le_csSup hbdd (Set.mem_insert_of_mem _ rfl))
    (csSup_le ⟨(2 : ℝ), Set.mem_insert_of_mem _ rfl⟩ fun x hx ↦ ?_)⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> norm_num

/-- Negative witness for `IsOptimalPhiBESolution`: constant `V ≡ 0` fails when `r ≡ 1`. -/
theorem exists_not_isOptimalPhiBESolution :
    ∃ (ρ : EuclideanSpace ℝ (Fin 2) → Bool → Measure (EuclideanSpace ℝ (Fin 2)))
      (r : EuclideanSpace ℝ (Fin 2) → Bool → ℝ) (dt β : ℝ)
      (V : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < dt ∧ 0 < β ∧ ¬ IsOptimalPhiBESolution ρ r dt β V := by
  let ρ₀ : EuclideanSpace ℝ (Fin 2) → Bool → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun s _ ↦ Measure.dirac s
  refine ⟨ρ₀, fun _ _ ↦ 1, 1, 1, fun _ ↦ 0, one_pos, one_pos, fun h ↦ ?_⟩
  have hs := (h (0 : EuclideanSpace ℝ (Fin 2))).2
  have hrange : (Set.range fun a : Bool ↦
      (1 : ℝ) + controlledEllipticOp (phiBEDrift ρ₀ 1)
        (phiBEDiffusion ρ₀ 1) (fun _ ↦ 0) (0 : EuclideanSpace ℝ (Fin 2)) a) = {1} := by
    ext x; simp only [Set.mem_range, Bool.exists_bool, controlledEllipticOp_const, add_zero,
      or_self, Set.mem_singleton_iff, eq_comm]
  rw [hrange, csSup_singleton, mul_zero] at hs
  norm_num at hs

end PhiBESurrogate

/-! ### Canonical first-order PhiBE spatial `C¹`/`C²` approximation predicate -/

section FirstOrderBound

variable {d : ℕ} {A : Type*}

/-- First-order `O(Δt)` spatial `C¹` drift and `C²` diffusion surrogate approximation hypothesis
for a discrete-time transition kernel family `ρ(Δt)` relative to true SDE drift `b` and
diffusion `cov = σ σᵀ` on a spatial domain `K ⊆ EuclideanSpace ℝ (Fin d)` (corresponding to the
first-order PhiBE moment-expansion estimates of Zhu, Zhang, and Zhang (2025)). Includes global
spatial `C¹` regularity of `b̂ - b` and `C²` regularity of `cov̂ - cov` for every `dt ∈ (0, Δt₀)`
so the derivative bounds are immune to totalized `fderiv = 0` values at non-differentiable
points. -/
def HasFirstOrderPhiBEBound
    (b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (cov : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d) ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (C Δt₀ : ℝ) : Prop :=
  0 < Δt₀ ∧ 0 ≤ C ∧
    ∀ dt ∈ Set.Ioo (0 : ℝ) Δt₀,
      (∀ a : A, ContDiff ℝ 1 (fun s' ↦ phiBEDrift (ρ dt) dt s' a - b s' a)) ∧
      (∀ (a : A) (i j : Fin d),
        ContDiff ℝ 2 (fun s' ↦ phiBEDiffusion (ρ dt) dt s' a i j - cov s' a i j)) ∧
      ∀ s ∈ K, ∀ a : A,
        ‖phiBEDrift (ρ dt) dt s a - b s a‖ ≤ C * dt ∧
        (∀ v : EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun s' ↦ phiBEDrift (ρ dt) dt s' a - b s' a) s v‖ ≤ C * dt * ‖v‖) ∧
        (∀ i j : Fin d,
          |phiBEDiffusion (ρ dt) dt s a i j - cov s a i j| ≤ C * dt) ∧
        (∀ (i j : Fin d) (v : EuclideanSpace ℝ (Fin d)),
          |fderiv ℝ (fun s' ↦ phiBEDiffusion (ρ dt) dt s' a i j - cov s' a i j) s v| ≤
            C * dt * ‖v‖) ∧
        (∀ (i j : Fin d) (v w : EuclideanSpace ℝ (Fin d)),
          |fderiv ℝ (fderiv ℝ (fun s' ↦
            phiBEDiffusion (ρ dt) dt s' a i j - cov s' a i j)) s v w| ≤
            C * dt * ‖v‖ * ‖w‖)

@[simp, grind =] theorem hasFirstOrderPhiBEBound_iff
    {b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)}
    {cov : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d) ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → A → Measure (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))} {C Δt₀ : ℝ} :
    HasFirstOrderPhiBEBound b cov ρ K C Δt₀ ↔
      0 < Δt₀ ∧ 0 ≤ C ∧
        ∀ dt ∈ Set.Ioo (0 : ℝ) Δt₀,
          (∀ a : A, ContDiff ℝ 1 (fun s' ↦ phiBEDrift (ρ dt) dt s' a - b s' a)) ∧
          (∀ (a : A) (i j : Fin d),
            ContDiff ℝ 2 (fun s' ↦ phiBEDiffusion (ρ dt) dt s' a i j - cov s' a i j)) ∧
          ∀ s ∈ K, ∀ a : A,
            ‖phiBEDrift (ρ dt) dt s a - b s a‖ ≤ C * dt ∧
            (∀ v : EuclideanSpace ℝ (Fin d),
              ‖fderiv ℝ (fun s' ↦ phiBEDrift (ρ dt) dt s' a - b s' a) s v‖ ≤ C * dt * ‖v‖) ∧
            (∀ i j : Fin d,
              |phiBEDiffusion (ρ dt) dt s a i j - cov s a i j| ≤ C * dt) ∧
            (∀ (i j : Fin d) (v : EuclideanSpace ℝ (Fin d)),
              |fderiv ℝ (fun s' ↦ phiBEDiffusion (ρ dt) dt s' a i j - cov s' a i j) s v| ≤
                C * dt * ‖v‖) ∧
            (∀ (i j : Fin d) (v w : EuclideanSpace ℝ (Fin d)),
              |fderiv ℝ (fderiv ℝ (fun s' ↦
                phiBEDiffusion (ρ dt) dt s' a i j - cov s' a i j)) s v w| ≤
                C * dt * ‖v‖ * ‖w‖) := by
  rw [HasFirstOrderPhiBEBound]

private lemma step_fn_fderiv_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (s : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun s' : EuclideanSpace ℝ (Fin 1) ↦ if 0 ≤ s' 0 then c else 0) s = 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  rcases lt_trichotomy (s 0) 0 with hlt | heq | hgt
  · have hev : (fun s' : EuclideanSpace ℝ (Fin 1) ↦ if 0 ≤ s' 0 then c else 0) =ᶠ[𝓝 s]
        fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt p₀.continuous continuous_const).mem_nhds hlt] with s' hs'
      exact ite_eq_right (not_le.mpr hs')
    rw [hev.fderiv_eq, fderiv_const_apply]
  · by_cases hc : c = 0
    · subst hc
      simp only [ite_self, fderiv_const_apply]
    · refine fderiv_zero_of_not_differentiableAt fun hdiff ↦ ?_
      have hcont := hdiff.continuousAt
      have hseq : Tendsto (fun k : ℕ ↦ s - ((k : ℝ) + 1)⁻¹ • e₀) atTop (𝓝 s) := by
        have hz : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))
        simpa using (tendsto_const_nhds (x := s)).sub (hz.smul_const e₀)
      have h1 : Tendsto (fun k : ℕ ↦
          if 0 ≤ (s - ((k : ℝ) + 1)⁻¹ • e₀) 0 then c else 0) atTop (𝓝 c) := by
        have h1' : Tendsto (fun k : ℕ ↦
            if 0 ≤ (s - ((k : ℝ) + 1)⁻¹ • e₀) 0 then c else 0) atTop
            (𝓝 (if 0 ≤ s 0 then c else 0)) := hcont.tendsto.comp hseq
        rwa [ite_eq_left heq.ge] at h1'
      have h2 : Tendsto (fun k : ℕ ↦
          if 0 ≤ (s - ((k : ℝ) + 1)⁻¹ • e₀) 0 then c else 0) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr fun k ↦ ?_
        have hk : (s - ((k : ℝ) + 1)⁻¹ • e₀) 0 < 0 := by
          rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀0, mul_one, heq, zero_sub,
            neg_lt_zero]
          positivity
        exact (ite_eq_right (not_le.mpr hk)).symm
      exact hc (tendsto_nhds_unique h1 h2)
  · have hev : (fun s' : EuclideanSpace ℝ (Fin 1) ↦ if 0 ≤ s' 0 then c else 0) =ᶠ[𝓝 s]
        fun _ ↦ c := by
      filter_upwards [(isOpen_lt continuous_const p₀.continuous).mem_nhds hgt] with s' hs'
      exact ite_eq_left hs'.le
    rw [hev.fderiv_eq, fderiv_const_apply]

/-- Sharpness witness for the `C¹`/`C²` regularity requirement in `HasFirstOrderPhiBEBound`:
the step-discontinuous `O(Δt)` Dirac kernel `δ_{s + (0 ≤ s₀ ? dt² e₀ : 0)}` satisfies every
pointwise and `fderiv` inequality uniformly for `dt ∈ (0, 1)` (because Mathlib totalizes
`fderiv = 0` at the discontinuity `s₀ = 0` and the drift/diffusion errors are locally constant away
from `s₀ = 0`), yet fails `HasFirstOrderPhiBEBound` for all constants `C` and `Δt₀`. -/
theorem exists_not_hasFirstOrderPhiBEBound_nonSmooth :
    ∃ ρ : ℝ → EuclideanSpace ℝ (Fin 1) → Unit → Measure (EuclideanSpace ℝ (Fin 1)),
      (∀ dt ∈ Set.Ioo (0 : ℝ) 1, ∀ s : EuclideanSpace ℝ (Fin 1),
        ‖phiBEDrift (ρ dt) dt s () - 0‖ ≤ dt ∧
        fderiv ℝ (fun s' ↦ phiBEDrift (ρ dt) dt s' () - (0 : EuclideanSpace ℝ (Fin 1))) s = 0 ∧
        |phiBEDiffusion (ρ dt) dt s () 0 0 - 0| ≤ dt ∧
        fderiv ℝ (fun s' ↦ phiBEDiffusion (ρ dt) dt s' () 0 0 - (0 : ℝ)) s = 0 ∧
        fderiv ℝ (fderiv ℝ (fun s' ↦
          phiBEDiffusion (ρ dt) dt s' () 0 0 - (0 : ℝ))) s = 0) ∧
      ∀ C Δt₀ : ℝ,
        ¬ HasFirstOrderPhiBEBound
          (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
          (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
          ρ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) C Δt₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let ρ : ℝ → EuclideanSpace ℝ (Fin 1) → Unit → Measure (EuclideanSpace ℝ (Fin 1)) :=
    fun dt s _ ↦ Measure.dirac (if 0 ≤ s 0 then s + dt ^ 2 • e₀ else s)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have hdrift_eq : ∀ dt : ℝ, 0 < dt → ∀ s : EuclideanSpace ℝ (Fin 1),
      phiBEDrift (ρ dt) dt s () = if 0 ≤ s 0 then dt • e₀ else 0 := fun dt hdt s ↦ by
    rw [phiBEDrift_apply]
    dsimp only [ρ]
    rw [integral_dirac]
    split_ifs
    · rw [add_sub_cancel_left, smul_smul, show dt⁻¹ * dt ^ 2 = dt by field_simp [hdt.ne']]
    · rw [sub_self, smul_zero]
  have hdiff_eq : ∀ dt : ℝ, 0 < dt → ∀ s : EuclideanSpace ℝ (Fin 1),
      phiBEDiffusion (ρ dt) dt s () 0 0 = if 0 ≤ s 0 then dt ^ 3 else 0 := fun dt hdt s ↦ by
    rw [phiBEDiffusion_apply]
    dsimp only [ρ]
    rw [integral_dirac]
    split_ifs
    · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, mul_one, add_sub_cancel_left]
      field_simp [hdt.ne']
    · simp only [sub_self, mul_zero]
  refine ⟨ρ, fun dt hdt s ↦ ?_, fun C Δt₀ hbound ↦ ?_⟩
  · have hdt_pos : 0 < dt := hdt.1
    have hdt_lt : dt < 1 := hdt.2
    have hfd_b : (fun s' ↦ phiBEDrift (ρ dt) dt s' () - (0 : EuclideanSpace ℝ (Fin 1))) =
        fun s' ↦ if 0 ≤ s' 0 then dt • e₀ else 0 :=
      funext fun s' ↦ by rw [sub_zero, hdrift_eq dt hdt_pos s']
    have hfd_c : (fun s' ↦ phiBEDiffusion (ρ dt) dt s' () 0 0 - (0 : ℝ)) =
        fun s' ↦ if 0 ≤ s' 0 then dt ^ 3 else 0 :=
      funext fun s' ↦ by rw [sub_zero, hdiff_eq dt hdt_pos s']
    have hfd_c_all : fderiv ℝ (fun s' ↦ phiBEDiffusion (ρ dt) dt s' () 0 0 - (0 : ℝ)) =
        fun _ ↦ 0 := by
      ext s' v
      rw [hfd_c, step_fn_fderiv_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sub_zero, hdrift_eq dt hdt_pos s]
      split_ifs
      · rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos hdt_pos]
      · simpa only [norm_zero] using hdt_pos.le
    · rw [hfd_b]; exact step_fn_fderiv_zero (dt • e₀) s
    · rw [sub_zero, hdiff_eq dt hdt_pos s]
      split_ifs
      · rw [abs_of_pos (pow_pos hdt_pos 3)]
        calc dt ^ 3 = dt * dt ^ 2 := by ring
          _ ≤ dt * 1 ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hdt_pos.le hdt_lt.le 2) hdt_pos.le
          _ = dt := by ring
      · simpa only [abs_zero] using hdt_pos.le
    · rw [hfd_c]; exact step_fn_fderiv_zero (dt ^ 3) s
    · rw [hfd_c_all, fderiv_const_apply]
  · obtain ⟨hΔt₀, _, h_all⟩ := hasFirstOrderPhiBEBound_iff.mp hbound
    let dt : ℝ := min (1 / 2) (Δt₀ / 2)
    have hdt_pos : 0 < dt := lt_min (by norm_num) (half_pos hΔt₀)
    have hdt_lt : dt < Δt₀ := (min_le_right _ _).trans_lt (half_lt_self hΔt₀)
    have hc1 := (h_all dt ⟨hdt_pos, hdt_lt⟩).1 ()
    have hcont : Continuous (fun s' : EuclideanSpace ℝ (Fin 1) ↦
        phiBEDrift (ρ dt) dt s' () - (0 : EuclideanSpace ℝ (Fin 1))) := hc1.continuous
    have hseq : Tendsto (fun k : ℕ ↦ -(((k : ℝ) + 1)⁻¹) • e₀) atTop
        (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
      have hz : Tendsto (fun k : ℕ ↦ -(((k : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
        simpa only [one_div, neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0)).neg
      simpa using hz.smul_const e₀
    have hlim_pos : Tendsto (fun k : ℕ ↦ phiBEDrift (ρ dt) dt (-(((k : ℝ) + 1)⁻¹) • e₀) () - 0)
        atTop (𝓝 (dt • e₀)) := by
      have h0 : phiBEDrift (ρ dt) dt 0 () - 0 = dt • e₀ := by
        rw [sub_zero, hdrift_eq dt hdt_pos 0, ite_eq_left (by simp)]
      rw [← h0]
      exact (hcont.tendsto 0).comp hseq
    have hlim_zero : Tendsto (fun k : ℕ ↦ phiBEDrift (ρ dt) dt (-(((k : ℝ) + 1)⁻¹) • e₀) () - 0)
        atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
      refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [sub_zero, hdrift_eq dt hdt_pos]
      have hlt : (-(((k : ℝ) + 1)⁻¹) • e₀) 0 < 0 := by
        rw [PiLp.smul_apply, smul_eq_mul, he₀0, mul_one, neg_lt_zero]
        positivity
      exact (ite_eq_right (not_le.mpr hlt)).symm
    have heq := tendsto_nhds_unique hlim_pos hlim_zero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    rw [PiLp.smul_apply, smul_eq_mul, he₀0, mul_one, PiLp.zero_apply] at h0
    linarith

end FirstOrderBound

/-! ### Unconditional 1D controlled Ornstein–Uhlenbeck PhiBE approximation -/

section OrnsteinUhlenbeckRealization

open TauCeti.OrnsteinUhlenbeck

variable {A : Type*}

private lemma norm_smul_single_zero (y : ℝ) :
    ‖y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = |y| := by
  rw [norm_smul, EuclideanSpace.orthonormal_single.1 0, mul_one, Real.norm_eq_abs]

private lemma smul_single_zero_apply (y : ℝ) (i : Fin 1) :
    (y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) i = y := by
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  simp

private lemma measurable_smul_single_zero :
    Measurable (fun y : ℝ ↦ y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  fun_prop

/-- Exact discrete-time transition kernel on `EuclideanSpace ℝ (Fin 1)` of the 1D controlled
linear-Gaussian SDE `ds_t = (A_coeff s_t + B_coeff u(a_t)) dt + σ dB_t` under piecewise-constant
action `a` over `[0, dt]`. -/
def ouPhiBEKernel (A_coeff B_coeff σ : ℝ) (u : A → ℝ) (dt : ℝ)
    (s : EuclideanSpace ℝ (Fin 1)) (a : A) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (gaussianReal (ouMean (-A_coeff) (-B_coeff * u a) dt (s 0))
    (Real.toNNReal ((σ ^ 2 / 2) * ouVar (-A_coeff) dt))).map
    (fun y : ℝ ↦ y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

theorem ouPhiBEKernel_def (A_coeff B_coeff σ : ℝ) (u : A → ℝ) (dt : ℝ) :
    ouPhiBEKernel A_coeff B_coeff σ u dt = fun s a ↦
      (gaussianReal (ouMean (-A_coeff) (-B_coeff * u a) dt (s 0))
        (Real.toNNReal ((σ ^ 2 / 2) * ouVar (-A_coeff) dt))).map
        (fun y : ℝ ↦ y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  ext s a S; rw [ouPhiBEKernel]

/-- Every transition measure `ouPhiBEKernel A_coeff B_coeff σ u dt s a` is a Borel probability
measure on `EuclideanSpace ℝ (Fin 1)`. -/
instance instIsProbabilityMeasureOuPhiBEKernel (A_coeff B_coeff σ : ℝ) (u : A → ℝ) (dt : ℝ)
    (s : EuclideanSpace ℝ (Fin 1)) (a : A) :
    IsProbabilityMeasure (ouPhiBEKernel A_coeff B_coeff σ u dt s a) := by
  rw [ouPhiBEKernel_def]; infer_instance

private lemma ouMean_sub_self (A_coeff B_coeff dt s₀ u_a : ℝ) :
    ouMean (-A_coeff) (-B_coeff * u_a) dt s₀ - s₀ =
      expIntegral A_coeff dt * (A_coeff * s₀ + B_coeff * u_a) := by
  simp only [ouMean_def, neg_neg, neg_mul, sub_neg_eq_add]
  have hmul := mul_expIntegral A_coeff dt
  linear_combination -s₀ * hmul

private lemma ouVar_half_coe {dt : ℝ} (ht : 0 ≤ dt) (A_coeff σ : ℝ) :
    ((Real.toNNReal ((σ ^ 2 / 2) * ouVar (-A_coeff) dt) : ℝ≥0) : ℝ) =
      σ ^ 2 * expIntegral (2 * A_coeff) dt := by
  have hnonneg : 0 ≤ (σ ^ 2 / 2) * ouVar (-A_coeff) dt :=
    mul_nonneg (div_nonneg (sq_nonneg σ) two_pos.le) (ouVar_nonneg ht)
  rw [Real.coe_toNNReal _ hnonneg, ouVar_def]
  have hneg : -2 * (-A_coeff) = 2 * A_coeff := by ring
  rw [hneg]; ring

/-- Exact closed form for the first-order PhiBE drift of `ouPhiBEKernel`:
`b̂(s, a) = (expIntegral A dt / dt) (A s + B u(a))`. -/
theorem phiBEDrift_ouPhiBEKernel (A_coeff B_coeff σ : ℝ) (u : A → ℝ) (dt : ℝ)
    (s : EuclideanSpace ℝ (Fin 1)) (a : A) :
    phiBEDrift (ouPhiBEKernel A_coeff B_coeff σ u dt) dt s a =
      ((expIntegral A_coeff dt / dt) * (A_coeff * s 0 + B_coeff * u a)) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  let m := ouMean (-A_coeff) (-B_coeff * u a) dt (s 0)
  let v := Real.toNNReal ((σ ^ 2 / 2) * ouVar (-A_coeff) dt)
  rw [phiBEDrift_apply, ouPhiBEKernel_def]
  dsimp only
  rw [integral_map measurable_smul_single_zero.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have hrew : (∫ y : ℝ, y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - s ∂gaussianReal m v) =
      ∫ y : ℝ, (y - s 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∂gaussianReal m v := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    ext i
    simp [Fin.eq_zero i]
  rw [hrew, integral_smul_const]
  have hmean : ∫ y : ℝ, (y - s 0) ∂gaussianReal m v = m - s 0 := by
    have hid1 : Integrable (fun y : ℝ ↦ y) (gaussianReal m v) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [integral_sub hid1 (integrable_const (s 0)),
      integral_id_gaussianReal, integral_const, probReal_univ, one_smul]
  rw [hmean, show m - s 0 = expIntegral A_coeff dt * (A_coeff * s 0 + B_coeff * u a) from
    ouMean_sub_self A_coeff B_coeff dt (s 0) (u a), smul_smul]
  congr 1; ring

/-- Exact closed form for the first-order PhiBE diffusion of `ouPhiBEKernel`:
`cov̂(s, a)_{0,0} = (expIntegral A dt)² / dt · (A s + B u(a))²`
`+ σ² · (expIntegral (2 A) dt / dt)`. -/
theorem phiBEDiffusion_ouPhiBEKernel (A_coeff B_coeff σ : ℝ) (u : A → ℝ) {dt : ℝ}
    (hdt : 0 < dt) (s : EuclideanSpace ℝ (Fin 1)) (a : A) (i j : Fin 1) :
    phiBEDiffusion (ouPhiBEKernel A_coeff B_coeff σ u dt) dt s a i j =
      (expIntegral A_coeff dt) ^ 2 / dt * (A_coeff * s 0 + B_coeff * u a) ^ 2 +
        σ ^ 2 * (expIntegral (2 * A_coeff) dt / dt) := by
  let m := ouMean (-A_coeff) (-B_coeff * u a) dt (s 0)
  let v := Real.toNNReal ((σ ^ 2 / 2) * ouVar (-A_coeff) dt)
  have hi0 : i = 0 := Fin.eq_zero i
  have hj0 : j = 0 := Fin.eq_zero j
  subst hi0 hj0
  rw [phiBEDiffusion_apply, ouPhiBEKernel_def]
  dsimp only
  rw [integral_map measurable_smul_single_zero.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have hsq_eq : (fun y : ℝ ↦
      ((y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 - s 0) *
        ((y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 - s 0)) =
      fun y ↦ (y - m) ^ 2 + 2 * (m - s 0) * (y - m) + (m - s 0) ^ 2 := by
    ext y; simp only [smul_single_zero_apply]; ring
  rw [hsq_eq]
  have hid : MemLp (fun y : ℝ ↦ y) 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  have hcent : MemLp (fun y : ℝ ↦ y - m) 2 (gaussianReal m v) := hid.sub (memLp_const m)
  have h1 : Integrable (fun y : ℝ ↦ (y - m) ^ 2) (gaussianReal m v) := by
    simpa [sq, Pi.mul_def] using hcent.integrable_mul hcent
  have h2 : Integrable (fun y : ℝ ↦ 2 * (m - s 0) * (y - m)) (gaussianReal m v) :=
    ((hcent.integrable one_le_two)).const_mul _
  have h3 : Integrable (fun _ : ℝ ↦ (m - s 0) ^ 2) (gaussianReal m v) := integrable_const _
  have h12 : Integrable (fun y : ℝ ↦ (y - m) ^ 2 + 2 * (m - s 0) * (y - m)) (gaussianReal m v) :=
    h1.add h2
  rw [integral_add (f := fun y : ℝ ↦ (y - m) ^ 2 + 2 * (m - s 0) * (y - m))
    (g := fun _ : ℝ ↦ (m - s 0) ^ 2) h12 h3,
    integral_add (f := fun y : ℝ ↦ (y - m) ^ 2)
      (g := fun y : ℝ ↦ 2 * (m - s 0) * (y - m)) h1 h2]
  have hvar : ∫ y : ℝ, (y - m) ^ 2 ∂gaussianReal m v = (v : ℝ) := by
    have hv := variance_fun_id_gaussianReal (μ := m) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    exact hv
  have hid1 : Integrable (fun y : ℝ ↦ y) (gaussianReal m v) := hid.integrable one_le_two
  have hcross : ∫ y : ℝ, 2 * (m - s 0) * (y - m) ∂gaussianReal m v = 0 := by
    rw [integral_const_mul, integral_sub hid1 (integrable_const m),
      integral_id_gaussianReal, integral_const, probReal_univ, one_smul]
    ring
  have hconst : ∫ _ : ℝ, (m - s 0) ^ 2 ∂gaussianReal m v = (m - s 0) ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [hvar, hcross, hconst, ouVar_half_coe hdt.le A_coeff σ,
    show m - s 0 = expIntegral A_coeff dt * (A_coeff * s 0 + B_coeff * u a) from
      ouMean_sub_self A_coeff B_coeff dt (s 0) (u a)]
  ring

private lemma abs_exp_sub_one_le_mul {x : ℝ} :
    |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h : ∃ c ∈ Set.Icc (min 0 x) (max 0 x),
      Real.exp x - Real.exp 0 = Real.exp c * (x - 0) := by
    rcases le_total 0 x with hx | hx
    · rw [min_eq_left hx, max_eq_right hx]
      rcases eq_or_lt_of_le hx with rfl | hlt
      · exact ⟨0, ⟨le_rfl, le_rfl⟩, by simp⟩
      · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
          (Real.continuous_exp.continuousOn) (fun t _ ↦ Real.hasDerivAt_exp t)
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hderiv
        exact ⟨c, ⟨hc.1.le, hc.2.le⟩, hderiv.symm⟩
    · rw [min_eq_right hx, max_eq_left hx]
      rcases eq_or_lt_of_le hx with rfl | hlt
      · exact ⟨0, ⟨le_rfl, le_rfl⟩, by simp⟩
      · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
          (Real.continuous_exp.continuousOn) (fun t _ ↦ Real.hasDerivAt_exp t)
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hderiv
        exact ⟨c, ⟨hc.1.le, hc.2.le⟩, by linarith⟩
  obtain ⟨c, hc, hmv⟩ := h
  rw [Real.exp_zero, sub_zero] at hmv
  rw [hmv, abs_mul, abs_of_pos (Real.exp_pos c)]
  have hcb : c ≤ |x| := hc.2.trans (max_le (abs_nonneg x) (le_abs_self x))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcb) (abs_nonneg x)

private lemma abs_expIntegral_le {K dt : ℝ} (hdt : 0 ≤ dt) :
    |expIntegral K dt| ≤ dt * Real.exp (|K| * dt) := by
  rw [expIntegral_eq_intervalIntegral]
  have hint : IntervalIntegrable (fun r : ℝ ↦ Real.exp (K * r)) volume 0 dt :=
    Continuous.intervalIntegrable (by fun_prop) 0 dt
  calc |∫ r in (0 : ℝ)..dt, Real.exp (K * r)|
    _ ≤ ∫ r in (0 : ℝ)..dt, |Real.exp (K * r)| :=
        intervalIntegral.abs_integral_le_integral_abs hdt
    _ ≤ ∫ _r in (0 : ℝ)..dt, Real.exp (|K| * dt) := by
        refine intervalIntegral.integral_mono_on hdt hint.abs intervalIntegrable_const
          fun r hr ↦ ?_
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (by rw [abs_of_nonneg hr.1]; exact hr.2) (abs_nonneg K)))
    _ = dt * Real.exp (|K| * dt) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private lemma abs_expIntegral_div_sub_one_le {K dt : ℝ} (hdt : 0 < dt) :
    |expIntegral K dt / dt - 1| ≤ |K| * Real.exp (|K| * dt) * dt := by
  have hdiff : expIntegral K dt - dt = ∫ r in (0 : ℝ)..dt, (Real.exp (K * r) - 1) := by
    have h1 : (∫ _r in (0 : ℝ)..dt, (1 : ℝ)) = dt := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [expIntegral_eq_intervalIntegral]
    nth_rw 2 [← h1]
    exact (intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (μ := volume)
        (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (K * r)) 0 dt)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))).symm
  have hbd : |expIntegral K dt - dt| ≤ |K| * Real.exp (|K| * dt) * dt ^ 2 := by
    rw [hdiff]
    have hcont : IntervalIntegrable (fun r : ℝ ↦ Real.exp (K * r) - 1) volume 0 dt :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).intervalIntegrable 0 dt
    calc |∫ r in (0 : ℝ)..dt, (Real.exp (K * r) - 1)|
      _ ≤ ∫ r in (0 : ℝ)..dt, |Real.exp (K * r) - 1| :=
          intervalIntegral.abs_integral_le_integral_abs hdt.le
      _ ≤ ∫ _r in (0 : ℝ)..dt, |K| * Real.exp (|K| * dt) * dt := by
          refine intervalIntegral.integral_mono_on hdt.le hcont.abs intervalIntegrable_const
            fun r hr ↦ ?_
          refine abs_exp_sub_one_le_mul.trans ?_
          rw [abs_mul, abs_of_nonneg hr.1]
          have he : Real.exp (|K| * r) ≤ Real.exp (|K| * dt) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg K))
          calc |K| * r * Real.exp (|K| * r)
            _ ≤ |K| * dt * Real.exp (|K| * dt) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg K)) he
                  (Real.exp_pos _).le (mul_nonneg (abs_nonneg K) hdt.le)
            _ = |K| * Real.exp (|K| * dt) * dt := by ring
      _ = |K| * Real.exp (|K| * dt) * dt ^ 2 := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  rw [show expIntegral K dt / dt - 1 = (expIntegral K dt - dt) / dt by field_simp [hdt.ne'],
    abs_div, abs_of_pos hdt, div_le_iff₀ hdt]
  calc |expIntegral K dt - dt|
    _ ≤ |K| * Real.exp (|K| * dt) * dt ^ 2 := hbd
    _ = |K| * Real.exp (|K| * dt) * dt * dt := by ring

/-- **Unconditional 1D controlled Ornstein–Uhlenbeck PhiBE approximation theorem**: for any
`A_coeff, B_coeff, σ : ℝ`, bounded control map `|u a| ≤ M`, and radius `R ≥ 0`, the exact
discrete-time Gaussian transition kernel `ouPhiBEKernel A_coeff B_coeff σ u` satisfies
`HasFirstOrderPhiBEBound` on `Metric.closedBall 0 R` under standard Lean axioms. -/
theorem exists_hasFirstOrderPhiBEBound_ouPhiBEKernel (A_coeff B_coeff σ : ℝ) (u : A → ℝ)
    {M R : ℝ} (hM : ∀ a : A, |u a| ≤ M) (hR : 0 ≤ R) :
    ∃ C Δt₀ : ℝ, HasFirstOrderPhiBEBound
      (fun (s : EuclideanSpace ℝ (Fin 1)) (a : A) ↦
        (A_coeff * s 0 + B_coeff * u a) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (fun (_s : EuclideanSpace ℝ (Fin 1)) (_a : A) ↦
        Matrix.of fun (_i _j : Fin 1) ↦ σ ^ 2)
      (ouPhiBEKernel A_coeff B_coeff σ u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) C Δt₀ := by
  let S₀ : ℝ := |A_coeff| * R + |B_coeff| * max M 0
  have hS₀ : 0 ≤ S₀ := by positivity
  let C : ℝ :=
    (|A_coeff| * Real.exp |A_coeff| * (S₀ + |A_coeff|)) +
      (Real.exp (2 * |A_coeff|) * (S₀ ^ 2 + 2 * |A_coeff| * S₀ + 2 * A_coeff ^ 2) +
        σ ^ 2 * (2 * |A_coeff| * Real.exp (2 * |A_coeff|)))
  have hC : 0 ≤ C := by positivity
  refine ⟨C, 1, one_pos, hC, fun dt hdt ↦ ?_⟩
  have hdt_pos : 0 < dt := hdt.1
  have hdt_le : dt ≤ 1 := hdt.2.le
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hdrift_fun : ∀ a : A, (fun s' : EuclideanSpace ℝ (Fin 1) ↦
      phiBEDrift (ouPhiBEKernel A_coeff B_coeff σ u dt) dt s' a -
        (A_coeff * s' 0 + B_coeff * u a) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      fun s' : EuclideanSpace ℝ (Fin 1) ↦
        ((expIntegral A_coeff dt / dt - 1) * A_coeff) • s' +
          ((expIntegral A_coeff dt / dt - 1) * (B_coeff * u a)) •
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := fun a ↦ by
    ext s' i
    rw [phiBEDrift_ouPhiBEKernel A_coeff B_coeff σ u dt s' a, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp; ring
  have hdiff_fun : ∀ (a : A) (i j : Fin 1),
      (fun s' : EuclideanSpace ℝ (Fin 1) ↦
        phiBEDiffusion (ouPhiBEKernel A_coeff B_coeff σ u dt) dt s' a i j -
          (Matrix.of fun (_ _ : Fin 1) ↦ σ ^ 2) i j) =
      fun s' : EuclideanSpace ℝ (Fin 1) ↦
        ((expIntegral A_coeff dt) ^ 2 / dt) * (A_coeff * s' 0 + B_coeff * u a) ^ 2 +
          σ ^ 2 * (expIntegral (2 * A_coeff) dt / dt - 1) := fun a i j ↦ by
    ext s'
    rw [phiBEDiffusion_ouPhiBEKernel A_coeff B_coeff σ u hdt_pos s' a i j, Matrix.of_apply]
    ring
  refine ⟨fun a ↦ ?_, fun a i j ↦ ?_, fun s hs a ↦ ?_⟩
  · rw [hdrift_fun a]
    exact ((contDiff_const : ContDiff ℝ 1
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (expIntegral A_coeff dt / dt - 1) * A_coeff)).smul
      (contDiff_id : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x))).add contDiff_const
  · rw [hdiff_fun a i j]
    have hlin_c : ContDiff ℝ 2 (fun s' : EuclideanSpace ℝ (Fin 1) ↦
        A_coeff * p₀ s' + B_coeff * u a) :=
      (contDiff_const.mul p₀.contDiff).add contDiff_const
    exact (contDiff_const.mul (hlin_c.pow 2)).add contDiff_const
  · have hs0 : |s 0| ≤ R := by
      have hn : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
      have hi : |s 0| ≤ ‖s‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le s 0
      exact hi.trans hn
    have haM : |u a| ≤ max M 0 := (hM a).trans (le_max_left M 0)
    have hlin_bd : |A_coeff * s 0 + B_coeff * u a| ≤ S₀ := by
      calc |A_coeff * s 0 + B_coeff * u a|
        _ ≤ |A_coeff * s 0| + |B_coeff * u a| := abs_add_le _ _
        _ = |A_coeff| * |s 0| + |B_coeff| * |u a| := by rw [abs_mul, abs_mul]
        _ ≤ |A_coeff| * R + |B_coeff| * max M 0 :=
            add_le_add (mul_le_mul_of_nonneg_left hs0 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left haM (abs_nonneg _))
    have hc1 : |expIntegral A_coeff dt / dt - 1| ≤ |A_coeff| * Real.exp |A_coeff| * dt := by
      refine (abs_expIntegral_div_sub_one_le hdt_pos).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_of_le_one_right (abs_nonneg _) hdt_le))
          (abs_nonneg _)) hdt_pos.le
    have hc2 : (expIntegral A_coeff dt) ^ 2 / dt ≤ Real.exp (2 * |A_coeff|) * dt := by
      have he := abs_expIntegral_le hdt_pos.le (K := A_coeff)
      have hsq : (expIntegral A_coeff dt) ^ 2 ≤ (dt * Real.exp |A_coeff|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (he.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_of_le_one_right (abs_nonneg _) hdt_le)) hdt_pos.le)) 2
      rw [div_le_iff₀ hdt_pos]
      calc (expIntegral A_coeff dt) ^ 2
        _ ≤ (dt * Real.exp |A_coeff|) ^ 2 := hsq
        _ = Real.exp |A_coeff| * Real.exp |A_coeff| * dt * dt := by ring
        _ = Real.exp (2 * |A_coeff|) * dt * dt := by
            rw [← Real.exp_add, show |A_coeff| + |A_coeff| = 2 * |A_coeff| by ring]
    have hc3 : |expIntegral (2 * A_coeff) dt / dt - 1| ≤
        2 * |A_coeff| * Real.exp (2 * |A_coeff|) * dt := by
      refine (abs_expIntegral_div_sub_one_le hdt_pos).trans ?_
      rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hdt_le))
          (by positivity)) hdt_pos.le
    have hfderiv_drift : fderiv ℝ (fun s' : EuclideanSpace ℝ (Fin 1) ↦
        phiBEDrift (ouPhiBEKernel A_coeff B_coeff σ u dt) dt s' a -
          (A_coeff * s' 0 + B_coeff * u a) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) s =
        ((expIntegral A_coeff dt / dt - 1) * A_coeff) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      rw [hdrift_fun a]
      have hd : HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin 1) ↦
          ((expIntegral A_coeff dt / dt - 1) * A_coeff) • s' +
            ((expIntegral A_coeff dt / dt - 1) * (B_coeff * u a)) •
              EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
          (((expIntegral A_coeff dt / dt - 1) * A_coeff) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) s := by
        simpa using ((hasFDerivAt_id s).const_smul
          ((expIntegral A_coeff dt / dt - 1) * A_coeff)).add_const
            (((expIntegral A_coeff dt / dt - 1) * (B_coeff * u a)) •
              EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      exact hd.fderiv
    have hfderiv1_diff : ∀ i j : Fin 1,
        fderiv ℝ (fun s' : EuclideanSpace ℝ (Fin 1) ↦
          phiBEDiffusion (ouPhiBEKernel A_coeff B_coeff σ u dt) dt s' a i j -
            (Matrix.of fun (_ _ : Fin 1) ↦ σ ^ 2) i j) = fun s' ↦
          (2 * ((expIntegral A_coeff dt) ^ 2 / dt) * A_coeff *
            (A_coeff * s' 0 + B_coeff * u a)) • p₀ := by
      intro i j; ext s' v
      rw [hdiff_fun a i j]
      have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) p₀ s' := p₀.hasFDerivAt
      have hinner : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ A_coeff * x 0 + B_coeff * u a)
          (A_coeff • p₀) s' := by
        simpa using (hproj.const_mul A_coeff).add_const (B_coeff * u a)
      have hsq : HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ (A_coeff * x 0 + B_coeff * u a) ^ 2)
          ((2 * (A_coeff * s' 0 + B_coeff * u a) * A_coeff) • p₀) s' := by
        convert hinner.pow 2 using 1
        ext w; simp only [smul_apply, p₀, PiLp.proj_apply, smul_eq_mul]; ring
      have htot := (hsq.const_mul ((expIntegral A_coeff dt) ^ 2 / dt)).add_const
        (σ ^ 2 * (expIntegral (2 * A_coeff) dt / dt - 1))
      rw [htot.fderiv]
      simp only [smul_apply, smul_eq_mul]; ring
    have hfderiv2_diff : ∀ (i j : Fin 1) (v : EuclideanSpace ℝ (Fin 1)),
        fderiv ℝ (fderiv ℝ (fun s' : EuclideanSpace ℝ (Fin 1) ↦
          phiBEDiffusion (ouPhiBEKernel A_coeff B_coeff σ u dt) dt s' a i j -
            (Matrix.of fun (_ _ : Fin 1) ↦ σ ^ 2) i j)) s v =
          (2 * ((expIntegral A_coeff dt) ^ 2 / dt) * A_coeff ^ 2 * v 0) • p₀ := by
      intro i j v
      rw [hfderiv1_diff i j]
      let c₀ : ℝ := 2 * ((expIntegral A_coeff dt) ^ 2 / dt) * A_coeff
      have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) p₀ s := p₀.hasFDerivAt
      have hlin : HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ c₀ * (A_coeff * x 0 + B_coeff * u a))
          ((c₀ * A_coeff) • p₀) s := by
        simpa [mul_assoc, smul_smul] using ((hproj.const_mul A_coeff).add_const _).const_mul c₀
      have hmap : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦
          (c₀ * (A_coeff * x 0 + B_coeff * u a)) • p₀)
          (((c₀ * A_coeff) • p₀).smulRight p₀) s :=
        hlin.smul_const p₀
      rw [hmap.fderiv]
      ext w
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, p₀, PiLp.proj_apply,
        smul_eq_mul, c₀]
      ring
    let T1 : ℝ := |A_coeff| * Real.exp |A_coeff| * (S₀ + |A_coeff|)
    let T2 : ℝ := Real.exp (2 * |A_coeff|) * (S₀ ^ 2 + 2 * |A_coeff| * S₀ + 2 * A_coeff ^ 2)
    let T3 : ℝ := σ ^ 2 * (2 * |A_coeff| * Real.exp (2 * |A_coeff|))
    have hT1 : 0 ≤ T1 := by positivity
    have hT2 : 0 ≤ T2 := by positivity
    have hT3 : 0 ≤ T3 := by positivity
    have hC_eq : C = T1 + (T2 + T3) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hpt : phiBEDrift (ouPhiBEKernel A_coeff B_coeff σ u dt) dt s a -
          (A_coeff * s 0 + B_coeff * u a) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
          ((expIntegral A_coeff dt / dt - 1) * (A_coeff * s 0 + B_coeff * u a)) •
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        rw [phiBEDrift_ouPhiBEKernel A_coeff B_coeff σ u dt s a, ← sub_smul]
        congr 1; ring
      rw [hpt, norm_smul_single_zero, abs_mul]
      calc |expIntegral A_coeff dt / dt - 1| * |A_coeff * s 0 + B_coeff * u a|
        _ ≤ (|A_coeff| * Real.exp |A_coeff| * dt) * S₀ :=
            mul_le_mul hc1 hlin_bd (abs_nonneg _) (by positivity)
        _ ≤ C * dt := by
            rw [show |A_coeff| * Real.exp |A_coeff| * dt * S₀ =
              (|A_coeff| * Real.exp |A_coeff| * S₀) * dt by ring]
            refine mul_le_mul_of_nonneg_right ?_ hdt_pos.le
            have hsub : |A_coeff| * Real.exp |A_coeff| * S₀ ≤ T1 :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
            rw [hC_eq]; linarith
    · intro v
      rw [hfderiv_drift, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs, abs_mul]
      calc |expIntegral A_coeff dt / dt - 1| * |A_coeff| * ‖v‖
        _ ≤ (|A_coeff| * Real.exp |A_coeff| * dt) * |A_coeff| * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)) (norm_nonneg _)
        _ ≤ C * dt * ‖v‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [show |A_coeff| * Real.exp |A_coeff| * dt * |A_coeff| =
              (|A_coeff| * Real.exp |A_coeff| * |A_coeff|) * dt by ring]
            refine mul_le_mul_of_nonneg_right ?_ hdt_pos.le
            have hsub : |A_coeff| * Real.exp |A_coeff| * |A_coeff| ≤ T1 :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hS₀) (by positivity)
            rw [hC_eq]; linarith
    · intro i j
      dsimp only
      rw [phiBEDiffusion_ouPhiBEKernel A_coeff B_coeff σ u hdt_pos s a i j, Matrix.of_apply]
      rw [show (expIntegral A_coeff dt) ^ 2 / dt * (A_coeff * s 0 + B_coeff * u a) ^ 2 +
          σ ^ 2 * (expIntegral (2 * A_coeff) dt / dt) - σ ^ 2 =
          (expIntegral A_coeff dt) ^ 2 / dt * (A_coeff * s 0 + B_coeff * u a) ^ 2 +
            σ ^ 2 * (expIntegral (2 * A_coeff) dt / dt - 1) by ring]
      have hq1 : |(expIntegral A_coeff dt) ^ 2 / dt * (A_coeff * s 0 + B_coeff * u a) ^ 2| ≤
          Real.exp (2 * |A_coeff|) * S₀ ^ 2 * dt := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hdt_pos.le),
          show |(A_coeff * s 0 + B_coeff * u a) ^ 2| = |A_coeff * s 0 + B_coeff * u a| ^ 2 by
            rw [abs_pow]]
        calc (expIntegral A_coeff dt) ^ 2 / dt * |A_coeff * s 0 + B_coeff * u a| ^ 2
          _ ≤ (Real.exp (2 * |A_coeff|) * dt) * S₀ ^ 2 :=
              mul_le_mul hc2 (pow_le_pow_left₀ (abs_nonneg _) hlin_bd 2) (sq_nonneg _)
                (by positivity)
          _ = Real.exp (2 * |A_coeff|) * S₀ ^ 2 * dt := by ring
      have hq2 : |σ ^ 2 * (expIntegral (2 * A_coeff) dt / dt - 1)| ≤
          σ ^ 2 * (2 * |A_coeff| * Real.exp (2 * |A_coeff|)) * dt := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]
        calc σ ^ 2 * |expIntegral (2 * A_coeff) dt / dt - 1|
          _ ≤ σ ^ 2 * (2 * |A_coeff| * Real.exp (2 * |A_coeff|) * dt) :=
              mul_le_mul_of_nonneg_left hc3 (sq_nonneg σ)
          _ = σ ^ 2 * (2 * |A_coeff| * Real.exp (2 * |A_coeff|)) * dt := by ring
      refine (abs_add_le _ _).trans ((add_le_add hq1 hq2).trans ?_)
      rw [show Real.exp (2 * |A_coeff|) * S₀ ^ 2 * dt +
          σ ^ 2 * (2 * |A_coeff| * Real.exp (2 * |A_coeff|)) * dt =
          (Real.exp (2 * |A_coeff|) * S₀ ^ 2 + T3) * dt by ring]
      refine mul_le_mul_of_nonneg_right ?_ hdt_pos.le
      have hsub : Real.exp (2 * |A_coeff|) * S₀ ^ 2 ≤ T2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpos : 0 ≤ 2 * |A_coeff| * S₀ + 2 * A_coeff ^ 2 := by positivity
        linarith
      rw [hC_eq]; linarith
    · intro i j v
      rw [hfderiv1_diff i j]
      simp only [smul_apply, p₀, PiLp.proj_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        abs_of_nonneg (div_nonneg (sq_nonneg _) hdt_pos.le)]
      have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
      calc 2 * ((expIntegral A_coeff dt) ^ 2 / dt) * |A_coeff| * |A_coeff * s 0 + B_coeff * u a| *
            |v 0|
        _ ≤ 2 * (Real.exp (2 * |A_coeff|) * dt) * |A_coeff| * S₀ * ‖v‖ := by
            refine mul_le_mul ?_ hv0 (abs_nonneg _) (by positivity)
            refine mul_le_mul ?_ hlin_bd (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc2 (by norm_num)) (abs_nonneg _)
        _ ≤ C * dt * ‖v‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [show 2 * (Real.exp (2 * |A_coeff|) * dt) * |A_coeff| * S₀ =
              (Real.exp (2 * |A_coeff|) * (2 * |A_coeff| * S₀)) * dt by ring]
            refine mul_le_mul_of_nonneg_right ?_ hdt_pos.le
            have hsub : Real.exp (2 * |A_coeff|) * (2 * |A_coeff| * S₀) ≤ T2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hpos1 : 0 ≤ S₀ ^ 2 := sq_nonneg S₀
              have hpos2 : 0 ≤ 2 * A_coeff ^ 2 := by positivity
              linarith
            rw [hC_eq]; linarith
    · intro i j v w
      rw [hfderiv2_diff i j v]
      simp only [smul_apply, p₀, PiLp.proj_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        abs_of_nonneg (div_nonneg (sq_nonneg _) hdt_pos.le),
        abs_of_nonneg (sq_nonneg A_coeff)]
      have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
      have hw0 : |w 0| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
      calc 2 * ((expIntegral A_coeff dt) ^ 2 / dt) * A_coeff ^ 2 * |v 0| * |w 0|
        _ ≤ 2 * (Real.exp (2 * |A_coeff|) * dt) * A_coeff ^ 2 * ‖v‖ * ‖w‖ := by
            refine mul_le_mul (mul_le_mul ?_ hv0 (abs_nonneg _) (by positivity)) hw0
              (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc2 (by norm_num)) (sq_nonneg _)
        _ ≤ C * dt * ‖v‖ * ‖w‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
            rw [show 2 * (Real.exp (2 * |A_coeff|) * dt) * A_coeff ^ 2 =
              (Real.exp (2 * |A_coeff|) * (2 * A_coeff ^ 2)) * dt by ring]
            refine mul_le_mul_of_nonneg_right ?_ hdt_pos.le
            have hsub : Real.exp (2 * |A_coeff|) * (2 * A_coeff ^ 2) ≤ T2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hpos1 : 0 ≤ S₀ ^ 2 := sq_nonneg S₀
              have hpos2 : 0 ≤ 2 * |A_coeff| * S₀ := by positivity
              linarith
            rw [hC_eq]; linarith

end OrnsteinUhlenbeckRealization

end ProbabilityTheory

end
