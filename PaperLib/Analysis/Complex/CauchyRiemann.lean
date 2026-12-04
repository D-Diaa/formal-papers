module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Complexification, Cauchy-Riemann Characterization, and Doubly Periodic Entire Functions

Provides the realification ring homomorphism `ℂ →+* Matrix (Fin 2) (Fin 2) ℝ`, the classical
Cauchy-Riemann equivalence for complex differentiability at a point, and Liouville constancy for
doubly periodic entire functions on `ℂ`.

## Main declarations

* `Complex.complexToRealVec`, `Complex.complexToRealMat`, `Complex.complexToRealMat_mulVec`,
  `Complex.complexToRealMat_I`, `Complex.complexToRealMat_exp_mul_I`: identification of `ℂ` with
  `EuclideanSpace ℝ (Fin 2)` and the real matrix algebra representation
  `z ↦ [[Re z, -Im z], [Im z, Re z]]`.
* `Complex.differentiableAt_complex_iff_cauchyRiemann`: real differentiability plus the
  Cauchy-Riemann partial derivative equations characterize complex differentiability.
* `Complex.doubly_periodic_entire_const`: every entire function invariant under two `ℝ`-linearly
  independent translations `ω₁, ω₂ ∈ ℂ` is constant.
-/

public section
noncomputable section

namespace Complex

open TauCeti

/-! ### 1. Realification of Complex Numbers and Multiplication -/

/-- Canonical vector identification `ℂ → EuclideanSpace ℝ (Fin 2)` sending `z ↦ (Re z, Im z)`. -/
def complexToRealVec (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.re, z.im]

theorem complexToRealVec_def (z : ℂ) :
    complexToRealVec z = WithLp.toLp 2 ![z.re, z.im] := by rfl

@[simp]
theorem complexToRealVec_apply (z : ℂ) (i : Fin 2) :
    complexToRealVec z i = if i = 0 then z.re else z.im := by
  fin_cases i <;> rfl

/-- Ring homomorphism `ℂ →+* Matrix (Fin 2) (Fin 2) ℝ` sending `z` to the rotation-scaling matrix
`[[Re z, -Im z], [Im z, Re z]]`. -/
def complexToRealMat : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => z.re
    | 0, 1 => -z.im
    | 1, 0 => z.im
    | 1, 1 => z.re
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' w z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' w z := by ext i j; fin_cases i <;> fin_cases j <;> simp; ring

theorem complexToRealMat_def (z : ℂ) :
    complexToRealMat z = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => z.re
      | 0, 1 => -z.im
      | 1, 0 => z.im
      | 1, 1 => z.re := by rfl

@[simp]
theorem complexToRealMat_apply (z : ℂ) (i j : Fin 2) :
    complexToRealMat z i j =
      match i, j with
      | 0, 0 => z.re
      | 0, 1 => -z.im
      | 1, 0 => z.im
      | 1, 1 => z.re := by rfl

/-- Equivariance of realification: multiplying by `complexToRealMat w` represents `w * ·`. -/
theorem complexToRealMat_mulVec (w z : ℂ) :
    Matrix.mulVec (complexToRealMat w) (complexToRealVec z).ofLp =
      (complexToRealVec (w * z)).ofLp := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Realification of the imaginary unit `i` equals `[[0, -1], [1, 0]]`. -/
theorem complexToRealMat_I :
    complexToRealMat Complex.I =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (0 : ℝ)
        | 0, 1 => -1
        | 1, 0 => 1
        | 1, 1 => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Realification of `exp(i φ)` decomposes into `cos φ • I₂ + sin φ • [[0, -1], [1, 0]]`. -/
theorem complexToRealMat_exp_mul_I (φ : ℝ) :
    complexToRealMat (Complex.exp (φ * Complex.I)) =
      Real.cos φ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        Real.sin φ • Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => (0 : ℝ)
          | 0, 1 => -1
          | 1, 0 => 1
          | 1, 1 => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-! ### 2. Cauchy-Riemann Equations and Doubly Periodic Entire Functions -/

/-- **Cauchy-Riemann characterization**: a map `f : ℂ → ℂ` is complex-differentiable at `z₀` iff
it is real-differentiable at `z₀` and satisfies `∂_x (Re ∘ f) = ∂_y (Im ∘ f)` and
`∂_x (Im ∘ f) = -∂_y (Re ∘ f)`. -/
theorem differentiableAt_complex_iff_cauchyRiemann {f : ℂ → ℂ} {z₀ : ℂ} :
    DifferentiableAt ℂ f z₀ ↔
      DifferentiableAt ℝ f z₀ ∧
        fderiv ℝ (fun z ↦ (f z).re) z₀ 1 = fderiv ℝ (fun z ↦ (f z).im) z₀ Complex.I ∧
        fderiv ℝ (fun z ↦ (f z).im) z₀ 1 = -fderiv ℝ (fun z ↦ (f z).re) z₀ Complex.I := by
  have hre : ∀ (hf : DifferentiableAt ℝ f z₀) (w : ℂ),
      fderiv ℝ (fun z ↦ (f z).re) z₀ w = (fderiv ℝ f z₀ w).re := fun hf w ↦ by
    have h := Complex.reCLM.hasFDerivAt.comp z₀ hf.hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L w) h.fderiv
  have him : ∀ (hf : DifferentiableAt ℝ f z₀) (w : ℂ),
      fderiv ℝ (fun z ↦ (f z).im) z₀ w = (fderiv ℝ f z₀ w).im := fun hf w ↦ by
    have h := Complex.imCLM.hasFDerivAt.comp z₀ hf.hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L w) h.fderiv
  constructor
  · intro hf
    have hfr : DifferentiableAt ℝ f z₀ := hf.restrictScalars ℝ
    have hc : TauCeti.conjWirtingerDeriv f z₀ 1 = 0 := by
      simp [hf.conjWirtingerDeriv_eq_zero]
    rw [TauCeti.conjWirtingerDeriv_apply] at hc
    have h0 : fderiv ℝ f z₀ 1 + Complex.I • fderiv ℝ f z₀ Complex.I = 0 := by
      have h2 := congrArg ((2 : ℂ) • ·) hc
      simpa [smul_smul] using h2
    have h0re := congrArg Complex.re h0
    have h0im := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.add_im, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.zero_re, Complex.zero_im]
      at h0re h0im
    rw [hre hfr, hre hfr, him hfr, him hfr]
    exact ⟨hfr, by linarith, by linarith⟩
  · rintro ⟨hfr, hcr1, hcr2⟩
    rw [hre hfr, him hfr] at hcr1
    rw [him hfr, hre hfr] at hcr2
    have hcw : TauCeti.conjWirtingerDeriv f z₀ 1 = 0 := by
      rw [TauCeti.conjWirtingerDeriv_apply]
      have hsum : fderiv ℝ f z₀ 1 + Complex.I • fderiv ℝ f z₀ Complex.I = 0 := by
        apply Complex.ext
        · simp [Complex.add_re, smul_eq_mul, hcr1]
        · simp [Complex.add_im, smul_eq_mul, hcr2]
      have hI1 : Complex.I • (1 : ℂ) = Complex.I := by simp
      rw [hI1, hsum, smul_zero]
    let c : ℂ := TauCeti.wirtingerDeriv f z₀ 1
    have hfderiv : ∀ v : ℂ, fderiv ℝ f z₀ v = c * v := fun v ↦ by
      rw [TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv, hcw,
        smul_zero, add_zero, smul_eq_mul, mul_comm]
    have hC : HasDerivAt f c z₀ := by
      rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
      have hfr0 := hfr.hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hfr0
      simpa [hfderiv, mul_comm] using hfr0
    exact hC.differentiableAt

/-- **Liouville constancy of doubly periodic entire functions**: if `f : ℂ → ℂ` is complex
differentiable everywhere and periodic with respect to two `ℝ`-linearly independent periods
`ω₁, ω₂ ∈ ℂ` (`Re ω₁ * Im ω₂ - Im ω₁ * Re ω₂ ≠ 0`), then `f` is constant. -/
theorem doubly_periodic_entire_const {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ω₁ ω₂ : ℂ} (hω : ω₁.re * ω₂.im - ω₁.im * ω₂.re ≠ 0)
    (hp₁ : ∀ z, f (z + ω₁) = f z) (hp₂ : ∀ z, f (z + ω₂) = f z) :
    ∀ z w, f z = f w := by
  let K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * ω₁ + (p.2 : ℂ) * ω₂) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKbdd : Bornology.IsBounded (f '' K) := (hK.image hf.continuous).isBounded
  have hp₁z : ∀ (k : ℤ) (z : ℂ), f (z + (k : ℂ) * ω₁) = f z := fun k z ↦ by
    induction k using Int.induction_on generalizing z with
    | zero => simp
    | succ n ih =>
      push_cast at ih ⊢
      rw [add_mul, one_mul, ← add_assoc, hp₁, ih]
    | pred n ih =>
      push_cast at ih ⊢
      have hstep : f (z + (-(n : ℂ) - 1) * ω₁) = f (z + (-(n : ℂ)) * ω₁) := by
        rw [← hp₁ (z + (-(n : ℂ) - 1) * ω₁)]
        congr 1
        ring
      exact hstep.trans (ih z)
  have hp₂z : ∀ (k : ℤ) (z : ℂ), f (z + (k : ℂ) * ω₂) = f z := fun k z ↦ by
    induction k using Int.induction_on generalizing z with
    | zero => simp
    | succ n ih =>
      push_cast at ih ⊢
      rw [add_mul, one_mul, ← add_assoc, hp₂, ih]
    | pred n ih =>
      push_cast at ih ⊢
      have hstep : f (z + (-(n : ℂ) - 1) * ω₂) = f (z + (-(n : ℂ)) * ω₂) := by
        rw [← hp₂ (z + (-(n : ℂ) - 1) * ω₂)]
        congr 1
        ring
      exact hstep.trans (ih z)
  have hp_range : Set.range f ⊆ f '' K := by
    rintro _ ⟨z, rfl⟩
    let a : ℝ := (z.re * ω₂.im - z.im * ω₂.re) / (ω₁.re * ω₂.im - ω₁.im * ω₂.re)
    let b : ℝ := (ω₁.re * z.im - ω₁.im * z.re) / (ω₁.re * ω₂.im - ω₁.im * ω₂.re)
    have hω' : ω₂.im * ω₁.re - ω₂.re * ω₁.im ≠ 0 := by
      intro h0
      apply hω
      linear_combination h0
    have hz_eq : z = (a : ℂ) * ω₁ + (b : ℂ) * ω₂ := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        dsimp [a, b]; field_simp [hω, hω']; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        dsimp [a, b]; field_simp [hω, hω']; ring
    let fa : ℝ := Int.fract a
    let fb : ℝ := Int.fract b
    have hfa : fa ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩
    have hfb : fb ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩
    let z₀ : ℂ := (fa : ℂ) * ω₁ + (fb : ℂ) * ω₂
    have hz₀K : z₀ ∈ K := ⟨(fa, fb), ⟨hfa, hfb⟩, rfl⟩
    have hfz : f z = f z₀ := by
      have ha_eq : (a : ℂ) = (fa : ℂ) + (⌊a⌋ : ℂ) := by
        exact_mod_cast (Int.fract_add_floor a).symm
      have hb_eq : (b : ℂ) = (fb : ℂ) + (⌊b⌋ : ℂ) := by
        exact_mod_cast (Int.fract_add_floor b).symm
      calc f z = f ((z₀ + (⌊a⌋ : ℂ) * ω₁) + (⌊b⌋ : ℂ) * ω₂) := by
            congr 1; rw [hz_eq, ha_eq, hb_eq]; dsimp [z₀]; ring
        _ = f (z₀ + (⌊a⌋ : ℂ) * ω₁) := hp₂z ⌊b⌋ _
        _ = f z₀ := hp₁z ⌊a⌋ z₀
    exact ⟨z₀, hz₀K, hfz.symm⟩
  exact hf.apply_eq_apply_of_bounded (hKbdd.subset hp_range)

end Complex

end
