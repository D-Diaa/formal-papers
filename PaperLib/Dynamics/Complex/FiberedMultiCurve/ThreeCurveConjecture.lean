module

public import PaperLib.Dynamics.Complex.ParabolicMandelbrot
public import PaperLib.Dynamics.Complex.FiberedMultiCurve.MultiTube

/-!
# Polynomial Three-Curve Conjecture near the Three-Petal Parabolic Parameter

Canonical `Prop` predicate and unconditional base/sharpness results for the Polynomial Three-Curve
Conjecture in fibered quadratic dynamics over irrational circle rotations:

1. **The $3$-petal parabolic parameter $c_0$**: $\lambda_0 = e^{2\pi i / 3}$ is a primitive cube
   root of unity corresponding to the canonical quadratic parameter
   `PaperLib.Dynamics.threePetalParabolicParam`
   $c_0 = \frac{\lambda_0}{2}\bigl(1 - \frac{\lambda_0}{2}\bigr) =
   -\frac{1}{8} + i\frac{3\sqrt{3}}{8}$,
   whose fixed point $z_* = \lambda_0 / 2$ is parabolic with multiplier $\lambda_0$
   (`PaperLib.Dynamics.threePetalParabolicParam_isParabolic`,
   `PaperLib.Dynamics.threePetalParabolicParam_mem_mandelbrotSet`,
   `PaperLib.Dynamics.exists_static_threePetalParabolicFixedPt`).
2. **Open conjecture predicate and conditional consequences**:
   `PaperLib.Dynamics.PolynomialThreeCurveConjecture` asserts that for every $\varepsilon > 0$ and
   every sufficiently small irrational rotation $\alpha > 0$, there exists a continuous parameter
   loop $\mathcal{C} : \mathbb{T}^1 \to \mathbb{C}$ in the $\varepsilon$-neighborhood of $c_0$ such
   that the canonical fibered quadratic polynomial $p_\theta(z) = z^2 + \mathcal{C}(\theta)$ admits
   a dynamically invariant $3$-curve $\Gamma$ in the $\varepsilon$-neighborhood of
   $\mathbb{T}^1 \times \{z_*\}$
   (`PaperLib.Dynamics.conditional_threeCurve_of_polynomialThreeCurveConjecture`).

## Main declarations

- `PaperLib.Dynamics.threePetalParabolicParam`, `PaperLib.Dynamics.threePetalParabolicParam_eq`
- `PaperLib.Dynamics.threePetalParabolicParam_isParabolic`,
  `PaperLib.Dynamics.threePetalParabolicParam_mem_mandelbrotSet`,
  `PaperLib.Dynamics.exists_static_threePetalParabolicFixedPt`,
  `PaperLib.Dynamics.not_exists_invariantMultiCurve_zero`
- `PaperLib.Dynamics.PolynomialThreeCurveConjecture`,
  `PaperLib.Dynamics.polynomialThreeCurveConjecture_iff`,
  `PaperLib.Dynamics.conditional_threeCurve_of_polynomialThreeCurveConjecture`

## References

- J. Milnor, *Dynamics in One Complex Variable*, Vieweg+Teubner Verlag, Wiesbaden, 2000,
  doi:10.1007/978-3-663-08092-3.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, doi:10.1017/cbo9780511809187.
- O. Sester, *Hyperbolicité des polynômes fibrés*, Bull. Soc. Math. France **127** (1999),
  393–428, doi:10.24033/bsmf.2354.
- T. H. Jäger and J. Stark, *Towards a classification for quasiperiodically forced circle
  homeomorphisms*, J. London Math. Soc. **73** (2006), 727–744, doi:10.1112/s0024610706022782.
- M. Ponce, *Towards a semi-local study of parabolic invariant curves for fibered holomorphic
  maps*, Ergodic Theory Dynam. Systems **32** (2011), 2056–2070, doi:10.1017/s0143385711000708.
- I. Domínguez, *Existence of attracting invariant 2-curves in fibred quadratic dynamics*, 2024.
-/

public section

open Filter Function MeasureTheory Metric Polynomial Set Topology

namespace PaperLib.Dynamics

private noncomputable def threePetalMultiplier : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma threePetalMultiplier_eq :
    threePetalMultiplier = -(1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℂ) := by
  rw [threePetalMultiplier, show (2 : ℂ) * ↑Real.pi * Complex.I / 3 =
    ↑(2 * Real.pi / 3) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast
  ring

private lemma threePetalMultiplier_cube : threePetalMultiplier ^ 3 = 1 := by
  rw [threePetalMultiplier, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by ring
  rw [h, Complex.exp_two_pi_mul_I]

/-- Canonical quadratic parameter
$c_0 = \frac{\lambda_0}{2}\bigl(1 - \frac{\lambda_0}{2}\bigr)$ corresponding to the $3$-petal
parabolic multiplier $\lambda_0 = e^{2\pi i / 3}$. -/
@[expose]
noncomputable def threePetalParabolicParam : ℂ :=
  let lam := Complex.exp (2 * Real.pi * Complex.I / 3)
  lam / 2 * (1 - lam / 2)

/-- Explicit rectangular coordinates
$c_0 = -\frac{1}{8} + i\frac{3\sqrt{3}}{8}$ of `PaperLib.Dynamics.threePetalParabolicParam`. -/
theorem threePetalParabolicParam_eq :
    threePetalParabolicParam = -(1 / 8 : ℂ) + Complex.I * (3 * Real.sqrt 3 / 8 : ℂ) := by
  change threePetalMultiplier / 2 * (1 - threePetalMultiplier / 2) = _
  rw [threePetalMultiplier_eq]
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    (-(1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℂ)) / 2 *
        (1 - (-(1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℂ)) / 2)
      = -(5 / 16 : ℂ) - (Complex.I ^ 2) * (Real.sqrt 3 : ℂ) ^ 2 / 16 +
          Complex.I * (3 * Real.sqrt 3 / 8 : ℂ) := by ring
    _ = -(5 / 16 : ℂ) - (-1) * 3 / 16 + Complex.I * (3 * Real.sqrt 3 / 8 : ℂ) := by
        rw [hI, h3]
    _ = -(1 / 8 : ℂ) + Complex.I * (3 * Real.sqrt 3 / 8 : ℂ) := by ring

/-- At `PaperLib.Dynamics.threePetalParabolicParam`, the static quadratic map $z \mapsto z^2 + c_0$
admits a fixed point $z_* = e^{2\pi i / 3} / 2$ of multiplier $\lambda_0 = e^{2\pi i / 3}$ with
$\lambda_0^3 = 1$. -/
theorem exists_static_threePetalParabolicFixedPt :
    ∃ z₀ : ℂ,
      Function.IsFixedPt (Complex.quadraticMap threePetalParabolicParam) z₀ ∧
      deriv (Complex.quadraticMap threePetalParabolicParam) z₀ =
        Complex.exp (2 * Real.pi * Complex.I / 3) ∧
      (deriv (Complex.quadraticMap threePetalParabolicParam) z₀) ^ 3 = 1 := by
  let z₀ : ℂ := threePetalMultiplier / 2
  refine ⟨z₀, ?_, ?_, ?_⟩
  · change Complex.quadraticMap threePetalParabolicParam z₀ = z₀
    rw [Complex.quadraticMap_def]
    change (threePetalMultiplier / 2) ^ 2 +
      threePetalMultiplier / 2 * (1 - threePetalMultiplier / 2) = threePetalMultiplier / 2
    ring
  · rw [Complex.deriv_quadraticMap]
    change 2 * (threePetalMultiplier / 2) = threePetalMultiplier
    ring
  · rw [Complex.deriv_quadraticMap]
    change (2 * (threePetalMultiplier / 2)) ^ 3 = 1
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact threePetalMultiplier_cube

/-- `PaperLib.Dynamics.threePetalParabolicParam` is a parabolic quadratic parameter. -/
theorem threePetalParabolicParam_isParabolic :
    Complex.IsParabolicQuadratic threePetalParabolicParam := by
  obtain ⟨z₀, hfix, -, hpow⟩ := exists_static_threePetalParabolicFixedPt
  rw [Complex.isParabolicQuadratic_iff_exists_isPeriodicPt_and_deriv_eq_one]
  refine ⟨3, by decide, z₀, hfix.isPeriodicPt 3, ?_⟩
  have hd : HasDerivAt (Complex.quadraticMap threePetalParabolicParam) (2 * z₀) z₀ :=
    Complex.hasDerivAt_quadraticMap threePetalParabolicParam z₀
  have hd2 := hd.comp_of_eq z₀ hd hfix.eq.symm
  have hd3 := hd2.comp_of_eq z₀ hd hfix.eq.symm
  change deriv ((Complex.quadraticMap threePetalParabolicParam)^[3]) z₀ = 1
  rw [show (Complex.quadraticMap threePetalParabolicParam)^[3] =
      (Complex.quadraticMap threePetalParabolicParam ∘
        Complex.quadraticMap threePetalParabolicParam) ∘
        Complex.quadraticMap threePetalParabolicParam by rfl, hd3.deriv]
  rw [Complex.deriv_quadraticMap] at hpow
  have hmul3 : 2 * z₀ * (2 * z₀) * (2 * z₀) = (2 * z₀) ^ 3 := by ring
  rw [hmul3, hpow]

/-- `PaperLib.Dynamics.threePetalParabolicParam` belongs to the Mandelbrot set
`Complex.mandelbrotSet`. -/
theorem threePetalParabolicParam_mem_mandelbrotSet :
    threePetalParabolicParam ∈ Complex.mandelbrotSet :=
  threePetalParabolicParam_isParabolic.mem_mandelbrotSet

/-- Sharpness of the positive-order hypothesis `1 ≤ n`: no $0$-curve can be dynamically
invariant. -/
theorem not_exists_invariantMultiCurve_zero (n : ℕ) (f : UnitAddCircle → ℂ → ℂ) (α : ℝ)
    (Γ : Set (UnitAddCircle × ℂ)) (hn : n = 0) :
    ¬ IsInvariantMultiCurve n f α Γ := by
  subst hn
  rw [isInvariantMultiCurve_iff]
  rintro ⟨h1, -⟩
  omega

/-- **Polynomial Three-Curve Conjecture**: for every radius $\varepsilon > 0$, for every
sufficiently small irrational rotation angle $\alpha > 0$, there exists a continuous parameter loop
$\mathcal{C} : \mathbb{T}^1 \to \mathbb{C}$ satisfying
$\lVert \mathcal{C}(\theta) - c_0 \rVert < \varepsilon$ for all $\theta \in \mathbb{T}^1$ such
that the canonical fibered quadratic polynomial $p_\theta(z) = z^2 + \mathcal{C}(\theta)$ admits a
dynamically invariant $3$-curve $\Gamma$ inside the $\varepsilon$-neighborhood of
$\mathbb{T}^1 \times \{z_*\}$.

*Reference*: I. Domínguez, *Existence of attracting invariant 2-curves in fibred quadratic
dynamics*, 2024. -/
@[expose]
def PolynomialThreeCurveConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α : ℝ, 0 < α → α < α₀ → Irrational α →
      ∃ C : UnitAddCircle → ℂ, Continuous C ∧
        (∀ θ : UnitAddCircle, ‖C θ - threePetalParabolicParam‖ < ε) ∧
        ∃ Γ : Set (UnitAddCircle × ℂ),
          IsInvariantMultiCurve 3
            (fun θ z ↦ (Complex.quadraticPoly (C θ)).eval z) α Γ ∧
          ∀ q ∈ Γ, ‖q.2 - Complex.exp (2 * Real.pi * Complex.I / 3) / 2‖ < ε

/-- Characterization of `PaperLib.Dynamics.PolynomialThreeCurveConjecture`. -/
@[grind =]
lemma polynomialThreeCurveConjecture_iff :
    PolynomialThreeCurveConjecture ↔
      (∀ ε : ℝ, 0 < ε → ∃ α₀ : ℝ, 0 < α₀ ∧
        ∀ α : ℝ, 0 < α → α < α₀ → Irrational α →
          ∃ C : UnitAddCircle → ℂ, Continuous C ∧
            (∀ θ : UnitAddCircle, ‖C θ - threePetalParabolicParam‖ < ε) ∧
            ∃ Γ : Set (UnitAddCircle × ℂ),
              IsInvariantMultiCurve 3
                (fun θ z ↦ (Complex.quadraticPoly (C θ)).eval z) α Γ ∧
              ∀ q ∈ Γ, ‖q.2 - Complex.exp (2 * Real.pi * Complex.I / 3) / 2‖ < ε) := Iff.rfl

/-- Conditional consequence of `PaperLib.Dynamics.PolynomialThreeCurveConjecture`: any invariant
$3$-curve supplied by the conjecture defines a continuous fibered polynomial family
$\theta \mapsto z^2 + \mathcal{C}(\theta)$ whose $3$-curve has exact $3$-point fibers over every
angle $\theta \in \mathbb{T}^1$ and, when attracting, has an open basin of attraction in
$\mathbb{T}^1 \times \mathbb{C}$. -/
theorem conditional_threeCurve_of_polynomialThreeCurveConjecture
    (hconj : PolynomialThreeCurveConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α < α₀ → Irrational α →
      ∃ C : UnitAddCircle → ℂ,
        IsContinuousFibredPoly (fun θ ↦ Complex.quadraticPoly (C θ)) ∧
        (∀ θ : UnitAddCircle, ‖C θ - threePetalParabolicParam‖ < ε) ∧
        ∃ Γ : Set (UnitAddCircle × ℂ),
          IsMultiCurve 3 Γ ∧
          IsInvariantMultiCurve 3
            (fun θ z ↦ (Complex.quadraticPoly (C θ)).eval z) α Γ ∧
          (∀ θ : UnitAddCircle, Set.ncard {z : ℂ | (θ, z) ∈ Γ} = 3) ∧
          (IsAttractingMultiCurve 3 (fun θ ↦ Complex.quadraticPoly (C θ)) α Γ →
            IsOpen (multiCurveBasin (fun θ ↦ Complex.quadraticPoly (C θ)) α Γ)) := by
  obtain ⟨α₀, hα₀, hmain⟩ := hconj ε hε
  refine ⟨α₀, hα₀, fun α hαpos hαlt hαirr ↦ ?_⟩
  obtain ⟨C, hCcont, hCclose, Γ, hinv, _⟩ := hmain α hαpos hαlt hαirr
  have hp : IsContinuousFibredPoly (fun θ ↦ Complex.quadraticPoly (C θ)) := by
    rw [isContinuousFibredPoly_iff]
    refine ⟨⟨2, fun θ ↦ ?_⟩, fun k ↦ ?_⟩
    · calc
        (Complex.quadraticPoly (C θ)).natDegree = 2 := Complex.natDegree_quadraticPoly (C θ)
        _ ≤ 2 := le_rfl
    · have hco : ∀ θ : UnitAddCircle,
          (Complex.quadraticPoly (C θ)).coeff k =
            if k = 2 then 1 else if k = 0 then C θ else 0 := fun θ ↦ by
        rw [Complex.quadraticPoly_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_C]
        rcases eq_or_ne k 2 with rfl | hk2
        · simp
        · rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · simp [hk2, hk0]
      simp_rw [hco]
      rcases eq_or_ne k 2 with rfl | hk2
      · simp only [↓reduceIte]
        exact continuous_const
      · simp only [hk2, ↓reduceIte]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [↓reduceIte]
          exact hCcont
        · simp only [hk0, ↓reduceIte]
          exact continuous_const
  obtain ⟨_, γt, τ, hγt, hinj, rfl, _⟩ := (isInvariantMultiCurve_iff).mp hinv
  refine ⟨C, hp, hCclose, multiCurveSet 3 γt, ⟨by decide, γt, hγt, hinj, rfl⟩, hinv,
    fun θ ↦ ncard_fiber_multiCurveSet_eq (by decide) hinj θ,
    fun hattr ↦ isOpen_multiCurveBasin (by decide) hp hαirr hattr⟩

end PaperLib.Dynamics
