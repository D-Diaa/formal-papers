module

public import PaperLib.Dynamics.Flow.DarbouxIntegrability.Defs

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Calculus.MeanValue

/-!
# General Darboux Integrability Theorems

General $n$-dimensional theorems for Darboux integrability of polynomial vector fields over
commutative rings, unique factorization domains, characteristic-$0$ fields, and $\mathbb{R}^n$:

- **Trajectory differentiation**: `PaperLib.Dynamics.IsPolyVectorFieldTrajectory.hasDerivAt_eval`.
- **Darboux Integrating Criterion (`\label{thm:darboux_integrating_criterion}`)**:
  `PaperLib.Dynamics.darbouxFunction_hasFDerivAt_of_darboux`,
  `PaperLib.Dynamics.isPolyVectorFieldFirstIntegralOn_darbouxFunction`,
  and `PaperLib.Dynamics.IsPolyVectorFieldTrajectory.darbouxFunction_eq_const` — if
  $\sum_i \lambda_i K_i + \sum_j \mu_j L_j = 0$, then $G = \prod |f_i|^{\lambda_i}
  \prod \exp(g_j / h_j)^{\mu_j}$ is a first integral of $X$ on the nonvanishing locus and
  constant along every trajectory inside that locus.
- **Denominators of Exponential Factors (`\label{prop:exp_factor_denominator_darboux}`)**:
  `PaperLib.MvPolynomial.IsDarbouxPoly.of_expFactorRel` and
  `PaperLib.MvPolynomial.IsExpFactor.exists_isDarbouxPoly_denom` — over any unique factorization
  domain $R$, the denominator $h$ of an exponential factor $\exp(g / h)$ is a Darboux polynomial.
- **Product and Irreducible Factorization (`\label{prop:darboux_poly_factorization}`)**:
  `PaperLib.MvPolynomial.IsDarbouxPoly.mul`, `PaperLib.MvPolynomial.IsDarbouxPoly.pow`,
  `PaperLib.MvPolynomial.IsDarbouxPoly.finset_prod`,
  `PaperLib.MvPolynomial.IsDarbouxPoly.dvd_natCast_mul_deriv_of_isRelPrime`,
  `PaperLib.MvPolynomial.IsDarbouxPoly.of_irreducible_dvd`,
  `PaperLib.MvPolynomial.isDarbouxPoly_finset_prod_iff`,
  `PaperLib.MvPolynomial.cofactor_finset_prod_eq`, and
  `PaperLib.MvPolynomial.isDarbouxPoly_iff_forall_mem_factors` — over any field of characteristic
  $0$, a product of powers of pairwise non-associated irreducibles is Darboux iff each factor is
  Darboux, and the cofactor is the weighted sum of factor cofactors.
- **Non-vacuity witnesses**: 2D harmonic oscillator polynomial first integral, 1D exponential
  factor, and 2D saddle Darboux first integral.

## Main declarations

- `PaperLib.Dynamics.IsPolyVectorFieldTrajectory.hasDerivAt_eval`
- `PaperLib.Dynamics.darbouxFunction_hasFDerivAt_of_darboux`,
  `PaperLib.Dynamics.isPolyVectorFieldFirstIntegralOn_darbouxFunction`,
  `PaperLib.Dynamics.IsPolyVectorFieldTrajectory.darbouxFunction_eq_const`
- `PaperLib.MvPolynomial.IsDarbouxPoly.of_expFactorRel`,
  `PaperLib.MvPolynomial.IsExpFactor.exists_isDarbouxPoly_denom`
- `PaperLib.MvPolynomial.IsDarbouxPoly.mul`, `PaperLib.MvPolynomial.IsDarbouxPoly.pow`,
  `PaperLib.MvPolynomial.IsDarbouxPoly.finset_prod`,
  `PaperLib.MvPolynomial.IsDarbouxPoly.of_irreducible_dvd`,
  `PaperLib.MvPolynomial.isDarbouxPoly_finset_prod_iff`,
  `PaperLib.MvPolynomial.cofactor_finset_prod_eq`,
  `PaperLib.MvPolynomial.isDarbouxPoly_iff_forall_mem_factors`
- `PaperLib.Dynamics.exists_nontrivial_isPolyFirstIntegral_harmonic`,
  `PaperLib.Dynamics.exists_nontrivial_isExpFactor_constField`,
  `PaperLib.Dynamics.exists_nontrivial_isPolyVectorFieldFirstIntegralOn_saddle`

## References

- J. Llibre and X. Zhang, *Darboux theory of integrability in $\mathbb{C}^n$ taking into account
  the multiplicity*, J. Differential Equations (2009), DOI `10.1016/j.jde.2008.07.020`.
- J. Chavarriga, H. Giacomini, J. Giné, and J. Llibre, *Darboux integrability and the inverse
  integrating factor*, J. Differential Equations (2003), DOI `10.1016/s0022-0396(03)00190-6`.
- A. Goriely, *Integrability and Nonintegrability of Dynamical Systems*, Advanced Series in
  Nonlinear Dynamics, World Scientific (2001), DOI `10.1142/9789812811943`.
-/

public section

namespace PaperLib.Dynamics

section AnalyticDarboux

open _root_.MvPolynomial PaperLib.MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- Along an integral curve `γ` of `X` at `t ∈ I`, the time derivative of `eval (γ s) p` equals
`eval (γ t) (vectorFieldDeriv X p)`. -/
theorem IsPolyVectorFieldTrajectory.hasDerivAt_eval {X : σ → _root_.MvPolynomial σ ℝ}
    {γ : ℝ → σ → ℝ} {I : Set ℝ} (hγ : IsPolyVectorFieldTrajectory X γ I)
    (p : _root_.MvPolynomial σ ℝ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ _root_.MvPolynomial.eval (γ s) p)
      (_root_.MvPolynomial.eval (γ t) (PaperLib.MvPolynomial.vectorFieldDeriv X p)) t := by
  have h1 := (PaperLib.MvPolynomial.hasFDerivAt_eval p (γ t)).comp_hasDerivAt t
    ((isPolyVectorFieldTrajectory_iff _ _ _).mp hγ t ht)
  refine h1.congr_deriv ?_
  simp [realPolyVectorField_apply, eval_vectorFieldDeriv, mul_comm]

/-- Explicit directional-derivative formula for a Darboux function built from Darboux polynomials
`(f, K)` and exponential factors `(g, h, L)`. -/
theorem darbouxFunction_hasFDerivAt_of_darboux {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : σ → _root_.MvPolynomial σ ℝ}
    {f : ι → _root_.MvPolynomial σ ℝ} {K : ι → _root_.MvPolynomial σ ℝ} (lam : ι → ℝ)
    {g h : κ → _root_.MvPolynomial σ ℝ} {L : κ → _root_.MvPolynomial σ ℝ} (mu : κ → ℝ)
    (hfDarb : ∀ i : ι, PaperLib.MvPolynomial.IsDarbouxPoly X (f i) (K i))
    (hExp : ∀ j : κ, PaperLib.MvPolynomial.vectorFieldDeriv X (g j) * h j -
      g j * PaperLib.MvPolynomial.vectorFieldDeriv X (h j) = L j * (h j) ^ 2)
    {x : σ → ℝ}
    (hf : ∀ i : ι, _root_.MvPolynomial.eval x (f i) ≠ 0)
    (hh : ∀ j : κ, _root_.MvPolynomial.eval x (h j) ≠ 0) :
    ∃ D : (σ → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (darbouxFunction f lam g h mu) D x ∧
        D (realPolyVectorField X x) =
          (∑ i : ι, lam i * _root_.MvPolynomial.eval x (K i) +
            ∑ j : κ, mu j * _root_.MvPolynomial.eval x (L j)) *
            darbouxFunction f lam g h mu x := by
  obtain ⟨D, hD, hDeval⟩ := darbouxFunction_hasFDerivAt X f lam g h mu hf hh
  refine ⟨D, hD, ?_⟩
  rw [hDeval]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfi : _root_.MvPolynomial.eval x (f i) ≠ 0 := hf i
    have hi : PaperLib.MvPolynomial.vectorFieldDeriv X (f i) = K i * f i :=
      (isDarbouxPoly_iff _ _ _).mp (hfDarb i)
    rw [hi, map_mul]
    field_simp [hfi]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hhj : _root_.MvPolynomial.eval x (h j) ≠ 0 := hh j
    rw [hExp j, map_mul, map_pow]
    field_simp [hhj]

/-- **Darboux Integrating Criterion**: if `(f, K)` are Darboux polynomials and `(g, h, L)` satisfy
the exponential-factor equation with cofactor balance $\sum_i \lambda_i K_i + \sum_j \mu_j L_j = 0$,
then `darbouxFunction f lam g h mu` is a first integral of `X` on the open nonvanishing locus. -/
theorem isPolyVectorFieldFirstIntegralOn_darbouxFunction {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : σ → _root_.MvPolynomial σ ℝ}
    {f : ι → _root_.MvPolynomial σ ℝ} {K : ι → _root_.MvPolynomial σ ℝ} (lam : ι → ℝ)
    {g h : κ → _root_.MvPolynomial σ ℝ} {L : κ → _root_.MvPolynomial σ ℝ} (mu : κ → ℝ)
    (hfDarb : ∀ i : ι, PaperLib.MvPolynomial.IsDarbouxPoly X (f i) (K i))
    (hExp : ∀ j : κ, PaperLib.MvPolynomial.vectorFieldDeriv X (g j) * h j -
      g j * PaperLib.MvPolynomial.vectorFieldDeriv X (h j) = L j * (h j) ^ 2)
    (hbal : ∑ i : ι, C (lam i) * K i + ∑ j : κ, C (mu j) * L j = 0) :
    IsPolyVectorFieldFirstIntegralOn X (darbouxFunction f lam g h mu)
      {x | (∀ i : ι, _root_.MvPolynomial.eval x (f i) ≠ 0) ∧
        (∀ j : κ, _root_.MvPolynomial.eval x (h j) ≠ 0)} := by
  rw [isPolyVectorFieldFirstIntegralOn_iff]
  intro x ⟨hf, hh⟩
  obtain ⟨D, hD, hDeval⟩ :=
    darbouxFunction_hasFDerivAt_of_darboux lam mu hfDarb hExp hf hh
  refine ⟨D, hD, ?_⟩
  rw [hDeval]
  have hev := congrArg (_root_.MvPolynomial.eval x) hbal
  simp only [map_add, map_sum, map_mul, eval_C, map_zero] at hev
  rw [hev, zero_mul]

/-- Along any integral curve `γ` of `X` on an order-connected set `I` remaining inside the
nonvanishing locus, a balanced Darboux function is constant on `I`. -/
theorem IsPolyVectorFieldTrajectory.darbouxFunction_eq_const {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : σ → _root_.MvPolynomial σ ℝ} {γ : ℝ → σ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hγ : IsPolyVectorFieldTrajectory X γ I)
    {f : ι → _root_.MvPolynomial σ ℝ} {K : ι → _root_.MvPolynomial σ ℝ} (lam : ι → ℝ)
    {g h : κ → _root_.MvPolynomial σ ℝ} {L : κ → _root_.MvPolynomial σ ℝ} (mu : κ → ℝ)
    (hfDarb : ∀ i : ι, PaperLib.MvPolynomial.IsDarbouxPoly X (f i) (K i))
    (hExp : ∀ j : κ, PaperLib.MvPolynomial.vectorFieldDeriv X (g j) * h j -
      g j * PaperLib.MvPolynomial.vectorFieldDeriv X (h j) = L j * (h j) ^ 2)
    (hbal : ∑ i : ι, C (lam i) * K i + ∑ j : κ, C (mu j) * L j = 0)
    (hdom : ∀ t ∈ I, (∀ i : ι, _root_.MvPolynomial.eval (γ t) (f i) ≠ 0) ∧
      (∀ j : κ, _root_.MvPolynomial.eval (γ t) (h j) ≠ 0))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    darbouxFunction f lam g h mu (γ s) = darbouxFunction f lam g h mu (γ t) := by
  have hfi := (isPolyVectorFieldFirstIntegralOn_iff _ _ _).mp
    (isPolyVectorFieldFirstIntegralOn_darbouxFunction lam mu hfDarb hExp hbal)
  have hderiv : ∀ τ ∈ I,
      HasDerivWithinAt (fun u ↦ darbouxFunction f lam g h mu (γ u)) 0 I τ := by
    intro τ hτ
    obtain ⟨D, hD, hDeval⟩ := hfi (γ τ) (hdom τ hτ)
    have hcomp : HasDerivAt (fun u ↦ darbouxFunction f lam g h mu (γ u))
        (D (realPolyVectorField X (γ τ))) τ :=
      hD.comp_hasDerivAt τ ((isPolyVectorFieldTrajectory_iff _ _ _).mp hγ τ hτ)
    rw [hDeval] at hcomp
    exact hcomp.hasDerivWithinAt
  have hconst_le : ∀ a b : ℝ, a ∈ I → b ∈ I → a ≤ b →
      darbouxFunction f lam g h mu (γ a) = darbouxFunction f lam g h mu (γ b) := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ I := hI.out ha hb
    have hdiff : Convex ℝ (Set.Icc a b) := convex_Icc a b
    have hzero : ‖darbouxFunction f lam g h mu (γ b) -
        darbouxFunction f lam g h mu (γ a)‖ ≤ 0 * ‖b - a‖ :=
      hdiff.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ ↦ (hderiv τ (hsub hτ)).mono hsub)
        (fun τ _ ↦ by simp)
        (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hzero
    exact hzero.symm
  rcases le_total s t with hst | hts
  · exact hconst_le s t hs ht hst
  · exact (hconst_le t s ht hs hts).symm

end AnalyticDarboux

end PaperLib.Dynamics

namespace PaperLib.MvPolynomial

section AlgebraicDarboux

open _root_.MvPolynomial

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- Every constant `C c` is a Darboux polynomial with cofactor `0`. -/
lemma isDarbouxPoly_C (X : σ → _root_.MvPolynomial σ R) (c : R) :
    IsDarbouxPoly X (C c) 0 := by
  simp

/-- Product of two Darboux polynomials is a Darboux polynomial with the sum of cofactors. -/
theorem IsDarbouxPoly.mul {X : σ → _root_.MvPolynomial σ R}
    {f₁ f₂ K₁ K₂ : _root_.MvPolynomial σ R}
    (h₁ : IsDarbouxPoly X f₁ K₁) (h₂ : IsDarbouxPoly X f₂ K₂) :
    IsDarbouxPoly X (f₁ * f₂) (K₁ + K₂) := by
  have h1 : vectorFieldDeriv X f₁ = K₁ * f₁ := (isDarbouxPoly_iff _ _ _).mp h₁
  have h2 : vectorFieldDeriv X f₂ = K₂ * f₂ := (isDarbouxPoly_iff _ _ _).mp h₂
  rw [isDarbouxPoly_iff, vectorFieldDeriv_mul, h1, h2]
  ring

/-- Any natural power `f ^ n` of a Darboux polynomial is a Darboux polynomial with cofactor
`(n : MvPolynomial σ R) * K`. -/
theorem IsDarbouxPoly.pow {X : σ → _root_.MvPolynomial σ R} {f K : _root_.MvPolynomial σ R}
    (hf : IsDarbouxPoly X f K) (n : ℕ) :
    IsDarbouxPoly X (f ^ n) (C (n : R) * K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, map_add, add_mul, map_one, one_mul]
    exact ih.mul hf

/-- A finite product $\prod_{j \in s} f_j^{\alpha_j}$ of Darboux polynomials is a Darboux
polynomial with cofactor $\sum_{j \in s} \alpha_j K_j$. -/
theorem IsDarbouxPoly.finset_prod {ι : Type*} (s : Finset ι)
    {X : σ → _root_.MvPolynomial σ R} {f K : ι → _root_.MvPolynomial σ R} (α : ι → ℕ)
    (hf : ∀ j ∈ s, IsDarbouxPoly X (f j) (K j)) :
    IsDarbouxPoly X (∏ j ∈ s, f j ^ α j) (∑ j ∈ s, C (α j : R) * K j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((hf a (Finset.mem_insert_self a s)).pow (α a)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Denominator of an Exponential Factor**: over a unique factorization domain `R`, if `g` and
`h` are relatively prime and $\mathcal{X}(g) h - g \mathcal{X}(h) = L h^2$, then $h$ is a
Darboux polynomial of `X`. -/
theorem IsDarbouxPoly.of_expFactorRel [UniqueFactorizationMonoid R]
    {X : σ → _root_.MvPolynomial σ R} {g h L : _root_.MvPolynomial σ R}
    (hrel : IsRelPrime g h)
    (hrelEq : vectorFieldDeriv X g * h - g * vectorFieldDeriv X h = L * h ^ 2) :
    ∃ K : _root_.MvPolynomial σ R, IsDarbouxPoly X h K := by
  have hdvd : h ∣ g * vectorFieldDeriv X h := by
    refine ⟨vectorFieldDeriv X g - L * h, ?_⟩
    linear_combination -hrelEq
  obtain ⟨K, hK⟩ := hrel.symm.dvd_of_dvd_mul_left hdvd
  exact ⟨K, by rw [isDarbouxPoly_iff, hK, mul_comm]⟩

/-- Every exponential factor `IsExpFactor X g h L` over a unique factorization domain `R` has
a Darboux denominator `h`. -/
theorem IsExpFactor.exists_isDarbouxPoly_denom [UniqueFactorizationMonoid R]
    {X : σ → _root_.MvPolynomial σ R} {g h L : _root_.MvPolynomial σ R}
    (hExp : IsExpFactor X g h L) :
    ∃ K : _root_.MvPolynomial σ R, IsDarbouxPoly X h K :=
  IsDarbouxPoly.of_expFactorRel hExp.relPrime hExp.deriv_eq

/-- Over an integral domain `R`, the cofactor of a nonzero Darboux polynomial is unique. -/
lemma IsDarbouxPoly.cofactor_eq [IsDomain R] {X : σ → _root_.MvPolynomial σ R}
    {f K₁ K₂ : _root_.MvPolynomial σ R}
    (hf : f ≠ 0) (h₁ : IsDarbouxPoly X f K₁) (h₂ : IsDarbouxPoly X f K₂) :
    K₁ = K₂ := by
  have h1 : vectorFieldDeriv X f = K₁ * f := (isDarbouxPoly_iff _ _ _).mp h₁
  have h2 : vectorFieldDeriv X f = K₂ * f := (isDarbouxPoly_iff _ _ _).mp h₂
  have hmul : K₁ * f = K₂ * f := h1.symm.trans h2
  exact mul_right_cancel₀ hf hmul

/-- Over a unique factorization domain `R`, if `p` and `g` are relatively prime in
`MvPolynomial σ R`, `p ≠ 0`, `α ≥ 1`, and `p ^ α * g` is a Darboux polynomial of `X`, then
`p ∣ C (α : R) * vectorFieldDeriv X p`. -/
theorem IsDarbouxPoly.dvd_natCast_mul_deriv_of_isRelPrime [UniqueFactorizationMonoid R] [IsDomain R]
    {X : σ → _root_.MvPolynomial σ R} {p g K : _root_.MvPolynomial σ R} {α : ℕ}
    (hp : p ≠ 0) (hrel : IsRelPrime p g) (hα : 0 < α)
    (hdarb : IsDarbouxPoly X (p ^ α * g) K) :
    p ∣ C (α : R) * vectorFieldDeriv X p := by
  have hpow : p ^ α = p ^ (α - 1) * p := by
    cases α with
    | zero => omega
    | succ k => simp [pow_succ]
  have hdarbEq : vectorFieldDeriv X (p ^ α * g) = K * (p ^ α * g) :=
    (isDarbouxPoly_iff _ _ _).mp hdarb
  have hderiv : K * (p ^ α * g) =
      p ^ (α - 1) * (C (α : R) * vectorFieldDeriv X p * g + p * vectorFieldDeriv X g) := by
    rw [← hdarbEq, vectorFieldDeriv_mul, vectorFieldDeriv_pow]
    calc
      C (α : R) * (p ^ (α - 1) * vectorFieldDeriv X p) * g + p ^ α * vectorFieldDeriv X g
        = p ^ (α - 1) * (C (α : R) * vectorFieldDeriv X p * g) +
            p ^ (α - 1) * (p * vectorFieldDeriv X g) := by
          rw [hpow]; ring
      _ = p ^ (α - 1) * (C (α : R) * vectorFieldDeriv X p * g + p * vectorFieldDeriv X g) := by
          ring
  have hcancel : K * (p * g) =
      C (α : R) * vectorFieldDeriv X p * g + p * vectorFieldDeriv X g := by
    apply mul_left_cancel₀ (pow_ne_zero (α - 1) hp)
    calc
      p ^ (α - 1) * (K * (p * g)) = K * (p ^ (α - 1) * p * g) := by ring
      _ = K * (p ^ α * g) := by rw [← hpow]
      _ = p ^ (α - 1) * (C (α : R) * vectorFieldDeriv X p * g + p * vectorFieldDeriv X g) := hderiv
  have hdvd : p ∣ C (α : R) * vectorFieldDeriv X p * g := by
    refine ⟨K * g - vectorFieldDeriv X g, ?_⟩
    linear_combination -hcancel
  exact hrel.dvd_of_dvd_mul_right hdvd

end AlgebraicDarboux

section FieldCharZero

open _root_.MvPolynomial

variable {F σ : Type*} [Field F] [CharZero F] [Fintype σ]

/-- Over a field `F` of characteristic `0`, any irreducible factor `p` of a nonzero Darboux
polynomial `f` is itself a Darboux polynomial. -/
theorem IsDarbouxPoly.of_irreducible_dvd {X : σ → _root_.MvPolynomial σ F}
    {f p Kf : _root_.MvPolynomial σ F} (hf : f ≠ 0) (hp : Irreducible p) (hpf : p ∣ f)
    (hdarb : IsDarbouxPoly X f Kf) :
    ∃ Kp : _root_.MvPolynomial σ F, IsDarbouxPoly X p Kp := by
  have hsplit : ∃ (α : ℕ) (g : _root_.MvPolynomial σ F), 0 < α ∧ ¬ p ∣ g ∧ f = p ^ α * g := by
    classical
    have haux : ∀ n : ℕ, ∀ f : _root_.MvPolynomial σ F,
        (UniqueFactorizationMonoid.factors f).card = n →
        f ≠ 0 → p ∣ f →
        ∃ (α : ℕ) (g : _root_.MvPolynomial σ F), 0 < α ∧ ¬ p ∣ g ∧ f = p ^ α * g := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro f hn hf0 hpf'
        obtain ⟨f', rfl⟩ := hpf'
        have hf'0 : f' ≠ 0 := right_ne_zero_of_mul hf0
        by_cases hpf'2 : p ∣ f'
        · have hcard : (UniqueFactorizationMonoid.factors f').card <
              (UniqueFactorizationMonoid.factors (p * f')).card := by
            have hrel := UniqueFactorizationMonoid.factors_mul hp.ne_zero hf'0
            rw [Multiset.card_eq_card_of_rel hrel, Multiset.card_add,
              UniqueFactorizationMonoid.card_factors_of_irreducible hp]
            omega
          obtain ⟨α, g, hα, hpg, hfeq⟩ := ih _ (hn ▸ hcard) f' rfl hf'0 hpf'2
          refine ⟨α + 1, g, Nat.succ_pos α, hpg, ?_⟩
          rw [hfeq, pow_succ']; ring
        · exact ⟨1, f', Nat.one_pos, hpf'2, by simp⟩
    exact haux (UniqueFactorizationMonoid.factors f).card f rfl hf hpf
  obtain ⟨α, g, hα, hpg, rfl⟩ := hsplit
  have hrel : IsRelPrime p g := by
    intro d hdp hdg
    obtain ⟨e, he⟩ := hdp
    rcases hp.isUnit_or_isUnit he with hdu | heu
    · exact hdu
    · obtain ⟨u, hu⟩ := heu
      have hpd : p ∣ d := ⟨(u⁻¹ : (_root_.MvPolynomial σ F)ˣ), by
        rw [he, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
      exact False.elim (hpg (hpd.trans hdg))
  have hdvd : p ∣ C (α : F) * vectorFieldDeriv X p :=
    hdarb.dvd_natCast_mul_deriv_of_isRelPrime hp.ne_zero hrel hα
  have hunit : IsUnit (C (α : F) : _root_.MvPolynomial σ F) :=
    (_root_.MvPolynomial.isUnit_iff_eq_C_of_isReduced).mpr
      ⟨(α : F), Ne.isUnit (Nat.cast_ne_zero.mpr hα.ne'), rfl⟩
  obtain ⟨Kp, hKp⟩ := (hunit.dvd_mul_left).mp hdvd
  exact ⟨Kp, by rw [isDarbouxPoly_iff, hKp, mul_comm]⟩

/-- **Irreducible Factorization of Darboux Polynomials**: over a characteristic-$0$ field `F`, a
nonzero factorization $f = c \prod_{j \in s} f_j^{\alpha_j}$ ($c \ne 0$, $\alpha_j > 0$,
irreducible $f_j$) is a Darboux polynomial of `X` if and only if each $f_j$ is a Darboux
polynomial of `X`. -/
theorem isDarbouxPoly_finset_prod_iff {ι : Type*} (s : Finset ι)
    {X : σ → _root_.MvPolynomial σ F} {c : F} (hc : c ≠ 0)
    {fac : ι → _root_.MvPolynomial σ F} (α : ι → ℕ)
    (hirr : ∀ j ∈ s, Irreducible (fac j))
    (hpos : ∀ j ∈ s, 0 < α j) :
    (∃ K : _root_.MvPolynomial σ F, IsDarbouxPoly X (C c * ∏ j ∈ s, fac j ^ α j) K) ↔
      ∀ j ∈ s, ∃ Kj : _root_.MvPolynomial σ F, IsDarbouxPoly X (fac j) Kj := by
  classical
  constructor
  · rintro ⟨K, hK⟩ j hj
    have hprod_ne : C c * ∏ i ∈ s, fac i ^ α i ≠ 0 := by
      refine mul_ne_zero (C_ne_zero.mpr hc) (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
      exact pow_ne_zero _ (hirr i hi).ne_zero
    have hdvd : fac j ∣ C c * ∏ i ∈ s, fac i ^ α i := by
      have h1 : fac j ∣ fac j ^ α j := dvd_pow_self _ (hpos j hj).ne'
      have h2 : fac j ^ α j ∣ ∏ i ∈ s, fac i ^ α i := Finset.dvd_prod_of_mem _ hj
      exact h1.trans (h2.trans (dvd_mul_left _ _))
    exact hK.of_irreducible_dvd hprod_ne (hirr j hj) hdvd
  · intro hfac
    choose Kfac hKfac using hfac
    let K : ι → _root_.MvPolynomial σ F := fun j ↦ if hj : j ∈ s then Kfac j hj else 0
    have hK : ∀ j ∈ s, IsDarbouxPoly X (fac j) (K j) := fun j hj ↦ by
      simp only [K, hj, ↓reduceDIte]
      exact hKfac j hj
    refine ⟨∑ j ∈ s, C (α j : F) * K j, ?_⟩
    simpa [zero_add] using (isDarbouxPoly_C X c).mul (IsDarbouxPoly.finset_prod s α hK)

omit [CharZero F] in
/-- **Cofactor Decomposition**: over a field `F`, if
$f = c \prod_{j \in s} f_j^{\alpha_j}$ ($c \ne 0$) has cofactor `Kf` and each `f j` has cofactor
`Kfac j`, then $K_f = \sum_{j \in s} \alpha_j K_j$. -/
theorem cofactor_finset_prod_eq {ι : Type*} (s : Finset ι)
    {X : σ → _root_.MvPolynomial σ F} {c : F} (hc : c ≠ 0)
    {fac Kfac : ι → _root_.MvPolynomial σ F} (α : ι → ℕ)
    (hne : ∀ j ∈ s, fac j ≠ 0)
    {Kf : _root_.MvPolynomial σ F}
    (hf : IsDarbouxPoly X (C c * ∏ j ∈ s, fac j ^ α j) Kf)
    (hfac : ∀ j ∈ s, IsDarbouxPoly X (fac j) (Kfac j)) :
    Kf = ∑ j ∈ s, C (α j : F) * Kfac j := by
  have hprod_ne : C c * ∏ j ∈ s, fac j ^ α j ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hc) (Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _ (hne j hj))
  have hf2 : IsDarbouxPoly X (C c * ∏ j ∈ s, fac j ^ α j)
      (∑ j ∈ s, C (α j : F) * Kfac j) := by
    simpa [zero_add] using (isDarbouxPoly_C X c).mul (IsDarbouxPoly.finset_prod s α hfac)
  exact hf.cofactor_eq hprod_ne hf2

/-- **Factorization Criterion via UFD Factors**: a nonzero polynomial $f \in F[\sigma]$ over a
characteristic-$0$ field is a Darboux polynomial if and only if every irreducible factor in
`UniqueFactorizationMonoid.factors f` is a Darboux polynomial. -/
theorem isDarbouxPoly_iff_forall_mem_factors {X : σ → _root_.MvPolynomial σ F}
    {f : _root_.MvPolynomial σ F} (hf : f ≠ 0) :
    (∃ K : _root_.MvPolynomial σ F, IsDarbouxPoly X f K) ↔
      ∀ p ∈ UniqueFactorizationMonoid.factors f,
        ∃ Kp : _root_.MvPolynomial σ F, IsDarbouxPoly X p Kp := by
  classical
  constructor
  · rintro ⟨K, hK⟩ p hp
    have hirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp
    have hdvd : p ∣ f := UniqueFactorizationMonoid.dvd_of_mem_factors hp
    exact hK.of_irreducible_dvd hf hirr hdvd
  · intro hp
    let s := (UniqueFactorizationMonoid.factors f).toFinset
    let mult : _root_.MvPolynomial σ F → ℕ := fun p ↦ (UniqueFactorizationMonoid.factors f).count p
    obtain ⟨v, hv⟩ := UniqueFactorizationMonoid.factors_pow_count_prod hf
    obtain ⟨c', hc'⟩ :=
      (_root_.MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp v.isUnit
    have hfeq : f = C c' * ∏ p ∈ s, p ^ mult p := by
      calc
        f = (∏ p ∈ s, p ^ mult p) * (v : _root_.MvPolynomial σ F) := hv.symm
        _ = (v : _root_.MvPolynomial σ F) * ∏ p ∈ s, p ^ mult p := mul_comm _ _
        _ = C c' * ∏ p ∈ s, p ^ mult p := by rw [hc'.2]
    have hc'0 : c' ≠ 0 := by
      rintro rfl
      simp only [map_zero, zero_mul] at hfeq
      exact hf hfeq
    rw [hfeq]
    refine (isDarbouxPoly_finset_prod_iff s hc'0 mult
      (fun p hp' ↦ UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toFinset.mp hp'))
      (fun p hp' ↦ Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp'))).mpr ?_
    intro p hp'
    exact hp p (Multiset.mem_toFinset.mp hp')

end FieldCharZero

end PaperLib.MvPolynomial

namespace PaperLib.Dynamics

section Witnesses

open _root_.MvPolynomial PaperLib.MvPolynomial

/-- Positive witness: the 2D harmonic oscillator vector field `(-y, x)` admits the nonconstant
polynomial first integral $x^2 + y^2$. -/
theorem exists_nontrivial_isPolyFirstIntegral_harmonic :
    ∃ (X : Fin 2 → _root_.MvPolynomial (Fin 2) ℝ) (f : _root_.MvPolynomial (Fin 2) ℝ),
      0 < f.totalDegree ∧ IsPolyFirstIntegral X f := by
  refine ⟨![-_root_.MvPolynomial.X 1, _root_.MvPolynomial.X 0],
    _root_.MvPolynomial.X 0 ^ 2 + _root_.MvPolynomial.X 1 ^ 2, ?_, ?_⟩
  · have hsingle : (Finsupp.single (1 : Fin 2) 2) ≠ Finsupp.single 0 2 := by
      intro h
      have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
      simp at this
    have hcoeff : ((_root_.MvPolynomial.X 0 ^ 2 +
        _root_.MvPolynomial.X 1 ^ 2 : _root_.MvPolynomial (Fin 2) ℝ)).coeff
        (Finsupp.single 0 2) = 1 := by
      simp [_root_.MvPolynomial.X_pow_eq_monomial, hsingle]
    have hmem : Finsupp.single (0 : Fin 2) 2 ∈
        (_root_.MvPolynomial.X 0 ^ 2 +
          _root_.MvPolynomial.X 1 ^ 2 : _root_.MvPolynomial (Fin 2) ℝ).support :=
      _root_.MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num)
    have hle := _root_.MvPolynomial.le_totalDegree hmem
    simp at hle
    omega
  · rw [isPolyFirstIntegral_iff, vectorFieldDeriv_apply, Fin.sum_univ_two]
    simp [map_add, Derivation.leibniz_pow]
    ring

/-- Positive witness: the 1D constant vector field `1` admits the nonconstant exponential factor
`exp(x / 1)` with cofactor `1`. -/
theorem exists_nontrivial_isExpFactor_constField :
    ∃ (X : Fin 1 → _root_.MvPolynomial (Fin 1) ℝ) (g h L : _root_.MvPolynomial (Fin 1) ℝ),
      IsExpFactor X g h L ∧ (∀ c : ℝ, g ≠ C c * h) := by
  refine ⟨![1], _root_.MvPolynomial.X 0, 1, 1, ?_, ?_⟩
  · rw [isExpFactor_one_iff]
    simp [vectorFieldDeriv_X]
  · intro c hc
    have hcoeff := congrArg (fun p : _root_.MvPolynomial (Fin 1) ℝ ↦
      p.coeff (Finsupp.single 0 1)) hc
    simp only [mul_one, coeff_X, coeff_C, ite_true] at hcoeff
    have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h
      have := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) h
      simp at this
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h01 h))] at hcoeff
    norm_num at hcoeff

/-- Positive witness: the 2D linear saddle vector field `(x, -y)` admits the Darboux first
integral $|x| \cdot |y|$ on $\{ (x, y) \mid x \ne 0 \land y \ne 0 \}$. -/
theorem exists_nontrivial_isPolyVectorFieldFirstIntegralOn_saddle :
    ∃ (X : Fin 2 → _root_.MvPolynomial (Fin 2) ℝ) (G : (Fin 2 → ℝ) → ℝ),
      IsPolyVectorFieldFirstIntegralOn X G
        {x | _root_.MvPolynomial.eval x (_root_.MvPolynomial.X 0) ≠ 0 ∧
          _root_.MvPolynomial.eval x (_root_.MvPolynomial.X 1) ≠ 0} ∧
        G ![1, 1] ≠ G ![2, 1] := by
  let X : Fin 2 → _root_.MvPolynomial (Fin 2) ℝ :=
    ![_root_.MvPolynomial.X 0, -_root_.MvPolynomial.X 1]
  let f : Fin 2 → _root_.MvPolynomial (Fin 2) ℝ :=
    ![_root_.MvPolynomial.X 0, _root_.MvPolynomial.X 1]
  let K : Fin 2 → _root_.MvPolynomial (Fin 2) ℝ := ![1, -1]
  let lam : Fin 2 → ℝ := ![1, 1]
  let g : Fin 0 → _root_.MvPolynomial (Fin 2) ℝ := Fin.elim0
  let h : Fin 0 → _root_.MvPolynomial (Fin 2) ℝ := Fin.elim0
  let L : Fin 0 → _root_.MvPolynomial (Fin 2) ℝ := Fin.elim0
  let mu : Fin 0 → ℝ := Fin.elim0
  have hfDarb : ∀ i : Fin 2, IsDarbouxPoly X (f i) (K i) := by
    intro i
    fin_cases i <;> simp [X, f, K]
  have hExp : ∀ j : Fin 0, PaperLib.MvPolynomial.vectorFieldDeriv X (g j) * h j -
      g j * PaperLib.MvPolynomial.vectorFieldDeriv X (h j) = L j * (h j) ^ 2 :=
    fun j ↦ j.elim0
  have hbal : ∑ i : Fin 2, C (lam i) * K i + ∑ j : Fin 0, C (mu j) * L j = 0 := by
    simp [Fin.sum_univ_two, lam, K]
  refine ⟨X, darbouxFunction f lam g h mu, ?_, ?_⟩
  · have hfi := isPolyVectorFieldFirstIntegralOn_darbouxFunction lam mu hfDarb hExp hbal
    simpa [f] using hfi
  · simp [darbouxFunction_apply, f, lam]

end Witnesses

end PaperLib.Dynamics
