module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Analysis.Complex.Exponential
public import PaperLib.Algebra.Polynomial.BivariateDerivative
public import PaperLib.NumberTheory.Transcendental.ToricZeroEstimate

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Additive-Multiplicative Derivations, Translations, and Coprimality

This module develops the Baker--Tijdeman algebraic derivation on $K[X_0, \dots, X_n]$ and on
bivariate polynomials $K[X][Y]$, its $\mathbb{G}_a \times \mathbb{G}_m^n$ translation actions,
exponential-polynomial differentiation bridges over $\mathbb{C}$ and $\mathbb{R}$, and the
key characteristic-$0$ irreducibility/coprimality invariance theorem under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `bakerDeriv`: the algebraic derivation $\partial_0 + \sum_{j=0}^{n-1} \beta_j X_{j+1}
  \partial_{j+1}$ on $K[X_0, \dots, X_n]$.
- `gaGmTranslate`: the $\mathbb{G}_a \times \mathbb{G}_m^n$ translation automorphism
  $(X_0, X_{j+1}) \mapsto (X_0 + c_0, \gamma_j X_{j+1})$ on $K[X_0, \dots, X_n]$.
- `bivarBakerDeriv`: the bivariate Baker--Tijdeman derivation
  $\sum_j (A_j' + j \beta A_j) Y^j$ on $K[X][Y]$.
- `bivarTranslate`: the bivariate $\mathbb{G}_a \times \mathbb{G}_m$ translation automorphism
  $(X, Y) \mapsto (X + c, \gamma Y)$ on $K[X][Y]$.

## Main results

- `iteratedDeriv_eval_exp_eq_eval_bakerDeriv`: exponential-polynomial differentiation bridge over
  $\mathbb{C}$ (with real counterpart `iteratedDeriv_eval_realExp_eq_eval_bakerDeriv`).
- `bakerDeriv_gaGmTranslate`: commutation of `bakerDeriv` with `gaGmTranslate`.
- `not_dvd_bivarBakerDeriv_of_irreducible`: over a characteristic-$0$ field with $\beta \ne 0$, no
  irreducible $Q \in K[X][Y]$ not associated to $Y$ divides `bivarBakerDeriv β Q`.
- `not_associated_bivarTranslate_of_natDegree_swap_pos` and
  `not_associated_bivarTranslate_of_pow_ne_one`: pairwise non-association of translates.

## References

- P. Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. Soc. Math.
  France 114 (1986), 355--383.
- R. Tijdeman, *An auxiliary result in the theory of transcendental numbers*, J. Number Theory 5
  (1973), 80--94.
- D. W. Masser, *On polynomials and exponential polynomials in several variables*, Invent. Math. 63
  (1981), 81--95.
-/

public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore

open scoped Polynomial

/-! ### Part 1: Baker--Tijdeman Derivation on $K[X_0, \dots, X_n]$ and Exponential Bridges -/

section BakerDeriv

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The additive-multiplicative Baker--Tijdeman derivation
$\partial_0 + \sum_{j=0}^{n-1} \beta_j X_{j+1} \partial_{j+1}$ on $K[X_0, \dots, X_n]$,
corresponding to differentiation of $P(z, e^{\beta_0 z}, \dots, e^{\beta_{n-1} z})$. -/
noncomputable def bakerDeriv (β : Fin n → K) :
    Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K) :=
  MvPolynomial.pderiv 0 +
    ∑ j : Fin n, (MvPolynomial.C (β j) * MvPolynomial.X j.succ) • MvPolynomial.pderiv j.succ

private lemma derivation_sum_apply {ι : Type*} (s : Finset ι)
    (D : ι → Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K))
    (P : MvPolynomial (Fin (n + 1)) K) : (∑ j ∈ s, D j) P = ∑ j ∈ s, D j P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, add_apply, ih]

/-- Explicit expansion of `bakerDeriv β` on a multivariate polynomial. -/
theorem bakerDeriv_apply (β : Fin n → K) (P : MvPolynomial (Fin (n + 1)) K) :
    bakerDeriv β P = MvPolynomial.pderiv 0 P +
      ∑ j : Fin n, MvPolynomial.C (β j) * MvPolynomial.X j.succ *
        MvPolynomial.pderiv j.succ P := by
  rw [bakerDeriv, add_apply, derivation_sum_apply]
  simp only [smul_apply, smul_eq_mul, mul_assoc]

/-- `bakerDeriv β` annihilates constant polynomials. -/
theorem bakerDeriv_C (β : Fin n → K) (a : K) :
    bakerDeriv β (MvPolynomial.C a) = 0 := by
  rw [bakerDeriv_apply]; simp

/-- `bakerDeriv β` differentiates the additive coordinate `X 0` to `1`. -/
@[simp]
theorem bakerDeriv_X_zero (β : Fin n → K) :
    bakerDeriv β (MvPolynomial.X (0 : Fin (n + 1))) = 1 := by
  simp only [bakerDeriv_apply, MvPolynomial.pderiv_X, Pi.single_eq_same]
  rw [Finset.sum_eq_zero (fun j _ ↦ ?_), add_zero]
  rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, mul_zero]

/-- `bakerDeriv β` scales the multiplicative coordinate `X j.succ` by `β j`. -/
@[simp]
theorem bakerDeriv_X_succ (β : Fin n → K) (j : Fin n) :
    bakerDeriv β (MvPolynomial.X j.succ) = MvPolynomial.C (β j) * MvPolynomial.X j.succ := by
  rw [bakerDeriv_apply]
  have h0 : MvPolynomial.pderiv (0 : Fin (n + 1))
      (MvPolynomial.X j.succ : MvPolynomial (Fin (n + 1)) K) = 0 := by
    rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
  have hsum : ∑ k : Fin n, MvPolynomial.C (β k) * MvPolynomial.X k.succ *
      MvPolynomial.pderiv k.succ (MvPolynomial.X j.succ) =
      MvPolynomial.C (β j) * MvPolynomial.X j.succ := by
    rw [Finset.sum_eq_single j]
    · simp [MvPolynomial.pderiv_X]
    · intro k _ hkj
      rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by simpa using hkj.symm), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h0, zero_add, hsum]

/-- Action of `bakerDeriv β` on a monomial. -/
theorem bakerDeriv_monomial (β : Fin n → K) (s : Fin (n + 1) →₀ ℕ) (a : K) :
    bakerDeriv β (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (s - Finsupp.single 0 1) (a * (s 0 : K)) +
        ∑ j : Fin n, MvPolynomial.monomial s (a * (s j.succ : K) * β j) := by
  rw [bakerDeriv_apply, MvPolynomial.pderiv_monomial]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.pderiv_monomial]
  by_cases hs : s j.succ = 0
  · simp [hs]
  · have hsub : Finsupp.single j.succ 1 + (s - Finsupp.single j.succ 1) = s := by
      ext i; by_cases hij : i = j.succ
      · subst hij; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hij]
    rw [mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial,
      hsub]
    congr 1; ring

private lemma support_bakerDeriv_subset (β : Fin n → K) (P : MvPolynomial (Fin (n + 1)) K) :
    ∀ m ∈ (bakerDeriv β P).support,
      ∃ s ∈ P.support, m = s ∨ m = s - Finsupp.single 0 1 := by
  classical
  intro m hm
  have hsum : bakerDeriv β P =
      ∑ s ∈ P.support, bakerDeriv β (MvPolynomial.monomial s (P.coeff s)) := by
    conv_lhs => rw [P.as_sum, map_sum]
  rw [hsum] at hm
  obtain ⟨s, hs, hms⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rw [bakerDeriv_monomial] at hms
  rcases Finset.mem_union.mp (MvPolynomial.support_add hms) with hm0 | hm1
  · exact ⟨s, hs, Or.inr (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm0))⟩
  · obtain ⟨j, _, hmj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm1)
    exact ⟨s, hs, Or.inl (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmj))⟩

/-- `bakerDeriv β` does not increase `degreeOf` in any coordinate. -/
theorem degreeOf_bakerDeriv_le (β : Fin n → K) (P : MvPolynomial (Fin (n + 1)) K)
    (i : Fin (n + 1)) : (bakerDeriv β P).degreeOf i ≤ P.degreeOf i := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  obtain ⟨s, hs, hms⟩ := support_bakerDeriv_subset β P m hm
  rcases hms with rfl | rfl
  · exact MvPolynomial.degreeOf_le_iff.mp le_rfl m hs
  · exact le_trans (by simp only [Pi.sub_apply]; omega :
      ((s - Finsupp.single (0 : Fin (n + 1)) (1 : ℕ)) : Fin (n + 1) → ℕ) i ≤ s i)
      (MvPolynomial.degreeOf_le_iff.mp le_rfl s hs)

/-- Iterates of `bakerDeriv β` do not increase `degreeOf` in any coordinate. -/
theorem degreeOf_iterate_bakerDeriv_le (β : Fin n → K) (t : ℕ)
    (P : MvPolynomial (Fin (n + 1)) K) (i : Fin (n + 1)) :
    ((bakerDeriv β)^[t] P).degreeOf i ≤ P.degreeOf i := by
  induction t generalizing P with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (bakerDeriv β P)).trans (degreeOf_bakerDeriv_le β P i)

/-- `bakerDeriv β` does not increase `totalDegree`. -/
theorem totalDegree_bakerDeriv_le (β : Fin n → K) (P : MvPolynomial (Fin (n + 1)) K) :
    (bakerDeriv β P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  obtain ⟨s, hs, rfl | rfl⟩ := support_bakerDeriv_subset β P m hm
  · exact MvPolynomial.le_totalDegree hs
  · have hsum : (s - Finsupp.single (0 : Fin (n + 1)) 1).sum (fun _ k ↦ k) ≤
        s.sum (fun _ k ↦ k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact Finset.sum_le_sum fun i _ ↦ by
        simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega
    exact hsum.trans (MvPolynomial.le_totalDegree hs)

/-- Iterates of `bakerDeriv β` do not increase `totalDegree`. -/
theorem totalDegree_iterate_bakerDeriv_le (β : Fin n → K) (t : ℕ)
    (P : MvPolynomial (Fin (n + 1)) K) :
    ((bakerDeriv β)^[t] P).totalDegree ≤ P.totalDegree := by
  induction t generalizing P with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (bakerDeriv β P)).trans (totalDegree_bakerDeriv_le β P)

end BakerDeriv

section ExpBridge

/-- Pointwise complex derivative of `z ↦ P(z, exp(β₀ z), ..., exp(βₙ₋₁ z))`. -/
theorem hasDerivAt_eval_exp_bakerDeriv {n : ℕ} (β : Fin n → ℂ)
    (P : MvPolynomial (Fin (n + 1)) ℂ) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ MvPolynomial.eval (Fin.cons w (fun j ↦ Complex.exp (β j * w))) P)
      (MvPolynomial.eval (Fin.cons z (fun j ↦ Complex.exp (β j * z))) (bakerDeriv β P)) z := by
  refine MvPolynomial.induction_on (motive := fun Q ↦ HasDerivAt
    (fun w : ℂ ↦ MvPolynomial.eval (Fin.cons w (fun j ↦ Complex.exp (β j * w))) Q)
    (MvPolynomial.eval (Fin.cons z (fun j ↦ Complex.exp (β j * z))) (bakerDeriv β Q)) z) P
    (fun a ↦ by simpa using hasDerivAt_const z a)
    (fun p q hp hq ↦ by simpa only [map_add, Derivation.map_add] using hp.fun_add hq)
    fun p i hp ↦ ?_
  have hi : HasDerivAt
      (fun w : ℂ ↦ MvPolynomial.eval (Fin.cons w (fun j ↦ Complex.exp (β j * w)))
        (MvPolynomial.X i))
      (MvPolynomial.eval (Fin.cons z (fun j ↦ Complex.exp (β j * z)))
        (bakerDeriv β (MvPolynomial.X i))) z := by
    refine Fin.cases (by simpa using (hasDerivAt_id' z)) (fun j ↦ ?_) i
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (β j * w))
        (Complex.exp (β j * z) * β j) z := by
      simpa only [Function.comp_def, mul_one] using
        HasDerivAt.comp z (Complex.hasDerivAt_exp (β j * z)) ((hasDerivAt_id' z).const_mul (β j))
    simpa only [MvPolynomial.eval_X, Fin.cons_succ, bakerDeriv_X_succ, map_mul,
      MvPolynomial.eval_C, mul_comm (Complex.exp _) (β j)] using hexp
  simpa [map_mul, Derivation.leibniz, smul_eq_mul, add_comm, mul_comm] using hp.fun_mul hi

/-- Iterated complex derivative of `z ↦ P(z, exp(β₀ z), ..., exp(βₙ₋₁ z))` equals evaluation of
`(bakerDeriv β)^[t] P`. -/
theorem iteratedDeriv_eval_exp_eq_eval_bakerDeriv {n : ℕ} (t : ℕ) (β : Fin n → ℂ)
    (P : MvPolynomial (Fin (n + 1)) ℂ) (z : ℂ) :
    iteratedDeriv t
      (fun w : ℂ ↦ MvPolynomial.eval (Fin.cons w (fun j ↦ Complex.exp (β j * w))) P) z =
      MvPolynomial.eval (Fin.cons z (fun j ↦ Complex.exp (β j * z)))
        ((bakerDeriv β)^[t] P) := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih =>
    rw [iteratedDeriv_succ']
    have hfn : deriv
        (fun w : ℂ ↦ MvPolynomial.eval (Fin.cons w (fun j ↦ Complex.exp (β j * w))) P) =
        fun w : ℂ ↦ MvPolynomial.eval (Fin.cons w (fun j ↦ Complex.exp (β j * w)))
          (bakerDeriv β P) := by
      ext w; exact (hasDerivAt_eval_exp_bakerDeriv β P w).deriv
    rw [hfn, ih (bakerDeriv β P), Function.iterate_succ_apply]

/-- Pointwise real derivative of `x ↦ P(x, exp(β₀ x), ..., exp(βₙ₋₁ x))`. -/
theorem hasDerivAt_eval_realExp_bakerDeriv {n : ℕ} (β : Fin n → ℝ)
    (P : MvPolynomial (Fin (n + 1)) ℝ) (x : ℝ) :
    HasDerivAt
      (fun w : ℝ ↦ MvPolynomial.eval (Fin.cons w (fun j ↦ Real.exp (β j * w))) P)
      (MvPolynomial.eval (Fin.cons x (fun j ↦ Real.exp (β j * x))) (bakerDeriv β P)) x := by
  refine MvPolynomial.induction_on (motive := fun Q ↦ HasDerivAt
    (fun w : ℝ ↦ MvPolynomial.eval (Fin.cons w (fun j ↦ Real.exp (β j * w))) Q)
    (MvPolynomial.eval (Fin.cons x (fun j ↦ Real.exp (β j * x))) (bakerDeriv β Q)) x) P
    (fun a ↦ by simpa using hasDerivAt_const x a)
    (fun p q hp hq ↦ by simpa only [map_add, Derivation.map_add] using hp.fun_add hq)
    fun p i hp ↦ ?_
  have hi : HasDerivAt
      (fun w : ℝ ↦ MvPolynomial.eval (Fin.cons w (fun j ↦ Real.exp (β j * w)))
        (MvPolynomial.X i))
      (MvPolynomial.eval (Fin.cons x (fun j ↦ Real.exp (β j * x)))
        (bakerDeriv β (MvPolynomial.X i))) x := by
    refine Fin.cases (by simpa using (hasDerivAt_id' x)) (fun j ↦ ?_) i
    have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (β j * w))
        (Real.exp (β j * x) * β j) x := by
      simpa only [Function.comp_def, mul_one] using
        HasDerivAt.comp x (Real.hasDerivAt_exp (β j * x)) ((hasDerivAt_id' x).const_mul (β j))
    simpa only [MvPolynomial.eval_X, Fin.cons_succ, bakerDeriv_X_succ, map_mul,
      MvPolynomial.eval_C, mul_comm (Real.exp _) (β j)] using hexp
  simpa [map_mul, Derivation.leibniz, smul_eq_mul, add_comm, mul_comm] using hp.fun_mul hi

/-- Iterated real derivative of `x ↦ P(x, exp(β₀ x), ..., exp(βₙ₋₁ x))` equals evaluation of
`(bakerDeriv β)^[t] P`. -/
theorem iteratedDeriv_eval_realExp_eq_eval_bakerDeriv {n : ℕ} (t : ℕ) (β : Fin n → ℝ)
    (P : MvPolynomial (Fin (n + 1)) ℝ) (x : ℝ) :
    iteratedDeriv t
      (fun w : ℝ ↦ MvPolynomial.eval (Fin.cons w (fun j ↦ Real.exp (β j * w))) P) x =
      MvPolynomial.eval (Fin.cons x (fun j ↦ Real.exp (β j * x)))
        ((bakerDeriv β)^[t] P) := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih =>
    rw [iteratedDeriv_succ']
    have hfn : deriv
        (fun w : ℝ ↦ MvPolynomial.eval (Fin.cons w (fun j ↦ Real.exp (β j * w))) P) =
        fun w : ℝ ↦ MvPolynomial.eval (Fin.cons w (fun j ↦ Real.exp (β j * w)))
          (bakerDeriv β P) := by
      ext w; exact (hasDerivAt_eval_realExp_bakerDeriv β P w).deriv
    rw [hfn, ih (bakerDeriv β P), Function.iterate_succ_apply]

end ExpBridge

/-! ### Part 2: $\mathbb{G}_a \times \mathbb{G}_m^n$ Translation Action -/

section GaGmTranslate

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The $\mathbb{G}_a \times \mathbb{G}_m^n$ translation automorphism of $K[X_0, \dots, X_n]$
sending $X_0 \mapsto X_0 + c_0$ and $X_{j+1} \mapsto \gamma_j X_{j+1}$. -/
noncomputable def gaGmTranslate (c₀ : K) (γ : Fin n → Kˣ) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval
      (Fin.cons (MvPolynomial.X 0 + MvPolynomial.C c₀)
        (fun j ↦ MvPolynomial.C (γ j).val * MvPolynomial.X j.succ)))
    (MvPolynomial.aeval
      (Fin.cons (MvPolynomial.X 0 + MvPolynomial.C (-c₀))
        (fun j ↦ MvPolynomial.C (γ j)⁻¹.val * MvPolynomial.X j.succ)))
    (MvPolynomial.algHom_ext fun i ↦
      Fin.cases (by simp [add_assoc])
        (fun j ↦ by simp [← mul_assoc, ← MvPolynomial.C_mul]) i)
    (MvPolynomial.algHom_ext fun i ↦
      Fin.cases (by simp [add_assoc])
        (fun j ↦ by simp [← mul_assoc, ← MvPolynomial.C_mul]) i)

/-- Unfolding formula for `gaGmTranslate`. -/
theorem gaGmTranslate_def (c₀ : K) (γ : Fin n → Kˣ) (P : MvPolynomial (Fin (n + 1)) K) :
    gaGmTranslate c₀ γ P = MvPolynomial.aeval
      (Fin.cons (MvPolynomial.X 0 + MvPolynomial.C c₀)
        (fun j ↦ MvPolynomial.C (γ j).val * MvPolynomial.X j.succ)) P := by rfl

/-- `gaGmTranslate c₀ γ` fixes constant polynomials. -/
@[simp]
theorem gaGmTranslate_C (c₀ : K) (γ : Fin n → Kˣ) (a : K) :
    gaGmTranslate c₀ γ (MvPolynomial.C a) = MvPolynomial.C a :=
  AlgEquiv.commutes (gaGmTranslate c₀ γ) a

/-- `gaGmTranslate c₀ γ` translates `X 0` by `c₀`. -/
@[simp]
theorem gaGmTranslate_X_zero (c₀ : K) (γ : Fin n → Kˣ) :
    gaGmTranslate c₀ γ (MvPolynomial.X (0 : Fin (n + 1))) =
      MvPolynomial.X 0 + MvPolynomial.C c₀ := by
  simp [gaGmTranslate_def]

/-- `gaGmTranslate c₀ γ` scales `X j.succ` by `γ j`. -/
@[simp]
theorem gaGmTranslate_X_succ (c₀ : K) (γ : Fin n → Kˣ) (j : Fin n) :
    gaGmTranslate c₀ γ (MvPolynomial.X j.succ) =
      MvPolynomial.C (γ j).val * MvPolynomial.X j.succ := by
  simp [gaGmTranslate_def]

/-- The identity element `(0, 1)` of $\mathbb{G}_a \times \mathbb{G}_m^n$ acts trivially. -/
@[simp]
theorem gaGmTranslate_zero_one :
    gaGmTranslate (0 : K) (1 : Fin n → Kˣ) = AlgEquiv.refl :=
  AlgEquiv.ext fun P ↦ AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦
    Fin.cases (by simp) (fun j ↦ by simp) i :
      (gaGmTranslate (0 : K) (1 : Fin n → Kˣ)).toAlgHom = AlgEquiv.refl.toAlgHom) P

/-- Composition of $\mathbb{G}_a \times \mathbb{G}_m^n$ translations corresponds to the group law
`(c₁ + c₂, γ₁ * γ₂)`. -/
theorem gaGmTranslate_comp (c₁ c₂ : K) (γ₁ γ₂ : Fin n → Kˣ)
    (P : MvPolynomial (Fin (n + 1)) K) :
    gaGmTranslate c₁ γ₁ (gaGmTranslate c₂ γ₂ P) =
      gaGmTranslate (c₁ + c₂) (γ₁ * γ₂) P :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ Fin.cases
    (by
      change gaGmTranslate c₁ γ₁ (gaGmTranslate c₂ γ₂ (MvPolynomial.X 0)) =
        gaGmTranslate (c₁ + c₂) (γ₁ * γ₂) (MvPolynomial.X 0)
      simp only [gaGmTranslate_X_zero, map_add, gaGmTranslate_C]
      rw [add_assoc, ← MvPolynomial.C_add, add_comm c₁ c₂])
    (fun j ↦ by
      change gaGmTranslate c₁ γ₁ (gaGmTranslate c₂ γ₂ (MvPolynomial.X j.succ)) =
        gaGmTranslate (c₁ + c₂) (γ₁ * γ₂) (MvPolynomial.X j.succ)
      simp only [gaGmTranslate_X_succ, map_mul, gaGmTranslate_C, Pi.mul_apply, Units.val_mul]
      rw [← mul_assoc, mul_comm (MvPolynomial.C (γ₂ j).val)])
    i : (gaGmTranslate c₁ γ₁).toAlgHom.comp (gaGmTranslate c₂ γ₂).toAlgHom =
      (gaGmTranslate (c₁ + c₂) (γ₁ * γ₂)).toAlgHom) P

/-- The inverse of `gaGmTranslate c₀ γ` is `gaGmTranslate (-c₀) γ⁻¹`. -/
@[simp]
theorem gaGmTranslate_symm (c₀ : K) (γ : Fin n → Kˣ) :
    (gaGmTranslate c₀ γ).symm = gaGmTranslate (-c₀) γ⁻¹ :=
  AlgEquiv.ext fun P ↦ AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦
    Fin.cases (by simp [gaGmTranslate]) (fun j ↦ by simp [gaGmTranslate]) i :
      (gaGmTranslate c₀ γ).symm.toAlgHom = (gaGmTranslate (-c₀) γ⁻¹).toAlgHom) P

/-- Evaluating `gaGmTranslate c₀ γ P` at `x` shifts `x 0` by `c₀` and scales `x j.succ` by
`γ j`. -/
theorem eval_gaGmTranslate (c₀ : K) (γ : Fin n → Kˣ) (x : Fin (n + 1) → K)
    (P : MvPolynomial (Fin (n + 1)) K) :
    MvPolynomial.eval x (gaGmTranslate c₀ γ P) =
      MvPolynomial.eval (Fin.cons (x 0 + c₀) (fun j ↦ (γ j).val * x j.succ)) P :=
  RingHom.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ by simp [gaGmTranslate_def])
    (fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i) :
      (MvPolynomial.eval x).comp (gaGmTranslate c₀ γ).toRingHom = _) P

/-- Restricting `gaGmTranslate` to `c₀ = 0` recovers `MvPolynomial.torusTranslate`. -/
theorem gaGmTranslate_zero_eq_torusTranslate (γ : Fin n → Kˣ) :
    gaGmTranslate (0 : K) γ = MvPolynomial.torusTranslate γ :=
  AlgEquiv.ext fun P ↦ by
    rw [gaGmTranslate_def, MvPolynomial.torusTranslate_def]
    congr 2; ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma degreeOf_gaGmTranslate_monomial_le (c₀ : K) (γ : Fin n → Kˣ)
    (s : Fin (n + 1) →₀ ℕ) (a : K) (i : Fin (n + 1)) :
    (gaGmTranslate c₀ γ (MvPolynomial.monomial s a)).degreeOf i ≤ s i := by
  classical
  rcases subsingleton_or_nontrivial K with _ | _
  · simp [Subsingleton.elim (gaGmTranslate c₀ γ (MvPolynomial.monomial s a)) 0]
  have hX (k : Fin (n + 1)) :
      (gaGmTranslate c₀ γ (MvPolynomial.X k)).degreeOf i ≤ if k = i then 1 else 0 := by
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [gaGmTranslate_X_zero]
      refine (MvPolynomial.degreeOf_add_le i _ _).trans
        (max_le ?_ (by simp [MvPolynomial.degreeOf_C]))
      rw [MvPolynomial.degreeOf_X]; by_cases h : i = 0 <;> simp [h, eq_comm]
    · rw [gaGmTranslate_X_succ]
      refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X]
      by_cases h : i = j.succ <;> simp [h, eq_comm]
  rw [MvPolynomial.monomial_eq, map_mul, gaGmTranslate_C, map_finsuppProd]
  refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add, Finsupp.prod]
  have hprod : (∏ k ∈ s.support, gaGmTranslate c₀ γ (MvPolynomial.X k ^ s k)).degreeOf i ≤
      ∑ k ∈ s.support, s k * (if k = i then 1 else 0) := by
    induction s.support using Finset.induction with
    | empty => simp
    | @insert k t hkt ih =>
      rw [Finset.prod_insert hkt, Finset.sum_insert hkt, map_pow]
      refine (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add ?_ ih)
      exact (MvPolynomial.degreeOf_pow_le i _ _).trans (Nat.mul_le_mul_left _ (hX k))
  refine hprod.trans ?_
  by_cases hi : i ∈ s.support
  · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (fun h ↦ absurd hi h)]; simp
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      have : k ≠ i := fun hki ↦ hi (hki ▸ hk)
      simp [this]]
    exact Nat.zero_le _

private lemma degreeOf_gaGmTranslate_le (c₀ : K) (γ : Fin n → Kˣ)
    (P : MvPolynomial (Fin (n + 1)) K) (i : Fin (n + 1)) :
    (gaGmTranslate c₀ γ P).degreeOf i ≤ P.degreeOf i := by
  have hsum : gaGmTranslate c₀ γ P =
      ∑ s ∈ P.support, gaGmTranslate c₀ γ (MvPolynomial.monomial s (P.coeff s)) := by
    conv_lhs => rw [P.as_sum, map_sum]
  rw [hsum]
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  exact (degreeOf_gaGmTranslate_monomial_le c₀ γ s (P.coeff s) i).trans
    (MvPolynomial.degreeOf_le_iff.mp le_rfl s hs)

/-- `gaGmTranslate c₀ γ` preserves `degreeOf` in every coordinate. -/
@[simp]
theorem degreeOf_gaGmTranslate (c₀ : K) (γ : Fin n → Kˣ)
    (P : MvPolynomial (Fin (n + 1)) K) (i : Fin (n + 1)) :
    (gaGmTranslate c₀ γ P).degreeOf i = P.degreeOf i := by
  refine le_antisymm (degreeOf_gaGmTranslate_le c₀ γ P i) ?_
  have h := degreeOf_gaGmTranslate_le (-c₀) γ⁻¹ (gaGmTranslate c₀ γ P) i
  rwa [← gaGmTranslate_symm, AlgEquiv.symm_apply_apply] at h

/-- `bakerDeriv β` commutes with `gaGmTranslate c₀ γ`. -/
theorem bakerDeriv_gaGmTranslate (β : Fin n → K) (c₀ : K) (γ : Fin n → Kˣ)
    (P : MvPolynomial (Fin (n + 1)) K) :
    bakerDeriv β (gaGmTranslate c₀ γ P) = gaGmTranslate c₀ γ (bakerDeriv β P) := by
  refine MvPolynomial.induction_on (motive := fun Q ↦
    bakerDeriv β (gaGmTranslate c₀ γ Q) = gaGmTranslate c₀ γ (bakerDeriv β Q)) P
    (fun a ↦ by simp) (fun p q hp hq ↦ by simp only [map_add, hp, hq])
    fun p i hp ↦ ?_
  have hi : bakerDeriv β (gaGmTranslate c₀ γ (MvPolynomial.X i)) =
      gaGmTranslate c₀ γ (bakerDeriv β (MvPolynomial.X i)) := by
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    simp only [gaGmTranslate_X_succ, bakerDeriv_X_succ, map_mul, gaGmTranslate_C]
    rw [Derivation.leibniz, bakerDeriv_C, smul_zero, add_zero, smul_eq_mul, bakerDeriv_X_succ]
    ring
  simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, hp, hi]

/-- Iterates of `bakerDeriv β` commute with `gaGmTranslate c₀ γ`. -/
theorem iterate_bakerDeriv_gaGmTranslate (t : ℕ) (β : Fin n → K) (c₀ : K) (γ : Fin n → Kˣ)
    (P : MvPolynomial (Fin (n + 1)) K) :
    (bakerDeriv β)^[t] (gaGmTranslate c₀ γ P) = gaGmTranslate c₀ γ ((bakerDeriv β)^[t] P) := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, bakerDeriv_gaGmTranslate, ih]

end GaGmTranslate

/-! ### Part 3: Bivariate $K[X][Y]$ Derivation, Translation, and Coprimality -/

section Bivariate

variable {K : Type*} [CommRing K]

/-- The bivariate Baker--Tijdeman derivation on $K[X][Y]$, acting on $\sum_j A_j(X) Y^j$ by
$\sum_j (A_j'(X) + j \beta A_j(X)) Y^j$. Here `Polynomial.X` denotes the outer indeterminate
$Y$. -/
noncomputable def bivarBakerDeriv (β : K) :
    Derivation K (Polynomial K[X]) (Polynomial K[X]) where
  toLinearMap := Polynomial.Bivariate.derivX.toLinearMap +
    (Polynomial.C (Polynomial.C β) * Polynomial.X) •
      ((Polynomial.derivative (R := K[X])).restrictScalars K)
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change Polynomial.Bivariate.derivX (a * b) +
      (Polynomial.C (Polynomial.C β) * Polynomial.X) * Polynomial.derivative (a * b) =
      a * (Polynomial.Bivariate.derivX b +
        (Polynomial.C (Polynomial.C β) * Polynomial.X) * Polynomial.derivative b) +
      b * (Polynomial.Bivariate.derivX a +
        (Polynomial.C (Polynomial.C β) * Polynomial.X) * Polynomial.derivative a)
    rw [Derivation.leibniz, Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul]
    ring

private lemma derivX_coeff (P : Polynomial K[X]) (j : ℕ) :
    (Polynomial.Bivariate.derivX P).coeff j = (P.coeff j).derivative := by
  refine Polynomial.induction_on' P (fun p q hp hq ↦ by simp [hp, hq]) fun m a ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Derivation.leibniz]
  have hpow : Polynomial.Bivariate.derivX ((Polynomial.X : Polynomial K[X]) ^ m) = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, Polynomial.Bivariate.derivX_X, ih, smul_zero, zero_add,
        smul_zero]
  rw [hpow, smul_zero, zero_add, smul_eq_mul, Polynomial.Bivariate.derivX_C, mul_comm,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j = m <;> simp [hj]

/-- Coefficient formula for `bivarBakerDeriv β` in $K[X][Y]$. -/
theorem coeff_bivarBakerDeriv (β : K) (P : Polynomial K[X]) (j : ℕ) :
    (bivarBakerDeriv β P).coeff j =
      (P.coeff j).derivative + Polynomial.C ((j : K) * β) * P.coeff j := by
  change (Polynomial.Bivariate.derivX P +
    (Polynomial.C (Polynomial.C β) * Polynomial.X) * Polynomial.derivative P).coeff j = _
  rw [Polynomial.coeff_add, derivX_coeff]
  congr 1
  rw [mul_assoc, Polynomial.coeff_C_mul]
  cases j with
  | zero => simp
  | succ j =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one]
    rw [Polynomial.C_eq_natCast]
    ring

/-- `bivarBakerDeriv β` does not increase the $Y$-degree of $P \in K[X][Y]$. -/
theorem bivarBakerDeriv_natDegree_le (β : K) (P : Polynomial K[X]) :
    (bivarBakerDeriv β P).natDegree ≤ P.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [coeff_bivarBakerDeriv, Polynomial.coeff_eq_zero_of_natDegree_lt hj,
      Polynomial.derivative_zero, zero_add, mul_zero]

/-- `bivarBakerDeriv β` does not increase the $X$-degree of any $Y$-coefficient. -/
theorem natDegree_coeff_bivarBakerDeriv_le (β : K) (P : Polynomial K[X]) (j : ℕ) :
    ((bivarBakerDeriv β P).coeff j).natDegree ≤ (P.coeff j).natDegree := by
  rw [coeff_bivarBakerDeriv]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · by_cases h0 : (P.coeff j).natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C,
      Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · exact (Polynomial.natDegree_derivative_lt h0).le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans le_rfl

/-- Iterates of `bivarBakerDeriv β` preserve upper bounds on the $Y$-degree. -/
theorem iterate_bivarBakerDeriv_natDegree_le (β : K) (t : ℕ) (P : Polynomial K[X]) :
    ((bivarBakerDeriv β)^[t] P).natDegree ≤ P.natDegree := by
  induction t generalizing P with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (bivarBakerDeriv β P)).trans (bivarBakerDeriv_natDegree_le β P)

/-- Iterates of `bivarBakerDeriv β` preserve upper bounds on the $X$-degree of every
$Y$-coefficient. -/
theorem natDegree_coeff_iterate_bivarBakerDeriv_le (β : K) (t : ℕ) (P : Polynomial K[X])
    (j : ℕ) : (((bivarBakerDeriv β)^[t] P).coeff j).natDegree ≤ (P.coeff j).natDegree := by
  induction t generalizing P with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (bivarBakerDeriv β P)).trans (natDegree_coeff_bivarBakerDeriv_le β P j)

private noncomputable def bivarTranslateHom (c : K) (γ : Kˣ) :
    Polynomial K[X] →ₐ[K] Polynomial K[X] where
  toRingHom := Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C c)))
    (Polynomial.C (Polynomial.C γ.val) * Polynomial.X)
  commutes' r := by
    change Polynomial.eval₂RingHom _ _ (Polynomial.C (Polynomial.C r)) =
      Polynomial.C (Polynomial.C r)
    simp

private lemma bivarTranslateHom_comp (c₁ c₂ : K) (γ₁ γ₂ : Kˣ) (P : Polynomial K[X]) :
    bivarTranslateHom c₁ γ₁ (bivarTranslateHom c₂ γ₂ P) =
      bivarTranslateHom (c₁ + c₂) (γ₁ * γ₂) P := by
  refine Polynomial.induction_on' P (fun p q hp hq ↦ by
    rw [map_add, map_add, map_add, hp, hq]) fun m a ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
  have hC : bivarTranslateHom c₁ γ₁ (bivarTranslateHom c₂ γ₂ (Polynomial.C a)) =
      bivarTranslateHom (c₁ + c₂) (γ₁ * γ₂) (Polynomial.C a) := by
    simp only [bivarTranslateHom, AlgHom.coe_mk, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, RingHom.comp_apply]
    congr 1
    change (a.comp (Polynomial.X + Polynomial.C c₂)).comp (Polynomial.X + Polynomial.C c₁) =
      a.comp (Polynomial.X + Polynomial.C (c₁ + c₂))
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      add_assoc, ← Polynomial.C_add, add_comm c₁ c₂]
  have hX : bivarTranslateHom c₁ γ₁ (bivarTranslateHom c₂ γ₂ Polynomial.X) =
      bivarTranslateHom (c₁ + c₂) (γ₁ * γ₂) Polynomial.X := by
    simp only [bivarTranslateHom, AlgHom.coe_mk, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, map_mul, Polynomial.eval₂_C, RingHom.comp_apply]
    rw [← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, Units.val_mul, mul_comm γ₂.val γ₁.val]
  rw [hC, hX]

private lemma bivarTranslateHom_zero_one (P : Polynomial K[X]) :
    bivarTranslateHom (0 : K) (1 : Kˣ) P = P := by
  refine Polynomial.induction_on' P (fun p q hp hq ↦ by rw [map_add, hp, hq]) fun m a ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; simp [bivarTranslateHom]

/-- The bivariate $\mathbb{G}_a \times \mathbb{G}_m$ translation automorphism of $K[X][Y]$
sending $(X, Y) \mapsto (X + c, \gamma Y)$. -/
noncomputable def bivarTranslate (c : K) (γ : Kˣ) : Polynomial K[X] ≃ₐ[K] Polynomial K[X] :=
  AlgEquiv.ofAlgHom (bivarTranslateHom c γ) (bivarTranslateHom (-c) γ⁻¹)
    (AlgHom.ext fun P ↦ by
      change bivarTranslateHom c γ (bivarTranslateHom (-c) γ⁻¹ P) = P
      rw [bivarTranslateHom_comp, add_neg_cancel, mul_inv_cancel, bivarTranslateHom_zero_one])
    (AlgHom.ext fun P ↦ by
      change bivarTranslateHom (-c) γ⁻¹ (bivarTranslateHom c γ P) = P
      rw [bivarTranslateHom_comp, neg_add_cancel, inv_mul_cancel, bivarTranslateHom_zero_one])

/-- `bivarTranslate c γ (Polynomial.C a)` evaluates to `Polynomial.C (a.comp (X + C c))`. -/
@[simp]
theorem bivarTranslate_C (c : K) (γ : Kˣ) (a : K[X]) :
    bivarTranslate c γ (Polynomial.C a) =
      Polynomial.C (a.comp (Polynomial.X + Polynomial.C c)) := by
  change bivarTranslateHom c γ (Polynomial.C a) = _
  simp [bivarTranslateHom]; rfl

/-- `bivarTranslate c γ Polynomial.X` scales `Y` by `γ`. -/
@[simp]
theorem bivarTranslate_X (c : K) (γ : Kˣ) :
    bivarTranslate c γ Polynomial.X = Polynomial.C (Polynomial.C γ.val) * Polynomial.X := by
  change bivarTranslateHom c γ Polynomial.X = _
  simp [bivarTranslateHom]

/-- Coefficient formula for `bivarTranslate c γ` in $K[X][Y]$. -/
theorem coeff_bivarTranslate (c : K) (γ : Kˣ) (P : Polynomial K[X]) (j : ℕ) :
    (bivarTranslate c γ P).coeff j =
      Polynomial.C (γ.val ^ j) * (P.coeff j).comp (Polynomial.X + Polynomial.C c) := by
  refine Polynomial.induction_on' P (fun p q hp hq ↦ by
    simp [map_add, Polynomial.add_comp, mul_add, hp, hq]) fun m a ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, bivarTranslate_C, bivarTranslate_X,
    mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j = m <;> simp [hj, mul_comm]

/-- Evaluating `bivarTranslate c γ P` at `(x, y)` shifts `x` by `c` and scales `y` by `γ`. -/
theorem evalEval_bivarTranslate (c : K) (γ : Kˣ) (x y : K) (P : Polynomial K[X]) :
    (bivarTranslate c γ P).evalEval x y = P.evalEval (x + c) (γ.val * y) := by
  refine Polynomial.induction_on' P (fun p q hp hq ↦ by simp [map_add, hp, hq]) fun m a ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, bivarTranslate_C, bivarTranslate_X]
  rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.evalEval_pow,
    Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C, Polynomial.evalEval_X,
    Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
    Polynomial.evalEval_X]

/-- The identity translation `(0, 1)` acts trivially on $K[X][Y]$. -/
@[simp]
theorem bivarTranslate_zero_one : bivarTranslate (0 : K) (1 : Kˣ) = AlgEquiv.refl :=
  AlgEquiv.ext fun P ↦ bivarTranslateHom_zero_one P

/-- Composition of `bivarTranslate` satisfies the group law on
$\mathbb{G}_a \times \mathbb{G}_m$. -/
theorem bivarTranslate_comp (c₁ c₂ : K) (γ₁ γ₂ : Kˣ) (P : Polynomial K[X]) :
    bivarTranslate c₁ γ₁ (bivarTranslate c₂ γ₂ P) = bivarTranslate (c₁ + c₂) (γ₁ * γ₂) P :=
  bivarTranslateHom_comp c₁ c₂ γ₁ γ₂ P

/-- The inverse of `bivarTranslate c γ` is `bivarTranslate (-c) γ⁻¹`. -/
@[simp]
theorem bivarTranslate_symm (c : K) (γ : Kˣ) :
    (bivarTranslate c γ).symm = bivarTranslate (-c) γ⁻¹ := by ext P; rfl

/-- `bivarBakerDeriv β` commutes with `bivarTranslate c γ`. -/
theorem bivarBakerDeriv_bivarTranslate (β c : K) (γ : Kˣ) (P : Polynomial K[X]) :
    bivarBakerDeriv β (bivarTranslate c γ P) = bivarTranslate c γ (bivarBakerDeriv β P) := by
  ext j
  rw [coeff_bivarBakerDeriv, coeff_bivarTranslate, coeff_bivarTranslate, coeff_bivarBakerDeriv,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, one_mul, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.C_comp]
  ring

/-- Iterates of `bivarBakerDeriv β` commute with `bivarTranslate c γ`. -/
theorem iterate_bivarBakerDeriv_bivarTranslate (t : ℕ) (β c : K) (γ : Kˣ) (P : Polynomial K[X]) :
    (bivarBakerDeriv β)^[t] (bivarTranslate c γ P) =
      bivarTranslate c γ ((bivarBakerDeriv β)^[t] P) := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, bivarBakerDeriv_bivarTranslate,
      ih]

end Bivariate

section Coprimality

variable {K : Type*} [Field K]

/-- Coefficient symmetry for `Polynomial.Bivariate.swap`. -/
theorem coeff_swap_coeff (P : Polynomial K[X]) (i j : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  refine Polynomial.induction_on' P (fun _ _ h1 h2 ↦ by simp [h1, h2]) fun m a ↦ ?_
  rw [Polynomial.Bivariate.swap_monomial, Polynomial.coeff_mul_C, Polynomial.coeff_map,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
  by_cases hjm : j = m <;> simp [hjm]

/-- Characterization of `(Polynomial.Bivariate.swap P).natDegree ≤ k` via `Y`-coefficients. -/
theorem swap_natDegree_le_iff (P : Polynomial K[X]) (k : ℕ) :
    (Polynomial.Bivariate.swap P).natDegree ≤ k ↔ ∀ j, (P.coeff j).natDegree ≤ k :=
  ⟨fun h j ↦ Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      rw [← coeff_swap_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hi)]
      simp,
   fun h ↦ Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      ext j; rw [coeff_swap_coeff, Polynomial.coeff_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h j) hi)⟩

private lemma coeff_zero_ne_zero_of_irreducible_not_dvd_X {Q : Polynomial K[X]}
    (hQ : Irreducible Q) (hQY : ¬ Q ∣ Polynomial.X) : Q.coeff 0 ≠ 0 := by
  intro h0
  rcases Polynomial.X_dvd_iff.mpr h0 with ⟨V, hV⟩
  rcases hQ.isUnit_or_isUnit hV with hXu | hVu
  · exact (Polynomial.not_isUnit_X (R := K[X])) hXu
  · obtain ⟨u, hu⟩ := hVu
    exact hQY ⟨↑(u⁻¹ : (Polynomial K[X])ˣ), by
      have hQu : Q = Polynomial.X * (u : Polynomial K[X]) := by rw [hV, hu]
      calc Polynomial.X = Polynomial.X * ((u : Polynomial K[X]) * ↑(u⁻¹ : (Polynomial K[X])ˣ)) := by
            rw [Units.mul_inv, mul_one]
        _ = (Polynomial.X * (u : Polynomial K[X])) * ↑(u⁻¹ : (Polynomial K[X])ˣ) :=
            (mul_assoc _ _ _).symm
        _ = Q * ↑(u⁻¹ : (Polynomial K[X])ˣ) := by rw [← hQu]⟩

/-- If $p' = c p$ for a nonzero univariate polynomial $p$, then $c = 0$. -/
theorem derivative_eq_C_mul_self_imp {p : K[X]} (hp : p ≠ 0) {c : K}
    (h : p.derivative = Polynomial.C c * p) : c = 0 := by
  by_contra hc
  have hdeg : (Polynomial.C c * p).natDegree = p.natDegree := Polynomial.natDegree_C_mul hc
  by_cases hp0 : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C] at h
    have hmul : Polynomial.C c * Polynomial.C (p.coeff 0) ≠ 0 := by
      rw [← Polynomial.eq_C_of_natDegree_eq_zero hp0]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hp
    exact hmul h.symm
  · have hlt := Polynomial.natDegree_derivative_lt hp0; rw [h, hdeg] at hlt; exact lt_irrefl _ hlt

variable [CharZero K]

/-- **Key invariance/coprimality theorem**: over a field of characteristic $0$ with $\beta \ne 0$,
no irreducible polynomial $Q \in K[X][Y]$ not associated to $Y$ divides `bivarBakerDeriv β Q`. -/
theorem not_dvd_bivarBakerDeriv_of_irreducible {β : K} (hβ : β ≠ 0) {Q : Polynomial K[X]}
    (hQ : Irreducible Q) (hQY : ¬ Q ∣ Polynomial.X) :
    ¬ Q ∣ bivarBakerDeriv β Q := by
  intro ⟨U, hU⟩
  by_cases hQd : Q.natDegree = 0
  · obtain ⟨q, hq_eq⟩ : ∃ q : K[X], Q = Polynomial.C q :=
      ⟨Q.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hQd⟩
    have hq_irr : Irreducible q := by
      refine ⟨fun hu ↦ hQ.not_isUnit (hq_eq ▸ hu.map Polynomial.C), fun a b hab ↦ ?_⟩
      rcases hQ.isUnit_or_isUnit (by rw [hq_eq, hab, Polynomial.C_mul]) with ha | hb
      · exact Or.inl (Polynomial.isUnit_C.mp ha)
      · exact Or.inr (Polynomial.isUnit_C.mp hb)
    have hq_deg : q.natDegree ≠ 0 := fun hd ↦ hq_irr.not_isUnit (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
      exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ fun h0 ↦ hq_irr.ne_zero
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, Polynomial.C_0])))
    have hdvd : q ∣ q.derivative := ⟨U.coeff 0, by
      have h0 := congrArg (fun P : Polynomial K[X] ↦ P.coeff 0) hU
      rw [coeff_bivarBakerDeriv, hq_eq] at h0; simpa using h0⟩
    have hder0 : q.derivative ≠ 0 := fun h0 ↦ hq_deg (Polynomial.derivative_eq_zero.mp h0)
    have := Polynomial.natDegree_le_of_dvd hdvd hder0
    have := Polynomial.natDegree_derivative_lt hq_deg
    omega
  · have hQ0 : Q.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_not_dvd_X hQ hQY
    have hUdeg : U.natDegree = 0 := by
      by_cases hU0 : U = 0
      · simp [hU0]
      · have hle := bivarBakerDeriv_natDegree_le β Q
        rw [hU, Polynomial.natDegree_mul hQ.ne_zero hU0] at hle; omega
    obtain ⟨u, hu⟩ : ∃ u : K[X], U = Polynomial.C u :=
      ⟨U.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hUdeg⟩
    set d := Q.natDegree
    have hQd_ne : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ.ne_zero
    have hdb_ne : ((d : K) * β) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hQd) hβ
    have hlhs_deg : ((bivarBakerDeriv β Q).coeff d).natDegree = (Q.coeff d).natDegree ∧
        (bivarBakerDeriv β Q).coeff d ≠ 0 := by
      rw [coeff_bivarBakerDeriv]
      by_cases hqcd : (Q.coeff d).natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hqcd, Polynomial.derivative_C, zero_add]
        refine ⟨by rw [Polynomial.natDegree_C_mul hdb_ne],
          mul_ne_zero (Polynomial.C_ne_zero.mpr hdb_ne)
            (by rwa [← Polynomial.eq_C_of_natDegree_eq_zero hqcd])⟩
      · have hlt : (Q.coeff d).derivative.natDegree <
            (Polynomial.C ((d : K) * β) * Q.coeff d).natDegree := by
          rw [Polynomial.natDegree_C_mul hdb_ne]; exact Polynomial.natDegree_derivative_lt hqcd
        refine ⟨by rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
            Polynomial.natDegree_C_mul hdb_ne], fun h0 ↦ ?_⟩
        have h1 : (Polynomial.C ((d : K) * β) * Q.coeff d).natDegree = 0 := by
          have := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
          rw [h0, Polynomial.natDegree_zero] at this; exact this.symm
        rw [Polynomial.natDegree_C_mul hdb_ne] at h1; exact hqcd h1
    have hu_ne : u ≠ 0 := fun h0 ↦ hlhs_deg.2 (by
      have hd_coeff := congrArg (fun P : Polynomial K[X] ↦ P.coeff d) hU
      rwa [hu, h0, Polynomial.C_0, mul_zero, Polynomial.coeff_zero] at hd_coeff)
    have hu_deg : u.natDegree = 0 := by
      have hd_coeff := congrArg (fun P : Polynomial K[X] ↦ P.coeff d) hU
      rw [hu, Polynomial.coeff_mul_C] at hd_coeff
      have hmul := congrArg Polynomial.natDegree hd_coeff
      rw [hlhs_deg.1, Polynomial.natDegree_mul hQd_ne hu_ne] at hmul; omega
    obtain ⟨c, hc⟩ : ∃ c : K, u = Polynomial.C c :=
      ⟨u.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hu_deg⟩
    have hcoeff (j : ℕ) : (Q.coeff j).derivative = Polynomial.C (c - (j : K) * β) * Q.coeff j := by
      have hj := congrArg (fun P : Polynomial K[X] ↦ P.coeff j) hU
      rw [coeff_bivarBakerDeriv, hu, hc, Polynomial.coeff_mul_C, mul_comm (Q.coeff j)] at hj
      rw [Polynomial.C_sub, sub_mul]; exact eq_sub_of_add_eq hj
    have hc0 : c = 0 := derivative_eq_C_mul_self_imp hQ0 (by simpa using hcoeff 0)
    have hd_contra := hcoeff d
    rw [hc0, zero_sub] at hd_contra
    exact hdb_ne (neg_eq_zero.mp (derivative_eq_C_mul_self_imp hQd_ne hd_contra))

/-- Coprimality corollary of `not_dvd_bivarBakerDeriv_of_irreducible`. -/
theorem isRelPrime_bivarBakerDeriv_of_irreducible {β : K} (hβ : β ≠ 0) {Q : Polynomial K[X]}
    (hQ : Irreducible Q) (hQY : ¬ Q ∣ Polynomial.X) :
    IsRelPrime Q (bivarBakerDeriv β Q) :=
  hQ.isRelPrime_iff_not_dvd.mpr (not_dvd_bivarBakerDeriv_of_irreducible hβ hQ hQY)

omit [CharZero K] in
private lemma coeff_pred_comp_X_add_C (p : K[X]) (hp : 1 ≤ p.natDegree) (a : K) :
    (p.comp (Polynomial.X + Polynomial.C a)).coeff (p.natDegree - 1) =
      (p.natDegree : K) * p.leadingCoeff * a + p.coeff (p.natDegree - 1) := by
  set m := p.natDegree
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp]
  change Polynomial.lcoeff K (m - 1)
    (∑ k ∈ Finset.range (m + 1), Polynomial.C (p.coeff k) * (Polynomial.X + Polynomial.C a) ^ k) =
    (m : K) * p.leadingCoeff * a + p.coeff (m - 1)
  rw [map_sum (Polynomial.lcoeff K (m - 1))]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  have h1 : m - 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have h2 : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hne : m - 1 ≠ m := by omega
  rw [← Finset.add_sum_erase _ _ h1,
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, h2⟩)]
  have h0 : ∑ k ∈ (Finset.range (m + 1) |>.erase (m - 1) |>.erase m),
      p.coeff k * (a ^ (k - (m - 1)) * (k.choose (m - 1) : K)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk1 : k ≠ m := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ m - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hmem := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
  have hchoose : m.choose (m - 1) = m := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hm', Nat.succ_sub_one, Nat.choose_succ_self_right]
  rw [h0, add_zero, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
    show m - (m - 1) = 1 by omega, pow_one, hchoose, Polynomial.leadingCoeff, add_comm]
  ring

/-- If $Q \in K[X][Y]$ has positive $X$-degree in characteristic $0$, then all translates
`bivarTranslate r (γ ^ r) Q` ($r \in \mathbb{N}$) are pairwise non-associated, regardless of
whether $\gamma$ is a root of unity. -/
theorem not_associated_bivarTranslate_of_natDegree_swap_pos {γ : Kˣ} {Q : Polynomial K[X]}
    (hQx : 1 ≤ (Polynomial.Bivariate.swap Q).natDegree) {r s : ℕ} (hrs : r ≠ s) :
    ¬ Associated (bivarTranslate (r : K) (γ ^ r) Q) (bivarTranslate (s : K) (γ ^ s) Q) := by
  intro ⟨u, hu⟩
  obtain ⟨c_poly, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨c, _, hc_eq2⟩ := Polynomial.isUnit_iff.mp hc_unit
  have hu_eq : (u : Polynomial K[X]) = Polynomial.C (Polynomial.C c) := by rw [← hc_eq, ← hc_eq2]
  have hex : ∃ j, 1 ≤ (Q.coeff j).natDegree := by
    by_contra hnone; push Not at hnone
    have hle : (Polynomial.Bivariate.swap Q).natDegree ≤ 0 :=
      (swap_natDegree_le_iff Q 0).mpr fun j ↦ Nat.le_of_eq (Nat.lt_one_iff.mp (hnone j))
    omega
  obtain ⟨j, hj⟩ := hex
  have hcj' : (bivarTranslate (s : K) (γ ^ s) Q).coeff j =
      Polynomial.C c * (bivarTranslate (r : K) (γ ^ r) Q).coeff j := by
    calc (bivarTranslate (s : K) (γ ^ s) Q).coeff j
        = (bivarTranslate (r : K) (γ ^ r) Q * ↑u).coeff j := by rw [hu]
      _ = Polynomial.C c * (bivarTranslate (r : K) (γ ^ r) Q).coeff j := by
          rw [hu_eq, Polynomial.coeff_mul_C, mul_comm]
  rw [coeff_bivarTranslate, coeff_bivarTranslate] at hcj'
  set p := Q.coeff j; set m := p.natDegree
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    change 1 ≤ p.natDegree at hj; rw [h0, Polynomial.natDegree_zero] at hj; omega
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  have hcomp_lc (a : K) : (p.comp (Polynomial.X + Polynomial.C a)).coeff m = p.leadingCoeff := by
    have hdeg : (p.comp (Polynomial.X + Polynomial.C a)).natDegree = m := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    rw [← hdeg, Polynomial.coeff_natDegree,
      Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  have hc_scal : ((γ : K) ^ (s * j)) = c * ((γ : K) ^ (r * j)) := by
    have hm_coeff := congrArg (fun f : K[X] ↦ f.coeff m) hcj'
    simp only [Units.val_pow_eq_pow_val, ← pow_mul, Polynomial.coeff_C_mul, hcomp_lc] at hm_coeff
    exact mul_right_cancel₀ hlc (by simpa [mul_assoc] using hm_coeff)
  have hcomp_eq : p.comp (Polynomial.X + Polynomial.C (s : K)) =
      p.comp (Polynomial.X + Polynomial.C (r : K)) := by
    have h1 : Polynomial.C ((γ : K) ^ (s * j)) * p.comp (Polynomial.X + Polynomial.C (s : K)) =
        Polynomial.C ((γ : K) ^ (s * j)) * p.comp (Polynomial.X + Polynomial.C (r : K)) := by
      simpa only [Units.val_pow_eq_pow_val, ← pow_mul, ← mul_assoc, ← Polynomial.C_mul, ← hc_scal]
        using hcj'
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero _ γ.ne_zero)) h1
  have hpred := congrArg (fun f : K[X] ↦ f.coeff (m - 1)) hcomp_eq
  rw [coeff_pred_comp_X_add_C p hj (s : K), coeff_pred_comp_X_add_C p hj (r : K)] at hpred
  have hm_ne : (p.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hrs (Nat.cast_injective (mul_left_cancel₀ (mul_ne_zero hm_ne hlc)
    (add_right_cancel hpred))).symm

omit [CharZero K] in
/-- Bounded-exponent pairwise non-association of `bivarTranslate (r : K) (γ ^ r) Q`: if `Q` is
irreducible with `¬ Q ∣ Y`, `1 ≤ Q.natDegree`, and `(γ : K) ^ k ≠ 1` for
`1 ≤ k ≤ (S - 1) * Q.natDegree`, then `bivarTranslate r (γ ^ r) Q` (`r < S`) are pairwise
non-associated. -/
theorem not_associated_bivarTranslate_of_pow_ne_one {γ : Kˣ} {S : ℕ} {Q : Polynomial K[X]}
    (hQ : Irreducible Q) (hQY : ¬ Q ∣ Polynomial.X) (hQy : 1 ≤ Q.natDegree)
    (hγ : ∀ k : ℕ, 1 ≤ k → k ≤ (S - 1) * Q.natDegree → (γ : K) ^ k ≠ 1)
    {r s : ℕ} (hr : r < S) (hs : s < S) (hrs : r ≠ s) :
    ¬ Associated (bivarTranslate (r : K) (γ ^ r) Q) (bivarTranslate (s : K) (γ ^ s) Q) := by
  wlog hlt : r < s
  · exact fun h ↦ this hQ hQY hQy hγ hs hr hrs.symm (by omega) h.symm
  intro ⟨u, hu⟩
  obtain ⟨c_poly, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨c, _, hc_eq2⟩ := Polynomial.isUnit_iff.mp hc_unit
  have hu_eq : (u : Polynomial K[X]) = Polynomial.C (Polynomial.C c) := by rw [← hc_eq, ← hc_eq2]
  have hQ0 : Q.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_not_dvd_X hQ hQY
  have hc_coeff (j : ℕ) : (bivarTranslate (s : K) (γ ^ s) Q).coeff j =
      Polynomial.C c * (bivarTranslate (r : K) (γ ^ r) Q).coeff j := by
    calc (bivarTranslate (s : K) (γ ^ s) Q).coeff j
        = (bivarTranslate (r : K) (γ ^ r) Q * ↑u).coeff j := by rw [hu]
      _ = Polynomial.C c * (bivarTranslate (r : K) (γ ^ r) Q).coeff j := by
          rw [hu_eq, Polynomial.coeff_mul_C, mul_comm]
  have hlc_comp (q : K[X]) (a : K) :
      (q.comp (Polynomial.X + Polynomial.C a)).leadingCoeff = q.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  have hc1 : c = 1 := by
    have h0 := hc_coeff 0
    simp only [coeff_bivarTranslate, Units.val_pow_eq_pow_val, pow_zero, Polynomial.C_1,
      one_mul] at h0
    have hl := congrArg Polynomial.leadingCoeff h0
    rw [hlc_comp, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc_comp] at hl
    exact mul_right_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ0) (by simpa using hl.symm)
  have hd := hc_coeff Q.natDegree
  simp only [hc1, Polynomial.C_1, one_mul, coeff_bivarTranslate, Units.val_pow_eq_pow_val,
    ← pow_mul] at hd
  set qd := Q.coeff Q.natDegree
  have hqd_lc : qd.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ.ne_zero)
  have hdl := congrArg Polynomial.leadingCoeff hd
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc_comp,
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc_comp] at hdl
  have hpow_eq : (γ : K) ^ (s * Q.natDegree) = (γ : K) ^ (r * Q.natDegree) :=
    mul_right_cancel₀ hqd_lc hdl
  have hdiff : (γ : K) ^ ((s - r) * Q.natDegree) = 1 := by
    rw [Nat.sub_mul]
    exact mul_right_cancel₀ (pow_ne_zero _ γ.ne_zero) (by
      rw [← pow_add, Nat.sub_add_cancel (Nat.mul_le_mul_right _ hlt.le), one_mul, hpow_eq])
  exact hγ ((s - r) * Q.natDegree) (Nat.mul_pos (by omega) hQy)
    (Nat.mul_le_mul_right _ (by omega)) hdiff

omit [CharZero K] in
/-- Pairwise non-association of `bivarTranslate r (γ ^ r) Q` when `γ` is not a root of unity
(`∀ k ≥ 1, (γ : K) ^ k ≠ 1`), `Q` is irreducible with `¬ Q ∣ Y`, and `1 ≤ Q.natDegree`. -/
theorem not_associated_bivarTranslate_of_not_rootOfUnity {γ : Kˣ}
    (hγ : ∀ k : ℕ, 1 ≤ k → (γ : K) ^ k ≠ 1) {Q : Polynomial K[X]} (hQ : Irreducible Q)
    (hQY : ¬ Q ∣ Polynomial.X) (hQy : 1 ≤ Q.natDegree) {r s : ℕ} (hrs : r ≠ s) :
    ¬ Associated (bivarTranslate (r : K) (γ ^ r) Q) (bivarTranslate (s : K) (γ ^ s) Q) :=
  not_associated_bivarTranslate_of_pow_ne_one hQ hQY hQy (fun k hk _ ↦ hγ k hk)
    (Nat.lt_succ_of_le (le_max_left r s)) (Nat.lt_succ_of_le (le_max_right r s)) hrs

end Coprimality

end PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore
