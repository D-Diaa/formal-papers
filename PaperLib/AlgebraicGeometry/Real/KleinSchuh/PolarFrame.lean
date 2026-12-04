module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.LocalBranches
public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.Normalization

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Generic Real Projective Frames and Bivariate Discriminants

This module develops linear coordinate changes on ternary homogeneous polynomials, the bivariate
discriminant polynomial `discPoly Q d` (defined via the Sylvester resultant of `Q(x, y, 1)` and
`∂_y Q(x, y, 1)`), proves its nonvanishing and exact degree `d(d - 1)` for a generic real frame,
and constructs generic real projective frames both for the polar 1-form (`GenericPolarFrame`) and
for the secant 1-form (`GenericSecantFrame`).

## Main declarations

* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.transformPoly`: linear coordinate change `P(M w)`.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.bivarPoly`,
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.monicBivar`,
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.discPoly`: bivariate polynomial and discriminant.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.discPoly_ne_zero`,
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.discPoly_natDegree`:
  nonvanishing and degree `d(d - 1)`.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.GenericPolarFrame`,
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.exists_genericPolarFrame`:
  generic real frame for the polar projection `[0 : 1 : 0]` and line at infinity `{w_2 = 0}`.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.GenericSecantFrame`,
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.exists_genericSecantFrame`:
  generic real frame whose reference line `{w_1 = 0}` avoids any given finite set and meets `C`
  transversely.
-/

public section
noncomputable section
open Complex MvPolynomial Set
open scoped LinearAlgebra.Projectivization Polynomial
namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-! ### Nonvanishing of nonzero complex polynomials on real vectors -/

/-- Any nonzero complex polynomial in `n` variables does not vanish identically on `ℝⁿ`. -/
theorem exists_eval_ofReal_ne_zero :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) ℂ}, P ≠ 0 →
      ∃ u : Fin n → ℝ, eval (Complex.ofRealHom ∘ u) P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, fun h0 ↦ hP ?_⟩
    have hcoeff : ∀ d : Fin 0 →₀ ℕ, P.coeff d = 0 := fun d ↦ by
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd
      have hev : eval (Complex.ofRealHom ∘ Fin.elim0) P = P.coeff 0 := by
        rw [eval_eq']
        rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
        · simp
        · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
        · intro h0'; simp [notMem_support_iff.mp h0']
      exact hev ▸ h0
    ext d; simp [hcoeff d]
  | n + 1, P, hP => by
    let q : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n P
    have hq_ne : q ≠ 0 := fun hq0 ↦
      hP ((MvPolynomial.finSuccEquiv ℂ n).injective (by simpa [q] using hq0))
    have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    obtain ⟨u', hu'⟩ := exists_eval_ofReal_ne_zero hlc_ne
    let r : Polynomial ℂ := q.map (eval (Complex.ofRealHom ∘ u'))
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hrc := congrArg (fun p : Polynomial ℂ ↦ p.coeff q.natDegree) hr0
      simp only [r, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hrc
      exact hu' hrc
    have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
    have hfin : (Complex.ofReal ⁻¹' (r.roots.toFinset : Set ℂ)).Finite :=
      r.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn
    obtain ⟨t, -, ht⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨Fin.cons t u', ?_⟩
    have hev : eval (Complex.ofRealHom ∘ Fin.cons t u') P = r.eval (t : ℂ) := by
      have hcomp : Complex.ofRealHom ∘ Fin.cons t u' =
          Fin.cons (t : ℂ) (Complex.ofRealHom ∘ u') := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hcomp, MvPolynomial.eval_eq_eval_mv_eval']
    rw [hev]
    intro hrt
    exact ht (by simpa [Polynomial.mem_roots hr_ne] using hrt)

/-- Any nonzero complex univariate polynomial avoids infinitely many real numbers; in particular,
there is a real number outside any given finite real set where it does not vanish. -/
theorem exists_real_not_mem_and_eval_ne_zero {S : Set ℝ} (hS : S.Finite)
    {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ x : ℝ, x ∉ S ∧ p.eval (x : ℂ) ≠ 0 := by
  have hfin : (S ∪ Complex.ofReal ⁻¹' (p.roots.toFinset : Set ℂ)).Finite :=
    hS.union (p.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn)
  obtain ⟨x, -, hx⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  refine ⟨x, fun hxS ↦ hx (Or.inl hxS), fun hpx ↦ hx (Or.inr ?_)⟩
  simpa [Polynomial.mem_roots hp] using hpx

/-! ### Linear coordinate changes on ternary polynomials -/

/-- Linear coordinate change `w ↦ P(M *ᵥ w)` on ternary polynomials. -/
def transformPoly {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (P : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval (fun i : Fin 3 ↦ ∑ j : Fin 3, C (M i j) * X j) P

theorem transformPoly_C {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) (a : R) :
    transformPoly M (C a) = C a := by
  simp [transformPoly]

theorem transformPoly_X {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) (i : Fin 3) :
    transformPoly M (X i) = ∑ j : Fin 3, C (M i j) * X j := by
  simp [transformPoly]

theorem transformPoly_add {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (P Q : MvPolynomial (Fin 3) R) :
    transformPoly M (P + Q) = transformPoly M P + transformPoly M Q :=
  map_add _ P Q

theorem transformPoly_mul_poly {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (P Q : MvPolynomial (Fin 3) R) :
    transformPoly M (P * Q) = transformPoly M P * transformPoly M Q :=
  map_mul _ P Q

theorem eval_transformPoly {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (P : MvPolynomial (Fin 3) R) (w : Fin 3 → R) :
    eval w (transformPoly M P) = eval (M.mulVec w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [transformPoly]
  | add p q hp hq => simp [transformPoly_add, hp, hq]
  | mul_X p i hp =>
    simp [transformPoly_mul_poly, transformPoly_X, hp, Matrix.mulVec, dotProduct]

theorem map_transformPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 3) (Fin 3) R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.map f (transformPoly M P) =
      transformPoly (M.map f) (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [transformPoly]
  | add p q hp hq => simp [transformPoly_add, hp, hq]
  | mul_X p i hp => simp [transformPoly_mul_poly, transformPoly_X, hp]

theorem transformPoly_comp {R : Type*} [CommRing R] (M N : Matrix (Fin 3) (Fin 3) R)
    (P : MvPolynomial (Fin 3) R) :
    transformPoly M (transformPoly N P) = transformPoly (N * M) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [transformPoly]
  | add p q hp hq => simp [transformPoly_add, hp, hq]
  | mul_X p i hp =>
    rw [transformPoly_mul_poly, transformPoly_mul_poly, transformPoly_mul_poly, hp]
    congr 1
    rw [transformPoly_X, transformPoly_X, transformPoly, map_sum]
    simp only [map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq, Matrix.mul_apply, map_sum,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

@[simp]
theorem transformPoly_one {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    transformPoly (1 : Matrix (Fin 3) (Fin 3) R) P = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [transformPoly]
  | add p q hp hq => simp [transformPoly_add, hp, hq]
  | mul_X p i hp =>
    rw [transformPoly_mul_poly, transformPoly_X, hp]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

theorem transformPoly_isHomogeneous {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    {P : MvPolynomial (Fin 3) R} {d : ℕ} (hP : P.IsHomogeneous d) :
    (transformPoly M P).IsHomogeneous d := by
  have hlin : ∀ i : Fin 3, (∑ j : Fin 3, C (M i j) * X j).IsHomogeneous 1 := fun i ↦ by
    refine IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
    simpa using (isHomogeneous_C (Fin 3) (M i j)).mul (isHomogeneous_X R j)
  rw [P.as_sum, transformPoly, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hs_deg : ∑ i ∈ s.support, s i = d := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
  have hprod : (∏ i ∈ s.support, (∑ j : Fin 3, C (M i j) * X j) ^ s i).IsHomogeneous
      (∑ i ∈ s.support, s i) := by
    refine IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
    simpa using (hlin i).pow (s i)
  rw [hs_deg] at hprod
  simpa using (isHomogeneous_C (Fin 3) (P.coeff s)).mul hprod

theorem pderiv_transformPoly {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (k : Fin 3) (P : MvPolynomial (Fin 3) R) :
    pderiv k (transformPoly M P) = ∑ i : Fin 3, C (M i k) * transformPoly M (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [transformPoly]
  | add p q hp hq =>
    simp only [transformPoly_add, map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [transformPoly_mul_poly, Derivation.leibniz, hp, transformPoly_X]
    have hpd_lin : pderiv k (∑ l : Fin 3, C (M j l) * X l) = C (M j k) := by
      simp only [map_sum, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hpd_lin]
    simp only [Derivation.leibniz, smul_eq_mul, transformPoly_add, transformPoly_mul_poly,
      transformPoly_X, mul_add, Finset.sum_add_distrib]
    have hterm1 : (∑ i : Fin 3, C (M i k) *
        ((∑ l : Fin 3, C (M j l) * X l) * transformPoly M (pderiv i p))) =
        (∑ l : Fin 3, C (M j l) * X l) *
          ∑ i : Fin 3, C (M i k) * transformPoly M (pderiv i p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hterm2 : (∑ i : Fin 3, C (M i k) *
        (transformPoly M p * transformPoly M (pderiv i (X j)))) =
        transformPoly M p * C (M j k) := by
      rw [Finset.sum_eq_single j]
      · simp [pderiv_X, transformPoly]; ring
      · intro i _ hij; simp [pderiv_X, hij, transformPoly]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hterm1, hterm2]

theorem firstPolar_transformPoly {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (u : Fin 3 → R) (P : MvPolynomial (Fin 3) R) :
    firstPolar u (transformPoly M P) = transformPoly M (firstPolar (M.mulVec u) P) := by
  rw [firstPolar_def, firstPolar_def]
  conv_rhs => rw [transformPoly, map_sum]
  simp only [pderiv_transformPoly, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
    Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    change C (u k) * (C (M i k) * transformPoly M (pderiv i P)) =
      C (M i k) * C (u k) * transformPoly M (pderiv i P)
    ring

theorem hessianQuad_transformPoly {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (P : MvPolynomial (Fin 3) R) (w u : Fin 3 → R) :
    hessianQuad (transformPoly M P) w u = hessianQuad P (M.mulVec w) (M.mulVec u) := by
  simp only [hessianQuad_def, hessianBilin_def, firstPolar_transformPoly, eval_transformPoly]

theorem isSingularPoint_transformPoly_iff {R : Type*} [CommRing R]
    (M : Matrix.GeneralLinearGroup (Fin 3) R) (P : MvPolynomial (Fin 3) R) (w : Fin 3 → R) :
    IsSingularPoint (transformPoly M.1 P) w ↔ IsSingularPoint P (M.1.mulVec w) := by
  constructor
  · intro ⟨h0, hpd⟩
    refine ⟨by rwa [← eval_transformPoly], fun i ↦ ?_⟩
    have hpol :
        eval w (firstPolar (M⁻¹.1.mulVec (Pi.single i 1)) (transformPoly M.1 P)) = 0 := by
      rw [eval_firstPolar]
      refine Finset.sum_eq_zero fun k _ ↦ by rw [hpd k, mul_zero]
    rw [firstPolar_transformPoly, eval_transformPoly] at hpol
    have hmul : M.1.mulVec (M⁻¹.1.mulVec (Pi.single i 1)) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, show M.1 * M⁻¹.1 = 1 from M.mul_inv, Matrix.one_mulVec]
    rw [hmul, eval_firstPolar] at hpol
    rw [Finset.sum_eq_single i] at hpol
    · simpa using hpol
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro ⟨h0, hpd⟩
    refine ⟨by rw [eval_transformPoly]; exact h0, fun k ↦ ?_⟩
    rw [pderiv_transformPoly, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ by
      rw [map_mul, eval_C, eval_transformPoly, hpd i, mul_zero]

/-! ### Bivariate polynomial representation and Sylvester discriminant -/

/-- Bivariate polynomial `Q(x, y, 1) ∈ (ℂ[x])[y]`. -/
def bivarPoly (Q : MvPolynomial (Fin 3) ℂ) : Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X, 1] :
    Fin 3 → Polynomial (Polynomial ℂ)) Q

/-- Normalized bivariate polynomial `Q(x, y, 1) / Q(0, 1, 0) ∈ (ℂ[x])[y]`. -/
def monicBivar (Q : MvPolynomial (Fin 3) ℂ) : Polynomial (Polynomial ℂ) :=
  Polynomial.C (Polynomial.C (eval ![0, 1, 0] Q)⁻¹) * bivarPoly Q

/-- Bivariate polynomial at infinity `Q(1, y, t) / Q(0, 1, 0) ∈ (ℂ[t])[y]`. -/
def infMonicBivar (Q : MvPolynomial (Fin 3) ℂ) : Polynomial (Polynomial ℂ) :=
  Polynomial.C (Polynomial.C (eval ![0, 1, 0] Q)⁻¹) *
    MvPolynomial.aeval (![1, Polynomial.X, Polynomial.C Polynomial.X] :
      Fin 3 → Polynomial (Polynomial ℂ)) Q

/-- Discriminant polynomial `Res_y(P, ∂_y P) ∈ ℂ[x]` of `monicBivar Q` in degree `d`. -/
def discPoly (Q : MvPolynomial (Fin 3) ℂ) (d : ℕ) : Polynomial ℂ :=
  Polynomial.resultant (monicBivar Q) (monicBivar Q).derivative d (d - 1)

theorem bivarPoly_add (P Q : MvPolynomial (Fin 3) ℂ) :
    bivarPoly (P + Q) = bivarPoly P + bivarPoly Q := map_add _ P Q

theorem eval_map_bivarPoly (Q : MvPolynomial (Fin 3) ℂ) (x y : ℂ) :
    Polynomial.eval y ((bivarPoly Q).map (Polynomial.evalRingHom x)) = eval ![x, y, 1] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [bivarPoly]
  | add p q hp hq => simp [bivarPoly_add, hp, hq]
  | mul_X p i hp =>
    simp only [bivarPoly, map_mul, aeval_X, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    fin_cases i <;> simp

theorem eval_map_monicBivar (Q : MvPolynomial (Fin 3) ℂ) (x y : ℂ) :
    Polynomial.eval y ((monicBivar Q).map (Polynomial.evalRingHom x)) =
      (eval ![0, 1, 0] Q)⁻¹ * eval ![x, y, 1] Q := by
  simp [monicBivar, eval_map_bivarPoly]

theorem eval_map_bivarPoly_derivative (Q : MvPolynomial (Fin 3) ℂ) (x y : ℂ) :
    Polynomial.eval y (((bivarPoly Q).derivative).map (Polynomial.evalRingHom x)) =
      eval ![x, y, 1] (pderiv 1 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [bivarPoly]
  | add p q hp hq => simp [bivarPoly_add, hp, hq]
  | mul_X p i hp =>
    simp only [bivarPoly, map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, Derivation.leibniz, pderiv_X,
      eval_add] at hp ⊢
    rw [hp]
    have hb : Polynomial.eval y ((MvPolynomial.aeval
        (![Polynomial.C Polynomial.X, Polynomial.X, 1] :
          Fin 3 → Polynomial (Polynomial ℂ)) p).map (Polynomial.evalRingHom x)) =
        eval ![x, y, 1] p := eval_map_bivarPoly p x y
    rw [hb]; fin_cases i <;> simp <;> ring

theorem eval_map_monicBivar_derivative (Q : MvPolynomial (Fin 3) ℂ) (x y : ℂ) :
    Polynomial.eval y (((monicBivar Q).derivative).map (Polynomial.evalRingHom x)) =
      (eval ![0, 1, 0] Q)⁻¹ * eval ![x, y, 1] (pderiv 1 Q) := by
  simp [monicBivar, eval_map_bivarPoly_derivative]

theorem eval_C_bivarPoly_eval (Q : MvPolynomial (Fin 3) ℂ) (x y : ℂ) :
    Polynomial.eval x ((bivarPoly Q).eval (Polynomial.C y)) = eval ![x, y, 1] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [bivarPoly]
  | add p q hp hq => simp [bivarPoly_add, hp, hq]
  | mul_X p i hp =>
    simp only [bivarPoly, map_mul, aeval_X, Polynomial.eval_mul] at hp ⊢
    rw [hp]; fin_cases i <;> simp

theorem eval_C_bivarPoly_derivative (Q : MvPolynomial (Fin 3) ℂ) (x y : ℂ) :
    Polynomial.eval x (((bivarPoly Q).eval (Polynomial.C y)).derivative) =
      eval ![x, y, 1] (pderiv 0 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [bivarPoly]
  | add p q hp hq => simp [bivarPoly_add, hp, hq]
  | mul_X p i hp =>
    simp only [bivarPoly, map_mul, aeval_X, Polynomial.eval_mul, Polynomial.derivative_mul,
      Polynomial.eval_add, Derivation.leibniz, pderiv_X, eval_add] at hp ⊢
    rw [hp]
    have hb : Polynomial.eval x ((MvPolynomial.aeval
        (![Polynomial.C Polynomial.X, Polynomial.X, 1] :
          Fin 3 → Polynomial (Polynomial ℂ)) p).eval (Polynomial.C y)) =
        eval ![x, y, 1] p := eval_C_bivarPoly_eval p x y
    rw [hb]; fin_cases i <;> simp <;> ring

theorem eval_eval_C_eq_eval_map {R : Polynomial (Polynomial ℂ)} (x y : ℂ) :
    Polynomial.eval x (R.eval (Polynomial.C y)) =
      Polynomial.eval y (R.map (Polynomial.evalRingHom x)) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

theorem eval_map_infMonicBivar (Q : MvPolynomial (Fin 3) ℂ) (t y : ℂ) :
    Polynomial.eval y ((infMonicBivar Q).map (Polynomial.evalRingHom t)) =
      (eval ![0, 1, 0] Q)⁻¹ * eval ![1, y, t] Q := by
  simp only [infMonicBivar, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.coe_evalRingHom]
  congr 1
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, Polynomial.eval_add, eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]; fin_cases i <;> simp

theorem eval_map_infMonicBivar_derivative (Q : MvPolynomial (Fin 3) ℂ) (t y : ℂ) :
    Polynomial.eval y (((infMonicBivar Q).derivative).map (Polynomial.evalRingHom t)) =
      (eval ![0, 1, 0] Q)⁻¹ * eval ![1, y, t] (pderiv 1 Q) := by
  simp only [infMonicBivar, Polynomial.derivative_C_mul, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coe_evalRingHom]
  congr 1
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, Polynomial.derivative_add, Polynomial.map_add, Polynomial.eval_add,
      map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Derivation.leibniz, pderiv_X, eval_add] at hp ⊢
    rw [hp]
    have hval : Polynomial.eval y ((MvPolynomial.aeval
        (![1, Polynomial.X, Polynomial.C Polynomial.X] :
          Fin 3 → Polynomial (Polynomial ℂ)) p).map (Polynomial.evalRingHom t)) =
        eval ![1, y, t] p := by
      clear hp
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add r s hr hs => rw [map_add, Polynomial.map_add, Polynomial.eval_add, eval_add, hr, hs]
      | mul_X r j hr =>
        simp only [map_mul, aeval_X, Polynomial.map_mul, Polynomial.eval_mul] at hr ⊢
        rw [hr]; fin_cases j <;> simp
    rw [hval]; fin_cases i <;> simp <;> ring

/-- For homogeneous `Q` of degree `d`, every coefficient of `bivarPoly Q` of degree `> d` is `0`,
and its degree-`d` coefficient is the constant `Q(0, 1, 0)`. -/
theorem bivarPoly_coeff_of_isHomogeneous {Q : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hQ : Q.IsHomogeneous d) :
    (∀ k : ℕ, d < k → (bivarPoly Q).coeff k = 0) ∧
    (bivarPoly Q).coeff d = Polynomial.C (eval ![0, 1, 0] Q) := by
  have hmon : ∀ s : Fin 3 →₀ ℕ, s ∈ Q.support →
      (bivarPoly (monomial s (Q.coeff s))).coeff d =
        (if s 0 = 0 ∧ s 2 = 0 then Polynomial.C (Q.coeff s) else 0) ∧
      ∀ k, d < k → (bivarPoly (monomial s (Q.coeff s))).coeff k = 0 := by
    intro s hs
    have hdeg : s 0 + s 1 + s 2 = d := by
      have h1 := hQ (mem_support_iff.mp hs)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
      simpa [Fin.sum_univ_three, add_assoc] using h1
    have hbm : bivarPoly (monomial s (Q.coeff s)) =
        Polynomial.C (Polynomial.C (Q.coeff s) * Polynomial.X ^ (s 0)) *
          Polynomial.X ^ (s 1) := by
      rw [monomial_eq, bivarPoly, map_mul, aeval_C, Finsupp.prod_of_support_subset _
        (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      have halg : algebraMap ℂ (Polynomial (Polynomial ℂ)) (Q.coeff s) =
          Polynomial.C (Polynomial.C (Q.coeff s)) := rfl
      rw [halg]
      simp only [Fin.prod_univ_three, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_pow, mul_one, map_mul, map_pow]
      ring
    rw [hbm]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [Polynomial.coeff_C_mul_X_pow]
      by_cases h1 : d = s 1
      · have hs0 : s 0 = 0 := by omega
        have hs2 : s 2 = 0 := by omega
        simp [h1, hs0, hs2]
      · have hnot : ¬ (s 0 = 0 ∧ s 2 = 0) := fun ⟨hs0, hs2⟩ ↦ h1 (by omega)
        simp [h1, hnot]
    · rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hsum : bivarPoly Q = ∑ s ∈ Q.support, bivarPoly (monomial s (Q.coeff s)) := by
    conv_lhs => rw [Q.as_sum]
    rw [bivarPoly, map_sum]; rfl
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · change Polynomial.lcoeff (Polynomial ℂ) k (bivarPoly Q) = 0
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun s hs ↦ (hmon s hs).2 k hk
  · change Polynomial.lcoeff (Polynomial ℂ) d (bivarPoly Q) = _
    rw [hsum, map_sum]
    have hev : eval ![0, 1, 0] Q = ∑ s ∈ Q.support,
        if s 0 = 0 ∧ s 2 = 0 then Q.coeff s else 0 := by
      rw [eval_eq']
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_pow, mul_one]
      split_ifs with h
      · rcases h with ⟨h0, h2⟩; simp [h0, h2]
      · push Not at h
        by_cases h0 : s 0 = 0
        · simp [h0, zero_pow (h h0)]
        · simp [zero_pow h0]
    rw [hev, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    change (bivarPoly (monomial s (Q.coeff s))).coeff d = _
    rw [(hmon s hs).1]; split_ifs <;> simp

theorem monicBivar_monic_and_natDegree {Q : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hQ : Q.IsHomogeneous d) (hc : eval ![0, 1, 0] Q ≠ 0) :
    (monicBivar Q).Monic ∧ (monicBivar Q).natDegree = d := by
  obtain ⟨hgt, hdeg⟩ := bivarPoly_coeff_of_isHomogeneous hQ
  have hc_deg : (monicBivar Q).coeff d = 1 := by
    simp [monicBivar, hdeg, ← map_mul, inv_mul_cancel₀ hc]
  have hc_gt : ∀ k, d < k → (monicBivar Q).coeff k = 0 := fun k hk ↦ by
    simp [monicBivar, hgt k hk]
  have hnd : (monicBivar Q).natDegree = d :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hc_gt)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hc_deg]; exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, hc_deg], hnd⟩

theorem infMonicBivar_monic_and_natDegree {Q : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hQ : Q.IsHomogeneous d) (hc : eval ![0, 1, 0] Q ≠ 0) :
    (infMonicBivar Q).Monic ∧ (infMonicBivar Q).natDegree = d := by
  let S : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
  have h010 : S.mulVec ![0, 1, 0] = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hS : infMonicBivar Q = monicBivar (transformPoly S Q) := by
    simp only [infMonicBivar, monicBivar, eval_transformPoly, h010]
    congr 1; clear hQ hc
    induction Q using MvPolynomial.induction_on with
    | C a => simp [bivarPoly, transformPoly]
    | add p q hp hq => rw [map_add, transformPoly_add, bivarPoly_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, transformPoly_mul_poly, bivarPoly, map_mul]
      change _ * _ = bivarPoly (transformPoly S p) * bivarPoly (transformPoly S (X i))
      rw [hp]; congr 1
      rw [transformPoly_X, bivarPoly, map_sum]
      fin_cases i <;> simp [S, Fin.sum_univ_three]
  rw [hS]
  refine monicBivar_monic_and_natDegree (transformPoly_isHomogeneous S hQ) ?_
  rwa [eval_transformPoly, h010]

/-- Evaluation formula for `discPoly Q d` at any `x : ℂ` as the product of `f'(y)` over roots `y`
of `f(y) = Q(x, y, 1) / Q(0, 1, 0)`. -/
theorem eval_discPoly {Q : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hd : 2 ≤ d)
    (hQ : Q.IsHomogeneous d) (hc : eval ![0, 1, 0] Q ≠ 0) (x : ℂ) :
    (discPoly Q d).eval x =
      (((monicBivar Q).map (Polynomial.evalRingHom x)).roots.map
        ((monicBivar Q).map (Polynomial.evalRingHom x)).derivative.eval).prod := by
  obtain ⟨hmon, hnd⟩ := monicBivar_monic_and_natDegree hQ hc
  let f : Polynomial ℂ := (monicBivar Q).map (Polynomial.evalRingHom x)
  have hf_mon : f.Monic := hmon.map _
  have hf_nd : f.natDegree = d := by rw [hmon.natDegree_map, hnd]
  have hfd_le : f.derivative.natDegree ≤ d - 1 := by
    have := Polynomial.natDegree_derivative_le f; omega
  have hev : (discPoly Q d).eval x =
      Polynomial.resultant f f.derivative d (d - 1) := by
    rw [discPoly, ← Polynomial.coe_evalRingHom, ← Polynomial.resultant_map_map,
      Polynomial.derivative_map]
  have hres := Polynomial.resultant_eq_prod_eval f f.derivative (d - 1) hfd_le
    (IsAlgClosed.splits f)
  rw [hf_nd, hf_mon.leadingCoeff, one_pow, one_mul] at hres
  rw [hev, hres]

/-- If the complex singular locus of homogeneous `Q` is finite and `Q(0, 1, 0) ≠ 0`, then
`discPoly Q d ≠ 0`. -/
theorem discPoly_ne_zero {Q : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hQ : Q.IsHomogeneous d) (hc : eval ![0, 1, 0] Q ≠ 0)
    (hfin : {p : ℙ ℂ (Fin 3 → ℂ) | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
      p = Projectivization.mk ℂ v hv → IsSingularPoint Q v}.Finite) :
    discPoly Q d ≠ 0 := by
  intro hdisc0
  obtain ⟨hmon, hnd⟩ := monicBivar_monic_and_natDegree hQ hc
  let P := monicBivar Q
  let K := FractionRing (Polynomial ℂ)
  let ι : Polynomial ℂ →+* K := algebraMap (Polynomial ℂ) K
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) K
  let PK : Polynomial K := P.map ι
  have hPK_mon : PK.Monic := hmon.map ι
  have hPK_nd : PK.natDegree = d := by rw [hmon.natDegree_map, hnd]
  have hPK_ne : PK ≠ 0 := hPK_mon.ne_zero
  have hPKd_nd : PK.derivative.natDegree = d - 1 := by
    rw [Polynomial.natDegree_derivative, hPK_nd]
  have hres0 : Polynomial.resultant PK PK.derivative = 0 := by
    change Polynomial.resultant PK PK.derivative PK.natDegree PK.derivative.natDegree = 0
    rw [hPK_nd, hPKd_nd]
    have hmap : Polynomial.resultant PK PK.derivative d (d - 1) = ι (discPoly Q d) := by
      rw [discPoly, ← Polynomial.resultant_map_map, Polynomial.derivative_map]
    rw [hmap, hdisc0, map_zero]
  have hnot_cop : ¬ IsCoprime PK PK.derivative :=
    (Polynomial.resultant_eq_zero_iff.mp hres0).2
  let g : Polynomial K := EuclideanDomain.gcd PK PK.derivative
  have hg_not_unit : ¬ IsUnit g := fun hu ↦ hnot_cop <| by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab PK PK.derivative
    obtain ⟨u, hu'⟩ := hu
    let ui : Polynomial K := ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K)
    refine ⟨ui * EuclideanDomain.gcdA PK PK.derivative,
      ui * EuclideanDomain.gcdB PK PK.derivative, ?_⟩
    calc (ui * EuclideanDomain.gcdA PK PK.derivative) * PK +
          (ui * EuclideanDomain.gcdB PK PK.derivative) * PK.derivative
        = ui * (PK * EuclideanDomain.gcdA PK PK.derivative +
            PK.derivative * EuclideanDomain.gcdB PK PK.derivative) := by ring
      _ = ui * g := by rw [← hbez]
      _ = 1 := by rw [← hu']; exact u.inv_val
  have hg_ne : g ≠ 0 := fun hg0 ↦
    hPK_ne (zero_dvd_iff.mp (hg0 ▸ EuclideanDomain.gcd_dvd_left _ _))
  obtain ⟨p, hp_irr, hp_dvd_g⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_ne
  have hp_dvd_PK : p ∣ PK := hp_dvd_g.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hp_dvd_PKd : p ∣ PK.derivative := hp_dvd_g.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hp_nd_pos : 0 < p.natDegree := by
    by_contra h0
    have hnd0 : p.natDegree = 0 := by omega
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hnd0
    have ha_ne : a ≠ 0 := fun h ↦ hp_irr.ne_zero (by rw [← ha, h, map_zero])
    exact hp_irr.not_isUnit (ha ▸ Polynomial.isUnit_C.mpr ha_ne.isUnit)
  have hp2_dvd : p ^ 2 ∣ PK := by
    obtain ⟨u, hu⟩ := hp_dvd_PK
    have hpd_ne : p.derivative ≠ 0 := fun h0 ↦
      (by omega : p.natDegree ≠ 0) (Polynomial.derivative_eq_zero.mp h0)
    have hnot_dvd : ¬ (p ∣ p.derivative) := fun hdvd ↦ by
      have hle := Polynomial.natDegree_le_of_dvd hdvd hpd_ne
      have hlt := Polynomial.natDegree_derivative_lt (by omega : p.natDegree ≠ 0)
      omega
    have hp_dvd_mul : p ∣ p.derivative * u := by
      have hd_eq : PK.derivative = p.derivative * u + p * u.derivative := by
        rw [hu, Polynomial.derivative_mul]
      have : p ∣ p.derivative * u + p * u.derivative := hd_eq ▸ hp_dvd_PKd
      exact (dvd_add_left (dvd_mul_right p u.derivative)).mp this
    obtain ⟨q, hq⟩ := (hp_irr.prime.dvd_or_dvd hp_dvd_mul).resolve_left hnot_dvd
    exact ⟨q, by rw [hu, hq]; ring⟩
  obtain ⟨q, hq⟩ := hp2_dvd
  -- Clear denominators of `p` and `q` in `K = FractionRing (Polynomial ℂ)`.
  let S_idx : Finset ℕ := p.support ∪ q.support
  let S_vals : Finset K := S_idx.image p.coeff ∪ S_idx.image q.coeff
  have hclear : ∀ T : Finset K, ∃ s : nonZeroDivisors (Polynomial ℂ),
      ∀ x ∈ T, ∃ a : Polynomial ℂ, ι a = ι s.1 * x := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert y T' _ ih =>
      obtain ⟨s₁, hs₁⟩ := ih
      obtain ⟨s₂, a₂, ha₂⟩ := IsLocalization.exists_integer_multiple'
        (nonZeroDivisors (Polynomial ℂ)) y
      refine ⟨s₁ * s₂, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · refine ⟨s₁.1 * a₂, ?_⟩
        simp only [Submonoid.coe_mul, map_mul]; rw [ha₂]; ring
      · obtain ⟨a₁, ha₁⟩ := hs₁ x hx'
        refine ⟨s₂.1 * a₁, ?_⟩
        simp only [Submonoid.coe_mul, map_mul]; rw [ha₁]; ring
  obtain ⟨s, hs⟩ := hclear S_vals
  have hp_int : ∀ k : ℕ, ∃ a : Polynomial ℂ, ι a = ι s.1 * p.coeff k := fun k ↦ by
    by_cases hk : k ∈ p.support
    · exact hs (p.coeff k) (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hk)))
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hk]⟩
  have hq_int : ∀ k : ℕ, ∃ b : Polynomial ℂ, ι b = ι s.1 * q.coeff k := fun k ↦ by
    by_cases hk : k ∈ q.support
    · exact hs (q.coeff k) (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hk)))
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hk]⟩
  choose a_coeff ha_coeff using hp_int
  choose b_coeff hb_coeff using hq_int
  let A : Polynomial (Polynomial ℂ) := ∑ k ∈ p.support, Polynomial.monomial k (a_coeff k)
  let B : Polynomial (Polynomial ℂ) := ∑ k ∈ q.support, Polynomial.monomial k (b_coeff k)
  have hA_map : A.map ι = Polynomial.C (ι s.1) * p := by
    ext k
    change Polynomial.lcoeff K k (A.map ι) = _
    rw [show A.map ι = ∑ j ∈ p.support, Polynomial.monomial j (ι (a_coeff j)) by
      simp [A, Polynomial.map_sum], map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
    by_cases hk : k ∈ p.support
    · rw [Finset.sum_eq_single k]
      · simp [ha_coeff k]
      · intro j _ hjk; simp [hjk]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]]
      simp [Polynomial.notMem_support_iff.mp hk]
  have hB_map : B.map ι = Polynomial.C (ι s.1) * q := by
    ext k
    change Polynomial.lcoeff K k (B.map ι) = _
    rw [show B.map ι = ∑ j ∈ q.support, Polynomial.monomial j (ι (b_coeff j)) by
      simp [B, Polynomial.map_sum], map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
    by_cases hk : k ∈ q.support
    · rw [Finset.sum_eq_single k]
      · simp [hb_coeff k]
      · intro j _ hjk; simp [hjk]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]]
      simp [Polynomial.notMem_support_iff.mp hk]
  let D : Polynomial ℂ := s.1 ^ 3
  have hD_ne : D ≠ 0 := pow_ne_zero 3 (nonZeroDivisors.ne_zero s.2)
  have hfact : Polynomial.C D * P = A ^ 2 * B := by
    apply Polynomial.map_injective ι hι_inj
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, hA_map, hB_map]
    change Polynomial.C (ι (s.1 ^ 3)) * PK =
      (Polynomial.C (ι s.1) * p) ^ 2 * (Polynomial.C (ι s.1) * q)
    rw [hq, map_pow, map_pow]; ring
  have hs_ne_K : ι s.1 ≠ 0 := fun h0 ↦
    nonZeroDivisors.ne_zero s.2 (hι_inj (by simpa using h0))
  have hA_nd : A.natDegree = p.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hι_inj, hA_map,
      Polynomial.natDegree_C_mul hs_ne_K]
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hA_nd; omega
  have hAlc_ne : A.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA_ne
  let bad : Set ℂ := (D * A.leadingCoeff).roots.toFinset
  have hbad_fin : bad.Finite := (D * A.leadingCoeff).roots.toFinset.finite_toSet
  have hgood_inf : (badᶜ : Set ℂ).Infinite := by
    rw [Set.compl_eq_univ_sdiff]; exact Set.infinite_univ.sdiff hbad_fin
  have hsing_of_good : ∀ x : ℂ, x ∉ bad → ∃ y : ℂ, IsSingularPoint Q ![x, y, 1] := by
    intro x hx
    have hprod_ne : (D * A.leadingCoeff).eval x ≠ 0 := fun h0 ↦ hx (by
      simpa [bad, Polynomial.mem_roots (mul_ne_zero hD_ne hAlc_ne)] using h0)
    have hDx : D.eval x ≠ 0 := left_ne_zero_of_mul (by simpa using hprod_ne)
    have hAlcx : A.leadingCoeff.eval x ≠ 0 := right_ne_zero_of_mul (by simpa using hprod_ne)
    let Ax : Polynomial ℂ := A.map (Polynomial.evalRingHom x)
    have hAx_nd : Ax.natDegree = A.natDegree := by
      apply le_antisymm Polynomial.natDegree_map_le
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_natDegree]
      exact hAlcx
    have hAx_deg : 0 < Ax.degree := by
      rw [Polynomial.degree_eq_natDegree (by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hAx_nd; omega)]
      exact_mod_cast (by omega : 0 < Ax.natDegree)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root Ax (ne_of_gt hAx_deg)
    refine ⟨y, ?_⟩
    have hc_inv : (eval ![0, 1, 0] Q)⁻¹ ≠ 0 := inv_ne_zero hc
    have hQ0 : eval ![x, y, 1] Q = 0 := by
      have h1 := congrArg (fun R : Polynomial (Polynomial ℂ) ↦
        Polynomial.eval y (R.map (Polynomial.evalRingHom x))) hfact
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.coe_evalRingHom] at h1
      change D.eval x * Polynomial.eval y (P.map (Polynomial.evalRingHom x)) =
        (Ax.eval y) ^ 2 * _ at h1
      rw [hy, zero_pow two_ne_zero, zero_mul] at h1
      have hP0 := (mul_eq_zero.mp h1).resolve_left hDx
      rw [eval_map_monicBivar] at hP0
      exact (mul_eq_zero.mp hP0).resolve_left hc_inv
    have hQ1 : eval ![x, y, 1] (pderiv 1 Q) = 0 := by
      have hd_y := congrArg Polynomial.derivative hfact
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_sq] at hd_y
      have h1 := congrArg (fun R : Polynomial (Polynomial ℂ) ↦
        Polynomial.eval y (R.map (Polynomial.evalRingHom x))) hd_y
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.coe_evalRingHom] at h1
      change D.eval x * Polynomial.eval y (P.derivative.map (Polynomial.evalRingHom x)) =
        _ * Ax.eval y * _ * _ + (Ax.eval y) ^ 2 * _ at h1
      rw [hy, zero_pow two_ne_zero] at h1
      simp only [mul_zero, zero_mul, add_zero] at h1
      have hPd0 := (mul_eq_zero.mp h1).resolve_left hDx
      rw [eval_map_monicBivar_derivative] at hPd0
      exact (mul_eq_zero.mp hPd0).resolve_left hc_inv
    have hQ0' : eval ![x, y, 1] (pderiv 0 Q) = 0 := by
      have hev_y := congrArg (fun R : Polynomial (Polynomial ℂ) ↦ R.eval (Polynomial.C y)) hfact
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at hev_y
      have hdx := congrArg Polynomial.derivative hev_y
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_sq] at hdx
      have h1 := congrArg (Polynomial.eval x) hdx
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow] at h1
      have hay0 : (A.eval (Polynomial.C y)).eval x = 0 := by
        rw [eval_eval_C_eq_eval_map]; exact hy
      have hpy0 : (P.eval (Polynomial.C y)).eval x = 0 := by
        rw [eval_eval_C_eq_eval_map, eval_map_monicBivar, hQ0, mul_zero]
      rw [hay0, hpy0, zero_pow two_ne_zero] at h1
      simp only [mul_zero, zero_mul, zero_add, add_zero] at h1
      have hpx0 := (mul_eq_zero.mp h1).resolve_left hDx
      have hPx_eq : P.eval (Polynomial.C y) =
          Polynomial.C (eval ![0, 1, 0] Q)⁻¹ * (bivarPoly Q).eval (Polynomial.C y) := by
        simp [P, monicBivar]
      rw [hPx_eq, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        eval_C_bivarPoly_derivative] at hpx0
      exact (mul_eq_zero.mp hpx0).resolve_left hc_inv
    have hQ2 : eval ![x, y, 1] (pderiv 2 Q) = 0 := by
      have heul := eval_firstPolar_self hQ ![x, y, 1]
      rw [hQ0, smul_zero, eval_firstPolar, Fin.sum_univ_three] at heul
      simpa [hQ0', hQ1] using heul
    refine ⟨hQ0, fun k ↦ ?_⟩
    fin_cases k
    · exact hQ0'
    · exact hQ1
    · exact hQ2
  choose y_of hy_of using hsing_of_good
  let φ : ℂ → ℙ ℂ (Fin 3 → ℂ) := fun x ↦
    if hx : x ∈ badᶜ then
      Projectivization.mk ℂ ![x, y_of x hx, 1] (by
        intro h; exact one_ne_zero (α := ℂ) (by simpa using congr_fun h 2))
    else
      Projectivization.mk ℂ ![0, 0, 1] (by
        intro h; exact one_ne_zero (α := ℂ) (by simpa using congr_fun h 2))
  have hφ_inj : Set.InjOn φ badᶜ := fun x₁ hx₁ x₂ hx₂ h ↦ by
    simp only [φ, hx₁, hx₂, ↓reduceDIte] at h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
    have hc2 : c = 1 := by simpa using congr_fun hc 2
    simpa [hc2] using (congr_fun hc 0).symm
  have hφ_sub : φ '' badᶜ ⊆ {p : ℙ ℂ (Fin 3 → ℂ) |
      ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
      p = Projectivization.mk ℂ v hv → IsSingularPoint Q v} := by
    rintro _ ⟨x, hx, rfl⟩ v hv hmk
    simp only [φ, hx, ↓reduceDIte] at hmk
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk.symm
    have hs := hy_of x hx
    rw [← hc]
    refine ⟨by rw [isHomogeneous_eval_smul hQ, hs.1, mul_zero], fun k ↦ by
      rw [isHomogeneous_eval_smul hQ.pderiv, hs.2 k, mul_zero]⟩
  exact (hgood_inf.image hφ_inj) (hfin.subset hφ_sub)

/-- If `Q(1, y, 0)` has only simple roots, then `(discPoly Q d).natDegree = d * (d - 1)`. -/
theorem discPoly_natDegree {Q : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hd : 2 ≤ d)
    (hQ : Q.IsHomogeneous d) (hc : eval ![0, 1, 0] Q ≠ 0)
    (hinf_simple : ∀ y : ℂ, eval ![1, y, 0] Q = 0 → eval ![1, y, 0] (pderiv 1 Q) ≠ 0) :
    (discPoly Q d).natDegree = d * (d - 1) := by
  let Δ := discPoly Q d
  let Δinf : Polynomial ℂ :=
    Polynomial.resultant (infMonicBivar Q) (infMonicBivar Q).derivative d (d - 1)
  obtain ⟨hmon, hnd⟩ := monicBivar_monic_and_natDegree hQ hc
  obtain ⟨hmon_inf, hnd_inf⟩ := infMonicBivar_monic_and_natDegree hQ hc
  have hΔinf_eval : ∀ t : ℂ, Δinf.eval t =
      (((infMonicBivar Q).map (Polynomial.evalRingHom t)).roots.map
        ((infMonicBivar Q).map (Polynomial.evalRingHom t)).derivative.eval).prod := fun t ↦ by
    let g := (infMonicBivar Q).map (Polynomial.evalRingHom t)
    have hg_mon : g.Monic := hmon_inf.map _
    have hg_nd : g.natDegree = d := by rw [hmon_inf.natDegree_map, hnd_inf]
    have hgd_le : g.derivative.natDegree ≤ d - 1 := by
      have := Polynomial.natDegree_derivative_le g; omega
    have hev : Δinf.eval t = Polynomial.resultant g g.derivative d (d - 1) := by
      rw [← Polynomial.coe_evalRingHom, ← Polynomial.resultant_map_map,
        Polynomial.derivative_map]
    have hres := Polynomial.resultant_eq_prod_eval g g.derivative (d - 1) hgd_le
      (IsAlgClosed.splits g)
    rw [hg_nd, hg_mon.leadingCoeff, one_pow, one_mul] at hres
    rw [hev, hres]
  -- Nonvanishing at `t = 0`: `Q(1, y, 0)` has only simple roots.
  have hΔinf_0 : Δinf.eval 0 ≠ 0 := by
    rw [hΔinf_eval 0]
    intro h0
    have hmem := Multiset.prod_eq_zero_iff.mp h0
    obtain ⟨y, hy_root, hy_der⟩ := Multiset.mem_map.mp hmem
    have hg0_ne : ((infMonicBivar Q).map (Polynomial.evalRingHom 0)) ≠ 0 :=
      (hmon_inf.map _).ne_zero
    have hy0 : Polynomial.eval y ((infMonicBivar Q).map (Polynomial.evalRingHom 0)) = 0 :=
      (Polynomial.mem_roots hg0_ne).mp hy_root
    rw [eval_map_infMonicBivar] at hy0
    have hQ0 : eval ![1, y, 0] Q = 0 := (mul_eq_zero.mp hy0).resolve_left (inv_ne_zero hc)
    rw [Polynomial.derivative_map, eval_map_infMonicBivar_derivative] at hy_der
    exact hinf_simple y hQ0 ((mul_eq_zero.mp hy_der).resolve_left (inv_ne_zero hc))
  -- Homogeneity identity for `t ≠ 0`: `Δinf.eval t = t ^ (d * (d - 1)) * Δ.eval t⁻¹`.
  have hscale : ∀ t : ℂ, t ≠ 0 → Δinf.eval t = t ^ (d * (d - 1)) * Δ.eval t⁻¹ := by
    intro t ht
    let f := (monicBivar Q).map (Polynomial.evalRingHom t⁻¹)
    let g := (infMonicBivar Q).map (Polynomial.evalRingHom t)
    have hf_mon : f.Monic := hmon.map _
    have hg_mon : g.Monic := hmon_inf.map _
    have hf_nd : f.natDegree = d := by rw [hmon.natDegree_map, hnd]
    have hg_nd : g.natDegree = d := by rw [hmon_inf.natDegree_map, hnd_inf]
    -- Show `g = ∏_{r ∈ f.roots} (X - C (t * r))` so `g.roots = f.roots.map (t * ·)`.
    have hg_eq : g = ((f.roots.map (t * ·)).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      have hf_fac : f = (f.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
        simpa [hf_mon.leadingCoeff] using (IsAlgClosed.splits f).eq_prod_roots
      apply Polynomial.funext
      intro y
      have hev_g : g.eval y = t ^ d * f.eval (y / t) := by
        rw [eval_map_infMonicBivar, eval_map_monicBivar]
        have hvec : ![1, y, t] = t • ![t⁻¹, y / t, 1] := by
          ext i; fin_cases i <;>
            simp [mul_inv_cancel₀ ht, mul_div_cancel₀ _ ht]
        rw [hvec, isHomogeneous_eval_smul hQ]; ring
      rw [hev_g, hf_fac, Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod,
        Multiset.map_map]
      have hcard : f.roots.card = d := by
        rw [(IsAlgClosed.splits f).natDegree_eq_card_roots] at hf_nd; exact hf_nd
      rw [← hcard, ← Multiset.prod_replicate, ← Multiset.map_const' f.roots t]
      rw [Multiset.map_map, Multiset.map_map]
      have hmul : ∀ m : Multiset ℂ,
          (m.map (fun _ ↦ t)).prod * (m.map (fun r ↦ y / t - r)).prod =
            (m.map (fun r ↦ y - t * r)).prod := fun m ↦ by
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons]
          rw [mul_mul_mul_comm, ih]
          congr 1; field_simp [ht]
      simpa [Function.comp_def] using hmul f.roots
    have hg_roots : g.roots = f.roots.map (t * ·) := by
      rw [hg_eq, Polynomial.roots_multiset_prod_X_sub_C]
    have hder_rel : ∀ r : ℂ, g.derivative.eval (t * r) = t ^ (d - 1) * f.derivative.eval r := by
      intro r
      dsimp only [g, f]
      rw [Polynomial.derivative_map, Polynomial.derivative_map,
        eval_map_infMonicBivar_derivative, eval_map_monicBivar_derivative]
      have hvec : ![1, t * r, t] = t • ![t⁻¹, r, 1] := by
        ext i; fin_cases i <;> simp [mul_inv_cancel₀ ht]
      rw [hvec, isHomogeneous_eval_smul hQ.pderiv]; ring
    rw [hΔinf_eval t, eval_discPoly hd hQ hc t⁻¹]
    change (g.roots.map g.derivative.eval).prod =
      t ^ (d * (d - 1)) * (f.roots.map f.derivative.eval).prod
    rw [hg_roots, Multiset.map_map]
    have hprod_map : ∀ m : Multiset ℂ,
        (m.map (fun r ↦ t ^ (d - 1) * f.derivative.eval r)).prod =
          (t ^ (d - 1)) ^ m.card * (m.map f.derivative.eval).prod := fun m ↦ by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', ih]
        ring
    have hcard : f.roots.card = d := by
      rw [(IsAlgClosed.splits f).natDegree_eq_card_roots] at hf_nd; exact hf_nd
    calc (f.roots.map (g.derivative.eval ∘ (t * ·))).prod
        = (f.roots.map (fun r ↦ t ^ (d - 1) * f.derivative.eval r)).prod := by
            congr 1; refine Multiset.map_congr rfl fun r _ ↦ hder_rel r
      _ = (t ^ (d - 1)) ^ f.roots.card * (f.roots.map f.derivative.eval).prod := hprod_map f.roots
      _ = t ^ (d * (d - 1)) * (f.roots.map f.derivative.eval).prod := by
            rw [hcard, ← pow_mul, mul_comm (d - 1) d]
  -- Deduce `Δ.natDegree = d * (d - 1)` from `Δinf(t) = t^M Δ(t⁻¹)` and `Δinf(0) ≠ 0`.
  set M := d * (d - 1)
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔinf_0 (by
    have hall : Δinf = 0 := by
      by_contra hne
      have hinf_z : (Set.univ \ {(0 : ℂ)}).Infinite :=
        Set.infinite_univ.sdiff (Set.finite_singleton 0)
      have hsub : (Set.univ \ {(0 : ℂ)}) ⊆ (Δinf.roots.toFinset : Set ℂ) := by
        intro z hz
        have hz0 : z ≠ 0 := by simpa using hz
        have := hscale z hz0
        rw [h0, Polynomial.eval_zero, mul_zero] at this
        simpa [Polynomial.mem_roots hne] using this
      exact hinf_z (Δinf.roots.toFinset.finite_toSet.subset hsub)
    rw [hall, Polynomial.eval_zero])
  set n := Δ.natDegree
  let revΔ : Polynomial ℂ :=
    ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) (Δ.coeff k)
  have hrev_eval : ∀ t : ℂ, t ≠ 0 → revΔ.eval t = t ^ n * Δ.eval t⁻¹ := fun t ht ↦ by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self n) t⁻¹, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [inv_pow]
    have hpow : t ^ n = t ^ (n - k) * t ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hpow]; field_simp [ht]
  have hrev_0 : revΔ.eval 0 = Δ.leadingCoeff := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    rw [Finset.sum_eq_single n]
    · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff]
    · intro k hk hkn
      have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
      rw [zero_pow (by omega : n - k ≠ 0), mul_zero]
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
  have hn_le : n ≤ M := by
    by_contra hgt; push Not at hgt
    have heq : Polynomial.X ^ (n - M) * Δinf = revΔ := by
      have hdiff_zero : Polynomial.X ^ (n - M) * Δinf - revΔ = 0 := by
        by_contra hne
        have hsub : (Set.univ \ {(0 : ℂ)}) ⊆
            ((Polynomial.X ^ (n - M) * Δinf - revΔ).roots.toFinset : Set ℂ) := by
          intro t ht
          have ht0 : t ≠ 0 := by simpa using ht
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
            Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, hscale t ht0, hrev_eval t ht0, ← mul_assoc, ← pow_add,
            Nat.sub_add_cancel hgt.le, sub_self]
        exact (Set.infinite_univ.sdiff (Set.finite_singleton 0))
          ((Polynomial.X ^ (n - M) * Δinf - revΔ).roots.toFinset.finite_toSet.subset hsub)
      exact sub_eq_zero.mp hdiff_zero
    have h0 := congrArg (Polynomial.eval 0) heq
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (by omega : n - M ≠ 0), zero_mul, hrev_0] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hΔ_ne h0.symm
  have hM_le : M ≤ n := by
    by_contra hlt; push Not at hlt
    have heq : Δinf = Polynomial.X ^ (M - n) * revΔ := by
      have hdiff_zero : Δinf - Polynomial.X ^ (M - n) * revΔ = 0 := by
        by_contra hne
        have hsub : (Set.univ \ {(0 : ℂ)}) ⊆
            ((Δinf - Polynomial.X ^ (M - n) * revΔ).roots.toFinset : Set ℂ) := by
          intro t ht
          have ht0 : t ≠ 0 := by simpa using ht
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
            Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, hscale t ht0, hrev_eval t ht0, ← mul_assoc, ← pow_add,
            Nat.sub_add_cancel hn_le, sub_self]
        exact (Set.infinite_univ.sdiff (Set.finite_singleton 0))
          ((Δinf - Polynomial.X ^ (M - n) * revΔ).roots.toFinset.finite_toSet.subset hsub)
      exact sub_eq_zero.mp hdiff_zero
    have h0 := congrArg (Polynomial.eval 0) heq
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (by omega : M - n ≠ 0), zero_mul] at h0
    exact hΔinf_0 h0
  omega

/-! ### Generic real projective frames -/

/-- Extending a nonzero `e₁ ∈ ℝ³` to `M ∈ GL₃(ℝ)` with column 1 equal to `e₁`. -/
theorem exists_gl3_col1 (e₁ : Fin 3 → ℝ) (he₁ : e₁ ≠ 0) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 3) ℝ, M.1.mulVec ![0, 1, 0] = e₁ := by
  by_cases h0 : e₁ 0 ≠ 0
  · let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, e₁ 0, 0; 1, e₁ 1, 0; 0, e₁ 2, 1]
    have hdet : A.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [A, h0]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet, ?_⟩
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · by_cases h1 : e₁ 1 ≠ 0
    · let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, e₁ 0, 0; 0, e₁ 1, 0; 0, e₁ 2, 1]
      have hdet : A.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [A, h1]
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet, ?_⟩
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have h2 : e₁ 2 ≠ 0 := fun h2 ↦ he₁ (funext fun i ↦ by
        fin_cases i <;> [exact not_not.mp h0; exact not_not.mp h1; exact h2])
      let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, e₁ 0, 0; 0, e₁ 1, 1; 0, e₁ 2, 0]
      have hdet : A.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [A, h2]
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet, ?_⟩
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- A generic real projective frame for the polar 1-form on a nodal plane curve `C`. -/
structure GenericPolarFrame (C : NodalPlaneCurve) where
  /-- Invertible real projective frame matrix `M ∈ GL₃(ℝ)`. -/
  M : Matrix.GeneralLinearGroup (Fin 3) ℝ
  /-- Curve polynomial `F₁` expressed in the new frame `M`. -/
  F₁ : MvPolynomial (Fin 3) ℝ
  hF₁_eq : F₁ = transformPoly M.1 C.F
  h010 : eval ![0, 1, 0] F₁ ≠ 0
  hinf_simple : ∀ y : ℂ, eval ![1, y, 0] (MvPolynomial.map (algebraMap ℝ ℂ) F₁) = 0 →
    eval ![1, y, 0] (pderiv 1 (MvPolynomial.map (algebraMap ℝ ℂ) F₁)) ≠ 0
  hnode_nonvert : ∀ v : Fin 3 → ℂ,
    IsSingularPoint (MvPolynomial.map (algebraMap ℝ ℂ) F₁) v → v ≠ 0 →
      eval v (pderiv 1 (pderiv 1 (MvPolynomial.map (algebraMap ℝ ℂ) F₁))) ≠ 0

/-- Every nodal plane curve admits a `GenericPolarFrame`. -/
theorem NodalPlaneCurve.exists_genericPolarFrame (C : NodalPlaneCurve) :
    Nonempty (GenericPolarFrame C) := by
  -- Nonzero `G` ensuring `F(e₁) ≠ 0` and `hessianQuad C.FC v_q (ofReal ∘ e₁) ≠ 0` at nodes.
  let singFin : Finset (ℙ ℂ (Fin 3 → ℂ)) := C.hfin_sing.toFinset
  have hrep : ∀ q : ℙ ℂ (Fin 3 → ℂ), ∃ v : Fin 3 → ℂ, ∃ hv : v ≠ 0,
      q = Projectivization.mk ℂ v hv := fun q ↦ by
    induction q using Projectivization.ind with | h v hv => exact ⟨v, hv, rfl⟩
  choose vq hvq hq_eq using hrep
  let hessPoly : ℙ ℂ (Fin 3 → ℂ) → MvPolynomial (Fin 3) ℂ := fun q ↦
    ∑ j : Fin 3, ∑ k : Fin 3,
      MvPolynomial.C (eval (vq q) (pderiv j (pderiv k C.FC))) * X j * X k
  have hhessPoly_eval : ∀ q (u : Fin 3 → ℂ),
      eval u (hessPoly q) = hessianQuad C.FC (vq q) u := fun q u ↦ by
    simp only [hessPoly, hessianQuad_def, hessianBilin_eq_sum, map_sum, map_mul, eval_C, eval_X]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hhessPoly_ne : ∀ q ∈ singFin, hessPoly q ≠ 0 := by
    intro q hq h0
    have hq_mem : q ∈ _root_.AlgebraicGeometry.projComplexSingularSet C.F :=
      C.hfin_sing.mem_toFinset.mp hq
    have hord := C.hord (vq q) (hvq q) (hq_eq q ▸ hq_mem)
    rw [← NodalPlaneCurve.FC_eq] at hord
    -- `IsOrdinaryNode` implies `hessianBilin C.FC (vq q)` cannot vanish identically on `ℂ³`.
    have hall : ∀ u : Fin 3 → ℂ, hessianQuad C.FC (vq q) u = 0 := fun u ↦ by
      rw [← hhessPoly_eval, h0, map_zero]
    have hbil0 : ∀ u w : Fin 3 → ℂ, hessianBilin C.FC (vq q) u w = 0 := fun u w ↦ by
      have h1 := hall (u + w)
      have hu := hall u
      have hw := hall w
      have hexp : hessianQuad C.FC (vq q) (u + w) =
          hessianQuad C.FC (vq q) u + 2 * hessianBilin C.FC (vq q) u w +
            hessianQuad C.FC (vq q) w := by
        simp only [hessianQuad_def, hessianBilin_eq_sum, Pi.add_apply]
        have hsym : ∑ j : Fin 3, ∑ k : Fin 3,
              w j * u k * eval (vq q) (pderiv j (pderiv k C.FC)) =
            ∑ j : Fin 3, ∑ k : Fin 3,
              u j * w k * eval (vq q) (pderiv j (pderiv k C.FC)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [pderiv_comm]; ring
        have hsp : ∑ j : Fin 3, ∑ k : Fin 3,
              (u j + w j) * (u k + w k) * eval (vq q) (pderiv j (pderiv k C.FC)) =
            (∑ j : Fin 3, ∑ k : Fin 3, u j * u k * eval (vq q) (pderiv j (pderiv k C.FC))) +
            (∑ j : Fin 3, ∑ k : Fin 3, u j * w k * eval (vq q) (pderiv j (pderiv k C.FC))) +
            (∑ j : Fin 3, ∑ k : Fin 3, w j * u k * eval (vq q) (pderiv j (pderiv k C.FC))) +
            (∑ j : Fin 3, ∑ k : Fin 3, w j * w k * eval (vq q) (pderiv j (pderiv k C.FC))) := by
          simp only [add_mul, mul_add, Finset.sum_add_distrib]
          ring
        rw [hsp, hsym]; ring
      rw [hexp, hu, hw] at h1
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left h2
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, vq q k ≠ 0 := by
      by_contra h; push Not at h; exact hvq q (funext h)
    let j : Fin 3 := if k = 0 then 1 else 0
    have hjk : j ≠ k := by fin_cases k <;> simp [j]
    let w₁ : Fin 3 → ℂ := Pi.single j 1
    have hker : ∀ i : Fin 3,
        ∑ m : Fin 3, eval (vq q) (pderiv i (pderiv m C.FC)) * w₁ m = 0 := by
      intro i
      have hb := hbil0 (Pi.single i 1) w₁
      simp only [hessianBilin_eq_sum] at hb
      rw [Finset.sum_eq_single i] at hb
      · simp only [Pi.single_eq_same, one_mul] at hb
        rw [← hb]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      · intro l _ hli; simp [Pi.single_eq_of_ne hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    obtain ⟨c, hc⟩ := hord.2 w₁ hker
    have hck : c * vq q k = 0 := by
      have := congr_fun hc k
      simpa [w₁, Pi.single_apply, hjk] using this.symm
    have hc0 : c = 0 := (mul_eq_zero.mp hck).resolve_right hk
    have hwj := congr_fun hc j
    simp [w₁, hc0] at hwj
  have hFC_ne : C.FC ≠ 0 := by
    intro h0
    let φ : ℂ → ℙ ℂ (Fin 3 → ℂ) := fun t ↦ Projectivization.mk ℂ ![t, 1, 0] (by
      intro h; exact one_ne_zero (α := ℂ) (by simpa using congr_fun h 1))
    have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
      have hc1 : c = 1 := by simpa using congr_fun hc 1
      simpa [hc1] using (congr_fun hc 0).symm
    have hsub : Set.range φ ⊆ _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
      rintro _ ⟨t, rfl⟩
      rw [_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF,
        ← NodalPlaneCurve.FC_eq, h0]
      exact ⟨by simp, fun k ↦ by simp⟩
    exact (Set.infinite_range_of_injective hφ_inj) (C.hfin_sing.subset hsub)
  let G : MvPolynomial (Fin 3) ℂ := C.FC * ∏ q ∈ singFin, hessPoly q
  have hG_ne : G ≠ 0 :=
    mul_ne_zero hFC_ne (Finset.prod_ne_zero_iff.mpr hhessPoly_ne)
  obtain ⟨e₁, he₁_G⟩ := exists_eval_ofReal_ne_zero hG_ne
  simp only [G, map_mul, map_prod] at he₁_G
  have he₁_FC : eval (Complex.ofRealHom ∘ e₁) C.FC ≠ 0 := left_ne_zero_of_mul he₁_G
  have he₁_hess : ∀ q ∈ singFin,
      hessianQuad C.FC (vq q) (Complex.ofRealHom ∘ e₁) ≠ 0 := fun q hq ↦ by
    have hprod := right_ne_zero_of_mul he₁_G
    rw [← hhessPoly_eval]
    exact Finset.prod_ne_zero_iff.mp hprod q hq
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ he₁_FC (by
    rw [h0]
    have hzero : Complex.ofRealHom ∘ (0 : Fin 3 → ℝ) = (0 : ℂ) • (0 : Fin 3 → ℂ) := by
      ext i; simp
    rw [hzero, isHomogeneous_eval_smul C.hFC, zero_pow (by have := C.hd; omega), zero_mul])
  obtain ⟨M₀, hM₀⟩ := exists_gl3_col1 e₁ he₁_ne
  let F₀ : MvPolynomial (Fin 3) ℝ := transformPoly M₀.1 C.F
  let F₀C : MvPolynomial (Fin 3) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) F₀
  have hF₀_hom : F₀.IsHomogeneous C.d := transformPoly_isHomogeneous M₀.1 C.hF
  have hF₀C_hom : F₀C.IsHomogeneous C.d := hF₀_hom.map _
  have hF₀_010 : eval ![0, 1, 0] F₀ ≠ 0 := fun h0 ↦ he₁_FC (by
    rw [NodalPlaneCurve.FC_eq, eval_map_ofReal_comp]
    rw [show F₀ = transformPoly M₀.1 C.F from rfl, eval_transformPoly, hM₀] at h0
    rw [h0, Complex.ofReal_zero])
  have hF₀C_010 : eval ![0, 1, 0] F₀C ≠ 0 := by
    have hvec : (![0, 1, 0] : Fin 3 → ℂ) = Complex.ofRealHom ∘ ![0, 1, 0] := by
      ext i; fin_cases i <;> simp
    rw [hvec, eval_map_ofReal_comp]
    exact Complex.ofReal_ne_zero.mpr hF₀_010
  let M₀C : Matrix.GeneralLinearGroup (Fin 3) ℂ :=
    Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) M₀
  have hF₀C_eq : F₀C = transformPoly M₀C.1 C.FC := by
    simp only [F₀C, F₀, NodalPlaneCurve.FC_eq, map_transformPoly]
    rfl
  have hfin_F₀C : {p : ℙ ℂ (Fin 3 → ℂ) | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
      p = Projectivization.mk ℂ v hv → IsSingularPoint F₀C v}.Finite := by
    let ψ : ℙ ℂ (Fin 3 → ℂ) → ℙ ℂ (Fin 3 → ℂ) :=
      fun p ↦ Projectivization.lift (fun v ↦ Projectivization.mk ℂ (M₀C.1.mulVec v.1) (by
        intro h0
        apply v.2
        have := congrArg M₀C⁻¹.1.mulVec h0
        rw [Matrix.mulVec_mulVec, show M₀C⁻¹.1 * M₀C.1 = 1 from M₀C.inv_mul,
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this))
        (fun a b t ht ↦ (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
          ⟨t, by rw [ht, Matrix.mulVec_smul]⟩) p
    have hψ_inj : Function.Injective ψ := fun p₁ p₂ h ↦ by
      induction p₁ using Projectivization.ind with | h v₁ hv₁ =>
      induction p₂ using Projectivization.ind with | h v₂ hv₂ =>
      simp only [ψ, Projectivization.lift_mk] at h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
      refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, ?_⟩
      have h1 := congrArg M₀C⁻¹.1.mulVec hc
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        show M₀C⁻¹.1 * M₀C.1 = 1 from M₀C.inv_mul, Matrix.one_mulVec] at h1
      exact h1
    have hsub : ψ '' {p : ℙ ℂ (Fin 3 → ℂ) | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
        p = Projectivization.mk ℂ v hv → IsSingularPoint F₀C v} ⊆
        _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
      rintro _ ⟨p, hp, rfl⟩
      induction p using Projectivization.ind with | h v hv =>
      simp only [ψ, Projectivization.lift_mk]
      rw [_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF, ← NodalPlaneCurve.FC_eq]
      have hs := hp v hv rfl
      rwa [hF₀C_eq, isSingularPoint_transformPoly_iff] at hs
    exact (C.hfin_sing.subset hsub).of_finite_image hψ_inj.injOn
  have hdisc_ne : discPoly F₀C C.d ≠ 0 :=
    discPoly_ne_zero hF₀C_hom hF₀C_010 hfin_F₀C
  obtain ⟨x_star, -, hx_star⟩ := exists_real_not_mem_and_eval_ne_zero Set.finite_empty hdisc_ne
  let Bmat : Matrix (Fin 3) (Fin 3) ℝ := !![x_star, 0, 1; 0, 1, 0; 1, 0, 0]
  have hBdet : Bmat.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [Bmat]
  let B : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Bmat hBdet
  let M : Matrix.GeneralLinearGroup (Fin 3) ℝ := M₀ * B
  let F₁ : MvPolynomial (Fin 3) ℝ := transformPoly M.1 C.F
  have hF₁_from_F₀ : F₁ = transformPoly B.1 F₀ := by
    simp only [F₁, F₀, M, Units.val_mul, transformPoly_comp]
  have hB_010 : B.1.mulVec ![0, 1, 0] = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [B, Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hM_010 : M.1.mulVec ![0, 1, 0] = e₁ := by
    change (M₀.1 * B.1).mulVec ![0, 1, 0] = e₁
    rw [← Matrix.mulVec_mulVec, hB_010, hM₀]
  refine ⟨⟨M, F₁, rfl, ?_, ?_, ?_⟩⟩
  · rw [hF₁_from_F₀, eval_transformPoly, hB_010]; exact hF₀_010
  · intro y hy0 hy1
    let BC : Matrix (Fin 3) (Fin 3) ℂ := B.1.map (algebraMap ℝ ℂ)
    have hBC_val : BC = Bmat.map (algebraMap ℝ ℂ) := rfl
    have hF₁C_eq : MvPolynomial.map (algebraMap ℝ ℂ) F₁ = transformPoly BC F₀C := by
      simp only [hF₁_from_F₀, F₀C, map_transformPoly, BC]
    have hBC_1y0 : BC.mulVec ![1, y, 0] = ![(x_star : ℂ), y, 1] := by
      ext i; fin_cases i <;> simp [BC, B, Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h0' : eval ![(x_star : ℂ), y, 1] F₀C = 0 := by
      rwa [hF₁C_eq, eval_transformPoly, hBC_1y0] at hy0
    have h1' : eval ![(x_star : ℂ), y, 1] (pderiv 1 F₀C) = 0 := by
      rw [hF₁C_eq, pderiv_transformPoly, map_sum, Fin.sum_univ_three] at hy1
      simp only [map_mul, eval_C, eval_transformPoly, hBC_1y0] at hy1
      rw [hBC_val] at hy1; simpa [Bmat] using hy1
    rw [eval_discPoly C.hd hF₀C_hom hF₀C_010 (x_star : ℂ)] at hx_star
    let f := (monicBivar F₀C).map (Polynomial.evalRingHom (x_star : ℂ))
    have hf_ne : f ≠ 0 := ((monicBivar_monic_and_natDegree hF₀C_hom hF₀C_010).1.map _).ne_zero
    have hy_root : y ∈ f.roots := by
      rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def, eval_map_monicBivar, h0', mul_zero]
    have hy_der : f.derivative.eval y = 0 := by
      rw [Polynomial.derivative_map, eval_map_monicBivar_derivative, h1', mul_zero]
    exact hx_star (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨y, hy_root, hy_der⟩))
  · intro v hsing hv
    let MC : Matrix.GeneralLinearGroup (Fin 3) ℂ :=
      Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) M
    have hF₁C_eq : MvPolynomial.map (algebraMap ℝ ℂ) F₁ = transformPoly MC.1 C.FC := by
      simp only [F₁, NodalPlaneCurve.FC_eq, map_transformPoly]; rfl
    have hsing_C : IsSingularPoint C.FC (MC.1.mulVec v) := by
      rwa [hF₁C_eq, isSingularPoint_transformPoly_iff] at hsing
    have hMv_ne : MC.1.mulVec v ≠ 0 := fun h0 ↦ hv (by
      have := congrArg MC⁻¹.1.mulVec h0
      rwa [Matrix.mulVec_mulVec, show MC⁻¹.1 * MC.1 = 1 from MC.inv_mul,
        Matrix.one_mulVec, Matrix.mulVec_zero] at this)
    let q : ℙ ℂ (Fin 3 → ℂ) := Projectivization.mk ℂ (MC.1.mulVec v) hMv_ne
    have hq_mem : q ∈ singFin := by
      rw [C.hfin_sing.mem_toFinset, _root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF]
      rwa [← NodalPlaneCurve.FC_eq]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (hq_eq q)
    have hc_ne : c ≠ 0 := fun h0 ↦ hMv_ne (by rw [← hc, h0, zero_smul])
    have hpd11 : eval v (pderiv 1 (pderiv 1 (MvPolynomial.map (algebraMap ℝ ℂ) F₁))) =
        hessianQuad (MvPolynomial.map (algebraMap ℝ ℂ) F₁) v ![0, 1, 0] := by
      simp only [hessianQuad_def, hessianBilin_def, firstPolar_def, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, map_one,
        zero_mul, one_mul, zero_add, add_zero]
    rw [hpd11, hF₁C_eq, hessianQuad_transformPoly]
    have hMC_010 : MC.1.mulVec ![0, 1, 0] = Complex.ofRealHom ∘ e₁ := by
      have hvec : (![0, 1, 0] : Fin 3 → ℂ) = Complex.ofRealHom ∘ ![0, 1, 0] := by
        ext i; fin_cases i <;> simp
      rw [hvec]
      ext i
      simp only [MC, Matrix.GeneralLinearGroup.map, Function.comp_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      have hrow := congr_fun hM_010 i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hrow
      rw [← hrow]; simp [Matrix.map_apply]
    rw [hMC_010, ← hc, hessianQuad_smul_left C.hFC]
    exact mul_ne_zero (pow_ne_zero _ hc_ne) (he₁_hess q hq_mem)

/-- A generic real projective frame for the secant 1-form on `C`, whose reference line `{w₁ = 0}`
avoids a given finite set `S`, avoids `[1 : 0 : 0]` and `[0 : 0 : 1]` on the curve, and meets `C`
transversely at `d` distinct points. -/
structure GenericSecantFrame (C : NodalPlaneCurve) (S : Set (ℙ ℂ (Fin 3 → ℂ))) where
  /-- Invertible real projective frame matrix `M ∈ GL₃(ℝ)`. -/
  M : Matrix.GeneralLinearGroup (Fin 3) ℝ
  /-- Curve polynomial `F₂` expressed in the new frame `M`. -/
  F₂ : MvPolynomial (Fin 3) ℝ
  hF₂_eq : F₂ = transformPoly M.1 C.F
  h001 : eval ![0, 0, 1] F₂ ≠ 0
  h100 : eval ![1, 0, 0] F₂ ≠ 0
  havoids : ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ ((M.1.map (algebraMap ℝ ℂ)).mulVec v) (by
      intro h0; apply hv
      let MC := Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) M
      have h1 : MC.1.mulVec v = 0 := h0
      have h2 := congrArg MC⁻¹.1.mulVec h1
      rwa [Matrix.mulVec_mulVec, show MC⁻¹.1 * MC.1 = 1 from MC.inv_mul,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h2) ∈ S → v 1 ≠ 0
  hL0_simple : ∀ y : ℂ, eval ![1, 0, y] (MvPolynomial.map (algebraMap ℝ ℂ) F₂) = 0 →
    eval ![1, 0, y] (pderiv 2 (MvPolynomial.map (algebraMap ℝ ℂ) F₂)) ≠ 0

/-- Every nodal plane curve admits a `GenericSecantFrame` avoiding any given finite set `S`. -/
theorem NodalPlaneCurve.exists_genericSecantFrame (C : NodalPlaneCurve)
    {S : Set (ℙ ℂ (Fin 3 → ℂ))} (hS : S.Finite) :
    Nonempty (GenericSecantFrame C S) := by
  obtain ⟨P⟩ := C.exists_genericPolarFrame
  let PF₁C := MvPolynomial.map (algebraMap ℝ ℂ) P.F₁
  have hPF₁_hom : P.F₁.IsHomogeneous C.d := by
    rw [P.hF₁_eq]; exact transformPoly_isHomogeneous P.M.1 C.hF
  have hPF₁C_hom : PF₁C.IsHomogeneous C.d := hPF₁_hom.map _
  have hPF₁C_010 : eval ![0, 1, 0] PF₁C ≠ 0 := by
    have hvec : (![0, 1, 0] : Fin 3 → ℂ) = Complex.ofRealHom ∘ ![0, 1, 0] := by
      ext i; fin_cases i <;> simp
    rw [hvec, eval_map_ofReal_comp]
    exact Complex.ofReal_ne_zero.mpr P.h010
  -- Shift `X₁ ↦ X₁ + y₀ X₂` so `F₁(0, 0, 1) ≠ 0`, guaranteeing `F₁(x, 0, 1) ≢ 0`.
  let yPoly : Polynomial ℂ := (monicBivar PF₁C).map (Polynomial.evalRingHom 0)
  have hyPoly_ne : yPoly ≠ 0 :=
    ((monicBivar_monic_and_natDegree hPF₁C_hom hPF₁C_010).1.map _).ne_zero
  obtain ⟨y₀, -, hy₀_eval⟩ :=
    exists_real_not_mem_and_eval_ne_zero Set.finite_empty hyPoly_ne
  let Umat : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, y₀; 0, 0, 1]
  have hUdet : Umat.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [Umat]
  let U : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Umat hUdet
  let M₁ : Matrix.GeneralLinearGroup (Fin 3) ℝ := P.M * U
  let F₁ : MvPolynomial (Fin 3) ℝ := transformPoly M₁.1 C.F
  let F₁C : MvPolynomial (Fin 3) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) F₁
  let M₁C := Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) M₁
  have hF₁_from_P : F₁ = transformPoly U.1 P.F₁ := by
    simp only [F₁, P.hF₁_eq, M₁, Units.val_mul, transformPoly_comp]
  have hF₁C_010 : eval ![0, 1, 0] F₁C ≠ 0 := by
    have hU010 : (U.1.map (algebraMap ℝ ℂ)).mulVec ![0, 1, 0] = ![0, 1, 0] := by
      ext i; fin_cases i <;> simp [U, Umat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have : F₁C = transformPoly (U.1.map (algebraMap ℝ ℂ)) PF₁C := by
      simp only [F₁C, PF₁C, hF₁_from_P, map_transformPoly]
    rwa [this, eval_transformPoly, hU010]
  let linePoly : Polynomial ℂ := (bivarPoly F₁C).eval 0
  have hline_ne : linePoly ≠ 0 := by
    intro h0
    have hev : linePoly.eval 0 = eval ![0, 0, 1] F₁C := by
      rw [← eval_C_bivarPoly_eval]; simp [linePoly]
    have hU001 : (U.1.map (algebraMap ℝ ℂ)).mulVec ![0, 0, 1] = ![0, (y₀ : ℂ), 1] := by
      ext i; fin_cases i <;> simp [U, Umat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hF1U : F₁C = transformPoly (U.1.map (algebraMap ℝ ℂ)) PF₁C := by
      simp only [F₁C, PF₁C, hF₁_from_P, map_transformPoly]
    rw [hF1U, eval_transformPoly, hU001, h0, Polynomial.eval_zero] at hev
    rw [eval_map_monicBivar, ← hev, mul_zero] at hy₀_eval
    exact hy₀_eval rfl
  -- Shear `X₀ ↦ X₀ - b X₁` so `[0:1:0]` avoids `S` and `F'`, then choose real `x_star`.
  have hrep : ∀ q : ℙ ℂ (Fin 3 → ℂ), ∃ v : Fin 3 → ℂ, ∃ hv : v ≠ 0,
      q = Projectivization.mk ℂ v hv := fun q ↦ by
    induction q using Projectivization.ind with | h v hv => exact ⟨v, hv, rfl⟩
  choose vS hvS hS_eq using hrep
  let u1 : ℙ ℂ (Fin 3 → ℂ) → Fin 3 → ℂ := fun q ↦ M₁C⁻¹.1.mulVec (vS q)
  have hu1_ne : ∀ q, u1 q ≠ 0 := fun q h0 ↦ hvS q (by
    have := congrArg M₁C.1.mulVec h0
    simpa [u1, Matrix.mulVec_mulVec] using this)
  let bad_b : Set ℝ := (fun q ↦ (-(u1 q 0 / u1 q 1)).re) '' S
  have hbad_b_fin : bad_b.Finite := hS.image _
  let poly_b : Polynomial ℂ :=
    MvPolynomial.aeval (![-Polynomial.X, 1, 0] : Fin 3 → Polynomial ℂ) F₁C
  have hpoly_b_ne : poly_b ≠ 0 := by
    intro h0
    have hval : poly_b.eval 0 = eval ![0, 1, 0] F₁C := by
      simp only [poly_b]
      induction F₁C using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp only [map_mul, aeval_X, Polynomial.eval_mul, hp]; fin_cases i <;> simp
    rw [h0, Polynomial.eval_zero] at hval
    exact hF₁C_010 hval.symm
  obtain ⟨b, hb_not_mem, hb_eval⟩ := exists_real_not_mem_and_eval_ne_zero hbad_b_fin hpoly_b_ne
  let Tmat : Matrix (Fin 3) (Fin 3) ℝ := !![1, -b, 0; 0, 1, 0; 0, 0, 1]
  have hTdet : Tmat.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [Tmat]
  let T : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Tmat hTdet
  let M' : Matrix.GeneralLinearGroup (Fin 3) ℝ := M₁ * T
  let F' : MvPolynomial (Fin 3) ℝ := transformPoly M'.1 C.F
  let F'C : MvPolynomial (Fin 3) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) F'
  let M'C := Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) M'
  have hF'_from_F₁ : F' = transformPoly T.1 F₁ := by
    simp only [F', F₁, M', Units.val_mul, transformPoly_comp]
  have hF'_hom : F'.IsHomogeneous C.d := transformPoly_isHomogeneous M'.1 C.hF
  have hF'C_hom : F'C.IsHomogeneous C.d := hF'_hom.map _
  have hF'C_eq : F'C = transformPoly M'C.1 C.FC := by
    simp only [F'C, F', NodalPlaneCurve.FC_eq, map_transformPoly]; rfl
  have hF'C_010 : eval ![0, 1, 0] F'C ≠ 0 := by
    have hT010 : (T.1.map (algebraMap ℝ ℂ)).mulVec ![0, 1, 0] = ![-(b : ℂ), 1, 0] := by
      ext i; fin_cases i <;> simp [T, Tmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hval : eval ![0, 1, 0] F'C = poly_b.eval (b : ℂ) := by
      rw [show F'C = transformPoly (T.1.map (algebraMap ℝ ℂ)) F₁C by
        simp only [F'C, F₁C, hF'_from_F₁, map_transformPoly]]
      rw [eval_transformPoly, hT010]
      simp only [poly_b]
      induction F₁C using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, hp]
        fin_cases i <;> simp
    rw [hval]; exact hb_eval
  have hF'_010 : eval ![0, 1, 0] F' ≠ 0 := fun h0 ↦ hF'C_010 (by
    have hvec : (![0, 1, 0] : Fin 3 → ℂ) = Complex.ofRealHom ∘ ![0, 1, 0] := by
      ext i; fin_cases i <;> simp
    rw [hvec, eval_map_ofReal_comp, h0, Complex.ofReal_zero])
  have hfin_F'C : {p : ℙ ℂ (Fin 3 → ℂ) | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
      p = Projectivization.mk ℂ v hv → IsSingularPoint F'C v}.Finite := by
    let ψ : ℙ ℂ (Fin 3 → ℂ) → ℙ ℂ (Fin 3 → ℂ) :=
      fun p ↦ Projectivization.lift (fun v ↦ Projectivization.mk ℂ (M'C.1.mulVec v.1) (by
        intro h0; apply v.2
        have h1 := congrArg M'C⁻¹.1.mulVec h0
        rwa [Matrix.mulVec_mulVec, show M'C⁻¹.1 * M'C.1 = 1 from M'C.inv_mul,
          Matrix.one_mulVec, Matrix.mulVec_zero] at h1))
        (fun a b t ht ↦ (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
          ⟨t, by rw [ht, Matrix.mulVec_smul]⟩) p
    have hψ_inj : Function.Injective ψ := fun p₁ p₂ h ↦ by
      induction p₁ using Projectivization.ind with | h v₁ hv₁ =>
      induction p₂ using Projectivization.ind with | h v₂ hv₂ =>
      simp only [ψ, Projectivization.lift_mk] at h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
      refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, ?_⟩
      have h1 := congrArg M'C⁻¹.1.mulVec hc
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        show M'C⁻¹.1 * M'C.1 = 1 from M'C.inv_mul, Matrix.one_mulVec] at h1
      exact h1
    have hsub : ψ '' {p : ℙ ℂ (Fin 3 → ℂ) | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
        p = Projectivization.mk ℂ v hv → IsSingularPoint F'C v} ⊆
        _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
      rintro _ ⟨p, hp, rfl⟩
      induction p using Projectivization.ind with | h v hv =>
      simp only [ψ, Projectivization.lift_mk]
      rw [_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF, ← NodalPlaneCurve.FC_eq]
      have hs := hp v hv rfl
      rwa [hF'C_eq, isSingularPoint_transformPoly_iff] at hs
    exact (C.hfin_sing.subset hsub).of_finite_image hψ_inj.injOn
  have hdisc'_ne : discPoly F'C C.d ≠ 0 := discPoly_ne_zero hF'C_hom hF'C_010 hfin_F'C
  let u2 : ℙ ℂ (Fin 3 → ℂ) → Fin 3 → ℂ := fun q ↦ M'C⁻¹.1.mulVec (vS q)
  have hu2_rel : ∀ q, u2 q = ![u1 q 0 + (b : ℂ) * u1 q 1, u1 q 1, u1 q 2] := fun q ↦ by
    have hTinv :
        (T.1.map (algebraMap ℝ ℂ)).mulVec ![u1 q 0 + (b : ℂ) * u1 q 1, u1 q 1, u1 q 2] =
          u1 q := by
      ext i; fin_cases i <;> simp [T, Tmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hM'C_val : M'C.1 = M₁C.1 * (T.1.map (algebraMap ℝ ℂ)) := by simp [M'C, M₁C, M']
    have h1 : M'C.1.mulVec ![u1 q 0 + (b : ℂ) * u1 q 1, u1 q 1, u1 q 2] = vS q := by
      rw [hM'C_val, ← Matrix.mulVec_mulVec, hTinv, Matrix.mulVec_mulVec,
        show M₁C.1 * M₁C⁻¹.1 = 1 from M₁C.mul_inv, Matrix.one_mulVec]
    have h2 := congrArg M'C⁻¹.1.mulVec h1
    rw [Matrix.mulVec_mulVec, show M'C⁻¹.1 * M'C.1 = 1 from M'C.inv_mul,
      Matrix.one_mulVec] at h2
    exact h2.symm
  let bad_x : Set ℝ := (fun q ↦ (u2 q 0 / u2 q 2).re) '' S
  have hbad_x_fin : bad_x.Finite := hS.image _
  obtain ⟨x_star, hx_not_mem, hx_eval⟩ := exists_real_not_mem_and_eval_ne_zero hbad_x_fin
    (mul_ne_zero hdisc'_ne hline_ne)
  have hx_disc : (discPoly F'C C.d).eval (x_star : ℂ) ≠ 0 :=
    left_ne_zero_of_mul (by simpa using hx_eval)
  have hx_line : linePoly.eval (x_star : ℂ) ≠ 0 :=
    right_ne_zero_of_mul (by simpa using hx_eval)
  let B₂mat : Matrix (Fin 3) (Fin 3) ℝ := !![x_star, 1, 0; 0, 0, 1; 1, 0, 0]
  have hB₂det : B₂mat.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [B₂mat]
  let B₂ : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero B₂mat hB₂det
  let M₂ : Matrix.GeneralLinearGroup (Fin 3) ℝ := M' * B₂
  let F₂ : MvPolynomial (Fin 3) ℝ := transformPoly M₂.1 C.F
  have hF₂_from_F' : F₂ = transformPoly B₂.1 F' := by
    simp only [F₂, F', M₂, Units.val_mul, transformPoly_comp]
  have hB₂_001 : B₂.1.mulVec ![0, 0, 1] = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [B₂, B₂mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hB₂_100 : B₂.1.mulVec ![1, 0, 0] = ![x_star, 0, 1] := by
    ext i; fin_cases i <;> simp [B₂, B₂mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨⟨M₂, F₂, rfl, ?_, ?_, ?_, ?_⟩⟩
  · rw [hF₂_from_F', eval_transformPoly, hB₂_001]; exact hF'_010
  · rw [hF₂_from_F', eval_transformPoly, hB₂_100, hF'_from_F₁, eval_transformPoly]
    have hT_x01 : T.1.mulVec ![x_star, 0, 1] = ![x_star, 0, 1] := by
      ext i; fin_cases i <;> simp [T, Tmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hT_x01]
    intro h0; apply hx_line
    have hvec : ![(x_star : ℂ), 0, 1] = Complex.ofRealHom ∘ ![x_star, 0, 1] := by
      ext i; fin_cases i <;> simp
    have : linePoly.eval (x_star : ℂ) = eval ![(x_star : ℂ), 0, 1] F₁C := by
      rw [← eval_C_bivarPoly_eval]; simp [linePoly]
    rw [this, hvec, eval_map_ofReal_comp, h0, Complex.ofReal_zero]
  · intro v hv hmem hv1
    let M₂C := Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) M₂
    let q := Projectivization.mk ℂ ((M₂.1.map (algebraMap ℝ ℂ)).mulVec v) (by
      intro h0; apply hv
      have h1 : M₂C.1.mulVec v = 0 := h0
      have h2 := congrArg M₂C⁻¹.1.mulVec h1
      rwa [Matrix.mulVec_mulVec, show M₂C⁻¹.1 * M₂C.1 = 1 from M₂C.inv_mul,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h2)
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (hS_eq q)
    have hc_ne : c ≠ 0 := fun h0 ↦ hv (by
      rw [h0, zero_smul] at hc
      have h1 : M₂C.1.mulVec v = 0 := hc.symm
      have h2 := congrArg M₂C⁻¹.1.mulVec h1
      rwa [Matrix.mulVec_mulVec, show M₂C⁻¹.1 * M₂C.1 = 1 from M₂C.inv_mul,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h2)
    have hrel : (B₂mat.map (algebraMap ℝ ℂ)).mulVec v = c • u2 q := by
      have hM₂C_eq :
          M₂.1.map (algebraMap ℝ ℂ) = M'C.1 * (B₂mat.map (algebraMap ℝ ℂ)) := by
        change (M'.1 * B₂mat).map (algebraMap ℝ ℂ) =
          M'.1.map (algebraMap ℝ ℂ) * B₂mat.map (algebraMap ℝ ℂ)
        exact Matrix.map_mul
      have h1 : M'C.1.mulVec ((B₂mat.map (algebraMap ℝ ℂ)).mulVec v) = c • vS q := by
        rw [Matrix.mulVec_mulVec, ← hM₂C_eq]; exact hc.symm
      have h2 := congrArg M'C⁻¹.1.mulVec h1
      rw [Matrix.mulVec_mulVec, show M'C⁻¹.1 * M'C.1 = 1 from M'C.inv_mul,
        Matrix.one_mulVec, Matrix.mulVec_smul] at h2
      exact h2
    have h0 : (x_star : ℂ) * v 0 = c * u2 q 0 := by
      have := congr_fun hrel 0
      simpa [B₂mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv1] using this
    have h2 : v 0 = c * u2 q 2 := by
      have := congr_fun hrel 2
      simpa [B₂mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have heq : c * (u2 q 0 - (x_star : ℂ) * u2 q 2) = 0 := by
      linear_combination -h0 + (x_star : ℂ) * h2
    have hu2_rel0 : u2 q 0 = (x_star : ℂ) * u2 q 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hc_ne)
    by_cases hu2_2 : u2 q 2 = 0
    · rw [hu2_2, mul_zero] at hu2_rel0
      have hu2_eq := hu2_rel q
      have hu1_2 : u1 q 2 = 0 := by simpa [hu2_eq] using hu2_2
      have hu1_01 : u1 q 0 + (b : ℂ) * u1 q 1 = 0 := by simpa [hu2_eq] using hu2_rel0
      by_cases hu1_1 : u1 q 1 = 0
      · rw [hu1_1, mul_zero, add_zero] at hu1_01
        exact hu1_ne q (funext fun i ↦ by fin_cases i <;> [exact hu1_01; exact hu1_1; exact hu1_2])
      · have hb_eq : (b : ℂ) = -(u1 q 0 / u1 q 1) := by
          field_simp [hu1_1]; linear_combination hu1_01
        exact hb_not_mem ⟨q, hmem, (by simpa using congrArg Complex.re hb_eq : b = _).symm⟩
    · have hx_eq : (x_star : ℂ) = u2 q 0 / u2 q 2 := by
        field_simp [hu2_2]; linear_combination -hu2_rel0
      exact hx_not_mem ⟨q, hmem, (by simpa using congrArg Complex.re hx_eq : x_star = _).symm⟩
  · intro y hy0 hy2
    let B₂C : Matrix (Fin 3) (Fin 3) ℂ := B₂.1.map (algebraMap ℝ ℂ)
    have hB₂C_val : B₂C = B₂mat.map (algebraMap ℝ ℂ) := rfl
    have hF₂C_eq : MvPolynomial.map (algebraMap ℝ ℂ) F₂ = transformPoly B₂C F'C := by
      simp only [hF₂_from_F', F'C, map_transformPoly, B₂C]
    have hB₂C_10y : B₂C.mulVec ![1, 0, y] = ![(x_star : ℂ), y, 1] := by
      ext i; fin_cases i <;> simp [B₂C, B₂, B₂mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h0' : eval ![(x_star : ℂ), y, 1] F'C = 0 := by
      rwa [hF₂C_eq, eval_transformPoly, hB₂C_10y] at hy0
    have h1' : eval ![(x_star : ℂ), y, 1] (pderiv 1 F'C) = 0 := by
      rw [hF₂C_eq, pderiv_transformPoly, map_sum, Fin.sum_univ_three] at hy2
      simp only [map_mul, eval_C, eval_transformPoly, hB₂C_10y] at hy2
      rw [hB₂C_val] at hy2; simpa [B₂mat] using hy2
    rw [eval_discPoly C.hd hF'C_hom hF'C_010 (x_star : ℂ)] at hx_disc
    let f := (monicBivar F'C).map (Polynomial.evalRingHom (x_star : ℂ))
    have hf_ne : f ≠ 0 := ((monicBivar_monic_and_natDegree hF'C_hom hF'C_010).1.map _).ne_zero
    have hy_root : y ∈ f.roots := by
      rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def, eval_map_monicBivar, h0', mul_zero]
    have hy_der : f.derivative.eval y = 0 := by
      rw [Polynomial.derivative_map, eval_map_monicBivar_derivative, h1', mul_zero]
    exact hx_disc (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨y, hy_root, hy_der⟩))

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
