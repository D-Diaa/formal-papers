module

public import PaperLib.Analysis.Polynomial.PolarDerivative
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import PaperLib.Analysis.Complex.GraceWalshSzego.LaguerreDisk
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Symmetric Multiaffine Polynomials and Grace–Walsh–Szegő on Open Disks

This module develops multiaffine multivariate polynomials `MvPolynomial.IsMultiaffine`, the
diagonal univariate specialization `MvPolynomial.diagPoly`, the diagonal polar-derivative identity
`MvPolynomial.C_mul_diagPoly_bind₁_snoc`, and the open-disk Grace–Walsh–Szegő theorem
(`MvPolynomial.eval_ne_zero_of_diag_ne_zero_ball`, finite-type and shifted-disk corollaries, and
sharpness witnesses).

## Main declarations

* `MvPolynomial.IsMultiaffine`, `MvPolynomial.isMultiaffine_def`, `MvPolynomial.isMultiaffine_iff`,
  `MvPolynomial.eq_add_X_mul_pderiv_of_degreeOf_le_one`,
  `MvPolynomial.degreeOf_pderiv_self_eq_zero_of_le_one`.
* `MvPolynomial.diagPoly`, `MvPolynomial.diagPoly_def`, `MvPolynomial.eval_diagPoly`,
  `MvPolynomial.diagPoly_natDegree_le`, `MvPolynomial.diagPoly_natDegree_fin_le_of_isMultiaffine`,
  `MvPolynomial.derivative_diagPoly_eq_sum`, `MvPolynomial.derivative_diagPoly_of_isSymmetric`.
* `MvPolynomial.isSymmetric_bind₁_snoc`, `MvPolynomial.isMultiaffine_bind₁_snoc`,
  `MvPolynomial.eval_bind₁_snoc`, `MvPolynomial.C_mul_diagPoly_bind₁_snoc`.
* `MvPolynomial.eval_ne_zero_of_diag_ne_zero_ball`, `MvPolynomial.eval_ne_zero_ball_iff_diag`,
  `MvPolynomial.eval_ne_zero_of_diag_ne_zero_ball_of_fintype`,
  `MvPolynomial.eval_ne_zero_of_diag_ne_zero_metricBall`.
* Witnesses: `MvPolynomial.graceWalshSzego_witness_finTwo`,
  `MvPolynomial.not_graceWalshSzego_without_isSymmetric_witness`,
  `MvPolynomial.not_graceWalshSzego_without_isMultiaffine_witness`.
-/

@[expose] public section

namespace MvPolynomial

section Multiaffine

variable {σ τ R : Type*}

/-- A multivariate polynomial `P : MvPolynomial σ R` is *multiaffine* if every variable `i : σ`
appears with degree at most `1` (`P.degreeOf i ≤ 1`). -/
def IsMultiaffine [CommSemiring R] (P : MvPolynomial σ R) : Prop :=
  ∀ i : σ, P.degreeOf i ≤ 1

/-- Definitional equality for `MvPolynomial.IsMultiaffine`. -/
theorem isMultiaffine_def [CommSemiring R] (P : MvPolynomial σ R) :
    P.IsMultiaffine = ∀ i : σ, P.degreeOf i ≤ 1 := rfl

/-- Unfolding equivalence for `MvPolynomial.IsMultiaffine`. -/
@[grind =]
theorem isMultiaffine_iff [CommSemiring R] {P : MvPolynomial σ R} :
    P.IsMultiaffine ↔ ∀ i : σ, P.degreeOf i ≤ 1 := Iff.rfl

@[simp] theorem isMultiaffine_zero [CommSemiring R] :
    (0 : MvPolynomial σ R).IsMultiaffine := fun i ↦ by simp

@[simp] theorem isMultiaffine_one [CommSemiring R] :
    (1 : MvPolynomial σ R).IsMultiaffine := fun i ↦ by simp

@[simp] theorem isMultiaffine_C [CommSemiring R] (a : R) :
    (C a : MvPolynomial σ R).IsMultiaffine := fun i ↦ by simp

@[simp] theorem isMultiaffine_X [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).IsMultiaffine := fun j ↦ by
  classical
  by_cases hji : j = i
  · subst hji; simpa using degreeOf_mul_X_self j (1 : MvPolynomial σ R)
  · rw [degreeOf_X_of_ne hji]; exact Nat.zero_le 1

theorem IsMultiaffine.add [CommSemiring R] {P Q : MvPolynomial σ R} (hP : P.IsMultiaffine)
    (hQ : Q.IsMultiaffine) : (P + Q).IsMultiaffine := fun i ↦
  (degreeOf_add_le i P Q).trans (max_le (hP i) (hQ i))

theorem IsMultiaffine.neg [CommRing R] {P : MvPolynomial σ R} (hP : P.IsMultiaffine) :
    (-P).IsMultiaffine := fun i ↦ by
  have hsupp : (-P).support = P.support := by
    ext m
    simp [mem_support_iff]
  rw [degreeOf_eq_sup, hsupp, ← degreeOf_eq_sup]
  exact hP i

theorem IsMultiaffine.sub [CommRing R] {P Q : MvPolynomial σ R} (hP : P.IsMultiaffine)
    (hQ : Q.IsMultiaffine) : (P - Q).IsMultiaffine := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

theorem IsMultiaffine.smul [CommSemiring R] (a : R) {P : MvPolynomial σ R} (hP : P.IsMultiaffine) :
    (a • P).IsMultiaffine := by
  rw [smul_eq_C_mul]
  exact fun i ↦ (degreeOf_C_mul_le P i a).trans (hP i)

theorem IsMultiaffine.C_mul [CommSemiring R] (a : R) {P : MvPolynomial σ R} (hP : P.IsMultiaffine) :
    (C a * P).IsMultiaffine := fun i ↦ (degreeOf_C_mul_le P i a).trans (hP i)

theorem IsMultiaffine.rename [CommSemiring R] {P : MvPolynomial σ R} (hP : P.IsMultiaffine)
    {f : σ → τ} (hf : Function.Injective f) : (rename f P).IsMultiaffine := by
  classical
  intro j
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (by rwa [support_rename_of_injective hf] at hm)
  by_cases hj : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [Finsupp.mapDomain_apply_of_injective hf]
    exact (monomial_le_degreeOf i hs).trans (hP i)
  · rw [Finsupp.mapDomain_of_notMem_range s j (by rintro ⟨i, hi⟩; exact hj ⟨i, hi⟩)]
    exact Nat.zero_le 1

theorem isMultiaffine_rename_iff [CommSemiring R] (P : MvPolynomial σ R) (e : σ ≃ τ) :
    (rename e P).IsMultiaffine ↔ P.IsMultiaffine :=
  ⟨fun h ↦ by simpa [rename_rename] using h.rename e.symm.injective, fun h ↦ h.rename e.injective⟩

theorem IsMultiaffine.pderiv [CommSemiring R] {P : MvPolynomial σ R} (hP : P.IsMultiaffine)
    (j : σ) : (pderiv j P).IsMultiaffine := by
  classical
  intro i
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hms := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  have hle : m i ≤ (m + Finsupp.single j 1 : σ →₀ ℕ) i := by
    simp only [Finsupp.coe_add, Pi.add_apply]; exact Nat.le_add_right _ _
  exact hle.trans (hms.trans (hP i))

/-- A multiaffine polynomial over a finite index type `σ` has total degree at most
`Fintype.card σ`. -/
theorem totalDegree_le_of_isMultiaffine [Fintype σ] [CommSemiring R] {P : MvPolynomial σ R}
    (hP : P.IsMultiaffine) : P.totalDegree ≤ Fintype.card σ := by
  refine Finset.sup_le fun m hm ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  have hle : ∑ i : σ, m i ≤ ∑ _i : σ, 1 :=
    Finset.sum_le_sum fun i _ ↦ (monomial_le_degreeOf i hm).trans (hP i)
  simpa using hle

private lemma coeff_bind₁_update_zero [CommSemiring R] [DecidableEq σ] (i : σ)
    (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (bind₁ (Function.update X i 0) P).coeff m = if m i = 0 then P.coeff m else 0 := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have h1 : (bind₁ (Function.update (X : σ → MvPolynomial σ R) i 0) (p + q)).coeff m =
        (bind₁ (Function.update X i 0) p).coeff m +
          (bind₁ (Function.update X i 0) q).coeff m := by
      rw [map_add]; rfl
    have h2 : (p + q).coeff m = p.coeff m + q.coeff m := rfl
    rw [h1, h2, hp, hq]
    split_ifs <;> simp
  | monomial s c =>
    rw [bind₁, aeval_monomial, algebraMap_eq, C_mul', coeff_smul, smul_eq_mul]
    by_cases hs : s i = 0
    · have hprod : s.prod (fun j k ↦ (Function.update (X : σ → MvPolynomial σ R) i 0 j) ^ k) =
          monomial s 1 := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := fun h ↦ Finsupp.mem_support_iff.mp hj (h ▸ hs)
        simp [Function.update_of_ne hji]
      rw [hprod, coeff_monomial, coeff_monomial]
      by_cases h1 : s = m
      · subst h1; simp [hs]
      · simp [h1]
    · have hmem : i ∈ s.support := Finsupp.mem_support_iff.mpr hs
      have hprod :
          s.prod (fun j k ↦ (Function.update (X : σ → MvPolynomial σ R) i 0 j) ^ k) = 0 := by
        rw [Finsupp.prod, ← Finset.mul_prod_erase s.support _ hmem, Function.update_self,
          zero_pow hs, zero_mul]
      rw [hprod, show (0 : MvPolynomial σ R).coeff m = 0 from rfl, mul_zero]
      by_cases hm0 : m i = 0
      · have hsm : s ≠ m := fun h ↦ hs (h ▸ hm0)
        simp [hm0, hsm]
      · simp [hm0]

/-- Any polynomial `P` of degree at most `1` in `i` decomposes as
`bind₁ (Function.update X i 0) P + X i * pderiv i P`. -/
theorem eq_add_X_mul_pderiv_of_degreeOf_le_one [CommSemiring R] [DecidableEq σ] {i : σ}
    {P : MvPolynomial σ R} (hdeg : P.degreeOf i ≤ 1) :
    P = bind₁ (Function.update X i 0) P + X i * pderiv i P := by
  ext m
  have hadd :
      (bind₁ (Function.update (X : σ → MvPolynomial σ R) i 0) P + X i * pderiv i P).coeff m =
        (bind₁ (Function.update X i 0) P).coeff m + (X i * pderiv i P).coeff m := rfl
  rw [hadd, coeff_bind₁_update_zero, coeff_X_mul']
  by_cases hm0 : m i = 0
  · have hnot : i ∉ m.support := by simp [hm0]
    rw [ite_eq_left hm0, ite_eq_right hnot, add_zero]
  · have hmem : i ∈ m.support := Finsupp.mem_support_iff.mpr hm0
    rw [ite_eq_right hm0, ite_eq_left hmem, zero_add]
    by_cases hsupp : m ∈ P.support
    · have hm1 : m i = 1 := by have := (monomial_le_degreeOf i hsupp).trans hdeg; omega
      have hm_sub : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext j; by_cases hji : j = i <;> simp [hji, hm1]
      have hmi0 : (m - Finsupp.single i 1 : σ →₀ ℕ) i = 0 := by
        simp [Finsupp.tsub_apply, hm1]
      rw [coeff_pderiv, hm_sub, hmi0]; simp
    · have hp0 : P.coeff m = 0 := notMem_support_iff.mp hsupp
      have hmi_pos : 1 ≤ m i := Nat.pos_of_ne_zero hm0
      have hm_sub : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext j; by_cases hji : j = i <;> simp [hji]; omega
      rw [hp0, coeff_pderiv, hm_sub, hp0, zero_mul]

theorem degreeOf_bind₁_update_zero [CommSemiring R] [DecidableEq σ] (i : σ)
    (P : MvPolynomial σ R) : (bind₁ (Function.update X i 0) P).degreeOf i = 0 := by
  refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm ↦ ?_)
  rw [mem_support_iff, coeff_bind₁_update_zero] at hm
  by_contra hne
  have hm0 : m i ≠ 0 := by omega
  simp [hm0] at hm

theorem degreeOf_pderiv_self_eq_zero_of_le_one [CommSemiring R] {i : σ}
    {P : MvPolynomial σ R} (hdeg : P.degreeOf i ≤ 1) : (pderiv i P).degreeOf i = 0 := by
  have h := degreeOf_pderiv_le i P
  omega

end Multiaffine

section DiagPoly

variable {σ τ R : Type*}

/-- Diagonal univariate specialization `P(X, ..., X) : R[X]` of a multivariate polynomial
`P : MvPolynomial σ R`. -/
noncomputable def diagPoly [CommSemiring R] (P : MvPolynomial σ R) : Polynomial R :=
  aeval (fun _ : σ ↦ (Polynomial.X : Polynomial R)) P

/-- Definitional equality for `MvPolynomial.diagPoly`. -/
theorem diagPoly_def [CommSemiring R] (P : MvPolynomial σ R) :
    P.diagPoly = aeval (fun _ : σ ↦ (Polynomial.X : Polynomial R)) P := rfl

@[simp, grind =] theorem diagPoly_zero [CommSemiring R] :
    (0 : MvPolynomial σ R).diagPoly = 0 := by simp [diagPoly_def]

@[simp, grind =] theorem diagPoly_one [CommSemiring R] :
    (1 : MvPolynomial σ R).diagPoly = 1 := by simp [diagPoly_def]

@[simp, grind =] theorem diagPoly_C [CommSemiring R] (a : R) :
    (C a : MvPolynomial σ R).diagPoly = Polynomial.C a := by simp [diagPoly_def]

@[simp, grind =] theorem diagPoly_X [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).diagPoly = Polynomial.X := by simp [diagPoly_def]

@[simp, grind =] theorem diagPoly_add [CommSemiring R] (P Q : MvPolynomial σ R) :
    (P + Q).diagPoly = P.diagPoly + Q.diagPoly := by simp [diagPoly_def]

@[simp, grind =] theorem diagPoly_neg [CommRing R] (P : MvPolynomial σ R) :
    (-P).diagPoly = -P.diagPoly := by simp [diagPoly_def]

@[simp, grind =] theorem diagPoly_sub [CommRing R] (P Q : MvPolynomial σ R) :
    (P - Q).diagPoly = P.diagPoly - Q.diagPoly := by simp [diagPoly_def]

@[simp, grind =] theorem diagPoly_mul [CommSemiring R] (P Q : MvPolynomial σ R) :
    (P * Q).diagPoly = P.diagPoly * Q.diagPoly := by simp [diagPoly_def]

@[simp, grind =] theorem diagPoly_pow [CommSemiring R] (P : MvPolynomial σ R) (k : ℕ) :
    (P ^ k).diagPoly = P.diagPoly ^ k := by simp [diagPoly_def]

@[simp, grind =] theorem diagPoly_smul [CommSemiring R] (a : R) (P : MvPolynomial σ R) :
    (a • P).diagPoly = a • P.diagPoly := by simp [diagPoly_def]

@[simp, grind =] theorem diagPoly_rename [CommSemiring R] (f : σ → τ) (P : MvPolynomial σ R) :
    (rename f P).diagPoly = P.diagPoly := by
  simp [diagPoly_def, aeval_rename, Function.comp_def]

/-- Evaluating `P.diagPoly` at `w : R` agrees with diagonal evaluation `P.eval (fun _ ↦ w)`. -/
@[simp, grind =] theorem eval_diagPoly [CommSemiring R] (P : MvPolynomial σ R) (w : R) :
    P.diagPoly.eval w = P.eval (fun _ ↦ w) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma diagPoly_monomial [CommSemiring R] (m : σ →₀ ℕ) (c : R) :
    (monomial m c).diagPoly = Polynomial.C c * Polynomial.X ^ m.degree := by
  rw [diagPoly_def, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod,
    Finset.prod_pow_eq_pow_sum]
  rfl

/-- The univariate degree of `P.diagPoly` never exceeds `P.totalDegree`. -/
theorem diagPoly_natDegree_le [CommSemiring R] (P : MvPolynomial σ R) :
    P.diagPoly.natDegree ≤ P.totalDegree := by
  classical
  have hsum : P.diagPoly = ∑ m ∈ P.support, (monomial m (P.coeff m)).diagPoly := by
    conv_lhs => rw [P.as_sum, diagPoly_def, map_sum]
    rfl
  rw [hsum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [diagPoly_monomial]
  exact (Polynomial.natDegree_C_mul_X_pow_le (P.coeff m) m.degree).trans (le_totalDegree hm)

/-- A multiaffine polynomial in `σ` variables (`[Fintype σ]`) has `P.diagPoly.natDegree ≤ #σ`. -/
theorem diagPoly_natDegree_le_of_isMultiaffine [Fintype σ] [CommSemiring R]
    {P : MvPolynomial σ R} (hP : P.IsMultiaffine) :
    P.diagPoly.natDegree ≤ Fintype.card σ :=
  P.diagPoly_natDegree_le.trans (totalDegree_le_of_isMultiaffine hP)

/-- A multiaffine polynomial in `Fin n` variables has `P.diagPoly.natDegree ≤ n`. -/
theorem diagPoly_natDegree_fin_le_of_isMultiaffine [CommSemiring R] {n : ℕ}
    {P : MvPolynomial (Fin n) R} (hP : P.IsMultiaffine) :
    P.diagPoly.natDegree ≤ n := by
  simpa using diagPoly_natDegree_le_of_isMultiaffine hP

/-- Chain rule on the diagonal: `(P.diagPoly).derivative = ∑ i : σ, (pderiv i P).diagPoly`. -/
theorem derivative_diagPoly_eq_sum [Fintype σ] [CommSemiring R] (P : MvPolynomial σ R) :
    P.diagPoly.derivative = ∑ i : σ, (pderiv i P).diagPoly := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [diagPoly_mul, diagPoly_X, Polynomial.derivative_mul, Polynomial.derivative_X,
      mul_one, hp, Finset.sum_mul, pderiv_mul, pderiv_X, diagPoly_add, Pi.single_apply]
    have hdiag_if : ∀ i : σ,
        ((if j = i then (1 : MvPolynomial σ R) else 0)).diagPoly =
          if i = j then (1 : Polynomial R) else 0 := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hcongr : (∑ i : σ, ((pderiv i p).diagPoly * Polynomial.X +
        p.diagPoly * (if j = i then (1 : MvPolynomial σ R) else 0).diagPoly)) =
        ∑ i : σ, ((pderiv i p).diagPoly * Polynomial.X +
          p.diagPoly * if i = j then (1 : Polynomial R) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hdiag_if i]
    rw [hcongr, Finset.sum_add_distrib]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Symmetry equates the diagonals of all partial derivatives of a symmetric polynomial. -/
theorem diagPoly_pderiv_eq_of_isSymmetric [CommSemiring R] {P : MvPolynomial σ R}
    (hsym : P.IsSymmetric) (i j : σ) :
    (pderiv i P).diagPoly = (pderiv j P).diagPoly := by
  classical
  let π : Equiv.Perm σ := Equiv.swap i j
  have hren : pderiv j P = rename π (pderiv i P) := by
    rw [← pderiv_rename π.injective, show π i = j by simp [π], hsym π]
  rw [hren, diagPoly_rename]

/-- For a symmetric polynomial `P : MvPolynomial (Fin (n + 1)) R`,
`P.diagPoly.derivative = C (n + 1) * (pderiv (Fin.last n) P).diagPoly`. -/
theorem derivative_diagPoly_of_isSymmetric [CommSemiring R] {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) R} (hsym : P.IsSymmetric) :
    P.diagPoly.derivative =
      Polynomial.C ((n + 1 : ℕ) : R) * (pderiv (Fin.last n) P).diagPoly := by
  rw [derivative_diagPoly_eq_sum]
  have hcongr : ∀ i : Fin (n + 1), (pderiv i P).diagPoly = (pderiv (Fin.last n) P).diagPoly :=
    fun i ↦ diagPoly_pderiv_eq_of_isSymmetric hsym i (Fin.last n)
  rw [Finset.sum_congr rfl fun i _ ↦ hcongr i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Polynomial.C_eq_natCast]

end DiagPoly

section PolarIdentityAndGWS

variable {R : Type*}

private def snocPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (π i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ (π.symm i).castSucc)
  left_inv j := by refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  right_inv j := by refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- Specializing the last variable of a symmetric polynomial on `Fin (n + 1)` preserves
symmetry on `Fin n`. -/
theorem isSymmetric_bind₁_snoc [CommSemiring R] {n : ℕ} {P : MvPolynomial (Fin (n + 1)) R}
    (hsym : P.IsSymmetric) (ζ : R) :
    (bind₁ (Fin.snoc (fun i : Fin n ↦ X i) (C ζ)) P).IsSymmetric := by
  intro π
  let f : Fin (n + 1) → MvPolynomial (Fin n) R := Fin.snoc (fun i : Fin n ↦ X i) (C ζ)
  change rename π (bind₁ f P) = bind₁ f P
  rw [rename_bind₁]
  have hcomp : (fun i ↦ rename π (f i)) = f ∘ snocPerm π := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [f, snocPerm]
  rw [hcomp, ← bind₁_rename, hsym (snocPerm π)]

/-- Coordinate degree bound under specializing the last variable on `Fin (n + 1)`. -/
theorem degreeOf_bind₁_snoc_le [CommSemiring R] {n : ℕ} (P : MvPolynomial (Fin (n + 1)) R)
    (ζ : R) (i : Fin n) :
    (bind₁ (Fin.snoc (fun j : Fin n ↦ X j) (C ζ)) P).degreeOf i ≤ P.degreeOf i.castSucc := by
  classical
  let f : Fin (n + 1) → MvPolynomial (Fin n) R := Fin.snoc (fun j : Fin n ↦ X j) (C ζ)
  have hsum : bind₁ f P = ∑ m ∈ P.support, bind₁ f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum]
  rw [hsum, degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  obtain ⟨m, hm, hsm⟩ := Finset.mem_biUnion.mp (support_sum hs)
  have hmon : bind₁ f (monomial m (P.coeff m)) =
      monomial (Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ m j.castSucc))
        (P.coeff m * ζ ^ m (Fin.last n)) := by
    rw [bind₁, aeval_monomial, algebraMap_eq, C_mul',
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc]
    simp only [f, Fin.snoc_castSucc, Fin.snoc_last, ← C_pow, smul_eq_C_mul]
    have hprod : (∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ m j.castSucc) =
        monomial (Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ m j.castSucc)) 1 := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp
    rw [hprod, mul_comm (monomial _ 1), ← mul_assoc, ← C_mul, C_mul', smul_monomial,
      smul_eq_mul, mul_one]
  rw [hmon] at hsm
  have hseq := Finset.mem_singleton.mp (support_monomial_subset hsm)
  rw [hseq]
  simpa using monomial_le_degreeOf i.castSucc hm

/-- Specializing the last variable of a multiaffine polynomial on `Fin (n + 1)` preserves
multiaffinity on `Fin n`. -/
theorem isMultiaffine_bind₁_snoc [CommSemiring R] {n : ℕ} {P : MvPolynomial (Fin (n + 1)) R}
    (hP : P.IsMultiaffine) (ζ : R) :
    (bind₁ (Fin.snoc (fun i : Fin n ↦ X i) (C ζ)) P).IsMultiaffine :=
  fun i ↦ (degreeOf_bind₁_snoc_le P ζ i).trans (hP i.castSucc)

/-- Pointwise evaluation formula for specializing the last variable on `Fin (n + 1)`. -/
@[simp, grind =] theorem eval_bind₁_snoc [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (ζ : R) (z : Fin n → R) :
    eval z (bind₁ (Fin.snoc (fun i : Fin n ↦ X i) (C ζ)) P) = eval (Fin.snoc z ζ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, bind₁_X_right, hp]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

private lemma diagPoly_bind₁_snoc_sub [CommRing R] {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) R} (hdeg : P.degreeOf (Fin.last n) ≤ 1) (ζ : R) :
    (bind₁ (Fin.snoc (fun i : Fin n ↦ X i) (C ζ)) P).diagPoly - P.diagPoly =
      (Polynomial.C ζ - Polynomial.X) * (pderiv (Fin.last n) P).diagPoly := by
  classical
  let f : Fin (n + 1) → MvPolynomial (Fin n) R := Fin.snoc (fun i : Fin n ↦ X i) (C ζ)
  have h1 : (bind₁ f P).diagPoly =
      ∑ m ∈ P.support, (bind₁ f (monomial m (P.coeff m))).diagPoly := by
    conv_lhs => rw [P.as_sum, map_sum, diagPoly_def, map_sum]
    rfl
  have h2 : P.diagPoly = ∑ m ∈ P.support, (monomial m (P.coeff m)).diagPoly := by
    conv_lhs => rw [P.as_sum, diagPoly_def, map_sum]
    rfl
  have h3 : (pderiv (Fin.last n) P).diagPoly =
      ∑ m ∈ P.support, (pderiv (Fin.last n) (monomial m (P.coeff m))).diagPoly := by
    conv_lhs => rw [P.as_sum, map_sum, diagPoly_def, map_sum]
    rfl
  rw [h1, h2, h3, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hk_le : m (Fin.last n) ≤ 1 := (monomial_le_degreeOf (Fin.last n) hm).trans hdeg
  set c : R := P.coeff m
  set d₀ : ℕ := ∑ i : Fin n, m i.castSucc
  have hdeg_m : m.degree = d₀ + m (Fin.last n) := by
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ m.support)
        (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_castSucc]
  have hdiag_f :
      (bind₁ f (monomial m c)).diagPoly =
        Polynomial.C c * Polynomial.X ^ d₀ * Polynomial.C ζ ^ m (Fin.last n) := by
    rw [diagPoly_def, bind₁, aeval_monomial, algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc]
    simp only [f, Fin.snoc_castSucc, Fin.snoc_last, map_mul, map_prod, map_pow, aeval_C, aeval_X,
      Polynomial.algebraMap_eq, Finset.prod_pow_eq_pow_sum, d₀]
    rw [← mul_assoc]
  have hdiag_m :
      (monomial m c).diagPoly = Polynomial.C c * Polynomial.X ^ (d₀ + m (Fin.last n)) := by
    rw [diagPoly_monomial, hdeg_m]
  have hpderiv_m :
      (pderiv (Fin.last n) (monomial m c)).diagPoly =
        if m (Fin.last n) = 0 then 0 else Polynomial.C c * Polynomial.X ^ d₀ := by
    rw [pderiv_monomial, diagPoly_monomial]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with hk0 | hk1
    · simp [hk0]
    · have hsub_deg : (m - Finsupp.single (Fin.last n) 1).degree = d₀ := by
        rw [Finsupp.degree_apply,
          Finset.sum_subset (Finset.subset_univ _)
            (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi),
          Fin.sum_univ_castSucc]
        simp [Finsupp.tsub_apply, hk1, d₀]
      simp [hk1, hsub_deg]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with hk0 | hk1
  · rw [hdiag_f, hdiag_m, hpderiv_m, hk0]; simp
  · rw [hdiag_f, hdiag_m, hpderiv_m, hk1]
    simp only [one_ne_zero, ↓reduceIte, pow_one, pow_add]; ring

/-- **Fundamental Polar-Derivative Identity**: if `P : MvPolynomial (Fin (n + 1)) R` is symmetric
and has `P.degreeOf (Fin.last n) ≤ 1`, then specializing `X (Fin.last n) ↦ ζ` gives `Q` with
`C (n + 1) * Q.diagPoly = Polynomial.polarDeriv (n + 1) ζ P.diagPoly`. -/
theorem C_mul_diagPoly_bind₁_snoc [CommRing R] {n : ℕ} {P : MvPolynomial (Fin (n + 1)) R}
    (hsym : P.IsSymmetric) (hdeg : P.degreeOf (Fin.last n) ≤ 1) (ζ : R) :
    Polynomial.C ((n + 1 : ℕ) : R) *
        (bind₁ (Fin.snoc (fun i : Fin n ↦ X i) (C ζ)) P).diagPoly =
      Polynomial.polarDeriv (n + 1) ζ P.diagPoly := by
  have hsub := diagPoly_bind₁_snoc_sub hdeg ζ
  have hderiv := derivative_diagPoly_of_isSymmetric hsym
  have hmul := congrArg (Polynomial.C ((n + 1 : ℕ) : R) * ·) hsub
  rw [mul_sub, mul_left_comm, ← hderiv] at hmul
  rw [Polynomial.polarDeriv_apply, ← Polynomial.C_eq_natCast]
  linear_combination hmul

/-- **Grace–Walsh–Szegő Theorem on Open Disks** (`Fin n`): if `0 < κ`,
`P : MvPolynomial (Fin n) ℂ` is multiaffine and symmetric, and `P.eval (fun _ ↦ w) ≠ 0` for all
`‖w‖ < κ`, then `P.eval z ≠ 0` for every `z : Fin n → ℂ` with `∀ i, ‖z i‖ < κ`. -/
theorem eval_ne_zero_of_diag_ne_zero_ball {κ : ℝ} (hκ : 0 < κ) :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) ℂ}, P.IsMultiaffine → P.IsSymmetric →
      (∀ w : ℂ, ‖w‖ < κ → P.eval (fun _ ↦ w) ≠ 0) →
      ∀ {z : Fin n → ℂ}, (∀ i, ‖z i‖ < κ) → P.eval z ≠ 0
  | 0, P, _, _, hdiag, z, _ => by
    have hz : z = fun _ ↦ 0 := Subsingleton.elim _ _
    rw [hz]
    exact hdiag 0 (by simpa using hκ)
  | n + 1, P, hma, hsym, hdiag, z, hz => by
    let ζ : ℂ := z (Fin.last n)
    let Q : MvPolynomial (Fin n) ℂ := bind₁ (Fin.snoc (fun i : Fin n ↦ X i) (C ζ)) P
    have hz_eq : Fin.snoc (fun i : Fin n ↦ z i.castSucc) ζ = z := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [ζ]
    have hdiag_ne0 : P.diagPoly ≠ 0 := by
      intro h0
      have h00 := hdiag 0 (by simpa using hκ)
      rw [← eval_diagPoly, h0, Polynomial.eval_zero] at h00
      exact h00 rfl
    have hQ_diag : ∀ w : ℂ, ‖w‖ < κ → Q.eval (fun _ ↦ w) ≠ 0 := fun w hw ↦ by
      have hpol := Polynomial.polarDeriv_ne_zero_of_eval_ne_zero_ball hκ hdiag_ne0
        (diagPoly_natDegree_fin_le_of_isMultiaffine hma) (Nat.succ_pos n)
        (fun u hu ↦ by simpa [eval_diagPoly] using hdiag u hu)
        (hz (Fin.last n)) hw
      have hid := congrArg (Polynomial.eval w) (C_mul_diagPoly_bind₁_snoc hsym (hma (Fin.last n)) ζ)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_diagPoly] at hid
      intro hQw
      have hcon : (Polynomial.polarDeriv (n + 1) ζ P.diagPoly).eval w = 0 := by
        rw [← hid]
        change ((n + 1 : ℕ) : ℂ) * Q.eval (fun _ ↦ w) = 0
        rw [hQw, mul_zero]
      exact hpol hcon
    have hQ_eval := eval_ne_zero_of_diag_ne_zero_ball hκ (isMultiaffine_bind₁_snoc hma ζ)
      (isSymmetric_bind₁_snoc hsym ζ) hQ_diag (fun i ↦ hz i.castSucc)
    rwa [eval_bind₁_snoc, hz_eq] at hQ_eval

/-- Equivalence form of the open-disk Grace–Walsh–Szegő theorem. -/
theorem eval_ne_zero_ball_iff_diag {κ : ℝ} (hκ : 0 < κ) {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hma : P.IsMultiaffine) (hsym : P.IsSymmetric) :
    (∀ z : Fin n → ℂ, (∀ i, ‖z i‖ < κ) → P.eval z ≠ 0) ↔
      (∀ w : ℂ, ‖w‖ < κ → P.eval (fun _ ↦ w) ≠ 0) :=
  ⟨fun h w hw ↦ h (fun _ ↦ w) (fun _ ↦ hw),
    fun h _ hz ↦ eval_ne_zero_of_diag_ne_zero_ball hκ hma hsym h hz⟩

/-- Finite-type version of the open-disk Grace–Walsh–Szegő theorem. -/
theorem eval_ne_zero_of_diag_ne_zero_ball_of_fintype {σ : Type*} [Finite σ] {κ : ℝ}
    (hκ : 0 < κ) {P : MvPolynomial σ ℂ} (hma : P.IsMultiaffine) (hsym : P.IsSymmetric)
    (hdiag : ∀ w : ℂ, ‖w‖ < κ → P.eval (fun _ ↦ w) ≠ 0)
    {z : σ → ℂ} (hz : ∀ i, ‖z i‖ < κ) : P.eval z ≠ 0 := by
  let _ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let P' : MvPolynomial (Fin (Fintype.card σ)) ℂ := rename e P
  have hP'_ma : P'.IsMultiaffine := hma.rename e.injective
  have hP'_sym : P'.IsSymmetric := hsym.rename e
  have hP'_diag : ∀ w : ℂ, ‖w‖ < κ → P'.eval (fun _ ↦ w) ≠ 0 := fun w hw ↦ by
    simpa [P', eval_rename, Function.comp_def] using hdiag w hw
  have hz' : ∀ j, ‖z (e.symm j)‖ < κ := fun j ↦ hz (e.symm j)
  have hev := eval_ne_zero_of_diag_ne_zero_ball hκ hP'_ma hP'_sym hP'_diag hz'
  simpa [P', eval_rename, Function.comp_def] using hev

private lemma eval_bind₁ {σ τ R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (g : τ → R) (P : MvPolynomial σ R) :
    (bind₁ f P).eval g = P.eval (fun i ↦ (f i).eval g) :=
  eval₂Hom_bind₁ (RingHom.id R) g f P

/-- Shifted open-disk (`Metric.ball c κ`) Grace–Walsh–Szegő theorem for any finite type `σ`. -/
theorem eval_ne_zero_of_diag_ne_zero_metricBall {σ : Type*} [Finite σ] {c : ℂ} {κ : ℝ}
    (hκ : 0 < κ) {P : MvPolynomial σ ℂ} (hma : P.IsMultiaffine) (hsym : P.IsSymmetric)
    (hdiag : ∀ w ∈ Metric.ball c κ, P.eval (fun _ ↦ w) ≠ 0)
    {z : σ → ℂ} (hz : ∀ i, z i ∈ Metric.ball c κ) : P.eval z ≠ 0 := by
  classical
  let P' : MvPolynomial σ ℂ := bind₁ (fun i ↦ C c + X i) P
  have hP'_ma : P'.IsMultiaffine := fun i ↦ by
    have hsum : P' = ∑ m ∈ P.support, bind₁ (fun j ↦ C c + X j) (monomial m (P.coeff m)) := by
      dsimp [P']; conv_lhs => rw [P.as_sum, map_sum]
    rw [hsum, degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ ?_
    obtain ⟨m, hm, hsm⟩ := Finset.mem_biUnion.mp (support_sum hs)
    refine (monomial_le_degreeOf i hsm).trans ?_
    rw [bind₁, aeval_monomial, algebraMap_eq]
    refine (degreeOf_C_mul_le _ i _).trans ?_
    refine (degreeOf_prod_le i _ _).trans ?_
    have hterm : ∑ j ∈ m.support, ((C c + X j : MvPolynomial σ ℂ) ^ m j).degreeOf i ≤ m i := by
      calc
        ∑ j ∈ m.support, ((C c + X j : MvPolynomial σ ℂ) ^ m j).degreeOf i
            ≤ ∑ j ∈ m.support, m j * (C c + X j : MvPolynomial σ ℂ).degreeOf i :=
          Finset.sum_le_sum fun j _ ↦ degreeOf_pow_le _ _ _
        _ ≤ ∑ j ∈ m.support, m j * (if j = i then 1 else 0) := by
          refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ ?_
          by_cases hji : j = i
          · subst hji
            simpa using (degreeOf_add_le j (C c) (X j)).trans
              (max_le (by simp) (by rw [degreeOf_X_self]))
          · have h0 : (C c + X j : MvPolynomial σ ℂ).degreeOf i ≤ 0 :=
              (degreeOf_add_le i (C c) (X j)).trans
                (max_le (by simp) (by rw [degreeOf_X_of_ne (Ne.symm hji)]))
            simpa [hji] using h0
        _ ≤ m i := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
          split_ifs with hi
          · exact le_rfl
          · exact Nat.zero_le _
    exact hterm.trans ((monomial_le_degreeOf i hm).trans (hma i))
  have hP'_sym : P'.IsSymmetric := fun π ↦ by
    dsimp [P']
    rw [rename_bind₁]
    have hcomp : (fun i ↦ rename π (C c + X i)) = (fun i ↦ C c + X i) ∘ π := by
      ext i; simp
    rw [hcomp, ← bind₁_rename, hsym π]
  have heval_shift : ∀ z' : σ → ℂ, P'.eval z' = P.eval (fun i ↦ c + z' i) := fun z' ↦ by
    dsimp [P']
    rw [eval_bind₁]
    exact congrArg (fun g ↦ P.eval g) (funext fun i ↦ by simp)
  have hP'_diag : ∀ w : ℂ, ‖w‖ < κ → P'.eval (fun _ ↦ w) ≠ 0 := fun w hw ↦ by
    rw [heval_shift]
    refine hdiag (c + w) ?_
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hz' : ∀ i, ‖z i - c‖ < κ := fun i ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hz i
  have hev := eval_ne_zero_of_diag_ne_zero_ball_of_fintype hκ hP'_ma hP'_sym hP'_diag hz'
  rw [heval_shift] at hev
  simpa using hev

end PolarIdentityAndGWS

/-- Positive Grace–Walsh–Szegő witness in `Fin 2`: `P = 2 + X 0 + X 1` is symmetric and
multiaffine with `P(w, w) = 2 + 2 w ≠ 0` on `‖w‖ < 1`, hence `P z ≠ 0` for `‖z i‖ < 1`. -/
theorem graceWalshSzego_witness_finTwo {z : Fin 2 → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    (2 + X 0 + X 1 : MvPolynomial (Fin 2) ℂ).eval z ≠ 0 := by
  let P : MvPolynomial (Fin 2) ℂ := 2 + X 0 + X 1
  have hma : P.IsMultiaffine :=
    ((isMultiaffine_C 2).add (isMultiaffine_X 0)).add (isMultiaffine_X 1)
  have hsym : P.IsSymmetric := fun π ↦ by
    dsimp [P]
    simp only [map_add, map_ofNat, rename_X]
    have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
    rcases hfin2 (π 0) with h0 | h0 <;> rcases hfin2 (π 1) with h1 | h1
    · exfalso; exact absurd (π.injective (h0.trans h1.symm)) (by decide)
    · rw [h0, h1]
    · rw [h0, h1]; ring
    · exfalso; exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  have hdiag : ∀ w : ℂ, ‖w‖ < 1 → P.eval (fun _ ↦ w) ≠ 0 := fun w hw h0 ↦ by
    simp only [P, map_add, eval_ofNat, eval_X] at h0
    have hw_eq : w = -1 := by linear_combination h0 / 2
    rw [hw_eq, norm_neg, norm_one] at hw
    exact lt_irrefl 1 hw
  exact eval_ne_zero_of_diag_ne_zero_ball zero_lt_one hma hsym hdiag hz

/-- Sharpness of `IsSymmetric` in Grace–Walsh–Szegő: `P = 1 + 2 * X 0 - X 1` is multiaffine and
has `P(w, w) = 1 + w ≠ 0` for `‖w‖ < 1`, yet vanishes at `(-1 / 2, 0)` in the unit polydisk. -/
theorem not_graceWalshSzego_without_isSymmetric_witness :
    let P : MvPolynomial (Fin 2) ℂ := 1 + C 2 * X 0 - X 1
    P.IsMultiaffine ∧ (∀ w : ℂ, ‖w‖ < 1 → P.eval (fun _ ↦ w) ≠ 0) ∧
      ∃ z : Fin 2 → ℂ, (∀ i, ‖z i‖ < 1) ∧ P.eval z = 0 := by
  refine ⟨?_, fun w hw h0 ↦ ?_, ![-(1 / 2 : ℂ), 0], fun i ↦ ?_, ?_⟩
  · exact (isMultiaffine_one.add ((isMultiaffine_X 0).C_mul 2)).sub (isMultiaffine_X 1)
  · simp only [map_sub, map_add, map_mul, map_one, eval_C, eval_X] at h0
    have hw_eq : w = -1 := by linear_combination h0
    rw [hw_eq, norm_neg, norm_one] at hw
    exact lt_irrefl 1 hw
  · fin_cases i <;> norm_num
  · simp

/-- Sharpness of `IsMultiaffine` in Grace–Walsh–Szegő: `P = 1 + (X 0 - X 1) ^ 2` is symmetric
and has constant diagonal `P(w, w) = 1 ≠ 0` everywhere, yet vanishes at `(I / 2, -I / 2)`. -/
theorem not_graceWalshSzego_without_isMultiaffine_witness :
    let P : MvPolynomial (Fin 2) ℂ := 1 + (X 0 - X 1) ^ 2
    P.IsSymmetric ∧ (∀ w : ℂ, ‖w‖ < 1 → P.eval (fun _ ↦ w) ≠ 0) ∧
      ∃ z : Fin 2 → ℂ, (∀ i, ‖z i‖ < 1) ∧ P.eval z = 0 := by
  refine ⟨fun π ↦ ?_, fun w _ ↦ ?_, ![Complex.I / 2, -Complex.I / 2], fun i ↦ ?_, ?_⟩
  · simp only [map_add, map_one, map_pow, map_sub, rename_X]
    have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
    rcases hfin2 (π 0) with h0 | h0 <;> rcases hfin2 (π 1) with h1 | h1
    · exfalso; exact absurd (π.injective (h0.trans h1.symm)) (by decide)
    · rw [h0, h1]
    · rw [h0, h1]; ring
    · exfalso; exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · simp
  · fin_cases i <;> simp <;> norm_num
  · simp; ring_nf; simp [Complex.I_sq]

end MvPolynomial
