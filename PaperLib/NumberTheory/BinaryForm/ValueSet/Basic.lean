module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import TauCeti.NumberTheory.ModularForms.BinaryForms

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Polynomial.Homogenize

/-!
# Binary Forms, Matrix Action, Discriminant Nonvanishing, and Value Sets

This module develops foundational infrastructure for binary forms of degree $d$ over commutative
rings and fields, modeled as elements of `MvPolynomial.homogeneousSubmodule (Fin 2) R d`, together
with evaluation on $R^2$, the right matrix action $(F \circ M)(X, Y) = F(aX + bY, cX + dY)$,
discriminant nonvanishing via squarefreeness over an algebraic closure, $\mathrm{GL}_2(\mathbb{Z})$-
equivalence, integral value sets $F(\mathbb{Z}^2)$, and extraordinary pairs and forms.

## Main declarations

* `NumberTheory.BinaryFormValueSet.evalForm`: evaluation of a binary form at $(x, y) \in R^2$.
* `NumberTheory.BinaryFormValueSet.actMatrix`: right action $F \circ M$ of $M \in M_2(R)$ on
  binary forms of degree $d$, with `evalForm_actMatrix`, `actMatrix_one`, and `actMatrix_mul`.
* `NumberTheory.BinaryFormValueSet.coeffForm`: coefficient $a_k$ of $X^k Y^{d - k}$ for
  $k \in \mathrm{Fin}(d + 1)$, with `form_eq_sum_monomial` and `ext_coeffForm`.
* `NumberTheory.BinaryFormValueSet.NonzeroDiscriminant`: discriminant nonvanishing of a binary
  form over a field $K$, characterized via `nonzeroDiscriminant_iff_not_X_one_sq_dvd_and_separable`
  and shown $\mathrm{GL}_2(K)$-invariant in `nonzeroDiscriminant_actMatrix_iff`.
* `NumberTheory.BinaryFormValueSet.IsGL2ZEquiv`: equivalence of binary forms under right action
  by $\mathrm{GL}_2(\mathbb{Z})$.
* `NumberTheory.BinaryFormValueSet.valueSet`: the set $F(\mathbb{Z}^2)$ of values at integer
  pairs, with `valueSet_eq_of_isGL2ZEquiv`.
* `NumberTheory.BinaryFormValueSet.IsExtraordinaryPair`,
  `NumberTheory.BinaryFormValueSet.IsExtraordinaryForm`: pairs $(F_1, F_2)$ of nondegenerate
  binary forms with $F_1(\mathbb{Z}^2) = F_2(\mathbb{Z}^2)$ and
  $F_1 \not\sim_{\mathrm{GL}_2(\mathbb{Z})} F_2$.
-/

@[expose] public section

namespace NumberTheory.BinaryFormValueSet

open Matrix MvPolynomial

/-! ### Evaluation, matrix action, and monomial coefficients -/

section RingOperations

variable {R : Type*} [CommSemiring R] {d : ℕ}

/-- Evaluation of a binary form $F$ of degree $d$ at $(x, y) \in R^2$. -/
def evalForm (F : homogeneousSubmodule (Fin 2) R d) (x y : R) : R :=
  MvPolynomial.eval ![x, y] (F : MvPolynomial (Fin 2) R)

theorem evalForm_apply (F : homogeneousSubmodule (Fin 2) R d) (x y : R) :
    evalForm F x y = MvPolynomial.eval ![x, y] (F : MvPolynomial (Fin 2) R) :=
  rfl

@[simp]
theorem evalForm_zero (x y : R) :
    evalForm (0 : homogeneousSubmodule (Fin 2) R d) x y = 0 := by
  simp [evalForm_apply]

@[simp]
theorem evalForm_add (F G : homogeneousSubmodule (Fin 2) R d) (x y : R) :
    evalForm (F + G) x y = evalForm F x y + evalForm G x y := by
  simp [evalForm_apply]

@[simp]
theorem evalForm_smul (c : R) (F : homogeneousSubmodule (Fin 2) R d) (x y : R) :
    evalForm (c • F) x y = c * evalForm F x y := by
  simp [evalForm_apply]

/-- Homogeneity of `evalForm`: $F(t x, t y) = t^d F(x, y)$. -/
theorem evalForm_smul_vec (F : homogeneousSubmodule (Fin 2) R d) (t x y : R) :
    evalForm F (t * x) (t * y) = t ^ d * evalForm F x y := by
  have hvec : ![t * x, t * y] = t • ![x, y] := by
    ext i
    fin_cases i <;> simp [smul_eq_mul]
  rw [evalForm_apply, hvec, F.2.eval_smul]
  rfl

/-- Right action $(F \circ M)(X, Y) = F(M_{00} X + M_{01} Y, M_{10} X + M_{11} Y)$ of a
$2 \times 2$ matrix $M$ on binary forms of degree $d$. -/
noncomputable def actMatrix (F : homogeneousSubmodule (Fin 2) R d)
    (M : Matrix (Fin 2) (Fin 2) R) : homogeneousSubmodule (Fin 2) R d :=
  linearSubstRep (Fin 2) R d (MulOpposite.op M) F

@[simp]
theorem coe_actMatrix (F : homogeneousSubmodule (Fin 2) R d) (M : Matrix (Fin 2) (Fin 2) R) :
    (actMatrix F M : MvPolynomial (Fin 2) R) =
      linearSubst M (F : MvPolynomial (Fin 2) R) := by
  simp [actMatrix]

@[simp]
theorem actMatrix_one (F : homogeneousSubmodule (Fin 2) R d) :
    actMatrix F (1 : Matrix (Fin 2) (Fin 2) R) = F := by
  ext1
  simp

theorem actMatrix_mul (F : homogeneousSubmodule (Fin 2) R d)
    (M N : Matrix (Fin 2) (Fin 2) R) :
    actMatrix F (M * N) = actMatrix (actMatrix F M) N := by
  ext1
  simp [linearSubst_mul_apply]

@[simp]
theorem actMatrix_zero (M : Matrix (Fin 2) (Fin 2) R) :
    actMatrix (0 : homogeneousSubmodule (Fin 2) R d) M = 0 := by
  ext1
  simp

@[simp]
theorem actMatrix_add (F G : homogeneousSubmodule (Fin 2) R d) (M : Matrix (Fin 2) (Fin 2) R) :
    actMatrix (F + G) M = actMatrix F M + actMatrix G M := by
  ext1
  simp

@[simp]
theorem actMatrix_smul (c : R) (F : homogeneousSubmodule (Fin 2) R d)
    (M : Matrix (Fin 2) (Fin 2) R) :
    actMatrix (c • F) M = c • actMatrix F M := by
  ext1
  simp

theorem actMatrix_smul_matrix (F : homogeneousSubmodule (Fin 2) R d)
    (c : R) (M : Matrix (Fin 2) (Fin 2) R) :
    actMatrix F (c • M) = c ^ d • actMatrix F M := by
  ext1
  simp only [coe_actMatrix, Submodule.coe_smul]
  exact F.2.linearSubst_smul c M

@[simp]
theorem evalForm_actMatrix (F : homogeneousSubmodule (Fin 2) R d)
    (M : Matrix (Fin 2) (Fin 2) R) (x y : R) :
    evalForm (actMatrix F M) x y =
      evalForm F (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) := by
  rw [evalForm_apply, coe_actMatrix, eval_linearSubst]
  have hvec : M *ᵥ ![x, y] = ![M 0 0 * x + M 0 1 * y, M 1 0 * x + M 1 1 * y] := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  rw [hvec]
  rfl

/-- Changing coefficients commutes with `actMatrix`. -/
theorem mapHomogeneousSubmodule_actMatrix {S : Type*} [CommSemiring S] (φ : R →+* S)
    (F : homogeneousSubmodule (Fin 2) R d) (M : Matrix (Fin 2) (Fin 2) R) :
    TauCeti.mapHomogeneousSubmodule φ d (actMatrix F M) =
      actMatrix (TauCeti.mapHomogeneousSubmodule φ d F) (M.map φ) := by
  ext1
  rw [TauCeti.coe_mapHomogeneousSubmodule_apply, coe_actMatrix, coe_actMatrix,
    TauCeti.coe_mapHomogeneousSubmodule_apply, map_linearSubst]

variable (R d) in
/-- The canonical binary form $X^d + Y^d$ of degree $d$. -/
noncomputable def sumPowForm :
    homogeneousSubmodule (Fin 2) R d :=
  ⟨X 0 ^ d + X 1 ^ d,
    (isHomogeneous_X_pow 0 d).add (isHomogeneous_X_pow 1 d)⟩

variable (R d) in
@[simp]
theorem coe_sumPowForm :
    (sumPowForm R d : MvPolynomial (Fin 2) R) = X 0 ^ d + X 1 ^ d :=
  rfl

variable (R d) in
@[simp]
theorem evalForm_sumPowForm (x y : R) :
    evalForm (sumPowForm R d) x y = x ^ d + y ^ d := by
  simp [evalForm_apply, coe_sumPowForm]

/-- Coefficient $a_k$ of $X^k Y^{d - k}$ in a binary form $F$ of degree $d$. -/
noncomputable def coeffForm (F : homogeneousSubmodule (Fin 2) R d) (k : Fin (d + 1)) : R :=
  (TauCeti.binaryFormMonomialBasis R d).repr F k

/-- Definitional expansion of `coeffForm` in the monomial basis. -/
theorem coeffForm_def (F : homogeneousSubmodule (Fin 2) R d) (k : Fin (d + 1)) :
    coeffForm F k = (TauCeti.binaryFormMonomialBasis R d).repr F k :=
  rfl

@[simp]
theorem coeffForm_monomialBasis (j k : Fin (d + 1)) :
    coeffForm (TauCeti.binaryFormMonomialBasis R d j) k = if j = k then 1 else 0 := by
  simp [coeffForm, Finsupp.single_apply]

/-- Expansion of a binary form $F$ of degree $d$ in the monomial basis $X^k Y^{d - k}$. -/
theorem form_eq_sum_monomial (F : homogeneousSubmodule (Fin 2) R d) :
    (F : MvPolynomial (Fin 2) R) =
      ∑ k : Fin (d + 1), C (coeffForm F k) * X 0 ^ (k : ℕ) * X 1 ^ (d - k) := by
  have hsum := (TauCeti.binaryFormMonomialBasis R d).sum_repr F
  have hcoe := congrArg (Subtype.val : homogeneousSubmodule (Fin 2) R d → MvPolynomial (Fin 2) R)
    hsum
  rw [Submodule.coe_sum] at hcoe
  refine hcoe.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Submodule.coe_smul, TauCeti.coe_binaryFormMonomialBasis, smul_eq_C_mul, mul_assoc]
  rfl

/-- Extensionality of binary forms by their monomial coefficients $a_k$. -/
theorem ext_coeffForm {F G : homogeneousSubmodule (Fin 2) R d}
    (h : ∀ k : Fin (d + 1), coeffForm F k = coeffForm G k) : F = G :=
  (TauCeti.binaryFormMonomialBasis R d).repr.injective (Finsupp.ext h)

@[simp]
theorem coeffForm_zero (k : Fin (d + 1)) :
    coeffForm (0 : homogeneousSubmodule (Fin 2) R d) k = 0 := by
  simp [coeffForm]

@[simp]
theorem coeffForm_add (F G : homogeneousSubmodule (Fin 2) R d) (k : Fin (d + 1)) :
    coeffForm (F + G) k = coeffForm F k + coeffForm G k := by
  simp [coeffForm]

@[simp]
theorem coeffForm_smul (c : R) (F : homogeneousSubmodule (Fin 2) R d) (k : Fin (d + 1)) :
    coeffForm (c • F) k = c * coeffForm F k := by
  simp [coeffForm]

end RingOperations

section CommRingOperations

variable {R : Type*} [CommRing R] {d : ℕ}

@[simp]
theorem evalForm_neg (F : homogeneousSubmodule (Fin 2) R d) (x y : R) :
    evalForm (-F) x y = -evalForm F x y := by
  simp [evalForm_apply]

@[simp]
theorem evalForm_sub (F G : homogeneousSubmodule (Fin 2) R d) (x y : R) :
    evalForm (F - G) x y = evalForm F x y - evalForm G x y := by
  simp [evalForm_apply]

@[simp]
theorem actMatrix_neg (F : homogeneousSubmodule (Fin 2) R d) (M : Matrix (Fin 2) (Fin 2) R) :
    actMatrix (-F) M = -actMatrix F M := by
  ext1
  simp

@[simp]
theorem coeffForm_neg (F : homogeneousSubmodule (Fin 2) R d) (k : Fin (d + 1)) :
    coeffForm (-F) k = -coeffForm F k := by
  simp [coeffForm]

/-- Compatibility of `actMatrix` with `TauCeti.binaryFormRep`. -/
theorem actMatrix_intCast_eq_binaryFormRep (F : homogeneousSubmodule (Fin 2) R d)
    (M : Matrix (Fin 2) (Fin 2) ℤ) :
    actMatrix F (M.map (Int.castRingHom R)) =
      TauCeti.binaryFormRep R d (MulOpposite.op M) F := by
  rw [TauCeti.binaryFormRep_op]
  rfl

end CommRingOperations

/-! ### Discriminant nonvanishing over fields -/

section Discriminant

/-- A binary form $F$ of degree $d$ over a field $K$ has nonzero discriminant ($\mathrm{Disc}(F)
\neq 0$, i.e. $F \in \mathrm{Bin}(d, K)$) if and only if its base change to $\overline{K}$ has no
squared linear factor $(a X_0 + b X_1)^2$ with $(a, b) \neq (0, 0)$. -/
def NonzeroDiscriminant {K : Type*} [Field K] {d : ℕ}
    (F : homogeneousSubmodule (Fin 2) K d) : Prop :=
  ∀ a b : AlgebraicClosure K, (a, b) ≠ (0, 0) →
    ¬ (C a * X 0 + C b * X 1) ^ 2 ∣
      (F : MvPolynomial (Fin 2) K).map (algebraMap K (AlgebraicClosure K))

/-- A binary form with nonzero discriminant is nonzero. -/
theorem NonzeroDiscriminant.ne_zero {K : Type*} [Field K] {d : ℕ}
    {F : homogeneousSubmodule (Fin 2) K d} (hF : NonzeroDiscriminant F) : F ≠ 0 := by
  intro h0
  apply hF 0 1 (by simp)
  simp [h0]

private lemma X_one_sq_dvd_iff_coeff_eq_zero {K : Type*} [Field K] {d : ℕ}
    (F : homogeneousSubmodule (Fin 2) K d) :
    X 1 ^ 2 ∣ (F : MvPolynomial (Fin 2) K) ↔
      ∀ m : Fin 2 →₀ ℕ, m 1 < 2 → (F : MvPolynomial (Fin 2) K).coeff m = 0 := by
  classical
  have hX1 : (X 1 ^ 2 : MvPolynomial (Fin 2) K) = monomial (Finsupp.single 1 2) 1 :=
    X_pow_eq_monomial
  constructor
  · rintro ⟨Q, hQ⟩ m hm
    rw [hQ, hX1, as_sum (p := Q), Finset.mul_sum, coeff_sum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [monomial_mul_monomial, coeff_monomial]
    split_ifs with heq
    · have h1 : ((Finsupp.single (1 : Fin 2) 2 + s : Fin 2 →₀ ℕ) 1) = m 1 :=
        congrArg (· 1) heq
      simp at h1
      omega
    · rfl
  · intro hzero
    refine ⟨∑ m ∈ (F : MvPolynomial (Fin 2) K).support,
        monomial (m - Finsupp.single 1 2) ((F : MvPolynomial (Fin 2) K).coeff m), ?_⟩
    conv_lhs => rw [as_sum (p := (F : MvPolynomial (Fin 2) K))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm2 : 2 ≤ m 1 := by
      by_contra hlt
      exact (mem_support_iff.mp hm) (hzero m (by omega))
    have hadd : Finsupp.single (1 : Fin 2) 2 + (m - Finsupp.single 1 2) = m := by
      ext i
      fin_cases i
      · simp
      · simp [hm2]
    rw [hX1, monomial_mul_monomial, one_mul, hadd]

private lemma not_X_one_sq_dvd_map_iff {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {d : ℕ} (F : homogeneousSubmodule (Fin 2) K d) :
    ¬ (X 1 ^ 2 ∣ (F : MvPolynomial (Fin 2) K).map φ) ↔
      ¬ (X 1 ^ 2 ∣ (F : MvPolynomial (Fin 2) K)) := by
  let Fφ : homogeneousSubmodule (Fin 2) L d := TauCeti.mapHomogeneousSubmodule φ d F
  have hFφ : (Fφ : MvPolynomial (Fin 2) L) = (F : MvPolynomial (Fin 2) K).map φ :=
    TauCeti.coe_mapHomogeneousSubmodule_apply φ F
  rw [← hFφ, X_one_sq_dvd_iff_coeff_eq_zero Fφ, X_one_sq_dvd_iff_coeff_eq_zero F]
  simp only [hFφ, coeff_map, map_eq_zero]

private lemma separable_of_not_sq_dvd_homogenize {K L : Type*} [Field K] [Field L]
    [IsAlgClosed L] (φ : K →+* L) {g : Polynomial K} {d : ℕ} (hgd : g.natDegree ≤ d)
    (hg0 : g ≠ 0)
    (hsq : ∀ a : L, ¬ (X 0 - C a * X 1) ^ 2 ∣ (g.map φ).homogenize d) :
    Polynomial.Separable g := by
  classical
  have hnodup : (g.map φ).roots.Nodup :=
    Polynomial.nodup_roots_of_not_sq_dvd_homogenize
      ((Polynomial.natDegree_map_eq_of_injective φ.injective g).trans_le hgd) hsq
  have hsplits : (g.map φ).Splits := IsAlgClosed.splits (g.map φ)
  have heq : g.map φ = Polynomial.C (g.map φ).leadingCoeff *
      ((g.map φ).roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    hsplits.eq_prod_roots
  have hsepφ : (g.map φ).Separable := by
    rw [heq]
    have hlc : (g.map φ).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero hg0)
    refine Polynomial.Separable.unit_mul (IsUnit.map Polynomial.C hlc.isUnit) ?_
    let rFin := (g.map φ).roots.toFinset
    have hval : rFin.1 = (g.map φ).roots :=
      (Multiset.toFinset_val _).trans hnodup.dedup
    have hprod : ((g.map φ).roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        ∏ a ∈ rFin, (Polynomial.X - Polynomial.C a) := by
      rw [← hval]
      rfl
    rw [hprod, ← Finset.prod_coe_sort]
    refine Polynomial.separable_prod (fun x y hxy ↦ ?_) (fun _ ↦ Polynomial.separable_X_sub_C)
    have hne : (x : L) ≠ (y : L) := Subtype.coe_injective.ne hxy
    have hsub : (y : L) - (x : L) ≠ 0 := sub_ne_zero.mpr hne.symm
    refine ⟨Polynomial.C ((y : L) - (x : L))⁻¹, -Polynomial.C ((y : L) - (x : L))⁻¹, ?_⟩
    calc Polynomial.C ((y : L) - (x : L))⁻¹ * (Polynomial.X - Polynomial.C (x : L)) +
          -Polynomial.C ((y : L) - (x : L))⁻¹ * (Polynomial.X - Polynomial.C (y : L))
        = Polynomial.C (((y : L) - (x : L))⁻¹ * ((y : L) - (x : L))) := by
          simp only [map_mul, map_sub]
          ring
      _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]
  exact (Polynomial.separable_map φ).mp hsepφ

private lemma not_sq_dvd_map_of {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {d : ℕ} {F : homogeneousSubmodule (Fin 2) K d}
    (hX1 : ¬ (X 1 ^ 2 ∣ (F : MvPolynomial (Fin 2) K)))
    (hsep : Polynomial.Separable
      (aeval ![Polynomial.X, (1 : Polynomial K)] (F : MvPolynomial (Fin 2) K)))
    (a b : L) (hab : (a, b) ≠ (0, 0)) :
    ¬ (C a * X 0 + C b * X 1) ^ 2 ∣ (F : MvPolynomial (Fin 2) K).map φ := by
  set g : Polynomial K := aeval ![Polynomial.X, (1 : Polynomial K)] (F : MvPolynomial (Fin 2) K)
  have hgd : g.natDegree ≤ d := F.2.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp
  have hFφ : (g.map φ).homogenize d = (F : MvPolynomial (Fin 2) K).map φ := by
    rw [← aeval_X_one_map φ (F : MvPolynomial (Fin 2) K)]
    exact Polynomial.homogenize_eq_of_isHomogeneous (F.2.map φ) rfl
  have hX1φ : ¬ (X 1 ^ 2 ∣ (F : MvPolynomial (Fin 2) K).map φ) :=
    (not_X_one_sq_dvd_map_iff φ F).mpr hX1
  intro hdiv
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b ≠ 0 := fun hb0 ↦ hab (Prod.ext rfl hb0)
    apply hX1φ
    have hdiv' : C b ^ 2 * X 1 ^ 2 ∣ (F : MvPolynomial (Fin 2) K).map φ := by
      refine dvd_trans (dvd_of_eq ?_) hdiv
      simp [mul_pow]
    exact dvd_of_mul_left_dvd hdiv'
  · have hsqfree : Squarefree (g.map φ) := (hsep.map : (g.map φ).Separable).squarefree
    obtain ⟨Q, hQ⟩ := hdiv
    have hdvd : (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ 2 ∣ g.map φ := by
      refine ⟨aeval ![(Polynomial.X : Polynomial L), 1] Q, ?_⟩
      have h1 := congrArg (aeval ![(Polynomial.X : Polynomial L), 1]) hQ
      rw [← hFφ, Polynomial.aeval_homogenize_X_one _
        ((Polynomial.natDegree_map_eq_of_injective φ.injective g).trans_le hgd)] at h1
      simpa [map_mul, map_pow, map_add] using h1
    have hdeg : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 :=
      Polynomial.natDegree_linear ha
    have hunit : IsUnit (Polynomial.C a * Polynomial.X + Polynomial.C b) :=
      hsqfree _ (by simpa [sq] using hdvd)
    rw [Polynomial.natDegree_eq_zero_of_isUnit hunit] at hdeg
    exact one_ne_zero hdeg.symm

/-- Characterization of `NonzeroDiscriminant`: a binary form $F$ of degree $d$ over a field $K$
has nonzero discriminant iff $X_1^2 \nmid F$ and its dehomogenization $F(X, 1)$ is separable. -/
theorem nonzeroDiscriminant_iff_not_X_one_sq_dvd_and_separable {K : Type*} [Field K] {d : ℕ}
    (F : homogeneousSubmodule (Fin 2) K d) :
    NonzeroDiscriminant F ↔
      ¬ (X 1 ^ 2 ∣ (F : MvPolynomial (Fin 2) K)) ∧
      Polynomial.Separable
        (aeval ![Polynomial.X, (1 : Polynomial K)] (F : MvPolynomial (Fin 2) K)) := by
  let φ := algebraMap K (AlgebraicClosure K)
  set g : Polynomial K := aeval ![Polynomial.X, (1 : Polynomial K)] (F : MvPolynomial (Fin 2) K)
  have hgd : g.natDegree ≤ d := F.2.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp
  have hF : g.homogenize d = (F : MvPolynomial (Fin 2) K) :=
    Polynomial.homogenize_eq_of_isHomogeneous F.2 rfl
  have hFφ : (g.map φ).homogenize d = (F : MvPolynomial (Fin 2) K).map φ := by
    rw [← aeval_X_one_map φ (F : MvPolynomial (Fin 2) K)]
    exact Polynomial.homogenize_eq_of_isHomogeneous (F.2.map φ) rfl
  constructor
  · intro hnd
    have hF0 : F ≠ 0 := hnd.ne_zero
    have hg0 : g ≠ 0 := fun h ↦
      hF0 (Subtype.ext (by rw [← hF, h, Polynomial.homogenize_zero]; rfl))
    have hX1 : ¬ (X 1 ^ 2 ∣ (F : MvPolynomial (Fin 2) K)) := by
      rw [← not_X_one_sq_dvd_map_iff φ F]
      simpa using hnd 0 1 (by simp)
    refine ⟨hX1, separable_of_not_sq_dvd_homogenize φ hgd hg0 fun a hdiv ↦ ?_⟩
    apply hnd 1 (-a) (by simp)
    rw [← hFφ]
    refine dvd_trans (dvd_of_eq ?_) hdiv
    simp [sub_eq_add_neg]
  · rintro ⟨hX1, hsep⟩
    exact not_sq_dvd_map_of φ hX1 hsep

/-- Discriminant nonvanishing transfers to any field extension $L / K$: $(F \otimes_K L)$ has no
squared linear factor over $L$. -/
theorem NonzeroDiscriminant.not_sq_dvd_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d : ℕ} {F : homogeneousSubmodule (Fin 2) K d} (hF : NonzeroDiscriminant F)
    (a b : L) (hab : (a, b) ≠ (0, 0)) :
    ¬ (C a * X 0 + C b * X 1) ^ 2 ∣
      (F : MvPolynomial (Fin 2) K).map (algebraMap K L) := by
  obtain ⟨hX1, hsep⟩ := (nonzeroDiscriminant_iff_not_X_one_sq_dvd_and_separable F).mp hF
  exact not_sq_dvd_map_of (algebraMap K L) hX1 hsep a b hab

private lemma linearSubst_linear_form {L : Type*} [CommRing L]
    (M : Matrix (Fin 2) (Fin 2) L) (a b : L) :
    linearSubst M (C a * X 0 + C b * X 1) =
      C (a * M 0 0 + b * M 1 0) * X 0 + C (a * M 0 1 + b * M 1 1) * X 1 := by
  simp [Fin.sum_univ_two]
  ring

private lemma linearSubst_dvd_of_dvd {L : Type*} [CommRing L]
    (M : Matrix (Fin 2) (Fin 2) L) {P Q : MvPolynomial (Fin 2) L} (h : P ∣ Q) :
    linearSubst M P ∣ linearSubst M Q :=
  map_dvd (linearSubst M).toRingHom h

private lemma linear_pair_ne_zero_of_mul_eq_one {L : Type*} [Field L]
    {M Minv : Matrix (Fin 2) (Fin 2) L} (hM : M * Minv = 1) {a b : L}
    (hab : (a, b) ≠ (0, 0)) :
    (a * Minv 0 0 + b * Minv 1 0, a * Minv 0 1 + b * Minv 1 1) ≠ (0, 0) := by
  intro h0
  obtain ⟨ha', hb'⟩ := Prod.ext_iff.mp h0
  have hvec : Minv.transpose *ᵥ ![a, b] = 0 := by
    ext i
    fin_cases i
    · simpa [mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using ha'
    · simpa [mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hb'
  have hdet : Minv.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    intro hd
    have h1 := congrArg Matrix.det hM
    rw [Matrix.det_mul, hd, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hab0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hvec
  exact hab (Prod.ext (congrFun hab0 0) (congrFun hab0 1))

private lemma nonzeroDiscriminant_actMatrix_of {K : Type*} [Field K] {d : ℕ}
    (F : homogeneousSubmodule (Fin 2) K d) (γ : GL (Fin 2) K) (hF : NonzeroDiscriminant F) :
    NonzeroDiscriminant (actMatrix F (γ : Matrix (Fin 2) (Fin 2) K)) := by
  let φ := algebraMap K (AlgebraicClosure K)
  let M : Matrix (Fin 2) (Fin 2) (AlgebraicClosure K) := (γ : Matrix (Fin 2) (Fin 2) K).map φ
  let Minv : Matrix (Fin 2) (Fin 2) (AlgebraicClosure K) :=
    ((γ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).map φ
  have hMMinv : M * Minv = 1 := by
    simp only [M, Minv, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one, map_zero, map_one]
  intro a b hab hdiv
  rw [coe_actMatrix, map_linearSubst] at hdiv
  have hdiv' := linearSubst_dvd_of_dvd Minv hdiv
  rw [← linearSubst_mul_apply, hMMinv, linearSubst_one, AlgHom.id_apply,
    map_pow, linearSubst_linear_form] at hdiv'
  exact hF _ _ (linear_pair_ne_zero_of_mul_eq_one hMMinv hab) hdiv'

/-- Discriminant nonvanishing is invariant under the right action of $\mathrm{GL}_2(K)$. -/
@[simp]
theorem nonzeroDiscriminant_actMatrix_iff {K : Type*} [Field K] {d : ℕ}
    (F : homogeneousSubmodule (Fin 2) K d) (γ : GL (Fin 2) K) :
    NonzeroDiscriminant (actMatrix F (γ : Matrix (Fin 2) (Fin 2) K)) ↔
      NonzeroDiscriminant F := by
  refine ⟨fun hγ ↦ ?_, nonzeroDiscriminant_actMatrix_of F γ⟩
  have hinv := nonzeroDiscriminant_actMatrix_of
    (actMatrix F (γ : Matrix (Fin 2) (Fin 2) K)) γ⁻¹ hγ
  rwa [← actMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, actMatrix_one] at hinv

/-- Scaling a binary form by a nonzero scalar preserves `NonzeroDiscriminant`. -/
theorem nonzeroDiscriminant_smul {K : Type*} [Field K] {d : ℕ} {c : K} (hc : c ≠ 0)
    (F : homogeneousSubmodule (Fin 2) K d) :
    NonzeroDiscriminant (c • F) ↔ NonzeroDiscriminant F := by
  have hunit : IsUnit (C (algebraMap K (AlgebraicClosure K) c) :
      MvPolynomial (Fin 2) (AlgebraicClosure K)) :=
    IsUnit.map C ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hc).isUnit
  refine ⟨fun h a b hab hdvd ↦ h a b hab ?_, fun h a b hab hdvd ↦ ?_⟩
  · simpa [Submodule.coe_smul, smul_eq_C_mul] using dvd_mul_of_dvd_right hdvd _
  · rw [Submodule.coe_smul, smul_eq_C_mul, map_mul, map_C] at hdvd
    exact h a b hab (hunit.dvd_mul_left.mp hdvd)

/-- Over a field of characteristic zero, $X^d + Y^d$ has nonzero discriminant for all $d \ge 1$. -/
theorem nonzeroDiscriminant_sumPowForm {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (hd : 1 ≤ d) :
    NonzeroDiscriminant (sumPowForm K d) := by
  rw [nonzeroDiscriminant_iff_not_X_one_sq_dvd_and_separable]
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ⟩
    have h0 := congrArg (MvPolynomial.eval ![(1 : K), (0 : K)]) hQ
    simp [coe_sumPowForm, zero_pow (by omega : d ≠ 0)] at h0
  · set p : Polynomial K := Polynomial.X ^ d + 1
    have hp : aeval ![(Polynomial.X : Polynomial K), (1 : Polynomial K)]
        (sumPowForm K d : MvPolynomial (Fin 2) K) = p := by
      simp [p, coe_sumPowForm]
    rw [hp]
    have hderiv : Polynomial.derivative p = Polynomial.C (d : K) * Polynomial.X ^ (d - 1) := by
      simp [p, Polynomial.derivative_X_pow]
    have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨1, -(Polynomial.C (d : K)⁻¹ * Polynomial.X), ?_⟩
    rw [hderiv]
    have hpow : (Polynomial.X : Polynomial K) ^ (d - 1) * Polynomial.X = Polynomial.X ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    calc 1 * p + -(Polynomial.C (d : K)⁻¹ * Polynomial.X) *
          (Polynomial.C (d : K) * Polynomial.X ^ (d - 1))
        = (Polynomial.X ^ d + 1) -
            (Polynomial.C (d : K) * Polynomial.C (d : K)⁻¹) *
              (Polynomial.X ^ (d - 1) * Polynomial.X) := by
          simp only [p]
          ring
      _ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hdK, map_one, one_mul, hpow, add_sub_cancel_left]

end Discriminant

/-! ### $\mathrm{GL}_2(\mathbb{Z})$-equivalence and integral value sets -/

section EquivalenceAndValueSet

/-- Two binary forms $F, G$ of degree $d$ over $R$ are $\mathrm{GL}_2(\mathbb{Z})$-equivalent
($F \sim_{\mathrm{GL}_2(\mathbb{Z})} G$) if $G = F \circ \gamma$ for some
$\gamma \in \mathrm{GL}_2(\mathbb{Z})$. -/
def IsGL2ZEquiv {R : Type*} [CommRing R] {d : ℕ}
    (F G : homogeneousSubmodule (Fin 2) R d) : Prop :=
  ∃ γ : GL (Fin 2) ℤ, actMatrix F ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom R)) = G

theorem isGL2ZEquiv_refl {R : Type*} [CommRing R] {d : ℕ}
    (F : homogeneousSubmodule (Fin 2) R d) : IsGL2ZEquiv F F :=
  ⟨1, by simp⟩

theorem isGL2ZEquiv_symm {R : Type*} [CommRing R] {d : ℕ}
    {F G : homogeneousSubmodule (Fin 2) R d} (h : IsGL2ZEquiv F G) : IsGL2ZEquiv G F := by
  rcases h with ⟨γ, rfl⟩
  refine ⟨γ⁻¹, ?_⟩
  simp only [← actMatrix_mul, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one, map_zero, map_one,
    actMatrix_one]

theorem isGL2ZEquiv_trans {R : Type*} [CommRing R] {d : ℕ}
    {F G H : homogeneousSubmodule (Fin 2) R d}
    (hFG : IsGL2ZEquiv F G) (hGH : IsGL2ZEquiv G H) : IsGL2ZEquiv F H := by
  rcases hFG with ⟨γ₁, rfl⟩
  rcases hGH with ⟨γ₂, rfl⟩
  refine ⟨γ₁ * γ₂, ?_⟩
  rw [Units.val_mul, Matrix.map_mul, actMatrix_mul]

theorem isGL2ZEquiv_equivalence (R : Type*) [CommRing R] (d : ℕ) :
    Equivalence (IsGL2ZEquiv (R := R) (d := d)) :=
  ⟨isGL2ZEquiv_refl, isGL2ZEquiv_symm, isGL2ZEquiv_trans⟩

/-- Discriminant nonvanishing is preserved by $\mathrm{GL}_2(\mathbb{Z})$-equivalence. -/
theorem nonzeroDiscriminant_of_isGL2ZEquiv {K : Type*} [Field K] {d : ℕ}
    {F G : homogeneousSubmodule (Fin 2) K d}
    (hFG : IsGL2ZEquiv F G) (hF : NonzeroDiscriminant F) : NonzeroDiscriminant G := by
  rcases hFG with ⟨γ, rfl⟩
  let γK : GL (Fin 2) K := Matrix.GeneralLinearGroup.map (Int.castRingHom K) γ
  have hval : ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K)) =
      (γK : Matrix (Fin 2) (Fin 2) K) := rfl
  rw [hval, nonzeroDiscriminant_actMatrix_iff]
  exact hF

/-- The integral value set $F(\mathbb{Z}^2) = \{ F(x, y) : (x, y) \in \mathbb{Z}^2 \}$ of a
binary form $F$ of degree $d$ over $R$. -/
def valueSet {R : Type*} [CommRing R] {d : ℕ}
    (F : homogeneousSubmodule (Fin 2) R d) : Set R :=
  { r : R | ∃ x y : ℤ, evalForm F (x : R) (y : R) = r }

@[simp]
theorem mem_valueSet_iff {R : Type*} [CommRing R] {d : ℕ}
    (F : homogeneousSubmodule (Fin 2) R d) (r : R) :
    r ∈ valueSet F ↔ ∃ x y : ℤ, evalForm F (x : R) (y : R) = r :=
  Iff.rfl

/-- $\mathrm{GL}_2(\mathbb{Z})$-equivalent binary forms have the same integral value set
$F(\mathbb{Z}^2)$. -/
theorem valueSet_eq_of_isGL2ZEquiv {R : Type*} [CommRing R] {d : ℕ}
    {F G : homogeneousSubmodule (Fin 2) R d} (h : IsGL2ZEquiv F G) :
    valueSet F = valueSet G := by
  suffices hsub : ∀ {A B : homogeneousSubmodule (Fin 2) R d},
      IsGL2ZEquiv A B → valueSet B ⊆ valueSet A from
    Set.Subset.antisymm (hsub (isGL2ZEquiv_symm h)) (hsub h)
  rintro A B ⟨γ, rfl⟩ r ⟨x, y, rfl⟩
  let M : Matrix (Fin 2) (Fin 2) ℤ := γ
  refine ⟨M 0 0 * x + M 0 1 * y, M 1 0 * x + M 1 1 * y, ?_⟩
  simp only [evalForm_actMatrix, Matrix.map_apply, Int.cast_add, Int.cast_mul, M]
  rfl

/-! ### Extraordinary pairs and forms -/

/-- A pair $(F_1, F_2)$ of degree-$d$ binary forms over a field $K$ is *extraordinary* if both
have nonzero discriminant, they have the same value set $F_1(\mathbb{Z}^2) = F_2(\mathbb{Z}^2)$,
and they are not $\mathrm{GL}_2(\mathbb{Z})$-equivalent. -/
def IsExtraordinaryPair {K : Type*} [Field K] {d : ℕ}
    (F₁ F₂ : homogeneousSubmodule (Fin 2) K d) : Prop :=
  NonzeroDiscriminant F₁ ∧ NonzeroDiscriminant F₂ ∧
    valueSet F₁ = valueSet F₂ ∧ ¬ IsGL2ZEquiv F₁ F₂

/-- A degree-$d$ binary form $F$ over $K$ is *extraordinary* if there exists $G$ such that
$(F, G)$ is an extraordinary pair. -/
def IsExtraordinaryForm {K : Type*} [Field K] {d : ℕ}
    (F : homogeneousSubmodule (Fin 2) K d) : Prop :=
  ∃ G : homogeneousSubmodule (Fin 2) K d, IsExtraordinaryPair F G

theorem IsExtraordinaryPair.symm {K : Type*} [Field K] {d : ℕ}
    {F₁ F₂ : homogeneousSubmodule (Fin 2) K d} (h : IsExtraordinaryPair F₁ F₂) :
    IsExtraordinaryPair F₂ F₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun h21 ↦ h.2.2.2 (isGL2ZEquiv_symm h21)⟩

theorem IsExtraordinaryPair.nonzeroDiscriminant_left {K : Type*} [Field K] {d : ℕ}
    {F₁ F₂ : homogeneousSubmodule (Fin 2) K d} (h : IsExtraordinaryPair F₁ F₂) :
    NonzeroDiscriminant F₁ :=
  h.1

theorem IsExtraordinaryPair.nonzeroDiscriminant_right {K : Type*} [Field K] {d : ℕ}
    {F₁ F₂ : homogeneousSubmodule (Fin 2) K d} (h : IsExtraordinaryPair F₁ F₂) :
    NonzeroDiscriminant F₂ :=
  h.2.1

theorem IsExtraordinaryForm.nonzeroDiscriminant {K : Type*} [Field K] {d : ℕ}
    {F : homogeneousSubmodule (Fin 2) K d} (h : IsExtraordinaryForm F) :
    NonzeroDiscriminant F :=
  h.choose_spec.1

theorem IsExtraordinaryPair.isGL2ZEquiv_congr {K : Type*} [Field K] {d : ℕ}
    {F₁ F₂ G₁ G₂ : homogeneousSubmodule (Fin 2) K d}
    (h1 : IsGL2ZEquiv F₁ G₁) (h2 : IsGL2ZEquiv F₂ G₂)
    (hF : IsExtraordinaryPair F₁ F₂) : IsExtraordinaryPair G₁ G₂ := by
  refine ⟨nonzeroDiscriminant_of_isGL2ZEquiv h1 hF.1,
    nonzeroDiscriminant_of_isGL2ZEquiv h2 hF.2.1, ?_, ?_⟩
  · rw [← valueSet_eq_of_isGL2ZEquiv h1, ← valueSet_eq_of_isGL2ZEquiv h2, hF.2.2.1]
  · intro hG
    exact hF.2.2.2 (isGL2ZEquiv_trans h1 (isGL2ZEquiv_trans hG (isGL2ZEquiv_symm h2)))

theorem IsExtraordinaryForm.of_isGL2ZEquiv {K : Type*} [Field K] {d : ℕ}
    {F G : homogeneousSubmodule (Fin 2) K d}
    (hFG : IsGL2ZEquiv F G) (hF : IsExtraordinaryForm F) : IsExtraordinaryForm G := by
  rcases hF with ⟨H, hFH⟩
  exact ⟨H, hFH.isGL2ZEquiv_congr hFG (isGL2ZEquiv_refl H)⟩

theorem not_isExtraordinaryPair_of_isGL2ZEquiv {K : Type*} [Field K] {d : ℕ}
    {F₁ F₂ : homogeneousSubmodule (Fin 2) K d} (h : IsGL2ZEquiv F₁ F₂) :
    ¬ IsExtraordinaryPair F₁ F₂ :=
  fun hExt ↦ hExt.2.2.2 h

end EquivalenceAndValueSet

end NumberTheory.BinaryFormValueSet
