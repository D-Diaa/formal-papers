module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ThetaChern
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Flag-Bundle Pushforward Polynomials and Binomial Transform

This module defines the $K$-theoretic pushforward operators for iterated projective flag bundles
$\mathbb{P}(E_{p-1}) \to \cdots \to \mathbb{P}(E_0) \to X$, proves positivity of the
inverse-factorial Hankel determinant, and establishes the formal power-series binomial transform
identity conjugating the flag pushforward into Chern-root variables $\Delta_j = 1 - t_j$.

## Main declarations

* `invFactorialMatrix`, `det_invFactorialMatrix_pos`, `det_invFactorial_pow`: the $p \times p$
  inverse-factorial Hankel matrix $(1/(q + j - i)!)$, strict positivity of its determinant, and
  its scaling law for powers in a $\mathbb{Q}$-algebra.
* `FlagVar`, `varE`, `varF`, `varT`, `liftStep`, `liftBase`, `flagSplitEquiv`, `polyEvalSeq`:
  variable types, step/base polynomial inclusions, splitting off the last tautological variable
  $T_m$, and linear evaluation of univariate polynomials at a sequence.
* `binomTransformSeq`, `binomTransform`, `binomTransform_prod_geomSeries`,
  `one_sub_X_pow_mul_binomTransform_prod_one_sub`: the binomial transform on sequences and formal
  power series and its identities on geometric series and linear factors.
* `symKernSeries`, `symKernPoly`, `flagPushStep`, `flagPushIter`, `koszulFlagPoly`, `deltaInv`,
  `brillPushDeltaPoly`, `deltaPushStep`, `deltaPushIter`,
  `binomTransform_map_deltaInv_symKernSeries`, `deltaPushStep_eq_polyEvalSeq`: the formal
  Segre–Chern kernel series, $K$-theoretic and Chern-root flag-bundle pushforward operators, and
  the conjugated pushforward evaluation formula.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherModuli.FlagPushPoly

open scoped BigOperators
open CurvePowerCohom

/-! ### Inverse-factorial Hankel matrix and positivity of its determinant -/

/-- The $p \times p$ inverse-factorial matrix with $(i, j)$ entry $\frac{1}{(q + j - i)!}$ for
$i \le q + j$ and $0$ otherwise. -/
def invFactorialMatrix (p q : ℕ) : Matrix (Fin p) (Fin p) ℚ :=
  Matrix.of fun i j ↦
    if (i : ℕ) ≤ q + (j : ℕ) then ((q + (j : ℕ) - (i : ℕ)).factorial : ℚ)⁻¹ else 0

/-- Entrywise definitional formula for `invFactorialMatrix p q i j`. -/
lemma invFactorialMatrix_apply (p q : ℕ) (i j : Fin p) :
    invFactorialMatrix p q i j =
      if (i : ℕ) ≤ q + (j : ℕ) then ((q + (j : ℕ) - (i : ℕ)).factorial : ℚ)⁻¹ else 0 := rfl

/-- The determinant of `invFactorialMatrix p q` is strictly positive for all $p, q \in \mathbb{N}$.
-/
theorem det_invFactorialMatrix_pos (p q : ℕ) : 0 < (invFactorialMatrix p q).det := by
  let rev : Equiv.Perm (Fin p) := Fin.revPerm
  have hrev : ((invFactorialMatrix p q).submatrix rev rev).det = (invFactorialMatrix p q).det :=
    Matrix.det_submatrix_equiv_self rev (invFactorialMatrix p q)
  rw [← hrev]
  let w : Fin p → ℚ := fun i ↦ ((q + (i : ℕ)).factorial : ℚ)
  have hw_pos : 0 < ∏ i : Fin p, w i :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hscale :
      (Matrix.of fun i j : Fin p ↦
        (descPochhammer ℚ (j : ℕ)).eval ((q + (i : ℕ) : ℕ) : ℚ)).det =
      (∏ i : Fin p, w i) * ((invFactorialMatrix p q).submatrix rev rev).det := by
    have hmat :
        (Matrix.of fun i j : Fin p ↦
          (descPochhammer ℚ (j : ℕ)).eval ((q + (i : ℕ) : ℕ) : ℚ)) =
        Matrix.of fun i j : Fin p ↦
          w i * ((invFactorialMatrix p q).submatrix rev rev i j) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, invFactorialMatrix_apply,
        descPochhammer_eval_eq_descFactorial]
      have hri : ((rev i : Fin p) : ℕ) = p - 1 - (i : ℕ) := by
        simp only [rev, Fin.revPerm_apply, Fin.val_rev]
        omega
      have hrj : ((rev j : Fin p) : ℕ) = p - 1 - (j : ℕ) := by
        simp only [rev, Fin.revPerm_apply, Fin.val_rev]
        omega
      rw [hri, hrj]
      have hiff : p - 1 - (i : ℕ) ≤ q + (p - 1 - (j : ℕ)) ↔ (j : ℕ) ≤ q + (i : ℕ) := by
        omega
      by_cases hij : (j : ℕ) ≤ q + (i : ℕ)
      · rw [ite_eq_left (hiff.mpr hij)]
        have hsub : q + (p - 1 - (j : ℕ)) - (p - 1 - (i : ℕ)) = q + (i : ℕ) - (j : ℕ) := by
          omega
        rw [hsub]
        have hfac : ((q + (i : ℕ) - (j : ℕ)).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmul_nat :
            (q + (i : ℕ)).descFactorial (j : ℕ) * (q + (i : ℕ) - (j : ℕ)).factorial =
              (q + (i : ℕ)).factorial := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (j : ℕ).factorial]
          exact Nat.choose_mul_factorial_mul_factorial hij
        have hmul_q :
            (((q + (i : ℕ)).descFactorial (j : ℕ) : ℚ)) *
                ((q + (i : ℕ) - (j : ℕ)).factorial : ℚ) = w i := by
          change (((q + (i : ℕ)).descFactorial (j : ℕ) : ℚ)) *
              ((q + (i : ℕ) - (j : ℕ)).factorial : ℚ) = ((q + (i : ℕ)).factorial : ℚ)
          exact_mod_cast hmul_nat
        exact (eq_mul_inv_iff_mul_eq₀ hfac).mpr hmul_q
      · rw [ite_eq_right (fun h ↦ hij (hiff.mp h)), mul_zero,
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
    rw [hmat, Matrix.det_mul_column]
  have hvand :
      (Matrix.vandermonde fun i : Fin p ↦ ((q + (i : ℕ) : ℕ) : ℚ)).det =
      (Matrix.of fun i j : Fin p ↦
        (descPochhammer ℚ (j : ℕ)).eval ((q + (i : ℕ) : ℕ) : ℚ)).det :=
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i : Fin p ↦ ((q + (i : ℕ) : ℕ) : ℚ))
      (fun j : Fin p ↦ descPochhammer ℚ (j : ℕ))
      (fun j ↦ descPochhammer_natDegree ℚ (j : ℕ))
      (fun j ↦ monic_descPochhammer ℚ (j : ℕ))
  have hvand_pos :
      0 < (Matrix.vandermonde fun i : Fin p ↦ ((q + (i : ℕ) : ℕ) : ℚ)).det := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hlt : ((q + (i : ℕ) : ℕ) : ℚ) < ((q + (j : ℕ) : ℕ) : ℚ) := by
      have hnat : q + (i : ℕ) < q + (j : ℕ) := Nat.add_lt_add_left hij q
      exact_mod_cast hnat
    linarith
  rw [hvand, hscale] at hvand_pos
  exact pos_of_mul_pos_right hvand_pos (le_of_lt hw_pos)

/-- Scaling a determinant of `invFactorialMatrix`-weighted powers factors out `a ^ (p * q)`. -/
lemma det_invFactorial_pow {R : Type*} [CommRing R] [Algebra ℚ R] (p q : ℕ) (a : R) :
    Matrix.det (Matrix.of fun i j : Fin p ↦
      if (i : ℕ) ≤ q + (j : ℕ) then
        (((q + (j : ℕ) - (i : ℕ)).factorial : ℚ)⁻¹ • a ^ (q + (j : ℕ) - (i : ℕ)))
      else 0) = (invFactorialMatrix p q).det • a ^ (p * q) := by
  rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsign : ∀ (u : ℤˣ) (x : ℚ) (y : R),
      ((u : ℤ) : R) * (x • y) = (((u : ℤ) : ℚ) * x) • y := by
    intro u x y
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_intCast, mul_assoc]
  rw [← hsign]
  congr 1
  by_cases hall : ∀ i : Fin p, ((σ i : Fin p) : ℕ) ≤ q + (i : ℕ)
  · have h1 : ∀ i : Fin p,
        (Matrix.of fun r s : Fin p ↦
          if (r : ℕ) ≤ q + (s : ℕ) then
            (((q + (s : ℕ) - (r : ℕ)).factorial : ℚ)⁻¹ • a ^ (q + (s : ℕ) - (r : ℕ)))
          else 0) (σ i) i =
        (invFactorialMatrix p q (σ i) i) • a ^ (q + (i : ℕ) - ((σ i : Fin p) : ℕ)) := by
      intro i
      simp only [Matrix.of_apply, invFactorialMatrix_apply, ite_eq_left (hall i)]
    simp_rw [h1, Algebra.smul_def]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    congr 2
    have hsum_int :
        (∑ i : Fin p, ((q + (i : ℕ) - ((σ i : Fin p) : ℕ) : ℕ) : ℤ)) = ((p * q : ℕ) : ℤ) := by
      have hterm : ∀ i : Fin p,
          ((q + (i : ℕ) - ((σ i : Fin p) : ℕ) : ℕ) : ℤ) =
            (q : ℤ) + ((i : ℕ) : ℤ) - (((σ i : Fin p) : ℕ) : ℤ) := by
        intro i
        have hi := hall i
        omega
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hperm : (∑ i : Fin p, (((σ i : Fin p) : ℕ) : ℤ)) = ∑ i : Fin p, ((i : ℕ) : ℤ) :=
        Equiv.sum_comp σ (fun i : Fin p ↦ ((i : ℕ) : ℤ))
      rw [hperm, add_sub_cancel_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
    exact_mod_cast hsum_int
  · push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    have hlhs :
        (∏ i : Fin p,
          (Matrix.of fun r s : Fin p ↦
            if (r : ℕ) ≤ q + (s : ℕ) then
              (((q + (s : ℕ) - (r : ℕ)).factorial : ℚ)⁻¹ • a ^ (q + (s : ℕ) - (r : ℕ)))
            else 0) (σ i) i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [Matrix.of_apply, Nat.not_le.mpr hi₀]
    have hrhs : (∏ i : Fin p, invFactorialMatrix p q (σ i) i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [invFactorialMatrix_apply, Nat.not_le.mpr hi₀]
    rw [hlhs, hrhs, zero_smul]

/-! ### Flag-bundle variables, polynomial splitting, and sequence evaluation -/

/-- Variables for the $m$-step flag bundle above $X$:
`eVar` represents the $e$ filtration line-bundle classes of $E_0$,
`fVar` represents the $f$ target line-bundle classes of $F$,
`tVar` represents the $m$ tautological line-bundle classes $\mathcal{O}_{Y_{i+1}}(1)$. -/
inductive FlagVar (e f m : ℕ) : Type
  /-- Filtration line-bundle variable $t_j$ of the base bundle $E_0$ for $j \in \mathrm{Fin}\, e$.
  -/
  | eVar : Fin e → FlagVar e f m
  /-- Target line-bundle variable $u_r$ of $F$ for $r \in \mathrm{Fin}\, f$. -/
  | fVar : Fin f → FlagVar e f m
  /-- Tautological line-bundle variable $T_i$ of $\mathcal{O}_{Y_{i+1}}(1)$ for
  $i \in \mathrm{Fin}\, m$. -/
  | tVar : Fin m → FlagVar e f m
  deriving DecidableEq

/-- Variable $t_j$ for the $j$-th filtration quotient of $E_0$. -/
noncomputable def varE (e f m : ℕ) (j : Fin e) : MvPolynomial (FlagVar e f m) ℤ :=
  MvPolynomial.X (.eVar j)

/-- Variable $u_r$ for the $r$-th target line bundle. -/
noncomputable def varF (e f m : ℕ) (r : Fin f) : MvPolynomial (FlagVar e f m) ℤ :=
  MvPolynomial.X (.fVar r)

/-- Variable $T_i$ for the $i$-th tautological quotient line bundle $\mathcal{O}_{Y_{i+1}}(1)$. -/
noncomputable def varT (e f m : ℕ) (i : Fin m) : MvPolynomial (FlagVar e f m) ℤ :=
  MvPolynomial.X (.tVar i)

/-- Definitional unfolding of `varE` as `MvPolynomial.X (.eVar j)`. -/
lemma varE_def (e f m : ℕ) (j : Fin e) : varE e f m j = MvPolynomial.X (.eVar j) := rfl

/-- Definitional unfolding of `varF` as `MvPolynomial.X (.fVar r)`. -/
lemma varF_def (e f m : ℕ) (r : Fin f) : varF e f m r = MvPolynomial.X (.fVar r) := rfl

/-- Definitional unfolding of `varT` as `MvPolynomial.X (.tVar i)`. -/
lemma varT_def (e f m : ℕ) (i : Fin m) : varT e f m i = MvPolynomial.X (.tVar i) := rfl

/-- Embedding of variables from step $m$ to step $m + 1$. -/
def flagVarStepEmb (e f m : ℕ) : FlagVar e f m → FlagVar e f (m + 1)
  | .eVar j => .eVar j
  | .fVar r => .fVar r
  | .tVar i => .tVar i.castSucc

/-- Embedding of base variables (step $0$) into step $m$. -/
def flagVarBaseEmb (e f m : ℕ) : FlagVar e f 0 → FlagVar e f m
  | .eVar j => .eVar j
  | .fVar r => .fVar r
  | .tVar i => Fin.elim0 i

/-- Algebra inclusion $\mathbb{Z}[\mathrm{FlagVar}\, e\, f\, m] \to
\mathbb{Z}[\mathrm{FlagVar}\, e\, f\, (m + 1)]$. -/
noncomputable def liftStep (e f m : ℕ) :
    MvPolynomial (FlagVar e f m) ℤ →ₐ[ℤ] MvPolynomial (FlagVar e f (m + 1)) ℤ :=
  MvPolynomial.rename (flagVarStepEmb e f m)

/-- Algebra inclusion $\mathbb{Z}[\mathrm{FlagVar}\, e\, f\, 0] \to
\mathbb{Z}[\mathrm{FlagVar}\, e\, f\, m]$. -/
noncomputable def liftBase (e f m : ℕ) :
    MvPolynomial (FlagVar e f 0) ℤ →ₐ[ℤ] MvPolynomial (FlagVar e f m) ℤ :=
  MvPolynomial.rename (flagVarBaseEmb e f m)

/-- `liftStep` preserves the filtration variables `varE`. -/
@[simp] lemma liftStep_varE (e f m : ℕ) (j : Fin e) :
    liftStep e f m (varE e f m j) = varE e f (m + 1) j := by
  simp [liftStep, varE, flagVarStepEmb]

/-- `liftStep` preserves the target variables `varF`. -/
@[simp] lemma liftStep_varF (e f m : ℕ) (r : Fin f) :
    liftStep e f m (varF e f m r) = varF e f (m + 1) r := by
  simp [liftStep, varF, flagVarStepEmb]

/-- `liftStep` maps `varT e f m i` to `varT e f (m + 1) i.castSucc`. -/
@[simp] lemma liftStep_varT (e f m : ℕ) (i : Fin m) :
    liftStep e f m (varT e f m i) = varT e f (m + 1) i.castSucc := by
  simp [liftStep, varT, flagVarStepEmb]

/-- `liftBase` preserves the filtration variables `varE`. -/
@[simp] lemma liftBase_varE (e f m : ℕ) (j : Fin e) :
    liftBase e f m (varE e f 0 j) = varE e f m j := by
  simp [liftBase, varE, flagVarBaseEmb]

/-- `liftBase` preserves the target variables `varF`. -/
@[simp] lemma liftBase_varF (e f m : ℕ) (r : Fin f) :
    liftBase e f m (varF e f 0 r) = varF e f m r := by
  simp [liftBase, varF, flagVarBaseEmb]

/-- At step $0$, `liftBase` is the identity map. -/
@[simp] lemma liftBase_zero (e f : ℕ) (P : MvPolynomial (FlagVar e f 0) ℤ) :
    liftBase e f 0 P = P := by
  have hid : flagVarBaseEmb e f 0 = id := by
    funext v
    cases v with
    | eVar _ => rfl
    | fVar _ => rfl
    | tVar i => exact Fin.elim0 i
  simp [liftBase, hid]

/-- Composing `liftBase` at step $m$ with `liftStep` gives `liftBase` at step $m + 1$. -/
lemma liftStep_comp_liftBase (e f m : ℕ) (P : MvPolynomial (FlagVar e f 0) ℤ) :
    liftStep e f m (liftBase e f m P) = liftBase e f (m + 1) P := by
  rw [liftStep, liftBase, liftBase, MvPolynomial.rename_rename]
  have hfn : flagVarStepEmb e f m ∘ flagVarBaseEmb e f m = flagVarBaseEmb e f (m + 1) := by
    funext v
    cases v with
    | eVar _ => rfl
    | fVar _ => rfl
    | tVar i => exact Fin.elim0 i
  rw [hfn]

/-- Equivalence separating the last tautological variable $T_m$ from `FlagVar e f (m + 1)`. -/
def flagVarSplitEquiv (e f m : ℕ) : FlagVar e f (m + 1) ≃ Option (FlagVar e f m) where
  toFun
    | .eVar j => some (.eVar j)
    | .fVar r => some (.fVar r)
    | .tVar i => Fin.lastCases none (fun k ↦ some (.tVar k)) i
  invFun
    | none => .tVar (Fin.last m)
    | some (.eVar j) => .eVar j
    | some (.fVar r) => .fVar r
    | some (.tVar k) => .tVar k.castSucc
  left_inv := by
    intro v
    cases v with
    | eVar _ => rfl
    | fVar _ => rfl
    | tVar i =>
      refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv := by
    intro o
    rcases o with _ | v
    · simp
    · cases v <;> simp

/-- Algebra equivalence viewing polynomials in `FlagVar e f (m + 1)` as univariate polynomials in
$T_m$ over `FlagVar e f m`. -/
noncomputable def flagSplitEquiv (e f m : ℕ) :
    MvPolynomial (FlagVar e f (m + 1)) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial (FlagVar e f m) ℤ) :=
  (MvPolynomial.renameEquiv ℤ (flagVarSplitEquiv e f m)).trans
    (MvPolynomial.optionEquivLeft ℤ (FlagVar e f m))

/-- `flagSplitEquiv` sends each filtration variable `varE` to a constant polynomial. -/
@[simp] lemma flagSplitEquiv_varE (e f m : ℕ) (j : Fin e) :
    flagSplitEquiv e f m (varE e f (m + 1) j) = Polynomial.C (varE e f m j) := by
  simp [flagSplitEquiv, varE, flagVarSplitEquiv]

/-- `flagSplitEquiv` sends each target variable `varF` to a constant polynomial. -/
@[simp] lemma flagSplitEquiv_varF (e f m : ℕ) (r : Fin f) :
    flagSplitEquiv e f m (varF e f (m + 1) r) = Polynomial.C (varF e f m r) := by
  simp [flagSplitEquiv, varF, flagVarSplitEquiv]

/-- `flagSplitEquiv` sends earlier tautological variables `i.castSucc` to constant polynomials. -/
@[simp] lemma flagSplitEquiv_varT_castSucc (e f m : ℕ) (i : Fin m) :
    flagSplitEquiv e f m (varT e f (m + 1) i.castSucc) = Polynomial.C (varT e f m i) := by
  simp [flagSplitEquiv, varT, flagVarSplitEquiv]

/-- `flagSplitEquiv` sends the last tautological variable `Fin.last m` to `Polynomial.X`. -/
@[simp] lemma flagSplitEquiv_varT_last (e f m : ℕ) :
    flagSplitEquiv e f m (varT e f (m + 1) (Fin.last m)) = Polynomial.X := by
  simp [flagSplitEquiv, varT, flagVarSplitEquiv]

/-- `flagSplitEquiv` sends any polynomial lifted via `liftStep` to a constant polynomial. -/
@[simp] lemma flagSplitEquiv_liftStep (e f m : ℕ) (P : MvPolynomial (FlagVar e f m) ℤ) :
    flagSplitEquiv e f m (liftStep e f m P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [liftStep, flagSplitEquiv]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← map_add]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    cases v with
    | eVar j => simp [liftStep, flagVarStepEmb, flagSplitEquiv, flagVarSplitEquiv]
    | fVar r => simp [liftStep, flagVarStepEmb, flagSplitEquiv, flagVarSplitEquiv]
    | tVar i => simp [liftStep, flagVarStepEmb, flagSplitEquiv, flagVarSplitEquiv]

/-- The inverse of `flagSplitEquiv` maps constant polynomials via `liftStep`. -/
@[simp] lemma flagSplitEquiv_symm_C (e f m : ℕ) (P : MvPolynomial (FlagVar e f m) ℤ) :
    (flagSplitEquiv e f m).symm (Polynomial.C P) = liftStep e f m P := by
  apply (flagSplitEquiv e f m).injective
  rw [AlgEquiv.apply_symm_apply, flagSplitEquiv_liftStep]

/-- The inverse of `flagSplitEquiv` maps `Polynomial.X` to the last tautological variable. -/
@[simp] lemma flagSplitEquiv_symm_X (e f m : ℕ) :
    (flagSplitEquiv e f m).symm Polynomial.X = varT e f (m + 1) (Fin.last m) := by
  apply (flagSplitEquiv e f m).injective
  rw [AlgEquiv.apply_symm_apply, flagSplitEquiv_varT_last]

/-- Action of `flagSplitEquiv` on a monomial, separating the exponent of the last tautological
variable from the remaining exponents. -/
lemma flagSplitEquiv_monomial (e f m : ℕ) (d : FlagVar e f (m + 1) →₀ ℕ) (c : ℤ) :
    flagSplitEquiv e f m (MvPolynomial.monomial d c) =
      Polynomial.monomial (d (.tVar (Fin.last m)))
        (MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some c) := by
  have hnone : (d.mapDomain (flagVarSplitEquiv e f m)) none = d (.tVar (Fin.last m)) := by
    rw [Finsupp.mapDomain_equiv_apply]
    rfl
  change MvPolynomial.optionEquivLeft ℤ (FlagVar e f m)
    (MvPolynomial.rename (flagVarSplitEquiv e f m) (MvPolynomial.monomial d c)) = _
  rw [MvPolynomial.rename_monomial, MvPolynomial.optionEquivLeft_monomial, hnone]

/-- The total degree of a monomial exponent vector splits as the degree of its earlier variables
plus the exponent of the last tautological variable. -/
lemma degree_mapDomain_some_add (e f m : ℕ) (d : FlagVar e f (m + 1) →₀ ℕ) :
    (d.mapDomain (flagVarSplitEquiv e f m)).some.degree + d (.tVar (Fin.last m)) = d.degree := by
  let d' : Option (FlagVar e f m) →₀ ℕ := d.mapDomain (flagVarSplitEquiv e f m)
  have hd' : d'.degree = d.degree := Finsupp.degree_mapDomain (flagVarSplitEquiv e f m) d
  have hnone : d' none = d (.tVar (Fin.last m)) := by
    rw [Finsupp.mapDomain_equiv_apply]
    rfl
  rw [← hd', ← hnone]
  change (d'.some.sum fun _ k ↦ k) + d' none = d'.sum fun _ k ↦ k
  rw [Finsupp.sum_option_index (f := d') (fun _ k ↦ k) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), add_comm]

/-- Linear evaluation of a univariate polynomial $p(X) = \sum c_k X^k$ at a sequence $s : \mathbb{N}
\to R$ via $X^k \mapsto s_k$. -/
noncomputable def polyEvalSeq {R : Type*} [CommRing R] (s : ℕ → R) : Polynomial R →ₗ[R] R where
  toFun p := p.sum fun k c ↦ c * s k
  map_add' p q :=
    Polynomial.sum_add_index p q (fun k c ↦ c * s k)
      (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' r p := by
    simp only [smul_eq_mul, RingHom.id_apply]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [smul_add,
        Polynomial.sum_add_index (r • p) (r • q) (fun k c ↦ c * s k)
          (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Polynomial.sum_add_index p q (fun k c ↦ c * s k)
          (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        hp, hq, mul_add]
    | monomial k c =>
      rw [Polynomial.smul_monomial, smul_eq_mul,
        Polynomial.sum_monomial_index (r * c) (fun j a ↦ a * s j) (zero_mul _),
        Polynomial.sum_monomial_index c (fun j a ↦ a * s j) (zero_mul _), mul_assoc]

/-- Evaluating a monomial $c X^k$ via `polyEvalSeq s` gives $c \cdot s_k$. -/
@[simp] lemma polyEvalSeq_monomial {R : Type*} [CommRing R] (s : ℕ → R) (k : ℕ) (c : R) :
    polyEvalSeq s (Polynomial.monomial k c) = c * s k :=
  Polynomial.sum_monomial_index c (fun j a ↦ a * s j) (zero_mul _)

/-- Evaluating $c X^k$ via `polyEvalSeq s` gives $c \cdot s_k$. -/
@[simp] lemma polyEvalSeq_C_mul_X_pow {R : Type*} [CommRing R] (s : ℕ → R) (k : ℕ) (c : R) :
    polyEvalSeq s (Polynomial.C c * Polynomial.X ^ k) = c * s k := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, polyEvalSeq_monomial]

/-- Evaluating $X^k$ via `polyEvalSeq s` gives $s_k$. -/
@[simp] lemma polyEvalSeq_X_pow {R : Type*} [CommRing R] (s : ℕ → R) (k : ℕ) :
    polyEvalSeq s (Polynomial.X ^ k) = s k := by
  simpa using polyEvalSeq_C_mul_X_pow s k (1 : R)

/-- Evaluating a constant polynomial $c$ via `polyEvalSeq s` gives $c \cdot s_0$. -/
@[simp] lemma polyEvalSeq_C {R : Type*} [CommRing R] (s : ℕ → R) (c : R) :
    polyEvalSeq s (Polynomial.C c) = c * s 0 := by
  simpa using polyEvalSeq_C_mul_X_pow s 0 c

/-- Scalar compatibility of `polyEvalSeq` with multiplication by a constant polynomial. -/
lemma polyEvalSeq_C_mul {R : Type*} [CommRing R] (s : ℕ → R) (c : R) (p : Polynomial R) :
    polyEvalSeq s (Polynomial.C c * p) = c * polyEvalSeq s p := by
  rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul]

/-- Naturality of `polyEvalSeq` under ring homomorphisms $\varphi : R \to S$. -/
lemma map_polyEvalSeq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (s : ℕ → R)
    (p : Polynomial R) :
    φ (polyEvalSeq s p) = polyEvalSeq (fun k ↦ φ (s k)) (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.map_add, map_add, hp, hq]
  | monomial k c =>
    rw [polyEvalSeq_monomial, map_mul, Polynomial.map_monomial, polyEvalSeq_monomial]

/-- The involutive binomial transform on sequences:
$(\mathcal{B} s)_k = \sum_{j=0}^k (-1)^j \binom{k}{j} s_j$. -/
def binomTransformSeq {R : Type*} [CommRing R] (s : ℕ → R) (k : ℕ) : R :=
  ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (Nat.choose k j : R) * s j

/-- Composing a polynomial with $1 - X$ before applying `polyEvalSeq s` equals applying
`polyEvalSeq` to the binomial-transformed sequence `binomTransformSeq s`. -/
lemma polyEvalSeq_comp_one_sub_X {R : Type*} [CommRing R] (s : ℕ → R) (p : Polynomial R) :
    polyEvalSeq s (p.comp (1 - Polynomial.X)) = polyEvalSeq (binomTransformSeq s) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, map_add, map_add, hp, hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, polyEvalSeq_C_mul, polyEvalSeq_C_mul_X_pow]
    congr 1
    have hpow : (1 - Polynomial.X : Polynomial R) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C ((-1 : R) ^ j * (Nat.choose k j : R)) * Polynomial.X ^ j := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, map_mul, map_pow, map_neg, map_one,
        map_natCast]
      ring
    rw [hpow, map_sum]
    simp_rw [polyEvalSeq_C_mul_X_pow]
    rfl

/-! ### Formal power series binomial transform and Segre–Chern identities -/

/-- Binomial transform on formal power series: $[X^k] (\mathcal{B} F) = \sum_{j=0}^k (-1)^j
\binom{k}{j} [X^j] F$. -/
noncomputable def binomTransform {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (binomTransformSeq fun k ↦ PowerSeries.coeff k F)

/-- The $k$-th coefficient of `binomTransform F` is `binomTransformSeq` applied to the
coefficients of $F$. -/
@[simp] lemma coeff_binomTransform {R : Type*} [CommRing R] (F : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (binomTransform F) =
      binomTransformSeq (fun j ↦ PowerSeries.coeff j F) k :=
  PowerSeries.coeff_mk k _

/-- The formal power series $(1 - a X)$ is the inverse of the geometric series `geomSeries a`. -/
lemma one_sub_C_mul_X_mul_geomSeries {R : Type*} [CommRing R] (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X) * geomSeries a = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
      constantCoeff_geomSeries, PowerSeries.constantCoeff_X, mul_zero, zero_mul, sub_zero,
      ite_eq_left rfl]
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_geomSeries, coeff_geomSeries, pow_succ', sub_self]

/-- A ring homomorphism maps `geomSeries a` termwise to `geomSeries (φ a)`. -/
lemma map_geomSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    PowerSeries.map φ (geomSeries a) = geomSeries (φ a) := by
  ext k
  rw [PowerSeries.coeff_map, coeff_geomSeries, coeff_geomSeries, map_pow]

/-- First-difference identity for `binomTransformSeq`:
$(\mathcal{B} g)_{k+1} - (\mathcal{B} g)_k = -(\mathcal{B} (g(\cdot + 1)))_k$. -/
lemma binomTransformSeq_succ_sub {R : Type*} [CommRing R] (g : ℕ → R) (k : ℕ) :
    binomTransformSeq g (k + 1) - binomTransformSeq g k =
      -binomTransformSeq (fun i ↦ g (i + 1)) k := by
  dsimp only [binomTransformSeq]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsplit :
      (∑ i ∈ Finset.range (k + 1),
          (-1 : R) ^ (i + 1) * (Nat.choose (k + 1) (i + 1) : R) * g (i + 1)) =
      (∑ i ∈ Finset.range (k + 1),
          (-1 : R) ^ (i + 1) * (Nat.choose k i : R) * g (i + 1)) +
      (∑ i ∈ Finset.range (k + 1),
          (-1 : R) ^ (i + 1) * (Nat.choose k (i + 1) : R) * g (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hsplit]
  have h1 :
      (∑ i ∈ Finset.range (k + 1), (-1 : R) ^ (i + 1) * (Nat.choose k i : R) * g (i + 1)) =
      -∑ i ∈ Finset.range (k + 1), (-1 : R) ^ i * (Nat.choose k i : R) * g (i + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ]
    ring
  have h2 :
      (∑ i ∈ Finset.range (k + 1), (-1 : R) ^ (i + 1) * (Nat.choose k (i + 1) : R) * g (i + 1)) +
          g 0 =
      ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (Nat.choose k j : R) * g j := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero,
      mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [h1, add_assoc, h2, add_sub_cancel_right]

/-- Action of `binomTransform` on multiplication by a linear factor $1 - (1 - b) X$:
$(1 - X)\, \mathcal{B}((1 - (1 - b) X) F) = (1 - b X)\, \mathcal{B}(F)$. -/
lemma one_sub_X_mul_binomTransform_one_sub_mul {R : Type*} [CommRing R] (b : R)
    (F : PowerSeries R) :
    (1 - PowerSeries.X) * binomTransform ((1 - PowerSeries.C (1 - b) * PowerSeries.X) * F) =
      (1 - PowerSeries.C b * PowerSeries.X) * binomTransform F := by
  ext k
  rw [sub_mul (1 : PowerSeries R) PowerSeries.X, one_mul,
    sub_mul (1 : PowerSeries R) (PowerSeries.C b * PowerSeries.X), one_mul,
    map_sub (PowerSeries.coeff k), map_sub (PowerSeries.coeff k)]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul, zero_mul,
      sub_zero, sub_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_binomTransform, coeff_binomTransform]
    simp [binomTransformSeq, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, mul_assoc (PowerSeries.C b), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_binomTransform, coeff_binomTransform,
      coeff_binomTransform, coeff_binomTransform]
    rw [binomTransformSeq_succ_sub]
    have hg : ∀ i : ℕ,
        PowerSeries.coeff (i + 1) ((1 - PowerSeries.C (1 - b) * PowerSeries.X) * F) =
          PowerSeries.coeff (i + 1) F - (1 - b) * PowerSeries.coeff i F := by
      intro i
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul]
    have hlin :
        binomTransformSeq
          (fun i ↦ PowerSeries.coeff (i + 1) ((1 - PowerSeries.C (1 - b) * PowerSeries.X) * F)) k =
        binomTransformSeq (fun i ↦ PowerSeries.coeff (i + 1) F) k -
          (1 - b) * binomTransformSeq (fun i ↦ PowerSeries.coeff i F) k := by
      dsimp only [binomTransformSeq]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hg i]
      ring
    rw [hlin, neg_sub]
    have hF := binomTransformSeq_succ_sub (fun i ↦ PowerSeries.coeff i F) k
    have hF' :
        -binomTransformSeq (fun i ↦ PowerSeries.coeff (i + 1) F) k =
          binomTransformSeq (fun i ↦ PowerSeries.coeff i F) (k + 1) -
            binomTransformSeq (fun i ↦ PowerSeries.coeff i F) k :=
      hF.symm
    calc
      (1 - b) * binomTransformSeq (fun i ↦ PowerSeries.coeff i F) k -
          binomTransformSeq (fun i ↦ PowerSeries.coeff (i + 1) F) k
        = (1 - b) * binomTransformSeq (fun i ↦ PowerSeries.coeff i F) k +
            (-binomTransformSeq (fun i ↦ PowerSeries.coeff (i + 1) F) k) := by ring
      _ = (1 - b) * binomTransformSeq (fun i ↦ PowerSeries.coeff i F) k +
            (binomTransformSeq (fun i ↦ PowerSeries.coeff i F) (k + 1) -
              binomTransformSeq (fun i ↦ PowerSeries.coeff i F) k) := by rw [hF']
      _ = binomTransformSeq (fun i ↦ PowerSeries.coeff i F) (k + 1) -
            b * binomTransformSeq (fun i ↦ PowerSeries.coeff i F) k := by ring

/-- The binomial transform of $1$ is the geometric series `geomSeries 1` $= (1 - X)^{-1}$. -/
lemma binomTransform_one {R : Type*} [CommRing R] :
    binomTransform (1 : PowerSeries R) = geomSeries 1 := by
  ext k
  rw [coeff_binomTransform, coeff_geomSeries, one_pow]
  dsimp only [binomTransformSeq]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [PowerSeries.coeff_one, ite_eq_right hj0, mul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0

/-- Action of `binomTransform` on multiplication by `geomSeries (1 - b)`:
$\mathcal{B}(\mathrm{geomSeries}(1 - b) \cdot F) =
(1 - X)\, \mathrm{geomSeries}(b)\, \mathcal{B}(F)$. -/
lemma binomTransform_geomSeries_mul {R : Type*} [CommRing R] (b : R) (F : PowerSeries R) :
    binomTransform (geomSeries (1 - b) * F) =
      (1 - PowerSeries.X) * geomSeries b * binomTransform F := by
  have h := one_sub_X_mul_binomTransform_one_sub_mul b (geomSeries (1 - b) * F)
  rw [← mul_assoc, one_sub_C_mul_X_mul_geomSeries, one_mul] at h
  have hmul := congrArg (geomSeries b * ·) h.symm
  rw [← mul_assoc, mul_comm (geomSeries b) (1 - PowerSeries.C b * PowerSeries.X),
    one_sub_C_mul_X_mul_geomSeries, one_mul] at hmul
  rw [hmul]
  ring

/-- Binomial transform of a finite product of geometric series `geomSeries (1 - b j)`:
$(1 - X)\, \mathcal{B}(\prod_{j \in s} (1 - (1 - b_j) X)^{-1}) =
(1 - X)^{|s|} \prod_{j \in s} (1 - b_j X)^{-1}$. -/
lemma binomTransform_prod_geomSeries {ι R : Type*} [CommRing R] (s : Finset ι) (b : ι → R) :
    (1 - PowerSeries.X) * binomTransform (∏ j ∈ s, geomSeries (1 - b j)) =
      (1 - PowerSeries.X) ^ s.card * ∏ j ∈ s, geomSeries (b j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, Finset.prod_empty, mul_one,
      binomTransform_one]
    have h1 := one_sub_C_mul_X_mul_geomSeries (1 : R)
    simpa using h1
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj,
      binomTransform_geomSeries_mul]
    calc
      (1 - PowerSeries.X) * ((1 - PowerSeries.X) * geomSeries (b j) *
          binomTransform (∏ i ∈ s, geomSeries (1 - b i)))
        = (1 - PowerSeries.X) * geomSeries (b j) *
            ((1 - PowerSeries.X) * binomTransform (∏ i ∈ s, geomSeries (1 - b i))) := by ring
      _ = (1 - PowerSeries.X) * geomSeries (b j) *
            ((1 - PowerSeries.X) ^ s.card * ∏ i ∈ s, geomSeries (b i)) := by rw [ih]
      _ = (1 - PowerSeries.X) ^ (s.card + 1) * (geomSeries (b j) * ∏ i ∈ s, geomSeries (b i)) := by
            rw [pow_succ']; ring

/-- Iterated linear-factor identity for `binomTransform` over a finite set $s$:
$(1 - X)^{|s|}\, \mathcal{B}\!\left(\prod_{i \in s} (1 - (1 - b_i) X) \cdot F\right) =
\left(\prod_{i \in s} (1 - b_i X)\right) \mathcal{B}(F)$. -/
lemma one_sub_X_pow_mul_binomTransform_prod_one_sub {ι R : Type*} [CommRing R]
    (s : Finset ι) (b : ι → R) (F : PowerSeries R) :
    (1 - PowerSeries.X) ^ s.card *
        binomTransform ((∏ i ∈ s, (1 - PowerSeries.C (1 - b i) * PowerSeries.X)) * F) =
      (∏ i ∈ s, (1 - PowerSeries.C (b i) * PowerSeries.X)) * binomTransform F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    calc
      (1 - PowerSeries.X) * (1 - PowerSeries.X) ^ s.card *
          binomTransform ((1 - PowerSeries.C (1 - b i) * PowerSeries.X) *
            (∏ j ∈ s, (1 - PowerSeries.C (1 - b j) * PowerSeries.X)) * F)
        = (1 - PowerSeries.X) ^ s.card *
            ((1 - PowerSeries.X) * binomTransform ((1 - PowerSeries.C (1 - b i) * PowerSeries.X) *
              ((∏ j ∈ s, (1 - PowerSeries.C (1 - b j) * PowerSeries.X)) * F))) := by
            rw [mul_assoc (1 - PowerSeries.C (1 - b i) * PowerSeries.X)]; ring
      _ = (1 - PowerSeries.X) ^ s.card *
            ((1 - PowerSeries.C (b i) * PowerSeries.X) *
              binomTransform ((∏ j ∈ s, (1 - PowerSeries.C (1 - b j) * PowerSeries.X)) * F)) := by
            rw [one_sub_X_mul_binomTransform_one_sub_mul]
      _ = (1 - PowerSeries.C (b i) * PowerSeries.X) *
            ((1 - PowerSeries.X) ^ s.card *
              binomTransform ((∏ j ∈ s, (1 - PowerSeries.C (1 - b j) * PowerSeries.X)) * F)) := by
            ring
      _ = (1 - PowerSeries.C (b i) * PowerSeries.X) *
            ((∏ j ∈ s, (1 - PowerSeries.C (b j) * PowerSeries.X)) * binomTransform F) := by
            rw [ih]
      _ = (1 - PowerSeries.C (b i) * PowerSeries.X) *
            (∏ j ∈ s, (1 - PowerSeries.C (b j) * PowerSeries.X)) * binomTransform F := by
            ring

/-- Multiplying a formal power series by $X^r$ shifts coefficients up by $r$ and pads with $0$. -/
lemma coeff_X_pow_mul {R : Type*} [CommRing R] (r k : ℕ) (F : PowerSeries R) :
    PowerSeries.coeff k (PowerSeries.X ^ r * F) =
      if r ≤ k then PowerSeries.coeff (k - r) F else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hrk : r ≤ k
  · rw [ite_eq_left hrk, Finset.sum_eq_single (r, k - r)]
    · rw [PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul]
    · intro p hp hne
      rw [PowerSeries.coeff_X_pow]
      have hne1 : p.1 ≠ r := by
        intro h1
        apply hne
        have hsum := Finset.mem_antidiagonal.mp hp
        ext
        · exact h1
        · omega
      rw [ite_eq_right hne1, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  · rw [ite_eq_right hrk]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]

/-- Coefficient extraction for $(1 - X)^d \cdot F$ via the binomial expansion of $(1 - X)^d$. -/
lemma coeff_one_sub_X_pow_mul {R : Type*} [CommRing R] (d k : ℕ) (F : PowerSeries R) :
    PowerSeries.coeff k ((1 - PowerSeries.X) ^ d * F) =
      ∑ r ∈ Finset.range (d + 1),
        if r ≤ k then ((-1 : R) ^ r * (Nat.choose d r : R)) * PowerSeries.coeff (k - r) F
        else 0 := by
  have hpow : (1 - PowerSeries.X : PowerSeries R) ^ d =
      ∑ r ∈ Finset.range (d + 1),
        PowerSeries.C ((-1 : R) ^ r * (Nat.choose d r : R)) * PowerSeries.X ^ r := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  rw [hpow, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul]
  split_ifs <;> simp

/-! ### Flag pushforward operators and the Chern change of variables -/

/-- Formal Segre–Chern generating series of the $m$-th kernel bundle $E_m$:
$\left(\prod_{i < m} (1 - T_i X)\right) \prod_{j < e} (1 - t_j X)^{-1}$. -/
noncomputable def symKernSeries (e f m : ℕ) : PowerSeries (MvPolynomial (FlagVar e f m) ℤ) :=
  (∏ i : Fin m, (1 - PowerSeries.C (varT e f m i) * PowerSeries.X)) *
    ∏ j : Fin e, geomSeries (varE e f m j)

/-- The $k$-th symmetric power polynomial $[\mathrm{Sym}^k E_m]$ in `FlagVar e f m`. -/
noncomputable def symKernPoly (e f m k : ℕ) : MvPolynomial (FlagVar e f m) ℤ :=
  PowerSeries.coeff k (symKernSeries e f m)

/-- Definitional formula for `symKernSeries e f m`. -/
lemma symKernSeries_def (e f m : ℕ) :
    symKernSeries e f m =
      (∏ i : Fin m, (1 - PowerSeries.C (varT e f m i) * PowerSeries.X)) *
        ∏ j : Fin e, geomSeries (varE e f m j) := rfl

/-- Definitional formula for `symKernPoly e f m k` as the $k$-th coefficient of
`symKernSeries e f m`. -/
lemma symKernPoly_def (e f m k : ℕ) :
    symKernPoly e f m k = PowerSeries.coeff k (symKernSeries e f m) := rfl

/-- One-step $K$-theoretic pushforward along $\pi_{m+1} : Y_{m+1} = \mathbb{P}(E_m) \to Y_m$,
sending $T_m^k \mapsto [\mathrm{Sym}^k E_m] = \mathrm{symKernPoly}\, e\, f\, m\, k$. -/
noncomputable def flagPushStep (e f m : ℕ) :
    MvPolynomial (FlagVar e f (m + 1)) ℤ →ₗ[ℤ] MvPolynomial (FlagVar e f m) ℤ :=
  ((polyEvalSeq (symKernPoly e f m)).restrictScalars ℤ).comp
    (flagSplitEquiv e f m).toLinearMap

/-- Iterated $K$-theoretic pushforward from the $m$-step flag bundle $Y_m$ down to the base $X$. -/
noncomputable def flagPushIter (e f : ℕ) :
    ∀ m : ℕ, MvPolynomial (FlagVar e f m) ℤ →ₗ[ℤ] MvPolynomial (FlagVar e f 0) ℤ
  | 0 => LinearMap.id
  | m + 1 => (flagPushIter e f m).comp (flagPushStep e f m)

/-- Definitional formula for `flagPushStep e f m` via `polyEvalSeq` and `flagSplitEquiv`. -/
lemma flagPushStep_def (e f m : ℕ) (P : MvPolynomial (FlagVar e f (m + 1)) ℤ) :
    flagPushStep e f m P = polyEvalSeq (symKernPoly e f m) (flagSplitEquiv e f m P) := rfl

/-- The $0$-step iterated pushforward `flagPushIter e f 0` is the identity. -/
@[simp] lemma flagPushIter_zero (e f : ℕ) (P : MvPolynomial (FlagVar e f 0) ℤ) :
    flagPushIter e f 0 P = P := rfl

/-- Recursive unfolding of `flagPushIter e f (m + 1)` into `flagPushStep` followed by
`flagPushIter e f m`. -/
@[simp] lemma flagPushIter_succ (e f m : ℕ) (P : MvPolynomial (FlagVar e f (m + 1)) ℤ) :
    flagPushIter e f (m + 1) P = flagPushIter e f m (flagPushStep e f m P) := rfl

/-- Projection formula for `flagPushStep`: pushing forward `(liftStep P) * T_m^k` yields
`P * symKernPoly e f m k`. -/
lemma flagPushStep_liftStep_mul_pow (e f m k : ℕ) (P : MvPolynomial (FlagVar e f m) ℤ) :
    flagPushStep e f m (liftStep e f m P * varT e f (m + 1) (Fin.last m) ^ k) =
      P * symKernPoly e f m k := by
  rw [flagPushStep_def, map_mul, map_pow, flagSplitEquiv_liftStep, flagSplitEquiv_varT_last,
    polyEvalSeq_C_mul_X_pow]

/-- The $K$-theoretic Koszul polynomial on the $p$-step flag bundle $Y_p$, multiplied by
$\prod_{i < p} (1 - T_i)^{p - 1 - i}$ so that only nonnegative powers of $T_i$ appear. -/
noncomputable def koszulFlagPoly (e f p : ℕ) : MvPolynomial (FlagVar e f p) ℤ :=
  (∏ i : Fin p, ∏ r : Fin f, (1 - varT e f p i * varF e f p r)) *
    ∏ i : Fin p, (1 - varT e f p i) ^ (p - 1 - (i : ℕ))

/-- Definitional formula for `koszulFlagPoly e f p`. -/
lemma koszulFlagPoly_def (e f p : ℕ) :
    koszulFlagPoly e f p =
      (∏ i : Fin p, ∏ r : Fin f, (1 - varT e f p i * varF e f p r)) *
        ∏ i : Fin p, (1 - varT e f p i) ^ (p - 1 - (i : ℕ)) := rfl

/-- Involutive algebra automorphism $X_v \mapsto 1 - X_v$ passing between $K_0$-variables and
Chern-root variables $\Delta_v = 1 - t_v$. -/
noncomputable def deltaInv {σ : Type*} : MvPolynomial σ ℤ ≃ₐ[ℤ] MvPolynomial σ ℤ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun v ↦ (1 : MvPolynomial σ ℤ) - MvPolynomial.X v)
    (MvPolynomial.aeval fun v ↦ (1 : MvPolynomial σ ℤ) - MvPolynomial.X v)
    (by ext v; simp)
    (by ext v; simp)

/-- `deltaInv` sends each indeterminate `X v` to `1 - X v`. -/
@[simp] lemma deltaInv_X {σ : Type*} (v : σ) :
    deltaInv (MvPolynomial.X v : MvPolynomial σ ℤ) = 1 - MvPolynomial.X v := by
  simp [deltaInv]

/-- `deltaInv` is an involution. -/
@[simp] lemma deltaInv_deltaInv {σ : Type*} (P : MvPolynomial σ ℤ) :
    deltaInv (deltaInv P) = P :=
  deltaInv.symm_apply_apply P

/-- `deltaInv` sends `varE e f m j` to `1 - varE e f m j`. -/
lemma deltaInv_varE (e f m : ℕ) (j : Fin e) :
    deltaInv (varE e f m j) = 1 - varE e f m j := deltaInv_X _

/-- `deltaInv` sends `varF e f m r` to `1 - varF e f m r`. -/
lemma deltaInv_varF (e f m : ℕ) (r : Fin f) :
    deltaInv (varF e f m r) = 1 - varF e f m r := deltaInv_X _

/-- `deltaInv` sends `varT e f m i` to `1 - varT e f m i`. -/
lemma deltaInv_varT (e f m : ℕ) (i : Fin m) :
    deltaInv (varT e f m i) = 1 - varT e f m i := deltaInv_X _

/-- The Brill–Noether pushforward polynomial in Chern-root variables $\Delta_j = 1 - t_j$ and
$\nu_r = 1 - u_r$. -/
noncomputable def brillPushDeltaPoly (e f p : ℕ) : MvPolynomial (FlagVar e f 0) ℤ :=
  deltaInv (flagPushIter e f p (koszulFlagPoly e f p))

/-- Definitional formula for `brillPushDeltaPoly e f p`. -/
lemma brillPushDeltaPoly_def (e f p : ℕ) :
    brillPushDeltaPoly e f p = deltaInv (flagPushIter e f p (koszulFlagPoly e f p)) := rfl

/-- Applying `deltaInv` to `brillPushDeltaPoly e f p` recovers the $K$-theoretic pushforward
`flagPushIter e f p (koszulFlagPoly e f p)`. -/
lemma deltaInv_brillPushDeltaPoly (e f p : ℕ) :
    deltaInv (brillPushDeltaPoly e f p) = flagPushIter e f p (koszulFlagPoly e f p) :=
  deltaInv_deltaInv _

/-- Pushforward step conjugated by `deltaInv` (acting on Chern-root variables). -/
noncomputable def deltaPushStep (e f m : ℕ) :
    MvPolynomial (FlagVar e f (m + 1)) ℤ →ₗ[ℤ] MvPolynomial (FlagVar e f m) ℤ :=
  deltaInv.toLinearMap.comp ((flagPushStep e f m).comp deltaInv.toLinearMap)

/-- Iterated pushforward conjugated by `deltaInv`. -/
noncomputable def deltaPushIter (e f : ℕ) :
    ∀ m : ℕ, MvPolynomial (FlagVar e f m) ℤ →ₗ[ℤ] MvPolynomial (FlagVar e f 0) ℤ
  | 0 => LinearMap.id
  | m + 1 => (deltaPushIter e f m).comp (deltaPushStep e f m)

/-- The $0$-step conjugated pushforward `deltaPushIter e f 0` is the identity. -/
@[simp] lemma deltaPushIter_zero (e f : ℕ) (P : MvPolynomial (FlagVar e f 0) ℤ) :
    deltaPushIter e f 0 P = P := rfl

/-- Recursive unfolding of `deltaPushIter e f (m + 1)` into `deltaPushStep` followed by
`deltaPushIter e f m`. -/
@[simp] lemma deltaPushIter_succ (e f m : ℕ) (P : MvPolynomial (FlagVar e f (m + 1)) ℤ) :
    deltaPushIter e f (m + 1) P = deltaPushIter e f m (deltaPushStep e f m P) := rfl

/-- The iterated conjugated pushforward `deltaPushIter e f m` equals the conjugation of
`flagPushIter e f m` by `deltaInv`. -/
lemma deltaPushIter_eq (e f : ℕ) : ∀ (m : ℕ) (P : MvPolynomial (FlagVar e f m) ℤ),
    deltaPushIter e f m P = deltaInv (flagPushIter e f m (deltaInv P))
  | 0, P => by simp [deltaPushIter]
  | m + 1, P => by
    simp only [deltaPushIter_succ, deltaPushStep, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      flagPushIter_succ]
    rw [deltaPushIter_eq e f m, deltaInv_deltaInv]

/-- Expression for `brillPushDeltaPoly e f p` as `deltaPushIter` applied to
`deltaInv (koszulFlagPoly e f p)`. -/
lemma brillPushDeltaPoly_eq_deltaPushIter (e f p : ℕ) :
    brillPushDeltaPoly e f p = deltaPushIter e f p (deltaInv (koszulFlagPoly e f p)) := by
  rw [deltaPushIter_eq, deltaInv_deltaInv, brillPushDeltaPoly_def]

/-- Compatibility of `flagSplitEquiv` with the involution `deltaInv`: applying `deltaInv` maps
coefficients by `deltaInv` and substitutes $1 - X$ for the last variable. -/
lemma flagSplitEquiv_deltaInv (e f m : ℕ) (P : MvPolynomial (FlagVar e f (m + 1)) ℤ) :
    flagSplitEquiv e f m (deltaInv P) =
      ((flagSplitEquiv e f m P).map
          (deltaInv : MvPolynomial (FlagVar e f m) ℤ ≃ₐ[ℤ] _).toRingHom).comp
        (1 - Polynomial.X) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [flagSplitEquiv]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, Polynomial.map_add, Polynomial.add_comp, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.map_mul, Polynomial.mul_comp, hp]
    congr 1
    cases v with
    | eVar j =>
      simp [flagSplitEquiv, flagVarSplitEquiv]
    | fVar r =>
      simp [flagSplitEquiv, flagVarSplitEquiv]
    | tVar i =>
      refine Fin.lastCases ?_ ?_ i
      · simp [flagSplitEquiv, flagVarSplitEquiv]
      · intro k
        simp [flagSplitEquiv, flagVarSplitEquiv]

/-- For $m < e$, the binomial transform of `symKernSeries e f m` after applying `deltaInv` to its
coefficients equals $(1 - X)^{e - 1 - m} \cdot \mathrm{symKernSeries}\, e\, f\, m$. -/
lemma binomTransform_map_deltaInv_symKernSeries {e f m : ℕ} (hm : m < e) :
    binomTransform (PowerSeries.map
        (deltaInv : MvPolynomial (FlagVar e f m) ℤ ≃ₐ[ℤ] _).toRingHom (symKernSeries e f m)) =
      (1 - PowerSeries.X) ^ (e - 1 - m) * symKernSeries e f m := by
  let φ : MvPolynomial (FlagVar e f m) ℤ →+* MvPolynomial (FlagVar e f m) ℤ :=
    (deltaInv : MvPolynomial (FlagVar e f m) ℤ ≃ₐ[ℤ] _).toRingHom
  have hmap : PowerSeries.map φ (symKernSeries e f m) =
      (∏ i : Fin m, (1 - PowerSeries.C (1 - varT e f m i) * PowerSeries.X)) *
        ∏ j : Fin e, geomSeries (1 - varE e f m j) := by
    rw [symKernSeries_def, map_mul, map_prod, map_prod]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X]
      exact congrArg (fun z ↦ 1 - PowerSeries.C z * PowerSeries.X) (deltaInv_varT e f m i)
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_geomSeries]
      exact congrArg geomSeries (deltaInv_varE e f m j)
  rw [hmap]
  have h1 := one_sub_X_pow_mul_binomTransform_prod_one_sub
    (Finset.univ : Finset (Fin m)) (fun i ↦ varT e f m i)
    (∏ j : Fin e, geomSeries (1 - varE e f m j))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 := binomTransform_prod_geomSeries (Finset.univ : Finset (Fin e)) (fun j ↦ varE e f m j)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (1 - PowerSeries.X) ^ (m + 1) *
      binomTransform ((∏ i : Fin m, (1 - PowerSeries.C (1 - varT e f m i) * PowerSeries.X)) *
        ∏ j : Fin e, geomSeries (1 - varE e f m j)) =
      (1 - PowerSeries.X) ^ (m + 1) *
        ((1 - PowerSeries.X) ^ (e - 1 - m) * symKernSeries e f m) := by
    calc
      (1 - PowerSeries.X) ^ (m + 1) *
          binomTransform ((∏ i : Fin m, (1 - PowerSeries.C (1 - varT e f m i) * PowerSeries.X)) *
            ∏ j : Fin e, geomSeries (1 - varE e f m j))
        = (1 - PowerSeries.X) *
            ((1 - PowerSeries.X) ^ m *
              binomTransform ((∏ i : Fin m,
                (1 - PowerSeries.C (1 - varT e f m i) * PowerSeries.X)) *
                ∏ j : Fin e, geomSeries (1 - varE e f m j))) := by rw [pow_succ']; ring
      _ = (1 - PowerSeries.X) *
            ((∏ i : Fin m, (1 - PowerSeries.C (varT e f m i) * PowerSeries.X)) *
              binomTransform (∏ j : Fin e, geomSeries (1 - varE e f m j))) := by rw [h1]
      _ = (∏ i : Fin m, (1 - PowerSeries.C (varT e f m i) * PowerSeries.X)) *
            ((1 - PowerSeries.X) *
              binomTransform (∏ j : Fin e, geomSeries (1 - varE e f m j))) := by ring
      _ = (∏ i : Fin m, (1 - PowerSeries.C (varT e f m i) * PowerSeries.X)) *
            ((1 - PowerSeries.X) ^ e * ∏ j : Fin e, geomSeries (varE e f m j)) := by rw [h2]
      _ = (1 - PowerSeries.X) ^ e * symKernSeries e f m := by rw [symKernSeries_def]; ring
      _ = (1 - PowerSeries.X) ^ (m + 1) *
            ((1 - PowerSeries.X) ^ (e - 1 - m) * symKernSeries e f m) := by
            rw [← mul_assoc, ← pow_add, show m + 1 + (e - 1 - m) = e by omega]
  have hinv : (geomSeries (1 : MvPolynomial (FlagVar e f m) ℤ)) ^ (m + 1) *
      (1 - PowerSeries.X) ^ (m + 1) = 1 := by
    have h1x : (1 - PowerSeries.X : PowerSeries (MvPolynomial (FlagVar e f m) ℤ)) =
        1 - PowerSeries.C 1 * PowerSeries.X := by simp
    rw [← mul_pow, mul_comm, h1x, one_sub_C_mul_X_mul_geomSeries, one_pow]
  have hcancel := congrArg ((geomSeries (1 : MvPolynomial (FlagVar e f m) ℤ)) ^ (m + 1) * ·) h3
  rwa [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at hcancel

/-- For $m < e$, the conjugated pushforward step `deltaPushStep e f m` evaluates the split
polynomial at the coefficients of $(1 - X)^{e - 1 - m} \cdot \mathrm{symKernSeries}\, e\, f\, m$.
-/
lemma deltaPushStep_eq_polyEvalSeq {e f m : ℕ} (hm : m < e)
    (Q : MvPolynomial (FlagVar e f (m + 1)) ℤ) :
    deltaPushStep e f m Q =
      polyEvalSeq
        (fun k ↦ PowerSeries.coeff k ((1 - PowerSeries.X) ^ (e - 1 - m) * symKernSeries e f m))
        (flagSplitEquiv e f m Q) := by
  let φ : MvPolynomial (FlagVar e f m) ℤ →+* MvPolynomial (FlagVar e f m) ℤ :=
    (deltaInv : MvPolynomial (FlagVar e f m) ℤ ≃ₐ[ℤ] _).toRingHom
  change φ (polyEvalSeq (symKernPoly e f m) (flagSplitEquiv e f m (deltaInv Q))) = _
  rw [map_polyEvalSeq, flagSplitEquiv_deltaInv]
  have hmapcomp :
      (((flagSplitEquiv e f m Q).map φ).comp (1 - Polynomial.X)).map φ =
        (flagSplitEquiv e f m Q).comp (1 - Polynomial.X) := by
    rw [Polynomial.map_comp, Polynomial.map_map]
    have hcomp : φ.comp φ = RingHom.id _ :=
      RingHom.ext fun x ↦ deltaInv_deltaInv x
    rw [hcomp, Polynomial.map_id, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  rw [hmapcomp, polyEvalSeq_comp_one_sub_X]
  refine congrArg (fun s ↦ polyEvalSeq s ((flagSplitEquiv e f m) Q)) (funext fun k ↦ ?_)
  have hc := congrArg (PowerSeries.coeff k) (binomTransform_map_deltaInv_symKernSeries (f := f) hm)
  rw [coeff_binomTransform] at hc
  rw [← hc]
  dsimp only [binomTransformSeq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_map, symKernPoly_def]

end AlgebraicGeometry.BrillNoetherModuli.FlagPushPoly
