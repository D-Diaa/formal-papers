module

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Riordan.Exponential
public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Sheffer
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Exponential Riordan Arrays, Sheffer Sequences, and Roman's Monomiality Principle

This module bridges proper exponential Riordan arrays `Combinatorics.ExpRiordanArray`
(`PaperLib.Combinatorics.Riordan.Exponential`) with ordinary Riordan arrays
`Combinatorics.RiordanArray` (`PaperLib.Combinatorics.Riordan.Basic`) and formal umbral
calculus (`PaperLib.Combinatorics.Enumerative.UmbralCalculus.Sheffer`), establishing:
- the bridge `toRiordanArray` and entry proportionality $(n! / k!)$,
- matrix multiplication and inverse orthogonality on `Combinatorics.ExpRiordanArray`,
- row polynomials `rowPoly`, bivariate exponential generating series `egfSeries`, and the
  Fundamental Theorem in `PowerSeries.egf` form,
- exact identification of `(D⁻¹).rowPoly` and `(D⁻¹).egfSeries` with
  `PaperLib.Polynomial.shefferSeq` / `PaperLib.Polynomial.shefferGen` /
  `PaperLib.Polynomial.IsShefferSequence`,
- Roman's monomiality raising operator `shefferRaisingOp`, Weyl commutation `[P, M] = 1`
  with lowering `PaperLib.PowerSeries.umbralOp D.f`, umbral orthogonality, and
  `egf_pow_shefferRaisingOp_one`,
- concrete realizations by Touchard--Stirling (`touchard`) and probabilists' Hermite
  (`hermitePair`) arrays, including sharpness of $P = f(D)$ versus $g(D)$.

All results are proved under standard Lean axioms.
-/

public section

open scoped Finset Polynomial PowerSeries

/-! ### Umbral differential operator helpers -/

namespace PowerSeries

/-- **Pincherle commutator identity**:
`[\varphi(D_y), M_y] = \varphi'(D_y)` in `Module.End R R[X]`. -/
theorem umbralOp_mul_mulLeft_X_sub {R : Type*} [CommRing R] (φ : R⟦X⟧) :
    PaperLib.PowerSeries.umbralOp φ * LinearMap.mulLeft R Polynomial.X -
      LinearMap.mulLeft R Polynomial.X * PaperLib.PowerSeries.umbralOp φ =
        PaperLib.PowerSeries.umbralOp (d⁄dX φ) :=
  LinearMap.ext fun p ↦ by
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply,
      PaperLib.PowerSeries.umbralOp_apply, PaperLib.PowerSeries.umbralAct_X_mul,
      add_sub_cancel_left]

/-- Action of `\varphi(D_y)` on `1 : R[X]` yields `C (constantCoeff \varphi)`. -/
@[simp]
theorem umbralAct_apply_one {R : Type*} [Semiring R] (φ : R⟦X⟧) :
    PaperLib.PowerSeries.umbralAct φ (1 : R[X]) = Polynomial.C (constantCoeff φ) := by
  rw [PaperLib.PowerSeries.umbralAct_def, Polynomial.natDegree_one, Finset.range_one,
    Finset.sum_singleton, Function.iterate_zero_apply, coeff_zero_eq_constantCoeff,
    Polynomial.smul_eq_C_mul, mul_one]

/-- Evaluating `\varphi(D_y)(y^n)` at `y = 0` extracts `n! * coeff n \varphi`. -/
theorem coeff_zero_umbralAct_X_pow {R : Type*} [CommSemiring R] (φ : R⟦X⟧) (n : ℕ) :
    (PaperLib.PowerSeries.umbralAct φ (Polynomial.X ^ n : R[X])).coeff 0 =
      (n.factorial : R) * coeff n φ := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← PaperLib.PowerSeries.umbralPair_one,
    ← PaperLib.PowerSeries.umbralPair_mul_left, one_mul,
    PaperLib.PowerSeries.umbralPair_X_pow_right]

end PowerSeries

/-! ### Exponential Riordan--Umbral bridges, row polynomials, and EGFs -/

namespace Combinatorics.ExpRiordanArray

section Helpers

private lemma coeff_sum_poly {S ι : Type*} [Semiring S] (s : Finset ι) (f : ι → S[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff S m) f s

private lemma constantCoeff_subst_of_zero {S : Type*} [CommRing S] (f : S⟦X⟧) {g : S⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.constantCoeff (f.subst g) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst_eq_sum_range f hg 0, Finset.sum_range_one]
  simp

private lemma constantCoeff_derivative {S : Type*} [CommRing S] (p : S⟦X⟧) :
    PowerSeries.constantCoeff (d⁄dX p) = PowerSeries.coeff 1 p := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]

private lemma derivative_mul_ps {S : Type*} [CommRing S] (F G : S⟦X⟧) :
    d⁄dX (F * G) = d⁄dX F * G + F * d⁄dX G := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm G]

private lemma polyDeriv_map_C {S : Type*} [CommRing S] (u : S⟦X⟧) :
    PowerSeries.polyDeriv (PowerSeries.map Polynomial.C u) = 0 := by
  ext n k
  rw [PowerSeries.coeff_polyDeriv, PowerSeries.coeff_map, Polynomial.derivative_C, map_zero]

private lemma map_C_derivative {S : Type*} [CommRing S] (f : S⟦X⟧) :
    PowerSeries.map Polynomial.C (d⁄dX f) = d⁄dX (PowerSeries.map Polynomial.C f) := by
  ext n k
  simp [PowerSeries.coeff_derivative]

private lemma coeff_mul_subst_eq_sum {S : Type*} [CommRing S] (d F : S⟦X⟧) {h : S⟦X⟧}
    (hh : PowerSeries.constantCoeff h = 0) (n : ℕ) :
    PowerSeries.coeff n (d * F.subst h) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff n (d * h ^ k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    (∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i d * PowerSeries.coeff (n - i) (F.subst h))
      = ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k F *
            (PowerSeries.coeff i d * PowerSeries.coeff (n - i) (h ^ k)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hle : n - i ≤ n := Nat.sub_le n i
        rw [PowerSeries.coeff_subst_eq_sum_range F hh (n - i)]
        have hext : (∑ k ∈ Finset.range (n - i + 1),
            PowerSeries.coeff k F • PowerSeries.coeff (n - i) (h ^ k)) =
              ∑ k ∈ Finset.range (n + 1),
                PowerSeries.coeff k F * PowerSeries.coeff (n - i) (h ^ k) := by
          simp_rw [smul_eq_mul]
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun k _ hk ↦ ?_
          simp only [Finset.mem_range, not_lt] at hk
          obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr hh
          rw [hg, mul_pow, PowerSeries.coeff_X_pow_mul',
            ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]
        rw [hext, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k F * PowerSeries.coeff n (d * h ^ k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end Helpers

section BridgeAndMatrix

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Underlying ordinary Riordan array `Combinatorics.RiordanArray R` attached to `D = [g, f]`. -/
def toRiordanArray (D : ExpRiordanArray R) : RiordanArray R where
  g := D.g
  f := D.f
  isUnit_constantCoeff_g := D.isUnit_constantCoeff_g
  constantCoeff_f := D.constantCoeff_f
  isUnit_coeff_one_f := D.isUnit_coeff_one_f

@[simp] theorem toRiordanArray_g (D : ExpRiordanArray R) : D.toRiordanArray.g = D.g := by rfl

@[simp] theorem toRiordanArray_f (D : ExpRiordanArray R) : D.toRiordanArray.f = D.f := by rfl

/-- Relationship `D.entry n k = (n! / k!) * D.toRiordanArray.entry n k`. -/
theorem entry_eq_mul_riordanArray_entry (D : ExpRiordanArray R) (n k : ℕ) :
    D.entry n k =
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) * D.toRiordanArray.entry n k := by
  rw [D.entry_def, RiordanArray.entry_def, toRiordanArray_g, toRiordanArray_f,
    ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul, mul_one_div]

/-- The multiplier series `D.f` of an exponential Riordan array is a delta series. -/
theorem isDeltaSeries_f (D : ExpRiordanArray R) : PaperLib.PowerSeries.IsDeltaSeries D.f :=
  (PaperLib.PowerSeries.isDeltaSeries_iff D.f).mpr ⟨D.constantCoeff_f, D.isUnit_coeff_one_f⟩

/-- Right compositional inverse relation `D.f.subst (D⁻¹).f = X`. -/
theorem subst_inv_f (D : ExpRiordanArray R) : D.f.subst (D⁻¹).f = PowerSeries.X :=
  D.f.subst_substInvOfIsUnit_right D.constantCoeff_f D.isUnit_coeff_one_f

/-- Left compositional inverse relation `(D⁻¹).f.subst D.f = X`. -/
theorem inv_f_subst (D : ExpRiordanArray R) : (D⁻¹).f.subst D.f = PowerSeries.X :=
  D.f.subst_substInvOfIsUnit_left D.constantCoeff_f D.isUnit_coeff_one_f

/-- Commuted multiplicative inverse relation `D.g.subst (D⁻¹).f * (D⁻¹).g = 1`. -/
theorem subst_mul_inv_g (D : ExpRiordanArray R) : D.g.subst (D⁻¹).f * (D⁻¹).g = 1 := by
  rw [mul_comm, D.inv_g_mul_subst_inv]

/-- Identification `(D⁻¹).g = Ring.inverse (D.g.subst D.isDeltaSeries_f.substInv)`. -/
theorem inv_g_eq_ring_inverse (D : ExpRiordanArray R) :
    (D⁻¹).g = Ring.inverse (D.g.subst D.isDeltaSeries_f.substInv) := by
  have hu : IsUnit (D.g.subst D.isDeltaSeries_f.substInv) := by
    rw [PaperLib.PowerSeries.IsDeltaSeries.substInv_def]
    exact PowerSeries.isUnit_iff_constantCoeff.mpr D.isUnit_constantCoeff_g_subst_inv
  have hmul : (D⁻¹).g * D.g.subst D.isDeltaSeries_f.substInv = 1 := by
    rw [PaperLib.PowerSeries.IsDeltaSeries.substInv_def, ← inv_f, D.inv_g_mul_subst_inv]
  rw [← mul_one (D⁻¹).g, ← Ring.mul_inverse_cancel _ hu, ← mul_assoc, hmul, one_mul]

/-- The identity exponential Riordan array `[1, X]` has Kronecker delta entries. -/
@[simp]
theorem entry_one (n k : ℕ) :
    (1 : ExpRiordanArray R).entry n k = if n = k then 1 else 0 := by
  rw [← toMatrix_apply, toMatrix_one, Matrix.one_apply]

/-- **Matrix multiplication of exponential Riordan arrays**:
`(D₁ * D₂).entry n m = ∑ k ∈ Finset.range (n + 1), D₁.entry n k * D₂.entry k m`. -/
theorem entry_mul (D₁ D₂ : ExpRiordanArray R) (n m : ℕ) :
    (D₁ * D₂).entry n m = ∑ k ∈ Finset.range (n + 1), D₁.entry n k * D₂.entry k m := by
  rw [← toMatrix_apply, toMatrix_mul, Matrix.ltMul_apply]
  simp_rw [toMatrix_apply]

/-- Interval-sum form of exponential Riordan matrix multiplication over `k ∈ [m, n]`. -/
theorem entry_mul_eq_sum_Icc (D₁ D₂ : ExpRiordanArray R) (n m : ℕ) :
    (D₁ * D₂).entry n m = ∑ k ∈ Finset.Icc m n, D₁.entry n k * D₂.entry k m := by
  rw [entry_mul]
  rcases lt_or_ge n m with hlt | hmn
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [D₂.entry_eq_zero_of_lt (by have := Finset.mem_range.mp hk; omega), mul_zero]
  · symm
    refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_Icc.mp hk).2; omega)) fun k hk hnot ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkm : k < m := by by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hk_le⟩)
    rw [D₂.entry_eq_zero_of_lt hkm, mul_zero]

/-- Right matrix-inverse orthogonality `∑ k ≤ n, D.entry n k * (D⁻¹).entry k m = δ_{n, m}`. -/
theorem sum_entry_mul_inv_entry (D : ExpRiordanArray R) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), D.entry n k * (D⁻¹).entry k m = if n = m then 1 else 0 := by
  rw [← entry_mul, mul_inv_cancel, entry_one]

/-- Left matrix-inverse orthogonality `∑ k ≤ n, (D⁻¹).entry n k * D.entry k m = δ_{n, m}`. -/
theorem sum_inv_entry_mul_entry (D : ExpRiordanArray R) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (D⁻¹).entry n k * D.entry k m = if n = m then 1 else 0 := by
  rw [← entry_mul, inv_mul_cancel, entry_one]

/-- The `n`-th row polynomial `∑ k ≤ n, D.entry n k * y^k` in `R[X]`. -/
noncomputable def rowPoly (D : ExpRiordanArray R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (D.entry n k) * Polynomial.X ^ k

/-- Definitional unfolding of `Combinatorics.ExpRiordanArray.rowPoly`. -/
theorem rowPoly_def (D : ExpRiordanArray R) (n : ℕ) :
    D.rowPoly n = ∑ k ∈ Finset.range (n + 1), Polynomial.C (D.entry n k) * Polynomial.X ^ k := by
  rfl

/-- Coefficient extraction `(D.rowPoly n).coeff k = D.entry n k` for all `n, k : ℕ`. -/
@[simp, grind =]
theorem coeff_rowPoly (D : ExpRiordanArray R) (n k : ℕ) :
    (D.rowPoly n).coeff k = D.entry n k := by
  rw [rowPoly_def, coeff_sum_poly]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rcases le_or_gt k n with hle | hgt
  · rw [Finset.sum_ite_eq (Finset.range (n + 1)) k,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
  · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun _ ↦ by
      have := Finset.mem_range.mp hj; omega, D.entry_eq_zero_of_lt hgt]

/-- The zeroth row polynomial of `[g, f]` is the constant polynomial `C (constantCoeff g)`. -/
@[simp]
theorem rowPoly_zero (D : ExpRiordanArray R) :
    D.rowPoly 0 = Polynomial.C (PowerSeries.constantCoeff D.g) := by
  ext k; rcases k with _ | k <;> simp [D.entry_eq_zero_of_lt]

/-- Over a nontrivial commutative `ℚ`-algebra, `D.rowPoly n` has exact degree `n`. -/
theorem natDegree_rowPoly [Nontrivial R] (D : ExpRiordanArray R) (n : ℕ) :
    (D.rowPoly n).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_rowPoly, D.entry_eq_zero_of_lt hk]
  · rw [coeff_rowPoly, entry_diag]
    exact (D.isUnit_constantCoeff_g.mul (D.isUnit_coeff_one_f.pow n)).ne_zero

/-- The bivariate EGF `g(X) * exp(y * f(X))` in `R[X]⟦X⟧` of `[g, f]`. -/
noncomputable def egfSeries (D : ExpRiordanArray R) : R[X]⟦X⟧ :=
  PowerSeries.map Polynomial.C D.g *
    (PowerSeries.exp R[X]).subst (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C D.f)

/-- Definitional unfolding of `Combinatorics.ExpRiordanArray.egfSeries`. -/
theorem egfSeries_def (D : ExpRiordanArray R) :
    D.egfSeries =
      PowerSeries.map Polynomial.C D.g *
        (PowerSeries.exp R[X]).subst
          (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C D.f) := by rfl

/-- The bivariate EGF of `D.rowPoly` equals `D.egfSeries`. -/
theorem egf_rowPoly (D : ExpRiordanArray R) :
    PowerSeries.egf D.rowPoly = D.egfSeries := by
  have hH0 : PowerSeries.constantCoeff
      (PowerSeries.C (Polynomial.X : R[X]) * PowerSeries.map Polynomial.C D.f) = 0 := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, D.constantCoeff_f,
      map_zero, mul_zero]
  have hterm (n j k : ℕ) :
      (PowerSeries.coeff j (PowerSeries.exp R[X]) *
        PowerSeries.coeff n (PowerSeries.map Polynomial.C D.g *
          (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C D.f) ^ j)).coeff k =
        if j = k then
          algebraMap ℚ R (1 / (j.factorial : ℚ)) * PowerSeries.coeff n (D.g * D.f ^ j)
        else 0 := by
    rw [PowerSeries.coeff_exp, mul_pow, ← map_pow PowerSeries.C,
      ← map_pow (PowerSeries.map Polynomial.C),
      show PowerSeries.map Polynomial.C D.g *
          (PowerSeries.C (Polynomial.X ^ j) * PowerSeries.map Polynomial.C (D.f ^ j)) =
        PowerSeries.C (Polynomial.X ^ j) * PowerSeries.map Polynomial.C (D.g * D.f ^ j) by
          rw [map_mul]; ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      show algebraMap ℚ R[X] (1 / (j.factorial : ℚ)) =
        Polynomial.C (algebraMap ℚ R (1 / (j.factorial : ℚ))) from rfl,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
      split_ifs with hle
      · rw [Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega), mul_zero]
      · rw [mul_zero]
  ext n k
  rw [PowerSeries.coeff_egf, egfSeries_def,
    coeff_mul_subst_eq_sum _ (PowerSeries.exp R[X]) hH0 n,
    show algebraMap ℚ R[X] (1 / (n.factorial : ℚ)) =
      Polynomial.C (algebraMap ℚ R (1 / (n.factorial : ℚ))) from rfl,
    Polynomial.coeff_C_mul, coeff_rowPoly, coeff_sum_poly]
  simp_rw [hterm]
  rcases le_or_gt k n with hkn | hnk
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h,
      D.entry_def, ← mul_assoc, ← mul_assoc, mul_comm _ (n.factorial : R),
      ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]
  · rw [D.entry_eq_zero_of_lt hnk, mul_zero]
    symm
    exact Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun _ ↦ by have := Finset.mem_range.mp hj; omega

/-- **Fundamental Theorem of Exponential Riordan Arrays** in `PowerSeries.egf` form. -/
theorem egf_mulVec (D : ExpRiordanArray R) (u : ℕ → R) :
    PowerSeries.egf (fun n ↦ ∑ k ∈ Finset.range (n + 1), D.entry n k * u k) =
      D.g * (PowerSeries.egf u).subst D.f := by
  have h := D.mk_ltMulVec_toMatrix u
  simpa only [PowerSeries.egf_def, Matrix.ltMulVec_apply, toMatrix_apply] using h

end BridgeAndMatrix

/-! ### Sheffer sequences and Roman's monomiality principle -/

section ShefferBridge

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma exp_subst_X_mul_map_C (u : R⟦X⟧) (hu : PowerSeries.constantCoeff u = 0) :
    (PowerSeries.exp R[X]).subst (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C u) =
      PowerSeries.subst (PowerSeries.map Polynomial.C u)
        (PowerSeries.rescale (Polynomial.X : R[X]) (PowerSeries.exp R[X])) := by
  have hCXu : PowerSeries.constantCoeff
      (PowerSeries.C (Polynomial.X : R[X]) * PowerSeries.map Polynomial.C u) = 0 := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, map_zero,
      mul_zero]
  have hmapU : PowerSeries.constantCoeff (PowerSeries.map (Polynomial.C : R →+* R[X]) u) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, map_zero]
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp R[X]) hCXu n,
    PowerSeries.coeff_subst_eq_sum_range
      (PowerSeries.rescale (Polynomial.X : R[X]) (PowerSeries.exp R[X])) hmapU n]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, ← map_pow PowerSeries.C, ← map_pow (PowerSeries.map Polynomial.C),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, smul_eq_mul, smul_eq_mul]
  ring

/-- The bivariate EGF of `D⁻¹` coincides with
`PaperLib.Polynomial.shefferGen D.g D.f D.isDeltaSeries_f`. -/
theorem inv_egfSeries_eq_shefferGen (D : ExpRiordanArray R) :
    (D⁻¹).egfSeries = PaperLib.Polynomial.shefferGen D.g D.f D.isDeltaSeries_f := by
  rw [egfSeries_def, PaperLib.Polynomial.shefferGen_def, D.inv_g_eq_ring_inverse, inv_f,
    ← D.isDeltaSeries_f.substInv_def,
    exp_subst_X_mul_map_C _ D.isDeltaSeries_f.constantCoeff_substInv]

/-- The row polynomials `(D⁻¹).rowPoly` coincide with `PaperLib.Polynomial.shefferSeq D.g D.f _`. -/
theorem inv_rowPoly_eq_shefferSeq (D : ExpRiordanArray R) (n : ℕ) :
    (D⁻¹).rowPoly n = PaperLib.Polynomial.shefferSeq D.g D.f D.isDeltaSeries_f n := by
  have hegf : PowerSeries.egf (D⁻¹).rowPoly =
      PowerSeries.egf (PaperLib.Polynomial.shefferSeq D.g D.f D.isDeltaSeries_f) := by
    rw [(D⁻¹).egf_rowPoly, D.inv_egfSeries_eq_shefferGen, PaperLib.Polynomial.shefferGen_eq_mk,
      PowerSeries.egf_def]
    refine PowerSeries.ext fun m ↦ ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Polynomial.smul_eq_C_mul,
      IsScalarTower.algebraMap_apply ℚ R R[X]]
    rfl
  exact congrFun (PowerSeries.egf_injective hegf) n

/-- Over any nontrivial commutative `ℚ`-algebra, `(D⁻¹).rowPoly` is a Sheffer sequence for
`(D.g, D.f)` in the sense of `PaperLib.Combinatorics.Enumerative.UmbralCalculus.Sheffer`. -/
theorem isShefferSequence_inv_rowPoly [Nontrivial R] (D : ExpRiordanArray R) :
    PaperLib.Polynomial.IsShefferSequence D.g D.f (D⁻¹).rowPoly := by
  have hfun : (D⁻¹).rowPoly = PaperLib.Polynomial.shefferSeq D.g D.f D.isDeltaSeries_f :=
    funext D.inv_rowPoly_eq_shefferSeq
  rw [hfun]
  exact PaperLib.Polynomial.isShefferSequence_shefferSeq D.isUnit_constantCoeff_g D.isDeltaSeries_f

/-- Lowering recurrence `D.f(D_y) s_n = n s_{n - 1}` for `(D⁻¹).rowPoly`. -/
theorem umbralAct_f_inv_rowPoly (D : ExpRiordanArray R) (n : ℕ) :
    PaperLib.PowerSeries.umbralAct D.f ((D⁻¹).rowPoly n) = (n : R) • (D⁻¹).rowPoly (n - 1) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact (isShefferSequence_inv_rowPoly D).umbralAct_eq n

/-- **Umbral orthogonality of Sheffer polynomials**:
`[(g(D_y) f(D_y)^m) s_n(y)]_{y = 0} = n! * δ_{m, n}`. -/
theorem coeff_zero_umbralAct_inv_rowPoly (D : ExpRiordanArray R) (m n : ℕ) :
    (PaperLib.PowerSeries.umbralAct (D.g * D.f ^ m) ((D⁻¹).rowPoly n)).coeff 0 =
      if m = n then (n.factorial : R) else 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [Polynomial.coeff_zero_eq_eval_zero, ← PaperLib.PowerSeries.umbralPair_one,
      ← PaperLib.PowerSeries.umbralPair_mul_left, one_mul,
      (isShefferSequence_inv_rowPoly D).umbralPair_eq n m]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, Ne.symm hmn]

/-- Generating-series form of umbral orthogonality:
`∑ m ≥ 0, [(g(D_y) f(D_y)^m) s_n(y)]_{y = 0} X^m / m! = X^n`. -/
theorem egf_coeff_zero_umbralAct_inv_rowPoly (D : ExpRiordanArray R) (n : ℕ) :
    PowerSeries.egf
      (fun m ↦ (PaperLib.PowerSeries.umbralAct (D.g * D.f ^ m) ((D⁻¹).rowPoly n)).coeff 0) =
        PowerSeries.X ^ n := by
  ext m
  rw [PowerSeries.coeff_egf, coeff_zero_umbralAct_inv_rowPoly, PowerSeries.coeff_X_pow]
  split_ifs with hmn
  · subst hmn
    have hnf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, one_div_mul_cancel hnf, map_one]
  · rw [mul_zero]

/-- Roman's monomiality raising operator
`M = (M_y - g'(D_y) / g(D_y)) * (f'(D_y))⁻¹` in `Module.End R R[X]`. -/
noncomputable def shefferRaisingOp (D : ExpRiordanArray R) : Module.End R R[X] :=
  let gInv := PowerSeries.invOfUnit D.g D.isUnit_constantCoeff_g.unit
  let dfInv := PowerSeries.invOfUnit (d⁄dX D.f) D.isUnit_coeff_one_f.unit
  (LinearMap.mulLeft R Polynomial.X - PaperLib.PowerSeries.umbralOp (d⁄dX D.g * gInv)) *
    PaperLib.PowerSeries.umbralOp dfInv

/-- Definitional unfolding of `Combinatorics.ExpRiordanArray.shefferRaisingOp`. -/
theorem shefferRaisingOp_def (D : ExpRiordanArray R) :
    D.shefferRaisingOp =
      (LinearMap.mulLeft R Polynomial.X -
        PaperLib.PowerSeries.umbralOp
          (d⁄dX D.g * PowerSeries.invOfUnit D.g D.isUnit_constantCoeff_g.unit)) *
        PaperLib.PowerSeries.umbralOp
          (PowerSeries.invOfUnit (d⁄dX D.f) D.isUnit_coeff_one_f.unit) := by rfl

/-- **Weyl algebra commutation relation `[P, M] = 1`** with lowering
`P = PaperLib.PowerSeries.umbralOp D.f` and raising `M = D.shefferRaisingOp`. -/
theorem umbralOp_f_mul_shefferRaisingOp_sub (D : ExpRiordanArray R) :
    PaperLib.PowerSeries.umbralOp D.f * D.shefferRaisingOp -
      D.shefferRaisingOp * PaperLib.PowerSeries.umbralOp D.f = 1 := by
  set gInv := PowerSeries.invOfUnit D.g D.isUnit_constantCoeff_g.unit
  set dfInv := PowerSeries.invOfUnit (d⁄dX D.f) D.isUnit_coeff_one_f.unit
  have hcommA : PaperLib.PowerSeries.umbralOp D.f *
      PaperLib.PowerSeries.umbralOp (d⁄dX D.g * gInv) =
      PaperLib.PowerSeries.umbralOp (d⁄dX D.g * gInv) *
        PaperLib.PowerSeries.umbralOp D.f := by
    rw [← map_mul, ← map_mul, mul_comm]
  have hcommB : PaperLib.PowerSeries.umbralOp dfInv * PaperLib.PowerSeries.umbralOp D.f =
      PaperLib.PowerSeries.umbralOp D.f * PaperLib.PowerSeries.umbralOp dfInv := by
    rw [← map_mul, ← map_mul, mul_comm]
  have hdf : d⁄dX D.f * dfInv = 1 :=
    PowerSeries.mul_invOfUnit (d⁄dX D.f) D.isUnit_coeff_one_f.unit
      (by rw [constantCoeff_derivative, IsUnit.unit_spec])
  set P := PaperLib.PowerSeries.umbralOp D.f
  set XOp : Module.End R R[X] := LinearMap.mulLeft R Polynomial.X
  set A := PaperLib.PowerSeries.umbralOp (d⁄dX D.g * gInv)
  set B := PaperLib.PowerSeries.umbralOp dfInv
  have h1 : P * ((XOp - A) * B) = (P * XOp - A * P) * B := by
    rw [← mul_assoc, mul_sub, hcommA]
  have h2 : (XOp - A) * B * P = (XOp * P - A * P) * B := by
    rw [mul_assoc, hcommB, ← mul_assoc, sub_mul]
  rw [shefferRaisingOp_def]
  change P * ((XOp - A) * B) - (XOp - A) * B * P = 1
  rw [h1, h2, ← sub_mul, sub_sub_sub_cancel_right, PowerSeries.umbralOp_mul_mulLeft_X_sub,
    ← map_mul, hdf, map_one]

private noncomputable def liftPolyEnd (L : Module.End R R[X]) : R[X]⟦X⟧ →ₗ[R] R[X]⟦X⟧ where
  toFun F := PowerSeries.mk fun n ↦ L (PowerSeries.coeff n F)
  map_add' F G := PowerSeries.ext fun n ↦ by simp
  map_smul' r F := PowerSeries.ext fun n ↦ by simp

omit [Algebra ℚ R] in
private lemma coeff_liftPolyEnd (L : Module.End R R[X]) (F : R[X]⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (liftPolyEnd L F) = L (PowerSeries.coeff n F) := by simp [liftPolyEnd]

omit [Algebra ℚ R] in
private lemma liftPolyEnd_map_C_mul (L : Module.End R R[X]) (G : R⟦X⟧) (F : R[X]⟦X⟧) :
    liftPolyEnd L (PowerSeries.map Polynomial.C G * F) =
      PowerSeries.map Polynomial.C G * liftPolyEnd L F := by
  ext n k
  rw [coeff_liftPolyEnd, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hsmul (G' : R⟦X⟧) (F' : R[X]⟦X⟧) (ij : ℕ × ℕ) :
      PowerSeries.coeff ij.1 (PowerSeries.map Polynomial.C G') * PowerSeries.coeff ij.2 F' =
        PowerSeries.coeff ij.1 G' • PowerSeries.coeff ij.2 F' := by
    rw [PowerSeries.coeff_map, Polynomial.smul_eq_C_mul]
  simp_rw [hsmul, map_sum, LinearMap.map_smul, coeff_liftPolyEnd]

omit [Algebra ℚ R] in
private lemma liftPolyEnd_mulLeft_X (F : R[X]⟦X⟧) :
    liftPolyEnd (LinearMap.mulLeft R Polynomial.X) F = PowerSeries.C Polynomial.X * F := by
  ext n k; rw [coeff_liftPolyEnd, LinearMap.mulLeft_apply, PowerSeries.coeff_C_mul]

omit [Algebra ℚ R] in
private lemma coeff_iterate_polyDeriv (k n : ℕ) (F : R[X]⟦X⟧) :
    PowerSeries.coeff n ((PowerSeries.polyDeriv (R := R))^[k] F) =
      Polynomial.derivative^[k] (PowerSeries.coeff n F) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      PowerSeries.coeff_polyDeriv, ih]

private lemma liftPolyEnd_egf (L : Module.End R R[X]) (f : ℕ → R[X]) :
    liftPolyEnd L (PowerSeries.egf f) = PowerSeries.egf (fun n ↦ L (f n)) := by
  ext n k
  rw [coeff_liftPolyEnd, PowerSeries.coeff_egf, PowerSeries.coeff_egf,
    show algebraMap ℚ R[X] (1 / (n.factorial : ℚ)) * f n =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) • f n by rw [Polynomial.smul_eq_C_mul]; rfl,
    LinearMap.map_smul,
    show algebraMap ℚ R[X] (1 / (n.factorial : ℚ)) * L (f n) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) • L (f n) by rw [Polynomial.smul_eq_C_mul]; rfl]

private lemma iterate_polyDeriv_exp_subst {u : R⟦X⟧} (hu : PowerSeries.constantCoeff u = 0)
    (k : ℕ) :
    (PowerSeries.polyDeriv (R := R))^[k]
      ((PowerSeries.exp R[X]).subst
        (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C u)) =
      PowerSeries.map Polynomial.C (u ^ k) *
        (PowerSeries.exp R[X]).subst
          (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C u) := by
  set E : R[X]⟦X⟧ :=
    (PowerSeries.exp R[X]).subst (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C u)
  have hH0 : PowerSeries.constantCoeff
      (PowerSeries.C (Polynomial.X : R[X]) * PowerSeries.map Polynomial.C u) = 0 := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, map_zero,
      mul_zero]
  have hpd_exp : PowerSeries.polyDeriv (PowerSeries.exp R[X]) = 0 := by
    ext m j
    rw [PowerSeries.coeff_polyDeriv, PowerSeries.coeff_exp,
      show algebraMap ℚ R[X] (1 / (m.factorial : ℚ)) =
        Polynomial.C (algebraMap ℚ R (1 / (m.factorial : ℚ))) from rfl,
      Polynomial.derivative_C, map_zero]
  have hE1 : PowerSeries.polyDeriv E = PowerSeries.map Polynomial.C u * E := by
    rw [PowerSeries.polyDeriv_subst (PowerSeries.exp R[X]) hH0, hpd_exp,
      PowerSeries.subst_zero, zero_add, PowerSeries.derivative_exp,
      PowerSeries.polyDeriv_C_mul, Polynomial.derivative_X, map_one, one_mul, polyDeriv_map_C,
      mul_zero, add_zero, mul_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, PowerSeries.polyDeriv_mul, polyDeriv_map_C, zero_mul,
      zero_add, hE1, ← mul_assoc, ← map_mul, ← pow_succ]

private lemma liftPolyEnd_umbralOp_egfSeries (φ G : R⟦X⟧) {u : R⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 0) :
    liftPolyEnd (PaperLib.PowerSeries.umbralOp φ)
      (PowerSeries.map Polynomial.C G *
        (PowerSeries.exp R[X]).subst
          (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C u)) =
      PowerSeries.map Polynomial.C (G * φ.subst u) *
        (PowerSeries.exp R[X]).subst
          (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C u) := by
  set E : R[X]⟦X⟧ :=
    (PowerSeries.exp R[X]).subst (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C u)
  have hH0 : PowerSeries.constantCoeff
      (PowerSeries.C (Polynomial.X : R[X]) * PowerSeries.map Polynomial.C u) = 0 := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, map_zero,
      mul_zero]
  have hdeg (n : ℕ) : (PowerSeries.coeff n E).natDegree + 1 ≤ n + 1 := by
    refine Nat.succ_le_succ ?_
    rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp R[X]) hH0 n]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_pow, ← map_pow PowerSeries.C, ← map_pow (PowerSeries.map Polynomial.C),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_map, smul_eq_mul, PowerSeries.coeff_exp,
      show algebraMap ℚ R[X] (1 / (j.factorial : ℚ)) =
        Polynomial.C (algebraMap ℚ R (1 / (j.factorial : ℚ))) from rfl]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_mul_le (p := Polynomial.X ^ j) (q := Polynomial.C _)).trans
        (by rw [Polynomial.natDegree_C, add_zero]
            exact (Polynomial.natDegree_X_pow_le j).trans hjn))
  rw [liftPolyEnd_map_C_mul, map_mul (PowerSeries.map Polynomial.C), mul_assoc]
  congr 1
  ext n m
  rw [coeff_liftPolyEnd, PaperLib.PowerSeries.umbralOp_apply,
    PaperLib.PowerSeries.umbralAct_eq_sum_of_le φ _ (hdeg n),
    mul_comm (PowerSeries.map Polynomial.C (φ.subst u)) E]
  have hmap : PowerSeries.map Polynomial.C (φ.subst u) =
      (PowerSeries.map Polynomial.C φ).subst (PowerSeries.map Polynomial.C u) :=
    PowerSeries.map_subst (.of_constantCoeff_zero' hu) φ
  have hu0 : PowerSeries.constantCoeff (PowerSeries.map (Polynomial.C : R →+* R[X]) u) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, map_zero]
  rw [hmap, coeff_mul_subst_eq_sum E (PowerSeries.map Polynomial.C φ) hu0 n]
  refine congrArg (fun p : R[X] ↦ p.coeff m) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← coeff_iterate_polyDeriv, iterate_polyDeriv_exp_subst hu k, PowerSeries.coeff_map,
    Polynomial.smul_eq_C_mul, mul_comm E, ← map_pow]

/-- **Roman's monomiality raising identity**: `D.shefferRaisingOp ((D⁻¹).rowPoly n) = (D⁻¹).rowPoly
(n + 1)` for all `n : ℕ`. -/
theorem shefferRaisingOp_inv_rowPoly (D : ExpRiordanArray R) (n : ℕ) :
    D.shefferRaisingOp ((D⁻¹).rowPoly n) = (D⁻¹).rowPoly (n + 1) := by
  suffices h : PowerSeries.egf (fun k ↦ D.shefferRaisingOp ((D⁻¹).rowPoly k)) =
      PowerSeries.egf (fun k ↦ (D⁻¹).rowPoly (k + 1)) from
    congrFun (PowerSeries.egf_injective h) n
  set fbar := (D⁻¹).f
  set gbar := (D⁻¹).g
  set gInv := PowerSeries.invOfUnit D.g D.isUnit_constantCoeff_g.unit
  set dfInv := PowerSeries.invOfUnit (d⁄dX D.f) D.isUnit_coeff_one_f.unit
  set E : R[X]⟦X⟧ :=
    (PowerSeries.exp R[X]).subst (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C fbar)
  have hfbar_s : PowerSeries.HasSubst fbar := (D⁻¹).hasSubst_f
  have hdf_unit : (d⁄dX D.f).subst fbar * dfInv.subst fbar = 1 := by
    have hdf1 : d⁄dX D.f * dfInv = 1 :=
      PowerSeries.mul_invOfUnit (d⁄dX D.f) D.isUnit_coeff_one_f.unit
        (by rw [constantCoeff_derivative, IsUnit.unit_spec])
    rw [← PowerSeries.subst_mul hfbar_s, hdf1, PowerSeries.subst_one]
  have hdfInv_eq : dfInv.subst fbar = d⁄dX fbar := by
    have hchain := PowerSeries.derivative_subst_substInvOfIsUnit_mul_derivative
      D.constantCoeff_f D.isUnit_coeff_one_f
    change (d⁄dX D.f).subst fbar * d⁄dX fbar = 1 at hchain
    calc
      dfInv.subst fbar = dfInv.subst fbar * ((d⁄dX D.f).subst fbar * d⁄dX fbar) := by
        rw [hchain, mul_one]
      _ = ((d⁄dX D.f).subst fbar * dfInv.subst fbar) * d⁄dX fbar := by ring
      _ = d⁄dX fbar := by rw [hdf_unit, one_mul]
  have hgInv_eq : gInv.subst fbar = gbar := by
    have hd1 : D.g * gInv = 1 :=
      PowerSeries.mul_invOfUnit D.g D.isUnit_constantCoeff_g.unit
        D.isUnit_constantCoeff_g.unit_spec.symm
    have hd_sub : D.g.subst fbar * gInv.subst fbar = 1 := by
      rw [← PowerSeries.subst_mul hfbar_s, hd1, PowerSeries.subst_one]
    calc
      gInv.subst fbar = (gbar * D.g.subst fbar) * gInv.subst fbar := by
        rw [D.inv_g_mul_subst_inv, one_mul]
      _ = gbar * (D.g.subst fbar * gInv.subst fbar) := by ring
      _ = gbar := by rw [hd_sub, mul_one]
  have hdgbar : -(gbar * d⁄dX fbar * (d⁄dX D.g * gInv).subst fbar) = d⁄dX gbar := by
    have hprod_deriv := congrArg (d⁄dX) D.inv_g_mul_subst_inv
    rw [Derivation.map_one_eq_zero, derivative_mul_ps, PowerSeries.derivative_subst hfbar_s]
      at hprod_deriv
    rw [PowerSeries.subst_mul hfbar_s, hgInv_eq]
    linear_combination -gbar * hprod_deriv + d⁄dX gbar * D.inv_g_mul_subst_inv
  have hH_s : PowerSeries.HasSubst
      (PowerSeries.C (Polynomial.X : R[X]) * PowerSeries.map Polynomial.C fbar) :=
    .of_constantCoeff_zero' (by
      rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        (D⁻¹).constantCoeff_f, map_zero, mul_zero])
  have hderiv_egf : d⁄dX (D⁻¹).egfSeries =
      (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (gbar * d⁄dX fbar) +
        PowerSeries.map Polynomial.C (d⁄dX gbar)) * E := by
    have hbase : (D⁻¹).egfSeries = PowerSeries.map Polynomial.C gbar * E := rfl
    rw [hbase, derivative_mul_ps, ← map_C_derivative, PowerSeries.derivative_subst hH_s,
      PowerSeries.derivative_exp, derivative_mul_ps, PowerSeries.derivative_C, zero_mul, zero_add,
      ← map_C_derivative, map_mul]
    ring
  rw [← PowerSeries.derivative_egf, ← liftPolyEnd_egf, (D⁻¹).egf_rowPoly, hderiv_egf]
  have hcomp : liftPolyEnd D.shefferRaisingOp (D⁻¹).egfSeries =
      liftPolyEnd (LinearMap.mulLeft R Polynomial.X)
        (liftPolyEnd (PaperLib.PowerSeries.umbralOp dfInv)
          (PowerSeries.map Polynomial.C gbar * E)) -
      liftPolyEnd (PaperLib.PowerSeries.umbralOp (d⁄dX D.g * gInv))
        (liftPolyEnd (PaperLib.PowerSeries.umbralOp dfInv)
          (PowerSeries.map Polynomial.C gbar * E)) := by
    ext m j
    simp [shefferRaisingOp_def, egfSeries_def, coeff_liftPolyEnd, E, fbar,
      gbar, gInv, dfInv]
  rw [hcomp, liftPolyEnd_umbralOp_egfSeries dfInv gbar (D⁻¹).constantCoeff_f, hdfInv_eq,
    liftPolyEnd_mulLeft_X,
    liftPolyEnd_umbralOp_egfSeries (d⁄dX D.g * gInv) (gbar * d⁄dX fbar) (D⁻¹).constantCoeff_f,
    ← mul_assoc (PowerSeries.C Polynomial.X), ← sub_mul, sub_eq_add_neg, ← map_neg]
  change (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (gbar * d⁄dX fbar) +
      PowerSeries.map Polynomial.C (-(gbar * d⁄dX fbar * (d⁄dX D.g * gInv).subst fbar))) * E = _
  rw [hdgbar]

/-- When `constantCoeff D.g = 1`, `(D.shefferRaisingOp ^ n) 1 = (D⁻¹).rowPoly n`. -/
theorem pow_shefferRaisingOp_one {D : ExpRiordanArray R}
    (hg : PowerSeries.constantCoeff D.g = 1) (n : ℕ) :
    (D.shefferRaisingOp ^ n) 1 = (D⁻¹).rowPoly n := by
  have hg_inv : PowerSeries.constantCoeff (D⁻¹).g = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff D.inv_g_mul_subst_inv
    rwa [map_mul, map_one, constantCoeff_subst_of_zero _ (D⁻¹).constantCoeff_f, hg, mul_one] at h1
  induction n with
  | zero => simp [rowPoly_zero, hg_inv]
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, shefferRaisingOp_inv_rowPoly]

/-- **Exponentiated raising-operator representation**: when `constantCoeff D.g = 1`,
`PowerSeries.egf (fun n ↦ (D.shefferRaisingOp ^ n) 1) = (D⁻¹).egfSeries`. -/
theorem egf_pow_shefferRaisingOp_one {D : ExpRiordanArray R}
    (hg : PowerSeries.constantCoeff D.g = 1) :
    PowerSeries.egf (fun n ↦ (D.shefferRaisingOp ^ n) 1) = (D⁻¹).egfSeries := by
  simp_rw [pow_shefferRaisingOp_one hg, (D⁻¹).egf_rowPoly]

end ShefferBridge

/-! ### Touchard--Stirling and probabilists' Hermite realizations -/

section Touchard

/-- The Touchard exponential Riordan array `[1, exp R - 1]`. -/
noncomputable def touchard (R : Type*) [CommRing R] [Algebra ℚ R] : ExpRiordanArray R :=
  ⟨1, PowerSeries.exp R - 1, by simp, by simp, by simp⟩

variable {R : Type*} [CommRing R] [Algebra ℚ R]

@[simp] theorem touchard_g : (touchard R).g = 1 := by rfl

@[simp] theorem touchard_f : (touchard R).f = PowerSeries.exp R - 1 := by rfl

/-- The `(n, k)`-entry of `touchard R` is `Nat.stirlingSecond n k`. -/
theorem touchard_entry (n k : ℕ) :
    (touchard R).entry n k = (Nat.stirlingSecond n k : R) := by
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [entry_def, touchard_g, touchard_f, one_mul,
    PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
    smul_eq_mul, PowerSeries.coeff_stirlingSecondPow,
    ← map_natCast (algebraMap ℚ R) n.factorial, ← map_natCast (algebraMap ℚ R) k.factorial,
    ← map_mul (algebraMap ℚ R), ← map_mul (algebraMap ℚ R), ← map_mul (algebraMap ℚ R)]
  have hrat : (n.factorial : ℚ) * (1 / (k.factorial : ℚ)) *
      ((k.factorial : ℚ) * ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ))) =
        (Nat.stirlingSecond n k : ℚ) := by
    field_simp
  rw [hrat, map_natCast]

/-- The inverse entry `((touchard R)⁻¹).entry n k` is `Nat.signedStirlingFirst n k`. -/
theorem inv_touchard_entry (n k : ℕ) :
    ((touchard R)⁻¹).entry n k = (Nat.signedStirlingFirst n k : R) := by
  have hinv_f : ((touchard R)⁻¹).f = PowerSeries.log R := by
    symm
    refine (touchard R).f.eq_substInvOfIsUnit_of_subst_eq_X
      (touchard R).constantCoeff_f (touchard R).isUnit_coeff_one_f PowerSeries.HasSubst.log ?_
    rw [touchard_f, PowerSeries.subst_sub PowerSeries.HasSubst.log, PowerSeries.subst_exp_log,
      PowerSeries.subst_one, add_sub_cancel_left]
  have hinv_g : ((touchard R)⁻¹).g = 1 := by
    have h1 := (touchard R).inv_g_mul_subst_inv
    rwa [touchard_g, PowerSeries.subst_one, mul_one] at h1
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [entry_def, hinv_g, hinv_f, one_mul,
    PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_stirlingFirstPow,
    ← map_natCast (algebraMap ℚ R) n.factorial, ← map_natCast (algebraMap ℚ R) k.factorial,
    ← map_mul (algebraMap ℚ R), ← map_mul (algebraMap ℚ R), ← map_mul (algebraMap ℚ R)]
  have hrat : (n.factorial : ℚ) * (1 / (k.factorial : ℚ)) *
      ((k.factorial : ℚ) * ((Nat.signedStirlingFirst n k : ℚ) / (n.factorial : ℚ))) =
        (Nat.signedStirlingFirst n k : ℚ) := by
    field_simp
  rw [hrat, map_intCast]

end Touchard

section Hermite

/-- The Appell/Sheffer pair `[exp(X^2 / 2), X]` generating the probabilists' Hermite polynomials.
-/
noncomputable def hermitePair (R : Type*) [CommRing R] [Algebra ℚ R] : ExpRiordanArray R where
  g := (PowerSeries.exp R).subst (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X ^ 2)
  f := PowerSeries.X
  isUnit_constantCoeff_g := by rw [constantCoeff_subst_of_zero _ (by simp)]; simp
  constantCoeff_f := PowerSeries.constantCoeff_X
  isUnit_coeff_one_f := by simp

variable {R : Type*} [CommRing R] [Algebra ℚ R]

@[simp]
theorem hermitePair_g :
    (hermitePair R).g =
      (PowerSeries.exp R).subst
        (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X ^ 2) := by rfl

@[simp] theorem hermitePair_f : (hermitePair R).f = PowerSeries.X := by rfl

/-- For the probabilists' Hermite pair, the lowering operator
`PaperLib.PowerSeries.umbralOp (hermitePair R).f` is `Polynomial.derivative`. -/
theorem umbralOp_f_hermitePair :
    PaperLib.PowerSeries.umbralOp (hermitePair R).f = Polynomial.derivative :=
  LinearMap.ext fun p ↦ by
    rw [hermitePair_f, PaperLib.PowerSeries.umbralOp_apply, PaperLib.PowerSeries.umbralAct_X]

/-- For the probabilists' Hermite pair, Roman's raising operator is `M_y - D_y`. -/
theorem shefferRaisingOp_hermitePair :
    (hermitePair R).shefferRaisingOp =
      LinearMap.mulLeft R Polynomial.X - Polynomial.derivative := by
  set g := (hermitePair R).g
  set gInv := PowerSeries.invOfUnit g (hermitePair R).isUnit_constantCoeff_g.unit
  set dfInv := PowerSeries.invOfUnit (d⁄dX (hermitePair R).f)
    (hermitePair R).isUnit_coeff_one_f.unit
  have hdf1 : dfInv = 1 := by
    have h : d⁄dX (hermitePair R).f * dfInv = 1 :=
      PowerSeries.mul_invOfUnit (d⁄dX (hermitePair R).f) (hermitePair R).isUnit_coeff_one_f.unit
        (by rw [constantCoeff_derivative, IsUnit.unit_spec])
    have hdX : d⁄dX (hermitePair R).f = 1 := by rw [hermitePair_f, PowerSeries.derivative_X]
    rwa [hdX, one_mul] at h
  have hdg : d⁄dX g = g * PowerSeries.X := by
    have hs : PowerSeries.HasSubst
        (PowerSeries.C (algebraMap ℚ R (1 / 2)) * (PowerSeries.X : R⟦X⟧) ^ 2) :=
      .of_constantCoeff_zero' (by simp)
    change d⁄dX ((PowerSeries.exp R).subst _) = g * PowerSeries.X
    rw [PowerSeries.derivative_subst hs, PowerSeries.derivative_exp]
    congr 1
    rw [derivative_mul_ps, PowerSeries.derivative_C, zero_mul, zero_add,
      PowerSeries.derivative_pow, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      PowerSeries.derivative_X, mul_one, ← mul_assoc, ← map_natCast PowerSeries.C 2,
      Nat.cast_ofNat, ← map_ofNat (algebraMap ℚ R) 2,
      ← map_mul PowerSeries.C, ← map_mul (algebraMap ℚ R),
      show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one, map_one, one_mul]
  have hgInv : g * gInv = 1 :=
    PowerSeries.mul_invOfUnit g (hermitePair R).isUnit_constantCoeff_g.unit
      (hermitePair R).isUnit_constantCoeff_g.unit_spec.symm
  have hlog : d⁄dX g * gInv = PowerSeries.X := by rw [hdg, mul_right_comm, hgInv, one_mul]
  change (LinearMap.mulLeft R Polynomial.X - PaperLib.PowerSeries.umbralOp (d⁄dX g * gInv)) *
      PaperLib.PowerSeries.umbralOp dfInv = _
  rw [hdf1, hlog, map_one, mul_one]
  congr 1
  exact LinearMap.ext fun p ↦ by
    rw [PaperLib.PowerSeries.umbralOp_apply, PaperLib.PowerSeries.umbralAct_X]

/-- The Sheffer row polynomials `((hermitePair R)⁻¹).rowPoly n` coincide with
`Polynomial.hermite n`. -/
theorem inv_hermitePair_rowPoly (n : ℕ) :
    ((hermitePair R)⁻¹).rowPoly n = (Polynomial.hermite n).map (Int.castRingHom R) := by
  have hg0 : PowerSeries.constantCoeff (hermitePair R).g = 1 := by
    rw [hermitePair_g, constantCoeff_subst_of_zero _ (by simp), PowerSeries.constantCoeff_exp]
  induction n with
  | zero =>
    rw [← pow_shefferRaisingOp_one hg0 0, pow_zero, one_apply_eq_self, Polynomial.hermite_zero,
      Polynomial.map_C, map_one, map_one]
  | succ n ih =>
    rw [← shefferRaisingOp_inv_rowPoly, shefferRaisingOp_hermitePair, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, ih, Polynomial.hermite_succ, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.derivative_map]

/-- Action of `g(D_y) = exp(D_y^2 / 2)` on `1 : R[X]` equals `1`. -/
theorem umbralAct_g_hermitePair_one :
    PaperLib.PowerSeries.umbralAct (hermitePair R).g 1 = 1 := by
  rw [PowerSeries.umbralAct_apply_one, hermitePair_g, constantCoeff_subst_of_zero _ (by simp),
    PowerSeries.constantCoeff_exp, map_one]

/-- Sharpness witness over any nontrivial commutative `ℚ`-algebra: whereas `f(D_y)` annihilates
`1`, `g(D_y)(1) = 1 ≠ 0`. -/
theorem umbralAct_g_hermitePair_one_ne_zero [Nontrivial R] :
    PaperLib.PowerSeries.umbralAct (hermitePair R).g 1 ≠ 0 := by
  rw [umbralAct_g_hermitePair_one]; exact one_ne_zero

end Hermite

end Combinatorics.ExpRiordanArray
