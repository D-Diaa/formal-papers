module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Local Positivity for Simultaneous Diagonal Systems in Differing Degrees

Local positivity pillars (under standard Lean axioms) of the Hardy–Littlewood circle method for
simultaneous diagonal systems $\sum_{j = 1}^s C_{i, j} x_j^{k + 1} = 0$:
1. **$p$-adic singular series positivity**: `CircleMethod.diagModSum`, `CircleMethod.primMatFinset`,
   `CircleMethod.diagSingSeriesTerm`, `CircleMethod.modSolCount`, orthogonality, coprime
   multiplicativity, multivariate Hensel–Newton lifting, and Euler-product strict positivity.
2. **Real singular integral positivity**: `CircleMethod.diagOscFactor`, Gaussian-kernel limit, and
   inverse-function strict positivity.

## Main declarations

- `CircleMethod.diagSysEval`, `CircleMethod.diagSysJacobian`, `CircleMethod.IsNonsingularDiagSol`,
  `CircleMethod.isNonsingularDiagSol_smul_iff`, `CircleMethod.IsNonsingularDiagSol.smul`,
  `CircleMethod.isNonsingularDiagSol_real_and_padic_of_int`.
- `CircleMethod.diagModSum`, `CircleMethod.primMatFinset`, `CircleMethod.diagSingSeriesTerm`,
  `CircleMethod.modSolCount`, `CircleMethod.diagSingSeriesTerm_one`,
  `CircleMethod.diagSingSeriesTerm_mul_of_coprime`, `CircleMethod.sum_diagSingSeriesTerm_divisors`,
  `CircleMethod.sum_diagSingSeriesTerm_prime_pow`,
  `CircleMethod.modSolCount_ge_of_isNonsingularDiagSol_padic`,
  `CircleMethod.diagSingSeries_nonneg_and_pos`.
- `CircleMethod.diagOscFactor`, `CircleMethod.tendsto_gaussian_diagSingIntegral`,
  `CircleMethod.diagSingIntegral_nonneg_and_pos`.
-/

public section

open Filter MeasureTheory Topology

namespace CircleMethod

/-! ### Diagonal systems, Jacobians, and nonsingular solutions -/

/-- Evaluation map $\sum_j C_{i,j} x_j^{k+1}$ of the simultaneous diagonal system. -/
def diagSysEval {R : Type*} [CommRing R] {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ)
    (x : Fin s → R) : Fin r × Fin K → R :=
  fun ik ↦ ∑ j : Fin s, (C ik.1 j : R) * x j ^ (ik.2.val + 1)

@[simp] theorem diagSysEval_apply {R : Type*} [CommRing R] {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ)
    (K : ℕ) (x : Fin s → R) (ik : Fin r × Fin K) :
    diagSysEval C K x ik = ∑ j : Fin s, (C ik.1 j : R) * x j ^ (ik.2.val + 1) := by rfl

/-- Jacobian matrix $((k + 1) C_{i,j} x_j^k)$ of `CircleMethod.diagSysEval C K` at $x$. -/
def diagSysJacobian {R : Type*} [CommRing R] {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ)
    (x : Fin s → R) : Matrix (Fin r × Fin K) (Fin s) R :=
  Matrix.of fun ik j ↦ ((ik.2.val + 1 : ℕ) : R) * (C ik.1 j : R) * x j ^ ik.2.val

@[simp] theorem diagSysJacobian_apply {R : Type*} [CommRing R] {r s : ℕ}
    (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ) (x : Fin s → R) (ik : Fin r × Fin K) (j : Fin s) :
    diagSysJacobian C K x ik j =
      ((ik.2.val + 1 : ℕ) : R) * (C ik.1 j : R) * x j ^ ik.2.val := by rfl

/-- A nonsingular solution $x \in R^s$ solves `diagSysEval C K x = 0` with Jacobian rank $rK$. -/
def IsNonsingularDiagSol {R : Type*} [Field R] {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ)
    (x : Fin s → R) : Prop :=
  diagSysEval C K x = 0 ∧ (diagSysJacobian C K x).rank = r * K

/-- Ring homomorphism functoriality of `CircleMethod.diagSysEval`. -/
theorem diagSysEval_map {R S : Type*} [CommRing R] [CommRing S] {r s : ℕ}
    (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ) (f : R →+* S) (x : Fin s → R) (ik : Fin r × Fin K) :
    diagSysEval C K (fun j ↦ f (x j)) ik = f (diagSysEval C K x ik) := by
  simp only [diagSysEval_apply, map_sum, map_mul, map_intCast, map_pow]

/-- Ring homomorphism functoriality of `CircleMethod.diagSysJacobian`. -/
theorem diagSysJacobian_map {R S : Type*} [CommRing R] [CommRing S] {r s : ℕ}
    (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ) (f : R →+* S) (x : Fin s → R) :
    diagSysJacobian C K (fun j ↦ f (x j)) = (diagSysJacobian C K x).map f := by
  ext ik j; simp only [diagSysJacobian_apply, Matrix.map_apply, map_mul, map_natCast, map_intCast,
    map_pow]

/-- Degree-homogeneous scaling of `CircleMethod.diagSysEval`. -/
theorem diagSysEval_smul {R : Type*} [CommRing R] {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ)
    (K : ℕ) (lam : R) (x : Fin s → R) (ik : Fin r × Fin K) :
    diagSysEval C K (lam • x) ik = lam ^ (ik.2.val + 1) * diagSysEval C K x ik := by
  simp only [diagSysEval_apply, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Row-scaled Jacobian under homogeneous scaling of the variables. -/
theorem diagSysJacobian_smul {R : Type*} [CommRing R] {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ)
    (K : ℕ) (lam : R) (x : Fin s → R) :
    diagSysJacobian C K (lam • x) =
      Matrix.diagonal (fun ik : Fin r × Fin K ↦ lam ^ ik.2.val) * diagSysJacobian C K x := by
  ext ik j
  simp only [diagSysJacobian_apply, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_mul, mul_pow]; ring

private lemma rank_eq_card_iff_exists_submatrix_det_ne_zero {R m n : Type*} [Field R]
    [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n R) :
    A.rank = Fintype.card m ↔ ∃ σ : m ↪ n, (A.submatrix id σ).det ≠ 0 := by
  classical
  refine ⟨fun hrank ↦ ?_, fun ⟨σ, hdet⟩ ↦ ?_⟩
  · have hspan : Submodule.span R (Set.range fun j : n ↦ A.col j) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [← A.rank_eq_finrank_span_cols, hrank, Module.finrank_pi])
    obtain ⟨I, hI_sub, hI_span, hI_lin⟩ :=
      exists_linearIndependent R (Set.range fun j : n ↦ A.col j)
    have hI_top : ⊤ ≤ Submodule.span R (Set.range ((↑) : I → m → R)) := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hI_span, hspan]
    let _ : Fintype I := ((Set.finite_range _).subset hI_sub).fintype
    have hcard : Fintype.card I = Fintype.card m := by
      have hfin := Module.finrank_eq_card_basis (Module.Basis.mk hI_lin hI_top)
      rw [Module.finrank_pi] at hfin; exact hfin.symm
    let e : m ≃ I := (Fintype.equivOfCardEq hcard).symm
    let f : m → n := fun i ↦ (hI_sub (e i).2).choose
    have hf_col : ∀ i : m, A.col (f i) = (e i : m → R) := fun i ↦ (hI_sub (e i).2).choose_spec
    have hlin_f : LinearIndependent R (fun i : m ↦ A.col (f i)) := by
      rw [show (fun i : m ↦ A.col (f i)) = ((↑) : I → m → R) ∘ e from funext hf_col]
      exact hI_lin.comp e e.injective
    refine ⟨⟨f, fun _ _ h ↦ e.injective (Subtype.ext (by rw [← hf_col, ← hf_col, h]))⟩, ?_⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp
      (Matrix.mulVec_injective_iff.mpr hlin_f))).ne_zero
  · have hle : A.rank ≤ Fintype.card m :=
      A.rank_eq_finrank_span_cols ▸ (Submodule.finrank_le _).trans_eq (Module.finrank_pi R)
    have hinj : Function.Injective (A.submatrix id σ).toLin' :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hsub := Matrix.mulVec_surjective_iff_rank_eq_card.mp
      (LinearMap.injective_iff_surjective.mp hinj)
    refine le_antisymm hle ?_
    rw [← hsub, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨σ i, hi⟩)

/-- A nonsingular solution of a simultaneous diagonal system requires at least $r K$ variables. -/
theorem IsNonsingularDiagSol.le_numVars {R : Type*} [Field R] {r s : ℕ}
    {C : Matrix (Fin r) (Fin s) ℤ} {K : ℕ} {x : Fin s → R}
    (hx : IsNonsingularDiagSol C K x) : r * K ≤ s := by
  obtain ⟨σ, _⟩ := (rank_eq_card_iff_exists_submatrix_det_ne_zero (diagSysJacobian C K x)).mp
    (hx.2.trans (by simp))
  simpa using Fintype.card_le_of_injective σ σ.injective

/-- Scaling by a nonzero scalar preserves `CircleMethod.IsNonsingularDiagSol`. -/
theorem isNonsingularDiagSol_smul_iff {R : Type*} [Field R] {r s : ℕ}
    {C : Matrix (Fin r) (Fin s) ℤ} {K : ℕ} {x : Fin s → R} {lam : R} (hlam : lam ≠ 0) :
    IsNonsingularDiagSol C K (lam • x) ↔ IsNonsingularDiagSol C K x := by
  have hdet : (Matrix.diagonal (fun ik : Fin r × Fin K ↦ lam ^ ik.2.val)).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hlam
  have hrank : (diagSysJacobian C K (lam • x)).rank = (diagSysJacobian C K x).rank := by
    rw [diagSysJacobian_smul]; exact Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdet
  refine ⟨fun ⟨heval, hr⟩ ↦ ⟨funext fun ik ↦ ?_, hrank ▸ hr⟩,
    fun ⟨heval, hr⟩ ↦ ⟨funext fun ik ↦ by rw [diagSysEval_smul, heval, Pi.zero_apply, mul_zero],
      hrank.trans hr⟩⟩
  have h0 := congrFun heval ik
  simp only [diagSysEval_smul, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', hlam,
    false_and, false_or] at h0; exact h0

/-- Forward direction of homogeneity invariance for `CircleMethod.IsNonsingularDiagSol`. -/
theorem IsNonsingularDiagSol.smul {R : Type*} [Field R] {r s : ℕ} {C : Matrix (Fin r) (Fin s) ℤ}
    {K : ℕ} {x : Fin s → R} (hx : IsNonsingularDiagSol C K x) {lam : R} (hlam : lam ≠ 0) :
    IsNonsingularDiagSol C K (lam • x) :=
  (isNonsingularDiagSol_smul_iff hlam).mpr hx

/-- Any field homomorphism preserves `CircleMethod.IsNonsingularDiagSol`. -/
theorem IsNonsingularDiagSol.map {R S : Type*} [Field R] [Field S] {r s : ℕ}
    {C : Matrix (Fin r) (Fin s) ℤ} {K : ℕ} {x : Fin s → R} (hx : IsNonsingularDiagSol C K x)
    (f : R →+* S) : IsNonsingularDiagSol C K (fun j ↦ f (x j)) := by
  have hcard : Fintype.card (Fin r × Fin K) = r * K := by simp
  refine ⟨funext fun ik ↦ by rw [diagSysEval_map, hx.1, Pi.zero_apply, map_zero, Pi.zero_apply], ?_⟩
  obtain ⟨σ, hdet⟩ := (rank_eq_card_iff_exists_submatrix_det_ne_zero
    (diagSysJacobian C K x)).mp (hx.2.trans hcard.symm)
  rw [← hcard, rank_eq_card_iff_exists_submatrix_det_ne_zero]; refine ⟨σ, ?_⟩
  have hsub : (diagSysJacobian C K (fun j ↦ f (x j))).submatrix id σ =
      f.mapMatrix ((diagSysJacobian C K x).submatrix id σ) := by
    ext ik₁ ik₂; simp [diagSysJacobian_map]
  rw [hsub, ← RingHom.map_det]; exact (map_ne_zero f).mpr hdet

/-- A nonsingular integer solution transfers to every characteristic-zero field. -/
theorem isNonsingularDiagSol_of_int {F : Type*} [Field F] [CharZero F] {r s : ℕ}
    {C : Matrix (Fin r) (Fin s) ℤ} {K : ℕ} {x : Fin s → ℤ} (hsol : diagSysEval C K x = 0)
    (hrank : (diagSysJacobian (R := ℚ) C K (fun j ↦ (x j : ℚ))).rank = r * K) :
    IsNonsingularDiagSol (R := F) C K (fun j ↦ (x j : F)) := by
  have hrat : IsNonsingularDiagSol (R := ℚ) C K (fun j ↦ (x j : ℚ)) :=
    ⟨funext fun ik ↦ by
      rw [show (fun j ↦ (x j : ℚ)) = fun j ↦ Int.castRingHom ℚ (x j) from rfl,
        diagSysEval_map, hsol, Pi.zero_apply, map_zero, Pi.zero_apply], hrank⟩
  simpa using hrat.map (Rat.castHom F)

/-- A nonsingular integer solution yields both a nonsingular real solution and a nonsingular
$\mathbb{Q}_p$-solution for every prime $p$. -/
theorem isNonsingularDiagSol_real_and_padic_of_int {r s : ℕ} {C : Matrix (Fin r) (Fin s) ℤ} {K : ℕ}
    {x : Fin s → ℤ} (hsol : diagSysEval C K x = 0)
    (hrank : (diagSysJacobian (R := ℚ) C K (fun j ↦ (x j : ℚ))).rank = r * K) :
    IsNonsingularDiagSol (R := ℝ) C K (fun j ↦ (x j : ℝ)) ∧
      ∀ (p : ℕ) [Fact p.Prime], IsNonsingularDiagSol (R := ℚ_[p]) C K (fun j ↦ (x j : ℚ_[p])) :=
  ⟨isNonsingularDiagSol_of_int hsol hrank, fun _ _ ↦ isNonsingularDiagSol_of_int hsol hrank⟩

/-! ### Modular exponential sums, solution counts, and singular series terms -/

/-- Complete modular exponential sum $S_K(q, a; C)$ for the simultaneous diagonal system. -/
noncomputable def diagModSum {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K q : ℕ)
    (a : Fin r × Fin K → ℤ) : ℂ :=
  ∏ j : Fin s, ∑ u ∈ Finset.range q,
    stdExp ((∑ ik : Fin r × Fin K, (a ik : ℝ) * (C ik.1 j : ℝ) * (u : ℝ) ^ (ik.2.val + 1)) /
      (q : ℝ))

theorem diagModSum_def {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K q : ℕ) (a : Fin r × Fin K → ℤ) :
    diagModSum C K q a = ∏ j : Fin s, ∑ u ∈ Finset.range q,
      stdExp ((∑ ik : Fin r × Fin K, (a ik : ℝ) * (C ik.1 j : ℝ) * (u : ℝ) ^ (ik.2.val + 1)) /
        (q : ℝ)) := by rfl

/-- Primitive residue matrices $a \in \{1, \dots, q\}^{r \times K}$ with $\gcd(q, a) = 1$. -/
def primMatFinset (r K q : ℕ) : Finset (Fin r × Fin K → ℕ) :=
  (Fintype.piFinset fun _ : Fin r × Fin K ↦ Finset.Icc 1 q).filter fun a ↦
    Finset.univ.fold Nat.gcd q a = 1

theorem primMatFinset_def (r K q : ℕ) :
    primMatFinset r K q = (Fintype.piFinset fun _ : Fin r × Fin K ↦ Finset.Icc 1 q).filter fun a ↦
      Finset.univ.fold Nat.gcd q a = 1 := by rfl

/-- The $q$-th singular series term
$A_K(q; C) = q^{-s} \sum_{a \in \mathcal{A}^*(q)} S_K(q, a; C)$. -/
noncomputable def diagSingSeriesTerm {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K q : ℕ) : ℂ :=
  ((q : ℂ) ^ s)⁻¹ * ∑ a ∈ primMatFinset r K q, diagModSum C K q (fun ik ↦ (a ik : ℤ))

theorem diagSingSeriesTerm_def {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K q : ℕ) :
    diagSingSeriesTerm C K q = ((q : ℂ) ^ s)⁻¹ *
      ∑ a ∈ primMatFinset r K q, diagModSum C K q (fun ik ↦ (a ik : ℤ)) := by rfl

/-- Number of modular solutions $M_C(q)$ to $\sum_j C_{i,j} x_j^{k+1} \equiv 0 \pmod{q}$. -/
def modSolCount {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K q : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin s ↦ Finset.range q).filter fun x ↦
    ∀ ik : Fin r × Fin K, (q : ℤ) ∣ diagSysEval C K (fun j ↦ (x j : ℤ)) ik).card

theorem modSolCount_def {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K q : ℕ) :
    modSolCount C K q = ((Fintype.piFinset fun _ : Fin s ↦ Finset.range q).filter fun x ↦
      ∀ ik : Fin r × Fin K, (q : ℤ) ∣ diagSysEval C K (fun j ↦ (x j : ℤ)) ik).card := by rfl

private lemma fold_gcd_eq_gcd_finset_gcd {ι : Type*} (s : Finset ι) (q : ℕ) (a : ι → ℕ) :
    s.fold Nat.gcd q a = Nat.gcd q (s.gcd a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.fold_insert hi, Finset.gcd_insert, ih]
    change Nat.gcd (a i) (Nat.gcd q (t.gcd a)) = Nat.gcd q (Nat.gcd (a i) (t.gcd a))
    rw [← Nat.gcd_assoc, Nat.gcd_comm (a i) q, Nat.gcd_assoc]

private lemma fold_gcd_mul_left {ι : Type*} (s : Finset ι) (d q : ℕ) (a : ι → ℕ) :
    s.fold Nat.gcd (d * q) (fun i ↦ d * a i) = d * s.fold Nat.gcd q a := by
  rw [fold_gcd_eq_gcd_finset_gcd, fold_gcd_eq_gcd_finset_gcd, Finset.gcd_mul_left, normalize_eq,
    Nat.gcd_mul_left]

private lemma prod_stdExp {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, stdExp (f i) = stdExp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, stdExp_add]

private lemma sum_Icc_stdExp_div {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    ∑ c ∈ Finset.Icc 1 q, stdExp (((c : ℝ) * (m : ℝ)) / (q : ℝ)) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hpow : ∀ c : ℕ, stdExp (((c : ℝ) * (m : ℝ)) / (q : ℝ)) = stdExp ((m : ℝ) / q) ^ c :=
    fun c ↦ by rw [show ((c : ℝ) * (m : ℝ)) / (q : ℝ) = (c : ℕ) * ((m : ℝ) / q) by ring,
      stdExp_nat_mul]
  simp_rw [hpow]
  by_cases hdvd : (q : ℤ) ∣ m
  · obtain ⟨t, hm⟩ := hdvd
    have h1 : stdExp ((m : ℝ) / (q : ℝ)) = 1 := by
      rw [show (m : ℝ) / (q : ℝ) = (t : ℝ) by rw [hm]; push_cast; field_simp, stdExp_intCast]
    rw [ite_eq_left ⟨t, hm⟩]; simp [h1]
  · rw [ite_eq_right hdvd]
    set ζ : ℂ := stdExp ((m : ℝ) / q)
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rw [show ζ = stdExp ((m : ℝ) / q) from rfl, stdExp_def, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hR : (m : ℝ) / (q : ℝ) = (k : ℝ) := by
        exact_mod_cast (mul_left_cancel₀ hI (by rw [hk, mul_comm]) :
          (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ))
      exact hdvd ⟨k, by
        exact_mod_cast (show (m : ℝ) = (q : ℝ) * (k : ℝ) by rw [← hR]; field_simp)⟩
    have hζq : ζ ^ q = 1 := by
      rw [← stdExp_nat_mul, show (q : ℝ) * ((m : ℝ) / q) = (m : ℝ) by field_simp, stdExp_intCast]
    have hsum : ∑ c ∈ Finset.Icc 1 q, ζ ^ c = ζ * ∑ c ∈ Finset.range q, ζ ^ c := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun c _ ↦ c - 1)
        (fun c hc ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hc; omega))
        (fun c₁ hc₁ c₂ hc₂ h ↦ by rw [Finset.mem_Icc] at hc₁ hc₂; omega)
        (fun c hc ↦ ⟨c + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hc; omega⟩,
          by simp⟩)
        (fun c hc ↦ by
          rw [Finset.mem_Icc] at hc; obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
          simp [pow_succ'])
    rw [hsum, geom_sum_eq hζ_ne, hζq, sub_self, zero_div, mul_zero]

private lemma sum_full_diagModSum {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ)
    {q : ℕ} (hq : 1 ≤ q) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin r × Fin K ↦ Finset.Icc 1 q),
        diagModSum C K q (fun ik ↦ (a ik : ℤ)) =
      (q : ℂ) ^ (r * K) * (modSolCount C K q : ℂ) := by
  have hexpand : ∀ a : Fin r × Fin K → ℕ, diagModSum C K q (fun ik ↦ (a ik : ℤ)) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range q), ∏ ik : Fin r × Fin K,
        stdExp (((a ik : ℝ) * ((diagSysEval C K (fun j ↦ (x j : ℤ)) ik : ℤ) : ℝ)) / (q : ℝ)) :=
    fun a ↦ by
      rw [diagModSum_def, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [prod_stdExp, prod_stdExp, ← Finset.sum_div, ← Finset.sum_div]; congr 2
      simp only [diagSysEval_apply]; push_cast; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinner : ∀ x : Fin s → ℕ,
      ∑ a ∈ Fintype.piFinset (fun _ : Fin r × Fin K ↦ Finset.Icc 1 q), ∏ ik : Fin r × Fin K,
          stdExp (((a ik : ℝ) * ((diagSysEval C K (fun j ↦ (x j : ℤ)) ik : ℤ) : ℝ)) / (q : ℝ)) =
        if ∀ ik : Fin r × Fin K, (q : ℤ) ∣ diagSysEval C K (fun j ↦ (x j : ℤ)) ik then
          (q : ℂ) ^ (r * K) else 0 := fun x ↦ by
    rw [Finset.sum_prod_piFinset (Finset.Icc 1 q) fun (ik : Fin r × Fin K) (c : ℕ) ↦
      stdExp (((c : ℝ) * ((diagSysEval C K (fun j ↦ (x j : ℤ)) ik : ℤ) : ℝ)) / (q : ℝ))]
    rw [Finset.prod_congr rfl fun ik _ ↦ sum_Icc_stdExp_div hq _]
    by_cases h : ∀ ik : Fin r × Fin K, (q : ℤ) ∣ diagSysEval C K (fun j ↦ (x j : ℤ)) ik
    · rw [ite_eq_left h, Finset.prod_congr rfl fun ik _ ↦ ite_eq_left (h ik)]
      simp [Finset.prod_const, Fintype.card_prod]
    · rw [ite_eq_right h]; push Not at h; obtain ⟨ik, hik⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ ik) (ite_eq_right hik)
  simp_rw [hexpand]; rw [Finset.sum_comm]; simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
    modSolCount_def]

private lemma diagModSum_mul_scale {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ)
    {g d : ℕ} (hg : 1 ≤ g) (hd : 1 ≤ d) (b : Fin r × Fin K → ℕ) :
    diagModSum C K (g * d) (fun ik ↦ ((g * b ik : ℕ) : ℤ)) =
      (g : ℂ) ^ s * diagModSum C K d (fun ik ↦ (b ik : ℤ)) := by
  have hg0 : (g : ℝ) ≠ 0 := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  simp only [diagModSum_def]
  rw [show (g : ℂ) ^ s = ∏ _j : Fin s, (g : ℂ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let f : ℕ → ℂ := fun u ↦ stdExp ((∑ ik : Fin r × Fin K,
    ((b ik : ℤ) : ℝ) * (C ik.1 j : ℝ) * (u : ℝ) ^ (ik.2.val + 1)) / (d : ℝ))
  have hterm : ∀ u : ℕ, stdExp ((∑ ik : Fin r × Fin K,
      (((g * b ik : ℕ) : ℤ) : ℝ) * (C ik.1 j : ℝ) * (u : ℝ) ^ (ik.2.val + 1)) /
      ((g * d : ℕ) : ℝ)) = f (u % d) := fun u ↦ by
    have hcancel : (∑ ik : Fin r × Fin K,
        (((g * b ik : ℕ) : ℤ) : ℝ) * (C ik.1 j : ℝ) * (u : ℝ) ^ (ik.2.val + 1)) /
        ((g * d : ℕ) : ℝ) = (∑ ik : Fin r × Fin K,
          ((b ik : ℤ) : ℝ) * (C ik.1 j : ℝ) * (u : ℝ) ^ (ik.2.val + 1)) / (d : ℝ) := by
      push_cast; rw [show (∑ ik : Fin r × Fin K,
            (g : ℝ) * (b ik : ℝ) * (C ik.1 j : ℝ) * (u : ℝ) ^ (ik.2.val + 1)) =
          (g : ℝ) * ∑ ik : Fin r × Fin K,
            (b ik : ℝ) * (C ik.1 j : ℝ) * (u : ℝ) ^ (ik.2.val + 1) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        mul_div_mul_left _ _ hg0]
    rw [hcancel]
    have hsub_dvd : (d : ℤ) ∣ (u : ℤ) - ((u % d : ℕ) : ℤ) := ⟨(u / d : ℕ), by
      have : (d : ℤ) * ((u / d : ℕ) : ℤ) + ((u % d : ℕ) : ℤ) = (u : ℤ) := by
        exact_mod_cast Nat.div_add_mod u d
      linarith⟩
    obtain ⟨m, hm⟩ : (d : ℤ) ∣ ∑ ik : Fin r × Fin K, (b ik : ℤ) * C ik.1 j *
        ((u : ℤ) ^ (ik.2.val + 1) - ((u % d : ℕ) : ℤ) ^ (ik.2.val + 1)) :=
      Finset.dvd_sum fun _ _ ↦
        dvd_mul_of_dvd_right (dvd_trans hsub_dvd (sub_dvd_pow_sub_pow _ _ _)) _
    have hmR : (∑ ik : Fin r × Fin K, ((b ik : ℤ) : ℝ) * (C ik.1 j : ℝ) *
        ((u : ℝ) ^ (ik.2.val + 1) - ((u % d : ℕ) : ℝ) ^ (ik.2.val + 1))) = (d : ℝ) * (m : ℝ) := by
      exact_mod_cast hm
    have hshift : (∑ ik : Fin r × Fin K,
          ((b ik : ℤ) : ℝ) * (C ik.1 j : ℝ) * (u : ℝ) ^ (ik.2.val + 1)) / (d : ℝ) =
        (∑ ik : Fin r × Fin K,
          ((b ik : ℤ) : ℝ) * (C ik.1 j : ℝ) * ((u % d : ℕ) : ℝ) ^ (ik.2.val + 1)) / (d : ℝ) +
        (m : ℝ) := by
      have hdiff : (∑ ik : Fin r × Fin K,
            ((b ik : ℤ) : ℝ) * (C ik.1 j : ℝ) * (u : ℝ) ^ (ik.2.val + 1)) -
          (∑ ik : Fin r × Fin K, ((b ik : ℤ) : ℝ) * (C ik.1 j : ℝ) *
            ((u % d : ℕ) : ℝ) ^ (ik.2.val + 1)) = (d : ℝ) * (m : ℝ) := by
        rw [← Finset.sum_sub_distrib, ← hmR]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      field_simp [hd0]; linarith
    rw [hshift, stdExp_add_intCast]
  simp_rw [hterm]
  change ∑ u ∈ Finset.range (g * d), f (u % d) = (g : ℂ) * ∑ u ∈ Finset.range d, f u
  rw [show (g : ℂ) * ∑ u ∈ Finset.range d, f u =
      ∑ _q ∈ Finset.range g, ∑ u ∈ Finset.range d, f u by simp, ← Finset.sum_product']
  refine Finset.sum_bij (fun u _ ↦ (u / d, u % d))
    (fun u hu ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.div_lt_of_lt_mul (by rw [Finset.mem_range] at hu; linarith)),
      Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩)
    (fun u₁ _ u₂ _ h ↦ by
      have h1 : u₁ / d = u₂ / d := congrArg Prod.fst h
      have h2 : u₁ % d = u₂ % d := congrArg Prod.snd h
      rw [← Nat.div_add_mod u₁ d, h1, h2, Nat.div_add_mod])
    (fun qr hqr ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hqr
      refine ⟨qr.1 * d + qr.2, Finset.mem_range.mpr (by nlinarith), Prod.ext ?_ ?_⟩
      · rw [mul_comm, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt hqr.2, add_zero]
      · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hqr.2])
    (fun _ _ ↦ rfl)

/-- Normalization $A_K(1; C) = 1$ of the singular series at modulus $q = 1$. -/
theorem diagSingSeriesTerm_one {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ) :
    diagSingSeriesTerm C K 1 = 1 := by
  have hprim : primMatFinset r K 1 = {fun _ ↦ 1} := by
    ext a; simp only [primMatFinset_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      Finset.mem_singleton]
    refine ⟨fun ⟨ha, _⟩ ↦ funext fun ik ↦ le_antisymm (ha ik).2 (ha ik).1, ?_⟩
    rintro rfl
    exact ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, by rw [fold_gcd_eq_gcd_finset_gcd, Nat.gcd_one_left]⟩
  simp [diagSingSeriesTerm_def, hprim, diagModSum_def]

/-- Divisor-sum orthogonality identity: for every $q \ge 1$, the sum of $A_K(d; C)$ over all
divisors $d \mid q$ equals $q^{rK - s} M_C(q)$. -/
theorem sum_diagSingSeriesTerm_divisors {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ)
    {q : ℕ} (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, diagSingSeriesTerm C K d =
      (q : ℂ) ^ ((r * K : ℤ) - (s : ℤ)) * (modSolCount C K q : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S := Fintype.piFinset fun _ : Fin r × Fin K ↦ Finset.Icc 1 q
  have hpart : ∑ a ∈ S, diagModSum C K q (fun ik ↦ (a ik : ℤ)) =
      ∑ g ∈ q.divisors, ∑ a ∈ S.filter (fun a ↦ Finset.univ.fold Nat.gcd q a = g),
        diagModSum C K q (fun ik ↦ (a ik : ℤ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a ↦ Finset.univ.fold Nat.gcd q a)]
    exact fun a _ ↦ Nat.mem_divisors.mpr
      ⟨by rw [fold_gcd_eq_gcd_finset_gcd]; exact Nat.gcd_dvd_left _ _, by omega⟩
  have hdvd_of_fold : ∀ {g : ℕ} {a : Fin r × Fin K → ℕ},
      Finset.univ.fold Nat.gcd q a = g → ∀ ik, g ∣ a ik := fun {g a} h ik ↦ by
    have h1 : g ∣ Finset.univ.fold Nat.gcd q a := h ▸ dvd_rfl
    rw [fold_gcd_eq_gcd_finset_gcd] at h1
    exact dvd_trans h1 (dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd (Finset.mem_univ ik)))
  have hfiber : ∀ g ∈ q.divisors,
      ∑ a ∈ S.filter (fun a ↦ Finset.univ.fold Nat.gcd q a = g),
          diagModSum C K q (fun ik ↦ (a ik : ℤ)) =
        (g : ℂ) ^ s * ∑ b ∈ primMatFinset r K (q / g),
          diagModSum C K (q / g) (fun ik ↦ (b ik : ℤ)) := fun g hg ↦ by
    rw [Nat.mem_divisors] at hg
    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg.1 (by omega)
    have hd_pos : 1 ≤ q / g := Nat.div_pos (Nat.le_of_dvd (by omega) hg.1) hg_pos
    have hgd : g * (q / g) = q := Nat.mul_div_cancel' hg.1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ ik ↦ a ik / g)
      (fun a ha ↦ by
        rw [Finset.mem_filter] at ha
        rw [primMatFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
        have ha_dvd := hdvd_of_fold ha.2
        refine ⟨fun ik ↦ ?_, ?_⟩
        · have hmem := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp ha.1) ik)
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (ha_dvd ik)) hg_pos,
            Nat.div_le_div_right hmem.2⟩
        have hfold := ha.2
        nth_rw 1 [← hgd, show a = fun ik ↦ g * (a ik / g) from
          funext fun ik ↦ (Nat.mul_div_cancel' (ha_dvd ik)).symm] at hfold
        rw [fold_gcd_mul_left] at hfold
        exact mul_left_cancel₀ (by omega : g ≠ 0) (by simpa using hfold))
      (fun a₁ ha₁ a₂ ha₂ h ↦ funext fun ik ↦ by
        have hd₁ := hdvd_of_fold (Finset.mem_filter.mp ha₁).2
        have hd₂ := hdvd_of_fold (Finset.mem_filter.mp ha₂).2
        rw [← Nat.mul_div_cancel' (hd₁ ik), congrFun h ik, Nat.mul_div_cancel' (hd₂ ik)])
      (fun b hb ↦ by
        rw [primMatFinset_def, Finset.mem_filter, Fintype.mem_piFinset] at hb
        refine ⟨fun ik ↦ g * b ik, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun ik ↦
          Finset.mem_Icc.mpr ⟨Nat.mul_pos hg_pos (Finset.mem_Icc.mp (hb.1 ik)).1,
            (Nat.mul_le_mul_left g (Finset.mem_Icc.mp (hb.1 ik)).2).trans_eq hgd⟩,
          by nth_rw 1 [← hgd]; rw [fold_gcd_mul_left, hb.2, mul_one]⟩,
          funext fun ik ↦ Nat.mul_div_cancel_left _ hg_pos⟩)
      (fun a ha ↦ by
        have ha_dvd := hdvd_of_fold (Finset.mem_filter.mp ha).2
        rw [show (fun ik ↦ (a ik : ℤ)) = fun ik ↦ ((g * (a ik / g) : ℕ) : ℤ) from
          funext fun ik ↦ by rw [Nat.mul_div_cancel' (ha_dvd ik)]]
        nth_rw 1 [← hgd]; exact diagModSum_mul_scale C K hg_pos hd_pos (fun ik ↦ a ik / g))
  have hsum_div : ∑ d ∈ q.divisors, diagSingSeriesTerm C K d =
      ((q : ℂ) ^ s)⁻¹ * ∑ a ∈ S, diagModSum C K q (fun ik ↦ (a ik : ℤ)) := by
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_bij (fun d _ ↦ q / d)
      (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩)
      (fun d₁ hd₁ d₂ hd₂ h ↦ by
        have hd₁' := (Nat.mem_divisors.mp hd₁).1; have hd₂' := (Nat.mem_divisors.mp hd₂).1
        have hpos := Nat.div_pos (Nat.le_of_dvd (by omega) hd₁')
          (Nat.pos_of_dvd_of_pos hd₁' (by omega))
        exact mul_right_cancel₀ (by omega : q / d₁ ≠ 0)
          (by rw [Nat.mul_div_cancel' hd₁', h, Nat.mul_div_cancel' hd₂']))
      (fun g hg ↦ ⟨q / g,
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hg).1, by omega⟩,
        Nat.div_div_self (Nat.mem_divisors.mp hg).1 (by omega)⟩)
      (fun d hd ↦ by
        have hd_dvd := (Nat.mem_divisors.mp hd).1
        rw [hfiber (q / d) (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, by omega⟩),
          Nat.div_div_self hd_dvd (by omega), diagSingSeriesTerm_def]
        have hq_eq : (q : ℂ) = ((q / d : ℕ) : ℂ) * (d : ℂ) := by
          exact_mod_cast (Nat.div_mul_cancel hd_dvd).symm
        have hqd0 : ((q / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
          have := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd)
            (Nat.pos_of_dvd_of_pos hd_dvd (by omega)); omega)
        rw [hq_eq, mul_pow, mul_inv, ← mul_assoc, mul_right_comm _ ((d : ℂ) ^ s)⁻¹,
          inv_mul_cancel₀ (pow_ne_zero s hqd0), one_mul])
  rw [hsum_div, sum_full_diagModSum C K hq, ← mul_assoc, zpow_sub₀ hq0, div_eq_inv_mul]; norm_cast

/-- Prime-power orthogonality identity: for every prime $p$ and $H \in \mathbb{N}$,
$\sum_{h = 0}^H A_K(p^h; C) = (p^H)^{rK - s} M_C(p^H)$. -/
theorem sum_diagSingSeriesTerm_prime_pow {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ)
    {p : ℕ} (hp : p.Prime) (H : ℕ) :
    ∑ h ∈ Finset.range (H + 1), diagSingSeriesTerm C K (p ^ h) =
      ((p ^ H : ℕ) : ℂ) ^ ((r * K : ℤ) - (s : ℤ)) * (modSolCount C K (p ^ H) : ℂ) := by
  rw [← sum_diagSingSeriesTerm_divisors C K (Nat.one_le_pow H p hp.pos),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma modSolCount_eq_card_zmod {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K q : ℕ)
    [NeZero q] :
    modSolCount C K q = Fintype.card {x : Fin s → ZMod q // diagSysEval C K x = 0} := by
  classical
  rw [modSolCount_def, Fintype.card_subtype]
  refine Finset.card_bij (fun x _ j ↦ (x j : ZMod q))
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun ik ↦ by
      have hmap := diagSysEval_map C K (Int.castRingHom (ZMod q)) (fun j ↦ (x j : ℤ)) ik
      simp only [Int.coe_castRingHom, Int.cast_natCast] at hmap
      rw [hmap, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (Finset.mem_filter.mp hx).2 ik⟩)
    (fun x₁ hx₁ x₂ hx₂ h ↦ funext fun j ↦ by
      have h1 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₁).1) j)
      have h2 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₂).1) j)
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using
        congrArg ZMod.val (congrFun h j))
    (fun z hz ↦ ⟨fun j ↦ (z j).val,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (ZMod.val_lt _),
        fun ik ↦ by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hmap := diagSysEval_map C K (Int.castRingHom (ZMod q)) (fun j ↦ ((z j).val : ℤ)) ik
          simp only [Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val] at hmap
          rw [← hmap, (Finset.mem_filter.mp hz).2, Pi.zero_apply]⟩,
      funext fun j ↦ ZMod.natCast_zmod_val (z j)⟩)

private lemma modSolCount_mul_of_coprime {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ)
    {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    modSolCount C K (q₁ * q₂) = modSolCount C K q₁ * modSolCount C K q₂ := by
  classical
  have : NeZero q₁ := ⟨by omega⟩; have : NeZero q₂ := ⟨by omega⟩
  have : NeZero (q₁ * q₂) := ⟨by positivity⟩
  rw [modSolCount_eq_card_zmod, modSolCount_eq_card_zmod, modSolCount_eq_card_zmod,
    ← Fintype.card_prod]
  let e : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  let f₁ : ZMod (q₁ * q₂) →+* ZMod q₁ := (RingHom.fst _ _).comp e.toRingHom
  let f₂ : ZMod (q₁ * q₂) →+* ZMod q₂ := (RingHom.snd _ _).comp e.toRingHom
  refine Fintype.card_congr
    { toFun := fun x ↦
        (⟨fun j ↦ f₁ (x.1 j), funext fun ik ↦ by
            rw [diagSysEval_map, x.2, Pi.zero_apply, map_zero, Pi.zero_apply]⟩,
         ⟨fun j ↦ f₂ (x.1 j), funext fun ik ↦ by
            rw [diagSysEval_map, x.2, Pi.zero_apply, map_zero, Pi.zero_apply]⟩)
      invFun := fun p ↦
        ⟨fun j ↦ e.symm (p.1.1 j, p.2.1 j), funext fun ik ↦ by
          apply e.injective; rw [Pi.zero_apply, map_zero]; ext
          · change f₁ (diagSysEval C K (fun j ↦ e.symm (p.1.1 j, p.2.1 j)) ik) = 0
            rw [← diagSysEval_map]; simpa [f₁] using congrFun p.1.2 ik
          · change f₂ (diagSysEval C K (fun j ↦ e.symm (p.1.1 j, p.2.1 j)) ik) = 0
            rw [← diagSysEval_map]; simpa [f₂] using congrFun p.2.2 ik⟩
      left_inv := fun x ↦ Subtype.ext (funext fun j ↦ by simp [f₁, f₂])
      right_inv := fun p ↦ Prod.ext (Subtype.ext (funext fun j ↦ by simp [f₁]))
        (Subtype.ext (funext fun j ↦ by simp [f₂])) }

/-- Multiplicativity of `CircleMethod.diagSingSeriesTerm` on coprime positive moduli. -/
theorem diagSingSeriesTerm_mul_of_coprime {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ)
    {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    diagSingSeriesTerm C K (q₁ * q₂) = diagSingSeriesTerm C K q₁ * diagSingSeriesTerm C K q₂ := by
  suffices h : ∀ n a b : ℕ, a * b = n → Nat.Coprime a b → 1 ≤ a → 1 ≤ b →
      diagSingSeriesTerm C K (a * b) = diagSingSeriesTerm C K a * diagSingSeriesTerm C K b from
    h (q₁ * q₂) q₁ q₂ rfl hcop hq₁ hq₂
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hmul hcop ha hb
    have hG : ∑ d ∈ (a * b).divisors, diagSingSeriesTerm C K d =
        ∑ p ∈ a.divisors ×ˢ b.divisors,
          diagSingSeriesTerm C K p.1 * diagSingSeriesTerm C K p.2 := by
      rw [Finset.sum_product, ← Finset.sum_mul_sum,
        sum_diagSingSeriesTerm_divisors C K (Nat.mul_pos ha hb),
        sum_diagSingSeriesTerm_divisors C K ha, sum_diagSingSeriesTerm_divisors C K hb,
        modSolCount_mul_of_coprime C K hcop ha hb]
      push_cast; rw [mul_zpow]; ring
    have hbij : ∑ d ∈ (a * b).divisors, diagSingSeriesTerm C K d =
        ∑ p ∈ a.divisors ×ˢ b.divisors, diagSingSeriesTerm C K (p.1 * p.2) := by
      refine (Finset.sum_bij (fun p _ ↦ p.1 * p.2)
        (fun p hp ↦ by
          rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
          exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hp.1.1 hp.2.1, by positivity⟩)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp₁ hp₂
          have h1 : p₁.1 ∣ p₂.1 :=
            (hcop.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1).dvd_of_dvd_mul_right
              (h ▸ dvd_mul_right p₁.1 p₁.2)
          have h2 : p₂.1 ∣ p₁.1 :=
            (hcop.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1).dvd_of_dvd_mul_right
              (h.symm ▸ dvd_mul_right p₂.1 p₂.2)
          have hf := Nat.dvd_antisymm h1 h2
          have hpos := Nat.pos_of_dvd_of_pos hp₁.1.1 (by omega)
          exact Prod.ext hf (mul_left_cancel₀ (by omega : p₁.1 ≠ 0) (by simpa [hf] using h)))
        (fun d hd ↦ by
          rw [Nat.mem_divisors] at hd
          refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩,
              Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩, ?_⟩
          have hg1 := (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right
            (Nat.gcd_dvd_right d b)
          refine Nat.dvd_antisymm
            (hg1.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)) ?_
          rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
          exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_right d d) (dvd_mul_left d a))
            (Nat.dvd_gcd (dvd_mul_right d b) hd.1))
        (fun _ _ ↦ rfl)).symm
    rw [hbij] at hG
    have hmem : (a, b) ∈ a.divisors ×ˢ b.divisors :=
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩,
        Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩⟩
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hG
    have herase : ∑ p ∈ (a.divisors ×ˢ b.divisors).erase (a, b),
          diagSingSeriesTerm C K (p.1 * p.2) =
        ∑ p ∈ (a.divisors ×ˢ b.divisors).erase (a, b),
          diagSingSeriesTerm C K p.1 * diagSingSeriesTerm C K p.2 :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [Finset.mem_erase, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
        have hp₁_le := Nat.le_of_dvd (by omega) hp.2.1.1
        have hp₂_le := Nat.le_of_dvd (by omega) hp.2.2.1
        have hp₁_pos := Nat.pos_of_dvd_of_pos hp.2.1.1 (by omega)
        have hp₂_pos := Nat.pos_of_dvd_of_pos hp.2.2.1 (by omega)
        have hlt : p.1 * p.2 < n := by
          rw [← hmul]
          rcases eq_or_lt_of_le hp₁_le with h1 | h1
          · rcases eq_or_lt_of_le hp₂_le with h2 | h2
            · exact absurd (Prod.ext h1 h2) hp.1
            · rw [h1]; exact Nat.mul_lt_mul_of_pos_left h2 (by omega)
          · exact (Nat.mul_lt_mul_of_pos_right h1 hp₂_pos).trans_le (Nat.mul_le_mul_left a hp₂_le)
        exact ih (p.1 * p.2) hlt p.1 p.2 rfl
          (hcop.coprime_dvd_left hp.2.1.1 |>.coprime_dvd_right hp.2.2.1) hp₁_pos hp₂_pos
    rw [herase] at hG; exact add_right_cancel hG

/-! ### Multivariate $p$-adic Hensel–Newton lifting and singular series positivity -/

private lemma pow_add_taylor {R : Type*} [CommRing R] (a h : R) (k : ℕ) :
    ∃ r : R, (a + h) ^ (k + 1) = a ^ (k + 1) + ((k + 1 : ℕ) : R) * a ^ k * h + h ^ 2 * r := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨((k + 1 : ℕ) : R) * a ^ k + (a + h) * r, by rw [pow_succ', hr]; push_cast; ring⟩

private lemma hensel_lift_step {r s : ℕ} {C : Matrix (Fin r) (Fin s) ℤ} {K : ℕ}
    {p : ℕ} [Fact p.Prime] {y : Fin s → ℤ_[p]} {σ : Fin r × Fin K ↪ Fin s} {t n : ℕ}
    (ht : ∃ u : ℤ_[p]ˣ,
      ((diagSysJacobian C K y).submatrix id σ).det = (u : ℤ_[p]) * (p : ℤ_[p]) ^ t)
    (hn : 2 * t + 1 ≤ n) {z : Fin s → ℤ_[p]}
    (hsol : ∀ ik, (p : ℤ_[p]) ^ n ∣ diagSysEval C K z ik)
    (hclose : ∀ j, (p : ℤ_[p]) ^ (t + 1) ∣ z j - y j) :
    ∃ z' : Fin s → ℤ_[p],
      (∀ ik, (p : ℤ_[p]) ^ (n + 1) ∣ diagSysEval C K z' ik) ∧
      (∀ j, (p : ℤ_[p]) ^ (t + 1) ∣ z' j - y j) ∧
      (∀ j, j ∉ Set.range σ → z' j = z j) := by
  classical
  obtain ⟨u, hu⟩ := ht
  let J : Matrix (Fin r × Fin K) (Fin r × Fin K) ℤ_[p] := (diagSysJacobian C K z).submatrix id σ
  obtain ⟨c, hc⟩ :
      (p : ℤ_[p]) ^ (t + 1) ∣ J.det - ((diagSysJacobian C K y).submatrix id σ).det := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      RingHom.map_det, RingHom.map_det, sub_eq_zero]
    congr 1; ext ik₁ ik₂
    have hzy : PadicInt.toZModPow (t + 1) (z (σ ik₂)) = PadicInt.toZModPow (t + 1) (y (σ ik₂)) := by
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        Ideal.mem_span_singleton]; exact hclose (σ ik₂)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, J, Matrix.submatrix_apply, id_eq,
      diagSysJacobian_apply, map_mul, map_natCast, map_intCast, map_pow, hzy]
  have hJdet : J.det = ((u : ℤ_[p]) + (p : ℤ_[p]) * c) * (p : ℤ_[p]) ^ t := by
    rw [eq_add_of_sub_eq' hc, hu, pow_succ]; ring
  let u' : ℤ_[p] := (u : ℤ_[p]) + (p : ℤ_[p]) * c
  have hu'_norm : ‖u'‖ = 1 := by
    have hpc : ‖(p : ℤ_[p]) * c‖ < 1 := by
      rw [norm_mul, PadicInt.norm_p]
      calc (p : ℝ)⁻¹ * ‖c‖ ≤ (p : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one c) (by positivity)
        _ < 1 := by
          rw [mul_one]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    rw [PadicInt.norm_add_eq_max_of_ne (by rw [PadicInt.norm_units]; exact ne_of_gt hpc),
      PadicInt.norm_units]; exact max_eq_left hpc.le
  let w : ℤ_[p] := u'.inv
  have hwJ : w * J.det = (p : ℤ_[p]) ^ t := by
    rw [hJdet, ← mul_assoc, PadicInt.inv_mul hu'_norm, one_mul]
  let e : Fin r × Fin K → ℤ_[p] := fun ik ↦ (hsol ik).choose
  have he : ∀ ik, diagSysEval C K z ik = (p : ℤ_[p]) ^ n * e ik := fun ik ↦ (hsol ik).choose_spec
  let δ : Fin r × Fin K → ℤ_[p] := (-((p : ℤ_[p]) ^ (n - t) * w)) • (J.adjugate.mulVec e)
  let Δ : Fin s → ℤ_[p] := fun j ↦ if h : ∃ ik, σ ik = j then δ h.choose else 0
  have hΔ_sigma : ∀ ik, Δ (σ ik) = δ ik := fun ik ↦ by
    have hex : ∃ ik', σ ik' = σ ik := ⟨ik, rfl⟩
    simp only [Δ, dite_eq_left hex, σ.injective hex.choose_spec]
  have hΔ_free : ∀ j, j ∉ Set.range σ → Δ j = 0 := fun j hj ↦
    dite_eq_right (by simpa [Set.mem_range] using hj)
  have hΔ_dvd : ∀ j, (p : ℤ_[p]) ^ (n - t) ∣ Δ j := fun j ↦ by
    by_cases h : ∃ ik, σ ik = j
    · simp only [Δ, dite_eq_left h, δ, Pi.smul_apply, smul_eq_mul]
      exact ⟨-(w * J.adjugate.mulVec e h.choose), by ring⟩
    · rw [show Δ j = 0 from dite_eq_right h]; exact dvd_zero _
  refine ⟨fun j ↦ z j + Δ j, fun ik ↦ ?_, fun j ↦ ?_,
    fun j hj ↦ by dsimp only; rw [hΔ_free j hj, add_zero]⟩
  · have hJδ : J.mulVec δ = -diagSysEval C K z := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul]
      funext ik'; simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, he ik']
      have hpow : (p : ℤ_[p]) ^ (n - t) * (p : ℤ_[p]) ^ t = (p : ℤ_[p]) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc -((p : ℤ_[p]) ^ (n - t) * w) * J.det * e ik'
          = -((p : ℤ_[p]) ^ (n - t) * (w * J.det) * e ik') := by ring
        _ = -((p : ℤ_[p]) ^ n * e ik') := by rw [hwJ, hpow]
    have hlin : ∑ j : Fin s, diagSysJacobian C K z ik j * Δ j = -diagSysEval C K z ik := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image σ))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
        have h1 : ∑ ik' : Fin r × Fin K, diagSysJacobian C K z ik (σ ik') * Δ (σ ik') =
            (J.mulVec δ) ik := by
          simp only [Matrix.mulVec, dotProduct, J, Matrix.submatrix_apply, id_eq]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [hΔ_sigma]
        rw [h1, hJδ, Pi.neg_apply]
      · intro j _ hj; rw [hΔ_free j (by simpa [Finset.mem_image] using hj), mul_zero]
    have htaylor : ∀ j : Fin s, ∃ rj : ℤ_[p],
        (C ik.1 j : ℤ_[p]) * (z j + Δ j) ^ (ik.2.val + 1) =
          (C ik.1 j : ℤ_[p]) * z j ^ (ik.2.val + 1) +
          diagSysJacobian C K z ik j * Δ j + (Δ j) ^ 2 * ((C ik.1 j : ℤ_[p]) * rj) := fun j ↦ by
      obtain ⟨rj, hrj⟩ := pow_add_taylor (z j) (Δ j) ik.2.val
      exact ⟨rj, by rw [hrj, diagSysJacobian_apply]; ring⟩
    choose rj hrj using htaylor
    have heval : diagSysEval C K (fun j ↦ z j + Δ j) ik =
        ∑ j : Fin s, (Δ j) ^ 2 * ((C ik.1 j : ℤ_[p]) * rj j) := by
      simp only [diagSysEval_apply, hrj, Finset.sum_add_distrib]
      rw [← diagSysEval_apply, hlin, add_neg_cancel, zero_add]
    rw [heval]
    refine Finset.dvd_sum fun j _ ↦ dvd_trans (pow_dvd_pow _ (by omega : n + 1 ≤ 2 * (n - t))) ?_
    exact dvd_mul_of_dvd_left
      (by rw [two_mul, pow_add, sq]; exact mul_dvd_mul (hΔ_dvd j) (hΔ_dvd j)) _
  · rw [show z j + Δ j - y j = (z j - y j) + Δ j by ring]
    exact dvd_add (hclose j) (dvd_trans (pow_dvd_pow _ (by omega : t + 1 ≤ n - t)) (hΔ_dvd j))

/-- Multivariate Hensel–Newton lifting: a nonsingular $\mathbb{Q}_p$-solution to the
simultaneous diagonal system implies that for some $t \in \mathbb{N}$ and all $H \ge 2 t + 1$,
the number of solutions modulo $p^H$ is at least $p^{(H - (2 t + 1))(s - r K)}$. -/
theorem modSolCount_ge_of_isNonsingularDiagSol_padic {r s : ℕ} {C : Matrix (Fin r) (Fin s) ℤ}
    {K : ℕ} (p : ℕ) [Fact p.Prime] {x : Fin s → ℚ_[p]} (hx : IsNonsingularDiagSol C K x) :
    ∃ t : ℕ, ∀ H : ℕ, 2 * t + 1 ≤ H →
      (p : ℝ) ^ ((H - (2 * t + 1)) * (s - r * K)) ≤ (modSolCount C K (p ^ H) : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  let m : ℕ := Finset.univ.sup fun j : Fin s ↦ (-(x j).valuation).toNat
  let x' : Fin s → ℚ_[p] := ((p : ℚ_[p]) ^ m) • x
  have hx' : IsNonsingularDiagSol C K x' :=
    hx.smul (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hnorm_le : ∀ j : Fin s, ‖x' j‖ ≤ 1 := fun j ↦ by
    by_cases hj : x j = 0
    · simp [x', hj]
    · simp only [x', Pi.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_pow,
        Padic.norm_eq_zpow_neg_valuation hj]
      rw [← zpow_add₀ (by exact_mod_cast hp.ne_zero : (p : ℝ) ≠ 0)]
      have hle : (-(x j).valuation).toNat ≤ m :=
        Finset.le_sup (f := fun j : Fin s ↦ (-(x j).valuation).toNat) (Finset.mem_univ j)
      exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.one_lt.le) (by omega)
  let y : Fin s → ℤ_[p] := fun j ↦ Padic.lift (x' j) (hnorm_le j)
  have hy_sol : diagSysEval C K y = 0 := funext fun ik ↦ PadicInt.coe_inj.mp (by
    change PadicInt.Coe.ringHom (diagSysEval C K y ik) = 0
    rw [← diagSysEval_map]; simpa [y] using congrFun hx'.1 ik)
  have hcard : Fintype.card (Fin r × Fin K) = r * K := by simp
  obtain ⟨σ, hdet_q⟩ := (rank_eq_card_iff_exists_submatrix_det_ne_zero
    (diagSysJacobian C K x')).mp (hx'.2.trans hcard.symm)
  have hdet_ne : ((diagSysJacobian C K y).submatrix id σ).det ≠ 0 := fun h0 ↦ hdet_q (by
    have hmap : PadicInt.Coe.ringHom.mapMatrix ((diagSysJacobian C K y).submatrix id σ) =
        (diagSysJacobian C K x').submatrix id σ := by ext ik₁ ik₂; simp [diagSysJacobian_apply, y]
    rw [← hmap, ← RingHom.map_det, h0, map_zero])
  let t : ℕ := ((diagSysJacobian C K y).submatrix id σ).det.valuation
  have ht_spec : ∃ u : ℤ_[p]ˣ,
      ((diagSysJacobian C K y).submatrix id σ).det = (u : ℤ_[p]) * (p : ℤ_[p]) ^ t :=
    ⟨PadicInt.unitCoeff hdet_ne, PadicInt.unitCoeff_spec hdet_ne⟩
  refine ⟨t, fun H hH ↦ ?_⟩
  let Free := {j : Fin s // j ∉ Set.range σ}
  have hlift : ∀ v : Free → ℤ_[p], ∃ z : Fin s → ℤ_[p],
      (∀ ik, (p : ℤ_[p]) ^ H ∣ diagSysEval C K z ik) ∧
      (∀ j : Free, z j.1 = y j.1 + (p : ℤ_[p]) ^ (2 * t + 1) * v j) := fun v ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hH
    suffices h : ∀ k : ℕ, ∃ z : Fin s → ℤ_[p],
        (∀ ik, (p : ℤ_[p]) ^ (2 * t + 1 + k) ∣ diagSysEval C K z ik) ∧
        (∀ j, (p : ℤ_[p]) ^ (t + 1) ∣ z j - y j) ∧
        (∀ j : Free, z j.1 = y j.1 + (p : ℤ_[p]) ^ (2 * t + 1) * v j) from
      let ⟨z, hz1, _, hz3⟩ := h d; ⟨z, hz1, hz3⟩
    intro k
    induction k with
    | zero =>
      let z0 : Fin s → ℤ_[p] := fun j ↦
        if hj : j ∈ Set.range σ then y j else y j + (p : ℤ_[p]) ^ (2 * t + 1) * v ⟨j, hj⟩
      have hz0_close : ∀ j, (p : ℤ_[p]) ^ (2 * t + 1) ∣ z0 j - y j := fun j ↦ by
        by_cases hj : j ∈ Set.range σ
        · rw [show z0 j = y j from dite_eq_left hj, sub_self]; exact dvd_zero _
        · rw [show z0 j = y j + (p : ℤ_[p]) ^ (2 * t + 1) * v ⟨j, hj⟩ from dite_eq_right hj,
            add_sub_cancel_left]; exact dvd_mul_right _ _
      refine ⟨z0, fun ik ↦ ?_, fun j ↦ dvd_trans (pow_dvd_pow _ (by omega)) (hz0_close j),
        fun j ↦ dite_eq_right j.2⟩
      rw [add_zero, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      have hcongr : (fun j ↦ PadicInt.toZModPow (2 * t + 1) (z0 j)) =
          (fun j ↦ PadicInt.toZModPow (2 * t + 1) (y j)) := funext fun j ↦ by
        rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
          Ideal.mem_span_singleton]; exact hz0_close j
      rw [← diagSysEval_map, hcongr, diagSysEval_map, hy_sol, Pi.zero_apply, map_zero]
    | succ k ih =>
      obtain ⟨z, hz1, hz2, hz3⟩ := ih
      obtain ⟨z', hz'1, hz'2, hz'3⟩ := hensel_lift_step ht_spec (by omega) hz1 hz2
      exact ⟨z', by simpa [Nat.add_assoc] using hz'1, hz'2, fun j ↦ (hz'3 j.1 j.2).trans (hz3 j)⟩
  have hcard_free : Fintype.card Free = s - r * K := by
    have hrange : Fintype.card {j : Fin s // j ∈ Set.range σ} = r * K := by
      have e : (Fin r × Fin K) ≃ {j : Fin s // j ∈ Set.range σ} := Equiv.ofBijective
        (fun ik ↦ ⟨σ ik, ⟨ik, rfl⟩⟩) ⟨fun _ _ h ↦ σ.injective (congrArg Subtype.val h),
          fun ⟨_, ik, hik⟩ ↦ ⟨ik, Subtype.ext hik⟩⟩
      rw [← Fintype.card_congr e, hcard]
    have hcomp := Fintype.card_subtype_compl (fun j : Fin s ↦ j ∈ Set.range σ)
    rw [Fintype.card_fin, hrange] at hcomp; exact hcomp
  have : NeZero (p ^ H) := ⟨pow_ne_zero H hp.ne_zero⟩
  choose liftZ hliftZ_sol hliftZ_free using
    (fun v : Free → Fin (p ^ (H - (2 * t + 1))) ↦ hlift fun j ↦ ((v j : ℕ) : ℤ_[p]))
  let toSol : (Free → Fin (p ^ (H - (2 * t + 1)))) →
      {z : Fin s → ZMod (p ^ H) // diagSysEval C K z = 0} := fun v ↦
    ⟨fun j ↦ PadicInt.toZModPow H (liftZ v j), funext fun ik ↦ by
      rw [diagSysEval_map, Pi.zero_apply, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        Ideal.mem_span_singleton]; exact hliftZ_sol v ik⟩
  have hinj : Function.Injective toSol := fun v₁ v₂ h ↦ funext fun j ↦ by
    have hdvd : (p : ℤ_[p]) ^ H ∣ liftZ v₁ j.1 - liftZ v₂ j.1 := by
      have hEq : PadicInt.toZModPow H (liftZ v₁ j.1) = PadicInt.toZModPow H (liftZ v₂ j.1) :=
        congrFun (congrArg Subtype.val h) j.1
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
        hEq, sub_self]
    rw [hliftZ_free v₁ j, hliftZ_free v₂ j,
      show (y j.1 + (p : ℤ_[p]) ^ (2 * t + 1) * ((v₁ j : ℕ) : ℤ_[p])) -
          (y j.1 + (p : ℤ_[p]) ^ (2 * t + 1) * ((v₂ j : ℕ) : ℤ_[p])) =
        (p : ℤ_[p]) ^ (2 * t + 1) * ((((v₁ j : ℕ) : ℤ) - ((v₂ j : ℕ) : ℤ) : ℤ) : ℤ_[p]) by
          push_cast; ring] at hdvd
    have hdvd' : (p : ℤ_[p]) ^ (H - (2 * t + 1)) ∣
        ((((v₁ j : ℕ) : ℤ) - ((v₂ j : ℕ) : ℤ) : ℤ) : ℤ_[p]) := by
      have h1 : (p : ℤ_[p]) ^ (2 * t + 1) * (p : ℤ_[p]) ^ (H - (2 * t + 1)) ∣
          (p : ℤ_[p]) ^ (2 * t + 1) * ((((v₁ j : ℕ) : ℤ) - ((v₂ j : ℕ) : ℤ) : ℤ) : ℤ_[p]) := by
        rwa [← pow_add, Nat.add_sub_of_le hH]
      rcases h1 with ⟨q, hq⟩
      exact ⟨q, mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
        (by rw [← mul_assoc]; exact hq)⟩
    rcases (PadicInt.pow_p_dvd_int_iff _ _).mp hdvd' with ⟨k, hk⟩
    have hlt₁ := Int.ofNat_lt.mpr (v₁ j).isLt; have hlt₂ := Int.ofNat_lt.mpr (v₂ j).isLt
    have hk' : ((v₁ j : ℕ) : ℤ) - ((v₂ j : ℕ) : ℤ) = ((p ^ (H - (2 * t + 1)) : ℕ) : ℤ) * k := by
      simpa using hk
    have hk0 : k = 0 := by
      by_contra hkne; rcases lt_or_gt_of_ne hkne with hneg | hpos
      · have : ((p ^ (H - (2 * t + 1)) : ℕ) : ℤ) * k ≤ -((p ^ (H - (2 * t + 1)) : ℕ) : ℤ) := by
          nlinarith
        omega
      · have : ((p ^ (H - (2 * t + 1)) : ℕ) : ℤ) ≤ ((p ^ (H - (2 * t + 1)) : ℕ) : ℤ) * k := by
          nlinarith
        omega
    rw [hk0, mul_zero] at hk'; exact Fin.ext (by omega)
  exact_mod_cast (show p ^ ((H - (2 * t + 1)) * (s - r * K)) ≤ modSolCount C K (p ^ H) by
    rw [modSolCount_eq_card_zmod, pow_mul, ← hcard_free]
    simpa using Fintype.card_le_of_injective toSol hinj)

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    have hax0 := ha0 x (Finset.mem_insert_self x t)
    have hax1 := ha1 x (Finset.mem_insert_self x t)
    have ht_ih := ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ t, a i :=
      Finset.sum_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    calc 1 - (a x + ∑ i ∈ t, a i)
        ≤ (1 - a x) * (1 - ∑ i ∈ t, a i) := by nlinarith
      _ ≤ (1 - a x) * ∏ i ∈ t, (1 - a i) := mul_le_mul_of_nonneg_left ht_ih (by linarith)

private lemma localFactor_tail_lb {r s : ℕ} {C : Matrix (Fin r) (Fin s) ℤ} {K : ℕ}
    {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hbound : ∀ q : ℕ, 1 ≤ q → ‖diagSingSeriesTerm C K q‖ ≤ B * (q : ℝ) ^ (-(1 + δ)))
    (hsum_norm : Summable fun q : ℕ ↦ ‖if q = 0 then (0 : ℂ) else diagSingSeriesTerm C K q‖)
    {p : ℕ} (hp : p.Prime) :
    1 - 2 * B * (p : ℝ) ^ (-(1 + δ)) ≤
      (∑' h : ℕ, if p ^ h = 0 then (0 : ℂ) else diagSingSeriesTerm C K (p ^ h)).re := by
  let f : ℕ → ℂ := fun q ↦ if q = 0 then 0 else diagSingSeriesTerm C K q
  have hsum_p := hsum_norm.of_norm.comp_injective (Nat.pow_right_injective hp.one_lt)
  have hsum_p_norm := (hsum_norm.comp_injective
    (Nat.pow_right_injective hp.one_lt)).comp_injective (add_left_injective 1)
  have hsplit : (∑' h : ℕ, f (p ^ h)) = 1 + ∑' h : ℕ, f (p ^ (h + 1)) := by
    simpa [f, diagSingSeriesTerm_one] using hsum_p.tsum_eq_zero_add
  set r_p : ℝ := (p : ℝ) ^ (-(1 + δ))
  have hr_nn : 0 ≤ r_p := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hr_le_half : r_p ≤ 1 / 2 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    calc r_p = ((p : ℝ) ^ (1 + δ))⁻¹ := Real.rpow_neg (Nat.cast_nonneg p) _
      _ ≤ ((p : ℝ) ^ (1 : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      _ = (p : ℝ)⁻¹ := by simp
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hp2
  have hgeom : Summable (fun h : ℕ ↦ B * r_p * r_p ^ h) := by
    simpa [mul_assoc] using (summable_geometric_of_lt_one hr_nn (by linarith)).mul_left (B * r_p)
  have hnorm_le : ‖∑' h : ℕ, f (p ^ (h + 1))‖ ≤ 2 * B * r_p :=
    calc ‖∑' h : ℕ, f (p ^ (h + 1))‖
        ≤ ∑' h : ℕ, ‖f (p ^ (h + 1))‖ := norm_tsum_le_tsum_norm hsum_p_norm
      _ ≤ ∑' h : ℕ, B * r_p * r_p ^ h := hsum_p_norm.tsum_le_tsum (fun h ↦ by
          have hpne : p ^ (h + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
          simp only [f, hpne, ↓reduceIte]
          refine (hbound _ (Nat.one_le_pow _ _ hp.pos)).trans_eq ?_
          rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (h + 1),
            ← Real.rpow_mul (Nat.cast_nonneg p),
            show ((h + 1 : ℕ) : ℝ) * -(1 + δ) = -(1 + δ) + (-(1 + δ)) * (h : ℝ) by push_cast; ring,
            Real.rpow_add (by exact_mod_cast hp.pos),
            Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]; ring) hgeom
      _ = B * r_p * (1 - r_p)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn (by linarith)]
      _ ≤ B * r_p * 2 := mul_le_mul_of_nonneg_left
        ((inv_le_comm₀ (by linarith) zero_lt_two).mpr (by linarith)) (mul_nonneg hB.le hr_nn)
      _ = 2 * B * r_p := by ring
  have hre_diff : |(∑' h : ℕ, f (p ^ h)).re - 1| ≤ 2 * B * r_p := by
    rw [show (∑' h : ℕ, f (p ^ h)).re - 1 = (∑' h : ℕ, f (p ^ (h + 1))).re by
      rw [hsplit, Complex.add_re, Complex.one_re]; ring]
    exact (Complex.abs_re_le_norm _).trans hnorm_le
  linarith [(abs_le.mp hre_diff).1]

/-- Absolute convergence, real nonnegativity, and local-to-global strict positivity of the
singular series $\mathfrak{S}_K(C) = \sum_{q \ge 1} A_K(q; C)$ under a power-saving decay bound
$|A_K(q; C)| \le B q^{-(1 + \delta)}$. -/
theorem diagSingSeries_nonneg_and_pos {r s : ℕ} {C : Matrix (Fin r) (Fin s) ℤ} {K : ℕ}
    {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hbound : ∀ q : ℕ, 1 ≤ q → ‖diagSingSeriesTerm C K q‖ ≤ B * (q : ℝ) ^ (-(1 + δ))) :
    Summable (fun q : ℕ ↦ if q = 0 then (0 : ℂ) else diagSingSeriesTerm C K q) ∧
      (∑' q : ℕ, if q = 0 then (0 : ℂ) else diagSingSeriesTerm C K q).im = 0 ∧
      0 ≤ (∑' q : ℕ, if q = 0 then (0 : ℂ) else diagSingSeriesTerm C K q).re ∧
      ((∀ (p : ℕ) [Fact p.Prime], ∃ x : Fin s → ℚ_[p], IsNonsingularDiagSol C K x) →
        0 < (∑' q : ℕ, if q = 0 then (0 : ℂ) else diagSingSeriesTerm C K q).re) := by
  let f : ℕ → ℂ := fun q ↦ if q = 0 then 0 else diagSingSeriesTerm C K q
  have hsum_rpow : Summable (fun q : ℕ ↦ B * (q : ℝ) ^ (-(1 + δ))) := by
    have h1 : Summable (fun q : ℕ ↦ ((q : ℝ) ^ (1 + δ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    exact (h1.mul_left B).congr fun q ↦ by rw [Real.rpow_neg (Nat.cast_nonneg q)]
  have hsum_norm : Summable (fun q : ℕ ↦ ‖f q‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hsum_rpow
    by_cases hq : q = 0
    · subst hq; simp only [f, ↓reduceIte, norm_zero]
      exact mul_nonneg hB.le (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
    · simp only [f, hq, ↓reduceIte]; exact hbound q (Nat.one_le_iff_ne_zero.mpr hq)
  have hsum : Summable f := hsum_norm.of_norm
  have hfmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := fun {m n} hcop ↦ by
    by_cases hm : m = 0
    · subst hm; simp [f]
    · by_cases hn : n = 0
      · subst hn; simp [f]
      · simp only [f, mul_eq_zero, hm, hn, or_self, ↓reduceIte]
        exact diagSingSeriesTerm_mul_of_coprime C K hcop (Nat.one_le_iff_ne_zero.mpr hm)
          (Nat.one_le_iff_ne_zero.mpr hn)
  have heuler := EulerProduct.eulerProduct (by simp [f, diagSingSeriesTerm_one]) hfmul hsum_norm
    (by simp [f])
  let σp : ℕ → ℂ := fun p ↦ ∑' h : ℕ, f (p ^ h)
  have hσ_tendsto : ∀ p : ℕ, p.Prime → Tendsto (fun H : ℕ ↦
      ((((p ^ H : ℕ) : ℝ) ^ ((r * K : ℤ) - (s : ℤ)) * (modSolCount C K (p ^ H) : ℝ) : ℝ) : ℂ))
      atTop (𝓝 (σp p)) := fun p hp ↦ by
    refine (((hsum.comp_injective (Nat.pow_right_injective hp.one_lt)).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)).congr fun H ↦ ?_
    simp only [Function.comp_apply]
    have hcongr : ∑ h ∈ Finset.range (H + 1), f (p ^ h) =
        ∑ h ∈ Finset.range (H + 1), diagSingSeriesTerm C K (p ^ h) :=
      Finset.sum_congr rfl fun h _ ↦ by
        simp only [f, pow_eq_zero_iff', hp.ne_zero, false_and, ↓reduceIte]
    rw [hcongr, sum_diagSingSeriesTerm_prime_pow C K hp H]; simp
  have hσ_real : ∀ p : ℕ, p.Prime → (σp p).im = 0 ∧ 0 ≤ (σp p).re := fun p hp ↦ by
    have ht := hσ_tendsto p hp
    have him0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (σp p).im) :=
      ((Complex.continuous_im.tendsto _).comp ht).congr fun _ ↦ by
        simp only [Function.comp_apply, Complex.ofReal_im]
    exact ⟨tendsto_nhds_unique him0 tendsto_const_nhds,
      ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht) (Eventually.of_forall fun H ↦ by
        simp only [Function.comp_apply, Complex.ofReal_re]
        exact mul_nonneg (zpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))⟩
  have hprod_re : ∀ N : ℕ,
      ∏ p ∈ N.primesBelow, σp p = ((∏ p ∈ N.primesBelow, (σp p).re : ℝ) : ℂ) := fun N ↦ by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun p hp ↦
      Complex.ext rfl (by simp [(hσ_real p (Nat.prime_of_mem_primesBelow hp)).1])
  have heuler_re :
      Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (σp p).re) atTop (𝓝 (∑' q : ℕ, f q).re) :=
    ((Complex.continuous_re.tendsto _).comp heuler).congr fun N ↦ by
      simp only [Function.comp_apply]; change (∏ p ∈ N.primesBelow, σp p).re = _
      rw [hprod_re N, Complex.ofReal_re]
  have him_zero : (∑' q : ℕ, f q).im = 0 :=
    tendsto_nhds_unique (((Complex.continuous_im.tendsto _).comp heuler).congr fun N ↦ by
      simp only [Function.comp_apply]; change (∏ p ∈ N.primesBelow, σp p).im = _
      rw [hprod_re N, Complex.ofReal_im]) tendsto_const_nhds
  have hre_nonneg : 0 ≤ (∑' q : ℕ, f q).re := ge_of_tendsto heuler_re (Eventually.of_forall fun N ↦
    Finset.prod_nonneg fun p hp ↦ (hσ_real p (Nat.prime_of_mem_primesBelow hp)).2)
  refine ⟨hsum, him_zero, hre_nonneg, fun hloc ↦ ?_⟩
  have hσ_pos : ∀ p : ℕ, p.Prime → 0 < (σp p).re := fun p hp ↦ by
    have : Fact p.Prime := ⟨hp⟩; obtain ⟨x, hx⟩ := hloc p; have hrs := hx.le_numVars
    obtain ⟨t, ht⟩ := modSolCount_ge_of_isNonsingularDiagSol_padic p hx
    have hlb : (p : ℝ) ^ (-(((2 * t + 1) * (s - r * K) : ℕ) : ℤ)) ≤ (σp p).re := by
      refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hσ_tendsto p hp))
        (eventually_atTop.mpr ⟨2 * t + 1, fun H hH ↦ ?_⟩)
      simp only [Function.comp_apply, Complex.ofReal_re]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      calc (p : ℝ) ^ (-(((2 * t + 1) * (s - r * K) : ℕ) : ℤ))
          = ((p ^ H : ℕ) : ℝ) ^ ((r * K : ℤ) - (s : ℤ)) *
              (p : ℝ) ^ ((H - (2 * t + 1)) * (s - r * K)) := by
            rw [Nat.cast_pow, ← zpow_natCast (p : ℝ) H, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ hp0]
            congr 1
            have hsub1 : (r * K : ℤ) - (s : ℤ) = -((s - r * K : ℕ) : ℤ) := by omega
            have hH' : (H : ℤ) = ((H - (2 * t + 1) : ℕ) : ℤ) + ((2 * t + 1 : ℕ) : ℤ) := by omega
            rw [hsub1]; push_cast; rw [hH']; push_cast; ring
        _ ≤ ((p ^ H : ℕ) : ℝ) ^ ((r * K : ℤ) - (s : ℤ)) * (modSolCount C K (p ^ H) : ℝ) :=
          mul_le_mul_of_nonneg_left (ht H hH) (zpow_nonneg (Nat.cast_nonneg _) _)
    exact lt_of_lt_of_le (zpow_pos (by exact_mod_cast hp.pos) _) hlb
  let a : ℕ → ℝ := fun q ↦ 2 * B * (q : ℝ) ^ (-(1 + δ))
  have ha_nn : ∀ q, 0 ≤ a q := fun q ↦ mul_nonneg (mul_nonneg zero_le_two hB.le)
    (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  have hsum_a : Summable a := by simpa [a, mul_assoc] using hsum_rpow.mul_left 2
  have htail_t :
      Tendsto (fun P₀ : ℕ ↦ (∑' q : ℕ, a q) - ∑ q ∈ Finset.range P₀, a q) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := ∑' q : ℕ, a q) |>.sub hsum_a.hasSum.tendsto_sum_nat
    rwa [sub_self] at h
  obtain ⟨P₀, hP₀⟩ := (Metric.tendsto_atTop.mp htail_t (1 / 2) (by positivity)).imp fun P₀ h ↦
    h P₀ le_rfl
  have htail_le : (∑' q : ℕ, a q) - ∑ q ∈ Finset.range P₀, a q ≤ 1 / 2 := by
    rw [Real.dist_eq, sub_zero] at hP₀; exact (le_abs_self _).trans hP₀.le
  let c₀ : ℝ := ∏ p ∈ P₀.primesBelow, (σp p).re
  have hc₀_pos : 0 < c₀ := Finset.prod_pos fun p hp ↦ hσ_pos p (Nat.prime_of_mem_primesBelow hp)
  have hlb_prod : c₀ / 2 ≤ (∑' q : ℕ, f q).re := by
    refine ge_of_tendsto heuler_re (eventually_atTop.mpr ⟨P₀, fun N hN ↦ ?_⟩)
    have hsub : P₀.primesBelow ⊆ N.primesBelow := fun p hp ↦ Nat.mem_primesBelow.mpr
      ⟨(Nat.lt_of_mem_primesBelow hp).trans_le hN, Nat.prime_of_mem_primesBelow hp⟩
    rw [← Finset.prod_sdiff hsub, mul_comm]
    have hsum_sdiff : ∑ p ∈ N.primesBelow \ P₀.primesBelow, a p ≤ 1 / 2 := by
      have hdisj : Disjoint (N.primesBelow \ P₀.primesBelow) (Finset.range P₀) :=
        Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ (Finset.mem_sdiff.mp hp₁).2
          (Nat.mem_primesBelow.mpr ⟨Finset.mem_range.mp hp₂,
            Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp₁).1⟩)
      have := hsum_a.sum_le_tsum ((N.primesBelow \ P₀.primesBelow) ∪ Finset.range P₀)
        (fun q _ ↦ ha_nn q)
      rw [Finset.sum_union hdisj] at this; linarith
    have ha_le_one : ∀ p ∈ N.primesBelow \ P₀.primesBelow, a p ≤ 1 := fun p hp ↦ by
      linarith [Finset.single_le_sum (fun q _ ↦ ha_nn q) hp]
    have hprod_ge : 1 / 2 ≤ ∏ p ∈ N.primesBelow \ P₀.primesBelow, (σp p).re :=
      (show (1 / 2 : ℝ) ≤ 1 - ∑ p ∈ N.primesBelow \ P₀.primesBelow, a p by linarith).trans
        ((one_sub_sum_le_prod_one_sub _ (fun p _ ↦ ha_nn p) ha_le_one).trans
          (Finset.prod_le_prod₀ (fun p hp ↦ by linarith [ha_le_one p hp]) fun p hp ↦
            localFactor_tail_lb hδ hB hbound hsum_norm
              (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1)))
    linarith [mul_le_mul_of_nonneg_left hprod_ge hc₀_pos.le]
  linarith

/-! ### Real singular integral nonnegativity and positivity -/

/-- Oscillatory integral factor $I_K(P, \gamma; C)$ for the simultaneous diagonal system on
$[-P, P]^s$. -/
noncomputable def diagOscFactor {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ) (P : ℝ)
    (γ : Fin r × Fin K → ℝ) : ℂ :=
  ∏ j : Fin s, ∫ z in (-P)..P,
    stdExp (∑ ik : Fin r × Fin K, γ ik * (C ik.1 j : ℝ) * z ^ (ik.2.val + 1))

theorem diagOscFactor_def {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ) (P : ℝ)
    (γ : Fin r × Fin K → ℝ) :
    diagOscFactor C K P γ =
      ∏ j : Fin s, ∫ z in (-P)..P,
        stdExp (∑ ik : Fin r × Fin K, γ ik * (C ik.1 j : ℝ) * z ^ (ik.2.val + 1)) := by rfl

private lemma gaussian_diagOscFactor_eq {r s : ℕ} (C : Matrix (Fin r) (Fin s) ℤ) (K : ℕ)
    {T : ℝ} (hT : 0 < T) :
    ∫ γ : Fin r × Fin K → ℝ,
        (Real.exp (-Real.pi * (∑ ik : Fin r × Fin K, (γ ik) ^ 2) / T ^ 2) : ℂ) *
          diagOscFactor C K 1 γ =
      ((T ^ (r * K) *
        ∫ z in Set.univ.pi (fun _ : Fin s ↦ Set.Icc (-1 : ℝ) 1),
          Real.exp (-Real.pi * T ^ 2 * ∑ ik : Fin r × Fin K, (diagSysEval C K z ik) ^ 2) : ℝ) :
        ℂ) := by
  let box : Set (Fin s → ℝ) := Set.univ.pi fun _ : Fin s ↦ Set.Icc (-1 : ℝ) 1
  have hpi : volume.restrict box =
      Measure.pi (fun _ : Fin s ↦ volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    rw [← Measure.restrict_pi_pi]; rfl
  have hosc : ∀ γ : Fin r × Fin K → ℝ, diagOscFactor C K 1 γ =
      ∫ z in box, stdExp (∑ ik : Fin r × Fin K, γ ik * diagSysEval C K z ik) := fun γ ↦ by
    rw [diagOscFactor_def]; simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    rw [← integral_fintype_prod_eq_prod, ← hpi]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [prod_stdExp]; congr 1
    simp only [diagSysEval_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let H : (Fin r × Fin K → ℝ) → (Fin s → ℝ) → ℂ := fun γ z ↦
    (Real.exp (-Real.pi * (∑ ik : Fin r × Fin K, (γ ik) ^ 2) / T ^ 2) : ℂ) *
      stdExp (∑ ik : Fin r × Fin K, γ ik * diagSysEval C K z ik)
  have hH_int : Integrable (Function.uncurry H) (volume.prod (volume.restrict box)) := by
    have hcont : Continuous (Function.uncurry H) := by
      change Continuous (fun p : (Fin r × Fin K → ℝ) × (Fin s → ℝ) ↦
        (Real.exp (-Real.pi * (∑ ik : Fin r × Fin K, (p.1 ik) ^ 2) / T ^ 2) : ℂ) *
          stdExp (∑ ik : Fin r × Fin K, p.1 ik *
            ∑ j : Fin s, (C ik.1 j : ℝ) * p.2 j ^ (ik.2.val + 1)))
      fun_prop
    have : IsFiniteMeasure (volume.restrict box) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top⟩
    have hg_int : Integrable (fun γ : Fin r × Fin K → ℝ ↦
        Real.exp (-Real.pi * (∑ ik : Fin r × Fin K, (γ ik) ^ 2) / T ^ 2)) volume := by
      rw [show (fun γ : Fin r × Fin K → ℝ ↦
            Real.exp (-Real.pi * (∑ ik : Fin r × Fin K, (γ ik) ^ 2) / T ^ 2)) =
          fun γ ↦ ∏ ik : Fin r × Fin K, Real.exp (-(Real.pi / T ^ 2) * (γ ik) ^ 2) from
        funext fun γ ↦ by rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; ring]
      exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by positivity)
    refine (hg_int.mul_prod (integrable_const (1 : ℝ))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.uncurry, H, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), norm_stdExp, mul_one, le_refl]
  have hswap : ∫ γ : Fin r × Fin K → ℝ,
        (Real.exp (-Real.pi * (∑ ik : Fin r × Fin K, (γ ik) ^ 2) / T ^ 2) : ℂ) *
          diagOscFactor C K 1 γ = ∫ z in box, ∫ γ : Fin r × Fin K → ℝ, H γ z := by
    simp_rw [hosc, ← integral_const_mul]; exact integral_integral_swap hH_int
  have hinner : ∀ z : Fin s → ℝ, ∫ γ : Fin r × Fin K → ℝ, H γ z = ((T ^ (r * K) *
      Real.exp (-Real.pi * T ^ 2 * ∑ ik : Fin r × Fin K, (diagSysEval C K z ik) ^ 2) : ℝ) : ℂ) :=
    fun z ↦ by
      let g₁ : (Fin r × Fin K) → ℝ → ℂ := fun ik t ↦
        Complex.exp (Complex.I * ((2 * Real.pi * diagSysEval C K z ik : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((Real.pi / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)
      have hfact : ∀ γ : Fin r × Fin K → ℝ, H γ z = ∏ ik : Fin r × Fin K, g₁ ik (γ ik) := fun γ ↦ by
        simp only [g₁]; rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
        simp only [H, stdExp_def]; rw [mul_comm]; congr 1
        · congr 1; push_cast; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · rw [Complex.ofReal_exp]; congr 1
          rw [show -Real.pi * (∑ ik : Fin r × Fin K, (γ ik) ^ 2) / T ^ 2 =
              ∑ ik : Fin r × Fin K, -(Real.pi / T ^ 2) * (γ ik) ^ 2 by
            rw [← Finset.mul_sum]; ring]; push_cast; rfl
      simp_rw [hfact]; rw [integral_fintype_prod_volume_eq_prod g₁]
      have h1d : ∀ ik : Fin r × Fin K, ∫ t : ℝ, g₁ ik t =
          (T : ℂ) * (Real.exp (-Real.pi * T ^ 2 * (diagSysEval C K z ik) ^ 2) : ℂ) := fun ik ↦ by
        have hb : 0 < (((Real.pi / T ^ 2 : ℝ) : ℂ)).re := by
          rw [Complex.ofReal_re]; exact div_pos Real.pi_pos (sq_pos_of_pos hT)
        simp only [g₁]; rw [fourierIntegral_gaussian hb]
        have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
        congr 1
        · rw [show (Real.pi : ℂ) / ((Real.pi / T ^ 2 : ℝ) : ℂ) = ((T ^ 2 : ℝ) : ℂ) by
              push_cast; field_simp [hpi0, hT0],
            show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow (sq_nonneg T), ← Real.sqrt_eq_rpow, Real.sqrt_sq hT.le]
        · rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [hpi0, hT0]; ring
      simp_rw [h1d]; rw [Finset.prod_mul_distrib, Finset.prod_const,
        show (Finset.univ : Finset (Fin r × Fin K)).card = r * K by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin],
        ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum]; push_cast; rfl
  rw [hswap]; simp_rw [hinner, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [integral_const_mul, integral_complex_ofReal]

/-- Gaussian-kernel limit representation of the real singular integral: when
`diagOscFactor C K 1` is integrable, its integral over $\mathbb{R}^{r \times K}$ is the limit as
$n \to \infty$ of $(n + 1)^{rK} \int_{[-1,1]^s} \exp(-\pi (n + 1)^2 \|F(z)\|_2^2)\,dz$. -/
theorem tendsto_gaussian_diagSingIntegral {r s : ℕ} {C : Matrix (Fin r) (Fin s) ℤ} {K : ℕ}
    (hint : Integrable (diagOscFactor C K 1) volume) :
    Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1) ^ (r * K) *
        ∫ z in Set.univ.pi (fun _ : Fin s ↦ Set.Icc (-1 : ℝ) 1),
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 *
            ∑ ik : Fin r × Fin K, (diagSysEval C K z ik) ^ 2) : ℝ) : ℂ))
      atTop (𝓝 (∫ γ, diagOscFactor C K 1 γ)) := by
  have hdct : Tendsto (fun n : ℕ ↦ ∫ γ : Fin r × Fin K → ℝ,
      (Real.exp (-Real.pi * (∑ ik : Fin r × Fin K, (γ ik) ^ 2) / ((n : ℝ) + 1) ^ 2) : ℂ) *
        diagOscFactor C K 1 γ) atTop (𝓝 (∫ γ, diagOscFactor C K 1 γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun γ ↦ ‖diagOscFactor C K 1 γ‖)
      (fun n ↦ (by fun_prop : Continuous fun γ : Fin r × Fin K → ℝ ↦
        (Real.exp (-Real.pi * (∑ ik : Fin r × Fin K, (γ ik) ^ 2) / ((n : ℝ) + 1) ^ 2) : ℂ)
        ).aestronglyMeasurable.mul hint.aestronglyMeasurable)
      hint.norm (fun n ↦ Eventually.of_forall fun γ ↦ ?_) (Eventually.of_forall fun γ ↦ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hle1 :
          Real.exp (-Real.pi * (∑ ik : Fin r × Fin K, (γ ik) ^ 2) / ((n : ℝ) + 1) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr Real.pi_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _))
      simpa using mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
    · have hexp0 : Tendsto (fun n : ℕ ↦
          -Real.pi * (∑ ik : Fin r × Fin K, (γ ik) ^ 2) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hre1 : Tendsto (fun n : ℕ ↦
          Real.exp (-Real.pi * (∑ ik : Fin r × Fin K, (γ ik) ^ 2) / ((n : ℝ) + 1) ^ 2))
          atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.exp_zero] using
          (Real.continuous_exp.tendsto 0).comp hexp0
      have h1 : Tendsto (fun n : ℕ ↦
          (Real.exp (-Real.pi * (∑ ik : Fin r × Fin K, (γ ik) ^ 2) / ((n : ℝ) + 1) ^ 2) : ℂ))
          atTop (𝓝 (1 : ℂ)) := by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          (Complex.continuous_ofReal.tendsto 1).comp hre1
      simpa using h1.mul tendsto_const_nhds
  exact hdct.congr fun n ↦ gaussian_diagOscFactor_eq C K (by positivity : (0 : ℝ) < (n : ℝ) + 1)

private lemma diagSys_ift_box {r s : ℕ} {C : Matrix (Fin r) (Fin s) ℤ} {K : ℕ}
    {x₀ : Fin s → ℝ} (hx₀ : IsNonsingularDiagSol C K x₀) :
    ∃ (σ : Fin r × Fin K ↪ Fin s) (Φ : (Fin s → ℝ) → (Fin s → ℝ))
      (MΦ : (Fin s → ℝ) → Matrix (Fin s) (Fin s) ℝ) (U : Set (Fin s → ℝ)) (B δ : ℝ),
      0 < B ∧ 0 < δ ∧ IsOpen U ∧
      U ⊆ Set.univ.pi (fun _ : Fin s ↦ Set.Icc (-1 : ℝ) 1) ∧
      Set.univ.pi (fun _ : Fin s ↦ Set.Ioo (-δ) δ) ⊆ Φ '' U ∧
      Set.InjOn Φ U ∧ (∀ z ik, Φ z (σ ik) = diagSysEval C K z ik) ∧
      (∀ z, HasStrictFDerivAt Φ (MΦ z).toLin'.toContinuousLinearMap z) ∧
      Continuous (fun z : Fin s → ℝ ↦ |(MΦ z).det|) ∧ (∀ z ∈ U, |(MΦ z).det| < B) := by
  classical
  let M : ℝ := (∑ j : Fin s, |x₀ j|) + 2; have hM_pos : 0 < M := by positivity
  let a : Fin s → ℝ := M⁻¹ • x₀
  have ha : IsNonsingularDiagSol C K a := hx₀.smul (inv_ne_zero hM_pos.ne')
  have ha_box : a ∈ Set.univ.pi (fun _ : Fin s ↦ Set.Ioo (-1 : ℝ) 1) := fun j _ ↦ abs_lt.mp (by
    have hle := Finset.single_le_sum (f := fun l : Fin s ↦ |x₀ l|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    simp only [a, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
    rw [inv_mul_lt_iff₀ hM_pos, mul_one]; linarith)
  obtain ⟨σ, hA₀_det⟩ := (rank_eq_card_iff_exists_submatrix_det_ne_zero
    (diagSysJacobian C K a)).mp (ha.2.trans (by simp))
  let Φ : (Fin s → ℝ) → (Fin s → ℝ) := fun z j ↦
    if h : ∃ ik, σ ik = j then diagSysEval C K z h.choose else z j - a j
  let MΦ : (Fin s → ℝ) → Matrix (Fin s) (Fin s) ℝ := fun z ↦ Matrix.of fun j l ↦
    if h : ∃ ik, σ ik = j then diagSysJacobian C K z h.choose l else if j = l then 1 else 0
  have hΦ_sigma : ∀ z ik, Φ z (σ ik) = diagSysEval C K z ik := fun z ik ↦ by
    have hex : ∃ ik', σ ik' = σ ik := ⟨ik, rfl⟩
    simp only [Φ, dite_eq_left hex, σ.injective hex.choose_spec]
  have hΦ_a : Φ a = 0 := funext fun j ↦ by
    by_cases h : ∃ ik, σ ik = j
    · simp only [Φ, dite_eq_left h, ha.1, Pi.zero_apply]
    · simp only [Φ, dite_eq_right h, sub_self, Pi.zero_apply]
  have hΦ_deriv : ∀ z : Fin s → ℝ,
      HasStrictFDerivAt Φ (MΦ z).toLin'.toContinuousLinearMap z := fun z ↦ by
    refine hasStrictFDerivAt_pi'.mpr fun j ↦ ?_
    have hproj : ContinuousLinearMap.proj (R := ℝ) j ∘L (MΦ z).toLin'.toContinuousLinearMap =
        ∑ l : Fin s, (MΦ z j l) • ContinuousLinearMap.proj (R := ℝ) l := by
      ext v; simp [Matrix.mulVec, dotProduct]
    rw [hproj]
    by_cases h : ∃ ik, σ ik = j
    · simp only [Φ, MΦ, Matrix.of_apply, dite_eq_left h, diagSysEval_apply]
      refine HasStrictFDerivAt.fun_sum fun l _ ↦ ?_
      let prj : (Fin s → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) l
      have hmul := ((hasStrictDerivAt_pow (h.choose.2.val + 1) (z l)).hasStrictFDerivAt.comp z
        prj.hasStrictFDerivAt).const_mul (C h.choose.1 l : ℝ)
      have heq : (C h.choose.1 l : ℝ) • ((ContinuousLinearMap.toSpanSingleton ℝ
          (((h.choose.2.val + 1 : ℕ) : ℝ) * z l ^ (h.choose.2.val + 1 - 1))).comp prj) =
          diagSysJacobian C K z h.choose l • prj := by
        ext v; simp [prj, diagSysJacobian_apply]; ring
      rw [← heq]; exact hmul
    · simp only [Φ, MΦ, Matrix.of_apply, dite_eq_right h]
      let prj : Fin s → (Fin s → ℝ) →L[ℝ] ℝ := fun l ↦ ContinuousLinearMap.proj (R := ℝ) l
      rw [show ∑ l : Fin s, ((if j = l then (1 : ℝ) else 0) • prj l) = prj j by ext v; simp [prj]]
      exact (prj j).hasStrictFDerivAt.sub_const (a j)
  have hMa_inj : Function.Injective (MΦ a).toLin' := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; rw [LinearMap.mem_ker] at hv
    have hv_free : ∀ j, j ∉ Set.range σ → v j = 0 := fun j hj ↦ by
      have h0 := congrFun hv j; have hnot : ¬∃ ik, σ ik = j := by simpa [Set.mem_range] using hj
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, MΦ, Matrix.of_apply,
        dite_eq_right hnot, Pi.zero_apply] at h0; simpa using h0
    have hv_dep : ((diagSysJacobian C K a).submatrix id σ).mulVec (fun ik ↦ v (σ ik)) = 0 := by
      ext ik; have h0 := congrFun hv (σ ik); have hex : ∃ ik', σ ik' = σ ik := ⟨ik, rfl⟩
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, MΦ, Matrix.of_apply,
        dite_eq_left hex, σ.injective hex.choose_spec, Pi.zero_apply] at h0
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image σ))] at h0
      · rw [Finset.sum_image (fun _ _ _ _ hxy ↦ σ.injective hxy)] at h0
        simpa [Matrix.mulVec, dotProduct] using h0
      · intro l _ hl; rw [hv_free l (by simpa [Finset.mem_image] using hl), mul_zero]
    have hA₀_inj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA₀_det))
    ext j; by_cases hj : j ∈ Set.range σ
    · obtain ⟨ik, rfl⟩ := hj; exact congrFun (hA₀_inj (hv_dep.trans (Matrix.mulVec_zero _).symm)) ik
    · exact hv_free j hj
  let L₀ : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ) := (LinearEquiv.ofBijective (MΦ a).toLin'
    ⟨hMa_inj, LinearMap.injective_iff_surjective.mp hMa_inj⟩).toContinuousLinearEquiv
  have hΦ_a_strict : HasStrictFDerivAt Φ (L₀ : (Fin s → ℝ) →L[ℝ] (Fin s → ℝ)) a := hΦ_deriv a
  let φ := hΦ_a_strict.toOpenPartialHomeomorph Φ; let B : ℝ := |(MΦ a).det| + 1
  have hdet_cont : Continuous (fun z : Fin s → ℝ ↦ |(MΦ z).det|) := by
    have hM_entry : ∀ j l : Fin s, Continuous (fun z : Fin s → ℝ ↦ MΦ z j l) := fun j l ↦ by
      by_cases h : ∃ ik, σ ik = j
      · simp only [MΦ, Matrix.of_apply, dite_eq_left h, diagSysJacobian_apply]; fun_prop
      · simp only [MΦ, Matrix.of_apply, dite_eq_right h]; exact continuous_const
    exact continuous_abs.comp (by simp_rw [Matrix.det_apply]; fun_prop)
  let U : Set (Fin s → ℝ) :=
    φ.source ∩ Set.univ.pi (fun _ : Fin s ↦ Set.Ioo (-1 : ℝ) 1) ∩ {z | |(MΦ z).det| < B}
  have hU_open : IsOpen U := (φ.open_source.inter
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)).inter
      (isOpen_lt hdet_cont continuous_const)
  have ha_U : a ∈ U :=
    ⟨⟨hΦ_a_strict.mem_toOpenPartialHomeomorph_source, ha_box⟩, by dsimp [B]; linarith⟩
  have hU_src : U ⊆ φ.source := fun _ h ↦ h.1.1
  have hV_open : IsOpen (Φ '' U) := by
    simpa [φ, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using
      φ.isOpen_image_of_subset_source hU_open hU_src
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV_open 0 ⟨a, ha_U, hΦ_a⟩
  refine ⟨σ, Φ, MΦ, U, B, δ, by positivity, hδ_pos, hU_open,
    fun z hz j _ ↦ Set.Ioo_subset_Icc_self (hz.1.2 j trivial),
    fun y hy ↦ hball_sub (by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
      intro j; rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_lt]; exact hy j trivial),
    by simpa [φ, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using φ.injOn.mono hU_src,
    hΦ_sigma, hΦ_deriv, hdet_cont, fun _ hz ↦ hz.2⟩

private lemma gaussian_box_integral_pos_lb {r s : ℕ} {C : Matrix (Fin r) (Fin s) ℤ} {K : ℕ}
    {x₀ : Fin s → ℝ} (hx₀ : IsNonsingularDiagSol C K x₀) :
    ∃ c > 0, ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      c ≤ T ^ (r * K) *
        ∫ z in Set.univ.pi (fun _ : Fin s ↦ Set.Icc (-1 : ℝ) 1),
          Real.exp (-Real.pi * T ^ 2 * ∑ ik : Fin r × Fin K, (diagSysEval C K z ik) ^ 2) := by
  classical
  obtain ⟨σ, Φ, MΦ, U, B, δ, hB_pos, hδ_pos, hU_open, hU_sub_box, hQ_sub, hΦ_inj, hΦ_sigma,
    hΦ_deriv, hdet_cont, hdet_lt⟩ := diagSys_ift_box hx₀
  have hcard : Fintype.card (Fin r × Fin K) = r * K := by simp
  let box : Set (Fin s → ℝ) := Set.univ.pi fun _ : Fin s ↦ Set.Icc (-1 : ℝ) 1
  let Q : Set (Fin s → ℝ) := Set.univ.pi fun _ : Fin s ↦ Set.Ioo (-δ) δ
  let c : ℝ := B⁻¹ * (2 * Real.exp (-Real.pi)) ^ (r * K) * (2 * δ) ^ (s - r * K)
  refine ⟨c, by positivity, max 1 δ⁻¹, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left 1 δ⁻¹).trans hT)
  have hTinv_le : T⁻¹ ≤ δ := (inv_le_comm₀ hT_pos hδ_pos).mpr ((le_max_right 1 δ⁻¹).trans hT)
  let gT : (Fin s → ℝ) → ℝ := fun y ↦
    Real.exp (-Real.pi * T ^ 2 * ∑ ik : Fin r × Fin K, (y (σ ik)) ^ 2)
  have hgT_nn : ∀ y, 0 ≤ gT y := fun _ ↦ (Real.exp_pos _).le
  have hgT_comp : ∀ z, gT (Φ z) =
      Real.exp (-Real.pi * T ^ 2 * ∑ ik : Fin r × Fin K, (diagSysEval C K z ik) ^ 2) := fun z ↦ by
    simp only [gT, hΦ_sigma]
  have hbox_fin : IsFiniteMeasure (volume.restrict box) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top⟩
  have hgTΦ_int_box : IntegrableOn (fun z ↦ gT (Φ z)) box volume := by
    have hcont : Continuous (fun z ↦ gT (Φ z)) := by simp_rw [hgT_comp, diagSysEval_apply]; fun_prop
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hgT_nn _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg T))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hchg : ∫ y in Φ '' U, gT y =
      ∫ z in U, |((MΦ z).toLin'.toContinuousLinearMap).det| * gT (Φ z) := by
    simpa [smul_eq_mul] using integral_image_eq_integral_abs_det_fderiv_smul volume
      hU_open.measurableSet (fun z _ ↦ (hΦ_deriv z).hasFDerivAt.hasFDerivWithinAt) hΦ_inj gT
  have hdet_eq : ∀ z, ((MΦ z).toLin'.toContinuousLinearMap).det = (MΦ z).det := fun z ↦
    LinearMap.det_toLin' (MΦ z)
  have hdet_int : IntegrableOn (fun z ↦ |((MΦ z).toLin'.toContinuousLinearMap).det| * gT (Φ z))
      U volume := by
    refine ((hgTΦ_int_box.mono_set hU_sub_box).const_mul B).mono' ?_ ?_
    · exact (hdet_cont.aestronglyMeasurable.congr
        (Eventually.of_forall fun z ↦ by rw [hdet_eq])).mul
        (hgTΦ_int_box.mono_set hU_sub_box).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hU_open.measurableSet] with z hz
      rw [hdet_eq, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hgT_nn _)]
      exact mul_le_mul_of_nonneg_right (hdet_lt z hz).le (hgT_nn _)
  have hgT_int_V : IntegrableOn gT (Φ '' U) volume :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU_open.measurableSet
      (fun z _ ↦ (hΦ_deriv z).hasFDerivAt.hasFDerivWithinAt) hΦ_inj gT).mpr
      (by simpa [smul_eq_mul] using hdet_int)
  have hstep1 : ∫ y in Q, gT y ≤ B * ∫ z in box, gT (Φ z) :=
    calc ∫ y in Q, gT y
        ≤ ∫ y in Φ '' U, gT y :=
          setIntegral_mono_set hgT_int_V (Eventually.of_forall hgT_nn) hQ_sub.eventuallySubset
      _ = ∫ z in U, |(MΦ z).det| * gT (Φ z) := by rw [hchg]; simp_rw [hdet_eq]
      _ ≤ ∫ z in U, B * gT (Φ z) :=
        setIntegral_mono_on (by simpa [hdet_eq] using hdet_int)
          ((hgTΦ_int_box.mono_set hU_sub_box).const_mul B) hU_open.measurableSet
          fun z hz ↦ mul_le_mul_of_nonneg_right (hdet_lt z hz).le (hgT_nn _)
      _ = B * ∫ z in U, gT (Φ z) := integral_const_mul _ _
      _ ≤ B * ∫ z in box, gT (Φ z) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hgTΦ_int_box
          (Eventually.of_forall fun _ ↦ hgT_nn _) hU_sub_box.eventuallySubset) hB_pos.le
  have hQ_eval : (2 * T⁻¹ * Real.exp (-Real.pi)) ^ (r * K) * (2 * δ) ^ (s - r * K) ≤
      ∫ y in Q, gT y := by
    have hQ_pi : volume.restrict Q =
        Measure.pi (fun _ : Fin s ↦ volume.restrict (Set.Ioo (-δ) δ)) := by
      rw [← Measure.restrict_pi_pi]; rfl
    let h_coord : Fin s → ℝ → ℝ := fun j t ↦
      if j ∈ Set.range σ then Real.exp (-Real.pi * T ^ 2 * t ^ 2) else 1
    have hgT_prod : ∀ y : Fin s → ℝ, gT y = ∏ j : Fin s, h_coord j (y j) := fun y ↦ by
      simp only [gT, h_coord, Finset.mul_sum, Real.exp_sum]
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image σ))]
      · rw [Finset.prod_image (fun _ _ _ _ hxy ↦ σ.injective hxy)]
        exact Finset.prod_congr rfl fun _ _ ↦ by simp [Set.mem_range]
      · intro j _ hj; simp [show j ∉ Set.range σ by simpa [Finset.mem_image] using hj]
    simp_rw [hgT_prod]; rw [hQ_pi, integral_fintype_prod_eq_prod h_coord]
    have h1d_dep : 2 * T⁻¹ * Real.exp (-Real.pi) ≤
        ∫ t in Set.Ioo (-δ) δ, Real.exp (-Real.pi * T ^ 2 * t ^ 2) := by
      have hsubI : Set.Ioo (-T⁻¹) T⁻¹ ⊆ Set.Ioo (-δ) δ :=
        Set.Ioo_subset_Ioo (neg_le_neg hTinv_le) hTinv_le
      have hintI : IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.pi * T ^ 2 * t ^ 2))
          (Set.Ioo (-δ) δ) volume := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioo (-δ) δ)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg T))
          (sq_nonneg t)
      calc 2 * T⁻¹ * Real.exp (-Real.pi)
          = ∫ _t in Set.Ioo (-T⁻¹) T⁻¹, Real.exp (-Real.pi) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by linarith [inv_pos.mpr hT_pos])]; ring
        _ ≤ ∫ t in Set.Ioo (-T⁻¹) T⁻¹, Real.exp (-Real.pi * T ^ 2 * t ^ 2) := by
          refine setIntegral_mono_on
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            (hintI.mono_set hsubI) measurableSet_Ioo fun t ht ↦ Real.exp_le_exp.mpr ?_
          have ht2 : t ^ 2 ≤ (T⁻¹) ^ 2 := by
            have : |t| ≤ T⁻¹ := abs_le.mpr ⟨ht.1.le, ht.2.le⟩; nlinarith [abs_nonneg t, sq_abs t]
          have hT2t2 : T ^ 2 * t ^ 2 ≤ 1 :=
            (mul_le_mul_of_nonneg_left ht2 (sq_nonneg T)).trans_eq (by field_simp [hT_pos.ne'])
          nlinarith [Real.pi_pos]
        _ ≤ ∫ t in Set.Ioo (-δ) δ, Real.exp (-Real.pi * T ^ 2 * t ^ 2) :=
          setIntegral_mono_set hintI (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            hsubI.eventuallySubset
    have h1d_free : ∫ _t in Set.Ioo (-δ) δ, (1 : ℝ) = 2 * δ := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]; ring
    have hcard_dep : (Finset.univ.filter fun j : Fin s ↦ j ∈ Set.range σ).card = r * K := by
      rw [show (Finset.univ.filter fun j : Fin s ↦ j ∈ Set.range σ) = Finset.univ.image σ by
        ext j; simp [Set.mem_range], Finset.card_image_of_injective _ σ.injective,
        Finset.card_univ, hcard]
    have hcard_free : (Finset.univ.filter fun j : Fin s ↦ j ∉ Set.range σ).card = s - r * K := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin s))) (p := fun j ↦ j ∈ Set.range σ)
      simp only [Finset.card_univ, Fintype.card_fin, hcard_dep] at htot; omega
    calc (2 * T⁻¹ * Real.exp (-Real.pi)) ^ (r * K) * (2 * δ) ^ (s - r * K)
        = ∏ j : Fin s, if j ∈ Set.range σ then 2 * T⁻¹ * Real.exp (-Real.pi) else 2 * δ := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard_dep, hcard_free]
      _ ≤ ∏ j : Fin s, ∫ t in Set.Ioo (-δ) δ, h_coord j t :=
          Finset.prod_le_prod₀ (fun j _ ↦ by split_ifs <;> positivity) fun j _ ↦ by
            simp only [h_coord]; split_ifs
            · exact h1d_dep
            · exact h1d_free.ge
  have hstep2 := mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hB_pos).mpr (hQ_eval.trans hstep1))
    (pow_nonneg hT_pos.le (r * K))
  have hTcancel : T ^ (r * K) * (T⁻¹) ^ (r * K) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hT_pos.ne', one_pow]
  have hc_eq : c = T ^ (r * K) *
      (B⁻¹ * ((2 * T⁻¹ * Real.exp (-Real.pi)) ^ (r * K) * (2 * δ) ^ (s - r * K))) := by
    simp only [c]; rw [show (2 * T⁻¹ * Real.exp (-Real.pi)) ^ (r * K) =
        (T⁻¹) ^ (r * K) * (2 * Real.exp (-Real.pi)) ^ (r * K) by rw [← mul_pow]; congr 1; ring]
    calc B⁻¹ * (2 * Real.exp (-Real.pi)) ^ (r * K) * (2 * δ) ^ (s - r * K)
        = (T ^ (r * K) * (T⁻¹) ^ (r * K)) *
            (B⁻¹ * (2 * Real.exp (-Real.pi)) ^ (r * K) * (2 * δ) ^ (s - r * K)) := by
          rw [hTcancel, one_mul]
      _ = _ := by ring
  simpa only [← hgT_comp, ← hc_eq] using hstep2

/-- Real nonnegativity and strict positivity of the real singular integral
$J_K(1; C) = \int_{\mathbb{R}^{r \times K}} I_K(1, \gamma; C)\,d\gamma$ whenever
`diagOscFactor C K 1` is integrable. -/
theorem diagSingIntegral_nonneg_and_pos {r s : ℕ} {C : Matrix (Fin r) (Fin s) ℤ} {K : ℕ}
    (hint : Integrable (diagOscFactor C K 1) volume) :
    (∫ γ, diagOscFactor C K 1 γ).im = 0 ∧ 0 ≤ (∫ γ, diagOscFactor C K 1 γ).re ∧
      ((∃ x : Fin s → ℝ, IsNonsingularDiagSol C K x) →
        0 < (∫ γ, diagOscFactor C K 1 γ).re) := by
  have ht := tendsto_gaussian_diagSingIntegral hint
  have him : (∫ γ, diagOscFactor C K 1 γ).im = 0 :=
    tendsto_nhds_unique (((Complex.continuous_im.tendsto _).comp ht).congr fun n ↦ by
      simp only [Function.comp_apply, Complex.ofReal_im]) tendsto_const_nhds
  have hre_t : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (r * K) *
        ∫ z in Set.univ.pi (fun _ : Fin s ↦ Set.Icc (-1 : ℝ) 1),
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 *
            ∑ ik : Fin r × Fin K, (diagSysEval C K z ik) ^ 2))
      atTop (𝓝 (∫ γ, diagOscFactor C K 1 γ).re) :=
    ((Complex.continuous_re.tendsto _).comp ht).congr fun n ↦ by
      simp only [Function.comp_apply, Complex.ofReal_re]
  refine ⟨him, ge_of_tendsto hre_t (Eventually.of_forall fun n ↦ mul_nonneg (pow_nonneg
    (by positivity) _) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)), fun ⟨x₀, hx₀⟩ ↦ ?_⟩
  obtain ⟨c, hc_pos, T₀, hlb⟩ := gaussian_box_integral_pos_lb hx₀
  obtain ⟨N, hN⟩ := exists_nat_ge T₀
  refine lt_of_lt_of_le hc_pos (ge_of_tendsto hre_t (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩))
  exact hlb ((n : ℝ) + 1) (by have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)

end CircleMethod
