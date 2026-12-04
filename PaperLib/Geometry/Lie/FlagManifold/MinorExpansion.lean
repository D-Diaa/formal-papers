/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.PluckerConvexHull
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Gram Minor Expansions of Matrix Exponentials for Flag Manifolds

Bidegree expansions in `MvPolynomial (Fin 2) ℂ` of leading principal minors
$\Delta_r({}^T \overline{\exp_N(Z)} \exp_N(Z))$ for truncated matrix exponentials ($r \le m$).

## Main definitions
* `PaperLib.Matrix.bideg`, `PaperLib.Matrix.expTruncPoly`, `PaperLib.Matrix.conjExpTruncPoly`,
  `PaperLib.Matrix.gramExpPoly`, `PaperLib.Matrix.leadingMinorGramPoly`: bidegree exponents,
  truncated exponentials, formal Gram matrix, and leading $r \times r$ principal minor.
* `PaperLib.Matrix.trinomialTypeI`–`PaperLib.Matrix.trinomialTypeIV`,
  `PaperLib.Matrix.minorTrinomial12`: Types I–IV trinomial sums for the `(1, 2)` coefficient.

## Main results
* `PaperLib.Matrix.coeff_bideg_leadingMinorGramPoly_swap`: Hermitian symmetry.
* `PaperLib.Matrix.coeff_bideg_gramExpPoly`,
  `PaperLib.Matrix.coeff_bideg_one_one_leadingMinorGramPoly`: entry and `(1, 1)` minor formulas.
* `PaperLib.Matrix.coeff_bideg_one_two_leadingMinorGramPoly`,
  `PaperLib.Matrix.minorTrinomial12_blockDiag_eq`: exact `(1, 2)` formula and block reduction.
* `PaperLib.Matrix.leadingMinorGramPoly_eq_sum_plucker`,
  `PaperLib.Matrix.coeff_bideg_zero_right_leadingMinorGramPoly`,
  `PaperLib.Matrix.coeff_bideg_one_k_leadingMinorGramPoly_eq_zero`: Cauchy–Binet Plücker sum,
  diastasis `(p, 0)`/`(0, q)` vanishing, and higher `(1, k)`/`(k, 1)` ($k \ge 3$) vanishing.

## References
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, AMS, 2001
  (doi:10.1090/gsm/034).
* A. L. Besse, *Einstein Manifolds*, Springer, 1987 (doi:10.1007/978-3-540-74311-8).
* A. Borel, *Kählerian Coset Spaces of Semisimple Lie Groups*, PNAS, 1954
  (doi:10.1073/pnas.40.12.1147).
* A. Borel and F. Hirzebruch, *Characteristic Classes and Homogeneous Spaces, I*,
  Amer. J. Math., 1958 (doi:10.2307/2372795).
* B. Kostant, *Lie Algebra Cohomology and the Generalized Borel-Weil Theorem*,
  Ann. of Math., 1961 (doi:10.2307/1970237).
* J. A. Wolf, *The action of a real semisimple group on a complex flag manifold. I*,
  Bull. Amer. Math. Soc., 1969 (doi:10.1090/s0002-9904-1969-12359-1).
-/

public section

open scoped BigOperators Matrix
open TauCeti.AlgebraicGeometry.KempfFlag
namespace PaperLib.Matrix

/-! ### Section 1: Bidegree Exponents, Truncated Exponentials, and Hermitian Symmetry -/

/-- Bidegree monomial exponent `u^p v^q` in `Fin 2 →₀ ℕ` (`0` holomorphic, `1` anti-holomorphic). -/
noncomputable def bideg (p q : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 p + Finsupp.single 1 q

theorem bideg_def (p q : ℕ) : bideg p q = Finsupp.single 0 p + Finsupp.single 1 q := by rfl
@[simp, grind =] theorem bideg_apply_zero (p q : ℕ) : bideg p q 0 = p := by simp [bideg_def]
@[simp, grind =] theorem bideg_apply_one (p q : ℕ) : bideg p q 1 = q := by simp [bideg_def]
@[simp] theorem bideg_zero_zero : bideg 0 0 = 0 := by simp [bideg_def]
@[simp] theorem bideg_add (p₁ q₁ p₂ q₂ : ℕ) :
    bideg p₁ q₁ + bideg p₂ q₂ = bideg (p₁ + p₂) (q₁ + q₂) := by ext i; fin_cases i <;> simp
@[simp] theorem bideg_inj {p₁ q₁ p₂ q₂ : ℕ} : bideg p₁ q₁ = bideg p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ :=
  ⟨fun h ↦ ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
theorem finsupp_eq_bideg (d : Fin 2 →₀ ℕ) : d = bideg (d 0) (d 1) := by ext i; fin_cases i <;> simp

/-- Convolution formula for the `bideg p q` coefficient of a product in `MvPolynomial (Fin 2) ℂ`. -/
theorem coeff_mul_bideg (f g : MvPolynomial (Fin 2) ℂ) (p q : ℕ) :
    (f * g).coeff (bideg p q) =
      ∑ p₁ ∈ Finset.range (p + 1), ∑ q₁ ∈ Finset.range (q + 1),
        f.coeff (bideg p₁ q₁) * g.coeff (bideg (p - p₁) (q - q₁)) := by
  rw [MvPolynomial.coeff_mul, ← Finset.sum_product']
  refine Finset.sum_bij (fun x _ ↦ (x.1 0, x.1 1)) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hab
    have h := Finset.mem_antidiagonal.mp hab
    have h0 : a 0 + b 0 = p := by simpa using DFunLike.congr_fun h 0
    have h1 : a 1 + b 1 = q := by simpa using DFunLike.congr_fun h 1
    simp only [Finset.mem_product, Finset.mem_range]; omega
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    rcases Prod.mk.inj heq with ⟨h0, h1⟩
    have ha : a₁ = a₂ := by rw [finsupp_eq_bideg a₁, finsupp_eq_bideg a₂, h0, h1]
    exact Prod.ext ha (add_left_cancel
      (ha ▸ (Finset.mem_antidiagonal.mp h₁).trans (Finset.mem_antidiagonal.mp h₂).symm))
  · intro ⟨p₁, q₁⟩ hmem
    simp only [Finset.mem_product, Finset.mem_range] at hmem
    refine ⟨(bideg p₁ q₁, bideg (p - p₁) (q - q₁)), ?_, by simp⟩
    rw [Finset.mem_antidiagonal, bideg_add, Nat.add_sub_cancel' (by omega),
      Nat.add_sub_cancel' (by omega)]
  · intro ⟨a, b⟩ hab
    have h := Finset.mem_antidiagonal.mp hab
    have h0 : b 0 = p - a 0 := by have := DFunLike.congr_fun h 0; simp at this; omega
    have h1 : b 1 = q - a 1 := by have := DFunLike.congr_fun h 1; simp at this; omega
    rw [← finsupp_eq_bideg a, finsupp_eq_bideg b, h0, h1]

/-- Truncated holomorphic matrix exponential $\sum_{k=0}^{N} \frac{1}{k!} Z^k u^k$ (`X 0` = $u$). -/
noncomputable def expTruncPoly {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin 2) ℂ) :=
  Matrix.of fun i j ↦ ∑ k ∈ Finset.range (N + 1),
    MvPolynomial.C ((k.factorial : ℂ)⁻¹ * (Z ^ k) i j) * MvPolynomial.X 0 ^ k

theorem expTruncPoly_def {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    expTruncPoly N Z = Matrix.of fun i j ↦ ∑ k ∈ Finset.range (N + 1),
      MvPolynomial.C ((k.factorial : ℂ)⁻¹ * (Z ^ k) i j) * MvPolynomial.X 0 ^ k := by rfl
@[simp] theorem expTruncPoly_apply {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    expTruncPoly N Z i j = ∑ k ∈ Finset.range (N + 1),
      MvPolynomial.C ((k.factorial : ℂ)⁻¹ * (Z ^ k) i j) * MvPolynomial.X 0 ^ k := by rfl

/-- Conjugate-transpose truncated matrix exponential $\sum_{k=0}^{N} \frac{1}{k!} ({}^T
\overline{Z^k}) v^k$ (`X 1` = $v$). -/
noncomputable def conjExpTruncPoly {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin 2) ℂ) :=
  Matrix.of fun i j ↦ ∑ k ∈ Finset.range (N + 1),
    MvPolynomial.C ((k.factorial : ℂ)⁻¹ * star ((Z ^ k) j i)) * MvPolynomial.X 1 ^ k

theorem conjExpTruncPoly_def {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    conjExpTruncPoly N Z = Matrix.of fun i j ↦ ∑ k ∈ Finset.range (N + 1),
      MvPolynomial.C ((k.factorial : ℂ)⁻¹ * star ((Z ^ k) j i)) * MvPolynomial.X 1 ^ k := by rfl
@[simp] theorem conjExpTruncPoly_apply {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) : conjExpTruncPoly N Z i j = ∑ k ∈ Finset.range (N + 1),
      MvPolynomial.C ((k.factorial : ℂ)⁻¹ * star ((Z ^ k) j i)) * MvPolynomial.X 1 ^ k := by rfl

/-- Formal Hermitian Gram matrix ${}^T \overline{\exp_N(Z)} \exp_N(Z)$. -/
noncomputable def gramExpPoly {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin 2) ℂ) := conjExpTruncPoly N Z * expTruncPoly N Z

theorem gramExpPoly_def {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    gramExpPoly N Z = conjExpTruncPoly N Z * expTruncPoly N Z := by rfl

/-- Leading $r \times r$ principal minor $\Delta_r({}^T \overline{\exp_N(Z)} \exp_N(Z))$. -/
noncomputable def leadingMinorGramPoly {m r : ℕ} (hr : r ≤ m) (N : ℕ)
    (Z : Matrix (Fin m) (Fin m) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ((gramExpPoly N Z).submatrix (Fin.castLE hr) (Fin.castLE hr)).det

theorem leadingMinorGramPoly_def {m r : ℕ} (hr : r ≤ m) (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    leadingMinorGramPoly hr N Z =
      ((gramExpPoly N Z).submatrix (Fin.castLE hr) (Fin.castLE hr)).det := by rfl

private noncomputable def conjSwapHom : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom.comp (MvPolynomial.map (starRingEnd ℂ))

private lemma coeff_conjSwapHom (f : MvPolynomial (Fin 2) ℂ) (p q : ℕ) :
    (conjSwapHom f).coeff (bideg q p) = star (f.coeff (bideg p q)) := by
  have hmap : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) (bideg p q) = bideg q p := by
    simp [bideg_def, Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_comm]
  change (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
    (MvPolynomial.map (starRingEnd ℂ) f)).coeff (bideg q p) = star (f.coeff (bideg p q))
  rw [← hmap, MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _), MvPolynomial.coeff_map]
  rfl

private lemma map_conjSwapHom_expTruncPoly {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    (expTruncPoly N Z).map conjSwapHom = (conjExpTruncPoly N Z)ᵀ := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Matrix.transpose_apply, expTruncPoly_apply, conjExpTruncPoly_apply,
    map_sum, map_mul, map_pow, conjSwapHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.map_C, MvPolynomial.rename_C, MvPolynomial.map_X,
    MvPolynomial.rename_X, Equiv.swap_apply_left, Complex.star_def, map_inv₀, map_natCast]

private lemma map_conjSwapHom_conjExpTruncPoly {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    (conjExpTruncPoly N Z).map conjSwapHom = (expTruncPoly N Z)ᵀ := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Matrix.transpose_apply, expTruncPoly_apply, conjExpTruncPoly_apply,
    map_sum, map_mul, map_pow, conjSwapHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.map_C, MvPolynomial.rename_C, MvPolynomial.map_X,
    MvPolynomial.rename_X, Equiv.swap_apply_right, Complex.star_def, map_inv₀, map_natCast,
    starRingEnd_self_apply]

private lemma pow_eq_zero_of_le {m M k : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ^ (M + 1) = 0) (hk : M + 1 ≤ k) : Z ^ k = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [pow_add, hZ, zero_mul]

/-- If $Z^{M+1} = 0$ and $M \le N$, then `expTruncPoly N Z` stabilizes at `expTruncPoly M Z`. -/
theorem expTruncPoly_eq_of_pow_eq_zero {m M N : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ^ (M + 1) = 0) (hMN : M ≤ N) : expTruncPoly N Z = expTruncPoly M Z := by
  refine Matrix.ext fun i j ↦ ?_; simp only [expTruncPoly_apply]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hMN)) fun k _ hk ↦ ?_).symm
  rw [pow_eq_zero_of_le hZ (Nat.not_lt.mp (by simpa [Finset.mem_range] using hk))]; simp

/-- If $Z^{M+1} = 0$ and $M \le N$, then `conjExpTruncPoly N Z` stabilizes at `M`. -/
theorem conjExpTruncPoly_eq_of_pow_eq_zero {m M N : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ^ (M + 1) = 0) (hMN : M ≤ N) : conjExpTruncPoly N Z = conjExpTruncPoly M Z := by
  have h := congrArg (fun A ↦ (A.map conjSwapHom)ᵀ) (expTruncPoly_eq_of_pow_eq_zero hZ hMN)
  simpa only [map_conjSwapHom_expTruncPoly, Matrix.transpose_transpose] using h

/-- If $Z^{M+1} = 0$ and $M \le N$, then `gramExpPoly N Z` stabilizes at `gramExpPoly M Z`. -/
theorem gramExpPoly_eq_of_pow_eq_zero {m M N : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ^ (M + 1) = 0) (hMN : M ≤ N) : gramExpPoly N Z = gramExpPoly M Z := by
  rw [gramExpPoly_def, gramExpPoly_def, expTruncPoly_eq_of_pow_eq_zero hZ hMN,
    conjExpTruncPoly_eq_of_pow_eq_zero hZ hMN]

/-- If $Z^{M+1} = 0$ and $M \le N$, then `leadingMinorGramPoly hr N Z` stabilizes at `M`. -/
theorem leadingMinorGramPoly_eq_of_pow_eq_zero {m r M N : ℕ} (hr : r ≤ m)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Z ^ (M + 1) = 0) (hMN : M ≤ N) :
    leadingMinorGramPoly hr N Z = leadingMinorGramPoly hr M Z := by
  rw [leadingMinorGramPoly_def, leadingMinorGramPoly_def, gramExpPoly_eq_of_pow_eq_zero hZ hMN]

/-- Hermitian conjugation symmetry of `leadingMinorGramPoly`: swapping holomorphic and
anti-holomorphic degrees conjugates the coefficient. -/
theorem coeff_bideg_leadingMinorGramPoly_swap {m r : ℕ} (hr : r ≤ m) (N : ℕ)
    (Z : Matrix (Fin m) (Fin m) ℂ) (p q : ℕ) :
    (leadingMinorGramPoly hr N Z).coeff (bideg q p) =
      star ((leadingMinorGramPoly hr N Z).coeff (bideg p q)) := by
  have hgram : (gramExpPoly N Z).map conjSwapHom = (gramExpPoly N Z)ᵀ := by
    have hmul : (conjExpTruncPoly N Z * expTruncPoly N Z).map conjSwapHom =
        (conjExpTruncPoly N Z).map conjSwapHom * (expTruncPoly N Z).map conjSwapHom :=
      Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, map_sum, map_mul]
    rw [gramExpPoly_def, hmul, map_conjSwapHom_conjExpTruncPoly, map_conjSwapHom_expTruncPoly,
      ← Matrix.transpose_mul]
  have hinv : conjSwapHom (leadingMinorGramPoly hr N Z) = leadingMinorGramPoly hr N Z := by
    rw [leadingMinorGramPoly_def, RingHom.map_det]
    have hsub : conjSwapHom.mapMatrix
        ((gramExpPoly N Z).submatrix (Fin.castLE hr) (Fin.castLE hr)) =
        ((gramExpPoly N Z).submatrix (Fin.castLE hr) (Fin.castLE hr))ᵀ :=
      Matrix.ext fun i j ↦ by
        simpa [RingHom.mapMatrix_apply] using
          congrFun (congrFun hgram (Fin.castLE hr i)) (Fin.castLE hr j)
    rw [hsub, Matrix.det_transpose]
  rw [← coeff_conjSwapHom, hinv]

/-! ### Section 2: Entry Bidegree Coefficients of `gramExpPoly` -/

private lemma coeff_bideg_C_mul_X_pow (c : ℂ) (v : Fin 2) (k p q : ℕ) :
    (MvPolynomial.C c * (MvPolynomial.X v) ^ k).coeff (bideg p q) =
      if Finsupp.single v k = bideg p q then c else 0 := by
  have hX : (MvPolynomial.X v : MvPolynomial (Fin 2) ℂ) ^ k =
      MvPolynomial.monomial (Finsupp.single v k) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  rw [hX, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]

theorem coeff_bideg_expTruncPoly {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) (p q : ℕ) :
    (expTruncPoly N Z i j).coeff (bideg p q) =
      if p ≤ N ∧ q = 0 then (p.factorial : ℂ)⁻¹ * (Z ^ p) i j else 0 := by
  rw [expTruncPoly_apply, MvPolynomial.coeff_sum]
  simp_rw [coeff_bideg_C_mul_X_pow,
    show ∀ k, Finsupp.single (0 : Fin 2) k = bideg p q ↔ k = p ∧ q = 0 from fun k ↦ by
      rw [show Finsupp.single (0 : Fin 2) k = bideg k 0 by simp [bideg_def], bideg_inj,
        eq_comm (a := 0)]]
  by_cases hq : q = 0
  · subst hq; simp only [and_true]
    by_cases hp : p ≤ N
    · simp only [hp, ↓reduceIte]
      rw [Finset.sum_eq_single p (fun k _ hne ↦ by simp [hne])
        (fun hm ↦ (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))).elim)]; simp
    · simp only [hp, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [show k ≠ p from fun h ↦ hp (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  · simp [hq]

theorem coeff_bideg_conjExpTruncPoly {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) (p q : ℕ) :
    (conjExpTruncPoly N Z i j).coeff (bideg p q) =
      if p = 0 ∧ q ≤ N then (q.factorial : ℂ)⁻¹ * star ((Z ^ q) j i) else 0 := by
  have heq : conjExpTruncPoly N Z i j = conjSwapHom (expTruncPoly N Z j i) := by
    simpa [Matrix.map_apply, Matrix.transpose_apply] using
      (congrFun (congrFun (map_conjSwapHom_expTruncPoly N Z) j) i).symm
  rw [heq, coeff_conjSwapHom, coeff_bideg_expTruncPoly]
  by_cases h : p = 0 ∧ q ≤ N
  · simp [h.1, h.2, star_mul']
  · have h' : ¬(q ≤ N ∧ p = 0) := fun ⟨hq, hp⟩ ↦ h ⟨hp, hq⟩
    simp [h, h']

/-- General bidegree-`(p, q)` entry coefficient of `gramExpPoly N Z`. -/
theorem coeff_bideg_gramExpPoly {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) (p q : ℕ) :
    (gramExpPoly N Z i j).coeff (bideg p q) =
      if p ≤ N ∧ q ≤ N then
        (q.factorial : ℂ)⁻¹ * (p.factorial : ℂ)⁻¹ *
          ∑ s : Fin m, star ((Z ^ q) s i) * (Z ^ p) s j
      else 0 := by
  rw [gramExpPoly_def, Matrix.mul_apply, MvPolynomial.coeff_sum]
  have hterm : ∀ s : Fin m, (conjExpTruncPoly N Z i s * expTruncPoly N Z s j).coeff (bideg p q) =
      if p ≤ N ∧ q ≤ N then
        (q.factorial : ℂ)⁻¹ * (p.factorial : ℂ)⁻¹ * (star ((Z ^ q) s i) * (Z ^ p) s j)
      else 0 := fun s ↦ by
    rw [coeff_mul_bideg, Finset.sum_eq_single 0
      (fun p₁ _ hp₁ ↦ Finset.sum_eq_zero fun q₁ _ ↦ by
        rw [coeff_bideg_conjExpTruncPoly]; simp [hp₁])
      (fun hm ↦ (hm (Finset.mem_range.mpr (Nat.succ_pos p))).elim),
      Finset.sum_eq_single q
        (fun q₁ hq₁ hne ↦ by
          have : q - q₁ ≠ 0 := by have := Finset.mem_range.mp hq₁; omega
          rw [coeff_bideg_expTruncPoly]; simp [this])
        (fun hm ↦ (hm (Finset.mem_range.mpr (Nat.lt_succ_self q))).elim)]
    simp only [Nat.sub_zero, Nat.sub_self, coeff_bideg_conjExpTruncPoly, coeff_bideg_expTruncPoly,
      true_and, and_true]
    by_cases hp : p ≤ N <;> by_cases hq : q ≤ N <;> simp [hp, hq]; ring
  simp_rw [hterm]
  by_cases h : p ≤ N ∧ q ≤ N <;> simp [h, Finset.mul_sum]

theorem coeff_bideg_zero_zero_gramExpPoly {m : ℕ} (N : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) : (gramExpPoly N Z i j).coeff (bideg 0 0) = if i = j then 1 else 0 := by
  rw [coeff_bideg_gramExpPoly]; simp [Matrix.one_apply, eq_comm]
theorem coeff_bideg_one_zero_gramExpPoly {m : ℕ} {N : ℕ} (hN : 1 ≤ N)
    (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    (gramExpPoly N Z i j).coeff (bideg 1 0) = Z i j := by
  rw [coeff_bideg_gramExpPoly]; simp [hN, Matrix.one_apply]
theorem coeff_bideg_zero_one_gramExpPoly {m : ℕ} {N : ℕ} (hN : 1 ≤ N)
    (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    (gramExpPoly N Z i j).coeff (bideg 0 1) = star (Z j i) := by
  rw [coeff_bideg_gramExpPoly]; simp [hN, Matrix.one_apply, eq_comm]
theorem coeff_bideg_one_one_gramExpPoly {m : ℕ} {N : ℕ} (hN : 1 ≤ N)
    (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    (gramExpPoly N Z i j).coeff (bideg 1 1) = ∑ s : Fin m, star (Z s i) * Z s j := by
  rw [coeff_bideg_gramExpPoly]; simp [hN]
theorem coeff_bideg_two_zero_gramExpPoly {m : ℕ} {N : ℕ} (hN : 2 ≤ N)
    (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    (gramExpPoly N Z i j).coeff (bideg 2 0) = (1 / 2 : ℂ) * (Z ^ 2) i j := by
  rw [coeff_bideg_gramExpPoly]; simp [hN, Matrix.one_apply, Nat.factorial]
theorem coeff_bideg_zero_two_gramExpPoly {m : ℕ} {N : ℕ} (hN : 2 ≤ N)
    (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    (gramExpPoly N Z i j).coeff (bideg 0 2) = (1 / 2 : ℂ) * star ((Z ^ 2) j i) := by
  rw [coeff_bideg_gramExpPoly]; simp [hN, Matrix.one_apply, Nat.factorial, eq_comm]
theorem coeff_bideg_one_two_gramExpPoly {m : ℕ} {N : ℕ} (hN : 2 ≤ N)
    (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    (gramExpPoly N Z i j).coeff (bideg 1 2) =
      (1 / 2 : ℂ) * ∑ s : Fin m, ∑ t : Fin m, star (Z s t) * star (Z t i) * Z s j := by
  rw [coeff_bideg_gramExpPoly]
  have h1 : 1 ≤ N := by omega
  simp only [h1, hN, and_self, ↓reduceIte, Nat.factorial, Nat.cast_mul, Nat.cast_one, mul_one,
    inv_one, one_div, pow_one, sq, Matrix.mul_apply, star_sum, star_mul', Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-! ### Section 3: Quadratic `(1, 1)` and Trinomial `(1, 2)` Determinant Expansions -/

private def bidegTot (d : Fin 2 →₀ ℕ) : ℕ := d 0 + d 1
private lemma bidegTot_add (a b : Fin 2 →₀ ℕ) : bidegTot (a + b) = bidegTot a + bidegTot b := by
  simp [bidegTot]; omega
private lemma eq_zero_of_bidegTot_eq_zero {d : Fin 2 →₀ ℕ} (hd : bidegTot d = 0) : d = 0 := by
  rw [finsupp_eq_bideg d]; unfold bidegTot at hd
  rw [show d 0 = 0 by omega, show d 1 = 0 by omega, bideg_zero_zero]
private lemma eq_bideg_one_of_bidegTot_eq_one {d : Fin 2 →₀ ℕ} (hd : bidegTot d = 1) :
    d = bideg 1 0 ∨ d = bideg 0 1 := by
  rw [finsupp_eq_bideg d]; unfold bidegTot at hd
  by_cases h0 : d 0 = 0
  · exact Or.inr (by rw [h0, show d 1 = 1 by omega])
  · exact Or.inl (by rw [show d 0 = 1 by omega, show d 1 = 0 by omega])
private lemma coeff_eq_zero_of_bidegTot_lt_one {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.coeff 0 = 0) {d : Fin 2 →₀ ℕ} (hd : bidegTot d < 1) : f.coeff d = 0 := by
  rw [eq_zero_of_bidegTot_eq_zero (d := d) (by omega), hf]

private lemma coeff_mul_eq_zero_of_lt {f g : MvPolynomial (Fin 2) ℂ} {wf wg : ℕ}
    (hf : ∀ d, bidegTot d < wf → f.coeff d = 0) (hg : ∀ d, bidegTot d < wg → g.coeff d = 0)
    {d : Fin 2 →₀ ℕ} (hd : bidegTot d < wf + wg) : (f * g).coeff d = 0 := by
  rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : bidegTot x.1 + bidegTot x.2 = bidegTot d := by
    rw [← bidegTot_add, Finset.mem_antidiagonal.mp hx]
  by_cases h1 : bidegTot x.1 < wf
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

private lemma coeff_prod_eq_zero_of_lt {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℂ) (w : ι → ℕ)
    (hf : ∀ i ∈ s, ∀ d, bidegTot d < w i → (f i).coeff d = 0)
    {d : Fin 2 →₀ ℕ} (hd : bidegTot d < ∑ i ∈ s, w i) : (∏ i ∈ s, f i).coeff d = 0 := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => simp at hd
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]; rw [Finset.sum_insert ha] at hd
    exact coeff_mul_eq_zero_of_lt (hf a (Finset.mem_insert_self a s))
      (fun _ hd' ↦ ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hd') hd

private lemma coeff_prod_eq_zero_of_gt {ι : Type*} (v : Fin 2) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℂ) (u : ι → ℕ)
    (hf : ∀ i ∈ s, ∀ d, u i < d v → (f i).coeff d = 0)
    {d : Fin 2 →₀ ℕ} (hd : ∑ i ∈ s, u i < d v) : (∏ i ∈ s, f i).coeff d = 0 := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.sum_empty] at hd
    simp [MvPolynomial.coeff_one, show (0 : Fin 2 →₀ ℕ) ≠ d from fun h ↦ by
      have := DFunLike.congr_fun h v; simp at this; omega]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.coeff_mul]; rw [Finset.sum_insert ha] at hd
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 v + x.2 v = d v := by
      simpa using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) v
    by_cases h1 : u a < x.1 v
    · rw [hf a (Finset.mem_insert_self a s) _ h1, zero_mul]
    · rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (by omega), mul_zero]

private lemma coeff_det_eq_zero_of_prod {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin 2) ℂ)) (d : Fin 2 →₀ ℕ)
    (h : ∀ σ : Equiv.Perm (Fin r), (∏ i : Fin r, A (σ i) i).coeff d = 0) : A.det.coeff d = 0 := by
  rw [Matrix.det_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul,
    show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp, MvPolynomial.coeff_C_mul, h σ, mul_zero]

private lemma coeff_prod_unit_diag {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℂ)
    (h0 : ∀ i ∈ s, (f i).coeff 0 = 1) (h10 : ∀ i ∈ s, (f i).coeff (bideg 1 0) = 0)
    (h01 : ∀ i ∈ s, (f i).coeff (bideg 0 1) = 0) :
    (∏ i ∈ s, f i).coeff 0 = 1 ∧ (∏ i ∈ s, f i).coeff (bideg 1 0) = 0 ∧
      (∏ i ∈ s, f i).coeff (bideg 0 1) = 0 ∧
      ∀ d, 1 ≤ bidegTot d → bidegTot d ≤ 3 → (∏ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp [MvPolynomial.coeff_one, show (0 : Fin 2 →₀ ℕ) ≠ bideg 1 0 from
      fun h ↦ by simpa using DFunLike.congr_fun h 0],
      by simp [MvPolynomial.coeff_one, show (0 : Fin 2 →₀ ℕ) ≠ bideg 0 1 from
      fun h ↦ by simpa using DFunLike.congr_fun h 1], fun d hd1 _ ↦ ?_⟩
    simp [MvPolynomial.coeff_one, show (0 : Fin 2 →₀ ℕ) ≠ d from fun h ↦ by
      subst h; simp [bidegTot] at hd1]
  | @insert a s ha ih =>
    have hfa0 := h0 a (Finset.mem_insert_self a s)
    have hfa10 := h10 a (Finset.mem_insert_self a s)
    have hfa01 := h01 a (Finset.mem_insert_self a s)
    obtain ⟨hP0, hP10, hP01, hPd⟩ := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h10 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h01 i (Finset.mem_insert_of_mem hi))
    have hmain : ∀ d, 1 ≤ bidegTot d → bidegTot d ≤ 3 →
        (∏ i ∈ insert a s, f i).coeff d = ∑ i ∈ insert a s, (f i).coeff d := by
      intro d hd1 hd3
      rw [Finset.prod_insert ha, Finset.sum_insert ha, MvPolynomial.coeff_mul]
      have hdne : d ≠ 0 := fun h ↦ by subst h; simp [bidegTot] at hd1
      have hmem : ({(0, d), (d, 0)} : Finset _) ⊆ Finset.antidiagonal d := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Finset.mem_antidiagonal]
      rw [← Finset.sum_subset hmem]
      · rw [Finset.sum_pair (fun h ↦ hdne (Prod.mk.inj h).1.symm), hfa0, one_mul, hP0, mul_one,
          hPd d hd1 hd3, add_comm]
      · intro ⟨x, y⟩ hx hnot
        have hsum : bidegTot x + bidegTot y = bidegTot d := by
          rw [← bidegTot_add, Finset.mem_antidiagonal.mp hx]
        have hx1 : bidegTot x ≠ 0 := fun h ↦ hnot <| by
          have h1 := eq_zero_of_bidegTot_eq_zero h
          simp [h1, show y = d by simpa [h1] using Finset.mem_antidiagonal.mp hx]
        have hx2 : bidegTot y ≠ 0 := fun h ↦ hnot <| by
          have h2 := eq_zero_of_bidegTot_eq_zero h
          simp [h2, show x = d by simpa [h2] using Finset.mem_antidiagonal.mp hx]
        by_cases h1 : bidegTot x = 1
        · rcases eq_bideg_one_of_bidegTot_eq_one h1 with h | h <;> simp [h, hfa10, hfa01]
        · rcases eq_bideg_one_of_bidegTot_eq_one (by omega : bidegTot y = 1) with h | h <;>
            simp [h, hP10, hP01]
    refine ⟨by rw [Finset.prod_insert ha, MvPolynomial.coeff_mul]; simp [hfa0, hP0], ?_, ?_, hmain⟩
    · rw [hmain (bideg 1 0) (by simp [bidegTot]) (by simp [bidegTot]), Finset.sum_insert ha,
        hfa10, zero_add]
      exact Finset.sum_eq_zero fun i hi ↦ h10 i (Finset.mem_insert_of_mem hi)
    · rw [hmain (bideg 0 1) (by simp [bidegTot]) (by simp [bidegTot]), Finset.sum_insert ha,
        hfa01, zero_add]
      exact Finset.sum_eq_zero fun i hi ↦ h01 i (Finset.mem_insert_of_mem hi)

private lemma coeff_mul_of_unit_diag {a b : MvPolynomial (Fin 2) ℂ} {wa : ℕ} (hwa : 2 ≤ wa)
    (ha : ∀ d, bidegTot d < wa → a.coeff d = 0)
    (hb0 : b.coeff 0 = 1) (hb10 : b.coeff (bideg 1 0) = 0) (hb01 : b.coeff (bideg 0 1) = 0)
    {d : Fin 2 →₀ ℕ} (hd : bidegTot d ≤ 3) : (a * b).coeff d = a.coeff d := by
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (d, 0)]
  · rw [hb0, mul_one]
  · intro ⟨x, y⟩ hx hne; dsimp only
    have hsum : bidegTot x + bidegTot y = bidegTot d := by
      rw [← bidegTot_add, Finset.mem_antidiagonal.mp hx]
    have hx2 : bidegTot y ≠ 0 := fun h ↦ hne <| by
      have h2 := eq_zero_of_bidegTot_eq_zero h
      exact Prod.ext (by simpa [h2] using Finset.mem_antidiagonal.mp hx) h2
    by_cases h1 : bidegTot y = 1
    · rcases eq_bideg_one_of_bidegTot_eq_one h1 with h | h <;> simp [h, hb10, hb01]
    · rw [ha x (by omega), zero_mul]
  · intro hm; exact (hm (by simp [Finset.mem_antidiagonal])).elim

private lemma coeff_mul_bideg_one_one {a b : MvPolynomial (Fin 2) ℂ}
    (ha0 : a.coeff 0 = 0) (hb0 : b.coeff 0 = 0) :
    (a * b).coeff (bideg 1 1) =
      a.coeff (bideg 1 0) * b.coeff (bideg 0 1) + a.coeff (bideg 0 1) * b.coeff (bideg 1 0) := by
  rw [coeff_mul_bideg]; simp [Finset.sum_range_succ, ha0, hb0]; ring

private lemma coeff_mul_bideg_one_two {a b : MvPolynomial (Fin 2) ℂ}
    (ha0 : a.coeff 0 = 0) (hb0 : b.coeff 0 = 0) :
    (a * b).coeff (bideg 1 2) =
      a.coeff (bideg 1 0) * b.coeff (bideg 0 2) + a.coeff (bideg 0 2) * b.coeff (bideg 1 0) +
      a.coeff (bideg 0 1) * b.coeff (bideg 1 1) + a.coeff (bideg 1 1) * b.coeff (bideg 0 1) := by
  rw [coeff_mul_bideg]; simp [Finset.sum_range_succ, ha0, hb0]; ring

private lemma coeff_mul_mul_bideg_one_two {a b c : MvPolynomial (Fin 2) ℂ}
    (ha0 : a.coeff 0 = 0) (hb0 : b.coeff 0 = 0) (hc0 : c.coeff 0 = 0) :
    (a * b * c).coeff (bideg 1 2) =
      a.coeff (bideg 1 0) * b.coeff (bideg 0 1) * c.coeff (bideg 0 1) +
      a.coeff (bideg 0 1) * b.coeff (bideg 1 0) * c.coeff (bideg 0 1) +
      a.coeff (bideg 0 1) * b.coeff (bideg 0 1) * c.coeff (bideg 1 0) := by
  simp only [coeff_mul_bideg, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
    Nat.sub_self, bideg_zero_zero, ha0, hb0, hc0, zero_mul, mul_zero, add_zero, zero_add]
  ring

private def cycle3 {r : ℕ} (a b c : Fin r) : Equiv.Perm (Fin r) := Equiv.swap a b * Equiv.swap b c

private lemma cycle3_apply_left {r : ℕ} {a b c : Fin r} (hab : a ≠ b) (hac : a ≠ c) :
    cycle3 a b c a = b := by simp [cycle3, Equiv.swap_apply_of_ne_of_ne hab hac]
private lemma cycle3_apply_mid {r : ℕ} {a b c : Fin r} (hbc : b ≠ c) (hac : a ≠ c) :
    cycle3 a b c b = c := by simp [cycle3, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
private lemma cycle3_apply_right {r : ℕ} (a b c : Fin r) : cycle3 a b c c = a := by simp [cycle3]
private lemma cycle3_apply_other {r : ℕ} {a b c x : Fin r}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) : cycle3 a b c x = x := by
  simp [cycle3, Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma support_cycle3 {r : ℕ} {a b c : Fin r} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (cycle3 a b c).support = {a, b, c} := by
  ext x; simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx; by_contra h; push Not at h; exact hx (cycle3_apply_other h.1 h.2.1 h.2.2)
  · rintro (rfl | rfl | rfl)
    · rw [cycle3_apply_left hab hac]; exact hab.symm
    · rw [cycle3_apply_mid hbc hac]; exact hbc.symm
    · rw [cycle3_apply_right]; exact hac

private lemma exists_cycle3_of_card_support_eq_three {r : ℕ} {σ : Equiv.Perm (Fin r)}
    (hσ : σ.support.card = 3) : ∃ a b c : Fin r, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ σ = cycle3 a b c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < σ.support.card)
  let b := σ a; let c := σ b
  have hab : a ≠ b := (Equiv.Perm.mem_support.mp ha).symm
  have hb : b ∈ σ.support := Equiv.Perm.apply_mem_support.mpr ha
  have hbc : b ≠ c := (Equiv.Perm.mem_support.mp hb).symm
  have hc : c ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hb
  have hac : a ≠ c := by
    intro h
    obtain ⟨d, hd, hdn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [Finset.card_pair hab, hσ]; omega : ({a, b} : Finset (Fin r)).card < σ.support.card)
    have hda : d ≠ a := fun h' ↦ hdn (by simp [h'])
    have hdb : d ≠ b := fun h' ↦ hdn (by simp [h'])
    have hsd : σ d ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hd
    have hsub4 : ({a, b, d, σ d} : Finset (Fin r)) ⊆ σ.support := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({a, b, d, σ d} : Finset (Fin r)).card = 4 := by
      simp [hab, hda.symm, hdb.symm, (Equiv.Perm.mem_support.mp hd).symm,
        show b ≠ σ d from fun h' ↦ hda (σ.injective h'.symm),
        show a ≠ σ d from fun h' ↦ hdb (σ.injective (h'.symm.trans h))]
    have := Finset.card_le_card hsub4; omega
  have hsupp : σ.support = {a, b, c} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) (by rw [hσ]; simp [hab, hbc, hac])).symm
  have hσc : σ c = a := by
    have hm : σ c ∈ ({a, b, c} : Finset (Fin r)) := hsupp ▸ Equiv.Perm.apply_mem_support.mpr hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · exact h1
    · exact (hac (σ.injective h2).symm).elim
    · exact (Equiv.Perm.mem_support.mp hc h3).elim
  refine ⟨a, b, c, hab, hbc, hac, Equiv.ext fun x ↦ ?_⟩
  by_cases hxa : x = a
  · subst hxa; rw [cycle3_apply_left hab hac]
  · by_cases hxb : x = b
    · subst hxb; rw [cycle3_apply_mid hbc hac]
    · by_cases hxc : x = c
      · subst hxc; rw [cycle3_apply_right, hσc]
      · rw [Equiv.Perm.notMem_support.mp (by rw [hsupp]; simp [hxa, hxb, hxc]),
          cycle3_apply_other hxa hxb hxc]

private lemma two_mul_sum_card_support_eq_two {r : ℕ} (F : Equiv.Perm (Fin r) → ℂ) :
    (2 : ℂ) * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ σ.support.card = 2), F σ =
      ∑ i : Fin r, ∑ j : Fin r, if i ≠ j then F (Equiv.swap i j) else 0 := by
  let S2 := Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ σ.support.card = 2)
  let P2 := Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 ≠ p.2)
  have hmaps : ∀ p ∈ P2, Equiv.swap p.1 p.2 ∈ S2 := fun p hp ↦ by
    simp only [P2, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [Equiv.Perm.support_swap hp, Finset.card_pair hp]
  rw [Finset.mul_sum]
  calc ∑ σ ∈ S2, (2 : ℂ) * F σ
      = ∑ σ ∈ S2, ∑ p ∈ P2.filter (fun p ↦ Equiv.swap p.1 p.2 = σ), F (Equiv.swap p.1 p.2) := by
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        obtain ⟨a, b, hab, rfl⟩ := Equiv.Perm.card_support_eq_two.mp (by simpa [S2] using hσ)
        have hset : P2.filter (fun p ↦ Equiv.swap p.1 p.2 = Equiv.swap a b) = {(a, b), (b, a)} := by
          ext ⟨i, j⟩
          simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hij, heq⟩
            have hsp : ({i, j} : Finset (Fin r)) = {a, b} := by
              rw [← Equiv.Perm.support_swap hij, heq, Equiv.Perm.support_swap hab]
            have hi : i ∈ ({a, b} : Finset (Fin r)) := hsp ▸ by simp
            have hj : j ∈ ({a, b} : Finset (Fin r)) := hsp ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hab, rfl⟩
            · exact ⟨hab.symm, Equiv.swap_comm _ _⟩
        rw [hset, Finset.sum_pair (fun h ↦ hab (Prod.mk.inj h).1), Equiv.swap_comm b a]; ring
    _ = ∑ p ∈ P2, F (Equiv.swap p.1 p.2) := Finset.sum_fiberwise_of_maps_to hmaps _
    _ = ∑ i : Fin r, ∑ j : Fin r, if i ≠ j then F (Equiv.swap i j) else 0 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]

private lemma three_mul_sum_card_support_eq_three {r : ℕ} (F : Equiv.Perm (Fin r) → ℂ) :
    (3 : ℂ) * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ σ.support.card = 3), F σ =
      ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r,
        if a ≠ b ∧ b ≠ c ∧ a ≠ c then F (cycle3 a b c) else 0 := by
  let S3 := Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ σ.support.card = 3)
  let P3 := Finset.univ.filter (fun p : Fin r × Fin r × Fin r ↦
    p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2)
  have hmaps : ∀ p ∈ P3, cycle3 p.1 p.2.1 p.2.2 ∈ S3 := fun p hp ↦ by
    simp only [P3, S3, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [support_cycle3 hp.1 hp.2.1 hp.2.2]; simp [hp.1, hp.2.1, hp.2.2]
  rw [Finset.mul_sum]
  calc ∑ σ ∈ S3, (3 : ℂ) * F σ
      = ∑ σ ∈ S3, ∑ p ∈ P3.filter (fun p ↦ cycle3 p.1 p.2.1 p.2.2 = σ),
          F (cycle3 p.1 p.2.1 p.2.2) := by
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := exists_cycle3_of_card_support_eq_three
          (by simpa [S3] using hσ)
        have hcyc1 : cycle3 b c a = cycle3 a b c := Equiv.ext fun x ↦ by
          simp only [cycle3, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
        have hcyc2 : cycle3 c a b = cycle3 a b c := Equiv.ext fun x ↦ by
          simp only [cycle3, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
        have hset : P3.filter (fun p ↦ cycle3 p.1 p.2.1 p.2.2 = cycle3 a b c) =
            {(a, b, c), (b, c, a), (c, a, b)} := by
          ext ⟨x, y, z⟩
          simp only [P3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hxy, hyz, hxz⟩, heq⟩
            have hxm : x ∈ ({a, b, c} : Finset (Fin r)) := by
              rw [← support_cycle3 hab hbc hac, ← heq, support_cycle3 hxy hyz hxz]; simp
            have hfx : cycle3 a b c x = y := by rw [← heq, cycle3_apply_left hxy hxz]
            have hfy : cycle3 a b c y = z := by rw [← heq, cycle3_apply_mid hyz hxz]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
            rcases hxm with rfl | rfl | rfl
            · rw [cycle3_apply_left hab hac] at hfx; subst hfx
              rw [cycle3_apply_mid hbc hac] at hfy; exact Or.inl ⟨rfl, rfl, hfy.symm⟩
            · rw [cycle3_apply_mid hbc hac] at hfx; subst hfx
              rw [cycle3_apply_right] at hfy; exact Or.inr (Or.inl ⟨rfl, rfl, hfy.symm⟩)
            · rw [cycle3_apply_right] at hfx; subst hfx
              rw [cycle3_apply_left hab hac] at hfy; exact Or.inr (Or.inr ⟨rfl, rfl, hfy.symm⟩)
          · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
            · exact ⟨⟨hab, hbc, hac⟩, rfl⟩
            · exact ⟨⟨hbc, hac.symm, hab.symm⟩, hcyc1⟩
            · exact ⟨⟨hac.symm, hab, hbc.symm⟩, hcyc2⟩
        rw [hset, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair (by simp [hbc]),
          hcyc1, hcyc2]; ring
    _ = ∑ p ∈ P3, F (cycle3 p.1 p.2.1 p.2.2) := Finset.sum_fiberwise_of_maps_to hmaps _
    _ = ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r,
          if a ≠ b ∧ b ≠ c ∧ a ≠ c then F (cycle3 a b c) else 0 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private lemma coeff_det_unit_diag_le_three {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin 2) ℂ))
    (hA0 : ∀ i j : Fin r, (A i j).coeff 0 = if i = j then 1 else 0)
    (hA10 : ∀ i : Fin r, (A i i).coeff (bideg 1 0) = 0)
    (hA01 : ∀ i : Fin r, (A i i).coeff (bideg 0 1) = 0)
    {d : Fin 2 →₀ ℕ} (hd1 : 1 ≤ bidegTot d) (hd3 : bidegTot d ≤ 3) :
    A.det.coeff d =
      (∑ i : Fin r, (A i i).coeff d) -
        (1 / 2 : ℂ) * (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then (A j i * A i j).coeff d else 0) +
        (1 / 3 : ℂ) * (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r,
          if a ≠ b ∧ b ≠ c ∧ a ≠ c then (A b a * A c b * A a c).coeff d else 0) := by
  let S2 := Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ σ.support.card = 2)
  let S3 := Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ σ.support.card = 3)
  have hgt3 : ∀ σ : Equiv.Perm (Fin r), 3 < σ.support.card →
      (∏ i : Fin r, A (σ i) i).coeff d = 0 := fun σ hcard ↦ by
    have hw : (∑ i : Fin r, if i ∈ σ.support then 1 else 0) = σ.support.card := by
      simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
    refine coeff_prod_eq_zero_of_lt Finset.univ (fun i ↦ A (σ i) i)
      (fun i ↦ if i ∈ σ.support then 1 else 0) (fun i _ d' hd' ↦ ?_) (by rw [hw]; omega)
    by_cases hi : i ∈ σ.support
    · simp only [hi, ↓reduceIte] at hd'
      exact coeff_eq_zero_of_bidegTot_lt_one (by rw [hA0]; simp [Equiv.Perm.mem_support.mp hi]) hd'
    · simp only [hi, ↓reduceIte] at hd'; omega
  have hdet : A.det.coeff d = (∏ i : Fin r, A i i).coeff d -
      (∑ σ ∈ S2, (∏ i : Fin r, A (σ i) i).coeff d) +
      (∑ σ ∈ S3, (∏ i : Fin r, A (σ i) i).coeff d) := by
    rw [Matrix.det_apply, MvPolynomial.coeff_sum]
    simp_rw [show ∀ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ • ∏ i : Fin r, A (σ i) i).coeff d =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin r, A (σ i) i).coeff d from fun σ ↦ by
      rw [Units.smul_def, zsmul_eq_mul,
        show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 2) ℂ) =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp, MvPolynomial.coeff_C_mul]]
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun σ : Equiv.Perm (Fin r) ↦ σ.support.card ≤ 3) Finset.univ)
      (fun σ _ hnot ↦ by rw [hgt3 σ (by simpa using hnot), mul_zero])]
    have hunion : Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ σ.support.card ≤ 3) =
        insert 1 (S2 ∪ S3) := by
      ext σ; simp only [S2, S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union]
      constructor
      · intro hle; have hne1 := Equiv.Perm.card_support_ne_one σ
        by_cases h0 : σ.support.card = 0
        · exact Or.inl (Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp h0))
        · by_cases h2 : σ.support.card = 2
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (by omega))
      · rintro (rfl | h2 | h3)
        · simp
        · omega
        · omega
    have hdisj : Disjoint S2 S3 := Finset.disjoint_left.mpr fun σ h2 h3 ↦ by
      simp only [S2, S3, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3; omega
    rw [hunion, Finset.sum_insert (by simp [S2, S3]), Finset.sum_union hdisj]
    simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    have hS2 : ∑ σ ∈ S2, ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin r, A (σ i) i).coeff d =
        -∑ σ ∈ S2, (∏ i : Fin r, A (σ i) i).coeff d := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      obtain ⟨a, b, hab, rfl⟩ := Equiv.Perm.card_support_eq_two.mp (by simpa [S2] using hσ)
      simp [Equiv.Perm.sign_swap hab]
    have hS3 : ∑ σ ∈ S3, ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin r, A (σ i) i).coeff d =
        ∑ σ ∈ S3, (∏ i : Fin r, A (σ i) i).coeff d := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      obtain ⟨a, b, c, hab, hbc, _, rfl⟩ :=
        exists_cycle3_of_card_support_eq_three (by simpa [S3] using hσ)
      simp [cycle3, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]
    rw [hS2, hS3]; ring
  have hI : (∏ i : Fin r, A i i).coeff d = ∑ i : Fin r, (A i i).coeff d :=
    (coeff_prod_unit_diag Finset.univ (fun i ↦ A i i) (fun i _ ↦ by simp [hA0])
      (fun i _ ↦ hA10 i) (fun i _ ↦ hA01 i)).2.2.2 d hd1 hd3
  have hS2_eq : ∑ σ ∈ S2, (∏ k : Fin r, A (σ k) k).coeff d =
      (1 / 2 : ℂ) * ∑ i : Fin r, ∑ j : Fin r, if i ≠ j then (A j i * A i j).coeff d else 0 := by
    have h2 := two_mul_sum_card_support_eq_two (fun σ ↦ (∏ k : Fin r, A (σ k) k).coeff d)
    have hsum : ∑ i : Fin r, ∑ j : Fin r,
        (if i ≠ j then (∏ k : Fin r, A (Equiv.swap i j k) k).coeff d else 0) =
      ∑ i : Fin r, ∑ j : Fin r, if i ≠ j then (A j i * A i j).coeff d else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · have hprod : ∏ k : Fin r, A (Equiv.swap i j k) k =
            (A j i * A i j) * ∏ k ∈ (Finset.univ.erase i).erase j, A k k := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
            ← mul_assoc]; simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
          congr 1; exact Finset.prod_congr rfl fun k hk ↦ by
            rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              (Finset.mem_erase.mp hk).1]
        rw [hprod]
        obtain ⟨hP0, hP10, hP01, _⟩ := coeff_prod_unit_diag ((Finset.univ.erase i).erase j)
          (fun k ↦ A k k) (fun k _ ↦ by simp [hA0]) (fun k _ ↦ hA10 k) (fun k _ ↦ hA01 k)
        exact coeff_mul_of_unit_diag (wa := 2) le_rfl (fun _ hd' ↦
          coeff_mul_eq_zero_of_lt (wf := 1) (wg := 1)
            (fun _ h ↦ coeff_eq_zero_of_bidegTot_lt_one (by rw [hA0]; simp [hij.symm]) h)
            (fun _ h ↦ coeff_eq_zero_of_bidegTot_lt_one (by rw [hA0]; simp [hij]) h) hd')
          hP0 hP10 hP01 hd3
      · rfl
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0); rw [h2, hsum]; ring
  have hS3_eq : ∑ σ ∈ S3, (∏ k : Fin r, A (σ k) k).coeff d =
      (1 / 3 : ℂ) * ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r,
        if a ≠ b ∧ b ≠ c ∧ a ≠ c then (A b a * A c b * A a c).coeff d else 0 := by
    have h3 := three_mul_sum_card_support_eq_three (fun σ ↦ (∏ k : Fin r, A (σ k) k).coeff d)
    have hsum : ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r,
        (if a ≠ b ∧ b ≠ c ∧ a ≠ c then (∏ k : Fin r, A (cycle3 a b c k) k).coeff d else 0) =
      ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r,
        if a ≠ b ∧ b ≠ c ∧ a ≠ c then (A b a * A c b * A a c).coeff d else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs with h
      · have hprod : ∏ k : Fin r, A (cycle3 a b c k) k =
            (A b a * A c b * A a c) * ∏ k ∈ ((Finset.univ.erase a).erase b).erase c, A k k := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h.1.symm, Finset.mem_univ b⟩),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h.2.1.symm,
              Finset.mem_erase.mpr ⟨h.2.2.symm, Finset.mem_univ c⟩⟩),
            cycle3_apply_left h.1 h.2.2, cycle3_apply_mid h.2.1 h.2.2, cycle3_apply_right,
            ← mul_assoc, ← mul_assoc]
          congr 1; exact Finset.prod_congr rfl fun k hk ↦ by
            rw [cycle3_apply_other
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
              (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
        rw [hprod]
        obtain ⟨hP0, hP10, hP01, _⟩ := coeff_prod_unit_diag
          (((Finset.univ.erase a).erase b).erase c) (fun k ↦ A k k)
          (fun k _ ↦ by simp [hA0]) (fun k _ ↦ hA10 k) (fun k _ ↦ hA01 k)
        exact coeff_mul_of_unit_diag (wa := 3) (by omega)
          (fun _ hd' ↦ coeff_mul_eq_zero_of_lt (wf := 2) (wg := 1)
            (fun _ hd'' ↦ coeff_mul_eq_zero_of_lt (wf := 1) (wg := 1)
              (fun _ h' ↦ coeff_eq_zero_of_bidegTot_lt_one (by rw [hA0]; simp [h.1.symm]) h')
              (fun _ h' ↦ coeff_eq_zero_of_bidegTot_lt_one (by rw [hA0]; simp [h.2.1.symm]) h')
              hd'')
            (fun _ h' ↦ coeff_eq_zero_of_bidegTot_lt_one (by rw [hA0]; simp [h.2.2]) h') hd')
          hP0 hP10 hP01 hd3
      · rfl
    apply mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0); rw [h3, hsum]; ring
  rw [hdet, hI, hS2_eq, hS3_eq]

private lemma coeff_leadingMinorGramPoly_le_three {m r N : ℕ} (hr : r ≤ m) (hN : 1 ≤ N)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hdiag : ∀ i : Fin m, i.val < r → Z i i = 0)
    {d : Fin 2 →₀ ℕ} (hd1 : 1 ≤ bidegTot d) (hd3 : bidegTot d ≤ 3) :
    (leadingMinorGramPoly hr N Z).coeff d =
      (∑ i : Fin r, (gramExpPoly N Z (Fin.castLE hr i) (Fin.castLE hr i)).coeff d) -
      (1 / 2 : ℂ) * (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then
        (gramExpPoly N Z (Fin.castLE hr j) (Fin.castLE hr i) *
          gramExpPoly N Z (Fin.castLE hr i) (Fin.castLE hr j)).coeff d else 0) +
      (1 / 3 : ℂ) * (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, if a ≠ b ∧ b ≠ c ∧ a ≠ c then
        (gramExpPoly N Z (Fin.castLE hr b) (Fin.castLE hr a) *
          gramExpPoly N Z (Fin.castLE hr c) (Fin.castLE hr b) *
          gramExpPoly N Z (Fin.castLE hr a) (Fin.castLE hr c)).coeff d else 0) :=
  coeff_det_unit_diag_le_three ((gramExpPoly N Z).submatrix (Fin.castLE hr) (Fin.castLE hr))
    (fun i j ↦ by
      simpa [Fin.ext_iff] using
        coeff_bideg_zero_zero_gramExpPoly N Z (Fin.castLE hr i) (Fin.castLE hr j))
    (fun i ↦ by
      simpa [hdiag (Fin.castLE hr i) i.isLt] using
        coeff_bideg_one_zero_gramExpPoly hN Z (Fin.castLE hr i) (Fin.castLE hr i))
    (fun i ↦ by
      simpa [hdiag (Fin.castLE hr i) i.isLt] using
        coeff_bideg_zero_one_gramExpPoly hN Z (Fin.castLE hr i) (Fin.castLE hr i))
    hd1 hd3

private lemma sum_fin_castLE {m r : ℕ} (hr : r ≤ m) (g : Fin m → ℂ) :
    (∑ i : Fin r, g (Fin.castLE hr i)) = ∑ i : Fin m, if i.val < r then g i else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ Fin.castLE hr i) (fun i _ ↦ by simp [Fin.is_lt])
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_fin_castLE₂ {m r : ℕ} (hr : r ≤ m) (g : Fin m → Fin m → ℂ) :
    (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then g (Fin.castLE hr i) (Fin.castLE hr j) else 0) =
      ∑ i : Fin m, ∑ j : Fin m, if i.val < r ∧ j.val < r ∧ i ≠ j then g i j else 0 := by
  simp_rw [show ∀ i j : Fin r, (i ≠ j) ↔ Fin.castLE hr i ≠ Fin.castLE hr j from
    fun _ _ ↦ by simp [Fin.ext_iff]]
  rw [sum_fin_castLE hr (fun i ↦ ∑ j : Fin r,
    if i ≠ Fin.castLE hr j then g i (Fin.castLE hr j) else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val < r
  · simp only [hi, true_and, ↓reduceIte, sum_fin_castLE hr (fun j ↦ if i ≠ j then g i j else 0)]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.val < r <;> simp [hj]
  · simp [hi]

private lemma sum_fin_castLE₃ {m r : ℕ} (hr : r ≤ m) (g : Fin m → Fin m → Fin m → ℂ) :
    (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, if a ≠ b ∧ b ≠ c ∧ a ≠ c then
      g (Fin.castLE hr a) (Fin.castLE hr b) (Fin.castLE hr c) else 0) =
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
      if a.val < r ∧ b.val < r ∧ c.val < r ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c then g a b c else 0 := by
  simp_rw [show ∀ a b : Fin r, (a ≠ b) ↔ Fin.castLE hr a ≠ Fin.castLE hr b from
    fun _ _ ↦ by simp [Fin.ext_iff]]
  rw [sum_fin_castLE hr (fun a ↦ ∑ b : Fin r, ∑ c : Fin r,
    if a ≠ Fin.castLE hr b ∧ Fin.castLE hr b ≠ Fin.castLE hr c ∧ a ≠ Fin.castLE hr c then
      g a (Fin.castLE hr b) (Fin.castLE hr c) else 0)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a.val < r
  · simp only [ha, true_and, ↓reduceIte, sum_fin_castLE hr (fun b ↦ ∑ c : Fin r,
      if a ≠ b ∧ b ≠ Fin.castLE hr c ∧ a ≠ Fin.castLE hr c then g a b (Fin.castLE hr c) else 0)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b.val < r
    · simp only [hb, true_and, ↓reduceIte,
        sum_fin_castLE hr (fun c ↦ if a ≠ b ∧ b ≠ c ∧ a ≠ c then g a b c else 0)]
      exact Finset.sum_congr rfl fun c _ ↦ by by_cases hc : c.val < r <;> simp [hc]
    · simp [hb]
  · simp [ha]

/-- Exact bidegree-`(1, 1)` coefficient of `leadingMinorGramPoly hr N Z` for any matrix `Z`
satisfying `Z i i = 0` for all `i.val < r`, any `r ≤ m`, and any `1 ≤ N`. -/
theorem coeff_bideg_one_one_leadingMinorGramPoly {m r N : ℕ} (hr : r ≤ m) (hN : 1 ≤ N)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hdiag : ∀ i : Fin m, i.val < r → Z i i = 0) :
    (leadingMinorGramPoly hr N Z).coeff (bideg 1 1) =
      ∑ i : Fin m, if i.val < r then
        ∑ s : Fin m, if r ≤ s.val then star (Z s i) * Z s i else 0
      else 0 := by
  have hG0 : ∀ i j : Fin r, i ≠ j →
      (gramExpPoly N Z (Fin.castLE hr i) (Fin.castLE hr j)).coeff 0 = 0 := fun i j hij ↦ by
    rw [← bideg_zero_zero, coeff_bideg_zero_zero_gramExpPoly]
    simp [show Fin.castLE hr i ≠ Fin.castLE hr j from fun h ↦ hij (Fin.castLE_injective hr h)]
  rw [coeff_leadingMinorGramPoly_le_three hr hN hdiag (by simp [bidegTot]) (by simp [bidegTot])]
  have h3zero : (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, if a ≠ b ∧ b ≠ c ∧ a ≠ c then
      (gramExpPoly N Z (Fin.castLE hr b) (Fin.castLE hr a) *
        gramExpPoly N Z (Fin.castLE hr c) (Fin.castLE hr b) *
        gramExpPoly N Z (Fin.castLE hr a) (Fin.castLE hr c)).coeff (bideg 1 1) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs with h
    · exact coeff_mul_eq_zero_of_lt (wf := 2) (wg := 1)
        (fun _ hd' ↦ coeff_mul_eq_zero_of_lt (wf := 1) (wg := 1)
          (fun _ h' ↦ coeff_eq_zero_of_bidegTot_lt_one (hG0 _ _ h.1.symm) h')
          (fun _ h' ↦ coeff_eq_zero_of_bidegTot_lt_one (hG0 _ _ h.2.1.symm) h') hd')
        (fun _ h' ↦ coeff_eq_zero_of_bidegTot_lt_one (hG0 _ _ h.2.2) h') (by simp [bidegTot])
    · rfl
  have h2eq : (1 / 2 : ℂ) * (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then
      (gramExpPoly N Z (Fin.castLE hr j) (Fin.castLE hr i) *
        gramExpPoly N Z (Fin.castLE hr i) (Fin.castLE hr j)).coeff (bideg 1 1) else 0) =
      ∑ i : Fin r, ∑ j : Fin r,
        star (Z (Fin.castLE hr j) (Fin.castLE hr i)) * Z (Fin.castLE hr j) (Fin.castLE hr i) := by
    have hpt : ∀ i j : Fin r, (if i ≠ j then
        (gramExpPoly N Z (Fin.castLE hr j) (Fin.castLE hr i) *
          gramExpPoly N Z (Fin.castLE hr i) (Fin.castLE hr j)).coeff (bideg 1 1) else 0) =
        star (Z (Fin.castLE hr j) (Fin.castLE hr i)) * Z (Fin.castLE hr j) (Fin.castLE hr i) +
        star (Z (Fin.castLE hr i) (Fin.castLE hr j)) * Z (Fin.castLE hr i) (Fin.castLE hr j) := by
      intro i j; by_cases hij : i = j
      · subst hij; simp [hdiag (Fin.castLE hr i) i.isLt]
      · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
        rw [coeff_mul_bideg_one_one (hG0 _ _ (Ne.symm hij)) (hG0 _ _ hij),
          coeff_bideg_one_zero_gramExpPoly hN, coeff_bideg_zero_one_gramExpPoly hN,
          coeff_bideg_zero_one_gramExpPoly hN, coeff_bideg_one_zero_gramExpPoly hN]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ star (Z (Fin.castLE hr i) (Fin.castLE hr j)) *
      Z (Fin.castLE hr i) (Fin.castLE hr j))]; ring
  rw [h3zero, mul_zero, add_zero, h2eq]
  simp_rw [coeff_bideg_one_one_gramExpPoly hN]
  rw [← Finset.sum_sub_distrib, sum_fin_castLE hr (fun i ↦
    (∑ s : Fin m, star (Z s i) * Z s i) -
      ∑ j : Fin r, star (Z (Fin.castLE hr j) i) * Z (Fin.castLE hr j) i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val < r
  · simp only [hi, ↓reduceIte, sum_fin_castLE hr (fun s ↦ star (Z s i) * Z s i),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s.val < r
    · simp [hs, show ¬ r ≤ s.val by omega]
    · simp [hs, show r ≤ s.val by omega]
  · simp [hi]

/-- Type (I) trinomial sum:
$\frac{1}{2} \sum_{i < r} \sum_{s, t} Z_{si} \overline{Z_{st}} \overline{Z_{ti}}$. -/
noncomputable def trinomialTypeI {m : ℕ} (r : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ i : Fin m, if i.val < r then
    ∑ s : Fin m, ∑ t : Fin m, Z s i * star (Z s t) * star (Z t i) else 0
theorem trinomialTypeI_def {m : ℕ} (r : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    trinomialTypeI r Z = (1 / 2 : ℂ) * ∑ i : Fin m, if i.val < r then
      ∑ s : Fin m, ∑ t : Fin m, Z s i * star (Z s t) * star (Z t i) else 0 := by rfl
/-- Type (II) trinomial sum:
$-\frac{1}{2} \sum_{i, j < r,\, i \ne j} \sum_{s} Z_{ij} \overline{Z_{is}} \overline{Z_{sj}}$. -/
noncomputable def trinomialTypeII {m : ℕ} (r : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  -(1 / 2 : ℂ) * ∑ i : Fin m, ∑ j : Fin m, if i.val < r ∧ j.val < r ∧ i ≠ j then
    ∑ s : Fin m, Z i j * star (Z i s) * star (Z s j) else 0
theorem trinomialTypeII_def {m : ℕ} (r : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    trinomialTypeII r Z = -(1 / 2 : ℂ) * ∑ i : Fin m, ∑ j : Fin m,
      if i.val < r ∧ j.val < r ∧ i ≠ j then
        ∑ s : Fin m, Z i j * star (Z i s) * star (Z s j) else 0 := by rfl
/-- Type (III) trinomial sum:
$-\sum_{i, j < r,\, i \ne j} \sum_{s} Z_{si} \overline{Z_{sj}} \overline{Z_{ji}}$. -/
def trinomialTypeIII {m : ℕ} (r : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  -∑ i : Fin m, ∑ j : Fin m, if i.val < r ∧ j.val < r ∧ i ≠ j then
    ∑ s : Fin m, Z s i * star (Z s j) * star (Z j i) else 0
theorem trinomialTypeIII_def {m : ℕ} (r : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    trinomialTypeIII r Z = -∑ i : Fin m, ∑ j : Fin m,
      if i.val < r ∧ j.val < r ∧ i ≠ j then
        ∑ s : Fin m, Z s i * star (Z s j) * star (Z j i) else 0 := by rfl
/-- Type (IV) trinomial sum:
$\sum_{a, b, c < r \text{ distinct}} Z_{ab} \overline{Z_{ac}} \overline{Z_{cb}}$. -/
def trinomialTypeIV {m : ℕ} (r : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
    if a.val < r ∧ b.val < r ∧ c.val < r ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c then
      Z a b * star (Z a c) * star (Z c b) else 0
theorem trinomialTypeIV_def {m : ℕ} (r : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    trinomialTypeIV r Z = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
      if a.val < r ∧ b.val < r ∧ c.val < r ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c then
        Z a b * star (Z a c) * star (Z c b) else 0 := by rfl

/-- Total bidegree-`(1, 2)` trinomial sum of the leading $r \times r$ Gram minor. -/
noncomputable def minorTrinomial12 {m : ℕ} (r : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  trinomialTypeI r Z + trinomialTypeII r Z + trinomialTypeIII r Z + trinomialTypeIV r Z
theorem minorTrinomial12_def {m : ℕ} (r : ℕ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    minorTrinomial12 r Z =
      trinomialTypeI r Z + trinomialTypeII r Z + trinomialTypeIII r Z + trinomialTypeIV r Z := by
  rfl

/-- Exact bidegree-`(1, 2)` trinomial formula for `leadingMinorGramPoly hr N Z` for every matrix
`Z` satisfying `Z i i = 0` for all `i.val < r`, all `r ≤ m`, and all `2 ≤ N`. -/
theorem coeff_bideg_one_two_leadingMinorGramPoly {m r N : ℕ} (hr : r ≤ m) (hN : 2 ≤ N)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hdiag : ∀ i : Fin m, i.val < r → Z i i = 0) :
    (leadingMinorGramPoly hr N Z).coeff (bideg 1 2) = minorTrinomial12 r Z := by
  have hN1 : 1 ≤ N := by omega
  have hG0 : ∀ i j : Fin r, i ≠ j →
      (gramExpPoly N Z (Fin.castLE hr i) (Fin.castLE hr j)).coeff 0 = 0 := fun i j hij ↦ by
    rw [← bideg_zero_zero, coeff_bideg_zero_zero_gramExpPoly]
    simp [show Fin.castLE hr i ≠ Fin.castLE hr j from fun h ↦ hij (Fin.castLE_injective hr h)]
  rw [coeff_leadingMinorGramPoly_le_three hr hN1 hdiag (by simp [bidegTot]) (by simp [bidegTot])]
  have hI : (∑ i : Fin r, (gramExpPoly N Z (Fin.castLE hr i) (Fin.castLE hr i)).coeff (bideg 1 2)) =
      trinomialTypeI r Z := by
    rw [trinomialTypeI_def, ← sum_fin_castLE hr (fun i ↦ ∑ s : Fin m, ∑ t : Fin m,
      Z s i * star (Z s t) * star (Z t i)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [coeff_bideg_one_two_gramExpPoly hN]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h23 : -(1 / 2 : ℂ) * (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then
      (gramExpPoly N Z (Fin.castLE hr j) (Fin.castLE hr i) *
        gramExpPoly N Z (Fin.castLE hr i) (Fin.castLE hr j)).coeff (bideg 1 2) else 0) =
      trinomialTypeII r Z + trinomialTypeIII r Z := by
    let gII : Fin m → Fin m → ℂ := fun i j ↦ ∑ s : Fin m, Z i j * star (Z i s) * star (Z s j)
    let gIII : Fin m → Fin m → ℂ := fun i j ↦ ∑ s : Fin m, Z s i * star (Z s j) * star (Z j i)
    have hpt : ∀ i j : Fin r, (if i ≠ j then
        (gramExpPoly N Z (Fin.castLE hr j) (Fin.castLE hr i) *
          gramExpPoly N Z (Fin.castLE hr i) (Fin.castLE hr j)).coeff (bideg 1 2) else 0) =
        (1 / 2 : ℂ) * (if j ≠ i then gII (Fin.castLE hr j) (Fin.castLE hr i) else 0) +
        (1 / 2 : ℂ) * (if i ≠ j then gII (Fin.castLE hr i) (Fin.castLE hr j) else 0) +
        (if j ≠ i then gIII (Fin.castLE hr j) (Fin.castLE hr i) else 0) +
        (if i ≠ j then gIII (Fin.castLE hr i) (Fin.castLE hr j) else 0) := by
      intro i j; by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [ne_eq, hij, hji, not_false_eq_true, ↓reduceIte, gII, gIII]
        rw [coeff_mul_bideg_one_two (hG0 _ _ hji) (hG0 _ _ hij),
          coeff_bideg_one_zero_gramExpPoly hN1, coeff_bideg_zero_two_gramExpPoly hN,
          coeff_bideg_zero_two_gramExpPoly hN, coeff_bideg_one_zero_gramExpPoly hN1,
          coeff_bideg_zero_one_gramExpPoly hN1, coeff_bideg_one_one_gramExpPoly hN1,
          coeff_bideg_one_one_gramExpPoly hN1, coeff_bideg_zero_one_gramExpPoly hN1]
        simp only [sq, Matrix.mul_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j : Fin r ↦
          if j ≠ i then gII (Fin.castLE hr j) (Fin.castLE hr i) else 0),
      Finset.sum_comm (f := fun i j : Fin r ↦
          if j ≠ i then gIII (Fin.castLE hr j) (Fin.castLE hr i) else 0),
      sum_fin_castLE₂ hr gII, sum_fin_castLE₂ hr gIII, trinomialTypeII_def, trinomialTypeIII_def]
    simp only [gII, gIII]; ring
  have hIV : (1 / 3 : ℂ) * (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, if a ≠ b ∧ b ≠ c ∧ a ≠ c then
      (gramExpPoly N Z (Fin.castLE hr b) (Fin.castLE hr a) *
        gramExpPoly N Z (Fin.castLE hr c) (Fin.castLE hr b) *
        gramExpPoly N Z (Fin.castLE hr a) (Fin.castLE hr c)).coeff (bideg 1 2) else 0) =
      trinomialTypeIV r Z := by
    let gIV : Fin m → Fin m → Fin m → ℂ := fun a b c ↦ Z a b * star (Z a c) * star (Z c b)
    let fIV : Fin r → Fin r → Fin r → ℂ := fun a b c ↦
      if a ≠ b ∧ b ≠ c ∧ a ≠ c then gIV (Fin.castLE hr a) (Fin.castLE hr b) (Fin.castLE hr c) else 0
    have hpt : ∀ a b c : Fin r, (if a ≠ b ∧ b ≠ c ∧ a ≠ c then
        (gramExpPoly N Z (Fin.castLE hr b) (Fin.castLE hr a) *
          gramExpPoly N Z (Fin.castLE hr c) (Fin.castLE hr b) *
          gramExpPoly N Z (Fin.castLE hr a) (Fin.castLE hr c)).coeff (bideg 1 2) else 0) =
        fIV b a c + fIV c b a + fIV a c b := by
      intro a b c; by_cases h : a ≠ b ∧ b ≠ c ∧ a ≠ c
      · have h1 : b ≠ a ∧ a ≠ c ∧ b ≠ c := ⟨h.1.symm, h.2.2, h.2.1⟩
        have h2 : c ≠ b ∧ b ≠ a ∧ c ≠ a := ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩
        have h3 : a ≠ c ∧ c ≠ b ∧ a ≠ b := ⟨h.2.2, h.2.1.symm, h.1⟩
        dsimp only [fIV, gIV]
        rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3,
          coeff_mul_mul_bideg_one_two (hG0 _ _ h.1.symm) (hG0 _ _ h.2.1.symm) (hG0 _ _ h.2.2),
          coeff_bideg_one_zero_gramExpPoly hN1, coeff_bideg_zero_one_gramExpPoly hN1,
          coeff_bideg_zero_one_gramExpPoly hN1, coeff_bideg_zero_one_gramExpPoly hN1,
          coeff_bideg_one_zero_gramExpPoly hN1, coeff_bideg_one_zero_gramExpPoly hN1]; ring
      · have h1 : ¬ (b ≠ a ∧ a ≠ c ∧ b ≠ c) := fun h' ↦ h ⟨h'.1.symm, h'.2.2, h'.2.1⟩
        have h2 : ¬ (c ≠ b ∧ b ≠ a ∧ c ≠ a) := fun h' ↦ h ⟨h'.2.1.symm, h'.1.symm, h'.2.2.symm⟩
        have h3 : ¬ (a ≠ c ∧ c ≠ b ∧ a ≠ b) := fun h' ↦ h ⟨h'.2.2, h'.2.1.symm, h'.1⟩
        dsimp only [fIV]; simp [h, h1, h2, h3]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hs1 : (∑ a, ∑ b, ∑ c, fIV b a c) = ∑ a, ∑ b, ∑ c, fIV a b c := Finset.sum_comm
    have hs3 : (∑ a, ∑ b, ∑ c, fIV a c b) = ∑ a, ∑ b, ∑ c, fIV a b c :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hs2 : (∑ a, ∑ b, ∑ c, fIV c b a) = ∑ a, ∑ b, ∑ c, fIV a b c :=
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans Finset.sum_comm
    rw [hs1, hs2, hs3, trinomialTypeIV_def, ← sum_fin_castLE₃ hr gIV]; simp only [fIV]; ring
  rw [hI, minorTrinomial12_def,
    show ∀ x y z : ℂ, x - (1 / 2 : ℂ) * y + z = x + (-(1 / 2 : ℂ) * y) + z from fun _ _ _ ↦ by ring,
    h23, hIV]; ring

/-- If the upper-left $r \times r$ block of `Z` vanishes, then `trinomialTypeII r Z = 0`. -/
theorem trinomialTypeII_eq_zero_of_upperLeft_eq_zero {m r : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hUL : ∀ i j : Fin m, i.val < r → j.val < r → Z i j = 0) : trinomialTypeII r Z = 0 := by
  rw [trinomialTypeII_def, Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    split_ifs with h <;> simp_all, mul_zero]

/-- If the upper-left $r \times r$ block of `Z` vanishes, then `trinomialTypeIII r Z = 0`. -/
theorem trinomialTypeIII_eq_zero_of_upperLeft_eq_zero {m r : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hUL : ∀ i j : Fin m, i.val < r → j.val < r → Z i j = 0) : trinomialTypeIII r Z = 0 := by
  rw [trinomialTypeIII_def, Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    split_ifs with h <;> simp_all, neg_zero]

/-- If the upper-left $r \times r$ block of `Z` vanishes, then `trinomialTypeIV r Z = 0`. -/
theorem trinomialTypeIV_eq_zero_of_upperLeft_eq_zero {m r : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hUL : ∀ i j : Fin m, i.val < r → j.val < r → Z i j = 0) : trinomialTypeIV r Z = 0 := by
  rw [trinomialTypeIV_def]
  exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ by
    split_ifs with h <;> simp_all

/-- Upper-left $r \times r$ block vanishing reduces `minorTrinomial12 r Z` to `trinomialTypeI`. -/
theorem minorTrinomial12_eq_trinomialTypeI_of_upperLeft_eq_zero {m r : ℕ}
    {Z : Matrix (Fin m) (Fin m) ℂ} (hUL : ∀ i j : Fin m, i.val < r → j.val < r → Z i j = 0) :
    minorTrinomial12 r Z = trinomialTypeI r Z := by
  rw [minorTrinomial12_def, trinomialTypeII_eq_zero_of_upperLeft_eq_zero hUL,
    trinomialTypeIII_eq_zero_of_upperLeft_eq_zero hUL,
    trinomialTypeIV_eq_zero_of_upperLeft_eq_zero hUL]; ring

/-- Block-diagonal reduction for `minorTrinomial12`: if `Z` has zero upper-right and lower-left
blocks relative to `d ≤ m` and `r ≤ d`, then `minorTrinomial12 r Z` equals `minorTrinomial12 r`
of the upper-left `d × d` submatrix. -/
theorem minorTrinomial12_blockDiag_eq {m d r : ℕ} (hd : d ≤ m) (hrd : r ≤ d)
    {Z : Matrix (Fin m) (Fin m) ℂ}
    (hUR : ∀ i j : Fin m, i.val < d → d ≤ j.val → Z i j = 0)
    (hLL : ∀ i j : Fin m, d ≤ i.val → j.val < d → Z i j = 0) :
    minorTrinomial12 r Z =
      minorTrinomial12 r (Z.submatrix (Fin.castLE hd) (Fin.castLE hd)) := by
  have hrm : r ≤ m := le_trans hrd hd
  have hI : trinomialTypeI r Z =
      trinomialTypeI r (Z.submatrix (Fin.castLE hd) (Fin.castLE hd)) := by
    rw [trinomialTypeI_def, trinomialTypeI_def, ← sum_fin_castLE hrm, ← sum_fin_castLE hrd]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hid : (Fin.castLE hrm i).val < d := lt_of_lt_of_le i.is_lt hrd
    symm; simp only [Matrix.submatrix_apply, Fin.castLE_castLE]
    rw [sum_fin_castLE hd (fun s ↦ ∑ t : Fin d, Z s (Fin.castLE hrm i) *
      star (Z s (Fin.castLE hd t)) * star (Z (Fin.castLE hd t) (Fin.castLE hrm i)))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s.val < d
    · simp only [hs, ↓reduceIte, sum_fin_castLE hd (fun t ↦ Z s (Fin.castLE hrm i) *
        star (Z s t) * star (Z t (Fin.castLE hrm i)))]
      exact Finset.sum_congr rfl fun t _ ↦ by
        by_cases ht : t.val < d
        · simp [ht]
        · simp [ht, hLL t (Fin.castLE hrm i) (by omega) hid]
    · simp only [hs, ↓reduceIte]
      exact (Finset.sum_eq_zero fun t _ ↦ by simp [hLL s (Fin.castLE hrm i) (by omega) hid]).symm
  have hII : trinomialTypeII r Z =
      trinomialTypeII r (Z.submatrix (Fin.castLE hd) (Fin.castLE hd)) := by
    rw [trinomialTypeII_def, trinomialTypeII_def, ← sum_fin_castLE₂ hrm, ← sum_fin_castLE₂ hrd]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    split_ifs with hij
    · have hid : (Fin.castLE hrm i).val < d := lt_of_lt_of_le i.is_lt hrd
      symm; simp only [Matrix.submatrix_apply, Fin.castLE_castLE]
      rw [sum_fin_castLE hd (fun s ↦ Z (Fin.castLE hrm i) (Fin.castLE hrm j) *
        star (Z (Fin.castLE hrm i) s) * star (Z s (Fin.castLE hrm j)))]
      exact Finset.sum_congr rfl fun s _ ↦ by
        by_cases hs : s.val < d
        · simp [hs]
        · simp [hs, hUR (Fin.castLE hrm i) s hid (by omega)]
    · rfl
  have hIII : trinomialTypeIII r Z =
      trinomialTypeIII r (Z.submatrix (Fin.castLE hd) (Fin.castLE hd)) := by
    rw [trinomialTypeIII_def, trinomialTypeIII_def, ← sum_fin_castLE₂ hrm, ← sum_fin_castLE₂ hrd]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    split_ifs with hij
    · have hid : (Fin.castLE hrm i).val < d := lt_of_lt_of_le i.is_lt hrd
      symm; simp only [Matrix.submatrix_apply, Fin.castLE_castLE]
      rw [sum_fin_castLE hd (fun s ↦ Z s (Fin.castLE hrm i) * star (Z s (Fin.castLE hrm j)) *
        star (Z (Fin.castLE hrm j) (Fin.castLE hrm i)))]
      exact Finset.sum_congr rfl fun s _ ↦ by
        by_cases hs : s.val < d
        · simp [hs]
        · simp [hs, hLL s (Fin.castLE hrm i) (by omega) hid]
    · rfl
  have hIV : trinomialTypeIV r Z =
      trinomialTypeIV r (Z.submatrix (Fin.castLE hd) (Fin.castLE hd)) := by
    rw [trinomialTypeIV_def, trinomialTypeIV_def, ← sum_fin_castLE₃ hrm, ← sum_fin_castLE₃ hrd]
    simp [Matrix.submatrix_apply, Fin.castLE_castLE]
  rw [minorTrinomial12_def, minorTrinomial12_def, hI, hII, hIII, hIV]

/-! ### Section 4: Cauchy–Binet Plücker Formula, Diastasis, and Higher Forbidden Monomials -/

private def leadingPluckerIdx {m r : ℕ} (hr : r ≤ m) : PluckerIdx m r :=
  ⟨Finset.univ.image (Fin.castLE hr), by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hr), Finset.card_fin]⟩

private lemma leadingPluckerIdx_emb {m r : ℕ} (hr : r ≤ m) :
    ((leadingPluckerIdx hr).emb : Fin r → Fin m) = Fin.castLE hr := by
  have heq : Fin.castLEOrderEmb hr = (leadingPluckerIdx hr).emb :=
    Finset.orderEmbOfFin_unique' (leadingPluckerIdx hr).2 fun i ↦ by simp [leadingPluckerIdx]
  rw [← heq, Fin.coe_castLEOrderEmb]

private lemma eq_leadingPluckerIdx_of_lt {m r : ℕ} (hr : r ≤ m) {K : PluckerIdx m r}
    (hlt : ∀ a : Fin r, (K.emb a).val < r) : K = leadingPluckerIdx hr := by
  apply Subtype.ext
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [K.2, (leadingPluckerIdx hr).2])
  obtain ⟨a, rfl⟩ : x ∈ Set.range K.emb := by rw [PluckerIdx.range_emb]; exact hx
  exact Finset.mem_image.mpr ⟨⟨(K.emb a).val, hlt a⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Cauchy–Binet Plücker expansion of `leadingMinorGramPoly` via `compoundMatrix_mul`. -/
theorem leadingMinorGramPoly_eq_sum_plucker {m r : ℕ} (hr : r ≤ m) (N : ℕ)
    (Z : Matrix (Fin m) (Fin m) ℂ) :
    leadingMinorGramPoly hr N Z =
      ∑ K : PluckerIdx m r,
        ((conjExpTruncPoly N Z).submatrix (Fin.castLE hr) K.emb).det *
          ((expTruncPoly N Z).submatrix K.emb (Fin.castLE hr)).det := by
  let I₀ := leadingPluckerIdx hr
  have hI₀ : (I₀.emb : Fin r → Fin m) = Fin.castLE hr := leadingPluckerIdx_emb hr
  have hcb := congrFun (congrFun (compoundMatrix_mul r (conjExpTruncPoly N Z)
    (expTruncPoly N Z)) I₀) I₀
  rw [Matrix.mul_apply] at hcb
  change ((conjExpTruncPoly N Z * expTruncPoly N Z).submatrix I₀.emb I₀.emb).det =
    ∑ K : PluckerIdx m r, ((conjExpTruncPoly N Z).submatrix I₀.emb K.emb).det *
      ((expTruncPoly N Z).submatrix K.emb I₀.emb).det at hcb
  simpa [leadingMinorGramPoly_def, gramExpPoly_def, hI₀] using hcb

private lemma coeff_bideg_leadingMinorGramPoly_eq_sum_plucker {m r : ℕ} (hr : r ≤ m) (N : ℕ)
    (Z : Matrix (Fin m) (Fin m) ℂ) (p q : ℕ) :
    (leadingMinorGramPoly hr N Z).coeff (bideg p q) =
      ∑ K : PluckerIdx m r,
        star ((((expTruncPoly N Z).submatrix K.emb (Fin.castLE hr)).det).coeff (bideg q 0)) *
          (((expTruncPoly N Z).submatrix K.emb (Fin.castLE hr)).det).coeff (bideg p 0) := by
  rw [leadingMinorGramPoly_eq_sum_plucker, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  let P := ((expTruncPoly N Z).submatrix K.emb (Fin.castLE hr)).det
  let Q := ((conjExpTruncPoly N Z).submatrix (Fin.castLE hr) K.emb).det
  have hQ : Q = conjSwapHom P := by
    rw [show P = ((expTruncPoly N Z).submatrix K.emb (Fin.castLE hr)).det from rfl,
      RingHom.map_det]
    have hsub : conjSwapHom.mapMatrix ((expTruncPoly N Z).submatrix K.emb (Fin.castLE hr)) =
        ((conjExpTruncPoly N Z).submatrix (Fin.castLE hr) K.emb)ᵀ :=
      Matrix.ext fun i j ↦ by
        simpa [RingHom.mapMatrix_apply] using
          congrFun (congrFun (map_conjSwapHom_expTruncPoly N Z) (K.emb i)) (Fin.castLE hr j)
    rw [hsub, Matrix.det_transpose]
  have hP0 : ∀ p' q', q' ≠ 0 → P.coeff (bideg p' q') = 0 := fun p' q' hq' ↦
    coeff_det_eq_zero_of_prod _ _ fun σ ↦ coeff_prod_eq_zero_of_gt 1 Finset.univ _ (fun _ ↦ 0)
      (fun i _ d' hd' ↦ by
        rw [finsupp_eq_bideg d', Matrix.submatrix_apply, coeff_bideg_expTruncPoly]
        simp [show d' 1 ≠ 0 by omega])
      (by simp; omega)
  have hQ0 : ∀ p' q', p' ≠ 0 → Q.coeff (bideg p' q') = 0 := fun p' q' hp' ↦ by
    rw [hQ, coeff_conjSwapHom, hP0 q' p' hp', star_zero]
  change (Q * P).coeff (bideg p q) = star (P.coeff (bideg q 0)) * P.coeff (bideg p 0)
  rw [coeff_mul_bideg,
    Finset.sum_eq_single 0 (fun p₁ _ hp₁ ↦ Finset.sum_eq_zero fun q₁ _ ↦ by
      rw [hQ0 p₁ q₁ hp₁, zero_mul]) (fun hm ↦ (hm (Finset.mem_range.mpr (Nat.succ_pos p))).elim),
    Finset.sum_eq_single q (fun q₁ hq₁ hne ↦ by
      rw [hP0 (p - 0) (q - q₁) (by have := Finset.mem_range.mp hq₁; omega), mul_zero])
      (fun hm ↦ (hm (Finset.mem_range.mpr (Nat.lt_succ_self q))).elim)]
  simp [hQ, coeff_conjSwapHom]

private lemma pow_upperBlock_zero_of_tri {m r : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hUR : ∀ i j : Fin m, i.val < r → r ≤ j.val → Z i j = 0)
    (hUL_tri : ∀ i j : Fin m, i.val < r → j.val < r → i.val ≤ j.val → Z i j = 0) (k : ℕ) :
    (∀ i j : Fin m, i.val < r → r ≤ j.val → (Z ^ k) i j = 0) ∧
    (k ≠ 0 → ∀ i j : Fin m, i.val < r → j.val < r → i.val ≤ j.val → (Z ^ k) i j = 0) := by
  induction k with
  | zero =>
    exact ⟨fun i j hi hj ↦ by simp [show i ≠ j from fun h ↦ by subst h; omega],
      fun h ↦ (h rfl).elim⟩
  | succ k ih =>
    have hUR' : ∀ i j : Fin m, i.val < r → r ≤ j.val → (Z ^ (k + 1)) i j = 0 := fun i j hi hj ↦ by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases ht : t.val < r
      · rw [hUR t j ht hj, mul_zero]
      · rw [ih.1 i t hi (by omega), zero_mul]
    refine ⟨hUR', fun _ i j hi hj hij ↦ ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases ht : t.val < r
    · by_cases hit : i.val ≤ t.val
      · cases k with
        | zero =>
          by_cases h : i = t
          · subst h; rw [pow_zero, Matrix.one_apply_eq, one_mul, hUL_tri i j hi hj hij]
          · rw [pow_zero, Matrix.one_apply_ne h, zero_mul]
        | succ k' => rw [ih.2 (Nat.succ_ne_zero k') i t hi ht hit, zero_mul]
      · rw [hUL_tri t j ht hj (by omega), mul_zero]
    · rw [ih.1 i t hi (by omega), zero_mul]

private lemma det_expTruncPoly_leading_eq_one {m r : ℕ} (hr : r ≤ m) (N : ℕ)
    {Z : Matrix (Fin m) (Fin m) ℂ}
    (hUR : ∀ i j : Fin m, i.val < r → r ≤ j.val → Z i j = 0)
    (hUL_tri : ∀ i j : Fin m, i.val < r → j.val < r → i.val ≤ j.val → Z i j = 0) :
    ((expTruncPoly N Z).submatrix (Fin.castLE hr) (Fin.castLE hr)).det = 1 := by
  have hlt : ((expTruncPoly N Z).submatrix (Fin.castLE hr) (Fin.castLE hr)).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp only [Matrix.submatrix_apply, expTruncPoly_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k with
    | zero => simp [ne_of_lt hij']
    | succ k' =>
      rw [(pow_upperBlock_zero_of_tri hUR hUL_tri (k' + 1)).2 (Nat.succ_ne_zero k')
        (Fin.castLE hr i) (Fin.castLE hr j) i.is_lt j.is_lt (le_of_lt hij')]; simp
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp only [Matrix.submatrix_apply, expTruncPoly_apply]
  rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by
    rw [(pow_upperBlock_zero_of_tri hUR hUL_tri k).2 hk (Fin.castLE hr i) (Fin.castLE hr i)
      i.is_lt i.is_lt le_rfl]; simp)
    (fun hm ↦ (hm (Finset.mem_range.mpr (Nat.succ_pos N))).elim)]
  simp

private lemma coeff_bideg_right_zero_leadingMinorGramPoly {m r : ℕ} (hr : r ≤ m) (N : ℕ)
    {Z : Matrix (Fin m) (Fin m) ℂ}
    (hUR : ∀ i j : Fin m, i.val < r → r ≤ j.val → Z i j = 0)
    (hUL_tri : ∀ i j : Fin m, i.val < r → j.val < r → i.val ≤ j.val → Z i j = 0) (p : ℕ) :
    (leadingMinorGramPoly hr N Z).coeff (bideg p 0) =
      (1 : MvPolynomial (Fin 2) ℂ).coeff (bideg p 0) := by
  rw [coeff_bideg_leadingMinorGramPoly_eq_sum_plucker,
    Finset.sum_eq_single (leadingPluckerIdx hr) ?_ (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  · rw [leadingPluckerIdx_emb hr, det_expTruncPoly_leading_eq_one hr N hUR hUL_tri]; simp
  · intro K _ hK
    have hex : ∃ a : Fin r, r ≤ (K.emb a).val := by
      by_contra hall; push Not at hall; exact hK (eq_leadingPluckerIdx_of_lt hr hall)
    obtain ⟨a, ha⟩ := hex
    have h0 : (((expTruncPoly N Z).submatrix K.emb (Fin.castLE hr)).det).coeff (bideg 0 0) = 0 := by
      refine coeff_det_eq_zero_of_prod _ _ fun σ ↦ coeff_prod_eq_zero_of_lt Finset.univ _
        (fun i ↦ if σ i = a then 1 else 0) (fun i _ d' hd' ↦ ?_) ?_
      · by_cases hi : σ i = a
        · simp only [hi, ↓reduceIte] at hd'
          refine coeff_eq_zero_of_bidegTot_lt_one ?_ hd'
          rw [Matrix.submatrix_apply, hi, ← bideg_zero_zero, coeff_bideg_expTruncPoly]
          simp [show K.emb a ≠ Fin.castLE hr i from fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega]
        · simp only [hi, ↓reduceIte] at hd'; omega
      · simp only [bidegTot, bideg_apply_zero, bideg_apply_one, add_zero]
        have hcard : 0 < (Finset.univ.filter (fun i : Fin r ↦ σ i = a)).card :=
          Finset.card_pos.mpr ⟨σ.symm a, by simp⟩
        simpa using hcard
    rw [h0, star_zero, zero_mul]

/-- Constant term of `leadingMinorGramPoly` under upper-right and upper-left triangular vanishing:
`(leadingMinorGramPoly hr N Z).coeff (bideg 0 0) = 1`. -/
theorem coeff_bideg_zero_zero_leadingMinorGramPoly {m r : ℕ} (hr : r ≤ m) (N : ℕ)
    {Z : Matrix (Fin m) (Fin m) ℂ}
    (hUR : ∀ i j : Fin m, i.val < r → r ≤ j.val → Z i j = 0)
    (hUL_tri : ∀ i j : Fin m, i.val < r → j.val < r → i.val ≤ j.val → Z i j = 0) :
    (leadingMinorGramPoly hr N Z).coeff (bideg 0 0) = 1 := by
  rw [coeff_bideg_right_zero_leadingMinorGramPoly hr N hUR hUL_tri]; simp

/-- Diastasis holomorphic vanishing: under upper-right and upper-left triangular vanishing,
all pure holomorphic terms `(p, 0)` with `1 ≤ p` vanish in `leadingMinorGramPoly hr N Z`. -/
theorem coeff_bideg_zero_right_leadingMinorGramPoly {m r : ℕ} (hr : r ≤ m) (N : ℕ)
    {Z : Matrix (Fin m) (Fin m) ℂ}
    (hUR : ∀ i j : Fin m, i.val < r → r ≤ j.val → Z i j = 0)
    (hUL_tri : ∀ i j : Fin m, i.val < r → j.val < r → i.val ≤ j.val → Z i j = 0)
    {p : ℕ} (hp : 1 ≤ p) :
    (leadingMinorGramPoly hr N Z).coeff (bideg p 0) = 0 := by
  rw [coeff_bideg_right_zero_leadingMinorGramPoly hr N hUR hUL_tri]
  have hne : (0 : Fin 2 →₀ ℕ) ≠ bideg p 0 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this; omega
  simp [MvPolynomial.coeff_one, hne]

/-- Diastasis anti-holomorphic vanishing: under upper-right and upper-left triangular vanishing,
all pure anti-holomorphic terms `(0, q)` with `1 ≤ q` vanish in `leadingMinorGramPoly hr N Z`. -/
theorem coeff_bideg_zero_left_leadingMinorGramPoly {m r : ℕ} (hr : r ≤ m) (N : ℕ)
    {Z : Matrix (Fin m) (Fin m) ℂ}
    (hUR : ∀ i j : Fin m, i.val < r → r ≤ j.val → Z i j = 0)
    (hUL_tri : ∀ i j : Fin m, i.val < r → j.val < r → i.val ≤ j.val → Z i j = 0)
    {q : ℕ} (hq : 1 ≤ q) :
    (leadingMinorGramPoly hr N Z).coeff (bideg 0 q) = 0 := by
  rw [coeff_bideg_leadingMinorGramPoly_swap,
    coeff_bideg_zero_right_leadingMinorGramPoly hr N hUR hUL_tri hq, star_zero]

private lemma coeff_mul_C_mul_X_zero (f : MvPolynomial (Fin 2) ℂ) (c : ℂ) (p q : ℕ) :
    (f * (MvPolynomial.C c * MvPolynomial.X 0)).coeff (bideg p q) =
      if 1 ≤ p then f.coeff (bideg (p - 1) q) * c else 0 := by
  rw [show f * (MvPolynomial.C c * MvPolynomial.X 0) = MvPolynomial.C c * (f * MvPolynomial.X 0)
    by ring, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul_X']
  by_cases hp : 1 ≤ p
  · have hmem : (0 : Fin 2) ∈ (bideg p q).support := by rw [Finsupp.mem_support_iff]; simp; omega
    have hsub : bideg p q - Finsupp.single 0 1 = bideg (p - 1) q := by
      ext i; fin_cases i <;> simp
    simp [hp, hmem, hsub, mul_comm]
  · have hmem : (0 : Fin 2) ∉ (bideg p q).support := by rw [Finsupp.mem_support_iff]; simp; omega
    simp [hp, hmem]

/-- Higher forbidden-monomial vanishing (`(1, k)` for `k ≥ 3`): under cubic nilpotency `Z ^ 3 = 0`,
`2 ≤ N`, upper-right vanishing, upper-left strictly lower-triangularity with `(Z ^ 2)_UL = 0`, and
the mixed product vanishing condition `hZ2Z`, every `(1, k)` coefficient with `3 ≤ k` vanishes. -/
theorem coeff_bideg_one_k_leadingMinorGramPoly_eq_zero {m r N : ℕ} (hr : r ≤ m) (hN : 2 ≤ N)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hZ3 : Z ^ 3 = 0)
    (hUR : ∀ i j : Fin m, i.val < r → r ≤ j.val → Z i j = 0)
    (hUL_tri : ∀ i j : Fin m, i.val < r → j.val < r → i.val ≤ j.val → Z i j = 0)
    (hUL2 : ∀ i j : Fin m, i.val < r → j.val < r → (Z ^ 2) i j = 0)
    (hZ2Z : ∀ s j : Fin m, r ≤ s.val → j.val < r →
      (∑ t : Fin m, if t.val < r then (Z ^ 2) s t * Z t j else 0) = 0)
    {k : ℕ} (hk : 3 ≤ k) :
    (leadingMinorGramPoly hr N Z).coeff (bideg 1 k) = 0 := by
  rw [leadingMinorGramPoly_eq_of_pow_eq_zero hr (M := 2) hZ3 hN,
    coeff_bideg_leadingMinorGramPoly_eq_sum_plucker]
  refine Finset.sum_eq_zero fun K _ ↦ ?_
  let outK := Finset.univ.filter (fun a : Fin r ↦ r ≤ (K.emb a).val)
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin 2) ℂ) :=
    (expTruncPoly 2 Z).submatrix K.emb (Fin.castLE hr)
  by_cases hc0 : outK.card = 0
  · have hKeq : K = leadingPluckerIdx hr := eq_leadingPluckerIdx_of_lt hr fun a ↦ by
      by_contra hge
      have hpos : 0 < outK.card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mp hge⟩⟩
      omega
    subst hKeq
    rw [leadingPluckerIdx_emb hr, det_expTruncPoly_leading_eq_one hr 2 hUR hUL_tri]
    simp [MvPolynomial.coeff_one, show (0 : Fin 2 →₀ ℕ) ≠ bideg 1 0 from
      fun h ↦ by simpa using DFunLike.congr_fun h 0]
  · by_cases hc1 : outK.card = 1
    · let U : Matrix (Fin r) (Fin r) (MvPolynomial (Fin 2) ℂ) :=
        Matrix.of fun t j ↦ (if t = j then 1 else 0) -
          MvPolynomial.C (Z (Fin.castLE hr t) (Fin.castLE hr j)) * MvPolynomial.X 0
      have hUdet : U.det = 1 := by
        have hUlt : U.IsLowerTriangular := fun i j hij ↦ by
          have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
          simp [U, ne_of_lt hij', hUL_tri (Fin.castLE hr i) (Fin.castLE hr j) i.is_lt j.is_lt
            (le_of_lt hij')]
        rw [Matrix.det_of_isLowerTriangular _ hUlt]
        refine Finset.prod_eq_one fun i _ ↦ by
          simp [U, hUL_tri (Fin.castLE hr i) (Fin.castLE hr i) i.is_lt i.is_lt le_rfl]
      have hMU_deg : ∀ a j : Fin r, ∀ d : Fin 2 →₀ ℕ,
          (if r ≤ (K.emb a).val then 2 else 0) < d 0 → ((M * U) a j).coeff d = 0 := by
        intro a j d hd
        let s := K.emb a; let j' := Fin.castLE hr j
        have hexp : (M * U) a j =
            expTruncPoly 2 Z s j' -
              ∑ t : Fin r, expTruncPoly 2 Z s (Fin.castLE hr t) *
                (MvPolynomial.C (Z (Fin.castLE hr t) j') * MvPolynomial.X 0) := by
          simp only [Matrix.mul_apply, M, U, Matrix.submatrix_apply, Matrix.of_apply, mul_sub,
            Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]; rfl
        have hcoeff : ((M * U) a j).coeff d =
            (expTruncPoly 2 Z s j').coeff (bideg (d 0) (d 1)) -
              ∑ t : Fin r, (expTruncPoly 2 Z s (Fin.castLE hr t) *
                (MvPolynomial.C (Z (Fin.castLE hr t) j') * MvPolynomial.X 0)).coeff
                  (bideg (d 0) (d 1)) := by
          conv_lhs => rw [finsupp_eq_bideg d, hexp]
          exact (map_sub (MvPolynomial.lcoeff ℂ (bideg (d 0) (d 1))) _ _).trans (by
            rw [MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sum])
        rw [hcoeff]
        have hp1 : 1 ≤ d 0 := by split_ifs at hd <;> omega
        simp only [coeff_mul_C_mul_X_zero, hp1, ↓reduceIte, coeff_bideg_expTruncPoly]
        by_cases hq : d 1 = 0
        · simp only [hq, and_true]
          by_cases hge4 : 4 ≤ d 0
          · simp [show ¬ d 0 ≤ 2 by omega, show ¬ d 0 - 1 ≤ 2 by omega]
          · by_cases h3 : d 0 = 3
            · simp only [h3, show ¬ (3 : ℕ) ≤ 2 by omega, ↓reduceIte,
                show (3 : ℕ) - 1 = 2 by omega, le_refl, Nat.factorial, Nat.cast_mul, Nat.cast_one,
                mul_one, zero_sub, neg_eq_zero, mul_assoc, ← Finset.mul_sum]
              by_cases hs : r ≤ s.val
              · rw [sum_fin_castLE hr (fun t ↦ (Z ^ 2) s t * Z t j'), hZ2Z s j' hs j.is_lt,
                  mul_zero]
              · rw [Finset.sum_eq_zero fun t _ ↦ by
                  rw [hUL2 s (Fin.castLE hr t) (by omega) t.is_lt, zero_mul], mul_zero]
            · have hs_lt : s.val < r := by
                by_contra hge; simp only [s, Nat.not_lt.mp hge, ↓reduceIte] at hd; omega
              by_cases h2 : d 0 = 2
              · simp only [h2, le_refl, ↓reduceIte, show (2 : ℕ) - 1 = 1 by omega,
                  show (1 : ℕ) ≤ 2 by omega, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
                  pow_one, hUL2 s j' hs_lt j.is_lt, mul_zero, zero_sub, neg_eq_zero]
                rw [sum_fin_castLE hr (fun t ↦ Z s t * Z t j')]
                have hZ2 : (∑ t : Fin m, if t.val < r then Z s t * Z t j' else 0) =
                    (Z ^ 2) s j' := by
                  rw [sq, Matrix.mul_apply]
                  exact Finset.sum_congr rfl fun t _ ↦ by
                    by_cases ht : t.val < r
                    · simp [ht]
                    · simp [ht, hUR s t hs_lt (by omega)]
                rw [hZ2, hUL2 s j' hs_lt j.is_lt]
              · have h1 : d 0 = 1 := by omega
                simp only [h1, show (1 : ℕ) ≤ 2 by omega, ↓reduceIte, Nat.sub_self, Nat.zero_le,
                  Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_one,
                  pow_zero]
                rw [Finset.sum_eq_single ⟨s.val, hs_lt⟩
                  (fun t _ hne ↦ by
                    simp [show s ≠ Fin.castLE hr t from fun h ↦
                      hne (Fin.ext (by simpa using congrArg Fin.val h.symm))])
                  (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
                have hseq : s = Fin.castLE hr ⟨s.val, hs_lt⟩ := Fin.ext rfl
                rw [← hseq]; simp
        · simp [hq]
      have hPk : (M.det).coeff (bideg k 0) = 0 := by
        rw [show M.det = (M * U).det by rw [Matrix.det_mul, hUdet, mul_one]]
        refine coeff_det_eq_zero_of_prod _ _ fun σ ↦ ?_
        have hu : (∑ i : Fin r, if r ≤ (K.emb (σ i)).val then 2 else 0) = 2 * outK.card := by
          rw [Fintype.sum_equiv σ _ (fun a ↦ if r ≤ (K.emb a).val then 2 else 0) (fun _ ↦ rfl),
            ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        exact coeff_prod_eq_zero_of_gt 0 Finset.univ _
          (fun i ↦ if r ≤ (K.emb (σ i)).val then 2 else 0)
          (fun i _ d' hd' ↦ hMU_deg (σ i) i d' hd') (by simp [hu, hc1]; omega)
      change star ((M.det).coeff (bideg k 0)) * (M.det).coeff (bideg 1 0) = 0
      rw [hPk, star_zero, zero_mul]
    · have hP1 : (M.det).coeff (bideg 1 0) = 0 := by
        refine coeff_det_eq_zero_of_prod _ _ fun σ ↦ ?_
        have hw : (∑ i : Fin r, if r ≤ (K.emb (σ i)).val then 1 else 0) = outK.card := by
          rw [Fintype.sum_equiv σ _ (fun a ↦ if r ≤ (K.emb a).val then 1 else 0) (fun _ ↦ rfl)]
          simp [outK]
        exact coeff_prod_eq_zero_of_lt Finset.univ _
          (fun i ↦ if r ≤ (K.emb (σ i)).val then 1 else 0)
          (fun i _ d' hd' ↦ by
            by_cases hi : r ≤ (K.emb (σ i)).val
            · simp only [hi, ↓reduceIte] at hd'
              refine coeff_eq_zero_of_bidegTot_lt_one ?_ hd'
              simp only [M, Matrix.submatrix_apply, ← bideg_zero_zero, coeff_bideg_expTruncPoly]
              simp [show K.emb (σ i) ≠ Fin.castLE hr i from fun h ↦ by
                have := congrArg Fin.val h; simp at this; omega]
            · simp only [hi, ↓reduceIte] at hd'; omega)
          (by simp [bidegTot, hw]; omega)
      change star ((M.det).coeff (bideg k 0)) * (M.det).coeff (bideg 1 0) = 0
      rw [hP1, mul_zero]

/-- Higher forbidden-monomial vanishing (`(k, 1)` for `k ≥ 3`), obtained from
`coeff_bideg_one_k_leadingMinorGramPoly_eq_zero` by Hermitian conjugation symmetry. -/
theorem coeff_bideg_k_one_leadingMinorGramPoly_eq_zero {m r N : ℕ} (hr : r ≤ m) (hN : 2 ≤ N)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hZ3 : Z ^ 3 = 0)
    (hUR : ∀ i j : Fin m, i.val < r → r ≤ j.val → Z i j = 0)
    (hUL_tri : ∀ i j : Fin m, i.val < r → j.val < r → i.val ≤ j.val → Z i j = 0)
    (hUL2 : ∀ i j : Fin m, i.val < r → j.val < r → (Z ^ 2) i j = 0)
    (hZ2Z : ∀ s j : Fin m, r ≤ s.val → j.val < r →
      (∑ t : Fin m, if t.val < r then (Z ^ 2) s t * Z t j else 0) = 0)
    {k : ℕ} (hk : 3 ≤ k) :
    (leadingMinorGramPoly hr N Z).coeff (bideg k 1) = 0 := by
  rw [coeff_bideg_leadingMinorGramPoly_swap,
    coeff_bideg_one_k_leadingMinorGramPoly_eq_zero hr hN hZ3 hUR hUL_tri hUL2 hZ2Z hk, star_zero]

/-! ### Section 5: Private Nontrivial `Fin 3` Witnesses -/

private def strictlyLowerWitness3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if j.val < i.val then 1 else 0

private theorem coeff_bideg_one_one_leadingMinorGramPoly_witness3 :
    (leadingMinorGramPoly (by decide : 2 ≤ 3) 2 strictlyLowerWitness3).coeff (bideg 1 1) = 2 := by
  rw [coeff_bideg_one_one_leadingMinorGramPoly (by decide) (by decide)
    (fun i _ ↦ by simp [strictlyLowerWitness3])]
  norm_num [strictlyLowerWitness3, Fin.sum_univ_three]

private theorem coeff_bideg_one_two_leadingMinorGramPoly_witness3 :
    (leadingMinorGramPoly (by decide : 2 ≤ 3) 2 strictlyLowerWitness3).coeff (bideg 1 2) =
      -(1 / 2 : ℂ) ∧ minorTrinomial12 2 strictlyLowerWitness3 = -(1 / 2 : ℂ) := by
  have htr : minorTrinomial12 2 strictlyLowerWitness3 = -(1 / 2 : ℂ) := by
    simp only [minorTrinomial12_def, trinomialTypeI_def, trinomialTypeII_def, trinomialTypeIII_def,
      trinomialTypeIV_def, Fin.sum_univ_three, strictlyLowerWitness3, Matrix.of_apply]; norm_num
  exact ⟨(coeff_bideg_one_two_leadingMinorGramPoly (by decide) (by decide)
    (fun i _ ↦ by simp [strictlyLowerWitness3])).trans htr, htr⟩

end PaperLib.Matrix
