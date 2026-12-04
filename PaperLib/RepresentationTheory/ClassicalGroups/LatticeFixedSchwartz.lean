module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lattice-Fixed Schwartz Vectors and Unramified Local Unitary Oscillator Representations

Concrete lattice-model realization of the unramified local unitary oscillator (Weil) representation
$\omega_v$ for a Hermitian and skew-Hermitian unitary dual pair $(U(V_v), U(W_v))$ over an
unramified quadratic extension $E_v / F_v$ of odd residue cardinality $q_v \ge 3$, following
R. Howe (*Proc. Sympos. Pure Math.* 33, Part 1, 1979, Section 7, pp. 275--285) and M. Harris,
S. S. Kudla, and W. J. Sweet (*J. Reine Angew. Math.* 483, 1996, Section 3): quadratic Gram forms
and Kudla splitting characters, characteristic-zero Hermitian moment integrality, congruence
Bruhat--Schwartz oscillator operators and Weyl Fourier self-duality, one-dimensionality of the
hyperspecial fixed line with Howe--Moore Cartan decay, sharpness counterexamples, and closed
multi-rank realizations in ranks $(2, 2)$ and $(2, 3)$.
-/

@[expose] public section
noncomputable section
namespace RepresentationTheory.ClassicalGroups.LatticeFixedSchwartz
open Complex Filter Finset
open scoped Matrix Topology
local notation:max "QuadK" K:arg d:arg => QuadraticAlgebra K d 0
local notation:max "MatK" n:arg m:arg K:arg d:arg => Matrix (Fin n) (Fin m) (QuadraticAlgebra K d 0)
local notation:max "QuadZ" N:arg d:arg => QuadraticAlgebra (ZMod N) d 0
local notation:max "MatZ" n:arg m:arg N:arg d:arg => Matrix (Fin n) (Fin m) (QuadZ N d)
local notation:max "GLZ" n:arg N:arg d:arg => Matrix.GeneralLinearGroup (Fin n) (QuadZ N d)
local notation:max "SchwartzZ" n:arg m:arg N:arg d:arg => (Matrix (Fin n) (Fin m) (QuadZ N d) → ℂ)
local notation:max "MatQ" n:arg m:arg d:arg => Matrix (Fin n) (Fin m) (QuadraticAlgebra ℚ d 0)
private theorem ite_pos {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by simp [h]
private theorem ite_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by simp [h]
/-! ### 1. Unramified Quadratic Extensions, Gram Forms, and Splitting Characters -/
/-- Finite cardinality structure on `QuadraticAlgebra R a b` transported from `R × R`. -/
scoped instance instFintypeQuad {R : Type*} [Fintype R] (a b : R) :
    Fintype (QuadraticAlgebra R a b) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd a b).symm
/-- Residue cardinality $q^2$ of a quadratic algebra over a finite commutative ring of size $q$. -/
@[scoped simp] theorem card_quadraticAlgebra {R : Type*} [Fintype R] (a b : R) :
    Fintype.card (QuadraticAlgebra R a b) = Fintype.card R * Fintype.card R :=
  (Fintype.card_congr (QuadraticAlgebra.equivProd a b)).trans (Fintype.card_prod R R)
/-- Nondegenerate Hermitian Gram matrix predicate $n \ge 1$, $\det H \in E^\times$, $H^* = H$. -/
def IsHermitianGram {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin n) (Fin n) E) : Prop := 1 ≤ n ∧ IsUnit H.det ∧ Hᴴ = H
/-- Skew-Hermitian Gram matrix predicate $m \ge 1$, $\det J \in E^\times$, $J^* = -J$. -/
def IsSkewHermitianGram {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (J : Matrix (Fin m) (Fin m) E) : Prop := 1 ≤ m ∧ IsUnit J.det ∧ Jᴴ = -J
/-- Trace-zero generator twist $J = \omega H$ over `QuadraticAlgebra R d 0`. -/
def skewTwist {m : ℕ} {R : Type*} [CommRing R] (d : R) (H : MatK m m R d) : MatK m m R d :=
  (⟨0, 1⟩ : QuadK R d) • H
private theorem isUnit_omega_of_isUnit {R : Type*} [CommRing R] {d : R} (hd : IsUnit d) :
    IsUnit (⟨0, 1⟩ : QuadK R d) := by
  rcases hd with ⟨u, rfl⟩
  exact ⟨⟨⟨0, 1⟩, ⟨0, ↑u⁻¹⟩, QuadraticAlgebra.ext (by simp) (by simp),
    QuadraticAlgebra.ext (by simp) (by simp)⟩, rfl⟩
/-- Conjugate transpose of the trace-zero twist negates the transposed matrix. -/
@[scoped simp] theorem skewTwist_conjTranspose {m : ℕ} {R : Type*} [CommRing R] (d : R)
    (H : MatK m m R d) : (skewTwist d H)ᴴ = -skewTwist d Hᴴ := by
  unfold skewTwist
  rw [Matrix.conjTranspose_smul, show star (⟨0, 1⟩ : QuadK R d) = -⟨0, 1⟩ from
    QuadraticAlgebra.ext (by simp) (by simp), neg_smul]
/-- Twisting a Hermitian Gram matrix by $\omega$ ($d \in R^\times$) gives a skew-Hermitian form. -/
theorem isSkewHermitianGram_skewTwist {m : ℕ} {R : Type*} [CommRing R] {d : R} {H : MatK m m R d}
    (hd : IsUnit d) (hH : IsHermitianGram H) : IsSkewHermitianGram (skewTwist d H) := by
  refine ⟨hH.1, ?_, by rw [skewTwist_conjTranspose, hH.2.2]⟩
  rw [skewTwist, Matrix.det_smul, Fintype.card_fin]
  exact IsUnit.mul (IsUnit.pow m (isUnit_omega_of_isUnit hd)) hH.2.1
/-- Hyperspecial unitary lattice stabilizer predicate $k^* H k = H$ for $k \in \mathrm{GL}_n(E)$. -/
def IsUnitaryAut {n : ℕ} {E : Type*} [CommRing E] [StarRing E] (H : Matrix (Fin n) (Fin n) E)
    (k : Matrix.GeneralLinearGroup (Fin n) E) : Prop := k.1ᴴ * H * k.1 = H
/-- The identity matrix belongs to the unitary stabilizer of every Gram matrix. -/
theorem isUnitaryAut_one {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (H : Matrix (Fin n) (Fin n) E) : IsUnitaryAut H 1 := by simp [IsUnitaryAut]
/-- Closure of the unitary lattice stabilizer under matrix group multiplication. -/
theorem isUnitaryAut_mul {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H : Matrix (Fin n) (Fin n) E} {k₁ k₂ : Matrix.GeneralLinearGroup (Fin n) E}
    (hk₁ : IsUnitaryAut H k₁) (hk₂ : IsUnitaryAut H k₂) : IsUnitaryAut H (k₁ * k₂) := by
  unfold IsUnitaryAut at hk₁ hk₂ ⊢
  change (k₁.1 * k₂.1)ᴴ * H * (k₁.1 * k₂.1) = H
  rw [Matrix.conjTranspose_mul, show (k₂.1ᴴ * k₁.1ᴴ) * H * (k₁.1 * k₂.1) =
    k₂.1ᴴ * (k₁.1ᴴ * H * k₁.1) * k₂.1 by simp only [Matrix.mul_assoc], hk₁, hk₂]
/-- Closure of the unitary lattice stabilizer under matrix group inversion. -/
theorem isUnitaryAut_inv {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H : Matrix (Fin n) (Fin n) E} {k : Matrix.GeneralLinearGroup (Fin n) E}
    (hk : IsUnitaryAut H k) : IsUnitaryAut H k⁻¹ := by
  unfold IsUnitaryAut at hk ⊢
  have hmulL : (k⁻¹).1ᴴ * k.1ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv k, Matrix.conjTranspose_one]
  calc (k⁻¹).1ᴴ * H * (k⁻¹).1 = (k⁻¹).1ᴴ * (k.1ᴴ * H * k.1) * (k⁻¹).1 := by rw [hk]
    _ = ((k⁻¹).1ᴴ * k.1ᴴ) * H * (k.1 * (k⁻¹).1) := by simp only [Matrix.mul_assoc]
    _ = H := by rw [hmulL, Units.mul_inv k, Matrix.one_mul, Matrix.mul_one]
/-- Preserving $\omega H$ is equivalent to preserving $H$ when $d \in R^\times$. -/
theorem isUnitaryAut_skewTwist_iff {m : ℕ} {R : Type*} [CommRing R] {d : R} {H : MatK m m R d}
    {k : Matrix.GeneralLinearGroup (Fin m) (QuadK R d)} (hd : IsUnit d) :
    IsUnitaryAut (skewTwist d H) k ↔ IsUnitaryAut H k := by
  unfold IsUnitaryAut skewTwist
  refine ⟨fun h ↦ ?_, fun h ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, h]⟩
  rcases isUnit_omega_of_isUnit hd with ⟨u, hu⟩
  have hsmul : (u : QuadK R d) • (k.1ᴴ * H * k.1) = (u : QuadK R d) • H := by
    simpa only [← hu, Matrix.mul_smul, Matrix.smul_mul] using h
  simpa only [smul_smul, Units.inv_mul, one_smul] using
    congr_arg (fun M ↦ (↑u⁻¹ : QuadK R d) • M) hsmul
/-- Every unitary automorphism of a nondegenerate Gram matrix has norm-one determinant. -/
theorem det_norm_one_of_isUnitaryAut {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H : Matrix (Fin n) (Fin n) E} {k : Matrix.GeneralLinearGroup (Fin n) E}
    (hdet : IsUnit H.det) (hk : IsUnitaryAut H k) : star (Matrix.det k.1) * Matrix.det k.1 = 1 := by
  have hd := congr_arg Matrix.det hk
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hd
  rcases hdet with ⟨u, hu⟩
  have hmul : (star (Matrix.det k.1) * Matrix.det k.1) * (u : E) = 1 * (u : E) := by
    rw [show (star (Matrix.det k.1) * Matrix.det k.1) * (u : E) =
      star (Matrix.det k.1) * (u : E) * Matrix.det k.1 by ring, hu, hd, one_mul]
  simpa only [mul_assoc, Units.mul_inv, mul_one] using congr_arg (fun z ↦ z * (↑u⁻¹ : E)) hmul
/-- Pair of uniformizer values $(\chi_V(\varpi_v), \chi_W(\varpi_v))$ of splitting characters. -/
structure UnramifiedSplitPair where
  /-- Uniformizer value $\chi_V(\varpi_v) \in \mathbb{C}$ of the $V$-splitting character. -/
  valV : ℂ
  /-- Uniformizer value $\chi_W(\varpi_v) \in \mathbb{C}$ of the $W$-splitting character. -/
  valW : ℂ
/-- Extensionality for unramified splitting character pairs. -/
@[scoped ext] theorem unramifiedSplitPair_ext {χ₁ χ₂ : UnramifiedSplitPair}
    (hV : χ₁.valV = χ₂.valV) (hW : χ₁.valW = χ₂.valW) : χ₁ = χ₂ :=
  match χ₁, χ₂, hV, hW with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Trivial unramified splitting character pair $(1, 1)$. -/
scoped instance instOneSplitPair : One UnramifiedSplitPair := ⟨⟨1, 1⟩⟩
/-- First component of the trivial splitting character pair. -/
@[scoped simp] theorem one_valV : (1 : UnramifiedSplitPair).valV = 1 := rfl
/-- Second component of the trivial splitting character pair. -/
@[scoped simp] theorem one_valW : (1 : UnramifiedSplitPair).valW = 1 := rfl
/-- Unitary unramified character condition $\|\chi_V(\varpi_v)\| = \|\chi_W(\varpi_v)\| = 1$. -/
def IsUnramifiedSplitPair (χ : UnramifiedSplitPair) : Prop := ‖χ.valV‖ = 1 ∧ ‖χ.valW‖ = 1
/-- Kudla parity splitting condition $\chi_V(\varpi_v) = (-1)^n$, $\chi_W(\varpi_v) = (-1)^m$. -/
def IsKudlaSplit (n m : ℕ) (χ : UnramifiedSplitPair) : Prop :=
  χ.valV = (-1 : ℂ) ^ n ∧ χ.valW = (-1 : ℂ) ^ m
/-- Every Kudla parity splitting character pair is unitary on the uniformizer. -/
theorem isUnramified_of_isKudlaSplit {n m : ℕ} {χ : UnramifiedSplitPair}
    (hχ : IsKudlaSplit n m χ) : IsUnramifiedSplitPair χ :=
  ⟨by simp [hχ.1], by simp [hχ.2]⟩
/-- Evaluation $\alpha^{\mathrm{ord}}$ of an unramified character at valuation $\mathrm{ord}$. -/
def evalUnramifiedChar (α : ℂ) (ord : ℤ) : ℂ := α ^ ord
/-- Multiplicativity of an unramified character with respect to valuation addition. -/
theorem evalUnramifiedChar_add {α : ℂ} (hα : ‖α‖ = 1) (a b : ℤ) :
    evalUnramifiedChar α (a + b) = evalUnramifiedChar α a * evalUnramifiedChar α b :=
  zpow_add₀ (norm_ne_zero_iff.mp (hα.symm ▸ one_ne_zero)) a b
/-- Any unramified character is trivial on integral units ($\mathrm{ord}_v = 0$). -/
@[scoped simp] theorem evalUnramifiedChar_zero {α : ℂ} (hα : ‖α‖ = 1) :
    evalUnramifiedChar α 0 = 1 := by
  have h1 := evalUnramifiedChar_add hα 0 0
  rw [add_zero] at h1
  exact mul_left_cancel₀ (zpow_ne_zero 0 (norm_ne_zero_iff.mp (hα.symm ▸ one_ne_zero)))
    (h1.symm.trans (mul_one _).symm)
/-- Unitarity of an unramified character at every integer valuation. -/
theorem norm_evalUnramifiedChar {α : ℂ} (hα : ‖α‖ = 1) (ord : ℤ) :
    ‖evalUnramifiedChar α ord‖ = 1 := by simp [evalUnramifiedChar, norm_zpow, hα]
/-! ### 2. Characteristic-Zero Hermitian Moment Map and Odd-$q$ Local Integrality -/
/-- Characteristic-zero Hermitian moment map $\beta(X) = 2^{-1} (X^* H_V X)$ over `[CharZero K]`. -/
def hermitianMoment {n m : ℕ} {K : Type*} [Field K] [CharZero K] {d : K}
    (HV : MatK n n K d) (X : MatK n m K d) : MatK m m K d :=
  (⟨((Units.mk0 (2 : K) two_ne_zero)⁻¹ : K), 0⟩ : QuadK K d) • (Xᴴ * HV * X)
/-- When $H_V^* = H_V$, the moment matrix $\beta(X) = 2^{-1} X^* H_V X$ is Hermitian. -/
theorem hermitianMoment_conjTranspose {n m : ℕ} {K : Type*} [Field K] [CharZero K] {d : K}
    {HV : MatK n n K d} (hHV : HVᴴ = HV) (X : MatK n m K d) :
    (hermitianMoment HV X)ᴴ = hermitianMoment HV X := by
  unfold hermitianMoment
  rw [Matrix.conjTranspose_smul, show star (⟨((Units.mk0 (2 : K) two_ne_zero)⁻¹ : K), 0⟩ :
      QuadK K d) = ⟨((Units.mk0 (2 : K) two_ne_zero)⁻¹ : K), 0⟩ from
    QuadraticAlgebra.ext (by simp) (by simp),
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hHV, Matrix.mul_assoc]
/-- Left invariance of $\beta(X)$ under $U(H_V)$: $\beta(k_V^{-1} X) = \beta(X)$. -/
theorem hermitianMoment_unitary_left {n m : ℕ} {K : Type*} [Field K] [CharZero K] {d : K}
    {HV : MatK n n K d} {kV : Matrix.GeneralLinearGroup (Fin n) (QuadK K d)}
    (hkV : IsUnitaryAut HV kV) (X : MatK n m K d) :
    hermitianMoment HV ((kV⁻¹).1 * X) = hermitianMoment HV X := by
  have hinv := isUnitaryAut_inv hkV
  unfold IsUnitaryAut at hinv
  unfold hermitianMoment
  rw [Matrix.conjTranspose_mul, show (Xᴴ * (kV⁻¹).1ᴴ) * HV * ((kV⁻¹).1 * X) =
    Xᴴ * ((kV⁻¹).1ᴴ * HV * (kV⁻¹).1) * X by simp only [Matrix.mul_assoc], hinv]
/-- Characteristic-zero quadratic trace identity for $\mathrm{tr}(b \beta(X))$. -/
theorem trace_mul_hermitianMoment_eq {n m : ℕ} {K : Type*} [Field K] [CharZero K] {d : K}
    (HV : MatK n n K d) (b : MatK m m K d) (X : MatK n m K d) :
    QuadraticAlgebra.trace (Matrix.trace (b * hermitianMoment HV X)) =
      (Matrix.trace (b * (Xᴴ * HV * X))).re := by
  rw [hermitianMoment, Matrix.mul_smul, Matrix.trace_smul, QuadraticAlgebra.trace_def]
  simp only [smul_eq_mul, QuadraticAlgebra.re_mul, zero_mul, mul_zero, add_zero]
  change 2 * ((2 : K)⁻¹ * (Matrix.trace (b * (Xᴴ * HV * X))).re) = _
  rw [← mul_assoc, mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_mul]
/-- Local $q$-integrality predicate for matrices over $\mathbb{Q}(\sqrt{d})$ at odd $q \ge 3$. -/
def IsOddLocalIntMat {n m : ℕ} {d : ℚ} (q : ℕ) (X : MatQ n m d) : Prop :=
  3 ≤ q ∧ Odd q ∧ ∀ i j, Nat.Coprime (X i j).re.den q ∧ Nat.Coprime (X i j).im.den q
private theorem coprime_add_den {q : ℕ} {x y : ℚ}
    (hx : Nat.Coprime x.den q) (hy : Nat.Coprime y.den q) : Nat.Coprime (x + y).den q :=
  Nat.Coprime.coprime_dvd_left (Rat.add_den_dvd x y) (Nat.Coprime.mul_left hx hy)
private theorem coprime_mul_den {q : ℕ} {x y : ℚ}
    (hx : Nat.Coprime x.den q) (hy : Nat.Coprime y.den q) : Nat.Coprime (x * y).den q :=
  Nat.Coprime.coprime_dvd_left (Rat.mul_den_dvd x y) (Nat.Coprime.mul_left hx hy)
private theorem coprime_quad_sum {ι : Type*} (s : Finset ι) {q : ℕ} {d : ℚ} (f : ι → QuadK ℚ d)
    (hf : ∀ i ∈ s, Nat.Coprime (f i).re.den q ∧ Nat.Coprime (f i).im.den q) :
    Nat.Coprime (∑ i ∈ s, f i).re.den q ∧ Nat.Coprime (∑ i ∈ s, f i).im.den q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ⟨coprime_add_den (hf a (Finset.mem_insert_self a s)).1
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).1,
      coprime_add_den (hf a (Finset.mem_insert_self a s)).2
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).2⟩
private theorem coprime_mat_mul {n k m : ℕ} {d : ℚ} {q : ℕ} (hd : Nat.Coprime d.den q)
    {A : MatQ n k d} {B : MatQ k m d}
    (hA : ∀ i j, Nat.Coprime (A i j).re.den q ∧ Nat.Coprime (A i j).im.den q)
    (hB : ∀ i j, Nat.Coprime (B i j).re.den q ∧ Nat.Coprime (B i j).im.den q) :
    ∀ i j, Nat.Coprime ((A * B) i j).re.den q ∧ Nat.Coprime ((A * B) i j).im.den q := fun i j ↦ by
  rw [Matrix.mul_apply]
  refine coprime_quad_sum Finset.univ _ fun r _ ↦ ⟨?_, ?_⟩
  · simp only [QuadraticAlgebra.re_mul]
    exact coprime_add_den (coprime_mul_den (hA i r).1 (hB r j).1)
      (coprime_mul_den (coprime_mul_den hd (hA i r).2) (hB r j).2)
  · simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero]
    exact coprime_add_den (coprime_mul_den (hA i r).1 (hB r j).2)
      (coprime_mul_den (hA i r).2 (hB r j).1)
/-- For odd $q \ge 3$ ($2^{-1} \in \mathbb{Z}_{(q)}^\times$), $\beta$ preserves $q$-integrality. -/
theorem isOddLocalIntMat_moment {n m : ℕ} {d : ℚ} {q : ℕ} {HV : MatQ n n d} {X : MatQ n m d}
    (hd : Nat.Coprime d.den q) (hHV : IsOddLocalIntMat q HV) (hX : IsOddLocalIntMat q X) :
    IsOddLocalIntMat q (hermitianMoment HV X) := by
  have hXH (i : Fin m) (j : Fin n) :
      Nat.Coprime (Xᴴ i j).re.den q ∧ Nat.Coprime (Xᴴ i j).im.den q := by
    simpa only [Matrix.conjTranspose_apply, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
      zero_mul, add_zero, Rat.neg_den] using hX.2.2 j i
  have hprod := coprime_mat_mul hd (coprime_mat_mul hd hXH hHV.2.2) hX.2.2
  have hcop2 : Nat.Coprime ((2 : ℚ)⁻¹).den q :=
    (show ((2 : ℚ)⁻¹).den = 2 by norm_num) ▸ Nat.coprime_two_left.mpr hX.2.1
  refine ⟨hX.1, hX.2.1, fun i j ↦ ?_⟩
  simp only [hermitianMoment, Matrix.smul_apply, smul_eq_mul, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
  exact ⟨coprime_mul_den hcop2 (hprod i j).1, coprime_mul_den hcop2 (hprod i j).2⟩
/-- Conductor-$\mathbb{Z}$ unramified additive character on $\mathbb{Q}$. -/
def ratCondZeroChar (r : ℚ) : ℂ := (AddCircle.toCircle ((r : ℝ) : AddCircle (1 : ℝ)) : ℂ)
/-- The conductor-$\mathbb{Z}$ additive character equals $1$ on all rational integers. -/
@[scoped simp] theorem ratCondZeroChar_intCast (z : ℤ) : ratCondZeroChar (z : ℚ) = 1 := by
  rw [ratCondZeroChar, show (((z : ℚ) : ℝ) : AddCircle (1 : ℝ)) = 0 by
    rw [Rat.cast_intCast]
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := (z : ℝ))).mpr ⟨z, by ring⟩,
    AddCircle.toCircle_zero, Circle.coe_one]
/-- Non-integral rational shifts $1 / q$ for $q \ge 3$ have nontrivial phase $\neq 1$. -/
theorem ratCondZeroChar_inv_ne_one {q : ℕ} (hq : 3 ≤ q) : ratCondZeroChar (q : ℚ)⁻¹ ≠ 1 :=
  fun h1 ↦ by
    have hc : AddCircle.toCircle ((((q : ℚ)⁻¹ : ℚ) : ℝ) : AddCircle (1 : ℝ)) = 1 := Subtype.ext h1
    rw [← AddCircle.toCircle_zero] at hc
    rcases (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp
      (AddCircle.injective_toCircle one_ne_zero hc) with ⟨z, hz⟩
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hmul : (z : ℝ) * (q : ℝ) = 1 := by
      rw [zsmul_eq_mul, mul_one, Rat.cast_inv, Rat.cast_natCast] at hz
      rw [hz, inv_mul_cancel₀ (ne_of_gt hqpos)]
    rcases le_or_gt z 0 with hzle | hzgt
    · linarith [mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hzle : (z : ℝ) ≤ 0) hqpos.le]
    · nlinarith [show (1 : ℝ) ≤ z by exact_mod_cast hzgt, show (3 : ℝ) ≤ q by exact_mod_cast hq]
/-- Indicator of $\mathbb{Z}[\sqrt{d}]$-integral matrices over `QuadraticAlgebra ℚ d 0`. -/
def ratIntegralInd {n m : ℕ} {d : ℚ} (X : MatQ n m d) : ℂ :=
  if ∀ i j, (X i j).re.den = 1 ∧ (X i j).im.den = 1 then 1 else 0
/-- Characteristic-zero unipotent Hermitian translation operator on rational matrix space. -/
def ratMomentUnipotent {n m : ℕ} {d : ℚ} (HV : MatQ n n d) (b : MatQ m m d)
    (φ : MatQ n m d → ℂ) (X : MatQ n m d) : ℂ :=
  ratCondZeroChar (QuadraticAlgebra.trace (Matrix.trace (b * hermitianMoment HV X))) * φ X
/-- Integral Hermitian translations preserve `ratIntegralInd` pointwise. -/
theorem ratMomentUnipotent_fixes_ind {n m : ℕ} {d : ℚ} {HV : MatQ n n d} {b : MatQ m m d}
    (hd : d.den = 1) (hHV : ∀ i j, (HV i j).re.den = 1 ∧ (HV i j).im.den = 1)
    (hb : ∀ i j, (b i j).re.den = 1 ∧ (b i j).im.den = 1) :
    ratMomentUnipotent HV b ratIntegralInd = ratIntegralInd := funext fun X ↦ by
  have toC {k l : ℕ} {M : MatQ k l d} (hM : ∀ i j, (M i j).re.den = 1 ∧ (M i j).im.den = 1) :
      ∀ i j, Nat.Coprime (M i j).re.den 0 ∧ Nat.Coprime (M i j).im.den 0 := fun i j ↦
    ⟨(Nat.coprime_zero_right _).mpr (hM i j).1, (Nat.coprime_zero_right _).mpr (hM i j).2⟩
  unfold ratMomentUnipotent ratIntegralInd
  split_ifs with hX
  · rw [mul_one, trace_mul_hermitianMoment_eq]
    have hd0 : Nat.Coprime d.den 0 := (Nat.coprime_zero_right _).mpr hd
    have hXH0 (i : Fin m) (j : Fin n) :
        Nat.Coprime (Xᴴ i j).re.den 0 ∧ Nat.Coprime (Xᴴ i j).im.den 0 := by
      simpa only [Matrix.conjTranspose_apply, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
        zero_mul, add_zero, Rat.neg_den] using toC hX j i
    have hM := coprime_mat_mul hd0 (toC hb)
      (coprime_mat_mul hd0 (coprime_mat_mul hd0 hXH0 (toC hHV)) (toC hX))
    have htr : (Matrix.trace (b * (Xᴴ * HV * X))).re.den = 1 :=
      (Nat.coprime_zero_right _).mp (coprime_quad_sum Finset.univ _ fun j _ ↦ hM j j).1
    rw [show (Matrix.trace (b * (Xᴴ * HV * X))).re =
      ((Matrix.trace (b * (Xᴴ * HV * X))).re.num : ℚ) by
      simpa [htr] using (Rat.num_div_den (Matrix.trace (b * (Xᴴ * HV * X))).re).symm,
      ratCondZeroChar_intCast]
  · rw [mul_zero]
private theorem trace_single_conj_mul {n m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (i : Fin n) (j : Fin m) (x : E) (Z : Matrix (Fin n) (Fin m) E) :
    Matrix.trace ((Matrix.single i j x)ᴴ * Z) = star x * Z i j := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · exact fun r _ hr ↦ by simp [Matrix.single, hr.symm]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · exact fun c _ hc ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun r _ ↦ by simp [Matrix.single, hc.symm]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj
/-- Sharpness counterexample: for $q \ge 3$ and $n, m \ge 1$, $b = q^{-1} I_m$ breaks invariance. -/
theorem ratMomentUnipotent_nonInt_ne {n m q : ℕ} {d : ℚ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 3 ≤ q) :
    ratMomentUnipotent (1 : MatQ n n d) ((⟨(q : ℚ)⁻¹, 0⟩ : QuadK ℚ d) • (1 : MatQ m m d))
      ratIntegralInd ≠ ratIntegralInd := fun heq ↦ by
  let X₀ : MatQ n m d := Matrix.single ⟨0, hn⟩ ⟨0, hm⟩ 1
  have hval := congr_fun heq X₀
  have hX₀ (i : Fin n) (j : Fin m) : (X₀ i j).re.den = 1 ∧ (X₀ i j).im.den = 1 := by
    by_cases hij : (⟨0, hn⟩ : Fin n) = i ∧ (⟨0, hm⟩ : Fin m) = j
    · simp [X₀, Matrix.single, hij, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · simp [X₀, Matrix.single, hij]
  unfold ratMomentUnipotent at hval
  rw [show ratIntegralInd X₀ = 1 from ite_pos hX₀ _ _, mul_one, trace_mul_hermitianMoment_eq,
    Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, trace_single_conj_mul,
    star_one, one_mul] at hval
  simp only [X₀, Matrix.single_apply_same, smul_eq_mul, mul_one] at hval
  exact ratCondZeroChar_inv_ne_one hq hval
/-! ### 3. Congruence Bruhat--Schwartz Lattice Realization and Oscillator Operators -/
/-- Bundled congruence oscillator lattice parameters of dual ranks $(n, m)$ modulo $N$. -/
structure OscillatorLattice (n m N : ℕ) (d : ZMod N) where
  /-- Odd residue field cardinality $q_v \ge 3$ of $F_v$. -/
  resCard : ℕ
  /-- Congruence truncation level $r \ge 1$ such that $N = q_v^{2r}$. -/
  congLevel : ℕ
  /-- Hermitian Gram matrix $H_V \in \mathrm{GL}_n(\mathcal{O}_{E_v} / \varpi_v^{2r})$. -/
  gramV : GLZ n N d
  /-- Dual Hermitian Gram matrix $H_W \in \mathrm{GL}_m(\mathcal{O}_{E_v} / \varpi_v^{2r})$. -/
  gramW : GLZ m N d
  /-- Unramified splitting character values $(\chi_V(\varpi_v), \chi_W(\varpi_v))$. -/
  splitChar : UnramifiedSplitPair
/-- Extensionality for bundled congruence oscillator lattices. -/
@[scoped ext] theorem oscillatorLattice_ext {n m N : ℕ} {d : ZMod N}
    {L₁ L₂ : OscillatorLattice n m N d} (hq : L₁.resCard = L₂.resCard)
    (hr : L₁.congLevel = L₂.congLevel) (hV : L₁.gramV = L₂.gramV) (hW : L₁.gramW = L₂.gramW)
    (hχ : L₁.splitChar = L₂.splitChar) : L₁ = L₂ :=
  match L₁, L₂, hq, hr, hV, hW, hχ with
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl => rfl
/-- Unramified odd congruence modulus predicate: $3 \le q$, odd $q$, $1 \le r$, $N = q^{2r}$. -/
def IsOddCongModulus (q r N : ℕ) : Prop := 3 ≤ q ∧ Odd q ∧ 1 ≤ r ∧ N = q ^ (2 * r)
/-- Hermitian dual-form predicate on $\mathrm{GL}_n(E) \times \mathrm{GL}_m(E)$. -/
def IsHermitianPair {n m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (HV : Matrix.GeneralLinearGroup (Fin n) E) (HW : Matrix.GeneralLinearGroup (Fin m) E) : Prop :=
  1 ≤ n ∧ 1 ≤ m ∧ HV.1ᴴ = HV.1 ∧ HW.1ᴴ = HW.1
/-- Self-dual unramified oscillator domain predicate. -/
def IsSelfDualOscillator {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d) : Prop :=
  IsOddCongModulus L.resCard L.congLevel N ∧ IsUnit d ∧
    IsHermitianPair L.gramV L.gramW ∧ IsUnramifiedSplitPair L.splitChar
private theorem resCard_pow_ne_zero {q : ℕ} (hq : 3 ≤ q) (k : ℕ) : ((q : ℂ) ^ k) ≠ 0 :=
  pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
private theorem zmod_torsion_factor_nat {q k e N : ℕ} [NeZero N] (hq : 1 ≤ q)
    (hN : N = q ^ (k + e)) {x : ZMod N} (hx : (q ^ k) • x = 0) :
    ∃ t < q ^ k, x.val = q ^ e * t := by
  have hprod : q ^ k * q ^ e = N := by rw [hN, pow_add]
  obtain ⟨c, hc⟩ : N ∣ q ^ k * x.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    simpa only [nsmul_eq_mul, Nat.cast_pow] using hx
  rcases (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega))).mp
    (⟨c, by rw [hprod, ← hc]⟩ : q ^ k * q ^ e ∣ q ^ k * x.val) with ⟨t, ht⟩
  refine ⟨t, ?_, ht⟩
  by_contra hge
  exact Nat.not_lt.mpr (Nat.le_trans (le_of_eq hprod.symm) (by
    rw [ht, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_not_lt hge))) (ZMod.val_lt x)
private theorem zmod_torsion_equiv_card {q k e N : ℕ} [NeZero N] (hq : 1 ≤ q)
    (hN : N = q ^ (k + e)) : Fintype.card { x : ZMod N // (q ^ k) • x = 0 } = q ^ k := by
  have hprod : q ^ k * q ^ e = N := by rw [hN, pow_add]
  let f : Fin (q ^ k) → { x : ZMod N // (q ^ k) • x = 0 } := fun j ↦
    ⟨((q ^ e * j.1 : ℕ) : ZMod N), by
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, hprod, mul_comm N j.1, Nat.cast_mul,
        ZMod.natCast_self, mul_zero]⟩
  have hbij : Function.Bijective f :=
    ⟨fun j₁ j₂ hj ↦ by
      have hval := congr_arg (fun u ↦ u.1.val) hj
      have hlt (j : Fin (q ^ k)) : q ^ e * j.1 < N := by
        rw [← hprod, mul_comm (q ^ k)]
        exact Nat.mul_lt_mul_of_pos_left j.2 (Nat.pow_pos (by omega))
      rw [ZMod.val_natCast_of_lt (hlt j₁), ZMod.val_natCast_of_lt (hlt j₂)] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hval),
     fun ⟨x, hx⟩ ↦ by
      rcases zmod_torsion_factor_nat hq hN hx with ⟨t, htlt, ht⟩
      exact ⟨⟨t, htlt⟩, Subtype.ext (by
        dsimp only [f]
        rw [← ht, ZMod.natCast_zmod_val])⟩⟩
  simpa only [Fintype.card_fin] using (Fintype.card_of_bijective hbij).symm
private theorem matrix_torsion_card {n m q k e N : ℕ} [NeZero N] (d : ZMod N) (hq : 1 ≤ q)
    (hN : N = q ^ (k + e)) :
    Fintype.card { X : MatZ n m N d // (q ^ k) • X = 0 } = q ^ (2 * k * n * m) := by
  let eqv : { X : MatZ n m N d // (q ^ k) • X = 0 } ≃
      (Fin n → Fin m → { x : ZMod N // (q ^ k) • x = 0 } × { y : ZMod N // (q ^ k) • y = 0 }) :=
    ⟨fun X i j ↦ ⟨⟨(X.1 i j).re, congr_arg QuadraticAlgebra.re (congr_fun (congr_fun X.2 i) j)⟩,
        ⟨(X.1 i j).im, congr_arg QuadraticAlgebra.im (congr_fun (congr_fun X.2 i) j)⟩⟩,
     fun F ↦ ⟨Matrix.of fun i j ↦ ⟨(F i j).1.1, (F i j).2.1⟩,
        Matrix.ext fun i j ↦ QuadraticAlgebra.ext (F i j).1.2 (F i j).2.2⟩,
     fun _ ↦ Subtype.ext (Matrix.ext fun _ _ ↦ QuadraticAlgebra.ext rfl rfl),
     fun _ ↦ funext fun _ ↦ funext fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
  rw [Fintype.card_congr eqv, Fintype.card_pi_const, Fintype.card_pi_const, Fintype.card_prod,
    zmod_torsion_equiv_card hq hN, ← pow_add, ← two_mul, ← pow_mul, ← pow_mul]
  exact congr_arg (q ^ ·) (by ring)
/-- Membership in the canonical self-dual integral lattice $\mathcal{L}_v$ ($q_v^r X = 0$). -/
def inIntegralLattice {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d)
    (X : MatZ n m N d) : Prop := (L.resCard ^ L.congLevel) • X = 0
/-- Decidability of membership in the canonical congruence integral lattice. -/
scoped instance instDecidableInIntLat {n m N : ℕ} {d : ZMod N}
    (L : OscillatorLattice n m N d) (X : MatZ n m N d) : Decidable (inIntegralLattice L X) :=
  inferInstanceAs (Decidable ((L.resCard ^ L.congLevel) • X = 0))
/-- Canonical integral sublattice $\mathcal{L}_v$ as an additive subgroup. -/
def integralSublattice {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d) :
    AddSubgroup (MatZ n m N d) where
  carrier := { X | inIntegralLattice L X }
  zero_mem' := smul_zero (L.resCard ^ L.congLevel)
  add_mem' {X Y} hX hY := by
    change (L.resCard ^ L.congLevel) • (X + Y) = 0
    rw [smul_add, hX, hY, add_zero]
  neg_mem' {X} hX := by
    change (L.resCard ^ L.congLevel) • (-X) = 0
    rw [smul_neg, hX, neg_zero]
/-- Membership characterization for `integralSublattice`. -/
@[scoped simp] theorem mem_integralSublattice {n m N : ℕ} {d : ZMod N}
    (L : OscillatorLattice n m N d) (X : MatZ n m N d) :
    X ∈ integralSublattice L ↔ inIntegralLattice L X := Iff.rfl
/-- Cardinality $q_v^{2 r n m}$ of the canonical self-dual integral sublattice. -/
theorem card_integralSublattice {n m N : ℕ} {d : ZMod N} [NeZero N] {L : OscillatorLattice n m N d}
    (hL : IsSelfDualOscillator L) : Fintype.card { X : MatZ n m N d // inIntegralLattice L X } =
      L.resCard ^ (2 * L.congLevel * n * m) :=
  matrix_torsion_card d (Nat.le_trans (by decide : 1 ≤ 3) hL.1.1)
    (hL.1.2.2.2.trans (congr_arg (L.resCard ^ ·) (two_mul L.congLevel)))
private theorem matrix_torsion_factor {n m q k e N : ℕ} [NeZero N] {d : ZMod N} (hq : 1 ≤ q)
    (hN : N = q ^ (k + e)) {X : MatZ n m N d} (hX : (q ^ k) • X = 0) :
    ∃ Y : MatZ n m N d, X = (q ^ e) • Y := by
  have hfac {x : ZMod N} (hx : (q ^ k) • x = 0) : ∃ y : ZMod N, x = (q ^ e) • y := by
    rcases zmod_torsion_factor_nat hq hN hx with ⟨t, _, ht⟩
    exact ⟨(t : ZMod N), by rw [nsmul_eq_mul, ← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]⟩
  have hre (i : Fin n) (j : Fin m) :=
    hfac (congr_arg QuadraticAlgebra.re (congr_fun (congr_fun hX i) j))
  have him (i : Fin n) (j : Fin m) :=
    hfac (congr_arg QuadraticAlgebra.im (congr_fun (congr_fun hX i) j))
  exact ⟨Matrix.of fun i j ↦ ⟨Classical.choose (hre i j), Classical.choose (him i j)⟩,
    Matrix.ext fun i j ↦ QuadraticAlgebra.ext (Classical.choose_spec (hre i j))
      (Classical.choose_spec (him i j))⟩
/-- Characteristic spherical vector $\varphi_v^0 = \mathbf{1}_{\mathcal{L}_v}$. -/
def latticeIndicator {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d) (X : MatZ n m N d) :
    ℂ := if (L.resCard ^ L.congLevel) • X = 0 then 1 else 0
/-- The characteristic spherical vector evaluates to $1$ at the origin. -/
@[scoped simp] theorem latticeIndicator_zero {n m N : ℕ} {d : ZMod N}
    (L : OscillatorLattice n m N d) : latticeIndicator L 0 = 1 := by simp [latticeIndicator]
/-- Nonvanishing of the characteristic spherical vector in the congruence Schwartz space. -/
theorem latticeIndicator_ne_zero {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d) :
    latticeIndicator L ≠ 0 := fun h0 ↦
  one_ne_zero (by simpa only [latticeIndicator_zero, Pi.zero_apply] using congr_fun h0 0)
/-- Normalized $p$-adic Haar coset weight $q_v^{-2 r n m}$ giving unit volume to $\mathcal{L}_v$. -/
def haarCosetWeight {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d) : ℂ :=
  ((L.resCard : ℂ) ^ (2 * L.congLevel * n * m))⁻¹
/-- Nonvanishing of the normalized Haar coset weight for $q_v \ge 3$. -/
theorem haarCosetWeight_ne_zero {n m N : ℕ} {d : ZMod N} {L : OscillatorLattice n m N d}
    (hq : 3 ≤ L.resCard) : haarCosetWeight L ≠ 0 := inv_ne_zero (resCard_pow_ne_zero hq _)
/-- Normalized Hermitian $L^2$ inner product on the congruence Schwartz space. -/
def schwartzInner {n m N : ℕ} {d : ZMod N} [NeZero N] (L : OscillatorLattice n m N d)
    (φ₁ φ₂ : SchwartzZ n m N d) : ℂ := haarCosetWeight L * ∑ X, star (φ₁ X) * φ₂ X
/-- Positive-definiteness of the normalized $L^2$ inner product on the congruence Schwartz space. -/
theorem schwartzInner_self_eq_zero {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hq : 3 ≤ L.resCard) (φ : SchwartzZ n m N d) :
    schwartzInner L φ φ = 0 ↔ φ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h, schwartzInner]⟩
  have hsum0 := (mul_eq_zero.mp h0).resolve_left (haarCosetWeight_ne_zero hq)
  have hre0 : ∑ X, Complex.normSq (φ X) = 0 := by
    have hre := congr_arg Complex.re hsum0
    rw [Complex.re_sum, Complex.zero_re] at hre
    exact hre ▸ Finset.sum_congr rfl fun X _ ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun X _ ↦ Complex.normSq_nonneg (φ X)).mp hre0
  exact funext fun X ↦ Complex.normSq_eq_zero.mp (hall X (Finset.mem_univ X))
/-- Normalized spherical norm identity $\langle \varphi_v^0, \varphi_v^0 \rangle = 1$. -/
theorem schwartzInner_indicator_self {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) :
    schwartzInner L (latticeIndicator L) (latticeIndicator L) = 1 := by
  unfold schwartzInner latticeIndicator haarCosetWeight
  rw [show (∑ X : MatZ n m N d,
      star (if (L.resCard ^ L.congLevel) • X = 0 then (1 : ℂ) else 0) *
        (if (L.resCard ^ L.congLevel) • X = 0 then (1 : ℂ) else 0)) =
      ∑ X : MatZ n m N d, if inIntegralLattice L X then (1 : ℂ) else 0 from
    Finset.sum_congr rfl fun X _ ↦ by
      by_cases hX : (L.resCard ^ L.congLevel) • X = 0
      · simp [inIntegralLattice, hX]
      · simp [inIntegralLattice, hX],
    Finset.sum_boole, ← Fintype.card_subtype, card_integralSublattice hL, Nat.cast_pow]
  exact inv_mul_cancel₀ (resCard_pow_ne_zero hL.1.1 _)
/-- Dual-pair geometric linear action $(X \mapsto k_V^{-1} X k_W)$ with unramified characters. -/
def dualPairAct {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d) (kV : GLZ n N d)
    (kW : GLZ m N d) (ordV ordW : ℤ) : SchwartzZ n m N d →ₗ[ℂ] SchwartzZ n m N d where
  toFun φ X := evalUnramifiedChar L.splitChar.valW ordV *
    evalUnramifiedChar L.splitChar.valV ordW * φ ((kV⁻¹).1 * X * kW.1)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Multiplicative composition law for `dualPairAct` across valuation additions. -/
theorem dualPairAct_mul {n m N : ℕ} {d : ZMod N} {L : OscillatorLattice n m N d}
    (hχ : IsUnramifiedSplitPair L.splitChar) (kV₁ kV₂ : GLZ n N d) (kW₁ kW₂ : GLZ m N d)
    (a₁ a₂ b₁ b₂ : ℤ) : dualPairAct L (kV₁ * kV₂) (kW₁ * kW₂) (a₁ + a₂) (b₁ + b₂) =
      (dualPairAct L kV₁ kW₁ a₁ b₁).comp (dualPairAct L kV₂ kW₂ a₂ b₂) := by
  refine LinearMap.ext fun φ ↦ funext fun X ↦ ?_
  unfold dualPairAct
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    evalUnramifiedChar_add hχ.2, evalUnramifiedChar_add hχ.1, mul_inv_rev, Units.val_mul]
  rw [show (kV₂⁻¹).1 * (kV₁⁻¹).1 * X * (kW₁.1 * kW₂.1) =
    (kV₂⁻¹).1 * ((kV₁⁻¹).1 * X * kW₁.1) * kW₂.1 by simp only [Matrix.mul_assoc]]
  ring
/-- Hyperspecial compact dual-pair action $\omega_v(k_V, k_W)$ at zero determinant valuation. -/
def hyperspecialAct {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d) (kV : GLZ n N d)
    (kW : GLZ m N d) : SchwartzZ n m N d →ₗ[ℂ] SchwartzZ n m N d := dualPairAct L kV kW 0 0
private theorem hyperspecialAct_apply {n m N : ℕ} {d : ZMod N} {L : OscillatorLattice n m N d}
    (hχ : IsUnramifiedSplitPair L.splitChar) (kV : GLZ n N d) (kW : GLZ m N d)
    (φ : SchwartzZ n m N d) (X : MatZ n m N d) :
    hyperspecialAct L kV kW φ X = φ ((kV⁻¹).1 * X * kW.1) := by
  unfold hyperspecialAct dualPairAct
  simp only [LinearMap.coe_mk, AddHom.coe_mk, evalUnramifiedChar_zero hχ.2,
    evalUnramifiedChar_zero hχ.1, one_mul]
/-- Group homomorphism law for hyperspecial compact dual-pair operators. -/
theorem hyperspecialAct_mul {n m N : ℕ} {d : ZMod N} {L : OscillatorLattice n m N d}
    (hχ : IsUnramifiedSplitPair L.splitChar) (kV₁ kV₂ : GLZ n N d) (kW₁ kW₂ : GLZ m N d) :
    hyperspecialAct L (kV₁ * kV₂) (kW₁ * kW₂) =
      (hyperspecialAct L kV₁ kW₁).comp (hyperspecialAct L kV₂ kW₂) := by
  simpa only [hyperspecialAct, add_zero] using dualPairAct_mul hχ kV₁ kV₂ kW₁ kW₂ 0 0 0 0
private def glBimultEquiv {n m : ℕ} {E : Type*} [CommRing E]
    (kV : Matrix.GeneralLinearGroup (Fin n) E) (kW : Matrix.GeneralLinearGroup (Fin m) E) :
    Matrix (Fin n) (Fin m) E ≃ Matrix (Fin n) (Fin m) E where
  toFun X := (kV⁻¹).1 * X * kW.1
  invFun Y := kV.1 * Y * (kW⁻¹).1
  left_inv X := by
    dsimp only
    rw [show kV.1 * ((kV⁻¹).1 * X * kW.1) * (kW⁻¹).1 =
      (kV.1 * (kV⁻¹).1) * X * (kW.1 * (kW⁻¹).1) by simp only [Matrix.mul_assoc],
      Units.mul_inv kV, Units.mul_inv kW, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    dsimp only
    rw [show (kV⁻¹).1 * (kV.1 * Y * (kW⁻¹).1) * kW.1 =
      ((kV⁻¹).1 * kV.1) * Y * ((kW⁻¹).1 * kW.1) by simp only [Matrix.mul_assoc],
      Units.inv_mul kV, Units.inv_mul kW, Matrix.one_mul, Matrix.mul_one]
/-- Unitarity of the hyperspecial compact dual-pair action with respect to `schwartzInner`. -/
theorem schwartzInner_hyperspecialAct {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) (kV : GLZ n N d) (kW : GLZ m N d)
    (φ₁ φ₂ : SchwartzZ n m N d) :
    schwartzInner L (hyperspecialAct L kV kW φ₁) (hyperspecialAct L kV kW φ₂) =
      schwartzInner L φ₁ φ₂ := by
  unfold schwartzInner
  congr 1
  rw [show (∑ X, star (hyperspecialAct L kV kW φ₁ X) * hyperspecialAct L kV kW φ₂ X) =
    ∑ X, star (φ₁ (glBimultEquiv kV kW X)) * φ₂ (glBimultEquiv kV kW X) from
    Finset.sum_congr rfl fun X _ ↦ by
      rw [hyperspecialAct_apply hL.2.2.2, hyperspecialAct_apply hL.2.2.2]
      rfl]
  exact Equiv.sum_comp (glBimultEquiv kV kW) fun Y ↦ star (φ₁ Y) * φ₂ Y
/-- Pointwise invariance $\omega_v(k_V, k_W) \varphi_v^0 = \varphi_v^0$ of $\varphi_v^0$. -/
theorem hyperspecialAct_indicator {n m N : ℕ} {d : ZMod N} {L : OscillatorLattice n m N d}
    (hL : IsSelfDualOscillator L) (kV : GLZ n N d) (kW : GLZ m N d) :
    hyperspecialAct L kV kW (latticeIndicator L) = latticeIndicator L := funext fun X ↦ by
  rw [hyperspecialAct_apply hL.2.2.2]
  unfold latticeIndicator
  have hiff : (L.resCard ^ L.congLevel) • ((kV⁻¹).1 * X * kW.1) = 0 ↔
      (L.resCard ^ L.congLevel) • X = 0 :=
    ⟨fun h0 ↦ by
      have h2 := congr_arg (fun M ↦ kV.1 * M * (kW⁻¹).1) h0
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul, Matrix.smul_mul] at h2
      simpa only [show kV.1 * ((kV⁻¹).1 * X * kW.1) * (kW⁻¹).1 = X from
        (glBimultEquiv kV kW).left_inv X] using h2,
     fun h0 ↦ by rw [← Matrix.smul_mul, ← Matrix.mul_smul, h0, Matrix.mul_zero, Matrix.zero_mul]⟩
  simp only [hiff]
private theorem star_stdAddChar {N : ℕ} [NeZero N] (t : ZMod N) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [ZMod.stdAddChar_apply, Complex.star_def, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, ← ZMod.stdAddChar_apply]
/-- Unipotent Hermitian translation operator $\omega_v(u(b))$ on congruence Schwartz space. -/
def unipotentAct {n m N : ℕ} {d : ZMod N} [NeZero N] (L : OscillatorLattice n m N d)
    (b : MatZ m m N d) : SchwartzZ n m N d →ₗ[ℂ] SchwartzZ n m N d where
  toFun φ X := ZMod.stdAddChar (Matrix.trace (b * (Xᴴ * L.gramV.1 * X))).re * φ X
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Additivity homomorphism $\omega_v(u(b_1 + b_2)) = \omega_v(u(b_1)) \circ \omega_v(u(b_2))$. -/
theorem unipotentAct_add {n m N : ℕ} {d : ZMod N} [NeZero N] (L : OscillatorLattice n m N d)
    (b₁ b₂ : MatZ m m N d) :
    unipotentAct L (b₁ + b₂) = (unipotentAct L b₁).comp (unipotentAct L b₂) :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by
    unfold unipotentAct
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Matrix.add_mul,
      Matrix.trace_add, QuadraticAlgebra.re_add, AddChar.map_add_eq_mul, mul_assoc]
/-- Unitarity of unipotent Hermitian translations with respect to `schwartzInner`. -/
theorem schwartzInner_unipotentAct {n m N : ℕ} {d : ZMod N} [NeZero N]
    (L : OscillatorLattice n m N d) (b : MatZ m m N d) (φ₁ φ₂ : SchwartzZ n m N d) :
    schwartzInner L (unipotentAct L b φ₁) (unipotentAct L b φ₂) = schwartzInner L φ₁ φ₂ := by
  unfold schwartzInner unipotentAct
  refine congr_arg _ (Finset.sum_congr rfl fun X _ ↦ ?_)
  simp only [LinearMap.coe_mk, AddHom.coe_mk, star_mul']
  set t := (Matrix.trace (b * (Xᴴ * L.gramV.1 * X))).re
  have hc : star (ZMod.stdAddChar t) * ZMod.stdAddChar t = 1 := by
    rw [star_stdAddChar, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  rw [show star (ZMod.stdAddChar t) * star (φ₁ X) * (ZMod.stdAddChar t * φ₂ X) =
    (star (ZMod.stdAddChar t) * ZMod.stdAddChar t) * (star (φ₁ X) * φ₂ X) by ring, hc, one_mul]
/-- Every unitary automorphism $k_V \in U(H_V)$ commutes with all unipotent translations. -/
theorem unipotentAct_comm_unitaryV {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) {kV : GLZ n N d}
    (hkV : IsUnitaryAut L.gramV.1 kV) (b : MatZ m m N d) :
    (hyperspecialAct L kV 1).comp (unipotentAct L b) =
      (unipotentAct L b).comp (hyperspecialAct L kV 1) := by
  have hinv := isUnitaryAut_inv hkV
  unfold IsUnitaryAut at hinv
  refine LinearMap.ext fun φ ↦ funext fun X ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hyperspecialAct_apply hL.2.2.2]
  unfold unipotentAct
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Units.val_one, Matrix.mul_one]
  rw [hyperspecialAct_apply hL.2.2.2]
  simp only [Units.val_one, Matrix.mul_one, Matrix.conjTranspose_mul]
  rw [show (Xᴴ * (kV⁻¹).1ᴴ) * L.gramV.1 * ((kV⁻¹).1 * X) =
    Xᴴ * ((kV⁻¹).1ᴴ * L.gramV.1 * (kV⁻¹).1) * X by simp only [Matrix.mul_assoc], hinv]
/-- Exact pointwise invariance $\omega_v(u(b)) \varphi_v^0 = \varphi_v^0$ of $\varphi_v^0$. -/
theorem unipotentAct_indicator {n m N : ℕ} {d : ZMod N} [NeZero N] {L : OscillatorLattice n m N d}
    (hL : IsSelfDualOscillator L) (b : MatZ m m N d) :
    unipotentAct L b (latticeIndicator L) = latticeIndicator L := funext fun X ↦ by
  have hN : N = L.resCard ^ (L.congLevel + L.congLevel) :=
    hL.1.2.2.2.trans (congr_arg (L.resCard ^ ·) (two_mul L.congLevel))
  unfold unipotentAct latticeIndicator
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hX
  · rcases matrix_torsion_factor (Nat.le_trans (by decide : 1 ≤ 3) hL.1.1) hN hX with ⟨Y, rfl⟩
    rw [show ((L.resCard ^ L.congLevel) • Y)ᴴ * L.gramV.1 * ((L.resCard ^ L.congLevel) • Y) = 0 by
      rw [Matrix.conjTranspose_nsmul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← pow_add, ← hN]
      exact Matrix.ext fun _ _ ↦ QuadraticAlgebra.ext (by simp) (by simp),
      Matrix.mul_zero, Matrix.trace_zero, QuadraticAlgebra.re_zero,
      AddChar.map_zero_eq_one, mul_one]
  · rw [mul_zero]
/-- Symmetric quadratic-trace pairing $\langle X, Y \rangle_{V,W}$ on congruence matrices. -/
def latticeTracePairing {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d)
    (X Y : MatZ n m N d) : ZMod N :=
  QuadraticAlgebra.trace (Matrix.trace (Xᴴ * L.gramV.1 * Y * L.gramW.1))
/-- Symmetry $\langle Y, X \rangle_{V, W} = \langle X, Y \rangle_{V, W}$ for Hermitian forms. -/
theorem latticeTracePairing_symm {n m N : ℕ} {d : ZMod N} {L : OscillatorLattice n m N d}
    (hL : IsSelfDualOscillator L) (X Y : MatZ n m N d) :
    latticeTracePairing L Y X = latticeTracePairing L X Y := by
  unfold latticeTracePairing
  rw [← QuadraticAlgebra.trace_star (Matrix.trace (Yᴴ * L.gramV.1 * X * L.gramW.1)),
    ← Matrix.trace_conjTranspose]
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hL.2.2.1.2.2.1,
    hL.2.2.1.2.2.2]
  rw [show L.gramW.1 * (Xᴴ * (L.gramV.1 * Y)) = L.gramW.1 * (Xᴴ * L.gramV.1 * Y) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
/-- Left additivity of the trace pairing. -/
theorem latticeTracePairing_add_left {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d)
    (X₁ X₂ Y : MatZ n m N d) : latticeTracePairing L (X₁ + X₂) Y =
      latticeTracePairing L X₁ Y + latticeTracePairing L X₂ Y := by
  unfold latticeTracePairing
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
    Matrix.trace_add, map_add]
private theorem latticeTracePairing_neg_left {n m N : ℕ} {d : ZMod N}
    (L : OscillatorLattice n m N d) (X Y : MatZ n m N d) :
    latticeTracePairing L (-X) Y = -latticeTracePairing L X Y := by
  unfold latticeTracePairing
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.trace_neg, map_neg]
private theorem single_nsmul_zero {n m N K : ℕ} {d : ZMod N} (i : Fin n) (j : Fin m)
    (z : QuadZ N d) (hz : K • z = 0) : K • Matrix.single i j z = 0 := Matrix.ext fun a b ↦ by
  by_cases hab : i = a ∧ j = b
  · simp [Matrix.single, hab, hz]
  · simp [Matrix.single, hab]
private theorem dual_torsion_iff {n m N : ℕ} [NeZero N] {d : ZMod N}
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L)
    {k e : ℕ} (hke : k + e = 2 * L.congLevel) (Y : MatZ n m N d) :
    (L.resCard ^ e) • Y = 0 ↔ ∀ X, (L.resCard ^ k) • X = 0 → latticeTracePairing L X Y = 0 := by
  have hq1 : 1 ≤ L.resCard := Nat.le_trans (by decide : 1 ≤ 3) hL.1.1
  have hNke : N = L.resCard ^ (k + e) := hL.1.2.2.2.trans (congr_arg (L.resCard ^ ·) hke.symm)
  have hNek : N = L.resCard ^ (e + k) := hNke.trans (congr_arg (L.resCard ^ ·) (add_comm k e))
  refine ⟨fun hY X hX ↦ ?_, fun hdual ↦ ?_⟩
  · rcases matrix_torsion_factor hq1 hNke hX with ⟨X₀, rfl⟩
    rcases matrix_torsion_factor hq1 hNek hY with ⟨Y₀, rfl⟩
    unfold latticeTracePairing
    rw [show ((L.resCard ^ e) • X₀)ᴴ * L.gramV.1 * ((L.resCard ^ k) • Y₀) * L.gramW.1 = 0 by
      rw [Matrix.conjTranspose_nsmul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← pow_add, ← hNek]
      exact Matrix.ext fun _ _ ↦ QuadraticAlgebra.ext (by simp) (by simp),
      Matrix.trace_zero, map_zero]
  · have hu2_odd : Odd N := hL.1.2.2.2 ▸ Odd.pow hL.1.2.1
    rcases (ZMod.isUnit_iff_coprime 2 N).mpr (Nat.coprime_two_left.mpr hu2_odd) with ⟨u₂, hu₂⟩
    rcases hL.2.1 with ⟨ud, hud⟩
    set Q : ℕ := L.resCard ^ e
    set Z := L.gramV.1 * Y * L.gramW.1
    have hKQ : (L.resCard ^ k) • (Q : ZMod N) = 0 := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← pow_add, ← hNke, ZMod.natCast_self]
    have hpair (i : Fin n) (j : Fin m) (z : QuadZ N d) (hz : (L.resCard ^ k) • z = 0) :
        2 * (star z * Z i j).re = 0 := by
      have hp := hdual _ (single_nsmul_zero i j z hz)
      unfold latticeTracePairing at hp
      rw [show (Matrix.single i j z)ᴴ * L.gramV.1 * Y * L.gramW.1 = (Matrix.single i j z)ᴴ * Z by
        simp only [Z, Matrix.mul_assoc], trace_single_conj_mul, QuadraticAlgebra.trace_def] at hp
      simpa only [zero_mul, add_zero] using hp
    have ucancel {u : (ZMod N)ˣ} {x : ZMod N} (h : (u : ZMod N) * x = 0) : x = 0 := by
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using
        congr_arg ((↑u⁻¹ : ZMod N) * ·) h
    have hZ0 : Q • Z = 0 := Matrix.ext fun i j ↦ by
      rw [Matrix.smul_apply, Matrix.zero_apply]
      refine QuadraticAlgebra.ext ?_ ?_
      · have hp := hpair i j ⟨(Q : ZMod N), 0⟩ (QuadraticAlgebra.ext hKQ (smul_zero _))
        simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, mul_zero, zero_mul, neg_zero,
          QuadraticAlgebra.re_mul, add_zero] at hp
        change Q • (Z i j).re = 0
        rw [nsmul_eq_mul]
        exact ucancel (u := u₂) (by rwa [hu₂, Nat.cast_ofNat])
      · have hp := hpair i j ⟨0, (Q : ZMod N)⟩ (QuadraticAlgebra.ext (smul_zero _) hKQ)
        simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, zero_mul, zero_add,
          QuadraticAlgebra.re_mul, add_zero] at hp
        change Q • (Z i j).im = 0
        rw [nsmul_eq_mul]
        exact ucancel (u := -u₂ * ud) (by
          rw [Units.val_mul, Units.val_neg, hu₂, hud, Nat.cast_ofNat,
            show -(2 : ZMod N) * d * ((Q : ZMod N) * (Z i j).im) =
              2 * (d * -(Q : ZMod N) * (Z i j).im) by ring, hp])
    rw [show Y = (L.gramV⁻¹).1 * Z * (L.gramW⁻¹).1 by
      simp only [Z]
      rw [show (L.gramV⁻¹).1 * (L.gramV.1 * Y * L.gramW.1) * (L.gramW⁻¹).1 =
        ((L.gramV⁻¹).1 * L.gramV.1) * Y * (L.gramW.1 * (L.gramW⁻¹).1) by
        simp only [Matrix.mul_assoc],
        Units.inv_mul L.gramV, Units.mul_inv L.gramW, Matrix.one_mul, Matrix.mul_one],
      ← Matrix.smul_mul, ← Matrix.mul_smul, hZ0, Matrix.mul_zero, Matrix.zero_mul]
/-- Exact lattice self-duality $\mathcal{L}_v^\# = \mathcal{L}_v$. -/
theorem inIntegralLattice_iff_dual {n m N : ℕ} [NeZero N] {d : ZMod N}
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) (Y : MatZ n m N d) :
    inIntegralLattice L Y ↔ ∀ X, inIntegralLattice L X → latticeTracePairing L X Y = 0 :=
  dual_torsion_iff hL (two_mul L.congLevel).symm Y
/-- Unitary Weyl Fourier operator $\mathcal{F}_v = \omega_v(w_m)$ with Weil index $\gamma_v = 1$. -/
def weylFourierOp {n m N : ℕ} {d : ZMod N} [NeZero N] (L : OscillatorLattice n m N d) :
    SchwartzZ n m N d →ₗ[ℂ] SchwartzZ n m N d where
  toFun φ Y := haarCosetWeight L * ∑ X, φ X * ZMod.stdAddChar (latticeTracePairing L X Y)
  map_add' _ _ := funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem weylFourier_torsion_ind {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) {k e : ℕ}
    (hke : k + e = 2 * L.congLevel) (Y : MatZ n m N d) :
    weylFourierOp L (fun X ↦ if (L.resCard ^ k) • X = 0 then (1 : ℂ) else 0) Y =
      haarCosetWeight L * ((L.resCard : ℂ) ^ (2 * k * n * m)) *
        if (L.resCard ^ e) • Y = 0 then 1 else 0 := by
  unfold weylFourierOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  set S : ℂ := ∑ X : { X : MatZ n m N d // (L.resCard ^ k) • X = 0 },
    ZMod.stdAddChar (latticeTracePairing L X.1 Y)
  have hsub : (∑ X, (if (L.resCard ^ k) • X = 0 then (1 : ℂ) else 0) *
      ZMod.stdAddChar (latticeTracePairing L X Y)) = S := by
    rw [show (∑ X, (if (L.resCard ^ k) • X = 0 then (1 : ℂ) else 0) *
          ZMod.stdAddChar (latticeTracePairing L X Y)) =
        ∑ X, if (L.resCard ^ k) • X = 0 then ZMod.stdAddChar (latticeTracePairing L X Y) else 0 from
      Finset.sum_congr rfl fun X _ ↦ by
        by_cases hX : (L.resCard ^ k) • X = 0
        · simp [hX]
        · simp [hX], ← Finset.sum_filter]
    exact Finset.sum_bij (fun X hX ↦ ⟨X, (Finset.mem_filter.mp hX).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsub]
  by_cases hY : (L.resCard ^ e) • Y = 0
  · have hall := (dual_torsion_iff hL hke Y).mp hY
    rw [ite_pos hY, show S = ∑ _a : { X : MatZ n m N d // (L.resCard ^ k) • X = 0 }, (1 : ℂ) from
      Finset.sum_congr rfl fun a _ ↦ by rw [hall a.1 a.2, AddChar.map_zero_eq_one],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      matrix_torsion_card d (Nat.le_trans (by decide : 1 ≤ 3) hL.1.1)
        (hL.1.2.2.2.trans (congr_arg (L.resCard ^ ·) hke.symm)), Nat.cast_pow, mul_one]
  · have hnot := mt (dual_torsion_iff hL hke Y).mpr hY
    push Not at hnot
    rcases hnot with ⟨X₀, hX₀, hne⟩
    let sh : { X : MatZ n m N d // (L.resCard ^ k) • X = 0 } ≃
        { X : MatZ n m N d // (L.resCard ^ k) • X = 0 } :=
      ⟨fun a ↦ ⟨a.1 + X₀, by rw [smul_add, a.2, hX₀, add_zero]⟩,
       fun a ↦ ⟨a.1 - X₀, by rw [smul_sub, a.2, hX₀, sub_zero]⟩,
       fun a ↦ Subtype.ext (add_sub_cancel_right a.1 X₀),
       fun a ↦ Subtype.ext (sub_add_cancel a.1 X₀)⟩
    have hshift : S = ZMod.stdAddChar (latticeTracePairing L X₀ Y) * S := by
      conv_lhs => rw [show S = ∑ a : { X : MatZ n m N d // (L.resCard ^ k) • X = 0 },
          ZMod.stdAddChar (latticeTracePairing L (a.1 + X₀) Y) from
        (Equiv.sum_comp sh fun a ↦ ZMod.stdAddChar (latticeTracePairing L a.1 Y)).symm]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [latticeTracePairing_add_left, AddChar.map_add_eq_mul, mul_comm]
    have hne1 : ZMod.stdAddChar (latticeTracePairing L X₀ Y) ≠ 1 := fun h1 ↦
      hne (ZMod.injective_stdAddChar (by rwa [← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at h1))
    have hS0 : S = 0 := (mul_eq_zero.mp (show
        (ZMod.stdAddChar (latticeTracePairing L X₀ Y) - 1) * S = 0 by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact hshift.symm)).resolve_left (sub_ne_zero.mpr hne1)
    rw [ite_neg hY, hS0, mul_zero, mul_zero]
/-- Fixed-point Fourier self-duality $\mathcal{F}_v(\varphi_v^0) = \varphi_v^0$. -/
theorem weylFourierOp_indicator {n m N : ℕ} {d : ZMod N} [NeZero N] {L : OscillatorLattice n m N d}
    (hL : IsSelfDualOscillator L) : weylFourierOp L (latticeIndicator L) = latticeIndicator L :=
  funext fun Y ↦ by
    change weylFourierOp L (fun X ↦ if (L.resCard ^ L.congLevel) • X = 0 then (1 : ℂ) else 0) Y = _
    rw [weylFourier_torsion_ind hL (two_mul L.congLevel).symm Y, haarCosetWeight, latticeIndicator,
      inv_mul_cancel₀ (resCard_pow_ne_zero hL.1.1 _), one_mul]
private theorem sum_full_pairing_orthog {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) (W : MatZ n m N d) :
    (∑ Y, ZMod.stdAddChar (latticeTracePairing L W Y)) =
      if W = 0 then ((L.resCard : ℂ) ^ (4 * L.congLevel * n * m)) else 0 := by
  have hW_symm : (∑ Y, ZMod.stdAddChar (latticeTracePairing L W Y)) =
      ∑ Y, (if (L.resCard ^ (2 * L.congLevel)) • Y = 0 then (1 : ℂ) else 0) *
        ZMod.stdAddChar (latticeTracePairing L Y W) :=
    Finset.sum_congr rfl fun Y _ ↦ by
      rw [ite_pos (by
        rw [← hL.1.2.2.2]
        exact Matrix.ext fun _ _ ↦ QuadraticAlgebra.ext (by simp) (by simp)),
        one_mul, latticeTracePairing_symm hL]
  have hval := weylFourier_torsion_ind hL (Nat.add_zero (2 * L.congLevel)) W
  unfold weylFourierOp at hval
  simp only [LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_smul] at hval
  rw [mul_assoc] at hval
  rw [hW_symm, mul_left_cancel₀ (haarCosetWeight_ne_zero hL.1.1) hval,
    show 2 * (2 * L.congLevel) * n * m = 4 * L.congLevel * n * m by ring]
  by_cases hW0 : W = 0
  · simp [hW0]
  · simp [hW0]
/-- Parity reflection $(\mathcal{F}_v^2 \varphi)(Z) = \varphi(-Z)$ of the Weyl Fourier square. -/
theorem weylFourierOp_sq_apply {n m N : ℕ} {d : ZMod N} [NeZero N] {L : OscillatorLattice n m N d}
    (hL : IsSelfDualOscillator L) (φ : SchwartzZ n m N d) (Z : MatZ n m N d) :
    weylFourierOp L (weylFourierOp L φ) Z = φ (-Z) := by
  unfold weylFourierOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hsum : (∑ Y, (haarCosetWeight L * ∑ X, φ X * ZMod.stdAddChar (latticeTracePairing L X Y)) *
        ZMod.stdAddChar (latticeTracePairing L Y Z)) =
      haarCosetWeight L * ∑ X, φ X * ∑ Y, ZMod.stdAddChar (latticeTracePairing L (X + Z) Y) := by
    rw [show (∑ Y, (haarCosetWeight L * ∑ X, φ X * ZMod.stdAddChar (latticeTracePairing L X Y)) *
          ZMod.stdAddChar (latticeTracePairing L Y Z)) =
      haarCosetWeight L * ∑ Y, ∑ X, φ X * (ZMod.stdAddChar (latticeTracePairing L X Y) *
        ZMod.stdAddChar (latticeTracePairing L Z Y)) by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      rw [latticeTracePairing_symm hL Y Z, mul_assoc, Finset.sum_mul]
      exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by ring), Finset.sum_comm]
    refine congr_arg _ (Finset.sum_congr rfl fun X _ ↦ ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y _ ↦ by
      rw [← AddChar.map_add_eq_mul, latticeTracePairing_add_left]
  rw [hsum, show (∑ X, φ X * ∑ Y, ZMod.stdAddChar (latticeTracePairing L (X + Z) Y)) =
      φ (-Z) * ((L.resCard : ℂ) ^ (4 * L.congLevel * n * m)) by
    rw [Finset.sum_eq_single (-Z)]
    · rw [sum_full_pairing_orthog hL, neg_add_cancel, ite_pos rfl]
    · exact fun X _ hne ↦ by
        rw [sum_full_pairing_orthog hL, ite_neg fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0),
          mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ (-Z)) hmem]
  unfold haarCosetWeight
  set C : ℂ := (L.resCard : ℂ) ^ (2 * L.congLevel * n * m)
  rw [show (4 * L.congLevel * n * m) = (2 * L.congLevel * n * m) + (2 * L.congLevel * n * m) by
    ring, pow_add, show C⁻¹ * (C⁻¹ * (φ (-Z) * (C * C))) = (C⁻¹ * C) * (C⁻¹ * C) * φ (-Z) by ring,
    inv_mul_cancel₀ (resCard_pow_ne_zero hL.1.1 _), one_mul, one_mul]
/-- Plancherel unitarity of $\mathcal{F}_v$ with respect to `schwartzInner`. -/
theorem schwartzInner_weylFourierOp {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) (φ₁ φ₂ : SchwartzZ n m N d) :
    schwartzInner L (weylFourierOp L φ₁) (weylFourierOp L φ₂) = schwartzInner L φ₁ φ₂ := by
  have hwh : star (haarCosetWeight L) = haarCosetWeight L := by
    rw [haarCosetWeight, star_inv₀, star_pow, Complex.star_def, map_natCast]
  have hadj (ψ : SchwartzZ n m N d) : schwartzInner L (weylFourierOp L φ₁) ψ =
      schwartzInner L φ₁ (fun X ↦ weylFourierOp L ψ (-X)) := by
    unfold schwartzInner weylFourierOp
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    rw [show (∑ Y, star (haarCosetWeight L * ∑ X, φ₁ X *
          ZMod.stdAddChar (latticeTracePairing L X Y)) * ψ Y) =
        ∑ Y, ∑ X, star (φ₁ X) * (haarCosetWeight L *
          (ψ Y * ZMod.stdAddChar (latticeTracePairing L Y (-X)))) from
      Finset.sum_congr rfl fun Y _ ↦ by
        rw [star_mul', hwh, star_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [star_mul', star_stdAddChar, ← latticeTracePairing_neg_left,
          latticeTracePairing_symm hL (-X) Y]
        ring, Finset.sum_comm]
    exact Finset.sum_congr rfl fun X _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hadj (weylFourierOp L φ₂)]
  exact congr_arg (schwartzInner L φ₁) (funext fun X ↦ by rw [weylFourierOp_sq_apply hL, neg_neg])
/-- Involution law $\mathcal{F}_v^2 \varphi = \varphi$ on even Schwartz functions. -/
theorem weylFourierOp_sq_of_even {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L)
    {φ : SchwartzZ n m N d} (heven : ∀ X, φ (-X) = φ X) :
    weylFourierOp L (weylFourierOp L φ) = φ :=
  funext fun X ↦ by rw [weylFourierOp_sq_apply hL, heven]
/-- Exact order-$4$ periodicity $\mathcal{F}_v^4 = \mathrm{id}$ of the Weyl Fourier operator. -/
theorem weylFourierOp_pow_four {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) (φ : SchwartzZ n m N d) :
    (weylFourierOp L ^ 4) φ = φ := funext fun X ↦ by
  change weylFourierOp L (weylFourierOp L (weylFourierOp L (weylFourierOp L φ))) X = φ X
  rw [weylFourierOp_sq_apply hL, weylFourierOp_sq_apply hL, neg_neg]
/-- Every unitary automorphism $k_V \in U(H_V)$ commutes with $\mathcal{F}_v$. -/
theorem weylFourierOp_comm_unitaryV {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L)
    {kV : GLZ n N d} (hkV : IsUnitaryAut L.gramV.1 kV) :
    (weylFourierOp L).comp (hyperspecialAct L kV 1) =
      (hyperspecialAct L kV 1).comp (weylFourierOp L) := by
  refine LinearMap.ext fun φ ↦ funext fun Y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hyperspecialAct_apply hL.2.2.2]
  simp only [Units.val_one, Matrix.mul_one]
  unfold weylFourierOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  rw [show (∑ X, hyperspecialAct L kV 1 φ X * ZMod.stdAddChar (latticeTracePairing L X Y)) =
    ∑ X, φ (glBimultEquiv kV 1 X) * ZMod.stdAddChar (latticeTracePairing L X Y) from
    Finset.sum_congr rfl fun X _ ↦ by
      rw [hyperspecialAct_apply hL.2.2.2]
      rfl,
    show (∑ X, φ (glBimultEquiv kV 1 X) * ZMod.stdAddChar (latticeTracePairing L X Y)) =
      ∑ U, φ (glBimultEquiv kV 1 ((glBimultEquiv kV 1).symm U)) *
        ZMod.stdAddChar (latticeTracePairing L ((glBimultEquiv kV 1).symm U) Y) from
      ((glBimultEquiv kV 1).symm.sum_comp
        (fun X ↦ φ (glBimultEquiv kV 1 X) * ZMod.stdAddChar (latticeTracePairing L X Y))).symm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [(glBimultEquiv kV 1).apply_symm_apply U]
  have hrel : kV.1ᴴ * L.gramV.1 = L.gramV.1 * (kV⁻¹).1 := by
    simpa only [Matrix.mul_assoc, Units.mul_inv kV, Matrix.mul_one] using
      congr_arg (fun M ↦ M * (kV⁻¹).1) hkV
  congr 2
  unfold latticeTracePairing glBimultEquiv
  simp only [Equiv.coe_fn_symm_mk, inv_one, Units.val_one, Matrix.mul_one, Matrix.conjTranspose_mul]
  exact congr_arg QuadraticAlgebra.trace (congr_arg Matrix.trace (by
    rw [show (Uᴴ * kV.1ᴴ) * L.gramV.1 * Y * L.gramW.1 =
      Uᴴ * (kV.1ᴴ * L.gramV.1) * Y * L.gramW.1 by simp only [Matrix.mul_assoc], hrel]
    simp only [Matrix.mul_assoc]))
/-! ### 4. Hyperspecial Fixed Line, Cartan Matrix Coefficients, and Sharpness -/
/-- Integral Heisenberg polarization translation $(T(Y_0) \varphi)(X) = \varphi(X + Y_0)$. -/
def latticeTranslateOp {n m N : ℕ} {d : ZMod N} (Y₀ : MatZ n m N d) :
    SchwartzZ n m N d →ₗ[ℂ] SchwartzZ n m N d where
  toFun φ X := φ (X + Y₀)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Integral lattice translations preserve the characteristic spherical vector $\varphi_v^0$. -/
theorem latticeTranslateOp_indicator {n m N : ℕ} {d : ZMod N} {L : OscillatorLattice n m N d}
    {Y₀ : MatZ n m N d} (hY₀ : inIntegralLattice L Y₀) :
    latticeTranslateOp Y₀ (latticeIndicator L) = latticeIndicator L := funext fun X ↦ by
  unfold latticeTranslateOp latticeIndicator
  simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_add]
  rw [show (L.resCard ^ L.congLevel) • Y₀ = 0 from hY₀, add_zero]
/-- Fourier--translation phase modulation law $\mathcal{F}_v(T(Y_0) \varphi)(Z)$. -/
theorem weylFourierOp_translate {n m N : ℕ} {d : ZMod N} [NeZero N] {L : OscillatorLattice n m N d}
    (Y₀ : MatZ n m N d) (φ : SchwartzZ n m N d) (Z : MatZ n m N d) :
    weylFourierOp L (latticeTranslateOp Y₀ φ) Z =
      ZMod.stdAddChar (-latticeTracePairing L Y₀ Z) * weylFourierOp L φ Z := by
  unfold weylFourierOp latticeTranslateOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, mul_comm (ZMod.stdAddChar _), mul_assoc]
  congr 1
  rw [Finset.mul_sum, show (∑ X : MatZ n m N d, φ (X + Y₀) *
      ZMod.stdAddChar (latticeTracePairing L X Z)) =
    ∑ U : MatZ n m N d, φ ((U + -Y₀) + Y₀) * ZMod.stdAddChar (latticeTracePairing L (U + -Y₀) Z)
    from (Equiv.sum_comp (Equiv.addRight (-Y₀))
      (fun X ↦ φ (X + Y₀) * ZMod.stdAddChar (latticeTracePairing L X Z))).symm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [neg_add_cancel_right, latticeTracePairing_add_left, latticeTracePairing_neg_left,
    AddChar.map_add_eq_mul]
  ring
/-- Submodule of Schwartz vectors fixed by $B_{\mathcal{O}}$, $\mathcal{F}_v$, $K$, and $u(b)$. -/
def sphericalFixedSubmodule {n m N : ℕ} {d : ZMod N} [NeZero N]
    (L : OscillatorLattice n m N d) : Submodule ℂ (SchwartzZ n m N d) where
  carrier := { φ |
    (∀ Y₀, inIntegralLattice L Y₀ → latticeTranslateOp Y₀ φ = φ) ∧ weylFourierOp L φ = φ ∧
      (∀ kV kW, IsUnitaryAut L.gramV.1 kV → IsUnitaryAut L.gramW.1 kW →
        hyperspecialAct L kV kW φ = φ) ∧ (∀ b, bᴴ = b → unipotentAct L b φ = φ) }
  zero_mem' := ⟨fun _ _ ↦ map_zero _, map_zero _, fun _ _ _ _ ↦ map_zero _, fun _ _ ↦ map_zero _⟩
  add_mem' h₁ h₂ := ⟨fun Y₀ hY ↦ by rw [map_add, h₁.1 Y₀ hY, h₂.1 Y₀ hY],
    by rw [map_add, h₁.2.1, h₂.2.1],
    fun kV kW hkV hkW ↦ by rw [map_add, h₁.2.2.1 kV kW hkV hkW, h₂.2.2.1 kV kW hkV hkW],
    fun b hb ↦ by rw [map_add, h₁.2.2.2 b hb, h₂.2.2.2 b hb]⟩
  smul_mem' _ _ h := ⟨fun Y₀ hY ↦ by rw [map_smul, h.1 Y₀ hY], by rw [map_smul, h.2.1],
    fun kV kW hkV hkW ↦ by rw [map_smul, h.2.2.1 kV kW hkV hkW],
    fun b hb ↦ by rw [map_smul, h.2.2.2 b hb]⟩
/-- The canonical lattice indicator $\varphi_v^0$ belongs to `sphericalFixedSubmodule`. -/
theorem mem_sphericalFixed_indicator {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) :
    latticeIndicator L ∈ sphericalFixedSubmodule L :=
  ⟨fun _ hY ↦ latticeTranslateOp_indicator hY, weylFourierOp_indicator hL,
    fun kV kW _ _ ↦ hyperspecialAct_indicator hL kV kW, fun b _ ↦ unipotentAct_indicator hL b⟩
/-- Uniqueness up to scalar: any $B_{\mathcal{O}}$-invariant $\mathcal{F}_v$-fixed vector is
$\varphi(0) \cdot \varphi_v^0$. -/
theorem eq_smul_indicator_of_fixed {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) {φ : SchwartzZ n m N d}
    (htr : ∀ Y₀, inIntegralLattice L Y₀ → latticeTranslateOp Y₀ φ = φ)
    (hF : weylFourierOp L φ = φ) : φ = φ 0 • latticeIndicator L := funext fun Z ↦ by
  rw [Pi.smul_apply, smul_eq_mul]
  unfold latticeIndicator
  by_cases hZ : (L.resCard ^ L.congLevel) • Z = 0
  · rw [ite_pos hZ, mul_one]
    simpa [latticeTranslateOp] using congr_fun (htr Z hZ) 0
  · rw [ite_neg hZ, mul_zero]
    have hnot := mt (inIntegralLattice_iff_dual hL Z).mpr hZ
    push Not at hnot
    rcases hnot with ⟨Y₀, hY₀, hne⟩
    have hmod : φ Z = ZMod.stdAddChar (-latticeTracePairing L Y₀ Z) * φ Z := by
      rw [← hF, ← weylFourierOp_translate, htr Y₀ hY₀]
    have hne1 : ZMod.stdAddChar (-latticeTracePairing L Y₀ Z) ≠ 1 := fun h1 ↦
      hne (neg_eq_zero.mp (ZMod.injective_stdAddChar
        (by rwa [← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at h1)))
    exact (mul_eq_zero.mp (show (ZMod.stdAddChar (-latticeTracePairing L Y₀ Z) - 1) * φ Z = 0 by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact hmod.symm)).resolve_left (sub_ne_zero.mpr hne1)
/-- The hyperspecial spherical fixed submodule equals $\mathbb{C} \cdot \varphi_v^0$. -/
theorem sphericalFixed_eq_span {n m N : ℕ} {d : ZMod N} [NeZero N] {L : OscillatorLattice n m N d}
    (hL : IsSelfDualOscillator L) :
    sphericalFixedSubmodule L = Submodule.span ℂ {latticeIndicator L} :=
  le_antisymm (fun φ hφ ↦ by
    rw [eq_smul_indicator_of_fixed hL hφ.1 hφ.2.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_sphericalFixed_indicator hL)))
/-- One-dimensionality $\dim_{\mathbb{C}} \mathcal{S}^{K_{V_v} \times B_{\mathcal{O}}} = 1$. -/
theorem finrank_sphericalFixed {n m N : ℕ} {d : ZMod N} [NeZero N] {L : OscillatorLattice n m N d}
    (hL : IsSelfDualOscillator L) : Module.finrank ℂ (sphericalFixedSubmodule L) = 1 := by
  rw [sphericalFixed_eq_span hL]
  exact finrank_span_singleton (latticeIndicator_ne_zero L)
/-- Indicator of a congruence sublattice $\Lambda_e = \{ X \mid q_v^e X = 0 \}$. -/
def sublatticeInd {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d) (e : ℕ)
    (X : MatZ n m N d) : ℂ := if (L.resCard ^ e) • X = 0 then 1 else 0
/-- Indicator of the dual congruence overlattice $\Lambda_e^\# = \{ Y \mid q_v^{r+s} Y = 0 \}$. -/
def dualSublatticeInd {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d) (s : ℕ)
    (Y : MatZ n m N d) : ℂ := if (L.resCard ^ (L.congLevel + s)) • Y = 0 then 1 else 0
/-- Unitary Cartan-dilated lattice vector at complementary congruence exponents $e + c = r$. -/
def cartanDilateVec {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d) (e c : ℕ) :
    SchwartzZ n m N d := (evalUnramifiedChar L.splitChar.valV (m * c : ℤ) *
      ((L.resCard : ℂ) ^ (c * n * m))) • sublatticeInd L e
/-- Normalized spherical matrix coefficient along signed Cartan torus cosets $(c_V, c_W)$. -/
def sphericalMatrixCoeff {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d) {kV : ℕ}
    (cV : Fin kV → ℤ) (cW : Fin m → ℤ) : ℂ := evalUnramifiedChar L.splitChar.valW (∑ i, cV i) *
      evalUnramifiedChar L.splitChar.valV (∑ j, cW j) *
      ((L.resCard : ℂ) ^ (m * ∑ i, (cV i).natAbs + n * ∑ j, (cW j).natAbs))⁻¹
/-- At the hyperspecial identity coset $(0, 0)$, the spherical matrix coefficient equals $1$. -/
@[scoped simp] theorem sphericalMatrixCoeff_zero {n m N kV : ℕ} {d : ZMod N}
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) :
    sphericalMatrixCoeff L (0 : Fin kV → ℤ) 0 = 1 := by
  unfold sphericalMatrixCoeff
  simp only [Pi.zero_apply, Finset.sum_const_zero, Int.natAbs_zero, mul_zero, add_zero, pow_zero,
    inv_one, evalUnramifiedChar_zero hL.2.2.2.2, evalUnramifiedChar_zero hL.2.2.2.1, mul_one]
/-- Inner product of $\varphi_v^0$ against `cartanDilateVec` reproduces `sphericalMatrixCoeff`. -/
theorem schwartzInner_eq_sphericalCoeff {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) {e c : ℕ}
    (hec : e + c = L.congLevel) : schwartzInner L (latticeIndicator L) (cartanDilateVec L e c) =
      sphericalMatrixCoeff L (0 : Fin n → ℤ) (fun _ ↦ (c : ℤ)) := by
  unfold schwartzInner latticeIndicator cartanDilateVec sublatticeInd sphericalMatrixCoeff
    haarCosetWeight
  have hinc (X : MatZ n m N d) (hX : (L.resCard ^ e) • X = 0) :
      (L.resCard ^ L.congLevel) • X = 0 := by rw [← hec, add_comm, pow_add, mul_smul, hX, smul_zero]
  set κ := evalUnramifiedChar L.splitChar.valV (m * c : ℤ) * ((L.resCard : ℂ) ^ (c * n * m))
  rw [show (∑ X : MatZ n m N d,
      star (if (L.resCard ^ L.congLevel) • X = 0 then (1 : ℂ) else 0) *
        (κ • fun Y ↦ if (L.resCard ^ e) • Y = 0 then (1 : ℂ) else 0) X) =
      κ * ∑ X : MatZ n m N d, if (L.resCard ^ e) • X = 0 then (1 : ℂ) else 0 by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hX : (L.resCard ^ e) • X = 0
    · rw [ite_pos hX, ite_pos (hinc X hX), star_one, one_mul]
    · rw [ite_neg hX, mul_zero, mul_zero],
    Finset.sum_boole, ← Fintype.card_subtype,
    matrix_torsion_card d (Nat.le_trans (by decide : 1 ≤ 3) hL.1.1)
      (hL.1.2.2.2.trans (congr_arg (L.resCard ^ ·)
        (by omega : 2 * L.congLevel = e + (L.congLevel + c)))), Nat.cast_pow]
  simp only [κ, Pi.zero_apply, Finset.sum_const_zero, Int.natAbs_zero, mul_zero, zero_add,
    evalUnramifiedChar_zero hL.2.2.2.2, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Int.natAbs_natCast, Nat.cast_id]
  rw [show 2 * L.congLevel * n * m = (2 * e * n * m + c * n * m) + n * (m * c) by
    rw [← hec]
    ring, pow_add, mul_inv, mul_assoc (evalUnramifiedChar _ _), ← pow_add,
    show c * n * m + 2 * e * n * m = 2 * e * n * m + c * n * m by ring]
  set A : ℂ := (L.resCard : ℂ) ^ (2 * e * n * m + c * n * m)
  set B : ℂ := (L.resCard : ℂ) ^ (n * (m * c))
  rw [show (A⁻¹ * B⁻¹) * (evalUnramifiedChar L.splitChar.valV (↑m * ↑c) * A) =
    (A⁻¹ * A) * (evalUnramifiedChar L.splitChar.valV (↑m * ↑c) * B⁻¹) by ring,
    inv_mul_cancel₀ (resCard_pow_ne_zero hL.1.1 _), one_mul]
/-- Strict Howe--Moore contractivity $|\Phi_L(c_V, c_W)| < 1$ on nontrivial Cartan cosets. -/
theorem norm_sphericalCoeff_lt_one {n m N kV : ℕ} {d : ZMod N} {L : OscillatorLattice n m N d}
    (hL : IsSelfDualOscillator L) {cV : Fin kV → ℤ} {cW : Fin m → ℤ}
    (hpos : 1 ≤ m * ∑ i, (cV i).natAbs + n * ∑ j, (cW j).natAbs) :
    ‖sphericalMatrixCoeff L cV cW‖ < 1 := by
  unfold sphericalMatrixCoeff
  rw [norm_mul, norm_mul, norm_evalUnramifiedChar hL.2.2.2.2, norm_evalUnramifiedChar hL.2.2.2.1,
    one_mul, one_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hq3 : (3 : ℝ) ≤ (L.resCard : ℝ) := by exact_mod_cast hL.1.1
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by omega))
/-- Howe--Moore exponential vanishing of `sphericalMatrixCoeff` along Cartan rays $r \to \infty$. -/
theorem tendsto_sphericalCoeff_ray {n m N : ℕ} {d : ZMod N} {L : OscillatorLattice n m N d}
    (hL : IsSelfDualOscillator L) :
    Tendsto (fun r : ℕ ↦ ‖sphericalMatrixCoeff L (0 : Fin n → ℤ) (fun _ ↦ (r : ℤ))‖)
      atTop (nhds 0) := by
  rw [show (fun r : ℕ ↦ ‖sphericalMatrixCoeff L (0 : Fin n → ℤ) (fun _ ↦ (r : ℤ))‖) =
      fun r : ℕ ↦ (((L.resCard : ℝ) ^ (n * m))⁻¹) ^ r from funext fun r ↦ by
    unfold sphericalMatrixCoeff
    simp only [Pi.zero_apply, Finset.sum_const_zero, Int.natAbs_zero, mul_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Int.natAbs_natCast,
      Nat.cast_id, norm_mul, norm_evalUnramifiedChar hL.2.2.2.2,
      norm_evalUnramifiedChar hL.2.2.2.1, one_mul, norm_inv, norm_pow, Complex.norm_natCast,
      ← inv_pow, ← pow_mul, mul_assoc]]
  have hq3 : (3 : ℝ) ≤ (L.resCard : ℝ) := by exact_mod_cast hL.1.1
  have hnm : 1 ≤ n * m := Nat.mul_pos hL.2.2.1.1 hL.2.2.1.2.1
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (pow_nonneg (by linarith) _))
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by omega)))
/-- Sharpness counterexample: $\mathcal{F}_v(\mathbf{1}_{\Lambda_e}) = q_v^{-(4snm)/2}
\mathbf{1}_{\Lambda_e^\#}$ for $e + s = r$ (over `[CharZero ℝ]`). -/
theorem weylFourier_sublatticeInd {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) {e s : ℕ}
    (hes : e + s = L.congLevel) : weylFourierOp L (sublatticeInd L e) =
      (((L.resCard : ℝ) ^ (-(4 * s * n * m : ℝ) / 2) : ℝ) : ℂ) • dualSublatticeInd L s := by
  funext Y
  change weylFourierOp L (fun X ↦ if (L.resCard ^ e) • X = 0 then (1 : ℂ) else 0) Y = _
  rw [weylFourier_torsion_ind hL (by omega : e + (L.congLevel + s) = 2 * L.congLevel) Y,
    Pi.smul_apply, smul_eq_mul]
  unfold haarCosetWeight dualSublatticeInd
  congr 1
  have hpos : (0 : ℝ) < (L.resCard : ℝ) :=
    by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 3) hL.1.1
  rw [show ((L.resCard : ℝ) ^ (-(4 * s * n * m : ℝ) / 2)) =
      (((L.resCard : ℝ) ^ (2 * s * n * m))⁻¹) by
    rw [show -(4 * s * n * m : ℝ) / 2 = -((2 * s * n * m : ℕ) : ℝ) by
      push_cast
      ring, Real.rpow_neg (le_of_lt hpos), Real.rpow_natCast]]
  push_cast
  set E : ℂ := (L.resCard : ℂ) ^ (2 * e * n * m)
  rw [show 2 * L.congLevel * n * m = 2 * e * n * m + 2 * s * n * m by
    rw [← hes]
    ring, pow_add, mul_inv,
    show (E⁻¹ * ((L.resCard : ℂ) ^ (2 * s * n * m))⁻¹) * E =
      (E⁻¹ * E) * ((L.resCard : ℂ) ^ (2 * s * n * m))⁻¹ by ring,
    inv_mul_cancel₀ (resCard_pow_ne_zero hL.1.1 _), one_mul]
/-- Sharpness counterexample: for $s \ge 1$, $\mathcal{F}_v(\mathbf{1}_{\Lambda_e})$ shifts both
amplitude at $0$ and support onto $\Lambda_e^\#$. -/
theorem weylFourier_sublattice_ne_self {n m N : ℕ} {d : ZMod N} [NeZero N]
    {L : OscillatorLattice n m N d} (hL : IsSelfDualOscillator L) {e s : ℕ} (hs : 1 ≤ s)
    (hes : e + s = L.congLevel) : weylFourierOp L (sublatticeInd L e) 0 ≠ sublatticeInd L e 0 ∧
      ∃ Y, dualSublatticeInd L s Y = 1 ∧ sublatticeInd L e Y = 0 := by
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · rw [weylFourier_sublatticeInd hL hes, Pi.smul_apply, smul_eq_mul] at h1
    unfold dualSublatticeInd sublatticeInd at h1
    simp only [smul_zero, ↓reduceIte, mul_one] at h1
    have hr := congr_arg Complex.re h1
    rw [Complex.ofReal_re, Complex.one_re] at hr
    have hq3 : (3 : ℝ) ≤ (L.resCard : ℝ) := by exact_mod_cast hL.1.1
    have hpos : (0 : ℝ) < (s : ℝ) * (n : ℝ) * (m : ℝ) :=
      mul_pos (mul_pos (by exact_mod_cast hs) (by exact_mod_cast hL.2.2.1.1))
        (by exact_mod_cast hL.2.2.1.2.1)
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by linarith : (1 : ℝ) < L.resCard)
      (by linarith : -(4 * (s : ℝ) * (n : ℝ) * (m : ℝ)) / 2 < 0)]
  · let i₀ : Fin n := ⟨0, hL.2.2.1.1⟩
    let j₀ : Fin m := ⟨0, hL.2.2.1.2.1⟩
    let Q : ℕ := L.resCard ^ L.congLevel
    have hqpos := Nat.lt_of_lt_of_le (by decide : 0 < 3) hL.1.1
    refine ⟨Matrix.single i₀ j₀ ⟨(Q : ZMod N), 0⟩, ite_pos ?_ _ _, ite_neg (fun h0 ↦ ?_) _ _⟩
    · have hQQ : Q • (Q : ZMod N) = 0 := by
        rw [nsmul_eq_mul, ← Nat.cast_mul, show Q * Q = N by
          dsimp only [Q]
          rw [← pow_add, ← two_mul]
          exact hL.1.2.2.2.symm, ZMod.natCast_self]
      have h0 := single_nsmul_zero (d := d) (K := Q) i₀ j₀ ⟨(Q : ZMod N), 0⟩
        (QuadraticAlgebra.ext hQQ (smul_zero _))
      rw [add_comm L.congLevel s, pow_add, mul_smul, h0, smul_zero]
    · have hent := congr_arg QuadraticAlgebra.re (congr_fun (congr_fun h0 i₀) j₀)
      simp only [Matrix.smul_apply, Matrix.single_apply_same, Matrix.zero_apply,
        QuadraticAlgebra.re_zero] at hent
      change (L.resCard ^ e) • (Q : ZMod N) = 0 at hent
      rw [nsmul_eq_mul, ← Nat.cast_mul] at hent
      have hlt : L.resCard ^ e * Q < N := lt_of_lt_of_eq (by
        dsimp only [Q]
        rw [← pow_add]
        exact Nat.pow_lt_pow_right (Nat.lt_of_lt_of_le (by decide : 1 < 3) hL.1.1) (by omega))
        hL.1.2.2.2.symm
      have hv := congr_arg ZMod.val hent
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      have hpos : 0 < L.resCard ^ e * Q := Nat.mul_pos (Nat.pow_pos hqpos) (Nat.pow_pos hqpos)
      omega
/-- Norm-one determinant element $\det(k_V) \in U^1(E)$ of a unitary automorphism. -/
def unitaryDetElem {n : ℕ} {E : Type*} [CommRing E] [StarRing E] {H : Matrix (Fin n) (Fin n) E}
    {k : Matrix.GeneralLinearGroup (Fin n) E} (hdet : IsUnit H.det) (hk : IsUnitaryAut H k) :
    unitary E := ⟨Matrix.det k.1, Unitary.mem_iff.mpr ⟨det_norm_one_of_isUnitaryAut hdet hk,
      (mul_comm _ _).trans (det_norm_one_of_isUnitaryAut hdet hk)⟩⟩
/-- Ramified norm-one splitting character action twisting $(k_V, k_W)$ by $\chi_U(\det k_V)$. -/
def ramifiedSplitAct {n m N : ℕ} {d : ZMod N} (L : OscillatorLattice n m N d)
    (χU : unitary (QuadZ N d) →* ℂˣ) (kV : GLZ n N d) (hkV : IsUnitaryAut L.gramV.1 kV)
    (kW : GLZ m N d) : SchwartzZ n m N d →ₗ[ℂ] SchwartzZ n m N d where
  toFun φ X := (χU (unitaryDetElem (Matrix.GeneralLinearGroup.det L.gramV).isUnit hkV) : ℂ) *
    φ ((kV⁻¹).1 * X * kW.1)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Sharpness counterexample: $\chi_U(\det k_V) \neq 1$ obstructs invariance of $\varphi_v^0$. -/
theorem ramifiedSplitAct_ne_indicator {n m N : ℕ} {d : ZMod N} {L : OscillatorLattice n m N d}
    {χU : unitary (QuadZ N d) →* ℂˣ} {kV : GLZ n N d} (hkV : IsUnitaryAut L.gramV.1 kV)
    (kW : GLZ m N d) (hne : χU (unitaryDetElem (Matrix.GeneralLinearGroup.det L.gramV).isUnit hkV)
      ≠ 1) : ramifiedSplitAct L χU kV hkV kW (latticeIndicator L) ≠ latticeIndicator L :=
  fun heq ↦ by
    have hv := congr_fun heq 0
    unfold ramifiedSplitAct at hv
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_zero, Matrix.zero_mul,
      latticeIndicator_zero, mul_one] at hv
    exact hne (Units.ext hv)
/-! ### 5. Closed Multi-Rank Ground Realizations and Non-Vacuity Verifications -/
/-- Non-square witness for $-1$ in $\mathbb{Q}$, synthesizing $\mathbb{Q}(i)$. -/
scoped instance instGaussNotSq : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
/-- Non-square witness for $-3$ in $\mathbb{Q}$, synthesizing $\mathbb{Q}(\sqrt{-3})$. -/
scoped instance instEisenNotSq : Fact (¬ IsSquare (-3 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
/-- Non-square witness for $-1$ in $\mathbb{F}_3$, synthesizing $\mathbb{F}_{3^2}$. -/
scoped instance instMod3NotSq : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨by decide⟩
/-- Non-square witness for $-1$ in $\mathbb{F}_7$, synthesizing $\mathbb{F}_{7^2}$. -/
scoped instance instMod7NotSq : Fact (¬ IsSquare (-1 : ZMod 7)) := ⟨by decide⟩
/-- Rank-$2$ Hermitian Gram matrix over $\mathbb{Q}(i)$ with off-diagonal imaginary entries. -/
def gaussGramTwo : MatQ 2 2 (-1 : ℚ) := Matrix.of fun i j : Fin 2 ↦
  if (i : ℕ) = 0 then (if (j : ℕ) = 0 then ⟨2, 0⟩ else ⟨0, 1⟩)
  else (if (j : ℕ) = 0 then ⟨0, -1⟩ else ⟨1, 0⟩)
/-- Rank-$3$ Hermitian Gram matrix over $\mathbb{Q}(\sqrt{-3})$ with determinant $1$. -/
def eisenGramThree : MatQ 3 3 (-3 : ℚ) := Matrix.of fun i j : Fin 3 ↦
  if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then ⟨2, 0⟩ else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then ⟨0, 1⟩
  else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then ⟨0, -1⟩ else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then ⟨2, 0⟩
  else if i = j then ⟨1, 0⟩ else 0
/-- Kudla unramified splitting character pair $(1, -1)$ in ranks $(2, 3)$. -/
def kudlaSplitTwoThree : UnramifiedSplitPair := ⟨1, -1⟩
/-- Closed ground rank-$(2, 2)$ oscillator lattice at $q_v = 3$, $r = 1$, $N = 9$. -/
def gaussOscTwo : OscillatorLattice 2 2 9 (-1 : ZMod 9) :=
  let H : GLZ 2 9 (-1 : ZMod 9) :=
    ⟨Matrix.of fun i j : Fin 2 ↦ if (i : ℕ) = 0 then (if (j : ℕ) = 0 then ⟨2, 0⟩ else ⟨0, 1⟩)
        else (if (j : ℕ) = 0 then ⟨0, -1⟩ else ⟨1, 0⟩),
     Matrix.of fun i j : Fin 2 ↦ if (i : ℕ) = 0 then (if (j : ℕ) = 0 then ⟨1, 0⟩ else ⟨0, -1⟩)
        else (if (j : ℕ) = 0 then ⟨0, 1⟩ else ⟨2, 0⟩), by decide, by decide⟩
  ⟨3, 1, H, H, 1⟩
/-- Closed ground rank-$(2, 3)$ oscillator lattice at $q_v = 7$, $r = 1$, $N = 49$. -/
def heptOscTwoThree : OscillatorLattice 2 3 49 (-1 : ZMod 49) :=
  let HV : GLZ 2 49 (-1 : ZMod 49) :=
    ⟨Matrix.of fun i j : Fin 2 ↦ if (i : ℕ) = 0 then (if (j : ℕ) = 0 then ⟨2, 0⟩ else ⟨0, 1⟩)
        else (if (j : ℕ) = 0 then ⟨0, -1⟩ else ⟨1, 0⟩),
     Matrix.of fun i j : Fin 2 ↦ if (i : ℕ) = 0 then (if (j : ℕ) = 0 then ⟨1, 0⟩ else ⟨0, -1⟩)
        else (if (j : ℕ) = 0 then ⟨0, 1⟩ else ⟨2, 0⟩), by decide, by decide⟩
  let HW : GLZ 3 49 (-1 : ZMod 49) :=
    ⟨Matrix.of fun i j : Fin 3 ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then ⟨2, 0⟩ else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then ⟨0, 1⟩
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then ⟨0, -1⟩ else if i = j then ⟨1, 0⟩ else 0,
     Matrix.of fun i j : Fin 3 ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then ⟨0, -1⟩ else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then ⟨0, 1⟩
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then ⟨2, 0⟩ else if i = j then ⟨1, 0⟩ else 0,
     by decide, by decide⟩
  ⟨7, 1, HV, HW, kudlaSplitTwoThree⟩
/-- Off-diagonal unitary lattice automorphism in $U(H_V)$ of determinant $\omega \neq 1$. -/
def gaussUnitaryElem : GLZ 2 9 (-1 : ZMod 9) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then ⟨0, 1⟩ else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then ⟨-1, -1⟩
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then ⟨1, 0⟩ else 0,
   Matrix.of fun i j : Fin 2 ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then ⟨0, -1⟩ else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then ⟨1, -1⟩
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then ⟨1, 0⟩ else 0, by decide, by decide⟩
private theorem zmod3_im_parity :
    ∀ u v : QuadZ 3 (-1 : ZMod 3), (star u * u).re = 1 → (star v * v).re = 1 →
      ((u * v).im = 0 ↔ (u.im = 0 ↔ v.im = 0)) := by decide
/-- Ramified quadratic character $\chi_{\mathrm{ram}}$ on $U^1(\mathbb{Z}[i] / 9\mathbb{Z}[i])$. -/
def gaussRamifiedChar : unitary (QuadZ 9 (-1 : ZMod 9)) →* ℂˣ :=
  let c3 : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
  let red : QuadZ 9 (-1 : ZMod 9) →+* QuadZ 3 (-1 : ZMod 3) :=
    { toFun := fun z ↦ ⟨c3 z.re, c3 z.im⟩
      map_one' := QuadraticAlgebra.ext (map_one c3) (map_zero c3)
      map_mul' := fun x y ↦ QuadraticAlgebra.ext
        (by simp only [QuadraticAlgebra.re_mul, map_add, map_mul, map_neg, map_one])
        (by simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero, map_add, map_mul])
      map_zero' := QuadraticAlgebra.ext (map_zero c3) (map_zero c3)
      map_add' := fun x y ↦ QuadraticAlgebra.ext (map_add c3 _ _) (map_add c3 _ _) }
  have hnorm_red (u : unitary (QuadZ 9 (-1 : ZMod 9))) : (star (red u.1) * red u.1).re = 1 := by
    have hst : star (red u.1) = red (star u.1) := QuadraticAlgebra.ext
      (by simp only [red, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadraticAlgebra.re_star, zero_mul, add_zero])
      (by simp only [red, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadraticAlgebra.im_star, map_neg])
    rw [hst, ← map_mul, (Unitary.mem_iff.mp u.2).1, map_one, QuadraticAlgebra.re_one]
  { toFun := fun u ↦ if (red u.1).im = 0 then 1 else -1
    map_one' := by
      change (if (red 1).im = 0 then (1 : ℂˣ) else -1) = 1
      rw [map_one, QuadraticAlgebra.im_one, ite_pos rfl]
    map_mul' := fun u v ↦ by
      rw [Submonoid.coe_mul, map_mul]
      have hp := zmod3_im_parity (red u.1) (red v.1) (hnorm_red u) (hnorm_red v)
      by_cases hu : (red u.1).im = 0
      · by_cases hv : (red v.1).im = 0
        · rw [ite_pos hu, ite_pos hv, ite_pos (hp.mpr (iff_of_true hu hv)), mul_one]
        · rw [ite_pos hu, ite_neg hv,
            ite_neg (mt hp.mp (not_iff.mpr (iff_of_false (not_not.mpr hu) hv))), one_mul]
      · by_cases hv : (red v.1).im = 0
        · rw [ite_neg hu, ite_pos hv, ite_neg (mt hp.mp (not_iff.mpr (iff_of_true hu hv))), mul_one]
        · rw [ite_neg hu, ite_neg hv, ite_pos (hp.mpr (iff_of_false hu hv)), neg_mul_neg, one_mul] }
/-- Ground verification that `gaussGramTwo` is a Hermitian Gram matrix over $\mathbb{Q}(i)$. -/
theorem isHermitianGram_gauss : IsHermitianGram gaussGramTwo := by
  have hdet : gaussGramTwo.det = 1 := by
    rw [Matrix.det_fin_two]
    exact QuadraticAlgebra.ext (by norm_num [gaussGramTwo]) (by norm_num [gaussGramTwo])
  have hsym : ∀ i j : Fin 2, (gaussGramTwo j i).re = (gaussGramTwo i j).re ∧
      -(gaussGramTwo j i).im = (gaussGramTwo i j).im := by decide
  refine ⟨by decide, hdet ▸ isUnit_one, Matrix.ext fun i j ↦ QuadraticAlgebra.ext ?_ ?_⟩
  · simpa only [Matrix.conjTranspose_apply, QuadraticAlgebra.re_star, zero_mul, add_zero] using
      (hsym i j).1
  · simpa only [Matrix.conjTranspose_apply, QuadraticAlgebra.im_star] using (hsym i j).2
/-- Ground verification that `eisenGramThree` is Hermitian over $\mathbb{Q}(\sqrt{-3})$. -/
theorem isHermitianGram_eisen : IsHermitianGram eisenGramThree := by
  have hdet : eisenGramThree.det = 1 := by
    rw [Matrix.det_fin_three]
    exact QuadraticAlgebra.ext (by norm_num [eisenGramThree]) (by norm_num [eisenGramThree])
  have hsym : ∀ i j : Fin 3, (eisenGramThree j i).re = (eisenGramThree i j).re ∧
      -(eisenGramThree j i).im = (eisenGramThree i j).im := by decide
  refine ⟨by decide, hdet ▸ isUnit_one, Matrix.ext fun i j ↦ QuadraticAlgebra.ext ?_ ?_⟩
  · simpa only [Matrix.conjTranspose_apply, QuadraticAlgebra.re_star, zero_mul, add_zero] using
      (hsym i j).1
  · simpa only [Matrix.conjTranspose_apply, QuadraticAlgebra.im_star] using (hsym i j).2
/-- Ground verification that the $\omega$-twist of `gaussGramTwo` is skew-Hermitian. -/
theorem isSkewHermitianGram_gauss : IsSkewHermitianGram (skewTwist (-1 : ℚ) gaussGramTwo) :=
  isSkewHermitianGram_skewTwist isUnit_neg_one isHermitianGram_gauss
/-- Ground verification of $3$-adic local integrality for `gaussGramTwo`. -/
theorem isOddLocalIntMat_gauss : IsOddLocalIntMat 3 gaussGramTwo := ⟨by decide, ⟨1, rfl⟩, by decide⟩
/-- Ground verification of $5$-adic local integrality for `eisenGramThree`. -/
theorem isOddLocalIntMat_eisen : IsOddLocalIntMat 5 eisenGramThree :=
  ⟨by decide, ⟨2, rfl⟩, by decide⟩
/-- Ground verification of Kudla unramified parity splitting in ranks $(2, 3)$. -/
theorem isKudlaSplit_twoThree : IsKudlaSplit 2 3 kudlaSplitTwoThree :=
  ⟨by norm_num [kudlaSplitTwoThree], by norm_num [kudlaSplitTwoThree]⟩
/-- Ground verification that `kudlaSplitTwoThree` is a unitary unramified splitting pair. -/
theorem isUnramifiedSplitPair_kudla : IsUnramifiedSplitPair kudlaSplitTwoThree :=
  isUnramified_of_isKudlaSplit isKudlaSplit_twoThree
/-- Ground verification of the odd congruence modulus condition for $(q_v, r, N) = (3, 1, 9)$. -/
theorem isOddCongModulus_three_one : IsOddCongModulus 3 1 9 :=
  ⟨by decide, ⟨1, rfl⟩, by decide, by decide⟩
/-- Ground verification of the Hermitian dual-form pair predicate on `gaussOscTwo`. -/
theorem isHermitianPair_gaussTwo : IsHermitianPair gaussOscTwo.gramV gaussOscTwo.gramW :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- Ground verification that `gaussOscTwo` satisfies `IsSelfDualOscillator` in rank $(2, 2)$. -/
theorem isSelfDualOscillator_gauss : IsSelfDualOscillator gaussOscTwo :=
  ⟨isOddCongModulus_three_one, isUnit_neg_one, isHermitianPair_gaussTwo,
    ⟨by norm_num [gaussOscTwo], by norm_num [gaussOscTwo]⟩⟩
/-- Ground verification that `heptOscTwoThree` satisfies `IsSelfDualOscillator` in rank $(2, 3)$. -/
theorem isSelfDualOscillator_hept : IsSelfDualOscillator heptOscTwoThree :=
  ⟨⟨by decide, ⟨3, rfl⟩, by decide, by decide⟩, isUnit_neg_one,
    ⟨by decide, by decide, by decide, by decide⟩, isUnramifiedSplitPair_kudla⟩
/-- Ground membership verification in the canonical integral lattice of `gaussOscTwo`. -/
theorem inIntegralLattice_gauss_scaled :
    inIntegralLattice gaussOscTwo ((3 : ℕ) • (1 : MatZ 2 2 9 (-1 : ZMod 9))) := by decide
/-- Ground verification that `gaussUnitaryElem` stabilizes `gaussOscTwo.gramV`. -/
theorem isUnitaryAut_gaussElem : IsUnitaryAut gaussOscTwo.gramV.1 gaussUnitaryElem := by
  unfold IsUnitaryAut
  decide
/-- Ground evaluation of `gaussRamifiedChar` at the determinant of `gaussUnitaryElem`. -/
theorem gaussRamifiedChar_unitaryDet :
    gaussRamifiedChar (unitaryDetElem
      (Matrix.GeneralLinearGroup.det gaussOscTwo.gramV).isUnit isUnitaryAut_gaussElem) = -1 := by
  apply Units.ext
  have hdet : (unitaryDetElem (Matrix.GeneralLinearGroup.det gaussOscTwo.gramV).isUnit
      isUnitaryAut_gaussElem).1 = ⟨0, 1⟩ := by
    change Matrix.det gaussUnitaryElem.1 = ⟨0, 1⟩
    rw [Matrix.det_fin_two]
    decide
  change (↑(if (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
    (unitaryDetElem (Matrix.GeneralLinearGroup.det gaussOscTwo.gramV).isUnit
      isUnitaryAut_gaussElem).1.im) = 0 then (1 : ℂˣ) else -1) : ℂ) = -1
  rw [hdet, map_one, ite_neg (by decide : (1 : ZMod 3) ≠ 0)]
  rfl
/-- Closed multi-rank synthesis across ranks $(2, 2)$ ($q_v = 3$) and $(2, 3)$ ($q_v = 7$). -/
theorem ground_oscillator_synthesis :
    Module.finrank ℂ (sphericalFixedSubmodule gaussOscTwo) = 1 ∧
      Module.finrank ℂ (sphericalFixedSubmodule heptOscTwoThree) = 1 ∧
      schwartzInner heptOscTwoThree (latticeIndicator heptOscTwoThree)
        (cartanDilateVec heptOscTwoThree 0 1) = ((7 : ℂ) ^ 6)⁻¹ ∧
      ramifiedSplitAct gaussOscTwo gaussRamifiedChar gaussUnitaryElem isUnitaryAut_gaussElem 1
        (latticeIndicator gaussOscTwo) ≠ latticeIndicator gaussOscTwo := by
  have hne : gaussRamifiedChar (unitaryDetElem
      (Matrix.GeneralLinearGroup.det gaussOscTwo.gramV).isUnit isUnitaryAut_gaussElem) ≠ 1 := by
    rw [gaussRamifiedChar_unitaryDet]
    exact fun h ↦ (by norm_num : (-1 : ℂ) ≠ 1)
      (by simpa only [Units.val_neg, Units.val_one] using congr_arg Units.val h)
  refine ⟨finrank_sphericalFixed isSelfDualOscillator_gauss,
    finrank_sphericalFixed isSelfDualOscillator_hept, ?_,
    ramifiedSplitAct_ne_indicator isUnitaryAut_gaussElem 1 hne⟩
  rw [schwartzInner_eq_sphericalCoeff isSelfDualOscillator_hept (by decide : 0 + 1 = 1)]
  unfold sphericalMatrixCoeff evalUnramifiedChar heptOscTwoThree kudlaSplitTwoThree
  norm_num [Fin.sum_univ_two, Fin.sum_univ_three]

end RepresentationTheory.ClassicalGroups.LatticeFixedSchwartz
