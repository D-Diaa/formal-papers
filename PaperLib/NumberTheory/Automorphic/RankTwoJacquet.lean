module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.MeasureTheory.Group.LocalFieldScaling
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Branching

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Injective
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.NumberTheory.LocalField.Topology

/-!
# Non-Archimedean $\mathrm{GL}_2(K)$ Jacquet Whittaker Integral and Casselman–Shalika Formula
Haar-measure formalization of Jacquet's Whittaker integral on $\mathrm{GL}_2(K)$, the rank-$1$
Gindikin–Karpelevich / Casselman–Shalika evaluation over a non-Archimedean local field $K$
(`Automorphic.RankTwoJacquet.matrix_fin2_eq`, `Automorphic.RankTwoJacquet.matrix_fin2_mul_one`,
`Automorphic.RankTwoJacquet.antitone_twoRow`,
`Automorphic.RankTwoJacquet.rightIwasawaCoweight_jacquetMatrix_of_mem_shell`,
`Automorphic.RankTwoJacquet.setIntegral_psi_neg_fractionalIdealBall_of_one_le`,
`Automorphic.RankTwoJacquet.jacquet_telescoping_zpow`,
`Automorphic.RankTwoJacquet.jacquetWhittakerIntegral_natCast_eq_schur`,
`Automorphic.RankTwoJacquet.normalizedWhittaker_natCast_eq_schur`), the Steinberg pole
obstruction (`Automorphic.RankTwoJacquet.jacquetWhittakerIntegral_eq_zero_forall_iff`), and
instantiation over $\mathbb{Q}_p$
(`Automorphic.RankTwoJacquet.padic_jacquetWhittakerIntegral_natCast_eq_schur`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory MvPolynomial ValuativeRel
open scoped ENNReal Pointwise Topology

namespace Automorphic.RankTwoJacquet

/-! ### Section 1: $2 \times 2$ Group Elements and Explicit Integral Reduction Matrices -/
section MatrixDefinitions
theorem matrix_fin2_eq {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11
theorem matrix_fin2_mul_one {R : Type*} [CommRing R] {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = 1) (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = 0)
    (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = 0) (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = 1) :
    A * B = 1 :=
  matrix_fin2_eq (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h11)
private lemma gl_fin2_ext {R : Type*} [CommRing R] {g h : GL (Fin 2) R}
    (h00 : (g : Matrix (Fin 2) (Fin 2) R) 0 0 = (h : Matrix (Fin 2) (Fin 2) R) 0 0)
    (h01 : (g : Matrix (Fin 2) (Fin 2) R) 0 1 = (h : Matrix (Fin 2) (Fin 2) R) 0 1)
    (h10 : (g : Matrix (Fin 2) (Fin 2) R) 1 0 = (h : Matrix (Fin 2) (Fin 2) R) 1 0)
    (h11 : (g : Matrix (Fin 2) (Fin 2) R) 1 1 = (h : Matrix (Fin 2) (Fin 2) R) 1 1) : g = h :=
  Units.ext (matrix_fin2_eq h00 h01 h10 h11)
/-- The standard Weyl element $w_0 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def weylGL (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := Matrix.of ![![0, 1], ![-1, 0]]
  inv := Matrix.of ![![0, -1], ![1, 0]]
  val_inv := matrix_fin2_mul_one (by simp) (by simp) (by simp) (by simp)
  inv_val := matrix_fin2_mul_one (by simp) (by simp) (by simp) (by simp)
@[scoped simp] theorem coe_weylGL (R : Type*) [CommRing R] :
    (weylGL R : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![0, 1], ![-1, 0]] := rfl
theorem det_weylGL (R : Type*) [CommRing R] :
    (weylGL R : Matrix (Fin 2) (Fin 2) R).det = 1 := by simp [Matrix.det_fin_two]
/-- Upper-triangular Borel element $\begin{pmatrix} a_1 & y \\ 0 & a_2 \end{pmatrix}$. -/
def upperBorelGL (R : Type*) [CommRing R] (a₁ a₂ : Rˣ) (y : R) : GL (Fin 2) R where
  val := Matrix.of ![![(a₁ : R), y], ![0, (a₂ : R)]]
  inv := Matrix.of ![![(↑(a₁⁻¹) : R), -(↑(a₁⁻¹) : R) * y * (↑(a₂⁻¹) : R)], ![0, (↑(a₂⁻¹) : R)]]
  val_inv := matrix_fin2_mul_one (by simp) (by simp [← mul_assoc]) (by simp) (by simp)
  inv_val := matrix_fin2_mul_one (by simp) (by simp [mul_assoc]) (by simp) (by simp)
@[scoped simp] theorem coe_upperBorelGL (R : Type*) [CommRing R] (a₁ a₂ : Rˣ) (y : R) :
    (upperBorelGL R a₁ a₂ y : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(a₁ : R), y], ![0, (a₂ : R)]] := rfl
/-- Upper unipotent matrix $u(x) = \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$. -/
def upperUnipotentGL (R : Type*) [CommRing R] (x : R) : GL (Fin 2) R := upperBorelGL R 1 1 x
@[scoped simp] theorem coe_upperUnipotentGL (R : Type*) [CommRing R] (x : R) :
    (upperUnipotentGL R x : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, x], ![0, 1]] := by
  simp [upperUnipotentGL]
/-- Unimodular right-elimination matrix $\begin{pmatrix} -t & -1 \\ 1 & 0 \end{pmatrix}$. -/
def ballRightElimGL {R : Type*} [CommRing R] (t : R) : GL (Fin 2) R where
  val := Matrix.of ![![-t, -1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![-1, -t]]
  val_inv := matrix_fin2_mul_one (by simp) (by simp) (by simp) (by simp)
  inv_val := matrix_fin2_mul_one (by simp) (by simp) (by simp) (by simp)
@[scoped simp] theorem coe_ballRightElimGL {R : Type*} [CommRing R] (t : R) :
    (ballRightElimGL t : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![-t, -1], ![1, 0]] := rfl
/-- Unimodular lower-unipotent matrix $\begin{pmatrix} 1 & 0 \\ -t & 1 \end{pmatrix}$. -/
def shellRightElimGL {R : Type*} [CommRing R] (t : R) : GL (Fin 2) R where
  val := Matrix.of ![![1, 0], ![-t, 1]]
  inv := Matrix.of ![![1, 0], ![t, 1]]
  val_inv := matrix_fin2_mul_one (by simp) (by simp) (by simp) (by simp)
  inv_val := matrix_fin2_mul_one (by simp) (by simp) (by simp) (by simp)
@[scoped simp] theorem coe_shellRightElimGL {R : Type*} [CommRing R] (t : R) :
    (shellRightElimGL t : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, 0], ![-t, 1]] := rfl
/-- Diagonal torus element $\mathrm{diag}(\pi^{m_1}, \pi^{m_2}) \in \mathrm{GL}_2(K)$. -/
def torusDiagGL {K : Type*} [Field K] (π : Kˣ) (m₁ m₂ : ℤ) : GL (Fin 2) K :=
  upperBorelGL K (π ^ m₁) (π ^ m₂) 0
@[scoped simp] theorem coe_torusDiagGL {K : Type*} [Field K] (π : Kˣ) (m₁ m₂ : ℤ) :
    (torusDiagGL π m₁ m₂ : Matrix (Fin 2) (Fin 2) K) =
      Matrix.of ![![(π : K) ^ m₁, 0], ![0, (π : K) ^ m₂]] := by
  simp [torusDiagGL, Units.val_zpow_eq_zpow_val]
/-- Jacquet matrix argument $w_0 u(x) \mathrm{diag}(\pi^{m_1}, \pi^{m_2}) \in \mathrm{GL}_2(K)$. -/
def jacquetMatrix {K : Type*} [Field K] (π : Kˣ) (m₁ m₂ : ℤ) (x : K) : GL (Fin 2) K :=
  weylGL K * upperUnipotentGL K x * torusDiagGL π m₁ m₂
@[scoped simp] theorem coe_jacquetMatrix {K : Type*} [Field K] (π : Kˣ) (m₁ m₂ : ℤ) (x : K) :
    (jacquetMatrix π m₁ m₂ x : Matrix (Fin 2) (Fin 2) K) =
      Matrix.of ![![0, (π : K) ^ m₂], ![-(π : K) ^ m₁, -(π : K) ^ m₂ * x]] :=
  matrix_fin2_eq (by simp [jacquetMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [jacquetMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [jacquetMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by
      simp [jacquetMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      ring)
theorem det_jacquetMatrix {K : Type*} [Field K] (π : Kˣ) (m₁ m₂ : ℤ) (x : K) :
    (jacquetMatrix π m₁ m₂ x : Matrix (Fin 2) (Fin 2) K).det = (π : K) ^ (m₁ + m₂) ∧
      (jacquetMatrix π m₁ m₂ x : Matrix (Fin 2) (Fin 2) K) 1 =
        ![-(π : K) ^ m₁, -(π : K) ^ m₂ * x] := by
  refine ⟨?_, funext fun j => ?_⟩
  · rw [coe_jacquetMatrix, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_neg,
      zero_sub, neg_neg, ← zpow_add₀ π.ne_zero, add_comm]
  · fin_cases j
    · simp
    · simp
theorem jacquetMatrix_mul_ballRightElimGL {K : Type*} [Field K] [ValuativeRel K]
    (π : Kˣ) (m₁ m₂ : ℤ) (x : K) (t : 𝒪[K]) (ht : (π : K) ^ (m₂ - m₁) * x = (t : K)) :
    jacquetMatrix π m₁ m₂ x *
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) (ballRightElimGL t) =
      torusDiagGL π m₂ m₁ := by
  have hrel : (π : K) ^ m₁ * (t : K) = (π : K) ^ m₂ * x := by
    rw [← ht, ← mul_assoc, ← zpow_add₀ π.ne_zero, add_sub_cancel]
  refine gl_fin2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two]) ?_ (by simp [Matrix.mul_apply, Fin.sum_univ_two])
  simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_ofSubsemiring_apply]
  linear_combination hrel
theorem jacquetMatrix_mul_shellRightElimGL {K : Type*} [Field K] [ValuativeRel K]
    (π : Kˣ) (m₁ m₂ : ℤ) {x : K} (hx : x ≠ 0) (t : 𝒪[K])
    (ht : (π : K) ^ (m₁ - m₂) * x⁻¹ = (t : K)) :
    jacquetMatrix π m₁ m₂ x *
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) (shellRightElimGL t) =
      upperBorelGL K (-(π ^ m₁ * (Units.mk0 x hx)⁻¹)) (-(π ^ m₂ * Units.mk0 x hx))
        ((π : K) ^ m₂) := by
  have htop : (π : K) ^ m₂ * (t : K) = (π : K) ^ m₁ * x⁻¹ := by
    rw [← ht, ← mul_assoc, ← zpow_add₀ π.ne_zero, add_sub_cancel]
  have hbot : (π : K) ^ m₂ * x * (t : K) = (π : K) ^ m₁ := by
    calc (π : K) ^ m₂ * x * (t : K) = ((π : K) ^ m₂ * (t : K)) * x := by ring
      _ = (π : K) ^ m₁ * (x⁻¹ * x) := by rw [htop, mul_assoc]
      _ = (π : K) ^ m₁ := by rw [inv_mul_cancel₀ hx, mul_one]
  refine gl_fin2_ext ?_ (by simp [Matrix.mul_apply, Fin.sum_univ_two]) ?_
    (by simp [Matrix.mul_apply, Fin.sum_univ_two, Units.val_zpow_eq_zpow_val])
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Units.val_zpow_eq_zpow_val,
      Algebra.algebraMap_ofSubsemiring_apply, htop]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_ofSubsemiring_apply]
    linear_combination hbot
end MatrixDefinitions

/-! ### Section 2: Non-Archimedean Right-Iwasawa Coweight and Exact Shell Valuation Formula -/
private lemma upperTriangular_to_borel {K : Type*} [Field K] {M : GL (Fin 2) K}
    (h10 : (M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    ∃ (a₁ a₂ : Kˣ) (y : K), M = upperBorelGL K a₁ a₂ y := by
  have hdet : (M : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := M.det_ne_zero
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  exact ⟨Units.mk0 _ (left_ne_zero_of_mul hdet), Units.mk0 _ (right_ne_zero_of_mul hdet),
    (M : Matrix (Fin 2) (Fin 2) K) 0 1,
    gl_fin2_ext (by simp) (by simp) (by simpa using h10) (by simp)⟩
/-- Fractional-ideal ball $H_n = \{x \in K \mid \pi^n x \in \mathcal{O}_K\}$. -/
def fractionalIdealBall {K : Type*} [Field K] [ValuativeRel K] (π : Kˣ) (n : ℤ) : Set K :=
  {x : K | (π : K) ^ n * x ∈ 𝒪[K]}
@[scoped simp] theorem mem_fractionalIdealBall {K : Type*} [Field K] [ValuativeRel K]
    {π : Kˣ} {n : ℤ} {x : K} : x ∈ fractionalIdealBall π n ↔ (π : K) ^ n * x ∈ 𝒪[K] := Iff.rfl
@[simp] theorem fractionalIdealBall_zero {K : Type*} [Field K] [ValuativeRel K] (π : Kˣ) :
    fractionalIdealBall π 0 = (𝒪[K] : Set K) := by
  ext x
  simp
private lemma zero_mem_fractionalIdealBall {K : Type*} [Field K] [ValuativeRel K]
    (π : Kˣ) (n : ℤ) : (0 : K) ∈ fractionalIdealBall π n := by simp [zero_mem]
private lemma add_mem_fractionalIdealBall {K : Type*} [Field K] [ValuativeRel K]
    {π : Kˣ} {n : ℤ} {x y : K}
    (hx : x ∈ fractionalIdealBall π n) (hy : y ∈ fractionalIdealBall π n) :
    x + y ∈ fractionalIdealBall π n := by
  rw [mem_fractionalIdealBall, mul_add]
  exact add_mem hx hy
private lemma neg_mem_fractionalIdealBall {K : Type*} [Field K] [ValuativeRel K]
    {π : Kˣ} {n : ℤ} {x : K} (hx : x ∈ fractionalIdealBall π n) :
    -x ∈ fractionalIdealBall π n := by
  rw [mem_fractionalIdealBall, mul_neg]
  exact neg_mem hx
/-- The $k$-th valuation shell $S_k = \{x \in K \mid v_K(x) = m_1 - m_2 - k\}$. -/
def iwasawaShell (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m₁ m₂ : ℤ) (k : ℕ) : Set K :=
  {x : K | ∃ hx : x ≠ 0,
    (TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd = m₁ - m₂ - (k : ℤ)}
section IwasawaCoweight
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
/-- Right-Iwasawa coweight relation $g \kappa = \begin{pmatrix} a_1 & y \\ 0 & a_2 \end{pmatrix}$
with $\kappa \in \mathrm{GL}_2(\mathcal{O}_K)$ and $(v_K(a_1), v_K(a_2)) = c$. -/
def IsRightIwasawaCoweight (g : GL (Fin 2) K) (c : ℤ × ℤ) : Prop :=
  ∃ (κ : GL (Fin 2) 𝒪[K]) (a₁ a₂ : Kˣ) (y : K),
    g * Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) κ = upperBorelGL K a₁ a₂ y ∧
      (TauCeti.normalizedValuation K a₁).toAdd = c.1 ∧
      (TauCeti.normalizedValuation K a₂).toAdd = c.2
private lemma normalizedValuation_coe_intUnit (u : 𝒪[K]ˣ) :
    (TauCeti.normalizedValuation K (Units.map (algebraMap 𝒪[K] K).toMonoidHom u)).toAdd = 0 := by
  have h1 : valuation K (((u : 𝒪[K]) : K)) = 1 :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation K))).mp u.isUnit
  rw [(TauCeti.normalizedValuation_eq_one_iff _).mpr h1]
  rfl
theorem IsRightIwasawaCoweight.unique {g : GL (Fin 2) K} {c c' : ℤ × ℤ}
    (hc : IsRightIwasawaCoweight g c) (hc' : IsRightIwasawaCoweight g c') : c = c' := by
  rcases hc with ⟨κ, a₁, a₂, y, hκ, hc1, hc2⟩
  rcases hc' with ⟨κ', a₁', a₂', y', hκ', hc1', hc2'⟩
  set h : GL (Fin 2) 𝒪[K] := κ⁻¹ * κ'
  have hmul : upperBorelGL K a₁ a₂ y *
      Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) h = upperBorelGL K a₁' a₂' y' := by
    rw [← hκ, mul_assoc, ← map_mul, mul_inv_cancel_left, hκ']
  have h10_K : (a₂ : K) * (((h : Matrix (Fin 2) (Fin 2) 𝒪[K]) 1 0 : 𝒪[K]) : K) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : GL (Fin 2) K => (M : Matrix (Fin 2) (Fin 2) K) 1 0) hmul
  have h10 : (h : Matrix (Fin 2) (Fin 2) 𝒪[K]) 1 0 = 0 :=
    Subtype.ext ((mul_eq_zero.mp h10_K).resolve_left a₂.ne_zero)
  have hdet : IsUnit ((h : Matrix (Fin 2) (Fin 2) 𝒪[K]).det) :=
    (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  rcases isUnit_of_mul_isUnit_left hdet with ⟨u₀, hu₀⟩
  rcases isUnit_of_mul_isUnit_right hdet with ⟨u₁, hu₁⟩
  have h00_K : (a₁ : K) * ((u₀ : 𝒪[K]) : K) = (a₁' : K) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10, ← hu₀,
      Algebra.algebraMap_ofSubsemiring_apply] using
      congrArg (fun M : GL (Fin 2) K => (M : Matrix (Fin 2) (Fin 2) K) 0 0) hmul
  have h11_K : (a₂ : K) * ((u₁ : 𝒪[K]) : K) = (a₂' : K) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10, ← hu₁,
      Algebra.algebraMap_ofSubsemiring_apply] using
      congrArg (fun M : GL (Fin 2) K => (M : Matrix (Fin 2) (Fin 2) K) 1 1) hmul
  have ha₁ : a₁' = a₁ * Units.map (algebraMap 𝒪[K] K).toMonoidHom u₀ := Units.ext h00_K.symm
  have ha₂ : a₂' = a₂ * Units.map (algebraMap 𝒪[K] K).toMonoidHom u₁ := Units.ext h11_K.symm
  ext
  · rw [← hc1, ← hc1', ha₁, (TauCeti.normalizedValuation K).map_mul, toAdd_mul,
      normalizedValuation_coe_intUnit u₀, add_zero]
  · rw [← hc2, ← hc2', ha₂, (TauCeti.normalizedValuation K).map_mul, toAdd_mul,
      normalizedValuation_coe_intUnit u₁, add_zero]
theorem exists_isRightIwasawaCoweight (g : GL (Fin 2) K) :
    ∃ c : ℤ × ℤ, IsRightIwasawaCoweight g c := by
  set r : K := (g : Matrix (Fin 2) (Fin 2) K) 1 0
  set s : K := (g : Matrix (Fin 2) (Fin 2) K) 1 1
  suffices ∃ κ : GL (Fin 2) 𝒪[K],
      ((g * Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) κ : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) 1 0 = 0 by
    obtain ⟨κ, h10⟩ := this
    obtain ⟨a₁, a₂, y, hM⟩ := upperTriangular_to_borel h10
    exact ⟨((TauCeti.normalizedValuation K a₁).toAdd,
      (TauCeti.normalizedValuation K a₂).toAdd), κ, a₁, a₂, y, hM, rfl, rfl⟩
  by_cases hr : r = 0
  · exact ⟨1, by simpa [r] using hr⟩
  · by_cases hsr : s / r ∈ 𝒪[K]
    · refine ⟨ballRightElimGL ⟨s / r, hsr⟩, ?_⟩
      simp only [Units.val_mul, Matrix.GeneralLinearGroup.val_map_apply, coe_ballRightElimGL,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_ofSubsemiring_apply]
      change r * -(s / r) + s * 1 = 0
      rw [mul_neg, mul_div_cancel₀ s hr, mul_one, neg_add_cancel]
    · have hs : s ≠ 0 := fun hs0 => hsr (by simp [hs0])
      set u : Kˣ := Units.mk0 s hs * (Units.mk0 r hr)⁻¹
      have hu_not : ¬(0 ≤ (TauCeti.normalizedValuation K u).toAdd) := fun hnn =>
        hsr (by simpa [u, div_eq_mul_inv] using
          (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mpr hnn)
      have hrs : r / s ∈ 𝒪[K] := by
        have hinv : ((u⁻¹ : Kˣ) : K) = r / s := by simp [u, div_eq_mul_inv, mul_comm]
        rw [← hinv, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
          (TauCeti.normalizedValuation K).map_inv, toAdd_inv]
        omega
      refine ⟨shellRightElimGL ⟨r / s, hrs⟩, ?_⟩
      simp only [Units.val_mul, Matrix.GeneralLinearGroup.val_map_apply, coe_shellRightElimGL,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_ofSubsemiring_apply]
      change r * 1 + s * -(r / s) = 0
      rw [mul_one, mul_neg, mul_div_cancel₀ r hs, add_neg_cancel]
/-- Canonical right-Iwasawa coweight $(c_1(g), c_2(g)) \in \mathbb{Z}^2$ of $g$. -/
def rightIwasawaCoweight (g : GL (Fin 2) K) : ℤ × ℤ := (exists_isRightIwasawaCoweight g).choose
theorem rightIwasawaCoweight_spec (g : GL (Fin 2) K) :
    IsRightIwasawaCoweight g (rightIwasawaCoweight g) :=
  (exists_isRightIwasawaCoweight g).choose_spec
@[simp] theorem rightIwasawaCoweight_eq_iff (g : GL (Fin 2) K) (c : ℤ × ℤ) :
    rightIwasawaCoweight g = c ↔ IsRightIwasawaCoweight g c :=
  ⟨fun h => h ▸ rightIwasawaCoweight_spec g, fun hc => (rightIwasawaCoweight_spec g).unique hc⟩
@[simp] theorem rightIwasawaCoweight_upperBorelGL (a₁ a₂ : Kˣ) (y : K) :
    rightIwasawaCoweight (upperBorelGL K a₁ a₂ y) =
      ((TauCeti.normalizedValuation K a₁).toAdd, (TauCeti.normalizedValuation K a₂).toAdd) :=
  (rightIwasawaCoweight_eq_iff _ _).mpr ⟨1, a₁, a₂, y, by simp, rfl, rfl⟩
@[simp] theorem rightIwasawaCoweight_one : rightIwasawaCoweight (1 : GL (Fin 2) K) = (0, 0) := by
  have h1 : (1 : GL (Fin 2) K) = upperBorelGL K 1 1 0 :=
    gl_fin2_ext (by simp) (by simp) (by simp) (by simp)
  rw [h1, rightIwasawaCoweight_upperBorelGL, map_one]
  rfl
theorem rightIwasawaCoweight_torusDiagGL {π : Kˣ}
    (hπ : TauCeti.IsUniformizer K π) (m₁ m₂ : ℤ) :
    rightIwasawaCoweight (torusDiagGL π m₁ m₂) = (m₁, m₂) := by
  have hπ' := (TauCeti.isUniformizer_def π).mp hπ
  rw [torusDiagGL, rightIwasawaCoweight_upperBorelGL,
    TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπ' m₁,
    TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπ' m₂, toAdd_ofAdd, toAdd_ofAdd]
@[simp] theorem rightIwasawaCoweight_mul_map_integral (g : GL (Fin 2) K) (κ₀ : GL (Fin 2) 𝒪[K]) :
    rightIwasawaCoweight (g * Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) κ₀) =
      rightIwasawaCoweight g := by
  obtain ⟨κ, a₁, a₂, y, hκ, hc1, hc2⟩ := rightIwasawaCoweight_spec g
  refine (rightIwasawaCoweight_eq_iff _ _).mpr ⟨κ₀⁻¹ * κ, a₁, a₂, y, ?_, hc1, hc2⟩
  rw [mul_assoc, ← map_mul, mul_inv_cancel_left, hκ]
theorem rightIwasawaCoweight_upperBorelGL_mul (a₁ a₂ : Kˣ) (y : K) (g : GL (Fin 2) K) :
    rightIwasawaCoweight (upperBorelGL K a₁ a₂ y * g) =
      ((TauCeti.normalizedValuation K a₁).toAdd + (rightIwasawaCoweight g).1,
        (TauCeti.normalizedValuation K a₂).toAdd + (rightIwasawaCoweight g).2) := by
  obtain ⟨κ, b₁, b₂, z, hκ, hc1, hc2⟩ := rightIwasawaCoweight_spec g
  refine (rightIwasawaCoweight_eq_iff _ _).mpr
    ⟨κ, a₁ * b₁, a₂ * b₂, (a₁ : K) * z + y * (b₂ : K), ?_, ?_, ?_⟩
  · rw [mul_assoc, hκ]
    exact gl_fin2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
  · rw [(TauCeti.normalizedValuation K).map_mul, toAdd_mul, hc1]
  · rw [(TauCeti.normalizedValuation K).map_mul, toAdd_mul, hc2]
@[simp] theorem rightIwasawaCoweight_upperUnipotentGL_mul (y : K) (g : GL (Fin 2) K) :
    rightIwasawaCoweight (upperUnipotentGL K y * g) = rightIwasawaCoweight g := by
  rw [upperUnipotentGL, rightIwasawaCoweight_upperBorelGL_mul, map_one]
  simp
theorem mem_fractionalIdealBall_iff_valuation {π : Kˣ} (hπ : TauCeti.IsUniformizer K π)
    (n : ℤ) (x : K) :
    x ∈ fractionalIdealBall π n ↔
      x = 0 ∨ ∃ hx : x ≠ 0, -n ≤ (TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd := by
  have hπ' := (TauCeti.isUniformizer_def π).mp hπ
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zero_mem]
  · set ux : Kˣ := Units.mk0 x hx
    have hv : ((π ^ n * ux : Kˣ) : K) = (π : K) ^ n * x := by
      simp [ux, Units.val_zpow_eq_zpow_val]
    have hmem : (π : K) ^ n * x ∈ 𝒪[K] ↔ -n ≤ (TauCeti.normalizedValuation K ux).toAdd := by
      rw [← hv, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
        (TauCeti.normalizedValuation K).map_mul, toAdd_mul,
        TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπ', toAdd_ofAdd]
      omega
    exact ⟨fun h => Or.inr ⟨hx, hmem.mp h⟩,
      fun h => h.elim (fun h0 => absurd h0 hx) fun ⟨_, hvx⟩ => hmem.mpr hvx⟩
theorem fractionalIdealBall_congr_of_isUniformizer {π₁ π₂ : Kˣ}
    (hπ₁ : TauCeti.IsUniformizer K π₁) (hπ₂ : TauCeti.IsUniformizer K π₂) (n : ℤ) :
    fractionalIdealBall π₁ n = fractionalIdealBall π₂ n := by
  ext x
  rw [mem_fractionalIdealBall_iff_valuation hπ₁, mem_fractionalIdealBall_iff_valuation hπ₂]
theorem fractionalIdealBall_mono {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {n₁ n₂ : ℤ}
    (hle : n₁ ≤ n₂) : fractionalIdealBall π n₁ ⊆ fractionalIdealBall π n₂ := by
  intro x hx
  rw [mem_fractionalIdealBall_iff_valuation hπ] at hx ⊢
  exact hx.elim Or.inl fun ⟨hx0, _⟩ => Or.inr ⟨hx0, by omega⟩
@[scoped simp] theorem mem_iwasawaShell {m₁ m₂ : ℤ} {k : ℕ} {x : K} :
    x ∈ iwasawaShell K m₁ m₂ k ↔
      ∃ hx : x ≠ 0,
        (TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd = m₁ - m₂ - (k : ℤ) := Iff.rfl
theorem iwasawaShell_eq_sdiff {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (m₁ m₂ : ℤ) (k : ℕ) :
    iwasawaShell K m₁ m₂ k =
      fractionalIdealBall π (m₂ - m₁ + (k : ℤ)) \
        fractionalIdealBall π (m₂ - m₁ + (k : ℤ) - 1) := by
  ext x
  rw [Set.mem_sdiff, mem_fractionalIdealBall_iff_valuation hπ,
    mem_fractionalIdealBall_iff_valuation hπ, mem_iwasawaShell]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · refine ⟨fun ⟨_, _⟩ => ⟨Or.inr ⟨hx, by omega⟩, fun h => h.elim hx fun ⟨_, _⟩ => by omega⟩, ?_⟩
    rintro ⟨rfl | ⟨_, hv1⟩, h2⟩
    · exact absurd rfl hx
    · have hv2 : ¬(-(m₂ - m₁ + (k : ℤ) - 1) ≤
          (TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd) :=
        fun hle => h2 (Or.inr ⟨hx, hle⟩)
      exact ⟨hx, by omega⟩
theorem mem_iwasawaShell_iff_exists_unit {π : Kˣ} (hπ : TauCeti.IsUniformizer K π)
    (m₁ m₂ : ℤ) (k : ℕ) (x : K) :
    x ∈ iwasawaShell K m₁ m₂ k ↔
      ∃ ε : 𝒪[K]ˣ, x = (π : K) ^ (m₁ - m₂ - (k : ℤ)) * ((ε : 𝒪[K]) : K) := by
  have hπ' := (TauCeti.isUniformizer_def π).mp hπ
  rw [mem_iwasawaShell]
  constructor
  · rintro ⟨hx, hv⟩
    set u : Kˣ := π ^ (-(m₁ - m₂ - (k : ℤ))) * Units.mk0 x hx
    have hvu : (TauCeti.normalizedValuation K u).toAdd = 0 := by
      rw [(TauCeti.normalizedValuation K).map_mul, toAdd_mul,
        TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπ', toAdd_ofAdd, hv]
      omega
    have hu_mem : (u : K) ∈ 𝒪[K] :=
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mpr (by omega)
    have huinv_mem : ((u⁻¹ : Kˣ) : K) ∈ 𝒪[K] := by
      rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
        (TauCeti.normalizedValuation K).map_inv, toAdd_inv, hvu]
      omega
    refine ⟨⟨⟨(u : K), hu_mem⟩, ⟨((u⁻¹ : Kˣ) : K), huinv_mem⟩,
      Subtype.ext (Units.mul_inv u), Subtype.ext (Units.inv_mul u)⟩, ?_⟩
    simp only [u, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← mul_assoc,
      ← zpow_add₀ π.ne_zero, add_neg_cancel, zpow_zero, one_mul]
  · rintro ⟨ε, rfl⟩
    have hε0 : ((ε : 𝒪[K]) : K) ≠ 0 := fun h0 => Units.ne_zero ε (Subtype.ext h0)
    have hx : (π : K) ^ (m₁ - m₂ - (k : ℤ)) * ((ε : 𝒪[K]) : K) ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ π.ne_zero) hε0
    have hu_eq : Units.mk0 ((π : K) ^ (m₁ - m₂ - (k : ℤ)) * ((ε : 𝒪[K]) : K)) hx =
        π ^ (m₁ - m₂ - (k : ℤ)) * Units.map (algebraMap 𝒪[K] K).toMonoidHom ε := by
      ext
      simp [Units.val_zpow_eq_zpow_val, Algebra.algebraMap_ofSubsemiring_apply]
    refine ⟨hx, ?_⟩
    rw [hu_eq, (TauCeti.normalizedValuation K).map_mul, toAdd_mul,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπ', toAdd_ofAdd,
      normalizedValuation_coe_intUnit ε, add_zero]
theorem rightIwasawaCoweight_jacquetMatrix_of_mem_ball {π : Kˣ}
    (hπ : TauCeti.IsUniformizer K π) (m₁ m₂ : ℤ) {x : K}
    (hx : x ∈ fractionalIdealBall π (m₂ - m₁)) :
    rightIwasawaCoweight (jacquetMatrix π m₁ m₂ x) = (m₂, m₁) := by
  have hmul := jacquetMatrix_mul_ballRightElimGL π m₁ m₂ x ⟨(π : K) ^ (m₂ - m₁) * x, hx⟩ rfl
  rw [← rightIwasawaCoweight_mul_map_integral (jacquetMatrix π m₁ m₂ x)
    (ballRightElimGL ⟨(π : K) ^ (m₂ - m₁) * x, hx⟩), hmul, rightIwasawaCoweight_torusDiagGL hπ]
theorem rightIwasawaCoweight_jacquetMatrix_of_mem_shell {π : Kˣ}
    (hπ : TauCeti.IsUniformizer K π) (m₁ m₂ : ℤ) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : x ∈ iwasawaShell K m₁ m₂ k) :
    rightIwasawaCoweight (jacquetMatrix π m₁ m₂ x) = (m₂ + (k : ℤ), m₁ - (k : ℤ)) := by
  have hπ' := (TauCeti.isUniformizer_def π).mp hπ
  rcases hx with ⟨hx0, hvx⟩
  set ux : Kˣ := Units.mk0 x hx0
  have ht_mem : (π : K) ^ (m₁ - m₂) * x⁻¹ ∈ 𝒪[K] := by
    have hcoe : ((π ^ (m₁ - m₂) * ux⁻¹ : Kˣ) : K) = (π : K) ^ (m₁ - m₂) * x⁻¹ := by
      simp [ux, Units.val_zpow_eq_zpow_val]
    rw [← hcoe, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      (TauCeti.normalizedValuation K).map_mul, (TauCeti.normalizedValuation K).map_inv,
      toAdd_mul, toAdd_inv, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπ', toAdd_ofAdd, hvx]
    omega
  have hmul := jacquetMatrix_mul_shellRightElimGL π m₁ m₂ hx0
    ⟨(π : K) ^ (m₁ - m₂) * x⁻¹, ht_mem⟩ rfl
  rw [← rightIwasawaCoweight_mul_map_integral (jacquetMatrix π m₁ m₂ x)
    (shellRightElimGL ⟨(π : K) ^ (m₁ - m₂) * x⁻¹, ht_mem⟩), hmul,
    rightIwasawaCoweight_upperBorelGL, TauCeti.normalizedValuation_neg,
    TauCeti.normalizedValuation_neg, (TauCeti.normalizedValuation K).map_mul,
    (TauCeti.normalizedValuation K).map_mul, (TauCeti.normalizedValuation K).map_inv,
    toAdd_mul, toAdd_mul, toAdd_inv, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπ',
    TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπ', toAdd_ofAdd, toAdd_ofAdd,
    show Units.mk0 x hx0 = ux from rfl, hvx]
  ext
  · dsimp
    omega
  · dsimp
    omega
end IwasawaCoweight

/-! ### Section 3: Haar-Measure Scaling and Conductor-Zero Additive Character Orthogonality -/
section HaarScaling
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
private lemma isOpen_fractionalIdealBall [IsValuativeTopology K] (π : Kˣ) (n : ℤ) :
    IsOpen (fractionalIdealBall π n) :=
  Valuation.isOpen_integer.preimage (continuous_const.mul continuous_id)
private lemma isClosed_fractionalIdealBall [IsValuativeTopology K] (π : Kˣ) (n : ℤ) :
    IsClosed (fractionalIdealBall π n) :=
  Valuation.isClosed_integer.preimage (continuous_const.mul continuous_id)
variable [IsNonarchimedeanLocalField K]
theorem isCompact_fractionalIdealBall (π : Kˣ) (n : ℤ) : IsCompact (fractionalIdealBall π n) :=
  (Homeomorph.mulLeft₀ ((π : K) ^ n) (zpow_ne_zero n π.ne_zero)).isCompact_preimage.mpr
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace 𝒪[K]))
variable [MeasurableSpace K]
omit [IsNonarchimedeanLocalField K] in
private lemma measurableSet_fractionalIdealBall [IsValuativeTopology K] [BorelSpace K]
    (π : Kˣ) (n : ℤ) : MeasurableSet (fractionalIdealBall π n) :=
  (isOpen_fractionalIdealBall π n).measurableSet
private lemma measurableSet_iwasawaShell [BorelSpace K] (m₁ m₂ : ℤ) (k : ℕ) :
    MeasurableSet (iwasawaShell K m₁ m₂ k) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer K
  rw [iwasawaShell_eq_sdiff hπ]
  exact (measurableSet_fractionalIdealBall π _).diff (measurableSet_fractionalIdealBall π _)
private lemma measureReal_integer_pos (μ : Measure K) [μ.IsAddHaarMeasure] :
    0 < μ.real (𝒪[K] : Set K) :=
  ENNReal.toReal_pos (Valuation.isOpen_integer.measure_ne_zero μ ⟨0, zero_mem _⟩)
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace 𝒪[K])).measure_lt_top.ne
theorem measureReal_fractionalIdealBall [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (n : ℤ) :
    μ.real (fractionalIdealBall π n) = (Nat.card 𝓀[K] : ℝ) ^ n * μ.real (𝒪[K] : Set K) := by
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
  let e : (Fin 1 → K) ≃ₜ K := Homeomorph.funUnique (Fin 1) K
  let f : K →+ (Fin 1 → K) := { toFun := e.symm, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have _ : (μ.map e.symm).IsAddLeftInvariant :=
    isAddLeftInvariant_map f.toAddHom e.symm.continuous.measurable e.symm.surjective
  have hmap_apply (S : Set (Fin 1 → K)) : (μ.map e.symm) S = μ (e.symm ⁻¹' S) :=
    e.symm.toMeasurableEquiv.map_apply S
  have hscale_nat (k : ℕ) (c : K) (hc : c ≠ 0) :
      μ (((ϖ : K) ^ k * c) • (𝒪[K] : Set K)) =
        (1 : ℝ≥0∞) / (Nat.card 𝓀[K] : ℝ≥0∞) ^ k * μ (c • (𝒪[K] : Set K)) := by
    let A : Matrix (Fin 1) (Fin 1) 𝒪[K] := Matrix.diagonal fun _ => ϖ ^ k
    have hk : Associated A.det (ϖ ^ k) := by simp [A]
    have hbox := Measure.measure_image_mulVec_vadd_smul_integerBox (μ.map e.symm) hϖ hk 0 hc
    rw [zero_vadd, hmap_apply, hmap_apply] at hbox
    have hpre1 : e.symm ⁻¹' (c • TauCeti.integerBox K (Fin 1)) = c • (𝒪[K] : Set K) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set, TauCeti.mem_integerBox]
      exact ⟨fun ⟨u, hu, hu0⟩ => ⟨u 0, hu 0, congrFun hu0 0⟩,
        fun ⟨y, hy, hyx⟩ => ⟨fun _ => y, fun _ => hy,
          hyx ▸ funext fun i => Subsingleton.elim i 0 ▸ rfl⟩⟩
    have hpre2 :
        e.symm ⁻¹' ((A.map (algebraMap 𝒪[K] K)).mulVec '' (c • TauCeti.integerBox K (Fin 1))) =
          ((ϖ : K) ^ k * c) • (𝒪[K] : Set K) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_smul_set, TauCeti.mem_integerBox, A,
        Matrix.diagonal_map (map_zero _)]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, hw⟩
        have h0 : (ϖ : K) ^ k * (c * u 0) = x := by
          simpa [e, Matrix.mulVec_diagonal, Algebra.algebraMap_ofSubsemiring_apply] using
            congrFun hw 0
        exact ⟨u 0, hu 0, by rw [smul_eq_mul, mul_assoc, h0]⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨fun _ => c * y, ⟨fun _ => y, fun _ => hy, rfl⟩, funext fun i => ?_⟩
        rw [Subsingleton.elim i 0]
        simp [e, Matrix.mulVec_diagonal, Algebra.algebraMap_ofSubsemiring_apply, mul_assoc]
    rwa [hpre1, hpre2] at hbox
  have hball_smul (m : ℤ) : fractionalIdealBall π m = ((π : K) ^ (-m)) • (𝒪[K] : Set K) := by
    ext x
    simp only [mem_fractionalIdealBall, Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun hx => ⟨(π : K) ^ m * x, hx, by
        rw [← mul_assoc, ← zpow_add₀ π.ne_zero, neg_add_cancel, zpow_zero, one_mul]⟩,
      fun ⟨y, hy, hyx⟩ => by
        rwa [← hyx, ← mul_assoc, ← zpow_add₀ π.ne_zero, add_neg_cancel, zpow_zero, one_mul]⟩
  have hq_enn : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have hstep := hscale_nat k ((π : K) ^ (-(k : ℤ))) (zpow_ne_zero _ π.ne_zero)
    have hcancel : (ϖ : K) ^ k * (π : K) ^ (-(k : ℤ)) = 1 := by
      rw [hϖπ, ← zpow_natCast, ← zpow_add₀ π.ne_zero, add_neg_cancel, zpow_zero]
    rw [hcancel, one_smul, ← hball_smul (k : ℤ)] at hstep
    have hpow_ne : (Nat.card 𝓀[K] : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k hq_enn
    have hmul_eq : μ (fractionalIdealBall π (k : ℤ)) =
        (Nat.card 𝓀[K] : ℝ≥0∞) ^ k * μ (𝒪[K] : Set K) := by
      calc μ (fractionalIdealBall π (k : ℤ))
          = ((Nat.card 𝓀[K] : ℝ≥0∞) ^ k * (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ k)) *
              μ (fractionalIdealBall π (k : ℤ)) := by
              rw [one_div, ENNReal.mul_inv_cancel hpow_ne (by simp), one_mul]
        _ = (Nat.card 𝓀[K] : ℝ≥0∞) ^ k * μ (𝒪[K] : Set K) := by rw [mul_assoc, ← hstep]
    simp only [Measure.real, hmul_eq, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, zpow_natCast]
  · have hstep := hscale_nat k 1 one_ne_zero
    rw [mul_one, one_smul, hϖπ] at hstep
    have heq_ball : fractionalIdealBall π (-(k : ℤ)) = ((π : K) ^ k) • (𝒪[K] : Set K) := by
      rw [hball_smul (-(k : ℤ)), neg_neg, zpow_natCast]
    rw [← heq_ball] at hstep
    rw [Measure.real, Measure.real, hstep, one_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, zpow_neg, zpow_natCast]
end HaarScaling
private lemma baer_int_of_divisible (A : Type*) [AddCommGroup A] [DivisibleBy A ℤ] :
    Module.Baer ℤ A := fun I g => by
  rcases IsPrincipalIdealRing.principal I with ⟨m, rfl⟩
  obtain rfl | h0 := eq_or_ne m 0
  · refine ⟨0, fun n hn => ?_⟩
    rw [Submodule.span_zero_singleton] at hn
    subst hn
    exact (map_zero g).symm
  · let gm := g ⟨m, Submodule.subset_span (Set.mem_singleton _)⟩
    refine ⟨LinearMap.toSpanSingleton ℤ A (DivisibleBy.div gm m), fun n hn => ?_⟩
    rcases Submodule.mem_span_singleton.mp hn with ⟨k, rfl⟩
    rw [map_zsmul, LinearMap.toSpanSingleton_apply, DivisibleBy.div_cancel gm h0,
      ← map_zsmul g, SetLike.mk_smul_mk]
private lemma baer_unitAddCircle : Module.Baer ℤ UnitAddCircle := by
  let dNatR : DivisibleBy ℝ ℕ := AddGroup.divisibleByNatOfDivisibleByInt ℝ
  let dNatQ : DivisibleBy UnitAddCircle ℕ :=
    @QuotientAddGroup.divisibleBy ℝ _ (AddSubgroup.zmultiples (1 : ℝ)) dNatR
  let dIntQ : DivisibleBy UnitAddCircle ℤ :=
    @AddGroup.divisibleByIntOfDivisibleByNat UnitAddCircle _ dNatQ
  exact @baer_int_of_divisible UnitAddCircle _ dIntQ
/-- Integral unit twist $\psi_u(x) = \psi(u x)$ for $u \in \mathcal{O}_K^\times$. -/
def twistAddChar {K : Type*} [Field K] [ValuativeRel K] (u : 𝒪[K]ˣ) (ψ : AddChar K ℂ) :
    AddChar K ℂ where
  toFun x := ψ (((u : 𝒪[K]) : K) * x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [mul_add, AddChar.map_add_eq_mul]
@[scoped simp] theorem twistAddChar_apply {K : Type*} [Field K] [ValuativeRel K]
    (u : 𝒪[K]ˣ) (ψ : AddChar K ℂ) (x : K) :
    twistAddChar u ψ x = ψ (((u : 𝒪[K]) : K) * x) := rfl
section ConductorZeroDefs
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
/-- Unramified (conductor-zero) continuous additive character on $K$. -/
def IsConductorZeroAddChar (ψ : AddChar K ℂ) : Prop :=
  Continuous ψ ∧ (∀ x : K, x ∈ 𝒪[K] → ψ x = 1) ∧
    ∀ π : Kˣ, TauCeti.IsUniformizer K π → ∃ x₀ ∈ fractionalIdealBall π 1, ψ x₀ ≠ 1
theorem exists_isConductorZeroAddChar : ∃ ψ : AddChar K ℂ, IsConductorZeroAddChar K ψ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  let π₀ : Kˣ := Units.mk0 (ϖ : K) hϖ0
  have hπ₀ : TauCeti.IsUniformizer K π₀ :=
    (TauCeti.isUniformizer_iff_exists_irreducible K π₀).mpr ⟨ϖ, hϖ, rfl⟩
  have hπ₀_val := (TauCeti.isUniformizer_def π₀).mp hπ₀
  let G := K ⧸ (𝒪[K]).toAddSubgroup
  let mkG : K →+ G := QuotientAddGroup.mk' (𝒪[K]).toAddSubgroup
  let g₀ : G := mkG ((π₀ : K)⁻¹)
  have hg₀_ne : g₀ ≠ 0 := fun hg0 => by
    have hv := (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg π₀⁻¹).mp
      ((QuotientAddGroup.eq_zero_iff _).mp hg0)
    rw [(TauCeti.normalizedValuation K).map_inv, toAdd_inv, hπ₀_val, toAdd_ofAdd] at hv
    omega
  have h0_res : (Nat.card 𝓀[K] : 𝓀[K]) = 0 := by
    obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (1 : 𝓀[K])
    rw [← nsmul_one, hk, mul_nsmul, addOrderOf_nsmul_eq_zero, nsmul_zero]
  have hcard_mem : (Nat.card 𝓀[K] : 𝒪[K]) ∈ 𝓂[K] :=
    Ideal.Quotient.eq_zero_iff_mem.mp
      ((map_natCast (Ideal.Quotient.mk 𝓂[K]) (Nat.card 𝓀[K])).trans h0_res)
  have htors : Nat.card 𝓀[K] • g₀ = 0 := by
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hcard_mem
    rcases hcard_mem with ⟨c, hc⟩
    change QuotientAddGroup.mk (s := (𝒪[K]).toAddSubgroup) (Nat.card 𝓀[K] • (π₀ : K)⁻¹) = 0
    rw [QuotientAddGroup.eq_zero_iff, nsmul_eq_mul]
    have hcoe : (Nat.card 𝓀[K] : K) = (π₀ : K) * (c : K) :=
      congrArg (fun z : 𝒪[K] => (z : K)) hc
    have hsmul : (Nat.card 𝓀[K] : K) * (π₀ : K)⁻¹ = (c : K) := by
      rw [hcoe, mul_comm (π₀ : K) (c : K), mul_assoc, mul_inv_cancel₀ π₀.ne_zero, mul_one]
    exact hsmul ▸ c.2
  set m : ℕ := addOrderOf g₀
  have hm_pos : 0 < m :=
    Nat.pos_of_dvd_of_pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr htors) Nat.card_pos
  have hm_gt_one : 1 < m := by
    by_contra hle
    have hm1 : m = 1 := by omega
    exact hg₀_ne (one_smul ℕ g₀ ▸ hm1 ▸ addOrderOf_nsmul_eq_zero g₀)
  let θ : UnitAddCircle := QuotientAddGroup.mk ((1 : ℝ) / (m : ℝ))
  have hm_θ : (m : ℤ) • θ = 0 := by
    change QuotientAddGroup.mk (s := AddSubgroup.zmultiples (1 : ℝ))
      ((m : ℤ) • ((1 : ℝ) / (m : ℝ))) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨1, by
      simp only [zsmul_eq_mul, Int.cast_one, mul_one, Int.cast_natCast]
      exact (mul_div_cancel₀ 1 (Nat.cast_ne_zero.mpr hm_pos.ne')).symm⟩
  have hθ_ne : θ ≠ 0 := fun h0 => by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
    rcases h0 with ⟨k, hk⟩
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hlt1 : (1 : ℝ) / (m : ℝ) < 1 := (div_lt_one hmR).mpr (by exact_mod_cast hm_gt_one)
    have hpos1 : (0 : ℝ) < (1 : ℝ) / (m : ℝ) := div_pos one_pos hmR
    rw [zsmul_eq_mul, mul_one] at hk
    rcases le_or_gt k 0 with hk0 | hk1
    · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith
    · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
  let M := AddSubgroup.zmultiples g₀
  have hwd : ∀ a b : ℤ, a • g₀ = b • g₀ → a • θ = b • θ := fun a b hab => by
    have hsub : (a - b) • g₀ = 0 := by
      rw [sub_zsmul, hab]
      abel
    obtain ⟨k, hk⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
    have hsubθ : (a - b) • θ = 0 := by rw [hk, mul_comm, mul_zsmul, hm_θ, smul_zero]
    rw [sub_zsmul] at hsubθ
    exact sub_eq_zero.mp hsubθ
  let g_sub : M →+ UnitAddCircle :=
    { toFun := fun x => (AddSubgroup.mem_zmultiples_iff.mp x.2).choose • θ
      map_zero' := by
        have h0 := (AddSubgroup.mem_zmultiples_iff.mp (0 : M).2).choose_spec
        simpa using hwd _ 0 (by simpa using h0)
      map_add' := fun x y => by
        have hx := (AddSubgroup.mem_zmultiples_iff.mp x.2).choose_spec
        have hy := (AddSubgroup.mem_zmultiples_iff.mp y.2).choose_spec
        have hxy := (AddSubgroup.mem_zmultiples_iff.mp (x + y).2).choose_spec
        have heq : (AddSubgroup.mem_zmultiples_iff.mp (x + y).2).choose • g₀ =
            ((AddSubgroup.mem_zmultiples_iff.mp x.2).choose +
              (AddSubgroup.mem_zmultiples_iff.mp y.2).choose) • g₀ := by
          rw [add_zsmul, hx, hy]
          exact hxy
        rw [hwd _ _ heq, add_zsmul] }
  obtain ⟨extG, hextG⟩ := baer_unitAddCircle.extension_property_addMonoidHom
    M.subtype Subtype.val_injective g_sub
  let φ : K →+ UnitAddCircle := extG.comp mkG
  let ψ : AddChar K ℂ := (Circle.coeHom.compAddChar AddCircle.toCircle_addChar).compAddMonoidHom φ
  have hψ_int : ∀ x : K, x ∈ 𝒪[K] → ψ x = 1 := fun x hx => by
    have hmk : mkG x = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hx
    simp [ψ, φ, hmk]
  have hψ_loc : IsLocallyConstant ψ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    refine Filter.mem_of_superset
      (((isOpenMap_add_left x) (𝒪[K] : Set K) Valuation.isOpen_integer).mem_nhds
        ⟨0, zero_mem _, by simp⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    change ψ (x + z) = ψ x
    simp [AddChar.map_add_eq_mul, hψ_int z hz]
  refine ⟨ψ, hψ_loc.continuous, hψ_int, fun π hπ => ?_⟩
  rw [fractionalIdealBall_congr_of_isUniformizer hπ hπ₀]
  refine ⟨(π₀ : K)⁻¹, ?_, fun hψ1 => ?_⟩
  · rw [mem_fractionalIdealBall, zpow_one, mul_inv_cancel₀ π₀.ne_zero]
    exact one_mem _
  · have hg₀_mem : g₀ ∈ M := AddSubgroup.mem_zmultiples g₀
    have hφ_g₀ : φ ((π₀ : K)⁻¹) = θ := by
      have happ : extG g₀ = g_sub ⟨g₀, hg₀_mem⟩ := DFunLike.congr_fun hextG ⟨g₀, hg₀_mem⟩
      change extG g₀ = θ
      rw [happ]
      simpa [g_sub] using hwd _ 1
        (by simpa using (AddSubgroup.mem_zmultiples_iff.mp hg₀_mem).choose_spec)
    have hcir : AddCircle.toCircle θ = 1 := hφ_g₀ ▸ Subtype.ext hψ1
    exact hθ_ne ((AddCircle.injective_toCircle one_ne_zero)
      (hcir.trans AddCircle.toCircle_zero.symm))
/-- Chosen unramified continuous additive character $\psi_K : K \to \mathbb{C}$. -/
def canonicalConductorZeroAddChar : AddChar K ℂ := (exists_isConductorZeroAddChar K).choose
theorem isConductorZeroAddChar_canonical :
    IsConductorZeroAddChar K (canonicalConductorZeroAddChar K) :=
  (exists_isConductorZeroAddChar K).choose_spec
end ConductorZeroDefs
section CharacterIntegrals
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
theorem IsConductorZeroAddChar.twist {ψ : AddChar K ℂ} (hψ : IsConductorZeroAddChar K ψ)
    (u : 𝒪[K]ˣ) : IsConductorZeroAddChar K (twistAddChar u ψ) := by
  refine ⟨hψ.1.comp (continuous_const.mul continuous_id),
    fun x hx => hψ.2.1 _ (mul_mem (u : 𝒪[K]).2 hx), fun π hπ => ?_⟩
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hψ.2.2 π hπ
  refine ⟨((↑(u⁻¹) : 𝒪[K]) : K) * x₀, ?_, ?_⟩
  · rw [mem_fractionalIdealBall] at hx₀_mem ⊢
    have hcomm : (π : K) ^ (1 : ℤ) * (((↑(u⁻¹) : 𝒪[K]) : K) * x₀) =
        ((↑(u⁻¹) : 𝒪[K]) : K) * ((π : K) ^ (1 : ℤ) * x₀) := by ring
    exact hcomm ▸ mul_mem (↑(u⁻¹) : 𝒪[K]).2 hx₀_mem
  · have hu_inv : ((u : 𝒪[K]) : K) * ((↑(u⁻¹) : 𝒪[K]) : K) = 1 :=
      congrArg (fun z : 𝒪[K] => (z : K)) (Units.mul_inv u)
    rwa [twistAddChar_apply, ← mul_assoc, hu_inv, one_mul]
variable [MeasurableSpace K] [BorelSpace K]
theorem setIntegral_psi_neg_fractionalIdealBall_of_one_le (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {n : ℤ} (hn : 1 ≤ n) :
    ∫ x in fractionalIdealBall π n, ψ (-x) ∂μ = 0 := by
  obtain ⟨x₀, hx₀_1, hx₀_ne⟩ := hψ.2.2 π hπ
  have hx₀_n : x₀ ∈ fractionalIdealBall π n := fractionalIdealBall_mono hπ hn hx₀_1
  have hneg_ne : ψ (-x₀) ≠ 1 := fun h1 => hx₀_ne (by
    have hp : ψ (-x₀) * ψ x₀ = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    rwa [h1, one_mul] at hp)
  set S := fractionalIdealBall π n
  have hS_meas : MeasurableSet S := measurableSet_fractionalIdealBall π n
  have hind_shift : ∀ x : K, S.indicator (fun y : K => ψ (-y)) (x₀ + x) =
      ψ (-x₀) * S.indicator (fun y : K => ψ (-y)) x := fun x => by
    have hmem_iff : x₀ + x ∈ S ↔ x ∈ S :=
      ⟨fun hs => neg_add_cancel_left x₀ x ▸
          add_mem_fractionalIdealBall (neg_mem_fractionalIdealBall hx₀_n) hs,
        add_mem_fractionalIdealBall hx₀_n⟩
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem (hmem_iff.mpr hx), Set.indicator_of_mem hx, neg_add,
        AddChar.map_add_eq_mul]
    · rw [Set.indicator_of_notMem (fun h => hx (hmem_iff.mp h)), Set.indicator_of_notMem hx,
        mul_zero]
  set I : ℂ := ∫ x in S, ψ (-x) ∂μ
  have htrans : I = ψ (-x₀) * I := by
    calc I = ∫ x, S.indicator (fun y : K => ψ (-y)) x ∂μ := (integral_indicator hS_meas).symm
      _ = ∫ x, S.indicator (fun y : K => ψ (-y)) (x₀ + x) ∂μ :=
          (integral_add_left_eq_self _ x₀).symm
      _ = ∫ x, ψ (-x₀) * S.indicator (fun y : K => ψ (-y)) x ∂μ :=
          congrArg (integral μ) (funext hind_shift)
      _ = ψ (-x₀) * I := by rw [integral_const_mul, integral_indicator hS_meas]
  have hsub : (1 - ψ (-x₀)) * I = 0 := by linear_combination htrans
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hneg_ne.symm)
theorem setIntegral_psi_neg_pow_uniformizer_smul (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) (e : ℕ) :
    ∫ x in fractionalIdealBall π (-(e : ℤ)), ψ (-x) ∂μ =
      (μ.real (𝒪[K] : Set K) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (-(e : ℤ)) := by
  have hsub : fractionalIdealBall π (-(e : ℤ)) ⊆ (𝒪[K] : Set K) :=
    fractionalIdealBall_zero π ▸ fractionalIdealBall_mono hπ (by omega)
  have heq : Set.EqOn (fun x : K => ψ (-x)) (fun _ : K => (1 : ℂ))
      (fractionalIdealBall π (-(e : ℤ))) := fun x hx => hψ.2.1 (-x) (neg_mem (hsub hx))
  rw [setIntegral_congr_fun (measurableSet_fractionalIdealBall π _) heq, setIntegral_const,
    measureReal_fractionalIdealBall μ hπ (-(e : ℤ))]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_natCast,
    mul_one]
  ring
private lemma setIntegral_psi_neg_sdiff_ball (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {a b : ℤ} (hab : a ≤ b) :
    ∫ x in fractionalIdealBall π b \ fractionalIdealBall π a, ψ (-x) ∂μ =
      (∫ x in fractionalIdealBall π b, ψ (-x) ∂μ) -
        ∫ x in fractionalIdealBall π a, ψ (-x) ∂μ :=
  setIntegral_sdiff (measurableSet_fractionalIdealBall π a)
    ((hψ.1.comp continuous_neg).continuousOn.integrableOn_compact
      (isCompact_fractionalIdealBall π b))
    (fractionalIdealBall_mono hπ hab)
theorem setIntegral_psi_neg_interiorShell (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {m₁ m₂ : ℤ} {d k : ℕ}
    (hd : m₁ - m₂ = (d : ℤ)) (hkd : k ≤ d) :
    ∫ x in iwasawaShell K m₁ m₂ k, ψ (-x) ∂μ =
      (μ.real (𝒪[K] : Set K) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ ((k : ℤ) - (d : ℤ)) *
        (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) := by
  have e1 : m₂ - m₁ + (k : ℤ) = -((d - k : ℕ) : ℤ) := by omega
  have e2 : m₂ - m₁ + (k : ℤ) - 1 = -((d - k + 1 : ℕ) : ℤ) := by omega
  rw [iwasawaShell_eq_sdiff hπ, e2, e1, setIntegral_psi_neg_sdiff_ball μ hπ hψ (by omega),
    setIntegral_psi_neg_pow_uniformizer_smul μ hπ hψ (d - k),
    setIntegral_psi_neg_pow_uniformizer_smul μ hπ hψ (d - k + 1)]
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hexp1 : -((d - k : ℕ) : ℤ) = (k : ℤ) - (d : ℤ) := by omega
  have hexp2 : -((d - k + 1 : ℕ) : ℤ) = ((k : ℤ) - (d : ℤ)) - 1 := by omega
  rw [hexp1, hexp2, zpow_sub_one₀ hq0]
  ring
theorem setIntegral_psi_neg_criticalShell (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {m₁ m₂ : ℤ} {d : ℕ} (hd : m₁ - m₂ = (d : ℤ)) :
    ∫ x in iwasawaShell K m₁ m₂ (d + 1), ψ (-x) ∂μ = -(μ.real (𝒪[K] : Set K) : ℂ) := by
  have e1 : m₂ - m₁ + ((d + 1 : ℕ) : ℤ) = 1 := by omega
  have e2 : m₂ - m₁ + ((d + 1 : ℕ) : ℤ) - 1 = -((0 : ℕ) : ℤ) := by omega
  rw [iwasawaShell_eq_sdiff hπ, e2, e1, setIntegral_psi_neg_sdiff_ball μ hπ hψ (by omega),
    setIntegral_psi_neg_fractionalIdealBall_of_one_le μ hπ hψ le_rfl,
    setIntegral_psi_neg_pow_uniformizer_smul μ hπ hψ 0]
  simp
private lemma setIntegral_psi_neg_shell_of_two_le (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {m₁ m₂ : ℤ} {k : ℕ} (hk : 2 ≤ m₂ - m₁ + (k : ℤ)) :
    ∫ x in iwasawaShell K m₁ m₂ k, ψ (-x) ∂μ = 0 := by
  rw [iwasawaShell_eq_sdiff hπ, setIntegral_psi_neg_sdiff_ball μ hπ hψ (by omega),
    setIntegral_psi_neg_fractionalIdealBall_of_one_le μ hπ hψ (by omega),
    setIntegral_psi_neg_fractionalIdealBall_of_one_le μ hπ hψ (by omega), sub_zero]
theorem setIntegral_psi_neg_outerShell (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {m₁ m₂ : ℤ} {d k : ℕ}
    (hd : m₁ - m₂ = (d : ℤ)) (hk : d + 2 ≤ k) :
    ∫ x in iwasawaShell K m₁ m₂ k, ψ (-x) ∂μ = 0 :=
  setIntegral_psi_neg_shell_of_two_le μ hπ hψ (by omega)
end CharacterIntegrals

/-! ### Section 4: Telescoping Identity, Two-Row Schur Polynomials, and Jacquet Integral -/
section TelescopingAndSchur
private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (d : ℕ) (g : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 d, g k = ∑ j ∈ Finset.range d, g (j + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]
theorem jacquet_telescoping_zpow {F : Type*} [Field F] {q α₁ α₂ : F}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {m₁ m₂ : ℤ} {d : ℕ} (hd : m₁ - m₂ = (d : ℤ)) :
    α₁ ^ m₂ * α₂ ^ m₁ +
        (∑ k ∈ Finset.Icc 1 d, (1 - q⁻¹) * (α₁ ^ (m₂ + (k : ℤ)) * α₂ ^ (m₁ - (k : ℤ)))) -
        q⁻¹ * (α₁ ^ (m₁ + 1) * α₂ ^ (m₂ - 1)) =
      (1 - q⁻¹ * (α₁ / α₂)) *
        ∑ j ∈ Finset.range (d + 1), α₁ ^ (m₂ + (j : ℤ)) * α₂ ^ (m₁ - (j : ℤ)) := by
  let t (k : ℤ) : F := α₁ ^ (m₂ + k) * α₂ ^ (m₁ - k)
  change α₁ ^ m₂ * α₂ ^ m₁ + (∑ k ∈ Finset.Icc 1 d, (1 - q⁻¹) * t (k : ℤ)) -
      q⁻¹ * (α₁ ^ (m₁ + 1) * α₂ ^ (m₂ - 1)) =
    (1 - q⁻¹ * (α₁ / α₂)) * ∑ j ∈ Finset.range (d + 1), t (j : ℤ)
  have hshift1 : ∑ j ∈ Finset.range (d + 1), t (j : ℤ) =
      α₁ ^ m₂ * α₂ ^ m₁ + ∑ j ∈ Finset.range d, t ((j + 1 : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ']
    simp [t, add_comm]
  have hmul_step (j : ℕ) : q⁻¹ * (α₁ / α₂) * t (j : ℤ) = q⁻¹ * t ((j + 1 : ℕ) : ℤ) := by
    dsimp only [t]
    have he1 : m₂ + ((j + 1 : ℕ) : ℤ) = m₂ + (j : ℤ) + 1 := by omega
    have he2 : m₁ - ((j + 1 : ℕ) : ℤ) = m₁ - (j : ℤ) - 1 := by omega
    rw [he1, he2, zpow_add_one₀ hα₁, zpow_sub_one₀ hα₂]
    ring
  have hshift2 : (q⁻¹ * (α₁ / α₂)) * (∑ j ∈ Finset.range (d + 1), t (j : ℤ)) =
      (∑ j ∈ Finset.range d, q⁻¹ * t ((j + 1 : ℕ) : ℤ)) +
        q⁻¹ * (α₁ ^ (m₁ + 1) * α₂ ^ (m₂ - 1)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => hmul_step j, Finset.sum_range_succ]
    refine congrArg (_ + ·) (congrArg (q⁻¹ * ·) ?_)
    dsimp [t]
    exact congrArg₂ (· * ·) (congrArg (α₁ ^ ·) (by omega)) (congrArg (α₂ ^ ·) (by omega))
  have hcomb : (∑ j ∈ Finset.range d, t ((j + 1 : ℕ) : ℤ)) -
      (∑ j ∈ Finset.range d, q⁻¹ * t ((j + 1 : ℕ) : ℤ)) =
      ∑ j ∈ Finset.range d, (1 - q⁻¹) * t ((j + 1 : ℕ) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [sub_mul, one_mul, hshift2, hshift1, sum_Icc_one_eq_sum_range]
  linear_combination -hcomb
/-- Symmetric Laurent character sum $\sum_{c = m_2}^{m_1} \alpha_1^c \alpha_2^{m_1 + m_2 - c}$. -/
def casselmanShalikaSum (α₁ α₂ : ℂ) (m₁ m₂ : ℤ) : ℂ :=
  ∑ c ∈ Finset.Icc m₂ m₁, α₁ ^ c * α₂ ^ (m₁ + m₂ - c)
@[simp] theorem casselmanShalikaSum_of_lt (α₁ α₂ : ℂ) {m₁ m₂ : ℤ} (h : m₁ < m₂) :
    casselmanShalikaSum α₁ α₂ m₁ m₂ = 0 := by
  simp [casselmanShalikaSum, Finset.Icc_eq_empty_of_lt h]
@[simp] theorem casselmanShalikaSum_self (α₁ α₂ : ℂ) (m : ℤ) :
    casselmanShalikaSum α₁ α₂ m m = α₁ ^ m * α₂ ^ m := by simp [casselmanShalikaSum]
theorem casselmanShalikaSum_eq_sum_range (α₁ α₂ : ℂ) {m₁ m₂ : ℤ} {d : ℕ}
    (hd : m₁ - m₂ = (d : ℤ)) :
    casselmanShalikaSum α₁ α₂ m₁ m₂ =
      ∑ j ∈ Finset.range (d + 1), α₁ ^ (m₂ + (j : ℤ)) * α₂ ^ (m₁ - (j : ℤ)) := by
  rw [casselmanShalikaSum]
  refine Finset.sum_bij (fun c _ => Int.toNat (c - m₂))
    (fun c hc => Finset.mem_range.mpr (by
      have := Finset.mem_Icc.mp hc
      omega))
    (fun c₁ hc₁ c₂ hc₂ _ => by
      have := Finset.mem_Icc.mp hc₁
      have := Finset.mem_Icc.mp hc₂
      omega)
    (fun j hj => ⟨m₂ + (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by
      have := Finset.mem_range.mp hj
      omega⟩, by omega⟩)
    (fun c hc => ?_)
  have hc' := Finset.mem_Icc.mp hc
  have hc1 : m₂ + (Int.toNat (c - m₂) : ℤ) = c := by omega
  have hc2 : m₁ - (Int.toNat (c - m₂) : ℤ) = m₁ + m₂ - c := by omega
  rw [hc1, hc2]
theorem antitone_twoRow {m₁ m₂ : ℕ} (h : m₂ ≤ m₁) : Antitone ![m₁, m₂] := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact le_rfl
    · exact h
  · fin_cases j
    · exact absurd hij (by decide)
    · exact le_rfl
/-- Two-row Young diagram of dominant partition shape $(m_1, m_2)$ ($m_1 \ge m_2 \ge 0$). -/
def twoRowDiagram (m₁ m₂ : ℕ) (h : m₂ ≤ m₁) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![m₁, m₂] (antitone_twoRow h)
@[scoped simp] theorem rowLen_twoRowDiagram_zero (m₁ m₂ : ℕ) (h : m₂ ≤ m₁) :
    (twoRowDiagram m₁ m₂ h).rowLen 0 = m₁ :=
  YoungDiagram.rowLen_ofRowLensFin ![m₁, m₂] (antitone_twoRow h) 0
@[scoped simp] theorem rowLen_twoRowDiagram_one (m₁ m₂ : ℕ) (h : m₂ ≤ m₁) :
    (twoRowDiagram m₁ m₂ h).rowLen 1 = m₂ :=
  YoungDiagram.rowLen_ofRowLensFin ![m₁, m₂] (antitone_twoRow h) 1
@[scoped simp] theorem card_twoRowDiagram (m₁ m₂ : ℕ) (h : m₂ ≤ m₁) :
    (twoRowDiagram m₁ m₂ h).card = m₁ + m₂ := by
  rw [twoRowDiagram, YoungDiagram.card_ofRowLensFin]
  simp [Fin.sum_univ_two]
private lemma card_eq_rowLen_zero {ν : YoungDiagram} (hν : ν.colLen 0 ≤ 1) :
    ν.card = ν.rowLen 0 := by
  have hc := YoungDiagram.card_ofRowLensFin (fun i : Fin 1 => ν.rowLen i)
    (fun _ _ hle => ν.rowLen_anti _ _ hle)
  rw [YoungDiagram.ofRowLensFin_rowLen ν hν] at hc
  simpa using hc
private lemma eval_diagramSchurPoly_one (α : ℂ) (ν : YoungDiagram) (hν : ν.colLen 0 ≤ 1) :
    eval ![α] (TauCeti.diagramSchurPoly 1 ℂ ν) = α ^ ν.rowLen 0 := by
  have h0 := TauCeti.eval_snoc_diagramSchurPoly 0 ν ![] α
  have hsnoc : (Fin.snoc ![] α : Fin 1 → ℂ) = ![α] := funext fun i => by
    fin_cases i
    simp
  rw [hsnoc] at h0
  have hbot : YoungDiagram.interlacingShapes 0 ν = {⊥} := by
    ext ρ
    simp only [YoungDiagram.mem_interlacingShapes, Finset.mem_singleton]
    refine ⟨fun ⟨_, hcol⟩ => YoungDiagram.rowLen_injective (funext fun i => ?_), fun hρ => ?_⟩
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (Nat.zero_le i)),
        YoungDiagram.rowLen_bot]
    · subst hρ
      refine ⟨YoungDiagram.interlacedBy_iff.mpr fun i => ?_, by simp⟩
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hν.trans (Nat.le_add_left 1 i)),
        YoungDiagram.rowLen_bot]
      exact ⟨le_rfl, Nat.zero_le _⟩
  have hcard_bot : (⊥ : YoungDiagram).card = 0 := Finset.card_eq_zero.mpr YoungDiagram.cells_bot
  rw [h0, hbot, Finset.sum_singleton, TauCeti.diagramSchurPoly_bot, map_one, mul_one,
    hcard_bot, Nat.sub_zero, card_eq_rowLen_zero hν]
theorem eval_diagramSchurPoly_twoRowDiagram (α₁ α₂ : ℂ) {m₁ m₂ : ℕ} (h : m₂ ≤ m₁) :
    eval ![α₁, α₂] (TauCeti.diagramSchurPoly 2 ℂ (twoRowDiagram m₁ m₂ h)) =
      ∑ j ∈ Finset.range (m₁ - m₂ + 1), α₁ ^ (m₂ + j) * α₂ ^ (m₁ - j) := by
  set μ := twoRowDiagram m₁ m₂ h
  have hcol : μ.colLen 0 ≤ 2 :=
    YoungDiagram.colLen_zero_ofRowLensFin_le ![m₁, m₂] (antitone_twoRow h)
  have hsnoc : (Fin.snoc ![α₁] α₂ : Fin 2 → ℂ) = ![α₁, α₂] := funext fun i => by
    fin_cases i
    · simp
    · simp
  rw [← hsnoc, TauCeti.eval_snoc_diagramSchurPoly]
  let φ : (Fin 1 → ℕ) → ℂ := fun r => α₁ ^ r 0 * α₂ ^ (m₁ + m₂ - r 0)
  have hterm : ∀ ν ∈ YoungDiagram.interlacingShapes 1 μ,
      α₂ ^ (μ.card - ν.card) * eval ![α₁] (TauCeti.diagramSchurPoly 1 ℂ ν) =
        φ (fun j => ν.rowLen j) := fun ν hν => by
    have hνcol : ν.colLen 0 ≤ 1 := (YoungDiagram.mem_interlacingShapes.mp hν).2
    rw [eval_diagramSchurPoly_one α₁ ν hνcol, card_eq_rowLen_zero hνcol,
      card_twoRowDiagram m₁ m₂ h, mul_comm]
    rfl
  have hmem_pi (r : Fin 1 → ℕ) :
      r ∈ Fintype.piFinset (fun i : Fin 1 => Finset.Icc (μ.rowLen (i.val + 1)) (μ.rowLen i.val)) ↔
        m₂ ≤ r 0 ∧ r 0 ≤ m₁ := by
    rw [Fintype.mem_piFinset]
    exact ⟨fun hr => by simpa [μ] using hr 0, fun hr i => by
      rw [Subsingleton.elim i 0]
      simpa [μ] using hr⟩
  rw [Finset.sum_congr rfl hterm, YoungDiagram.sum_interlacingShapes_eq_sum_piFinset hcol φ]
  refine Finset.sum_bij (fun r _ => r 0 - m₂)
    (fun r hr => Finset.mem_range.mpr (by
      have := (hmem_pi r).mp hr
      omega))
    (fun r₁ hr₁ r₂ hr₂ heq => funext fun i => by
      have := (hmem_pi r₁).mp hr₁
      have := (hmem_pi r₂).mp hr₂
      rw [Subsingleton.elim i 0]
      omega)
    (fun j hj => ⟨fun _ => m₂ + j, (hmem_pi _).mpr (by
      have := Finset.mem_range.mp hj
      omega), by
      dsimp
      omega⟩)
    (fun r hr => ?_)
  have hr0 := (hmem_pi r).mp hr
  dsimp [φ]
  have he1 : m₂ + (r 0 - m₂) = r 0 := by omega
  have he2 : m₁ - (r 0 - m₂) = m₁ + m₂ - r 0 := by omega
  rw [he1, he2]
theorem casselmanShalikaSum_natCast_eq_schur (α₁ α₂ : ℂ) {m₁ m₂ : ℕ} (h : m₂ ≤ m₁) :
    casselmanShalikaSum α₁ α₂ (m₁ : ℤ) (m₂ : ℤ) =
      eval ![α₁, α₂] (TauCeti.diagramSchurPoly 2 ℂ (twoRowDiagram m₁ m₂ h)) := by
  have hd : (m₁ : ℤ) - (m₂ : ℤ) = ((m₁ - m₂ : ℕ) : ℤ) := by omega
  rw [casselmanShalikaSum_eq_sum_range α₁ α₂ hd, eval_diagramSchurPoly_twoRowDiagram α₁ α₂ h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have he1 : (m₂ : ℤ) + (j : ℤ) = ((m₂ + j : ℕ) : ℤ) := by omega
  have he2 : (m₁ : ℤ) - (j : ℤ) = ((m₁ - j : ℕ) : ℤ) := by omega
  rw [he1, he2, zpow_natCast, zpow_natCast]
end TelescopingAndSchur

/-! ### Section 5: Spherical Vector and Closed-Form $\mathrm{GL}_2(K)$ Jacquet Integral -/
section JacquetDefs
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
/-- Positive square root $q^{1/2} \in \mathbb{C}$ of $q = \mathrm{Nat.card}\,\mathcal{k}[K]$. -/
def qSqrt : ℂ := ((Real.sqrt (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ)
/-- Unramified Borel coweight monomial $q^{(c_2 - c_1)/2} \alpha_1^{c_1} \alpha_2^{c_2}$. -/
def coweightMonomial (α₁ α₂ : ℂ) (c : ℤ × ℤ) : ℂ := qSqrt K ^ (c.2 - c.1) * α₁ ^ c.1 * α₂ ^ c.2
/-- The $\mathrm{GL}_2(\mathcal{O}_K)$-spherical vector $f_\alpha^0$. -/
def sphericalFunction (α₁ α₂ : ℂ) (g : GL (Fin 2) K) : ℂ :=
  coweightMonomial K α₁ α₂ (rightIwasawaCoweight g)
/-- Gindikin–Karpelevich rank-$1$ Euler factor $1 - q^{-1} \alpha_1 / \alpha_2$. -/
def gindikinKarpelevichFactor (α₁ α₂ : ℂ) : ℂ := 1 - (Nat.card 𝓀[K] : ℂ)⁻¹ * (α₁ / α₂)
end JacquetDefs
section JacquetIntegral
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
theorem qSqrt_ne_zero : qSqrt K ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'
@[scoped simp] theorem qSqrt_sq : qSqrt K ^ 2 = (Nat.card 𝓀[K] : ℂ) := by
  rw [qSqrt, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
theorem qSqrt_two_mul_zpow (n : ℤ) : qSqrt K ^ (2 * n) = (Nat.card 𝓀[K] : ℂ) ^ n := by
  rw [zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, qSqrt_sq]
@[simp] theorem sphericalFunction_one (α₁ α₂ : ℂ) : sphericalFunction K α₁ α₂ 1 = 1 := by
  simp [sphericalFunction, coweightMonomial]
@[simp] theorem sphericalFunction_mul_integral (α₁ α₂ : ℂ) (g : GL (Fin 2) K)
    (κ : GL (Fin 2) 𝒪[K]) :
    sphericalFunction K α₁ α₂ (g * Matrix.GeneralLinearGroup.map (algebraMap 𝒪[K] K) κ) =
      sphericalFunction K α₁ α₂ g := by simp [sphericalFunction]
@[simp] theorem sphericalFunction_upperUnipotentGL_mul (α₁ α₂ : ℂ) (y : K) (g : GL (Fin 2) K) :
    sphericalFunction K α₁ α₂ (upperUnipotentGL K y * g) = sphericalFunction K α₁ α₂ g := by
  simp [sphericalFunction]
theorem sphericalFunction_upperBorelGL_mul {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (a₁ a₂ : Kˣ) (y : K) (g : GL (Fin 2) K) :
    sphericalFunction K α₁ α₂ (upperBorelGL K a₁ a₂ y * g) =
      coweightMonomial K α₁ α₂ ((TauCeti.normalizedValuation K a₁).toAdd,
        (TauCeti.normalizedValuation K a₂).toAdd) * sphericalFunction K α₁ α₂ g := by
  simp only [sphericalFunction, coweightMonomial, rightIwasawaCoweight_upperBorelGL_mul]
  have hexp : (TauCeti.normalizedValuation K a₂).toAdd + (rightIwasawaCoweight g).2 -
      ((TauCeti.normalizedValuation K a₁).toAdd + (rightIwasawaCoweight g).1) =
    ((TauCeti.normalizedValuation K a₂).toAdd - (TauCeti.normalizedValuation K a₁).toAdd) +
      ((rightIwasawaCoweight g).2 - (rightIwasawaCoweight g).1) := by omega
  rw [hexp, zpow_add₀ qSqrt_ne_zero, zpow_add₀ hα₁, zpow_add₀ hα₂]
  ring
theorem continuous_sphericalFunction_jacquetMatrix {π : Kˣ} (hπ : TauCeti.IsUniformizer K π)
    (α₁ α₂ : ℂ) (m₁ m₂ : ℤ) :
    Continuous (fun x : K => sphericalFunction K α₁ α₂ (jacquetMatrix π m₁ m₂ x)) := by
  refine IsLocallyConstant.continuous ?_
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  by_cases hx₀ : x₀ ∈ fractionalIdealBall π (m₂ - m₁)
  · refine Filter.mem_of_superset ((isOpen_fractionalIdealBall π (m₂ - m₁)).mem_nhds hx₀)
      fun x hx => congrArg (coweightMonomial K α₁ α₂) ?_
    rw [rightIwasawaCoweight_jacquetMatrix_of_mem_ball hπ m₁ m₂ hx,
      rightIwasawaCoweight_jacquetMatrix_of_mem_ball hπ m₁ m₂ hx₀]
  · have hx₀_ne : x₀ ≠ 0 := fun h0 => hx₀ (h0 ▸ zero_mem_fractionalIdealBall π _)
    set v₀ : ℤ := (TauCeti.normalizedValuation K (Units.mk0 x₀ hx₀_ne)).toAdd
    have hv₀_lt : v₀ < m₁ - m₂ := by
      by_contra hge
      exact hx₀ ((mem_fractionalIdealBall_iff_valuation hπ (m₂ - m₁) x₀).mpr
        (Or.inr ⟨hx₀_ne, by omega⟩))
    set k : ℕ := Int.toNat (m₁ - m₂ - v₀)
    have hk1 : 1 ≤ k := by omega
    have hmem_k : x₀ ∈ iwasawaShell K m₁ m₂ k := ⟨hx₀_ne, by omega⟩
    have hopen_shell : IsOpen (iwasawaShell K m₁ m₂ k) := by
      rw [iwasawaShell_eq_sdiff hπ]
      exact (isOpen_fractionalIdealBall π _).sdiff (isClosed_fractionalIdealBall π _)
    refine Filter.mem_of_superset (hopen_shell.mem_nhds hmem_k)
      fun x hx => congrArg (coweightMonomial K α₁ α₂) ?_
    rw [rightIwasawaCoweight_jacquetMatrix_of_mem_shell hπ m₁ m₂ hk1 hx,
      rightIwasawaCoweight_jacquetMatrix_of_mem_shell hπ m₁ m₂ hk1 hmem_k]
section Integrals
variable [MeasurableSpace K]
/-- Truncated Haar Jacquet Whittaker integral over $H_N = \pi^{-N} \mathcal{O}_K$. -/
def jacquetTruncatedIntegral (μ : Measure K) (π : Kˣ) (ψ : AddChar K ℂ) (α₁ α₂ : ℂ)
    (m₁ m₂ : ℤ) (N : ℕ) : ℂ :=
  ∫ x in fractionalIdealBall π (N : ℤ),
    sphericalFunction K α₁ α₂ (jacquetMatrix π m₁ m₂ x) * ψ (-x) ∂μ
/-- Stabilized improper Haar Jacquet Whittaker integral $J(\alpha; m_1, m_2)$. -/
def jacquetWhittakerIntegral (μ : Measure K) (π : Kˣ) (ψ : AddChar K ℂ) (α₁ α₂ : ℂ)
    (m₁ m₂ : ℤ) : ℂ :=
  limUnder atTop (jacquetTruncatedIntegral μ π ψ α₁ α₂ m₁ m₂)
/-- Normalized spherical Whittaker function $J(\alpha; m_1, m_2) / J(\alpha; 0, 0)$. -/
def normalizedWhittaker (μ : Measure K) (π : Kˣ) (ψ : AddChar K ℂ) (α₁ α₂ : ℂ)
    (m₁ m₂ : ℤ) : ℂ :=
  jacquetWhittakerIntegral μ π ψ α₁ α₂ m₁ m₂ / jacquetWhittakerIntegral μ π ψ α₁ α₂ 0 0
private lemma setIntegral_jacquet_on_subset_ball (μ : Measure K)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (ψ : AddChar K ℂ) (α₁ α₂ : ℂ) (m₁ m₂ : ℤ)
    {S : Set K} (hS : MeasurableSet S) (hsub : S ⊆ fractionalIdealBall π (m₂ - m₁)) :
    ∫ x in S, sphericalFunction K α₁ α₂ (jacquetMatrix π m₁ m₂ x) * ψ (-x) ∂μ =
      coweightMonomial K α₁ α₂ (m₂, m₁) * ∫ x in S, ψ (-x) ∂μ := by
  have heq : Set.EqOn
      (fun x : K => sphericalFunction K α₁ α₂ (jacquetMatrix π m₁ m₂ x) * ψ (-x))
      (fun x : K => coweightMonomial K α₁ α₂ (m₂, m₁) * ψ (-x)) S := fun x hx => by
    simp only [sphericalFunction, rightIwasawaCoweight_jacquetMatrix_of_mem_ball hπ m₁ m₂ (hsub hx)]
  rw [setIntegral_congr_fun hS heq, integral_const_mul]
variable [BorelSpace K]
private lemma setIntegral_shell_decomposition (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {F : K → ℂ} (hF : Continuous F)
    (m₁ m₂ : ℤ) (M : ℕ) :
    ∫ x in fractionalIdealBall π (m₂ - m₁ + (M : ℤ)), F x ∂μ =
      (∫ x in fractionalIdealBall π (m₂ - m₁), F x ∂μ) +
        ∑ j ∈ Finset.range M, ∫ x in iwasawaShell K m₁ m₂ (j + 1), F x ∂μ := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hstep : m₂ - m₁ + ((M + 1 : ℕ) : ℤ) = (m₂ - m₁ + (M : ℤ)) + 1 := by omega
    have hsub := fractionalIdealBall_mono hπ
      (show m₂ - m₁ + (M : ℤ) ≤ m₂ - m₁ + ((M + 1 : ℕ) : ℤ) by omega)
    have hint : IntegrableOn F (fractionalIdealBall π (m₂ - m₁ + ((M + 1 : ℕ) : ℤ))) μ :=
      hF.continuousOn.integrableOn_compact (isCompact_fractionalIdealBall π _)
    have hsdiff := setIntegral_sdiff (measurableSet_fractionalIdealBall π _) hint hsub
    have hshell : iwasawaShell K m₁ m₂ (M + 1) =
        fractionalIdealBall π (m₂ - m₁ + ((M + 1 : ℕ) : ℤ)) \
          fractionalIdealBall π (m₂ - m₁ + (M : ℤ)) := by
      rw [iwasawaShell_eq_sdiff hπ, hstep, add_sub_cancel_right]
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, hshell, hsdiff, add_sub_cancel]
private lemma setIntegral_jacquet_on_shell (μ : Measure K)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (ψ : AddChar K ℂ) (α₁ α₂ : ℂ) (m₁ m₂ : ℤ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in iwasawaShell K m₁ m₂ k,
      sphericalFunction K α₁ α₂ (jacquetMatrix π m₁ m₂ x) * ψ (-x) ∂μ =
    coweightMonomial K α₁ α₂ (m₂ + (k : ℤ), m₁ - (k : ℤ)) *
      ∫ x in iwasawaShell K m₁ m₂ k, ψ (-x) ∂μ := by
  have heq : Set.EqOn
      (fun x : K => sphericalFunction K α₁ α₂ (jacquetMatrix π m₁ m₂ x) * ψ (-x))
      (fun x : K => coweightMonomial K α₁ α₂ (m₂ + (k : ℤ), m₁ - (k : ℤ)) * ψ (-x))
      (iwasawaShell K m₁ m₂ k) := fun x hx => by
    simp only [sphericalFunction, rightIwasawaCoweight_jacquetMatrix_of_mem_shell hπ m₁ m₂ hk hx]
  rw [setIntegral_congr_fun (measurableSet_iwasawaShell m₁ m₂ k) heq, integral_const_mul]
theorem jacquetTruncatedIntegral_eq_of_one_le (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (m₁ m₂ : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    jacquetTruncatedIntegral μ π ψ α₁ α₂ m₁ m₂ N =
      (μ.real (𝒪[K] : Set K) : ℂ) * qSqrt K ^ (-(m₁ - m₂)) *
        gindikinKarpelevichFactor K α₁ α₂ * casselmanShalikaSum α₁ α₂ m₁ m₂ := by
  let F (x : K) : ℂ := sphericalFunction K α₁ α₂ (jacquetMatrix π m₁ m₂ x) * ψ (-x)
  let g (k : ℕ) : ℂ := ∫ x in iwasawaShell K m₁ m₂ k, F x ∂μ
  have hF_cont : Continuous F :=
    (continuous_sphericalFunction_jacquetMatrix hπ α₁ α₂ m₁ m₂).mul (hψ.1.comp continuous_neg)
  rcases lt_or_ge m₁ m₂ with hlt | hge
  · rw [casselmanShalikaSum_of_lt α₁ α₂ hlt, mul_zero]
    rcases le_or_gt (N : ℤ) (m₂ - m₁) with hNle | hNgt
    · rw [jacquetTruncatedIntegral,
        setIntegral_jacquet_on_subset_ball μ hπ ψ α₁ α₂ m₁ m₂
          (measurableSet_fractionalIdealBall π _) (fractionalIdealBall_mono hπ hNle),
        setIntegral_psi_neg_fractionalIdealBall_of_one_le μ hπ hψ (by omega), mul_zero]
    · set M : ℕ := Int.toNat ((N : ℤ) - (m₂ - m₁))
      have hNM : (N : ℤ) = m₂ - m₁ + (M : ℤ) := by omega
      rw [jacquetTruncatedIntegral, hNM, setIntegral_shell_decomposition μ hπ hF_cont m₁ m₂ M,
        setIntegral_jacquet_on_subset_ball μ hπ ψ α₁ α₂ m₁ m₂
          (measurableSet_fractionalIdealBall π _) Set.Subset.rfl,
        setIntegral_psi_neg_fractionalIdealBall_of_one_le μ hπ hψ (by omega), mul_zero, zero_add]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [setIntegral_jacquet_on_shell μ hπ ψ α₁ α₂ m₁ m₂ (by omega),
        setIntegral_psi_neg_shell_of_two_le μ hπ hψ (by omega), mul_zero]
  · set d : ℕ := Int.toNat (m₁ - m₂)
    have hd : m₁ - m₂ = (d : ℤ) := by omega
    have hNM : (N : ℤ) = m₂ - m₁ + ((d + N : ℕ) : ℤ) := by omega
    rw [jacquetTruncatedIntegral, hNM, setIntegral_shell_decomposition μ hπ hF_cont m₁ m₂ (d + N)]
    change (∫ x in fractionalIdealBall π (m₂ - m₁), F x ∂μ) +
        ∑ j ∈ Finset.range (d + N), g (j + 1) = _
    have hqsqrt_ne : qSqrt K ≠ 0 := qSqrt_ne_zero
    have hB0 : ∫ x in fractionalIdealBall π (m₂ - m₁), F x ∂μ =
        (μ.real (𝒪[K] : Set K) : ℂ) * qSqrt K ^ (-(d : ℤ)) * (α₁ ^ m₂ * α₂ ^ m₁) := by
      have hneg_d : m₂ - m₁ = -(d : ℤ) := by omega
      rw [setIntegral_jacquet_on_subset_ball μ hπ ψ α₁ α₂ m₁ m₂
        (measurableSet_fractionalIdealBall π _) Set.Subset.rfl, hneg_d,
        setIntegral_psi_neg_pow_uniformizer_smul μ hπ hψ d]
      simp only [coweightMonomial, hd, ← qSqrt_two_mul_zpow (-(d : ℤ))]
      have hpow : qSqrt K ^ (d : ℤ) * qSqrt K ^ (2 * -(d : ℤ)) = qSqrt K ^ (-(d : ℤ)) := by
        rw [← zpow_add₀ hqsqrt_ne]
        congr 1
        omega
      linear_combination (μ.real (𝒪[K] : Set K) : ℂ) * (α₁ ^ m₂ * α₂ ^ m₁) * hpow
    obtain ⟨M', hM'⟩ : ∃ M' : ℕ, N = M' + 1 := ⟨N - 1, by omega⟩
    have hsplit : ∑ j ∈ Finset.range (d + N), g (j + 1) =
        (∑ j ∈ Finset.range d, g (j + 1)) + g (d + 1) +
          ∑ r ∈ Finset.range M', g (d + 2 + r) := by
      rw [hM', Finset.sum_range_add, Finset.sum_range_succ', add_comm (∑ r ∈ Finset.range M', _),
        ← add_assoc]
      exact congrArg _ (Finset.sum_congr rfl fun r _ => congrArg g (by omega))
    have houter : ∑ r ∈ Finset.range M', g (d + 2 + r) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        dsimp [g, F]
        rw [setIntegral_jacquet_on_shell μ hπ ψ α₁ α₂ m₁ m₂ (by omega),
          setIntegral_psi_neg_outerShell μ hπ hψ hd (by omega), mul_zero]
    have hcrit : g (d + 1) = -((μ.real (𝒪[K] : Set K) : ℂ) * qSqrt K ^ (-(d : ℤ)) *
        ((Nat.card 𝓀[K] : ℂ)⁻¹ * (α₁ ^ (m₁ + 1) * α₂ ^ (m₂ - 1)))) := by
      dsimp [g, F]
      rw [setIntegral_jacquet_on_shell μ hπ ψ α₁ α₂ m₁ m₂ (by omega),
        setIntegral_psi_neg_criticalShell μ hπ hψ hd]
      simp only [coweightMonomial]
      have hc1 : m₂ + ((d + 1 : ℕ) : ℤ) = m₁ + 1 := by omega
      have hc2 : m₁ - ((d + 1 : ℕ) : ℤ) = m₂ - 1 := by omega
      have hcdiff : (m₂ - 1) - (m₁ + 1) = -(d : ℤ) + 2 * (-1 : ℤ) := by omega
      rw [hc1, hc2, hcdiff, zpow_add₀ hqsqrt_ne, qSqrt_two_mul_zpow (-1), zpow_neg_one]
      ring
    have hinter : ∑ j ∈ Finset.range d, g (j + 1) =
        (μ.real (𝒪[K] : Set K) : ℂ) * qSqrt K ^ (-(d : ℤ)) *
          ∑ k ∈ Finset.Icc 1 d,
            (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (α₁ ^ (m₂ + (k : ℤ)) * α₂ ^ (m₁ - (k : ℤ))) := by
      rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      dsimp only [g, F]
      set k : ℕ := j + 1
      rw [setIntegral_jacquet_on_shell μ hπ ψ α₁ α₂ m₁ m₂ (show 1 ≤ k by omega),
        setIntegral_psi_neg_interiorShell μ hπ hψ hd (show k ≤ d by omega)]
      simp only [coweightMonomial]
      have hcdiff : (m₁ - (k : ℤ)) - (m₂ + (k : ℤ)) = (d : ℤ) - 2 * (k : ℤ) := by omega
      have hqpow : qSqrt K ^ ((d : ℤ) - 2 * (k : ℤ)) *
          (Nat.card 𝓀[K] : ℂ) ^ ((k : ℤ) - (d : ℤ)) = qSqrt K ^ (-(d : ℤ)) := by
        rw [← qSqrt_two_mul_zpow ((k : ℤ) - (d : ℤ)), ← zpow_add₀ hqsqrt_ne]
        congr 1
        omega
      rw [hcdiff]
      linear_combination (μ.real (𝒪[K] : Set K) : ℂ) *
        ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (α₁ ^ (m₂ + (k : ℤ)) * α₂ ^ (m₁ - (k : ℤ)))) * hqpow
    rw [hsplit, houter, add_zero, hB0, hinter, hcrit, hd,
      casselmanShalikaSum_eq_sum_range α₁ α₂ hd, gindikinKarpelevichFactor]
    have htel := jacquet_telescoping_zpow (q := (Nat.card 𝓀[K] : ℂ)) hα₁ hα₂ hd
    linear_combination ((μ.real (𝒪[K] : Set K) : ℂ) * qSqrt K ^ (-(d : ℤ))) * htel
theorem tendsto_jacquetTruncatedIntegral (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (m₁ m₂ : ℤ) :
    Tendsto (jacquetTruncatedIntegral μ π ψ α₁ α₂ m₁ m₂) atTop
      (𝓝 ((μ.real (𝒪[K] : Set K) : ℂ) * qSqrt K ^ (-(m₁ - m₂)) *
        gindikinKarpelevichFactor K α₁ α₂ * casselmanShalikaSum α₁ α₂ m₁ m₂)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (jacquetTruncatedIntegral_eq_of_one_le μ hπ hψ hα₁ hα₂ m₁ m₂ hN).symm
theorem jacquetWhittakerIntegral_eq (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (m₁ m₂ : ℤ) :
    jacquetWhittakerIntegral μ π ψ α₁ α₂ m₁ m₂ =
      (μ.real (𝒪[K] : Set K) : ℂ) * qSqrt K ^ (-(m₁ - m₂)) *
        gindikinKarpelevichFactor K α₁ α₂ * casselmanShalikaSum α₁ α₂ m₁ m₂ :=
  (tendsto_jacquetTruncatedIntegral μ hπ hψ hα₁ hα₂ m₁ m₂).limUnder_eq
theorem jacquetWhittakerIntegral_of_lt (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {m₁ m₂ : ℤ} (hlt : m₁ < m₂) : jacquetWhittakerIntegral μ π ψ α₁ α₂ m₁ m₂ = 0 := by
  rw [jacquetWhittakerIntegral_eq μ hπ hψ hα₁ hα₂ m₁ m₂, casselmanShalikaSum_of_lt α₁ α₂ hlt,
    mul_zero]
theorem jacquetWhittakerIntegral_of_le (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {m₁ m₂ : ℤ} {d : ℕ} (hd : m₁ - m₂ = (d : ℤ)) :
    jacquetWhittakerIntegral μ π ψ α₁ α₂ m₁ m₂ =
      (μ.real (𝒪[K] : Set K) : ℂ) * qSqrt K ^ (-(d : ℤ)) *
        (1 - (Nat.card 𝓀[K] : ℂ)⁻¹ * (α₁ / α₂)) *
        ∑ j ∈ Finset.range (d + 1), α₁ ^ (m₂ + (j : ℤ)) * α₂ ^ (m₁ - (j : ℤ)) := by
  rw [jacquetWhittakerIntegral_eq μ hπ hψ hα₁ hα₂ m₁ m₂, hd, gindikinKarpelevichFactor,
    casselmanShalikaSum_eq_sum_range α₁ α₂ hd]
theorem jacquetWhittakerIntegral_natCast_eq_schur (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {m₁ m₂ : ℕ} (h : m₂ ≤ m₁) :
    jacquetWhittakerIntegral μ π ψ α₁ α₂ (m₁ : ℤ) (m₂ : ℤ) =
      (μ.real (𝒪[K] : Set K) : ℂ) * qSqrt K ^ (-((m₁ : ℤ) - (m₂ : ℤ))) *
        gindikinKarpelevichFactor K α₁ α₂ *
        eval ![α₁, α₂] (TauCeti.diagramSchurPoly 2 ℂ (twoRowDiagram m₁ m₂ h)) := by
  rw [jacquetWhittakerIntegral_eq μ hπ hψ hα₁ hα₂, casselmanShalikaSum_natCast_eq_schur α₁ α₂ h]
theorem jacquetWhittakerIntegral_zero_zero (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    jacquetWhittakerIntegral μ π ψ α₁ α₂ 0 0 =
      (μ.real (𝒪[K] : Set K) : ℂ) * gindikinKarpelevichFactor K α₁ α₂ := by
  rw [jacquetWhittakerIntegral_eq μ hπ hψ hα₁ hα₂ 0 0]
  simp
theorem jacquetWhittakerIntegral_zero_zero_ne_zero (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hreg : α₁ ≠ (Nat.card 𝓀[K] : ℂ) * α₂) :
    jacquetWhittakerIntegral μ π ψ α₁ α₂ 0 0 ≠ 0 := by
  rw [jacquetWhittakerIntegral_zero_zero μ hπ hψ hα₁ hα₂]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (measureReal_integer_pos μ).ne') ?_
  rw [gindikinKarpelevichFactor, sub_ne_zero]
  intro h1
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply hreg
  refine (div_eq_iff hα₂).mp ?_
  calc α₁ / α₂ = (Nat.card 𝓀[K] : ℂ) * ((Nat.card 𝓀[K] : ℂ)⁻¹ * (α₁ / α₂)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
    _ = (Nat.card 𝓀[K] : ℂ) := by rw [h1.symm, mul_one]
theorem normalizedWhittaker_natCast_eq_schur (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hreg : α₁ ≠ (Nat.card 𝓀[K] : ℂ) * α₂) {m₁ m₂ : ℕ} (h : m₂ ≤ m₁) :
    normalizedWhittaker μ π ψ α₁ α₂ (m₁ : ℤ) (m₂ : ℤ) =
      qSqrt K ^ (-((m₁ : ℤ) - (m₂ : ℤ))) *
        eval ![α₁, α₂] (TauCeti.diagramSchurPoly 2 ℂ (twoRowDiagram m₁ m₂ h)) := by
  have h00_ne := jacquetWhittakerIntegral_zero_zero_ne_zero μ hπ hψ hα₁ hα₂ hreg
  rw [normalizedWhittaker, jacquetWhittakerIntegral_natCast_eq_schur μ hπ hψ hα₁ hα₂ h,
    jacquetWhittakerIntegral_zero_zero μ hπ hψ hα₁ hα₂] at *
  set S := eval ![α₁, α₂] (TauCeti.diagramSchurPoly 2 ℂ (twoRowDiagram m₁ m₂ h))
  have hre : (μ.real (𝒪[K] : Set K) : ℂ) * qSqrt K ^ (-((m₁ : ℤ) - (m₂ : ℤ))) *
      gindikinKarpelevichFactor K α₁ α₂ * S =
      ((μ.real (𝒪[K] : Set K) : ℂ) * gindikinKarpelevichFactor K α₁ α₂) *
        (qSqrt K ^ (-((m₁ : ℤ) - (m₂ : ℤ))) * S) := by ring
  rw [hre, mul_div_cancel_left₀ _ h00_ne]
end Integrals
end JacquetIntegral

/-! ### Section 6: Steinberg Pole Obstruction and Concrete $\mathbb{Q}_p$ Instantiation -/
section SteinbergAndPadic
section SteinbergObstruction
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
@[simp] theorem gindikinKarpelevichFactor_steinberg {α₂ : ℂ} (hα₂ : α₂ ≠ 0) :
    gindikinKarpelevichFactor K ((Nat.card 𝓀[K] : ℂ) * α₂) α₂ = 0 := by
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [gindikinKarpelevichFactor, mul_div_cancel_right₀ _ hα₂, inv_mul_cancel₀ hq0, sub_self]
variable [MeasurableSpace K] [BorelSpace K]
theorem jacquetWhittakerIntegral_eq_zero_of_steinberg (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α₂ : ℂ} (hα₂ : α₂ ≠ 0) (m₁ m₂ : ℤ) :
    jacquetWhittakerIntegral μ π ψ ((Nat.card 𝓀[K] : ℂ) * α₂) α₂ m₁ m₂ = 0 := by
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [jacquetWhittakerIntegral_eq μ hπ hψ (mul_ne_zero hq0 hα₂) hα₂ m₁ m₂,
    gindikinKarpelevichFactor_steinberg hα₂, mul_zero, zero_mul]
theorem jacquetWhittakerIntegral_eq_zero_forall_iff (μ : Measure K) [μ.IsAddHaarMeasure]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {ψ : AddChar K ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    (∀ m₁ m₂ : ℤ, jacquetWhittakerIntegral μ π ψ α₁ α₂ m₁ m₂ = 0) ↔
      α₁ = (Nat.card 𝓀[K] : ℂ) * α₂ :=
  ⟨fun hall => by_contra fun hreg =>
      jacquetWhittakerIntegral_zero_zero_ne_zero μ hπ hψ hα₁ hα₂ hreg (hall 0 0),
    fun h m₁ m₂ => h ▸ jacquetWhittakerIntegral_eq_zero_of_steinberg μ hπ hψ hα₂ m₁ m₂⟩
end SteinbergObstruction
section PadicInstantiation
variable (p : ℕ) [Fact p.Prime]
/-- Canonical rational prime uniformizer $p \in \mathbb{Q}_p^\times$. -/
def padicUniformizer : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
theorem isUniformizer_padicUniformizer : TauCeti.IsUniformizer ℚ_[p] (padicUniformizer p) :=
  TauCeti.Padic.isUniformizer_natCast_self p
@[simp] theorem qSqrt_padic : qSqrt ℚ_[p] = ((Real.sqrt (p : ℝ) : ℝ) : ℂ) := by simp [qSqrt]
@[simp] theorem gindikinKarpelevichFactor_padic (α₁ α₂ : ℂ) :
    gindikinKarpelevichFactor ℚ_[p] α₁ α₂ = 1 - (p : ℂ)⁻¹ * (α₁ / α₂) := by
  simp [gindikinKarpelevichFactor]
section WithBorel
variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
theorem padic_jacquetWhittakerIntegral_natCast_eq_schur (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]
    {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {m₁ m₂ : ℕ} (h : m₂ ≤ m₁) :
    jacquetWhittakerIntegral μ (padicUniformizer p) (canonicalConductorZeroAddChar ℚ_[p])
        α₁ α₂ (m₁ : ℤ) (m₂ : ℤ) =
      (μ.real (𝒪[ℚ_[p]] : Set ℚ_[p]) : ℂ) *
        ((Real.sqrt (p : ℝ) : ℝ) : ℂ) ^ (-((m₁ : ℤ) - (m₂ : ℤ))) *
        (1 - (p : ℂ)⁻¹ * (α₁ / α₂)) *
        eval ![α₁, α₂] (TauCeti.diagramSchurPoly 2 ℂ (twoRowDiagram m₁ m₂ h)) := by
  rw [jacquetWhittakerIntegral_natCast_eq_schur μ (isUniformizer_padicUniformizer p)
    (isConductorZeroAddChar_canonical ℚ_[p]) hα₁ hα₂ h, qSqrt_padic,
    gindikinKarpelevichFactor_padic]
theorem padic_normalizedWhittaker_natCast_eq_schur (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]
    {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hreg : α₁ ≠ (p : ℂ) * α₂)
    {m₁ m₂ : ℕ} (h : m₂ ≤ m₁) :
    normalizedWhittaker μ (padicUniformizer p)
        (twistAddChar (-1 : 𝒪[ℚ_[p]]ˣ) (canonicalConductorZeroAddChar ℚ_[p]))
        α₁ α₂ (m₁ : ℤ) (m₂ : ℤ) =
      ((Real.sqrt (p : ℝ) : ℝ) : ℂ) ^ (-((m₁ : ℤ) - (m₂ : ℤ))) *
        eval ![α₁, α₂] (TauCeti.diagramSchurPoly 2 ℂ (twoRowDiagram m₁ m₂ h)) := by
  have hreg' : α₁ ≠ (Nat.card 𝓀[ℚ_[p]] : ℂ) * α₂ := by simpa using hreg
  rw [normalizedWhittaker_natCast_eq_schur μ (isUniformizer_padicUniformizer p)
    ((isConductorZeroAddChar_canonical ℚ_[p]).twist (-1 : 𝒪[ℚ_[p]]ˣ)) hα₁ hα₂ hreg' h, qSqrt_padic]
theorem padic_steinberg_jacquetWhittakerIntegral_eq_zero (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]
    {α₂ : ℂ} (hα₂ : α₂ ≠ 0) (m₁ m₂ : ℤ) :
    jacquetWhittakerIntegral μ (padicUniformizer p) (canonicalConductorZeroAddChar ℚ_[p])
        ((p : ℂ) * α₂) α₂ m₁ m₂ = 0 := by
  have h := jacquetWhittakerIntegral_eq_zero_of_steinberg μ (isUniformizer_padicUniformizer p)
    (isConductorZeroAddChar_canonical ℚ_[p]) hα₂ m₁ m₂
  simpa using h
end WithBorel
theorem exists_padic_haar_casselman_shalika :
    ∃ (ms : MeasurableSpace ℚ_[p]) (μ : @Measure ℚ_[p] ms),
      @BorelSpace ℚ_[p] _ ms ∧ @Measure.IsAddHaarMeasure ℚ_[p] _ _ ms μ ∧
        μ (𝒪[ℚ_[p]] : Set ℚ_[p]) = 1 ∧
        (∀ {α₁ α₂ : ℂ}, α₁ ≠ 0 → α₂ ≠ 0 → α₁ ≠ (p : ℂ) * α₂ → ∀ {m₁ m₂ : ℕ} (h : m₂ ≤ m₁),
          @normalizedWhittaker ℚ_[p] _ _ _ _ ms μ (padicUniformizer p)
              (twistAddChar (-1 : 𝒪[ℚ_[p]]ˣ) (canonicalConductorZeroAddChar ℚ_[p]))
              α₁ α₂ (m₁ : ℤ) (m₂ : ℤ) =
            ((Real.sqrt (p : ℝ) : ℝ) : ℂ) ^ (-((m₁ : ℤ) - (m₂ : ℤ))) *
              eval ![α₁, α₂] (TauCeti.diagramSchurPoly 2 ℂ (twoRowDiagram m₁ m₂ h))) ∧
        (∀ {α₂ : ℂ}, α₂ ≠ 0 → ∀ m₁ m₂ : ℤ,
          @jacquetWhittakerIntegral ℚ_[p] _ _ _ _ ms μ (padicUniformizer p)
              (canonicalConductorZeroAddChar ℚ_[p]) ((p : ℂ) * α₂) α₂ m₁ m₂ = 0) := by
  let ms : MeasurableSpace ℚ_[p] := borel ℚ_[p]
  have bs : @BorelSpace ℚ_[p] _ ms := ⟨rfl⟩
  have hint : interior (𝒪[ℚ_[p]] : Set ℚ_[p]) = (𝒪[ℚ_[p]] : Set ℚ_[p]) :=
    Valuation.isOpen_integer.interior_eq
  let K₀ : TopologicalSpace.PositiveCompacts ℚ_[p] :=
    ⟨⟨(𝒪[ℚ_[p]] : Set ℚ_[p]),
      isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace 𝒪[ℚ_[p]])⟩,
      ⟨0, hint.symm ▸ zero_mem _⟩⟩
  let μ : @Measure ℚ_[p] ms := @Measure.addHaarMeasure ℚ_[p] _ _ _ ms bs K₀
  have hμ : @Measure.IsAddHaarMeasure ℚ_[p] _ _ ms μ :=
    @Measure.isAddHaarMeasure_addHaarMeasure ℚ_[p] _ _ _ ms bs K₀
  exact ⟨ms, μ, bs, hμ, @Measure.addHaarMeasure_self ℚ_[p] _ _ _ ms bs K₀,
    fun hα₁ hα₂ hreg _ _ h =>
      @padic_normalizedWhittaker_natCast_eq_schur p _ ms bs μ hμ _ _ hα₁ hα₂ hreg _ _ h,
    fun hα₂ m₁ m₂ =>
      @padic_steinberg_jacquetWhittakerIntegral_eq_zero p _ ms bs μ hμ _ hα₂ m₁ m₂⟩
end PadicInstantiation
end SteinbergAndPadic
end Automorphic.RankTwoJacquet
