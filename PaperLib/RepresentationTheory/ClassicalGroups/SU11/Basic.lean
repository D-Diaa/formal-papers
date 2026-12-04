module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Group.Matrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The Indefinite Special Unitary Group $\mathrm{SU}(1, 1)$

This module develops the algebraic, topological, Borel-measurable, Euler-coordinate, and
Möbius-transformation structure of the indefinite special unitary group $\mathrm{SU}(1, 1)$:

1. **Signature matrix and group structure**: `PaperLib.Matrix.SU11.signatureMatrix` is
   $\mathrm{diag}(1, -1)$ on $\mathbb{C}^2$, and `PaperLib.Matrix.SU11` is the submonoid of
   `Matrix (Fin 2) (Fin 2) ℂ` preserving `PaperLib.Matrix.SU11.signatureMatrix` (`gᴴ * J * g = J`)
   with determinant $1$, equipped with its `Group`, `IsTopologicalGroup`, `T2Space`,
   `LocallyCompactSpace`, `SecondCountableTopology`, `MeasurableSpace`, and `BorelSpace`
   instances, entrywise membership criterion `PaperLib.Matrix.SU11.mem_iff_entries`, constructor
   `PaperLib.Matrix.SU11.mk`, coordinate projections `PaperLib.Matrix.SU11.alpha` and
   `PaperLib.Matrix.SU11.beta`, and embedding `PaperLib.Matrix.SU11.toSL2C` into
   $\mathrm{SL}(2, \mathbb{C})$.
2. **Euler decomposition and open chart**: the compact $\mathrm{U}(1)$ rotation subgroup
   `PaperLib.Matrix.SU11.rot`, hyperbolic boost one-parameter subgroup `PaperLib.Matrix.SU11.boost`,
   and Euler parametrization `PaperLib.Matrix.SU11.euler`, with global surjectivity
   `PaperLib.Matrix.SU11.exists_euler` and open-chart injectivity `PaperLib.Matrix.SU11.injOn_euler`
   on $(0, \infty) \times (0, 2\pi) \times (-2\pi, 2\pi)$.
3. **Fractional-linear action on the open unit disk**: the Möbius action
   `PaperLib.Matrix.SU11.moebius` on `Metric.ball (0 : ℂ) 1`, denominator nonvanishing
   `PaperLib.Matrix.SU11.denom_ne_zero`, hyperbolic metric identity
   `PaperLib.Matrix.SU11.one_sub_norm_sq_moebius`, disk bijection
   `PaperLib.Matrix.SU11.bijOn_ball_moebius`, complex derivative
   `PaperLib.Matrix.SU11.hasDerivAt_moebius`, holomorphicity
   `PaperLib.Matrix.SU11.differentiableOn_ball_moebius`, automorphic cocycle identity
   `PaperLib.Matrix.SU11.cocycle_mul`, transitivity `PaperLib.Matrix.SU11.exists_moebius_eq`, and
   $\mathrm{U}(1)$ stabilizer characterization `PaperLib.Matrix.SU11.beta_eq_zero_iff_exists_rot`.

## Main declarations

* `PaperLib.Matrix.SU11.signatureMatrix`, `PaperLib.Matrix.SU11`,
  `PaperLib.Matrix.SU11.mem_iff_entries`, `PaperLib.Matrix.SU11.mk`, `PaperLib.Matrix.SU11.alpha`,
  `PaperLib.Matrix.SU11.beta`, `PaperLib.Matrix.SU11.toSL2C`.
* `PaperLib.Matrix.SU11.rot`, `PaperLib.Matrix.SU11.boost`, `PaperLib.Matrix.SU11.euler`,
  `PaperLib.Matrix.SU11.exists_euler`, `PaperLib.Matrix.SU11.injOn_euler`.
* `PaperLib.Matrix.SU11.moebius`, `PaperLib.Matrix.SU11.denom_ne_zero`,
  `PaperLib.Matrix.SU11.one_sub_norm_sq_moebius`, `PaperLib.Matrix.SU11.mapsTo_ball_moebius`,
  `PaperLib.Matrix.SU11.bijOn_ball_moebius`, `PaperLib.Matrix.SU11.differentiableOn_ball_moebius`,
  `PaperLib.Matrix.SU11.hasDerivAt_moebius`, `PaperLib.Matrix.SU11.cocycle_mul`,
  `PaperLib.Matrix.SU11.exists_moebius_eq`, `PaperLib.Matrix.SU11.beta_eq_zero_iff_exists_rot`.

## References

* V. Bargmann, *Irreducible Unitary Representations of the Lorentz Group*, Ann. of Math. **48**
  (1947), 568–640, DOI: `10.2307/1969129`.
* N. Ja. Vilenkin, *Special Functions and the Theory of Group Representations*, Transl. Math.
  Monographs **22**, Amer. Math. Soc., 1968, DOI: `10.1090/mmono/022`.
* A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton Univ. Press, 1986, DOI: `10.1515/9781400883974`.
-/

public section

open scoped _root_.Matrix

open _root_.Matrix

namespace PaperLib.Matrix

/-- The indefinite Hermitian signature matrix $\mathrm{diag}(1, -1)$ on $\mathbb{C}^2$. -/
def SU11.signatureMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1)

@[simp]
theorem SU11.signatureMatrix_apply_zero_zero : SU11.signatureMatrix 0 0 = 1 := by
  simp [SU11.signatureMatrix]

@[simp]
theorem SU11.signatureMatrix_apply_one_one : SU11.signatureMatrix 1 1 = -1 := by
  simp [SU11.signatureMatrix]

@[simp]
theorem SU11.signatureMatrix_apply_zero_one : SU11.signatureMatrix 0 1 = 0 := by
  simp [SU11.signatureMatrix]

@[simp]
theorem SU11.signatureMatrix_apply_one_zero : SU11.signatureMatrix 1 0 = 0 := by
  simp [SU11.signatureMatrix]

@[simp]
theorem SU11.conjTranspose_signatureMatrix :
    SU11.signatureMatrixᴴ = SU11.signatureMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem SU11.signatureMatrix_mul_self :
    SU11.signatureMatrix * SU11.signatureMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem SU11.det_signatureMatrix : SU11.signatureMatrix.det = -1 := by
  rw [SU11.signatureMatrix, Matrix.det_diagonal]
  simp [Fin.prod_univ_two]

/-- The indefinite special unitary group $\mathrm{SU}(1, 1)$ as the submonoid of
`Matrix (Fin 2) (Fin 2) ℂ` preserving `SU11.signatureMatrix` with determinant $1$. -/
def SU11 : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {g : Matrix (Fin 2) (Fin 2) ℂ |
    gᴴ * SU11.signatureMatrix * g = SU11.signatureMatrix ∧ g.det = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, by simp [ha.2, hb.2]⟩
    calc (a * b)ᴴ * SU11.signatureMatrix * (a * b)
        = bᴴ * (aᴴ * SU11.signatureMatrix * a) * b := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = bᴴ * SU11.signatureMatrix * b := by rw [ha.1]
      _ = SU11.signatureMatrix := hb.1
  one_mem' := ⟨by simp, by simp⟩

/-- Definitional membership criterion for `PaperLib.Matrix.SU11`. -/
theorem SU11.mem_iff {g : Matrix (Fin 2) (Fin 2) ℂ} :
    g ∈ SU11 ↔ gᴴ * SU11.signatureMatrix * g = SU11.signatureMatrix ∧ g.det = 1 :=
  Iff.rfl

instance instInvSU11 : Inv SU11 where
  inv g := ⟨SU11.signatureMatrix * star g.1 * SU11.signatureMatrix, by
    obtain ⟨hform, hdet⟩ := SU11.mem_iff.mp g.2
    set h := SU11.signatureMatrix * star g.1 * SU11.signatureMatrix
    have hmul_left : h * g.1 = 1 := by
      calc h * g.1
          = SU11.signatureMatrix * (g.1ᴴ * SU11.signatureMatrix * g.1) := by
            simp only [h, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
        _ = SU11.signatureMatrix * SU11.signatureMatrix := by rw [hform]
        _ = 1 := SU11.signatureMatrix_mul_self
    have hmul_right : g.1 * h = 1 := mul_eq_one_comm.mp hmul_left
    refine SU11.mem_iff.mpr ⟨?_, ?_⟩
    · calc hᴴ * SU11.signatureMatrix * h
          = (SU11.signatureMatrixᴴ * (star g.1)ᴴ * SU11.signatureMatrixᴴ) *
              SU11.signatureMatrix * h := by
            simp only [h, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = SU11.signatureMatrix * g.1 * (SU11.signatureMatrix * SU11.signatureMatrix) * h := by
            simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
              SU11.conjTranspose_signatureMatrix, Matrix.mul_assoc]
        _ = SU11.signatureMatrix * (g.1 * h) := by
            rw [SU11.signatureMatrix_mul_self, Matrix.mul_one, Matrix.mul_assoc]
        _ = SU11.signatureMatrix := by rw [hmul_right, Matrix.mul_one]
    · have hdet_prod : h.det * g.1.det = 1 := by
        rw [← Matrix.det_mul, hmul_left, Matrix.det_one]
      simpa [hdet] using hdet_prod⟩

@[simp]
theorem SU11.coe_inv (g : SU11) :
    ((g⁻¹ : SU11) : Matrix (Fin 2) (Fin 2) ℂ) =
      SU11.signatureMatrix * star (g : Matrix (Fin 2) (Fin 2) ℂ) * SU11.signatureMatrix :=
  rfl

instance instGroupSU11 : Group SU11 where
  inv_mul_cancel g := Subtype.ext <| by
    have hform := (SU11.mem_iff.mp g.2).1
    calc (SU11.signatureMatrix * star g.1 * SU11.signatureMatrix) * g.1
        = SU11.signatureMatrix * (g.1ᴴ * SU11.signatureMatrix * g.1) := by
          simp only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      _ = SU11.signatureMatrix * SU11.signatureMatrix := by rw [hform]
      _ = 1 := SU11.signatureMatrix_mul_self

/-- Left-signature invariance `gᴴ * J * g = J` for `g : SU11`. -/
theorem SU11.conjTranspose_mul_signatureMatrix_mul (g : SU11) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * SU11.signatureMatrix * (g : Matrix (Fin 2) (Fin 2) ℂ) =
      SU11.signatureMatrix :=
  (SU11.mem_iff.mp g.2).1

/-- Right-signature invariance `g * J * gᴴ = J` for `g : SU11`. -/
theorem SU11.mul_signatureMatrix_mul_conjTranspose (g : SU11) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) * SU11.signatureMatrix * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      SU11.signatureMatrix := by
  have h1 : (SU11.signatureMatrix * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
      SU11.signatureMatrix) * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    calc (SU11.signatureMatrix * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
          SU11.signatureMatrix) * (g : Matrix (Fin 2) (Fin 2) ℂ)
        = SU11.signatureMatrix * ((g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
            SU11.signatureMatrix * (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = SU11.signatureMatrix * SU11.signatureMatrix := by
          rw [SU11.conjTranspose_mul_signatureMatrix_mul]
      _ = 1 := SU11.signatureMatrix_mul_self
  have h2 : (g : Matrix (Fin 2) (Fin 2) ℂ) * (SU11.signatureMatrix *
      (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * SU11.signatureMatrix) = 1 :=
    mul_eq_one_comm.mp h1
  calc (g : Matrix (Fin 2) (Fin 2) ℂ) * SU11.signatureMatrix * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
      = ((g : Matrix (Fin 2) (Fin 2) ℂ) * (SU11.signatureMatrix *
          (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * SU11.signatureMatrix)) * SU11.signatureMatrix := by
        simp only [Matrix.mul_assoc, SU11.signatureMatrix_mul_self, Matrix.mul_one]
    _ = SU11.signatureMatrix := by rw [h2, one_mul]

/-- The carrier of `SU11` is a closed subset of `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem SU11.isClosed_carrier : IsClosed (SU11 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hset : (SU11 : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      {g | gᴴ * SU11.signatureMatrix * g = SU11.signatureMatrix} ∩ {g | g.det = 1} := by
    ext g
    exact SU11.mem_iff
  rw [hset]
  refine IsClosed.inter ?_ ?_
  · have hcont : Continuous (fun g : Matrix (Fin 2) (Fin 2) ℂ ↦
        gᴴ * SU11.signatureMatrix * g) := by
      simp_rw [← Matrix.star_eq_conjTranspose]
      exact (continuous_id.star.mul continuous_const).mul continuous_id
    exact isClosed_eq hcont continuous_const
  · exact isClosed_eq (Continuous.matrix_det continuous_id) continuous_const

instance instLocallyCompactSpaceSU11 : LocallyCompactSpace SU11 := by
  have hM : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℂ (Matrix (Fin 2) (Fin 2) ℂ)
  exact SU11.isClosed_carrier.locallyCompactSpace

instance instContinuousInvSU11 : ContinuousInv SU11 where
  continuous_inv := continuous_induced_rng.mpr
    ((continuous_const.mul continuous_subtype_val.star).mul continuous_const)

instance instIsTopologicalGroupSU11 : IsTopologicalGroup SU11 where

noncomputable instance instMeasurableSpaceSU11 : MeasurableSpace SU11 := borel SU11

instance instBorelSpaceSU11 : BorelSpace SU11 := ⟨rfl⟩

/-- Entrywise characterization of membership in $\mathrm{SU}(1, 1)$: a $2 \times 2$ complex
matrix lies in `SU11` if and only if its second row is the conjugate-transposed reflection of its
first row and $|A_{00}|^2 - |A_{01}|^2 = 1$. -/
theorem SU11.mem_iff_entries (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A ∈ SU11 ↔
      A 1 1 = star (A 0 0) ∧ A 1 0 = star (A 0 1) ∧
        Complex.normSq (A 0 0) - Complex.normSq (A 0 1) = 1 := by
  constructor
  · intro hA
    set g : SU11 := ⟨A, hA⟩
    have hL : Aᴴ * SU11.signatureMatrix * A = SU11.signatureMatrix :=
      SU11.conjTranspose_mul_signatureMatrix_mul g
    have hR : A * SU11.signatureMatrix * Aᴴ = SU11.signatureMatrix :=
      SU11.mul_signatureMatrix_mul_conjTranspose g
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using (SU11.mem_iff.mp hA).2
    have hL00 : Complex.normSq (A 0 0) - Complex.normSq (A 1 0) = 1 := by
      have h := congrFun (congrFun hL 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        SU11.signatureMatrix_apply_zero_zero, SU11.signatureMatrix_apply_zero_one,
        SU11.signatureMatrix_apply_one_zero, SU11.signatureMatrix_apply_one_one,
        mul_one, mul_zero, add_zero, zero_add, mul_neg, Complex.star_def] at h
      rw [← Complex.ofReal_inj, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
      linear_combination h
    have hL01 : star (A 0 0) * A 0 1 = star (A 1 0) * A 1 1 := by
      have h := congrFun (congrFun hL 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        SU11.signatureMatrix_apply_zero_zero, SU11.signatureMatrix_apply_zero_one,
        SU11.signatureMatrix_apply_one_zero, SU11.signatureMatrix_apply_one_one,
        mul_one, mul_zero, add_zero, zero_add, mul_neg] at h
      linear_combination h
    have hR00 : Complex.normSq (A 0 0) - Complex.normSq (A 0 1) = 1 := by
      have h := congrFun (congrFun hR 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        SU11.signatureMatrix_apply_zero_zero, SU11.signatureMatrix_apply_zero_one,
        SU11.signatureMatrix_apply_one_zero, SU11.signatureMatrix_apply_one_one,
        mul_one, mul_zero, add_zero, zero_add, mul_neg, Complex.star_def] at h
      rw [← Complex.ofReal_inj, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
      linear_combination h
    have hR01 : A 0 0 * star (A 1 0) = A 0 1 * star (A 1 1) := by
      have h := congrFun (congrFun hR 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        SU11.signatureMatrix_apply_zero_zero, SU11.signatureMatrix_apply_zero_one,
        SU11.signatureMatrix_apply_one_zero, SU11.signatureMatrix_apply_one_one,
        mul_one, mul_zero, add_zero, zero_add, mul_neg] at h
      linear_combination h
    have h11 : A 1 1 = star (A 0 0) := by
      have hns : (Complex.normSq (A 0 0) : ℂ) - (Complex.normSq (A 1 0) : ℂ) = 1 := by
        exact_mod_cast hL00
      have hns' : star (A 0 0) * A 0 0 - star (A 1 0) * A 1 0 = 1 := by
        simpa [Complex.normSq_eq_conj_mul_self] using hns
      calc A 1 1
          = (star (A 0 0) * A 0 0 - star (A 1 0) * A 1 0) * A 1 1 := by rw [hns', one_mul]
        _ = star (A 0 0) * (A 0 0 * A 1 1) - (star (A 1 0) * A 1 1) * A 1 0 := by ring
        _ = star (A 0 0) * (A 0 0 * A 1 1) - (star (A 0 0) * A 0 1) * A 1 0 := by rw [hL01]
        _ = star (A 0 0) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by ring
        _ = star (A 0 0) := by rw [hdet, mul_one]
    have h00_ne : A 0 0 ≠ 0 := by
      intro h0
      have hns : Complex.normSq (A 0 0) = 1 + Complex.normSq (A 0 1) := sub_eq_iff_eq_add.mp hR00
      have hpos : 0 < Complex.normSq (A 0 0) := by
        linarith [Complex.normSq_nonneg (A 0 1)]
      simp [h0] at hpos
    have h10 : A 1 0 = star (A 0 1) := by
      have hmul : A 0 0 * star (A 1 0) = A 0 0 * A 0 1 := by
        calc A 0 0 * star (A 1 0)
            = A 0 1 * star (A 1 1) := hR01
          _ = A 0 1 * A 0 0 := by rw [h11, star_star]
          _ = A 0 0 * A 0 1 := mul_comm _ _
      exact star_injective (by simpa using mul_left_cancel₀ h00_ne hmul)
    exact ⟨h11, h10, hR00⟩
  · rintro ⟨h11, h10, hns⟩
    have hnsC : starRingEnd ℂ (A 0 0) * A 0 0 - starRingEnd ℂ (A 0 1) * A 0 1 = 1 := by
      rw [← Complex.ofReal_inj, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self] at hns
      exact hns
    refine SU11.mem_iff.mpr ⟨?_, ?_⟩
    · have hentry : ∀ i j : Fin 2,
          (Aᴴ * SU11.signatureMatrix * A) i j = SU11.signatureMatrix i j := by
        rw [Fin.forall_fin_two]
        simp_rw [Fin.forall_fin_two]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
          linear_combination hnsC
        · simp [Matrix.mul_apply, Fin.sum_univ_two, h11, h10]
          ring
        · simp [Matrix.mul_apply, Fin.sum_univ_two, h11, h10]
          ring
        · simp [Matrix.mul_apply, Fin.sum_univ_two, h11]
          linear_combination -hnsC
      exact Matrix.ext hentry
    · rw [Matrix.det_fin_two, h11, h10, Complex.star_def]
      linear_combination hnsC

/-- Construct an element of `SU11` from complex parameters `α, β` satisfying
`|α|² - |β|² = 1`. -/
def SU11.mk (α β : ℂ) (h : Complex.normSq α - Complex.normSq β = 1) : SU11 :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then α else β) else (if j = 0 then star β else star α),
   (SU11.mem_iff_entries _).mpr ⟨by simp, by simp, by simp [h]⟩⟩

/-- The `(0, 0)` entry of `g : SU11`. -/
def SU11.alpha (g : SU11) : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0

/-- The `(0, 1)` entry of `g : SU11`. -/
def SU11.beta (g : SU11) : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1

/-- Entry `(0, 0)` of `g : SU11` equals `SU11.alpha g`. -/
theorem SU11.coe_apply_zero_zero (g : SU11) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = SU11.alpha g := by
  rw [SU11.alpha]

/-- Entry `(0, 1)` of `g : SU11` equals `SU11.beta g`. -/
theorem SU11.coe_apply_zero_one (g : SU11) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = SU11.beta g := by
  rw [SU11.beta]

@[simp]
theorem SU11.coe_apply_one_zero (g : SU11) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = star (SU11.beta g) :=
  ((SU11.mem_iff_entries g.1).mp g.2).2.1

@[simp]
theorem SU11.coe_apply_one_one (g : SU11) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star (SU11.alpha g) :=
  ((SU11.mem_iff_entries g.1).mp g.2).1

@[ext]
theorem SU11.ext {g h : SU11} (hα : SU11.alpha g = SU11.alpha h)
    (hβ : SU11.beta g = SU11.beta h) : g = h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SU11.coe_apply_zero_zero, SU11.coe_apply_zero_one, hα, hβ]

@[simp]
theorem SU11.alpha_mk (α β : ℂ) (h : Complex.normSq α - Complex.normSq β = 1) :
    SU11.alpha (SU11.mk α β h) = α := by
  rw [SU11.alpha, SU11.mk]; rfl

@[simp]
theorem SU11.beta_mk (α β : ℂ) (h : Complex.normSq α - Complex.normSq β = 1) :
    SU11.beta (SU11.mk α β h) = β := by
  rw [SU11.beta, SU11.mk]; rfl

@[simp]
theorem SU11.alpha_one : SU11.alpha (1 : SU11) = 1 := by
  rw [SU11.alpha]; rfl

@[simp]
theorem SU11.beta_one : SU11.beta (1 : SU11) = 0 := by
  rw [SU11.beta]; rfl

@[simp]
theorem SU11.alpha_mul (g h : SU11) :
    SU11.alpha (g * h) = SU11.alpha g * SU11.alpha h + SU11.beta g * star (SU11.beta h) := by
  simp [SU11.alpha, SU11.beta, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem SU11.beta_mul (g h : SU11) :
    SU11.beta (g * h) = SU11.alpha g * SU11.beta h + SU11.beta g * star (SU11.alpha h) := by
  simp [SU11.alpha, SU11.beta, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem SU11.alpha_inv (g : SU11) : SU11.alpha (g⁻¹) = star (SU11.alpha g) := by
  simp [SU11.alpha, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]

@[simp]
theorem SU11.beta_inv (g : SU11) : SU11.beta (g⁻¹) = -SU11.beta g := by
  simp [SU11.beta, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]

@[simp]
theorem SU11.normSq_alpha_sub_normSq_beta (g : SU11) :
    Complex.normSq (SU11.alpha g) - Complex.normSq (SU11.beta g) = 1 :=
  ((SU11.mem_iff_entries g.1).mp g.2).2.2

@[simp]
theorem SU11.one_le_normSq_alpha (g : SU11) : 1 ≤ Complex.normSq (SU11.alpha g) := by
  linarith [SU11.normSq_alpha_sub_normSq_beta g, Complex.normSq_nonneg (SU11.beta g)]

@[simp]
theorem SU11.alpha_ne_zero (g : SU11) : SU11.alpha g ≠ 0 := by
  intro h0
  have hle := SU11.one_le_normSq_alpha g
  rw [h0, Complex.normSq_zero] at hle
  norm_num at hle

@[simp]
theorem SU11.norm_beta_lt_norm_alpha (g : SU11) : ‖SU11.beta g‖ < ‖SU11.alpha g‖ := by
  have hsq : ‖SU11.beta g‖ ^ 2 < ‖SU11.alpha g‖ ^ 2 := by
    have h := SU11.normSq_alpha_sub_normSq_beta g
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    linarith
  nlinarith [norm_nonneg (SU11.alpha g), norm_nonneg (SU11.beta g)]

/-- Continuity of the `(0, 0)` entry map `SU11.alpha`. -/
theorem SU11.continuous_alpha : Continuous SU11.alpha :=
  (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)

/-- Continuity of the `(0, 1)` entry map `SU11.beta`. -/
theorem SU11.continuous_beta : Continuous SU11.beta :=
  (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtype_val)

/-- The canonical group homomorphism embedding `SU11` into
`Matrix.SpecialLinearGroup (Fin 2) ℂ`. -/
def SU11.toSL2C : SU11 →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun g := ⟨g.1, (SU11.mem_iff.mp g.2).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem SU11.coe_toSL2C (g : SU11) :
    ((SU11.toSL2C g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = g := by
  rw [SU11.toSL2C]; rfl

/-- Continuity of the embedding `SU11.toSL2C`. -/
theorem SU11.continuous_toSL2C : Continuous SU11.toSL2C :=
  continuous_induced_rng.mpr continuous_subtype_val

/-- Injectivity of the embedding `SU11.toSL2C`. -/
theorem SU11.injective_toSL2C : Function.Injective SU11.toSL2C := fun _ _ hgh ↦
  Subtype.ext (congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
    (x : Matrix (Fin 2) (Fin 2) ℂ)) hgh)

/-! ### Maximal compact $\mathrm{U}(1)$ subgroup, hyperbolic boosts, and Euler decomposition -/

/-- The maximal compact $\mathrm{U}(1)$ subgroup parametrization
$\theta \mapsto \mathrm{diag}(e^{i\theta/2}, e^{-i\theta/2})$ of `SU11`. -/
noncomputable def SU11.rot (θ : ℝ) : SU11 :=
  SU11.mk (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) 0 (by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow,
      Complex.normSq_zero, sub_zero])

@[simp]
theorem SU11.alpha_rot (θ : ℝ) :
    SU11.alpha (SU11.rot θ) = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [SU11.rot, SU11.alpha_mk]

@[simp]
theorem SU11.beta_rot (θ : ℝ) : SU11.beta (SU11.rot θ) = 0 := by
  rw [SU11.rot, SU11.beta_mk]

@[simp]
theorem SU11.rot_zero : SU11.rot 0 = 1 := by
  ext <;> simp

/-- Periodicity of `SU11.rot` with period `4 * π`. -/
@[simp]
theorem SU11.rot_four_pi : SU11.rot (4 * Real.pi) = 1 := by
  ext
  · simp only [SU11.alpha_rot, SU11.alpha_one]
    have harg : (((4 * Real.pi / 2 : ℝ) : ℂ)) * Complex.I = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  · simp

/-- Group homomorphism additivity of `SU11.rot`. -/
theorem SU11.rot_add (θ₁ θ₂ : ℝ) : SU11.rot (θ₁ + θ₂) = SU11.rot θ₁ * SU11.rot θ₂ := by
  ext
  · simp only [SU11.alpha_rot, SU11.alpha_mul, SU11.beta_rot]
    rw [star_zero, mul_zero, add_zero, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp

/-- Inversion law for `SU11.rot`. -/
theorem SU11.rot_neg (θ : ℝ) : SU11.rot (-θ) = (SU11.rot θ)⁻¹ := by
  ext
  · simp only [SU11.alpha_rot, SU11.alpha_inv]
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  · simp

/-- Continuity of the rotation parametrization `SU11.rot`. -/
theorem SU11.continuous_rot : Continuous SU11.rot := by
  rw [continuous_induced_rng]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [SU11.rot, SU11.mk] <;> fun_prop

/-- The hyperbolic boost one-parameter subgroup of `SU11` with
$\alpha = \cosh(\tau/2)$ and $\beta = \sinh(\tau/2)$. -/
noncomputable def SU11.boost (τ : ℝ) : SU11 :=
  SU11.mk (Real.cosh (τ / 2) : ℂ) (Real.sinh (τ / 2) : ℂ) (by
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq]
    exact Real.cosh_sq_sub_sinh_sq (τ / 2))

@[simp]
theorem SU11.alpha_boost (τ : ℝ) : SU11.alpha (SU11.boost τ) = (Real.cosh (τ / 2) : ℂ) := by
  rw [SU11.boost, SU11.alpha_mk]

@[simp]
theorem SU11.beta_boost (τ : ℝ) : SU11.beta (SU11.boost τ) = (Real.sinh (τ / 2) : ℂ) := by
  rw [SU11.boost, SU11.beta_mk]

@[simp]
theorem SU11.boost_zero : SU11.boost 0 = 1 := by
  ext <;> simp

/-- Group homomorphism additivity of `SU11.boost`. -/
theorem SU11.boost_add (τ₁ τ₂ : ℝ) : SU11.boost (τ₁ + τ₂) = SU11.boost τ₁ * SU11.boost τ₂ := by
  ext
  · simp only [SU11.alpha_boost, SU11.alpha_mul, SU11.beta_boost]
    have h : (τ₁ + τ₂) / 2 = τ₁ / 2 + τ₂ / 2 := by ring
    rw [h, Real.cosh_add, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  · simp only [SU11.beta_boost, SU11.beta_mul, SU11.alpha_boost]
    have h : (τ₁ + τ₂) / 2 = τ₁ / 2 + τ₂ / 2 := by ring
    rw [h, Real.sinh_add, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring

/-- Inversion law for `SU11.boost`. -/
theorem SU11.boost_neg (τ : ℝ) : SU11.boost (-τ) = (SU11.boost τ)⁻¹ := by
  ext
  · simp only [SU11.alpha_boost, SU11.alpha_inv, neg_div, Real.cosh_neg]
    rw [Complex.star_def, Complex.conj_ofReal]
  · simp [neg_div]

/-- Continuity of the hyperbolic boost parametrization `SU11.boost`. -/
theorem SU11.continuous_boost : Continuous SU11.boost := by
  rw [continuous_induced_rng]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [SU11.boost, SU11.mk] <;> fun_prop

/-- The Euler decomposition `rot φ * boost τ * rot ψ` on `SU11`. -/
noncomputable def SU11.euler (τ φ ψ : ℝ) : SU11 :=
  SU11.rot φ * SU11.boost τ * SU11.rot ψ

/-- Definitional expansion of `SU11.euler`. -/
theorem SU11.euler_def (τ φ ψ : ℝ) :
    SU11.euler τ φ ψ = SU11.rot φ * SU11.boost τ * SU11.rot ψ := by
  rw [SU11.euler]

@[simp]
theorem SU11.alpha_euler (τ φ ψ : ℝ) :
    SU11.alpha (SU11.euler τ φ ψ) =
      Complex.exp ((((φ + ψ) / 2 : ℝ) : ℂ) * Complex.I) * (Real.cosh (τ / 2) : ℂ) := by
  simp only [SU11.euler, SU11.alpha_mul, SU11.beta_mul, SU11.alpha_rot, SU11.beta_rot,
    SU11.alpha_boost, SU11.beta_boost, star_zero, zero_mul, mul_zero, add_zero]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

@[simp]
theorem SU11.beta_euler (τ φ ψ : ℝ) :
    SU11.beta (SU11.euler τ φ ψ) =
      Complex.exp ((((φ - ψ) / 2 : ℝ) : ℂ) * Complex.I) * (Real.sinh (τ / 2) : ℂ) := by
  simp only [SU11.euler, SU11.alpha_mul, SU11.beta_mul, SU11.alpha_rot, SU11.beta_rot,
    SU11.alpha_boost, SU11.beta_boost, zero_mul, mul_zero, add_zero, zero_add]
  have hconj : star (Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((((-ψ / 2 : ℝ) : ℂ)) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  rw [hconj, mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Continuity of the Euler parametrization `(τ, φ, ψ) ↦ SU11.euler τ φ ψ`. -/
theorem SU11.continuous_euler :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ SU11.euler p.1 p.2.1 p.2.2) :=
  ((SU11.continuous_rot.comp continuous_snd.fst).mul
    (SU11.continuous_boost.comp continuous_fst)).mul
    (SU11.continuous_rot.comp continuous_snd.snd)

private theorem exists_exp_mul_norm_eq (z : ℂ) :
    ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.arg z, ?_⟩
    rw [mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- Every element of `SU11` admits an Euler decomposition `SU11.euler τ φ ψ`. -/
theorem SU11.exists_euler (g : SU11) : ∃ τ φ ψ : ℝ, SU11.euler τ φ ψ = g := by
  set τ : ℝ := 2 * Real.arsinh ‖SU11.beta g‖
  have hsinh : Real.sinh (τ / 2) = ‖SU11.beta g‖ := by
    have hdiv : τ / 2 = Real.arsinh ‖SU11.beta g‖ := by ring
    rw [hdiv, Real.sinh_arsinh]
  have hcosh : Real.cosh (τ / 2) = ‖SU11.alpha g‖ := by
    have hdiv : τ / 2 = Real.arsinh ‖SU11.beta g‖ := by ring
    rw [hdiv, Real.cosh_arsinh]
    have hsq : 1 + ‖SU11.beta g‖ ^ 2 = ‖SU11.alpha g‖ ^ 2 := by
      have h := SU11.normSq_alpha_sub_normSq_beta g
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
      linarith
    rw [hsq, Real.sqrt_sq (norm_nonneg (SU11.alpha g))]
  obtain ⟨u, hu⟩ := exists_exp_mul_norm_eq (SU11.alpha g)
  obtain ⟨v, hv⟩ := exists_exp_mul_norm_eq (SU11.beta g)
  refine ⟨τ, u + v, u - v, SU11.ext ?_ ?_⟩
  · simp only [SU11.alpha_euler, hcosh]
    have huv : (u + v + (u - v)) / 2 = u := by ring
    rw [huv, hu]
  · simp only [SU11.beta_euler, hsinh]
    have huv : (u + v - (u - v)) / 2 = v := by ring
    rw [huv, hv]

/-- Open-chart injectivity of the Euler parametrization on
`(0, ∞) × (0, 2π) × (-2π, 2π)`. -/
theorem SU11.injOn_euler :
    Set.InjOn (fun p : ℝ × ℝ × ℝ ↦ SU11.euler p.1 p.2.1 p.2.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ
        Set.Ioo (-2 * Real.pi) (2 * Real.pi)) := by
  rintro ⟨τ₁, φ₁, ψ₁⟩ ⟨hτ₁, hφ₁, hψ₁⟩ ⟨τ₂, φ₂, ψ₂⟩ ⟨hτ₂, hφ₂, hψ₂⟩ heq
  have hτ₁_pos : 0 < τ₁ := hτ₁
  have hτ₂_pos : 0 < τ₂ := hτ₂
  obtain ⟨hφ₁_lo, hφ₁_hi⟩ := hφ₁
  obtain ⟨hψ₁_lo, hψ₁_hi⟩ := hψ₁
  obtain ⟨hφ₂_lo, hφ₂_hi⟩ := hφ₂
  obtain ⟨hψ₂_lo, hψ₂_hi⟩ := hψ₂
  dsimp only at hφ₁_lo hφ₁_hi hψ₁_lo hψ₁_hi hφ₂_lo hφ₂_hi hψ₂_lo hψ₂_hi
  have hα := congrArg SU11.alpha heq
  have hβ := congrArg SU11.beta heq
  simp only [SU11.alpha_euler, SU11.beta_euler] at hα hβ
  have hcosh_eq : Real.cosh (τ₁ / 2) = Real.cosh (τ₂ / 2) := by
    have hn := congrArg norm hα
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.cosh_pos _).le] at hn
    exact hn
  have hτ : τ₁ = τ₂ := by
    have hhalf : τ₁ / 2 = τ₂ / 2 :=
      Real.cosh_strictMonoOn.injOn (Set.mem_Ici.mpr (by linarith))
        (Set.mem_Ici.mpr (by linarith)) hcosh_eq
    linarith
  subst hτ
  have hcosh_ne : (Real.cosh (τ₁ / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hsinh_ne : (Real.sinh (τ₁ / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (by linarith)).ne'
  have hexp_add : Complex.exp ((((φ₁ + ψ₁) / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((φ₂ + ψ₂) / 2 : ℝ) : ℂ) * Complex.I) :=
    mul_right_cancel₀ hcosh_ne hα
  have hexp_sub : Complex.exp ((((φ₁ - ψ₁) / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((φ₂ - ψ₂) / 2 : ℝ) : ℂ) * Complex.I) :=
    mul_right_cancel₀ hsinh_ne hβ
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_add
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_sub
  have hk_real : (φ₁ + ψ₁) / 2 = (φ₂ + ψ₂) / 2 + k * (2 * Real.pi) := by
    have hk' := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sub_zero, Complex.add_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re, Complex.intCast_im, zero_mul] at hk'
    linarith
  have hm_real : (φ₁ - ψ₁) / 2 = (φ₂ - ψ₂) / 2 + m * (2 * Real.pi) := by
    have hm' := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sub_zero, Complex.add_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re, Complex.intCast_im, zero_mul] at hm'
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hkm_eq : φ₁ - φ₂ = (k + m : ℤ) * (2 * Real.pi) := by
    push_cast
    linarith
  have hkm_zero : k + m = 0 := by
    have hlt : -1 < ((k + m : ℤ) : ℝ) := by nlinarith
    have hgt : ((k + m : ℤ) : ℝ) < 1 := by nlinarith
    have hlt_int : (-1 : ℤ) < k + m := by exact_mod_cast hlt
    have hgt_int : k + m < (1 : ℤ) := by exact_mod_cast hgt
    omega
  have hφ : φ₁ = φ₂ := by
    have h : φ₁ - φ₂ = 0 := by rw [hkm_eq, hkm_zero]; simp
    linarith
  subst hφ
  have hk_eq : ψ₁ - ψ₂ = (k : ℝ) * (4 * Real.pi) := by linarith
  have hk_zero : k = 0 := by
    have hlt : -1 < (k : ℝ) := by nlinarith
    have hgt : (k : ℝ) < 1 := by nlinarith
    have hlt_int : (-1 : ℤ) < k := by exact_mod_cast hlt
    have hgt_int : k < (1 : ℤ) := by exact_mod_cast hgt
    omega
  have hψ : ψ₁ = ψ₂ := by
    have h : ψ₁ - ψ₂ = 0 := by rw [hk_eq, hk_zero]; simp
    linarith
  subst hψ
  rfl

/-! ### Fractional-linear Möbius action on the open unit disk -/

/-- The fractional-linear Möbius action of `SU11` on `ℂ`:
`g • z = (α z + β) / (conj β z + conj α)`. -/
noncomputable def SU11.moebius (g : SU11) (z : ℂ) : ℂ :=
  (SU11.alpha g * z + SU11.beta g) / (star (SU11.beta g) * z + star (SU11.alpha g))

/-- Definitional formula for the Möbius action `SU11.moebius g z`. -/
theorem SU11.moebius_def (g : SU11) (z : ℂ) :
    SU11.moebius g z =
      (SU11.alpha g * z + SU11.beta g) / (star (SU11.beta g) * z + star (SU11.alpha g)) := by
  rw [SU11.moebius]

/-- For every `g : SU11` and `z` in the open unit disk `Metric.ball 0 1`, the Möbius
denominator `star (SU11.beta g) * z + star (SU11.alpha g)` is nonzero. -/
theorem SU11.denom_ne_zero (g : SU11) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    star (SU11.beta g) * z + star (SU11.alpha g) ≠ 0 := by
  intro h0
  have halpha : star (SU11.alpha g) = -(star (SU11.beta g) * z) := eq_neg_of_add_eq_zero_right h0
  have hn : ‖SU11.alpha g‖ ≤ ‖SU11.beta g‖ := by
    calc ‖SU11.alpha g‖
        = ‖star (SU11.alpha g)‖ := (norm_star _).symm
      _ = ‖-(star (SU11.beta g) * z)‖ := by rw [halpha]
      _ = ‖SU11.beta g‖ * ‖z‖ := by simp
      _ ≤ ‖SU11.beta g‖ * 1 := by
        gcongr
        exact (mem_ball_zero_iff.mp hz).le
      _ = ‖SU11.beta g‖ := mul_one _
  exact (SU11.norm_beta_lt_norm_alpha g).not_ge hn

/-- Hyperbolic metric identity for the Möbius action of `SU11`:
`1 - ‖moebius g z‖² = (1 - ‖z‖²) / ‖star (SU11.beta g) * z + star (SU11.alpha g)‖²`. -/
theorem SU11.one_sub_norm_sq_moebius (g : SU11) {z : ℂ}
    (hz : star (SU11.beta g) * z + star (SU11.alpha g) ≠ 0) :
    1 - ‖SU11.moebius g z‖ ^ 2 =
      (1 - ‖z‖ ^ 2) / ‖star (SU11.beta g) * z + star (SU11.alpha g)‖ ^ 2 := by
  set u := SU11.alpha g * z + SU11.beta g
  set v := star (SU11.beta g) * z + star (SU11.alpha g)
  have hv_norm_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hnum : ‖v‖ ^ 2 - ‖u‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    have hns : star (SU11.alpha g) * SU11.alpha g - star (SU11.beta g) * SU11.beta g = 1 := by
      have h := SU11.normSq_alpha_sub_normSq_beta g
      rw [← Complex.ofReal_inj, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self,
        ← Complex.star_def] at h
      exact h
    calc star v * v - star u * u
        = (star (SU11.alpha g) * SU11.alpha g - star (SU11.beta g) * SU11.beta g) *
            (1 - star z * z) := by
          simp only [u, v, star_add, star_mul, star_star]
          ring
      _ = 1 - star z * z := by rw [hns, one_mul]
  rw [SU11.moebius_def, norm_div, div_pow, one_sub_div hv_norm_sq, hnum]

/-- Every element of `SU11` maps the open unit disk `Metric.ball 0 1` into itself. -/
theorem SU11.mapsTo_ball_moebius (g : SU11) :
    Set.MapsTo (SU11.moebius g) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hden := SU11.denom_ne_zero g hz
  rw [mem_ball_zero_iff] at hz ⊢
  have hid := SU11.one_sub_norm_sq_moebius g hden
  have hpos : 0 < 1 - ‖SU11.moebius g z‖ ^ 2 := by
    rw [hid]
    refine div_pos ?_ (sq_pos_of_pos (norm_pos_iff.mpr hden))
    nlinarith [norm_nonneg z]
  nlinarith [norm_nonneg (SU11.moebius g z)]

@[simp]
theorem SU11.moebius_one (z : ℂ) : SU11.moebius 1 z = z := by
  simp [SU11.moebius_def]

/-- Automorphic cocycle multiplication law for the Möbius denominator. -/
theorem SU11.cocycle_mul (g h : SU11) {z : ℂ}
    (hz : star (SU11.beta h) * z + star (SU11.alpha h) ≠ 0) :
    star (SU11.beta (g * h)) * z + star (SU11.alpha (g * h)) =
      (star (SU11.beta g) * SU11.moebius h z + star (SU11.alpha g)) *
        (star (SU11.beta h) * z + star (SU11.alpha h)) := by
  rw [SU11.moebius_def, add_mul, mul_assoc, div_mul_cancel₀ _ hz]
  simp only [SU11.alpha_mul, SU11.beta_mul, star_add, star_mul, star_star]
  ring

/-- Group action law `SU11.moebius (g * h) z = SU11.moebius g (SU11.moebius h z)` on the open
unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem SU11.moebius_mul (g h : SU11) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    SU11.moebius (g * h) z = SU11.moebius g (SU11.moebius h z) := by
  have hdh : star (SU11.beta h) * z + star (SU11.alpha h) ≠ 0 := SU11.denom_ne_zero h hz
  have hcoc := SU11.cocycle_mul g h hdh
  set d₁ := star (SU11.beta h) * z + star (SU11.alpha h)
  set d₂ := star (SU11.beta g) * SU11.moebius h z + star (SU11.alpha g)
  have hmul_d₁ : SU11.moebius h z * d₁ = SU11.alpha h * z + SU11.beta h := by
    rw [SU11.moebius_def]
    exact div_mul_cancel₀ _ hdh
  calc SU11.moebius (g * h) z
      = (SU11.alpha (g * h) * z + SU11.beta (g * h)) / (d₂ * d₁) := by
        rw [SU11.moebius_def, hcoc]
    _ = (SU11.alpha g * (SU11.moebius h z * d₁) + SU11.beta g * d₁) / (d₂ * d₁) := by
        rw [hmul_d₁]
        simp only [d₁, SU11.alpha_mul, SU11.beta_mul]
        ring_nf
    _ = ((SU11.alpha g * SU11.moebius h z + SU11.beta g) * d₁) / (d₂ * d₁) := by
        ring_nf
    _ = SU11.moebius g (SU11.moebius h z) := by
        rw [mul_div_mul_right _ _ hdh]
        rfl

/-- Inverse cancellation `SU11.moebius g⁻¹ (SU11.moebius g z) = z` on `Metric.ball (0 : ℂ) 1`. -/
theorem SU11.moebius_inv_apply (g : SU11) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    SU11.moebius g⁻¹ (SU11.moebius g z) = z := by
  rw [← SU11.moebius_mul g⁻¹ g hz, inv_mul_cancel, SU11.moebius_one]

/-- Every element of `SU11` acts bijectively on the open unit disk `Metric.ball 0 1`. -/
theorem SU11.bijOn_ball_moebius (g : SU11) :
    Set.BijOn (SU11.moebius g) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  refine ⟨SU11.mapsTo_ball_moebius g, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' := congrArg (SU11.moebius g⁻¹) hxy
    simpa [SU11.moebius_inv_apply g hx, SU11.moebius_inv_apply g hy] using hx'
  · intro w hw
    refine ⟨SU11.moebius g⁻¹ w, SU11.mapsTo_ball_moebius g⁻¹ hw, ?_⟩
    simpa using SU11.moebius_inv_apply g⁻¹ hw

/-- Complex derivative of `SU11.moebius g` at any point where the denominator is nonzero:
`d/dz (moebius g z) = 1 / (star (SU11.beta g) * z + star (SU11.alpha g))²`. -/
theorem SU11.hasDerivAt_moebius (g : SU11) {z : ℂ}
    (hz : star (SU11.beta g) * z + star (SU11.alpha g) ≠ 0) :
    HasDerivAt (SU11.moebius g) (1 / (star (SU11.beta g) * z + star (SU11.alpha g)) ^ 2) z := by
  have hnum : HasDerivAt (fun w : ℂ ↦ SU11.alpha g * w + SU11.beta g) (SU11.alpha g) z := by
    simpa using ((hasDerivAt_id z).const_mul (SU11.alpha g)).add_const (SU11.beta g)
  have hden : HasDerivAt (fun w : ℂ ↦ star (SU11.beta g) * w + star (SU11.alpha g))
      (star (SU11.beta g)) z := by
    simpa using ((hasDerivAt_id z).const_mul (star (SU11.beta g))).add_const
      (star (SU11.alpha g))
  have hdiv := hnum.div hden hz
  have halg : (SU11.alpha g * (star (SU11.beta g) * z + star (SU11.alpha g)) -
      (SU11.alpha g * z + SU11.beta g) * star (SU11.beta g)) /
      (star (SU11.beta g) * z + star (SU11.alpha g)) ^ 2 =
      1 / (star (SU11.beta g) * z + star (SU11.alpha g)) ^ 2 := by
    have hns : SU11.alpha g * star (SU11.alpha g) - SU11.beta g * star (SU11.beta g) = 1 := by
      have h : (Complex.normSq (SU11.alpha g) : ℂ) - (Complex.normSq (SU11.beta g) : ℂ) = 1 := by
        exact_mod_cast SU11.normSq_alpha_sub_normSq_beta g
      simpa [Complex.mul_conj] using h
    congr 1
    calc SU11.alpha g * (star (SU11.beta g) * z + star (SU11.alpha g)) -
          (SU11.alpha g * z + SU11.beta g) * star (SU11.beta g)
        = SU11.alpha g * star (SU11.alpha g) - SU11.beta g * star (SU11.beta g) := by ring
      _ = 1 := hns
  have hfn : SU11.moebius g =
      (fun w : ℂ ↦ SU11.alpha g * w + SU11.beta g) /
        (fun w : ℂ ↦ star (SU11.beta g) * w + star (SU11.alpha g)) :=
    rfl
  rw [hfn, ← halg]
  exact hdiv

/-- Every element of `SU11` acts holomorphically on `Metric.ball (0 : ℂ) 1`. -/
theorem SU11.differentiableOn_ball_moebius (g : SU11) :
    DifferentiableOn ℂ (SU11.moebius g) (Metric.ball (0 : ℂ) 1) := fun _ hz ↦
  (SU11.hasDerivAt_moebius g (SU11.denom_ne_zero g hz)).differentiableAt.differentiableWithinAt

private theorem exists_moebius_zero_eq {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∃ g : SU11, SU11.moebius g 0 = w := by
  rw [mem_ball_zero_iff] at hw
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  set r : ℝ := (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hr_sq : r ^ 2 * (1 - ‖w‖ ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  refine ⟨SU11.mk (r : ℂ) ((r : ℂ) * w) ?_, ?_⟩
  · rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, ← sq]
    linarith
  · have hstar : star (r : ℂ) = (r : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    simp only [SU11.moebius_def, SU11.alpha_mk, SU11.beta_mk, mul_zero, zero_add, hstar]
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]

/-- Transitivity of the `SU11` Möbius action on the open unit disk `Metric.ball 0 1`. -/
theorem SU11.exists_moebius_eq {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∃ g : SU11, SU11.moebius g z = w := by
  obtain ⟨g₁, hg₁⟩ := exists_moebius_zero_eq hz
  obtain ⟨g₂, hg₂⟩ := exists_moebius_zero_eq hw
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  rw [SU11.moebius_mul g₂ g₁⁻¹ hz, ← hg₁,
    SU11.moebius_inv_apply g₁ (Metric.mem_ball_self zero_lt_one), hg₂]

/-- Action of the maximal compact rotation `SU11.rot θ` on `ℂ` as rotation by `θ`. -/
@[simp]
theorem SU11.moebius_rot (θ : ℝ) (z : ℂ) :
    SU11.moebius (SU11.rot θ) z = Complex.exp ((θ : ℂ) * Complex.I) * z := by
  simp only [SU11.moebius_def, SU11.alpha_rot, SU11.beta_rot, star_zero, zero_mul, add_zero,
    zero_add]
  have hstar : star (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  rw [hstar, mul_div_right_comm, ← Complex.exp_sub]
  congr 2
  push_cast
  ring

/-- Evaluation of `SU11.moebius g 0` equals `SU11.beta g / star (SU11.alpha g)`. -/
@[simp]
theorem SU11.moebius_apply_zero (g : SU11) :
    SU11.moebius g 0 = SU11.beta g / star (SU11.alpha g) := by
  simp [SU11.moebius_def]

/-- Characterization of the stabilizer of `0 ∈ ℂ`: `moebius g 0 = 0 ↔ beta g = 0`. -/
theorem SU11.moebius_apply_zero_eq_zero_iff (g : SU11) :
    SU11.moebius g 0 = 0 ↔ SU11.beta g = 0 := by
  rw [SU11.moebius_apply_zero, div_eq_zero_iff, star_eq_zero]
  simp [SU11.alpha_ne_zero g]

/-- Every element of `SU11` with `beta g = 0` equals `SU11.rot θ` for some `θ ∈ [0, 4π)`. -/
theorem SU11.beta_eq_zero_iff_exists_rot (g : SU11) :
    SU11.beta g = 0 ↔ ∃ θ ∈ Set.Ico (0 : ℝ) (4 * Real.pi), SU11.rot θ = g := by
  constructor
  · intro hβ
    have hns := SU11.normSq_alpha_sub_normSq_beta g
    rw [hβ, Complex.normSq_zero, sub_zero, Complex.normSq_eq_norm_sq] at hns
    have hnorm : ‖SU11.alpha g‖ = 1 := by nlinarith [norm_nonneg (SU11.alpha g)]
    set φ : ℝ := Complex.arg (SU11.alpha g)
    have hφ_lo : -Real.pi < φ := Complex.neg_pi_lt_arg (SU11.alpha g)
    have hφ_hi : φ ≤ Real.pi := Complex.arg_le_pi (SU11.alpha g)
    have hexp : Complex.exp ((φ : ℂ) * Complex.I) = SU11.alpha g := by
      have h := Complex.norm_mul_exp_arg_mul_I (SU11.alpha g)
      simpa [hnorm, φ] using h
    by_cases hφ0 : 0 ≤ φ
    · refine ⟨2 * φ, ⟨by linarith, by linarith [Real.pi_pos]⟩, SU11.ext ?_ (by simp [hβ])⟩
      simpa [show (2 * φ) / 2 = φ by ring] using hexp
    · have hφ_neg : φ < 0 := lt_of_not_ge hφ0
      refine ⟨2 * φ + 4 * Real.pi, ⟨by linarith, by linarith⟩, SU11.ext ?_ (by simp [hβ])⟩
      simp only [SU11.alpha_rot]
      have harg : (((2 * φ + 4 * Real.pi) / 2 : ℝ) : ℂ) * Complex.I =
          (φ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp]
  · rintro ⟨θ, _, rfl⟩
    exact SU11.beta_rot θ

end PaperLib.Matrix

