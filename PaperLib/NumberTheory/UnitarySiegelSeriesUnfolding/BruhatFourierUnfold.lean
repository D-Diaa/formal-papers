module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Siegel Parabolic Bruhat Decomposition and Adelic Fourier Unfolding on GU(n, n)

This module develops the exact algebraic and measure-theoretic theory of the Siegel parabolic
subgroup $P_S = M_S \ltimes N_S$, the open Bruhat cell $P_S w_n N_S$, boundary cell stabilizer
vanishing for nondegenerate Hermitian Fourier indices $\beta$, and adelic / restricted-product
Fourier unfolding and Euler factorization for $\mathrm{GU}(n, n)$ and $\mathrm{U}(n, n)$ over
commutative rings and fields with involution.

All theorems are proved under standard Lean axioms.
-/

public section

open scoped Matrix BigOperators

namespace UnitarySiegel

universe u

private theorem gl_inv_mul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m] {R : Type*}
    [CommRing R] [StarRing R] (A : GL m R) : (A⁻¹).valᴴ * A.valᴴ = 1 := by
  rw [← Matrix.conjTranspose_mul, Units.mul_inv A, Matrix.conjTranspose_one]

private theorem gl_mul_inv_conjTranspose {m : Type*} [Fintype m] [DecidableEq m] {R : Type*}
    [CommRing R] [StarRing R] (A : GL m R) : A.valᴴ * (A⁻¹).valᴴ = 1 := by
  rw [← Matrix.conjTranspose_mul, Units.inv_mul A, Matrix.conjTranspose_one]

private theorem one_toBlocks₂₁ {R : Type*} [Semiring R] {n : ℕ} :
    (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).toBlocks₂₁ = 0 := by
  rw [← Matrix.fromBlocks_one]; exact Matrix.toBlocks_fromBlocks₂₁ _ _ _ _

/-! ### Section 1: Skew-Hermitian Form and Unitary / Similitude Groups -/

/-- The standard skew-Hermitian matrix $\begin{pmatrix} 0 & -I_n \\ I_n & 0 \end{pmatrix}$. -/
def siegelJ (E : Type u) [Ring E] (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E :=
  Matrix.fromBlocks 0 (-1) 1 0

theorem siegelJ_def (E : Type u) [Ring E] (n : ℕ) :
    siegelJ E n = Matrix.fromBlocks 0 (-1) 1 0 := by unfold siegelJ; rfl
@[simp] theorem siegelJ_toBlocks₁₁ (E : Type u) [Ring E] (n : ℕ) :
    (siegelJ E n).toBlocks₁₁ = 0 := by simp [siegelJ_def]
@[simp] theorem siegelJ_toBlocks₁₂ (E : Type u) [Ring E] (n : ℕ) :
    (siegelJ E n).toBlocks₁₂ = -1 := by simp [siegelJ_def]
@[simp] theorem siegelJ_toBlocks₂₁ (E : Type u) [Ring E] (n : ℕ) :
    (siegelJ E n).toBlocks₂₁ = 1 := by simp [siegelJ_def]
@[simp] theorem siegelJ_toBlocks₂₂ (E : Type u) [Ring E] (n : ℕ) :
    (siegelJ E n).toBlocks₂₂ = 0 := by simp [siegelJ_def]
/-- `siegelJ` is skew-Hermitian: $J^H = -J$. -/
@[simp] theorem siegelJ_conjTranspose (E : Type u) [Ring E] [StarRing E] (n : ℕ) :
    (siegelJ E n)ᴴ = -siegelJ E n := by
  rw [siegelJ_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]; simp
/-- `siegelJ` squares to $-I_{2n}$. -/
@[simp] theorem siegelJ_mul_siegelJ (E : Type u) [Ring E] (n : ℕ) :
    siegelJ E n * siegelJ E n = -1 := by
  rw [siegelJ_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]; simp
/-- `siegelJ` is a unit with inverse `-siegelJ`. -/
theorem isUnit_siegelJ (E : Type u) [Ring E] (n : ℕ) : IsUnit (siegelJ E n) :=
  ⟨⟨siegelJ E n, -siegelJ E n, by simp [siegelJ_mul_siegelJ], by simp [siegelJ_mul_siegelJ]⟩, rfl⟩
/-- The determinant of `siegelJ E n` equals $1$ over any commutative ring. -/
@[simp] theorem det_siegelJ (E : Type u) [CommRing E] (n : ℕ) : (siegelJ E n).det = 1 := by
  have hfac : siegelJ E n = Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) E) (-1) 0 1 *
      Matrix.fromBlocks 1 0 1 1 * Matrix.fromBlocks 1 (-1) 0 1 := by
    rw [siegelJ_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  rw [hfac, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]; simp

section CommStarRing
variable {E : Type u} [CommRing E] [StarRing E] {n : ℕ}

/-- If $\mu \in E^\times$ is star-fixed, then so is $\mu^{-1}$. -/
theorem star_inv_unit_eq {μ : Eˣ} (hμ : star (μ : E) = (μ : E)) :
    star (μ⁻¹.val : E) = (μ⁻¹.val : E) := by
  have h1 : (μ : E) * star (μ⁻¹.val : E) = 1 := by rw [← hμ, ← star_mul]; simp
  calc star (μ⁻¹.val : E)
      = (μ⁻¹.val : E) * ((μ : E) * star (μ⁻¹.val : E)) := by rw [← mul_assoc]; simp
    _ = (μ⁻¹.val : E) := by rw [h1, mul_one]

/-- Similitude unitary condition: $\mu^* = \mu$ and $g^H J g = \mu J$. -/
def IsSimilitudeUnitary (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) (μ : Eˣ) : Prop :=
  star (μ : E) = (μ : E) ∧ gᴴ * siegelJ E n * g = (μ : E) • siegelJ E n
@[simp] theorem isSimilitudeUnitary_iff (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) (μ : Eˣ) :
    IsSimilitudeUnitary g μ ↔
      star (μ : E) = (μ : E) ∧ gᴴ * siegelJ E n * g = (μ : E) • siegelJ E n := by
  unfold IsSimilitudeUnitary; rfl

/-- Unitary condition $g^H J g = J$ defining $\mathrm{U}(n, n)$. -/
def IsUnitarySiegel (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) : Prop :=
  gᴴ * siegelJ E n * g = siegelJ E n
@[simp] theorem isUnitarySiegel_iff (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) :
    IsUnitarySiegel g ↔ gᴴ * siegelJ E n * g = siegelJ E n := by unfold IsUnitarySiegel; rfl
theorem isUnitarySiegel_iff_isSimilitudeUnitary_one
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) :
    IsUnitarySiegel g ↔ IsSimilitudeUnitary g 1 := by
  simp [isUnitarySiegel_iff, isSimilitudeUnitary_iff]

/-- Block characterization of `IsSimilitudeUnitary` for `Matrix.fromBlocks A B C D`. -/
theorem isSimilitudeUnitary_fromBlocks_iff (A B C D : Matrix (Fin n) (Fin n) E) (μ : Eˣ) :
    IsSimilitudeUnitary (Matrix.fromBlocks A B C D) μ ↔
      star (μ : E) = (μ : E) ∧ Aᴴ * C = Cᴴ * A ∧ Bᴴ * D = Dᴴ * B ∧
      Aᴴ * D - Cᴴ * B = (μ : E) • (1 : Matrix (Fin n) (Fin n) E) := by
  rw [isSimilitudeUnitary_iff, siegelJ_def, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  simp only [Matrix.mul_zero, zero_add, Matrix.mul_neg, Matrix.mul_one, add_zero,
    smul_zero, smul_neg, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨hμ, h11, h12, _, h22⟩
    refine ⟨hμ, (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h11)).symm,
      (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h22)).symm,
      by have := congrArg Neg.neg h12; simpa [sub_eq_add_neg, add_comm] using this⟩
  · rintro ⟨hμ, hAC, hBD, hAD⟩
    refine ⟨hμ, by simp [hAC],
      by have := congrArg Neg.neg hAD; simpa [sub_eq_add_neg, add_comm] using this, ?_,
      by simp [hBD]⟩
    have hdag := congrArg Matrix.conjTranspose hAD
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hμ] at hdag
    simpa [sub_eq_add_neg, add_comm] using hdag

/-- Block characterization of `IsUnitarySiegel` for `Matrix.fromBlocks A B C D`. -/
theorem isUnitarySiegel_fromBlocks_iff (A B C D : Matrix (Fin n) (Fin n) E) :
    IsUnitarySiegel (Matrix.fromBlocks A B C D) ↔
      Aᴴ * C = Cᴴ * A ∧ Bᴴ * D = Dᴴ * B ∧ Aᴴ * D - Cᴴ * B = 1 := by
  rw [isUnitarySiegel_iff_isSimilitudeUnitary_one, isSimilitudeUnitary_fromBlocks_iff]; simp

/-- Explicit left-and-right inverse identity for any similitude unitary matrix. -/
theorem mul_explicit_inv_of_isSimilitudeUnitary
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E} {μ : Eˣ} (hg : IsSimilitudeUnitary g μ) :
    (-(μ⁻¹.val • (siegelJ E n * gᴴ * siegelJ E n))) * g = 1 ∧
      g * (-(μ⁻¹.val • (siegelJ E n * gᴴ * siegelJ E n))) = 1 := by
  have hg2 := (isSimilitudeUnitary_iff g μ).mp hg
  have hleft : (-(μ⁻¹.val • (siegelJ E n * gᴴ * siegelJ E n))) * g = 1 := by
    calc (-(μ⁻¹.val • (siegelJ E n * gᴴ * siegelJ E n))) * g
        = -(μ⁻¹.val • (siegelJ E n * (gᴴ * siegelJ E n * g))) := by simp [Matrix.mul_assoc]
      _ = -(μ⁻¹.val • (siegelJ E n * (μ.val • siegelJ E n))) := by rw [hg2.2]
      _ = -((μ⁻¹.val * μ.val) • (siegelJ E n * siegelJ E n)) := by rw [Matrix.mul_smul, smul_smul]
      _ = 1 := by simp [siegelJ_mul_siegelJ]
  exact ⟨hleft, mul_eq_one_comm.mp hleft⟩

/-- Every similitude unitary matrix is invertible. -/
theorem isUnit_of_isSimilitudeUnitary {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E} {μ : Eˣ}
    (hg : IsSimilitudeUnitary g μ) : IsUnit g :=
  let h := mul_explicit_inv_of_isSimilitudeUnitary hg
  ⟨⟨g, -(μ⁻¹.val • (siegelJ E n * gᴴ * siegelJ E n)), h.2, h.1⟩, rfl⟩

/-- Dual similitude identity: $g^H J g = \mu J$ implies $g J g^H = \mu J$. -/
theorem dual_of_isSimilitudeUnitary {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E} {μ : Eˣ}
    (hg : IsSimilitudeUnitary g μ) : g * siegelJ E n * gᴴ = (μ : E) • siegelJ E n := by
  have h1 := congrArg (fun M ↦ M * (μ.val • siegelJ E n))
    (mul_explicit_inv_of_isSimilitudeUnitary hg).2
  have h2 : μ.val • (μ⁻¹.val • (g * siegelJ E n * gᴴ)) = μ.val • siegelJ E n := by
    calc μ.val • (μ⁻¹.val • (g * siegelJ E n * gᴴ))
        = -(μ.val • (μ⁻¹.val • (g * siegelJ E n * gᴴ * (siegelJ E n * siegelJ E n)))) := by
            rw [siegelJ_mul_siegelJ]; simp
      _ = g * (-(μ⁻¹.val • (siegelJ E n * gᴴ * siegelJ E n))) * (μ.val • siegelJ E n) := by
            simp [Matrix.mul_assoc]
      _ = μ.val • siegelJ E n := by rw [h1, Matrix.one_mul]
  simpa [smul_smul] using h2

/-- Dual block identities for `Matrix.fromBlocks A B C D` satisfying `IsSimilitudeUnitary`. -/
theorem isSimilitudeUnitary_fromBlocks_dual {A B C D : Matrix (Fin n) (Fin n) E} {μ : Eˣ}
    (hg : IsSimilitudeUnitary (Matrix.fromBlocks A B C D) μ) :
    A * Bᴴ = B * Aᴴ ∧ C * Dᴴ = D * Cᴴ ∧
      A * Dᴴ - B * Cᴴ = (μ : E) • (1 : Matrix (Fin n) (Fin n) E) := by
  have hdual := dual_of_isSimilitudeUnitary hg
  rw [siegelJ_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] at hdual
  simp only [Matrix.mul_zero, zero_add, Matrix.mul_neg, Matrix.mul_one, add_zero,
    smul_zero, smul_neg, Matrix.fromBlocks_inj] at hdual
  rcases hdual with ⟨h11, h12, _, h22⟩
  exact ⟨(sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h11)).symm,
    (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h22)).symm,
    by have := congrArg Neg.neg h12; simpa [sub_eq_add_neg, add_comm] using this⟩

variable (E) (n) in
/-- The unitary group $\mathrm{U}(n, n)$ as a subgroup of $\mathrm{GL}_{2n}(E)$. -/
def UnitarySiegelGroup : Subgroup (GL (Fin n ⊕ Fin n) E) where
  carrier := { g | IsUnitarySiegel g.val }
  one_mem' := by simp [isUnitarySiegel_iff]
  mul_mem' := by
    intro g h hg hh; change (g.val * h.val)ᴴ * siegelJ E n * (g.val * h.val) = siegelJ E n
    have hg' : g.valᴴ * siegelJ E n * g.val = siegelJ E n := hg
    have hh' : h.valᴴ * siegelJ E n * h.val = siegelJ E n := hh
    rw [Matrix.conjTranspose_mul]
    calc h.valᴴ * g.valᴴ * siegelJ E n * (g.val * h.val)
        = h.valᴴ * (g.valᴴ * siegelJ E n * g.val) * h.val := by simp [Matrix.mul_assoc]
      _ = siegelJ E n := by rw [hg', hh']
  inv_mem' := by
    intro g hg; change (g⁻¹).valᴴ * siegelJ E n * (g⁻¹).val = siegelJ E n
    have hg' : g.valᴴ * siegelJ E n * g.val = siegelJ E n := hg
    calc (g⁻¹).valᴴ * siegelJ E n * (g⁻¹).val
        = (g⁻¹).valᴴ * (g.valᴴ * siegelJ E n * g.val) * (g⁻¹).val := by rw [hg']
      _ = ((g⁻¹).valᴴ * g.valᴴ) * siegelJ E n * (g.val * (g⁻¹).val) := by simp [Matrix.mul_assoc]
      _ = siegelJ E n := by
            rw [gl_inv_mul_conjTranspose, Units.mul_inv g, Matrix.one_mul, Matrix.mul_one]

@[simp] theorem mem_unitarySiegelGroup_iff (g : GL (Fin n ⊕ Fin n) E) :
    g ∈ UnitarySiegelGroup E n ↔ IsUnitarySiegel g.val := by unfold UnitarySiegelGroup; rfl

/-- Explicit inverse formula in `UnitarySiegelGroup E n`: $g^{-1} = -J g^H J$. -/
theorem unitarySiegelGroup_inv_val (g : UnitarySiegelGroup E n) :
    (g⁻¹).1.val = -(siegelJ E n * g.1.valᴴ * siegelJ E n) := by
  have h1 : IsSimilitudeUnitary g.1.val 1 :=
    (isUnitarySiegel_iff_isSimilitudeUnitary_one _).mp ((mem_unitarySiegelGroup_iff g.1).mp g.2)
  have hinv : g.1.val * (-(siegelJ E n * g.1.valᴴ * siegelJ E n)) = 1 := by
    simpa using (mul_explicit_inv_of_isSimilitudeUnitary h1).2
  calc (g⁻¹).1.val
      = ((g⁻¹).1.val * g.1.val) * (-(siegelJ E n * g.1.valᴴ * siegelJ E n)) := by
          rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    _ = -(siegelJ E n * g.1.valᴴ * siegelJ E n) := by
          rw [Subgroup.coe_inv, Units.inv_mul g.1, Matrix.one_mul]

end CommStarRing

/-- The unitary similitude group $\mathrm{GU}(n, n)$ over a commutative star-ring $E$. -/
@[ext]
structure SimilitudeUnitaryGroup (E : Type u) [CommRing E] [StarRing E] (n : ℕ) where
  /-- The underlying invertible $2n \times 2n$ matrix. -/
  toGL : GL (Fin n ⊕ Fin n) E
  /-- The similitude factor $\mu \in E^\times$. -/
  similitude : Eˣ
  /-- The similitude condition $\mu^* = \mu$ and $g^H J g = \mu J$. -/
  isSimilitude : IsSimilitudeUnitary toGL.val similitude

section CommStarRing
variable {E : Type u} [CommRing E] [StarRing E] {n : ℕ}

namespace SimilitudeUnitaryGroup

theorem star_similitude (g : SimilitudeUnitaryGroup E n) :
    star (g.similitude : E) = (g.similitude : E) :=
  ((isSimilitudeUnitary_iff _ _).mp g.isSimilitude).1

/-- Underlying $2n \times 2n$ matrix of an element of $\mathrm{GU}(n, n)$. -/
def toMatrix (g : SimilitudeUnitaryGroup E n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E :=
  g.toGL.val

theorem toMatrix_eq (g : SimilitudeUnitaryGroup E n) : g.toMatrix = g.toGL.val := by
  unfold toMatrix; rfl

instance : One (SimilitudeUnitaryGroup E n) where
  one := ⟨1, 1, by simp [isSimilitudeUnitary_iff]⟩

instance : Mul (SimilitudeUnitaryGroup E n) where
  mul g h :=
    ⟨g.toGL * h.toGL, g.similitude * h.similitude, by
      rw [isSimilitudeUnitary_iff]
      have hg := (isSimilitudeUnitary_iff _ _).mp g.isSimilitude
      have hh := (isSimilitudeUnitary_iff _ _).mp h.isSimilitude
      refine ⟨by simp [star_mul, hg.1, hh.1, mul_comm], ?_⟩
      change (g.toGL.val * h.toGL.val)ᴴ * siegelJ E n * (g.toGL.val * h.toGL.val) =
        (g.similitude.val * h.similitude.val) • siegelJ E n
      rw [Matrix.conjTranspose_mul]
      calc h.toGL.valᴴ * g.toGL.valᴴ * siegelJ E n * (g.toGL.val * h.toGL.val)
          = h.toGL.valᴴ * (g.toGL.valᴴ * siegelJ E n * g.toGL.val) * h.toGL.val := by
              simp [Matrix.mul_assoc]
        _ = g.similitude.val • (h.toGL.valᴴ * siegelJ E n * h.toGL.val) := by
              rw [hg.2, Matrix.mul_smul, Matrix.smul_mul]
        _ = (g.similitude.val * h.similitude.val) • siegelJ E n := by rw [hh.2, smul_smul]⟩

instance : Inv (SimilitudeUnitaryGroup E n) where
  inv g :=
    ⟨g.toGL⁻¹, g.similitude⁻¹, by
      rw [isSimilitudeUnitary_iff]
      have hg := (isSimilitudeUnitary_iff _ _).mp g.isSimilitude
      refine ⟨star_inv_unit_eq hg.1, ?_⟩
      have h1 : g.similitude.val • ((g.toGL⁻¹).valᴴ * siegelJ E n * (g.toGL⁻¹).val) =
          siegelJ E n := by
        calc g.similitude.val • ((g.toGL⁻¹).valᴴ * siegelJ E n * (g.toGL⁻¹).val)
            = (g.toGL⁻¹).valᴴ * (g.similitude.val • siegelJ E n) * (g.toGL⁻¹).val := by
                rw [Matrix.mul_smul, Matrix.smul_mul]
          _ = (g.toGL⁻¹).valᴴ * (g.toGL.valᴴ * siegelJ E n * g.toGL.val) * (g.toGL⁻¹).val := by
                rw [hg.2]
          _ = ((g.toGL⁻¹).valᴴ * g.toGL.valᴴ) * siegelJ E n * (g.toGL.val * (g.toGL⁻¹).val) := by
                simp [Matrix.mul_assoc]
          _ = siegelJ E n := by
                rw [gl_inv_mul_conjTranspose, Units.mul_inv g.toGL, Matrix.one_mul, Matrix.mul_one]
      simpa [smul_smul] using congrArg (g.similitude⁻¹.val • ·) h1⟩

@[simp] theorem one_toGL : (1 : SimilitudeUnitaryGroup E n).toGL = 1 := rfl
@[simp] theorem one_similitude : (1 : SimilitudeUnitaryGroup E n).similitude = 1 := rfl
@[simp] theorem mul_toGL (g h : SimilitudeUnitaryGroup E n) : (g * h).toGL = g.toGL * h.toGL := rfl
@[simp] theorem mul_similitude (g h : SimilitudeUnitaryGroup E n) :
    (g * h).similitude = g.similitude * h.similitude := rfl
@[simp] theorem inv_toGL (g : SimilitudeUnitaryGroup E n) : g⁻¹.toGL = g.toGL⁻¹ := rfl
@[simp] theorem inv_similitude (g : SimilitudeUnitaryGroup E n) :
    g⁻¹.similitude = g.similitude⁻¹ := rfl
@[simp] theorem one_toMatrix : (1 : SimilitudeUnitaryGroup E n).toMatrix = 1 := by
  rw [toMatrix_eq, one_toGL]; rfl
@[simp] theorem mul_toMatrix (g h : SimilitudeUnitaryGroup E n) :
    (g * h).toMatrix = g.toMatrix * h.toMatrix := by
  rw [toMatrix_eq, toMatrix_eq, toMatrix_eq, mul_toGL]; rfl

instance : Group (SimilitudeUnitaryGroup E n) where
  mul_assoc a b c := by ext1 <;> simp [mul_assoc]
  one_mul a := by ext1 <;> simp
  mul_one a := by ext1 <;> simp
  inv_mul_cancel a := by ext1 <;> simp

/-- Explicit matrix formula for the inverse in `SimilitudeUnitaryGroup E n`. -/
theorem inv_toMatrix (g : SimilitudeUnitaryGroup E n) :
    g⁻¹.toMatrix = -(g.similitude⁻¹.val • (siegelJ E n * g.toMatrixᴴ * siegelJ E n)) := by
  have hinv : g.toMatrix * (-(g.similitude⁻¹.val • (siegelJ E n * g.toMatrixᴴ * siegelJ E n))) =
      1 := by rw [toMatrix_eq]; exact (mul_explicit_inv_of_isSimilitudeUnitary g.isSimilitude).2
  have hleft : g⁻¹.toMatrix * g.toMatrix = 1 := by
    rw [toMatrix_eq, toMatrix_eq, inv_toGL]; exact Units.inv_mul g.toGL
  calc g⁻¹.toMatrix
      = (g⁻¹.toMatrix * g.toMatrix) *
          (-(g.similitude⁻¹.val • (siegelJ E n * g.toMatrixᴴ * siegelJ E n))) := by
            rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    _ = -(g.similitude⁻¹.val • (siegelJ E n * g.toMatrixᴴ * siegelJ E n)) := by
            rw [hleft, Matrix.one_mul]

/-- Explicit block formula for the inverse in `SimilitudeUnitaryGroup E n`. -/
theorem inv_toMatrix_fromBlocks (g : SimilitudeUnitaryGroup E n) :
    g⁻¹.toMatrix = g.similitude⁻¹.val •
      Matrix.fromBlocks g.toMatrix.toBlocks₂₂ᴴ (-g.toMatrix.toBlocks₁₂ᴴ)
        (-g.toMatrix.toBlocks₂₁ᴴ) g.toMatrix.toBlocks₁₁ᴴ := by
  rw [inv_toMatrix]; conv_lhs => rw [← Matrix.fromBlocks_toBlocks g.toMatrix]
  rw [siegelJ_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_smul]; simp [smul_neg]

end SimilitudeUnitaryGroup

variable (E) (n) in
/-- The group homomorphism embedding $\mathrm{GU}(n, n)$ into $\mathrm{GL}_{2n}(E)$. -/
def toGLHom : SimilitudeUnitaryGroup E n →* GL (Fin n ⊕ Fin n) E where
  toFun g := g.toGL
  map_one' := SimilitudeUnitaryGroup.one_toGL
  map_mul' := SimilitudeUnitaryGroup.mul_toGL

@[simp] theorem toGLHom_apply (g : SimilitudeUnitaryGroup E n) :
    toGLHom E n g = g.toGL := by unfold toGLHom; rfl

/-- For $n > 0$, `toGLHom E n` is injective. -/
theorem toGLHom_injective (hn : 0 < n) : Function.Injective (toGLHom E n) := by
  intro g₁ g₂ h
  have hGL : g₁.toGL = g₂.toGL := by simpa [toGLHom_apply] using h
  have hsim : (g₁.similitude : E) = (g₂.similitude : E) := by
    let i₀ : Fin n := ⟨0, hn⟩
    have h1 := congrFun (congrFun ((isSimilitudeUnitary_iff _ _).mp g₁.isSimilitude).2
      (Sum.inr i₀)) (Sum.inl i₀)
    have h2 := congrFun (congrFun ((isSimilitudeUnitary_iff _ _).mp g₂.isSimilitude).2
      (Sum.inr i₀)) (Sum.inl i₀)
    rw [hGL] at h1; simpa [siegelJ_def] using h1.symm.trans h2
  exact SimilitudeUnitaryGroup.ext hGL (Units.ext hsim)

variable (E) (n) in
/-- The similitude character $\nu : \mathrm{GU}(n, n) \to E^\times$. -/
def similitudeChar : SimilitudeUnitaryGroup E n →* Eˣ where
  toFun g := g.similitude
  map_one' := SimilitudeUnitaryGroup.one_similitude
  map_mul' := SimilitudeUnitaryGroup.mul_similitude

@[simp] theorem similitudeChar_apply (g : SimilitudeUnitaryGroup E n) :
    similitudeChar E n g = g.similitude := by unfold similitudeChar; rfl

/-- Canonical embedding $\mathrm{U}(n, n) \hookrightarrow \mathrm{GU}(n, n)$ with similitude $1$. -/
def ofUnitary : UnitarySiegelGroup E n →* SimilitudeUnitaryGroup E n where
  toFun g := ⟨g.1, 1, (isUnitarySiegel_iff_isSimilitudeUnitary_one _).mp
    ((mem_unitarySiegelGroup_iff g.1).mp g.2)⟩
  map_one' := by ext1 <;> rfl
  map_mul' _ _ := by ext1 <;> simp

@[simp] theorem ofUnitary_toGL (g : UnitarySiegelGroup E n) :
    (ofUnitary g).toGL = g.1 := by unfold ofUnitary; rfl
@[simp] theorem ofUnitary_similitude (g : UnitarySiegelGroup E n) :
    (ofUnitary g).similitude = 1 := by unfold ofUnitary; rfl

theorem ofUnitary_injective : Function.Injective (ofUnitary (E := E) (n := n)) := by
  intro g₁ g₂ h; have hGL := congrArg SimilitudeUnitaryGroup.toGL h
  simp only [ofUnitary_toGL] at hGL; exact Subtype.ext hGL

variable (E) (n) in
/-- Canonical isomorphism $\ker(\nu) \simeq \mathrm{U}(n, n)$. -/
def kerSimilitudeEquivUnitary : (similitudeChar E n).ker ≃* UnitarySiegelGroup E n where
  toFun g := ⟨g.1.toGL, by
    rw [mem_unitarySiegelGroup_iff]
    have h1 : g.1.similitude = 1 := g.2; have h2 := g.1.isSimilitude; rw [h1] at h2
    exact (isUnitarySiegel_iff_isSimilitudeUnitary_one _).mpr h2⟩
  invFun g := ⟨ofUnitary g, by simp [MonoidHom.mem_ker]⟩
  left_inv g := Subtype.ext (SimilitudeUnitaryGroup.ext (by simp)
    (show g.1.similitude = 1 from g.2).symm)
  right_inv g := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext rfl

/-! ### Section 2: Hermitian Matrices and Siegel Parabolic Decomposition $P_S = M_S \ltimes N_S$ -/

variable (E) in
/-- The involution-fixed subring $E^+ = \{ x \in E \mid x^* = x \}$. -/
def fixedSubring : Subring E where
  carrier := { x : E | star x = x }
  mul_mem' := fun {a b} ha hb ↦ by change star (a * b) = a * b; rw [star_mul, ha, hb, mul_comm]
  one_mem' := star_one E
  add_mem' := fun {a b} ha hb ↦ by change star (a + b) = a + b; rw [star_add, ha, hb]
  zero_mem' := star_zero E
  neg_mem' := fun {a} ha ↦ by change star (-a) = -a; rw [star_neg, ha]

@[simp] theorem mem_fixedSubring_iff (x : E) : x ∈ fixedSubring E ↔ star x = x := by
  unfold fixedSubring; rfl

end CommStarRing

/-- Hermitian $n \times n$ matrices over a commutative star-ring $E$. -/
@[ext]
structure HermitianMatrix (E : Type u) [CommRing E] [StarRing E] (n : ℕ) where
  /-- The underlying $n \times n$ matrix. -/
  val : Matrix (Fin n) (Fin n) E
  /-- Proof that $X^H = X$. -/
  isHermitian : val.IsHermitian

section CommStarRing
variable {E : Type u} [CommRing E] [StarRing E] {n : ℕ}

namespace HermitianMatrix

instance : Zero (HermitianMatrix E n) where zero := ⟨0, Matrix.isHermitian_zero⟩
instance : Add (HermitianMatrix E n) where
  add X Y := ⟨X.val + Y.val, X.isHermitian.add Y.isHermitian⟩
instance : Neg (HermitianMatrix E n) where neg X := ⟨-X.val, X.isHermitian.neg⟩
instance : Sub (HermitianMatrix E n) where
  sub X Y := ⟨X.val - Y.val, X.isHermitian.sub Y.isHermitian⟩

@[simp] theorem zero_val : (0 : HermitianMatrix E n).val = 0 := rfl
@[simp] theorem add_val (X Y : HermitianMatrix E n) : (X + Y).val = X.val + Y.val := rfl
@[simp] theorem neg_val (X : HermitianMatrix E n) : (-X).val = -X.val := rfl
@[simp] theorem sub_val (X Y : HermitianMatrix E n) : (X - Y).val = X.val - Y.val := rfl

instance : AddCommGroup (HermitianMatrix E n) where
  add_assoc a b c := by ext i j; simp [add_assoc]
  zero_add a := by ext i j; simp
  add_zero a := by ext i j; simp
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := by ext i j; simp
  add_comm a b := by ext i j; simp [add_comm]
  sub_eq_add_neg a b := by ext i j; simp [sub_eq_add_neg]

instance : SMul (fixedSubring E) (HermitianMatrix E n) where
  smul c X := ⟨(c : E) • X.val, by
    change ((c : E) • X.val)ᴴ = (c : E) • X.val
    rw [Matrix.conjTranspose_smul, (mem_fixedSubring_iff (c : E)).mp c.2, X.isHermitian]⟩

@[simp] theorem smul_val (c : fixedSubring E) (X : HermitianMatrix E n) :
    (c • X).val = (c : E) • X.val := rfl

instance : Module (fixedSubring E) (HermitianMatrix E n) where
  one_smul X := by ext i j; simp
  mul_smul c d X := by ext i j; simp [mul_assoc]
  smul_zero c := by ext i j; simp
  smul_add c X Y := by ext i j; simp [mul_add]
  add_smul c d X := by ext i j; simp [add_mul]
  zero_smul X := by ext i j; simp

noncomputable instance [Fintype E] : Fintype (HermitianMatrix E n) :=
  Fintype.ofInjective HermitianMatrix.val (fun _ _ h ↦ HermitianMatrix.ext h)

/-- The $E^+$-valued trace pairing $(\beta, X) \mapsto \mathrm{Tr}(\beta X)$. -/
def tracePairing (β X : HermitianMatrix E n) : fixedSubring E :=
  ⟨Matrix.trace (β.val * X.val), by
    rw [mem_fixedSubring_iff, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      X.isHermitian, β.isHermitian, Matrix.trace_mul_comm]⟩

@[simp] theorem tracePairing_val (β X : HermitianMatrix E n) :
    (tracePairing β X : E) = Matrix.trace (β.val * X.val) := by unfold tracePairing; rfl

/-- The trace pairing in the second variable as an additive homomorphism to $E^+$. -/
def tracePairingHom (β : HermitianMatrix E n) : HermitianMatrix E n →+ fixedSubring E where
  toFun X := tracePairing β X
  map_zero' := by ext; simp
  map_add' X Y := by ext; simp [Matrix.mul_add]

@[simp] theorem tracePairingHom_apply (β X : HermitianMatrix E n) :
    tracePairingHom β X = tracePairing β X := by unfold tracePairingHom; rfl
@[simp] theorem tracePairing_smul (β X : HermitianMatrix E n) (c : fixedSubring E) :
    tracePairing β (c • X) = c * tracePairing β X := by ext; simp [Matrix.trace_smul]

end HermitianMatrix

private def unipotentGL (X : Matrix (Fin n) (Fin n) E) : GL (Fin n ⊕ Fin n) E where
  val := Matrix.fromBlocks 1 X 0 1
  inv := Matrix.fromBlocks 1 (-X) 0 1
  val_inv := by rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; simp
  inv_val := by rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; simp

/-- The Siegel unipotent embedding $u : \mathrm{Herm}_n(E) \to \mathrm{U}(n, n)$. -/
def siegelUnipotent (X : HermitianMatrix E n) : UnitarySiegelGroup E n :=
  ⟨unipotentGL X.val, by
    rw [mem_unitarySiegelGroup_iff]; change IsUnitarySiegel (Matrix.fromBlocks 1 X.val 0 1)
    rw [isUnitarySiegel_fromBlocks_iff]; exact ⟨by simp, by simpa using X.isHermitian.eq, by simp⟩⟩

@[simp] theorem siegelUnipotent_val (X : HermitianMatrix E n) :
    (siegelUnipotent X).1.val = Matrix.fromBlocks 1 X.val 0 1 := by
  unfold siegelUnipotent unipotentGL; rfl

variable (E) (n) in
@[simp] theorem siegelUnipotent_zero : siegelUnipotent (0 : HermitianMatrix E n) = 1 := by
  apply Subtype.ext; apply Units.ext
  change (siegelUnipotent (0 : HermitianMatrix E n)).1.val = 1
  rw [siegelUnipotent_val]; exact Matrix.fromBlocks_one

theorem siegelUnipotent_add (X Y : HermitianMatrix E n) :
    siegelUnipotent (X + Y) = siegelUnipotent X * siegelUnipotent Y := by
  apply Subtype.ext; apply Units.ext
  change (siegelUnipotent (X + Y)).1.val = (siegelUnipotent X).1.val * (siegelUnipotent Y).1.val
  rw [siegelUnipotent_val, siegelUnipotent_val, siegelUnipotent_val, Matrix.fromBlocks_multiply]
  simp [add_comm]

theorem siegelUnipotent_neg (X : HermitianMatrix E n) :
    siegelUnipotent (-X) = (siegelUnipotent X)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [← siegelUnipotent_add, neg_add_cancel, siegelUnipotent_zero]

theorem siegelUnipotent_injective : Function.Injective (siegelUnipotent (E := E) (n := n)) := by
  intro X Y h
  have hM : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) E) X.val 0
      (1 : Matrix (Fin n) (Fin n) E) =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) E) Y.val 0
      (1 : Matrix (Fin n) (Fin n) E) := by
    simpa only [siegelUnipotent_val] using congrArg (fun g : UnitarySiegelGroup E n ↦ g.1.val) h
  exact HermitianMatrix.ext (by simpa using congrArg Matrix.toBlocks₁₂ hM)

variable (E) (n) in
/-- `siegelUnipotent` bundled as an `AddChar`. -/
def siegelUnipotentAddChar : AddChar (HermitianMatrix E n) (UnitarySiegelGroup E n) where
  toFun := siegelUnipotent; map_zero_eq_one' := siegelUnipotent_zero E n
  map_add_eq_mul' := siegelUnipotent_add

@[simp] theorem siegelUnipotentAddChar_apply (X : HermitianMatrix E n) :
    siegelUnipotentAddChar E n X = siegelUnipotent X := by unfold siegelUnipotentAddChar; rfl

/-- The Siegel unipotent embedding into $\mathrm{GU}(n, n)$. -/
def siegelUnipotentG (X : HermitianMatrix E n) : SimilitudeUnitaryGroup E n :=
  ofUnitary (siegelUnipotent X)

@[simp] theorem siegelUnipotentG_toMatrix (X : HermitianMatrix E n) :
    (siegelUnipotentG X).toMatrix = Matrix.fromBlocks 1 X.val 0 1 := by
  unfold siegelUnipotentG; rw [SimilitudeUnitaryGroup.toMatrix_eq, ofUnitary_toGL,
    siegelUnipotent_val]
@[simp] theorem siegelUnipotentG_similitude (X : HermitianMatrix E n) :
    (siegelUnipotentG X).similitude = 1 := by unfold siegelUnipotentG; exact ofUnitary_similitude _
variable (E) (n) in
@[simp] theorem siegelUnipotentG_zero : siegelUnipotentG (0 : HermitianMatrix E n) = 1 := by
  unfold siegelUnipotentG; rw [siegelUnipotent_zero, map_one]
theorem siegelUnipotentG_add (X Y : HermitianMatrix E n) :
    siegelUnipotentG (X + Y) = siegelUnipotentG X * siegelUnipotentG Y := by
  unfold siegelUnipotentG; rw [siegelUnipotent_add, map_mul]
theorem siegelUnipotentG_neg (X : HermitianMatrix E n) :
    siegelUnipotentG (-X) = (siegelUnipotentG X)⁻¹ := by
  unfold siegelUnipotentG; rw [siegelUnipotent_neg, map_inv]
theorem siegelUnipotentG_injective : Function.Injective (siegelUnipotentG (E := E) (n := n)) :=
  ofUnitary_injective.comp siegelUnipotent_injective

variable (E) (n) in
/-- The Siegel unipotent radical $N_S \le \mathrm{GU}(n, n)$. -/
def siegelUnipotentSubgroup : Subgroup (SimilitudeUnitaryGroup E n) where
  carrier := Set.range (siegelUnipotentG (E := E) (n := n))
  one_mem' := ⟨0, siegelUnipotentG_zero E n⟩
  mul_mem' := by rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩; exact ⟨X + Y, siegelUnipotentG_add X Y⟩
  inv_mem' := by rintro _ ⟨X, rfl⟩; exact ⟨-X, siegelUnipotentG_neg X⟩

@[simp] theorem mem_siegelUnipotentSubgroup_iff (g : SimilitudeUnitaryGroup E n) :
    g ∈ siegelUnipotentSubgroup E n ↔ ∃ X : HermitianMatrix E n, siegelUnipotentG X = g := by
  unfold siegelUnipotentSubgroup; rfl

private def leviGL (A : GL (Fin n) E) (μ : Eˣ) : GL (Fin n ⊕ Fin n) E where
  val := Matrix.fromBlocks A.val 0 0 (μ.val • (A⁻¹).valᴴ)
  inv := Matrix.fromBlocks (A⁻¹).val 0 0 (μ⁻¹.val • A.valᴴ)
  val_inv := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, Units.mul_inv,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul,
      gl_inv_mul_conjTranspose]
  inv_val := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, Units.inv_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul,
      gl_mul_inv_conjTranspose]

/-- Siegel Levi embedding $m(A, \mu) = \mathrm{diag}(A, \mu (A^{-1})^H) \in \mathrm{GU}(n, n)$. -/
def siegelLevi (A : GL (Fin n) E) (μ : Eˣ) (hμ : star (μ : E) = (μ : E)) :
    SimilitudeUnitaryGroup E n :=
  ⟨leviGL A μ, μ, by
    change IsSimilitudeUnitary (Matrix.fromBlocks A.val 0 0 (μ.val • (A⁻¹).valᴴ)) μ
    rw [isSimilitudeUnitary_fromBlocks_iff]
    refine ⟨hμ, by simp, by simp, ?_⟩
    simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, sub_zero, Matrix.mul_smul,
      gl_mul_inv_conjTranspose]⟩

@[simp] theorem siegelLevi_toMatrix (A : GL (Fin n) E) (μ : Eˣ) (hμ : star (μ : E) = (μ : E)) :
    (siegelLevi A μ hμ).toMatrix = Matrix.fromBlocks A.val 0 0 (μ.val • (A⁻¹).valᴴ) := by
  unfold siegelLevi leviGL SimilitudeUnitaryGroup.toMatrix; rfl

@[simp] theorem siegelLevi_similitude (A : GL (Fin n) E) (μ : Eˣ) (hμ : star (μ : E) = (μ : E)) :
    (siegelLevi A μ hμ).similitude = μ := by unfold siegelLevi; rfl
variable (E) (n) in
@[simp] theorem siegelLevi_one : siegelLevi (1 : GL (Fin n) E) 1 (star_one E) = 1 := by
  ext1
  · apply Units.ext; change (siegelLevi (1 : GL (Fin n) E) 1 (star_one E)).toMatrix = 1
    rw [siegelLevi_toMatrix]; simp
  · exact siegelLevi_similitude _ _ _

theorem siegelLevi_mul (A₁ A₂ : GL (Fin n) E) (μ₁ μ₂ : Eˣ)
    (h₁ : star (μ₁ : E) = (μ₁ : E)) (h₂ : star (μ₂ : E) = (μ₂ : E)) :
    siegelLevi A₁ μ₁ h₁ * siegelLevi A₂ μ₂ h₂ =
      siegelLevi (A₁ * A₂) (μ₁ * μ₂) (by simp [star_mul, h₁, h₂, mul_comm]) := by
  ext1
  · apply Units.ext
    change (siegelLevi A₁ μ₁ h₁ * siegelLevi A₂ μ₂ h₂).toMatrix =
      (siegelLevi (A₁ * A₂) (μ₁ * μ₂) _).toMatrix
    rw [SimilitudeUnitaryGroup.mul_toMatrix, siegelLevi_toMatrix, siegelLevi_toMatrix,
      siegelLevi_toMatrix, Matrix.fromBlocks_multiply]
    have hinv : ((A₁ * A₂)⁻¹).valᴴ = (A₁⁻¹).valᴴ * (A₂⁻¹).valᴴ := by
      rw [mul_inv_rev, Units.val_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.val_mul, hinv, mul_comm μ₂.val μ₁.val]
  · simp

theorem siegelLevi_inv (A : GL (Fin n) E) (μ : Eˣ) (hμ : star (μ : E) = (μ : E)) :
    (siegelLevi A μ hμ)⁻¹ = siegelLevi A⁻¹ μ⁻¹ (star_inv_unit_eq hμ) := by
  apply inv_eq_of_mul_eq_one_right; rw [siegelLevi_mul]
  have h1 : A * A⁻¹ = 1 := mul_inv_cancel A; have h2 : μ * μ⁻¹ = 1 := mul_inv_cancel μ
  ext1
  · apply Units.ext; change (siegelLevi (A * A⁻¹) (μ * μ⁻¹) _).toMatrix = 1
    rw [siegelLevi_toMatrix]; simp [h1, h2]
  · simp [h2]

variable (E) (n) in
/-- The Siegel Levi subgroup $M_S \le \mathrm{GU}(n, n)$. -/
def siegelLeviSubgroup : Subgroup (SimilitudeUnitaryGroup E n) where
  carrier := { g | ∃ (A : GL (Fin n) E) (μ : Eˣ) (hμ : star (μ : E) = (μ : E)),
    siegelLevi A μ hμ = g }
  one_mem' := ⟨1, 1, star_one E, siegelLevi_one E n⟩
  mul_mem' := by
    rintro _ _ ⟨A₁, μ₁, h₁, rfl⟩ ⟨A₂, μ₂, h₂, rfl⟩
    exact ⟨A₁ * A₂, μ₁ * μ₂, by simp [star_mul, h₁, h₂, mul_comm], (siegelLevi_mul ..).symm⟩
  inv_mem' := by
    rintro _ ⟨A, μ, hμ, rfl⟩
    exact ⟨A⁻¹, μ⁻¹, star_inv_unit_eq hμ, (siegelLevi_inv ..).symm⟩

@[simp] theorem mem_siegelLeviSubgroup_iff (g : SimilitudeUnitaryGroup E n) :
    g ∈ siegelLeviSubgroup E n ↔
      ∃ (A : GL (Fin n) E) (μ : Eˣ) (hμ : star (μ : E) = (μ : E)), siegelLevi A μ hμ = g := by
  unfold siegelLeviSubgroup; rfl

/-- Adjoint action of a Levi element on $\mathrm{Herm}_n(E)$: $X \mapsto \mu^{-1} A X A^H$. -/
def leviAction (A : GL (Fin n) E) (μ : Eˣ) (hμ : star (μ : E) = (μ : E))
    (X : HermitianMatrix E n) : HermitianMatrix E n :=
  ⟨μ⁻¹.val • (A.val * X.val * A.valᴴ), by
    change (μ⁻¹.val • (A.val * X.val * A.valᴴ))ᴴ = μ⁻¹.val • (A.val * X.val * A.valᴴ)
    rw [Matrix.conjTranspose_smul, star_inv_unit_eq hμ, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, X.isHermitian,
      Matrix.mul_assoc]⟩

@[simp] theorem leviAction_val (A : GL (Fin n) E) (μ : Eˣ) (hμ : star (μ : E) = (μ : E))
    (X : HermitianMatrix E n) :
    (leviAction A μ hμ X).val = μ⁻¹.val • (A.val * X.val * A.valᴴ) := by unfold leviAction; rfl

/-- Conjugation action $m(A, \mu) u(X) m(A, \mu)^{-1} = u(\mu^{-1} A X A^H)$. -/
theorem siegelLevi_conj_siegelUnipotent (A : GL (Fin n) E) (μ : Eˣ)
    (hμ : star (μ : E) = (μ : E)) (X : HermitianMatrix E n) :
    siegelLevi A μ hμ * siegelUnipotentG X * (siegelLevi A μ hμ)⁻¹ =
      siegelUnipotentG (leviAction A μ hμ X) := by
  rw [siegelLevi_inv]; ext1
  · apply Units.ext
    change (siegelLevi A μ hμ * siegelUnipotentG X *
      siegelLevi A⁻¹ μ⁻¹ (star_inv_unit_eq hμ)).toMatrix =
      (siegelUnipotentG (leviAction A μ hμ X)).toMatrix
    rw [SimilitudeUnitaryGroup.mul_toMatrix, SimilitudeUnitaryGroup.mul_toMatrix,
      siegelLevi_toMatrix, siegelUnipotentG_toMatrix, siegelLevi_toMatrix,
      siegelUnipotentG_toMatrix, leviAction_val, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [inv_inv, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Units.mul_inv, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.inv_mul, one_smul,
      gl_inv_mul_conjTranspose, Matrix.mul_assoc]
  · simp

variable (E) (n) in
/-- The Siegel parabolic subgroup $P_S \le \mathrm{GU}(n, n)$ defined by $C = 0$. -/
def siegelParabolic : Subgroup (SimilitudeUnitaryGroup E n) where
  carrier := { g | g.toMatrix.toBlocks₂₁ = 0 }
  one_mem' := by
    change (1 : SimilitudeUnitaryGroup E n).toMatrix.toBlocks₂₁ = 0
    rw [SimilitudeUnitaryGroup.one_toMatrix]; exact one_toBlocks₂₁
  mul_mem' := by
    intro g h hg hh; change (g * h).toMatrix.toBlocks₂₁ = 0
    have hg' : g.toMatrix.toBlocks₂₁ = 0 := hg; have hh' : h.toMatrix.toBlocks₂₁ = 0 := hh
    rw [SimilitudeUnitaryGroup.mul_toMatrix, ← Matrix.fromBlocks_toBlocks g.toMatrix,
      ← Matrix.fromBlocks_toBlocks h.toMatrix, Matrix.fromBlocks_multiply]; simp [hg', hh']
  inv_mem' := by
    intro g hg; change g⁻¹.toMatrix.toBlocks₂₁ = 0; have hg' : g.toMatrix.toBlocks₂₁ = 0 := hg
    rw [SimilitudeUnitaryGroup.inv_toMatrix_fromBlocks, Matrix.fromBlocks_smul]; simp [hg']

@[simp] theorem mem_siegelParabolic_iff (g : SimilitudeUnitaryGroup E n) :
    g ∈ siegelParabolic E n ↔ g.toMatrix.toBlocks₂₁ = 0 := by unfold siegelParabolic; rfl
theorem siegelLevi_mem_siegelParabolic (A : GL (Fin n) E) (μ : Eˣ)
    (hμ : star (μ : E) = (μ : E)) : siegelLevi A μ hμ ∈ siegelParabolic E n := by
  rw [mem_siegelParabolic_iff, siegelLevi_toMatrix]; simp
theorem siegelUnipotentG_mem_siegelParabolic (X : HermitianMatrix E n) :
    siegelUnipotentG X ∈ siegelParabolic E n := by
  rw [mem_siegelParabolic_iff, siegelUnipotentG_toMatrix]; simp
variable (E) (n) in
theorem siegelLevi_le_siegelParabolic : siegelLeviSubgroup E n ≤ siegelParabolic E n := by
  rintro g hg; rcases (mem_siegelLeviSubgroup_iff g).mp hg with ⟨A, μ, hμ, rfl⟩
  exact siegelLevi_mem_siegelParabolic A μ hμ
variable (E) (n) in
theorem siegelUnipotent_le_siegelParabolic :
    siegelUnipotentSubgroup E n ≤ siegelParabolic E n := by
  rintro g hg; rcases (mem_siegelUnipotentSubgroup_iff g).mp hg with ⟨X, rfl⟩
  exact siegelUnipotentG_mem_siegelParabolic X

/-- Every $p \in P_S$ factors as $p = m(A, \mu) u(A^{-1} B)$ with $A^{-1} B$ Hermitian. -/
theorem siegelParabolic_mul_decomp (p : siegelParabolic E n) :
    ∃ (A : GL (Fin n) E) (X : HermitianMatrix E n),
      (p : SimilitudeUnitaryGroup E n) =
        siegelLevi A p.1.similitude p.1.star_similitude * siegelUnipotentG X := by
  set M := p.1.toMatrix; set A₀ := M.toBlocks₁₁; set B₀ := M.toBlocks₁₂; set D₀ := M.toBlocks₂₂
  have hC : M.toBlocks₂₁ = 0 := (mem_siegelParabolic_iff p.1).mp p.2
  have hM : M = Matrix.fromBlocks A₀ B₀ 0 D₀ := by
    rw [← hC]; exact (Matrix.fromBlocks_toBlocks M).symm
  have hsim : IsSimilitudeUnitary (Matrix.fromBlocks A₀ B₀ 0 D₀) p.1.similitude := by
    rw [← hM]; change IsSimilitudeUnitary p.1.toMatrix p.1.similitude
    rw [SimilitudeUnitaryGroup.toMatrix_eq]; exact p.1.isSimilitude
  have hdual := isSimilitudeUnitary_fromBlocks_dual hsim
  have hAD_dual : A₀ * D₀ᴴ = p.1.similitude.val • 1 := by simpa using hdual.2.2
  set μinv : E := p.1.similitude⁻¹.val
  have hAinv_right : A₀ * (μinv • D₀ᴴ) = 1 := by
    rw [Matrix.mul_smul, hAD_dual, smul_smul, Units.inv_mul, one_smul]
  have hAinv_left : (μinv • D₀ᴴ) * A₀ = 1 := mul_eq_one_comm.mp hAinv_right
  let A : GL (Fin n) E := ⟨A₀, μinv • D₀ᴴ, hAinv_right, hAinv_left⟩
  have hD_eq : D₀ = p.1.similitude.val • (A⁻¹).valᴴ := by
    change D₀ = p.1.similitude.val • (μinv • D₀ᴴ)ᴴ
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
      star_inv_unit_eq p.1.star_similitude, smul_smul, Units.mul_inv, one_smul]
  have hX_herm : ((A⁻¹).val * B₀).IsHermitian := by
    change ((A⁻¹).val * B₀)ᴴ = (A⁻¹).val * B₀; have hA_inv : (A⁻¹).val * A₀ = 1 := A.inv_val
    calc ((A⁻¹).val * B₀)ᴴ = ((A⁻¹).val * A₀) * B₀ᴴ * (A⁻¹).valᴴ := by
            rw [hA_inv, Matrix.one_mul, Matrix.conjTranspose_mul]
      _ = (A⁻¹).val * (B₀ * A₀ᴴ) * (A⁻¹).valᴴ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A₀, hdual.1]
            simp [Matrix.mul_assoc]
      _ = (A⁻¹).val * B₀ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hA_inv,
              Matrix.conjTranspose_one, Matrix.mul_one]
  let X : HermitianMatrix E n := ⟨(A⁻¹).val * B₀, hX_herm⟩
  refine ⟨A, X, ?_⟩; ext1
  · apply Units.ext
    change M = (siegelLevi A p.1.similitude p.1.star_similitude * siegelUnipotentG X).toMatrix
    rw [SimilitudeUnitaryGroup.mul_toMatrix, siegelLevi_toMatrix, siegelUnipotentG_toMatrix,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hAX : A.val * X.val = B₀ := by
      change A₀ * ((μinv • D₀ᴴ) * B₀) = B₀; rw [← Matrix.mul_assoc, hAinv_right, Matrix.one_mul]
    rw [hAX, ← hD_eq]; exact hM
  · simp

/-- Uniqueness of the Levi-unipotent factorization in $P_S = M_S \ltimes N_S$. -/
theorem siegelParabolic_decomp_unique {A₁ A₂ : GL (Fin n) E} {μ₁ μ₂ : Eˣ}
    {h₁ : star (μ₁ : E) = (μ₁ : E)} {h₂ : star (μ₂ : E) = (μ₂ : E)}
    {X₁ X₂ : HermitianMatrix E n}
    (heq : siegelLevi A₁ μ₁ h₁ * siegelUnipotentG X₁ =
      siegelLevi A₂ μ₂ h₂ * siegelUnipotentG X₂) : A₁ = A₂ ∧ μ₁ = μ₂ ∧ X₁ = X₂ := by
  have hμ : μ₁ = μ₂ := by simpa using congrArg SimilitudeUnitaryGroup.similitude heq
  have hM := congrArg SimilitudeUnitaryGroup.toMatrix heq
  rw [SimilitudeUnitaryGroup.mul_toMatrix, SimilitudeUnitaryGroup.mul_toMatrix,
    siegelLevi_toMatrix, siegelUnipotentG_toMatrix, siegelLevi_toMatrix,
    siegelUnipotentG_toMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hM
  have hA : A₁ = A₂ := Units.ext (by simpa using congrArg Matrix.toBlocks₁₁ hM)
  subst hA; subst hμ
  have h12 : A₁.val * X₁.val = A₁.val * X₂.val := by simpa using congrArg Matrix.toBlocks₁₂ hM
  refine ⟨rfl, rfl, HermitianMatrix.ext ?_⟩
  have hmul := congrArg ((A₁⁻¹).val * ·) h12
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul A₁,
    Matrix.one_mul, Matrix.one_mul] at hmul
  exact hmul

variable (E) (n) in
/-- The Siegel Levi and unipotent radical intersect trivially: $M_S \cap N_S = \{1\}$. -/
theorem siegelLevi_inf_siegelUnipotent :
    siegelLeviSubgroup E n ⊓ siegelUnipotentSubgroup E n = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨hgL, hgU⟩
  rcases (mem_siegelLeviSubgroup_iff g).mp hgL with ⟨A, μ, hμ, rfl⟩
  rcases (mem_siegelUnipotentSubgroup_iff _).mp hgU with ⟨X, hX⟩
  have heq : siegelLevi A μ hμ * siegelUnipotentG 0 =
      siegelLevi 1 1 (star_one E) * siegelUnipotentG X := by simp [hX]
  rcases siegelParabolic_decomp_unique heq with ⟨rfl, rfl, _⟩; simp

/-- The unipotent radical $N_S$ is normal inside the Siegel parabolic $P_S$. -/
theorem siegelUnipotent_conj_mem_of_mem_siegelParabolic {p : SimilitudeUnitaryGroup E n}
    (hp : p ∈ siegelParabolic E n) (X : HermitianMatrix E n) :
    p * siegelUnipotentG X * p⁻¹ ∈ siegelUnipotentSubgroup E n := by
  rcases siegelParabolic_mul_decomp ⟨p, hp⟩ with ⟨A, Y, hp_eq⟩
  change p = siegelLevi A p.similitude p.star_similitude * siegelUnipotentG Y at hp_eq
  rw [hp_eq]
  have hcomm : siegelUnipotentG Y * siegelUnipotentG X * (siegelUnipotentG Y)⁻¹ =
      siegelUnipotentG X := by
    rw [← siegelUnipotentG_add, ← siegelUnipotentG_neg, ← siegelUnipotentG_add]; congr 1; abel
  have heq : siegelLevi A p.similitude p.star_similitude * siegelUnipotentG Y *
      siegelUnipotentG X * (siegelLevi A p.similitude p.star_similitude * siegelUnipotentG Y)⁻¹ =
      siegelUnipotentG (leviAction A p.similitude p.star_similitude X) := by
    calc _ = siegelLevi A p.similitude p.star_similitude *
              (siegelUnipotentG Y * siegelUnipotentG X * (siegelUnipotentG Y)⁻¹) *
              (siegelLevi A p.similitude p.star_similitude)⁻¹ := by group
      _ = _ := by rw [hcomm, siegelLevi_conj_siegelUnipotent]
  rw [heq]; exact (mem_siegelUnipotentSubgroup_iff _).mpr ⟨_, rfl⟩

/-! ### Section 3: Long Weyl Element $w_n$ and Open Bruhat Cell $P_S w_n N_S$ -/

variable (E) (n) in
/-- The long Weyl element $w_n = J \in \mathrm{U}(n, n)$. -/
def siegelWeylU : UnitarySiegelGroup E n :=
  ⟨⟨siegelJ E n, -siegelJ E n, by simp, by simp⟩, by
    rw [mem_unitarySiegelGroup_iff, isUnitarySiegel_iff]
    change (siegelJ E n)ᴴ * siegelJ E n * siegelJ E n = siegelJ E n
    rw [siegelJ_conjTranspose, Matrix.neg_mul, siegelJ_mul_siegelJ]; simp⟩
variable (E) (n) in
/-- The long Weyl element $w_n \in \mathrm{GU}(n, n)$. -/
def siegelWeyl : SimilitudeUnitaryGroup E n := ofUnitary (siegelWeylU E n)
variable (E) (n) in
@[simp] theorem siegelWeyl_toMatrix : (siegelWeyl E n).toMatrix = siegelJ E n := by
  unfold siegelWeyl siegelWeylU; rw [SimilitudeUnitaryGroup.toMatrix_eq, ofUnitary_toGL]
variable (E) (n) in
@[simp] theorem siegelWeyl_similitude : (siegelWeyl E n).similitude = 1 := by
  unfold siegelWeyl; exact ofUnitary_similitude _
variable (E) (n) in
/-- The open Bruhat cell $P_S w_n N_S \subseteq \mathrm{GU}(n, n)$. -/
def OpenBruhatCell : Set (SimilitudeUnitaryGroup E n) :=
  { g | ∃ p ∈ siegelParabolic E n, ∃ Y : HermitianMatrix E n,
    g = p * siegelWeyl E n * siegelUnipotentG Y }

/-- Explicit open-cell factorization: if $\det(g_{21}) \in E^\times$, then
$g = m(\mu (C^{-1})^H, \mu) \cdot u(\mu^{-1} C^H A) \cdot w_n \cdot u(C^{-1} D)$. -/
theorem openBruhatCell_factorization (g : SimilitudeUnitaryGroup E n)
    (hC : IsUnit g.toMatrix.toBlocks₂₁.det) :
    ∃ (Cgl : GL (Fin n) E) (X_L Y : HermitianMatrix E n),
      Cgl.val = g.toMatrix.toBlocks₂₁ ∧
      X_L.val = g.similitude⁻¹.val • (g.toMatrix.toBlocks₂₁ᴴ * g.toMatrix.toBlocks₁₁) ∧
      Y.val = (Cgl⁻¹).val * g.toMatrix.toBlocks₂₂ ∧
      ∃ (AL : GL (Fin n) E), AL.val = g.similitude.val • (Cgl⁻¹).valᴴ ∧
        g = siegelLevi AL g.similitude g.star_similitude *
          siegelUnipotentG X_L * siegelWeyl E n * siegelUnipotentG Y := by
  set M := g.toMatrix
  set A := M.toBlocks₁₁; set B := M.toBlocks₁₂; set C := M.toBlocks₂₁; set D := M.toBlocks₂₂
  have hM : M = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks M).symm
  have hsim : IsSimilitudeUnitary (Matrix.fromBlocks A B C D) g.similitude := by
    rw [← hM]; change IsSimilitudeUnitary g.toMatrix g.similitude
    rw [SimilitudeUnitaryGroup.toMatrix_eq]; exact g.isSimilitude
  have hblocks := (isSimilitudeUnitary_fromBlocks_iff A B C D g.similitude).mp hsim
  have hdual := isSimilitudeUnitary_fromBlocks_dual hsim
  have hCunit : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr hC
  let Cgl : GL (Fin n) E := hCunit.unit
  have hCgl : Cgl.val = C := hCunit.unit_spec
  have hC_mul_inv : C * (Cgl⁻¹).val = 1 := by rw [← hCgl]; exact Cgl.val_inv
  have hC_inv_mul : (Cgl⁻¹).val * C = 1 := by rw [← hCgl]; exact Cgl.inv_val
  have hCH_mul_inv : (Cgl⁻¹).valᴴ * Cᴴ = 1 := by rw [← hCgl]; exact gl_inv_mul_conjTranspose Cgl
  have hCH_inv_mul : Cᴴ * (Cgl⁻¹).valᴴ = 1 := by rw [← hCgl]; exact gl_mul_inv_conjTranspose Cgl
  set μ : E := g.similitude.val; set μinv : E := g.similitude⁻¹.val
  let AL : GL (Fin n) E := ⟨μ • (Cgl⁻¹).valᴴ, μinv • Cᴴ,
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, hCH_mul_inv],
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul, hCH_inv_mul]⟩
  have hXL_herm : (μinv • (Cᴴ * A)).IsHermitian := by
    change (μinv • (Cᴴ * A))ᴴ = μinv • (Cᴴ * A)
    rw [Matrix.conjTranspose_smul, star_inv_unit_eq g.star_similitude,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hblocks.2.1]
  have hY_herm : ((Cgl⁻¹).val * D).IsHermitian := by
    change ((Cgl⁻¹).val * D)ᴴ = (Cgl⁻¹).val * D
    calc ((Cgl⁻¹).val * D)ᴴ = ((Cgl⁻¹).val * C) * Dᴴ * (Cgl⁻¹).valᴴ := by
            rw [hC_inv_mul, Matrix.one_mul, Matrix.conjTranspose_mul]
      _ = (Cgl⁻¹).val * (D * Cᴴ) * (Cgl⁻¹).valᴴ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc C,
              hdual.2.1]; simp [Matrix.mul_assoc]
      _ = (Cgl⁻¹).val * D := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hCH_inv_mul, Matrix.mul_one]
  let X_L : HermitianMatrix E n := ⟨μinv • (Cᴴ * A), hXL_herm⟩
  let Y : HermitianMatrix E n := ⟨(Cgl⁻¹).val * D, hY_herm⟩
  refine ⟨Cgl, X_L, Y, hCgl, rfl, rfl, AL, rfl, ?_⟩
  ext1
  · apply Units.ext
    have hAL_XL : AL.val * X_L.val = A := by
      change (μ • (Cgl⁻¹).valᴴ) * (μinv • (Cᴴ * A)) = A
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul,
        ← Matrix.mul_assoc, hCH_mul_inv, Matrix.one_mul]
    have hD22 : g.similitude.val • (AL⁻¹).valᴴ = C := by
      change μ • (μinv • Cᴴ)ᴴ = C
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
        star_inv_unit_eq g.star_similitude, smul_smul, Units.mul_inv, one_smul]
    have hCY : C * Y.val = D := by
      change C * ((Cgl⁻¹).val * D) = D; rw [← Matrix.mul_assoc, hC_mul_inv, Matrix.one_mul]
    have hCH_eq : Cᴴ * (A * Y.val - AL.val) = Cᴴ * B := by
      calc Cᴴ * (A * Y.val - AL.val)
          = (Cᴴ * A) * ((Cgl⁻¹).val * D) - Cᴴ * (μ • (Cgl⁻¹).valᴴ) := by
              rw [Matrix.mul_sub, Matrix.mul_assoc]
        _ = (Aᴴ * C) * ((Cgl⁻¹).val * D) - μ • (Cᴴ * (Cgl⁻¹).valᴴ) := by
              rw [hblocks.2.1, Matrix.mul_smul]
        _ = Aᴴ * D - μ • 1 := by
              rw [hCH_inv_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Aᴴ, hC_mul_inv, Matrix.mul_one]
        _ = Cᴴ * B := by rw [← hblocks.2.2.2]; abel
    have hB_eq : A * Y.val - AL.val = B := by
      calc A * Y.val - AL.val = (Cgl⁻¹).valᴴ * (Cᴴ * (A * Y.val - AL.val)) := by
              rw [← Matrix.mul_assoc ((Cgl⁻¹).valᴴ), hCH_mul_inv, Matrix.one_mul]
        _ = (Cgl⁻¹).valᴴ * (Cᴴ * B) := by rw [hCH_eq]
        _ = B := by rw [← Matrix.mul_assoc ((Cgl⁻¹).valᴴ), hCH_mul_inv, Matrix.one_mul]
    change M = (siegelLevi AL g.similitude g.star_similitude *
      siegelUnipotentG X_L * siegelWeyl E n * siegelUnipotentG Y).toMatrix
    rw [SimilitudeUnitaryGroup.mul_toMatrix, SimilitudeUnitaryGroup.mul_toMatrix,
      SimilitudeUnitaryGroup.mul_toMatrix, siegelLevi_toMatrix, siegelUnipotentG_toMatrix,
      siegelWeyl_toMatrix, siegelJ_def, siegelUnipotentG_toMatrix,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, neg_zero, hAL_XL, hD22, hCY]
    rw [hM]; congr 1; simpa [sub_eq_add_neg] using hB_eq.symm
  · simp

/-- Open Bruhat cell characterization: $g \in P_S w_n N_S \iff \det(g_{21}) \in E^\times$. -/
theorem mem_openBruhatCell_iff (g : SimilitudeUnitaryGroup E n) :
    g ∈ OpenBruhatCell E n ↔ IsUnit g.toMatrix.toBlocks₂₁.det := by
  constructor
  · rintro ⟨p, hp, Y, rfl⟩
    rcases siegelParabolic_mul_decomp ⟨p, hp⟩ with ⟨A, X, hp_eq⟩
    change p = siegelLevi A p.similitude p.star_similitude * siegelUnipotentG X at hp_eq
    have hC_eq : (p * siegelWeyl E n * siegelUnipotentG Y).toMatrix.toBlocks₂₁ =
        p.similitude.val • (A⁻¹).valᴴ := by
      rw [hp_eq, SimilitudeUnitaryGroup.mul_toMatrix, SimilitudeUnitaryGroup.mul_toMatrix,
        SimilitudeUnitaryGroup.mul_toMatrix, siegelLevi_toMatrix, siegelUnipotentG_toMatrix,
        siegelWeyl_toMatrix, siegelJ_def, siegelUnipotentG_toMatrix,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
    rw [hC_eq, ← Matrix.isUnit_iff_isUnit_det]
    refine ⟨⟨p.similitude.val • (A⁻¹).valᴴ, p.similitude⁻¹.val • A.valᴴ, ?_, ?_⟩, rfl⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul,
        gl_inv_mul_conjTranspose]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul,
        gl_mul_inv_conjTranspose]
  · intro hC
    rcases openBruhatCell_factorization g hC with ⟨_, X_L, Y, _, _, _, AL, _, hfac⟩
    exact ⟨siegelLevi AL g.similitude g.star_similitude * siegelUnipotentG X_L,
      Subgroup.mul_mem _ (siegelLevi_mem_siegelParabolic _ _ _)
        (siegelUnipotentG_mem_siegelParabolic _), Y, hfac⟩

/-- Uniqueness of the open Bruhat cell decomposition $g = p w_n u(Y)$. -/
theorem openBruhatCell_factorization_unique {p₁ p₂ : SimilitudeUnitaryGroup E n}
    (hp₁ : p₁ ∈ siegelParabolic E n) (hp₂ : p₂ ∈ siegelParabolic E n)
    {Y₁ Y₂ : HermitianMatrix E n}
    (heq : p₁ * siegelWeyl E n * siegelUnipotentG Y₁ =
      p₂ * siegelWeyl E n * siegelUnipotentG Y₂) : p₁ = p₂ ∧ Y₁ = Y₂ := by
  have hD_block : ∀ (p : SimilitudeUnitaryGroup E n) (_ : p ∈ siegelParabolic E n)
      (Y : HermitianMatrix E n),
      (p * siegelWeyl E n * siegelUnipotentG Y).toMatrix.toBlocks₂₁ = p.toMatrix.toBlocks₂₂ ∧
      (p * siegelWeyl E n * siegelUnipotentG Y).toMatrix.toBlocks₂₂ =
        p.toMatrix.toBlocks₂₂ * Y.val := by
    intro p hp Y
    have hM : p.toMatrix = Matrix.fromBlocks p.toMatrix.toBlocks₁₁ p.toMatrix.toBlocks₁₂
        0 p.toMatrix.toBlocks₂₂ := by
      rw [← (mem_siegelParabolic_iff p).mp hp]; exact (Matrix.fromBlocks_toBlocks p.toMatrix).symm
    have hprod : (p * siegelWeyl E n * siegelUnipotentG Y).toMatrix =
        Matrix.fromBlocks p.toMatrix.toBlocks₁₁ p.toMatrix.toBlocks₁₂ 0 p.toMatrix.toBlocks₂₂ *
        Matrix.fromBlocks 0 (-1) 1 0 * Matrix.fromBlocks 1 Y.val 0 1 := by
      rw [SimilitudeUnitaryGroup.mul_toMatrix, SimilitudeUnitaryGroup.mul_toMatrix,
        siegelWeyl_toMatrix, siegelJ_def, siegelUnipotentG_toMatrix, ← hM]
    rw [hprod, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  have h21 := congrArg (fun g : SimilitudeUnitaryGroup E n ↦ g.toMatrix.toBlocks₂₁) heq
  have h22 := congrArg (fun g : SimilitudeUnitaryGroup E n ↦ g.toMatrix.toBlocks₂₂) heq
  rw [(hD_block p₁ hp₁ Y₁).1, (hD_block p₂ hp₂ Y₂).1] at h21
  rw [(hD_block p₁ hp₁ Y₁).2, (hD_block p₂ hp₂ Y₂).2, h21] at h22
  have hD_unit : IsUnit p₂.toMatrix.toBlocks₂₂ := by
    have hdet := (mem_openBruhatCell_iff _).mp ⟨p₂, hp₂, Y₂, rfl⟩
    rw [(hD_block p₂ hp₂ Y₂).1] at hdet; exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  rcases hD_unit with ⟨Dgl, hDgl⟩
  have hY : Y₁ = Y₂ := by
    apply HermitianMatrix.ext; rw [← hDgl] at h22
    have hmul := congrArg ((Dgl⁻¹).val * ·) h22
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul Dgl,
      Matrix.one_mul, Matrix.one_mul] at hmul
    exact hmul
  subst hY; exact ⟨mul_right_cancel (mul_right_cancel heq), rfl⟩

variable (E) (n) in
/-- Explicit bijection $P_S \times \mathrm{Herm}_n(E) \simeq P_S w_n N_S$. -/
noncomputable def openBruhatCellEquiv :
    siegelParabolic E n × HermitianMatrix E n ≃ OpenBruhatCell E n :=
  Equiv.ofBijective
    (fun ⟨p, Y⟩ ↦ ⟨p.1 * siegelWeyl E n * siegelUnipotentG Y, ⟨p.1, p.2, Y, rfl⟩⟩)
    ⟨by rintro ⟨⟨p₁, hp₁⟩, Y₁⟩ ⟨⟨p₂, hp₂⟩, Y₂⟩ h
        rcases openBruhatCell_factorization_unique hp₁ hp₂ (congrArg Subtype.val h) with ⟨rfl, rfl⟩
        rfl,
     by rintro ⟨g, ⟨p, hp, Y, rfl⟩⟩; exact ⟨⟨⟨p, hp⟩, Y⟩, rfl⟩⟩

@[simp] theorem openBruhatCellEquiv_apply (p : siegelParabolic E n) (Y : HermitianMatrix E n) :
    ((openBruhatCellEquiv E n (p, Y)) : SimilitudeUnitaryGroup E n) =
      p.1 * siegelWeyl E n * siegelUnipotentG Y := by unfold openBruhatCellEquiv; rfl

/-- Coset parametrization $P_S \backslash (P_S w_n N_S) \simeq \mathrm{Herm}_n(E)$. -/
theorem openBruhatCell_same_left_coset_iff (p₁ p₂ : siegelParabolic E n)
    (Y₁ Y₂ : HermitianMatrix E n) :
    (∃ q ∈ siegelParabolic E n,
      q * (p₁.1 * siegelWeyl E n * siegelUnipotentG Y₁) =
        p₂.1 * siegelWeyl E n * siegelUnipotentG Y₂) ↔ Y₁ = Y₂ := by
  constructor
  · rintro ⟨q, hq, heq⟩
    exact (openBruhatCell_factorization_unique (Subgroup.mul_mem _ hq p₁.2) p₂.2
      (by simpa [mul_assoc] using heq)).2
  · rintro rfl
    exact ⟨p₂.1 * p₁.1⁻¹, Subgroup.mul_mem _ p₂.2 (Subgroup.inv_mem _ p₁.2), by group⟩

/-! ### Section 4: Boundary Bruhat Cell Stabilizer and Character Vanishing -/

/-- The unipotent stabilizer $N_g = \{ X \in \mathrm{Herm}_n(E) \mid g u(X) g^{-1} \in P_S \}$. -/
def unipotentStabilizer (g : SimilitudeUnitaryGroup E n) : AddSubgroup (HermitianMatrix E n) where
  carrier := { X | g * siegelUnipotentG X * g⁻¹ ∈ siegelParabolic E n }
  zero_mem' := by change g * siegelUnipotentG 0 * g⁻¹ ∈ siegelParabolic E n; simp
  add_mem' := by
    intro X Y hX hY; change g * siegelUnipotentG (X + Y) * g⁻¹ ∈ siegelParabolic E n
    rw [siegelUnipotentG_add]
    have hmul : g * (siegelUnipotentG X * siegelUnipotentG Y) * g⁻¹ =
        (g * siegelUnipotentG X * g⁻¹) * (g * siegelUnipotentG Y * g⁻¹) := by group
    rw [hmul]; exact Subgroup.mul_mem _ hX hY
  neg_mem' := by
    intro X hX; change g * siegelUnipotentG (-X) * g⁻¹ ∈ siegelParabolic E n
    rw [siegelUnipotentG_neg]
    have hinv : g * (siegelUnipotentG X)⁻¹ * g⁻¹ = (g * siegelUnipotentG X * g⁻¹)⁻¹ := by group
    rw [hinv]; exact Subgroup.inv_mem _ hX

/-- Exact algebraic characterization: $X \in N_g \iff C X C^H = 0$, where $C = g_{21}$. -/
theorem mem_unipotentStabilizer_iff (g : SimilitudeUnitaryGroup E n) (X : HermitianMatrix E n) :
    X ∈ unipotentStabilizer g ↔ g.toMatrix.toBlocks₂₁ * X.val * g.toMatrix.toBlocks₂₁ᴴ = 0 := by
  have hmem : X ∈ unipotentStabilizer g ↔
      (g * siegelUnipotentG X * g⁻¹).toMatrix.toBlocks₂₁ = 0 := by
    unfold unipotentStabilizer; exact mem_siegelParabolic_iff _
  rw [hmem]; set M := g.toMatrix
  set A := M.toBlocks₁₁; set B := M.toBlocks₁₂; set C := M.toBlocks₂₁; set D := M.toBlocks₂₂
  have hM : M = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks M).symm
  have hsim : IsSimilitudeUnitary (Matrix.fromBlocks A B C D) g.similitude := by
    rw [← hM]; change IsSimilitudeUnitary g.toMatrix g.similitude
    rw [SimilitudeUnitaryGroup.toMatrix_eq]; exact g.isSimilitude
  have hdual := isSimilitudeUnitary_fromBlocks_dual hsim
  have h21 : (g * siegelUnipotentG X * g⁻¹).toMatrix.toBlocks₂₁ =
      -(g.similitude⁻¹.val • (C * X.val * Cᴴ)) := by
    rw [SimilitudeUnitaryGroup.mul_toMatrix, SimilitudeUnitaryGroup.mul_toMatrix,
      siegelUnipotentG_toMatrix, SimilitudeUnitaryGroup.inv_toMatrix_fromBlocks, Matrix.mul_smul]
    change (g.similitude⁻¹.val • (M * Matrix.fromBlocks 1 X.val 0 1 *
      Matrix.fromBlocks Dᴴ (-Bᴴ) (-Cᴴ) Aᴴ)).toBlocks₂₁ = _
    rw [hM, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
    simp only [Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.mul_neg, Matrix.add_mul]; rw [hdual.2.1]; simp [smul_neg, Matrix.mul_assoc]
  rw [h21, neg_eq_zero]
  exact ⟨fun h ↦ by simpa [smul_smul] using congrArg (g.similitude.val • ·) h, fun h ↦ by simp [h]⟩

variable (E) (n) in
/-- The unipotent stabilizer of the long Weyl element $w_n$ is trivial. -/
theorem unipotentStabilizer_siegelWeyl : unipotentStabilizer (siegelWeyl E n) = ⊥ := by
  rw [eq_bot_iff]; intro X hX; rw [mem_unipotentStabilizer_iff, siegelWeyl_toMatrix] at hX
  change X = 0; apply HermitianMatrix.ext; simpa using hX

/-- Every element of the open Bruhat cell has trivial unipotent stabilizer. -/
theorem unipotentStabilizer_eq_bot_of_mem_openBruhatCell {g : SimilitudeUnitaryGroup E n}
    (hg : g ∈ OpenBruhatCell E n) : unipotentStabilizer g = ⊥ := by
  rcases (Matrix.isUnit_iff_isUnit_det _).mpr ((mem_openBruhatCell_iff g).mp hg) with ⟨Cgl, hCgl⟩
  rw [eq_bot_iff]; intro X hX; rw [mem_unipotentStabilizer_iff, ← hCgl] at hX
  change X = 0; apply HermitianMatrix.ext
  calc X.val = ((Cgl⁻¹).val * Cgl.val) * X.val * (Cgl.valᴴ * (Cgl⁻¹).valᴴ) := by
          rw [Units.inv_mul Cgl, gl_mul_inv_conjTranspose]; simp
    _ = (Cgl⁻¹).val * (Cgl.val * X.val * Cgl.valᴴ) * (Cgl⁻¹).valᴴ := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [hX]; simp

/-- Whenever $2$ is invertible in $E$, $a = 2^{-1}$ satisfies $a + a^* = 1$. -/
theorem exists_trace_one_of_isUnit_two (h2 : IsUnit (2 : E)) : ∃ a : E, a + star a = 1 := by
  rcases h2 with ⟨u, hu⟩; have hstar_u : star (u : E) = (u : E) := by rw [hu]; simp
  refine ⟨u⁻¹.val, ?_⟩; rw [star_inv_unit_eq hstar_u, ← two_mul, ← hu]; exact Units.mul_inv u

/-- Constructive rank-two Hermitian stabilizer surjectivity: given $v$ with $C v = 0$, $w$ with
$w^H \beta v = 1$, and $a \in E$ with $a + a^* = 1$, the trace pairing surjects onto $E^+$ on
`unipotentStabilizer g`. -/
theorem tracePairing_surjective_on_unipotentStabilizer_of_vec (g : SimilitudeUnitaryGroup E n)
    (β : HermitianMatrix E n) {v w : Fin n → E} (hv : g.toMatrix.toBlocks₂₁.mulVec v = 0)
    (hw : ∑ i : Fin n, star (w i) * (β.val.mulVec v i) = 1) {a : E} (ha : a + star a = 1) :
    Function.Surjective (fun X : unipotentStabilizer g ↦ HermitianMatrix.tracePairing β X.1) := by
  let X₀_mat : Matrix (Fin n) (Fin n) E :=
    Matrix.of fun i j ↦ a * v i * star (w j) + star a * w i * star (v j)
  have hX₀_herm : X₀_mat.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, X₀_mat, Matrix.of_apply, star_add, star_mul,
      star_star]; ring
  let X₀ : HermitianMatrix E n := ⟨X₀_mat, hX₀_herm⟩
  have hX₀_mem : X₀ ∈ unipotentStabilizer g := by
    rw [mem_unipotentStabilizer_iff]; set C := g.toMatrix.toBlocks₂₁; ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, X₀, X₀_mat,
      Matrix.of_apply]
    have h1 : ∀ k, ∑ r : Fin n, C i r * (a * v r * star (w k)) = 0 := fun k ↦ by
      have : ∑ r : Fin n, C i r * (a * v r * star (w k)) = a * star (w k) * (C.mulVec v i) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [this, hv, Pi.zero_apply, mul_zero]
    have h2 : ∀ r, ∑ k : Fin n, (star a * w r * star (v k)) * star (C j k) = 0 := fun r ↦ by
      have : ∑ k : Fin n, (star a * w r * star (v k)) * star (C j k) =
          star a * w r * star (C.mulVec v j) := by
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [this, hv, Pi.zero_apply, star_zero, mul_zero]
    calc ∑ k : Fin n, (∑ r : Fin n, C i r * (a * v r * star (w k) + star a * w r * star (v k))) *
          star (C j k)
        = ∑ k : Fin n, (∑ r : Fin n, C i r * (a * v r * star (w k))) * star (C j k) +
          ∑ k : Fin n, (∑ r : Fin n, C i r * (star a * w r * star (v k))) * star (C j k) := by
            simp only [mul_add, Finset.sum_add_distrib, add_mul]
      _ = 0 + ∑ r : Fin n, C i r *
            (∑ k : Fin n, (star a * w r * star (v k)) * star (C j k)) := by
            congr 1
            · exact Finset.sum_eq_zero fun k _ ↦ by rw [h1 k, zero_mul]
            · simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by simp [h2]
  have htrace : HermitianMatrix.tracePairing β X₀ = 1 := by
    apply Subtype.ext; rw [HermitianMatrix.tracePairing_val]
    change Matrix.trace (β.val * X₀_mat) = 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, X₀_mat, Matrix.of_apply, mul_add,
      Finset.sum_add_distrib]
    have ht1 : ∑ i : Fin n, ∑ j : Fin n, β.val i j * (a * v j * star (w i)) = a := by
      calc ∑ i : Fin n, ∑ j : Fin n, β.val i j * (a * v j * star (w i))
          = a * ∑ i : Fin n, star (w i) * (β.val.mulVec v i) := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = a := by rw [hw, mul_one]
    have ht2 : ∑ i : Fin n, ∑ j : Fin n, β.val i j * (star a * w j * star (v i)) = star a := by
      have hβ : ∀ i j, β.val i j = star (β.val j i) := fun i j ↦ by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun β.isHermitian i) j).symm
      calc ∑ i : Fin n, ∑ j : Fin n, β.val i j * (star a * w j * star (v i))
          = star a * star (∑ j : Fin n, star (w j) * (β.val.mulVec v j)) := by
              rw [Finset.sum_comm]
              simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, star_star, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
                rw [hβ i j]; ring
        _ = star a := by rw [hw, star_one, mul_one]
    rw [ht1, ht2, ha]
  intro t
  have htX_mem : t • X₀ ∈ unipotentStabilizer g := by
    rw [mem_unipotentStabilizer_iff] at hX₀_mem ⊢
    rw [HermitianMatrix.smul_val, Matrix.mul_smul, Matrix.smul_mul, hX₀_mem, smul_zero]
  refine ⟨⟨t • X₀, htX_mem⟩, ?_⟩; dsimp only; rw [HermitianMatrix.tracePairing_smul, htrace,
    mul_one]

end CommStarRing

section FieldVanishing
variable {E : Type u} [Field E] [StarRing E] {n : ℕ}

/-- Non-open Bruhat cell character surjectivity over a field: if $g \notin P_S w_n N_S$,
$\det \beta \neq 0$, and $a + a^* = 1$ has a solution, then $X \mapsto \mathrm{Tr}(\beta X)$
surjects onto $E^+$ on `unipotentStabilizer g`. -/
theorem tracePairing_surjective_on_unipotentStabilizer {g : SimilitudeUnitaryGroup E n}
    (hg : g ∉ OpenBruhatCell E n) {β : HermitianMatrix E n} (hβ : IsUnit β.val.det)
    (htr : ∃ a : E, a + star a = 1) :
    Function.Surjective (fun X : unipotentStabilizer g ↦ HermitianMatrix.tracePairing β X.1) := by
  have hCdet : g.toMatrix.toBlocks₂₁.det = 0 := by
    by_contra hne; exact hg ((mem_openBruhatCell_iff g).mpr (isUnit_iff_ne_zero.mpr hne))
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hCdet with ⟨v, hv0, hv⟩
  have hβv : β.val.mulVec v ≠ 0 := by
    intro hzero; rcases (Matrix.isUnit_iff_isUnit_det β.val).mpr hβ with ⟨βgl, hβgl⟩; apply hv0
    calc v = ((βgl⁻¹).val * β.val).mulVec v := by rw [← hβgl, Units.inv_mul βgl, Matrix.one_mulVec]
      _ = (βgl⁻¹).val.mulVec (β.val.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  have hex : ∃ k : Fin n, β.val.mulVec v k ≠ 0 := by
    by_contra hall; push Not at hall; exact hβv (funext hall)
  rcases hex with ⟨k, hk⟩
  let w : Fin n → E := Pi.single k (star (β.val.mulVec v k)⁻¹)
  have hw : ∑ i : Fin n, star (w i) * (β.val.mulVec v i) = 1 := by
    have hsingle : ∀ i : Fin n, star (w i) * (β.val.mulVec v i) =
        if i = k then (β.val.mulVec v k)⁻¹ * (β.val.mulVec v k) else 0 := fun i ↦ by
      by_cases hik : i = k
      · subst hik; simp [w]
      · simp [w, hik]
    simp [hsingle, inv_mul_cancel₀ hk]
  rcases htr with ⟨a, ha⟩; exact tracePairing_surjective_on_unipotentStabilizer_of_vec g β hv hw ha

/-- General Haar-integral vanishing for any nontrivial additive character on a group with a
left-invariant measure. -/
theorem integral_addChar_eq_zero_of_ne_one {A : Type u} [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd A] (μ : MeasureTheory.Measure A) [μ.IsAddLeftInvariant]
    (χ : AddChar A ℂ) (hχ : χ ≠ 1) : ∫ x, χ x ∂μ = 0 := by
  have hex : ∃ a₀ : A, χ a₀ ≠ 1 := by
    by_contra hall; push Not at hall; exact hχ (by ext a₀; exact hall a₀)
  rcases hex with ⟨a₀, ha₀⟩
  have hshift : χ a₀ * ∫ x, χ x ∂μ = ∫ x, χ x ∂μ := by
    calc χ a₀ * ∫ x, χ x ∂μ = ∫ x, χ a₀ * χ x ∂μ := (MeasureTheory.integral_const_mul _ _).symm
      _ = ∫ x, χ (a₀ + x) ∂μ := by congr 1; ext x; exact (AddChar.map_add_eq_mul χ a₀ x).symm
      _ = ∫ x, χ x ∂μ := MeasureTheory.integral_add_left_eq_self (fun x ↦ χ x) a₀
  have hsub : (χ a₀ - 1) * ∫ x, χ x ∂μ = 0 := by rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha₀)

private def negTraceAddChar (g : SimilitudeUnitaryGroup E n) (β : HermitianMatrix E n)
    (ψ : AddChar (fixedSubring E) ℂ) : AddChar (unipotentStabilizer g) ℂ :=
  let negHom : fixedSubring E →+ fixedSubring E :=
    { toFun := fun x ↦ -x, map_zero' := neg_zero, map_add' := neg_add }
  ψ.compAddMonoidHom (negHom.comp
    ((HermitianMatrix.tracePairingHom β).comp (unipotentStabilizer g).subtype))

private theorem negTraceAddChar_ne_one {g : SimilitudeUnitaryGroup E n}
    (hg : g ∉ OpenBruhatCell E n) {β : HermitianMatrix E n} (hβ : IsUnit β.val.det)
    (htr : ∃ a : E, a + star a = 1) (ψ : AddChar (fixedSubring E) ℂ) (hψ : ψ ≠ 1) :
    negTraceAddChar g β ψ ≠ 1 := by
  have hsurj := tracePairing_surjective_on_unipotentStabilizer hg hβ htr
  intro h1; apply hψ; ext t
  rcases hsurj (-t) with ⟨X, hX⟩
  simpa [negTraceAddChar, hX] using congrFun (congrArg DFunLike.coe h1) X

/-- Finite-group boundary stabilizer character sum vanishing for $\det \beta \neq 0$. -/
theorem boundary_cell_stabilizer_sum_eq_zero {g : SimilitudeUnitaryGroup E n}
    [Fintype (unipotentStabilizer g)] (hg : g ∉ OpenBruhatCell E n) {β : HermitianMatrix E n}
    (hβ : IsUnit β.val.det) (htr : ∃ a : E, a + star a = 1)
    (ψ : AddChar (fixedSubring E) ℂ) (hψ : ψ ≠ 1) :
    ∑ X : unipotentStabilizer g, ψ (-HermitianMatrix.tracePairing β X.1) = 0 :=
  AddChar.sum_eq_zero_of_ne_one (negTraceAddChar_ne_one hg hβ htr ψ hψ)

/-- Haar-integral boundary stabilizer vanishing for $\det \beta \neq 0$. -/
theorem boundary_cell_stabilizer_integral_eq_zero {g : SimilitudeUnitaryGroup E n}
    [MeasurableSpace (unipotentStabilizer g)] [MeasurableAdd (unipotentStabilizer g)]
    (μ : MeasureTheory.Measure (unipotentStabilizer g)) [μ.IsAddLeftInvariant]
    (hg : g ∉ OpenBruhatCell E n) {β : HermitianMatrix E n} (hβ : IsUnit β.val.det)
    (htr : ∃ a : E, a + star a = 1) (ψ : AddChar (fixedSubring E) ℂ) (hψ : ψ ≠ 1) :
    ∫ X : unipotentStabilizer g, ψ (-HermitianMatrix.tracePairing β X.1) ∂μ = 0 :=
  integral_addChar_eq_zero_of_ne_one μ _ (negTraceAddChar_ne_one hg hβ htr ψ hψ)

/-- Orbital integral vanishing on a quotient-stabilizer product against a nontrivial stabilizer
character with left-invariant measure $\mu_H$. -/
theorem boundary_orbital_integral_eq_zero {Q H : Type*} [MeasurableSpace Q]
    [AddCommGroup H] [MeasurableSpace H] [MeasurableAdd H]
    (μQ : MeasureTheory.Measure Q) (μH : MeasureTheory.Measure H)
    [MeasureTheory.SFinite μQ] [MeasureTheory.SFinite μH] [μH.IsAddLeftInvariant]
    (F₀ χQ : Q → ℂ) (χH : AddChar H ℂ) (hχH : χH ≠ 1)
    (hint : MeasureTheory.Integrable (fun p : Q × H ↦ F₀ p.1 * χQ p.1 * χH p.2) (μQ.prod μH)) :
    ∫ p : Q × H, F₀ p.1 * χQ p.1 * χH p.2 ∂(μQ.prod μH) = 0 := by
  rw [MeasureTheory.integral_prod _ hint]
  simp [MeasureTheory.integral_const_mul, integral_addChar_eq_zero_of_ne_one μH χH hχH]

end FieldVanishing

/-! ### Section 5: Adelic / Restricted-Product Fourier Unfolding and Euler Factorization -/

/-- Bruhat Fourier unfolding theorem: decomposing an Eisenstein series into the open Bruhat cell
plus countably many boundary cells whose orbital Fourier integrals vanish reduces the $\beta$-th
Fourier coefficient to the open-cell Whittaker-Fourier integral. -/
theorem eisenstein_fourierCoeff_bruhat_unfold {D N B : Type*} [Countable B]
    [MeasurableSpace D] [MeasurableSpace N]
    (μD : MeasureTheory.Measure D) (μN : MeasureTheory.Measure N)
    (E_open : D → ℂ) (E_bdry : B → D → ℂ) (ψ_D : D → ℂ) (f_s : N → ℂ) (ψ_N : N → ℂ)
    (hopen_int : MeasureTheory.Integrable (fun x ↦ E_open x * ψ_D x) μD)
    (hbdry_int : ∀ b : B, MeasureTheory.Integrable (fun x ↦ E_bdry b x * ψ_D x) μD)
    (hbdry_sum : Summable (fun b : B ↦ ∫ x, ‖E_bdry b x * ψ_D x‖ ∂μD))
    (hunfold_open : ∫ x, E_open x * ψ_D x ∂μD = ∫ y, f_s y * ψ_N y ∂μN)
    (hbdry_vanish : ∀ b : B, ∫ x, E_bdry b x * ψ_D x ∂μD = 0) :
    ∫ x, (E_open x + ∑' b : B, E_bdry b x) * ψ_D x ∂μD = ∫ y, f_s y * ψ_N y ∂μN := by
  have hf_meas : ∀ b : B, MeasureTheory.AEStronglyMeasurable (fun x ↦ E_bdry b x * ψ_D x) μD :=
    fun b ↦ (hbdry_int b).aestronglyMeasurable
  have hnorm_ne : ∑' b : B, ∫⁻ x, ‖E_bdry b x * ψ_D x‖ₑ ∂μD ≠ ⊤ := by
    have hfin : ∀ b : B, ∫⁻ x, ‖E_bdry b x * ψ_D x‖ₑ ∂μD =
        ENNReal.ofReal (∫ x, ‖E_bdry b x * ψ_D x‖ ∂μD) := fun b ↦
      (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hbdry_int b)).symm
    simp_rw [hfin]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun b ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) hbdry_sum]
    exact ENNReal.ofReal_ne_top
  have hae_sum : ∀ᵐ x ∂μD, Summable fun b : B ↦ ‖E_bdry b x * ψ_D x‖ := by
    have hlt := hnorm_ne
    rw [← MeasureTheory.lintegral_tsum fun b ↦ (hf_meas b).eNorm] at hlt
    filter_upwards [MeasureTheory.ae_lt_top'
      (AEMeasurable.tsum fun b ↦ (hf_meas b).eNorm) hlt] with x hx
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hx.ne
  have hsum_meas : MeasureTheory.AEStronglyMeasurable
      (fun x ↦ ∑' b : B, E_bdry b x * ψ_D x) μD := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun s : Finset B ↦ s.aestronglyMeasurable_fun_sum fun b _ ↦ hf_meas b) ?_
    filter_upwards [hae_sum] with x hx
    exact hx.of_norm.hasSum
  have hsum_int : MeasureTheory.Integrable (fun x ↦ ∑' b : B, E_bdry b x * ψ_D x) μD := by
    refine ⟨hsum_meas, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_eNorm]
    calc ∫⁻ x, ‖∑' b : B, E_bdry b x * ψ_D x‖ₑ ∂μD
        ≤ ∫⁻ x, ∑' b : B, ‖E_bdry b x * ψ_D x‖ₑ ∂μD := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [hae_sum] with x hx
          have hnn : Summable (fun b : B ↦ ‖E_bdry b x * ψ_D x‖₊) := NNReal.summable_coe.mp hx
          change (‖∑' b : B, E_bdry b x * ψ_D x‖₊ : ENNReal) ≤
            ∑' b : B, (‖E_bdry b x * ψ_D x‖₊ : ENNReal)
          rw [← ENNReal.coe_tsum hnn, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_tsum]
          exact norm_tsum_le_tsum_norm hx
      _ = ∑' b : B, ∫⁻ x, ‖E_bdry b x * ψ_D x‖ₑ ∂μD :=
          MeasureTheory.lintegral_tsum fun b ↦ (hf_meas b).eNorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hnorm_ne
  have hrew : (fun x ↦ (E_open x + ∑' b : B, E_bdry b x) * ψ_D x) =
      fun x ↦ E_open x * ψ_D x + ∑' b : B, E_bdry b x * ψ_D x := by
    ext x; rw [add_mul, tsum_mul_right]
  rw [hrew, MeasureTheory.integral_add hopen_int hsum_int,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hbdry_int hbdry_sum]
  simp [hbdry_vanish, hunfold_open]

/-- The Tamagawa discriminant normalization factor $|d_F|^{-n^2 / 2}$. -/
noncomputable def tamagawaFactor (dF : ℝ) (n : ℕ) : ℂ :=
  ((dF ^ (-((n ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ)

theorem tamagawaFactor_def (dF : ℝ) (n : ℕ) :
    tamagawaFactor dF n = ((dF ^ (-((n ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by unfold tamagawaFactor; rfl

/-- Local Whittaker-Fourier integral at a single place $v$. -/
noncomputable def localWhittakerIntegral {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (f ψ_β : X → ℂ) : ℂ := ∫ x, f x * ψ_β x ∂μ

theorem localWhittakerIntegral_def {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (f ψ_β : X → ℂ) :
    localWhittakerIntegral μ f ψ_β = ∫ x, f x * ψ_β x ∂μ := by unfold localWhittakerIntegral; rfl

/-- Finite-place Euler factorization of the Tamagawa-normalized global Whittaker integral. -/
theorem whittaker_euler_factorization_finset {ι : Type*} (S : Finset ι)
    (X : ι → Type*) [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, MeasureTheory.Measure (X v)) [∀ v, MeasureTheory.SigmaFinite (μ v)]
    (f ψ_β : ∀ v, X v → ℂ) {dF : ℝ} (hdF : 0 ≤ dF) (n : ℕ) :
    ∫ x : (v : S) → X v, (∏ v : S, f v (x v)) * (∏ v : S, ψ_β v (x v))
        ∂(ENNReal.ofReal (dF ^ (-((n ^ 2 : ℕ) : ℝ) / 2)) •
          MeasureTheory.Measure.pi (fun v : S ↦ μ v)) =
      tamagawaFactor dF n * ∏ v ∈ S, localWhittakerIntegral (μ v) (f v) (ψ_β v) := by
  have hrpow_nonneg : 0 ≤ dF ^ (-((n ^ 2 : ℕ) : ℝ) / 2) := Real.rpow_nonneg hdF _
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hrpow_nonneg]
  have hprod : (fun x : (v : S) → X v ↦ (∏ v : S, f v (x v)) * (∏ v : S, ψ_β v (x v))) =
      fun x : (v : S) → X v ↦ ∏ v : S, (f v (x v) * ψ_β v (x v)) := by
    ext x; exact Finset.prod_mul_distrib.symm
  rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (v : S) (y : X v) ↦ f v y * ψ_β v y)]
  simp only [Complex.real_smul, tamagawaFactor_def, localWhittakerIntegral_def]
  congr 1; exact Finset.prod_coe_sort S (fun v ↦ ∫ x, f v x * ψ_β v x ∂μ v)

/-- Restricted-product stability under enlarging $S \subseteq T$ with unramified places outside
$S$. -/
theorem whittaker_restricted_product_stable {ι : Type*} {S T : Finset ι}
    (hST : S ⊆ T) (X : ι → Type*) [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, MeasureTheory.Measure (X v)) [∀ v, MeasureTheory.SigmaFinite (μ v)]
    (f ψ_β : ∀ v, X v → ℂ) {dF : ℝ} (hdF : 0 ≤ dF) (n : ℕ)
    (hunram : ∀ v ∈ T, v ∉ S → localWhittakerIntegral (μ v) (f v) (ψ_β v) = 1) :
    ∫ x : (v : T) → X v, (∏ v : T, f v (x v)) * (∏ v : T, ψ_β v (x v))
        ∂(ENNReal.ofReal (dF ^ (-((n ^ 2 : ℕ) : ℝ) / 2)) •
          MeasureTheory.Measure.pi (fun v : T ↦ μ v)) =
      ∫ x : (v : S) → X v, (∏ v : S, f v (x v)) * (∏ v : S, ψ_β v (x v))
        ∂(ENNReal.ofReal (dF ^ (-((n ^ 2 : ℕ) : ℝ) / 2)) •
          MeasureTheory.Measure.pi (fun v : S ↦ μ v)) := by
  rw [whittaker_euler_factorization_finset T X μ f ψ_β hdF n,
    whittaker_euler_factorization_finset S X μ f ψ_β hdF n]
  congr 1; exact (Finset.prod_subset hST hunram).symm

/-- Global Euler factorization as `tprod` under unramified normalization outside $S$. -/
theorem whittaker_euler_factorization_tprod {ι : Type*} (S : Finset ι)
    (X : ι → Type*) [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, MeasureTheory.Measure (X v)) [∀ v, MeasureTheory.SigmaFinite (μ v)]
    (f ψ_β : ∀ v, X v → ℂ) {dF : ℝ} (hdF : 0 ≤ dF) (n : ℕ)
    (hunram : ∀ v ∉ S, localWhittakerIntegral (μ v) (f v) (ψ_β v) = 1) :
    ∫ x : (v : S) → X v, (∏ v : S, f v (x v)) * (∏ v : S, ψ_β v (x v))
        ∂(ENNReal.ofReal (dF ^ (-((n ^ 2 : ℕ) : ℝ) / 2)) •
          MeasureTheory.Measure.pi (fun v : S ↦ μ v)) =
      tamagawaFactor dF n * ∏' v : ι, localWhittakerIntegral (μ v) (f v) (ψ_β v) := by
  rw [whittaker_euler_factorization_finset S X μ f ψ_β hdF n, tprod_eq_prod hunram]

/-! ### Section 6: Concrete Non-Vacuity Witnesses -/

/-- Witness 1: nontrivial $n = 1$ element of $\mathrm{U}(1, 1)(\mathbb{Q})$ in the open cell. -/
theorem witness_unitarySiegel_one :
    ∃ g : UnitarySiegelGroup ℚ 1, g.1.val ≠ 1 ∧ ofUnitary g ∈ OpenBruhatCell ℚ 1 := by
  refine ⟨siegelWeylU ℚ 1, fun h ↦ by
    have h0 := congrFun (congrFun h (Sum.inr 0)) (Sum.inl 0); simp [siegelWeylU, siegelJ_def] at h0,
    by rw [mem_openBruhatCell_iff]; change IsUnit (siegelWeyl ℚ 1).toMatrix.toBlocks₂₁.det
       rw [siegelWeyl_toMatrix, siegelJ_toBlocks₂₁]; simp⟩

/-- Witness 2: explicit $n = 2$ element of $\mathrm{GU}(2, 2)(\mathbb{Q})$ with similitude $2$. -/
theorem witness_similitudeUnitary_two :
    ∃ g : SimilitudeUnitaryGroup ℚ 2, (g.similitude : ℚ) = 2 ∧ g ∈ OpenBruhatCell ℚ 2 := by
  let μ2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have hμ2 : star (μ2 : ℚ) = (μ2 : ℚ) := by simp [μ2]
  let g := siegelLevi (1 : GL (Fin 2) ℚ) μ2 hμ2 * siegelWeyl ℚ 2
  exact ⟨g, by simp [g, μ2],
    ⟨siegelLevi 1 μ2 hμ2, siegelLevi_mem_siegelParabolic _ _ _, 0, by simp [g]⟩⟩
/-- Witness 3: explicit open-cell factorization in $\mathrm{GU}(1, 1)(\mathbb{Q})$. -/
theorem witness_openBruhatCell_factorization :
    ∃ (g : SimilitudeUnitaryGroup ℚ 1) (A : GL (Fin 1) ℚ) (X_L Y : HermitianMatrix ℚ 1),
      (g.similitude : ℚ) = 2 ∧ X_L.val = 1 ∧ Y.val = 1 ∧
      g = siegelLevi A g.similitude g.star_similitude *
        siegelUnipotentG X_L * siegelWeyl ℚ 1 * siegelUnipotentG Y := by
  let μ2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have hμ2 : star (μ2 : ℚ) = (μ2 : ℚ) := by simp [μ2]
  let X1 : HermitianMatrix ℚ 1 := ⟨1, Matrix.isHermitian_one⟩
  let g := siegelLevi (1 : GL (Fin 1) ℚ) μ2 hμ2 *
    siegelUnipotentG X1 * siegelWeyl ℚ 1 * siegelUnipotentG X1
  refine ⟨g, 1, X1, X1, by simp [g, μ2], rfl, rfl, ?_⟩
  have hsim : g.similitude = μ2 := by simp [g]
  have hL : siegelLevi (1 : GL (Fin 1) ℚ) g.similitude g.star_similitude =
      siegelLevi (1 : GL (Fin 1) ℚ) μ2 hμ2 := by congr 1
  rw [hL]
/-- Witness 4: explicit $n = 1$ boundary-cell element ($C = 0$) with nonzero stabilizer element. -/
theorem witness_boundaryCell_one :
    (1 : SimilitudeUnitaryGroup ℚ 1) ∉ OpenBruhatCell ℚ 1 ∧
      ∃ X : unipotentStabilizer (1 : SimilitudeUnitaryGroup ℚ 1),
        X.1 ≠ 0 ∧ (HermitianMatrix.tracePairing ⟨1, Matrix.isHermitian_one⟩ X.1 : ℚ) = 1 := by
  have h21 : (1 : SimilitudeUnitaryGroup ℚ 1).toMatrix.toBlocks₂₁ = 0 := by
    rw [SimilitudeUnitaryGroup.one_toMatrix]; exact one_toBlocks₂₁
  refine ⟨by rw [mem_openBruhatCell_iff, h21, Matrix.det_zero]; exact not_isUnit_zero, ?_⟩
  let X1 : HermitianMatrix ℚ 1 := ⟨1, Matrix.isHermitian_one⟩
  refine ⟨⟨X1, by rw [mem_unipotentStabilizer_iff, h21]; simp⟩, fun h ↦ by
    have h0 := congrFun (congrFun (congrArg HermitianMatrix.val h) 0) 0; simp [X1] at h0,
    by simp [X1]⟩
/-- Witness 5: rank-$1$ boundary-cell element in $\mathrm{U}(2, 2)(\mathbb{Q})$ with
$C = \mathrm{diag}(1, 0)$ and nonzero stabilizer element $X = \mathrm{diag}(0, 1)$. -/
theorem witness_boundaryCell_two :
    ∃ (g : SimilitudeUnitaryGroup ℚ 2),
      g.toMatrix.toBlocks₂₁ = Matrix.diagonal ![1, 0] ∧ g ∉ OpenBruhatCell ℚ 2 ∧
      ∃ X : unipotentStabilizer g,
        X.1 ≠ 0 ∧ (HermitianMatrix.tracePairing ⟨1, Matrix.isHermitian_one⟩ X.1 : ℚ) = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![-1, 0]
  let C : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, 0]
  let D : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![0, 1]
  have hsim : IsSimilitudeUnitary (Matrix.fromBlocks A B C D) 1 := by
    rw [← isUnitarySiegel_iff_isSimilitudeUnitary_one, isUnitarySiegel_fromBlocks_iff]
    exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A, C, Matrix.mul_apply],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [B, D, Matrix.mul_apply],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, D]⟩
  let gGL : GL (Fin 2 ⊕ Fin 2) ℚ := (isUnit_of_isSimilitudeUnitary hsim).unit
  have hgGL : gGL.val = Matrix.fromBlocks A B C D := (isUnit_of_isSimilitudeUnitary hsim).unit_spec
  let g : SimilitudeUnitaryGroup ℚ 2 := ⟨gGL, 1, by rw [hgGL]; exact hsim⟩
  have hC_eq : g.toMatrix.toBlocks₂₁ = C := by
    rw [SimilitudeUnitaryGroup.toMatrix_eq]; change gGL.val.toBlocks₂₁ = C; rw [hgGL]; simp
  let Xmat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![0, 1]
  let X : HermitianMatrix ℚ 2 := ⟨Xmat, by ext i j; fin_cases i <;> fin_cases j <;> simp [Xmat]⟩
  have hXmem : X ∈ unipotentStabilizer g := by
    rw [mem_unipotentStabilizer_iff, hC_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, X, Xmat, Matrix.mul_apply]
  refine ⟨g, hC_eq, by rw [mem_openBruhatCell_iff, hC_eq]; simp [C], ⟨X, hXmem⟩, ?_,
    by simp [X, Xmat, Matrix.trace, Fin.sum_univ_two]⟩
  intro h; have h1 := congrFun (congrFun (congrArg HermitianMatrix.val h) 1) 1; simp [X, Xmat] at h1
/-- Witness 6: vanishing finite-character sum over the boundary stabilizer on $\mathbb{F}_3$. -/
theorem witness_boundaryCell_finite_sum_eq_zero :
    let _ : StarRing (ZMod 3) := starRingOfComm
    let _ : Fintype (unipotentStabilizer (1 : SimilitudeUnitaryGroup (ZMod 3) 1)) :=
      Fintype.ofFinite _
    let ψ : AddChar (fixedSubring (ZMod 3)) ℂ :=
      (ZMod.stdAddChar (N := 3)).compAddMonoidHom (fixedSubring (ZMod 3)).subtype.toAddMonoidHom
    ∑ X : unipotentStabilizer (1 : SimilitudeUnitaryGroup (ZMod 3) 1),
      ψ (-HermitianMatrix.tracePairing ⟨1, Matrix.isHermitian_one⟩ X.1) = 0 := by
  intro _ _ ψ
  have h21 : (1 : SimilitudeUnitaryGroup (ZMod 3) 1).toMatrix.toBlocks₂₁ = 0 := by
    rw [SimilitudeUnitaryGroup.one_toMatrix]; exact one_toBlocks₂₁
  have hnot_open : (1 : SimilitudeUnitaryGroup (ZMod 3) 1) ∉ OpenBruhatCell (ZMod 3) 1 := by
    rw [mem_openBruhatCell_iff, h21, Matrix.det_zero]; exact not_isUnit_zero
  have hβ : IsUnit ((⟨1, Matrix.isHermitian_one⟩ : HermitianMatrix (ZMod 3) 1).val.det) := by simp
  have htr : ∃ a : ZMod 3, a + star a = 1 := ⟨2, by decide⟩
  have hψ : ψ ≠ 1 := by
    intro h1
    have hval := congrFun (congrArg DFunLike.coe h1) (1 : fixedSubring (ZMod 3))
    have hstd : ZMod.stdAddChar (N := 3) ((1 : ℤ) : ZMod 3) = 1 := by simpa [ψ] using hval
    rw [ZMod.stdAddChar_coe (N := 3) 1] at hstd
    have hre := congrArg Complex.re hstd
    have hcos : Real.cos (2 * Real.pi / 3) = 1 := by
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) / (3 : ℕ)) =
          Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
      rw [hexp, Complex.exp_ofReal_mul_I_re] at hre; simpa using hre
    have hcos_neg : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    linarith
  exact boundary_cell_stabilizer_sum_eq_zero hnot_open hβ htr ψ hψ

end UnitarySiegel
end
