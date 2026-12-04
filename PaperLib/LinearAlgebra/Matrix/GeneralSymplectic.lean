module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PaperLib.LinearAlgebra.SymplecticGroup.Card
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# General Symplectic Group, Multiplier Fibers, and $\gamma$-Reciprocal Polynomials

This module develops the general symplectic (symplectic similitude) group
$\mathrm{GSp}(2r, R) \le \mathrm{GL}_{2r}(R)$, its multiplier homomorphism
$\mu : \mathrm{GSp}(2r, R) \to R^\times$, its explicit Siegel section, multiplier fibers
$\mathrm{GSp}(2r, R)^\gamma = \mu^{-1}(\{\gamma\})$, the reversed characteristic polynomial
$\det(I - T A)$, and the affine space $M_r^\gamma$ of $\gamma$-reciprocal polynomials of degree
at most $2r$.

## Main definitions

- `PaperLib.Matrix.IsSymplecticSimilitude`: the matrix equation $A J A^{\mathsf{T}} = \gamma J$.
- `PaperLib.Matrix.GLGeneralSymplectic`: the subgroup $\mathrm{GSp}(2l, R) \le \mathrm{GL}_{2l}(R)$
  of symplectic similitudes.
- `PaperLib.Matrix.GLGeneralSymplectic.multiplier`: the multiplier homomorphism
  $\mu : \mathrm{GSp}(2l, R) \to R^\times$.
- `PaperLib.Matrix.GLGeneralSymplectic.siegelSection`: the right inverse section
  $R^\times \to \mathrm{GSp}(2l, R)$ sending $\gamma$ to $\mathrm{diag}(\gamma I, I)$.
- `PaperLib.Matrix.gspMultiplierFiber`: the fiber $\mathrm{GSp}(2r, K)^\gamma = \mu^{-1}(\gamma)$.
- `PaperLib.Matrix.revCharpoly`: the reversed characteristic polynomial
  $\det(I - T A) \in R[T]$.
- `PaperLib.Matrix.SymplecticReciprocalPolys`: the set $M_r^\gamma$ of $\gamma$-reciprocal
  polynomials of degree $\le 2r$.
- `PaperLib.Matrix.symplecticReciprocalPolysEquiv`: the bijection $M_r^\gamma \simeq K^r$.

## Main results

- `PaperLib.Matrix.GLGeneralSymplectic.det_eq_pow`: for $A \in \mathrm{GSp}(2l, R)$,
  $\det(A) = \mu(A)^{|l|}$.
- `PaperLib.Matrix.natCard_gspMultiplierFiber`: over a finite field $F$, every fiber
  $\mathrm{GSp}(2r, F)^\gamma$ has cardinality `#Sp(2r, F)`.
- `PaperLib.Matrix.natCard_GLGeneralSymplectic`: over a finite field $F$,
  `#GSp(2r, F) = (|F| - 1) * #Sp(2r, F)`.
- `PaperLib.Matrix.revCharpoly_mem_symplecticReciprocalPolys`: for every
  $A \in \mathrm{GSp}(2r, K)^\gamma$, $\det(I - T A) \in M_r^\gamma$.
- `PaperLib.Matrix.natCard_symplecticReciprocalPolys`: over a finite commutative ring $K$,
  `#M_r^γ = |K|^r`.
- `PaperLib.Matrix.natCard_nonCoprime_symplecticReciprocalPolys_le`: over a finite field $F$,
  for $r \ge 1$ and $f \in M_r^\gamma$, at most $2 r |F|^{r - 1}$ polynomials $g \in M_r^\gamma$
  fail to be coprime to $f$.

## References

- E. Artin, *Geometric Algebra*, Interscience, 1957, Chapter III.
- N. Chavdarov, *The generic irreducibility of the numerator of the zeta function in a family
  of curves with large monodromy*, Duke Math. J. 87 (1997), no. 1, 151–180.
-/

public section

open Matrix Polynomial TauCeti

namespace PaperLib.Matrix

section Similitude

/-- A matrix $A \in M_{2l}(R)$ is a symplectic similitude with multiplier $\gamma \in R$ if
$A J A^{\mathsf{T}} = \gamma J$. -/
def IsSymplecticSimilitude (l : Type*) [Fintype l] [DecidableEq l] (R : Type*) [CommRing R]
    (γ : R) (A : _root_.Matrix (l ⊕ l) (l ⊕ l) R) : Prop :=
  A * _root_.Matrix.J l R * Aᵀ = γ • _root_.Matrix.J l R

/-- The general symplectic group $\mathrm{GSp}(2l, R) \le \mathrm{GL}_{2l}(R)$ of invertible
symplectic similitudes. -/
def GLGeneralSymplectic (l : Type*) [Fintype l] [DecidableEq l] (R : Type*) [CommRing R] :
    Subgroup (GL (l ⊕ l) R) where
  carrier := {M | ∃ γ : Rˣ, IsSymplecticSimilitude l R (γ : R) M}
  one_mem' := ⟨1, by simp [IsSymplecticSimilitude]⟩
  mul_mem' := by
    rintro A B ⟨γ₁, hA⟩ ⟨γ₂, hB⟩
    refine ⟨γ₁ * γ₂, ?_⟩
    dsimp only [IsSymplecticSimilitude] at hA hB ⊢
    rw [Units.val_mul, Matrix.transpose_mul, Units.val_mul, mul_smul]
    calc (A : _root_.Matrix _ _ R) * (B : _root_.Matrix _ _ R) * _root_.Matrix.J l R *
          ((B : _root_.Matrix _ _ R)ᵀ * (A : _root_.Matrix _ _ R)ᵀ)
        = (A : _root_.Matrix _ _ R) *
            ((B : _root_.Matrix _ _ R) * _root_.Matrix.J l R * (B : _root_.Matrix _ _ R)ᵀ) *
            (A : _root_.Matrix _ _ R)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (A : _root_.Matrix _ _ R) * ((γ₂ : R) • _root_.Matrix.J l R) *
            (A : _root_.Matrix _ _ R)ᵀ := by rw [hB]
      _ = (γ₂ : R) • ((A : _root_.Matrix _ _ R) * _root_.Matrix.J l R *
            (A : _root_.Matrix _ _ R)ᵀ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (γ₂ : R) • ((γ₁ : R) • _root_.Matrix.J l R) := by rw [hA]
      _ = (γ₁ : R) • ((γ₂ : R) • _root_.Matrix.J l R) := by
          rw [smul_smul, smul_smul, mul_comm]
  inv_mem' := by
    rintro A ⟨γ, hA⟩
    refine ⟨γ⁻¹, ?_⟩
    dsimp only [IsSymplecticSimilitude] at hA ⊢
    have hmul : ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix (l ⊕ l) (l ⊕ l) R) *
        (A : _root_.Matrix (l ⊕ l) (l ⊕ l) R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hmulT : (A : _root_.Matrix (l ⊕ l) (l ⊕ l) R)ᵀ *
        ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix (l ⊕ l) (l ⊕ l) R)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    calc ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R) * _root_.Matrix.J l R *
          ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R)ᵀ
        = ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R) *
            (((γ⁻¹ : Rˣ) : R) • ((γ : R) • _root_.Matrix.J l R)) *
            ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R)ᵀ := by
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = ((γ⁻¹ : Rˣ) : R) •
            (((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R) *
              ((A : _root_.Matrix _ _ R) * _root_.Matrix.J l R * (A : _root_.Matrix _ _ R)ᵀ) *
              ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R)ᵀ) := by
          rw [← hA, Matrix.mul_smul, Matrix.smul_mul]
      _ = ((γ⁻¹ : Rˣ) : R) •
            ((((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R) * (A : _root_.Matrix _ _ R)) *
              _root_.Matrix.J l R *
              ((A : _root_.Matrix _ _ R)ᵀ *
                ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R)ᵀ)) := by
          simp only [Matrix.mul_assoc]
      _ = ((γ⁻¹ : Rˣ) : R) • _root_.Matrix.J l R := by
          rw [hmul, hmulT, Matrix.one_mul, Matrix.mul_one]

namespace GLGeneralSymplectic

section

variable {l : Type*} [Fintype l] [DecidableEq l] {R : Type*} [CommRing R]

theorem mem_iff {M : GL (l ⊕ l) R} :
    M ∈ GLGeneralSymplectic l R ↔ ∃ γ : Rˣ, IsSymplecticSimilitude l R (γ : R) M :=
  Iff.rfl

private theorem mul_J_transpose_implies_transpose_J_mul {A : GL (l ⊕ l) R} {γ : Rˣ}
    (hA : (A : _root_.Matrix _ _ R) * _root_.Matrix.J l R * (A : _root_.Matrix _ _ R)ᵀ =
      (γ : R) • _root_.Matrix.J l R) :
    (A : _root_.Matrix _ _ R)ᵀ * _root_.Matrix.J l R * (A : _root_.Matrix _ _ R) =
      (γ : R) • _root_.Matrix.J l R := by
  have hmul : (A : _root_.Matrix _ _ R) *
      (((γ⁻¹ : Rˣ) : R) • (_root_.Matrix.J l R * (A : _root_.Matrix _ _ R)ᵀ *
        (-_root_.Matrix.J l R))) = 1 := by
    calc (A : _root_.Matrix _ _ R) *
          (((γ⁻¹ : Rˣ) : R) • (_root_.Matrix.J l R * (A : _root_.Matrix _ _ R)ᵀ *
            (-_root_.Matrix.J l R)))
        = ((γ⁻¹ : Rˣ) : R) •
            (((A : _root_.Matrix _ _ R) * _root_.Matrix.J l R *
              (A : _root_.Matrix _ _ R)ᵀ) * (-_root_.Matrix.J l R)) := by
          simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = ((γ⁻¹ : Rˣ) : R) •
            (((γ : R) • _root_.Matrix.J l R) * (-_root_.Matrix.J l R)) := by rw [hA]
      _ = ((γ⁻¹ : Rˣ) : R) • ((γ : R) • (_root_.Matrix.J l R * (-_root_.Matrix.J l R))) := by
          rw [Matrix.smul_mul]
      _ = 1 := by
          rw [Matrix.J_mul_neg_J, smul_smul, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, one_smul]
  have hleft : ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix (l ⊕ l) (l ⊕ l) R) *
      (A : _root_.Matrix (l ⊕ l) (l ⊕ l) R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have heq : ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R) =
      ((γ⁻¹ : Rˣ) : R) • (_root_.Matrix.J l R * (A : _root_.Matrix _ _ R)ᵀ *
        (-_root_.Matrix.J l R)) := by
    calc ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R)
        = ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R) * 1 := (Matrix.mul_one _).symm
      _ = ((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R) *
            ((A : _root_.Matrix _ _ R) *
              (((γ⁻¹ : Rˣ) : R) • (_root_.Matrix.J l R * (A : _root_.Matrix _ _ R)ᵀ *
                (-_root_.Matrix.J l R)))) := by rw [hmul]
      _ = (((A⁻¹ : GL (l ⊕ l) R) : _root_.Matrix _ _ R) * (A : _root_.Matrix _ _ R)) *
            (((γ⁻¹ : Rˣ) : R) • (_root_.Matrix.J l R * (A : _root_.Matrix _ _ R)ᵀ *
              (-_root_.Matrix.J l R))) := (Matrix.mul_assoc _ _ _).symm
      _ = ((γ⁻¹ : Rˣ) : R) • (_root_.Matrix.J l R * (A : _root_.Matrix _ _ R)ᵀ *
            (-_root_.Matrix.J l R)) := by rw [hleft, Matrix.one_mul]
  have hinv : (((γ⁻¹ : Rˣ) : R) • (_root_.Matrix.J l R * (A : _root_.Matrix _ _ R)ᵀ *
      (-_root_.Matrix.J l R))) * (A : _root_.Matrix _ _ R) = 1 := by
    rw [← heq, hleft]
  have h1 : ((γ : R) • (1 : _root_.Matrix (l ⊕ l) (l ⊕ l) R)) *
      ((((γ⁻¹ : Rˣ) : R) • (_root_.Matrix.J l R * (A : _root_.Matrix _ _ R)ᵀ *
        (-_root_.Matrix.J l R))) * (A : _root_.Matrix _ _ R)) = (γ : R) • 1 := by
    rw [hinv, Matrix.mul_one]
  have h2 : _root_.Matrix.J l R * (A : _root_.Matrix _ _ R)ᵀ * (-_root_.Matrix.J l R) *
      (A : _root_.Matrix _ _ R) = (γ : R) • 1 := by
    simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul,
      Matrix.mul_assoc] using h1
  have h3 := congrArg (fun X ↦ (-_root_.Matrix.J l R) * X) h2
  have hneg : -((A : _root_.Matrix _ _ R)ᵀ * _root_.Matrix.J l R * (A : _root_.Matrix _ _ R)) =
      -((γ : R) • _root_.Matrix.J l R) := by
    calc -((A : _root_.Matrix _ _ R)ᵀ * _root_.Matrix.J l R * (A : _root_.Matrix _ _ R))
        = (A : _root_.Matrix _ _ R)ᵀ * (-_root_.Matrix.J l R) * (A : _root_.Matrix _ _ R) := by
          simp
      _ = ((-_root_.Matrix.J l R) * _root_.Matrix.J l R) * (A : _root_.Matrix _ _ R)ᵀ *
            (-_root_.Matrix.J l R) * (A : _root_.Matrix _ _ R) := by
          rw [Matrix.neg_J_mul_J, Matrix.one_mul]
      _ = (-_root_.Matrix.J l R) *
            (_root_.Matrix.J l R * (A : _root_.Matrix _ _ R)ᵀ * (-_root_.Matrix.J l R) *
              (A : _root_.Matrix _ _ R)) := by
          simp only [Matrix.mul_assoc]
      _ = (-_root_.Matrix.J l R) * ((γ : R) • 1) := h3
      _ = -((γ : R) • _root_.Matrix.J l R) := by
          rw [Matrix.mul_smul, Matrix.mul_one, smul_neg]
  exact neg_injective hneg

/-- Transpose-form characterization of `IsSymplecticSimilitude` for invertible matrices:
$A J A^{\mathsf{T}} = \gamma J \iff A^{\mathsf{T}} J A = \gamma J$. -/
theorem isSymplecticSimilitude_iff_transpose {A : GL (l ⊕ l) R} {γ : Rˣ} :
    IsSymplecticSimilitude l R (γ : R) (A : _root_.Matrix _ _ R) ↔
      (A : _root_.Matrix _ _ R)ᵀ * _root_.Matrix.J l R * (A : _root_.Matrix _ _ R) =
        (γ : R) • _root_.Matrix.J l R := by
  constructor
  · exact mul_J_transpose_implies_transpose_J_mul
  · intro hT
    have hinv : IsUnit ((A : _root_.Matrix (l ⊕ l) (l ⊕ l) R)ᵀ) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr
        (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit)
    let At : GL (l ⊕ l) R := hinv.unit
    have hAt : (At : _root_.Matrix (l ⊕ l) (l ⊕ l) R) = (A : _root_.Matrix (l ⊕ l) (l ⊕ l) R)ᵀ :=
      IsUnit.unit_spec _
    have hres := mul_J_transpose_implies_transpose_J_mul (A := At) (γ := γ) (by
      rw [hAt, Matrix.transpose_transpose]; exact hT)
    rwa [hAt, Matrix.transpose_transpose] at hres

omit [Fintype l] in
/-- Uniqueness of the symplectic multiplier when `l` is nonempty. -/
private theorem eq_of_smul_J_eq [Nonempty l] {γ₁ γ₂ : R}
    (h : γ₁ • _root_.Matrix.J l R = γ₂ • _root_.Matrix.J l R) : γ₁ = γ₂ := by
  obtain ⟨i₀⟩ := ‹Nonempty l›
  have hEntry := congrFun (congrFun h (Sum.inr i₀)) (Sum.inl i₀)
  simpa [Matrix.J] using hEntry

end

/-- The multiplier homomorphism $\mu : \mathrm{GSp}(2l, R) \to R^\times$. -/
noncomputable def multiplier (l : Type*) [Fintype l] [DecidableEq l] [Nonempty l]
    (R : Type*) [CommRing R] : GLGeneralSymplectic l R →* Rˣ where
  toFun A := (mem_iff.mp A.2).choose
  map_one' := by
    apply Units.ext
    set γ1 := (mem_iff.mp (1 : GLGeneralSymplectic l R).2).choose
    have hc : (((1 : GLGeneralSymplectic l R) : GL (l ⊕ l) R) : _root_.Matrix _ _ R) *
        _root_.Matrix.J l R *
        (((1 : GLGeneralSymplectic l R) : GL (l ⊕ l) R) : _root_.Matrix _ _ R)ᵀ =
        (γ1 : R) • _root_.Matrix.J l R :=
      (mem_iff.mp (1 : GLGeneralSymplectic l R).2).choose_spec
    have h1 : (γ1 : R) • _root_.Matrix.J l R = (1 : R) • _root_.Matrix.J l R := by
      rw [one_smul, ← hc,
        show (((1 : GLGeneralSymplectic l R) : GL (l ⊕ l) R) : _root_.Matrix (l ⊕ l) (l ⊕ l) R) = 1
          from rfl,
        Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    exact eq_of_smul_J_eq h1
  map_mul' A B := by
    apply Units.ext
    set γA := (mem_iff.mp A.2).choose
    set γB := (mem_iff.mp B.2).choose
    set γAB := (mem_iff.mp (A * B).2).choose
    have hAB : (((A * B : GLGeneralSymplectic l R) : GL (l ⊕ l) R) : _root_.Matrix _ _ R) *
        _root_.Matrix.J l R *
        (((A * B : GLGeneralSymplectic l R) : GL (l ⊕ l) R) : _root_.Matrix _ _ R)ᵀ =
        (γAB : R) • _root_.Matrix.J l R := (mem_iff.mp (A * B).2).choose_spec
    have hA : (A.1 : _root_.Matrix _ _ R) * _root_.Matrix.J l R * (A.1 : _root_.Matrix _ _ R)ᵀ =
        (γA : R) • _root_.Matrix.J l R := (mem_iff.mp A.2).choose_spec
    have hB : (B.1 : _root_.Matrix _ _ R) * _root_.Matrix.J l R * (B.1 : _root_.Matrix _ _ R)ᵀ =
        (γB : R) • _root_.Matrix.J l R := (mem_iff.mp B.2).choose_spec
    have hmul : ((γA * γB : Rˣ) : R) • _root_.Matrix.J l R =
        (γAB : R) • _root_.Matrix.J l R := by
      rw [Units.val_mul, mul_smul]
      have hmul_mat :
          (((A * B : GLGeneralSymplectic l R) : GL (l ⊕ l) R) : _root_.Matrix (l ⊕ l) (l ⊕ l) R) =
            (A.1 : _root_.Matrix (l ⊕ l) (l ⊕ l) R) * (B.1 : _root_.Matrix (l ⊕ l) (l ⊕ l) R) :=
        rfl
      rw [← hAB, hmul_mat, Matrix.transpose_mul]
      calc (γA : R) • ((γB : R) • _root_.Matrix.J l R)
          = (γB : R) • ((γA : R) • _root_.Matrix.J l R) := by
            rw [smul_smul, smul_smul, mul_comm]
        _ = (γB : R) • ((A.1 : _root_.Matrix _ _ R) * _root_.Matrix.J l R *
              (A.1 : _root_.Matrix _ _ R)ᵀ) := by rw [hA]
        _ = (A.1 : _root_.Matrix _ _ R) * ((γB : R) • _root_.Matrix.J l R) *
              (A.1 : _root_.Matrix _ _ R)ᵀ := by simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = (A.1 : _root_.Matrix _ _ R) *
              ((B.1 : _root_.Matrix _ _ R) * _root_.Matrix.J l R * (B.1 : _root_.Matrix _ _ R)ᵀ) *
              (A.1 : _root_.Matrix _ _ R)ᵀ := by rw [hB]
        _ = (A.1 : _root_.Matrix _ _ R) * (B.1 : _root_.Matrix _ _ R) * _root_.Matrix.J l R *
              ((B.1 : _root_.Matrix _ _ R)ᵀ * (A.1 : _root_.Matrix _ _ R)ᵀ) := by
            simp only [Matrix.mul_assoc]
    exact (eq_of_smul_J_eq hmul).symm

/-- The Siegel section $\sigma : R^\times \to \mathrm{GSp}(2l, R)$ sending $\gamma$ to the
block-diagonal matrix $\mathrm{diag}(\gamma I, I)$. -/
def siegelSection (l : Type*) [Fintype l] [DecidableEq l] (R : Type*) [CommRing R] :
    Rˣ →* GLGeneralSymplectic l R where
  toFun γ :=
    let M : _root_.Matrix (l ⊕ l) (l ⊕ l) R := Matrix.fromBlocks ((γ : R) • 1) 0 0 1
    let Minv : _root_.Matrix (l ⊕ l) (l ⊕ l) R := Matrix.fromBlocks (((γ⁻¹ : Rˣ) : R) • 1) 0 0 1
    let u : GL (l ⊕ l) R :=
      ⟨M, Minv, by
        simp [M, Minv, Matrix.fromBlocks_multiply, smul_smul, ← Units.val_mul],
        by
        simp [M, Minv, Matrix.fromBlocks_multiply, smul_smul, ← Units.val_mul]⟩
    ⟨u, ⟨γ, by
      dsimp only [IsSymplecticSimilitude, u, M, Matrix.J]
      simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]⟩⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    change Matrix.fromBlocks ((1 : R) • (1 : _root_.Matrix l l R)) 0 0 1 = 1
    rw [one_smul, Matrix.fromBlocks_one]
  map_mul' γ₁ γ₂ := by
    apply Subtype.ext; apply Units.ext
    change Matrix.fromBlocks (((γ₁ * γ₂ : Rˣ) : R) • (1 : _root_.Matrix l l R)) 0 0 1 =
      Matrix.fromBlocks ((γ₁ : R) • 1) 0 0 1 * Matrix.fromBlocks ((γ₂ : R) • 1) 0 0 1
    simp [Matrix.fromBlocks_multiply, smul_smul, Units.val_mul, mul_comm]

section

variable {l : Type*} [Fintype l] [DecidableEq l] {R : Type*} [CommRing R]

/-- Characterization of `multiplier l R A = γ` via $A J A^{\mathsf{T}} = \gamma J$. -/
theorem multiplier_eq_iff [Nonempty l] {A : GLGeneralSymplectic l R} {γ : Rˣ} :
    multiplier l R A = γ ↔
      IsSymplecticSimilitude l R (γ : R) ((A : GL (l ⊕ l) R) : _root_.Matrix _ _ R) := by
  constructor
  · rintro rfl
    exact A.2.choose_spec
  · intro hγ
    apply Units.ext
    have hA := A.2.choose_spec
    dsimp only [IsSymplecticSimilitude] at hA hγ
    exact eq_of_smul_J_eq (hA.symm.trans hγ)

/-- Transpose characterization of `multiplier l R A = γ`: $A^{\mathsf{T}} J A = \gamma J$. -/
theorem multiplier_eq_iff' [Nonempty l] {A : GLGeneralSymplectic l R} {γ : Rˣ} :
    multiplier l R A = γ ↔
      ((A : GL (l ⊕ l) R) : _root_.Matrix _ _ R)ᵀ * _root_.Matrix.J l R *
        ((A : GL (l ⊕ l) R) : _root_.Matrix _ _ R) = (γ : R) • _root_.Matrix.J l R :=
  multiplier_eq_iff.trans isSymplecticSimilitude_iff_transpose

/-- Every symplectic matrix lies in `GLGeneralSymplectic l R` with multiplier `1`. -/
theorem le_of_GLSymplectic : TauCeti.GLSymplectic l R ≤ GLGeneralSymplectic l R := by
  intro M hM
  exact ⟨1, by simpa [IsSymplecticSimilitude] using (TauCeti.GLSymplectic.mem_iff.mp hM)⟩

/-- A general symplectic matrix belongs to `TauCeti.GLSymplectic l R` iff its multiplier is `1`. -/
theorem mem_GLSymplectic_iff_multiplier_eq_one [Nonempty l] {A : GLGeneralSymplectic l R} :
    (A : GL (l ⊕ l) R) ∈ TauCeti.GLSymplectic l R ↔ multiplier l R A = 1 := by
  rw [TauCeti.GLSymplectic.mem_iff, multiplier_eq_iff, IsSymplecticSimilitude,
    Units.val_one, one_smul]

@[simp]
theorem coe_siegelSection (γ : Rˣ) :
    ((siegelSection l R γ : GL (l ⊕ l) R) : _root_.Matrix (l ⊕ l) (l ⊕ l) R) =
      Matrix.fromBlocks ((γ : R) • 1) 0 0 1 := by
  rw [siegelSection]; rfl

@[simp]
theorem multiplier_siegelSection [Nonempty l] (γ : Rˣ) :
    multiplier l R (siegelSection l R γ) = γ := by
  rw [multiplier_eq_iff, IsSymplecticSimilitude, coe_siegelSection]
  simp [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_smul]

/-- Dividing a symplectic similitude on the left by `siegelSection (multiplier A)` lands in
`TauCeti.GLSymplectic l R`. -/
theorem siegelSection_inv_mul_mem_GLSymplectic [Nonempty l] (A : GLGeneralSymplectic l R) :
    (((siegelSection l R (multiplier l R A))⁻¹ * A : GLGeneralSymplectic l R) : GL (l ⊕ l) R) ∈
      TauCeti.GLSymplectic l R := by
  rw [mem_GLSymplectic_iff_multiplier_eq_one, map_mul, map_inv, multiplier_siegelSection,
    inv_mul_cancel]

/-- Factorization uniqueness for `A = siegelSection v * N`. -/
theorem siegelSection_mul_inclusion_eq_iff [Nonempty l] {v : Rˣ}
    {N : TauCeti.GLSymplectic l R} {A : GLGeneralSymplectic l R} :
    siegelSection l R v * Subgroup.inclusion le_of_GLSymplectic N = A ↔
      multiplier l R A = v ∧
        (((siegelSection l R (multiplier l R A))⁻¹ * A : GLGeneralSymplectic l R) :
          GL (l ⊕ l) R) = N := by
  constructor
  · rintro rfl
    have hmul : multiplier l R (siegelSection l R v * Subgroup.inclusion le_of_GLSymplectic N) =
        v := by
      rw [map_mul, multiplier_siegelSection,
        mem_GLSymplectic_iff_multiplier_eq_one.mp N.2, mul_one]
    refine ⟨hmul, ?_⟩
    rw [hmul, inv_mul_cancel_left]
    rfl
  · rintro ⟨rfl, hN⟩
    have hsub : (siegelSection l R (multiplier l R A))⁻¹ * A =
        Subgroup.inclusion le_of_GLSymplectic N := Subtype.ext hN
    rw [← hsub, mul_inv_cancel_left]

/-- Determinant formula for symplectic similitudes: $\det(A) = \mu(A)^{|l|}$. -/
theorem det_eq_pow [Nonempty l] (A : GLGeneralSymplectic l R) :
    ((A : GL (l ⊕ l) R) : _root_.Matrix (l ⊕ l) (l ⊕ l) R).det =
      (multiplier l R A : R) ^ Fintype.card l := by
  let N : TauCeti.GLSymplectic l R :=
    ⟨(((siegelSection l R (multiplier l R A))⁻¹ * A : GLGeneralSymplectic l R) : GL (l ⊕ l) R),
      siegelSection_inv_mul_mem_GLSymplectic A⟩
  have hfac : siegelSection l R (multiplier l R A) * Subgroup.inclusion le_of_GLSymplectic N = A :=
    siegelSection_mul_inclusion_eq_iff.mpr ⟨rfl, rfl⟩
  have hmat : ((A : GL (l ⊕ l) R) : _root_.Matrix (l ⊕ l) (l ⊕ l) R) =
      ((siegelSection l R (multiplier l R A) : GL (l ⊕ l) R) : _root_.Matrix (l ⊕ l) (l ⊕ l) R) *
        ((N : GL (l ⊕ l) R) : _root_.Matrix (l ⊕ l) (l ⊕ l) R) :=
    congrArg (fun X : GLGeneralSymplectic l R ↦ X.1.1) hfac.symm
  rw [hmat, Matrix.det_mul, coe_siegelSection, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one, Matrix.det_smul, Matrix.det_one, mul_one]
  have hN : ((N : GL (l ⊕ l) R) : _root_.Matrix (l ⊕ l) (l ⊕ l) R).det = 1 :=
    _root_.SymplecticGroup.det_eq_one (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp N.2)
  rw [hN, mul_one]

end

end GLGeneralSymplectic

end Similitude

/-! ### Multiplier Fibers and Cardinalities -/

section MultiplierFiber

/-- The multiplier fiber $\mathrm{GSp}(2r, K)^\gamma = \mu^{-1}(\{\gamma\})$ of symplectic
similitudes with multiplier $\gamma \in K^\times$. -/
def gspMultiplierFiber (r : ℕ) [NeZero r] (K : Type*) [CommRing K] (γ : Kˣ) :
    Set (GLGeneralSymplectic (Fin r) K) :=
  {A | GLGeneralSymplectic.multiplier (Fin r) K A = γ}

@[simp]
theorem mem_gspMultiplierFiber_iff {r : ℕ} [NeZero r] {K : Type*} [CommRing K] {γ : Kˣ}
    {A : GLGeneralSymplectic (Fin r) K} :
    A ∈ gspMultiplierFiber r K γ ↔ GLGeneralSymplectic.multiplier (Fin r) K A = γ :=
  Iff.rfl

/-- Membership in `gspMultiplierFiber r K γ` is equivalent to the matrix similitude equation
$A J A^{\mathsf{T}} = \gamma \cdot J$. -/
theorem mem_gspMultiplierFiber_iff_isSymplecticSimilitude {r : ℕ} [NeZero r] {K : Type*}
    [CommRing K] {γ : Kˣ} {A : GLGeneralSymplectic (Fin r) K} :
    A ∈ gspMultiplierFiber r K γ ↔
      IsSymplecticSimilitude (Fin r) K (γ : K)
        ((A : GL (Fin r ⊕ Fin r) K) : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K) :=
  GLGeneralSymplectic.multiplier_eq_iff

/-- Explicit bijection between $\mathrm{GSp}(2r, K)^\gamma$ and `TauCeti.GLSymplectic (Fin r) K`
via left translation by `siegelSection (Fin r) K γ`. -/
def gspMultiplierFiberEquivGLSymplectic (r : ℕ) [NeZero r] (K : Type*) [CommRing K] (γ : Kˣ) :
    ↥(gspMultiplierFiber r K γ) ≃ ↥(TauCeti.GLSymplectic (Fin r) K) where
  toFun A :=
    ⟨(((GLGeneralSymplectic.siegelSection (Fin r) K γ)⁻¹ * A.1 :
        GLGeneralSymplectic (Fin r) K) : GL (Fin r ⊕ Fin r) K), by
      have h := GLGeneralSymplectic.siegelSection_inv_mul_mem_GLSymplectic A.1
      rwa [mem_gspMultiplierFiber_iff.mp A.2] at h⟩
  invFun N :=
    ⟨GLGeneralSymplectic.siegelSection (Fin r) K γ *
        Subgroup.inclusion GLGeneralSymplectic.le_of_GLSymplectic N, by
      rw [mem_gspMultiplierFiber_iff, map_mul, GLGeneralSymplectic.multiplier_siegelSection,
        GLGeneralSymplectic.mem_GLSymplectic_iff_multiplier_eq_one.mp N.2, mul_one]⟩
  left_inv A := by
    ext1
    exact mul_inv_cancel_left (GLGeneralSymplectic.siegelSection (Fin r) K γ) A.1
  right_inv N := by
    apply Subtype.ext
    have h := inv_mul_cancel_left (GLGeneralSymplectic.siegelSection (Fin r) K γ)
      (Subgroup.inclusion GLGeneralSymplectic.le_of_GLSymplectic N)
    exact congrArg
      (Subtype.val : ↥(GLGeneralSymplectic (Fin r) K) → GL (Fin r ⊕ Fin r) K) h

@[simp]
theorem coe_gspMultiplierFiberEquivGLSymplectic_symm {r : ℕ} [NeZero r] {K : Type*} [CommRing K]
    (γ : Kˣ) (N : TauCeti.GLSymplectic (Fin r) K) :
    ((gspMultiplierFiberEquivGLSymplectic r K γ).symm N : GLGeneralSymplectic (Fin r) K) =
      GLGeneralSymplectic.siegelSection (Fin r) K γ *
        Subgroup.inclusion GLGeneralSymplectic.le_of_GLSymplectic N := by
  rw [gspMultiplierFiberEquivGLSymplectic]; rfl

/-- Explicit bijection between $\mathrm{GSp}(2r, K)^\gamma$ and
`Matrix.symplecticGroup (Fin r) K`. -/
def gspMultiplierFiberEquivSymplecticGroup (r : ℕ) [NeZero r] (K : Type*) [CommRing K] (γ : Kˣ) :
    ↥(gspMultiplierFiber r K γ) ≃ ↥(_root_.Matrix.symplecticGroup (Fin r) K) :=
  (gspMultiplierFiberEquivGLSymplectic r K γ).trans
    (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin r) K).toEquiv

/-- Every multiplier fiber $\mathrm{GSp}(2r, K)^\gamma$ has the same cardinality as
$\mathrm{Sp}(2r, K)$. -/
theorem natCard_gspMultiplierFiber_eq_natCard_symplecticGroup {r : ℕ} [NeZero r] {K : Type*}
    [CommRing K] (γ : Kˣ) :
    Nat.card ↥(gspMultiplierFiber r K γ) =
      Nat.card ↥(_root_.Matrix.symplecticGroup (Fin r) K) :=
  Nat.card_congr (gspMultiplierFiberEquivSymplecticGroup r K γ)

/-- Explicit semidirect decomposition bijection
$\mathrm{GSp}(2r, K) \simeq K^\times \times \mathrm{Sp}(2r, K)$. -/
noncomputable def gspEquivUnitsProdGLSymplectic (r : ℕ) [NeZero r] (K : Type*) [CommRing K] :
    ↥(GLGeneralSymplectic (Fin r) K) ≃ Kˣ × ↥(TauCeti.GLSymplectic (Fin r) K) where
  toFun M :=
    (GLGeneralSymplectic.multiplier (Fin r) K M,
      ⟨(((GLGeneralSymplectic.siegelSection (Fin r) K
          (GLGeneralSymplectic.multiplier (Fin r) K M))⁻¹ * M :
            GLGeneralSymplectic (Fin r) K) : GL (Fin r ⊕ Fin r) K),
        GLGeneralSymplectic.siegelSection_inv_mul_mem_GLSymplectic M⟩)
  invFun p :=
    GLGeneralSymplectic.siegelSection (Fin r) K p.1 *
      Subgroup.inclusion GLGeneralSymplectic.le_of_GLSymplectic p.2
  left_inv M :=
    GLGeneralSymplectic.siegelSection_mul_inclusion_eq_iff.mpr ⟨rfl, rfl⟩
  right_inv := fun ⟨v, N⟩ ↦ by
    have h :=
      (GLGeneralSymplectic.siegelSection_mul_inclusion_eq_iff (v := v) (N := N)).mp rfl
    exact Prod.ext h.1 (Subtype.ext h.2)

/-- Over a finite field $F$, every multiplier fiber $\mathrm{GSp}(2r, F)^\gamma$ has cardinality
`SymplecticGroup.symplecticGroupOrder (Fintype.card F) r`. -/
theorem natCard_gspMultiplierFiber {F : Type*} [Field F] [Fintype F] (r : ℕ) [NeZero r]
    (γ : Fˣ) :
    Nat.card ↥(gspMultiplierFiber r F γ) =
      SymplecticGroup.symplecticGroupOrder (Fintype.card F) r := by
  rw [natCard_gspMultiplierFiber_eq_natCard_symplecticGroup, SymplecticGroup.natCard_eq]

/-- Over a finite field $F$, the general symplectic group $\mathrm{GSp}(2r, F)$ has cardinality
$(|F| - 1) \cdot \#\mathrm{Sp}(2r, F)$. -/
theorem natCard_GLGeneralSymplectic {F : Type*} [Field F] [Fintype F] (r : ℕ) [NeZero r] :
    Nat.card ↥(GLGeneralSymplectic (Fin r) F) =
      (Fintype.card F - 1) * SymplecticGroup.symplecticGroupOrder (Fintype.card F) r := by
  classical
  have heq : Nat.card ↥(GLGeneralSymplectic (Fin r) F) =
      Nat.card Fˣ * Nat.card ↥(_root_.Matrix.symplecticGroup (Fin r) F) := by
    rw [Nat.card_congr (gspEquivUnitsProdGLSymplectic r F), Nat.card_prod,
      Nat.card_congr (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin r) F).toEquiv]
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_units, SymplecticGroup.natCard_eq]

end MultiplierFiber

/-! ### Reversed Characteristic Polynomial and $\gamma$-Reciprocal Polynomials -/

section ReciprocalPolys

/-- The reversed characteristic polynomial $\det(I - T A) \in R[T]$ of a square matrix $A$. -/
noncomputable def revCharpoly {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (A : _root_.Matrix n n R) : R[X] :=
  _root_.Matrix.det ((1 : _root_.Matrix n n R[X]) - (Polynomial.X : R[X]) • A.map Polynomial.C)

/-- The constant coefficient of `revCharpoly A` is `1`. -/
@[simp]
theorem revCharpoly_coeff_zero {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (A : _root_.Matrix n n R) : (revCharpoly A).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, revCharpoly]
  have hev : Polynomial.eval (0 : R)
        (_root_.Matrix.det ((1 : _root_.Matrix n n R[X]) -
          (Polynomial.X : R[X]) • A.map Polynomial.C)) =
      _root_.Matrix.det (((1 : _root_.Matrix n n R[X]) -
          (Polynomial.X : R[X]) • A.map Polynomial.C).map
        (Polynomial.evalRingHom (0 : R))) := by
    change (Polynomial.evalRingHom (0 : R)) _ = _
    exact RingHom.map_det (Polynomial.evalRingHom (0 : R))
      ((1 : _root_.Matrix n n R[X]) - (Polynomial.X : R[X]) • A.map Polynomial.C)
  rw [hev]
  have h1 : ((1 : _root_.Matrix n n R[X]) - (Polynomial.X : R[X]) • A.map Polynomial.C).map
      (Polynomial.evalRingHom (0 : R)) = (1 : _root_.Matrix n n R) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom]
    split_ifs <;> simp
  rw [h1, Matrix.det_one]

/-- Every coefficient of `revCharpoly A` above `Fintype.card n` vanishes. -/
theorem revCharpoly_coeff_eq_zero_of_gt {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (A : _root_.Matrix n n R) {k : ℕ} (hk : Fintype.card n < k) :
    (revCharpoly A).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt ?_ hk
  rw [revCharpoly, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i : n, (((1 : _root_.Matrix n n R[X]) - (Polynomial.X : R[X]) • A.map Polynomial.C)
          (σ i) i).natDegree
      ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ ↦ by
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · by_cases h : σ i = i <;> simp [Matrix.one_apply, h]
        · exact (Polynomial.natDegree_mul_le).trans (by
            simpa [Polynomial.natDegree_C] using Polynomial.natDegree_X_le)
    _ = Fintype.card n := by simp

/-- Reversed characteristic polynomials are invariant under conjugation. -/
theorem revCharpoly_conj {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (P : GL n R) (A : _root_.Matrix n n R) :
    revCharpoly ((P : _root_.Matrix n n R) * A * ((P⁻¹ : GL n R) : _root_.Matrix n n R)) =
      revCharpoly A := by
  dsimp only [revCharpoly]
  have hP : ((P : _root_.Matrix n n R).map Polynomial.C) *
      (((P⁻¹ : GL n R) : _root_.Matrix n n R).map Polynomial.C) = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.map_one (f := Polynomial.C) (map_zero _) (map_one _)]
  have hP' : (((P⁻¹ : GL n R) : _root_.Matrix n n R).map Polynomial.C) *
      ((P : _root_.Matrix n n R).map Polynomial.C) = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one (f := Polynomial.C) (map_zero _) (map_one _)]
  have hconj : (1 : _root_.Matrix n n R[X]) - (Polynomial.X : R[X]) •
        (((P : _root_.Matrix n n R) * A * ((P⁻¹ : GL n R) : _root_.Matrix n n R)).map
          Polynomial.C) =
      ((P : _root_.Matrix n n R).map Polynomial.C) *
        ((1 : _root_.Matrix n n R[X]) - (Polynomial.X : R[X]) • A.map Polynomial.C) *
        (((P⁻¹ : GL n R) : _root_.Matrix n n R).map Polynomial.C) := by
    simp only [Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, hP, Matrix.mul_assoc]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Matrix.det _), ← mul_assoc,
    ← Matrix.det_mul, hP', Matrix.det_one, one_mul]

/-- Relationship between `revCharpoly` and `Matrix.charpoly`:
for any $m \times m$ matrix $A$ ($m = |n|$) and $i \le m$,
`(A.charpoly).coeff (m - i) = (revCharpoly A).coeff i`. -/
theorem coeff_charpoly_sub_eq_coeff_revCharpoly {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (A : _root_.Matrix n n R) {i : ℕ} (hi : i ≤ Fintype.card n) :
    A.charpoly.coeff (Fintype.card n - i) = (revCharpoly A).coeff i := by
  -- Use `LaurentPolynomial R` to compare `det(T • 1 - A)` and `T^m * det(1 - T⁻¹ • A)`.
  let toL : R[X] →+* LaurentPolynomial R := Polynomial.toLaurent
  let revL : R[X] →+* LaurentPolynomial R :=
    Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1 : ℤ))
  have hmat :
      ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) •
          (1 : _root_.Matrix n n (LaurentPolynomial R))) -
        A.map LaurentPolynomial.C =
      (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) •
        (1 - (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) •
          A.map LaurentPolynomial.C) := by
    rw [smul_sub, smul_smul, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, one_smul]
  have hdet :
      _root_.Matrix.det
          ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) •
              (1 : _root_.Matrix n n (LaurentPolynomial R)) -
            A.map LaurentPolynomial.C) =
        LaurentPolynomial.T (Fintype.card n : ℤ) * revL (revCharpoly A) := by
    have hTpow : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) ^ Fintype.card n =
        LaurentPolynomial.T (Fintype.card n : ℤ) := by
      induction (Fintype.card n) with
      | zero => simp [LaurentPolynomial.T_zero]
      | succ k ih =>
        rw [pow_succ, ih, ← LaurentPolynomial.T_add]
        push_cast; rfl
    rw [hmat, Matrix.det_smul, hTpow]
    congr 1
    dsimp only [revCharpoly, revL]
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      RingHom.mapMatrix_apply, smul_eq_mul, map_sub, Polynomial.coe_eval₂RingHom]
    split_ifs <;> simp
  have hlhs :
      _root_.Matrix.det
          ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) •
              (1 : _root_.Matrix n n (LaurentPolynomial R)) -
            A.map LaurentPolynomial.C) = toL A.charpoly := by
    dsimp only [Matrix.charpoly, Matrix.charmatrix, toL]
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
    by_cases h : a = b <;> simp [h, Polynomial.toLaurent_X]
  rw [hlhs] at hdet
  have hcoeff := congrArg (fun p : LaurentPolynomial R ↦ p.coeff ((Fintype.card n : ℤ) - (i : ℤ)))
    hdet
  have hL : (toL A.charpoly).coeff ((Fintype.card n : ℤ) - (i : ℤ)) =
      A.charpoly.coeff (Fintype.card n - i) := by
    have hcast : ((Fintype.card n - i : ℕ) : ℤ) = (Fintype.card n : ℤ) - (i : ℤ) :=
      Nat.cast_sub hi
    rw [← hcast, LaurentPolynomial.coeff_toLaurent]
    exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _
  have hR : (LaurentPolynomial.T (Fintype.card n : ℤ) * revL (revCharpoly A)).coeff
      ((Fintype.card n : ℤ) - (i : ℤ)) = (revCharpoly A).coeff i := by
    dsimp only [revL]
    have hTneg : ∀ b : ℕ, (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) ^ b =
        LaurentPolynomial.T (-(b : ℤ)) := fun b ↦ by
      rw [LaurentPolynomial.T_pow]; ring_nf
    rw [Polynomial.as_sum_range_C_mul_X_pow (revCharpoly A)]
    simp only [map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X, hTneg, Finset.mul_sum]
    have hterm : ∀ b : ℕ,
        (LaurentPolynomial.T (Fintype.card n : ℤ) : LaurentPolynomial R) *
          (LaurentPolynomial.C ((revCharpoly A).coeff b) * LaurentPolynomial.T (-(b : ℤ))) =
        AddMonoidAlgebra.single ((Fintype.card n : ℤ) - (b : ℤ)) ((revCharpoly A).coeff b) := by
      intro b
      rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T_sub, ← mul_assoc,
        mul_comm (LaurentPolynomial.T _), mul_assoc]
    simp_rw [hterm]
    have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → LaurentPolynomial R) (m : ℤ),
        (∑ x ∈ s, f x).coeff m = ∑ x ∈ s, (f x).coeff m := fun s f m ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    rw [hsum_coeff]
    rw [Finset.sum_eq_single i]
    · rw [AddMonoidAlgebra.coeff_single]
      simp only [Finsupp.single_eq_same, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
        Finset.sum_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_range, Order.lt_add_one_iff, left_eq_ite_iff,
        not_le]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
    · intro b _ hbi
      have hne : (Fintype.card n : ℤ) - (b : ℤ) ≠ (Fintype.card n : ℤ) - (i : ℤ) := by omega
      rw [AddMonoidAlgebra.coeff_single]; simp [hne]
    · intro hi_not
      have hgt : (revCharpoly A).natDegree < i := by
        rw [Finset.mem_range, not_lt] at hi_not
        omega
      rw [AddMonoidAlgebra.coeff_single]
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  rw [hL, hR] at hcoeff
  exact hcoeff

/-- The set $M_r^\gamma \subseteq K[T]$ of $\gamma$-reciprocal polynomials of degree at most $2r$:
$$f(T) = 1 + a_1 T + \dots + a_{2r-1} T^{2r-1} + \gamma^r T^{2r}$$
satisfying $a_0 = 1$, $a_{2r - i} = \gamma^{r - i} a_i$ for $0 \le i \le r$, and $a_k = 0$ for
$k > 2r$. -/
def SymplecticReciprocalPolys (r : ℕ) (K : Type*) [CommRing K] (γ : K) : Set K[X] :=
  {f | f.coeff 0 = 1 ∧
    (∀ i ≤ r, f.coeff (2 * r - i) = γ ^ (r - i) * f.coeff i) ∧
    (∀ k > 2 * r, f.coeff k = 0)}

variable {K : Type*} [CommRing K]

theorem mem_symplecticReciprocalPolys_iff {r : ℕ} {γ : K} {f : K[X]} :
    f ∈ SymplecticReciprocalPolys r K γ ↔
      f.coeff 0 = 1 ∧
        (∀ i ≤ r, f.coeff (2 * r - i) = γ ^ (r - i) * f.coeff i) ∧
        (∀ k > 2 * r, f.coeff k = 0) :=
  Iff.rfl

/-- Every $f \in M_r^\gamma$ has $T^{2r}$-coefficient equal to $\gamma^r$. -/
theorem coeff_two_mul_of_mem_symplecticReciprocalPolys {r : ℕ} {γ : K} {f : K[X]}
    (hf : f ∈ SymplecticReciprocalPolys r K γ) :
    f.coeff (2 * r) = γ ^ r := by
  have h0 := hf.2.1 0 (Nat.zero_le r)
  simp only [Nat.sub_zero, hf.1, mul_one] at h0
  exact h0

/-- **Symplectic reciprocity of `revCharpoly`**: for every $r \ge 1$, $\gamma \in K^\times$, and
$A \in \mathrm{GSp}(2r, K)^\gamma$, $\det(I - T A) \in M_r^\gamma$. -/
theorem revCharpoly_mem_symplecticReciprocalPolys {r : ℕ} [NeZero r] {γ : Kˣ}
    {A : GLGeneralSymplectic (Fin r) K} (hA : A ∈ gspMultiplierFiber r K γ) :
    revCharpoly ((A : GL (Fin r ⊕ Fin r) K) : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K) ∈
      SymplecticReciprocalPolys r K (γ : K) := by
  set M : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K := A.1.1
  have hcard : Fintype.card (Fin r ⊕ Fin r) = 2 * r := by
    simp [two_mul]
  refine ⟨revCharpoly_coeff_zero M, ?_, fun k hk ↦
    revCharpoly_coeff_eq_zero_of_gt M (by rw [hcard]; exact hk)⟩
  -- Prove `(C γ * X) ∘ charpoly M = C (γ^r) * revCharpoly M` from `Mᵀ * J * M = γ • J`.
  have hT : Mᵀ * _root_.Matrix.J (Fin r) K * M = (γ : K) • _root_.Matrix.J (Fin r) K :=
    GLGeneralSymplectic.multiplier_eq_iff'.mp (mem_gspMultiplierFiber_iff.mp hA)
  have hdetM : M.det = (γ : K) ^ r := by
    have hd := GLGeneralSymplectic.det_eq_pow A
    rw [mem_gspMultiplierFiber_iff.mp hA, Fintype.card_fin] at hd
    exact hd
  set Jp : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K[X] :=
    (_root_.Matrix.J (Fin r) K).map Polynomial.C
  set Mp : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K[X] := M.map Polynomial.C
  have hTp : Mpᵀ * Jp * Mp = Polynomial.C (γ : K) • Jp := by
    have hmap := congrArg (Matrix.map · Polynomial.C) hT
    have hsmul : (γ : K) • Jp = Polynomial.C (γ : K) • Jp := by
      ext i j; simp [Polynomial.smul_eq_C_mul]
    rw [← hsmul]
    simpa [Mp, Jp, Matrix.map_mul, Matrix.transpose_map, Matrix.map_smul] using hmap
  have hmatId :
      ((1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K[X]) - (Polynomial.X : K[X]) • Mpᵀ) *
          Jp * Mp =
        Jp * (Mp - (Polynomial.C (γ : K) * Polynomial.X) • 1) := by
    calc ((1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K[X]) -
            (Polynomial.X : K[X]) • Mpᵀ) * Jp * Mp
        = Jp * Mp - (Polynomial.X : K[X]) • (Mpᵀ * Jp * Mp) := by
          rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul]
      _ = Jp * Mp - (Polynomial.X : K[X]) • (Polynomial.C (γ : K) • Jp) := by rw [hTp]
      _ = Jp * Mp - Jp * ((Polynomial.C (γ : K) * Polynomial.X) • 1) := by
          rw [Matrix.mul_smul, Matrix.mul_one, ← mul_smul, mul_comm]
      _ = Jp * (Mp - (Polynomial.C (γ : K) * Polynomial.X) • 1) := by rw [Matrix.mul_sub]
  have hdetId := congrArg Matrix.det hmatId
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul] at hdetId
  have hdetJp : Jp.det = 1 := by
    rw [show Jp = Polynomial.C.mapMatrix (_root_.Matrix.J (Fin r) K) from rfl,
      ← RingHom.map_det, Matrix.det_J, map_one]
  have hdetMp : Mp.det = Polynomial.C ((γ : K) ^ r) := by
    rw [show Mp = Polynomial.C.mapMatrix M from rfl, ← RingHom.map_det, hdetM]
  have hdetT : ((1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K[X]) -
      (Polynomial.X : K[X]) • Mpᵀ).det = revCharpoly M := by
    have h1 : (1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K[X]) -
        (Polynomial.X : K[X]) • Mpᵀ =
        ((1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K[X]) -
          (Polynomial.X : K[X]) • Mp)ᵀ := by
      simp [Matrix.transpose_sub, Matrix.transpose_smul]
    rw [h1, Matrix.det_transpose]; rfl
  rw [hdetJp, hdetMp, hdetT, mul_one, one_mul] at hdetId
  -- Rewrite RHS as `(M.charpoly).comp (C γ * X)`.
  have hcomp :
      (Mp - (Polynomial.C (γ : K) * Polynomial.X) • 1).det =
        M.charpoly.comp (Polynomial.C (γ : K) * Polynomial.X) := by
    have heven : (-1 : K[X]) ^ Fintype.card (Fin r ⊕ Fin r) = 1 := by
      rw [hcard, pow_mul]; norm_num
    have hneg : Mp - (Polynomial.C (γ : K) * Polynomial.X) • 1 =
        -((Polynomial.C (γ : K) * Polynomial.X) • 1 - Mp) := by abel
    rw [hneg, Matrix.det_neg, heven, one_mul]
    have hmap : ((Polynomial.C (γ : K) * Polynomial.X) • 1 - Mp) =
        M.charmatrix.map (Polynomial.compRingHom (Polynomial.C (γ : K) * Polynomial.X)) := by
      refine Matrix.ext fun a b ↦ ?_
      by_cases h : a = b <;> simp [h, Matrix.charmatrix, Mp]
    rw [hmap, show M.charmatrix.map
          (Polynomial.compRingHom (Polynomial.C (γ : K) * Polynomial.X)) =
        (Polynomial.compRingHom (Polynomial.C (γ : K) * Polynomial.X)).mapMatrix M.charmatrix
        from rfl, ← RingHom.map_det]
    rfl
  rw [hcomp] at hdetId
  -- Compare coefficient `2 * r - i` on both sides.
  intro i hi
  have hc := congrArg (fun p : K[X] ↦ p.coeff (2 * r - i)) hdetId
  rw [mul_comm (revCharpoly M), Polynomial.coeff_C_mul] at hc
  have hcomp_coeff :
      (M.charpoly.comp (Polynomial.C (γ : K) * Polynomial.X)).coeff (2 * r - i) =
        (γ : K) ^ (2 * r - i) * M.charpoly.coeff (2 * r - i) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow M.charpoly]
    simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul]
    change (Polynomial.lcoeff K (2 * r - i)) _ = _
    rw [map_sum]
    change (∑ x ∈ Finset.range (M.charpoly.natDegree + 1),
      (Polynomial.C (M.charpoly.coeff x * (γ : K) ^ x) * Polynomial.X ^ x).coeff (2 * r - i)) = _
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (2 * r - i)]
    · simp [mul_comm]
    · intro b _ hbne; simp [hbne.symm]
    · intro hnot
      rw [Finset.mem_range, not_lt] at hnot
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : M.charpoly.natDegree < 2 * r - i)]
  rw [hcomp_coeff] at hc
  have hchar := coeff_charpoly_sub_eq_coeff_revCharpoly M (i := i) (by rw [hcard]; omega)
  rw [hcard] at hchar
  rw [hchar] at hc
  have hpow : (γ : K) ^ (2 * r - i) = (γ : K) ^ r * (γ : K) ^ (r - i) := by
    rw [← pow_add, show r + (r - i) = 2 * r - i by omega]
  rw [hpow, mul_assoc] at hc
  have hcancel : IsUnit ((γ : K) ^ r) := (γ.isUnit).pow r
  exact hcancel.mul_left_cancel hc

/-- The affine coordinates $(a_1, \dots, a_r) \in K^r$ of a $\gamma$-reciprocal polynomial
$f \in M_r^\gamma$. -/
def symplecticReciprocalCoords (r : ℕ) (γ : K) (f : ↥(SymplecticReciprocalPolys r K γ)) :
    Fin r → K :=
  fun j ↦ f.1.coeff (j.1 + 1)

/-- Explicit reconstruction of the $\gamma$-reciprocal polynomial
$$g(T) = 1 + \sum_{i=1}^r y_i T^i + \sum_{i=1}^{r-1} \gamma^{r-i} y_i T^{2r-i} + \gamma^r T^{2r}$$
from a coordinate tuple $y : \mathrm{Fin}\,r \to K$. -/
noncomputable def symplecticReciprocalPolyOfCoords (r : ℕ) (γ : K) (y : Fin r → K) : K[X] :=
  ∑ k ∈ Finset.range (2 * r + 1),
    Polynomial.monomial k
      (if hk0 : k = 0 then 1
       else if hkr : k ≤ r then y ⟨k - 1, by omega⟩
       else if hk2r : k < 2 * r then γ ^ (k - r) * y ⟨2 * r - k - 1, by omega⟩
       else γ ^ r)

@[simp]
theorem coeff_symplecticReciprocalPolyOfCoords (r : ℕ) (γ : K) (y : Fin r → K) (k : ℕ) :
    (symplecticReciprocalPolyOfCoords r γ y).coeff k =
      if k ≤ 2 * r then
        (if hk0 : k = 0 then 1
         else if hkr : k ≤ r then y ⟨k - 1, by omega⟩
         else if hk2r : k < 2 * r then γ ^ (k - r) * y ⟨2 * r - k - 1, by omega⟩
         else γ ^ r)
      else 0 := by
  rw [symplecticReciprocalPolyOfCoords]
  change (Polynomial.lcoeff K k) _ = _
  rw [map_sum]
  change (∑ b ∈ Finset.range (2 * r + 1), (Polynomial.monomial b _).coeff k) = _
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k ≤ 2 * r
  · have hmem : k ∈ Finset.range (2 * r + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk]) (fun hnot ↦ absurd hmem hnot)]
    simp [hk]
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro b hb
      have hb_lt : b < 2 * r + 1 := Finset.mem_range.mp hb
      have hne : b ≠ k := by omega
      simp [hne]

/-- The reconstructed polynomial `symplecticReciprocalPolyOfCoords r γ y` lies in $M_r^\gamma$. -/
theorem symplecticReciprocalPolyOfCoords_mem (r : ℕ) (γ : K) (y : Fin r → K) :
    symplecticReciprocalPolyOfCoords r γ y ∈ SymplecticReciprocalPolys r K γ := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have h2r_not_le : ¬ 2 * r ≤ r := by omega
        have h2r_ne_0 : 2 * r ≠ 0 := by omega
        simp [h2r_ne_0, h2r_not_le]
    · rcases eq_or_lt_of_le hi with rfl | hi_lt
      · have h2 : 2 * i - i = i := by omega
        rw [h2, Nat.sub_self, pow_zero, one_mul]
      · have h2ri_le : 2 * r - i ≤ 2 * r := by omega
        have h2ri_ne_0 : 2 * r - i ≠ 0 := by omega
        have h2ri_not_le : ¬ 2 * r - i ≤ r := by omega
        have h2ri_lt_2r : 2 * r - i < 2 * r := by omega
        have hi_le_2r : i ≤ 2 * r := by omega
        rw [coeff_symplecticReciprocalPolyOfCoords, coeff_symplecticReciprocalPolyOfCoords]
        simp only [h2ri_le, ↓reduceIte, h2ri_ne_0, ↓reduceDIte, h2ri_not_le, h2ri_lt_2r,
          hi_le_2r, hi0, hi]
        have hsub1 : 2 * r - i - r = r - i := by omega
        have hsub2 : 2 * r - (2 * r - i) - 1 = i - 1 := by omega
        congr 1
        · rw [hsub1]
        · congr 1; ext; exact hsub2
  · intro k hk
    have hnot : ¬ k ≤ 2 * r := by omega
    simp [coeff_symplecticReciprocalPolyOfCoords, hnot]

end ReciprocalPolys

section ReciprocalPolysEquiv

/-- Explicit bijection between $M_r^\gamma$ and the affine space $K^r$ (`Fin r → K`). -/
noncomputable def symplecticReciprocalPolysEquiv (r : ℕ) (K : Type*) [CommRing K] (γ : K) :
    ↥(SymplecticReciprocalPolys r K γ) ≃ (Fin r → K) where
  toFun := symplecticReciprocalCoords r γ
  invFun y := ⟨symplecticReciprocalPolyOfCoords r γ y, symplecticReciprocalPolyOfCoords_mem r γ y⟩
  left_inv := fun ⟨f, hf0, hfsym, hfdeg⟩ ↦ by
    ext k
    rw [coeff_symplecticReciprocalPolyOfCoords]
    by_cases hk2r : k ≤ 2 * r
    · by_cases hk0 : k = 0
      · subst hk0; simp [hf0]
      · by_cases hkr : k ≤ r
        · simp only [hk2r, ↓reduceIte, hk0, ↓reduceDIte, hkr, symplecticReciprocalCoords]
          congr 1; omega
        · by_cases hk_lt_2r : k < 2 * r
          · simp only [hk2r, ↓reduceIte, hk0, ↓reduceDIte, hkr, hk_lt_2r,
              symplecticReciprocalCoords]
            have hsym := hfsym (2 * r - k) (by omega)
            rw [show 2 * r - (2 * r - k) = k by omega,
              show r - (2 * r - k) = k - r by omega] at hsym
            rw [show 2 * r - k - 1 + 1 = 2 * r - k by omega, hsym]
          · simp only [hk2r, ↓reduceIte, hk0, ↓reduceDIte, hkr, hk_lt_2r]
            rw [show k = 2 * r by omega]
            have h0 := hfsym 0 (Nat.zero_le r)
            simpa [hf0] using h0.symm
    · simp [hk2r, hfdeg k (by omega)]
  right_inv y := by
    ext ⟨j, hj⟩
    rw [symplecticReciprocalCoords, coeff_symplecticReciprocalPolyOfCoords]
    have hj_le_2r : j + 1 ≤ 2 * r := by omega
    have hj_le_r : j + 1 ≤ r := by omega
    simp [hj_le_2r, hj_le_r]

@[simp]
theorem symplecticReciprocalPolysEquiv_apply {K : Type*} [CommRing K] (r : ℕ) (γ : K)
    (f : ↥(SymplecticReciprocalPolys r K γ)) (j : Fin r) :
    symplecticReciprocalPolysEquiv r K γ f j = f.1.coeff (j.1 + 1) := by
  rw [symplecticReciprocalPolysEquiv]; rfl

/-- Over any finite commutative ring $K$, the cardinality of $M_r^\gamma$ is $|K|^r$. -/
theorem natCard_symplecticReciprocalPolys (r : ℕ) (K : Type*) [CommRing K] [Fintype K] (γ : K) :
    Nat.card ↥(SymplecticReciprocalPolys r K γ) = Fintype.card K ^ r := by
  rw [Nat.card_congr (symplecticReciprocalPolysEquiv r K γ), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

/-- **Non-coprime polynomial count in $M_r^\gamma$**: over any finite field $F$, for $r \ge 1$,
$\gamma \in F^\times$, and $f \in M_r^\gamma$, the number of $g \in M_r^\gamma$ not coprime to $f$
is at most $2 r |F|^{r - 1}$. -/
theorem natCard_nonCoprime_symplecticReciprocalPolys_le {F : Type*} [Field F] [Fintype F]
    {r : ℕ} (hr : 1 ≤ r) (γ : Fˣ) {f : F[X]} (hf : f ∈ SymplecticReciprocalPolys r F (γ : F)) :
    Nat.card {g : ↥(SymplecticReciprocalPolys r F (γ : F)) // ¬ IsCoprime g.1 f} ≤
      2 * r * Fintype.card F ^ (r - 1) := by
  classical
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  have : Fintype ↥(SymplecticReciprocalPolys r F (γ : F)) :=
    Fintype.ofEquiv _ (symplecticReciprocalPolysEquiv r F (γ : F)).symm
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have := hf.1; rw [h0, Polynomial.coeff_zero] at this; exact zero_ne_one this
  have hf_map_ne : f.map ι ≠ 0 := Polynomial.map_ne_zero hf_ne
  let R : Finset K := (f.map ι).roots.toFinset
  have hR_card : R.card ≤ 2 * r := by
    have h1 : R.card ≤ (f.map ι).roots.card := Multiset.toFinset_card_le _
    have h2 : (f.map ι).roots.card ≤ (f.map ι).natDegree := Polynomial.card_roots' _
    have h3 : (f.map ι).natDegree ≤ f.natDegree := Polynomial.natDegree_map_le
    have h4 : f.natDegree ≤ 2 * r := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hf.2.2
    omega
  -- Every non-coprime `g` shares a nonzero root `β ∈ R` with `f`.
  have hcover :
      ∀ g : ↥(SymplecticReciprocalPolys r F (γ : F)),
        ¬ IsCoprime g.1 f → ∃ β ∈ R, Polynomial.aeval β g.1 = 0 := by
    intro g hg_ncop
    let d : F[X] := EuclideanDomain.gcd g.1 f
    have hd_not_unit : ¬ IsUnit d := by
      rintro ⟨u, hu⟩
      apply hg_ncop
      refine ⟨EuclideanDomain.gcdA g.1 f * ↑u⁻¹, EuclideanDomain.gcdB g.1 f * ↑u⁻¹, ?_⟩
      calc EuclideanDomain.gcdA g.1 f * ↑u⁻¹ * g.1 + EuclideanDomain.gcdB g.1 f * ↑u⁻¹ * f
          = (g.1 * EuclideanDomain.gcdA g.1 f + f * EuclideanDomain.gcdB g.1 f) * ↑u⁻¹ := by ring
        _ = d * ↑u⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
        _ = (u : F[X]) * ↑u⁻¹ := by rw [hu]
        _ = 1 := Units.mul_inv u
    have hd_dvd_g : d ∣ g.1 := EuclideanDomain.gcd_dvd_left g.1 f
    have hd_dvd_f : d ∣ f := EuclideanDomain.gcd_dvd_right g.1 f
    have hd_ne : d ≠ 0 := fun h0 ↦ hf_ne (zero_dvd_iff.mp (h0 ▸ hd_dvd_f))
    have hd_deg_pos : 1 ≤ d.natDegree := by
      by_contra h0
      have hd0 : d.natDegree = 0 := by omega
      have hdu : IsUnit d := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (fun hc ↦ hd_ne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc, map_zero])))
      exact hd_not_unit hdu
    have hd_map_deg : (d.map ι).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective ι.injective]
      intro h0
      have hd0 : d.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h0
      omega
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (d.map ι) hd_map_deg
    have hβ_f : (f.map ι).IsRoot β := by
      rcases Polynomial.map_dvd ι hd_dvd_f with ⟨q, hq⟩
      rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hβ, zero_mul]
    have hβ_g : (g.1.map ι).IsRoot β := by
      rcases Polynomial.map_dvd ι hd_dvd_g with ⟨q, hq⟩
      rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hβ, zero_mul]
    refine ⟨β, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_map_ne).mpr hβ_f), ?_⟩
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  -- For each `β ∈ R`, `β ≠ 0` and projection onto the first `r - 1` coefficients is injective.
  have hfib_le : ∀ β ∈ R,
      (Finset.univ.filter fun g : ↥(SymplecticReciprocalPolys r F (γ : F)) ↦
        Polynomial.aeval β g.1 = 0).card ≤ Fintype.card F ^ (r - 1) := by
    intro β hβ
    have hβ_root : (f.map ι).IsRoot β :=
      (Polynomial.mem_roots hf_map_ne).mp (Multiset.mem_toFinset.mp hβ)
    have hβ_ne : β ≠ 0 := by
      intro h0
      rw [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
        hf.1, map_one] at hβ_root
      exact one_ne_zero hβ_root
    let proj : ↥(SymplecticReciprocalPolys r F (γ : F)) → (Fin (r - 1) → F) :=
      fun g j ↦ g.1.coeff (j.1 + 1)
    have hinj : Set.InjOn proj
        ↑(Finset.univ.filter fun g : ↥(SymplecticReciprocalPolys r F (γ : F)) ↦
          Polynomial.aeval β g.1 = 0) := by
      intro g₁ hg₁ g₂ hg₂ hproj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
      have hdiff_coeff : ∀ k : ℕ, k ≠ r → (g₁.1 - g₂.1).coeff k = 0 := by
        intro k hkr
        rw [Polynomial.coeff_sub]
        by_cases hk0 : k = 0
        · subst hk0; rw [g₁.2.1, g₂.2.1, sub_self]
        · by_cases hkltr : k < r
          · have hj : k - 1 < r - 1 := by omega
            have := congrFun hproj ⟨k - 1, hj⟩
            dsimp only [proj] at this
            rw [show k - 1 + 1 = k by omega] at this
            rw [this, sub_self]
          · by_cases hk2r : k < 2 * r
            · have hi : 2 * r - k < r := by omega
              have h1 := g₁.2.2.1 (2 * r - k) (by omega)
              have h2 := g₂.2.2.1 (2 * r - k) (by omega)
              rw [show 2 * r - (2 * r - k) = k by omega] at h1 h2
              rw [h1, h2]
              have hsub_eq : g₁.1.coeff (2 * r - k) = g₂.1.coeff (2 * r - k) := by
                by_cases h2rk0 : 2 * r - k = 0
                · rw [h2rk0, g₁.2.1, g₂.2.1]
                · have hj : 2 * r - k - 1 < r - 1 := by omega
                  have := congrFun hproj ⟨2 * r - k - 1, hj⟩
                  dsimp only [proj] at this
                  rwa [show 2 * r - k - 1 + 1 = 2 * r - k by omega] at this
              rw [hsub_eq, sub_self]
            · by_cases hkeq : k = 2 * r
              · subst hkeq
                rw [coeff_two_mul_of_mem_symplecticReciprocalPolys g₁.2,
                  coeff_two_mul_of_mem_symplecticReciprocalPolys g₂.2, sub_self]
              · rw [g₁.2.2.2 k (by omega), g₂.2.2.2 k (by omega), sub_self]
      have hdiff : g₁.1 - g₂.1 = Polynomial.monomial r ((g₁.1 - g₂.1).coeff r) := by
        ext k
        rw [Polynomial.coeff_monomial]
        by_cases hkr : k = r
        · subst hkr; simp
        · rw [Finsupp.single_eq_of_ne hkr, hdiff_coeff k hkr]
      have hev : Polynomial.aeval β (g₁.1 - g₂.1) = 0 := by
        rw [map_sub, hg₁, hg₂, sub_self]
      rw [hdiff, Polynomial.aeval_monomial, mul_eq_zero] at hev
      rcases hev with hc0 | hpow0
      · have hcr : (g₁.1 - g₂.1).coeff r = 0 := ι.injective (hc0.trans (map_zero ι).symm)
        apply Subtype.ext
        exact sub_eq_zero.mp (by rw [hdiff, hcr, map_zero])
      · exact absurd hpow0 (pow_ne_zero r hβ_ne)
    calc (Finset.univ.filter fun g : ↥(SymplecticReciprocalPolys r F (γ : F)) ↦
            Polynomial.aeval β g.1 = 0).card
        = ((Finset.univ.filter fun g : ↥(SymplecticReciprocalPolys r F (γ : F)) ↦
            Polynomial.aeval β g.1 = 0).image proj).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin (r - 1) → F)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card F ^ (r - 1) := by simp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub :
      (Finset.univ.filter fun g : ↥(SymplecticReciprocalPolys r F (γ : F)) ↦ ¬ IsCoprime g.1 f) ⊆
        R.biUnion fun β ↦ Finset.univ.filter fun g : ↥(SymplecticReciprocalPolys r F (γ : F)) ↦
          Polynomial.aeval β g.1 = 0 := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨β, hβ, hgβ⟩ := hcover g hg
    exact Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgβ⟩⟩
  calc (Finset.univ.filter fun g : ↥(SymplecticReciprocalPolys r F (γ : F)) ↦
          ¬ IsCoprime g.1 f).card
      ≤ (R.biUnion fun β ↦ Finset.univ.filter fun g : ↥(SymplecticReciprocalPolys r F (γ : F)) ↦
          Polynomial.aeval β g.1 = 0).card := Finset.card_le_card hsub
    _ ≤ ∑ β ∈ R, (Finset.univ.filter fun g : ↥(SymplecticReciprocalPolys r F (γ : F)) ↦
          Polynomial.aeval β g.1 = 0).card := Finset.card_biUnion_le
    _ ≤ ∑ _β ∈ R, Fintype.card F ^ (r - 1) := Finset.sum_le_sum hfib_le
    _ = R.card * Fintype.card F ^ (r - 1) := by simp
    _ ≤ 2 * r * Fintype.card F ^ (r - 1) := Nat.mul_le_mul_right _ hR_card

end ReciprocalPolysEquiv

end PaperLib.Matrix
