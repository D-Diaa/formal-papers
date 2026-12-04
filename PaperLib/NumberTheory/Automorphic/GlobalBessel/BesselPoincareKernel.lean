/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.GlobalBessel.BesselSubgroup
public import PaperLib.NumberTheory.Automorphic.GlobalBessel.LocalBessel
public import PaperLib.NumberTheory.Automorphic.GlobalBessel.SchurPlancherel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Higher-Rank Unitary Bessel–Poincaré Kernel Convergence and Identity-Cell Orthogonality

Extends `PaperLib.NumberTheory.Automorphic.GlobalBessel` (`BesselSubgroup`, `LocalBessel`,
`SchurPlancherel`) with the higher-rank Hermitian Witt Bessel subgroup
$R_0 = M_0 \ltimes N_0 \hookrightarrow U(V)$, $L^1$-convergence of the Bessel–Poincaré kernel on
$N_0 \backslash U(V)$, and identity-cell orthogonality across distinct nondegenerate characters.

## Main declarations

- **Hermitian Witt Bessel subgroup**: `HermitianForm`, `hermitianUnitary`, `WittBesselUnip`,
  `wittBesselUnipEmb`, `wittBesselLeviEmb`, `wittBesselPhi`, `wittBesselAmbientHom`,
  `wittBesselChar`.
- **Kernel, $L^1$-convergence & orthogonality**: `BesselCoset`, `IsNondegenerateBesselChar`,
  `besselPoincareKernel`, `besselPoincareKernelFull`, `besselPoincareKernel_integrable`,
  `integral_norm_besselPoincareKernel_le`, `besselPoincareKernelFull_integrable`,
  `besselPoincare_pairing_unfold`, `besselPoincare_identityCell_orthogonal`,
  `besselPoincare_identityCell_full_orthogonal`, `besselPoincare_identityCell_diag_eq`,
  `automorphicPetersson_besselPoincareKernel_schur_eq`.

## References

- H. Jacquet and S. Rallis (2011), *On the Gross–Prasad conjecture for unitary groups*, in
  *On Certain L-Functions*, Clay Math. Proc. 13, Amer. Math. Soc., pp. 205–264.
- W. Zhang (2014), *Fourier transform and the global Gan–Gross–Prasad conjecture for unitary
  groups*, Ann. of Math. (2) **180**, 971–1049.
- E. Lapid and Z. Mao (2015), *A conjecture on Whittaker–Fourier coefficients of cusp forms*,
  J. Number Theory **146**, 448–505.
- Y. Liu (2016), *Refined global Gan–Gross–Prasad conjecture for Bessel periods*,
  J. Reine Angew. Math. **717**, 133–194.
-/

open MeasureTheory Complex Finset GlobalBessel
open scoped Matrix ComplexConjugate InnerProductSpace ENNReal NNReal

namespace PaperLib.GlobalBessel

public section

/-! ### 1. Higher-Rank Hermitian Witt Spaces and Unitary Bessel Subgroups -/

section HermitianWittBessel
private def rowPair {α β γ E : Type*} (A : Matrix α β E) (B : Matrix α γ E) :
    Matrix α (β ⊕ γ) E := Matrix.of fun i j ↦ j.elim (A i) (B i)
private def colPair {α β γ E : Type*} (A : Matrix β α E) (B : Matrix γ α E) :
    Matrix (β ⊕ γ) α E := Matrix.of fun i j ↦ i.elim (fun b ↦ A b j) (fun c ↦ B c j)
private lemma rowPair_conjTranspose {α β γ E : Type*} [Star E] (A : Matrix α β E)
    (B : Matrix α γ E) : (rowPair A B)ᴴ = colPair Aᴴ Bᴴ := by ext (i | i) j <;> rfl
private lemma colPair_conjTranspose {α β γ E : Type*} [Star E] (A : Matrix β α E)
    (B : Matrix γ α E) : (colPair A B)ᴴ = rowPair Aᴴ Bᴴ := by ext i (j | j) <;> rfl
private lemma rowPair_add {α β γ E : Type*} [Add E] (A C : Matrix α β E) (B D : Matrix α γ E) :
    rowPair A B + rowPair C D = rowPair (A + C) (B + D) := by ext i (j | j) <;> rfl
private lemma rowPair_zero {α β γ E : Type*} [Zero E] :
    rowPair (0 : Matrix α β E) (0 : Matrix α γ E) = 0 := by ext i (j | j) <;> rfl
private lemma rowPair_mul_fromBlocks {α β γ δ ε E : Type*} [Fintype β] [Fintype γ]
    [NonUnitalNonAssocSemiring E] (A : Matrix α β E) (B : Matrix α γ E)
    (P : Matrix β δ E) (Q : Matrix β ε E) (R : Matrix γ δ E) (S : Matrix γ ε E) :
    rowPair A B * Matrix.fromBlocks P Q R S = rowPair (A * P + B * R) (A * Q + B * S) := by
  ext i (j | j) <;> simp [rowPair, Matrix.mul_apply, Fintype.sum_sum_type]
private lemma fromBlocks_mul_colPair {α β γ δ ε E : Type*} [Fintype δ] [Fintype ε]
    [NonUnitalNonAssocSemiring E] (P : Matrix β δ E) (Q : Matrix β ε E)
    (R : Matrix γ δ E) (S : Matrix γ ε E) (A : Matrix δ α E) (B : Matrix ε α E) :
    Matrix.fromBlocks P Q R S * colPair A B = colPair (P * A + Q * B) (R * A + S * B) := by
  ext (i | i) j <;> simp [colPair, Matrix.mul_apply, Fintype.sum_sum_type]
private lemma colPair_mul_rowPair {α β γ δ ε E : Type*} [Fintype α]
    [NonUnitalNonAssocSemiring E] (A : Matrix β α E) (B : Matrix γ α E)
    (C : Matrix α δ E) (D : Matrix α ε E) :
    colPair A B * rowPair C D = Matrix.fromBlocks (A * C) (A * D) (B * C) (B * D) := by
  ext (i | i) (j | j) <;> simp [colPair, rowPair, Matrix.mul_apply]
/-- A Hermitian matrix form on `ι → E` over a commutative star ring `E`. -/
structure HermitianForm (ι E : Type*) [CommRing E] [StarRing E] where
  /-- Underlying `ι × ι` Gram matrix. -/
  matrix : Matrix ι ι E
  /-- Hermitian symmetry `matrixᴴ = matrix`. -/
  isHermitian : matrixᴴ = matrix
/-- Standard identity Hermitian form `I_ι` on `ι → E`. -/
@[expose] def hermitianFormOne (ι E : Type*) [DecidableEq ι] [CommRing E] [StarRing E] :
    HermitianForm ι E := ⟨1, Matrix.conjTranspose_one⟩
/-- Rank-one anisotropic orthogonal extension `H₀ ⊕ ⟨c⟩` on `ι₀ ⊕ Unit`. -/
@[expose] def hermitianFormRankOneExt {ι₀ E : Type*} [CommRing E] [StarRing E]
    (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c) : HermitianForm (ι₀ ⊕ Unit) E where
  matrix := Matrix.fromBlocks H₀.matrix 0 0 (Matrix.of fun _ _ ↦ c)
  isHermitian := by
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, H₀.isHermitian,
      Matrix.fromBlocks_inj, true_and]
    ext _ _; simp [Matrix.conjTranspose_apply, hc]
/-- Rank-`r` hyperbolic Witt extension `X ⊕ W ⊕ X^*` on `Fin r ⊕ (ι ⊕ Fin r)`. -/
@[expose] def hermitianFormWittExt {ι E : Type*} [CommRing E] [StarRing E]
    (H : HermitianForm ι E) (r : ℕ) : HermitianForm (Fin r ⊕ (ι ⊕ Fin r)) E where
  matrix := Matrix.fromBlocks 0
    (Matrix.of fun (i : Fin r) (j : ι ⊕ Fin r) ↦
      j.elim (fun _ ↦ 0) ((1 : Matrix (Fin r) (Fin r) E) i))
    (Matrix.of fun (i : ι ⊕ Fin r) (j : Fin r) ↦
      i.elim (fun _ ↦ 0) (fun k ↦ (1 : Matrix (Fin r) (Fin r) E) k j))
    (Matrix.fromBlocks H.matrix 0 0 0)
  isHermitian := by
    change (Matrix.fromBlocks 0 (rowPair (0 : Matrix (Fin r) ι E) 1)
      (colPair (0 : Matrix ι (Fin r) E) 1) (Matrix.fromBlocks H.matrix 0 0 0))ᴴ = _
    simp only [Matrix.fromBlocks_conjTranspose, rowPair_conjTranspose, colPair_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_one, H.isHermitian]; rfl
/-- The Hermitian unitary group `U(h) = {g ∈ GL(α, E) : gᴴ * h * g = h}`. -/
@[expose] def hermitianUnitary {α E : Type*} [Fintype α] [DecidableEq α]
    [CommRing E] [StarRing E] (h : Matrix α α E) :
    Subgroup (Matrix.GeneralLinearGroup α E) where
  carrier := {g | g.valᴴ * h * g.val = h}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.val * b.val)ᴴ * h * (a.val * b.val) = h
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc a.valᴴ,
      ← Matrix.mul_assoc (a.valᴴ * h), ha, ← Matrix.mul_assoc, hb]
  inv_mem' {g} hg := by
    have hconj : g.invᴴ * g.valᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, g.val_inv, Matrix.conjTranspose_one]
    calc g.invᴴ * h * g.inv = g.invᴴ * (g.valᴴ * h * g.val) * g.inv := by rw [hg]
      _ = (g.invᴴ * g.valᴴ) * h * (g.val * g.inv) := by simp only [Matrix.mul_assoc]
      _ = h := by rw [hconj, g.val_inv, Matrix.one_mul, Matrix.mul_one]
/-- Membership characterization for `hermitianUnitary`. -/
@[simp] theorem mem_hermitianUnitary_iff {α E : Type*} [Fintype α] [DecidableEq α]
    [CommRing E] [StarRing E] (h : Matrix α α E) {g : Matrix.GeneralLinearGroup α E} :
    g ∈ hermitianUnitary h ↔ g.valᴴ * h * g.val = h := Iff.rfl
/-- Higher-rank Siegel–Heisenberg unipotent radical `N_0` of the maximal isotropic parabolic
stabilizing `X` in `V = X ⊕ W ⊕ X^*`, with `center + centerᴴ + linᴴ * H.matrix * lin = 0`. -/
structure WittBesselUnip {ι E : Type*} [Fintype ι] [CommRing E] [StarRing E]
    (H : HermitianForm ι E) (r : ℕ) where
  /-- Linear block `X ∈ M_{ι × r}(E)` mapping `X^*` to `W`. -/
  lin : Matrix ι (Fin r) E
  /-- Central skew-Hermitian block `C ∈ M_{r × r}(E)` mapping `X^*` to `X`. -/
  center : Matrix (Fin r) (Fin r) E
  /-- Unitary skew-Hermitian compatibility `C + Cᴴ + Xᴴ H X = 0`. -/
  skew_eq : center + centerᴴ + linᴴ * H.matrix * lin = 0
/-- Extensionality for `WittBesselUnip`. -/
@[scoped ext] theorem WittBesselUnip.ext {ι E : Type*} [Fintype ι] [CommRing E] [StarRing E]
    {H : HermitianForm ι E} {r : ℕ} {a b : WittBesselUnip H r}
    (hlin : a.lin = b.lin) (hcenter : a.center = b.center) : a = b := by
  cases a; cases b; cases hlin; cases hcenter; rfl
section WittUnipGroup
variable {ι E : Type*} [Fintype ι] [CommRing E] [StarRing E]
/-- Group instance on the higher-rank Siegel–Heisenberg unipotent radical `WittBesselUnip H r`. -/
instance instGroupWittBesselUnip (H : HermitianForm ι E) (r : ℕ) :
    Group (WittBesselUnip H r) where
  one := ⟨0, 0, by simp⟩
  mul a b := ⟨a.lin + b.lin, a.center + b.center - a.linᴴ * H.matrix * b.lin, by
    have hconj : (a.linᴴ * H.matrix * b.lin)ᴴ = b.linᴴ * H.matrix * a.lin := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        H.isHermitian, Matrix.mul_assoc]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, hconj, Matrix.conjTranspose_add,
      Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    calc _ = (a.center + a.centerᴴ + a.linᴴ * H.matrix * a.lin) +
              (b.center + b.centerᴴ + b.linᴴ * H.matrix * b.lin) := by abel
      _ = 0 := by rw [a.skew_eq, b.skew_eq, add_zero]⟩
  inv a := ⟨-a.lin, a.centerᴴ, by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_neg, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_comm a.centerᴴ a.center]; exact a.skew_eq⟩
  mul_assoc a b c := WittBesselUnip.ext (add_assoc a.lin b.lin c.lin) (by
    change (a.center + b.center - a.linᴴ * H.matrix * b.lin) + c.center - (a.lin + b.lin)ᴴ *
      H.matrix * c.lin = a.center + (b.center + c.center - b.linᴴ * H.matrix * c.lin) -
      a.linᴴ * H.matrix * (b.lin + c.lin)
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add]; abel)
  one_mul a := WittBesselUnip.ext (zero_add a.lin) (by
    change 0 + a.center - (0 : Matrix ι (Fin r) E)ᴴ * H.matrix * a.lin = a.center; simp)
  mul_one a := WittBesselUnip.ext (add_zero a.lin) (by
    change a.center + 0 - a.linᴴ * H.matrix * 0 = a.center; simp)
  inv_mul_cancel a := WittBesselUnip.ext (neg_add_cancel a.lin) (by
    change a.centerᴴ + a.center - (-a.lin)ᴴ * H.matrix * a.lin = 0
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add,
      add_comm a.centerᴴ]; exact a.skew_eq)
/-- Linear block of a product in `WittBesselUnip`. -/
@[simp] theorem wittBesselUnip_mul_lin {H : HermitianForm ι E} {r : ℕ}
    (a b : WittBesselUnip H r) : (a * b).lin = a.lin + b.lin := rfl
/-- Central block of a product in `WittBesselUnip`. -/
@[simp] theorem wittBesselUnip_mul_center {H : HermitianForm ι E} {r : ℕ}
    (a b : WittBesselUnip H r) :
    (a * b).center = a.center + b.center - a.linᴴ * H.matrix * b.lin := rfl
@[simp] private lemma wittBesselUnip_one_lin {H : HermitianForm ι E} {r : ℕ} :
    (1 : WittBesselUnip H r).lin = 0 := rfl
@[simp] private lemma wittBesselUnip_one_center {H : HermitianForm ι E} {r : ℕ} :
    (1 : WittBesselUnip H r).center = 0 := rfl
/-- Exact Heisenberg commutator law (nilpotency class at most 2) in `WittBesselUnip H r`. -/
theorem wittBesselUnip_commutator {H : HermitianForm ι E} {r : ℕ} (a b : WittBesselUnip H r) :
    (a * b * a⁻¹ * b⁻¹).lin = 0 ∧
      (a * b * a⁻¹ * b⁻¹).center = b.linᴴ * H.matrix * a.lin - a.linᴴ * H.matrix * b.lin := by
  refine ⟨by change a.lin + b.lin + -a.lin + -b.lin = 0; abel, ?_⟩
  change (a.center + b.center - a.linᴴ * H.matrix * b.lin + a.centerᴴ - (a.lin + b.lin)ᴴ *
    H.matrix * (-a.lin)) + b.centerᴴ - (a.lin + b.lin + -a.lin)ᴴ * H.matrix * (-b.lin) = _
  rw [show a.lin + b.lin + -a.lin = b.lin by abel, Matrix.conjTranspose_add, Matrix.add_mul,
    Matrix.add_mul, Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_neg]
  calc _ = (a.center + a.centerᴴ + a.linᴴ * H.matrix * a.lin) + (b.center + b.centerᴴ +
      b.linᴴ * H.matrix * b.lin) + (b.linᴴ * H.matrix * a.lin - a.linᴴ * H.matrix * b.lin) := by
        abel
    _ = _ := by rw [a.skew_eq, b.skew_eq, zero_add, zero_add]
end WittUnipGroup
section WittUnipEmb
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [CommRing E] [StarRing E]
private def wittUnipMatrix (H : HermitianForm ι E) (r : ℕ) (n : WittBesselUnip H r) :
    Matrix (Fin r ⊕ (ι ⊕ Fin r)) (Fin r ⊕ (ι ⊕ Fin r)) E :=
  Matrix.fromBlocks 1 (rowPair (-(n.linᴴ * H.matrix)) n.center) 0 (Matrix.fromBlocks 1 n.lin 0 1)
private lemma wittUnipMatrix_one (H : HermitianForm ι E) (r : ℕ) : wittUnipMatrix H r 1 = 1 := by
  rw [wittUnipMatrix, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  exact ⟨rfl, by simp [rowPair_zero], rfl, by rw [wittBesselUnip_one_lin, Matrix.fromBlocks_one]⟩
private lemma wittUnipMatrix_mul (H : HermitianForm ι E) (r : ℕ) (a b : WittBesselUnip H r) :
    wittUnipMatrix H r (a * b) = wittUnipMatrix H r a * wittUnipMatrix H r b := by
  simp only [wittUnipMatrix, Matrix.fromBlocks_multiply, rowPair_mul_fromBlocks, rowPair_add,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks_inj, true_and, and_true]
  refine ⟨?_, by simp [add_comm]⟩
  congr 1
  · simp only [wittBesselUnip_mul_lin, Matrix.conjTranspose_add, Matrix.add_mul, neg_add_rev]
  · simp only [wittBesselUnip_mul_center, Matrix.neg_mul]; abel
private lemma wittUnipMatrix_mem_unitary (H : HermitianForm ι E) (r : ℕ) (n : WittBesselUnip H r) :
    (wittUnipMatrix H r n)ᴴ * (hermitianFormWittExt H r).matrix * wittUnipMatrix H r n =
      (hermitianFormWittExt H r).matrix := by
  have h1 : (-(n.linᴴ * H.matrix))ᴴ = -(H.matrix * n.lin) := by
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      H.isHermitian]
  let U := Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) E)
    (rowPair (-(n.linᴴ * H.matrix)) n.center) 0
    (Matrix.fromBlocks 1 n.lin 0 (1 : Matrix (Fin r) (Fin r) E))
  let J := Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) E)
    (rowPair (0 : Matrix (Fin r) ι E) (1 : Matrix (Fin r) (Fin r) E))
    (colPair (0 : Matrix ι (Fin r) E) (1 : Matrix (Fin r) (Fin r) E))
    (Matrix.fromBlocks H.matrix 0 0 0)
  change Uᴴ * J * U = J
  simp only [U, J, Matrix.fromBlocks_conjTranspose, rowPair_conjTranspose, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, fromBlocks_mul_colPair,
    colPair_mul_rowPair, rowPair_mul_fromBlocks, Matrix.fromBlocks_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.fromBlocks_inj,
    true_and, h1]
  refine ⟨by rw [add_neg_cancel], by rw [neg_add_cancel], ?_⟩
  calc n.center + (n.linᴴ * H.matrix * n.lin + n.centerᴴ)
      = n.center + n.centerᴴ + n.linᴴ * H.matrix * n.lin := by abel
    _ = 0 := n.skew_eq
/-- Faithful homomorphism embedding `WittBesselUnip H r` into `U(X ⊕ W ⊕ X^*)`. -/
def wittBesselUnipEmb (H : HermitianForm ι E) (r : ℕ) :
    WittBesselUnip H r →* hermitianUnitary (hermitianFormWittExt H r).matrix where
  toFun n :=
    ⟨{ val := wittUnipMatrix H r n, inv := wittUnipMatrix H r n⁻¹
       val_inv := by rw [← wittUnipMatrix_mul, mul_inv_cancel, wittUnipMatrix_one]
       inv_val := by rw [← wittUnipMatrix_mul, inv_mul_cancel, wittUnipMatrix_one] },
     wittUnipMatrix_mem_unitary H r n⟩
  map_one' := Subtype.ext (Units.ext (wittUnipMatrix_one H r))
  map_mul' a b := Subtype.ext (Units.ext (wittUnipMatrix_mul H r a b))
/-- Explicit block-matrix evaluation of `wittBesselUnipEmb H r`. -/
@[simp] theorem wittBesselUnipEmb_apply (H : HermitianForm ι E) (r : ℕ)
    (n : WittBesselUnip H r) :
    (wittBesselUnipEmb H r n).1.val = Matrix.fromBlocks 1
      (Matrix.of fun (i : Fin r) (j : ι ⊕ Fin r) ↦
        j.elim ((-(n.linᴴ * H.matrix)) i) (n.center i))
      0 (Matrix.fromBlocks 1 n.lin 0 1) := by change wittUnipMatrix H r n = _; rfl
/-- Injectivity of the higher-rank unipotent embedding `wittBesselUnipEmb H r`. -/
theorem wittBesselUnipEmb_injective (H : HermitianForm ι E) (r : ℕ) :
    Function.Injective (wittBesselUnipEmb H r) := fun a b hab ↦
  let hmat : wittUnipMatrix H r a = wittUnipMatrix H r b := congrArg (fun u ↦ u.1.val) hab
  WittBesselUnip.ext
    (by ext i j; simpa [wittUnipMatrix] using
      congr_fun (congr_fun hmat (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inr j)))
    (by ext i j; simpa [wittUnipMatrix, rowPair] using
      congr_fun (congr_fun hmat (Sum.inl i)) (Sum.inr (Sum.inr j)))
end WittUnipEmb
section WittLeviAndSubgroup
variable {ι₀ E : Type*} [Fintype ι₀] [DecidableEq ι₀] [CommRing E] [StarRing E]
private def wittBlockDiag (m : Matrix ι₀ ι₀ E) : Matrix (ι₀ ⊕ Unit) (ι₀ ⊕ Unit) E :=
  Matrix.fromBlocks m 0 0 1
private def wittLeviMatrix (r : ℕ) (m : Matrix ι₀ ι₀ E) :
    Matrix (Fin r ⊕ ((ι₀ ⊕ Unit) ⊕ Fin r)) (Fin r ⊕ ((ι₀ ⊕ Unit) ⊕ Fin r)) E :=
  Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks (wittBlockDiag m) 0 0 1)
omit [DecidableEq ι₀] [StarRing E] in
private lemma wittBlockDiag_mul (a b : Matrix ι₀ ι₀ E) :
    wittBlockDiag a * wittBlockDiag b = wittBlockDiag (a * b) := by
  simp [wittBlockDiag, Matrix.fromBlocks_multiply]
omit [Fintype ι₀] [StarRing E] in
private lemma wittBlockDiag_one : wittBlockDiag (1 : Matrix ι₀ ι₀ E) = 1 := by
  simp [wittBlockDiag, Matrix.fromBlocks_one]
private lemma wittBlockDiag_preserves (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c)
    (m : hermitianUnitary H₀.matrix) :
    (wittBlockDiag m.1.val)ᴴ * (hermitianFormRankOneExt H₀ c hc).matrix * wittBlockDiag m.1.val =
      (hermitianFormRankOneExt H₀ c hc).matrix := by
  simp only [wittBlockDiag, hermitianFormRankOneExt, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  rw [m.2]
/-- Block-diagonal Levi embedding `M_0 = U(H₀) ↪ U(X ⊕ (W₀ ⊕ E e₀) ⊕ X^*)`. -/
def wittBesselLeviEmb (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c) (r : ℕ) :
    hermitianUnitary H₀.matrix →*
      hermitianUnitary (hermitianFormWittExt (hermitianFormRankOneExt H₀ c hc) r).matrix where
  toFun m :=
    ⟨{ val := wittLeviMatrix r m.1.val, inv := wittLeviMatrix r m.1.inv
       val_inv := by simp [wittLeviMatrix, wittBlockDiag, Matrix.fromBlocks_multiply,
         Matrix.fromBlocks_one]
       inv_val := by simp [wittLeviMatrix, wittBlockDiag, Matrix.fromBlocks_multiply,
         Matrix.fromBlocks_one] }, by
      let J := Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) E)
        (rowPair (0 : Matrix (Fin r) (ι₀ ⊕ Unit) E) (1 : Matrix (Fin r) (Fin r) E))
        (colPair (0 : Matrix (ι₀ ⊕ Unit) (Fin r) E) (1 : Matrix (Fin r) (Fin r) E))
        (Matrix.fromBlocks (hermitianFormRankOneExt H₀ c hc).matrix 0 0 0)
      change (wittLeviMatrix r m.1.val)ᴴ * J * wittLeviMatrix r m.1.val = J
      simp only [J, wittLeviMatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
        Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, fromBlocks_mul_colPair,
        rowPair_mul_fromBlocks, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
        zero_add, add_zero, Matrix.fromBlocks_inj, true_and, and_true]
      exact wittBlockDiag_preserves H₀ c hc m⟩
  map_one' := Subtype.ext (Units.ext (by simp [wittLeviMatrix, wittBlockDiag_one,
    Matrix.fromBlocks_one]))
  map_mul' _ _ := Subtype.ext (Units.ext (by simp [wittLeviMatrix, Matrix.fromBlocks_multiply,
    wittBlockDiag_mul]))
/-- Block-diagonal matrix evaluation of `wittBesselLeviEmb`. -/
@[simp] theorem wittBesselLeviEmb_apply (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c)
    (r : ℕ) (m : hermitianUnitary H₀.matrix) :
    (wittBesselLeviEmb H₀ c hc r m).1.val = Matrix.fromBlocks 1 0 0
      (Matrix.fromBlocks (Matrix.fromBlocks m.1.val 0 0 1) 0 0 1) := by
  change wittLeviMatrix r m.1.val = _; rfl
/-- Injectivity of the Levi embedding `wittBesselLeviEmb`. -/
theorem wittBesselLeviEmb_injective (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c) (r : ℕ) :
    Function.Injective (wittBesselLeviEmb H₀ c hc r) := fun a b hab ↦ by
  have hmat : wittLeviMatrix r a.1.val = wittLeviMatrix r b.1.val := congrArg (fun u ↦ u.1.val) hab
  apply Subtype.ext; apply Units.ext; ext i j
  simpa [wittLeviMatrix, wittBlockDiag] using
    congr_fun (congr_fun hmat (Sum.inr (Sum.inl (Sum.inl i)))) (Sum.inr (Sum.inl (Sum.inl j)))
/-- Conjugation action `M_0 →* MulAut N_0` of `U(H₀)` on `WittBesselUnip`. -/
def wittBesselPhi (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c) (r : ℕ) :
    hermitianUnitary H₀.matrix →*
      MulAut (WittBesselUnip (hermitianFormRankOneExt H₀ c hc) r) where
  toFun m :=
    let H := hermitianFormRankOneExt H₀ c hc
    let hpair (g : hermitianUnitary H₀.matrix) (X Y : Matrix (ι₀ ⊕ Unit) (Fin r) E) :
        (wittBlockDiag g.1.val * X)ᴴ * H.matrix * (wittBlockDiag g.1.val * Y) =
          Xᴴ * H.matrix * Y := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc
        (wittBlockDiag g.1.val)ᴴ, ← Matrix.mul_assoc ((wittBlockDiag g.1.val)ᴴ * H.matrix),
        wittBlockDiag_preserves H₀ c hc g, Matrix.mul_assoc]
    let act (g : hermitianUnitary H₀.matrix) (n : WittBesselUnip H r) : WittBesselUnip H r :=
      ⟨wittBlockDiag g.1.val * n.lin, n.center, by rw [hpair g n.lin n.lin]; exact n.skew_eq⟩
    { toFun := act m, invFun := act m⁻¹
      left_inv n := WittBesselUnip.ext (by simp [act, ← Matrix.mul_assoc, wittBlockDiag_mul,
        wittBlockDiag_one]) rfl
      right_inv n := WittBesselUnip.ext (by simp [act, ← Matrix.mul_assoc, wittBlockDiag_mul,
        wittBlockDiag_one]) rfl
      map_mul' a b := WittBesselUnip.ext (Matrix.mul_add _ a.lin b.lin) (by
        change a.center + b.center - a.linᴴ * H.matrix * b.lin = a.center + b.center -
          (wittBlockDiag m.1.val * a.lin)ᴴ * H.matrix * (wittBlockDiag m.1.val * b.lin)
        rw [hpair m a.lin b.lin]) }
  map_one' := MulEquiv.ext fun _ ↦ WittBesselUnip.ext (by simp [wittBlockDiag_one]) rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦
    WittBesselUnip.ext (by simp [← Matrix.mul_assoc, wittBlockDiag_mul]) rfl
/-- Linear block of the Levi conjugation action `wittBesselPhi`. -/
@[simp] theorem wittBesselPhi_apply_lin (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c)
    (r : ℕ) (m : hermitianUnitary H₀.matrix)
    (n : WittBesselUnip (hermitianFormRankOneExt H₀ c hc) r) :
    (wittBesselPhi H₀ c hc r m n).lin = Matrix.fromBlocks m.1.val 0 0 1 * n.lin := by
  change wittBlockDiag m.1.val * n.lin = _; rfl
/-- Central block of the Levi conjugation action `wittBesselPhi`. -/
@[simp] theorem wittBesselPhi_apply_center (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c)
    (r : ℕ) (m : hermitianUnitary H₀.matrix)
    (n : WittBesselUnip (hermitianFormRankOneExt H₀ c hc) r) :
    (wittBesselPhi H₀ c hc r m n).center = n.center := by
  change n.center = n.center; rfl
/-- Exact conjugation compatibility `embN (φ m n) = ι m * embN n * (ι m)⁻¹` inside `U(V)`. -/
theorem wittBessel_conj (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c) (r : ℕ)
    (m : hermitianUnitary H₀.matrix)
    (n : WittBesselUnip (hermitianFormRankOneExt H₀ c hc) r) :
    wittBesselUnipEmb (hermitianFormRankOneExt H₀ c hc) r (wittBesselPhi H₀ c hc r m n) =
      wittBesselLeviEmb H₀ c hc r m *
        wittBesselUnipEmb (hermitianFormRankOneExt H₀ c hc) r n *
        (wittBesselLeviEmb H₀ c hc r m)⁻¹ := by
  apply Subtype.ext; apply Units.ext
  let H := hermitianFormRankOneExt H₀ c hc
  change wittUnipMatrix H r (wittBesselPhi H₀ c hc r m n) =
    wittLeviMatrix r m.1.val * wittUnipMatrix H r n * wittLeviMatrix r m.1.inv
  have hstep : (wittBlockDiag m.1.val)ᴴ * H.matrix = H.matrix * wittBlockDiag m.1.inv := by
    rw [← Matrix.mul_one ((wittBlockDiag m.1.val)ᴴ * H.matrix), ← wittBlockDiag_one,
      ← m.1.val_inv, ← wittBlockDiag_mul, ← Matrix.mul_assoc, wittBlockDiag_preserves H₀ c hc m]
  simp only [wittUnipMatrix, wittLeviMatrix, Matrix.fromBlocks_multiply, rowPair_mul_fromBlocks,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.fromBlocks_inj, true_and, and_true]
  refine ⟨?_, by simp [wittBlockDiag_mul, wittBlockDiag_one], rfl⟩
  congr 1; change -((wittBlockDiag m.1.val * n.lin)ᴴ * H.matrix) = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hstep, ← Matrix.mul_assoc, Matrix.neg_mul]
/-- Ambient semidirect Bessel homomorphism `R_0 = N_0 ⋊ M_0 →* U(V)` via
`GlobalBessel.besselSubgroupAmbientHom`. -/
@[expose] def wittBesselAmbientHom (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c) (r : ℕ) :
    WittBesselUnip (hermitianFormRankOneExt H₀ c hc) r ⋊[wittBesselPhi H₀ c hc r]
        hermitianUnitary H₀.matrix →*
      hermitianUnitary (hermitianFormWittExt (hermitianFormRankOneExt H₀ c hc) r).matrix :=
  besselSubgroupAmbientHom (wittBesselLeviEmb H₀ c hc r) (wittBesselPhi H₀ c hc r)
    (wittBesselUnipEmb (hermitianFormRankOneExt H₀ c hc) r) (wittBessel_conj H₀ c hc r)
/-- Pointwise evaluation of `wittBesselAmbientHom`. -/
@[simp] theorem wittBesselAmbientHom_apply (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c)
    (r : ℕ) (x : WittBesselUnip (hermitianFormRankOneExt H₀ c hc) r ⋊[wittBesselPhi H₀ c hc r]
      hermitianUnitary H₀.matrix) :
    wittBesselAmbientHom H₀ c hc r x =
      wittBesselUnipEmb (hermitianFormRankOneExt H₀ c hc) r x.left *
        wittBesselLeviEmb H₀ c hc r x.right := rfl
/-- Injectivity of the higher-rank unitary Bessel subgroup embedding `wittBesselAmbientHom`. -/
theorem wittBesselAmbientHom_injective (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c)
    (r : ℕ) : Function.Injective (wittBesselAmbientHom H₀ c hc r) := by
  refine besselSubgroupAmbientHom_injective
    (wittBesselUnipEmb_injective (hermitianFormRankOneExt H₀ c hc) r)
    (wittBesselLeviEmb_injective H₀ c hc r) ?_
  rw [eq_bot_iff]; rintro g ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
  have hmat : wittLeviMatrix r m.1.val = wittUnipMatrix (hermitianFormRankOneExt H₀ c hc) r n :=
    congrArg (fun u ↦ u.1.val) hm
  have hn : n = 1 := WittBesselUnip.ext
    (by ext i j; simpa [wittLeviMatrix, wittUnipMatrix] using
      (congr_fun (congr_fun hmat (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inr j))).symm)
    (by ext i j; simpa [wittLeviMatrix, wittUnipMatrix, rowPair] using
      (congr_fun (congr_fun hmat (Sum.inl i)) (Sum.inr (Sum.inr j))).symm)
  rw [hn, map_one]; exact Subgroup.one_mem ⊥
/-- Generic unitary Bessel character `ψ_ξ : N_0 →* Circle` attached to `ψ₀` and `ξ : Fin r → E`. -/
@[expose] noncomputable def wittBesselChar (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c)
    (r : ℕ) (ψ₀ : Multiplicative E →* Circle) (ξ : Fin r → E) :
    WittBesselUnip (hermitianFormRankOneExt H₀ c hc) r →* Circle where
  toFun n := ∏ j : Fin r, ψ₀ (Multiplicative.ofAdd (ξ j * n.lin (Sum.inr ()) j))
  map_one' := by simp
  map_mul' _ _ := by
    simp only [wittBesselUnip_mul_lin, Matrix.add_apply, mul_add, ofAdd_add, map_mul,
      Finset.prod_mul_distrib]
/-- Every generic character `wittBesselChar` is invariant under `wittBesselPhi`. -/
theorem isActionInvariantChar_wittBesselChar (H₀ : HermitianForm ι₀ E) (c : E) (hc : star c = c)
    (r : ℕ) (ψ₀ : Multiplicative E →* Circle) (ξ : Fin r → E) :
    IsActionInvariantChar (wittBesselPhi H₀ c hc r) (wittBesselChar H₀ c hc r ψ₀ ξ) := by
  intro m n
  change (∏ j : Fin r, ψ₀ (Multiplicative.ofAdd
      (ξ j * (wittBlockDiag m.1.val * n.lin) (Sum.inr ()) j))) = _
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hrow : (wittBlockDiag m.1.val * n.lin) (Sum.inr ()) j = n.lin (Sum.inr ()) j := by
    simp [wittBlockDiag, Matrix.mul_apply, Fintype.sum_sum_type]
  rw [hrow]
end WittLeviAndSubgroup
end HermitianWittBessel

/-! ### 2. Coset Space `N_0 \ G`, Bessel–Poincaré Kernel, and Equivariance -/

section BesselPoincareKernelDef
variable {N M G : Type*} [Group N] [Group M] [Group G]
/-- Left-coset equivalence relation on `G` by `embN(N)`: `a ≈ b ↔ ∃ n, embN n * a = b`. -/
@[expose] def besselLeftCosetSetoid (embN : N →* G) : Setoid G where
  r a b := ∃ n : N, embN n * a = b
  iseqv :=
    ⟨fun _ ↦ ⟨1, by simp⟩,
     fun ⟨n, hn⟩ ↦ ⟨n⁻¹, by rw [← hn, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩,
     fun ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ ↦ ⟨n₂ * n₁, by rw [map_mul, mul_assoc, h₁, h₂]⟩⟩
/-- The right coset space `N_0 \ G` of `G` modulo left multiplication by `embN(N)`. -/
abbrev BesselCoset (embN : N →* G) : Type _ := Quotient (besselLeftCosetSetoid embN)
/-- Canonical projection `G → N_0 \ G`. -/
@[expose] def besselCosetMk (embN : N →* G) (g : G) : BesselCoset embN :=
  Quotient.mk (besselLeftCosetSetoid embN) g
/-- Left invariance of `besselCosetMk` under `embN`. -/
@[simp] theorem besselCosetMk_mul_embN (embN : N →* G) (n : N) (g : G) :
    besselCosetMk embN (embN n * g) = besselCosetMk embN g :=
  Quotient.sound ⟨n⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
/-- Nondegenerate Bessel character predicate on `N_0`: `M_0`-action-invariant and nontrivial. -/
@[expose] def IsNondegenerateBesselChar (φ : M →* MulAut N) (ψ : N →* Circle) : Prop :=
  IsActionInvariantChar φ ψ ∧ ψ ≠ 1
/-- The Bessel–Poincaré kernel `P_{N_0, ψ}(f)(g) := ∫ n, star (ψ n) * f (embN n * g) ∂μN`. -/
@[expose] noncomputable def besselPoincareKernel [MeasurableSpace N]
    (μN : Measure N) (embN : N →* G) (ψ : N →* Circle) (f : G → ℂ) (g : G) : ℂ :=
  ∫ n : N, star (ψ n : ℂ) * f (embN n * g) ∂μN
private lemma circle_star_mul_self (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
    inv_mul_cancel₀ (Circle.coe_ne_zero z)]
private lemma circle_mul_star_self (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [mul_comm, circle_star_mul_self]
private lemma circle_star_inv (z : Circle) : star ((z⁻¹ : Circle) : ℂ) = (z : ℂ) := by
  rw [Circle.coe_inv_eq_conj, ← RCLike.star_def, star_star]
/-- Left `(N_0, ψ)`-equivariance of `besselPoincareKernel` under right-invariant measure `μN`. -/
theorem besselPoincareKernel_mul_left [MeasurableSpace N] [MeasurableMul N]
    (μN : Measure N) [μN.IsMulRightInvariant] (embN : N →* G) (ψ : N →* Circle)
    (f : G → ℂ) (n₀ : N) (g : G) :
    besselPoincareKernel μN embN ψ f (embN n₀ * g) =
      (ψ n₀ : ℂ) * besselPoincareKernel μN embN ψ f g := by
  rw [besselPoincareKernel, besselPoincareKernel, ← integral_const_mul,
    ← integral_mul_right_eq_self
      (μ := μN) (fun n : N ↦ star (ψ n : ℂ) * f (embN n * (embN n₀ * g))) n₀⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [map_mul ψ, map_inv ψ, Circle.coe_mul, star_mul, circle_star_inv, map_mul embN,
    map_inv embN, mul_assoc (embN n), inv_mul_cancel_left]; ring
/-- Left `N_0`-invariance of the pointwise modulus `‖besselPoincareKernel μN embN ψ f g‖`. -/
theorem norm_besselPoincareKernel_mul_left [MeasurableSpace N] [MeasurableMul N]
    (μN : Measure N) [μN.IsMulRightInvariant] (embN : N →* G) (ψ : N →* Circle)
    (f : G → ℂ) (n₀ : N) (g : G) :
    ‖besselPoincareKernel μN embN ψ f (embN n₀ * g)‖ =
      ‖besselPoincareKernel μN embN ψ f g‖ := by
  rw [besselPoincareKernel_mul_left, norm_mul, Circle.norm_coe, one_mul]
/-- Section-free quotient modulus `x ↦ ‖besselPoincareKernel μN embN ψ f g‖` on `N_0 \ G`. -/
@[expose] noncomputable def besselPoincareKernelNorm [MeasurableSpace N] [MeasurableMul N]
    (μN : Measure N) [μN.IsMulRightInvariant] (embN : N →* G) (ψ : N →* Circle) (f : G → ℂ) :
    BesselCoset embN → ℝ :=
  Quotient.lift (fun g ↦ ‖besselPoincareKernel μN embN ψ f g‖) fun _ _ ⟨n, hn⟩ ↦ by
    rw [← hn, norm_besselPoincareKernel_mul_left]
/-- Evaluation of `besselPoincareKernelNorm` on cosets `besselCosetMk embN g`. -/
@[simp] theorem besselPoincareKernelNorm_mk [MeasurableSpace N] [MeasurableMul N]
    (μN : Measure N) [μN.IsMulRightInvariant] (embN : N →* G) (ψ : N →* Circle)
    (f : G → ℂ) (g : G) :
    besselPoincareKernelNorm μN embN ψ f (besselCosetMk embN g) =
      ‖besselPoincareKernel μN embN ψ f g‖ := rfl
/-- Complex scalar homogeneity of `besselPoincareKernel`. -/
@[simp] theorem besselPoincareKernel_smul [MeasurableSpace N] (μN : Measure N) (embN : N →* G)
    (ψ : N →* Circle) (c : ℂ) (f : G → ℂ) (g : G) :
    besselPoincareKernel μN embN ψ (c • f) g = c * besselPoincareKernel μN embN ψ f g := by
  rw [besselPoincareKernel, besselPoincareKernel, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
    by simp only [Pi.smul_apply, smul_eq_mul]; ring)
/-- Pointwise modulus domination `‖P_{N_0, ψ}(f)(g)‖ ≤ ∫ n, ‖f (embN n * g)‖ ∂μN`. -/
theorem norm_besselPoincareKernel_le [MeasurableSpace N] (μN : Measure N) (embN : N →* G)
    (ψ : N →* Circle) (f : G → ℂ) (g : G) :
    ‖besselPoincareKernel μN embN ψ f g‖ ≤ ∫ n : N, ‖f (embN n * g)‖ ∂μN := by
  rw [besselPoincareKernel]
  calc ‖∫ n : N, star (ψ n : ℂ) * f (embN n * g) ∂μN‖
      ≤ ∫ n : N, ‖star (ψ n : ℂ) * f (embN n * g)‖ ∂μN := norm_integral_le_integral_norm _
    _ = ∫ n : N, ‖f (embN n * g)‖ ∂μN := integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [norm_mul, norm_star, Circle.norm_coe, one_mul])
/-- Full `R_0 = M_0 ⋊ N_0` Bessel–Poincaré kernel integrating `besselPoincareKernel` against
`star (χ m)` over the Levi stabilizer `M_0`. -/
@[expose] noncomputable def besselPoincareKernelFull [MeasurableSpace N] [MeasurableSpace M]
    (μN : Measure N) (μM : Measure M) (embN : N →* G) (ι : M →* G)
    (ψ : N →* Circle) (χ : M →* Circle) (f : G → ℂ) (g : G) : ℂ :=
  ∫ m : M, star (χ m : ℂ) * besselPoincareKernel μN embN ψ f (ι m * g) ∂μM
/-- Exact left `(R_0, ψ ⊗ χ)`-equivariance of `besselPoincareKernelFull` along
`GlobalBessel.besselSubgroupAmbientHom`. -/
theorem besselPoincareKernelFull_mul_ambientHom [MeasurableSpace N] [MeasurableMul N]
    [MeasurableSpace M] [MeasurableMul M]
    (μN : Measure N) [μN.IsMulRightInvariant] (μM : Measure M) [μM.IsMulRightInvariant]
    {ι : M →* G} {φ : M →* MulAut N} {embN : N →* G}
    (hconj : ∀ (m : M) (n : N), embN (φ m n) = ι m * embN n * (ι m)⁻¹)
    {ψ : N →* Circle} (hψ : IsActionInvariantChar φ ψ) (χ : M →* Circle)
    (f : G → ℂ) (r : N ⋊[φ] M) (g : G) :
    besselPoincareKernelFull μN μM embN ι ψ χ f
        (besselSubgroupAmbientHom ι φ embN hconj r * g) =
      (besselSemidirectChar hψ χ r : ℂ) * besselPoincareKernelFull μN μM embN ι ψ χ f g := by
  rw [besselPoincareKernelFull, besselPoincareKernelFull, ← integral_const_mul,
    ← integral_mul_right_eq_self (μ := μM) (fun m : M ↦ star (χ m : ℂ) *
      besselPoincareKernel μN embN ψ f (ι m * (besselSubgroupAmbientHom ι φ embN hconj r * g)))
    r.right⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp only
  have hcomm : ι (m * r.right⁻¹) * (besselSubgroupAmbientHom ι φ embN hconj r * g) =
      embN (φ (m * r.right⁻¹) r.left) * (ι m * g) := by
    rw [besselSubgroupAmbientHom_apply, hconj (m * r.right⁻¹) r.left]
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [hcomm, besselPoincareKernel_mul_left, hψ (m * r.right⁻¹) r.left, besselSemidirectChar_apply,
    map_mul, map_inv, Circle.coe_mul, Circle.coe_mul, star_mul, circle_star_inv]; ring
end BesselPoincareKernelDef

/-! ### 3. Absolute `L¹`-Convergence of the Bessel–Poincaré Kernel on `N_0 \ G` -/

section Integrability
private lemma integral_comp_measurePreserving {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hmp : MeasurePreserving φ μ ν)
    {g : β → E} (hg : AEStronglyMeasurable g ν) : ∫ a : α, g (φ a) ∂μ = ∫ b : β, g b ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map φ) := by rwa [hmp.map_eq]
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg']
section Core
variable {N G : Type*} [Group N] [Group G] [MeasurableSpace N] [MeasurableSpace G]
  (embN : N →* G) [MeasurableSpace (BesselCoset embN)]
  (μN : Measure N) (μQ : Measure (BesselCoset embN)) (μG : Measure G) (s : BesselCoset embN → G)
private lemma besselPoincare_integrable_prod
    (hmp : MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) (μN.prod μQ) μG)
    {ψ : N →* Circle} (hψm : Measurable fun n : N ↦ (ψ n : ℂ))
    {f : G → ℂ} (hf : Integrable f μG) :
    Integrable (fun p : N × BesselCoset embN ↦ star (ψ p.1 : ℂ) * f (embN p.1 * s p.2))
      (μN.prod μQ) :=
  let hcomp := hmp.integrable_comp_of_integrable hf
  Integrable.mono' hcomp.norm
    (((continuous_star.measurable.comp (hψm.comp measurable_fst)).aestronglyMeasurable).mul
      hcomp.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ by rw [norm_mul, norm_star, Circle.norm_coe, one_mul]; rfl)
variable [SFinite μN] [SFinite μQ]
/-- **Absolute `L¹`-Convergence of the Bessel–Poincaré Kernel on `N_0 \ G`**:
under Weil quotient disintegration `(n, x) ↦ embN n * s x`, every `f ∈ L¹(G, μG)` and measurable
character `ψ : N_0 →* Circle` yield an `L¹`-integrable kernel on `(N_0 \ G, μQ)`. -/
theorem besselPoincareKernel_integrable
    (hmp : MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) (μN.prod μQ) μG)
    {ψ : N →* Circle} (hψm : Measurable fun n : N ↦ (ψ n : ℂ))
    {f : G → ℂ} (hf : Integrable f μG) :
    Integrable (fun x : BesselCoset embN ↦ besselPoincareKernel μN embN ψ f (s x)) μQ := by
  simpa only [besselPoincareKernel] using
    (besselPoincare_integrable_prod embN μN μQ μG s hmp hψm hf).integral_prod_right
/-- Section-free `L¹`-integrability of the quotient modulus `besselPoincareKernelNorm` on
`(N_0 \ G, μQ)`. -/
theorem besselPoincareKernelNorm_integrable [MeasurableMul N] [μN.IsMulRightInvariant]
    (hs : ∀ x, besselCosetMk embN (s x) = x)
    (hmp : MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) (μN.prod μQ) μG)
    {ψ : N →* Circle} (hψm : Measurable fun n : N ↦ (ψ n : ℂ))
    {f : G → ℂ} (hf : Integrable f μG) :
    Integrable (besselPoincareKernelNorm μN embN ψ f) μQ := by
  have hker := (besselPoincareKernel_integrable embN μN μQ μG s hmp hψm hf).norm
  have heq : besselPoincareKernelNorm μN embN ψ f =
      fun x ↦ ‖besselPoincareKernel μN embN ψ f (s x)‖ := funext fun x ↦ by
    have hx := hs x; conv_lhs => rw [← hx]
    simp only [besselPoincareKernelNorm_mk]
  rwa [heq]
/-- **Exact `L¹`-Contraction Inequality** on `N_0 \ G`:
`∫ x, ‖besselPoincareKernel μN embN ψ f (s x)‖ ∂μQ ≤ ∫ g, ‖f g‖ ∂μG`. -/
theorem integral_norm_besselPoincareKernel_le
    (hmp : MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) (μN.prod μQ) μG)
    {ψ : N →* Circle} (hψm : Measurable fun n : N ↦ (ψ n : ℂ))
    {f : G → ℂ} (hf : Integrable f μG) :
    ∫ x : BesselCoset embN, ‖besselPoincareKernel μN embN ψ f (s x)‖ ∂μQ ≤
      ∫ g : G, ‖f g‖ ∂μG := by
  have hker := (besselPoincareKernel_integrable embN μN μQ μG s hmp hψm hf).norm
  have hcomp_norm : Integrable (fun p : N × BesselCoset embN ↦ ‖f (embN p.1 * s p.2)‖)
      (μN.prod μQ) := (hmp.integrable_comp_of_integrable hf).norm
  calc ∫ x : BesselCoset embN, ‖besselPoincareKernel μN embN ψ f (s x)‖ ∂μQ
      ≤ ∫ x : BesselCoset embN, (∫ n : N, ‖f (embN n * s x)‖ ∂μN) ∂μQ :=
        integral_mono hker hcomp_norm.integral_prod_right
          (fun x ↦ norm_besselPoincareKernel_le μN embN ψ f (s x))
    _ = ∫ p : N × BesselCoset embN, ‖f (embN p.1 * s p.2)‖ ∂(μN.prod μQ) :=
        (integral_prod_symm _ hcomp_norm).symm
    _ = ∫ g : G, ‖f g‖ ∂μG := integral_comp_measurePreserving hmp hf.norm.aestronglyMeasurable
/-- Compactly supported continuous test functions `f ∈ C_c(G, ℂ)` yield `L¹`-integrable
Bessel–Poincaré kernels on `(N_0 \ G, μQ)`. -/
theorem besselPoincareKernel_integrable_of_hasCompactSupport
    [TopologicalSpace G] [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μG]
    (hmp : MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) (μN.prod μQ) μG)
    {ψ : N →* Circle} (hψm : Measurable fun n : N ↦ (ψ n : ℂ))
    {f : G → ℂ} (hfc : Continuous f) (hfsupp : HasCompactSupport f) :
    Integrable (fun x : BesselCoset embN ↦ besselPoincareKernel μN embN ψ f (s x)) μQ :=
  besselPoincareKernel_integrable embN μN μQ μG s hmp hψm
    (hfc.integrable_of_hasCompactSupport hfsupp)
end Core
/-- **`L¹`-Integrability of the Full `R_0 = M_0 ⋊ N_0` Bessel–Poincaré Kernel**:
for finite-measure `μM`, left-invariant `μG`, and `φ`-invariant `μN`, `besselPoincareKernelFull`
is `L¹`-integrable on `(N_0 \ G, μQ)` with bound `μM(univ) * ‖f‖_{L¹(G)}`. -/
theorem besselPoincareKernelFull_integrable {N M G : Type*} [Group N] [Group M] [Group G]
    [MeasurableSpace N] [MeasurableSpace M] [MeasurableSpace G]
    (embN : N →* G) (ι : M →* G) (φ : M →* MulAut N) [MeasurableSpace (BesselCoset embN)]
    (μN : Measure N) [SFinite μN] (μM : Measure M) [IsFiniteMeasure μM]
    (μQ : Measure (BesselCoset embN)) [SFinite μQ] (μG : Measure G)
    (s : BesselCoset embN → G)
    (hconj : ∀ (m : M) (n : N), embN (φ m n) = ι m * embN n * (ι m)⁻¹)
    (hmp : MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) (μN.prod μQ) μG)
    (hmpG : ∀ m : M, MeasurePreserving (fun g : G ↦ ι m * g) μG μG)
    (hmpN : ∀ m : M, MeasurePreserving (fun n : N ↦ φ m n) μN μN)
    (hmeasFull : Measurable fun q : N × (M × BesselCoset embN) ↦ embN q.1 * (ι q.2.1 * s q.2.2))
    {ψ : N →* Circle} (hψm : Measurable fun n : N ↦ (ψ n : ℂ))
    {χ : M →* Circle} (hχm : Measurable fun m : M ↦ (χ m : ℂ))
    {f : G → ℂ} (hf : Integrable f μG) (hfm : Measurable f) :
    Integrable (fun x : BesselCoset embN ↦
      besselPoincareKernelFull μN μM embN ι ψ χ f (s x)) μQ ∧
    ∫ x : BesselCoset embN, ‖besselPoincareKernelFull μN μM embN ι ψ χ f (s x)‖ ∂μQ ≤
      μM.real Set.univ * ∫ g : G, ‖f g‖ ∂μG := by
  have hmpSlice : ∀ m : M,
      MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * (ι m * s p.2))
        (μN.prod μQ) μG := fun m ↦ by
    have hrew : (fun p : N × BesselCoset embN ↦ embN p.1 * (ι m * s p.2)) = (fun g ↦ ι m * g) ∘
        (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) ∘ Prod.map (fun n ↦ φ m⁻¹ n) id :=
      funext fun ⟨n, x⟩ ↦ by
        simp only [Function.comp_apply, Prod.map_apply, id_eq]
        rw [hconj m⁻¹ n, map_inv, inv_inv]; simp only [mul_assoc, mul_inv_cancel_left]
    rw [hrew]; exact (hmpG m).comp (hmp.comp ((hmpN m⁻¹).prod (MeasurePreserving.id μQ)))
  let K : M → BesselCoset embN → ℂ := fun m x ↦
    star (χ m : ℂ) * besselPoincareKernel μN embN ψ f (ι m * s x)
  have hK_sm : StronglyMeasurable (Function.uncurry K) :=
    (continuous_star.measurable.comp (hχm.comp measurable_fst)).stronglyMeasurable.mul <| by
      simpa only [besselPoincareKernel] using
        (((continuous_star.measurable.comp (hψm.comp measurable_fst)).mul
          (hfm.comp hmeasFull)).stronglyMeasurable).integral_prod_left (μ := μN)
  have hK_slice : ∀ m : M, Integrable (K m) μQ := fun m ↦
    (besselPoincareKernel_integrable embN μN μQ μG (fun x ↦ ι m * s x)
      (hmpSlice m) hψm hf).const_mul _
  have hK_bound : ∀ m : M, ∫ x : BesselCoset embN, ‖K m x‖ ∂μQ ≤ ∫ g : G, ‖f g‖ ∂μG := fun m ↦ by
    have hpt : (fun x ↦ ‖K m x‖) = fun x ↦ ‖besselPoincareKernel μN embN ψ f (ι m * s x)‖ :=
      funext fun _ ↦ by dsimp only [K]; rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
    rw [hpt]; exact integral_norm_besselPoincareKernel_le embN μN μQ μG _ (hmpSlice m) hψm hf
  have hOuter : Integrable (fun m : M ↦ ∫ x : BesselCoset embN, ‖K m x‖ ∂μQ) μM :=
    Integrable.of_bound hK_sm.norm.integral_prod_right.aestronglyMeasurable (∫ g : G, ‖f g‖ ∂μG)
      (Filter.Eventually.of_forall fun m ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hK_bound m)
  have hK_prod : Integrable (Function.uncurry K) (μM.prod μQ) :=
    (integrable_prod_iff hK_sm.aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall hK_slice,
      hOuter⟩
  have hFullInt : Integrable (fun x : BesselCoset embN ↦
      besselPoincareKernelFull μN μM embN ι ψ χ f (s x)) μQ := by
    simpa only [besselPoincareKernelFull, K, Function.uncurry] using hK_prod.integral_prod_right
  refine ⟨hFullInt, ?_⟩
  calc ∫ x : BesselCoset embN, ‖besselPoincareKernelFull μN μM embN ι ψ χ f (s x)‖ ∂μQ
      ≤ ∫ x : BesselCoset embN, (∫ m : M, ‖K m x‖ ∂μM) ∂μQ :=
        integral_mono hFullInt.norm hK_prod.norm.integral_prod_right
          (fun _ ↦ norm_integral_le_integral_norm _)
    _ = ∫ m : M, (∫ x : BesselCoset embN, ‖K m x‖ ∂μQ) ∂μM := (integral_integral_swap
          hK_prod.norm).symm
    _ ≤ ∫ _m : M, (∫ g : G, ‖f g‖ ∂μG) ∂μM := integral_mono hOuter (integrable_const _) hK_bound
    _ = μM.real Set.univ * ∫ g : G, ‖f g‖ ∂μG := by rw [integral_const, smul_eq_mul]
end Integrability

/-! ### 4. Identity-Cell Orthogonality Across Distinct Nondegenerate Bessel Characters -/

section IdentityCellOrthogonality
variable {N M G : Type*} [Group N] [Group M] [Group G]
private lemma circle_star_mul_ne_one_of_ne {z₁ z₂ : Circle} (hne : z₁ ≠ z₂) :
    star (z₁ : ℂ) * (z₂ : ℂ) ≠ 1 := fun h1 ↦ hne (Circle.ext (by
  calc (z₁ : ℂ) = (z₁ : ℂ) * (star (z₁ : ℂ) * (z₂ : ℂ)) := by rw [h1, mul_one]
    _ = ((z₁ : ℂ) * star (z₁ : ℂ)) * (z₂ : ℂ) := by rw [mul_assoc]
    _ = (z₂ : ℂ) := by rw [circle_mul_star_self, one_mul]))
private lemma integral_eq_zero_of_mul_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℂ} {c : ℂ} (hint : Integrable F μ) (hc : c ≠ 1)
    (heq : ∫ a, c * F a ∂μ = ∫ a, F a ∂μ) : ∫ a, F a ∂μ = 0 := by
  have hsub := integral_sub (hint.const_mul c) hint
  rw [heq, sub_self] at hsub
  have hzero : (c - 1) * ∫ a, F a ∂μ = 0 := by
    rw [← integral_const_mul]; simpa only [sub_mul, one_mul] using hsub
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc)
/-- Pointwise cross-character cancellation: if `f` is left `(K, ψ₂)`-equivariant on a subgroup
`K ≤ N_0` where `ψ₁` and `ψ₂` differ and the fiber integrand is `μN`-integrable, then
`besselPoincareKernel μN embN ψ₁ f g = 0`. -/
theorem besselPoincareKernel_eq_zero_of_subgroup_equivariant [MeasurableSpace N] [MeasurableMul N]
    (μN : Measure N) [μN.IsMulLeftInvariant] (embN : N →* G)
    (ψ₁ ψ₂ : N →* Circle) (K : Subgroup N) (hdiff : ∃ k ∈ K, ψ₁ k ≠ ψ₂ k)
    {f : G → ℂ} (hf : ∀ k ∈ K, ∀ g : G, f (embN k * g) = (ψ₂ k : ℂ) * f g) (g : G)
    (hint : Integrable (fun n : N ↦ star (ψ₁ n : ℂ) * f (embN n * g)) μN) :
    besselPoincareKernel μN embN ψ₁ f g = 0 := by
  rcases hdiff with ⟨k, hk, hne⟩
  refine integral_eq_zero_of_mul_eq hint (circle_star_mul_ne_one_of_ne hne) ?_
  have hpt : (fun n : N ↦ (star (ψ₁ k : ℂ) * (ψ₂ k : ℂ)) * (star (ψ₁ n : ℂ) * f (embN n * g))) =
      fun n ↦ star (ψ₁ (k * n) : ℂ) * f (embN (k * n) * g) := funext fun n ↦ by
    rw [map_mul ψ₁, map_mul embN, mul_assoc (embN k), hf k hk (embN n * g), Circle.coe_mul,
      star_mul]; ring
  rw [hpt]; exact integral_mul_left_eq_self (μ := μN) (fun n ↦ star (ψ₁ n : ℂ) * f (embN n * g)) k
/-- Every nondegenerate Bessel character annihilates left-`N_0`-invariant functions with
`μN`-integrable fiber. -/
theorem besselPoincareKernel_eq_zero_of_leftInvariant [MeasurableSpace N] [MeasurableMul N]
    (μN : Measure N) [μN.IsMulLeftInvariant] (embN : N →* G)
    {φ : M →* MulAut N} {ψ : N →* Circle} (hψ : IsNondegenerateBesselChar φ ψ)
    {f : G → ℂ} (hf : ∀ (n : N) (g : G), f (embN n * g) = f g) (g : G)
    (hint : Integrable (fun n : N ↦ star (ψ n : ℂ) * f (embN n * g)) μN) :
    besselPoincareKernel μN embN ψ f g = 0 := by
  have hdiff : ∃ k ∈ (⊤ : Subgroup N), ψ k ≠ (1 : N →* Circle) k := by
    by_contra hall; push Not at hall; exact hψ.2 (MonoidHom.ext fun k ↦ hall k trivial)
  exact besselPoincareKernel_eq_zero_of_subgroup_equivariant μN embN ψ 1 ⊤ hdiff
    (fun k _ x ↦ by simp [hf k x]) g hint
section WeilIdentityCell
variable [MeasurableSpace N] [MeasurableMul N] [MeasurableSpace G]
  (embN : N →* G) [MeasurableSpace (BesselCoset embN)]
  (μN : Measure N) [SFinite μN] [μN.IsMulRightInvariant]
  (μQ : Measure (BesselCoset embN)) [SFinite μQ] (μG : Measure G) (s : BesselCoset embN → G)
/-- **Weil Unfolding Identity on `N_0 \ G`**:
under Weil quotient disintegration `(n, x) ↦ embN n * s x`, the ambient Petersson pairing of
`besselPoincareKernel μN embN ψ f₁` with `f₂` unfolds to the quotient Petersson pairing on
`N_0 \ G`. -/
theorem besselPoincare_pairing_unfold
    (hmp : MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) (μN.prod μQ) μG)
    (ψ : N →* Circle) (f₁ f₂ : G → ℂ)
    (hint : Integrable (fun g : G ↦ star (besselPoincareKernel μN embN ψ f₁ g) * f₂ g) μG) :
    automorphicPetersson μG (besselPoincareKernel μN embN ψ f₁) f₂ =
      automorphicPetersson μQ
        (fun x ↦ besselPoincareKernel μN embN ψ f₁ (s x))
        (fun x ↦ besselPoincareKernel μN embN ψ f₂ (s x)) := by
  rw [automorphicPetersson_def, automorphicPetersson_def]
  have hcomp : Integrable (fun p : N × BesselCoset embN ↦
      star (besselPoincareKernel μN embN ψ f₁ (embN p.1 * s p.2)) * f₂ (embN p.1 * s p.2))
      (μN.prod μQ) := hmp.integrable_comp_of_integrable hint
  rw [← integral_comp_measurePreserving hmp hint.aestronglyMeasurable, integral_prod_symm _ hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hpt : (fun n : N ↦ star (besselPoincareKernel μN embN ψ f₁ (embN n * s x)) *
        f₂ (embN n * s x)) =
      fun n ↦ star (besselPoincareKernel μN embN ψ f₁ (s x)) *
        (star (ψ n : ℂ) * f₂ (embN n * s x)) := funext fun n ↦ by
    rw [besselPoincareKernel_mul_left, star_mul]; ring
  rw [hpt, integral_const_mul]; rfl
private lemma besselPoincare_identityCell_orthogonal_aux [μN.IsMulLeftInvariant]
    (hmp : MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) (μN.prod μQ) μG)
    {ψ₁ ψ₂ : N →* Circle} (K : Subgroup N) (hdiff : ∃ k ∈ K, ψ₁ k ≠ ψ₂ k)
    {f₁ f₂ : G → ℂ} (hf₂ : ∀ k ∈ K, ∀ g : G, f₂ (embN k * g) = (ψ₂ k : ℂ) * f₂ g)
    (hint : Integrable (fun g : G ↦ star (besselPoincareKernel μN embN ψ₁ f₁ g) * f₂ g) μG) :
    automorphicPetersson μG (besselPoincareKernel μN embN ψ₁ f₁) f₂ = 0 := by
  rw [besselPoincare_pairing_unfold embN μN μQ μG s hmp ψ₁ f₁ f₂ hint, automorphicPetersson_def]
  have hcomp : Integrable (fun p : N × BesselCoset embN ↦
      star (besselPoincareKernel μN embN ψ₁ f₁ (embN p.1 * s p.2)) * f₂ (embN p.1 * s p.2))
      (μN.prod μQ) := hmp.integrable_comp_of_integrable hint
  have hae : (fun x : BesselCoset embN ↦ star (besselPoincareKernel μN embN ψ₁ f₁ (s x)) *
      besselPoincareKernel μN embN ψ₁ f₂ (s x)) =ᵐ[μQ] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hcomp.prod_left_ae] with x hx
    by_cases h0 : besselPoincareKernel μN embN ψ₁ f₁ (s x) = 0
    · simp [h0]
    · have hfx : Integrable (fun n : N ↦ star (ψ₁ n : ℂ) * f₂ (embN n * s x)) μN := by
        convert hx.const_mul (star (besselPoincareKernel μN embN ψ₁ f₁ (s x)))⁻¹ using 1
        funext n; rw [besselPoincareKernel_mul_left, star_mul, ← mul_assoc, ← mul_assoc,
          inv_mul_cancel₀ (star_ne_zero.mpr h0), one_mul]
      rw [besselPoincareKernel_eq_zero_of_subgroup_equivariant μN embN ψ₁ ψ₂ K hdiff hf₂ (s x) hfx,
        mul_zero]
  rw [integral_congr_ae hae, integral_zero]
/-- **Exact Identity-Cell Orthogonality Across Distinct Nondegenerate Bessel Characters**:
for two nondegenerate Bessel characters `ψ₁, ψ₂` differing on `K ≤ N_0`, the Petersson pairing of
the `ψ₁`-Bessel–Poincaré kernel against every Levi translate `g ↦ f₂ (ι m * g)` (`m ∈ M_0`) of any
`(K, ψ₂)`-equivariant identity-cell test function vanishes identically. -/
theorem besselPoincare_identityCell_orthogonal [μN.IsMulLeftInvariant]
    (ι : M →* G) (φ : M →* MulAut N)
    (hconj : ∀ (m : M) (n : N), embN (φ m n) = ι m * embN n * (ι m)⁻¹)
    (hmp : MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) (μN.prod μQ) μG)
    {ψ₁ ψ₂ : N →* Circle}
    (hψ₁ : IsNondegenerateBesselChar φ ψ₁) (hψ₂ : IsNondegenerateBesselChar φ ψ₂)
    (K : Subgroup N) (hdiff : ∃ k ∈ K, ψ₁ k ≠ ψ₂ k) (m : M)
    {f₁ f₂ : G → ℂ} (hf₂ : ∀ k ∈ K, ∀ g : G, f₂ (embN k * g) = (ψ₂ k : ℂ) * f₂ g)
    (hint : Integrable (fun g : G ↦
      star (besselPoincareKernel μN embN ψ₁ f₁ g) * f₂ (ι m * g)) μG) :
    automorphicPetersson μG (besselPoincareKernel μN embN ψ₁ f₁) (fun g ↦ f₂ (ι m * g)) = 0 := by
  let Km : Subgroup N := K.map (φ m⁻¹).toMonoidHom
  have hdiffm : ∃ k' ∈ Km, ψ₁ k' ≠ ψ₂ k' := by
    rcases hdiff with ⟨k, hk, hne⟩
    exact ⟨φ m⁻¹ k, ⟨k, hk, rfl⟩, by rwa [hψ₁.1 m⁻¹ k, hψ₂.1 m⁻¹ k]⟩
  have hf₂m : ∀ k' ∈ Km, ∀ g : G, f₂ (ι m * (embN k' * g)) = (ψ₂ k' : ℂ) * f₂ (ι m * g) := by
    rintro _ ⟨k, hk, rfl⟩ g
    change f₂ (ι m * (embN (φ m⁻¹ k) * g)) = (ψ₂ (φ m⁻¹ k) : ℂ) * f₂ (ι m * g)
    have hcomm : ι m * (embN (φ m⁻¹ k) * g) = embN k * (ι m * g) := by
      rw [hconj m⁻¹ k, map_inv, inv_inv]; simp only [mul_assoc, mul_inv_cancel_left]
    rw [hcomm, hf₂ k hk (ι m * g), hψ₂.1 m⁻¹ k]
  exact besselPoincare_identityCell_orthogonal_aux embN μN μQ μG s hmp Km hdiffm hf₂m hint
/-- **Full `R_0 = M_0 ⋊ N_0` Bessel–Poincaré Identity-Cell Orthogonality**:
pairing `besselPoincareKernelFull μN μM embN ι ψ₁ χ₁ f₁` against any `(K, ψ₂)`-equivariant
identity-cell test function `f₂` vanishes identically whenever `ψ₁` and `ψ₂` differ on `K`. -/
theorem besselPoincare_identityCell_full_orthogonal [μN.IsMulLeftInvariant]
    [MeasurableSpace M] [MeasurableMul M] (ι : M →* G) (φ : M →* MulAut N)
    (μM : Measure M) [μM.IsMulRightInvariant]
    (hconj : ∀ (m : M) (n : N), embN (φ m n) = ι m * embN n * (ι m)⁻¹)
    (hmp : MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) (μN.prod μQ) μG)
    {ψ₁ ψ₂ : N →* Circle} (χ₁ : M →* Circle) (hψ₁ : IsNondegenerateBesselChar φ ψ₁)
    (K : Subgroup N) (hdiff : ∃ k ∈ K, ψ₁ k ≠ ψ₂ k)
    {f₁ f₂ : G → ℂ} (hf₂ : ∀ k ∈ K, ∀ g : G, f₂ (embN k * g) = (ψ₂ k : ℂ) * f₂ g)
    (hint : Integrable (fun g : G ↦
      star (besselPoincareKernelFull μN μM embN ι ψ₁ χ₁ f₁ g) * f₂ g) μG) :
    automorphicPetersson μG (besselPoincareKernelFull μN μM embN ι ψ₁ χ₁ f₁) f₂ = 0 := by
  rw [automorphicPetersson_def]
  have hcomp : Integrable (fun p : N × BesselCoset embN ↦
      star (besselPoincareKernelFull μN μM embN ι ψ₁ χ₁ f₁ (embN p.1 * s p.2)) *
        f₂ (embN p.1 * s p.2)) (μN.prod μQ) := hmp.integrable_comp_of_integrable hint
  rw [← integral_comp_measurePreserving hmp hint.aestronglyMeasurable, integral_prod_symm _ hcomp]
  have hae : (fun x : BesselCoset embN ↦
      ∫ n : N, star (besselPoincareKernelFull μN μM embN ι ψ₁ χ₁ f₁ (embN n * s x)) *
        f₂ (embN n * s x) ∂μN) =ᵐ[μQ] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hcomp.prod_left_ae] with x hx
    have hpt : (fun n : N ↦
        star (besselPoincareKernelFull μN μM embN ι ψ₁ χ₁ f₁ (embN n * s x)) *
          f₂ (embN n * s x)) =
        fun n ↦ star (besselPoincareKernelFull μN μM embN ι ψ₁ χ₁ f₁ (s x)) *
          (star (ψ₁ n : ℂ) * f₂ (embN n * s x)) := funext fun n ↦ by
      have hleft := besselPoincareKernelFull_mul_ambientHom μN μM hconj hψ₁.1 χ₁ f₁
        (SemidirectProduct.inl n) (s x)
      simp only [besselSubgroupAmbientHom_apply, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, mul_one, besselSemidirectChar_inl] at hleft
      rw [hleft, star_mul]; ring
    rw [hpt, integral_const_mul, ← besselPoincareKernel]
    by_cases h0 : besselPoincareKernelFull μN μM embN ι ψ₁ χ₁ f₁ (s x) = 0
    · simp [h0]
    · have hfx : Integrable (fun n : N ↦ star (ψ₁ n : ℂ) * f₂ (embN n * s x)) μN := by
        rw [hpt] at hx
        convert hx.const_mul (star (besselPoincareKernelFull μN μM embN ι ψ₁ χ₁ f₁ (s x)))⁻¹ using 1
        funext n; rw [← mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr h0), one_mul]
      rw [besselPoincareKernel_eq_zero_of_subgroup_equivariant μN embN ψ₁ ψ₂ K hdiff hf₂ (s x) hfx,
        mul_zero]
  rw [integral_congr_ae hae, integral_zero]
/-- **Exact Diagonal Identity-Cell Formula**:
for `f(embN n * s x) = 1_K(n) ψ(n) φ(x)` with measurable finite-measure subgroup `K ≤ N_0`, every
fiber is `μN`-integrable, `besselPoincareKernel` evaluates to `μN(K) · φ(x)`, and the diagonal
Petersson pairing equals `μN(K)² · ‖φ‖_{μQ}²`. -/
theorem besselPoincare_identityCell_diag_eq
    (hmp : MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) (μN.prod μQ) μG)
    (ψ : N →* Circle) (K : Subgroup N) (hKm : MeasurableSet (K : Set N))
    (hKfin : μN (K : Set N) ≠ ⊤) (φ : BesselCoset embN → ℂ) (f : G → ℂ)
    (hf : ∀ (n : N) (x : BesselCoset embN),
      f (embN n * s x) = Set.indicator (K : Set N) (fun t ↦ (ψ t : ℂ)) n * φ x)
    (hint : Integrable (fun g : G ↦ star (besselPoincareKernel μN embN ψ f g) * f g) μG) :
    (∀ x : BesselCoset embN, Integrable (fun n : N ↦ star (ψ n : ℂ) * f (embN n * s x)) μN) ∧
    (∀ x : BesselCoset embN,
      besselPoincareKernel μN embN ψ f (s x) = (μN.real (K : Set N) : ℂ) * φ x) ∧
    automorphicPetersson μG (besselPoincareKernel μN embN ψ f) f =
      ((μN.real (K : Set N) ^ 2 : ℝ) : ℂ) * (automorphicPeterssonNormSq μQ φ : ℂ) := by
  have hpt_all : ∀ x : BesselCoset embN, (fun n : N ↦ star (ψ n : ℂ) * f (embN n * s x)) =
      Set.indicator (K : Set N) (fun _ ↦ φ x) := fun x ↦ funext fun n ↦ by
    rw [hf n x]; by_cases hn : n ∈ (K : Set N)
    · simp only [Set.indicator_of_mem hn, ← mul_assoc, circle_star_mul_self, one_mul]
    · simp [Set.indicator_of_notMem hn]
  have heval : ∀ x : BesselCoset embN,
      besselPoincareKernel μN embN ψ f (s x) = (μN.real (K : Set N) : ℂ) * φ x := fun x ↦ by
    rw [besselPoincareKernel, hpt_all x, integral_indicator hKm, setIntegral_const,
      Complex.real_smul]
  refine ⟨fun x ↦ ?_, heval, ?_⟩
  · rw [hpt_all x]; exact (integrable_indicator_iff hKm).mpr (integrableOn_const (hs := hKfin))
  rw [besselPoincare_pairing_unfold embN μN μQ μG s hmp ψ f f hint, automorphicPetersson_def,
    automorphicPeterssonNormSq_def, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [heval x, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow,
    Complex.ofReal_pow, ← Complex.conj_mul']; ring
end WeilIdentityCell
/-- **Pointwise Bruhat Identity-Cell Vanishing for Bi-Equivariant Bessel Kernels**:
any kernel `K : G → ℂ` transforming on the left by `(N_0, ψ₁)` and on the right by `(N_0, ψ₂)`
with `IsActionInvariantChar φ ψ₂` and `ψ₁ ≠ ψ₂` vanishes on the entire identity cell `R_0`. -/
theorem besselPoincare_biEquivariant_identityCell_eq_zero
    {ι : M →* G} {φ : M →* MulAut N} {embN : N →* G}
    (hconj : ∀ (m : M) (n : N), embN (φ m n) = ι m * embN n * (ι m)⁻¹)
    {ψ₁ ψ₂ : N →* Circle} (hψ₂ : IsActionInvariantChar φ ψ₂) (hne : ψ₁ ≠ ψ₂)
    {K : G → ℂ} (hleft : ∀ (n : N) (g : G), K (embN n * g) = (ψ₁ n : ℂ) * K g)
    (hright : ∀ (g : G) (n : N), K (g * embN n) = (ψ₂ n : ℂ) * K g) (r : N ⋊[φ] M) :
    K (besselSubgroupAmbientHom ι φ embN hconj r) = 0 := by
  have hex : ∃ u : N, ψ₁ u ≠ ψ₂ u := by
    by_contra hall; push Not at hall; exact hne (MonoidHom.ext hall)
  rcases hex with ⟨u, hu⟩
  let v : N := φ r.right⁻¹ (r.left⁻¹ * u * r.left)
  have hrel : embN u * besselSubgroupAmbientHom ι φ embN hconj r =
      besselSubgroupAmbientHom ι φ embN hconj r * embN v := by
    rw [besselSubgroupAmbientHom_apply, hconj r.right⁻¹ (r.left⁻¹ * u * r.left), map_inv, inv_inv,
      map_mul, map_mul, map_inv]; simp only [mul_assoc, mul_inv_cancel_left]
  have hψ₂v : ψ₂ v = ψ₂ u := by
    dsimp only [v]; rw [hψ₂ r.right⁻¹ _, map_mul, map_mul, map_inv, mul_comm (ψ₂ r.left)⁻¹ (ψ₂ u),
      mul_assoc, inv_mul_cancel, mul_one]
  have h1 : (ψ₁ u : ℂ) * K (besselSubgroupAmbientHom ι φ embN hconj r) =
      (ψ₂ u : ℂ) * K (besselSubgroupAmbientHom ι φ embN hconj r) := by
    rw [← hleft u, hrel, hright, hψ₂v]
  have hdiff : ((ψ₁ u : ℂ) - (ψ₂ u : ℂ)) * K (besselSubgroupAmbientHom ι φ embN hconj r) = 0 := by
    rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (fun heq ↦ hu (Circle.ext heq)))
/-- **Ambient Petersson Orthogonality of Bessel–Poincaré Kernels**:
on `(G, μG)` with left-invariant `μG`, integrable pairings of Bessel–Poincaré kernels for `ψ₁ ≠ ψ₂`
vanish identically. -/
theorem besselPoincare_ambient_orthogonal [MeasurableSpace N] [MeasurableMul N]
    [MeasurableSpace G] [MeasurableMul G]
    (μN : Measure N) [μN.IsMulRightInvariant] (μG : Measure G) [μG.IsMulLeftInvariant]
    (embN : N →* G) {ψ₁ ψ₂ : N →* Circle} (hne : ψ₁ ≠ ψ₂) (f₁ f₂ : G → ℂ)
    (hint : Integrable (fun g : G ↦ star (besselPoincareKernel μN embN ψ₁ f₁ g) *
      besselPoincareKernel μN embN ψ₂ f₂ g) μG) :
    automorphicPetersson μG (besselPoincareKernel μN embN ψ₁ f₁)
      (besselPoincareKernel μN embN ψ₂ f₂) = 0 := by
  have hex : ∃ n₀ : N, ψ₁ n₀ ≠ ψ₂ n₀ := by
    by_contra hall; push Not at hall; exact hne (MonoidHom.ext hall)
  rcases hex with ⟨n₀, hn₀⟩
  rw [automorphicPetersson_def]
  refine integral_eq_zero_of_mul_eq hint (circle_star_mul_ne_one_of_ne hn₀) ?_
  have hpt : (fun g : G ↦ (star (ψ₁ n₀ : ℂ) * (ψ₂ n₀ : ℂ)) *
        (star (besselPoincareKernel μN embN ψ₁ f₁ g) *
          besselPoincareKernel μN embN ψ₂ f₂ g)) =
      fun g ↦ star (besselPoincareKernel μN embN ψ₁ f₁ (embN n₀ * g)) *
        besselPoincareKernel μN embN ψ₂ f₂ (embN n₀ * g) := funext fun g ↦ by
    rw [besselPoincareKernel_mul_left, besselPoincareKernel_mul_left, star_mul]; ring
  rw [hpt]
  exact integral_mul_left_eq_self (μ := μG) (fun g ↦
    star (besselPoincareKernel μN embN ψ₁ f₁ g) * besselPoincareKernel μN embN ψ₂ f₂ g) (embN n₀)
end IdentityCellOrthogonality

/-! ### 5. Bridge to `LocalBessel` Matrix Coefficients and `SchurPlancherel` -/

section UnitaryMatrixBridge
variable {N G E : Type*} [Group N] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
/-- `L¹`-integrability of `besselPoincareKernel` on continuous unitary matrix coefficients. -/
theorem besselPoincareKernel_unitaryMatrixCoeff_integrable [MeasurableSpace N]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (embN : N →* G) [MeasurableSpace (BesselCoset embN)]
    (μN : Measure N) [SFinite μN] (μQ : Measure (BesselCoset embN)) [SFinite μQ]
    (μG : Measure G) [IsFiniteMeasure μG] (s : BesselCoset embN → G)
    (hmp : MeasurePreserving (fun p : N × BesselCoset embN ↦ embN p.1 * s p.2) (μN.prod μQ) μG)
    {ψ : N →* Circle} (hψm : Measurable fun n : N ↦ (ψ n : ℂ))
    {π : G →* (E →ₗᵢ[ℂ] E)} (hπ : IsContinuousUnitaryAction π) (v w : E) :
    Integrable (fun x : BesselCoset embN ↦
      besselPoincareKernel μN embN ψ (unitaryMatrixCoeff π v w) (s x)) μQ :=
  besselPoincareKernel_integrable embN μN μQ μG s hmp hψm
    (Integrable.of_bound (continuous_unitaryMatrixCoeff hπ v w).aestronglyMeasurable
      (‖v‖ * ‖w‖) (Filter.Eventually.of_forall (norm_unitaryMatrixCoeff_le π v w)))
private lemma unitaryMatrixCoeff_mul_left_of_eigen (embN : N →* G) (π : G →* (E →ₗᵢ[ℂ] E))
    (v w : E) (ψ₀ : N →* Circle) (hw : ∀ n : N, π (embN n) w = (ψ₀ n : ℂ) • w) (n : N) (x : G) :
    unitaryMatrixCoeff π v w (embN n * x) = (ψ₀ n : ℂ) * unitaryMatrixCoeff π v w x := by
  rw [unitaryMatrixCoeff_apply, map_mul, LinearIsometry.coe_mul, Function.comp_apply]
  have hadj : ⟪w, π (embN n) (π x v)⟫_ℂ = ⟪π (embN n⁻¹) w, π x v⟫_ℂ := by
    have h1 := (π (embN n⁻¹)).inner_map_map w (π (embN n) (π x v))
    have h2 : π (embN n⁻¹) (π (embN n) (π x v)) = π x v := by
      change (π (embN n⁻¹) * π (embN n)) (π x v) = π x v
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]; rfl
    rw [h2] at h1; exact h1.symm
  rw [hadj, hw n⁻¹, inner_smul_left, ← RCLike.star_def, map_inv, circle_star_inv,
    unitaryMatrixCoeff_apply]
variable [MeasurableSpace N] (μN : Measure N) (embN : N →* G)
/-- Matching-character evaluation of `besselPoincareKernel` on an `(N_0, ψ₀)`-eigen matrix
coefficient for finite-measure `μN`. -/
theorem besselPoincareKernel_unitaryMatrixCoeff_eigen_eq [IsFiniteMeasure μN]
    (π : G →* (E →ₗᵢ[ℂ] E)) (v w : E) (ψ₀ : N →* Circle)
    (hw : ∀ n : N, π (embN n) w = (ψ₀ n : ℂ) • w) (g : G) :
    Integrable (fun n : N ↦ star (ψ₀ n : ℂ) * unitaryMatrixCoeff π v w (embN n * g)) μN ∧
      besselPoincareKernel μN embN ψ₀ (unitaryMatrixCoeff π v w) g =
        (μN.real Set.univ : ℂ) * unitaryMatrixCoeff π v w g := by
  have hpt : (fun n : N ↦ star (ψ₀ n : ℂ) * unitaryMatrixCoeff π v w (embN n * g)) =
      fun _ ↦ unitaryMatrixCoeff π v w g := funext fun n ↦ by
    rw [unitaryMatrixCoeff_mul_left_of_eigen embN π v w ψ₀ hw n g, ← mul_assoc,
      circle_star_mul_self, one_mul]
  refine ⟨by rw [hpt]; exact integrable_const _, ?_⟩
  rw [besselPoincareKernel, hpt, integral_const, Complex.real_smul]
/-- Distinct-character vanishing of `besselPoincareKernel` on an `(N_0, ψ₀)`-eigen matrix
coefficient for finite-measure `μN` and measurable characters `ψ, ψ₀`. -/
theorem besselPoincareKernel_unitaryMatrixCoeff_eigen_ne [MeasurableMul N]
    [IsFiniteMeasure μN] [μN.IsMulLeftInvariant] (π : G →* (E →ₗᵢ[ℂ] E)) (v w : E)
    {ψ ψ₀ : N →* Circle} (hne : ψ ≠ ψ₀)
    (hψm : Measurable fun n : N ↦ (ψ n : ℂ)) (hψ₀m : Measurable fun n : N ↦ (ψ₀ n : ℂ))
    (hw : ∀ n : N, π (embN n) w = (ψ₀ n : ℂ) • w) (g : G) :
    besselPoincareKernel μN embN ψ (unitaryMatrixCoeff π v w) g = 0 := by
  have hdiff : ∃ k ∈ (⊤ : Subgroup N), ψ k ≠ ψ₀ k := by
    by_contra hall; push Not at hall; exact hne (MonoidHom.ext fun k ↦ hall k trivial)
  have hint : Integrable (fun n : N ↦
      star (ψ n : ℂ) * unitaryMatrixCoeff π v w (embN n * g)) μN := by
    have hpt : (fun n : N ↦ star (ψ n : ℂ) * unitaryMatrixCoeff π v w (embN n * g)) =
        fun n ↦ (star (ψ n : ℂ) * (ψ₀ n : ℂ)) * unitaryMatrixCoeff π v w g := funext fun n ↦ by
      rw [unitaryMatrixCoeff_mul_left_of_eigen embN π v w ψ₀ hw n g]; ring
    rw [hpt]
    exact Integrable.of_bound
      (((continuous_star.measurable.comp hψm).mul hψ₀m).mul measurable_const).aestronglyMeasurable
      ‖unitaryMatrixCoeff π v w g‖ (Filter.Eventually.of_forall fun _ ↦ by
        rw [norm_mul, norm_mul, norm_star, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul])
  exact besselPoincareKernel_eq_zero_of_subgroup_equivariant μN embN ψ ψ₀ ⊤ hdiff
    (fun k _ x ↦ unitaryMatrixCoeff_mul_left_of_eigen embN π v w ψ₀ hw k x) g hint
/-- **Schur–Plancherel Bridge (Matching Character)**:
for `IsCentralBesselSchurOrthogonal μG π u cSchur` and `(N_0, ψ₀)`-equivariant `u` on probability
measure `μN`, the Petersson pairing equals `cSchur · ⟪x, y⟫_ℂ`. -/
theorem automorphicPetersson_besselPoincareKernel_schur_eq [MeasurableSpace G]
    [IsProbabilityMeasure μN] (μG : Measure G) {π : G →* (E →ₗᵢ[ℂ] E)} {u : E} {cSchur : ℝ}
    (hS : IsCentralBesselSchurOrthogonal μG π u cSchur)
    (ψ₀ : N →* Circle) (hu : ∀ n : N, π (embN n) u = (ψ₀ n : ℂ) • u) (x y : E) :
    automorphicPetersson μG (besselPoincareKernel μN embN ψ₀ (unitaryMatrixCoeff π x u))
        (unitaryMatrixCoeff π y u) = (cSchur : ℂ) * ⟪x, y⟫_ℂ := by
  have hfun : besselPoincareKernel μN embN ψ₀ (unitaryMatrixCoeff π x u) =
      unitaryMatrixCoeff π x u := funext fun g ↦ by
    rw [(besselPoincareKernel_unitaryMatrixCoeff_eigen_eq μN embN π x u ψ₀ hu g).2]; simp
  rw [hfun]; exact hS.2 x y
/-- **Schur–Plancherel Bridge (Distinct Characters)**:
for finite-measure left-invariant `μN`, measurable `ψ, ψ₀`, and `ψ ≠ ψ₀`, the matrix-coefficient
Bessel–Poincaré Petersson pairing vanishes identically. -/
theorem automorphicPetersson_besselPoincareKernel_schur_ne [MeasurableMul N] [MeasurableSpace G]
    [IsFiniteMeasure μN] [μN.IsMulLeftInvariant] (μG : Measure G) (π : G →* (E →ₗᵢ[ℂ] E)) (u : E)
    {ψ ψ₀ : N →* Circle} (hne : ψ ≠ ψ₀)
    (hψm : Measurable fun n : N ↦ (ψ n : ℂ)) (hψ₀m : Measurable fun n : N ↦ (ψ₀ n : ℂ))
    (hu : ∀ n : N, π (embN n) u = (ψ₀ n : ℂ) • u) (x y : E) :
    automorphicPetersson μG (besselPoincareKernel μN embN ψ (unitaryMatrixCoeff π x u))
        (unitaryMatrixCoeff π y u) = 0 := by
  have hfun : besselPoincareKernel μN embN ψ (unitaryMatrixCoeff π x u) = 0 := funext fun g ↦
    besselPoincareKernel_unitaryMatrixCoeff_eigen_ne μN embN π x u hne hψm hψ₀m hu g
  rw [hfun, automorphicPetersson_zero_left]
end UnitaryMatrixBridge

/-! ### 6. Concrete Ground Realizations and Drop-One Sharpness Counterexamples -/

section GroundRealizationsAndSharpness
/-- **Ground Realization 1 (Non-Abelian Higher-Rank Hermitian Witt–Heisenberg Radical in
`U(3, 1)`)**: for `W₀ = ℂ`, `c = 1`, and Witt rank `r = 1` (signature `(3, 1)`),
`WittBesselUnip` is non-abelian. -/
theorem wittBessel_u31_noncomm :
    ∃ a b : WittBesselUnip
        (hermitianFormRankOneExt (hermitianFormOne (Fin 1) ℂ) (1 : ℂ) (star_one ℂ)) 1,
      a * b ≠ b * a := by
  let H := hermitianFormRankOneExt (hermitianFormOne (Fin 1) ℂ) (1 : ℂ) (star_one ℂ)
  let mk (z : ℂ) : Matrix (Fin 1 ⊕ Unit) (Fin 1) ℂ :=
    Matrix.of fun i _ ↦ i.elim (fun _ ↦ 0) (fun _ ↦ z)
  let C₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ -(1 / 2 : ℂ)
  have hform : ∀ z w : ℂ, ((mk z)ᴴ * H.matrix * mk w) 0 0 = star z * w := fun _ _ ↦ by
    simp [mk, H, hermitianFormRankOneExt, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type]
  have hskew : ∀ z : ℂ, star z * z = 1 → C₁ + C₁ᴴ + (mk z)ᴴ * H.matrix * mk z = 0 := fun z hz ↦ by
    ext i j; fin_cases i; fin_cases j
    change C₁ 0 0 + C₁ᴴ 0 0 + ((mk z)ᴴ * H.matrix * mk z) 0 0 = 0
    rw [hform z z, hz]; simp [C₁, Matrix.conjTranspose_apply]; norm_num
  let a : WittBesselUnip H 1 := ⟨mk 1, C₁, hskew 1 (by simp)⟩
  let b : WittBesselUnip H 1 := ⟨mk Complex.I, C₁, hskew Complex.I (by simp)⟩
  refine ⟨a, b, fun hcomm ↦ ?_⟩
  have htriv : a * b * a⁻¹ * b⁻¹ = 1 := by
    rw [hcomm, mul_assoc b, mul_inv_cancel, mul_one, mul_inv_cancel]
  have hcen := congr_fun (congr_fun ((congrArg WittBesselUnip.center htriv).symm.trans
    (wittBesselUnip_commutator a b).2) 0) 0
  change (0 : ℂ) = ((mk Complex.I)ᴴ * H.matrix * mk 1) 0 0 -
    ((mk 1)ᴴ * H.matrix * mk Complex.I) 0 0 at hcen
  rw [hform Complex.I 1, hform 1 Complex.I] at hcen
  simp only [star_one, one_mul, mul_one, Complex.star_def, Complex.conj_I] at hcen
  exact Complex.I_ne_zero (by linear_combination hcen / 2)
/-- Additive real-part exponential character `z ↦ Circle.exp z.re` on `Multiplicative ℂ`. -/
@[expose] noncomputable def complexReAddChar : Multiplicative ℂ →* Circle where
  toFun z := Circle.exp z.toAdd.re
  map_one' := by simp
  map_mul' _ _ := by simp [Circle.exp_add]
/-- **Ground Realization 2 (Distinct Nondegenerate `M_0`-Invariant Bessel Characters on
`U(3, 1)`)**: `wittBesselChar` at `ξ₁ = ![1]` and `ξ₂ = ![2]` yields two distinct nondegenerate
`U(1)`-invariant Bessel characters with injective `wittBesselAmbientHom`. -/
theorem wittBessel_u31_distinct_nondegenerate_chars :
    let H₀ := hermitianFormOne (Fin 1) ℂ
    let φ := wittBesselPhi H₀ (1 : ℂ) (star_one ℂ) 1
    let ψ₁ := wittBesselChar H₀ (1 : ℂ) (star_one ℂ) 1 complexReAddChar ![1]
    let ψ₂ := wittBesselChar H₀ (1 : ℂ) (star_one ℂ) 1 complexReAddChar ![2]
    Function.Injective (wittBesselAmbientHom H₀ (1 : ℂ) (star_one ℂ) 1) ∧
      IsNondegenerateBesselChar φ ψ₁ ∧ IsNondegenerateBesselChar φ ψ₂ ∧ ψ₁ ≠ ψ₂ := by
  let H₀ := hermitianFormOne (Fin 1) ℂ
  let H := hermitianFormRankOneExt H₀ (1 : ℂ) (star_one ℂ)
  let ψ₁ := wittBesselChar H₀ (1 : ℂ) (star_one ℂ) 1 complexReAddChar ![1]
  let ψ₂ := wittBesselChar H₀ (1 : ℂ) (star_one ℂ) 1 complexReAddChar ![2]
  let mkAniso (t : ℝ) : WittBesselUnip H 1 :=
    ⟨Matrix.of fun i _ ↦ i.elim (fun _ ↦ 0) (fun _ ↦ (t : ℂ)),
     Matrix.of fun _ _ ↦ -(((t ^ 2 / 2 : ℝ) : ℂ)), by
      ext i j; fin_cases i; fin_cases j
      simp [H, H₀, hermitianFormRankOneExt, hermitianFormOne, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fintype.sum_sum_type]; ring⟩
  have hψ₁ : ∀ t : ℝ, ψ₁ (mkAniso t) = Circle.exp t := fun _ ↦ by
    simp [ψ₁, wittBesselChar, complexReAddChar, mkAniso]
  have hψ₂ : ∀ t : ℝ, ψ₂ (mkAniso t) = Circle.exp (2 * t) := fun _ ↦ by
    simp [ψ₂, wittBesselChar, complexReAddChar, mkAniso]
  refine ⟨wittBesselAmbientHom_injective H₀ (1 : ℂ) (star_one ℂ) 1,
    ⟨isActionInvariantChar_wittBesselChar H₀ (1 : ℂ) (star_one ℂ) 1 complexReAddChar ![1], ?_⟩,
    ⟨isActionInvariantChar_wittBesselChar H₀ (1 : ℂ) (star_one ℂ) 1 complexReAddChar ![2], ?_⟩, ?_⟩
  · intro h; have h' := DFunLike.congr_fun h (mkAniso Real.pi)
    rw [hψ₁ Real.pi, MonoidHom.one_apply] at h'; exact Circle.exp_pi_ne_one h'
  · intro h; have h' := DFunLike.congr_fun h (mkAniso (Real.pi / 2))
    rw [hψ₂ (Real.pi / 2), MonoidHom.one_apply, mul_div_cancel₀ _ two_ne_zero] at h'
    exact Circle.exp_pi_ne_one h'
  · intro h; have h' := DFunLike.congr_fun h (mkAniso Real.pi)
    rw [hψ₁ Real.pi, hψ₂ Real.pi] at h'
    have htwo : Circle.exp (2 * Real.pi) = 1 := Circle.ext (by
      rw [Circle.coe_exp, Circle.coe_one]; simpa [mul_assoc] using Complex.exp_two_pi_mul_I)
    rw [htwo] at h'; exact Circle.exp_pi_ne_one h'
private lemma norm_u1_zero_zero (u : Matrix.unitaryGroup (Fin 1) ℂ) : ‖u.1 0 0‖ = 1 := by
  have h := congrArg norm (Unitary.mem_iff_star_mul_self.mp (torusBesselEntry_mem_unitary u))
  rw [norm_mul, norm_star, norm_one, mul_self_eq_one_iff] at h
  exact h.resolve_right (by linarith [norm_nonneg (u.1 0 0)])
private def u1ToCircle : Matrix.unitaryGroup (Fin 1) ℂ →* Circle where
  toFun u := ⟨u.1 0 0, mem_sphere_zero_iff_norm.mpr (norm_u1_zero_zero u)⟩
  map_one' := Circle.ext rfl
  map_mul' u v := Circle.ext (show ((u * v).1 0 0 : ℂ) = u.1 0 0 * v.1 0 0 by
    simp [Submonoid.coe_mul, Matrix.mul_apply])
/-- Weight-`m` winding character `u ↦ (u_{0,0})^m` on `U(1)`. -/
noncomputable def unitaryOneWindingChar (m : ℤ) : Matrix.unitaryGroup (Fin 1) ℂ →* Circle where
  toFun u := (u1ToCircle u) ^ m
  map_one' := by simp
  map_mul' _ _ := by simp [mul_zpow]
/-- Complex-valued evaluation of `unitaryOneWindingChar m`. -/
@[simp] theorem unitaryOneWindingChar_coe_apply (m : ℤ) (u : Matrix.unitaryGroup (Fin 1) ℂ) :
    (unitaryOneWindingChar m u : ℂ) = (u.1 0 0) ^ m := by
  change (((u1ToCircle u) ^ m : Circle) : ℂ) = (u.1 0 0) ^ m; rw [Circle.coe_zpow]; rfl
private lemma measurable_unitaryOneWindingChar_coe (m : ℤ) :
    Measurable fun u : Matrix.unitaryGroup (Fin 1) ℂ ↦ (unitaryOneWindingChar m u : ℂ) := by
  simp_rw [unitaryOneWindingChar_coe_apply]
  exact ((continuous_subtype_val.matrix_elem 0 0).zpow₀ m fun u ↦
    Or.inl (norm_pos_iff.mp (by rw [norm_u1_zero_zero u]; positivity))).measurable
/-- **Ground Realization 3 (Non-Abelian Compact `U(1) ↪ U(2)` Schur–Bessel Evaluation)**:
for winding weights `1` and `2` along `torusBesselRankOneEmb : U(1) →* U(2)`, the matching
Petersson self-pairing evaluates to `(2 : ℂ)⁻¹` while the mismatched pairing vanishes (`0`). -/
theorem besselPoincare_unitaryTwo_winding_eval :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    let φ₁ := unitaryMatrixCoeff (localBesselStdUnitaryAction 2) e₀ e₀
    unitaryOneWindingChar 1 ≠ unitaryOneWindingChar 2 ∧
      automorphicPetersson (Matrix.UnitaryGroup.haarProbMeasure 2)
        (besselPoincareKernel (Matrix.UnitaryGroup.haarProbMeasure 1)
          torusBesselRankOneEmb (unitaryOneWindingChar 1) φ₁) φ₁ = (2 : ℂ)⁻¹ ∧
      automorphicPetersson (Matrix.UnitaryGroup.haarProbMeasure 2)
        (besselPoincareKernel (Matrix.UnitaryGroup.haarProbMeasure 1)
          torusBesselRankOneEmb (unitaryOneWindingChar 2) φ₁) φ₁ = 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let φ₁ := unitaryMatrixCoeff (localBesselStdUnitaryAction 2) e₀ e₀
  have hne : unitaryOneWindingChar 1 ≠ unitaryOneWindingChar 2 := fun heq ↦ by
    let u₀ := TauCeti.unitaryTorusHom (Fin 1) (fun _ ↦ (-1 : Circle))
    have h := congrArg (fun z : Circle ↦ (z : ℂ)) (DFunLike.congr_fun heq u₀)
    simp only [unitaryOneWindingChar_coe_apply, u₀, TauCeti.coe_unitaryTorusHom,
      Matrix.diagonal_apply_eq, Circle.coe_neg, Circle.coe_one] at h
    norm_num at h
  have heigen : ∀ n : Matrix.unitaryGroup (Fin 1) ℂ,
      localBesselStdUnitaryAction 2 (torusBesselRankOneEmb n) e₀ =
        (unitaryOneWindingChar 1 n : ℂ) • e₀ := fun n ↦ by
    ext i; rw [localBesselStdUnitaryAction_single_apply]; fin_cases i
    · simp [e₀, torusBesselRankOneEmb_apply_zero_zero]
    · simp [e₀, torusBesselRankOneEmb_apply_one_zero]
  have hmatch := automorphicPetersson_besselPoincareKernel_schur_eq
    (Matrix.UnitaryGroup.haarProbMeasure 1) torusBesselRankOneEmb
    (Matrix.UnitaryGroup.haarProbMeasure 2) isCentralBesselSchurOrthogonal_stdUnitary_two
    (unitaryOneWindingChar 1) heigen e₀ e₀
  have hmismatch := automorphicPetersson_besselPoincareKernel_schur_ne
    (Matrix.UnitaryGroup.haarProbMeasure 1) torusBesselRankOneEmb
    (Matrix.UnitaryGroup.haarProbMeasure 2) (localBesselStdUnitaryAction 2) e₀ hne.symm
    (measurable_unitaryOneWindingChar_coe 2) (measurable_unitaryOneWindingChar_coe 1)
    heigen e₀ e₀
  exact ⟨hne, by simpa [φ₁, e₀] using hmatch, by simpa [φ₁, e₀] using hmismatch⟩
/-- Canonical right-coset projection `N \ (N × Q) → Q` for `MonoidHom.inl N Q`. -/
@[expose] def prodBesselCosetProj (N Q : Type*) [Group N] [Group Q] :
    BesselCoset (MonoidHom.inl N Q) → Q :=
  Quotient.lift (fun g : N × Q ↦ g.2) fun _ _ ⟨_, hn⟩ ↦ by
    simpa [MonoidHom.inl_apply] using congrArg Prod.snd hn
private lemma measurable_prodBesselCosetMk (N Q : Type*) [Group N] [Group Q]
    [mQ : MeasurableSpace Q] :
    @Measurable Q (BesselCoset (MonoidHom.inl N Q)) mQ
      (MeasurableSpace.comap (prodBesselCosetProj N Q) mQ)
      (fun y ↦ besselCosetMk (MonoidHom.inl N Q) (1, y)) :=
  measurable_iff_comap_le.mpr (by
    rw [MeasurableSpace.comap_comp]; change MeasurableSpace.comap id _ ≤ _; simp)
/-- **Ground Realization 4 (Noncompact Infinite-Measure Lebesgue `L¹`-Convergence & Exact
Evaluation)**: on `G = Multiplicative ℝ × Multiplicative ℝ`, `1_{[0,1]²}` gives an `L¹`-integrable
Bessel–Poincaré kernel on `N_0 \ G` evaluating to `1` at `(1, 1)`. -/
theorem besselPoincareKernel_lebesgue_integrable_eval :
    let embN := MonoidHom.inl (Multiplicative ℝ) (Multiplicative ℝ)
    let _ : MeasurableSpace (BesselCoset embN) :=
      MeasurableSpace.comap (prodBesselCosetProj (Multiplicative ℝ) (Multiplicative ℝ))
        inferInstance
    let μR : Measure (Multiplicative ℝ) := volume.map Multiplicative.ofAdd
    let s : BesselCoset embN → Multiplicative ℝ × Multiplicative ℝ := fun x ↦
      (1, prodBesselCosetProj (Multiplicative ℝ) (Multiplicative ℝ) x)
    let μQ : Measure (BesselCoset embN) := μR.map (fun y ↦ besselCosetMk embN (1, y))
    let f : Multiplicative ℝ × Multiplicative ℝ → ℂ :=
      Set.indicator ((Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1) ×ˢ
        (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1)) (fun _ ↦ (1 : ℂ))
    Integrable (fun x : BesselCoset embN ↦ besselPoincareKernel μR embN 1 f (s x)) μQ ∧
      besselPoincareKernel μR embN 1 f (1, 1) = 1 := by
  intro embN instQ μR s μQ f
  let proj := prodBesselCosetProj (Multiplicative ℝ) (Multiplicative ℝ)
  let I : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1
  have hofAdd : Measurable (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) := fun _ hs ↦ hs
  have htoAdd : Measurable (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := fun _ hs ↦ hs
  have hmpQ : MeasurePreserving proj μQ μR := ⟨comap_measurable proj, by
    rw [Measure.map_map (comap_measurable proj) (measurable_prodBesselCosetMk _ _)]
    exact Measure.map_id⟩
  have hmp : MeasurePreserving (fun p : Multiplicative ℝ × BesselCoset embN ↦ embN p.1 * s p.2)
      (μR.prod μQ) (μR.prod μR) := by
    have hfn : (fun p : Multiplicative ℝ × BesselCoset embN ↦ embN p.1 * s p.2) =
        Prod.map id proj := funext fun ⟨_, _⟩ ↦ by simp [embN, s, proj]
    rw [hfn]; exact (MeasurePreserving.id μR).prod hmpQ
  have hIm : MeasurableSet I := by
    rw [show I = Multiplicative.toAdd ⁻¹' Set.Icc (0 : ℝ) 1 by ext _; simp [I]]
    exact measurableSet_Icc.preimage htoAdd
  have hIvol : μR I = 1 := by
    rw [Measure.map_apply hofAdd hIm,
      show Multiplicative.ofAdd ⁻¹' I = Set.Icc (0 : ℝ) 1 by ext _; simp [I], Real.volume_Icc]
    norm_num
  have hfsf : Integrable f (μR.prod μR) := (integrable_indicator_iff (hIm.prod hIm)).2
    (integrableOn_const (hs := by rw [Measure.prod_prod, hIvol, mul_one]; exact ENNReal.one_ne_top))
  refine ⟨besselPoincareKernel_integrable embN μR μQ (μR.prod μR) s hmp measurable_const hfsf, ?_⟩
  rw [besselPoincareKernel]
  have hmem1 : (1 : Multiplicative ℝ) ∈ I := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hpt : (fun n : Multiplicative ℝ ↦ star ((1 : Multiplicative ℝ →* Circle) n : ℂ) *
        f (embN n * (1, 1))) = Set.indicator I (fun _ ↦ (1 : ℂ)) := funext fun n ↦ by
    rw [show embN n * ((1 : Multiplicative ℝ), (1 : Multiplicative ℝ)) = (n, 1) by simp [embN]]
    by_cases hn : n ∈ I
    · simp [f, I, Set.indicator_of_mem hn, Set.indicator_of_mem (show (n, 1) ∈ I ×ˢ I from
        ⟨hn, hmem1⟩)]
    · simp [f, I, Set.indicator_of_notMem hn, Set.indicator_of_notMem
        (show (n, (1 : Multiplicative ℝ)) ∉ I ×ˢ I from fun h ↦ hn h.1)]
  rw [hpt, integral_indicator hIm, setIntegral_const, Complex.real_smul, Measure.real, hIvol]; simp
/-- **Drop-One Sharpness Counterexample 1 (Dropping `Integrable f μG` Breaks
`besselPoincareKernel_integrable`)**: on `Unit × Multiplicative ℝ`, `f ≡ 1` yields the constant `1`
kernel which fails to be Lebesgue integrable on `N_0 \ G ≃ ℝ`. -/
theorem not_integrable_besselPoincareKernel_of_const_one :
    let embN := MonoidHom.inl Unit (Multiplicative ℝ)
    let _ : MeasurableSpace (BesselCoset embN) :=
      MeasurableSpace.comap (prodBesselCosetProj Unit (Multiplicative ℝ)) inferInstance
    let μQ : Measure (BesselCoset embN) :=
      (volume.map Multiplicative.ofAdd).map (fun y ↦ besselCosetMk embN ((), y))
    let s : BesselCoset embN → Unit × Multiplicative ℝ := fun x ↦
      ((), prodBesselCosetProj Unit (Multiplicative ℝ) x)
    ¬ Integrable (fun x : BesselCoset embN ↦
      besselPoincareKernel (Measure.dirac ()) embN 1 (fun _ ↦ (1 : ℂ)) (s x)) μQ := by
  intro embN instQ μQ s hint
  have hconst : (fun x : BesselCoset embN ↦
      besselPoincareKernel (Measure.dirac ()) embN 1 (fun _ ↦ (1 : ℂ)) (s x)) =
      fun _ ↦ (1 : ℂ) := funext fun _ ↦ by simp [besselPoincareKernel]
  rw [hconst] at hint
  have hfin : IsFiniteMeasure μQ := (integrable_const_iff.mp hint).resolve_left one_ne_zero
  have hofAdd : Measurable (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) := fun _ hs ↦ hs
  have huniv : μQ Set.univ = ⊤ := by
    rw [Measure.map_apply (measurable_prodBesselCosetMk Unit (Multiplicative ℝ)) MeasurableSet.univ,
      Set.preimage_univ, Measure.map_apply hofAdd MeasurableSet.univ, Set.preimage_univ,
      Real.volume_univ]
  exact hfin.measure_univ_lt_top.ne huniv
/-- **Drop-One Sharpness Counterexample 2 (Dropping `ψ₁ ≠ ψ₂` Breaks
`besselPoincare_identityCell_orthogonal`)**: at equal weight `1` on `U(1) ↪ U(2)`, the diagonal
identity-cell Petersson pairing equals `(2 : ℂ)⁻¹ ≠ 0`. -/
theorem besselPoincare_identityCell_ne_zero_of_eq_char :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    let φ₁ := unitaryMatrixCoeff (localBesselStdUnitaryAction 2) e₀ e₀
    automorphicPetersson (Matrix.UnitaryGroup.haarProbMeasure 2)
      (besselPoincareKernel (Matrix.UnitaryGroup.haarProbMeasure 1)
        torusBesselRankOneEmb (unitaryOneWindingChar 1) φ₁) φ₁ ≠ 0 := by
  intro _ _; rw [besselPoincare_unitaryTwo_winding_eval.2.1]; norm_num
/-- **Drop-One Sharpness Counterexample 3 (Dropping `IsActionInvariantChar φ ψ₂` Breaks
Identity-Cell Orthogonality on `R_0 = N_0 ⋊ M_0`)**: on `Multiplicative ℝ ⋊ ℤˣ`, the distinct
nontrivial characters `e^{ix}` and `e^{-ix}` admit a nonzero bi-equivariant kernel at `(1, -1)`. -/
theorem exists_biEquivariant_ne_zero_on_identityCell_of_not_isActionInvariantChar :
    let φ : ℤˣ →* MulAut (Multiplicative ℝ) :=
      { toFun := fun m ↦ AddEquiv.toMultiplicative
          { toFun := fun x : ℝ ↦ ((m : ℤ) : ℝ) * x
            invFun := fun x : ℝ ↦ (((m⁻¹ : ℤˣ) : ℤ) : ℝ) * x
            left_inv := fun _ ↦ by
              dsimp only; rw [← mul_assoc]; norm_cast; rw [inv_mul_cancel]; simp
            right_inv := fun _ ↦ by
              dsimp only; rw [← mul_assoc]; norm_cast; rw [mul_inv_cancel]; simp
            map_add' := mul_add _ }
        map_one' := MulEquiv.ext fun _ ↦ Multiplicative.toAdd.injective (by simp)
        map_mul' := fun a b ↦ MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective (by
          change (((a * b : ℤˣ) : ℤ) : ℝ) * x.toAdd = ((a : ℤ) : ℝ) * (((b : ℤ) : ℝ) * x.toAdd)
          rw [Units.val_mul, Int.cast_mul, mul_assoc]) }
    ∃ (ψ₁ ψ₂ : Multiplicative ℝ →* Circle) (K : (Multiplicative ℝ ⋊[φ] ℤˣ) → ℂ),
      ψ₁ ≠ 1 ∧ ψ₂ ≠ 1 ∧ ψ₁ ≠ ψ₂ ∧ ¬ IsActionInvariantChar φ ψ₂ ∧
      (∀ (n : Multiplicative ℝ) (g : Multiplicative ℝ ⋊[φ] ℤˣ),
        K (SemidirectProduct.inl n * g) = (ψ₁ n : ℂ) * K g) ∧
      (∀ (g : Multiplicative ℝ ⋊[φ] ℤˣ) (n : Multiplicative ℝ),
        K (g * SemidirectProduct.inl n) = (ψ₂ n : ℂ) * K g) ∧
      ∃ r : Multiplicative ℝ ⋊[φ] ℤˣ,
        K (besselSubgroupAmbientHom SemidirectProduct.inr φ SemidirectProduct.inl
          (fun _ _ ↦ by ext <;> simp) r) ≠ 0 := by
  intro φ
  let ψ₁ : Multiplicative ℝ →* Circle :=
    ⟨⟨fun n ↦ Circle.exp n.toAdd, by simp⟩, fun _ _ ↦ by simp [Circle.exp_add]⟩
  let ψ₂ : Multiplicative ℝ →* Circle :=
    ⟨⟨fun n ↦ Circle.exp (-n.toAdd), by simp⟩, fun _ _ ↦ by simp [Circle.exp_add, mul_comm]⟩
  have hneg : ∀ n : Multiplicative ℝ, ψ₁ (φ (-1) n) = ψ₂ n := fun n ↦ by
    change Circle.exp ((((-1 : ℤˣ) : ℤ) : ℝ) * n.toAdd) = Circle.exp (-n.toAdd); simp
  have hne_half : Circle.exp (Real.pi / 2) ≠ Circle.exp (-(Real.pi / 2)) := fun h ↦ by
    have him := congrArg (fun z : Circle ↦ (z : ℂ).im) h
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]
      at him
    linarith
  let K : (Multiplicative ℝ ⋊[φ] ℤˣ) → ℂ :=
    fun r ↦ if r.right = (-1 : ℤˣ) then (ψ₁ r.left : ℂ) else 0
  refine ⟨ψ₁, ψ₂, K, ?_, ?_, ?_, ?_, ?_, ?_, ⟨SemidirectProduct.inr (-1 : ℤˣ), by simp [K]⟩⟩
  · intro h1; exact Circle.exp_pi_ne_one (DFunLike.congr_fun h1 (Multiplicative.ofAdd Real.pi))
  · intro h1; have h := DFunLike.congr_fun h1 (Multiplicative.ofAdd Real.pi)
    rw [show ψ₂ (Multiplicative.ofAdd Real.pi) = (Circle.exp Real.pi)⁻¹ from Circle.exp_neg _,
      MonoidHom.one_apply, inv_eq_one] at h; exact Circle.exp_pi_ne_one h
  · intro heq; exact hne_half (DFunLike.congr_fun heq (Multiplicative.ofAdd (Real.pi / 2)))
  · intro hinv; have h := hinv (-1 : ℤˣ) (Multiplicative.ofAdd (Real.pi / 2))
    rw [← hneg] at h
    change Circle.exp ((((-1 : ℤˣ) : ℤ) : ℝ) * ((((-1 : ℤˣ) : ℤ) : ℝ) * (Real.pi / 2))) =
      Circle.exp (-(Real.pi / 2)) at h
    exact hne_half (by simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul, neg_neg] using h)
  · intro n g; dsimp only [K]; simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.mul_right, one_mul, map_one]
    split_ifs <;> [ (rw [map_mul, Circle.coe_mul]; rfl); rw [mul_zero] ]
  · intro g n; dsimp only [K]; simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.mul_right, mul_one]
    split_ifs with hm <;> [ rw [hm, map_mul, hneg n, Circle.coe_mul, mul_comm]; rw [mul_zero] ]
end GroundRealizationsAndSharpness
end
end PaperLib.GlobalBessel
