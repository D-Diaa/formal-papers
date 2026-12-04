/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.VectorSignalSpace
public import PaperLib.Optimization.Control.FrequencyOutputGain
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import PaperLib.Optimization.Control.FrequencyResponse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Hurwitz State-Space Realizations, Singular Value Gains, and Plancherel $L_2$ Bounds

Multi-input multi-output (MIMO) Hurwitz-stable continuous-time state-space realizations $(A,B,C,D)$
with algebraic operations, matrix transfer functions `transferMatrix`, imaginary-axis frequency
responses `freqResp`, singular value gain bounds (`maxSingularValue`, `minSingularValue`,
`hInfNorm`, `hInfMinGain`) via `TauCeti.Analysis.InnerProductSpace.SingularValues` and
`EckartYoung`, the causal half-line $\mathcal{L}_2$ convolution operator `causalConvOp`, and
Plancherel upper and lower $\mathcal{L}_2$ gain inequalities.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexInnerProductSpace Convolution ENNReal FourierTransform Matrix Topology

namespace Dynamics

/-! ### 1. Hurwitz state-space realizations, algebraic operations, and transfer matrices -/

section StateSpace

private lemma isHurwitzStable_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (M : Matrix ι ι ℝ) : M.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]; intro z hz; simp at hz

private lemma isHurwitzStable_fromBlocks_zero₂₁_fin {n₁ n₂ : ℕ}
    {A₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ}
    {A₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (h₁ : A₁.IsHurwitzStable) (h₂ : A₂.IsHurwitzStable) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A₁ B₁₂ 0 A₂)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_reindex_iff, Matrix.isHurwitzStable_iff]; intro z hz
  rw [Matrix.charpoly_fromBlocks_zero₂₁, map_mul, mul_eq_zero] at hz
  exact hz.elim (Matrix.isHurwitzStable_iff.mp h₁ z) (Matrix.isHurwitzStable_iff.mp h₂ z)

/-- A continuous-time Hurwitz-stable linear time-invariant state-space realization $(A, B, C, D)$
with $n$ states, $p$ inputs, and $q$ outputs. -/
@[ext]
structure HurwitzStateSpace (n p q : ℕ) where
  /-- State matrix $A \in \mathbb{R}^{n \times n}$. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Input matrix $B \in \mathbb{R}^{n \times p}$. -/
  B : Matrix (Fin n) (Fin p) ℝ
  /-- Output matrix $C \in \mathbb{R}^{q \times n}$. -/
  C : Matrix (Fin q) (Fin n) ℝ
  /-- Feedthrough matrix $D \in \mathbb{R}^{q \times p}$. -/
  D : Matrix (Fin q) (Fin p) ℝ
  /-- Hurwitz stability certificate for $A$. -/
  hurwitz : A.IsHurwitzStable

namespace HurwitzStateSpace

/-- Zero realization with $0$ states. -/
def zero (p q : ℕ) : HurwitzStateSpace 0 p q where
  A := 0; B := 0; C := 0; D := 0; hurwitz := isHurwitzStable_of_isEmpty 0

@[simp, grind =] theorem zero_A (p q : ℕ) : (zero p q).A = 0 := by rfl
@[simp, grind =] theorem zero_B (p q : ℕ) : (zero p q).B = 0 := by rfl
@[simp, grind =] theorem zero_C (p q : ℕ) : (zero p q).C = 0 := by rfl
@[simp, grind =] theorem zero_D (p q : ℕ) : (zero p q).D = 0 := by rfl

/-- Static constant matrix realization $y = M u$ with $0$ states. -/
def constMatrix {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) : HurwitzStateSpace 0 p q where
  A := 0; B := 0; C := 0; D := M; hurwitz := isHurwitzStable_of_isEmpty 0

@[simp, grind =] theorem constMatrix_A {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) :
    (constMatrix M).A = 0 := by rfl
@[simp, grind =] theorem constMatrix_B {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) :
    (constMatrix M).B = 0 := by rfl
@[simp, grind =] theorem constMatrix_C {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) :
    (constMatrix M).C = 0 := by rfl
@[simp, grind =] theorem constMatrix_D {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) :
    (constMatrix M).D = M := by rfl
@[simp, grind =] theorem constMatrix_zero (p q : ℕ) :
    constMatrix (0 : Matrix (Fin q) (Fin p) ℝ) = zero p q := by ext <;> simp

/-- Scalar multiplication $c \cdot G$ scaling the readout and feedthrough matrices. -/
def smul {n p q : ℕ} (c : ℝ) (G : HurwitzStateSpace n p q) : HurwitzStateSpace n p q where
  A := G.A; B := G.B; C := c • G.C; D := c • G.D; hurwitz := G.hurwitz

@[simp, grind =] theorem smul_A {n p q : ℕ} (c : ℝ) (G : HurwitzStateSpace n p q) :
    (G.smul c).A = G.A := by rfl
@[simp, grind =] theorem smul_B {n p q : ℕ} (c : ℝ) (G : HurwitzStateSpace n p q) :
    (G.smul c).B = G.B := by rfl
@[simp, grind =] theorem smul_C {n p q : ℕ} (c : ℝ) (G : HurwitzStateSpace n p q) :
    (G.smul c).C = c • G.C := by rfl
@[simp, grind =] theorem smul_D {n p q : ℕ} (c : ℝ) (G : HurwitzStateSpace n p q) :
    (G.smul c).D = c • G.D := by rfl

/-- Parallel sum $G_1 + G_2$ with block-diagonal state space of dimension $n_1 + n_2$. -/
def add {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q) (G₂ : HurwitzStateSpace n₂ p q) :
    HurwitzStateSpace (n₁ + n₂) p q where
  A := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks G₁.A 0 0 G₂.A)
  B := Matrix.reindex finSumFinEquiv (Equiv.refl (Fin p)) (Matrix.fromRows G₁.B G₂.B)
  C := Matrix.reindex (Equiv.refl (Fin q)) finSumFinEquiv (Matrix.fromCols G₁.C G₂.C)
  D := G₁.D + G₂.D
  hurwitz := isHurwitzStable_fromBlocks_zero₂₁_fin G₁.hurwitz G₂.hurwitz

@[simp, grind =] theorem add_A {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) : (G₁.add G₂).A =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks G₁.A 0 0 G₂.A) := by rfl
@[simp, grind =] theorem add_B {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) : (G₁.add G₂).B =
      Matrix.reindex finSumFinEquiv (Equiv.refl (Fin p)) (Matrix.fromRows G₁.B G₂.B) := by rfl
@[simp, grind =] theorem add_C {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) : (G₁.add G₂).C =
      Matrix.reindex (Equiv.refl (Fin q)) finSumFinEquiv (Matrix.fromCols G₁.C G₂.C) := by rfl
@[simp, grind =] theorem add_D {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) : (G₁.add G₂).D = G₁.D + G₂.D := by rfl

/-- Parallel difference $G_1 - G_2 := G_1 + (-1) \cdot G_2$. -/
def sub {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q) (G₂ : HurwitzStateSpace n₂ p q) :
    HurwitzStateSpace (n₁ + n₂) p q := G₁.add (G₂.smul (-1))
theorem sub_def {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) : G₁.sub G₂ = G₁.add (G₂.smul (-1)) := by rfl
@[simp, grind =] theorem sub_A {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) : (G₁.sub G₂).A =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks G₁.A 0 0 G₂.A) := by rfl
@[simp, grind =] theorem sub_B {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) : (G₁.sub G₂).B =
      Matrix.reindex finSumFinEquiv (Equiv.refl (Fin p)) (Matrix.fromRows G₁.B G₂.B) := by rfl
@[simp, grind =] theorem sub_C {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) : (G₁.sub G₂).C = Matrix.reindex (Equiv.refl (Fin q))
      finSumFinEquiv (Matrix.fromCols G₁.C (-G₂.C)) := by simp [sub_def]
@[simp, grind =] theorem sub_D {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) : (G₁.sub G₂).D = G₁.D - G₂.D := by
  simp [sub_def, sub_eq_add_neg]

/-- Series cascade $G_1 \circ G_2$ applying $G_2 : p \to m$ followed by $G_1 : m \to q$. -/
def comp {n₁ n₂ p m q : ℕ} (G₁ : HurwitzStateSpace n₁ m q) (G₂ : HurwitzStateSpace n₂ p m) :
    HurwitzStateSpace (n₁ + n₂) p q where
  A := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks G₁.A (G₁.B * G₂.C) 0 G₂.A)
  B := Matrix.reindex finSumFinEquiv (Equiv.refl (Fin p)) (Matrix.fromRows (G₁.B * G₂.D) G₂.B)
  C := Matrix.reindex (Equiv.refl (Fin q)) finSumFinEquiv (Matrix.fromCols G₁.C (G₁.D * G₂.C))
  D := G₁.D * G₂.D
  hurwitz := isHurwitzStable_fromBlocks_zero₂₁_fin G₁.hurwitz G₂.hurwitz

@[simp, grind =] theorem comp_A {n₁ n₂ p m q : ℕ} (G₁ : HurwitzStateSpace n₁ m q)
    (G₂ : HurwitzStateSpace n₂ p m) : (G₁.comp G₂).A = Matrix.reindex finSumFinEquiv
      finSumFinEquiv (Matrix.fromBlocks G₁.A (G₁.B * G₂.C) 0 G₂.A) := by rfl
@[simp, grind =] theorem comp_B {n₁ n₂ p m q : ℕ} (G₁ : HurwitzStateSpace n₁ m q)
    (G₂ : HurwitzStateSpace n₂ p m) : (G₁.comp G₂).B = Matrix.reindex finSumFinEquiv
      (Equiv.refl (Fin p)) (Matrix.fromRows (G₁.B * G₂.D) G₂.B) := by rfl
@[simp, grind =] theorem comp_C {n₁ n₂ p m q : ℕ} (G₁ : HurwitzStateSpace n₁ m q)
    (G₂ : HurwitzStateSpace n₂ p m) : (G₁.comp G₂).C = Matrix.reindex (Equiv.refl (Fin q))
      finSumFinEquiv (Matrix.fromCols G₁.C (G₁.D * G₂.C)) := by rfl
@[simp, grind =] theorem comp_D {n₁ n₂ p m q : ℕ} (G₁ : HurwitzStateSpace n₁ m q)
    (G₂ : HurwitzStateSpace n₂ p m) : (G₁.comp G₂).D = G₁.D * G₂.D := by rfl

/-- Zero-pad output rows from $q$ to $m \ge q$. -/
def padRows {n p q : ℕ} (m : ℕ) (_hm : q ≤ m) (G : HurwitzStateSpace n p q) :
    HurwitzStateSpace n p m where
  A := G.A; B := G.B
  C := Matrix.of fun (i : Fin m) (k : Fin n) ↦ if hi : (i : ℕ) < q then G.C ⟨i, hi⟩ k else 0
  D := Matrix.of fun (i : Fin m) (j : Fin p) ↦ if hi : (i : ℕ) < q then G.D ⟨i, hi⟩ j else 0
  hurwitz := G.hurwitz

@[simp, grind =] theorem padRows_A {n p q : ℕ} (m : ℕ) (hm : q ≤ m)
    (G : HurwitzStateSpace n p q) : (G.padRows m hm).A = G.A := by rfl
@[simp, grind =] theorem padRows_B {n p q : ℕ} (m : ℕ) (hm : q ≤ m)
    (G : HurwitzStateSpace n p q) : (G.padRows m hm).B = G.B := by rfl
@[simp, grind =] theorem padRows_C_apply {n p q : ℕ} (m : ℕ) (hm : q ≤ m)
    (G : HurwitzStateSpace n p q) (i : Fin m) (k : Fin n) :
    (G.padRows m hm).C i k = if hi : (i : ℕ) < q then G.C ⟨i, hi⟩ k else 0 := by rfl
@[simp, grind =] theorem padRows_D_apply {n p q : ℕ} (m : ℕ) (hm : q ≤ m)
    (G : HurwitzStateSpace n p q) (i : Fin m) (j : Fin p) :
    (G.padRows m hm).D i j = if hi : (i : ℕ) < q then G.D ⟨i, hi⟩ j else 0 := by rfl

/-- Pad $G$ to $\max(p, q)$ output rows and subtract $\alpha [I_p; 0]$. -/
def shiftSubId {n p q : ℕ} (α : ℝ) (G : HurwitzStateSpace n p q) :
    HurwitzStateSpace n p (max p q) where
  A := G.A; B := G.B; C := (G.padRows (max p q) (le_max_right p q)).C
  D := (G.padRows (max p q) (le_max_right p q)).D -
    Matrix.of fun (i : Fin (max p q)) (j : Fin p) ↦ if (i : ℕ) = (j : ℕ) then α else 0
  hurwitz := G.hurwitz

@[simp, grind =] theorem shiftSubId_A {n p q : ℕ} (α : ℝ) (G : HurwitzStateSpace n p q) :
    (G.shiftSubId α).A = G.A := by rfl
@[simp, grind =] theorem shiftSubId_B {n p q : ℕ} (α : ℝ) (G : HurwitzStateSpace n p q) :
    (G.shiftSubId α).B = G.B := by rfl
@[simp, grind =] theorem shiftSubId_C_apply {n p q : ℕ} (α : ℝ) (G : HurwitzStateSpace n p q)
    (i : Fin (max p q)) (k : Fin n) :
    (G.shiftSubId α).C i k = if hi : (i : ℕ) < q then G.C ⟨i, hi⟩ k else 0 := by rfl
@[simp, grind =] theorem shiftSubId_D_apply {n p q : ℕ} (α : ℝ) (G : HurwitzStateSpace n p q)
    (i : Fin (max p q)) (j : Fin p) : (G.shiftSubId α).D i j =
      (if hi : (i : ℕ) < q then G.D ⟨i, hi⟩ j else 0) -
        (if (i : ℕ) = (j : ℕ) then α else 0) := by rfl

end HurwitzStateSpace

end StateSpace

section TransferAndFrequencyResponse

private lemma isUnit_sub_complexMap_of_nonneg_re {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (s • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal).det := by
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  have heval : ((A.map Complex.ofReal).charpoly).eval s = 0 := by
    rw [Matrix.eval_charpoly]; convert hdet using 2
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [show A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) from rfl, Matrix.charpoly_map,
    Polynomial.eval_map_algebraMap] at heval
  linarith [Matrix.isHurwitzStable_iff.mp hA s heval]

private lemma complexMap_mul {k l m : ℕ} (M₁ : Matrix (Fin k) (Fin l) ℝ)
    (M₂ : Matrix (Fin l) (Fin m) ℝ) : (M₁ * M₂).map Complex.ofReal =
      M₁.map Complex.ofReal * M₂.map Complex.ofReal := by ext i j; simp [Matrix.mul_apply]
private lemma complexMap_reindex {ι₁ ι₂ κ₁ κ₂ : Type*} (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂)
    (M : Matrix ι₁ κ₁ ℝ) : (Matrix.reindex e₁ e₂ M).map Complex.ofReal =
      Matrix.reindex e₁ e₂ (M.map Complex.ofReal) := by ext i j; simp
private lemma complexMap_fromRows {ι₁ ι₂ κ : Type*} (M₁ : Matrix ι₁ κ ℝ) (M₂ : Matrix ι₂ κ ℝ) :
    (Matrix.fromRows M₁ M₂).map Complex.ofReal =
      Matrix.fromRows (M₁.map Complex.ofReal) (M₂.map Complex.ofReal) := by ext (i | i) j <;> simp
private lemma complexMap_fromCols {ι κ₁ κ₂ : Type*} (M₁ : Matrix ι κ₁ ℝ) (M₂ : Matrix ι κ₂ ℝ) :
    (Matrix.fromCols M₁ M₂).map Complex.ofReal =
      Matrix.fromCols (M₁.map Complex.ofReal) (M₂.map Complex.ofReal) := by ext i (j | j) <;> simp
private lemma reindex_mul {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*} [Fintype ι₂] [Fintype κ₂]
    (e₁ : ι₁ ≃ κ₁) (e₂ : ι₂ ≃ κ₂) (e₃ : ι₃ ≃ κ₃) (A : Matrix ι₁ ι₂ ℂ) (B : Matrix ι₂ ι₃ ℂ) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) := by
  simp [Matrix.reindex_apply]

private lemma inv_sub_complexMap_reindex_fromBlocks {n₁ n₂ : ℕ}
    {A₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ}
    {A₂ : Matrix (Fin n₂) (Fin n₂) ℝ} {s : ℂ}
    (h₁ : (s • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - A₁.map Complex.ofReal).det ≠ 0)
    (h₂ : (s • (1 : Matrix (Fin n₂) (Fin n₂) ℂ) - A₂.map Complex.ofReal).det ≠ 0) :
    (s • (1 : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) -
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks A₁ B₁₂ 0 A₂)).map Complex.ofReal)⁻¹ =
      let M₁ : Matrix (Fin n₁) (Fin n₁) ℂ := s • 1 - A₁.map Complex.ofReal
      let M₂ : Matrix (Fin n₂) (Fin n₂) ℂ := s • 1 - A₂.map Complex.ofReal
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks M₁⁻¹ (M₁⁻¹ * B₁₂.map Complex.ofReal * M₂⁻¹) 0 M₂⁻¹) := by
  set e := finSumFinEquiv (m := n₁) (n := n₂)
  set M₁ : Matrix (Fin n₁) (Fin n₁) ℂ := s • 1 - A₁.map Complex.ofReal
  set M₂ : Matrix (Fin n₂) (Fin n₂) ℂ := s • 1 - A₂.map Complex.ofReal
  have hM : s • (1 : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) -
      (Matrix.reindex e e (Matrix.fromBlocks A₁ B₁₂ 0 A₂)).map Complex.ofReal =
      Matrix.reindex e e (Matrix.fromBlocks M₁ (-(B₁₂.map Complex.ofReal)) 0 M₂) := by
    ext i j; obtain ⟨a, rfl⟩ := e.surjective i; obtain ⟨b, rfl⟩ := e.surjective j
    rcases a with a | a <;> rcases b with b | b <;>
      simp [M₁, M₂, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [hM]; refine Matrix.inv_eq_right_inv ?_; rw [reindex_mul, Matrix.fromBlocks_multiply]
  have hu₁ := isUnit_iff_ne_zero.mpr h₁; have hu₂ := isUnit_iff_ne_zero.mpr h₂
  have h12 : M₁ * (M₁⁻¹ * B₁₂.map Complex.ofReal * M₂⁻¹) +
      -(B₁₂.map Complex.ofReal) * M₂⁻¹ = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M₁ hu₁,
      Matrix.one_mul, Matrix.neg_mul, add_neg_cancel]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
    Matrix.mul_nonsing_inv M₁ hu₁, Matrix.mul_nonsing_inv M₂ hu₂, h12, Matrix.fromBlocks_one]
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

/-- Complex transfer function matrix $G(s) = C (s I_n - A)^{-1} B + D \in \mathbb{C}^{q \times p}$
of a Hurwitz state-space realization $G$. -/
def transferMatrix {n p q : ℕ} (G : HurwitzStateSpace n p q) (s : ℂ) : Matrix (Fin q) (Fin p) ℂ :=
  G.C.map Complex.ofReal * (s • (1 : Matrix (Fin n) (Fin n) ℂ) - G.A.map Complex.ofReal)⁻¹ *
      G.B.map Complex.ofReal + G.D.map Complex.ofReal
theorem transferMatrix_def {n p q : ℕ} (G : HurwitzStateSpace n p q) (s : ℂ) :
    transferMatrix G s = G.C.map Complex.ofReal *
      (s • (1 : Matrix (Fin n) (Fin n) ℂ) - G.A.map Complex.ofReal)⁻¹ *
        G.B.map Complex.ofReal + G.D.map Complex.ofReal := by rfl
@[simp, grind =] theorem transferMatrix_zero (p q : ℕ) (s : ℂ) :
    transferMatrix (HurwitzStateSpace.zero p q) s = 0 := by ext i j; simp [transferMatrix_def]
@[simp, grind =] theorem transferMatrix_constMatrix {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (s : ℂ) : transferMatrix (HurwitzStateSpace.constMatrix M) s = M.map Complex.ofReal := by
  ext i j; simp [transferMatrix_def]
@[simp, grind =] theorem transferMatrix_smul {n p q : ℕ} (c : ℝ) (G : HurwitzStateSpace n p q)
    (s : ℂ) : transferMatrix (G.smul c) s = (c : ℂ) • transferMatrix G s := by
  have hsmul : ∀ {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ),
      (c • M).map Complex.ofReal = (c : ℂ) • M.map Complex.ofReal := fun M ↦ by ext i j; simp
  rw [transferMatrix_def, transferMatrix_def, HurwitzStateSpace.smul_A, HurwitzStateSpace.smul_B,
    HurwitzStateSpace.smul_C, HurwitzStateSpace.smul_D, hsmul, hsmul,
    Matrix.smul_mul, Matrix.smul_mul, smul_add]

/-- Additivity of `transferMatrix` at any non-pole frequency $s \in \mathbb{C}$. -/
theorem transferMatrix_add_of_det_ne_zero {n₁ n₂ p q : ℕ}
    (G₁ : HurwitzStateSpace n₁ p q) (G₂ : HurwitzStateSpace n₂ p q) {s : ℂ}
    (h₁ : (s • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - G₁.A.map Complex.ofReal).det ≠ 0)
    (h₂ : (s • (1 : Matrix (Fin n₂) (Fin n₂) ℂ) - G₂.A.map Complex.ofReal).det ≠ 0) :
    transferMatrix (G₁.add G₂) s = transferMatrix G₁ s + transferMatrix G₂ s := by
  rw [transferMatrix_def, transferMatrix_def, transferMatrix_def, HurwitzStateSpace.add_A,
    inv_sub_complexMap_reindex_fromBlocks h₁ h₂, HurwitzStateSpace.add_B,
    HurwitzStateSpace.add_C, HurwitzStateSpace.add_D, complexMap_reindex, complexMap_reindex,
    complexMap_fromRows, complexMap_fromCols,
    show (G₁.D + G₂.D).map Complex.ofReal = G₁.D.map Complex.ofReal + G₂.D.map Complex.ofReal by
      ext i j; simp,
    show (0 : Matrix (Fin n₁) (Fin n₂) ℝ).map Complex.ofReal = 0 by ext i j; simp]
  dsimp only; rw [Matrix.mul_zero, Matrix.zero_mul, reindex_mul, Matrix.fromCols_mul_fromBlocks,
    reindex_mul, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, Matrix.reindex_refl_refl]; abel_nf
/-- Additivity of `transferMatrix` throughout the closed right half-plane $\mathrm{Re}\,s \ge 0$. -/
theorem transferMatrix_add {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) {s : ℂ} (hs : 0 ≤ s.re) :
    transferMatrix (G₁.add G₂) s = transferMatrix G₁ s + transferMatrix G₂ s :=
  transferMatrix_add_of_det_ne_zero G₁ G₂
    (isUnit_sub_complexMap_of_nonneg_re G₁.hurwitz hs).ne_zero
    (isUnit_sub_complexMap_of_nonneg_re G₂.hurwitz hs).ne_zero

/-- Subtraction law for `transferMatrix` at any non-pole frequency $s \in \mathbb{C}$. -/
theorem transferMatrix_sub_of_det_ne_zero {n₁ n₂ p q : ℕ}
    (G₁ : HurwitzStateSpace n₁ p q) (G₂ : HurwitzStateSpace n₂ p q) {s : ℂ}
    (h₁ : (s • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - G₁.A.map Complex.ofReal).det ≠ 0)
    (h₂ : (s • (1 : Matrix (Fin n₂) (Fin n₂) ℂ) - G₂.A.map Complex.ofReal).det ≠ 0) :
    transferMatrix (G₁.sub G₂) s = transferMatrix G₁ s - transferMatrix G₂ s := by
  rw [HurwitzStateSpace.sub_def, transferMatrix_add_of_det_ne_zero G₁ (G₂.smul (-1)) h₁
    (by simpa using h₂), transferMatrix_smul]; simp [sub_eq_add_neg]
/-- Subtraction law for `transferMatrix` throughout $\mathrm{Re}\,s \ge 0$. -/
theorem transferMatrix_sub {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) {s : ℂ} (hs : 0 ≤ s.re) :
    transferMatrix (G₁.sub G₂) s = transferMatrix G₁ s - transferMatrix G₂ s :=
  transferMatrix_sub_of_det_ne_zero G₁ G₂
    (isUnit_sub_complexMap_of_nonneg_re G₁.hurwitz hs).ne_zero
    (isUnit_sub_complexMap_of_nonneg_re G₂.hurwitz hs).ne_zero

/-- Multiplicativity of `transferMatrix` under series cascade at any non-pole $s \in \mathbb{C}$. -/
theorem transferMatrix_comp_of_det_ne_zero {n₁ n₂ p m q : ℕ}
    (G₁ : HurwitzStateSpace n₁ m q) (G₂ : HurwitzStateSpace n₂ p m) {s : ℂ}
    (h₁ : (s • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - G₁.A.map Complex.ofReal).det ≠ 0)
    (h₂ : (s • (1 : Matrix (Fin n₂) (Fin n₂) ℂ) - G₂.A.map Complex.ofReal).det ≠ 0) :
    transferMatrix (G₁.comp G₂) s = transferMatrix G₁ s * transferMatrix G₂ s := by
  rw [transferMatrix_def, transferMatrix_def, transferMatrix_def, HurwitzStateSpace.comp_A,
    inv_sub_complexMap_reindex_fromBlocks h₁ h₂, HurwitzStateSpace.comp_B,
    HurwitzStateSpace.comp_C, HurwitzStateSpace.comp_D, complexMap_reindex, complexMap_reindex,
    complexMap_fromRows, complexMap_fromCols]
  simp_rw [complexMap_mul]
  rw [reindex_mul, Matrix.fromCols_mul_fromBlocks, reindex_mul, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, Matrix.reindex_refl_refl, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]; abel_nf
/-- Multiplicativity of `transferMatrix` under series cascade throughout $\mathrm{Re}\,s \ge 0$. -/
theorem transferMatrix_comp {n₁ n₂ p m q : ℕ} (G₁ : HurwitzStateSpace n₁ m q)
    (G₂ : HurwitzStateSpace n₂ p m) {s : ℂ} (hs : 0 ≤ s.re) :
    transferMatrix (G₁.comp G₂) s = transferMatrix G₁ s * transferMatrix G₂ s :=
  transferMatrix_comp_of_det_ne_zero G₁ G₂
    (isUnit_sub_complexMap_of_nonneg_re G₁.hurwitz hs).ne_zero
    (isUnit_sub_complexMap_of_nonneg_re G₂.hurwitz hs).ne_zero

/-- Row padding zero-extends the entries of `transferMatrix` for all $s \in \mathbb{C}$. -/
@[simp, grind =] theorem transferMatrix_padRows_apply {n p q : ℕ} (m : ℕ) (hm : q ≤ m)
    (G : HurwitzStateSpace n p q) (s : ℂ) (i : Fin m) (j : Fin p) :
    transferMatrix (G.padRows m hm) s i j =
      if hi : (i : ℕ) < q then transferMatrix G s ⟨i, hi⟩ j else 0 := by
  by_cases hi : (i : ℕ) < q <;>
    simp [transferMatrix_def, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, hi]
/-- Matrix form of `transferMatrix_padRows`. -/
theorem transferMatrix_padRows {n p q : ℕ} (m : ℕ) (hm : q ≤ m) (G : HurwitzStateSpace n p q)
    (s : ℂ) : transferMatrix (G.padRows m hm) s = Matrix.of fun (i : Fin m) (j : Fin p) ↦
      if hi : (i : ℕ) < q then transferMatrix G s ⟨i, hi⟩ j else 0 :=
  Matrix.ext fun i j ↦ transferMatrix_padRows_apply m hm G s i j
@[simp, grind =] theorem transferMatrix_shiftSubId_apply {n p q : ℕ} (α : ℝ)
    (G : HurwitzStateSpace n p q) (s : ℂ) (i : Fin (max p q)) (j : Fin p) :
    transferMatrix (G.shiftSubId α) s i j =
      (if hi : (i : ℕ) < q then transferMatrix G s ⟨i, hi⟩ j else 0) -
        (if (i : ℕ) = (j : ℕ) then (α : ℂ) else 0) := by
  rw [transferMatrix_def, transferMatrix_def]
  by_cases hi : (i : ℕ) < q <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
      HurwitzStateSpace.shiftSubId_A, HurwitzStateSpace.shiftSubId_B,
      HurwitzStateSpace.shiftSubId_C_apply, HurwitzStateSpace.shiftSubId_D_apply,
      hi, ↓reduceDIte] <;>
    by_cases hij : (i : ℕ) = (j : ℕ) <;> simp [hij]
  ring

/-- Imaginary-axis frequency response $G(i\omega) \in \mathbb{C}^{q \times p}$ of $G$. -/
def freqResp {n p q : ℕ} (G : HurwitzStateSpace n p q) (ω : ℝ) : Matrix (Fin q) (Fin p) ℂ :=
  transferMatrix G (Complex.I * (ω : ℂ))
theorem freqResp_def {n p q : ℕ} (G : HurwitzStateSpace n p q) (ω : ℝ) :
    freqResp G ω = transferMatrix G (Complex.I * (ω : ℂ)) := by rfl

/-- Entrywise evaluation of `freqResp G ω i j`. -/
theorem freqResp_apply {n p q : ℕ} (G : HurwitzStateSpace n p q) (ω : ℝ) (i : Fin q) (j : Fin p) :
    freqResp G ω i j = dotProduct (Complex.ofReal ∘ G.C i)
      (((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        G.A.map Complex.ofReal)⁻¹ *ᵥ (Complex.ofReal ∘ fun k ↦ G.B k j)) + (G.D i j : ℂ) := by
  rw [freqResp_def, transferMatrix_def]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec, dotProduct,
    Function.comp_apply]
  congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
private lemma freqResp_entry_fun {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (i : Fin q) (j : Fin p) : (fun ω : ℝ ↦ freqResp G ω i j) =
      fun ω : ℝ ↦ Matrix.sisoFreqResp G.A (fun k ↦ G.B k j) (G.C i) ω + (G.D i j : ℂ) :=
  funext fun ω ↦ by rw [freqResp_apply, Matrix.sisoFreqResp_def]

@[simp, grind =] theorem freqResp_zero (p q : ℕ) (ω : ℝ) :
    freqResp (HurwitzStateSpace.zero p q) ω = 0 := transferMatrix_zero p q _
@[simp, grind =] theorem freqResp_constMatrix {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) (ω : ℝ) :
    freqResp (HurwitzStateSpace.constMatrix M) ω = M.map Complex.ofReal :=
  transferMatrix_constMatrix M _
@[simp, grind =] theorem freqResp_smul {n p q : ℕ} (c : ℝ) (G : HurwitzStateSpace n p q)
    (ω : ℝ) : freqResp (G.smul c) ω = (c : ℂ) • freqResp G ω := transferMatrix_smul c G _
@[simp, grind =] theorem freqResp_add {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) (ω : ℝ) :
    freqResp (G₁.add G₂) ω = freqResp G₁ ω + freqResp G₂ ω :=
  transferMatrix_add G₁ G₂ (by simp [Complex.mul_re])
@[simp, grind =] theorem freqResp_sub {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) (ω : ℝ) :
    freqResp (G₁.sub G₂) ω = freqResp G₁ ω - freqResp G₂ ω :=
  transferMatrix_sub G₁ G₂ (by simp [Complex.mul_re])
@[simp, grind =] theorem freqResp_comp {n₁ n₂ p m q : ℕ} (G₁ : HurwitzStateSpace n₁ m q)
    (G₂ : HurwitzStateSpace n₂ p m) (ω : ℝ) :
    freqResp (G₁.comp G₂) ω = freqResp G₁ ω * freqResp G₂ ω :=
  transferMatrix_comp G₁ G₂ (by simp [Complex.mul_re])
theorem freqResp_padRows {n p q : ℕ} (m : ℕ) (hm : q ≤ m) (G : HurwitzStateSpace n p q)
    (ω : ℝ) : freqResp (G.padRows m hm) ω = Matrix.of fun (i : Fin m) (j : Fin p) ↦
      if hi : (i : ℕ) < q then freqResp G ω ⟨i, hi⟩ j else 0 :=
  transferMatrix_padRows m hm G _
@[simp, grind =] theorem freqResp_shiftSubId_apply {n p q : ℕ} (α : ℝ)
    (G : HurwitzStateSpace n p q) (ω : ℝ) (i : Fin (max p q)) (j : Fin p) :
    freqResp (G.shiftSubId α) ω i j =
      (if hi : (i : ℕ) < q then freqResp G ω ⟨i, hi⟩ j else 0) -
        (if (i : ℕ) = (j : ℕ) then (α : ℂ) else 0) :=
  transferMatrix_shiftSubId_apply α G _ i j

/-- Continuity of the imaginary-axis frequency response $\omega \mapsto G(i\omega)$. -/
theorem continuous_freqResp {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    Continuous (freqResp G) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    rw [freqResp_entry_fun]
    exact (Matrix.continuous_sisoFreqResp_of_isHurwitzStable G.hurwitz (fun k ↦ G.B k j)
      (G.C i)).add continuous_const
/-- High-frequency limit $\lim_{\omega \to +\infty} G(i\omega) = D$. -/
theorem tendsto_freqResp_atTop {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    Tendsto (freqResp G) atTop (𝓝 (G.D.map Complex.ofReal)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
    rw [freqResp_entry_fun]
    simpa using (Matrix.tendsto_sisoFreqResp_atTop_zero G.A (fun k ↦ G.B k j) (G.C i)).add
      tendsto_const_nhds
/-- High-frequency limit $\lim_{\omega \to -\infty} G(i\omega) = D$. -/
theorem tendsto_freqResp_atBot {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    Tendsto (freqResp G) atBot (𝓝 (G.D.map Complex.ofReal)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
    rw [freqResp_entry_fun]
    simpa using (Matrix.tendsto_sisoFreqResp_atBot_zero G.A (fun k ↦ G.B k j) (G.C i)).add
      tendsto_const_nhds

end TransferAndFrequencyResponse

/-! ### 2. Singular value gains and $H_\infty$ bounds -/

section SingularValuesAndHInf

/-- Largest singular value $\overline{\sigma}(M) = \sigma_0(M)$ of a $q \times p$ matrix $M$. -/
def maxSingularValue {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℂ) : ℝ :=
  M.toEuclideanLin.singularValues 0
theorem maxSingularValue_def {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℂ) :
    maxSingularValue M = M.toEuclideanLin.singularValues 0 := by rfl
theorem maxSingularValue_nonneg {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℂ) :
    0 ≤ maxSingularValue M := LinearMap.singularValues_nonneg _ 0

/-- Operator norm identification via `TauCeti`'s Eckart–Young theorem. -/
theorem norm_toContinuousLinearMap_toEuclideanLin_eq_maxSingularValue {p q : ℕ}
    (M : Matrix (Fin q) (Fin p) ℂ) :
    ‖LinearMap.toContinuousLinearMap M.toEuclideanLin‖ = maxSingularValue M :=
  LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero M.toEuclideanLin
/-- Euclidean operator upper bound `‖M.toEuclideanLin v‖ ≤ maxSingularValue M * ‖v‖`. -/
theorem norm_toEuclideanLin_le_maxSingularValue {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℂ)
    (v : EuclideanSpace ℂ (Fin p)) : ‖M.toEuclideanLin v‖ ≤ maxSingularValue M * ‖v‖ := by
  rw [← norm_toContinuousLinearMap_toEuclideanLin_eq_maxSingularValue M]
  exact (LinearMap.toContinuousLinearMap M.toEuclideanLin).le_opNorm v

/-- Smallest singular value $\underline{\sigma}(M)$ of $M \in \mathbb{C}^{q \times p}$:
$0$ when $p = 0$, and $\sigma_{p - 1}(M)$ otherwise. -/
def minSingularValue {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℂ) : ℝ :=
  if p = 0 then 0 else M.toEuclideanLin.singularValues (p - 1)
theorem minSingularValue_def {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℂ) :
    minSingularValue M = if p = 0 then 0 else M.toEuclideanLin.singularValues (p - 1) := by rfl
theorem minSingularValue_nonneg {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℂ) :
    0 ≤ minSingularValue M := by
  rw [minSingularValue_def]; split_ifs
  exacts [le_rfl, LinearMap.singularValues_nonneg _ _]
/-- For flat matrices ($q < p$), `minSingularValue M = 0`. -/
theorem minSingularValue_eq_zero_of_lt {p q : ℕ} (hq : q < p) (M : Matrix (Fin q) (Fin p) ℂ) :
    minSingularValue M = 0 := by
  rw [minSingularValue_def]; split_ifs
  · rfl
  · exact M.toEuclideanLin.singularValues_of_finrank_le_right
      (by rw [finrank_euclideanSpace_fin]; omega)
theorem minSingularValue_le_maxSingularValue {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℂ) :
    minSingularValue M ≤ maxSingularValue M := by
  rw [minSingularValue_def, maxSingularValue_def]; split_ifs
  exacts [LinearMap.singularValues_nonneg _ _,
    M.toEuclideanLin.singularValues_antitone (Nat.zero_le _)]
/-- Euclidean lower coercivity bound `minSingularValue M * ‖v‖ ≤ ‖M.toEuclideanLin v‖`. -/
theorem minSingularValue_mul_norm_le {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℂ)
    (v : EuclideanSpace ℂ (Fin p)) : minSingularValue M * ‖v‖ ≤ ‖M.toEuclideanLin v‖ := by
  rw [minSingularValue_def]; split_ifs with hp
  · simp
  · refine M.toEuclideanLin.singularValues_mul_norm_le_norm_apply ?_
    rw [OrthonormalBasis.mem_spanIndices_iff]; intro i hi
    have hilt : (i : ℕ) < p := i.isLt.trans_eq finrank_euclideanSpace_fin
    exact absurd (by omega : (i : ℕ) ≤ p - 1) hi

private lemma opNorm_toEuclideanLin_le_sum_norm {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℂ) :
    ‖LinearMap.toContinuousLinearMap M.toEuclideanLin‖ ≤ ∑ i : Fin q, ∑ j : Fin p, ‖M i j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hy : ∀ y : EuclideanSpace ℂ (Fin q), ‖y‖ ≤ ∑ i : Fin q, ‖y i‖ := fun y ↦
    (congrArg norm (by ext j; simp [Pi.single_apply] :
        y = ∑ i : Fin q, y i • EuclideanSpace.single i (1 : ℂ))).trans_le
      ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, EuclideanSpace.orthonormal_single.1 i, mul_one]))
  refine (hy _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
  rw [show ((LinearMap.toContinuousLinearMap M.toEuclideanLin) v) i =
      ∑ j : Fin p, M i j * v j by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg _))).trans_eq
    (Finset.sum_mul _ _ _).symm

/-- Weyl perturbation bound for `maxSingularValue`. -/
theorem abs_maxSingularValue_sub_le {p q : ℕ} (M₁ M₂ : Matrix (Fin q) (Fin p) ℂ) :
    |maxSingularValue M₁ - maxSingularValue M₂| ≤
      ‖LinearMap.toContinuousLinearMap (M₁ - M₂).toEuclideanLin‖ := by
  simpa [maxSingularValue_def, map_sub] using
    LinearMap.abs_singularValues_sub_singularValues_le M₁.toEuclideanLin M₂.toEuclideanLin 0
/-- Weyl perturbation bound for `minSingularValue`. -/
theorem abs_minSingularValue_sub_le {p q : ℕ} (M₁ M₂ : Matrix (Fin q) (Fin p) ℂ) :
    |minSingularValue M₁ - minSingularValue M₂| ≤
      ‖LinearMap.toContinuousLinearMap (M₁ - M₂).toEuclideanLin‖ := by
  rw [minSingularValue_def, minSingularValue_def]; split_ifs
  · simp
  · simpa [map_sub] using LinearMap.abs_singularValues_sub_singularValues_le
      M₁.toEuclideanLin M₂.toEuclideanLin (p - 1)

private lemma continuous_singularValue_of_lip {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (f : Matrix (Fin q) (Fin p) ℂ → ℝ)
    (hf : ∀ M₁ M₂, |f M₁ - f M₂| ≤ ‖LinearMap.toContinuousLinearMap (M₁ - M₂).toEuclideanLin‖) :
    Continuous fun ω : ℝ ↦ f (freqResp G ω) := by
  rw [Metric.continuous_iff]; intro ω₀ ε hε
  let err : ℝ → ℝ := fun ω ↦ ∑ i : Fin q, ∑ j : Fin p, ‖(freqResp G ω - freqResp G ω₀) i j‖
  have hcont : Continuous err := continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ (((continuous_apply j).comp
      ((continuous_apply i).comp (continuous_freqResp G))).sub continuous_const).norm
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont ω₀ ε hε
  refine ⟨δ, hδ, fun ω hω ↦ (hf (freqResp G ω) (freqResp G ω₀)).trans_lt
    ((opNorm_toEuclideanLin_le_sum_norm _).trans_lt ((le_abs_self (err ω)).trans_lt ?_))⟩
  simpa [err] using hball ω hω

/-- Continuity of $\omega \mapsto \overline{\sigma}(G(i\omega))$. -/
theorem continuous_maxSingularValue_freqResp {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    Continuous fun ω : ℝ ↦ maxSingularValue (freqResp G ω) :=
  continuous_singularValue_of_lip G maxSingularValue abs_maxSingularValue_sub_le
/-- Continuity of $\omega \mapsto \underline{\sigma}(G(i\omega))$. -/
theorem continuous_minSingularValue_freqResp {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    Continuous fun ω : ℝ ↦ minSingularValue (freqResp G ω) :=
  continuous_singularValue_of_lip G minSingularValue abs_minSingularValue_sub_le

private lemma tendsto_sum_norm_freqResp_sub_zero {n p q : ℕ} (G : HurwitzStateSpace n p q)
    {l : Filter ℝ} (hl : Tendsto (freqResp G) l (𝓝 (G.D.map Complex.ofReal))) :
    Tendsto (fun ω : ℝ ↦ ∑ i : Fin q, ∑ j : Fin p, ‖(freqResp G ω - G.D.map Complex.ofReal) i j‖)
      l (𝓝 0) := by
  have hsub := hl.sub (tendsto_const_nhds (x := G.D.map Complex.ofReal)); rw [sub_self] at hsub
  rw [show (0 : ℝ) = ∑ _i : Fin q, ∑ _j : Fin p, (0 : ℝ) by simp]
  exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ by
    simpa using ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hsub) i)) j).norm

/-- Boundedness above of $\omega \mapsto \overline{\sigma}(G(i\omega))$ on $\mathbb{R}$. -/
theorem bddAbove_maxSingularValue_freqResp {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    BddAbove (Set.range fun ω : ℝ ↦ maxSingularValue (freqResp G ω)) := by
  let Dℂ : Matrix (Fin q) (Fin p) ℂ := G.D.map Complex.ofReal
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((tendsto_sum_norm_freqResp_sub_zero G
    (tendsto_freqResp_atTop G)).eventually (Iic_mem_nhds zero_lt_one))
  obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp ((tendsto_sum_norm_freqResp_sub_zero G
    (tendsto_freqResp_atBot G)).eventually (Iic_mem_nhds zero_lt_one))
  set M : ℝ := max (max M₁ (-M₂)) 0
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.image (continuous_maxSingularValue_freqResp G)).bddAbove
  refine ⟨max B₀ (maxSingularValue Dℂ + 1), ?_⟩; rintro _ ⟨ω, rfl⟩
  by_cases hIcc : ω ∈ Icc (-M) M
  · exact (hB₀ ⟨ω, hIcc, rfl⟩).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hIcc
    have herr : ∑ i : Fin q, ∑ j : Fin p, ‖(freqResp G ω - Dℂ) i j‖ ≤ 1 := hIcc.elim
      (fun h ↦ hM₂ ω (h.le.trans (neg_le.mp ((le_max_right M₁ (-M₂)).trans (le_max_left _ 0)))))
      (fun h ↦ hM₁ ω (((le_max_left M₁ (-M₂)).trans (le_max_left _ 0)).trans h.le))
    have hdiff := (le_abs_self _).trans ((abs_maxSingularValue_sub_le (freqResp G ω) Dℂ).trans
      (opNorm_toEuclideanLin_le_sum_norm _))
    exact le_max_of_le_right (by linarith)
/-- Boundedness below of $\omega \mapsto \underline{\sigma}(G(i\omega))$ on $\mathbb{R}$. -/
theorem bddBelow_minSingularValue_freqResp {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    BddBelow (Set.range fun ω : ℝ ↦ minSingularValue (freqResp G ω)) :=
  ⟨0, by rintro _ ⟨ω, rfl⟩; exact minSingularValue_nonneg _⟩

/-- The $H_\infty$ norm $\sup_{\omega \in \mathbb{R}} \overline{\sigma}(G(i\omega))$ of $G$. -/
def hInfNorm {n p q : ℕ} (G : HurwitzStateSpace n p q) : ℝ :=
  ⨆ ω : ℝ, maxSingularValue (freqResp G ω)
theorem hInfNorm_def {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    hInfNorm G = ⨆ ω : ℝ, maxSingularValue (freqResp G ω) := by rfl
theorem maxSingularValue_freqResp_le_hInfNorm {n p q : ℕ} (G : HurwitzStateSpace n p q) (ω : ℝ) :
    maxSingularValue (freqResp G ω) ≤ hInfNorm G :=
  le_ciSup (bddAbove_maxSingularValue_freqResp G) ω
theorem hInfNorm_nonneg {n p q : ℕ} (G : HurwitzStateSpace n p q) : 0 ≤ hInfNorm G :=
  (maxSingularValue_nonneg (freqResp G 0)).trans (maxSingularValue_freqResp_le_hInfNorm G 0)

/-- The $H_\infty$ minimum singular value gain
$\inf_{\omega \in \mathbb{R}} \underline{\sigma}(G(i\omega))$ of $G$. -/
def hInfMinGain {n p q : ℕ} (G : HurwitzStateSpace n p q) : ℝ :=
  ⨅ ω : ℝ, minSingularValue (freqResp G ω)
theorem hInfMinGain_def {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    hInfMinGain G = ⨅ ω : ℝ, minSingularValue (freqResp G ω) := by rfl
theorem hInfMinGain_le_minSingularValue_freqResp {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (ω : ℝ) : hInfMinGain G ≤ minSingularValue (freqResp G ω) :=
  ciInf_le (bddBelow_minSingularValue_freqResp G) ω
theorem hInfMinGain_nonneg {n p q : ℕ} (G : HurwitzStateSpace n p q) : 0 ≤ hInfMinGain G :=
  le_ciInf fun ω ↦ minSingularValue_nonneg (freqResp G ω)
theorem hInfMinGain_le_hInfNorm {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    hInfMinGain G ≤ hInfNorm G := (hInfMinGain_le_minSingularValue_freqResp G 0).trans
  ((minSingularValue_le_maxSingularValue _).trans (maxSingularValue_freqResp_le_hInfNorm G 0))

end SingularValuesAndHInf

/-! ### 3. Causal half-line $L_2$ convolution operator and Plancherel bounds -/

section CausalConvolution

private abbrev L2C (E : Type*) [NormedAddCommGroup E] := Lp E 2 (volume : Measure ℝ)
private abbrev FT {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f : L2C E) : L2C E := Lp.fourierTransformₗᵢ ℝ E f
private abbrev projL2C (m : ℕ) (i : Fin m) : L2C (EuclideanSpace ℂ (Fin m)) →L[ℂ] L2C ℂ :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m ↦ ℂ) i).compLpL 2 volume
private abbrev mulℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
private abbrev kDot {n p q : ℕ} (G : HurwitzStateSpace n p q) (i : Fin q) (j : Fin p)
    (s : ℝ) : ℝ := dotProduct (G.C i) (NormedSpace.exp (s • G.A) *ᵥ fun k ↦ G.B k j)
private abbrev cInt {n p q : ℕ} (G : HurwitzStateSpace n p q) (u : VectorL2 (Fin p))
    (t s : ℝ) : Fin q → ℝ :=
  G.C *ᵥ (NormedSpace.exp ((t - s) • G.A) *ᵥ (G.B *ᵥ WithLp.ofLp (u s)))

private lemma ae_volume_of_ae_halfLine {P : ℝ → Prop} (h : ∀ᵐ t ∂halfLineMeasure, P t) :
    ∀ᵐ t ∂volume, t ∈ Set.Ici (0 : ℝ) → P t := by
  rw [ae_iff] at h; nth_rw 1 [halfLineMeasure_def] at h; rw [← ae_iff] at h
  exact (ae_restrict_iff' measurableSet_Ici).mp h
private lemma matrix_mulVec_entry {n p q : ℕ} (C : Matrix (Fin q) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) (i : Fin q) :
    (C *ᵥ (M *ᵥ (B *ᵥ v))) i = ∑ j : Fin p, dotProduct (C i) (M *ᵥ fun k ↦ B k j) * v j := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  conv_lhs => enter [2, k]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
private def impulseKernel {n p q : ℕ} (G : HurwitzStateSpace n p q) (i : Fin q) (j : Fin p)
    (t : ℝ) : ℂ := if 0 ≤ t then Complex.ofReal (kDot G i j t) else 0
private lemma continuous_exp_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ b :=
  continuous_iff_continuousAt.mpr fun t ↦ (Matrix.hasDerivAt_exp_smul_mulVec A b t).continuousAt

private lemma integrable_impulseKernel {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (i : Fin q) (j : Fin p) : Integrable (impulseKernel G i j) volume := by
  obtain ⟨C₀, α, hC₀, hα, hdec⟩ := G.hurwitz.exists_exp_mulVec_decay
  let b : Fin n → ℝ := fun k ↦ G.B k j; let r : Fin n → ℝ := G.C i
  have hh_meas : AEStronglyMeasurable (impulseKernel G i j) volume := by
    rw [show impulseKernel G i j = Set.indicator (Set.Ici 0)
        (fun t ↦ Complex.ofReal (dotProduct r (NormedSpace.exp (t • G.A) *ᵥ b))) from by
      ext t; by_cases ht : 0 ≤ t <;> simp [impulseKernel, kDot, ht, r, b]]
    exact ((Complex.continuous_ofReal.comp (Continuous.dotProduct continuous_const
      (continuous_exp_mulVec G.A b))).measurable.indicator measurableSet_Ici).aestronglyMeasurable
  refine ((integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_exp_mul_Ioi
    (neg_lt_zero.mpr hα) 0).const_mul ((∑ k : Fin n, |r k|) * (C₀ * ‖b‖)))).mono' hh_meas ?_
  filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by simp [ae_iff]] with t ht0
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · simp [impulseKernel, not_le.mpr hneg, not_lt.mpr hneg.le]
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
    simp only [impulseKernel, kDot, hpos.le, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    have hcomp : ∀ k : Fin n, |r k * (NormedSpace.exp (t • G.A) *ᵥ b) k| ≤
        |r k| * ‖NormedSpace.exp (t • G.A) *ᵥ b‖ := fun k ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (NormedSpace.exp (t • G.A) *ᵥ b) k)
        (abs_nonneg _)
    exact ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hcomp k).trans
      (Finset.sum_mul _ _ _).symm.le)).trans ((mul_le_mul_of_nonneg_left (hdec b t hpos.le)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq (by ring))

private lemma fourier_impulseKernel {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (i : Fin q) (j : Fin p) (ξ : ℝ) :
    (G.D i j : ℂ) + 𝓕 (impulseKernel G i j) ξ = freqResp G (2 * Real.pi * ξ) i j := by
  obtain ⟨C₀, α, hC₀, hα, hdec⟩ := G.hurwitz.exists_exp_mulVec_decay
  let b : Fin n → ℝ := fun k ↦ G.B k j; let r : Fin n → ℝ := G.C i
  let z : ℂ := Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)
  let Aℂ : Matrix (Fin n) (Fin n) ℂ := G.A.map Complex.ofReal
  let bℂ : Fin n → ℂ := Complex.ofReal ∘ b; let rℂ : Fin n → ℂ := Complex.ofReal ∘ r
  let w : ℝ → Fin n → ℂ := fun t ↦
    Complex.exp (-(z * t)) • (Complex.ofReal ∘ (NormedSpace.exp (t • G.A) *ᵥ b))
  have hw_norm : ∀ {t : ℝ}, 0 ≤ t → ‖w t‖ ≤ (C₀ * ‖b‖) * Real.exp (-α * t) := fun {t} ht ↦ by
    rw [norm_smul, Complex.norm_exp, show (-(z * (t : ℂ))).re = 0 by simp [z, Complex.mul_re],
      Real.exp_zero, one_mul, show ‖(Complex.ofReal ∘ (NormedSpace.exp (t • G.A) *ᵥ b) :
        Fin n → ℂ)‖ = ‖NormedSpace.exp (t • G.A) *ᵥ b‖ by simp [Pi.norm_def]]
    exact hdec b t ht
  have hw_tendsto : Tendsto w atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_ge_atTop (0 : ℝ) |>.mono fun _ ↦ hw_norm)
      (by simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul (C₀ * ‖b‖))
  have hw_int : IntegrableOn w (Set.Ioi 0) volume :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul (C₀ * ‖b‖)).mono'
      ((Complex.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
        Complex.continuous_ofReal))).smul (continuous_pi fun k ↦ Complex.continuous_ofReal.comp
        ((continuous_apply k).comp (continuous_exp_mulVec G.A b)))).aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioi |>.mono fun _ ht ↦ hw_norm (le_of_lt ht))
  let Mz : Matrix (Fin n) (Fin n) ℂ := z • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂ
  let L_Mz : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    (Mz.mulVecLin.restrictScalars ℝ).toContinuousLinearMap
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (-(L_Mz (w t))) t := fun t ↦ by
    have hd_arg : HasDerivAt (fun ζ : ℂ ↦ -(z * ζ)) (-z) (t : ℂ) :=
      (((hasDerivAt_id (t : ℂ)).const_mul z).neg).congr_deriv (by ring)
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(z * s)))
        (-z * Complex.exp (-(z * t))) t := by
      simpa [mul_comm] using ((Complex.hasDerivAt_exp _).comp (t : ℂ) hd_arg).comp_ofReal
    have hd_real : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • G.A) *ᵥ b)
        (G.A *ᵥ (NormedSpace.exp (t • G.A) *ᵥ b)) t := by
      simpa [Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec G.A b t
    have hd_vec : HasDerivAt
        (fun s : ℝ ↦ (Complex.ofReal ∘ (NormedSpace.exp (s • G.A) *ᵥ b) : Fin n → ℂ))
        (Aℂ *ᵥ (Complex.ofReal ∘ (NormedSpace.exp (t • G.A) *ᵥ b))) t :=
      hasDerivAt_pi.mpr fun k ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_pi.mp hd_real) k)).congr_deriv (by simp [Aℂ, Matrix.mulVec, dotProduct])
    refine (hd_exp.smul hd_vec).congr_deriv ?_; ext k; simp [L_Mz, Mz, w]; ring
  have hioi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hw_deriv t)
    ((-L_Mz).integrable_comp hw_int) hw_tendsto
  have hpull : (∫ t in Set.Ioi (0 : ℝ), -(L_Mz (w t))) = -(L_Mz (∫ t in Set.Ioi 0, w t)) :=
    (-L_Mz).integral_comp_comm hw_int
  rw [hpull, show w 0 = bℂ by ext k; simp [w, bℂ], zero_sub] at hioi
  have hMz_eq : Mz *ᵥ (∫ t in Set.Ioi (0 : ℝ), w t) = bℂ := neg_inj.mp hioi
  have hint_w_eq : (∫ t in Set.Ioi (0 : ℝ), w t) = Mz⁻¹ *ᵥ bℂ := by
    rw [← hMz_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mz
      (isUnit_sub_complexMap_of_nonneg_re G.hurwitz (by simp [z, Complex.mul_re])),
      Matrix.one_mulVec]
  let φr : (Fin n → ℂ) →L[ℝ] ℂ := ({
    toFun := dotProduct rℂ, map_add' := dotProduct_add rℂ,
    map_smul' := fun c x ↦ by simp [dotProduct_smul, Complex.real_smul] } :
      (Fin n → ℂ) →ₗ[ℝ] ℂ).toContinuousLinearMap
  have hind : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
      impulseKernel G i j v) = Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ φr (w t)) := by
    ext t; by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem ht]
      change Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • impulseKernel G i j t =
        dotProduct rℂ (w t)
      simp only [impulseKernel, kDot, ht, ↓reduceIte, w, dotProduct_smul, smul_eq_mul, b]
      rw [show (↑(-2 * Real.pi * t * ξ) : ℂ) * Complex.I = -(z * t) by dsimp [z]; push_cast; ring,
        show Complex.ofReal (dotProduct (G.C i) (NormedSpace.exp (t • G.A) *ᵥ fun k ↦ G.B k j)) =
          dotProduct rℂ (Complex.ofReal ∘ (NormedSpace.exp (t • G.A) *ᵥ fun k ↦ G.B k j)) by
          simp [rℂ, r, dotProduct]]
    · rw [Set.indicator_of_notMem ht]; simp [impulseKernel, ht]
  rw [Real.fourier_real_eq_integral_exp_smul, hind, integral_indicator measurableSet_Ici,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, φr.integral_comp_comm hw_int, hint_w_eq,
    freqResp_apply, add_comm]; rfl

/-- Causal time-domain response $y(t) = D u(t) + \int_0^t C e^{(t - s) A} B u(s)\,ds$ for
$t \ge 0$, extended by $0$ for $t < 0$. -/
def causalConvFun {n p q : ℕ} (G : HurwitzStateSpace n p q) (u : VectorL2 (Fin p)) (t : ℝ) :
    EuclideanSpace ℝ (Fin q) :=
  if 0 ≤ t then WithLp.toLp 2 (G.D *ᵥ WithLp.ofLp (u t) + ∫ s in (0 : ℝ)..t,
    G.C *ᵥ (NormedSpace.exp ((t - s) • G.A) *ᵥ (G.B *ᵥ WithLp.ofLp (u s)))) else 0
theorem causalConvFun_def {n p q : ℕ} (G : HurwitzStateSpace n p q) (u : VectorL2 (Fin p))
    (t : ℝ) : causalConvFun G u t = if 0 ≤ t then WithLp.toLp 2 (G.D *ᵥ WithLp.ofLp (u t) +
      ∫ s in (0 : ℝ)..t,
        G.C *ᵥ (NormedSpace.exp ((t - s) • G.A) *ᵥ (G.B *ᵥ WithLp.ofLp (u s)))) else 0 := by rfl
@[simp, grind =] theorem causalConvFun_of_neg {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (u : VectorL2 (Fin p)) {t : ℝ} (ht : t < 0) : causalConvFun G u t = 0 := by
  simp [causalConvFun_def, not_le.mpr ht]
theorem causalConvFun_of_nonneg {n p q : ℕ} (G : HurwitzStateSpace n p q) (u : VectorL2 (Fin p))
    {t : ℝ} (ht : 0 ≤ t) : causalConvFun G u t = WithLp.toLp 2 (G.D *ᵥ WithLp.ofLp (u t) +
      ∫ s in (0 : ℝ)..t,
        G.C *ᵥ (NormedSpace.exp ((t - s) • G.A) *ᵥ (G.B *ᵥ WithLp.ofLp (u s)))) := by
  simp [causalConvFun_def, ht]
@[simp, grind =] theorem causalConvFun_zero_apply {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (u : VectorL2 (Fin p)) :
    causalConvFun G u 0 = WithLp.toLp 2 (G.D *ᵥ WithLp.ofLp (u 0)) := by
  simp [causalConvFun_def]

private def toComplexEuclid (m : ℕ) : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) where
  toFun x := WithLp.toLp 2 fun i : Fin m ↦ (x i : ℂ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp [Complex.real_smul]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
private lemma eLpNorm_indicator_toComplexEuclid {m : ℕ} (u : VectorL2 (Fin m)) :
    eLpNorm (Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ toComplexEuclid m (u t))) 2 volume =
      eLpNorm u 2 halfLineMeasure := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici.nullMeasurableSet]
  exact eLpNorm_congr_norm_ae
    ((toComplexEuclid m).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (Lp.aestronglyMeasurable u) (Eventually.of_forall fun t ↦ (toComplexEuclid m).norm_map (u t))
private lemma memLp_indicator_toComplexEuclid {m : ℕ} (u : VectorL2 (Fin m)) :
    MemLp (Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ toComplexEuclid m (u t))) 2 volume := by
  rw [MemLp, eLpNorm_indicator_toComplexEuclid]; exact Lp.eLpNorm_lt_top u
private def toComplexL2 (m : ℕ) : VectorL2 (Fin m) →ₗᵢ[ℝ] L2C (EuclideanSpace ℂ (Fin m)) where
  toFun u := (memLp_indicator_toComplexEuclid u).toLp _
  map_add' u v := Lp.ext ((MemLp.coeFn_toLp _).trans (EventuallyEq.trans (by
    filter_upwards [ae_volume_of_ae_halfLine (Lp.coeFn_add u v)] with t ht
    by_cases ht0 : t ∈ Set.Ici (0 : ℝ)
    · simp only [Set.indicator_of_mem ht0, Pi.add_apply, ht ht0, map_add]
    · simp only [Set.indicator_of_notMem ht0, Pi.add_apply, add_zero])
    ((Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm))
  map_smul' c u := Lp.ext ((MemLp.coeFn_toLp _).trans (EventuallyEq.trans (by
    filter_upwards [ae_volume_of_ae_halfLine (Lp.coeFn_smul c u)] with t ht
    by_cases ht0 : t ∈ Set.Ici (0 : ℝ)
    · simp only [Set.indicator_of_mem ht0, Pi.smul_apply, ht ht0, map_smul]
    · simp only [Set.indicator_of_notMem ht0, Pi.smul_apply, smul_zero])
    ((Lp.coeFn_smul c _).trans ((MemLp.coeFn_toLp _).const_smul c)).symm))
  norm_map' u := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    change eLpNorm ⇑((memLp_indicator_toComplexEuclid u).toLp _) 2 volume =
      eLpNorm ⇑u 2 halfLineMeasure
    exact (eLpNorm_congr_ae (MemLp.coeFn_toLp _)).trans (eLpNorm_indicator_toComplexEuclid u)
private lemma toComplexL2_coeFn_ae (m : ℕ) (u : VectorL2 (Fin m)) :
    (toComplexL2 m u : ℝ → EuclideanSpace ℂ (Fin m)) =ᵐ[volume]
      Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ toComplexEuclid m (u t)) :=
  MemLp.coeFn_toLp (memLp_indicator_toComplexEuclid u)
private def uExt {p : ℕ} (u : VectorL2 (Fin p)) (j : Fin p) (t : ℝ) : ℂ :=
  if 0 ≤ t then (u t j : ℂ) else 0
private lemma uExt_ae_proj {p : ℕ} (u : VectorL2 (Fin p)) (j : Fin p) :
    uExt u j =ᵐ[volume] fun t ↦ (projL2C p j (toComplexL2 p u) : ℝ → ℂ) t := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (PiLp.proj (𝕜 := ℂ) 2 _ j)
    (toComplexL2 p u), toComplexL2_coeFn_ae p u] with t h1 h2
  rw [h1, PiLp.proj_apply, h2]; by_cases ht : 0 ≤ t <;> simp [uExt, ht, toComplexEuclid]
private lemma memLp_uExt {p : ℕ} (u : VectorL2 (Fin p)) (j : Fin p) :
    MemLp (uExt u j) 2 volume := (Lp.memLp _).ae_eq (uExt_ae_proj u j).symm
private lemma toLp_uExt_eq_proj {p : ℕ} (u : VectorL2 (Fin p)) (j : Fin p) :
    (memLp_uExt u j).toLp (uExt u j) = projL2C p j (toComplexL2 p u) :=
  Lp.ext ((MemLp.coeFn_toLp _).trans (uExt_ae_proj u j))

private lemma intervalIntegrable_kernel_mul_u {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (u : VectorL2 (Fin p)) {t : ℝ} (ht : 0 ≤ t) (i : Fin q) (j : Fin p) :
    IntervalIntegrable (fun s : ℝ ↦ kDot G i j (t - s) * u s j) volume 0 t := by
  have hu_on : IntegrableOn u (Set.Icc 0 t) volume := by
    have hmeas : halfLineMeasure.restrict (Set.Icc (0 : ℝ) t) = volume.restrict (Set.Icc 0 t) := by
      rw [halfLineMeasure_def, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr fun _ (hs : _ ∈ Set.Icc (0 : ℝ) t) ↦ Set.mem_Ici.mpr hs.1]
    have h1 := ((Lp.memLp u).locallyIntegrable one_le_two).integrableOn_isCompact
      (isCompact_Icc (a := (0 : ℝ)) (b := t))
    change Integrable (⇑u) (halfLineMeasure.restrict (Set.Icc 0 t)) at h1; rwa [hmeas] at h1
  have huj : IntegrableOn (fun s ↦ u s j) (Set.Icc 0 t) volume := by
    simpa only [IntegrableOn, PiLp.proj_apply] using
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p ↦ ℝ) j).integrable_comp hu_on
  have hker : Continuous fun s : ℝ ↦ kDot G i j (t - s) := Continuous.dotProduct continuous_const
    ((continuous_exp_mulVec G.A (fun k ↦ G.B k j)).comp (continuous_const.sub continuous_id))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hker.continuousOn
  have hint : IntegrableOn (fun s : ℝ ↦ kDot G i j (t - s) * u s j) (Set.Icc 0 t) volume :=
    (ContinuousLinearMap.mul ℝ ℝ).integrable_of_bilin_of_bdd_left K hker.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Icc |>.mono fun s hs ↦ hK s hs) huj
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (IntegrableOn.mono_set hint Set.Ioc_subset_Icc_self)
private lemma intervalIntegrable_causalIntegrand {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (u : VectorL2 (Fin p)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (cInt G u t) volume 0 t := by
  rw [show cInt G u t = ∑ i : Fin q, fun s ↦ cInt G u t s i • Pi.single i (1 : ℝ) by
    ext s i; simp [Pi.single_apply]]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  have hc : IntervalIntegrable (fun s : ℝ ↦ cInt G u t s i) volume 0 t := by
    rw [show (fun s : ℝ ↦ cInt G u t s i) = ∑ j : Fin p, fun s ↦
      kDot G i j (t - s) * u s j by ext s; simp only [cInt, Finset.sum_apply, matrix_mulVec_entry]]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ intervalIntegrable_kernel_mul_u G u ht i j
  let e : ℝ →L[ℝ] (Fin q → ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single (M := fun _ : Fin q ↦ ℝ) i (1 : ℝ))
  exact ⟨e.integrable_comp hc.1, e.integrable_comp hc.2⟩

private lemma causalConvFun_eq_sum_conv {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (u : VectorL2 (Fin p)) (i : Fin q) (t : ℝ) :
    (toComplexEuclid q (causalConvFun G u t)) i = ∑ j : Fin p,
      ((G.D i j : ℂ) * uExt u j t + (impulseKernel G i j ⋆[mulℂ, volume] uExt u j) t) := by
  by_cases ht : 0 ≤ t
  · have hcomp_i : (∫ s in (0 : ℝ)..t, cInt G u t s) i =
        ∑ j : Fin p, ∫ s in (0 : ℝ)..t, kDot G i j (t - s) * u s j := by
      let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) i
      change π (∫ s in (0 : ℝ)..t, cInt G u t s) = _
      rw [← π.intervalIntegral_comp_comm (intervalIntegrable_causalIntegrand G u ht),
        ← intervalIntegral.integral_finsetSum fun j _ ↦ intervalIntegrable_kernel_mul_u G u ht i j]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        simp only [π, ContinuousLinearMap.proj_apply, cInt, matrix_mulVec_entry]
    have hconv_j : ∀ j : Fin p, (impulseKernel G i j ⋆[mulℂ, volume] uExt u j) t =
        Complex.ofReal (∫ s in (0 : ℝ)..t, kDot G i j (t - s) * u s j) := fun j ↦ by
      have hsub : (∫ s : ℝ, mulℂ (impulseKernel G i j s) (uExt u j (t - s))) =
          ∫ σ : ℝ, impulseKernel G i j (t - σ) * uExt u j σ := by
        simpa [sub_sub_cancel] using
          (integral_sub_left_eq_self (fun σ ↦ impulseKernel G i j (t - σ) * uExt u j σ) volume t)
      have hind : (fun σ : ℝ ↦ impulseKernel G i j (t - σ) * uExt u j σ) = Set.indicator
          (Set.Icc 0 t) (fun σ ↦ Complex.ofReal (kDot G i j (t - σ) * u σ j)) := by
        ext σ; by_cases hσ : σ ∈ Set.Icc 0 t
        · simp [hσ, hσ.1, sub_nonneg.mpr hσ.2, impulseKernel, uExt]
        · by_cases hσ0 : 0 ≤ σ
          · simp [hσ, impulseKernel, show ¬ (0 ≤ t - σ) from fun h ↦ hσ ⟨hσ0, by linarith⟩]
          · simp [hσ, uExt, hσ0]
      rw [convolution_def, hsub, hind, integral_indicator measurableSet_Icc,
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le ht]
      exact Complex.ofRealCLM.intervalIntegral_comp_comm
        (intervalIntegrable_kernel_mul_u G u ht i j)
    simp only [toComplexEuclid, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, causalConvFun_of_nonneg G u ht, Pi.add_apply, hcomp_i, hconv_j,
      Complex.ofReal_add, Complex.ofReal_sum]
    rw [show (G.D *ᵥ WithLp.ofLp (u t)) i = ∑ j : Fin p, G.D i j * u t j by
      simp [Matrix.mulVec, dotProduct], Complex.ofReal_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [uExt, ht]
  · rw [causalConvFun_of_neg G u (lt_of_not_ge ht), map_zero, PiLp.zero_apply]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    have hconv0 : (impulseKernel G i j ⋆[mulℂ, volume] uExt u j) t = 0 := by
      rw [convolution_def]; exact integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ by
        by_cases hs : 0 ≤ s
        · simp [uExt, show ¬ (0 ≤ t - s) by linarith]
        · simp [impulseKernel, hs])
    simp [uExt, ht, hconv0]

private lemma memLp_conv_complex {h f : ℝ → ℂ} (hh : Integrable h volume) (hf : MemLp f 2 volume) :
    MemLp (h ⋆[mulℂ, volume] f) 2 volume :=
  (eLpNorm_convolution_le mulℂ hh.aestronglyMeasurable hf.aestronglyMeasurable
    one_le_two).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
      (memLp_one_iff_integrable.mpr hh).eLpNorm_lt_top) hf.eLpNorm_lt_top)

/-- The causal response `causalConvFun G u` belongs to $L^2$ on $[0, \infty)$. -/
theorem memLp_causalConvFun {n p q : ℕ} (G : HurwitzStateSpace n p q) (u : VectorL2 (Fin p)) :
    MemLp (causalConvFun G u) 2 halfLineMeasure := by
  have hcoord_r : ∀ i : Fin q, MemLp (fun t ↦ causalConvFun G u t i) 2 halfLineMeasure := fun i ↦ by
    have hc : MemLp (fun t ↦ (toComplexEuclid q (causalConvFun G u t)) i) 2 volume := by
      simp_rw [causalConvFun_eq_sum_conv]
      exact memLp_finsetSum Finset.univ fun j _ ↦ ((memLp_uExt u j).const_mul _).add
        (memLp_conv_complex (integrable_impulseKernel G i j) (memLp_uExt u j))
    exact (Complex.reCLM.comp_memLp' hc).restrict (Set.Ici 0)
  rw [show causalConvFun G u = fun t ↦ ∑ i : Fin q,
    (causalConvFun G u t i) • EuclideanSpace.single i (1 : ℝ) by ext t k; simp [Pi.single_apply]]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))).comp_memLp'
      (hcoord_r i)

private lemma convolutionExistsAt_of_integrable_L2 (h : ℝ → ℂ) (hh : Integrable h volume)
    (g : L2C ℂ) : ∀ᵐ x ∂volume, ConvolutionExistsAt h ⇑g x mulℂ volume := by
  have hl2 : ∫⁻ x, ((fun t ↦ ‖h t‖ₑ) ⋆ₗ[volume] fun t ↦ ‖(g : ℝ → ℂ) t‖ₑ) x ^ 2 < ⊤ :=
    (lintegral_lconvolution_sq_le hh.aestronglyMeasurable.eNorm
      (Lp.aestronglyMeasurable g).eNorm).trans_lt (ENNReal.mul_lt_top
      (ENNReal.pow_lt_top (n := 2) hh.hasFiniteIntegral) (by
        simpa [HasFiniteIntegral, eNorm_pow] using
          ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)).2))
  filter_upwards [ae_lt_top' ((aemeasurable_lconvolution hh.aestronglyMeasurable.eNorm
    (Lp.aestronglyMeasurable g).eNorm).pow_const 2) hl2.ne] with x hx
  have hx_lt : ((fun t ↦ ‖h t‖ₑ) ⋆ₗ[volume] fun t ↦ ‖(g : ℝ → ℂ) t‖ₑ) x < ⊤ := lt_top_iff_ne_top.mpr
    fun htop ↦ by rw [htop, ENNReal.top_pow (by norm_num)] at hx; exact lt_irrefl ⊤ hx
  refine ⟨hh.aestronglyMeasurable.convolution_integrand_snd mulℂ (Lp.aestronglyMeasurable g) x, ?_⟩
  change ∫⁻ a : ℝ, ‖h a * (g : ℝ → ℂ) (x - a)‖ₑ < ⊤
  simpa only [lconvolution_def, neg_add_eq_sub, eNorm_mul] using hx_lt
private lemma norm_toLp_conv_le (h : ℝ → ℂ) (hh : Integrable h volume) (g : L2C ℂ) :
    ‖(memLp_conv_complex hh (Lp.memLp g)).toLp (h ⋆[mulℂ, volume] ⇑g)‖ ≤
      ‖mulℂ‖ * (eLpNorm h 1 volume).toReal * ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    eNorm_ne_top (memLp_one_iff_integrable.mpr hh).eLpNorm_lt_top.ne) (Lp.eLpNorm_lt_top g).ne)
    (eLpNorm_convolution_le mulℂ hh.aestronglyMeasurable (Lp.aestronglyMeasurable g) one_le_two)
private def convOp (h : ℝ → ℂ) (hh : Integrable h volume) : L2C ℂ →L[ℂ] L2C ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_conv_complex hh (Lp.memLp g)).toLp _
      map_add' := fun g₁ g₂ ↦ Lp.ext ((MemLp.coeFn_toLp _).trans (EventuallyEq.trans (by
        rw [convolution_congr mulℂ (EventuallyEq.rfl : h =ᵐ[volume] h) (Lp.coeFn_add g₁ g₂)]
        filter_upwards [convolutionExistsAt_of_integrable_L2 h hh g₁,
          convolutionExistsAt_of_integrable_L2 h hh g₂] with x hx₁ hx₂
        exact hx₁.distrib_add hx₂)
        ((Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm))
      map_smul' := fun c g ↦ Lp.ext ((MemLp.coeFn_toLp _).trans (EventuallyEq.trans (by
        rw [convolution_congr mulℂ (EventuallyEq.rfl : h =ᵐ[volume] h) (Lp.coeFn_smul c g),
          convolution_smul])
        ((Lp.coeFn_smul c _).trans ((MemLp.coeFn_toLp _).const_smul c)).symm)) }
    (‖mulℂ‖ * (eLpNorm h 1 volume).toReal) (norm_toLp_conv_le h hh)
private lemma convOp_apply_coeFn_ae (h : ℝ → ℂ) (hh : Integrable h volume) (g : L2C ℂ) :
    (convOp h hh g : ℝ → ℂ) =ᵐ[volume] h ⋆[mulℂ, volume] ⇑g :=
  MemLp.coeFn_toLp (memLp_conv_complex hh (Lp.memLp g))
private lemma fourier_compLpL {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (L : E₁ →L[ℂ] E₂) (f : L2C E₁) : L.compLpL 2 volume (FT f) = FT (L.compLpL 2 volume f) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := E₁) (p := (2 : ℝ≥0∞)) (μ := volume)
    ENNReal.ofNat_ne_top).induction_on f (isClosed_eq
    ((L.compLpL 2 volume).continuous.comp (Lp.fourierTransformₗᵢ ℝ E₁).continuous)
    ((Lp.fourierTransformₗᵢ ℝ E₂).continuous.comp (L.compLpL 2 volume).continuous)) fun φ ↦ ?_
  have hL : ∀ ψ : SchwartzMap ℝ E₁, L.compLpL 2 volume (ψ.toLp 2) = (ψ.postcompCLM L).toLp 2 :=
    fun ψ ↦ Lp.ext ((L.coeFn_compLpL _).trans (EventuallyEq.trans
      (by filter_upwards [ψ.coeFn_toLp 2 volume] with x hx; simp [hx])
      ((ψ.postcompCLM L).coeFn_toLp 2 volume).symm))
  have hf_post : 𝓕 (φ.postcompCLM L) = (𝓕 φ).postcompCLM L := by
    ext ξ; simp only [SchwartzMap.fourier_coe, SchwartzMap.postcompCLM_apply, Real.fourier_eq]
    rw [← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).mpr (φ.integrable))]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Circle.smul_def, L.map_smul])
  change L.compLpL 2 volume (𝓕 (φ.toLp 2)) = 𝓕 (L.compLpL 2 volume (φ.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq, hL (𝓕 φ), hL φ, SchwartzMap.toLp_fourier_eq, hf_post]
private lemma fourier_convOp_ae (h : ℝ → ℂ) (hh : Integrable h volume) (f : L2C ℂ) :
    (FT (convOp h hh f) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ 𝓕 h ξ * (FT f : ℝ → ℂ) ξ := by
  have hm_mem : MemLp (𝓕 h) ∞ volume := memLp_top_of_bound (VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hh).aestronglyMeasurable
    (∫ t : ℝ, ‖h t‖) (Eventually.of_forall fun ξ ↦ Real.norm_fourier_le_integral_norm h ξ)
  let m_Lp : Lp ℂ ∞ (volume : Measure ℝ) := hm_mem.toLp (𝓕 h)
  have hTeq : FT (convOp h hh f) = mulℂ.holderL volume ∞ 2 2 m_Lp (FT f) := by
    refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := (2 : ℝ≥0∞)) (μ := volume)
      ENNReal.ofNat_ne_top).induction_on f (isClosed_eq
        ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (convOp h hh).continuous)
        ((mulℂ.holderL volume ∞ 2 2 m_Lp).continuous.comp
          (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)) fun φ ↦ ?_
    let φLp : L2C ℂ := φ.toLp 2 volume
    have hconv_L2 : MemLp (h ⋆[mulℂ, volume] ⇑φ) 2 volume :=
      memLp_conv_complex hh (φ.memLp 2 volume)
    have hconv_eq : convOp h hh φLp = hconv_L2.toLp (h ⋆[mulℂ, volume] ⇑φ) := Lp.ext
      ((convOp_apply_coeFn_ae h hh φLp).trans (by
        rw [convolution_congr mulℂ (EventuallyEq.rfl : h =ᵐ[volume] h) (φ.coeFn_toLp 2 volume)]
        exact (MemLp.coeFn_toLp hconv_L2).symm))
    change 𝓕 (convOp h hh φLp) = mulℂ.holderL volume ∞ 2 2 m_Lp (𝓕 φLp)
    rw [hconv_eq, show 𝓕 φLp = (𝓕 φ).toLp 2 volume from SchwartzMap.toLp_fourier_eq φ]
    refine Lp.ext (((hh.integrable_convolution mulℂ
      (φ.integrable (μ := volume))).coeFn_fourier_toLp hconv_L2).trans ?_)
    have hhold : (mulℂ.holderL volume ∞ 2 2 m_Lp ((𝓕 φ).toLp 2 volume) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ 𝓕 h ξ * (𝓕 φ) ξ := by
      refine (mulℂ.coeFn_holder (r := 2) m_Lp ((𝓕 φ).toLp 2 volume)).trans ?_
      filter_upwards [hm_mem.coeFn_toLp, (𝓕 φ).coeFn_toLp 2 volume] with ξ h1 h2
      dsimp only [m_Lp]; simp [h1, h2]
    filter_upwards [hhold] with ξ hξ
    rw [hξ, Real.fourier_mul_convolution_eq hh (φ.integrable (μ := volume)) ξ,
      SchwartzMap.fourier_coe]
  filter_upwards [Lp.ext_iff.mp hTeq, mulℂ.coeFn_holder (r := 2) m_Lp (FT f),
    hm_mem.coeFn_toLp] with ξ h1 h2 h3
  rw [h1]; change (mulℂ.holder 2 m_Lp (FT f) : ℝ → ℂ) ξ = _; rw [h2, h3]; rfl
private lemma fourier_toComplexL2_causalConvFun {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (u : VectorL2 (Fin p)) :
    ∀ᵐ ξ ∂volume, (FT (toComplexL2 q ((memLp_causalConvFun G u).toLp (causalConvFun G u))) :
        ℝ → EuclideanSpace ℂ (Fin q)) ξ = (freqResp G (2 * Real.pi * ξ)).toEuclideanLin
          ((FT (toComplexL2 p u) : ℝ → EuclideanSpace ℂ (Fin p)) ξ) := by
  let y : VectorL2 (Fin q) := (memLp_causalConvFun G u).toLp (causalConvFun G u)
  let uLp : Fin p → L2C ℂ := fun j ↦ (memLp_uExt u j).toLp (uExt u j)
  let cv : Fin q → Fin p → L2C ℂ →L[ℂ] L2C ℂ := fun i j ↦
    convOp (impulseKernel G i j) (integrable_impulseKernel G i j)
  let Fterm : Fin q → Fin p → L2C ℂ := fun i j ↦
    (G.D i j : ℂ) • FT (projL2C p j (toComplexL2 p u)) + FT (cv i j (uLp j))
  have hy_coord : ∀ i : Fin q, projL2C q i (FT (toComplexL2 q y)) = ∑ j : Fin p, Fterm i j := by
    intro i
    have hcoord : projL2C q i (toComplexL2 q y) =
        ∑ j : Fin p, ((G.D i j : ℂ) • uLp j + cv i j (uLp j)) := by
      refine Lp.ext ?_
      have hlhs : (projL2C q i (toComplexL2 q y) : ℝ → ℂ) =ᵐ[volume]
          fun t ↦ (toComplexEuclid q (causalConvFun G u t)) i := by
        filter_upwards [ContinuousLinearMap.coeFn_compLpL (PiLp.proj (𝕜 := ℂ) 2 _ i)
          (toComplexL2 q y), toComplexL2_coeFn_ae q y, ae_volume_of_ae_halfLine
          (MemLp.coeFn_toLp (memLp_causalConvFun G u))] with t h1 h2 h3
        rw [h1, PiLp.proj_apply, h2]; by_cases ht : 0 ≤ t
        · rw [Set.indicator_of_mem ht, h3 ht]
        · rw [Set.indicator_of_notMem ht,
            causalConvFun_of_neg G u (lt_of_not_ge ht), map_zero]
      have hterm : ∀ j : Fin p, (fun t : ℝ ↦ (G.D i j : ℂ) * uExt u j t +
            (impulseKernel G i j ⋆[mulℂ, volume] uExt u j) t) =ᵐ[volume]
          ⇑((G.D i j : ℂ) • uLp j + cv i j (uLp j)) := fun j ↦ by
        have hcon := convolution_congr mulℂ
          (EventuallyEq.rfl : impulseKernel G i j =ᵐ[volume] impulseKernel G i j)
          (memLp_uExt u j).coeFn_toLp
        filter_upwards [(memLp_uExt u j).coeFn_toLp, Lp.coeFn_smul (G.D i j : ℂ) (uLp j),
          convOp_apply_coeFn_ae (impulseKernel G i j) (integrable_impulseKernel G i j) (uLp j),
          Lp.coeFn_add ((G.D i j : ℂ) • uLp j) (cv i j (uLp j))] with t h1 h2 h3 h4
        rw [h4, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h1, h3, hcon]
      refine hlhs.trans ?_
      filter_upwards [ae_all_iff.mpr hterm, (Lp.coeFn_fun_finsetSum Finset.univ fun j : Fin p ↦
        (G.D i j : ℂ) • uLp j + cv i j (uLp j)).symm] with t h1 h2
      rw [causalConvFun_eq_sum_conv, ← h2]; exact Finset.sum_congr rfl fun j _ ↦ h1 j
    rw [fourier_compLpL, hcoord]; dsimp only [FT]; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [map_add, map_smul]; congr 1
    exact congrArg ((G.D i j : ℂ) • Lp.fourierTransformₗᵢ ℝ ℂ ·) (toLp_uExt_eq_proj u j)
  have h_ae_i : ∀ i : Fin q, ∀ᵐ ξ ∂volume,
      (FT (toComplexL2 q y) : ℝ → EuclideanSpace ℂ (Fin q)) ξ i =
        ((freqResp G (2 * Real.pi * ξ)).toEuclideanLin
          ((FT (toComplexL2 p u) : ℝ → EuclideanSpace ℂ (Fin p)) ξ)) i := fun i ↦ by
    have hterm_ae : ∀ j : Fin p, ∀ᵐ ξ ∂volume, (Fterm i j : ℝ → ℂ) ξ =
        freqResp G (2 * Real.pi * ξ) i j *
          (FT (toComplexL2 p u) : ℝ → EuclideanSpace ℂ (Fin p)) ξ j := fun j ↦ by
      filter_upwards [Lp.coeFn_add ((G.D i j : ℂ) • FT (projL2C p j (toComplexL2 p u)))
          (FT (cv i j (uLp j))),
        Lp.coeFn_smul (G.D i j : ℂ) (FT (projL2C p j (toComplexL2 p u))),
        ContinuousLinearMap.coeFn_compLpL (PiLp.proj (𝕜 := ℂ) 2 _ j) (FT (toComplexL2 p u)),
        fourier_convOp_ae (impulseKernel G i j) (integrable_impulseKernel G i j)
          (uLp j)] with ξ hadd hsmul hproj hcv
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hcv,
        show uLp j = projL2C p j (toComplexL2 p u) from toLp_uExt_eq_proj u j,
        show (FT (projL2C p j (toComplexL2 p u)) : ℝ → ℂ) ξ =
          (FT (toComplexL2 p u) : ℝ → EuclideanSpace ℂ (Fin p)) ξ j by
          rw [← fourier_compLpL, hproj, PiLp.proj_apply], ← add_mul, fourier_impulseKernel]
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (PiLp.proj (𝕜 := ℂ) 2 _ i)
      (FT (toComplexL2 q y)), Lp.ext_iff.mp (hy_coord i), Lp.coeFn_fun_finsetSum Finset.univ
      (Fterm i), ae_all_iff.mpr hterm_ae] with ξ h1 h2 h3 h4
    rw [← PiLp.proj_apply (𝕜 := ℂ) (2 : ℝ≥0∞) (fun _ : Fin q ↦ ℂ) i, ← h1, h2, h3]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ h4 j
  exact (ae_all_iff.mpr h_ae_i).mono fun _ ↦ PiLp.ext

private lemma causalConvFun_add {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (u v : VectorL2 (Fin p)) :
    causalConvFun G (u + v) =ᵐ[halfLineMeasure] causalConvFun G u + causalConvFun G v := by
  filter_upwards [ae_restrict_mem measurableSet_Ici, Lp.coeFn_add u v] with t ht htv
  have hint : (∫ s in (0 : ℝ)..t, cInt G (u + v) t s) =
      (∫ s in (0 : ℝ)..t, cInt G u t s) + ∫ s in (0 : ℝ)..t, cInt G v t s :=
    (intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_volume_of_ae_halfLine (Lp.coeFn_add u v)] with s hs hsu
      rw [Set.uIoc_of_le ht] at hsu
      simp only [cInt, hs hsu.1.le, Pi.add_apply, WithLp.ofLp_add, Matrix.mulVec_add])).trans
      (intervalIntegral.integral_add (intervalIntegrable_causalIntegrand G u ht)
        (intervalIntegrable_causalIntegrand G v ht))
  rw [Pi.add_apply, causalConvFun_of_nonneg G _ ht, causalConvFun_of_nonneg G u ht,
    causalConvFun_of_nonneg G v ht]
  ext i; simp only [PiLp.add_apply, Pi.add_apply, htv, hint, WithLp.ofLp_add, Matrix.mulVec_add]
  ring
private lemma causalConvFun_smul {n p q : ℕ} (G : HurwitzStateSpace n p q) (c : ℝ)
    (u : VectorL2 (Fin p)) :
    causalConvFun G (c • u) =ᵐ[halfLineMeasure] c • causalConvFun G u := by
  filter_upwards [ae_restrict_mem measurableSet_Ici, Lp.coeFn_smul c u] with t ht htc
  have hint : (∫ s in (0 : ℝ)..t, cInt G (c • u) t s) = c • ∫ s in (0 : ℝ)..t, cInt G u t s :=
    (intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_volume_of_ae_halfLine (Lp.coeFn_smul c u)] with s hs hsu
      rw [Set.uIoc_of_le ht] at hsu
      simp only [cInt, hs hsu.1.le, Pi.smul_apply, WithLp.ofLp_smul, Matrix.mulVec_smul])).trans
      (intervalIntegral.integral_smul c _)
  rw [Pi.smul_apply, causalConvFun_of_nonneg G _ ht, causalConvFun_of_nonneg G u ht]
  ext i; simp only [PiLp.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, htc, hint,
    WithLp.ofLp_smul, Matrix.mulVec_smul]; ring
private lemma norm_fourier_toComplexL2 (m : ℕ) (x : VectorL2 (Fin m)) :
    ‖FT (toComplexL2 m x)‖ = ‖x‖ := by
  change ‖Lp.fourierTransformₗᵢ ℝ (EuclideanSpace ℂ (Fin m)) (toComplexL2 m x)‖ = ‖x‖
  rw [(Lp.fourierTransformₗᵢ ℝ _).norm_map, (toComplexL2 m).norm_map]
private lemma norm_toLp_causalConvFun_le {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (u : VectorL2 (Fin p)) :
    ‖(memLp_causalConvFun G u).toLp (causalConvFun G u)‖ ≤ hInfNorm G * ‖u‖ := by
  let y : VectorL2 (Fin q) := (memLp_causalConvFun G u).toLp (causalConvFun G u)
  let vHat := FT (toComplexL2 q y); let uHat := FT (toComplexL2 p u)
  have heLp : eLpNorm (⇑vHat) 2 volume ≤ eLpNorm (hInfNorm G • (⇑uHat)) 2 volume :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable vHat) (by
      filter_upwards [fourier_toComplexL2_causalConvFun G u] with ξ hξ
      rw [hξ, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hInfNorm_nonneg G)]
      exact (norm_toEuclideanLin_le_maxSingularValue _ _).trans
        (mul_le_mul_of_nonneg_right (maxSingularValue_freqResp_le_hInfNorm G _) (norm_nonneg _)))
  rw [eLpNorm_const_smul] at heLp
  rw [← norm_fourier_toComplexL2 q y, ← norm_fourier_toComplexL2 p u, Lp.norm_def, Lp.norm_def]
  simpa [ENNReal.toReal_mul, Real.norm_of_nonneg (hInfNorm_nonneg G)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top (Lp.eLpNorm_lt_top uHat).ne) heLp

/-- Bounded causal half-line convolution operator
$G : \mathcal{L}_2([0, \infty), \mathbb{R}^p) \to \mathcal{L}_2([0, \infty), \mathbb{R}^q)$. -/
def causalConvOp {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    VectorL2 (Fin p) →L[ℝ] VectorL2 (Fin q) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_causalConvFun G u).toLp (causalConvFun G u)
      map_add' := fun u v ↦ Lp.ext ((MemLp.coeFn_toLp _).trans ((causalConvFun_add G u v).trans
        ((Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm))
      map_smul' := fun c u ↦ Lp.ext ((MemLp.coeFn_toLp _).trans ((causalConvFun_smul G c u).trans
        ((Lp.coeFn_smul c _).trans ((MemLp.coeFn_toLp _).const_smul c)).symm)) }
    (hInfNorm G) (norm_toLp_causalConvFun_le G)
theorem causalConvOp_def {n p q : ℕ} (G : HurwitzStateSpace n p q) (u : VectorL2 (Fin p)) :
    causalConvOp G u = (memLp_causalConvFun G u).toLp (causalConvFun G u) := by rfl
theorem causalConvOp_coeFn_ae {n p q : ℕ} (G : HurwitzStateSpace n p q) (u : VectorL2 (Fin p)) :
    (causalConvOp G u : ℝ → EuclideanSpace ℝ (Fin q)) =ᵐ[halfLineMeasure] causalConvFun G u :=
  MemLp.coeFn_toLp (memLp_causalConvFun G u)

/-- Causality of `causalConvOp G` on $\mathcal{L}_2([0, \infty), \mathbb{R}^p)$. -/
theorem isCausalOnL2_causalConvOp {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    IsCausalOnL2 (causalConvOp G) := by
  rw [isCausalOnL2_def]; intro T _ u
  refine Lp.ext ((truncL2_coeFn_ae T (causalConvOp G u)).trans (EventuallyEq.trans ?_
    (truncL2_coeFn_ae T (causalConvOp G (truncL2 T u))).symm))
  filter_upwards [ae_restrict_mem measurableSet_Ici, truncL2_coeFn_ae T u,
    causalConvOp_coeFn_ae G u, causalConvOp_coeFn_ae G (truncL2 T u)] with t ht0 ht_tr hy1 hy2
  simp only [Set.indicator_apply, Set.mem_Iic]; split_ifs with htT
  · rw [hy1, hy2, causalConvFun_of_nonneg G u ht0, causalConvFun_of_nonneg G (truncL2 T u) ht0]
    have ht_eq : (truncL2 T u) t = u t := by simpa [Set.indicator_apply, htT] using ht_tr
    have hint : (∫ s in (0 : ℝ)..t, cInt G u t s) =
        ∫ s in (0 : ℝ)..t, cInt G (truncL2 T u) t s := intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_volume_of_ae_halfLine (truncL2_coeFn_ae T u)] with s hs hsu
      rw [Set.uIoc_of_le ht0] at hsu; have hss := hs hsu.1.le
      simp only [Set.indicator_apply, Set.mem_Iic, hsu.2.trans htT, ↓reduceIte] at hss
      simp only [cInt, hss])
    rw [ht_eq, hint]
  · rfl

/-- **Plancherel $H_\infty$ upper bound**: $\|G u\|_2 \le \|G\|_{H_\infty} \|u\|_2$. -/
theorem norm_causalConvOp_le {n p q : ℕ} (G : HurwitzStateSpace n p q) (u : VectorL2 (Fin p)) :
    ‖causalConvOp G u‖ ≤ hInfNorm G * ‖u‖ := norm_toLp_causalConvFun_le G u
theorem opNorm_causalConvOp_le {n p q : ℕ} (G : HurwitzStateSpace n p q) :
    ‖causalConvOp G‖ ≤ hInfNorm G := LinearMap.mkContinuous_norm_le _ (hInfNorm_nonneg G) _

/-- **Plancherel lower gain bound**:
$(\inf_\omega \underline{\sigma}(G(i\omega))) \|u\|_2 \le \|G u\|_2$. -/
theorem hInfMinGain_mul_norm_le_causalConvOp {n p q : ℕ} (G : HurwitzStateSpace n p q)
    (u : VectorL2 (Fin p)) : hInfMinGain G * ‖u‖ ≤ ‖causalConvOp G u‖ := by
  let y : VectorL2 (Fin q) := causalConvOp G u
  let vHat := FT (toComplexL2 q y); let uHat := FT (toComplexL2 p u)
  have heLp : eLpNorm (hInfMinGain G • (⇑uHat)) 2 volume ≤ eLpNorm (⇑vHat) 2 volume :=
    eLpNorm_mono_ae ((Lp.aestronglyMeasurable uHat).const_smul (hInfMinGain G)) (by
      filter_upwards [fourier_toComplexL2_causalConvFun G u] with ξ hξ
      rw [show (memLp_causalConvFun G u).toLp (causalConvFun G u) = y from
        (causalConvOp_def G u).symm] at hξ
      rw [hξ, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hInfMinGain_nonneg G)]
      exact (mul_le_mul_of_nonneg_right (hInfMinGain_le_minSingularValue_freqResp G _)
        (norm_nonneg _)).trans (minSingularValue_mul_norm_le _ _))
  rw [eLpNorm_const_smul] at heLp
  rw [← norm_fourier_toComplexL2 q y, ← norm_fourier_toComplexL2 p u, Lp.norm_def, Lp.norm_def]
  simpa [ENNReal.toReal_mul, Real.norm_of_nonneg (hInfMinGain_nonneg G)] using
    ENNReal.toReal_mono (Lp.eLpNorm_lt_top vHat).ne heLp

private lemma eq_of_fourier_toComplexL2_ae_eq {q : ℕ} {y₁ y₂ : VectorL2 (Fin q)}
    (h : (FT (toComplexL2 q y₁) : ℝ → EuclideanSpace ℂ (Fin q)) =ᵐ[volume]
      (FT (toComplexL2 q y₂) : ℝ → EuclideanSpace ℂ (Fin q))) : y₁ = y₂ :=
  (toComplexL2 q).injective ((Lp.fourierTransformₗᵢ ℝ (EuclideanSpace ℂ (Fin q))).injective
    (Lp.ext h))

@[simp, grind =] theorem causalConvOp_zero (p q : ℕ) :
    causalConvOp (HurwitzStateSpace.zero p q) = 0 := by
  ext1 u; refine Lp.ext ((causalConvOp_coeFn_ae _ u).trans (EventuallyEq.trans ?_
    (Lp.coeFn_zero (EuclideanSpace ℝ (Fin q)) 2 halfLineMeasure).symm))
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [causalConvFun_of_nonneg _ u ht]; ext i; simp
theorem causalConvOp_constMatrix {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) :
    causalConvOp (HurwitzStateSpace.constMatrix M) =
      (LinearMap.toContinuousLinearMap M.toEuclideanLin).compLpL 2 halfLineMeasure := by
  ext1 u; refine Lp.ext ((causalConvOp_coeFn_ae _ u).trans (EventuallyEq.trans ?_
    (ContinuousLinearMap.coeFn_compLpL _ u).symm))
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [causalConvFun_of_nonneg _ u ht]; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
@[simp, grind =] theorem causalConvOp_smul {n p q : ℕ} (c : ℝ) (G : HurwitzStateSpace n p q) :
    causalConvOp (G.smul c) = c • causalConvOp G := by
  ext1 u; refine eq_of_fourier_toComplexL2_ae_eq ?_
  filter_upwards [fourier_toComplexL2_causalConvFun (G.smul c) u,
    fourier_toComplexL2_causalConvFun G u, Lp.ext_iff.mp (by
      rw [(toComplexL2 q).map_smul, ← algebraMap_smul ℂ c]; exact map_smul _ _ _ :
      FT (toComplexL2 q (c • causalConvOp G u)) =
        (c : ℂ) • FT (toComplexL2 q (causalConvOp G u))),
    Lp.coeFn_smul (c : ℂ) (FT (toComplexL2 q (causalConvOp G u)))] with ξ h1 h2 h3 h4
  rw [smul_apply, h3, h4, Pi.smul_apply, causalConvOp_def, causalConvOp_def, h1, h2, freqResp_smul]
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
theorem causalConvOp_add {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) :
    causalConvOp (G₁.add G₂) = causalConvOp G₁ + causalConvOp G₂ := by
  ext1 u; refine eq_of_fourier_toComplexL2_ae_eq ?_
  filter_upwards [fourier_toComplexL2_causalConvFun (G₁.add G₂) u,
    fourier_toComplexL2_causalConvFun G₁ u, fourier_toComplexL2_causalConvFun G₂ u,
    Lp.ext_iff.mp (by rw [(toComplexL2 q).map_add]; exact map_add _ _ _ :
      FT (toComplexL2 q (causalConvOp G₁ u + causalConvOp G₂ u)) =
        FT (toComplexL2 q (causalConvOp G₁ u)) + FT (toComplexL2 q (causalConvOp G₂ u))),
    Lp.coeFn_add (FT (toComplexL2 q (causalConvOp G₁ u)))
      (FT (toComplexL2 q (causalConvOp G₂ u)))] with ξ h1 h2 h3 h4 h5
  rw [add_apply, causalConvOp_def, h1, h4, h5, Pi.add_apply, causalConvOp_def, h2,
    causalConvOp_def, h3, freqResp_add, map_add, LinearMap.add_apply]
theorem causalConvOp_sub {n₁ n₂ p q : ℕ} (G₁ : HurwitzStateSpace n₁ p q)
    (G₂ : HurwitzStateSpace n₂ p q) :
    causalConvOp (G₁.sub G₂) = causalConvOp G₁ - causalConvOp G₂ := by
  rw [HurwitzStateSpace.sub_def, causalConvOp_add, causalConvOp_smul,
    neg_one_smul ℝ (causalConvOp G₂), sub_eq_add_neg]

private lemma padRows_mulVec_entry {n q m : ℕ} (M : Matrix (Fin q) (Fin n) ℝ)
    (v : Fin n → ℝ) (i : Fin m) :
    ((Matrix.of fun (r : Fin m) (k : Fin n) ↦
        if hr : (r : ℕ) < q then M ⟨r, hr⟩ k else 0) *ᵥ v) i =
      if hi : (i : ℕ) < q then (M *ᵥ v) ⟨i, hi⟩ else 0 := by
  by_cases hi : (i : ℕ) < q <;> simp [Matrix.mulVec, dotProduct, hi]
private lemma causalConvFun_padRows_nonneg {n p q : ℕ} (m : ℕ) (hm : q ≤ m)
    (G : HurwitzStateSpace n p q) (u : VectorL2 (Fin p)) {t : ℝ} (ht : 0 ≤ t) :
    causalConvFun (G.padRows m hm) u t = WithLp.toLp 2
      fun i : Fin m ↦ if hi : (i : ℕ) < q then causalConvFun G u t ⟨i, hi⟩ else 0 := by
  rw [causalConvFun_of_nonneg _ u ht, causalConvFun_of_nonneg G u ht]; ext i
  let πm := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i
  have hD : ((G.padRows m hm).D *ᵥ WithLp.ofLp (u t)) i =
      if hi : (i : ℕ) < q then (G.D *ᵥ WithLp.ofLp (u t)) ⟨i, hi⟩ else 0 :=
    padRows_mulVec_entry G.D _ i
  have hC : ∀ s : ℝ, πm (cInt (G.padRows m hm) u t s) = if hi : (i : ℕ) < q then
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) ⟨i, hi⟩) (cInt G u t s)
      else 0 := fun s ↦ padRows_mulVec_entry G.C _ i
  change ((G.padRows m hm).D *ᵥ WithLp.ofLp (u t)) i +
    πm (∫ s in (0 : ℝ)..t, cInt (G.padRows m hm) u t s) = _
  rw [← πm.intervalIntegral_comp_comm (intervalIntegrable_causalIntegrand _ u ht)]
  simp_rw [hC]; by_cases hi : (i : ℕ) < q <;> simp only [hi, ↓reduceDIte, hD]
  · rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ)
      ⟨i, hi⟩).intervalIntegral_comp_comm (intervalIntegrable_causalIntegrand G u ht)]; rfl
  · simp

theorem causalConvOp_padRows {n p q : ℕ} (m : ℕ) (hm : q ≤ m) (G : HurwitzStateSpace n p q) :
    causalConvOp (G.padRows m hm) =
      (vecInject m q hm).toContinuousLinearMap.comp (causalConvOp G) := by
  ext1 u; refine Lp.ext ((causalConvOp_coeFn_ae (G.padRows m hm) u).trans (EventuallyEq.trans ?_
    (vecInject_coeFn_ae m q hm (causalConvOp G u)).symm))
  filter_upwards [ae_restrict_mem measurableSet_Ici, causalConvOp_coeFn_ae G u] with t ht hy
  rw [causalConvFun_padRows_nonneg m hm G u ht, hy]

theorem causalConvOp_shiftSubId {n p q : ℕ} (α : ℝ) (G : HurwitzStateSpace n p q) :
    causalConvOp (G.shiftSubId α) =
      (vecInject (max p q) q (le_max_right p q)).toContinuousLinearMap.comp (causalConvOp G) -
        α • (vecInject (max p q) p (le_max_left p q)).toContinuousLinearMap := by
  ext1 u; rw [sub_apply, smul_apply, ← causalConvOp_padRows (max p q) (le_max_right p q) G]
  refine Lp.ext ((causalConvOp_coeFn_ae (G.shiftSubId α) u).trans (EventuallyEq.trans ?_
    ((Lp.coeFn_sub _ _).trans ((causalConvOp_coeFn_ae _ u).sub ((Lp.coeFn_smul α _).trans
      ((vecInject_coeFn_ae (max p q) p (le_max_left p q) u).const_smul α)))).symm))
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Pi.sub_apply, Pi.smul_apply, causalConvFun_of_nonneg _ u ht, causalConvFun_of_nonneg _ u ht]
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply,
    HurwitzStateSpace.shiftSubId_A, HurwitzStateSpace.shiftSubId_B,
    HurwitzStateSpace.padRows_A, HurwitzStateSpace.padRows_B,
    show (G.shiftSubId α).C = (G.padRows (max p q) (le_max_right p q)).C from rfl]
  have hD : ((G.shiftSubId α).D *ᵥ WithLp.ofLp (u t)) i =
      ((G.padRows (max p q) (le_max_right p q)).D *ᵥ WithLp.ofLp (u t)) i -
        if hp' : (i : ℕ) < p then α * u t ⟨i, hp'⟩ else 0 := by
    simp only [Matrix.mulVec, dotProduct, HurwitzStateSpace.shiftSubId_D_apply,
      HurwitzStateSpace.padRows_D_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
    congr 1; split_ifs with hp'
    · exact (Finset.sum_eq_single ⟨i, hp'⟩ (fun j _ hj ↦ by
        simp [show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp)
    · exact Finset.sum_eq_zero fun j _ ↦ by
        simp [show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hp' (h ▸ j.isLt)]
  rw [hD]; split_ifs <;> ring

theorem causalConvOp_comp {n₁ n₂ p m q : ℕ} (G₁ : HurwitzStateSpace n₁ m q)
    (G₂ : HurwitzStateSpace n₂ p m) :
    causalConvOp (G₁.comp G₂) = (causalConvOp G₁).comp (causalConvOp G₂) := by
  ext1 u; refine eq_of_fourier_toComplexL2_ae_eq ?_
  filter_upwards [fourier_toComplexL2_causalConvFun (G₁.comp G₂) u,
    fourier_toComplexL2_causalConvFun G₁ (causalConvOp G₂ u),
    fourier_toComplexL2_causalConvFun G₂ u] with ξ h12 h1 h2
  rw [ContinuousLinearMap.comp_apply, causalConvOp_def, h12, causalConvOp_def, h1,
    causalConvOp_def, h2, freqResp_comp]
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

end CausalConvolution

/-! ### 4. Non-vacuity and concrete domain witnesses -/

section Witnesses

private lemma singularValues_fin1 (M : Matrix (Fin 1) (Fin 1) ℂ) :
    maxSingularValue M = ‖M 0 0‖ ∧ minSingularValue M = ‖M 0 0‖ := by
  have hx : ‖(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 1))‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 0
  have hn : ‖M.toEuclideanLin (EuclideanSpace.single 0 (1 : ℂ))‖ = ‖M 0 0‖ := by
    rw [show M.toEuclideanLin (EuclideanSpace.single 0 (1 : ℂ)) =
        M 0 0 • EuclideanSpace.single 0 (1 : ℂ) by ext i; fin_cases i; simp [Matrix.toLpLin_apply],
      norm_smul, hx, mul_one]
  simp [maxSingularValue_def, minSingularValue_def,
    M.toEuclideanLin.singularValues_eq_single_of_finrank_eq_one
      (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 1)) hx, hn]
private def witnessFin1 : HurwitzStateSpace 1 1 1 where
  A := !![-1]; B := !![1]; C := !![1]; D := !![1]
  hurwitz := by
    rw [show (!![(-1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) = -1 by
      ext i j; fin_cases i; fin_cases j; simp]
    exact Matrix.isHurwitzStable_neg_one

/-- Non-vacuity witness on a nontrivial $1$-state Hurwitz realization $(A, B, C, D) = (-1, 1, 1, 1)$
with $H_\infty$ norm $2$ and minimum singular value gain $1$, acting causally on an $\mathcal{L}_2$
step pulse $u_0 = \mathbf{1}_{(0, 1]}$. -/
theorem nonvacuity_hurwitzStateSpace_fin1 :
    ∃ (G : HurwitzStateSpace 1 1 1) (u₀ : VectorL2 (Fin 1)),
      G.A = !![-1] ∧ hInfNorm G = 2 ∧ hInfMinGain G = 1 ∧ ‖u₀‖ = 1 ∧
        1 ≤ ‖causalConvOp G u₀‖ ∧ ‖causalConvOp G u₀‖ ≤ 2 ∧ IsCausalOnL2 (causalConvOp G) := by
  let G := witnessFin1
  have hfreq : ∀ ω : ℝ, freqResp G ω 0 0 = (Complex.I * ω + 2) / (Complex.I * ω + 1) := fun ω ↦ by
    let z : ℂ := Complex.I * ω + 1
    have hz : z ≠ 0 := fun h ↦ by simpa [z, Complex.mul_re] using congrArg Complex.re h
    have hinv : ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        G.A.map Complex.ofReal)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ z⁻¹ :=
      Matrix.inv_eq_right_inv (by
        ext i j; fin_cases i; fin_cases j
        simp [G, witnessFin1, z, Matrix.mul_apply, mul_inv_cancel₀ hz])
    have hval : (G.C.map Complex.ofReal * (Matrix.of fun _ _ : Fin 1 ↦ z⁻¹) *
        G.B.map Complex.ofReal + G.D.map Complex.ofReal) 0 0 = z⁻¹ + 1 := by
      simp [G, witnessFin1, Matrix.add_apply, Matrix.mul_apply]
    rw [freqResp_def, transferMatrix_def, hinv, hval]
    dsimp [z] at hz ⊢
    have hz' : 1 + Complex.I * (ω : ℂ) ≠ 0 := by rwa [add_comm] at hz
    field_simp [hz, hz']; ring
  have hsq : ∀ ω : ℝ, ‖freqResp G ω 0 0‖ ^ 2 = (ω ^ 2 + 4) / (ω ^ 2 + 1) := fun ω ↦ by
    rw [hfreq ω, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]; simp; ring
  have hbounds : ∀ ω : ℝ, 1 ≤ ‖freqResp G ω 0 0‖ ∧ ‖freqResp G ω 0 0‖ ≤ 2 := fun ω ↦ by
    have hpos : (0 : ℝ) < ω ^ 2 + 1 := by positivity
    have h1 : 1 ≤ ‖freqResp G ω 0 0‖ ^ 2 := by rw [hsq, one_le_div hpos]; linarith [sq_nonneg ω]
    have h2 : ‖freqResp G ω 0 0‖ ^ 2 ≤ 4 := by rw [hsq, div_le_iff₀ hpos]; nlinarith [sq_nonneg ω]
    have hn := norm_nonneg (freqResp G ω 0 0); exact ⟨by nlinarith, by nlinarith⟩
  have hnorm_eq : hInfNorm G = 2 := le_antisymm
    (ciSup_le fun ω ↦ (singularValues_fin1 (freqResp G ω)).1 ▸ (hbounds ω).2)
    ((by simp [(singularValues_fin1 _).1, hfreq] : (2 : ℝ) ≤
      maxSingularValue (freqResp G 0)).trans (maxSingularValue_freqResp_le_hInfNorm G 0))
  have hgain_eq : hInfMinGain G = 1 := le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    let ω : ℝ := max 1 (3 / (2 * ε))
    have h1 : 3 ≤ 2 * ε * ω := by
      rw [mul_comm]; exact (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp (le_max_right _ _)
    have hdiv : 3 ≤ 2 * ε * (ω ^ 2 + 1) := by have := le_max_left (1 : ℝ) (3 / (2 * ε)); nlinarith
    have hsq_le : ‖freqResp G ω 0 0‖ ^ 2 ≤ (1 + ε) ^ 2 := by
      rw [hsq ω, div_le_iff₀ (by positivity : (0 : ℝ) < ω ^ 2 + 1)]; nlinarith [sq_nonneg ε]
    exact (hInfMinGain_le_minSingularValue_freqResp G ω).trans <| by
      rw [(singularValues_fin1 (freqResp G ω)).2]; nlinarith [norm_nonneg (freqResp G ω 0 0)])
    (le_ciInf fun ω ↦ (singularValues_fin1 (freqResp G ω)).2 ▸ (hbounds ω).1)
  have hIoc : halfLineMeasure (Set.Ioc (0 : ℝ) 1) = 1 := by
    rw [halfLineMeasure_def, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr fun _ (h : _ ∈ Set.Ioc (0 : ℝ) 1) ↦ Set.mem_Ici.mpr h.1.le,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  let u₀ : VectorL2 (Fin 1) := indicatorConstLp 2 measurableSet_Ioc
    (by rw [hIoc]; exact ENNReal.one_ne_top) (EuclideanSpace.single 0 1)
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), EuclideanSpace.orthonormal_single.1 0,
      Measure.real_def, hIoc]; simp
  exact ⟨G, u₀, rfl, hnorm_eq, hgain_eq, hu₀,
    by simpa [hgain_eq, hu₀] using hInfMinGain_mul_norm_le_causalConvOp G u₀,
    by simpa [hnorm_eq, hu₀] using norm_causalConvOp_le G u₀, isCausalOnL2_causalConvOp G⟩

/-- Non-vacuity witness for parallel sum on $2$ states, flat $1 \times 2$ singular values,
row-padded isometric energy preservation, and `shiftSubId` feedthrough block. -/
theorem nonvacuity_hurwitzStateSpace_fin2_and_flat :
    ∃ (G₁ : HurwitzStateSpace 1 1 1) (M : Matrix (Fin 1) (Fin 2) ℂ),
      causalConvOp (G₁.add G₁) = causalConvOp G₁ + causalConvOp G₁ ∧
      maxSingularValue M = 5 ∧ minSingularValue M = 0 ∧
      (∀ u : VectorL2 (Fin 1), ‖causalConvOp (G₁.padRows 2 (by decide)) u‖ = ‖causalConvOp G₁ u‖) ∧
      ((HurwitzStateSpace.constMatrix !![(3 : ℝ), 4]).shiftSubId 1).D = !![2, 4; 0, -1] := by
  let M : Matrix (Fin 1) (Fin 2) ℂ := !![(3 : ℂ), 4]
  have hmaxM : maxSingularValue M = 5 := by
    have hnorm : ‖Mᴴ.toEuclideanLin (EuclideanSpace.single 0 (1 : ℂ))‖ = 5 := by
      have hsq : ‖Mᴴ.toEuclideanLin (EuclideanSpace.single 0 (1 : ℂ))‖ ^ 2 = 25 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [M, Matrix.toLpLin_apply]; norm_num
      nlinarith [norm_nonneg (Mᴴ.toEuclideanLin (EuclideanSpace.single 0 (1 : ℂ)))]
    rw [maxSingularValue_def, ← LinearMap.singularValues_adjoint M.toEuclideanLin,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Mᴴ.toEuclideanLin.singularValues_eq_single_of_finrank_eq_one
        (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 1)) (EuclideanSpace.orthonormal_single.1 0)]
    simp [hnorm]
  refine ⟨witnessFin1, M, causalConvOp_add witnessFin1 witnessFin1, hmaxM,
    minSingularValue_eq_zero_of_lt (by decide) M, fun u ↦ by
      rw [causalConvOp_padRows, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, (vecInject 2 1 (by decide)).norm_map],
    by ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num⟩

end Witnesses

end Dynamics

end
