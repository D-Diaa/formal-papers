/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.OperatorScaling.CommutativeRank

/-!
# Computable Effective Higman's Trick and Valiant Formula Linearization

Computable linearization of matrices of division-free noncommutative arithmetic formulas over a
commutative ring `R`:
- `NoncommPolyFormula`: syntactic division-free formulas (`const`, `var`, `neg`, `add`, `mul`) with
  gate count `size`, multiplication-gate count `mulGates`, evaluations `eval` in `FreeAlgebra R X`
  and `evalMvPolynomial` in `MvPolynomial X R`, and constant predicate `AllConsts`.
- `NoncommPolyFormula.higmanLinearize`, `NoncommPolyFormula.higmanLinearize_spec`, and
  `NoncommPolyFormula.det_map_higmanLinearize`: computable Effective Higman's Trick transforming
  `M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X)` with `k = matrixMulGates M` multiplication
  gates into `(P, P⁻¹, Q, Q⁻¹, N)` over `FreeAlgebra R X` such that
  `P * padIdentity k (M.map eval) * Q = N.map eval`, every entry of `N` has `0` multiplication
  gates (`totalDegree ≤ 1`), constant bounds are preserved, and `det(P) = det(Q) = 1` under every
  commutative specialization.
- `NoncommPolyFormula.divRingRank_higmanLinearize` and
  `NoncommPolyFormula.commRank_higmanLinearize`: exact preservation of division-ring rank corank
  (`divRingRank = divRingRank + k`) and commutative rational rank corank
  (`commRank = commRank + k`).
- `NoncommPolyFormula.valiantLinearize` and `NoncommPolyFormula.det_valiantLinearize`: Valiant's
  universal determinantal completeness for division-free formulas (`det(valiantLinearize φ) =
  φ.evalMvPolynomial` of size `1 + φ.mulGates ≤ φ.size`).

## Main declarations

- `NoncommPolyFormula`, `size`, `mulGates`, `mulGates_lt_size`, `eval`, `evalMvPolynomial`,
  `AllConsts`, `allConsts_true`.
-/

@[expose] public section

/-- Syntactic division-free noncommutative arithmetic formulas over `R` and variable set `X`. -/
inductive NoncommPolyFormula (R X : Type*) : Type _
  | const (c : R) : NoncommPolyFormula R X
  | var (x : X) : NoncommPolyFormula R X
  | neg (φ : NoncommPolyFormula R X) : NoncommPolyFormula R X
  | add (φ₁ φ₂ : NoncommPolyFormula R X) : NoncommPolyFormula R X
  | mul (φ₁ φ₂ : NoncommPolyFormula R X) : NoncommPolyFormula R X
  deriving DecidableEq

namespace NoncommPolyFormula

/-- Number of gates in a division-free noncommutative formula (`≥ 1`). -/
def size {R X : Type*} : NoncommPolyFormula R X → ℕ
  | const _ => 1
  | var _ => 1
  | neg φ => φ.size + 1
  | add φ₁ φ₂ => φ₁.size + φ₂.size + 1
  | mul φ₁ φ₂ => φ₁.size + φ₂.size + 1

/-- Definitional expansion of `NoncommPolyFormula.size`. -/
theorem size_def {R X : Type*} (φ : NoncommPolyFormula R X) :
    φ.size = match φ with
      | const _ => 1
      | var _ => 1
      | neg ψ => ψ.size + 1
      | add ψ₁ ψ₂ => ψ₁.size + ψ₂.size + 1
      | mul ψ₁ ψ₂ => ψ₁.size + ψ₂.size + 1 := by
  cases φ <;> rfl

/-- Number of multiplication gates in a division-free noncommutative formula. -/
def mulGates {R X : Type*} : NoncommPolyFormula R X → ℕ
  | const _ => 0
  | var _ => 0
  | neg φ => φ.mulGates
  | add φ₁ φ₂ => φ₁.mulGates + φ₂.mulGates
  | mul φ₁ φ₂ => φ₁.mulGates + φ₂.mulGates + 1

/-- Definitional expansion of `NoncommPolyFormula.mulGates`. -/
theorem mulGates_def {R X : Type*} (φ : NoncommPolyFormula R X) :
    φ.mulGates = match φ with
      | const _ => 0
      | var _ => 0
      | neg ψ => ψ.mulGates
      | add ψ₁ ψ₂ => ψ₁.mulGates + ψ₂.mulGates
      | mul ψ₁ ψ₂ => ψ₁.mulGates + ψ₂.mulGates + 1 := by
  cases φ <;> rfl

/-- `mulGates` is strictly bounded by `size` (`mulGates < size`). -/
theorem mulGates_lt_size {R X : Type*} (φ : NoncommPolyFormula R X) :
    φ.mulGates < φ.size := by
  induction φ with
  | const _ => simp [mulGates, size]
  | var _ => simp [mulGates, size]
  | neg _ ih => simp only [mulGates, size]; omega
  | add _ _ ih1 ih2 => simp only [mulGates, size]; omega
  | mul _ _ ih1 ih2 => simp only [mulGates, size]; omega

/-- Evaluation of `NoncommPolyFormula R X` in `FreeAlgebra R X`. -/
def eval {R X : Type*} [CommRing R] : NoncommPolyFormula R X → FreeAlgebra R X
  | const c => algebraMap R (FreeAlgebra R X) c
  | var x => FreeAlgebra.ι R x
  | neg φ => -φ.eval
  | add φ₁ φ₂ => φ₁.eval + φ₂.eval
  | mul φ₁ φ₂ => φ₁.eval * φ₂.eval

/-- Definitional expansion of `NoncommPolyFormula.eval`. -/
theorem eval_def {R X : Type*} [CommRing R] (φ : NoncommPolyFormula R X) :
    φ.eval = match φ with
      | const c => algebraMap R (FreeAlgebra R X) c
      | var x => FreeAlgebra.ι R x
      | neg ψ => -ψ.eval
      | add ψ₁ ψ₂ => ψ₁.eval + ψ₂.eval
      | mul ψ₁ ψ₂ => ψ₁.eval * ψ₂.eval := by
  cases φ <;> rfl

/-- Evaluation of `NoncommPolyFormula R X` in `MvPolynomial X R` (for commutative formulas). -/
noncomputable def evalMvPolynomial {R X : Type*} [CommRing R] :
    NoncommPolyFormula R X → MvPolynomial X R :=
  fun φ ↦ FreeAlgebra.lift R MvPolynomial.X φ.eval

/-- Definitional expansion of `NoncommPolyFormula.evalMvPolynomial`. -/
theorem evalMvPolynomial_def {R X : Type*} [CommRing R] (φ : NoncommPolyFormula R X) :
    φ.evalMvPolynomial = FreeAlgebra.lift R MvPolynomial.X φ.eval :=
  rfl

/-- Predicate that all scalar constants in a formula satisfy `P`. -/
def AllConsts {R X : Type*} (P : R → Prop) : NoncommPolyFormula R X → Prop
  | const c => P c
  | var _ => True
  | neg φ => φ.AllConsts P
  | add φ₁ φ₂ => φ₁.AllConsts P ∧ φ₂.AllConsts P
  | mul φ₁ φ₂ => φ₁.AllConsts P ∧ φ₂.AllConsts P

/-- Definitional expansion of `NoncommPolyFormula.AllConsts`. -/
theorem allConsts_def {R X : Type*} (P : R → Prop) (φ : NoncommPolyFormula R X) :
    φ.AllConsts P ↔ match φ with
      | const c => P c
      | var _ => True
      | neg ψ => ψ.AllConsts P
      | add ψ₁ ψ₂ => ψ₁.AllConsts P ∧ ψ₂.AllConsts P
      | mul ψ₁ ψ₂ => ψ₁.AllConsts P ∧ ψ₂.AllConsts P := by
  cases φ <;> rfl

/-- Trivial constant predicate holds on every formula. -/
@[simp]
theorem allConsts_true {R X : Type*} (φ : NoncommPolyFormula R X) :
    φ.AllConsts (fun _ ↦ True) := by
  induction φ <;> simp [AllConsts, *]

/-- Every multiplication-free formula (`φ.mulGates = 0`) evaluates to an affine linear polynomial
of total degree `≤ 1` in `FreeAlgebra R X`. -/
theorem totalDegree_eval_le_one_of_mulGates_eq_zero {R X : Type*} [CommRing R]
    {φ : NoncommPolyFormula R X} (h0 : φ.mulGates = 0) :
    φ.eval.totalDegree ≤ 1 := by
  classical
  induction φ with
  | const c =>
    rw [eval, FreeAlgebra.totalDegree_le_iff]
    intro w hw
    rw [FreeAlgebra.wordCoeff_algebraMap] at hw
    split_ifs at hw with hw1
    · rw [hw1]; simp
    · exact absurd rfl hw
  | var x =>
    rw [eval, FreeAlgebra.totalDegree_le_iff]
    intro w hw
    rw [FreeAlgebra.wordCoeff_ι] at hw
    split_ifs at hw with hwx
    · rw [hwx]; simp
    · exact absurd rfl hw
  | neg ψ ih =>
    rw [eval, FreeAlgebra.totalDegree_le_iff]
    intro w hw
    rw [FreeAlgebra.wordCoeff_neg, neg_ne_zero] at hw
    exact (FreeAlgebra.length_le_totalDegree hw).trans (ih h0)
  | add ψ₁ ψ₂ ih1 ih2 =>
    simp only [mulGates, Nat.add_eq_zero_iff] at h0
    rw [eval, FreeAlgebra.totalDegree_le_iff]
    intro w hw
    rw [FreeAlgebra.wordCoeff_add] at hw
    by_cases hw1 : FreeAlgebra.wordCoeff ψ₁.eval w ≠ 0
    · exact (FreeAlgebra.length_le_totalDegree hw1).trans (ih1 h0.1)
    · push Not at hw1
      rw [hw1, zero_add] at hw
      exact (FreeAlgebra.length_le_totalDegree hw).trans (ih2 h0.2)
  | mul _ _ _ _ => simp [mulGates] at h0

/-- Decompose a formula with `1 ≤ φ.mulGates` as `a + b * c` peeling off one top-level product. -/
def splitTopMul {R X : Type*} [Zero R] :
    (φ : NoncommPolyFormula R X) → 1 ≤ φ.mulGates →
      NoncommPolyFormula R X × NoncommPolyFormula R X × NoncommPolyFormula R X
  | const _, h => absurd h (by simp [mulGates])
  | var _, h => absurd h (by simp [mulGates])
  | neg ψ, h =>
    let s := splitTopMul ψ h
    (neg s.1, neg s.2.1, s.2.2)
  | add ψ₁ ψ₂, h =>
    if h1 : 1 ≤ ψ₁.mulGates then
      let s := splitTopMul ψ₁ h1
      (add s.1 ψ₂, s.2.1, s.2.2)
    else
      have h2 : 1 ≤ ψ₂.mulGates := by simp only [mulGates] at h; omega
      let s := splitTopMul ψ₂ h2
      (add ψ₁ s.1, s.2.1, s.2.2)
  | mul ψ₁ ψ₂, _ => (const 0, ψ₁, ψ₂)

/-- Definitional expansion of `NoncommPolyFormula.splitTopMul` on `mul`. -/
theorem splitTopMul_mul {R X : Type*} [Zero R] (ψ₁ ψ₂ : NoncommPolyFormula R X)
    (h : 1 ≤ (mul ψ₁ ψ₂).mulGates) :
    splitTopMul (mul ψ₁ ψ₂) h = (const 0, ψ₁, ψ₂) :=
  rfl

private lemma splitTopMul_spec {R X : Type*} [CommRing R] {P : R → Prop} (hP0 : P 0)
    (φ : NoncommPolyFormula R X) (h : 1 ≤ φ.mulGates) :
    let s := splitTopMul φ h
    φ.eval = s.1.eval + s.2.1.eval * s.2.2.eval ∧
      φ.mulGates = s.1.mulGates + s.2.1.mulGates + s.2.2.mulGates + 1 ∧
      (φ.AllConsts P → s.1.AllConsts P ∧ s.2.1.AllConsts P ∧ s.2.2.AllConsts P) := by
  induction φ with
  | const _ => exact absurd h (by simp [mulGates])
  | var _ => exact absurd h (by simp [mulGates])
  | neg ψ ih =>
    dsimp only [splitTopMul]
    obtain ⟨heval, hmg, hconst⟩ := ih h
    refine ⟨?_, ?_, fun hp ↦ ?_⟩
    · simp only [eval, heval, neg_mul, neg_add_rev]; abel
    · simp only [mulGates] at hmg ⊢; exact hmg
    · obtain ⟨ha, hb, hc⟩ := hconst hp; exact ⟨ha, hb, hc⟩
  | add ψ₁ ψ₂ ih1 ih2 =>
    dsimp only [splitTopMul]
    split_ifs with h1
    · obtain ⟨heval, hmg, hconst⟩ := ih1 h1
      refine ⟨?_, ?_, fun hp ↦ ?_⟩
      · simp only [eval, heval]; abel
      · simp only [mulGates] at hmg ⊢; omega
      · obtain ⟨ha, hb, hc⟩ := hconst hp.1; exact ⟨⟨ha, hp.2⟩, hb, hc⟩
    · have h2 : 1 ≤ ψ₂.mulGates := by simp only [mulGates] at h; omega
      obtain ⟨heval, hmg, hconst⟩ := ih2 h2
      refine ⟨?_, ?_, fun hp ↦ ?_⟩
      · simp only [eval, heval]; abel
      · simp only [mulGates] at hmg ⊢; omega
      · obtain ⟨ha, hb, hc⟩ := hconst hp.2; exact ⟨⟨hp.1, ha⟩, hb, hc⟩
  | mul ψ₁ ψ₂ _ _ =>
    dsimp only [splitTopMul]
    refine ⟨by simp [eval], by simp [mulGates], fun hp ↦ ⟨hP0, hp.1, hp.2⟩⟩

/-- Total number of multiplication gates across all entries of a formula matrix. -/
def matrixMulGates {m n : ℕ} {R X : Type*}
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X)) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j).mulGates

/-- Definitional expansion of `NoncommPolyFormula.matrixMulGates`. -/
theorem matrixMulGates_def {m n : ℕ} {R X : Type*}
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X)) :
    matrixMulGates M = ∑ i : Fin m, ∑ j : Fin n, (M i j).mulGates :=
  rfl

/-- Pad a matrix `A : Matrix (Fin m) (Fin n) S` with a `k × k` identity block `A ⊕ I_k` of
dimensions `Fin (m + k) × Fin (n + k)`. -/
def padIdentity {m n : ℕ} {S : Type*} [Zero S] [One S] (k : ℕ)
    (A : Matrix (Fin m) (Fin n) S) : Matrix (Fin (m + k)) (Fin (n + k)) S :=
  Matrix.of fun i j ↦
    if hi : i.1 < m then
      if hj : j.1 < n then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if j.1 < n then 0 else if i.1 - m = j.1 - n then 1 else 0

/-- Definitional expansion of `NoncommPolyFormula.padIdentity`. -/
theorem padIdentity_def {m n : ℕ} {S : Type*} [Zero S] [One S] (k : ℕ)
    (A : Matrix (Fin m) (Fin n) S) :
    padIdentity k A = Matrix.of fun i j ↦
      if hi : i.1 < m then
        if hj : j.1 < n then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if j.1 < n then 0 else if i.1 - m = j.1 - n then 1 else 0 :=
  rfl

/-- Locate the first column index in a row containing at least one multiplication gate. -/
def findRowMulCell {R X : Type*} : {n : ℕ} →
    (row : Fin n → NoncommPolyFormula R X) → (∃ j, 1 ≤ (row j).mulGates) →
      (j : Fin n) ×' (1 ≤ (row j).mulGates)
  | 0, _, h => absurd h (by rintro ⟨j, _⟩; exact j.elim0)
  | n + 1, row, h =>
    if h0 : 1 ≤ (row 0).mulGates then ⟨0, h0⟩
    else
      have htail : ∃ j : Fin n, 1 ≤ (row j.succ).mulGates := by
        rcases h with ⟨j, hj⟩
        cases j using Fin.cases with
        | zero => exact absurd hj h0
        | succ j' => exact ⟨j', hj⟩
      let ⟨j', hj'⟩ := findRowMulCell (fun j : Fin n ↦ row j.succ) htail
      ⟨j'.succ, hj'⟩

/-- Specification of `NoncommPolyFormula.findRowMulCell`: the returned index has `1 ≤ mulGates`. -/
theorem findRowMulCell_mulGates_pos {n : ℕ} {R X : Type*} (row : Fin n → NoncommPolyFormula R X)
    (h : ∃ j, 1 ≤ (row j).mulGates) :
    1 ≤ (row (findRowMulCell row h).1).mulGates :=
  (findRowMulCell row h).2

/-- Locate the lexicographically first entry `(i, j)` of `M` with `1 ≤ (M i j).mulGates`. -/
def findMulCell {R X : Type*} : {m n : ℕ} →
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X)) → 1 ≤ matrixMulGates M →
      (i : Fin m) × (j : Fin n) ×' (1 ≤ (M i j).mulGates)
  | 0, _, M, h => absurd h (by simp [matrixMulGates])
  | _ + 1, _, M, h =>
    if hrow : ∃ j, 1 ≤ (M 0 j).mulGates then
      let ⟨j, hj⟩ := findRowMulCell (M 0) hrow
      ⟨0, j, hj⟩
    else
      have htail : 1 ≤ matrixMulGates (fun i j ↦ M i.succ j) := by
        rw [matrixMulGates, Fin.sum_univ_succ] at h
        have hr0 : ∑ j, (M 0 j).mulGates = 0 := by
          push Not at hrow
          exact Finset.sum_eq_zero fun j _ ↦ by have := hrow j; omega
        rw [hr0, zero_add] at h
        exact h
      let ⟨i', j', hij'⟩ := findMulCell (fun i j ↦ M i.succ j) htail
      ⟨i'.succ, j', hij'⟩

/-- Definitional specification of `NoncommPolyFormula.findMulCell`: the returned cell has
`1 ≤ mulGates`. -/
theorem findMulCell_mulGates_pos {m n : ℕ} {R X : Type*}
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X)) (h : 1 ≤ matrixMulGates M) :
    1 ≤ (M (findMulCell M h).1 (findMulCell M h).2.1).mulGates :=
  (findMulCell M h).2.2

/-- Single elementary Higman linearization step replacing `(i₀, j₀)` (`a + b * c`) by bordering
with `b`, `-c`, and `1`. -/
def higmanStepMatrix {m n : ℕ} {R X : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X))
    (i₀ : Fin m) (j₀ : Fin n) (a b c : NoncommPolyFormula R X) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) (NoncommPolyFormula R X) :=
  Matrix.of fun i j ↦
    if hi : i.1 < m then
      if hj : j.1 < n then
        if (⟨i.1, hi⟩ : Fin m) = i₀ ∧ (⟨j.1, hj⟩ : Fin n) = j₀ then a else M ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else
        if (⟨i.1, hi⟩ : Fin m) = i₀ then b else const 0
    else
      if hj : j.1 < n then
        if (⟨j.1, hj⟩ : Fin n) = j₀ then neg c else const 0
      else const 1

/-- Definitional expansion of `NoncommPolyFormula.higmanStepMatrix`. -/
theorem higmanStepMatrix_def {m n : ℕ} {R X : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X))
    (i₀ : Fin m) (j₀ : Fin n) (a b c : NoncommPolyFormula R X) :
    higmanStepMatrix M i₀ j₀ a b c = Matrix.of fun i j ↦
      if hi : i.1 < m then
        if hj : j.1 < n then
          if (⟨i.1, hi⟩ : Fin m) = i₀ ∧ (⟨j.1, hj⟩ : Fin n) = j₀ then a
          else M ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else
          if (⟨i.1, hi⟩ : Fin m) = i₀ then b else const 0
      else
        if hj : j.1 < n then
          if (⟨j.1, hj⟩ : Fin n) = j₀ then neg c else const 0
        else const 1 :=
  rfl

/-- Elementary matrix with `x` at `(r, c)` and `0` elsewhere. -/
def elemMat {k : ℕ} {S : Type*} [Zero S] (r c : Fin k) (x : S) : Matrix (Fin k) (Fin k) S :=
  Matrix.of fun u v ↦ if u = r ∧ v = c then x else 0

/-- Definitional expansion of `NoncommPolyFormula.elemMat`. -/
theorem elemMat_def {k : ℕ} {S : Type*} [Zero S] (r c : Fin k) (x : S) :
    elemMat r c x = Matrix.of fun u v ↦ if u = r ∧ v = c then x else 0 :=
  rfl

private lemma higmanStep_det {m n : ℕ} {R X C : Type*} [CommRing R] [CommRing C]
    (i₀ : Fin m) (j₀ : Fin n) (b c : NoncommPolyFormula R X)
    (ψ : FreeAlgebra R X →+* C) :
    ((((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (FreeAlgebra R X)) +
        elemMat (Fin.castAdd 1 i₀) (Fin.last m) b.eval).map ψ).det = 1) ∧
    ((((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (FreeAlgebra R X)) -
        elemMat (Fin.last n) (Fin.castAdd 1 j₀) c.eval).map ψ).det = 1) := by
  have hne_m : Fin.last m ≠ Fin.castAdd 1 i₀ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_castAdd] at hv
    exact Nat.ne_of_gt i₀.isLt hv
  have hne_n : Fin.castAdd 1 j₀ ≠ Fin.last n := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_last] at hv
    exact Nat.ne_of_lt j₀.isLt hv
  set L := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (FreeAlgebra R X)) +
    elemMat (Fin.castAdd 1 i₀) (Fin.last m) b.eval
  set S := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (FreeAlgebra R X)) -
    elemMat (Fin.last n) (Fin.castAdd 1 j₀) c.eval
  constructor
  · have htriL : (L.map ψ).IsUpperTriangular := fun u v huv ↦ by
      have hne_uv : u ≠ v := Fin.ne_of_gt huv
      have hnot_i0 : ¬ (u = Fin.castAdd 1 i₀ ∧ v = Fin.last m) := fun ⟨hu, hv⟩ ↦ by
        rw [hu, hv] at huv; exact absurd huv (not_lt.mpr (Nat.le_of_lt i₀.isLt))
      simp only [L, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, hne_uv, ↓reduceIte,
        zero_add, elemMat_def, Matrix.of_apply, hnot_i0, map_zero]
    rw [Matrix.det_of_isUpperTriangular htriL, Finset.prod_eq_one]
    intro u _
    have hnot_eq : ¬ (u = Fin.castAdd 1 i₀ ∧ u = Fin.last m) := fun ⟨h1, h2⟩ ↦
      hne_m (h2.symm.trans h1)
    simp [L, elemMat_def, Matrix.of_apply, hnot_eq]
  · have htriS : (S.map ψ).IsLowerTriangular := fun u v huv ↦ by
      have hne_uv : u ≠ v := Fin.ne_of_lt huv
      have hnot_j0 : ¬ (u = Fin.last n ∧ v = Fin.castAdd 1 j₀) := fun ⟨hu, hv⟩ ↦ by
        rw [hu, hv] at huv; exact absurd huv (not_lt.mpr (Nat.le_of_lt j₀.isLt))
      simp only [S, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, hne_uv, ↓reduceIte,
        zero_sub, elemMat_def, Matrix.of_apply, hnot_j0, map_zero, neg_zero]
    rw [Matrix.det_of_isLowerTriangular (S.map ψ) htriS, Finset.prod_eq_one]
    intro u _
    have hnot_eq : ¬ (u = Fin.last n ∧ u = Fin.castAdd 1 j₀) := fun ⟨h1, h2⟩ ↦
      hne_n (h2.symm.trans h1)
    simp [S, elemMat_def, Matrix.of_apply, hnot_eq]

private lemma higmanStep_algebra {m n : ℕ} {R X : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X))
    (i₀ : Fin m) (j₀ : Fin n) {a b c : NoncommPolyFormula R X}
    (hsplit : (M i₀ j₀).eval = a.eval + b.eval * c.eval) :
    let L := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (FreeAlgebra R X)) +
      elemMat (Fin.castAdd 1 i₀) (Fin.last m) b.eval
    let L_inv := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (FreeAlgebra R X)) -
      elemMat (Fin.castAdd 1 i₀) (Fin.last m) b.eval
    let S := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (FreeAlgebra R X)) -
      elemMat (Fin.last n) (Fin.castAdd 1 j₀) c.eval
    let S_inv := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (FreeAlgebra R X)) +
      elemMat (Fin.last n) (Fin.castAdd 1 j₀) c.eval
    L * L_inv = 1 ∧ L_inv * L = 1 ∧ S * S_inv = 1 ∧ S_inv * S = 1 ∧
      L * padIdentity 1 (M.map eval) * S = (higmanStepMatrix M i₀ j₀ a b c).map eval := by
  intro L L_inv S S_inv
  have hne_m : Fin.last m ≠ Fin.castAdd 1 i₀ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_castAdd] at hv
    exact Nat.ne_of_gt i₀.isLt hv
  have hne_n : Fin.castAdd 1 j₀ ≠ Fin.last n := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_last] at hv
    exact Nat.ne_of_lt j₀.isLt hv
  have hsqL : elemMat (Fin.castAdd 1 i₀) (Fin.last m) b.eval *
      elemMat (Fin.castAdd 1 i₀) (Fin.last m) b.eval = 0 := by
    refine Matrix.ext fun u v ↦ ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun w _ ↦ by
      by_cases hw : w = Fin.last m
      · subst hw; simp [elemMat_def, Matrix.of_apply, hne_m]
      · simp [elemMat_def, Matrix.of_apply, hw]
  have hsqS : elemMat (Fin.last n) (Fin.castAdd 1 j₀) c.eval *
      elemMat (Fin.last n) (Fin.castAdd 1 j₀) c.eval = 0 := by
    refine Matrix.ext fun u v ↦ ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun w _ ↦ by
      by_cases hw : w = Fin.castAdd 1 j₀
      · subst hw; simp [elemMat_def, Matrix.of_apply, hne_n]
      · simp [elemMat_def, Matrix.of_apply, hw]
  have hLL1 : L * L_inv = 1 := by
    simp only [L, L_inv, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsqL]; abel
  have hLL2 : L_inv * L = 1 := by
    simp only [L, L_inv, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsqL]; abel
  have hSS1 : S * S_inv = 1 := by
    simp only [S, S_inv, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsqS]; abel
  have hSS2 : S_inv * S = 1 := by
    simp only [S, S_inv, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsqS]; abel
  refine ⟨hLL1, hLL2, hSS1, hSS2, Matrix.ext fun u v ↦ ?_⟩
  have hLP : (L * padIdentity 1 (M.map eval)) u = fun w : Fin (n + 1) ↦
      padIdentity 1 (M.map eval) u w +
        if u = Fin.castAdd 1 i₀ ∧ w = Fin.last n then b.eval else 0 := by
    funext w
    simp only [L, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
    congr 1
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
    · by_cases hu : u = Fin.castAdd 1 i₀
      · subst hu
        simp only [elemMat_def, Matrix.of_apply, true_and, ↓reduceIte, padIdentity_def,
          Fin.val_last, lt_self_iff_false, Nat.sub_self]
        by_cases hw : w.1 < n
        · have hw_ne : w ≠ Fin.last n := fun h ↦ by rw [h] at hw; exact Nat.lt_irrefl n hw
          simp [hw, hw_ne]
        · have hw_eq : w = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hw_eq; simp
      · simp [elemMat_def, Matrix.of_apply, hu]
    · intro r _ hr
      have hr' : r ≠ Fin.last m := hr
      simp [elemMat_def, Matrix.of_apply, hr']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Matrix.mul_apply, hLP, Fin.sum_univ_castSucc]
  have hS_cast : ∀ w : Fin n, S w.castSucc v = if w.castSucc = v then 1 else 0 := fun w ↦ by
    have hw_ne : w.castSucc ≠ Fin.last n := Fin.castSucc_ne_last w
    simp [S, Matrix.one_apply, elemMat_def, Matrix.of_apply, hw_ne]
  have hS_last : S (Fin.last n) v =
      (if Fin.last n = v then 1 else 0) - if v = Fin.castAdd 1 j₀ then c.eval else 0 := by
    simp [S, Matrix.one_apply, elemMat_def, Matrix.of_apply]
  simp_rw [hS_cast, hS_last]
  by_cases hv : v.1 < n
  · let v' : Fin n := ⟨v.1, hv⟩
    have hv'_eq : v'.castSucc = v := Fin.ext rfl
    have hsum_cast : (∑ w : Fin n,
        (padIdentity 1 (M.map eval) u w.castSucc +
          if u = Fin.castAdd 1 i₀ ∧ w.castSucc = Fin.last n then b.eval else 0) *
          if w.castSucc = v then 1 else 0) = padIdentity 1 (M.map eval) u v := by
      rw [Finset.sum_eq_single v']
      · have hv_ne : v ≠ Fin.last n := fun h ↦ by rw [h] at hv; exact Nat.lt_irrefl n hv
        simp [hv'_eq, hv_ne]
      · intro w _ hw
        have hwv : w.castSucc ≠ v := fun h ↦ hw (Fin.castSucc_injective _ (h.trans hv'_eq.symm))
        simp [hwv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hlast_ne : Fin.last n ≠ v := fun h ↦ by rw [← h] at hv; exact Nat.lt_irrefl n hv
    rw [hsum_cast]
    simp only [hlast_ne, ↓reduceIte, zero_sub]
    by_cases hu : u.1 < m
    · by_cases hij : (⟨u.1, hu⟩ : Fin m) = i₀ ∧ (⟨v.1, hv⟩ : Fin n) = j₀
      · have hu_eq : u = Fin.castAdd 1 i₀ := Fin.ext (congrArg (Fin.val : Fin m → ℕ) hij.1)
        have hv_eq : v = Fin.castAdd 1 j₀ := Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij.2)
        simp [padIdentity_def, higmanStepMatrix, hu_eq, hv_eq, hsplit]
      · have hnot_both : ¬ (u = Fin.castAdd 1 i₀ ∧ v = Fin.castAdd 1 j₀) := fun ⟨h1, h2⟩ ↦
          hij ⟨Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h1),
            Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h2)⟩
        by_cases hu_eq : u = Fin.castAdd 1 i₀
        · have hv_neq : v ≠ Fin.castAdd 1 j₀ := fun h2 ↦ hnot_both ⟨hu_eq, h2⟩
          have hv0_ne : (⟨v.1, hv⟩ : Fin n) ≠ j₀ := fun h2 ↦
            hij ⟨Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) hu_eq), h2⟩
          simp [padIdentity_def, higmanStepMatrix, hv, hu_eq, hv_neq, hv0_ne]
        · simp [padIdentity_def, higmanStepMatrix, hu, hv, hij, hu_eq]
    · have hu_eq : u = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hu_eq
      have hmu : Fin.last m ≠ Fin.castAdd 1 i₀ := hne_m
      by_cases hv0 : (⟨v.1, hv⟩ : Fin n) = j₀
      · have hv_eq : v = Fin.castAdd 1 j₀ := Fin.ext (congrArg (Fin.val : Fin n → ℕ) hv0)
        simp [padIdentity_def, higmanStepMatrix, eval, hv_eq, hmu]
      · have hv_neq : v ≠ Fin.castAdd 1 j₀ := fun h ↦
          hv0 (Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h))
        simp [padIdentity_def, higmanStepMatrix, eval, hv, hv0, hv_neq, hmu]
  · have hv_eq : v = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hv_eq
    have hsum_zero : (∑ w : Fin n,
        (padIdentity 1 (M.map eval) u w.castSucc +
          if u = Fin.castAdd 1 i₀ ∧ w.castSucc = Fin.last n then b.eval else 0) *
          if w.castSucc = Fin.last n then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by simp [Fin.castSucc_ne_last w]
    have hnj0 : Fin.last n ≠ Fin.castAdd 1 j₀ := hne_n.symm
    rw [hsum_zero, zero_add]
    simp only [↓reduceIte, hnj0, sub_zero, mul_one]
    by_cases hu : u.1 < m
    · by_cases hu0 : (⟨u.1, hu⟩ : Fin m) = i₀
      · have hu_eq : u = Fin.castAdd 1 i₀ := Fin.ext (congrArg (Fin.val : Fin m → ℕ) hu0)
        simp [padIdentity_def, higmanStepMatrix, hu_eq]
      · have hu_neq : u ≠ Fin.castAdd 1 i₀ := fun h ↦
          hu0 (Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h))
        simp [padIdentity_def, higmanStepMatrix, eval, hu, hu0, hu_neq]
    · have hu_eq : u = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hu_eq
      simp [padIdentity_def, higmanStepMatrix, eval, hne_m]

private lemma higmanStepMatrix_props {m n : ℕ} {R X : Type*} [Zero R] [One R] {P : R → Prop}
    (hP0 : P 0) (hP1 : P 1)
    {M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X)}
    {i₀ : Fin m} {j₀ : Fin n} {a b c : NoncommPolyFormula R X}
    (hmg : (M i₀ j₀).mulGates = a.mulGates + b.mulGates + c.mulGates + 1)
    (hM_const : ∀ i j, (M i j).AllConsts P)
    (habc_const : a.AllConsts P ∧ b.AllConsts P ∧ c.AllConsts P) :
    matrixMulGates (higmanStepMatrix M i₀ j₀ a b c) + 1 = matrixMulGates M ∧
      ∀ i j, (higmanStepMatrix M i₀ j₀ a b c i j).AllConsts P := by
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [matrixMulGates, Fin.sum_univ_castSucc]
    have hrows : ∑ i : Fin m, ∑ j : Fin (n + 1),
        (higmanStepMatrix M i₀ j₀ a b c i.castSucc j).mulGates =
        (∑ i : Fin m, ∑ j : Fin n,
          if i = i₀ ∧ j = j₀ then a.mulGates else (M i j).mulGates) + b.mulGates := by
      have h1 : ∀ i : Fin m, ∑ j : Fin (n + 1),
          (higmanStepMatrix M i₀ j₀ a b c i.castSucc j).mulGates =
          (∑ j : Fin n, if i = i₀ ∧ j = j₀ then a.mulGates else (M i j).mulGates) +
            if i = i₀ then b.mulGates else 0 := fun i ↦ by
        rw [Fin.sum_univ_castSucc]
        simp [higmanStepMatrix, apply_ite mulGates, mulGates]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hlast_row : ∑ j : Fin (n + 1),
        (higmanStepMatrix M i₀ j₀ a b c (Fin.last m) j).mulGates = c.mulGates := by
      rw [Fin.sum_univ_castSucc]
      simp [higmanStepMatrix, apply_ite mulGates, mulGates]
    rw [hrows, hlast_row, matrixMulGates]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have heq_i : ∑ i ∈ Finset.univ.erase i₀,
        (∑ j : Fin n, if i = i₀ ∧ j = j₀ then a.mulGates else (M i j).mulGates) =
        ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin n, (M i j).mulGates :=
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [Finset.ne_of_mem_erase hi]
    have h0_i0 : ∑ j : Fin n, (if i₀ = i₀ ∧ j = j₀ then a.mulGates else (M i₀ j).mulGates) =
        a.mulGates + ∑ j ∈ Finset.univ.erase j₀, (M i₀ j).mulGates := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      simp only [and_self, ↓reduceIte]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    have hM_i0 : ∑ j : Fin n, (M i₀ j).mulGates =
        (M i₀ j₀).mulGates + ∑ j ∈ Finset.univ.erase j₀, (M i₀ j).mulGates :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
    rw [heq_i, h0_i0, hM_i0]
    omega
  · simp only [higmanStepMatrix, Matrix.of_apply]
    split_ifs
    · exact habc_const.1
    · exact hM_const _ _
    · exact habc_const.2.1
    · exact hP0
    · exact habc_const.2.2
    · exact hP0
    · exact hP1

/-- Output bundle of Effective Higman's Trick: `(P, P_inv, Q, Q_inv, N)` over `FreeAlgebra R X`. -/
structure HigmanResult (m n k : ℕ) (R X : Type*) [CommRing R] where
  /-- Left invertible multiplier `P` of size `(m + k) × (m + k)`. -/
  leftMat : Matrix (Fin (m + k)) (Fin (m + k)) (FreeAlgebra R X)
  /-- Explicit two-sided inverse of `leftMat`. -/
  leftInv : Matrix (Fin (m + k)) (Fin (m + k)) (FreeAlgebra R X)
  /-- Right invertible multiplier `Q` of size `(n + k) × (n + k)`. -/
  rightMat : Matrix (Fin (n + k)) (Fin (n + k)) (FreeAlgebra R X)
  /-- Explicit two-sided inverse of `rightMat`. -/
  rightInv : Matrix (Fin (n + k)) (Fin (n + k)) (FreeAlgebra R X)
  /-- Resulting affine linear matrix `N = P * (A ⊕ I_k) * Q` of formula ASTs with `0` `mulGates`. -/
  linearFormulaMat : Matrix (Fin (m + k)) (Fin (n + k)) (NoncommPolyFormula R X)

/-- Definitional field projection lemma for `HigmanResult`. -/
theorem HigmanResult.mk_eta {m n k : ℕ} {R X : Type*} [CommRing R]
    (h : HigmanResult m n k R X) :
    HigmanResult.mk h.leftMat h.leftInv h.rightMat h.rightInv h.linearFormulaMat = h := by
  cases h; rfl

/-- Fuel-indexed recursive implementation of Effective Higman's Trick on `k = matrixMulGates M`. -/
def higmanAux {R X : Type*} [CommRing R] :
    (k : ℕ) → {m n : ℕ} → (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X)) →
      matrixMulGates M = k → HigmanResult m n k R X
  | 0, _, _, M, _ =>
    { leftMat := 1
      leftInv := 1
      rightMat := 1
      rightInv := 1
      linearFormulaMat := Matrix.of fun i j ↦ M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ }
  | k + 1, m, n, M, hk =>
    have hpos : 1 ≤ matrixMulGates M := by omega
    let cell := findMulCell M hpos
    let s := splitTopMul (M cell.1 cell.2.1) cell.2.2
    let M' := higmanStepMatrix M cell.1 cell.2.1 s.1 s.2.1 s.2.2
    have hk' : matrixMulGates M' = k := by
      have hmg := (splitTopMul_spec (P := fun _ ↦ True) trivial (M cell.1 cell.2.1) cell.2.2).2.1
      have hp := (higmanStepMatrix_props (P := fun _ ↦ True) trivial trivial hmg
        (fun i j ↦ allConsts_true (M i j))
        ⟨allConsts_true s.1, allConsts_true s.2.1, allConsts_true s.2.2⟩).1
      dsimp only [M', s] at hp ⊢
      omega
    let recRes := higmanAux k M' hk'
    let em : Fin (m + 1 + k) ≃ Fin (m + (k + 1)) := finCongr (by omega)
    let en : Fin (n + 1 + k) ≃ Fin (n + (k + 1)) := finCongr (by omega)
    let L1 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) (FreeAlgebra R X) :=
      padIdentity k ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) _) +
        elemMat (Fin.castAdd 1 cell.1) (Fin.last m) s.2.1.eval)
    let L1_inv : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) (FreeAlgebra R X) :=
      padIdentity k ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) _) -
        elemMat (Fin.castAdd 1 cell.1) (Fin.last m) s.2.1.eval)
    let S1 : Matrix (Fin (n + 1 + k)) (Fin (n + 1 + k)) (FreeAlgebra R X) :=
      padIdentity k ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) _) -
        elemMat (Fin.last n) (Fin.castAdd 1 cell.2.1) s.2.2.eval)
    let S1_inv : Matrix (Fin (n + 1 + k)) (Fin (n + 1 + k)) (FreeAlgebra R X) :=
      padIdentity k ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) _) +
        elemMat (Fin.last n) (Fin.castAdd 1 cell.2.1) s.2.2.eval)
    { leftMat := Matrix.reindex em em (recRes.leftMat * L1)
      leftInv := Matrix.reindex em em (L1_inv * recRes.leftInv)
      rightMat := Matrix.reindex en en (S1 * recRes.rightMat)
      rightInv := Matrix.reindex en en (recRes.rightInv * S1_inv)
      linearFormulaMat := Matrix.reindex em en recRes.linearFormulaMat }

/-- Base-case expansion of `NoncommPolyFormula.higmanAux` at `k = 0`. -/
theorem higmanAux_zero {m n : ℕ} {R X : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X)) (hk : matrixMulGates M = 0) :
    (higmanAux 0 M hk).leftMat = 1 ∧ (higmanAux 0 M hk).rightMat = 1 := by
  unfold higmanAux; exact ⟨rfl, rfl⟩

/-- **Computable Effective Higman's Trick**: linearizes any `m × n` matrix `M` of division-free
noncommutative formulas with `k = matrixMulGates M` multiplication gates into an `(m + k) × (n + k)`
matrix of multiplication-free (degree `≤ 1`) formulas. -/
def higmanLinearize {m n : ℕ} {R X : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X)) :
    HigmanResult m n (matrixMulGates M) R X :=
  higmanAux (matrixMulGates M) M rfl

/-- Definitional expansion of `NoncommPolyFormula.higmanLinearize`. -/
theorem higmanLinearize_def {m n : ℕ} {R X : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X)) :
    higmanLinearize M = higmanAux (matrixMulGates M) M rfl :=
  rfl

private lemma padIdentity_mul {m p n : ℕ} {S : Type*} [Semiring S] (k : ℕ)
    (A : Matrix (Fin m) (Fin p) S) (B : Matrix (Fin p) (Fin n) S) :
    padIdentity k A * padIdentity k B = padIdentity k (A * B) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  conv_rhs => rw [padIdentity_def, Matrix.of_apply]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < n
  · have h1 : ∑ l : Fin p, padIdentity k A i (Fin.castAdd k l) *
        padIdentity k B (Fin.castAdd k l) j = (A * B) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [padIdentity_def, hi, hj, l.isLt]
    have h2 : ∑ r : Fin k, padIdentity k A i (Fin.natAdd p r) *
        padIdentity k B (Fin.natAdd p r) j = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [padIdentity_def, hi]
    rw [h1, h2, add_zero]
    simp [hi, hj]
  · have h1 : ∑ l : Fin p, padIdentity k A i (Fin.castAdd k l) *
        padIdentity k B (Fin.castAdd k l) j = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [padIdentity_def, hj, l.isLt]
    have h2 : ∑ r : Fin k, padIdentity k A i (Fin.natAdd p r) *
        padIdentity k B (Fin.natAdd p r) j = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [padIdentity_def, hi]
    rw [h1, h2, add_zero]
    simp [hi, hj]
  · have h1 : ∑ l : Fin p, padIdentity k A i (Fin.castAdd k l) *
        padIdentity k B (Fin.castAdd k l) j = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [padIdentity_def, hi, l.isLt]
    have h2 : ∑ r : Fin k, padIdentity k A i (Fin.natAdd p r) *
        padIdentity k B (Fin.natAdd p r) j = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [padIdentity_def, hj]
    rw [h1, h2, add_zero]
    simp [hi, hj]
  · have h1 : ∑ l : Fin p, padIdentity k A i (Fin.castAdd k l) *
        padIdentity k B (Fin.castAdd k l) j = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [padIdentity_def, hi, l.isLt]
    have hr_idx : i.1 - m < k := by omega
    have h2 : ∑ r : Fin k, padIdentity k A i (Fin.natAdd p r) *
        padIdentity k B (Fin.natAdd p r) j = if i.1 - m = j.1 - n then 1 else 0 := by
      rw [Finset.sum_eq_single ⟨i.1 - m, hr_idx⟩]
      · simp [padIdentity_def, hi, hj]
      · intro r _ hr
        have hne : i.1 - m ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
        simp [padIdentity_def, hi, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1, h2, zero_add]
    simp [hi, hj]

private lemma padIdentity_one {m : ℕ} {S : Type*} [Semiring S] (k : ℕ) :
    padIdentity k (1 : Matrix (Fin m) (Fin m) S) = 1 := by
  ext i j
  rw [padIdentity_def, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · by_cases hij : i = j
    · subst hij; simp [hi]
    · have hne : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj⟩ := fun h ↦
        hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      simp [hi, hj, hij, hne]
  · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [hi, hj, hij]
  · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hi, hj, hij]
  · by_cases hij : i = j
    · subst hij; simp [hi]
    · have hsub : i.1 - m ≠ j.1 - m := fun h ↦ hij (Fin.ext (by omega))
      simp [hi, hj, hij, hsub]

private lemma padIdentity_det_map {m : ℕ} {S C : Type*} [Semiring S] [CommRing C] (k : ℕ)
    (A : Matrix (Fin m) (Fin m) S) (ψ : S →+* C) :
    ((padIdentity k A).map ψ).det = (A.map ψ).det := by
  let e : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
  have hfb : ((padIdentity k A).map ψ).submatrix e e =
      Matrix.fromBlocks (A.map ψ) 0 0 (1 : Matrix (Fin k) (Fin k) C) := by
    ext i j
    cases i with
    | inl i1 =>
      cases j with
      | inl j1 => simp [e, padIdentity_def, i1.isLt, j1.isLt]
      | inr j2 => simp [e, padIdentity_def, i1.isLt]
    | inr i2 =>
      cases j with
      | inl j1 => simp [e, padIdentity_def, j1.isLt]
      | inr j2 =>
        by_cases hij : i2 = j2
        · subst hij; simp [e, padIdentity_def]
        · have hsub : i2.1 ≠ j2.1 := Fin.val_ne_of_ne hij
          simp [e, padIdentity_def, hij, hsub]
  rw [← Matrix.det_submatrix_equiv_self e, hfb, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one]

private lemma padIdentity_reindex_succ {m n k : ℕ} {S : Type*} [Zero S] [One S]
    (B : Matrix (Fin m) (Fin n) S) :
    Matrix.reindex (finCongr (show m + 1 + k = m + (k + 1) by omega)).symm
      (finCongr (show n + 1 + k = n + (k + 1) by omega)).symm (padIdentity (k + 1) B) =
      padIdentity k (padIdentity 1 B) := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast, padIdentity_def, Matrix.of_apply]
  by_cases hu : u.1 < m + 1 <;> by_cases hv : v.1 < n + 1
  · by_cases hu0 : u.1 < m <;> by_cases hv0 : v.1 < n <;> simp [hu, hv, hu0, hv0]
  · have hv0 : ¬ v.1 < n := by omega
    by_cases hu0 : u.1 < m
    · simp [hu, hv, hu0, hv0]
    · have hneq : u.1 - m ≠ v.1 - n := by omega
      simp [hu, hv, hu0, hv0, hneq]
  · have hu0 : ¬ u.1 < m := by omega
    by_cases hv0 : v.1 < n
    · simp [hu, hv, hu0, hv0]
    · have hneq : u.1 - m ≠ v.1 - n := by omega
      simp [hu, hv, hu0, hv0, hneq]
  · have hu0 : ¬ u.1 < m := by omega
    have hv0 : ¬ v.1 < n := by omega
    simp only [hu, hv, hu0, hv0, ↓reduceDIte, ↓reduceIte]
    by_cases heq : u.1 - (m + 1) = v.1 - (n + 1)
    · have heq' : u.1 - m = v.1 - n := by omega
      simp [heq, heq']
    · have hneq' : u.1 - m ≠ v.1 - n := by omega
      simp [heq, hneq']

private lemma reindex_mul_reindex {a b c a' b' c' : ℕ} {S : Type*} [Semiring S]
    (ea : Fin a ≃ Fin a') (eb : Fin b ≃ Fin b') (ec : Fin c ≃ Fin c')
    (X : Matrix (Fin a) (Fin b) S) (Y : Matrix (Fin b) (Fin c) S) :
    Matrix.reindex ea eb X * Matrix.reindex eb ec Y = Matrix.reindex ea ec (X * Y) := by
  ext u v
  simp [Matrix.reindex_apply, Matrix.mul_apply, ← eb.symm.sum_comp]

private lemma matrix_map_mul {a b c : ℕ} {S T : Type*} [Semiring S] [Semiring T] (φ : S →+* T)
    (X : Matrix (Fin a) (Fin b) S) (Y : Matrix (Fin b) (Fin c) S) :
    (X * Y).map φ = X.map φ * Y.map φ := by
  ext i j
  simp [Matrix.mul_apply]

private lemma matrix_map_one {a : ℕ} {S T : Type*} [Semiring S] [Semiring T] (φ : S →+* T) :
    (1 : Matrix (Fin a) (Fin a) S).map φ = 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **Main Specification of Effective Higman's Trick**: for any `M : Matrix (Fin m) (Fin n)
(NoncommPolyFormula R X)` with `k := matrixMulGates M` and `res := higmanLinearize M`:
1. `res.leftMat * res.leftInv = 1`, `res.leftInv * res.leftMat = 1`,
   `res.rightMat * res.rightInv = 1`, and `res.rightInv * res.rightMat = 1`;
2. `res.leftMat * padIdentity k (M.map eval) * res.rightMat = res.linearFormulaMat.map eval`;
3. Every entry of `res.linearFormulaMat` has `0` multiplication gates (`totalDegree ≤ 1`);
4. Any constant-bound predicate `P` holding on `0`, `1`, and `M` holds on `res.linearFormulaMat`. -/
theorem higmanLinearize_spec {m n : ℕ} {R X : Type*} [CommRing R] {P : R → Prop}
    (hP0 : P 0) (hP1 : P 1)
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X))
    (hM_const : ∀ i j, (M i j).AllConsts P) :
    let res := higmanLinearize M
    res.leftMat * res.leftInv = 1 ∧
      res.leftInv * res.leftMat = 1 ∧
      res.rightMat * res.rightInv = 1 ∧
      res.rightInv * res.rightMat = 1 ∧
      res.leftMat * padIdentity (matrixMulGates M) (M.map eval) * res.rightMat =
        res.linearFormulaMat.map eval ∧
      (∀ i j, (res.linearFormulaMat i j).mulGates = 0) ∧
      (∀ i j, (res.linearFormulaMat i j).eval.totalDegree ≤ 1) ∧
      (∀ i j, (res.linearFormulaMat i j).AllConsts P) := by
  rw [higmanLinearize_def]
  suffices hind : ∀ (k : ℕ) {m n : ℕ} (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X))
      (hk : matrixMulGates M = k), (∀ i j, (M i j).AllConsts P) →
      let res := higmanAux k M hk
      res.leftMat * res.leftInv = 1 ∧
        res.leftInv * res.leftMat = 1 ∧
        res.rightMat * res.rightInv = 1 ∧
        res.rightInv * res.rightMat = 1 ∧
        res.leftMat * padIdentity k (M.map eval) * res.rightMat =
          res.linearFormulaMat.map eval ∧
        (∀ i j, (res.linearFormulaMat i j).mulGates = 0) ∧
        (∀ i j, (res.linearFormulaMat i j).eval.totalDegree ≤ 1) ∧
        (∀ i j, (res.linearFormulaMat i j).AllConsts P) from
    hind (matrixMulGates M) M rfl hM_const
  intro k
  induction k with
  | zero =>
    intro m n M hk hMc
    unfold higmanAux
    dsimp only
    have hmg0 : ∀ i j, (M i j).mulGates = 0 := fun i j ↦ by
      rw [matrixMulGates] at hk
      have h1 : ∑ j' : Fin n, (M i j').mulGates = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans hk.le)
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)).trans h1.le)
    refine ⟨Matrix.mul_one 1, Matrix.mul_one 1, Matrix.mul_one 1, Matrix.mul_one 1, ?_,
      fun i j ↦ hmg0 _ _, fun i j ↦ totalDegree_eval_le_one_of_mulGates_eq_zero (hmg0 _ _),
      fun i j ↦ hMc _ _⟩
    rw [Matrix.one_mul, Matrix.mul_one]
    refine Matrix.ext fun i j ↦ ?_
    simp [padIdentity_def]
  | succ k ih =>
    intro m n M hk hMc
    have hpos : 1 ≤ matrixMulGates M := by omega
    let cell := findMulCell M hpos
    let s := splitTopMul (M cell.1 cell.2.1) cell.2.2
    obtain ⟨hsplit, hmg_abc, hconst_abc⟩ := splitTopMul_spec hP0 (M cell.1 cell.2.1) cell.2.2
    let M' := higmanStepMatrix M cell.1 cell.2.1 s.1 s.2.1 s.2.2
    obtain ⟨hstep_mg, hM'_c⟩ :=
      higmanStepMatrix_props hP0 hP1 hmg_abc hMc (hconst_abc (hMc cell.1 cell.2.1))
    have hk' : matrixMulGates M' = k := by dsimp only [M', s] at hstep_mg ⊢; omega
    let recRes := higmanAux k M' hk'
    obtain ⟨hL1_ih, hL2_ih, hR1_ih, hR2_ih, hprod_ih, hmg_ih, hdeg_ih, hc_ih⟩ := ih M' hk' hM'_c
    obtain ⟨hsL1, hsL2, hsR1, hsR2, hs_prod⟩ := higmanStep_algebra M cell.1 cell.2.1 hsplit
    let em : Fin (m + 1 + k) ≃ Fin (m + (k + 1)) := finCongr (by omega)
    let en : Fin (n + 1 + k) ≃ Fin (n + (k + 1)) := finCongr (by omega)
    let L0 : Matrix (Fin (m + 1)) (Fin (m + 1)) (FreeAlgebra R X) :=
      1 + elemMat (Fin.castAdd 1 cell.1) (Fin.last m) s.2.1.eval
    let L0_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) (FreeAlgebra R X) :=
      1 - elemMat (Fin.castAdd 1 cell.1) (Fin.last m) s.2.1.eval
    let S0 : Matrix (Fin (n + 1)) (Fin (n + 1)) (FreeAlgebra R X) :=
      1 - elemMat (Fin.last n) (Fin.castAdd 1 cell.2.1) s.2.2.eval
    let S0_inv : Matrix (Fin (n + 1)) (Fin (n + 1)) (FreeAlgebra R X) :=
      1 + elemMat (Fin.last n) (Fin.castAdd 1 cell.2.1) s.2.2.eval
    unfold higmanAux
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, fun i j ↦ hmg_ih _ _, fun i j ↦ hdeg_ih _ _, fun i j ↦ hc_ih _ _⟩
    · rw [reindex_mul_reindex]
      have hmul : (recRes.leftMat * padIdentity k L0) * (padIdentity k L0_inv * recRes.leftInv) =
          recRes.leftMat * (padIdentity k L0 * padIdentity k L0_inv) * recRes.leftInv := by
        simp only [Matrix.mul_assoc]
      rw [hmul, padIdentity_mul, hsL1, padIdentity_one, Matrix.mul_one, hL1_ih]
      refine Matrix.ext fun u v ↦ ?_; simp [Matrix.reindex_apply, Matrix.one_apply]
    · rw [reindex_mul_reindex]
      have hmul : (padIdentity k L0_inv * recRes.leftInv) * (recRes.leftMat * padIdentity k L0) =
          padIdentity k L0_inv * (recRes.leftInv * recRes.leftMat) * padIdentity k L0 := by
        simp only [Matrix.mul_assoc]
      rw [hmul, hL2_ih, Matrix.mul_one, padIdentity_mul, hsL2, padIdentity_one]
      refine Matrix.ext fun u v ↦ ?_; simp [Matrix.reindex_apply, Matrix.one_apply]
    · rw [reindex_mul_reindex]
      have hmul : (padIdentity k S0 * recRes.rightMat) * (recRes.rightInv * padIdentity k S0_inv) =
          padIdentity k S0 * (recRes.rightMat * recRes.rightInv) * padIdentity k S0_inv := by
        simp only [Matrix.mul_assoc]
      rw [hmul, hR1_ih, Matrix.mul_one, padIdentity_mul, hsR1, padIdentity_one]
      refine Matrix.ext fun u v ↦ ?_; simp [Matrix.reindex_apply, Matrix.one_apply]
    · rw [reindex_mul_reindex]
      have hmul : (recRes.rightInv * padIdentity k S0_inv) * (padIdentity k S0 * recRes.rightMat) =
          recRes.rightInv * (padIdentity k S0_inv * padIdentity k S0) * recRes.rightMat := by
        simp only [Matrix.mul_assoc]
      rw [hmul, padIdentity_mul, hsR2, padIdentity_one, Matrix.mul_one, hR2_ih]
      refine Matrix.ext fun u v ↦ ?_; simp [Matrix.reindex_apply, Matrix.one_apply]
    · have hpad_id : padIdentity (k + 1) (M.map eval) =
          Matrix.reindex em en
            (Matrix.reindex em.symm en.symm (padIdentity (k + 1) (M.map eval))) := by
        refine Matrix.ext fun u v ↦ ?_; simp [Matrix.reindex_apply]
      conv_lhs => enter [1, 2]; rw [hpad_id]
      rw [reindex_mul_reindex, reindex_mul_reindex, padIdentity_reindex_succ]
      have hreind_map : (Matrix.reindex em en recRes.linearFormulaMat).map eval =
          Matrix.reindex em en (recRes.linearFormulaMat.map eval) := Matrix.ext fun _ _ ↦ rfl
      rw [hreind_map]
      refine congrArg (Matrix.reindex em en) ?_
      have hmul : (recRes.leftMat * padIdentity k L0) * padIdentity k (padIdentity 1 (M.map eval)) *
          (padIdentity k S0 * recRes.rightMat) =
          recRes.leftMat *
            (padIdentity k L0 * padIdentity k (padIdentity 1 (M.map eval)) * padIdentity k S0) *
            recRes.rightMat := by
        simp only [Matrix.mul_assoc]
      rw [hmul, padIdentity_mul, padIdentity_mul, hs_prod, hprod_ih]

/-- Under any ring homomorphism `ψ : FreeAlgebra R X →+* C` into a commutative ring `C`, both
Higman multipliers `leftMat` and `rightMat` have determinant `1`. -/
theorem det_map_higmanLinearize {m n : ℕ} {R X C : Type*} [CommRing R] [CommRing C]
    (ψ : FreeAlgebra R X →+* C) (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X)) :
    (((higmanLinearize M).leftMat).map ψ).det = 1 ∧
      (((higmanLinearize M).rightMat).map ψ).det = 1 := by
  rw [higmanLinearize_def]
  suffices hind : ∀ (k : ℕ) {m n : ℕ} (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X))
      (hk : matrixMulGates M = k),
      (((higmanAux k M hk).leftMat).map ψ).det = 1 ∧
        (((higmanAux k M hk).rightMat).map ψ).det = 1 from
    hind (matrixMulGates M) M rfl
  intro k
  induction k with
  | zero =>
    intro m n M hk
    unfold higmanAux
    dsimp only
    exact ⟨by rw [matrix_map_one, Matrix.det_one], by rw [matrix_map_one, Matrix.det_one]⟩
  | succ k ih =>
    intro m n M hk
    have hpos : 1 ≤ matrixMulGates M := by omega
    let cell := findMulCell M hpos
    let s := splitTopMul (M cell.1 cell.2.1) cell.2.2
    let M' := higmanStepMatrix M cell.1 cell.2.1 s.1 s.2.1 s.2.2
    have hk' : matrixMulGates M' = k := by
      have hmg := (splitTopMul_spec (P := fun _ ↦ True) trivial (M cell.1 cell.2.1) cell.2.2).2.1
      have hp := (higmanStepMatrix_props (P := fun _ ↦ True) trivial trivial hmg
        (fun i j ↦ allConsts_true (M i j))
        ⟨allConsts_true s.1, allConsts_true s.2.1, allConsts_true s.2.2⟩).1
      dsimp only [M', s] at hp ⊢
      omega
    let recRes := higmanAux k M' hk'
    obtain ⟨hdL_ih, hdR_ih⟩ := ih M' hk'
    obtain ⟨hs_dL, hs_dR⟩ := higmanStep_det cell.1 cell.2.1 s.2.1 s.2.2 ψ
    let em : Fin (m + 1 + k) ≃ Fin (m + (k + 1)) := finCongr (by omega)
    let en : Fin (n + 1 + k) ≃ Fin (n + (k + 1)) := finCongr (by omega)
    let L0 : Matrix (Fin (m + 1)) (Fin (m + 1)) (FreeAlgebra R X) :=
      1 + elemMat (Fin.castAdd 1 cell.1) (Fin.last m) s.2.1.eval
    let S0 : Matrix (Fin (n + 1)) (Fin (n + 1)) (FreeAlgebra R X) :=
      1 - elemMat (Fin.last n) (Fin.castAdd 1 cell.2.1) s.2.2.eval
    unfold higmanAux
    dsimp only
    constructor
    · have hsub : ((Matrix.reindex em em (recRes.leftMat * padIdentity k L0)).map ψ) =
          ((recRes.leftMat * padIdentity k L0).map ψ).submatrix em.symm em.symm := rfl
      rw [hsub, Matrix.det_submatrix_equiv_self, matrix_map_mul, Matrix.det_mul, hdL_ih, one_mul,
        padIdentity_det_map, hs_dL]
    · have hsub : ((Matrix.reindex en en (padIdentity k S0 * recRes.rightMat)).map ψ) =
          ((padIdentity k S0 * recRes.rightMat).map ψ).submatrix en.symm en.symm := rfl
      rw [hsub, Matrix.det_submatrix_equiv_self, matrix_map_mul, Matrix.det_mul,
        padIdentity_det_map, hs_dR, one_mul, hdR_ih]

/-- Division-ring corank preservation under `padIdentity k`: over any division ring `D`,
`(padIdentity k B).divRingRank = B.divRingRank + k`. -/
theorem divRingRank_padIdentity {m n : ℕ} {D : Type*} [DivisionRing D] (k : ℕ)
    (B : Matrix (Fin m) (Fin n) D) :
    (padIdentity k B).divRingRank = B.divRingRank + k := by
  induction k with
  | zero =>
    have heq : padIdentity 0 B = Matrix.reindex (finCongr (Nat.add_zero m).symm)
        (finCongr (Nat.add_zero n).symm) B := by
      ext i j; simp [padIdentity_def]
    rw [heq, Matrix.divRingRank_reindex, Nat.add_zero]
  | succ k ih =>
    let Pk := padIdentity k B
    have hstep : padIdentity (k + 1) B =
        Matrix.reindex (finCongr (Nat.add_assoc m k 1)) (finCongr (Nat.add_assoc n k 1))
          (padIdentity 1 Pk) := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
        Fin.val_cast, padIdentity_def, Matrix.of_apply, Pk]
      by_cases hi : i.1 < m + k <;> by_cases hj : j.1 < n + k
      · by_cases hi0 : i.1 < m <;> by_cases hj0 : j.1 < n <;> simp [hi, hj, hi0, hj0]
      · have hj0 : ¬ j.1 < n := by omega
        by_cases hi0 : i.1 < m
        · simp [hi, hj, hi0, hj0]
        · have hneq : i.1 - m ≠ j.1 - n := by omega
          simp [hi, hj, hi0, hj0, hneq]
      · have hi0 : ¬ i.1 < m := by omega
        by_cases hj0 : j.1 < n
        · simp [hi, hj, hi0, hj0]
        · have hneq : i.1 - m ≠ j.1 - n := by omega
          simp [hi, hj, hi0, hj0, hneq]
      · have hi0 : ¬ i.1 < m := by omega
        have hj0 : ¬ j.1 < n := by omega
        have heq1 : i.1 - (m + k) = 0 := by omega
        have heq2 : j.1 - (n + k) = 0 := by omega
        have heq3 : i.1 - m = j.1 - n := by omega
        simp [hi, hj, hi0, hj0, heq1, heq2, heq3]
    rw [hstep, Matrix.divRingRank_reindex]
    have hpiv_ne : padIdentity 1 Pk (Fin.last (m + k)) (Fin.last (n + k)) ≠ 0 := by
      simp [padIdentity_def]
    have hdefl : Matrix.pivotDeflate (padIdentity 1 Pk) (Fin.last (m + k)) (Fin.last (n + k)) =
        Matrix.of fun i j ↦ if hi : i.1 < m + k then
          if hj : j.1 < n + k then Pk ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0 := by
      ext i j
      rw [Matrix.pivotDeflate_def, Matrix.of_apply]
      by_cases hi : i.1 < m + k <;> by_cases hj : j.1 < n + k
      · simp [padIdentity_def, hi, hj]
      · have hj_eq : j = Fin.last (n + k) := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hj_eq; simp [padIdentity_def, hi]
      · have hi_eq : i = Fin.last (m + k) := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hi_eq; simp [padIdentity_def, hj]
      · have hi_eq : i = Fin.last (m + k) := Fin.ext (by simp only [Fin.val_last]; omega)
        have hj_eq : j = Fin.last (n + k) := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hi_eq; subst hj_eq; simp [padIdentity_def]
    have hdefl_rk : (Matrix.pivotDeflate (padIdentity 1 Pk) (Fin.last (m + k))
        (Fin.last (n + k))).divRingRank = Pk.divRingRank := by
      rw [hdefl]
      set Z := Matrix.of fun (i : Fin (m + k + 1)) (j : Fin (n + k + 1)) ↦
        if hi : i.1 < m + k then if hj : j.1 < n + k then Pk ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
      have hZ_sub : Z.submatrix (Fin.castAdd 1) (Fin.castAdd 1) = Pk := by
        ext i j; simp [Z, i.isLt, j.isLt]
      have hge : Pk.divRingRank ≤ Z.divRingRank :=
        hZ_sub ▸ Z.divRingRank_submatrix_le (Fin.castAdd 1) (Fin.castAdd 1)
      let L_in : Matrix (Fin (m + k + 1)) (Fin (m + k)) D :=
        Matrix.of fun i l ↦ if i.1 = l.1 then 1 else 0
      let R_out : Matrix (Fin (m + k)) (Fin (n + k + 1)) D :=
        Matrix.of fun l j ↦ if hj : j.1 < n + k then Pk l ⟨j.1, hj⟩ else 0
      have hZ_fac : Z = L_in * R_out := by
        ext i j; rw [Matrix.mul_apply]
        by_cases hi : i.1 < m + k
        · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
          · simp [Z, L_in, R_out, hi]
          · intro l _ hl; have hne : i.1 ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
            simp [L_in, hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hZ0 : Z i j = 0 := by simp [Z, hi]
          rw [hZ0]
          exact (Finset.sum_eq_zero fun l _ ↦ by
            have hne : i.1 ≠ l.1 := by omega
            simp [L_in, hne]).symm
      have hR_fac : R_out = Pk * Matrix.of (fun u (j : Fin (n + k + 1)) ↦
          if j.1 = u.1 then (1 : D) else 0) := by
        ext l j; rw [Matrix.mul_apply]
        by_cases hj : j.1 < n + k
        · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
          · simp [R_out, hj]
          · intro u _ hu; have hne : j.1 ≠ u.1 := fun h ↦ hu (Fin.ext h.symm); simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hR0 : R_out l j = 0 := by simp [R_out, hj]
          rw [hR0]
          exact (Finset.sum_eq_zero fun u _ ↦ by
            have hne : j.1 ≠ u.1 := by omega
            simp [hne]).symm
      have hle : Z.divRingRank ≤ Pk.divRingRank := by
        rw [hZ_fac, hR_fac]
        exact (Matrix.divRingRank_mul_le_right _ _).trans (Matrix.divRingRank_mul_le_left _ _)
      exact le_antisymm hle hge
    have hpiv := Matrix.divRingRank_pivotDeflate_add_one hpiv_ne
    rw [hdefl_rk, ih] at hpiv
    omega

/-- **Division-Ring Rank Preservation of Effective Higman's Trick**: under any ring homomorphism
`φ : FreeAlgebra R X →+* D` into a division ring `D`,
`(((higmanLinearize M).linearFormulaMat.map eval).map φ).divRingRank =
  ((M.map eval).map φ).divRingRank + matrixMulGates M`. -/
theorem divRingRank_higmanLinearize {m n : ℕ} {R X D : Type*} [CommRing R] [DivisionRing D]
    (φ : FreeAlgebra R X →+* D) (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula R X)) :
    (((higmanLinearize M).linearFormulaMat.map eval).map φ).divRingRank =
      ((M.map eval).map φ).divRingRank + matrixMulGates M := by
  obtain ⟨hL1, hL2, hR1, hR2, hprod, _, _, _⟩ :=
    higmanLinearize_spec (P := fun _ ↦ True) trivial trivial M (fun i j ↦ allConsts_true (M i j))
  set res := higmanLinearize M
  have huL : IsUnit (res.leftMat.map φ) := isUnit_iff_exists.mpr
    ⟨res.leftInv.map φ, by rw [← matrix_map_mul, hL1, matrix_map_one],
      by rw [← matrix_map_mul, hL2, matrix_map_one]⟩
  have huR : IsUnit (res.rightMat.map φ) := isUnit_iff_exists.mpr
    ⟨res.rightInv.map φ, by rw [← matrix_map_mul, hR1, matrix_map_one],
      by rw [← matrix_map_mul, hR2, matrix_map_one]⟩
  have hmap_prod : (res.linearFormulaMat.map eval).map φ =
      res.leftMat.map φ * (padIdentity (matrixMulGates M) ((M.map eval).map φ)) *
        res.rightMat.map φ := by
    have hpad_map : (padIdentity (matrixMulGates M) (M.map eval)).map φ =
        padIdentity (matrixMulGates M) ((M.map eval).map φ) := by
      ext i j; simp only [Matrix.map_apply, padIdentity_def, Matrix.of_apply]
      split_ifs <;> simp
    rw [← hprod, matrix_map_mul, matrix_map_mul, hpad_map]
  rw [hmap_prod, Matrix.divRingRank_eq_of_mul_isUnit huR _,
    Matrix.divRingRank_eq_of_isUnit_mul huL _, divRingRank_padIdentity]

/-- **Commutative Rank Preservation of Effective Higman's Trick**: over any field `F`,
`Matrix.commRank ((higmanLinearize M).linearFormulaMat.map evalMvPolynomial) =
  Matrix.commRank (M.map evalMvPolynomial) + matrixMulGates M`. -/
theorem commRank_higmanLinearize {m n : ℕ} {F X : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) (NoncommPolyFormula F X)) :
    Matrix.commRank ((higmanLinearize M).linearFormulaMat.map evalMvPolynomial) =
      Matrix.commRank (M.map evalMvPolynomial) + matrixMulGates M := by
  let ψ : FreeAlgebra F X →+* FractionRing (MvPolynomial X F) :=
    (algebraMap (MvPolynomial X F) (FractionRing (MvPolynomial X F))).comp
      (FreeAlgebra.lift F MvPolynomial.X).toRingHom
  have h1 : (((higmanLinearize M).linearFormulaMat.map evalMvPolynomial).map
      (algebraMap (MvPolynomial X F) (FractionRing (MvPolynomial X F)))) =
      (((higmanLinearize M).linearFormulaMat.map eval).map ψ) := by
    ext i j; simp [ψ, evalMvPolynomial_def]
  have h2 : ((M.map evalMvPolynomial).map
      (algebraMap (MvPolynomial X F) (FractionRing (MvPolynomial X F)))) =
      ((M.map eval).map ψ) := by
    ext i j; simp [ψ, evalMvPolynomial_def]
  rw [Matrix.commRank_def, Matrix.commRank_def, h1, h2,
    ← Matrix.divRingRank_eq_rank_of_field, ← Matrix.divRingRank_eq_rank_of_field]
  exact divRingRank_higmanLinearize ψ M

/-- **Valiant's Affine Determinantal Projection for Formulas**: for any arithmetic formula `φ` with
`k = φ.mulGates` multiplication gates (`k + 1 ≤ φ.size`), `valiantLinearize φ` constructs a
`(1 + k) × (1 + k)` matrix of affine linear (`totalDegree ≤ 1`) polynomials in `MvPolynomial X R`
whose determinant equals `φ.evalMvPolynomial`. -/
noncomputable def valiantLinearize {R X : Type*} [CommRing R] (φ : NoncommPolyFormula R X) :
    Matrix (Fin (1 + matrixMulGates (Matrix.of fun (_ _ : Fin 1) ↦ φ)))
      (Fin (1 + matrixMulGates (Matrix.of fun (_ _ : Fin 1) ↦ φ))) (MvPolynomial X R) :=
  ((higmanLinearize (Matrix.of fun (_ _ : Fin 1) ↦ φ)).linearFormulaMat.map eval).map
    (FreeAlgebra.lift R MvPolynomial.X).toRingHom

/-- Definitional expansion of `NoncommPolyFormula.valiantLinearize`. -/
theorem valiantLinearize_def {R X : Type*} [CommRing R] (φ : NoncommPolyFormula R X) :
    valiantLinearize φ =
      ((higmanLinearize (Matrix.of fun (_ _ : Fin 1) ↦ φ)).linearFormulaMat.map eval).map
        (FreeAlgebra.lift R MvPolynomial.X).toRingHom :=
  rfl

/-- Correctness and size bound of `valiantLinearize`: dimension `≤ φ.size`, affine linear entries,
and `(valiantLinearize φ).det = φ.evalMvPolynomial`. -/
theorem det_valiantLinearize {R X : Type*} [CommRing R] (φ : NoncommPolyFormula R X) :
    1 + matrixMulGates (Matrix.of fun (_ _ : Fin 1) ↦ φ) ≤ φ.size ∧
      (∀ i j, ((valiantLinearize φ) i j).totalDegree ≤ 1) ∧
      (valiantLinearize φ).det = φ.evalMvPolynomial := by
  let M1 : Matrix (Fin 1) (Fin 1) (NoncommPolyFormula R X) := Matrix.of fun _ _ ↦ φ
  have hsize : 1 + matrixMulGates M1 ≤ φ.size := by
    have hmg1 : matrixMulGates M1 = φ.mulGates := by simp [M1, matrixMulGates]
    have hlt := φ.mulGates_lt_size
    omega
  obtain ⟨_, _, _, _, hprod, hmg0, _, _⟩ :=
    higmanLinearize_spec (P := fun _ ↦ True) trivial trivial M1 (fun _ _ ↦ allConsts_true φ)
  let ψ : FreeAlgebra R X →+* MvPolynomial X R := (FreeAlgebra.lift R MvPolynomial.X).toRingHom
  obtain ⟨hdetL, hdetR⟩ := det_map_higmanLinearize ψ M1
  refine ⟨hsize, fun i j ↦ ?_, ?_⟩
  · rw [valiantLinearize_def, Matrix.map_apply, Matrix.map_apply]
    have hψ_lin : ∀ (g : NoncommPolyFormula R X), g.mulGates = 0 →
        (ψ g.eval).totalDegree ≤ 1 := fun g hg0 ↦ by
      induction g with
      | const c => simp [ψ, eval, MvPolynomial.totalDegree_C]
      | var x =>
        rcases subsingleton_or_nontrivial R with _ | _
        · have : Subsingleton (MvPolynomial X R) := inferInstance
          rw [Subsingleton.elim (ψ (var x).eval) 0, MvPolynomial.totalDegree_zero]
          omega
        · simp [ψ, eval, MvPolynomial.totalDegree_X]
      | neg h ih =>
        have hneg : ψ (neg h).eval = -ψ h.eval := by simp [ψ, eval]
        rw [hneg]
        have hsup : (-ψ h.eval).support = (ψ h.eval).support := by ext m; simp
        exact (MvPolynomial.totalDegree_le_of_support_subset hsup.le).trans (ih hg0)
      | add h1 h2 ih1 ih2 =>
        simp only [mulGates, Nat.add_eq_zero_iff] at hg0
        have hadd : ψ (add h1 h2).eval = ψ h1.eval + ψ h2.eval := by simp [ψ, eval]
        rw [hadd]
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le (ih1 hg0.1) (ih2 hg0.2))
      | mul _ _ _ _ => simp [mulGates] at hg0
    exact hψ_lin _ (hmg0 i j)
  · change (((higmanLinearize M1).linearFormulaMat.map eval).map ψ).det = φ.evalMvPolynomial
    rw [← hprod, matrix_map_mul, matrix_map_mul, Matrix.det_mul, Matrix.det_mul, hdetL, hdetR,
      one_mul, mul_one, padIdentity_det_map]
    simp [M1, evalMvPolynomial_def, ψ]

end NoncommPolyFormula
