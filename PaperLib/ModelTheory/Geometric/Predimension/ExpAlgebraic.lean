module

public import PaperLib.ModelTheory.Geometric.Predimension.OrderedExp
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Rat.Encodable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Bases

/-!
# Khovanskii Systems and Exponential Algebraicity in Exponential Fields

Develops Khovanskii systems and exponentially algebraic elements for characteristic-zero fields $F$
equipped with $E : \mathrm{AddChar}\,F\,F$ (Macintyre 1991; Wilkie 1996; Kirby 2010): formal
Khovanskii derivatives and Jacobians, block extensions, the intermediate field `E.expAlgSubfield`
and its exponential/logarithmic/algebraic closure, vanishing of exponential derivations, and
trivial-character degeneracy versus countability on $(\mathbb{R}, \exp)$.

## Main declarations

- `AddChar.expEvalTuple`, `AddChar.khovanskiiDerivPoly`, `AddChar.khovanskiiJacobian`,
  `AddChar.IsKhovanskiiSystem`, `AddChar.IsExpAlgebraic`, `AddChar.expAlgSubfield`.
- `AddChar.IsKhovanskiiSystem.snoc`, `AddChar.IsKhovanskiiSystem.addCases`,
  `AddChar.isExpAlgebraic_of_isAlgebraic_expAlgSubfield`, `AddChar.instIsAlgClosedExpAlgSubfield`.
- `AddChar.IsExpDerivation`, `AddChar.IsExpDerivation.map_eq_zero_of_isExpAlgebraic`,
  `AddChar.expAlgSubfield_oneAddChar`, `AddChar.countable_expAlgSubfield_realExpAddChar`.
-/

public section

open Matrix MvPolynomial
open scoped Topology

namespace AddChar

/-! ### 1. Exponential Evaluation Tuples and Formal Khovanskii Derivatives -/

section EvalTuple
variable {F : Type*} [AddMonoid F] [Monoid F]

/-- Evaluation tuple $(a, E(a))$ on $\mathrm{Fin}\,n \oplus \mathrm{Fin}\,n$. -/
def expEvalTuple (E : AddChar F F) {n : ℕ} (a : Fin n → F) : Fin n ⊕ Fin n → F :=
  Sum.elim a (fun j ↦ E (a j))

lemma expEvalTuple_def (E : AddChar F F) {n : ℕ} (a : Fin n → F) :
    E.expEvalTuple a = Sum.elim a (fun j ↦ E (a j)) := by rfl

@[simp, grind =] lemma expEvalTuple_inl (E : AddChar F F) {n : ℕ} (a : Fin n → F) (j : Fin n) :
    E.expEvalTuple a (Sum.inl j) = a j := by rfl

@[simp, grind =] lemma expEvalTuple_inr (E : AddChar F F) {n : ℕ} (a : Fin n → F) (j : Fin n) :
    E.expEvalTuple a (Sum.inr j) = E (a j) := by rfl
end EvalTuple

section KhovanskiiDerivPoly
/-- Formal Khovanskii derivative $\partial_{X_j} p + Y_j \partial_{Y_j} p$ in $\mathbb{Q}[X, Y]$. -/
noncomputable def khovanskiiDerivPoly {n : ℕ} (j : Fin n)
    (p : MvPolynomial (Fin n ⊕ Fin n) ℚ) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  MvPolynomial.pderiv (Sum.inl j) p +
    MvPolynomial.X (Sum.inr j) * MvPolynomial.pderiv (Sum.inr j) p

lemma khovanskiiDerivPoly_def {n : ℕ} (j : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) ℚ) :
    khovanskiiDerivPoly j p = MvPolynomial.pderiv (Sum.inl j) p +
      MvPolynomial.X (Sum.inr j) * MvPolynomial.pderiv (Sum.inr j) p := by rfl

@[simp, grind =] lemma khovanskiiDerivPoly_C {n : ℕ} (j : Fin n) (q : ℚ) :
    khovanskiiDerivPoly j (MvPolynomial.C q) = 0 := by simp [khovanskiiDerivPoly_def]

@[simp] lemma khovanskiiDerivPoly_zero {n : ℕ} (j : Fin n) : khovanskiiDerivPoly j 0 = 0 := by
  simp [khovanskiiDerivPoly_def]

@[simp] lemma khovanskiiDerivPoly_one {n : ℕ} (j : Fin n) : khovanskiiDerivPoly j 1 = 0 := by
  simp [khovanskiiDerivPoly_def]

@[simp, grind =] lemma khovanskiiDerivPoly_X_inl {n : ℕ} (j k : Fin n) :
    khovanskiiDerivPoly j (MvPolynomial.X (Sum.inl k)) = if k = j then 1 else 0 := by
  simp [khovanskiiDerivPoly_def, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]

@[simp, grind =] lemma khovanskiiDerivPoly_X_inr {n : ℕ} (j k : Fin n) :
    khovanskiiDerivPoly j (MvPolynomial.X (Sum.inr k)) =
      if k = j then MvPolynomial.X (Sum.inr j) else 0 := by
  simp only [khovanskiiDerivPoly_def, MvPolynomial.pderiv_X, Pi.single_apply, Sum.inr_ne_inl,
    ↓reduceIte, zero_add, Sum.inr.injEq]
  split_ifs with h <;> [subst h; skip] <;> simp

@[simp] lemma khovanskiiDerivPoly_add {n : ℕ} (j : Fin n) (p q : MvPolynomial (Fin n ⊕ Fin n) ℚ) :
    khovanskiiDerivPoly j (p + q) = khovanskiiDerivPoly j p + khovanskiiDerivPoly j q := by
  simp only [khovanskiiDerivPoly_def, map_add]; ring

@[simp] lemma khovanskiiDerivPoly_neg {n : ℕ} (j : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) ℚ) :
    khovanskiiDerivPoly j (-p) = -khovanskiiDerivPoly j p := by
  simp only [khovanskiiDerivPoly_def, map_neg]; ring

@[simp] lemma khovanskiiDerivPoly_sub {n : ℕ} (j : Fin n) (p q : MvPolynomial (Fin n ⊕ Fin n) ℚ) :
    khovanskiiDerivPoly j (p - q) = khovanskiiDerivPoly j p - khovanskiiDerivPoly j q := by
  simp only [khovanskiiDerivPoly_def, map_sub]; ring

/-- Leibniz product rule for `AddChar.khovanskiiDerivPoly`. -/
lemma khovanskiiDerivPoly_mul {n : ℕ} (j : Fin n) (p q : MvPolynomial (Fin n ⊕ Fin n) ℚ) :
    khovanskiiDerivPoly j (p * q) = p * khovanskiiDerivPoly j q + q * khovanskiiDerivPoly j p := by
  simp only [khovanskiiDerivPoly_def, Derivation.leibniz, smul_eq_mul]; ring

private lemma khovanskiiDerivPoly_sum {ι : Type*} {n : ℕ} (j : Fin n) (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℚ) :
    khovanskiiDerivPoly j (∑ i ∈ s, f i) = ∑ i ∈ s, khovanskiiDerivPoly j (f i) :=
  map_sum (AddMonoidHom.mk' (khovanskiiDerivPoly j) (khovanskiiDerivPoly_add j)) f s

private lemma khovanskiiDerivPoly_rename_eq {m n : ℕ} (ι : Fin m → Fin n)
    (hι : Function.Injective ι) (j : Fin m) (p : MvPolynomial (Fin m ⊕ Fin m) ℚ) :
    khovanskiiDerivPoly (ι j) (MvPolynomial.rename (Sum.map ι ι) p) =
      MvPolynomial.rename (Sum.map ι ι) (khovanskiiDerivPoly j p) := by
  induction p using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, khovanskiiDerivPoly_mul, khovanskiiDerivPoly_mul, map_add, map_mul, map_mul, hp]
    cases v <;> simp only [MvPolynomial.rename_X, Sum.map_inl, Sum.map_inr,
      khovanskiiDerivPoly_X_inl, khovanskiiDerivPoly_X_inr, hι.eq_iff] <;> split_ifs <;> simp

private lemma khovanskiiDerivPoly_rename_eq_zero {m n : ℕ} (ι : Fin m → Fin n) (j : Fin n)
    (hj : ∀ k : Fin m, ι k ≠ j) (p : MvPolynomial (Fin m ⊕ Fin m) ℚ) :
    khovanskiiDerivPoly j (MvPolynomial.rename (Sum.map ι ι) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, khovanskiiDerivPoly_mul, hp, mul_zero, add_zero]
    cases v with | inl k => simp [hj k] | inr k => simp [hj k]
end KhovanskiiDerivPoly

/-! ### 2. Khovanskii Systems, Block Extensions, and Simultaneous Realization -/

section KhovanskiiSystem
variable {F : Type*} [Field F] [CharZero F]

/-- The $n \times n$ Khovanskii exponential Jacobian matrix of $f$ at $(a, E(a))$. -/
noncomputable def khovanskiiJacobian (E : AddChar F F) {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ) (a : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ MvPolynomial.aeval (E.expEvalTuple a) (khovanskiiDerivPoly j (f i))

lemma khovanskiiJacobian_def (E : AddChar F F) {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ) (a : Fin n → F) : E.khovanskiiJacobian f a =
      Matrix.of fun i j ↦ MvPolynomial.aeval (E.expEvalTuple a) (khovanskiiDerivPoly j (f i)) := by
  rfl

@[simp, grind =] lemma khovanskiiJacobian_apply (E : AddChar F F) {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ) (a : Fin n → F) (i j : Fin n) :
    E.khovanskiiJacobian f a i j =
      MvPolynomial.aeval (E.expEvalTuple a) (khovanskiiDerivPoly j (f i)) := by rfl

/-- Nonsingular Khovanskii system: $f_i(a, E(a)) = 0$ for all $i$ and $\det J_E(f, a) \neq 0$. -/
def IsKhovanskiiSystem (E : AddChar F F) {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ) (a : Fin n → F) : Prop :=
  (∀ i : Fin n, MvPolynomial.aeval (E.expEvalTuple a) (f i) = 0) ∧
    (E.khovanskiiJacobian f a).det ≠ 0

lemma isKhovanskiiSystem_def (E : AddChar F F) {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ) (a : Fin n → F) : E.IsKhovanskiiSystem f a =
      ((∀ i, MvPolynomial.aeval (E.expEvalTuple a) (f i) = 0) ∧
        (E.khovanskiiJacobian f a).det ≠ 0) := by rfl

@[simp, grind =] lemma isKhovanskiiSystem_iff {E : AddChar F F} {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ} {a : Fin n → F} : E.IsKhovanskiiSystem f a ↔
      (∀ i, MvPolynomial.aeval (E.expEvalTuple a) (f i) = 0) ∧
        (E.khovanskiiJacobian f a).det ≠ 0 := by rfl

/-- Exponential algebraicity of $x \in F$ as a coordinate of a nonsingular Khovanskii system. -/
def IsExpAlgebraic (E : AddChar F F) (x : F) : Prop :=
  ∃ (n : ℕ) (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ) (a : Fin n → F) (i : Fin n),
    E.IsKhovanskiiSystem f a ∧ a i = x

lemma isExpAlgebraic_def (E : AddChar F F) (x : F) : E.IsExpAlgebraic x =
    ∃ (n : ℕ) (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ) (a : Fin n → F) (i : Fin n),
      E.IsKhovanskiiSystem f a ∧ a i = x := by rfl

@[simp, grind =] lemma isExpAlgebraic_iff {E : AddChar F F} {x : F} : E.IsExpAlgebraic x ↔
    ∃ (n : ℕ) (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ) (a : Fin n → F) (i : Fin n),
      E.IsKhovanskiiSystem f a ∧ a i = x := by rfl

private lemma aeval_expEvalTuple_rename (E : AddChar F F) {m n : ℕ} (ι : Fin m → Fin n)
    (a : Fin m → F) (b : Fin n → F) (hab : ∀ k : Fin m, b (ι k) = a k)
    (p : MvPolynomial (Fin m ⊕ Fin m) ℚ) :
    MvPolynomial.aeval (E.expEvalTuple b) (MvPolynomial.rename (Sum.map ι ι) p) =
      MvPolynomial.aeval (E.expEvalTuple a) p := by
  rw [MvPolynomial.aeval_rename]; congr 1; ext (k | k) <;> simp [hab k]

/-- The empty $0 \times 0$ system is vacuously a Khovanskii system with unit determinant $1$. -/
theorem isKhovanskiiSystem_fin_zero (E : AddChar F F) :
    E.IsKhovanskiiSystem Fin.elim0 Fin.elim0 := ⟨fun i ↦ i.elim0, by simp⟩

/-- Single-polynomial criterion for `AddChar.IsExpAlgebraic` on $\mathbb{Q}[X_0, Y_0]$. -/
theorem IsExpAlgebraic.of_single {E : AddChar F F} {x : F} (p : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ)
    (hp0 : MvPolynomial.aeval (E.expEvalTuple ![x]) p = 0)
    (hpd : MvPolynomial.aeval (E.expEvalTuple ![x]) (khovanskiiDerivPoly 0 p) ≠ 0) :
    E.IsExpAlgebraic x :=
  ⟨1, fun _ ↦ p, ![x], 0, ⟨fun _ ↦ hp0, by simpa [Matrix.det_fin_one] using hpd⟩, rfl⟩

/-- Block-triangular one-variable extension of a Khovanskii system at `Fin.snoc a x`. -/
theorem IsKhovanskiiSystem.snoc {E : AddChar F F} {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ} {a : Fin n → F} (hf : E.IsKhovanskiiSystem f a)
    (g : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℚ) (x : F)
    (hg0 : MvPolynomial.aeval (E.expEvalTuple (Fin.snoc a x)) g = 0)
    (hgd : MvPolynomial.aeval (E.expEvalTuple (Fin.snoc a x))
      (khovanskiiDerivPoly (Fin.last n) g) ≠ 0) :
    E.IsKhovanskiiSystem
      (Fin.snoc (fun i ↦ MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc) (f i)) g)
      (Fin.snoc a x) := by
  let f' i := MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc) (f i)
  refine ⟨fun i ↦ i.lastCases (by simpa using hg0) fun k ↦ by
    rw [Fin.snoc_castSucc, aeval_expEvalTuple_rename E Fin.castSucc a (Fin.snoc a x)
      (fun r ↦ by simp)]; exact hf.1 k, ?_⟩
  let M := E.khovanskiiJacobian (Fin.snoc f' g) (Fin.snoc a x)
  change M.det ≠ 0; rw [Matrix.det_succ_column M (Fin.last n), Fin.sum_univ_castSucc]
  have hsum0 : ∑ i : Fin n, (-1 : F) ^ (i.castSucc.val + (Fin.last n).val) *
      M i.castSucc (Fin.last n) *
      (M.submatrix i.castSucc.succAbove (Fin.last n).succAbove).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      simp [M, f', khovanskiiDerivPoly_rename_eq_zero Fin.castSucc (Fin.last n)
        Fin.castSucc_ne_last]
  have hsub : M.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
      E.khovanskiiJacobian f a := Matrix.ext fun i j ↦ by
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, M, f', khovanskiiJacobian_apply,
      Fin.snoc_castSucc, khovanskiiDerivPoly_rename_eq Fin.castSucc (Fin.castSucc_injective n),
      aeval_expEvalTuple_rename E Fin.castSucc a (Fin.snoc a x) (fun r ↦ by simp)]
  rw [hsum0, zero_add, show (-1 : F) ^ ((Fin.last n).val + (Fin.last n).val) = 1 by
    simp [← two_mul], one_mul, hsub]
  exact mul_ne_zero (by simpa [M] using hgd) hf.2

private lemma IsKhovanskiiSystem.isExpAlgebraic_snoc {E : AddChar F F} {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ} {a : Fin n → F} (hf : E.IsKhovanskiiSystem f a)
    (g : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℚ) (x : F)
    (hg0 : MvPolynomial.aeval (E.expEvalTuple (Fin.snoc a x)) g = 0)
    (hgd : MvPolynomial.aeval (E.expEvalTuple (Fin.snoc a x))
      (khovanskiiDerivPoly (Fin.last n) g) ≠ 0) : E.IsExpAlgebraic x :=
  ⟨n + 1, _, _, Fin.last n, hf.snoc g x hg0 hgd, by simp⟩

private lemma fin_castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  have := i.isLt; omega

/-- Block-diagonal composition of independent Khovanskii systems of sizes $m$ and $n$. -/
theorem IsKhovanskiiSystem.addCases {E : AddChar F F} {m n : ℕ}
    {f : Fin m → MvPolynomial (Fin m ⊕ Fin m) ℚ} {a : Fin m → F}
    {g : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ} {b : Fin n → F}
    (hf : E.IsKhovanskiiSystem f a) (hg : E.IsKhovanskiiSystem g b) :
    E.IsKhovanskiiSystem
      (Fin.addCases
        (fun i ↦ MvPolynomial.rename (Sum.map (Fin.castAdd n) (Fin.castAdd n)) (f i))
        (fun j ↦ MvPolynomial.rename (Sum.map (Fin.natAdd m) (Fin.natAdd m)) (g j)))
      (Fin.addCases a b) := by
  let fg : Fin (m + n) → MvPolynomial (Fin (m + n) ⊕ Fin (m + n)) ℚ := Fin.addCases
    (fun i ↦ MvPolynomial.rename (Sum.map (Fin.castAdd n) (Fin.castAdd n)) (f i))
    (fun j ↦ MvPolynomial.rename (Sum.map (Fin.natAdd m) (Fin.natAdd m)) (g j))
  let ab : Fin (m + n) → F := Fin.addCases a b
  have hfgL : ∀ i, fg (Fin.castAdd n i) = _ := Fin.addCases_left
  have hfgR : ∀ j, fg (Fin.natAdd m j) = _ := Fin.addCases_right
  change E.IsKhovanskiiSystem fg ab; refine ⟨fun k ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [hfgL, aeval_expEvalTuple_rename E (Fin.castAdd n) a ab Fin.addCases_left]; exact hf.1 i
    · rw [hfgR, aeval_expEvalTuple_rename E (Fin.natAdd m) b ab Fin.addCases_right]; exact hg.1 j
  · let M := E.khovanskiiJacobian fg ab
    change M.det ≠ 0; rw [← Matrix.det_reindex_self finSumFinEquiv.symm M]
    have hblocks : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M =
        Matrix.fromBlocks (E.khovanskiiJacobian f a) 0 0 (E.khovanskiiJacobian g b) := by
      ext (i | i) (j | j)
      · simp [Matrix.reindex_apply, M, hfgL,
          khovanskiiDerivPoly_rename_eq (Fin.castAdd n) (Fin.castAdd_injective m n),
          aeval_expEvalTuple_rename E (Fin.castAdd n) a ab Fin.addCases_left]
      · simp [Matrix.reindex_apply, M, hfgL, khovanskiiDerivPoly_rename_eq_zero (Fin.castAdd n)
          (Fin.natAdd m j) fun k ↦ fin_castAdd_ne_natAdd k j]
      · simp [Matrix.reindex_apply, M, hfgR, khovanskiiDerivPoly_rename_eq_zero (Fin.natAdd m)
          (Fin.castAdd n j) fun k ↦ (fin_castAdd_ne_natAdd j k).symm]
      · simp [Matrix.reindex_apply, M, hfgR,
          khovanskiiDerivPoly_rename_eq (Fin.natAdd m) (Fin.natAdd_injective n m),
          aeval_expEvalTuple_rename E (Fin.natAdd m) b ab Fin.addCases_right]
    rw [hblocks, Matrix.det_fromBlocks_zero₁₂]; exact mul_ne_zero hf.2 hg.2

/-- Simultaneous realization of any finite tuple of exponentially algebraic elements. -/
theorem IsExpAlgebraic.exists_common_khovanskiiSystem {E : AddChar F F} {k : ℕ}
    {c : Fin k → F} (hc : ∀ r : Fin k, E.IsExpAlgebraic (c r)) :
    ∃ (n : ℕ) (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ) (a : Fin n → F)
      (idx : Fin k → Fin n), E.IsKhovanskiiSystem f a ∧ ∀ r : Fin k, a (idx r) = c r := by
  induction k with
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, E.isKhovanskiiSystem_fin_zero, fun r ↦ r.elim0⟩
  | succ k ih =>
    obtain ⟨m, f, a, idx, hf, ha⟩ := ih (fun r ↦ hc r.castSucc)
    obtain ⟨n, g, b, j₀, hg, hb⟩ := hc (Fin.last k)
    exact ⟨m + n, _, _, Fin.snoc (fun r ↦ Fin.castAdd n (idx r)) (Fin.natAdd m j₀),
      hf.addCases hg, fun r ↦ r.lastCases (by simp [hb]) (fun s ↦ by simp [ha s])⟩

/-! ### 3. Exponentially Algebraic Subfield and Closure Properties -/
/-- Every rational scalar in $F$ is exponentially algebraic via $X_0 - q = 0$. -/
theorem isExpAlgebraic_ratCast (E : AddChar F F) (q : ℚ) : E.IsExpAlgebraic (q : F) :=
  IsExpAlgebraic.of_single (MvPolynomial.X (Sum.inl 0) - MvPolynomial.C q)
    (by simp [eq_ratCast]) (by simp)

/-- Zero is exponentially algebraic. -/
theorem isExpAlgebraic_zero (E : AddChar F F) : E.IsExpAlgebraic (0 : F) := by
  simpa using E.isExpAlgebraic_ratCast 0

/-- One is exponentially algebraic. -/
theorem isExpAlgebraic_one (E : AddChar F F) : E.IsExpAlgebraic (1 : F) := by
  simpa using E.isExpAlgebraic_ratCast 1

/-- Addition preserves exponential algebraicity. -/
theorem IsExpAlgebraic.add {E : AddChar F F} {x y : F}
    (hx : E.IsExpAlgebraic x) (hy : E.IsExpAlgebraic y) : E.IsExpAlgebraic (x + y) := by
  obtain ⟨n, f, a, idx, hf, hidx⟩ := IsExpAlgebraic.exists_common_khovanskiiSystem (c := ![x, y])
    (fun r ↦ by fin_cases r <;> assumption)
  have h0 : a (idx 0) = x := hidx 0; have h1 : a (idx 1) = y := hidx 1
  refine hf.isExpAlgebraic_snoc (MvPolynomial.X (Sum.inl (Fin.last n)) -
    MvPolynomial.X (Sum.inl (idx 0).castSucc) - MvPolynomial.X (Sum.inl (idx 1).castSucc))
    (x + y) ?_ (by simp [Fin.castSucc_ne_last])
  simp only [map_sub, MvPolynomial.aeval_X, expEvalTuple_inl, Fin.snoc_last, Fin.snoc_castSucc,
    h0, h1]; ring

/-- Multiplication preserves exponential algebraicity. -/
theorem IsExpAlgebraic.mul {E : AddChar F F} {x y : F}
    (hx : E.IsExpAlgebraic x) (hy : E.IsExpAlgebraic y) : E.IsExpAlgebraic (x * y) := by
  obtain ⟨n, f, a, idx, hf, hidx⟩ := IsExpAlgebraic.exists_common_khovanskiiSystem (c := ![x, y])
    (fun r ↦ by fin_cases r <;> assumption)
  have h0 : a (idx 0) = x := hidx 0; have h1 : a (idx 1) = y := hidx 1
  exact hf.isExpAlgebraic_snoc (MvPolynomial.X (Sum.inl (Fin.last n)) -
    MvPolynomial.X (Sum.inl (idx 0).castSucc) * MvPolynomial.X (Sum.inl (idx 1).castSucc))
    (x * y) (by simp [h0, h1]) (by simp [khovanskiiDerivPoly_mul, Fin.castSucc_ne_last])

/-- Multiplicative inversion preserves exponential algebraicity. -/
theorem IsExpAlgebraic.inv {E : AddChar F F} {x : F} (hx : E.IsExpAlgebraic x) :
    E.IsExpAlgebraic x⁻¹ := by
  by_cases hx0 : x = 0
  · subst hx0; simpa using E.isExpAlgebraic_zero
  · obtain ⟨n, f, a, i, hf, rfl⟩ := hx
    exact hf.isExpAlgebraic_snoc
      (MvPolynomial.X (Sum.inl i.castSucc) * MvPolynomial.X (Sum.inl (Fin.last n)) - 1) (a i)⁻¹
      (by simp [mul_inv_cancel₀ hx0])
      (by simpa [khovanskiiDerivPoly_mul, Fin.castSucc_ne_last] using hx0)

/-- The intermediate field over $\mathbb{Q}$ of exponentially algebraic elements in $(F, E)$. -/
def expAlgSubfield (E : AddChar F F) : IntermediateField ℚ F :=
  { carrier := {x : F | E.IsExpAlgebraic x}, add_mem' := fun hx hy ↦ hx.add hy,
    zero_mem' := E.isExpAlgebraic_zero, mul_mem' := fun hx hy ↦ hx.mul hy,
    one_mem' := E.isExpAlgebraic_one, inv_mem' := fun _ hx ↦ hx.inv,
    algebraMap_mem' := fun q ↦ by simpa [eq_ratCast] using E.isExpAlgebraic_ratCast q }

/-- Membership in `AddChar.expAlgSubfield` is `AddChar.IsExpAlgebraic`. -/
@[simp, grind =] lemma mem_expAlgSubfield_iff {E : AddChar F F} {x : F} :
    x ∈ E.expAlgSubfield ↔ E.IsExpAlgebraic x := by rfl

/-- Negation preserves exponential algebraicity. -/
theorem IsExpAlgebraic.neg {E : AddChar F F} {x : F} (hx : E.IsExpAlgebraic x) :
    E.IsExpAlgebraic (-x) := E.expAlgSubfield.neg_mem hx

/-- Subtraction preserves exponential algebraicity. -/
theorem IsExpAlgebraic.sub {E : AddChar F F} {x y : F} (hx : E.IsExpAlgebraic x)
    (hy : E.IsExpAlgebraic y) : E.IsExpAlgebraic (x - y) := E.expAlgSubfield.sub_mem hx hy

/-- Division preserves exponential algebraicity. -/
theorem IsExpAlgebraic.div {E : AddChar F F} {x y : F} (hx : E.IsExpAlgebraic x)
    (hy : E.IsExpAlgebraic y) : E.IsExpAlgebraic (x / y) := E.expAlgSubfield.div_mem hx hy

/-- Exponential closure: if $x$ is exponentially algebraic, then so is $E(x)$. -/
theorem IsExpAlgebraic.apply {E : AddChar F F} {x : F} (hx : E.IsExpAlgebraic x) :
    E.IsExpAlgebraic (E x) := by
  obtain ⟨n, f, a, i, hf, rfl⟩ := hx; exact hf.isExpAlgebraic_snoc
    (MvPolynomial.X (Sum.inl (Fin.last n)) - MvPolynomial.X (Sum.inr i.castSucc)) (E (a i))
    (by simp) (by simp [Fin.castSucc_ne_last])

/-- Logarithmic closure: if $E(y)$ is exponentially algebraic, then so is $y$. -/
theorem isExpAlgebraic_of_apply {E : AddChar F F} {y : F} (hy : E.IsExpAlgebraic (E y)) :
    E.IsExpAlgebraic y := by
  obtain ⟨n, f, a, i, hf, hai⟩ := hy; exact hf.isExpAlgebraic_snoc
    (MvPolynomial.X (Sum.inr (Fin.last n)) - MvPolynomial.X (Sum.inl i.castSucc)) y
    (by simp [hai]) (by simpa [Fin.castSucc_ne_last] using E.apply_ne_zero y)

private lemma khovanskiiDerivPoly_pow_X_inl {n : ℕ} (j : Fin n) (m : ℕ) :
    khovanskiiDerivPoly j (MvPolynomial.X (Sum.inl j) ^ m) =
      (m : MvPolynomial (Fin n ⊕ Fin n) ℚ) * MvPolynomial.X (Sum.inl j) ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, khovanskiiDerivPoly_mul, ih]
    simp only [khovanskiiDerivPoly_X_inl, ↓reduceIte, mul_one]
    cases m with
    | zero => simp
    | succ r => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- Relative algebraic closure: elements algebraic over `E.expAlgSubfield` lie in it. -/
theorem isExpAlgebraic_of_isAlgebraic_expAlgSubfield {E : AddChar F F} {x : F}
    (hx : IsAlgebraic E.expAlgSubfield x) : E.IsExpAlgebraic x := by
  let P : Polynomial E.expAlgSubfield := minpoly E.expAlgSubfield x
  have hP0 : Polynomial.aeval x P = 0 := minpoly.aeval E.expAlgSubfield x
  have hPderiv : Polynomial.aeval x (Polynomial.derivative P) ≠ 0 :=
    (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero hP0
  let d := P.natDegree + 1
  obtain ⟨n, f, a, idx, hf, hidx⟩ := IsExpAlgebraic.exists_common_khovanskiiSystem (E := E)
    (k := d) (c := fun k ↦ (P.coeff k.val : F)) (fun k ↦ (P.coeff k.val).property)
  let g : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℚ := ∑ k : Fin d,
    MvPolynomial.X (Sum.inl (idx k).castSucc) * MvPolynomial.X (Sum.inl (Fin.last n)) ^ k.val
  refine hf.isExpAlgebraic_snoc g x ?_ ?_
  · rw [← hP0, Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    simp only [g, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, expEvalTuple_inl,
      Fin.snoc_castSucc, Fin.snoc_last, hidx, IntermediateField.algebraMap_apply, Algebra.smul_def]
    rfl
  · have hder_eq : MvPolynomial.aeval (E.expEvalTuple (Fin.snoc a x))
        (khovanskiiDerivPoly (Fin.last n) g) = Polynomial.aeval x (Polynomial.derivative P) := by
      rw [khovanskiiDerivPoly_sum, Polynomial.as_sum_range_C_mul_X_pow P, map_sum, map_sum,
        map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [khovanskiiDerivPoly_mul, khovanskiiDerivPoly_X_inl, Fin.castSucc_ne_last (idx k),
        ↓reduceIte, mul_zero, add_zero, khovanskiiDerivPoly_pow_X_inl, Polynomial.derivative_C_mul]
      cases hkv : k.val with
      | zero => simp
      | succ m => simp [Fin.snoc_castSucc, Fin.snoc_last, hidx k, hkv]
    exact hder_eq ▸ hPderiv

/-- Every element of $F$ algebraic over $\mathbb{Q}$ is exponentially algebraic. -/
theorem isExpAlgebraic_of_isAlgebraic_rat (E : AddChar F F) {x : F}
    (hx : IsAlgebraic ℚ x) : E.IsExpAlgebraic x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  exact isExpAlgebraic_of_isAlgebraic_expAlgSubfield
    ⟨p.map (algebraMap ℚ E.expAlgSubfield), Polynomial.map_ne_zero hp0,
      by simpa [Polynomial.aeval_map_algebraMap] using hpx⟩

/-- When $F$ is algebraically closed, `E.expAlgSubfield` is algebraically closed. -/
instance instIsAlgClosedExpAlgSubfield [IsAlgClosed F] (E : AddChar F F) :
    IsAlgClosed E.expAlgSubfield := by
  refine IsAlgClosed.of_exists_root E.expAlgSubfield fun p hp_monic hp_irr ↦ ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero F p hp_irr.degree_pos.ne'
  refine ⟨⟨x, isExpAlgebraic_of_isAlgebraic_expAlgSubfield ⟨p, hp_monic.ne_zero, hx⟩⟩,
    (algebraMap E.expAlgSubfield F).injective ?_⟩
  rw [map_zero, ← Polynomial.eval_map_apply, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
  exact hx
end KhovanskiiSystem

/-! ### 4. Exponential Derivations and Kirby's Vanishing Theorem -/

section ExpDerivationDef
variable {F : Type*} [Ring F]
/-- An additive map $D : F \to_+ F$ satisfying the Leibniz rule and $D(E(x)) = E(x) D(x)$. -/
def IsExpDerivation (E : AddChar F F) (D : F →+ F) : Prop :=
  (∀ x y : F, D (x * y) = x * D y + y * D x) ∧ ∀ x : F, D (E x) = E x * D x

lemma isExpDerivation_def (E : AddChar F F) (D : F →+ F) : E.IsExpDerivation D =
    ((∀ x y : F, D (x * y) = x * D y + y * D x) ∧ ∀ x : F, D (E x) = E x * D x) := by rfl

@[simp] lemma isExpDerivation_iff {E : AddChar F F} {D : F →+ F} : E.IsExpDerivation D ↔
    (∀ x y : F, D (x * y) = x * D y + y * D x) ∧ ∀ x : F, D (E x) = E x * D x := by rfl

/-- The zero additive endomorphism is an exponential derivation for every additive character. -/
theorem isExpDerivation_zero (E : AddChar F F) : E.IsExpDerivation 0 := by simp

private lemma isExpDerivation_map_one {E : AddChar F F} {D : F →+ F}
    (hD : E.IsExpDerivation D) : D 1 = 0 := by
  have h1 := hD.1 1 1; simp only [mul_one, one_mul] at h1; exact left_eq_add.mp h1
end ExpDerivationDef

section ExpDerivationVanishing
variable {F : Type*} [Field F] [CharZero F]

private lemma isExpDerivation_map_ratCast {E : AddChar F F} {D : F →+ F}
    (hD : E.IsExpDerivation D) (q : ℚ) : D (q : F) = 0 := by
  have hz : ∀ z : ℤ, D (z : F) = 0 := fun z ↦ by
    rw [← zsmul_one z, map_zsmul, isExpDerivation_map_one hD, smul_zero]
  have hd : (q.den : F) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hdn : D (q.den : F) = 0 := by exact_mod_cast hz q.den
  have hnum : D ((q : F) * (q.den : F)) = 0 := by
    rw [show (q : F) * (q.den : F) = (q.num : F) by exact_mod_cast Rat.mul_den_eq_num q, hz q.num]
  rw [hD.1, hdn, mul_zero, zero_add] at hnum; exact (mul_eq_zero.mp hnum).resolve_left hd

private lemma isExpDerivation_map_aeval_X {E : AddChar F F} {D : F →+ F}
    (hD : E.IsExpDerivation D) {n : ℕ} (a : Fin n → F) (v : Fin n ⊕ Fin n) :
    D (MvPolynomial.aeval (E.expEvalTuple a) (MvPolynomial.X (R := ℚ) v)) = ∑ j : Fin n,
      MvPolynomial.aeval (E.expEvalTuple a) (khovanskiiDerivPoly j (MvPolynomial.X v)) * D (a j) :=
  match v with
  | .inl k => by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun j _ h ↦ by simp [h.symm]]; simp
  | .inr k => by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun j _ h ↦ by simp [h.symm]]
    simp [hD.2 (a k)]

/-- Chain rule for exponential derivations along polynomials evaluated at $(a, E(a))$. -/
theorem IsExpDerivation.map_aeval_expEvalTuple {E : AddChar F F} {D : F →+ F}
    (hD : E.IsExpDerivation D) {n : ℕ} (a : Fin n → F) (p : MvPolynomial (Fin n ⊕ Fin n) ℚ) :
    D (MvPolynomial.aeval (E.expEvalTuple a) p) =
      ∑ j : Fin n, MvPolynomial.aeval (E.expEvalTuple a) (khovanskiiDerivPoly j p) * D (a j) := by
  induction p using MvPolynomial.induction_on with
  | C q => simpa [MvPolynomial.aeval_C, eq_ratCast] using isExpDerivation_map_ratCast hD q
  | add p q hp hq =>
    simp only [map_add, hp, hq, khovanskiiDerivPoly_add, add_mul, Finset.sum_add_distrib]
  | mul_X p v hp =>
    rw [map_mul, hD.1, hp, isExpDerivation_map_aeval_X hD a v, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [khovanskiiDerivPoly_mul, map_add, map_mul]; ring

private lemma mulVec_eq_zero_of_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hdet : M.det ≠ 0) {v : Fin n → K} (hv : M *ᵥ v = 0) :
    v = 0 := by
  have hadj : (M.adjugate * M) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  exact (smul_eq_zero.mp hadj).resolve_left hdet

/-- Exponential derivations vanish on all coordinates of any nonsingular Khovanskii system. -/
theorem IsExpDerivation.map_eq_zero_of_isKhovanskiiSystem {E : AddChar F F} {D : F →+ F}
    (hD : E.IsExpDerivation D) {n : ℕ} {f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ}
    {a : Fin n → F} (hf : E.IsKhovanskiiSystem f a) (j : Fin n) : D (a j) = 0 := by
  have hvec : E.khovanskiiJacobian f a *ᵥ (fun k ↦ D (a k)) = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, khovanskiiJacobian_apply, Pi.zero_apply]
    rw [← hD.map_aeval_expEvalTuple a (f i), hf.1 i, map_zero]
  exact congrFun (mulVec_eq_zero_of_det_ne_zero hf.2 hvec) j

/-- Every exponential derivation vanishes on every exponentially algebraic element. -/
theorem IsExpDerivation.map_eq_zero_of_isExpAlgebraic {E : AddChar F F} {D : F →+ F}
    (hD : E.IsExpDerivation D) {x : F} (hx : E.IsExpAlgebraic x) : D x = 0 := by
  obtain ⟨n, f, a, i, hf, rfl⟩ := hx; exact hD.map_eq_zero_of_isKhovanskiiSystem hf i
end ExpDerivationVanishing

/-! ### 5. Trivial-Character Degeneracy Versus Countability on `(ℝ, exp)` -/

section OneAddChar
/-- Every $x \in F$ is exponentially algebraic for $(1 : \mathrm{AddChar}\,F\,F)$ via $Y_0 - 1$. -/
theorem isExpAlgebraic_oneAddChar (F : Type*) [Field F] [CharZero F] (x : F) :
    (1 : AddChar F F).IsExpAlgebraic x :=
  IsExpAlgebraic.of_single (MvPolynomial.X (Sum.inr 0) - 1) (by simp) (by simp)

/-- For $1 : \mathrm{AddChar}\,F\,F$, the exponentially algebraic subfield is $\top$. -/
@[simp] theorem expAlgSubfield_oneAddChar (F : Type*) [Field F] [CharZero F] :
    (1 : AddChar F F).expAlgSubfield = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ isExpAlgebraic_oneAddChar F x

/-- The only exponential derivation for $1 : \mathrm{AddChar}\,F\,F$ is $0$. -/
theorem isExpDerivation_oneAddChar_iff {F : Type*} [Field F] [CharZero F] {D : F →+ F} :
    (1 : AddChar F F).IsExpDerivation D ↔ D = 0 :=
  ⟨fun hD ↦ AddMonoidHom.ext fun x ↦
    hD.map_eq_zero_of_isExpAlgebraic (isExpAlgebraic_oneAddChar F x),
    fun h0 ↦ h0 ▸ isExpDerivation_zero _⟩
end OneAddChar

section RealExpCountable
private noncomputable def realDerivCLM {n : ℕ} (a : Fin n → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin n) ℚ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin n, MvPolynomial.aeval (realExpAddChar.expEvalTuple a) (khovanskiiDerivPoly j p) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j

private lemma hasFDerivAt_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    {f' g' : (Fin n → ℝ) →L[ℝ] ℝ} {a : Fin n → ℝ} (hf : HasFDerivAt f f' a)
    (hfg : ∀ x, g x = f x) (hfg' : ∀ u, f' u = g' u) : HasFDerivAt g g' a :=
  (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)).congr_fderiv
    (ContinuousLinearMap.ext hfg')

private lemma hasFDerivAt_aeval_X_realExpAddChar {n : ℕ} (a : Fin n → ℝ) (v : Fin n ⊕ Fin n) :
    HasFDerivAt (fun x : Fin n → ℝ ↦
      MvPolynomial.aeval (realExpAddChar.expEvalTuple x) (MvPolynomial.X (R := ℚ) v))
      (realDerivCLM a (MvPolynomial.X v)) a := by
  cases v with
  | inl k =>
    refine hasFDerivAt_congr ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
      k).hasFDerivAt (x := a)) (fun x ↦ by simp) fun u ↦ ?_
    rw [realDerivCLM, sum_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
      fun j _ h ↦ by simp [h.symm]]; simp
  | inr k =>
    refine hasFDerivAt_congr ((Real.hasDerivAt_exp (a k)).comp_hasFDerivAt a
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt (x := a)))
      (fun x ↦ by simp) fun u ↦ ?_
    rw [realDerivCLM, sum_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
      fun j _ h ↦ by simp [h.symm]]; simp

private lemma hasFDerivAt_aeval_realExpAddChar {n : ℕ} (a : Fin n → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin n) ℚ) :
    HasFDerivAt (fun x : Fin n → ℝ ↦ MvPolynomial.aeval (realExpAddChar.expEvalTuple x) p)
      (realDerivCLM a p) a := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    exact hasFDerivAt_congr (hasFDerivAt_const (q : ℝ) a) (fun _ ↦ by simp [eq_ratCast])
      fun u ↦ by rw [realDerivCLM, sum_apply]; simp
  | add p q hp hq =>
    exact hasFDerivAt_congr (hp.add hq) (fun x ↦ by simp) fun u ↦ by
      simp [realDerivCLM, sum_apply, khovanskiiDerivPoly_add, add_mul, Finset.sum_add_distrib]
  | mul_X p v hp =>
    refine hasFDerivAt_congr (hp.mul (hasFDerivAt_aeval_X_realExpAddChar a v)) (fun x ↦ by simp)
      fun u ↦ ?_
    simp only [realDerivCLM, add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, khovanskiiDerivPoly_mul, map_add,
      map_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma countable_khovanskiiSolutions {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ) :
    {a : Fin n → ℝ | realExpAddChar.IsKhovanskiiSystem f a}.Countable := by
  let S := {a : Fin n → ℝ | realExpAddChar.IsKhovanskiiSystem f a}
  let B := TopologicalSpace.countableBasis (Fin n → ℝ)
  have hB := TopologicalSpace.isBasis_countableBasis (α := Fin n → ℝ)
  let evalMap : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x i ↦ MvPolynomial.aeval (realExpAddChar.expEvalTuple x) (f i)
  have hex : ∀ a : S, ∃ b : B, a.val ∈ b.val ∧ ∀ x ∈ b.val, x ∈ S → x = a.val := fun ⟨a, ha⟩ ↦ by
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i ↦ realDerivCLM a (f i)
    have hderiv : HasFDerivAt evalMap L a :=
      hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_aeval_realExpAddChar a (f i)
    have hinj : Function.Injective L.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
      have hLv : L v = realExpAddChar.khovanskiiJacobian f a *ᵥ v := by
        ext i; simp [L, realDerivCLM, sum_apply, Matrix.mulVec, dotProduct]
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hLv] at hv
      exact mulVec_eq_zero_of_det_ne_zero ha.2 hv
    let eL : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := (LinearEquiv.ofBijective L.toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
    let eInv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := eL.symm.toContinuousLinearMap
    let c := (‖eInv‖ + 1)⁻¹
    have hc : 0 < c := inv_pos.mpr (by linarith [norm_nonneg eInv])
    obtain ⟨b, hbB, hab, hb⟩ := hB.mem_nhds_iff.mp (hderiv.isLittleO.bound hc)
    refine ⟨⟨b, hbB⟩, hab, fun x hxb hxS ↦ sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    have h1 : ‖evalMap x - evalMap a - L (x - a)‖ ≤ c * ‖x - a‖ := hb hxb
    rw [show evalMap x = 0 from funext hxS.1, show evalMap a = 0 from funext ha.1,
      sub_self, zero_sub, norm_neg] at h1
    have h2 : ‖x - a‖ ≤ ‖eInv‖ * (c * ‖x - a‖) := by
      calc ‖x - a‖ = ‖eInv (eL (x - a))‖ := by simp [eInv]
        _ ≤ ‖eInv‖ * ‖eL (x - a)‖ := eInv.le_opNorm _
        _ ≤ ‖eInv‖ * (c * ‖x - a‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg eInv)
    have h3 : ‖eInv‖ * c < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by linarith [norm_nonneg eInv])]; linarith
    by_contra hne
    linarith [mul_lt_mul_of_pos_right h3 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))]
  choose g hg using hex
  have hinj : Function.Injective g := fun a₁ a₂ h12 ↦
    Subtype.ext ((hg a₂).2 a₁.val (h12 ▸ (hg a₁).1) a₁.property)
  have : Countable B := (TopologicalSpace.countable_countableBasis (Fin n → ℝ)).to_subtype
  exact Set.countable_coe_iff.mp hinj.countable

/-- The subfield `realExpAddChar.expAlgSubfield` of exponentially algebraic reals is countable. -/
theorem countable_expAlgSubfield_realExpAddChar : Countable realExpAddChar.expAlgSubfield := by
  refine Set.Countable.to_subtype (Set.Countable.mono (s₁ := (realExpAddChar.expAlgSubfield :
      Set ℝ)) (s₂ := ⋃ (n : ℕ) (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ) (i : Fin n),
      (fun a : Fin n → ℝ ↦ a i) '' {a : Fin n → ℝ | realExpAddChar.IsKhovanskiiSystem f a})
    (fun x hx ↦ ?_) (Set.countable_iUnion fun n ↦ ?_))
  · obtain ⟨n, f, a, i, hf, rfl⟩ := hx
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨i, a, hf, rfl⟩⟩⟩
  · have : Countable (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
      (show Function.Injective
          (AddMonoidAlgebra.coeff : MvPolynomial (Fin n ⊕ Fin n) ℚ → ((Fin n ⊕ Fin n) →₀ ℕ) →₀ ℚ)
        from fun p q h ↦ by cases p; cases q; cases h; rfl).countable
    exact Set.countable_iUnion fun f ↦ Set.countable_iUnion fun i ↦
      (countable_khovanskiiSolutions f).image _

/-- The subfield of exponentially algebraic real numbers is a proper subfield of $\mathbb{R}$. -/
theorem expAlgSubfield_realExpAddChar_ne_top : realExpAddChar.expAlgSubfield ≠ ⊤ := fun htop ↦
  Cardinal.not_countable_real <| by
    have hset : (realExpAddChar.expAlgSubfield : Set ℝ) = Set.univ := by rw [htop]; rfl
    rw [← hset]; exact Set.countable_coe_iff.mpr countable_expAlgSubfield_realExpAddChar

/-- There exists a real number that is not exponentially algebraic with respect to $\exp$. -/
theorem exists_not_isExpAlgebraic_realExpAddChar :
    ∃ x : ℝ, ¬ realExpAddChar.IsExpAlgebraic x := by
  by_contra! hall
  exact expAlgSubfield_realExpAddChar_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
end RealExpCountable

end AddChar
