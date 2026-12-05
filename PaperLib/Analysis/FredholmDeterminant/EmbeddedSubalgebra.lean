module

public import PaperLib.Analysis.FredholmDeterminant.FiniteRank
public import PaperLib.Analysis.FredholmDeterminant.FiniteRankAnalytic
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Analysis.Normed.Ring.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Continuously Embedded Approximable Subalgebras and Fredholm Determinant Extensions

This module formalizes continuously embedded (not necessarily unital, not necessarily complete)
subalgebras of bounded linear operators on a complex normed or Banach space `B`, proves the
Gohberg–Goldberg–Krupnik extension equivalence theorem characterizing continuous extendability
of `F ↦ finiteRankDet F` by boundedness of `F ↦ finiteRankTrace F`, and constructs the unique
continuous extensions `trace` and `det` on approximable embedded subalgebras under standard Lean
axioms (following Gohberg–Goldberg–Krupnik, *Traces and Determinants of Linear Operators*,
Birkhäuser 2000, Ch. II).

Elements of an `EmbeddedSubalgebra B` are packaged in a dedicated wrapper type
`EmbeddedSubalgebra.Elem D` carrying `D.algebraNorm` as its canonical `NonUnitalNormedRing` and
`NormedSpace ℂ` norm, avoiding any norm or topology diamond with the subspace operator norm on
`↥D.toNonUnitalSubalgebra`.

## Main declarations

- `ContinuousLinearMap.EmbeddedSubalgebra`, `ContinuousLinearMap.EmbeddedSubalgebra.Elem`,
  `ContinuousLinearMap.EmbeddedSubalgebra.powSucc`: continuously embedded subalgebra carrier,
  dedicated element wrapper with `NonUnitalNormedRing`/`NormedSpace ℂ`, bounded inclusion
  `Elem.op` / `opCLM`, and positive powers `powSucc`.
- `ContinuousLinearMap.EmbeddedSubalgebra.finiteRankSet`,
  `ContinuousLinearMap.EmbeddedSubalgebra.IsApproximable`,
  `ContinuousLinearMap.EmbeddedSubalgebra.HasContinuousDetExtension`,
  `ContinuousLinearMap.EmbeddedSubalgebra.HasBoundedFiniteRankTrace`: finite-rank subset,
  approximability, continuous determinant extension, and bounded finite-rank trace predicates.
- `ContinuousLinearMap.EmbeddedSubalgebra.hasContinuousDetExtension_iff_hasBoundedFiniteRankTrace`:
  the Gohberg–Goldberg–Krupnik extension equivalence theorem.
- `ContinuousLinearMap.EmbeddedSubalgebra.trace`, `ContinuousLinearMap.EmbeddedSubalgebra.det`:
  canonical continuous extensions of `finiteRankTrace` and `finiteRankDet` to `D.Elem`, with
  continuity, agreement on `finiteRankSet`, uniqueness, and sequential limit characterizations.
-/

public section

open Filter Metric Topology

namespace ContinuousLinearMap

/-! ### Embedded subalgebra carrier and dedicated element wrapper -/

section Carrier

variable (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- A continuously embedded (not necessarily unital, not necessarily complete) subalgebra of
`B →L[ℂ] B`, equipped with a submultiplicative complex vector-space norm dominating the operator
norm up to a positive constant. -/
structure EmbeddedSubalgebra extends NonUnitalSubalgebra ℂ (B →L[ℂ] B) where
  /-- The algebra norm on elements of the subalgebra. -/
  algebraNorm : toNonUnitalSubalgebra → ℝ
  /-- Definiteness of `algebraNorm`. -/
  algebraNorm_eq_zero_iff : ∀ A : toNonUnitalSubalgebra, algebraNorm A = 0 ↔ A = 0
  /-- Triangle inequality for `algebraNorm`. -/
  algebraNorm_add_le : ∀ A E, algebraNorm (A + E) ≤ algebraNorm A + algebraNorm E
  /-- Absolute homogeneity of `algebraNorm` under `ℂ`-scalar multiplication. -/
  algebraNorm_smul : ∀ (c : ℂ) (A), algebraNorm (c • A) = ‖c‖ * algebraNorm A
  /-- Continuous embedding: operator norm dominated by a constant multiple of `algebraNorm`. -/
  exists_opNorm_le : ∃ C > 0, ∀ A : toNonUnitalSubalgebra, ‖(A : B →L[ℂ] B)‖ ≤ C * algebraNorm A
  /-- Submultiplicativity of `algebraNorm`. -/
  algebraNorm_mul_le : ∀ A E, algebraNorm (A * E) ≤ algebraNorm A * algebraNorm E

end Carrier

namespace EmbeddedSubalgebra

section ElemInstances

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Dedicated element wrapper for an `EmbeddedSubalgebra B`, preventing any norm or topology
diamond with the subspace operator norm on `↥D.toNonUnitalSubalgebra`. -/
@[ext] structure Elem (D : EmbeddedSubalgebra B) : Type _ where
  /-- The underlying element of `D.toNonUnitalSubalgebra`. -/
  toSubtype : D.toNonUnitalSubalgebra

variable {D : EmbeddedSubalgebra B}

/-- The underlying bounded linear operator `B →L[ℂ] B` of an element of `D.Elem`. -/
def Elem.op (A : D.Elem) : B →L[ℂ] B := A.toSubtype.1

theorem Elem.op_def (A : D.Elem) : A.op = A.toSubtype.1 := by rfl

/-- The underlying operator of `A : D.Elem` belongs to `D.toNonUnitalSubalgebra`. -/
theorem Elem.op_mem (A : D.Elem) : A.op ∈ D.toNonUnitalSubalgebra := A.toSubtype.2

/-- Construct an element of `D.Elem` from an operator `T` with proof of membership. -/
def Elem.mkOfMem (T : B →L[ℂ] B) (hT : T ∈ D.toNonUnitalSubalgebra) : D.Elem := ⟨⟨T, hT⟩⟩

@[simp, grind =] theorem Elem.op_mkOfMem (T : B →L[ℂ] B) (hT : T ∈ D.toNonUnitalSubalgebra) :
    (Elem.mkOfMem T hT).op = T := by rfl

theorem Elem.op_injective : Function.Injective (Elem.op (D := D)) := fun _ _ h ↦
  Elem.ext (Subtype.ext h)

@[simp] theorem Elem.op_inj {A E : D.Elem} : A.op = E.op ↔ A = E := Elem.op_injective.eq_iff

private lemma algebraNorm_zero (D : EmbeddedSubalgebra B) : D.algebraNorm 0 = 0 :=
  (D.algebraNorm_eq_zero_iff 0).2 rfl

private lemma algebraNorm_neg (D : EmbeddedSubalgebra B) (A : D.toNonUnitalSubalgebra) :
    D.algebraNorm (-A) = D.algebraNorm A := by
  have h : (-A : D.toNonUnitalSubalgebra) = (-1 : ℂ) • A := by simp
  rw [h, D.algebraNorm_smul]; simp

/-- Non-unital normed ring structure on `D.Elem` induced by `D.algebraNorm`. -/
instance instNonUnitalNormedRingElem : NonUnitalNormedRing D.Elem where
  zero := ⟨0⟩
  add A E := ⟨A.toSubtype + E.toSubtype⟩
  neg A := ⟨-A.toSubtype⟩
  sub A E := ⟨A.toSubtype - E.toSubtype⟩
  mul A E := ⟨A.toSubtype * E.toSubtype⟩
  nsmul n A := ⟨n • A.toSubtype⟩
  zsmul n A := ⟨n • A.toSubtype⟩
  add_assoc _ _ _ := Elem.ext (add_assoc _ _ _)
  zero_add _ := Elem.ext (zero_add _)
  add_zero _ := Elem.ext (add_zero _)
  nsmul_zero _ := Elem.ext (zero_nsmul _)
  nsmul_succ _ _ := Elem.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := Elem.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := Elem.ext (zero_zsmul _)
  zsmul_succ' n A := Elem.ext (by
    change ((n + 1 : ℕ) : ℤ) • A.toSubtype = (n : ℤ) • A.toSubtype + A.toSubtype
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n A := Elem.ext (by
    change (Int.negSucc n) • A.toSubtype = -(((n + 1 : ℕ) : ℤ) • A.toSubtype)
    rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl)
  neg_add_cancel _ := Elem.ext (neg_add_cancel _)
  add_comm _ _ := Elem.ext (add_comm _ _)
  left_distrib _ _ _ := Elem.ext (left_distrib _ _ _)
  right_distrib _ _ _ := Elem.ext (right_distrib _ _ _)
  zero_mul _ := Elem.ext (zero_mul _)
  mul_zero _ := Elem.ext (mul_zero _)
  mul_assoc _ _ _ := Elem.ext (mul_assoc _ _ _)
  norm A := D.algebraNorm A.toSubtype
  dist A E := D.algebraNorm (-A.toSubtype + E.toSubtype)
  dist_eq _ _ := rfl
  dist_self A := by rw [neg_add_cancel, algebraNorm_zero]
  dist_comm A E := by
    rw [← algebraNorm_neg D (-E.toSubtype + A.toSubtype), neg_add, neg_neg, add_comm]
  dist_triangle A E G := by
    have hsplit : -A.toSubtype + G.toSubtype =
        (-A.toSubtype + E.toSubtype) + (-E.toSubtype + G.toSubtype) := by abel
    rw [hsplit]; exact D.algebraNorm_add_le _ _
  eq_of_dist_eq_zero {A E} h := Elem.ext (neg_add_eq_zero.1 ((D.algebraNorm_eq_zero_iff _).1 h))
  norm_mul_le A E := D.algebraNorm_mul_le A.toSubtype E.toSubtype

/-- `ℂ`-scalar multiplication on `D.Elem`. -/
instance instSMulElem : SMul ℂ D.Elem := ⟨fun c A ↦ ⟨c • A.toSubtype⟩⟩

/-- `ℂ`-module structure on `D.Elem`. -/
instance instModuleElem : Module ℂ D.Elem where
  one_smul _ := Elem.ext (one_smul ℂ _)
  mul_smul c₁ c₂ _ := Elem.ext (mul_smul c₁ c₂ _)
  smul_zero c := Elem.ext (Subtype.ext (smul_zero c))
  smul_add c _ _ := Elem.ext (smul_add c _ _)
  add_smul c₁ c₂ _ := Elem.ext (add_smul c₁ c₂ _)
  zero_smul _ := Elem.ext (zero_smul ℂ _)

/-- Left scalar compatibility `c • (A * E) = (c • A) * E` on `D.Elem`. -/
instance instIsScalarTowerElem : IsScalarTower ℂ D.Elem D.Elem :=
  ⟨fun c A E ↦ Elem.ext (smul_mul_assoc c A.toSubtype E.toSubtype)⟩

/-- Right scalar compatibility `c • (A * E) = A * (c • E)` on `D.Elem`. -/
instance instSMulCommClassElem : SMulCommClass ℂ D.Elem D.Elem :=
  ⟨fun c A E ↦ Elem.ext (mul_smul_comm c A.toSubtype E.toSubtype).symm⟩

/-- Complex normed space structure on `D.Elem`. -/
instance instNormedSpaceElem : NormedSpace ℂ D.Elem where
  norm_smul_le c A := by
    change D.algebraNorm (c • A.toSubtype) ≤ ‖c‖ * D.algebraNorm A.toSubtype
    exact (D.algebraNorm_smul c A.toSubtype).le

@[simp, grind =] theorem Elem.toSubtype_zero : (0 : D.Elem).toSubtype = 0 := by rfl

@[simp, grind =] theorem Elem.toSubtype_add (A E : D.Elem) :
    (A + E).toSubtype = A.toSubtype + E.toSubtype := by rfl

@[simp, grind =] theorem Elem.toSubtype_neg (A : D.Elem) : (-A).toSubtype = -A.toSubtype := by rfl

@[simp, grind =] theorem Elem.toSubtype_sub (A E : D.Elem) :
    (A - E).toSubtype = A.toSubtype - E.toSubtype := by rfl

@[simp, grind =] theorem Elem.toSubtype_mul (A E : D.Elem) :
    (A * E).toSubtype = A.toSubtype * E.toSubtype := by rfl

@[simp, grind =] theorem Elem.toSubtype_smul (c : ℂ) (A : D.Elem) :
    (c • A).toSubtype = c • A.toSubtype := by rfl

@[simp, grind =] theorem Elem.op_zero : (0 : D.Elem).op = 0 := by rfl

@[simp, grind =] theorem Elem.op_add (A E : D.Elem) : (A + E).op = A.op + E.op := by rfl

@[simp, grind =] theorem Elem.op_neg (A : D.Elem) : (-A).op = -A.op := by rfl

@[simp, grind =] theorem Elem.op_sub (A E : D.Elem) : (A - E).op = A.op - E.op := by rfl

@[simp, grind =] theorem Elem.op_mul (A E : D.Elem) : (A * E).op = A.op * E.op := by rfl

@[simp, grind =] theorem Elem.op_smul (c : ℂ) (A : D.Elem) : (c • A).op = c • A.op := by rfl

@[simp, grind =] theorem Elem.norm_eq_algebraNorm (A : D.Elem) :
    ‖A‖ = D.algebraNorm A.toSubtype := by rfl

@[simp, grind =]
theorem Elem.op_sum {ι : Type*} (s : Finset ι) (f : ι → D.Elem) :
    (∑ i ∈ s, f i).op = ∑ i ∈ s, (f i).op := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Operator-norm domination for elements of `D.Elem`. -/
theorem exists_opNorm_op_le (D : EmbeddedSubalgebra B) :
    ∃ C > 0, ∀ A : D.Elem, ‖A.op‖ ≤ C * ‖A‖ := by
  obtain ⟨C, hC, hle⟩ := D.exists_opNorm_le
  exact ⟨C, hC, fun A ↦ by simpa [Elem.op_def, Elem.norm_eq_algebraNorm] using hle A.toSubtype⟩

/-- The canonical inclusion `D.Elem →L[ℂ] (B →L[ℂ] B)`. -/
noncomputable def opCLM (D : EmbeddedSubalgebra B) : D.Elem →L[ℂ] (B →L[ℂ] B) :=
  LinearMap.mkContinuous
    { toFun := Elem.op
      map_add' := Elem.op_add
      map_smul' := fun c A ↦ Elem.op_smul c A }
    D.exists_opNorm_op_le.choose
    D.exists_opNorm_op_le.choose_spec.2

@[simp, grind =]
theorem opCLM_apply (D : EmbeddedSubalgebra B) (A : D.Elem) : D.opCLM A = A.op := by rfl

/-- The operator inclusion `Elem.op : D.Elem → (B →L[ℂ] B)` is continuous. -/
theorem continuous_op (D : EmbeddedSubalgebra B) : Continuous (Elem.op (D := D)) := by
  have heq : (Elem.op (D := D)) = fun A ↦ D.opCLM A := funext fun A ↦ (D.opCLM_apply A).symm
  rw [heq]; exact D.opCLM.continuous

/-- Positive integer powers `A ^ (n + 1)` inside the non-unital algebra `D.Elem`. -/
def powSucc (D : EmbeddedSubalgebra B) (A : D.Elem) : ℕ → D.Elem
  | 0 => A
  | n + 1 => A * D.powSucc A n

@[simp, grind =]
theorem powSucc_zero (D : EmbeddedSubalgebra B) (A : D.Elem) : D.powSucc A 0 = A := by rfl

@[simp, grind =]
theorem powSucc_succ (D : EmbeddedSubalgebra B) (A : D.Elem) (n : ℕ) :
    D.powSucc A (n + 1) = A * D.powSucc A n := by rfl

theorem powSucc_succ_right (D : EmbeddedSubalgebra B) (A : D.Elem) (n : ℕ) :
    D.powSucc A (n + 1) = D.powSucc A n * A := by
  induction n with
  | zero => rw [powSucc_succ, powSucc_zero]
  | succ n ih =>
    calc D.powSucc A (n + 2) = A * D.powSucc A (n + 1) := powSucc_succ D A (n + 1)
      _ = A * (D.powSucc A n * A) := by rw [ih]
      _ = (A * D.powSucc A n) * A := (mul_assoc _ _ _).symm
      _ = D.powSucc A (n + 1) * A := by rw [← powSucc_succ]

@[simp, grind =]
theorem op_powSucc (D : EmbeddedSubalgebra B) (A : D.Elem) (n : ℕ) :
    (D.powSucc A n).op = A.op ^ (n + 1) := by
  induction n with
  | zero => simp [powSucc_zero]
  | succ n ih => rw [powSucc_succ, Elem.op_mul, ih, ← pow_succ']

theorem norm_powSucc_le (D : EmbeddedSubalgebra B) (A : D.Elem) (n : ℕ) :
    ‖D.powSucc A n‖ ≤ ‖A‖ ^ (n + 1) := by
  induction n with
  | zero => simp [powSucc_zero]
  | succ n ih =>
    calc ‖D.powSucc A (n + 1)‖ = ‖A * D.powSucc A n‖ := by rw [powSucc_succ]
      _ ≤ ‖A‖ * ‖D.powSucc A n‖ := norm_mul_le A (D.powSucc A n)
      _ ≤ ‖A‖ * ‖A‖ ^ (n + 1) := mul_le_mul_of_nonneg_left ih (norm_nonneg A)
      _ = ‖A‖ ^ (n + 2) := (pow_succ' ‖A‖ (n + 1)).symm

theorem continuous_powSucc (D : EmbeddedSubalgebra B) (n : ℕ) :
    Continuous (fun A : D.Elem ↦ D.powSucc A n) := by
  induction n with
  | zero =>
    have hfun : (fun A : D.Elem ↦ D.powSucc A 0) = id := funext fun A ↦ D.powSucc_zero A
    rw [hfun]; exact continuous_id
  | succ n ih =>
    have hfun : (fun A : D.Elem ↦ D.powSucc A (n + 1)) = fun A ↦ A * D.powSucc A n :=
      funext fun A ↦ D.powSucc_succ A n
    rw [hfun]; exact continuous_id.mul ih

/-- Telescoping norm estimate for `D.powSucc X n - D.powSucc Y n` in `D.Elem`. -/
theorem norm_powSucc_sub_powSucc_le (D : EmbeddedSubalgebra B) {X Y : D.Elem} {r : ℝ}
    (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) (n : ℕ) :
    ‖D.powSucc X n - D.powSucc Y n‖ ≤ ((n : ℝ) + 1) * r ^ n * ‖X - Y‖ := by
  have hr : 0 ≤ r := (norm_nonneg X).trans hX
  induction n with
  | zero => simp [powSucc_zero]
  | succ n ih =>
    have hsplit : D.powSucc X (n + 1) - D.powSucc Y (n + 1) =
        (X - Y) * D.powSucc X n + Y * (D.powSucc X n - D.powSucc Y n) := by
      rw [powSucc_succ, powSucc_succ, sub_mul, mul_sub]; abel
    rw [hsplit]
    have h1 : ‖(X - Y) * D.powSucc X n‖ ≤ r ^ (n + 1) * ‖X - Y‖ :=
      (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_left ((D.norm_powSucc_le X n).trans
        (pow_le_pow_left₀ (norm_nonneg X) hX _)) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have h2 : ‖Y * (D.powSucc X n - D.powSucc Y n)‖ ≤ ((n : ℝ) + 1) * r ^ (n + 1) * ‖X - Y‖ :=
      (norm_mul_le _ _).trans <| (mul_le_mul hY ih (norm_nonneg _) hr).trans_eq
        (by rw [pow_succ']; ring)
    calc ‖(X - Y) * D.powSucc X n + Y * (D.powSucc X n - D.powSucc Y n)‖
        ≤ ‖(X - Y) * D.powSucc X n‖ + ‖Y * (D.powSucc X n - D.powSucc Y n)‖ := norm_add_le _ _
      _ ≤ r ^ (n + 1) * ‖X - Y‖ + ((n : ℝ) + 1) * r ^ (n + 1) * ‖X - Y‖ := add_le_add h1 h2
      _ = ((↑(n + 1) : ℝ) + 1) * r ^ (n + 1) * ‖X - Y‖ := by push_cast; ring

end ElemInstances

/-! ### Finite-rank subset, approximability, and extension predicates -/

section Predicates

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- The subset `𝔉_D = 𝔉(B) ∩ D` of finite-rank elements in `D.Elem`. -/
def finiteRankSet (D : EmbeddedSubalgebra B) : Set D.Elem :=
  {F : D.Elem | (F.op : B →ₗ[ℂ] B).HasFiniteRange}

theorem finiteRankSet_def (D : EmbeddedSubalgebra B) :
    D.finiteRankSet = {F : D.Elem | (F.op : B →ₗ[ℂ] B).HasFiniteRange} := by rfl

@[simp, grind =]
theorem mem_finiteRankSet_iff (D : EmbeddedSubalgebra B) (F : D.Elem) :
    F ∈ D.finiteRankSet ↔ (F.op : B →ₗ[ℂ] B).HasFiniteRange := by rfl

theorem zero_mem_finiteRankSet (D : EmbeddedSubalgebra B) : (0 : D.Elem) ∈ D.finiteRankSet := by
  rw [mem_finiteRankSet_iff, Elem.op_zero]
  exact Submodule.fg_def.2 ⟨∅, by simp⟩

private lemma hasFiniteRange_of_range_le {T : B →L[ℂ] B} {W : Submodule ℂ B}
    [FiniteDimensional ℂ W] (hle : LinearMap.range (T : B →ₗ[ℂ] B) ≤ W) :
    (T : B →ₗ[ℂ] B).HasFiniteRange := by
  have : FiniteDimensional ℂ (LinearMap.range (T : B →ₗ[ℂ] B)) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.iff_fg.1 inferInstance

theorem add_mem_finiteRankSet (D : EmbeddedSubalgebra B) {F G : D.Elem}
    (hF : F ∈ D.finiteRankSet) (hG : G ∈ D.finiteRankSet) : F + G ∈ D.finiteRankSet := by
  rw [mem_finiteRankSet_iff, Elem.op_add]
  have : FiniteDimensional ℂ (LinearMap.range (F.op : B →ₗ[ℂ] B)) := Module.Finite.iff_fg.2 hF
  have : FiniteDimensional ℂ (LinearMap.range (G.op : B →ₗ[ℂ] B)) := Module.Finite.iff_fg.2 hG
  let W : Submodule ℂ B :=
    LinearMap.range (F.op : B →ₗ[ℂ] B) ⊔ LinearMap.range (G.op : B →ₗ[ℂ] B)
  exact hasFiniteRange_of_range_le (W := W) fun _ ⟨x, hx⟩ ↦
    hx ▸ Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

theorem smul_mem_finiteRankSet (D : EmbeddedSubalgebra B) (c : ℂ) {F : D.Elem}
    (hF : F ∈ D.finiteRankSet) : c • F ∈ D.finiteRankSet := by
  rw [mem_finiteRankSet_iff, Elem.op_smul]
  have : FiniteDimensional ℂ (LinearMap.range (F.op : B →ₗ[ℂ] B)) := Module.Finite.iff_fg.2 hF
  exact hasFiniteRange_of_range_le (W := LinearMap.range (F.op : B →ₗ[ℂ] B)) fun _ ⟨x, hx⟩ ↦
    hx ▸ Submodule.smul_mem _ c ⟨x, rfl⟩

theorem neg_mem_finiteRankSet (D : EmbeddedSubalgebra B) {F : D.Elem}
    (hF : F ∈ D.finiteRankSet) : -F ∈ D.finiteRankSet := by
  simpa using D.smul_mem_finiteRankSet (-1 : ℂ) hF

theorem sub_mem_finiteRankSet (D : EmbeddedSubalgebra B) {F G : D.Elem}
    (hF : F ∈ D.finiteRankSet) (hG : G ∈ D.finiteRankSet) : F - G ∈ D.finiteRankSet := by
  rw [sub_eq_add_neg]; exact D.add_mem_finiteRankSet hF (D.neg_mem_finiteRankSet hG)

theorem mul_mem_finiteRankSet_left (D : EmbeddedSubalgebra B) {F : D.Elem}
    (hF : F ∈ D.finiteRankSet) (A : D.Elem) : F * A ∈ D.finiteRankSet := by
  rw [mem_finiteRankSet_iff, Elem.op_mul]
  have : FiniteDimensional ℂ (LinearMap.range (F.op : B →ₗ[ℂ] B)) := Module.Finite.iff_fg.2 hF
  exact hasFiniteRange_of_range_le (W := LinearMap.range (F.op : B →ₗ[ℂ] B)) fun _ ⟨x, hx⟩ ↦
    hx ▸ ⟨A.op x, rfl⟩

theorem mul_mem_finiteRankSet_right (D : EmbeddedSubalgebra B) (A : D.Elem) {F : D.Elem}
    (hF : F ∈ D.finiteRankSet) : A * F ∈ D.finiteRankSet := by
  rw [mem_finiteRankSet_iff, Elem.op_mul]
  have : FiniteDimensional ℂ (LinearMap.range (F.op : B →ₗ[ℂ] B)) := Module.Finite.iff_fg.2 hF
  exact hasFiniteRange_of_range_le
    (W := (LinearMap.range (F.op : B →ₗ[ℂ] B)).map (A.op : B →ₗ[ℂ] B)) fun _ ⟨x, hx⟩ ↦
      hx ▸ ⟨F.op x, ⟨x, rfl⟩, rfl⟩

theorem powSucc_mem_finiteRankSet (D : EmbeddedSubalgebra B) {F : D.Elem}
    (hF : F ∈ D.finiteRankSet) (n : ℕ) : D.powSucc F n ∈ D.finiteRankSet := by
  induction n with
  | zero => exact hF
  | succ n _ => exact D.mul_mem_finiteRankSet_left hF (D.powSucc F n)

theorem sum_mem_finiteRankSet {ι : Type*} (D : EmbeddedSubalgebra B) (s : Finset ι)
    (f : ι → D.Elem) (hf : ∀ i ∈ s, f i ∈ D.finiteRankSet) : ∑ i ∈ s, f i ∈ D.finiteRankSet := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.zero_mem_finiteRankSet]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact D.add_mem_finiteRankSet (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- An embedded subalgebra `D` is approximable if its finite-rank subset `D.finiteRankSet` is dense
in `D.Elem` with respect to `D.algebraNorm`. -/
def IsApproximable (D : EmbeddedSubalgebra B) : Prop := Dense D.finiteRankSet

theorem isApproximable_def (D : EmbeddedSubalgebra B) :
    D.IsApproximable = Dense D.finiteRankSet := by rfl

theorem isApproximable_iff (D : EmbeddedSubalgebra B) :
    D.IsApproximable ↔ ∀ A : D.Elem, ∀ ε > 0, ∃ F ∈ D.finiteRankSet, ‖A - F‖ < ε := by
  rw [isApproximable_def, Metric.dense_iff]
  constructor
  · intro h A ε hε
    obtain ⟨F, hFball, hFmem⟩ := h A ε hε
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hFball
    exact ⟨F, hFmem, hFball⟩
  · intro h A ε hε
    obtain ⟨F, hFmem, hFdist⟩ := h A ε hε
    refine ⟨F, ?_, hFmem⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hFdist

/-- If `D` is approximable, every element of `D.Elem` is the limit of a sequence in
`D.finiteRankSet`. -/
theorem exists_seq_finiteRankSet_tendsto {D : EmbeddedSubalgebra B} (hD : D.IsApproximable)
    (A : D.Elem) : ∃ F : ℕ → D.Elem, (∀ n, F n ∈ D.finiteRankSet) ∧ Tendsto F atTop (𝓝 A) :=
  mem_closure_iff_seq_limit.1 (hD A)

/-- The finite-rank determinant `F ↦ finiteRankDet F.op` admits a continuous extension from
`D.finiteRankSet` to all of `D.Elem`. -/
def HasContinuousDetExtension (D : EmbeddedSubalgebra B) : Prop :=
  ∃ Δ : D.Elem → ℂ, Continuous Δ ∧ ∀ F ∈ D.finiteRankSet, Δ F = finiteRankDet F.op

theorem hasContinuousDetExtension_def (D : EmbeddedSubalgebra B) :
    D.HasContinuousDetExtension =
      (∃ Δ : D.Elem → ℂ, Continuous Δ ∧ ∀ F ∈ D.finiteRankSet, Δ F = finiteRankDet F.op) := by rfl

theorem hasContinuousDetExtension_iff (D : EmbeddedSubalgebra B) :
    D.HasContinuousDetExtension ↔
      ∃ Δ : D.Elem → ℂ, Continuous Δ ∧ ∀ F ∈ D.finiteRankSet, Δ F = finiteRankDet F.op := by rfl

/-- The finite-rank trace `F ↦ finiteRankTrace F.op` is bounded on `D.finiteRankSet` with respect
to `D.algebraNorm`. -/
def HasBoundedFiniteRankTrace (D : EmbeddedSubalgebra B) : Prop :=
  ∃ M ≥ 0, ∀ F ∈ D.finiteRankSet, ‖finiteRankTrace F.op‖ ≤ M * ‖F‖

theorem hasBoundedFiniteRankTrace_def (D : EmbeddedSubalgebra B) :
    D.HasBoundedFiniteRankTrace =
      (∃ M ≥ 0, ∀ F ∈ D.finiteRankSet, ‖finiteRankTrace F.op‖ ≤ M * ‖F‖) := by rfl

theorem hasBoundedFiniteRankTrace_iff (D : EmbeddedSubalgebra B) :
    D.HasBoundedFiniteRankTrace ↔
      ∃ M ≥ 0, ∀ F ∈ D.finiteRankSet, ‖finiteRankTrace F.op‖ ≤ M * ‖F‖ := by rfl

end Predicates

/-! ### Private analytic lemmas for the Gohberg–Goldberg–Krupnik extension equivalence -/

section PrivateExtensionHelpers

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

private lemma norm_exp_sub_exp_le (u v : ℂ) :
    ‖Complex.exp u - Complex.exp v‖ ≤ Real.exp (max ‖u‖ ‖v‖) * ‖u - v‖ := by
  let R : ℝ := max ‖u‖ ‖v‖
  have hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖deriv Complex.exp z‖ ≤ Real.exp R := by
    intro z hz
    rw [Complex.deriv_exp, Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm z).trans (by simpa [R] using hz))
  exact (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ ↦ Complex.differentiable_exp.differentiableAt) hbound (by simp [R]) (by simp [R])

private lemma norm_root_charpoly_le_norm {D : EmbeddedSubalgebra B} {F : D.Elem}
    (hF : F ∈ D.finiteRankSet) :
    have : FiniteDimensional ℂ (LinearMap.range (F.op : B →ₗ[ℂ] B)) := Module.Finite.iff_fg.2 hF
    ∀ μ ∈ ((F.op : B →ₗ[ℂ] B).restrict (p := LinearMap.range (F.op : B →ₗ[ℂ] B))
      fun x _ ↦ LinearMap.mem_range_self _ x).charpoly.roots, ‖μ‖ ≤ ‖F‖ := by
  have : FiniteDimensional ℂ (LinearMap.range (F.op : B →ₗ[ℂ] B)) := Module.Finite.iff_fg.2 hF
  obtain ⟨C, hC, hle⟩ := D.exists_opNorm_op_le
  exact norm_root_charpoly_le_of_pow_opNorm_le (M := LinearMap.range (F.op : B →ₗ[ℂ] B))
    le_rfl (r := ‖F‖) (C := C) (norm_nonneg F) fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
      calc ‖F.op ^ (m + 1)‖ = ‖(D.powSucc F m).op‖ := by rw [D.op_powSucc]
        _ ≤ C * ‖D.powSucc F m‖ := hle (D.powSucc F m)
        _ ≤ C * ‖F‖ ^ (m + 1) := mul_le_mul_of_nonneg_left (D.norm_powSucc_le F m) hC.le

private lemma finiteRankDet_eq_exp_tsum_of_norm_lt_one {D : EmbeddedSubalgebra B} {F : D.Elem}
    (hF : F ∈ D.finiteRankSet) (hnorm : ‖F‖ < 1) :
    Summable (fun j : ℕ ↦
      ‖((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * finiteRankTrace (D.powSucc F j).op‖) ∧
    finiteRankDet F.op =
      Complex.exp (∑' j : ℕ,
        ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * finiteRankTrace (D.powSucc F j).op) := by
  have h1 := finiteRankDet_smul_eq_exp_tsum_trace (F := F.op) hF
    (r := ‖F‖) (norm_root_charpoly_le_norm hF) (z := 1) (by simpa using hnorm)
  simpa [D.op_powSucc] using h1

private lemma norm_neg_one_pow_div_add_one (j : ℕ) :
    ‖((-1 : ℂ) ^ j / ((j : ℂ) + 1))‖ = ((j : ℝ) + 1)⁻¹ := by
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
  have hcast : ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_natCast]; push_cast; rfl

private lemma norm_finiteRankDet_sub_le_on_half_ball {D : EmbeddedSubalgebra B}
    {M : ℝ} (hM : 0 ≤ M) (htr : ∀ F ∈ D.finiteRankSet, ‖finiteRankTrace F.op‖ ≤ M * ‖F‖)
    {X Y : D.Elem} (hX : X ∈ D.finiteRankSet) (hY : Y ∈ D.finiteRankSet)
    (hXnorm : ‖X‖ ≤ 1 / 2) (hYnorm : ‖Y‖ ≤ 1 / 2) :
    ‖finiteRankDet X.op - finiteRankDet Y.op‖ ≤ (2 * M * Real.exp M) * ‖X - Y‖ := by
  obtain ⟨hsumX, hdetX⟩ :=
    finiteRankDet_eq_exp_tsum_of_norm_lt_one hX (lt_of_le_of_lt hXnorm (by norm_num))
  obtain ⟨hsumY, hdetY⟩ :=
    finiteRankDet_eq_exp_tsum_of_norm_lt_one hY (lt_of_le_of_lt hYnorm (by norm_num))
  let term (Z : D.Elem) (j : ℕ) : ℂ :=
    ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * finiteRankTrace (D.powSucc Z j).op
  have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_tsum : ∑' j : ℕ, (1 / 2 : ℝ) ^ j = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hbound_series : ∀ Z ∈ D.finiteRankSet, ‖Z‖ ≤ 1 / 2 → ‖∑' j, term Z j‖ ≤ M := by
    intro Z hZ hZnorm
    have hterm (j : ℕ) : ‖term Z j‖ ≤ (M * (1 / 2)) * (1 / 2 : ℝ) ^ j := by
      dsimp [term]; rw [norm_mul, norm_neg_one_pow_div_add_one]
      have hinv : ((j : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have htrj : ‖finiteRankTrace (D.powSucc Z j).op‖ ≤ M * (1 / 2 : ℝ) ^ (j + 1) :=
        (htr _ (D.powSucc_mem_finiteRankSet hZ j)).trans <|
          mul_le_mul_of_nonneg_left ((D.norm_powSucc_le Z j).trans
            (pow_le_pow_left₀ (norm_nonneg Z) hZnorm _)) hM
      calc ((j : ℝ) + 1)⁻¹ * ‖finiteRankTrace (D.powSucc Z j).op‖
          ≤ 1 * (M * (1 / 2 : ℝ) ^ (j + 1)) := mul_le_mul hinv htrj (norm_nonneg _) zero_le_one
        _ = (M * (1 / 2)) * (1 / 2 : ℝ) ^ j := by rw [pow_succ']; ring
    have hmaj : Summable (fun j : ℕ ↦ (M * (1 / 2)) * (1 / 2 : ℝ) ^ j) := hgeom.mul_left _
    have hsn : Summable (fun j : ℕ ↦ ‖term Z j‖) :=
      hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    calc ‖∑' j, term Z j‖ ≤ ∑' j, ‖term Z j‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' j, (M * (1 / 2)) * (1 / 2 : ℝ) ^ j := hsn.tsum_le_tsum hterm hmaj
      _ = (M * (1 / 2)) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
      _ = M := by rw [hgeom_tsum]; ring
  have huv : ‖(∑' j, term X j) - ∑' j, term Y j‖ ≤ 2 * M * ‖X - Y‖ := by
    have hsub_eq : (∑' j, term X j) - ∑' j, term Y j =
        ∑' j : ℕ, ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) *
          finiteRankTrace (D.powSucc X j - D.powSucc Y j).op := by
      rw [← hsumX.of_norm.tsum_sub hsumY.of_norm]; congr 1; ext j
      rw [← mul_sub, Elem.op_sub,
        finiteRankTrace_sub (D.powSucc_mem_finiteRankSet hX j) (D.powSucc_mem_finiteRankSet hY j)]
    rw [hsub_eq]
    have hterm (j : ℕ) :
        ‖((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * finiteRankTrace (D.powSucc X j - D.powSucc Y j).op‖ ≤
          (M * ‖X - Y‖) * (1 / 2 : ℝ) ^ j := by
      rw [norm_mul, norm_neg_one_pow_div_add_one]
      have htr_diff : ‖finiteRankTrace (D.powSucc X j - D.powSucc Y j).op‖ ≤
          M * (((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j * ‖X - Y‖) :=
        (htr _ (D.sub_mem_finiteRankSet (D.powSucc_mem_finiteRankSet hX j)
          (D.powSucc_mem_finiteRankSet hY j))).trans (mul_le_mul_of_nonneg_left
          (D.norm_powSucc_sub_powSucc_le hXnorm hYnorm j) hM)
      have hjne : ((j : ℝ) + 1) ≠ 0 := by positivity
      calc ((j : ℝ) + 1)⁻¹ * ‖finiteRankTrace (D.powSucc X j - D.powSucc Y j).op‖
          ≤ ((j : ℝ) + 1)⁻¹ * (M * (((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j * ‖X - Y‖)) :=
            mul_le_mul_of_nonneg_left htr_diff (by positivity)
        _ = (M * ‖X - Y‖) * (1 / 2 : ℝ) ^ j := by field_simp [hjne]
    have hmaj : Summable (fun j : ℕ ↦ (M * ‖X - Y‖) * (1 / 2 : ℝ) ^ j) := hgeom.mul_left _
    have hsn : Summable (fun j : ℕ ↦
        ‖((-1 : ℂ) ^ j / ((j : ℂ) + 1)) * finiteRankTrace (D.powSucc X j - D.powSucc Y j).op‖) :=
      hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    calc ‖∑' j : ℕ, ((-1 : ℂ) ^ j / ((j : ℂ) + 1)) *
            finiteRankTrace (D.powSucc X j - D.powSucc Y j).op‖
        ≤ ∑' j : ℕ, ‖((-1 : ℂ) ^ j / ((j : ℂ) + 1)) *
            finiteRankTrace (D.powSucc X j - D.powSucc Y j).op‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' j : ℕ, (M * ‖X - Y‖) * (1 / 2 : ℝ) ^ j := hsn.tsum_le_tsum hterm hmaj
      _ = (M * ‖X - Y‖) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
      _ = 2 * M * ‖X - Y‖ := by rw [hgeom_tsum]; ring
  rw [hdetX, hdetY]
  calc ‖Complex.exp (∑' j, term X j) - Complex.exp (∑' j, term Y j)‖
      ≤ Real.exp (max ‖∑' j, term X j‖ ‖∑' j, term Y j‖) *
          ‖(∑' j, term X j) - ∑' j, term Y j‖ := norm_exp_sub_exp_le _ _
    _ ≤ Real.exp M * (2 * M * ‖X - Y‖) :=
        mul_le_mul (Real.exp_le_exp.2 (max_le (hbound_series X hX hXnorm)
          (hbound_series Y hY hYnorm))) huv (norm_nonneg _) (Real.exp_pos _).le
    _ = (2 * M * Real.exp M) * ‖X - Y‖ := by ring

private lemma continuous_finiteRankDet_mul_left {F₀ : B →L[ℂ] B}
    (hF₀ : (F₀ : B →ₗ[ℂ] B).HasFiniteRange) :
    Continuous (fun T : B →L[ℂ] B ↦ finiteRankDet (F₀ * T)) := by
  let W : Submodule ℂ B := LinearMap.range (F₀ : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ W := Module.Finite.iff_fg.2 hF₀
  let b := Module.finBasis ℂ W
  have hrange (T : B →L[ℂ] B) : LinearMap.range ((F₀ * T : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ W := by
    rintro _ ⟨x, rfl⟩; exact ⟨T x, rfl⟩
  let matMap : (B →L[ℂ] B) → Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    fun T ↦ Matrix.of fun i j ↦
      b.repr ⟨(1 + F₀ * T) (b j).1, by
        change (b j).1 + F₀ (T (b j).1) ∈ W; exact W.add_mem (b j).2 ⟨T (b j).1, rfl⟩⟩ i
  have hdet_eq (T : B →L[ℂ] B) : finiteRankDet (F₀ * T) = (matMap T).det := by
    rw [finiteRankDet_eq_det_restrict (hrange T), ← LinearMap.det_toMatrix b]
    congr 1; ext i j
    simp only [matMap, Matrix.of_apply, LinearMap.toMatrix_apply]; rfl
  have hmat_cont : Continuous matMap := by
    refine continuous_matrix fun i j ↦ ?_
    have h1 : Continuous (fun T : B →L[ℂ] B ↦ (1 + F₀ * T : B →L[ℂ] B)) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact (b.coord i).toContinuousLinearMap.continuous.comp
      (((ContinuousLinearMap.apply ℂ B (b j).1).continuous.comp h1).subtype_mk _)
  have hfun : (fun T : B →L[ℂ] B ↦ finiteRankDet (F₀ * T)) = Matrix.det ∘ matMap :=
    funext hdet_eq
  rw [hfun]; exact Continuous.matrix_det hmat_cont

private lemma exists_tendsto_finiteRankDet_comap [CompleteSpace B] {D : EmbeddedSubalgebra B}
    (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace) (A : D.Elem) :
    ∃ c : ℂ, Tendsto (fun F : D.finiteRankSet ↦ finiteRankDet F.1.op)
      (comap ((↑) : D.finiteRankSet → D.Elem) (𝓝 A)) (𝓝 c) := by
  obtain ⟨M, hM, htr⟩ := hbdd
  obtain ⟨C, hC, hop⟩ := D.exists_opNorm_op_le
  let ρ : ℝ := min (1 / 4) (1 / (4 * C))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  obtain ⟨F₀, hF₀, hAF₀⟩ := (isApproximable_iff D).1 hD A (ρ / 2) (half_pos hρ_pos)
  let U : Set D.Elem := Metric.ball A (ρ / 2)
  have hU_mem : U ∈ 𝓝 A := Metric.ball_mem_nhds A (half_pos hρ_pos)
  have hR_lt (X : D.Elem) (hX : X ∈ U) : ‖X - F₀‖ < ρ := by
    have hXA : ‖X - A‖ < ρ / 2 := by rw [Metric.mem_ball, dist_eq_norm] at hX; exact hX
    calc ‖X - F₀‖ = ‖(X - A) + (A - F₀)‖ := by abel_nf
      _ ≤ ‖X - A‖ + ‖A - F₀‖ := norm_add_le _ _
      _ < ρ / 2 + ρ / 2 := add_lt_add hXA hAF₀
      _ = ρ := add_halves ρ
  have hunit (X : D.Elem) (hX : X ∈ U) : IsUnit (1 + (X - F₀).op) := by
    have hsub : 1 + (X - F₀).op = 1 - (-(X - F₀).op) := by simp [sub_eq_add_neg]
    rw [hsub]; refine isUnit_one_sub_of_norm_lt_one ?_; rw [norm_neg]
    calc ‖(X - F₀).op‖ ≤ C * ‖X - F₀‖ := hop (X - F₀)
      _ < C * ρ := mul_lt_mul_of_pos_left (hR_lt X hX) hC
      _ ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = 1 / 4 := by field_simp [hC.ne']
      _ < 1 := by norm_num
  let invMap : D.Elem → (B →L[ℂ] B) := fun X ↦ Ring.inverse (1 + (X - F₀).op)
  have hinv_contAt : ContinuousAt invMap A := by
    let g : D.Elem → (B →L[ℂ] B) := fun X ↦ (1 : B →L[ℂ] B) + (X - F₀).op
    have hlin : ContinuousAt g A :=
      (continuous_const.add
        (D.continuous_op.comp (continuous_id.sub continuous_const))).continuousAt
    let u := (hunit A (Metric.mem_ball_self (half_pos hρ_pos))).unit
    have hinv_u : ContinuousAt Ring.inverse (g A) := by
      dsimp only [g]
      rw [← (hunit A (Metric.mem_ball_self (half_pos hρ_pos))).unit_spec]
      exact NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp (f := g) (g := Ring.inverse) hinv_u hlin
  let α : D.Elem → ℂ := fun X ↦ finiteRankDet (F₀.op * invMap X)
  let β : D.finiteRankSet → ℂ := fun F ↦ finiteRankDet (F.1 - F₀).op
  have hne : (comap ((↑) : D.finiteRankSet → D.Elem) (𝓝 A)).NeBot := hD.comap_val_nhds_neBot A
  have hβ_cauchy : Cauchy (Filter.map β (comap ((↑) : D.finiteRankSet → D.Elem) (𝓝 A))) := by
    rw [Metric.cauchy_iff]; refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    let L : ℝ := 2 * M * Real.exp M + 1
    have hL_pos : 0 < L := by positivity
    let δ : ℝ := min (ρ / 2) (ε / (2 * L))
    have hδ_pos : 0 < δ := lt_min (half_pos hρ_pos) (by positivity)
    refine ⟨β '' (((↑) : D.finiteRankSet → D.Elem) ⁻¹' Metric.ball A δ),
      Filter.image_mem_map (Filter.preimage_mem_comap (Metric.ball_mem_nhds A hδ_pos)), ?_⟩
    rintro _ ⟨F, hFball, rfl⟩ _ ⟨G, hGball, rfl⟩
    have hFhalf : ‖F.1 - F₀‖ ≤ 1 / 2 :=
      (hR_lt F.1 (Metric.ball_subset_ball (min_le_left _ _) hFball)).le.trans
        ((min_le_left _ _).trans (by norm_num))
    have hGhalf : ‖G.1 - F₀‖ ≤ 1 / 2 :=
      (hR_lt G.1 (Metric.ball_subset_ball (min_le_left _ _) hGball)).le.trans
        ((min_le_left _ _).trans (by norm_num))
    have hFGdist : ‖(F.1 - F₀) - (G.1 - F₀)‖ < ε / L := by
      have h1 : (F.1 - F₀) - (G.1 - F₀) = (F.1 - A) + (A - G.1) := by abel
      rw [h1]
      have hFA : ‖F.1 - A‖ < δ := by
        rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hFball; exact hFball
      have hAG : ‖A - G.1‖ < δ := by
        rw [Set.mem_preimage, Metric.mem_ball, dist_comm, dist_eq_norm] at hGball; exact hGball
      calc ‖(F.1 - A) + (A - G.1)‖ ≤ ‖F.1 - A‖ + ‖A - G.1‖ := norm_add_le _ _
        _ < δ + δ := add_lt_add hFA hAG
        _ ≤ ε / (2 * L) + ε / (2 * L) := add_le_add (min_le_right _ _) (min_le_right _ _)
        _ = ε / L := by ring_nf
    have hlip := norm_finiteRankDet_sub_le_on_half_ball hM htr
      (D.sub_mem_finiteRankSet F.2 hF₀) (D.sub_mem_finiteRankSet G.2 hF₀) hFhalf hGhalf
    rw [dist_eq_norm]
    calc ‖β F - β G‖ ≤ (2 * M * Real.exp M) * ‖(F.1 - F₀) - (G.1 - F₀)‖ := hlip
      _ ≤ L * ‖(F.1 - F₀) - (G.1 - F₀)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hFGdist hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  obtain ⟨b, hb⟩ := CompleteSpace.complete hβ_cauchy
  have hα_tendsto : Tendsto (fun F : D.finiteRankSet ↦ α F.1)
      (comap ((↑) : D.finiteRankSet → D.Elem) (𝓝 A)) (𝓝 (α A)) :=
    ((continuous_finiteRankDet_mul_left hF₀).continuousAt.comp hinv_contAt).tendsto.comp
      tendsto_comap
  refine ⟨α A * b, (hα_tendsto.mul hb).congr' ?_⟩
  filter_upwards [Filter.preimage_mem_comap hU_mem] with F hFU
  have hinv_mul : invMap F.1 * (1 + (F.1 - F₀).op) = 1 :=
    Ring.inverse_mul_cancel _ (hunit F.1 hFU)
  have hH_fin : ((F₀.op * invMap F.1 : B →L[ℂ] B) : B →ₗ[ℂ] B).HasFiniteRange := by
    have : FiniteDimensional ℂ (LinearMap.range (F₀.op : B →ₗ[ℂ] B)) := Module.Finite.iff_fg.2 hF₀
    exact hasFiniteRange_of_range_le (W := LinearMap.range (F₀.op : B →ₗ[ℂ] B)) fun _ ⟨x, hx⟩ ↦
      hx ▸ ⟨invMap F.1 x, rfl⟩
  have hfactor :
      F₀.op * invMap F.1 + (F.1 - F₀).op + F₀.op * invMap F.1 * (F.1 - F₀).op = F.1.op := by
    have h1 : F₀.op * invMap F.1 + F₀.op * invMap F.1 * (F.1 - F₀).op =
        F₀.op * (invMap F.1 * (1 + (F.1 - F₀).op)) := by rw [mul_add, mul_one, mul_add, mul_assoc]
    calc F₀.op * invMap F.1 + (F.1 - F₀).op + F₀.op * invMap F.1 * (F.1 - F₀).op
        = (F₀.op * invMap F.1 + F₀.op * invMap F.1 * (F.1 - F₀).op) + (F.1 - F₀).op := by abel
      _ = F₀.op * (invMap F.1 * (1 + (F.1 - F₀).op)) + (F.1 - F₀).op := by rw [h1]
      _ = F₀.op * 1 + (F.1.op - F₀.op) := by rw [hinv_mul, Elem.op_sub]
      _ = F.1.op := by simp
  change finiteRankDet (F₀.op * invMap F.1) * finiteRankDet (F.1 - F₀).op = finiteRankDet F.1.op
  rw [← finiteRankDet_mul_formula hH_fin (D.sub_mem_finiteRankSet F.2 hF₀), hfactor]

end PrivateExtensionHelpers

/-! ### Gohberg–Goldberg–Krupnik extension equivalence theorem -/

section ExtensionEquiv

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- **Gohberg–Goldberg–Krupnik extension equivalence theorem.** On an approximable embedded
subalgebra `D` of `B →L[ℂ] B` (with `B` a complex Banach space), the finite-rank determinant
`F ↦ finiteRankDet F.op` admits a continuous extension to `D.Elem` if and only if the finite-rank
trace `F ↦ finiteRankTrace F.op` is bounded on `D.finiteRankSet` with respect to `D.algebraNorm`. -/
theorem hasContinuousDetExtension_iff_hasBoundedFiniteRankTrace [CompleteSpace B]
    (D : EmbeddedSubalgebra B) (hD : D.IsApproximable) :
    D.HasContinuousDetExtension ↔ D.HasBoundedFiniteRankTrace := by
  constructor
  · rintro ⟨Δ, hΔ_cont, hΔ_eq⟩
    have hΔ0 : Δ 0 = 1 := by
      rw [hΔ_eq 0 D.zero_mem_finiteRankSet, Elem.op_zero, finiteRankDet_zero]
    have hnhds : Metric.closedBall (1 : ℂ) 1 ∈ 𝓝 (Δ 0) := by
      rw [hΔ0]; exact Metric.closedBall_mem_nhds 1 zero_lt_one
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.eventually_nhds_iff.1 (hΔ_cont.continuousAt.eventually hnhds)
    refine ⟨(δ / 2)⁻¹, by positivity, fun F hF ↦ ?_⟩
    by_cases hF0 : F = 0
    · subst hF0; rw [Elem.op_zero, finiteRankTrace_zero, norm_zero, norm_zero, mul_zero]
    · have hFnorm_pos : 0 < ‖F‖ := norm_pos_iff.2 hF0
      let r : ℝ := (δ / 2) / ‖F‖
      have hr_pos : 0 < r := by positivity
      let g : ℂ → ℂ := fun z ↦ finiteRankDet (z • F.op) - 1
      have hg_diff : Differentiable ℂ g :=
        (differentiable_finiteRankDet_smul hF).sub (differentiable_const 1)
      have hg_deriv : deriv g 0 = finiteRankTrace F.op :=
        (by simpa [g] using (hasDerivAt_finiteRankDet_smul_zero hF).sub_const 1 :
          HasDerivAt g (finiteRankTrace F.op) 0).deriv
      have hg_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖g z‖ ≤ 1 := by
        intro z hz
        have hznorm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        have hzF_norm : ‖z • F‖ < δ := by
          rw [norm_smul, hznorm, div_mul_cancel₀ (δ / 2) hFnorm_pos.ne']; linarith
        have hmem : Δ (z • F) ∈ Metric.closedBall (1 : ℂ) 1 :=
          hδ_ball (by rwa [dist_zero_right])
        have hΔz : Δ (z • F) = finiteRankDet (z • F.op) := by
          rw [hΔ_eq (z • F) (D.smul_mem_finiteRankSet z hF), Elem.op_smul]
        simpa [g, Metric.mem_closedBall, dist_eq_norm, hΔz] using hmem
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos
        hg_diff.diffContOnCl hg_sphere
      rw [hg_deriv] at hcauchy
      calc ‖finiteRankTrace F.op‖ ≤ 1 / r := hcauchy
        _ = (δ / 2)⁻¹ * ‖F‖ := by dsimp [r]; field_simp [hδ_pos.ne', hFnorm_pos.ne']
  · intro hbdd
    refine ⟨hD.extend (fun F : D.finiteRankSet ↦ finiteRankDet F.1.op),
      hD.continuous_extend (exists_tendsto_finiteRankDet_comap hD hbdd), fun F hF ↦
        hD.isDenseInducing_val.extend_eq' (exists_tendsto_finiteRankDet_comap hD hbdd) ⟨F, hF⟩⟩

end ExtensionEquiv

/-! ### Canonical extended trace and determinant on `D.Elem` -/

section ExtendedTraceDet

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- The extended trace `Tr_D(A)` on an embedded subalgebra `D`, defined as the limit of
`finiteRankTrace` along `𝓝[D.finiteRankSet] A`. -/
noncomputable def trace (D : EmbeddedSubalgebra B) (A : D.Elem) : ℂ :=
  limUnder (comap ((↑) : D.finiteRankSet → D.Elem) (𝓝 A))
    (fun F : D.finiteRankSet ↦ finiteRankTrace F.1.op)

theorem trace_def (D : EmbeddedSubalgebra B) (A : D.Elem) :
    D.trace A = limUnder (comap ((↑) : D.finiteRankSet → D.Elem) (𝓝 A))
      (fun F : D.finiteRankSet ↦ finiteRankTrace F.1.op) := by rfl

/-- The extended Fredholm determinant `Det_D(I + A)` on an embedded subalgebra `D`, defined as the
limit of `finiteRankDet` along `𝓝[D.finiteRankSet] A`. -/
noncomputable def det (D : EmbeddedSubalgebra B) (A : D.Elem) : ℂ :=
  limUnder (comap ((↑) : D.finiteRankSet → D.Elem) (𝓝 A))
    (fun F : D.finiteRankSet ↦ finiteRankDet F.1.op)

theorem det_def (D : EmbeddedSubalgebra B) (A : D.Elem) :
    D.det A = limUnder (comap ((↑) : D.finiteRankSet → D.Elem) (𝓝 A))
      (fun F : D.finiteRankSet ↦ finiteRankDet F.1.op) := by rfl

private lemma trace_eq_dense_extend {D : EmbeddedSubalgebra B} (hD : D.IsApproximable) :
    D.trace = hD.extend (fun F : D.finiteRankSet ↦ finiteRankTrace F.1.op) := rfl

private lemma det_eq_dense_extend {D : EmbeddedSubalgebra B} (hD : D.IsApproximable) :
    D.det = hD.extend (fun F : D.finiteRankSet ↦ finiteRankDet F.1.op) := rfl

private lemma uniformContinuous_finiteRankTrace_on_finiteRankSet {D : EmbeddedSubalgebra B}
    (hbdd : D.HasBoundedFiniteRankTrace) :
    UniformContinuous (fun F : D.finiteRankSet ↦ finiteRankTrace F.1.op) := by
  obtain ⟨M, hM, htr⟩ := hbdd
  refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun F G ↦ ?_).uniformContinuous
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, ← finiteRankTrace_sub F.2 G.2, ← Elem.op_sub]
  exact htr (F.1 - G.1) (D.sub_mem_finiteRankSet F.2 G.2)

/-- Continuity of `D.trace` on an approximable embedded subalgebra with bounded finite-rank
trace. -/
theorem continuous_trace {D : EmbeddedSubalgebra B} (hD : D.IsApproximable)
    (hbdd : D.HasBoundedFiniteRankTrace) : Continuous D.trace := by
  rw [trace_eq_dense_extend hD]
  exact (hD.uniformContinuous_extend
    (uniformContinuous_finiteRankTrace_on_finiteRankSet hbdd)).continuous

/-- Continuity of `D.trace` under the equivalent hypothesis `D.HasContinuousDetExtension`. -/
theorem continuous_trace_of_hasContinuousDetExtension [CompleteSpace B]
    {D : EmbeddedSubalgebra B} (hD : D.IsApproximable) (hext : D.HasContinuousDetExtension) :
    Continuous D.trace :=
  continuous_trace hD ((D.hasContinuousDetExtension_iff_hasBoundedFiniteRankTrace hD).1 hext)

/-- Agreement of `D.trace` with `finiteRankTrace` on `D.finiteRankSet`. -/
theorem trace_eq_finiteRankTrace {D : EmbeddedSubalgebra B} (hD : D.IsApproximable)
    (hbdd : D.HasBoundedFiniteRankTrace) {F : D.Elem} (hF : F ∈ D.finiteRankSet) :
    D.trace F = finiteRankTrace F.op := by
  rw [trace_eq_dense_extend hD]
  exact hD.extend_of_ind (uniformContinuous_finiteRankTrace_on_finiteRankSet hbdd) ⟨F, hF⟩

/-- Uniqueness of the continuous extension of `finiteRankTrace` from `D.finiteRankSet`. -/
theorem trace_eq_of_continuous {D : EmbeddedSubalgebra B} (hD : D.IsApproximable)
    {τ : D.Elem → ℂ} (hτ_cont : Continuous τ)
    (hτ_eq : ∀ F ∈ D.finiteRankSet, τ F = finiteRankTrace F.op) : D.trace = τ := by
  rw [trace_eq_dense_extend hD]; exact hD.extend_unique (fun F ↦ hτ_eq F.1 F.2) hτ_cont

/-- Uniqueness of the continuous extension of `finiteRankDet` from `D.finiteRankSet`. -/
theorem det_eq_of_continuous {D : EmbeddedSubalgebra B} (hD : D.IsApproximable)
    {Δ : D.Elem → ℂ} (hΔ_cont : Continuous Δ)
    (hΔ_eq : ∀ F ∈ D.finiteRankSet, Δ F = finiteRankDet F.op) : D.det = Δ := by
  rw [det_eq_dense_extend hD]; exact hD.extend_unique (fun F ↦ hΔ_eq F.1 F.2) hΔ_cont

/-- Continuity of `D.det` on an approximable embedded subalgebra with bounded finite-rank
trace. -/
theorem continuous_det [CompleteSpace B] {D : EmbeddedSubalgebra B} (hD : D.IsApproximable)
    (hbdd : D.HasBoundedFiniteRankTrace) : Continuous D.det := by
  rw [det_eq_dense_extend hD]
  exact hD.continuous_extend (exists_tendsto_finiteRankDet_comap hD hbdd)

/-- Continuity of `D.det` directly from `D.HasContinuousDetExtension`. -/
theorem continuous_det_of_hasContinuousDetExtension {D : EmbeddedSubalgebra B}
    (hD : D.IsApproximable) (hext : D.HasContinuousDetExtension) : Continuous D.det := by
  obtain ⟨Δ, hΔ_cont, hΔ_eq⟩ := hext; rwa [det_eq_of_continuous hD hΔ_cont hΔ_eq]

/-- Agreement of `D.det` with `finiteRankDet` on `D.finiteRankSet`. -/
theorem det_eq_finiteRankDet [CompleteSpace B] {D : EmbeddedSubalgebra B} (hD : D.IsApproximable)
    (hbdd : D.HasBoundedFiniteRankTrace) {F : D.Elem} (hF : F ∈ D.finiteRankSet) :
    D.det F = finiteRankDet F.op := by
  rw [det_eq_dense_extend hD]
  exact hD.isDenseInducing_val.extend_eq' (exists_tendsto_finiteRankDet_comap hD hbdd) ⟨F, hF⟩

/-- Agreement of `D.det` with `finiteRankDet` on `D.finiteRankSet` from
`D.HasContinuousDetExtension`. -/
theorem det_eq_finiteRankDet_of_hasContinuousDetExtension {D : EmbeddedSubalgebra B}
    (hD : D.IsApproximable) (hext : D.HasContinuousDetExtension)
    {F : D.Elem} (hF : F ∈ D.finiteRankSet) : D.det F = finiteRankDet F.op := by
  obtain ⟨Δ, hΔ_cont, hΔ_eq⟩ := hext
  rw [det_eq_of_continuous hD hΔ_cont hΔ_eq]; exact hΔ_eq F hF

/-- Sequential limit formula for `D.trace`: for any approximating sequence `F n ∈ D.finiteRankSet`
converging to `A`, `finiteRankTrace (F n).op → D.trace A`. -/
theorem tendsto_finiteRankTrace_of_tendsto {D : EmbeddedSubalgebra B} (hD : D.IsApproximable)
    (hbdd : D.HasBoundedFiniteRankTrace) {A : D.Elem} {F : ℕ → D.Elem}
    (hF_mem : ∀ n, F n ∈ D.finiteRankSet) (hF_lim : Tendsto F atTop (𝓝 A)) :
    Tendsto (fun n ↦ finiteRankTrace (F n).op) atTop (𝓝 (D.trace A)) :=
  ((continuous_trace hD hbdd).continuousAt.tendsto.comp hF_lim).congr
    fun n ↦ trace_eq_finiteRankTrace hD hbdd (hF_mem n)

/-- Sequential limit formula for `D.det`: for any approximating sequence `F n ∈ D.finiteRankSet`
converging to `A`, `finiteRankDet (F n).op → D.det A`. -/
theorem tendsto_finiteRankDet_of_tendsto [CompleteSpace B] {D : EmbeddedSubalgebra B}
    (hD : D.IsApproximable) (hbdd : D.HasBoundedFiniteRankTrace) {A : D.Elem} {F : ℕ → D.Elem}
    (hF_mem : ∀ n, F n ∈ D.finiteRankSet) (hF_lim : Tendsto F atTop (𝓝 A)) :
    Tendsto (fun n ↦ finiteRankDet (F n).op) atTop (𝓝 (D.det A)) :=
  ((continuous_det hD hbdd).continuousAt.tendsto.comp hF_lim).congr
    fun n ↦ det_eq_finiteRankDet hD hbdd (hF_mem n)

end ExtendedTraceDet
end EmbeddedSubalgebra
end ContinuousLinearMap
