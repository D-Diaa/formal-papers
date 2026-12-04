module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Perfect Symmetric and Hermitian Rank-Spanning Criterion and Eutactic Extreme Duality

This `PaperLib` module develops the Voronoi--Ash--Martinet--Coulangeon--Soulé theory of perfect
symmetric and Hermitian forms via rank-one self-adjoint operators, trace duality, and eutaxy:
`symMatrixSubmodule`, `tracePairing`, `IsTraceNondegenerateOn`, `rankOneOp`, `IsPerfectOn`,
`rankOneAnnihilator`, `rankOneSpan`, `finrank_symMatrixSubmodule` (`n * (n + 1) / 2`),
`voronoi_card_lower_bound`, `cmHermitianSubmodule` (`n ^ 2`), `cmRankOneOp`, `IsCmPerfect`,
`ArchimedeanSignature`, `multiPlaceHermitianSubmodule`, `IsEutacticDual`, `IsWeaklyEutacticDual`,
`eutactic_weights_unique`, `voronoi_perturbation_sign_change`, closed rational realizations (`A₂`,
`A₃`, `2 × 2` Gaussian Hermitian, `ℤ²`), and four hypothesis-sharpness counterexamples.

References: Ash (1977), Martinet (2003), Coulangeon (2001), Soulé (1999). -/

@[expose] public section

open scoped Matrix

namespace Algebra.KTheory.PerfectRankSpan

/-! ### 1. Symmetric Matrices, Trace Pairing, and Frobenius Nondegeneracy -/
/-- The `E`-submodule of symmetric `n × n` matrices `{H : Matrix (Fin n) (Fin n) E | H.IsSymm}`. -/
def symMatrixSubmodule (E : Type*) [CommRing E] (n : ℕ) :
    Submodule E (Matrix (Fin n) (Fin n) E) where
  carrier := {H | H.IsSymm}
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c _ hA := hA.smul c
/-- Membership in `symMatrixSubmodule E n` is equivalent to `Matrix.IsSymm`. -/
@[scoped simp]
theorem mem_symMatrixSubmodule {E : Type*} [CommRing E] {n : ℕ} {H : Matrix (Fin n) (Fin n) E} :
    H ∈ symMatrixSubmodule E n ↔ H.IsSymm := Iff.rfl
/-- The trace bilinear pairing `⟨A, B⟩ = Tr(A B)` on `n × n` matrices over `E`. -/
def tracePairing {E : Type*} [CommRing E] {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) : E :=
  Matrix.trace (A * B)
/-- Symmetry of the trace bilinear pairing: `tracePairing A B = tracePairing B A`. -/
theorem tracePairing_comm {E : Type*} [CommRing E] {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) :
    tracePairing A B = tracePairing B A := Matrix.trace_mul_comm A B
/-- Left evaluation of `tracePairing` at `0` vanishes. -/
@[scoped simp]
theorem tracePairing_zero_left {E : Type*} [CommRing E] {n : ℕ} (B : Matrix (Fin n) (Fin n) E) :
    tracePairing 0 B = 0 := by simp [tracePairing]
/-- Pairing with `1` on the left recovers the matrix trace. -/
@[scoped simp]
theorem tracePairing_one_left {E : Type*} [CommRing E] {n : ℕ} (A : Matrix (Fin n) (Fin n) E) :
    tracePairing 1 A = Matrix.trace A := by simp [tracePairing]
private theorem prs_tracePairing_add_left {E : Type*} [CommRing E] {n : ℕ}
    (A₁ A₂ B : Matrix (Fin n) (Fin n) E) :
    tracePairing (A₁ + A₂) B = tracePairing A₁ B + tracePairing A₂ B := by
  simp [tracePairing, add_mul]
private theorem prs_tracePairing_add_right {E : Type*} [CommRing E] {n : ℕ}
    (A B₁ B₂ : Matrix (Fin n) (Fin n) E) :
    tracePairing A (B₁ + B₂) = tracePairing A B₁ + tracePairing A B₂ := by
  simp [tracePairing, mul_add]
private theorem prs_tracePairing_smul_right {E : Type*} [CommRing E] {n : ℕ}
    (c : E) (A B : Matrix (Fin n) (Fin n) E) :
    tracePairing A (c • B) = c * tracePairing A B := by simp [tracePairing]
private theorem prs_tracePairing_neg_left {E : Type*} [CommRing E] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) E) : tracePairing (-A) B = -tracePairing A B := by
  simp [tracePairing]
private theorem prs_tracePairing_neg_right {E : Type*} [CommRing E] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) E) : tracePairing A (-B) = -tracePairing A B := by
  simp [tracePairing]
private theorem prs_tracePairing_sub_left {E : Type*} [CommRing E] {n : ℕ}
    (A₁ A₂ B : Matrix (Fin n) (Fin n) E) :
    tracePairing (A₁ - A₂) B = tracePairing A₁ B - tracePairing A₂ B := by
  rw [sub_eq_add_neg, prs_tracePairing_add_left, prs_tracePairing_neg_left, sub_eq_add_neg]
/-- Right finite-sum linearity of `tracePairing`. -/
theorem tracePairing_sum_right {E : Type*} [CommRing E] {n : ℕ} {ι : Type*}
    (A : Matrix (Fin n) (Fin n) E) (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) E) :
    tracePairing A (∑ i ∈ s, f i) = ∑ i ∈ s, tracePairing A (f i) := by
  simp [tracePairing, Finset.mul_sum]
/-- Bundled `E`-bilinear form `A, B ↦ Tr(A B)` on `Matrix (Fin n) (Fin n) E`. -/
def traceBilinForm (E : Type*) [CommRing E] (n : ℕ) :
    LinearMap.BilinForm E (Matrix (Fin n) (Fin n) E) where
  toFun A :=
    { toFun := fun B ↦ tracePairing A B
      map_add' := fun _ _ ↦ by simp [tracePairing, mul_add]
      map_smul' := fun _ _ ↦ by simp [tracePairing] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [tracePairing, add_mul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [tracePairing]
/-- `traceBilinForm` is a symmetric bilinear form on `Matrix (Fin n) (Fin n) E`. -/
theorem traceBilinForm_isSymm (E : Type*) [CommRing E] (n : ℕ) : (traceBilinForm E n).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr ⟨fun A B ↦ tracePairing_comm A B⟩
/-- Frobenius sum-of-squares identity on symmetric matrices: `Tr(H²) = ∑ i, ∑ j, H i j ^ 2`. -/
theorem tracePairing_self_eq_sum_sq_of_isSymm {E : Type*} [CommRing E] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) E} (hH : H.IsSymm) :
    tracePairing H H = ∑ i : Fin n, ∑ j : Fin n, H i j ^ 2 := by
  simp only [tracePairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hH.apply i j, sq]
private theorem prs_tracePairing_self_nonneg {E : Type*} [CommRing E] [LinearOrder E]
    [IsStrictOrderedRing E] {n : ℕ} {H : Matrix (Fin n) (Fin n) E} (hH : H.IsSymm) :
    0 ≤ tracePairing H H := by
  rw [tracePairing_self_eq_sum_sq_of_isSymm hH]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (H i j)
/-- Over a strictly ordered commutative ring, `tracePairing H H = 0 ↔ H = 0` for symmetric `H`. -/
theorem tracePairing_self_eq_zero_iff_of_isSymm {E : Type*} [CommRing E] [LinearOrder E]
    [IsStrictOrderedRing E] {n : ℕ} {H : Matrix (Fin n) (Fin n) E} (hH : H.IsSymm) :
    tracePairing H H = 0 ↔ H = 0 := by
  rw [tracePairing_self_eq_sum_sq_of_isSymm hH,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (H i j))]
  simp_rw [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _), Finset.mem_univ, forall_true_left,
    sq_eq_zero_iff]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ by simp [h]⟩
/-- Every nonzero symmetric matrix over a strictly ordered ring satisfies `0 < tracePairing H H`. -/
theorem tracePairing_self_pos_of_isSymm {E : Type*} [CommRing E] [LinearOrder E]
    [IsStrictOrderedRing E] {n : ℕ} {H : Matrix (Fin n) (Fin n) E}
    (hH : H.IsSymm) (hH0 : H ≠ 0) : 0 < tracePairing H H :=
  lt_of_le_of_ne (prs_tracePairing_self_nonneg hH)
    (Ne.symm ((tracePairing_self_eq_zero_iff_of_isSymm hH).not.mpr hH0))
/-- Nondegeneracy of `tracePairing` restricted to a matrix submodule `S`. -/
def IsTraceNondegenerateOn {E : Type*} [CommRing E] {n : ℕ}
    (S : Submodule E (Matrix (Fin n) (Fin n) E)) : Prop :=
  ∀ H ∈ S, (∀ K ∈ S, tracePairing H K = 0) → H = 0
private def prs_restrictedBilin {E : Type*} [CommRing E] {n : ℕ}
    (S : Submodule E (Matrix (Fin n) (Fin n) E)) : LinearMap.BilinForm E S :=
  (traceBilinForm E n).restrict S
private theorem prs_restrictedBilin_isRefl {E : Type*} [CommRing E] {n : ℕ}
    (S : Submodule E (Matrix (Fin n) (Fin n) E)) : (prs_restrictedBilin S).IsRefl :=
  fun u v huv ↦ (tracePairing_comm v.1 u.1).trans huv
private theorem prs_restrictedBilin_nondeg {E : Type*} [CommRing E] {n : ℕ}
    {S : Submodule E (Matrix (Fin n) (Fin n) E)} (h : IsTraceNondegenerateOn S) :
    (prs_restrictedBilin S).Nondegenerate :=
  let hsep : ∀ u : S, (∀ v : S, prs_restrictedBilin S u v = 0) → u = 0 :=
    fun u hu ↦ Subtype.ext (h u.1 u.2 fun K hK ↦ hu ⟨K, hK⟩)
  ⟨hsep, fun v hv ↦ hsep v fun u ↦ (tracePairing_comm v.1 u.1).trans (hv u)⟩
/-- Trace nondegeneracy on `symMatrixSubmodule E n` over any domain with `2 ≠ 0`. -/
theorem isTraceNondegenerateOn_symMatrixSubmodule_of_two_ne_zero {E : Type*} [CommRing E]
    [NoZeroDivisors E] (n : ℕ) (h2 : (2 : E) ≠ 0) :
    IsTraceNondegenerateOn (symMatrixSubmodule E n) := by
  intro H hH hall
  ext i j
  have hK : Matrix.single i j (1 : E) + Matrix.single j i (1 : E) ∈ symMatrixSubmodule E n := by
    rw [mem_symMatrixSubmodule, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_single,
      Matrix.transpose_single, add_comm]
  have htr := hall _ hK
  rw [prs_tracePairing_add_right, tracePairing, tracePairing, Matrix.trace_mul_single,
    Matrix.trace_mul_single, MulOpposite.op_one, one_smul, one_smul, hH.apply i j, ← two_mul] at htr
  exact (mul_eq_zero.mp htr).resolve_left h2
/-- Trace nondegeneracy on any `S ≤ symMatrixSubmodule E n` over a strictly ordered ring. -/
theorem isTraceNondegenerateOn_of_le_symMatrixSubmodule {E : Type*} [CommRing E] [LinearOrder E]
    [IsStrictOrderedRing E] {n : ℕ} {S : Submodule E (Matrix (Fin n) (Fin n) E)}
    (hS : S ≤ symMatrixSubmodule E n) : IsTraceNondegenerateOn S :=
  fun H hH hall ↦ (tracePairing_self_eq_zero_iff_of_isSymm (hS hH)).mp (hall H hH)

/-! ### 2. Rank-One Self-Adjoint Outer-Product Operators -/
/-- The rank-one symmetric outer-product operator `x xᵀ` associated to `x : Fin n → E`. -/
def rankOneOp {E : Type*} [CommRing E] {n : ℕ} (x : Fin n → E) : Matrix (Fin n) (Fin n) E :=
  Matrix.vecMulVec x x
/-- Entrywise formula `(rankOneOp x) i j = x i * x j`. -/
@[scoped simp]
theorem rankOneOp_apply {E : Type*} [CommRing E] {n : ℕ} (x : Fin n → E) (i j : Fin n) :
    rankOneOp x i j = x i * x j := Matrix.vecMulVec_apply x x i j
/-- Every `rankOneOp x` is symmetric and belongs to `symMatrixSubmodule E n`. -/
theorem rankOneOp_mem_symMatrixSubmodule {E : Type*} [CommRing E] {n : ℕ} (x : Fin n → E) :
    rankOneOp x ∈ symMatrixSubmodule E n := Matrix.ext fun _ _ ↦ by simp [mul_comm]
/-- Subtype lift of `rankOneOp x` into `symMatrixSubmodule E n`. -/
def symRankOneOp {E : Type*} [CommRing E] {n : ℕ} (x : Fin n → E) : symMatrixSubmodule E n :=
  ⟨rankOneOp x, rankOneOp_mem_symMatrixSubmodule x⟩
/-- Antipodal invariance `rankOneOp (-x) = rankOneOp x`. -/
@[scoped simp] theorem rankOneOp_neg {E : Type*} [CommRing E] {n : ℕ} (x : Fin n → E) :
    rankOneOp (-x) = rankOneOp x := Matrix.ext fun _ _ ↦ by simp
/-- Quadratic scaling `rankOneOp (c • x) = (c ^ 2) • rankOneOp x`. -/
theorem rankOneOp_smul {E : Type*} [CommRing E] {n : ℕ} (c : E) (x : Fin n → E) :
    rankOneOp (c • x) = (c ^ 2) • rankOneOp x := Matrix.ext fun _ _ ↦ by
  simp only [rankOneOp_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring
/-- Trace identity `Matrix.trace (rankOneOp x) = dotProduct x x`. -/
@[scoped simp] theorem trace_rankOneOp {E : Type*} [CommRing E] {n : ℕ} (x : Fin n → E) :
    Matrix.trace (rankOneOp x) = dotProduct x x := Matrix.trace_vecMulVec x x
/-- Fundamental quadratic evaluation identity `tracePairing A (rankOneOp x) = xᵀ A x`. -/
theorem tracePairing_rankOneOp {E : Type*} [CommRing E] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) E) (x : Fin n → E) :
    tracePairing A (rankOneOp x) = dotProduct x (A.mulVec x) := by
  simp only [tracePairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneOp_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Strict trace positivity and nonvanishing of `rankOneOp x` for `x ≠ 0`. -/
theorem trace_pos_and_rankOneOp_ne_zero {E : Type*} [CommRing E] [LinearOrder E]
    [IsStrictOrderedRing E] {n : ℕ} {x : Fin n → E} (hx : x ≠ 0) :
    0 < Matrix.trace (rankOneOp x) ∧ rankOneOp x ≠ 0 := by
  have hpos : 0 < Matrix.trace (rankOneOp x) := by
    rw [trace_rankOneOp]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
      (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
  exact ⟨hpos, fun h0 ↦ (ne_of_gt hpos) (by simp [h0])⟩

/-! ### 3. Voronoi Perfection, Evaluation Annihilator, Rank-One Span, and Dimension Bounds -/
/-- **Voronoi perfection** of `cfg` on `S`: equal quadratic evaluations on `cfg` force equality. -/
def IsPerfectOn {E : Type*} [CommRing E] {n : ℕ}
    (S : Submodule E (Matrix (Fin n) (Fin n) E)) (cfg : Finset (Fin n → E)) : Prop :=
  ∀ B₁ ∈ S, ∀ B₂ ∈ S,
    (∀ x ∈ cfg, tracePairing B₁ (rankOneOp x) = tracePairing B₂ (rankOneOp x)) → B₁ = B₂
/-- Uniqueness from common minimal value `μ` on `cfg` under `IsPerfectOn S cfg`. -/
theorem eq_of_isPerfectOn_common_eval {E : Type*} [CommRing E] {n : ℕ}
    {S : Submodule E (Matrix (Fin n) (Fin n) E)} {cfg : Finset (Fin n → E)}
    (hperf : IsPerfectOn S cfg) {A B : Matrix (Fin n) (Fin n) E} (hA : A ∈ S) (hB : B ∈ S)
    {μ : E} (hAμ : ∀ x ∈ cfg, tracePairing A (rankOneOp x) = μ)
    (hBμ : ∀ x ∈ cfg, tracePairing B (rankOneOp x) = μ) : A = B :=
  hperf A hA B hB fun x hx ↦ (hAμ x hx).trans (hBμ x hx).symm
/-- Orthogonal evaluation annihilator `{H ∈ S | ∀ x ∈ cfg, tracePairing H (rankOneOp x) = 0}`. -/
def rankOneAnnihilator {E : Type*} [CommRing E] {n : ℕ}
    (S : Submodule E (Matrix (Fin n) (Fin n) E)) (cfg : Finset (Fin n → E)) :
    Submodule E (Matrix (Fin n) (Fin n) E) where
  carrier := {H | H ∈ S ∧ ∀ x ∈ cfg, tracePairing H (rankOneOp x) = 0}
  add_mem' {A B} hA hB := ⟨S.add_mem hA.1 hB.1, fun x hx ↦ by
    simp only [tracePairing, add_mul, Matrix.trace_add]
    rw [show (A * rankOneOp x).trace = 0 from hA.2 x hx,
      show (B * rankOneOp x).trace = 0 from hB.2 x hx, add_zero]⟩
  zero_mem' := ⟨S.zero_mem, fun _ _ ↦ by simp [tracePairing]⟩
  smul_mem' c {A} hA := ⟨S.smul_mem c hA.1, fun x hx ↦ by
    simp only [tracePairing, smul_mul_assoc, Matrix.trace_smul]
    rw [show (A * rankOneOp x).trace = 0 from hA.2 x hx, smul_zero]⟩
/-- `rankOneAnnihilator S cfg` is contained in `S`. -/
theorem rankOneAnnihilator_le {E : Type*} [CommRing E] {n : ℕ}
    (S : Submodule E (Matrix (Fin n) (Fin n) E)) (cfg : Finset (Fin n → E)) :
    rankOneAnnihilator S cfg ≤ S := fun _ hH ↦ hH.1
/-- Intrinsic rank-one span inside `S` generated by `{u : S | ∃ x ∈ cfg, u.1 = rankOneOp x}`. -/
def rankOneSpan {E : Type*} [CommRing E] {n : ℕ}
    (S : Submodule E (Matrix (Fin n) (Fin n) E)) (cfg : Finset (Fin n → E)) : Submodule E S :=
  Submodule.span E {u : S | ∃ x ∈ cfg, u.1 = rankOneOp x}
/-- On `symMatrixSubmodule E n`, `rankOneSpan` is the span of `symRankOneOp '' cfg`. -/
theorem rankOneSpan_symMatrixSubmodule_eq {E : Type*} [CommRing E] {n : ℕ}
    (cfg : Finset (Fin n → E)) : rankOneSpan (symMatrixSubmodule E n) cfg =
      Submodule.span E (symRankOneOp '' (cfg : Set (Fin n → E))) := by
  unfold rankOneSpan
  congr 1
  ext u
  exact ⟨fun ⟨x, hx, hux⟩ ↦ ⟨x, hx, Subtype.ext hux.symm⟩,
    fun ⟨x, hx, hux⟩ ↦ ⟨x, hx, by simp [← hux, symRankOneOp]⟩⟩
/-- **Perfection iff Annihilator Triviality** on any submodule `S` over any `CommRing E`. -/
theorem isPerfectOn_iff_rankOneAnnihilator_eq_bot {E : Type*} [CommRing E] {n : ℕ}
    (S : Submodule E (Matrix (Fin n) (Fin n) E)) (cfg : Finset (Fin n → E)) :
    IsPerfectOn S cfg ↔ rankOneAnnihilator S cfg = ⊥ := by
  rw [Submodule.eq_bot_iff]
  refine ⟨fun hperf H hH ↦ hperf H hH.1 0 S.zero_mem fun x hx ↦
    (hH.2 x hx).trans (tracePairing_zero_left (rankOneOp x)).symm, ?_⟩
  intro hbot B₁ hB₁ B₂ hB₂ heval
  refine sub_eq_zero.mp (hbot (B₁ - B₂) ⟨S.sub_mem hB₁ hB₂, fun x hx ↦ ?_⟩)
  rw [prs_tracePairing_sub_left, heval x hx, sub_self]
/-- **Perfection iff Annihilator Triviality** on `symMatrixSubmodule E n`. -/
theorem isPerfectOn_symMatrixSubmodule_iff_annihilator_eq_bot {E : Type*} [CommRing E] {n : ℕ}
    (cfg : Finset (Fin n → E)) : IsPerfectOn (symMatrixSubmodule E n) cfg ↔
      rankOneAnnihilator (symMatrixSubmodule E n) cfg = ⊥ :=
  isPerfectOn_iff_rankOneAnnihilator_eq_bot (symMatrixSubmodule E n) cfg
private theorem prs_orth_span_eq_top {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {B : LinearMap.BilinForm E V} (hB : B.Nondegenerate) (hR : B.IsRefl)
    (G : Set V) : (∀ u : V, (∀ g ∈ G, B g u = 0) → u = 0) ↔ Submodule.span E G = ⊤ := by
  have horth : (∀ u : V, (∀ g ∈ G, B g u = 0) → u = 0) ↔ B.orthogonal (Submodule.span E G) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    refine ⟨fun h u hu ↦ h u fun g hg ↦ hu g (Submodule.subset_span hg), fun h u hu ↦ h u ?_⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    exact Submodule.span_induction (fun g hg ↦ hu g hg) (by simp)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero])
      (fun _ _ _ ih ↦ by rw [map_smul, LinearMap.smul_apply, ih, smul_zero]) hw
  rw [horth]
  refine ⟨fun hb ↦ ?_, fun ht ↦ ht ▸ LinearMap.BilinForm.orthogonal_top_eq_bot hB⟩
  have h1 := congrArg B.orthogonal hb
  rw [LinearMap.BilinForm.orthogonal_orthogonal hB hR, LinearMap.BilinForm.orthogonal_bot] at h1
  exact h1
/-- **General Perfection iff Full Rank-One Span** on any trace-nondegenerate subspace `S`. -/
theorem isPerfectOn_iff_rankOneSpan_eq_top {E : Type*} [Field E] {n : ℕ}
    {S : Submodule E (Matrix (Fin n) (Fin n) E)} {cfg : Finset (Fin n → E)}
    (hnondeg : IsTraceNondegenerateOn S) (hmem : ∀ x ∈ cfg, rankOneOp x ∈ S) :
    IsPerfectOn S cfg ↔ rankOneSpan S cfg = ⊤ := by
  rw [isPerfectOn_iff_rankOneAnnihilator_eq_bot, Submodule.eq_bot_iff, rankOneSpan,
    ← prs_orth_span_eq_top (prs_restrictedBilin_nondeg hnondeg) (prs_restrictedBilin_isRefl S)]
  refine ⟨fun h u hu ↦ Subtype.ext (h u.1 ⟨u.2, fun x hx ↦ ?_⟩),
    fun h H hH ↦ congrArg Subtype.val (h ⟨H, hH.1⟩ ?_)⟩
  · exact (tracePairing_comm u.1 (rankOneOp x)).trans (hu ⟨rankOneOp x, hmem x hx⟩ ⟨x, hx, rfl⟩)
  · rintro g ⟨x, hx, hg⟩
    exact (congrArg (tracePairing · H) hg).trans ((tracePairing_comm _ H).trans (hH.2 x hx))
/-- When `(2 : E) ≠ 0`, perfection on `symMatrixSubmodule E n` iff `rankOneSpan = ⊤`. -/
theorem isPerfectOn_symMatrix_iff_span_eq_top_of_two_ne_zero {E : Type*}
    [Field E] {n : ℕ} (h2 : (2 : E) ≠ 0) (cfg : Finset (Fin n → E)) :
    IsPerfectOn (symMatrixSubmodule E n) cfg ↔ rankOneSpan (symMatrixSubmodule E n) cfg = ⊤ :=
  isPerfectOn_iff_rankOneSpan_eq_top (isTraceNondegenerateOn_symMatrixSubmodule_of_two_ne_zero n h2)
    fun x _ ↦ rankOneOp_mem_symMatrixSubmodule x
/-- **Voronoi--Ash--Martinet Rank-Spanning Theorem**: perfection iff `rankOneSpan = ⊤`. -/
theorem isPerfectOn_symMatrixSubmodule_iff_rankOneSpan_eq_top {E : Type*} [Field E]
    [LinearOrder E] [IsStrictOrderedRing E] {n : ℕ} (cfg : Finset (Fin n → E)) :
    IsPerfectOn (symMatrixSubmodule E n) cfg ↔ rankOneSpan (symMatrixSubmodule E n) cfg = ⊤ :=
  isPerfectOn_iff_rankOneSpan_eq_top (isTraceNondegenerateOn_of_le_symMatrixSubmodule le_rfl)
    fun x _ ↦ rankOneOp_mem_symMatrixSubmodule x
private def prs_symUpperEquiv (E : Type*) [CommRing E] (n : ℕ) :
    symMatrixSubmodule E n ≃ₗ[E] ({p : Fin n × Fin n // p.1 ≤ p.2} → E) where
  toFun H p := H.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨Matrix.of fun i j ↦
    if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), le_of_not_ge h⟩, by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases hij : i ≤ j
      · by_cases hji : j ≤ i
        · have heq := le_antisymm hij hji
          subst heq
          simp
        · simp [hij, hji]
      · simp [hij, le_of_not_ge hij]⟩
  left_inv H := Subtype.ext (Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    by_cases hij : i ≤ j
    · simp [hij]
    · simp only [hij, ↓reduceDIte]
      exact H.2.apply i j)
  right_inv c := funext fun ⟨⟨i, j⟩, hij⟩ ↦ by simp [Matrix.of_apply, hij]
private theorem prs_card_upperTri (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 ≤ p.2)
  let L : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.2 ≤ p.1)
  have hcardU : Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = U.card :=
    Fintype.card_of_subtype U fun p ↦ by simp [U]
  have hUL_eq : U.card = L.card := Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by simpa [U, L] using hp)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun q hq ↦ ⟨(q.2, q.1), by simpa [U, L] using hq, Prod.ext rfl rfl⟩)
  have hunion : U ∪ L = Finset.univ := Finset.ext fun p ↦ by
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total p.1 p.2
  have hinter_card : (U ∩ L).card = n := by
    have hinter : U ∩ L = Finset.univ.image (fun i : Fin n ↦ (i, i)) := Finset.ext fun p ↦ by
      simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨p.1, le_antisymm h1 h2 ▸ Prod.eta p⟩,
        fun ⟨i, hi⟩ ↦ hi ▸ ⟨le_rfl, le_rfl⟩⟩
    rw [hinter, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]
    exact Finset.card_fin n
  have hsum := Finset.card_union_add_card_inter U L
  have huniv : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by simp
  rw [hunion, hinter_card, ← hUL_eq, huniv] at hsum
  have hmul : n * (n + 1) = n * n + n := by ring
  rw [hcardU]
  omega
/-- Exact dimension formula `Module.finrank E (symMatrixSubmodule E n) = n * (n + 1) / 2`. -/
theorem finrank_symMatrixSubmodule (E : Type*) [Field E] (n : ℕ) :
    Module.finrank E (symMatrixSubmodule E n) = n * (n + 1) / 2 := by
  rw [(prs_symUpperEquiv E n).finrank_eq, Module.finrank_pi, prs_card_upperTri]
/-- Low-rank specializations: `finrank = 3` for `n = 2` and `finrank = 6` for `n = 3`. -/
theorem finrank_symMatrixSubmodule_two_and_three (E : Type*) [Field E] :
    Module.finrank E (symMatrixSubmodule E 2) = 3 ∧
      Module.finrank E (symMatrixSubmodule E 3) = 6 := by
  rw [finrank_symMatrixSubmodule, finrank_symMatrixSubmodule]
  exact ⟨rfl, rfl⟩
/-- Upper bound `Module.finrank E (rankOneSpan (symMatrixSubmodule E n) cfg) ≤ cfg.card`. -/
theorem finrank_rankOneSpan_symMatrixSubmodule_le_card {E : Type*} [Field E] {n : ℕ}
    (cfg : Finset (Fin n → E)) :
    Module.finrank E (rankOneSpan (symMatrixSubmodule E n) cfg) ≤ cfg.card := by
  classical
  rw [rankOneSpan_symMatrixSubmodule_eq]
  have himg : (symRankOneOp '' (cfg : Set (Fin n → E))) = ↑(cfg.image symRankOneOp) := by simp
  rw [himg]
  exact (finrank_span_finset_le_card (R := E) (cfg.image symRankOneOp)).trans Finset.card_image_le
/-- Under `(2 : E) ≠ 0` and perfection, `Module.finrank E (symMatrixSubmodule E n) ≤ cfg.card`. -/
theorem finrank_symMatrixSubmodule_le_card_of_isPerfectOn {E : Type*} [Field E] {n : ℕ}
    (h2 : (2 : E) ≠ 0) {cfg : Finset (Fin n → E)}
    (hperf : IsPerfectOn (symMatrixSubmodule E n) cfg) :
    Module.finrank E (symMatrixSubmodule E n) ≤ cfg.card := by
  have htop := (isPerfectOn_symMatrix_iff_span_eq_top_of_two_ne_zero h2 cfg).mp hperf
  calc Module.finrank E (symMatrixSubmodule E n)
    _ = Module.finrank E (⊤ : Submodule E (symMatrixSubmodule E n)) := (finrank_top E _).symm
    _ = Module.finrank E (rankOneSpan (symMatrixSubmodule E n) cfg) := by rw [htop]
    _ ≤ cfg.card := finrank_rankOneSpan_symMatrixSubmodule_le_card cfg
/-- **Voronoi Cardinality Lower Bound**: `n * (n + 1) / 2 ≤ cfg.card` under perfection. -/
theorem voronoi_card_lower_bound {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    {n : ℕ} {cfg : Finset (Fin n → E)} (hperf : IsPerfectOn (symMatrixSubmodule E n) cfg) :
    n * (n + 1) / 2 ≤ cfg.card := by
  rw [← finrank_symMatrixSubmodule E n]
  exact finrank_symMatrixSubmodule_le_card_of_isPerfectOn (two_ne_zero : (2 : E) ≠ 0) hperf

/-! ### 4. CM Hermitian Realification and Multi-Archimedean Self-Adjoint Spaces -/
/-- Real-block index embedding `i ↦ i` from `Fin n` into `Fin (2 * n)`. -/
def cmRealIdx {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨i.1, by omega⟩
/-- Imaginary-block index embedding `i ↦ n + i` from `Fin n` into `Fin (2 * n)`. -/
def cmImagIdx {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨n + i.1, by omega⟩
private theorem prs_cmReal_inj {n : ℕ} : Function.Injective (cmRealIdx (n := n)) :=
  fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 * n) → ℕ) h)
private theorem prs_cmImag_inj {n : ℕ} : Function.Injective (cmImagIdx (n := n)) :=
  fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg (Fin.val : Fin (2 * n) → ℕ) h))
private theorem prs_cmReal_ne_imag {n : ℕ} (i j : Fin n) : cmRealIdx i ≠ cmImagIdx j := fun h ↦ by
  have hv : i.1 = n + j.1 := congrArg (Fin.val : Fin (2 * n) → ℕ) h
  have hi := i.2
  omega
private theorem prs_sub_lt {n : ℕ} (k : Fin (2 * n)) (hk : ¬k.1 < n) : k.1 - n < n := by
  have hk2 := k.2
  omega
private def prs_isImag {n : ℕ} (k : Fin (2 * n)) : Bool := decide (n ≤ k.1)
private def prs_baseIdx {n : ℕ} (k : Fin (2 * n)) : Fin n :=
  if hk : k.1 < n then ⟨k.1, hk⟩ else ⟨k.1 - n, prs_sub_lt k hk⟩
private theorem prs_isImag_real {n : ℕ} (i : Fin n) : prs_isImag (cmRealIdx i) = false :=
  decide_eq_false (not_le_of_gt i.2)
private theorem prs_isImag_imag {n : ℕ} (i : Fin n) : prs_isImag (cmImagIdx i) = true :=
  decide_eq_true (Nat.le_add_right n i.1)
private theorem prs_baseIdx_real {n : ℕ} (i : Fin n) : prs_baseIdx (cmRealIdx i) = i :=
  Fin.ext (by simp [prs_baseIdx, cmRealIdx, i.2])
private theorem prs_baseIdx_imag {n : ℕ} (i : Fin n) : prs_baseIdx (cmImagIdx i) = i := by
  ext
  have hnot : ¬n + i.1 < n := by omega
  simp only [prs_baseIdx, cmImagIdx, hnot, ↓reduceDIte]
  omega
private theorem prs_fin2n_cases {n : ℕ} (P : Fin (2 * n) → Prop)
    (h0 : ∀ i : Fin n, P (cmRealIdx i)) (h1 : ∀ i : Fin n, P (cmImagIdx i))
    (k : Fin (2 * n)) : P k := by
  by_cases hk : k.1 < n
  · exact (Fin.ext rfl : k = cmRealIdx ⟨k.1, hk⟩) ▸ h0 ⟨k.1, hk⟩
  · have heq : k = cmImagIdx ⟨k.1 - n, prs_sub_lt k hk⟩ := Fin.ext (by
      simp only [cmImagIdx]
      omega)
    exact heq ▸ h1 ⟨k.1 - n, prs_sub_lt k hk⟩
private theorem prs_fin2n_mat_ext {E : Type*} {n : ℕ} {A B : Matrix (Fin (2 * n)) (Fin (2 * n)) E}
    (hrr : ∀ i j, A (cmRealIdx i) (cmRealIdx j) = B (cmRealIdx i) (cmRealIdx j))
    (hri : ∀ i j, A (cmRealIdx i) (cmImagIdx j) = B (cmRealIdx i) (cmImagIdx j))
    (hir : ∀ i j, A (cmImagIdx i) (cmRealIdx j) = B (cmImagIdx i) (cmRealIdx j))
    (hii : ∀ i j, A (cmImagIdx i) (cmImagIdx j) = B (cmImagIdx i) (cmImagIdx j)) : A = B :=
  Matrix.ext fun k l ↦ prs_fin2n_cases (fun k ↦ A k l = B k l)
    (fun i ↦ prs_fin2n_cases (fun l ↦ A (cmRealIdx i) l = B (cmRealIdx i) l) (hrr i) (hri i) l)
    (fun i ↦ prs_fin2n_cases (fun l ↦ A (cmImagIdx i) l = B (cmImagIdx i) l) (hir i) (hii i) l) k
private theorem prs_sum_fin2n {E : Type*} [AddCommMonoid E] {n : ℕ} (f : Fin (2 * n) → E) :
    (∑ k : Fin (2 * n), f k) = (∑ i : Fin n, f (cmRealIdx i)) + (∑ i : Fin n, f (cmImagIdx i)) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim cmRealIdx cmImagIdx
      invFun := fun k ↦
        if hk : k.1 < n then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - n, prs_sub_lt k hk⟩
      left_inv := by
        rintro (i | i)
        · simp [cmRealIdx, i.2]
        · have hnot : ¬n + i.1 < n := by omega
          simp only [Sum.elim_inr, cmImagIdx, hnot, ↓reduceDIte, Sum.inr.injEq]
          exact Fin.ext (Nat.add_sub_cancel_left n i.1)
      right_inv := fun k ↦ by
        by_cases hk : k.1 < n
        · simp only [hk, ↓reduceDIte, Sum.elim_inl]
          exact Fin.ext rfl
        · simp only [hk, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (by
            simp only [cmImagIdx]
            omega) }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  rfl
/-- Realification embedding `(x, y) ↦ [x, y] : Fin (2 * n) → E` of a pair `x + i y`. -/
def cmEmbedVec {E : Type*} {n : ℕ} (x y : Fin n → E) : Fin (2 * n) → E :=
  fun k ↦ if hk : k.1 < n then x ⟨k.1, hk⟩ else
    y ⟨k.1 - n, by
      have hk2 := k.2
      omega⟩
private theorem prs_cmEmbed_real {E : Type*} {n : ℕ} (x y : Fin n → E) (i : Fin n) :
    cmEmbedVec x y (cmRealIdx i) = x i := by simp [cmEmbedVec, cmRealIdx, i.2]
private theorem prs_cmEmbed_imag {E : Type*} {n : ℕ} (x y : Fin n → E) (i : Fin n) :
    cmEmbedVec x y (cmImagIdx i) = y i := by
  have hnot : ¬n + i.1 < n := by omega
  simp only [cmEmbedVec, cmImagIdx, hnot, ↓reduceDIte]
  congr 1
  ext
  simp
/-- Standard `2n × 2n` block complex-structure matrix `J = [[0, -Iₙ], [Iₙ, 0]]`. -/
def cmComplexJ (E : Type*) [CommRing E] (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) E :=
  Matrix.of fun k l ↦ if k.1 + n = l.1 then -1 else if l.1 + n = k.1 then 1 else 0
private theorem prs_add_ne_lt {n a b : ℕ} (hb : b < n) : a + n ≠ b := by omega
private theorem prs_add_ne_lt2 {n a b : ℕ} (hb : b < n) : n + a + n ≠ n + b := by omega
private theorem prs_cmComplexJ_rr {E : Type*} [CommRing E] {n : ℕ} (i j : Fin n) :
    cmComplexJ E n (cmRealIdx i) (cmRealIdx j) = 0 := by
  simp [cmComplexJ, cmRealIdx, prs_add_ne_lt j.2, prs_add_ne_lt i.2]
private theorem prs_cmComplexJ_ii {E : Type*} [CommRing E] {n : ℕ} (i j : Fin n) :
    cmComplexJ E n (cmImagIdx i) (cmImagIdx j) = 0 := by
  simp [cmComplexJ, cmImagIdx, prs_add_ne_lt2 j.2, prs_add_ne_lt2 i.2]
private theorem prs_cmComplexJ_ri {E : Type*} [CommRing E] {n : ℕ} (i j : Fin n) :
    cmComplexJ E n (cmRealIdx i) (cmImagIdx j) = if i = j then -1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [cmComplexJ, cmRealIdx, cmImagIdx, Nat.add_comm i.1 n]
  · have h1 : i.1 + n ≠ n + j.1 := fun h ↦ hij (Fin.ext (by omega))
    simp [cmComplexJ, cmRealIdx, cmImagIdx, h1, prs_add_ne_lt i.2, hij]
private theorem prs_cmComplexJ_ir {E : Type*} [CommRing E] {n : ℕ} (i j : Fin n) :
    cmComplexJ E n (cmImagIdx i) (cmRealIdx j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [cmComplexJ, cmRealIdx, cmImagIdx, prs_add_ne_lt i.2, Nat.add_comm i.1 n]
  · have h2 : j.1 + n ≠ n + i.1 := fun h ↦ hij (Fin.ext (by omega))
    simp [cmComplexJ, cmRealIdx, cmImagIdx, prs_add_ne_lt j.2, h2, hij]
private theorem prs_cmComplexJ_mulVec_real {E : Type*} [CommRing E] {n : ℕ}
    (v : Fin (2 * n) → E) (i : Fin n) :
    (cmComplexJ E n).mulVec v (cmRealIdx i) = -v (cmImagIdx i) := by
  simp [Matrix.mulVec, dotProduct, prs_sum_fin2n, prs_cmComplexJ_rr, prs_cmComplexJ_ri]
private theorem prs_cmComplexJ_mulVec_imag {E : Type*} [CommRing E] {n : ℕ}
    (v : Fin (2 * n) → E) (i : Fin n) :
    (cmComplexJ E n).mulVec v (cmImagIdx i) = v (cmRealIdx i) := by
  simp [Matrix.mulVec, dotProduct, prs_sum_fin2n, prs_cmComplexJ_ir, prs_cmComplexJ_ii]
/-- `cmComplexJ E n` acts on `cmEmbedVec x y` as multiplication by `i`: `(x, y) ↦ (-y, x)`. -/
theorem cmComplexJ_mulVec_embed {E : Type*} [CommRing E] {n : ℕ} (x y : Fin n → E) :
    (cmComplexJ E n).mulVec (cmEmbedVec x y) = cmEmbedVec (-y) x :=
  funext fun k ↦ prs_fin2n_cases
    (fun k ↦ (cmComplexJ E n).mulVec (cmEmbedVec x y) k = cmEmbedVec (-y) x k)
    (fun i ↦ by simp [prs_cmComplexJ_mulVec_real, prs_cmEmbed_real, prs_cmEmbed_imag])
    (fun i ↦ by simp [prs_cmComplexJ_mulVec_imag, prs_cmEmbed_real, prs_cmEmbed_imag]) k
/-- Realification submodule of `n × n` Hermitian matrices inside `2n × 2n` symmetric matrices. -/
def cmHermitianSubmodule (E : Type*) [CommRing E] (n : ℕ) :
    Submodule E (Matrix (Fin (2 * n)) (Fin (2 * n)) E) where
  carrier := {M | M.IsSymm ∧ M * cmComplexJ E n = cmComplexJ E n * M}
  add_mem' {A B} hA hB := ⟨hA.1.add hB.1, by rw [add_mul, mul_add, hA.2, hB.2]⟩
  zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩
  smul_mem' c {A} hA := ⟨hA.1.smul c, by rw [smul_mul_assoc, mul_smul_comm, hA.2]⟩
/-- `cmHermitianSubmodule E n` is contained in `symMatrixSubmodule E (2 * n)`. -/
theorem cmHermitianSubmodule_le_sym {E : Type*} [CommRing E] (n : ℕ) :
    cmHermitianSubmodule E n ≤ symMatrixSubmodule E (2 * n) := fun _ hM ↦ hM.1
private theorem prs_J_mul_rr {E : Type*} [CommRing E] {n : ℕ}
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) E) (k : Fin (2 * n)) (j : Fin n) :
    (M * cmComplexJ E n) k (cmRealIdx j) = M k (cmImagIdx j) := by
  simp [Matrix.mul_apply, prs_sum_fin2n, prs_cmComplexJ_rr, prs_cmComplexJ_ir]
private theorem prs_J_mul_ri {E : Type*} [CommRing E] {n : ℕ}
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) E) (k : Fin (2 * n)) (j : Fin n) :
    (M * cmComplexJ E n) k (cmImagIdx j) = -M k (cmRealIdx j) := by
  simp [Matrix.mul_apply, prs_sum_fin2n, prs_cmComplexJ_ri, prs_cmComplexJ_ii]
private theorem prs_J_mul_lr {E : Type*} [CommRing E] {n : ℕ}
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) E) (i : Fin n) (l : Fin (2 * n)) :
    (cmComplexJ E n * M) (cmRealIdx i) l = -M (cmImagIdx i) l := by
  simp [Matrix.mul_apply, prs_sum_fin2n, prs_cmComplexJ_rr, prs_cmComplexJ_ri]
private theorem prs_J_mul_li {E : Type*} [CommRing E] {n : ℕ}
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) E) (i : Fin n) (l : Fin (2 * n)) :
    (cmComplexJ E n * M) (cmImagIdx i) l = M (cmRealIdx i) l := by
  simp [Matrix.mul_apply, prs_sum_fin2n, prs_cmComplexJ_ir, prs_cmComplexJ_ii]
/-- `cmComplexJ E n` squares to `-1`. -/
theorem cmComplexJ_mul_self (E : Type*) [CommRing E] (n : ℕ) :
    cmComplexJ E n * cmComplexJ E n = -1 :=
  prs_fin2n_mat_ext
    (fun i j ↦ by
      rw [prs_J_mul_rr, prs_cmComplexJ_ri]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, prs_cmReal_inj.ne hij])
    (fun i j ↦ by
      rw [prs_J_mul_ri, prs_cmComplexJ_rr]
      simp [prs_cmReal_ne_imag i j])
    (fun i j ↦ by
      rw [prs_J_mul_rr, prs_cmComplexJ_ii]
      simp [(prs_cmReal_ne_imag j i).symm])
    (fun i j ↦ by
      rw [prs_J_mul_ri, prs_cmComplexJ_ir]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, prs_cmImag_inj.ne hij])
/-- CM rank-one Hermitian operator encoding `x xᵀ + y yᵀ` and skew `x yᵀ - y xᵀ`. -/
def cmRankOneOp {E : Type*} [CommRing E] {n : ℕ} (x y : Fin n → E) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) E :=
  rankOneOp (cmEmbedVec x y) + rankOneOp (cmEmbedVec (-y) x)
/-- Real-real and real-imaginary block formulas for `cmRankOneOp x y`. -/
theorem cmRankOneOp_blocks {E : Type*} [CommRing E] {n : ℕ} (x y : Fin n → E) (i j : Fin n) :
    cmRankOneOp x y (cmRealIdx i) (cmRealIdx j) = x i * x j + y i * y j ∧
      cmRankOneOp x y (cmRealIdx i) (cmImagIdx j) = x i * y j - y i * x j := by
  refine ⟨by simp [cmRankOneOp, prs_cmEmbed_real], ?_⟩
  simp only [cmRankOneOp, Matrix.add_apply, rankOneOp_apply, prs_cmEmbed_real, prs_cmEmbed_imag,
    Pi.neg_apply]
  ring
/-- `cmRankOneOp x y` belongs to `cmHermitianSubmodule E n`. -/
theorem cmRankOneOp_mem_cmHermitianSubmodule {E : Type*} [CommRing E] {n : ℕ}
    (x y : Fin n → E) : cmRankOneOp x y ∈ cmHermitianSubmodule E n := by
  refine ⟨(rankOneOp_mem_symMatrixSubmodule _).add (rankOneOp_mem_symMatrixSubmodule _),
    prs_fin2n_mat_ext (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)⟩
  · rw [prs_J_mul_rr, prs_J_mul_lr]
    simp only [cmRankOneOp, Matrix.add_apply, rankOneOp_apply, prs_cmEmbed_real, prs_cmEmbed_imag,
      Pi.neg_apply]
    ring
  · rw [prs_J_mul_ri, prs_J_mul_lr]
    simp only [cmRankOneOp, Matrix.add_apply, rankOneOp_apply, prs_cmEmbed_real, prs_cmEmbed_imag,
      Pi.neg_apply]
    ring
  · rw [prs_J_mul_rr, prs_J_mul_li]
    simp only [cmRankOneOp, Matrix.add_apply, rankOneOp_apply, prs_cmEmbed_real, prs_cmEmbed_imag,
      Pi.neg_apply]
    ring
  · rw [prs_J_mul_ri, prs_J_mul_li]
    simp only [cmRankOneOp, Matrix.add_apply, rankOneOp_apply, prs_cmEmbed_real, prs_cmEmbed_imag,
      Pi.neg_apply]
    ring
/-- Quadratic evaluation identity for `cmRankOneOp x y` against `M ∈ cmHermitianSubmodule E n`. -/
theorem tracePairing_cmRankOneOp {E : Type*} [CommRing E] {n : ℕ}
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) E} (hM : M ∈ cmHermitianSubmodule E n)
    (x y : Fin n → E) : tracePairing M (cmRankOneOp x y) =
      2 * dotProduct (cmEmbedVec x y) (M.mulVec (cmEmbedVec x y)) := by
  rw [cmRankOneOp, prs_tracePairing_add_right, tracePairing_rankOneOp, tracePairing_rankOneOp,
    ← cmComplexJ_mulVec_embed]
  set u := cmEmbedVec x y
  set J := cmComplexJ E n
  have hJorth : ∀ a b : Fin (2 * n) → E, dotProduct (J.mulVec a) (J.mulVec b) = dotProduct a b := by
    intro a b
    simp only [J, dotProduct, prs_sum_fin2n, prs_cmComplexJ_mulVec_real,
      prs_cmComplexJ_mulVec_imag, neg_mul_neg]
    exact add_comm _ _
  have hrot : dotProduct (J.mulVec u) (M.mulVec (J.mulVec u)) = dotProduct u (M.mulVec u) := by
    rw [Matrix.mulVec_mulVec, hM.2, ← Matrix.mulVec_mulVec]
    exact hJorth u (M.mulVec u)
  rw [hrot]
  ring
private def prs_cmExtractMat {E : Type*} [Add E] {n : ℕ}
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) E) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j ↦ M (cmRealIdx i) (cmRealIdx j) + M (cmImagIdx i) (cmRealIdx j)
private def prs_cmBuildMat {E : Type*} [Field E] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) E) : Matrix (Fin (2 * n)) (Fin (2 * n)) E :=
  Matrix.of fun k l ↦
    let i := prs_baseIdx k
    let j := prs_baseIdx l
    match prs_isImag k, prs_isImag l with
    | false, false => (2⁻¹ : E) * (X i j + X j i)
    | true, true => (2⁻¹ : E) * (X i j + X j i)
    | true, false => (2⁻¹ : E) * (X i j - X j i)
    | false, true => -((2⁻¹ : E) * (X i j - X j i))
private theorem prs_half_cancel {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) (a b : E) :
    (2⁻¹ : E) * (a + b + (a + -b)) = a ∧ (2⁻¹ : E) * (a + b - (a + -b)) = b := by
  have h2inv : (2⁻¹ : E) * 2 = 1 := inv_mul_cancel₀ h2
  exact ⟨(by ring : (2⁻¹ : E) * (a + b + (a + -b)) = ((2⁻¹ : E) * 2) * a).trans (by simp [h2inv]),
    (by ring : (2⁻¹ : E) * (a + b - (a + -b)) = ((2⁻¹ : E) * 2) * b).trans (by simp [h2inv])⟩
private def prs_cmHermitianEquiv {E : Type*} [Field E] (n : ℕ) (h2 : (2 : E) ≠ 0) :
    cmHermitianSubmodule E n ≃ₗ[E] Matrix (Fin n) (Fin n) E where
  toFun M := prs_cmExtractMat M.1
  map_add' _ _ := Matrix.ext fun _ _ ↦ by
    simp only [prs_cmExtractMat, Matrix.add_apply, Matrix.of_apply, Submodule.coe_add]
    ring
  map_smul' _ _ := Matrix.ext fun _ _ ↦ by
    simp only [prs_cmExtractMat, Matrix.smul_apply, Matrix.of_apply, Submodule.coe_smul,
      RingHom.id_apply, smul_eq_mul]
    ring
  invFun X := ⟨prs_cmBuildMat X,
    ⟨prs_fin2n_mat_ext
      (fun _ _ ↦ by
        simp only [prs_cmBuildMat, Matrix.transpose_apply, Matrix.of_apply,
          prs_isImag_real, prs_baseIdx_real]
        ring)
      (fun _ _ ↦ by
        simp only [prs_cmBuildMat, Matrix.transpose_apply, Matrix.of_apply,
          prs_isImag_real, prs_isImag_imag, prs_baseIdx_real, prs_baseIdx_imag]
        ring)
      (fun _ _ ↦ by
        simp only [prs_cmBuildMat, Matrix.transpose_apply, Matrix.of_apply,
          prs_isImag_real, prs_isImag_imag, prs_baseIdx_real, prs_baseIdx_imag]
        ring)
      (fun _ _ ↦ by
        simp only [prs_cmBuildMat, Matrix.transpose_apply, Matrix.of_apply,
          prs_isImag_imag, prs_baseIdx_imag]
        ring),
     prs_fin2n_mat_ext
      (fun _ _ ↦ by
        rw [prs_J_mul_rr, prs_J_mul_lr]
        simp [prs_cmBuildMat, prs_isImag_real, prs_isImag_imag, prs_baseIdx_real, prs_baseIdx_imag])
      (fun _ _ ↦ by
        rw [prs_J_mul_ri, prs_J_mul_lr]
        simp [prs_cmBuildMat, prs_isImag_real, prs_isImag_imag, prs_baseIdx_real, prs_baseIdx_imag])
      (fun _ _ ↦ by
        rw [prs_J_mul_rr, prs_J_mul_li]
        simp [prs_cmBuildMat, prs_isImag_real, prs_isImag_imag, prs_baseIdx_real, prs_baseIdx_imag])
      (fun _ _ ↦ by
        rw [prs_J_mul_ri, prs_J_mul_li]
        simp [prs_cmBuildMat, prs_isImag_real, prs_isImag_imag,
          prs_baseIdx_real, prs_baseIdx_imag])⟩⟩
  left_inv M := by
    have h11 : ∀ u v, M.1 (cmImagIdx u) (cmImagIdx v) = M.1 (cmRealIdx u) (cmRealIdx v) := by
      intro u v
      have h := congrFun (congrFun M.2.2 (cmImagIdx u)) (cmRealIdx v)
      rwa [prs_J_mul_rr, prs_J_mul_li] at h
    have h01 : ∀ u v, M.1 (cmRealIdx u) (cmImagIdx v) = -M.1 (cmImagIdx u) (cmRealIdx v) := by
      intro u v
      have h := congrFun (congrFun M.2.2 (cmRealIdx u)) (cmRealIdx v)
      rwa [prs_J_mul_rr, prs_J_mul_lr] at h
    have hAsym : ∀ u v, M.1 (cmRealIdx v) (cmRealIdx u) = M.1 (cmRealIdx u) (cmRealIdx v) :=
      fun u v ↦ M.2.1.apply (cmRealIdx u) (cmRealIdx v)
    have hBskew : ∀ u v, M.1 (cmImagIdx v) (cmRealIdx u) = -M.1 (cmImagIdx u) (cmRealIdx v) :=
      fun u v ↦ (M.2.1.apply (cmRealIdx u) (cmImagIdx v)).trans (h01 u v)
    refine Subtype.ext (prs_fin2n_mat_ext (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
      (fun i j ↦ ?_))
    · simp only [prs_cmBuildMat, prs_cmExtractMat, Matrix.of_apply, prs_isImag_real,
        prs_baseIdx_real, hAsym i j, hBskew i j]
      exact (prs_half_cancel h2 _ _).1
    · simp only [prs_cmBuildMat, prs_cmExtractMat, Matrix.of_apply, prs_isImag_real,
        prs_isImag_imag, prs_baseIdx_real, prs_baseIdx_imag, hAsym i j, hBskew i j, h01 i j]
      exact congrArg Neg.neg (prs_half_cancel h2 _ _).2
    · simp only [prs_cmBuildMat, prs_cmExtractMat, Matrix.of_apply, prs_isImag_real,
        prs_isImag_imag, prs_baseIdx_real, prs_baseIdx_imag, hAsym i j, hBskew i j]
      exact (prs_half_cancel h2 _ _).2
    · simp only [prs_cmBuildMat, prs_cmExtractMat, Matrix.of_apply, prs_isImag_imag,
        prs_baseIdx_imag, hAsym i j, hBskew i j, h11 i j]
      exact (prs_half_cancel h2 _ _).1
  right_inv X := Matrix.ext fun i j ↦ by
    have h2inv : (2⁻¹ : E) * 2 = 1 := inv_mul_cancel₀ h2
    simp only [prs_cmExtractMat, prs_cmBuildMat, Matrix.of_apply, prs_isImag_real,
      prs_isImag_imag, prs_baseIdx_real, prs_baseIdx_imag]
    exact (by ring : (2⁻¹ : E) * (X i j + X j i) + (2⁻¹ : E) * (X i j - X j i) =
      ((2⁻¹ : E) * 2) * X i j).trans (by simp [h2inv])
/-- Exact dimension formula `Module.finrank E (cmHermitianSubmodule E n) = n ^ 2` when `2 ≠ 0`. -/
theorem finrank_cmHermitianSubmodule {E : Type*} [Field E] (n : ℕ) (h2 : (2 : E) ≠ 0) :
    Module.finrank E (cmHermitianSubmodule E n) = n ^ 2 := by
  rw [(prs_cmHermitianEquiv n h2).finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one, sq]
/-- CM Hermitian perfection for a finite configuration `cfg` of pairs `(x, y)`. -/
def IsCmPerfect (E : Type*) [CommRing E] {n : ℕ}
    (cfg : Finset ((Fin n → E) × (Fin n → E))) : Prop :=
  ∀ M₁ ∈ cmHermitianSubmodule E n, ∀ M₂ ∈ cmHermitianSubmodule E n,
    (∀ z ∈ cfg, tracePairing M₁ (cmRankOneOp z.1 z.2) =
      tracePairing M₂ (cmRankOneOp z.1 z.2)) → M₁ = M₂
/-- Submodule of `cmHermitianSubmodule E n` spanned by `{cmRankOneOp z.1 z.2 | z ∈ cfg}`. -/
def cmRankOneSpan (E : Type*) [CommRing E] {n : ℕ}
    (cfg : Finset ((Fin n → E) × (Fin n → E))) : Submodule E (cmHermitianSubmodule E n) :=
  Submodule.span E ((fun z : (Fin n → E) × (Fin n → E) ↦
    (⟨cmRankOneOp z.1 z.2, cmRankOneOp_mem_cmHermitianSubmodule z.1 z.2⟩ :
      cmHermitianSubmodule E n)) '' (cfg : Set ((Fin n → E) × (Fin n → E))))
/-- Over a strictly ordered field, CM perfection is equivalent to `cmRankOneSpan E cfg = ⊤`. -/
theorem isCmPerfect_iff_cmRankOneSpan_eq_top {E : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] {n : ℕ} (cfg : Finset ((Fin n → E) × (Fin n → E))) :
    IsCmPerfect E cfg ↔ cmRankOneSpan E cfg = ⊤ := by
  let S := cmHermitianSubmodule E n
  rw [cmRankOneSpan, ← prs_orth_span_eq_top
    (prs_restrictedBilin_nondeg (isTraceNondegenerateOn_of_le_symMatrixSubmodule
      (cmHermitianSubmodule_le_sym n))) (prs_restrictedBilin_isRefl S)]
  refine ⟨fun hperf u hu ↦ Subtype.ext (hperf u.1 u.2 0 S.zero_mem fun z hz ↦ ?_),
    fun h M₁ hM₁ M₂ hM₂ heval ↦ sub_eq_zero.mp (congrArg Subtype.val
      (h ⟨M₁ - M₂, S.sub_mem hM₁ hM₂⟩ ?_))⟩
  · have h0 : tracePairing (cmRankOneOp z.1 z.2) u.1 = 0 :=
      hu ⟨cmRankOneOp z.1 z.2, cmRankOneOp_mem_cmHermitianSubmodule z.1 z.2⟩ ⟨z, hz, rfl⟩
    exact (tracePairing_comm u.1 _).trans (h0.trans (tracePairing_zero_left _).symm)
  · rintro _ ⟨z, hz, rfl⟩
    change tracePairing (cmRankOneOp z.1 z.2) (M₁ - M₂) = 0
    rw [tracePairing_comm, prs_tracePairing_sub_left, heval z hz, sub_self]
/-- Cardinality lower bound `n ^ 2 ≤ cfg.card` for CM-perfect configurations. -/
theorem cm_voronoi_card_lower_bound {E : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] {n : ℕ} {cfg : Finset ((Fin n → E) × (Fin n → E))}
    (hperf : IsCmPerfect E cfg) : n ^ 2 ≤ cfg.card := by
  classical
  have htop := (isCmPerfect_iff_cmRankOneSpan_eq_top cfg).mp hperf
  rw [← finrank_cmHermitianSubmodule n (two_ne_zero : (2 : E) ≠ 0),
    ← finrank_top E (cmHermitianSubmodule E n), ← htop, cmRankOneSpan]
  let f : (Fin n → E) × (Fin n → E) → cmHermitianSubmodule E n :=
    fun z ↦ ⟨cmRankOneOp z.1 z.2, cmRankOneOp_mem_cmHermitianSubmodule z.1 z.2⟩
  have himg : f '' (cfg : Set ((Fin n → E) × (Fin n → E))) = ↑(cfg.image f) := by simp
  rw [himg]
  exact (finrank_span_finset_le_card (R := E) (cfg.image f)).trans Finset.card_image_le
/-- Pure-data archimedean place signature `(r₁, r₂)` of an algebraic number field. -/
structure ArchimedeanSignature where
  /-- Number `r₁` of real archimedean places. -/
  realPlaces : ℕ
  /-- Number `r₂` of complex archimedean places. -/
  complexPlaces : ℕ
/-- Degree `r₁ + 2 * r₂` associated to an `ArchimedeanSignature`. -/
def archimedeanDegree (sig : ArchimedeanSignature) : ℕ := sig.realPlaces + 2 * sig.complexPlaces
/-- Multi-place self-adjoint submodule with `r₁` symmetric and `r₂` CM Hermitian blocks. -/
def multiPlaceHermitianSubmodule (E : Type*) [CommRing E] (sig : ArchimedeanSignature) (n : ℕ) :
    Submodule E ((Fin sig.realPlaces → Matrix (Fin n) (Fin n) E) ×
      (Fin sig.complexPlaces → Matrix (Fin (2 * n)) (Fin (2 * n)) E)) :=
  Submodule.prod (Submodule.pi Set.univ fun _ ↦ symMatrixSubmodule E n)
    (Submodule.pi Set.univ fun _ ↦ cmHermitianSubmodule E n)
private def prs_multiPlaceEquiv (E : Type*) [CommRing E] (sig : ArchimedeanSignature) (n : ℕ) :
    multiPlaceHermitianSubmodule E sig n ≃ₗ[E] (Fin sig.realPlaces → symMatrixSubmodule E n) ×
        (Fin sig.complexPlaces → cmHermitianSubmodule E n) where
  toFun P := (fun v ↦ ⟨P.1.1 v, P.2.1 v trivial⟩, fun w ↦ ⟨P.1.2 w, P.2.2 w trivial⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Q := ⟨(fun v ↦ (Q.1 v).1, fun w ↦ (Q.2 w).1), ⟨fun v _ ↦ (Q.1 v).2, fun w _ ↦ (Q.2 w).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Dimension `r₁ * (n * (n + 1) / 2) + r₂ * n ^ 2` for `multiPlaceHermitianSubmodule`. -/
theorem finrank_multiPlaceHermitianSubmodule {E : Type*} [Field E] (sig : ArchimedeanSignature)
    (n : ℕ) (h2 : (2 : E) ≠ 0) : Module.finrank E (multiPlaceHermitianSubmodule E sig n) =
      sig.realPlaces * (n * (n + 1) / 2) + sig.complexPlaces * n ^ 2 := by
  rw [(prs_multiPlaceEquiv E sig n).finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype]
  simp [finrank_symMatrixSubmodule, finrank_cmHermitianSubmodule n h2]
/-- Multi-place trace bilinear pairing summing `tracePairing` across all `r₁ + r₂` places. -/
def multiPlaceTracePairing {E : Type*} [CommRing E] {sig : ArchimedeanSignature} {n : ℕ}
    (P Q : (Fin sig.realPlaces → Matrix (Fin n) (Fin n) E) ×
      (Fin sig.complexPlaces → Matrix (Fin (2 * n)) (Fin (2 * n)) E)) : E :=
  (∑ v : Fin sig.realPlaces, tracePairing (P.1 v) (Q.1 v)) +
    (∑ w : Fin sig.complexPlaces, tracePairing (P.2 w) (Q.2 w))
/-- Symmetry of `multiPlaceTracePairing`. -/
theorem multiPlaceTracePairing_comm {E : Type*} [CommRing E] {sig : ArchimedeanSignature} {n : ℕ}
    (P Q : (Fin sig.realPlaces → Matrix (Fin n) (Fin n) E) ×
      (Fin sig.complexPlaces → Matrix (Fin (2 * n)) (Fin (2 * n)) E)) :
    multiPlaceTracePairing P Q = multiPlaceTracePairing Q P :=
  congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ ↦ tracePairing_comm (P.1 v) (Q.1 v))
    (Finset.sum_congr rfl fun w _ ↦ tracePairing_comm (P.2 w) (Q.2 w))
/-- Multi-place rank-one self-adjoint operator associated to an embedded archimedean tuple `z`. -/
def multiPlaceRankOneOp {E : Type*} [CommRing E] {sig : ArchimedeanSignature} {n : ℕ}
    (z : (Fin sig.realPlaces → Fin n → E) × (Fin sig.complexPlaces → (Fin n → E) × (Fin n → E))) :
    (Fin sig.realPlaces → Matrix (Fin n) (Fin n) E) ×
      (Fin sig.complexPlaces → Matrix (Fin (2 * n)) (Fin (2 * n)) E) :=
  (fun v ↦ rankOneOp (z.1 v), fun w ↦ cmRankOneOp (z.2 w).1 (z.2 w).2)
/-- Every `multiPlaceRankOneOp z` belongs to `multiPlaceHermitianSubmodule E sig n`. -/
theorem multiPlaceRankOneOp_mem {E : Type*} [CommRing E] {sig : ArchimedeanSignature} {n : ℕ}
    (z : (Fin sig.realPlaces → Fin n → E) × (Fin sig.complexPlaces → (Fin n → E) × (Fin n → E))) :
    multiPlaceRankOneOp z ∈ multiPlaceHermitianSubmodule E sig n :=
  ⟨fun v _ ↦ rankOneOp_mem_symMatrixSubmodule (z.1 v),
    fun w _ ↦ cmRankOneOp_mem_cmHermitianSubmodule (z.2 w).1 (z.2 w).2⟩
/-- Coulangeon--Soulé perfection on `multiPlaceHermitianSubmodule E sig n`. -/
def IsMultiPlacePerfect (E : Type*) [CommRing E] (sig : ArchimedeanSignature) (n : ℕ)
    (cfg : Finset ((Fin sig.realPlaces → Fin n → E) ×
      (Fin sig.complexPlaces → (Fin n → E) × (Fin n → E)))) : Prop :=
  ∀ P₁ ∈ multiPlaceHermitianSubmodule E sig n, ∀ P₂ ∈ multiPlaceHermitianSubmodule E sig n,
    (∀ z ∈ cfg, multiPlaceTracePairing P₁ (multiPlaceRankOneOp z) =
      multiPlaceTracePairing P₂ (multiPlaceRankOneOp z)) → P₁ = P₂
/-- Multi-place rank-one span inside `multiPlaceHermitianSubmodule E sig n`. -/
def multiPlaceRankOneSpan (E : Type*) [CommRing E] (sig : ArchimedeanSignature) (n : ℕ)
    (cfg : Finset ((Fin sig.realPlaces → Fin n → E) ×
      (Fin sig.complexPlaces → (Fin n → E) × (Fin n → E)))) :
    Submodule E (multiPlaceHermitianSubmodule E sig n) :=
  Submodule.span E ((fun z ↦ (⟨multiPlaceRankOneOp z, multiPlaceRankOneOp_mem z⟩ :
    multiPlaceHermitianSubmodule E sig n)) '' ↑cfg)
private def prs_multiPlaceBilin {E : Type*} [CommRing E] (sig : ArchimedeanSignature) (n : ℕ) :
    LinearMap.BilinForm E (multiPlaceHermitianSubmodule E sig n) where
  toFun u :=
    { toFun := fun v ↦ multiPlaceTracePairing u.1 v.1
      map_add' := fun _ _ ↦ by
        simp only [multiPlaceTracePairing, Submodule.coe_add, Prod.fst_add, Prod.snd_add,
          Pi.add_apply, prs_tracePairing_add_right, Finset.sum_add_distrib]
        ring
      map_smul' := fun _ _ ↦ by
        simp only [multiPlaceTracePairing, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd,
          Pi.smul_apply, prs_tracePairing_smul_right, ← Finset.mul_sum, RingHom.id_apply,
          smul_eq_mul]
        ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, multiPlaceTracePairing,
      Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, prs_tracePairing_add_left,
      Finset.sum_add_distrib]
    ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, multiPlaceTracePairing,
      Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, tracePairing, smul_mul_assoc,
      Matrix.trace_smul, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring
/-- **Coulangeon--Soulé Rank-Spanning Theorem**: `IsMultiPlacePerfect ↔ multiPlaceRankOneSpan = ⊤`.
-/
theorem isMultiPlacePerfect_iff_span_eq_top {E : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] (sig : ArchimedeanSignature) (n : ℕ)
    (cfg : Finset ((Fin sig.realPlaces → Fin n → E) ×
      (Fin sig.complexPlaces → (Fin n → E) × (Fin n → E)))) :
    IsMultiPlacePerfect E sig n cfg ↔ multiPlaceRankOneSpan E sig n cfg = ⊤ := by
  let M := multiPlaceHermitianSubmodule E sig n
  let B := prs_multiPlaceBilin (E := E) sig n
  have hR : B.IsRefl := fun u v huv ↦ (multiPlaceTracePairing_comm v.1 u.1).trans huv
  have hsep : ∀ u : M, (∀ v : M, B u v = 0) → u = 0 := fun u hu ↦ by
    have hself : multiPlaceTracePairing u.1 u.1 = 0 := hu u
    have h1_nn : ∀ v, 0 ≤ tracePairing (u.1.1 v) (u.1.1 v) :=
      fun v ↦ prs_tracePairing_self_nonneg (u.2.1 v trivial)
    have h2_nn : ∀ w, 0 ≤ tracePairing (u.1.2 w) (u.1.2 w) :=
      fun w ↦ prs_tracePairing_self_nonneg (u.2.2 w trivial).1
    have hs1 := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦ h1_nn v
    have hs2 := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) ↦ h2_nn w
    unfold multiPlaceTracePairing at hself
    have hz1 : (∑ v, tracePairing (u.1.1 v) (u.1.1 v)) = 0 := by linarith
    have hz2 : (∑ w, tracePairing (u.1.2 w) (u.1.2 w)) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ h1_nn v)] at hz1
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ h2_nn w)] at hz2
    exact Subtype.ext (Prod.ext
      (funext fun v ↦ (tracePairing_self_eq_zero_iff_of_isSymm (u.2.1 v trivial)).mp
        (hz1 v (Finset.mem_univ v)))
      (funext fun w ↦ (tracePairing_self_eq_zero_iff_of_isSymm (u.2.2 w trivial).1).mp
        (hz2 w (Finset.mem_univ w))))
  have hB : B.Nondegenerate :=
    ⟨hsep, fun v hv ↦ hsep v fun u ↦ (multiPlaceTracePairing_comm v.1 u.1).trans (hv u)⟩
  rw [multiPlaceRankOneSpan, ← prs_orth_span_eq_top hB hR]
  refine ⟨fun hperf u hu ↦ Subtype.ext (hperf u.1 u.2 0 M.zero_mem fun z hz ↦ ?_),
    fun h P₁ hP₁ P₂ hP₂ heval ↦ sub_eq_zero.mp (congrArg Subtype.val
      (h ⟨P₁ - P₂, M.sub_mem hP₁ hP₂⟩ ?_))⟩
  · have h0 : multiPlaceTracePairing (multiPlaceRankOneOp z) u.1 = 0 :=
      hu ⟨multiPlaceRankOneOp z, multiPlaceRankOneOp_mem z⟩ ⟨z, hz, rfl⟩
    have hz0 : multiPlaceTracePairing (0 : M).1 (multiPlaceRankOneOp z) = 0 := by
      simp [multiPlaceTracePairing]
    exact (multiPlaceTracePairing_comm u.1 _).trans (h0.trans hz0.symm)
  · rintro _ ⟨z, hz, rfl⟩
    change multiPlaceTracePairing (multiPlaceRankOneOp z) (P₁ - P₂) = 0
    rw [multiPlaceTracePairing_comm]
    have hsub : multiPlaceTracePairing (P₁ - P₂) (multiPlaceRankOneOp z) =
        multiPlaceTracePairing P₁ (multiPlaceRankOneOp z) -
          multiPlaceTracePairing P₂ (multiPlaceRankOneOp z) := by
      simp only [multiPlaceTracePairing, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
        prs_tracePairing_sub_left, Finset.sum_sub_distrib]
      ring
    rw [hsub, heval z hz, sub_self]

/-! ### 5. Ash--Voronoi Eutaxy, Coefficient Uniqueness, and Extreme Perturbation Obstruction -/
/-- **Strict eutaxy** of `dualA` on `cfg` with positive `weights`. -/
def IsEutacticDual {E : Type*} [CommRing E] [PartialOrder E] {n : ℕ}
    (dualA : Matrix (Fin n) (Fin n) E) (cfg : Finset (Fin n → E))
    (weights : (Fin n → E) → E) : Prop :=
  (∀ x ∈ cfg, 0 < weights x) ∧ dualA = ∑ x ∈ cfg, weights x • rankOneOp x
/-- **Weak eutaxy** of `dualA` on `cfg` with nonnegative `weights`. -/
def IsWeaklyEutacticDual {E : Type*} [CommRing E] [PartialOrder E] {n : ℕ}
    (dualA : Matrix (Fin n) (Fin n) E) (cfg : Finset (Fin n → E))
    (weights : (Fin n → E) → E) : Prop :=
  (∀ x ∈ cfg, 0 ≤ weights x) ∧ dualA = ∑ x ∈ cfg, weights x • rankOneOp x
/-- Every strictly eutactic decomposition is weakly eutactic. -/
theorem isWeaklyEutacticDual_of_isEutacticDual {E : Type*} [CommRing E] [PartialOrder E] {n : ℕ}
    {dualA : Matrix (Fin n) (Fin n) E} {cfg : Finset (Fin n → E)}
    {weights : (Fin n → E) → E} (h : IsEutacticDual dualA cfg weights) :
    IsWeaklyEutacticDual dualA cfg weights := ⟨fun x hx ↦ le_of_lt (h.1 x hx), h.2⟩
/-- Every weakly eutactic dual matrix belongs to `symMatrixSubmodule E n`. -/
theorem mem_symMatrixSubmodule_of_isWeaklyEutacticDual {E : Type*} [CommRing E] [PartialOrder E]
    {n : ℕ} {dualA : Matrix (Fin n) (Fin n) E} {cfg : Finset (Fin n → E)}
    {weights : (Fin n → E) → E} (h : IsWeaklyEutacticDual dualA cfg weights) :
    dualA ∈ symMatrixSubmodule E n :=
  h.2 ▸ Submodule.sum_mem _ fun x _ ↦
    (symMatrixSubmodule E n).smul_mem (weights x) (rankOneOp_mem_symMatrixSubmodule x)
/-- Expansion of `tracePairing H dualA` along a weakly eutactic decomposition. -/
theorem tracePairing_of_isWeaklyEutacticDual {E : Type*} [CommRing E] [PartialOrder E] {n : ℕ}
    {dualA : Matrix (Fin n) (Fin n) E} {cfg : Finset (Fin n → E)}
    {weights : (Fin n → E) → E} (h : IsWeaklyEutacticDual dualA cfg weights)
    (H : Matrix (Fin n) (Fin n) E) :
    tracePairing H dualA = ∑ x ∈ cfg, weights x * tracePairing H (rankOneOp x) := by
  rw [h.2, tracePairing_sum_right]
  exact Finset.sum_congr rfl fun x _ ↦ prs_tracePairing_smul_right (weights x) H (rankOneOp x)
/-- **Trace-sum scaling identity**: `μ * (∑ x ∈ cfg, weights x) = n`. -/
theorem eutactic_weights_sum_mul_min {E : Type*} [CommRing E] [PartialOrder E] {n : ℕ}
    {A dualA : Matrix (Fin n) (Fin n) E} {cfg : Finset (Fin n → E)}
    {weights : (Fin n → E) → E} {μ : E} (heut : IsWeaklyEutacticDual dualA cfg weights)
    (hmin : ∀ x ∈ cfg, tracePairing A (rankOneOp x) = μ)
    (htr : tracePairing A dualA = (n : E)) : μ * (∑ x ∈ cfg, weights x) = (n : E) := by
  rw [← htr, tracePairing_of_isWeaklyEutacticDual heut A, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [hmin x hx, mul_comm]
/-- Inverse-dual specialization of trace-sum scaling when `A * dualA = 1`. -/
theorem eutactic_weights_sum_of_mul_eq_one {E : Type*} [CommRing E] [PartialOrder E] {n : ℕ}
    {A dualA : Matrix (Fin n) (Fin n) E} {cfg : Finset (Fin n → E)}
    {weights : (Fin n → E) → E} {μ : E} (heut : IsEutacticDual dualA cfg weights)
    (hmin : ∀ x ∈ cfg, tracePairing A (rankOneOp x) = μ) (hinv : A * dualA = 1) :
    μ * (∑ x ∈ cfg, weights x) = (n : E) := by
  refine eutactic_weights_sum_mul_min (isWeaklyEutacticDual_of_isEutacticDual heut) hmin ?_
  rw [tracePairing, hinv, Matrix.trace_one, Fintype.card_fin]
/-- **Uniqueness of Eutaxy Coefficients** under linear independence of `x ↦ rankOneOp x`. -/
theorem eutactic_weights_unique {E : Type*} [CommRing E] [PartialOrder E] {n : ℕ}
    {dualA : Matrix (Fin n) (Fin n) E} {cfg : Finset (Fin n → E)} {w₁ w₂ : (Fin n → E) → E}
    (hw₁ : IsWeaklyEutacticDual dualA cfg w₁) (hw₂ : IsWeaklyEutacticDual dualA cfg w₂)
    (hlin : LinearIndependent E (fun x : cfg ↦ rankOneOp x.1)) : ∀ x ∈ cfg, w₁ x = w₂ x := by
  have hsum : (∑ x : cfg, (w₁ x.1 - w₂ x.1) • rankOneOp x.1) = 0 := by
    rw [Finset.sum_coe_sort cfg (fun x ↦ (w₁ x - w₂ x) • rankOneOp x)]
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, ← hw₁.2, ← hw₂.2, sub_self]
  have hall := Fintype.linearIndependent_iff.mp hlin (fun x : cfg ↦ w₁ x.1 - w₂ x.1) hsum
  exact fun x hx ↦ sub_eq_zero.mp (hall ⟨x, hx⟩)
/-- Perfection at minimal cardinality `n * (n + 1) / 2` forces rank-one linear independence. -/
theorem linearIndependent_rankOneOp_of_isPerfectOn_card_eq {E : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] {n : ℕ} {cfg : Finset (Fin n → E)}
    (hperf : IsPerfectOn (symMatrixSubmodule E n) cfg) (hcard : cfg.card = n * (n + 1) / 2) :
    LinearIndependent E (fun x : cfg ↦ rankOneOp x.1) := by
  have htop := (isPerfectOn_symMatrixSubmodule_iff_rankOneSpan_eq_top cfg).mp hperf
  let φ : (cfg → E) →ₗ[E] symMatrixSubmodule E n :=
    { toFun := fun g ↦ ∑ x : cfg, g x • symRankOneOp x.1
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    refine le_antisymm le_top ?_
    rw [← htop, rankOneSpan_symMatrixSubmodule_eq, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    classical
    exact ⟨Pi.single ⟨x, hx⟩ 1, by simp [φ, Pi.single_apply]⟩
  have hdim : Module.finrank E (cfg → E) = Module.finrank E (symMatrixSubmodule E n) := by
    rw [Module.finrank_pi, Fintype.card_coe, hcard, finrank_symMatrixSubmodule]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  have hli_sub : LinearIndependent E (fun x : cfg ↦ symRankOneOp x.1) :=
    Fintype.linearIndependent_iff.mpr fun g hg ↦ congrFun (hinj (by simpa [φ] using hg))
  exact hli_sub.map' (symMatrixSubmodule E n).subtype (Submodule.ker_subtype _)
/-- **Voronoi--Ash Perturbation Obstruction**: nonzero trace-zero `H ∈ S` is `< 0` on `cfg`. -/
theorem voronoi_perturbation_exists_neg {E : Type*} [CommRing E] [LinearOrder E]
    [IsStrictOrderedRing E] {n : ℕ} {S : Submodule E (Matrix (Fin n) (Fin n) E)}
    {cfg : Finset (Fin n → E)} {dualA : Matrix (Fin n) (Fin n) E} {weights : (Fin n → E) → E}
    (hperf : IsPerfectOn S cfg) (heut : IsEutacticDual dualA cfg weights)
    {H : Matrix (Fin n) (Fin n) E} (hH : H ∈ S) (hH0 : H ≠ 0) (htr : tracePairing dualA H = 0) :
    ∃ x ∈ cfg, tracePairing H (rankOneOp x) < 0 := by
  by_contra hall
  push Not at hall
  have hexp := tracePairing_of_isWeaklyEutacticDual (isWeaklyEutacticDual_of_isEutacticDual heut) H
  rw [tracePairing_comm, hexp] at htr
  have hterm_nn : ∀ x ∈ cfg, 0 ≤ weights x * tracePairing H (rankOneOp x) :=
    fun x hx ↦ mul_nonneg (le_of_lt (heut.1 x hx)) (hall x hx)
  rw [Finset.sum_eq_zero_iff_of_nonneg hterm_nn] at htr
  have hann : H ∈ rankOneAnnihilator S cfg :=
    ⟨hH, fun x hx ↦ (mul_eq_zero.mp (htr x hx)).resolve_left (ne_of_gt (heut.1 x hx))⟩
  have hbot := (isPerfectOn_iff_rankOneAnnihilator_eq_bot S cfg).mp hperf
  rw [hbot] at hann
  exact hH0 hann
/-- **Voronoi--Ash Perturbation Sign-Change Theorem** on nonzero `dualA`-orthogonal `H ∈ S`. -/
theorem voronoi_perturbation_sign_change {E : Type*} [CommRing E] [LinearOrder E]
    [IsStrictOrderedRing E] {n : ℕ} {S : Submodule E (Matrix (Fin n) (Fin n) E)}
    {cfg : Finset (Fin n → E)} {dualA : Matrix (Fin n) (Fin n) E} {weights : (Fin n → E) → E}
    (hperf : IsPerfectOn S cfg) (heut : IsEutacticDual dualA cfg weights)
    {H : Matrix (Fin n) (Fin n) E} (hH : H ∈ S) (hH0 : H ≠ 0) (htr : tracePairing dualA H = 0) :
    (∃ x ∈ cfg, tracePairing H (rankOneOp x) < 0) ∧
      (∃ y ∈ cfg, 0 < tracePairing H (rankOneOp y)) := by
  refine ⟨voronoi_perturbation_exists_neg hperf heut hH hH0 htr, ?_⟩
  have htr_neg : tracePairing dualA (-H) = 0 := by rw [prs_tracePairing_neg_right, htr, neg_zero]
  obtain ⟨y, hy, hneg⟩ :=
    voronoi_perturbation_exists_neg hperf heut (S.neg_mem hH) (neg_ne_zero.mpr hH0) htr_neg
  rw [prs_tracePairing_neg_left, neg_lt_zero] at hneg
  exact ⟨y, hy, hneg⟩
/-- Well-roundedness predicate: the vectors in `cfg` span the ambient module `Fin n → E`. -/
def IsFullSpanVecCfg {E : Type*} [CommRing E] {n : ℕ} (cfg : Finset (Fin n → E)) : Prop :=
  Submodule.span E (cfg : Set (Fin n → E)) = ⊤

/-! ### 6. Closed Rational Ground Realizations (`A₂`, `A₃`, Gaussian CM, `ℤ²`) -/
private theorem prs_ne_at {n : ℕ} {u v : Fin n → ℚ} (k : Fin n) (h : u k ≠ v k) : u ≠ v :=
  fun huv ↦ h (congrFun huv k)
private theorem prs_fin2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases i
  · interval_cases j
    · exact h00
    · exact h01
  · interval_cases j
    · exact h10
    · exact h11
private theorem prs_fin2_eq_zero {α : Type*} [Zero α] {A : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = 0) (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) (h11 : A 1 1 = 0) : A = 0 :=
  prs_fin2_ext h00 h01 h10 h11
private theorem prs_fin3_ext {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases i
  · interval_cases j
    · exact h00
    · exact h01
    · exact h02
  · interval_cases j
    · exact h10
    · exact h11
    · exact h12
  · interval_cases j
    · exact h20
    · exact h21
    · exact h22
private theorem prs_fin3_eq_zero {α : Type*} [Zero α] {A : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = 0) (h01 : A 0 1 = 0) (h02 : A 0 2 = 0)
    (h10 : A 1 0 = 0) (h11 : A 1 1 = 0) (h12 : A 1 2 = 0)
    (h20 : A 2 0 = 0) (h21 : A 2 1 = 0) (h22 : A 2 2 = 0) : A = 0 :=
  prs_fin3_ext h00 h01 h02 h10 h11 h12 h20 h21 h22
private theorem prs_sum_triple {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {u v w : α} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (f : α → β) :
    (∑ x ∈ ({u, v, w} : Finset α), f x) = f u + f v + f w := by
  have hu : u ∉ ({v, w} : Finset α) := by simp [huv, huw]
  rw [Finset.sum_insert hu, Finset.sum_pair hvw, add_assoc]
private theorem prs_hex_ne : (![1, 0] : Fin 2 → ℚ) ≠ ![0, 1] ∧ (![1, 0] : Fin 2 → ℚ) ≠ ![1, -1] ∧
      (![0, 1] : Fin 2 → ℚ) ≠ ![1, -1] :=
  ⟨prs_ne_at 0 (by norm_num), prs_ne_at 1 (by norm_num), prs_ne_at 0 (by norm_num)⟩
/-- Minimal root configuration `{![1, 0], ![0, 1], ![1, -1]}` of the hexagonal `A₂` lattice. -/
def hexMinCfg2 : Finset (Fin 2 → ℚ) := {![1, 0], ![0, 1], ![1, -1]}
/-- `hexMinCfg2` has exact cardinality `3 = 2 * (2 + 1) / 2`. -/
theorem hexMinCfg2_card : hexMinCfg2.card = 3 := by
  rcases prs_hex_ne with ⟨h01, h02, h12⟩
  simp [hexMinCfg2, h01, h02, h12]
/-- Gram matrix `[[2, 1], [1, 2]]` of the hexagonal `A₂` root lattice over `ℚ`. -/
def hexForm2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 2 else 1
/-- Inverse dual Gram matrix `[[2/3, -1/3], [-1/3, 2/3]]` of `hexForm2`. -/
def hexDualForm2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 2 / 3 else -(1 / 3)
/-- Uniform eutaxy weight function `x ↦ 1 / 3` for `hexMinCfg2`. -/
def hexWeights2 : (Fin 2 → ℚ) → ℚ := fun _ ↦ 1 / 3
/-- `hexForm2` is symmetric and inverse to `hexDualForm2`. -/
theorem hexForm2_symm_and_mul_dual :
    hexForm2 ∈ symMatrixSubmodule ℚ 2 ∧ hexForm2 * hexDualForm2 = 1 :=
  ⟨prs_fin2_ext rfl rfl rfl rfl, prs_fin2_ext
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two, hexForm2, hexDualForm2])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two, hexForm2, hexDualForm2])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two, hexForm2, hexDualForm2])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two, hexForm2, hexDualForm2])⟩
/-- Every vector in `hexMinCfg2` has quadratic norm `2` under `hexForm2`. -/
theorem hexForm2_eval_hexMinCfg2 {x : Fin 2 → ℚ} (hx : x ∈ hexMinCfg2) :
    tracePairing hexForm2 (rankOneOp x) = 2 := by
  simp only [hexMinCfg2, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hexForm2]
  · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hexForm2]
  · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hexForm2]
/-- **Perfection of the Hexagonal `A₂` Root Configuration** on `symMatrixSubmodule ℚ 2`. -/
theorem isPerfectOn_hexMinCfg2 : IsPerfectOn (symMatrixSubmodule ℚ 2) hexMinCfg2 := by
  rw [isPerfectOn_symMatrixSubmodule_iff_annihilator_eq_bot, Submodule.eq_bot_iff]
  rintro H ⟨hsym, hann⟩
  have h0 := hann ![1, 0] (by simp [hexMinCfg2])
  have h1 := hann ![0, 1] (by simp [hexMinCfg2])
  have h2 := hann ![1, -1] (by simp [hexMinCfg2])
  norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h0 h1 h2
  have hs01 : H 1 0 = H 0 1 := hsym.apply 0 1
  exact prs_fin2_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
/-- Full rank-one span `rankOneSpan (symMatrixSubmodule ℚ 2) hexMinCfg2 = ⊤`. -/
theorem rankOneSpan_hexMinCfg2_eq_top : rankOneSpan (symMatrixSubmodule ℚ 2) hexMinCfg2 = ⊤ :=
  (isPerfectOn_symMatrixSubmodule_iff_rankOneSpan_eq_top hexMinCfg2).mp isPerfectOn_hexMinCfg2
/-- **Eutaxy of the Hexagonal `A₂` Dual Form** with uniform positive weights `1 / 3`. -/
theorem isEutacticDual_hexDualForm2 : IsEutacticDual hexDualForm2 hexMinCfg2 hexWeights2 := by
  refine ⟨fun _ _ ↦ by norm_num [hexWeights2], ?_⟩
  rcases prs_hex_ne with ⟨h01, h02, h12⟩
  rw [hexMinCfg2, prs_sum_triple h01 h02 h12]
  exact prs_fin2_ext (by norm_num [hexDualForm2, hexWeights2])
    (by norm_num [hexDualForm2, hexWeights2]) (by norm_num [hexDualForm2, hexWeights2])
    (by norm_num [hexDualForm2, hexWeights2])
/-- `hexMinCfg2` is well-rounded over `ℚ`. -/
theorem isWellRoundedCfg_hexMinCfg2 : IsFullSpanVecCfg hexMinCfg2 := by
  rw [IsFullSpanVecCfg, Submodule.eq_top_iff']
  intro v
  have hv : v = v 0 • (![1, 0] : Fin 2 → ℚ) + v 1 • (![0, 1] : Fin 2 → ℚ) := by
    ext ⟨i, hi⟩
    interval_cases i
    · simp
    · simp
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [hexMinCfg2])))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [hexMinCfg2])))
/-- Six-element minimal configuration of the `A₃` face-centered cubic root lattice over `ℚ`. -/
def fccMinCfg3 : Finset (Fin 3 → ℚ) :=
  {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, -1, 0], ![1, 0, -1], ![0, 1, -1]}
/-- Gram matrix `I₃ + J₃ = [[2, 1, 1], [1, 2, 1], [1, 1, 2]]` of `A₃`. -/
def fccForm3 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦ if i = j then 2 else 1
/-- Inverse dual Gram matrix `I₃ - (1/4) J₃` of `fccForm3`. -/
def fccDualForm3 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦ if i = j then 3 / 4 else -(1 / 4)
/-- Uniform eutaxy weight function `x ↦ 1 / 4` for `fccMinCfg3`. -/
def fccWeights3 : (Fin 3 → ℚ) → ℚ := fun _ ↦ 1 / 4
/-- `fccForm3` and `fccDualForm3` are mutually inverse, and all `x ∈ fccMinCfg3` have norm `2`. -/
theorem fccForm3_mul_dual_and_eval : fccForm3 * fccDualForm3 = 1 ∧
    (∀ x ∈ fccMinCfg3, tracePairing fccForm3 (rankOneOp x) = 2) := by
  refine ⟨prs_fin3_ext (by norm_num [Matrix.mul_apply, Fin.sum_univ_three, fccForm3, fccDualForm3])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_three, fccForm3, fccDualForm3])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_three, fccForm3, fccDualForm3])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_three, fccForm3, fccDualForm3])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_three, fccForm3, fccDualForm3])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_three, fccForm3, fccDualForm3])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_three, fccForm3, fccDualForm3])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_three, fccForm3, fccDualForm3])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_three, fccForm3, fccDualForm3]), fun x hx ↦ ?_⟩
  simp only [fccMinCfg3, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_three, fccForm3]
  · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_three, fccForm3]
  · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_three, fccForm3]
  · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_three, fccForm3]
  · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_three, fccForm3]
  · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_three, fccForm3]
/-- **Perfection of the `A₃` Root Configuration** on `symMatrixSubmodule ℚ 3`. -/
theorem isPerfectOn_fccMinCfg3 : IsPerfectOn (symMatrixSubmodule ℚ 3) fccMinCfg3 := by
  rw [isPerfectOn_symMatrixSubmodule_iff_annihilator_eq_bot, Submodule.eq_bot_iff]
  rintro H ⟨hsym, hann⟩
  have h0 := hann ![1, 0, 0] (by simp [fccMinCfg3])
  have h1 := hann ![0, 1, 0] (by simp [fccMinCfg3])
  have h2 := hann ![0, 0, 1] (by simp [fccMinCfg3])
  have h3 := hann ![1, -1, 0] (by simp [fccMinCfg3])
  have h4 := hann ![1, 0, -1] (by simp [fccMinCfg3])
  have h5 := hann ![0, 1, -1] (by simp [fccMinCfg3])
  norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    at h0 h1 h2 h3 h4 h5
  have hs10 := hsym.apply 0 1
  have hs20 := hsym.apply 0 2
  have hs21 := hsym.apply 1 2
  exact prs_fin3_eq_zero (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
/-- **Eutaxy of the `A₃` Dual Form** with uniform positive weights `1 / 4`. -/
theorem isEutacticDual_fccDualForm3 : IsEutacticDual fccDualForm3 fccMinCfg3 fccWeights3 := by
  refine ⟨fun _ _ ↦ by norm_num [fccWeights3], ?_⟩
  have hm0 : (![1, 0, 0] : Fin 3 → ℚ) ∉
      ({![0, 1, 0], ![0, 0, 1], ![1, -1, 0], ![1, 0, -1], ![0, 1, -1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨prs_ne_at 0 (by norm_num), prs_ne_at 0 (by norm_num), prs_ne_at 1 (by norm_num),
      prs_ne_at 2 (by norm_num), prs_ne_at 0 (by norm_num)⟩
  have hm1 : (![0, 1, 0] : Fin 3 → ℚ) ∉
      ({![0, 0, 1], ![1, -1, 0], ![1, 0, -1], ![0, 1, -1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨prs_ne_at 1 (by norm_num), prs_ne_at 0 (by norm_num), prs_ne_at 0 (by norm_num),
      prs_ne_at 2 (by norm_num)⟩
  have hm2 : (![0, 0, 1] : Fin 3 → ℚ) ∉
      ({![1, -1, 0], ![1, 0, -1], ![0, 1, -1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨prs_ne_at 0 (by norm_num), prs_ne_at 0 (by norm_num), prs_ne_at 1 (by norm_num)⟩
  rw [fccMinCfg3, Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
    prs_sum_triple (prs_ne_at 1 (by norm_num)) (prs_ne_at 0 (by norm_num))
      (prs_ne_at 0 (by norm_num))]
  exact prs_fin3_ext
    (by norm_num [fccDualForm3, fccWeights3]) (by norm_num [fccDualForm3, fccWeights3])
    (by norm_num [fccDualForm3, fccWeights3]) (by norm_num [fccDualForm3, fccWeights3])
    (by norm_num [fccDualForm3, fccWeights3]) (by norm_num [fccDualForm3, fccWeights3])
    (by norm_num [fccDualForm3, fccWeights3]) (by norm_num [fccDualForm3, fccWeights3])
    (by norm_num [fccDualForm3, fccWeights3])
/-- Four-element configuration spanning the `4`-dimensional `2 × 2` Gaussian Hermitian space. -/
def gaussMinCfg2 : Finset ((Fin 2 → ℚ) × (Fin 2 → ℚ)) :=
  {(![1, 0], ![0, 0]), (![0, 1], ![0, 0]), (![1, 1], ![0, 0]), (![1, 0], ![0, 1])}
/-- **CM Perfection of `gaussMinCfg2`** on the `4`-dimensional `cmHermitianSubmodule ℚ 2`. -/
theorem isCmPerfect_gaussMinCfg2 : IsCmPerfect ℚ gaussMinCfg2 := by
  intro M₁ hM₁ M₂ hM₂ heval
  set H := M₁ - M₂
  have hmem : H ∈ cmHermitianSubmodule ℚ 2 := (cmHermitianSubmodule ℚ 2).sub_mem hM₁ hM₂
  have hann : ∀ z ∈ gaussMinCfg2, tracePairing H (cmRankOneOp z.1 z.2) = 0 := fun z hz ↦ by
    rw [prs_tracePairing_sub_left, heval z hz, sub_self]
  have h0 := hann (![1, 0], ![0, 0]) (by simp [gaussMinCfg2])
  have h1 := hann (![0, 1], ![0, 0]) (by simp [gaussMinCfg2])
  have h2 := hann (![1, 1], ![0, 0]) (by simp [gaussMinCfg2])
  have h3 := hann (![1, 0], ![0, 1]) (by simp [gaussMinCfg2])
  rw [tracePairing_cmRankOneOp hmem] at h0 h1 h2 h3
  simp only [dotProduct, Matrix.mulVec, prs_sum_fin2n, Fin.sum_univ_two, prs_cmEmbed_real,
    prs_cmEmbed_imag] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have hs10 := hmem.1.apply (cmRealIdx 0) (cmRealIdx 1)
  have hs30 := hmem.1.apply (cmRealIdx 0) (cmImagIdx 1)
  have hc11 : H (cmImagIdx 1) (cmImagIdx 1) = H (cmRealIdx 1) (cmRealIdx 1) := by
    have h := congrFun (congrFun hmem.2 (cmImagIdx 1)) (cmRealIdx 1)
    rwa [prs_J_mul_rr, prs_J_mul_li] at h
  have hBskew : ∀ u v : Fin 2, H (cmImagIdx v) (cmRealIdx u) = -H (cmImagIdx u) (cmRealIdx v) := by
    intro u v
    have h := congrFun (congrFun hmem.2 (cmRealIdx u)) (cmRealIdx v)
    rw [prs_J_mul_rr, prs_J_mul_lr] at h
    exact (hmem.1.apply (cmRealIdx u) (cmImagIdx v)).trans h
  have hb00 := hBskew 0 0
  have hb11 := hBskew 1 1
  have hb01 := hBskew 1 0
  have hX : prs_cmExtractMat H = 0 := prs_fin2_eq_zero
    (by
      simp only [prs_cmExtractMat, Matrix.of_apply]
      linarith)
    (by
      simp only [prs_cmExtractMat, Matrix.of_apply]
      linarith)
    (by
      simp only [prs_cmExtractMat, Matrix.of_apply]
      linarith)
    (by
      simp only [prs_cmExtractMat, Matrix.of_apply]
      linarith)
  have heq : (⟨H, hmem⟩ : cmHermitianSubmodule ℚ 2) = 0 :=
    (prs_cmHermitianEquiv 2 (by norm_num : (2 : ℚ) ≠ 0)).map_eq_zero_iff.mp hX
  exact sub_eq_zero.mp (congrArg Subtype.val heq)
/-- Rational place signature `(r₁, r₂) = (1, 0)`. -/
def rationalSignature : ArchimedeanSignature := { realPlaces := 1, complexPlaces := 0 }
/-- Imaginary-quadratic (Gaussian) place signature `(r₁, r₂) = (0, 1)`. -/
def gaussianSignature : ArchimedeanSignature := { realPlaces := 0, complexPlaces := 1 }
/-- Mixed cubic field signature `(r₁, r₂) = (1, 1)` of degree `3`. -/
def mixedCubicSignature : ArchimedeanSignature := { realPlaces := 1, complexPlaces := 1 }
/-- Exact archimedean degree and rank-`2` Hermitian dimensions for `(1,0)`, `(0,1)`, `(1,1)`. -/
theorem signature_degrees_and_dims : archimedeanDegree mixedCubicSignature = 3 ∧
      Module.finrank ℚ (multiPlaceHermitianSubmodule ℚ rationalSignature 2) = 3 ∧
      Module.finrank ℚ (multiPlaceHermitianSubmodule ℚ gaussianSignature 2) = 4 ∧
      Module.finrank ℚ (multiPlaceHermitianSubmodule ℚ mixedCubicSignature 2) = 7 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [finrank_multiPlaceHermitianSubmodule _ _ (by norm_num)]
    rfl
  · rw [finrank_multiPlaceHermitianSubmodule _ _ (by norm_num)]
    rfl
  · rw [finrank_multiPlaceHermitianSubmodule _ _ (by norm_num)]
    rfl
/-- Concrete multi-place configuration on `rationalSignature` lifting `hexMinCfg2`. -/
def rationalHexMultiCfg2 : Finset ((Fin rationalSignature.realPlaces → Fin 2 → ℚ) ×
      (Fin rationalSignature.complexPlaces → (Fin 2 → ℚ) × (Fin 2 → ℚ))) :=
  hexMinCfg2.image (fun x ↦ (fun _ ↦ x, fun w ↦ nomatch w))
/-- Multi-place perfection of `rationalHexMultiCfg2` on `rationalSignature`. -/
theorem isMultiPlacePerfect_rationalHexMultiCfg2 :
    IsMultiPlacePerfect ℚ rationalSignature 2 rationalHexMultiCfg2 := by
  intro P₁ hP₁ P₂ hP₂ heval
  let i0 : Fin rationalSignature.realPlaces := ⟨0, by decide⟩
  have huniq : ∀ v : Fin rationalSignature.realPlaces, v = i0 := fun v ↦ Fin.ext (by
    have hv2 : v.1 < 1 := v.2
    have hi0 : i0.1 = 0 := rfl
    omega)
  have heq0 : P₁.1 i0 = P₂.1 i0 := by
    refine isPerfectOn_hexMinCfg2 (P₁.1 i0) (hP₁.1 i0 trivial) (P₂.1 i0) (hP₂.1 i0 trivial) ?_
    intro x hx
    let z0 : (Fin rationalSignature.realPlaces → Fin 2 → ℚ) ×
        (Fin rationalSignature.complexPlaces → (Fin 2 → ℚ) × (Fin 2 → ℚ)) :=
      (fun _ ↦ x, fun w ↦ nomatch w)
    have h := heval z0 (Finset.mem_image_of_mem _ hx)
    have hs : ∀ M : Fin rationalSignature.realPlaces → Matrix (Fin 2) (Fin 2) ℚ,
        (∑ v, tracePairing (M v) (rankOneOp x)) = tracePairing (M i0) (rankOneOp x) := fun M ↦
      Finset.sum_eq_single i0 (fun v _ hv ↦ absurd (huniq v) hv)
        (fun habs ↦ absurd (Finset.mem_univ i0) habs)
    have hsc : ∀ N : Fin rationalSignature.complexPlaces → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℚ,
        (∑ w, tracePairing (N w) (cmRankOneOp (z0.2 w).1 (z0.2 w).2)) = 0 :=
      fun _ ↦ Finset.sum_eq_zero fun w _ ↦ nomatch w
    unfold multiPlaceTracePairing multiPlaceRankOneOp at h
    dsimp only [z0] at h
    rw [hs P₁.1, hs P₂.1, hsc P₁.2, hsc P₂.2, add_zero, add_zero] at h
    exact h
  exact Prod.ext (funext fun v ↦ (huniq v).symm ▸ heq0) (funext fun w ↦ nomatch w)
/-- Minimal configuration `{![1, 0], ![0, 1]}` of the standard `ℤ²` cubic lattice over `ℚ`. -/
def z2MinCfg2 : Finset (Fin 2 → ℚ) := {![1, 0], ![0, 1]}
/-- Constant-one eutaxy weight function `x ↦ 1` for `z2MinCfg2`. -/
def z2Weights2 : (Fin 2 → ℚ) → ℚ := fun _ ↦ 1
/-- Off-diagonal symmetric matrix `[[0, 1], [1, 0]]` witnessing the imperfection of `ℤ²`. -/
def offDiagSym2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 0 else 1

/-! ### 7. Four Explicit Hypothesis-Sharpness Counterexamples -/
/-- `offDiagSym2` is a nonzero element of `rankOneAnnihilator (symMatrixSubmodule ℚ 2) z2MinCfg2`.
-/
theorem offDiagSym2_mem_annihilator_z2 :
    offDiagSym2 ∈ rankOneAnnihilator (symMatrixSubmodule ℚ 2) z2MinCfg2 ∧ offDiagSym2 ≠ 0 := by
  refine ⟨⟨prs_fin2_ext rfl rfl rfl rfl, fun x hx ↦ ?_⟩, fun h0 ↦ ?_⟩
  · simp only [z2MinCfg2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_two, offDiagSym2]
    · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_two, offDiagSym2]
  · have h01 := congrFun (congrFun h0 0) 1
    norm_num [offDiagSym2] at h01
/-- **Sharpness 1**: `z2MinCfg2` is well-rounded and eutactic for `1`, yet not perfect. -/
theorem sharpness_wellRounded_eutactic_not_perfect : IsFullSpanVecCfg z2MinCfg2 ∧
      IsEutacticDual (1 : Matrix (Fin 2) (Fin 2) ℚ) z2MinCfg2 z2Weights2 ∧
      Module.finrank ℚ (rankOneSpan (symMatrixSubmodule ℚ 2) z2MinCfg2) ≤ 2 ∧
      ¬IsPerfectOn (symMatrixSubmodule ℚ 2) z2MinCfg2 := by
  refine ⟨?_, ⟨fun _ _ ↦ by norm_num [z2Weights2], ?_⟩, ?_, ?_⟩
  · rw [IsFullSpanVecCfg, Submodule.eq_top_iff']
    intro v
    have hv : v = v 0 • (![1, 0] : Fin 2 → ℚ) + v 1 • (![0, 1] : Fin 2 → ℚ) := by
      ext ⟨i, hi⟩
      interval_cases i
      · simp
      · simp
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [z2MinCfg2])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [z2MinCfg2])))
  · rw [z2MinCfg2, Finset.sum_pair prs_hex_ne.1]
    exact prs_fin2_ext (by norm_num [z2Weights2]) (by norm_num [z2Weights2])
      (by norm_num [z2Weights2]) (by norm_num [z2Weights2])
  · refine (finrank_rankOneSpan_symMatrixSubmodule_le_card z2MinCfg2).trans ?_
    rw [z2MinCfg2, Finset.card_pair prs_hex_ne.1]
  · rw [isPerfectOn_symMatrixSubmodule_iff_annihilator_eq_bot, Submodule.eq_bot_iff]
    exact fun hbot ↦ offDiagSym2_mem_annihilator_z2.2
      (hbot offDiagSym2 offDiagSym2_mem_annihilator_z2.1)
/-- Boundary nonnegative weight function on `hexMinCfg2` giving weight `0` to `![1, -1]`. -/
def boundaryWeights2 : (Fin 2 → ℚ) → ℚ := fun x ↦ if x = ![1, -1] then 0 else 1
/-- **Sharpness 2**: weak eutaxy (`0 ≤ weights x`) fails the sign-change obstruction. -/
theorem sharpness_weakEutaxy_perturbation_fails :
    IsWeaklyEutacticDual (1 : Matrix (Fin 2) (Fin 2) ℚ) hexMinCfg2 boundaryWeights2 ∧
      -offDiagSym2 ∈ symMatrixSubmodule ℚ 2 ∧
      tracePairing (1 : Matrix (Fin 2) (Fin 2) ℚ) (-offDiagSym2) = 0 ∧
      (∀ x ∈ hexMinCfg2, 0 ≤ tracePairing (-offDiagSym2) (rankOneOp x)) := by
  rcases prs_hex_ne with ⟨h01, h02, h12⟩
  refine ⟨⟨fun x _ ↦ ?_, ?_⟩, (symMatrixSubmodule ℚ 2).neg_mem offDiagSym2_mem_annihilator_z2.1.1,
    ?_, fun x hx ↦ ?_⟩
  · simp only [boundaryWeights2]
    split_ifs
    · norm_num
    · norm_num
  · rw [hexMinCfg2, prs_sum_triple h01 h02 h12]
    simp only [boundaryWeights2, h02, h12, ↓reduceIte, one_smul, zero_smul, add_zero]
    exact prs_fin2_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [tracePairing_one_left, Matrix.trace_fin_two]
    norm_num [offDiagSym2]
  · simp only [hexMinCfg2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_two, offDiagSym2]
    · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_two, offDiagSym2]
    · norm_num [tracePairing_rankOneOp, dotProduct, Matrix.mulVec, Fin.sum_univ_two, offDiagSym2]
/-- **Sharpness 3**: any `cfg` on `Fin 2 → ℚ` with `cfg.card ≤ 2` fails perfection. -/
theorem sharpness_card_le_two_not_perfect (cfg : Finset (Fin 2 → ℚ)) (hcard : cfg.card ≤ 2) :
    ¬IsPerfectOn (symMatrixSubmodule ℚ 2) cfg := by
  intro hperf
  have hlb := voronoi_card_lower_bound hperf
  omega
/-- Nonzero `2 × 2` skew-symmetric matrix `[[0, 1], [-1, 0]]` over `ℚ`. -/
def skewSym2 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0
/-- `skewSym2` is nonzero and annihilates `rankOneOp x` for EVERY vector `x : Fin 2 → ℚ`. -/
theorem skewSym2_annihilates_all_rankOneOp :
    skewSym2 ≠ 0 ∧ (∀ x : Fin 2 → ℚ, tracePairing skewSym2 (rankOneOp x) = 0) := by
  refine ⟨fun h0 ↦ ?_, fun x ↦ ?_⟩
  · have h01 := congrFun (congrFun h0 0) 1
    norm_num [skewSym2] at h01
  · rw [tracePairing_rankOneOp]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, skewSym2, Matrix.of_apply]
    ring
/-- **Sharpness 4**: perfection fails on the full matrix space `⊤` without symmetry. -/
theorem sharpness_not_isPerfectOn_full_matrix (cfg : Finset (Fin 2 → ℚ)) :
    ¬IsPerfectOn (⊤ : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) cfg :=
  fun hperf ↦ skewSym2_annihilates_all_rankOneOp.1 (hperf skewSym2 trivial 0 trivial fun x _ ↦
    (skewSym2_annihilates_all_rankOneOp.2 x).trans (tracePairing_zero_left (rankOneOp x)).symm)

end Algebra.KTheory.PerfectRankSpan
