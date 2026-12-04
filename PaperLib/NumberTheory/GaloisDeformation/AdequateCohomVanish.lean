module
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! # Jack Thorne's Group-Theoretic Adequacy Criterion and Adjoint Cohomology Vanishing

Following Jack Thorne (2012, *J. Inst. Math. Jussieu* 11, Definition 2.3 and Appendix Theorem A.9
by R. Guralnick, F. Herzig, R. Taylor, and J. Thorne) and Barnet-Lamb, Gee, Geraghty, and Taylor
(2014, *Ann. of Math.* 179, Theorem 2.1.1), this module formalizes group adequacy in `GL_n`:
trace-zero adjoint matrices and trace pairing; group 1-cocycles and coprime Maschke averaging;
simple rank-one spectral idempotents, trace-annihilator duality, conjugation and normal coprime
subgroup invariance; the GHTT bound `2 * (n + 3)` and dihedral CM adequacy; and counterexamples. -/
@[expose] public section
open BigOperators
namespace NumberTheory.GaloisDeformation.AdequateCohomVanish
/-- Extensionality of `2 × 2` matrices from their four entries. -/
theorem mat2_ext {K : Type*} {A B : Matrix (Fin 2) (Fin 2) K} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-! ### 1. Trace-Zero Adjoint Subspace and Concrete Matrix Trace Pairing -/
section TraceAndPairing
/-- Concrete `K`-linear trace map `Matrix (Fin n) (Fin n) K →ₗ[K] K`. -/
def matrixTraceMap (n : ℕ) (K : Type*) [CommRing K] : Matrix (Fin n) (Fin n) K →ₗ[K] K :=
  Matrix.traceLinearMap (Fin n) K K
/-- Evaluation of `matrixTraceMap` agrees with `Matrix.trace`. -/
@[scoped simp]
theorem matrixTraceMap_apply {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K) :
    matrixTraceMap n K A = A.trace := rfl
/-- Trace of the `n × n` identity matrix under `matrixTraceMap` equals `(n : K)`. -/
theorem matrixTraceMap_one (n : ℕ) (K : Type*) [CommRing K] :
    matrixTraceMap n K (1 : Matrix (Fin n) (Fin n) K) = (n : K) := by
  rw [matrixTraceMap_apply, Matrix.trace_one, Fintype.card_fin]
/-- The `K`-submodule `ad_0 = sl_n(K)` of `n × n` matrices of trace zero. -/
def tracelessMatSubmodule (n : ℕ) (K : Type*) [CommRing K] :
    Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.ker (matrixTraceMap n K)
/-- Membership in `tracelessMatSubmodule n K` is equivalent to vanishing matrix trace. -/
@[scoped simp]
theorem mem_tracelessMatSubmodule_iff {n : ℕ} {K : Type*} [CommRing K]
    {A : Matrix (Fin n) (Fin n) K} : A ∈ tracelessMatSubmodule n K ↔ A.trace = 0 := Iff.rfl
/-- Matrix commutators and off-diagonal elementary matrices lie in `tracelessMatSubmodule n K`. -/
theorem commutator_and_single_mem_traceless {n : ℕ} {K : Type*} [CommRing K]
    (A B : Matrix (Fin n) (Fin n) K) {i j : Fin n} (hij : i ≠ j) (c : K) :
    A * B - B * A ∈ tracelessMatSubmodule n K ∧ Matrix.single i j c ∈ tracelessMatSubmodule n K :=
  ⟨by rw [mem_tracelessMatSubmodule_iff, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self],
    by rw [mem_tracelessMatSubmodule_iff, Matrix.trace_single_eq_of_ne i j c hij]⟩
/-- Trace-zero projection `A - (tr(A) * n⁻¹) • 1` guarded by `Units.mk0 (n : K) hn`. -/
def tracelessPart (n : ℕ) {K : Type*} [Field K] (hn : (n : K) ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  A - (A.trace * ((Units.mk0 (n : K) hn)⁻¹ : Kˣ).val) • (1 : Matrix (Fin n) (Fin n) K)
/-- When `(n : K) ≠ 0`, `tracelessPart n hn A` is traceless and idempotent. -/
theorem tracelessPart_mem_and_idem {n : ℕ} {K : Type*} [Field K] (hn : (n : K) ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) : tracelessPart n hn A ∈ tracelessMatSubmodule n K ∧
      tracelessPart n hn (tracelessPart n hn A) = tracelessPart n hn A := by
  have hmem : tracelessPart n hn A ∈ tracelessMatSubmodule n K := by
    rw [mem_tracelessMatSubmodule_iff, tracelessPart, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_mul_cancel_right₀ hn, sub_self]
  exact ⟨hmem, by rw [tracelessPart, mem_tracelessMatSubmodule_iff.mp hmem, zero_mul, zero_smul,
    sub_zero]⟩
/-- Direct-sum decomposition `A = tracelessPart n hn A + (tr(A) / n) • 1` when `(n : K) ≠ 0`. -/
theorem eq_tracelessPart_add_scalar {n : ℕ} {K : Type*} [Field K] (hn : (n : K) ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) :
    A = tracelessPart n hn A + (A.trace / (n : K)) • (1 : Matrix (Fin n) (Fin n) K) := by
  rw [tracelessPart, Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_mul_inv, sub_add_cancel]
/-- Symmetric `K`-bilinear trace pairing `(A, B) ↦ (A * B).trace` on `n × n` matrices. -/
def tracePairing (n : ℕ) (K : Type*) [CommRing K] :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K →ₗ[K] K where
  toFun A := { toFun := fun B ↦ (A * B).trace
               map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
               map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [Matrix.add_mul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp
/-- Evaluation of `tracePairing` on `(A, B)` gives `(A * B).trace`. -/
@[scoped simp]
theorem tracePairing_apply {n : ℕ} {K : Type*} [CommRing K] (A B : Matrix (Fin n) (Fin n) K) :
    tracePairing n K A B = (A * B).trace := rfl
/-- Symmetry of `tracePairing`: `tracePairing n K A B = tracePairing n K B A`. -/
theorem tracePairing_symm {n : ℕ} {K : Type*} [CommRing K] (A B : Matrix (Fin n) (Fin n) K) :
    tracePairing n K A B = tracePairing n K B A := Matrix.trace_mul_comm A B
/-- Probing `tracePairing` against `Matrix.single j i 1` extracts the `(i, j)` entry of `A`. -/
theorem tracePairing_single {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    tracePairing n K A (Matrix.single j i (1 : K)) = A i j := by
  rw [tracePairing_apply, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
/-- Right non-degeneracy of `tracePairing` over any commutative ring `K`. -/
theorem eq_zero_of_forall_tracePairing {n : ℕ} {K : Type*} [CommRing K]
    {A : Matrix (Fin n) (Fin n) K} (hA : ∀ B, tracePairing n K A B = 0) : A = 0 :=
  Matrix.ext fun i j ↦ by rw [← tracePairing_single A i j, hA _, Matrix.zero_apply]
/-- Riesz representation of every `K`-linear functional on `Matrix (Fin n) (Fin n) K`. -/
theorem exists_matrix_tracePairing_eq {n : ℕ} {K : Type*} [CommRing K]
    (φ : Matrix (Fin n) (Fin n) K →ₗ[K] K) :
    ∃ X : Matrix (Fin n) (Fin n) K, ∀ B, tracePairing n K X B = φ B := by
  refine ⟨Matrix.of fun i j ↦ φ (Matrix.single j i (1 : K)), fun B ↦ ?_⟩
  conv_rhs => rw [Matrix.matrix_eq_sum_single B]
  rw [map_sum]
  simp_rw [map_sum, tracePairing_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsingle : Matrix.single j i (B j i) = B j i • Matrix.single j i (1 : K) :=
    Matrix.ext fun r s ↦ by
      by_cases hr : j = r
      · subst hr
        by_cases hs : i = s
        · simp [hs]
        · simp [Matrix.single, hs]
      · simp [Matrix.single, hr]
  rw [hsingle, map_smul, smul_eq_mul, mul_comm]
/-- Adjoint conjugation `g * X * g⁻¹` of `X : Matrix (Fin n) (Fin n) K` by `g ∈ GL_n(K)`. -/
def glConj {n : ℕ} {K : Type*} [CommRing K] (g : Matrix.GeneralLinearGroup (Fin n) K)
    (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := g.val * X * (g⁻¹).val
/-- Conjugation by `1 : GL_n(K)` is the identity on matrices. -/
@[scoped simp]
theorem glConj_one {n : ℕ} {K : Type*} [CommRing K] (X : Matrix (Fin n) (Fin n) K) :
    glConj (1 : Matrix.GeneralLinearGroup (Fin n) K) X = X := by simp [glConj]
/-- Group action law `glConj (g * h) X = glConj g (glConj h X)`. -/
theorem glConj_mul {n : ℕ} {K : Type*} [CommRing K]
    (g h : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    glConj (g * h) X = glConj g (glConj h X) := by
  have hinv : ((g * h)⁻¹ : Matrix.GeneralLinearGroup (Fin n) K).val = (h⁻¹).val * (g⁻¹).val := by
    rw [mul_inv_rev, Units.val_mul]
  simp only [glConj, Units.val_mul, hinv, Matrix.mul_assoc]
private theorem glConj_zero {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) : glConj g 0 = 0 := by simp [glConj]
private theorem glConj_mat_one {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) : glConj g 1 = 1 := by simp [glConj]
private theorem glConj_add {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) (X Y : Matrix (Fin n) (Fin n) K) :
    glConj g (X + Y) = glConj g X + glConj g Y := by simp [glConj, Matrix.mul_add, Matrix.add_mul]
private theorem glConj_sub {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) (X Y : Matrix (Fin n) (Fin n) K) :
    glConj g (X - Y) = glConj g X - glConj g Y := by simp [glConj, Matrix.mul_sub, Matrix.sub_mul]
private theorem glConj_smul {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) (c : K) (X : Matrix (Fin n) (Fin n) K) :
    glConj g (c • X) = c • glConj g X := by simp [glConj]
/-- Conjugation is multiplicative: `glConj g (X * Y) = glConj g X * glConj g Y`. -/
theorem glConj_mul_mat {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) (X Y : Matrix (Fin n) (Fin n) K) :
    glConj g (X * Y) = glConj g X * glConj g Y := by
  calc glConj g (X * Y) = g.val * X * ((g⁻¹).val * g.val) * Y * (g⁻¹).val := by
        rw [Units.inv_mul, Matrix.mul_one]
        simp only [glConj, Matrix.mul_assoc]
    _ = glConj g X * glConj g Y := by simp only [glConj, Matrix.mul_assoc]
/-- Conjugation by `g ∈ GL_n(K)` preserves matrix trace. -/
@[scoped simp]
theorem trace_glConj {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    (glConj g X).trace = X.trace := Matrix.trace_units_conj g X
/-- Invariance of `tracelessMatSubmodule n K` under `GL_n(K)` conjugation. -/
theorem glConj_mem_traceless_iff {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) {X : Matrix (Fin n) (Fin n) K} :
    glConj g X ∈ tracelessMatSubmodule n K ↔ X ∈ tracelessMatSubmodule n K := by
  rw [mem_tracelessMatSubmodule_iff, mem_tracelessMatSubmodule_iff, trace_glConj]
/-- `GL_n(K)`-invariance of the bilinear trace pairing `tracePairing`. -/
theorem tracePairing_glConj {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) (X Y : Matrix (Fin n) (Fin n) K) :
    tracePairing n K (glConj g X) (glConj g Y) = tracePairing n K X Y := by
  rw [tracePairing_apply, ← glConj_mul_mat, trace_glConj, tracePairing_apply]
end TraceAndPairing

/-! ### 2. Group 1-Cocycles, 1-Coboundaries, First Cohomology Vanishing, and Maschke Averaging -/
section GroupCohomologyAndMaschke
/-- Inhomogeneous group 1-cocycle condition `c (g * h) = c g + g • c h`. -/
def IsGroupCocycle (H M : Type*) [Group H] [AddCommGroup M] [DistribMulAction H M]
    (c : H → M) : Prop := ∀ g h : H, c (g * h) = c g + g • c h
/-- Principal 1-coboundary `g ↦ g • v - v` attached to `v : M`. -/
def coboundaryOf (H : Type*) {M : Type*} [Group H] [AddCommGroup M] [DistribMulAction H M]
    (v : M) : H → M := fun g ↦ g • v - v
/-- Every principal 1-coboundary `coboundaryOf H v` satisfies `IsGroupCocycle`. -/
theorem isGroupCocycle_coboundaryOf (H : Type*) {M : Type*} [Group H] [AddCommGroup M]
    [DistribMulAction H M] (v : M) : IsGroupCocycle H M (coboundaryOf H v) := fun _ _ ↦ by
  simp only [coboundaryOf, mul_smul, smul_sub]
  abel
/-- Predicate stating that `c : H → M` is a principal 1-coboundary `g ↦ g • v - v`. -/
def IsGroupCoboundary (H M : Type*) [Group H] [AddCommGroup M] [DistribMulAction H M]
    (c : H → M) : Prop := ∃ v : M, c = coboundaryOf H v
/-- Every `coboundaryOf H v` satisfies `IsGroupCoboundary H M`. -/
theorem isGroupCoboundary_coboundaryOf (H : Type*) {M : Type*} [Group H] [AddCommGroup M]
    [DistribMulAction H M] (v : M) : IsGroupCoboundary H M (coboundaryOf H v) := ⟨v, rfl⟩
/-- The `K`-submodule `Z¹(H, M) ≤ (H → M)` of inhomogeneous 1-cocycles. -/
def cocycleSubmodule (K H M : Type*) [CommRing K] [Group H] [AddCommGroup M]
    [Module K M] [DistribMulAction H M] [SMulCommClass H K M] : Submodule K (H → M) where
  carrier := {c | IsGroupCocycle H M c}
  zero_mem' _ _ := by simp
  add_mem' {c₁ c₂} hc₁ hc₂ g h := by
    simp only [Pi.add_apply, hc₁ g h, hc₂ g h, smul_add]
    abel
  smul_mem' r {c} hc g h := by simp only [Pi.smul_apply, hc g h, smul_add, smul_comm g r (c h)]
/-- The `K`-submodule `B¹(H, M) ≤ (H → M)` of principal 1-coboundaries. -/
def coboundarySubmodule (K H M : Type*) [CommRing K] [Group H] [AddCommGroup M]
    [Module K M] [DistribMulAction H M] [SMulCommClass H K M] : Submodule K (H → M) where
  carrier := {c | IsGroupCoboundary H M c}
  zero_mem' := ⟨0, funext fun _ ↦ by simp [coboundaryOf]⟩
  add_mem' := by
    rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    refine ⟨v₁ + v₂, funext fun _ ↦ ?_⟩
    simp only [coboundaryOf, Pi.add_apply, smul_add]
    abel
  smul_mem' r := by
    rintro _ ⟨v, rfl⟩
    exact ⟨r • v, funext fun g ↦ by simp [coboundaryOf, smul_sub, smul_comm g r v]⟩
/-- Principal 1-coboundaries form a `K`-submodule of 1-cocycles: `B¹(H, M) ≤ Z¹(H, M)`. -/
theorem coboundarySubmodule_le_cocycle (K H M : Type*) [CommRing K] [Group H]
    [AddCommGroup M] [Module K M] [DistribMulAction H M] [SMulCommClass H K M] :
    coboundarySubmodule K H M ≤ cocycleSubmodule K H M := by
  rintro c ⟨v, rfl⟩
  exact isGroupCocycle_coboundaryOf H v
/-- Vanishing of first group cohomology `H¹(H, M) = 0`: every 1-cocycle is a 1-coboundary. -/
def HasVanishingH1 (H M : Type*) [Group H] [AddCommGroup M] [DistribMulAction H M] : Prop :=
  ∀ c : H → M, IsGroupCocycle H M c → IsGroupCoboundary H M c
/-- Equivalence between `HasVanishingH1 H M` and equality of `B¹(H, M)` with `Z¹(H, M)`. -/
theorem hasVanishingH1_iff_submodule_eq (K H M : Type*) [CommRing K] [Group H]
    [AddCommGroup M] [Module K M] [DistribMulAction H M] [SMulCommClass H K M] :
    HasVanishingH1 H M ↔ coboundarySubmodule K H M = cocycleSubmodule K H M := by
  refine ⟨fun hvan ↦ le_antisymm (coboundarySubmodule_le_cocycle K H M) fun c hc ↦ hvan c hc,
    fun heq c hc ↦ ?_⟩
  have hmem : c ∈ cocycleSubmodule K H M := hc
  rwa [← heq] at hmem
/-- Trivial-action first cohomology vanishing `Hom(H, (K, +)) = 0` (Thorne's condition `(i)`). -/
def HasTrivialAdditiveHom (H K : Type*) [Group H] [AddCommGroup K] : Prop :=
  ∀ f : H → K, (∀ g h : H, f (g * h) = f g + f h) → f = 0
/-- Under trivial action (`∀ g v, g • v = v`), `HasVanishingH1 H M ↔ HasTrivialAdditiveHom H M`. -/
theorem hasVanishingH1_iff_of_trivial_smul {H M : Type*} [Group H] [AddCommGroup M]
    [DistribMulAction H M] (htriv : ∀ (g : H) (v : M), g • v = v) :
    HasVanishingH1 H M ↔ HasTrivialAdditiveHom H M := by
  refine ⟨fun hvan f hf ↦ ?_, fun hhom c hc ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := hvan f fun g h ↦ by rw [htriv g (f h), hf g h]
    exact funext fun g ↦ by simp [coboundaryOf, htriv g v]
  · rw [hhom c fun g h ↦ by simpa [htriv g (c h)] using hc g h]
    exact ⟨0, funext fun _ ↦ by simp [coboundaryOf]⟩
/-- Coprime Maschke average `-(|H|⁻¹ • ∑ x : H, c x)` guarded by `Units.mk0 (|H| : K) hcard`. -/
noncomputable def maschkeAverage (K : Type*) [Field K] {H M : Type*} [Fintype H]
    [AddCommGroup M] [Module K M] (hcard : (Fintype.card H : K) ≠ 0) (c : H → M) : M :=
  -(((Units.mk0 (Fintype.card H : K) hcard)⁻¹ : Kˣ).val • ∑ x : H, c x)
/-- `maschkeAverage` sends the zero cochain to `0`. -/
@[scoped simp]
theorem maschkeAverage_zero (K : Type*) [Field K] {H M : Type*} [Fintype H]
    [AddCommGroup M] [Module K M] (hcard : (Fintype.card H : K) ≠ 0) :
    maschkeAverage K hcard (0 : H → M) = 0 := by simp [maschkeAverage]
/-- Maschke-Schur-Zassenhaus coboundary identity `coboundaryOf H (maschkeAverage K hcard c) = c`. -/
theorem coboundaryOf_maschkeAverage (K : Type*) [Field K] {H M : Type*} [Group H] [Fintype H]
    [AddCommGroup M] [Module K M] [DistribMulAction H M] [SMulCommClass H K M]
    (hcard : (Fintype.card H : K) ≠ 0) {c : H → M} (hc : IsGroupCocycle H M c) :
    coboundaryOf H (maschkeAverage K hcard c) = c := by
  funext g
  rw [coboundaryOf, maschkeAverage, smul_neg, sub_neg_eq_add, Units.val_inv_eq_inv_val,
    Units.val_mk0, smul_comm g (Fintype.card H : K)⁻¹, Finset.smul_sum]
  have hsum : ∑ x : H, g • c x = (∑ x : H, c x) - (Fintype.card H : K) • c g := by
    simp_rw [fun x ↦ eq_sub_of_add_eq' (hc g x).symm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ]
    exact congrArg₂ (· - ·) (Equiv.sum_comp (Equiv.mulLeft g) c)
      (Nat.cast_smul_eq_nsmul K (Fintype.card H) (c g)).symm
  rw [hsum, smul_sub, neg_sub, sub_add_cancel, smul_smul, inv_mul_cancel₀ hcard, one_smul]
/-- Coprime Maschke vanishing: `(Fintype.card H : K) ≠ 0` implies `HasVanishingH1 H M`. -/
theorem hasVanishingH1_of_card_ne_zero (K : Type*) [Field K] {H M : Type*} [Group H] [Fintype H]
    [AddCommGroup M] [Module K M] [DistribMulAction H M] [SMulCommClass H K M]
    (hcard : (Fintype.card H : K) ≠ 0) : HasVanishingH1 H M :=
  fun c hc ↦ ⟨maschkeAverage K hcard c, (coboundaryOf_maschkeAverage K hcard hc).symm⟩
/-- Over `ZMod l`, `¬ (l ∣ Fintype.card H)` implies `HasVanishingH1 H M`. -/
theorem hasVanishingH1_zmod_of_not_dvd {l : ℕ} [Fact l.Prime] {H M : Type*} [Group H] [Fintype H]
    [AddCommGroup M] [Module (ZMod l) M] [DistribMulAction H M] [SMulCommClass H (ZMod l) M]
    (hndvd : ¬ (l ∣ Fintype.card H)) : HasVanishingH1 H M :=
  hasVanishingH1_of_card_ne_zero (ZMod l) (by rwa [Ne, ZMod.natCast_eq_zero_iff])
/-- If `[Field K]` and `(Fintype.card H : K) ≠ 0`, every additive homomorphism `H → K` vanishes. -/
theorem hasTrivialAdditiveHom_of_card {K H : Type*} [Field K] [Group H] [Fintype H]
    (hcard : (Fintype.card H : K) ≠ 0) : HasTrivialAdditiveHom H K := fun f hf ↦ funext fun g ↦ by
  have hshift : ∑ x : H, f (g * x) = ∑ x : H, f x := Equiv.sum_comp (Equiv.mulLeft g) f
  simp_rw [hf g] at hshift
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hshift
  have hmul : (Fintype.card H : K) * f g = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left hcard
/-- Over `ZMod l`, `¬ (l ∣ Fintype.card H)` implies `HasTrivialAdditiveHom H (ZMod l)`. -/
theorem hasTrivialAdditiveHom_zmod {l : ℕ} [Fact l.Prime] {H : Type*} [Group H] [Fintype H]
    (hndvd : ¬ (l ∣ Fintype.card H)) : HasTrivialAdditiveHom H (ZMod l) :=
  hasTrivialAdditiveHom_of_card (by rwa [Ne, ZMod.natCast_eq_zero_iff])
end GroupCohomologyAndMaschke

/-! ### 3. Adjoint Trace-Zero Cohomology, Rank-One Spectral Idempotents, and Thorne Adequacy -/
section AdequacyTheory
/-- Adjoint trace-zero 1-cocycle on `H ≤ GL_n(K)`: `tr(c h) = 0` and `c(gh) = c(g) + g c(h) g⁻¹`. -/
def IsAdjointTracelessCocycle {n : ℕ} {K : Type*} [CommRing K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (c : H → Matrix (Fin n) (Fin n) K) :
    Prop := (∀ h : H, (c h).trace = 0) ∧ ∀ g h : H, c (g * h) = c g + glConj g.1 (c h)
/-- Inner adjoint 1-coboundary `h ↦ h * X * h⁻¹ - X` on `H ≤ GL_n(K)`. -/
def adjointCoboundary {n : ℕ} {K : Type*} [CommRing K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (X : Matrix (Fin n) (Fin n) K) :
    H → Matrix (Fin n) (Fin n) K := fun h ↦ glConj h.1 X - X
/-- Every `adjointCoboundary H X` has trace zero and satisfies `IsAdjointTracelessCocycle H`. -/
theorem isAdjointTracelessCocycle_cob {n : ℕ} {K : Type*} [CommRing K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (X : Matrix (Fin n) (Fin n) K) :
    IsAdjointTracelessCocycle H (adjointCoboundary H X) := by
  refine ⟨fun h ↦ by rw [adjointCoboundary, Matrix.trace_sub, trace_glConj, sub_self],
    fun g h ↦ ?_⟩
  simp only [adjointCoboundary, Subgroup.coe_mul, glConj_mul, glConj_sub]
  abel
/-- Thorne's condition `(ii)`: `H¹(H, ad_0) = 0`, every adjoint trace-zero 1-cocycle is inner. -/
def HasVanishingAdjointH1 {n : ℕ} {K : Type*} [CommRing K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∀ c : H → Matrix (Fin n) (Fin n) K,
    IsAdjointTracelessCocycle H c → ∃ X ∈ tracelessMatSubmodule n K, c = adjointCoboundary H X
private theorem glConj_sum {n : ℕ} {K ι : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) K) :
    glConj g (∑ i ∈ s, f i) = ∑ i ∈ s, glConj g (f i) := by
  classical
  refine Finset.induction_on s (glConj_zero g) fun a t ha ih ↦ ?_
  rw [Finset.sum_insert ha, glConj_add, ih, Finset.sum_insert ha]
private theorem glConj_neg {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    glConj g (-X) = -glConj g X :=
  eq_neg_of_add_eq_zero_left (by rw [← glConj_add, neg_add_cancel, glConj_zero])
/-- Coprime Maschke vanishing of `H¹(H, ad_0)` when `(Fintype.card H : K) ≠ 0`. -/
theorem hasVanishingAdjointH1_of_card {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Fintype H]
    (hcard : (Fintype.card H : K) ≠ 0) : HasVanishingAdjointH1 H := by
  intro c ⟨htr, hcoc⟩
  let uinv : K := ((Units.mk0 (Fintype.card H : K) hcard)⁻¹ : Kˣ).val
  let X : Matrix (Fin n) (Fin n) K := -(uinv • ∑ x : H, c x)
  have hXtr : X ∈ tracelessMatSubmodule n K := by
    rw [mem_tracelessMatSubmodule_iff, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_sum]
    simp only [htr, Finset.sum_const_zero, smul_zero, neg_zero]
  refine ⟨X, hXtr, funext fun g ↦ ?_⟩
  simp only [adjointCoboundary, X, glConj_neg, glConj_smul, glConj_sum, sub_neg_eq_add]
  have hsum : ∑ x : H, glConj g.1 (c x) = (∑ x : H, c x) - (Fintype.card H : K) • c g := by
    simp_rw [fun x ↦ eq_sub_of_add_eq' (hcoc g x).symm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ]
    exact congrArg₂ (· - ·) (Equiv.sum_comp (Equiv.mulLeft g) c)
      (Nat.cast_smul_eq_nsmul K (Fintype.card H) (c g)).symm
  have hu : uinv * (Fintype.card H : K) = 1 := by simp [uinv, inv_mul_cancel₀ hcard]
  rw [hsum, smul_sub, neg_sub, sub_add_cancel, smul_smul, hu, one_smul]
/-- Over `ZMod l`, `¬ (l ∣ Fintype.card H)` implies `HasVanishingAdjointH1 H`. -/
theorem hasVanishingAdjointH1_zmod {n l : ℕ} [Fact l.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod l))) [Fintype H]
    (hndvd : ¬ (l ∣ Fintype.card H)) : HasVanishingAdjointH1 H :=
  hasVanishingAdjointH1_of_card H (by rwa [Ne, ZMod.natCast_eq_zero_iff])
/-- Rank-one idempotent matrix `P = vecMulVec v w` with `w ⬝ᵥ v = 1`. -/
def IsRankOneIdempotent {n : ℕ} {K : Type*} [CommRing K] (P : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ v w : Fin n → K, w ⬝ᵥ v = 1 ∧ P = Matrix.vecMulVec v w
/-- Every `IsRankOneIdempotent P` satisfies `P * P = P` and `P.trace = 1`. -/
theorem isRankOneIdempotent_idem_trace {n : ℕ} {K : Type*} [CommRing K]
    {P : Matrix (Fin n) (Fin n) K} (hP : IsRankOneIdempotent P) : P * P = P ∧ P.trace = 1 := by
  obtain ⟨v, w, hwv, rfl⟩ := hP
  refine ⟨Matrix.ext fun i j ↦ ?_, by rw [Matrix.trace_vecMulVec, dotProduct_comm, hwv]⟩
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  calc ∑ k : Fin n, v i * w k * (v k * w j) = v i * (∑ k : Fin n, w k * v k) * w j := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = v i * w j := by
        change v i * (w ⬝ᵥ v) * w j = v i * w j
        rw [hwv, mul_one]
/-- Elementary diagonal matrix `Matrix.single i i 1` is a rank-one idempotent. -/
theorem isRankOneIdempotent_single {n : ℕ} {K : Type*} [CommRing K] (i : Fin n) :
    IsRankOneIdempotent (Matrix.single i i (1 : K)) := by
  refine ⟨Pi.single i 1, Pi.single i 1, ?_, Matrix.ext fun r s ↦ ?_⟩
  · rw [dotProduct, Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  · simp only [Matrix.single, Matrix.vecMulVec_apply, Pi.single_apply]
    by_cases hri : i = r
    · subst hri
      by_cases his : i = s
      · simp [his]
      · simp [his, Ne.symm his]
    · simp [hri, Ne.symm hri]
/-- `GL_n(K)`-conjugation preserves `IsRankOneIdempotent`. -/
theorem isRankOneIdempotent_glConj {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) {P : Matrix (Fin n) (Fin n) K}
    (hP : IsRankOneIdempotent P) : IsRankOneIdempotent (glConj g P) := by
  obtain ⟨v, w, hwv, rfl⟩ := hP
  refine ⟨g.val.mulVec v, Matrix.vecMul w (g⁻¹).val,
    by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one, hwv],
    Matrix.ext fun i j ↦ ?_⟩
  simp only [glConj, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.vecMul,
    dotProduct]
  calc ∑ x : Fin n, (∑ y : Fin n, g.val i y * (v y * w x)) * (g⁻¹).val x j
      = ∑ x : Fin n, ∑ y : Fin n, g.val i y * v y * (w x * (g⁻¹).val x j) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ y : Fin n, g.val i y * v y) * ∑ x : Fin n, w x * (g⁻¹).val x j := by
        rw [Finset.sum_comm, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
/-- In rank `n ≥ 2` over nontrivial `K`, `1` is never `IsRankOneIdempotent`. -/
theorem not_isRankOneIdempotent_one {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K] (hn : 2 ≤ n) :
    ¬ IsRankOneIdempotent (1 : Matrix (Fin n) (Fin n) K) := by
  rintro ⟨v, w, _, h1⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have h00 : v i₀ * w i₀ = 1 := by simpa [Matrix.vecMulVec_apply] using (congrFun₂ h1 i₀ i₀).symm
  have h11 : v i₁ * w i₁ = 1 := by simpa [Matrix.vecMulVec_apply] using (congrFun₂ h1 i₁ i₁).symm
  have h01 : v i₀ * w i₁ = 0 := by
    simpa [Matrix.vecMulVec_apply, Matrix.one_apply, hne] using (congrFun₂ h1 i₀ i₁).symm
  apply one_ne_zero (α := K)
  calc (1 : K) = (v i₀ * w i₀) * (v i₁ * w i₁) := by rw [h00, h11, mul_one]
    _ = (v i₀ * w i₁) * (w i₀ * v i₁) := by ring
    _ = 0 := by rw [h01, zero_mul]
/-- Concrete Kronecker product of `m × m` and `n × n` matrices indexed on `Fin (m * n)`. -/
def kroneckerMat {m n : ℕ} {K : Type*} [CommRing K] (P : Matrix (Fin m) (Fin m) K)
    (Q : Matrix (Fin n) (Fin n) K) : Matrix (Fin (m * n)) (Fin (m * n)) K :=
  fun a b ↦ P (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 *
    Q (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2
/-- Trace of `kroneckerMat P Q` equals `P.trace * Q.trace`. -/
theorem trace_kroneckerMat {m n : ℕ} {K : Type*} [CommRing K]
    (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin n) (Fin n) K) :
    (kroneckerMat P Q).trace = P.trace * Q.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, kroneckerMat, ← finProdFinEquiv.sum_comp,
    Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
/-- Tensor compatibility: `kroneckerMat` preserves `IsRankOneIdempotent`. -/
theorem isRankOneIdempotent_kronecker {m n : ℕ} {K : Type*} [CommRing K]
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin n) (Fin n) K}
    (hP : IsRankOneIdempotent P) (hQ : IsRankOneIdempotent Q) :
    IsRankOneIdempotent (kroneckerMat P Q) := by
  obtain ⟨v₁, w₁, hwv₁, rfl⟩ := hP
  obtain ⟨v₂, w₂, hwv₂, rfl⟩ := hQ
  refine ⟨fun a ↦ v₁ (finProdFinEquiv.symm a).1 * v₂ (finProdFinEquiv.symm a).2,
    fun a ↦ w₁ (finProdFinEquiv.symm a).1 * w₂ (finProdFinEquiv.symm a).2, ?_, Matrix.ext fun _ _ ↦
      by
        simp only [kroneckerMat, Matrix.vecMulVec_apply]
        ring⟩
  simp only [dotProduct, ← finProdFinEquiv.sum_comp, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  calc ∑ i : Fin m, ∑ j : Fin n, w₁ i * w₂ j * (v₁ i * v₂ j)
      = (∑ i : Fin m, w₁ i * v₁ i) * ∑ j : Fin n, w₂ j * v₂ j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 1 := by
        change (w₁ ⬝ᵥ v₁) * (w₂ ⬝ᵥ v₂) = 1
        rw [hwv₁, hwv₂, mul_one]
/-- Simple-eigenvalue rank-one spectral idempotent of `g ∈ GL_n(K)` with reduced resolvent `R`. -/
def IsSpectralRankOne {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) (P : Matrix (Fin n) (Fin n) K) : Prop :=
  IsRankOneIdempotent P ∧ ∃ (α : K) (R : Matrix (Fin n) (Fin n) K),
    g.val * P = α • P ∧ P * g.val = α • P ∧
      (g.val - α • (1 : Matrix (Fin n) (Fin n) K)) * R = 1 - P ∧
        R * (g.val - α • (1 : Matrix (Fin n) (Fin n) K)) = 1 - P
/-- Conjugation covariance of `IsSpectralRankOne` under `u ∈ GL_n(K)`. -/
theorem isSpectralRankOne_glConj {n : ℕ} {K : Type*} [CommRing K]
    (u g : Matrix.GeneralLinearGroup (Fin n) K) {P : Matrix (Fin n) (Fin n) K}
    (hP : IsSpectralRankOne g P) : IsSpectralRankOne (u * g * u⁻¹) (glConj u P) := by
  obtain ⟨hr1, α, R, hgP, hPg, hgR, hRg⟩ := hP
  have hconjG : (u * g * u⁻¹).val = glConj u g.val := rfl
  refine ⟨isRankOneIdempotent_glConj u hr1, α, glConj u R,
    by rw [hconjG, ← glConj_mul_mat, hgP, glConj_smul],
    by rw [hconjG, ← glConj_mul_mat, hPg, glConj_smul],
    by rw [hconjG, ← glConj_mat_one u, ← glConj_smul, ← glConj_sub, ← glConj_mul_mat, hgR,
      glConj_sub, glConj_mat_one],
    by rw [hconjG, ← glConj_mat_one u, ← glConj_smul, ← glConj_sub, ← glConj_mul_mat, hRg,
      glConj_sub, glConj_mat_one]⟩
/-- Simple rank-one spectral idempotent `Matrix.single i i 1` of a separable diagonal matrix. -/
theorem isSpectralRankOne_diagonal {n : ℕ} {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) (d : Fin n → K)
    (hd : g.val = Matrix.diagonal d) (i : Fin n) (hsep : ∀ j : Fin n, j ≠ i → d j ≠ d i) :
    IsSpectralRankOne g (Matrix.single i i (1 : K)) := by
  let rfun : Fin n → K := fun j ↦
    if hji : j = i then 0 else ((Units.mk0 (d j - d i) (sub_ne_zero.mpr (hsep j hji)))⁻¹ : Kˣ).val
  have hsub : g.val - d i • (1 : Matrix (Fin n) (Fin n) K) = Matrix.diagonal (fun j ↦ d j - d i) :=
    Matrix.ext fun r s ↦ by
      by_cases hrs : r = s
      · simp [hd, hrs]
      · simp [hd, hrs]
  have hR : (g.val - d i • 1) * Matrix.diagonal rfun = 1 - Matrix.single i i 1 := by
    ext r s
    rw [hsub, Matrix.diagonal_mul_diagonal]
    by_cases hrs : r = s
    · subst hrs
      by_cases hri : r = i
      · simp [rfun, hri]
      · simp [rfun, hri, Ne.symm hri, Matrix.single, mul_inv_cancel₀ (sub_ne_zero.mpr (hsep r hri))]
    · simp [hrs, Matrix.single, show ¬ (i = r ∧ i = s) from fun h ↦ hrs (h.1.symm.trans h.2)]
  refine ⟨isRankOneIdempotent_single i, d i, Matrix.diagonal rfun, ?_, ?_, hR, ?_⟩
  · ext r s
    rw [hd, Matrix.diagonal_mul]
    by_cases hir : i = r
    · subst hir
      simp [Matrix.single]
    · simp [Matrix.single, hir]
  · ext r s
    rw [hd, Matrix.mul_diagonal]
    by_cases his : i = s
    · subst his
      simp [Matrix.single, mul_comm]
    · simp [Matrix.single, his]
  · rw [← hR, hsub, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ ↦ mul_comm _ _)
/-- Set of all simple rank-one spectral idempotents of elements of `H ≤ GL_n(K)`. -/
def spectralIdempotentSet {n : ℕ} {K : Type*} [CommRing K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Set (Matrix (Fin n) (Fin n) K) :=
  {P | ∃ h ∈ H, IsSpectralRankOne h P}
private theorem mem_spectralIdempotentSet {n : ℕ} {K : Type*} [CommRing K]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    {h : Matrix.GeneralLinearGroup (Fin n) K} (hh : h ∈ H)
    {P : Matrix (Fin n) (Fin n) K} (hP : IsSpectralRankOne h P) :
    P ∈ spectralIdempotentSet H := ⟨h, hh, hP⟩
/-- Monotonicity of `spectralIdempotentSet` with respect to subgroup inclusion `N ≤ H`. -/
theorem spectralIdempotentSet_mono {n : ℕ} {K : Type*} [CommRing K]
    {N H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hNH : N ≤ H) :
    spectralIdempotentSet N ⊆ spectralIdempotentSet H := fun _ ⟨h, hh, hP⟩ ↦ ⟨h, hNH hh, hP⟩
/-- Thorne's condition `(iii)`: simple rank-one spectral idempotents of `H` span `M_n(K)`. -/
def SpansBySpectralIdempotents {n : ℕ} {K : Type*} [CommRing K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  Submodule.span K (spectralIdempotentSet H) = ⊤
/-- Monotonicity of `SpansBySpectralIdempotents` under subgroup inclusion `N ≤ H`. -/
theorem spansBySpectral_mono {n : ℕ} {K : Type*} [CommRing K]
    {N H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hNH : N ≤ H)
    (hspan : SpansBySpectralIdempotents N) : SpansBySpectralIdempotents H :=
  top_unique (hspan ▸ Submodule.span_mono (spectralIdempotentSet_mono hNH))
/-- Trace-annihilator duality (Thorne Lemma 2.4): `S` spans `M_n(K)` iff its annihilator is `0`. -/
theorem span_eq_top_iff_trace_annihilator {n : ℕ} {K : Type*} [Field K]
    (S : Set (Matrix (Fin n) (Fin n) K)) : Submodule.span K S = ⊤ ↔
      ∀ X : Matrix (Fin n) (Fin n) K, (∀ P ∈ S, tracePairing n K X P = 0) → X = 0 := by
  refine ⟨fun hspan X hX ↦ eq_zero_of_forall_tracePairing fun B ↦ ?_, fun hann ↦ ?_⟩
  · have htop : (⊤ : Submodule K (Matrix (Fin n) (Fin n) K)) ≤ LinearMap.ker (tracePairing n K X) :=
      hspan ▸ Submodule.span_le.mpr fun P hP ↦ hX P hP
    exact htop Submodule.mem_top
  · rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_top, eq_bot_iff]
    intro φ hφ
    rw [Submodule.mem_bot]
    obtain ⟨X, hX⟩ := exists_matrix_tracePairing_eq φ
    have hX0 : X = 0 := hann X fun P hP ↦
      (hX P).trans ((Submodule.mem_dualAnnihilator φ).mp hφ P (Submodule.subset_span hP))
    exact LinearMap.ext fun B ↦ by rw [← hX B, hX0, map_zero, LinearMap.zero_apply]
/-- Jack Thorne's Group-Theoretic Adequacy Criterion (Thorne 2012, Definition 2.3). -/
def IsThorneAdequate {n : ℕ} {K : Type*} [CommRing K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  HasTrivialAdditiveHom H K ∧ HasVanishingAdjointH1 H ∧ SpansBySpectralIdempotents H
/-- Conjugate subgroup `g H g⁻¹ ≤ GL_n(K)` for `g ∈ GL_n(K)`. -/
def conjSubgroup {n : ℕ} {K : Type*} [CommRing K] (g : Matrix.GeneralLinearGroup (Fin n) K)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) := H.map (MulAut.conj g).toMonoidHom
/-- `SpansBySpectralIdempotents` is invariant under `GL_n(K)` conjugation over `[Field K]`. -/
theorem spansBySpectral_conjSubgroup {n : ℕ} {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin n) K)
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hspan : SpansBySpectralIdempotents H) : SpansBySpectralIdempotents (conjSubgroup g H) := by
  rw [SpansBySpectralIdempotents, span_eq_top_iff_trace_annihilator] at hspan ⊢
  intro X hX
  have hzero : glConj g⁻¹ X = 0 := hspan _ fun P ⟨h, hh, hspec⟩ ↦ by
    have htr := hX (glConj g P) ⟨g * h * g⁻¹, ⟨h, hh, rfl⟩, isSpectralRankOne_glConj g h hspec⟩
    rwa [← tracePairing_glConj g⁻¹ X (glConj g P), ← glConj_mul, inv_mul_cancel, glConj_one] at htr
  calc X = glConj (g * g⁻¹) X := by rw [mul_inv_cancel, glConj_one]
    _ = glConj g (glConj g⁻¹ X) := glConj_mul g g⁻¹ X
    _ = 0 := by rw [hzero, glConj_zero]
/-- Full `GL_n(K)`-conjugation invariance of `IsThorneAdequate` over `[Field K]`. -/
theorem isThorneAdequate_conjSubgroup {n : ℕ} {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin n) K)
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hadq : IsThorneAdequate H) :
    IsThorneAdequate (conjSubgroup g H) := by
  obtain ⟨h1, h2, h3⟩ := hadq
  let conjElem : H → conjSubgroup g H := fun h ↦ ⟨g * h.1 * g⁻¹, ⟨h.1, h.2, rfl⟩⟩
  have hconjMul : ∀ h₁ h₂ : H, conjElem (h₁ * h₂) = conjElem h₁ * conjElem h₂ :=
    fun _ _ ↦ Subtype.ext (by simp [conjElem, mul_assoc])
  refine ⟨fun f hf ↦ ?_, fun c ⟨htr, hcoc⟩ ↦ ?_, spansBySpectral_conjSubgroup g h3⟩
  · have hf₀ : (fun h : H ↦ f (conjElem h)) = 0 := h1 _ fun h₁ h₂ ↦ by
      change f (conjElem (h₁ * h₂)) = f (conjElem h₁) + f (conjElem h₂)
      rw [hconjMul, hf]
    refine funext fun y ↦ ?_
    obtain ⟨h, hh, hy⟩ := y.2
    rw [show y = conjElem ⟨h, hh⟩ from Subtype.ext hy.symm]
    exact congrFun hf₀ ⟨h, hh⟩
  · let c₀ : H → Matrix (Fin n) (Fin n) K := fun h ↦ glConj g⁻¹ (c (conjElem h))
    have hc₀ : IsAdjointTracelessCocycle H c₀ := by
      refine ⟨fun h ↦ by simp [c₀, htr], fun h₁ h₂ ↦ ?_⟩
      simp only [c₀, hconjMul, hcoc, glConj_add, ← glConj_mul]
      congr 2
      change g⁻¹ * (g * h₁.1 * g⁻¹) = h₁.1 * g⁻¹
      group
    obtain ⟨X₀, hX₀, hc₀eq⟩ := h2 c₀ hc₀
    refine ⟨glConj g X₀, (glConj_mem_traceless_iff g).mpr hX₀, funext fun y ↦ ?_⟩
    obtain ⟨h, hh, hy⟩ := y.2
    rw [show y = conjElem ⟨h, hh⟩ from Subtype.ext hy.symm]
    have hstep : c (conjElem ⟨h, hh⟩) = glConj g (c₀ ⟨h, hh⟩) := by
      simp only [c₀, ← glConj_mul, mul_inv_cancel, glConj_one]
    rw [hstep, congrFun hc₀eq ⟨h, hh⟩, adjointCoboundary, adjointCoboundary, glConj_sub,
      ← glConj_mul, ← glConj_mul]
    congr 2
    change g * h = g * h * g⁻¹ * g
    group
/-- Upward passage from a normal subgroup `N ≤ H` of finite coprime index (GHTT Lemma A.1). -/
theorem isThorneAdequate_of_normal_coprime {n : ℕ} {K : Type*} [Field K]
    {N H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hNH : N ≤ H)
    [(N.subgroupOf H).Normal] [Fintype (H ⧸ N.subgroupOf H)]
    (hcard : (Fintype.card (H ⧸ N.subgroupOf H) : K) ≠ 0) (hadq : IsThorneAdequate N) :
    IsThorneAdequate H := by
  obtain ⟨hN1, hN2, hN3⟩ := hadq
  let N' : Subgroup H := N.subgroupOf H
  refine ⟨fun f hf ↦ ?_, fun c ⟨htr, hcoc⟩ ↦ ?_, spansBySpectral_mono hNH hN3⟩
  · have hfN0 : (fun x : N ↦ f ⟨x.1, hNH x.2⟩) = 0 :=
      hN1 _ fun x y ↦ hf ⟨x.1, hNH x.2⟩ ⟨y.1, hNH y.2⟩
    let fq : H ⧸ N' → K := fun q ↦ Quotient.liftOn' q f fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ N' := QuotientGroup.leftRel_apply.mp hab
      simpa [mul_inv_cancel_left, congrFun hfN0 ⟨(a⁻¹ * b).1, hmem⟩] using (hf a (a⁻¹ * b)).symm
    have hfq : fq = 0 := hasTrivialAdditiveHom_of_card hcard fq fun q₁ q₂ ↦
      Quotient.inductionOn₂' q₁ q₂ fun a b ↦ hf a b
    exact funext fun x ↦ congrFun hfq (QuotientGroup.mk x)
  · obtain ⟨X₀, hX₀, hcNeq⟩ := hN2 (fun x : N ↦ c ⟨x.1, hNH x.2⟩)
      ⟨fun x ↦ htr ⟨x.1, hNH x.2⟩, fun x y ↦ hcoc ⟨x.1, hNH x.2⟩ ⟨y.1, hNH y.2⟩⟩
    let c₁ : H → Matrix (Fin n) (Fin n) K := fun h ↦ c h - adjointCoboundary H X₀ h
    have hc₁tr : ∀ h : H, (c₁ h).trace = 0 := fun h ↦ by
      rw [Matrix.trace_sub, htr h, (isAdjointTracelessCocycle_cob H X₀).1 h, sub_self]
    have hc₁coc : ∀ g h : H, c₁ (g * h) = c₁ g + glConj g.1 (c₁ h) := fun g h ↦ by
      simp only [c₁, hcoc g h, (isAdjointTracelessCocycle_cob H X₀).2 g h, glConj_sub]
      abel
    let cq : H ⧸ N' → Matrix (Fin n) (Fin n) K := fun q ↦ Quotient.liftOn' q c₁ fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ N' := QuotientGroup.leftRel_apply.mp hab
      have hker : c₁ (a⁻¹ * b) = 0 := sub_eq_zero.mpr (congrFun hcNeq ⟨(a⁻¹ * b).1, hmem⟩)
      simpa [mul_inv_cancel_left, hker, glConj_zero] using (hc₁coc a (a⁻¹ * b)).symm
    let uinv : K := ((Units.mk0 (Fintype.card (H ⧸ N') : K) hcard)⁻¹ : Kˣ).val
    let X₁ : Matrix (Fin n) (Fin n) K := -(uinv • ∑ q : H ⧸ N', cq q)
    have hX₁tr : X₁ ∈ tracelessMatSubmodule n K := by
      rw [mem_tracelessMatSubmodule_iff, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_sum]
      have hqtr : ∀ q : H ⧸ N', (cq q).trace = 0 := fun q ↦ Quotient.inductionOn' q hc₁tr
      simp only [hqtr, Finset.sum_const_zero, smul_zero, neg_zero]
    refine ⟨X₀ + X₁, Submodule.add_mem _ hX₀ hX₁tr, funext fun g ↦ ?_⟩
    have hc₁eq : c₁ g = glConj g.1 X₁ - X₁ := by
      simp only [X₁, glConj_neg, glConj_smul, glConj_sum, sub_neg_eq_add]
      have hstep : ∀ q : H ⧸ N', glConj g.1 (cq q) = cq (QuotientGroup.mk g * q) - c₁ g :=
        fun q ↦ Quotient.inductionOn' q fun h ↦ eq_sub_of_add_eq' (hc₁coc g h).symm
      have hsum : ∑ q : H ⧸ N', glConj g.1 (cq q) =
          (∑ q : H ⧸ N', cq q) - (Fintype.card (H ⧸ N') : K) • c₁ g := by
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
        exact congrArg₂ (· - ·) (Equiv.sum_comp (Equiv.mulLeft (QuotientGroup.mk g)) cq)
          (Nat.cast_smul_eq_nsmul K (Fintype.card (H ⧸ N')) (c₁ g)).symm
      have hu : uinv * (Fintype.card (H ⧸ N') : K) = 1 := by
        simp only [uinv, Units.val_inv_eq_inv_val, Units.val_mk0]
        exact inv_mul_cancel₀ hcard
      rw [hsum, smul_sub, neg_sub, sub_add_cancel, smul_smul, hu, one_smul]
    have hadd : adjointCoboundary H (X₀ + X₁) g =
        adjointCoboundary H X₀ g + (glConj g.1 X₁ - X₁) := by
      simp only [adjointCoboundary, glConj_add]
      abel
    rw [hadd, ← hc₁eq]
    simp only [c₁, add_sub_cancel]
/-- Direct-block diagonal embedding `GL_m(K) × GL_n(K) → GL_{m + n}(K)` via `finSumFinEquiv`. -/
def blockDiagGL {m n : ℕ} {K : Type*} [CommRing K] (g₁ : Matrix.GeneralLinearGroup (Fin m) K)
    (g₂ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix.GeneralLinearGroup (Fin (m + n)) K where
  val := (Matrix.fromBlocks g₁.val 0 0 g₂.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  inv :=
    (Matrix.fromBlocks (g₁⁻¹).val 0 0 (g₂⁻¹).val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  val_inv := by
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  inv_val := by
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
/-- Multiplicativity of `blockDiagGL`. -/
theorem blockDiagGL_mul {m n : ℕ} {K : Type*} [CommRing K]
    (g₁ h₁ : Matrix.GeneralLinearGroup (Fin m) K) (g₂ h₂ : Matrix.GeneralLinearGroup (Fin n) K) :
    blockDiagGL (g₁ * h₁) (g₂ * h₂) = blockDiagGL g₁ g₂ * blockDiagGL h₁ h₂ := by
  ext a b
  change ((Matrix.fromBlocks (g₁ * h₁).val 0 0 (g₂ * h₂).val).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm) a b =
    ((Matrix.fromBlocks g₁.val 0 0 g₂.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      (Matrix.fromBlocks h₁.val 0 0 h₂.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) a b
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp
/-- Upper-left `m × m` block embedding into `Matrix (Fin (m + n)) (Fin (m + n)) K`. -/
def blockUpperLeft {m n : ℕ} {K : Type*} [CommRing K]
    (P : Matrix (Fin m) (Fin m) K) : Matrix (Fin (m + n)) (Fin (m + n)) K :=
  (Matrix.fromBlocks P 0 0 (0 : Matrix (Fin n) (Fin n) K)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
/-- `blockUpperLeft` preserves matrix trace. -/
theorem trace_blockUpperLeft {m n : ℕ} {K : Type*} [CommRing K] (P : Matrix (Fin m) (Fin m) K) :
    (blockUpperLeft (n := n) P).trace = P.trace := by
  simp [blockUpperLeft, Matrix.trace, ← finSumFinEquiv.sum_comp]
/-- Direct-block rank-one idempotent and multiplication compatibility for `blockDiagGL`. -/
theorem blockUpperLeft_compat {m n : ℕ} {K : Type*} [CommRing K]
    (g₁ : Matrix.GeneralLinearGroup (Fin m) K) (g₂ : Matrix.GeneralLinearGroup (Fin n) K)
    {P₁ : Matrix (Fin m) (Fin m) K} (hr1 : IsRankOneIdempotent P₁) :
    IsRankOneIdempotent (blockUpperLeft (n := n) P₁) ∧
      (blockDiagGL g₁ g₂).val * blockUpperLeft P₁ = blockUpperLeft (g₁.val * P₁) := by
  obtain ⟨v, w, hwv, rfl⟩ := hr1
  refine ⟨⟨fun a ↦ Sum.elim v 0 (finSumFinEquiv.symm a),
    fun a ↦ Sum.elim w 0 (finSumFinEquiv.symm a), ?_, Matrix.ext fun a b ↦ ?_⟩, ?_⟩
  · simp only [dotProduct, ← finSumFinEquiv.sum_comp, Equiv.symm_apply_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact hwv
  · simp only [blockUpperLeft, Matrix.submatrix_apply, Matrix.vecMulVec_apply]
    rcases finSumFinEquiv.symm a with i | i
    · rcases finSumFinEquiv.symm b with j | j
      · simp [Matrix.vecMulVec_apply]
      · simp
    · rcases finSumFinEquiv.symm b with j | j
      · simp
      · simp
  · change (Matrix.fromBlocks g₁.val 0 0 g₂.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
        (Matrix.fromBlocks (Matrix.vecMulVec v w) 0 0 0).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm = _
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [blockUpperLeft]
end AdequacyTheory

/-! ### 4. Guralnick-Herzig-Taylor-Thorne Bound `2 * (n + 3)` and Dihedral CM Subgroups -/
section GHTTAndDihedralCM
/-- Guralnick-Herzig-Taylor-Thorne residual prime bound `2 * (n + 3)` (Thorne 2012, Thm. A.9). -/
def ghttBound (n : ℕ) : ℕ := 2 * (n + 3)
/-- Monotonicity of `ghttBound`: `m ≤ n → ghttBound m ≤ ghttBound n`. -/
theorem ghttBound_mono {m n : ℕ} (hmn : m ≤ n) : ghttBound m ≤ ghttBound n := by
  unfold ghttBound
  omega
/-- Every prime `l` satisfying `ghttBound n ≤ l` satisfies `3 ≤ l`. -/
theorem three_le_of_ghttBound_le {n l : ℕ} (hl : ghttBound n ≤ l) : 3 ≤ l := by
  unfold ghttBound at hl
  omega
/-- If `l` is an odd prime (`3 ≤ l`) and `¬ (l ∣ m)`, then `¬ (l ∣ 2 * m)`. -/
theorem not_dvd_two_mul_of_odd_prime {l m : ℕ} [Fact l.Prime] (hl3 : 3 ≤ l) (hndvd : ¬ (l ∣ m)) :
    ¬ (l ∣ 2 * m) := fun hdvd ↦ by
  rcases (Fact.out : l.Prime).dvd_mul.mp hdvd with h2 | hm
  · have hle : l ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  · exact hndvd hm
/-- Diagonal Cartan torus element `diag(a, a⁻¹) ∈ GL_2(K)` attached to `a : Kˣ`. -/
def diagTorusGL2 {K : Type*} [CommRing K] (a : Kˣ) : Matrix.GeneralLinearGroup (Fin 2) K where
  val := Matrix.diagonal ![a.val, (a⁻¹).val]
  inv := Matrix.diagonal ![(a⁻¹).val, a.val]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    exact mat2_ext (by simp) rfl rfl (by simp)
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    exact mat2_ext (by simp) rfl rfl (by simp)
/-- `diagTorusGL2 1 = 1` in `GL_2(K)`. -/
@[scoped simp]
theorem diagTorusGL2_one (K : Type*) [CommRing K] : diagTorusGL2 (1 : Kˣ) = 1 :=
  Units.ext (mat2_ext (by simp [diagTorusGL2]) rfl rfl (by simp [diagTorusGL2]))
/-- Group homomorphism property `diagTorusGL2 (a * b) = diagTorusGL2 a * diagTorusGL2 b`. -/
theorem diagTorusGL2_mul {K : Type*} [CommRing K] (a b : Kˣ) :
    diagTorusGL2 (a * b) = diagTorusGL2 a * diagTorusGL2 b := by
  apply Units.ext
  change Matrix.diagonal ![(a * b).val, ((a * b)⁻¹).val] =
    Matrix.diagonal ![a.val, (a⁻¹).val] * Matrix.diagonal ![b.val, (b⁻¹).val]
  rw [Matrix.diagonal_mul_diagonal]
  exact mat2_ext (by simp) rfl rfl (by simp [mul_comm])
/-- Weyl swap reflection matrix `Matrix.of ![![0, 1], ![1, 0]] ∈ GL_2(K)`. -/
def weylSwapGL2 (K : Type*) [CommRing K] : Matrix.GeneralLinearGroup (Fin 2) K where
  val := Matrix.of ![![0, 1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![1, 0]]
  val_inv := mat2_ext (by simp) (by simp) (by simp) (by simp)
  inv_val := mat2_ext (by simp) (by simp) (by simp) (by simp)
/-- Involution law `weylSwapGL2 K * weylSwapGL2 K = 1`. -/
@[scoped simp]
theorem weylSwapGL2_mul_self (K : Type*) [CommRing K] : weylSwapGL2 K * weylSwapGL2 K = 1 :=
  mul_inv_cancel (weylSwapGL2 K)
/-- Dihedral Weyl relation `weylSwapGL2 K * diagTorusGL2 a = diagTorusGL2 a⁻¹ * weylSwapGL2 K`. -/
theorem weylSwapGL2_mul_diagTorusGL2 {K : Type*} [CommRing K] (a : Kˣ) :
    weylSwapGL2 K * diagTorusGL2 a = diagTorusGL2 a⁻¹ * weylSwapGL2 K := by
  apply Units.ext
  change (Matrix.of ![![(0 : K), 1], ![1, 0]]) * Matrix.diagonal ![a.val, (a⁻¹).val] =
    Matrix.diagonal ![(a⁻¹).val, a.val] * (Matrix.of ![![(0 : K), 1], ![1, 0]])
  exact mat2_ext (by simp) (by simp) (by simp [Matrix.diagonal_mul]) (by simp [Matrix.diagonal_mul])
private theorem pow_zmod_add {m : ℕ} [NeZero m] {G : Type*} [Group G] {g : G}
    (hg : g ^ m = 1) (i j : ZMod m) : g ^ (i + j).val = g ^ i.val * g ^ j.val := by
  symm
  calc g ^ i.val * g ^ j.val = g ^ ((i.val + j.val) % m + m * ((i.val + j.val) / m)) := by
        rw [← pow_add, Nat.mod_add_div]
    _ = g ^ (i + j).val := by rw [← ZMod.val_add, pow_add, pow_mul, hg, one_pow, mul_one]
private theorem pow_zmod_sub {m : ℕ} [NeZero m] {G : Type*} [Group G] {g : G}
    (hg : g ^ m = 1) (i j : ZMod m) : g ^ (j - i).val = (g ^ i.val)⁻¹ * g ^ j.val :=
  eq_inv_mul_of_mul_eq (by rw [← pow_zmod_add hg i (j - i), add_sub_cancel])
/-- Concrete CM dihedral representation `DihedralGroup m →* GL_2(K)` when `a ^ m = 1`. -/
def dihedralCMRep (m : ℕ) [NeZero m] {K : Type*} [CommRing K] (a : Kˣ) (ha : a ^ m = 1) :
    DihedralGroup m →* Matrix.GeneralLinearGroup (Fin 2) K where
  toFun
    | DihedralGroup.r i => diagTorusGL2 (a ^ i.val)
    | DihedralGroup.sr j => weylSwapGL2 K * diagTorusGL2 (a ^ j.val)
  map_one' := by
    change diagTorusGL2 (a ^ (0 : ZMod m).val) = 1
    rw [ZMod.val_zero, pow_zero, diagTorusGL2_one]
  map_mul' x y := by
    have hsw : ∀ k : ℕ, diagTorusGL2 (a ^ k) * weylSwapGL2 K =
        weylSwapGL2 K * diagTorusGL2 (a ^ k)⁻¹ :=
      fun k ↦ by simpa using (weylSwapGL2_mul_diagTorusGL2 ((a ^ k)⁻¹)).symm
    cases x with
    | r i =>
      cases y with
      | r j =>
        change diagTorusGL2 (a ^ (i + j).val) = diagTorusGL2 (a ^ i.val) * diagTorusGL2 (a ^ j.val)
        rw [pow_zmod_add ha, diagTorusGL2_mul]
      | sr j =>
        change weylSwapGL2 K * diagTorusGL2 (a ^ (j - i).val) =
          diagTorusGL2 (a ^ i.val) * (weylSwapGL2 K * diagTorusGL2 (a ^ j.val))
        rw [pow_zmod_sub ha, diagTorusGL2_mul, ← mul_assoc (diagTorusGL2 (a ^ i.val)), hsw,
          mul_assoc]
    | sr i =>
      cases y with
      | r j =>
        change weylSwapGL2 K * diagTorusGL2 (a ^ (i + j).val) =
          weylSwapGL2 K * diagTorusGL2 (a ^ i.val) * diagTorusGL2 (a ^ j.val)
        rw [pow_zmod_add ha, diagTorusGL2_mul, mul_assoc]
      | sr j =>
        change diagTorusGL2 (a ^ (j - i).val) =
          weylSwapGL2 K * diagTorusGL2 (a ^ i.val) * (weylSwapGL2 K * diagTorusGL2 (a ^ j.val))
        rw [pow_zmod_sub ha, diagTorusGL2_mul, mul_assoc (weylSwapGL2 K),
          ← mul_assoc (diagTorusGL2 (a ^ i.val)), hsw, ← mul_assoc (weylSwapGL2 K),
          ← mul_assoc (weylSwapGL2 K), weylSwapGL2_mul_self, one_mul]
/-- Evaluation of `dihedralCMRep` at `DihedralGroup.sr 0` equals `weylSwapGL2 K`. -/
@[scoped simp]
theorem dihedralCMRep_sr_zero (m : ℕ) [NeZero m] {K : Type*} [CommRing K]
    (a : Kˣ) (ha : a ^ m = 1) : dihedralCMRep m a ha (DihedralGroup.sr 0) = weylSwapGL2 K := by
  change weylSwapGL2 K * diagTorusGL2 (a ^ (0 : ZMod m).val) = weylSwapGL2 K
  rw [ZMod.val_zero, pow_zero, diagTorusGL2_one, mul_one]
/-- Evaluation of `dihedralCMRep` at `DihedralGroup.r 1` when `2 ≤ m` equals `diagTorusGL2 a`. -/
theorem dihedralCMRep_r_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) {K : Type*} [CommRing K]
    (a : Kˣ) (ha : a ^ m = 1) : dihedralCMRep m a ha (DihedralGroup.r 1) = diagTorusGL2 a := by
  have h1m : Fact (1 < m) := ⟨by omega⟩
  change diagTorusGL2 (a ^ (1 : ZMod m).val) = diagTorusGL2 a
  rw [@ZMod.val_one m h1m, pow_one]
/-- Finite dihedral CM subgroup `H ≤ GL_2(K)` given by the image of `dihedralCMRep m a ha`. -/
def dihedralCMSubgroup (m : ℕ) [NeZero m] {K : Type*} [CommRing K] (a : Kˣ) (ha : a ^ m = 1) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) K) := (dihedralCMRep m a ha).range
/-- Lagrange divisibility: `Fintype.card (dihedralCMSubgroup m a ha)` divides `2 * m`. -/
theorem card_dihedralCMSubgroup_dvd (m : ℕ) [NeZero m] {K : Type*} [CommRing K]
    (a : Kˣ) (ha : a ^ m = 1) [Fintype (dihedralCMSubgroup m a ha)] :
    Fintype.card (dihedralCMSubgroup m a ha) ∣ 2 * m := by
  have hcard_eq : Nat.card (DihedralGroup m ⧸ (dihedralCMRep m a ha).ker) =
      Fintype.card (dihedralCMSubgroup m a ha) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange (dihedralCMRep m a ha)).toEquiv
  rw [← DihedralGroup.card (n := m), ← hcard_eq, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_quotient_dvd_card (dihedralCMRep m a ha).ker
/-- `+1`-spectral rank-one idempotent of `weylSwapGL2 K * diagTorusGL2 b⁻¹` when `u + u = 1`. -/
theorem isSpectralRankOne_twistedSwap {K : Type*} [CommRing K] (b : Kˣ) {u : K}
    (hu : u + u = 1) : IsSpectralRankOne (weylSwapGL2 K * diagTorusGL2 b⁻¹)
      (Matrix.of ![![u, u * b.val], ![u * (b⁻¹).val, u]]) := by
  let g := weylSwapGL2 K * diagTorusGL2 b⁻¹
  let G : Matrix (Fin 2) (Fin 2) K := g.val
  let P : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![u, u * b.val], ![u * (b⁻¹).val, u]]
  have hb1 : b.val * (b⁻¹).val = 1 := Units.mul_inv b
  have hb2 : (b⁻¹).val * b.val = 1 := Units.inv_mul b
  have hr1 : IsRankOneIdempotent P := by
    refine ⟨![b.val, 1], ![u * (b⁻¹).val, u], ?_, mat2_ext ?_ (by
      dsimp [P, Matrix.vecMulVec_apply]
      ring) (by simp [P, Matrix.vecMulVec_apply]) (by simp [P, Matrix.vecMulVec_apply])⟩
    · rw [dotProduct, Fin.sum_univ_two]
      dsimp
      linear_combination u * hb2 + hu
    · dsimp [P, Matrix.vecMulVec_apply]
      linear_combination -u * hb1
  have hg2 : g * g = 1 := by
    dsimp [g]
    rw [mul_assoc (weylSwapGL2 K), ← mul_assoc (diagTorusGL2 b⁻¹),
      ← weylSwapGL2_mul_diagTorusGL2 b, ← mul_assoc (weylSwapGL2 K), ← mul_assoc (weylSwapGL2 K),
      weylSwapGL2_mul_self, one_mul, ← diagTorusGL2_mul, mul_inv_cancel, diagTorusGL2_one]
  have hG2 : G * G = 1 := congrArg Units.val hg2
  have hPG : P = u • (1 + G) :=
    mat2_ext (by simp [P, G, g, weylSwapGL2, diagTorusGL2, Matrix.vecMul])
      (by simp [P, G, g, weylSwapGL2, diagTorusGL2, Matrix.vecMul])
      (by simp [P, G, g, weylSwapGL2, diagTorusGL2, Matrix.vecMul])
      (by simp [P, G, g, weylSwapGL2, diagTorusGL2, Matrix.vecMul])
  have h1mP : (1 : Matrix (Fin 2) (Fin 2) K) - P = u • (1 - G) := by
    calc (1 : Matrix (Fin 2) (Fin 2) K) - P = (u + u) • 1 - u • (1 + G) := by rw [hu, one_smul, hPG]
      _ = u • (1 - G) := by
        rw [add_smul, smul_add, smul_sub]
        abel
  have hsq1 : (1 - G) * (1 - G) = (1 - G) + (1 - G) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hG2]
    abel
  have hprod : (u * u) • ((1 - G) * (1 - G)) = 1 - P := by
    rw [hsq1, mul_smul, smul_add, ← add_smul, hu, one_smul, h1mP]
  refine ⟨hr1, 1, -((u * u) • (1 - G)), ?_, ?_, ?_, ?_⟩
  · change G * P = (1 : K) • P
    rw [one_smul, hPG, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hG2, add_comm]
  · change P * G = (1 : K) • P
    rw [one_smul, hPG, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hG2, add_comm]
  · change (G - (1 : K) • 1) * (-((u * u) • (1 - G))) = 1 - P
    rw [one_smul, show G - 1 = -(1 - G) by abel, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      Matrix.mul_smul, hprod]
  · change (-((u * u) • (1 - G))) * (G - (1 : K) • 1) = 1 - P
    rw [one_smul, show G - 1 = -(1 - G) by abel, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      Matrix.smul_mul, hprod]
/-- Full `M_2(K)` spanning by rank-one spectral idempotents of `diag(a, a⁻¹)` and twisted swaps. -/
theorem spansBySpectral_of_torus_and_swap {K : Type*} [Field K]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K)} {a : Kˣ} (ha2 : (a.val : K) ^ 2 ≠ 1)
    {u : K} (hu : u + u = 1) (htor : diagTorusGL2 a ∈ H) (hswap : weylSwapGL2 K ∈ H)
    (htwist : weylSwapGL2 K * diagTorusGL2 a⁻¹ ∈ H) : SpansBySpectralIdempotents H := by
  rw [SpansBySpectralIdempotents, span_eq_top_iff_trace_annihilator]
  intro X hX
  have hane : (a.val : K) ≠ (a⁻¹).val := fun heq ↦
    ha2 (by linear_combination (a.val : K) * heq + Units.mul_inv a)
  have hX00 : X 0 0 = 0 := by
    rw [← tracePairing_single X 0 0, hX _ (mem_spectralIdempotentSet htor
      (isSpectralRankOne_diagonal _ _ rfl 0 fun j hj ↦ by
        fin_cases j
        · exact absurd rfl hj
        · exact hane.symm))]
  have hX11 : X 1 1 = 0 := by
    rw [← tracePairing_single X 1 1, hX _ (mem_spectralIdempotentSet htor
      (isSpectralRankOne_diagonal _ _ rfl 1 fun j hj ↦ by
        fin_cases j
        · exact hane
        · exact absurd rfl hj))]
  have hP1 : Matrix.of ![![u, u], ![u, u]] ∈ spectralIdempotentSet H := by
    simpa [diagTorusGL2_one] using mem_spectralIdempotentSet (H := H)
      (by simpa [diagTorusGL2_one] using hswap) (isSpectralRankOne_twistedSwap (1 : Kˣ) hu)
  have hP2 : Matrix.of ![![u, u * a.val], ![u * (a⁻¹).val, u]] ∈ spectralIdempotentSet H :=
    mem_spectralIdempotentSet htwist (isSpectralRankOne_twistedSwap a hu)
  have hu_ne : u ≠ 0 := fun hu0 ↦ zero_ne_one (by rwa [hu0, add_zero] at hu)
  have hsum1 : X 0 1 + X 1 0 = 0 := by
    have htr := hX _ hP1
    rw [tracePairing_apply, Matrix.trace_fin_two] at htr
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hX00, hX11, zero_mul, zero_add, add_zero] at htr
    exact (mul_eq_zero.mp (by linear_combination htr : u * (X 0 1 + X 1 0) = 0)).resolve_left hu_ne
  have hsum2 : X 0 1 * (a⁻¹).val + X 1 0 * a.val = 0 := by
    have htr := hX _ hP2
    rw [tracePairing_apply, Matrix.trace_fin_two] at htr
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hX00, hX11, zero_mul, zero_add, add_zero] at htr
    exact (mul_eq_zero.mp
      (by linear_combination htr : u * (X 0 1 * (a⁻¹).val + X 1 0 * a.val) = 0)).resolve_left hu_ne
  have hX10_eq : X 1 0 = -X 0 1 := eq_neg_of_add_eq_zero_right hsum1
  have hX01 : X 0 1 = 0 := by
    rw [hX10_eq] at hsum2
    exact (mul_eq_zero.mp
      (by linear_combination hsum2 : ((a⁻¹).val - a.val) * X 0 1 = 0)).resolve_left
      (sub_ne_zero.mpr hane.symm)
  exact mat2_ext hX00 hX01 (by simp [hX10_eq, hX01]) hX11
/-- `dihedralCMSubgroup m a ha` spans `Matrix (Fin 2) (Fin 2) K` when `2 ≤ m` and `a^2 ≠ 1`. -/
theorem spansBySpectral_dihedralCM {m : ℕ} [NeZero m] (hm : 2 ≤ m) {K : Type*} [Field K]
    (a : Kˣ) (ha : a ^ m = 1) (ha2 : (a.val : K) ^ 2 ≠ 1) {u : K} (hu : u + u = 1) :
    SpansBySpectralIdempotents (dihedralCMSubgroup m a ha) := by
  refine spansBySpectral_of_torus_and_swap ha2 hu ⟨DihedralGroup.r 1, dihedralCMRep_r_one hm a ha⟩
    ⟨DihedralGroup.sr 0, dihedralCMRep_sr_zero m a ha⟩ ⟨DihedralGroup.sr (-1), ?_⟩
  change weylSwapGL2 K * diagTorusGL2 (a ^ (-1 : ZMod m).val) = weylSwapGL2 K * diagTorusGL2 a⁻¹
  have hpow : a ^ (-1 : ZMod m).val = a⁻¹ := by
    apply mul_left_cancel (a := a)
    have h1m : Fact (1 < m) := ⟨by omega⟩
    have h1 := (pow_zmod_add ha 1 (-1)).symm
    rw [@ZMod.val_one m h1m, pow_one] at h1
    rw [h1, add_neg_cancel, ZMod.val_zero, pow_zero, mul_inv_cancel]
  rw [hpow]
/-- Main Dihedral Adequacy Theorem: for any odd prime `l` (`3 ≤ l`), `m ≥ 2` with `¬ (l ∣ m)`, and
`a : (ZMod l)ˣ` with `a ^ m = 1` and `(a.val : ZMod l) ^ 2 ≠ 1`, `dihedralCMSubgroup m a ha` is
genuinely Thorne-adequate in `GL_2(ZMod l)`. -/
theorem isThorneAdequate_dihedralCM {l m : ℕ} [Fact l.Prime] [NeZero m] (hl3 : 3 ≤ l)
    (hm : 2 ≤ m) (hndvd : ¬ (l ∣ m)) (a : (ZMod l)ˣ) (ha : a ^ m = 1)
    (ha2 : (a.val : ZMod l) ^ 2 ≠ 1) : IsThorneAdequate (dihedralCMSubgroup m a ha) := by
  classical
  obtain ⟨k, hk⟩ := (Fact.out : l.Prime).odd_of_ne_two (by omega)
  have hu : (((k + 1 : ℕ) : ZMod l) + ((k + 1 : ℕ) : ZMod l)) = 1 := by
    rw [← Nat.cast_add, show (k + 1) + (k + 1) = l + 1 by omega, Nat.cast_add,
      ZMod.natCast_self, zero_add, Nat.cast_one]
  have hndvdH : ¬ (l ∣ Fintype.card (dihedralCMSubgroup m a ha)) := fun hdvd ↦
    not_dvd_two_mul_of_odd_prime hl3 hndvd (dvd_trans hdvd (card_dihedralCMSubgroup_dvd m a ha))
  exact ⟨hasTrivialAdditiveHom_zmod hndvdH,
    hasVanishingAdjointH1_zmod (dihedralCMSubgroup m a ha) hndvdH,
    spansBySpectral_dihedralCM hm a ha ha2 hu⟩
end GHTTAndDihedralCM

/-! ### 5. Closed Ground Realizations (`ZMod 11`, `ZMod 13`, `ℚ`) and Sharpness Counterexamples -/
section GroundRealizationsAndCounterexamples
private theorem prime_eleven : Nat.Prime 11 := by decide
private theorem prime_thirteen : Nat.Prime 13 := by decide
/-- Scoped `Fact (Nat.Prime 11)` instance for closed ground realizations over `ZMod 11`. -/
scoped instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨prime_eleven⟩
/-- Scoped `Fact (Nat.Prime 13)` instance for closed ground realizations over `ZMod 13`. -/
scoped instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨prime_thirteen⟩
/-- Order-`5` unit `3 ∈ (ZMod 11)ˣ` with inverse `4`. -/
def unitThreeMod11 : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩
/-- Ground verification that `unitThreeMod11 ^ 5 = 1` and `(unitThreeMod11⁻¹ : ZMod 11) = 4`. -/
theorem unitThreeMod11_props :
    unitThreeMod11 ^ 5 = 1 ∧ ((unitThreeMod11⁻¹ : (ZMod 11)ˣ) : ZMod 11) = 4 :=
  ⟨by decide, by decide⟩
/-- Closed ground dihedral CM subgroup `D_{10} ≤ GL_2(ZMod 11)`. -/
def dihedralMod11Subgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 11)) :=
  dihedralCMSubgroup 5 unitThreeMod11 unitThreeMod11_props.1
/-- Closed ground producer: `dihedralMod11Subgroup` and its swap conjugate are Thorne-adequate. -/
theorem isThorneAdequate_dihedralMod11 :
    IsThorneAdequate dihedralMod11Subgroup ∧
      IsThorneAdequate (conjSubgroup (weylSwapGL2 (ZMod 11)) dihedralMod11Subgroup) := by
  have hadq : IsThorneAdequate dihedralMod11Subgroup :=
    isThorneAdequate_dihedralCM (three_le_of_ghttBound_le (n := 2) (by decide))
      (by decide) (by decide) unitThreeMod11 unitThreeMod11_props.1 (by decide)
  exact ⟨hadq, isThorneAdequate_conjSubgroup (weylSwapGL2 (ZMod 11)) hadq⟩
/-- Order-`3` unit `3 ∈ (ZMod 13)ˣ` with inverse `9`. -/
def unitThreeMod13 : (ZMod 13)ˣ := ⟨3, 9, by decide, by decide⟩
/-- Ground verification that `unitThreeMod13 ^ 3 = 1` and `(unitThreeMod13⁻¹ : ZMod 13) = 9`. -/
theorem unitThreeMod13_props :
    unitThreeMod13 ^ 3 = 1 ∧ ((unitThreeMod13⁻¹ : (ZMod 13)ˣ) : ZMod 13) = 9 :=
  ⟨by decide, by decide⟩
/-- Closed ground dihedral CM subgroup `D_6 ≤ GL_2(ZMod 13)`. -/
def dihedralMod13Subgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 13)) :=
  dihedralCMSubgroup 3 unitThreeMod13 unitThreeMod13_props.1
/-- Closed ground producer: `dihedralMod13Subgroup` and its swap conjugate are Thorne-adequate. -/
theorem isThorneAdequate_dihedralMod13 :
    IsThorneAdequate dihedralMod13Subgroup ∧
      IsThorneAdequate (conjSubgroup (weylSwapGL2 (ZMod 13)) dihedralMod13Subgroup) ∧
      diagTorusGL2 unitThreeMod13 ∈ dihedralMod13Subgroup := by
  have hadq : IsThorneAdequate dihedralMod13Subgroup :=
    isThorneAdequate_dihedralCM (three_le_of_ghttBound_le (n := 2) (by decide))
      (by decide) (by decide) unitThreeMod13 unitThreeMod13_props.1 (by decide)
  exact ⟨hadq, isThorneAdequate_conjSubgroup (weylSwapGL2 (ZMod 13)) hadq,
    ⟨DihedralGroup.r 1, dihedralCMRep_r_one (by decide) unitThreeMod13 unitThreeMod13_props.1⟩⟩
private theorem monomialMat3_mul_raw (σ₁ σ₂ : Equiv.Perm (Fin 3)) (e₁ e₂ : Fin 3 → ZMod 3) :
    (Matrix.of fun i j ↦ if j = σ₁ i then (3 : ZMod 13) ^ (e₁ i).val else 0) *
      (Matrix.of fun i j ↦ if j = σ₂ i then (3 : ZMod 13) ^ (e₂ i).val else 0) =
      Matrix.of fun i j ↦ if j = (σ₂ * σ₁) i then (3 : ZMod 13) ^ (e₁ i + e₂ (σ₁ i)).val else 0 :=
  Matrix.ext fun i k ↦ by
    simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [Finset.sum_eq_single (σ₁ i) (fun b _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_univ (σ₁ i)) h)]
    simp only [↓reduceIte]
    by_cases hk : k = σ₂ (σ₁ i)
    · subst hk
      simp only [↓reduceIte]
      exact (congrArg Units.val (pow_zmod_add unitThreeMod13_props.1 (e₁ i) (e₂ (σ₁ i)))).symm
    · simp [hk]
/-- Cube-root monomial `3 × 3` matrix in `GL_3(ZMod 13)` attached to `p`. -/
def monomialCubeRoot3 (p : Equiv.Perm (Fin 3) × (Fin 3 → ZMod 3)) :
    Matrix.GeneralLinearGroup (Fin 3) (ZMod 13) where
  val := Matrix.of fun i j ↦ if j = p.1 i then (3 : ZMod 13) ^ (p.2 i).val else 0
  inv := Matrix.of fun i j ↦ if j = (p.1⁻¹) i then (3 : ZMod 13) ^ (-p.2 (p.1⁻¹ i)).val else 0
  val_inv := by
    rw [monomialMat3_mul_raw, inv_mul_cancel]
    exact Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply, eq_comm]
  inv_val := by
    rw [monomialMat3_mul_raw, mul_inv_cancel]
    exact Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply, eq_comm]
/-- Identity and multiplication laws for `monomialCubeRoot3`. -/
theorem monomialCubeRoot3_mul_and_one (p q : Equiv.Perm (Fin 3) × (Fin 3 → ZMod 3)) :
    monomialCubeRoot3 (1, 0) = 1 ∧ monomialCubeRoot3 p * monomialCubeRoot3 q =
      monomialCubeRoot3 (q.1 * p.1, fun i ↦ p.2 i + q.2 (p.1 i)) :=
  ⟨Units.ext (Matrix.ext fun _ _ ↦ by simp [monomialCubeRoot3, Matrix.one_apply, eq_comm]),
    Units.ext (monomialMat3_mul_raw p.1 q.1 p.2 q.2)⟩
/-- Injectivity of `monomialCubeRoot3`. -/
theorem monomialCubeRoot3_injective : Function.Injective monomialCubeRoot3 := by
  have hnz : ∀ x : ZMod 3, (3 : ZMod 13) ^ x.val ≠ 0 := by decide
  have hinj3 : ∀ x y : ZMod 3, (3 : ZMod 13) ^ x.val = (3 : ZMod 13) ^ y.val → x = y := by decide
  rintro ⟨σ₁, e₁⟩ ⟨σ₂, e₂⟩ heq
  have hsigma : σ₁ = σ₂ := Equiv.ext fun i ↦ by
    have hent :=
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin 3) (ZMod 13) ↦ g.val i (σ₁ i)) heq
    simp only [monomialCubeRoot3, Matrix.of_apply] at hent
    by_cases h : σ₁ i = σ₂ i
    · exact h
    · simp only [↓reduceIte, h] at hent
      exact absurd hent (hnz (e₁ i))
  subst hsigma
  refine Prod.ext rfl (funext fun i ↦ hinj3 (e₁ i) (e₂ i) ?_)
  simpa [monomialCubeRoot3] using
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin 3) (ZMod 13) ↦ g.val i (σ₁ i)) heq
/-- Closed ground rank-`3` monomial subgroup `M_3(μ_3) ≤ GL_3(ZMod 13)` of order `162`. -/
def monomialRank3Mod13Subgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod 13)) where
  carrier := Set.range monomialCubeRoot3
  one_mem' := ⟨(1, 0), (monomialCubeRoot3_mul_and_one (1, 0) (1, 0)).1⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨(q.1 * p.1, fun i ↦ p.2 i + q.2 (p.1 i)), (monomialCubeRoot3_mul_and_one p q).2.symm⟩
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨(p.1⁻¹, fun i ↦ -p.2 (p.1⁻¹ i)), mul_left_cancel (a := monomialCubeRoot3 p) ?_⟩
    have hpair : (p.1⁻¹ * p.1, fun i ↦ p.2 i + -p.2 (p.1⁻¹ (p.1 i))) = (1, 0) := by
      refine Prod.ext (inv_mul_cancel p.1) (funext fun x ↦ ?_)
      change p.2 x + -p.2 ((p.1⁻¹ * p.1) x) = 0
      rw [inv_mul_cancel, Equiv.Perm.one_apply, add_neg_cancel]
    rw [mul_inv_cancel, (monomialCubeRoot3_mul_and_one p _).2, hpair,
      (monomialCubeRoot3_mul_and_one (1, 0) (1, 0)).1]
/-- Computable `Fintype` instance on `monomialRank3Mod13Subgroup`. -/
scoped instance instFintypeMonomialRank3Mod13 : Fintype monomialRank3Mod13Subgroup :=
  Fintype.ofSurjective (fun p ↦ ⟨monomialCubeRoot3 p, ⟨p, rfl⟩⟩) fun ⟨_, p, rfl⟩ ↦ ⟨p, rfl⟩
/-- Exact cardinality `Fintype.card monomialRank3Mod13Subgroup = 162`. -/
theorem card_monomialRank3Mod13Subgroup : Fintype.card monomialRank3Mod13Subgroup = 162 := by
  let e : (Equiv.Perm (Fin 3) × (Fin 3 → ZMod 3)) ≃ monomialRank3Mod13Subgroup :=
    Equiv.ofBijective (fun p ↦ ⟨monomialCubeRoot3 p, ⟨p, rfl⟩⟩)
      ⟨fun _ _ h ↦ monomialCubeRoot3_injective (Subtype.ext_iff.mp h), fun ⟨_, p, rfl⟩ ↦ ⟨p, rfl⟩⟩
  rw [(Fintype.card_congr e).symm, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]
  decide
/-- Closed ground producer in rank `n = 3`: `monomialRank3Mod13Subgroup` is genuinely
Thorne-adequate in `GL_3(ZMod 13)` (`ghttBound 3 = 12 ≤ 13`, `|H| = 162`). -/
theorem isThorneAdequate_monomialRank3Mod13 : IsThorneAdequate monomialRank3Mod13Subgroup := by
  have hndvd : ¬ (13 ∣ Fintype.card monomialRank3Mod13Subgroup) := by
    rw [card_monomialRank3Mod13Subgroup]
    decide
  refine ⟨hasTrivialAdditiveHom_zmod hndvd,
    hasVanishingAdjointH1_zmod monomialRank3Mod13Subgroup hndvd, ?_⟩
  rw [SpansBySpectralIdempotents, span_eq_top_iff_trace_annihilator]
  intro X hX
  have hdiag : ∀ i : Fin 3, X i i = 0 := fun i ↦ by
    let g₀ := monomialCubeRoot3 (1, ![0, 1, 2])
    have hg₀_diag : g₀.val = Matrix.diagonal ![1, 3, 9] := by decide
    have hsep3 : ∀ r j : Fin 3, j ≠ r → (![(1 : ZMod 13), 3, 9] j) ≠ (![1, 3, 9] r) := by decide
    rw [← tracePairing_single X i i, hX _ (mem_spectralIdempotentSet
      (H := monomialRank3Mod13Subgroup) ⟨(1, ![0, 1, 2]), rfl⟩
      (isSpectralRankOne_diagonal g₀ ![1, 3, 9] hg₀_diag i (hsep3 i)))]
  have hlin : ∀ a b : ZMod 13, 7 * (a + b) = 0 → 11 * a + 8 * b = 0 → a = 0 ∧ b = 0 := by
    intro a b hs1 hs2
    have hb : b = -a := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hs1).resolve_left (by decide))
    rw [hb] at hs2
    have ha0 : a = 0 :=
      (mul_eq_zero.mp (by linear_combination hs2 : (3 : ZMod 13) * a = 0)).resolve_left (by decide)
    exact ⟨ha0, by rw [hb, ha0, neg_zero]⟩
  have htr0 : ∀ P ∈ spectralIdempotentSet monomialRank3Mod13Subgroup,
      (X * P) 0 0 + (X * P) 1 1 + (X * P) 2 2 = 0 :=
    fun P hP ↦ by simpa [tracePairing_apply, Matrix.trace_fin_three] using hX P hP
  have h01a := htr0 (Matrix.of ![![7, 7, 0], ![7, 7, 0], ![0, 0, 0]])
    ⟨_, ⟨(Equiv.swap 0 1, ![0, 0, 1]), rfl⟩, ⟨![1, 1, 0], ![7, 7, 0], by decide, by decide⟩, 1,
      Matrix.of ![![3, 10, 0], ![10, 3, 0], ![0, 0, 7]], by decide, by decide, by decide, by decide⟩
  have h01b := htr0 (Matrix.of ![![7, 8, 0], ![11, 7, 0], ![0, 0, 0]])
    ⟨_, ⟨(Equiv.swap 0 1, ![1, 2, 1]), rfl⟩, ⟨![3, 1, 0], ![11, 7, 0], by decide, by decide⟩, 1,
      Matrix.of ![![3, 4, 0], ![12, 3, 0], ![0, 0, 7]], by decide, by decide, by decide, by decide⟩
  have h02a := htr0 (Matrix.of ![![7, 0, 7], ![0, 0, 0], ![7, 0, 7]])
    ⟨_, ⟨(Equiv.swap 0 2, ![0, 1, 0]), rfl⟩, ⟨![1, 0, 1], ![7, 0, 7], by decide, by decide⟩, 1,
      Matrix.of ![![3, 0, 10], ![0, 7, 0], ![10, 0, 3]], by decide, by decide, by decide, by decide⟩
  have h02b := htr0 (Matrix.of ![![7, 0, 8], ![0, 0, 0], ![11, 0, 7]])
    ⟨_, ⟨(Equiv.swap 0 2, ![1, 1, 2]), rfl⟩, ⟨![3, 0, 1], ![11, 0, 7], by decide, by decide⟩, 1,
      Matrix.of ![![3, 0, 4], ![0, 7, 0], ![12, 0, 3]], by decide, by decide, by decide, by decide⟩
  have h12a := htr0 (Matrix.of ![![0, 0, 0], ![0, 7, 7], ![0, 7, 7]])
    ⟨_, ⟨(Equiv.swap 1 2, ![1, 0, 0]), rfl⟩, ⟨![0, 1, 1], ![0, 7, 7], by decide, by decide⟩, 1,
      Matrix.of ![![7, 0, 0], ![0, 3, 10], ![0, 10, 3]], by decide, by decide, by decide, by decide⟩
  have h12b := htr0 (Matrix.of ![![0, 0, 0], ![0, 7, 8], ![0, 11, 7]])
    ⟨_, ⟨(Equiv.swap 1 2, ![1, 1, 2]), rfl⟩, ⟨![0, 3, 1], ![0, 11, 7], by decide, by decide⟩, 1,
      Matrix.of ![![7, 0, 0], ![0, 3, 4], ![0, 12, 3]], by decide, by decide, by decide, by decide⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val,
    hdiag 0, hdiag 1, hdiag 2] at h01a h01b h02a h02b h12a h12b
  have hoff01 := hlin (X 0 1) (X 1 0) (by linear_combination h01a) (by linear_combination h01b)
  have hoff02 := hlin (X 0 2) (X 2 0) (by linear_combination h02a) (by linear_combination h02b)
  have hoff12 := hlin (X 1 2) (X 2 1) (by linear_combination h12a) (by linear_combination h12b)
  ext i j
  fin_cases i
  · fin_cases j
    · exact hdiag 0
    · exact hoff01.1
    · exact hoff02.1
  · fin_cases j
    · exact hoff01.2
    · exact hdiag 1
    · exact hoff12.1
  · fin_cases j
    · exact hoff02.2
    · exact hoff12.2
    · exact hdiag 2
/-- Rational unit `2 ∈ ℚˣ` with inverse `2⁻¹` for characteristic-zero ground realizations. -/
def ratUnitTwo : ℚˣ := ⟨2, 2⁻¹, by norm_num, by norm_num⟩
/-- Ground verification of `(ratUnitTwo : ℚ) = 2` and `(ratUnitTwo⁻¹ : ℚ) = 2⁻¹`. -/
theorem ratUnitTwo_vals :
    (ratUnitTwo : ℚ) = 2 ∧ ((ratUnitTwo⁻¹ : ℚˣ) : ℚ) = 2⁻¹ := by norm_num [ratUnitTwo]
/-- Rational dihedral subgroup of `GL_2(ℚ)` generated by `diagTorusGL2 ratUnitTwo` and swap. -/
def ratDihedralSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ) :=
  Subgroup.closure
    {diagTorusGL2 ratUnitTwo, weylSwapGL2 ℚ, weylSwapGL2 ℚ * diagTorusGL2 ratUnitTwo⁻¹}
/-- Closed characteristic-zero ground producer for `ratDihedralSubgroup` over `ℚ`. -/
theorem spansBySpectral_ratDihedral :
    SpansBySpectralIdempotents ratDihedralSubgroup ∧
      SpansBySpectralIdempotents (conjSubgroup (weylSwapGL2 ℚ) ratDihedralSubgroup) ∧
      diagTorusGL2 ratUnitTwo ∈ ratDihedralSubgroup := by
  have hsp : SpansBySpectralIdempotents ratDihedralSubgroup := by
    refine spansBySpectral_of_torus_and_swap (a := ratUnitTwo) (u := (2 : ℚ)⁻¹) ?_ (by norm_num)
      (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))
    change (2 : ℚ) ^ 2 ≠ 1
    norm_num
  exact ⟨hsp, spansBySpectral_conjSubgroup (weylSwapGL2 ℚ) hsp, Subgroup.subset_closure (by simp)⟩
/-- Closed ground producers exercising `tracelessPart`, `kroneckerMat`, and `blockUpperLeft`. -/
theorem ground_matrix_ops_rat_and_mod11 :
    tracelessPart 2 (by norm_num : (2 : ℚ) ≠ 0) (Matrix.of ![![(3 : ℚ), 1], ![0, 1]]) =
        Matrix.of ![![(1 : ℚ), 1], ![0, -1]] ∧
      (kroneckerMat (Matrix.single (0 : Fin 2) 0 (1 : ℚ))
        (Matrix.single (1 : Fin 2) 1 (1 : ℚ))).trace = 1 ∧
      (blockUpperLeft (n := 2) (Matrix.single (0 : Fin 2) 0 (1 : ZMod 11))).trace = 1 ∧
      weylSwapGL2 (ZMod 13) ∈ dihedralMod13Subgroup := by
  refine ⟨mat2_ext ?_ (by simp [tracelessPart, Matrix.trace_fin_two])
    (by simp [tracelessPart, Matrix.trace_fin_two]) ?_,
    by rw [trace_kroneckerMat, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, mul_one],
    by rw [trace_blockUpperLeft, Matrix.trace_single_eq_same],
    ⟨DihedralGroup.sr 0, dihedralCMRep_sr_zero 3 unitThreeMod13 unitThreeMod13_props.1⟩⟩
  · simp [tracelessPart, Matrix.trace_fin_two]
    norm_num
  · simp [tracelessPart, Matrix.trace_fin_two]
    norm_num
/-- Closed ground cocycle, coboundary, and rational dihedral producers. -/
theorem ground_cocycles_mod11 :
    IsGroupCocycle (ZMod 11)ˣ (ZMod 11) (coboundaryOf (ZMod 11)ˣ (1 : ZMod 11)) ∧
      IsGroupCoboundary (ZMod 11)ˣ (ZMod 11) (coboundaryOf (ZMod 11)ˣ (1 : ZMod 11)) ∧
      IsAdjointTracelessCocycle dihedralMod11Subgroup
        (adjointCoboundary dihedralMod11Subgroup (Matrix.single 0 1 1)) ∧
      weylSwapGL2 ℚ ∈ ratDihedralSubgroup :=
  ⟨isGroupCocycle_coboundaryOf (ZMod 11)ˣ 1, isGroupCoboundary_coboundaryOf (ZMod 11)ˣ 1,
    isAdjointTracelessCocycle_cob dihedralMod11Subgroup (Matrix.single 0 1 1),
    Subgroup.subset_closure (by simp)⟩
private theorem unipotentMat2_mul {K : Type*} [CommRing K] (a b : K) :
    Matrix.of ![![(1 : K), a], ![0, 1]] * Matrix.of ![![(1 : K), b], ![0, 1]] =
      Matrix.of ![![(1 : K), a + b], ![0, 1]] :=
  mat2_ext (by simp) (by
      simp only [Matrix.of_apply, Matrix.cons_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.vecMul]
      simp
      ring) (by simp) (by simp)
/-- Counterexample `(A)` homomorphism: upper-triangular unipotent subgroup `(K, +) ↪ GL_2(K)`. -/
def unipotentUpperGL2 (K : Type*) [CommRing K] :
    Multiplicative K →* Matrix.GeneralLinearGroup (Fin 2) K where
  toFun t :=
    { val := Matrix.of ![![1, Multiplicative.toAdd t], ![0, 1]]
      inv := Matrix.of ![![1, -Multiplicative.toAdd t], ![0, 1]]
      val_inv := by
        rw [unipotentMat2_mul, add_neg_cancel]
        exact mat2_ext rfl rfl rfl rfl
      inv_val := by
        rw [unipotentMat2_mul, neg_add_cancel]
        exact mat2_ext rfl rfl rfl rfl }
  map_one' := Units.ext (mat2_ext rfl (by simp) rfl rfl)
  map_mul' s t := Units.ext (by
    change Matrix.of ![![(1 : K), Multiplicative.toAdd (s * t)], ![0, 1]] = _
    rw [toAdd_mul, ← unipotentMat2_mul]
    rfl)
/-- Upper-triangular unipotent subgroup `U(K) ≤ GL_2(K)`. -/
def unipotentUpperSubgroup (K : Type*) [CommRing K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) K) := (unipotentUpperGL2 K).range
/-- Computable `Fintype` instance on `unipotentUpperSubgroup (ZMod p)`. -/
scoped instance instFintypeUnipotentZMod (p : ℕ) [NeZero p] :
    Fintype (unipotentUpperSubgroup (ZMod p)) :=
  Fintype.ofSurjective (unipotentUpperGL2 (ZMod p)).rangeRestrict
    (unipotentUpperGL2 (ZMod p)).rangeRestrict_surjective
/-- Exact cardinality `Fintype.card (unipotentUpperSubgroup (ZMod p)) = p` (divisible by `p`). -/
theorem card_unipotentUpper_zmod (p : ℕ) [NeZero p] :
    Fintype.card (unipotentUpperSubgroup (ZMod p)) = p := by
  have hinj : Function.Injective (unipotentUpperGL2 (ZMod p)) := fun s t hst ↦
    Multiplicative.toAdd.injective
      (congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) ↦ g.val 0 1) hst)
  let e : Multiplicative (ZMod p) ≃ unipotentUpperSubgroup (ZMod p) :=
    Equiv.ofBijective (unipotentUpperGL2 (ZMod p)).rangeRestrict
      ⟨fun _ _ h ↦ hinj (Subtype.ext_iff.mp h),
        (unipotentUpperGL2 (ZMod p)).rangeRestrict_surjective⟩
  rw [(Fintype.card_congr e).symm, Fintype.card_congr Multiplicative.toAdd]
  exact ZMod.card p
/-- Upper-right shear coordinate `g ↦ g_{0,1}` as an additive map `unipotentUpperSubgroup K → K`. -/
def unipotentShearHom (K : Type*) [CommRing K] (g : unipotentUpperSubgroup K) : K := g.1.val 0 1
/-- Additivity of `unipotentShearHom`. -/
theorem unipotentShearHom_mul (K : Type*) [CommRing K] (g h : unipotentUpperSubgroup K) :
    unipotentShearHom K (g * h) = unipotentShearHom K g + unipotentShearHom K h := by
  obtain ⟨s, hs⟩ := g.2
  obtain ⟨t, ht⟩ := h.2
  have hgh : (g * h).1 = unipotentUpperGL2 K (s * t) := by
    rw [Subgroup.coe_mul, ← hs, ← ht, ← map_mul]
  change (g * h).1.val 0 1 = g.1.val 0 1 + h.1.val 0 1
  rw [hgh, ← hs, ← ht]
  simp [unipotentUpperGL2, toAdd_mul]
/-- Closed ground producer on `unipotentUpperSubgroup (ZMod 11)` and `unipotentShearHom`. -/
theorem ground_unipotentMod11_shear :
    Fintype.card (unipotentUpperSubgroup (ZMod 11)) = 11 ∧ unipotentUpperGL2 (ZMod 11) 1 = 1 ∧
      IsRankOneIdempotent (Matrix.single (0 : Fin 3) 0 (1 : ℚ)) ∧
      unipotentShearHom (ZMod 11)
        ⟨unipotentUpperGL2 (ZMod 11) (Multiplicative.ofAdd 1), ⟨Multiplicative.ofAdd 1, rfl⟩⟩ =
        1 := ⟨card_unipotentUpper_zmod 11, map_one _, isRankOneIdempotent_single 0, by decide⟩
/-- Jordan-scalar obstruction: if `(g - c • 1)² = 0` in rank `n ≥ 2` over `[Field K]`, then `g`
has no simple rank-one spectral idempotent. -/
theorem not_isSpectralRankOne_of_sq_zero {n : ℕ} {K : Type*} [Field K] (hn : 2 ≤ n)
    {g : Matrix.GeneralLinearGroup (Fin n) K} {c : K}
    (hsq : (g.val - c • 1) * (g.val - c • 1) = 0) {P : Matrix (Fin n) (Fin n) K} :
    ¬ IsSpectralRankOne g P := by
  rintro ⟨hr1, α, R, hgP, _, hgR, _⟩
  let N : Matrix (Fin n) (Fin n) K := g.val - c • 1
  have hNP : N * P = (α - c) • P := by
    rw [Matrix.sub_mul, hgP, Matrix.smul_mul, Matrix.one_mul, sub_smul]
  have hN2P : (α - c) ^ 2 • P = 0 := by
    calc (α - c) ^ 2 • P = (α - c) • (N * P) := by rw [sq, mul_smul, hNP]
      _ = N * (N * P) := by rw [← Matrix.mul_smul, hNP]
      _ = 0 := by rw [← Matrix.mul_assoc, hsq, Matrix.zero_mul]
  have hα : α = c := by
    by_contra hne
    have hP0 := (smul_eq_zero.mp hN2P).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hne))
    have htr1 := (isRankOneIdempotent_idem_trace hr1).2
    rw [hP0, Matrix.trace_zero] at htr1
    exact zero_ne_one htr1
  rw [hα, sub_self, zero_smul] at hNP
  rw [hα] at hgR
  have hN0 : N = 0 := by
    have hmul : N * (1 - P) = 0 := by rw [← hgR, ← Matrix.mul_assoc, hsq, Matrix.zero_mul]
    rwa [Matrix.mul_sub, Matrix.mul_one, hNP, sub_zero] at hmul
  rw [show g.val - c • 1 = 0 from hN0, Matrix.zero_mul] at hgR
  exact not_isRankOneIdempotent_one hn ((sub_eq_zero.mp hgR.symm).symm ▸ hr1)
/-- Counterexample `(A)`: `unipotentUpperSubgroup K` violates `(i)`, `(iii)`, and adequacy. -/
theorem not_adequate_unipotent (K : Type*) [Field K] :
    ¬ HasTrivialAdditiveHom (unipotentUpperSubgroup K) K ∧
      ¬ SpansBySpectralIdempotents (unipotentUpperSubgroup K) ∧
      ¬ IsThorneAdequate (unipotentUpperSubgroup K) := by
  have hnot1 : ¬ HasTrivialAdditiveHom (unipotentUpperSubgroup K) K := fun htriv ↦
    one_ne_zero (congrFun (htriv (unipotentShearHom K) (unipotentShearHom_mul K))
      ⟨unipotentUpperGL2 K (Multiplicative.ofAdd 1), ⟨Multiplicative.ofAdd 1, rfl⟩⟩)
  have hnot3 : ¬ SpansBySpectralIdempotents (unipotentUpperSubgroup K) := by
    rw [SpansBySpectralIdempotents, span_eq_top_iff_trace_annihilator]
    refine fun hann ↦ one_ne_zero (congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1)
      (hann (Matrix.single 0 1 1) ?_))
    rintro P ⟨_, ⟨t, rfl⟩, hspec⟩
    refine False.elim (not_isSpectralRankOne_of_sq_zero (by decide) (c := 1) ?_ hspec)
    rw [one_smul]
    exact mat2_ext (by simp [unipotentUpperGL2, Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [unipotentUpperGL2, Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [unipotentUpperGL2, Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [unipotentUpperGL2, Matrix.mul_apply, Fin.sum_univ_two])
  exact ⟨hnot1, hnot3, fun hadq ↦ hnot1 hadq.1⟩
/-- Counterexample `(B)`: central scalar subgroup `Z_n(K) = {c • I_n | c ∈ Kˣ} ≤ GL_n(K)`. -/
def centralScalarSubgroup (n : ℕ) (K : Type*) [CommRing K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  (Matrix.GeneralLinearGroup.scalar (Fin n)).range
/-- Closed characteristic-zero rank-`3` ground producers over `ℚ`. -/
theorem ground_rank3_rat_ops :
    matrixTraceMap 3 ℚ (1 : Matrix (Fin 3) (Fin 3) ℚ) = 3 ∧
      tracelessPart 3 (by norm_num : (3 : ℚ) ≠ 0) 1 ∈ tracelessMatSubmodule 3 ℚ ∧
      tracePairing 3 ℚ (1 : Matrix (Fin 3) (Fin 3) ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ) = 3 ∧
      Matrix.GeneralLinearGroup.scalar (Fin 3) ratUnitTwo ∈ centralScalarSubgroup 3 ℚ :=
  ⟨by simp, (tracelessPart_mem_and_idem (by norm_num : (3 : ℚ) ≠ 0) 1).1,
    by simp [Matrix.trace_one], ⟨ratUnitTwo, rfl⟩⟩
/-- Ground producer on `centralScalarSubgroup 2 (ZMod 11)`: `(i)` and `(ii)` hold at `l = 11`. -/
theorem cohomVanish_centralScalarMod11 :
    HasTrivialAdditiveHom (centralScalarSubgroup 2 (ZMod 11)) (ZMod 11) ∧
      HasVanishingAdjointH1 (centralScalarSubgroup 2 (ZMod 11)) := by
  classical
  have hndvd : ¬ (11 ∣ Fintype.card (centralScalarSubgroup 2 (ZMod 11))) := by
    let scHom := Matrix.GeneralLinearGroup.scalar (Fin 2) (R := ZMod 11)
    let e : (ZMod 11)ˣ ≃ centralScalarSubgroup 2 (ZMod 11) := Equiv.ofBijective scHom.rangeRestrict
      ⟨fun _ _ h ↦ Units.ext (congrArg (fun g ↦ g.val 0 0) (Subtype.ext_iff.mp h)),
        scHom.rangeRestrict_surjective⟩
    rw [(Fintype.card_congr e).symm, ZMod.card_units_eq_totient, Nat.totient_prime prime_eleven]
    omega
  exact ⟨hasTrivialAdditiveHom_zmod hndvd,
    hasVanishingAdjointH1_zmod (centralScalarSubgroup 2 (ZMod 11)) hndvd⟩
/-- Closed ground producers for `IsRankOneIdempotent`, `spectralIdempotentSet`, and scalars. -/
theorem ground_spectral_and_scalar_mod11 :
    IsRankOneIdempotent (Matrix.single (0 : Fin 2) 0 (1 : ZMod 11)) ∧
      Matrix.single (0 : Fin 2) 0 (1 : ZMod 11) ∈ spectralIdempotentSet dihedralMod11Subgroup ∧
      Matrix.GeneralLinearGroup.scalar (Fin 2) unitThreeMod11 ∈
        centralScalarSubgroup 2 (ZMod 11) ∧
      unipotentUpperGL2 ℚ 1 = 1 := by
  refine ⟨isRankOneIdempotent_single 0, ⟨diagTorusGL2 unitThreeMod11,
    ⟨DihedralGroup.r 1, dihedralCMRep_r_one (by decide) unitThreeMod11 unitThreeMod11_props.1⟩,
    isSpectralRankOne_diagonal _ _ rfl 0 ?_⟩, ⟨unitThreeMod11, rfl⟩, map_one _⟩
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · decide
/-- Off-diagonal pairing vanishes and `centralScalarSubgroup 2 K` fails `(iii)` and adequacy. -/
theorem not_spansBySpectral_centralScalar (K : Type*) [Field K]
    {g : Matrix.GeneralLinearGroup (Fin 2) K} (hg : g ∈ centralScalarSubgroup 2 K) :
    tracePairing 2 K (Matrix.single 0 1 (1 : K)) g.val = 0 ∧
      ¬ SpansBySpectralIdempotents (centralScalarSubgroup 2 K) ∧
      ¬ IsThorneAdequate (centralScalarSubgroup 2 K) := by
  have hoff : tracePairing 2 K (Matrix.single 0 1 (1 : K)) g.val = 0 := by
    obtain ⟨c, rfl⟩ := hg
    rw [tracePairing_symm, tracePairing_single]
    rfl
  have hnot_span : ¬ SpansBySpectralIdempotents (centralScalarSubgroup 2 K) := by
    rw [SpansBySpectralIdempotents, span_eq_top_iff_trace_annihilator]
    refine fun hann ↦ one_ne_zero (congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1)
      (hann (Matrix.single 0 1 1) ?_))
    rintro P ⟨_, ⟨c, rfl⟩, hspec⟩
    refine False.elim (not_isSpectralRankOne_of_sq_zero (by decide) (c := c.val) ?_ hspec)
    have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2) c).val - c.val • 1 = 0 :=
      Matrix.ext fun _ _ ↦ by simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc, Matrix.zero_mul]
  exact ⟨hoff, hnot_span, fun hadq ↦ hnot_span hadq.2.2⟩
/-- Counterexample `(C)` (positive ground): `ghttBound 2 = 10 ≤ 11` and `ghttBound 3 = 12 ≤ 13`. -/
theorem ghttBound_sharpness_positive :
    ghttBound 2 = 10 ∧ ghttBound 2 ≤ 11 ∧ ghttBound 3 = 12 ∧ ghttBound 3 ≤ 13 := by decide
/-- Counterexample `(C)` (threshold failures): `l = 7` fails in rank `2`, `l = 11` in rank `3`. -/
theorem ghttBound_sharpness_failures : ¬ (ghttBound 2 ≤ 7) ∧ ¬ (ghttBound 3 ≤ 11) := by decide
end GroundRealizationsAndCounterexamples
end NumberTheory.GaloisDeformation.AdequateCohomVanish
