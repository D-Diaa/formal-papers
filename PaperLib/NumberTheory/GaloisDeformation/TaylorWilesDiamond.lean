module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Taylor–Wiles Diamond Algebras, Trace-Zero Adjoint Splitting, and CM Automorphy Lifting

This module develops the algebraic core of the Taylor–Wiles–Kisin diamond patching method and
Thorne's adequacy framework for polarized conjugate-self-dual ordinary Galois representations:

1. **Trace-zero adjoint splitting and Thorne's adequacy pairing**:
   Over any field `k` and rank `n : ℕ`, we define `traceZeroSubmodule k n` and
   `scalarMatSubmodule k n`, proving `Module.finrank k (traceZeroSubmodule k n) = n ^ 2 - 1`
   (`1 ≤ n`), commutator closure, and `GL_n(k)`-conjugation invariance. Under `(hnk : (n : k) ≠ 0)`
   (automatic for prime `l > n ≥ 1`), we build `traceZeroProj hnk`, prove `IsCompl`, establish
   nondegeneracy of `traceForm k n` on `M_n(k)` and `traceZeroSubmodule k n`, and prove that any
   `IsAdequateSpan` set separates every nonzero trace-zero matrix via `traceZeroProj hnk`.
2. **Taylor–Wiles diamond group algebras and coinvariant specialization**:
   For `R` and abelian `Δ`, we define `diamondAugHom R Δ` and `diamondAugIdeal R Δ`, prove
   generation by `{single δ 1 - 1 | δ : Δ}`, construct `diamondCoinvEquiv R Δ`, compute
   `Module.finrank K (Fin r → MonoidAlgebra K Δ)`, and analyze `diamondCoinvProj R Δ r`.
3. **Patched free-module faithfulness and polarized CM ordinary automorphy lifting**:
   Any surjective `π : S →+* T` acting compatibly on `Fin r → S` (`1 ≤ r`) is an isomorphism
   (`patchedHeckeIso`), descending mod `diamondAugIdeal R Δ` to `patchedBaseIso` and
   `patchedCoinvIso`, yielding unique Hecke specialization and polarized CM trace lifting.
4. **Concrete non-scalar ground producers and sharpness obstructions**:
   We build explicit non-scalar rank-2 and rank-3 instances (`cmLiftInt`, `cmLiftQuinary`,
   `cmLiftRat`) and prove characteristic-`2` splitting failure and torsion non-faithfulness.

## Main declarations

* `traceZeroSubmodule`, `scalarMatSubmodule`, `traceZeroProj`, `isCompl_scalar_traceZero`,
  `traceForm`, `traceForm_restrict_nondeg`, `IsAdequateSpan`, `thorne_adequacy_separation`.
* `diamondAugHom`, `diamondAugIdeal`, `sub_single_aug_mem_span`, `diamondAugIdeal_eq_span`,
  `diamondCoinvEquiv`, `finrank_freeDiamondModule`, `diamondCoinvProj`, `freeCoinvEquiv`.
* `patchedHeckeIso`, `patchedBaseIso`, `patchedCoinvIso`, `PolarizedCMLift`,
  `IsPolarizedOrdCMLift`, `heckeSpecHom`, `cm_ordinary_automorphy_lifting`.
* `cmLiftInt`, `cmLiftQuinary`, `cmLiftRat`, `not_disjoint_scalar_char_two`,
  `traceForm_degenerate_char_two`, `not_injective_intCast_five`.

## References

* J. Thorne (2012), *On the automorphy of l-adic Galois representations with small residual image*,
  Journal of the Institute of Mathematics of Jussieu 11, 855–920, Sections 2 and 7.
* T. Barnet-Lamb, T. Gee, and D. Geraghty (2011), *The Sato–Tate conjecture for Hilbert modular
  forms*, Journal of the American Mathematical Society 24, 411–469, Sections 2 and 3.
-/

@[expose] public section

open Matrix

namespace NumberTheory.GaloisDeformation.TaylorWilesDiamond

/-! ### 1. Trace-zero adjoint splitting and Thorne's adequacy criterion -/

section TraceZeroSplitting

/-- Submodule of `n × n` matrices over `k` with vanishing trace, modeling `𝔰𝔩_n(k)`. -/
def traceZeroSubmodule (k : Type*) [Field k] (n : ℕ) : Submodule k (Matrix (Fin n) (Fin n) k) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) k k)

/-- Membership in `traceZeroSubmodule k n` is equivalent to vanishing trace. -/
@[scoped simp] theorem mem_traceZeroSubmodule {k : Type*} [Field k] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) k} : X ∈ traceZeroSubmodule k n ↔ X.trace = 0 := Iff.rfl

/-- The `k`-line of scalar matrices `k · I_n` inside `Matrix (Fin n) (Fin n) k`. -/
def scalarMatSubmodule (k : Type*) [Field k] (n : ℕ) : Submodule k (Matrix (Fin n) (Fin n) k) :=
  Submodule.span k {(1 : Matrix (Fin n) (Fin n) k)}

/-- A matrix belongs to `scalarMatSubmodule k n` if and only if it is a scalar multiple of `1`. -/
theorem mem_scalarMatSubmodule_iff {k : Type*} [Field k] {n : ℕ} {X : Matrix (Fin n) (Fin n) k} :
    X ∈ scalarMatSubmodule k n ↔ ∃ c : k, c • (1 : Matrix (Fin n) (Fin n) k) = X :=
  Submodule.mem_span_singleton

/-- Every scalar multiple of the identity matrix lies in `scalarMatSubmodule k n`. -/
@[scoped simp] theorem smul_one_mem_scalarMat {k : Type*} [Field k] {n : ℕ} (c : k) :
    c • (1 : Matrix (Fin n) (Fin n) k) ∈ scalarMatSubmodule k n :=
  Submodule.mem_span_singleton.mpr ⟨c, rfl⟩

/-- The identity matrix belongs to `scalarMatSubmodule k n`. -/
theorem one_mem_scalarMatSubmodule (k : Type*) [Field k] (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) k) ∈ scalarMatSubmodule k n := by
  simpa using smul_one_mem_scalarMat (k := k) (n := n) 1

/-- In rank `n + 2 ≥ 2`, `traceZeroSubmodule k (n + 2)` is nontrivial over every field `k`. -/
scoped instance instNontrivialTraceless (k : Type*) [Field k] (n : ℕ) :
    Nontrivial (traceZeroSubmodule k (n + 2)) := by
  have h01 : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := fun h ↦ by
    have hv := congrArg Fin.val h
    simp at hv
  refine ⟨⟨0, Submodule.zero_mem _⟩,
    ⟨Matrix.single (0 : Fin (n + 2)) (1 : Fin (n + 2)) (1 : k), ?_⟩, fun h ↦ ?_⟩
  · exact Matrix.trace_single_eq_of_ne 0 1 (1 : k) h01
  · have hm := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    simp at hm

/-- For `1 ≤ n`, the scalar matrix submodule `scalarMatSubmodule k n` has `k`-dimension `1`. -/
theorem finrank_scalarMatSubmodule (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank k (scalarMatSubmodule k n) = 1 := by
  refine finrank_span_singleton fun h ↦ ?_
  let i₀ : Fin n := ⟨0, by omega⟩
  have hi := congrFun (congrFun h i₀) i₀
  simp at hi

/-- For `1 ≤ n`, `traceZeroSubmodule k n` has `k`-dimension `n ^ 2 - 1`. -/
theorem finrank_traceZeroSubmodule (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank k (traceZeroSubmodule k n) = n ^ 2 - 1 := by
  let f := Matrix.traceLinearMap (Fin n) k k
  let i₀ : Fin n := ⟨0, by omega⟩
  have hsurj : Function.Surjective f := fun c ↦
    ⟨Matrix.single i₀ i₀ c, Matrix.trace_single_eq_same i₀ c⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at hrn
  change Module.finrank k f.ker = n ^ 2 - 1
  omega

/-- The matrix commutator `A * B - B * A` always has trace zero. -/
theorem commutator_mem_traceZero {k : Type*} [Field k] {n : ℕ} (A B : Matrix (Fin n) (Fin n) k) :
    A * B - B * A ∈ traceZeroSubmodule k n := by
  rw [mem_traceZeroSubmodule, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private theorem gl_inv_mul_val {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) : g⁻¹.val * g.val = 1 := g.inv_val

private theorem gl_val_mul_inv {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) : g.val * g⁻¹.val = 1 := g.val_inv

/-- Conjugation by any `g : GL_n(k)` preserves `traceZeroSubmodule k n`. -/
theorem conj_mem_traceZeroSubmodule {k : Type*} [Field k] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) k) {X : Matrix (Fin n) (Fin n) k}
    (hX : X ∈ traceZeroSubmodule k n) : g.val * X * g⁻¹.val ∈ traceZeroSubmodule k n := by
  rw [mem_traceZeroSubmodule] at hX ⊢
  rw [Matrix.trace_mul_comm, ← mul_assoc, gl_inv_mul_val g, Matrix.one_mul, hX]

/-- When `k` has prime characteristic `l` with `1 ≤ n < l`, `(n : k) ≠ 0` holds automatically. -/
theorem natCast_ne_zero_of_lt_prime {k : Type*} [Field k] {l n : ℕ}
    [CharP k l] [Fact (Nat.Prime l)] (hn1 : 1 ≤ n) (hnl : n < l) : (n : k) ≠ 0 := by
  intro hzero
  let f : ZMod l →+* k := ZMod.castHom (dvd_refl l) k
  have hmod : (n : ZMod l) = 0 := (RingHom.injective f) (by rw [map_natCast, hzero, map_zero])
  have hval : n % l = 0 := by simpa [ZMod.val_natCast] using congrArg ZMod.val hmod
  rw [Nat.mod_eq_of_lt hnl] at hval
  omega

/-- Under `(hnk : (n : k) ≠ 0)`, the `k`-linear trace-zero projection `X ↦ X - (n⁻¹ * tr X) • 1`. -/
def traceZeroProj {k : Type*} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0) :
    Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun X :=
    X - ((((Units.mk0 (n : k) hnk)⁻¹ : kˣ) : k) * X.trace) • (1 : Matrix (Fin n) (Fin n) k)
  map_add' X Y := by
    rw [Matrix.trace_add, mul_add, add_smul]
    abel
  map_smul' c X := by
    simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

/-- Explicit evaluation formula for `traceZeroProj hnk`. -/
@[scoped simp] theorem traceZeroProj_apply {k : Type*} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0)
    (X : Matrix (Fin n) (Fin n) k) :
    traceZeroProj hnk X = X - ((n : k)⁻¹ * X.trace) • (1 : Matrix (Fin n) (Fin n) k) := by
  simp [traceZeroProj]

/-- Every image under `traceZeroProj hnk` has vanishing matrix trace. -/
theorem trace_traceZeroProj {k : Type*} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0)
    (X : Matrix (Fin n) (Fin n) k) : (traceZeroProj hnk X).trace = 0 := by
  rw [traceZeroProj_apply, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hnk, one_mul, sub_self]

/-- Under `(hnk : (n : k) ≠ 0)`, the projection `traceZeroProj hnk` is idempotent. -/
@[scoped simp] theorem traceZeroProj_idem {k : Type*} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0)
    (X : Matrix (Fin n) (Fin n) k) :
    traceZeroProj hnk (traceZeroProj hnk X) = traceZeroProj hnk X := by
  rw [traceZeroProj_apply (hnk := hnk) (traceZeroProj hnk X), trace_traceZeroProj hnk X,
    mul_zero, zero_smul, sub_zero]

/-- A matrix is fixed by `traceZeroProj hnk` if and only if it has trace zero. -/
theorem traceZeroProj_eq_self_iff {k : Type*} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0)
    {X : Matrix (Fin n) (Fin n) k} :
    traceZeroProj hnk X = X ↔ X ∈ traceZeroSubmodule k n := by
  constructor
  · intro h
    rw [mem_traceZeroSubmodule, ← h]
    exact trace_traceZeroProj hnk X
  · intro hX
    rw [mem_traceZeroSubmodule] at hX
    rw [traceZeroProj_apply, hX, mul_zero, zero_smul, sub_zero]

/-- The kernel of `traceZeroProj hnk` is precisely `scalarMatSubmodule k n`. -/
theorem ker_traceZeroProj {k : Type*} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0) :
    LinearMap.ker (traceZeroProj hnk) = scalarMatSubmodule k n := by
  ext X
  rw [LinearMap.mem_ker, mem_scalarMatSubmodule_iff]
  constructor
  · intro hX
    rw [traceZeroProj_apply, sub_eq_zero] at hX
    exact ⟨(n : k)⁻¹ * X.trace, hX.symm⟩
  · rintro ⟨c, rfl⟩
    rw [traceZeroProj_apply, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      ← mul_assoc, mul_right_comm, inv_mul_cancel₀ hnk, one_mul, sub_self]

/-- The range of `traceZeroProj hnk` is precisely `traceZeroSubmodule k n`. -/
theorem range_traceZeroProj {k : Type*} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0) :
    LinearMap.range (traceZeroProj hnk) = traceZeroSubmodule k n := by
  ext X
  rw [LinearMap.mem_range]
  exact ⟨fun ⟨Y, hY⟩ ↦ hY ▸ trace_traceZeroProj hnk Y,
    fun hX ↦ ⟨X, (traceZeroProj_eq_self_iff hnk).mpr hX⟩⟩

/-- Under `(hnk : (n : k) ≠ 0)`, `scalarMatSubmodule k n` and `traceZeroSubmodule k n` are
complementary submodules of `Matrix (Fin n) (Fin n) k`. -/
theorem isCompl_scalar_traceZero {k : Type*} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0) :
    IsCompl (scalarMatSubmodule k n) (traceZeroSubmodule k n) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro X ⟨hscal, htr⟩
    have hker : X ∈ LinearMap.ker (traceZeroProj hnk) := by rwa [ker_traceZeroProj hnk]
    rw [LinearMap.mem_ker] at hker
    have hfix : traceZeroProj hnk X = X := (traceZeroProj_eq_self_iff hnk).mpr htr
    exact (hker.symm.trans hfix).symm
  · rw [eq_top_iff]
    intro X _
    have hsum :
        ((n : k)⁻¹ * X.trace) • (1 : Matrix (Fin n) (Fin n) k) + traceZeroProj hnk X = X := by
      rw [traceZeroProj_apply]
      abel
    rw [← hsum]
    exact Submodule.add_mem_sup (smul_one_mem_scalarMat _) (trace_traceZeroProj hnk X)

/-- The trace-zero projection `traceZeroProj hnk` is `GL_n(k)`-conjugation equivariant. -/
theorem traceZeroProj_conj {k : Type*} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0)
    (g : Matrix.GeneralLinearGroup (Fin n) k) (X : Matrix (Fin n) (Fin n) k) :
    traceZeroProj hnk (g.val * X * g⁻¹.val) = g.val * traceZeroProj hnk X * g⁻¹.val := by
  have htr : (g.val * X * g⁻¹.val).trace = X.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, gl_inv_mul_val g, Matrix.one_mul]
  have hone : g.val * (1 : Matrix (Fin n) (Fin n) k) * g⁻¹.val = 1 := by
    rw [Matrix.mul_one, gl_val_mul_inv g]
  rw [traceZeroProj_apply, traceZeroProj_apply, htr, mul_sub, sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, hone]

/-- The `k`-bilinear matrix trace pairing `(A, B) ↦ tr(A * B)` on `Matrix (Fin n) (Fin n) k`. -/
def traceForm (k : Type*) [Field k] (n : ℕ) :
    LinearMap.BilinForm k (Matrix (Fin n) (Fin n) k) where
  toFun A :=
    { toFun := fun B ↦ (A * B).trace
      map_add' := fun B₁ B₂ ↦ by rw [mul_add, Matrix.trace_add]
      map_smul' := fun c B ↦ by simp }
  map_add' A₁ A₂ := LinearMap.ext fun B ↦ by simp [add_mul, Matrix.trace_add]
  map_smul' c A := LinearMap.ext fun B ↦ by simp

/-- Evaluation of the trace bilinear form `traceForm k n`. -/
@[scoped simp] theorem traceForm_apply (k : Type*) [Field k] (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) k) : traceForm k n A B = (A * B).trace := rfl

/-- The trace bilinear form is symmetric: `traceForm k n A B = traceForm k n B A`. -/
theorem traceForm_comm {k : Type*} [Field k] {n : ℕ} (A B : Matrix (Fin n) (Fin n) k) :
    traceForm k n A B = traceForm k n B A := Matrix.trace_mul_comm A B

/-- Symmetry predicate `LinearMap.IsSymm` for `traceForm k n`. -/
theorem traceForm_isSymm (k : Type*) [Field k] (n : ℕ) : (traceForm k n).IsSymm :=
  ⟨fun A B ↦ Matrix.trace_mul_comm A B⟩

/-- Adjoint `GL_n(k)`-conjugation invariance of `traceForm k n`. -/
theorem traceForm_conj {k : Type*} [Field k] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) k) (A B : Matrix (Fin n) (Fin n) k) :
    traceForm k n (g.val * A * g⁻¹.val) (g.val * B * g⁻¹.val) = traceForm k n A B := by
  rw [traceForm_apply, traceForm_apply]
  have hmid : (g.val * A * g⁻¹.val) * (g.val * B * g⁻¹.val) = g.val * (A * B) * g⁻¹.val := by
    calc
      (g.val * A * g⁻¹.val) * (g.val * B * g⁻¹.val) =
          g.val * A * (g⁻¹.val * g.val) * B * g⁻¹.val := by simp only [mul_assoc]
      _ = g.val * (A * B) * g⁻¹.val := by
        rw [gl_inv_mul_val g, Matrix.mul_one, mul_assoc g.val A B]
  rw [hmid, Matrix.trace_mul_comm, ← mul_assoc, gl_inv_mul_val g, Matrix.one_mul]

private theorem traceForm_sep_left (k : Type*) [Field k] (n : ℕ) :
    (traceForm k n).SeparatingLeft := by
  intro A hA
  ext i j
  have h := hA (Matrix.single j i 1)
  rw [traceForm_apply] at h
  have hmul : (A * Matrix.single j i (1 : k)).trace = A i j := by
    rw [Matrix.trace, Finset.sum_eq_single i]
    · simp [Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
    · intro b _ hbi
      simp [Matrix.diag, Matrix.mul_apply, hbi.symm]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  rwa [hmul] at h

/-- Over any field `k` and rank `n`, `traceForm k n` is nondegenerate on `M_n(k)`. -/
theorem traceForm_nondegenerate (k : Type*) [Field k] (n : ℕ) : (traceForm k n).Nondegenerate := by
  refine ⟨traceForm_sep_left k n, fun B hB ↦ traceForm_sep_left k n B fun A ↦ ?_⟩
  rw [traceForm_comm]
  exact hB A

/-- Under `(hnk : (n : k) ≠ 0)` and `2 ≤ n`, the restriction of `traceForm k n` to
`traceZeroSubmodule k n` is nondegenerate (and `traceZeroSubmodule k n` is nontrivial). -/
theorem traceForm_restrict_nondeg {k : Type*} [Field k] {n : ℕ}
    (hnk : (n : k) ≠ 0) (hn2 : 2 ≤ n) :
    ((traceForm k n).restrict (traceZeroSubmodule k n)).Nondegenerate ∧
      Nontrivial (traceZeroSubmodule k n) := by
  have hsep : ((traceForm k n).restrict (traceZeroSubmodule k n)).SeparatingLeft := by
    intro A hA
    ext i j
    have hall : ∀ X : Matrix (Fin n) (Fin n) k, traceForm k n A.val X = 0 := fun X ↦ by
      let B : traceZeroSubmodule k n := ⟨traceZeroProj hnk X, trace_traceZeroProj hnk X⟩
      have hAB : traceForm k n A.val B.val = 0 := hA B
      have hdecomp : X = B.val + ((n : k)⁻¹ * X.trace) • (1 : Matrix (Fin n) (Fin n) k) := by
        change X = traceZeroProj hnk X + _
        rw [traceZeroProj_apply]
        abel
      rw [hdecomp, map_add, hAB, zero_add, LinearMap.map_smul, traceForm_apply, Matrix.mul_one]
      have hAtr : A.val.trace = 0 := A.property
      rw [hAtr, smul_zero]
    exact congrFun (congrFun ((traceForm_nondegenerate k n).1 A.val hall) i) j
  refine ⟨⟨hsep, fun B hB ↦ hsep B fun A ↦ ?_⟩, ?_⟩
  · change traceForm k n B.val A.val = 0
    rw [traceForm_comm]
    exact hB A
  · let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [i₀, i₁] at hv
    refine ⟨⟨0, Submodule.zero_mem _⟩,
      ⟨Matrix.single i₀ i₁ 1, Matrix.trace_single_eq_of_ne i₀ i₁ 1 h01⟩, fun h ↦ ?_⟩
    have hm := congrFun (congrFun (congrArg Subtype.val h) i₀) i₁
    simp [i₀, i₁] at hm

/-- Thorne's weak-adequacy spanning condition `(Submodule.span k S)ᗮ = ⊥` under `traceForm k n`. -/
def IsAdequateSpan (k : Type*) [Field k] (n : ℕ) (S : Set (Matrix (Fin n) (Fin n) k)) : Prop :=
  (traceForm k n).orthogonal (Submodule.span k S) = ⊥

/-- `IsAdequateSpan k n S` holds if and only if `S` linearly spans `Matrix (Fin n) (Fin n) k`. -/
theorem isAdequateSpan_iff_span_top {k : Type*} [Field k] {n : ℕ}
    (S : Set (Matrix (Fin n) (Fin n) k)) :
    IsAdequateSpan k n S ↔ Submodule.span k S = ⊤ := by
  let W := Submodule.span k S
  constructor
  · intro hS
    by_contra hne
    have hlt : Module.finrank k W < Module.finrank k (Matrix (Fin n) (Fin n) k) :=
      Submodule.finrank_lt hne
    let res : Matrix (Fin n) (Fin n) k →ₗ[k] Module.Dual k W :=
      { toFun := fun A ↦ (traceForm k n A).domRestrict W
        map_add' := fun A₁ A₂ ↦ LinearMap.ext fun _ ↦ by simp
        map_smul' := fun c A ↦ LinearMap.ext fun _ ↦ by simp }
    have hker : LinearMap.ker res = ⊥ := by
      rw [eq_bot_iff]
      intro A hA
      have horth : A ∈ (traceForm k n).orthogonal W := fun B hB ↦ by
        rw [traceForm_comm]
        exact LinearMap.congr_fun hA ⟨B, hB⟩
      rwa [hS] at horth
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [hker, finrank_bot, add_zero] at hrn
    have hle : Module.finrank k res.range ≤ Module.finrank k (Module.Dual k W) :=
      Submodule.finrank_le res.range
    rw [Subspace.dual_finrank_eq, hrn] at hle
    omega
  · intro htop
    unfold IsAdequateSpan
    rw [htop, eq_bot_iff]
    intro A hA
    rw [Submodule.mem_bot]
    refine (traceForm_nondegenerate k n).1 A fun B ↦ ?_
    rw [traceForm_comm]
    exact hA B Submodule.mem_top

/-- Under `(hnk : (n : k) ≠ 0)` and `IsAdequateSpan k n S`, every nonzero
`X ∈ traceZeroSubmodule k n` pairs nontrivially under `traceForm k n` with some `s ∈ S` and its
projection `traceZeroProj hnk s`. -/
theorem thorne_adequacy_separation {k : Type*} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0)
    {S : Set (Matrix (Fin n) (Fin n) k)} (hS : IsAdequateSpan k n S)
    {X : Matrix (Fin n) (Fin n) k} (hX : X ∈ traceZeroSubmodule k n) (hX0 : X ≠ 0) :
    ∃ s ∈ S, traceForm k n X (traceZeroProj hnk s) ≠ 0 ∧ traceForm k n X s ≠ 0 := by
  have hpair_eq : ∀ Y, traceForm k n X (traceZeroProj hnk Y) = traceForm k n X Y := fun Y ↦ by
    rw [traceZeroProj_apply, map_sub, LinearMap.map_smul, traceForm_apply k n X 1, Matrix.mul_one]
    have htr : X.trace = 0 := hX
    rw [htr, smul_zero, sub_zero]
  by_contra hall
  push Not at hall
  have horth : X ∈ (traceForm k n).orthogonal (Submodule.span k S) := by
    intro Y hY
    rw [traceForm_comm]
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [LinearMap.map_smul, ha, smul_zero]) hY
    intro s hs
    by_cases hp : traceForm k n X (traceZeroProj hnk s) = 0
    · rwa [← hpair_eq s]
    · exact hall s hs hp
  rw [hS, Submodule.mem_bot] at horth
  exact hX0 horth

/-- Elementary transvection unit `I_n + c E_{i, j} ∈ GL_n(R)` for distinct indices `i ≠ j`. -/
def transvectionGL {R : Type*} [CommRing R] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (c : R) : Matrix.GeneralLinearGroup (Fin n) R where
  val := 1 + Matrix.single i j c
  inv := 1 - Matrix.single i j c
  val_inv := by
    rw [add_mul, Matrix.one_mul, mul_sub, Matrix.mul_one,
      Matrix.single_mul_single_of_ne c i j i hij.symm c]
    abel
  inv_val := by
    rw [sub_mul, Matrix.one_mul, mul_add, Matrix.mul_one,
      Matrix.single_mul_single_of_ne c i j i hij.symm c]
    abel

/-- Underlying matrix of `transvectionGL hij c`. -/
@[scoped simp] theorem val_transvectionGL {R : Type*} [CommRing R] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (c : R) : (transvectionGL hij c).val = 1 + Matrix.single i j c := rfl

/-- Set of polynomial evaluations `p(h)` (`p ∈ k[T]`, `h ∈ H`) generated by `H ≤ GL_n(k)`. -/
def polySpanSet {k : Type*} [Field k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) : Set (Matrix (Fin n) (Fin n) k) :=
  {M | ∃ h ∈ H, ∃ p : Polynomial k, Polynomial.aeval h.val p = M}

/-- For `2 ≤ n`, `⊤ ≤ GL_n(k)` satisfies `IsAdequateSpan` over every field `k`. -/
theorem isAdequateSpan_polySpan_top (k : Type*) [Field k] {n : ℕ} (hn2 : 2 ≤ n) :
    IsAdequateSpan k n (polySpanSet (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))) := by
  rw [isAdequateSpan_iff_span_top, eq_top_iff]
  let P := polySpanSet (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))
  have hmemP : ∀ g : Matrix.GeneralLinearGroup (Fin n) k, g.val ∈ Submodule.span k P := fun g ↦
    Submodule.subset_span ⟨g, Subgroup.mem_top g, Polynomial.X, by simp⟩
  have hone : (1 : Matrix (Fin n) (Fin n) k) ∈ Submodule.span k P := hmemP 1
  have hoff : ∀ {i j : Fin n}, i ≠ j → Matrix.single i j (1 : k) ∈ Submodule.span k P := by
    intro i j hij
    have hEq : Matrix.single i j (1 : k) = (transvectionGL hij (1 : k)).val - 1 := by
      rw [val_transvectionGL]
      abel
    rw [hEq]
    exact Submodule.sub_mem _ (hmemP (transvectionGL hij 1)) hone
  have hdiag : ∀ i : Fin n, Matrix.single i i (1 : k) ∈ Submodule.span k P := fun i ↦ by
    have hex : ∃ j : Fin n, i ≠ j := by
      by_cases hi : i.val = 0
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
        have hv := congrArg Fin.val h
        simp [hi] at hv
      · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
        have hv := congrArg Fin.val h
        simp [hi] at hv
    obtain ⟨j, hij⟩ := hex
    let u := transvectionGL (R := k) hij 1
    let v := transvectionGL (R := k) hij.symm (-1)
    have hmul : (u * v).val =
        1 + Matrix.single i j (1 : k) - Matrix.single j i 1 - Matrix.single i i 1 := by
      rw [Units.val_mul, val_transvectionGL, val_transvectionGL]
      have hneg : Matrix.single j i (-1 : k) = -Matrix.single j i (1 : k) := by
        rw [← neg_one_smul k (Matrix.single j i (1 : k)), Matrix.smul_single,
          smul_eq_mul, mul_one]
      rw [hneg, ← sub_eq_add_neg, add_mul, Matrix.one_mul, mul_sub, Matrix.mul_one,
        Matrix.single_mul_single_same, mul_one]
      abel
    have hEq : Matrix.single i i (1 : k) =
        1 + Matrix.single i j (1 : k) - Matrix.single j i 1 - (u * v).val := by
      rw [hmul]
      abel
    rw [hEq]
    exact Submodule.sub_mem _
      (Submodule.sub_mem _ (Submodule.add_mem _ hone (hoff hij)) (hoff hij.symm)) (hmemP (u * v))
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  have hsmul : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : k) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hsmul]
  refine Submodule.smul_mem _ (M i j) ?_
  by_cases hij : i = j
  · exact hij ▸ hdiag i
  · exact hoff hij

end TraceZeroSplitting

/-! ### 2. Taylor–Wiles diamond group algebras, augmentation ideal, and coinvariants -/

section DiamondGroupAlgebra

/-- The diamond group-algebra augmentation homomorphism `R[Δ] →+* R` sending `δ ∈ Δ` to `1`. -/
noncomputable def diamondAugHom (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    MonoidAlgebra R Δ →+* R :=
  (MonoidAlgebra.liftNCAlgHom (Algebra.ofId R R) (1 : Δ →* R)
    (fun _ _ ↦ Commute.all _ _)).toRingHom

/-- The Taylor–Wiles diamond augmentation ideal `𝔞_Δ = ker(R[Δ] →+* R)`. -/
noncomputable def diamondAugIdeal (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    Ideal (MonoidAlgebra R Δ) :=
  RingHom.ker (diamondAugHom R Δ)

/-- `diamondAugHom R Δ` evaluates on a monomial `single δ r` to `r`. -/
@[scoped simp] theorem diamondAugHom_single (R Δ : Type*) [CommRing R] [CommGroup Δ]
    (δ : Δ) (r : R) : diamondAugHom R Δ (MonoidAlgebra.single δ r) = r := by
  simp [diamondAugHom]

private theorem diamondAugHom_smul {R Δ : Type*} [CommRing R] [CommGroup Δ]
    (r : R) (x : MonoidAlgebra R Δ) :
    diamondAugHom R Δ (r • x) = r * diamondAugHom R Δ x := by
  let f := MonoidAlgebra.liftNCAlgHom (Algebra.ofId R R) (1 : Δ →* R) (fun _ _ ↦ Commute.all _ _)
  change f (r • x) = r * f x
  rw [map_smul, smul_eq_mul]

/-- The diamond augmentation homomorphism `diamondAugHom R Δ` is surjective. -/
theorem diamondAugHom_surjective (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    Function.Surjective (diamondAugHom R Δ) := fun r ↦
  ⟨MonoidAlgebra.single 1 r, diamondAugHom_single R Δ 1 r⟩

/-- Membership in `diamondAugIdeal R Δ` is equivalent to vanishing under `diamondAugHom R Δ`. -/
@[scoped simp] theorem mem_diamondAugIdeal_iff {R Δ : Type*} [CommRing R] [CommGroup Δ]
    {x : MonoidAlgebra R Δ} : x ∈ diamondAugIdeal R Δ ↔ diamondAugHom R Δ x = 0 := Iff.rfl

/-- Every augmentation generator `[δ] - 1` lies in `diamondAugIdeal R Δ`. -/
@[scoped simp] theorem single_sub_one_mem_augIdeal {R Δ : Type*} [CommRing R] [CommGroup Δ]
    (δ : Δ) : MonoidAlgebra.single δ (1 : R) - 1 ∈ diamondAugIdeal R Δ := by
  rw [mem_diamondAugIdeal_iff, map_sub, map_one, diamondAugHom_single, sub_self]

/-- Every `x : MonoidAlgebra R Δ` differs from `single 1 (diamondAugHom R Δ x)` by an `R`-linear
combination of `{single δ 1 - 1 | δ : Δ}`. -/
theorem sub_single_aug_mem_span {R Δ : Type*} [CommRing R] [CommGroup Δ]
    (x : MonoidAlgebra R Δ) :
    x - MonoidAlgebra.single 1 (diamondAugHom R Δ x) ∈
      Submodule.span R {MonoidAlgebra.single δ (1 : R) - 1 | δ : Δ} := by
  refine MonoidAlgebra.induction_on
    (motive := fun y ↦ y - MonoidAlgebra.single 1 (diamondAugHom R Δ y) ∈
      Submodule.span R {MonoidAlgebra.single δ (1 : R) - 1 | δ : Δ}) x ?_ ?_ ?_
  · intro δ
    rw [MonoidAlgebra.of_apply, diamondAugHom_single]
    exact Submodule.subset_span ⟨δ, rfl⟩
  · intro a b ha hb
    rw [map_add, MonoidAlgebra.single_add]
    have hEq : (a + b) - (MonoidAlgebra.single 1 (diamondAugHom R Δ a) +
        MonoidAlgebra.single 1 (diamondAugHom R Δ b)) =
        (a - MonoidAlgebra.single 1 (diamondAugHom R Δ a)) +
          (b - MonoidAlgebra.single 1 (diamondAugHom R Δ b)) := by abel
    rw [hEq]
    exact Submodule.add_mem _ ha hb
  · intro r a ha
    rw [diamondAugHom_smul, ← smul_eq_mul, ← MonoidAlgebra.smul_single, ← smul_sub]
    exact Submodule.smul_mem _ r ha

/-- As an `R`-submodule of `MonoidAlgebra R Δ`, `diamondAugIdeal R Δ` is spanned over `R` by
`{single δ 1 - 1 | δ : Δ}`. -/
theorem augIdeal_restrictScalars_eq (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    (diamondAugIdeal R Δ).restrictScalars R =
      Submodule.span R {MonoidAlgebra.single δ (1 : R) - 1 | δ : Δ} := by
  apply le_antisymm
  · intro x hx
    change x ∈ diamondAugIdeal R Δ at hx
    rw [mem_diamondAugIdeal_iff] at hx
    simpa [hx] using sub_single_aug_mem_span x
  · rw [Submodule.span_le]
    rintro _ ⟨δ, rfl⟩
    exact single_sub_one_mem_augIdeal δ

/-- `diamondAugIdeal R Δ` is generated as an ideal of `R[Δ]` by `{single δ 1 - 1 | δ : Δ}`. -/
theorem diamondAugIdeal_eq_span (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    diamondAugIdeal R Δ = Ideal.span {MonoidAlgebra.single δ (1 : R) - 1 | δ : Δ} := by
  apply le_antisymm
  · intro x hx
    have hsub : x ∈ Submodule.span R {MonoidAlgebra.single δ (1 : R) - 1 | δ : Δ} := by
      rwa [← augIdeal_restrictScalars_eq R Δ]
    refine Submodule.span_induction (fun _ hy ↦ Ideal.subset_span hy) (Ideal.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Ideal.add_mem _ ha hb) (fun r a _ ha ↦ ?_) hsub
    rw [Algebra.smul_def r a]
    exact Ideal.mul_mem_left _ _ ha
  · rw [Ideal.span_le]
    rintro _ ⟨δ, rfl⟩
    exact single_sub_one_mem_augIdeal δ

/-- Canonical coinvariant ring equivalence `(MonoidAlgebra R Δ ⧸ diamondAugIdeal R Δ) ≃+* R`. -/
noncomputable def diamondCoinvEquiv (R Δ : Type*) [CommRing R] [CommGroup Δ] :
    (MonoidAlgebra R Δ ⧸ diamondAugIdeal R Δ) ≃+* R :=
  RingHom.quotientKerEquivOfSurjective (diamondAugHom_surjective R Δ)

/-- `diamondCoinvEquiv R Δ` evaluates on a residue class to `diamondAugHom R Δ`. -/
@[scoped simp] theorem diamondCoinvEquiv_mk (R Δ : Type*) [CommRing R] [CommGroup Δ]
    (x : MonoidAlgebra R Δ) :
    diamondCoinvEquiv R Δ (Ideal.Quotient.mk (diamondAugIdeal R Δ) x) = diamondAugHom R Δ x := rfl

/-- The inverse of `diamondCoinvEquiv R Δ` embeds scalars via `single 1`. -/
@[scoped simp] theorem diamondCoinvEquiv_symm (R Δ : Type*) [CommRing R] [CommGroup Δ] (r : R) :
    (diamondCoinvEquiv R Δ).symm r =
      Ideal.Quotient.mk (diamondAugIdeal R Δ) (MonoidAlgebra.single 1 r) := by
  apply (diamondCoinvEquiv R Δ).injective
  rw [RingEquiv.apply_symm_apply, diamondCoinvEquiv_mk, diamondAugHom_single]

/-- Over `[Field K]` and `[Fintype Δ]`, `Fin r → MonoidAlgebra K Δ` has `K`-dimension
`Fintype.card Δ * r`. -/
theorem finrank_freeDiamondModule (K Δ : Type*) [Field K] [Fintype Δ] (r : ℕ) :
    Module.finrank K (Fin r → MonoidAlgebra K Δ) = Fintype.card Δ * r := by
  have hbase : Module.finrank K (MonoidAlgebra K Δ) = Fintype.card Δ :=
    Module.finrank_eq_card_basis (MonoidAlgebra.basis Δ K)
  rw [Module.finrank_pi_fintype K]
  simp only [hbase, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_comm r (Fintype.card Δ)

/-- Coordinatewise augmentation coinvariant projection `(Fin r → R[Δ]) →ₗ[R] (Fin r → R)`. -/
noncomputable def diamondCoinvProj (R Δ : Type*) [CommRing R] [CommGroup Δ] (r : ℕ) :
    (Fin r → MonoidAlgebra R Δ) →ₗ[R] (Fin r → R) where
  toFun m i := diamondAugHom R Δ (m i)
  map_add' m₁ m₂ := funext fun i ↦ map_add (diamondAugHom R Δ) (m₁ i) (m₂ i)
  map_smul' c m := funext fun i ↦ by simp [diamondAugHom_smul]

/-- Coordinate evaluation of `diamondCoinvProj R Δ r`. -/
@[scoped simp] theorem diamondCoinvProj_apply (R Δ : Type*) [CommRing R] [CommGroup Δ] (r : ℕ)
    (m : Fin r → MonoidAlgebra R Δ) (i : Fin r) :
    diamondCoinvProj R Δ r m i = diamondAugHom R Δ (m i) := rfl

/-- Surjectivity of `diamondCoinvProj R Δ r` onto `Fin r → R`. -/
theorem diamondCoinvProj_surjective (R Δ : Type*) [CommRing R] [CommGroup Δ] (r : ℕ) :
    Function.Surjective (diamondCoinvProj R Δ r) := fun v ↦
  ⟨fun i ↦ MonoidAlgebra.single 1 (v i), funext fun i ↦ diamondAugHom_single R Δ 1 (v i)⟩

/-- Kernel of `diamondCoinvProj R Δ r` as tuples with entries in `diamondAugIdeal R Δ`. -/
theorem ker_diamondCoinvProj_eq (R Δ : Type*) [CommRing R] [CommGroup Δ] (r : ℕ) :
    (LinearMap.ker (diamondCoinvProj R Δ r) : Set (Fin r → MonoidAlgebra R Δ)) =
      {m | ∀ i, m i ∈ diamondAugIdeal R Δ} := by
  ext m
  simp [funext_iff]

/-- Induced `R`-linear isomorphism from the diamond coinvariant quotient onto `Fin r → R`. -/
noncomputable def freeCoinvEquiv (R Δ : Type*) [CommRing R] [CommGroup Δ] (r : ℕ) :
    ((Fin r → MonoidAlgebra R Δ) ⧸ LinearMap.ker (diamondCoinvProj R Δ r)) ≃ₗ[R] (Fin r → R) :=
  (diamondCoinvProj R Δ r).quotKerEquivOfSurjective (diamondCoinvProj_surjective R Δ r)

/-- Evaluation of `freeCoinvEquiv R Δ r` on quotient classes. -/
@[scoped simp] theorem freeCoinvEquiv_mk (R Δ : Type*) [CommRing R] [CommGroup Δ] (r : ℕ)
    (m : Fin r → MonoidAlgebra R Δ) :
    freeCoinvEquiv R Δ r (Submodule.Quotient.mk m) = diamondCoinvProj R Δ r m := rfl

/-- Over `[Field K]`, the coinvariant quotient of `Fin r → K[Δ]` has `K`-dimension `r`. -/
theorem finrank_freeCoinvQuotient (K Δ : Type*) [Field K] [CommGroup Δ] (r : ℕ) :
    Module.finrank K
      ((Fin r → MonoidAlgebra K Δ) ⧸ LinearMap.ker (diamondCoinvProj K Δ r)) = r := by
  rw [(freeCoinvEquiv K Δ r).finrank_eq, Module.finrank_pi_fintype K]
  simp

end DiamondGroupAlgebra

/-! ### 3. Patched freeness faithfulness and polarized CM ordinary automorphy lifting -/

section PatchedFaithfulnessAndCM

/-- **Patched Free-Module Kernel Vanishing**: if `π : S →+* T` acts compatibly via `smulT` on a
nonzero free `S`-module `Fin r → S` (`1 ≤ r`), then `RingHom.ker π = ⊥`. -/
theorem ker_eq_bot_of_patched_free {S T : Type*} [CommRing S] [CommRing T]
    {π : S →+* T} {r : ℕ} (hr : 1 ≤ r) (smulT : T →+* Module.End S (Fin r → S))
    (hcompat : ∀ (s : S) (m : Fin r → S), smulT (π s) m = s • m) :
    RingHom.ker π = ⊥ := by
  rw [eq_bot_iff]
  intro s hs
  rw [RingHom.mem_ker] at hs
  rw [Submodule.mem_bot]
  let i₀ : Fin r := ⟨0, by omega⟩
  let e₀ : Fin r → S := Pi.single i₀ 1
  have hact : smulT (π s) e₀ = s • e₀ := hcompat s e₀
  rw [hs, map_zero, LinearMap.zero_apply] at hact
  simpa [e₀] using congrFun hact.symm i₀

/-- **Patched Free-Module Faithfulness Criterion**: a surjective `π : S →+* T` acting compatibly
on `Fin r → S` (`1 ≤ r`) is bijective. -/
theorem bijective_of_patched_free {S T : Type*} [CommRing S] [CommRing T]
    {π : S →+* T} (hπ : Function.Surjective π) {r : ℕ} (hr : 1 ≤ r)
    (smulT : T →+* Module.End S (Fin r → S))
    (hcompat : ∀ (s : S) (m : Fin r → S), smulT (π s) m = s • m) :
    Function.Bijective π :=
  ⟨(RingHom.injective_iff_ker_eq_bot π).mpr (ker_eq_bot_of_patched_free hr smulT hcompat), hπ⟩

/-- Canonical `R = T` ring isomorphism `S ≃+* T` from a patched free module of rank `r ≥ 1`. -/
noncomputable def patchedHeckeIso {S T : Type*} [CommRing S] [CommRing T]
    {π : S →+* T} (hπ : Function.Surjective π) {r : ℕ} (hr : 1 ≤ r)
    (smulT : T →+* Module.End S (Fin r → S))
    (hcompat : ∀ (s : S) (m : Fin r → S), smulT (π s) m = s • m) : S ≃+* T :=
  RingEquiv.ofBijective π (bijective_of_patched_free hπ hr smulT hcompat)

/-- Forward evaluation of `patchedHeckeIso` agrees with `π`. -/
@[scoped simp] theorem patchedHeckeIso_apply {S T : Type*} [CommRing S] [CommRing T]
    {π : S →+* T} (hπ : Function.Surjective π) {r : ℕ} (hr : 1 ≤ r)
    (smulT : T →+* Module.End S (Fin r → S))
    (hcompat : ∀ (s : S) (m : Fin r → S), smulT (π s) m = s • m) (s : S) :
    patchedHeckeIso hπ hr smulT hcompat s = π s := rfl

/-- Inverse of `patchedHeckeIso` splits `π` on every `s : S`. -/
@[scoped simp] theorem patchedHeckeIso_symm_apply {S T : Type*} [CommRing S] [CommRing T]
    {π : S →+* T} (hπ : Function.Surjective π) {r : ℕ} (hr : 1 ≤ r)
    (smulT : T →+* Module.End S (Fin r → S))
    (hcompat : ∀ (s : S) (m : Fin r → S), smulT (π s) m = s • m) (s : S) :
    (patchedHeckeIso hπ hr smulT hcompat).symm (π s) = s :=
  (patchedHeckeIso hπ hr smulT hcompat).symm_apply_apply s

/-- **Diamond Augmentation Descent of Patched Rings to Base Level**: any patched `R[Δ]`-algebra
surjection `π : A →+* B` acting on `Fin r → A` (`1 ≤ r`) descends modulo `diamondAugIdeal R Δ` to
an isomorphism of coinvariant base-level algebras. -/
noncomputable def patchedBaseIso {R Δ A B : Type*}
    [CommRing R] [CommGroup Δ] [CommRing A] [CommRing B]
    (ι : MonoidAlgebra R Δ →+* A) {π : A →+* B} (hπ : Function.Surjective π)
    {r : ℕ} (hr : 1 ≤ r) (smulT : B →+* Module.End A (Fin r → A))
    (hcompat : ∀ (s : A) (m : Fin r → A), smulT (π s) m = s • m) :
    (A ⧸ Ideal.map ι (diamondAugIdeal R Δ)) ≃+*
      (B ⧸ Ideal.map (π.comp ι) (diamondAugIdeal R Δ)) :=
  Ideal.quotientEquiv (Ideal.map ι (diamondAugIdeal R Δ))
    (Ideal.map (π.comp ι) (diamondAugIdeal R Δ))
    (patchedHeckeIso hπ hr smulT hcompat) (by
      rw [Ideal.map_map]
      rfl)

/-- Evaluation of `patchedBaseIso` on residue classes modulo `Ideal.map ι (diamondAugIdeal R Δ)`. -/
@[scoped simp] theorem patchedBaseIso_mk {R Δ A B : Type*}
    [CommRing R] [CommGroup Δ] [CommRing A] [CommRing B]
    (ι : MonoidAlgebra R Δ →+* A) {π : A →+* B} (hπ : Function.Surjective π)
    {r : ℕ} (hr : 1 ≤ r) (smulT : B →+* Module.End A (Fin r → A))
    (hcompat : ∀ (s : A) (m : Fin r → A), smulT (π s) m = s • m) (x : A) :
    patchedBaseIso ι hπ hr smulT hcompat
        (Ideal.Quotient.mk (Ideal.map ι (diamondAugIdeal R Δ)) x) =
      Ideal.Quotient.mk (Ideal.map (π.comp ι) (diamondAugIdeal R Δ)) (π x) := rfl

/-- Direct coinvariant descent for a patched `MonoidAlgebra R Δ`-quotient `π : R[Δ] →+* B` acting
on `Fin r → MonoidAlgebra R Δ` (`1 ≤ r`), identifying `R` with the coinvariants of `B`. -/
noncomputable def patchedCoinvIso {R Δ B : Type*} [CommRing R] [CommGroup Δ] [CommRing B]
    {π : MonoidAlgebra R Δ →+* B} (hπ : Function.Surjective π) {r : ℕ} (hr : 1 ≤ r)
    (smulT : B →+* Module.End (MonoidAlgebra R Δ) (Fin r → MonoidAlgebra R Δ))
    (hcompat :
      ∀ (s : MonoidAlgebra R Δ) (m : Fin r → MonoidAlgebra R Δ), smulT (π s) m = s • m) :
    R ≃+* (B ⧸ Ideal.map π (diamondAugIdeal R Δ)) :=
  (diamondCoinvEquiv R Δ).symm.trans
    (Ideal.quotientEquiv (diamondAugIdeal R Δ) (Ideal.map π (diamondAugIdeal R Δ))
      (patchedHeckeIso hπ hr smulT hcompat) rfl)

/-- Evaluation of `patchedCoinvIso` on scalars `c : R`. -/
@[scoped simp] theorem patchedCoinvIso_apply {R Δ B : Type*}
    [CommRing R] [CommGroup Δ] [CommRing B]
    {π : MonoidAlgebra R Δ →+* B} (hπ : Function.Surjective π) {r : ℕ} (hr : 1 ≤ r)
    (smulT : B →+* Module.End (MonoidAlgebra R Δ) (Fin r → MonoidAlgebra R Δ))
    (hcompat :
      ∀ (s : MonoidAlgebra R Δ) (m : Fin r → MonoidAlgebra R Δ), smulT (π s) m = s • m)
    (c : R) :
    patchedCoinvIso hπ hr smulT hcompat c =
      Ideal.Quotient.mk (Ideal.map π (diamondAugIdeal R Δ)) (π (MonoidAlgebra.single 1 c)) := by
  rw [patchedCoinvIso, RingEquiv.trans_apply, diamondCoinvEquiv_symm]
  rfl

/-- Algebraic data of a rank-`n` polarized conjugate-self-dual ordinary Galois lift over `G` with
coefficient ring `R`, Hecke algebra `T`, split places `V`, and patched free module rank `r`. -/
structure PolarizedCMLift (G R T V : Type*) [Group G] [CommRing R] [CommRing T] (n r : ℕ) where
  /-- Galois involution modeling complex conjugation on `Gal(E_bar / E)`. -/
  conjAuto : G ≃* G
  /-- Polarization multiplier character `μ : G →* Rˣ`. -/
  mu : G →* Rˣ
  /-- Framed `n`-dimensional Galois representation lift `ρ : G →* GL_n(R)`. -/
  rep : G →* Matrix.GeneralLinearGroup (Fin n) R
  /-- Invertible pairing matrix `J ∈ GL_n(R)` intertwining `ρ ∘ conjAuto` and `μ · (ρ ∘ inv)ᵀ`. -/
  pairingMat : Matrix.GeneralLinearGroup (Fin n) R
  /-- Family of local decomposition subgroups `G_v ≤ G` at split places `v : V`. -/
  localSub : V → Subgroup G
  /-- Local framing change-of-basis matrices `u_v ∈ GL_n(R)` triangularizing `ρ|_{G_v}`. -/
  localBasis : V → Matrix.GeneralLinearGroup (Fin n) R
  /-- Residual congruence ideal `I ◁ R`. -/
  resIdeal : Ideal R
  /-- Residual Hecke-automorphic Galois representation `ρ_bar : G →* GL_n(R ⧸ I)`. -/
  resSeed : G →* Matrix.GeneralLinearGroup (Fin n) (R ⧸ resIdeal)
  /-- Deformation-to-Hecke algebra homomorphism `π : R →+* T`. -/
  heckeMap : R →+* T
  /-- Action of the Hecke algebra `T` on the patched free module `Fin r → R`. -/
  patchedAct : T →+* Module.End R (Fin r → R)
  /-- Automorphic Hecke trace map `t_T : G → T`. -/
  heckeTrace : G → T

variable {G R T V : Type*} [Group G] [CommRing R] [CommRing T] {n r : ℕ}

/-- Polarized conjugate-self-duality predicate on `L : PolarizedCMLift G R T V n r`. -/
def IsPolarizedDual (L : PolarizedCMLift G R T V n r) : Prop :=
  (∀ g : G, L.conjAuto (L.conjAuto g) = g) ∧
    ∀ g : G, L.pairingMat.val * (L.rep (L.conjAuto g)).val * L.pairingMat⁻¹.val =
      ((L.mu g : Rˣ) : R) • ((L.rep g⁻¹).val).transpose

/-- Regular ordinary upper-triangularity predicate at every split place `v : V`. -/
def IsRegularOrdinary (L : PolarizedCMLift G R T V n r) : Prop :=
  (∀ (v : V) (h : G), h ∈ L.localSub v → ∀ i j : Fin n, j < i →
    ((L.localBasis v).val * (L.rep h).val * (L.localBasis v)⁻¹.val) i j = 0) ∧
    ∀ (v : V) (i j : Fin n), i ≠ j → ∃ h ∈ L.localSub v,
      ((L.localBasis v).val * (L.rep h).val * (L.localBasis v)⁻¹.val) i i ≠
        ((L.localBasis v).val * (L.rep h).val * (L.localBasis v)⁻¹.val) j j

/-- Residual congruence and patched Hecke compatibility predicate on `PolarizedCMLift`. -/
def IsPatchedLift (L : PolarizedCMLift G R T V n r) : Prop :=
  (∀ g : G, (L.rep g).val.map (Ideal.Quotient.mk L.resIdeal) = (L.resSeed g).val) ∧
    Function.Surjective L.heckeMap ∧
    (∀ (s : R) (m : Fin r → R), L.patchedAct (L.heckeMap s) m = s • m) ∧
    ∀ g : G, L.heckeMap ((L.rep g).val.trace) = L.heckeTrace g

/-- Combined hypothesis predicate for polarized conjugate-self-dual ordinary CM automorphy
lifting over a nonzero (`1 ≤ r`) patched free module. -/
def IsPolarizedOrdCMLift (L : PolarizedCMLift G R T V n r) : Prop :=
  1 ≤ r ∧ IsPolarizedDual L ∧ IsRegularOrdinary L ∧ IsPatchedLift L

/-- Polarized conjugate-self-duality implies `tr(ρ(conjAuto g)) = μ(g) * tr(ρ(g⁻¹))`. -/
theorem trace_conjAuto_of_polarized {L : PolarizedCMLift G R T V n r}
    (hpol : IsPolarizedDual L) (g : G) :
    (L.rep (L.conjAuto g)).val.trace = ((L.mu g : Rˣ) : R) * (L.rep g⁻¹).val.trace := by
  have hconj : (L.pairingMat.val * (L.rep (L.conjAuto g)).val * L.pairingMat⁻¹.val).trace =
      (L.rep (L.conjAuto g)).val.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, gl_inv_mul_val L.pairingMat, Matrix.one_mul]
  rw [← hconj, hpol.2 g, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]

/-- At every split place `v : V`, `(L.rep h).val.trace` (`h ∈ L.localSub v`) equals the sum of its
local ordinary diagonal character values in the framing `L.localBasis v`. -/
theorem trace_upperTri_eq_sum_diag {L : PolarizedCMLift G R T V n r}
    (hord : IsRegularOrdinary L) (v : V) {h : G} (hh : h ∈ L.localSub v) :
    (L.rep h).val.trace =
      ∑ i : Fin n, ((L.localBasis v).val * (L.rep h).val * (L.localBasis v)⁻¹.val) i i ∧
      ∀ i j : Fin n, j < i →
        ((L.localBasis v).val * (L.rep h).val * (L.localBasis v)⁻¹.val) i j = 0 := by
  refine ⟨?_, hord.1 v h hh⟩
  have hconj : ((L.localBasis v).val * (L.rep h).val * (L.localBasis v)⁻¹.val).trace =
      (L.rep h).val.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, gl_inv_mul_val (L.localBasis v), Matrix.one_mul]
  exact hconj.symm

/-- Canonical Hecke specialization homomorphism `eig : T →+* R` splitting `L.heckeMap`. -/
noncomputable def heckeSpecHom {L : PolarizedCMLift G R T V n r}
    (hL : IsPolarizedOrdCMLift L) : T →+* R :=
  (patchedHeckeIso hL.2.2.2.2.1 hL.1 L.patchedAct hL.2.2.2.2.2.1).symm.toRingHom

/-- `heckeSpecHom hL` is a left inverse to `L.heckeMap` on every `s : R`. -/
@[scoped simp] theorem heckeSpecHom_heckeMap {L : PolarizedCMLift G R T V n r}
    (hL : IsPolarizedOrdCMLift L) (s : R) : heckeSpecHom hL (L.heckeMap s) = s :=
  patchedHeckeIso_symm_apply hL.2.2.2.2.1 hL.1 L.patchedAct hL.2.2.2.2.2.1 s

/-- Uniqueness of the Hecke specialization splitting `L.heckeMap`. -/
theorem heckeSpecHom_unique {L : PolarizedCMLift G R T V n r} (hL : IsPolarizedOrdCMLift L)
    (φ : T →+* R) (hφ : φ.comp L.heckeMap = RingHom.id R) : φ = heckeSpecHom hL := by
  ext t
  obtain ⟨s, rfl⟩ := hL.2.2.2.2.1 t
  have hs : φ (L.heckeMap s) = s := RingHom.congr_fun hφ s
  rw [hs, heckeSpecHom_heckeMap]

/-- **Polarized Conjugate-Self-Dual CM Ordinary Automorphy Lifting Theorem**: every
`PolarizedCMLift` satisfying `IsPolarizedOrdCMLift L` factors through a unique Hecke specialization
`eig : T →+* R` splitting `L.heckeMap`, matching Galois traces with Hecke eigenvalues and
transferring the conjugate-self-dual trace identity to the automorphic Hecke side. -/
theorem cm_ordinary_automorphy_lifting {L : PolarizedCMLift G R T V n r}
    (hL : IsPolarizedOrdCMLift L) :
    ∃! eig : T →+* R,
      eig.comp L.heckeMap = RingHom.id R ∧
        (∀ g : G, (L.rep g).val.trace = eig (L.heckeTrace g)) ∧
        ∀ g : G, eig (L.heckeTrace (L.conjAuto g)) =
          ((L.mu g : Rˣ) : R) * eig (L.heckeTrace g⁻¹) := by
  refine ⟨heckeSpecHom hL, ⟨?_, ?_, ?_⟩, fun φ ⟨hφ, _, _⟩ ↦ heckeSpecHom_unique hL φ hφ⟩
  · exact RingHom.ext fun s ↦ heckeSpecHom_heckeMap hL s
  · intro g
    rw [← hL.2.2.2.2.2.2 g, heckeSpecHom_heckeMap]
  · intro g
    rw [← hL.2.2.2.2.2.2 (L.conjAuto g), ← hL.2.2.2.2.2.2 g⁻¹, heckeSpecHom_heckeMap,
      heckeSpecHom_heckeMap]
    exact trace_conjAuto_of_polarized hL.2.1 g

/-- Polarized conjugate-self-dual symmetry holds directly inside the Hecke algebra `T`. -/
theorem heckeTrace_conjAuto_eq {L : PolarizedCMLift G R T V n r}
    (hL : IsPolarizedOrdCMLift L) (g : G) :
    L.heckeTrace (L.conjAuto g) = L.heckeMap ((L.mu g : Rˣ) : R) * L.heckeTrace g⁻¹ := by
  rw [← hL.2.2.2.2.2.2 (L.conjAuto g), ← hL.2.2.2.2.2.2 g⁻¹, ← map_mul,
    trace_conjAuto_of_polarized hL.2.1 g]

/-- Reducing the specialized Hecke eigenvalue mod `L.resIdeal` gives `(L.resSeed g).val.trace`. -/
theorem heckeSpecHom_resSeed_trace {L : PolarizedCMLift G R T V n r}
    (hL : IsPolarizedOrdCMLift L) (g : G) :
    Ideal.Quotient.mk L.resIdeal (heckeSpecHom hL (L.heckeTrace g)) =
      (L.resSeed g).val.trace := by
  rw [← hL.2.2.2.2.2.2 g, heckeSpecHom_heckeMap, ← hL.2.2.2.1 g]
  simp [Matrix.trace, Matrix.diag]

end PatchedFaithfulnessAndCM

/-! ### 4. Concrete non-scalar ground producers and sharpness counterexamples -/

section GroundProducersAndSharpness

/-- Canonical diagonal `GL_n(R)` representation built from `χ : Fin n → (G →* Rˣ)`. -/
def diagRepGL {G R : Type*} [Group G] [CommRing R] {n : ℕ}
    (χ : Fin n → (G →* Rˣ)) : G →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun g :=
    { val := Matrix.diagonal fun i ↦ ((χ i g : Rˣ) : R)
      inv := Matrix.diagonal fun i ↦ (((χ i g)⁻¹ : Rˣ) : R)
      val_inv := by simp [Matrix.diagonal_mul_diagonal]
      inv_val := by simp [Matrix.diagonal_mul_diagonal] }
  map_one' := Units.ext (by simp [Matrix.diagonal_one])
  map_mul' g₁ g₂ := Units.ext (by
    change Matrix.diagonal (fun k ↦ ((χ k (g₁ * g₂) : Rˣ) : R)) =
      Matrix.diagonal (fun k ↦ ((χ k g₁ : Rˣ) : R)) *
        Matrix.diagonal (fun k ↦ ((χ k g₂ : Rˣ) : R))
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun k ↦ by simp [map_mul]))

/-- Matrix value of `diagRepGL χ g`. -/
@[scoped simp] theorem val_diagRepGL {G R : Type*} [Group G] [CommRing R] {n : ℕ}
    (χ : Fin n → (G →* Rˣ)) (g : G) :
    (diagRepGL χ g).val = Matrix.diagonal fun i ↦ ((χ i g : Rˣ) : R) := rfl

private theorem gl_one_conj {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (1 : Matrix.GeneralLinearGroup (Fin n) R).val * M *
      (1 : Matrix.GeneralLinearGroup (Fin n) R)⁻¹.val = M := by
  have hone_inv : (1 : Matrix.GeneralLinearGroup (Fin n) R)⁻¹.val = 1 := by
    rw [inv_one]
    rfl
  change 1 * M * (1 : Matrix.GeneralLinearGroup (Fin n) R)⁻¹.val = M
  rw [hone_inv, Matrix.one_mul, Matrix.mul_one]

private theorem diagRepGL_upperTri {G R : Type*} [Group G] [CommRing R] {n : ℕ}
    (χ : Fin n → (G →* Rˣ)) (g : G) (i j : Fin n) (hji : j < i) :
    ((1 : Matrix.GeneralLinearGroup (Fin n) R).val * (diagRepGL χ g).val *
      (1 : Matrix.GeneralLinearGroup (Fin n) R)⁻¹.val) i j = 0 := by
  rw [gl_one_conj, val_diagRepGL]
  exact Matrix.diagonal_apply_ne _ (ne_of_gt hji)

private theorem diagRepGL_diag_entry {G R : Type*} [Group G] [CommRing R] {n : ℕ}
    (χ : Fin n → (G →* Rˣ)) (g : G) (i : Fin n) :
    ((1 : Matrix.GeneralLinearGroup (Fin n) R).val * (diagRepGL χ g).val *
      (1 : Matrix.GeneralLinearGroup (Fin n) R)⁻¹.val) i i = ((χ i g : Rˣ) : R) := by
  rw [gl_one_conj, val_diagRepGL, Matrix.diagonal_apply_eq]

private theorem diagRepGL_conj_one_ne {G R : Type*} [Group G] [CommRing R] {n : ℕ}
    (χ : Fin n → (G →* Rˣ)) (g : G) {i j : Fin n}
    (hne : ((χ i g : Rˣ) : R) ≠ ((χ j g : Rˣ) : R)) :
    ((1 : Matrix.GeneralLinearGroup (Fin n) R).val * (diagRepGL χ g).val *
      (1 : Matrix.GeneralLinearGroup (Fin n) R)⁻¹.val) i i ≠
    ((1 : Matrix.GeneralLinearGroup (Fin n) R).val * (diagRepGL χ g).val *
      (1 : Matrix.GeneralLinearGroup (Fin n) R)⁻¹.val) j j := by
  rwa [diagRepGL_diag_entry, diagRepGL_diag_entry]

private theorem diagRepGL_map_quotient {G R : Type*} [Group G] [CommRing R] {n : ℕ}
    (I : Ideal R) (χ : Fin n → (G →* Rˣ)) (g : G) :
    ((diagRepGL χ g).val).map (Ideal.Quotient.mk I) =
      (diagRepGL (fun i ↦ (Units.map (Ideal.Quotient.mk I).toMonoidHom).comp (χ i)) g).val := by
  ext i j
  rw [Matrix.map_apply, val_diagRepGL, val_diagRepGL]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]

private theorem fin_two_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨_ + 2, h⟩ => by omega

private theorem fin_three_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨_ + 3, h⟩ => by omega

private theorem fin_two_ne_of_zero_ne_one {α : Type*} (d : Fin 2 → α)
    (hd : d 0 ≠ d 1) {i j : Fin 2} : i ≠ j → d i ≠ d j :=
  fin_two_cases (P := fun x ↦ ∀ y, x ≠ y → d x ≠ d y)
    (fin_two_cases (fun h ↦ False.elim (h rfl)) (fun _ ↦ hd))
    (fin_two_cases (fun _ ↦ hd.symm) (fun h ↦ False.elim (h rfl))) i j

private theorem fin_three_ne_of_pairwise {α : Type*} (d : Fin 3 → α)
    (h01 : d 0 ≠ d 1) (h02 : d 0 ≠ d 2) (h12 : d 1 ≠ d 2) {i j : Fin 3} : i ≠ j → d i ≠ d j :=
  fin_three_cases (P := fun x ↦ ∀ y, x ≠ y → d x ≠ d y)
    (fin_three_cases (fun h ↦ False.elim (h rfl)) (fun _ ↦ h01) (fun _ ↦ h02))
    (fin_three_cases (fun _ ↦ h01.symm) (fun h ↦ False.elim (h rfl)) (fun _ ↦ h12))
    (fin_three_cases (fun _ ↦ h02.symm) (fun _ ↦ h12.symm) (fun h ↦ False.elim (h rfl))) i j

/-- Group homomorphism `Multiplicative ℤ →* Rˣ` sending `ofAdd m` to `u ^ m`. -/
def unitZpowHom {R : Type*} [CommRing R] (u : Rˣ) : Multiplicative ℤ →* Rˣ where
  toFun x := u ^ x.toAdd
  map_one' := zpow_zero u
  map_mul' a b := zpow_add u a.toAdd b.toAdd

/-- Evaluation of `unitZpowHom u` on `Multiplicative.ofAdd m`. -/
@[scoped simp] theorem unitZpowHom_ofAdd {R : Type*} [CommRing R] (u : Rˣ) (m : ℤ) :
    unitZpowHom u (Multiplicative.ofAdd m) = u ^ m := rfl

/-- Coordinatewise action of `MonoidAlgebra R Δ ⧸ diamondAugIdeal R Δ` on `Fin r → R`. -/
noncomputable def coinvModuleAct (R Δ : Type*) [CommRing R] [CommGroup Δ] (r : ℕ) :
    (MonoidAlgebra R Δ ⧸ diamondAugIdeal R Δ) →+* Module.End R (Fin r → R) where
  toFun q :=
    { toFun := fun m i ↦ diamondCoinvEquiv R Δ q * m i
      map_add' := fun m₁ m₂ ↦ funext fun i ↦ mul_add (diamondCoinvEquiv R Δ q) (m₁ i) (m₂ i)
      map_smul' := fun c m ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_one' := LinearMap.ext fun m ↦ funext fun i ↦ by simp
  map_mul' q₁ q₂ := LinearMap.ext fun m ↦ funext fun i ↦ by simp [mul_assoc]
  map_zero' := LinearMap.ext fun m ↦ funext fun i ↦ by simp
  map_add' q₁ q₂ := LinearMap.ext fun m ↦ funext fun i ↦ by simp [add_mul]

/-- Evaluation of `coinvModuleAct R Δ r`. -/
@[scoped simp] theorem coinvModuleAct_apply (R Δ : Type*) [CommRing R] [CommGroup Δ] (r : ℕ)
    (q : MonoidAlgebra R Δ ⧸ diamondAugIdeal R Δ) (m : Fin r → R) (i : Fin r) :
    coinvModuleAct R Δ r q m i = diamondCoinvEquiv R Δ q * m i := rfl

/-- Nonzero augmentation generator `[ofAdd 1] - 1` in `ℤ[Multiplicative (ZMod 3)]`. -/
noncomputable def augGenThree : MonoidAlgebra ℤ (Multiplicative (ZMod 3)) :=
  MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) 1 - 1

/-- Nonzero augmentation generator `[ofAdd 1] - 1` in `(ZMod 5)[Multiplicative (ZMod 5)]`. -/
noncomputable def augGenFive : MonoidAlgebra (ZMod 5) (Multiplicative (ZMod 5)) :=
  MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 5)) 1 - 1

/-- Both concrete diamond generators `augGenThree` and `augGenFive` are nonzero elements of
their respective augmentation ideals. -/
theorem augGen_mem_and_ne_zero :
    augGenThree ∈ diamondAugIdeal ℤ (Multiplicative (ZMod 3)) ∧ augGenThree ≠ 0 ∧
      augGenFive ∈ diamondAugIdeal (ZMod 5) (Multiplicative (ZMod 5)) ∧ augGenFive ≠ 0 := by
  refine ⟨single_sub_one_mem_augIdeal _, fun h ↦ ?_, single_sub_one_mem_augIdeal _, fun h ↦ ?_⟩
  · have hne : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 := fun hc ↦
      (by decide : (1 : ZMod 3) ≠ 0) (Multiplicative.ofAdd.injective hc)
    have hval : augGenThree.coeff (Multiplicative.ofAdd (1 : ZMod 3)) = 0 := h ▸ rfl
    change (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℤ) -
      MonoidAlgebra.single 1 1).coeff (Multiplicative.ofAdd (1 : ZMod 3)) = 0 at hval
    rw [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hval
    norm_num at hval
  · have hne : Multiplicative.ofAdd (1 : ZMod 5) ≠ 1 := fun hc ↦
      (by decide : (1 : ZMod 5) ≠ 0) (Multiplicative.ofAdd.injective hc)
    have hval : augGenFive.coeff (Multiplicative.ofAdd (1 : ZMod 5)) = 0 := h ▸ rfl
    change (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 5)) (1 : ZMod 5) -
      MonoidAlgebra.single 1 1).coeff (Multiplicative.ofAdd (1 : ZMod 5)) = 0 at hval
    rw [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, sub_zero] at hval
    exact (by decide : (1 : ZMod 5) ≠ 0) hval

/-- Ground producer 1: a concrete non-scalar rank-`2` polarized CM ordinary lift over `ℤ` for
`Multiplicative ℤ × Multiplicative (ZMod 3)` with `Multiplicative (ZMod 3)` coinvariants. -/
noncomputable def cmLiftInt :
    PolarizedCMLift (Multiplicative ℤ × Multiplicative (ZMod 3)) ℤ
      (MonoidAlgebra ℤ (Multiplicative (ZMod 3)) ⧸ diamondAugIdeal ℤ (Multiplicative (ZMod 3)))
      (Fin 2) 2 2 :=
  let chars : Fin 2 → (Multiplicative ℤ × Multiplicative (ZMod 3) →* ℤˣ) :=
    fun i ↦ if i = 0 then (unitZpowHom (-1 : ℤˣ)).comp (MonoidHom.fst _ _) else 1
  { conjAuto :=
      (MulEquiv.inv (Multiplicative ℤ)).prodCongr (MulEquiv.inv (Multiplicative (ZMod 3)))
    mu := 1
    rep := diagRepGL chars
    pairingMat := 1
    localSub := fun _ ↦ ⊤
    localBasis := fun _ ↦ 1
    resIdeal := Ideal.span {(5 : ℤ)}
    resSeed := diagRepGL fun i ↦
      (Units.map (Ideal.Quotient.mk (Ideal.span {(5 : ℤ)})).toMonoidHom).comp (chars i)
    heckeMap := (diamondCoinvEquiv ℤ (Multiplicative (ZMod 3))).symm.toRingHom
    patchedAct := coinvModuleAct ℤ (Multiplicative (ZMod 3)) 2
    heckeTrace := fun g ↦
      (diamondCoinvEquiv ℤ (Multiplicative (ZMod 3))).symm ((diagRepGL chars g).val.trace) }

/-- `cmLiftInt` satisfies `IsPolarizedOrdCMLift` along with all three constituent predicates. -/
theorem isPolarizedOrdCMLift_cmLiftInt :
    IsPolarizedOrdCMLift cmLiftInt ∧ IsPolarizedDual cmLiftInt ∧
      IsRegularOrdinary cmLiftInt ∧ IsPatchedLift cmLiftInt := by
  let chars : Fin 2 → (Multiplicative ℤ × Multiplicative (ZMod 3) →* ℤˣ) :=
    fun i ↦ if i = 0 then (unitZpowHom (-1 : ℤˣ)).comp (MonoidHom.fst _ _) else 1
  have hpol : IsPolarizedDual cmLiftInt := by
    refine ⟨fun g ↦ Prod.ext (inv_inv g.1) (inv_inv g.2), fun g ↦ ?_⟩
    change (1 : Matrix.GeneralLinearGroup (Fin 2) ℤ).val * (diagRepGL chars g⁻¹).val *
      (1 : Matrix.GeneralLinearGroup (Fin 2) ℤ)⁻¹.val =
      (1 : ℤ) • ((diagRepGL chars g⁻¹).val).transpose
    rw [gl_one_conj, one_smul, val_diagRepGL, Matrix.diagonal_transpose]
  have hord : IsRegularOrdinary cmLiftInt := by
    refine ⟨fun _ h _ i j hji ↦ diagRepGL_upperTri chars h i j hji, fun v i j hij ↦ ?_⟩
    refine ⟨(Multiplicative.ofAdd 1, 1), Subgroup.mem_top _,
      fin_two_ne_of_zero_ne_one (fun k ↦ ((cmLiftInt.localBasis v).val *
        (cmLiftInt.rep (Multiplicative.ofAdd 1, 1)).val *
        (cmLiftInt.localBasis v)⁻¹.val) k k) ?_ hij⟩
    refine diagRepGL_conj_one_ne chars (Multiplicative.ofAdd 1, 1) ?_
    simp [chars]
  have hpat : IsPatchedLift cmLiftInt := by
    refine ⟨fun g ↦ diagRepGL_map_quotient (Ideal.span {(5 : ℤ)}) chars g,
      (diamondCoinvEquiv ℤ (Multiplicative (ZMod 3))).symm.surjective, fun s m ↦ ?_, fun _ ↦ rfl⟩
    ext i
    simp [cmLiftInt]
  exact ⟨⟨by norm_num, hpol, hord, hpat⟩, hpol, hord, hpat⟩

/-- The representation of `cmLiftInt` is genuinely non-scalar at `(ofAdd 1, 1)`. -/
theorem cmLiftInt_rep_nonscalar (c : ℤ) :
    (PolarizedCMLift.rep cmLiftInt (Multiplicative.ofAdd 1, 1)).val ≠
      c • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [cmLiftInt] at h00 h11
  omega

/-- Antidiagonal `2 × 2` permutation matrix `[[0, 1], [1, 0]] ∈ GL_2(R)`. -/
def swapMatGL (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R :=
  let M : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hmul : M * M = 1 := by
    ext ⟨_ | _ | i, hi⟩ ⟨_ | _ | j, hj⟩
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    · omega
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    · omega
    · omega
    · omega
    · omega
  { val := M, inv := M, val_inv := hmul, inv_val := hmul }

/-- Conjugating `Matrix.diagonal d` by `swapMatGL R` swaps its two diagonal entries. -/
theorem swapMatGL_conj_diagonal (R : Type*) [CommRing R] (d : Fin 2 → R) :
    (swapMatGL R).val * Matrix.diagonal d * (swapMatGL R)⁻¹.val =
      Matrix.diagonal fun i ↦ if i = 0 then d 1 else d 0 := by
  have hinv : (swapMatGL R)⁻¹.val = (swapMatGL R).val := rfl
  rw [hinv]
  refine Matrix.ext (fin_two_cases (fin_two_cases ?_ ?_) (fin_two_cases ?_ ?_))
  · simp [swapMatGL, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [swapMatGL, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [swapMatGL, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [swapMatGL, Matrix.mul_apply, Fin.sum_univ_two]

/-- Ground producer 2: a concrete rank-`2` polarized CM ordinary lift over `ZMod 5` with
non-scalar antidiagonal pairing matrix `swapMatGL (ZMod 5)` and diamond coinvariants over
`Multiplicative (ZMod 5)`. -/
noncomputable def cmLiftQuinary :
    PolarizedCMLift (Multiplicative ℤ) (ZMod 5)
      (MonoidAlgebra (ZMod 5) (Multiplicative (ZMod 5)) ⧸
        diamondAugIdeal (ZMod 5) (Multiplicative (ZMod 5)))
      (Fin 2) 2 2 :=
  let u₂ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let chars : Fin 2 → (Multiplicative ℤ →* (ZMod 5)ˣ) :=
    fun i ↦ if i = 0 then unitZpowHom u₂ else unitZpowHom u₂⁻¹
  { conjAuto := MulEquiv.refl (Multiplicative ℤ)
    mu := 1
    rep := diagRepGL chars
    pairingMat := swapMatGL (ZMod 5)
    localSub := fun _ ↦ ⊤
    localBasis := fun _ ↦ 1
    resIdeal := ⊥
    resSeed := diagRepGL fun i ↦
      (Units.map (Ideal.Quotient.mk (⊥ : Ideal (ZMod 5))).toMonoidHom).comp (chars i)
    heckeMap := (diamondCoinvEquiv (ZMod 5) (Multiplicative (ZMod 5))).symm.toRingHom
    patchedAct := coinvModuleAct (ZMod 5) (Multiplicative (ZMod 5)) 2
    heckeTrace := fun g ↦
      (diamondCoinvEquiv (ZMod 5) (Multiplicative (ZMod 5))).symm
        ((diagRepGL chars g).val.trace) }

/-- `cmLiftQuinary` satisfies `IsPolarizedOrdCMLift`. -/
theorem isPolarizedOrd_cmLiftQuinary : IsPolarizedOrdCMLift cmLiftQuinary := by
  let u₂ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let chars : Fin 2 → (Multiplicative ℤ →* (ZMod 5)ˣ) :=
    fun i ↦ if i = 0 then unitZpowHom u₂ else unitZpowHom u₂⁻¹
  refine ⟨by norm_num, ⟨fun _ ↦ rfl, fun g ↦ ?_⟩,
    ⟨fun _ h _ i j hji ↦ diagRepGL_upperTri chars h i j hji, fun v i j hij ↦ ?_⟩,
    ⟨fun g ↦ diagRepGL_map_quotient (⊥ : Ideal (ZMod 5)) chars g,
      (diamondCoinvEquiv (ZMod 5) (Multiplicative (ZMod 5))).symm.surjective,
      fun s m ↦ ?_, fun _ ↦ rfl⟩⟩
  · change (swapMatGL (ZMod 5)).val * (diagRepGL chars g).val * (swapMatGL (ZMod 5))⁻¹.val =
      (1 : ZMod 5) • ((diagRepGL chars g⁻¹).val).transpose
    rw [one_smul, val_diagRepGL, val_diagRepGL, Matrix.diagonal_transpose, swapMatGL_conj_diagonal]
    refine congrArg Matrix.diagonal (funext (fin_two_cases ?_ ?_))
    · simp [chars, unitZpowHom]
    · simp [chars, unitZpowHom]
  · refine ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _,
      fin_two_ne_of_zero_ne_one (fun k ↦ ((cmLiftQuinary.localBasis v).val *
        (cmLiftQuinary.rep (Multiplicative.ofAdd 1)).val *
        (cmLiftQuinary.localBasis v)⁻¹.val) k k) ?_ hij⟩
    refine diagRepGL_conj_one_ne chars (Multiplicative.ofAdd 1) ?_
    decide
  · ext i
    simp [cmLiftQuinary]

/-- Both the representation and pairing matrix of `cmLiftQuinary` are non-scalar over `ZMod 5`. -/
theorem cmLiftQuinary_nonscalar :
    (∀ c : ZMod 5, (PolarizedCMLift.rep cmLiftQuinary (Multiplicative.ofAdd 1)).val ≠
      c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) ∧
    ∀ c : ZMod 5, (PolarizedCMLift.pairingMat cmLiftQuinary).val ≠
      c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
  refine ⟨fun c h ↦ ?_, fun c h ↦ ?_⟩
  · have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [cmLiftQuinary] at h00 h11
    exact (by decide : (2 : ZMod 5) ≠ 3) (h00.trans h11.symm)
  · have h01 := congrFun (congrFun h 0) 1
    change (swapMatGL (ZMod 5)).val 0 1 = (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) 0 1 at h01
    have h10 : (1 : ZMod 5) = 0 := by simpa [swapMatGL] using h01
    exact (by decide : (1 : ZMod 5) ≠ 0) h10

/-- Ground producer 3: a concrete rank-`3` infinite-image polarized CM ordinary lift over `ℚ` on
`Multiplicative ℤ` with three pairwise distinct ordinary characters `(3^m, 1, 3^(-m))`. -/
noncomputable def cmLiftRat :
    PolarizedCMLift (Multiplicative ℤ) ℚ
      (MonoidAlgebra ℚ (Multiplicative (ZMod 3)) ⧸ diamondAugIdeal ℚ (Multiplicative (ZMod 3)))
      (Fin 2) 3 2 :=
  let u₃ : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
  let chars : Fin 3 → (Multiplicative ℤ →* ℚˣ) :=
    fun i ↦ if i = 0 then unitZpowHom u₃ else if i = 1 then 1 else unitZpowHom u₃⁻¹
  { conjAuto := MulEquiv.inv (Multiplicative ℤ)
    mu := 1
    rep := diagRepGL chars
    pairingMat := 1
    localSub := fun _ ↦ ⊤
    localBasis := fun _ ↦ 1
    resIdeal := ⊥
    resSeed := diagRepGL fun i ↦
      (Units.map (Ideal.Quotient.mk (⊥ : Ideal ℚ)).toMonoidHom).comp (chars i)
    heckeMap := (diamondCoinvEquiv ℚ (Multiplicative (ZMod 3))).symm.toRingHom
    patchedAct := coinvModuleAct ℚ (Multiplicative (ZMod 3)) 2
    heckeTrace := fun g ↦
      (diamondCoinvEquiv ℚ (Multiplicative (ZMod 3))).symm ((diagRepGL chars g).val.trace) }

/-- `cmLiftRat` satisfies `IsPolarizedOrdCMLift` in rank `3` over `ℚ`. -/
theorem isPolarizedOrdCMLift_cmLiftRat : IsPolarizedOrdCMLift cmLiftRat := by
  let u₃ : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
  let chars : Fin 3 → (Multiplicative ℤ →* ℚˣ) :=
    fun i ↦ if i = 0 then unitZpowHom u₃ else if i = 1 then 1 else unitZpowHom u₃⁻¹
  refine ⟨by norm_num, ⟨fun g ↦ inv_inv g, fun g ↦ ?_⟩,
    ⟨fun _ h _ i j hji ↦ diagRepGL_upperTri chars h i j hji, fun v i j hij ↦ ?_⟩,
    ⟨fun g ↦ diagRepGL_map_quotient (⊥ : Ideal ℚ) chars g,
      (diamondCoinvEquiv ℚ (Multiplicative (ZMod 3))).symm.surjective,
      fun s m ↦ ?_, fun _ ↦ rfl⟩⟩
  · change (1 : Matrix.GeneralLinearGroup (Fin 3) ℚ).val * (diagRepGL chars g⁻¹).val *
      (1 : Matrix.GeneralLinearGroup (Fin 3) ℚ)⁻¹.val =
      (1 : ℚ) • ((diagRepGL chars g⁻¹).val).transpose
    rw [gl_one_conj, one_smul, val_diagRepGL, Matrix.diagonal_transpose]
  · refine ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _, ?_⟩
    have huinv_mul : (3 : ℚ) * ((u₃⁻¹ : ℚˣ) : ℚ) = 1 := u₃.val_inv
    refine fin_three_ne_of_pairwise
      (fun k ↦ ((cmLiftRat.localBasis v).val *
        (cmLiftRat.rep (Multiplicative.ofAdd 1)).val *
        (cmLiftRat.localBasis v)⁻¹.val) k k)
      (diagRepGL_conj_one_ne chars (Multiplicative.ofAdd 1) ?_)
      (diagRepGL_conj_one_ne chars (Multiplicative.ofAdd 1) ?_)
      (diagRepGL_conj_one_ne chars (Multiplicative.ofAdd 1) ?_) hij
    · change ((u₃ ^ (1 : ℤ) : ℚˣ) : ℚ) ≠ 1
      rw [zpow_one]
      change (3 : ℚ) ≠ 1
      norm_num
    · change ((u₃ ^ (1 : ℤ) : ℚˣ) : ℚ) ≠ (((u₃⁻¹) ^ (1 : ℤ) : ℚˣ) : ℚ)
      rw [zpow_one, zpow_one]
      intro heq
      have hm : (3 : ℚ) * 3 = 1 := by simpa [u₃, ← heq] using huinv_mul
      norm_num at hm
    · change (1 : ℚ) ≠ (((u₃⁻¹) ^ (1 : ℤ) : ℚˣ) : ℚ)
      rw [zpow_one]
      intro heq
      simp [← heq] at huinv_mul
  · ext i
    simp [cmLiftRat]

/-- The rank-`3` representation of `cmLiftRat` is genuinely non-scalar at `ofAdd 1`. -/
theorem cmLiftRat_rep_nonscalar (c : ℚ) :
    (PolarizedCMLift.rep cmLiftRat (Multiplicative.ofAdd 1)).val ≠
      c • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [cmLiftRat] at h00 h11
  have h31 : (3 : ℚ) = 1 := h00.trans h11.symm
  norm_num at h31

/-- **Sharpness 1(a) — Characteristic-Dividing-Rank Trace Vanishing**: in `Matrix (Fin 2) (Fin 2)
(ZMod 2)`, where `(2 : ZMod 2) = 0`, the identity matrix has trace `1 + 1 = 0`. -/
theorem trace_one_matrix_zmod_two : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace = 0 := by
  rw [Matrix.trace_one, Fintype.card_fin]
  decide

/-- **Sharpness 1(b) — Non-Trivial Intersection**: in characteristic `2` and rank `2`, `1` lies in
`scalarMatSubmodule (ZMod 2) 2 ⊓ traceZeroSubmodule (ZMod 2) 2`. -/
theorem one_mem_inf_char_two :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈
      scalarMatSubmodule (ZMod 2) 2 ⊓ traceZeroSubmodule (ZMod 2) 2 :=
  ⟨one_mem_scalarMatSubmodule (ZMod 2) 2, trace_one_matrix_zmod_two⟩

/-- **Sharpness 1(c) — Failure of Adjoint Splitting when `(n : k) = 0`**: over `ZMod 2` in rank `2`,
`scalarMatSubmodule` and `traceZeroSubmodule` are neither disjoint nor complementary. -/
theorem not_disjoint_scalar_char_two :
    ¬ Disjoint (scalarMatSubmodule (ZMod 2) 2) (traceZeroSubmodule (ZMod 2) 2) ∧
      ¬ IsCompl (scalarMatSubmodule (ZMod 2) 2) (traceZeroSubmodule (ZMod 2) 2) := by
  have hnd : ¬ Disjoint (scalarMatSubmodule (ZMod 2) 2) (traceZeroSubmodule (ZMod 2) 2) := by
    rw [Submodule.disjoint_def]
    intro hd
    have hone0 := hd 1 (one_mem_scalarMatSubmodule (ZMod 2) 2) trace_one_matrix_zmod_two
    have h00 := congrFun (congrFun hone0 0) 0
    simp at h00
  exact ⟨hnd, fun hc ↦ hnd hc.disjoint⟩

/-- **Sharpness 1(d) — Radical Degeneracy of `traceForm` on `𝔰𝔩_2(𝔽_2)`**: when `(2 : ZMod 2) = 0`,
`1 ∈ traceZeroSubmodule (ZMod 2) 2` is nonzero yet orthogonal to `traceZeroSubmodule (ZMod 2) 2`. -/
theorem traceForm_degenerate_char_two :
    ∃ A ∈ traceZeroSubmodule (ZMod 2) 2,
      A ≠ 0 ∧ ∀ B ∈ traceZeroSubmodule (ZMod 2) 2, traceForm (ZMod 2) 2 A B = 0 := by
  refine ⟨1, trace_one_matrix_zmod_two, fun h ↦ ?_, fun B hB ↦ ?_⟩
  · have h00 := congrFun (congrFun h 0) 0
    simp at h00
  · rw [traceForm_apply, Matrix.one_mul]
    exact hB

/-- Multiplication action of `ZMod 5` on the cyclic torsion `ℤ`-module `ZMod 5`. -/
def torsionHeckeAct : ZMod 5 →+* Module.End ℤ (ZMod 5) where
  toFun t :=
    { toFun := fun m ↦ t * m
      map_add' := fun m₁ m₂ ↦ mul_add t m₁ m₂
      map_smul' := fun s m ↦ by
        simp only [zsmul_eq_mul, RingHom.id_apply]
        ring }
  map_one' := LinearMap.ext fun m ↦ by simp
  map_mul' t₁ t₂ := LinearMap.ext fun m ↦ by simp [mul_assoc]
  map_zero' := LinearMap.ext fun m ↦ by simp
  map_add' t₁ t₂ := LinearMap.ext fun m ↦ by simp [add_mul]

/-- **Sharpness 2(a) — Compatible Action on a Nonzero Torsion Module**: `Int.castRingHom (ZMod 5)`
is surjective and acts compatibly via `torsionHeckeAct` on the nontrivial `ℤ`-module `ZMod 5`. -/
theorem torsionHeckeAct_compat :
    Function.Surjective (Int.castRingHom (ZMod 5)) ∧ Nontrivial (ZMod 5) ∧
      ∀ (s : ℤ) (m : ZMod 5), torsionHeckeAct (Int.castRingHom (ZMod 5) s) m = s • m := by
  refine ⟨ZMod.ringHom_surjective (Int.castRingHom (ZMod 5)), ⟨⟨0, 1, by decide⟩⟩, fun s m ↦ ?_⟩
  change (s : ZMod 5) * m = s • m
  rw [zsmul_eq_mul]

/-- **Sharpness 2(b) — Failure of `R = T` Faithfulness Without Freeness**: `Int.castRingHom
(ZMod 5)` acts compatibly on `ZMod 5` yet has nontrivial kernel and is not injective. -/
theorem not_injective_intCast_five :
    ¬ Function.Injective (Int.castRingHom (ZMod 5)) ∧
      RingHom.ker (Int.castRingHom (ZMod 5)) ≠ ⊥ := by
  have hker : (5 : ℤ) ∈ RingHom.ker (Int.castRingHom (ZMod 5)) := by
    rw [RingHom.mem_ker]
    decide
  have hne : RingHom.ker (Int.castRingHom (ZMod 5)) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hker
    norm_num at hker
  exact ⟨fun hinj ↦ hne ((RingHom.injective_iff_ker_eq_bot _).mp hinj), hne⟩

end GroundProducersAndSharpness

end NumberTheory.GaloisDeformation.TaylorWilesDiamond
