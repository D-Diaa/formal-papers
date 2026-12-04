module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.TensorProduct

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import TauCeti.RingTheory.Idempotents.Module

/-!
# Unital Locally Matrix Algebras, Matrix Order Spectra, and Unique Normalized Traces

This module develops foundational structure theory for unital locally matrix algebras over
arbitrary fields `F`: unital `F`-algebras `A` in which every finite subset is contained in a
unital matrix subalgebra `B ≃ₐ[F] Matrix (Fin n) (Fin n) F` (`n ≥ 1`).

## Main definitions

* `PaperLib.Algebra.IsUnitalLocallyMatrix`: predicate characterizing unital locally matrix
  algebras over a field `F`.
* `PaperLib.Algebra.matrixOrderSet`: the matrix-order spectrum `D(A)` of positive integers `n`
  for which `A` embeds `Matrix (Fin n) (Fin n) F` unitally.
* `PaperLib.Matrix.algHomOfDvd`: Kronecker block-replication unital algebra embedding
  `Matrix (Fin d) (Fin d) F →ₐ[F] Matrix (Fin m) (Fin m) F` for `0 < d` and `d ∣ m`.
* `PaperLib.Algebra.IsUnitalLocallyMatrix.normalizedTrace`: canonical normalized trace
  `A →ₗ[F] F` under the characteristic guard `∀ n ∈ matrixOrderSet F A, (n : F) ≠ 0`.

## Main results

* `PaperLib.Algebra.pos_of_mem_matrixOrderSet`,
  `PaperLib.Algebra.one_mem_matrixOrderSet_of_nontrivial`,
  `PaperLib.Algebra.natCast_ne_zero_iff_ringChar_zero_or_coprime`,
  `PaperLib.Algebra.matrixOrderSet_congr`,
  `PaperLib.Algebra.IsUnitalLocallyMatrix.algEquiv`: basic properties and isomorphism
  invariance of unital locally matrix algebras and their matrix-order spectra.
* `PaperLib.Matrix.eq_smul_trace_of_cyclic`, `PaperLib.Matrix.trace_of_isIdempotentElem`,
  `PaperLib.Matrix.isInternal_range_mulVecLin`, `PaperLib.Matrix.trace_algHom_eq_mul_trace`,
  `PaperLib.Matrix.dvd_of_algHom`, `PaperLib.Matrix.normalizedTrace_algHom`,
  `PaperLib.Matrix.matrixOrderSet_eq_divisors`: cyclic linear functional factorization,
  idempotent trace-rank identity, divisibility for unital matrix algebra homomorphisms, and
  determination of `matrixOrderSet F (Matrix (Fin n) (Fin n) F)`.
* `PaperLib.Algebra.IsUnitalLocallyMatrix.exists_algEquiv_sup`,
  `PaperLib.Algebra.IsUnitalLocallyMatrix.normalizedTrace_eq_of_algEquiv`,
  `PaperLib.Algebra.IsUnitalLocallyMatrix.normalizedTrace_one`,
  `PaperLib.Algebra.IsUnitalLocallyMatrix.normalizedTrace_mul_comm`,
  `PaperLib.Algebra.IsUnitalLocallyMatrix.eq_normalizedTrace`,
  `PaperLib.Algebra.IsUnitalLocallyMatrix.existsUnique_normalizedTrace`: existence and
  uniqueness of the normalized trace under characteristic coprimality.
* `PaperLib.Matrix.finTwoRat_existsUnique_normalizedTrace`,
  `PaperLib.Matrix.finTwoZModTwo_not_exists_normalizedTrace`,
  `PaperLib.Matrix.finTwo_charTwo_infinite_cyclic_linearMaps`: characteristic-`0` existence
  and characteristic-`2` sharpness results.

## References

* O. Bezushchak and B. Oliynyk, *Unital locally matrix algebras and Steinitz numbers*,
  J. Algebra Appl. 19 (2020), 2050180, `doi:10.1142/s0219498820501807`.
* J. G. Glimm, *On a certain class of operator algebras*,
  Trans. Amer. Math. Soc. 95 (1960), 318–340, `doi:10.1090/s0002-9947-1960-0112057-5`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189,
  Springer, New York, 1999, `doi:10.1007/978-1-4612-0525-8`.
-/

public section

open scoped DirectSum Kronecker Matrix Pointwise

namespace PaperLib

/-! ### 1. Unital Locally Matrix Algebras and Matrix Order Spectra -/

namespace Algebra

section LocallyMatrixDefs

variable (F A : Type*) [Field F] [Ring A] [Algebra F A]

/-- A unital `F`-algebra `A` is *locally matrix* if every finite subset of `A` is contained in
a unital `F`-subalgebra isomorphic to `Matrix (Fin n) (Fin n) F` for some `n ≥ 1`. -/
@[expose]
def IsUnitalLocallyMatrix : Prop :=
  ∀ s : Finset A, ∃ n : ℕ,
    0 < n ∧ ∃ B : Subalgebra F A, Nonempty (B ≃ₐ[F] Matrix (Fin n) (Fin n) F) ∧ (s : Set A) ⊆ B

/-- Definitional characterization of `PaperLib.Algebra.IsUnitalLocallyMatrix`. -/
theorem isUnitalLocallyMatrix_def :
    IsUnitalLocallyMatrix F A ↔
      ∀ s : Finset A, ∃ n : ℕ,
        0 < n ∧ ∃ B : Subalgebra F A,
          Nonempty (B ≃ₐ[F] Matrix (Fin n) (Fin n) F) ∧ (s : Set A) ⊆ B :=
  Iff.rfl

/-- Characterization of `PaperLib.Algebra.IsUnitalLocallyMatrix` in terms of finite subsets. -/
@[grind =]
theorem isUnitalLocallyMatrix_iff :
    IsUnitalLocallyMatrix F A ↔
      ∀ s : Finset A, ∃ n : ℕ,
        0 < n ∧ ∃ B : Subalgebra F A,
          Nonempty (B ≃ₐ[F] Matrix (Fin n) (Fin n) F) ∧ (s : Set A) ⊆ B :=
  Iff.rfl

/-- The matrix-order spectrum `D(A)` of a unital `F`-algebra `A`: the set of positive integers
`n` for which `A` contains a unital `F`-subalgebra isomorphic to `Matrix (Fin n) (Fin n) F`. -/
@[expose]
def matrixOrderSet : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∃ B : Subalgebra F A, Nonempty (B ≃ₐ[F] Matrix (Fin n) (Fin n) F)}

/-- Definitional formula for `PaperLib.Algebra.matrixOrderSet`. -/
theorem matrixOrderSet_def :
    matrixOrderSet F A =
      {n : ℕ | 0 < n ∧ ∃ B : Subalgebra F A, Nonempty (B ≃ₐ[F] Matrix (Fin n) (Fin n) F)} :=
  rfl

/-- Membership characterization for `PaperLib.Algebra.matrixOrderSet`. -/
@[grind =]
theorem mem_matrixOrderSet_iff (n : ℕ) :
    n ∈ matrixOrderSet F A ↔
      0 < n ∧ ∃ B : Subalgebra F A, Nonempty (B ≃ₐ[F] Matrix (Fin n) (Fin n) F) :=
  Iff.rfl

end LocallyMatrixDefs

/-- Every element of `Algebra.matrixOrderSet F A` is strictly positive. -/
theorem pos_of_mem_matrixOrderSet {F A : Type*} [Field F] [Ring A] [Algebra F A] {n : ℕ}
    (hn : n ∈ matrixOrderSet F A) : 0 < n :=
  hn.1

/-- For any nontrivial unital `F`-algebra `A`, `1 ∈ Algebra.matrixOrderSet F A` via the bottom
subalgebra `⊥ ≃ₐ[F] Matrix (Fin 1) (Fin 1) F`. -/
theorem one_mem_matrixOrderSet_of_nontrivial (F A : Type*) [Field F] [Ring A] [Algebra F A]
    [Nontrivial A] : 1 ∈ matrixOrderSet F A :=
  ⟨Nat.one_pos, ⊥, ⟨(Algebra.botEquiv F A).trans (Matrix.finOneAlgEquiv F F)⟩⟩

/-- Every unital locally matrix algebra over a field is nontrivial. -/
theorem IsUnitalLocallyMatrix.nontrivial {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : IsUnitalLocallyMatrix F A) : Nontrivial A := by
  obtain ⟨n, hn, B, ⟨e⟩, -⟩ := hA ∅
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have hB : (1 : B) = 0 := Subtype.ext h10
  have hM : (1 : Matrix (Fin n) (Fin n) F) = 0 := by simpa using congrArg e hB
  have h00 := congrFun (congrFun hM ⟨0, hn⟩) ⟨0, hn⟩
  simp at h00

/-- For any unital locally matrix algebra `A`, `1 ∈ Algebra.matrixOrderSet F A`. -/
theorem IsUnitalLocallyMatrix.one_mem_matrixOrderSet {F A : Type*} [Field F] [Ring A]
    [Algebra F A] (hA : IsUnitalLocallyMatrix F A) : 1 ∈ matrixOrderSet F A :=
  have : Nontrivial A := hA.nontrivial
  one_mem_matrixOrderSet_of_nontrivial F A

/-- For any `n > 0` and field `F`, `(n : F) ≠ 0` if and only if `ringChar F = 0` or `n` is
coprime to `ringChar F`. Guarding `0 < n` avoids the Lean convention `Nat.Coprime 0 n ↔ n = 1`. -/
theorem natCast_ne_zero_iff_ringChar_zero_or_coprime (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    (n : F) ≠ 0 ↔ ringChar F = 0 ∨ Nat.Coprime (ringChar F) n := by
  have hchar := ringChar.charP F
  rw [ne_eq, ringChar.spec F n]
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hp
  · simp [hp.ne_zero, hp.coprime_iff_not_dvd]
  · simp [hp, hn.ne']

/-- Unguarded characteristic characterization of `(n : F) ≠ 0` for arbitrary `n : ℕ`. -/
theorem natCast_ne_zero_iff_pos_and_ringChar_zero_or_coprime (F : Type*) [Field F] (n : ℕ) :
    (n : F) ≠ 0 ↔ 0 < n ∧ (ringChar F = 0 ∨ Nat.Coprime (ringChar F) n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn, natCast_ne_zero_iff_ringChar_zero_or_coprime F hn]

/-- An injective `F`-algebra homomorphism `A →ₐ[F] A'` induces an inclusion of matrix-order
spectra `matrixOrderSet F A ⊆ matrixOrderSet F A'`. -/
theorem matrixOrderSet_mono_of_injective {F A A' : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring A'] [Algebra F A'] (f : A →ₐ[F] A') (hf : Function.Injective f) :
    matrixOrderSet F A ⊆ matrixOrderSet F A' := by
  rintro n ⟨hn, B, ⟨e⟩⟩
  exact ⟨hn, B.map f, ⟨(Subalgebra.equivMapOfInjective B f hf).symm.trans e⟩⟩

/-- Isomorphic `F`-algebras have identical matrix-order spectra. -/
theorem matrixOrderSet_congr {F A A' : Type*} [Field F] [Ring A] [Algebra F A] [Ring A']
    [Algebra F A'] (e : A ≃ₐ[F] A') : matrixOrderSet F A = matrixOrderSet F A' :=
  le_antisymm (matrixOrderSet_mono_of_injective e.toAlgHom e.injective)
    (matrixOrderSet_mono_of_injective e.symm.toAlgHom e.symm.injective)

/-- Transporting `Algebra.IsUnitalLocallyMatrix` along an `F`-algebra isomorphism. -/
theorem IsUnitalLocallyMatrix.algEquiv {F A A' : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring A'] [Algebra F A'] (e : A ≃ₐ[F] A') (hA : IsUnitalLocallyMatrix F A) :
    IsUnitalLocallyMatrix F A' := by
  classical
  intro s'
  obtain ⟨n, hn, B, ⟨Φ⟩, hs⟩ := hA (s'.image e.symm)
  refine ⟨n, hn, B.map e.toAlgHom, ⟨(e.subalgebraMap B).symm.trans Φ⟩, fun x' hx' ↦ ?_⟩
  have hx : e.symm x' ∈ B := hs (Finset.mem_coe.mpr (Finset.mem_image_of_mem e.symm hx'))
  exact ⟨e.symm x', hx, by simp⟩

/-- `Algebra.IsUnitalLocallyMatrix` is invariant under `F`-algebra isomorphism. -/
theorem IsUnitalLocallyMatrix.algEquiv_iff {F A A' : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring A'] [Algebra F A'] (e : A ≃ₐ[F] A') :
    IsUnitalLocallyMatrix F A ↔ IsUnitalLocallyMatrix F A' :=
  ⟨fun h ↦ h.algEquiv e, fun h ↦ h.algEquiv e.symm⟩

end Algebra

/-! ### 2. Matrix Trace Factorization, Peirce Multiplicity, and Embeddings -/

namespace Matrix

/-- Every cyclic `F`-linear functional `L` on `Matrix (Fin n) (Fin n) F` (`n > 0`) is a scalar
multiple of `Matrix.trace`: `L X = L (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1) * X.trace`. -/
theorem eq_smul_trace_of_cyclic {n : ℕ} {F : Type*} [CommSemiring F]
    (L : Matrix (Fin n) (Fin n) F →ₗ[F] F) (hcyc : ∀ X Y, L (X * Y) = L (Y * X))
    (hn : 0 < n) (X : Matrix (Fin n) (Fin n) F) :
    L X = L (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1) * X.trace := by
  let e0 : Fin n := ⟨0, hn⟩
  have hdiag : ∀ i : Fin n, L (Matrix.single i i 1) = L (Matrix.single e0 e0 1) := fun i ↦ by
    have h1 : Matrix.single i i (1 : F) = Matrix.single i e0 1 * Matrix.single e0 i 1 := by simp
    have h2 : Matrix.single e0 e0 (1 : F) = Matrix.single e0 i 1 * Matrix.single i e0 1 := by simp
    rw [h1, hcyc, ← h2]
  have hoff : ∀ i j : Fin n, i ≠ j → L (Matrix.single i j 1) = 0 := fun i j hij ↦ by
    have h1 : Matrix.single i j (1 : F) = Matrix.single i i 1 * Matrix.single i j 1 := by simp
    have h2 : Matrix.single i j (1 : F) * Matrix.single i i 1 = 0 := by simp [hij.symm]
    rw [h1, hcyc, h2, map_zero]
  have hsingle : ∀ i j : Fin n,
      Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : F) := fun i j ↦ by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp_rw [hsingle, map_sum, LinearMap.map_smul, smul_eq_mul]
  rw [Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hoff i j hji.symm, mul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), hdiag i, mul_comm]
  rfl

/-- Over a field `F`, the trace of an idempotent matrix `P * P = P` equals the `F`-dimension of
the range of its column-vector action `P.mulVecLin`. -/
theorem trace_of_isIdempotentElem {ι F : Type*} [Field F] [Fintype ι]
    {P : Matrix ι ι F} (hP : IsIdempotentElem P) :
    P.trace = (Module.finrank F (LinearMap.range P.mulVecLin) : F) := by
  classical
  have hlin : IsIdempotentElem P.mulVecLin := LinearMap.ext fun v ↦ by
    change P *ᵥ (P *ᵥ v) = P *ᵥ v
    rw [Matrix.mulVec_mulVec, hP.eq]
  rw [← Matrix.trace_toLin'_eq P, Matrix.toLin'_apply']
  exact (LinearMap.IsIdempotentElem.isProj_range (f := P.mulVecLin) hlin).trace

/-- For any unital `F`-algebra homomorphism `φ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m)
(Fin m) F`, `Fin m → F` decomposes as the internal direct sum of the ranges of the
matrix-unit idempotents `(φ (Matrix.single i i 1)).mulVecLin` over `i : Fin n`. -/
theorem isInternal_range_mulVecLin {n m : ℕ} {F : Type*} [Field F]
    (φ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F) :
    DirectSum.IsInternal fun i : Fin n ↦ LinearMap.range (φ (Matrix.single i i 1)).mulVecLin := by
  let e : Fin n → Module.End F (Fin m → F) := fun i ↦ (φ (Matrix.single i i 1)).mulVecLin
  have he : CompleteOrthogonalIdempotents e :=
    { idem := fun i ↦ LinearMap.ext fun v ↦ by
        change φ (Matrix.single i i 1) *ᵥ (φ (Matrix.single i i 1) *ᵥ v) =
          φ (Matrix.single i i 1) *ᵥ v
        rw [Matrix.mulVec_mulVec, ← map_mul, Matrix.single_mul_single_same, mul_one]
      ortho := fun i j hij ↦ LinearMap.ext fun v ↦ by
        change φ (Matrix.single i i 1) *ᵥ (φ (Matrix.single j j 1) *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec, ← map_mul,
          Matrix.single_mul_single_of_ne (1 : F) i i j hij 1, map_zero, Matrix.zero_mulVec]
      complete := by
        have hsum1 : (∑ i : Fin n, Matrix.single i i (1 : F)) = 1 := by
          ext a b
          by_cases hab : a = b <;>
            simp [hab, Matrix.sum_apply, Matrix.one_apply, Matrix.single_apply, ite_and]
        refine LinearMap.ext fun v ↦ ?_
        simp only [e, LinearMap.coe_sum, Finset.sum_apply, Matrix.mulVecLin_apply]
        rw [← Matrix.sum_mulVec, ← map_sum, hsum1, map_one, Matrix.one_mulVec]
        rfl }
  have hint := TauCeti.isInternal_smul_top (S := F) (M := Fin m → F) he
  have hsub : (fun i : Fin n ↦ e i • (⊤ : Submodule F (Fin m → F))) =
      fun i : Fin n ↦ LinearMap.range (φ (Matrix.single i i 1)).mulVecLin :=
    funext fun i ↦ by rw [Submodule.pointwise_smul_def, Submodule.map_top]; rfl
  rwa [hsub] at hint

/-- **Peirce multiplicity and trace scaling for unital matrix homomorphisms**: for any unital
`F`-algebra homomorphism `φ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F` with
`0 < n`, there exists `k : ℕ` (`0 < k` when `0 < m`) such that `m = n * k` in `ℕ` and
`(φ X).trace = (k : F) * X.trace` for every `X`. -/
theorem trace_algHom_eq_mul_trace {n m : ℕ} {F : Type*} [Field F] (hn : 0 < n)
    (φ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F) :
    ∃ k : ℕ, m = n * k ∧ (0 < m → 0 < k) ∧ ∀ X, (φ X).trace = (k : F) * X.trace := by
  let e0 : Fin n := ⟨0, hn⟩
  let e : Fin n → Module.End F (Fin m → F) := fun i ↦ (φ (Matrix.single i i 1)).mulVecLin
  let u : Fin n → Module.End F (Fin m → F) := fun i ↦ (φ (Matrix.single i e0 1)).mulVecLin
  let v : Fin n → Module.End F (Fin m → F) := fun i ↦ (φ (Matrix.single e0 i 1)).mulVecLin
  have hmul_lin : ∀ A B : Matrix (Fin n) (Fin n) F,
      (φ A).mulVecLin ∘ₗ (φ B).mulVecLin = (φ (A * B)).mulVecLin := fun A B ↦
    LinearMap.ext fun w ↦ by simp [Matrix.mulVec_mulVec]
  have hei_u : ∀ i, e i ∘ₗ u i = u i := fun i ↦ by
    rw [hmul_lin, Matrix.single_mul_single_same, mul_one]
  have he0_v : ∀ i, e e0 ∘ₗ v i = v i := fun i ↦ by
    rw [hmul_lin, Matrix.single_mul_single_same, mul_one]
  have hvu : ∀ i, v i ∘ₗ u i = e e0 := fun i ↦ by
    rw [hmul_lin, Matrix.single_mul_single_same, mul_one]
  have huv : ∀ i, u i ∘ₗ v i = e i := fun i ↦ by
    rw [hmul_lin, Matrix.single_mul_single_same, mul_one]
  have he_idem : ∀ i, e i ∘ₗ e i = e i := fun i ↦ by
    rw [hmul_lin, Matrix.single_mul_single_same, mul_one]
  let equivRange (i : Fin n) : LinearMap.range (e e0) ≃ₗ[F] LinearMap.range (e i) :=
    { toFun := fun x ↦ ⟨u i x.1, by rw [← hei_u i]; exact LinearMap.mem_range_self _ _⟩
      invFun := fun y ↦ ⟨v i y.1, by rw [← he0_v i]; exact LinearMap.mem_range_self _ _⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (u i) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (u i) c x.1)
      left_inv := by
        rintro ⟨x, ⟨w, rfl⟩⟩
        exact Subtype.ext <| by
          change v i (u i (e e0 w)) = e e0 w
          rw [← LinearMap.comp_apply, hvu i, ← LinearMap.comp_apply, he_idem e0]
      right_inv := by
        rintro ⟨y, ⟨w, rfl⟩⟩
        exact Subtype.ext <| by
          change u i (v i (e i w)) = e i w
          rw [← LinearMap.comp_apply, huv i, ← LinearMap.comp_apply, he_idem i] }
  let k : ℕ := Module.finrank F (LinearMap.range (e e0))
  have hm_eq : m = n * k := by
    have hfin := TauCeti.finrank_eq_sum_finrank_of_isInternal (isInternal_range_mulVecLin φ)
    rw [Module.finrank_fin_fun] at hfin
    rw [hfin]
    have hconst : ∀ i : Fin n, Module.finrank F (LinearMap.range (e i)) = k :=
      fun i ↦ (equivRange i).symm.finrank_eq
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  refine ⟨k, hm_eq, fun hm ↦ Nat.pos_of_mul_pos_left (hm_eq ▸ hm), fun X ↦ ?_⟩
  let L : Matrix (Fin n) (Fin n) F →ₗ[F] F :=
    (Matrix.traceLinearMap (Fin m) F F).comp φ.toLinearMap
  have hL_cyc : ∀ A B, L (A * B) = L (B * A) := fun A B ↦ by
    dsimp [L]
    rw [Matrix.traceLinearMap_apply, Matrix.traceLinearMap_apply, map_mul, map_mul]
    exact Matrix.trace_mul_comm (φ A) (φ B)
  have hP0 : IsIdempotentElem (φ (Matrix.single e0 e0 1)) := by
    rw [IsIdempotentElem, ← map_mul, Matrix.single_mul_single_same, mul_one]
  have hL0 : L (Matrix.single e0 e0 1) = (k : F) := by
    dsimp [L]
    exact trace_of_isIdempotentElem hP0
  rw [show (φ X).trace = L X from rfl, eq_smul_trace_of_cyclic L hL_cyc hn X, hL0]

/-- If there exists a unital `F`-algebra homomorphism
`Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F` with `0 < n`, then `n ∣ m` in `ℕ`. -/
theorem dvd_of_algHom {n m : ℕ} {F : Type*} [Field F] (hn : 0 < n)
    (φ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F) : n ∣ m := by
  obtain ⟨k, hmk, -, -⟩ := trace_algHom_eq_mul_trace hn φ
  exact ⟨k, hmk⟩

/-- Every unital `F`-algebra homomorphism `φ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m)
(Fin m) F` preserves the normalized trace whenever `(n : F) ≠ 0` and `(m : F) ≠ 0`. -/
theorem normalizedTrace_algHom {n m : ℕ} {F : Type*} [Field F]
    (hn : (n : F) ≠ 0) (hm : (m : F) ≠ 0)
    (φ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F)
    (X : Matrix (Fin n) (Fin n) F) :
    (m : F)⁻¹ * (φ X).trace = (n : F)⁻¹ * X.trace := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hn (by simp [h])
  obtain ⟨k, hmk, -, htr⟩ := trace_algHom_eq_mul_trace hn_pos φ
  have hmc : (m : F) = (n : F) * (k : F) := by rw [hmk, Nat.cast_mul]
  have hk : (k : F) ≠ 0 := fun h ↦ hm (by rw [hmc, h, mul_zero])
  rw [htr, hmc, mul_inv, mul_assoc, inv_mul_cancel_left₀ hk]

/-- Explicit unital `F`-algebra homomorphism `Matrix (Fin d) (Fin d) F →ₐ[F] Matrix (Fin m)
(Fin m) F` for `0 < d` and `d ∣ m`, given by block-diagonal replication `X ↦ X ⊗ₖ I_{m/d}`
(including the zero-ring case `m = 0` when `m / d = 0`). -/
@[expose]
def algHomOfDvd (F : Type*) [CommRing F] {d m : ℕ} (hd : 0 < d) (hdm : d ∣ m) :
    Matrix (Fin d) (Fin d) F →ₐ[F] Matrix (Fin m) (Fin m) F :=
  let _ : NeZero d := NeZero.of_pos hd
  (Matrix.reindexAlgEquiv F F (finCongr (Nat.mul_div_cancel' hdm))).toAlgHom.comp <|
    (Matrix.kroneckerFinAlgEquiv d (m / d) F).toAlgHom.comp
      Algebra.TensorProduct.includeLeft

/-- Definitional formula for `Matrix.algHomOfDvd`. -/
theorem algHomOfDvd_def (F : Type*) [CommRing F] {d m : ℕ} (hd : 0 < d) (hdm : d ∣ m) :
    algHomOfDvd F hd hdm =
      (Matrix.reindexAlgEquiv F F (finCongr (Nat.mul_div_cancel' hdm))).toAlgHom.comp
        ((Matrix.kroneckerFinAlgEquiv d (m / d) F).toAlgHom.comp
          Algebra.TensorProduct.includeLeft) :=
  rfl

/-- Evaluation of `Matrix.algHomOfDvd` as a reindexed Kronecker product with the identity. -/
@[simp, grind =]
theorem algHomOfDvd_apply (F : Type*) [CommRing F] {d m : ℕ} (hd : 0 < d) (hdm : d ∣ m)
    (X : Matrix (Fin d) (Fin d) F) :
    algHomOfDvd F hd hdm X =
      Matrix.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' hdm)))
        (finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' hdm)))
        (X ⊗ₖ (1 : Matrix (Fin (m / d)) (Fin (m / d)) F)) := by
  ext i j
  simp [algHomOfDvd]

/-- Trace formula for `Matrix.algHomOfDvd`: replicating `m / d` copies scales the trace by
`((m / d : ℕ) : F)`. -/
theorem trace_algHomOfDvd (F : Type*) [CommRing F] {d m : ℕ} (hd : 0 < d) (hdm : d ∣ m)
    (X : Matrix (Fin d) (Fin d) F) :
    (algHomOfDvd F hd hdm X).trace = ((m / d : ℕ) : F) * X.trace := by
  have htr : ∀ (e : Fin d × Fin (m / d) ≃ Fin m)
      (M : Matrix (Fin d × Fin (m / d)) (Fin d × Fin (m / d)) F),
      (Matrix.reindex e e M).trace = M.trace := fun e M ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [algHomOfDvd_apply, htr, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin,
    mul_comm]

/-- When `0 < m`, the block-replication homomorphism `Matrix.algHomOfDvd` is injective. -/
theorem algHomOfDvd_injective (F : Type*) [CommRing F] {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hdm : d ∣ m) : Function.Injective (algHomOfDvd F hd hdm) := by
  intro X Y hXY
  have hk : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdm) hd
  let k0 : Fin (m / d) := ⟨0, hk⟩
  let e := finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' hdm))
  ext i j
  have hij := congrFun (congrFun hXY (e (i, k0))) (e (j, k0))
  simpa [algHomOfDvd_apply, e] using hij

end Matrix

/-! ### 3. Common Upper-Bound Subalgebras and Unique Normalized Trace -/

namespace Algebra.IsUnitalLocallyMatrix

private lemma subalgebra_le_of_matrixUnits_subset {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {n : ℕ} {B C : Subalgebra F A} (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    (hsub : ∀ i j : Fin n, (e.symm (Matrix.single i j 1) : A) ∈ C) : B ≤ C := by
  intro x hx
  let y : B := ⟨x, hx⟩
  have hy : y = ∑ i : Fin n, ∑ j : Fin n, (e y i j) • e.symm (Matrix.single i j 1) := by
    have hlhs : e y = ∑ i : Fin n, ∑ j : Fin n, (e y i j) • Matrix.single i j (1 : F) := by
      refine Matrix.ext fun a b ↦ ?_
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    have hrhs : e (∑ i : Fin n, ∑ j : Fin n, (e y i j) • e.symm (Matrix.single i j 1)) =
        ∑ i : Fin n, ∑ j : Fin n, (e y i j) • Matrix.single i j (1 : F) := by
      simp only [map_sum, map_smul, e.apply_symm_apply]
    exact e.injective (hlhs.trans hrhs.symm)
  have hx_eq : x = ∑ i : Fin n, ∑ j : Fin n,
      (e y i j) • (e.symm (Matrix.single i j 1) : A) := by
    have hval := congrArg Subtype.val hy
    simpa [y] using hval
  rw [hx_eq]
  exact C.sum_mem fun i _ ↦ C.sum_mem fun j _ ↦ C.smul_mem (hsub i j) _

/-- Any two finite-dimensional matrix subalgebras `B₁ ≃ₐ[F] Matrix (Fin n₁) (Fin n₁) F` and
`B₂ ≃ₐ[F] Matrix (Fin n₂) (Fin n₂) F` inside a unital locally matrix algebra `A` are contained
in a common unital matrix subalgebra `C ≃ₐ[F] Matrix (Fin m) (Fin m) F` (`m > 0`). -/
theorem exists_algEquiv_sup {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : IsUnitalLocallyMatrix F A) {n₁ n₂ : ℕ} {B₁ B₂ : Subalgebra F A}
    (e₁ : B₁ ≃ₐ[F] Matrix (Fin n₁) (Fin n₁) F)
    (e₂ : B₂ ≃ₐ[F] Matrix (Fin n₂) (Fin n₂) F) :
    ∃ (m : ℕ) (C : Subalgebra F A),
      0 < m ∧ Nonempty (C ≃ₐ[F] Matrix (Fin m) (Fin m) F) ∧ B₁ ≤ C ∧ B₂ ≤ C := by
  classical
  let s₁ : Finset A :=
    (Finset.univ : Finset (Fin n₁ × Fin n₁)).image fun p ↦
      (e₁.symm (Matrix.single p.1 p.2 1) : A)
  let s₂ : Finset A :=
    (Finset.univ : Finset (Fin n₂ × Fin n₂)).image fun p ↦
      (e₂.symm (Matrix.single p.1 p.2 1) : A)
  obtain ⟨m, hm, C, ⟨eC⟩, hsC⟩ := hA (s₁ ∪ s₂)
  refine ⟨m, C, hm, ⟨eC⟩, ?_, ?_⟩
  · exact subalgebra_le_of_matrixUnits_subset e₁ fun i j ↦
      hsC (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
  · exact subalgebra_le_of_matrixUnits_subset e₂ fun i j ↦
      hsC (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))

private lemma normalizedTrace_wellDefined {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : IsUnitalLocallyMatrix F A) (hchar : ∀ n ∈ matrixOrderSet F A, (n : F) ≠ 0)
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {B₁ B₂ : Subalgebra F A}
    (e₁ : B₁ ≃ₐ[F] Matrix (Fin n₁) (Fin n₁) F)
    (e₂ : B₂ ≃ₐ[F] Matrix (Fin n₂) (Fin n₂) F)
    {a : A} (ha₁ : a ∈ B₁) (ha₂ : a ∈ B₂) :
    (n₁ : F)⁻¹ * (e₁ ⟨a, ha₁⟩).trace = (n₂ : F)⁻¹ * (e₂ ⟨a, ha₂⟩).trace := by
  obtain ⟨m, C, hm, ⟨eC⟩, h₁, h₂⟩ := hA.exists_algEquiv_sup e₁ e₂
  have hn₁F : (n₁ : F) ≠ 0 := hchar n₁ ⟨hn₁, B₁, ⟨e₁⟩⟩
  have hn₂F : (n₂ : F) ≠ 0 := hchar n₂ ⟨hn₂, B₂, ⟨e₂⟩⟩
  have hmF : (m : F) ≠ 0 := hchar m ⟨hm, C, ⟨eC⟩⟩
  let φ₁ : Matrix (Fin n₁) (Fin n₁) F →ₐ[F] Matrix (Fin m) (Fin m) F :=
    eC.toAlgHom.comp ((Subalgebra.inclusion h₁).comp e₁.symm.toAlgHom)
  let φ₂ : Matrix (Fin n₂) (Fin n₂) F →ₐ[F] Matrix (Fin m) (Fin m) F :=
    eC.toAlgHom.comp ((Subalgebra.inclusion h₂).comp e₂.symm.toAlgHom)
  have htr₁ := Matrix.normalizedTrace_algHom hn₁F hmF φ₁ (e₁ ⟨a, ha₁⟩)
  have htr₂ := Matrix.normalizedTrace_algHom hn₂F hmF φ₂ (e₂ ⟨a, ha₂⟩)
  have hφ₁ : φ₁ (e₁ ⟨a, ha₁⟩) = eC ⟨a, h₁ ha₁⟩ := by
    simp only [φ₁, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      AlgEquiv.symm_apply_apply]
    rfl
  have hφ₂ : φ₂ (e₂ ⟨a, ha₂⟩) = eC ⟨a, h₂ ha₂⟩ := by
    simp only [φ₂, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      AlgEquiv.symm_apply_apply]
    rfl
  rw [← htr₁, hφ₁, ← htr₂, hφ₂]

private noncomputable def normalizedTraceAux {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : IsUnitalLocallyMatrix F A) (a : A) : F := by
  classical
  let h := hA {a}
  let n := Classical.choose h
  let B := Classical.choose (Classical.choose_spec h).2
  let e := Classical.choice (Classical.choose_spec (Classical.choose_spec h).2).1
  have ha : a ∈ B :=
    (Classical.choose_spec (Classical.choose_spec h).2).2
      (Finset.mem_coe.mpr (Finset.mem_singleton_self a))
  exact (n : F)⁻¹ * (e ⟨a, ha⟩).trace

private lemma normalizedTraceAux_eq_of_algEquiv {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : IsUnitalLocallyMatrix F A) (hchar : ∀ n ∈ matrixOrderSet F A, (n : F) ≠ 0)
    {n : ℕ} (hn : 0 < n) {B : Subalgebra F A} (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    {a : A} (ha : a ∈ B) :
    normalizedTraceAux hA a = (n : F)⁻¹ * (e ⟨a, ha⟩).trace := by
  classical
  let h := hA {a}
  let n₀ := Classical.choose h
  have hn₀ : 0 < n₀ := (Classical.choose_spec h).1
  let B₀ := Classical.choose (Classical.choose_spec h).2
  let e₀ := Classical.choice (Classical.choose_spec (Classical.choose_spec h).2).1
  have ha₀ : a ∈ B₀ :=
    (Classical.choose_spec (Classical.choose_spec h).2).2
      (Finset.mem_coe.mpr (Finset.mem_singleton_self a))
  exact normalizedTrace_wellDefined hA hchar hn₀ hn e₀ e ha₀ ha

/-- The canonical normalized trace `A →ₗ[F] F` on a unital locally matrix algebra `A` over a
field `F` whose matrix orders `n ∈ matrixOrderSet F A` are invertible in `F`. -/
noncomputable def normalizedTrace {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : IsUnitalLocallyMatrix F A) (hchar : ∀ n ∈ matrixOrderSet F A, (n : F) ≠ 0) :
    A →ₗ[F] F where
  toFun := normalizedTraceAux hA
  map_add' a b := by
    classical
    obtain ⟨n, hn, B, ⟨e⟩, hab⟩ := hA {a, b}
    have ha : a ∈ B := hab (Finset.mem_coe.mpr (Finset.mem_insert_self a {b}))
    have hb : b ∈ B :=
      hab (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    rw [normalizedTraceAux_eq_of_algEquiv hA hchar hn e (B.add_mem ha hb),
      normalizedTraceAux_eq_of_algEquiv hA hchar hn e ha,
      normalizedTraceAux_eq_of_algEquiv hA hchar hn e hb]
    have hsum : (⟨a + b, B.add_mem ha hb⟩ : B) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [hsum, map_add, Matrix.trace_add, mul_add]
  map_smul' c a := by
    classical
    obtain ⟨n, hn, B, ⟨e⟩, ha_set⟩ := hA {a}
    have ha : a ∈ B := ha_set (Finset.mem_coe.mpr (Finset.mem_singleton_self a))
    rw [RingHom.id_apply, normalizedTraceAux_eq_of_algEquiv hA hchar hn e (B.smul_mem ha c),
      normalizedTraceAux_eq_of_algEquiv hA hchar hn e ha]
    have hsmul : (⟨c • a, B.smul_mem ha c⟩ : B) = c • ⟨a, ha⟩ := rfl
    rw [hsmul, map_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- Evaluation of `normalizedTrace` inside any unital matrix subalgebra `B ≃ₐ[F] M_n(F)`. -/
theorem normalizedTrace_eq_of_algEquiv {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : IsUnitalLocallyMatrix F A) (hchar : ∀ n ∈ matrixOrderSet F A, (n : F) ≠ 0)
    {n : ℕ} (hn : 0 < n) {B : Subalgebra F A} (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    {a : A} (ha : a ∈ B) :
    normalizedTrace hA hchar a = (n : F)⁻¹ * (e ⟨a, ha⟩).trace :=
  normalizedTraceAux_eq_of_algEquiv hA hchar hn e ha

/-- `normalizedTrace` restricts to the identity on scalar multiples `algebraMap F A c`. -/
@[simp, grind =]
theorem normalizedTrace_algebraMap {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : IsUnitalLocallyMatrix F A) (hchar : ∀ n ∈ matrixOrderSet F A, (n : F) ≠ 0) (c : F) :
    normalizedTrace hA hchar (algebraMap F A c) = c := by
  obtain ⟨n, hn, B, ⟨e⟩, -⟩ := hA ∅
  have hnF : (n : F) ≠ 0 := hchar n ⟨hn, B, ⟨e⟩⟩
  rw [normalizedTrace_eq_of_algEquiv hA hchar hn e (B.algebraMap_mem c)]
  have halg : (⟨algebraMap F A c, B.algebraMap_mem c⟩ : B) = algebraMap F B c := rfl
  rw [halg, e.commutes, Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def,
    Matrix.trace_diagonal, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  simp [inv_mul_cancel_left₀ hnF]

/-- `normalizedTrace` sends `1` to `1`. -/
@[simp, grind =]
theorem normalizedTrace_one {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : IsUnitalLocallyMatrix F A) (hchar : ∀ n ∈ matrixOrderSet F A, (n : F) ≠ 0) :
    normalizedTrace hA hchar 1 = 1 := by
  simpa using normalizedTrace_algebraMap hA hchar 1

/-- `normalizedTrace` is cyclic: `tr (a * b) = tr (b * a)`. -/
theorem normalizedTrace_mul_comm {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : IsUnitalLocallyMatrix F A) (hchar : ∀ n ∈ matrixOrderSet F A, (n : F) ≠ 0) (a b : A) :
    normalizedTrace hA hchar (a * b) = normalizedTrace hA hchar (b * a) := by
  classical
  obtain ⟨n, hn, B, ⟨e⟩, hab⟩ := hA {a, b}
  have ha : a ∈ B := hab (Finset.mem_coe.mpr (Finset.mem_insert_self a {b}))
  have hb : b ∈ B :=
    hab (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  rw [normalizedTrace_eq_of_algEquiv hA hchar hn e (B.mul_mem ha hb),
    normalizedTrace_eq_of_algEquiv hA hchar hn e (B.mul_mem hb ha)]
  have hmul1 : (⟨a * b, B.mul_mem ha hb⟩ : B) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  have hmul2 : (⟨b * a, B.mul_mem hb ha⟩ : B) = ⟨b, hb⟩ * ⟨a, ha⟩ := rfl
  rw [hmul1, hmul2, map_mul, map_mul, Matrix.trace_mul_comm]

/-- Any cyclic unital `F`-linear functional on `A` equals `normalizedTrace hA hchar`. -/
theorem eq_normalizedTrace {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : IsUnitalLocallyMatrix F A) (hchar : ∀ n ∈ matrixOrderSet F A, (n : F) ≠ 0)
    (tr : A →ₗ[F] F) (htr_cyc : ∀ a b, tr (a * b) = tr (b * a)) (htr_one : tr 1 = 1) :
    tr = normalizedTrace hA hchar := by
  classical
  ext a
  obtain ⟨n, hn, B, ⟨e⟩, ha_set⟩ := hA {a}
  have ha : a ∈ B := ha_set (Finset.mem_coe.mpr (Finset.mem_singleton_self a))
  have hnF : (n : F) ≠ 0 := hchar n ⟨hn, B, ⟨e⟩⟩
  let L : Matrix (Fin n) (Fin n) F →ₗ[F] F :=
    tr.comp (B.toSubmodule.subtype.comp e.symm.toLinearEquiv.toLinearMap)
  have hL_cyc : ∀ X Y, L (X * Y) = L (Y * X) := fun X Y ↦ by
    dsimp [L]
    rw [map_mul e.symm, map_mul B.val, map_mul e.symm, map_mul B.val, htr_cyc]
  let e0 : Fin n := ⟨0, hn⟩
  have hL1 : L 1 = 1 := by
    dsimp [L]
    rw [map_one e.symm, map_one B.val, htr_one]
  have hspec1 := Matrix.eq_smul_trace_of_cyclic L hL_cyc hn 1
  rw [hL1, Matrix.trace_one, Fintype.card_fin] at hspec1
  have hc : L (Matrix.single e0 e0 1) = (n : F)⁻¹ :=
    mul_right_cancel₀ hnF (by rw [← hspec1, inv_mul_cancel₀ hnF])
  have hspec_a := Matrix.eq_smul_trace_of_cyclic L hL_cyc hn (e ⟨a, ha⟩)
  have hLa : L (e ⟨a, ha⟩) = tr a := by
    dsimp [L]
    rw [e.symm_apply_apply]
    rfl
  rw [normalizedTrace_eq_of_algEquiv hA hchar hn e ha, ← hLa, hspec_a, hc]

/-- **Existence and uniqueness of the normalized trace**: under the characteristic guard
`∀ n ∈ matrixOrderSet F A, (n : F) ≠ 0`, there is a unique `F`-linear map `tr : A →ₗ[F] F`
satisfying `tr (a * b) = tr (b * a)` and `tr 1 = 1`. -/
theorem existsUnique_normalizedTrace {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : IsUnitalLocallyMatrix F A) (hchar : ∀ n ∈ matrixOrderSet F A, (n : F) ≠ 0) :
    ∃! tr : A →ₗ[F] F, (∀ a b, tr (a * b) = tr (b * a)) ∧ tr 1 = 1 :=
  ⟨normalizedTrace hA hchar,
    ⟨normalizedTrace_mul_comm hA hchar, normalizedTrace_one hA hchar⟩,
    fun tr ⟨hcyc, hone⟩ ↦ eq_normalizedTrace hA hchar tr hcyc hone⟩

end Algebra.IsUnitalLocallyMatrix

/-! ### 4. Matrix Algebras and Non-Vacuity / Characteristic Sharpness Witnesses -/

namespace Matrix

/-- Every finite-dimensional matrix algebra `Matrix (Fin n) (Fin n) F` (`n > 0`) over a field
`F` is unital locally matrix. -/
theorem isUnitalLocallyMatrix (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    Algebra.IsUnitalLocallyMatrix F (Matrix (Fin n) (Fin n) F) := fun _ ↦
  ⟨n, hn, ⊤, ⟨Subalgebra.topEquiv⟩, fun _ _ ↦ trivial⟩

/-- For any field `F` and `n > 0`, the matrix-order spectrum of `Matrix (Fin n) (Fin n) F` is
precisely the set of positive divisors of `n`. -/
theorem matrixOrderSet_eq_divisors (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    Algebra.matrixOrderSet F (Matrix (Fin n) (Fin n) F) = {d : ℕ | d ∣ n} := by
  ext d
  simp only [Algebra.mem_matrixOrderSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hd, B, ⟨e⟩⟩ ↦ dvd_of_algHom hd (B.val.comp e.symm.toAlgHom), fun hdn ↦ ?_⟩
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  let φ := algHomOfDvd F hd hdn
  exact ⟨hd, φ.range, ⟨(AlgEquiv.ofInjective φ (algHomOfDvd_injective F hd hn hdn)).symm⟩⟩

private lemma divisors_two_eq : {d : ℕ | d ∣ 2} = ({1, 2} : Set ℕ) := by
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hd ↦ (Nat.dvd_prime Nat.prime_two).mp hd, ?_⟩
  rintro (rfl | rfl) <;> norm_num

/-- Non-vacuity witness: `Matrix (Fin 2) (Fin 2) ℚ` is a unital locally matrix `ℚ`-algebra. -/
theorem finTwoRat_isUnitalLocallyMatrix :
    Algebra.IsUnitalLocallyMatrix ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  isUnitalLocallyMatrix ℚ (by decide : 0 < 2)

/-- Non-vacuity witness: `Algebra.matrixOrderSet ℚ (Matrix (Fin 2) (Fin 2) ℚ) = {1, 2}`. -/
theorem finTwoRat_matrixOrderSet :
    Algebra.matrixOrderSet ℚ (Matrix (Fin 2) (Fin 2) ℚ) = {1, 2} :=
  (matrixOrderSet_eq_divisors ℚ (by decide : 0 < 2)).trans divisors_two_eq

/-- Non-vacuity witness: `Matrix (Fin 2) (Fin 2) ℚ` admits a unique normalized cyclic
`ℚ`-linear functional, given explicitly by `X ↦ (1 / 2) * (X 0 0 + X 1 1)`. -/
theorem finTwoRat_existsUnique_normalizedTrace :
    ∃! tr : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ,
      (∀ X Y, tr (X * Y) = tr (Y * X)) ∧ tr 1 = 1 := by
  refine finTwoRat_isUnitalLocallyMatrix.existsUnique_normalizedTrace fun n hn ↦ ?_
  rw [finTwoRat_matrixOrderSet] at hn
  rcases hn with rfl | rfl <;> norm_num

/-- Explicit evaluation of `normalizedTrace` on `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem finTwoRat_normalizedTrace_apply
    (hchar : ∀ n ∈ Algebra.matrixOrderSet ℚ (Matrix (Fin 2) (Fin 2) ℚ), (n : ℚ) ≠ 0)
    (X : Matrix (Fin 2) (Fin 2) ℚ) :
    finTwoRat_isUnitalLocallyMatrix.normalizedTrace hchar X =
      (1 / 2 : ℚ) * (X 0 0 + X 1 1) := by
  have htr := finTwoRat_isUnitalLocallyMatrix.normalizedTrace_eq_of_algEquiv hchar
    (by decide : 0 < 2) (Subalgebra.topEquiv (R := ℚ) (A := Matrix (Fin 2) (Fin 2) ℚ))
    (a := X) trivial
  rw [htr, Matrix.trace_fin_two]
  norm_num

/-- Characteristic-`2` witness: `Matrix (Fin 2) (Fin 2) (ZMod 2)` is locally matrix with
matrix-order spectrum `{1, 2}`. -/
theorem finTwoZModTwo_isUnitalLocallyMatrix :
    Algebra.IsUnitalLocallyMatrix (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  isUnitalLocallyMatrix (ZMod 2) (by decide : 0 < 2)

/-- Characteristic-`2` witness:
`Algebra.matrixOrderSet (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) = {1, 2}`. -/
theorem finTwoZModTwo_matrixOrderSet :
    Algebra.matrixOrderSet (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) = {1, 2} :=
  (matrixOrderSet_eq_divisors (ZMod 2) (by decide : 0 < 2)).trans divisors_two_eq

/-- Characteristic-sharpness counterexample: over `ZMod 2`, `(2 : ZMod 2) = 0` for
`2 ∈ matrixOrderSet (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))`, and no cyclic linear
functional on `Matrix (Fin 2) (Fin 2) (ZMod 2)` sends `1` to `1`. -/
theorem finTwoZModTwo_not_exists_normalizedTrace :
    ¬ ∃ tr : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] ZMod 2,
      (∀ X Y, tr (X * Y) = tr (Y * X)) ∧ tr 1 = 1 := by
  rintro ⟨tr, hcyc, hone⟩
  have h1 := eq_smul_trace_of_cyclic tr hcyc (by decide : 0 < 2) 1
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace = 0 := by
    rw [Matrix.trace_one, Fintype.card_fin]
    decide
  rw [hone, htr1, mul_zero] at h1
  exact one_ne_zero h1

/-- Over `ZMod 2`, `0` and `Matrix.traceLinearMap (Fin 2) (ZMod 2) (ZMod 2)` are two distinct
cyclic linear functionals on `Matrix (Fin 2) (Fin 2) (ZMod 2)` (both vanishing on `1`). -/
theorem finTwoZModTwo_two_cyclic_linearMaps :
    ∃ tr₁ tr₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] ZMod 2,
      tr₁ ≠ tr₂ ∧ (∀ X Y, tr₁ (X * Y) = tr₁ (Y * X)) ∧ (∀ X Y, tr₂ (X * Y) = tr₂ (Y * X)) := by
  refine ⟨0, Matrix.traceLinearMap (Fin 2) (ZMod 2) (ZMod 2), fun h ↦ ?_,
    fun _ _ ↦ rfl, fun X Y ↦ Matrix.trace_mul_comm X Y⟩
  have h00 := DFunLike.congr_fun h (Matrix.single 0 0 1)
  simp at h00

/-- Over any infinite field `F` of characteristic `2`, scaling `Matrix.traceLinearMap` produces
infinitely many distinct cyclic `F`-linear functionals on `Matrix (Fin 2) (Fin 2) F` (all
vanishing on `1`). -/
theorem finTwo_charTwo_infinite_cyclic_linearMaps (F : Type*) [Field F] [Infinite F]
    (h2 : (2 : F) = 0) :
    Set.Infinite {tr : Matrix (Fin 2) (Fin 2) F →ₗ[F] F |
      (∀ X Y, tr (X * Y) = tr (Y * X)) ∧ tr 1 = 0} := by
  let f : F → (Matrix (Fin 2) (Fin 2) F →ₗ[F] F) :=
    fun c ↦ c • Matrix.traceLinearMap (Fin 2) F F
  have hf_inj : Function.Injective f := fun c₁ c₂ hc ↦ by
    have h00 := DFunLike.congr_fun hc (Matrix.single 0 0 1)
    simpa [f] using h00
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro tr ⟨c, rfl⟩
  refine ⟨fun X Y ↦ ?_, ?_⟩
  · simp [f, Matrix.trace_mul_comm X Y]
  · simp [f, Matrix.trace_one, h2]

end Matrix

end PaperLib
