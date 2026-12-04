module

public import PaperLib.Combinatorics.CubicalComplex.ChainComplex.Basic
public import PaperLib.InformationTheory.QuantumCode.CSS
public import PaperLib.InformationTheory.Coding.LocallyTestable
public import PaperLib.InformationTheory.Coding.ExpanderCode
public import Mathlib.Algebra.Field.ZMod

import PaperLib.Combinatorics.CubicalComplex.ChainComplex.Acyclicity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Cubical CSS Codes, Sparse Parity-Check Local Testability, and Soundness Amplification

This module bridges oriented cubical chain complexes, Calderbank--Shor--Steane (CSS) quantum
error-correcting codes, sparse parity-check local testability, code expansion, and randomized
local tester soundness amplification:

1. **Cubical boundary matrices and CSS codes (`InformationTheory`)**:
   * `InformationTheory.cubicalBoundaryMatrix`: matrix representation of the signed cubical
     boundary operator $\partial_k : C_{k+1}(K; R) \to C_k(K; R)$ over any associative unital
     ring $R$, with matrix-vector product correspondence `mulVec_cubicalBoundaryMatrix` and
     chain-complex identity `cubicalBoundaryMatrix_mul`.
   * `InformationTheory.cubicalCSSCode`: the binary CSS code
     $\mathrm{CSS}(\partial_k, \partial_{k+1}^T)$ attached to adjacent cubical degrees
     $(k, k+1, k+2)$ of any finite cubical complex $K$.
   * `InformationTheory.cubicalHomologyEquivLogicalZQuotient` and
     `InformationTheory.cubicalCSSCode_logicalQubits_eq_bettiNumber`: canonical $\mathbb{F}_2$
     linear equivalence between $H_{k+1}(K; \mathbb{F}_2)$ and the logical $Z$-quotient,
     identifying `(cubicalCSSCode K k).logicalQubits` with `K.bettiNumber (ZMod 2) (k + 1)`.
2. **Sparse parity-check local testability, code expansion, and amplification**:
   * `InformationTheory.rowCheckRule` and `InformationTheory.rowCheckTester`: sampling a uniformly
     random row of a parity-check matrix $H$ with row weights $\le q$ yields a $q$-query local
     tester whose rejection probability equals $|H w| / |m|$.
   * `InformationTheory.isLocallyTestableCode_of_rowWeight_le_of_syndrome_bound` and
     `InformationTheory.isLocallyTestableCSSCode_of_rowWeight_le_of_syndrome_bound`: global
     syndrome-to-distance lower bounds imply classical and CSS local testability.
   * `InformationTheory.syndrome_bound_of_isCodeExpanding_of_hammingDistInf_le` and
     `InformationTheory.syndrome_bound_of_isCodeExpanding_of_hammingNorm_le`: direct bridge from
     `Matrix.IsCodeExpanding` to local syndrome soundness on low-weight / low-distance errors.
   * `InformationTheory.LocalQueryRule.conj`, `InformationTheory.LocalTester.repeatAnd`,
     `InformationTheory.IsLocallyTestableCode.amplify`,
     `InformationTheory.IsLocallyTestableCode.amplify_min`, and
     `InformationTheory.IsLocallyTestableCSSCode.amplify`: $t$-fold independent conjunction of
     local testers giving exponential rejection amplification
     $1 - \exp(-t \cdot \mathbb{P}[\mathrm{reject}])$ and linear soundness amplification.
3. **Concrete examples and sharpness bounds**:
   * Acyclic solid square (`logicalQubits = 0`, `bettiNumber = 0`) vs. hollow square $S^1$
     (`logicalQubits = 1`, `bettiNumber = 1`, `0 < minDist`).
   * Binary $[3, 1, 3]$ repetition code via `triangleIncidence.biadjMatrix` (sparse-check LTC and
     strictly amplified soundness) and `fourQubitCSSCode` ($4$-query CSS LTC).
   * Sharpness examples for query-budget failure when row weight exceeds $q$, trivial
     soundness $\alpha = 0$, and non-expansion of `fourQubitCSSCode.checkZ`.

## Main declarations

* `InformationTheory.cubicalBoundaryMatrix`, `InformationTheory.cubicalBoundaryMatrix_def`,
  `InformationTheory.cubicalBoundaryMatrix_apply`,
  `InformationTheory.mulVec_cubicalBoundaryMatrix`,
  `InformationTheory.cubicalBoundaryMatrix_mul`, `InformationTheory.cubicalCSSCode`,
  `InformationTheory.cubicalCSSCode_logicalQubits_eq_bettiNumber`.
* `InformationTheory.rowCheckRule`, `InformationTheory.rowCheckTester`,
  `InformationTheory.isLocallyTestableCode_of_rowWeight_le_of_syndrome_bound`,
  `InformationTheory.isLocallyTestableCSSCode_of_rowWeight_le_of_syndrome_bound`,
  `InformationTheory.syndrome_bound_of_isCodeExpanding_of_hammingDistInf_le`,
  `InformationTheory.syndrome_bound_of_isCodeExpanding_of_hammingNorm_le`.
* `InformationTheory.LocalQueryRule.conj`, `InformationTheory.LocalTester.repeatAnd`,
  `InformationTheory.LocalTester.acceptProb_repeatAnd`,
  `InformationTheory.LocalTester.rejectProb_repeatAnd`,
  `InformationTheory.LocalTester.rejectProb_repeatAnd_ge_one_sub_exp`,
  `InformationTheory.IsLocallyTestableCode.amplify`,
  `InformationTheory.IsLocallyTestableCode.amplify_min`,
  `InformationTheory.IsLocallyTestableCSSCode.amplify`.
-/

public section

noncomputable section

open Finset Function Matrix Set
open scoped BigOperators ENNReal Matrix

namespace InformationTheory

/-! ### 1. Cubical Boundary Matrices and CSS Codes -/

section CubicalCSS

universe u v

/-- Matrix representation of the degree-`k` signed cubical boundary operator
`∂_k : C_{k + 1}(K; R) →ₗ[R] C_k(K; R)`, with `(f, c)` entry equal to the coefficient of the
`k`-cell `f` in `K.cubicalBoundaryCell R c`. -/
def cubicalBoundaryMatrix {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (R : Type v) [Ring R] (k : ℕ) :
    Matrix (K.DimCell k) (K.DimCell (k + 1)) R :=
  Matrix.of fun f c ↦ (K.cubicalBoundaryCell R c) f

/-- Definitional expansion of `InformationTheory.cubicalBoundaryMatrix`. -/
theorem cubicalBoundaryMatrix_def {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (R : Type v) [Ring R] (k : ℕ) :
    cubicalBoundaryMatrix K R k = Matrix.of fun f c ↦ (K.cubicalBoundaryCell R c) f := by
  rfl

/-- Entry evaluation of `InformationTheory.cubicalBoundaryMatrix`. -/
@[simp, grind =]
theorem cubicalBoundaryMatrix_apply {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (R : Type v) [Ring R] (k : ℕ)
    (f : K.DimCell k) (c : K.DimCell (k + 1)) :
    cubicalBoundaryMatrix K R k f c = (K.cubicalBoundaryCell R c) f := by
  rfl

private theorem cubicalBoundaryCell_apply_mul_comm {ι : Type u} [LinearOrder ι]
    {K : CubicalComplex ι} {R : Type v} [Ring R] {k : ℕ}
    (c : K.DimCell (k + 1)) (f : K.DimCell k) (r : R) :
    K.cubicalBoundaryCell R c f * r = r * K.cubicalBoundaryCell R c f := by
  classical
  rw [CubicalComplex.cubicalBoundaryCell_def, Finset.sum_apply', Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply,
    smul_mul_assoc, mul_smul_comm]
  congr 1
  simp only [sub_mul, mul_sub]
  congr 1 <;> split_ifs <;> simp

/-- Pointwise correspondence between `cubicalBoundaryMatrix K R k *ᵥ ⇑z` and `K.cubicalBoundary`. -/
theorem cubicalBoundaryMatrix_mulVec_apply {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (R : Type v) [Ring R] (k : ℕ)
    [Fintype (K.DimCell (k + 1))] (z : K.CubicalChain R (k + 1)) (f : K.DimCell k) :
    (cubicalBoundaryMatrix K R k *ᵥ ⇑z) f = K.cubicalBoundary R k z f := by
  rw [Matrix.mulVec, dotProduct, CubicalComplex.cubicalBoundary_def,
    Finsupp.linearCombination_apply]
  have hsum : (Finsupp.sum z fun c a ↦ a • K.cubicalBoundaryCell R c) =
      ∑ c : K.DimCell (k + 1), z c • K.cubicalBoundaryCell R c :=
    Finsupp.sum_fintype z _ (fun _ ↦ zero_smul R _)
  rw [hsum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [cubicalBoundaryMatrix_apply, Finsupp.smul_apply, smul_eq_mul]
  exact cubicalBoundaryCell_apply_mul_comm c f (z c)

/-- Vector correspondence between `cubicalBoundaryMatrix K R k *ᵥ ⇑z` and `K.cubicalBoundary`. -/
theorem mulVec_cubicalBoundaryMatrix {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (R : Type v) [Ring R] (k : ℕ)
    [Fintype (K.DimCell (k + 1))] (z : K.CubicalChain R (k + 1)) :
    cubicalBoundaryMatrix K R k *ᵥ ⇑z = ⇑(K.cubicalBoundary R k z) :=
  funext fun f ↦ cubicalBoundaryMatrix_mulVec_apply K R k z f

/-- Evaluation of `cubicalBoundaryMatrix K R k *ᵥ x` on coordinate functions via
`Finsupp.equivFunOnFinite.symm`. -/
theorem cubicalBoundaryMatrix_mulVec_equiv {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (R : Type v) [Ring R] (k : ℕ)
    [Fintype (K.DimCell (k + 1))] (x : K.DimCell (k + 1) → R) :
    cubicalBoundaryMatrix K R k *ᵥ x =
      ⇑(K.cubicalBoundary R k (Finsupp.equivFunOnFinite.symm x)) := by
  simpa using mulVec_cubicalBoundaryMatrix K R k (Finsupp.equivFunOnFinite.symm x)

/-- Matrix square-zero identity `∂_k * ∂_{k + 1} = 0` for `cubicalBoundaryMatrix` over any
associative unital ring `R`. -/
@[simp]
theorem cubicalBoundaryMatrix_mul {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (R : Type v) [Ring R] (k : ℕ)
    [Fintype (K.DimCell (k + 1))] :
    cubicalBoundaryMatrix K R k * cubicalBoundaryMatrix K R (k + 1) = 0 := by
  ext f d
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hrow : (∑ c : K.DimCell (k + 1),
      cubicalBoundaryMatrix K R k f c * cubicalBoundaryMatrix K R (k + 1) c d) =
      (cubicalBoundaryMatrix K R k *ᵥ ⇑(K.cubicalBoundaryCell R d)) f := by
    simp [Matrix.mulVec, dotProduct]
  rw [hrow, cubicalBoundaryMatrix_mulVec_apply]
  have hsingle : K.cubicalBoundaryCell R d =
      K.cubicalBoundary R (k + 1) (Finsupp.single d 1) := by
    rw [CubicalComplex.cubicalBoundary_single, one_smul]
  rw [hsingle, CubicalComplex.cubicalBoundary_cubicalBoundary_eq_zero, Finsupp.zero_apply]

/-- The binary CSS quantum code attached to degrees `k`, `k + 1`, and `k + 2` of a cubical
complex `K`: `checkX = cubicalBoundaryMatrix K (ZMod 2) k` and
`checkZ = (cubicalBoundaryMatrix K (ZMod 2) (k + 1))ᵀ`. -/
def cubicalCSSCode {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (k : ℕ)
    [Fintype (K.DimCell k)] [Fintype (K.DimCell (k + 1))] [Fintype (K.DimCell (k + 2))] :
    TauCeti.CSSCode (ZMod 2) (K.DimCell (k + 1)) (K.DimCell k) (K.DimCell (k + 2)) where
  checkX := cubicalBoundaryMatrix K (ZMod 2) k
  checkZ := (cubicalBoundaryMatrix K (ZMod 2) (k + 1))ᵀ
  comm := by
    rw [Matrix.transpose_transpose]
    exact cubicalBoundaryMatrix_mul K (ZMod 2) k

/-- Definitional expansion of `InformationTheory.cubicalCSSCode`. -/
theorem cubicalCSSCode_def {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (k : ℕ)
    [Fintype (K.DimCell k)] [Fintype (K.DimCell (k + 1))] [Fintype (K.DimCell (k + 2))] :
    cubicalCSSCode K k =
      { checkX := cubicalBoundaryMatrix K (ZMod 2) k
        checkZ := (cubicalBoundaryMatrix K (ZMod 2) (k + 1))ᵀ
        comm := by
          rw [Matrix.transpose_transpose]
          exact cubicalBoundaryMatrix_mul K (ZMod 2) k } := by
  rfl

/-- The X parity-check matrix of `cubicalCSSCode K k` is `cubicalBoundaryMatrix K (ZMod 2) k`. -/
@[simp, grind =]
theorem cubicalCSSCode_checkX {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (k : ℕ)
    [Fintype (K.DimCell k)] [Fintype (K.DimCell (k + 1))] [Fintype (K.DimCell (k + 2))] :
    (cubicalCSSCode K k).checkX = cubicalBoundaryMatrix K (ZMod 2) k := by
  rfl

/-- The Z parity-check matrix of `cubicalCSSCode K k` is
`(cubicalBoundaryMatrix K (ZMod 2) (k + 1))ᵀ`. -/
@[simp, grind =]
theorem cubicalCSSCode_checkZ {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (k : ℕ)
    [Fintype (K.DimCell k)] [Fintype (K.DimCell (k + 1))] [Fintype (K.DimCell (k + 2))] :
    (cubicalCSSCode K k).checkZ = (cubicalBoundaryMatrix K (ZMod 2) (k + 1))ᵀ := by
  rfl

/-- Membership characterization for `(cubicalCSSCode K k).codeZ`. -/
theorem mem_codeZ_cubicalCSSCode_iff {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (k : ℕ)
    [Fintype (K.DimCell k)] [Fintype (K.DimCell (k + 1))] [Fintype (K.DimCell (k + 2))]
    {z : K.DimCell (k + 1) → ZMod 2} :
    z ∈ (cubicalCSSCode K k).codeZ ↔
      K.cubicalBoundary (ZMod 2) k (Finsupp.equivFunOnFinite.symm z) = 0 := by
  rw [TauCeti.CSSCode.mem_codeZ_iff, cubicalCSSCode_checkX, cubicalBoundaryMatrix_mulVec_equiv]
  constructor
  · intro h
    exact DFunLike.coe_injective h
  · intro h
    simp [h]

/-- Membership characterization for `(cubicalCSSCode K k).stabZ`. -/
theorem mem_stabZ_cubicalCSSCode_iff {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (k : ℕ)
    [Fintype (K.DimCell k)] [Fintype (K.DimCell (k + 1))] [Fintype (K.DimCell (k + 2))]
    {z : K.DimCell (k + 1) → ZMod 2} :
    z ∈ (cubicalCSSCode K k).stabZ ↔
      ∃ w : K.CubicalChain (ZMod 2) (k + 2), ⇑(K.cubicalBoundary (ZMod 2) (k + 1) w) = z := by
  rw [TauCeti.CSSCode.mem_stabZ_iff, cubicalCSSCode_checkZ]
  simp_rw [Matrix.vecMul_transpose]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Finsupp.equivFunOnFinite.symm a, ?_⟩
    rw [← cubicalBoundaryMatrix_mulVec_equiv]
    exact ha
  · rintro ⟨w, hw⟩
    refine ⟨⇑w, ?_⟩
    rw [mulVec_cubicalBoundaryMatrix]
    exact hw

/-- Canonical `ZMod 2`-linear equivalence between the cubical homology `H_{k+1}(K; ZMod 2)` and the
logical `Z`-quotient of `cubicalCSSCode K k`. -/
def cubicalHomologyEquivLogicalZQuotient {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (k : ℕ)
    [Fintype (K.DimCell k)] [Fintype (K.DimCell (k + 1))] [Fintype (K.DimCell (k + 2))] :
    K.CubicalHomology (ZMod 2) (k + 1) ≃ₗ[ZMod 2]
      ((cubicalCSSCode K k).codeZ ⧸
        (cubicalCSSCode K k).stabZ.comap (cubicalCSSCode K k).codeZ.subtype) := by
  let e₁ : K.CubicalChain (ZMod 2) (k + 1) ≃ₗ[ZMod 2] (K.DimCell (k + 1) → ZMod 2) :=
    Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (K.DimCell (k + 1))
  have hker_eq : Submodule.map e₁.toLinearMap
      (LinearMap.ker (K.cubicalOutBoundary (ZMod 2) (k + 1))) = (cubicalCSSCode K k).codeZ := by
    ext x
    rw [Submodule.mem_map, mem_codeZ_cubicalCSSCode_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [LinearMap.mem_ker, CubicalComplex.cubicalOutBoundary_succ] at hz
      change (K.cubicalBoundary (ZMod 2) k)
        (Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite z)) = 0
      rw [Finsupp.equivFunOnFinite.symm_apply_apply]
      exact hz
    · intro hx
      refine ⟨e₁.symm x, ?_, e₁.apply_symm_apply x⟩
      rw [LinearMap.mem_ker, CubicalComplex.cubicalOutBoundary_succ]
      exact hx
  let eKer : ↥(LinearMap.ker (K.cubicalOutBoundary (ZMod 2) (k + 1))) ≃ₗ[ZMod 2]
      ↥(cubicalCSSCode K k).codeZ :=
    (e₁.submoduleMap (LinearMap.ker (K.cubicalOutBoundary (ZMod 2) (k + 1)))).trans
      (LinearEquiv.ofEq _ _ hker_eq)
  have hmap : Submodule.map eKer.toLinearMap
      ((LinearMap.range (K.cubicalBoundary (ZMod 2) (k + 1))).comap
        (LinearMap.ker (K.cubicalOutBoundary (ZMod 2) (k + 1))).subtype) =
      (cubicalCSSCode K k).stabZ.comap (cubicalCSSCode K k).codeZ.subtype := by
    ext ⟨x, hx⟩
    rw [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨z, hz⟩, hrange, hzx⟩
      rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hrange
      obtain ⟨w, rfl⟩ := hrange
      have hval : x = ⇑(K.cubicalBoundary (ZMod 2) (k + 1) w) :=
        (congrArg Subtype.val hzx).symm
      change x ∈ (cubicalCSSCode K k).stabZ
      rw [hval]
      exact (mem_stabZ_cubicalCSSCode_iff K k).mpr ⟨w, rfl⟩
    · intro hstab
      obtain ⟨w, hw⟩ := (mem_stabZ_cubicalCSSCode_iff K k).mp hstab
      have hmem_ker : K.cubicalBoundary (ZMod 2) (k + 1) w ∈
          LinearMap.ker (K.cubicalOutBoundary (ZMod 2) (k + 1)) := by
        rw [LinearMap.mem_ker]
        exact K.cubicalBoundary_cubicalBoundary_eq_zero (ZMod 2) k w
      refine ⟨⟨K.cubicalBoundary (ZMod 2) (k + 1) w, hmem_ker⟩, ?_, ?_⟩
      · rw [Submodule.mem_comap, Submodule.coe_subtype]
        exact LinearMap.mem_range_self _ w
      · exact Subtype.ext hw
  exact Submodule.Quotient.equiv _ _ eKer hmap

/-- The number of logical qubits of `cubicalCSSCode K k` equals the `(k + 1)`-st cubical Betti
number of `K` over `ZMod 2`. -/
theorem cubicalCSSCode_logicalQubits_eq_bettiNumber {ι : Type u} [LinearOrder ι]
    (K : CubicalComplex ι) (k : ℕ)
    [Fintype (K.DimCell k)] [Fintype (K.DimCell (k + 1))] [Fintype (K.DimCell (k + 2))] :
    (cubicalCSSCode K k).logicalQubits = K.bettiNumber (ZMod 2) (k + 1) := by
  rw [← TauCeti.CSSCode.finrank_logicalZ_quotient (cubicalCSSCode K k),
    CubicalComplex.bettiNumber_def]
  exact (cubicalHomologyEquivLogicalZQuotient K k).symm.finrank_eq

end CubicalCSS

/-! ### 2. Sparse Parity-Check Local Testability, Code Expansion, and Amplification -/

section SparseParityCheckLTC

/-- A `q`-query local rule checking row `r` of a binary matrix `H` by reading the nonzero
support coordinates of `H r` (padded with a default coordinate when `hammingNorm (H r) < q`)
and checking that the inner product with the word vanishes. -/
def rowCheckRule {m n : Type*} [Fintype n] [Nonempty n]
    (H : Matrix m n (ZMod 2)) (q : ℕ) (r : m) : LocalQueryRule (ZMod 2) n q where
  queries := fun t ↦
    let S := Finset.univ.filter fun j : n ↦ H r j ≠ 0
    if ht : t.1 < S.card then
      (S.equivFin.symm ⟨t.1, ht⟩).1
    else
      Classical.arbitrary n
  decideView := fun v ↦
    let S := Finset.univ.filter fun j : n ↦ H r j ≠ 0
    decide ((∑ t : Fin q,
      (if ht : t.1 < S.card then H r (S.equivFin.symm ⟨t.1, ht⟩).1 * v t else 0)) = 0)

/-- Definitional expansion of `InformationTheory.rowCheckRule`. -/
theorem rowCheckRule_def {m n : Type*} [Fintype n] [Nonempty n]
    (H : Matrix m n (ZMod 2)) (q : ℕ) (r : m) :
    rowCheckRule H q r =
      { queries := fun t ↦
          let S := Finset.univ.filter fun j : n ↦ H r j ≠ 0
          if ht : t.1 < S.card then (S.equivFin.symm ⟨t.1, ht⟩).1 else Classical.arbitrary n
        decideView := fun v ↦
          let S := Finset.univ.filter fun j : n ↦ H r j ≠ 0
          decide ((∑ t : Fin q,
            (if ht : t.1 < S.card then
              H r (S.equivFin.symm ⟨t.1, ht⟩).1 * v t
            else 0)) = 0) } := by
  rfl

/-- When `hammingNorm (H r) ≤ q`, `rowCheckRule H q r` accepts `w` iff `(H *ᵥ w) r = 0`. -/
theorem rowCheckRule_accepts {m n : Type*} [Fintype n] [Nonempty n]
    (H : Matrix m n (ZMod 2)) {q : ℕ} (r : m) (hr : hammingNorm (H r) ≤ q)
    (w : n → ZMod 2) :
    (rowCheckRule H q r).accepts w = decide ((H *ᵥ w) r = 0) := by
  classical
  let S : Finset n := Finset.univ.filter fun j : n ↦ H r j ≠ 0
  have hcard : S.card = hammingNorm (H r) := by
    simp [S, hammingNorm]
  have hle : S.card ≤ q := hcard ▸ hr
  have hsum : (∑ t : Fin q, if ht : t.1 < S.card then
      H r (S.equivFin.symm ⟨t.1, ht⟩).1 * w ((rowCheckRule H q r).queries t) else 0) =
      (H *ᵥ w) r := by
    have hfilter_eq : (∑ t : Fin q, if ht : t.1 < S.card then
        H r (S.equivFin.symm ⟨t.1, ht⟩).1 * w ((rowCheckRule H q r).queries t) else 0) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin q ↦ t.1 < S.card),
          if ht : t.1 < S.card then
            H r (S.equivFin.symm ⟨t.1, ht⟩).1 * w ((rowCheckRule H q r).queries t)
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> rfl
    have hbij : (∑ t ∈ Finset.univ.filter (fun t : Fin q ↦ t.1 < S.card),
        if ht : t.1 < S.card then
          H r (S.equivFin.symm ⟨t.1, ht⟩).1 * w ((rowCheckRule H q r).queries t)
        else 0) = ∑ j ∈ S, H r j * w j := by
      refine Finset.sum_bij
        (fun t ht ↦ (S.equivFin.symm ⟨t.1, (Finset.mem_filter.mp ht).2⟩).1)
        (fun t ht ↦ (S.equivFin.symm ⟨t.1, (Finset.mem_filter.mp ht).2⟩).2)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
        (fun j hj ↦ ?_)
        (fun t ht ↦ ?_)
      · have h1 : (⟨t₁.1, (Finset.mem_filter.mp ht₁).2⟩ : Fin S.card) =
            ⟨t₂.1, (Finset.mem_filter.mp ht₂).2⟩ :=
          (S.equivFin.symm).injective (Subtype.ext heq)
        exact Fin.ext (congrArg (Fin.val : Fin S.card → ℕ) h1)
      · refine ⟨⟨(S.equivFin ⟨j, hj⟩).1, Nat.lt_of_lt_of_le (S.equivFin ⟨j, hj⟩).isLt hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.equivFin ⟨j, hj⟩).isLt⟩, ?_⟩
        simp
      · have ht' : t.1 < S.card := (Finset.mem_filter.mp ht).2
        simp only [rowCheckRule, S]
        rw [dite_eq_left ht', dite_eq_left ht']
    rw [hfilter_eq, hbij]
    have hrest : ∑ j ∈ S, H r j * w j = ∑ j : n, H r j * w j := by
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
      have hj0 : H r j = 0 := by
        by_contra hne
        exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [hj0]
    rw [hrest, Matrix.mulVec, dotProduct]
  rw [LocalQueryRule.accepts_apply]
  change decide ((∑ t : Fin q, if ht : t.1 < S.card then
    H r (S.equivFin.symm ⟨t.1, ht⟩).1 * w ((rowCheckRule H q r).queries t) else 0) = 0) =
    decide ((H *ᵥ w) r = 0)
  rw [hsum]

/-- Uniformly sampling a row check `r : m` of `H` as a `q`-query randomized local tester. -/
def rowCheckTester {m n : Type*} [Fintype m] [Nonempty m] [Fintype n] [Nonempty n]
    (H : Matrix m n (ZMod 2)) (q : ℕ) : LocalTester (ZMod 2) n q where
  dist := (PMF.ofFintype (fun _ : m ↦ (Fintype.card m : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))).map (rowCheckRule H q)

/-- Definitional expansion of `InformationTheory.rowCheckTester`. -/
theorem rowCheckTester_def {m n : Type*} [Fintype m] [Nonempty m] [Fintype n] [Nonempty n]
    (H : Matrix m n (ZMod 2)) (q : ℕ) :
    rowCheckTester H q = ⟨(PMF.ofFintype (fun _ : m ↦ (Fintype.card m : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))).map (rowCheckRule H q)⟩ := by
  rfl

/-- Completeness of `rowCheckTester`: every codeword in `H.checkedBy` is accepted with probability
`1` when every row of `H` has Hamming weight at most `q`. -/
theorem rowCheckTester_acceptProb_eq_one_of_mem {m n : Type*}
    [Fintype m] [Nonempty m] [Fintype n] [Nonempty n]
    (H : Matrix m n (ZMod 2)) {q : ℕ} (hq : ∀ r : m, hammingNorm (H r) ≤ q)
    {w : n → ZMod 2} (hw : w ∈ H.checkedBy) :
    (rowCheckTester H q).acceptProb w = 1 := by
  rw [LocalTester.acceptProb_eq_one_iff]
  intro R hR
  rw [rowCheckTester_def, PMF.support_map] at hR
  obtain ⟨r, _, rfl⟩ := hR
  have hmul : H *ᵥ w = 0 := Matrix.mem_checkedBy_iff.mp hw
  rw [rowCheckRule_accepts H r (hq r) w, hmul, Pi.zero_apply]
  decide

/-- Rejection probability of `rowCheckTester` equals the normalized syndrome weight
`hammingNorm (H *ᵥ w) / Fintype.card m` when every row of `H` has weight at most `q`. -/
theorem rowCheckTester_rejectProb {m n : Type*}
    [Fintype m] [Nonempty m] [Fintype n] [Nonempty n]
    (H : Matrix m n (ZMod 2)) {q : ℕ} (hq : ∀ r : m, hammingNorm (H r) ≤ q)
    (w : n → ZMod 2) :
    (rowCheckTester H q).rejectProb w = (hammingNorm (H *ᵥ w) : ℝ) / (Fintype.card m : ℝ) := by
  classical
  let unif : PMF m := PMF.ofFintype (fun _ : m ↦ (Fintype.card m : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))
  rw [LocalTester.rejectProb_def]
  have hcomp : (rowCheckTester H q).dist.map (fun R ↦ R.accepts w) =
      unif.map (fun r ↦ decide ((H *ᵥ w) r = 0)) := by
    change (unif.map (rowCheckRule H q)).map (fun R ↦ R.accepts w) = _
    rw [PMF.map_comp]
    congr 1
    ext r
    exact rowCheckRule_accepts H r (hq r) w
  rw [hcomp, PMF.map_apply, tsum_fintype]
  have hsum : (∑ r : m, @ite ℝ≥0∞ (false = decide ((H *ᵥ w) r = 0))
        (Classical.propDecidable _) (unif r) 0) =
      (hammingNorm (H *ᵥ w) : ℝ≥0∞) * (Fintype.card m : ℝ≥0∞)⁻¹ := by
    have hcongr : (∑ r : m, @ite ℝ≥0∞ (false = decide ((H *ᵥ w) r = 0))
          (Classical.propDecidable _) (unif r) 0) =
        ∑ r ∈ Finset.univ.filter (fun r : m ↦ (H *ᵥ w) r ≠ 0), unif r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr0 : (H *ᵥ w) r = 0
      · simp [hr0]
      · simp [hr0]
    rw [hcongr]
    have hconst : ∀ r : m, unif r = (Fintype.card m : ℝ≥0∞)⁻¹ := fun r ↦
      PMF.ofFintype_apply _ r
    simp_rw [hconst]
    rw [Finset.sum_const, nsmul_eq_mul]
    simp [hammingNorm]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- **Sparse Parity-Check Local Testability**: if every row of `H : Matrix m n (ZMod 2)` has
Hamming weight at most `q` and every non-codeword `w ∉ H.checkedBy` satisfies
`α * Δ(w, H.checkedBy) ≤ hammingNorm (H *ᵥ w)`, then `H.checkedBy` is `q`-query locally testable
with soundness `α * |n| / |m|`. -/
theorem isLocallyTestableCode_of_rowWeight_le_of_syndrome_bound
    {m n : Type*} [Fintype m] [Nonempty m] [Fintype n] [Nonempty n]
    (H : Matrix m n (ZMod 2)) {q : ℕ} {α : ℝ}
    (hq : ∀ r : m, hammingNorm (H r) ≤ q)
    (hsyn : ∀ w : n → ZMod 2, w ∉ H.checkedBy →
      α * (TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) : ℝ) ≤
        (hammingNorm (H *ᵥ w) : ℝ)) :
    IsLocallyTestableCode (H.checkedBy : Set (n → ZMod 2)) q
      (α * (Fintype.card n : ℝ) / (Fintype.card m : ℝ)) := by
  rw [isLocallyTestableCode_iff]
  refine ⟨rowCheckTester H q, fun w hw ↦ rowCheckTester_acceptProb_eq_one_of_mem H hq hw,
    fun w hw ↦ ?_⟩
  rw [rowCheckTester_rejectProb H hq w]
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  have hlhs : (α * (Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
      (TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) : ℝ) / (Fintype.card n : ℝ) =
      α * (TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) : ℝ) /
        (Fintype.card m : ℝ) := by
    field_simp [hn]
  rw [hlhs]
  exact div_le_div_of_nonneg_right (hsyn w hw) hm

/-- **Sparse Parity-Check CSS Local Testability**: a binary CSS code `Q` whose X- and Z-checks
have row weights at most `q` and satisfy global syndrome-to-distance lower bounds is a `q`-query
locally testable quantum CSS code. -/
theorem isLocallyTestableCSSCode_of_rowWeight_le_of_syndrome_bound
    {n rX rZ : Type*} [Fintype n] [Nonempty n] [Fintype rX] [Nonempty rX]
    [Fintype rZ] [Nonempty rZ]
    (Q : TauCeti.CSSCode (ZMod 2) n rX rZ) {q : ℕ} {αX αZ ρ : ℝ}
    (hqX : ∀ r : rX, hammingNorm (Q.checkX r) ≤ q)
    (hqZ : ∀ r : rZ, hammingNorm (Q.checkZ r) ≤ q)
    (hsynX : ∀ w : n → ZMod 2, w ∉ Q.codeZ →
      αX * (TauCeti.hammingDistInf w (Q.codeZ : Set (n → ZMod 2)) : ℝ) ≤
        (hammingNorm (Q.checkX *ᵥ w) : ℝ))
    (hsynZ : ∀ w : n → ZMod 2, w ∉ Q.codeX →
      αZ * (TauCeti.hammingDistInf w (Q.codeX : Set (n → ZMod 2)) : ℝ) ≤
        (hammingNorm (Q.checkZ *ᵥ w) : ℝ))
    (hρX : ρ ≤ αX * (Fintype.card n : ℝ) / (Fintype.card rX : ℝ))
    (hρZ : ρ ≤ αZ * (Fintype.card n : ℝ) / (Fintype.card rZ : ℝ)) :
    IsLocallyTestableCSSCode Q q ρ := by
  rw [isLocallyTestableCSSCode_iff]
  refine ⟨?_, ?_⟩
  · exact (isLocallyTestableCode_of_rowWeight_le_of_syndrome_bound Q.checkZ hqZ hsynZ)
      |>.anti_soundness hρZ
  · exact (isLocallyTestableCode_of_rowWeight_le_of_syndrome_bound Q.checkX hqX hsynX)
      |>.anti_soundness hρX

/-- **Code Expansion to Local Syndrome Soundness (Low-Distance Form)**: if `H` is
`(δ, γ)`-code-expanding and `Δ(w, H.checkedBy) ≤ δ * |n|`, then
`γ * Δ(w, H.checkedBy) ≤ hammingNorm (H *ᵥ w)`. -/
theorem syndrome_bound_of_isCodeExpanding_of_hammingDistInf_le
    {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m n (ZMod 2)} {δ γ : ℝ} (h : H.IsCodeExpanding δ γ)
    {w : n → ZMod 2}
    (hw : (TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) : ℝ) ≤
      δ * (Fintype.card n : ℝ)) :
    γ * (TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) : ℝ) ≤
      (hammingNorm (H *ᵥ w) : ℝ) := by
  have hne : (H.checkedBy : Set (n → ZMod 2)).Nonempty := ⟨0, Submodule.zero_mem _⟩
  obtain ⟨c, hc, hc_dist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf w hne
  have hc_mul : H *ᵥ c = 0 := Matrix.mem_checkedBy_iff.mp hc
  have he_norm :
      hammingNorm (w - c) = TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) := by
    rw [← hc_dist, hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub]
  have he_syn : H *ᵥ (w - c) = H *ᵥ w := by
    rw [Matrix.mulVec_sub, hc_mul, sub_zero]
  have he_le : (hammingNorm (w - c) : ℝ) ≤ δ * (Fintype.card n : ℝ) := by
    rw [he_norm]
    exact hw
  have hbd := h.bound he_le
  rw [he_norm, he_syn] at hbd
  exact hbd

/-- **Code Expansion to Local Syndrome Soundness (Low-Weight Form)**: if `H` is
`(δ, γ)`-code-expanding and `hammingNorm w ≤ δ * |n|`, then
`γ * Δ(w, H.checkedBy) ≤ hammingNorm (H *ᵥ w)`. -/
theorem syndrome_bound_of_isCodeExpanding_of_hammingNorm_le
    {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m n (ZMod 2)} {δ γ : ℝ} (h : H.IsCodeExpanding δ γ)
    {w : n → ZMod 2} (hw : (hammingNorm w : ℝ) ≤ δ * (Fintype.card n : ℝ)) :
    γ * (TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) : ℝ) ≤
      (hammingNorm (H *ᵥ w) : ℝ) := by
  have hdist_le : (TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) : ℝ) ≤
      (hammingNorm w : ℝ) := by
    have hnat : TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) ≤ hammingNorm w := by
      calc TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2))
        _ ≤ hammingDist w 0 := TauCeti.hammingDistInf_le (Submodule.zero_mem _)
        _ = hammingNorm w := hammingDist_zero_right w
    exact_mod_cast hnat
  exact syndrome_bound_of_isCodeExpanding_of_hammingDistInf_le h (hdist_le.trans hw)

/-- If `H` is `(δ, γ)`-code-expanding and has row weight at most `q`, then `rowCheckTester H q`
rejects every word with `Δ(w, H.checkedBy) ≤ δ * |n|` with probability at least
`(γ * |n| / |m|) * Δ(w, H.checkedBy) / |n|`. -/
theorem rowCheckTester_rejectProb_ge_of_isCodeExpanding
    {m n : Type*} [Fintype m] [Nonempty m] [Fintype n] [Nonempty n]
    {H : Matrix m n (ZMod 2)} {q : ℕ} {δ γ : ℝ}
    (hq : ∀ r : m, hammingNorm (H r) ≤ q) (h : H.IsCodeExpanding δ γ)
    {w : n → ZMod 2}
    (hw : (TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) : ℝ) ≤
      δ * (Fintype.card n : ℝ)) :
    (γ * (Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
        (TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) : ℝ) /
          (Fintype.card n : ℝ) ≤
      (rowCheckTester H q).rejectProb w := by
  rw [rowCheckTester_rejectProb H hq w]
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  have hlhs : (γ * (Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
      (TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) : ℝ) / (Fintype.card n : ℝ) =
      γ * (TauCeti.hammingDistInf w (H.checkedBy : Set (n → ZMod 2)) : ℝ) /
        (Fintype.card m : ℝ) := by
    field_simp [hn]
  rw [hlhs]
  exact div_le_div_of_nonneg_right (syndrome_bound_of_isCodeExpanding_of_hammingDistInf_le h hw) hm

end SparseParityCheckLTC

/-! ### 3. Local Tester Soundness Amplification -/

section Amplification

universe u v

/-- Conjunction of `t` deterministic `q`-query rules into a single `(t * q)`-query rule that
accepts iff all `t` rules accept. -/
def LocalQueryRule.conj {α : Type u} {ι : Type v} {q t : ℕ}
    (Rs : Fin t → LocalQueryRule α ι q) : LocalQueryRule α ι (t * q) where
  queries := fun idx ↦
    let p := finProdFinEquiv.symm idx
    (Rs p.1).queries p.2
  decideView := fun v ↦
    decide (∀ i : Fin t, (Rs i).decideView (fun j : Fin q ↦ v (finProdFinEquiv (i, j))) = true)

/-- Definitional expansion of `LocalQueryRule.conj`. -/
theorem LocalQueryRule.conj_def {α : Type u} {ι : Type v} {q t : ℕ}
    (Rs : Fin t → LocalQueryRule α ι q) :
    LocalQueryRule.conj Rs =
      { queries := fun idx ↦
          let p := finProdFinEquiv.symm idx
          (Rs p.1).queries p.2
        decideView := fun v ↦
          decide (∀ i : Fin t,
            (Rs i).decideView (fun j : Fin q ↦ v (finProdFinEquiv (i, j))) = true) } := by
  rfl

/-- `LocalQueryRule.conj Rs` accepts `w` iff every component rule `Rs i` accepts `w`. -/
theorem LocalQueryRule.conj_accepts {α : Type u} {ι : Type v} {q t : ℕ}
    (Rs : Fin t → LocalQueryRule α ι q) (w : ι → α) :
    (LocalQueryRule.conj Rs).accepts w = decide (∀ i : Fin t, (Rs i).accepts w = true) := by
  simp only [LocalQueryRule.accepts_apply, LocalQueryRule.conj, Function.comp_apply]
  congr 1
  refine propext (forall_congr' fun i ↦ ?_)
  have hview : (fun j : Fin q ↦ w (let p := finProdFinEquiv.symm (finProdFinEquiv (i, j));
      (Rs p.1).queries p.2)) = fun j : Fin q ↦ w ((Rs i).queries j) := by
    ext j
    simp
  rw [hview]
  rfl

private theorem repeatPMF_map_forall_accepts {α : Type u} {ι : Type v} {q : ℕ}
    (p : PMF (LocalQueryRule α ι q)) (w : ι → α) :
    ∀ t : ℕ,
      ((Nat.rec (motive := fun n ↦ PMF (Fin n → LocalQueryRule α ι q))
        (PMF.pure Fin.elim0)
        (fun _ ih ↦ p.bind fun x ↦ ih.map fun xs ↦ Fin.cons x xs) t).map
        (fun Rs ↦ decide (∀ i : Fin t, (Rs i).accepts w = true))) true =
        ((p.map fun R ↦ R.accepts w) true) ^ t
  | 0 => by
    have hconst : (fun Rs : Fin 0 → LocalQueryRule α ι q ↦
        decide (∀ i : Fin 0, (Rs i).accepts w = true)) =
        Function.const (Fin 0 → LocalQueryRule α ι q) true := by
      ext Rs
      simp
    have hzero : Nat.rec (motive := fun n ↦ PMF (Fin n → LocalQueryRule α ι q))
        (PMF.pure Fin.elim0)
        (fun _ ih ↦ p.bind fun x ↦ ih.map fun xs ↦ Fin.cons x xs) 0 =
        PMF.pure Fin.elim0 := rfl
    rw [hzero, hconst, PMF.map_const, PMF.pure_apply]
    simp
  | t + 1 => by
    have ih := repeatPMF_map_forall_accepts p w t
    have hmap : (Nat.rec (motive := fun n ↦ PMF (Fin n → LocalQueryRule α ι q))
        (PMF.pure Fin.elim0)
        (fun _ ih' ↦ p.bind fun x ↦ ih'.map fun xs ↦ Fin.cons x xs) (t + 1)).map
        (fun Rs ↦ decide (∀ i : Fin (t + 1), (Rs i).accepts w = true)) =
        p.bind (fun R ↦ (Nat.rec (motive := fun n ↦ PMF (Fin n → LocalQueryRule α ι q))
          (PMF.pure Fin.elim0)
          (fun _ ih' ↦ p.bind fun x ↦ ih'.map fun xs ↦ Fin.cons x xs) t).map fun Rs ↦
          decide (∀ i : Fin (t + 1),
            ((Fin.cons R Rs : Fin (t + 1) → LocalQueryRule α ι q) i).accepts w = true)) := by
      change (p.bind fun R ↦ _).map _ = _
      rw [PMF.map_bind]
      congr 1
      ext R
      rw [PMF.map_comp]
      rfl
    rw [hmap, PMF.bind_apply, pow_succ']
    have hterm : ∀ R : LocalQueryRule α ι q,
        p R * ((Nat.rec (motive := fun n ↦ PMF (Fin n → LocalQueryRule α ι q))
          (PMF.pure Fin.elim0)
          (fun _ ih' ↦ p.bind fun x ↦ ih'.map fun xs ↦ Fin.cons x xs) t).map fun Rs ↦
          decide (∀ i : Fin (t + 1),
            ((Fin.cons R Rs : Fin (t + 1) → LocalQueryRule α ι q) i).accepts w = true)) true =
        (if R.accepts w = true then p R else 0) * ((p.map fun R' ↦ R'.accepts w) true) ^ t := by
      intro R
      by_cases hR : R.accepts w = true
      · have hcongr : (fun Rs : Fin t → LocalQueryRule α ι q ↦
            decide (∀ i : Fin (t + 1),
              ((Fin.cons R Rs : Fin (t + 1) → LocalQueryRule α ι q) i).accepts w = true)) =
            (fun Rs : Fin t → LocalQueryRule α ι q ↦
              decide (∀ i : Fin t, (Rs i).accepts w = true)) := by
          ext Rs
          congr 1
          refine propext ?_
          rw [Fin.forall_fin_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hR, h⟩⟩
        rw [hcongr, ih, ite_eq_left_iff.mpr fun h ↦ absurd hR h]
      · have hconst : (fun Rs : Fin t → LocalQueryRule α ι q ↦
            decide (∀ i : Fin (t + 1),
              ((Fin.cons R Rs : Fin (t + 1) → LocalQueryRule α ι q) i).accepts w = true)) =
            Function.const (Fin t → LocalQueryRule α ι q) false := by
          ext Rs
          dsimp only [Function.const_apply]
          rw [decide_eq_false_iff_not, Fin.forall_fin_succ, Fin.cons_zero]
          exact fun ⟨h0, _⟩ ↦ hR h0
        rw [hconst, PMF.map_const, ite_eq_right_iff.mpr fun h ↦ absurd h hR, zero_mul,
          PMF.pure_apply]
        simp
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right]
    congr 1
    rw [PMF.map_apply]
    refine tsum_congr fun R ↦ ?_
    simp only [eq_comm (a := true)]

/-- The `t`-fold independent conjunction tester `T.repeatAnd t` on `(t * q)` queries, which
draws `t` rules independently from `T.dist` and accepts iff all `t` rules accept. -/
def LocalTester.repeatAnd {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (t : ℕ) : LocalTester α ι (t * q) where
  dist :=
    (Nat.rec (motive := fun n ↦ PMF (Fin n → LocalQueryRule α ι q))
      (PMF.pure Fin.elim0)
      (fun _ ih ↦ T.dist.bind fun x ↦ ih.map fun xs ↦ Fin.cons x xs) t).map
      LocalQueryRule.conj

/-- Definitional expansion of `LocalTester.repeatAnd`. -/
theorem LocalTester.repeatAnd_def {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (t : ℕ) :
    T.repeatAnd t =
      ⟨(Nat.rec (motive := fun n ↦ PMF (Fin n → LocalQueryRule α ι q))
        (PMF.pure Fin.elim0)
        (fun _ ih ↦ T.dist.bind fun x ↦ ih.map fun xs ↦ Fin.cons x xs) t).map
        LocalQueryRule.conj⟩ := by
  rfl

/-- Acceptance probability of the `t`-fold conjunction tester `T.repeatAnd t` is
`(T.acceptProb w) ^ t`. -/
@[simp]
theorem LocalTester.acceptProb_repeatAnd {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (t : ℕ) (w : ι → α) :
    (T.repeatAnd t).acceptProb w = T.acceptProb w ^ t := by
  rw [LocalTester.acceptProb_def, LocalTester.repeatAnd_def, LocalTester.acceptProb_def]
  dsimp only
  have hcomp : (fun R ↦ R.accepts w) ∘ LocalQueryRule.conj =
      fun Rs : Fin t → LocalQueryRule α ι q ↦
        decide (∀ i : Fin t, (Rs i).accepts w = true) := by
    ext Rs
    exact LocalQueryRule.conj_accepts Rs w
  rw [PMF.map_comp, hcomp, repeatPMF_map_forall_accepts T.dist w t, ENNReal.toReal_pow]

/-- Rejection probability of `T.repeatAnd t` equals `1 - (1 - T.rejectProb w) ^ t`. -/
@[simp]
theorem LocalTester.rejectProb_repeatAnd {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (t : ℕ) (w : ι → α) :
    (T.repeatAnd t).rejectProb w = 1 - (1 - T.rejectProb w) ^ t := by
  rw [LocalTester.rejectProb_eq_one_sub_acceptProb, LocalTester.acceptProb_repeatAnd,
    LocalTester.rejectProb_eq_one_sub_acceptProb]
  ring_nf

/-- For `1 ≤ t`, `t`-fold conjunction does not decrease rejection probability. -/
theorem LocalTester.rejectProb_repeatAnd_ge_self {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) {t : ℕ} (ht : 1 ≤ t) (w : ι → α) :
    T.rejectProb w ≤ (T.repeatAnd t).rejectProb w := by
  rw [LocalTester.rejectProb_repeatAnd]
  have ha0 : 0 ≤ 1 - T.rejectProb w := by
    have := T.rejectProb_le_one w
    linarith
  have ha1 : 1 - T.rejectProb w ≤ 1 := by
    have := T.rejectProb_nonneg w
    linarith
  have hpow : (1 - T.rejectProb w) ^ t ≤ 1 - T.rejectProb w :=
    pow_le_of_le_one ha0 ha1 (Nat.ne_zero_of_lt ht)
  linarith

/-- Exponential amplification bound for `T.repeatAnd t`:
`1 - Real.exp (-((t : ℝ) * T.rejectProb w)) ≤ (T.repeatAnd t).rejectProb w`. -/
theorem LocalTester.rejectProb_repeatAnd_ge_one_sub_exp {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (t : ℕ) (w : ι → α) :
    1 - Real.exp (-((t : ℝ) * T.rejectProb w)) ≤ (T.repeatAnd t).rejectProb w := by
  rw [LocalTester.rejectProb_repeatAnd]
  have ha0 : 0 ≤ 1 - T.rejectProb w := by
    have := T.rejectProb_le_one w
    linarith
  have hexp : 1 - T.rejectProb w ≤ Real.exp (-T.rejectProb w) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-T.rejectProb w)
  have hpow : (1 - T.rejectProb w) ^ t ≤ Real.exp (-T.rejectProb w) ^ t :=
    pow_le_pow_left₀ ha0 hexp t
  have hmul : Real.exp (-T.rejectProb w) ^ t = Real.exp (-((t : ℝ) * T.rejectProb w)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  linarith

private theorem one_sub_pow_le_quadratic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ t : ℕ, (1 - u) ^ t ≤ 1 - (t : ℝ) * u + ((t : ℝ) * ((t : ℝ) - 1) / 2) * u ^ 2
  | 0 => by norm_num
  | t + 1 => by
    have ih := one_sub_pow_le_quadratic hu0 hu1 t
    have h1u : 0 ≤ 1 - u := by linarith
    have hmul : (1 - u) ^ (t + 1) ≤
        (1 - (t : ℝ) * u + ((t : ℝ) * ((t : ℝ) - 1) / 2) * u ^ 2) * (1 - u) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih h1u
    have hrem : 0 ≤ ((t : ℝ) * ((t : ℝ) - 1) / 2) * u ^ 3 := by
      rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht
      · simp
      · have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
          have : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
          linarith
        have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
        positivity
    have hexp :
        (1 - (t : ℝ) * u + ((t : ℝ) * ((t : ℝ) - 1) / 2) * u ^ 2) * (1 - u) =
        1 - ((t + 1 : ℕ) : ℝ) * u +
          (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) - 1) / 2) * u ^ 2 -
          ((t : ℝ) * ((t : ℝ) - 1) / 2) * u ^ 3 := by
      push_cast
      ring
    linarith

private theorem one_sub_one_sub_pow_ge_half_mul {t : ℕ} {u : ℝ}
    (ht : 1 ≤ t) (hu0 : 0 ≤ u) (htu : (t : ℝ) * u ≤ 1) :
    (t : ℝ) * u / 2 ≤ 1 - (1 - u) ^ t := by
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
  have hu1 : u ≤ 1 := by nlinarith
  have hq := one_sub_pow_le_quadratic hu0 hu1 t
  have htu_nonneg : 0 ≤ (t : ℝ) * u / 2 := by positivity
  have ht1u : ((t : ℝ) - 1) * u ≤ 1 := by
    have : ((t : ℝ) - 1) * u = (t : ℝ) * u - u := by ring
    linarith
  have hquad_le : ((t : ℝ) * ((t : ℝ) - 1) / 2) * u ^ 2 ≤ (t : ℝ) * u / 2 := by
    have heq :
        ((t : ℝ) * ((t : ℝ) - 1) / 2) * u ^ 2 = ((t : ℝ) * u / 2) * (((t : ℝ) - 1) * u) := by
      ring
    rw [heq]
    nlinarith
  linarith

/-- **Local Tester Soundness Amplification (Linear Regime)**: if `C` is `q`-query locally testable
with soundness `ρ ≥ 0` and `1 ≤ t` with `t * ρ ≤ 1`, then repeating `t` times yields a
`(t * q)`-query locally testable code with soundness `t * ρ / 2`. -/
theorem IsLocallyTestableCode.amplify {α : Type u} {ι : Type v} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {q t : ℕ} {ρ : ℝ}
    (h : IsLocallyTestableCode C q ρ) (ht : 1 ≤ t) (hρ0 : 0 ≤ ρ) (htρ : (t : ℝ) * ρ ≤ 1) :
    IsLocallyTestableCode C (t * q) ((t : ℝ) * ρ / 2) := by
  obtain ⟨T, hcomp, hsound⟩ := (isLocallyTestableCode_iff C q ρ).mp h
  rw [isLocallyTestableCode_iff]
  refine ⟨T.repeatAnd t, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [LocalTester.acceptProb_repeatAnd, hcomp w hw, one_pow]
  · rw [LocalTester.rejectProb_repeatAnd]
    let u : ℝ := ρ * (TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have hdist_le : (TauCeti.hammingDistInf w C : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast TauCeti.hammingDistInf_le_card w C
    have hfrac_le : (TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ) ≤ 1 := by
      rcases eq_or_lt_of_le (Nat.zero_le (Fintype.card ι)) with hc | hc
      · simp [← hc]
      · exact (div_le_one (Nat.cast_pos.mpr hc)).mpr hdist_le
    have hu_le_rho : u ≤ ρ := by
      have : u = ρ * ((TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ)) :=
        mul_div_assoc _ _ _
      rw [this]
      exact mul_le_of_le_one_right hρ0 hfrac_le
    have htu : (t : ℝ) * u ≤ 1 := by
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      exact (mul_le_mul_of_nonneg_left hu_le_rho ht0).trans htρ
    have hhalf : (t : ℝ) * u / 2 ≤ 1 - (1 - u) ^ t :=
      one_sub_one_sub_pow_ge_half_mul ht hu0 htu
    have hu_le_rej : u ≤ T.rejectProb w := hsound w hw
    have h1_nonneg : 0 ≤ 1 - T.rejectProb w := by
      have := T.rejectProb_le_one w
      linarith
    have hpow : (1 - T.rejectProb w) ^ t ≤ (1 - u) ^ t :=
      pow_le_pow_left₀ h1_nonneg (by linarith) t
    have htarget : ((t : ℝ) * ρ / 2) * (TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ) =
        (t : ℝ) * u / 2 := by
      dsimp only [u]
      ring
    rw [htarget]
    linarith

/-- **General Local Tester Soundness Amplification**: for any `1 ≤ t` and `0 ≤ ρ`, repeating a
`q`-query tester `t` times yields soundness at least `min (t * ρ / 2) (1 / 2)`. -/
theorem IsLocallyTestableCode.amplify_min {α : Type u} {ι : Type v} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {q t : ℕ} {ρ : ℝ}
    (h : IsLocallyTestableCode C q ρ) (ht : 1 ≤ t) (hρ0 : 0 ≤ ρ) :
    IsLocallyTestableCode C (t * q) (min ((t : ℝ) * ρ / 2) (1 / 2)) := by
  by_cases htρ : (t : ℝ) * ρ ≤ 1
  · have hmin : min ((t : ℝ) * ρ / 2) (1 / 2) = (t : ℝ) * ρ / 2 := min_eq_left (by linarith)
    rw [hmin]
    exact h.amplify ht hρ0 htρ
  · push Not at htρ
    have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have hinv_le : (1 : ℝ) / t ≤ ρ := by
      rw [div_le_iff₀ htpos]
      linarith
    have hanti := h.anti_soundness hinv_le
    have hamp := hanti.amplify ht (by positivity) (by field_simp [htpos.ne']; linarith)
    have hhalf : (t : ℝ) * ((1 : ℝ) / t) / 2 = 1 / 2 := by
      field_simp [htpos.ne']
    rw [hhalf] at hamp
    exact hamp.anti_soundness (min_le_right _ _)

/-- Soundness amplification for `IsLocallyTestableCSSCode` in the linear regime `t * ρ ≤ 1`. -/
theorem IsLocallyTestableCSSCode.amplify
    {F : Type u} {ι : Type v} {ρX ρZ : Type*}
    [Field F] [DecidableEq F] [Fintype ι] [Fintype ρX] [Fintype ρZ]
    {Q : TauCeti.CSSCode F ι ρX ρZ} {q t : ℕ} {ρ : ℝ}
    (h : IsLocallyTestableCSSCode Q q ρ) (ht : 1 ≤ t) (hρ0 : 0 ≤ ρ) (htρ : (t : ℝ) * ρ ≤ 1) :
    IsLocallyTestableCSSCode Q (t * q) ((t : ℝ) * ρ / 2) := by
  rw [isLocallyTestableCSSCode_iff] at h ⊢
  exact ⟨h.1.amplify ht hρ0 htρ, h.2.amplify ht hρ0 htρ⟩

/-- General soundness amplification for `IsLocallyTestableCSSCode`. -/
theorem IsLocallyTestableCSSCode.amplify_min
    {F : Type u} {ι : Type v} {ρX ρZ : Type*}
    [Field F] [DecidableEq F] [Fintype ι] [Fintype ρX] [Fintype ρZ]
    {Q : TauCeti.CSSCode F ι ρX ρZ} {q t : ℕ} {ρ : ℝ}
    (h : IsLocallyTestableCSSCode Q q ρ) (ht : 1 ≤ t) (hρ0 : 0 ≤ ρ) :
    IsLocallyTestableCSSCode Q (t * q) (min ((t : ℝ) * ρ / 2) (1 / 2)) := by
  rw [isLocallyTestableCSSCode_iff] at h ⊢
  exact ⟨h.1.amplify_min ht hρ0, h.2.amplify_min ht hρ0⟩

end Amplification

/-! ### 4. Concrete Examples and Sharpness Bounds -/

section Witnesses

private theorem cubicalComplex_solid_square_bettiOne_eq_zero :
    (CubicalComplex.cube (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).bettiNumber
      (ZMod 2) 1 = 0 := by
  have hsub : Subsingleton
      ((CubicalComplex.cube (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤)).CubicalHomology (ZMod 2) 1) :=
    CubicalComplex.subsingleton_cubicalHomology_cube_succ
      (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤) (ZMod 2) 0
  rw [CubicalComplex.bettiNumber_def, Module.finrank_zero_of_subsingleton]

/-- The solid square `CubicalComplex.cube (⊤ : Subcube (Fin 2))` encodes `0` logical qubits at
`k = 0` for any `Fintype` instances on its cells. -/
theorem cubicalCSSCode_cube_fin_two_logicalQubits
    (h0 : Fintype ((CubicalComplex.cube (⊤ : Subcube (Fin 2))
      (Subcube.isFiniteDim_of_finite ⊤)).DimCell 0))
    (h1 : Fintype ((CubicalComplex.cube (⊤ : Subcube (Fin 2))
      (Subcube.isFiniteDim_of_finite ⊤)).DimCell 1))
    (h2 : Fintype ((CubicalComplex.cube (⊤ : Subcube (Fin 2))
      (Subcube.isFiniteDim_of_finite ⊤)).DimCell 2)) :
    (@cubicalCSSCode _ _ (CubicalComplex.cube (⊤ : Subcube (Fin 2))
      (Subcube.isFiniteDim_of_finite ⊤)) 0 h0 h1 h2).logicalQubits = 0 := by
  rw [@cubicalCSSCode_logicalQubits_eq_bettiNumber _ _ (CubicalComplex.cube (⊤ : Subcube (Fin 2))
    (Subcube.isFiniteDim_of_finite ⊤)) 0 h0 h1 h2]
  exact cubicalComplex_solid_square_bettiOne_eq_zero

/-- Existence of `Fintype` instances on `DimCell` of the solid square yielding
`logicalQubits = 0`. -/
theorem exists_cubicalCSSCode_cube_fin_two_logicalQubits_eq_zero :
    ∃ (h0 : Fintype ((CubicalComplex.cube (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤)).DimCell 0))
      (h1 : Fintype ((CubicalComplex.cube (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤)).DimCell 1))
      (h2 : Fintype ((CubicalComplex.cube (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤)).DimCell 2)),
      (@cubicalCSSCode _ _ (CubicalComplex.cube (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤)) 0 h0 h1 h2).logicalQubits = 0 := by
  have hfin := CubicalComplex.finite_cells_cube (⊤ : Subcube (Fin 2))
    (Subcube.isFiniteDim_of_finite ⊤)
  exact ⟨@Fintype.ofFinite _ (CubicalComplex.finite_dimCell_of_finite_cells hfin 0),
    @Fintype.ofFinite _ (CubicalComplex.finite_dimCell_of_finite_cells hfin 1),
    @Fintype.ofFinite _ (CubicalComplex.finite_dimCell_of_finite_cells hfin 2),
    cubicalCSSCode_cube_fin_two_logicalQubits _ _ _⟩

/-- On the hollow square $S^1$, the first cubical Betti number over `ZMod 2` equals `1`. -/
theorem bettiNumber_cubeBoundary_fin_two_one :
    (CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2))
      (Subcube.isFiniteDim_of_finite ⊤)).bettiNumber (ZMod 2) 1 = 1 := by
  let hc : (⊤ : Subcube (Fin 2)).IsFiniteDim := Subcube.isFiniteDim_of_finite ⊤
  let K₁ := CubicalComplex.cube (⊤ : Subcube (Fin 2)) hc
  let K₂ := CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2)) hc
  have hle : K₂ ≤ K₁ := CubicalComplex.cubeBoundary_le_cube ⊤ hc
  have hdim_top : (⊤ : Subcube (Fin 2)).dim = 2 := by simp [Subcube.dim_top]
  have hfin₁ := CubicalComplex.finite_cells_cube (⊤ : Subcube (Fin 2)) hc
  have hfin₂ := CubicalComplex.finite_cells_cubeBoundary (⊤ : Subcube (Fin 2)) hc
  let _ : Finite (K₁.DimCell 0) := CubicalComplex.finite_dimCell_of_finite_cells hfin₁ 0
  let _ : Finite (K₁.DimCell 1) := CubicalComplex.finite_dimCell_of_finite_cells hfin₁ 1
  let _ : Finite (K₂.DimCell 1) := CubicalComplex.finite_dimCell_of_finite_cells hfin₂ 1
  let _ : Fintype (K₁.DimCell 0) := Fintype.ofFinite _
  let _ : Fintype (K₁.DimCell 1) := Fintype.ofFinite _
  let _ : Fintype (K₂.DimCell 1) := Fintype.ofFinite _
  have hincl_surj₁ : Function.Surjective (CubicalComplex.chainInclusion (ZMod 2) hle 1) := by
    have hcell_surj : Function.Surjective (CubicalComplex.dimCellInclusion hle (n := 1)) := by
      intro c
      have hlt : c.subcube < ⊤ :=
        lt_of_le_of_ne (CubicalComplex.mem_cube_iff.mp c.mem) fun heq ↦ by
          have hdim := c.dim_eq
          rw [heq, hdim_top] at hdim
          omega
      exact ⟨⟨c.subcube, CubicalComplex.mem_cubeBoundary_iff.mpr hlt, c.dim_eq⟩,
        CubicalComplex.DimCell.ext rfl⟩
    intro z
    rw [CubicalComplex.chainInclusion_def]
    exact Finsupp.mapDomain_surjective hcell_surj z
  have hincl_inj₀ : Function.Injective (CubicalComplex.chainInclusion (ZMod 2) hle 0) := by
    rw [CubicalComplex.chainInclusion_def]
    exact Finsupp.mapDomain_injective fun _ _ h ↦
      CubicalComplex.DimCell.ext (congrArg (fun d : K₁.DimCell 0 ↦ d.subcube) h)
  have hcomm := CubicalComplex.cubicalBoundary_comp_chainInclusion (ZMod 2) hle 0
  have hrange_eq :
      (LinearMap.range (K₂.cubicalBoundary (ZMod 2) 0)).map
        (CubicalComplex.chainInclusion (ZMod 2) hle 0) =
      LinearMap.range (K₁.cubicalBoundary (ZMod 2) 0) := by
    rw [← LinearMap.range_comp, ← hcomm, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hincl_surj₁, Submodule.map_top]
  have hfinrank_im₂ :
      Module.finrank (ZMod 2) (LinearMap.range (K₂.cubicalBoundary (ZMod 2) 0)) =
      Module.finrank (ZMod 2) (LinearMap.range (K₁.cubicalBoundary (ZMod 2) 0)) := by
    rw [← hrange_eq]
    exact (Submodule.equivMapOfInjective _ hincl_inj₀ _).finrank_eq
  have hrange_aug : LinearMap.range (K₁.cubicalBoundary (ZMod 2) 0) =
      LinearMap.ker (K₁.augmentation (ZMod 2)) :=
    CubicalComplex.range_cubicalBoundary_zero_cube_eq_ker_augmentation (⊤ : Subcube (Fin 2)) hc
      (ZMod 2)
  have haug_surj : Function.Surjective (K₁.augmentation (ZMod 2)) := by
    intro r
    let v₀ : K₁.DimCell 0 := ⟨Subcube.vertex (fun _ ↦ false),
      CubicalComplex.mem_cube_iff.mpr (Subcube.vertex_le_iff.mpr (by simp [Subcube.verts_top])),
      Subcube.dim_vertex _⟩
    exact ⟨Finsupp.single v₀ r, CubicalComplex.augmentation_single (ZMod 2) v₀ r⟩
  have haug_rk := LinearMap.finrank_range_add_finrank_ker (K₁.augmentation (ZMod 2))
  rw [LinearMap.range_eq_top.mpr haug_surj, finrank_top, Module.finrank_self,
    K₁.finrank_cubicalChain hfin₁ (ZMod 2) 0, CubicalComplex.faceCount_cube, hdim_top] at haug_rk
  have hfinrank_im₂_val :
      Module.finrank (ZMod 2) (LinearMap.range (K₂.cubicalBoundary (ZMod 2) 0)) = 3 := by
    rw [hfinrank_im₂, hrange_aug]
    norm_num at haug_rk
    omega
  have hker₂_rk := LinearMap.finrank_range_add_finrank_ker (K₂.cubicalBoundary (ZMod 2) 0)
  rw [hfinrank_im₂_val, K₂.finrank_cubicalChain hfin₂ (ZMod 2) 1,
    CubicalComplex.faceCount_cubeBoundary_lt hc (by omega), hdim_top] at hker₂_rk
  have hker₂_val :
      Module.finrank (ZMod 2) (LinearMap.ker (K₂.cubicalBoundary (ZMod 2) 0)) = 1 := by
    norm_num at hker₂_rk
    omega
  let _ : IsEmpty (K₂.DimCell 2) := ⟨fun c ↦ by
    have hlt := CubicalComplex.mem_cubeBoundary_iff.mp c.mem
    have hd := hc.dim_lt_of_lt hlt
    have hc2 := c.dim_eq
    omega⟩
  have hrange₂_bot : LinearMap.range (K₂.cubicalBoundary (ZMod 2) 1) = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact Submodule.zero_mem _
  have hcomap_bot :
      (LinearMap.range (K₂.cubicalBoundary (ZMod 2) 1)).comap
        (LinearMap.ker (K₂.cubicalOutBoundary (ZMod 2) 1)).subtype = ⊥ := by
    rw [hrange₂_bot]
    ext ⟨x, hx⟩
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot, Submodule.mem_bot,
      Subtype.ext_iff]
    rfl
  have hker₂_out :
      Module.finrank (ZMod 2) ↥(LinearMap.ker (K₂.cubicalOutBoundary (ZMod 2) 1)) = 1 :=
    hker₂_val
  have hbot_rk :
      Module.finrank (ZMod 2)
        ↥((LinearMap.range (K₂.cubicalBoundary (ZMod 2) 1)).comap
          (LinearMap.ker (K₂.cubicalOutBoundary (ZMod 2) 1)).subtype) = 0 := by
    rw [hcomap_bot, finrank_bot]
  have hquot := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (K₂.cubicalBoundary (ZMod 2) 1)).comap
      (LinearMap.ker (K₂.cubicalOutBoundary (ZMod 2) 1)).subtype)
  rw [hbot_rk, add_zero, hker₂_out] at hquot
  rw [CubicalComplex.bettiNumber_def]
  exact hquot

/-- Positive non-acyclic cubical CSS witness: the hollow square $S^1$ encodes `1` logical qubit
at `k = 0` and has positive minimum distance for any `Fintype` instances on its cells. -/
theorem cubicalCSSCode_cubeBoundary_fin_two_logicalQubits
    (h0 : Fintype ((CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2))
      (Subcube.isFiniteDim_of_finite ⊤)).DimCell 0))
    (h1 : Fintype ((CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2))
      (Subcube.isFiniteDim_of_finite ⊤)).DimCell 1))
    (h2 : Fintype ((CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2))
      (Subcube.isFiniteDim_of_finite ⊤)).DimCell 2)) :
    (@cubicalCSSCode _ _ (CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2))
      (Subcube.isFiniteDim_of_finite ⊤)) 0 h0 h1 h2).logicalQubits = 1 ∧
      0 < (@cubicalCSSCode _ _ (CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤)) 0 h0 h1 h2).minDist := by
  have hq : (@cubicalCSSCode _ _ (CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2))
      (Subcube.isFiniteDim_of_finite ⊤)) 0 h0 h1 h2).logicalQubits = 1 := by
    rw [@cubicalCSSCode_logicalQubits_eq_bettiNumber _ _
      (CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤))
      0 h0 h1 h2]
    exact bettiNumber_cubeBoundary_fin_two_one
  exact ⟨hq, TauCeti.CSSCode.minDist_pos _ (by omega)⟩

/-- Non-vacuity witness showing the `Fintype` instances on `DimCell` of the hollow square $S^1$
exist and yield `logicalQubits = 1` and `0 < minDist`. -/
theorem exists_cubicalCSSCode_cubeBoundary_fin_two_logicalQubits_eq_one :
    ∃ (h0 : Fintype ((CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤)).DimCell 0))
      (h1 : Fintype ((CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤)).DimCell 1))
      (h2 : Fintype ((CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤)).DimCell 2)),
      (@cubicalCSSCode _ _ (CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤)) 0 h0 h1 h2).logicalQubits = 1 ∧
        0 < (@cubicalCSSCode _ _ (CubicalComplex.cubeBoundary (⊤ : Subcube (Fin 2))
          (Subcube.isFiniteDim_of_finite ⊤)) 0 h0 h1 h2).minDist := by
  have hfin := CubicalComplex.finite_cells_cubeBoundary (⊤ : Subcube (Fin 2))
    (Subcube.isFiniteDim_of_finite ⊤)
  exact ⟨@Fintype.ofFinite _ (CubicalComplex.finite_dimCell_of_finite_cells hfin 0),
    @Fintype.ofFinite _ (CubicalComplex.finite_dimCell_of_finite_cells hfin 1),
    @Fintype.ofFinite _ (CubicalComplex.finite_dimCell_of_finite_cells hfin 2),
    cubicalCSSCode_cubeBoundary_fin_two_logicalQubits _ _ _⟩

private theorem triangleIncidence_biadjMatrix_mulVec_apply (w : Fin 3 → ZMod 2) (r : Fin 3) :
    (BipartiteGraph.triangleIncidence.biadjMatrix *ᵥ w) r =
      ∑ l : Fin 3, (if l ≠ r then (1 : ZMod 2) else 0) * w l := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h := @BipartiteGraph.biadjMatrix_apply _ _ BipartiteGraph.triangleIncidence
    (fun a b ↦ inferInstanceAs (Decidable (a ≠ b))) r l
  rw [h]
  rfl

/-- The checked code of `BipartiteGraph.triangleIncidence.biadjMatrix` is the binary `[3, 1, 3]`
repetition code. -/
theorem checkedBy_triangleIncidence_biadjMatrix_eq_repetitionCode :
    BipartiteGraph.triangleIncidence.biadjMatrix.checkedBy =
      TauCeti.repetitionCode (ZMod 2) (Fin 3) := by
  ext w
  rw [Matrix.mem_checkedBy_iff, TauCeti.mem_repetitionCode]
  constructor
  · intro hw
    have h1 : ∑ l : Fin 3, (if l ≠ (1 : Fin 3) then (1 : ZMod 2) else 0) * w l = 0 := by
      rw [← triangleIncidence_biadjMatrix_mulVec_apply w 1]
      exact congrFun hw 1
    have h2 : ∑ l : Fin 3, (if l ≠ (2 : Fin 3) then (1 : ZMod 2) else 0) * w l = 0 := by
      rw [← triangleIncidence_biadjMatrix_mulVec_apply w 2]
      exact congrFun hw 2
    have h1_step : ∀ x : Fin 3 → ZMod 2,
        (∑ l : Fin 3, (if l ≠ (2 : Fin 3) then (1 : ZMod 2) else 0) * x l = 0) →
        x 0 = x 1 := by
      decide
    have h2_step : ∀ x : Fin 3 → ZMod 2,
        (∑ l : Fin 3, (if l ≠ (1 : Fin 3) then (1 : ZMod 2) else 0) * x l = 0) →
        x 0 = x 2 := by
      decide
    refine ⟨w 0, funext fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · exact h1_step w h2
    · exact h2_step w h1
  · rintro ⟨a, rfl⟩
    ext r
    rw [triangleIncidence_biadjMatrix_mulVec_apply, Pi.zero_apply]
    revert r a
    decide

/-- Positive sparse-check LTC witness: applying
`isLocallyTestableCode_of_rowWeight_le_of_syndrome_bound` to the weight-`2` parity-check matrix
`BipartiteGraph.triangleIncidence.biadjMatrix` shows the binary `[3, 1, 3]` repetition code is a
`2`-query LTC with soundness `2`. -/
theorem isLocallyTestableCode_repetitionCode_fin_three_via_sparseCheck :
    IsLocallyTestableCode
      (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) 2 2 := by
  have hcode : (BipartiteGraph.triangleIncidence.biadjMatrix.checkedBy : Set (Fin 3 → ZMod 2)) =
      (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) := by
    rw [checkedBy_triangleIncidence_biadjMatrix_eq_repetitionCode]
  have hq_dec : ∀ r : Fin 3,
      hammingNorm (fun l : Fin 3 ↦ if l ≠ r then (1 : ZMod 2) else 0) ≤ 2 := by
    decide
  have hq : ∀ r : Fin 3, hammingNorm (BipartiteGraph.triangleIncidence.biadjMatrix r) ≤ 2 := by
    intro r
    have hrow : BipartiteGraph.triangleIncidence.biadjMatrix r =
        fun l : Fin 3 ↦ if l ≠ r then (1 : ZMod 2) else 0 := by
      ext l
      have h := @BipartiteGraph.biadjMatrix_apply _ _ BipartiteGraph.triangleIncidence
        (fun a b ↦ inferInstanceAs (Decidable (a ≠ b))) r l
      exact h
    rw [hrow]
    exact hq_dec r
  have hnorm_dec : ∀ w : Fin 3 → ZMod 2, (¬ ∃ a : ZMod 2, Function.const (Fin 3) a = w) →
      hammingNorm (fun r : Fin 3 ↦
        ∑ l : Fin 3, (if l ≠ r then (1 : ZMod 2) else 0) * w l) = 2 := by
    decide
  have hd0_dec : ∀ w : Fin 3 → ZMod 2, (¬ ∃ a : ZMod 2, Function.const (Fin 3) a = w) →
      w 0 + w 1 + w 2 ≠ 0 → hammingDist w 0 ≤ 1 := by
    decide
  have hd1_dec : ∀ w : Fin 3 → ZMod 2, (¬ ∃ a : ZMod 2, Function.const (Fin 3) a = w) →
      w 0 + w 1 + w 2 = 0 → hammingDist w (Function.const (Fin 3) 1) ≤ 1 := by
    decide
  have hsyn : ∀ w : Fin 3 → ZMod 2,
      w ∉ BipartiteGraph.triangleIncidence.biadjMatrix.checkedBy →
      (2 : ℝ) * (TauCeti.hammingDistInf w
        (BipartiteGraph.triangleIncidence.biadjMatrix.checkedBy : Set (Fin 3 → ZMod 2)) : ℝ) ≤
        (hammingNorm (BipartiteGraph.triangleIncidence.biadjMatrix *ᵥ w) : ℝ) := by
    intro w hw
    have hmul_eq : BipartiteGraph.triangleIncidence.biadjMatrix *ᵥ w =
        fun r : Fin 3 ↦ ∑ l : Fin 3, (if l ≠ r then (1 : ZMod 2) else 0) * w l :=
      funext (triangleIncidence_biadjMatrix_mulVec_apply w)
    rw [checkedBy_triangleIncidence_biadjMatrix_eq_repetitionCode, TauCeti.mem_repetitionCode] at hw
    have hnorm : hammingNorm (BipartiteGraph.triangleIncidence.biadjMatrix *ᵥ w) = 2 := by
      rw [hmul_eq]
      exact hnorm_dec w hw
    have hdist_le : TauCeti.hammingDistInf w
        (BipartiteGraph.triangleIncidence.biadjMatrix.checkedBy : Set (Fin 3 → ZMod 2)) ≤ 1 := by
      rw [hcode]
      by_cases h1 : w 0 + w 1 + w 2 = 0
      · exact (TauCeti.hammingDistInf_le
          ((TauCeti.mem_repetitionCode (R := ZMod 2) (ι := Fin 3)).mpr ⟨1, rfl⟩)).trans
            (hd1_dec w hw h1)
      · exact (TauCeti.hammingDistInf_le (Submodule.zero_mem _)).trans (hd0_dec w hw h1)
    have hdist_real : (TauCeti.hammingDistInf w
        (BipartiteGraph.triangleIncidence.biadjMatrix.checkedBy :
          Set (Fin 3 → ZMod 2)) : ℝ) ≤ 1 := by
      exact_mod_cast hdist_le
    calc (2 : ℝ) * (TauCeti.hammingDistInf w
          (BipartiteGraph.triangleIncidence.biadjMatrix.checkedBy : Set (Fin 3 → ZMod 2)) : ℝ)
      _ ≤ 2 * 1 := by linarith [hdist_real]
      _ = (hammingNorm (BipartiteGraph.triangleIncidence.biadjMatrix *ᵥ w) : ℝ) := by
        rw [hnorm]; norm_num
  have hltc := isLocallyTestableCode_of_rowWeight_le_of_syndrome_bound
    BipartiteGraph.triangleIncidence.biadjMatrix hq hsyn
  rw [hcode, Fintype.card_fin] at hltc
  norm_num at hltc
  exact hltc

/-- Soundness amplification witness: starting from soundness `1 / 4` on the `[3, 1, 3]` repetition
code and repeating `t = 3` times via `IsLocallyTestableCode.amplify` boosts soundness strictly
from `1 / 4` to `3 / 8` on `6` queries. -/
theorem isLocallyTestableCode_repetitionCode_fin_three_amplified :
    IsLocallyTestableCode
      (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) 6 (3 / 8) := by
  have hbase : IsLocallyTestableCode
      (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) 2 (1 / 4) :=
    isLocallyTestableCode_repetitionCode_fin_three_via_sparseCheck.anti_soundness (by norm_num)
  have hamp := hbase.amplify (t := 3) (by decide) (by norm_num) (by norm_num)
  norm_num at hamp
  exact hamp

/-- Positive CSS LTC witness: `TauCeti.fourQubitCSSCode` is a `4`-query locally testable quantum
CSS code with soundness `4`. -/
theorem isLocallyTestableCSSCode_fourQubitCSSCode :
    IsLocallyTestableCSSCode TauCeti.fourQubitCSSCode 4 4 := by
  have hq : ∀ r : Fin 1, hammingNorm (TauCeti.fourQubitCSSCode.checkX r) ≤ 4 := by
    intro r
    fin_cases r
    decide
  have hnorm_dec : ∀ w : Fin 4 → ZMod 2, TauCeti.fourQubitCSSCode.checkX *ᵥ w ≠ 0 →
      hammingNorm (TauCeti.fourQubitCSSCode.checkX *ᵥ w) = 1 := by
    decide
  have hc_dec : ∀ w : Fin 4 → ZMod 2,
      TauCeti.fourQubitCSSCode.checkX *ᵥ ![w 1 + w 2 + w 3, w 1, w 2, w 3] = 0 := by
    decide
  have hdc_dec : ∀ w : Fin 4 → ZMod 2, TauCeti.fourQubitCSSCode.checkX *ᵥ w ≠ 0 →
      hammingDist w ![w 1 + w 2 + w 3, w 1, w 2, w 3] ≤ 1 := by
    decide
  have hsyn : ∀ w : Fin 4 → ZMod 2, w ∉ TauCeti.fourQubitCSSCode.codeZ →
      (1 : ℝ) * (TauCeti.hammingDistInf w
        (TauCeti.fourQubitCSSCode.codeZ : Set (Fin 4 → ZMod 2)) : ℝ) ≤
        (hammingNorm (TauCeti.fourQubitCSSCode.checkX *ᵥ w) : ℝ) := by
    intro w hw
    rw [TauCeti.CSSCode.mem_codeZ_iff] at hw
    have hnorm : hammingNorm (TauCeti.fourQubitCSSCode.checkX *ᵥ w) = 1 := hnorm_dec w hw
    have hdist_le : TauCeti.hammingDistInf w
        (TauCeti.fourQubitCSSCode.codeZ : Set (Fin 4 → ZMod 2)) ≤ 1 := by
      let c : Fin 4 → ZMod 2 := ![w 1 + w 2 + w 3, w 1, w 2, w 3]
      have hc : c ∈ TauCeti.fourQubitCSSCode.codeZ := by
        rw [TauCeti.CSSCode.mem_codeZ_iff]
        exact hc_dec w
      exact (TauCeti.hammingDistInf_le hc).trans (hdc_dec w hw)
    have hdist_real : (TauCeti.hammingDistInf w
        (TauCeti.fourQubitCSSCode.codeZ : Set (Fin 4 → ZMod 2)) : ℝ) ≤ 1 := by
      exact_mod_cast hdist_le
    calc (1 : ℝ) * (TauCeti.hammingDistInf w
          (TauCeti.fourQubitCSSCode.codeZ : Set (Fin 4 → ZMod 2)) : ℝ)
      _ = (TauCeti.hammingDistInf w
          (TauCeti.fourQubitCSSCode.codeZ : Set (Fin 4 → ZMod 2)) : ℝ) := one_mul _
      _ ≤ 1 := hdist_real
      _ = (hammingNorm (TauCeti.fourQubitCSSCode.checkX *ᵥ w) : ℝ) := by
        rw [hnorm]; norm_num
  refine isLocallyTestableCSSCode_of_rowWeight_le_of_syndrome_bound
    TauCeti.fourQubitCSSCode hq hq hsyn hsyn ?_ ?_
  · rw [Fintype.card_fin, Fintype.card_fin]; norm_num
  · rw [Fintype.card_fin, Fintype.card_fin]; norm_num

/-- Negative row-weight sharpness witness: `TauCeti.fourQubitCSSCode.codeX` (whose parity-check
row has Hamming weight `4`) is *not* `3`-query locally testable for any positive soundness `ρ > 0`,
while degenerate soundness `ρ = 0` holds vacuously. -/
theorem not_isLocallyTestableCode_fourQubitCSSCode_three :
    IsLocallyTestableCode (TauCeti.fourQubitCSSCode.codeX : Set (Fin 4 → ZMod 2)) 3 0 ∧
      ∀ {ρ : ℝ}, 0 < ρ →
        ¬ IsLocallyTestableCode (TauCeti.fourQubitCSSCode.codeX : Set (Fin 4 → ZMod 2)) 3 ρ := by
  refine ⟨?_, ?_⟩
  · rw [isLocallyTestableCode_iff]
    refine ⟨⟨PMF.pure ⟨fun _ ↦ 0, fun _ ↦ true⟩⟩, fun w _ ↦ by simp, fun w _ ↦ ?_⟩
    simp
  · intro ρ hρ hltc
    obtain ⟨T, hcomp, hsound⟩ := (isLocallyTestableCode_iff _ _ _).mp hltc
    have hacc_all : ∀ w : Fin 4 → ZMod 2, T.acceptProb w = 1 := by
      intro w
      rw [LocalTester.acceptProb_eq_one_iff]
      intro R hR
      have hex_j : ∃ j : Fin 4, j ≠ R.queries 0 ∧ j ≠ R.queries 1 ∧ j ≠ R.queries 2 := by
        by_contra! hall
        have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {R.queries 0, R.queries 1, R.queries 2} := by
          intro x _
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases h0 : x = R.queries 0
          · exact Or.inl h0
          · by_cases h1 : x = R.queries 1
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (hall x h0 h1))
        have hc : (Finset.univ : Finset (Fin 4)).card ≤
            ({R.queries 0, R.queries 1, R.queries 2} : Finset (Fin 4)).card :=
          Finset.card_le_card hsub
        have hle : ({R.queries 0, R.queries 1, R.queries 2} : Finset (Fin 4)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (by
            have : ({R.queries 1, R.queries 2} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
            omega)
        simp at hc
        omega
      obtain ⟨j, hj0, hj1, hj2⟩ := hex_j
      let c : Fin 4 → ZMod 2 := fun i ↦ if i = j then w i + ∑ k : Fin 4, w k else w i
      have hc_mem : c ∈ TauCeti.fourQubitCSSCode.codeX := by
        rw [TauCeti.CSSCode.mem_codeX_iff]
        ext r
        fin_cases r
        have hrow : ∀ r j, TauCeti.fourQubitCSSCode.checkZ r j = 1 := fun _ _ ↦ rfl
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hrow, one_mul]
        have hsum : ∑ i : Fin 4, c i = (∑ i : Fin 4, w i) + (∑ k : Fin 4, w k) := by
          conv_lhs => rw [← Finset.add_sum_erase _ c (Finset.mem_univ j)]
          have herase : ∑ i ∈ Finset.univ.erase j, c i = ∑ i ∈ Finset.univ.erase j, w i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [c, (Finset.mem_erase.mp hi).1]
          rw [herase]
          simp only [c, ↓reduceIte]
          rw [add_assoc, add_comm (∑ k : Fin 4, w k), ← add_assoc,
            Finset.add_sum_erase _ w (Finset.mem_univ j)]
        rw [hsum]
        exact CharTwo.add_self_eq_zero _
      have hcomp_c : R.accepts c = true := (T.acceptProb_eq_one_iff c).mp (hcomp c hc_mem) R hR
      have hcomp_eq : w ∘ R.queries = c ∘ R.queries := by
        ext k
        fin_cases k
        · simp [c, hj0.symm]
        · simp [c, hj1.symm]
        · simp [c, hj2.symm]
      rw [LocalQueryRule.accepts_apply] at hcomp_c
      rw [LocalQueryRule.accepts_apply, hcomp_eq]
      exact hcomp_c
    let w₀ : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
    have hw₀ : w₀ ∉ TauCeti.fourQubitCSSCode.codeX := by
      rw [TauCeti.CSSCode.mem_codeX_iff]
      decide
    have hrej0 : T.rejectProb w₀ = 0 := by
      rw [T.rejectProb_eq_one_sub_acceptProb, hacc_all w₀, sub_self]
    have hdist_pos : 0 < TauCeti.hammingDistInf w₀
        (TauCeti.fourQubitCSSCode.codeX : Set (Fin 4 → ZMod 2)) := by
      have hne : ((hammingDist w₀) ''
          (TauCeti.fourQubitCSSCode.codeX : Set (Fin 4 → ZMod 2))).Nonempty :=
        ⟨hammingDist w₀ 0, ⟨0, Submodule.zero_mem _, rfl⟩⟩
      obtain ⟨c, hc, hEq⟩ := Nat.sInf_mem hne
      rw [TauCeti.hammingDistInf_def, ← hEq]
      exact hammingDist_pos.mpr (fun h ↦ hw₀ (h ▸ hc))
    have hsound_w₀ := hsound w₀ hw₀
    rw [hrej0, Fintype.card_fin] at hsound_w₀
    have hd : (0 : ℝ) < (TauCeti.hammingDistInf w₀
        (TauCeti.fourQubitCSSCode.codeX : Set (Fin 4 → ZMod 2)) : ℝ) :=
      Nat.cast_pos.mpr hdist_pos
    have hpos_lhs : (0 : ℝ) < ρ * (TauCeti.hammingDistInf w₀
        (TauCeti.fourQubitCSSCode.codeX : Set (Fin 4 → ZMod 2)) : ℝ) / (4 : ℝ) := by
      positivity
    linarith

/-- Negative code-expansion witness: `TauCeti.fourQubitCSSCode.checkZ` fails `(1 / 2, γ)`-code
expansion for every `γ : ℝ`, since `![1, 1, 0, 0]` is a weight-`2` codeword in its kernel. -/
theorem not_isCodeExpanding_fourQubitCSSCode_checkZ (γ : ℝ) :
    ¬ TauCeti.fourQubitCSSCode.checkZ.IsCodeExpanding (1 / 2) γ := by
  intro h
  let x : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
  have hx_mem : x ∈ TauCeti.fourQubitCSSCode.checkZ.checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    decide
  have hx0 : x ≠ 0 := by decide
  have hgt := h.hammingNorm_gt_of_mem_checkedBy hx_mem hx0
  have hnorm : hammingNorm x = 2 := by decide
  rw [hnorm, Fintype.card_fin] at hgt
  norm_num at hgt

end Witnesses

end InformationTheory
