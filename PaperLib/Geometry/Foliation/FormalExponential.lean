module

public import PaperLib.Geometry.Foliation.FormalCoordDiffeology
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Formal Exponential Map on Multivariate Formal Vector Fields

This module develops finite-dimensional total-degree polynomial truncations and constructs the
formal exponential map
`MvPowerSeries.CoordAuto.formalExp :
  FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl → CoordAuto σ ℝ`
via `NormedSpace.exp` on truncated derivations, proving:

- coefficientwise operator-exponential unfolding (`CoordAuto.substAlgEquiv_formalExp`,
  `CoordAuto.formalExp_apply_coeff`),
- one-parameter subgroup laws (`CoordAuto.formalExp_zero`, `CoordAuto.formalExp_smul_add`,
  `CoordAuto.formalExp_neg`),
- conjugation equivariance under formal coordinate automorphisms (`CoordAuto.formalExp_conj`),
- origin Jacobian exponential identity and positive determinant (`CoordAuto.jacobianHom_formalExp`,
  `CoordAuto.det_jacobianHom_formalExp_pos`),
- diffeological smoothness (`CoordAuto.dSmooth_formalExp`), and
- preservation of higher-order vanishing filtrations into congruence subgroups
  (`CoordAuto.formalExp_mem_congruenceSubgroup`).

All definitions and theorems are universe-polymorphic (`Type*`) and rely solely on standard Lean
axioms.

## Main declarations

- `MvPowerSeries.TruncIdx`, `MvPowerSeries.TruncPoly`, `MvPowerSeries.truncMap`,
  `MvPowerSeries.truncLift`, `MvPowerSeries.truncProj`, `MvPowerSeries.truncMul`,
  `MvPowerSeries.truncDeriv`, `MvPowerSeries.truncAlgEquiv`: finite-dimensional total-degree
  truncation operators on formal power series, derivations, and coordinate automorphisms.
- `MvPowerSeries.CoordAuto.formalExp`: constructive formal exponential map sending a formal vector
  field vanishing at the origin to its time-`1` formal coordinate automorphism.
- `MvPowerSeries.CoordAuto.substAlgEquiv_formalExp`,
  `MvPowerSeries.CoordAuto.formalExp_apply_coeff`: coefficientwise unfolding formulas for
  `formalExp`.
- `MvPowerSeries.CoordAuto.formalExp_zero`, `MvPowerSeries.CoordAuto.formalExp_smul_add`,
  `MvPowerSeries.CoordAuto.formalExp_neg`: one-parameter subgroup properties of `formalExp`.
- `MvPowerSeries.CoordAuto.formalExp_conj`: conjugation equivariance
  `φ * formalExp D * φ⁻¹ = formalExp (pushforwardDeriv φ D)`.
- `MvPowerSeries.CoordAuto.jacobianHom_formalExp`,
  `MvPowerSeries.CoordAuto.det_jacobianHom_formalExp_pos`: origin Jacobian of `formalExp D` equals
  `NormedSpace.exp (linearPart σ ℝ D)` with positive determinant.
- `MvPowerSeries.CoordAuto.dSmooth_formalExp`: diffeological smoothness of `formalExp`.
- `MvPowerSeries.CoordAuto.formalExp_mem_congruenceSubgroup`:
  `formalExp D ∈ congruenceSubgroup σ ℝ (k - 1)` whenever `D` vanishes to order `k ≥ 2`.
-/

public section

open scoped ContDiff Matrix

namespace MvPowerSeries

/-! ### 1. Total-degree polynomial truncation infrastructure -/

section Truncation

/-- Multi-indices `d : σ →₀ ℕ` of total degree at most `m`. -/
abbrev TruncIdx (σ : Type*) (m : ℕ) := {d : σ →₀ ℕ // d.degree ≤ m}

/-- Coefficient vector space of polynomials of total degree at most `m`. -/
abbrev TruncPoly (σ : Type*) (m : ℕ) := TruncIdx σ m → ℝ

/-- Canonical finiteness-derived `Fintype` structure on `TruncIdx σ m` for finite `σ`. -/
@[expose, instance_reducible]
noncomputable def truncIdxFintype (σ : Type*) [Finite σ] (m : ℕ) :
    Fintype (TruncIdx σ m) :=
  let _ : Finite (TruncIdx σ m) :=
    Finite.of_injective (f := fun d : TruncIdx σ m ↦ fun i : σ ↦
      (⟨d.1 i, Nat.lt_succ_of_le (le_trans (by
        rw [Finsupp.degree_apply]
        by_cases hi : i ∈ d.1.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _) d.2)⟩ : Fin (m + 1)))
      fun _ _ h ↦ Subtype.ext (Finsupp.ext fun i ↦ congr_arg Fin.val (congr_fun h i))
  Fintype.ofFinite (TruncIdx σ m)

/-- Projection extracting coefficients of total degree at most `m`. -/
@[expose]
noncomputable def truncMap {σ : Type*} (m : ℕ) :
    MvPowerSeries σ ℝ →ₗ[ℝ] TruncPoly σ m where
  toFun f d := coeff d.1 f
  map_add' f g := by ext d; exact map_add (coeff d.1) f g
  map_smul' r f := by ext d; exact map_smul (coeff d.1) r f

/-- Embedding of degree-`≤ m` coefficient vectors back into `MvPowerSeries σ ℝ` as finite sums
of monomials. -/
@[expose]
noncomputable def truncLift {σ : Type*} [Finite σ] (m : ℕ) :
    TruncPoly σ m →ₗ[ℝ] MvPowerSeries σ ℝ :=
  let _ := truncIdxFintype σ m
  { toFun := fun v ↦ ∑ d : TruncIdx σ m, monomial d.1 (v d)
    map_add' := fun v w ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    map_smul' := fun r v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [← smul_eq_mul, map_smul] }

private lemma coeff_truncLift {σ : Type*} [Finite σ] (m : ℕ) (v : TruncPoly σ m)
    (c : σ →₀ ℕ) :
    coeff c (truncLift m v) = if hc : c.degree ≤ m then v ⟨c, hc⟩ else 0 := by
  classical
  let _ := truncIdxFintype σ m
  change coeff c (∑ d : TruncIdx σ m, monomial d.1 (v d)) = _
  rw [map_sum]; simp only [coeff_monomial]
  split_ifs with hc
  · rw [Finset.sum_eq_single ⟨c, hc⟩]
    · simp
    · intro b _ hbc
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hbc
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ b.2) hc

/-- `truncMap m` is a left inverse to `truncLift m`. -/
@[simp]
theorem truncMap_truncLift {σ : Type*} [Finite σ] (m : ℕ) (v : TruncPoly σ m) :
    truncMap m (truncLift m v) = v := by
  ext d; change coeff d.1 (truncLift m v) = v d
  rw [coeff_truncLift]; split_ifs with hc; · rfl
  exact absurd d.2 hc

/-- The truncation remainder `f - truncLift m (truncMap m f)` lies in `varsIdeal σ ℝ ^ (m + 1)`. -/
theorem sub_truncLift_truncMap_mem {σ : Type*} [Finite σ] (m : ℕ)
    (f : MvPowerSeries σ ℝ) :
    f - truncLift m (truncMap m f) ∈ varsIdeal σ ℝ ^ (m + 1) := by
  rw [mem_varsIdeal_pow_iff]; intro d hd
  rw [map_sub, coeff_truncLift]; split_ifs with hc
  · exact sub_self _
  · exact absurd (Nat.le_of_lt_succ hd) hc

/-- Every element of `varsIdeal σ ℝ ^ (m + 1)` has zero degree-`≤ m` truncation. -/
theorem truncMap_eq_zero_of_mem {σ : Type*} {m : ℕ} {f : MvPowerSeries σ ℝ}
    (hf : f ∈ varsIdeal σ ℝ ^ (m + 1)) : truncMap m f = 0 := by
  ext d; exact coeff_eq_zero_of_mem_varsIdeal_pow hf d.1 (Nat.lt_succ_of_le d.2)

/-- Two formal power series congruent modulo `varsIdeal σ ℝ ^ (m + 1)` have identical degree-`≤ m`
truncations. -/
theorem truncMap_eq_of_sub_mem {σ : Type*} {m : ℕ} {f g : MvPowerSeries σ ℝ}
    (h : f - g ∈ varsIdeal σ ℝ ^ (m + 1)) : truncMap m f = truncMap m g := by
  have h0 := truncMap_eq_zero_of_mem h; rw [map_sub] at h0; exact sub_eq_zero.mp h0

/-- Continuous linear restriction map `TruncPoly σ m₂ →L[ℝ] TruncPoly σ m₁` for `m₁ ≤ m₂`. -/
@[expose]
noncomputable def truncProj {σ : Type*} [Finite σ] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    let _ := truncIdxFintype σ m₁; let _ := truncIdxFintype σ m₂
    TruncPoly σ m₂ →L[ℝ] TruncPoly σ m₁ :=
  let _ := truncIdxFintype σ m₁; let _ := truncIdxFintype σ m₂
  LinearMap.toContinuousLinearMap
    { toFun := fun v d ↦ v ⟨d.1, d.2.trans h⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }

/-- Truncated multiplication on `TruncPoly σ m`. -/
@[expose]
noncomputable def truncMul {σ : Type*} [Finite σ] (m : ℕ) (v w : TruncPoly σ m) :
    TruncPoly σ m :=
  truncMap m (truncLift m v * truncLift m w)

/-- Unfolding lemma for `truncMul`. -/
theorem truncMul_def {σ : Type*} [Finite σ] (m : ℕ) (v w : TruncPoly σ m) :
    truncMul m v w = truncMap m (truncLift m v * truncLift m w) := rfl

/-- `truncMap m` intertwines formal power series multiplication with `truncMul m`. -/
theorem truncMap_mul {σ : Type*} [Finite σ] (m : ℕ) (f g : MvPowerSeries σ ℝ) :
    truncMap m (f * g) = truncMul m (truncMap m f) (truncMap m g) := by
  classical
  ext d
  change coeff d.1 (f * g) = coeff d.1 (truncLift m (truncMap m f) * truncLift m (truncMap m g))
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have hdeg : pq.1.degree + pq.2.degree = d.1.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp hpq]
  have h1 : pq.1.degree ≤ m := by have := d.2; omega
  have h2 : pq.2.degree ≤ m := by have := d.2; omega
  rw [coeff_truncLift, coeff_truncLift, dite_eq_left h1, dite_eq_left h2]; rfl

/-- Left multiplication by `v : TruncPoly σ m` as a continuous linear endomorphism. -/
@[expose]
noncomputable def truncMulLeftCLM {σ : Type*} [Finite σ] (m : ℕ) (v : TruncPoly σ m) :
    let _ := truncIdxFintype σ m
    TruncPoly σ m →L[ℝ] TruncPoly σ m :=
  let _ := truncIdxFintype σ m
  LinearMap.toContinuousLinearMap
    { toFun := truncMul m v
      map_add' := fun _ _ ↦ by simp only [truncMul, map_add, mul_add]
      map_smul' := fun _ _ ↦ by simp only [truncMul, map_smul, mul_smul_comm, RingHom.id_apply] }

/-- Continuous bilinear multiplication map on `TruncPoly σ m`. -/
@[expose]
noncomputable def truncMulBilin {σ : Type*} [Finite σ] (m : ℕ) :
    let _ := truncIdxFintype σ m
    TruncPoly σ m →L[ℝ] TruncPoly σ m →L[ℝ] TruncPoly σ m :=
  let _ := truncIdxFintype σ m
  LinearMap.toContinuousLinearMap
    { toFun := truncMulLeftCLM m
      map_add' := fun v₁ v₂ ↦ by
        ext w d
        change truncMul m (v₁ + v₂) w d = truncMul m v₁ w d + truncMul m v₂ w d
        rw [truncMul, truncMul, truncMul, map_add, add_mul, map_add]; rfl
      map_smul' := fun r v ↦ by
        ext w d
        change truncMul m (r • v) w d = r * truncMul m v w d
        rw [truncMul, truncMul, map_smul, smul_mul_assoc, map_smul]; rfl }

/-- Induced continuous linear endomorphism of `TruncPoly σ m` from a formal vector field `D`. -/
@[expose]
noncomputable def truncDeriv {σ : Type*} [Finite σ] (m : ℕ) (D : FormalVectorField σ ℝ) :
    let _ := truncIdxFintype σ m
    TruncPoly σ m →L[ℝ] TruncPoly σ m :=
  let _ := truncIdxFintype σ m
  LinearMap.toContinuousLinearMap ((truncMap m).comp (D.toLinearMap.comp (truncLift m)))

/-- For `D` vanishing at the origin, `truncDeriv m D` commutes with `truncMap m`. -/
theorem truncDeriv_truncMap {σ : Type*} [Finite σ] (m : ℕ) {D : FormalVectorField σ ℝ}
    (hD : D ∈ FormalVectorField.vanishingSubmodule σ ℝ 1) (f : MvPowerSeries σ ℝ) :
    truncDeriv m D (truncMap m f) = truncMap m (D f) := by
  have hDsub := FormalVectorField.vanishingSubmodule_apply_mem_varsIdeal_pow hD
    (sub_truncLift_truncMap_mem m f)
  rw [show m + 1 + 1 - 1 = m + 1 by omega, map_sub] at hDsub
  exact (truncMap_eq_of_sub_mem hDsub).symm

/-- Scalar multiplication compatibility for `truncDeriv`. -/
theorem truncDeriv_smul {σ : Type*} [Finite σ] (m : ℕ) (r : ℝ)
    (D : FormalVectorField σ ℝ) : truncDeriv m (r • D) = r • truncDeriv m D := by
  let _ := truncIdxFintype σ m; ext v d
  change coeff d.1 ((r • D) (truncLift m v)) = r * coeff d.1 (D (truncLift m v))
  rw [_root_.smul_apply, map_smul, smul_eq_mul]

/-- Induced continuous linear endomorphism of `TruncPoly σ m` from a formal coordinate
automorphism `φ`. -/
@[expose]
noncomputable def truncAlgEquiv {σ : Type*} [Finite σ] (m : ℕ) (φ : CoordAuto σ ℝ) :
    let _ := truncIdxFintype σ m
    TruncPoly σ m →L[ℝ] TruncPoly σ m :=
  let _ := truncIdxFintype σ m
  LinearMap.toContinuousLinearMap
    ((truncMap m).comp ((CoordAuto.algEquivHom φ).toLinearMap.comp (truncLift m)))

/-- `truncAlgEquiv m φ` commutes with `truncMap m`. -/
theorem truncAlgEquiv_truncMap {σ : Type*} [Finite σ] (m : ℕ) (φ : CoordAuto σ ℝ)
    (f : MvPowerSeries σ ℝ) :
    truncAlgEquiv m φ (truncMap m f) = truncMap m (CoordAuto.algEquivHom φ f) := by
  have hsub := CoordAuto.algEquivHom_mem_varsIdeal_pow φ (sub_truncLift_truncMap_mem m f)
  rw [map_sub] at hsub; exact (truncMap_eq_of_sub_mem hsub).symm

/-- Multiplicativity of `truncAlgEquiv m`. -/
theorem truncAlgEquiv_mul {σ : Type*} [Finite σ] (m : ℕ) (φ ψ : CoordAuto σ ℝ) :
    let _ := truncIdxFintype σ m
    truncAlgEquiv m (φ * ψ) = truncAlgEquiv m φ * truncAlgEquiv m ψ := by
  let _ := truncIdxFintype σ m; ext v d
  have hv : v = truncMap m (truncLift m v) := (truncMap_truncLift m v).symm
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [truncAlgEquiv_truncMap, truncAlgEquiv_truncMap, truncAlgEquiv_truncMap, map_mul]; rfl

/-- `truncAlgEquiv m 1` is the identity operator. -/
@[simp]
theorem truncAlgEquiv_one {σ : Type*} [Finite σ] (m : ℕ) :
    let _ := truncIdxFintype σ m
    truncAlgEquiv (σ := σ) m 1 = 1 := by
  let _ := truncIdxFintype σ m; ext v d
  conv_lhs => rw [← truncMap_truncLift m v]
  rw [truncAlgEquiv_truncMap, map_one, AlgEquiv.one_apply, truncMap_truncLift]; rfl

/-- Naturality of `NormedSpace.exp` under an intertwining continuous linear map. -/
theorem clm_comp_exp_eq_exp_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (S : E →L[ℝ] F) (A : E →L[ℝ] E) (B : F →L[ℝ] F) (h : S.comp A = B.comp S) :
    S.comp (NormedSpace.exp A) = (NormedSpace.exp B).comp S := by
  ext x
  have hpow : ∀ n : ℕ, S ((A ^ n) x) = (B ^ n) (S x) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply, h, ContinuousLinearMap.comp_apply, ih, pow_succ',
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hA : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (A ^ n) x) (NormedSpace.exp A x) := by
    simpa only [ContinuousLinearMap.apply_apply, smul_apply] using
      (ContinuousLinearMap.apply ℝ E x).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hB : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (B ^ n) (S x)) (NormedSpace.exp B (S x)) := by
    simpa only [ContinuousLinearMap.apply_apply, smul_apply] using
      (ContinuousLinearMap.apply ℝ F (S x)).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  have hSA : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (B ^ n) (S x))
      (S (NormedSpace.exp A x)) := by
    simpa only [map_smul, hpow] using S.hasSum hA
  exact hSA.unique hB

/-- Decomposition of a unit-coefficient monomial as a `Finsupp.prod` of coordinate powers. -/
theorem monomial_one_eq_finsuppProd_X {σ : Type*} (e : σ →₀ ℕ) :
    (monomial e (1 : ℝ) : MvPowerSeries σ ℝ) = e.prod fun s k ↦ (X s : MvPowerSeries σ ℝ) ^ k := by
  classical
  have h01 : (1 : MvPowerSeries σ ℝ) = monomial 0 (1 : ℝ) := by ext c; simp [coeff_one]
  have h1 : ∀ S : Finset σ, ∏ s ∈ S, (X s : MvPowerSeries σ ℝ) ^ (e s) =
      monomial (∑ s ∈ S, Finsupp.single s (e s)) (1 : ℝ) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, h01]
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
      have hpow : ∀ n : ℕ, (X a : MvPowerSeries σ ℝ) ^ n = monomial (Finsupp.single a n) (1 : ℝ) :=
        fun n ↦ by
          induction n with
          | zero => rw [pow_zero, Finsupp.single_zero, h01]
          | succ n ihn =>
            rw [pow_succ, ihn,
              show (X a : MvPowerSeries σ ℝ) = monomial (Finsupp.single a 1) 1 from rfl,
              monomial_mul_monomial, mul_one, ← Finsupp.single_add]
      rw [hpow, monomial_mul_monomial, mul_one]
  rw [Finsupp.prod, h1 e.support]
  exact congr_arg (fun a ↦ monomial a (1 : ℝ)) (Finsupp.sum_single e).symm

private lemma eq_single_one_of_degree_one {σ : Type*} {d : σ →₀ ℕ} (hd : d.degree = 1) :
    ∃ j : σ, d = Finsupp.single j 1 := by
  classical
  have hne : d ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hd; exact zero_ne_one hd
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hle : d j ≤ d.degree := by
    rw [Finsupp.degree_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
  have hdj : d j = 1 := by have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj); omega
  refine ⟨j, Finsupp.ext fun k ↦ ?_⟩
  by_cases hkj : k = j
  · subst hkj; simp [hdj]
  · rw [Finsupp.single_eq_of_ne hkj]; by_contra hk0
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ d x)
      (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hk0)))
      (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hkj), ← Finsupp.degree_apply] at hsum
    have := Nat.pos_of_ne_zero hk0; omega

end Truncation

/-! ### 2. Formal exponential map -/

section FormalExp

private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (x : E) : (A * B) x = A (B x) := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

private lemma clm_one_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    (1 : E →L[ℝ] E) x = x := rfl

private lemma exp_mul_exp_neg {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  have h := (NormedSpace.exp_add_smul A (1 : ℝ) (-1 : ℝ)).symm
  simpa only [add_neg_cancel, zero_smul, neg_one_smul, one_smul, NormedSpace.exp_zero] using h

private lemma truncDeriv_leibniz {σ : Type*} [Finite σ] (m : ℕ) {D : FormalVectorField σ ℝ}
    (hD : D ∈ FormalVectorField.vanishingSubmodule σ ℝ 1) (v w : TruncPoly σ m) :
    truncDeriv m D (truncMul m v w) =
      truncMul m (truncDeriv m D v) w + truncMul m v (truncDeriv m D w) := by
  rw [truncMul, truncDeriv_truncMap m hD, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
    truncMap_mul, truncMap_mul, ← truncDeriv_truncMap m hD, ← truncDeriv_truncMap m hD,
    truncMap_truncLift, truncMap_truncLift, add_comm]
  congr 1; rw [truncMul, truncMul, mul_comm]

private lemma truncProj_exp_truncDeriv {σ : Type*} [Finite σ] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    {D : FormalVectorField σ ℝ} (hD : D ∈ FormalVectorField.vanishingSubmodule σ ℝ 1)
    (v : TruncPoly σ m₂) :
    let _ := truncIdxFintype σ m₁; let _ := truncIdxFintype σ m₂
    truncProj h (NormedSpace.exp (truncDeriv m₂ D) v) =
      NormedSpace.exp (truncDeriv m₁ D) (truncProj h v) := by
  let _ := truncIdxFintype σ m₁; let _ := truncIdxFintype σ m₂
  have hinter : (truncProj h).comp (truncDeriv m₂ D) = (truncDeriv m₁ D).comp (truncProj h) := by
    ext w d
    have hw : w = truncMap m₂ (truncLift m₂ w) := (truncMap_truncLift m₂ w).symm
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    rw [truncDeriv_truncMap m₂ hD]
    exact congr_fun (truncDeriv_truncMap m₁ hD _).symm d
  exact congr_fun (congr_arg DFunLike.coe
    (clm_comp_exp_eq_exp_comp (truncProj h) (truncDeriv m₂ D) (truncDeriv m₁ D) hinter)) v

private lemma exp_truncDeriv_mul {σ : Type*} [Finite σ] (m : ℕ) {D : FormalVectorField σ ℝ}
    (hD : D ∈ FormalVectorField.vanishingSubmodule σ ℝ 1) (v w : TruncPoly σ m) :
    let _ := truncIdxFintype σ m
    NormedSpace.exp (truncDeriv m D) (truncMul m v w) =
      truncMul m (NormedSpace.exp (truncDeriv m D) v) (NormedSpace.exp (truncDeriv m D) w) := by
  let _ := truncIdxFintype σ m
  let A := truncDeriv m D
  let u₁ : ℝ → TruncPoly σ m := fun t ↦ NormedSpace.exp (t • A) v
  let u₂ : ℝ → TruncPoly σ m := fun t ↦ NormedSpace.exp (t • A) w
  have hg (t : ℝ) := by
    have hE1 := hasDerivAt_exp_smul_const' A t
    have hEm := hasDerivAt_exp_smul_const (-A) t
    have hu1 := (ContinuousLinearMap.apply ℝ (TruncPoly σ m) v).hasFDerivAt.comp_hasDerivAt t hE1
    have hu2 := (ContinuousLinearMap.apply ℝ (TruncPoly σ m) w).hasFDerivAt.comp_hasDerivAt t hE1
    have hmul := ((truncMulBilin m).hasFDerivAt.comp_hasDerivAt t hu1).clm_apply hu2
    have hcomp := hEm.clm_apply hmul
    have hzero : (NormedSpace.exp (t • (-A)) * (-A)) (truncMul m (u₁ t) (u₂ t)) +
        NormedSpace.exp (t • (-A))
          (truncMul m (A (u₁ t)) (u₂ t) + truncMul m (u₁ t) (A (u₂ t))) = 0 := by
      rw [← truncDeriv_leibniz m hD (u₁ t) (u₂ t), clm_mul_apply, neg_apply, map_neg,
        neg_add_cancel]
    exact hcomp.congr_deriv hzero
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
    (fun t ↦ (hg t).deriv) 1 0
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
    one_smul, zero_smul, NormedSpace.exp_zero, clm_one_apply] at hconst
  have hleft := congr_arg (fun x ↦ NormedSpace.exp A x) hconst
  rw [← clm_mul_apply, exp_mul_exp_neg, clm_one_apply] at hleft
  exact hleft.symm

private lemma exp_truncDeriv_one {σ : Type*} [Finite σ] (m : ℕ) {D : FormalVectorField σ ℝ}
    (hD : D ∈ FormalVectorField.vanishingSubmodule σ ℝ 1) :
    let _ := truncIdxFintype σ m
    NormedSpace.exp (truncDeriv m D) (truncMap m 1) = truncMap m 1 := by
  let _ := truncIdxFintype σ m
  have hpow : ∀ n : ℕ, ((truncDeriv m D) ^ (n + 1)) (truncMap m 1) = 0 := fun n ↦ by
    induction n with
    | zero => rw [pow_one, truncDeriv_truncMap m hD, Derivation.map_one_eq_zero, map_zero]
    | succ n ih => rw [pow_succ', clm_mul_apply, ih, map_zero]
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((truncDeriv m D) ^ n) (truncMap m 1))
      (NormedSpace.exp (truncDeriv m D) (truncMap m 1)) := by
    simpa only [ContinuousLinearMap.apply_apply, smul_apply] using
      (ContinuousLinearMap.apply ℝ (TruncPoly σ m) (truncMap m 1)).hasSum
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (truncDeriv m D))
  have hfin : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((truncDeriv m D) ^ n) (truncMap m 1))
      (∑ n ∈ Finset.range 1, (n.factorial : ℝ)⁻¹ • ((truncDeriv m D) ^ n) (truncMap m 1)) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
      rw [hpow k, smul_zero]
  simpa using hsum.unique hfin

private noncomputable def formalExpMap {σ : Type*} [Finite σ] (D : FormalVectorField σ ℝ)
    (f : MvPowerSeries σ ℝ) : MvPowerSeries σ ℝ :=
  fun d ↦
    let _ := truncIdxFintype σ d.degree
    (NormedSpace.exp (truncDeriv d.degree D) (truncMap d.degree f)) ⟨d, le_rfl⟩

private lemma truncMap_formalExpMap {σ : Type*} [Finite σ] {D : FormalVectorField σ ℝ}
    (hD : D ∈ FormalVectorField.vanishingSubmodule σ ℝ 1) (m : ℕ) (f : MvPowerSeries σ ℝ) :
    let _ := truncIdxFintype σ m
    truncMap m (formalExpMap D f) = NormedSpace.exp (truncDeriv m D) (truncMap m f) := by
  let _ := truncIdxFintype σ m; ext d
  exact (congr_fun (truncProj_exp_truncDeriv d.2 hD (truncMap m f)) ⟨d.1, le_rfl⟩).symm

private lemma formalExpMap_varsIdeal_pow {σ : Type*} [Finite σ] {D : FormalVectorField σ ℝ}
    (hD : D ∈ FormalVectorField.vanishingSubmodule σ ℝ 1) {k : ℕ} {f : MvPowerSeries σ ℝ}
    (hf : f ∈ varsIdeal σ ℝ ^ k) : formalExpMap D f ∈ varsIdeal σ ℝ ^ k := by
  rw [mem_varsIdeal_pow_iff]; intro d hd
  let _ := truncIdxFintype σ d.degree
  have hzero : truncMap d.degree f = 0 := by
    ext e; exact coeff_eq_zero_of_mem_varsIdeal_pow hf e.1 (lt_of_le_of_lt e.2 hd)
  have htr := congr_fun (truncMap_formalExpMap hD d.degree f) ⟨d, le_rfl⟩
  rw [hzero, map_zero] at htr; exact htr

private lemma substAlgHom_mem_varsIdeal_pow {σ : Type*} [Finite σ]
    {g : σ → MvPowerSeries σ ℝ} (hg : ∀ i, constantCoeff (g i) = 0)
    {k : ℕ} {f : MvPowerSeries σ ℝ} (hf : f ∈ varsIdeal σ ℝ ^ k) :
    substAlgHom (hasSubst_of_constantCoeff_zero hg) f ∈ varsIdeal σ ℝ ^ k := by
  have hsub := hasSubst_of_constantCoeff_zero hg
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at hf ⊢
    refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [map_mul]; refine Submodule.mul_mem_mul (ih ha) ?_
      rw [varsIdeal_def] at hb
      refine Submodule.span_induction (p := fun z _ ↦ substAlgHom hsub z ∈ varsIdeal σ ℝ)
        (fun z hz ↦ by
          rcases hz with ⟨i, rfl⟩
          rw [substAlgHom_apply, subst_X hsub, ← pow_one (varsIdeal σ ℝ), mem_varsIdeal_pow_iff]
          intro d hd
          rw [(Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd),
            coeff_zero_eq_constantCoeff, hg i])
        (by rw [map_zero]; exact (varsIdeal σ ℝ).zero_mem)
        (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact (varsIdeal σ ℝ).add_mem hx hy)
        (fun _ _ _ hz ↦ by rw [smul_eq_mul, map_mul]; exact (varsIdeal σ ℝ).mul_mem_left _ hz) hb
    · rw [map_add]; exact (varsIdeal σ ℝ ^ k * varsIdeal σ ℝ).add_mem hx hy

private lemma formalExpMap_eq_subst {σ : Type*} [Finite σ] {D : FormalVectorField σ ℝ}
    (hD : D ∈ FormalVectorField.vanishingSubmodule σ ℝ 1) (f : MvPowerSeries σ ℝ) :
    formalExpMap D f = subst (fun i ↦ formalExpMap D (X i)) f := by
  have hX0 : ∀ i : σ, constantCoeff (formalExpMap D (X i)) = 0 := fun i ↦ by
    rw [← coeff_zero_eq_constantCoeff]
    exact coeff_eq_zero_of_mem_varsIdeal_pow
      (formalExpMap_varsIdeal_pow hD (by rw [pow_one]; exact X_mem_varsIdeal i)) 0 (by simp)
  have hsub : HasSubst (fun i ↦ formalExpMap D (X i)) := hasSubst_of_constantCoeff_zero hX0
  let φAlg : MvPowerSeries σ ℝ →ₐ[ℝ] MvPowerSeries σ ℝ :=
    { toFun := formalExpMap D
      map_one' := by
        ext d; let _ := truncIdxFintype σ d.degree
        have h1 := congr_fun (truncMap_formalExpMap hD d.degree 1) ⟨d, le_rfl⟩
        rw [exp_truncDeriv_one d.degree hD] at h1; exact h1
      map_mul' := fun g₁ g₂ ↦ by
        ext d; let _ := truncIdxFintype σ d.degree
        have h1 := congr_fun (truncMap_formalExpMap hD d.degree (g₁ * g₂)) ⟨d, le_rfl⟩
        rw [truncMap_mul, exp_truncDeriv_mul d.degree hD, ← truncMap_formalExpMap hD,
          ← truncMap_formalExpMap hD, ← truncMap_mul] at h1; exact h1
      map_zero' := by
        ext d; let _ := truncIdxFintype σ d.degree
        have h1 := congr_fun (truncMap_formalExpMap hD d.degree 0) ⟨d, le_rfl⟩
        rw [map_zero, map_zero] at h1; exact h1
      map_add' := fun g₁ g₂ ↦ by
        ext d; let _ := truncIdxFintype σ d.degree
        have h1 := congr_fun (truncMap_formalExpMap hD d.degree (g₁ + g₂)) ⟨d, le_rfl⟩
        rw [map_add, map_add, Pi.add_apply, ← truncMap_formalExpMap hD,
          ← truncMap_formalExpMap hD] at h1
        exact h1
      commutes' := fun r ↦ by
        ext d; let _ := truncIdxFintype σ d.degree
        have h1 := congr_fun (truncMap_formalExpMap hD d.degree (r • 1)) ⟨d, le_rfl⟩
        rw [map_smul, map_smul, exp_truncDeriv_one d.degree hD] at h1
        change coeff d (formalExpMap D (r • 1)) = r * coeff d 1 at h1
        simpa [Algebra.algebraMap_eq_smul_one] using h1 }
  have hmon : ∀ e : σ →₀ ℕ, φAlg (monomial e (1 : ℝ)) = substAlgHom hsub (monomial e (1 : ℝ)) :=
    fun e ↦ by
      rw [monomial_one_eq_finsuppProd_X, map_finsuppProd, map_finsuppProd]
      exact Finset.prod_congr rfl fun s _ ↦ by
        dsimp only; rw [map_pow, map_pow, substAlgHom_apply, subst_X hsub]; rfl
  ext d; let _ := truncIdxFintype σ d.degree
  have hrem := sub_truncLift_truncMap_mem d.degree f
  have hrem1 : coeff d (φAlg (f - truncLift d.degree (truncMap d.degree f))) = 0 :=
    coeff_eq_zero_of_mem_varsIdeal_pow (formalExpMap_varsIdeal_pow hD hrem) d (Nat.lt_succ_self _)
  have hrem2 : coeff d (substAlgHom hsub (f - truncLift d.degree (truncMap d.degree f))) = 0 :=
    coeff_eq_zero_of_mem_varsIdeal_pow (substAlgHom_mem_varsIdeal_pow hX0 hrem) d
      (Nat.lt_succ_self _)
  have hpoly : φAlg (truncLift d.degree (truncMap d.degree f)) =
      substAlgHom hsub (truncLift d.degree (truncMap d.degree f)) := by
    change φAlg (∑ e : TruncIdx σ d.degree, monomial e.1 (coeff e.1 f)) =
      substAlgHom hsub (∑ e : TruncIdx σ d.degree, monomial e.1 (coeff e.1 f))
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [show monomial e.1 (coeff e.1 f) = coeff e.1 f • monomial e.1 (1 : ℝ) by
        rw [← map_smul, smul_eq_mul, mul_one], map_smul, map_smul, hmon e.1]
  rw [← substAlgHom_apply hsub]
  change coeff d (φAlg f) = coeff d (substAlgHom hsub f)
  rw [show f = truncLift d.degree (truncMap d.degree f) +
      (f - truncLift d.degree (truncMap d.degree f)) by ring,
    map_add, map_add, map_add, map_add, hrem1, hrem2, add_zero, add_zero, hpoly]

private lemma formalExpMap_smul_add {σ : Type*} [Finite σ] {D : FormalVectorField σ ℝ}
    (hD : D ∈ FormalVectorField.vanishingSubmodule σ ℝ 1) (s t : ℝ) (f : MvPowerSeries σ ℝ) :
    formalExpMap ((s + t) • D) f = formalExpMap (t • D) (formalExpMap (s • D) f) := by
  have hsm : ∀ r : ℝ, r • D ∈ FormalVectorField.vanishingSubmodule σ ℝ 1 := fun r ↦
    ((FormalVectorField.vanishingSubmodule σ ℝ 1).restrictScalars ℝ).smul_mem r hD
  ext d; let _ := truncIdxFintype σ d.degree
  have h1 := congr_fun (truncMap_formalExpMap (hsm (s + t)) d.degree f) ⟨d, le_rfl⟩
  have h2 := congr_fun (truncMap_formalExpMap (hsm t) d.degree (formalExpMap (s • D) f)) ⟨d, le_rfl⟩
  change coeff d (formalExpMap ((s + t) • D) f) = _ at h1
  change coeff d (formalExpMap (t • D) (formalExpMap (s • D) f)) = _ at h2
  rw [truncDeriv_smul, show (s + t) • truncDeriv d.degree D = (t + s) • truncDeriv d.degree D by
    rw [add_comm], NormedSpace.exp_add_smul] at h1
  rw [truncMap_formalExpMap (hsm s) d.degree f, truncDeriv_smul, truncDeriv_smul] at h2
  exact h1.trans h2.symm

private lemma formalExpMap_zero {σ : Type*} [Finite σ] (f : MvPowerSeries σ ℝ) :
    formalExpMap (0 : FormalVectorField σ ℝ) f = f := by
  ext d; let _ := truncIdxFintype σ d.degree
  have h1 := congr_fun (truncMap_formalExpMap
    (FormalVectorField.vanishingSubmodule σ ℝ 1).zero_mem d.degree f) ⟨d, le_rfl⟩
  rw [show truncDeriv d.degree (0 : FormalVectorField σ ℝ) = 0 by ext v e; simp [truncDeriv],
    NormedSpace.exp_zero, clm_one_apply] at h1
  exact h1

private lemma isFormalCoordAuto_formalExpFun {σ : Type*} [Finite σ] {D : FormalVectorField σ ℝ}
    (hD : D ∈ FormalVectorField.vanishingSubmodule σ ℝ 1) :
    IsFormalCoordAuto (fun i ↦ formalExpMap D (X i)) := by
  have hneg := (FormalVectorField.vanishingSubmodule σ ℝ 1).neg_mem hD
  have h0 : ∀ E, E ∈ FormalVectorField.vanishingSubmodule σ ℝ 1 →
      ∀ i : σ, constantCoeff (formalExpMap E (X i)) = 0 := fun E hE i ↦ by
    rw [← coeff_zero_eq_constantCoeff]
    exact coeff_eq_zero_of_mem_varsIdeal_pow
      (formalExpMap_varsIdeal_pow hE (by rw [pow_one]; exact X_mem_varsIdeal i)) 0 (by simp)
  refine isFormalCoordAuto_iff.mpr ⟨h0 D hD, fun i ↦ formalExpMap (-D) (X i), h0 (-D) hneg, ?_, ?_⟩
  · funext i; rw [substComp_apply, ← formalExpMap_eq_subst hneg]
    have h := formalExpMap_smul_add hD 1 (-1) (X i)
    simp only [add_neg_cancel, zero_smul, one_smul, neg_one_smul, formalExpMap_zero] at h
    exact h.symm
  · funext i; rw [substComp_apply, ← formalExpMap_eq_subst hD]
    have h := formalExpMap_smul_add hD (-1) 1 (X i)
    simp only [neg_add_cancel, zero_smul, one_smul, neg_one_smul, formalExpMap_zero] at h
    exact h.symm

namespace CoordAuto

/-- The formal exponential map sending a formal vector field `D` vanishing at the origin to its
time-`1` formal flow `formalExp D : CoordAuto σ ℝ`, constructed via `NormedSpace.exp` on
finite-dimensional total-degree truncations. -/
noncomputable def formalExp {σ : Type*} [Fintype σ]
    (D : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl) : CoordAuto σ ℝ :=
  ⟨fun i ↦ formalExpMap D.1 (X i),
    isFormalCoordAuto_formalExpFun ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2)⟩

private lemma substAlgEquiv_formalExp_eq {σ : Type*} [Fintype σ]
    (D : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl) (f : MvPowerSeries σ ℝ) :
    CoordAuto.substAlgEquiv (formalExp D) f = formalExpMap D.1 f := by
  rw [CoordAuto.substAlgEquiv_apply]
  exact (formalExpMap_eq_subst
    ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2) f).symm

/-- Coefficientwise truncated-operator-exponential formula for
`CoordAuto.substAlgEquiv (formalExp D) f`. -/
theorem substAlgEquiv_formalExp {σ : Type*} [Fintype σ]
    (D : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl)
    (f : MvPowerSeries σ ℝ) (d : σ →₀ ℕ) :
    coeff d (CoordAuto.substAlgEquiv (formalExp D) f) =
      let _ := truncIdxFintype σ d.degree
      (NormedSpace.exp (truncDeriv d.degree D.1) (truncMap d.degree f)) ⟨d, le_rfl⟩ := by
  rw [substAlgEquiv_formalExp_eq]; rfl

/-- Coefficientwise truncated-operator-exponential formula for the `i`-th component of
`formalExp D`. -/
@[simp]
theorem formalExp_apply_coeff {σ : Type*} [Fintype σ]
    (D : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl)
    (i : σ) (d : σ →₀ ℕ) :
    coeff d (formalExp D i) =
      let _ := truncIdxFintype σ d.degree
      (NormedSpace.exp (truncDeriv d.degree D.1) (truncMap d.degree (X i))) ⟨d, le_rfl⟩ := by
  have hX : formalExp D i = CoordAuto.substAlgEquiv (formalExp D) (X i) := by
    rw [CoordAuto.substAlgEquiv_apply,
      subst_X (hasSubst_of_constantCoeff_zero (formalExp D).constantCoeff_apply)]
  rw [hX, substAlgEquiv_formalExp]

/-- The formal exponential of the zero vector field is the identity automorphism. -/
@[simp]
theorem formalExp_zero {σ : Type*} [Fintype σ] :
    formalExp (0 : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl) = 1 := by
  refine DFunLike.ext _ _ fun i ↦ ?_
  change formalExpMap (0 : FormalVectorField σ ℝ) (X i) = X i
  exact formalExpMap_zero (X i)

/-- One-parameter subgroup law for the formal exponential map. -/
theorem formalExp_smul_add {σ : Type*} [Fintype σ] (s t : ℝ)
    (D : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl) :
    formalExp ((s + t) • D) = formalExp (s • D) * formalExp (t • D) := by
  have hD := (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2
  refine DFunLike.ext _ _ fun i ↦ ?_
  rw [CoordAuto.coe_mul, substComp_apply]
  change formalExpMap ((s + t) • D.1) (X i) =
    subst (fun j ↦ formalExpMap (t • D.1) (X j)) (formalExpMap (s • D.1) (X i))
  have ht := ((FormalVectorField.vanishingSubmodule σ ℝ 1).restrictScalars ℝ).smul_mem t hD
  rw [← formalExpMap_eq_subst ht, formalExpMap_smul_add hD s t]

/-- Negating the vector field inverts its formal exponential. -/
@[simp]
theorem formalExp_neg {σ : Type*} [Fintype σ]
    (D : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl) :
    formalExp (-D) = (formalExp D)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h := formalExp_smul_add (-1) 1 D
  simp only [neg_add_cancel, zero_smul, neg_one_smul, one_smul, formalExp_zero] at h
  exact h.symm

/-- Conjugation equivariance of the formal exponential map:
`φ * formalExp D * φ⁻¹ = formalExp (pushforwardDeriv φ D)`. -/
theorem formalExp_conj {σ : Type*} [Fintype σ] (φ : CoordAuto σ ℝ)
    (D : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl) :
    φ * formalExp D * φ⁻¹ =
      formalExp ⟨CoordAuto.pushforwardDeriv φ D.1,
        (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mpr
          ((CoordAuto.pushforwardDeriv_mem_vanishingSubmodule φ le_rfl).mpr
            ((FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2))⟩ := by
  have hD := (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2
  have hDp := (CoordAuto.pushforwardDeriv_mem_vanishingSubmodule φ le_rfl).mpr hD
  have hconj : ∀ m : ℕ, let _ := truncIdxFintype σ m
      truncDeriv m (CoordAuto.pushforwardDeriv φ D.1) =
        truncAlgEquiv m φ * truncDeriv m D.1 * truncAlgEquiv m φ⁻¹ := fun m ↦ by
    let _ := truncIdxFintype σ m; ext v d
    have hv : v = truncMap m (truncLift m v) := (truncMap_truncLift m v).symm
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    rw [clm_mul_apply, clm_mul_apply, truncAlgEquiv_truncMap, truncDeriv_truncMap m hD,
      truncAlgEquiv_truncMap, truncDeriv_truncMap m hDp, CoordAuto.pushforwardDeriv_apply]
    have hinv : CoordAuto.algEquivHom φ⁻¹ = (CoordAuto.algEquivHom φ).symm := by
      rw [CoordAuto.algEquivHom_def, CoordAuto.algEquivHom_def, CoordAuto.substAlgEquiv_symm,
        inv_inv, AlgEquiv.symm_symm]
    rw [hinv]
  refine DFunLike.ext _ _ fun i ↦ ?_; ext d
  let _ := truncIdxFintype σ d.degree
  have hinter : (truncAlgEquiv d.degree φ).comp (truncDeriv d.degree D.1) =
      (truncDeriv d.degree (CoordAuto.pushforwardDeriv φ D.1)).comp
        (truncAlgEquiv d.degree φ) := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hconj d.degree,
      mul_assoc, ← truncAlgEquiv_mul, inv_mul_cancel, truncAlgEquiv_one, mul_one]
  have hexp : NormedSpace.exp (truncDeriv d.degree (CoordAuto.pushforwardDeriv φ D.1)) =
      truncAlgEquiv d.degree φ * NormedSpace.exp (truncDeriv d.degree D.1) *
        truncAlgEquiv d.degree φ⁻¹ := by
    have hc := clm_comp_exp_eq_exp_comp (truncAlgEquiv d.degree φ) (truncDeriv d.degree D.1)
      (truncDeriv d.degree (CoordAuto.pushforwardDeriv φ D.1)) hinter
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def] at hc
    calc NormedSpace.exp (truncDeriv d.degree (CoordAuto.pushforwardDeriv φ D.1))
        = NormedSpace.exp (truncDeriv d.degree (CoordAuto.pushforwardDeriv φ D.1)) *
            (truncAlgEquiv d.degree φ * truncAlgEquiv d.degree φ⁻¹) := by
          rw [← truncAlgEquiv_mul, mul_inv_cancel, truncAlgEquiv_one, mul_one]
      _ = (NormedSpace.exp (truncDeriv d.degree (CoordAuto.pushforwardDeriv φ D.1)) *
            truncAlgEquiv d.degree φ) * truncAlgEquiv d.degree φ⁻¹ := by rw [mul_assoc]
      _ = truncAlgEquiv d.degree φ * NormedSpace.exp (truncDeriv d.degree D.1) *
            truncAlgEquiv d.degree φ⁻¹ := by rw [← hc]
  have hL : truncMap d.degree ((φ * formalExp D * φ⁻¹) i) =
      (truncAlgEquiv d.degree φ * NormedSpace.exp (truncDeriv d.degree D.1) *
        truncAlgEquiv d.degree φ⁻¹) (truncMap d.degree (X i)) := by
    have hX : (φ * formalExp D * φ⁻¹) i =
        CoordAuto.substAlgEquiv (φ * formalExp D * φ⁻¹) (X i) := by
      rw [CoordAuto.substAlgEquiv_apply,
        subst_X (hasSubst_of_constantCoeff_zero (φ * formalExp D * φ⁻¹).constantCoeff_apply)]
    have h1 : CoordAuto.substAlgEquiv φ⁻¹ = CoordAuto.algEquivHom φ := by
      rw [CoordAuto.algEquivHom_def, CoordAuto.substAlgEquiv_symm]
    have h2 : CoordAuto.substAlgEquiv φ = CoordAuto.algEquivHom φ⁻¹ := by
      rw [CoordAuto.algEquivHom_def, CoordAuto.substAlgEquiv_symm, inv_inv]
    rw [hX, CoordAuto.substAlgEquiv_mul, CoordAuto.substAlgEquiv_mul, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply, clm_mul_apply, clm_mul_apply, h1, h2, ← truncAlgEquiv_truncMap,
      substAlgEquiv_formalExp_eq, truncMap_formalExpMap hD, ← truncAlgEquiv_truncMap]
  change coeff d ((φ * formalExp D * φ⁻¹) i) =
    (NormedSpace.exp (truncDeriv d.degree (CoordAuto.pushforwardDeriv φ D.1))
      (truncMap d.degree (X i))) ⟨d, le_rfl⟩
  exact congr_fun (hL.trans (congr_arg (fun T ↦ T (truncMap d.degree (X i))) hexp.symm)) ⟨d, le_rfl⟩

open scoped Matrix.Norms.Operator in
/-- The origin Jacobian matrix of `formalExp D` equals the matrix exponential of the linear part
`FormalVectorField.linearPart σ ℝ D`. -/
theorem jacobianHom_formalExp {σ : Type*} [Fintype σ] [DecidableEq σ]
    (D : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl) :
    (CoordAuto.jacobianHom (formalExp D) : Matrix σ σ ℝ) =
      NormedSpace.exp (FormalVectorField.linearPart σ ℝ D) := by
  have hD := (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2
  let _ := truncIdxFintype σ 1
  let A : Matrix σ σ ℝ := FormalVectorField.linearPart σ ℝ D
  let S : TruncPoly σ 1 →L[ℝ] (σ → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v j ↦ v ⟨Finsupp.single j 1, by rw [Finsupp.degree_single]⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L : Matrix σ σ ℝ →+* ((σ → ℝ) →L[ℝ] (σ → ℝ)) :=
    { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
      map_one' := by ext v i; simp
      map_mul' := fun M N ↦ by ext v i; simp [Matrix.mulVec_mulVec]
      map_zero' := by ext v i; simp
      map_add' := fun M N ↦ by ext v i; simp }
  have hLcont : Continuous L :=
    ({ toFun := L, map_add' := L.map_add
       map_smul' := fun r M ↦ by
         ext v i; change ((r • M) *ᵥ v) i = r * (M *ᵥ v) i
         simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] } :
      Matrix σ σ ℝ →ₗ[ℝ] _).continuous_of_finiteDimensional
  have hinter : S.comp (truncDeriv 1 D.1) = (L Aᵀ).comp S := by
    ext v j
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← truncMap_truncLift 1 v]
    rw [truncDeriv_truncMap 1 hD]
    change coeff (Finsupp.single j 1) (D.1 (∑ e : TruncIdx σ 1, monomial e.1 (v e))) =
      (Aᵀ *ᵥ fun k ↦ v ⟨Finsupp.single k 1, by rw [Finsupp.degree_single]⟩) j
    rw [map_sum, map_sum, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_filter_of_ne (p := fun e : TruncIdx σ 1 ↦ e.1.degree = 1) fun e _ hne ↦ by
      by_contra h1
      have h0 : e.1 = 0 := (Finsupp.degree_eq_zero_iff e.1).mp (by have := e.2; omega)
      have hmon0 : monomial (0 : σ →₀ ℕ) (v e) = algebraMap ℝ (MvPowerSeries σ ℝ) (v e) := by
        ext c; change coeff c (monomial 0 (v e)) = coeff c (C (v e)); simp [coeff_C]
      exact hne (by rw [h0, hmon0, Derivation.map_algebraMap, map_zero])]
    refine (Finset.sum_nbij (fun k : σ ↦ (⟨Finsupp.single k 1, by rw [Finsupp.degree_single]⟩ :
        TruncIdx σ 1))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finsupp.degree_single k 1⟩)
      (fun k₁ _ k₂ _ h ↦ (Finsupp.single_left_inj one_ne_zero).mp (congr_arg Subtype.val h))
      (fun e he ↦ by
        obtain ⟨k, hk⟩ := eq_single_one_of_degree_one (Finset.mem_filter.mp
          (Finset.mem_coe.mp he)).2
        exact ⟨k, Finset.mem_univ _, Subtype.ext hk.symm⟩)
      (fun k _ ↦ by
        rw [show monomial (Finsupp.single k 1) (v ⟨Finsupp.single k 1, _⟩) =
            v ⟨Finsupp.single k 1, _⟩ • (X k : MvPowerSeries σ ℝ) by
          change monomial _ _ = _ • monomial _ _; rw [← map_smul, smul_eq_mul, mul_one],
          D.1.map_smul, map_smul, smul_eq_mul, Matrix.transpose_apply,
          show A k j = coeff (Finsupp.single j 1) (D.1 (X k)) from
            FormalVectorField.linearPart_apply σ ℝ D k j, mul_comm])).symm
  have hexp := clm_comp_exp_eq_exp_comp S (truncDeriv 1 D.1) (L Aᵀ) hinter
  have hmap : NormedSpace.exp (L Aᵀ) = L (NormedSpace.exp Aᵀ) :=
    (NormedSpace.map_exp L hLcont Aᵀ).symm
  ext i j
  rw [CoordAuto.jacobianHom_apply, originJacobian_eq_coeff_single]
  have h1 := congr_fun (truncMap_formalExpMap hD 1 (X i))
    ⟨Finsupp.single j 1, by rw [Finsupp.degree_single]⟩
  have h2 := congr_fun (congr_arg (fun T ↦ T (truncMap 1 (X i))) hexp) j
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hmap] at h2
  change coeff (Finsupp.single j 1) (formalExpMap D.1 (X i)) = _
  change (truncMap 1 (formalExpMap D.1 (X i)))
    ⟨Finsupp.single j 1, by rw [Finsupp.degree_single]⟩ = _
  rw [h1]
  change S (NormedSpace.exp (truncDeriv 1 D.1) (truncMap 1 (X i))) j = _
  rw [h2]
  have hSX : S (truncMap 1 (X i)) = Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) := by
    funext k
    change coeff (Finsupp.single k 1) (X i : MvPowerSeries σ ℝ) =
      Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) k
    rw [coeff_X, Pi.single_apply]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, Finsupp.single_left_inj one_ne_zero]
  change (NormedSpace.exp Aᵀ *ᵥ S (truncMap 1 (X i))) j = NormedSpace.exp A i j
  rw [hSX, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.exp_transpose, Matrix.transpose_apply]

/-- The origin Jacobian determinant of `formalExp D` is strictly positive. -/
theorem det_jacobianHom_formalExp_pos {σ : Type*} [Fintype σ] [DecidableEq σ]
    (D : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl) :
    0 < (CoordAuto.jacobianHom (formalExp D) : Matrix σ σ ℝ).det := by
  rw [jacobianHom_formalExp, Matrix.det_exp, ← Real.exp_eq_exp_ℝ]; exact Real.exp_pos _

/-- The formal exponential map is diffeologically smooth. -/
theorem dSmooth_formalExp {σ : Type*} [Fintype σ] :
    @Diffeology.DSmooth _ _ (FormalVectorField.vanishingDiffeology σ 1 le_rfl)
      (CoordAuto.instDiffeologicalSpace σ) (formalExp (σ := σ)) := by
  classical
  let _ : DiffeologicalSpace (FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl) :=
    FormalVectorField.vanishingDiffeology σ 1 le_rfl
  rw [Diffeology.dSmooth_iff]; intro n p hp
  rw [FormalVectorField.isPlot_vanishingDiffeology_iff] at hp
  rw [CoordAuto.isPlot_iff]; intro i d
  let m := d.degree; let _ := truncIdxFintype σ m
  have hderiv : ContDiff ℝ ∞ (fun u ↦ truncDeriv m (p u).1) := by
    rw [contDiff_clm_apply_iff]; intro v; rw [contDiff_pi]; intro e
    rw [show (fun u ↦ truncDeriv m (p u).1 v e) =
        fun u ↦ ∑ j : σ, coeff e.1 (pderiv j (truncLift m v) * (p u).1 (X j)) from funext fun u ↦ by
      change coeff e.1 ((p u).1 (truncLift m v)) = _
      rw [derivation_apply_eq_sum_pderiv_smul, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul]]
    exact ContDiff.sum fun j _ ↦
      CoordAuto.contDiff_coeff_mul (fun _ ↦ contDiff_const) (hp j) e.1
  have hexp : ContDiff ℝ ∞ (fun u ↦ NormedSpace.exp (truncDeriv m (p u).1)) :=
    (NormedSpace.contDiff_exp ℝ).comp hderiv
  let evalCLM : (TruncPoly σ m →L[ℝ] TruncPoly σ m) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj ⟨d, le_rfl⟩).comp
      (ContinuousLinearMap.apply ℝ (TruncPoly σ m) (truncMap m (X i)))
  exact evalCLM.contDiff.comp hexp

/-- If `D` vanishes to order at least `k ≥ 2`, then `formalExp D` lies in the `(k - 1)`-th
congruence subgroup of `CoordAuto σ ℝ`. -/
theorem formalExp_mem_congruenceSubgroup {σ : Type*} [Fintype σ] {k : ℕ} (hk : 2 ≤ k)
    {D : FormalVectorField.vanishingLieSubalgebra σ ℝ 1 le_rfl}
    (hD : D.1 ∈ FormalVectorField.vanishingSubmodule σ ℝ k) :
    formalExp D ∈ CoordAuto.congruenceSubgroup σ ℝ (k - 1) := by
  classical
  have hD1 := (FormalVectorField.mem_vanishingLieSubalgebra_iff _ ℝ).mp D.2
  rw [CoordAuto.mem_congruenceSubgroup_iff_of_pos (by omega)]
  funext i; ext d; rw [coeff_truncTotalFamily]
  by_cases hd : d.degree ≤ k - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h]
    let m := k - 1; let _ := truncIdxFintype σ m
    have hpow : ∀ n : ℕ, ((truncDeriv m D.1) ^ (n + 1)) (truncMap m (X i)) = 0 := fun n ↦ by
      have hiter : ∀ r : ℕ, ((truncDeriv m D.1) ^ (r + 1)) (truncMap m (X i)) =
          truncMap m (((D.1.toLinearMap) ^ (r + 1)) (X i)) ∧
          ((D.1.toLinearMap) ^ (r + 1)) (X i) ∈ varsIdeal σ ℝ ^ k := fun r ↦ by
        induction r with
        | zero =>
          simp only [Nat.zero_add, pow_one]
          refine ⟨truncDeriv_truncMap m hD1 (X i), ?_⟩
          rw [mem_varsIdeal_pow_iff]; exact (FormalVectorField.mem_vanishingSubmodule_iff).mp hD i
        | succ r ih =>
          refine ⟨by
            rw [pow_succ', clm_mul_apply, ih.1, truncDeriv_truncMap m hD1]
            symm; rw [pow_succ' D.1.toLinearMap, mul_apply_eq_comp]; rfl, ?_⟩
          rw [pow_succ' D.1.toLinearMap, mul_apply_eq_comp]
          exact Ideal.pow_le_pow_right (by omega : k ≤ k + k - 1)
            (FormalVectorField.vanishingSubmodule_apply_mem_varsIdeal_pow hD ih.2)
      rw [(hiter n).1]
      exact truncMap_eq_zero_of_mem
        (by simpa only [m, Nat.sub_add_cancel (by omega : 1 ≤ k)] using (hiter n).2)
    have hsum : HasSum
        (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((truncDeriv m D.1) ^ n) (truncMap m (X i)))
        (NormedSpace.exp (truncDeriv m D.1) (truncMap m (X i))) := by
      simpa only [ContinuousLinearMap.apply_apply, smul_apply] using
        (ContinuousLinearMap.apply ℝ (TruncPoly σ m) (truncMap m (X i))).hasSum
          (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (truncDeriv m D.1))
    have hfin : HasSum
        (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((truncDeriv m D.1) ^ n) (truncMap m (X i)))
        (∑ n ∈ Finset.range 1,
          (n.factorial : ℝ)⁻¹ • ((truncDeriv m D.1) ^ n) (truncMap m (X i))) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
        rw [hpow r, smul_zero]
    have htr := congr_fun (truncMap_formalExpMap hD1 m (X i)) ⟨d, hd⟩
    rw [hsum.unique hfin, Finset.sum_range_one] at htr
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, clm_one_apply] at htr
    exact htr
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd, coeff_X]
    exact (ite_eq_right_iff.mpr fun h0 ↦
      absurd (by rw [h0, Finsupp.degree_single]; omega : d.degree ≤ k - 1) hd).symm

end CoordAuto

end FormalExp

end MvPowerSeries
