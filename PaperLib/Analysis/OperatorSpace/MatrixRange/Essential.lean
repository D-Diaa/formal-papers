module

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.CStarAlgebra.DiagonalCalkin
public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import PaperLib.Analysis.OperatorSpace.BilateralShift
public import PaperLib.Analysis.OperatorSpace.MatrixRange.Basic
public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder
public import TauCeti.Analysis.CStarAlgebra.Quotient

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.CStarAlgebra.State.Space

/-!
# Essential Matrix Range and Li–Paulsen–Poon Theorem 2.2

This module defines the essential matrix range on `Ell2 →L[ℂ] Ell2` and proves the Calkin
identification and compact-perturbation intersection theorem of Li–Paulsen–Poon (2019) under
standard Lean axioms:

1. **Essential Matrix States and Essential Matrix Range**:
   `CStarAlgebra.IsEssentialMatrixState`, `CStarAlgebra.essentialMatrixRangeLevel`, and
   `CStarAlgebra.essentialMatrixRange`.
2. **Calkin Quotient Identification**:
   `CStarAlgebra.essentialMatrixRange_eq_matrixRange_calkin`.
3. **Li–Paulsen–Poon Theorem 2.2**:
   `CStarAlgebra.essentialMatrixRange_eq_iInter_compact`, identifying the essential matrix range
   with the intersection of `matrixRange (x + j) n` over all compact perturbations `j`.

## Main declarations

- `CStarAlgebra.IsEssentialMatrixState`, `CStarAlgebra.essentialMatrixRangeLevel`,
  `CStarAlgebra.essentialMatrixRange`.
- `CStarAlgebra.essentialMatrixRange_eq_matrixRange_calkin`,
  `CStarAlgebra.essentialMatrixRange_eq_iInter_compact`.

## Source correspondence

- Li–Paulsen–Poon (2019), Theorem 2.2 (`essentialMatrixRange_eq_iInter_compact`).
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace

private def cstarMatrixMapHomMR {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (k : ℕ) (f : A →⋆ₙₐ[ℂ] B) :
    CStarMatrix (Fin k) (Fin k) A →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) B where
  toFun M := M.map f
  map_zero' := by ext i j; simp
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  map_mul' _ _ := by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_star' _ := by ext i j; simp [CStarMatrix.star_apply, map_star]

private lemma clusterPt_eq_of_eventually_eq_mr {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {f : α → β} {c c₀ : β}
    (hcl : ClusterPt c (Filter.map f l)) (hev : ∀ᶠ a in l, f a = c₀) : c = c₀ :=
  have ht : Filter.Tendsto id (Filter.map f l) (𝓝 c₀) :=
    tendsto_const_nhds.congr' (Filter.eventually_map.mpr (hev.mono fun _ h ↦ h.symm))
  tendsto_nhds_unique' hcl (Filter.tendsto_id.mono_left inf_le_left) (ht.mono_left inf_le_right)


private lemma properSpace_cstarMatrix_complex (n : ℕ) :
    ProperSpace (CStarMatrix (Fin n) (Fin n) ℂ) := by
  have : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
    Module.Finite.equiv (CStarMatrix.ofMatrixₗ (R := ℂ) (m := Fin n) (n := Fin n) (A := ℂ))
  exact FiniteDimensional.proper ℂ _


namespace CStarAlgebra

/-! ### Section 2: Essential Matrix Range and Li–Paulsen–Poon Theorem 2.2 -/

section EssentialMatrixRange

/-- A `ℂ`-linear map `φ : cstarGen (opSysOfTuple x) →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ` is an
essential matrix state for `x : Fin d → (Ell2 →L[ℂ] Ell2)` if it is UCP and vanishes on all
compact operators belonging to `cstarGen (opSysOfTuple x)`. -/
def IsEssentialMatrixState {d n : ℕ} (x : Fin d → (Ell2 →L[ℂ] Ell2))
    (φ : StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)) →ₗ[ℂ]
      CStarMatrix (Fin n) (Fin n) ℂ) : Prop :=
  φ 1 = 1 ∧
    (∀ (k : ℕ)
      (M : CStarMatrix (Fin k) (Fin k)
        (StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)))),
      0 ≤ M → 0 ≤ M.map φ) ∧
    ∀ T : StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)),
      IsCompactOperator (T : Ell2 →L[ℂ] Ell2) → φ T = 0

/-- Definitional unfolding of `CStarAlgebra.IsEssentialMatrixState`. -/
theorem isEssentialMatrixState_def {d n : ℕ} (x : Fin d → (Ell2 →L[ℂ] Ell2))
    (φ : StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)) →ₗ[ℂ]
      CStarMatrix (Fin n) (Fin n) ℂ) :
    IsEssentialMatrixState x φ ↔
      φ 1 = 1 ∧
      (∀ (k : ℕ)
        (M : CStarMatrix (Fin k) (Fin k)
          (StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)))),
        0 ≤ M → 0 ≤ M.map φ) ∧
      ∀ T : StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)),
        IsCompactOperator (T : Ell2 →L[ℂ] Ell2) → φ T = 0 := Iff.rfl

/-- Characterization of `CStarAlgebra.IsEssentialMatrixState`. -/
@[simp, grind =] theorem isEssentialMatrixState_iff {d n : ℕ} (x : Fin d → (Ell2 →L[ℂ] Ell2))
    (φ : StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)) →ₗ[ℂ]
      CStarMatrix (Fin n) (Fin n) ℂ) :
    IsEssentialMatrixState x φ ↔
      φ 1 = 1 ∧
      (∀ (k : ℕ)
        (M : CStarMatrix (Fin k) (Fin k)
          (StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)))),
        0 ≤ M → 0 ≤ M.map φ) ∧
      ∀ T : StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)),
        IsCompactOperator (T : Ell2 →L[ℂ] Ell2) → φ T = 0 := Iff.rfl

/-- The `n`-th level of the essential matrix range of `x : Fin d → (Ell2 →L[ℂ] Ell2)`. -/
def essentialMatrixRangeLevel (n : ℕ) {d : ℕ} (x : Fin d → (Ell2 →L[ℂ] Ell2)) :
    Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ) :=
  {a | ∃ φ : StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)) →ₗ[ℂ]
      CStarMatrix (Fin n) (Fin n) ℂ,
    IsEssentialMatrixState x φ ∧
    ∀ i : Fin d, φ ⟨x i, StarSubalgebra.subset_cstarGen _
      (Submodule.apply_mem_opSysOfTuple x i)⟩ = a i}

/-- Definitional unfolding of `CStarAlgebra.essentialMatrixRangeLevel`. -/
theorem essentialMatrixRangeLevel_def (n : ℕ) {d : ℕ} (x : Fin d → (Ell2 →L[ℂ] Ell2)) :
    essentialMatrixRangeLevel n x =
      {a | ∃ φ : StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)) →ₗ[ℂ]
          CStarMatrix (Fin n) (Fin n) ℂ,
        IsEssentialMatrixState x φ ∧
        ∀ i : Fin d, φ ⟨x i, StarSubalgebra.subset_cstarGen _
          (Submodule.apply_mem_opSysOfTuple x i)⟩ = a i} := rfl

/-- Membership characterization for `CStarAlgebra.essentialMatrixRangeLevel`. -/
@[simp, grind =] theorem mem_essentialMatrixRangeLevel_iff {n d : ℕ}
    {x : Fin d → (Ell2 →L[ℂ] Ell2)} {a : Fin d → CStarMatrix (Fin n) (Fin n) ℂ} :
    a ∈ essentialMatrixRangeLevel n x ↔
      ∃ φ : StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)) →ₗ[ℂ]
          CStarMatrix (Fin n) (Fin n) ℂ,
        IsEssentialMatrixState x φ ∧
        ∀ i : Fin d, φ ⟨x i, StarSubalgebra.subset_cstarGen _
          (Submodule.apply_mem_opSysOfTuple x i)⟩ = a i := Iff.rfl

/-- The essential matrix range of `x : Fin d → (Ell2 →L[ℂ] Ell2)`, indexed by `n : ℕ`. -/
def essentialMatrixRange {d : ℕ} (x : Fin d → (Ell2 →L[ℂ] Ell2)) :
    (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ) :=
  fun n ↦ essentialMatrixRangeLevel n x

/-- Definitional unfolding of `CStarAlgebra.essentialMatrixRange`. -/
theorem essentialMatrixRange_def {d : ℕ} (x : Fin d → (Ell2 →L[ℂ] Ell2)) (n : ℕ) :
    essentialMatrixRange x n = essentialMatrixRangeLevel n x := rfl

/-- Membership characterization for `CStarAlgebra.essentialMatrixRange`. -/
@[simp, grind =] theorem mem_essentialMatrixRange_iff {d n : ℕ} {x : Fin d → (Ell2 →L[ℂ] Ell2)}
    {a : Fin d → CStarMatrix (Fin n) (Fin n) ℂ} :
    a ∈ essentialMatrixRange x n ↔
      ∃ φ : StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2)) →ₗ[ℂ]
          CStarMatrix (Fin n) (Fin n) ℂ,
        IsEssentialMatrixState x φ ∧
        ∀ i : Fin d, φ ⟨x i, StarSubalgebra.subset_cstarGen _
          (Submodule.apply_mem_opSysOfTuple x i)⟩ = a i := Iff.rfl

private def ell2TruncProj (k : ℕ) : Ell2 →L[ℂ] Ell2 :=
  diagEll2Hom (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun m : ℕ ↦ if m < k then (1 : ℂ) else 0) 1 fun m ↦ by
      by_cases hm : m < k <;> simp [hm])

private lemma ell2TruncProj_apply (k : ℕ) (v : Ell2) (m : ℕ) :
    ell2TruncProj k v m = if m < k then v m else 0 := by
  rw [ell2TruncProj, diagEll2Hom_apply]
  change (if m < k then (1 : ℂ) else 0) * v m = _
  by_cases hm : m < k <;> simp [hm]

private lemma ell2TruncProj_star (k : ℕ) : star (ell2TruncProj k) = ell2TruncProj k := by
  rw [ell2TruncProj, ← map_star]
  congr 1; ext m
  change star (if m < k then (1 : ℂ) else 0) = if m < k then (1 : ℂ) else 0
  by_cases hm : m < k <;> simp [hm]

private lemma ell2TruncProj_mul_self (k : ℕ) :
    ell2TruncProj k * ell2TruncProj k = ell2TruncProj k := by
  rw [ell2TruncProj, ← map_mul]
  congr 1; ext m
  change (if m < k then (1 : ℂ) else 0) * (if m < k then (1 : ℂ) else 0) =
    if m < k then (1 : ℂ) else 0
  by_cases hm : m < k <;> simp [hm]

private lemma ell2TruncProj_mul_of_le {k m : ℕ} (hkm : m ≤ k) :
    ell2TruncProj k * ell2TruncProj m = ell2TruncProj m := by
  ext v r
  simp only [mul_apply_eq_comp, ell2TruncProj_apply]
  by_cases hr : r < m
  · have hrk : r < k := lt_of_lt_of_le hr hkm; simp [hr, hrk]
  · simp [hr]

private lemma one_sub_ell2TruncProj_mul_of_le {k m : ℕ} (hkm : m ≤ k) :
    (1 - ell2TruncProj k) * ell2TruncProj m = 0 := by
  rw [sub_mul, one_mul, ell2TruncProj_mul_of_le hkm, sub_self]

private lemma isCompactOperator_ell2TruncProj (k : ℕ) : IsCompactOperator (ell2TruncProj k) := by
  rw [ell2TruncProj, isCompactOperator_diagEll2Hom_iff, mem_c0TwoSidedIdeal_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with m hm
  change (0 : ℂ) = if m < k then (1 : ℂ) else 0
  simp [not_lt.mpr hm]

private lemma ell2TruncProj_tendsto_self (v : Ell2) :
    Tendsto (fun k : ℕ ↦ ell2TruncProj k v) atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hsum : Summable (fun m : ℕ ↦ ‖v m‖ ^ (2 : ℝ)) := by
    simpa [Memℓp, ENNReal.toReal_ofNat] using lp.memℓp v
  have hdiff : Tendsto (fun k : ℕ ↦ ∑' m, ‖v m‖ ^ (2 : ℝ) - ∑ m ∈ Finset.range k, ‖v m‖ ^ (2 : ℝ))
      atTop (𝓝 0) := by
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' m : ℕ, ‖v m‖ ^ (2 : ℝ))).sub hsum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdiff) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hnorm_sq : ‖ell2TruncProj k v - v‖ ^ 2 =
      ∑' m : ℕ, ‖(ell2TruncProj k v - v) m‖ ^ (2 : ℝ) := by
    have hp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (ell2TruncProj k v - v)
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hp
  have hcoord (m : ℕ) : ‖(ell2TruncProj k v - v) m‖ ^ (2 : ℝ) =
      if m < k then 0 else ‖v m‖ ^ (2 : ℝ) := by
    rw [lp.coeFn_sub, Pi.sub_apply, ell2TruncProj_apply]
    by_cases hm : m < k <;> simp [hm]
  have htsum_eq : (∑' m : ℕ, ‖(ell2TruncProj k v - v) m‖ ^ (2 : ℝ)) =
      ∑' m, ‖v m‖ ^ (2 : ℝ) - ∑ m ∈ Finset.range k, ‖v m‖ ^ (2 : ℝ) := by
    have hsplit := hsum.sum_add_tsum_nat_add k
    have h0 : ∑' m : ℕ, ‖(ell2TruncProj k v - v) m‖ ^ (2 : ℝ) =
        ∑' m : ℕ, ‖v (m + k)‖ ^ (2 : ℝ) := by
      have hsumm : Summable (fun m : ℕ ↦ ‖(ell2TruncProj k v - v) m‖ ^ (2 : ℝ)) := by
        simpa [Memℓp, ENNReal.toReal_ofNat] using lp.memℓp (ell2TruncProj k v - v)
      rw [← hsumm.sum_add_tsum_nat_add k]
      have hfirst : ∑ m ∈ Finset.range k, ‖(ell2TruncProj k v - v) m‖ ^ (2 : ℝ) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by rw [hcoord, ite_eq_left (Finset.mem_range.mp hm)]
      rw [hfirst, zero_add]
      exact tsum_congr fun m ↦ by rw [hcoord, ite_eq_right (by omega)]
    rw [h0]; linarith
  have hlt : ‖ell2TruncProj k v - v‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq, htsum_eq]
    have hNk := hN k hk
    rw [Real.dist_eq, sub_zero] at hNk
    exact (le_abs_self _).trans_lt hNk
  nlinarith [norm_nonneg (ell2TruncProj k v - v)]

private lemma ell2TruncProj_comp_hasFiniteRange_tendsto {R : Ell2 →L[ℂ] Ell2}
    (hR : (R : Ell2 →ₗ[ℂ] Ell2).HasFiniteRange) :
    Tendsto (fun k : ℕ ↦ ell2TruncProj k * R) atTop (𝓝 R) := by
  let W : Submodule ℂ Ell2 := LinearMap.range (R : Ell2 →ₗ[ℂ] Ell2)
  have hW_fd : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional W).mp hR
  let b := stdOrthonormalBasis ℂ W
  have hrep (v : Ell2) : R v = ∑ i, ⟪(b i : Ell2), R v⟫_ℂ • (b i : Ell2) := by
    have hmem : R v ∈ W := ⟨v, rfl⟩
    have hc := congrArg Subtype.val (b.sum_repr' ⟨R v, hmem⟩).symm
    simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_inner] using hc
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ W) with hm | hm
  · refine ⟨0, fun k _ ↦ ?_⟩
    have hR0 : R = 0 := by
      ext v; rw [hrep v]
      have : IsEmpty (Fin (Module.finrank ℂ W)) := by rw [hm]; infer_instance
      simp
    simp [hR0, hε]
  · have hbound (i : Fin (Module.finrank ℂ W)) :
        ∀ᶠ k in atTop, ‖ell2TruncProj k (b i : Ell2) - (b i : Ell2)‖ <
          ε / ((Module.finrank ℂ W : ℝ) * (‖R‖ + 1)) := by
      have hpos : 0 < ε / ((Module.finrank ℂ W : ℝ) * (‖R‖ + 1)) := by positivity
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (ell2TruncProj_tendsto_self (b i : Ell2))) _ hpos
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      simpa [dist_eq_norm] using hN k hk
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hbound)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖ell2TruncProj k * R - R‖ ≤
        (Module.finrank ℂ W : ℝ) * (ε / ((Module.finrank ℂ W : ℝ) * (‖R‖ + 1))) * ‖R‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hv : (ell2TruncProj k * R - R) v =
          ∑ i : Fin (Module.finrank ℂ W),
            ⟪(b i : Ell2), R v⟫_ℂ • (ell2TruncProj k (b i : Ell2) - (b i : Ell2)) := by
        simp only [sub_apply, mul_apply_eq_comp]
        conv_lhs => rw [hrep v]
        simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
      rw [hv]
      calc ‖∑ i : Fin (Module.finrank ℂ W),
              ⟪(b i : Ell2), R v⟫_ℂ • (ell2TruncProj k (b i : Ell2) - (b i : Ell2))‖
        _ ≤ ∑ i : Fin (Module.finrank ℂ W),
              ‖⟪(b i : Ell2), R v⟫_ℂ • (ell2TruncProj k (b i : Ell2) - (b i : Ell2))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i : Fin (Module.finrank ℂ W),
              (‖R‖ * ‖v‖) * (ε / ((Module.finrank ℂ W : ℝ) * (‖R‖ + 1))) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul]
            have hbi : ‖(b i : Ell2)‖ = 1 := by rw [Submodule.norm_coe, b.orthonormal.1 i]
            have h1 : ‖⟪(b i : Ell2), R v⟫_ℂ‖ ≤ ‖R‖ * ‖v‖ := by
              calc ‖⟪(b i : Ell2), R v⟫_ℂ‖ ≤ ‖(b i : Ell2)‖ * ‖R v‖ := norm_inner_le_norm _ _
                _ = ‖R v‖ := by rw [hbi, one_mul]
                _ ≤ ‖R‖ * ‖v‖ := R.le_opNorm v
            exact mul_le_mul h1 (hN k hk i).le (norm_nonneg _) (by positivity)
        _ = (Module.finrank ℂ W : ℝ) *
              (ε / ((Module.finrank ℂ W : ℝ) * (‖R‖ + 1))) * ‖R‖ * ‖v‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hlt : (Module.finrank ℂ W : ℝ) *
        (ε / ((Module.finrank ℂ W : ℝ) * (‖R‖ + 1))) * ‖R‖ < ε := by
      have hm_ne : (Module.finrank ℂ W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hden : (0 : ℝ) < ‖R‖ + 1 := by positivity
      have hsimp : (Module.finrank ℂ W : ℝ) * (ε / ((Module.finrank ℂ W : ℝ) * (‖R‖ + 1))) * ‖R‖ =
          ε * (‖R‖ / (‖R‖ + 1)) := by field_simp [hm_ne]
      rw [hsimp]
      have hfrac : ‖R‖ / (‖R‖ + 1) < 1 := (div_lt_one hden).mpr (by linarith)
      nlinarith
    exact hle.trans_lt hlt

private lemma cstar_quotient_lift_cp {B C : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (πB : B →⋆ₐ[ℂ] C) {n : ℕ}
    (φ : B →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)
    (hφ1 : φ 1 = 1)
    (hφcp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) B), 0 ≤ M → 0 ≤ M.map φ)
    (hker : ∀ b : B, πB b = 0 → φ b = 0) :
    ∃ Ψ : C →CP CStarMatrix (Fin n) (Fin n) ℂ,
      Ψ 1 = 1 ∧ ∀ b : B, Ψ (πB b) = φ b := by
  let R : StarSubalgebra ℂ C := πB.range
  have : IsClosed (R : Set C) := πB.isClosed_range
  let _ : CStarAlgebra R := StarSubalgebra.cstarAlgebra R
  let _ : PartialOrder R := Subtype.partialOrder _
  let _ : StarOrderedRing R := _root_.Subtype.starOrderedRing (𝕜 := ℂ) R
  let S : Submodule ℂ C := R.toSubmodule
  have hS : PaperLib.Submodule.IsOperatorSystem S := ⟨R.one_mem, fun _ h ↦ R.star_mem' h⟩
  have hmemS (b : B) : πB b ∈ S := ⟨b, rfl⟩
  let ψVal (q : S) : CStarMatrix (Fin n) (Fin n) ℂ := φ (Classical.choose q.2)
  have hψVal_eq (b : B) (hq : πB b ∈ S) : ψVal ⟨πB b, hq⟩ = φ b := by
    set b₀ := Classical.choose hq
    have hb₀ : πB b₀ = πB b := Classical.choose_spec hq
    have h0 : φ (b₀ - b) = 0 := hker (b₀ - b) (by rw [map_sub, hb₀, sub_self])
    rw [map_sub, sub_eq_zero] at h0; exact h0
  let ψ : S →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun := ψVal
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨b₁, hb₁⟩ := q₁.2; obtain ⟨b₂, hb₂⟩ := q₂.2
        have hq₁ : q₁ = ⟨πB b₁, hmemS b₁⟩ := Subtype.ext hb₁.symm
        have hq₂ : q₂ = ⟨πB b₂, hmemS b₂⟩ := Subtype.ext hb₂.symm
        have hq₁₂ : q₁ + q₂ = ⟨πB (b₁ + b₂), hmemS (b₁ + b₂)⟩ :=
          Subtype.ext ((Submodule.coe_add q₁ q₂).trans
            ((congrArg₂ (· + ·) hb₁.symm hb₂.symm).trans (map_add πB b₁ b₂).symm))
        rw [hq₁₂, hψVal_eq (b₁ + b₂) (hmemS (b₁ + b₂)), hq₁, hq₂,
          hψVal_eq b₁ (hmemS b₁), hψVal_eq b₂ (hmemS b₂), map_add]
      map_smul' := fun c q ↦ by
        obtain ⟨b, hb⟩ := q.2
        have hq : q = ⟨πB b, hmemS b⟩ := Subtype.ext hb.symm
        have hcq : c • q = ⟨πB (c • b), hmemS (c • b)⟩ :=
          Subtype.ext ((Submodule.coe_smul c q).trans
            ((congrArg (c • ·) hb.symm).trans (map_smul πB c b).symm))
        rw [hcq, hψVal_eq (c • b) (hmemS (c • b)), hq, hψVal_eq b (hmemS b), map_smul,
          RingHom.id_apply] }
  have hψ1 : ψ ⟨1, hS.one_mem⟩ = 1 := by
    have h1 : (⟨1, hS.one_mem⟩ : S) = ⟨πB 1, hmemS 1⟩ := Subtype.ext (map_one πB).symm
    rw [h1]; exact (hψVal_eq 1 (hmemS 1)).trans hφ1
  have hψ_cp : PaperLib.Submodule.IsCompletelyPositiveOn S ψ := by
    intro k M hM
    let M' : CStarMatrix (Fin k) (Fin k) R :=
      CStarMatrix.ofMatrix (Matrix.of fun p q ↦ ⟨(M p q : C), (M p q).2⟩)
    have hM'_nn : 0 ≤ M' := by
      let fk := cstarMatrixMapHomMR k R.subtype.toNonUnitalStarAlgHom
      have hfk : Function.Injective fk := fun _ _ h ↦ by
        ext i j; exact congrArg (fun Z : CStarMatrix (Fin k) (Fin k) C ↦ Z i j) h
      have hle := (NonUnitalStarAlgHom.map_le_map_iff fk hfk (x := 0) (y := M')).symm
      rw [map_zero] at hle
      exact hle.mpr (by rwa [show fk M' = M.map S.subtype from by ext i j; rfl])
    obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM'_nn
    let Z : CStarMatrix (Fin k) (Fin k) B :=
      CStarMatrix.ofMatrix (Matrix.of fun p q ↦ Classical.choose (Y p q).2)
    have hZ_map (p q : Fin k) : πB (Z p q) = (Y p q : C) := Classical.choose_spec (Y p q).2
    have hZZ_map (p q : Fin k) : πB ((star Z * Z) p q) = (M p q : C) := by
      have hM_pq : R.subtype (M' p q) = R.subtype ((star Y * Y) p q) :=
        congrArg (fun W : CStarMatrix (Fin k) (Fin k) R ↦ R.subtype (W p q)) hY
      change (M p q : C) = R.subtype ((star Y * Y) p q) at hM_pq
      rw [hM_pq, CStarMatrix.mul_apply, CStarMatrix.mul_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, map_mul, CStarMatrix.star_apply, CStarMatrix.star_apply, map_star, map_star,
        hZ_map, hZ_map]
      rfl
    have hmap_eq : M.map ψ = (star Z * Z).map φ := by
      ext p q r s
      have hMq : M p q = ⟨πB ((star Z * Z) p q), hmemS ((star Z * Z) p q)⟩ :=
        Subtype.ext (hZZ_map p q).symm
      have hval : ψ (M p q) = φ ((star Z * Z) p q) := by
        rw [hMq]; exact hψVal_eq ((star Z * Z) p q) (hmemS ((star Z * Z) p q))
      exact congrArg (fun W : CStarMatrix (Fin n) (Fin n) ℂ ↦ W r s) hval
    rw [hmap_eq]
    exact hφcp k (star Z * Z) (star_mul_self_nonneg Z)
  obtain ⟨Ψ, hΨ_ext⟩ := PaperLib.Submodule.exists_cp_extension_cstarMatrix S hS n ψ hψ_cp
  exact ⟨Ψ, (hΨ_ext ⟨1, hS.one_mem⟩).trans hψ1, fun b ↦
    (hΨ_ext ⟨πB b, hmemS b⟩).trans (hψVal_eq b (hmemS b))⟩

/-- **Calkin identification of the essential matrix range**: for any `x : Fin d → (Ell2 →L[ℂ] Ell2)`
and `n : ℕ`, `essentialMatrixRange x n = matrixRange (fun i ↦ calkinStarAlgHom Ell2 (x i)) n`. -/
theorem essentialMatrixRange_eq_matrixRange_calkin {d : ℕ} (x : Fin d → (Ell2 →L[ℂ] Ell2))
    (n : ℕ) :
    essentialMatrixRange x n =
      matrixRange (fun i ↦ ContinuousLinearMap.calkinStarAlgHom Ell2 (x i)) n := by
  let π := ContinuousLinearMap.calkinStarAlgHom Ell2
  let B := StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2))
  let πB : B →⋆ₐ[ℂ] ContinuousLinearMap.CalkinAlgebra ℂ Ell2 := π.comp B.subtype
  ext a
  constructor
  · rintro ⟨φ, ⟨hφ1, hφcp, hφcpt⟩, hφval⟩
    have hker_vanish : ∀ b : B, πB b = 0 → φ b = 0 := fun b hb ↦ by
      apply hφcpt b
      change ContinuousLinearMap.calkinStarAlgHom Ell2 (b : Ell2 →L[ℂ] Ell2) = 0 at hb
      rwa [ContinuousLinearMap.calkinStarAlgHom_apply,
        ContinuousLinearMap.calkinMk_eq_zero_iff] at hb
    obtain ⟨Ψ, hΨ1, hΨ_eq⟩ := cstar_quotient_lift_cp πB φ hφ1 hφcp hker_vanish
    refine mem_matrixRange_iff_exists_ucp_ambient.mpr ⟨Ψ, hΨ1, fun i ↦ ?_⟩
    let xi : B := ⟨x i, StarSubalgebra.subset_cstarGen _ (Submodule.apply_mem_opSysOfTuple x i)⟩
    exact (hΨ_eq xi).trans (hφval i)
  · intro ha
    obtain ⟨Ψ, hΨ1, hΨval⟩ := mem_matrixRange_iff_exists_ucp_ambient.mp ha
    let φ : B →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ := Ψ.toLinearMap.comp πB.toLinearMap
    refine ⟨φ, ⟨?_, ?_, ?_⟩, fun i ↦ ?_⟩
    · change Ψ (πB 1) = 1; rw [map_one, hΨ1]
    · intro k M hM
      have heq : M.map φ = (cstarMatrixMapHomMR k πB.toNonUnitalStarAlgHom M).map Ψ := by
        ext i j; rfl
      exact heq ▸ Ψ.map_cstarMatrix_nonneg _
        (map_nonneg (cstarMatrixMapHomMR k πB.toNonUnitalStarAlgHom) hM)
    · intro T hT
      have h0 : πB T = 0 := by
        change ContinuousLinearMap.calkinStarAlgHom Ell2 (T : Ell2 →L[ℂ] Ell2) = 0
        rw [ContinuousLinearMap.calkinStarAlgHom_apply, ContinuousLinearMap.calkinMk_eq_zero_iff]
        exact hT
      change Ψ (πB T) = 0; rw [h0, map_zero]
    · exact hΨval i

/-- **Li–Paulsen–Poon Theorem 2.2 (2019)**: for every `d`-tuple `x : Fin d → (Ell2 →L[ℂ] Ell2)`
and every `n : ℕ`, the essential matrix range `essentialMatrixRange x n` equals the intersection
of `matrixRange (x + j) n` over all compact perturbations `j : Fin d → (Ell2 →L[ℂ] Ell2)`. -/
theorem essentialMatrixRange_eq_iInter_compact {d : ℕ} (x : Fin d → (Ell2 →L[ℂ] Ell2))
    {n : ℕ} :
    essentialMatrixRange x n =
      ⋂ (j : Fin d → (Ell2 →L[ℂ] Ell2)) (_ : ∀ i, IsCompactOperator (j i)),
        matrixRange (x + j) n := by
  let π := ContinuousLinearMap.calkinStarAlgHom Ell2
  have : ProperSpace (CStarMatrix (Fin n) (Fin n) ℂ) := properSpace_cstarMatrix_complex n
  ext a
  simp only [Set.mem_iInter]
  constructor
  · intro ha j hj
    rw [essentialMatrixRange_eq_matrixRange_calkin] at ha
    have hcomp : (fun i ↦ π (x i)) = π ∘ (x + j) := by
      funext i
      change π (x i) = π (x i + j i)
      have h0 : π (j i) = 0 := by
        change ContinuousLinearMap.calkinStarAlgHom Ell2 (j i) = 0
        rw [ContinuousLinearMap.calkinStarAlgHom_apply, ContinuousLinearMap.calkinMk_eq_zero_iff]
        exact hj i
      rw [map_add, h0, add_zero]
    rw [hcomp] at ha
    exact matrixRange_comp_starAlgHom_subset (x + j) π n ha
  · intro hall
    have : Nontrivial (ContinuousLinearMap.CalkinAlgebra ℂ Ell2) := inferInstance
    obtain ⟨ω₀, hω₀⟩ := TauCeti.stateSpace_nonempty (A := ContinuousLinearMap.CalkinAlgebra ℂ Ell2)
    let ω : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] ℂ :=
      (WeakDual.toStrongDual ω₀).toLinearMap.comp π.toLinearMap
    have hω1 : ω 1 = 1 := by
      change ω₀ (π 1) = 1; rw [map_one]; exact TauCeti.map_one_of_mem_stateSpace hω₀
    have hω_pos : ∀ T : Ell2 →L[ℂ] Ell2, 0 ≤ T → 0 ≤ ω T := fun T hT ↦
      TauCeti.map_nonneg_of_mem_stateSpace hω₀ (map_nonneg π hT)
    have hω_cpt : ∀ K : Ell2 →L[ℂ] Ell2, IsCompactOperator K → ω K = 0 := fun K hK ↦ by
      change ω₀ (π K) = 0
      rw [ContinuousLinearMap.calkinStarAlgHom_apply,
        ContinuousLinearMap.calkinMk_eq_zero_iff.mpr hK, map_zero]
    have hω_cp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (Ell2 →L[ℂ] Ell2)),
        0 ≤ M → 0 ≤ M.map ω := fun k M hM ↦ by
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
      have hsum : (∑ p : Fin k, ∑ q : Fin k, star (v p) * (M.map ω) p q * v q) =
          ω (∑ p : Fin k, ∑ q : Fin k, star (v p • (1 : Ell2 →L[ℂ] Ell2)) * M p q *
            (v q • (1 : Ell2 →L[ℂ] Ell2))) := by
        simp only [map_sum, CStarMatrix.map_apply, star_smul, star_one, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hsum]
      exact hω_pos _ (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM fun p ↦ v p • 1)
    let lam : Fin d → ℂ := fun i ↦ ω (x i)
    let P (k : ℕ) : Ell2 →L[ℂ] Ell2 := ell2TruncProj k
    let Q (k : ℕ) : Ell2 →L[ℂ] Ell2 := 1 - P k
    have hQ_star (k : ℕ) : star (Q k) = Q k := by simp [Q, P, ell2TruncProj_star]
    let xk (k : ℕ) : Fin d → (Ell2 →L[ℂ] Ell2) := fun i ↦ Q k * x i * Q k + lam i • P k
    have hjk_cpt (k : ℕ) (i : Fin d) : IsCompactOperator (xk k i - x i) := by
      have hdiff : xk k i - x i =
          -(P k * x i) - x i * P k + P k * x i * P k + lam i • P k := by
        simp only [xk, Q, sub_mul, mul_sub, one_mul, mul_one]; abel
      rw [hdiff]
      have hP : P k ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ Ell2 :=
        ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr (isCompactOperator_ell2TruncProj k)
      have h1 : P k * x i ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ Ell2 :=
        (ContinuousLinearMap.compactTwoSidedIdeal ℂ Ell2).mul_mem_right _ _ hP
      have h2 : x i * P k ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ Ell2 :=
        (ContinuousLinearMap.compactTwoSidedIdeal ℂ Ell2).mul_mem_left _ _ hP
      have h3 : P k * x i * P k ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ Ell2 :=
        (ContinuousLinearMap.compactTwoSidedIdeal ℂ Ell2).mul_mem_left _ _ hP
      have h4 : lam i • P k ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ Ell2 := by
        rw [show lam i • P k = algebraMap ℂ (Ell2 →L[ℂ] Ell2) (lam i) * P k from by
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]]
        exact (ContinuousLinearMap.compactTwoSidedIdeal ℂ Ell2).mul_mem_left _ _ hP
      exact ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp
        (add_mem (add_mem (sub_mem (neg_mem h1) h2) h3) h4)
    have hmem_xk (k : ℕ) : a ∈ matrixRange (xk k) n := by
      have h := hall (fun i ↦ xk k i - x i) (hjk_cpt k)
      rwa [show x + (fun i ↦ xk k i - x i) = xk k from funext fun i ↦ by simp] at h
    choose Φk hΦk1 hΦkval using fun k : ℕ ↦
      mem_matrixRange_iff_exists_ucp_ambient.mp (hmem_xk k)
    let ψk (k : ℕ) : (Ell2 →L[ℂ] Ell2) →CP CStarMatrix (Fin n) (Fin n) ℂ :=
      { toLinearMap :=
          { toFun := fun T ↦ Φk k (Q k * T * Q k) + ω T • Φk k (P k)
            map_add' := fun S T ↦ by simp only [mul_add, add_mul, map_add, add_smul]; abel
            map_smul' := fun c T ↦ by
              simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_add, smul_smul,
                RingHom.id_apply, smul_eq_mul] }
        map_cstarMatrix_nonneg' := fun r M hM ↦ by
          have h1 : 0 ≤ M.map (fun T ↦ Φk k (Q k * T * Q k)) := by
            let MQ : CStarMatrix (Fin r) (Fin r) (Ell2 →L[ℂ] Ell2) :=
              CStarMatrix.ofMatrix (Matrix.of fun p q ↦ Q k * M p q * Q k)
            have hMQ : 0 ≤ MQ := by
              rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
              have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM (fun p ↦ Q k * v p)
              have heq : (∑ p : Fin r, ∑ q : Fin r, star (v p) * MQ p q * v q) =
                  ∑ p : Fin r, ∑ q : Fin r, star (Q k * v p) * M p q * (Q k * v q) :=
                Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
                  simp only [MQ, CStarMatrix.ofMatrix_apply, Matrix.of_apply, star_mul, hQ_star,
                    mul_assoc]
              exact heq.symm ▸ hq
            exact (show M.map (fun T ↦ Φk k (Q k * T * Q k)) = MQ.map (Φk k) from by ext; rfl) ▸
              (Φk k).map_cstarMatrix_nonneg MQ hMQ
          have h2 : 0 ≤ M.map (fun T ↦ ω T • Φk k (P k)) := by
            have hP_nn : 0 ≤ P k := by
              have hPsq : P k = star (P k) * P k := by
                rw [ell2TruncProj_star, ell2TruncProj_mul_self]
              rw [hPsq]
              exact star_mul_self_nonneg _
            have hΦP_nn : 0 ≤ Φk k (P k) := map_nonneg (Φk k) hP_nn
            have hMω : 0 ≤ M.map ω := hω_cp r M hM
            have heq : M.map (fun T ↦ ω T • Φk k (P k)) =
                (M.map ω).map (fun z : ℂ ↦ z • Φk k (P k)) := by ext p q; rfl
            rw [heq]
            exact Submodule.cstarMatrix_smul_nonneg hMω hΦP_nn
          have hadd : M.map (fun T ↦ Φk k (Q k * T * Q k) + ω T • Φk k (P k)) =
              M.map (fun T ↦ Φk k (Q k * T * Q k)) + M.map (fun T ↦ ω T • Φk k (P k)) := by
            ext p q; rfl
          exact hadd ▸ add_nonneg h1 h2 }
    have hψk1 (k : ℕ) : ψk k 1 = 1 := by
      change Φk k (Q k * 1 * Q k) + ω 1 • Φk k (P k) = 1
      have hQ2 : Q k * 1 * Q k = Q k := by
        have hP2 : P k * P k = P k := ell2TruncProj_mul_self k
        simp only [mul_one, Q, sub_mul, mul_sub, one_mul, hP2]; abel
      rw [hQ2, hω1, one_smul, ← map_add, show Q k + P k = 1 from sub_add_cancel 1 (P k), hΦk1 k]
    have hψkx (k : ℕ) (i : Fin d) : ψk k (x i) = a i := by
      change Φk k (Q k * x i * Q k) + ω (x i) • Φk k (P k) = a i
      rw [← map_smul, ← map_add]; exact hΦkval k i
    have hψk_bound (k : ℕ) (T : Ell2 →L[ℂ] Ell2) : ‖ψk k T‖ ≤ ‖T‖ := by
      have h := (ψk k).norm_apply_le T
      rw [hψk1 k] at h
      have h1 : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
        by_cases hntM : Nontrivial (CStarMatrix (Fin n) (Fin n) ℂ)
        · simp
        · rw [not_nontrivial_iff_subsingleton] at hntM
          rw [Subsingleton.elim (1 : CStarMatrix (Fin n) (Fin n) ℂ) 0]; simp
      exact h.trans (mul_le_of_le_one_left (norm_nonneg T) h1)
    let Kset (T : Ell2 →L[ℂ] Ell2) : Set (CStarMatrix (Fin n) (Fin n) ℂ) :=
      Metric.closedBall 0 ‖T‖
    have hK_cpct : IsCompact (Set.pi Set.univ Kset) :=
      isCompact_univ_pi fun T ↦ isCompact_closedBall 0 ‖T‖
    let seq : ℕ → ((Ell2 →L[ℂ] Ell2) → CStarMatrix (Fin n) (Fin n) ℂ) := fun k T ↦ ψk k T
    have hle_p : Filter.map seq atTop ≤ Filter.principal (Set.pi Set.univ Kset) :=
      Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall
        fun k T _ ↦ by simp [Kset, Metric.mem_closedBall, dist_zero_right, seq, hψk_bound k T]))
    obtain ⟨Ψfun, hΨ_mem, hΨ_cl⟩ := hK_cpct.exists_clusterPt hle_p
    have hcl_map : ∀ {g : ((Ell2 →L[ℂ] Ell2) → CStarMatrix (Fin n) (Fin n) ℂ) →
          CStarMatrix (Fin n) (Fin n) ℂ}, Continuous g →
        ClusterPt (g Ψfun) (Filter.map (fun k ↦ g (seq k)) atTop) := fun {g} hg ↦ by
      have h := hΨ_cl.map hg.continuousAt Filter.tendsto_map
      rwa [Filter.map_map] at h
    let ΨL : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
      { toFun := Ψfun
        map_add' := fun S T ↦ by
          have hg := hcl_map (g := fun F ↦ F (S + T) - (F S + F T))
            ((continuous_apply (S + T)).sub ((continuous_apply S).add (continuous_apply T)))
          have h0 := clusterPt_eq_of_eventually_eq_mr (c₀ := 0) hg
            (Filter.Eventually.of_forall fun k ↦ by simp [seq, map_add])
          exact sub_eq_zero.mp h0
        map_smul' := fun c T ↦ by
          have hg := hcl_map (g := fun F ↦ F (c • T) - c • F T)
            ((continuous_apply (c • T)).sub ((continuous_apply T).const_smul c))
          have h0 := clusterPt_eq_of_eventually_eq_mr (c₀ := 0) hg
            (Filter.Eventually.of_forall fun k ↦ by simp [seq, map_smul])
          exact sub_eq_zero.mp h0 }
    have hΨ1 : ΨL 1 = 1 :=
      clusterPt_eq_of_eventually_eq_mr
        (hcl_map (g := fun F ↦ F (1 : Ell2 →L[ℂ] Ell2)) (continuous_apply 1))
        (Filter.Eventually.of_forall fun k ↦ hψk1 k)
    have hΨx (i : Fin d) : ΨL (x i) = a i :=
      clusterPt_eq_of_eventually_eq_mr
        (hcl_map (g := fun F ↦ F (x i)) (continuous_apply (x i)))
        (Filter.Eventually.of_forall fun k ↦ hψkx k i)
    have hΨ_cp : ∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r) (Ell2 →L[ℂ] Ell2)),
        0 ≤ M → 0 ≤ M.map ΨL := by
      intro r M hM
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
      let qFn : ((Ell2 →L[ℂ] Ell2) → CStarMatrix (Fin n) (Fin n) ℂ) →
          CStarMatrix (Fin n) (Fin n) ℂ :=
        fun F ↦ ∑ p : Fin r, ∑ q : Fin r, star (v p) * F (M p q) * v q
      have hq_cont : Continuous qFn :=
        continuous_finsetSum Finset.univ fun p _ ↦
          continuous_finsetSum Finset.univ fun q _ ↦
            (continuous_const.mul (continuous_apply (M p q))).mul continuous_const
      have hcl := hcl_map hq_cont
      have hev : ∀ k : ℕ, 0 ≤ qFn (seq k) := fun k ↦ by
        simpa [qFn, seq] using
          CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ((ψk k).map_cstarMatrix_nonneg M hM) v
      exact CStarAlgebra.isClosed_nonneg.closure_subset
        (hcl.mem_closure_of_mem (Set.Ici 0)
          (Filter.eventually_map.mpr (Filter.Eventually.of_forall hev)))
    have hΨ_bound (T : Ell2 →L[ℂ] Ell2) : ‖ΨL T‖ ≤ ‖T‖ := by
      change ‖Ψfun T‖ ≤ ‖T‖
      simpa [Kset, Metric.mem_closedBall, dist_zero_right] using hΨ_mem T (Set.mem_univ T)
    have hΨ_cont : Continuous ΨL :=
      (LinearMap.mkContinuous ΨL 1 fun T ↦ by simpa using hΨ_bound T).continuous
    have hΨ_P_mul (m : ℕ) (R : Ell2 →L[ℂ] Ell2) : ΨL (P m * R) = 0 := by
      refine clusterPt_eq_of_eventually_eq_mr
        (hcl_map (g := fun F ↦ F (P m * R)) (continuous_apply (P m * R))) ?_
      filter_upwards [Filter.eventually_ge_atTop m] with k hk
      change Φk k (Q k * (P m * R) * Q k) + ω (P m * R) • Φk k (P k) = 0
      have hQP : Q k * P m = 0 := one_sub_ell2TruncProj_mul_of_le hk
      have h1 : Q k * (P m * R) * Q k = 0 := by rw [← mul_assoc, hQP, zero_mul, zero_mul]
      have hPR_cpt : IsCompactOperator (P m * R) :=
        ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp
          ((ContinuousLinearMap.compactTwoSidedIdeal ℂ Ell2).mul_mem_right _ _
            (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
              (isCompactOperator_ell2TruncProj m)))
      rw [h1, map_zero, hω_cpt (P m * R) hPR_cpt, zero_smul, add_zero]
    have hΨ_fin (R : Ell2 →L[ℂ] Ell2) (hR : (R : Ell2 →ₗ[ℂ] Ell2).HasFiniteRange) : ΨL R = 0 := by
      have ht := (hΨ_cont.tendsto R).comp (ell2TruncProj_comp_hasFiniteRange_tendsto hR)
      have ht0 : Tendsto (fun m : ℕ ↦ ΨL (P m * R)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun m ↦ (hΨ_P_mul m R).symm
      exact tendsto_nhds_unique ht ht0
    have hΨ_cpt (K : Ell2 →L[ℂ] Ell2) (hK : IsCompactOperator K) : ΨL K = 0 := by
      have hmem : K ∈ closure {R : Ell2 →L[ℂ] Ell2 | (R : Ell2 →ₗ[ℂ] Ell2).HasFiniteRange} := by
        rw [← ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange]
        exact ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hK
      have himg : ΨL K ∈ closure (ΨL '' {R : Ell2 →L[ℂ] Ell2 |
          (R : Ell2 →ₗ[ℂ] Ell2).HasFiniteRange}) :=
        image_closure_subset_closure_image hΨ_cont (Set.mem_image_of_mem _ hmem)
      have hsub : ΨL '' {R : Ell2 →L[ℂ] Ell2 | (R : Ell2 →ₗ[ℂ] Ell2).HasFiniteRange} ⊆ {0} := by
        rintro _ ⟨R, hR, rfl⟩; exact Set.mem_singleton_iff.mpr (hΨ_fin R hR)
      exact Set.mem_singleton_iff.mp (isClosed_singleton.closure_subset (closure_mono hsub himg))
    let B := StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set (Ell2 →L[ℂ] Ell2))
    refine ⟨ΨL.comp B.toSubmodule.subtype, ⟨hΨ1, fun r M hM ↦ ?_, fun T hT ↦ hΨ_cpt T.1 hT⟩,
      fun i ↦ hΨx i⟩
    have hM' : 0 ≤ M.map B.toSubmodule.subtype :=
      map_nonneg (cstarMatrixMapHomMR r B.subtype.toNonUnitalStarAlgHom) hM
    have heq : M.map (ΨL.comp B.toSubmodule.subtype) = (M.map B.toSubmodule.subtype).map ΨL := by
      ext p q; rfl
    exact heq ▸ hΨ_cp r (M.map B.toSubmodule.subtype) hM'

end EssentialMatrixRange

end CStarAlgebra

end
