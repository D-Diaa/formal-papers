module

public import PaperLib.AlgebraicGeometry.Positivity.Cones
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine

/-!
# Seshadri Constants, Blowup Nef Thresholds, and Seshadri's Positivity Criterion

This module develops the real-analytic, convex-geometric, and scheme-theoretic theory of Seshadri
constants on real numerical quotients (Néron–Severi spaces) and Picard groups of schemes:
1. **Admissible Seshadri thresholds and Seshadri constants**: the threshold set
   `TauCeti.seshadriThresholdSet`, the extended Seshadri constant
   `TauCeti.ennrealSeshadriConstant` in `ℝ≥0∞`, and the real Seshadri constant
   `TauCeti.seshadriConstant` in `ℝ` with respect to a curve family `S ⊆ M` and multiplicity
   function `μ : M → ℝ`.
2. **Threshold attainment, curve-ratio duality, superadditivity, concavity, and degree bounds**:
   closed-interval structure `seshadriThresholdSet b S μ z = Set.Icc 0 (seshadriConstant b S μ z)`,
   the curve-ratio infimum formula `seshadriConstant_eq_sInf` over `TauCeti.seshadriRatioSet`,
   agreement with `TauCeti.ennrealSeshadriConstant`, nonnegative homogeneity, superadditivity,
   concavity, and self-intersection upper bounds `(Iz / ex) ^ (1 / (d : ℝ))`.
3. **Seshadri's criterion for the interior of the nef cone and blowup intersection laws**:
   characterization of `interior (nefCone b S)` via positivity of `seshadriConstant` against a
   continuous strictly positive functional slicing `(moriCone b S).closure`, the scheme blowup
   exceptional intersection formula on `AlgebraicGeometry.Scheme.IdealSheafData.blowup`, and
   exact Seshadri evaluations on `TauCeti.AlgebraicGeometry.projectiveLine` providing
   `[Nontrivial]` witnesses over `ℚ`.

## Main declarations

- `TauCeti.seshadriThresholdSet`, `TauCeti.ennrealSeshadriConstant`, `TauCeti.seshadriConstant`,
  `TauCeti.seshadriRatioSet`: admissible Seshadri thresholds, extended and real Seshadri
  constants, and curve-multiplicity ratio sets.
- `TauCeti.nonempty_seshadriThresholdSet`, `TauCeti.bddAbove_seshadriThresholdSet`,
  `TauCeti.seshadriConstant_nonneg`, `TauCeti.seshadriConstant_mem_seshadriThresholdSet`,
  `TauCeti.seshadriThresholdSet_eq_Icc`, `TauCeti.seshadriConstant_eq_sInf`,
  `TauCeti.ennrealSeshadriConstant_eq_ofReal`: threshold attainment and curve-quotient duality.
- `TauCeti.seshadriConstant_smul`, `TauCeti.seshadriConstant_add_ge`,
  `TauCeti.seshadriConstant_combo_ge`, `TauCeti.seshadriConstant_pow_mul_le`,
  `TauCeti.seshadriConstant_le_rpow`: homogeneity, superadditivity, concavity, and
  self-intersection upper bounds.
- `TauCeti.mem_interior_nefCone_iff_seshadriConstant_pos`: Seshadri's positivity criterion for the
  interior of `TauCeti.nefCone`.
- `TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_blowup_exceptional`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_blowup_exceptional_nonneg_iff`:
  scheme blowup exceptional intersection identity and nef-threshold ratio inequality.
- `TauCeti.AlgebraicGeometry.projectiveLine.seshadriConstant_twistingSheaf`,
  `TauCeti.AlgebraicGeometry.projectiveLine.seshadriConstant_twistingSheaf_one_pos`,
  `TauCeti.AlgebraicGeometry.projectiveLine.seshadriConstant_twistingSheaf_zero`,
  `TauCeti.AlgebraicGeometry.projectiveLine.exists_seshadriConstant_pos_rat`,
  `TauCeti.AlgebraicGeometry.projectiveLine.exists_seshadriConstant_eq_zero_rat`: projective-line
  Seshadri evaluations and `[Nontrivial]` witnesses over `ℚ`.
-/

@[expose] public section

open scoped TensorProduct ENNReal

/-! ### Part 1: Admissible Seshadri Thresholds and Seshadri Constants -/

namespace TauCeti

section Definitions

universe u₁ u₂
variable {L : Type u₁} {M : Type u₂} [AddCommGroup L] [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ)

/-- The **admissible Seshadri threshold set** `{t ≥ 0 | ∀ y ∈ S, t * μ y ≤ ⟨z, y⟩_b}` of a real
numerical class `z ∈ ℝ ⊗[ℤ] LeftNumericalQuotient b` relative to `S ⊆ M` and `μ : M → ℝ`. -/
def seshadriThresholdSet (S : Set M) (μ : M → ℝ)
    (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ∀ y ∈ S, t * μ y ≤ realLeftNumericalPairing b z y}

/-- Definitional unfolding of `TauCeti.seshadriThresholdSet`. -/
theorem seshadriThresholdSet_def (S : Set M) (μ : M → ℝ)
    (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    seshadriThresholdSet b S μ z =
      {t : ℝ | 0 ≤ t ∧ ∀ y ∈ S, t * μ y ≤ realLeftNumericalPairing b z y} := rfl

/-- Membership characterization for `TauCeti.seshadriThresholdSet`. -/
@[grind =]
theorem mem_seshadriThresholdSet_iff {S : Set M} {μ : M → ℝ}
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} {t : ℝ} :
    t ∈ seshadriThresholdSet b S μ z ↔
      0 ≤ t ∧ ∀ y ∈ S, t * μ y ≤ realLeftNumericalPairing b z y := Iff.rfl

/-- The **extended Seshadri constant** in `ℝ≥0∞` of `z ∈ ℝ ⊗[ℤ] LeftNumericalQuotient b` relative
to `S ⊆ M` and `μ : M → ℝ`, given by the infimum of `ENNReal.ofReal (⟨z, y⟩_b / μ y)` over
`y ∈ S` with `0 < μ y`. -/
noncomputable def ennrealSeshadriConstant (S : Set M) (μ : M → ℝ)
    (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) : ℝ≥0∞ :=
  ⨅ y ∈ {y ∈ S | 0 < μ y}, ENNReal.ofReal (realLeftNumericalPairing b z y / μ y)

/-- Definitional unfolding of `TauCeti.ennrealSeshadriConstant`. -/
theorem ennrealSeshadriConstant_def (S : Set M) (μ : M → ℝ)
    (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    ennrealSeshadriConstant b S μ z =
      ⨅ y ∈ {y ∈ S | 0 < μ y}, ENNReal.ofReal (realLeftNumericalPairing b z y / μ y) := rfl

/-- The **real Seshadri constant** `sSup (seshadriThresholdSet b S μ z) ∈ ℝ` of
`z ∈ ℝ ⊗[ℤ] LeftNumericalQuotient b` relative to `S ⊆ M` and `μ : M → ℝ`. -/
noncomputable def seshadriConstant (S : Set M) (μ : M → ℝ)
    (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) : ℝ :=
  sSup (seshadriThresholdSet b S μ z)

/-- Definitional unfolding of `TauCeti.seshadriConstant`. -/
theorem seshadriConstant_def (S : Set M) (μ : M → ℝ)
    (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    seshadriConstant b S μ z = sSup (seshadriThresholdSet b S μ z) := rfl

/-- The **Seshadri curve-ratio set** `{⟨z, y⟩_b / μ y | y ∈ S, 0 < μ y}` in `ℝ`. -/
noncomputable def seshadriRatioSet (S : Set M) (μ : M → ℝ)
    (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) : Set ℝ :=
  (fun y ↦ realLeftNumericalPairing b z y / μ y) '' {y ∈ S | 0 < μ y}

/-- Definitional unfolding of `TauCeti.seshadriRatioSet`. -/
theorem seshadriRatioSet_def (S : Set M) (μ : M → ℝ)
    (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    seshadriRatioSet b S μ z =
      (fun y ↦ realLeftNumericalPairing b z y / μ y) '' {y ∈ S | 0 < μ y} := rfl

/-- Membership characterization for `TauCeti.seshadriRatioSet`. -/
@[grind =]
theorem mem_seshadriRatioSet_iff {S : Set M} {μ : M → ℝ}
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} {r : ℝ} :
    r ∈ seshadriRatioSet b S μ z ↔
      ∃ y ∈ S, 0 < μ y ∧ realLeftNumericalPairing b z y / μ y = r := by
  simp only [seshadriRatioSet_def, Set.mem_image, Set.mem_ofPred, and_assoc]

/-- For the empty curve family, every nonnegative real is an admissible Seshadri threshold. -/
@[simp]
theorem seshadriThresholdSet_empty (μ : M → ℝ) (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    seshadriThresholdSet b ∅ μ z = Set.Ici (0 : ℝ) := by
  ext t
  simp [mem_seshadriThresholdSet_iff]

/-- For the empty curve family, the Seshadri curve-ratio set is empty. -/
@[simp]
theorem seshadriRatioSet_empty (μ : M → ℝ) (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    seshadriRatioSet b ∅ μ z = ∅ := by
  ext r
  simp [mem_seshadriRatioSet_iff]

/-- For the empty curve family, the extended Seshadri constant is `⊤`. -/
@[simp]
theorem ennrealSeshadriConstant_empty (μ : M → ℝ) (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    ennrealSeshadriConstant b ∅ μ z = ⊤ := by
  simp [ennrealSeshadriConstant_def]

/-- For the empty curve family, the real Seshadri constant evaluates to the `sSup` default `0`. -/
@[simp]
theorem seshadriConstant_empty (μ : M → ℝ) (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    seshadriConstant b ∅ μ z = 0 := by
  rw [seshadriConstant_def, seshadriThresholdSet_empty]
  refine Real.sSup_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
  have hle : max 0 (B + 1) ≤ B := hB (le_max_left 0 (B + 1))
  linarith [le_max_right 0 (B + 1)]

/-- The real Seshadri constant of the zero numerical class is `0`. -/
@[simp]
theorem seshadriConstant_zero (S : Set M) (μ : M → ℝ) :
    seshadriConstant b S μ 0 = 0 := by
  by_cases hpos : ∃ y ∈ S, 0 < μ y
  · have hset : seshadriThresholdSet b S μ 0 = {0} := by
      ext t
      rw [mem_seshadriThresholdSet_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ht0, ht⟩
        obtain ⟨y, hyS, hypos⟩ := hpos
        have hty : t * μ y ≤ 0 := by simpa using ht y hyS
        have htle : t ≤ 0 := nonpos_of_mul_nonpos_left hty hypos
        exact le_antisymm htle ht0
      · rintro rfl
        simp
    rw [seshadriConstant_def, hset, csSup_singleton]
  · push Not at hpos
    have hset : seshadriThresholdSet b S μ 0 = Set.Ici (0 : ℝ) := by
      ext t
      rw [mem_seshadriThresholdSet_iff, Set.mem_Ici]
      refine ⟨And.left, fun ht0 ↦ ⟨ht0, fun y hyS ↦ ?_⟩⟩
      simpa using mul_nonpos_of_nonneg_of_nonpos ht0 (hpos y hyS)
    rw [seshadriConstant_def, hset]
    refine Real.sSup_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
    have hle : max 0 (B + 1) ≤ B := hB (le_max_left 0 (B + 1))
    linarith [le_max_right 0 (B + 1)]

end Definitions

/-! ### Part 2: Attainment, Curve-Quotient Duality, Concavity, and Degree Bounds -/

section Properties

universe u₁ u₂
variable {L : Type u₁} {M : Type u₂} [AddCommGroup L] [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ)

/-- For any nef class `z ∈ nefCone b S`, `0` is an admissible Seshadri threshold. -/
theorem zero_mem_seshadriThresholdSet {S : Set M} (μ : M → ℝ)
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hz : z ∈ nefCone b S) :
    (0 : ℝ) ∈ seshadriThresholdSet b S μ z := by
  rw [mem_seshadriThresholdSet_iff]
  refine ⟨le_rfl, fun y hy ↦ ?_⟩
  rw [zero_mul]
  exact (mem_nefCone_iff b).mp hz y hy

/-- For `z ∈ nefCone b S`, `seshadriThresholdSet b S μ z` is nonempty. -/
theorem nonempty_seshadriThresholdSet {S : Set M} (μ : M → ℝ)
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hz : z ∈ nefCone b S) :
    (seshadriThresholdSet b S μ z).Nonempty :=
  ⟨0, zero_mem_seshadriThresholdSet b μ hz⟩

private theorem le_ratio_of_mem_seshadriThresholdSet {S : Set M} {μ : M → ℝ}
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} {t : ℝ} (ht : t ∈ seshadriThresholdSet b S μ z)
    {y : M} (hyS : y ∈ S) (hy_pos : 0 < μ y) :
    t ≤ realLeftNumericalPairing b z y / μ y :=
  (le_div_iff₀ hy_pos).mpr (((mem_seshadriThresholdSet_iff b).mp ht).2 y hyS)

/-- If some `y ∈ S` has strictly positive multiplicity `0 < μ y`, then
`seshadriThresholdSet b S μ z` is bounded above. -/
theorem bddAbove_seshadriThresholdSet {S : Set M} {μ : M → ℝ}
    (hμ_pos : ∃ y ∈ S, 0 < μ y) (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    BddAbove (seshadriThresholdSet b S μ z) := by
  obtain ⟨y₀, hy₀S, hy₀_pos⟩ := hμ_pos
  exact ⟨realLeftNumericalPairing b z y₀ / μ y₀, fun _ ht ↦
    le_ratio_of_mem_seshadriThresholdSet b ht hy₀S hy₀_pos⟩

/-- For `z ∈ nefCone b S` and `∃ y ∈ S, 0 < μ y`, the Seshadri constant is nonnegative. -/
theorem seshadriConstant_nonneg {S : Set M} {μ : M → ℝ}
    (hμ_pos : ∃ y ∈ S, 0 < μ y) {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hz : z ∈ nefCone b S) :
    0 ≤ seshadriConstant b S μ z :=
  le_csSup (bddAbove_seshadriThresholdSet b hμ_pos z) (zero_mem_seshadriThresholdSet b μ hz)

/-- **Threshold attainment**: when `z ∈ nefCone b S`, `μ ≥ 0` on `S`, and `∃ y ∈ S, 0 < μ y`, the
supremum `seshadriConstant b S μ z` belongs to `seshadriThresholdSet b S μ z`. -/
theorem seshadriConstant_mem_seshadriThresholdSet {S : Set M} {μ : M → ℝ}
    (hμ_nonneg : ∀ y ∈ S, 0 ≤ μ y) (hμ_pos : ∃ y ∈ S, 0 < μ y)
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hz : z ∈ nefCone b S) :
    seshadriConstant b S μ z ∈ seshadriThresholdSet b S μ z := by
  rw [mem_seshadriThresholdSet_iff]
  refine ⟨seshadriConstant_nonneg b hμ_pos hz, fun y hyS ↦ ?_⟩
  rcases (hμ_nonneg y hyS).eq_or_lt with h0 | hy_pos
  · rw [← h0, mul_zero]
    exact (mem_nefCone_iff b).mp hz y hyS
  · refine (le_div_iff₀ hy_pos).mp ?_
    exact csSup_le (nonempty_seshadriThresholdSet b μ hz) fun t ht ↦
      le_ratio_of_mem_seshadriThresholdSet b ht hyS hy_pos

/-- **Closed-interval form of the threshold set**: for `z ∈ nefCone b S`, `μ ≥ 0` on `S`, and
`∃ y ∈ S, 0 < μ y`, `seshadriThresholdSet b S μ z = Set.Icc 0 (seshadriConstant b S μ z)`. -/
theorem seshadriThresholdSet_eq_Icc {S : Set M} {μ : M → ℝ}
    (hμ_nonneg : ∀ y ∈ S, 0 ≤ μ y) (hμ_pos : ∃ y ∈ S, 0 < μ y)
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hz : z ∈ nefCone b S) :
    seshadriThresholdSet b S μ z = Set.Icc 0 (seshadriConstant b S μ z) := by
  ext t
  rw [Set.mem_Icc]
  constructor
  · intro ht
    exact ⟨((mem_seshadriThresholdSet_iff b).mp ht).1,
      le_csSup (bddAbove_seshadriThresholdSet b hμ_pos z) ht⟩
  · rintro ⟨ht0, htle⟩
    rw [mem_seshadriThresholdSet_iff]
    have hmem := seshadriConstant_mem_seshadriThresholdSet b hμ_nonneg hμ_pos hz
    refine ⟨ht0, fun y hyS ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_right htle (hμ_nonneg y hyS)).trans
      (((mem_seshadriThresholdSet_iff b).mp hmem).2 y hyS)

/-- Whenever `∃ y ∈ S, 0 < μ y`, `seshadriRatioSet b S μ z` is nonempty. -/
theorem nonempty_seshadriRatioSet {S : Set M} {μ : M → ℝ}
    (hμ_pos : ∃ y ∈ S, 0 < μ y) (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    (seshadriRatioSet b S μ z).Nonempty := by
  obtain ⟨y, hyS, hy_pos⟩ := hμ_pos
  exact ⟨realLeftNumericalPairing b z y / μ y,
    (mem_seshadriRatioSet_iff b).mpr ⟨y, hyS, hy_pos, rfl⟩⟩

/-- For `z ∈ nefCone b S`, `seshadriRatioSet b S μ z` is bounded below by `0`. -/
theorem bddBelow_seshadriRatioSet {S : Set M} (μ : M → ℝ)
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hz : z ∈ nefCone b S) :
    BddBelow (seshadriRatioSet b S μ z) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, ⟨hyS, hy_pos⟩, rfl⟩
  exact div_nonneg ((mem_nefCone_iff b).mp hz y hyS) hy_pos.le

/-- **Curve-ratio infimum formula**: for `z ∈ nefCone b S`, `μ ≥ 0` on `S`, and `∃ y ∈ S, 0 < μ y`,
`seshadriConstant b S μ z = sInf (seshadriRatioSet b S μ z)`. -/
theorem seshadriConstant_eq_sInf {S : Set M} {μ : M → ℝ}
    (hμ_nonneg : ∀ y ∈ S, 0 ≤ μ y) (hμ_pos : ∃ y ∈ S, 0 < μ y)
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hz : z ∈ nefCone b S) :
    seshadriConstant b S μ z = sInf (seshadriRatioSet b S μ z) := by
  apply le_antisymm
  · refine le_csInf (nonempty_seshadriRatioSet b hμ_pos z) ?_
    rintro _ ⟨y, ⟨hyS, hy_pos⟩, rfl⟩
    exact le_ratio_of_mem_seshadriThresholdSet b
      (seshadriConstant_mem_seshadriThresholdSet b hμ_nonneg hμ_pos hz) hyS hy_pos
  · refine le_csSup (bddAbove_seshadriThresholdSet b hμ_pos z) ?_
    rw [mem_seshadriThresholdSet_iff]
    have hη_nonneg : 0 ≤ sInf (seshadriRatioSet b S μ z) := by
      refine le_csInf (nonempty_seshadriRatioSet b hμ_pos z) ?_
      rintro _ ⟨y, ⟨hyS, hy_pos⟩, rfl⟩
      exact div_nonneg ((mem_nefCone_iff b).mp hz y hyS) hy_pos.le
    refine ⟨hη_nonneg, fun y hyS ↦ ?_⟩
    rcases (hμ_nonneg y hyS).eq_or_lt with h0 | hy_pos
    · rw [← h0, mul_zero]
      exact (mem_nefCone_iff b).mp hz y hyS
    · refine (le_div_iff₀ hy_pos).mp ?_
      exact csInf_le (bddBelow_seshadriRatioSet b μ hz)
        ((mem_seshadriRatioSet_iff b).mpr ⟨y, hyS, hy_pos, rfl⟩)

/-- **Extended vs real Seshadri constant**: under `z ∈ nefCone b S`, `μ ≥ 0` on `S`, and
`∃ y ∈ S, 0 < μ y`,
`ennrealSeshadriConstant b S μ z = ENNReal.ofReal (seshadriConstant b S μ z)`. -/
theorem ennrealSeshadriConstant_eq_ofReal {S : Set M} {μ : M → ℝ}
    (hμ_nonneg : ∀ y ∈ S, 0 ≤ μ y) (hμ_pos : ∃ y ∈ S, 0 < μ y)
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hz : z ∈ nefCone b S) :
    ennrealSeshadriConstant b S μ z = ENNReal.ofReal (seshadriConstant b S μ z) := by
  rw [ennrealSeshadriConstant_def, seshadriConstant_eq_sInf b hμ_nonneg hμ_pos hz]
  apply le_antisymm
  · have hnonneg : 0 ≤ sInf (seshadriRatioSet b S μ z) := by
      rw [← seshadriConstant_eq_sInf b hμ_nonneg hμ_pos hz]
      exact seshadriConstant_nonneg b hμ_pos hz
    have hne : ⨅ y ∈ {y ∈ S | 0 < μ y},
        ENNReal.ofReal (realLeftNumericalPairing b z y / μ y) ≠ ⊤ := by
      obtain ⟨y₀, hy₀S, hy₀_pos⟩ := hμ_pos
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le y₀ ⟨hy₀S, hy₀_pos⟩)
    rw [ENNReal.le_ofReal_iff_toReal_le hne hnonneg]
    refine le_csInf (nonempty_seshadriRatioSet b hμ_pos z) ?_
    rintro _ ⟨y, ⟨hyS, hy_pos⟩, rfl⟩
    have hle := iInf₂_le (f := fun y (_ : y ∈ {y ∈ S | 0 < μ y}) ↦
      ENNReal.ofReal (realLeftNumericalPairing b z y / μ y)) y ⟨hyS, hy_pos⟩
    have hr_nonneg : 0 ≤ realLeftNumericalPairing b z y / μ y :=
      div_nonneg ((mem_nefCone_iff b).mp hz y hyS) hy_pos.le
    exact ENNReal.toReal_le_of_le_ofReal hr_nonneg hle
  · refine le_iInf₂ fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    exact csInf_le (bddBelow_seshadriRatioSet b μ hz)
      ((mem_seshadriRatioSet_iff b).mpr ⟨y, hy.1, hy.2, rfl⟩)

/-- **Nonnegative scalar homogeneity**: for `0 ≤ c`, `z ∈ nefCone b S`, `μ ≥ 0` on `S`, and
`∃ y ∈ S, 0 < μ y`, `seshadriConstant b S μ (c • z) = c * seshadriConstant b S μ z`. -/
theorem seshadriConstant_smul {S : Set M} {μ : M → ℝ}
    (hμ_nonneg : ∀ y ∈ S, 0 ≤ μ y) (hμ_pos : ∃ y ∈ S, 0 < μ y)
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hz : z ∈ nefCone b S)
    {c : ℝ} (hc : 0 ≤ c) :
    seshadriConstant b S μ (c • z) = c * seshadriConstant b S μ z := by
  have hcz : c • z ∈ nefCone b S := (nefCone b S).smul_mem hc hz
  apply le_antisymm
  · rcases hc.eq_or_lt with rfl | hc_pos
    · rw [zero_smul, zero_mul]
      refine csSup_le (nonempty_seshadriThresholdSet b μ (nefCone b S).zero_mem) fun t ht ↦ ?_
      obtain ⟨y₀, hy₀S, hy₀_pos⟩ := hμ_pos
      have hle := le_ratio_of_mem_seshadriThresholdSet b ht hy₀S hy₀_pos
      simpa using hle
    · refine csSup_le (nonempty_seshadriThresholdSet b μ hcz) fun t ht ↦ ?_
      have ht' : c⁻¹ * t ∈ seshadriThresholdSet b S μ z := by
        rw [mem_seshadriThresholdSet_iff]
        refine ⟨mul_nonneg (inv_nonneg.mpr hc_pos.le)
          ((mem_seshadriThresholdSet_iff b).mp ht).1, fun y hyS ↦ ?_⟩
        have h1 := ((mem_seshadriThresholdSet_iff b).mp ht).2 y hyS
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
        have h2 : c⁻¹ * (t * μ y) ≤ c⁻¹ * (c * realLeftNumericalPairing b z y) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
        rwa [← mul_assoc, inv_mul_cancel_left₀ hc_pos.ne'] at h2
      have hle := le_csSup (bddAbove_seshadriThresholdSet b hμ_pos z) ht'
      have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
      rwa [mul_inv_cancel_left₀ hc_pos.ne'] at hmul
  · refine le_csSup (bddAbove_seshadriThresholdSet b hμ_pos (c • z)) ?_
    rw [mem_seshadriThresholdSet_iff]
    have hmem := (mem_seshadriThresholdSet_iff b).mp
      (seshadriConstant_mem_seshadriThresholdSet b hμ_nonneg hμ_pos hz)
    refine ⟨mul_nonneg hc hmem.1, fun y hyS ↦ ?_⟩
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmem.2 y hyS) hc

/-- **Superadditivity of the Seshadri constant**: for `z₁, z₂ ∈ nefCone b S`, `μ ≥ 0` on `S`, and
`∃ y ∈ S, 0 < μ y`,
`seshadriConstant b S μ z₁ + seshadriConstant b S μ z₂ ≤ seshadriConstant b S μ (z₁ + z₂)`. -/
theorem seshadriConstant_add_ge {S : Set M} {μ : M → ℝ}
    (hμ_nonneg : ∀ y ∈ S, 0 ≤ μ y) (hμ_pos : ∃ y ∈ S, 0 < μ y)
    {z₁ z₂ : ℝ ⊗[ℤ] LeftNumericalQuotient b}
    (hz₁ : z₁ ∈ nefCone b S) (hz₂ : z₂ ∈ nefCone b S) :
    seshadriConstant b S μ z₁ + seshadriConstant b S μ z₂ ≤
      seshadriConstant b S μ (z₁ + z₂) := by
  refine le_csSup (bddAbove_seshadriThresholdSet b hμ_pos (z₁ + z₂)) ?_
  have hm₁ := (mem_seshadriThresholdSet_iff b).mp
    (seshadriConstant_mem_seshadriThresholdSet b hμ_nonneg hμ_pos hz₁)
  have hm₂ := (mem_seshadriThresholdSet_iff b).mp
    (seshadriConstant_mem_seshadriThresholdSet b hμ_nonneg hμ_pos hz₂)
  rw [mem_seshadriThresholdSet_iff]
  refine ⟨add_nonneg hm₁.1 hm₂.1, fun y hyS ↦ ?_⟩
  rw [add_mul, map_add, LinearMap.add_apply]
  exact add_le_add (hm₁.2 y hyS) (hm₂.2 y hyS)

/-- **Concavity of the Seshadri constant** on `nefCone b S` for `0 ≤ t ≤ 1`. -/
theorem seshadriConstant_combo_ge {S : Set M} {μ : M → ℝ}
    (hμ_nonneg : ∀ y ∈ S, 0 ≤ μ y) (hμ_pos : ∃ y ∈ S, 0 < μ y)
    {z₁ z₂ : ℝ ⊗[ℤ] LeftNumericalQuotient b}
    (hz₁ : z₁ ∈ nefCone b S) (hz₂ : z₂ ∈ nefCone b S)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t * seshadriConstant b S μ z₁ + (1 - t) * seshadriConstant b S μ z₂ ≤
      seshadriConstant b S μ (t • z₁ + (1 - t) • z₂) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  rw [← seshadriConstant_smul b hμ_nonneg hμ_pos hz₁ ht₀,
    ← seshadriConstant_smul b hμ_nonneg hμ_pos hz₂ h1t]
  exact seshadriConstant_add_ge b hμ_nonneg hμ_pos
    ((nefCone b S).smul_mem ht₀ hz₁) ((nefCone b S).smul_mem h1t hz₂)

/-- **Self-intersection power bound**: if `t ^ d * ex ≤ Iz` for every admissible threshold
`t ∈ seshadriThresholdSet b S μ z`, then `(seshadriConstant b S μ z) ^ d * ex ≤ Iz`. -/
theorem seshadriConstant_pow_mul_le {S : Set M} {μ : M → ℝ}
    (hμ_nonneg : ∀ y ∈ S, 0 ≤ μ y) (hμ_pos : ∃ y ∈ S, 0 < μ y)
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hz : z ∈ nefCone b S)
    {d : ℕ} {Iz ex : ℝ}
    (hbound : ∀ t ∈ seshadriThresholdSet b S μ z, t ^ d * ex ≤ Iz) :
    (seshadriConstant b S μ z) ^ d * ex ≤ Iz :=
  hbound (seshadriConstant b S μ z)
    (seshadriConstant_mem_seshadriThresholdSet b hμ_nonneg hμ_pos hz)

/-- **Self-intersection root upper bound**: for `1 ≤ d`, `0 ≤ Iz`, and `0 < ex`, if
`t ^ d * ex ≤ Iz` for every `t ∈ seshadriThresholdSet b S μ z`, then
`seshadriConstant b S μ z ≤ (Iz / ex) ^ (1 / (d : ℝ))`. -/
theorem seshadriConstant_le_rpow {S : Set M} {μ : M → ℝ}
    (hμ_nonneg : ∀ y ∈ S, 0 ≤ μ y) (hμ_pos : ∃ y ∈ S, 0 < μ y)
    {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hz : z ∈ nefCone b S)
    {d : ℕ} (hd : 1 ≤ d) {Iz ex : ℝ} (hIz : 0 ≤ Iz) (hex : 0 < ex)
    (hbound : ∀ t ∈ seshadriThresholdSet b S μ z, t ^ d * ex ≤ Iz) :
    seshadriConstant b S μ z ≤ (Iz / ex) ^ (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hε_nonneg : 0 ≤ seshadriConstant b S μ z := seshadriConstant_nonneg b hμ_pos hz
  have hpow : (seshadriConstant b S μ z) ^ (d : ℝ) ≤ Iz / ex := by
    rw [Real.rpow_natCast, le_div_iff₀ hex]
    exact seshadriConstant_pow_mul_le b hμ_nonneg hμ_pos hz hbound
  rw [one_div, Real.le_rpow_inv_iff_of_pos hε_nonneg (div_nonneg hIz hex.le) hd_pos]
  exact hpow

end Properties

/-! ### Part 3: Seshadri's Criterion for the Interior of the Nef Cone -/

section SeshadriCriterionHelpers

universe u₁ u₂
variable {L : Type u₁} {M : Type u₂} [AddCommGroup L] [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ)

private theorem tmul_rightMk_mem_closure_moriCone
    [TopologicalSpace (ℝ ⊗[ℤ] RightNumericalQuotient b)]
    [ContinuousAdd (ℝ ⊗[ℤ] RightNumericalQuotient b)]
    [ContinuousConstSMul ℝ (ℝ ⊗[ℤ] RightNumericalQuotient b)]
    {S : Set M} {y : M} (hy : y ∈ S) :
    (1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y ∈ (moriCone b S).closure :=
  subset_closure (PointedCone.subset_hull ⟨y, hy, rfl⟩)

private theorem nefCone_eq_dual_closure_moriCone
    [TopologicalSpace (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
    [TopologicalSpace (ℝ ⊗[ℤ] RightNumericalQuotient b)]
    [ContinuousAdd (ℝ ⊗[ℤ] RightNumericalQuotient b)]
    [ContinuousConstSMul ℝ (ℝ ⊗[ℤ] RightNumericalQuotient b)]
    {S : Set M}
    (hp_cont : Continuous fun q :
      (ℝ ⊗[ℤ] LeftNumericalQuotient b) × (ℝ ⊗[ℤ] RightNumericalQuotient b) ↦
        (numericalPairing b).baseChangePairing ℝ q.1 q.2) :
    nefCone b S =
      PointedCone.dual ((numericalPairing b).baseChangePairing ℝ).flip
        ((moriCone b S).closure : Set (ℝ ⊗[ℤ] RightNumericalQuotient b)) := by
  ext z
  rw [nefCone_eq_dual_moriCone b S, PointedCone.mem_dual, PointedCone.mem_dual]
  constructor
  · intro hz γ hγ
    have hcont_z : Continuous fun w : ℝ ⊗[ℤ] RightNumericalQuotient b ↦
        (numericalPairing b).baseChangePairing ℝ z w :=
      hp_cont.comp (continuous_const.prodMk continuous_id)
    exact closure_minimal (fun w hw ↦ hz hw) (isClosed_Ici.preimage hcont_z) hγ
  · intro hz γ hγ
    exact hz (subset_closure hγ)

end SeshadriCriterionHelpers

section SeshadriCriterion

universe u₁ u₂
variable {L : Type u₁} {M : Type u₂} [AddCommGroup L] [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ)
variable [TopologicalSpace (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
  [IsTopologicalAddGroup (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
  [ContinuousSMul ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
variable [TopologicalSpace (ℝ ⊗[ℤ] RightNumericalQuotient b)]
  [ContinuousAdd (ℝ ⊗[ℤ] RightNumericalQuotient b)]
  [ContinuousConstSMul ℝ (ℝ ⊗[ℤ] RightNumericalQuotient b)]

/-- **Seshadri's positivity criterion for the interior of the nef cone**: when the real numerical
pairing `p := (numericalPairing b).baseChangePairing ℝ` is jointly continuous, `S ⊆ M` is nonempty
with nonzero numerical classes in `F := ℝ ⊗[ℤ] RightNumericalQuotient b`, and `φ : F →ₗ[ℝ] ℝ` is a
continuous linear functional strictly positive on `(moriCone b S).closure \ {0}` with compact unit
slice `{γ ∈ (moriCone b S).closure | φ γ = 1}`, let `μ y := φ (1 ⊗ π_M(y))`. Then for every `z`:
`z ∈ interior (nefCone b S) ↔ z ∈ nefCone b S ∧ 0 < seshadriConstant b S μ z`. -/
theorem mem_interior_nefCone_iff_seshadriConstant_pos {S : Set M} (hS : S.Nonempty)
    (hp_cont : Continuous fun q :
      (ℝ ⊗[ℤ] LeftNumericalQuotient b) × (ℝ ⊗[ℤ] RightNumericalQuotient b) ↦
        (numericalPairing b).baseChangePairing ℝ q.1 q.2)
    (φ : (ℝ ⊗[ℤ] RightNumericalQuotient b) →ₗ[ℝ] ℝ) (hφ_cont : Continuous φ)
    (hφ_pos : ∀ γ ∈ (moriCone b S).closure, γ ≠ 0 → 0 < φ γ)
    (hS_ne : ∀ y ∈ S, ((1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y) ≠ 0)
    (hB_comp : IsCompact {γ : ℝ ⊗[ℤ] RightNumericalQuotient b |
      γ ∈ (moriCone b S).closure ∧ φ γ = 1})
    (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    z ∈ interior (nefCone b S : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) ↔
      z ∈ nefCone b S ∧
        0 < seshadriConstant b S (fun y ↦ φ ((1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y)) z := by
  have hpair (y : M) : (numericalPairing b).baseChangePairing ℝ z
      ((1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y) = realLeftNumericalPairing b z y := by
    induction z using TensorProduct.inductionOn with
    | tmul r x => obtain ⟨x₀, rfl⟩ := leftNumericalQuotientMk_surjective b x; simp
    | add z₁ z₂ ih₁ ih₂ => simp [map_add, LinearMap.add_apply, ih₁, ih₂]
  let K := (moriCone b S).closure
  let B : Set (ℝ ⊗[ℤ] RightNumericalQuotient b) := {γ | γ ∈ K ∧ φ γ = 1}
  let μ : M → ℝ := fun y ↦ φ ((1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y)
  have hB_sub : ∀ w ∈ B, w ∈ K ∧ w ≠ 0 := by
    rintro w ⟨hwK, hw1⟩
    refine ⟨hwK, fun h0 ↦ ?_⟩
    rw [h0, map_zero] at hw1
    exact zero_ne_one hw1
  have hB_slice : ∀ γ ∈ K, γ ≠ 0 → ∃ c : ℝ, 0 < c ∧ c • γ ∈ B := by
    intro γ hγK hγ0
    have hpos : 0 < φ γ := hφ_pos γ hγK hγ0
    refine ⟨(φ γ)⁻¹, inv_pos.mpr hpos, K.smul_mem (inv_nonneg.mpr hpos.le) hγK, ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  have hsep : ∀ γ ∈ K, γ ≠ 0 →
      ∃ x : ℝ ⊗[ℤ] LeftNumericalQuotient b, (numericalPairing b).baseChangePairing ℝ x γ ≠ 0 := by
    intro γ _ hγ0
    by_contra hall
    push Not at hall
    exact hγ0 ((baseChangePairing_numericalPairing_real_nondegenerate b).2 γ hall)
  have hkleiman := mem_interior_nefCone_iff_of_eq_dual b
    ((numericalPairing b).baseChangePairing ℝ)
    (nefCone_eq_dual_closure_moriCone b hp_cont) hp_cont hsep hB_comp hB_sub hB_slice z
  have hμ_strict : ∀ y ∈ S, 0 < μ y := fun y hy ↦
    hφ_pos _ (tmul_rightMk_mem_closure_moriCone b hy) (hS_ne y hy)
  have hμ_nonneg : ∀ y ∈ S, 0 ≤ μ y := fun y hy ↦ (hμ_strict y hy).le
  have hμ_ex : ∃ y ∈ S, 0 < μ y := by
    obtain ⟨y₀, hy₀⟩ := hS
    exact ⟨y₀, hy₀, hμ_strict y₀ hy₀⟩
  rw [hkleiman]
  constructor
  · intro hz_pos
    have hznaf : z ∈ nefCone b S := by
      rw [mem_nefCone_iff]
      intro y hy
      rw [← hpair]
      exact (hz_pos _ (tmul_rightMk_mem_closure_moriCone b hy) (hS_ne y hy)).le
    refine ⟨hznaf, ?_⟩
    obtain ⟨y₀, hy₀⟩ := hS
    obtain ⟨c₀, _, hc₀B⟩ := hB_slice _ (tmul_rightMk_mem_closure_moriCone b hy₀) (hS_ne y₀ hy₀)
    have hB_nonempty : B.Nonempty := ⟨_, hc₀B⟩
    have hcont_pz : Continuous fun w : ℝ ⊗[ℤ] RightNumericalQuotient b ↦
        (numericalPairing b).baseChangePairing ℝ z w :=
      hp_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨w₀, hw₀B, hw₀_min⟩ := hB_comp.exists_isMinOn hB_nonempty hcont_pz.continuousOn
    let δ : ℝ := (numericalPairing b).baseChangePairing ℝ z w₀
    have hδ_pos : 0 < δ := hz_pos w₀ (hB_sub w₀ hw₀B).1 (hB_sub w₀ hw₀B).2
    have hδ_mem : δ ∈ seshadriThresholdSet b S μ z := by
      rw [mem_seshadriThresholdSet_iff]
      refine ⟨hδ_pos.le, fun y hy ↦ ?_⟩
      have hy_pos : 0 < μ y := hμ_strict y hy
      have hslice_y : (μ y)⁻¹ • ((1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y) ∈ B := by
        refine ⟨K.smul_mem (inv_nonneg.mpr hy_pos.le) (tmul_rightMk_mem_closure_moriCone b hy), ?_⟩
        rw [map_smul, smul_eq_mul]
        exact inv_mul_cancel₀ hy_pos.ne'
      have hmin_y : δ ≤ (numericalPairing b).baseChangePairing ℝ z
          ((μ y)⁻¹ • ((1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y)) := hw₀_min hslice_y
      rw [map_smul, smul_eq_mul, hpair] at hmin_y
      have hmul := mul_le_mul_of_nonneg_left hmin_y hy_pos.le
      rwa [mul_comm (μ y) δ, mul_inv_cancel_left₀ hy_pos.ne'] at hmul
    exact hδ_pos.trans_le (le_csSup (bddAbove_seshadriThresholdSet b hμ_ex z) hδ_mem)
  · rintro ⟨hznaf, hε_pos⟩ γ hγK hγ0
    let ε := seshadriConstant b S μ z
    have hε_mem := (mem_seshadriThresholdSet_iff b).mp
      (seshadriConstant_mem_seshadriThresholdSet b hμ_nonneg hμ_ex hznaf)
    let ψ : (ℝ ⊗[ℤ] RightNumericalQuotient b) →ₗ[ℝ] ℝ :=
      (numericalPairing b).baseChangePairing ℝ z - ε • φ
    have hcont_pz : Continuous fun w : ℝ ⊗[ℤ] RightNumericalQuotient b ↦
        (numericalPairing b).baseChangePairing ℝ z w :=
      hp_cont.comp (continuous_const.prodMk continuous_id)
    have hψ_cont : Continuous ψ := hcont_pz.sub (continuous_const.smul hφ_cont)
    let P : PointedCone ℝ (ℝ ⊗[ℤ] RightNumericalQuotient b) :=
      { carrier := {w | 0 ≤ ψ w}
        zero_mem' := by simp
        add_mem' := fun {u v} hu hv ↦ by simp only [Set.mem_ofPred, map_add]; exact add_nonneg hu hv
        smul_mem' := fun c w hw ↦ by
          simp only [Set.mem_ofPred, ← Nonneg.coe_smul, map_smul, smul_eq_mul]
          exact mul_nonneg c.2 hw }
    have hgen_sub :
        (fun y ↦ (1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y) '' S ⊆
          (P : Set (ℝ ⊗[ℤ] RightNumericalQuotient b)) := by
      rintro _ ⟨y, hyS, rfl⟩
      change 0 ≤ ψ ((1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y)
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hpair, sub_nonneg]
      exact hε_mem.2 y hyS
    have hmori_sub :
        (moriCone b S : Set (ℝ ⊗[ℤ] RightNumericalQuotient b)) ⊆
          (P : Set (ℝ ⊗[ℤ] RightNumericalQuotient b)) := by
      intro w hw
      have hw' : w ∈ PointedCone.hull ℝ
          ((fun y ↦ (1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y) '' S) :=
        moriCone_def b S ▸ hw
      exact Submodule.span_le.mpr hgen_sub hw'
    have hK_sub :
        (K : Set (ℝ ⊗[ℤ] RightNumericalQuotient b)) ⊆
          (P : Set (ℝ ⊗[ℤ] RightNumericalQuotient b)) :=
      closure_minimal hmori_sub (isClosed_Ici.preimage hψ_cont)
    have hψ_nonneg : 0 ≤ ψ γ := hK_sub hγK
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_nonneg] at hψ_nonneg
    exact (mul_pos hε_pos (hφ_pos γ hγK hγ0)).trans_le hψ_nonneg

end SeshadriCriterion

end TauCeti

/-! ### Part 4: Scheme Blowup Exceptional Intersection Law and Projective Line Witnesses -/

section BlowupIntersectionLaw

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u
variable (k : Type u) [Field k] {X C : Scheme.{u}} [C.Over (Spec (.of k))]
variable (I : X.IdealSheafData) (ι : C ⟶ I.blowup)
variable [IsIntegral C] [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]

/-- **Scheme blowup exceptional intersection identity**: on a proper integral curve `ι : C ⟶ Bl_I X`
over `k` along which the exceptional ideal sheaf `I.comap I.blowupToBase` pulls back to an effective
Cartier ideal sheaf, for every `a : LineBundleClass X` and `p, q : ℕ`,
`(((π^* a)^q * [ℰ]^p) · C)_k = q (a · (ι ≫ π))_k - p dim_k Γ(V(ι⁻¹ ℰ), 𝒪)`. -/
theorem intersectionNumber_blowup_exceptional
    (hEC : ((I.comap I.blowupToBase).comap ι).IsEffectiveCartier)
    (a : LineBundleClass X) (p q : ℕ) :
    intersectionNumber k ι
      ((pullback I.blowupToBase a) ^ q *
        (mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf) ^ p) =
      (q : ℤ) * intersectionNumber k (ι ≫ I.blowupToBase) a -
        (p : ℤ) * ((((I.comap I.blowupToBase).comap ι).subschemeι ≫
          C ↘ Spec (.of k)).finrank default : ℤ) := by
  rw [intersectionNumber_mul_of_isIntegral, intersectionNumber_pow_of_isIntegral,
    intersectionNumber_pow_of_isIntegral, intersectionNumber_pullback,
    intersectionNumber_mk_toInvertibleSheaf k ι I.isEffectiveCartier_comap_blowupToBase hEC default]
  ring

/-- **Scheme blowup nef-threshold ratio criterion**: for `0 < q`, `((π^* a)^q * [ℰ]^p · C)_k ≥ 0`
holds if and only if `(p / q) * dim_k Γ(V(ι⁻¹ ℰ), 𝒪) ≤ (a · (ι ≫ π))_k` in `ℝ`. -/
theorem intersectionNumber_blowup_exceptional_nonneg_iff
    (hEC : ((I.comap I.blowupToBase).comap ι).IsEffectiveCartier)
    (a : LineBundleClass X) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    0 ≤ intersectionNumber k ι
      ((pullback I.blowupToBase a) ^ q *
        (mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf) ^ p) ↔
      ((p : ℝ) / (q : ℝ)) *
        ((((I.comap I.blowupToBase).comap ι).subschemeι ≫
          C ↘ Spec (.of k)).finrank default : ℝ) ≤
        (intersectionNumber k (ι ≫ I.blowupToBase) a : ℝ) := by
  rw [intersectionNumber_blowup_exceptional k I ι hEC a p q, sub_nonneg]
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [div_mul_eq_mul_div, div_le_iff₀ hqR]
  constructor
  · intro h
    have hR : ((p : ℝ) * ((((I.comap I.blowupToBase).comap ι).subschemeι ≫
        C ↘ Spec (.of k)).finrank default : ℝ)) ≤
      (q : ℝ) * (intersectionNumber k (ι ≫ I.blowupToBase) a : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    have hR : ((p : ℝ) * ((((I.comap I.blowupToBase).comap ι).subschemeι ≫
        C ↘ Spec (.of k)).finrank default : ℝ)) ≤
      (q : ℝ) * (intersectionNumber k (ι ≫ I.blowupToBase) a : ℝ) := by linarith
    exact_mod_cast hR

end TauCeti.AlgebraicGeometry.LineBundleClass

end BlowupIntersectionLaw

section ProjectiveLineSeshadri

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u
variable (k : Type u) [Field k]

private theorem tmul_twistingSheaf_mem_nefCone (n : ℕ) :
    (1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk
      (LineBundleClass.curveFamilyPairing k (fun _ : Unit ↦ 𝟙 (projectiveLine k)))
      (Additive.ofMul (LineBundleClass.mk
        (⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (n : ℤ),
          inferInstance⟩ : InvertibleSheaf (projectiveLine k)))) ∈
    TauCeti.nefCone
      (LineBundleClass.curveFamilyPairing k (fun _ : Unit ↦ 𝟙 (projectiveLine k)))
      {Finsupp.single () (1 : ℤ)} := by
  rw [TauCeti.mem_nefCone_iff]
  rintro y hy
  rcases Set.mem_singleton_iff.mp hy with rfl
  rw [TauCeti.realLeftNumericalPairing_tmul_mk, one_mul,
    LineBundleClass.curveFamilyPairing_single, one_mul, toMul_ofMul,
    LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_id,
    LineBundleClass.eulerDegree_mk, eulerDegree_twistingSheaf]
  exact_mod_cast Nat.zero_le n

/-- On `projectiveLine k` paired with the identity curve `fun _ : Unit ↦ 𝟙 (projectiveLine k)` and
unit multiplicity `fun _ ↦ (1 : ℝ)`, the Seshadri constant of `1 ⊗ [𝒪(n)]` (`n : ℕ`) equals `n`. -/
theorem seshadriConstant_twistingSheaf (n : ℕ) :
    TauCeti.seshadriConstant
      (LineBundleClass.curveFamilyPairing k (fun _ : Unit ↦ 𝟙 (projectiveLine k)))
      {Finsupp.single () (1 : ℤ)}
      (fun _ ↦ (1 : ℝ))
      ((1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk
        (LineBundleClass.curveFamilyPairing k (fun _ : Unit ↦ 𝟙 (projectiveLine k)))
        (Additive.ofMul (LineBundleClass.mk
          (⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (n : ℤ),
            inferInstance⟩ : InvertibleSheaf (projectiveLine k))))) = (n : ℝ) := by
  let b := LineBundleClass.curveFamilyPairing k (fun _ : Unit ↦ 𝟙 (projectiveLine k))
  let y₀ : Unit →₀ ℤ := Finsupp.single () 1
  let L_n : InvertibleSheaf (projectiveLine k) :=
    ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (n : ℤ),
      inferInstance⟩
  let z : ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b :=
    (1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk b (Additive.ofMul (LineBundleClass.mk L_n))
  have hpair : TauCeti.realLeftNumericalPairing b z y₀ = (n : ℝ) := by
    rw [TauCeti.realLeftNumericalPairing_tmul_mk, one_mul,
      LineBundleClass.curveFamilyPairing_single, one_mul, toMul_ofMul,
      LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_id,
      LineBundleClass.eulerDegree_mk, eulerDegree_twistingSheaf]
    norm_cast
  have hznaf : z ∈ TauCeti.nefCone b {y₀} := by
    rw [TauCeti.mem_nefCone_iff]
    rintro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    rw [hpair]
    exact Nat.cast_nonneg n
  have hμ_nonneg : ∀ y ∈ ({y₀} : Set (Unit →₀ ℤ)), 0 ≤ (1 : ℝ) := fun _ _ ↦ zero_le_one
  have hμ_pos : ∃ y ∈ ({y₀} : Set (Unit →₀ ℤ)), 0 < (1 : ℝ) :=
    ⟨y₀, Set.mem_singleton y₀, zero_lt_one⟩
  change TauCeti.seshadriConstant b {y₀} (fun _ ↦ (1 : ℝ)) z = (n : ℝ)
  rw [TauCeti.seshadriConstant_eq_sInf b hμ_nonneg hμ_pos hznaf]
  have hset : TauCeti.seshadriRatioSet b {y₀} (fun _ ↦ (1 : ℝ)) z = {(n : ℝ)} := by
    ext r
    rw [TauCeti.mem_seshadriRatioSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, _, rfl⟩
      rcases Set.mem_singleton_iff.mp hy with rfl
      rw [hpair, div_one]
    · rintro rfl
      exact ⟨y₀, Set.mem_singleton y₀, zero_lt_one, by rw [hpair, div_one]⟩
  rw [hset, csInf_singleton]

/-- On `projectiveLine k`, the Seshadri constant of `1 ⊗ [𝒪(1)]` is `1 > 0`. -/
theorem seshadriConstant_twistingSheaf_one_pos :
    0 < TauCeti.seshadriConstant
      (LineBundleClass.curveFamilyPairing k (fun _ : Unit ↦ 𝟙 (projectiveLine k)))
      {Finsupp.single () (1 : ℤ)}
      (fun _ ↦ (1 : ℝ))
      ((1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk
        (LineBundleClass.curveFamilyPairing k (fun _ : Unit ↦ 𝟙 (projectiveLine k)))
        (Additive.ofMul (LineBundleClass.mk
          (⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (1 : ℤ),
            inferInstance⟩ : InvertibleSheaf (projectiveLine k))))) := by
  have h := seshadriConstant_twistingSheaf k 1
  norm_num at h
  linarith

/-- On `projectiveLine k`, the Seshadri constant of `1 ⊗ [𝒪(0)]` is `0`. -/
theorem seshadriConstant_twistingSheaf_zero :
    TauCeti.seshadriConstant
      (LineBundleClass.curveFamilyPairing k (fun _ : Unit ↦ 𝟙 (projectiveLine k)))
      {Finsupp.single () (1 : ℤ)}
      (fun _ ↦ (1 : ℝ))
      ((1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk
        (LineBundleClass.curveFamilyPairing k (fun _ : Unit ↦ 𝟙 (projectiveLine k)))
        (Additive.ofMul (LineBundleClass.mk
          (⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (0 : ℤ),
            inferInstance⟩ : InvertibleSheaf (projectiveLine k))))) = 0 := by
  simpa using seshadriConstant_twistingSheaf k 0

/-- Active positive Seshadri-constant witness on `projectiveLine ℚ`. -/
theorem exists_seshadriConstant_pos_rat :
    ∃ z ∈ TauCeti.nefCone
        (LineBundleClass.curveFamilyPairing ℚ (fun _ : Unit ↦ 𝟙 (projectiveLine ℚ)))
        {Finsupp.single () (1 : ℤ)},
      0 < TauCeti.seshadriConstant
        (LineBundleClass.curveFamilyPairing ℚ (fun _ : Unit ↦ 𝟙 (projectiveLine ℚ)))
        {Finsupp.single () (1 : ℤ)} (fun _ ↦ (1 : ℝ)) z :=
  ⟨_, tmul_twistingSheaf_mem_nefCone ℚ 1, seshadriConstant_twistingSheaf_one_pos ℚ⟩

/-- Active boundary Seshadri-constant witness on `projectiveLine ℚ` (`z ∈ nefCone` with
`seshadriConstant = 0`). -/
theorem exists_seshadriConstant_eq_zero_rat :
    ∃ z ∈ TauCeti.nefCone
        (LineBundleClass.curveFamilyPairing ℚ (fun _ : Unit ↦ 𝟙 (projectiveLine ℚ)))
        {Finsupp.single () (1 : ℤ)},
      TauCeti.seshadriConstant
        (LineBundleClass.curveFamilyPairing ℚ (fun _ : Unit ↦ 𝟙 (projectiveLine ℚ)))
        {Finsupp.single () (1 : ℤ)} (fun _ ↦ (1 : ℝ)) z = 0 :=
  ⟨_, tmul_twistingSheaf_mem_nefCone ℚ 0, seshadriConstant_twistingSheaf_zero ℚ⟩

end TauCeti.AlgebraicGeometry.projectiveLine

end ProjectiveLineSeshadri

end
