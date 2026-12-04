module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import PaperLib.Analysis.Normed.GowersSpace.Weights
public import PaperLib.Analysis.UnconditionalBasisRigidity.Tightness

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Gowers' Tight-by-Support Banach Space Carrier, Coordinate Projections, and Unconditional Basis

This module constructs Gowers' (1994) sequence Banach space `GowersSpace 𝕜` over `[RCLike 𝕜]`
from the coded functional family `IsValidFunc`, establishes its completeness and normalized
`1`-unconditional Schauder basis `gowersBasis 𝕜`, and develops arbitrary-subset coordinate
projections `coordProj S`:

1. **Extended norm** (`PaperLib.GowersTight.gowersENorm`): supremum of nonnegative pairings
   against `IsValidFunc` syntax trees, with subadditivity, scalar homogeneity, coordinatewise
   modulus monotonicity, finite-range continuity from below, and unit-vector normalization.
2. **Banach space and normalized unconditional basis** (`GowersSpace`, `seqVal`, `gowersBasis`,
   `coordProj`): sequence space in the universe of `𝕜`, equipped with normed-space and
   completeness instances, normalized `UnconditionalSchauderBasis ℕ 𝕜 (GowersSpace 𝕜)`,
   contractive subset projections `coordProj S`, and the Schlumprecht block lower bound
   `norm_sum_ge_div_schlumprechtWeight`.

## Main definitions

- `PaperLib.GowersTight.seqRestrict`, `PaperLib.GowersTight.gowersENorm`: coordinate restriction and
  extended Gowers norm on `ℕ → 𝕜`.
- `PaperLib.GowersTight.GowersSpace`, `PaperLib.GowersTight.seqVal`: Gowers' Banach space carrier
  and underlying sequence projection, with `NormedAddCommGroup`, `NormedSpace 𝕜`, and
  `CompleteSpace` instances.
- `PaperLib.GowersTight.pairFunc`, `PaperLib.GowersTight.coordProj`,
  `PaperLib.GowersTight.basisVec`, `PaperLib.GowersTight.coordCLM`,
  `PaperLib.GowersTight.gowersBasis`: functional pairings, subset coordinate projections, and
  canonical unconditional Schauder basis.

## Main results

- `PaperLib.GowersTight.isNormalized_gowersBasis`: normalization of `gowersBasis 𝕜`.
- `PaperLib.GowersTight.norm_coordProj_le`,
  `PaperLib.GowersTight.mem_basisSpan_iff_coordProj_eq`: contractivity and range characterization of
  arbitrary-subset coordinate projections.
- `PaperLib.GowersTight.exists_validFunc_pairFunc_gt`,
  `PaperLib.GowersTight.norm_sum_ge_div_schlumprechtWeight`: norm attainment by valid functionals
  and Schlumprecht block lower bound.

## References

* W. T. Gowers, *A solution to Banach's hyperplane problem*, Bull. London Math. Soc. **26**
  (1994), 523–530, doi:10.1112/blms/26.6.523.
-/

public section

noncomputable section

open Filter Finset Function Set Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.GowersTight

/-! ### Section 1: Coordinate Restriction and Extended Gowers Norm -/

/-- Coordinate restriction of a scalar sequence `x : ℕ → α` to an arbitrary set `S : Set ℕ`. -/
def seqRestrict {α : Type*} [Zero α] (S : Set ℕ) (x : ℕ → α) : ℕ → α := by
  classical
  exact fun n ↦ if n ∈ S then x n else 0

/-- Pointwise formula for `seqRestrict`. -/
theorem seqRestrict_apply {α : Type*} [Zero α] (S : Set ℕ) (x : ℕ → α) (n : ℕ) :
    seqRestrict S x n = (by classical exact if n ∈ S then x n else 0) := by
  rfl

/-- `seqRestrict` preserves the zero sequence. -/
@[simp]
theorem seqRestrict_zero {α : Type*} [Zero α] (S : Set ℕ) :
    seqRestrict S (0 : ℕ → α) = 0 := by
  classical
  ext n
  simp [seqRestrict]

/-- `seqRestrict` is additive. -/
@[simp]
theorem seqRestrict_add {α : Type*} [AddZeroClass α] (S : Set ℕ) (x y : ℕ → α) :
    seqRestrict S (x + y) = seqRestrict S x + seqRestrict S y := by
  classical
  ext n
  dsimp [seqRestrict]
  split_ifs
  · rfl
  · simp

/-- `seqRestrict` commutes with scalar multiplication. -/
@[simp]
theorem seqRestrict_smul {R α : Type*} [Zero α] [SMulZeroClass R α] (S : Set ℕ) (c : R)
    (x : ℕ → α) : seqRestrict S (c • x) = c • seqRestrict S x := by
  classical
  ext n
  dsimp [seqRestrict]
  split_ifs
  · rfl
  · simp

/-- Composition of `seqRestrict` along two sets equals restriction to their intersection. -/
theorem seqRestrict_seqRestrict {α : Type*} [Zero α] (S T : Set ℕ) (x : ℕ → α) :
    seqRestrict S (seqRestrict T x) = seqRestrict (S ∩ T) x := by
  classical
  ext n
  dsimp [seqRestrict]
  by_cases hS : n ∈ S
  · by_cases hT : n ∈ T
    · simp [hS, hT]
    · simp [hS, hT]
  · simp [hS]

/-- Extended Gowers norm `⨆ (φ : PreFunc) (_ : IsValidFunc φ), ∑ n ∈ suppFunc φ, ...` on
scalar sequences `ℕ → 𝕜`. -/
def gowersENorm {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (x : ℕ → 𝕜) : ℝ≥0∞ :=
  ⨆ (φ : PreFunc) (_ : IsValidFunc φ),
    ∑ n ∈ suppFunc φ, ENNReal.ofReal (evalFunc φ n) * ‖x n‖ₑ

/-- Definitional formula for `gowersENorm`. -/
theorem gowersENorm_def {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (x : ℕ → 𝕜) :
    gowersENorm x = ⨆ (φ : PreFunc) (_ : IsValidFunc φ),
      ∑ n ∈ suppFunc φ, ENNReal.ofReal (evalFunc φ n) * ‖x n‖ₑ := by
  rfl

section ENormAPI

variable {𝕜 : Type*} [NormedField 𝕜]

/-- At `0`, `gowersENorm 0 = 0`. -/
@[simp]
theorem gowersENorm_zero : gowersENorm (0 : ℕ → 𝕜) = 0 := by
  simp [gowersENorm]

/-- Coordinatewise modulus domination implies `gowersENorm` domination. -/
theorem gowersENorm_mono {x y : ℕ → 𝕜} (h : ∀ n, ‖x n‖ ≤ ‖y n‖) :
    gowersENorm x ≤ gowersENorm y := by
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ ?_
  refine le_iSup_of_le φ (le_iSup_of_le hφ (Finset.sum_le_sum fun n _ ↦ ?_))
  refine mul_le_mul_right ?_ _
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h n)

/-- Triangle inequality for `gowersENorm`. -/
theorem gowersENorm_add_le (x y : ℕ → 𝕜) :
    gowersENorm (x + y) ≤ gowersENorm x + gowersENorm y := by
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ ?_
  calc ∑ n ∈ suppFunc φ, ENNReal.ofReal (evalFunc φ n) * ‖(x + y) n‖ₑ
      ≤ ∑ n ∈ suppFunc φ,
          (ENNReal.ofReal (evalFunc φ n) * ‖x n‖ₑ +
            ENNReal.ofReal (evalFunc φ n) * ‖y n‖ₑ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [← mul_add]
        exact mul_le_mul_right (eNorm_add_le (x n) (y n)) _
    _ = (∑ n ∈ suppFunc φ, ENNReal.ofReal (evalFunc φ n) * ‖x n‖ₑ) +
          (∑ n ∈ suppFunc φ, ENNReal.ofReal (evalFunc φ n) * ‖y n‖ₑ) :=
        Finset.sum_add_distrib
    _ ≤ gowersENorm x + gowersENorm y :=
        add_le_add (le_iSup_of_le φ (le_iSup_of_le hφ le_rfl))
          (le_iSup_of_le φ (le_iSup_of_le hφ le_rfl))

/-- Scalar homogeneity of `gowersENorm`. -/
theorem gowersENorm_smul (c : 𝕜) (x : ℕ → 𝕜) :
    gowersENorm (c • x) = ‖c‖ₑ * gowersENorm x := by
  rw [gowersENorm, gowersENorm, ENNReal.mul_iSup]
  refine iSup_congr fun φ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul]
  ring

/-- Each coordinate is bounded in extended norm by `gowersENorm x`. -/
theorem enorm_coord_le_gowersENorm (x : ℕ → 𝕜) (n : ℕ) :
    ‖x n‖ₑ ≤ gowersENorm x := by
  refine le_iSup_of_le (.basis n) (le_iSup_of_le (isValidFunc_basis n) ?_)
  have hmem : n ∈ suppFunc (.basis n) := by
    rw [mem_suppFunc_iff, evalFunc_basis_self]
    exact one_ne_zero
  calc ‖x n‖ₑ = ENNReal.ofReal (evalFunc (.basis n) n) * ‖x n‖ₑ := by
        rw [evalFunc_basis_self, ENNReal.ofReal_one, one_mul]
    _ ≤ ∑ m ∈ suppFunc (.basis n), ENNReal.ofReal (evalFunc (.basis n) m) * ‖x m‖ₑ :=
        Finset.single_le_sum
          (f := fun m ↦ ENNReal.ofReal (evalFunc (.basis n) m) * ‖x m‖ₑ)
          (fun _ _ ↦ zero_le) hmem

/-- Upper bound `gowersENorm x ≤ ∑ n ∈ S, ‖x n‖ₑ` for any sequence supported in `S : Finset ℕ`. -/
theorem gowersENorm_le_sum_of_support {x : ℕ → 𝕜} (S : Finset ℕ)
    (hS : ∀ n, n ∉ S → x n = 0) :
    gowersENorm x ≤ ∑ n ∈ S, ‖x n‖ₑ := by
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ ?_
  have hsub : ∑ n ∈ suppFunc φ, ENNReal.ofReal (evalFunc φ n) * ‖x n‖ₑ =
      ∑ n ∈ suppFunc φ ∩ S, ENNReal.ofReal (evalFunc φ n) * ‖x n‖ₑ := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun n hn hnot ↦ ?_
    have hnS : n ∉ S := fun h ↦ hnot (Finset.mem_inter.mpr ⟨hn, h⟩)
    simp [hS n hnS]
  rw [hsub]
  calc ∑ n ∈ suppFunc φ ∩ S, ENNReal.ofReal (evalFunc φ n) * ‖x n‖ₑ
      ≤ ∑ n ∈ suppFunc φ ∩ S, 1 * ‖x n‖ₑ := by
        refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right ?_ zero_le
        simpa using ENNReal.ofReal_le_ofReal (evalFunc_le_one hφ n)
    _ ≤ ∑ n ∈ S, 1 * ‖x n‖ₑ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ zero_le
    _ = ∑ n ∈ S, ‖x n‖ₑ := by simp

/-- Every standard unit vector `Pi.single n 1` has `gowersENorm` equal to `1`. -/
@[simp]
theorem gowersENorm_single (n : ℕ) : gowersENorm (Pi.single n (1 : 𝕜)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine (gowersENorm_le_sum_of_support {n} fun m hm ↦ ?_).trans_eq (by simp)
    have hmn : m ≠ n := by simpa using hm
    exact Pi.single_eq_of_ne hmn 1
  · simpa using enorm_coord_le_gowersENorm (Pi.single n (1 : 𝕜)) n

/-- Continuity from below of `gowersENorm` along initial segments `Finset.range N`. -/
theorem gowersENorm_eq_iSup_range (x : ℕ → 𝕜) :
    gowersENorm x = ⨆ N : ℕ, gowersENorm (seqRestrict (Finset.range N : Set ℕ) x) := by
  classical
  refine le_antisymm (iSup_le fun φ ↦ iSup_le fun hφ ↦ ?_) (iSup_le fun N ↦ ?_)
  · let N : ℕ := (suppFunc φ).sup id + 1
    refine le_iSup_of_le N (le_iSup_of_le φ (le_iSup_of_le hφ (le_of_eq ?_)))
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n < N := by
      have hle : n ≤ (suppFunc φ).sup id := Finset.le_sup (f := id) hn
      omega
    simp [seqRestrict, hnN]
  · exact gowersENorm_mono fun n ↦ by
      dsimp [seqRestrict]
      split_ifs
      · exact le_rfl
      · simp

end ENormAPI

/-! ### Section 2: `GowersSpace 𝕜`, Normed Space Instances, and Normalized Unconditional Basis -/

/-- Gowers' tight-by-support sequence Banach space over `𝕜` (in the universe of `𝕜`). -/
structure GowersSpace (𝕜 : Type*) [RCLike 𝕜] where
  /-- Underlying scalar sequence of an element of `GowersSpace 𝕜`. -/
  toSeq : ℕ → 𝕜
  /-- Finiteness of `gowersENorm` on the underlying scalar sequence. -/
  gowersENorm_lt_top : gowersENorm toSeq < ⊤

/-- Underlying scalar sequence of an element of `GowersSpace 𝕜`. -/
@[expose]
def seqVal {𝕜 : Type*} [RCLike 𝕜] (x : GowersSpace 𝕜) : ℕ → 𝕜 :=
  x.toSeq

/-- Finiteness of `gowersENorm (seqVal x)` for every `x : GowersSpace 𝕜`. -/
theorem gowersENorm_seqVal_lt_top {𝕜 : Type*} [RCLike 𝕜] (x : GowersSpace 𝕜) :
    gowersENorm (seqVal x) < ⊤ :=
  x.gowersENorm_lt_top

/-- Constructor of `GowersSpace 𝕜` from a sequence `f : ℕ → 𝕜` with `gowersENorm f < ⊤`. -/
@[expose]
def mkGowers {𝕜 : Type*} [RCLike 𝕜] (f : ℕ → 𝕜) (hf : gowersENorm f < ⊤) : GowersSpace 𝕜 :=
  ⟨f, hf⟩

/-- Evaluation of `seqVal` on `mkGowers f hf`. -/
@[simp]
theorem seqVal_mkGowers {𝕜 : Type*} [RCLike 𝕜] (f : ℕ → 𝕜) (hf : gowersENorm f < ⊤) :
    seqVal (mkGowers f hf) = f := by
  rfl

/-- Extensionality on `GowersSpace 𝕜` via `seqVal`. -/
@[ext]
theorem GowersSpace.ext {𝕜 : Type*} [RCLike 𝕜] {x y : GowersSpace 𝕜}
    (h : ∀ n, seqVal x n = seqVal y n) : x = y := by
  cases x
  cases y
  congr
  exact funext h

section NormedGroupDef

/-- `NormedAddCommGroup` structure on `GowersSpace 𝕜`. -/
instance instNormedAddCommGroupGowersSpace (𝕜 : Type*) [RCLike 𝕜] :
    NormedAddCommGroup (GowersSpace 𝕜) :=
  let _ : AddCommGroup (GowersSpace 𝕜) :=
    { zero := mkGowers 0 (by simp)
      add := fun x y ↦ mkGowers (seqVal x + seqVal y)
        (lt_of_le_of_lt (gowersENorm_add_le (seqVal x) (seqVal y))
          (ENNReal.add_lt_top.mpr ⟨gowersENorm_seqVal_lt_top x, gowersENorm_seqVal_lt_top y⟩))
      neg := fun x ↦ mkGowers (-seqVal x)
        (lt_of_le_of_lt (gowersENorm_mono fun n ↦ (norm_neg (seqVal x n)).le)
          (gowersENorm_seqVal_lt_top x))
      sub := fun x y ↦ mkGowers (seqVal x - seqVal y) (by
        rw [sub_eq_add_neg]
        exact lt_of_le_of_lt (gowersENorm_add_le (seqVal x) (-seqVal y))
          (ENNReal.add_lt_top.mpr ⟨gowersENorm_seqVal_lt_top x,
            lt_of_le_of_lt (gowersENorm_mono fun n ↦ (norm_neg (seqVal y n)).le)
              (gowersENorm_seqVal_lt_top y)⟩))
      nsmul := fun n x ↦ mkGowers (n • seqVal x) (by
        have hsm : n • seqVal x = (n : 𝕜) • seqVal x := by
          ext k
          simp [nsmul_eq_mul]
        rw [hsm, gowersENorm_smul]
        exact ENNReal.mul_lt_top eNorm_lt_top (gowersENorm_seqVal_lt_top x))
      zsmul := fun z x ↦ mkGowers (z • seqVal x) (by
        have hsm : z • seqVal x = (z : 𝕜) • seqVal x := by
          ext k
          simp [zsmul_eq_mul]
        rw [hsm, gowersENorm_smul]
        exact ENNReal.mul_lt_top eNorm_lt_top (gowersENorm_seqVal_lt_top x))
      add_assoc := fun x y z ↦ GowersSpace.ext fun n ↦ add_assoc (seqVal x n) (seqVal y n)
        (seqVal z n)
      zero_add := fun x ↦ GowersSpace.ext fun n ↦ zero_add (seqVal x n)
      add_zero := fun x ↦ GowersSpace.ext fun n ↦ add_zero (seqVal x n)
      add_comm := fun x y ↦ GowersSpace.ext fun n ↦ add_comm (seqVal x n) (seqVal y n)
      neg_add_cancel := fun x ↦ GowersSpace.ext fun n ↦ neg_add_cancel (seqVal x n)
      sub_eq_add_neg := fun x y ↦ GowersSpace.ext fun n ↦ sub_eq_add_neg (seqVal x n) (seqVal y n)
      nsmul_zero := fun x ↦ GowersSpace.ext fun n ↦ congrFun (zero_nsmul (seqVal x)) n
      nsmul_succ := fun n x ↦ GowersSpace.ext fun k ↦ congrFun (succ_nsmul (seqVal x) n) k
      zsmul_zero' := fun x ↦ GowersSpace.ext fun n ↦ congrFun (zero_zsmul (seqVal x)) n
      zsmul_succ' := fun n x ↦ GowersSpace.ext fun k ↦
        congrFun (SubNegMonoid.zsmul_succ' n (seqVal x)) k
      zsmul_neg' := fun n x ↦ GowersSpace.ext fun k ↦
        congrFun (SubNegMonoid.zsmul_neg' n (seqVal x)) k }
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x : GowersSpace 𝕜 ↦ (gowersENorm (seqVal x)).toReal
      map_zero' := by
        change (gowersENorm (0 : ℕ → 𝕜)).toReal = 0
        simp
      add_le' := fun x y ↦
        (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨(gowersENorm_seqVal_lt_top x).ne, (gowersENorm_seqVal_lt_top y).ne⟩)
          (gowersENorm_add_le (seqVal x) (seqVal y))).trans_eq
          (ENNReal.toReal_add (gowersENorm_seqVal_lt_top x).ne (gowersENorm_seqVal_lt_top y).ne)
      neg' := fun x ↦ by
        change (gowersENorm (-seqVal x)).toReal = (gowersENorm (seqVal x)).toReal
        exact congrArg ENNReal.toReal (le_antisymm
          (gowersENorm_mono fun n ↦ (norm_neg (seqVal x n)).le)
          (gowersENorm_mono fun n ↦ (norm_neg (seqVal x n)).symm.le))
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h0 : gowersENorm (seqVal x) = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp hx).resolve_right (gowersENorm_seqVal_lt_top x).ne
        refine GowersSpace.ext fun n ↦ ?_
        have hle : ‖seqVal x n‖ₑ ≤ 0 := h0 ▸ enorm_coord_le_gowersENorm (seqVal x) n
        change seqVal x n = 0
        exact eNorm_eq_zero.mp (le_antisymm hle bot_le) }

/-- `Inhabited` instance on `GowersSpace 𝕜` via `0`. -/
instance instInhabitedGowersSpace (𝕜 : Type*) [RCLike 𝕜] : Inhabited (GowersSpace 𝕜) :=
  ⟨0⟩

end NormedGroupDef

section NormedSpaceDef

/-- `NormedSpace 𝕜` structure on `GowersSpace 𝕜`. -/
instance instNormedSpaceGowersSpace (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace 𝕜 (GowersSpace 𝕜) where
  smul c x := mkGowers (c • seqVal x) (by
    rw [gowersENorm_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top (gowersENorm_seqVal_lt_top x))
  one_smul x := GowersSpace.ext fun n ↦ one_smul 𝕜 (seqVal x n)
  mul_smul a b x := GowersSpace.ext fun n ↦ mul_smul a b (seqVal x n)
  smul_zero a := GowersSpace.ext fun n ↦ mul_zero a
  smul_add a x y := GowersSpace.ext fun n ↦ mul_add a (seqVal x n) (seqVal y n)
  add_smul a b x := GowersSpace.ext fun n ↦ add_mul a b (seqVal x n)
  zero_smul x := GowersSpace.ext fun n ↦ zero_mul (seqVal x n)
  norm_smul_le c x := by
    change (gowersENorm (c • seqVal x)).toReal ≤ ‖c‖ * (gowersENorm (seqVal x)).toReal
    rw [gowersENorm_smul, ENNReal.toReal_mul, toReal_eNorm]

end NormedSpaceDef

section SpaceAPI

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Coordinate evaluation of `0`. -/
@[simp]
theorem seqVal_zero (n : ℕ) : seqVal (0 : GowersSpace 𝕜) n = 0 := by
  rfl

/-- Coordinate evaluation of `x + y`. -/
@[simp]
theorem seqVal_add (x y : GowersSpace 𝕜) (n : ℕ) :
    seqVal (x + y) n = seqVal x n + seqVal y n := by
  rfl

/-- Coordinate evaluation of `-x`. -/
@[simp]
theorem seqVal_neg (x : GowersSpace 𝕜) (n : ℕ) : seqVal (-x) n = -seqVal x n := by
  rfl

/-- Coordinate evaluation of `x - y`. -/
@[simp]
theorem seqVal_sub (x y : GowersSpace 𝕜) (n : ℕ) :
    seqVal (x - y) n = seqVal x n - seqVal y n := by
  rfl

/-- Coordinate evaluation of `c • x`. -/
@[simp]
theorem seqVal_smul (c : 𝕜) (x : GowersSpace 𝕜) (n : ℕ) :
    seqVal (c • x) n = c * seqVal x n := by
  rfl

/-- Coordinate evaluation of a finite sum in `GowersSpace 𝕜`. -/
@[simp]
theorem seqVal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → GowersSpace 𝕜) (n : ℕ) :
    seqVal (∑ i ∈ s, f i) n = ∑ i ∈ s, seqVal (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, seqVal_add, ih]

/-- Norm formula on `GowersSpace 𝕜`. -/
theorem norm_def (x : GowersSpace 𝕜) : ‖x‖ = (gowersENorm (seqVal x)).toReal := by
  rfl

/-- Extended norm on `GowersSpace 𝕜` agrees with `gowersENorm (seqVal x)`. -/
theorem enorm_eq_gowersENorm (x : GowersSpace 𝕜) : ‖x‖ₑ = gowersENorm (seqVal x) := by
  rw [← ofReal_norm, norm_def]
  exact ENNReal.ofReal_toReal (gowersENorm_seqVal_lt_top x).ne

/-- Coordinatewise modulus domination implies norm domination in `GowersSpace 𝕜`. -/
theorem norm_le_of_coord_norm_le {x y : GowersSpace 𝕜}
    (h : ∀ n, ‖seqVal x n‖ ≤ ‖seqVal y n‖) : ‖x‖ ≤ ‖y‖ := by
  rw [norm_def, norm_def]
  exact ENNReal.toReal_mono (gowersENorm_seqVal_lt_top y).ne (gowersENorm_mono h)

/-- Each coordinate is bounded in norm by `‖x‖`. -/
theorem coord_norm_le_norm (x : GowersSpace 𝕜) (n : ℕ) : ‖seqVal x n‖ ≤ ‖x‖ := by
  rw [← toReal_eNorm, norm_def]
  exact ENNReal.toReal_mono (gowersENorm_seqVal_lt_top x).ne
    (enorm_coord_le_gowersENorm (seqVal x) n)

end SpaceAPI

/-- Completeness of `GowersSpace 𝕜`. -/
instance instCompleteSpaceGowersSpace (𝕜 : Type*) [RCLike 𝕜] :
    CompleteSpace (GowersSpace 𝕜) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord (n : ℕ) : ∃ l : 𝕜, Tendsto (fun a ↦ seqVal (u a) n) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete <|
      (show LipschitzWith 1 (fun z : GowersSpace 𝕜 ↦ seqVal z n) from fun x y ↦ by
        simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal (by simpa using coord_norm_le_norm (x - y) n))
      |>.uniformContinuous.comp_cauchySeq hu
  choose x hx using hcoord
  have htail (ε : ℝ) (hε : 0 < ε) : ∃ A : ℕ, ∀ a ≥ A,
      gowersENorm (x - seqVal (u a)) ≤ ENNReal.ofReal ε := by
    obtain ⟨A, hA⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨A, fun a ha ↦ ?_⟩
    rw [gowersENorm_eq_iSup_range]
    refine iSup_le fun N ↦ ?_
    have hsplit (b : ℕ) :
        gowersENorm (seqRestrict (Finset.range N : Set ℕ) (x - seqVal (u a))) ≤
        (∑ n ∈ Finset.range N, ‖x n - seqVal (u b) n‖ₑ) +
          gowersENorm (seqVal (u b) - seqVal (u a)) := by
      have hdecomp : seqRestrict (Finset.range N : Set ℕ) (x - seqVal (u a)) =
          seqRestrict (Finset.range N : Set ℕ) (x - seqVal (u b)) +
          seqRestrict (Finset.range N : Set ℕ) (seqVal (u b) - seqVal (u a)) := by
        classical
        ext n
        dsimp [seqRestrict]
        split_ifs
        · abel
        · simp
      rw [hdecomp]
      refine (gowersENorm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (gowersENorm_le_sum_of_support (Finset.range N) fun n hn ↦ ?_).trans ?_
        · classical
          have hnlt : ¬ (n < N) := Finset.mem_range.not.mp hn
          simp [seqRestrict, hnlt]
        · refine Finset.sum_le_sum fun n hn ↦ ?_
          classical
          have hnlt : n < N := Finset.mem_range.mp hn
          simp [seqRestrict, hnlt]
      · refine gowersENorm_mono fun n ↦ ?_
        classical
        dsimp [seqRestrict]
        split_ifs
        · exact le_rfl
        · simp
    have htend_all : ∀ M : ℕ,
        Tendsto (fun b ↦ ∑ n ∈ Finset.range M, ‖x n - seqVal (u b) n‖ₑ) atTop (𝓝 0) := by
      have hterm (n : ℕ) : Tendsto (fun b ↦ ‖x n - seqVal (u b) n‖ₑ) atTop (𝓝 0) := by
        have hsub : Tendsto (fun b ↦ x n - seqVal (u b) n) atTop (𝓝 0) := by
          simpa [sub_self] using (tendsto_const_nhds (x := x n)).sub (hx n)
        simpa using hsub.eNorm
      intro M
      induction M with
      | zero => simp
      | succ K ih => simpa [Finset.sum_range_succ] using ih.add (hterm K)
    refine ge_of_tendsto (by simpa only [zero_add] using (htend_all N).add tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop A] with b hb
    refine (hsplit b).trans (add_le_add le_rfl ?_)
    have hcoe : seqVal (u b) - seqVal (u a) = seqVal (u b - u a) := rfl
    rw [hcoe, ← enorm_eq_gowersENorm (u b - u a), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (dist_eq_norm (u b) (u a) ▸ (hA b hb a ha).le)
  obtain ⟨A₀, hA₀⟩ := htail 1 zero_lt_one
  have hxmem : gowersENorm x < ⊤ := by
    have heq : x = (x - seqVal (u A₀)) + seqVal (u A₀) := by
      ext n
      simp
    rw [heq]
    exact lt_of_le_of_lt (gowersENorm_add_le _ _)
      (ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (hA₀ A₀ le_rfl) ENNReal.ofReal_lt_top,
        gowersENorm_seqVal_lt_top (u A₀)⟩)
  refine ⟨mkGowers x hxmem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨A, hA⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨A, fun a ha ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_def]
  have hcoe : seqVal (mkGowers x hxmem - u a) = x - seqVal (u a) := rfl
  rw [hcoe]
  have hlt2 : (ENNReal.ofReal (ε / 2)).toReal < ε := by
    rw [ENNReal.toReal_ofReal (half_pos hε).le]
    linarith
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA a ha)).trans_lt hlt2

section BasisAndBlocking

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Section 3: Pairing with `PreFunc`, Coordinate Projections, and Basis -/

/-- Nonnegative coordinate-modulus pairing between `φ : PreFunc` and `x : GowersSpace 𝕜`. -/
def pairFunc (φ : PreFunc) (x : GowersSpace 𝕜) : ℝ :=
  ∑ n ∈ suppFunc φ, evalFunc φ n * ‖seqVal x n‖

/-- Definitional formula for `pairFunc φ x`. -/
theorem pairFunc_def (φ : PreFunc) (x : GowersSpace 𝕜) :
    pairFunc φ x = ∑ n ∈ suppFunc φ, evalFunc φ n * ‖seqVal x n‖ := by
  rfl

/-- Nonnegativity of `pairFunc φ x`. -/
theorem pairFunc_nonneg (φ : PreFunc) (x : GowersSpace 𝕜) : 0 ≤ pairFunc φ x :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (evalFunc_nonneg φ n) (norm_nonneg _)

/-- Every valid functional `φ` satisfies `pairFunc φ x ≤ ‖x‖`. -/
theorem pairFunc_le_norm {φ : PreFunc} (hφ : IsValidFunc φ) (x : GowersSpace 𝕜) :
    pairFunc φ x ≤ ‖x‖ := by
  have henn : ENNReal.ofReal (pairFunc φ x) ≤ gowersENorm (seqVal x) := by
    rw [pairFunc, ENNReal.ofReal_sum_of_nonneg
      (fun n _ ↦ mul_nonneg (evalFunc_nonneg φ n) (norm_nonneg _))]
    refine le_iSup_of_le φ (le_iSup_of_le hφ (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)))
    rw [ENNReal.ofReal_mul (evalFunc_nonneg φ n), ofReal_norm]
  have hto := ENNReal.toReal_mono (gowersENorm_seqVal_lt_top x).ne henn
  rwa [ENNReal.toReal_ofReal (pairFunc_nonneg φ x), ← norm_def] at hto

/-- Norm attainment from below: for every `c < ‖x‖`, some valid `φ` satisfies `c < pairFunc φ x`. -/
theorem exists_validFunc_pairFunc_gt (x : GowersSpace 𝕜) {c : ℝ} (hc : c < ‖x‖) :
    ∃ φ : PreFunc, IsValidFunc φ ∧ c < pairFunc φ x := by
  by_cases hc0 : c < 0
  · exact ⟨.zero, isValidFunc_zero, lt_of_lt_of_le hc0 (pairFunc_nonneg .zero x)⟩
  · push Not at hc0
    have hlt : ENNReal.ofReal c < gowersENorm (seqVal x) := by
      rw [← enorm_eq_gowersENorm, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hc0 hc)).mpr hc
    rw [gowersENorm_def, lt_iSup_iff] at hlt
    obtain ⟨φ, hlt'⟩ := hlt
    rw [lt_iSup_iff] at hlt'
    obtain ⟨hφ, hsum⟩ := hlt'
    refine ⟨φ, hφ, ?_⟩
    have heq : ∑ n ∈ suppFunc φ, ENNReal.ofReal (evalFunc φ n) * ‖seqVal x n‖ₑ =
        ENNReal.ofReal (pairFunc φ x) := by
      rw [pairFunc, ENNReal.ofReal_sum_of_nonneg
        (fun n _ ↦ mul_nonneg (evalFunc_nonneg φ n) (norm_nonneg _))]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [ENNReal.ofReal_mul (evalFunc_nonneg φ n), ofReal_norm]
    rw [heq] at hsum
    exact (ENNReal.ofReal_lt_iff_lt_toReal hc0 ENNReal.ofReal_ne_top).mp hsum
      |>.trans_eq (ENNReal.toReal_ofReal (pairFunc_nonneg φ x))

/-- Subadditivity of `pairFunc φ`. -/
theorem pairFunc_add_le (φ : PreFunc) (x y : GowersSpace 𝕜) :
    pairFunc φ (x + y) ≤ pairFunc φ x + pairFunc φ y := by
  rw [pairFunc, pairFunc, pairFunc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [seqVal_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le (seqVal x n) (seqVal y n)) (evalFunc_nonneg φ n)

/-- Scalar homogeneity of `pairFunc φ`. -/
theorem pairFunc_smul (φ : PreFunc) (c : 𝕜) (x : GowersSpace 𝕜) :
    pairFunc φ (c • x) = ‖c‖ * pairFunc φ x := by
  rw [pairFunc, pairFunc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [seqVal_smul, norm_mul]
  ring

/-- Contractive continuous linear coordinate projection onto an arbitrary subset `S : Set ℕ`. -/
def coordProj (S : Set ℕ) : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ mkGowers (seqRestrict S (seqVal x)) (lt_of_le_of_lt
        (gowersENorm_mono fun n ↦ by
          classical
          dsimp [seqRestrict]
          split_ifs
          · exact le_rfl
          · simp) (gowersENorm_seqVal_lt_top x))
      map_add' := fun x y ↦
        GowersSpace.ext fun n ↦ congrFun (seqRestrict_add S (seqVal x) (seqVal y)) n
      map_smul' := fun c x ↦
        GowersSpace.ext fun n ↦ congrFun (seqRestrict_smul S c (seqVal x)) n }
    1 fun x ↦ by
      rw [one_mul]
      refine norm_le_of_coord_norm_le fun n ↦ ?_
      classical
      change ‖seqRestrict S (seqVal x) n‖ ≤ ‖seqVal x n‖
      dsimp [seqRestrict]
      split_ifs
      · exact le_rfl
      · simp

/-- Coordinate evaluation of `coordProj S x`. -/
@[simp]
theorem seqVal_coordProj (S : Set ℕ) (x : GowersSpace 𝕜) :
    seqVal (coordProj S x) = seqRestrict S (seqVal x) := by
  rfl

/-- `coordProj S` is norm-contractive (`‖coordProj S x‖ ≤ ‖x‖`). -/
theorem norm_coordProj_le (S : Set ℕ) (x : GowersSpace 𝕜) :
    ‖coordProj S x‖ ≤ ‖x‖ := by
  refine norm_le_of_coord_norm_le fun n ↦ ?_
  classical
  rw [seqVal_coordProj]
  dsimp [seqRestrict]
  split_ifs
  · exact le_rfl
  · simp

/-- Operator norm bound `‖coordProj S‖ ≤ 1`. -/
theorem opNorm_coordProj_le (S : Set ℕ) :
    ‖(coordProj S : GowersSpace 𝕜 →L[𝕜] GowersSpace 𝕜)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using norm_coordProj_le S x

/-- Composition law `coordProj S (coordProj T x) = coordProj (S ∩ T) x`. -/
@[simp]
theorem coordProj_coordProj (S T : Set ℕ) (x : GowersSpace 𝕜) :
    coordProj S (coordProj T x) = coordProj (S ∩ T) x := by
  ext n
  simpa [seqVal_coordProj] using congrFun (seqRestrict_seqRestrict S T (seqVal x)) n

/-- Disjoint sets yield orthogonal projections `coordProj S (coordProj T x) = 0`. -/
theorem coordProj_coordProj_of_disjoint {S T : Set ℕ} (h : Disjoint S T) (x : GowersSpace 𝕜) :
    coordProj S (coordProj T x) = 0 := by
  rw [coordProj_coordProj, Set.disjoint_iff_inter_eq_empty.mp h]
  ext n
  classical
  simp [seqVal_coordProj, seqRestrict]

/-- Pairing with `.restrict S φ` equals pairing `φ` against `coordProj S x`. -/
theorem pairFunc_restrict (S : Finset ℕ) (φ : PreFunc) (x : GowersSpace 𝕜) :
    pairFunc (.restrict S φ) x = pairFunc φ (coordProj (S : Set ℕ) x) := by
  classical
  have hsub1 : pairFunc (.restrict S φ) x =
      ∑ n ∈ suppFunc φ ∩ S, evalFunc φ n * ‖seqVal x n‖ := by
    rw [pairFunc]
    have heq : suppFunc (.restrict S φ) = suppFunc φ ∩ S := by
      ext n
      simp only [mem_suppFunc_iff, Finset.mem_inter, evalFunc_restrict]
      by_cases hn : n ∈ S
      · simp [hn]
      · simp [hn]
    rw [heq]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnS : n ∈ S := (Finset.mem_inter.mp hn).2
    simp [hnS]
  have hsub2 : pairFunc φ (coordProj (S : Set ℕ) x) =
      ∑ n ∈ suppFunc φ ∩ S, evalFunc φ n * ‖seqVal x n‖ := by
    calc pairFunc φ (coordProj (S : Set ℕ) x)
        = ∑ n ∈ suppFunc φ, evalFunc φ n * ‖seqVal (coordProj (S : Set ℕ) x) n‖ := rfl
      _ = ∑ n ∈ suppFunc φ ∩ S, evalFunc φ n * ‖seqVal (coordProj (S : Set ℕ) x) n‖ := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun n hnφ hnot ↦ ?_
          have hnS : n ∉ (S : Set ℕ) := fun h ↦
            hnot (Finset.mem_inter.mpr ⟨hnφ, Finset.mem_coe.mp h⟩)
          rw [seqVal_coordProj]
          dsimp [seqRestrict]
          simp [hnS]
      _ = ∑ n ∈ suppFunc φ ∩ S, evalFunc φ n * ‖seqVal x n‖ := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnS : n ∈ (S : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_inter.mp hn).2
          rw [seqVal_coordProj]
          dsimp [seqRestrict]
          simp [hnS]
  exact hsub1.trans hsub2.symm

/-- Schlumprecht lower bound for `m ≥ 2` block-ordered vectors on `F 0 < ... < F (m-1)`. -/
theorem norm_sum_ge_div_schlumprechtWeight {m : ℕ} (hm : 2 ≤ m)
    (F : Fin m → Finset ℕ)
    (hF : ∀ ⦃i j : Fin m⦄, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b)
    (u : Fin m → GowersSpace 𝕜)
    (hsupp : ∀ (i : Fin m) (n : ℕ), n ∉ F i → seqVal (u i) n = 0) :
    (1 / schlumprechtWeight m) * (∑ i : Fin m, ‖u i‖) ≤ ‖∑ i : Fin m, u i‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfm_pos : 0 < schlumprechtWeight m := schlumprechtWeight_pos (by omega)
  let δ : ℝ := ε * schlumprechtWeight m / (m : ℝ)
  have hδ : 0 < δ := by positivity
  have hex : ∀ i : Fin m, ∃ ψ : PreFunc, IsValidFunc ψ ∧ suppFunc ψ ⊆ F i ∧
      ‖u i‖ - δ ≤ pairFunc ψ (u i) := by
    intro i
    obtain ⟨φ, hφ, hgt⟩ := exists_validFunc_pairFunc_gt (u i) (sub_lt_self ‖u i‖ hδ)
    refine ⟨.restrict (F i) φ, IsValidFunc.restrict (F i) φ hφ,
      suppFunc_restrict_subset (F i) φ, ?_⟩
    have hu_eq : coordProj (F i : Set ℕ) (u i) = u i := by
      ext n
      classical
      rw [seqVal_coordProj]
      dsimp [seqRestrict]
      split_ifs with hn
      · rfl
      · exact (hsupp i n hn).symm
    rw [pairFunc_restrict, hu_eq]
    exact hgt.le
  choose ψ hψ_val hψ_supp hψ_pair using hex
  have hblk : PairwiseBlockLt ψ := pairwiseBlockLt_iff.mpr fun i j hij a ha b hb ↦
    hF hij a (hψ_supp i ha) b (hψ_supp j hb)
  have havg_val : IsValidFunc (.avg m ψ) := IsValidFunc.avg m ψ hm hψ_val hblk
  have hdisj_F : ∀ {i j : Fin m}, i ≠ j → Disjoint (F i) (F j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro n hni hnj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hF hlt n hni n hnj).ne rfl
    · exact (hF hgt n hnj n hni).ne rfl
  have hsum_at : ∀ (i : Fin m) (n : ℕ), n ∈ suppFunc (ψ i) →
      seqVal (∑ j : Fin m, u j) n = seqVal (u i) n := by
    intro i n hn
    rw [seqVal_finset_sum, Finset.sum_eq_single i]
    · intro j _ hji
      exact hsupp j n (Finset.disjoint_left.mp (hdisj_F hji.symm) (hψ_supp i hn))
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  have hpair_ge : (1 / schlumprechtWeight m) * (∑ i : Fin m, (‖u i‖ - δ)) ≤
      pairFunc (.avg m ψ) (∑ j : Fin m, u j) := by
    have hchild : ∀ i : Fin m,
        pairFunc (ψ i) (u i) = ∑ n ∈ suppFunc (.avg m ψ),
          evalFunc (ψ i) n * ‖seqVal (∑ j : Fin m, u j) n‖ := by
      intro i
      have hsub : suppFunc (ψ i) ⊆ suppFunc (.avg m ψ) := by
        intro n hn
        rw [mem_suppFunc_iff] at hn ⊢
        rw [evalFunc_avg]
        have hpos : 0 < evalFunc (ψ i) n :=
          lt_of_le_of_ne (evalFunc_nonneg (ψ i) n) (Ne.symm hn)
        have hsum_pos : 0 < ∑ j : Fin m, evalFunc (ψ j) n :=
          lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ ↦ evalFunc_nonneg (ψ j) n)
            (Finset.mem_univ i))
        exact mul_ne_zero (one_div_ne_zero hfm_pos.ne') hsum_pos.ne'
      calc pairFunc (ψ i) (u i)
          = ∑ n ∈ suppFunc (ψ i), evalFunc (ψ i) n * ‖seqVal (u i) n‖ := rfl
        _ = ∑ n ∈ suppFunc (ψ i), evalFunc (ψ i) n * ‖seqVal (∑ j : Fin m, u j) n‖ := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [hsum_at i n hn]
        _ = ∑ n ∈ suppFunc (.avg m ψ), evalFunc (ψ i) n * ‖seqVal (∑ j : Fin m, u j) n‖ := by
            refine Finset.sum_subset hsub fun n _ hnot ↦ ?_
            have hz : evalFunc (ψ i) n = 0 := by
              rwa [mem_suppFunc_iff, not_not] at hnot
            rw [hz, zero_mul]
    calc (1 / schlumprechtWeight m) * (∑ i : Fin m, (‖u i‖ - δ))
        ≤ (1 / schlumprechtWeight m) * ∑ i : Fin m, pairFunc (ψ i) (u i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hψ_pair i)
            (one_div_nonneg.mpr hfm_pos.le)
      _ = (1 / schlumprechtWeight m) * ∑ i : Fin m,
            ∑ n ∈ suppFunc (.avg m ψ), evalFunc (ψ i) n * ‖seqVal (∑ j : Fin m, u j) n‖ := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hchild i
      _ = pairFunc (.avg m ψ) (∑ j : Fin m, u j) := by
          rw [pairFunc, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [evalFunc_avg, ← Finset.sum_mul, mul_assoc]
  have hnorm_ge := hpair_ge.trans (pairFunc_le_norm havg_val (∑ j : Fin m, u j))
  have hδ_sum : (1 / schlumprechtWeight m) * (∑ i : Fin m, (‖u i‖ - δ)) =
      (1 / schlumprechtWeight m) * (∑ i : Fin m, ‖u i‖) - ε := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    congr 1
    dsimp [δ]
    field_simp [hfm_pos.ne', hm_pos.ne']
  linarith

end BasisAndBlocking

section BasisConstruction

/-- Standard `n`-th unit coordinate vector in `GowersSpace 𝕜`. -/
def basisVec (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : GowersSpace 𝕜 :=
  mkGowers (Pi.single n (1 : 𝕜)) (by simp)

/-- Pointwise evaluation of `basisVec 𝕜 n`. -/
@[simp]
theorem seqVal_basisVec {𝕜 : Type*} [RCLike 𝕜] (n m : ℕ) :
    seqVal (basisVec 𝕜 n) m = (Pi.single n (1 : 𝕜) : ℕ → 𝕜) m := by
  rfl

/-- Unit norm `‖basisVec 𝕜 n‖ = 1`. -/
@[simp]
theorem norm_basisVec {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) : ‖basisVec 𝕜 n‖ = 1 := by
  simp [norm_def, basisVec]

/-- Continuous `n`-th coordinate functional on `GowersSpace 𝕜`. -/
def coordCLM (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : StrongDual 𝕜 (GowersSpace 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun x : GowersSpace 𝕜 ↦ seqVal x n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      rw [one_mul]
      exact coord_norm_le_norm x n

/-- Evaluation of `coordCLM 𝕜 n` at `x`. -/
@[simp]
theorem coordCLM_apply {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (x : GowersSpace 𝕜) :
    coordCLM 𝕜 n x = seqVal x n := by
  rfl

private theorem finset_sum_smul_basisVec_val {𝕜 : Type*} [RCLike 𝕜] (s : Finset ℕ) (a : ℕ → 𝕜)
    (n : ℕ) : seqVal (∑ i ∈ s, a i • basisVec 𝕜 i) n = seqRestrict (s : Set ℕ) a n := by
  classical
  rw [seqVal_finset_sum]
  simp only [seqVal_smul, seqVal_basisVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
    seqRestrict_apply, Finset.mem_coe]
  exact Finset.sum_ite_eq s n a

private theorem tendsto_tail_zero {𝕜 : Type*} [RCLike 𝕜] (x : GowersSpace 𝕜) :
    ∀ ε > 0, ∃ N : ℕ, ‖coordProj (Set.Ici N) x‖ < ε := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hstep (L : ℕ) : ∃ M > L, ε / 2 ≤ ‖coordProj (Finset.Ico L M : Set ℕ) x‖ := by
    have hq_pos : 0 < ‖coordProj (Set.Ici L) x‖ := lt_of_lt_of_le hε (hnot L)
    have hlt : ENNReal.ofReal (ε / 2) < gowersENorm (seqVal (coordProj (Set.Ici L) x)) := by
      rw [← enorm_eq_gowersENorm, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr (lt_of_lt_of_le (half_lt_self hε) (hnot L))
    rw [gowersENorm_eq_iSup_range, lt_iSup_iff] at hlt
    obtain ⟨M, hM⟩ := hlt
    have hLM : L < M := by
      by_contra hle
      have hz : seqRestrict (Finset.range M : Set ℕ)
          (seqRestrict (Set.Ici L) (seqVal x)) = 0 := by
        classical
        ext n
        dsimp [seqRestrict]
        split_ifs with h1 h2
        · exfalso
          rw [Finset.mem_coe, Finset.mem_range] at h1
          rw [Set.mem_Ici] at h2
          omega
        · rfl
        · rfl
      rw [seqVal_coordProj, hz, gowersENorm_zero] at hM
      exact not_lt_bot hM
    refine ⟨M, hLM, ?_⟩
    have heq : seqRestrict (Finset.range M : Set ℕ) (seqRestrict (Set.Ici L) (seqVal x)) =
        seqRestrict (Finset.Ico L M : Set ℕ) (seqVal x) := by
      rw [seqRestrict_seqRestrict]
      congr 1
      ext n
      simp [Set.mem_Ici, and_comm]
    rw [seqVal_coordProj, heq, ← seqVal_coordProj] at hM
    have hto := ENNReal.toReal_mono
      (gowersENorm_seqVal_lt_top (coordProj (Finset.Ico L M : Set ℕ) x)).ne hM.le
    rwa [ENNReal.toReal_ofReal (half_pos hε).le, ← norm_def] at hto
  choose nextM hnext_gt hnext_norm using hstep
  have hbound (m : ℕ) (hm : 2 ≤ m) :
      ((m : ℝ) / schlumprechtWeight m) * (ε / 2) ≤ ‖x‖ := by
    let seq : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ nextM prev
    have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun j ↦ hnext_gt (seq j)
    let F : Fin m → Finset ℕ := fun i ↦ Finset.Ico (seq i.1) (seq (i.1 + 1))
    let u : Fin m → GowersSpace 𝕜 := fun i ↦ coordProj (F i : Set ℕ) x
    have hF : ∀ ⦃i j : Fin m⦄, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b := fun i j hij a ha b hb ↦
      (Finset.mem_Ico.mp ha).2.trans_le
        ((hmono.monotone (Nat.succ_le_of_lt hij)).trans (Finset.mem_Ico.mp hb).1)
    have hsupp : ∀ (i : Fin m) (n : ℕ), n ∉ F i → seqVal (u i) n = 0 := by
      intro i n hn
      classical
      simp [u, seqVal_coordProj, seqRestrict, hn]
    have hlow := norm_sum_ge_div_schlumprechtWeight hm F hF u hsupp
    have hsum_ge : (m : ℝ) * (ε / 2) ≤ ∑ i : Fin m, ‖u i‖ := by
      calc (m : ℝ) * (ε / 2) = ∑ _i : Fin m, (ε / 2) := by simp
        _ ≤ ∑ i : Fin m, ‖u i‖ := Finset.sum_le_sum fun i _ ↦ hnext_norm (seq i.1)
    have hsum_le : ‖∑ i : Fin m, u i‖ ≤ ‖x‖ := by
      refine norm_le_of_coord_norm_le fun n ↦ ?_
      classical
      rw [seqVal_finset_sum]
      have hterm : ∀ i : Fin m, seqVal (u i) n = if n ∈ F i then seqVal x n else 0 := fun i ↦ by
        simp [u, seqVal_coordProj, seqRestrict]
      simp_rw [hterm]
      by_cases hex : ∃ i : Fin m, n ∈ F i
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro j _ hji
          have hnot : n ∉ F j := by
            intro hnj
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · exact (hF hlt n hnj n hi₀).ne rfl
            · exact (hF hgt n hi₀ n hnj).ne rfl
          simp [hnot]
        · intro hnot
          exact absurd (Finset.mem_univ i₀) hnot
      · push Not at hex
        simp [hex]
    have h1 : (1 / schlumprechtWeight m) * ((m : ℝ) * (ε / 2)) ≤ ‖x‖ :=
      (mul_le_mul_of_nonneg_left hsum_ge
        (one_div_nonneg.mpr (schlumprechtWeight_nonneg m))).trans (hlow.trans hsum_le)
    rwa [show (1 / schlumprechtWeight m) * ((m : ℝ) * (ε / 2)) =
      ((m : ℝ) / schlumprechtWeight m) * (ε / 2) by ring] at h1
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (‖x‖ + 1) / (ε / 2))
  let r : ℕ := max k 5
  let m : ℕ := 2 ^ r
  have hm2 : 2 ≤ m := by
    have h1 : 1 ≤ r := le_trans (by norm_num) (le_max_right k 5)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h1
  have hdiv_ge : (r : ℝ) ≤ (m : ℝ) / schlumprechtWeight m := by
    have hfm_le : schlumprechtWeight m ≤ ((r + 1 : ℕ) : ℝ) :=
      schlumprechtWeight_le_of_lt_two_pow
        (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self r))
    have hfm_pos : 0 < schlumprechtWeight m := schlumprechtWeight_pos (by omega)
    rw [le_div_iff₀ hfm_pos]
    have hnat_all : ∀ q : ℕ, 5 ≤ q → q * (q + 1) ≤ 2 ^ q := by
      intro q hq
      induction q, hq using Nat.le_induction with
      | base => norm_num
      | succ t _ ih =>
        rw [pow_succ']
        nlinarith
    have hpow_ge : (r : ℝ) * ((r : ℝ) + 1) ≤ (m : ℝ) := by
      have hnat := hnat_all r (le_max_right k 5)
      exact_mod_cast hnat
    have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by
      push_cast
      rfl
    rw [hcast] at hfm_le
    exact (mul_le_mul_of_nonneg_left hfm_le (Nat.cast_nonneg r)).trans hpow_ge
  have hcontr := hbound m hm2
  have hk_lt : 2 * (‖x‖ + 1) / (ε / 2) < (r : ℝ) :=
    hk.trans_le (Nat.cast_le.mpr (le_max_left k 5))
  have hlt_norm : 2 * (‖x‖ + 1) < ((m : ℝ) / schlumprechtWeight m) * (ε / 2) :=
    (div_lt_iff₀ (half_pos hε)).mp (hk_lt.trans_le hdiv_ge)
  have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
  linarith

/-- The canonical normalized unconditional Schauder basis of `GowersSpace 𝕜`. -/
def gowersBasis (𝕜 : Type*) [RCLike 𝕜] : UnconditionalSchauderBasis ℕ 𝕜 (GowersSpace 𝕜) where
  basis := basisVec 𝕜
  coord := coordCLM 𝕜
  ortho := fun i j ↦ by
    classical
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  expansion := fun x ↦ by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := tendsto_tail_zero x ε hε
    refine ⟨Finset.range N, fun s hs ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    refine lt_of_le_of_lt (norm_le_of_coord_norm_le fun n ↦ ?_) hN
    classical
    rw [seqVal_sub, seqVal_coordProj]
    have hval : seqVal (∑ i ∈ s, coordCLM 𝕜 i x • basisVec 𝕜 i) n =
        seqRestrict (s : Set ℕ) (seqVal x) n :=
      finset_sum_smul_basisVec_val s (seqVal x) n
    rw [hval]
    dsimp [seqRestrict]
    by_cases hn : n < N
    · have hns : n ∈ (s : Set ℕ) := hs (Finset.mem_range.mpr hn)
      have hnot : ¬ (N ≤ n) := not_le.mpr hn
      simp [hns, Set.mem_Ici, hnot]
    · have hge : n ∈ Set.Ici N := le_of_not_gt hn
      simp only [hge, ↓reduceIte]
      split_ifs
      · simp
      · simp

/-- Basis vector evaluation of `gowersBasis 𝕜`. -/
@[simp]
theorem gowersBasis_apply {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) : gowersBasis 𝕜 n = basisVec 𝕜 n := by
  rfl

/-- Coordinate functional evaluation of `gowersBasis 𝕜`. -/
@[simp]
theorem gowersBasis_coord {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    (gowersBasis 𝕜).coord n = coordCLM 𝕜 n := by
  rfl

/-- `gowersBasis 𝕜` is normalized (`∀ n, ‖gowersBasis 𝕜 n‖ = 1`). -/
theorem isNormalized_gowersBasis {𝕜 : Type*} [RCLike 𝕜] : (gowersBasis 𝕜).IsNormalized :=
  GeneralSchauderBasis.isNormalized_iff.mpr fun n ↦ norm_basisVec n

/-- Finite projections `(gowersBasis 𝕜).proj A` coincide with `coordProj (A : Set ℕ)`. -/
theorem gowersBasis_proj_eq_coordProj {𝕜 : Type*} [RCLike 𝕜] (A : Finset ℕ) :
    (gowersBasis 𝕜).proj A = coordProj (A : Set ℕ) := by
  ext1 x
  ext n
  rw [GeneralSchauderBasis.proj_apply, seqVal_coordProj]
  simp only [gowersBasis_coord, coordCLM_apply, gowersBasis_apply]
  exact finset_sum_smul_basisVec_val A (seqVal x) n

/-- Membership in `(gowersBasis 𝕜).basisSpan S` holds iff `coordProj S x = x`. -/
theorem mem_basisSpan_iff_coordProj_eq {𝕜 : Type*} [RCLike 𝕜] (S : Set ℕ)
    (x : GowersSpace 𝕜) :
    x ∈ (gowersBasis 𝕜).basisSpan S ↔ coordProj S x = x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · ext n
    classical
    rw [seqVal_coordProj]
    dsimp [seqRestrict]
    split_ifs with hn
    · rfl
    · have hz := (gowersBasis 𝕜).coord_eq_zero_of_mem_basisSpan hn hx
      simpa using hz.symm
  · rw [← hx, GeneralSchauderBasis.basisSpan_def, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := tendsto_tail_zero (coordProj S x) ε hε
    classical
    let A : Finset ℕ := (Finset.range N).filter (· ∈ S)
    let y : GowersSpace 𝕜 := ∑ i ∈ A, seqVal (coordProj S x) i • gowersBasis 𝕜 i
    have hy_mem : y ∈ Submodule.span 𝕜 (gowersBasis 𝕜 '' S) :=
      Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
    refine ⟨y, hy_mem, ?_⟩
    rw [dist_eq_norm]
    have hdiff : coordProj S x - y = coordProj (Set.Ici N) (coordProj S x) := by
      ext n
      have hy_val : seqVal y n = seqRestrict (A : Set ℕ) (seqVal (coordProj S x)) n :=
        finset_sum_smul_basisVec_val A (seqVal (coordProj S x)) n
      rw [seqVal_sub, hy_val, seqVal_coordProj (Set.Ici N), seqVal_coordProj S]
      dsimp [seqRestrict]
      by_cases hnS : n ∈ S
      · by_cases hnN : n < N
        · have hnA : n ∈ (A : Set ℕ) :=
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hnS⟩)
          have hnot : ¬ (N ≤ n) := not_le.mpr hnN
          simp [hnS, hnA, Set.mem_Ici, hnot]
        · have hge : N ≤ n := le_of_not_gt hnN
          have hnA : n ∉ (A : Set ℕ) := by
            rw [Finset.mem_coe, Finset.mem_filter]
            intro h
            exact hnN (Finset.mem_range.mp h.1)
          simp [hnS, hnA, Set.mem_Ici, hge]
      · simp [hnS]
    rwa [hdiff]

end BasisConstruction

end PaperLib.GowersTight
