module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# General Source Index Functions and Scaling Laws

General source index functions `φ : (0, a*) → (0, ∞)` for Diagonal Frame
Decomposition (DFD) regularization with `a* ∈ (0, ∞]`, the associated companion function
`Θ(s) = s * φ⁻¹(s)`, open-interval range characterizations for `φ` and `Θ`, convex and concave
scaling laws, and concrete power (`μ ^ p`) and logarithmic (`(-log μ) ^ (-p)`) source families.

## Main declarations

- Source intervals (`PaperLib.DiagonalFrame`): `sourceInterval`, `sourceInterval_def`,
  `mem_sourceInterval`, `sourceNonnegInterval`, `sourceNonnegInterval_def`,
  `mem_sourceNonnegInterval`, `isOpen_sourceInterval`, `convex_sourceInterval`,
  `nonempty_sourceInterval_iff`.
- Index ranges, inverses & companion map (`PaperLib.DiagonalFrame`): `indexRange`, `indexInv`,
  `indexTheta`, `thetaRange`, `thetaInv`, `indexSup`, `thetaSup`, `IsSourceIndexFun`,
  `isSourceIndexFun_def`, `isSourceIndexFun_iff`, `isSourceIndexFun_mk`.
- Companion properties & scaling laws (`PaperLib.DiagonalFrame`):
  `IsSourceIndexFun.indexRange_eq`, `IsSourceIndexFun.thetaRange_eq`,
  `IsSourceIndexFun.continuousOn_indexInv`, `IsSourceIndexFun.tendsto_indexInv_zero`,
  `IsSourceIndexFun.continuousOn_indexTheta`, `IsSourceIndexFun.strictMonoOn_indexTheta`,
  `IsSourceIndexFun.tendsto_indexTheta_zero`, `IsSourceIndexFun.continuousOn_thetaInv`,
  `IsSourceIndexFun.strictMonoOn_thetaInv`, `IsSourceIndexFun.indexTheta_mul_le`,
  `IsSourceIndexFun.indexTheta_sq_mul_le`, `IsSourceIndexFun.mul_thetaInv_le`,
  `IsSourceIndexFun.sq_mul_thetaInv_le`, `IsSourceIndexFun.thetaInv_mul_le_mul`,
  `IsSourceIndexFun.phi_mul_ge`, `IsSourceIndexFun.indexTheta_mul_le_sq`,
  `IsSourceIndexFun.mul_thetaInv_le_thetaInv_sq`.
- Concrete families & sharpness witnesses (`PaperLib.DiagonalFrame`):
  `isSourceIndexFun_rpow`, `concaveOn_rpow_sourceInterval`, `thetaInv_rpow_apply`,
  `isSourceIndexFun_negLogRpow`, `concaveOn_negLogRpow`,
  `not_isSourceIndexFun_negLogRpow_half_one`.

## References

- H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*, Springer, 1996,
  `doi:10.1007/978-94-009-1740-8`.
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001,
  `doi:10.1007/978-1-4612-0003-1`.
- E. J. Candès and D. L. Donoho, *Recovering edges in ill-posed inverse problems: optimality of
  curvelet frames*, The Annals of Statistics, 2002, `doi:10.1214/aos/1028674842`.
- P. Mathé and S. V. Pereverzev, *Geometry of linear ill-posed problems in variable Hilbert scales*,
  Inverse Problems, 19(3), 2003, `doi:10.1088/0266-5611/19/3/319`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace PaperLib.DiagonalFrame

/-! ### Open and nonnegative source intervals `(0, a*)` and `[0, a*)` -/

section Intervals

/-- Open source-index domain `(0, a*)` encoded as `{μ : ℝ | 0 < μ ∧ ENNReal.ofReal μ < a*}` for
`a* : ℝ≥0∞`. Equals `Set.Ioi 0` when `a* = ⊤` and `Set.Ioo 0 a` when `a* = ENNReal.ofReal a`
(`0 < a`). -/
def sourceInterval (aStar : ℝ≥0∞) : Set ℝ :=
  {μ : ℝ | 0 < μ ∧ ENNReal.ofReal μ < aStar}

/-- Definitional equation for `PaperLib.DiagonalFrame.sourceInterval`. -/
theorem sourceInterval_def (aStar : ℝ≥0∞) :
    sourceInterval aStar = {μ : ℝ | 0 < μ ∧ ENNReal.ofReal μ < aStar} := by rfl

@[simp, grind =] theorem mem_sourceInterval {aStar : ℝ≥0∞} {μ : ℝ} :
    μ ∈ sourceInterval aStar ↔ 0 < μ ∧ ENNReal.ofReal μ < aStar := by rfl

/-- On `⊤`, `sourceInterval ⊤` is the positive half-line `Ioi 0`. -/
@[simp] theorem sourceInterval_top : sourceInterval ⊤ = Ioi 0 := by
  ext μ
  simp [ENNReal.ofReal_lt_top]

/-- For `0 < a`, `sourceInterval (ENNReal.ofReal a)` equals `Ioo 0 a`. -/
theorem sourceInterval_ofReal {a : ℝ} (ha : 0 < a) :
    sourceInterval (ENNReal.ofReal a) = Ioo 0 a := by
  ext μ
  simp only [mem_sourceInterval, mem_Ioo, and_congr_right_iff]
  intro _
  exact ENNReal.ofReal_lt_ofReal_iff ha

/-- For `a ≤ 0`, `sourceInterval (ENNReal.ofReal a)` is empty. -/
theorem sourceInterval_ofReal_nonpos {a : ℝ} (ha : a ≤ 0) :
    sourceInterval (ENNReal.ofReal a) = ∅ := by
  ext μ
  simp [ENNReal.ofReal_of_nonpos ha]

/-- At `0`, `sourceInterval 0` is empty. -/
@[simp] theorem sourceInterval_zero : sourceInterval 0 = ∅ := by
  ext μ
  simp

/-- The open source interval `sourceInterval aStar` is open in `ℝ`. -/
theorem isOpen_sourceInterval (aStar : ℝ≥0∞) : IsOpen (sourceInterval aStar) := by
  rcases eq_or_ne aStar ⊤ with rfl | hne
  · rw [sourceInterval_top]; exact isOpen_Ioi
  · have hb : ENNReal.ofReal (aStar.toNNReal : ℝ) = aStar := by
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hne]
    rw [← hb]
    by_cases hr : (aStar.toNNReal : ℝ) = 0
    · rw [hr, sourceInterval_ofReal_nonpos le_rfl]; exact isOpen_empty
    · have hrpos : (0 : ℝ) < aStar.toNNReal :=
        lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hr)
      rw [sourceInterval_ofReal hrpos]
      exact isOpen_Ioo

/-- The open source interval `sourceInterval aStar` is convex in `ℝ`. -/
theorem convex_sourceInterval (aStar : ℝ≥0∞) : Convex ℝ (sourceInterval aStar) := by
  rcases eq_or_ne aStar ⊤ with rfl | hne
  · rw [sourceInterval_top]; exact convex_Ioi 0
  · have hb : ENNReal.ofReal (aStar.toNNReal : ℝ) = aStar := by
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hne]
    rw [← hb]
    by_cases hr : (aStar.toNNReal : ℝ) = 0
    · rw [hr, sourceInterval_ofReal_nonpos le_rfl]; exact convex_empty
    · have hrpos : (0 : ℝ) < aStar.toNNReal :=
        lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hr)
      rw [sourceInterval_ofReal hrpos]
      exact convex_Ioo 0 _

/-- `sourceInterval aStar` is nonempty if and only if `0 < aStar`. -/
@[simp] theorem nonempty_sourceInterval_iff {aStar : ℝ≥0∞} :
    (sourceInterval aStar).Nonempty ↔ 0 < aStar := by
  refine ⟨fun ⟨μ, hμ0, hμa⟩ ↦ (ENNReal.ofReal_pos.mpr hμ0).trans hμa, fun ha ↦ ?_⟩
  rcases eq_or_ne aStar ⊤ with rfl | hne
  · exact ⟨1, by simp⟩
  · have hb : ENNReal.ofReal (aStar.toNNReal : ℝ) = aStar := by
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hne]
    have hr : (0 : ℝ) < aStar.toNNReal :=
      NNReal.coe_pos.mpr (ENNReal.toNNReal_pos ha.ne' hne)
    refine ⟨(aStar.toNNReal : ℝ) / 2, half_pos hr, ?_⟩
    simpa only [hb] using (ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr)

/-- Downward closure of `sourceInterval aStar` on `(0, ν]`. -/
theorem mem_sourceInterval_of_pos_of_le {aStar : ℝ≥0∞} {μ ν : ℝ}
    (hμ : 0 < μ) (hμν : μ ≤ ν) (hν : ν ∈ sourceInterval aStar) :
    μ ∈ sourceInterval aStar :=
  ⟨hμ, (ENNReal.ofReal_le_ofReal hμν).trans_lt hν.2⟩

/-- Contraction closure: scaling by `c ∈ (0, 1]` preserves `sourceInterval aStar`. -/
theorem mem_sourceInterval_mul_of_mem {aStar : ℝ≥0∞} {c μ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hμ : μ ∈ sourceInterval aStar) :
    c * μ ∈ sourceInterval aStar :=
  mem_sourceInterval_of_pos_of_le (mul_pos hc0 hμ.1) (mul_le_of_le_one_left hμ.1.le hc1) hμ

/-- Any open interval `(a, b)` with `0 ≤ a` and `b ∈ sourceInterval aStar` lies inside. -/
theorem Ioo_subset_sourceInterval {aStar : ℝ≥0∞} {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ∈ sourceInterval aStar) :
    Ioo a b ⊆ sourceInterval aStar := fun _ hx ↦
  mem_sourceInterval_of_pos_of_le (ha.trans_lt hx.1) hx.2.le hb

/-- Any closed interval `[a, b]` with endpoints in `sourceInterval aStar` lies inside. -/
theorem Icc_subset_sourceInterval {aStar : ℝ≥0∞} {a b : ℝ}
    (ha : a ∈ sourceInterval aStar) (hb : b ∈ sourceInterval aStar) :
    Icc a b ⊆ sourceInterval aStar := fun _ hx ↦
  mem_sourceInterval_of_pos_of_le (ha.1.trans_le hx.1) hx.2 hb

/-- Every element of `sourceInterval aStar` has a strictly larger neighbor inside. -/
theorem exists_gt_mem_sourceInterval {aStar : ℝ≥0∞} {μ : ℝ} (hμ : μ ∈ sourceInterval aStar) :
    ∃ ν ∈ sourceInterval aStar, μ < ν := by
  rcases eq_or_ne aStar ⊤ with rfl | hne
  · exact ⟨μ + 1, by simp [show 0 < μ + 1 by linarith [hμ.1]], lt_add_one μ⟩
  · have hb : ENNReal.ofReal (aStar.toNNReal : ℝ) = aStar := by
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hne]
    have hlt : μ < aStar.toNNReal := by
      have h := hμ.2
      rw [← hb] at h
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hμ.1.le).mp h
    refine ⟨(μ + aStar.toNNReal) / 2, ?_, by linarith⟩
    refine ⟨by linarith [hμ.1], ?_⟩
    simpa only [hb] using (ENNReal.ofReal_lt_ofReal_iff (by linarith [hμ.1])).mpr
      (show (μ + aStar.toNNReal) / 2 < aStar.toNNReal by linarith)

/-- When `0 < aStar`, `sourceInterval aStar` belongs to the filter `𝓝[>] 0`. -/
theorem sourceInterval_mem_nhdsGT_zero {aStar : ℝ≥0∞} (ha : 0 < aStar) :
    sourceInterval aStar ∈ 𝓝[>] (0 : ℝ) := by
  obtain ⟨μ, hμ⟩ := nonempty_sourceInterval_iff.mpr ha
  exact Filter.mem_of_superset (Ioo_mem_nhdsGT hμ.1) (Ioo_subset_sourceInterval le_rfl hμ)

/-- Nonnegative source domain `[0, a*)` matching filter domains `[0, a*)`. -/
def sourceNonnegInterval (aStar : ℝ≥0∞) : Set ℝ :=
  {μ : ℝ | 0 ≤ μ ∧ ENNReal.ofReal μ < aStar}

/-- Definitional equation for `PaperLib.DiagonalFrame.sourceNonnegInterval`. -/
theorem sourceNonnegInterval_def (aStar : ℝ≥0∞) :
    sourceNonnegInterval aStar = {μ : ℝ | 0 ≤ μ ∧ ENNReal.ofReal μ < aStar} := by rfl

@[simp, grind =] theorem mem_sourceNonnegInterval {aStar : ℝ≥0∞} {μ : ℝ} :
    μ ∈ sourceNonnegInterval aStar ↔ 0 ≤ μ ∧ ENNReal.ofReal μ < aStar := by rfl

/-- `sourceInterval aStar` is contained in `sourceNonnegInterval aStar`. -/
theorem sourceInterval_subset_sourceNonnegInterval (aStar : ℝ≥0∞) :
    sourceInterval aStar ⊆ sourceNonnegInterval aStar := fun _ h ↦ ⟨h.1.le, h.2⟩

/-- Zero belongs to `sourceNonnegInterval aStar` iff `0 < aStar`. -/
theorem zero_mem_sourceNonnegInterval_iff {aStar : ℝ≥0∞} :
    (0 : ℝ) ∈ sourceNonnegInterval aStar ↔ 0 < aStar := by
  simp

/-- On `⊤`, `sourceNonnegInterval ⊤` equals `Ici 0`. -/
@[simp] theorem sourceNonnegInterval_top : sourceNonnegInterval ⊤ = Ici 0 := by
  ext μ
  simp [ENNReal.ofReal_lt_top]

/-- For `0 < a`, `sourceNonnegInterval (ENNReal.ofReal a)` equals `Ico 0 a`. -/
theorem sourceNonnegInterval_ofReal {a : ℝ} (ha : 0 < a) :
    sourceNonnegInterval (ENNReal.ofReal a) = Ico 0 a := by
  ext μ
  simp only [mem_sourceNonnegInterval, mem_Ico, and_congr_right_iff]
  intro _
  exact ENNReal.ofReal_lt_ofReal_iff ha

/-- Downward closure of `sourceNonnegInterval aStar` on `[0, ν]`. -/
theorem mem_sourceNonnegInterval_of_nonneg_of_le {aStar : ℝ≥0∞} {μ ν : ℝ}
    (hμ : 0 ≤ μ) (hμν : μ ≤ ν) (hν : ν ∈ sourceNonnegInterval aStar) :
    μ ∈ sourceNonnegInterval aStar :=
  ⟨hμ, (ENNReal.ofReal_le_ofReal hμν).trans_lt hν.2⟩

end Intervals

/-! ### Index ranges, inverses, and companion map `Θ` -/

section CompanionDefs

/-- Image `J_φ = φ((0, a*))` of a source index function on `sourceInterval aStar`. -/
def indexRange (aStar : ℝ≥0∞) (φ : ℝ → ℝ) : Set ℝ :=
  φ '' sourceInterval aStar

/-- Definitional equation for `PaperLib.DiagonalFrame.indexRange`. -/
theorem indexRange_def (aStar : ℝ≥0∞) (φ : ℝ → ℝ) :
    indexRange aStar φ = φ '' sourceInterval aStar := by rfl

@[grind =] theorem mem_indexRange {aStar : ℝ≥0∞} {φ : ℝ → ℝ} {s : ℝ} :
    s ∈ indexRange aStar φ ↔ ∃ μ ∈ sourceInterval aStar, φ μ = s := by rfl

/-- Right/left inverse `φ⁻¹ : J_φ → (0, a*)` on `sourceInterval aStar`. -/
def indexInv (aStar : ℝ≥0∞) (φ : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFunOn φ (sourceInterval aStar)

/-- Definitional equation for `PaperLib.DiagonalFrame.indexInv`. -/
theorem indexInv_def (aStar : ℝ≥0∞) (φ : ℝ → ℝ) :
    indexInv aStar φ = Function.invFunOn φ (sourceInterval aStar) := by rfl

/-- Companion function `Θ(s) = s * φ⁻¹(s)`. -/
def indexTheta (aStar : ℝ≥0∞) (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * indexInv aStar φ s

/-- Definitional equation for `PaperLib.DiagonalFrame.indexTheta`. -/
theorem indexTheta_def (aStar : ℝ≥0∞) (φ : ℝ → ℝ) (s : ℝ) :
    indexTheta aStar φ s = s * indexInv aStar φ s := by rfl

/-- Vanishing of `indexTheta` at `0`. -/
@[simp] theorem indexTheta_zero (aStar : ℝ≥0∞) (φ : ℝ → ℝ) :
    indexTheta aStar φ 0 = 0 := by
  simp [indexTheta]

/-- Companion range `Z_φ = Θ(J_φ)`. -/
def thetaRange (aStar : ℝ≥0∞) (φ : ℝ → ℝ) : Set ℝ :=
  indexTheta aStar φ '' indexRange aStar φ

/-- Definitional equation for `PaperLib.DiagonalFrame.thetaRange`. -/
theorem thetaRange_def (aStar : ℝ≥0∞) (φ : ℝ → ℝ) :
    thetaRange aStar φ = indexTheta aStar φ '' indexRange aStar φ := by rfl

@[grind =] theorem mem_thetaRange {aStar : ℝ≥0∞} {φ : ℝ → ℝ} {z : ℝ} :
    z ∈ thetaRange aStar φ ↔ ∃ s ∈ indexRange aStar φ, indexTheta aStar φ s = z := by rfl

/-- Inverse `Θ⁻¹ : Z_φ → J_φ` of `indexTheta aStar φ` on `indexRange aStar φ`. -/
def thetaInv (aStar : ℝ≥0∞) (φ : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFunOn (indexTheta aStar φ) (indexRange aStar φ)

/-- Definitional equation for `PaperLib.DiagonalFrame.thetaInv`. -/
theorem thetaInv_def (aStar : ℝ≥0∞) (φ : ℝ → ℝ) :
    thetaInv aStar φ = Function.invFunOn (indexTheta aStar φ) (indexRange aStar φ) := by rfl

/-- Extended supremum `sup_{μ ∈ (0, a*)} φ(μ)` in `ℝ≥0∞`. -/
def indexSup (aStar : ℝ≥0∞) (φ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ μ : sourceInterval aStar, ENNReal.ofReal (φ μ.1)

/-- Definitional equation for `PaperLib.DiagonalFrame.indexSup`. -/
theorem indexSup_def (aStar : ℝ≥0∞) (φ : ℝ → ℝ) :
    indexSup aStar φ = ⨆ μ : sourceInterval aStar, ENNReal.ofReal (φ μ.1) := by rfl

/-- Extended supremum `sup_{μ ∈ (0, a*)} μ φ(μ)` in `ℝ≥0∞`. -/
def thetaSup (aStar : ℝ≥0∞) (φ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ μ : sourceInterval aStar, ENNReal.ofReal (μ.1 * φ μ.1)

/-- Definitional equation for `PaperLib.DiagonalFrame.thetaSup`. -/
theorem thetaSup_def (aStar : ℝ≥0∞) (φ : ℝ → ℝ) :
    thetaSup aStar φ = ⨆ μ : sourceInterval aStar, ENNReal.ofReal (μ.1 * φ μ.1) := by rfl

end CompanionDefs

/-! ### Preliminary regularity & range structure before convexity -/

section PreIndex

variable {aStar : ℝ≥0∞} {φ : ℝ → ℝ}

/-- A strictly increasing function on `(0, a*)` with limit `0` at `0⁺` is strictly positive on
`(0, a*)`. -/
theorem pos_of_strictMonoOn_tendsto (htend : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hmono : StrictMonoOn φ (sourceInterval aStar)) {μ : ℝ} (hμ : μ ∈ sourceInterval aStar) :
    0 < φ μ := by
  have hμ2 : μ / 2 ∈ sourceInterval aStar := by
    rw [div_eq_inv_mul]
    exact mem_sourceInterval_mul_of_mem (by norm_num) (by norm_num) hμ
  have hlt : μ / 2 < μ := half_lt_self hμ.1
  have hmem : Ioo 0 (μ / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hμ2.1
  have hle : (∀ᶠ x in 𝓝[>] (0 : ℝ), φ x ≤ φ (μ / 2)) :=
    Filter.eventually_of_mem hmem fun x hx ↦
      (hmono (mem_sourceInterval_of_pos_of_le hx.1 hx.2.le hμ2) hμ2 hx.2).le
  have h0le : 0 ≤ φ (μ / 2) := le_of_tendsto htend hle
  exact h0le.trans_lt (hmono hμ2 hμ hlt)

/-- `indexInv aStar φ s` lies in `sourceInterval aStar` for `s ∈ indexRange aStar φ`. -/
theorem indexInv_mem_of {s : ℝ} (hs : s ∈ indexRange aStar φ) :
    indexInv aStar φ s ∈ sourceInterval aStar :=
  (surjOn_image φ (sourceInterval aStar)).mapsTo_invFunOn hs

/-- Right-inverse identity `φ (indexInv aStar φ s) = s` on `indexRange aStar φ`. -/
theorem phi_indexInv_of {s : ℝ} (hs : s ∈ indexRange aStar φ) :
    φ (indexInv aStar φ s) = s :=
  (surjOn_image φ (sourceInterval aStar)).rightInvOn_invFunOn hs

/-- Left-inverse identity `indexInv aStar φ (φ μ) = μ` for strictly increasing `φ`. -/
theorem indexInv_phi_of (hmono : StrictMonoOn φ (sourceInterval aStar)) {μ : ℝ}
    (hμ : μ ∈ sourceInterval aStar) :
    indexInv aStar φ (φ μ) = μ :=
  hmono.injOn.leftInvOn_invFunOn hμ

/-- Strict monotonicity of `indexInv aStar φ` on `indexRange aStar φ`. -/
theorem strictMonoOn_indexInv_of (hmono : StrictMonoOn φ (sourceInterval aStar)) :
    StrictMonoOn (indexInv aStar φ) (indexRange aStar φ) := by
  intro s hs t ht hst
  by_contra! hle
  have hφ : φ (indexInv aStar φ t) ≤ φ (indexInv aStar φ s) :=
    hmono.monotoneOn (indexInv_mem_of ht) (indexInv_mem_of hs) hle
  rw [phi_indexInv_of ht, phi_indexInv_of hs] at hφ
  exact hst.not_ge hφ

/-- Image `indexRange aStar φ` equals `sourceInterval (indexSup aStar φ)`. -/
theorem indexRange_eq_sourceInterval_of
    (hcont : ContinuousOn φ (sourceInterval aStar))
    (htend : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hmono : StrictMonoOn φ (sourceInterval aStar)) :
    indexRange aStar φ = sourceInterval (indexSup aStar φ) := by
  ext s
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    have hpos := pos_of_strictMonoOn_tendsto htend hmono hμ
    obtain ⟨ν, hν, hμν⟩ := exists_gt_mem_sourceInterval hμ
    refine ⟨hpos, (ENNReal.ofReal_lt_ofReal_iff (pos_of_strictMonoOn_tendsto htend hmono hν)).mpr
      (hmono hμ hν hμν) |>.trans_le ?_⟩
    exact le_iSup (fun x : sourceInterval aStar ↦ ENNReal.ofReal (φ x.1)) ⟨ν, hν⟩
  · rintro ⟨hs0, hs_lt⟩
    have hs_sup : ENNReal.ofReal s < ⨆ μ : sourceInterval aStar, ENNReal.ofReal (φ μ.1) := by
      simpa only [indexSup_def] using hs_lt
    obtain ⟨⟨μ₂, hμ₂⟩, hlt₂⟩ := lt_iSup_iff.mp hs_sup
    have hs_lt_phi₂ : s < φ μ₂ := by
      have hpos₂ := pos_of_strictMonoOn_tendsto htend hmono hμ₂
      exact (ENNReal.ofReal_lt_ofReal_iff hpos₂).mp hlt₂
    have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), φ μ < s := htend.eventually (gt_mem_nhds hs0)
    obtain ⟨μ₁, hμ₁_ioo, hphi₁_lt⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsGT hμ₂.1) hev)
    have hμ₁ : μ₁ ∈ sourceInterval aStar := Ioo_subset_sourceInterval le_rfl hμ₂ hμ₁_ioo
    have hIcc : Icc μ₁ μ₂ ⊆ sourceInterval aStar := Icc_subset_sourceInterval hμ₁ hμ₂
    obtain ⟨μ, hμIcc, hφμ⟩ := intermediate_value_Icc hμ₁_ioo.2.le (hcont.mono hIcc)
      ⟨hphi₁_lt.le, hs_lt_phi₂.le⟩
    exact ⟨μ, hIcc hμIcc, hφμ⟩

/-- Openness of `indexRange aStar φ` under continuity, `0⁺`-limit `0`, and strict monotonicity. -/
theorem isOpen_indexRange_of
    (hcont : ContinuousOn φ (sourceInterval aStar))
    (htend : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hmono : StrictMonoOn φ (sourceInterval aStar)) :
    IsOpen (indexRange aStar φ) := by
  rw [indexRange_eq_sourceInterval_of hcont htend hmono]
  exact isOpen_sourceInterval _

/-- Convexity of `indexRange aStar φ` under continuity, `0⁺`-limit `0`, and strict
monotonicity. -/
theorem convex_indexRange_of
    (hcont : ContinuousOn φ (sourceInterval aStar))
    (htend : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hmono : StrictMonoOn φ (sourceInterval aStar)) :
    Convex ℝ (indexRange aStar φ) := by
  rw [indexRange_eq_sourceInterval_of hcont htend hmono]
  exact convex_sourceInterval _

/-- Continuity of `indexInv aStar φ` on `indexRange aStar φ`. -/
theorem continuousOn_indexInv_of
    (hcont : ContinuousOn φ (sourceInterval aStar))
    (htend : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hmono : StrictMonoOn φ (sourceInterval aStar)) :
    ContinuousOn (indexInv aStar φ) (indexRange aStar φ) := by
  have hopenJ : IsOpen (indexRange aStar φ) := isOpen_indexRange_of hcont htend hmono
  have him : indexInv aStar φ '' indexRange aStar φ = sourceInterval aStar := by
    ext μ
    refine ⟨fun ⟨s, hs, hμ⟩ ↦ hμ ▸ indexInv_mem_of hs,
      fun hμ ↦ ⟨φ μ, ⟨μ, hμ, rfl⟩, indexInv_phi_of hmono hμ⟩⟩
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  refine (strictMonoOn_indexInv_of hmono).continuousAt_of_image_mem_nhds (hopenJ.mem_nhds hs) ?_
  rw [him]
  exact (isOpen_sourceInterval aStar).mem_nhds (indexInv_mem_of hs)

/-- Formula `indexTheta aStar φ (φ μ) = μ * φ μ` for strictly monotone `φ`. -/
theorem indexTheta_phi_of (hmono : StrictMonoOn φ (sourceInterval aStar)) {μ : ℝ}
    (hμ : μ ∈ sourceInterval aStar) :
    indexTheta aStar φ (φ μ) = μ * φ μ := by
  rw [indexTheta_def, indexInv_phi_of hmono hμ, mul_comm]

/-- Uniqueness of `indexInv` and `indexTheta` matching a pointwise right-inverse `ψ`. -/
theorem indexTheta_eq_on_of (hmono : StrictMonoOn φ (sourceInterval aStar)) {ψ : ℝ → ℝ}
    (hψ : ∀ s ∈ indexRange aStar φ, ψ s ∈ sourceInterval aStar ∧ φ (ψ s) = s) :
    EqOn (indexInv aStar φ) ψ (indexRange aStar φ) ∧
      EqOn (indexTheta aStar φ) (fun s ↦ s * ψ s) (indexRange aStar φ) := by
  have hinv : EqOn (indexInv aStar φ) ψ (indexRange aStar φ) := fun s hs ↦ by
    have ⟨hψmem, hφψ⟩ := hψ s hs
    exact hmono.injOn (indexInv_mem_of hs) hψmem ((phi_indexInv_of hs).trans hφψ.symm)
  exact ⟨hinv, fun s hs ↦ by rw [indexTheta_def, hinv hs]⟩

end PreIndex

/-! ### Definition and fundamental API of `IsSourceIndexFun` -/

section SourceIndexFun

/-- A function `φ : ℝ → ℝ` satisfies the general source index condition on `(0, a*)` (`a* : ℝ≥0∞`)
if `0 < a*`, `φ` is continuous and strictly increasing on `(0, a*)` with
`lim_{μ → 0⁺} φ(μ) = 0`, `φ > 0` on `(0, a*)`, and `Θ(s) = s * φ⁻¹(s)` is convex on `φ((0, a*))`. -/
def IsSourceIndexFun (aStar : ℝ≥0∞) (φ : ℝ → ℝ) : Prop :=
  0 < aStar ∧
    ContinuousOn φ (sourceInterval aStar) ∧
    Tendsto φ (𝓝[>] 0) (𝓝 0) ∧
    StrictMonoOn φ (sourceInterval aStar) ∧
    (∀ μ ∈ sourceInterval aStar, 0 < φ μ) ∧
    ConvexOn ℝ (indexRange aStar φ) (indexTheta aStar φ)

/-- Definitional equation for `PaperLib.DiagonalFrame.IsSourceIndexFun`. -/
theorem isSourceIndexFun_def (aStar : ℝ≥0∞) (φ : ℝ → ℝ) :
    IsSourceIndexFun aStar φ =
      (0 < aStar ∧ ContinuousOn φ (sourceInterval aStar) ∧
        Tendsto φ (𝓝[>] 0) (𝓝 0) ∧ StrictMonoOn φ (sourceInterval aStar) ∧
        (∀ μ ∈ sourceInterval aStar, 0 < φ μ) ∧
        ConvexOn ℝ (indexRange aStar φ) (indexTheta aStar φ)) := by rfl

/-- Characterization of `PaperLib.DiagonalFrame.IsSourceIndexFun`. -/
@[grind =] theorem isSourceIndexFun_iff {aStar : ℝ≥0∞} {φ : ℝ → ℝ} :
    IsSourceIndexFun aStar φ ↔
      0 < aStar ∧ ContinuousOn φ (sourceInterval aStar) ∧
        Tendsto φ (𝓝[>] 0) (𝓝 0) ∧ StrictMonoOn φ (sourceInterval aStar) ∧
        (∀ μ ∈ sourceInterval aStar, 0 < φ μ) ∧
        ConvexOn ℝ (indexRange aStar φ) (indexTheta aStar φ) := by rfl

/-- Constructor for `IsSourceIndexFun` deriving positivity `0 < φ μ` from monotonicity and limit
at `0⁺`. -/
theorem isSourceIndexFun_mk {aStar : ℝ≥0∞} {φ : ℝ → ℝ} (ha : 0 < aStar)
    (hcont : ContinuousOn φ (sourceInterval aStar))
    (htend : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hmono : StrictMonoOn φ (sourceInterval aStar))
    (hconv : ConvexOn ℝ (indexRange aStar φ) (indexTheta aStar φ)) :
    IsSourceIndexFun aStar φ :=
  ⟨ha, hcont, htend, hmono, fun _ hμ ↦ pos_of_strictMonoOn_tendsto htend hmono hμ, hconv⟩

/-- Congruence of `IsSourceIndexFun` on `sourceInterval aStar`. -/
theorem IsSourceIndexFun.congr {aStar : ℝ≥0∞} {φ ψ : ℝ → ℝ}
    (hφ : IsSourceIndexFun aStar φ) (hEq : EqOn φ ψ (sourceInterval aStar)) :
    IsSourceIndexFun aStar ψ := by
  have ha := hφ.1
  have hcont : ContinuousOn ψ (sourceInterval aStar) := hφ.2.1.congr hEq.symm
  have htend : Tendsto ψ (𝓝[>] 0) (𝓝 0) :=
    hφ.2.2.1.congr' (Filter.eventually_of_mem (sourceInterval_mem_nhdsGT_zero ha) fun _ h ↦ hEq h)
  have hmono : StrictMonoOn ψ (sourceInterval aStar) :=
    fun μ hμ ν hν hμν ↦ by rw [← hEq hμ, ← hEq hν]; exact hφ.2.2.2.1 hμ hν hμν
  have hpos : ∀ μ ∈ sourceInterval aStar, 0 < ψ μ :=
    fun μ hμ ↦ by rw [← hEq hμ]; exact hφ.2.2.2.2.1 μ hμ
  have hJ : indexRange aStar ψ = indexRange aStar φ := hEq.image_eq.symm
  have hinv : EqOn (indexInv aStar ψ) (indexInv aStar φ) (indexRange aStar φ) := fun s hs ↦ by
    have hmemψ : indexInv aStar ψ s ∈ sourceInterval aStar := indexInv_mem_of (hJ ▸ hs)
    have hmemφ : indexInv aStar φ s ∈ sourceInterval aStar := indexInv_mem_of hs
    have h1 : ψ (indexInv aStar ψ s) = s := phi_indexInv_of (hJ ▸ hs)
    have h2 : φ (indexInv aStar φ s) = s := phi_indexInv_of hs
    exact hφ.2.2.2.1.injOn hmemψ hmemφ (by rw [hEq hmemψ, h1, h2])
  have hTheta : EqOn (indexTheta aStar ψ) (indexTheta aStar φ) (indexRange aStar φ) :=
    fun s hs ↦ by simp only [indexTheta_def, hinv hs]
  refine ⟨ha, hcont, htend, hmono, hpos, ?_⟩
  rw [hJ]
  exact hφ.2.2.2.2.2.congr hTheta.symm

variable {aStar : ℝ≥0∞} {φ : ℝ → ℝ}

/-- Positivity `0 < aStar` extracted from `IsSourceIndexFun`. -/
theorem IsSourceIndexFun.aStar_pos (h : IsSourceIndexFun aStar φ) : 0 < aStar := h.1

/-- Continuity of `φ` on `sourceInterval aStar` extracted from `IsSourceIndexFun`. -/
theorem IsSourceIndexFun.continuousOn (h : IsSourceIndexFun aStar φ) :
    ContinuousOn φ (sourceInterval aStar) := h.2.1

/-- Right-hand limit `φ μ → 0` as `μ → 0⁺` extracted from `IsSourceIndexFun`. -/
theorem IsSourceIndexFun.tendsto_zero (h : IsSourceIndexFun aStar φ) :
    Tendsto φ (𝓝[>] 0) (𝓝 0) := h.2.2.1

/-- Strict monotonicity of `φ` on `sourceInterval aStar` extracted from `IsSourceIndexFun`. -/
theorem IsSourceIndexFun.strictMonoOn (h : IsSourceIndexFun aStar φ) :
    StrictMonoOn φ (sourceInterval aStar) := h.2.2.2.1

/-- Strict positivity of `φ μ` on `sourceInterval aStar`. -/
theorem IsSourceIndexFun.pos (h : IsSourceIndexFun aStar φ) {μ : ℝ}
    (hμ : μ ∈ sourceInterval aStar) : 0 < φ μ := h.2.2.2.2.1 μ hμ

/-- Nonnegativity of `φ μ` on `sourceInterval aStar`. -/
theorem IsSourceIndexFun.nonneg (h : IsSourceIndexFun aStar φ) {μ : ℝ}
    (hμ : μ ∈ sourceInterval aStar) : 0 ≤ φ μ := (h.pos hμ).le

/-- Convexity of `indexTheta aStar φ` on `indexRange aStar φ`. -/
theorem IsSourceIndexFun.convexOn (h : IsSourceIndexFun aStar φ) :
    ConvexOn ℝ (indexRange aStar φ) (indexTheta aStar φ) := h.2.2.2.2.2

/-- Membership of `φ μ` in `indexRange aStar φ`. -/
theorem IsSourceIndexFun.phi_mem_indexRange (_h : IsSourceIndexFun aStar φ) {μ : ℝ}
    (hμ : μ ∈ sourceInterval aStar) : φ μ ∈ indexRange aStar φ :=
  ⟨μ, hμ, rfl⟩

/-- Positivity `0 < indexSup aStar φ`. -/
theorem IsSourceIndexFun.indexSup_pos (h : IsSourceIndexFun aStar φ) :
    0 < indexSup aStar φ := by
  obtain ⟨μ, hμ⟩ := nonempty_sourceInterval_iff.mpr h.aStar_pos
  exact (ENNReal.ofReal_pos.mpr (h.pos hμ)).trans_le
    (le_iSup (fun x : sourceInterval aStar ↦ ENNReal.ofReal (φ x.1)) ⟨μ, hμ⟩)

/-- Range characterization `indexRange aStar φ = sourceInterval (indexSup aStar φ)`. -/
theorem IsSourceIndexFun.indexRange_eq (h : IsSourceIndexFun aStar φ) :
    indexRange aStar φ = sourceInterval (indexSup aStar φ) :=
  indexRange_eq_sourceInterval_of h.continuousOn h.tendsto_zero h.strictMonoOn

/-- Openness of `indexRange aStar φ`. -/
theorem IsSourceIndexFun.isOpen_indexRange (h : IsSourceIndexFun aStar φ) :
    IsOpen (indexRange aStar φ) :=
  isOpen_indexRange_of h.continuousOn h.tendsto_zero h.strictMonoOn

/-- Convexity of `indexRange aStar φ`. -/
theorem IsSourceIndexFun.convex_indexRange (h : IsSourceIndexFun aStar φ) :
    Convex ℝ (indexRange aStar φ) :=
  convex_indexRange_of h.continuousOn h.tendsto_zero h.strictMonoOn

/-- Positivity of elements in `indexRange aStar φ`. -/
theorem IsSourceIndexFun.indexRange_pos (h : IsSourceIndexFun aStar φ) {s : ℝ}
    (hs : s ∈ indexRange aStar φ) : 0 < s := by
  obtain ⟨μ, hμ, rfl⟩ := hs
  exact h.pos hμ

/-- Downward closure of `indexRange aStar φ` on `(0, s]`. -/
theorem IsSourceIndexFun.mem_indexRange_of_pos_of_le (h : IsSourceIndexFun aStar φ)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ∈ indexRange aStar φ) :
    r ∈ indexRange aStar φ := by
  rw [h.indexRange_eq] at hs ⊢
  exact mem_sourceInterval_of_pos_of_le hr hrs hs

/-- Scaling closure of `indexRange aStar φ` by factors `c ∈ (0, 1]`. -/
theorem IsSourceIndexFun.mem_indexRange_mul_le (h : IsSourceIndexFun aStar φ)
    {c s : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hs : s ∈ indexRange aStar φ) :
    c * s ∈ indexRange aStar φ :=
  h.mem_indexRange_of_pos_of_le (mul_pos hc0 (h.indexRange_pos hs))
    (mul_le_of_le_one_left (h.indexRange_pos hs).le hc1) hs

/-- Membership of `indexInv aStar φ s` in `sourceInterval aStar`. -/
theorem IsSourceIndexFun.indexInv_mem (_h : IsSourceIndexFun aStar φ) {s : ℝ}
    (hs : s ∈ indexRange aStar φ) : indexInv aStar φ s ∈ sourceInterval aStar :=
  indexInv_mem_of hs

/-- Positivity of `indexInv aStar φ s` for `s ∈ indexRange aStar φ`. -/
theorem IsSourceIndexFun.indexInv_pos (h : IsSourceIndexFun aStar φ) {s : ℝ}
    (hs : s ∈ indexRange aStar φ) : 0 < indexInv aStar φ s :=
  (h.indexInv_mem hs).1

/-- Right-inverse identity `φ (indexInv aStar φ s) = s`. -/
theorem IsSourceIndexFun.phi_indexInv (_h : IsSourceIndexFun aStar φ) {s : ℝ}
    (hs : s ∈ indexRange aStar φ) : φ (indexInv aStar φ s) = s :=
  phi_indexInv_of hs

/-- Left-inverse identity `indexInv aStar φ (φ μ) = μ`. -/
theorem IsSourceIndexFun.indexInv_phi (h : IsSourceIndexFun aStar φ) {μ : ℝ}
    (hμ : μ ∈ sourceInterval aStar) : indexInv aStar φ (φ μ) = μ :=
  indexInv_phi_of h.strictMonoOn hμ

/-- Strict monotonicity of `indexInv aStar φ` on `indexRange aStar φ`. -/
theorem IsSourceIndexFun.strictMonoOn_indexInv (h : IsSourceIndexFun aStar φ) :
    StrictMonoOn (indexInv aStar φ) (indexRange aStar φ) :=
  strictMonoOn_indexInv_of h.strictMonoOn

/-- Monotonicity of `indexInv aStar φ` on `indexRange aStar φ`. -/
theorem IsSourceIndexFun.monotoneOn_indexInv (h : IsSourceIndexFun aStar φ) :
    MonotoneOn (indexInv aStar φ) (indexRange aStar φ) :=
  h.strictMonoOn_indexInv.monotoneOn

/-- Continuity of `indexInv aStar φ` on `indexRange aStar φ`. -/
theorem IsSourceIndexFun.continuousOn_indexInv (h : IsSourceIndexFun aStar φ) :
    ContinuousOn (indexInv aStar φ) (indexRange aStar φ) :=
  continuousOn_indexInv_of h.continuousOn h.tendsto_zero h.strictMonoOn

/-- Right-hand limit `φ⁻¹(s) → 0` as `s → 0⁺`. -/
theorem IsSourceIndexFun.tendsto_indexInv_zero (h : IsSourceIndexFun aStar φ) :
    Tendsto (indexInv aStar φ) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨μ₀, hμ₀⟩ := nonempty_sourceInterval_iff.mpr h.aStar_pos
  let μ₁ := min (ε / 2) μ₀
  have hμ₁ : μ₁ ∈ sourceInterval aStar :=
    mem_sourceInterval_of_pos_of_le (lt_min (half_pos hε) hμ₀.1) (min_le_right _ _) hμ₀
  refine ⟨φ μ₁, h.pos hμ₁, fun s hs0 hs_dist ↦ ?_⟩
  have hs_pos : 0 < s := hs0
  have hs_lt : s < φ μ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs_dist
    exact hs_dist
  have hsJ : s ∈ indexRange aStar φ :=
    h.mem_indexRange_of_pos_of_le hs_pos hs_lt.le (h.phi_mem_indexRange hμ₁)
  have hinv_pos : 0 < indexInv aStar φ s := h.indexInv_pos hsJ
  have hinv_lt : indexInv aStar φ s < μ₁ := by
    have hsmono := h.strictMonoOn_indexInv hsJ (h.phi_mem_indexRange hμ₁) hs_lt
    simpa only [h.indexInv_phi hμ₁] using hsmono
  rw [Real.dist_eq, sub_zero, abs_of_pos hinv_pos]
  exact hinv_lt.trans_le ((min_le_left _ _).trans (half_lt_self hε).le)

/-- Companion evaluation `Θ(φ μ) = μ * φ μ` for `μ ∈ sourceInterval aStar`. -/
theorem IsSourceIndexFun.indexTheta_phi (h : IsSourceIndexFun aStar φ) {μ : ℝ}
    (hμ : μ ∈ sourceInterval aStar) : indexTheta aStar φ (φ μ) = μ * φ μ :=
  indexTheta_phi_of h.strictMonoOn hμ

/-- Strict positivity `0 < Θ(s)` for `s ∈ indexRange aStar φ`. -/
theorem IsSourceIndexFun.indexTheta_pos (h : IsSourceIndexFun aStar φ) {s : ℝ}
    (hs : s ∈ indexRange aStar φ) : 0 < indexTheta aStar φ s :=
  mul_pos (h.indexRange_pos hs) (h.indexInv_pos hs)

/-- Strict monotonicity of `Θ` on `indexRange aStar φ`. -/
theorem IsSourceIndexFun.strictMonoOn_indexTheta (h : IsSourceIndexFun aStar φ) :
    StrictMonoOn (indexTheta aStar φ) (indexRange aStar φ) := by
  intro s hs t ht hst
  exact mul_lt_mul' hst.le (h.strictMonoOn_indexInv hs ht hst)
    (h.indexInv_pos hs).le (h.indexRange_pos ht)

/-- Monotonicity of `Θ` on `indexRange aStar φ`. -/
theorem IsSourceIndexFun.monotoneOn_indexTheta (h : IsSourceIndexFun aStar φ) :
    MonotoneOn (indexTheta aStar φ) (indexRange aStar φ) :=
  h.strictMonoOn_indexTheta.monotoneOn

/-- Continuity of `Θ` on `indexRange aStar φ`. -/
theorem IsSourceIndexFun.continuousOn_indexTheta (h : IsSourceIndexFun aStar φ) :
    ContinuousOn (indexTheta aStar φ) (indexRange aStar φ) :=
  continuousOn_id.mul h.continuousOn_indexInv

/-- Right-hand limit `Θ(s) → 0` as `s → 0⁺`. -/
theorem IsSourceIndexFun.tendsto_indexTheta_zero (h : IsSourceIndexFun aStar φ) :
    Tendsto (indexTheta aStar φ) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun s ↦ s * indexInv aStar φ s) (𝓝[>] 0) (𝓝 (0 * 0)) :=
    (continuousWithinAt_id.tendsto).mul h.tendsto_indexInv_zero
  have hfun : (fun s ↦ s * indexInv aStar φ s) = indexTheta aStar φ :=
    funext fun s ↦ (indexTheta_def _ _ s).symm
  simpa only [zero_mul, hfun] using ht

/-- Positivity `0 < thetaSup aStar φ`. -/
theorem IsSourceIndexFun.thetaSup_pos (h : IsSourceIndexFun aStar φ) :
    0 < thetaSup aStar φ := by
  obtain ⟨μ, hμ⟩ := nonempty_sourceInterval_iff.mpr h.aStar_pos
  exact (ENNReal.ofReal_pos.mpr (mul_pos hμ.1 (h.pos hμ))).trans_le
    (le_iSup (fun x : sourceInterval aStar ↦ ENNReal.ofReal (x.1 * φ x.1)) ⟨μ, hμ⟩)

/-- Range characterization `thetaRange aStar φ = sourceInterval (thetaSup aStar φ)`. -/
theorem IsSourceIndexFun.thetaRange_eq (h : IsSourceIndexFun aStar φ) :
    thetaRange aStar φ = sourceInterval (thetaSup aStar φ) := by
  have himg : thetaRange aStar φ = (fun μ ↦ μ * φ μ) '' sourceInterval aStar := by
    ext z
    simp only [mem_thetaRange, mem_indexRange, mem_image]
    constructor
    · rintro ⟨s, ⟨μ, hμ, rfl⟩, hz⟩
      exact ⟨μ, hμ, by rwa [← h.indexTheta_phi hμ]⟩
    · rintro ⟨μ, hμ, hz⟩
      exact ⟨φ μ, ⟨μ, hμ, rfl⟩, by rwa [h.indexTheta_phi hμ]⟩
  rw [himg]
  have hcomp_cont : ContinuousOn (fun μ ↦ μ * φ μ) (sourceInterval aStar) :=
    continuousOn_id.mul h.continuousOn
  have hcomp_tend : Tendsto (fun μ ↦ μ * φ μ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, zero_mul] using (continuousWithinAt_id.tendsto).mul h.tendsto_zero
  have hcomp_mono : StrictMonoOn (fun μ ↦ μ * φ μ) (sourceInterval aStar) := by
    intro μ hμ ν hν hμν
    exact mul_lt_mul' hμν.le (h.strictMonoOn hμ hν hμν) (h.nonneg hμ) hν.1
  exact indexRange_eq_sourceInterval_of hcomp_cont hcomp_tend hcomp_mono

/-- Openness of `thetaRange aStar φ`. -/
theorem IsSourceIndexFun.isOpen_thetaRange (h : IsSourceIndexFun aStar φ) :
    IsOpen (thetaRange aStar φ) := by
  rw [h.thetaRange_eq]; exact isOpen_sourceInterval _

/-- Convexity of `thetaRange aStar φ`. -/
theorem IsSourceIndexFun.convex_thetaRange (h : IsSourceIndexFun aStar φ) :
    Convex ℝ (thetaRange aStar φ) := by
  rw [h.thetaRange_eq]; exact convex_sourceInterval _

/-- Membership of `Θ(s)` in `thetaRange aStar φ`. -/
theorem IsSourceIndexFun.indexTheta_mem_thetaRange (_h : IsSourceIndexFun aStar φ) {s : ℝ}
    (hs : s ∈ indexRange aStar φ) : indexTheta aStar φ s ∈ thetaRange aStar φ :=
  ⟨s, hs, rfl⟩

/-- Membership of `μ * φ μ` in `thetaRange aStar φ`. -/
theorem IsSourceIndexFun.mul_phi_mem_thetaRange (h : IsSourceIndexFun aStar φ) {μ : ℝ}
    (hμ : μ ∈ sourceInterval aStar) : μ * φ μ ∈ thetaRange aStar φ := by
  simpa only [h.indexTheta_phi hμ] using h.indexTheta_mem_thetaRange (h.phi_mem_indexRange hμ)

/-- Positivity of elements in `thetaRange aStar φ`. -/
theorem IsSourceIndexFun.thetaRange_pos (h : IsSourceIndexFun aStar φ) {z : ℝ}
    (hz : z ∈ thetaRange aStar φ) : 0 < z := by
  rw [h.thetaRange_eq] at hz; exact hz.1

/-- Downward closure of `thetaRange aStar φ` on `(0, z]`. -/
theorem IsSourceIndexFun.mem_thetaRange_of_pos_of_le (h : IsSourceIndexFun aStar φ)
    {w z : ℝ} (hw : 0 < w) (hwz : w ≤ z) (hz : z ∈ thetaRange aStar φ) :
    w ∈ thetaRange aStar φ := by
  rw [h.thetaRange_eq] at hz ⊢
  exact mem_sourceInterval_of_pos_of_le hw hwz hz

/-- Scaling closure of `thetaRange aStar φ` by factors `c ∈ (0, 1]`. -/
theorem IsSourceIndexFun.mem_thetaRange_mul_le (h : IsSourceIndexFun aStar φ)
    {c z : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hz : z ∈ thetaRange aStar φ) :
    c * z ∈ thetaRange aStar φ :=
  h.mem_thetaRange_of_pos_of_le (mul_pos hc0 (h.thetaRange_pos hz))
    (mul_le_of_le_one_left (h.thetaRange_pos hz).le hc1) hz

/-- Membership of `Θ⁻¹(z)` in `indexRange aStar φ`. -/
theorem IsSourceIndexFun.thetaInv_mem (_h : IsSourceIndexFun aStar φ) {z : ℝ}
    (hz : z ∈ thetaRange aStar φ) : thetaInv aStar φ z ∈ indexRange aStar φ :=
  (surjOn_image (indexTheta aStar φ) (indexRange aStar φ)).mapsTo_invFunOn hz

/-- Positivity of `Θ⁻¹(z)` for `z ∈ thetaRange aStar φ`. -/
theorem IsSourceIndexFun.thetaInv_pos (h : IsSourceIndexFun aStar φ) {z : ℝ}
    (hz : z ∈ thetaRange aStar φ) : 0 < thetaInv aStar φ z :=
  h.indexRange_pos (h.thetaInv_mem hz)

/-- Right-inverse identity `Θ(Θ⁻¹(z)) = z` on `thetaRange aStar φ`. -/
theorem IsSourceIndexFun.indexTheta_thetaInv (_h : IsSourceIndexFun aStar φ) {z : ℝ}
    (hz : z ∈ thetaRange aStar φ) : indexTheta aStar φ (thetaInv aStar φ z) = z :=
  (surjOn_image (indexTheta aStar φ) (indexRange aStar φ)).rightInvOn_invFunOn hz

/-- Left-inverse identity `Θ⁻¹(Θ(s)) = s` on `indexRange aStar φ`. -/
theorem IsSourceIndexFun.thetaInv_indexTheta (h : IsSourceIndexFun aStar φ) {s : ℝ}
    (hs : s ∈ indexRange aStar φ) : thetaInv aStar φ (indexTheta aStar φ s) = s :=
  h.strictMonoOn_indexTheta.injOn.leftInvOn_invFunOn hs

/-- Inverse evaluation `Θ⁻¹(μ * φ μ) = φ μ` for `μ ∈ sourceInterval aStar`. -/
theorem IsSourceIndexFun.thetaInv_mul_phi (h : IsSourceIndexFun aStar φ) {μ : ℝ}
    (hμ : μ ∈ sourceInterval aStar) : thetaInv aStar φ (μ * φ μ) = φ μ := by
  rw [← h.indexTheta_phi hμ, h.thetaInv_indexTheta (h.phi_mem_indexRange hμ)]

/-- Strict monotonicity of `Θ⁻¹` on `thetaRange aStar φ`. -/
theorem IsSourceIndexFun.strictMonoOn_thetaInv (h : IsSourceIndexFun aStar φ) :
    StrictMonoOn (thetaInv aStar φ) (thetaRange aStar φ) := by
  intro w hw z hz hwz
  by_contra! hle
  have hTheta : indexTheta aStar φ (thetaInv aStar φ z) ≤
      indexTheta aStar φ (thetaInv aStar φ w) :=
    h.monotoneOn_indexTheta (h.thetaInv_mem hz) (h.thetaInv_mem hw) hle
  rw [h.indexTheta_thetaInv hz, h.indexTheta_thetaInv hw] at hTheta
  exact hwz.not_ge hTheta

/-- Monotonicity of `Θ⁻¹` on `thetaRange aStar φ`. -/
theorem IsSourceIndexFun.monotoneOn_thetaInv (h : IsSourceIndexFun aStar φ) :
    MonotoneOn (thetaInv aStar φ) (thetaRange aStar φ) :=
  h.strictMonoOn_thetaInv.monotoneOn

/-- Continuity of `Θ⁻¹` on `thetaRange aStar φ`. -/
theorem IsSourceIndexFun.continuousOn_thetaInv (h : IsSourceIndexFun aStar φ) :
    ContinuousOn (thetaInv aStar φ) (thetaRange aStar φ) := by
  have hopenZ : IsOpen (thetaRange aStar φ) := h.isOpen_thetaRange
  have him : thetaInv aStar φ '' thetaRange aStar φ = indexRange aStar φ := by
    ext s
    refine ⟨fun ⟨z, hz, hzs⟩ ↦ hzs ▸ h.thetaInv_mem hz, fun hs ↦
      ⟨indexTheta aStar φ s, h.indexTheta_mem_thetaRange hs, h.thetaInv_indexTheta hs⟩⟩
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  refine h.strictMonoOn_thetaInv.continuousAt_of_image_mem_nhds (hopenZ.mem_nhds hz) ?_
  rw [him]
  exact h.isOpen_indexRange.mem_nhds (h.thetaInv_mem hz)

/-- Right-hand limit `Θ⁻¹(z) → 0` as `z → 0⁺`. -/
theorem IsSourceIndexFun.tendsto_thetaInv_zero (h : IsSourceIndexFun aStar φ) :
    Tendsto (thetaInv aStar φ) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨μ₀, hμ₀⟩ := nonempty_sourceInterval_iff.mpr h.aStar_pos
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), φ μ < ε := h.tendsto_zero.eventually (gt_mem_nhds hε)
  obtain ⟨μ₁, hμ₁_ioo, hphi₁_lt⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsGT hμ₀.1) hev)
  have hμ₁ : μ₁ ∈ sourceInterval aStar := Ioo_subset_sourceInterval le_rfl hμ₀ hμ₁_ioo
  refine ⟨μ₁ * φ μ₁, mul_pos hμ₁.1 (h.pos hμ₁), fun z hz0 hz_dist ↦ ?_⟩
  have hz_pos : 0 < z := hz0
  have hz_lt : z < μ₁ * φ μ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos] at hz_dist
    exact hz_dist
  have hzZ : z ∈ thetaRange aStar φ :=
    h.mem_thetaRange_of_pos_of_le hz_pos hz_lt.le (h.mul_phi_mem_thetaRange hμ₁)
  have hinv_pos : 0 < thetaInv aStar φ z := h.thetaInv_pos hzZ
  have hinv_lt : thetaInv aStar φ z < φ μ₁ := by
    have hlt := h.strictMonoOn_thetaInv hzZ (h.mul_phi_mem_thetaRange hμ₁) hz_lt
    simpa only [h.thetaInv_mul_phi hμ₁] using hlt
  rw [Real.dist_eq, sub_zero, abs_of_pos hinv_pos]
  exact hinv_lt.trans hphi₁_lt

end SourceIndexFun

/-! ### Convex and concave scaling laws -/

section ScalingLaws

variable {aStar : ℝ≥0∞} {φ : ℝ → ℝ}

/-- Convex sublinearity of `Θ` on `(0, 1]` without assuming concavity of `φ`:
for `c ∈ (0, 1]` and `s ∈ J_φ`, `Θ(c s) ≤ c Θ(s)`. -/
theorem IsSourceIndexFun.indexTheta_mul_le (h : IsSourceIndexFun aStar φ) {c s : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hs : s ∈ indexRange aStar φ) :
    indexTheta aStar φ (c * s) ≤ c * indexTheta aStar φ s := by
  have hs_pos : 0 < s := h.indexRange_pos hs
  have hcs_pos : 0 < c * s := mul_pos hc0 hs_pos
  rcases eq_or_lt_of_le hc1 with rfl | hclt
  · simp
  have hbound : ∀ ε ∈ Ioo 0 (c * s),
      indexTheta aStar φ (c * s) ≤ indexTheta aStar φ ε + c * indexTheta aStar φ s := by
    intro ε hε
    have hεJ : ε ∈ indexRange aStar φ := h.mem_indexRange_of_pos_of_le hε.1
      (hε.2.le.trans (mul_le_of_le_one_left hs_pos.le hc1)) hs
    have hse_pos : 0 < s - ε := by linarith [hε.2, mul_lt_of_lt_one_left hs_pos hclt]
    let t : ℝ := (c * s - ε) / (s - ε)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hε.2.le) hse_pos.le
    have htc : t ≤ c := (div_le_iff₀ hse_pos).mpr (by nlinarith [hε.1, hc1])
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr (htc.trans hc1)
    have hcomb : (1 - t) * ε + t * s = c * s := by
      simp only [t]
      field_simp [hse_pos.ne']
      ring
    have hconv := h.convexOn.2 hεJ hs ht1 ht0 (by linarith)
    simp only [smul_eq_mul, hcomb] at hconv
    have hTheta_ε : 0 ≤ indexTheta aStar φ ε := (h.indexTheta_pos hεJ).le
    have hTheta_s : 0 ≤ indexTheta aStar φ s := (h.indexTheta_pos hs).le
    nlinarith [mul_le_of_le_one_left hTheta_ε (sub_le_self 1 ht0),
      mul_le_mul_of_nonneg_right htc hTheta_s]
  have hRHS : Tendsto (fun ε ↦ indexTheta aStar φ ε + c * indexTheta aStar φ s)
      (𝓝[>] 0) (𝓝 (0 + c * indexTheta aStar φ s)) :=
    h.tendsto_indexTheta_zero.add_const _
  rw [zero_add] at hRHS
  exact ge_of_tendsto hRHS (Filter.eventually_of_mem (Ioo_mem_nhdsGT hcs_pos) hbound)

/-- Convex quadratic scaling of `Θ`: `Θ(β^2 s) ≤ β^2 Θ(s)` for `β ∈ (0, 1]` and `s ∈ J_φ`. -/
theorem IsSourceIndexFun.indexTheta_sq_mul_le (h : IsSourceIndexFun aStar φ) {β s : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hs : s ∈ indexRange aStar φ) :
    indexTheta aStar φ (β ^ 2 * s) ≤ β ^ 2 * indexTheta aStar φ s :=
  h.indexTheta_mul_le (sq_pos_of_pos hβ0) (sq_le_one_iff₀ hβ0.le |>.mpr hβ1) hs

/-- Dual scaling for `Θ⁻¹` under `(0, 1]` contraction without concavity of `φ`:
`c * Θ⁻¹(z) ≤ Θ⁻¹(c * z)` for `c ∈ (0, 1]` and `z ∈ Z_φ`. -/
theorem IsSourceIndexFun.mul_thetaInv_le (h : IsSourceIndexFun aStar φ) {c z : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hz : z ∈ thetaRange aStar φ) :
    c * thetaInv aStar φ z ≤ thetaInv aStar φ (c * z) := by
  let s := thetaInv aStar φ z
  have hs : s ∈ indexRange aStar φ := h.thetaInv_mem hz
  have hcs : c * s ∈ indexRange aStar φ := h.mem_indexRange_mul_le hc0 hc1 hs
  have hcz : c * z ∈ thetaRange aStar φ := h.mem_thetaRange_mul_le hc0 hc1 hz
  have hTheta : indexTheta aStar φ (c * s) ≤ c * z := by
    calc indexTheta aStar φ (c * s) ≤ c * indexTheta aStar φ s := h.indexTheta_mul_le hc0 hc1 hs
      _ = c * z := by rw [h.indexTheta_thetaInv hz]
  simpa only [s, h.thetaInv_indexTheta hcs] using
    h.monotoneOn_thetaInv (h.indexTheta_mem_thetaRange hcs) hcz hTheta

/-- Quadratic inverse scaling without concavity of `φ`:
`β^2 Θ⁻¹(z) ≤ Θ⁻¹(β^2 z)` for `β ∈ (0, 1]` and `z ∈ Z_φ`. -/
theorem IsSourceIndexFun.sq_mul_thetaInv_le (h : IsSourceIndexFun aStar φ) {β z : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hz : z ∈ thetaRange aStar φ) :
    β ^ 2 * thetaInv aStar φ z ≤ thetaInv aStar φ (β ^ 2 * z) :=
  h.mul_thetaInv_le (sq_pos_of_pos hβ0) (sq_le_one_iff₀ hβ0.le |>.mpr hβ1) hz

/-- Linear dilation upper bound on `Θ⁻¹` for `1 ≤ C` when `z, C z ∈ Z_φ`:
`Θ⁻¹(C z) ≤ C Θ⁻¹(z)`. Useful for Morozov `0`-fallback order optimality. -/
theorem IsSourceIndexFun.thetaInv_mul_le_mul (h : IsSourceIndexFun aStar φ) {C z : ℝ}
    (hC : 1 ≤ C) (hCz : C * z ∈ thetaRange aStar φ) :
    thetaInv aStar φ (C * z) ≤ C * thetaInv aStar φ z := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hstep := h.mul_thetaInv_le (inv_pos.mpr hCpos) (inv_le_one_of_one_le₀ hC) hCz
  rw [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul] at hstep
  calc thetaInv aStar φ (C * z) = C * (C⁻¹ * thetaInv aStar φ (C * z)) := by
        field_simp [hCpos.ne']
    _ ≤ C * thetaInv aStar φ z := mul_le_mul_of_nonneg_left hstep hCpos.le

/-- Concave radial bound: if `φ` is concave on `(0, a*)`, then `t * φ(μ) ≤ φ(t * μ)` for all
`μ ∈ (0, a*)` and `t ∈ (0, 1]`. -/
theorem IsSourceIndexFun.phi_mul_ge (h : IsSourceIndexFun aStar φ)
    (hconc : ConcaveOn ℝ (sourceInterval aStar) φ) {t μ : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hμ : μ ∈ sourceInterval aStar) :
    t * φ μ ≤ φ (t * μ) := by
  rcases eq_or_lt_of_le ht1 with rfl | _htlt
  · simp
  have htμ : t * μ ∈ sourceInterval aStar := mem_sourceInterval_mul_of_mem ht0 ht1 hμ
  have hbound : ∀ ε ∈ Ioo 0 μ, t * φ μ ≤ φ (t * μ + (1 - t) * ε) := fun ε hε ↦ by
    have hεS : ε ∈ sourceInterval aStar := mem_sourceInterval_of_pos_of_le hε.1 hε.2.le hμ
    have hconv := hconc.2 hμ hεS ht0.le (sub_nonneg.mpr ht1) (by ring)
    have hε_nonneg : 0 ≤ (1 - t) * φ ε := mul_nonneg (sub_nonneg.mpr ht1) (h.nonneg hεS)
    simp only [smul_eq_mul] at hconv
    linarith
  have hlim : Tendsto (fun ε ↦ φ (t * μ + (1 - t) * ε)) (𝓝[>] 0) (𝓝 (φ (t * μ))) := by
    have hcontAt : ContinuousAt φ (t * μ) :=
      h.continuousOn.continuousAt ((isOpen_sourceInterval aStar).mem_nhds htμ)
    have hlin : Tendsto (fun ε : ℝ ↦ t * μ + (1 - t) * ε) (𝓝[>] 0) (𝓝 (t * μ)) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        continuousWithinAt_id.tendsto
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hid)
    exact hcontAt.tendsto.comp hlin
  exact ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT hμ.1) hbound)

/-- Concatenated inverse bound under concave `φ`: for `t ∈ (0, 1]` and `s ∈ J_φ`,
`φ⁻¹(t s) ≤ t φ⁻¹(s)`. -/
theorem IsSourceIndexFun.indexInv_mul_le (h : IsSourceIndexFun aStar φ)
    (hconc : ConcaveOn ℝ (sourceInterval aStar) φ) {t s : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hs : s ∈ indexRange aStar φ) :
    indexInv aStar φ (t * s) ≤ t * indexInv aStar φ s := by
  let μ := indexInv aStar φ s
  have hμ : μ ∈ sourceInterval aStar := h.indexInv_mem hs
  have hts : t * s ∈ indexRange aStar φ := h.mem_indexRange_mul_le ht0 ht1 hs
  have htμ : t * μ ∈ sourceInterval aStar := mem_sourceInterval_mul_of_mem ht0 ht1 hμ
  have hle : t * s ≤ φ (t * μ) := by
    calc t * s = t * φ μ := by rw [h.phi_indexInv hs]
      _ ≤ φ (t * μ) := h.phi_mul_ge hconc ht0 ht1 hμ
  simpa only [h.indexInv_phi htμ] using
    h.monotoneOn_indexInv hts (h.phi_mem_indexRange htμ) hle

/-- Concatenated convexity scaling for `Θ` under concave `φ`:
`Θ(t s) ≤ t^2 Θ(s)` for all `t ∈ [0, 1]` and `s ∈ J_φ`. -/
theorem IsSourceIndexFun.indexTheta_mul_le_sq (h : IsSourceIndexFun aStar φ)
    (hconc : ConcaveOn ℝ (sourceInterval aStar) φ) {t s : ℝ}
    (ht : t ∈ Icc 0 1) (hs : s ∈ indexRange aStar φ) :
    indexTheta aStar φ (t * s) ≤ t ^ 2 * indexTheta aStar φ s := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  calc indexTheta aStar φ (t * s) = (t * s) * indexInv aStar φ (t * s) :=
      indexTheta_def _ _ _
    _ ≤ (t * s) * (t * indexInv aStar φ s) :=
      mul_le_mul_of_nonneg_left (h.indexInv_mul_le hconc ht0 ht.2 hs)
        (mul_nonneg ht0.le (h.indexRange_pos hs).le)
    _ = t ^ 2 * indexTheta aStar φ s := by rw [indexTheta_def]; ring

/-- Dual concatenated scaling under concave `φ`:
`t * Θ⁻¹(z) ≤ Θ⁻¹(t^2 z)` for all `t ∈ (0, 1]` and `z ∈ Z_φ`. -/
theorem IsSourceIndexFun.mul_thetaInv_le_thetaInv_sq (h : IsSourceIndexFun aStar φ)
    (hconc : ConcaveOn ℝ (sourceInterval aStar) φ) {t z : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hz : z ∈ thetaRange aStar φ) :
    t * thetaInv aStar φ z ≤ thetaInv aStar φ (t ^ 2 * z) := by
  let s := thetaInv aStar φ z
  have hs : s ∈ indexRange aStar φ := h.thetaInv_mem hz
  have hts : t * s ∈ indexRange aStar φ := h.mem_indexRange_mul_le ht0 ht1 hs
  have ht2z : t ^ 2 * z ∈ thetaRange aStar φ :=
    h.mem_thetaRange_mul_le (sq_pos_of_pos ht0) (sq_le_one_iff₀ ht0.le |>.mpr ht1) hz
  have hTheta : indexTheta aStar φ (t * s) ≤ t ^ 2 * z := by
    calc indexTheta aStar φ (t * s) ≤ t ^ 2 * indexTheta aStar φ s :=
        h.indexTheta_mul_le_sq hconc ⟨ht0.le, ht1⟩ hs
      _ = t ^ 2 * z := by rw [h.indexTheta_thetaInv hz]
  simpa only [s, h.thetaInv_indexTheta hts] using
    h.monotoneOn_thetaInv (h.indexTheta_mem_thetaRange hts) ht2z hTheta

end ScalingLaws

/-! ### Power and logarithmic index-function benchmarks and sharpness witness -/

section ConcreteFamilies

/-- For any `a* ∈ (0, ∞]` and `p > 0`, the Hölder power function `φ(μ) = μ ^ p` satisfies
`IsSourceIndexFun aStar`. -/
theorem isSourceIndexFun_rpow {aStar : ℝ≥0∞} (ha : 0 < aStar) {p : ℝ} (hp : 0 < p) :
    IsSourceIndexFun aStar (fun μ : ℝ ↦ μ ^ p) := by
  have hcont : ContinuousOn (fun μ : ℝ ↦ μ ^ p) (sourceInterval aStar) := fun _ hμ ↦
    (Real.continuousAt_rpow_const _ _ (Or.inl hμ.1.ne')).continuousWithinAt
  have htend : Tendsto (fun μ : ℝ ↦ μ ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left
      nhdsWithin_le_nhds |>.trans_eq (by simp [Real.zero_rpow hp.ne'])
  have hmono : StrictMonoOn (fun μ : ℝ ↦ μ ^ p) (sourceInterval aStar) := fun μ hμ ν _ hμν ↦
    Real.rpow_lt_rpow hμ.1.le hμν hp
  have hpos : ∀ μ ∈ sourceInterval aStar, 0 < μ ^ p := fun _ hμ ↦ Real.rpow_pos_of_pos hμ.1 p
  have hinv_eq : EqOn (indexInv aStar (fun μ : ℝ ↦ μ ^ p)) (fun s ↦ s ^ p⁻¹)
      (indexRange aStar (fun μ : ℝ ↦ μ ^ p)) := by
    refine (indexTheta_eq_on_of hmono (ψ := fun s ↦ s ^ p⁻¹) ?_).1
    rintro s ⟨μ, hμ, rfl⟩
    have hpow : (μ ^ p) ^ p⁻¹ = μ := Real.rpow_rpow_inv hμ.1.le hp.ne'
    refine ⟨?_, ?_⟩
    · rwa [hpow]
    · rw [hpow]
  have hTheta_eq : EqOn (indexTheta aStar (fun μ : ℝ ↦ μ ^ p)) (fun s ↦ s ^ (1 + p⁻¹))
      (indexRange aStar (fun μ : ℝ ↦ μ ^ p)) := by
    rintro s ⟨μ, hμ, rfl⟩
    have hs_pos : 0 < μ ^ p := Real.rpow_pos_of_pos hμ.1 p
    rw [indexTheta_def, hinv_eq ⟨μ, hμ, rfl⟩, ← Real.rpow_one_add' hs_pos.le (by positivity)]
  have hJ_sub : indexRange aStar (fun μ : ℝ ↦ μ ^ p) ⊆ Ici 0 := by
    rintro _ ⟨μ, hμ, rfl⟩
    exact Real.rpow_nonneg hμ.1.le p
  have hconvJ := convex_indexRange_of hcont htend hmono
  have hconv_rpow : ConvexOn ℝ (indexRange aStar (fun μ : ℝ ↦ μ ^ p)) (fun s ↦ s ^ (1 + p⁻¹)) :=
    (convexOn_rpow (by linarith [inv_pos.mpr hp])).subset hJ_sub hconvJ
  exact ⟨ha, hcont, htend, hmono, hpos, hconv_rpow.congr hTheta_eq.symm⟩

/-- For `0 < p ≤ 1`, `μ ↦ μ ^ p` is concave on `sourceInterval aStar`. -/
theorem concaveOn_rpow_sourceInterval (aStar : ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ConcaveOn ℝ (sourceInterval aStar) (fun μ : ℝ ↦ μ ^ p) := by
  have hopen : IsOpen (sourceInterval aStar) := isOpen_sourceInterval aStar
  have hint : interior (sourceInterval aStar) = sourceInterval aStar := hopen.interior_eq
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_sourceInterval aStar)
    (fun μ hμ ↦ (Real.continuousAt_rpow_const _ _ (Or.inl hμ.1.ne')).continuousWithinAt)
    (f' := fun μ ↦ p * μ ^ (p - 1))
    (f'' := fun μ ↦ p * (p - 1) * μ ^ (p - 2)) ?_ ?_ ?_
  · intro μ hμ
    rw [hint] at hμ
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hμ.1.ne')).hasDerivWithinAt
  · intro μ hμ
    rw [hint] at hμ
    have hd := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hμ.1.ne')).const_mul p
    have hexp : p - 1 - 1 = p - 2 := by ring
    simpa only [mul_assoc, hexp] using hd.hasDerivWithinAt
  · intro μ hμ
    rw [hint] at hμ
    have hp_sub : p - 1 ≤ 0 := sub_nonpos.mpr hp1
    have hpow : 0 ≤ μ ^ (p - 2) := Real.rpow_nonneg hμ.1.le _
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp0.le hp_sub) hpow

/-- Range of `μ ↦ μ ^ p` (`p > 0`) on `(0, ∞)` is `Ioi 0`. -/
@[simp] theorem indexRange_rpow_top {p : ℝ} (hp : 0 < p) :
    indexRange ⊤ (fun μ : ℝ ↦ μ ^ p) = Ioi 0 := by
  ext s
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    exact Real.rpow_pos_of_pos hμ.1 p
  · intro hs
    exact ⟨s ^ p⁻¹, by simp [Real.rpow_pos_of_pos hs], Real.rpow_inv_rpow hs.le hp.ne'⟩

/-- Companion range `Z_φ` of `μ ↦ μ ^ p` (`p > 0`) on `(0, ∞)` is `Ioi 0`. -/
@[simp] theorem thetaRange_rpow_top {p : ℝ} (hp : 0 < p) :
    thetaRange ⊤ (fun μ : ℝ ↦ μ ^ p) = Ioi 0 := by
  have hφ := isSourceIndexFun_rpow (aStar := ⊤) ENNReal.zero_lt_top hp
  ext z
  refine ⟨fun hz ↦ hφ.thetaRange_pos hz, fun hz ↦ ?_⟩
  let q := p + 1
  have hq : 0 < q := by positivity
  let μ := z ^ q⁻¹
  have hμ : μ ∈ sourceInterval ⊤ := by simp [μ, Real.rpow_pos_of_pos hz]
  have hmul : μ * μ ^ p = z := by
    calc z ^ q⁻¹ * (z ^ q⁻¹) ^ p = (z ^ q⁻¹) ^ (1 + p) := by
          rw [Real.rpow_add (Real.rpow_pos_of_pos hz _), Real.rpow_one]
      _ = z ^ (q⁻¹ * (1 + p)) := (Real.rpow_mul hz.le _ _).symm
      _ = z ^ (1 : ℝ) := by simp [q, add_comm, inv_mul_cancel₀ hq.ne']
      _ = z := Real.rpow_one z
  simpa only [hmul] using hφ.mul_phi_mem_thetaRange hμ

/-- Explicit formula `Θ⁻¹(z) = z ^ (p / (p + 1))` for `φ(μ) = μ ^ p`. -/
theorem thetaInv_rpow_apply {aStar : ℝ≥0∞} {p z : ℝ} (hp : 0 < p)
    (hz : z ∈ thetaRange aStar (fun μ : ℝ ↦ μ ^ p)) :
    thetaInv aStar (fun μ : ℝ ↦ μ ^ p) z = z ^ (p / (p + 1)) := by
  obtain ⟨s, hs, rfl⟩ := hz
  obtain ⟨μ, hμ, rfl⟩ := hs
  have ha : 0 < aStar := nonempty_sourceInterval_iff.mp ⟨μ, hμ⟩
  have hφ := isSourceIndexFun_rpow ha hp
  rw [hφ.indexTheta_phi hμ, hφ.thetaInv_mul_phi hμ]
  have hmul : μ * μ ^ p = μ ^ (p + 1) := by
    rw [← Real.rpow_one_add' hμ.1.le (by positivity), add_comm]
  rw [hmul, ← Real.rpow_mul hμ.1.le]
  congr 1
  field_simp [show p + 1 ≠ 0 by positivity]

/-- Logarithmic source index function `φ(μ) = (-log μ) ^ (-p)` is an `IsSourceIndexFun` on
`(0, a)` whenever `p > 0`, `0 < a ≤ 1`, and `a ≤ exp (p - 1)`. Note that when `0 < p < 1`,
`a ≤ exp (p - 1)` is sharp (`exp (p - 1) < 1`). -/
theorem isSourceIndexFun_negLogRpow {p a : ℝ} (hp : 0 < p) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (ha_exp : a ≤ Real.exp (p - 1)) :
    IsSourceIndexFun (ENNReal.ofReal a) (fun μ : ℝ ↦ (-Real.log μ) ^ (-p)) := by
  let φ : ℝ → ℝ := fun μ ↦ (-Real.log μ) ^ (-p)
  let aStar := ENNReal.ofReal a
  have ha_pos : 0 < aStar := ENNReal.ofReal_pos.mpr ha0
  have hIoo : sourceInterval aStar = Ioo 0 a := sourceInterval_ofReal ha0
  have hlog_neg : ∀ μ ∈ sourceInterval aStar, 0 < -Real.log μ := fun μ hμ ↦ by
    rw [hIoo] at hμ
    exact neg_pos.mpr (Real.log_neg hμ.1 (hμ.2.trans_le ha1))
  have hcont : ContinuousOn φ (sourceInterval aStar) := fun μ hμ ↦ by
    have hlog_cont : ContinuousAt (fun x ↦ -Real.log x) μ :=
      (Real.continuousAt_log hμ.1.ne').neg
    exact (hlog_cont.rpow_const (Or.inl (hlog_neg μ hμ).ne')).continuousWithinAt
  have htend : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hlog_tend : Tendsto (fun μ : ℝ ↦ -Real.log μ) (𝓝[>] 0) atTop :=
      tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
    exact (tendsto_rpow_neg_atTop hp).comp hlog_tend
  have hmono : StrictMonoOn φ (sourceInterval aStar) := fun μ hμ ν hν hμν ↦ by
    have hlog_lt : -Real.log ν < -Real.log μ :=
      neg_lt_neg (Real.log_lt_log hμ.1 hμν)
    exact Real.rpow_lt_rpow_of_neg (hlog_neg ν hν) hlog_lt (neg_lt_zero.mpr hp)
  have hpos : ∀ μ ∈ sourceInterval aStar, 0 < φ μ := fun μ hμ ↦
    Real.rpow_pos_of_pos (hlog_neg μ hμ) (-p)
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-(s ^ (-p⁻¹)))
  have hψ_spec : ∀ s ∈ indexRange aStar φ, ψ s ∈ sourceInterval aStar ∧ φ (ψ s) = s := by
    rintro s ⟨μ, hμ, rfl⟩
    have hneg : 0 < -Real.log μ := hlog_neg μ hμ
    have hpow_inv : (φ μ) ^ (-p⁻¹) = -Real.log μ := by
      simp only [φ, ← Real.rpow_mul hneg.le, neg_mul_neg, mul_inv_cancel₀ hp.ne', Real.rpow_one]
    have hψ_eq : ψ (φ μ) = μ := by
      simp only [ψ, hpow_inv, neg_neg, Real.exp_log hμ.1]
    refine ⟨?_, by rw [hψ_eq]⟩
    rwa [hψ_eq]
  have hTheta_eq : EqOn (indexTheta aStar φ) (fun s ↦ s * ψ s) (indexRange aStar φ) :=
    (indexTheta_eq_on_of hmono hψ_spec).2
  have hconv_g : ConvexOn ℝ (indexRange aStar φ) (fun s ↦ s * ψ s) := by
    let g : ℝ → ℝ := fun s ↦ s * Real.exp (-(s ^ (-p⁻¹)))
    let u : ℝ → ℝ := fun s ↦ s ^ (-p⁻¹)
    let g' : ℝ → ℝ := fun s ↦ Real.exp (-u s) * (1 + u s / p)
    let g'' : ℝ → ℝ := fun s ↦ Real.exp (-u s) * (u s / (p ^ 2 * s)) * (u s + p - 1)
    have hopenJ : IsOpen (indexRange aStar φ) := isOpen_indexRange_of hcont htend hmono
    have hconvJ : Convex ℝ (indexRange aStar φ) := convex_indexRange_of hcont htend hmono
    have hint : interior (indexRange aStar φ) = indexRange aStar φ := hopenJ.interior_eq
    have hg_cont : ContinuousOn g (indexRange aStar φ) := by
      rintro s ⟨μ, hμ, rfl⟩
      have hs0 : φ μ ≠ 0 := (hpos μ hμ).ne'
      have hu_cont : ContinuousAt u (φ μ) :=
        Real.continuousAt_rpow_const _ _ (Or.inl hs0)
      exact (continuousAt_id.mul
        (Real.continuous_exp.continuousAt.comp hu_cont.neg)).continuousWithinAt
    refine convexOn_of_hasDerivWithinAt2_nonneg hconvJ hg_cont (f' := g') (f'' := g'')
      ?_ ?_ ?_
    · intro s hs
      rw [hint] at hs
      obtain ⟨μ, hμ, rfl⟩ := hs
      have hs0 : 0 < φ μ := hpos μ hμ
      have hu : HasDerivAt u (-p⁻¹ * (φ μ) ^ (-p⁻¹ - 1)) (φ μ) :=
        Real.hasDerivAt_rpow_const (Or.inl hs0.ne')
      have heu : HasDerivAt (fun x ↦ Real.exp (-u x))
          (Real.exp (-u (φ μ)) * -(-p⁻¹ * (φ μ) ^ (-p⁻¹ - 1))) (φ μ) :=
        (hu.neg).exp
      have hprod := (hasDerivAt_id (φ μ)).mul heu
      have hval : 1 * Real.exp (-u (φ μ)) +
          φ μ * (Real.exp (-u (φ μ)) * -(-p⁻¹ * (φ μ) ^ (-p⁻¹ - 1))) = g' (φ μ) := by
        have hp_mul : φ μ * (φ μ) ^ (-p⁻¹ - 1) = u (φ μ) := by
          calc φ μ * (φ μ) ^ (-p⁻¹ - 1) = (φ μ) ^ (1 : ℝ) * (φ μ) ^ (-p⁻¹ - 1) := by
                rw [Real.rpow_one]
            _ = (φ μ) ^ (1 + (-p⁻¹ - 1)) := (Real.rpow_add hs0 _ _).symm
            _ = u (φ μ) := by simp [u]
        dsimp [g']
        calc 1 * Real.exp (-u (φ μ)) +
              φ μ * (Real.exp (-u (φ μ)) * -(-p⁻¹ * (φ μ) ^ (-p⁻¹ - 1)))
            = Real.exp (-u (φ μ)) * (1 + p⁻¹ * (φ μ * (φ μ) ^ (-p⁻¹ - 1))) := by ring
          _ = Real.exp (-u (φ μ)) * (1 + u (φ μ) / p) := by rw [hp_mul, div_eq_inv_mul]
      exact (hval ▸ hprod).hasDerivWithinAt
    · intro s hs
      rw [hint] at hs
      obtain ⟨μ, hμ, rfl⟩ := hs
      have hs0 : 0 < φ μ := hpos μ hμ
      have hu : HasDerivAt u (-p⁻¹ * (φ μ) ^ (-p⁻¹ - 1)) (φ μ) :=
        Real.hasDerivAt_rpow_const (Or.inl hs0.ne')
      have heu : HasDerivAt (fun x ↦ Real.exp (-u x))
          (Real.exp (-u (φ μ)) * -(-p⁻¹ * (φ μ) ^ (-p⁻¹ - 1))) (φ μ) :=
        (hu.neg).exp
      have hlin : HasDerivAt (fun x ↦ 1 + u x / p) ((-p⁻¹ * (φ μ) ^ (-p⁻¹ - 1)) / p) (φ μ) :=
        (hu.div_const p).const_add 1
      have hprod := heu.mul hlin
      have hp_mul : φ μ * (φ μ) ^ (-p⁻¹ - 1) = u (φ μ) := by
        calc φ μ * (φ μ) ^ (-p⁻¹ - 1) = (φ μ) ^ (1 : ℝ) * (φ μ) ^ (-p⁻¹ - 1) := by
              rw [Real.rpow_one]
          _ = (φ μ) ^ (1 + (-p⁻¹ - 1)) := (Real.rpow_add hs0 _ _).symm
          _ = u (φ μ) := by simp [u]
      have hpow_div : (φ μ) ^ (-p⁻¹ - 1) = u (φ μ) / φ μ := by
        rw [eq_div_iff hs0.ne', mul_comm]
        exact hp_mul
      have hval : (Real.exp (-u (φ μ)) * -(-p⁻¹ * (φ μ) ^ (-p⁻¹ - 1))) * (1 + u (φ μ) / p) +
          Real.exp (-u (φ μ)) * ((-p⁻¹ * (φ μ) ^ (-p⁻¹ - 1)) / p) = g'' (φ μ) := by
        rw [hpow_div]
        dsimp [g'']
        field_simp [hs0.ne', hp.ne']
        ring
      exact (hval ▸ hprod).hasDerivWithinAt
    · intro s hs
      rw [hint] at hs
      obtain ⟨μ, hμ, rfl⟩ := hs
      have hs0 : 0 < φ μ := hpos μ hμ
      have hneg : 0 < -Real.log μ := hlog_neg μ hμ
      have hu_eq : u (φ μ) = -Real.log μ := by
        dsimp [u, φ]
        rw [← Real.rpow_mul hneg.le, neg_mul_neg, mul_inv_cancel₀ hp.ne', Real.rpow_one]
      have hμ_lt : μ < a := (hIoo ▸ hμ).2
      have hlog_le : Real.log a ≤ p - 1 := (Real.log_le_iff_le_exp ha0).mpr ha_exp
      have hlog_lt : Real.log μ < Real.log a := Real.log_lt_log hμ.1 hμ_lt
      have hu_ge : 0 ≤ u (φ μ) + p - 1 := by
        rw [hu_eq]
        linarith
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (div_nonneg (hu_eq ▸ hneg.le) (mul_nonneg (sq_nonneg p) hs0.le))) hu_ge
  exact ⟨ha_pos, hcont, htend, hmono, hpos, hconv_g.congr hTheta_eq.symm⟩

/-- Concavity of the logarithmic source index function `φ(μ) = (-log μ) ^ (-p)` on `(0, a)`
whenever `p > 0`, `0 < a`, and `a ≤ exp (-(p + 1))`. -/
theorem concaveOn_negLogRpow {p a : ℝ} (hp : 0 < p) (ha0 : 0 < a)
    (ha_exp : a ≤ Real.exp (-(p + 1))) :
    ConcaveOn ℝ (sourceInterval (ENNReal.ofReal a)) (fun μ : ℝ ↦ (-Real.log μ) ^ (-p)) := by
  let φ : ℝ → ℝ := fun μ ↦ (-Real.log μ) ^ (-p)
  let aStar := ENNReal.ofReal a
  have ha1 : a ≤ 1 := ha_exp.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hIoo : sourceInterval aStar = Ioo 0 a := sourceInterval_ofReal ha0
  have hopen : IsOpen (sourceInterval aStar) := isOpen_sourceInterval aStar
  have hint : interior (sourceInterval aStar) = sourceInterval aStar := hopen.interior_eq
  have hlog_neg : ∀ μ ∈ sourceInterval aStar, 0 < -Real.log μ := fun μ hμ ↦ by
    rw [hIoo] at hμ
    exact neg_pos.mpr (Real.log_neg hμ.1 (hμ.2.trans_le ha1))
  have hcont : ContinuousOn φ (sourceInterval aStar) := fun μ hμ ↦
    ((Real.continuousAt_log hμ.1.ne').neg.rpow_const
      (Or.inl (hlog_neg μ hμ).ne')).continuousWithinAt
  let u : ℝ → ℝ := fun μ ↦ -Real.log μ
  let φ' : ℝ → ℝ := fun μ ↦ p * (u μ) ^ (-p - 1) / μ
  let φ'' : ℝ → ℝ := fun μ ↦ p * (u μ) ^ (-p - 2) * (p + 1 - u μ) / μ ^ 2
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_sourceInterval aStar) hcont
    (f' := φ') (f'' := φ'') ?_ ?_ ?_
  · intro μ hμ
    rw [hint] at hμ
    have hu : HasDerivAt u (-μ⁻¹) μ := (Real.hasDerivAt_log hμ.1.ne').neg
    have hpow := hu.rpow_const (p := -p) (Or.inl (hlog_neg μ hμ).ne')
    convert hpow.hasDerivWithinAt using 1
    dsimp [φ']
    ring
  · intro μ hμ
    rw [hint] at hμ
    have hu : HasDerivAt u (-μ⁻¹) μ := (Real.hasDerivAt_log hμ.1.ne').neg
    have hpow := (hu.rpow_const (p := -p - 1) (Or.inl (hlog_neg μ hμ).ne')).const_mul p
    have hquot := hpow.div (hasDerivAt_id μ) hμ.1.ne'
    have hpow_mul : u μ ^ (-p - 1) = u μ * u μ ^ (-p - 2) := by
      calc u μ ^ (-p - 1) = u μ ^ (1 + (-p - 2)) := by ring_nf
        _ = u μ ^ (1 : ℝ) * u μ ^ (-p - 2) := Real.rpow_add (hlog_neg μ hμ) 1 (-p - 2)
        _ = u μ * u μ ^ (-p - 2) := by rw [Real.rpow_one]
    have hquot' : HasDerivAt φ' (φ'' μ) μ := by
      refine hquot.congr_deriv ?_
      dsimp [φ'']
      rw [hpow_mul, show -p - 1 - 1 = -p - 2 by ring]
      field_simp [hμ.1.ne']
      ring
    exact hquot'.hasDerivWithinAt
  · intro μ hμ
    rw [hint] at hμ
    have hμ_lt : μ < a := (hIoo ▸ hμ).2
    have hlog_lt : Real.log μ < Real.log a := Real.log_lt_log hμ.1 hμ_lt
    have hlog_le : Real.log a ≤ -(p + 1) := (Real.log_le_iff_le_exp ha0).mpr ha_exp
    have hu_ge : p + 1 - u μ ≤ 0 := by
      dsimp [u]
      linarith
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hp.le (Real.rpow_nonneg (hlog_neg μ hμ).le _)) hu_ge)
      (sq_nonneg μ)

/-- Sharpness witness for `isSourceIndexFun_negLogRpow`: for `p = 1/2` and `a* = 1`, the companion
function `Θ(s) = s * exp(-s^{-2})` is NOT convex on `φ((0, 1)) = (0, ∞)` (failing around
`s = 2, 3, 4`), so `IsSourceIndexFun (ENNReal.ofReal 1)` fails. -/
theorem not_isSourceIndexFun_negLogRpow_half_one :
    ¬ IsSourceIndexFun (ENNReal.ofReal 1) (fun μ : ℝ ↦ (-Real.log μ) ^ (-(1 / 2 : ℝ))) := by
  intro hφ
  let φ : ℝ → ℝ := fun μ ↦ (-Real.log μ) ^ (-(1 / 2 : ℝ))
  have hval : ∀ k : ℝ, 0 < k → φ (Real.exp (-(k ^ (-2 : ℝ)))) = k := fun k hk ↦ by
    dsimp [φ]
    rw [Real.log_exp, neg_neg, ← Real.rpow_mul hk.le]
    norm_num
  have hmem : ∀ k : ℝ, 1 < k → Real.exp (-(k ^ (-2 : ℝ))) ∈ sourceInterval (ENNReal.ofReal 1) :=
    fun k hk ↦ by
      rw [sourceInterval_ofReal zero_lt_one]
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
        (neg_lt_zero.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans hk) _))⟩
  have hmu : ∀ k : ℝ, 1 < k →
      indexTheta (ENNReal.ofReal 1) φ k = k * Real.exp (-(k ^ (-2 : ℝ))) := fun k hk ↦ by
    have hm := hmem k hk
    have hv := hval k (zero_lt_one.trans hk)
    nth_rw 1 [← hv]
    rw [hφ.indexTheta_phi hm, mul_comm]
    exact congrArg (· * Real.exp (-(k ^ (-2 : ℝ)))) hv
  have hs₁ : (2 : ℝ) ∈ indexRange (ENNReal.ofReal 1) φ :=
    hval 2 (by norm_num) ▸ hφ.phi_mem_indexRange (hmem 2 (by norm_num))
  have hs₂ : (4 : ℝ) ∈ indexRange (ENNReal.ofReal 1) φ :=
    hval 4 (by norm_num) ▸ hφ.phi_mem_indexRange (hmem 4 (by norm_num))
  have hconv := hφ.convexOn.2 hs₁ hs₂ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  change indexTheta (ENNReal.ofReal 1) φ ((1 / 2 : ℝ) • (2 : ℝ) + (1 / 2 : ℝ) • (4 : ℝ)) ≤
    (1 / 2 : ℝ) • indexTheta (ENNReal.ofReal 1) φ 2 +
      (1 / 2 : ℝ) • indexTheta (ENNReal.ofReal 1) φ 4 at hconv
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * 2 + (1 / 2 : ℝ) * 4 = 3 by norm_num,
    hmu 2 (by norm_num), hmu 3 (by norm_num), hmu 4 (by norm_num),
    show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num,
    show (3 : ℝ) ^ (-2 : ℝ) = 1 / 9 by norm_num,
    show (4 : ℝ) ^ (-2 : ℝ) = 1 / 16 by norm_num] at hconv
  have hb9 : (1 - 1 / 9 + (1 / 9 : ℝ) ^ 2 / 2) - (2 / 9) * (1 / 9 : ℝ) ^ 3 ≤
      Real.exp (-(1 / 9)) := by
    have h := Real.exp_bound (x := -(1 / 9)) (by norm_num) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.succ_eq_add_one] at h
    norm_num at h ⊢
    linarith [(abs_sub_le_iff.mp h).2]
  have hb4 : Real.exp (-(1 / 4)) ≤
      (1 - 1 / 4 + (1 / 4 : ℝ) ^ 2 / 2) + (2 / 9) * (1 / 4 : ℝ) ^ 3 := by
    have h := Real.exp_bound (x := -(1 / 4)) (by norm_num) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.succ_eq_add_one] at h
    norm_num at h ⊢
    linarith [(abs_sub_le_iff.mp h).1]
  have hb16 : Real.exp (-(1 / 16)) ≤
      (1 - 1 / 16 + (1 / 16 : ℝ) ^ 2 / 2) + (2 / 9) * (1 / 16 : ℝ) ^ 3 := by
    have h := Real.exp_bound (x := -(1 / 16)) (by norm_num) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.succ_eq_add_one] at h
    norm_num at h ⊢
    linarith [(abs_sub_le_iff.mp h).1]
  linarith

end ConcreteFamilies

end PaperLib.DiagonalFrame
