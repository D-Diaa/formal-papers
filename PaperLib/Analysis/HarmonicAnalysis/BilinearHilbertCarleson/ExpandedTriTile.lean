module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Expanded Rank-One Tri-Tiles, High-Resolution Sub-Tiles, and Tree Functionals

This module develops the combinatorial and measure-theoretic geometry of expanded
(area $2^{am}$) rank-one tri-tiles, their area-$1$ high-resolution sub-tiles, concentric
interval dilations, lacunary and overlapping trees, strong disjointness, and the
$\mathrm{Size}$ and $\mathrm{Energy}$ functionals used in time-frequency analysis.

## Main definitions

* `MeasureTheory.dilateInterval`: concentric dilation $c \cdot [a, b)$ about the midpoint.
* `MeasureTheory.ExpandedTriTile`: expanded rank-one tri-tile parametrized by
  $(k, \ell, r) \in \mathbb{Z}^3$ with spatial length $2^k$ and frequency scale $2^{am - k}$.
* `MeasureTheory.FineTriTile`: area-$1$ high-resolution tri-tile subordinate to an expanded
  tri-tile, parametrized by $(p, n, u, v) \in \mathbb{Z}^4$.
* `MeasureTheory.TreeTop`, `MeasureTheory.IsLacunaryTree`, `MeasureTheory.IsOverlappingTree`,
  `MeasureTheory.IsTriTileTree`, `MeasureTheory.IsStronglyDisjointTrees`: tree geometry and
  strong disjointness with $3$-dilated spatial and frequency separation.
* `MeasureTheory.treeL2Avg`, `MeasureTheory.tileSize`, `MeasureTheory.tileEnergy`:
  $\ell^2$-averaged tree norms, tile $\mathrm{Size}$, and tile $\mathrm{Energy}$ functionals.

## Axioms

All results in this module are proved using only standard Lean axioms.
-/

open scoped ENNReal

public section

namespace MeasureTheory

/-! ### Concentric Interval Dilation -/

/-- Concentric dilation of `[a, b)` by factor `c` about its midpoint `(a + b) / 2`. -/
noncomputable def dilateInterval (c : ℝ) (a b : ℝ) : Set ℝ :=
  Set.Ico (((a + b) / 2) - c * ((b - a) / 2)) (((a + b) / 2) + c * ((b - a) / 2))

/-- Unfolding identity for `dilateInterval`. -/
theorem dilateInterval_def (c a b : ℝ) :
    dilateInterval c a b =
      Set.Ico (((a + b) / 2) - c * ((b - a) / 2)) (((a + b) / 2) + c * ((b - a) / 2)) := by
  rfl

/-- Membership characterization for `dilateInterval`. -/
theorem mem_dilateInterval_iff {c a b x : ℝ} :
    x ∈ dilateInterval c a b ↔
      ((a + b) / 2) - c * ((b - a) / 2) ≤ x ∧ x < ((a + b) / 2) + c * ((b - a) / 2) := by
  rfl

/-- Dilation by factor `1` recovers `[a, b)`. -/
@[simp]
theorem dilateInterval_one (a b : ℝ) : dilateInterval 1 a b = Set.Ico a b := by
  rw [dilateInterval_def]; congr 1 <;> ring

/-- For `1 ≤ c` and `a ≤ b`, `[a, b)` is contained in its concentric `c`-dilate. -/
theorem subset_dilateInterval {c a b : ℝ} (hc : 1 ≤ c) (hab : a ≤ b) :
    Set.Ico a b ⊆ dilateInterval c a b := by
  intro x hx
  rw [mem_dilateInterval_iff]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  constructor <;> nlinarith [hx.1, hx.2]

/-- Concentric dilation is monotone in `c` whenever `a ≤ b`. -/
theorem dilateInterval_mono {c₁ c₂ a b : ℝ} (hc : c₁ ≤ c₂) (hab : a ≤ b) :
    dilateInterval c₁ a b ⊆ dilateInterval c₂ a b := by
  intro x hx
  rw [mem_dilateInterval_iff] at hx ⊢
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  constructor <;> nlinarith [hx.1, hx.2]

/-- The Lebesgue measure of `dilateInterval c a b` equals `ENNReal.ofReal (c * (b - a))`. -/
theorem volume_dilateInterval (c a b : ℝ) :
    volume (dilateInterval c a b) = ENNReal.ofReal (c * (b - a)) := by
  rw [dilateInterval_def, Real.volume_Ico]; congr 1; ring

/-- Every concentrically dilated half-open interval is measurable. -/
theorem measurableSet_dilateInterval (c a b : ℝ) : MeasurableSet (dilateInterval c a b) := by
  rw [dilateInterval_def]; exact measurableSet_Ico

/-! ### Expanded Rank-One Tri-Tiles -/

/-- An expanded (Heisenberg area $2^{am}$) rank-one tri-tile parametrized by a scale `k : ℤ`,
a frequency shift `ℓ : ℤ`, and a spatial index `r : ℤ`. -/
@[ext]
structure ExpandedTriTile (a : ℝ) (m : ℕ) where
  /-- Dyadic spatial scale exponent. -/
  k : ℤ
  /-- Rank-one frequency index determining all three frequency intervals. -/
  ℓ : ℤ
  /-- Spatial translation index at scale `2^k`. -/
  r : ℤ
  deriving DecidableEq

namespace ExpandedTriTile

variable {a : ℝ} {m : ℕ}

/-- Left endpoint `r * 2^k` of the spatial interval of `P`. -/
noncomputable def spatialLeft (P : ExpandedTriTile a m) : ℝ := (P.r : ℝ) * (2 : ℝ) ^ P.k

/-- Right endpoint `(r + 1) * 2^k` of the spatial interval of `P`. -/
noncomputable def spatialRight (P : ExpandedTriTile a m) : ℝ := ((P.r : ℝ) + 1) * (2 : ℝ) ^ P.k

/-- Length `2^k` of the spatial interval of `P`. -/
noncomputable def spatialLen (P : ExpandedTriTile a m) : ℝ := (2 : ℝ) ^ P.k

/-- Spatial dyadic interval `I_P = [r * 2^k, (r + 1) * 2^k)`. -/
noncomputable def spatialInt (P : ExpandedTriTile a m) : Set ℝ :=
  Set.Ico P.spatialLeft P.spatialRight

/-- Concentric `c`-dilation of the spatial interval of `P`. -/
noncomputable def spatialDilate (c : ℝ) (P : ExpandedTriTile a m) : Set ℝ :=
  dilateInterval c P.spatialLeft P.spatialRight

/-- Frequency interval length `2^(a * m - k)` of `P`. -/
noncomputable def freqScale (P : ExpandedTriTile a m) : ℝ :=
  (2 : ℝ) ^ (a * (m : ℝ) - (P.k : ℝ))

/-- Integer frequency shift for the `j`-th component: `ℓ + 1`, `ℓ - 1`, `2 * ℓ`. -/
def freqShift (P : ExpandedTriTile a m) : Fin 3 → ℤ
  | 0 => P.ℓ + 1
  | 1 => P.ℓ - 1
  | 2 => 2 * P.ℓ

/-- Left endpoint of the `j`-th frequency interval of `P`. -/
noncomputable def freqLeft (P : ExpandedTriTile a m) (j : Fin 3) : ℝ :=
  (P.freqShift j : ℝ) * P.freqScale

/-- Right endpoint of the `j`-th frequency interval of `P`. -/
noncomputable def freqRight (P : ExpandedTriTile a m) (j : Fin 3) : ℝ :=
  ((P.freqShift j : ℝ) + 1) * P.freqScale

/-- The `j`-th frequency interval of `P`. -/
noncomputable def freqInt (P : ExpandedTriTile a m) (j : Fin 3) : Set ℝ :=
  Set.Ico (P.freqLeft j) (P.freqRight j)

/-- Concentric `c`-dilation of the `j`-th frequency interval of `P`. -/
noncomputable def freqDilate (c : ℝ) (P : ExpandedTriTile a m) (j : Fin 3) : Set ℝ :=
  dilateInterval c (P.freqLeft j) (P.freqRight j)

/-- Phase-space rectangle `I_P × ω_{P_j}` of the `j`-th component tile of `P`. -/
noncomputable def tileRegion (P : ExpandedTriTile a m) (j : Fin 3) : Set (ℝ × ℝ) :=
  P.spatialInt ×ˢ P.freqInt j

/-- Unfolding identity for `ExpandedTriTile.spatialLeft`. -/
theorem spatialLeft_def (P : ExpandedTriTile a m) :
    P.spatialLeft = (P.r : ℝ) * (2 : ℝ) ^ P.k := by rfl

/-- Unfolding identity for `ExpandedTriTile.spatialRight`. -/
theorem spatialRight_def (P : ExpandedTriTile a m) :
    P.spatialRight = ((P.r : ℝ) + 1) * (2 : ℝ) ^ P.k := by rfl

/-- Unfolding identity for `ExpandedTriTile.spatialLen`. -/
theorem spatialLen_def (P : ExpandedTriTile a m) : P.spatialLen = (2 : ℝ) ^ P.k := by rfl

/-- Unfolding identity for `ExpandedTriTile.spatialInt`. -/
theorem spatialInt_def (P : ExpandedTriTile a m) :
    P.spatialInt = Set.Ico P.spatialLeft P.spatialRight := by rfl

/-- Explicit dyadic half-open interval formula for `ExpandedTriTile.spatialInt`. -/
theorem spatialInt_eq_dyadicInt (P : ExpandedTriTile a m) :
    P.spatialInt = Set.Ico ((P.r : ℝ) * (2 : ℝ) ^ P.k) (((P.r : ℝ) + 1) * (2 : ℝ) ^ P.k) := by
  rfl

/-- Unfolding identity for `ExpandedTriTile.spatialDilate`. -/
theorem spatialDilate_def (c : ℝ) (P : ExpandedTriTile a m) :
    P.spatialDilate c = dilateInterval c P.spatialLeft P.spatialRight := by rfl

/-- Unfolding identity for `ExpandedTriTile.freqScale`. -/
theorem freqScale_def (P : ExpandedTriTile a m) :
    P.freqScale = (2 : ℝ) ^ (a * (m : ℝ) - (P.k : ℝ)) := by rfl

/-- Evaluation of `freqShift` on component `0`. -/
@[simp] theorem freqShift_zero (P : ExpandedTriTile a m) : P.freqShift 0 = P.ℓ + 1 := by rfl

/-- Evaluation of `freqShift` on component `1`. -/
@[simp] theorem freqShift_one (P : ExpandedTriTile a m) : P.freqShift 1 = P.ℓ - 1 := by rfl

/-- Evaluation of `freqShift` on component `2`. -/
@[simp] theorem freqShift_two (P : ExpandedTriTile a m) : P.freqShift 2 = 2 * P.ℓ := by rfl

/-- Unfolding identity for `ExpandedTriTile.freqLeft`. -/
theorem freqLeft_def (P : ExpandedTriTile a m) (j : Fin 3) :
    P.freqLeft j = (P.freqShift j : ℝ) * P.freqScale := by rfl

/-- Unfolding identity for `ExpandedTriTile.freqRight`. -/
theorem freqRight_def (P : ExpandedTriTile a m) (j : Fin 3) :
    P.freqRight j = ((P.freqShift j : ℝ) + 1) * P.freqScale := by rfl

/-- Unfolding identity for `ExpandedTriTile.freqInt`. -/
theorem freqInt_def (P : ExpandedTriTile a m) (j : Fin 3) :
    P.freqInt j = Set.Ico (P.freqLeft j) (P.freqRight j) := by rfl

/-- Unfolding identity for `ExpandedTriTile.freqDilate`. -/
theorem freqDilate_def (c : ℝ) (P : ExpandedTriTile a m) (j : Fin 3) :
    P.freqDilate c j = dilateInterval c (P.freqLeft j) (P.freqRight j) := by rfl

/-- Unfolding identity for `ExpandedTriTile.tileRegion`. -/
theorem tileRegion_def (P : ExpandedTriTile a m) (j : Fin 3) :
    P.tileRegion j = P.spatialInt ×ˢ P.freqInt j := by rfl

/-- The spatial length of an expanded tri-tile is strictly positive. -/
theorem spatialLen_pos (P : ExpandedTriTile a m) : 0 < P.spatialLen := by
  rw [spatialLen_def]; exact zpow_pos (by norm_num) P.k

/-- The frequency scale of an expanded tri-tile is strictly positive. -/
theorem freqScale_pos (P : ExpandedTriTile a m) : 0 < P.freqScale := by
  rw [freqScale_def]; exact Real.rpow_pos_of_pos (by norm_num) _

/-- The difference between spatial endpoints equals `spatialLen`. -/
theorem spatialRight_sub_spatialLeft (P : ExpandedTriTile a m) :
    P.spatialRight - P.spatialLeft = P.spatialLen := by
  rw [spatialRight_def, spatialLeft_def, spatialLen_def]; ring

/-- The left spatial endpoint is strictly less than the right spatial endpoint. -/
theorem spatialLeft_lt_spatialRight (P : ExpandedTriTile a m) :
    P.spatialLeft < P.spatialRight := by
  linarith [P.spatialRight_sub_spatialLeft, P.spatialLen_pos]

/-- The difference between frequency endpoints equals `freqScale`. -/
theorem freqRight_sub_freqLeft (P : ExpandedTriTile a m) (j : Fin 3) :
    P.freqRight j - P.freqLeft j = P.freqScale := by
  rw [freqRight_def, freqLeft_def]; ring

/-- The left frequency endpoint is strictly less than the right frequency endpoint. -/
theorem freqLeft_lt_freqRight (P : ExpandedTriTile a m) (j : Fin 3) :
    P.freqLeft j < P.freqRight j := by
  linarith [P.freqRight_sub_freqLeft j, P.freqScale_pos]

/-- The spatial interval of an expanded tri-tile is measurable. -/
theorem measurableSet_spatialInt (P : ExpandedTriTile a m) : MeasurableSet P.spatialInt := by
  rw [spatialInt_def]; exact measurableSet_Ico

/-- Each frequency interval of an expanded tri-tile is measurable. -/
theorem measurableSet_freqInt (P : ExpandedTriTile a m) (j : Fin 3) :
    MeasurableSet (P.freqInt j) := by
  rw [freqInt_def]; exact measurableSet_Ico

/-- The Lebesgue measure of the spatial interval equals `ENNReal.ofReal P.spatialLen`. -/
theorem volume_spatialInt (P : ExpandedTriTile a m) :
    volume P.spatialInt = ENNReal.ofReal P.spatialLen := by
  rw [spatialInt_def, Real.volume_Ico, P.spatialRight_sub_spatialLeft]

/-- The Lebesgue measure of each frequency interval equals `ENNReal.ofReal P.freqScale`. -/
theorem volume_freqInt (P : ExpandedTriTile a m) (j : Fin 3) :
    volume (P.freqInt j) = ENNReal.ofReal P.freqScale := by
  rw [freqInt_def, Real.volume_Ico, P.freqRight_sub_freqLeft j]

/-- Heisenberg area identity: `|I_P| · |ω_{P_j}| = 2^(a * m)`. -/
theorem area_eq (P : ExpandedTriTile a m) :
    P.spatialLen * P.freqScale = (2 : ℝ) ^ (a * (m : ℝ)) := by
  rw [spatialLen_def, freqScale_def, ← Real.rpow_intCast (2 : ℝ) P.k,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1; ring

/-- Whitney separation from the diagonal `{ξ = η}`: for `ξ ∈ ω_{P_0}` and `η ∈ ω_{P_1}`,
the difference `ξ - η` lies strictly between `freqScale` and `3 * freqScale`. -/
theorem whitney_gap {P : ExpandedTriTile a m} {ξ η : ℝ}
    (hξ : ξ ∈ P.freqInt 0) (hη : η ∈ P.freqInt 1) :
    P.freqScale < ξ - η ∧ ξ - η < 3 * P.freqScale := by
  rw [freqInt_def, Set.mem_Ico, freqLeft_def, freqRight_def, freqShift_zero] at hξ
  rw [freqInt_def, Set.mem_Ico, freqLeft_def, freqRight_def, freqShift_one] at hη
  push_cast at hξ hη
  constructor <;> linarith

/-- Sum-frequency inclusion: if `ξ ∈ ω_{P_0}` and `η ∈ ω_{P_1}`, then `ξ + η` lies in
`[freqLeft 2, freqLeft 2 + 2 * freqScale)`. -/
theorem freqInt_add_subset {P : ExpandedTriTile a m} {ξ η : ℝ}
    (hξ : ξ ∈ P.freqInt 0) (hη : η ∈ P.freqInt 1) :
    ξ + η ∈ Set.Ico (P.freqLeft 2) (P.freqLeft 2 + 2 * P.freqScale) := by
  rw [freqInt_def, Set.mem_Ico, freqLeft_def, freqRight_def, freqShift_zero] at hξ
  rw [freqInt_def, Set.mem_Ico, freqLeft_def, freqRight_def, freqShift_one] at hη
  rw [Set.mem_Ico, freqLeft_def, freqShift_two]
  push_cast at hξ hη ⊢
  constructor <;> linarith

/-- Rank-one uniqueness: equality of any single phase-space rectangle `I_P × ω_{P_j}` uniquely
determines the expanded tri-tile `P`. -/
theorem eq_of_tileRegion_eq {P Q : ExpandedTriTile a m} {j : Fin 3}
    (h : P.tileRegion j = Q.tileRegion j) : P = Q := by
  rw [tileRegion_def, tileRegion_def] at h
  have hsp : P.spatialInt = Q.spatialInt := by
    ext x
    constructor
    · intro hx
      exact (show (x, P.freqLeft j) ∈ Q.spatialInt ×ˢ Q.freqInt j from
        h ▸ ⟨hx, le_rfl, P.freqLeft_lt_freqRight j⟩).1
    · intro hx
      exact (show (x, Q.freqLeft j) ∈ P.spatialInt ×ˢ P.freqInt j from
        h.symm ▸ ⟨hx, le_rfl, Q.freqLeft_lt_freqRight j⟩).1
  have hfr : P.freqInt j = Q.freqInt j := by
    ext ξ
    constructor
    · intro hξ
      exact (show (P.spatialLeft, ξ) ∈ Q.spatialInt ×ˢ Q.freqInt j from
        h ▸ ⟨⟨le_rfl, P.spatialLeft_lt_spatialRight⟩, hξ⟩).2
    · intro hξ
      exact (show (Q.spatialLeft, ξ) ∈ P.spatialInt ×ˢ P.freqInt j from
        h.symm ▸ ⟨⟨le_rfl, Q.spatialLeft_lt_spatialRight⟩, hξ⟩).2
  rw [spatialInt_def, spatialInt_def,
    Set.Ico_eq_Ico_iff (Or.inl P.spatialLeft_lt_spatialRight)] at hsp
  have hlen : P.spatialLen = Q.spatialLen := by
    rw [← P.spatialRight_sub_spatialLeft, ← Q.spatialRight_sub_spatialLeft, hsp.1, hsp.2]
  have hk : P.k = Q.k := by
    rw [spatialLen_def, spatialLen_def] at hlen
    exact StrictMono.injective (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) hlen
  have hr : P.r = Q.r := by
    have hleft := hsp.1
    rw [spatialLeft_def, spatialLeft_def, hk] at hleft
    exact_mod_cast mul_right_cancel₀ (ne_of_gt (zpow_pos (by norm_num) Q.k)) hleft
  rw [freqInt_def, freqInt_def,
    Set.Ico_eq_Ico_iff (Or.inl (P.freqLeft_lt_freqRight j))] at hfr
  have hshift : P.freqShift j = Q.freqShift j := by
    have hfl := hfr.1
    rw [freqLeft_def, freqLeft_def, freqScale_def, freqScale_def, hk] at hfl
    have hne : (2 : ℝ) ^ (a * (m : ℝ) - (Q.k : ℝ)) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    exact_mod_cast mul_right_cancel₀ hne hfl
  have hℓ : P.ℓ = Q.ℓ := by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      freqShift_zero, freqShift_one, freqShift_two] at hshift <;> omega
  exact ExpandedTriTile.ext hk hℓ hr

end ExpandedTriTile

/-! ### Fine (Area-One) High-Resolution Tri-Tiles -/

/-- An area-$1$ high-resolution tri-tile subordinate to an expanded parent tri-tile `parent`,
parametrized by spatial indices `(p, n)` and frequency indices `(u, v)`. -/
@[ext]
structure FineTriTile (a : ℝ) (m : ℕ) where
  /-- Enclosing expanded tri-tile of area $2^{am}$. -/
  parent : ExpandedTriTile a m
  /-- Base spatial sub-index. -/
  p : ℤ
  /-- Spatial shift parameter separating the first two components. -/
  n : ℤ
  /-- First-component frequency sub-index. -/
  u : ℤ
  /-- Second-component frequency sub-index. -/
  v : ℤ
  deriving DecidableEq

namespace FineTriTile

variable {a : ℝ} {m : ℕ}

/-- Spatial length `2^(-(a * m / 2 - k))` of a fine tri-tile. -/
noncomputable def spatialLen (s : FineTriTile a m) : ℝ :=
  (2 : ℝ) ^ (-(a * (m : ℝ) / 2 - (s.parent.k : ℝ)))

/-- Frequency length `2^(a * m / 2 - k)` of a fine tri-tile. -/
noncomputable def freqLen (s : FineTriTile a m) : ℝ :=
  (2 : ℝ) ^ (a * (m : ℝ) / 2 - (s.parent.k : ℝ))

/-- Component-wise integer spatial sub-index: `p - n`, `p + n`, and `p`. -/
def spatialIdx (s : FineTriTile a m) : Fin 3 → ℤ
  | 0 => s.p - s.n
  | 1 => s.p + s.n
  | 2 => s.p

/-- Component-wise integer frequency sub-index: `u`, `v`, and `u + v`. -/
def freqIdx (s : FineTriTile a m) : Fin 3 → ℤ
  | 0 => s.u
  | 1 => s.v
  | 2 => s.u + s.v

/-- Left endpoint of the `j`-th spatial sub-interval, anchored at `(r - 1) * 2^k`. -/
noncomputable def spatialLeft (s : FineTriTile a m) (j : Fin 3) : ℝ :=
  ((s.parent.r : ℝ) - 1) * (2 : ℝ) ^ s.parent.k + (s.spatialIdx j : ℝ) * s.spatialLen

/-- Right endpoint of the `j`-th spatial sub-interval. -/
noncomputable def spatialRight (s : FineTriTile a m) (j : Fin 3) : ℝ :=
  s.spatialLeft j + s.spatialLen

/-- The `j`-th spatial interval of the fine tri-tile `s`. -/
noncomputable def spatialInt (s : FineTriTile a m) (j : Fin 3) : Set ℝ :=
  Set.Ico (s.spatialLeft j) (s.spatialRight j)

/-- Left endpoint of the `j`-th frequency sub-interval, anchored at `s.parent.freqLeft j`. -/
noncomputable def freqLeft (s : FineTriTile a m) (j : Fin 3) : ℝ :=
  s.parent.freqLeft j + (s.freqIdx j : ℝ) * s.freqLen

/-- Right endpoint of the `j`-th frequency sub-interval. -/
noncomputable def freqRight (s : FineTriTile a m) (j : Fin 3) : ℝ :=
  s.freqLeft j + s.freqLen

/-- The `j`-th frequency interval of the fine tri-tile `s`. -/
noncomputable def freqInt (s : FineTriTile a m) (j : Fin 3) : Set ℝ :=
  Set.Ico (s.freqLeft j) (s.freqRight j)

/-- Unfolding identity for `FineTriTile.spatialLen`. -/
theorem spatialLen_def (s : FineTriTile a m) :
    s.spatialLen = (2 : ℝ) ^ (-(a * (m : ℝ) / 2 - (s.parent.k : ℝ))) := by rfl

/-- Unfolding identity for `FineTriTile.freqLen`. -/
theorem freqLen_def (s : FineTriTile a m) :
    s.freqLen = (2 : ℝ) ^ (a * (m : ℝ) / 2 - (s.parent.k : ℝ)) := by rfl

/-- Evaluation of `FineTriTile.spatialIdx` on component `0`. -/
@[simp] theorem spatialIdx_zero (s : FineTriTile a m) : s.spatialIdx 0 = s.p - s.n := by rfl

/-- Evaluation of `FineTriTile.spatialIdx` on component `1`. -/
@[simp] theorem spatialIdx_one (s : FineTriTile a m) : s.spatialIdx 1 = s.p + s.n := by rfl

/-- Evaluation of `FineTriTile.spatialIdx` on component `2`. -/
@[simp] theorem spatialIdx_two (s : FineTriTile a m) : s.spatialIdx 2 = s.p := by rfl

/-- Evaluation of `FineTriTile.freqIdx` on component `0`. -/
@[simp] theorem freqIdx_zero (s : FineTriTile a m) : s.freqIdx 0 = s.u := by rfl

/-- Evaluation of `FineTriTile.freqIdx` on component `1`. -/
@[simp] theorem freqIdx_one (s : FineTriTile a m) : s.freqIdx 1 = s.v := by rfl

/-- Evaluation of `FineTriTile.freqIdx` on component `2`. -/
@[simp] theorem freqIdx_two (s : FineTriTile a m) : s.freqIdx 2 = s.u + s.v := by rfl

/-- Unfolding identity for `FineTriTile.spatialLeft`. -/
theorem spatialLeft_def (s : FineTriTile a m) (j : Fin 3) :
    s.spatialLeft j =
      ((s.parent.r : ℝ) - 1) * (2 : ℝ) ^ s.parent.k + (s.spatialIdx j : ℝ) * s.spatialLen := by
  rfl

/-- Unfolding identity for `FineTriTile.spatialRight`. -/
theorem spatialRight_def (s : FineTriTile a m) (j : Fin 3) :
    s.spatialRight j = s.spatialLeft j + s.spatialLen := by rfl

/-- Unfolding identity for `FineTriTile.spatialInt`. -/
theorem spatialInt_def (s : FineTriTile a m) (j : Fin 3) :
    s.spatialInt j = Set.Ico (s.spatialLeft j) (s.spatialRight j) := by rfl

/-- Unfolding identity for `FineTriTile.freqLeft`. -/
theorem freqLeft_def (s : FineTriTile a m) (j : Fin 3) :
    s.freqLeft j = s.parent.freqLeft j + (s.freqIdx j : ℝ) * s.freqLen := by rfl

/-- Unfolding identity for `FineTriTile.freqRight`. -/
theorem freqRight_def (s : FineTriTile a m) (j : Fin 3) :
    s.freqRight j = s.freqLeft j + s.freqLen := by rfl

/-- Unfolding identity for `FineTriTile.freqInt`. -/
theorem freqInt_def (s : FineTriTile a m) (j : Fin 3) :
    s.freqInt j = Set.Ico (s.freqLeft j) (s.freqRight j) := by rfl

/-- Heisenberg area-one identity for fine tri-tiles: `s.spatialLen * s.freqLen = 1`. -/
theorem area_eq_one (s : FineTriTile a m) : s.spatialLen * s.freqLen = 1 := by
  rw [spatialLen_def, freqLen_def, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  simp

/-- The spatial length of a fine tri-tile is strictly positive. -/
theorem spatialLen_pos (s : FineTriTile a m) : 0 < s.spatialLen := by
  rw [spatialLen_def]; exact Real.rpow_pos_of_pos (by norm_num) _

/-- The frequency length of a fine tri-tile is strictly positive. -/
theorem freqLen_pos (s : FineTriTile a m) : 0 < s.freqLen := by
  rw [freqLen_def]; exact Real.rpow_pos_of_pos (by norm_num) _

/-- Each spatial interval of a fine tri-tile is measurable. -/
theorem measurableSet_spatialInt (s : FineTriTile a m) (j : Fin 3) :
    MeasurableSet (s.spatialInt j) := by
  rw [spatialInt_def]; exact measurableSet_Ico

/-- Each frequency interval of a fine tri-tile is measurable. -/
theorem measurableSet_freqInt (s : FineTriTile a m) (j : Fin 3) :
    MeasurableSet (s.freqInt j) := by
  rw [freqInt_def]; exact measurableSet_Ico

/-- The Lebesgue measure of each fine spatial interval equals `ENNReal.ofReal s.spatialLen`. -/
theorem volume_spatialInt (s : FineTriTile a m) (j : Fin 3) :
    volume (s.spatialInt j) = ENNReal.ofReal s.spatialLen := by
  rw [spatialInt_def, Real.volume_Ico, spatialRight_def, add_sub_cancel_left]

/-- The Lebesgue measure of each fine frequency interval equals `ENNReal.ofReal s.freqLen`. -/
theorem volume_freqInt (s : FineTriTile a m) (j : Fin 3) :
    volume (s.freqInt j) = ENNReal.ofReal s.freqLen := by
  rw [freqInt_def, Real.volume_Ico, freqRight_def, add_sub_cancel_left]

end FineTriTile

/-! ### Trees, Strong Disjointness, Size, and Energy -/

/-- Top datum of a tri-tile tree: a nonempty spatial interval `[spatialLeft, spatialRight)`
and a three-component top frequency vector `freqTop`. -/
@[ext]
structure TreeTop where
  /-- Left endpoint of the spatial top interval. -/
  spatialLeft : ℝ
  /-- Right endpoint of the spatial top interval. -/
  spatialRight : ℝ
  /-- Positivity of the spatial top interval length. -/
  spatial_lt : spatialLeft < spatialRight
  /-- Three-component top frequency vector. -/
  freqTop : Fin 3 → ℝ

namespace TreeTop

/-- Spatial half-open interval `[spatialLeft, spatialRight)` of a tree top. -/
def spatialInt (top : TreeTop) : Set ℝ := Set.Ico top.spatialLeft top.spatialRight

/-- Length `spatialRight - spatialLeft` of the spatial top interval. -/
def spatialLen (top : TreeTop) : ℝ := top.spatialRight - top.spatialLeft

/-- Concentric `c`-dilation of the spatial top interval. -/
noncomputable def spatialDilate (c : ℝ) (top : TreeTop) : Set ℝ :=
  dilateInterval c top.spatialLeft top.spatialRight

/-- Unfolding identity for `TreeTop.spatialInt`. -/
theorem spatialInt_def (top : TreeTop) :
    top.spatialInt = Set.Ico top.spatialLeft top.spatialRight := by rfl

/-- Unfolding identity for `TreeTop.spatialLen`. -/
theorem spatialLen_def (top : TreeTop) :
    top.spatialLen = top.spatialRight - top.spatialLeft := by rfl

/-- Unfolding identity for `TreeTop.spatialDilate`. -/
theorem spatialDilate_def (c : ℝ) (top : TreeTop) :
    top.spatialDilate c = dilateInterval c top.spatialLeft top.spatialRight := by rfl

/-- The spatial length of a tree top is strictly positive. -/
theorem spatialLen_pos (top : TreeTop) : 0 < top.spatialLen := sub_pos.mpr top.spatial_lt

/-- The Lebesgue measure of a tree top spatial interval equals `ENNReal.ofReal top.spatialLen`. -/
theorem volume_spatialInt (top : TreeTop) :
    volume top.spatialInt = ENNReal.ofReal top.spatialLen := by
  rw [spatialInt_def, Real.volume_Ico, spatialLen_def]

/-- The spatial top interval is measurable. -/
theorem measurableSet_spatialInt (top : TreeTop) : MeasurableSet top.spatialInt := by
  rw [spatialInt_def]; exact measurableSet_Ico

end TreeTop

variable {a : ℝ} {m : ℕ}

/-- A finite set `T` of expanded tri-tiles is a `j`-lacunary tree with top `top` if every
`P ∈ T` satisfies `top.freqTop j ∈ 3 ω_{P_j} \ ω_{P_j}` and `I_P ⊆ I_top`. -/
def IsLacunaryTree (j : Fin 3) (top : TreeTop) (T : Finset (ExpandedTriTile a m)) : Prop :=
  ∀ P ∈ T, top.freqTop j ∈ P.freqDilate 3 j \ P.freqInt j ∧ P.spatialInt ⊆ top.spatialInt

/-- A finite set `T` of expanded tri-tiles is a `j`-overlapping tree with top `top` if every
`P ∈ T` satisfies `top.freqTop j ∈ ω_{P_j}` and `I_P ⊆ I_top`. -/
def IsOverlappingTree (j : Fin 3) (top : TreeTop) (T : Finset (ExpandedTriTile a m)) : Prop :=
  ∀ P ∈ T, top.freqTop j ∈ P.freqInt j ∧ P.spatialInt ⊆ top.spatialInt

/-- A finite set `T` of expanded tri-tiles is a tri-tile tree with top `top` if it is either
`j`-lacunary or `j`-overlapping for some component `j : Fin 3`. -/
def IsTriTileTree (top : TreeTop) (T : Finset (ExpandedTriTile a m)) : Prop :=
  ∃ j : Fin 3, IsLacunaryTree j top T ∨ IsOverlappingTree j top T

/-- Symmetric strong `j`-disjointness of two trees `(top₁, T₁)` and `(top₂, T₂)` with
$3$-dilated spatial and frequency separation. -/
def IsStronglyDisjointTrees (j : Fin 3) (top₁ top₂ : TreeTop)
    (T₁ T₂ : Finset (ExpandedTriTile a m)) : Prop :=
  (∀ P ∈ T₁, ∀ P' ∈ T₂, Disjoint (P.freqDilate 3 j) (P'.freqDilate 3 j)) ∨
    ((∀ P ∈ T₁, ∀ P' ∈ T₂,
        ¬ Disjoint (P.freqDilate 3 j) (P'.freqDilate 3 j) →
        P.freqScale < P'.freqScale → Disjoint P'.spatialInt (top₁.spatialDilate 3)) ∧
      (∀ P ∈ T₁, ∀ P' ∈ T₂,
        ¬ Disjoint (P.freqDilate 3 j) (P'.freqDilate 3 j) →
        P'.freqScale < P.freqScale → Disjoint P.spatialInt (top₂.spatialDilate 3)))

/-- Unfolding characterization of `IsLacunaryTree`. -/
theorem isLacunaryTree_iff (j : Fin 3) (top : TreeTop) (T : Finset (ExpandedTriTile a m)) :
    IsLacunaryTree j top T ↔
      ∀ P ∈ T,
        top.freqTop j ∈ P.freqDilate 3 j \ P.freqInt j ∧ P.spatialInt ⊆ top.spatialInt := by
  rfl

/-- Unfolding characterization of `IsOverlappingTree`. -/
theorem isOverlappingTree_iff (j : Fin 3) (top : TreeTop) (T : Finset (ExpandedTriTile a m)) :
    IsOverlappingTree j top T ↔
      ∀ P ∈ T, top.freqTop j ∈ P.freqInt j ∧ P.spatialInt ⊆ top.spatialInt := by rfl

/-- Unfolding characterization of `IsTriTileTree`. -/
theorem isTriTileTree_iff (top : TreeTop) (T : Finset (ExpandedTriTile a m)) :
    IsTriTileTree top T ↔
      ∃ j : Fin 3, IsLacunaryTree j top T ∨ IsOverlappingTree j top T := by rfl

/-- Unfolding characterization of `IsStronglyDisjointTrees`. -/
theorem isStronglyDisjointTrees_iff (j : Fin 3) (top₁ top₂ : TreeTop)
    (T₁ T₂ : Finset (ExpandedTriTile a m)) :
    IsStronglyDisjointTrees j top₁ top₂ T₁ T₂ ↔
      (∀ P ∈ T₁, ∀ P' ∈ T₂, Disjoint (P.freqDilate 3 j) (P'.freqDilate 3 j)) ∨
        ((∀ P ∈ T₁, ∀ P' ∈ T₂,
            ¬ Disjoint (P.freqDilate 3 j) (P'.freqDilate 3 j) →
            P.freqScale < P'.freqScale → Disjoint P'.spatialInt (top₁.spatialDilate 3)) ∧
          (∀ P ∈ T₁, ∀ P' ∈ T₂,
            ¬ Disjoint (P.freqDilate 3 j) (P'.freqDilate 3 j) →
            P'.freqScale < P.freqScale → Disjoint P.spatialInt (top₂.spatialDilate 3))) := by
  rfl

/-- The empty collection is a `j`-lacunary tree for any top. -/
@[simp]
theorem isLacunaryTree_empty (j : Fin 3) (top : TreeTop) :
    IsLacunaryTree j top (∅ : Finset (ExpandedTriTile a m)) := by
  intro P hP; simp at hP

/-- Any subset of a `j`-lacunary tree is again a `j`-lacunary tree with the same top. -/
theorem isLacunaryTree_subset {j : Fin 3} {top : TreeTop} {T₁ T₂ : Finset (ExpandedTriTile a m)}
    (hsub : T₁ ⊆ T₂) (hT : IsLacunaryTree j top T₂) : IsLacunaryTree j top T₁ :=
  fun P hP ↦ hT P (hsub hP)

/-- The empty collection is a `j`-overlapping tree for any top. -/
@[simp]
theorem isOverlappingTree_empty (j : Fin 3) (top : TreeTop) :
    IsOverlappingTree j top (∅ : Finset (ExpandedTriTile a m)) := by
  intro P hP; simp at hP

/-- Any subset of a `j`-overlapping tree is again a `j`-overlapping tree with the same top. -/
theorem isOverlappingTree_subset {j : Fin 3} {top : TreeTop}
    {T₁ T₂ : Finset (ExpandedTriTile a m)}
    (hsub : T₁ ⊆ T₂) (hT : IsOverlappingTree j top T₂) : IsOverlappingTree j top T₁ :=
  fun P hP ↦ hT P (hsub hP)

/-- Strong disjointness of trees is symmetric. -/
theorem isStronglyDisjointTrees_symm {j : Fin 3} {top₁ top₂ : TreeTop}
    {T₁ T₂ : Finset (ExpandedTriTile a m)}
    (h : IsStronglyDisjointTrees j top₁ top₂ T₁ T₂) :
    IsStronglyDisjointTrees j top₂ top₁ T₂ T₁ := by
  rw [isStronglyDisjointTrees_iff] at h ⊢
  rcases h with hfreq | ⟨h1, h2⟩
  · exact Or.inl fun P hP P' hP' ↦ (hfreq P' hP' P hP).symm
  · refine Or.inr ⟨fun P hP P' hP' hnd hlt ↦ ?_, fun P hP P' hP' hnd hlt ↦ ?_⟩
    · exact h2 P' hP' P hP (fun hd ↦ hnd hd.symm) hlt
    · exact h1 P' hP' P hP (fun hd ↦ hnd hd.symm) hlt

/-- Normalized $\ell^2$-average of `coeff` over a finite tree `(top, T)`:
`(|I_top|⁻¹ * ∑ P ∈ T, ‖coeff P‖ₑ^2)^(1/2)`. -/
noncomputable def treeL2Avg (top : TreeTop) (T : Finset (ExpandedTriTile a m))
    (coeff : ExpandedTriTile a m → ℂ) : ℝ≥0∞ :=
  ((ENNReal.ofReal top.spatialLen)⁻¹ * ∑ P ∈ T, ‖coeff P‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

/-- Unfolding identity for `treeL2Avg`. -/
theorem treeL2Avg_def (top : TreeTop) (T : Finset (ExpandedTriTile a m))
    (coeff : ExpandedTriTile a m → ℂ) :
    treeL2Avg top T coeff =
      ((ENNReal.ofReal top.spatialLen)⁻¹ * ∑ P ∈ T, ‖coeff P‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rfl

/-- The `j`-size functional on `Pset`: supremum of `treeL2Avg top T coeff` over all
`j`-lacunary trees `T ⊆ Pset`. -/
noncomputable def tileSize (j : Fin 3) (Pset : Finset (ExpandedTriTile a m))
    (coeff : ExpandedTriTile a m → ℂ) : ℝ≥0∞ :=
  ⨆ (top : TreeTop) (T : Finset (ExpandedTriTile a m)) (_ : T ⊆ Pset)
    (_ : IsLacunaryTree j top T), treeL2Avg top T coeff

/-- Unfolding identity for `tileSize`. -/
theorem tileSize_def (j : Fin 3) (Pset : Finset (ExpandedTriTile a m))
    (coeff : ExpandedTriTile a m → ℂ) :
    tileSize j Pset coeff =
      ⨆ (top : TreeTop) (T : Finset (ExpandedTriTile a m)) (_ : T ⊆ Pset)
        (_ : IsLacunaryTree j top T), treeL2Avg top T coeff := by
  rfl

/-- The `j`-energy functional on `Pset`: supremum over dyadic levels `d` and finite pairwise
strongly `j`-disjoint collections of `j`-lacunary trees inside `Pset` whose average exceeds `2^d`
and every `j`-lacunary subtree `(top', T')` of which has average at most `2^(d+1)`, of
`2^d * (∑ t ∈ ℱ, |I_{t.1}|)^(1/2)`. -/
noncomputable def tileEnergy (j : Fin 3) (Pset : Finset (ExpandedTriTile a m))
    (coeff : ExpandedTriTile a m → ℂ) : ℝ≥0∞ :=
  ⨆ (d : ℤ) (ℱ : Finset (TreeTop × Finset (ExpandedTriTile a m)))
    (_ : ∀ t ∈ ℱ, t.2 ⊆ Pset ∧ IsLacunaryTree j t.1 t.2)
    (_ : (ℱ : Set (TreeTop × Finset (ExpandedTriTile a m))).Pairwise
      fun t₁ t₂ ↦ IsStronglyDisjointTrees j t₁.1 t₂.1 t₁.2 t₂.2)
    (_ : ∀ t ∈ ℱ, ENNReal.ofReal ((2 : ℝ) ^ d) < treeL2Avg t.1 t.2 coeff)
    (_ : ∀ t ∈ ℱ, ∀ top' : TreeTop, ∀ T' ⊆ t.2, IsLacunaryTree j top' T' →
      treeL2Avg top' T' coeff ≤ ENNReal.ofReal ((2 : ℝ) ^ (d + 1))),
    ENNReal.ofReal ((2 : ℝ) ^ d) * (∑ t ∈ ℱ, ENNReal.ofReal t.1.spatialLen) ^ (1 / 2 : ℝ)

/-- Unfolding identity for `tileEnergy`. -/
theorem tileEnergy_def (j : Fin 3) (Pset : Finset (ExpandedTriTile a m))
    (coeff : ExpandedTriTile a m → ℂ) :
    tileEnergy j Pset coeff =
      ⨆ (d : ℤ) (ℱ : Finset (TreeTop × Finset (ExpandedTriTile a m)))
        (_ : ∀ t ∈ ℱ, t.2 ⊆ Pset ∧ IsLacunaryTree j t.1 t.2)
        (_ : (ℱ : Set (TreeTop × Finset (ExpandedTriTile a m))).Pairwise
          fun t₁ t₂ ↦ IsStronglyDisjointTrees j t₁.1 t₂.1 t₁.2 t₂.2)
        (_ : ∀ t ∈ ℱ, ENNReal.ofReal ((2 : ℝ) ^ d) < treeL2Avg t.1 t.2 coeff)
        (_ : ∀ t ∈ ℱ, ∀ top' : TreeTop, ∀ T' ⊆ t.2, IsLacunaryTree j top' T' →
          treeL2Avg top' T' coeff ≤ ENNReal.ofReal ((2 : ℝ) ^ (d + 1))),
        ENNReal.ofReal ((2 : ℝ) ^ d) *
          (∑ t ∈ ℱ, ENNReal.ofReal t.1.spatialLen) ^ (1 / 2 : ℝ) := by
  rfl

/-- The tree $\ell^2$-average of the zero coefficient sequence vanishes. -/
@[simp]
theorem treeL2Avg_zero (top : TreeTop) (T : Finset (ExpandedTriTile a m)) :
    treeL2Avg top T (0 : ExpandedTriTile a m → ℂ) = 0 := by
  rw [treeL2Avg_def]; simp

/-- Monotonicity of `treeL2Avg` under inclusion of tile subsets. -/
theorem treeL2Avg_mono_subset {top : TreeTop} {T₁ T₂ : Finset (ExpandedTriTile a m)}
    (hsub : T₁ ⊆ T₂) (coeff : ExpandedTriTile a m → ℂ) :
    treeL2Avg top T₁ coeff ≤ treeL2Avg top T₂ coeff := by
  rw [treeL2Avg_def, treeL2Avg_def]
  exact ENNReal.rpow_le_rpow (mul_le_mul_right (Finset.sum_le_sum_of_subset hsub) _) (by norm_num)

/-- Positive homogeneity of `treeL2Avg` under scalar multiplication of coefficients. -/
theorem treeL2Avg_smul (top : TreeTop) (T : Finset (ExpandedTriTile a m))
    (c : ℂ) (coeff : ExpandedTriTile a m → ℂ) :
    treeL2Avg top T (c • coeff) = ‖c‖ₑ * treeL2Avg top T coeff := by
  rw [treeL2Avg_def, treeL2Avg_def]
  have hsum :
      ∑ P ∈ T, ‖(c • coeff) P‖ₑ ^ (2 : ℝ) =
        ‖c‖ₑ ^ (2 : ℝ) * ∑ P ∈ T, ‖coeff P‖ₑ ^ (2 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul]
    exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  rw [hsum, mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num

/-- Any `j`-lacunary tree `T ⊆ Pset` has `treeL2Avg` bounded above by `tileSize`. -/
theorem treeL2Avg_le_tileSize {j : Fin 3} {top : TreeTop}
    {T Pset : Finset (ExpandedTriTile a m)}
    (hsub : T ⊆ Pset) (hlac : IsLacunaryTree j top T) (coeff : ExpandedTriTile a m → ℂ) :
    treeL2Avg top T coeff ≤ tileSize j Pset coeff := by
  rw [tileSize_def]
  exact le_iSup_of_le top <| le_iSup_of_le T <| le_iSup_of_le hsub <| le_iSup_of_le hlac le_rfl

/-- The tile size of the zero coefficient sequence vanishes. -/
@[simp]
theorem tileSize_zero (j : Fin 3) (Pset : Finset (ExpandedTriTile a m)) :
    tileSize j Pset (0 : ExpandedTriTile a m → ℂ) = 0 := by
  rw [tileSize_def]
  refine le_antisymm ?_ bot_le
  exact iSup_le fun top ↦ iSup_le fun T ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ by
    rw [treeL2Avg_zero]

/-- Monotonicity of `tileSize` in the tile collection `Pset`. -/
theorem tileSize_mono {j : Fin 3} {P₁ P₂ : Finset (ExpandedTriTile a m)}
    (hsub : P₁ ⊆ P₂) (coeff : ExpandedTriTile a m → ℂ) :
    tileSize j P₁ coeff ≤ tileSize j P₂ coeff := by
  rw [tileSize_def]
  exact iSup_le fun top ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun hlac ↦
    treeL2Avg_le_tileSize (hT.trans hsub) hlac coeff

/-- Positive homogeneity of `tileSize` under scalar multiplication of coefficients. -/
theorem tileSize_smul (j : Fin 3) (Pset : Finset (ExpandedTriTile a m))
    (c : ℂ) (coeff : ExpandedTriTile a m → ℂ) :
    tileSize j Pset (c • coeff) = ‖c‖ₑ * tileSize j Pset coeff := by
  rw [tileSize_def, tileSize_def]
  simp_rw [treeL2Avg_smul, ENNReal.mul_iSup]

/-- The tile energy of the zero coefficient sequence vanishes. -/
@[simp]
theorem tileEnergy_zero (j : Fin 3) (Pset : Finset (ExpandedTriTile a m)) :
    tileEnergy j Pset (0 : ExpandedTriTile a m → ℂ) = 0 := by
  rw [tileEnergy_def]
  refine le_antisymm ?_ bot_le
  refine iSup_le fun d ↦ iSup_le fun ℱ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
    iSup_le fun hlo ↦ iSup_le fun _ ↦ ?_
  have hℱ : ℱ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have hlt := hlo t ht
    rw [treeL2Avg_zero] at hlt
    exact not_lt_zero hlt
  rw [hℱ]; simp

/-- Monotonicity of `tileEnergy` in the tile collection `Pset`. -/
theorem tileEnergy_mono {j : Fin 3} {P₁ P₂ : Finset (ExpandedTriTile a m)}
    (hsub : P₁ ⊆ P₂) (coeff : ExpandedTriTile a m → ℂ) :
    tileEnergy j P₁ coeff ≤ tileEnergy j P₂ coeff := by
  rw [tileEnergy_def, tileEnergy_def]
  refine iSup_le fun d ↦ iSup_le fun ℱ ↦ iSup_le fun hℱ ↦ iSup_le fun hdisj ↦
    iSup_le fun hlo ↦ iSup_le fun hhi ↦ ?_
  exact le_iSup_of_le d <| le_iSup_of_le ℱ <|
    le_iSup_of_le (fun t ht ↦ ⟨(hℱ t ht).1.trans hsub, (hℱ t ht).2⟩) <|
    le_iSup_of_le hdisj <| le_iSup_of_le hlo <| le_iSup_of_le hhi le_rfl

/-! ### Non-Vacuity Witnesses -/

private lemma freqRight_mem_freqDilate_sdiff (P : ExpandedTriTile a m) (j : Fin 3) :
    P.freqRight j ∈ P.freqDilate 3 j \ P.freqInt j := by
  rw [Set.mem_sdiff, ExpandedTriTile.freqDilate_def, mem_dilateInterval_iff,
    ExpandedTriTile.freqInt_def, Set.mem_Ico]
  have hlt : P.freqLeft j < P.freqRight j := P.freqLeft_lt_freqRight j
  exact ⟨⟨by linarith, by linarith⟩, fun ⟨_, hc⟩ ↦ lt_irrefl _ hc⟩

private lemma isLacunaryTree_singleton_unit (a : ℝ) (m : ℕ) (ℓ : ℤ) (j : Fin 3) :
    let P : ExpandedTriTile a m := ⟨0, ℓ, 0⟩
    IsLacunaryTree j ⟨0, 1, by norm_num, fun j' ↦ P.freqRight j'⟩ {P} := by
  intro P Q hQ
  rw [Finset.mem_singleton] at hQ
  subst hQ
  refine ⟨freqRight_mem_freqDilate_sdiff P j, fun x hx ↦ ?_⟩
  rw [ExpandedTriTile.spatialInt_eq_dyadicInt, Set.mem_Ico] at hx
  rw [TreeTop.spatialInt_def, Set.mem_Ico]
  simpa [P] using hx

/-- Non-vacuity: for all `(a, m)` and component `j`, there exists a nonempty `j`-lacunary tree. -/
theorem exists_nonempty_isLacunaryTree (a : ℝ) (m : ℕ) (j : Fin 3) :
    ∃ (top : TreeTop) (T : Finset (ExpandedTriTile a m)),
      T.Nonempty ∧ IsLacunaryTree j top T := by
  let P : ExpandedTriTile a m := ⟨0, 0, 0⟩
  exact ⟨⟨0, 1, by norm_num, fun j' ↦ P.freqRight j'⟩, {P}, Finset.singleton_nonempty P,
    isLacunaryTree_singleton_unit a m 0 j⟩

/-- Non-vacuity: for all `(a, m)` and component `j`, there exists a nonempty
`j`-overlapping tree. -/
theorem exists_nonempty_isOverlappingTree (a : ℝ) (m : ℕ) (j : Fin 3) :
    ∃ (top : TreeTop) (T : Finset (ExpandedTriTile a m)),
      T.Nonempty ∧ IsOverlappingTree j top T := by
  let P : ExpandedTriTile a m := ⟨0, 0, 0⟩
  refine ⟨⟨0, 1, by norm_num, fun j' ↦ P.freqLeft j'⟩, {P}, Finset.singleton_nonempty P, ?_⟩
  intro Q hQ
  rw [Finset.mem_singleton] at hQ
  subst hQ
  refine ⟨⟨le_rfl, P.freqLeft_lt_freqRight j⟩, fun x hx ↦ ?_⟩
  rw [ExpandedTriTile.spatialInt_eq_dyadicInt, Set.mem_Ico] at hx
  rw [TreeTop.spatialInt_def, Set.mem_Ico]
  simpa [P] using hx

/-- Non-vacuity: for all `(a, m)` and component `j`, there exists a pair of nonempty strongly
`j`-disjoint `j`-lacunary trees. -/
theorem exists_stronglyDisjointTrees_nonempty (a : ℝ) (m : ℕ) (j : Fin 3) :
    ∃ (top₁ top₂ : TreeTop) (T₁ T₂ : Finset (ExpandedTriTile a m)),
      T₁.Nonempty ∧ T₂.Nonempty ∧
      IsLacunaryTree j top₁ T₁ ∧ IsLacunaryTree j top₂ T₂ ∧
      IsStronglyDisjointTrees j top₁ top₂ T₁ T₂ := by
  let P₁ : ExpandedTriTile a m := ⟨0, 0, 0⟩
  let P₂ : ExpandedTriTile a m := ⟨0, 10, 0⟩
  refine ⟨⟨0, 1, by norm_num, fun j' ↦ P₁.freqRight j'⟩,
    ⟨0, 1, by norm_num, fun j' ↦ P₂.freqRight j'⟩, {P₁}, {P₂},
    Finset.singleton_nonempty P₁, Finset.singleton_nonempty P₂,
    isLacunaryTree_singleton_unit a m 0 j, isLacunaryTree_singleton_unit a m 10 j, ?_⟩
  rw [isStronglyDisjointTrees_iff]
  refine Or.inl fun Q₁ hQ₁ Q₂ hQ₂ ↦ ?_
  rw [Finset.mem_singleton] at hQ₁ hQ₂
  subst hQ₁; subst hQ₂
  rw [Set.disjoint_left]
  intro ξ hξ₁ hξ₂
  rw [ExpandedTriTile.freqDilate_def, mem_dilateInterval_iff,
    ExpandedTriTile.freqLeft_def, ExpandedTriTile.freqRight_def] at hξ₁ hξ₂
  have hs : 0 < P₁.freqScale := P₁.freqScale_pos
  have hsc : P₂.freqScale = P₁.freqScale := rfl
  rw [hsc] at hξ₂
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ExpandedTriTile.freqShift_zero, ExpandedTriTile.freqShift_one,
    ExpandedTriTile.freqShift_two, P₁, P₂] at hξ₁ hξ₂ <;> push_cast at hξ₁ hξ₂ <;> linarith

/-- Non-vacuity: for all `(a, m)` and component `j`, there exists a finite tile set and
coefficient sequence with strictly positive `tileSize`. -/
theorem tileSize_pos_witness (a : ℝ) (m : ℕ) (j : Fin 3) :
    ∃ (Pset : Finset (ExpandedTriTile a m)) (coeff : ExpandedTriTile a m → ℂ),
      0 < tileSize j Pset coeff := by
  let P : ExpandedTriTile a m := ⟨0, 0, 0⟩
  let top : TreeTop := ⟨0, 1, by norm_num, fun j' ↦ P.freqRight j'⟩
  refine ⟨{P}, fun _ ↦ (1 : ℂ), ?_⟩
  have hle : treeL2Avg top {P} (fun _ ↦ (1 : ℂ)) ≤ tileSize j {P} (fun _ ↦ (1 : ℂ)) :=
    treeL2Avg_le_tileSize Finset.Subset.rfl (isLacunaryTree_singleton_unit a m 0 j) _
  have hone : treeL2Avg top {P} (fun _ ↦ (1 : ℂ)) = 1 := by
    rw [treeL2Avg_def, TreeTop.spatialLen_def]; simp [top]
  rw [hone] at hle
  exact lt_of_lt_of_le zero_lt_one hle

end MeasureTheory

end
