module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sinai Quadratic Homogeneity Strips, Closed Power-Law Strips, and Extended Singularities

This module develops Sinai's countable quadratic homogeneity strip partition of dispersing billiard
angle coordinates, cosine positivity and quadratic upper bounds, telescoping $p$-series tail bounds,
closed power-law strips $\overline{\mathbb{H}}_{\pm k}(q)$ bridged via inclusion and topological
`closure` to Sinai's half-open strips, and iterated extended singularity sets, following Sinai,
Bunimovich–Sinai–Chernov, Chernov–Markarian, and Baladi–Demers–Liverani:

- **Sinai's quadratic homogeneity strips (`\label{sec:sinai-homogeneity-strips}`,
  `\label{def:sinai-homogeneity-strips}`, `\label{thm:homogeneity-strip-expansion-sum}`)**:
  half-open strips `Dynamics.homogeneityStripPos` and `Dynamics.homogeneityStripNeg`, central
  strips `Dynamics.homogeneityStripZero` and `Dynamics.homogeneityStripExtendedZero`, strip height
  `Dynamics.homogeneityStripHeight`, union and pairwise disjointness, cosine positivity and
  $k^{-2}$ upper bounds, and telescoping $p$-series tail bounds
  (`Dynamics.inv_sq_le_inv_sub_one_sub_inv`, `Dynamics.sum_range_inv_sub_telescope`,
  `Dynamics.sum_inv_sq_shift_le_inv_sub_one`, `Dynamics.tsum_inv_sq_shift_le_two_div`).
- **Closed power-law homogeneity strips and extended singularities
  (`\label{sec:billiard-stable-curve}`, `\label{def:closed-homogeneity-strips-and-singularities}`,
  `\label{lem:closed-homogeneity-strips-and-singularities}`)**: closed strips
  `Dynamics.closedHomogeneityStripPos` and `Dynamics.closedHomogeneityStripNeg`, quadratic
  specializations `Dynamics.standardClosedHomogeneityStripPos` and
  `Dynamics.standardClosedHomogeneityStripNeg`, `Dynamics.IsInClosedHomogeneityStrip`, topological
  `closure` bridges (`Dynamics.closure_homogeneityStripPos`,
  `Dynamics.closure_homogeneityStripNeg`), compactness, cosine positivity, disjointness, and
  extended singularity sets (`Dynamics.singularitySetIter`, `Dynamics.extendedSingularitySetBase`,
  `Dynamics.extendedSingularitySetIter`).

## Main declarations

- `Dynamics.homogeneityStripPos`, `Dynamics.homogeneityStripNeg`, `Dynamics.homogeneityStripZero`,
  `Dynamics.homogeneityStripExtendedZero`, `Dynamics.homogeneityStripHeight`: Sinai's half-open and
  central homogeneity strips and angular strip height.
- `Dynamics.homogeneityStripHeight_eq`, `Dynamics.homogeneityStripHeight_pos`,
  `Dynamics.homogeneityStripExtendedZero_eq_union`, `Dynamics.disjoint_homogeneityStripPos`,
  `Dynamics.disjoint_homogeneityStripNeg`, `Dynamics.cos_pos_of_mem_homogeneityStripPos`,
  `Dynamics.cos_le_inv_sq_of_mem_homogeneityStripPos`,
  `Dynamics.cos_pos_of_mem_homogeneityStripNeg`,
  `Dynamics.cos_le_inv_sq_of_mem_homogeneityStripNeg`: strip geometry and cosine bounds.
- `Dynamics.inv_sq_le_inv_sub_one_sub_inv`, `Dynamics.sum_range_inv_sub_telescope`,
  `Dynamics.sum_inv_sq_shift_le_inv_sub_one_sub_inv`, `Dynamics.sum_inv_sq_shift_le_inv_sub_one`,
  `Dynamics.sum_inv_sq_shift_le_two_div`, `Dynamics.summable_inv_sq_shift`,
  `Dynamics.tsum_inv_sq_shift_le_inv_sub_one`, `Dynamics.tsum_inv_sq_shift_le_two_div`: telescoping
  finite and infinite $p$-series tail estimates.
- `Dynamics.closedHomogeneityStripPos`, `Dynamics.closedHomogeneityStripNeg`,
  `Dynamics.standardClosedHomogeneityStripPos`, `Dynamics.standardClosedHomogeneityStripNeg`,
  `Dynamics.IsInClosedHomogeneityStrip`, `Dynamics.closure_homogeneityStripPos`,
  `Dynamics.closure_homogeneityStripNeg`: closed power-law strips, quadratic specializations, and
  topological closure bridges.
- `Dynamics.singularitySetIter`, `Dynamics.extendedSingularitySetBase`,
  `Dynamics.extendedSingularitySetIter`, `Dynamics.singularitySetIter_mono`,
  `Dynamics.extendedSingularitySetIter_mono`, `Dynamics.extendedSingularitySetIter_eq_union`:
  iterated and homogeneity-extended singularity sets.
-/

@[expose] public section

namespace Dynamics

/-! ### Sinai's quadratic homogeneity strips and telescoping $p$-series tail bounds -/

section SinaiHomogeneityStrips

open Finset

/-- Sinai's positive homogeneity strip
$\mathbb{H}_k = (\pi / 2 - k^{-2},\; \pi / 2 - (k + 1)^{-2}]$ in the angle coordinate. -/
noncomputable def homogeneityStripPos (k : ℕ) : Set ℝ :=
  Set.Ioc (Real.pi / 2 - ((k : ℝ) ^ 2)⁻¹) (Real.pi / 2 - (((k : ℝ) + 1) ^ 2)⁻¹)

/-- Sinai's negative homogeneity strip
$\mathbb{H}_{-k} = [-\pi / 2 + (k + 1)^{-2},\; -\pi / 2 + k^{-2})$ in the angle coordinate. -/
noncomputable def homogeneityStripNeg (k : ℕ) : Set ℝ :=
  Set.Ico (-(Real.pi / 2) + (((k : ℝ) + 1) ^ 2)⁻¹) (-(Real.pi / 2) + ((k : ℝ) ^ 2)⁻¹)

/-- The central strip $\mathbb{H}_0(k_0) = [-\pi / 2 + k_0^{-2},\; \pi / 2 - k_0^{-2}]$. -/
noncomputable def homogeneityStripZero (k₀ : ℕ) : Set ℝ :=
  Set.Icc (-(Real.pi / 2) + ((k₀ : ℝ) ^ 2)⁻¹) (Real.pi / 2 - ((k₀ : ℝ) ^ 2)⁻¹)

/-- The extended central strip
$\widehat{\mathbb{H}}_0(k_0) = [-\pi / 2 + (k_0 + 1)^{-2},\; \pi / 2 - (k_0 + 1)^{-2}]$. -/
noncomputable def homogeneityStripExtendedZero (k₀ : ℕ) : Set ℝ :=
  Set.Icc (-(Real.pi / 2) + (((k₀ : ℝ) + 1) ^ 2)⁻¹) (Real.pi / 2 - (((k₀ : ℝ) + 1) ^ 2)⁻¹)

/-- The angular height $h_k = k^{-2} - (k + 1)^{-2}$ of the homogeneity strip
$\mathbb{H}_{\pm k}$. -/
noncomputable def homogeneityStripHeight (k : ℕ) : ℝ :=
  ((k : ℝ) ^ 2)⁻¹ - (((k : ℝ) + 1) ^ 2)⁻¹

/-- Membership characterization for `Dynamics.homogeneityStripPos`. -/
@[simp, grind =]
lemma mem_homogeneityStripPos_iff (k : ℕ) (φ : ℝ) :
    φ ∈ homogeneityStripPos k ↔
      Real.pi / 2 - ((k : ℝ) ^ 2)⁻¹ < φ ∧ φ ≤ Real.pi / 2 - (((k : ℝ) + 1) ^ 2)⁻¹ := Iff.rfl

/-- Membership characterization for `Dynamics.homogeneityStripNeg`. -/
@[simp, grind =]
lemma mem_homogeneityStripNeg_iff (k : ℕ) (φ : ℝ) :
    φ ∈ homogeneityStripNeg k ↔
      -(Real.pi / 2) + (((k : ℝ) + 1) ^ 2)⁻¹ ≤ φ ∧ φ < -(Real.pi / 2) + ((k : ℝ) ^ 2)⁻¹ := Iff.rfl

/-- Membership characterization for `Dynamics.homogeneityStripZero`. -/
@[simp, grind =]
lemma mem_homogeneityStripZero_iff (k₀ : ℕ) (φ : ℝ) :
    φ ∈ homogeneityStripZero k₀ ↔
      -(Real.pi / 2) + ((k₀ : ℝ) ^ 2)⁻¹ ≤ φ ∧ φ ≤ Real.pi / 2 - ((k₀ : ℝ) ^ 2)⁻¹ := Iff.rfl

/-- Membership characterization for `Dynamics.homogeneityStripExtendedZero`. -/
@[simp, grind =]
lemma mem_homogeneityStripExtendedZero_iff (k₀ : ℕ) (φ : ℝ) :
    φ ∈ homogeneityStripExtendedZero k₀ ↔
      -(Real.pi / 2) + (((k₀ : ℝ) + 1) ^ 2)⁻¹ ≤ φ ∧ φ ≤ Real.pi / 2 - (((k₀ : ℝ) + 1) ^ 2)⁻¹ :=
  Iff.rfl

/-- Interval representation of `Dynamics.homogeneityStripPos`. -/
lemma homogeneityStripPos_eq_Ioc (k : ℕ) :
    homogeneityStripPos k =
      Set.Ioc (Real.pi / 2 - ((k : ℝ) ^ 2)⁻¹) (Real.pi / 2 - (((k : ℝ) + 1) ^ 2)⁻¹) := rfl

/-- Interval representation of `Dynamics.homogeneityStripNeg`. -/
lemma homogeneityStripNeg_eq_Ico (k : ℕ) :
    homogeneityStripNeg k =
      Set.Ico (-(Real.pi / 2) + (((k : ℝ) + 1) ^ 2)⁻¹) (-(Real.pi / 2) + ((k : ℝ) ^ 2)⁻¹) := rfl

/-- Interval representation of `Dynamics.homogeneityStripZero`. -/
lemma homogeneityStripZero_eq_Icc (k₀ : ℕ) :
    homogeneityStripZero k₀ =
      Set.Icc (-(Real.pi / 2) + ((k₀ : ℝ) ^ 2)⁻¹) (Real.pi / 2 - ((k₀ : ℝ) ^ 2)⁻¹) := rfl

/-- Interval representation of `Dynamics.homogeneityStripExtendedZero`. -/
lemma homogeneityStripExtendedZero_eq_Icc (k₀ : ℕ) :
    homogeneityStripExtendedZero k₀ =
      Set.Icc (-(Real.pi / 2) + (((k₀ : ℝ) + 1) ^ 2)⁻¹) (Real.pi / 2 - (((k₀ : ℝ) + 1) ^ 2)⁻¹) :=
  rfl

/-- Difference representation of `Dynamics.homogeneityStripHeight`. -/
@[simp, grind =]
lemma homogeneityStripHeight_eq_sub (k : ℕ) :
    homogeneityStripHeight k = ((k : ℝ) ^ 2)⁻¹ - (((k : ℝ) + 1) ^ 2)⁻¹ := rfl

/-- For every $k \ge 1$, the strip height $h_k = k^{-2} - (k + 1)^{-2}$ equals
$\frac{2k + 1}{k^2 (k + 1)^2}$. -/
theorem homogeneityStripHeight_eq {k : ℕ} (hk : 1 ≤ k) :
    homogeneityStripHeight k = (2 * (k : ℝ) + 1) / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  rw [homogeneityStripHeight_eq_sub]
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- For every $k \ge 1$, the homogeneity strip height $h_k$ is strictly positive. -/
theorem homogeneityStripHeight_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < homogeneityStripHeight k := by
  rw [homogeneityStripHeight_eq hk]
  have hk_pos : (0 : ℝ) < k := by positivity
  positivity

private lemma inv_sq_le_one {k : ℕ} (hk : 1 ≤ k) : ((k : ℝ) ^ 2)⁻¹ ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  exact inv_le_one_of_one_le₀ (by nlinarith)

private lemma inv_sq_antitone {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((m : ℝ) ^ 2)⁻¹ ≤ ((k : ℝ) ^ 2)⁻¹ := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkm_cast : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm
  exact inv_anti₀ (sq_pos_of_pos hk_pos) (sq_le_sq' (by linarith) hkm_cast)

private lemma neg_mem_homogeneityStripPos_iff {k : ℕ} {φ : ℝ} :
    -φ ∈ homogeneityStripPos k ↔ φ ∈ homogeneityStripNeg k := by
  simp only [mem_homogeneityStripPos_iff, mem_homogeneityStripNeg_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma nonneg_of_mem_homogeneityStripPos {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ homogeneityStripPos k) : 0 ≤ φ := by
  rw [mem_homogeneityStripPos_iff] at hφ
  linarith [Real.two_le_pi, inv_sq_le_one hk, hφ.1]

/-- For every $k_0 \ge 1$, the extended central strip $\widehat{\mathbb{H}}_0(k_0)$ is the union
$\mathbb{H}_{-k_0} \cup \mathbb{H}_0(k_0) \cup \mathbb{H}_{k_0}$. -/
theorem homogeneityStripExtendedZero_eq_union {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    homogeneityStripExtendedZero k₀ =
      homogeneityStripNeg k₀ ∪ homogeneityStripZero k₀ ∪ homogeneityStripPos k₀ := by
  have h_pos : 0 < homogeneityStripHeight k₀ := homogeneityStripHeight_pos hk₀
  rw [homogeneityStripHeight_eq_sub] at h_pos
  have hk₀_pos : (0 : ℝ) < ((k₀ : ℝ) ^ 2)⁻¹ := by
    have : (0 : ℝ) < k₀ := by positivity
    positivity
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have h_inv_le_one : ((k₀ : ℝ) ^ 2)⁻¹ ≤ 1 := inv_sq_le_one hk₀
  ext φ
  simp only [Set.mem_union, mem_homogeneityStripExtendedZero_iff, mem_homogeneityStripNeg_iff,
    mem_homogeneityStripZero_iff, mem_homogeneityStripPos_iff]
  constructor
  · intro ⟨hlo, hhi⟩
    rcases lt_or_ge φ (-(Real.pi / 2) + ((k₀ : ℝ) ^ 2)⁻¹) with h1 | h1
    · exact Or.inl (Or.inl ⟨hlo, h1⟩)
    · rcases le_or_gt φ (Real.pi / 2 - ((k₀ : ℝ) ^ 2)⁻¹) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h2, hhi⟩
  · rintro ((⟨hlo, hhi⟩ | ⟨hlo, hhi⟩) | ⟨hlo, hhi⟩)
    · exact ⟨hlo, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, hhi⟩

private lemma disjoint_homogeneityStripPos_of_lt {k m : ℕ} (hlt : k < m) :
    Disjoint (homogeneityStripPos k) (homogeneityStripPos m) := by
  rw [Set.disjoint_left]
  intro φ hkφ hmφ
  rw [mem_homogeneityStripPos_iff] at hkφ hmφ
  have h_le : (k + 1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h_step : ((m : ℝ) ^ 2)⁻¹ ≤ (((k : ℝ) + 1) ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hk1_pos) (sq_le_sq' (by linarith) h_le)
  linarith [hkφ.2, hmφ.1]

/-- Positive homogeneity strips $\mathbb{H}_k$ and $\mathbb{H}_m$ are disjoint for $k \ne m$. -/
theorem disjoint_homogeneityStripPos {k m : ℕ} (hkm : k ≠ m) :
    Disjoint (homogeneityStripPos k) (homogeneityStripPos m) :=
  (lt_or_gt_of_ne hkm).elim disjoint_homogeneityStripPos_of_lt
    fun hgt ↦ (disjoint_homogeneityStripPos_of_lt hgt).symm

/-- Negative homogeneity strips $\mathbb{H}_{-k}$ and $\mathbb{H}_{-m}$ are disjoint for
$k \ne m$. -/
theorem disjoint_homogeneityStripNeg {k m : ℕ} (hkm : k ≠ m) :
    Disjoint (homogeneityStripNeg k) (homogeneityStripNeg m) := by
  rw [Set.disjoint_left]
  intro φ hkφ hmφ
  exact Set.disjoint_left.mp (disjoint_homogeneityStripPos hkm)
    (neg_mem_homogeneityStripPos_iff.mpr hkφ) (neg_mem_homogeneityStripPos_iff.mpr hmφ)

/-- Every positive homogeneity strip $\mathbb{H}_k$ ($k \ge 1$) is disjoint from every negative
homogeneity strip $\mathbb{H}_{-m}$ ($m \ge 1$). -/
theorem disjoint_homogeneityStripPos_neg {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Disjoint (homogeneityStripPos k) (homogeneityStripNeg m) := by
  rw [Set.disjoint_left]
  intro φ hkφ hmφ
  rw [mem_homogeneityStripPos_iff] at hkφ
  rw [mem_homogeneityStripNeg_iff] at hmφ
  linarith [Real.two_le_pi, inv_sq_le_one hk, inv_sq_le_one hm, hkφ.1, hmφ.2]

/-- For $1 \le k_0 \le k$, the positive homogeneity strip $\mathbb{H}_k$ is disjoint from the
central strip $\mathbb{H}_0(k_0)$. -/
theorem disjoint_homogeneityStripPos_zero {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (hkk₀ : k₀ ≤ k) :
    Disjoint (homogeneityStripPos k) (homogeneityStripZero k₀) := by
  rw [Set.disjoint_left]
  intro φ hkφ h0φ
  rw [mem_homogeneityStripPos_iff] at hkφ
  rw [mem_homogeneityStripZero_iff] at h0φ
  linarith [inv_sq_antitone hk₀ hkk₀, hkφ.1, h0φ.2]

/-- For $1 \le k_0 \le k$, the negative homogeneity strip $\mathbb{H}_{-k}$ is disjoint from the
central strip $\mathbb{H}_0(k_0)$. -/
theorem disjoint_homogeneityStripNeg_zero {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (hkk₀ : k₀ ≤ k) :
    Disjoint (homogeneityStripNeg k) (homogeneityStripZero k₀) := by
  rw [Set.disjoint_left]
  intro φ hkφ h0φ
  rw [mem_homogeneityStripNeg_iff] at hkφ
  rw [mem_homogeneityStripZero_iff] at h0φ
  linarith [inv_sq_antitone hk₀ hkk₀, hkφ.2, h0φ.1]

/-- For every $k \ge 1$ and $\varphi \in \mathbb{H}_k$,
$((k + 1)^2)^{-1} \le \pi / 2 - |\varphi|$. -/
theorem inv_succ_sq_le_pi_div_two_sub_abs_of_mem_homogeneityStripPos {k : ℕ} (hk : 1 ≤ k)
    {φ : ℝ} (hφ : φ ∈ homogeneityStripPos k) :
    (((k : ℝ) + 1) ^ 2)⁻¹ ≤ Real.pi / 2 - |φ| := by
  rw [abs_of_nonneg (nonneg_of_mem_homogeneityStripPos hk hφ)]
  rw [mem_homogeneityStripPos_iff] at hφ
  linarith [hφ.2]

/-- For every $k \ge 1$ and $\varphi \in \mathbb{H}_k$, $\pi / 2 - |\varphi| \le k^{-2}$. -/
theorem pi_div_two_sub_abs_le_inv_sq_of_mem_homogeneityStripPos {k : ℕ} (hk : 1 ≤ k)
    {φ : ℝ} (hφ : φ ∈ homogeneityStripPos k) :
    Real.pi / 2 - |φ| ≤ ((k : ℝ) ^ 2)⁻¹ := by
  rw [abs_of_nonneg (nonneg_of_mem_homogeneityStripPos hk hφ)]
  rw [mem_homogeneityStripPos_iff] at hφ
  linarith [hφ.1]

/-- For every $k \ge 1$ and $\varphi \in \mathbb{H}_k$, $\cos\varphi > 0$. -/
theorem cos_pos_of_mem_homogeneityStripPos {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ homogeneityStripPos k) : 0 < Real.cos φ := by
  have hφ0 := nonneg_of_mem_homogeneityStripPos hk hφ
  rw [mem_homogeneityStripPos_iff] at hφ
  have hk1_pos : (0 : ℝ) < (((k : ℝ) + 1) ^ 2)⁻¹ := by positivity
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hφ.2]⟩

/-- For every $k \ge 1$ and $\varphi \in \mathbb{H}_k$,
$\cos\varphi \le \pi / 2 - |\varphi|$. -/
theorem cos_le_pi_div_two_sub_abs_of_mem_homogeneityStripPos {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ homogeneityStripPos k) : Real.cos φ ≤ Real.pi / 2 - |φ| := by
  have h_lo := inv_succ_sq_le_pi_div_two_sub_abs_of_mem_homogeneityStripPos hk hφ
  have hk1_pos : (0 : ℝ) < (((k : ℝ) + 1) ^ 2)⁻¹ := by positivity
  have h_cos_eq : Real.cos φ = Real.sin (Real.pi / 2 - |φ|) := by
    rw [abs_of_nonneg (nonneg_of_mem_homogeneityStripPos hk hφ),
      ← Real.cos_pi_div_two_sub, sub_sub_cancel]
  rw [h_cos_eq]
  exact Real.sin_le (hk1_pos.le.trans h_lo)

/-- For every $k \ge 1$ and $\varphi \in \mathbb{H}_k$, $\cos\varphi \le k^{-2}$. -/
theorem cos_le_inv_sq_of_mem_homogeneityStripPos {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ homogeneityStripPos k) : Real.cos φ ≤ ((k : ℝ) ^ 2)⁻¹ :=
  (cos_le_pi_div_two_sub_abs_of_mem_homogeneityStripPos hk hφ).trans
    (pi_div_two_sub_abs_le_inv_sq_of_mem_homogeneityStripPos hk hφ)

/-- For every $k \ge 1$ and $\varphi \in \mathbb{H}_{-k}$,
$((k + 1)^2)^{-1} \le \pi / 2 - |\varphi|$. -/
theorem inv_succ_sq_le_pi_div_two_sub_abs_of_mem_homogeneityStripNeg {k : ℕ} (hk : 1 ≤ k)
    {φ : ℝ} (hφ : φ ∈ homogeneityStripNeg k) :
    (((k : ℝ) + 1) ^ 2)⁻¹ ≤ Real.pi / 2 - |φ| := by
  simpa only [abs_neg] using
    inv_succ_sq_le_pi_div_two_sub_abs_of_mem_homogeneityStripPos hk
      (neg_mem_homogeneityStripPos_iff.mpr hφ)

/-- For every $k \ge 1$ and $\varphi \in \mathbb{H}_{-k}$,
$\pi / 2 - |\varphi| \le k^{-2}$. -/
theorem pi_div_two_sub_abs_le_inv_sq_of_mem_homogeneityStripNeg {k : ℕ} (hk : 1 ≤ k)
    {φ : ℝ} (hφ : φ ∈ homogeneityStripNeg k) :
    Real.pi / 2 - |φ| ≤ ((k : ℝ) ^ 2)⁻¹ := by
  simpa only [abs_neg] using
    pi_div_two_sub_abs_le_inv_sq_of_mem_homogeneityStripPos hk
      (neg_mem_homogeneityStripPos_iff.mpr hφ)

/-- For every $k \ge 1$ and $\varphi \in \mathbb{H}_{-k}$, $\cos\varphi > 0$. -/
theorem cos_pos_of_mem_homogeneityStripNeg {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ homogeneityStripNeg k) : 0 < Real.cos φ := by
  simpa only [Real.cos_neg] using
    cos_pos_of_mem_homogeneityStripPos hk (neg_mem_homogeneityStripPos_iff.mpr hφ)

/-- For every $k \ge 1$ and $\varphi \in \mathbb{H}_{-k}$,
$\cos\varphi \le \pi / 2 - |\varphi|$. -/
theorem cos_le_pi_div_two_sub_abs_of_mem_homogeneityStripNeg {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ homogeneityStripNeg k) : Real.cos φ ≤ Real.pi / 2 - |φ| := by
  simpa only [Real.cos_neg, abs_neg] using
    cos_le_pi_div_two_sub_abs_of_mem_homogeneityStripPos hk
      (neg_mem_homogeneityStripPos_iff.mpr hφ)

/-- For every $k \ge 1$ and $\varphi \in \mathbb{H}_{-k}$, $\cos\varphi \le k^{-2}$. -/
theorem cos_le_inv_sq_of_mem_homogeneityStripNeg {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ homogeneityStripNeg k) : Real.cos φ ≤ ((k : ℝ) ^ 2)⁻¹ :=
  (cos_le_pi_div_two_sub_abs_of_mem_homogeneityStripNeg hk hφ).trans
    (pi_div_two_sub_abs_le_inv_sq_of_mem_homogeneityStripNeg hk hφ)

/-- For any natural number $m \ge 2$, the reciprocal square $m^{-2}$ is bounded above by the
telescoping difference $(m - 1)^{-1} - m^{-1}$. -/
lemma inv_sq_le_inv_sub_one_sub_inv {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) ^ 2)⁻¹ ≤ ((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹ := by
  have hm_cast : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have h_diff : ((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹ = (((m : ℝ) - 1) * (m : ℝ))⁻¹ := by
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
    field_simp
    ring
  rw [h_diff]
  exact inv_anti₀ (mul_pos hm1_pos hm_pos) (by nlinarith)

/-- Telescoping sum identity for shifted reciprocals over $0 \le j < N$. -/
lemma sum_range_inv_sub_telescope (k₀ N : ℕ) :
    ∑ j ∈ range N, (((k₀ + j : ℝ) - 1)⁻¹ - (k₀ + (j + 1 : ℕ) - 1 : ℝ)⁻¹) =
      ((k₀ : ℝ) - 1)⁻¹ - ((k₀ : ℝ) + N - 1)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- Exact finite telescoping $p$-series difference bound: for $k_0 \ge 2$ and $N \in \mathbb{N}$,
$\sum_{j=0}^{N-1} \frac{1}{(k_0 + j)^2} \le \frac{1}{k_0 - 1} - \frac{1}{k_0 + N - 1}.$ -/
theorem sum_inv_sq_shift_le_inv_sub_one_sub_inv {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (N : ℕ) :
    (∑ j ∈ range N, (((k₀ + j : ℕ) : ℝ) ^ 2)⁻¹) ≤
      ((k₀ : ℝ) - 1)⁻¹ - ((k₀ : ℝ) + N - 1)⁻¹ := by
  have h_le : ∀ j ∈ range N,
      (((k₀ + j : ℕ) : ℝ) ^ 2)⁻¹ ≤
        ((k₀ + j : ℝ) - 1)⁻¹ - (k₀ + (j + 1 : ℕ) - 1 : ℝ)⁻¹ := by
    intro j _
    have h_step := inv_sq_le_inv_sub_one_sub_inv (m := k₀ + j) (by omega)
    convert h_step using 2
    · push_cast; rfl
    · push_cast; ring
  have h_sum := sum_le_sum h_le
  rwa [sum_range_inv_sub_telescope] at h_sum

/-- Finite telescoping $p$-series bound: for $k_0 \ge 2$ and any $N \in \mathbb{N}$,
$\sum_{j=0}^{N-1} \frac{1}{(k_0 + j)^2} \le \frac{1}{k_0 - 1}.$ -/
theorem sum_inv_sq_shift_le_inv_sub_one {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (N : ℕ) :
    (∑ j ∈ range N, (((k₀ + j : ℕ) : ℝ) ^ 2)⁻¹) ≤ ((k₀ : ℝ) - 1)⁻¹ := by
  have h_sum := sum_inv_sq_shift_le_inv_sub_one_sub_inv hk₀ N
  have hk₀_cast : (2 : ℝ) ≤ k₀ := Nat.ofNat_le_cast.mpr hk₀
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_tail_nonneg : 0 ≤ ((k₀ : ℝ) + N - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  linarith

/-- For $k_0 \ge 2$ and any $N \in \mathbb{N}$,
$\sum_{j=0}^{N-1} \frac{1}{(k_0 + j)^2} \le \frac{2}{k_0}.$ -/
theorem sum_inv_sq_shift_le_two_div {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (N : ℕ) :
    (∑ j ∈ range N, (((k₀ + j : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 / (k₀ : ℝ) := by
  refine (sum_inv_sq_shift_le_inv_sub_one hk₀ N).trans ?_
  have hk₀_cast : (2 : ℝ) ≤ k₀ := Nat.ofNat_le_cast.mpr hk₀
  have hk₀1_pos : (0 : ℝ) < (k₀ : ℝ) - 1 := by linarith
  have hk₀_pos : (0 : ℝ) < k₀ := by linarith
  rw [inv_eq_one_div, div_le_div_iff₀ hk₀1_pos hk₀_pos]
  linarith

/-- The shifted quadratic reciprocal series $j \mapsto ((k_0 + j : \mathbb{R})^2)^{-1}$ is summable
for every $k_0 \ge 2$. -/
theorem summable_inv_sq_shift {k₀ : ℕ} (hk₀ : 2 ≤ k₀) :
    Summable (fun j : ℕ ↦ (((k₀ + j : ℕ) : ℝ) ^ 2)⁻¹) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_inv_sq_shift_le_inv_sub_one hk₀)

/-- Infinite telescoping $p$-series tail bound: for $k_0 \ge 2$,
$\sum_{j=0}^{\infty} \frac{1}{(k_0 + j)^2} \le \frac{1}{k_0 - 1}.$ -/
theorem tsum_inv_sq_shift_le_inv_sub_one {k₀ : ℕ} (hk₀ : 2 ≤ k₀) :
    (∑' j : ℕ, (((k₀ + j : ℕ) : ℝ) ^ 2)⁻¹) ≤ ((k₀ : ℝ) - 1)⁻¹ :=
  (summable_inv_sq_shift hk₀).tsum_le_of_sum_range_le (sum_inv_sq_shift_le_inv_sub_one hk₀)

/-- Infinite telescoping $p$-series tail bound: for $k_0 \ge 2$,
$\sum_{j=0}^{\infty} \frac{1}{(k_0 + j)^2} \le \frac{2}{k_0}.$ -/
theorem tsum_inv_sq_shift_le_two_div {k₀ : ℕ} (hk₀ : 2 ≤ k₀) :
    (∑' j : ℕ, (((k₀ + j : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 / (k₀ : ℝ) :=
  (summable_inv_sq_shift hk₀).tsum_le_of_sum_range_le (sum_inv_sq_shift_le_two_div hk₀)

end SinaiHomogeneityStrips

/-! ### Closed power-law homogeneity strips and extended singularity sets -/

section ClosedHomogeneityStripsAndSingularities

/-- Closed positive power-law homogeneity strip
$\overline{\mathbb{H}}_k(q) = \{\varphi \in \mathbb{R} :
(k + 1)^{-q} \le \pi / 2 - \varphi \le k^{-q}\}$. -/
noncomputable def closedHomogeneityStripPos (q : ℝ) (k : ℕ) : Set ℝ :=
  {φ : ℝ | ((k : ℝ) + 1) ^ (-q) ≤ Real.pi / 2 - φ ∧ Real.pi / 2 - φ ≤ (k : ℝ) ^ (-q)}

/-- Definitional expansion of `Dynamics.closedHomogeneityStripPos`. -/
lemma closedHomogeneityStripPos_def (q : ℝ) (k : ℕ) :
    closedHomogeneityStripPos q k =
      {φ : ℝ | ((k : ℝ) + 1) ^ (-q) ≤ Real.pi / 2 - φ ∧ Real.pi / 2 - φ ≤ (k : ℝ) ^ (-q)} := rfl

/-- Closed negative power-law homogeneity strip
$\overline{\mathbb{H}}_{-k}(q) = \{\varphi \in \mathbb{R} :
(k + 1)^{-q} \le \varphi + \pi / 2 \le k^{-q}\}$. -/
noncomputable def closedHomogeneityStripNeg (q : ℝ) (k : ℕ) : Set ℝ :=
  {φ : ℝ | ((k : ℝ) + 1) ^ (-q) ≤ φ + Real.pi / 2 ∧ φ + Real.pi / 2 ≤ (k : ℝ) ^ (-q)}

/-- Definitional expansion of `Dynamics.closedHomogeneityStripNeg`. -/
lemma closedHomogeneityStripNeg_def (q : ℝ) (k : ℕ) :
    closedHomogeneityStripNeg q k =
      {φ : ℝ | ((k : ℝ) + 1) ^ (-q) ≤ φ + Real.pi / 2 ∧ φ + Real.pi / 2 ≤ (k : ℝ) ^ (-q)} := rfl

/-- Standard closed quadratic positive strip $\overline{\mathbb{H}}_k(2)$ at $q = 2$. -/
noncomputable def standardClosedHomogeneityStripPos (k : ℕ) : Set ℝ :=
  closedHomogeneityStripPos 2 k

/-- Definitional expansion of `Dynamics.standardClosedHomogeneityStripPos`. -/
lemma standardClosedHomogeneityStripPos_def (k : ℕ) :
    standardClosedHomogeneityStripPos k = closedHomogeneityStripPos 2 k := rfl

/-- Standard closed quadratic negative strip $\overline{\mathbb{H}}_{-k}(2)$ at $q = 2$. -/
noncomputable def standardClosedHomogeneityStripNeg (k : ℕ) : Set ℝ :=
  closedHomogeneityStripNeg 2 k

/-- Definitional expansion of `Dynamics.standardClosedHomogeneityStripNeg`. -/
lemma standardClosedHomogeneityStripNeg_def (k : ℕ) :
    standardClosedHomogeneityStripNeg k = closedHomogeneityStripNeg 2 k := rfl

/-- An angle $\varphi \in \mathbb{R}$ lies in the $k$-th closed power-law homogeneity strip
$\overline{\mathbb{H}}_{\pm k}(q)$ above threshold $k \ge k_0$. -/
def IsInClosedHomogeneityStrip (q : ℝ) (k₀ k : ℕ) (φ : ℝ) : Prop :=
  k₀ ≤ k ∧ (φ ∈ closedHomogeneityStripPos q k ∨ φ ∈ closedHomogeneityStripNeg q k)

/-- Definitional expansion of `Dynamics.IsInClosedHomogeneityStrip`. -/
lemma isInClosedHomogeneityStrip_def (q : ℝ) (k₀ k : ℕ) (φ : ℝ) :
    IsInClosedHomogeneityStrip q k₀ k φ =
      (k₀ ≤ k ∧ (φ ∈ closedHomogeneityStripPos q k ∨ φ ∈ closedHomogeneityStripNeg q k)) := rfl

/-- Membership characterization for `Dynamics.closedHomogeneityStripPos`. -/
@[simp, grind =]
lemma mem_closedHomogeneityStripPos_iff (q : ℝ) (k : ℕ) (φ : ℝ) :
    φ ∈ closedHomogeneityStripPos q k ↔
      ((k : ℝ) + 1) ^ (-q) ≤ Real.pi / 2 - φ ∧ Real.pi / 2 - φ ≤ (k : ℝ) ^ (-q) := Iff.rfl

/-- Membership characterization for `Dynamics.closedHomogeneityStripNeg`. -/
@[simp, grind =]
lemma mem_closedHomogeneityStripNeg_iff (q : ℝ) (k : ℕ) (φ : ℝ) :
    φ ∈ closedHomogeneityStripNeg q k ↔
      ((k : ℝ) + 1) ^ (-q) ≤ φ + Real.pi / 2 ∧ φ + Real.pi / 2 ≤ (k : ℝ) ^ (-q) := Iff.rfl

/-- Characterization of `Dynamics.IsInClosedHomogeneityStrip`. -/
@[simp, grind =]
lemma isInClosedHomogeneityStrip_iff (q : ℝ) (k₀ k : ℕ) (φ : ℝ) :
    IsInClosedHomogeneityStrip q k₀ k φ ↔
      k₀ ≤ k ∧ (φ ∈ closedHomogeneityStripPos q k ∨ φ ∈ closedHomogeneityStripNeg q k) := Iff.rfl

/-- Interval form
$\overline{\mathbb{H}}_k(q) = [\pi / 2 - k^{-q},\, \pi / 2 - (k + 1)^{-q}]$. -/
lemma closedHomogeneityStripPos_eq_Icc (q : ℝ) (k : ℕ) :
    closedHomogeneityStripPos q k =
      Set.Icc (Real.pi / 2 - (k : ℝ) ^ (-q)) (Real.pi / 2 - ((k : ℝ) + 1) ^ (-q)) := by
  ext φ; simp only [mem_closedHomogeneityStripPos_iff, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Interval form
$\overline{\mathbb{H}}_{-k}(q) = [-\pi / 2 + (k + 1)^{-q},\, -\pi / 2 + k^{-q}]$. -/
lemma closedHomogeneityStripNeg_eq_Icc (q : ℝ) (k : ℕ) :
    closedHomogeneityStripNeg q k =
      Set.Icc (-(Real.pi / 2) + ((k : ℝ) + 1) ^ (-q)) (-(Real.pi / 2) + (k : ℝ) ^ (-q)) := by
  ext φ; simp only [mem_closedHomogeneityStripNeg_iff, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma rpow_neg_two_eq_inv_sq (x : ℝ) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_two, inv_pow]

/-- Membership characterization for `Dynamics.standardClosedHomogeneityStripPos`. -/
@[simp, grind =]
lemma mem_standardClosedHomogeneityStripPos_iff (k : ℕ) (φ : ℝ) :
    φ ∈ standardClosedHomogeneityStripPos k ↔
      (((k : ℝ) + 1) ^ 2)⁻¹ ≤ Real.pi / 2 - φ ∧ Real.pi / 2 - φ ≤ ((k : ℝ) ^ 2)⁻¹ := by
  simp [standardClosedHomogeneityStripPos_def]

/-- Membership characterization for `Dynamics.standardClosedHomogeneityStripNeg`. -/
@[simp, grind =]
lemma mem_standardClosedHomogeneityStripNeg_iff (k : ℕ) (φ : ℝ) :
    φ ∈ standardClosedHomogeneityStripNeg k ↔
      (((k : ℝ) + 1) ^ 2)⁻¹ ≤ φ + Real.pi / 2 ∧ φ + Real.pi / 2 ≤ ((k : ℝ) ^ 2)⁻¹ := by
  simp [standardClosedHomogeneityStripNeg_def]

/-- Expresses $\overline{\mathbb{H}}_k(2)$ as
$[\pi / 2 - k^{-2},\, \pi / 2 - (k + 1)^{-2}]$. -/
lemma standardClosedHomogeneityStripPos_eq_Icc (k : ℕ) :
    standardClosedHomogeneityStripPos k =
      Set.Icc (Real.pi / 2 - ((k : ℝ) ^ 2)⁻¹) (Real.pi / 2 - (((k : ℝ) + 1) ^ 2)⁻¹) := by
  rw [standardClosedHomogeneityStripPos_def, closedHomogeneityStripPos_eq_Icc,
    rpow_neg_two_eq_inv_sq, rpow_neg_two_eq_inv_sq]

/-- Expresses $\overline{\mathbb{H}}_{-k}(2)$ as
$[-\pi / 2 + (k + 1)^{-2},\, -\pi / 2 + k^{-2}]$. -/
lemma standardClosedHomogeneityStripNeg_eq_Icc (k : ℕ) :
    standardClosedHomogeneityStripNeg k =
      Set.Icc (-(Real.pi / 2) + (((k : ℝ) + 1) ^ 2)⁻¹)
        (-(Real.pi / 2) + ((k : ℝ) ^ 2)⁻¹) := by
  rw [standardClosedHomogeneityStripNeg_def, closedHomogeneityStripNeg_eq_Icc,
    rpow_neg_two_eq_inv_sq, rpow_neg_two_eq_inv_sq]

/-- Sinai's half-open positive strip `Dynamics.homogeneityStripPos` at index $k$ is contained in
`Dynamics.standardClosedHomogeneityStripPos` at $k$. -/
theorem homogeneityStripPos_subset_standardClosedHomogeneityStripPos (k : ℕ) :
    homogeneityStripPos k ⊆ standardClosedHomogeneityStripPos k := fun _ hφ ↦ by
  rw [mem_homogeneityStripPos_iff] at hφ
  rw [standardClosedHomogeneityStripPos_eq_Icc]
  exact ⟨hφ.1.le, hφ.2⟩

/-- Sinai's half-open negative strip `Dynamics.homogeneityStripNeg` at index $k$ is contained in
`Dynamics.standardClosedHomogeneityStripNeg` at $k$. -/
theorem homogeneityStripNeg_subset_standardClosedHomogeneityStripNeg (k : ℕ) :
    homogeneityStripNeg k ⊆ standardClosedHomogeneityStripNeg k := fun _ hφ ↦ by
  rw [mem_homogeneityStripNeg_iff] at hφ
  rw [standardClosedHomogeneityStripNeg_eq_Icc]
  exact ⟨hφ.1, hφ.2.le⟩

private lemma inv_succ_sq_lt_inv_sq {k : ℕ} (hk : 1 ≤ k) :
    (((k : ℝ) + 1) ^ 2)⁻¹ < ((k : ℝ) ^ 2)⁻¹ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact inv_strictAnti₀ (sq_pos_of_pos hk_pos) (sq_lt_sq' (by linarith) (lt_add_one (k : ℝ)))

/-- For $k \ge 1$, the topological closure of Sinai's half-open positive strip
`Dynamics.homogeneityStripPos` at $k$ equals `Dynamics.standardClosedHomogeneityStripPos` at $k$. -/
theorem closure_homogeneityStripPos {k : ℕ} (hk : 1 ≤ k) :
    closure (homogeneityStripPos k) = standardClosedHomogeneityStripPos k := by
  have hlt := inv_succ_sq_lt_inv_sq hk
  rw [homogeneityStripPos_eq_Ioc, standardClosedHomogeneityStripPos_eq_Icc,
    closure_Ioc (by linarith)]

/-- For $k \ge 1$, the topological closure of Sinai's half-open negative strip
`Dynamics.homogeneityStripNeg` at $k$ equals `Dynamics.standardClosedHomogeneityStripNeg` at $k$. -/
theorem closure_homogeneityStripNeg {k : ℕ} (hk : 1 ≤ k) :
    closure (homogeneityStripNeg k) = standardClosedHomogeneityStripNeg k := by
  have hlt := inv_succ_sq_lt_inv_sq hk
  rw [homogeneityStripNeg_eq_Ico, standardClosedHomogeneityStripNeg_eq_Icc,
    closure_Ico (by linarith)]

/-- Every closed positive homogeneity strip $\overline{\mathbb{H}}_k(q)$ is compact. -/
theorem isCompact_closedHomogeneityStripPos (q : ℝ) (k : ℕ) :
    IsCompact (closedHomogeneityStripPos q k) :=
  closedHomogeneityStripPos_eq_Icc q k ▸ isCompact_Icc

/-- Every closed negative homogeneity strip $\overline{\mathbb{H}}_{-k}(q)$ is compact. -/
theorem isCompact_closedHomogeneityStripNeg (q : ℝ) (k : ℕ) :
    IsCompact (closedHomogeneityStripNeg q k) :=
  closedHomogeneityStripNeg_eq_Icc q k ▸ isCompact_Icc

/-- For $q > 0$ and $k \ge 1$, $\overline{\mathbb{H}}_k(q)$ is nonempty. -/
theorem closedHomogeneityStripPos_nonempty {q : ℝ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    (closedHomogeneityStripPos q k).Nonempty := by
  refine ⟨Real.pi / 2 - (k : ℝ) ^ (-q), ?_⟩
  have hle := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hk)
    (le_add_of_nonneg_right zero_le_one) (neg_nonpos.mpr hq.le)
  rw [mem_closedHomogeneityStripPos_iff]
  exact ⟨by linarith, by linarith⟩

/-- For $q > 0$ and $k \ge 1$, $\overline{\mathbb{H}}_{-k}(q)$ is nonempty. -/
theorem closedHomogeneityStripNeg_nonempty {q : ℝ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    (closedHomogeneityStripNeg q k).Nonempty := by
  refine ⟨-(Real.pi / 2) + (k : ℝ) ^ (-q), ?_⟩
  have hle := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hk)
    (le_add_of_nonneg_right zero_le_one) (neg_nonpos.mpr hq.le)
  rw [mem_closedHomogeneityStripNeg_iff]
  exact ⟨by linarith, by linarith⟩

/-- Every $\varphi \in \overline{\mathbb{H}}_k(q)$ ($q > 0$, $k \ge 1$) satisfies
$|\varphi| < \pi / 2$. -/
theorem abs_lt_pi_div_two_of_mem_closedHomogeneityStripPos {q : ℝ} (hq : 0 < q) {k : ℕ}
    (hk : 1 ≤ k) {φ : ℝ} (hφ : φ ∈ closedHomogeneityStripPos q k) :
    |φ| < Real.pi / 2 := by
  rw [mem_closedHomogeneityStripPos_iff] at hφ
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hpos : 0 < ((k : ℝ) + 1) ^ (-q) := Real.rpow_pos_of_pos (by linarith) (-q)
  have hle1 : (k : ℝ) ^ (-q) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hk1 hq.le)
  exact abs_lt.mpr ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩

/-- Every $\varphi \in \overline{\mathbb{H}}_k(q)$ ($q > 0$, $k \ge 1$) satisfies
$\cos \varphi > 0$. -/
theorem cos_pos_of_mem_closedHomogeneityStripPos {q : ℝ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k)
    {φ : ℝ} (hφ : φ ∈ closedHomogeneityStripPos q k) :
    0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp (abs_lt_pi_div_two_of_mem_closedHomogeneityStripPos hq hk hφ))

/-- Every $\varphi \in \overline{\mathbb{H}}_{-k}(q)$ ($q > 0$, $k \ge 1$) satisfies
$|\varphi| < \pi / 2$. -/
theorem abs_lt_pi_div_two_of_mem_closedHomogeneityStripNeg {q : ℝ} (hq : 0 < q) {k : ℕ}
    (hk : 1 ≤ k) {φ : ℝ} (hφ : φ ∈ closedHomogeneityStripNeg q k) :
    |φ| < Real.pi / 2 := by
  rw [mem_closedHomogeneityStripNeg_iff] at hφ
  simpa only [abs_neg] using abs_lt_pi_div_two_of_mem_closedHomogeneityStripPos hq hk
    (φ := -φ) ((mem_closedHomogeneityStripPos_iff q k (-φ)).mpr ⟨by linarith, by linarith⟩)

/-- Every $\varphi \in \overline{\mathbb{H}}_{-k}(q)$ ($q > 0$, $k \ge 1$) satisfies
$\cos \varphi > 0$. -/
theorem cos_pos_of_mem_closedHomogeneityStripNeg {q : ℝ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k)
    {φ : ℝ} (hφ : φ ∈ closedHomogeneityStripNeg q k) :
    0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp (abs_lt_pi_div_two_of_mem_closedHomogeneityStripNeg hq hk hφ))

/-- Adjacent closed positive strips ($q > 0$, $k \ge 1$) intersect in the singleton
$\{\pi / 2 - (k + 1)^{-q}\}$. -/
theorem closedHomogeneityStripPos_inter_succ {q : ℝ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    closedHomogeneityStripPos q k ∩ closedHomogeneityStripPos q (k + 1) =
      {Real.pi / 2 - ((k : ℝ) + 1) ^ (-q)} := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hle1 := Real.rpow_le_rpow_of_nonpos hk_pos
    (le_add_of_nonneg_right zero_le_one) (neg_nonpos.mpr hq.le)
  have hle2 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    (le_add_of_nonneg_right zero_le_one) (neg_nonpos.mpr hq.le)
  ext φ
  simp only [Set.mem_inter_iff, mem_closedHomogeneityStripPos_iff, Nat.cast_add, Nat.cast_one,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ by linarith,
    fun h ↦ h ▸ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Adjacent closed negative strips ($q > 0$, $k \ge 1$) intersect in the singleton
$\{-\pi / 2 + (k + 1)^{-q}\}$. -/
theorem closedHomogeneityStripNeg_inter_succ {q : ℝ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    closedHomogeneityStripNeg q k ∩ closedHomogeneityStripNeg q (k + 1) =
      {-(Real.pi / 2) + ((k : ℝ) + 1) ^ (-q)} := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hle1 := Real.rpow_le_rpow_of_nonpos hk_pos
    (le_add_of_nonneg_right zero_le_one) (neg_nonpos.mpr hq.le)
  have hle2 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    (le_add_of_nonneg_right zero_le_one) (neg_nonpos.mpr hq.le)
  ext φ
  simp only [Set.mem_inter_iff, mem_closedHomogeneityStripNeg_iff, Nat.cast_add, Nat.cast_one,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ by linarith,
    fun h ↦ h ▸ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Non-adjacent closed positive strips ($q > 0$, $k_1 + 1 < k_2$) are disjoint. -/
theorem disjoint_closedHomogeneityStripPos_of_lt {q : ℝ} (hq : 0 < q) {k₁ k₂ : ℕ}
    (hk : k₁ + 1 < k₂) :
    Disjoint (closedHomogeneityStripPos q k₁) (closedHomogeneityStripPos q k₂) := by
  rw [Set.disjoint_left]
  intro φ h1 h2
  rw [mem_closedHomogeneityStripPos_iff] at h1 h2
  have hk1_pos : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
  have hk_lt : (k₁ : ℝ) + 1 < (k₂ : ℝ) := by exact_mod_cast hk
  have hlt : (k₂ : ℝ) ^ (-q) < ((k₁ : ℝ) + 1) ^ (-q) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hk1_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hk1_pos q)
      (Real.rpow_lt_rpow hk1_pos.le hk_lt hq)
  linarith

/-- Non-adjacent closed negative strips ($q > 0$, $k_1 + 1 < k_2$) are disjoint. -/
theorem disjoint_closedHomogeneityStripNeg_of_lt {q : ℝ} (hq : 0 < q) {k₁ k₂ : ℕ}
    (hk : k₁ + 1 < k₂) :
    Disjoint (closedHomogeneityStripNeg q k₁) (closedHomogeneityStripNeg q k₂) := by
  rw [Set.disjoint_left]
  intro φ h1 h2
  rw [mem_closedHomogeneityStripNeg_iff] at h1 h2
  exact Set.disjoint_left.mp (disjoint_closedHomogeneityStripPos_of_lt hq hk)
    ((mem_closedHomogeneityStripPos_iff q k₁ (-φ)).mpr ⟨by linarith, by linarith⟩)
    ((mem_closedHomogeneityStripPos_iff q k₂ (-φ)).mpr ⟨by linarith, by linarith⟩)

/-- Every closed positive strip ($q > 0$, $k_1 \ge 1$) is disjoint from every closed negative
strip ($k_2 \ge 1$). -/
theorem disjoint_closedHomogeneityStripPos_neg {q : ℝ} (hq : 0 < q) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    Disjoint (closedHomogeneityStripPos q k₁) (closedHomogeneityStripNeg q k₂) := by
  rw [Set.disjoint_left]
  intro φ h1 h2
  rw [mem_closedHomogeneityStripPos_iff] at h1
  rw [mem_closedHomogeneityStripNeg_iff] at h2
  have hle1 : (k₁ : ℝ) ^ (-q) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (Nat.one_le_cast.mpr hk₁) hq.le)
  have hle2 : (k₂ : ℝ) ^ (-q) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (Nat.one_le_cast.mpr hk₂) hq.le)
  linarith [Real.pi_gt_three]

/-- Positive witness for `Dynamics.IsInClosedHomogeneityStrip` on `ℝ`. -/
theorem exists_isInClosedHomogeneityStrip :
    ∃ φ : ℝ, IsInClosedHomogeneityStrip 2 1 1 φ := by
  obtain ⟨φ, hφ⟩ := closedHomogeneityStripPos_nonempty (by norm_num : (0 : ℝ) < 2) (le_refl 1)
  exact ⟨φ, le_refl 1, Or.inl hφ⟩

/-- Negative witness for `Dynamics.IsInClosedHomogeneityStrip` on `ℝ`. -/
theorem exists_not_isInClosedHomogeneityStrip :
    ∃ φ : ℝ, ¬ IsInClosedHomogeneityStrip 2 1 1 φ := by
  refine ⟨Real.pi / 2, ?_⟩
  rintro ⟨_, ⟨hle, _⟩ | ⟨_, hle⟩⟩
  · have hpos : (0 : ℝ) < ((1 : ℕ) + 1 : ℝ) ^ (-2 : ℝ) := by positivity
    linarith
  · have h1 : ((1 : ℕ) : ℝ) ^ (-2 : ℝ) = 1 := by norm_num
    linarith [Real.two_le_pi]

/-- Iterated singularity set $\mathcal{S}^{(n)} = \bigcup_{i=0}^n T^{-i}(\mathcal{S}_0)$. -/
def singularitySetIter {X : Type*} (T : X → X) (S₀ : Set X) (n : ℕ) : Set X :=
  ⋃ i ∈ Finset.range (n + 1), (T^[i]) ⁻¹' S₀

/-- Definitional expansion of `Dynamics.singularitySetIter`. -/
lemma singularitySetIter_def {X : Type*} (T : X → X) (S₀ : Set X) (n : ℕ) :
    singularitySetIter T S₀ n = ⋃ i ∈ Finset.range (n + 1), (T^[i]) ⁻¹' S₀ := rfl

/-- Base extended singularity locus $\mathcal{S}_0^{\mathbb{H}} = \mathcal{S}_0 \cup
\partial\mathbb{H}$. -/
def extendedSingularitySetBase {X : Type*} (S₀ HBound : Set X) : Set X :=
  S₀ ∪ HBound

/-- Definitional expansion of `Dynamics.extendedSingularitySetBase`. -/
lemma extendedSingularitySetBase_def {X : Type*} (S₀ HBound : Set X) :
    extendedSingularitySetBase S₀ HBound = S₀ ∪ HBound := rfl

/-- Extended singularity set $\mathcal{S}_{\mathbb{H}}^{(n)}$ at horizon $n$. -/
def extendedSingularitySetIter {X : Type*} (T : X → X) (S₀ HBound : Set X) (n : ℕ) : Set X :=
  singularitySetIter T (extendedSingularitySetBase S₀ HBound) n

/-- Definitional expansion of `Dynamics.extendedSingularitySetIter`. -/
lemma extendedSingularitySetIter_def {X : Type*} (T : X → X) (S₀ HBound : Set X) (n : ℕ) :
    extendedSingularitySetIter T S₀ HBound n =
      singularitySetIter T (extendedSingularitySetBase S₀ HBound) n := rfl

/-- Membership characterization for `Dynamics.singularitySetIter`. -/
@[simp, grind =]
lemma mem_singularitySetIter_iff {X : Type*} (T : X → X) (S₀ : Set X) (n : ℕ) (x : X) :
    x ∈ singularitySetIter T S₀ n ↔ ∃ i ≤ n, (T^[i]) x ∈ S₀ := by
  simp [singularitySetIter]

/-- Membership characterization for `Dynamics.extendedSingularitySetBase`. -/
@[simp, grind =]
lemma mem_extendedSingularitySetBase_iff {X : Type*} (S₀ HBound : Set X) (x : X) :
    x ∈ extendedSingularitySetBase S₀ HBound ↔ x ∈ S₀ ∨ x ∈ HBound := Iff.rfl

/-- Membership characterization for `Dynamics.extendedSingularitySetIter`. -/
@[simp, grind =]
lemma mem_extendedSingularitySetIter_iff {X : Type*} (T : X → X) (S₀ HBound : Set X) (n : ℕ)
    (x : X) :
    x ∈ extendedSingularitySetIter T S₀ HBound n ↔
      ∃ i ≤ n, (T^[i]) x ∈ S₀ ∨ (T^[i]) x ∈ HBound := by
  simp [extendedSingularitySetIter]

/-- At horizon $n = 0$, the iterated singularity set $\mathcal{S}^{(0)}$ equals $\mathcal{S}_0$. -/
@[simp]
lemma singularitySetIter_zero {X : Type*} (T : X → X) (S₀ : Set X) :
    singularitySetIter T S₀ 0 = S₀ := by ext x; simp

/-- Base inclusion $\mathcal{S}_0 \subseteq \mathcal{S}^{(0)}$. -/
lemma subset_singularitySetIter_zero {X : Type*} (T : X → X) (S₀ : Set X) :
    S₀ ⊆ singularitySetIter T S₀ 0 := fun _ hx ↦ by simp [hx]

/-- Monotonicity $\mathcal{S}^{(m)} \subseteq \mathcal{S}^{(n)}$ for $m \le n$. -/
theorem singularitySetIter_mono {X : Type*} (T : X → X) (S₀ : Set X) {m n : ℕ} (hmn : m ≤ n) :
    singularitySetIter T S₀ m ⊆ singularitySetIter T S₀ n := fun _ hx ↦ by
  simp only [mem_singularitySetIter_iff] at hx ⊢
  exact hx.imp fun _ ⟨hi, hxi⟩ ↦ ⟨hi.trans hmn, hxi⟩

/-- Inclusion $\mathcal{S}^{(n)} \subseteq \mathcal{S}_{\mathbb{H}}^{(n)}$ at horizon $n$. -/
theorem singularitySetIter_subset_extendedSingularitySetIter {X : Type*} (T : X → X)
    (S₀ HBound : Set X) (n : ℕ) :
    singularitySetIter T S₀ n ⊆ extendedSingularitySetIter T S₀ HBound n := fun _ hx ↦ by
  simp only [mem_singularitySetIter_iff, mem_extendedSingularitySetIter_iff] at hx ⊢
  exact hx.imp fun _ ⟨hi, hxi⟩ ↦ ⟨hi, Or.inl hxi⟩

/-- Monotonicity of $\mathcal{S}_{\mathbb{H}}^{(n)}$ in the horizon $m \le n$. -/
theorem extendedSingularitySetIter_mono {X : Type*} (T : X → X) (S₀ HBound : Set X) {m n : ℕ}
    (hmn : m ≤ n) :
    extendedSingularitySetIter T S₀ HBound m ⊆ extendedSingularitySetIter T S₀ HBound n :=
  singularitySetIter_mono T (extendedSingularitySetBase S₀ HBound) hmn

/-- Decomposes $\mathcal{S}_{\mathbb{H}}^{(n)}$ into $\mathcal{S}^{(n)}$ and strip-boundary
preimages. -/
theorem extendedSingularitySetIter_eq_union {X : Type*} (T : X → X) (S₀ HBound : Set X) (n : ℕ) :
    extendedSingularitySetIter T S₀ HBound n =
      singularitySetIter T S₀ n ∪ singularitySetIter T HBound n := by
  ext x; simp [and_or_left, exists_or]

end ClosedHomogeneityStripsAndSingularities

end Dynamics
