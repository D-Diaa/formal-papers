/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Characteristic Wedges, Backward Cones, and Characteristic Pentagons

This module formalizes the planar characteristic geometry for fourth-order strictly hyperbolic
operators with ordered characteristic inverse slopes $\mu_0 < \mu_1 < \mu_2 < \mu_3$:

1. **Characteristic wedges and backward cones**: `HyperbolicTrace.characteristicWedge`,
   `HyperbolicTrace.characteristicWedgeApex`, `HyperbolicTrace.closedBackwardCone`,
   `HyperbolicTrace.isCompact_closedBackwardCone`,
   `HyperbolicTrace.closedBackwardCone_subset_characteristicWedge`, and
   `HyperbolicTrace.characteristic_footprints_mem_Icc`.
2. **Characteristic pentagons**: `HyperbolicTrace.characteristicPentagonVertexLeft`,
   `HyperbolicTrace.characteristicPentagonVertexRight`,
   `HyperbolicTrace.characteristicPentagonVertices_spec`,
   `HyperbolicTrace.characteristicPentagonVertices_pairwise_distinct`,
   `HyperbolicTrace.characteristicPentagon`, `HyperbolicTrace.characteristicPentagon_area`,
   `HyperbolicTrace.characteristicPentagon_subset_characteristicWedge`, and
   `HyperbolicTrace.closedBackwardCone_subset_pentagon_bounds`.
-/

@[expose] public section

noncomputable section

namespace HyperbolicTrace

open MeasureTheory Set
open scoped Interval

/-- Open characteristic wedge $\Lambda_{\mu_0, \mu_3}(a, b)$ above $[a, b] \times \{0\}$ bounded by
the extreme characteristic rays $x_1 + \mu_0 x_2 = a$ and $x_1 + \mu_3 x_2 = b$. -/
def characteristicWedge (μ₀ μ₃ a b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ a - μ₀ * p.2 ≤ p.1 ∧ p.1 ≤ b - μ₃ * p.2}

/-- Definitional unfolding of `HyperbolicTrace.characteristicWedge`. -/
theorem characteristicWedge_def (μ₀ μ₃ a b : ℝ) :
    characteristicWedge μ₀ μ₃ a b =
      {p : ℝ × ℝ | 0 < p.2 ∧ a - μ₀ * p.2 ≤ p.1 ∧ p.1 ≤ b - μ₃ * p.2} :=
  rfl

/-- Membership characterization for `HyperbolicTrace.characteristicWedge`. -/
@[simp]
theorem mem_characteristicWedge_iff (μ₀ μ₃ a b : ℝ) (p : ℝ × ℝ) :
    p ∈ characteristicWedge μ₀ μ₃ a b ↔
      0 < p.2 ∧ a - μ₀ * p.2 ≤ p.1 ∧ p.1 ≤ b - μ₃ * p.2 :=
  Iff.rfl

/-- Apex $\bigl(\frac{\mu_3 a - \mu_0 b}{\mu_3 - \mu_0}, \frac{b - a}{\mu_3 - \mu_0}\bigr)$
where the extreme characteristic rays $x_1 + \mu_0 x_2 = a$ and $x_1 + \mu_3 x_2 = b$ meet. -/
def characteristicWedgeApex (μ₀ μ₃ a b : ℝ) : ℝ × ℝ :=
  ((μ₃ * a - μ₀ * b) / (μ₃ - μ₀), (b - a) / (μ₃ - μ₀))

/-- Both extreme characteristic rays pass through `HyperbolicTrace.characteristicWedgeApex`. -/
theorem characteristicWedgeApex_eq {μ₀ μ₃ a b : ℝ} (hμ : μ₀ ≠ μ₃) :
    let apex := characteristicWedgeApex μ₀ μ₃ a b
    apex.1 + μ₀ * apex.2 = a ∧ apex.1 + μ₃ * apex.2 = b := by
  have hne : μ₃ - μ₀ ≠ 0 := sub_ne_zero.mpr hμ.symm
  dsimp [characteristicWedgeApex]
  constructor <;> · field_simp; ring

/-- Closed backward characteristic cone $C^-(x_0, t_0)$ with apex $(x_0, t_0)$ bounded by
$x_2 = 0$, $x_2 = t_0$, $x_1 + \mu_0 x_2 = x_0 + \mu_0 t_0$, and
$x_1 + \mu_3 x_2 = x_0 + \mu_3 t_0$. -/
def closedBackwardCone (μ₀ μ₃ x₀ t₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ t₀ ∧
    x₀ + μ₀ * (t₀ - p.2) ≤ p.1 ∧ p.1 ≤ x₀ + μ₃ * (t₀ - p.2)}

/-- Definitional unfolding of `HyperbolicTrace.closedBackwardCone`. -/
theorem closedBackwardCone_def (μ₀ μ₃ x₀ t₀ : ℝ) :
    closedBackwardCone μ₀ μ₃ x₀ t₀ =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ t₀ ∧
        x₀ + μ₀ * (t₀ - p.2) ≤ p.1 ∧ p.1 ≤ x₀ + μ₃ * (t₀ - p.2)} :=
  rfl

/-- Membership characterization for `HyperbolicTrace.closedBackwardCone`. -/
@[simp]
theorem mem_closedBackwardCone_iff (μ₀ μ₃ x₀ t₀ : ℝ) (p : ℝ × ℝ) :
    p ∈ closedBackwardCone μ₀ μ₃ x₀ t₀ ↔
      0 ≤ p.2 ∧ p.2 ≤ t₀ ∧ x₀ + μ₀ * (t₀ - p.2) ≤ p.1 ∧ p.1 ≤ x₀ + μ₃ * (t₀ - p.2) :=
  Iff.rfl

/-- Every `HyperbolicTrace.closedBackwardCone` is compact in $\mathbb{R}^2$. -/
theorem isCompact_closedBackwardCone (μ₀ μ₃ x₀ t₀ : ℝ) :
    IsCompact (closedBackwardCone μ₀ μ₃ x₀ t₀) := by
  have hc0 : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ) := continuous_const
  have hct : Continuous fun _ : ℝ × ℝ ↦ t₀ := continuous_const
  have hcL : Continuous fun p : ℝ × ℝ ↦ x₀ + μ₀ * (t₀ - p.2) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_snd))
  have hcR : Continuous fun p : ℝ × ℝ ↦ x₀ + μ₃ * (t₀ - p.2) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_snd))
  have hclosed : IsClosed (closedBackwardCone μ₀ μ₃ x₀ t₀) :=
    (isClosed_le hc0 continuous_snd).inter
      ((isClosed_le continuous_snd hct).inter
        ((isClosed_le hcL continuous_fst).inter (isClosed_le continuous_fst hcR)))
  have hsub : closedBackwardCone μ₀ μ₃ x₀ t₀ ⊆
      Icc (x₀ - |μ₀| * |t₀| - 1) (x₀ + |μ₃| * |t₀| + 1) ×ˢ Icc 0 t₀ := by
    rintro p ⟨h0, ht, hleft, hright⟩
    have hdt : |t₀ - p.2| ≤ |t₀| := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht), abs_of_nonneg (h0.trans ht)]
      linarith
    have h1 : x₀ - |μ₀| * |t₀| - 1 ≤ p.1 := by
      have hm : -(|μ₀| * |t₀|) ≤ μ₀ * (t₀ - p.2) := by
        calc -(|μ₀| * |t₀|)
            ≤ -(|μ₀| * |t₀ - p.2|) := neg_le_neg (mul_le_mul_of_nonneg_left hdt (abs_nonneg _))
          _ = -|μ₀ * (t₀ - p.2)| := by rw [abs_mul]
          _ ≤ μ₀ * (t₀ - p.2) := neg_abs_le _
      linarith
    have h2 : p.1 ≤ x₀ + |μ₃| * |t₀| + 1 := by
      have hm : μ₃ * (t₀ - p.2) ≤ |μ₃| * |t₀| := by
        calc μ₃ * (t₀ - p.2)
            ≤ |μ₃ * (t₀ - p.2)| := le_abs_self _
          _ = |μ₃| * |t₀ - p.2| := abs_mul _ _
          _ ≤ |μ₃| * |t₀| := mul_le_mul_of_nonneg_left hdt (abs_nonneg _)
      linarith
    exact ⟨⟨h1, h2⟩, ⟨h0, ht⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-- If $(x_0, t_0) \in \Lambda_{\mu_0, \mu_3}(a, b)$, then the closed backward cone
$C^-(x_0, t_0)$ lies inside $\overline{\Lambda}_{\mu_0, \mu_3}(a, b)$ and every point of
$C^-(x_0, t_0)$ with $x_2 > 0$ lies in $\Lambda_{\mu_0, \mu_3}(a, b)$. -/
theorem closedBackwardCone_subset_characteristicWedge {μ₀ μ₃ a b x₀ t₀ : ℝ}
    (hp : (x₀, t₀) ∈ characteristicWedge μ₀ μ₃ a b) :
    ∀ q ∈ closedBackwardCone μ₀ μ₃ x₀ t₀,
      a - μ₀ * q.2 ≤ q.1 ∧ q.1 ≤ b - μ₃ * q.2 ∧
      (0 < q.2 → q ∈ characteristicWedge μ₀ μ₃ a b) := by
  rcases hp with ⟨_, hxL, hxR⟩
  rintro q ⟨_, hqt, hqL, hqR⟩
  have h1 : a - μ₀ * q.2 ≤ q.1 := by nlinarith
  have h2 : q.1 ≤ b - μ₃ * q.2 := by nlinarith
  exact ⟨h1, h2, fun hq2 ↦ ⟨hq2, h1, h2⟩⟩

/-- Open backward characteristic cone $C^-_{\mathrm{open}}(x_0, t_0)$ with apex $(x_0, t_0)$:
$0 < x_2 < t_0$ and $x_0 + \mu_0(t_0 - x_2) < x_1 < x_0 + \mu_3(t_0 - x_2)$. -/
def openBackwardCone (μ₀ μ₃ x₀ t₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < t₀ ∧
    x₀ + μ₀ * (t₀ - p.2) < p.1 ∧ p.1 < x₀ + μ₃ * (t₀ - p.2)}

/-- Definitional unfolding of `HyperbolicTrace.openBackwardCone`. -/
theorem openBackwardCone_def (μ₀ μ₃ x₀ t₀ : ℝ) :
    openBackwardCone μ₀ μ₃ x₀ t₀ =
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < t₀ ∧
        x₀ + μ₀ * (t₀ - p.2) < p.1 ∧ p.1 < x₀ + μ₃ * (t₀ - p.2)} :=
  rfl

/-- Membership characterization for `HyperbolicTrace.openBackwardCone`. -/
@[simp]
theorem mem_openBackwardCone_iff (μ₀ μ₃ x₀ t₀ : ℝ) (p : ℝ × ℝ) :
    p ∈ openBackwardCone μ₀ μ₃ x₀ t₀ ↔
      0 < p.2 ∧ p.2 < t₀ ∧ x₀ + μ₀ * (t₀ - p.2) < p.1 ∧ p.1 < x₀ + μ₃ * (t₀ - p.2) :=
  Iff.rfl

/-- Every `HyperbolicTrace.openBackwardCone` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_openBackwardCone (μ₀ μ₃ x₀ t₀ : ℝ) :
    IsOpen (openBackwardCone μ₀ μ₃ x₀ t₀) := by
  have h1 : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.2} := isOpen_lt continuous_const continuous_snd
  have h2 : IsOpen {p : ℝ × ℝ | p.2 < t₀} := isOpen_lt continuous_snd continuous_const
  have h3 : IsOpen {p : ℝ × ℝ | x₀ + μ₀ * (t₀ - p.2) < p.1} :=
    isOpen_lt
      (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_snd)))
      continuous_fst
  have h4 : IsOpen {p : ℝ × ℝ | p.1 < x₀ + μ₃ * (t₀ - p.2)} :=
    isOpen_lt continuous_fst
      (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_snd)))
  exact h1.inter (h2.inter (h3.inter h4))

/-- Inclusion of `HyperbolicTrace.openBackwardCone` in `HyperbolicTrace.closedBackwardCone`. -/
theorem openBackwardCone_subset_closedBackwardCone (μ₀ μ₃ x₀ t₀ : ℝ) :
    openBackwardCone μ₀ μ₃ x₀ t₀ ⊆ closedBackwardCone μ₀ μ₃ x₀ t₀ :=
  fun _ ⟨h0, ht, hL, hR⟩ ↦ ⟨h0.le, ht.le, hL.le, hR.le⟩

/-- For any $(x_0, t_0) \in \Lambda_{\mu_0, \mu_3}(a, b)$ and any $\nu \in [\mu_0, \mu_3]$, the
characteristic footprint $x_0 + \nu t_0$ on $x_2 = 0$ lies in $[a, b]$. -/
theorem characteristic_footprints_mem_Icc {μ₀ μ₃ a b x₀ t₀ ν : ℝ}
    (hp : (x₀, t₀) ∈ characteristicWedge μ₀ μ₃ a b) (hν₀ : μ₀ ≤ ν) (hν₃ : ν ≤ μ₃) :
    x₀ + ν * t₀ ∈ Icc a b := by
  rcases hp with ⟨ht₀, hxL, hxR⟩
  constructor <;> nlinarith

/-- Left pentagon vertex $O_1 = \ell_i(a, 0) \cap \ell_j(x_0, t_0)$ for $i < j$
($\mu_i < \mu_j$). -/
def characteristicPentagonVertexLeft (μ : Fin 4 → ℝ) (i j : Fin 4) (a x₀ t₀ : ℝ) :
    ℝ × ℝ :=
  ((μ j * a - μ i * (x₀ + μ j * t₀)) / (μ j - μ i), (x₀ + μ j * t₀ - a) / (μ j - μ i))

/-- Right pentagon vertex $O_2 = \ell_j(b, 0) \cap \ell_i(x_0, t_0)$ for $i < j$
($\mu_i < \mu_j$). -/
def characteristicPentagonVertexRight (μ : Fin 4 → ℝ) (i j : Fin 4) (b x₀ t₀ : ℝ) :
    ℝ × ℝ :=
  ((μ j * (x₀ + μ i * t₀) - μ i * b) / (μ j - μ i), (b - x₀ - μ i * t₀) / (μ j - μ i))

/-- Exact characteristic incidence and ordinate inequalities for $O_1$ and $O_2$ when
$(x_0, t_0)$ lies in the interior of $\Lambda_{\mu_0, \mu_3}(a, b)$. -/
theorem characteristicPentagonVertices_spec {μ : Fin 4 → ℝ}
    (hmono : StrictMono μ) {i j : Fin 4} (hij : i < j)
    {a b x₀ t₀ : ℝ} (ht₀ : 0 < t₀)
    (hxL : a - μ 0 * t₀ < x₀) (hxR : x₀ < b - μ 3 * t₀) :
    let O₁ := characteristicPentagonVertexLeft μ i j a x₀ t₀
    let O₂ := characteristicPentagonVertexRight μ i j b x₀ t₀
    (O₁.1 + μ i * O₁.2 = a ∧ O₁.1 + μ j * O₁.2 = x₀ + μ j * t₀) ∧
    (O₂.1 + μ j * O₂.2 = b ∧ O₂.1 + μ i * O₂.2 = x₀ + μ i * t₀) ∧
    t₀ < O₁.2 ∧ t₀ < O₂.2 := by
  have hμij : μ i < μ j := hmono hij
  have hne : μ j - μ i ≠ 0 := sub_ne_zero.mpr hμij.ne'
  have hpos : 0 < μ j - μ i := sub_pos.mpr hμij
  have h0i : μ 0 ≤ μ i := hmono.monotone (Fin.zero_le i)
  have hj3 : μ j ≤ μ 3 := hmono.monotone (Fin.le_last j)
  dsimp [characteristicPentagonVertexLeft, characteristicPentagonVertexRight]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [lt_div_iff₀ hpos]
    nlinarith

/-- Pairwise distinctness of the five pentagon vertices
$A = (a, 0)$, $B = (b, 0)$, $O_2$, $C = (x_0, t_0)$, and $O_1$ when $(x_0, t_0)$ lies in the
interior of $\Lambda_{\mu_0, \mu_3}(a, b)$. -/
theorem characteristicPentagonVertices_pairwise_distinct {μ : Fin 4 → ℝ}
    (hmono : StrictMono μ) {i j : Fin 4} (hij : i < j)
    {a b x₀ t₀ : ℝ} (ht₀ : 0 < t₀)
    (hxL : a - μ 0 * t₀ < x₀) (hxR : x₀ < b - μ 3 * t₀) :
    let A : ℝ × ℝ := (a, 0)
    let B : ℝ × ℝ := (b, 0)
    let O₁ := characteristicPentagonVertexLeft μ i j a x₀ t₀
    let O₂ := characteristicPentagonVertexRight μ i j b x₀ t₀
    let C : ℝ × ℝ := (x₀, t₀)
    List.Pairwise (· ≠ ·) [A, B, O₂, C, O₁] := by
  have hspec := characteristicPentagonVertices_spec hmono hij ht₀ hxL hxR
  rcases hspec with ⟨⟨hO₁a, hO₁v⟩, ⟨hO₂b, hO₂u⟩, -, -⟩
  have hμij : μ i < μ j := hmono hij
  have h0i : μ 0 ≤ μ i := hmono.monotone (Fin.zero_le i)
  have hj3 : μ j ≤ μ 3 := hmono.monotone (Fin.le_last j)
  set u₀ : ℝ := x₀ + μ i * t₀
  set v₀ : ℝ := x₀ + μ j * t₀
  have hau₀ : a < u₀ := by dsimp [u₀]; nlinarith
  have hu₀v₀ : u₀ < v₀ := by dsimp [u₀, v₀]; nlinarith
  have hv₀b : v₀ < b := by dsimp [v₀]; nlinarith
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + μ i * p.2, p.1 + μ j * p.2)
  have hA : Φ (a, 0) = (a, a) := by simp [Φ]
  have hB : Φ (b, 0) = (b, b) := by simp [Φ]
  have hO₂ : Φ (characteristicPentagonVertexRight μ i j b x₀ t₀) = (u₀, b) :=
    Prod.ext hO₂u hO₂b
  have hC : Φ (x₀, t₀) = (u₀, v₀) := rfl
  have hO₁ : Φ (characteristicPentagonVertexLeft μ i j a x₀ t₀) = (a, v₀) :=
    Prod.ext hO₁a hO₁v
  have hne : ∀ {p q : ℝ × ℝ}, Φ p ≠ Φ q → p ≠ q := fun hpq h ↦ hpq (congrArg Φ h)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true]
  refine ⟨⟨hne ?_, hne ?_, hne ?_, hne ?_⟩, ⟨hne ?_, hne ?_, hne ?_⟩,
    ⟨hne ?_, hne ?_⟩, ⟨hne ?_, fun _ h ↦ h.elim⟩⟩ <;>
    · simp only [hA, hB, hO₂, hC, hO₁]
      intro h
      simp only [Prod.mk.injEq] at h
      linarith

/-- Open characteristic pentagon $\Omega_{i,j}(a, b; x_0, t_0)$ bounded by $\Gamma_0$ and the
four characteristic segments along $\ell_i(a, 0)$, $\ell_j(x_0, t_0)$, $\ell_i(x_0, t_0)$,
and $\ell_j(b, 0)$. -/
def characteristicPentagon (μ : Fin 4 → ℝ) (i j : Fin 4) (a b x₀ t₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | a < p.1 + μ i * p.2 ∧ p.1 + μ i * p.2 < p.1 + μ j * p.2 ∧
    p.1 + μ j * p.2 < b ∧
    ¬(p.1 + μ i * p.2 ≤ x₀ + μ i * t₀ ∧ x₀ + μ j * t₀ ≤ p.1 + μ j * p.2)}

/-- Membership characterization for `HyperbolicTrace.characteristicPentagon`. -/
@[simp]
theorem mem_characteristicPentagon_iff (μ : Fin 4 → ℝ) (i j : Fin 4)
    (a b x₀ t₀ : ℝ) (p : ℝ × ℝ) :
    p ∈ characteristicPentagon μ i j a b x₀ t₀ ↔
      a < p.1 + μ i * p.2 ∧ p.1 + μ i * p.2 < p.1 + μ j * p.2 ∧
      p.1 + μ j * p.2 < b ∧
      ¬(p.1 + μ i * p.2 ≤ x₀ + μ i * t₀ ∧ x₀ + μ j * t₀ ≤ p.1 + μ j * p.2) :=
  Iff.rfl

/-- For $(i, j) = (0, 3)$, the characteristic pentagon $\Omega_{0,3}(a, b; x_0, t_0)$ lies
inside $\Lambda_{\mu_0, \mu_3}(a, b)$. -/
theorem characteristicPentagon_subset_characteristicWedge {μ : Fin 4 → ℝ}
    (hmono : StrictMono μ) (a b x₀ t₀ : ℝ) :
    characteristicPentagon μ 0 3 a b x₀ t₀ ⊆ characteristicWedge (μ 0) (μ 3) a b := by
  have hμ : 0 < μ 3 - μ 0 := sub_pos.mpr (hmono (by decide : (0 : Fin 4) < 3))
  rintro p ⟨h1, h2, h3, _⟩
  refine ⟨?_, by linarith, by linarith⟩
  nlinarith

/-- For $(i, j) = (0, 3)$ and $(x_0, t_0)$ in the interior of $\Lambda_{\mu_0, \mu_3}(a, b)$,
every point of the closed backward cone $C^-(x_0, t_0)$ satisfies the defining inequalities of
the closed pentagon $\overline{\Omega}_{0,3}(a, b; x_0, t_0)$. -/
theorem closedBackwardCone_subset_pentagon_bounds {μ : Fin 4 → ℝ}
    (hmono : StrictMono μ) {a b x₀ t₀ : ℝ}
    (hxL : a - μ 0 * t₀ < x₀) (hxR : x₀ < b - μ 3 * t₀)
    {p : ℝ × ℝ} (hp : p ∈ closedBackwardCone (μ 0) (μ 3) x₀ t₀) :
    a ≤ p.1 + μ 0 * p.2 ∧ p.1 + μ 0 * p.2 ≤ p.1 + μ 3 * p.2 ∧
    p.1 + μ 3 * p.2 ≤ b ∧
    (p.1 + μ 0 * p.2 ≥ x₀ + μ 0 * t₀ ∧ p.1 + μ 3 * p.2 ≤ x₀ + μ 3 * t₀) := by
  rcases hp with ⟨hp2, hpt, hpL, hpR⟩
  have hμ : μ 0 ≤ μ 3 := (hmono (by decide : (0 : Fin 4) < 3)).le
  refine ⟨by linarith, by nlinarith, by linarith, by linarith, by linarith⟩

/-- For $(i, j) = (0, 3)$ and $(x_0, t_0)$ in the interior of $\Lambda_{\mu_0, \mu_3}(a, b)$,
the open backward cone $C^-_{\mathrm{open}}(x_0, t_0)$ is contained in the open characteristic
pentagon $\Omega_{0,3}(a, b; x_0, t_0)$. -/
theorem openBackwardCone_subset_characteristicPentagon {μ : Fin 4 → ℝ}
    (hmono : StrictMono μ) {a b x₀ t₀ : ℝ}
    (hxL : a - μ 0 * t₀ < x₀) (hxR : x₀ < b - μ 3 * t₀) :
    openBackwardCone (μ 0) (μ 3) x₀ t₀ ⊆ characteristicPentagon μ 0 3 a b x₀ t₀ := by
  rintro p ⟨hp2, _, hpL, hpR⟩
  have hμ : μ 0 < μ 3 := hmono (by decide : (0 : Fin 4) < 3)
  refine ⟨by linarith, by nlinarith, by linarith, fun hnot ↦ ?_⟩
  linarith [hnot.1]

/-- Exact Euclidean area of the characteristic pentagon $\Omega_{i,j}(a, b; x_0, t_0)$:
$$\mathrm{Area}\bigl(\Omega_{i,j}(a, b; x_0, t_0)\bigr)
  = \frac{\frac{1}{2}(b - a)^2 - (x_0 + \mu_i t_0 - a)(b - x_0 - \mu_j t_0)}
         {\mu_j - \mu_i} > 0.$$ -/
theorem characteristicPentagon_area {μ : Fin 4 → ℝ}
    (hmono : StrictMono μ) {i j : Fin 4} (hij : i < j)
    {a b x₀ t₀ : ℝ} (ht₀ : 0 < t₀)
    (hxL : a - μ 0 * t₀ < x₀) (hxR : x₀ < b - μ 3 * t₀) :
    volume.real (characteristicPentagon μ i j a b x₀ t₀) =
      ((1 / 2 : ℝ) * (b - a) ^ 2 - (x₀ + μ i * t₀ - a) * (b - x₀ - μ j * t₀)) /
        (μ j - μ i) ∧
    0 < volume.real (characteristicPentagon μ i j a b x₀ t₀) := by
  have hμij : 0 < μ j - μ i := sub_pos.mpr (hmono hij)
  have hne : μ j - μ i ≠ 0 := hμij.ne'
  have h0i : μ 0 ≤ μ i := hmono.monotone (Fin.zero_le i)
  have hj3 : μ j ≤ μ 3 := hmono.monotone (Fin.le_last j)
  set u₀ : ℝ := x₀ + μ i * t₀
  set v₀ : ℝ := x₀ + μ j * t₀
  have hau₀ : a < u₀ := by dsimp [u₀]; nlinarith
  have hu₀v₀ : u₀ < v₀ := by dsimp [u₀, v₀]; nlinarith
  have hv₀b : v₀ < b := by dsimp [v₀]; nlinarith
  let S : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | a < q.1 ∧ q.1 < q.2 ∧ q.2 < b ∧ ¬(q.1 ≤ u₀ ∧ v₀ ≤ q.2)}
  let T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun q ↦ ((μ j * q.1 - μ i * q.2) / (μ j - μ i), (q.2 - q.1) / (μ j - μ i))
      map_add' := fun q₁ q₂ ↦ by ext <;> · simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun r q ↦ by
        ext <;> · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  have himg : T '' S = characteristicPentagon μ i j a b x₀ t₀ := by
    ext p
    simp only [mem_image, S, Set.mem_ofPred_eq, mem_characteristicPentagon_iff]
    constructor
    · rintro ⟨q, ⟨hq1, hq12, hq2, hqnot⟩, rfl⟩
      have h1 : (T q).1 + μ i * (T q).2 = q.1 := by dsimp [T]; field_simp; ring
      have h2 : (T q).1 + μ j * (T q).2 = q.2 := by dsimp [T]; field_simp; ring
      rw [h1, h2]
      exact ⟨hq1, hq12, hq2, hqnot⟩
    · rintro ⟨hp1, hp12, hp2, hpnot⟩
      refine ⟨(p.1 + μ i * p.2, p.1 + μ j * p.2), ⟨hp1, hp12, hp2, hpnot⟩, ?_⟩
      ext <;> dsimp [T] <;> field_simp <;> ring
  let Tri : Set (ℝ × ℝ) := {q : ℝ × ℝ | a < q.1 ∧ q.1 < q.2 ∧ q.2 < b}
  have hmTri : MeasurableSet Tri :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have hTri_lt_top : (volume : Measure (ℝ × ℝ)) Tri < ⊤ := by
    have hsub : Tri ⊆ Ioo a b ×ˢ Ioo a b := fun ⟨u, v⟩ ⟨hau, huv, hvb⟩ ↦
      ⟨⟨hau, huv.trans hvb⟩, ⟨hau.trans huv, hvb⟩⟩
    refine (measure_mono hsub).trans_lt ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
  have hS_vol : volume.real S =
      (1 / 2 : ℝ) * (b - a) ^ 2 - (u₀ - a) * (b - v₀) := by
    let Rect : Set (ℝ × ℝ) := Ioc a u₀ ×ˢ Ico v₀ b
    have hmRect : MeasurableSet Rect := measurableSet_Ioc.prod measurableSet_Ico
    have hRect_sub : Rect ⊆ Tri := by
      rintro ⟨u, v⟩ ⟨⟨hau, huu₀⟩, ⟨hv₀v, hvb⟩⟩
      exact ⟨hau, huu₀.trans_lt (hu₀v₀.trans_le hv₀v), hvb⟩
    have hS_eq : S = Tri \ Rect := by
      ext ⟨u, v⟩
      simp only [S, Tri, Rect, mem_sdiff, Set.mem_ofPred_eq, mem_prod, mem_Ioc, mem_Ico]
      tauto
    have hTri_vol : volume.real Tri = (1 / 2 : ℝ) * (b - a) ^ 2 := by
      have hTri_ind : Tri.indicator (fun _ ↦ (1 : ℝ)) =
          fun q : ℝ × ℝ ↦
            (Ioo a b).indicator (fun u ↦ (Ioo u b).indicator (fun _ ↦ (1 : ℝ)) q.2) q.1 := by
        ext ⟨u, v⟩
        simp only [Tri, indicator_apply, Set.mem_ofPred_eq, mem_Ioo]
        by_cases hau : a < u <;> by_cases huv : u < v <;> by_cases hvb : v < b <;>
          simp [hau, huv, hvb]
        linarith
      have hTri_int : Integrable (Tri.indicator (fun _ ↦ (1 : ℝ))) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (integrableOn_const (C := (1 : ℝ)) hTri_lt_top.ne).integrable_indicator hmTri
      have hind_eq : ∫ q : ℝ × ℝ, Tri.indicator (fun _ ↦ (1 : ℝ)) q ∂volume =
          volume.real Tri :=
        integral_indicator_one hmTri
      rw [← hind_eq]
      change ∫ q : ℝ × ℝ, Tri.indicator (fun _ ↦ (1 : ℝ)) q ∂(volume.prod volume) = _
      rw [hTri_ind, integral_prod _ (by simpa [← hTri_ind] using hTri_int)]
      have hinner : (fun u : ℝ ↦ ∫ v : ℝ,
          (Ioo a b).indicator (fun u ↦ (Ioo u b).indicator (fun _ ↦ (1 : ℝ)) v) u) =
          (Ioo a b).indicator (fun u : ℝ ↦ b - u) := by
        ext u
        by_cases hu : u ∈ Ioo a b
        · simp only [indicator_of_mem hu, integral_indicator measurableSet_Ioo,
            setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hu.2.le]
        · simp [hu]
      rw [hinner, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (show a ≤ b by linarith)]
      have hint : ∫ u in a..b, (b - u) = (1 / 2 : ℝ) * (b - a) ^ 2 := by
        change ∫ u in a..b, (b - id u) = _
        rw [intervalIntegral.integral_sub (f := fun _ ↦ b) (g := id)
          intervalIntegrable_const (continuous_id.intervalIntegrable a b),
          intervalIntegral.integral_const]
        simp only [id_eq, integral_id, smul_eq_mul]
        ring
      exact hint
    have hRect_vol : volume.real Rect = (u₀ - a) * (b - v₀) := by
      change ((volume : Measure (ℝ × ℝ)) Rect).toReal = _
      dsimp [Rect]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ico,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hau₀.le),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hv₀b.le)]
    rw [hS_eq, measureReal_sdiff hRect_sub hmRect hTri_lt_top.ne, hTri_vol, hRect_vol]
  have himg_vol : volume.real (T '' S) = (1 / (μ j - μ i)) * volume.real S := by
    let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.finTwoArrow ℝ ℝ
    let me : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    have hme_mp : MeasurePreserving me volume volume := volume_preserving_finTwoArrow ℝ
    have hme_coe : (me : (Fin 2 → ℝ) → ℝ × ℝ) = e := rfl
    let T' : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := e.symm.toLinearMap.comp (T.comp e.toLinearMap)
    have hT'_img : me.symm ⁻¹' (T' '' (me ⁻¹' S)) = T '' S := by
      ext p
      rw [mem_preimage, mem_image]
      constructor
      · rintro ⟨z, hz, hy⟩
        refine ⟨e z, hz, ?_⟩
        have h1 : e (T' z) = T (e z) := e.apply_symm_apply _
        have h2 : e (me.symm p) = p := e.apply_symm_apply p
        rw [← h1, hy, h2]
      · rintro ⟨q, hq, rfl⟩
        exact ⟨e.symm q, hq, rfl⟩
    have hdet : LinearMap.det T' = 1 / (μ j - μ i) := by
      let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
      rw [← LinearMap.det_toMatrix b T', Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix b b T' 0 0 = μ j / (μ j - μ i) := by
        simp [b, T', e, T]
      have h01 : LinearMap.toMatrix b b T' 0 1 = -μ i / (μ j - μ i) := by
        simp [b, T', e, T]
      have h10 : LinearMap.toMatrix b b T' 1 0 = -1 / (μ j - μ i) := by
        simp [b, T', e, T]
      have h11 : LinearMap.toMatrix b b T' 1 1 = 1 / (μ j - μ i) := by
        simp [b, T', e, T]
      rw [h00, h01, h10, h11]
      field_simp
    have hpre : (volume : Measure (Fin 2 → ℝ)) (me ⁻¹' S) = (volume : Measure (ℝ × ℝ)) S :=
      hme_mp.measure_preimage_emb me.measurableEmbedding S
    have hfin : (volume : Measure (Fin 2 → ℝ)) (T' '' (me ⁻¹' S)) =
        (volume : Measure (ℝ × ℝ)) (T '' S) := by
      rw [← hT'_img]
      exact (hme_mp.symm.measure_preimage_emb me.symm.measurableEmbedding _).symm
    change ((volume : Measure (ℝ × ℝ)) (T '' S)).toReal = _
    rw [← hfin, Measure.addHaar_image_linearMap volume T' (me ⁻¹' S),
      hpre, hdet, abs_of_pos (one_div_pos.mpr hμij), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (one_div_pos.mpr hμij).le]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← himg, himg_vol, hS_vol]
    ring
  · rw [← himg, himg_vol, hS_vol]
    have hpos_num : 0 < (1 / 2 : ℝ) * (b - a) ^ 2 - (u₀ - a) * (b - v₀) := by
      have h1 : 0 ≤ (b - a - (u₀ - a) - (b - v₀)) ^ 2 := sq_nonneg _
      have h2 : 0 < (u₀ - a) * (b - v₀) := mul_pos (sub_pos.mpr hau₀) (sub_pos.mpr hv₀b)
      nlinarith
    exact mul_pos (one_div_pos.mpr hμij) hpos_num

end HyperbolicTrace
