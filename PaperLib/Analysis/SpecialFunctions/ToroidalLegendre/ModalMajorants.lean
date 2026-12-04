/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ToroidalLegendre.Basic

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Half-Integer Toroidal Legendre Modal Majorants

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module defines and
develops the basic properties of the modal kernel majorants associated with the half-integer
toroidal Legendre functions `legendreQHalf` and their canonical derivative companion `legendreRAux`:
$$\mathfrak{P}_n(\chi) = \mathfrak{Q}_{n - 1/2}(\chi) + |\mathfrak{R}_n(\chi)|, \qquad
  \mathfrak{H}_n(C_1, \chi) = \sup_{\kappa \in [1, C_1]}
    \mathfrak{P}_n\bigl(1 + \kappa(\chi - 1)\bigr).$$

## Main definitions

* `PaperLib.Analysis.SpecialFunctions.legendrePMajorant`,
  `PaperLib.Analysis.SpecialFunctions.legendrePMajorant_def`: combined modal kernel majorant
  $\mathfrak{P}_n(\chi) = \mathfrak{Q}_{n - 1/2}(\chi) + |\mathfrak{R}_n(\chi)|$.
* `PaperLib.Analysis.SpecialFunctions.legendreHMajorant`,
  `PaperLib.Analysis.SpecialFunctions.legendreHMajorant_def`: scaled supremum kernel majorant
  $\mathfrak{H}_n(C_1, \chi) = \sup_{\kappa \in [1, C_1]} \mathfrak{P}_n(1 + \kappa(\chi - 1))$.

## Main results

* `PaperLib.Analysis.SpecialFunctions.legendrePMajorant_neg`,
  `PaperLib.Analysis.SpecialFunctions.legendrePMajorant_abs`,
  `PaperLib.Analysis.SpecialFunctions.legendreHMajorant_neg`,
  `PaperLib.Analysis.SpecialFunctions.legendreHMajorant_abs`,
  `PaperLib.Analysis.SpecialFunctions.legendreHMajorant_self`,
  `PaperLib.Analysis.SpecialFunctions.legendreHMajorant_one_add_sq`: parity in $n \in \mathbb{Z}$
  and specialization at $C_1 = 1$ and $\chi = 1 + \delta^2$ ($\delta \neq 0$).
* `PaperLib.Analysis.SpecialFunctions.continuousOn_legendrePMajorant`,
  `PaperLib.Analysis.SpecialFunctions.bddAbove_image_legendrePMajorant`,
  `PaperLib.Analysis.SpecialFunctions.legendrePMajorant_le_legendreHMajorant`,
  `PaperLib.Analysis.SpecialFunctions.legendreHMajorant_le_of_forall`,
  `PaperLib.Analysis.SpecialFunctions.continuousOn_legendreHMajorant`: continuity on $(1, \infty)$
  and supremum characterization of $\mathfrak{H}_n(C_1, \chi)$ for $C_1 \ge 1$.
* `PaperLib.Analysis.SpecialFunctions.legendrePMajorant_pos`,
  `PaperLib.Analysis.SpecialFunctions.legendrePMajorant_nonneg`,
  `PaperLib.Analysis.SpecialFunctions.legendreHMajorant_pos`,
  `PaperLib.Analysis.SpecialFunctions.legendreHMajorant_nonneg`: strict positivity and
  non-negativity on $(1, \infty)$ for $C_1 \ge 1$.

## References

* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge Univ. Press, 1999,
  doi:10.1017/cbo9781107325937.
* H. S. Cohl and J. E. Tohline, *A Compact Cylindrical Green's Function Expansion for the Solution
  of Potential Problems*, Astrophys. J. **527** (1999), no. 1, 86–101, doi:10.1086/308062.
* J. Segura and A. Gil, *Evaluation of toroidal harmonics*, Comput. Phys. Commun. **124** (2000),
  no. 1, 104–122, doi:10.1016/s0010-4655(99)00428-2.
* M. Andrews, *Alternative separation of Laplace's equation in toroidal coordinates and its
  application to electrostatics*, J. Electrostat. **64** (2006), no. 10, 664–672,
  doi:10.1016/j.elstat.2005.11.005.
* C. C. Green and J. S. Marshall, *Green's function for the Laplace–Beltrami operator on a toroidal
  surface*, Proc. R. Soc. A **469** (2013), no. 2149, 20120479, doi:10.1098/rspa.2012.0479.
-/

public section

open Set

namespace PaperLib.Analysis.SpecialFunctions

/-! ### Definitions, symmetry, and specializations -/

/-- The combined modal kernel majorant
$\mathfrak{P}_n(\chi) = \mathfrak{Q}_{n - 1/2}(\chi) + |\mathfrak{R}_n(\chi)|$ for
$n \in \mathbb{Z}$ and $\chi > 1$ (inheriting the totalized conventions of `legendreQHalf` and
`legendreRAux` for $\chi \le 1$). -/
noncomputable def legendrePMajorant (n : ℤ) (χ : ℝ) : ℝ :=
  legendreQHalf n χ + |legendreRAux n χ|

/-- Unfolding identity for `PaperLib.Analysis.SpecialFunctions.legendrePMajorant`. -/
theorem legendrePMajorant_def (n : ℤ) (χ : ℝ) :
    legendrePMajorant n χ = legendreQHalf n χ + |legendreRAux n χ| := by
  rfl

/-- The scaled supremum kernel majorant
$$\mathfrak{H}_n(C_1, \chi) = \sup_{\kappa \in [1, C_1]}
  \mathfrak{P}_n\bigl(1 + \kappa(\chi - 1)\bigr)$$
for $n \in \mathbb{Z}$, $C_1 \ge 1$, and $\chi > 1$ (inheriting totalized `sSup` conventions when
$C_1 < 1$ or $\chi \le 1$). -/
noncomputable def legendreHMajorant (n : ℤ) (C₁ : ℝ) (χ : ℝ) : ℝ :=
  sSup ((fun κ : ℝ ↦ legendrePMajorant n (1 + κ * (χ - 1))) '' Icc 1 C₁)

/-- Unfolding identity for `PaperLib.Analysis.SpecialFunctions.legendreHMajorant`. -/
theorem legendreHMajorant_def (n : ℤ) (C₁ : ℝ) (χ : ℝ) :
    legendreHMajorant n C₁ χ =
      sSup ((fun κ : ℝ ↦ legendrePMajorant n (1 + κ * (χ - 1))) '' Icc 1 C₁) := by
  rfl

/-- Evenness of $\mathfrak{P}_n(\chi)$ in the integer index $n$. -/
@[simp, grind =]
theorem legendrePMajorant_neg (n : ℤ) (χ : ℝ) :
    legendrePMajorant (-n) χ = legendrePMajorant n χ := by
  simp [legendrePMajorant_def]

/-- Absolute-value invariance of the integer index in `legendrePMajorant`. -/
@[simp, grind =]
theorem legendrePMajorant_abs (n : ℤ) (χ : ℝ) :
    legendrePMajorant |n| χ = legendrePMajorant n χ := by
  simp [legendrePMajorant_def]

/-- Evenness of $\mathfrak{H}_n(C_1, \chi)$ in the integer index $n$. -/
@[simp, grind =]
theorem legendreHMajorant_neg (n : ℤ) (C₁ χ : ℝ) :
    legendreHMajorant (-n) C₁ χ = legendreHMajorant n C₁ χ := by
  simp [legendreHMajorant_def]

/-- Absolute-value invariance of the integer index in `legendreHMajorant`. -/
@[simp, grind =]
theorem legendreHMajorant_abs (n : ℤ) (C₁ χ : ℝ) :
    legendreHMajorant |n| C₁ χ = legendreHMajorant n C₁ χ := by
  simp [legendreHMajorant_def]

/-- Specialization of the scaled supremum majorant at $C_1 = 1$:
$\mathfrak{H}_n(1, \chi) = \mathfrak{P}_n(\chi)$. -/
@[simp, grind =]
theorem legendreHMajorant_self (n : ℤ) (χ : ℝ) :
    legendreHMajorant n 1 χ = legendrePMajorant n χ := by
  rw [legendreHMajorant_def, Icc_self, image_singleton, one_mul, add_sub_cancel, csSup_singleton]

/-- Expression for $\mathfrak{H}_n(C_1, 1 + \delta^2)$ as the supremum over $\kappa \in [1, C_1]$
of $\mathfrak{P}_n(1 + \kappa\delta^2)$ for $\delta \neq 0$. -/
theorem legendreHMajorant_one_add_sq (n : ℤ) (C₁ : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    legendreHMajorant n C₁ (1 + δ ^ 2) =
      sSup ((fun κ : ℝ ↦ legendrePMajorant n (1 + κ * δ ^ 2)) '' Icc 1 C₁) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  rw [legendreHMajorant_def, add_sub_cancel_left]

/-! ### Continuity and supremum characterization on `(1, ∞)` -/

/-- Continuity of $\mathfrak{P}_n$ on $(1, \infty)$ for every $n \in \mathbb{Z}$. -/
theorem continuousOn_legendrePMajorant (n : ℤ) : ContinuousOn (legendrePMajorant n) (Ioi 1) := by
  have h_eq : legendrePMajorant n = fun χ ↦ legendreQHalf n χ + |legendreRAux n χ| :=
    funext (legendrePMajorant_def n)
  rw [h_eq]
  exact (continuousOn_legendreQHalf n).add (continuousOn_legendreRAux n).abs

/-- For every $n \in \mathbb{Z}$, $C_1 \in \mathbb{R}$, and $\chi > 1$, the image set defining
$\mathfrak{H}_n(C_1, \chi)$ is bounded above. -/
theorem bddAbove_image_legendrePMajorant (n : ℤ) (C₁ : ℝ) {χ : ℝ} (hχ : 1 < χ) :
    BddAbove ((fun κ : ℝ ↦ legendrePMajorant n (1 + κ * (χ - 1))) '' Icc 1 C₁) := by
  refine isCompact_Icc.bddAbove_image ((continuousOn_legendrePMajorant n).comp (by fun_prop) ?_)
  intro κ hκ
  rw [mem_Ioi]
  nlinarith [hκ.1, sub_pos.mpr hχ]

/-- Domination of $\mathfrak{P}_n(1 + \kappa(\chi - 1))$ by $\mathfrak{H}_n(C_1, \chi)$ for
$\kappa \in [1, C_1]$ and $\chi > 1$. -/
theorem legendrePMajorant_le_legendreHMajorant (n : ℤ) {C₁ κ χ : ℝ}
    (hκ : κ ∈ Icc 1 C₁) (hχ : 1 < χ) :
    legendrePMajorant n (1 + κ * (χ - 1)) ≤ legendreHMajorant n C₁ χ := by
  rw [legendreHMajorant_def]
  exact le_csSup (bddAbove_image_legendrePMajorant n C₁ hχ) ⟨κ, hκ, rfl⟩

/-- Supremum upper-bound characterization of `legendreHMajorant` for $C_1 \ge 1$. -/
theorem legendreHMajorant_le_of_forall (n : ℤ) {C₁ χ B : ℝ} (hC₁ : 1 ≤ C₁)
    (h : ∀ κ ∈ Icc 1 C₁, legendrePMajorant n (1 + κ * (χ - 1)) ≤ B) :
    legendreHMajorant n C₁ χ ≤ B := by
  rw [legendreHMajorant_def]
  refine csSup_le ((nonempty_Icc.mpr hC₁).image _) ?_
  rintro _ ⟨κ, hκ, rfl⟩
  exact h κ hκ

/-- Continuity of $\mathfrak{H}_n(C_1, \cdot)$ on $(1, \infty)$ for every $n \in \mathbb{Z}$ and
$C_1 \ge 1$. -/
theorem continuousOn_legendreHMajorant (n : ℤ) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    ContinuousOn (legendreHMajorant n C₁) (Ioi 1) := by
  rw [Metric.continuousOn_iff]
  intro χ₀ hχ₀ ε hε
  let a := (1 + χ₀) / 2
  let b := χ₀ + 1
  have ha : 1 < a := by dsimp [a]; linarith [mem_Ioi.mp hχ₀]
  have haχ₀ : a < χ₀ := by dsimp [a]; linarith [mem_Ioi.mp hχ₀]
  have hK_sub : Icc a (1 + C₁ * (b - 1)) ⊆ Ioi 1 := fun y hy ↦ ha.trans_le hy.1
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    ((continuousOn_legendrePMajorant n).mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη_bd⟩ := huc (ε / 2) (half_pos hε)
  have hC₁0 : 0 < C₁ := zero_lt_one.trans_le hC₁
  refine ⟨min (min (χ₀ - a) 1) (η / C₁),
    lt_min (lt_min (sub_pos.mpr haχ₀) zero_lt_one) (div_pos hη hC₁0), fun χ _ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hd1 : |χ - χ₀| < χ₀ - a := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
  have hd2 : |χ - χ₀| < 1 := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _))
  have hd3 : |χ - χ₀| < η / C₁ := lt_of_lt_of_le hdist (min_le_right _ _)
  have hχ_mem : χ ∈ Icc a b := ⟨by linarith [(abs_lt.mp hd1).1], by linarith [(abs_lt.mp hd2).2]⟩
  have hχ₀_mem : χ₀ ∈ Icc a b := ⟨haχ₀.le, by dsimp [b]; linarith⟩
  have h_sub : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, |x₁ - x₂| < η / C₁ →
      legendreHMajorant n C₁ x₁ - legendreHMajorant n C₁ x₂ ≤ ε / 2 := by
    intro x₁ hx₁ x₂ hx₂ hdx
    rw [sub_le_iff_le_add]
    refine legendreHMajorant_le_of_forall n hC₁ fun κ hκ ↦ ?_
    have hmap : ∀ x ∈ Icc a b, 1 + κ * (x - 1) ∈ Icc a (1 + C₁ * (b - 1)) := fun x hx ↦
      ⟨by nlinarith [hx.1, hκ.1, ha], by nlinarith [hx.1, hx.2, hκ.2, ha]⟩
    have hnear : dist (1 + κ * (x₁ - 1)) (1 + κ * (x₂ - 1)) < η := by
      rw [Real.dist_eq, show (1 + κ * (x₁ - 1)) - (1 + κ * (x₂ - 1)) = κ * (x₁ - x₂) by ring,
        abs_mul, abs_of_pos (zero_lt_one.trans_le hκ.1)]
      exact (mul_le_mul_of_nonneg_right hκ.2 (abs_nonneg _)).trans_lt ((lt_div_iff₀' hC₁0).mp hdx)
    have h1 := (le_abs_self _).trans (hη_bd _ (hmap x₁ hx₁) _ (hmap x₂ hx₂) hnear).le
    have h2 := legendrePMajorant_le_legendreHMajorant n hκ (ha.trans_le hx₂.1)
    linarith
  have hle1 := h_sub χ hχ_mem χ₀ hχ₀_mem hd3
  have hle2 := h_sub χ₀ hχ₀_mem χ hχ_mem (by rwa [abs_sub_comm])
  linarith [abs_le.mpr ⟨by linarith, hle1⟩]

/-! ### Positivity on `(1, ∞)` -/

/-- Strict positivity of $\mathfrak{P}_n(\chi)$ for every $n \in \mathbb{Z}$ and $\chi > 1$. -/
theorem legendrePMajorant_pos (n : ℤ) {χ : ℝ} (hχ : 1 < χ) : 0 < legendrePMajorant n χ := by
  rw [legendrePMajorant_def]
  linarith [legendreQHalf_pos n hχ, abs_nonneg (legendreRAux n χ)]

/-- Non-negativity of $\mathfrak{P}_n(\chi)$ for every $n \in \mathbb{Z}$ and $\chi > 1$. -/
theorem legendrePMajorant_nonneg (n : ℤ) {χ : ℝ} (hχ : 1 < χ) : 0 ≤ legendrePMajorant n χ :=
  (legendrePMajorant_pos n hχ).le

/-- Strict positivity of $\mathfrak{H}_n(C_1, \chi)$ for $n \in \mathbb{Z}$, $C_1 \ge 1$, and
$\chi > 1$. -/
theorem legendreHMajorant_pos (n : ℤ) {C₁ χ : ℝ} (hC₁ : 1 ≤ C₁) (hχ : 1 < χ) :
    0 < legendreHMajorant n C₁ χ := by
  have hle := legendrePMajorant_le_legendreHMajorant n (left_mem_Icc.mpr hC₁) hχ
  rw [one_mul, add_sub_cancel] at hle
  exact (legendrePMajorant_pos n hχ).trans_le hle

/-- Non-negativity of $\mathfrak{H}_n(C_1, \chi)$ for $n \in \mathbb{Z}$, $C_1 \ge 1$, and
$\chi > 1$. -/
theorem legendreHMajorant_nonneg (n : ℤ) {C₁ χ : ℝ} (hC₁ : 1 ≤ C₁) (hχ : 1 < χ) :
    0 ≤ legendreHMajorant n C₁ χ :=
  (legendreHMajorant_pos n hC₁ hχ).le

end PaperLib.Analysis.SpecialFunctions
