module

public import PaperLib.Analysis.TwoEndsFurstenberg.TwoEnds
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Planar Slope-Intercept Lines, Tube Incidences, and Katz–Tao Stability Bridges

This module develops the (under standard Lean axioms) planar slope-intercept line and closed
$\eta$-tube incidence API
in `EuclideanSpace ℝ (Fin 2)` together with metric-space Katz–Tao bounded-radius, open-ball,
scale-up, and co-Lipschitz pushforward stability bridges used for planar point–tube and dual line
incidence estimates.

## Main declarations

- `Metric.fuRenExp`: the Fu–Ren planar incidence exponent $(\max(2 d - 1, 2))^{-1}$ with
  positivity, piecewise closed forms on $d \le 3 / 2$ and $3 / 2 \le d$, and unit-interval bounds
  for $d \le 2$.
- `Metric.slopeLine`: the planar affine line
  $\{(x_0, x_1) \in \mathbb{R}^2 : x_1 = \ell_0 x_0 + \ell_1\}$ parametrized by slope-intercept
  coordinates $\ell = (\ell_0, \ell_1) \in \mathbb{R}^2$, with exact point-to-line distance
  `Metric.infDist_slopeLine_eq` and closed-thickening characterization
  `Metric.mem_cthickening_slopeLine_iff`.
- `Metric.slopeTubeIncidences`: the cardinality of incident point–line pairs
  $\{(p, \ell) \in P \times L : p \in \overline{N}_\eta(\ell)\}$, with basic cardinality,
  monotonicity, all-incident exactness, and singleton origin witness
  `Metric.slopeTubeIncidences_singleton_origin_eq_one`.
- `Metric.isKatzTaoSet_of_closedBall_le_of_subset_closedBall`,
  `Metric.isKatzTaoSet_of_ball_le_of_subset_closedBall`,
  `Metric.IsKatzTaoSet.image_of_antiLipschitz`,
  `Metric.IsKatzTaoSet.scale_up`,
  `Metric.IsKatzTaoSet.image_of_antiLipschitz_same_scale`: proved under standard Lean axioms,
  Katz–Tao bounded-radius,
  open-ball, scale-up, and co-Lipschitz pushforward bridges.
- `Metric.exists_planar_grid_isKatzTaoSet_and_slopeTubeIncidences`: planar $\eta$-grid
  construction inside $\overline{B}(0, 1)$ witnessing a Katz–Tao $(\eta, 2, 9)$-set with
  $I_\eta(G, G) \ge 4 m^3$.

## Source correspondence

- `\label{sec:fu_ren_incidence}`: `Metric.fuRenExp`, `Metric.slopeLine`,
  `Metric.slopeTubeIncidences`.
- `\label{def:fu_ren_slope_tube_incidences}`: `Metric.fuRenExp`, `Metric.fuRenExp_def`,
  `Metric.slopeLine`, `Metric.slopeLine_def`, `Metric.mem_slopeLine_iff`,
  `Metric.slopeTubeIncidences`, `Metric.slopeTubeIncidences_def`.
- `\label{lem:slope_line_distance_and_kt_bridges}`: `Metric.infDist_slopeLine_eq`,
  `Metric.mem_cthickening_slopeLine_iff`,
  `Metric.isKatzTaoSet_of_closedBall_le_of_subset_closedBall`,
  `Metric.isKatzTaoSet_of_ball_le_of_subset_closedBall`,
  `Metric.IsKatzTaoSet.image_of_antiLipschitz`,
  `Metric.IsKatzTaoSet.scale_up`,
  `Metric.IsKatzTaoSet.image_of_antiLipschitz_same_scale`.
- `\label{prop:fu_ren_base_and_sharpness}`:
  `Metric.slopeTubeIncidences_le_card_mul_card`,
  `Metric.slopeTubeIncidences_eq_card_mul_card_of_mem_slopeLine`,
  `Metric.slopeTubeIncidences_singleton_origin_eq_one`,
  `Metric.exists_planar_grid_isKatzTaoSet_and_slopeTubeIncidences`.
-/

@[expose] public section

open Set

namespace Metric

/-! ### Fu–Ren exponent and planar slope-intercept tube incidences -/

section PlanarSlopeLines

/-- The Fu–Ren planar incidence exponent $(\max(2d - 1, 2))^{-1}$ governing Katz–Tao
$(\eta, d, K)$-point and line configurations in $\mathbb{R}^2$. -/
noncomputable def fuRenExp (d : ℝ) : ℝ := (max (2 * d - 1) 2)⁻¹

/-- Definitional unfolding of `Metric.fuRenExp`. -/
lemma fuRenExp_def (d : ℝ) : fuRenExp d = (max (2 * d - 1) 2)⁻¹ := rfl

/-- `Metric.fuRenExp d` is strictly positive for all $d \in \mathbb{R}$. -/
@[simp, grind .]
lemma fuRenExp_pos (d : ℝ) : 0 < fuRenExp d :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_two (le_max_right _ _))

/-- `Metric.fuRenExp d` is nonnegative for all $d \in \mathbb{R}$. -/
lemma fuRenExp_nonneg (d : ℝ) : 0 ≤ fuRenExp d := (fuRenExp_pos d).le

/-- For $d \le 3 / 2$, `Metric.fuRenExp d = 1 / 2`. -/
lemma fuRenExp_of_le_three_halves {d : ℝ} (hd : d ≤ 3 / 2) : fuRenExp d = 1 / 2 := by
  rw [fuRenExp_def, max_eq_right (by linarith), one_div]

/-- For $3 / 2 \le d$, `Metric.fuRenExp d = (2 * d - 1)⁻¹`. -/
lemma fuRenExp_of_three_halves_le {d : ℝ} (hd : 3 / 2 ≤ d) : fuRenExp d = (2 * d - 1)⁻¹ := by
  rw [fuRenExp_def, max_eq_left (by linarith)]

/-- For all $d \in \mathbb{R}$, `Metric.fuRenExp d ≤ 1 / 2`. -/
lemma fuRenExp_le_half (d : ℝ) : fuRenExp d ≤ 1 / 2 := by
  rw [fuRenExp_def, one_div]; exact inv_anti₀ zero_lt_two (le_max_right _ _)

/-- For all $d \in \mathbb{R}$, `Metric.fuRenExp d < 1`. -/
lemma fuRenExp_lt_one (d : ℝ) : fuRenExp d < 1 := (fuRenExp_le_half d).trans_lt (by norm_num)

/-- For $d \le 2$, `1 / 3 ≤ Metric.fuRenExp d`. -/
lemma one_third_le_fuRenExp {d : ℝ} (hd : d ≤ 2) : 1 / 3 ≤ fuRenExp d := by
  rw [fuRenExp_def, one_div]
  exact inv_anti₀ (lt_of_lt_of_le zero_lt_two (le_max_right _ _))
    (max_le (by linarith) (by norm_num))

/-- At $d = 2$, `Metric.fuRenExp 2 = 1 / 3`. -/
@[simp]
lemma fuRenExp_two : fuRenExp 2 = 1 / 3 := by
  rw [fuRenExp_of_three_halves_le (by norm_num)]; norm_num

/-- The planar affine line $\{(x_0, x_1) \in \mathbb{R}^2 : x_1 = \ell_0 x_0 + \ell_1\}$
associated to slope-intercept parameters $\ell = (\ell_0, \ell_1) \in \mathbb{R}^2$. -/
def slopeLine (ℓ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 = ℓ 0 * x 0 + ℓ 1}

/-- Definitional unfolding of `Metric.slopeLine`. -/
lemma slopeLine_def (ℓ : EuclideanSpace ℝ (Fin 2)) :
    slopeLine ℓ = {x | x 1 = ℓ 0 * x 0 + ℓ 1} := rfl

/-- Pointwise membership characterization for `Metric.slopeLine`. -/
@[simp, grind =]
lemma mem_slopeLine_iff {ℓ x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ slopeLine ℓ ↔ x 1 = ℓ 0 * x 0 + ℓ 1 := Iff.rfl

private noncomputable def mkPlane (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma mkPlane_apply_zero (a b : ℝ) : mkPlane a b 0 = a := rfl

private lemma mkPlane_apply_one (a b : ℝ) : mkPlane a b 1 = b := rfl

private lemma norm_sq_plane (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_plane (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]; rfl

/-- Every slope-intercept line `Metric.slopeLine ℓ` is nonempty (containing $(0, \ell_1)$). -/
lemma slopeLine_nonempty (ℓ : EuclideanSpace ℝ (Fin 2)) : (slopeLine ℓ).Nonempty :=
  ⟨mkPlane 0 (ℓ 1), by simp [mem_slopeLine_iff, mkPlane_apply_zero, mkPlane_apply_one]⟩

/-- Every slope-intercept line `Metric.slopeLine ℓ` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
lemma isClosed_slopeLine (ℓ : EuclideanSpace ℝ (Fin 2)) : IsClosed (slopeLine ℓ) :=
  isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add continuous_const)

/-- Exact Euclidean distance from $x \in \mathbb{R}^2$ to `Metric.slopeLine ℓ`:
$\mathrm{dist}(x, \ell) = |x_1 - (\ell_0 x_0 + \ell_1)| / \sqrt{1 + \ell_0^2}$. -/
theorem infDist_slopeLine_eq (ℓ x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x (slopeLine ℓ) = |x 1 - (ℓ 0 * x 0 + ℓ 1)| / √(1 + ℓ 0 ^ 2) := by
  set D : ℝ := 1 + ℓ 0 ^ 2
  have hD_pos : 0 < D := by positivity
  have hsqrt_pos : 0 < √D := Real.sqrt_pos.mpr hD_pos
  set r : ℝ := x 1 - (ℓ 0 * x 0 + ℓ 1)
  refine le_antisymm ?_ ((Metric.le_infDist (slopeLine_nonempty ℓ)).mpr ?_)
  · set y : EuclideanSpace ℝ (Fin 2) := mkPlane (x 0 + ℓ 0 * r / D) (x 1 - r / D)
    have hy : y ∈ slopeLine ℓ := by
      rw [mem_slopeLine_iff, mkPlane_apply_zero, mkPlane_apply_one]
      have : D ≠ 0 := hD_pos.ne'; dsimp only [D, r]; field_simp; ring
    have hdist_sq : dist x y ^ 2 = (|r| / √D) ^ 2 := by
      rw [dist_sq_plane, mkPlane_apply_zero, mkPlane_apply_one, div_pow, sq_abs,
        Real.sq_sqrt hD_pos.le]
      have : D ≠ 0 := hD_pos.ne'; dsimp only [D]; field_simp; ring
    exact (Metric.infDist_le_dist_of_mem hy).trans_eq (by
      nlinarith [dist_nonneg (x := x) (y := y), div_nonneg (abs_nonneg r) hsqrt_pos.le])
  · intro y hy
    rw [mem_slopeLine_iff] at hy
    have hsq : r ^ 2 ≤ D * dist x y ^ 2 := by
      rw [dist_sq_plane, show r = (x 1 - y 1) - ℓ 0 * (x 0 - y 0) by linarith]
      dsimp only [D]; nlinarith [sq_nonneg (ℓ 0 * (x 1 - y 1) + (x 0 - y 0))]
    have hsq' : (|r| / √D) ^ 2 ≤ dist x y ^ 2 := by
      rw [div_pow, sq_abs, Real.sq_sqrt hD_pos.le, div_le_iff₀ hD_pos, mul_comm]; exact hsq
    nlinarith [dist_nonneg (x := x) (y := y), div_nonneg (abs_nonneg r) hsqrt_pos.le]

/-- For $\eta \ge 0$, $x$ belongs to the closed $\eta$-thickening of `Metric.slopeLine ℓ` if and
only if $|x_1 - (\ell_0 x_0 + \ell_1)| \le \eta \sqrt{1 + \ell_0^2}$. -/
theorem mem_cthickening_slopeLine_iff {η : ℝ} (hη : 0 ≤ η) {ℓ x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ Metric.cthickening η (slopeLine ℓ) ↔
      |x 1 - (ℓ 0 * x 0 + ℓ 1)| ≤ η * √(1 + ℓ 0 ^ 2) := by
  rw [TauCeti.mem_cthickening_iff_infDist_le (slopeLine_nonempty ℓ) hη,
    infDist_slopeLine_eq, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]

/-- Number of planar point–tube incidences
$\{(p, \ell) \in P \times L : p \in \overline{N}_\eta(\ell)\}$ for finite sets
$P, L \subset \mathbb{R}^2$ and thickness $\eta \in \mathbb{R}$. -/
noncomputable def slopeTubeIncidences (η : ℝ)
    (P L : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  @Finset.card _ (@Finset.filter _
    (fun pℓ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      pℓ.1 ∈ Metric.cthickening η (slopeLine pℓ.2))
    (Classical.decPred _) (P ×ˢ L))

/-- Definitional unfolding of `Metric.slopeTubeIncidences`. -/
lemma slopeTubeIncidences_def (η : ℝ) (P L : Finset (EuclideanSpace ℝ (Fin 2))) :
    slopeTubeIncidences η P L =
      @Finset.card _ (@Finset.filter _
        (fun pℓ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          pℓ.1 ∈ Metric.cthickening η (slopeLine pℓ.2))
        (Classical.decPred _) (P ×ˢ L)) := rfl

/-- Evaluating `Metric.slopeTubeIncidences` using any decidable predicate instance. -/
lemma slopeTubeIncidences_eq_card_filter (η : ℝ) (P L : Finset (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun pℓ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      pℓ.1 ∈ Metric.cthickening η (slopeLine pℓ.2)] :
    slopeTubeIncidences η P L =
      ((P ×ˢ L).filter (fun pℓ ↦ pℓ.1 ∈ Metric.cthickening η (slopeLine pℓ.2))).card := by
  rw [slopeTubeIncidences_def]; congr 1; ext pℓ; simp

/-- `Metric.slopeTubeIncidences` vanishes when the point set is empty. -/
@[simp, grind =]
lemma slopeTubeIncidences_empty_left (η : ℝ) (L : Finset (EuclideanSpace ℝ (Fin 2))) :
    slopeTubeIncidences η ∅ L = 0 := by
  classical
  simp [slopeTubeIncidences_eq_card_filter]

/-- `Metric.slopeTubeIncidences` vanishes when the line set is empty. -/
@[simp, grind =]
lemma slopeTubeIncidences_empty_right (η : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    slopeTubeIncidences η P ∅ = 0 := by
  classical
  simp [slopeTubeIncidences_eq_card_filter]

/-- Trivial upper bound: `Metric.slopeTubeIncidences η P L ≤ P.card * L.card`. -/
theorem slopeTubeIncidences_le_card_mul_card (η : ℝ) (P L : Finset (EuclideanSpace ℝ (Fin 2))) :
    slopeTubeIncidences η P L ≤ P.card * L.card := by
  classical
  rw [slopeTubeIncidences_eq_card_filter, ← Finset.card_product]; exact Finset.card_filter_le _ _

/-- Monotonicity of `Metric.slopeTubeIncidences` in thickness $\eta$ and subsets $P, L$. -/
theorem slopeTubeIncidences_mono {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    {P₁ P₂ L₁ L₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hP : P₁ ⊆ P₂) (hL : L₁ ⊆ L₂) :
    slopeTubeIncidences η₁ P₁ L₁ ≤ slopeTubeIncidences η₂ P₂ L₂ := by
  classical
  rw [slopeTubeIncidences_eq_card_filter, slopeTubeIncidences_eq_card_filter]
  refine Finset.card_le_card fun pℓ hpℓ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_product] at hpℓ ⊢
  exact ⟨⟨hP hpℓ.1.1, hL hpℓ.1.2⟩, Metric.cthickening_mono hη (slopeLine pℓ.2) hpℓ.2⟩

/-- Exact incidence count for an all-incident configuration: if $\eta \ge 0$ and every
$p \in P$ lies on `Metric.slopeLine ℓ` for every $\ell \in L$, then
`Metric.slopeTubeIncidences η P L = P.card * L.card`. -/
theorem slopeTubeIncidences_eq_card_mul_card_of_mem_slopeLine {η : ℝ} (hη : 0 ≤ η)
    {P L : Finset (EuclideanSpace ℝ (Fin 2))}
    (hmem : ∀ p ∈ P, ∀ ℓ ∈ L, p ∈ slopeLine ℓ) :
    slopeTubeIncidences η P L = P.card * L.card := by
  classical
  rw [slopeTubeIncidences_eq_card_filter, ← Finset.card_product]
  congr 1; rw [Finset.filter_eq_self]
  intro pℓ hpℓ; rw [Finset.mem_product] at hpℓ
  exact (Metric.cthickening_mono hη (slopeLine pℓ.2))
    (Metric.self_subset_cthickening (slopeLine pℓ.2) (hmem pℓ.1 hpℓ.1 pℓ.2 hpℓ.2))

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the origin $(0, 0)$ lies on the
horizontal line `Metric.slopeLine 0`, so `Metric.slopeTubeIncidences η {0} {0} = 1` for every
$\eta \ge 0$. -/
theorem slopeTubeIncidences_singleton_origin_eq_one {η : ℝ} (hη : 0 ≤ η) :
    slopeTubeIncidences η ({(0 : EuclideanSpace ℝ (Fin 2))} : Finset _)
      ({(0 : EuclideanSpace ℝ (Fin 2))} : Finset _) = 1 := by
  rw [slopeTubeIncidences_eq_card_mul_card_of_mem_slopeLine hη]
  · simp
  · intro p hp ℓ hℓ
    rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hℓ, mem_slopeLine_iff]
    simp

end PlanarSlopeLines

/-! ### standard Lean axioms Katz–Tao bounded-radius, open-ball, and co-Lipschitz bridges -/

section KatzTaoBridges

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- **Bounded-radius Katz–Tao characterization.** If a finite set $P \subseteq \overline{B}(c, R)$
satisfies $\#(P \cap \overline{B}(x, r)) \le C (r / \delta)^d$ for all $x \in X$ and
$\delta \le r \le 2 R$ (with $0 < \delta \le 2 R$, $0 \le d$, and $0 \le C$), then $P$ is a
Katz–Tao $(\delta, d, C)$-set across all scales $r \ge \delta$. -/
theorem isKatzTaoSet_of_closedBall_le_of_subset_closedBall {δ d C R : ℝ} {c : X} {P : Set X}
    (hfin : P.Finite) (hδ : 0 < δ) (hδR : δ ≤ 2 * R) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hsub : P ⊆ Metric.closedBall c R)
    (hbound : ∀ x : X, ∀ r : ℝ, δ ≤ r → r ≤ 2 * R →
      ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤ C * (r / δ) ^ d) :
    IsKatzTaoSet δ d C P := by
  refine ⟨hfin, fun x r hr ↦ ?_⟩
  by_cases hrR : r ≤ 2 * R
  · exact hbound x r hr hrR
  · push Not at hrR
    have hle : ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤
        ((P ∩ Metric.closedBall c (2 * R)).ncard : ℝ) := by
      exact_mod_cast ncard_le_ncard
        (inter_subset_left.trans (subset_inter Subset.rfl
          (hsub.trans (Metric.closedBall_subset_closedBall (by linarith)))))
        (hfin.subset inter_subset_left)
    exact (hle.trans (hbound c (2 * R) hδR le_rfl)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (hδ.le.trans hδR) hδ.le)
        (div_le_div_of_nonneg_right hrR.le hδ.le) hd) hC)

/-- **Open-ball bounded-radius Katz–Tao characterization.** If a finite set
$P \subseteq \overline{B}(c, R)$ satisfies $\#(P \cap B(x, r)) \le C (r / \delta)^d$ for all
$x \in X$ and $\delta \le r \le 2 R$ (with $0 < \delta \le R$, $0 \le d$, and $0 \le C$), then $P$
is a Katz–Tao $(\delta, d, C \cdot 2^d)$-set. -/
theorem isKatzTaoSet_of_ball_le_of_subset_closedBall {δ d C R : ℝ} {c : X} {P : Set X}
    (hfin : P.Finite) (hδ : 0 < δ) (hδR : δ ≤ R) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hsub : P ⊆ Metric.closedBall c R)
    (hbound : ∀ x : X, ∀ r : ℝ, δ ≤ r → r ≤ 2 * R →
      ((P ∩ Metric.ball x r).ncard : ℝ) ≤ C * (r / δ) ^ d) :
    IsKatzTaoSet δ d (C * 2 ^ d) P := by
  refine ⟨hfin, fun x r hr ↦ ?_⟩
  by_cases hrR : r ≤ R
  · have hle : ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤
        ((P ∩ Metric.ball x (2 * r)).ncard : ℝ) := by
      exact_mod_cast ncard_le_ncard
        (inter_subset_inter_right P (Metric.closedBall_subset_ball (by linarith)))
        (hfin.subset inter_subset_left)
    have h2 := hbound x (2 * r) (by linarith) (by linarith)
    rw [mul_div_assoc, Real.mul_rpow zero_le_two (div_nonneg (hδ.le.trans hr) hδ.le)] at h2
    linarith
  · push Not at hrR
    have hle : ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤
        ((P ∩ Metric.ball c (2 * R)).ncard : ℝ) := by
      exact_mod_cast ncard_le_ncard
        (inter_subset_left.trans (subset_inter Subset.rfl
          (hsub.trans (Metric.closedBall_subset_ball (by linarith)))))
        (hfin.subset inter_subset_left)
    have h2 := hbound c (2 * R) (by linarith) le_rfl
    rw [mul_div_assoc, Real.mul_rpow zero_le_two (div_nonneg (hδ.le.trans hδR) hδ.le)] at h2
    have hpow : (R / δ) ^ d ≤ (r / δ) ^ d := Real.rpow_le_rpow
      (div_nonneg (hδ.le.trans hδR) hδ.le) (div_le_div_of_nonneg_right hrR.le hδ.le) hd
    exact (hle.trans h2).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (by positivity))

/-- **Co-Lipschitz pushforward of Katz–Tao sets (rescaled bottom scale).** If $P$ is a Katz–Tao
$(\delta, d, K)$-set with $\delta > 0$, $0 \le K$, and $f : X \to Y$ satisfies
$c \cdot \mathrm{dist}(x, y) \le \mathrm{dist}(f(x), f(y))$ for all $x, y \in P$ ($c > 0$), then
$f(P)$ is a Katz–Tao $(c \delta, d, 2^d K)$-set. -/
theorem IsKatzTaoSet.image_of_antiLipschitz {δ d K c : ℝ} {P : Set X} {f : X → Y}
    (hP : IsKatzTaoSet δ d K P) (hδ : 0 < δ) (hK : 0 ≤ K) (hc : 0 < c)
    (hanti : ∀ x ∈ P, ∀ y ∈ P, c * dist x y ≤ dist (f x) (f y)) :
    IsKatzTaoSet (c * δ) d (2 ^ d * K) (f '' P) := by
  refine ⟨hP.finite.image f, fun y r hr ↦ ?_⟩
  have hr_nonneg : 0 ≤ r := (mul_pos hc hδ).le.trans hr
  by_cases hne : (f '' P ∩ Metric.closedBall y r).Nonempty
  · rcases hne with ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀B⟩
    have hsub : f '' P ∩ Metric.closedBall y r ⊆ f '' (P ∩ Metric.closedBall x₀ (2 * r / c)) := by
      rintro _ ⟨⟨x, hxP, rfl⟩, hxB⟩
      refine ⟨x, ⟨hxP, Metric.mem_closedBall.mpr ((le_div_iff₀ hc).mpr ?_)⟩, rfl⟩
      rw [mul_comm]
      exact (hanti x hxP x₀ hx₀).trans ((dist_triangle_right _ _ y).trans
        (by linarith [Metric.mem_closedBall.mp hxB, Metric.mem_closedBall.mp hx₀B]))
    have hle1 : ((f '' P ∩ Metric.closedBall y r).ncard : ℝ) ≤
        ((P ∩ Metric.closedBall x₀ (2 * r / c)).ncard : ℝ) := by
      exact_mod_cast (ncard_le_ncard hsub ((hP.finite.subset inter_subset_left).image f)).trans
        (ncard_image_le (hP.finite.subset inter_subset_left))
    have hrad : δ ≤ 2 * r / c := (le_div_iff₀ hc).mpr (by nlinarith)
    have hle2 := hP.ncard_inter_closedBall_le x₀ hrad
    have hratio : (2 * r / c) / δ = 2 * (r / (c * δ)) := by
      have : c ≠ 0 := hc.ne'; have : δ ≠ 0 := hδ.ne'; field_simp
    rw [hratio, Real.mul_rpow zero_le_two (div_nonneg hr_nonneg (mul_pos hc hδ).le)] at hle2
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hne, ncard_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two d) hK)
      (Real.rpow_nonneg (div_nonneg hr_nonneg (mul_pos hc hδ).le) d)

/-- Increasing the bottom scale of a Katz–Tao set from $\delta$ to $\delta' \ge \delta > 0$
multiplies the constant by $(\delta' / \delta)^d$. -/
theorem IsKatzTaoSet.scale_up {δ δ' d K : ℝ} {P : Set X} (hP : IsKatzTaoSet δ d K P)
    (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    IsKatzTaoSet δ' d ((δ' / δ) ^ d * K) P := by
  have hδ' : 0 < δ' := hδ.trans_le hδδ'
  refine ⟨hP.finite, fun x r hr ↦ ?_⟩
  have hle := hP.ncard_inter_closedBall_le x (hδδ'.trans hr)
  rw [show r / δ = (δ' / δ) * (r / δ') by have : δ' ≠ 0 := hδ'.ne'; field_simp,
    Real.mul_rpow (div_nonneg hδ'.le hδ.le) (div_nonneg (hδ'.le.trans hr) hδ'.le)] at hle
  linarith

/-- **Same-scale co-Lipschitz pushforward of Katz–Tao sets.** If $P$ is a Katz–Tao
$(\delta, d, K)$-set with $\delta > 0$, $0 \le K$, and $f : X \to Y$ satisfies
$c \cdot \mathrm{dist}(x, y) \le \mathrm{dist}(f(x), f(y))$ for all $x, y \in P$ ($c > 0$), then
at the same scale $\delta$, $f(P)$ is a Katz–Tao $(\delta, d, (2 \max(1, c^{-1}))^d K)$-set. -/
theorem IsKatzTaoSet.image_of_antiLipschitz_same_scale {δ d K c : ℝ} {P : Set X} {f : X → Y}
    (hP : IsKatzTaoSet δ d K P) (hδ : 0 < δ) (hK : 0 ≤ K) (hc : 0 < c)
    (hanti : ∀ x ∈ P, ∀ y ∈ P, c * dist x y ≤ dist (f x) (f y)) :
    IsKatzTaoSet δ d ((2 * max 1 c⁻¹) ^ d * K) (f '' P) := by
  set c' : ℝ := min 1 c
  have hc'_pos : 0 < c' := lt_min zero_lt_one hc
  have h1 := (hP.image_of_antiLipschitz hδ hK hc'_pos fun x hx y hy ↦
    (mul_le_mul_of_nonneg_right (min_le_right 1 c) dist_nonneg).trans (hanti x hx y hy)).scale_up
      (mul_pos hc'_pos hδ) (by nlinarith [min_le_left (1 : ℝ) c] : c' * δ ≤ δ)
  have hratio : δ / (c' * δ) = max 1 c⁻¹ := by
    rw [show δ / (c' * δ) = c'⁻¹ by have : δ ≠ 0 := hδ.ne'; field_simp]
    rcases le_total 1 c with h1c | hc1
    · rw [show c' = 1 from min_eq_left h1c, inv_one, max_eq_left (inv_le_one_of_one_le₀ h1c)]
    · rw [show c' = c from min_eq_right hc1, max_eq_right ((one_le_inv₀ hc).mpr hc1)]
  rwa [hratio, ← mul_assoc, ← Real.mul_rpow (by positivity) zero_le_two, mul_comm (max 1 c⁻¹)] at h1

end KatzTaoBridges

/-! ### Planar $\eta$-grid Katz–Tao and incidence lower bound -/

section PlanarGrid

private lemma one_le_sqrt_one_add_sq (t : ℝ) : 1 ≤ √(1 + t ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])

private lemma abs_le_of_sq_le {a r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 ≤ r ^ 2) : |a| ≤ r := by
  nlinarith [sq_abs a, abs_nonneg a]

private lemma norm_le_of_sq_le {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (h : x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2) : ‖x‖ ≤ r := by
  nlinarith [norm_sq_plane x, norm_nonneg x]

private lemma card_nat_grid_interval_le {η r : ℝ} (hη : 0 < η) (hr : η ≤ r) (x : ℝ)
    (S : Finset ℕ) (hS : ∀ k ∈ S, |(k : ℝ) * η - x| ≤ r) :
    (S.card : ℝ) ≤ 3 * (r / η) := by
  by_cases hne : S.Nonempty
  · let kmin : ℕ := S.min' hne; let kmax : ℕ := S.max' hne
    have hle_nat : kmin ≤ kmax := Finset.min'_le S kmax (Finset.max'_mem S hne)
    have hcard_le : S.card ≤ kmax - kmin + 1 := by
      have h1 := (Finset.card_le_card (show S ⊆ Finset.Icc kmin kmax from fun k hk ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩)).trans_eq
        (Nat.card_Icc kmin kmax)
      omega
    have hdiff : ((kmax : ℝ) - (kmin : ℝ)) * η ≤ 2 * r := by
      have htri : |(kmax : ℝ) * η - (kmin : ℝ) * η| ≤ 2 * r := by
        have h1 := abs_sub ((kmax : ℝ) * η - x) ((kmin : ℝ) * η - x)
        have h2 := add_le_add (hS kmax (Finset.max'_mem S hne)) (hS kmin (Finset.min'_mem S hne))
        have heq : (kmax : ℝ) * η - (kmin : ℝ) * η =
            ((kmax : ℝ) * η - x) - ((kmin : ℝ) * η - x) := by ring
        linarith [heq ▸ h1]
      rwa [← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hle_nat))
        hη.le)] at htri
    have hdiff_div : (kmax : ℝ) - (kmin : ℝ) ≤ 2 * (r / η) := by
      rw [mul_div_assoc', le_div_iff₀ hη]; exact hdiff
    have hcard_real : (S.card : ℝ) ≤ (kmax : ℝ) - (kmin : ℝ) + 1 :=
      (Nat.cast_le.mpr hcard_le).trans_eq (by rw [Nat.cast_add, Nat.cast_sub hle_nat, Nat.cast_one])
    linarith [(one_le_div hη).mpr hr]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (div_nonneg (hη.le.trans hr) hη.le)

/-- **Planar $\eta$-grid Katz–Tao and incidence lower bound.** For every integer $m \ge 1$, setting
$M = 2m$ and $\eta = (2M)^{-1} = (4m)^{-1}$, there exists a finite set
$G \subseteq \overline{B}(0, 1) \subset \mathbb{R}^2$ (the $M \times M$ lattice at spacing $\eta$)
with $\# G = M^2$, which is a Katz–Tao $(\eta, 2, 9)$-set and satisfies
$I_\eta(G, G) \ge 4 m^3$. -/
theorem exists_planar_grid_isKatzTaoSet_and_slopeTubeIncidences {m : ℕ} (hm : 0 < m) :
    let M : ℕ := 2 * m
    let η : ℝ := (2 * (M : ℝ))⁻¹
    ∃ G : Finset (EuclideanSpace ℝ (Fin 2)),
      G.card = M * M ∧
      (∀ p ∈ G, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Metric.IsKatzTaoSet η 2 9 (G : Set (EuclideanSpace ℝ (Fin 2))) ∧
      4 * m ^ 3 ≤ slopeTubeIncidences η G G := by
  classical
  intro M η
  have hM_pos : 0 < M := by omega
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hη_pos : 0 < η := by positivity
  let gridPt : ℕ × ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun ij ↦ mkPlane ((ij.1 : ℝ) * η) ((ij.2 : ℝ) * η)
  have hgrid_inj : Function.Injective gridPt := fun a b hab ↦ by
    have h0 := congrArg (fun v ↦ v 0) hab; have h1 := congrArg (fun v ↦ v 1) hab
    simp only [gridPt, mkPlane_apply_zero, mkPlane_apply_one] at h0 h1
    exact Prod.ext (Nat.cast_injective ((mul_left_inj' hη_pos.ne').mp h0))
      (Nat.cast_injective ((mul_left_inj' hη_pos.ne').mp h1))
  let G : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range M ×ˢ Finset.range M).image gridPt
  refine ⟨G, by rw [Finset.card_image_of_injective _ hgrid_inj, Finset.card_product,
    Finset.card_range], ?_, ?_, ?_⟩
  · intro p hp; rcases Finset.mem_image.mp hp with ⟨⟨i, j⟩, hij, rfl⟩
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    have hle_half : ∀ k ∈ Finset.range M, (k : ℝ) * η ≤ 1 / 2 := fun k hk ↦ by
      dsimp only [η]; rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith [show (k : ℝ) ≤ (M : ℝ) by exact_mod_cast (Finset.mem_range.mp hk).le]
    have hiη := hle_half i hi; have hjη := hle_half j hj
    rw [Metric.mem_closedBall, dist_zero_right]
    refine norm_le_of_sq_le zero_le_one ?_
    simp only [gridPt, mkPlane_apply_zero, mkPlane_apply_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg i) hη_pos.le, mul_nonneg (Nat.cast_nonneg j) hη_pos.le]
  · refine ⟨G.finite_toSet, fun x r hr ↦ ?_⟩
    set S₀ : Finset ℕ := (Finset.range M).filter (fun i ↦ |(i : ℝ) * η - x 0| ≤ r)
    set S₁ : Finset ℕ := (Finset.range M).filter (fun j ↦ |(j : ℝ) * η - x 1| ≤ r)
    have hsub : ((G : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall x r) ⊆
        ((S₀ ×ˢ S₁).image gridPt : Set (EuclideanSpace ℝ (Fin 2))) := by
      rintro p ⟨hpG, hpB⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hpG) with ⟨⟨i, j⟩, hij, rfl⟩
      rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
      have hsq : ((i : ℝ) * η - x 0) ^ 2 + ((j : ℝ) * η - x 1) ^ 2 ≤ r ^ 2 := by
        have h := dist_sq_plane (gridPt (i, j)) x
        simp only [gridPt, mkPlane_apply_zero, mkPlane_apply_one] at h
        rw [← h]; nlinarith [Metric.mem_closedBall.mp hpB,
          dist_nonneg (x := gridPt (i, j)) (y := x), hη_pos.le.trans hr]
      have h0 := abs_le_of_sq_le (hη_pos.le.trans hr)
        (by linarith [sq_nonneg ((j : ℝ) * η - x 1)] : ((i : ℝ) * η - x 0) ^ 2 ≤ r ^ 2)
      have h1 := abs_le_of_sq_le (hη_pos.le.trans hr)
        (by linarith [sq_nonneg ((i : ℝ) * η - x 0)] : ((j : ℝ) * η - x 1) ^ 2 ≤ r ^ 2)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hi, h0⟩, Finset.mem_filter.mpr ⟨hj, h1⟩⟩, rfl⟩)
    have hcard_le : ((G : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall x r).ncard ≤
        S₀.card * S₁.card := by
      have h1 := Set.ncard_le_ncard hsub ((S₀ ×ˢ S₁).image gridPt).finite_toSet
      rwa [Set.ncard_coe_finset, Finset.card_image_of_injective _ hgrid_inj,
        Finset.card_product] at h1
    have hS₀_le := card_nat_grid_interval_le hη_pos hr (x 0) S₀
      fun k hk ↦ (Finset.mem_filter.mp hk).2
    have hS₁_le := card_nat_grid_interval_le hη_pos hr (x 1) S₁
      fun k hk ↦ (Finset.mem_filter.mp hk).2
    have hr_nn : 0 ≤ r := hη_pos.le.trans hr
    calc (((G : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall x r).ncard : ℝ)
        ≤ (S₀.card : ℝ) * (S₁.card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (3 * (r / η)) * (3 * (r / η)) :=
          mul_le_mul hS₀_le hS₁_le (Nat.cast_nonneg _) (by positivity)
      _ = 9 * (r / η) ^ (2 : ℝ) := by norm_num; ring
  · rw [slopeTubeIncidences_eq_card_filter]
    let T : Finset (ℕ × ℕ × ℕ) := Finset.range M ×ˢ (Finset.range M ×ˢ Finset.range m)
    have hT_card : T.card = 4 * m ^ 3 := by
      simp only [T, Finset.card_product, Finset.card_range, M]; ring
    let emb : ℕ × ℕ × ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (gridPt (t.1, t.2.2 + (t.2.1 * t.1) / (2 * M)), gridPt (t.2.1, t.2.2))
    have hemb_inj : Function.Injective emb := fun ⟨i₁, a₁, b₁⟩ ⟨i₂, a₂, b₂⟩ huv ↦ by
      have h1 := hgrid_inj (congrArg Prod.fst huv); have h2 := hgrid_inj (congrArg Prod.snd huv)
      exact Prod.ext (congrArg Prod.fst h1 : i₁ = i₂)
        (Prod.ext (congrArg Prod.fst h2 : a₁ = a₂) (congrArg Prod.snd h2 : b₁ = b₂))
    rw [← hT_card, ← Finset.card_image_of_injective T hemb_inj]
    refine Finset.card_le_card fun q hq ↦ ?_
    rcases Finset.mem_image.mp hq with ⟨⟨i, a, b⟩, ht, rfl⟩
    rcases Finset.mem_product.mp ht with ⟨hi, hab⟩; rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    have hi_lt : i < M := Finset.mem_range.mp hi
    have ha_lt : a < M := Finset.mem_range.mp ha
    have hb_lt : b < m := Finset.mem_range.mp hb
    have hdiv_lt : (a * i) / (2 * M) < m := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have hmul : a * i < M * M := Nat.mul_lt_mul_of_lt_of_lt ha_lt hi_lt
      have hMM : M * M = m * (2 * M) := by dsimp only [M]; ring
      omega
    have hj_lt : b + (a * i) / (2 * M) < M := by
      have : b + (a * i) / (2 * M) < m + m := Nat.add_lt_add hb_lt hdiv_lt
      simpa [M, two_mul] using this
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_image.mpr ⟨(i, b + (a * i) / (2 * M)),
        Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr hj_lt⟩, rfl⟩,
      Finset.mem_image.mpr ⟨(a, b),
        Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr (by dsimp only [M]; omega)⟩, rfl⟩⟩, ?_⟩
    rw [mem_cthickening_slopeLine_iff hη_pos.le]
    simp only [emb, gridPt, mkPlane_apply_zero, mkPlane_apply_one]
    have hrem : (a * i : ℝ) =
        ((a * i) / (2 * M) : ℕ) * (2 * (M : ℝ)) + ((a * i) % (2 * M) : ℕ) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod (a * i) (2 * M)).symm
      push_cast at hcast; linarith
    have hres : ((b + (a * i) / (2 * M) : ℕ) : ℝ) * η -
        ((a : ℝ) * η * ((i : ℝ) * η) + (b : ℝ) * η) =
        -((((a * i) % (2 * M) : ℕ) : ℝ) * η * η) := by
      have h2M_η : (2 * (M : ℝ)) * η = 1 := mul_inv_cancel₀ (by positivity)
      push_cast; rw [show (a : ℝ) * η * ((i : ℝ) * η) = (a * i : ℝ) * (η * η) by ring, hrem]
      linear_combination ((a * i) / (2 * M) : ℕ) * η * (-h2M_η)
    rw [hres, abs_neg, abs_of_nonneg (by positivity)]
    have hrem_η : (((a * i) % (2 * M) : ℕ) : ℝ) * η ≤ 1 := by
      dsimp only [η]; rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast (Nat.mod_lt (a * i) (by omega : 0 < 2 * M)).le
    exact (mul_le_mul_of_nonneg_right hrem_η hη_pos.le).trans (by
      simpa only [one_mul, mul_one] using mul_le_mul_of_nonneg_left (one_le_sqrt_one_add_sq _)
        hη_pos.le)

end PlanarGrid

end Metric
