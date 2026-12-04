module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Hilbert Cone Separation and Half-Space Inclusion for Open Balls and Half-Spaces

Foundational geometry of affine half-spaces in a real Hilbert space $F$, exact infimum formulas for
continuous linear functionals over open and closed balls and negative half-spaces, and the
Dubovitskii–Milyutin separation and inclusion characterization for finite intersections of open
balls and open half-spaces contained in a closed half-space.

## Main declarations

* **Half-spaces**: `PaperLib.InnerProductSpace.closedPosHalfSpace`,
  `PaperLib.InnerProductSpace.closedNegHalfSpace`, `PaperLib.InnerProductSpace.openNegHalfSpace`,
  together with `_def`, `@[simp, grind =] mem_*_iff`, topological closedness/openness (`isClosed_*`,
  `isOpen_openNegHalfSpace`), convexity (`convex_*`), nonemptiness
  (`openNegHalfSpace_nonempty`), and closure (`closure_openNegHalfSpace`).
* **Infima over open and closed balls**: `PaperLib.InnerProductSpace.bddBelow_inner_ball`,
  `PaperLib.InnerProductSpace.sInf_inner_ball`,
  `PaperLib.InnerProductSpace.bddBelow_inner_closedBall`, and
  `PaperLib.InnerProductSpace.sInf_inner_closedBall`.
* **Infima over negative half-spaces**: `PaperLib.InnerProductSpace.sInf_inner_closedNegHalfSpace`,
  `PaperLib.InnerProductSpace.sInf_inner_openNegHalfSpace`, and
  `PaperLib.InnerProductSpace.exists_nonneg_smul_of_bddBelow_inner_openNegHalfSpace`.
* **Dubovitskii–Milyutin half-space inclusion**:
  `PaperLib.InnerProductSpace.nonempty_inter_subset_closedPosHalfSpace_ne_univ_iff` and
  `PaperLib.InnerProductSpace.subset_closedPosHalfSpace_of_inter_balls_halfSpaces_iff`.
* **Sharpness counterexamples on `EuclideanSpace ℝ (Fin 2)`**:
  `PaperLib.InnerProductSpace.not_subset_closedPosHalfSpace_iff_without_nonempty` (alongside an
  internal positive inclusion example).

## References

* A. Ya. Dubovitskii and A. A. Milyutin, *Extremum problems in the presence of restrictions*,
  USSR Comput. Math. Math. Phys. 5 (1965), no. 3, 1–80.
* C. Zălinescu, *Convex Analysis in General Vector Spaces*, World Scientific, 2002.
* C. D. Aliprantis and R. Tourky, *Cones and Duality*, Graduate Studies in Mathematics 84,
  American Mathematical Society, 2007.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.InnerProductSpace

section HalfSpaces

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Closed positive half-space $\{g \in F \mid \rho \le \langle f, g \rangle\}$. -/
@[expose] def closedPosHalfSpace (f : F) (ρ : ℝ) : Set F :=
  {g : F | ρ ≤ ⟪f, g⟫_ℝ}

/-- Definitional unfolding lemma for `closedPosHalfSpace`. -/
theorem closedPosHalfSpace_def (f : F) (ρ : ℝ) :
    closedPosHalfSpace f ρ = {g : F | ρ ≤ ⟪f, g⟫_ℝ} :=
  rfl

/-- Membership characterization for `closedPosHalfSpace`. -/
@[simp, grind =]
theorem mem_closedPosHalfSpace_iff {f g : F} {ρ : ℝ} :
    g ∈ closedPosHalfSpace f ρ ↔ ρ ≤ ⟪f, g⟫_ℝ :=
  Iff.rfl

/-- Closed negative half-space $\{g \in F \mid \langle f, g \rangle \le \rho\}$. -/
@[expose] def closedNegHalfSpace (f : F) (ρ : ℝ) : Set F :=
  {g : F | ⟪f, g⟫_ℝ ≤ ρ}

/-- Definitional unfolding lemma for `closedNegHalfSpace`. -/
theorem closedNegHalfSpace_def (f : F) (ρ : ℝ) :
    closedNegHalfSpace f ρ = {g : F | ⟪f, g⟫_ℝ ≤ ρ} :=
  rfl

/-- Membership characterization for `closedNegHalfSpace`. -/
@[simp, grind =]
theorem mem_closedNegHalfSpace_iff {f g : F} {ρ : ℝ} :
    g ∈ closedNegHalfSpace f ρ ↔ ⟪f, g⟫_ℝ ≤ ρ :=
  Iff.rfl

/-- Open negative half-space $\{g \in F \mid \langle f, g \rangle < \rho\}$. -/
@[expose] def openNegHalfSpace (f : F) (ρ : ℝ) : Set F :=
  {g : F | ⟪f, g⟫_ℝ < ρ}

/-- Definitional unfolding lemma for `openNegHalfSpace`. -/
theorem openNegHalfSpace_def (f : F) (ρ : ℝ) :
    openNegHalfSpace f ρ = {g : F | ⟪f, g⟫_ℝ < ρ} :=
  rfl

/-- Membership characterization for `openNegHalfSpace`. -/
@[simp, grind =]
theorem mem_openNegHalfSpace_iff {f g : F} {ρ : ℝ} :
    g ∈ openNegHalfSpace f ρ ↔ ⟪f, g⟫_ℝ < ρ :=
  Iff.rfl

/-- The complement of `closedPosHalfSpace f ρ` is `openNegHalfSpace f ρ`. -/
theorem compl_closedPosHalfSpace (f : F) (ρ : ℝ) :
    (closedPosHalfSpace f ρ)ᶜ = openNegHalfSpace f ρ := by
  ext g
  simp only [Set.mem_compl_iff, mem_closedPosHalfSpace_iff, mem_openNegHalfSpace_iff, not_le]

/-- Every closed positive half-space is closed. -/
theorem isClosed_closedPosHalfSpace (f : F) (ρ : ℝ) : IsClosed (closedPosHalfSpace f ρ) :=
  (isClosed_Ici (a := ρ)).preimage (continuous_const.inner continuous_id)

/-- Every closed negative half-space is closed. -/
theorem isClosed_closedNegHalfSpace (f : F) (ρ : ℝ) : IsClosed (closedNegHalfSpace f ρ) :=
  (isClosed_Iic (a := ρ)).preimage (continuous_const.inner continuous_id)

/-- Every open negative half-space is open. -/
theorem isOpen_openNegHalfSpace (f : F) (ρ : ℝ) : IsOpen (openNegHalfSpace f ρ) :=
  (isOpen_Iio (a := ρ)).preimage (continuous_const.inner continuous_id)

/-- Every closed positive half-space is convex. -/
theorem convex_closedPosHalfSpace (f : F) (ρ : ℝ) : Convex ℝ (closedPosHalfSpace f ρ) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [mem_closedPosHalfSpace_iff, inner_add_right, real_inner_smul_right] at hx hy ⊢
  have hρ : a * ρ + b * ρ = ρ := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha.le, mul_le_mul_of_nonneg_left hy hb.le]

/-- Every closed negative half-space is convex. -/
theorem convex_closedNegHalfSpace (f : F) (ρ : ℝ) : Convex ℝ (closedNegHalfSpace f ρ) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [mem_closedNegHalfSpace_iff, inner_add_right, real_inner_smul_right] at hx hy ⊢
  have hρ : a * ρ + b * ρ = ρ := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha.le, mul_le_mul_of_nonneg_left hy hb.le]

/-- Every open negative half-space is convex. -/
theorem convex_openNegHalfSpace (f : F) (ρ : ℝ) : Convex ℝ (openNegHalfSpace f ρ) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [mem_openNegHalfSpace_iff, inner_add_right, real_inner_smul_right] at hx hy ⊢
  have hρ : a * ρ + b * ρ = ρ := by rw [← add_mul, hab, one_mul]
  linarith [mul_lt_mul_of_pos_left hx ha, mul_lt_mul_of_pos_left hy hb]

/-- When `f ≠ 0`, the open negative half-space `openNegHalfSpace f ρ` is nonempty. -/
theorem openNegHalfSpace_nonempty (f : F) (ρ : ℝ) (hf : f ≠ 0) :
    (openNegHalfSpace f ρ).Nonempty := by
  refine ⟨((ρ - 1) / ‖f‖ ^ 2) • f, ?_⟩
  have hfnorm : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
  rw [mem_openNegHalfSpace_iff, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hfnorm]
  linarith

/-- `closedPosHalfSpace f ρ ≠ Set.univ` holds iff `openNegHalfSpace f ρ` is nonempty. -/
theorem closedPosHalfSpace_ne_univ_iff_nonempty_openNegHalfSpace (f : F) (ρ : ℝ) :
    closedPosHalfSpace f ρ ≠ Set.univ ↔ (openNegHalfSpace f ρ).Nonempty := by
  rw [Set.ne_univ_iff_exists_notMem]
  simp only [mem_closedPosHalfSpace_iff, not_le, mem_openNegHalfSpace_iff, Set.Nonempty]

/-- When `f ≠ 0`, the closure of `openNegHalfSpace f ρ` equals `closedNegHalfSpace f ρ`. -/
theorem closure_openNegHalfSpace (f : F) (ρ : ℝ) (hf : f ≠ 0) :
    closure (openNegHalfSpace f ρ) = closedNegHalfSpace f ρ := by
  refine subset_antisymm
    (closure_minimal (fun _ hg ↦ le_of_lt (mem_openNegHalfSpace_iff.mp hg))
      (isClosed_closedNegHalfSpace f ρ)) ?_
  intro g hg
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  refine ⟨g - (ε / (2 * ‖f‖)) • f, ?_, ?_⟩
  · rw [mem_openNegHalfSpace_iff, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hmul : (ε / (2 * ‖f‖)) * ‖f‖ ^ 2 = ε * ‖f‖ / 2 := by
      rw [sq, ← mul_assoc, div_mul_eq_mul_div, mul_div_mul_right _ _ hfnorm.ne']
      ring
    have hpos : 0 < ε * ‖f‖ / 2 := by positivity
    linarith [mem_closedNegHalfSpace_iff.mp hg]
  · rw [dist_comm, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg
      (by positivity), div_mul_eq_mul_div, mul_div_mul_right _ _ hfnorm.ne']
    linarith

end HalfSpaces

section BallInfima

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma inner_ball_lowerBound (g c : F) (r : ℝ) :
    ⟪g, c⟫_ℝ - r * ‖g‖ ∈ lowerBounds ((fun w : F ↦ ⟪g, w⟫_ℝ) '' Metric.ball c r) := by
  rintro y ⟨w, hw, rfl⟩
  have hdist : ‖c - w‖ ≤ r := by
    rw [← dist_eq_norm, dist_comm]
    exact le_of_lt (Metric.mem_ball.mp hw)
  have hcs : ⟪g, c⟫_ℝ - ⟪g, w⟫_ℝ ≤ ‖g‖ * ‖c - w‖ := by
    rw [← inner_sub_right]
    exact real_inner_le_norm g (c - w)
  have hmul : ‖g‖ * ‖c - w‖ ≤ r * ‖g‖ := by
    rw [mul_comm r ‖g‖]
    exact mul_le_mul_of_nonneg_left hdist (norm_nonneg g)
  linarith

/-- Lower boundedness of `w ↦ ⟪g, w⟫_ℝ` on any open ball `Metric.ball c r`. -/
theorem bddBelow_inner_ball (g c : F) (r : ℝ) :
    BddBelow ((fun w : F ↦ ⟪g, w⟫_ℝ) '' Metric.ball c r) :=
  ⟨⟪g, c⟫_ℝ - r * ‖g‖, inner_ball_lowerBound g c r⟩

/-- Infimum of `w ↦ ⟪g, w⟫_ℝ` over an open ball `Metric.ball c r` (`0 < r`). -/
theorem sInf_inner_ball (g c : F) (r : ℝ) (hr : 0 < r) :
    sInf ((fun w : F ↦ ⟪g, w⟫_ℝ) '' Metric.ball c r) = ⟪g, c⟫_ℝ - r * ‖g‖ := by
  by_cases hg : g = 0
  · subst hg
    have himg : ((fun w : F ↦ ⟪(0 : F), w⟫_ℝ) '' Metric.ball c r) = {0} := by
      ext y
      simp only [inner_zero_left, Set.mem_image, Metric.mem_ball, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨c, by simpa using hr, h.symm⟩⟩
    rw [himg, csInf_singleton]
    simp
  · have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg
    refine le_antisymm ?_ (le_csInf ⟨⟪g, c⟫_ℝ, ⟨c, Metric.mem_ball_self hr, rfl⟩⟩
      (inner_ball_lowerBound g c r))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := max (r / 2) (r - ε / (2 * ‖g‖))
    have ht_lt : t < r := max_lt (by linarith) (sub_lt_self r (by positivity))
    have ht_ge : r - ε / (2 * ‖g‖) ≤ t := le_max_right _ _
    set w : F := c - (t / ‖g‖) • g
    have hw_ball : w ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hgnorm.ne']
      exact ht_lt
    have hcs : sInf ((fun w : F ↦ ⟪g, w⟫_ℝ) '' Metric.ball c r) ≤ ⟪g, w⟫_ℝ :=
      csInf_le (bddBelow_inner_ball g c r) ⟨w, hw_ball, rfl⟩
    have hval : ⟪g, w⟫_ℝ = ⟪g, c⟫_ℝ - t * ‖g‖ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ hgnorm.ne']
    have hmul : (r - ε / (2 * ‖g‖)) * ‖g‖ ≤ t * ‖g‖ :=
      mul_le_mul_of_nonneg_right ht_ge hgnorm.le
    have hsimp : (r - ε / (2 * ‖g‖)) * ‖g‖ = r * ‖g‖ - ε / 2 := by
      rw [sub_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hgnorm.ne']
    linarith

private lemma inner_closedBall_lowerBound (g c : F) (r : ℝ) :
    ⟪g, c⟫_ℝ - r * ‖g‖ ∈ lowerBounds ((fun w : F ↦ ⟪g, w⟫_ℝ) '' Metric.closedBall c r) := by
  rintro y ⟨w, hw, rfl⟩
  have hdist : ‖c - w‖ ≤ r := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_closedBall.mp hw
  have hcs : ⟪g, c⟫_ℝ - ⟪g, w⟫_ℝ ≤ ‖g‖ * ‖c - w‖ := by
    rw [← inner_sub_right]
    exact real_inner_le_norm g (c - w)
  have hmul : ‖g‖ * ‖c - w‖ ≤ r * ‖g‖ := by
    rw [mul_comm r ‖g‖]
    exact mul_le_mul_of_nonneg_left hdist (norm_nonneg g)
  linarith

/-- Lower boundedness of `w ↦ ⟪g, w⟫_ℝ` on any closed ball `Metric.closedBall c r`. -/
theorem bddBelow_inner_closedBall (g c : F) (r : ℝ) :
    BddBelow ((fun w : F ↦ ⟪g, w⟫_ℝ) '' Metric.closedBall c r) :=
  ⟨⟪g, c⟫_ℝ - r * ‖g‖, inner_closedBall_lowerBound g c r⟩

/-- Infimum of `w ↦ ⟪g, w⟫_ℝ` over a closed ball `Metric.closedBall c r` (`0 ≤ r`). -/
theorem sInf_inner_closedBall (g c : F) (r : ℝ) (hr : 0 ≤ r) :
    sInf ((fun w : F ↦ ⟪g, w⟫_ℝ) '' Metric.closedBall c r) = ⟪g, c⟫_ℝ - r * ‖g‖ := by
  by_cases hg : g = 0
  · subst hg
    have himg : ((fun w : F ↦ ⟪(0 : F), w⟫_ℝ) '' Metric.closedBall c r) = {0} := by
      ext y
      simp only [inner_zero_left, Set.mem_image, Metric.mem_closedBall, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨c, by simpa using hr, h.symm⟩⟩
    rw [himg, csInf_singleton]
    simp
  · have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg
    refine le_antisymm ?_ (le_csInf ⟨⟪g, c⟫_ℝ, ⟨c, Metric.mem_closedBall_self hr, rfl⟩⟩
      (inner_closedBall_lowerBound g c r))
    set w : F := c - (r / ‖g‖) • g
    have hw_ball : w ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hgnorm.ne']
    have hcs : sInf ((fun w : F ↦ ⟪g, w⟫_ℝ) '' Metric.closedBall c r) ≤ ⟪g, w⟫_ℝ :=
      csInf_le (bddBelow_inner_closedBall g c r) ⟨w, hw_ball, rfl⟩
    have hval : ⟪g, w⟫_ℝ = ⟪g, c⟫_ℝ - r * ‖g‖ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ hgnorm.ne']
    linarith

end BallInfima

section HalfSpaceInfima

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Infimum of `w ↦ ⟪(-ξ) • v, w⟫_ℝ` over `closedNegHalfSpace v ρ` for `v ≠ 0` and `0 ≤ ξ`. -/
theorem sInf_inner_closedNegHalfSpace {g v : F} (hv : v ≠ 0) (ρ : ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hg : g = (-ξ) • v) :
    sInf ((fun w : F ↦ ⟪g, w⟫_ℝ) '' closedNegHalfSpace v ρ) = -ξ * ρ := by
  subst hg
  have hvnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hlb : -ξ * ρ ∈ lowerBounds ((fun w : F ↦ ⟪(-ξ) • v, w⟫_ℝ) '' closedNegHalfSpace v ρ) := by
    rintro y ⟨w, hw, rfl⟩
    dsimp only
    rw [real_inner_smul_left]
    have hw' : ⟪v, w⟫_ℝ ≤ ρ := mem_closedNegHalfSpace_iff.mp hw
    linarith [mul_le_mul_of_nonneg_left hw' hξ]
  have hw0 : (ρ / ‖v‖ ^ 2) • v ∈ closedNegHalfSpace v ρ := by
    rw [mem_closedNegHalfSpace_iff, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hvnorm]
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨_, hw0, rfl⟩⟩ hlb)
  have hval : ⟪(-ξ) • v, (ρ / ‖v‖ ^ 2) • v⟫_ℝ = -ξ * ρ := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hvnorm]
  rw [← hval]
  exact csInf_le ⟨-ξ * ρ, hlb⟩ ⟨_, hw0, rfl⟩

/-- Infimum of `w ↦ ⟪(-ξ) • v, w⟫_ℝ` over `openNegHalfSpace v ρ` for `v ≠ 0` and `0 ≤ ξ`. -/
theorem sInf_inner_openNegHalfSpace {g v : F} (hv : v ≠ 0) (ρ : ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hg : g = (-ξ) • v) :
    sInf ((fun w : F ↦ ⟪g, w⟫_ℝ) '' openNegHalfSpace v ρ) = -ξ * ρ := by
  subst hg
  have hvnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hlb : -ξ * ρ ∈ lowerBounds ((fun w : F ↦ ⟪(-ξ) • v, w⟫_ℝ) '' openNegHalfSpace v ρ) := by
    rintro y ⟨w, hw, rfl⟩
    dsimp only
    rw [real_inner_smul_left]
    have hw' : ⟪v, w⟫_ℝ < ρ := mem_openNegHalfSpace_iff.mp hw
    linarith [mul_le_mul_of_nonneg_left hw'.le hξ]
  obtain ⟨z₀, hz₀⟩ := openNegHalfSpace_nonempty v ρ hv
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨z₀, hz₀, rfl⟩⟩ hlb)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have hcs : sInf ((fun w : F ↦ ⟪(-(0 : ℝ)) • v, w⟫_ℝ) '' openNegHalfSpace v ρ) ≤
        ⟪(-(0 : ℝ)) • v, z₀⟫_ℝ :=
      csInf_le ⟨-(0 : ℝ) * ρ, hlb⟩ ⟨z₀, hz₀, rfl⟩
    simp only [neg_zero, zero_smul, inner_zero_left, zero_mul, zero_add] at hcs ⊢
    linarith
  · have hξ_pos : 0 < ξ := lt_of_le_of_ne hξ (Ne.symm hξ0)
    set τ : ℝ := ε / (2 * ξ * ‖v‖ ^ 2)
    have hτ_pos : 0 < τ := by positivity
    set w : F := (ρ / ‖v‖ ^ 2 - τ) • v
    have hw_mem : w ∈ openNegHalfSpace v ρ := by
      rw [mem_openNegHalfSpace_iff, real_inner_smul_right, real_inner_self_eq_norm_sq, sub_mul,
        div_mul_cancel₀ _ hvnorm.ne']
      linarith [mul_pos hτ_pos hvnorm]
    have hcs : sInf ((fun w : F ↦ ⟪(-ξ) • v, w⟫_ℝ) '' openNegHalfSpace v ρ) ≤
        ⟪(-ξ) • v, w⟫_ℝ :=
      csInf_le ⟨-ξ * ρ, hlb⟩ ⟨w, hw_mem, rfl⟩
    have hval : ⟪(-ξ) • v, w⟫_ℝ = -ξ * ρ + ε / 2 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, sub_mul,
        div_mul_cancel₀ _ hvnorm.ne']
      have hτ_mul : ξ * (τ * ‖v‖ ^ 2) = ε / 2 := by
        dsimp [τ]
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hvnorm.ne',
          ← mul_div_assoc, mul_comm ξ ε, mul_div_mul_right _ _ hξ_pos.ne']
      linarith
    linarith

/-- Conical representation and infimum formulas for a linear functional bounded below on an open
negative half-space `openNegHalfSpace v ρ` with `v ≠ 0`. -/
theorem exists_nonneg_smul_of_bddBelow_inner_openNegHalfSpace (g v : F) (hv : v ≠ 0) (ρ : ℝ)
    (hbdd : BddBelow ((fun w : F ↦ ⟪g, w⟫_ℝ) '' openNegHalfSpace v ρ)) :
    ∃ ξ : ℝ, 0 ≤ ξ ∧ g = (-ξ) • v ∧
      sInf ((fun w : F ↦ ⟪g, w⟫_ℝ) '' closedNegHalfSpace v ρ) = -ξ * ρ ∧
      sInf ((fun w : F ↦ ⟪g, w⟫_ℝ) '' openNegHalfSpace v ρ) = -ξ * ρ := by
  obtain ⟨M, hM⟩ := hbdd
  have hvnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  set ξ : ℝ := -⟪g, v⟫_ℝ / ‖v‖ ^ 2
  set u : F := g - (-ξ) • v
  have hgv : ⟪g, v⟫_ℝ = -ξ * ‖v‖ ^ 2 := by
    dsimp [ξ]
    rw [neg_div, neg_neg, div_mul_cancel₀ _ hvnorm.ne']
  have huv : ⟪u, v⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hgv]
    ring
  have hvu : ⟪v, u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact huv
  have hgu : ⟪g, u⟫_ℝ = ‖u‖ ^ 2 := by
    have hg_eq : g = u + (-ξ) • v := by simp [u]
    rw [hg_eq, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hvu]
    ring
  have hξ_nonneg : 0 ≤ ξ := by
    by_contra hlt
    push Not at hlt
    have hneg : 0 < -(ξ * ‖v‖ ^ 2) := neg_pos.mpr (mul_neg_of_neg_of_pos hlt hvnorm)
    set τ : ℝ := (|M - (-ξ * ρ)| + 1) / (-(ξ * ‖v‖ ^ 2))
    have hτ_pos : 0 < τ := by positivity
    set w : F := (ρ / ‖v‖ ^ 2 - τ) • v
    have hw_mem : w ∈ openNegHalfSpace v ρ := by
      rw [mem_openNegHalfSpace_iff, real_inner_smul_right, real_inner_self_eq_norm_sq, sub_mul,
        div_mul_cancel₀ _ hvnorm.ne']
      linarith [mul_pos hτ_pos hvnorm]
    have hM_le : M ≤ ⟪g, w⟫_ℝ := hM ⟨w, hw_mem, rfl⟩
    have hval : ⟪g, w⟫_ℝ = -ξ * ρ + τ * (ξ * ‖v‖ ^ 2) := by
      rw [real_inner_smul_right, hgv, sub_mul]
      have h1 : ρ / ‖v‖ ^ 2 * (-ξ * ‖v‖ ^ 2) = -ξ * ρ := by
        rw [mul_comm (-ξ) (‖v‖ ^ 2), ← mul_assoc, div_mul_cancel₀ _ hvnorm.ne']
        ring
      linarith
    have hτ_mul : τ * (-(ξ * ‖v‖ ^ 2)) = |M - (-ξ * ρ)| + 1 :=
      div_mul_cancel₀ _ hneg.ne'
    linarith [neg_abs_le (M - (-ξ * ρ))]
  have hu_zero : u = 0 := by
    by_contra hu_ne
    have hunorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    set c₀ : ℝ := -ξ * (ρ - ‖v‖ ^ 2)
    set τ : ℝ := (|M - c₀| + 1) / ‖u‖ ^ 2
    set w : F := (ρ / ‖v‖ ^ 2 - 1) • v - τ • u
    have hw_mem : w ∈ openNegHalfSpace v ρ := by
      rw [mem_openNegHalfSpace_iff, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hvu, mul_zero, sub_zero, sub_mul,
        div_mul_cancel₀ _ hvnorm.ne']
      linarith
    have hM_le : M ≤ ⟪g, w⟫_ℝ := hM ⟨w, hw_mem, rfl⟩
    have hval : ⟪g, w⟫_ℝ = c₀ - τ * ‖u‖ ^ 2 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hgv, hgu, sub_mul]
      have h1 : ρ / ‖v‖ ^ 2 * (-ξ * ‖v‖ ^ 2) = -ξ * ρ := by
        rw [mul_comm (-ξ) (‖v‖ ^ 2), ← mul_assoc, div_mul_cancel₀ _ hvnorm.ne']
        ring
      dsimp [c₀]
      linarith
    have hτ_mul : τ * ‖u‖ ^ 2 = |M - c₀| + 1 :=
      div_mul_cancel₀ _ hunorm.ne'
    linarith [neg_abs_le (M - c₀)]
  have hg_eq : g = (-ξ) • v := sub_eq_zero.mp hu_zero
  exact ⟨ξ, hξ_nonneg, hg_eq,
    sInf_inner_closedNegHalfSpace hv ρ hξ_nonneg hg_eq,
    sInf_inner_openNegHalfSpace hv ρ hξ_nonneg hg_eq⟩

end HalfSpaceInfima

section DubovitskiiMilyutin

private lemma subset_closedPosHalfSpace_of_exists_cert
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {J_B J_H : ℕ} (c : Fin J_B → F) (r : Fin J_B → ℝ)
    (v : Fin J_H → F) (ρ : Fin J_H → ℝ) (h : F) (α : ℝ)
    (hcert : ∃ (g : Fin J_B → F) (ξ : Fin J_H → ℝ),
      (∀ j, g j ∈ Submodule.span ℝ ({h} ∪ Set.range c ∪ Set.range v)) ∧
      (∀ j, 0 ≤ ξ j) ∧
      0 ≤ -α + (∑ j, ⟪g j, c j⟫_ℝ) - (∑ j, ξ j * ρ j) - (∑ j, r j * ‖g j‖) ∧
      -h + (∑ j, g j) - (∑ j, ξ j • v j) = 0) :
    (⋂ j : Fin J_B, Metric.ball (c j) (r j)) ∩
      (⋂ j : Fin J_H, openNegHalfSpace (v j) (ρ j)) ⊆ closedPosHalfSpace h α := by
  rintro w ⟨hwB, hwH⟩
  rw [mem_closedPosHalfSpace_iff]
  rcases hcert with ⟨g, ξ, -, hξ, hineq, heq⟩
  have hh : h = (∑ j, g j) - (∑ j, ξ j • v j) := by
    have heq' : h - ((∑ j, g j) - ∑ j, ξ j • v j) = -(-h + ∑ j, g j - ∑ j, ξ j • v j) := by
      abel
    rw [← sub_eq_zero, heq', heq, neg_zero]
  have hball_j : ∀ j : Fin J_B, ⟪g j, c j⟫_ℝ - r j * ‖g j‖ ≤ ⟪g j, w⟫_ℝ := by
    intro j
    have hwj : w ∈ Metric.ball (c j) (r j) := Set.mem_iInter.mp hwB j
    have hrj : 0 < r j := Metric.pos_of_mem_ball hwj
    rw [← sInf_inner_ball (g j) (c j) (r j) hrj]
    exact csInf_le (bddBelow_inner_ball (g j) (c j) (r j)) ⟨w, hwj, rfl⟩
  have hhalf_j : ∀ j : Fin J_H, ξ j * ⟪v j, w⟫_ℝ ≤ ξ j * ρ j := by
    intro j
    have hwj : ⟪v j, w⟫_ℝ < ρ j := mem_openNegHalfSpace_iff.mp (Set.mem_iInter.mp hwH j)
    exact mul_le_mul_of_nonneg_left hwj.le (hξ j)
  have hsumB : (∑ j, ⟪g j, c j⟫_ℝ) - (∑ j, r j * ‖g j‖) ≤ ∑ j, ⟪g j, w⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hball_j j
  have hsumH : ∑ j, ξ j * ⟪v j, w⟫_ℝ ≤ ∑ j, ξ j * ρ j :=
    Finset.sum_le_sum fun j _ ↦ hhalf_j j
  have hinner : ⟪h, w⟫_ℝ = (∑ j, ⟪g j, w⟫_ℝ) - (∑ j, ξ j * ⟪v j, w⟫_ℝ) := by
    rw [hh, inner_sub_left, sum_inner, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left (v j) w (ξ j)
  linarith

private def prodIdxEquiv (J_B K : ℕ) : Fin (1 + J_B + K) ≃ Unit ⊕ Fin J_B ⊕ Fin K where
  toFun i :=
    if h0 : i.val = 0 then Sum.inl ()
    else if hB : i.val < 1 + J_B then Sum.inr (Sum.inl ⟨i.val - 1, by omega⟩)
    else Sum.inr (Sum.inr ⟨i.val - (1 + J_B), by omega⟩)
  invFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (Sum.inl j) => ⟨1 + j.val, by omega⟩
    | Sum.inr (Sum.inr k) => ⟨1 + J_B + k.val, by omega⟩
  left_inv i := by
    ext
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hB : i.val < 1 + J_B
      · simp [h0, hB]; omega
      · simp [h0, hB]; omega
  right_inv x := by
    rcases x with ⟨⟩ | j | k
    · simp
    · simp
    · have h2 : ¬ (1 + J_B + k.val < 1 + J_B) := by omega
      simp [h2]

private lemma sum_prodIdx {J_B K : ℕ} {M : Type*} [AddCommMonoid M]
    (Φ : Fin (1 + J_B + K) → M) :
    ∑ i : Fin (1 + J_B + K), Φ i =
      Φ ((prodIdxEquiv J_B K).symm (Sum.inl ())) +
      (∑ j : Fin J_B, Φ ((prodIdxEquiv J_B K).symm (Sum.inr (Sum.inl j)))) +
      (∑ k : Fin K, Φ ((prodIdxEquiv J_B K).symm (Sum.inr (Sum.inr k)))) := by
  rw [← Fintype.sum_equiv (prodIdxEquiv J_B K).symm _ Φ (fun _ ↦ rfl),
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_sum_type,
    ← add_assoc]

private lemma exists_cert_of_subset_closedPosHalfSpace_of_ne_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {J_B J_H : ℕ} (c : Fin J_B → F) (r : Fin J_B → ℝ)
    (v : Fin J_H → F) (ρ : Fin J_H → ℝ) (h : F) (α : ℝ) (hh : h ≠ 0)
    (hΩ : ((⋂ j : Fin J_B, Metric.ball (c j) (r j)) ∩
      (⋂ j : Fin J_H, openNegHalfSpace (v j) (ρ j))).Nonempty)
    (hsub : (⋂ j : Fin J_B, Metric.ball (c j) (r j)) ∩
      (⋂ j : Fin J_H, openNegHalfSpace (v j) (ρ j)) ⊆ closedPosHalfSpace h α) :
    ∃ (g : Fin J_B → F) (ξ : Fin J_H → ℝ),
      (∀ j, g j ∈ Submodule.span ℝ ({h} ∪ Set.range c ∪ Set.range v)) ∧
      (∀ j, 0 ≤ ξ j) ∧
      0 ≤ -α + (∑ j, ⟪g j, c j⟫_ℝ) - (∑ j, ξ j * ρ j) - (∑ j, r j * ‖g j‖) ∧
      -h + (∑ j, g j) - (∑ j, ξ j • v j) = 0 := by
  classical
  obtain ⟨w₀, hw₀B, hw₀H⟩ := hΩ
  have hr_pos : ∀ j : Fin J_B, 0 < r j :=
    fun j ↦ Metric.pos_of_mem_ball (Set.mem_iInter.mp hw₀B j)
  have hρ_pos_of_zero : ∀ j : Fin J_H, v j = 0 → 0 < ρ j := by
    intro j hj
    have hw0j := mem_openNegHalfSpace_iff.mp (Set.mem_iInter.mp hw₀H j)
    simpa [hj] using hw0j
  let sH : Finset (Fin J_H) := Finset.univ.filter (fun j : Fin J_H ↦ v j ≠ 0)
  let eH : sH ≃ Fin sH.card := sH.equivFin
  let K : ℕ := sH.card
  let N : ℕ := 1 + J_B + K
  let idx := prodIdxEquiv J_B K
  let U0 : Unit ⊕ Fin J_B ⊕ Fin K → Set F
    | Sum.inl () => openNegHalfSpace h α
    | Sum.inr (Sum.inl j) => Metric.ball (c j) (r j)
    | Sum.inr (Sum.inr k) => openNegHalfSpace (v (eH.symm k).1) (ρ (eH.symm k).1)
  let U : Fin N → Set F := U0 ∘ idx
  have hU_open : ∀ i : Fin N, IsOpen (U i) := by
    intro i
    dsimp [U]
    rcases idx i with ⟨⟩ | j | k
    · exact isOpen_openNegHalfSpace h α
    · exact Metric.isOpen_ball
    · exact isOpen_openNegHalfSpace _ _
  have hU_conv : ∀ i : Fin N, Convex ℝ (U i) := by
    intro i
    dsimp [U]
    rcases idx i with ⟨⟩ | j | k
    · exact convex_openNegHalfSpace h α
    · exact convex_ball (c j) (r j)
    · exact convex_openNegHalfSpace _ _
  have hU_ne : ∀ i : Fin N, (U i).Nonempty := by
    intro i
    dsimp [U]
    rcases idx i with ⟨⟩ | j | k
    · exact openNegHalfSpace_nonempty h α hh
    · exact ⟨w₀, Set.mem_iInter.mp hw₀B j⟩
    · exact ⟨w₀, Set.mem_iInter.mp hw₀H (eH.symm k).1⟩
  choose w_base hw_base using hU_ne
  let E := PiLp 2 (fun _ : Fin N ↦ F)
  let i₀ : Fin N := idx.symm (Sum.inl ())
  let 𝒰 : Set E := {w : E | ∀ i, w i ∈ U i}
  let Δ : Set E := {w : E | ∀ i, w i = w i₀}
  have h𝒰_open : IsOpen 𝒰 := by
    have hpi : 𝒰 = (PiLp.homeomorph 2 (fun _ : Fin N ↦ F)) ⁻¹' Set.pi Set.univ U := by
      ext w
      simp [𝒰, PiLp.homeomorph]
    rw [hpi]
    exact (isOpen_set_pi Set.finite_univ fun i _ ↦ hU_open i).preimage
      (PiLp.homeomorph 2 _).continuous
  have h𝒰_conv : Convex ℝ 𝒰 := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab i
    exact (hU_conv i) (hx i) (hy i) ha.le hb.le hab
  have hΔ_conv : Convex ℝ Δ := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b _ _ _ i
    simp only [Δ, Set.mem_ofPred_eq] at hx hy ⊢
    change a • x i + b • y i = a • x i₀ + b • y i₀
    rw [hx i, hy i]
  have hdisj : Disjoint 𝒰 Δ := by
    rw [Set.disjoint_left]
    intro w hw𝒰 hwΔ
    let x : F := w i₀
    have hxB : x ∈ ⋂ j : Fin J_B, Metric.ball (c j) (r j) := by
      rw [Set.mem_iInter]
      intro j
      let ij := idx.symm (Sum.inr (Sum.inl j))
      have hij_eq : w ij = x := hwΔ ij
      have hij_mem : w ij ∈ U ij := hw𝒰 ij
      have hUij : U ij = Metric.ball (c j) (r j) := by
        simp [U, ij, U0]
      rwa [hij_eq, hUij] at hij_mem
    have hxH : x ∈ ⋂ j : Fin J_H, openNegHalfSpace (v j) (ρ j) := by
      rw [Set.mem_iInter]
      intro j
      by_cases hj : v j = 0
      · rw [mem_openNegHalfSpace_iff, hj, inner_zero_left]
        exact hρ_pos_of_zero j hj
      · have hjs : j ∈ sH := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        let k : Fin K := eH ⟨j, hjs⟩
        let ik := idx.symm (Sum.inr (Sum.inr k))
        have hik_eq : w ik = x := hwΔ ik
        have hik_mem : w ik ∈ U ik := hw𝒰 ik
        have hUik : U ik = openNegHalfSpace (v j) (ρ j) := by
          simp [U, ik, U0, k]
        rwa [hik_eq, hUik] at hik_mem
    have hx_pos : x ∈ closedPosHalfSpace h α := hsub ⟨hxB, hxH⟩
    have hx_neg : x ∈ openNegHalfSpace h α := by
      have hi₀_mem : w i₀ ∈ U i₀ := hw𝒰 i₀
      have hUi₀ : U i₀ = openNegHalfSpace h α := by
        simp [U, i₀, U0]
      rwa [hUi₀] at hi₀_mem
    exact not_le_of_gt (mem_openNegHalfSpace_iff.mp hx_neg)
      (mem_closedPosHalfSpace_iff.mp hx_pos)
  obtain ⟨φ, u, hφ_lt, hφ_ge⟩ :=
    geometric_hahn_banach_open h𝒰_conv h𝒰_open hΔ_conv hdisj
  let z : E := -(InnerProductSpace.toDual ℝ E).symm φ
  have hz_apply : ∀ w : E, ⟪z, w⟫_ℝ = -φ w := by
    intro w
    dsimp [z]
    rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
  have hu_nonpos : u ≤ 0 := by
    have h0Δ : (0 : E) ∈ Δ := fun _ ↦ rfl
    have hle := hφ_ge 0 h0Δ
    simpa using hle
  have hz_pos_𝒰 : ∀ w ∈ 𝒰, 0 < ⟪z, w⟫_ℝ := by
    intro w hw
    rw [hz_apply]
    linarith [hφ_lt w hw]
  have hz_sum_zero : ∑ i : Fin N, z i = 0 := by
    have hconst : ∀ x : F, ⟪z, WithLp.toLp 2 (fun _ : Fin N ↦ x)⟫_ℝ = 0 := by
      intro x
      by_contra hne
      let t : ℝ := (u - 1) / φ (WithLp.toLp 2 (fun _ : Fin N ↦ x))
      have hφ_ne : φ (WithLp.toLp 2 (fun _ : Fin N ↦ x)) ≠ 0 := by
        intro h0
        apply hne
        rw [hz_apply, h0, neg_zero]
      have htΔ : t • WithLp.toLp 2 (fun _ : Fin N ↦ x) ∈ Δ := fun _ ↦ rfl
      have hge := hφ_ge _ htΔ
      rw [map_smul, smul_eq_mul] at hge
      have hmul : t * φ (WithLp.toLp 2 (fun _ : Fin N ↦ x)) = u - 1 :=
        div_mul_cancel₀ _ hφ_ne
      linarith
    have hinner_sum : ⟪∑ i : Fin N, z i, ∑ i : Fin N, z i⟫_ℝ = 0 := by
      rw [sum_inner]
      have h0 := hconst (∑ i : Fin N, z i)
      rw [PiLp.inner_apply] at h0
      exact h0
    exact inner_self_eq_zero.mp hinner_sum
  have hbdd_i : ∀ i₀' : Fin N, BddBelow ((fun x : F ↦ ⟪z i₀', x⟫_ℝ) '' U i₀') := by
    intro i₀'
    refine ⟨-(∑ i ∈ Finset.univ.erase i₀', ⟪z i, w_base i⟫_ℝ), ?_⟩
    rintro y ⟨x, hx, rfl⟩
    let w : E := WithLp.toLp 2 (Function.update w_base i₀' x)
    have hw𝒰 : w ∈ 𝒰 := by
      intro i
      by_cases hi : i = i₀'
      · subst hi
        simpa [w] using hx
      · simpa [w, hi] using hw_base i
    have hpos := hz_pos_𝒰 w hw𝒰
    rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀')] at hpos
    have hupd1 : w i₀' = x := by simp [w]
    have hupd2 : ∑ i ∈ Finset.univ.erase i₀', ⟪z i, w i⟫_ℝ =
        ∑ i ∈ Finset.univ.erase i₀', ⟪z i, w_base i⟫_ℝ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀' := (Finset.mem_erase.mp hi).1
      simp [w, hne]
    rw [hupd1, hupd2] at hpos
    linarith
  have hUi₀ : U i₀ = openNegHalfSpace h α := by simp [U, i₀, U0]
  have hbdd₀ : BddBelow ((fun x : F ↦ ⟪z i₀, x⟫_ℝ) '' openNegHalfSpace h α) := by
    simpa [hUi₀] using hbdd_i i₀
  obtain ⟨ξ₀, hξ₀_nonneg, hz₀_eq, -, hsInf₀⟩ :=
    exists_nonneg_smul_of_bddBelow_inner_openNegHalfSpace (z i₀) h hh α hbdd₀
  have hH_spec : ∀ k : Fin K, ∃ ξH : ℝ, 0 ≤ ξH ∧
      z (idx.symm (Sum.inr (Sum.inr k))) = (-ξH) • v (eH.symm k).1 ∧
      sInf ((fun x : F ↦ ⟪z (idx.symm (Sum.inr (Sum.inr k))), x⟫_ℝ) ''
        openNegHalfSpace (v (eH.symm k).1) (ρ (eH.symm k).1)) = -ξH * ρ (eH.symm k).1 := by
    intro k
    let ik := idx.symm (Sum.inr (Sum.inr k))
    have hvk : v (eH.symm k).1 ≠ 0 := (Finset.mem_filter.mp (eH.symm k).2).2
    have hUik : U ik = openNegHalfSpace (v (eH.symm k).1) (ρ (eH.symm k).1) := by
      simp [U, ik, U0]
    have hbddk : BddBelow ((fun x : F ↦ ⟪z ik, x⟫_ℝ) ''
        openNegHalfSpace (v (eH.symm k).1) (ρ (eH.symm k).1)) := by
      simpa [hUik] using hbdd_i ik
    obtain ⟨ξH, hξH_nonneg, hzk_eq, -, hsInfk⟩ :=
      exists_nonneg_smul_of_bddBelow_inner_openNegHalfSpace (z ik)
        (v (eH.symm k).1) hvk (ρ (eH.symm k).1) hbddk
    exact ⟨ξH, hξH_nonneg, hzk_eq, hsInfk⟩
  choose ξH hξH_nonneg hzk_eq hsInfk using hH_spec
  let m : Fin N → ℝ := fun i ↦ sInf ((fun x : F ↦ ⟪z i, x⟫_ℝ) '' U i)
  have hm_sum_nonneg : 0 ≤ ∑ i : Fin N, m i := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hN_pos : (0 : ℝ) < N := by positivity
    have hchoose : ∀ i : Fin N, ∃ x ∈ U i, ⟪z i, x⟫_ℝ < m i + ε / N := by
      intro i
      have hne_img : ((fun x : F ↦ ⟪z i, x⟫_ℝ) '' U i).Nonempty := ⟨_, ⟨w_base i, hw_base i, rfl⟩⟩
      obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne_img (lt_add_of_pos_right (m i)
        (div_pos hε hN_pos))
      exact ⟨x, hx, hy⟩
    choose w_eps hw_eps_mem hw_eps_lt using hchoose
    have hpos := hz_pos_𝒰 (WithLp.toLp 2 w_eps) hw_eps_mem
    rw [PiLp.inner_apply] at hpos
    have hsum_lt : ∑ i : Fin N, ⟪z i, w_eps i⟫_ℝ < ∑ i : Fin N, (m i + ε / N) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hw_eps_lt i
    have hsum_rhs : ∑ i : Fin N, (m i + ε / N) = (∑ i : Fin N, m i) + ε := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hN_pos.ne']
    linarith
  have hm₀ : m i₀ = -ξ₀ * α := by
    dsimp [m]
    rw [hUi₀, hsInf₀]
  have hmB : ∀ j : Fin J_B,
      m (idx.symm (Sum.inr (Sum.inl j))) =
        ⟪z (idx.symm (Sum.inr (Sum.inl j))), c j⟫_ℝ -
          r j * ‖z (idx.symm (Sum.inr (Sum.inl j)))‖ := by
    intro j
    let ij := idx.symm (Sum.inr (Sum.inl j))
    have hUij : U ij = Metric.ball (c j) (r j) := by simp [U, ij, U0]
    dsimp [m]
    rw [hUij, sInf_inner_ball _ (c j) (r j) (hr_pos j)]
  have hmH : ∀ k : Fin K,
      m (idx.symm (Sum.inr (Sum.inr k))) = -ξH k * ρ (eH.symm k).1 := by
    intro k
    let ik := idx.symm (Sum.inr (Sum.inr k))
    have hUik : U ik = openNegHalfSpace (v (eH.symm k).1) (ρ (eH.symm k).1) := by
      simp [U, ik, U0]
    dsimp [m]
    rw [hUik, hsInfk k]
  have hm_sum_eq : ∑ i : Fin N, m i =
      -ξ₀ * α +
      (∑ j : Fin J_B, (⟪z (idx.symm (Sum.inr (Sum.inl j))), c j⟫_ℝ -
        r j * ‖z (idx.symm (Sum.inr (Sum.inl j)))‖)) -
      (∑ k : Fin K, ξH k * ρ (eH.symm k).1) := by
    rw [sum_prodIdx m]
    change m i₀ + (∑ j : Fin J_B, m (idx.symm (Sum.inr (Sum.inl j)))) +
      (∑ k : Fin K, m (idx.symm (Sum.inr (Sum.inr k)))) = _
    rw [hm₀, Finset.sum_congr rfl (fun j _ ↦ hmB j), Finset.sum_congr rfl (fun k _ ↦ hmH k)]
    simp_rw [neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  have hξ₀_pos : 0 < ξ₀ := by
    by_contra hnot
    have hξ₀_zero : ξ₀ = 0 := le_antisymm (le_of_not_gt hnot) hξ₀_nonneg
    have hz₀_zero : z i₀ = 0 := by
      rw [hz₀_eq, hξ₀_zero, neg_zero, zero_smul]
    have hsum_z_split := sum_prodIdx z
    rw [hz_sum_zero] at hsum_z_split
    change 0 = z i₀ + (∑ j : Fin J_B, z (idx.symm (Sum.inr (Sum.inl j)))) +
      (∑ k : Fin K, z (idx.symm (Sum.inr (Sum.inr k)))) at hsum_z_split
    rw [hz₀_zero, zero_add] at hsum_z_split
    simp_rw [hzk_eq, neg_smul, Finset.sum_neg_distrib] at hsum_z_split
    have hsum_B_eq_H : ∑ j : Fin J_B, z (idx.symm (Sum.inr (Sum.inl j))) =
        ∑ k : Fin K, ξH k • v (eH.symm k).1 := by
      rw [← sub_eq_add_neg, eq_comm, sub_eq_zero] at hsum_z_split
      exact hsum_z_split
    have hineq₀ : 0 ≤ (∑ j : Fin J_B, (⟪z (idx.symm (Sum.inr (Sum.inl j))), c j⟫_ℝ -
        r j * ‖z (idx.symm (Sum.inr (Sum.inl j)))‖)) -
        (∑ k : Fin K, ξH k * ρ (eH.symm k).1) := by
      rw [hm_sum_eq, hξ₀_zero, neg_zero, zero_mul, zero_add] at hm_sum_nonneg
      exact hm_sum_nonneg
    have hball_w0 : ∀ j : Fin J_B,
        ⟪z (idx.symm (Sum.inr (Sum.inl j))), c j⟫_ℝ -
          r j * ‖z (idx.symm (Sum.inr (Sum.inl j)))‖ ≤
          ⟪z (idx.symm (Sum.inr (Sum.inl j))), w₀⟫_ℝ := by
      intro j
      exact inner_ball_lowerBound _ (c j) (r j) ⟨w₀, Set.mem_iInter.mp hw₀B j, rfl⟩
    have hsum_B_le : ∑ j : Fin J_B, (⟪z (idx.symm (Sum.inr (Sum.inl j))), c j⟫_ℝ -
        r j * ‖z (idx.symm (Sum.inr (Sum.inl j)))‖) ≤
        ∑ j : Fin J_B, ⟪z (idx.symm (Sum.inr (Sum.inl j))), w₀⟫_ℝ :=
      Finset.sum_le_sum fun j _ ↦ hball_w0 j
    have hinner_B_eq : ∑ j : Fin J_B, ⟪z (idx.symm (Sum.inr (Sum.inl j))), w₀⟫_ℝ =
        ∑ k : Fin K, ξH k * ⟪v (eH.symm k).1, w₀⟫_ℝ := by
      rw [← sum_inner, hsum_B_eq_H, sum_inner]
      exact Finset.sum_congr rfl fun k _ ↦ real_inner_smul_left _ w₀ (ξH k)
    have hH_gap : ∀ k : Fin K, 0 < ρ (eH.symm k).1 - ⟪v (eH.symm k).1, w₀⟫_ℝ := by
      intro k
      linarith [mem_openNegHalfSpace_iff.mp (Set.mem_iInter.mp hw₀H (eH.symm k).1)]
    have hH_term_nonneg : ∀ k : Fin K,
        0 ≤ ξH k * (ρ (eH.symm k).1 - ⟪v (eH.symm k).1, w₀⟫_ℝ) :=
      fun k ↦ mul_nonneg (hξH_nonneg k) (hH_gap k).le
    have hH_sum_nonpos : ∑ k : Fin K, ξH k * (ρ (eH.symm k).1 - ⟪v (eH.symm k).1, w₀⟫_ℝ) ≤ 0 := by
      have hdiff : ∑ k : Fin K, ξH k * (ρ (eH.symm k).1 - ⟪v (eH.symm k).1, w₀⟫_ℝ) =
          (∑ k : Fin K, ξH k * ρ (eH.symm k).1) -
          (∑ k : Fin K, ξH k * ⟪v (eH.symm k).1, w₀⟫_ℝ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hH_sum_zero : ∑ k : Fin K, ξH k * (ρ (eH.symm k).1 - ⟪v (eH.symm k).1, w₀⟫_ℝ) = 0 :=
      le_antisymm hH_sum_nonpos (Finset.sum_nonneg fun k _ ↦ hH_term_nonneg k)
    have hξH_zero : ∀ k : Fin K, ξH k = 0 := by
      intro k
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hH_term_nonneg k').mp
        hH_sum_zero k (Finset.mem_univ k)
      rcases mul_eq_zero.mp hterm with hk0 | hgap0
      · exact hk0
      · linarith [hH_gap k]
    have hzk_zero : ∀ k : Fin K, z (idx.symm (Sum.inr (Sum.inr k))) = 0 := by
      intro k
      rw [hzk_eq k, hξH_zero k, neg_zero, zero_smul]
    have hsum_B_eq_zero : ∑ j : Fin J_B, ⟪z (idx.symm (Sum.inr (Sum.inl j))), w₀⟫_ℝ = 0 := by
      rw [hinner_B_eq]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hξH_zero k, zero_mul]
    have hsum_B_diff_eq : ∑ j : Fin J_B, (⟪z (idx.symm (Sum.inr (Sum.inl j))), c j⟫_ℝ -
        r j * ‖z (idx.symm (Sum.inr (Sum.inl j)))‖) =
        ∑ j : Fin J_B, ⟪z (idx.symm (Sum.inr (Sum.inl j))), w₀⟫_ℝ := by
      have hH0 : ∑ k : Fin K, ξH k * ρ (eH.symm k).1 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hξH_zero k, zero_mul]
      linarith
    have hzj_zero : ∀ j : Fin J_B, z (idx.symm (Sum.inr (Sum.inl j))) = 0 := by
      intro j
      by_contra hne
      let ij := idx.symm (Sum.inr (Sum.inl j))
      have hnorm_pos : 0 < ‖z ij‖ := norm_pos_iff.mpr hne
      have hdist_lt : ‖c j - w₀‖ < r j := by
        rw [← dist_eq_norm, dist_comm]
        exact Metric.mem_ball.mp (Set.mem_iInter.mp hw₀B j)
      have hcs : ⟪z ij, c j⟫_ℝ - ⟪z ij, w₀⟫_ℝ ≤ ‖z ij‖ * ‖c j - w₀‖ := by
        rw [← inner_sub_right]
        exact real_inner_le_norm (z ij) (c j - w₀)
      have hstrict : ⟪z ij, c j⟫_ℝ - r j * ‖z ij‖ < ⟪z ij, w₀⟫_ℝ := by
        have hmul : ‖z ij‖ * ‖c j - w₀‖ < r j * ‖z ij‖ := by
          rw [mul_comm (r j) ‖z ij‖]
          exact mul_lt_mul_of_pos_left hdist_lt hnorm_pos
        linarith
      have hsum_strict := Finset.sum_lt_sum (fun j' _ ↦ hball_w0 j') ⟨j, Finset.mem_univ j, hstrict⟩
      exact hsum_strict.ne hsum_B_diff_eq
    have hz_all_zero : z = 0 := by
      ext i
      rcases hidx : idx i with ⟨⟩ | j | k
      · have hi : i = i₀ := idx.injective (by simpa [i₀] using hidx)
        rw [hi, hz₀_zero]; rfl
      · have hi : i = idx.symm (Sum.inr (Sum.inl j)) := idx.injective (by simpa using hidx)
        rw [hi, hzj_zero j]; rfl
      · have hi : i = idx.symm (Sum.inr (Sum.inr k)) := idx.injective (by simpa using hidx)
        rw [hi, hzk_zero k]; rfl
    have h0𝒰 : (WithLp.toLp 2 w_base) ∈ 𝒰 := hw_base
    have hpos0 := hz_pos_𝒰 (WithLp.toLp 2 w_base) h0𝒰
    rw [hz_all_zero, inner_zero_left] at hpos0
    exact lt_irrefl 0 hpos0
  let S : Submodule ℝ F := Submodule.span ℝ ({h} ∪ Set.range c ∪ Set.range v)
  have hS_fin : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ
      (((Set.finite_singleton h).union (Set.finite_range c)).union (Set.finite_range v))
  let g₀ : Fin J_B → F := fun j ↦ ξ₀⁻¹ • z (idx.symm (Sum.inr (Sum.inl j)))
  let g : Fin J_B → F := fun j ↦ S.starProjection (g₀ j)
  let ξ : Fin J_H → ℝ := fun j ↦ if hj : j ∈ sH then ξ₀⁻¹ * ξH (eH ⟨j, hj⟩) else 0
  refine ⟨g, ξ, fun j ↦ S.starProjection_apply_mem (g₀ j), fun j ↦ ?_, ?_, ?_⟩
  · dsimp [ξ]
    split_ifs with hj
    · exact mul_nonneg (inv_nonneg.mpr hξ₀_nonneg) (hξH_nonneg _)
    · exact le_rfl
  · have hsum_g_inner : ∑ j : Fin J_B, ⟪g j, c j⟫_ℝ = ∑ j : Fin J_B, ⟪g₀ j, c j⟫_ℝ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcj : c j ∈ S := Submodule.subset_span (Set.mem_union_left _
        (Set.mem_union_right _ ⟨j, rfl⟩))
      rw [S.inner_starProjection_left_eq_right (g₀ j) (c j),
        (S.starProjection_eq_self_iff.mpr hcj)]
    have hsum_g_norm : ∑ j : Fin J_B, r j * ‖g j‖ ≤ ∑ j : Fin J_B, r j * ‖g₀ j‖ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (S.norm_starProjection_apply_le (g₀ j)) (hr_pos j).le
    have hsum_g₀_inner : ∑ j : Fin J_B, ⟪g₀ j, c j⟫_ℝ =
        ξ₀⁻¹ * ∑ j : Fin J_B, ⟪z (idx.symm (Sum.inr (Sum.inl j))), c j⟫_ℝ := by
      simp_rw [g₀, real_inner_smul_left, ← Finset.mul_sum]
    have hsum_g₀_norm : ∑ j : Fin J_B, r j * ‖g₀ j‖ =
        ξ₀⁻¹ * ∑ j : Fin J_B, r j * ‖z (idx.symm (Sum.inr (Sum.inl j)))‖ := by
      have hinv : 0 < ξ₀⁻¹ := inv_pos.mpr hξ₀_pos
      simp_rw [g₀, norm_smul, Real.norm_of_nonneg hinv.le, mul_left_comm (r _), ← Finset.mul_sum]
    have hsum_ξ_ρ : ∑ j : Fin J_H, ξ j * ρ j =
        ξ₀⁻¹ * ∑ k : Fin K, ξH k * ρ (eH.symm k).1 := by
      rw [← Finset.sum_subset (Finset.subset_univ sH)
        (fun j _ hj ↦ by simp [ξ, hj])]
      rw [← Finset.sum_coe_sort sH,
        ← Fintype.sum_equiv eH.symm _ (fun x : sH ↦ ξ x.1 * ρ x.1) (fun _ ↦ rfl)]
      have hterm : ∀ k : Fin K, ξ (eH.symm k).1 * ρ (eH.symm k).1 =
          ξ₀⁻¹ * (ξH k * ρ (eH.symm k).1) := by
        intro k
        have hk : (eH.symm k).1 ∈ sH := (eH.symm k).2
        simp [ξ, hk, mul_assoc]
      simp_rw [hterm, ← Finset.mul_sum]
      rfl
    have hscaled : 0 ≤ ξ₀⁻¹ * (∑ i : Fin N, m i) :=
      mul_nonneg (inv_nonneg.mpr hξ₀_nonneg) hm_sum_nonneg
    rw [hm_sum_eq, Finset.sum_sub_distrib, mul_sub, mul_add, mul_sub] at hscaled
    have hα : ξ₀⁻¹ * (-ξ₀ * α) = -α := by
      rw [← mul_assoc, mul_neg, inv_mul_cancel₀ hξ₀_pos.ne', neg_one_mul]
    rw [hα, ← hsum_g₀_inner, ← hsum_g₀_norm, ← hsum_ξ_ρ] at hscaled
    linarith
  · have hsum_z_split := sum_prodIdx z
    rw [hz_sum_zero] at hsum_z_split
    change 0 = z i₀ + (∑ j : Fin J_B, z (idx.symm (Sum.inr (Sum.inl j)))) +
      (∑ k : Fin K, z (idx.symm (Sum.inr (Sum.inr k)))) at hsum_z_split
    rw [hz₀_eq, Finset.sum_congr rfl (fun k _ ↦ hzk_eq k)] at hsum_z_split
    have hsum_g₀ : ∑ j : Fin J_B, g₀ j = h + ∑ j : Fin J_H, ξ j • v j := by
      have hξ_sum : ∑ j : Fin J_H, ξ j • v j =
          ξ₀⁻¹ • ∑ k : Fin K, ξH k • v (eH.symm k).1 := by
        rw [← Finset.sum_subset (Finset.subset_univ sH)
          (fun j _ hj ↦ by simp [ξ, hj])]
        rw [← Finset.sum_coe_sort sH,
          ← Fintype.sum_equiv eH.symm _ (fun x : sH ↦ ξ x.1 • v x.1) (fun _ ↦ rfl)]
        have hterm : ∀ k : Fin K, ξ (eH.symm k).1 • v (eH.symm k).1 =
            ξ₀⁻¹ • (ξH k • v (eH.symm k).1) := by
          intro k
          have hk : (eH.symm k).1 ∈ sH := (eH.symm k).2
          simp [ξ, hk, mul_smul]
        simp_rw [hterm, ← Finset.smul_sum]
        rfl
      have h0 : ξ₀⁻¹ • (0 : F) = 0 := smul_zero _
      have h1 : ξ₀⁻¹ • ((-ξ₀) • h) = -h := by
        rw [smul_smul, mul_neg, inv_mul_cancel₀ hξ₀_pos.ne', neg_one_smul]
      have h2 : ξ₀⁻¹ • (∑ j : Fin J_B, z (idx.symm (Sum.inr (Sum.inl j)))) =
          ∑ j : Fin J_B, g₀ j := by
        rw [Finset.smul_sum]
      have h3 : ξ₀⁻¹ • (∑ k : Fin K, (-ξH k) • v (eH.symm k).1) =
          - ∑ j : Fin J_H, ξ j • v j := by
        simp_rw [neg_smul, Finset.sum_neg_distrib, smul_neg, hξ_sum]
      have hsmul := congrArg (fun x : F ↦ ξ₀⁻¹ • x) hsum_z_split
      rw [h0, smul_add, smul_add, h1, h2, h3] at hsmul
      rw [← sub_eq_zero]
      convert hsmul.symm using 1
      abel
    have hrhs_mem : h + ∑ j : Fin J_H, ξ j • v j ∈ S := by
      refine S.add_mem (Submodule.subset_span (Set.mem_union_left _ (Set.mem_union_left _ rfl))) ?_
      exact S.sum_mem fun j _ ↦ S.smul_mem (ξ j)
        (Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩))
    have hproj_eq : ∑ j : Fin J_B, g j = h + ∑ j : Fin J_H, ξ j • v j := by
      calc ∑ j : Fin J_B, g j = S.starProjection (∑ j : Fin J_B, g₀ j) := by
            rw [map_sum]
        _ = S.starProjection (h + ∑ j : Fin J_H, ξ j • v j) := by rw [hsum_g₀]
        _ = h + ∑ j : Fin J_H, ξ j • v j := S.starProjection_eq_self_iff.mpr hrhs_mem
    rw [hproj_eq]
    abel

/-- Dubovitskii–Milyutin half-space inclusion characterization for a nonempty finite intersection
of open balls and open negative half-spaces when `closedPosHalfSpace h α ≠ Set.univ`. -/
theorem nonempty_inter_subset_closedPosHalfSpace_ne_univ_iff
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {J_B J_H : ℕ} (c : Fin J_B → F) (r : Fin J_B → ℝ)
    (v : Fin J_H → F) (ρ : Fin J_H → ℝ) (h : F) (α : ℝ)
    (hΩ : ((⋂ j : Fin J_B, Metric.ball (c j) (r j)) ∩
      (⋂ j : Fin J_H, openNegHalfSpace (v j) (ρ j))).Nonempty)
    (hne : closedPosHalfSpace h α ≠ Set.univ) :
    (⋂ j : Fin J_B, Metric.ball (c j) (r j)) ∩
      (⋂ j : Fin J_H, openNegHalfSpace (v j) (ρ j)) ⊆ closedPosHalfSpace h α ↔
      ∃ (g : Fin J_B → F) (ξ : Fin J_H → ℝ),
        (∀ j, g j ∈ Submodule.span ℝ ({h} ∪ Set.range c ∪ Set.range v)) ∧
        (∀ j, 0 ≤ ξ j) ∧
        0 ≤ -α + (∑ j, ⟪g j, c j⟫_ℝ) - (∑ j, ξ j * ρ j) - (∑ j, r j * ‖g j‖) ∧
        -h + (∑ j, g j) - (∑ j, ξ j • v j) = 0 := by
  refine ⟨fun hsub ↦ ?_, subset_closedPosHalfSpace_of_exists_cert c r v ρ h α⟩
  have hh : h ≠ 0 := by
    intro hh0
    subst hh0
    obtain ⟨w₀, hw₀⟩ := hΩ
    have hα_le : α ≤ 0 := by
      have hw₀' := mem_closedPosHalfSpace_iff.mp (hsub hw₀)
      simpa using hw₀'
    apply hne
    ext w
    simp [hα_le]
  exact exists_cert_of_subset_closedPosHalfSpace_of_ne_zero c r v ρ h α hh hΩ hsub

/-- Dubovitskii–Milyutin half-space inclusion characterization for any nonempty finite intersection
of open balls and open negative half-spaces in a real Hilbert space. -/
theorem subset_closedPosHalfSpace_of_inter_balls_halfSpaces_iff
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {J_B J_H : ℕ} (c : Fin J_B → F) (r : Fin J_B → ℝ)
    (v : Fin J_H → F) (ρ : Fin J_H → ℝ) (h : F) (α : ℝ)
    (hΩ : ((⋂ j : Fin J_B, Metric.ball (c j) (r j)) ∩
      (⋂ j : Fin J_H, openNegHalfSpace (v j) (ρ j))).Nonempty) :
    (⋂ j : Fin J_B, Metric.ball (c j) (r j)) ∩
      (⋂ j : Fin J_H, openNegHalfSpace (v j) (ρ j)) ⊆ closedPosHalfSpace h α ↔
      ∃ (g : Fin J_B → F) (ξ : Fin J_H → ℝ),
        (∀ j, g j ∈ Submodule.span ℝ ({h} ∪ Set.range c ∪ Set.range v)) ∧
        (∀ j, 0 ≤ ξ j) ∧
        0 ≤ -α + (∑ j, ⟪g j, c j⟫_ℝ) - (∑ j, ξ j * ρ j) - (∑ j, r j * ‖g j‖) ∧
        -h + (∑ j, g j) - (∑ j, ξ j • v j) = 0 := by
  by_cases hne : closedPosHalfSpace h α = Set.univ
  · refine ⟨fun _ ↦ ?_, subset_closedPosHalfSpace_of_exists_cert c r v ρ h α⟩
    have h0_mem : (0 : F) ∈ closedPosHalfSpace h α := hne.symm ▸ Set.mem_univ 0
    have hα_nonpos : α ≤ 0 := by
      have h0' := mem_closedPosHalfSpace_iff.mp h0_mem
      simpa using h0'
    have hh : h = 0 := by
      by_contra hh_ne
      exact (closedPosHalfSpace_ne_univ_iff_nonempty_openNegHalfSpace h α).mpr
        (openNegHalfSpace_nonempty h α hh_ne) hne
    refine ⟨0, 0, fun _ ↦ Submodule.zero_mem _, fun _ ↦ le_rfl, ?_, ?_⟩
    · simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, zero_mul, norm_zero,
        mul_zero, sub_zero, add_zero, Left.nonneg_neg_iff]
      exact hα_nonpos
    · simp [hh]
  · exact nonempty_inter_subset_closedPosHalfSpace_ne_univ_iff c r v ρ h α hΩ hne

end DubovitskiiMilyutin

section Witnesses

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness verifying nonempty intersection, proper
half-space inclusion, and tight dual multiplier certification. -/
private theorem exists_inter_balls_halfSpaces_subset_closedPosHalfSpace_fin2 :
    let c : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
    let r : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[0, 1]
    let ρ : Fin 1 → ℝ := fun _ ↦ 1
    let h : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
    let α : ℝ := -1 / 2
    let Ω := (⋂ j : Fin 1, Metric.ball (c j) (r j)) ∩
      (⋂ j : Fin 1, openNegHalfSpace (v j) (ρ j))
    Ω.Nonempty ∧ closedPosHalfSpace h α ≠ Set.univ ∧ Ω ⊆ closedPosHalfSpace h α := by
  intro c r v ρ h α Ω
  have hΩ : Ω.Nonempty := by
    refine ⟨!₂[1, 0], Set.mem_iInter.mpr fun _ ↦ ?_, Set.mem_iInter.mpr fun _ ↦ ?_⟩
    · simp [c, r]
    · rw [mem_openNegHalfSpace_iff, PiLp.inner_apply, Fin.sum_univ_two]
      simp [v, ρ]
  have hne : closedPosHalfSpace h α ≠ Set.univ := by
    rw [closedPosHalfSpace_ne_univ_iff_nonempty_openNegHalfSpace]
    refine ⟨!₂[-1, 0], ?_⟩
    rw [mem_openNegHalfSpace_iff, PiLp.inner_apply, Fin.sum_univ_two]
    simp [h, α]
    norm_num
  refine ⟨hΩ, hne, ?_⟩
  rw [nonempty_inter_subset_closedPosHalfSpace_ne_univ_iff c r v ρ h α hΩ hne]
  refine ⟨fun _ ↦ !₂[1, 0], fun _ ↦ 1, fun j ↦ ?_, fun _ ↦ zero_le_one, ?_, ?_⟩
  · have hc0 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = c j := rfl
    rw [hc0]
    exact Submodule.subset_span (Set.mem_union_left _ (Set.mem_union_right _ ⟨j, rfl⟩))
  · have hnorm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      norm_num
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [PiLp.inner_apply, Fin.sum_univ_two, hnorm]
    simp [c, r, ρ, α]
    norm_num
  · ext i
    fin_cases i <;> simp [h, v]

/-- Sharpness counterexample on `EuclideanSpace ℝ (Fin 2)` showing that `Ω.Nonempty` cannot be
omitted from `subset_closedPosHalfSpace_of_inter_balls_halfSpaces_iff`. -/
theorem not_subset_closedPosHalfSpace_iff_without_nonempty :
    ∃ (J_B J_H : ℕ) (c : Fin J_B → EuclideanSpace ℝ (Fin 2)) (r : Fin J_B → ℝ)
      (v : Fin J_H → EuclideanSpace ℝ (Fin 2)) (ρ : Fin J_H → ℝ)
      (h : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
      ¬ (((⋂ j : Fin J_B, Metric.ball (c j) (r j)) ∩
          (⋂ j : Fin J_H, openNegHalfSpace (v j) (ρ j))) ⊆ closedPosHalfSpace h α ↔
        ∃ (g : Fin J_B → EuclideanSpace ℝ (Fin 2)) (ξ : Fin J_H → ℝ),
          (∀ j, g j ∈ Submodule.span ℝ ({h} ∪ Set.range c ∪ Set.range v)) ∧
          (∀ j, 0 ≤ ξ j) ∧
          0 ≤ -α + (∑ j, ⟪g j, c j⟫_ℝ) - (∑ j, ξ j * ρ j) - (∑ j, r j * ‖g j‖) ∧
          -h + (∑ j, g j) - (∑ j, ξ j • v j) = 0) := by
  let c : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let r : Fin 1 → ℝ := fun _ ↦ 1
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[-1, 0]]
  let ρ : Fin 2 → ℝ := fun _ ↦ 0
  let h : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let α : ℝ := 1
  refine ⟨1, 2, c, r, v, ρ, h, α, fun hiff ↦ ?_⟩
  have hsub : (⋂ j : Fin 1, Metric.ball (c j) (r j)) ∩
      (⋂ j : Fin 2, openNegHalfSpace (v j) (ρ j)) ⊆ closedPosHalfSpace h α := by
    rintro w ⟨-, hwH⟩
    exfalso
    have hw0 : ⟪v 0, w⟫_ℝ < 0 := mem_openNegHalfSpace_iff.mp (Set.mem_iInter.mp hwH 0)
    have hw1 : ⟪v 1, w⟫_ℝ < 0 := mem_openNegHalfSpace_iff.mp (Set.mem_iInter.mp hwH 1)
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hw0 hw1
    simp [v] at hw0 hw1
    linarith
  rcases hiff.mp hsub with ⟨g, ξ, -, -, hineq, -⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_zero,
    Finset.sum_const_zero, sub_zero, one_mul, c, r, ρ, α] at hineq
  have hgnorm : 0 ≤ ‖g 0‖ := norm_nonneg (g 0)
  simp only [inner_zero_right, add_zero] at hineq
  linarith

end Witnesses

end PaperLib.InnerProductSpace
