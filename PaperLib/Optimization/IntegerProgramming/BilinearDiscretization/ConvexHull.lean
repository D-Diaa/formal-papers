module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Tactic.Positivity

/-!
# Polyhedral Convex Hull and Lifted Secant Cuts for Mixed-Discrete Bilinear Sets

Closed-form polyhedral convex-hull descriptions, extreme-point characterizations, and lifted
tangent/secant valid inequalities for mixed-discrete upper-bounded bilinear sets
$S^* = \{(r, f) \in \mathbb{R}_+^2 \mid f \le \gamma,\; f r \le \upsilon,\; r \in \Psi\}$ over a
finite discretization grid $\Psi \subseteq [0, 1]$ containing $0$ and $1$. All results are proved
under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Optimization.discreteBilinearSet`: mixed-discrete upper-bounded bilinear set
  $S^*(\Psi, \gamma, \upsilon) \subseteq \mathbb{R}_+^2$.
- `PaperLib.Optimization.continuousBoundedBilinearSet`: continuous upper-bounded bilinear set
  $S_1(\gamma, \upsilon) \subseteq [0, 1] \times [0, \gamma]$.
- `PaperLib.Optimization.gridMuMinus`, `PaperLib.Optimization.gridMuPlus`: adjacent finite-grid
  thresholds bracketing $\upsilon / \gamma$.
- `PaperLib.Optimization.dyadicMuMinus`, `PaperLib.Optimization.dyadicMuPlus`: closed-form floor
  formulas for thresholds on uniform dyadic grids.
- `PaperLib.Optimization.roundingSlopeDelta`, `PaperLib.Optimization.roundingSlopeEps`,
  `PaperLib.Optimization.roundingSlopeSecant`: chord, adjacent-threshold, and hyperbola secant
  slopes.
- `PaperLib.Optimization.SatisfiesRoundingCuts`, `PaperLib.Optimization.roundingCutPolyhedron`:
  regime-dispatched rounding-cut predicates and polyhedron $Q(\mu^-, \mu^+, \gamma, \upsilon)$.
- `PaperLib.Optimization.liftedTangentResidual`, `PaperLib.Optimization.liftedTangentUpperBound`,
  `PaperLib.Optimization.liftedSecantResidual`, `PaperLib.Optimization.liftedSecantUpperBound`:
  lifted tangent and strengthened lifted secant inequality residuals and upper bounds.

## Main results

- **Mixed-discrete bilinear set and fibers**:
  `PaperLib.Optimization.discreteBilinearSet_fiber_eq_Icc`,
  `PaperLib.Optimization.discreteBilinearSet_eq_biUnion`,
  `PaperLib.Optimization.discreteBilinearSet_eq_biUnion_segment`,
  `PaperLib.Optimization.discreteBilinearSet_subset_continuousBoundedBilinearSet`.
- **Thresholds and rounding slopes**:
  `PaperLib.Optimization.le_gridMuMinus_or_gridMuPlus_le`,
  `PaperLib.Optimization.gridMuMinus_eq_dyadicMuMinus`,
  `PaperLib.Optimization.gridMuPlus_eq_dyadicMuPlus`,
  `PaperLib.Optimization.roundingSlopeDelta_lt_roundingSlopeEps_iff`.
- **Rounding-cut polyhedron, convex hull, and extreme points**:
  `PaperLib.Optimization.convex_roundingCutPolyhedron`,
  `PaperLib.Optimization.convexHull_discreteBilinearSet_eq`,
  `PaperLib.Optimization.convexHull_discreteBilinearSet_eq_dyadic`,
  `PaperLib.Optimization.roundingCutPolyhedron_eq_convexHull_case1`,
  `PaperLib.Optimization.roundingCutPolyhedron_eq_convexHull_case2`,
  `PaperLib.Optimization.extremePoints_roundingCutPolyhedron_eq_case1`,
  `PaperLib.Optimization.extremePoints_roundingCutPolyhedron_eq_case2`,
  `PaperLib.Optimization.convexHull_discreteBilinearSet_eq_Icc_prod_of_le`.
- **Lifted tangent and secant inequalities**:
  `PaperLib.Optimization.liftedTangentResidual_mul_self_eq`,
  `PaperLib.Optimization.liftedTangentResidual_nonneg`,
  `PaperLib.Optimization.liftedTangentResidual_eq_zero_iff`,
  `PaperLib.Optimization.liftedSecantResidual_mul_eq`,
  `PaperLib.Optimization.liftedSecantResidual_nonneg`,
  `PaperLib.Optimization.liftedSecantUpperBound_lt_liftedTangentUpperBound_right`,
  `PaperLib.Optimization.liftedSecantUpperBound_lt_liftedTangentUpperBound_of_ge`.

## References

- F. A. Al-Khayyal and J. E. Falk, *Jointly Constrained Biconvex Programming*, Mathematics of
  Operations Research 8 (1983), 273–286, doi:10.1287/moor.8.2.273.
- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer, 2002, doi:10.1007/978-1-4757-3532-1.
- A. Gupte, S. Ahmed, M. S. Cheon, and S. Dey, *Solving Mixed Integer Bilinear Problems Using MILP
  Formulations*, SIAM Journal on Optimization 23(2) (2013), 721–744, doi:10.1137/110836183.
- P. M. Castro, *Tightening piecewise McCormick relaxations for bilinear problems*, Computers &
  Chemical Engineering 66 (2014), 108–120, doi:10.1016/j.compchemeng.2014.03.025.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  doi:10.1007/978-3-319-11008-0.
-/

public section

namespace PaperLib.Optimization

/-! ### Mixed-discrete upper-bounded bilinear set and vertical fibers -/

section DiscreteBilinearSet

/-- Mixed-discrete upper-bounded bilinear set $S^*(\Psi, \gamma, \upsilon) =
\{(r, f) \in \mathbb{R}_+^2 \mid f \le \gamma,\; f r \le \upsilon,\; r \in \Psi\}$. -/
def discreteBilinearSet (Ψ : Finset ℝ) (γ υ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ γ ∧ p.2 * p.1 ≤ υ ∧ p.1 ∈ Ψ}

/-- Defining formula of `discreteBilinearSet`. -/
theorem discreteBilinearSet_def (Ψ : Finset ℝ) (γ υ : ℝ) : discreteBilinearSet Ψ γ υ =
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ γ ∧ p.2 * p.1 ≤ υ ∧ p.1 ∈ Ψ} := by rfl

@[grind =]
theorem mem_discreteBilinearSet_iff {Ψ : Finset ℝ} {γ υ : ℝ} {p : ℝ × ℝ} :
    p ∈ discreteBilinearSet Ψ γ υ ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ γ ∧ p.2 * p.1 ≤ υ ∧ p.1 ∈ Ψ := by rfl

/-- Monotonicity of `discreteBilinearSet` in the grid and upper bounds. -/
theorem discreteBilinearSet_mono {Ψ₁ Ψ₂ : Finset ℝ} {γ₁ γ₂ υ₁ υ₂ : ℝ}
    (hΨ : Ψ₁ ⊆ Ψ₂) (hγ : γ₁ ≤ γ₂) (hυ : υ₁ ≤ υ₂) :
    discreteBilinearSet Ψ₁ γ₁ υ₁ ⊆ discreteBilinearSet Ψ₂ γ₂ υ₂ :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1.trans hγ, hp.2.2.2.1.trans hυ, hΨ hp.2.2.2.2⟩

/-- Every nonnegative grid point $r \in \Psi$ lies on $(r, 0)$ when $\gamma, \upsilon \ge 0$. -/
theorem mk_zero_mem_discreteBilinearSet {Ψ : Finset ℝ} {γ υ r : ℝ}
    (hrΨ : r ∈ Ψ) (hr : 0 ≤ r) (hγ : 0 ≤ γ) (hυ : 0 ≤ υ) :
    (r, (0 : ℝ)) ∈ discreteBilinearSet Ψ γ υ :=
  ⟨hr, le_rfl, hγ, by simpa using hυ, hrΨ⟩

/-- Vertical fiber characterization of `discreteBilinearSet` for $r \in \Psi$ and
$r, \upsilon \ge 0$. -/
theorem discreteBilinearSet_fiber_eq_Icc {Ψ : Finset ℝ} {γ υ r : ℝ}
    (hrΨ : r ∈ Ψ) (hr : 0 ≤ r) (hυ : 0 ≤ υ) :
    {f : ℝ | (r, f) ∈ discreteBilinearSet Ψ γ υ} =
      Set.Icc 0 (if r = 0 then γ else min γ (υ / r)) := by
  ext f; by_cases hr0 : r = 0
  · subst hr0; simp [mem_discreteBilinearSet_iff, hrΨ, hυ]
  · simp [mem_discreteBilinearSet_iff, hr0, hrΨ, hr,
      le_div_iff₀ (lt_of_le_of_ne hr (Ne.symm hr0))]

/-- Decomposition of `discreteBilinearSet` as a finite union of vertical intervals over $r \in \Psi$
when $\Psi \subseteq \mathbb{R}_+$ and $\upsilon \ge 0$. -/
theorem discreteBilinearSet_eq_biUnion {Ψ : Finset ℝ} {γ υ : ℝ}
    (hΨ : ∀ r ∈ Ψ, 0 ≤ r) (hυ : 0 ≤ υ) : discreteBilinearSet Ψ γ υ =
      ⋃ r ∈ Ψ, Prod.mk r '' Set.Icc 0 (if r = 0 then γ else min γ (υ / r)) := by
  ext ⟨r, f⟩; constructor
  · intro hp; refine Set.mem_biUnion hp.2.2.2.2 ⟨f, ?_, rfl⟩
    rwa [← discreteBilinearSet_fiber_eq_Icc hp.2.2.2.2 (hΨ r hp.2.2.2.2) hυ]
  · intro hp; rcases Set.mem_iUnion₂.1 hp with ⟨r', hr'Ψ, f', hf', hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rwa [← discreteBilinearSet_fiber_eq_Icc hr'Ψ (hΨ r' hr'Ψ) hυ] at hf'

/-- Decomposition of `discreteBilinearSet` as a finite union of vertical closed line segments when
$\Psi \subseteq \mathbb{R}_+$ and $\gamma, \upsilon \ge 0$. -/
theorem discreteBilinearSet_eq_biUnion_segment {Ψ : Finset ℝ} {γ υ : ℝ}
    (hΨ : ∀ r ∈ Ψ, 0 ≤ r) (hγ : 0 ≤ γ) (hυ : 0 ≤ υ) : discreteBilinearSet Ψ γ υ =
      ⋃ r ∈ Ψ, segment ℝ (r, 0) (r, if r = 0 then γ else min γ (υ / r)) := by
  rw [discreteBilinearSet_eq_biUnion hΨ hυ]; refine Set.iUnion₂_congr fun r hrΨ ↦ ?_
  set M := (if r = 0 then γ else min γ (υ / r))
  have hM : 0 ≤ M := by dsimp [M]; split_ifs; exacts [hγ, le_min hγ (div_nonneg hυ (hΨ r hrΨ))]
  ext ⟨x, y⟩; constructor
  · rintro ⟨f, ⟨hf0, hfM⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    by_cases hM0 : M = 0
    · have hf : f = 0 := le_antisymm (hfM.trans_eq hM0) hf0; subst hf; simp [hM0]
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      exact ⟨1 - f / M, f / M, sub_nonneg.2 ((div_le_one hMpos).2 hfM), div_nonneg hf0 hMpos.le,
        sub_add_cancel _ _,
        Prod.ext (by dsimp; ring) (by dsimp; simp [div_mul_cancel₀ _ hMpos.ne'])⟩
  · rintro ⟨a, b, ha, hb, hab, hxy⟩
    have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy; dsimp at h1 h2
    have hx : x = r := by rw [← h1, ← add_mul, hab, one_mul]
    exact ⟨y, ⟨by rw [← h2]; positivity,
      by linarith [mul_le_mul_of_nonneg_right (by linarith : b ≤ 1) hM]⟩, hx.symm ▸ rfl⟩

/-- Continuous upper-bounded bilinear set
$S_1(\gamma, \upsilon) \subseteq [0, 1] \times [0, \gamma]$. -/
def continuousBoundedBilinearSet (γ υ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ γ ∧ p.1 ≤ 1 ∧ p.2 * p.1 ≤ υ}

/-- Defining formula of `continuousBoundedBilinearSet`. -/
theorem continuousBoundedBilinearSet_def (γ υ : ℝ) : continuousBoundedBilinearSet γ υ =
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ γ ∧ p.1 ≤ 1 ∧ p.2 * p.1 ≤ υ} := by rfl

@[grind =]
theorem mem_continuousBoundedBilinearSet_iff {γ υ : ℝ} {p : ℝ × ℝ} :
    p ∈ continuousBoundedBilinearSet γ υ ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ γ ∧ p.1 ≤ 1 ∧ p.2 * p.1 ≤ υ := by rfl

/-- Inclusion `discreteBilinearSet Ψ γ υ ⊆ continuousBoundedBilinearSet γ υ` when
$\forall r \in \Psi, r \le 1$. -/
theorem discreteBilinearSet_subset_continuousBoundedBilinearSet {Ψ : Finset ℝ} {γ υ : ℝ}
    (hΨ : ∀ r ∈ Ψ, r ≤ 1) : discreteBilinearSet Ψ γ υ ⊆ continuousBoundedBilinearSet γ υ :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hΨ _ hp.2.2.2.2, hp.2.2.2.1⟩

end DiscreteBilinearSet

/-! ### Finite-grid thresholds, dyadic floor formulas, and slope algebra -/

section ThresholdsAndSlopes

/-- Largest grid value $\mu^- \in \Psi$ with $\mu^- \le \upsilon / \gamma$ (or $0$ if empty). -/
noncomputable def gridMuMinus (Ψ : Finset ℝ) (γ υ : ℝ) : ℝ :=
  if h : (Ψ.filter (fun r ↦ r ≤ υ / γ)).Nonempty then (Ψ.filter (fun r ↦ r ≤ υ / γ)).max' h else 0

/-- Defining formula of `gridMuMinus`. -/
theorem gridMuMinus_def (Ψ : Finset ℝ) (γ υ : ℝ) : gridMuMinus Ψ γ υ =
    if h : (Ψ.filter (fun r ↦ r ≤ υ / γ)).Nonempty then
      (Ψ.filter (fun r ↦ r ≤ υ / γ)).max' h else 0 := by rfl

/-- Smallest grid value $\mu^+ \in \Psi$ with $\upsilon / \gamma < \mu^+$ (or $1$ if empty). -/
noncomputable def gridMuPlus (Ψ : Finset ℝ) (γ υ : ℝ) : ℝ :=
  if h : (Ψ.filter (fun r ↦ υ / γ < r)).Nonempty then (Ψ.filter (fun r ↦ υ / γ < r)).min' h else 1

/-- Defining formula of `gridMuPlus`. -/
theorem gridMuPlus_def (Ψ : Finset ℝ) (γ υ : ℝ) : gridMuPlus Ψ γ υ =
    if h : (Ψ.filter (fun r ↦ υ / γ < r)).Nonempty then
      (Ψ.filter (fun r ↦ υ / γ < r)).min' h else 1 := by rfl

/-- Any grid point $r \in \Psi$ with $r \le \upsilon / \gamma$ satisfies $r \le \mu^-$. -/
theorem le_gridMuMinus_of_mem_of_le {Ψ : Finset ℝ} {γ υ r : ℝ}
    (hr : r ∈ Ψ) (hle : r ≤ υ / γ) : r ≤ gridMuMinus Ψ γ υ := by
  have hmem : r ∈ Ψ.filter (fun x ↦ x ≤ υ / γ) := Finset.mem_filter.2 ⟨hr, hle⟩
  rw [gridMuMinus_def]; split_ifs with hne
  exacts [Finset.le_max' _ _ hmem, False.elim (hne ⟨r, hmem⟩)]

/-- Any grid point $r \in \Psi$ with $\upsilon / \gamma < r$ satisfies $\mu^+ \le r$. -/
theorem gridMuPlus_le_of_mem_of_lt {Ψ : Finset ℝ} {γ υ r : ℝ}
    (hr : r ∈ Ψ) (hlt : υ / γ < r) : gridMuPlus Ψ γ υ ≤ r := by
  have hmem : r ∈ Ψ.filter (fun x ↦ υ / γ < x) := Finset.mem_filter.2 ⟨hr, hlt⟩
  rw [gridMuPlus_def]; split_ifs with hne
  exacts [Finset.min'_le _ _ hmem, False.elim (hne ⟨r, hmem⟩)]

/-- Gap emptiness: every $r \in \Psi$ satisfies $r \le \mu^-$ or $\mu^+ \le r$. -/
theorem le_gridMuMinus_or_gridMuPlus_le {Ψ : Finset ℝ} {γ υ r : ℝ} (hr : r ∈ Ψ) :
    r ≤ gridMuMinus Ψ γ υ ∨ gridMuPlus Ψ γ υ ≤ r :=
  (le_or_gt r (υ / γ)).imp (le_gridMuMinus_of_mem_of_le hr) (gridMuPlus_le_of_mem_of_lt hr)

/-- Membership `gridMuMinus Ψ γ υ ∈ Ψ` when $0 \in \Psi$ and $0 \le \upsilon < \gamma$. -/
theorem gridMuMinus_mem {Ψ : Finset ℝ} {γ υ : ℝ}
    (h0 : (0 : ℝ) ∈ Ψ) (hυ : 0 ≤ υ) (hυγ : υ < γ) : gridMuMinus Ψ γ υ ∈ Ψ := by
  have hmem0 : (0 : ℝ) ∈ Ψ.filter (fun r ↦ r ≤ υ / γ) :=
    Finset.mem_filter.2 ⟨h0, div_nonneg hυ (lt_of_le_of_lt hυ hυγ).le⟩
  rw [gridMuMinus_def]; split_ifs with hne
  exacts [(Finset.mem_filter.1 (Finset.max'_mem _ hne)).1, False.elim (hne ⟨0, hmem0⟩)]

/-- Membership `gridMuPlus Ψ γ υ ∈ Ψ` when $1 \in \Psi$ and $0 \le \upsilon < \gamma$. -/
theorem gridMuPlus_mem {Ψ : Finset ℝ} {γ υ : ℝ}
    (h1 : (1 : ℝ) ∈ Ψ) (hυ : 0 ≤ υ) (hυγ : υ < γ) : gridMuPlus Ψ γ υ ∈ Ψ := by
  have hmem1 : (1 : ℝ) ∈ Ψ.filter (fun r ↦ υ / γ < r) :=
    Finset.mem_filter.2 ⟨h1, (div_lt_one (lt_of_le_of_lt hυ hυγ)).2 hυγ⟩
  rw [gridMuPlus_def]; split_ifs with hne
  exacts [(Finset.mem_filter.1 (Finset.min'_mem _ hne)).1, False.elim (hne ⟨1, hmem1⟩)]

/-- Nonnegativity `0 ≤ gridMuMinus Ψ γ υ` when $0 \in \Psi$ and $0 \le \upsilon < \gamma$. -/
theorem gridMuMinus_nonneg {Ψ : Finset ℝ} {γ υ : ℝ}
    (h0 : (0 : ℝ) ∈ Ψ) (hυ : 0 ≤ υ) (hυγ : υ < γ) : 0 ≤ gridMuMinus Ψ γ υ :=
  le_gridMuMinus_of_mem_of_le h0 (div_nonneg hυ (lt_of_le_of_lt hυ hυγ).le)

/-- Upper threshold bound `gridMuMinus Ψ γ υ ≤ υ / γ` when $0 \le \upsilon < \gamma$. -/
theorem gridMuMinus_le_div {Ψ : Finset ℝ} {γ υ : ℝ} (hυ : 0 ≤ υ) (hυγ : υ < γ) :
    gridMuMinus Ψ γ υ ≤ υ / γ := by
  rw [gridMuMinus_def]; split_ifs with hne
  exacts [(Finset.mem_filter.1 (Finset.max'_mem _ hne)).2, div_nonneg hυ (lt_of_le_of_lt hυ hυγ).le]

/-- Strict lower threshold bound `υ / γ < gridMuPlus Ψ γ υ` when $0 \le \upsilon < \gamma$. -/
theorem div_lt_gridMuPlus {Ψ : Finset ℝ} {γ υ : ℝ} (hυ : 0 ≤ υ) (hυγ : υ < γ) :
    υ / γ < gridMuPlus Ψ γ υ := by
  rw [gridMuPlus_def]; split_ifs with hne
  exacts [(Finset.mem_filter.1 (Finset.min'_mem _ hne)).2,
    (div_lt_one (lt_of_le_of_lt hυ hυγ)).2 hυγ]

/-- Upper bound `gridMuPlus Ψ γ υ ≤ 1` when $1 \in \Psi$ and $0 \le \upsilon < \gamma$. -/
theorem gridMuPlus_le_one {Ψ : Finset ℝ} {γ υ : ℝ}
    (h1 : (1 : ℝ) ∈ Ψ) (hυ : 0 ≤ υ) (hυγ : υ < γ) : gridMuPlus Ψ γ υ ≤ 1 :=
  gridMuPlus_le_of_mem_of_lt h1 ((div_lt_one (lt_of_le_of_lt hυ hυγ)).2 hυγ)

/-- Strict separation `gridMuMinus Ψ γ υ < gridMuPlus Ψ γ υ` when $0 \le \upsilon < \gamma$. -/
theorem gridMuMinus_lt_gridMuPlus {Ψ : Finset ℝ} {γ υ : ℝ} (hυ : 0 ≤ υ) (hυγ : υ < γ) :
    gridMuMinus Ψ γ υ < gridMuPlus Ψ γ υ :=
  (gridMuMinus_le_div hυ hυγ).trans_lt (div_lt_gridMuPlus hυ hυγ)

/-- Strict upper bound `gridMuMinus Ψ γ υ < 1` when $0 \le \upsilon < \gamma$. -/
theorem gridMuMinus_lt_one {Ψ : Finset ℝ} {γ υ : ℝ} (hυ : 0 ≤ υ) (hυγ : υ < γ) :
    gridMuMinus Ψ γ υ < 1 :=
  (gridMuMinus_le_div hυ hυγ).trans_lt ((div_lt_one (lt_of_le_of_lt hυ hυγ)).2 hυγ)

/-- Strict positivity `0 < gridMuPlus Ψ γ υ` when $0 \le \upsilon < \gamma$. -/
theorem gridMuPlus_pos {Ψ : Finset ℝ} {γ υ : ℝ} (hυ : 0 ≤ υ) (hυγ : υ < γ) :
    0 < gridMuPlus Ψ γ υ :=
  (div_nonneg hυ (lt_of_le_of_lt hυ hυγ).le).trans_lt (div_lt_gridMuPlus hυ hυγ)

/-- Closed-form lower threshold $\mu^- = 2^{1-n} \lfloor \upsilon / (2^{1-n} \gamma) \rfloor$. -/
noncomputable def dyadicMuMinus (n : ℕ) (γ υ : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - (n : ℤ)) * (⌊υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ)⌋ : ℝ)

/-- Defining formula of `dyadicMuMinus`. -/
theorem dyadicMuMinus_def (n : ℕ) (γ υ : ℝ) : dyadicMuMinus n γ υ =
    (2 : ℝ) ^ (1 - (n : ℤ)) * (⌊υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ)⌋ : ℝ) := by rfl

/-- Closed-form upper threshold
$\mu^+ = 2^{1-n} (\lfloor \upsilon / (2^{1-n} \gamma) \rfloor + 1)$. -/
noncomputable def dyadicMuPlus (n : ℕ) (γ υ : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - (n : ℤ)) * ((⌊υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ)⌋ : ℝ) + 1)

/-- Defining formula of `dyadicMuPlus`. -/
theorem dyadicMuPlus_def (n : ℕ) (γ υ : ℝ) : dyadicMuPlus n γ υ =
    (2 : ℝ) ^ (1 - (n : ℤ)) * ((⌊υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ)⌋ : ℝ) + 1) := by rfl

/-- Adjacent-grid-step identity $\mu^+ = \mu^- + 2^{1-n}$. -/
theorem dyadicMuPlus_eq_add (n : ℕ) (γ υ : ℝ) :
    dyadicMuPlus n γ υ = dyadicMuMinus n γ υ + (2 : ℝ) ^ (1 - (n : ℤ)) := by
  rw [dyadicMuPlus_def, dyadicMuMinus_def]; ring

private lemma two_pow_sub_one_mul_zpow {n : ℕ} (hn : 1 ≤ n) :
    ((2 ^ (n - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ)) = 1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp : ((n - 1 : ℕ) : ℤ) + (1 - (n : ℤ)) = 0 := by omega
  rw [hexp, zpow_zero]

private lemma dyadic_floor_bounds {n : ℕ} {γ υ : ℝ} (hn : 1 ≤ n) (hυ : 0 ≤ υ) (hυγ : υ < γ) :
    0 ≤ ⌊υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ)⌋ ∧
      ⌊υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ)⌋ < ((2 ^ (n - 1) : ℕ) : ℤ) := by
  have hγ : 0 < γ := lt_of_le_of_lt hυ hυγ
  have hstep : 0 < (2 : ℝ) ^ (1 - (n : ℤ)) := zpow_pos zero_lt_two _
  refine ⟨Int.floor_nonneg.2 (div_nonneg hυ (mul_pos hstep hγ).le), ?_⟩
  rw [Int.floor_lt, Int.cast_natCast, div_lt_iff₀ (mul_pos hstep hγ)]
  have hmul : ((2 ^ (n - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (1 - (n : ℤ)) * γ) = γ := by
    rw [← mul_assoc, two_pow_sub_one_mul_zpow hn, one_mul]
  linarith

/-- Nonnegativity `0 ≤ dyadicMuMinus n γ υ` when $0 \le \upsilon < \gamma$. -/
theorem dyadicMuMinus_nonneg {n : ℕ} {γ υ : ℝ} (hυ : 0 ≤ υ) (hυγ : υ < γ) :
    0 ≤ dyadicMuMinus n γ υ :=
  mul_nonneg (zpow_pos zero_lt_two _).le (Int.cast_nonneg_iff.2 (Int.floor_nonneg.2
    (div_nonneg hυ (mul_pos (zpow_pos zero_lt_two _) (lt_of_le_of_lt hυ hυγ)).le)))

/-- Upper threshold inequality `dyadicMuMinus n γ υ ≤ υ / γ` when $0 \le \upsilon < \gamma$. -/
theorem dyadicMuMinus_le_div {n : ℕ} {γ υ : ℝ} (hυ : 0 ≤ υ) (hυγ : υ < γ) :
    dyadicMuMinus n γ υ ≤ υ / γ := by
  have hγ : 0 < γ := lt_of_le_of_lt hυ hυγ
  have hstep : 0 < (2 : ℝ) ^ (1 - (n : ℤ)) := zpow_pos zero_lt_two _
  refine (mul_le_mul_of_nonneg_left (Int.floor_le _) hstep.le).trans_eq ?_
  field_simp [hstep.ne', hγ.ne']

/-- Strict lower threshold inequality `υ / γ < dyadicMuPlus n γ υ` for $0 \le \upsilon < \gamma$. -/
theorem div_lt_dyadicMuPlus {n : ℕ} {γ υ : ℝ} (hυ : 0 ≤ υ) (hυγ : υ < γ) :
    υ / γ < dyadicMuPlus n γ υ := by
  have hγ : 0 < γ := lt_of_le_of_lt hυ hυγ
  have hstep : 0 < (2 : ℝ) ^ (1 - (n : ℤ)) := zpow_pos zero_lt_two _
  have hmul := mul_lt_mul_of_pos_left
    (Int.lt_floor_add_one (υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ))) hstep
  have heq : (2 : ℝ) ^ (1 - (n : ℤ)) * (υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ)) = υ / γ := by
    field_simp [hstep.ne', hγ.ne']
  exact heq ▸ hmul

/-- Strict positivity `0 < dyadicMuPlus n γ υ` when $0 \le \upsilon < \gamma$. -/
theorem dyadicMuPlus_pos {n : ℕ} {γ υ : ℝ} (hυ : 0 ≤ υ) (hυγ : υ < γ) : 0 < dyadicMuPlus n γ υ := by
  rw [dyadicMuPlus_eq_add]
  exact add_pos_of_nonneg_of_pos (dyadicMuMinus_nonneg hυ hυγ) (zpow_pos zero_lt_two _)

/-- Upper bound `dyadicMuPlus n γ υ ≤ 1` for $n \ge 1$ and $0 \le \upsilon < \gamma$. -/
theorem dyadicMuPlus_le_one {n : ℕ} {γ υ : ℝ}
    (hn : 1 ≤ n) (hυ : 0 ≤ υ) (hυγ : υ < γ) : dyadicMuPlus n γ υ ≤ 1 := by
  have hstep : 0 < (2 : ℝ) ^ (1 - (n : ℤ)) := zpow_pos zero_lt_two _
  have hle_real : (⌊υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ)⌋ : ℝ) + 1 ≤ ((2 ^ (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast Int.add_one_le_of_lt (dyadic_floor_bounds hn hυ hυγ).2
  exact (mul_le_mul_of_nonneg_left hle_real hstep.le).trans_eq
    (by rw [mul_comm, two_pow_sub_one_mul_zpow hn])

/-- Strict upper bound `dyadicMuMinus n γ υ < 1` for $n \ge 1$ and $0 \le \upsilon < \gamma$. -/
theorem dyadicMuMinus_lt_one {n : ℕ} {γ υ : ℝ}
    (hn : 1 ≤ n) (hυ : 0 ≤ υ) (hυγ : υ < γ) : dyadicMuMinus n γ υ < 1 := by
  have hlt : dyadicMuMinus n γ υ < dyadicMuPlus n γ υ := by
    rw [dyadicMuPlus_eq_add]; exact lt_add_of_pos_right _ (zpow_pos zero_lt_two _)
  exact hlt.trans_le (dyadicMuPlus_le_one hn hυ hυγ)

/-- Exact agreement `gridMuMinus Ψ γ υ = dyadicMuMinus n γ υ` on a uniform dyadic grid of
resolution $n \ge 1$ when $0 \le \upsilon < \gamma$. -/
theorem gridMuMinus_eq_dyadicMuMinus {Ψ : Finset ℝ} {n : ℕ} {γ υ : ℝ}
    (hgrid : ∀ r : ℝ, r ∈ Ψ ↔ ∃ k : ℕ, k ≤ 2 ^ (n - 1) ∧ r = (k : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ)))
    (hn : 1 ≤ n) (hυ : 0 ≤ υ) (hυγ : υ < γ) : gridMuMinus Ψ γ υ = dyadicMuMinus n γ υ := by
  have hγ : 0 < γ := lt_of_le_of_lt hυ hυγ
  have hstep : 0 < (2 : ℝ) ^ (1 - (n : ℤ)) := zpow_pos zero_lt_two _
  have h0 : (0 : ℝ) ∈ Ψ := (hgrid 0).2 ⟨0, Nat.zero_le _, by simp⟩
  refine le_antisymm ?_ ?_
  · rcases (hgrid _).1 (gridMuMinus_mem h0 hυ hυγ) with ⟨k, -, hk⟩
    have hk_div : ((k : ℤ) : ℝ) ≤ υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ) := by
      rw [Int.cast_natCast, le_div_iff₀ (mul_pos hstep hγ)]
      linarith [(le_div_iff₀ hγ).1 (hk ▸ gridMuMinus_le_div (Ψ := Ψ) hυ hυγ)]
    have hk_fl : (k : ℝ) ≤ (⌊υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ)⌋ : ℝ) := by
      exact_mod_cast Int.le_floor.2 hk_div
    rw [hk, dyadicMuMinus_def]; linarith [mul_le_mul_of_nonneg_right hk_fl hstep.le]
  · rcases dyadic_floor_bounds (n := n) hn hυ hυγ with ⟨hK0, hKlt⟩
    set K := ⌊υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ)⌋
    have hk_cast : ((K.toNat : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hK0
    refine le_gridMuMinus_of_mem_of_le ((hgrid _).2 ⟨K.toNat, by omega, ?_⟩)
      (dyadicMuMinus_le_div hυ hυγ)
    rw [dyadicMuMinus_def, hk_cast, mul_comm]

/-- Exact agreement `gridMuPlus Ψ γ υ = dyadicMuPlus n γ υ` on a uniform dyadic grid of resolution
$n \ge 1$ when $0 \le \upsilon < \gamma$. -/
theorem gridMuPlus_eq_dyadicMuPlus {Ψ : Finset ℝ} {n : ℕ} {γ υ : ℝ}
    (hgrid : ∀ r : ℝ, r ∈ Ψ ↔ ∃ k : ℕ, k ≤ 2 ^ (n - 1) ∧ r = (k : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ)))
    (hn : 1 ≤ n) (hυ : 0 ≤ υ) (hυγ : υ < γ) : gridMuPlus Ψ γ υ = dyadicMuPlus n γ υ := by
  have hγ : 0 < γ := lt_of_le_of_lt hυ hυγ
  have hstep : 0 < (2 : ℝ) ^ (1 - (n : ℤ)) := zpow_pos zero_lt_two _
  have h1 : (1 : ℝ) ∈ Ψ :=
    (hgrid 1).2 ⟨2 ^ (n - 1), le_rfl, (two_pow_sub_one_mul_zpow hn).symm⟩
  refine le_antisymm ?_ ?_
  · rcases dyadic_floor_bounds (n := n) hn hυ hυγ with ⟨hK0, hKlt⟩
    set K := ⌊υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ)⌋
    have hk_cast : ((K.toNat : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hK0
    refine gridMuPlus_le_of_mem_of_lt ((hgrid _).2 ⟨K.toNat + 1, by omega, ?_⟩)
      (div_lt_dyadicMuPlus hυ hυγ)
    rw [dyadicMuPlus_def, Nat.cast_add, Nat.cast_one, hk_cast, mul_comm]
  · rcases (hgrid _).1 (gridMuPlus_mem h1 hυ hυγ) with ⟨k, -, hk⟩
    have hk_div : υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ) < ((k : ℤ) : ℝ) := by
      rw [Int.cast_natCast, div_lt_iff₀ (mul_pos hstep hγ)]
      linarith [(div_lt_iff₀ hγ).1 (hk ▸ div_lt_gridMuPlus (Ψ := Ψ) hυ hυγ)]
    have hk_real : (⌊υ / ((2 : ℝ) ^ (1 - (n : ℤ)) * γ)⌋ : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast Int.add_one_le_of_lt (Int.floor_lt.2 hk_div)
    rw [hk, dyadicMuPlus_def]; linarith [mul_le_mul_of_nonneg_left hk_real hstep.le]

/-- Chord slope $\delta = (\gamma - \upsilon) / (\mu^- - 1)$ connecting $(\mu^-, \gamma)$ and
$(1, \upsilon)$. -/
noncomputable def roundingSlopeDelta (μMinus γ υ : ℝ) : ℝ := (γ - υ) / (μMinus - 1)

/-- Defining formula of `roundingSlopeDelta`. -/
theorem roundingSlopeDelta_def (μMinus γ υ : ℝ) :
    roundingSlopeDelta μMinus γ υ = (γ - υ) / (μMinus - 1) := by rfl

/-- Adjacent-threshold slope $\varepsilon = (\gamma - \upsilon / \mu^+) / (\mu^- - \mu^+)$. -/
noncomputable def roundingSlopeEps (μMinus μPlus γ υ : ℝ) : ℝ :=
  (γ - υ / μPlus) / (μMinus - μPlus)

/-- Defining formula of `roundingSlopeEps`. -/
theorem roundingSlopeEps_def (μMinus μPlus γ υ : ℝ) :
    roundingSlopeEps μMinus μPlus γ υ = (γ - υ / μPlus) / (μMinus - μPlus) := by rfl

/-- Hyperbola secant slope $(\upsilon / \mu^+ - \upsilon) / (\mu^+ - 1)$. -/
noncomputable def roundingSlopeSecant (μPlus υ : ℝ) : ℝ := (υ / μPlus - υ) / (μPlus - 1)

/-- Defining formula of `roundingSlopeSecant`. -/
theorem roundingSlopeSecant_def (μPlus υ : ℝ) :
    roundingSlopeSecant μPlus υ = (υ / μPlus - υ) / (μPlus - 1) := by rfl

/-- When $\mu^+ = 1$, the slopes $\delta$ and $\varepsilon$ coincide identically. -/
theorem roundingSlopeDelta_eq_roundingSlopeEps_of_eq_one {μMinus μPlus γ υ : ℝ} (h : μPlus = 1) :
    roundingSlopeDelta μMinus γ υ = roundingSlopeEps μMinus μPlus γ υ := by
  subst h; simp [roundingSlopeDelta_def, roundingSlopeEps_def]

/-- If $\mu^+ \le 1$ and $\delta < \varepsilon$, then necessarily $\mu^+ < 1$. -/
theorem lt_one_of_roundingSlopeDelta_lt_roundingSlopeEps {μMinus μPlus γ υ : ℝ} (hμ1 : μPlus ≤ 1)
    (hlt : roundingSlopeDelta μMinus γ υ < roundingSlopeEps μMinus μPlus γ υ) : μPlus < 1 :=
  lt_of_le_of_ne hμ1 fun h ↦ hlt.ne (roundingSlopeDelta_eq_roundingSlopeEps_of_eq_one h)

/-- Simplification `roundingSlopeSecant μPlus υ = -υ / μPlus` for $0 < \mu^+$ and $\mu^+ \ne 1$. -/
theorem roundingSlopeSecant_eq_neg_div {μPlus υ : ℝ} (hpos : 0 < μPlus) (hne : μPlus ≠ 1) :
    roundingSlopeSecant μPlus υ = -υ / μPlus := by
  have h0 : μPlus ≠ 0 := hpos.ne'; have h1 : μPlus - 1 ≠ 0 := sub_ne_zero.2 hne
  rw [roundingSlopeSecant_def]; field_simp; ring

/-- Weighted slope-difference identity for $\mu^- < \mu^+ < 1$. -/
theorem roundingSlopeDelta_sub_roundingSlopeEps_mul {μMinus μPlus γ υ : ℝ}
    (hμμ : μMinus < μPlus) (hμ1 : μPlus < 1) :
    (1 - μMinus) * (roundingSlopeEps μMinus μPlus γ υ - roundingSlopeDelta μMinus γ υ) =
      (1 - μPlus) * (roundingSlopeEps μMinus μPlus γ υ - roundingSlopeSecant μPlus υ) := by
  have h1 : μMinus - 1 ≠ 0 := sub_ne_zero.2 (hμμ.trans hμ1).ne
  have h2 : μMinus - μPlus ≠ 0 := sub_ne_zero.2 hμμ.ne
  have h3 : μPlus - 1 ≠ 0 := sub_ne_zero.2 hμ1.ne
  rw [roundingSlopeDelta_def, roundingSlopeEps_def, roundingSlopeSecant_def]; field_simp; ring

/-- Equivalence of $\delta < \varepsilon$ with `roundingSlopeSecant μPlus υ < ε` for
$\mu^- < \mu^+ < 1$. -/
theorem roundingSlopeDelta_lt_roundingSlopeEps_iff {μMinus μPlus γ υ : ℝ}
    (hμμ : μMinus < μPlus) (hμ1 : μPlus < 1) :
    roundingSlopeDelta μMinus γ υ < roundingSlopeEps μMinus μPlus γ υ ↔
      roundingSlopeSecant μPlus υ < roundingSlopeEps μMinus μPlus γ υ := by
  have h1 : 0 < 1 - μMinus := sub_pos.2 (hμμ.trans hμ1)
  have h2 : 0 < 1 - μPlus := sub_pos.2 hμ1
  have hid := roundingSlopeDelta_sub_roundingSlopeEps_mul (γ := γ) (υ := υ) hμμ hμ1
  constructor <;> intro h
  · have hpos := mul_pos h1 (sub_pos.2 h)
    rw [hid] at hpos; exact sub_pos.1 (pos_of_mul_pos_right hpos h2.le)
  · have hpos := mul_pos h2 (sub_pos.2 h)
    rw [← hid] at hpos; exact sub_pos.1 (pos_of_mul_pos_right hpos h1.le)

/-- Factored residual between the Case 1 chord cut and $\upsilon / r$ for $r \ne 0$. -/
theorem roundingSlopeDelta_cut_sub_div {μMinus γ υ r : ℝ} (hr : r ≠ 0) :
    roundingSlopeDelta μMinus γ υ * (r - 1) + υ - υ / r =
      (r - 1) * (roundingSlopeDelta μMinus γ υ * r + υ) / r := by field_simp; ring

/-- Factored residual between the Case 2 secant cut and $\upsilon / r$ for $0 < \mu^+$,
$\mu^+ \ne 1$, and $r \ne 0$. -/
theorem roundingSlopeSecant_cut_sub_div {μPlus υ r : ℝ}
    (hpos : 0 < μPlus) (hne : μPlus ≠ 1) (hr : r ≠ 0) :
    roundingSlopeSecant μPlus υ * (r - 1) + υ - υ / r =
      υ * (1 - r) * (r - μPlus) / (μPlus * r) := by
  rw [roundingSlopeSecant_eq_neg_div hpos hne]
  have h0 : μPlus ≠ 0 := hpos.ne'; field_simp; ring

end ThresholdsAndSlopes

/-! ### Rounding-cut polyhedron, exact convex hull, and extreme points -/

section RoundingCutPolyhedron

/-- Regime-dispatched rounding-cut upper-envelope inequalities on $(r, f)$. -/
def SatisfiesRoundingCuts (μMinus μPlus γ υ r f : ℝ) : Prop :=
  (roundingSlopeEps μMinus μPlus γ υ ≤ roundingSlopeDelta μMinus γ υ →
      f ≤ roundingSlopeDelta μMinus γ υ * (r - 1) + υ) ∧
    (roundingSlopeDelta μMinus γ υ < roundingSlopeEps μMinus μPlus γ υ →
      f ≤ roundingSlopeEps μMinus μPlus γ υ * (r - μMinus) + γ ∧
        f ≤ roundingSlopeSecant μPlus υ * (r - 1) + υ)

/-- Defining condition of `SatisfiesRoundingCuts`. -/
theorem satisfiesRoundingCuts_def (μMinus μPlus γ υ r f : ℝ) :
    SatisfiesRoundingCuts μMinus μPlus γ υ r f ↔
      (roundingSlopeEps μMinus μPlus γ υ ≤ roundingSlopeDelta μMinus γ υ →
          f ≤ roundingSlopeDelta μMinus γ υ * (r - 1) + υ) ∧
        (roundingSlopeDelta μMinus γ υ < roundingSlopeEps μMinus μPlus γ υ →
          f ≤ roundingSlopeEps μMinus μPlus γ υ * (r - μMinus) + γ ∧
            f ≤ roundingSlopeSecant μPlus υ * (r - 1) + υ) := by rfl

/-- Characterization of `SatisfiesRoundingCuts` in Case 1 ($\varepsilon \le \delta$). -/
theorem satisfiesRoundingCuts_iff_of_le {μMinus μPlus γ υ r f : ℝ}
    (h : roundingSlopeEps μMinus μPlus γ υ ≤ roundingSlopeDelta μMinus γ υ) :
    SatisfiesRoundingCuts μMinus μPlus γ υ r f ↔
      f ≤ roundingSlopeDelta μMinus γ υ * (r - 1) + υ :=
  ⟨fun hc ↦ hc.1 h, fun hc ↦ ⟨fun _ ↦ hc, fun hlt ↦ False.elim (not_lt_of_ge h hlt)⟩⟩

/-- Characterization of `SatisfiesRoundingCuts` in Case 2 ($\delta < \varepsilon$). -/
theorem satisfiesRoundingCuts_iff_of_lt {μMinus μPlus γ υ r f : ℝ}
    (h : roundingSlopeDelta μMinus γ υ < roundingSlopeEps μMinus μPlus γ υ) :
    SatisfiesRoundingCuts μMinus μPlus γ υ r f ↔
      f ≤ roundingSlopeEps μMinus μPlus γ υ * (r - μMinus) + γ ∧
        f ≤ roundingSlopeSecant μPlus υ * (r - 1) + υ :=
  ⟨fun hc ↦ hc.2 h, fun hc ↦ ⟨fun hle ↦ False.elim (not_le_of_gt h hle), fun _ ↦ hc⟩⟩

/-- Two-dimensional rounding-cut polyhedron $Q(\mu^-, \mu^+, \gamma, \upsilon) \subseteq [0, 1]
\times [0, \gamma]$. -/
def roundingCutPolyhedron (μMinus μPlus γ υ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ γ ∧ p.1 ≤ 1 ∧
    SatisfiesRoundingCuts μMinus μPlus γ υ p.1 p.2}

/-- Defining formula of `roundingCutPolyhedron`. -/
theorem roundingCutPolyhedron_def (μMinus μPlus γ υ : ℝ) : roundingCutPolyhedron μMinus μPlus γ υ =
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ γ ∧ p.1 ≤ 1 ∧
      SatisfiesRoundingCuts μMinus μPlus γ υ p.1 p.2} := by rfl

@[grind =]
theorem mem_roundingCutPolyhedron_iff {μMinus μPlus γ υ : ℝ} {p : ℝ × ℝ} :
    p ∈ roundingCutPolyhedron μMinus μPlus γ υ ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ γ ∧ p.1 ≤ 1 ∧
        SatisfiesRoundingCuts μMinus μPlus γ υ p.1 p.2 := by rfl

private lemma affine_upper_convex {x₁ y₁ x₂ y₂ a b m c d : ℝ}
    (h₁ : y₁ ≤ m * (x₁ - c) + d) (h₂ : y₂ ≤ m * (x₂ - c) + d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * y₁ + b * y₂ ≤ m * (a * x₁ + b * x₂ - c) + d := by
  calc a * y₁ + b * y₂ ≤ a * (m * (x₁ - c) + d) + b * (m * (x₂ - c) + d) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = m * (a * x₁ + b * x₂ - (a + b) * c) + (a + b) * d := by ring
    _ = m * (a * x₁ + b * x₂ - c) + d := by rw [hab]; ring

/-- Convexity of `roundingCutPolyhedron μMinus μPlus γ υ` over $\mathbb{R}$. -/
theorem convex_roundingCutPolyhedron (μMinus μPlus γ υ : ℝ) :
    Convex ℝ (roundingCutPolyhedron μMinus μPlus γ υ) := by
  rintro p ⟨hp1, hp2, hpγ, hp1u, hpc⟩ q ⟨hq1, hq2, hqγ, hq1u, hqc⟩ a b ha hb hab
  simp only [mem_roundingCutPolyhedron_iff]; dsimp
  exact ⟨by positivity, by positivity, by nlinarith, by nlinarith,
    fun hle ↦ affine_upper_convex (hpc.1 hle) (hqc.1 hle) ha hb hab,
    fun hlt ↦ ⟨affine_upper_convex (hpc.2 hlt).1 (hqc.2 hlt).1 ha hb hab,
      affine_upper_convex (hpc.2 hlt).2 (hqc.2 hlt).2 ha hb hab⟩⟩

private lemma div_le_affine_of_mem_Icc {a r υ m c : ℝ}
    (ha : 0 < a) (har : a ≤ r) (hr1 : r ≤ 1) (hυ : 0 ≤ υ)
    (ha_val : υ / a ≤ m * a + c) (h1_val : υ ≤ m + c) : υ / r ≤ m * r + c := by
  have hr : 0 < r := ha.trans_le har
  rcases eq_or_lt_of_le hr1 with rfl | hlt1
  · simpa using h1_val
  · have ha1 : 0 < 1 - a := by linarith
    have hcomb : (1 - a) * (m * r + c) = (1 - r) * (m * a + c) + (r - a) * (m + c) := by ring
    have hstep1 : (1 - r) * (υ / a) + (r - a) * υ ≤ (1 - a) * (m * r + c) := by
      rw [hcomb]; exact add_le_add (mul_le_mul_of_nonneg_left ha_val (by linarith))
        (mul_le_mul_of_nonneg_left h1_val (by linarith))
    have hid : (1 - r) * (υ / a) + (r - a) * υ - (1 - a) * (υ / r) =
        υ * (1 - a) * (1 - r) * (r - a) / (a * r) := by field_simp [ha.ne', hr.ne']; ring
    have hnn : 0 ≤ υ * (1 - a) * (1 - r) * (r - a) / (a * r) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hυ ha1.le) (by linarith)) (by linarith))
        (mul_pos ha hr).le
    exact le_of_mul_le_mul_left (by linarith) ha1

private lemma case2_slope_props {μMinus μPlus γ υ : ℝ}
    (hμ0 : 0 ≤ μMinus) (hμμ : μMinus < μPlus) (hμ1 : μPlus ≤ 1)
    (hυ : 0 ≤ υ) (hυγ : υ < γ) (hγμ : υ / γ < μPlus)
    (hcase : roundingSlopeDelta μMinus γ υ < roundingSlopeEps μMinus μPlus γ υ) :
    0 < γ ∧ 0 < μPlus ∧ μPlus < 1 ∧ υ / μPlus < γ ∧ roundingSlopeEps μMinus μPlus γ υ < 0 ∧
      roundingSlopeSecant μPlus υ < roundingSlopeEps μMinus μPlus γ υ ∧
      roundingSlopeEps μMinus μPlus γ υ * (μPlus - μMinus) + γ = υ / μPlus ∧
      roundingSlopeSecant μPlus υ * (μPlus - 1) + υ = υ / μPlus := by
  have hγ : 0 < γ := lt_of_le_of_lt hυ hυγ
  have hμPpos : 0 < μPlus := hμ0.trans_lt hμμ
  have hμP1 : μPlus < 1 := lt_one_of_roundingSlopeDelta_lt_roundingSlopeEps hμ1 hcase
  have hυ_lt : υ / μPlus < γ := by rw [div_lt_iff₀ hμPpos]; linarith [(div_lt_iff₀ hγ).1 hγμ]
  have hne : μMinus - μPlus ≠ 0 := sub_ne_zero.2 hμμ.ne
  exact ⟨hγ, hμPpos, hμP1, hυ_lt, div_neg_of_pos_of_neg (sub_pos.2 hυ_lt) (sub_neg.2 hμμ),
    (roundingSlopeDelta_lt_roundingSlopeEps_iff hμμ hμP1).1 hcase,
    by rw [roundingSlopeEps_def]; field_simp; ring,
    by rw [roundingSlopeSecant_def, div_mul_cancel₀ _ (sub_ne_zero.2 hμP1.ne)]; ring⟩

/-- Inclusion `discreteBilinearSet Ψ γ υ ⊆ roundingCutPolyhedron` when $\Psi \subseteq [0, 1]$ and
$0 \le \upsilon < \gamma$. -/
theorem discreteBilinearSet_subset_roundingCutPolyhedron {Ψ : Finset ℝ} {γ υ : ℝ}
    (hΨ : ∀ r ∈ Ψ, 0 ≤ r ∧ r ≤ 1) (hυ : 0 ≤ υ) (hυγ : υ < γ) :
    discreteBilinearSet Ψ γ υ ⊆
      roundingCutPolyhedron (gridMuMinus Ψ γ υ) (gridMuPlus Ψ γ υ) γ υ := by
  rintro ⟨r, f⟩ ⟨hr0, hf0, hfγ, hfr, hrΨ⟩
  have hγ : 0 < γ := lt_of_le_of_lt hυ hυγ; have hr1 : r ≤ 1 := (hΨ r hrΨ).2
  set μM := gridMuMinus Ψ γ υ; set μP := gridMuPlus Ψ γ υ
  have hμμ : μM < μP := gridMuMinus_lt_gridMuPlus hυ hυγ
  have hμM1 : μM < 1 := gridMuMinus_lt_one hυ hυγ
  have hμPpos : 0 < μP := gridMuPlus_pos hυ hυγ
  have hυ_lt_γμP : υ / μP < γ := by
    rw [div_lt_iff₀ hμPpos]; linarith [(div_lt_iff₀ hγ).1 (div_lt_gridMuPlus (Ψ := Ψ) hυ hυγ)]
  have hδ_neg : roundingSlopeDelta μM γ υ < 0 :=
    div_neg_of_pos_of_neg (sub_pos.2 hυγ) (sub_neg.2 hμM1)
  have hε_neg : roundingSlopeEps μM μP γ υ < 0 :=
    div_neg_of_pos_of_neg (sub_pos.2 hυ_lt_γμP) (sub_neg.2 hμμ)
  have hδ_at_μM : roundingSlopeDelta μM γ υ * (μM - 1) + υ = γ := by
    rw [roundingSlopeDelta_def, div_mul_cancel₀ _ (sub_ne_zero.2 hμM1.ne)]; ring
  have hε_at_μP : roundingSlopeEps μM μP γ υ * (μP - μM) + γ = υ / μP := by
    have hne : μM - μP ≠ 0 := sub_ne_zero.2 hμμ.ne; rw [roundingSlopeEps_def]; field_simp; ring
  refine ⟨hr0, hf0, hfγ, hr1, ?_⟩
  rcases le_gridMuMinus_or_gridMuPlus_le (γ := γ) (υ := υ) hrΨ with hr_le | hr_ge
  · refine ⟨fun _ ↦ by linarith [mul_nonneg_of_nonpos_of_nonpos hδ_neg.le (sub_nonpos.2 hr_le)],
      fun hlt ↦ ⟨by linarith [mul_nonneg_of_nonpos_of_nonpos hε_neg.le (sub_nonpos.2 hr_le)], ?_⟩⟩
    have hμP_le_1 : μP ≤ 1 := by
      dsimp only [μP]; rw [gridMuPlus_def]; split_ifs with hne
      · rcases hne with ⟨x, hx⟩
        exact (Finset.min'_le _ _ hx).trans (hΨ x (Finset.mem_filter.1 hx).1).2
      · exact le_rfl
    have hμP1 : μP < 1 := lt_one_of_roundingSlopeDelta_lt_roundingSlopeEps hμP_le_1 hlt
    have hs_lt_ε := (roundingSlopeDelta_lt_roundingSlopeEps_iff hμμ hμP1).1 hlt
    have hs_at_μP : roundingSlopeSecant μP υ * (μP - 1) + υ = υ / μP := by
      rw [roundingSlopeSecant_def, div_mul_cancel₀ _ (sub_ne_zero.2 hμP1.ne)]; ring
    linarith [mul_lt_mul_of_neg_right hs_lt_ε (sub_neg.2 (hr_le.trans_lt hμμ)),
      mul_nonneg_of_nonpos_of_nonpos hε_neg.le (sub_nonpos.2 hr_le)]
  · have hf_div : f ≤ υ / r := (le_div_iff₀ (hμPpos.trans_le hr_ge)).2 hfr
    refine ⟨fun hle ↦ hf_div.trans ?_, fun hlt ↦ ⟨hf_div.trans ?_, hf_div.trans ?_⟩⟩
    · have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.2 hμμ).le
      linarith [div_le_affine_of_mem_Icc hμPpos hr_ge hr1 hυ (m := roundingSlopeDelta μM γ υ)
        (c := υ - roundingSlopeDelta μM γ υ) (by linarith) (by linarith)]
    · have hmul := mul_lt_mul_of_pos_right hlt (sub_pos.2 hμM1)
      linarith [div_le_affine_of_mem_Icc hμPpos hr_ge hr1 hυ (m := roundingSlopeEps μM μP γ υ)
        (c := γ - roundingSlopeEps μM μP γ υ * μM) (by linarith) (by linarith)]
    · have hμP1 : μP < 1 := lt_one_of_roundingSlopeDelta_lt_roundingSlopeEps (hr_ge.trans hr1) hlt
      have hs_at_μP : roundingSlopeSecant μP υ * (μP - 1) + υ = υ / μP := by
        rw [roundingSlopeSecant_def, div_mul_cancel₀ _ (sub_ne_zero.2 hμP1.ne)]; ring
      linarith [div_le_affine_of_mem_Icc hμPpos hr_ge hr1 hυ (m := roundingSlopeSecant μP υ)
        (c := υ - roundingSlopeSecant μP υ) (by linarith) (by linarith)]

private lemma convex_mem_segment_of_le {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    {x₁ x₂ y₁ y₂ r : ℝ} (hp₁ : (x₁, y₁) ∈ C) (hp₂ : (x₂, y₂) ∈ C)
    (hx₁ : x₁ ≤ r) (hx₂ : r ≤ x₂) (hlt : x₁ < x₂) :
    (r, ((x₂ - r) / (x₂ - x₁)) * y₁ + ((r - x₁) / (x₂ - x₁)) * y₂) ∈ C := by
  have hpos : 0 < x₂ - x₁ := sub_pos.2 hlt
  have ha : 0 ≤ (x₂ - r) / (x₂ - x₁) := div_nonneg (sub_nonneg.2 hx₂) hpos.le
  have hb : 0 ≤ (r - x₁) / (x₂ - x₁) := div_nonneg (sub_nonneg.2 hx₁) hpos.le
  have hab : (x₂ - r) / (x₂ - x₁) + (r - x₁) / (x₂ - x₁) = 1 := by field_simp [hpos.ne']; ring
  have heq : ((x₂ - r) / (x₂ - x₁)) • (x₁, y₁) + ((r - x₁) / (x₂ - x₁)) • (x₂, y₂) =
      (r, ((x₂ - r) / (x₂ - x₁)) * y₁ + ((r - x₁) / (x₂ - x₁)) * y₂) := by
    refine Prod.ext ?_ rfl; dsimp; field_simp [hpos.ne']; ring
  exact heq ▸ hC hp₁ hp₂ ha hb hab

private lemma convex_mem_vertical_of_le {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    {r f Y : ℝ} (h0 : (r, 0) ∈ C) (hY : (r, Y) ∈ C) (hf0 : 0 ≤ f) (hfY : f ≤ Y) : (r, f) ∈ C := by
  by_cases hY0 : Y = 0
  · subst hY0; rwa [le_antisymm hfY hf0]
  · have hYpos : 0 < Y := lt_of_le_of_ne (hf0.trans hfY) (Ne.symm hY0)
    have ha : 0 ≤ (Y - f) / Y := div_nonneg (sub_nonneg.2 hfY) hYpos.le
    have hb : 0 ≤ f / Y := div_nonneg hf0 hYpos.le
    have hab : (Y - f) / Y + f / Y = 1 := by field_simp [hYpos.ne']; ring
    have heq : ((Y - f) / Y) • (r, (0 : ℝ)) + (f / Y) • (r, Y) = (r, f) := by
      refine Prod.ext ?_ ?_ <;> (dsimp; field_simp [hYpos.ne']; ring)
    exact heq ▸ hC h0 hY ha hb hab

private lemma convex_mem_under_chord {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    {x₁ x₂ y₁ y₂ r f Y : ℝ} (hr_base : (r, (0 : ℝ)) ∈ C)
    (hp₁ : (x₁, y₁) ∈ C) (hp₂ : (x₂, y₂) ∈ C)
    (hx₁ : x₁ ≤ r) (hx₂ : r ≤ x₂) (hlt : x₁ < x₂) (hf0 : 0 ≤ f) (hfY : f ≤ Y)
    (hY : ((x₂ - r) / (x₂ - x₁)) * y₁ + ((r - x₁) / (x₂ - x₁)) * y₂ = Y) : (r, f) ∈ C := by
  have hseg := convex_mem_segment_of_le hC hp₁ hp₂ hx₁ hx₂ hlt
  rw [hY] at hseg; exact convex_mem_vertical_of_le hC hr_base hseg hf0 hfY

private lemma base_mem_convexHull_of_corners {V : Set (ℝ × ℝ)} {r : ℝ}
    (h00 : ((0 : ℝ), (0 : ℝ)) ∈ V) (h10 : ((1 : ℝ), (0 : ℝ)) ∈ V)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : (r, (0 : ℝ)) ∈ convexHull ℝ V := by
  simpa using convex_mem_segment_of_le (convex_convexHull ℝ V)
    (subset_convexHull ℝ V h00) (subset_convexHull ℝ V h10) hr0 hr1 zero_lt_one

private lemma left_strip_mem_convexHull {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    {μMinus γ r f : ℝ} (hr_base : (r, (0 : ℝ)) ∈ C)
    (hv0γ : ((0 : ℝ), γ) ∈ C) (hvμγ : (μMinus, γ) ∈ C)
    (hμ0 : 0 ≤ μMinus) (hr0 : 0 ≤ r) (hr_le : r ≤ μMinus)
    (hf0 : 0 ≤ f) (hfγ : f ≤ γ) : (r, f) ∈ C := by
  rcases eq_or_lt_of_le hμ0 with hμz | hμpos
  · have hr_eq : r = 0 := le_antisymm (hr_le.trans_eq hμz.symm) hr0
    subst hr_eq; exact convex_mem_vertical_of_le hC hr_base hv0γ hf0 hfγ
  · exact convex_mem_under_chord hC hr_base hv0γ hvμγ hr0 hr_le hμpos hf0 hfγ
      (by field_simp [hμpos.ne']; ring)

/-- Explicit five-vertex convex-hull description of `roundingCutPolyhedron` in Case 1
($\varepsilon \le \delta$). -/
theorem roundingCutPolyhedron_eq_convexHull_case1 {μMinus μPlus γ υ : ℝ}
    (hμ0 : 0 ≤ μMinus) (hμ1 : μMinus < 1) (hυ : 0 ≤ υ) (hυγ : υ < γ)
    (hcase : roundingSlopeEps μMinus μPlus γ υ ≤ roundingSlopeDelta μMinus γ υ) :
    roundingCutPolyhedron μMinus μPlus γ υ =
      convexHull ℝ {(0, 0), (0, γ), (μMinus, γ), (1, υ), (1, 0)} := by
  set V : Set (ℝ × ℝ) := {(0, 0), (0, γ), (μMinus, γ), (1, υ), (1, 0)}
  have hδ_neg : roundingSlopeDelta μMinus γ υ < 0 :=
    div_neg_of_pos_of_neg (sub_pos.2 hυγ) (sub_neg.2 hμ1)
  have hδ_at_μ : roundingSlopeDelta μMinus γ υ * (μMinus - 1) + υ = γ := by
    rw [roundingSlopeDelta_def, div_mul_cancel₀ _ (sub_ne_zero.2 hμ1.ne)]; ring
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_roundingCutPolyhedron _ _ _ _))
  · rintro ⟨r, f⟩ ⟨hr0, hf0, hfγ, hr1, hcuts⟩
    have hC : Convex ℝ (convexHull ℝ V) := convex_convexHull ℝ V
    have hr_base := base_mem_convexHull_of_corners (V := V) (by simp [V]) (by simp [V]) hr0 hr1
    have hvμγ : (μMinus, γ) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hv1υ : ((1 : ℝ), υ) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    rcases le_or_gt r μMinus with hr_le | hr_gt
    · exact left_strip_mem_convexHull hC hr_base (subset_convexHull ℝ V (by simp [V]))
        hvμγ hμ0 hr0 hr_le hf0 hfγ
    · refine convex_mem_under_chord hC hr_base hvμγ hv1υ hr_gt.le hr1 hμ1 hf0 (hcuts.1 hcase) ?_
      have h1 : 1 - μMinus ≠ 0 := (sub_pos.2 hμ1).ne'
      have h2 : μMinus - 1 ≠ 0 := sub_ne_zero.2 hμ1.ne
      rw [roundingSlopeDelta_def]; field_simp; ring
  · intro p hp; simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, (satisfiesRoundingCuts_iff_of_le hcase).2 ?_⟩ <;>
      linarith [mul_nonneg_of_nonpos_of_nonpos hδ_neg.le (sub_nonpos.2 hμ0)]

/-- Explicit six-vertex convex-hull description of `roundingCutPolyhedron` in Case 2
($\delta < \varepsilon$). -/
theorem roundingCutPolyhedron_eq_convexHull_case2 {μMinus μPlus γ υ : ℝ}
    (hμ0 : 0 ≤ μMinus) (hμμ : μMinus < μPlus) (hμ1 : μPlus ≤ 1)
    (hυ : 0 ≤ υ) (hυγ : υ < γ) (hγμ : υ / γ < μPlus)
    (hcase : roundingSlopeDelta μMinus γ υ < roundingSlopeEps μMinus μPlus γ υ) :
    roundingCutPolyhedron μMinus μPlus γ υ =
      convexHull ℝ {(0, 0), (0, γ), (μMinus, γ), (1, υ), (1, 0), (μPlus, υ / μPlus)} := by
  set V : Set (ℝ × ℝ) := {(0, 0), (0, γ), (μMinus, γ), (1, υ), (1, 0), (μPlus, υ / μPlus)}
  rcases case2_slope_props hμ0 hμμ hμ1 hυ hυγ hγμ hcase with
    ⟨hγ, hμPpos, hμP1, hυ_lt_γμP, hε_neg, hs_lt_ε, hε_at_μP, hs_at_μP⟩
  have hμM1 : μMinus < 1 := hμμ.trans hμP1
  have hδ_at_μ : roundingSlopeDelta μMinus γ υ * (μMinus - 1) + υ = γ := by
    rw [roundingSlopeDelta_def, div_mul_cancel₀ _ (sub_ne_zero.2 hμM1.ne)]; ring
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_roundingCutPolyhedron _ _ _ _))
  · rintro ⟨r, f⟩ ⟨hr0, hf0, hfγ, hr1, hcuts⟩; rcases hcuts.2 hcase with ⟨hcut2, hcut3⟩
    have hC : Convex ℝ (convexHull ℝ V) := convex_convexHull ℝ V
    have hvμγ : (μMinus, γ) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hvP : (μPlus, υ / μPlus) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hv1υ : ((1 : ℝ), υ) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hr_base := base_mem_convexHull_of_corners (V := V) (by simp [V]) (by simp [V]) hr0 hr1
    rcases le_or_gt r μMinus with hr_le | hr_gt
    · exact left_strip_mem_convexHull hC hr_base (subset_convexHull ℝ V (by simp [V]))
        hvμγ hμ0 hr0 hr_le hf0 hfγ
    · rcases le_or_gt r μPlus with hr_leP | hr_gtP
      · refine convex_mem_under_chord hC hr_base hvμγ hvP hr_gt.le hr_leP hμμ hf0 hcut2 ?_
        have h1 : μPlus - μMinus ≠ 0 := (sub_pos.2 hμμ).ne'
        have h2 : μMinus - μPlus ≠ 0 := sub_ne_zero.2 hμμ.ne
        rw [roundingSlopeEps_def]; field_simp; ring
      · refine convex_mem_under_chord hC hr_base hvP hv1υ hr_gtP.le hr1 hμP1 hf0 hcut3 ?_
        have h1 : 1 - μPlus ≠ 0 := (sub_pos.2 hμP1).ne'
        have h2 : μPlus - 1 ≠ 0 := sub_ne_zero.2 hμP1.ne
        rw [roundingSlopeSecant_def]; field_simp; ring
  · intro p hp
    have hs_at_0 : γ ≤ roundingSlopeSecant μPlus υ * (0 - 1) + υ := by
      linarith [mul_lt_mul_of_neg_right hs_lt_ε (by linarith : 0 - μPlus < 0),
        mul_nonneg_of_nonpos_of_nonpos hε_neg.le (sub_nonpos.2 hμ0)]
    have hs_at_μ : γ ≤ roundingSlopeSecant μPlus υ * (μMinus - 1) + υ := by
      linarith [mul_lt_mul_of_neg_right hs_lt_ε (sub_neg.2 hμμ)]
    have hε_at_1 : υ ≤ roundingSlopeEps μMinus μPlus γ υ * (1 - μMinus) + γ := by
      linarith [mul_lt_mul_of_pos_right hcase (sub_pos.2 hμM1)]
    simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, le_rfl, hγ.le, zero_le_one, (satisfiesRoundingCuts_iff_of_lt hcase).2
        ⟨by linarith [mul_nonneg_of_nonpos_of_nonpos hε_neg.le (sub_nonpos.2 hμ0)], by linarith⟩⟩
    · exact ⟨le_rfl, hγ.le, le_rfl, zero_le_one, (satisfiesRoundingCuts_iff_of_lt hcase).2
        ⟨by linarith [mul_nonneg_of_nonpos_of_nonpos hε_neg.le (sub_nonpos.2 hμ0)], hs_at_0⟩⟩
    · exact ⟨hμ0, hγ.le, le_rfl, hμM1.le, (satisfiesRoundingCuts_iff_of_lt hcase).2
        ⟨by linarith, hs_at_μ⟩⟩
    · exact ⟨zero_le_one, hυ, hυγ.le, le_rfl, (satisfiesRoundingCuts_iff_of_lt hcase).2
        ⟨hε_at_1, by linarith⟩⟩
    · exact ⟨zero_le_one, le_rfl, hγ.le, le_rfl, (satisfiesRoundingCuts_iff_of_lt hcase).2
        ⟨by linarith, by linarith⟩⟩
    · exact ⟨hμPpos.le, div_nonneg hυ hμPpos.le, hυ_lt_γμP.le, hμ1,
        (satisfiesRoundingCuts_iff_of_lt hcase).2 ⟨by linarith, by linarith⟩⟩

/-- Reverse inclusion `roundingCutPolyhedron ⊆ convexHull ℝ (discreteBilinearSet Ψ γ υ)` when
$0, 1 \in \Psi$ and $0 \le \upsilon < \gamma$. -/
theorem roundingCutPolyhedron_subset_convexHull {Ψ : Finset ℝ} {γ υ : ℝ}
    (h0 : (0 : ℝ) ∈ Ψ) (h1 : (1 : ℝ) ∈ Ψ) (hυ : 0 ≤ υ) (hυγ : υ < γ) :
    roundingCutPolyhedron (gridMuMinus Ψ γ υ) (gridMuPlus Ψ γ υ) γ υ ⊆
      convexHull ℝ (discreteBilinearSet Ψ γ υ) := by
  have hγ : 0 < γ := lt_of_le_of_lt hυ hυγ
  set μM := gridMuMinus Ψ γ υ; set μP := gridMuPlus Ψ γ υ
  have hμ0 : 0 ≤ μM := gridMuMinus_nonneg h0 hυ hυγ
  have hμPpos : 0 < μP := gridMuPlus_pos hυ hυγ; have hγμ : υ / γ < μP := div_lt_gridMuPlus hυ hυγ
  have hp00 := mk_zero_mem_discreteBilinearSet h0 le_rfl hγ.le hυ
  have hp0γ : ((0 : ℝ), γ) ∈ discreteBilinearSet Ψ γ υ :=
    ⟨le_rfl, hγ.le, le_rfl, by simpa using hυ, h0⟩
  have hpμγ : (μM, γ) ∈ discreteBilinearSet Ψ γ υ :=
    ⟨hμ0, hγ.le, le_rfl, by linarith [(le_div_iff₀ hγ).1 (gridMuMinus_le_div (Ψ := Ψ) hυ hυγ)],
      gridMuMinus_mem h0 hυ hυγ⟩
  have hp1υ : ((1 : ℝ), υ) ∈ discreteBilinearSet Ψ γ υ :=
    ⟨zero_le_one, hυ, hυγ.le, by linarith, h1⟩
  have hp10 := mk_zero_mem_discreteBilinearSet h1 zero_le_one hγ.le hυ
  rcases le_or_gt (roundingSlopeEps μM μP γ υ) (roundingSlopeDelta μM γ υ) with hcase | hcase
  · rw [roundingCutPolyhedron_eq_convexHull_case1 hμ0 (gridMuMinus_lt_one hυ hυγ) hυ hυγ hcase]
    refine convexHull_mono fun p hp ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl; exacts [hp00, hp0γ, hpμγ, hp1υ, hp10]
  · rw [roundingCutPolyhedron_eq_convexHull_case2 hμ0 (gridMuMinus_lt_gridMuPlus hυ hυγ)
      (gridMuPlus_le_one h1 hυ hυγ) hυ hυγ hγμ hcase]
    have hυ_lt : υ / μP < γ := by rw [div_lt_iff₀ hμPpos]; linarith [(div_lt_iff₀ hγ).1 hγμ]
    have hpP : (μP, υ / μP) ∈ discreteBilinearSet Ψ γ υ :=
      ⟨hμPpos.le, div_nonneg hυ hμPpos.le, hυ_lt.le,
        by rw [div_mul_cancel₀ _ hμPpos.ne'], gridMuPlus_mem h1 hυ hυγ⟩
    refine convexHull_mono fun p hp ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl; exacts [hp00, hp0γ, hpμγ, hp1υ, hp10, hpP]

/-- **Exact Convex Hull Theorem for Mixed-Discrete Upper-Bounded Bilinear Sets**:
for $0, 1 \in \Psi \subseteq [0, 1]$ and $0 \le \upsilon < \gamma$,
`convexHull ℝ (discreteBilinearSet Ψ γ υ)` equals `roundingCutPolyhedron`. -/
theorem convexHull_discreteBilinearSet_eq {Ψ : Finset ℝ} {γ υ : ℝ}
    (h0 : (0 : ℝ) ∈ Ψ) (h1 : (1 : ℝ) ∈ Ψ) (hΨ : ∀ r ∈ Ψ, 0 ≤ r ∧ r ≤ 1)
    (hυ : 0 ≤ υ) (hυγ : υ < γ) : convexHull ℝ (discreteBilinearSet Ψ γ υ) =
      roundingCutPolyhedron (gridMuMinus Ψ γ υ) (gridMuPlus Ψ γ υ) γ υ :=
  Set.Subset.antisymm
    (convexHull_min (discreteBilinearSet_subset_roundingCutPolyhedron hΨ hυ hυγ)
      (convex_roundingCutPolyhedron _ _ _ _))
    (roundingCutPolyhedron_subset_convexHull h0 h1 hυ hυγ)

/-- Closed-form convex hull of `discreteBilinearSet Ψ γ υ` on a uniform dyadic grid of resolution
$n \ge 1$ when $0 \le \upsilon < \gamma$. -/
theorem convexHull_discreteBilinearSet_eq_dyadic {Ψ : Finset ℝ} {n : ℕ} {γ υ : ℝ}
    (hgrid : ∀ r : ℝ, r ∈ Ψ ↔ ∃ k : ℕ, k ≤ 2 ^ (n - 1) ∧ r = (k : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ)))
    (hn : 1 ≤ n) (hυ : 0 ≤ υ) (hυγ : υ < γ) : convexHull ℝ (discreteBilinearSet Ψ γ υ) =
      roundingCutPolyhedron (dyadicMuMinus n γ υ) (dyadicMuPlus n γ υ) γ υ := by
  have hstep : 0 < (2 : ℝ) ^ (1 - (n : ℤ)) := zpow_pos zero_lt_two _
  have h0 : (0 : ℝ) ∈ Ψ := (hgrid 0).2 ⟨0, Nat.zero_le _, by simp⟩
  have h1 : (1 : ℝ) ∈ Ψ :=
    (hgrid 1).2 ⟨2 ^ (n - 1), le_rfl, (two_pow_sub_one_mul_zpow hn).symm⟩
  have hΨ : ∀ r ∈ Ψ, 0 ≤ r ∧ r ≤ 1 := fun r hr ↦ by
    rcases (hgrid r).1 hr with ⟨k, hk, rfl⟩
    exact ⟨mul_nonneg (Nat.cast_nonneg k) hstep.le,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hstep.le).trans_eq
        (two_pow_sub_one_mul_zpow hn)⟩
  rw [convexHull_discreteBilinearSet_eq h0 h1 hΨ hυ hυγ,
    gridMuMinus_eq_dyadicMuMinus hgrid hn hυ hυγ, gridMuPlus_eq_dyadicMuPlus hgrid hn hυ hυγ]

private lemma mem_extremePoints_of_linear_unique {S : Set (ℝ × ℝ)} {v : ℝ × ℝ}
    (hv : v ∈ S) (c₁ c₂ : ℝ)
    (hle : ∀ p ∈ S, c₁ * p.1 + c₂ * p.2 ≤ c₁ * v.1 + c₂ * v.2)
    (heq : ∀ p ∈ S, c₁ * p.1 + c₂ * p.2 = c₁ * v.1 + c₂ * v.2 → p = v) :
    v ∈ S.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.2 ⟨hv, fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, hab, hp⟩ ↦ ?_⟩
  have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp; dsimp at h1 h2
  have hb1 := hle p₁ hp₁; have hb2 := hle p₂ hp₂
  have hcomb : a * (c₁ * p₁.1 + c₂ * p₁.2) + b * (c₁ * p₂.1 + c₂ * p₂.2) =
      c₁ * v.1 + c₂ * v.2 := by rw [← h1, ← h2]; ring
  refine heq p₁ hp₁ (le_antisymm hb1 ?_); by_contra hlt; push Not at hlt
  have hsum : a * (c₁ * v.1 + c₂ * v.2) + b * (c₁ * v.1 + c₂ * v.2) =
      c₁ * v.1 + c₂ * v.2 := by rw [← add_mul, hab, one_mul]
  linarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left hb2 hb.le]

private lemma box_corner_mem_extremePoints {μMinus μPlus γ υ : ℝ}
    (h00 : ((0 : ℝ), (0 : ℝ)) ∈ roundingCutPolyhedron μMinus μPlus γ υ)
    (h0γ : ((0 : ℝ), γ) ∈ roundingCutPolyhedron μMinus μPlus γ υ)
    (h10 : ((1 : ℝ), (0 : ℝ)) ∈ roundingCutPolyhedron μMinus μPlus γ υ) :
    ((0 : ℝ), (0 : ℝ)) ∈ (roundingCutPolyhedron μMinus μPlus γ υ).extremePoints ℝ ∧
      ((0 : ℝ), γ) ∈ (roundingCutPolyhedron μMinus μPlus γ υ).extremePoints ℝ ∧
      ((1 : ℝ), (0 : ℝ)) ∈ (roundingCutPolyhedron μMinus μPlus γ υ).extremePoints ℝ :=
  ⟨mem_extremePoints_of_linear_unique h00 (-1) (-1) (fun p hp ↦ by dsimp; linarith [hp.1, hp.2.1])
      (fun p hp heq ↦ by dsimp at heq; ext <;> dsimp <;> linarith [hp.1, hp.2.1]),
    mem_extremePoints_of_linear_unique h0γ (-1) 1 (fun p hp ↦ by dsimp; linarith [hp.1, hp.2.2.1])
      (fun p hp heq ↦ by dsimp at heq; ext <;> dsimp <;> linarith [hp.1, hp.2.2.1]),
    mem_extremePoints_of_linear_unique h10 1 (-1)
      (fun p hp ↦ by dsimp; linarith [hp.2.1, hp.2.2.2.1])
      (fun p hp heq ↦ by dsimp at heq; ext <;> dsimp <;> linarith [hp.2.1, hp.2.2.2.1])⟩

private lemma left_cut_vertex_mem_extremePoints {S : Set (ℝ × ℝ)} {s μMinus γ : ℝ}
    (hv : (μMinus, γ) ∈ S) (hs : s < 0)
    (hbnd : ∀ p ∈ S, p.2 ≤ γ ∧ p.2 ≤ s * (p.1 - μMinus) + γ) : (μMinus, γ) ∈ S.extremePoints ℝ := by
  refine mem_extremePoints_of_linear_unique hv (-s) 2
    (fun p hp ↦ by dsimp; linarith [(hbnd p hp).1, (hbnd p hp).2]) (fun p hp heq ↦ ?_)
  dsimp at heq; rcases hbnd p hp with ⟨hfγ, hcut⟩
  have hmul_eq : s * (p.1 - μMinus) = 0 := by linarith
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 hmul_eq).resolve_left hs.ne)) (by linarith)

private lemma right_cut_vertex_mem_extremePoints {S : Set (ℝ × ℝ)} {s υ : ℝ}
    (hv : ((1 : ℝ), υ) ∈ S) (hbnd : ∀ p ∈ S, p.1 ≤ 1 ∧ p.2 ≤ s * (p.1 - 1) + υ) :
    ((1 : ℝ), υ) ∈ S.extremePoints ℝ := by
  refine mem_extremePoints_of_linear_unique hv (1 - s) 1 (fun p hp ↦ ?_) (fun p hp heq ↦ ?_)
  · rcases hbnd p hp with ⟨hr1, hcut⟩
    dsimp; linarith
  · rcases hbnd p hp with ⟨hr1, hcut⟩; dsimp at heq
    have hid : (1 - s) * p.1 + 1 * p.2 - ((1 - s) * (1 : ℝ) + 1 * υ) =
        (p.1 - 1) + (p.2 - (s * (p.1 - 1) + υ)) := by ring
    have hr_eq : p.1 = 1 := by linarith
    exact Prod.ext hr_eq (by rw [hr_eq] at heq; linarith)

/-- Exact extreme-point set of `roundingCutPolyhedron` in Case 1 ($\varepsilon \le \delta$). -/
theorem extremePoints_roundingCutPolyhedron_eq_case1 {μMinus μPlus γ υ : ℝ}
    (hμ0 : 0 ≤ μMinus) (hμ1 : μMinus < 1) (hυ : 0 ≤ υ) (hυγ : υ < γ)
    (hcase : roundingSlopeEps μMinus μPlus γ υ ≤ roundingSlopeDelta μMinus γ υ) :
    (roundingCutPolyhedron μMinus μPlus γ υ).extremePoints ℝ =
      {(0, 0), (0, γ), (μMinus, γ), (1, υ), (1, 0)} := by
  set Q := roundingCutPolyhedron μMinus μPlus γ υ
  set V : Set (ℝ × ℝ) := {(0, 0), (0, γ), (μMinus, γ), (1, υ), (1, 0)}
  have hQeq : Q = convexHull ℝ V := roundingCutPolyhedron_eq_convexHull_case1 hμ0 hμ1 hυ hυγ hcase
  have hVsub : V ⊆ Q := hQeq ▸ subset_convexHull ℝ V
  have hδ_neg : roundingSlopeDelta μMinus γ υ < 0 :=
    div_neg_of_pos_of_neg (sub_pos.2 hυγ) (sub_neg.2 hμ1)
  have hδ_at_μ : roundingSlopeDelta μMinus γ υ * (μMinus - 1) + υ = γ := by
    rw [roundingSlopeDelta_def, div_mul_cancel₀ _ (sub_ne_zero.2 hμ1.ne)]; ring
  rcases box_corner_mem_extremePoints (hVsub (by simp [V])) (hVsub (by simp [V]))
    (hVsub (by simp [V])) with ⟨he00, he0γ, he10⟩
  refine Set.Subset.antisymm (hQeq ▸ extremePoints_convexHull_subset) fun v hv ↦ ?_
  simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  exacts [he00, he0γ,
    left_cut_vertex_mem_extremePoints (hVsub (by simp [V])) hδ_neg
      fun p hp ↦ ⟨hp.2.2.1, by linarith [hp.2.2.2.2.1 hcase]⟩,
    right_cut_vertex_mem_extremePoints (hVsub (by simp [V]))
      fun p hp ↦ ⟨hp.2.2.2.1, hp.2.2.2.2.1 hcase⟩, he10]

/-- Exact extreme-point set of `roundingCutPolyhedron` in Case 2 ($\delta < \varepsilon$). -/
theorem extremePoints_roundingCutPolyhedron_eq_case2 {μMinus μPlus γ υ : ℝ}
    (hμ0 : 0 ≤ μMinus) (hμμ : μMinus < μPlus) (hμ1 : μPlus ≤ 1)
    (hυ : 0 ≤ υ) (hυγ : υ < γ) (hγμ : υ / γ < μPlus)
    (hcase : roundingSlopeDelta μMinus γ υ < roundingSlopeEps μMinus μPlus γ υ) :
    (roundingCutPolyhedron μMinus μPlus γ υ).extremePoints ℝ =
      {(0, 0), (0, γ), (μMinus, γ), (1, υ), (1, 0), (μPlus, υ / μPlus)} := by
  set Q := roundingCutPolyhedron μMinus μPlus γ υ
  set V : Set (ℝ × ℝ) := {(0, 0), (0, γ), (μMinus, γ), (1, υ), (1, 0), (μPlus, υ / μPlus)}
  have hQeq : Q = convexHull ℝ V :=
    roundingCutPolyhedron_eq_convexHull_case2 hμ0 hμμ hμ1 hυ hυγ hγμ hcase
  have hVsub : V ⊆ Q := hQeq ▸ subset_convexHull ℝ V
  rcases case2_slope_props hμ0 hμμ hμ1 hυ hυγ hγμ hcase with
    ⟨-, -, -, -, hε_neg, hs_lt_ε, hε_at_μP, hs_at_μP⟩
  rcases box_corner_mem_extremePoints (hVsub (by simp [V])) (hVsub (by simp [V]))
    (hVsub (by simp [V])) with ⟨he00, he0γ, he10⟩
  refine Set.Subset.antisymm (hQeq ▸ extremePoints_convexHull_subset) fun v hv ↦ ?_
  simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact he00
  · exact he0γ
  · exact left_cut_vertex_mem_extremePoints (hVsub (by simp [V])) hε_neg
      fun p hp ↦ ⟨hp.2.2.1, (hp.2.2.2.2.2 hcase).1⟩
  · exact right_cut_vertex_mem_extremePoints (hVsub (by simp [V]))
      fun p hp ↦ ⟨hp.2.2.2.1, (hp.2.2.2.2.2 hcase).2⟩
  · exact he10
  · set m := (roundingSlopeSecant μPlus υ + roundingSlopeEps μMinus μPlus γ υ) / 2
    have hm1 : m < roundingSlopeEps μMinus μPlus γ υ := by dsimp [m]; linarith
    have hm2 : roundingSlopeSecant μPlus υ < m := by dsimp [m]; linarith
    refine mem_extremePoints_of_linear_unique (hVsub (by simp [V])) (-m) 1
      (fun p hp ↦ ?_) (fun p hp heq ↦ ?_)
    · dsimp; rcases hp.2.2.2.2.2 hcase with ⟨hc2, hc3⟩
      rcases le_or_gt p.1 μPlus with hleP | hgtP
      · linarith [mul_le_mul_of_nonpos_right hm1.le (sub_nonpos.2 hleP)]
      · linarith [mul_le_mul_of_nonneg_right hm2.le (sub_nonneg.2 hgtP.le)]
    · dsimp at heq; rcases hp.2.2.2.2.2 hcase with ⟨hc2, hc3⟩
      have hr_eq : p.1 = μPlus := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hltP | hgtP
        · linarith [mul_lt_mul_of_neg_right hm1 (sub_neg.2 hltP)]
        · linarith [mul_lt_mul_of_pos_right hm2 (sub_pos.2 hgtP)]
      exact Prod.ext hr_eq (by rw [hr_eq] at heq; linarith)

/-- Sharpness of $\upsilon < \gamma$: when $0 \le \gamma \le \upsilon$ and
$0, 1 \in \Psi \subseteq [0, 1]$, the convex hull collapses to $[0, 1] \times [0, \gamma]$. -/
theorem convexHull_discreteBilinearSet_eq_Icc_prod_of_le {Ψ : Finset ℝ} {γ υ : ℝ}
    (h0 : (0 : ℝ) ∈ Ψ) (h1 : (1 : ℝ) ∈ Ψ) (hΨ : ∀ r ∈ Ψ, 0 ≤ r ∧ r ≤ 1)
    (hγ : 0 ≤ γ) (hγυ : γ ≤ υ) :
    convexHull ℝ (discreteBilinearSet Ψ γ υ) = Set.Icc 0 1 ×ˢ Set.Icc 0 γ := by
  have hυ : 0 ≤ υ := hγ.trans hγυ
  refine Set.Subset.antisymm
    (convexHull_min (fun p hp ↦ ⟨⟨hp.1, (hΨ p.1 hp.2.2.2.2).2⟩, ⟨hp.2.1, hp.2.2.1⟩⟩)
      ((convex_Icc 0 1).prod (convex_Icc 0 γ))) ?_
  rintro ⟨r, f⟩ ⟨⟨hr0, hr1⟩, ⟨hf0, hfγ⟩⟩
  have hC : Convex ℝ (convexHull ℝ (discreteBilinearSet Ψ γ υ)) := convex_convexHull ℝ _
  have hv0γ : ((0 : ℝ), γ) ∈ convexHull ℝ (discreteBilinearSet Ψ γ υ) :=
    subset_convexHull ℝ _ ⟨le_rfl, hγ, le_rfl, by simpa using hυ, h0⟩
  have hv1γ : ((1 : ℝ), γ) ∈ convexHull ℝ (discreteBilinearSet Ψ γ υ) :=
    subset_convexHull ℝ _ ⟨zero_le_one, hγ, le_rfl, by simpa using hγυ, h1⟩
  have hr_base := base_mem_convexHull_of_corners
    (mk_zero_mem_discreteBilinearSet h0 le_rfl hγ hυ)
    (mk_zero_mem_discreteBilinearSet h1 zero_le_one hγ hυ) hr0 hr1
  exact convex_mem_under_chord hC hr_base hv0γ hv1γ hr0 hr1 zero_lt_one hf0 hfγ (by ring)

/-- In the nontrivial regime $0 \le \upsilon < \gamma$, $(1, \gamma)$ is strictly cut off by
`convexHull ℝ (discreteBilinearSet Ψ γ υ)`. -/
theorem one_gamma_notMem_convexHull_discreteBilinearSet {Ψ : Finset ℝ} {γ υ : ℝ}
    (h0 : (0 : ℝ) ∈ Ψ) (h1 : (1 : ℝ) ∈ Ψ) (hΨ : ∀ r ∈ Ψ, 0 ≤ r ∧ r ≤ 1)
    (hυ : 0 ≤ υ) (hυγ : υ < γ) : ((1 : ℝ), γ) ∉ convexHull ℝ (discreteBilinearSet Ψ γ υ) := by
  rw [convexHull_discreteBilinearSet_eq h0 h1 hΨ hυ hυγ, mem_roundingCutPolyhedron_iff]
  rintro ⟨-, -, -, -, hcuts⟩
  rcases le_or_gt (roundingSlopeEps (gridMuMinus Ψ γ υ) (gridMuPlus Ψ γ υ) γ υ)
      (roundingSlopeDelta (gridMuMinus Ψ γ υ) γ υ) with hle | hlt
  · linarith [hcuts.1 hle]
  · linarith [(hcuts.2 hlt).2]

/-- Non-vacuity benchmark for Case 1 ($\varepsilon < \delta$) at $\gamma = 4$,
$\upsilon = 11 / 5$, $n = 3$. -/
theorem dyadic_case1_slope_benchmark :
    dyadicMuMinus 3 4 (11 / 5) = 1 / 2 ∧ dyadicMuPlus 3 4 (11 / 5) = 3 / 4 ∧
      roundingSlopeEps (dyadicMuMinus 3 4 (11 / 5)) (dyadicMuPlus 3 4 (11 / 5)) 4 (11 / 5) <
        roundingSlopeDelta (dyadicMuMinus 3 4 (11 / 5)) 4 (11 / 5) := by
  have hfl : ⌊(11 / 5 : ℝ) / ((2 : ℝ) ^ (1 - ((3 : ℕ) : ℤ)) * 4)⌋ = 2 := by
    rw [Int.floor_eq_iff]; norm_num
  have hμM : dyadicMuMinus 3 4 (11 / 5) = 1 / 2 := by rw [dyadicMuMinus_def, hfl]; norm_num
  have hμP : dyadicMuPlus 3 4 (11 / 5) = 3 / 4 := by rw [dyadicMuPlus_def, hfl]; norm_num
  refine ⟨hμM, hμP, ?_⟩; rw [hμM, hμP, roundingSlopeEps_def, roundingSlopeDelta_def]; norm_num

/-- Non-vacuity benchmark for Case 2 ($\delta < \varepsilon$) at $\gamma = 4$,
$\upsilon = 14 / 5$, $n = 3$. -/
theorem dyadic_case2_slope_benchmark :
    dyadicMuMinus 3 4 (14 / 5) = 1 / 2 ∧ dyadicMuPlus 3 4 (14 / 5) = 3 / 4 ∧
      roundingSlopeDelta (dyadicMuMinus 3 4 (14 / 5)) 4 (14 / 5) <
        roundingSlopeEps (dyadicMuMinus 3 4 (14 / 5)) (dyadicMuPlus 3 4 (14 / 5)) 4 (14 / 5) := by
  have hfl : ⌊(14 / 5 : ℝ) / ((2 : ℝ) ^ (1 - ((3 : ℕ) : ℤ)) * 4)⌋ = 2 := by
    rw [Int.floor_eq_iff]; norm_num
  have hμM : dyadicMuMinus 3 4 (14 / 5) = 1 / 2 := by rw [dyadicMuMinus_def, hfl]; norm_num
  have hμP : dyadicMuPlus 3 4 (14 / 5) = 3 / 4 := by rw [dyadicMuPlus_def, hfl]; norm_num
  refine ⟨hμM, hμP, ?_⟩; rw [hμM, hμP, roundingSlopeEps_def, roundingSlopeDelta_def]; norm_num

end RoundingCutPolyhedron

/-! ### Lifted tangent inequalities and strengthened lifted secant inequalities -/

section LiftedTangentAndSecant

/-- Lifted tangent inequality (LTI) residual $(\upsilon / \rho) r + \rho f - 2 w$. -/
noncomputable def liftedTangentResidual (υ ρ r f w : ℝ) : ℝ := (υ / ρ) * r + ρ * f - 2 * w

/-- Defining formula of `liftedTangentResidual`. -/
theorem liftedTangentResidual_def (υ ρ r f w : ℝ) :
    liftedTangentResidual υ ρ r f w = (υ / ρ) * r + ρ * f - 2 * w := by rfl

/-- Linear upper bound $\frac{1}{2}((\upsilon / \rho) r + \rho f)$ induced by the LTI at $\rho$. -/
noncomputable def liftedTangentUpperBound (υ ρ r f : ℝ) : ℝ := ((υ / ρ) * r + ρ * f) / 2

/-- Defining formula of `liftedTangentUpperBound`. -/
theorem liftedTangentUpperBound_def (υ ρ r f : ℝ) :
    liftedTangentUpperBound υ ρ r f = ((υ / ρ) * r + ρ * f) / 2 := by rfl

/-- Equivalence between `0 ≤ liftedTangentResidual` and `w ≤ liftedTangentUpperBound`. -/
theorem liftedTangentResidual_nonneg_iff {υ ρ r f w : ℝ} :
    0 ≤ liftedTangentResidual υ ρ r f w ↔ w ≤ liftedTangentUpperBound υ ρ r f := by
  rw [liftedTangentResidual_def, liftedTangentUpperBound_def]; constructor <;> intro h <;> linarith

/-- Sum-of-squares decomposition of `liftedTangentResidual` along $w = f r$ for $\rho > 0$. -/
theorem liftedTangentResidual_mul_self_eq {υ ρ r f : ℝ} (hρ : 0 < ρ) :
    liftedTangentResidual υ ρ r f (f * r) = ((υ - f * r) * r + f * (r - ρ) ^ 2) / ρ := by
  have hne : ρ ≠ 0 := hρ.ne'; rw [liftedTangentResidual_def]; field_simp; ring

/-- Validity of `liftedTangentResidual` along the upper-bounded nonnegative bilinear graph. -/
theorem liftedTangentResidual_nonneg {υ ρ r f : ℝ}
    (hρ : 0 < ρ) (hr : 0 ≤ r) (hf : 0 ≤ f) (hfr : f * r ≤ υ) :
    0 ≤ liftedTangentResidual υ ρ r f (f * r) := by
  rw [liftedTangentResidual_mul_self_eq hρ]
  exact div_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.2 hfr) hr) (mul_nonneg hf (sq_nonneg _))) hρ.le

/-- Equivalent upper-bound form `f * r ≤ liftedTangentUpperBound υ ρ r f`. -/
theorem mul_le_liftedTangentUpperBound {υ ρ r f : ℝ}
    (hρ : 0 < ρ) (hr : 0 ≤ r) (hf : 0 ≤ f) (hfr : f * r ≤ υ) :
    f * r ≤ liftedTangentUpperBound υ ρ r f :=
  liftedTangentResidual_nonneg_iff.1 (liftedTangentResidual_nonneg hρ hr hf hfr)

/-- Zero-locus characterization of `liftedTangentResidual` for $\rho > 0$, $r \ge 0$, $f > 0$, and
$f r \le \upsilon$. -/
theorem liftedTangentResidual_eq_zero_iff {υ ρ r f : ℝ}
    (hρ : 0 < ρ) (hr : 0 ≤ r) (hf : 0 < f) (hfr : f * r ≤ υ) :
    liftedTangentResidual υ ρ r f (f * r) = 0 ↔ r = ρ ∧ f * r = υ := by
  rw [liftedTangentResidual_mul_self_eq hρ, div_eq_zero_iff]; constructor
  · rintro (hnum | hρ0)
    · have ht1 : 0 ≤ (υ - f * r) * r := mul_nonneg (sub_nonneg.2 hfr) hr
      have ht2 : 0 ≤ f * (r - ρ) ^ 2 := mul_nonneg hf.le (sq_nonneg _)
      have hr_eq : r = ρ :=
        sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 (by linarith)).resolve_left hf.ne'))
      have h10 : (υ - f * r) * ρ = 0 := by rw [← hr_eq]; linarith
      exact ⟨hr_eq, (sub_eq_zero.1 ((mul_eq_zero.1 h10).resolve_right hρ.ne')).symm⟩
    · exact False.elim (hρ.ne' hρ0)
  · rintro ⟨rfl, hfr_eq⟩; left; rw [hfr_eq]; ring

/-- Strengthened lifted secant inequality residual
$\frac{\upsilon}{r_1 + r_2} r + \frac{r_1 r_2}{r_1 + r_2} f - w$. -/
noncomputable def liftedSecantResidual (υ r₁ r₂ r f w : ℝ) : ℝ :=
  (υ / (r₁ + r₂)) * r + (r₁ * r₂ / (r₁ + r₂)) * f - w

/-- Defining formula of `liftedSecantResidual`. -/
theorem liftedSecantResidual_def (υ r₁ r₂ r f w : ℝ) : liftedSecantResidual υ r₁ r₂ r f w =
    (υ / (r₁ + r₂)) * r + (r₁ * r₂ / (r₁ + r₂)) * f - w := by rfl

/-- Linear upper bound $\frac{\upsilon}{r_1 + r_2} r + \frac{r_1 r_2}{r_1 + r_2} f$ induced by the
lifted secant inequality. -/
noncomputable def liftedSecantUpperBound (υ r₁ r₂ r f : ℝ) : ℝ :=
  (υ / (r₁ + r₂)) * r + (r₁ * r₂ / (r₁ + r₂)) * f

/-- Defining formula of `liftedSecantUpperBound`. -/
theorem liftedSecantUpperBound_def (υ r₁ r₂ r f : ℝ) : liftedSecantUpperBound υ r₁ r₂ r f =
    (υ / (r₁ + r₂)) * r + (r₁ * r₂ / (r₁ + r₂)) * f := by rfl

/-- Equivalence between `0 ≤ liftedSecantResidual` and `w ≤ liftedSecantUpperBound`. -/
theorem liftedSecantResidual_nonneg_iff {υ r₁ r₂ r f w : ℝ} :
    0 ≤ liftedSecantResidual υ r₁ r₂ r f w ↔ w ≤ liftedSecantUpperBound υ r₁ r₂ r f := by
  rw [liftedSecantResidual_def, liftedSecantUpperBound_def]; exact sub_nonneg

/-- Factored decomposition of `liftedSecantResidual` along $w = f r$ when $r_1 + r_2 \ne 0$. -/
theorem liftedSecantResidual_mul_eq {υ r₁ r₂ r f : ℝ} (hsum : r₁ + r₂ ≠ 0) :
    liftedSecantResidual υ r₁ r₂ r f (f * r) =
      ((υ - f * r) * r + f * (r - r₁) * (r - r₂)) / (r₁ + r₂) := by
  rw [liftedSecantResidual_def]; field_simp; ring

/-- Validity of `liftedSecantResidual` outside $(r_1, r_2)$ for $r_1 + r_2 > 0$, $r, f \ge 0$, and
$f r \le \upsilon$. -/
theorem liftedSecantResidual_nonneg {υ r₁ r₂ r f : ℝ}
    (hsum : 0 < r₁ + r₂) (hr : 0 ≤ r) (hf : 0 ≤ f) (hfr : f * r ≤ υ)
    (hgap : 0 ≤ (r - r₁) * (r - r₂)) : 0 ≤ liftedSecantResidual υ r₁ r₂ r f (f * r) := by
  rw [liftedSecantResidual_mul_eq hsum.ne']
  have hprod : 0 ≤ f * (r - r₁) * (r - r₂) := by rw [mul_assoc]; exact mul_nonneg hf hgap
  exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hfr) hr) hprod) hsum.le

/-- Grid validity of `liftedSecantResidual` when $r_1 \le r_2$, $r_1 + r_2 > 0$, and
$\Psi \cap (r_1, r_2) = \emptyset$. -/
theorem liftedSecantResidual_nonneg_of_mem_grid {Ψ : Finset ℝ} {υ r₁ r₂ r f : ℝ}
    (hsum : 0 < r₁ + r₂) (h12 : r₁ ≤ r₂) (hΨ : ∀ x ∈ Ψ, x ≤ r₁ ∨ r₂ ≤ x)
    (hrΨ : r ∈ Ψ) (hr : 0 ≤ r) (hf : 0 ≤ f) (hfr : f * r ≤ υ) :
    0 ≤ liftedSecantResidual υ r₁ r₂ r f (f * r) := by
  refine liftedSecantResidual_nonneg hsum hr hf hfr ?_
  rcases hΨ r hrΨ with hle | hge
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle) (sub_nonpos.2 (hle.trans h12))
  · exact mul_nonneg (sub_nonneg.2 (h12.trans hge)) (sub_nonneg.2 hge)

/-- Validity of `liftedSecantResidual` across `discreteBilinearSet Ψ γ υ` when $r_1 \le r_2$,
$r_1 + r_2 > 0$, and $\Psi \cap (r_1, r_2) = \emptyset$. -/
theorem liftedSecantResidual_nonneg_of_mem_discreteBilinearSet
    {Ψ : Finset ℝ} {γ υ r₁ r₂ : ℝ} {p : ℝ × ℝ}
    (hsum : 0 < r₁ + r₂) (h12 : r₁ ≤ r₂) (hΨ : ∀ x ∈ Ψ, x ≤ r₁ ∨ r₂ ≤ x)
    (hp : p ∈ discreteBilinearSet Ψ γ υ) :
    0 ≤ liftedSecantResidual υ r₁ r₂ p.1 p.2 (p.2 * p.1) :=
  liftedSecantResidual_nonneg_of_mem_grid hsum h12 hΨ hp.2.2.2.2 hp.1 hp.2.1 hp.2.2.2.1

/-- Tightness of `liftedSecantUpperBound` at $(r_1, \upsilon / r_1)$. -/
theorem liftedSecantUpperBound_left {υ r₁ r₂ : ℝ} (h₁ : r₁ ≠ 0) (hsum : r₁ + r₂ ≠ 0) :
    liftedSecantUpperBound υ r₁ r₂ r₁ (υ / r₁) = υ := by
  rw [liftedSecantUpperBound_def]; field_simp

/-- Tightness of `liftedSecantUpperBound` at $(r_2, \upsilon / r_2)$. -/
theorem liftedSecantUpperBound_right {υ r₁ r₂ : ℝ} (h₂ : r₂ ≠ 0) (hsum : r₁ + r₂ ≠ 0) :
    liftedSecantUpperBound υ r₁ r₂ r₂ (υ / r₂) = υ := by
  rw [liftedSecantUpperBound_def]; field_simp; ring

/-- Value of `liftedTangentUpperBound` (anchored at $r_1$) at $(r_2, \upsilon / r_2)$. -/
theorem liftedTangentUpperBound_at_right {υ r₁ r₂ : ℝ} (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) :
    liftedTangentUpperBound υ r₁ r₂ (υ / r₂) = υ + υ * (r₂ - r₁) ^ 2 / (2 * r₁ * r₂) := by
  rw [liftedTangentUpperBound_def]; field_simp; ring

/-- Closed-form difference between `liftedTangentUpperBound` and `liftedSecantUpperBound`. -/
theorem liftedTangentUpperBound_sub_liftedSecantUpperBound {υ r₁ r₂ r f : ℝ}
    (h₁ : r₁ ≠ 0) (hsum : r₁ + r₂ ≠ 0) :
    liftedTangentUpperBound υ r₁ r f - liftedSecantUpperBound υ r₁ r₂ r f =
      (r₂ - r₁) * (υ * r - r₁ ^ 2 * f) / (2 * r₁ * (r₁ + r₂)) := by
  rw [liftedTangentUpperBound_def, liftedSecantUpperBound_def]; field_simp; ring

/-- Strict dominance of `liftedSecantUpperBound` over `liftedTangentUpperBound` at
$(r_2, \upsilon / r_2)$ when $0 < r_1 < r_2$ and $0 < \upsilon$. -/
theorem liftedSecantUpperBound_lt_liftedTangentUpperBound_right {υ r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (hυ : 0 < υ) :
    liftedSecantUpperBound υ r₁ r₂ r₂ (υ / r₂) < liftedTangentUpperBound υ r₁ r₂ (υ / r₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans h12
  rw [liftedSecantUpperBound_right hr₂.ne' (add_pos hr₁ hr₂).ne',
    liftedTangentUpperBound_at_right hr₁.ne' hr₂.ne']
  have hpos : 0 < υ * (r₂ - r₁) ^ 2 / (2 * r₁ * r₂) :=
    div_pos (mul_pos hυ (sq_pos_of_pos (sub_pos.2 h12))) (by positivity)
  linarith

/-- Strict dominance of `liftedSecantUpperBound` over `liftedTangentUpperBound` across all
$r \ge r_2$, $f \ge 0$, $f r \le \upsilon$ when $0 < r_1 < r_2$ and $0 < \upsilon$. -/
theorem liftedSecantUpperBound_lt_liftedTangentUpperBound_of_ge {υ r₁ r₂ r f : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (hυ : 0 < υ)
    (hr : r₂ ≤ r) (hf : 0 ≤ f) (hfr : f * r ≤ υ) :
    liftedSecantUpperBound υ r₁ r₂ r f < liftedTangentUpperBound υ r₁ r f := by
  have hr_gt : r₁ < r := h12.trans_le hr; have hr_pos : 0 < r := hr₁.trans hr_gt
  have hsum : 0 < r₁ + r₂ := add_pos hr₁ (hr₁.trans h12)
  have hgap : 0 < υ * r - r₁ ^ 2 * f := by
    rcases eq_or_lt_of_le hf with rfl | hf_pos
    · simpa using mul_pos hυ hr_pos
    · have hsq : r₁ ^ 2 < r ^ 2 := by
        rw [sq_lt_sq, abs_of_pos hr₁, abs_of_pos hr_pos]; exact hr_gt
      linarith [mul_lt_mul_of_pos_right hsq hf_pos, mul_le_mul_of_nonneg_right hfr hr_pos.le]
  have hdiff := liftedTangentUpperBound_sub_liftedSecantUpperBound (υ := υ) (r := r) (f := f)
    hr₁.ne' hsum.ne'
  have hpos : 0 < (r₂ - r₁) * (υ * r - r₁ ^ 2 * f) / (2 * r₁ * (r₁ + r₂)) :=
    div_pos (mul_pos (sub_pos.2 h12) hgap) (by positivity)
  linarith

/-- Strict residual slack of `liftedTangentResidual` at $(r_2, \upsilon / r_2, \upsilon)$ for
$0 < r_1 < r_2$ and $0 < \upsilon$. -/
theorem liftedTangentResidual_pos_at_secant_right {υ r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (hυ : 0 < υ) :
    0 < liftedTangentResidual υ r₁ r₂ (υ / r₂) υ := by
  have hlt := liftedSecantUpperBound_lt_liftedTangentUpperBound_right hr₁ h12 hυ
  have hr₂ : 0 < r₂ := hr₁.trans h12
  rw [liftedSecantUpperBound_right hr₂.ne' (add_pos hr₁ hr₂).ne',
    liftedTangentUpperBound_def] at hlt
  rw [liftedTangentResidual_def]; linarith

end LiftedTangentAndSecant

end PaperLib.Optimization
