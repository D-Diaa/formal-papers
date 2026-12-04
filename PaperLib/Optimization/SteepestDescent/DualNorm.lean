module

public import PaperLib.Analysis.Normed.SubmultiplicativeRay
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.MeasureTheory.Geometric.Kirchheim
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Order.Filter.Extr
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Dual Seminorms, Linear Minimization Oracles, and Regularized Linear Subproblems

Finite-dimensional seminorm equivalence and unit-sphere compactness, dual seminorms on real inner
product spaces, dual-norm pair duality (`TauCeti.IsDualNormPair`), dual-gradient / linear
minimization oracle (LMO) sets (`Optimization.IsDualGrad`, `Optimization.IsBallDualGrad`),
exact closed-form solutions and optimality characterizations of the regularized linear subproblem
$\min_y \langle g, y - x \rangle + \frac{1}{2\eta} p(y - x)^2$, and concrete $\ell_\infty$/$\ell_1$
non-uniqueness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Finite-dimensional compactness & norm equivalence (`Seminorm`)**:
  `Seminorm.IsDefinite.exists_norm_le_mul`, `Seminorm.IsDefinite.isCompact_sphere_one`,
  `Seminorm.IsDefinite.isCompact_closedBall_one`, `Seminorm.IsDefinite.sphere_one_nonempty`
  (re-exporting `Seminorm.exists_le_mul_norm` from `PaperLib.MeasureTheory.Geometric.Kirchheim`
  and `Seminorm.continuous_of_finiteDimensional` from
  `TauCeti.Topology.Algebra.Module.FiniteDimension`).
- **Dual seminorm & `TauCeti.IsDualNormPair` bridge (`Optimization`)**:
  `Optimization.dualNorm`, `Optimization.dualNorm_def`,
  `Optimization.bddAbove_inner_sphere_one`, `Optimization.image_inner_sphere_one_nonempty`,
  `Optimization.dualNorm_nonneg`, `Optimization.dualNorm_zero`,
  `Optimization.inner_le_dualNorm_mul`, `Optimization.dualNorm_le_of_forall_sphere_le`,
  `Optimization.dualNorm_smul`, `Optimization.dualNorm_neg`, `Optimization.dualNorm_add_le`,
  `Optimization.dualNorm_eq_sSup_closedBall`, `Optimization.dualSeminorm`,
  `Optimization.dualSeminorm_def`, `Optimization.dualSeminorm_apply`,
  `Optimization.isDefinite_dualSeminorm`, `Optimization.exists_dualNorm_le_one_inner_eq`,
  `Optimization.isDualNormPair_dualSeminorm`, `Optimization.dualNorm_normSeminorm`.
- **Dual gradient / LMO sets (`Optimization`)**:
  `Optimization.IsDualGrad`, `Optimization.isDualGrad_def`, `Optimization.isDualGrad_iff`,
  `Optimization.IsDualGrad.norm_eq_one`, `Optimization.IsDualGrad.inner_eq`,
  `Optimization.exists_isDualGrad`, `Optimization.IsDualGrad.smul_pos`,
  `Optimization.isDualGrad_smul_pos_iff`, `Optimization.IsDualGrad.neg`,
  `Optimization.isDualGrad_neg_iff`, `Optimization.IsDualGrad.smul_neg`,
  `Optimization.IsBallDualGrad`, `Optimization.isBallDualGrad_def`,
  `Optimization.isBallDualGrad_iff`, `Optimization.IsDualGrad.isBallDualGrad`,
  `Optimization.exists_isBallDualGrad`,
  `Optimization.isBallDualGrad_iff_isDualGrad_of_ne_zero`.
- **Regularized linear subproblem (`Optimization`)**:
  `Optimization.regLinearObj`, `Optimization.regLinearObj_def`,
  `Optimization.neg_half_mul_dualNorm_sq_le_regLinearObj`,
  `Optimization.regLinearObj_sub_smul_dualGrad`,
  `Optimization.isMinOn_regLinearObj_sub_smul_dualGrad`,
  `Optimization.isMinOn_regLinearObj_iff`, `Optimization.eq_sub_smul_of_isMinOn_regLinearObj`,
  `Optimization.eq_of_isMinOn_regLinearObj_zero`.
- **Concrete $\ell_\infty$ witness on `EuclideanSpace ℝ (Fin 2)` (`Optimization`)**:
  `Optimization.lInfSeminormFinTwo`, `Optimization.lInfSeminormFinTwo_def`,
  `Optimization.lInfSeminormFinTwo_apply`, `Optimization.isDefinite_lInfSeminormFinTwo`,
  `Optimization.dualNorm_lInfSeminormFinTwo`,
  `Optimization.exists_two_isDualGrad_lInfSeminormFinTwo`,
  `Optimization.exists_two_isMinOn_regLinearObj_lInfSeminormFinTwo`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Pointwise

namespace Seminorm

section FiniteDimensionalEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A definite real seminorm on a nontrivial finite-dimensional real normed space bounds a
strictly positive multiple of the ambient norm from above. -/
theorem IsDefinite.exists_norm_le_mul [FiniteDimensional ℝ E] [Nontrivial E] {p : Seminorm ℝ E}
    (hp : p.IsDefinite) : ∃ c > 0, ∀ x : E, c * ‖x‖ ≤ p x := by
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  have hne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, huS, humin⟩ :=
    hcomp.exists_isMinOn hne p.continuous_of_finiteDimensional.continuousOn
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 : (0 : ℝ) = 1 := by simpa [h0] using mem_sphere_zero_iff_norm.mp huS
    exact zero_ne_one h1
  refine ⟨p u, hp.pos_of_ne_zero hu_ne, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hxS : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hnx, inv_mul_cancel₀ hnx.ne']
    have hmin : p u ≤ p (‖x‖⁻¹ • x) := humin hxS
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hnx] at hmin
    exact (le_inv_mul_iff₀' hnx).mp hmin

/-- The unit sphere `{x : E | p x = 1}` of a definite seminorm on a finite-dimensional real normed
space is compact. -/
theorem IsDefinite.isCompact_sphere_one [FiniteDimensional ℝ E] {p : Seminorm ℝ E}
    (hp : p.IsDefinite) : IsCompact {x : E | p x = 1} := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hemp : {x : E | p x = 1} = ∅ := by
      ext x; simp [Subsingleton.elim x 0]
    rw [hemp]
    exact isCompact_empty
  · obtain ⟨c, hc, hlow⟩ := hp.exists_norm_le_mul
    have hclosed : IsClosed {x : E | p x = 1} :=
      isClosed_singleton.preimage p.continuous_of_finiteDimensional
    have hbdd : Bornology.IsBounded {x : E | p x = 1} :=
      (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨c⁻¹, fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, ← mul_one c⁻¹]
        exact (le_inv_mul_iff₀ hc).mpr ((hlow x).trans_eq hx)⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- The closed unit ball `{x : E | p x ≤ 1}` of a definite seminorm on a finite-dimensional real
normed space is compact. -/
theorem IsDefinite.isCompact_closedBall_one [FiniteDimensional ℝ E] {p : Seminorm ℝ E}
    (hp : p.IsDefinite) : IsCompact {x : E | p x ≤ 1} := by
  have hclosed : IsClosed {x : E | p x ≤ 1} :=
    isClosed_le p.continuous_of_finiteDimensional continuous_const
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hbdd : Bornology.IsBounded {x : E | p x ≤ 1} :=
      (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨0, fun x _ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Subsingleton.elim x 0, norm_zero]⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  · obtain ⟨c, hc, hlow⟩ := hp.exists_norm_le_mul
    have hbdd : Bornology.IsBounded {x : E | p x ≤ 1} :=
      (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨c⁻¹, fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, ← mul_one c⁻¹]
        exact (le_inv_mul_iff₀ hc).mpr ((hlow x).trans hx)⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- The unit sphere `{x : E | p x = 1}` of a definite seminorm on a nontrivial real normed space
is nonempty. -/
theorem IsDefinite.sphere_one_nonempty [Nontrivial E] {p : Seminorm ℝ E} (hp : p.IsDefinite) :
    {x : E | p x = 1}.Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hpv : 0 < p v := hp.pos_of_ne_zero hv
  refine ⟨(p v)⁻¹ • v, ?_⟩
  change p ((p v)⁻¹ • v) = 1
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpv), inv_mul_cancel₀ hpv.ne']

end FiniteDimensionalEquiv

end Seminorm

namespace Optimization

section DualNormDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **dual seminorm** of `p : Seminorm ℝ E` at `g : E`, defined as the supremum of
`⟪g, v⟫_ℝ` over the `p`-unit sphere `{v : E | p v = 1}`. -/
noncomputable def dualNorm (p : Seminorm ℝ E) (g : E) : ℝ :=
  sSup ((fun v : E ↦ ⟪g, v⟫_ℝ) '' {v : E | p v = 1})

/-- Definitional unfolding of `Optimization.dualNorm`. -/
theorem dualNorm_def (p : Seminorm ℝ E) (g : E) :
    dualNorm p g = sSup ((fun v : E ↦ ⟪g, v⟫_ℝ) '' {v : E | p v = 1}) := rfl

/-- The image of the `p`-unit sphere under `v ↦ ⟪g, v⟫_ℝ` is bounded above whenever `p` is
definite on a finite-dimensional real inner product space. -/
theorem bddAbove_inner_sphere_one [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : p.IsDefinite)
    (g : E) : BddAbove ((fun v : E ↦ ⟪g, v⟫_ℝ) '' {v : E | p v = 1}) :=
  (hp.isCompact_sphere_one.image (continuous_const.inner continuous_id)).bddAbove

/-- The image of the `p`-unit sphere under `v ↦ ⟪g, v⟫_ℝ` is nonempty when `E` is nontrivial and
`p` is definite. -/
theorem image_inner_sphere_one_nonempty [Nontrivial E] {p : Seminorm ℝ E} (hp : p.IsDefinite)
    (g : E) : ((fun v : E ↦ ⟪g, v⟫_ℝ) '' {v : E | p v = 1}).Nonempty :=
  hp.sphere_one_nonempty.image _

/-- The dual norm `dualNorm p g` is always nonnegative. -/
theorem dualNorm_nonneg (p : Seminorm ℝ E) (g : E) : 0 ≤ dualNorm p g := by
  rw [dualNorm_def]
  set S : Set ℝ := (fun v : E ↦ ⟪g, v⟫_ℝ) '' {v : E | p v = 1}
  by_cases hbdd : BddAbove S
  · rcases S.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Real.sSup_empty]
    · obtain ⟨_, v, hv, rfl⟩ := hne
      rcases le_total 0 ⟪g, v⟫_ℝ with hpos | hneg
      · exact hpos.trans (le_csSup hbdd ⟨v, hv, rfl⟩)
      · have hnv : p (-v) = 1 := by simpa [map_neg_eq_map] using hv
        have hpos' : 0 ≤ ⟪g, -v⟫_ℝ := by rw [inner_neg_right]; linarith
        exact hpos'.trans (le_csSup hbdd ⟨-v, hnv, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- The dual norm vanishes at `0`. -/
@[simp]
theorem dualNorm_zero (p : Seminorm ℝ E) : dualNorm p 0 = 0 := by
  rw [dualNorm_def]
  refine le_antisymm (Real.sSup_le ?_ le_rfl) ?_
  · rintro _ ⟨v, _, rfl⟩
    simp
  · rw [← dualNorm_def]
    exact dualNorm_nonneg p 0

/-- Negation invariance of `dualNorm`: `dualNorm p (-g) = dualNorm p g`. -/
@[simp]
theorem dualNorm_neg (p : Seminorm ℝ E) (g : E) : dualNorm p (-g) = dualNorm p g := by
  rw [dualNorm_def, dualNorm_def]
  congr 1
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨-v, ?_, ?_⟩
    · simpa [map_neg_eq_map] using hv
    · dsimp only
      rw [inner_neg_left, inner_neg_right]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨-v, ?_, ?_⟩
    · simpa [map_neg_eq_map] using hv
    · dsimp only
      rw [inner_neg_left, inner_neg_right, neg_neg]

private lemma dualNorm_smul_of_pos (p : Seminorm ℝ E) {c : ℝ} (hc : 0 < c) (g : E) :
    dualNorm p (c • g) = c * dualNorm p g := by
  rw [dualNorm_def, dualNorm_def]
  set S₁ : Set ℝ := (fun v : E ↦ ⟪g, v⟫_ℝ) '' {v : E | p v = 1}
  set S₂ : Set ℝ := (fun v : E ↦ ⟪c • g, v⟫_ℝ) '' {v : E | p v = 1}
  by_cases hb₁ : BddAbove S₁
  · have hb₂ : BddAbove S₂ := by
      obtain ⟨M, hM⟩ := hb₁
      refine ⟨c * M, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hM ⟨v, hv, rfl⟩) hc.le
    rcases S₁.eq_empty_or_nonempty with hemp₁ | hne₁
    · have hemp₂ : S₂ = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem] at hemp₁ ⊢
        rintro _ ⟨v, hv, rfl⟩
        exact hemp₁ ⟪g, v⟫_ℝ ⟨v, hv, rfl⟩
      rw [hemp₁, hemp₂, Real.sSup_empty, mul_zero]
    · have hne₂ : S₂.Nonempty := by
        obtain ⟨_, v, hv, rfl⟩ := hne₁
        exact ⟨⟪c • g, v⟫_ℝ, v, hv, rfl⟩
      refine le_antisymm ?_ ?_
      · refine csSup_le hne₂ ?_
        rintro _ ⟨v, hv, rfl⟩
        dsimp only
        rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (le_csSup hb₁ ⟨v, hv, rfl⟩) hc.le
      · refine (le_inv_mul_iff₀ hc).mp (csSup_le hne₁ ?_)
        rintro _ ⟨v, hv, rfl⟩
        dsimp only
        refine (le_inv_mul_iff₀ hc).mpr ?_
        rw [← real_inner_smul_left]
        exact le_csSup hb₂ ⟨v, hv, rfl⟩
  · have hnb₂ : ¬ BddAbove S₂ := by
      rintro ⟨M, hM⟩
      refine hb₁ ⟨c⁻¹ * M, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      refine (le_inv_mul_iff₀ hc).mpr ?_
      rw [← real_inner_smul_left]
      exact hM ⟨v, hv, rfl⟩
    rw [Real.sSup_of_not_bddAbove hb₁, Real.sSup_of_not_bddAbove hnb₂, mul_zero]

/-- Absolute homogeneity of `dualNorm`: `dualNorm p (c • g) = |c| * dualNorm p g`. -/
theorem dualNorm_smul (p : Seminorm ℝ E) (c : ℝ) (g : E) :
    dualNorm p (c • g) = |c| * dualNorm p g := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hpos : 0 < -c := neg_pos.mpr hc
    have hsmul : c • g = -((-c) • g) := by rw [neg_smul, neg_neg]
    rw [hsmul, dualNorm_neg, dualNorm_smul_of_pos p hpos g, abs_of_neg hc]
  · simp
  · rw [dualNorm_smul_of_pos p hc g, abs_of_pos hc]

/-- Generalized Hölder / Cauchy–Schwarz inequality for `p` and `dualNorm p`. -/
theorem inner_le_dualNorm_mul [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : p.IsDefinite)
    (g v : E) : ⟪g, v⟫_ℝ ≤ dualNorm p g * p v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hpv : 0 < p v := hp.pos_of_ne_zero hv
    have hu : p ((p v)⁻¹ • v) = 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpv), inv_mul_cancel₀ hpv.ne']
    have hsup : ⟪g, (p v)⁻¹ • v⟫_ℝ ≤ dualNorm p g :=
      le_csSup (bddAbove_inner_sphere_one hp g) ⟨(p v)⁻¹ • v, hu, rfl⟩
    rw [inner_smul_right] at hsup
    rw [mul_comm]
    exact (inv_mul_le_iff₀ hpv).mp hsup

/-- Upper bound on `dualNorm p g` from a uniform upper bound on the `p`-unit sphere. -/
theorem dualNorm_le_of_forall_sphere_le [Nontrivial E] {p : Seminorm ℝ E} (hp : p.IsDefinite)
    {g : E} {C : ℝ} (h : ∀ v : E, p v = 1 → ⟪g, v⟫_ℝ ≤ C) : dualNorm p g ≤ C :=
  csSup_le (image_inner_sphere_one_nonempty hp g) (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)

/-- Subadditivity (triangle inequality) of `dualNorm`. -/
theorem dualNorm_add_le [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : p.IsDefinite)
    (g₁ g₂ : E) : dualNorm p (g₁ + g₂) ≤ dualNorm p g₁ + dualNorm p g₂ := by
  rw [dualNorm_def]
  refine Real.sSup_le ?_ (add_nonneg (dualNorm_nonneg p g₁) (dualNorm_nonneg p g₂))
  rintro _ ⟨v, hv, rfl⟩
  dsimp only
  rw [inner_add_left]
  have h₁ : ⟪g₁, v⟫_ℝ ≤ dualNorm p g₁ := by
    simpa [show p v = 1 from hv] using inner_le_dualNorm_mul hp g₁ v
  have h₂ : ⟪g₂, v⟫_ℝ ≤ dualNorm p g₂ := by
    simpa [show p v = 1 from hv] using inner_le_dualNorm_mul hp g₂ v
  exact add_le_add h₁ h₂

/-- Representation of `dualNorm p g` as the supremum of `⟪g, v⟫_ℝ` over the `p`-unit closed
ball `{v : E | p v ≤ 1}`. -/
theorem dualNorm_eq_sSup_closedBall [FiniteDimensional ℝ E] {p : Seminorm ℝ E}
    (hp : p.IsDefinite) (g : E) :
    dualNorm p g = sSup ((fun v : E ↦ ⟪g, v⟫_ℝ) '' {v : E | p v ≤ 1}) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hS : {v : E | p v = 1} = ∅ := by ext v; simp [Subsingleton.elim v 0]
    have hB : {v : E | p v ≤ 1} = {0} := by ext v; simp [Subsingleton.elim v 0]
    rw [dualNorm_def, hS, hB, Set.image_empty, Set.image_singleton, Real.sSup_empty,
      csSup_singleton, inner_zero_right]
  · set B₁ : Set ℝ := (fun v : E ↦ ⟪g, v⟫_ℝ) '' {v : E | p v ≤ 1}
    have hB₁_upper : ∀ y ∈ B₁, y ≤ dualNorm p g := by
      rintro _ ⟨v, hv, rfl⟩
      exact (inner_le_dualNorm_mul hp g v).trans
        (mul_le_of_le_one_right (dualNorm_nonneg p g) hv)
    have hB₁_bdd : BddAbove B₁ := ⟨dualNorm p g, hB₁_upper⟩
    refine le_antisymm ?_ (Real.sSup_le hB₁_upper (dualNorm_nonneg p g))
    rw [dualNorm_def]
    exact csSup_le_csSup hB₁_bdd (image_inner_sphere_one_nonempty hp g)
      (Set.image_mono fun _ hv ↦ le_of_eq hv)

/-- The **dual seminorm** `dualSeminorm p hp : Seminorm ℝ E` associated with a definite seminorm
`p` on a finite-dimensional real inner product space. -/
noncomputable def dualSeminorm [FiniteDimensional ℝ E] (p : Seminorm ℝ E) (hp : p.IsDefinite) :
    Seminorm ℝ E :=
  Seminorm.of (dualNorm p) (dualNorm_add_le hp) fun c g ↦ by
    rw [Real.norm_eq_abs]
    exact dualNorm_smul p c g

/-- Definitional evaluation formula for `Optimization.dualSeminorm`. -/
theorem dualSeminorm_def [FiniteDimensional ℝ E] (p : Seminorm ℝ E) (hp : p.IsDefinite) (g : E) :
    dualSeminorm p hp g = dualNorm p g := rfl

/-- Evaluation of `Optimization.dualSeminorm` agrees with `Optimization.dualNorm`. -/
@[simp, grind =]
theorem dualSeminorm_apply [FiniteDimensional ℝ E] (p : Seminorm ℝ E) (hp : p.IsDefinite) (g : E) :
    dualSeminorm p hp g = dualNorm p g := rfl

/-- The dual seminorm of a definite seminorm on a finite-dimensional real inner product space is
again definite. -/
theorem isDefinite_dualSeminorm [FiniteDimensional ℝ E] (p : Seminorm ℝ E) (hp : p.IsDefinite) :
    (dualSeminorm p hp).IsDefinite := by
  intro g hg
  by_contra hne
  have hpg : 0 < p g := hp.pos_of_ne_zero hne
  have hv : p ((p g)⁻¹ • g) = 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpg), inv_mul_cancel₀ hpg.ne']
  have hle : ⟪g, (p g)⁻¹ • g⟫_ℝ ≤ dualNorm p g :=
    le_csSup (bddAbove_inner_sphere_one hp g) ⟨(p g)⁻¹ • g, hv, rfl⟩
  rw [dualSeminorm_apply] at hg
  rw [hg, inner_smul_right, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < (p g)⁻¹ * ‖g‖ ^ 2 :=
    mul_pos (inv_pos.mpr hpg) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  linarith

/-- Hahn–Banach / Riesz attainment of the primal seminorm `p x` over the unit ball of `dualNorm p`
on a finite-dimensional real inner product space. -/
theorem exists_dualNorm_le_one_inner_eq [FiniteDimensional ℝ E] (p : Seminorm ℝ E) (x : E) :
    ∃ v : E, dualNorm p v ≤ 1 ∧ ⟪x, v⟫_ℝ = p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp, by simp⟩
  · let e : ℝ ≃ₗ[ℝ] (ℝ ∙ x) := LinearEquiv.toSpanNonzeroSingleton ℝ E x hx
    let f : Module.Dual ℝ (ℝ ∙ x) := (p x) • e.symm.toLinearMap
    have hf_le : ∀ y : ℝ ∙ x, f y ≤ p y := fun y ↦ by
      have hy : e.symm y • x = (y : E) :=
        LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul ℝ E x hx y
      calc f y = p x * e.symm y := by simp [f, smul_eq_mul]
        _ ≤ p x * |e.symm y| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (apply_nonneg p x)
        _ = |e.symm y| * p x := mul_comm _ _
        _ = p (e.symm y • x) := by rw [map_smul_eq_mul, Real.norm_eq_abs]
        _ = p y := by rw [hy]
    obtain ⟨g, hg_ext, hg_abs⟩ :=
      Module.Dual.exists_extension_of_le_seminorm_real (ℝ ∙ x) f hf_le
    let b := stdOrthonormalBasis ℝ E
    let v : E := ∑ i, g (b i) • b i
    have hv_inner : ∀ y : E, ⟪v, y⟫_ℝ = g y := fun y ↦ by
      calc ⟪v, y⟫_ℝ = ∑ i, ⟪g (b i) • b i, y⟫_ℝ := sum_inner _ _ _
        _ = ∑ i, g (b i) * ⟪b i, y⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
        _ = ∑ i, g (⟪b i, y⟫_ℝ • b i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
        _ = g (∑ i, ⟪b i, y⟫_ℝ • b i) := (map_sum g _ _).symm
        _ = g y := congrArg g (b.sum_repr' y)
    refine ⟨v, ?_, ?_⟩
    · refine Real.sSup_le ?_ zero_le_one
      rintro _ ⟨w, hw, rfl⟩
      dsimp only
      rw [hv_inner w]
      exact (le_abs_self (g w)).trans ((hg_abs w).trans_eq hw)
    · rw [real_inner_comm, hv_inner x]
      have hx_mem : (⟨x, Submodule.mem_span_singleton_self x⟩ : ℝ ∙ x) = e 1 := by
        ext
        simp [e]
      calc g x = g (⟨x, Submodule.mem_span_singleton_self x⟩ : ℝ ∙ x) := rfl
        _ = f ⟨x, Submodule.mem_span_singleton_self x⟩ := hg_ext _
        _ = f (e 1) := by rw [hx_mem]
        _ = p x * e.symm (e 1) := by simp [f, smul_eq_mul]
        _ = p x := by simp

/-- The dual norm of the ambient Hilbert norm seminorm `normSeminorm ℝ E` equals `‖g‖`. -/
@[simp]
theorem dualNorm_normSeminorm (g : E) : dualNorm (normSeminorm ℝ E) g = ‖g‖ := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · have hupper : ∀ y ∈ (fun v : E ↦ ⟪g, v⟫_ℝ) '' {v : E | normSeminorm ℝ E v = 1}, y ≤ ‖g‖ := by
      rintro _ ⟨v, hv, rfl⟩
      have hnv : ‖v‖ = 1 := by simpa using hv
      exact (real_inner_le_norm g v).trans (by rw [hnv, mul_one])
    have hbdd : BddAbove ((fun v : E ↦ ⟪g, v⟫_ℝ) '' {v : E | normSeminorm ℝ E v = 1}) :=
      ⟨‖g‖, hupper⟩
    refine le_antisymm (Real.sSup_le hupper (norm_nonneg g)) ?_
    have hng : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hu : normSeminorm ℝ E (‖g‖⁻¹ • g) = 1 := by
      change ‖‖g‖⁻¹ • g‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hng), inv_mul_cancel₀ hng.ne']
    have hle : ⟪g, ‖g‖⁻¹ • g⟫_ℝ ≤ dualNorm (normSeminorm ℝ E) g :=
      le_csSup hbdd ⟨‖g‖⁻¹ • g, hu, rfl⟩
    have hid : ⟪g, ‖g‖⁻¹ • g⟫_ℝ = ‖g‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hng.ne', one_mul]
    exact hid.symm.trans_le hle

end DualNormDef

section DualGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `u : E` is a **dual gradient** (or unit-sphere linear minimization oracle witness) of
`p : Seminorm ℝ E` at `g : E` if `p u = 1` and `⟪g, u⟫_ℝ = dualNorm p g`. -/
def IsDualGrad (p : Seminorm ℝ E) (g u : E) : Prop :=
  p u = 1 ∧ ⟪g, u⟫_ℝ = dualNorm p g

/-- Definitional unfolding of `Optimization.IsDualGrad`. -/
theorem isDualGrad_def (p : Seminorm ℝ E) (g u : E) :
    IsDualGrad p g u ↔ p u = 1 ∧ ⟪g, u⟫_ℝ = dualNorm p g := Iff.rfl

/-- `simp`-normal unfolding of `Optimization.IsDualGrad`. -/
@[simp, grind =]
theorem isDualGrad_iff (p : Seminorm ℝ E) (g u : E) :
    IsDualGrad p g u ↔ p u = 1 ∧ ⟪g, u⟫_ℝ = dualNorm p g := Iff.rfl

/-- A dual gradient has unit `p`-seminorm. -/
theorem IsDualGrad.norm_eq_one {p : Seminorm ℝ E} {g u : E} (hu : IsDualGrad p g u) : p u = 1 :=
  hu.1

/-- A dual gradient achieves `⟪g, u⟫_ℝ = dualNorm p g`. -/
theorem IsDualGrad.inner_eq {p : Seminorm ℝ E} {g u : E} (hu : IsDualGrad p g u) :
    ⟪g, u⟫_ℝ = dualNorm p g := hu.2

/-- Existence of a dual gradient on the `p`-unit sphere in any nontrivial finite-dimensional real
inner product space. -/
theorem exists_isDualGrad [FiniteDimensional ℝ E] [Nontrivial E] {p : Seminorm ℝ E}
    (hp : p.IsDefinite) (g : E) : ∃ u : E, IsDualGrad p g u := by
  obtain ⟨u, hu_mem, hu_max⟩ := hp.isCompact_sphere_one.exists_isMaxOn hp.sphere_one_nonempty
    (innerSL ℝ g).continuous.continuousOn
  refine ⟨u, hu_mem, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_inner_sphere_one hp g) ⟨u, hu_mem, rfl⟩
  · exact dualNorm_le_of_forall_sphere_le hp fun v hv ↦ hu_max hv

/-- Positive scalar invariance of `Optimization.IsDualGrad`. -/
theorem IsDualGrad.smul_pos {p : Seminorm ℝ E} {c : ℝ} (hc : 0 < c) {g u : E}
    (hu : IsDualGrad p g u) : IsDualGrad p (c • g) u :=
  ⟨hu.1, by rw [real_inner_smul_left, hu.2, dualNorm_smul p c g, abs_of_pos hc]⟩

/-- Positive scalar equivalence for `Optimization.IsDualGrad`. -/
theorem isDualGrad_smul_pos_iff {p : Seminorm ℝ E} {c : ℝ} (hc : 0 < c) (g u : E) :
    IsDualGrad p (c • g) u ↔ IsDualGrad p g u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_pos hc⟩
  simpa only [inv_smul_smul₀ hc.ne'] using IsDualGrad.smul_pos (inv_pos.mpr hc) h

/-- Negation invariance of `Optimization.IsDualGrad`: `u ↦ -u` pairs with `g ↦ -g`. -/
theorem IsDualGrad.neg {p : Seminorm ℝ E} {g u : E} (hu : IsDualGrad p g u) :
    IsDualGrad p (-g) (-u) :=
  ⟨by simpa [map_neg_eq_map] using hu.1, by rw [inner_neg_neg, hu.2, dualNorm_neg]⟩

/-- Negation equivalence for `Optimization.IsDualGrad`. -/
theorem isDualGrad_neg_iff (p : Seminorm ℝ E) (g u : E) :
    IsDualGrad p (-g) (-u) ↔ IsDualGrad p g u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.neg⟩
  simpa only [neg_neg] using h.neg

/-- Negative scalar invariance of `Optimization.IsDualGrad`: `c < 0` pairs `c • g` with `-u`. -/
theorem IsDualGrad.smul_neg {p : Seminorm ℝ E} {c : ℝ} (hc : c < 0) {g u : E}
    (hu : IsDualGrad p g u) : IsDualGrad p (c • g) (-u) := by
  have hpos : 0 < -c := neg_pos.mpr hc
  simpa only [neg_smul, neg_neg] using (hu.smul_pos hpos).neg

/-- `u : E` is a **unit-ball dual gradient** (LMO solution over `{v : E | p v ≤ 1}`) of
`p : Seminorm ℝ E` at `g : E` if `p u ≤ 1` and `⟪g, u⟫_ℝ = dualNorm p g`. -/
def IsBallDualGrad (p : Seminorm ℝ E) (g u : E) : Prop :=
  p u ≤ 1 ∧ ⟪g, u⟫_ℝ = dualNorm p g

/-- Definitional unfolding of `Optimization.IsBallDualGrad`. -/
theorem isBallDualGrad_def (p : Seminorm ℝ E) (g u : E) :
    IsBallDualGrad p g u ↔ p u ≤ 1 ∧ ⟪g, u⟫_ℝ = dualNorm p g := Iff.rfl

/-- `simp`-normal unfolding of `Optimization.IsBallDualGrad`. -/
@[simp, grind =]
theorem isBallDualGrad_iff (p : Seminorm ℝ E) (g u : E) :
    IsBallDualGrad p g u ↔ p u ≤ 1 ∧ ⟪g, u⟫_ℝ = dualNorm p g := Iff.rfl

/-- Every unit-sphere dual gradient is a unit-ball dual gradient. -/
theorem IsDualGrad.isBallDualGrad {p : Seminorm ℝ E} {g u : E} (hu : IsDualGrad p g u) :
    IsBallDualGrad p g u :=
  ⟨le_of_eq hu.1, hu.2⟩

/-- Existence of a unit-ball dual gradient in any finite-dimensional real inner product space. -/
theorem exists_isBallDualGrad [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : p.IsDefinite)
    (g : E) : ∃ u : E, IsBallDualGrad p g u := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨0, by simp, ?_⟩
    rw [Subsingleton.elim g 0, dualNorm_zero, inner_zero_left]
  · obtain ⟨u, hu⟩ := exists_isDualGrad hp g
    exact ⟨u, hu.isBallDualGrad⟩

/-- For any nonzero `g`, a vector `u` attains the dual norm over the unit ball `{v | p v ≤ 1}` if
and only if it attains it on the unit sphere `{v | p v = 1}`. -/
theorem isBallDualGrad_iff_isDualGrad_of_ne_zero [FiniteDimensional ℝ E] {p : Seminorm ℝ E}
    (hp : p.IsDefinite) {g : E} (hg : g ≠ 0) (u : E) :
    IsBallDualGrad p g u ↔ IsDualGrad p g u := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.isBallDualGrad⟩
  have hdn_pos : 0 < dualNorm p g := (isDefinite_dualSeminorm p hp).pos_of_ne_zero hg
  have hle : dualNorm p g ≤ dualNorm p g * p u := by
    calc dualNorm p g = ⟪g, u⟫_ℝ := hu.2.symm
      _ ≤ dualNorm p g * p u := inner_le_dualNorm_mul hp g u
  have h1 : 1 ≤ p u := (le_mul_iff_one_le_right hdn_pos).mp hle
  exact ⟨le_antisymm hu.1 h1, hu.2⟩

/-- A definite seminorm `p` and its dual seminorm `dualSeminorm p hp` form a dual-norm pair in
the sense of `TauCeti.IsDualNormPair`. -/
theorem isDualNormPair_dualSeminorm [FiniteDimensional ℝ E] (p : Seminorm ℝ E)
    (hp : p.IsDefinite) : TauCeti.IsDualNormPair p (dualSeminorm p hp) := by
  refine TauCeti.IsDualNormPair.of_exists_dual_eq
    (apply_nonneg p) (apply_nonneg (dualSeminorm p hp))
    (fun c x ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs])
    (fun c v ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs])
    (fun x v ↦ by
      rw [real_inner_comm, mul_comm]
      exact inner_le_dualNorm_mul hp v x)
    (fun x ↦ exists_dualNorm_le_one_inner_eq p x)
    (fun v ↦ ?_)
  obtain ⟨x, hx⟩ := exists_isBallDualGrad hp v
  exact ⟨x, hx.1, by rw [real_inner_comm, hx.2, dualSeminorm_apply]⟩

end DualGrad

section RegLinearSubproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **regularized linearization subproblem** objective
`y ↦ ⟪g, y - x⟫_ℝ + (1 / (2 * η)) * (p (y - x)) ^ 2`. -/
noncomputable def regLinearObj (p : Seminorm ℝ E) (η : ℝ) (g x y : E) : ℝ :=
  ⟪g, y - x⟫_ℝ + 1 / (2 * η) * (p (y - x)) ^ 2

/-- Definitional unfolding of `Optimization.regLinearObj`. -/
theorem regLinearObj_def (p : Seminorm ℝ E) (η : ℝ) (g x y : E) :
    regLinearObj p η g x y = ⟪g, y - x⟫_ℝ + 1 / (2 * η) * (p (y - x)) ^ 2 := rfl

private lemma regLinearObj_sub_opt_eq (p : Seminorm ℝ E) {η : ℝ} (hη : 0 < η) (g x y : E) :
    regLinearObj p η g x y - (-(η / 2) * (dualNorm p g) ^ 2) =
      (dualNorm p g * p (y - x) - ⟪g, x - y⟫_ℝ) +
        1 / (2 * η) * (p (y - x) - η * dualNorm p g) ^ 2 := by
  rw [regLinearObj_def]
  have hinner : ⟪g, y - x⟫_ℝ = -⟪g, x - y⟫_ℝ := by
    rw [← neg_sub x y, inner_neg_right]
  rw [hinner]
  have hne : η ≠ 0 := hη.ne'
  field_simp [hne]
  ring

/-- Universal quadratic lower bound `-(η / 2) * (dualNorm p g) ^ 2 ≤ regLinearObj p η g x y` for
`0 < η` and a definite seminorm `p` on a finite-dimensional real inner product space. -/
theorem neg_half_mul_dualNorm_sq_le_regLinearObj [FiniteDimensional ℝ E] {p : Seminorm ℝ E}
    (hp : p.IsDefinite) {η : ℝ} (hη : 0 < η) (g x y : E) :
    -(η / 2) * (dualNorm p g) ^ 2 ≤ regLinearObj p η g x y := by
  have hgap : 0 ≤ dualNorm p g * p (y - x) - ⟪g, x - y⟫_ℝ := by
    have hcs := inner_le_dualNorm_mul hp g (x - y)
    have hp_symm : p (x - y) = p (y - x) := by rw [← neg_sub y x, map_neg_eq_map]
    rw [hp_symm] at hcs
    linarith
  have hsq : 0 ≤ 1 / (2 * η) * (p (y - x) - η * dualNorm p g) ^ 2 := by positivity
  linarith [regLinearObj_sub_opt_eq p hη g x y]

/-- Exact evaluation of `regLinearObj p η g x` at the dual-gradient step
`x - (η * dualNorm p g) • u`. -/
theorem regLinearObj_sub_smul_dualGrad {p : Seminorm ℝ E} {η : ℝ} (hη : 0 < η) {g u : E}
    (hu : IsDualGrad p g u) (x : E) :
    regLinearObj p η g x (x - (η * dualNorm p g) • u) = -(η / 2) * (dualNorm p g) ^ 2 := by
  rw [regLinearObj_def, sub_sub_cancel_left]
  have hp_step : p (-((η * dualNorm p g) • u)) = |η * dualNorm p g| := by
    rw [map_neg_eq_map, map_smul_eq_mul, Real.norm_eq_abs, hu.1, mul_one]
  have hinner_step : ⟪g, -((η * dualNorm p g) • u)⟫_ℝ = -(η * dualNorm p g * dualNorm p g) := by
    rw [inner_neg_right, inner_smul_right, hu.2, mul_assoc]
  rw [hp_step, sq_abs, hinner_step]
  have hne : η ≠ 0 := hη.ne'
  field_simp [hne]
  ring

/-- Global optimality of `x - (η * dualNorm p g) • u` for `regLinearObj p η g x` on `Set.univ`
whenever `u` is a dual gradient of `p` at `g` and `0 < η`. -/
theorem isMinOn_regLinearObj_sub_smul_dualGrad [FiniteDimensional ℝ E] {p : Seminorm ℝ E}
    (hp : p.IsDefinite) {η : ℝ} (hη : 0 < η) {g u : E} (hu : IsDualGrad p g u) (x : E) :
    IsMinOn (regLinearObj p η g x) Set.univ (x - (η * dualNorm p g) • u) := by
  intro y _
  rw [regLinearObj_sub_smul_dualGrad hη hu x]
  exact neg_half_mul_dualNorm_sq_le_regLinearObj hp hη g x y

/-- Complete necessary and sufficient optimality characterization for `regLinearObj p η g x`:
`y` is a global minimizer on `Set.univ` if and only if `p (y - x) = η * dualNorm p g` and
`⟪g, x - y⟫_ℝ = dualNorm p g * p (y - x)`. -/
theorem isMinOn_regLinearObj_iff [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : p.IsDefinite)
    {η : ℝ} (hη : 0 < η) (g x y : E) :
    IsMinOn (regLinearObj p η g x) Set.univ y ↔
      p (y - x) = η * dualNorm p g ∧ ⟪g, x - y⟫_ℝ = dualNorm p g * p (y - x) := by
  have hex : ∃ y₀ : E, regLinearObj p η g x y₀ = -(η / 2) * (dualNorm p g) ^ 2 := by
    rcases subsingleton_or_nontrivial E with hsub | hnt
    · refine ⟨x, ?_⟩
      rw [Subsingleton.elim g 0, regLinearObj_def, sub_self, inner_zero_right, map_zero,
        dualNorm_zero]
      ring
    · obtain ⟨u, hu⟩ := exists_isDualGrad hp g
      exact ⟨x - (η * dualNorm p g) • u, regLinearObj_sub_smul_dualGrad hη hu x⟩
  have hgap : ∀ z : E, 0 ≤ dualNorm p g * p (z - x) - ⟪g, x - z⟫_ℝ := fun z ↦ by
    have hcs := inner_le_dualNorm_mul hp g (x - z)
    have hp_symm : p (x - z) = p (z - x) := by rw [← neg_sub z x, map_neg_eq_map]
    rw [hp_symm] at hcs
    linarith
  constructor
  · intro hmin
    obtain ⟨y₀, hy₀⟩ := hex
    have hle : regLinearObj p η g x y ≤ -(η / 2) * (dualNorm p g) ^ 2 :=
      (hmin (mem_univ y₀)).trans_eq hy₀
    have hge : -(η / 2) * (dualNorm p g) ^ 2 ≤ regLinearObj p η g x y :=
      neg_half_mul_dualNorm_sq_le_regLinearObj hp hη g x y
    have heq : regLinearObj p η g x y - (-(η / 2) * (dualNorm p g) ^ 2) = 0 := by linarith
    rw [regLinearObj_sub_opt_eq p hη g x y] at heq
    have hsq_nn : 0 ≤ 1 / (2 * η) * (p (y - x) - η * dualNorm p g) ^ 2 := by positivity
    have h1 : dualNorm p g * p (y - x) - ⟪g, x - y⟫_ℝ = 0 := by linarith [hgap y]
    have h2 : 1 / (2 * η) * (p (y - x) - η * dualNorm p g) ^ 2 = 0 := by linarith [hgap y]
    have hcoeff_ne : (1 / (2 * η) : ℝ) ≠ 0 := by positivity
    have hsq0 : (p (y - x) - η * dualNorm p g) ^ 2 = 0 :=
      (mul_eq_zero.mp h2).resolve_left hcoeff_ne
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0), (sub_eq_zero.mp h1).symm⟩
  · rintro ⟨hp_eq, hinner_eq⟩ z _
    have hy_opt : regLinearObj p η g x y = -(η / 2) * (dualNorm p g) ^ 2 := by
      have heq := regLinearObj_sub_opt_eq p hη g x y
      rw [hinner_eq, hp_eq, sub_self, sub_self] at heq
      linarith
    rw [hy_opt]
    exact neg_half_mul_dualNorm_sq_le_regLinearObj hp hη g x z

/-- Every global minimizer `y` of `regLinearObj p η g x` for nonzero `g ≠ 0` has the dual-gradient
step form `y = x - (η * dualNorm p g) • u` for some `u` with `IsDualGrad p g u`. -/
theorem eq_sub_smul_of_isMinOn_regLinearObj [FiniteDimensional ℝ E] {p : Seminorm ℝ E}
    (hp : p.IsDefinite) {η : ℝ} (hη : 0 < η) {g x y : E}
    (hmin : IsMinOn (regLinearObj p η g x) Set.univ y) (hg : g ≠ 0) :
    ∃ u : E, IsDualGrad p g u ∧ y = x - (η * dualNorm p g) • u := by
  obtain ⟨hp_eq, hinner_eq⟩ := (isMinOn_regLinearObj_iff hp hη g x y).mp hmin
  have hdn_pos : 0 < dualNorm p g := (isDefinite_dualSeminorm p hp).pos_of_ne_zero hg
  set r : ℝ := η * dualNorm p g
  have hr_pos : 0 < r := mul_pos hη hdn_pos
  refine ⟨r⁻¹ • (x - y), ⟨?_, ?_⟩, ?_⟩
  · have hp_symm : p (x - y) = p (y - x) := by rw [← neg_sub y x, map_neg_eq_map]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), hp_symm, hp_eq,
      inv_mul_cancel₀ hr_pos.ne']
  · rw [inner_smul_right, hinner_eq, hp_eq, mul_left_comm, inv_mul_cancel₀ hr_pos.ne', mul_one]
  · rw [← mul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, sub_sub_cancel]

/-- At `g = 0`, the unique global minimizer of `regLinearObj p η 0 x` is `x`. -/
theorem eq_of_isMinOn_regLinearObj_zero [FiniteDimensional ℝ E] {p : Seminorm ℝ E}
    (hp : p.IsDefinite) {η : ℝ} (hη : 0 < η) {g x y : E}
    (hmin : IsMinOn (regLinearObj p η g x) Set.univ y) (hg : g = 0) : y = x := by
  obtain ⟨hp_eq, _⟩ := (isMinOn_regLinearObj_iff hp hη g x y).mp hmin
  rw [hg, dualNorm_zero, mul_zero] at hp_eq
  exact sub_eq_zero.mp (hp (y - x) hp_eq)

end RegLinearSubproblem

section LInfFinTwoWitness

/-- The $\ell_\infty$ seminorm `x ↦ max |x₀| |x₁|` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lInfSeminormFinTwo : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Seminorm.of (fun x : EuclideanSpace ℝ (Fin 2) ↦ max |x.ofLp 0| |x.ofLp 1|)
    (fun x y ↦ by
      simp only [WithLp.ofLp_add, Pi.add_apply]
      exact max_le
        ((abs_add_le (x.ofLp 0) (y.ofLp 0)).trans
          (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((abs_add_le (x.ofLp 1) (y.ofLp 1)).trans
          (add_le_add (le_max_right _ _) (le_max_right _ _))))
    (fun c x ↦ by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
      exact (mul_max_of_nonneg |x.ofLp 0| |x.ofLp 1| (abs_nonneg c)).symm)

/-- Definitional evaluation formula for `Optimization.lInfSeminormFinTwo`. -/
theorem lInfSeminormFinTwo_def (x : EuclideanSpace ℝ (Fin 2)) :
    lInfSeminormFinTwo x = max |x.ofLp 0| |x.ofLp 1| := rfl

/-- Evaluation of `Optimization.lInfSeminormFinTwo` at `x : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem lInfSeminormFinTwo_apply (x : EuclideanSpace ℝ (Fin 2)) :
    lInfSeminormFinTwo x = max |x.ofLp 0| |x.ofLp 1| := rfl

/-- `Optimization.lInfSeminormFinTwo` is definite on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isDefinite_lInfSeminormFinTwo : lInfSeminormFinTwo.IsDefinite := by
  intro x hx
  rw [lInfSeminormFinTwo_apply] at hx
  have h0 : |x.ofLp 0| = 0 :=
    le_antisymm ((le_max_left _ _).trans_eq hx) (abs_nonneg _)
  have h1 : |x.ofLp 1| = 0 :=
    le_antisymm ((le_max_right _ _).trans_eq hx) (abs_nonneg _)
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  · exact abs_eq_zero.mp h0
  · exact abs_eq_zero.mp h1

private lemma inner_finTwo_eq (g v : EuclideanSpace ℝ (Fin 2)) :
    ⟪g, v⟫_ℝ = g.ofLp 0 * v.ofLp 0 + g.ofLp 1 * v.ofLp 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The dual norm of the $\ell_\infty$ seminorm on `EuclideanSpace ℝ (Fin 2)` is the $\ell_1$
norm `|g₀| + |g₁|`. -/
theorem dualNorm_lInfSeminormFinTwo (g : EuclideanSpace ℝ (Fin 2)) :
    dualNorm lInfSeminormFinTwo g = |g.ofLp 0| + |g.ofLp 1| := by
  refine le_antisymm ?_ ?_
  · refine dualNorm_le_of_forall_sphere_le isDefinite_lInfSeminormFinTwo fun v hv ↦ ?_
    rw [lInfSeminormFinTwo_apply] at hv
    have hv0 : |v.ofLp 0| ≤ 1 := (le_max_left _ _).trans_eq hv
    have hv1 : |v.ofLp 1| ≤ 1 := (le_max_right _ _).trans_eq hv
    rw [inner_finTwo_eq]
    have h0 : g.ofLp 0 * v.ofLp 0 ≤ |g.ofLp 0| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_of_le_one_right (abs_nonneg _) hv0))
    have h1 : g.ofLp 1 * v.ofLp 1 ≤ |g.ofLp 1| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_of_le_one_right (abs_nonneg _) hv1))
    exact add_le_add h0 h1
  · let s₀ : ℝ := if 0 ≤ g.ofLp 0 then 1 else -1
    let s₁ : ℝ := if 0 ≤ g.ofLp 1 then 1 else -1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s₀, s₁]
    have hs₀_abs : |s₀| = 1 := by dsimp [s₀]; split_ifs <;> norm_num
    have hs₁_abs : |s₁| = 1 := by dsimp [s₁]; split_ifs <;> norm_num
    have hu_norm : lInfSeminormFinTwo u = 1 := by
      rw [lInfSeminormFinTwo_apply]
      change max |s₀| |s₁| = 1
      rw [hs₀_abs, hs₁_abs, max_self]
    have h0_eq : g.ofLp 0 * s₀ = |g.ofLp 0| := by
      dsimp [s₀]
      split_ifs with h0
      · rw [mul_one, abs_of_nonneg h0]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h0)]
    have h1_eq : g.ofLp 1 * s₁ = |g.ofLp 1| := by
      dsimp [s₁]
      split_ifs with h1
      · rw [mul_one, abs_of_nonneg h1]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h1)]
    have hu_inner : ⟪g, u⟫_ℝ = |g.ofLp 0| + |g.ofLp 1| := by
      rw [inner_finTwo_eq]
      change g.ofLp 0 * s₀ + g.ofLp 1 * s₁ = |g.ofLp 0| + |g.ofLp 1|
      rw [h0_eq, h1_eq]
    exact hu_inner.symm.trans_le
      (le_csSup (bddAbove_inner_sphere_one isDefinite_lInfSeminormFinTwo g) ⟨u, hu_norm, rfl⟩)

/-- Non-uniqueness witness for dual gradients of the $\ell_\infty$ seminorm on
`EuclideanSpace ℝ (Fin 2)`: at `g = (1, 0)`, both `(1, 1)` and `(1, -1)` belong to
`IsDualGrad lInfSeminormFinTwo g`. -/
theorem exists_two_isDualGrad_lInfSeminormFinTwo :
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin 2),
      u₁ ≠ u₂ ∧
        IsDualGrad lInfSeminormFinTwo (WithLp.toLp 2 ![(1 : ℝ), 0]) u₁ ∧
        IsDualGrad lInfSeminormFinTwo (WithLp.toLp 2 ![(1 : ℝ), 0]) u₂ := by
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  have hdn : dualNorm lInfSeminormFinTwo g = 1 := by
    rw [dualNorm_lInfSeminormFinTwo]
    change |(1 : ℝ)| + |(0 : ℝ)| = 1
    norm_num
  refine ⟨u₁, u₂, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro heq
    have hcoord : u₁.ofLp 1 = u₂.ofLp 1 := by rw [heq]
    change (1 : ℝ) = -1 at hcoord
    norm_num at hcoord
  · rw [lInfSeminormFinTwo_apply]
    change max |(1 : ℝ)| |(1 : ℝ)| = 1
    norm_num
  · rw [inner_finTwo_eq, hdn]
    change (1 : ℝ) * 1 + 0 * 1 = 1
    norm_num
  · rw [lInfSeminormFinTwo_apply]
    change max |(1 : ℝ)| |(-1 : ℝ)| = 1
    norm_num
  · rw [inner_finTwo_eq, hdn]
    change (1 : ℝ) * 1 + 0 * (-1) = 1
    norm_num

/-- Non-uniqueness witness for global minimizers of the $\ell_\infty$-regularized linear
subproblem on `EuclideanSpace ℝ (Fin 2)` at `g = (1, 0)`, `x = 0`, `η = 1`. -/
theorem exists_two_isMinOn_regLinearObj_lInfSeminormFinTwo :
    ∃ y₁ y₂ : EuclideanSpace ℝ (Fin 2),
      y₁ ≠ y₂ ∧
        IsMinOn (regLinearObj lInfSeminormFinTwo 1 (WithLp.toLp 2 ![(1 : ℝ), 0]) 0)
          Set.univ y₁ ∧
        IsMinOn (regLinearObj lInfSeminormFinTwo 1 (WithLp.toLp 2 ![(1 : ℝ), 0]) 0)
          Set.univ y₂ := by
  obtain ⟨u₁, u₂, hne, hu₁, hu₂⟩ := exists_two_isDualGrad_lInfSeminormFinTwo
  refine ⟨0 - (1 * dualNorm lInfSeminormFinTwo (WithLp.toLp 2 ![(1 : ℝ), 0])) • u₁,
    0 - (1 * dualNorm lInfSeminormFinTwo (WithLp.toLp 2 ![(1 : ℝ), 0])) • u₂, ?_,
    isMinOn_regLinearObj_sub_smul_dualGrad isDefinite_lInfSeminormFinTwo zero_lt_one hu₁ 0,
    isMinOn_regLinearObj_sub_smul_dualGrad isDefinite_lInfSeminormFinTwo zero_lt_one hu₂ 0⟩
  intro heq
  have hdn : dualNorm lInfSeminormFinTwo (WithLp.toLp 2 ![(1 : ℝ), 0]) = 1 := by
    rw [dualNorm_lInfSeminormFinTwo]
    change |(1 : ℝ)| + |(0 : ℝ)| = 1
    norm_num
  rw [hdn, one_mul, one_smul, one_smul, zero_sub, zero_sub, neg_inj] at heq
  exact hne heq

end LInfFinTwoWitness

end Optimization
