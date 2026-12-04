module

public import PaperLib.Dynamics.InfiniteDimensional.DeterminingModes
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Completeness Defect of Linear Functionals and Chebotarev's Projection Inequality

In the approximation and data assimilation theory of infinite-dimensional dynamical systems
(Chebotarev, *Differ. Uravn.* 46 (2010), no. 10, 1495–1503), a finite family of observation
functionals $(\ell_i)_{i \in \iota}$ on a normed space $V$ need not be complete in $V$ in order to
control trajectories in a target space $H$ embedded via $\iota_{VH} : V \to_L H$. The
*completeness defect*
$$
  \delta_L = \sup \bigl\{ \|\iota_{VH} w\|_H \;\big|\; w \in V,\;
    (\forall i \in \iota,\; \ell_i(w) = 0),\; \|w\|_V \le 1 \bigr\}
$$
quantifies the worst-case $H$-norm lost on the common kernel of $(\ell_i)_{i \in \iota}$. When
$\iota$ is finite, Chebotarev's projection inequality yields a constant $C \ge 0$ such that
$$
  \|\iota_{VH} w\|_H \le C \max_{i \in \iota} |\ell_i(w)| + \delta_L\,\|w\|_V
  \qquad \text{for all } w \in V,
$$
interpolating continuously between total functional recovery ($\delta_L = 0$) and the unmeasured
operator bound ($\delta_L = \|\iota_{VH}\|$).

## Main declarations

- `PaperLib.Dynamics.Semigroup.completenessDefect`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_def`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_nonneg`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_le_opNorm`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_apply_le`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_mono`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_comp_equiv`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_isEmpty`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_zero_map`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_zero_functionals`.
- `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm`,
  `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm_def`,
  `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm_nonneg`,
  `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm_smul`,
  `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm_add_le`,
  `PaperLib.Dynamics.Semigroup.abs_apply_le_functionalMaxSeminorm`,
  `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm_eq_norm_functionalFamilyEval`.
- `PaperLib.Dynamics.Semigroup.exists_le_mul_add_completenessDefect`,
  `PaperLib.Dynamics.Semigroup.le_mul_add_functionalMaxSeminorm_of_completenessDefect`,
  `PaperLib.Dynamics.Semigroup.isDeterminingFunctionalFamily_of_completenessDefect_eq_zero`,
  `PaperLib.Dynamics.Semigroup.isDeterminingFunctionalFamily_of_completenessDefect_lt`.
- `PaperLib.Dynamics.Semigroup.completenessDefect_eq_zero_of_ker_le_ker`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_eq_zero_iff`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_eq_zero_iff_of_injective`,
  `PaperLib.Dynamics.Semigroup.eq_zero_of_completenessDefect_eq_zero_of_injective`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_id_eq_zero_or_one`,
  `PaperLib.Dynamics.Semigroup.exists_norm_eq_completenessDefect`.
- `PaperLib.Dynamics.Semigroup.completenessDefect_planarCoordFunctional_zero`,
  `PaperLib.Dynamics.Semigroup.completenessDefect_planarCoordFunctional_pair`,
  `PaperLib.Dynamics.Semigroup.exists_not_norm_le_completenessDefect_mul`,
  `PaperLib.Dynamics.Semigroup.exists_not_le_mul_add_of_lt_completenessDefect`,
  `PaperLib.Dynamics.Semigroup.exists_infDim_isDeterminingFunctionalFamily`.
-/

public section

namespace PaperLib.Dynamics.Semigroup

open _root_.Dynamics.Semigroup

/-! ### Completeness defect of a family of continuous linear functionals -/

section CompletenessDefectBasic
variable {V H ι κ : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- The **completeness defect** (Chebotarev, 2010) of a family of continuous linear functionals
$(\ell_i)_{i \in \iota}$ on $V$ relative to a continuous linear operator
$\iota_{VH} : V \to_L H$:
$$
  \delta_L = \sup \bigl\{ \|\iota_{VH} w\|_H \;\big|\; w \in V,\;
    (\forall i \in \iota,\; \ell_i(w) = 0),\; \|w\|_V \le 1 \bigr\}.
$$ -/
@[expose] noncomputable def completenessDefect (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) : ℝ :=
  sSup { r : ℝ | ∃ w : V, (∀ i : ι, ℓ i w = 0) ∧ ‖w‖ ≤ 1 ∧ r = ‖ιVH w‖ }

lemma completenessDefect_def (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) :
    completenessDefect ιVH ℓ =
      sSup { r : ℝ | ∃ w : V, (∀ i : ι, ℓ i w = 0) ∧ ‖w‖ ≤ 1 ∧ r = ‖ιVH w‖ } := rfl

private lemma zero_mem_completenessDefectSet (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) :
    (0 : ℝ) ∈ { r : ℝ | ∃ w : V, (∀ i : ι, ℓ i w = 0) ∧ ‖w‖ ≤ 1 ∧ r = ‖ιVH w‖ } :=
  ⟨0, fun i ↦ map_zero (ℓ i), by simp, by simp⟩

private lemma bddAbove_completenessDefectSet (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) :
    BddAbove { r : ℝ | ∃ w : V, (∀ i : ι, ℓ i w = 0) ∧ ‖w‖ ≤ 1 ∧ r = ‖ιVH w‖ } := by
  refine ⟨‖ιVH‖, ?_⟩
  rintro r ⟨w, _, hw, rfl⟩
  exact (ιVH.le_opNorm w).trans (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg ιVH) hw)

/-- The completeness defect is always nonnegative. -/
theorem completenessDefect_nonneg (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) :
    0 ≤ completenessDefect ιVH ℓ :=
  le_csSup (bddAbove_completenessDefectSet ιVH ℓ) (zero_mem_completenessDefectSet ιVH ℓ)

/-- The completeness defect never exceeds the operator norm $\|\iota_{VH}\|$. -/
theorem completenessDefect_le_opNorm (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) :
    completenessDefect ιVH ℓ ≤ ‖ιVH‖ := by
  refine csSup_le ⟨0, zero_mem_completenessDefectSet ιVH ℓ⟩ ?_
  rintro r ⟨w, _, hw, rfl⟩
  exact (ιVH.le_opNorm w).trans (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg ιVH) hw)

/-- Unit-ball kernel bound: if $\ell_i(w) = 0$ for all $i \in \iota$ and $\|w\|_V \le 1$, then
$\|\iota_{VH} w\|_H \le \delta_L$. -/
theorem norm_apply_le_completenessDefect_of_le_one (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ)
    {w : V} (hker : ∀ i : ι, ℓ i w = 0) (hw : ‖w‖ ≤ 1) :
    ‖ιVH w‖ ≤ completenessDefect ιVH ℓ :=
  le_csSup (bddAbove_completenessDefectSet ιVH ℓ) ⟨w, hker, hw, rfl⟩

/-- Upper-bound characterization of the completeness defect: if $c \in \mathbb{R}$ bounds
$\|\iota_{VH} w\|_H$ for every $w \in \bigcap_i \ker \ell_i$ with $\|w\|_V \le 1$, then
$\delta_L \le c$. -/
theorem completenessDefect_le_of_forall (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) {c : ℝ}
    (h : ∀ w : V, (∀ i : ι, ℓ i w = 0) → ‖w‖ ≤ 1 → ‖ιVH w‖ ≤ c) :
    completenessDefect ιVH ℓ ≤ c := by
  refine csSup_le ⟨0, zero_mem_completenessDefectSet ιVH ℓ⟩ ?_
  rintro r ⟨w, hker, hw, rfl⟩
  exact h w hker hw

/-- **Homogeneous kernel estimate**: for every $w \in V$ satisfying $\ell_i(w) = 0$ for all
$i \in \iota$, $\|\iota_{VH} w\|_H \le \delta_L\,\|w\|_V$. -/
theorem completenessDefect_apply_le (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) {w : V}
    (hker : ∀ i : ι, ℓ i w = 0) :
    ‖ιVH w‖ ≤ completenessDefect ιVH ℓ * ‖w‖ := by
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hwpos
  · rw [← hw0, mul_zero]
    by_contra! hpos
    let t : ℝ := (completenessDefect ιVH ℓ + 1) / ‖ιVH w‖
    have ht_pos : 0 < t := div_pos (by linarith [completenessDefect_nonneg ιVH ℓ]) hpos
    have htw_norm : ‖t • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, ← hw0, mul_zero]
      exact zero_le_one
    have htw_ker : ∀ i : ι, ℓ i (t • w) = 0 := fun i ↦ by rw [map_smul, hker i, smul_zero]
    have hle := norm_apply_le_completenessDefect_of_le_one ιVH ℓ htw_ker htw_norm
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hle
    have hmul : t * ‖ιVH w‖ = completenessDefect ιVH ℓ + 1 :=
      div_mul_cancel₀ _ hpos.ne'
    linarith
  · have hinv_pos : 0 < ‖w‖⁻¹ := inv_pos.mpr hwpos
    have hu_norm : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hinv_pos.le, inv_mul_cancel₀ hwpos.ne']
    have hu_ker : ∀ i : ι, ℓ i (‖w‖⁻¹ • w) = 0 := fun i ↦ by rw [map_smul, hker i, smul_zero]
    have hle := norm_apply_le_completenessDefect_of_le_one ιVH ℓ hu_ker hu_norm
    rw [map_smul, norm_smul, Real.norm_of_nonneg hinv_pos.le] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hwpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hwpos.ne', one_mul, mul_comm] at hmul

/-- **Monotonicity under adding functionals**: enlarging the family of functionals (equivalently,
passing to a subfamily $\ell \circ f$) decreases the completeness defect. -/
theorem completenessDefect_mono (ιVH : V →L[ℝ] H) {ℓ : κ → V →L[ℝ] ℝ} (f : ι → κ) :
    completenessDefect ιVH ℓ ≤ completenessDefect ιVH (ℓ ∘ f) := by
  refine completenessDefect_le_of_forall ιVH ℓ fun w hker hw ↦ ?_
  exact norm_apply_le_completenessDefect_of_le_one ιVH (ℓ ∘ f) (fun i ↦ hker (f i)) hw

/-- Reindexing invariance of `PaperLib.Dynamics.Semigroup.completenessDefect` along an index
equivalence. -/
theorem completenessDefect_comp_equiv (ιVH : V →L[ℝ] H) {ℓ : κ → V →L[ℝ] ℝ} (e : ι ≃ κ) :
    completenessDefect ιVH (ℓ ∘ e) = completenessDefect ιVH ℓ := by
  refine le_antisymm ?_ (completenessDefect_mono ιVH e)
  have h := completenessDefect_mono ιVH (ℓ := ℓ ∘ e) e.symm
  have hcomp : (ℓ ∘ e) ∘ e.symm = ℓ := by ext k; simp
  rwa [hcomp] at h

/-- When the index set $\iota$ is empty, the completeness defect equals $\|\iota_{VH}\|$. -/
theorem completenessDefect_isEmpty [IsEmpty ι] (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) :
    completenessDefect ιVH ℓ = ‖ιVH‖ := by
  refine le_antisymm (completenessDefect_le_opNorm ιVH ℓ) ?_
  refine ContinuousLinearMap.opNorm_le_bound ιVH (completenessDefect_nonneg ιVH ℓ) fun w ↦ ?_
  exact completenessDefect_apply_le ιVH ℓ fun i ↦ IsEmpty.elim ‹IsEmpty ι› i

/-- The completeness defect of the zero operator $0 : V \to_L H$ is $0$. -/
@[simp] theorem completenessDefect_zero_map (ℓ : ι → V →L[ℝ] ℝ) :
    completenessDefect (0 : V →L[ℝ] H) ℓ = 0 :=
  le_antisymm
    (completenessDefect_le_of_forall (0 : V →L[ℝ] H) ℓ fun _ _ _ ↦ by simp)
    (completenessDefect_nonneg (0 : V →L[ℝ] H) ℓ)

/-- When every functional $\ell_i$ is zero, the completeness defect equals $\|\iota_{VH}\|$. -/
theorem completenessDefect_zero_functionals (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ)
    (hzero : ∀ i : ι, ℓ i = 0) :
    completenessDefect ιVH ℓ = ‖ιVH‖ := by
  refine le_antisymm (completenessDefect_le_opNorm ιVH ℓ) ?_
  refine ContinuousLinearMap.opNorm_le_bound ιVH (completenessDefect_nonneg ιVH ℓ) fun w ↦ ?_
  exact completenessDefect_apply_le ιVH ℓ fun i ↦ by simp [hzero i]

end CompletenessDefectBasic

/-! ### Maximal functional seminorm -/

section FunctionalMaxSeminorm
open scoped Pointwise
variable {V ι : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **maximal functional seminorm** $\eta_L(w) = \sup_{i \in \iota} |\ell_i(w)|$ induced by a
family of continuous linear functionals $(\ell_i)_{i \in \iota}$ on $V$ (evaluating to $0$ when
$\iota$ is empty). -/
@[expose] noncomputable def functionalMaxSeminorm (ℓ : ι → V →L[ℝ] ℝ) (w : V) : ℝ :=
  sSup (Set.range fun i : ι ↦ |ℓ i w|)

lemma functionalMaxSeminorm_def (ℓ : ι → V →L[ℝ] ℝ) (w : V) :
    functionalMaxSeminorm ℓ w = sSup (Set.range fun i : ι ↦ |ℓ i w|) := rfl

/-- Evaluating `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm` at $0$ gives $0$. -/
@[simp] theorem functionalMaxSeminorm_zero (ℓ : ι → V →L[ℝ] ℝ) :
    functionalMaxSeminorm ℓ 0 = 0 := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · rw [functionalMaxSeminorm_def, Set.range_eq_empty, Real.sSup_empty]
  · have hrange : (Set.range fun i : ι ↦ |ℓ i 0|) = {0} := by
      ext r; simp
    rw [functionalMaxSeminorm_def, hrange, csSup_singleton]

/-- `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm` is always nonnegative. -/
theorem functionalMaxSeminorm_nonneg (ℓ : ι → V →L[ℝ] ℝ) (w : V) :
    0 ≤ functionalMaxSeminorm ℓ w :=
  Real.sSup_nonneg (by rintro r ⟨i, rfl⟩; exact abs_nonneg _)

/-- Absolute homogeneity of `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm`:
$\eta_L(c \cdot w) = |c|\,\eta_L(w)$ for all $c \in \mathbb{R}$ and $w \in V$. -/
theorem functionalMaxSeminorm_smul (ℓ : ι → V →L[ℝ] ℝ) (c : ℝ) (w : V) :
    functionalMaxSeminorm ℓ (c • w) = |c| * functionalMaxSeminorm ℓ w := by
  have hrange : (Set.range fun i : ι ↦ |ℓ i (c • w)|) =
      (|c|) • (Set.range fun i : ι ↦ |ℓ i w|) := by
    ext r; simp [Set.mem_smul_set, map_smul, smul_eq_mul, abs_mul]
  rw [functionalMaxSeminorm_def, hrange, Real.sSup_smul_of_nonneg (abs_nonneg c),
    smul_eq_mul, functionalMaxSeminorm_def]

/-- Sign invariance of `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm`:
$\eta_L(-w) = \eta_L(w)$. -/
@[simp] theorem functionalMaxSeminorm_neg (ℓ : ι → V →L[ℝ] ℝ) (w : V) :
    functionalMaxSeminorm ℓ (-w) = functionalMaxSeminorm ℓ w := by
  simpa using functionalMaxSeminorm_smul ℓ (-1 : ℝ) w

/-- Pointwise coordinate dominance: for a finite family $(\ell_i)_{i \in \iota}$,
$|\ell_i(w)| \le \eta_L(w)$ for every $i \in \iota$. -/
theorem abs_apply_le_functionalMaxSeminorm [Finite ι] (ℓ : ι → V →L[ℝ] ℝ) (w : V) (i : ι) :
    |ℓ i w| ≤ functionalMaxSeminorm ℓ w :=
  le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- Subadditivity of `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm` for finite families:
$\eta_L(u + v) \le \eta_L(u) + \eta_L(v)$. -/
theorem functionalMaxSeminorm_add_le [Finite ι] (ℓ : ι → V →L[ℝ] ℝ) (u v : V) :
    functionalMaxSeminorm ℓ (u + v) ≤ functionalMaxSeminorm ℓ u + functionalMaxSeminorm ℓ v := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · simp only [functionalMaxSeminorm_def, Set.range_eq_empty, Real.sSup_empty, add_zero, le_rfl]
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro r ⟨i, rfl⟩
    calc
      |ℓ i (u + v)| = |ℓ i u + ℓ i v| := by rw [map_add]
      _ ≤ |ℓ i u| + |ℓ i v| := abs_add_le _ _
      _ ≤ functionalMaxSeminorm ℓ u + functionalMaxSeminorm ℓ v :=
        add_le_add (abs_apply_le_functionalMaxSeminorm ℓ u i)
          (abs_apply_le_functionalMaxSeminorm ℓ v i)

/-- Triangle inequality for differences under `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm`.
-/
theorem functionalMaxSeminorm_sub_le [Finite ι] (ℓ : ι → V →L[ℝ] ℝ) (u v : V) :
    functionalMaxSeminorm ℓ (u - v) ≤ functionalMaxSeminorm ℓ u + functionalMaxSeminorm ℓ v := by
  rw [sub_eq_add_neg]
  simpa only [functionalMaxSeminorm_neg] using functionalMaxSeminorm_add_le ℓ u (-v)

/-- Upper-bound characterization of `PaperLib.Dynamics.Semigroup.functionalMaxSeminorm` for
$c \ge 0$. -/
theorem functionalMaxSeminorm_le_iff [Finite ι] (ℓ : ι → V →L[ℝ] ℝ) (w : V) {c : ℝ} (hc : 0 ≤ c) :
    functionalMaxSeminorm ℓ w ≤ c ↔ ∀ i : ι, |ℓ i w| ≤ c := by
  refine ⟨fun h i ↦ (abs_apply_le_functionalMaxSeminorm ℓ w i).trans h, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with hemp | hne
  · simp [functionalMaxSeminorm_def, Set.range_eq_empty, Real.sSup_empty, hc]
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro r ⟨i, rfl⟩
    exact h i

/-- Vanishing characterization: $\eta_L(w) = 0$ if and only if $\ell_i(w) = 0$ for all
$i \in \iota$. -/
theorem functionalMaxSeminorm_eq_zero_iff [Finite ι] (ℓ : ι → V →L[ℝ] ℝ) (w : V) :
    functionalMaxSeminorm ℓ w = 0 ↔ ∀ i : ι, ℓ i w = 0 := by
  rw [le_antisymm_iff]
  simp only [functionalMaxSeminorm_nonneg, and_true,
    functionalMaxSeminorm_le_iff ℓ w le_rfl, abs_nonpos_iff]

/-- Identification with the supremum norm on $\mathbb{R}^\iota$: for `[Fintype ι]`,
$\eta_L(w) = \|L_{\mathcal{F}}(w)\|_\infty$. -/
theorem functionalMaxSeminorm_eq_norm_functionalFamilyEval [Fintype ι]
    (ℓ : ι → V →L[ℝ] ℝ) (w : V) :
    functionalMaxSeminorm ℓ w = ‖functionalFamilyEval ℓ w‖ := by
  refine le_antisymm ?_ ?_
  · rw [functionalMaxSeminorm_le_iff ℓ w (norm_nonneg _)]
    intro i
    simpa [functionalFamilyEval_apply] using norm_le_pi_norm (functionalFamilyEval ℓ w) i
  · rw [pi_norm_le_iff_of_nonneg (functionalMaxSeminorm_nonneg ℓ w)]
    intro i
    simpa [functionalFamilyEval_apply] using abs_apply_le_functionalMaxSeminorm ℓ w i

end FunctionalMaxSeminorm

/-! ### Chebotarev's projection inequality and small-defect determination -/

section ChebotarevProjectionInequality

/-- **Chebotarev's projection inequality** (Chebotarev, 2010): for any finite family of continuous
linear functionals $(\ell_i)_{i \in \iota}$ on a real normed space $V$ and any continuous linear
operator $\iota_{VH} : V \to_L H$, there exists $C \ge 0$ such that
$$
  \|\iota_{VH} w\|_H \le C\,\eta_L(w) + \delta_L\,\|w\|_V
  \qquad \text{for all } w \in V.
$$ -/
theorem exists_le_mul_add_completenessDefect {V H ι : Type*} [Finite ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : V,
      ‖ιVH w‖ ≤ C * functionalMaxSeminorm ℓ w + completenessDefect ιVH ℓ * ‖w‖ := by
  let _ := Fintype.ofFinite ι
  let Φ : V →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi ℓ
  let K : Submodule ℝ V := LinearMap.ker Φ.toLinearMap
  obtain ⟨M, hKM⟩ := Submodule.exists_isCompl K
  let ΦM : M →L[ℝ] (ι → ℝ) := Φ.comp M.subtypeL
  have hΦM_inj : Function.Injective ΦM := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have hmK : (m : V) ∈ K := by
      change Φ (m : V) = 0
      exact hm
    have hm_bot : (m : V) ∈ (⊥ : Submodule ℝ V) := by
      rw [← hKM.inf_eq_bot]
      exact Submodule.mem_inf.mpr ⟨hmK, m.2⟩
    exact Subtype.ext ((Submodule.mem_bot ℝ).mp hm_bot)
  have hleft : ΦM.HasLeftInverse :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hΦM_inj
  let g : (ι → ℝ) →L[ℝ] M := hleft.leftInverse
  let C₁ : ℝ := ‖g‖
  have hC₁_nonneg : 0 ≤ C₁ := ContinuousLinearMap.opNorm_nonneg g
  have hm_bound : ∀ m : M, ‖(m : V)‖ ≤ C₁ * functionalMaxSeminorm ℓ (m : V) := by
    intro m
    have hgm : g (ΦM m) = m := hleft.leftInverse_leftInverse m
    have hnorm_m : ‖(m : V)‖ = ‖m‖ := rfl
    have hΦ_norm : ‖Φ (m : V)‖ = functionalMaxSeminorm ℓ (m : V) := by
      symm
      exact functionalMaxSeminorm_eq_norm_functionalFamilyEval ℓ (m : V)
    calc
      ‖(m : V)‖ = ‖g (ΦM m)‖ := by rw [hgm, hnorm_m]
      _ ≤ C₁ * ‖ΦM m‖ := g.le_opNorm (ΦM m)
      _ = C₁ * ‖Φ (m : V)‖ := rfl
      _ = C₁ * functionalMaxSeminorm ℓ (m : V) := by rw [hΦ_norm]
  let δ : ℝ := completenessDefect ιVH ℓ
  have hδ_nonneg : 0 ≤ δ := completenessDefect_nonneg ιVH ℓ
  let C : ℝ := (δ + ‖ιVH‖) * C₁
  refine ⟨C, mul_nonneg (add_nonneg hδ_nonneg (ContinuousLinearMap.opNorm_nonneg ιVH))
    hC₁_nonneg, ?_⟩
  intro w
  have hw_top : w ∈ K ⊔ M := by rw [hKM.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hw_top with ⟨k, hkK, m, hmM, hkm⟩
  have hΦk : Φ k = 0 := hkK
  have hker_k : ∀ i : ι, ℓ i k = 0 := fun i ↦ congr_fun hΦk i
  have hΦ_eq : Φ m = Φ w := by
    rw [← hkm, map_add, hΦk, zero_add]
  have heta_eq : functionalMaxSeminorm ℓ m = functionalMaxSeminorm ℓ w := by
    have h1 : ‖Φ m‖ = functionalMaxSeminorm ℓ m :=
      (functionalMaxSeminorm_eq_norm_functionalFamilyEval ℓ m).symm
    have h2 : ‖Φ w‖ = functionalMaxSeminorm ℓ w :=
      (functionalMaxSeminorm_eq_norm_functionalFamilyEval ℓ w).symm
    rw [← h1, ← h2, hΦ_eq]
  have hm_le : ‖m‖ ≤ C₁ * functionalMaxSeminorm ℓ w := by
    simpa only [heta_eq] using hm_bound ⟨m, hmM⟩
  have hk_eq : k = w - m := eq_sub_of_add_eq hkm
  have hk_le : ‖k‖ ≤ ‖w‖ + C₁ * functionalMaxSeminorm ℓ w := by
    rw [hk_eq]
    exact (norm_sub_le w m).trans (add_le_add_right hm_le ‖w‖)
  have hιk_le : ‖ιVH k‖ ≤ δ * (‖w‖ + C₁ * functionalMaxSeminorm ℓ w) :=
    (completenessDefect_apply_le ιVH ℓ hker_k).trans (mul_le_mul_of_nonneg_left hk_le hδ_nonneg)
  have hιm_le : ‖ιVH m‖ ≤ ‖ιVH‖ * (C₁ * functionalMaxSeminorm ℓ w) :=
    (ιVH.le_opNorm m).trans
      (mul_le_mul_of_nonneg_left hm_le (ContinuousLinearMap.opNorm_nonneg ιVH))
  have hιw_le : ‖ιVH w‖ ≤ ‖ιVH k‖ + ‖ιVH m‖ := by
    rw [← hkm, map_add]
    exact norm_add_le (ιVH k) (ιVH m)
  have halg : δ * (‖w‖ + C₁ * functionalMaxSeminorm ℓ w) +
      ‖ιVH‖ * (C₁ * functionalMaxSeminorm ℓ w) =
      C * functionalMaxSeminorm ℓ w + δ * ‖w‖ := by
    dsimp only [C]
    ring
  linarith

/-- **Iterated squeezing with completeness defect**: if $\|\iota_{VH} w'\|_H \le q_0\,\|w\|_V +
M_0\,\|\iota_{VH} w\|_H$ with $M_0 \ge 0$, Chebotarev's projection inequality yields $C' \ge 0$
such that $\|\iota_{VH} w'\|_H \le (q_0 + M_0\,\delta_L)\,\|w\|_V + C'\,\eta_L(w)$. -/
theorem le_mul_add_functionalMaxSeminorm_of_completenessDefect {V H ι : Type*} [Finite ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) {q₀ M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ w w' : V,
      ‖ιVH w'‖ ≤ q₀ * ‖w‖ + M₀ * ‖ιVH w‖ →
      ‖ιVH w'‖ ≤ (q₀ + M₀ * completenessDefect ιVH ℓ) * ‖w‖ +
        C' * functionalMaxSeminorm ℓ w := by
  rcases exists_le_mul_add_completenessDefect ιVH ℓ with ⟨C, hC, hproj⟩
  refine ⟨M₀ * C, mul_nonneg hM₀ hC, fun w w' hstep ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hproj w) hM₀
  linarith [show q₀ * ‖w‖ + M₀ * (C * functionalMaxSeminorm ℓ w +
      completenessDefect ιVH ℓ * ‖w‖) =
      (q₀ + M₀ * completenessDefect ιVH ℓ) * ‖w‖ +
      (M₀ * C) * functionalMaxSeminorm ℓ w by ring]

/-- **Zero-defect unconditional determination**: if a finite family $(\ell_i)_{i \in \iota}$ on a
real normed space $H$ has vanishing completeness defect $\delta_L = 0$ relative to $\mathrm{id}_H$,
then $(\ell_i)_{i \in \iota}$ is a determining family of functionals for *every* one-parameter
family $S : \mathbb{R} \to H \to H$ on *every* subset $B \subseteq H$. -/
theorem isDeterminingFunctionalFamily_of_completenessDefect_eq_zero {H ι : Type*} [Finite ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ℓ : ι → H →L[ℝ] ℝ) (hdef : completenessDefect (ContinuousLinearMap.id ℝ H) ℓ = 0)
    (S : ℝ → H → H) (B : Set H) :
    IsDeterminingFunctionalFamily S B ℓ := by
  let _ := Fintype.ofFinite ι
  rcases exists_le_mul_add_completenessDefect (ContinuousLinearMap.id ℝ H) ℓ with ⟨C, hC, hproj⟩
  rw [isDeterminingFunctionalFamily_iff_isDeterminingObserver_functionalFamilyEval]
  refine (isDeterminingObserver_id S B).of_dist_le_mul (C := C) fun u v ↦ ?_
  have hbound := hproj (u - v)
  rw [ContinuousLinearMap.id_apply, hdef, zero_mul, add_zero,
    functionalMaxSeminorm_eq_norm_functionalFamilyEval, ← dist_eq_norm] at hbound
  have hdist : dist (functionalFamilyEval ℓ u) (functionalFamilyEval ℓ v) =
      ‖functionalFamilyEval ℓ (u - v)‖ := by
    rw [dist_eq_norm, functionalFamilyEval_sub]
  rwa [hdist]

/-- **Chebotarev small-defect determination theorem**: let $\iota_{VH} : V \to_L H$ be a
continuous linear operator from a real normed space $V$ to a real seminormed space $H$, and
suppose $S : \mathbb{R} \to V \to V$ is a forward-invariant semiflow on $B \subseteq V$
($S_0(x) = x$, $S_{t + s}(x) = S_t(S_s(x))$) satisfying the local Lipschitz bound
$\|S_\tau x - S_\tau y\|_V \le M\,\|x - y\|_V$ for $\tau \in [0, T]$ and the time-$T$
smoothing/squeezing bound $\|S_T x - S_T y\|_V \le q_0\,\|x - y\|_V + M_0\,\|\iota_{VH}(x - y)\|_H$
with $M_0 \ge 0$. Whenever a finite family $(\ell_i)_{i \in \iota}$ on $V$ has completeness
defect $\delta_L(\iota_{VH}, \ell)$ small enough that
$q_0 + M_0\,\delta_L(\iota_{VH}, \ell) < 1$ (even when $q_0 + M_0\,\|\iota_{VH}\| \ge 1$),
$(\ell_i)_{i \in \iota}$ is a determining family of functionals for $S$ on $B$. -/
theorem isDeterminingFunctionalFamily_of_completenessDefect_lt {V H ι : Type*} [Finite ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {ιVH : V →L[ℝ] H} {S : ℝ → V → V} {B : Set V} {ℓ : ι → V →L[ℝ] ℝ} {T q₀ M₀ M : ℝ}
    (hzero : ∀ x : V, S 0 x = x)
    (hadd : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : V, S (t + s) x = S t (S s x))
    (hB : IsForwardInvariant S B) (hT : 0 < T) (hM₀ : 0 ≤ M₀)
    (hsmall : q₀ + M₀ * completenessDefect ιVH ℓ < 1)
    (hcont : ∀ x ∈ B, ∀ y ∈ B, ∀ ⦃τ : ℝ⦄, τ ∈ Set.Icc 0 T → ‖S τ x - S τ y‖ ≤ M * ‖x - y‖)
    (hstep : ∀ x ∈ B, ∀ y ∈ B,
      ‖S T x - S T y‖ ≤ q₀ * ‖x - y‖ + M₀ * ‖ιVH (x - y)‖) :
    IsDeterminingFunctionalFamily S B ℓ := by
  let _ := Fintype.ofFinite ι
  rcases exists_le_mul_add_completenessDefect ιVH ℓ with ⟨C, hC, hproj⟩
  rw [isDeterminingFunctionalFamily_iff_isDeterminingObserver_functionalFamilyEval]
  refine isDeterminingObserver_of_foiasProdi hadd hB hT hsmall (C := M₀ * C) (M := M)
    (fun x hx y hy τ hτ ↦ ?_) (fun x hx y hy δ hδ ↦ ?_)
  · rw [dist_eq_norm, dist_eq_norm]
    have hnonneg : 0 ≤ M₀ * C * dist (functionalFamilyEval ℓ (S τ x))
        (functionalFamilyEval ℓ (S τ y)) :=
      mul_nonneg (mul_nonneg hM₀ hC) dist_nonneg
    linarith [hcont x hx y hy hτ]
  · refine ⟨0, ⟨le_rfl, hT.le⟩, ?_⟩
    rw [dist_eq_norm, dist_eq_norm, hzero x, hzero y]
    have hproj_xy := hproj (x - y)
    rw [functionalMaxSeminorm_eq_norm_functionalFamilyEval, functionalFamilyEval_sub] at hproj_xy
    have hdist_eval : dist (functionalFamilyEval ℓ x) (functionalFamilyEval ℓ y) =
        ‖functionalFamilyEval ℓ x - functionalFamilyEval ℓ y‖ := dist_eq_norm _ _
    have hmul := mul_le_mul_of_nonneg_left hproj_xy hM₀
    have hstep_xy := hstep x hx y hy
    linarith [show M₀ * (C * ‖functionalFamilyEval ℓ x - functionalFamilyEval ℓ y‖ +
        completenessDefect ιVH ℓ * ‖x - y‖) =
        M₀ * completenessDefect ιVH ℓ * ‖x - y‖ +
        M₀ * C * dist (functionalFamilyEval ℓ x) (functionalFamilyEval ℓ y) by
        rw [hdist_eval]; ring]

end ChebotarevProjectionInequality

/-! ### Completeness characterization and unit-ball attainment -/

section CompletenessCharacterization

/-- If $\iota_{VH}$ vanishes on $\bigcap_{i \in \iota} \ker \ell_i$, then $\delta_L = 0$. -/
theorem completenessDefect_eq_zero_of_ker_le_ker {V H ι : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ)
    (hker : ∀ w : V, (∀ i : ι, ℓ i w = 0) → ιVH w = 0) :
    completenessDefect ιVH ℓ = 0 :=
  le_antisymm
    (completenessDefect_le_of_forall ιVH ℓ fun w hw _ ↦ by rw [hker w hw, norm_zero])
    (completenessDefect_nonneg ιVH ℓ)

/-- **Vanishing-defect characterization**: the completeness defect $\delta_L$ vanishes if and
only if $\iota_{VH}$ vanishes identically on the common kernel $\bigcap_{i \in \iota} \ker \ell_i$.
-/
theorem completenessDefect_eq_zero_iff {V H ι : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) :
    completenessDefect ιVH ℓ = 0 ↔ ∀ w : V, (∀ i : ι, ℓ i w = 0) → ιVH w = 0 := by
  refine ⟨fun hdef w hw ↦ ?_, completenessDefect_eq_zero_of_ker_le_ker ιVH ℓ⟩
  have hle := completenessDefect_apply_le ιVH ℓ hw
  rw [hdef, zero_mul] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- When $\iota_{VH}$ is injective, $\delta_L = 0$ if and only if the family
$(\ell_i)_{i \in \iota}$ separates points from $0$ (is total on $V$). -/
theorem completenessDefect_eq_zero_iff_of_injective {V H ι : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ιVH : V →L[ℝ] H} (hinj : Function.Injective ιVH) (ℓ : ι → V →L[ℝ] ℝ) :
    completenessDefect ιVH ℓ = 0 ↔ ∀ w : V, (∀ i : ι, ℓ i w = 0) → w = 0 := by
  rw [completenessDefect_eq_zero_iff]
  refine forall_congr' fun w ↦ imp_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ hinj (h.trans (map_zero ιVH).symm), fun h ↦ by rw [h, map_zero]⟩

/-- If $\iota_{VH}$ is injective and $\delta_L = 0$, any $w \in V$ annihilated by every $\ell_i$
equals $0$. -/
theorem eq_zero_of_completenessDefect_eq_zero_of_injective {V H ι : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ιVH : V →L[ℝ] H} (hinj : Function.Injective ιVH) {ℓ : ι → V →L[ℝ] ℝ}
    (hdef : completenessDefect ιVH ℓ = 0) {w : V} (hw : ∀ i : ι, ℓ i w = 0) :
    w = 0 :=
  (completenessDefect_eq_zero_iff_of_injective hinj ℓ).mp hdef w hw

/-- For the identity operator $\mathrm{id}_H : H \to_L H$ on a real normed space $H$, the
completeness defect of any family of continuous linear functionals $(\ell_i)_{i \in \iota}$ can
only take the values $0$ or $1$. -/
theorem completenessDefect_id_eq_zero_or_one {H ι : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (ℓ : ι → H →L[ℝ] ℝ) :
    completenessDefect (ContinuousLinearMap.id ℝ H) ℓ = 0 ∨
      completenessDefect (ContinuousLinearMap.id ℝ H) ℓ = 1 := by
  by_cases hker : ∀ w : H, (∀ i : ι, ℓ i w = 0) → w = 0
  · exact Or.inl (completenessDefect_eq_zero_of_ker_le_ker _ ℓ hker)
  · push Not at hker
    rcases hker with ⟨w, hw_ker, hw_ne⟩
    refine Or.inr (le_antisymm ?_ ?_)
    · exact (completenessDefect_le_opNorm _ ℓ).trans ContinuousLinearMap.norm_id_le
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hu_norm : ‖‖w‖⁻¹ • w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      have hu_ker : ∀ i : ι, ℓ i (‖w‖⁻¹ • w) = 0 := fun i ↦ by rw [map_smul, hw_ker i, smul_zero]
      simpa [hu_norm] using norm_apply_le_completenessDefect_of_le_one
        (ContinuousLinearMap.id ℝ H) ℓ hu_ker hu_norm.le

/-- **Unit-ball attainment on proper spaces** (in particular, all finite-dimensional real normed
spaces): when $V$ is proper, there exists $w_0 \in \bigcap_{i \in \iota} \ker \ell_i$ with
$\|w_0\|_V \le 1$ attaining $\|\iota_{VH} w_0\|_H = \delta_L$. -/
theorem exists_norm_eq_completenessDefect {V H ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) :
    ∃ w₀ : V, (∀ i : ι, ℓ i w₀ = 0) ∧ ‖w₀‖ ≤ 1 ∧ ‖ιVH w₀‖ = completenessDefect ιVH ℓ := by
  let S : Set V := (⋂ i : ι, (ℓ i) ⁻¹' {(0 : ℝ)}) ∩ Metric.closedBall (0 : V) 1
  have hS_closed_ker : IsClosed (⋂ i : ι, (ℓ i) ⁻¹' {(0 : ℝ)}) :=
    isClosed_iInter fun i ↦ isClosed_singleton.preimage (ℓ i).continuous
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : V) 1).inter_left hS_closed_ker
  have hS_ne : S.Nonempty := ⟨0, Set.mem_inter
    (Set.mem_iInter.mpr fun i ↦ by simp) (Metric.mem_closedBall_self zero_le_one)⟩
  obtain ⟨w₀, hw₀S, hmax⟩ := hS_compact.exists_isMaxOn hS_ne ιVH.continuous.norm.continuousOn
  have hw₀_ker : ∀ i : ι, ℓ i w₀ = 0 := fun i ↦ Set.mem_iInter.mp hw₀S.1 i
  have hw₀_ball : ‖w₀‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw₀S.2
  refine ⟨w₀, hw₀_ker, hw₀_ball, le_antisymm
    (norm_apply_le_completenessDefect_of_le_one ιVH ℓ hw₀_ker hw₀_ball) ?_⟩
  refine completenessDefect_le_of_forall ιVH ℓ fun w hker hw ↦ ?_
  have hwS : w ∈ S := Set.mem_inter
    (Set.mem_iInter.mpr fun i ↦ hker i)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  exact hmax hwS

end CompletenessCharacterization

/-! ### Planar coordinate witnesses and sharpness counterexamples -/

section PlanarCompletenessWitnesses

/-- Observing only the first coordinate functional $w \mapsto w_0$ on `EuclideanSpace ℝ (Fin 2)`
gives completeness defect $\delta_L = 1$ relative to $\mathrm{id}$. -/
theorem completenessDefect_planarCoordFunctional_zero :
    completenessDefect (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun _ : Fin 1 ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) = 1 := by
  refine le_antisymm ?_ ?_
  · exact (completenessDefect_le_opNorm _ _).trans (ContinuousLinearMap.norm_id_le)
  · let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    have hker : ∀ i : Fin 1,
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) e₁ = 0 :=
      fun _ ↦ by simp [e₁]
    have hnorm : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    simpa [hnorm] using
      norm_apply_le_completenessDefect_of_le_one
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun _ : Fin 1 ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
        hker hnorm.le

/-- Observing both coordinate functionals $(w_0, w_1)$ on `EuclideanSpace ℝ (Fin 2)` gives
completeness defect $\delta_L = 0$ relative to $\mathrm{id}$. -/
theorem completenessDefect_planarCoordFunctional_pair :
    completenessDefect (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun j : Fin 2 ↦
        (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) = 0 := by
  refine completenessDefect_eq_zero_of_ker_le_ker _ _ fun w hker ↦ ?_
  ext j
  fin_cases j
  · exact hker 0
  · exact hker 1

/-- **Necessity of the seminorm term $C\,\eta_L(w)$**: even when $\delta_L = 0$, the bound
$\|\iota_{VH} w\| \le \delta_L\,\|w\|$ fails without the $C\,\eta_L(w)$ term. -/
theorem exists_not_norm_le_completenessDefect_mul :
    ∃ (V H ι : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H)
      (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) (w : V),
      ¬ ‖ιVH w‖ ≤ completenessDefect ιVH ℓ * ‖w‖ := by
  refine ⟨EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2), Fin 2,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)),
    (fun j : Fin 2 ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)),
    !₂[1, 0], ?_⟩
  rw [completenessDefect_planarCoordFunctional_pair, zero_mul, ContinuousLinearMap.id_apply]
  have hnorm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have hsq : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  rw [hnorm]
  norm_num

/-- **Sharpness of the completeness defect coefficient $\delta_L$**: in Chebotarev's inequality
$\|\iota_{VH} w\| \le C\,\eta_L(w) + \delta\,\|w\|$, the coefficient $\delta = \delta_L$ cannot be
replaced by any $\delta < \delta_L$. -/
theorem exists_not_le_mul_add_of_lt_completenessDefect :
    ∃ (V H ι : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H)
      (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ),
      ∀ C δ : ℝ, δ < completenessDefect ιVH ℓ →
        ¬ ∀ w : V, ‖ιVH w‖ ≤ C * functionalMaxSeminorm ℓ w + δ * ‖w‖ := by
  refine ⟨EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2), Fin 1,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)),
    (fun _ : Fin 1 ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)),
    ?_⟩
  rw [completenessDefect_planarCoordFunctional_zero]
  intro C δ hδ hall
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hspec := hall e₁
  have heta : functionalMaxSeminorm
      (fun _ : Fin 1 ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      e₁ = 0 := by
    rw [functionalMaxSeminorm_eq_zero_iff]
    intro _
    simp [e₁]
  have hnorm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  rw [ContinuousLinearMap.id_apply, heta, hnorm, mul_zero, zero_add, mul_one] at hspec
  linarith

/-- **Infinite-dimensional non-vacuity witness** for
`PaperLib.Dynamics.Semigroup.isDeterminingFunctionalFamily_of_completenessDefect_lt`: on
$\ell^2(\mathbb{N}, \mathbb{R})$ (an infinite-dimensional real Hilbert space), there exist a
bounded linear operator $\iota_{VH}$, a semiflow $S$ with an exponentially growing unstable mode,
and a single observation functional $\ell$ such that $0 < \delta_L(\iota_{VH}, \ell) = 1/2 < 1$,
$q_0 + M_0 \ge 1$, $q_0 + M_0\,\|\iota_{VH}\| \ge 1$, yet
$q_0 + M_0\,\delta_L(\iota_{VH}, \ell) < 1$, making $(\ell)$ a determining family for $S$ on
`Set.univ` (whereas the empty functional family fails to be determining). -/
theorem exists_infDim_isDeterminingFunctionalFamily :
    ∃ (V H ι : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H) (_ : Finite ι)
      (ιVH : V →L[ℝ] H) (S : ℝ → V → V) (B : Set V) (ℓ : ι → V →L[ℝ] ℝ) (T q₀ M₀ M : ℝ),
      ¬ FiniteDimensional ℝ V ∧
      (∀ x : V, S 0 x = x) ∧
      (∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : V, S (t + s) x = S t (S s x)) ∧
      IsForwardInvariant S B ∧
      0 < T ∧ 0 ≤ M₀ ∧ 1 ≤ q₀ + M₀ ∧ 1 ≤ q₀ + M₀ * ‖ιVH‖ ∧
      0 < completenessDefect ιVH ℓ ∧ completenessDefect ιVH ℓ < 1 ∧
      q₀ + M₀ * completenessDefect ιVH ℓ < 1 ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ ⦃τ : ℝ⦄, τ ∈ Set.Icc 0 T → ‖S τ x - S τ y‖ ≤ M * ‖x - y‖) ∧
      (∀ x ∈ B, ∀ y ∈ B, ‖S T x - S T y‖ ≤ q₀ * ‖x - y‖ + M₀ * ‖ιVH (x - y)‖) ∧
      IsDeterminingFunctionalFamily S B ℓ ∧
      ¬ IsDeterminingFunctionalFamily S B (fun _ : Fin 0 ↦ (0 : V →L[ℝ] ℝ)) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let e : ℕ → H := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_eval : ∀ (w : H) (n : ℕ), inner ℝ (e n) w = w n := fun w n ↦ by
    rw [lp.inner_eq_tsum, tsum_eq_single n]
    · simp [e, lp.single_apply]
    · intro k hk
      simp [e, lp.single_apply, hk]
  have he_norm : ∀ n : ℕ, ‖e n‖ = 1 := fun n ↦ by
    have hsq : ‖e n‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, he_eval]
      simp [e, lp.single_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hnotfin : ¬ FiniteDimensional ℝ H := by
    intro hfd
    let N : ℕ := Module.finrank ℝ H + 1
    have hli : LinearIndependent ℝ (fun i : Fin N ↦ e i) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have heval : inner ℝ (e i) (∑ j : Fin N, c j • e j) = 0 := by
        rw [hc, inner_zero_right]
      rw [inner_sum] at heval
      have hterm : ∀ j : Fin N, inner ℝ (e i) (c j • e j) = if j = i then c i else 0 := by
        intro j
        rw [inner_smul_right, he_eval]
        by_cases hj : j = i
        · subst hj; simp [e, lp.single_apply]
        · simp [e, lp.single_apply, Fin.val_injective.ne (Ne.symm hj), hj]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
      exact heval
    have hcard := hli.fintype_card_le_finrank
    simp [N] at hcard
  have hinnerSL : ∀ u v : H, innerSL ℝ u v = inner ℝ u v := fun _ _ ↦ rfl
  let P0 : H →L[ℝ] H := ContinuousLinearMap.smulRight (innerSL ℝ (e 0)) (e 0)
  let ιVH : H →L[ℝ] H := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H + (5 / 2 : ℝ) • P0
  let ℓ : Fin 1 → H →L[ℝ] ℝ := fun _ ↦ innerSL ℝ (e 0)
  let S : ℝ → H → H := fun t w ↦
    Real.exp t • (inner ℝ (e 0) w • e 0) + Real.exp (-t) • (w - inner ℝ (e 0) w • e 0)
  have hS0 : ∀ x : H, S 0 x = x := fun x ↦ by simp [S]
  have horth : ∀ w : H, inner ℝ (inner ℝ (e 0) w • e 0) (w - inner ℝ (e 0) w • e 0) = 0 :=
    fun w ↦ by
      rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, he_norm 0]
      ring
  have hsplit_norm_sq : ∀ (a b : ℝ) (w : H),
      ‖a • (inner ℝ (e 0) w • e 0) + b • (w - inner ℝ (e 0) w • e 0)‖ ^ 2 =
        a ^ 2 * ‖inner ℝ (e 0) w • e 0‖ ^ 2 +
          b ^ 2 * ‖w - inner ℝ (e 0) w • e 0‖ ^ 2 := by
    intro a b w
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth w]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hSadd : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x) := by
    intro t s _ _ x
    have hs0 : inner ℝ (e 0) (S s x) = Real.exp s * inner ℝ (e 0) x := by
      simp only [S, inner_add_right, inner_smul_right, inner_sub_right,
        real_inner_self_eq_norm_sq, he_norm 0]
      ring
    have hs_rem : S s x - inner ℝ (e 0) (S s x) • e 0 =
        Real.exp (-s) • (x - inner ℝ (e 0) x • e 0) := by
      rw [hs0]
      dsimp only [S]
      simp only [smul_smul]
      module
    rw [show S t (S s x) = Real.exp t • (inner ℝ (e 0) (S s x) • e 0) +
        Real.exp (-t) • (S s x - inner ℝ (e 0) (S s x) • e 0) from rfl, hs_rem, hs0]
    dsimp only [S]
    rw [Real.exp_add, neg_add, Real.exp_add]
    simp only [smul_smul]
    module
  have hdef_eq : completenessDefect ιVH ℓ = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine completenessDefect_le_of_forall ιVH ℓ fun w hker hw ↦ ?_
      have hw0 : inner ℝ (e 0) w = 0 := hker 0
      have hιw : ιVH w = (1 / 2 : ℝ) • w := by
        simp [ιVH, P0, hinnerSL, hw0]
      rw [hιw, norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith
    · have hker1 : ∀ i : Fin 1, ℓ i (e 1) = 0 := fun _ ↦ by
        simp [ℓ, hinnerSL, he_eval, e, lp.single_apply]
      have hι1 : ιVH (e 1) = (1 / 2 : ℝ) • e 1 := by
        have h01 : inner ℝ (e 0) (e 1) = 0 := by
          simp [he_eval, e, lp.single_apply]
        simp [ιVH, P0, hinnerSL, h01]
      have hnorm1 : ‖ιVH (e 1)‖ = 1 / 2 := by
        rw [hι1, norm_smul, he_norm 1, Real.norm_of_nonneg (by norm_num), mul_one]
      simpa [hnorm1] using
        norm_apply_le_completenessDefect_of_le_one ιVH ℓ hker1 (he_norm 1).le
  have hι_norm : 1 ≤ 3 / 2 * ‖ιVH‖ := by
    have hι0 : ιVH (e 0) = (3 : ℝ) • e 0 := by
      have h00 : inner ℝ (e 0) (e 0) = 1 := by
        rw [real_inner_self_eq_norm_sq, he_norm 0]; norm_num
      simp only [ιVH, add_apply, smul_apply, ContinuousLinearMap.id_apply, P0,
        ContinuousLinearMap.smulRight_apply, hinnerSL, h00, one_smul]
      module
    have h3le : (3 : ℝ) ≤ ‖ιVH‖ := by
      have hle := ιVH.le_opNorm (e 0)
      rw [hι0, norm_smul, he_norm 0, Real.norm_of_nonneg (by norm_num), mul_one, mul_one] at hle
      exact hle
    linarith
  have hS_sub : ∀ (τ : ℝ) (x y : H), S τ x - S τ y = S τ (x - y) := fun τ x y ↦ by
    dsimp only [S]
    simp only [inner_sub_right, sub_smul]
    module
  have hcont : ∀ x ∈ (Set.univ : Set H), ∀ y ∈ (Set.univ : Set H),
      ∀ ⦃τ : ℝ⦄, τ ∈ Set.Icc 0 (Real.log 2) → ‖S τ x - S τ y‖ ≤ 2 * ‖x - y‖ := by
    intro x _ y _ τ hτ
    rw [hS_sub τ x y]
    have h1 : Real.exp τ ≤ 2 := by
      calc Real.exp τ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hτ.2
      _ = 2 := Real.exp_log (by norm_num)
    have h2 : Real.exp (-τ) ≤ 2 := by
      have hle1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
      linarith
    have hsq : ‖S τ (x - y)‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      have hw_eq : (1 : ℝ) • (inner ℝ (e 0) (x - y) • e 0) +
          (1 : ℝ) • ((x - y) - inner ℝ (e 0) (x - y) • e 0) = x - y := by
        module
      have hw_sq := hsplit_norm_sq 1 1 (x - y)
      rw [hw_eq, one_pow, one_mul, one_mul] at hw_sq
      have hS_sq := hsplit_norm_sq (Real.exp τ) (Real.exp (-τ)) (x - y)
      have ha : Real.exp τ ^ 2 ≤ 4 := by nlinarith [Real.exp_pos τ]
      have hb : Real.exp (-τ) ^ 2 ≤ 4 := by nlinarith [Real.exp_pos (-τ)]
      nlinarith [sq_nonneg ‖inner ℝ (e 0) (x - y) • e 0‖,
        sq_nonneg ‖(x - y) - inner ℝ (e 0) (x - y) • e 0‖]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  have hstep : ∀ x ∈ (Set.univ : Set H), ∀ y ∈ (Set.univ : Set H),
      ‖S (Real.log 2) x - S (Real.log 2) y‖ ≤ 0 * ‖x - y‖ + (3 / 2) * ‖ιVH (x - y)‖ := by
    intro x _ y _
    rw [hS_sub (Real.log 2) x y, zero_mul, zero_add]
    let w := x - y
    have hιw : ιVH w = (3 : ℝ) • (inner ℝ (e 0) w • e 0) +
        (1 / 2 : ℝ) • (w - inner ℝ (e 0) w • e 0) := by
      simp only [ιVH, add_apply, smul_apply, ContinuousLinearMap.id_apply, P0,
        ContinuousLinearMap.smulRight_apply, hinnerSL]
      module
    have hSTw : S (Real.log 2) w = (2 : ℝ) • (inner ℝ (e 0) w • e 0) +
        (1 / 2 : ℝ) • (w - inner ℝ (e 0) w • e 0) := by
      dsimp only [S]
      rw [Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have hsq : ‖S (Real.log 2) w‖ ^ 2 ≤ ‖ιVH w‖ ^ 2 := by
      rw [hSTw, hιw, hsplit_norm_sq 2 (1 / 2) w, hsplit_norm_sq 3 (1 / 2) w]
      nlinarith [sq_nonneg ‖inner ℝ (e 0) w • e 0‖]
    have hle1 : ‖S (Real.log 2) w‖ ≤ ‖ιVH w‖ := by
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    linarith [norm_nonneg (ιVH w)]
  have hT_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdet : IsDeterminingFunctionalFamily S Set.univ ℓ :=
    isDeterminingFunctionalFamily_of_completenessDefect_lt hS0 hSadd
      (fun _ _ ↦ Set.subset_univ _) hT_pos (by norm_num) (by rw [hdef_eq]; norm_num)
      hcont hstep
  have hnot_det : ¬ IsDeterminingFunctionalFamily S Set.univ (fun _ : Fin 0 ↦ (0 : H →L[ℝ] ℝ)) := by
    intro h0
    have hlim := h0 (Set.mem_univ (e 0)) (Set.mem_univ (0 : H)) fun i ↦ Fin.elim0 i
    have hev : ∀ t : ℝ, 0 ≤ t → 1 ≤ ‖S t (e 0) - S t 0‖ := by
      intro t ht
      have hSt0 : S t 0 = 0 := by simp [S]
      have hSte0 : S t (e 0) = Real.exp t • e 0 := by
        dsimp only [S]
        rw [real_inner_self_eq_norm_sq, he_norm 0]
        norm_num
      rw [hSt0, sub_zero, hSte0, norm_smul, he_norm 0, Real.norm_of_nonneg (Real.exp_pos t).le,
        mul_one]
      exact Real.one_le_exp ht
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M, hM⟩ := hlim 1 zero_lt_one
    have ht := hev (max M 0) (le_max_right M 0)
    have hb := hM (max M 0) (le_max_left M 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hb
    linarith
  exact ⟨H, H, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ιVH, S, Set.univ, ℓ, Real.log 2, 0, 3 / 2, 2, hnotfin, hS0, hSadd,
    fun _ _ ↦ Set.subset_univ _, hT_pos, by norm_num, by norm_num, by simpa using hι_norm,
    by rw [hdef_eq]; norm_num, by rw [hdef_eq]; norm_num, by rw [hdef_eq]; norm_num,
    hcont, hstep, hdet, hnot_det⟩

end PlanarCompletenessWitnesses

end PaperLib.Dynamics.Semigroup
