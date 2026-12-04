module

public import PaperLib.Analysis.CStarCategory.AdditiveHilbertModule
public import PaperLib.Analysis.CStarCategory.Bimodule
public import PaperLib.Analysis.CStarCategory.DirectSum
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Approximate Projectivity and Compact-Identity Characterization

This module proves Brown's dense-ideal approximate unit lemma for non-unital $C^*$-algebras, the
additive-hull rank-one identity (`\label{compactadd}`), the Gram-matrix square-root sum-of-squares
decomposition for `r^* ∘ r` and existence of an increasing approximate unit of $\mathcal{K}(E)$
consisting of finite sums of single-rank squares $\sum_k \theta_{x_k}^{g_k, g_k}$
(`\label{compactapprox}`), Blecher's approximate free generation theorem (`\label{approxff}`,
`\label{thm:csc-blecher-approx-free}`), and the characterization that a right Hilbert module has
compact identity iff it is finitely generated projective (unconditional forward direction; converse
under `[A.HasIdentities]`, `\label{compactidfgp}`, `\label{prop:csc-compact-id-fgp}`), together
with `[Nontrivial]` non-vacuity and sharpness witnesses.

## Main declarations

* Brown's dense-ideal approximate unit:
  `CStarAlgebra.exists_increasingApproximateUnit_star_mul_self_of_dense`,
  `CStarAlgebra.exists_increasingApproximateUnit_mem_twoSidedIdeal`
* Additive-hull finite-rank extension (`\label{compactadd}`):
  `CStarCategory.extendAdditiveHullHilbFunctor_isFaithful`,
  `CStarCategory.rankOne_extendAdditiveHull`,
  `CStarCategory.rankOne_extendAdditiveHull_eq_sum`,
  `CStarCategory.rankOne_extendAdditiveHull_app_unitMap`
* Compact approximate units (`\label{compactapprox}`):
  `CStarCategory.star_comp_self_sum_rankOne`,
  `CStarCategory.AdjointableOp.finiteRankIdeal`,
  `CStarCategory.AdjointableOp.dense_finiteRankIdeal`,
  `CStarCategory.exists_approxUnit_sum_rankOne`
* Blecher approximate free generation (`\label{approxff}`, `\label{thm:csc-blecher-approx-free}`):
  `CStarCategory.AdjointableOp.blecherFreeOp`,
  `CStarCategory.AdjointableOp.blecherFreeOp_isCompact`,
  `CStarCategory.AdjointableOp.blecherFreeOp_comp_symm`,
  `CStarCategory.exists_net_blecher_tendstoStrong`
* Compact identity iff finitely generated projective (`\label{compactidfgp}`,
  `\label{prop:csc-compact-id-fgp}`):
  `CStarCategory.isFinGenProjective_of_isCompact_id`,
  `CStarCategory.isCompact_id_of_isFinGenProjective`,
  `CStarCategory.isCompact_id_iff_isFinGenProjective`
* Witnesses: `CStarCategory.blecherFreeOp_complex_witness`,
  `CStarCategory.not_isFinGenProjective_iDirectSum_nat_complex`,
  `CStarCategory.isFinGenProjective_not_isCompact_id_zeroAtInfty_nat`,
  `CStarCategory.brown_dense_ideal_approxUnit_witness`
-/

@[expose] public section

universe u v w

open Filter Topology

namespace CStarAlgebra

/-! ### Brown's dense-ideal approximate unit lemma -/

section BrownDenseIdeal

/-- Brown's dense-subset approximate unit lemma: any non-unital $C^*$-algebra `C` with a
norm-dense subset `S` admits an increasing approximate unit supported in `{star r * r | r ∈ S}`. -/
theorem exists_increasingApproximateUnit_star_mul_self_of_dense
    {C : Type w} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {S : Set C} (hS : Dense S) :
    ∃ (ι : Type w) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (u : ι → C),
      (atTop.map u).IsIncreasingApproximateUnit ∧
      (∀ i, 0 ≤ u i ∧ ‖u i‖ ≤ 1) ∧
      (∀ i, ∃ r ∈ S, u i = star r * r) := by
  classical
  have happrox_elem : ∀ (F : Finset C) {η : ℝ} (_ : 0 < η),
      ∃ v : C, 0 ≤ v ∧ ‖v‖ ≤ 1 ∧ (∃ r ∈ S, v = star r * r) ∧
        (∀ a ∈ F, ‖a * v - a‖ < η ∧ ‖v * a - a‖ < η) := by
    intro F η hη
    let M : ℝ := ∑ a ∈ F, ‖a‖ + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
    have hM_lt : ∀ a ∈ F, ‖a‖ < M := fun a ha ↦
      lt_of_le_of_lt (Finset.single_le_sum (fun x _ ↦ norm_nonneg x) ha) (lt_add_one _)
    let hl := CStarAlgebra.increasingApproximateUnit C
    have : (CStarAlgebra.approximateUnit C).NeBot := hl.toIsApproximateUnit.neBot
    have h_ev : ∀ᶠ u₀ : C in CStarAlgebra.approximateUnit C,
        0 ≤ u₀ ∧ ‖u₀‖ ≤ 1 ∧ ∀ a ∈ F, ‖a * u₀ - a‖ < η / 2 ∧ ‖u₀ * a - a‖ < η / 2 := by
      have h_mul : ∀ᶠ u₀ : C in CStarAlgebra.approximateUnit C,
          ∀ a ∈ F, ‖a * u₀ - a‖ < η / 2 ∧ ‖u₀ * a - a‖ < η / 2 := by
        refine (Filter.eventually_all_finset F).mpr fun a _ ↦ ?_
        have h1 := Metric.tendsto_nhds.mp (hl.toIsApproximateUnit.tendsto_mul_left a) (η / 2)
          (half_pos hη)
        have h2 := Metric.tendsto_nhds.mp (hl.toIsApproximateUnit.tendsto_mul_right a) (η / 2)
          (half_pos hη)
        simp_rw [dist_eq_norm] at h1 h2
        exact h1.and h2
      exact hl.eventually_nonneg.and (hl.eventually_norm.and h_mul)
    obtain ⟨u₀, hu₀_nn, hu₀_norm, hu₀_mul⟩ := h_ev.exists
    let b : C := CFC.sqrt u₀
    have hb_nn : 0 ≤ b := CFC.sqrt_nonneg u₀
    have hb_sa : star b = b := (IsSelfAdjoint.of_nonneg hb_nn).star_eq
    have hb_sq : star b * b = u₀ := by
      rw [hb_sa]
      exact CFC.sqrt_mul_sqrt_self u₀ hu₀_nn
    have hb_norm : ‖b‖ ≤ 1 := by
      have hsq : ‖b‖ ^ 2 ≤ 1 := by
        rw [sq, ← CStarRing.norm_star_mul_self, hb_sq]
        exact hu₀_norm
      nlinarith [norm_nonneg b]
    let δ : ℝ := min (1 / 2) (η / (8 * M))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_eta : δ ≤ η / (8 * M) := min_le_right _ _
    have h_one_sub_nn : 0 ≤ 1 - δ := by linarith [min_le_left (1 / 2) (η / (8 * M))]
    let ε : ℝ := min δ (η / (8 * M))
    have hε_pos : 0 < ε := lt_min hδ_pos (by positivity)
    have hb_clos : ((1 - δ : ℂ) • b) ∈ closure S := by
      rw [hS.closure_eq]
      exact Set.mem_univ _
    obtain ⟨r, hr_mem, hr_dist⟩ := Metric.mem_closure_iff.mp hb_clos ε hε_pos
    rw [dist_comm, dist_eq_norm] at hr_dist
    have hr_norm_sub : ‖r - (1 - δ : ℂ) • b‖ < ε := hr_dist
    have hr_norm : ‖r‖ ≤ 1 := by
      have h1 : ‖(1 - δ : ℂ) • b‖ ≤ 1 - δ := by
        rw [norm_smul, show (1 - δ : ℂ) = ((1 - δ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg h_one_sub_nn]
        exact mul_le_of_le_one_right h_one_sub_nn hb_norm
      have h2 : ‖r‖ ≤ ‖(1 - δ : ℂ) • b‖ + ‖r - (1 - δ : ℂ) • b‖ :=
        calc ‖r‖ = ‖(1 - δ : ℂ) • b + (r - (1 - δ : ℂ) • b)‖ := by rw [add_sub_cancel]
          _ ≤ ‖(1 - δ : ℂ) • b‖ + ‖r - (1 - δ : ℂ) • b‖ := norm_add_le _ _
      linarith [lt_of_lt_of_le hr_norm_sub (min_le_left _ _ : ε ≤ δ)]
    have hrb_dist : ‖r - b‖ < η / (4 * M) := by
      have hsub_eq : r - b = (r - (1 - δ : ℂ) • b) - (δ : ℂ) • b := by
        rw [show (1 - δ : ℂ) • b = b - (δ : ℂ) • b by rw [sub_smul, one_smul]]; abel
      have h_smul_norm : ‖(δ : ℂ) • b‖ ≤ δ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        exact mul_le_of_le_one_right hδ_pos.le hb_norm
      calc ‖r - b‖ ≤ ‖r - (1 - δ : ℂ) • b‖ + ‖(δ : ℂ) • b‖ := by
            rw [hsub_eq]; exact norm_sub_le _ _
        _ < ε + δ := add_lt_add_of_lt_of_le hr_norm_sub h_smul_norm
        _ ≤ η / (8 * M) + η / (8 * M) := add_le_add (min_le_right _ _) hδ_le_eta
        _ = η / (4 * M) := by field_simp; ring
    let v : C := star r * r
    have hv_nn : 0 ≤ v := star_mul_self_nonneg r
    have hv_norm : ‖v‖ ≤ 1 := by
      change ‖star r * r‖ ≤ 1
      rw [CStarRing.norm_star_mul_self]
      calc ‖r‖ * ‖r‖ ≤ 1 * 1 := mul_le_mul hr_norm hr_norm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hvu₀ : ‖v - u₀‖ < η / (2 * M) := by
      have h_id : v - u₀ = star r * (r - b) + (star r - star b) * b := by
        rw [show v = star r * r from rfl, show u₀ = star b * b from hb_sq.symm, mul_sub, sub_mul]
        abel
      have h1 : ‖star r * (r - b)‖ ≤ ‖r - b‖ := by
        refine (norm_mul_le (star r) (r - b)).trans ?_
        rw [norm_star]
        exact mul_le_of_le_one_left (norm_nonneg _) hr_norm
      have h2 : ‖(star r - star b) * b‖ ≤ ‖r - b‖ := by
        refine (norm_mul_le (star r - star b) b).trans ?_
        rw [← star_sub, norm_star]
        exact mul_le_of_le_one_right (norm_nonneg _) hb_norm
      calc ‖v - u₀‖ ≤ ‖star r * (r - b)‖ + ‖(star r - star b) * b‖ := by
            rw [h_id]; exact norm_add_le _ _
        _ ≤ ‖r - b‖ + ‖r - b‖ := add_le_add h1 h2
        _ < η / (4 * M) + η / (4 * M) := add_lt_add hrb_dist hrb_dist
        _ = η / (2 * M) := by field_simp; ring
    refine ⟨v, hv_nn, hv_norm, ⟨r, hr_mem, rfl⟩, fun a ha ↦ ?_⟩
    have ha_lt : ‖a‖ < M := hM_lt a ha
    have h_mul1 : ‖a * (v - u₀)‖ < η / 2 := by
      refine (norm_mul_le a (v - u₀)).trans_lt ?_
      calc ‖a‖ * ‖v - u₀‖ ≤ M * ‖v - u₀‖ := mul_le_mul_of_nonneg_right ha_lt.le (norm_nonneg _)
        _ < M * (η / (2 * M)) := mul_lt_mul_of_pos_left hvu₀ hM
        _ = η / 2 := by field_simp
    have h_mul2 : ‖(v - u₀) * a‖ < η / 2 := by
      refine (norm_mul_le (v - u₀) a).trans_lt ?_
      calc ‖v - u₀‖ * ‖a‖ ≤ ‖v - u₀‖ * M := mul_le_mul_of_nonneg_left ha_lt.le (norm_nonneg _)
        _ < (η / (2 * M)) * M := mul_lt_mul_of_pos_right hvu₀ hM
        _ = η / 2 := by field_simp
    refine ⟨?_, ?_⟩
    · have heq : a * v - a = a * (v - u₀) + (a * u₀ - a) := by rw [mul_sub]; abel
      rw [heq]
      exact (norm_add_le _ _).trans_lt (by linarith [(hu₀_mul a ha).1])
    · have heq : v * a - a = (v - u₀) * a + (u₀ * a - a) := by rw [sub_mul]; abel
      rw [heq]
      exact (norm_add_le _ _).trans_lt (by linarith [(hu₀_mul a ha).2])
  choose u hu_nn hu_norm hu_star hu_mul using
    fun p : Finset C × ℕ ↦ happrox_elem p.1 (η := 1 / ((p.2 : ℝ) + 1)) (by positivity)
  refine ⟨Finset C × ℕ, inferInstance, inferInstance, ⟨(∅, 0)⟩, u, ?_,
    fun i ↦ ⟨hu_nn i, hu_norm i⟩, hu_star⟩
  refine
    { neBot := atTop_neBot.map u
      tendsto_mul_left := fun a ↦ ?_
      tendsto_mul_right := fun a ↦ ?_
      eventually_nonneg := eventually_map.mpr (Eventually.of_forall hu_nn)
      eventually_norm := eventually_map.mpr (Eventually.of_forall hu_norm) }
  · rw [tendsto_map'_iff, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨({a}, n₀), fun p hp ↦ ?_⟩
    rw [Function.comp_apply, dist_eq_norm]
    have ha_mem : a ∈ p.1 := hp.1 (Finset.mem_singleton_self a)
    have hn_le : (1 : ℝ) / ((p.2 : ℝ) + 1) < ε :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hp.2 1)).trans_lt hn₀
    exact (hu_mul p a ha_mem).1.trans hn_le
  · rw [tendsto_map'_iff, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨({a}, n₀), fun p hp ↦ ?_⟩
    rw [Function.comp_apply, dist_eq_norm]
    have ha_mem : a ∈ p.1 := hp.1 (Finset.mem_singleton_self a)
    have hn_le : (1 : ℝ) / ((p.2 : ℝ) + 1) < ε :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hp.2 1)).trans_lt hn₀
    exact (hu_mul p a ha_mem).2.trans hn_le

/-- Brown's dense-ideal approximate unit lemma: any non-unital $C^*$-algebra `C` with a
norm-dense two-sided ideal `J : TwoSidedIdeal C` admits an increasing approximate unit supported
in `{star r * r | r ∈ J}` (hence inside `J`). -/
theorem exists_increasingApproximateUnit_mem_twoSidedIdeal
    {C : Type w} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (J : TwoSidedIdeal C) (hJ : Dense (J : Set C)) :
    ∃ (ι : Type w) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (u : ι → C),
      (atTop.map u).IsIncreasingApproximateUnit ∧
      (∀ i, 0 ≤ u i ∧ ‖u i‖ ≤ 1) ∧
      (∀ i, ∃ r ∈ J, u i = star r * r) :=
  exists_increasingApproximateUnit_star_mul_self_of_dense hJ

end BrownDenseIdeal

end CStarAlgebra

namespace CStarCategory

open LargeRightHilbertModule (AdditiveHullSpace DirectSumSpace)

private lemma adjointableOp_sum_app {A : CStarCategory.{u, v}} {E F : RightHilbertModule A}
    {ι : Type*} (s : Finset ι) (T : ι → AdjointableOp E F) (x : A.Obj) (e : E.carrier x) :
    (∑ i ∈ s, T i).app x e = ∑ i ∈ s, (T i).app x e := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, AdjointableOp.zero_app, zero_apply]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, AdjointableOp.add_app, add_apply, ih]

private lemma adjointableOp_sum_adj {A : CStarCategory.{u, v}} {E F : RightHilbertModule A}
    {ι : Type*} (s : Finset ι) (T : ι → AdjointableOp E F) (x : A.Obj) (f : F.carrier x) :
    (∑ i ∈ s, T i).adj x f = ∑ i ∈ s, (T i).adj x f := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, AdjointableOp.zero_adj, zero_apply]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, AdjointableOp.add_adj, add_apply, ih]

/-! ### Additive-hull extension of finite-rank operators (`\label{compactadd}`) -/

section CompactAdd

variable {A : CStarCategory.{u, v}}

/-- The additive-hull extension functor `extendAdditiveHullHilbFunctor A` is faithful. -/
theorem extendAdditiveHullHilbFunctor_isFaithful (A : CStarCategory.{u, v}) :
    (extendAdditiveHullHilbFunctor A).IsFaithful := fun {E F} S T hST ↦ by
  refine AdjointableOp.ext fun z d ↦ ?_
  let zL : List A.Obj := [z]
  let u : AdditiveHullSpace E.toLargeRightHilbertModule zL := unitMap E z d
  have happ := congrArg (fun M : AdjointableOp E.extendAdditiveHull F.extendAdditiveHull ↦
    (M.app zL u : AdditiveHullSpace F.toLargeRightHilbertModule zL).toFun ⟨0, by simp [zL]⟩) hST
  have hS := extendAdditiveHullHilbFunctor_map_app_toFun A S zL u ⟨0, by simp [zL]⟩
  have hT := extendAdditiveHullHilbFunctor_map_app_toFun A T zL u ⟨0, by simp [zL]⟩
  exact hS.symm.trans (happ.trans hT)

/-- Additive-hull extension sends a finite sum $\sum_i \theta_{x_i}^{f_i, e_i}$ of single-rank
operators on `A` to the single-rank operator $\theta_{\mathbf{x}}^{(f_i), (e_i)}$ on
`A.additiveHull` (`\label{compactadd}`, `\label{prop:csc-module-additive-extension}`). -/
theorem rankOne_extendAdditiveHull {E F : RightHilbertModule A} (xs : List A.Obj)
    (f : ∀ i : Fin xs.length, F.carrier (xs.get i))
    (e : ∀ i : Fin xs.length, E.carrier (xs.get i)) :
    (extendAdditiveHullHilbFunctor A).map
        (∑ i : Fin xs.length, AdjointableOp.rankOne (f i) (e i)) =
      AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := F.extendAdditiveHull)
        (x := (xs : A.additiveHull.Obj))
        (⟨f⟩ : AdditiveHullSpace F.toLargeRightHilbertModule xs)
        (⟨e⟩ : AdditiveHullSpace E.toLargeRightHilbertModule xs) := by
  let xsA : A.additiveHull.Obj := xs
  let fVec : F.extendAdditiveHull.carrier xsA := (⟨f⟩ : AdditiveHullSpace _ xs)
  let eVec : E.extendAdditiveHull.carrier xsA := (⟨e⟩ : AdditiveHullSpace _ xs)
  refine AdjointableOp.ext fun ys u ↦ AdditiveHullSpace.ext fun k ↦ ?_
  let ysL : List A.Obj := ys
  let u' : AdditiveHullSpace E.toLargeRightHilbertModule ysL := u
  have hL := extendAdditiveHullHilbFunctor_map_app_toFun A
    (∑ i : Fin xs.length, AdjointableOp.rankOne (f i) (e i)) ysL u' k
  have hR : ((AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := F.extendAdditiveHull)
      fVec eVec).app ys u : AdditiveHullSpace F.toLargeRightHilbertModule ysL).toFun k =
      ∑ i : Fin xs.length, F.act (f i) (E.inner (e i) (u'.toFun k)) := by
    rw [AdjointableOp.rankOne_app (A := A.additiveHull) (x := xsA) fVec eVec ys u]
    exact (F.extendAdditiveHull_act_toFun (xs := ysL) (ys := xs) fVec
      (E.extendAdditiveHull.inner (x := ysL) (y := xsA) eVec u) k).trans
      (Finset.sum_congr rfl fun i _ ↦ by
        rw [E.extendAdditiveHull_inner_entry (xs := ysL) (ys := xs) eVec u' i k])
  refine hL.trans ?_
  rw [adjointableOp_sum_app]
  refine (Finset.sum_congr rfl fun i _ ↦ AdjointableOp.rankOne_app (f i) (e i) _ _).trans ?_
  exact hR.symm

/-- Vector-form of `rankOne_extendAdditiveHull` (`\label{compactadd}`): for
`e : AdditiveHullSpace E.toLargeRightHilbertModule xs` and
`f : AdditiveHullSpace F.toLargeRightHilbertModule xs`, the extended finite-sum operator equals
the single-rank operator `rankOne f e`. -/
theorem rankOne_extendAdditiveHull_eq_sum {E F : RightHilbertModule A} (xs : List A.Obj)
    (f : AdditiveHullSpace F.toLargeRightHilbertModule xs)
    (e : AdditiveHullSpace E.toLargeRightHilbertModule xs) :
    (extendAdditiveHullHilbFunctor A).map
        (∑ i : Fin xs.length, AdjointableOp.rankOne (f.toFun i) (e.toFun i)) =
      AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := F.extendAdditiveHull)
        (x := (xs : A.additiveHull.Obj)) f e :=
  rankOne_extendAdditiveHull xs f.toFun e.toFun

/-- Evaluation of the extended single-rank operator $\theta_{\mathbf{x}}^{(f_i), (e_i)}$ on a
singleton vector `unitMap E z d` recovers $\sum_i f_i \cdot \langle e_i, d \rangle_E$
(`\label{compactadd}`). -/
theorem rankOne_extendAdditiveHull_app_unitMap {E F : RightHilbertModule A} (xs : List A.Obj)
    (f : ∀ i : Fin xs.length, F.carrier (xs.get i))
    (e : ∀ i : Fin xs.length, E.carrier (xs.get i)) (z : A.Obj) (d : E.carrier z) :
    (AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := F.extendAdditiveHull)
        (x := (xs : A.additiveHull.Obj))
        (⟨f⟩ : AdditiveHullSpace F.toLargeRightHilbertModule xs)
        (⟨e⟩ : AdditiveHullSpace E.toLargeRightHilbertModule xs)).app
      (A.toAdditiveHull.obj z) (unitMap E z d) =
      unitMap F z (∑ i : Fin xs.length, F.act (f i) (E.inner (e i) d)) := by
  rw [← rankOne_extendAdditiveHull xs f e]
  refine AdditiveHullSpace.ext fun k ↦ ?_
  have hk : k = ⟨0, by simp⟩ := Fin.eq_zero k
  subst hk
  have h1 := extendAdditiveHullHilbFunctor_map_app_toFun A
    (∑ i : Fin xs.length, AdjointableOp.rankOne (f i) (e i)) [z] (unitMap E z d) 0
  refine h1.trans ?_
  rw [adjointableOp_sum_app]
  simp_rw [AdjointableOp.rankOne_app]
  rfl

end CompactAdd

/-! ### Gram-matrix square-root decomposition and approximate unit (`\label{compactapprox}`) -/

section CompactApprox

variable {A : CStarCategory.{u, v}}

private lemma rankOne_cast {E : RightHilbertModule A} {x y : A.Obj} (h : x = y)
    (f e : E.carrier x) :
    AdjointableOp.rankOne (h ▸ f) (h ▸ e) = AdjointableOp.rankOne f e := by
  subst h; rfl

private lemma star_comp_self_sum_rankOne_list {E : RightHilbertModule A} (xs : List A.Obj)
    (f e : ∀ i : Fin xs.length, E.carrier (xs.get i)) :
    ∃ g : ∀ k : Fin xs.length, E.carrier (xs.get k),
      (∑ i : Fin xs.length, AdjointableOp.rankOne (f i) (e i)).symm.comp
        (∑ i : Fin xs.length, AdjointableOp.rankOne (f i) (e i)) =
        ∑ k : Fin xs.length, AdjointableOp.rankOne (g k) (g k) := by
  let r : AdjointableOp E E := ∑ i : Fin xs.length, AdjointableOp.rankOne (f i) (e i)
  let xsA : A.additiveHull.Obj := xs
  let fVec : E.extendAdditiveHull.carrier xsA := (⟨f⟩ : AdditiveHullSpace _ xs)
  let eVec : E.extendAdditiveHull.carrier xsA := (⟨e⟩ : AdditiveHullSpace _ xs)
  let μ₀ : A.endMatrixAlgebra xs := E.gramMatrix xs f
  let N₀ : A.endMatrixAlgebra xs := CFC.sqrt μ₀
  let μ : A.additiveHull.Hom xsA xsA := μ₀
  let N : A.additiveHull.Hom xsA xsA := N₀
  have hμ_nn : 0 ≤ μ₀ := E.gramMatrix_nonneg xs f
  have hN_nn : 0 ≤ N₀ := CFC.sqrt_nonneg μ₀
  have hN_sa : A.additiveHull.starHom N = N := (IsSelfAdjoint.of_nonneg hN_nn).star_eq
  have hN_sq : A.additiveHull.comp N N = μ := CFC.sqrt_mul_sqrt_self μ₀ hμ_nn
  let gVec : E.extendAdditiveHull.carrier xsA :=
    E.extendAdditiveHull.act (x := xsA) (y := xsA) eVec N
  let gVec' : AdditiveHullSpace E.toLargeRightHilbertModule xs := gVec
  refine ⟨gVec'.toFun, extendAdditiveHullHilbFunctor_isFaithful A ?_⟩
  have hgVec : (⟨gVec'.toFun⟩ : AdditiveHullSpace E.toLargeRightHilbertModule xs) = gVec := rfl
  change (extendAdditiveHullHilbFunctor A).map
      (A.hilbCategory.comp (A.hilbCategory.starHom r) r) = _
  rw [(extendAdditiveHullHilbFunctor A).map_comp, (extendAdditiveHullHilbFunctor A).map_starHom]
  change ((extendAdditiveHullHilbFunctor A).map r).symm.comp
      ((extendAdditiveHullHilbFunctor A).map r) = _
  have hr_map : (extendAdditiveHullHilbFunctor A).map r =
      AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := E.extendAdditiveHull)
        (x := xsA) fVec eVec :=
    rankOne_extendAdditiveHull xs f e
  have hg_map : (extendAdditiveHullHilbFunctor A).map
      (∑ k : Fin xs.length, AdjointableOp.rankOne (gVec'.toFun k) (gVec'.toFun k)) =
      AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := E.extendAdditiveHull)
        (x := xsA) gVec gVec :=
    (rankOne_extendAdditiveHull xs gVec'.toFun gVec'.toFun).trans (by rw [hgVec])
  rw [hr_map, hg_map]
  have h_inner : E.extendAdditiveHull.inner (x := xsA) (y := xsA) fVec fVec = μ := rfl
  calc
    (AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := E.extendAdditiveHull)
        (x := xsA) fVec eVec).symm.comp
        (AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := E.extendAdditiveHull)
          (x := xsA) fVec eVec)
        = (AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := E.extendAdditiveHull)
            (x := xsA) eVec fVec).comp
            (AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := E.extendAdditiveHull)
              (x := xsA) fVec eVec) := by
          rw [AdjointableOp.symm_rankOne]
    _ = AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := E.extendAdditiveHull)
          (x := xsA)
          ((AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := E.extendAdditiveHull)
            (x := xsA) eVec fVec).app xsA fVec) eVec := by
          rw [AdjointableOp.comp_rankOne]
    _ = AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := E.extendAdditiveHull)
          (x := xsA) (E.extendAdditiveHull.act (x := xsA) (y := xsA) eVec μ) eVec := by
          rw [AdjointableOp.rankOne_app, h_inner]
    _ = AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := E.extendAdditiveHull)
          (x := xsA) (E.extendAdditiveHull.act gVec N) eVec := by
          rw [← hN_sq, E.extendAdditiveHull.act_comp eVec N N]
    _ = AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := E.extendAdditiveHull)
          (x := xsA) gVec (E.extendAdditiveHull.act eVec (A.additiveHull.starHom N)) := by
          exact (AdjointableOp.rankOne_act_star (A := A.additiveHull)
            (E := E.extendAdditiveHull) (F := E.extendAdditiveHull) gVec eVec N).symm
    _ = AdjointableOp.rankOne (E := E.extendAdditiveHull) (F := E.extendAdditiveHull)
          (x := xsA) gVec gVec := by
          rw [hN_sa]

/-- For any finite-rank endomorphism `r = ∑ i, rankOne (f i) (e i)` on `E`, `r^* ∘ r` decomposes
as a finite sum of single-rank self-squares `∑ k, rankOne (g k) (g k)` (`\label{compactapprox}`). -/
theorem star_comp_self_sum_rankOne {E : RightHilbertModule A} {n : ℕ} (xs : Fin n → A.Obj)
    (f e : ∀ i : Fin n, E.carrier (xs i)) :
    ∃ g : ∀ k : Fin n, E.carrier (xs k),
      (∑ i : Fin n, AdjointableOp.rankOne (f i) (e i)).symm.comp
        (∑ i : Fin n, AdjointableOp.rankOne (f i) (e i)) =
        ∑ k : Fin n, AdjointableOp.rankOne (g k) (g k) := by
  let L : List A.Obj := List.ofFn xs
  have hlen : L.length = n := List.length_ofFn
  let eqv : Fin L.length ≃ Fin n := finCongr hlen
  have hget : ∀ i : Fin L.length, xs (eqv i) = L.get i := fun i ↦ by
    simp only [L, eqv, finCongr_apply, List.get_eq_getElem, List.getElem_ofFn]
    exact congrArg xs (Fin.ext rfl)
  let f' : ∀ i : Fin L.length, E.carrier (L.get i) := fun i ↦ hget i ▸ f (eqv i)
  let e' : ∀ i : Fin L.length, E.carrier (L.get i) := fun i ↦ hget i ▸ e (eqv i)
  have hsum_eq : ∑ i : Fin L.length, AdjointableOp.rankOne (f' i) (e' i) =
      ∑ i : Fin n, AdjointableOp.rankOne (f i) (e i) :=
    Fintype.sum_equiv eqv _ _ fun i ↦ rankOne_cast (hget i) (f (eqv i)) (e (eqv i))
  obtain ⟨g', hg'⟩ := star_comp_self_sum_rankOne_list L f' e'
  rw [hsum_eq] at hg'
  let g : ∀ k : Fin n, E.carrier (xs k) := fun k ↦ (hget (eqv.symm k)).symm ▸ g' (eqv.symm k)
  refine ⟨g, hg'.trans (Fintype.sum_equiv eqv _ _ fun i ↦ ?_)⟩
  have h1 : g (eqv i) = (hget i).symm ▸ g' i :=
    (fun (j : Fin L.length) (hj : j = i) ↦ by subst hj; rfl)
      (eqv.symm (eqv i)) (eqv.symm_apply_apply i)
  rw [h1]
  exact (rankOne_cast (hget i).symm (g' i) (g' i)).symm

/-- The two-sided ideal of finite-rank compact endomorphisms inside $\mathcal{K}(E)$. -/
noncomputable def AdjointableOp.finiteRankIdeal (E : RightHilbertModule A) :
    TwoSidedIdeal (A.kHilbCategory.Hom E E) :=
  TwoSidedIdeal.mk'
    { T : A.kHilbCategory.Hom E E | T.1 ∈ AdjointableOp.finiteRankSubmodule E E }
    (AdjointableOp.finiteRankSubmodule E E).zero_mem
    (fun hx hy ↦ (AdjointableOp.finiteRankSubmodule E E).add_mem hx hy)
    (fun hx ↦ (AdjointableOp.finiteRankSubmodule E E).neg_mem hx)
    (fun {x y} hy ↦ by
      obtain ⟨n, xs, f, e, hy_eq⟩ := AdjointableOp.mem_finiteRankSubmodule_iff_exists_sum.mp hy
      have h_eq : (x * y).1 =
          ∑ i : Fin n, AdjointableOp.rankOne (x.1.app (xs i) (f i)) (e i) := by
        change x.1.comp y.1 = _
        rw [hy_eq]
        ext z d
        rw [AdjointableOp.comp_app, adjointableOp_sum_app, adjointableOp_sum_app, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [AdjointableOp.rankOne_app, AdjointableOp.rankOne_app, x.1.map_act]
      exact AdjointableOp.mem_finiteRankSubmodule_iff_exists_sum.mpr
        ⟨n, xs, fun i ↦ x.1.app (xs i) (f i), e, h_eq⟩)
    (fun {x y} hx ↦ by
      obtain ⟨n, xs, f, e, hx_eq⟩ := AdjointableOp.mem_finiteRankSubmodule_iff_exists_sum.mp hx
      have h_eq : (x * y).1 =
          ∑ i : Fin n, AdjointableOp.rankOne (f i) (y.1.adj (xs i) (e i)) := by
        change x.1.comp y.1 = _
        rw [hx_eq]
        ext z d
        rw [AdjointableOp.comp_app, adjointableOp_sum_app, adjointableOp_sum_app]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [AdjointableOp.rankOne_app, AdjointableOp.rankOne_app,
          ← AdjointableOp.symm_adj y.1, ← y.1.symm.isAdjoint, AdjointableOp.symm_app]
      exact AdjointableOp.mem_finiteRankSubmodule_iff_exists_sum.mpr
        ⟨n, xs, f, fun i ↦ y.1.adj (xs i) (e i), h_eq⟩)

@[simp] lemma AdjointableOp.mem_finiteRankIdeal_iff (E : RightHilbertModule A)
    (T : A.kHilbCategory.Hom E E) :
    T ∈ AdjointableOp.finiteRankIdeal E ↔ T.1 ∈ AdjointableOp.finiteRankSubmodule E E :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ T

/-- The finite-rank ideal `AdjointableOp.finiteRankIdeal E` is norm-dense in $\mathcal{K}(E)$. -/
theorem AdjointableOp.dense_finiteRankIdeal (E : RightHilbertModule A) :
    Dense (AdjointableOp.finiteRankIdeal E : Set (A.kHilbCategory.Hom E E)) := by
  rw [Metric.dense_iff]
  intro T δ hδ
  have hT : T.1 ∈ closure (AdjointableOp.finiteRankSubmodule E E : Set (AdjointableOp E E)) := T.2
  obtain ⟨r₀, hr₀_mem, hr₀_dist⟩ := Metric.mem_closure_iff.mp hT δ hδ
  rw [dist_comm] at hr₀_dist
  exact ⟨⟨r₀, AdjointableOp.finiteRankSubmodule_le_compactSubmodule E E hr₀_mem⟩,
    hr₀_dist, (AdjointableOp.mem_finiteRankIdeal_iff E _).mpr hr₀_mem⟩

/-- Every compact endomorphism $C^*$-algebra $\mathcal{K}(E)$ admits an increasing approximate unit
consisting of finite sums of single-rank self-squares $\sum_{k=1}^n \theta_{x_k}^{g_k, g_k}$
(`\label{compactapprox}`, `\label{thm:csc-blecher-approx-free}`(i)). -/
theorem exists_approxUnit_sum_rankOne (E : RightHilbertModule A) :
    ∃ (ι : Type v) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (u : ι → A.kHilbCategory.Hom E E),
      (atTop.map u).IsIncreasingApproximateUnit ∧
      (∀ i, 0 ≤ u i ∧ ‖u i‖ ≤ 1) ∧
      (∀ i, ∃ (n : ℕ) (xs : Fin n → A.Obj) (g : ∀ k : Fin n, E.carrier (xs k)),
        (u i).1 = ∑ k : Fin n, AdjointableOp.rankOne (g k) (g k)) := by
  obtain ⟨ι, hpre, hdir, hne, u, hl, hu_bd, hu_ideal⟩ :=
    CStarAlgebra.exists_increasingApproximateUnit_mem_twoSidedIdeal
      (AdjointableOp.finiteRankIdeal E) (AdjointableOp.dense_finiteRankIdeal E)
  refine ⟨ι, hpre, hdir, hne, u, hl, hu_bd, fun i ↦ ?_⟩
  obtain ⟨r, hr_mem, hu_eq⟩ := hu_ideal i
  rw [AdjointableOp.mem_finiteRankIdeal_iff] at hr_mem
  obtain ⟨m, xs, f, e, hr_sum⟩ :=
    AdjointableOp.mem_finiteRankSubmodule_iff_exists_sum.mp hr_mem
  obtain ⟨g, hg⟩ := star_comp_self_sum_rankOne xs f e
  refine ⟨m, xs, g, ?_⟩
  have h_val : (u i).1 = r.1.symm.comp r.1 := congrArg Subtype.val hu_eq
  rw [h_val, hr_sum]
  exact hg

end CompactApprox

/-! ### Blecher's approximate free generation (`\label{approxff}`) -/

namespace AdjointableOp

section BlecherFreeOp

variable {A : CStarCategory.{u, v}}

/-- The Blecher compact operator $\phi : \bigoplus_{i=1}^n h_{x_i} \to E$ attached to a finite
tuple $g_i \in E(x_i)$, sending $(a_i) \mapsto \sum_i g_i \cdot a_i$ (`\label{approxff}`,
`\label{thm:csc-blecher-approx-free}`). -/
noncomputable def blecherFreeOp {E : RightHilbertModule A} {n : ℕ} {xs : Fin n → A.Obj}
    (g : ∀ i : Fin n, E.carrier (xs i)) :
    AdjointableOp (RightHilbertModule.directSum fun i ↦ A.repModule (xs i)) E :=
  ∑ i : Fin n,
    (yonedaOp (g i)).comp (RightHilbertModule.directSumIn (fun j ↦ A.repModule (xs j)) i).symm

lemma blecherFreeOp_def {E : RightHilbertModule A} {n : ℕ} {xs : Fin n → A.Obj}
    (g : ∀ i : Fin n, E.carrier (xs i)) : blecherFreeOp g = ∑ i : Fin n,
      (yonedaOp (g i)).comp (RightHilbertModule.directSumIn (fun j ↦ A.repModule (xs j)) i).symm :=
  rfl

@[simp, grind =] lemma blecherFreeOp_app {E : RightHilbertModule A} {n : ℕ} {xs : Fin n → A.Obj}
    (g : ∀ i : Fin n, E.carrier (xs i)) (y : A.Obj)
    (a : (RightHilbertModule.directSum fun i ↦ A.repModule (xs i)).carrier y) :
    (blecherFreeOp g).app y a = ∑ i : Fin n, E.act (g i) ((a : DirectSumSpace
      (fun j ↦ (A.repModule (xs j)).toLargeRightHilbertModule) y).toFun i) := by
  rw [blecherFreeOp_def, adjointableOp_sum_app]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [comp_app, symm_app, RightHilbertModule.directSumIn_adj, yonedaOp_app]

@[simp, grind =] lemma blecherFreeOp_adj_toFun {E : RightHilbertModule A} {n : ℕ}
    {xs : Fin n → A.Obj} (g : ∀ i : Fin n, E.carrier (xs i)) (y : A.Obj) (e' : E.carrier y)
    (i : Fin n) :
    ((blecherFreeOp g).adj y e' : DirectSumSpace
      (fun j ↦ (A.repModule (xs j)).toLargeRightHilbertModule) y).toFun i =
      E.inner (g i) e' := by
  let F : Fin n → LargeRightHilbertModule.{u, v} A :=
    fun j ↦ (A.repModule (xs j)).toLargeRightHilbertModule
  let T : Fin n → AdjointableOp (RightHilbertModule.directSum fun j ↦ A.repModule (xs j)) E :=
    fun j ↦ (yonedaOp (g j)).comp
      (RightHilbertModule.directSumIn (fun k ↦ A.repModule (xs k)) j).symm
  let adjVec : Fin n → DirectSumSpace F y := fun j ↦ (T j).adj y e'
  rw [blecherFreeOp_def, adjointableOp_sum_adj]
  change (∑ j : Fin n, adjVec j).toFun i = E.inner (g i) e'
  rw [DirectSumSpace.toFun_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  · change ((T i).adj y e' : DirectSumSpace F y).toFun i = E.inner (g i) e'
    dsimp only [T]
    rw [comp_adj, symm_adj, RightHilbertModule.directSumIn_app, yonedaOp_adj]
    exact DirectSumSpace.single_apply_same F y i (E.inner (g i) e')
  · change ((T j).adj y e' : DirectSumSpace F y).toFun i = 0
    dsimp only [T]
    rw [comp_adj, symm_adj, RightHilbertModule.directSumIn_app, yonedaOp_adj]
    exact DirectSumSpace.single_apply_ne F y hji.symm (E.inner (g j) e')

/-- Every Blecher operator `blecherFreeOp g` is compact (`\label{approxff}`). -/
theorem blecherFreeOp_isCompact {E : RightHilbertModule A} {n : ℕ} {xs : Fin n → A.Obj}
    (g : ∀ i : Fin n, E.carrier (xs i)) : (blecherFreeOp g).IsCompact :=
  (compactSubmodule _ _).sum_mem fun i _ ↦ (yonedaOp_isCompact (g i)).comp_right _

/-- Factoring identity $\phi \circ \phi^* = \sum_i \theta_{x_i}^{g_i, g_i}$ for `blecherFreeOp`
(`\label{approxff}`, `\label{thm:csc-blecher-approx-free}`(ii)). -/
theorem blecherFreeOp_comp_symm {E : RightHilbertModule A} {n : ℕ} {xs : Fin n → A.Obj}
    (g : ∀ i : Fin n, E.carrier (xs i)) :
    (blecherFreeOp g).comp (blecherFreeOp g).symm =
      ∑ i : Fin n, rankOne (g i) (g i) := by
  refine ext fun y e' ↦ ?_
  rw [comp_app, symm_app, blecherFreeOp_app, adjointableOp_sum_app]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blecherFreeOp_adj_toFun, rankOne_app]

end BlecherFreeOp

end AdjointableOp

/-- Blecher's approximate free generation (`\label{approxff}`,
`\label{thm:csc-blecher-approx-free}`(ii)): every right Hilbert `A`-module `E` admits a directed
net of compact operators $\phi_\lambda : \bigoplus_k h_{x_k^{(\lambda)}} \to E$ such that
`0 ≤ (φ i).comp (φ i).symm`, `‖(φ i).comp (φ i).symm‖ ≤ 1`, and
$\phi_\lambda \circ \phi_\lambda^* \to \mathrm{id}_E$ in the strong-$*$ topology. -/
theorem exists_net_blecher_tendstoStrong {A : CStarCategory.{u, v}} (E : RightHilbertModule A) :
    ∃ (ι : Type v) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (S : ι → Σ n : ℕ, Fin n → A.Obj)
      (φ : ∀ i : ι, AdjointableOp
        (RightHilbertModule.directSum fun k : Fin (S i).1 ↦ A.repModule ((S i).2 k)) E),
      (∀ i, (φ i).IsCompact) ∧
      (∀ i, 0 ≤ (φ i).comp (φ i).symm ∧ ‖(φ i).comp (φ i).symm‖ ≤ 1) ∧
      AdjointableOp.TendstoStrong (fun i ↦ (φ i).comp (φ i).symm) atTop (AdjointableOp.id E) := by
  obtain ⟨ι, hpre, hdir, hne, u, hl, hu_bd, hu_sum⟩ := exists_approxUnit_sum_rankOne E
  choose n xs g hg using hu_sum
  let S : ι → Σ m : ℕ, Fin m → A.Obj := fun i ↦ ⟨n i, xs i⟩
  let φ : ∀ i : ι, AdjointableOp
      (RightHilbertModule.directSum fun k : Fin (S i).1 ↦ A.repModule ((S i).2 k)) E :=
    fun i ↦ AdjointableOp.blecherFreeOp (g i)
  have hcomp_eq : ∀ i : ι, (φ i).comp (φ i).symm = (u i).1 := fun i ↦
    (AdjointableOp.blecherFreeOp_comp_symm (g i)).trans (hg i).symm
  refine ⟨ι, hpre, hdir, hne, S, φ,
    fun i ↦ AdjointableOp.blecherFreeOp_isCompact (g i), fun i ↦ ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [AdjointableOp.nonneg_iff_inner_nonneg]
      intro x e
      rw [AdjointableOp.comp_app, ← AdjointableOp.symm_adj (φ i), ← (φ i).symm.isAdjoint]
      exact (RightHilbertModule.directSum _).inner_self_nonneg _
    · rw [hcomp_eq i]; exact (hu_bd i).2
  · have hstrong := AdjointableOp.tendstoStrong_of_approxUnit_compact hl.toIsApproximateUnit
    rw [AdjointableOp.tendstoStrong_iff] at hstrong ⊢
    refine ⟨fun x e ↦ ?_, fun x f ↦ ?_⟩
    · exact (Filter.tendsto_map'_iff.mp (hstrong.1 x e)).congr fun i ↦ by
        change ((u i).1.app x) e = (((φ i).comp (φ i).symm).app x) e
        rw [hcomp_eq i]
    · exact (Filter.tendsto_map'_iff.mp (hstrong.2 x f)).congr fun i ↦ by
        change ((u i).1.adj x) f = (((φ i).comp (φ i).symm).adj x) f
        rw [hcomp_eq i]

/-! ### Compact identity vs. finitely generated projective (`\label{compactidfgp}`) -/

section CompactIdFgp

variable {A : CStarCategory.{u, v}}

/-- If `(AdjointableOp.id E).IsCompact`, then `E` is finitely generated projective (valid over any
possibly non-unital $C^*$-category `A`) (`\label{compactidfgp}`,
`\label{prop:csc-compact-id-fgp}`(i)). -/
theorem isFinGenProjective_of_isCompact_id {E : RightHilbertModule A}
    (h : (AdjointableOp.id E).IsCompact) : E.IsFinGenProjective := by
  let B := A.kHilbCategory.Hom E E
  let R := A.hilbCategory.Hom E E
  let idK : B := ⟨AdjointableOp.id E, h⟩
  obtain ⟨ι, _, _, hne, u, hl, _, hu_sum⟩ := exists_approxUnit_sum_rankOne E
  have : Nonempty ι := hne
  have hlim : Tendsto (fun i : ι ↦ (u i).1) atTop (𝓝 (AdjointableOp.id E)) := by
    have hmul : Tendsto (fun i : ι ↦ u i * idK) atTop (𝓝 idK) :=
      Filter.tendsto_map'_iff.mp (hl.toIsApproximateUnit.tendsto_mul_right idK)
    refine (continuous_subtype_val.tendsto idK |>.comp hmul).congr fun i ↦ ?_
    change (u i).1.comp (AdjointableOp.id E) = (u i).1
    exact A.hilbCategory.comp_idObj (u i).1
  have hev : ∀ᶠ i in atTop, ‖(AdjointableOp.id E - (u i).1 : R)‖ < 1 := by
    refine (Metric.tendsto_nhds.mp hlim 1 one_pos).mono fun i hi ↦ ?_
    simpa [dist_eq_norm, norm_sub_rev] using hi
  obtain ⟨i, hi_lt⟩ := hev.exists
  obtain ⟨n, xs, g, hg⟩ := hu_sum i
  let F := RightHilbertModule.directSum fun k : Fin n ↦ A.repModule (xs k)
  let φ : AdjointableOp F E := AdjointableOp.blecherFreeOp g
  let T : R := φ.comp φ.symm
  have hT_eq : T = (u i).1 := (AdjointableOp.blecherFreeOp_comp_symm g).trans hg.symm
  have hT_norm : ‖(1 : R) - T‖ < 1 := by
    change ‖(AdjointableOp.id E - T : R)‖ < 1
    rw [hT_eq]
    exact hi_lt
  have hT_unit : IsUnit T := by
    simpa only [sub_sub_cancel] using IsUnit.one_sub_of_norm_lt_one hT_norm
  have hT_nn : 0 ≤ T := by
    rw [AdjointableOp.nonneg_iff_inner_nonneg]
    intro x e
    dsimp only [T]
    rw [AdjointableOp.comp_app, ← AdjointableOp.symm_adj φ, ← φ.symm.isAdjoint]
    exact F.inner_self_nonneg _
  have hT_pos : IsStrictlyPositive T :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨hT_nn, hT_unit⟩
  let r : R := CFC.rpow T (-(1 / 2 : ℝ))
  have hr_sa : r.symm = r := (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg (a := T))).star_eq
  have hconj : A.hilbCategory.comp (A.hilbCategory.comp r T) r = AdjointableOp.id E :=
    CFC.conjugate_rpow_neg_one_half T hT_pos
  let j : AdjointableOp E F := φ.symm.comp r
  have hj : A.hilbCategory.IsIsometry j := by
    rw [A.hilbCategory.isIsometry_iff]
    change A.hilbCategory.comp (A.hilbCategory.starHom (A.hilbCategory.comp φ.symm r))
        (A.hilbCategory.comp φ.symm r) = AdjointableOp.id E
    rw [A.hilbCategory.starHom_comp]
    simp only [hilbCategory_starHom, AdjointableOp.symm_symm, hr_sa]
    rw [A.hilbCategory.comp_assoc, ← A.hilbCategory.comp_assoc φ φ.symm r,
      ← A.hilbCategory.comp_assoc r]
    exact hconj
  exact (RightHilbertModule.isFinGenProjective_iff_isometry_to_free E).mpr
    ⟨F, ⟨n, xs, ⟨UnitaryIso.refl A.hilbCategory F⟩⟩, j, hj⟩

/-- Over a unital $C^*$-category `A`, every finitely generated projective right Hilbert module has
compact identity (`\label{compactidfgp}`, `\label{prop:csc-compact-id-fgp}`(ii)). -/
theorem isCompact_id_of_isFinGenProjective [A.HasIdentities] {E : RightHilbertModule A}
    (h : E.IsFinGenProjective) : (AdjointableOp.id E).IsCompact := by
  obtain ⟨F, ⟨n, xs, ⟨u⟩⟩, j, hj⟩ :=
    (RightHilbertModule.isFinGenProjective_iff_isometry_to_free E).mp h
  let F₀ := RightHilbertModule.directSum fun i : Fin n ↦ A.repModule (xs i)
  have h_rep_id : ∀ i : Fin n, (AdjointableOp.id (A.repModule (xs i))).IsCompact := fun i ↦ by
    change (A.hilbCategory.idObj (A.yonedaFunctor.obj (xs i))).IsCompact
    rw [← A.yonedaFunctor_isUnitalFunctor (xs i)]
    exact A.yonedaFunctor_map_isCompact (A.idObj (xs i))
  have hF₀_id : (AdjointableOp.id F₀).IsCompact := by
    rw [← hilbCategory_idObj, ← RightHilbertModule.sum_directSumIn_comp_symm
      (fun i : Fin n ↦ A.repModule (xs i))]
    refine (AdjointableOp.compactSubmodule F₀ F₀).sum_mem fun i _ ↦ ?_
    let ιi := RightHilbertModule.directSumIn (fun k : Fin n ↦ A.repModule (xs k)) i
    have h_eq : (ιi.comp ιi.symm) =
        (ιi.comp (AdjointableOp.id (A.repModule (xs i)))).comp ιi.symm :=
      congrArg (·.comp ιi.symm) (A.hilbCategory.comp_idObj ιi).symm
    change (ιi.comp ιi.symm).IsCompact
    rw [h_eq]
    exact ((h_rep_id i).comp_left ιi).comp_right ιi.symm
  have hF_id : (AdjointableOp.id F).IsCompact := by
    have h_eq : AdjointableOp.id F = (u.hom.comp (AdjointableOp.id F₀)).comp u.inv := by
      change AdjointableOp.id F = A.hilbCategory.comp
        (A.hilbCategory.comp u.hom (A.hilbCategory.idObj F₀)) (A.hilbCategory.starHom u.hom)
      rw [A.hilbCategory.comp_idObj, u.hom_comp_starHom]; rfl
    rw [h_eq]
    exact (hF₀_id.comp_left u.hom).comp_right u.inv
  have hE_eq : AdjointableOp.id E = (j.symm.comp (AdjointableOp.id F)).comp j := by
    change AdjointableOp.id E = A.hilbCategory.comp
      (A.hilbCategory.comp (A.hilbCategory.starHom j) (A.hilbCategory.idObj F)) j
    rw [A.hilbCategory.comp_idObj]
    exact ((A.hilbCategory.isIsometry_iff j).mp hj).symm
  rw [hE_eq]
  exact (hF_id.comp_left j.symm).comp_right j

/-- Over a unital $C^*$-category `A`, a right Hilbert module has compact identity if and only if
it is finitely generated projective (`\label{compactidfgp}`, `\label{prop:csc-compact-id-fgp}`). -/
theorem isCompact_id_iff_isFinGenProjective [A.HasIdentities] (E : RightHilbertModule A) :
    (AdjointableOp.id E).IsCompact ↔ E.IsFinGenProjective :=
  ⟨isFinGenProjective_of_isCompact_id, isCompact_id_of_isFinGenProjective⟩

end CompactIdFgp

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open scoped ZeroAtInfty

private noncomputable def directSumSingleIso {A : CStarCategory.{u, v}}
    (E : RightHilbertModule A) :
    (A.hilbCategory).UnitaryIso (RightHilbertModule.directSum fun _ : Fin 1 ↦ E) E :=
  let F : Fin 1 → LargeRightHilbertModule.{u, v} A := fun _ ↦ E.toLargeRightHilbertModule
  AdjointableOp.unitaryIsoOfSurjectiveInnerPreserving
    (fun x u ↦ (u : DirectSumSpace F x).toFun 0)
    (fun _ c ↦ ⟨(⟨fun _ ↦ c⟩ : DirectSumSpace F _), rfl⟩)
    (fun {x y} u v ↦ by
      change E.inner (u.toFun 0) (v.toFun 0) = ∑ i : Fin 1, E.inner (u.toFun i) (v.toFun i); simp)

/-- Positive `[Nontrivial]` non-vacuity witness: on `ofCStarAlgebra ℂ`, the representable module
is nontrivial, has compact identity, is finitely generated projective, and admits an explicit
compact Blecher free factor `φ` with `φ ∘ φ^* = id`. -/
theorem blecherFreeOp_complex_witness :
    let A := ofCStarAlgebra.{0, 0} ℂ
    let E := A.repModule PUnit.unit
    Nontrivial (E.carrier PUnit.unit) ∧
      (AdjointableOp.id E).IsCompact ∧ E.IsFinGenProjective ∧
      ∃ φ : AdjointableOp (RightHilbertModule.directSum fun _ : Fin 1 ↦ A.repModule PUnit.unit) E,
        φ.IsCompact ∧ φ.comp φ.symm = AdjointableOp.id E := by
  intro A E
  obtain ⟨hnt, hcomp, _⟩ := isCompact_id_repModule_complex
  let x0 : A.Obj := PUnit.unit
  let one : E.carrier x0 := (1 : ℂ)
  let φ := AdjointableOp.blecherFreeOp (E := E) (n := 1) (xs := fun _ ↦ x0) fun _ ↦ one
  refine ⟨hnt, hcomp, isFinGenProjective_of_isCompact_id hcomp, φ,
    AdjointableOp.blecherFreeOp_isCompact _, ?_⟩
  have hcomp_sum :=
    AdjointableOp.blecherFreeOp_comp_symm (E := E) (n := 1) (xs := fun _ ↦ x0) fun _ ↦ one
  change φ.comp φ.symm = AdjointableOp.id E
  rw [hcomp_sum, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ext y c
  obtain rfl : y = x0 := by cases y; rfl
  rw [AdjointableOp.rankOne_app, AdjointableOp.id_app]
  let c' : ℂ := c
  change (1 : ℂ) * (star (1 : ℂ) * c') = c'
  simp

/-- Negative `[Nontrivial]` witness: on `ofCStarAlgebra ℂ`, $\ell^2(\mathbb{N})$ is nontrivial,
fails `(AdjointableOp.id E).IsCompact`, and fails `E.IsFinGenProjective`, while still admitting
Blecher's strong-$*$ convergent approximate free net. -/
theorem not_isFinGenProjective_iDirectSum_nat_complex :
    let A := ofCStarAlgebra.{0, 0} ℂ
    let E := RightHilbertModule.iDirectSum (fun _ : ℕ ↦ A.repModule PUnit.unit)
    Nontrivial (E.carrier PUnit.unit) ∧
      ¬ (AdjointableOp.id E).IsCompact ∧ ¬ E.IsFinGenProjective ∧
      ∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
        (S : ι → Σ n : ℕ, Fin n → A.Obj)
        (φ : ∀ i : ι, AdjointableOp
          (RightHilbertModule.directSum fun k : Fin (S i).1 ↦ A.repModule ((S i).2 k)) E),
        (∀ i, (φ i).IsCompact) ∧
        AdjointableOp.TendstoStrong (fun i ↦ (φ i).comp (φ i).symm) atTop
          (AdjointableOp.id E) := by
  intro A E
  obtain ⟨hnt, hnotcomp⟩ := not_isCompact_id_iDirectSum_nat_complex
  obtain ⟨ι, hpre, hdir, hne, S, φ, hcomp, _, hstrong⟩ := exists_net_blecher_tendstoStrong E
  exact ⟨hnt, hnotcomp, mt isCompact_id_of_isFinGenProjective hnotcomp,
    ι, hpre, hdir, hne, S, φ, hcomp, hstrong⟩

/-- Sharpness witness for unitality in `isCompact_id_of_isFinGenProjective`: over the non-unital
$C^*$-category `ofCStarAlgebra C₀(ℕ, ℂ)`, `repModule ()` is nontrivial and finitely generated
projective, yet its identity operator is not compact. -/
theorem isFinGenProjective_not_isCompact_id_zeroAtInfty_nat :
    let A := ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)
    let E := A.repModule PUnit.unit
    Nontrivial (E.carrier PUnit.unit) ∧
      E.IsFinGenProjective ∧ ¬ (AdjointableOp.id E).IsCompact := by
  intro A E
  obtain ⟨hnt, hnotcomp, _⟩ := not_isCompact_id_repModule_zeroAtInfty_nat
  have hfree : E.IsFinGenFree := ⟨1, fun _ ↦ PUnit.unit, ⟨directSumSingleIso E⟩⟩
  exact ⟨hnt, hfree.isFinGenProjective, hnotcomp⟩

/-- Non-vacuity witness for Brown's dense-ideal approximate unit lemma on a proper dense
two-sided ideal: in `C₀(ℕ, ℂ)`, finitely supported sequences form a nontrivial proper dense
two-sided ideal `J ≠ ⊤` yielding an increasing approximate unit supported in `J`. -/
theorem brown_dense_ideal_approxUnit_witness :
    ∃ J : TwoSidedIdeal C₀(ℕ, ℂ),
      Nontrivial C₀(ℕ, ℂ) ∧ J ≠ ⊤ ∧ Dense (J : Set C₀(ℕ, ℂ)) ∧
      ∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
        (u : ι → C₀(ℕ, ℂ)),
        (atTop.map u).IsApproximateUnit ∧ (∀ i, ‖u i‖ ≤ 1) ∧
        (∀ i, ∃ r ∈ J, u i = star r * r) := by
  let J : TwoSidedIdeal C₀(ℕ, ℂ) :=
    TwoSidedIdeal.mk'
      { f : C₀(ℕ, ℂ) | Set.Finite { n : ℕ | f n ≠ 0 } }
      (by simp)
      (fun {f g} hf hg ↦ (hf.union hg).subset fun n hn ↦ by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hn (by simp [h.1, h.2]))
      (fun {f} hf ↦ by simpa using hf)
      (fun {f g} hg ↦ hg.subset fun n hn ↦ by
        intro hg0; exact hn (by simp [hg0]))
      (fun {f g} hf ↦ hf.subset fun n hn ↦ by
        intro hf0; exact hn (by simp [hf0]))
  have hnt : Nontrivial C₀(ℕ, ℂ) := by
    obtain ⟨hnt_rep, _, _⟩ := not_isCompact_id_repModule_zeroAtInfty_nat
    exact hnt_rep
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    let fFun : ℕ → ℂ := fun n ↦ (1 : ℂ) / ((n : ℂ) + 1)
    have hf0 : Tendsto fFun (cocompact ℕ) (𝓝 0) := by
      rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      rw [dist_zero_right]
      change ‖(1 : ℂ) / ((n : ℂ) + 1)‖ < ε
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [one_div, norm_inv, ← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      simpa [one_div] using hle.trans_lt hN
    let f₀ : C₀(ℕ, ℂ) := ⟨⟨fFun, continuous_of_discreteTopology⟩, hf0⟩
    have hmem : f₀ ∈ J := by rw [htop]; trivial
    have hfin : Set.Finite { n : ℕ | fFun n ≠ 0 } := by
      simpa [J, f₀, TwoSidedIdeal.mem_mk'] using hmem
    have huniv : { n : ℕ | fFun n ≠ 0 } = Set.univ := by
      ext n
      simp only [fFun, Set.mem_ofPred_eq, Set.mem_univ, iff_true, ne_eq, div_eq_zero_iff,
        one_ne_zero, false_or]
      exact_mod_cast Nat.succ_ne_zero n
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  have hJ_dense : Dense (J : Set C₀(ℕ, ℂ)) := by
    rw [Metric.dense_iff]
    intro f ε hε
    have hf0 : Tendsto (fun n : ℕ ↦ f n) atTop (𝓝 0) := by
      simpa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using f.zero_at_infty'
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (Metric.tendsto_nhds.mp hf0 (ε / 2) (half_pos hε))
    let gFun : ℕ → ℂ := fun n ↦ if n < N then f n else 0
    have hg0 : Tendsto gFun (cocompact ℕ) (𝓝 0) := by
      rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      simp [gFun, not_lt.mpr hn]
    let g : C₀(ℕ, ℂ) := ⟨⟨gFun, continuous_of_discreteTopology⟩, hg0⟩
    have hg_mem : g ∈ J := by
      rw [TwoSidedIdeal.mem_mk']
      refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
      by_cases hlt : n < N
      · exact hlt
      · exfalso
        exact hn (by simp [g, gFun, hlt])
    have hg_dist : dist g f < ε := by
      rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun n ↦ ?_)
        (half_lt_self hε)
      change ‖gFun n - f n‖ ≤ ε / 2
      by_cases hn : n < N
      · simp [gFun, hn, (half_pos hε).le]
      · have hfn : ‖f n‖ < ε / 2 := by simpa [dist_zero_right] using hN n (not_lt.mp hn)
        simpa [gFun, hn, norm_neg] using hfn.le
    exact ⟨g, hg_dist, hg_mem⟩
  obtain ⟨ι, hpre, hdir, hne, u, hl, hu_bd, hu_star⟩ :=
    @CStarAlgebra.exists_increasingApproximateUnit_mem_twoSidedIdeal C₀(ℕ, ℂ) _
      (CStarAlgebra.spectralOrder C₀(ℕ, ℂ)) (CStarAlgebra.spectralOrderedRing C₀(ℕ, ℂ)) J hJ_dense
  let _ := CStarAlgebra.spectralOrder C₀(ℕ, ℂ)
  exact ⟨J, hnt, hJ_ne_top, hJ_dense, ι, hpre, hdir, hne, u, hl.toIsApproximateUnit,
    fun i ↦ (hu_bd i).2, hu_star⟩

end Witnesses

end CStarCategory
