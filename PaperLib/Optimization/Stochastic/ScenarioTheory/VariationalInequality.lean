module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Convex.Cone.Pointed

import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Scenario Support Cardinality for Polyhedral Variational Inequalities

Conic Carathéodory representations, polyhedral Farkas–KKT support-cardinality bounds for
Stampacchia variational inequalities (including submodule and aggregative support-rank reductions),
and concrete 3-constraint witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main results

- `PaperLib.ScenarioTheory.exists_linearIndependent_sum_eq_of_mem_span`,
  `PaperLib.ScenarioTheory.exists_linearIndependent_sum_eq_of_mem_span_submodule`,
  `PaperLib.ScenarioTheory.exists_linearIndependent_sum_eq_of_mem_span_adjoint`: conic
  Carathéodory theorem.
- `PaperLib.ScenarioTheory.mem_hull_active_normals_of_isVariationalInequalitySol`,
  `PaperLib.ScenarioTheory.exists_card_le_finrank_submodule_isVariationalInequalitySol`,
  `PaperLib.ScenarioTheory.exists_card_le_finrank_isVariationalInequalitySol`,
  `PaperLib.ScenarioTheory.exists_card_le_finrank_adjoint_isVariationalInequalitySol`,
  `PaperLib.ScenarioTheory.exists_card_le_finrank_aggregative_isVariationalInequalitySol`:
  polyhedral Farkas–KKT support-cardinality bounds for variational inequalities.
- `PaperLib.ScenarioTheory.exists_three_constraint_vi_support_reduction_fin2`,
  `PaperLib.ScenarioTheory.exists_three_constraint_aggregative_vi_reduction_fin2`: 2D polyhedral
  and aggregative support-reduction witnesses.

## References

- F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer New York (2004), DOI `10.1007/b97544`.
- M. C. Campi and S. Garatti, *Introduction to the Scenario Approach*, SIAM (2018),
  DOI `10.1137/1.9781611975444`.
-/

public section

namespace PaperLib.ScenarioTheory

open scoped Topology

/-! ### 1. Conic Carathéodory Theorem -/

section ConicCaratheodory

private lemma exists_linearIndependent_sum_eq_of_mem_hull
    {ι E : Type*} [AddCommGroup E] [Module ℝ E] {a : ι → E} {v : E}
    (hv : v ∈ PointedCone.hull ℝ (Set.range a)) :
    ∃ (t : Finset ι) (w : ι → ℝ), (∀ i ∈ t, 0 < w i) ∧
      LinearIndependent ℝ (fun i : t ↦ a i.1) ∧ ∑ i ∈ t, w i • a i = v := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  have hstrong : ∀ n : ℕ, ∀ (t : Finset ι) (w : ι → ℝ), t.card = n →
      (∀ i ∈ t, 0 < w i) → ∑ i ∈ t, w i • a i = Finsupp.linearCombination (Nonneg ℝ) a c →
      ∃ (t' : Finset ι) (w' : ι → ℝ), (∀ i ∈ t', 0 < w' i) ∧
        LinearIndependent ℝ (fun i : t' ↦ a i.1) ∧
        ∑ i ∈ t', w' i • a i = Finsupp.linearCombination (Nonneg ℝ) a c := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t w hcard hw hsum
      by_cases hli : LinearIndependent ℝ (fun i : t ↦ a i.1)
      · exact ⟨t, w, hw, hli, hsum⟩
      · obtain ⟨g₀, hg₀_sum, ⟨i₀, hi₀_ne⟩⟩ := Fintype.not_linearIndependent_iff.mp hli
        obtain ⟨g, hg_sum, i₁, hi₁_pos⟩ :
            ∃ g : t → ℝ, (∑ i : t, g i • a i.1 = 0) ∧ ∃ i₁ : t, 0 < g i₁ := by
          rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
          · exact ⟨-g₀, by simpa [neg_smul, Finset.sum_neg_distrib] using congrArg Neg.neg hg₀_sum,
              i₀, neg_pos.mpr hlt⟩
          · exact ⟨g₀, hg₀_sum, i₀, hgt⟩
        obtain ⟨iStar, hiStar_mem, hiStar_min⟩ :=
          (Finset.univ.filter fun i ↦ 0 < g i).exists_min_image
            (fun i : t ↦ w i.1 / g i) ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁_pos⟩⟩
        have hgStar_pos : 0 < g iStar := (Finset.mem_filter.mp hiStar_mem).2
        let r : ℝ := w iStar.1 / g iStar
        have hr_pos : 0 < r := div_pos (hw iStar.1 iStar.2) hgStar_pos
        let w' : ι → ℝ := fun i ↦ if hi : i ∈ t then w i - r * g ⟨i, hi⟩ else 0
        have hw'_nonneg : ∀ i ∈ t, 0 ≤ w' i := fun i hi ↦ by
          dsimp only [w']; rw [dite_eq_left hi]
          by_cases hgt : 0 < g ⟨i, hi⟩
          · linarith [(le_div_iff₀ hgt).mp (hiStar_min ⟨i, hi⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))]
          · push Not at hgt; linarith [mul_nonpos_of_nonneg_of_nonpos hr_pos.le hgt, hw i hi]
        let t' : Finset ι := (t.erase iStar.1).filter fun i ↦ w' i ≠ 0
        have ht'_sub : t' ⊆ t.erase iStar.1 := Finset.filter_subset _ _
        have ht'_lt : t'.card < n := by
          rw [← hcard]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨ht'_sub.trans (Finset.erase_subset _ _), fun heq ↦
              Finset.notMem_erase iStar.1 t (ht'_sub (by rw [heq]; exact iStar.2))⟩)
        have hw'_sum : ∑ i ∈ t', w' i • a i = Finsupp.linearCombination (Nonneg ℝ) a c := by
          have hsub : ∑ i ∈ t', w' i • a i = ∑ i ∈ t, w' i • a i :=
            Finset.sum_subset (ht'_sub.trans (Finset.erase_subset _ _)) fun i hit hit' ↦ by
              by_cases hstar : i = iStar.1
              · subst hstar; simp [w', dite_eq_left iStar.2, r, div_mul_cancel₀ _ hgStar_pos.ne']
              · have hne : w' i = 0 := by
                  by_contra hnz
                  exact hit' (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hstar, hit⟩, hnz⟩)
                simp [hne]
          rw [hsub, ← hsum]
          have hdiff : ∑ i ∈ t, w' i • a i = (∑ i ∈ t, w i • a i) - r • ∑ i : t, g i • a i.1 := by
            rw [Finset.smul_sum, ← Finset.sum_coe_sort t (fun i ↦ w' i • a i),
              ← Finset.sum_coe_sort t (fun i ↦ w i • a i), ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [w']; rw [dite_eq_left i.2, sub_smul, smul_smul]
          rw [hdiff, hg_sum, smul_zero, sub_zero]
        exact ih t'.card ht'_lt t' w' rfl (fun i hi ↦ lt_of_le_of_ne
          (hw'_nonneg i (Finset.erase_subset _ _ (Finset.mem_filter.mp hi).1))
          (Finset.mem_filter.mp hi).2.symm) hw'_sum
  refine hstrong c.support.card c.support (fun i ↦ (c i : ℝ)) rfl
    (fun i hi ↦ lt_of_le_of_ne (c i).2 (Ne.symm (Subtype.coe_ne_coe.mpr
      (Finsupp.mem_support_iff.mp hi))))
    (by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ ↦ rfl)

/-- **Conic Carathéodory theorem**: in a finite-dimensional real vector space `E`, every vector `v`
in `PointedCone.hull ℝ (Set.range a)` is a strictly positive linear combination of linearly
independent generators indexed by a finite set `t : Finset ι` with `t.card ≤ Module.finrank ℝ E`. -/
theorem exists_linearIndependent_sum_eq_of_mem_span
    {ι E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {a : ι → E} {v : E} (hv : v ∈ PointedCone.hull ℝ (Set.range a)) :
    ∃ (t : Finset ι) (w : ι → ℝ), (∀ i ∈ t, 0 < w i) ∧
      LinearIndependent ℝ (fun i : t ↦ a i.1) ∧ t.card ≤ Module.finrank ℝ E ∧
      ∑ i ∈ t, w i • a i = v := by
  obtain ⟨t, w, hw, hli, hsum⟩ := exists_linearIndependent_sum_eq_of_mem_hull hv
  exact ⟨t, w, hw, hli, by simpa [Fintype.card_coe] using hli.fintype_card_le_finrank, hsum⟩

/-- **Submodule specialization of conic Carathéodory**: if all generators `a i` lie in a
finite-dimensional submodule `W : Submodule ℝ E`, then any `v ∈ PointedCone.hull ℝ (Set.range a)`
uses at most `Module.finrank ℝ W` linearly independent generators. -/
theorem exists_linearIndependent_sum_eq_of_mem_span_submodule
    {ι E : Type*} [AddCommGroup E] [Module ℝ E] {W : Submodule ℝ E} [FiniteDimensional ℝ W]
    {a : ι → E} (ha : ∀ i, a i ∈ W) {v : E} (hv : v ∈ PointedCone.hull ℝ (Set.range a)) :
    ∃ (t : Finset ι) (w : ι → ℝ), (∀ i ∈ t, 0 < w i) ∧
      LinearIndependent ℝ (fun i : t ↦ a i.1) ∧ t.card ≤ Module.finrank ℝ W ∧
      ∑ i ∈ t, w i • a i = v := by
  obtain ⟨t, w, hw, hli, hsum⟩ := exists_linearIndependent_sum_eq_of_mem_hull hv
  have hliW : LinearIndependent ℝ (fun i : t ↦ (⟨a i.1, ha i.1⟩ : W)) := hli.of_comp W.subtype
  exact ⟨t, w, hw, hli, by simpa [Fintype.card_coe] using hliW.fintype_card_le_finrank, hsum⟩

/-- **Adjoint-range specialization of conic Carathéodory**: if every generator `a i` lies in
`LinearMap.range (L.adjoint : E_agg →ₗ[ℝ] E)` for `L : E →L[ℝ] E_agg` with `E_agg`
finite-dimensional, then `t.card ≤ Module.finrank ℝ E_agg`. -/
theorem exists_linearIndependent_sum_eq_of_mem_span_adjoint
    {ι E E_agg : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E_agg] [InnerProductSpace ℝ E_agg] [CompleteSpace E_agg]
    [FiniteDimensional ℝ E_agg] (L : E →L[ℝ] E_agg) {a : ι → E}
    (ha : ∀ i, a i ∈ LinearMap.range (L.adjoint : E_agg →ₗ[ℝ] E)) {v : E}
    (hv : v ∈ PointedCone.hull ℝ (Set.range a)) :
    ∃ (t : Finset ι) (w : ι → ℝ), (∀ i ∈ t, 0 < w i) ∧
      LinearIndependent ℝ (fun i : t ↦ a i.1) ∧ t.card ≤ Module.finrank ℝ E_agg ∧
      ∑ i ∈ t, w i • a i = v := by
  let W : Submodule ℝ E := LinearMap.range (L.adjoint : E_agg →ₗ[ℝ] E)
  have hfinW : Module.Finite ℝ W :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange (L.adjoint : E_agg →ₗ[ℝ] E))
  obtain ⟨t, w, hw, hli, hcard, hsum⟩ :=
    exists_linearIndependent_sum_eq_of_mem_span_submodule (W := W) ha hv
  exact ⟨t, w, hw, hli, hcard.trans (LinearMap.finrank_range_le _), hsum⟩

end ConicCaratheodory

/-! ### 2. Polyhedral Farkas–KKT Support-Cardinality Theorem for Variational Inequalities -/

section PolyhedralVISupport

private lemma eventually_feasible_of_active_nonpos {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Finite α] (u : α → E) (rhs : α → ℝ) {x v : E}
    (hx : ∀ q, inner ℝ (u q) x ≤ rhs q)
    (hact : ∀ q : {q : α // inner ℝ (u q) x = rhs q}, inner ℝ (u q.1) v ≤ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q : α, inner ℝ (u q) (x + t • v) ≤ rhs q := by
  refine Filter.eventually_all.mpr fun q ↦ ?_
  rcases eq_or_lt_of_le (hx q) with heq | hlt
  · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    rw [inner_add_right, real_inner_smul_right, heq]
    linarith [mul_nonpos_of_nonneg_of_nonpos (Set.mem_Ioi.mp ht).le (hact ⟨q, heq⟩)]
  · have hcont : ContinuousAt (fun t : ℝ ↦ inner ℝ (u q) (x + t • v)) 0 :=
      (continuous_const.inner
        (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
    exact ((hcont.eventually_lt continuousAt_const (by simpa using hlt)).filter_mono
      nhdsWithin_le_nhds).mono fun t ht ↦ ht.le

/-- **Polyhedral Farkas–KKT active-cone representation for variational inequalities**: if `xStar`
solves `VI(X ∩ ⋂ k : ι, C k, F)` where `X = {x | ∀ r : R, ⟪c r, x⟫_ℝ ≤ d r}` (`[Finite R]`) and
`C k = {x | ⟪a k, x⟫_ℝ ≤ b k}` (`[Finite ι]`), then `-F xStar` lies in the pointed cone generated
by the active constraint normals `{c r | ⟪c r, xStar⟫_ℝ = d r}` and
`{a k | ⟪a k, xStar⟫_ℝ = b k}`. -/
theorem mem_hull_active_normals_of_isVariationalInequalitySol
    {E R ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite R] [Finite ι] (c : R → E) (d : R → ℝ) (a : ι → E) (b : ι → ℝ)
    {F : E → E} {xStar : E}
    (hsol : GameTheory.IsVariationalInequalitySol
      ({x : E | ∀ r : R, inner ℝ (c r) x ≤ d r} ∩ ⋂ k : ι, {x : E | inner ℝ (a k) x ≤ b k})
      F xStar) :
    -F xStar ∈ PointedCone.hull ℝ (Set.range (Sum.elim
      (fun r : {r : R // inner ℝ (c r) xStar = d r} ↦ c r.1)
      (fun k : {k : ι // inner ℝ (a k) xStar = b k} ↦ a k.1))) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let R_act := {r : R // inner ℝ (c r) xStar = d r}
  let ι_act := {k : ι // inner ℝ (a k) xStar = b k}
  let u : R_act ⊕ ι_act → E := Sum.elim (fun r ↦ c r.1) (fun k ↦ a k.1)
  let K : PointedCone ℝ E := PointedCone.hull ℝ (Set.range u)
  have hKFG : K.FG := Submodule.fg_span (Set.finite_range u)
  change -F xStar ∈ K; rw [← hKFG.cone_dual_dual_flip_id]
  intro φ hφ
  let z : E := (InnerProductSpace.toDual ℝ E).symm φ.toContinuousLinearMap
  have hφ_eq : ∀ y : E, φ y = inner ℝ z y := fun y ↦ by
    have h1 : InnerProductSpace.toDual ℝ E z y = φ.toContinuousLinearMap y := by simp [z]
    simpa [InnerProductSpace.toDual_apply_apply] using h1.symm
  let v : E := -z
  have hv_act : ∀ j : R_act ⊕ ι_act, inner ℝ (u j) v ≤ 0 := fun j ↦ by
    have h := hφ (PointedCone.subset_hull ⟨j, rfl⟩); change 0 ≤ φ (u j) at h
    rw [hφ_eq, real_inner_comm] at h; simpa [v, inner_neg_right] using h
  have hevR := eventually_feasible_of_active_nonpos c d hsol.mem.1 fun r ↦ hv_act (Sum.inl r)
  have hevC := eventually_feasible_of_active_nonpos a b
    (fun k ↦ Set.mem_iInter.mp hsol.mem.2 k) fun k ↦ hv_act (Sum.inr k)
  obtain ⟨t, ⟨htR, htC⟩, ht_pos⟩ := ((hevR.and hevC).and self_mem_nhdsWithin).exists
  have hvi := hsol.inner_nonneg ⟨htR, Set.mem_iInter.mpr htC⟩
  rw [add_sub_cancel_left, real_inner_smul_right] at hvi
  rw [LinearMap.id_apply, hφ_eq, show z = -v from by simp [v], inner_neg_left, inner_neg_right,
    neg_neg, real_inner_comm]
  exact (mul_nonneg_iff_of_pos_left ht_pos).mp hvi

/-- **Submodule support-cardinality theorem for polyhedral variational inequalities**: if `xStar`
solves `VI(X ∩ ⋂ k : ι, C k, F)` with `X = {x | ∀ r : R, ⟪c r, x⟫_ℝ ≤ d r}` (`[Finite R]`),
`C k = {x | ⟪a k, x⟫_ℝ ≤ b k}` (`[Finite ι]`), and all scenario normals `a k` lie in a
finite-dimensional submodule `W : Submodule ℝ E`, then there exists `I₁ : Finset ι` with
`I₁.card ≤ Module.finrank ℝ W` such that `xStar` still solves `VI(X ∩ ⋂ k ∈ I₁, C k, F)`. -/
theorem exists_card_le_finrank_submodule_isVariationalInequalitySol
    {E R ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite R] [Finite ι] (c : R → E) (d : R → ℝ) (a : ι → E) (b : ι → ℝ)
    {W : Submodule ℝ E} [FiniteDimensional ℝ W] (ha : ∀ k, a k ∈ W)
    {F : E → E} {xStar : E}
    (hsol : GameTheory.IsVariationalInequalitySol
      ({x : E | ∀ r : R, inner ℝ (c r) x ≤ d r} ∩ ⋂ k : ι, {x : E | inner ℝ (a k) x ≤ b k})
      F xStar) :
    ∃ I₁ : Finset ι, I₁.card ≤ Module.finrank ℝ W ∧
      GameTheory.IsVariationalInequalitySol
        ({x : E | ∀ r : R, inner ℝ (c r) x ≤ d r} ∩ ⋂ k ∈ I₁, {x : E | inner ℝ (a k) x ≤ b k})
        F xStar := by
  classical
  let R_act := {r : R // inner ℝ (c r) xStar = d r}
  let ι_act := {k : ι // inner ℝ (a k) xStar = b k}
  have hmem := mem_hull_active_normals_of_isVariationalInequalitySol c d a b hsol
  have hrange : Set.range (Sum.elim (fun r : R_act ↦ c r.1) (fun k : ι_act ↦ a k.1)) =
      Set.range (fun r : R_act ↦ c r.1) ∪ Set.range (fun k : ι_act ↦ a k.1) := by
    ext x; simp [Set.mem_range]
  rw [hrange, PointedCone.hull, Submodule.span_union] at hmem
  obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨t, w, hw, -, hcard, hsum_v₂⟩ :=
    exists_linearIndependent_sum_eq_of_mem_span_submodule (W := W) (fun k : ι_act ↦ ha k.1) hv₂
  refine ⟨t.image Subtype.val, Finset.card_image_le.trans hcard,
    ⟨hsol.mem.1, Set.mem_iInter₂.mpr fun k _ ↦ Set.mem_iInter.mp hsol.mem.2 k⟩, fun y hy ↦ ?_⟩
  have hv₁_nonpos : inner ℝ v₁ (y - xStar) ≤ 0 := by
    refine Submodule.span_induction (p := fun z _ ↦ inner ℝ z (y - xStar) ≤ 0)
      (fun z hz ↦ ?_) (by simp) (fun _ _ _ _ hx hy ↦ ?_) (fun s _ _ hx ↦ ?_) hv₁
    · obtain ⟨r, rfl⟩ := hz; rw [inner_sub_right, r.2]; exact sub_nonpos.mpr (hy.1 r.1)
    · rw [inner_add_left]; exact add_nonpos hx hy
    · change inner ℝ ((s : ℝ) • _) (y - xStar) ≤ 0
      rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos s.2 hx
  have hv₂_nonpos : inner ℝ v₂ (y - xStar) ≤ 0 := by
    rw [← hsum_v₂, sum_inner]; refine Finset.sum_nonpos fun k hk ↦ ?_
    rw [real_inner_smul_left, inner_sub_right, k.2]
    exact mul_nonpos_of_nonneg_of_nonpos (hw k hk).le
      (sub_nonpos.mpr (Set.mem_iInter₂.mp hy.2 k.1 (Finset.mem_image_of_mem Subtype.val hk)))
  have hneg : inner ℝ (-F xStar) (y - xStar) ≤ 0 := by
    rw [← hsum, inner_add_left]; exact add_nonpos hv₁_nonpos hv₂_nonpos
  rwa [inner_neg_left, neg_nonpos] at hneg

/-- **Polyhedral Farkas–KKT support-cardinality theorem for variational inequalities**: if `xStar`
solves `VI(X ∩ ⋂ k : ι, C k, F)` with `X = {x | ∀ r : R, ⟪c r, x⟫_ℝ ≤ d r}` (`[Finite R]`) and
`C k = {x | ⟪a k, x⟫_ℝ ≤ b k}` (`[Finite ι]`), then there exists `I₁ : Finset ι` with
`I₁.card ≤ Module.finrank ℝ E` such that `xStar` solves `VI(X ∩ ⋂ k ∈ I₁, C k, F)`. -/
theorem exists_card_le_finrank_isVariationalInequalitySol
    {E R ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite R] [Finite ι] (c : R → E) (d : R → ℝ) (a : ι → E) (b : ι → ℝ)
    {F : E → E} {xStar : E}
    (hsol : GameTheory.IsVariationalInequalitySol
      ({x : E | ∀ r : R, inner ℝ (c r) x ≤ d r} ∩ ⋂ k : ι, {x : E | inner ℝ (a k) x ≤ b k})
      F xStar) :
    ∃ I₁ : Finset ι, I₁.card ≤ Module.finrank ℝ E ∧
      GameTheory.IsVariationalInequalitySol
        ({x : E | ∀ r : R, inner ℝ (c r) x ≤ d r} ∩ ⋂ k ∈ I₁, {x : E | inner ℝ (a k) x ≤ b k})
        F xStar := by
  obtain ⟨I₁, hcard, hsol'⟩ := exists_card_le_finrank_submodule_isVariationalInequalitySol
    (W := ⊤) c d a b (fun _ ↦ Submodule.mem_top) hsol
  exact ⟨I₁, by simpa [finrank_top] using hcard, hsol'⟩

/-- **Aggregative support-rank theorem for variational inequalities**: if every scenario constraint
normal `a k` factors through the adjoint of `L : E →L[ℝ] E_agg`, i.e., `a k = L.adjoint (a' k)`,
then any solution `xStar` of `VI(X ∩ ⋂ k : ι, C k, F)` remains a solution on
`X ∩ ⋂ k ∈ I₁, C k` for a subset `I₁ : Finset ι` of cardinality at most `Module.finrank ℝ E_agg`. -/
theorem exists_card_le_finrank_adjoint_isVariationalInequalitySol
    {E E_agg R ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E_agg] [InnerProductSpace ℝ E_agg]
    [CompleteSpace E_agg] [FiniteDimensional ℝ E_agg] [Finite R] [Finite ι]
    (L : E →L[ℝ] E_agg) (c : R → E) (d : R → ℝ) (a : ι → E) (a' : ι → E_agg)
    (ha : ∀ k, a k = L.adjoint (a' k)) (b : ι → ℝ) {F : E → E} {xStar : E}
    (hsol : GameTheory.IsVariationalInequalitySol
      ({x : E | ∀ r : R, inner ℝ (c r) x ≤ d r} ∩ ⋂ k : ι, {x : E | inner ℝ (a k) x ≤ b k})
      F xStar) :
    ∃ I₁ : Finset ι, I₁.card ≤ Module.finrank ℝ E_agg ∧
      GameTheory.IsVariationalInequalitySol
        ({x : E | ∀ r : R, inner ℝ (c r) x ≤ d r} ∩ ⋂ k ∈ I₁, {x : E | inner ℝ (a k) x ≤ b k})
        F xStar := by
  let W : Submodule ℝ E := LinearMap.range (L.adjoint : E_agg →ₗ[ℝ] E)
  have hfinW : Module.Finite ℝ W :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange (L.adjoint : E_agg →ₗ[ℝ] E))
  obtain ⟨I₁, hcard, hsol'⟩ := exists_card_le_finrank_submodule_isVariationalInequalitySol
    (W := W) c d a b (fun k ↦ ⟨a' k, (ha k).symm⟩) hsol
  exact ⟨I₁, hcard.trans (LinearMap.finrank_range_le _), hsol'⟩

/-- **Aggregative halfspace support-rank theorem**: when scenario constraints take the form
`inner ℝ (a' k) (L x) ≤ b k` for `L : E →L[ℝ] E_agg`, any solution `xStar` of
`VI(X ∩ ⋂ k : ι, {x | inner ℝ (a' k) (L x) ≤ b k}, F)` reduces to a subset `I₁ : Finset ι` with
`I₁.card ≤ Module.finrank ℝ E_agg`. -/
theorem exists_card_le_finrank_aggregative_isVariationalInequalitySol
    {E E_agg R ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E_agg] [InnerProductSpace ℝ E_agg]
    [CompleteSpace E_agg] [FiniteDimensional ℝ E_agg] [Finite R] [Finite ι]
    (L : E →L[ℝ] E_agg) (c : R → E) (d : R → ℝ) (a' : ι → E_agg) (b : ι → ℝ)
    {F : E → E} {xStar : E}
    (hsol : GameTheory.IsVariationalInequalitySol
      ({x : E | ∀ r : R, inner ℝ (c r) x ≤ d r} ∩ ⋂ k : ι, {x : E | inner ℝ (a' k) (L x) ≤ b k})
      F xStar) :
    ∃ I₁ : Finset ι, I₁.card ≤ Module.finrank ℝ E_agg ∧
      GameTheory.IsVariationalInequalitySol
        ({x : E | ∀ r : R, inner ℝ (c r) x ≤ d r} ∩
          ⋂ k ∈ I₁, {x : E | inner ℝ (a' k) (L x) ≤ b k}) F xStar := by
  have hinner : ∀ k x, inner ℝ (a' k) (L x) = inner ℝ (L.adjoint (a' k)) x := fun k x ↦
    (L.adjoint_inner_left x (a' k)).symm
  simp only [hinner] at hsol ⊢
  exact exists_card_le_finrank_adjoint_isVariationalInequalitySol L c d
    (fun k ↦ L.adjoint (a' k)) a' (fun _ ↦ rfl) b hsol

end PolyhedralVISupport

/-! ### 3. Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring

/-- **Concrete 3-constraint polyhedral VI witness on `EuclideanSpace ℝ (Fin 2)`**:
at `xStar = (1, 1)` for `F x = x - (3, 2)`, all three constraints `x₀ ≤ 1`, `x₁ ≤ 1`,
`x₀ + x₁ ≤ 2` are active, `xStar` solves the 3-constraint VI, no 1-element subset preserves the
VI solution, and `exists_card_le_finrank_isVariationalInequalitySol` yields `≤ 2` constraints. -/
theorem exists_three_constraint_vi_support_reduction_fin2 :
    let a : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
    let b : Fin 3 → ℝ := ![1, 1, 2]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - WithLp.toLp 2 ![3, 2]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    GameTheory.IsVariationalInequalitySol
      ({x : EuclideanSpace ℝ (Fin 2) |
          ∀ _ : Fin 0, inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x ≤ 0} ∩
        ⋂ k : Fin 3, {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (a k) x ≤ b k}) F xStar ∧
    (∃ I₁ : Finset (Fin 3), I₁.card ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      GameTheory.IsVariationalInequalitySol
        ({x : EuclideanSpace ℝ (Fin 2) |
            ∀ _ : Fin 0, inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x ≤ 0} ∩
          ⋂ k ∈ I₁, {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (a k) x ≤ b k}) F xStar) ∧
    (∀ k : Fin 3, ¬ GameTheory.IsVariationalInequalitySol
      ({x : EuclideanSpace ℝ (Fin 2) |
          ∀ _ : Fin 0, inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x ≤ 0} ∩
        ⋂ j ∈ ({k} : Finset (Fin 3)),
          {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (a j) x ≤ b j}) F xStar) := by
  intro a b F xStar
  have hxStar : ∀ k : Fin 3, inner ℝ (a k) xStar ≤ b k := fun k ↦ by
    fin_cases k <;> rw [inner_fin2] <;> simp [a, b, xStar]; norm_num
  have hsol : GameTheory.IsVariationalInequalitySol
      ({x : EuclideanSpace ℝ (Fin 2) |
          ∀ _ : Fin 0, inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x ≤ 0} ∩
        ⋂ k : Fin 3, {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (a k) x ≤ b k}) F xStar := by
    refine ⟨⟨fun r ↦ Fin.elim0 r, Set.mem_iInter.mpr hxStar⟩, fun y hy ↦ ?_⟩
    have hy0 := Set.mem_iInter.mp hy.2 0; have hy1 := Set.mem_iInter.mp hy.2 1
    rw [Set.mem_ofPred_eq, inner_fin2] at hy0 hy1
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp] at hy0 hy1
    have hinner : inner ℝ (F xStar) (y - xStar) = (-2) * (y 0 - 1) + (-1) * (y 1 - 1) := by
      rw [inner_fin2]; simp [F, xStar]; ring
    rw [hinner]; linarith
  refine ⟨hsol, exists_card_le_finrank_isVariationalInequalitySol _ _ a b hsol, fun k hbad ↦ ?_⟩
  have test_pt : ∀ (j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)),
      inner ℝ (a j) y ≤ b j → inner ℝ (F xStar) (y - xStar) < 0 →
      ¬ GameTheory.IsVariationalInequalitySol
        ({x : EuclideanSpace ℝ (Fin 2) |
            ∀ _ : Fin 0, inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x ≤ 0} ∩
          ⋂ i ∈ ({j} : Finset (Fin 3)),
            {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (a i) x ≤ b i}) F xStar :=
    fun j y hj hneg h ↦ by
      have hym : y ∈ ({x : EuclideanSpace ℝ (Fin 2) |
          ∀ _ : Fin 0, inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x ≤ 0} ∩
          ⋂ i ∈ ({j} : Finset (Fin 3)), {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (a i) x ≤ b i}) :=
        ⟨fun r ↦ Fin.elim0 r, Set.mem_iInter₂.mpr fun i hi ↦ by
          obtain rfl := Finset.mem_singleton.mp hi; exact hj⟩
      linarith [h.inner_nonneg hym]
  fin_cases k
  · exact test_pt 0 (WithLp.toLp 2 ![1, 2]) (by rw [inner_fin2]; simp [a, b])
      (by rw [inner_fin2]; simp [F, xStar]; norm_num) hbad
  · exact test_pt 1 (WithLp.toLp 2 ![2, 1]) (by rw [inner_fin2]; simp [a, b])
      (by rw [inner_fin2]; simp [F, xStar]; norm_num) hbad
  · exact test_pt 2 (WithLp.toLp 2 ![2, 0]) (by rw [inner_fin2]; simp [a, b])
      (by rw [inner_fin2]; simp [F, xStar]; norm_num) hbad

/-- **Concrete 3-constraint aggregative VI witness on `EuclideanSpace ℝ (Fin 2)`**:
with `X = {x | 0 ≤ x₁}`, `L x = (x₀ + x₁) / 2`, and three scenario constraints factoring through `L`
(`a' = ![2, 4, -2]`, `b = ![1, 2, 0]`), `xStar = (1, 0)` solves `VI(X ∩ ⋂ k, C k, F)` for
`F x = (-2, -1)` and `exists_card_le_finrank_aggregative_isVariationalInequalitySol` compresses
to `I₁.card ≤ 1 = Module.finrank ℝ ℝ < 2`, while `I₁ = ∅` fails. -/
theorem exists_three_constraint_aggregative_vi_reduction_fin2 :
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
       (1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1)
    let c : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, -1]]
    let d : Fin 1 → ℝ := ![0]
    let a' : Fin 3 → ℝ := ![2, 4, -2]
    let b : Fin 3 → ℝ := ![1, 2, 0]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![-2, -1]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    GameTheory.IsVariationalInequalitySol
      ({x : EuclideanSpace ℝ (Fin 2) | ∀ r : Fin 1, inner ℝ (c r) x ≤ d r} ∩
        ⋂ k : Fin 3, {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (a' k) (L x) ≤ b k}) F xStar ∧
    (∃ I₁ : Finset (Fin 3), I₁.card ≤ Module.finrank ℝ ℝ ∧
      GameTheory.IsVariationalInequalitySol
        ({x : EuclideanSpace ℝ (Fin 2) | ∀ r : Fin 1, inner ℝ (c r) x ≤ d r} ∩
          ⋂ k ∈ I₁, {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (a' k) (L x) ≤ b k}) F xStar) ∧
    (¬ GameTheory.IsVariationalInequalitySol
      ({x : EuclideanSpace ℝ (Fin 2) | ∀ r : Fin 1, inner ℝ (c r) x ≤ d r} ∩
        ⋂ k ∈ (∅ : Finset (Fin 3)),
          {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (a' k) (L x) ≤ b k}) F xStar) := by
  intro L c d a' b F xStar
  have hL_apply : ∀ x : EuclideanSpace ℝ (Fin 2), L x = (1 / 2 : ℝ) * (x 0 + x 1) := fun x ↦ by
    change ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) x +
        ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) x = _
    rw [smul_apply, smul_apply, EuclideanSpace.coe_proj, EuclideanSpace.coe_proj,
      smul_eq_mul, smul_eq_mul]; ring
  have hsol : GameTheory.IsVariationalInequalitySol
      ({x : EuclideanSpace ℝ (Fin 2) | ∀ r : Fin 1, inner ℝ (c r) x ≤ d r} ∩
        ⋂ k : Fin 3, {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (a' k) (L x) ≤ b k}) F xStar := by
    refine ⟨⟨fun r ↦ ?_, Set.mem_iInter.mpr fun k ↦ ?_⟩, fun y hy ↦ ?_⟩
    · fin_cases r; rw [inner_fin2]; simp [c, d, xStar]
    · fin_cases k <;> simp [a', b, xStar, hL_apply]; norm_num
    · have hyX := hy.1 0; have hy0 := Set.mem_iInter.mp hy.2 0
      rw [inner_fin2] at hyX
      simp only [c, d, Matrix.cons_val_zero, WithLp.ofLp_toLp, Matrix.cons_val_one] at hyX
      simp only [Set.mem_ofPred_eq, a', b, Matrix.cons_val_zero, hL_apply, RCLike.inner_apply,
        conj_trivial] at hy0
      have hinner : inner ℝ (F xStar) (y - xStar) = (-2) * (y 0 - 1) + (-1) * (y 1 - 0) := by
        rw [inner_fin2]; simp [F, xStar]
      rw [hinner]; linarith
  refine ⟨hsol, exists_card_le_finrank_aggregative_isVariationalInequalitySol L c d a' b hsol,
    fun hbad ↦ ?_⟩
  have hy : WithLp.toLp 2 ![2, 0] ∈
      ({x : EuclideanSpace ℝ (Fin 2) | ∀ r : Fin 1, inner ℝ (c r) x ≤ d r} ∩
        ⋂ k ∈ (∅ : Finset (Fin 3)),
          {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (a' k) (L x) ≤ b k}) := by
    refine ⟨fun r ↦ ?_, Set.mem_iInter₂.mpr fun k hk ↦ (Finset.notMem_empty k hk).elim⟩
    fin_cases r; rw [inner_fin2]; simp [c, d]
  have hvi := hbad.inner_nonneg hy; rw [inner_fin2] at hvi; simp [F, xStar] at hvi; norm_num at hvi

end Witnesses

end PaperLib.ScenarioTheory
