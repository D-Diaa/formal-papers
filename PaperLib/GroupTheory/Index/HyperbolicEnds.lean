module

public import PaperLib.GroupTheory.GeometricGroupTheory.VirtuallyFree
public import PaperLib.GroupTheory.Index.FiniteIndexRigidity
public import PaperLib.GroupTheory.Index.SubgroupQuasiIsometry

import PaperLib.GroupTheory.GeometricGroupTheory.GraphBicombing
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Finite Presentability of Hyperbolic Groups, Hopf's Two-Ended Theorem, and Multi-Ended Bounds

This module proves under standard Lean axioms:
1. **Bounded-relator finite presentability of word-hyperbolic groups**: every Gromov
   word-hyperbolic group (`TauCeti.IsWordHyperbolicGroup G`, and in particular every
   `Group.IsNonElementaryWordHyperbolic G`) is finitely presented (`Group.IsFinitelyPresented G`),
   proved via Gromov's four-point shortcut inequality on closed walks in `SimpleGraph.rightCayley`
   together with `Group.isFinitelyPresented_of_closedWalk_words`.
2. **Invariance of `Group.pairEndCount` and free-group end lower bounds**: invariance of
   `Group.pairEndCount · ⊥` under group isomorphisms (`MulEquiv.pairEndCount_bot_eq`) and
   finite-index subgroups (`Group.pairEndCount_subgroup_bot_eq`), and the sharp lower bound
   `(2 * d : ℕ∞) ≤ Group.pairEndCount (FreeGroup (Fin d)) ⊥` for all `d : ℕ` (yielding
   `3 ≤ Group.pairEndCount (FreeGroup (Fin d)) ⊥` and `Group.IsNonElementaryWordHyperbolic`
   for `2 ≤ d`, and `¬ Group.IsOneEnded (FreeGroup (Fin d))` for all `d : ℕ`).
3. **Hopf's two-ended theorem and three-end lower bound for multi-ended non-elementary hyperbolic
   groups**: every group `G` with `Group.pairEndCount G ⊥ = 2` contains an infinite cyclic subgroup
   of finite index (`Group.exists_finiteIndex_isCyclic_of_pairEndCount_eq_two`) and is virtually
   free (`Group.isVirtuallyFree_of_pairEndCount_eq_two`); consequently, every multi-ended
   non-elementary word-hyperbolic group satisfies `3 ≤ Group.pairEndCount G ⊥`
   (`Group.three_le_pairEndCount_of_isNonElementaryWordHyperbolic_of_not_isOneEnded`).

## Main declarations

- `TauCeti.IsWordHyperbolicGroup.isFinitelyPresented`,
  `Group.IsNonElementaryWordHyperbolic.isFinitelyPresented`.
- `MulEquiv.pairEndCount_bot_eq`, `Group.pairEndCount_subgroup_bot_eq`,
  `FreeGroup.two_mul_le_pairEndCount_fin`, `FreeGroup.three_le_pairEndCount_fin`,
  `FreeGroup.not_isOneEnded_fin`, `Group.isNonElementaryWordHyperbolic_freeGroup_fin`.
- `Group.exists_finiteIndex_isCyclic_of_pairEndCount_eq_two`,
  `Group.isVirtuallyFree_of_pairEndCount_eq_two`,
  `Group.three_le_pairEndCount_of_isNonElementaryWordHyperbolic_of_not_isOneEnded`.
-/

@[expose] public section

open scoped ENNReal Pointwise

/-! ### 1. Bounded-Relator Finite Presentability of Word-Hyperbolic Groups -/

section HyperbolicFinitelyPresented

private lemma finite_setOf_length_eq {α : Type*} [Finite α] :
    ∀ n : ℕ, { L : List α | L.length = n }.Finite
  | 0 => (Set.finite_singleton ([] : List α)).subset fun L hL ↦
      Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero hL)
  | n + 1 => by
    have ih := finite_setOf_length_eq (α := α) n
    have huniv : (Set.univ : Set α).Finite := Set.finite_univ
    refine ((huniv.prod ih).image fun p : α × List α ↦ p.1 :: p.2).subset ?_
    rintro (_ | ⟨a, L⟩) hlen
    · cases hlen
    · exact ⟨(a, L), ⟨Set.mem_univ a, Nat.succ.inj hlen⟩, rfl⟩

private lemma finite_setOf_length_le {α : Type*} [Finite α] (R : ℕ) :
    { L : List α | L.length ≤ R }.Finite := by
  refine ((Finset.range (R + 1)).finite_toSet.biUnion fun n _ ↦ finite_setOf_length_eq n).subset ?_
  intro L hL
  exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hL))) rfl

section RightCayleyWalkAlgebra

variable {G : Type*} [Group G] {S : Set G}

private lemma rightCayleyWalkLabels_append (hSymm : S⁻¹ = S) {u v w : G}
    (p₁ : (SimpleGraph.rightCayley S).Walk u v) (p₂ : (SimpleGraph.rightCayley S).Walk v w) :
    SimpleGraph.rightCayleyWalkLabels hSymm (p₁.append p₂) =
      SimpleGraph.rightCayleyWalkLabels hSymm p₁ ++
        SimpleGraph.rightCayleyWalkLabels hSymm p₂ := by
  induction p₁ with
  | nil => simp
  | cons hadj q ih =>
    rw [SimpleGraph.Walk.cons_append, SimpleGraph.rightCayleyWalkLabels_cons,
      SimpleGraph.rightCayleyWalkLabels_cons, ih, List.cons_append]

private lemma rightCayleyWalkWord_append (hSymm : S⁻¹ = S) {u v w : G}
    (p₁ : (SimpleGraph.rightCayley S).Walk u v) (p₂ : (SimpleGraph.rightCayley S).Walk v w) :
    SimpleGraph.rightCayleyWalkWord hSymm (p₁.append p₂) =
      SimpleGraph.rightCayleyWalkWord hSymm p₂ * SimpleGraph.rightCayleyWalkWord hSymm p₁ := by
  rw [SimpleGraph.rightCayleyWalkWord_def, rightCayleyWalkLabels_append,
    FreeGroup.wordOfList_append, ← SimpleGraph.rightCayleyWalkWord_def,
    ← SimpleGraph.rightCayleyWalkWord_def]

private lemma rightCayleyWalkWord_copy (hSymm : S⁻¹ = S) {u v u' v' : G}
    (p : (SimpleGraph.rightCayley S).Walk u v) (hu : u = u') (hv : v = v') :
    SimpleGraph.rightCayleyWalkWord hSymm (p.copy hu hv) =
      SimpleGraph.rightCayleyWalkWord hSymm p := by
  subst hu hv; rfl

private lemma rightCayleyWalkLabels_length (hSymm : S⁻¹ = S) {u v : G}
    (p : (SimpleGraph.rightCayley S).Walk u v) :
    (SimpleGraph.rightCayleyWalkLabels hSymm p).length = p.length := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

private def boundedLoopRelators (hSymm : S⁻¹ = S) (R : ℕ) : Set (FreeGroup S) :=
  { w : FreeGroup S | ∃ c : (SimpleGraph.rightCayley S).Walk 1 1,
      c.length ≤ R ∧ SimpleGraph.rightCayleyWalkWord hSymm c = w }

private lemma finite_boundedLoopRelators (hFin : S.Finite) (hSymm : S⁻¹ = S) (R : ℕ) :
    (boundedLoopRelators hSymm R).Finite := by
  let _ : Finite S := hFin.to_subtype
  refine ((finite_setOf_length_le (α := S) R).image FreeGroup.wordOfList).subset ?_
  rintro w ⟨c, hc, rfl⟩
  refine ⟨SimpleGraph.rightCayleyWalkLabels hSymm c, ?_,
    (SimpleGraph.rightCayleyWalkWord_def hSymm c).symm⟩
  change (SimpleGraph.rightCayleyWalkLabels hSymm c).length ≤ R
  rwa [rightCayleyWalkLabels_length]

private lemma boundedLoopRelators_mem_of_closedWalk_le (hSymm : S⁻¹ = S) {R : ℕ} {a : G}
    (c : (SimpleGraph.rightCayley S).Walk a a) (hc : c.length ≤ R) :
    SimpleGraph.rightCayleyWalkWord hSymm c ∈
      Subgroup.normalClosure (boundedLoopRelators hSymm R) := by
  have ha1 : (SimpleGraph.rightCayleyMulRightIso S a⁻¹).toHom a = 1 := mul_inv_cancel a
  refine Subgroup.subset_normalClosure
    ⟨(c.map (SimpleGraph.rightCayleyMulRightIso S a⁻¹).toHom).copy ha1 ha1, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
    exact hc
  · rw [rightCayleyWalkWord_copy, SimpleGraph.rightCayleyWalkWord_def,
      SimpleGraph.rightCayleyWalkLabels_map_mulRight, ← SimpleGraph.rightCayleyWalkWord_def]

private lemma rightCayleyWalkWord_reverse_mul_mem (hSymm : S⁻¹ = S) {R : ℕ} (hR : 2 ≤ R)
    {u v : G} (q : (SimpleGraph.rightCayley S).Walk u v) :
    SimpleGraph.rightCayleyWalkWord hSymm q.reverse *
      SimpleGraph.rightCayleyWalkWord hSymm q ∈
        Subgroup.normalClosure (boundedLoopRelators hSymm R) := by
  induction q with
  | nil =>
    rw [SimpleGraph.Walk.reverse_nil, SimpleGraph.rightCayleyWalkWord_nil, mul_one]
    exact Subgroup.one_mem _
  | @cons a w b hadj q' ih =>
    let e : (SimpleGraph.rightCayley S).Walk a w := .cons hadj .nil
    have hq_eq : SimpleGraph.Walk.cons hadj q' = e.append q' := rfl
    rw [hq_eq, SimpleGraph.Walk.reverse_append, rightCayleyWalkWord_append,
      rightCayleyWalkWord_append]
    let N := Subgroup.normalClosure (boundedLoopRelators hSymm R)
    let we := SimpleGraph.rightCayleyWalkWord hSymm e
    let wer := SimpleGraph.rightCayleyWalkWord hSymm e.reverse
    let wq := SimpleGraph.rightCayleyWalkWord hSymm q'
    let wqr := SimpleGraph.rightCayleyWalkWord hSymm q'.reverse
    have hcalc : (wer * wqr) * (wq * we) = (wer * (wqr * wq) * wer⁻¹) * (wer * we) := by group
    rw [hcalc]
    refine Subgroup.mul_mem _ ((inferInstance : N.Normal).conj_mem (wqr * wq) ih wer) ?_
    have he_loop : wer * we = SimpleGraph.rightCayleyWalkWord hSymm (e.append e.reverse) :=
      (rightCayleyWalkWord_append hSymm e e.reverse).symm
    rw [he_loop]
    exact boundedLoopRelators_mem_of_closedWalk_le hSymm (e.append e.reverse) (by simp [e]; omega)

private lemma rightCayleyWalkWord_mem_of_subwalk_replace (hSymm : S⁻¹ = S) {R : ℕ} (hR : 2 ≤ R)
    {a b : G} (α : (SimpleGraph.rightCayley S).Walk 1 a)
    (β q : (SimpleGraph.rightCayley S).Walk a b)
    (γ : (SimpleGraph.rightCayley S).Walk b 1)
    (hloop : β.length + q.length ≤ R)
    (hq_mem : SimpleGraph.rightCayleyWalkWord hSymm ((α.append q).append γ) ∈
      Subgroup.normalClosure (boundedLoopRelators hSymm R)) :
    SimpleGraph.rightCayleyWalkWord hSymm ((α.append β).append γ) ∈
      Subgroup.normalClosure (boundedLoopRelators hSymm R) := by
  let N := Subgroup.normalClosure (boundedLoopRelators hSymm R)
  let wα := SimpleGraph.rightCayleyWalkWord hSymm α
  let wβ := SimpleGraph.rightCayleyWalkWord hSymm β
  let wq := SimpleGraph.rightCayleyWalkWord hSymm q
  let wqr := SimpleGraph.rightCayleyWalkWord hSymm q.reverse
  let wγ := SimpleGraph.rightCayleyWalkWord hSymm γ
  have hp_word : SimpleGraph.rightCayleyWalkWord hSymm ((α.append β).append γ) =
      wγ * wβ * wα := by
    rw [rightCayleyWalkWord_append, rightCayleyWalkWord_append, ← mul_assoc]
  have hp'_word : SimpleGraph.rightCayleyWalkWord hSymm ((α.append q).append γ) =
      wγ * wq * wα := by
    rw [rightCayleyWalkWord_append, rightCayleyWalkWord_append, ← mul_assoc]
  have hqr_wq : wqr * wq ∈ N := rightCayleyWalkWord_reverse_mul_mem hSymm hR q
  have hqr_wβ : wqr * wβ ∈ N := by
    have heq : wqr * wβ = SimpleGraph.rightCayleyWalkWord hSymm (β.append q.reverse) :=
      (rightCayleyWalkWord_append hSymm β q.reverse).symm
    rw [heq]
    exact boundedLoopRelators_mem_of_closedWalk_le hSymm (β.append q.reverse)
      (by rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; exact hloop)
  have hwq_inv_wβ : wq⁻¹ * wβ ∈ N := by
    have hcalc : wq⁻¹ * wβ = (wqr * wq)⁻¹ * (wqr * wβ) := by group
    rw [hcalc]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hqr_wq) hqr_wβ
  have hconj : wα⁻¹ * (wq⁻¹ * wβ) * wα ∈ N := by
    have hc := (inferInstance : N.Normal).conj_mem (wq⁻¹ * wβ) hwq_inv_wβ wα⁻¹
    rwa [inv_inv] at hc
  have hprod : wγ * wβ * wα = (wγ * wq * wα) * (wα⁻¹ * (wq⁻¹ * wβ) * wα) := by group
  rw [hp_word, hprod]
  exact Subgroup.mul_mem _ (hp'_word ▸ hq_mem) hconj

private lemma walk_dist_getVert_eq {V : Type*} {X : SimpleGraph V} (hconn : X.Connected)
    {x y : V} {p : X.Walk x y} (hp : p.length = X.dist x y) {i : ℕ} (hi : i ≤ p.length) :
    X.dist x (p.getVert i) = i ∧ X.dist (p.getVert i) y = p.length - i := by
  have h1 : X.dist x (p.getVert i) ≤ i :=
    (SimpleGraph.dist_le (p.take i)).trans
      (by rw [SimpleGraph.Walk.take_length]; exact min_le_left _ _)
  have h2 : X.dist (p.getVert i) y ≤ p.length - i :=
    (SimpleGraph.dist_le (p.drop i)).trans (by rw [SimpleGraph.Walk.drop_length])
  have htri := hconn.dist_triangle (u := x) (v := p.getVert i) (w := y)
  omega

private lemma walk_split_three {V : Type*} {X : SimpleGraph V} {u v : V} (p : X.Walk u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ (α : X.Walk u (p.getVert i)) (β : X.Walk (p.getVert i) (p.getVert j))
      (γ : X.Walk (p.getVert j) v),
      p = (α.append β).append γ ∧ α.length = i ∧ β.length = j - i ∧ γ.length = p.length - j := by
  let α : X.Walk u (p.getVert i) := p.take i
  let r : X.Walk (p.getVert i) v := p.drop i
  have hget : r.getVert (j - i) = p.getVert j := by
    rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hij]
  let β : X.Walk (p.getVert i) (p.getVert j) := (r.take (j - i)).copy rfl hget
  let γ : X.Walk (p.getVert j) v := (r.drop (j - i)).copy hget rfl
  have hr_eq : β.append γ = r := by
    apply SimpleGraph.Walk.ext_support
    have hcopy : (β.append γ).support = ((r.take (j - i)).append (r.drop (j - i))).support := by
      simp [β, γ]
    rw [hcopy, SimpleGraph.Walk.append_take_drop_eq]
  have hp_eq : p = (α.append β).append γ := by
    apply SimpleGraph.Walk.ext_support
    rw [← SimpleGraph.Walk.append_assoc, hr_eq, SimpleGraph.Walk.append_take_drop_eq]
  have hα : α.length = i := by
    rw [SimpleGraph.Walk.take_length, min_eq_left (hij.trans hj)]
  have hβ : β.length = j - i := by
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.drop_length, min_eq_left (by omega)]
  have hγ : γ.length = p.length - j := by
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length,
      SimpleGraph.Walk.drop_length]; omega
  exact ⟨α, β, γ, hp_eq, hα, hβ, hγ⟩

private noncomputable def rightCayleyWithGraphDistEquivWordMetric
    (hS : Group.IsFiniteSymmGenSet S) :
    let _ : Fact (SimpleGraph.rightCayley S).Connected :=
      ⟨SimpleGraph.connected_rightCayley ⟨hS.inv_eq_self, hS.closure_eq_top⟩⟩
    let _ : MetricSpace G := hS.wordMetricSpace
    (SimpleGraph.rightCayley S).WithGraphDist ≃ᵢ G :=
  let hSymmGen : Group.IsSymmetricGeneratingSet S := ⟨hS.inv_eq_self, hS.closure_eq_top⟩
  let _ : Fact (SimpleGraph.rightCayley S).Connected :=
    ⟨SimpleGraph.connected_rightCayley hSymmGen⟩
  let _ : MetricSpace G := hS.wordMetricSpace
  { toFun := fun x ↦ x.toVert⁻¹
    invFun := fun g ↦ .ofVert g⁻¹
    left_inv := fun x ↦ by ext; simp
    right_inv := fun g ↦ inv_inv g
    isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
      rw [hS.wordMetricSpace_dist, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def,
        SimpleGraph.dist_rightCayley_eq_wordLength hSymmGen]
      congr 1
      rw [Group.cayleyWordDist_def, inv_inv,
        ← hS.cayleyWordLength_inv (x.toVert * y.toVert⁻¹), mul_inv_rev, inv_inv,
        Group.cayleyWordLength_eq_wordLength hS.one_mem hS.inv_eq_self] }

private lemma dist_apex_shortcut_lt {S : Set G} (_hS : Group.IsFiniteSymmGenSet S) {δ : ℝ}
    [Fact (SimpleGraph.rightCayley S).Connected]
    (hδ : Metric.IsGromovHyperbolicWith δ (SimpleGraph.rightCayley S).WithGraphDist)
    {D : ℕ} {x y w : G} (h1x : (SimpleGraph.rightCayley S).dist 1 x = D)
    (h1y : (SimpleGraph.rightCayley S).dist 1 y = D - (⌊2 * δ⌋₊ + 1))
    (hyx : (SimpleGraph.rightCayley S).dist y x = ⌊2 * δ⌋₊ + 1)
    (hK_le_D : ⌊2 * δ⌋₊ + 1 ≤ D)
    (h1w : (SimpleGraph.rightCayley S).dist 1 w ≤ D)
    (hwx : (SimpleGraph.rightCayley S).dist w x ≤ 2 * (⌊2 * δ⌋₊ + 1)) :
    (SimpleGraph.rightCayley S).dist w y < 2 * (⌊2 * δ⌋₊ + 1) := by
  let X := SimpleGraph.rightCayley S
  let K : ℕ := ⌊2 * δ⌋₊ + 1
  have hK_gt : 2 * δ < (K : ℝ) := by
    have := Nat.lt_floor_add_one (2 * δ); push_cast [K]; exact this
  have hfp := hδ.dist_add_dist_le (.ofVert w) (.ofVert y) (.ofVert (1 : G)) (.ofVert x)
  simp only [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at hfp
  change (X.dist w y : ℝ) + (X.dist 1 x : ℝ) ≤
    max ((X.dist w 1 : ℝ) + (X.dist y x : ℝ)) ((X.dist w x : ℝ) + (X.dist y 1 : ℝ)) + 2 * δ at hfp
  have hw1 : X.dist w 1 = X.dist 1 w := SimpleGraph.dist_comm
  have hy1 : X.dist y 1 = X.dist 1 y := SimpleGraph.dist_comm
  have hsub_cast : ((D - K : ℕ) : ℝ) = (D : ℝ) - (K : ℝ) := Nat.cast_sub hK_le_D
  rw [hw1, hy1, h1x, h1y, hyx, hsub_cast] at hfp
  have h1w_r : (X.dist 1 w : ℝ) ≤ D := mod_cast h1w
  have hwx_r : (X.dist w x : ℝ) ≤ 2 * (K : ℝ) := mod_cast hwx
  have hlt_real : ((X.dist w y : ℕ) : ℝ) < ((2 * (⌊2 * δ⌋₊ + 1) : ℕ) : ℝ) := by
    dsimp only [K] at hK_gt hwx_r hfp
    rcases le_max_iff.mp (sub_le_iff_le_add.mpr hfp) with h | h <;> push_cast at * <;> linarith
  exact Nat.cast_lt.mp hlt_real

private lemma closedWalk_mem_normalClosure_boundedLoopRelators {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) {δ : ℝ}
    [hconn : Fact (SimpleGraph.rightCayley S).Connected]
    (hδ : Metric.IsGromovHyperbolicWith δ (SimpleGraph.rightCayley S).WithGraphDist) :
    ∀ (n : ℕ) (p : (SimpleGraph.rightCayley S).Walk 1 1), p.length ≤ n →
      SimpleGraph.rightCayleyWalkWord hS.inv_eq_self p ∈
        Subgroup.normalClosure (boundedLoopRelators hS.inv_eq_self (8 * (⌊2 * δ⌋₊ + 1))) := by
  let X := SimpleGraph.rightCayley S
  let K : ℕ := ⌊2 * δ⌋₊ + 1
  let R : ℕ := 8 * K
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hR2 : 2 ≤ R := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp_le
    by_cases hpR : p.length ≤ R
    · exact Subgroup.subset_normalClosure ⟨p, hpR, rfl⟩
    · push Not at hpR
      have hne : (Finset.range (p.length + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      let D : ℕ := (Finset.range (p.length + 1)).sup fun k ↦ X.dist 1 (p.getVert k)
      obtain ⟨m, hm_mem, hmD⟩ :=
        Finset.exists_mem_eq_sup (Finset.range (p.length + 1)) hne fun k ↦ X.dist 1 (p.getVert k)
      have hm_le : m ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
      have hD_bound : ∀ k ≤ p.length, X.dist 1 (p.getVert k) ≤ D := fun k hk ↦
        Finset.le_sup (f := fun j ↦ X.dist 1 (p.getVert j))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      by_cases hD_small : D < 2 * K
      · have hj_le : 2 * K ≤ p.length := by omega
        obtain ⟨α, β, γ, hp_eq, hα, hβ, hγ⟩ := walk_split_three p (Nat.zero_le (2 * K)) hj_le
        have h1b : X.dist 1 (p.getVert (2 * K)) < 2 * K :=
          (hD_bound (2 * K) hj_le).trans_lt hD_small
        obtain ⟨q, hq_len⟩ := hconn.out.exists_walk_length_eq_dist 1 (p.getVert (2 * K))
        let q' : X.Walk (p.getVert 0) (p.getVert (2 * K)) := q.copy p.getVert_zero.symm rfl
        have hq'_len : q'.length < 2 * K := by
          rw [SimpleGraph.Walk.length_copy, hq_len]; exact h1b
        let p' : X.Walk 1 1 := (α.append q').append γ
        have hp'_lt : p'.length < n := by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append, hα, hγ]; omega
        rw [hp_eq]
        exact rightCayleyWalkWord_mem_of_subwalk_replace hS.inv_eq_self hR2 α β q' γ
          (by omega) (ih p'.length hp'_lt p' le_rfl)
      · push Not at hD_small
        let x : G := p.getVert m
        have h1x : X.dist 1 x = D := hmD.symm
        have hm_low : 2 * K ≤ m := by
          have htake : X.dist 1 x ≤ (p.take m).length := SimpleGraph.dist_le (p.take m)
          rw [SimpleGraph.Walk.take_length, min_eq_left hm_le, h1x] at htake
          omega
        have hm_high : m + 2 * K ≤ p.length := by
          have hdrop : X.dist x 1 ≤ (p.drop m).length := SimpleGraph.dist_le (p.drop m)
          rw [SimpleGraph.Walk.drop_length, SimpleGraph.dist_comm, h1x] at hdrop
          omega
        let i : ℕ := m - 2 * K
        let j : ℕ := m + 2 * K
        obtain ⟨α, β, γ, hp_eq, hα, hβ, hγ⟩ := walk_split_three p (show i ≤ j by omega) hm_high
        let u : G := p.getVert i
        let v : G := p.getVert j
        have hux : X.dist u x ≤ 2 * K := by
          have hget : (p.drop i).getVert (2 * K) = x := by
            rw [SimpleGraph.Walk.drop_getVert, show i + 2 * K = m by omega]
          refine (SimpleGraph.dist_le (((p.drop i).take (2 * K)).copy rfl hget)).trans ?_
          rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length]
          exact min_le_left _ _
        have hxv : X.dist x v ≤ 2 * K := by
          have hget : (p.drop m).getVert (2 * K) = v := SimpleGraph.Walk.drop_getVert p m (2 * K)
          refine (SimpleGraph.dist_le (((p.drop m).take (2 * K)).copy rfl hget)).trans ?_
          rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length]
          exact min_le_left _ _
        obtain ⟨g, hg_len⟩ := hconn.out.exists_walk_length_eq_dist 1 x
        have hK_le_D : K ≤ D := by omega
        let y : G := g.getVert (D - K)
        have hy_dist := walk_dist_getVert_eq hconn.out hg_len (i := D - K)
          (by rw [hg_len, h1x]; omega)
        have h1y : X.dist 1 y = D - K := hy_dist.1
        have hyx : X.dist y x = K := by rw [hy_dist.2, hg_len, h1x]; omega
        have huy : X.dist u y < 2 * K :=
          dist_apex_shortcut_lt hS hδ h1x h1y hyx hK_le_D (hD_bound i (by omega)) hux
        have hvy : X.dist v y < 2 * K :=
          dist_apex_shortcut_lt hS hδ h1x h1y hyx hK_le_D (hD_bound j hm_high)
            (by rwa [SimpleGraph.dist_comm])
        have huv : X.dist u v < 4 * K := by
          have hy_v : X.dist y v < 2 * K := SimpleGraph.dist_comm (u := y) (v := v) ▸ hvy
          have htri : X.dist u v ≤ X.dist u y + X.dist y v :=
            hconn.out.dist_triangle (u := u) (v := y) (w := v)
          omega
        obtain ⟨q, hq_len⟩ := hconn.out.exists_walk_length_eq_dist u v
        have hq_lt : q.length < 4 * K := hq_len ▸ huv
        have hβ_eq : β.length = 4 * K := by rw [hβ]; omega
        let p' : X.Walk 1 1 := (α.append q).append γ
        have hp'_lt : p'.length < n := by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append, hα, hγ]; omega
        rw [hp_eq]
        exact rightCayleyWalkWord_mem_of_subwalk_replace hS.inv_eq_self hR2 α β q γ
          (by omega) (ih p'.length hp'_lt p' le_rfl)

end RightCayleyWalkAlgebra

/-- **Finite presentability of word-hyperbolic groups** (Gromov 1987): every word-hyperbolic
group `G` (`TauCeti.IsWordHyperbolicGroup G`) is finitely presented (`Group.IsFinitelyPresented G`).
-/
theorem TauCeti.IsWordHyperbolicGroup.isFinitelyPresented {G : Type*} [Group G]
    (hG : TauCeti.IsWordHyperbolicGroup G) : Group.IsFinitelyPresented G := by
  obtain ⟨_, S, hS, hhyp⟩ := (TauCeti.isWordHyperbolicGroup_iff G).mp hG
  have hSymmGen : Group.IsSymmetricGeneratingSet S := ⟨hS.inv_eq_self, hS.closure_eq_top⟩
  let _ : Fact (SimpleGraph.rightCayley S).Connected :=
    ⟨SimpleGraph.connected_rightCayley hSymmGen⟩
  let _ : MetricSpace G := hS.wordMetricSpace
  have hhypX : Metric.IsGromovHyperbolic (SimpleGraph.rightCayley S).WithGraphDist :=
    (rightCayleyWithGraphDistEquivWordMetric hS).isGromovHyperbolic_iff.mpr hhyp
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith
    (X := (SimpleGraph.rightCayley S).WithGraphDist)
  let R : ℕ := 8 * (⌊2 * δ⌋₊ + 1)
  refine Group.isFinitelyPresented_of_closedWalk_words hSymmGen hS.finite
    (W := boundedLoopRelators hS.inv_eq_self R)
    (finite_boundedLoopRelators hS.finite hS.inv_eq_self R) ?_ ?_
  · rintro w ⟨c, -, rfl⟩
    rw [SimpleGraph.lift_rightCayleyWalkWord hS.inv_eq_self c, mul_inv_cancel]
  · intro p
    exact closedWalk_mem_normalClosure_boundedLoopRelators hS hδ p.length p le_rfl

/-- Every non-elementary word-hyperbolic group `G` (`Group.IsNonElementaryWordHyperbolic G`) is
finitely presented (`Group.IsFinitelyPresented G`). -/
theorem Group.IsNonElementaryWordHyperbolic.isFinitelyPresented {G : Type*} [Group G]
    (hG : Group.IsNonElementaryWordHyperbolic G) : Group.IsFinitelyPresented G :=
  hG.isWordHyperbolicGroup.isFinitelyPresented

end HyperbolicFinitelyPresented

/-! ### 2. Pair End-Count Invariance and Free-Group End Lower Bounds -/

section PairEndCountInvarianceAndFree

/-- Group isomorphisms preserve `Group.pairEndCount · ⊥`. -/
theorem MulEquiv.pairEndCount_bot_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.pairEndCount G₁ ⊥ = Group.pairEndCount G₂ ⊥ := by
  by_cases hfg : Group.FG G₁
  · obtain ⟨S, hGen, hFin⟩ := Group.fg_iff.mp hfg
    have hFin₂ : (e '' S).Finite := hFin.image e
    have hGen₂ : Subgroup.closure (e '' S) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : e.symm y ∈ Subgroup.closure S := hGen ▸ Subgroup.mem_top _
      rw [← e.apply_symm_apply y]
      exact Subgroup.closure_induction (fun s hs ↦ Subgroup.subset_closure ⟨s, hs, rfl⟩)
        (by rw [map_one]; exact one_mem _)
        (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb)
        (fun _ _ ha ↦ by rw [map_inv]; exact inv_mem ha) hy
    rw [Group.pairEndCount_eq_endCount_cosetSchreier ⊥ hFin hGen,
      Group.pairEndCount_eq_endCount_cosetSchreier ⊥ hFin₂ hGen₂,
      (SimpleGraph.cosetSchreierBotIsoRightCayley S).endCount_eq,
      (SimpleGraph.cosetSchreierBotIsoRightCayley (e '' S)).endCount_eq,
      (e.rightCayleyIso S).endCount_eq]
  · have hnot₂ : ¬ Group.FG G₂ := fun hfg₂ ↦ by
      let _ : Group.FG G₂ := hfg₂
      exact hfg (Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective)
    rw [Group.pairEndCount_eq_zero_of_not_fg ⊥ hfg,
      Group.pairEndCount_eq_zero_of_not_fg ⊥ hnot₂]

namespace Group

/-- Passing to a finite-index subgroup `H ≤ G` preserves `Group.pairEndCount · ⊥`. -/
theorem pairEndCount_subgroup_bot_eq {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    pairEndCount H ⊥ = pairEndCount G ⊥ := by
  by_cases hfg : Group.FG G
  · have hfgH : Group.FG H := (fg_iff_of_finiteIndex H).mpr hfg
    obtain ⟨S, hS⟩ := @exists_isFiniteSymmGenSet G _ hfg
    obtain ⟨SH, hSH⟩ := @exists_isFiniteSymmGenSet H _ hfgH
    let _ : (SimpleGraph.rightCayley S).LocallyFinite :=
      SimpleGraph.locallyFiniteRightCayley hS.finite
    let _ : (SimpleGraph.rightCayley SH).LocallyFinite :=
      SimpleGraph.locallyFiniteRightCayley hSH.finite
    let _ : Fact (SimpleGraph.rightCayley S).Connected :=
      ⟨SimpleGraph.connected_rightCayley ⟨hS.inv_eq_self, hS.closure_eq_top⟩⟩
    let _ : Fact (SimpleGraph.rightCayley SH).Connected :=
      ⟨SimpleGraph.connected_rightCayley ⟨hSH.inv_eq_self, hSH.closure_eq_top⟩⟩
    obtain ⟨L, C, ⟨hL1, hC0, hbounds⟩, hdense⟩ :=
      exists_isQuasiIsometry_subtype_cayleyWordMetric H hSH hS
    let f : (SimpleGraph.rightCayley SH).WithGraphDist →
        (SimpleGraph.rightCayley S).WithGraphDist :=
      fun x ↦ .ofVert (H.subtype x.toVert)
    have hisoG : ∀ x y : (SimpleGraph.rightCayley S).WithGraphDist,
        dist x y = cayleyWordDist S x.toVert⁻¹ y.toVert⁻¹ := fun x y ↦ by
      rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def,
        SimpleGraph.dist_rightCayley_eq_wordLength ⟨hS.inv_eq_self, hS.closure_eq_top⟩]
      congr 1
      rw [cayleyWordDist_def, inv_inv, ← hS.cayleyWordLength_inv (x.toVert * y.toVert⁻¹),
        mul_inv_rev, inv_inv, cayleyWordLength_eq_wordLength hS.one_mem hS.inv_eq_self]
    have hisoH : ∀ x y : (SimpleGraph.rightCayley SH).WithGraphDist,
        dist x y = cayleyWordDist SH x.toVert⁻¹ y.toVert⁻¹ := fun x y ↦ by
      rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def,
        SimpleGraph.dist_rightCayley_eq_wordLength ⟨hSH.inv_eq_self, hSH.closure_eq_top⟩]
      congr 1
      rw [cayleyWordDist_def, inv_inv, ← hSH.cayleyWordLength_inv (x.toVert * y.toVert⁻¹),
        mul_inv_rev, inv_inv, cayleyWordLength_eq_wordLength hSH.one_mem hSH.inv_eq_self]
    have hqi_graph : Metric.IsQuasiIsometry L C f := by
      refine ⟨⟨hL1, hC0, fun x y ↦ ?_⟩, fun y ↦ ?_⟩
      · have hb := hbounds x.toVert⁻¹ y.toVert⁻¹
        rw [hSH.wordMetricSpace_dist, hS.wordMetricSpace_dist] at hb
        simpa [f, hisoH, hisoG] using hb
      · obtain ⟨h, hh⟩ := hdense y.toVert⁻¹
        rw [hS.wordMetricSpace_dist] at hh
        refine ⟨.ofVert h⁻¹, ?_⟩
        simpa [f, hisoG] using hh
    rw [pairEndCount_eq_endCount_cosetSchreier ⊥ hSH.finite hSH.closure_eq_top,
      (SimpleGraph.cosetSchreierBotIsoRightCayley SH).endCount_eq,
      pairEndCount_eq_endCount_cosetSchreier ⊥ hS.finite hS.closure_eq_top,
      (SimpleGraph.cosetSchreierBotIsoRightCayley S).endCount_eq]
    exact SimpleGraph.endCount_eq_of_isQuasiIsometry hqi_graph
  · have hnotH : ¬ Group.FG H := fun hfgH ↦ hfg ((fg_iff_of_finiteIndex H).mp hfgH)
    rw [pairEndCount_eq_zero_of_not_fg ⊥ hnotH, pairEndCount_eq_zero_of_not_fg ⊥ hfg]

end Group

namespace FreeGroup

private lemma getLast?_toWord_of_mk_singleton_mul {d : ℕ} {i : Fin d} {u : FreeGroup (Fin d)}
    (hu : u ≠ 1) (hmu : FreeGroup.of i * u ≠ 1) :
    (FreeGroup.of i * u).toWord.getLast? = u.toWord.getLast? := by
  have hne : u.toWord ≠ [] := fun h ↦ hu (by rw [← FreeGroup.mk_toWord (x := u), h]; rfl)
  obtain ⟨a, l, hw⟩ : ∃ a l, u.toWord = a :: l := List.exists_cons_of_ne_nil hne
  by_cases hcanc : a = (i, false)
  · have hprefix : FreeGroup.invRev [(i, true)] <+: u.toWord := ⟨l, by simp [hw, hcanc, invRev]⟩
    have hdrop : (FreeGroup.mk [(i, true)] * u).toWord = l := by
      simpa [hw] using FreeGroup.toWord_mk_mul_of_invRev_prefix hprefix
    have hmu' : (FreeGroup.of i * u).toWord = l := hdrop
    have hl_ne : l ≠ [] := fun hl ↦ hmu (by
      have h0 : (FreeGroup.of i * u).toWord = [] := hmu'.trans hl
      rw [← FreeGroup.mk_toWord (x := FreeGroup.of i * u), h0]; rfl)
    rw [hmu', hw, List.getLast?_cons_of_ne_nil hl_ne]
  · have hhead : u.toWord.head? ≠ some (i, false) := by simp [hw, hcanc]
    have hcons : (FreeGroup.mk [(i, true)] * u).toWord = (i, true) :: u.toWord :=
      FreeGroup.toWord_mk_singleton_mul_of_head?_ne hhead
    have hmu' : (FreeGroup.of i * u).toWord = (i, true) :: u.toWord := hcons
    rw [hmu', List.getLast?_cons_of_ne_nil hne]

private def freeGenRay {d : ℕ} (jb : Fin d × Bool) :
    (SimpleGraph.rightCayley (Set.range (FreeGroup.of : Fin d → FreeGroup (Fin d)))).Ray :=
  ⟨fun n ↦ FreeGroup.mk (List.replicate (n + 1) jb), by
    have hred : ∀ n : ℕ, FreeGroup.IsReduced (List.replicate (n + 1) jb) := fun n ↦
      List.isChain_replicate_of_rel (n + 1) (by simp)
    refine SimpleGraph.isRay_iff.mpr ⟨fun m n hmn ↦ ?_, fun n ↦ ?_⟩
    · have hlen := congrArg (fun x : FreeGroup (Fin d) ↦ x.toWord.length) hmn
      simp only [FreeGroup.toWord_mk, (hred _).reduce_eq, List.length_replicate] at hlen
      omega
    · rw [SimpleGraph.rightCayley_adj]
      have hne : FreeGroup.mk (List.replicate (n + 1) jb) ≠
          FreeGroup.mk (List.replicate (n + 2) jb) := fun h ↦ by
        have hlen := congrArg (fun x : FreeGroup (Fin d) ↦ x.toWord.length) h
        simp only [FreeGroup.toWord_mk, (hred n).reduce_eq, (hred (n + 1)).reduce_eq,
          List.length_replicate] at hlen
        omega
      refine ⟨hne, FreeGroup.of jb.1, ⟨jb.1, rfl⟩, ?_⟩
      rcases jb with ⟨j, b⟩
      cases b
      · refine Or.inr ?_
        change FreeGroup.mk (List.replicate (n + 1) (j, false)) =
          FreeGroup.mk [(j, true)] * FreeGroup.mk (List.replicate (n + 2) (j, false))
        have hinv : FreeGroup.mk [(j, true)] * FreeGroup.mk [(j, false)] = 1 :=
          mul_inv_cancel (FreeGroup.of j)
        have hsplit : FreeGroup.mk (List.replicate (n + 2) (j, false)) =
            FreeGroup.mk [(j, false)] * FreeGroup.mk (List.replicate (n + 1) (j, false)) := by
          rw [List.replicate_succ]; rfl
        rw [hsplit, ← mul_assoc, hinv, one_mul]
      · refine Or.inl ?_
        change FreeGroup.mk (List.replicate (n + 2) (j, true)) =
          FreeGroup.mk [(j, true)] * FreeGroup.mk (List.replicate (n + 1) (j, true))
        rw [List.replicate_succ, ← List.singleton_append, ← FreeGroup.mul_mk]⟩

private lemma getLast?_replicate_succ {α : Type*} (a : α) :
    ∀ n : ℕ, (List.replicate (n + 1) a).getLast? = some a
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.getLast?_cons_of_ne_nil (by simp)]
    exact getLast?_replicate_succ a n

/-- For every `d : ℕ`, the pair end count of `FreeGroup (Fin d)` is at least `2 * d`. -/
theorem two_mul_le_pairEndCount_fin (d : ℕ) :
    (2 * d : ℕ∞) ≤ Group.pairEndCount (FreeGroup (Fin d)) ⊥ := by
  let S : Set (FreeGroup (Fin d)) := Set.range FreeGroup.of
  let X := SimpleGraph.rightCayley S
  have hFin : S.Finite := Set.finite_range FreeGroup.of
  have hGen : Subgroup.closure S = ⊤ := FreeGroup.closure_range_of (Fin d)
  let _ : X.LocallyFinite := SimpleGraph.locallyFiniteRightCayley hFin
  have hconn : X.Connected := SimpleGraph.connected_rightCayley_of_closure_eq_top hGen
  let _ : Fact X.Preconnected := ⟨hconn.preconnected⟩
  rw [Group.pairEndCount_eq_endCount_cosetSchreier ⊥ hFin hGen,
    (SimpleGraph.cosetSchreierBotIsoRightCayley S).endCount_eq,
    SimpleGraph.endCount_eq_enatCard_graphEnd]
  have hwalk_last : ∀ {u v : FreeGroup (Fin d)} (p : X.Walk u v),
      (∀ w ∈ p.support, w ∉ ({(1 : FreeGroup (Fin d))} : Set (FreeGroup (Fin d)))) →
      u.toWord.getLast? = v.toWord.getLast? := by
    intro u v p
    induction p with
    | nil => intro _; rfl
    | @cons a b c hadj q ih =>
      intro hsup
      have ha : a ≠ 1 := Set.notMem_singleton_iff.mp (hsup a (by simp))
      have hb : b ≠ 1 := Set.notMem_singleton_iff.mp (hsup b (by simp))
      have hab : a.toWord.getLast? = b.toWord.getLast? := by
        rcases (SimpleGraph.rightCayley_adj.mp hadj).2 with ⟨_, ⟨i, rfl⟩, rfl | rfl⟩
        · exact (getLast?_toWord_of_mk_singleton_mul ha hb).symm
        · exact getLast?_toWord_of_mk_singleton_mul hb ha
      exact hab.trans (ih fun w hw ↦ hsup w (by simp [hw]))
  have hinj : Function.Injective (fun jb : Fin d × Bool ↦ (freeGenRay jb).toEnd) := by
    intro jb₁ jb₂ heq
    have hK : ({(1 : FreeGroup (Fin d))} : Set (FreeGroup (Fin d))).Finite :=
      Set.finite_singleton 1
    have hcomp := SimpleGraph.Ray.toEnd_eq_iff.mp heq hK
    obtain ⟨N₁, hN₁⟩ := (freeGenRay jb₁).eventually_mem_endComponent hK
    obtain ⟨N₂, hN₂⟩ := (freeGenRay jb₂).eventually_mem_endComponent hK
    let N := max N₁ N₂
    have hm₁ : (freeGenRay jb₁).1 N ∈ (freeGenRay jb₁).endComponent hK :=
      hN₁ N (le_max_left _ _)
    have hm₂ : (freeGenRay jb₂).1 N ∈ (freeGenRay jb₁).endComponent hK :=
      hcomp ▸ hN₂ N (le_max_right _ _)
    obtain ⟨p, hp⟩ := ((freeGenRay jb₁).endComponent hK).exists_walk_avoiding hm₁ hm₂
    have hlast := hwalk_last p hp
    have hred_last : ∀ jb : Fin d × Bool,
        ((freeGenRay jb).1 N).toWord.getLast? = some jb := fun jb ↦ by
      have hred : FreeGroup.IsReduced (List.replicate (N + 1) jb) :=
        List.isChain_replicate_of_rel (N + 1) (by simp)
      change (FreeGroup.mk (List.replicate (N + 1) jb)).toWord.getLast? = some jb
      rw [FreeGroup.toWord_mk, hred.reduce_eq, getLast?_replicate_succ]
    rw [hred_last jb₁, hred_last jb₂] at hlast
    exact Option.some.inj hlast
  have hcard : (2 * d : ℕ∞) = ENat.card (Fin d × Bool) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast; ring
  rw [hcard]
  exact ENat.card_le_card_of_injective hinj

/-- For every `d ≥ 2`, `FreeGroup (Fin d)` has at least `3` ends (`3 ≤ pairEndCount`). -/
theorem three_le_pairEndCount_fin {d : ℕ} (hd : 2 ≤ d) :
    3 ≤ Group.pairEndCount (FreeGroup (Fin d)) ⊥ := by
  have h4 : (3 : ℕ∞) ≤ (2 * d : ℕ∞) := by
    exact_mod_cast (show 3 ≤ 2 * d by omega)
  exact h4.trans (two_mul_le_pairEndCount_fin d)

/-- No finitely generated free group `FreeGroup (Fin d)` is one-ended. -/
theorem not_isOneEnded_fin (d : ℕ) : ¬ Group.IsOneEnded (FreeGroup (Fin d)) := by
  rcases d with _ | _ | k
  · exact Group.not_isOneEnded_of_finite (FreeGroup (Fin 0))
  · have e : FreeGroup (Fin 1) ≃* Multiplicative ℤ :=
      (FreeGroup.freeGroupCongr (Equiv.ofUnique (Fin 1) Unit)).trans
        FreeGroup.mulEquivIntOfUnique
    exact fun h ↦ Group.not_isOneEnded_multiplicative_int (e.isOneEnded_iff.mp h)
  · rw [Group.isOneEnded_iff]
    have h3 := three_le_pairEndCount_fin (d := k + 2) (by omega)
    intro h1
    rw [h1] at h3
    exact absurd h3 (by decide)

end FreeGroup

namespace Group

private def freeGroupFinSymmGenSet (d : ℕ) : Set (FreeGroup (Fin d)) :=
  symmUnit (Set.range (FreeGroup.of : Fin d → FreeGroup (Fin d)))

private lemma isFiniteSymmGenSet_freeGroupFinSymmGenSet (d : ℕ) :
    IsFiniteSymmGenSet (freeGroupFinSymmGenSet d) :=
  isFiniteSymmGenSet_symmUnit (Set.finite_range FreeGroup.of)
    (FreeGroup.closure_range_of (Fin d))

private lemma cayleyWordLength_freeGroupFinSymmGenSet (d : ℕ) (w : FreeGroup (Fin d)) :
    cayleyWordLength (freeGroupFinSymmGenSet d) w = w.toWord.length := by
  have hS := isFiniteSymmGenSet_freeGroupFinSymmGenSet d
  refine le_antisymm ?_ ?_
  · have hm : ∀ L : List (Fin d × Bool),
        FreeGroup.mk L ∈ cayleyBall (freeGroupFinSymmGenSet d) L.length := fun L ↦ by
      induction L with
      | nil => exact one_mem_cayleyBall hS.one_mem 0
      | cons p L' ih =>
        have hp : FreeGroup.mk [p] ∈ freeGroupFinSymmGenSet d := by
          rcases p with ⟨i, b⟩
          cases b
          · exact Or.inl (Or.inr ⟨i, by simp [FreeGroup.of, FreeGroup.invRev]⟩)
          · exact Or.inl (Or.inl ⟨i, rfl⟩)
        rw [List.length_cons, add_comm]
        change FreeGroup.mk [p] * FreeGroup.mk L' ∈
          cayleyBall (freeGroupFinSymmGenSet d) (1 + L'.length)
        rw [cayleyBall_add]
        exact ⟨FreeGroup.mk [p], by simpa using hp, FreeGroup.mk L', ih, rfl⟩
    have hmk := hm w.toWord
    rw [FreeGroup.mk_toWord] at hmk
    exact cayleyWordLength_le_of_mem hmk
  · have hb : ∀ (n : ℕ) (u : FreeGroup (Fin d)),
        u ∈ cayleyBall (freeGroupFinSymmGenSet d) n → u.toWord.length ≤ n := fun n ↦ by
      induction n with
      | zero => intro u hu; rw [cayleyBall_zero, Set.mem_singleton_iff] at hu; subst hu; simp
      | succ n ih =>
        intro u hu; rw [cayleyBall_succ] at hu; obtain ⟨a, ha, s, hs, rfl⟩ := hu
        have hs_len : s.toWord.length ≤ 1 := by
          rcases hs with (⟨i, rfl⟩ | ⟨i, hs'⟩) | rfl
          · simp
          · have hse : s = (FreeGroup.of i)⁻¹ := inv_eq_iff_eq_inv.mp hs'.symm
            subst hse; simp
          · simp
        rw [FreeGroup.toWord_mul]
        exact FreeGroup.reduce.red.length_le.trans
          (by rw [List.length_append]; have := ih a ha; omega)
    exact hb _ w (hS.mem_cayleyBall_cayleyWordLength w)

private lemma toWord_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (u : FreeGroup α) :
    (FreeGroup.map f u).toWord = u.toWord.map (Prod.map f id) := by
  have hred : FreeGroup.IsReduced (u.toWord.map (Prod.map f id)) := by
    have hu := FreeGroup.isReduced_toWord (x := u)
    rw [FreeGroup.IsReduced, List.isChain_map]
    exact hu.imp fun {a b} hab h1 ↦ hab (hf h1)
  have hmk : FreeGroup.map f u = FreeGroup.mk (u.toWord.map (Prod.map f id)) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := u), FreeGroup.map.mk]
    rfl
  rw [hmk, FreeGroup.toWord_mk, hred.reduce_eq]

/-- For every `d ≥ 2`, the non-abelian free group `FreeGroup (Fin d)` is non-elementary
word-hyperbolic. -/
theorem isNonElementaryWordHyperbolic_freeGroup_fin {d : ℕ} (hd : 2 ≤ d) :
    IsNonElementaryWordHyperbolic (FreeGroup (Fin d)) := by
  have hSd := isFiniteSymmGenSet_freeGroupFinSymmGenSet d
  have hS2 := isFiniteSymmGenSet_freeGroupFin2SymmGenSet
  rw [isNonElementaryWordHyperbolic_iff_of_isFiniteSymmGenSet hSd]
  let _ : MetricSpace (FreeGroup (Fin d)) := hSd.wordMetricSpace
  have hdist : ∀ u v : FreeGroup (Fin d), dist u v = ((u⁻¹ * v).toWord.length : ℝ) := fun u v ↦ by
    change (cayleyWordDist (freeGroupFinSymmGenSet d) u v : ℝ) = _
    rw [cayleyWordDist_def, cayleyWordLength_freeGroupFinSymmGenSet]
  have h0 : Metric.IsGromovHyperbolicWith 0 (FreeGroup (Fin d)) := by
    rw [← mul_zero 2]
    refine Metric.IsGromovHyperbolicWith.of_basepoint le_rfl (1 : FreeGroup (Fin d)) fun x y z ↦ ?_
    have hgp : ∀ u v : FreeGroup (Fin d), Metric.gromovProduct (1 : FreeGroup (Fin d)) u v =
        (List.commonPrefixLength u.toWord v.toWord : ℝ) := fun u v ↦ by
      rw [Metric.gromovProduct_eq, hdist 1 u, hdist 1 v, hdist u v, inv_one, one_mul, one_mul]
      have hlenR : ((u⁻¹ * v).toWord.length : ℝ) +
          2 * (List.commonPrefixLength u.toWord v.toWord : ℝ) =
          (u.toWord.length : ℝ) + (v.toWord.length : ℝ) := by
        exact_mod_cast FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength u v
      linarith
    rw [sub_zero, hgp x y, hgp y z, hgp x z]
    exact_mod_cast List.min_commonPrefixLength_le x.toWord y.toWord z.toWord
  refine @Metric.IsNonElementaryHyperbolic.mk _ hSd.wordMetricSpace.toPseudoMetricSpace
    h0.isGromovHyperbolic fun hel ↦ ?_
  have h2 := (isNonElementaryWordHyperbolic_iff_of_isFiniteSymmGenSet hS2).mp
    isNonElementaryWordHyperbolic_freeGroup_fin_two
  have hset_eq : freeGroupFin2SymmGenSet = freeGroupFinSymmGenSet 2 := by
    ext x
    simp only [mem_freeGroupFin2SymmGenSet_iff, freeGroupFinSymmGenSet, symmUnit_def,
      Set.mem_union, Set.mem_inv, Set.mem_range, Set.mem_singleton_iff]
    exact or_assoc.symm
  have hqi : @Metric.IsQuasiIsometricEmbedding (FreeGroup (Fin 2)) (FreeGroup (Fin d))
      hS2.wordMetricSpace.toPseudoMetricSpace hSd.wordMetricSpace.toPseudoMetricSpace 1 0
      (FreeGroup.map (Fin.castLE hd)) := by
    refine ⟨le_rfl, le_rfl, fun u v ↦ ?_⟩
    have heq_dist :
        @Dist.dist (FreeGroup (Fin d)) hSd.wordMetricSpace.toDist
          (FreeGroup.map (Fin.castLE hd) u) (FreeGroup.map (Fin.castLE hd) v) =
        @Dist.dist (FreeGroup (Fin 2)) hS2.wordMetricSpace.toDist u v := by
      rw [hdist, hS2.wordMetricSpace_dist, cayleyWordDist_def, ← map_inv, ← map_mul,
        toWord_map_injective (Fin.castLE_injective hd), List.length_map, hset_eq,
        cayleyWordLength_freeGroupFinSymmGenSet]
    change 1⁻¹ * @Dist.dist (FreeGroup (Fin 2)) hS2.wordMetricSpace.toDist u v - 0 ≤ _ ∧ _ ≤
      1 * @Dist.dist (FreeGroup (Fin 2)) hS2.wordMetricSpace.toDist u v + 0
    rw [heq_dist]
    exact ⟨by linarith, by linarith⟩
  exact h2.not_isElementarilyEmbeddable
    (@Metric.IsQuasiIsometricEmbedding.isElementarilyEmbeddable (FreeGroup (Fin 2))
      (FreeGroup (Fin d)) hS2.wordMetricSpace.toPseudoMetricSpace
      hSd.wordMetricSpace.toPseudoMetricSpace 1 0 _ hqi hel)

end Group

end PairEndCountInvarianceAndFree

/-! ### 3. Hopf's Two-Ended Theorem and `≥ 3` Ends for Multi-Ended Hyperbolic Groups -/

section HopfTwoEnded

section GraphEndAction

variable {V : Type*} {X : SimpleGraph V}

private lemma mapRay_rayEquiv (f : X ≃g X) {r₁ r₂ : X.Ray} (h : X.RayEquiv r₁ r₂) :
    X.RayEquiv (f.mapRay r₁) (f.mapRay r₂) := by
  intro K hK
  have hK' : (f.symm '' K).Finite := hK.image f.symm
  have hcomp := h hK'
  obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent hK'
  obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent hK'
  obtain ⟨N₃, hN₃⟩ := (f.mapRay r₁).eventually_mem_endComponent hK
  obtain ⟨N₄, hN₄⟩ := (f.mapRay r₂).eventually_mem_endComponent hK
  let N := max (max N₁ N₂) (max N₃ N₄)
  have hm₁ : r₁.1 N ∈ r₁.endComponent hK' := hN₁ N ((le_max_left _ _).trans (le_max_left _ _))
  have hm₂ : r₂.1 N ∈ r₁.endComponent hK' :=
    hcomp ▸ hN₂ N ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨p, hp⟩ := (r₁.endComponent hK').exists_walk_avoiding hm₁ hm₂
  have hp_map : ∀ w ∈ (p.map f.toHom).support, w ∉ K := by
    intro w hw hwK
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    exact hp u hu ⟨f u, hwK, f.symm_apply_apply u⟩
  have hsame : (f.mapRay r₂).1 N ∈ (f.mapRay r₁).endComponent hK :=
    SimpleGraph.ComponentCompl.mem_of_walk_avoiding
      (hN₃ N ((le_max_left _ _).trans (le_max_right _ _))) (p.map f.toHom) hp_map
  have hmem₄ : (f.mapRay r₂).1 N ∈ (f.mapRay r₂).endComponent hK :=
    hN₄ N ((le_max_right _ _).trans (le_max_right _ _))
  exact SimpleGraph.ComponentCompl.pairwise_disjoint.eq
    (Set.not_disjoint_iff.mpr ⟨(f.mapRay r₂).1 N, hsame, hmem₄⟩)

private def mapGraphEnd (f : X ≃g X) : X.GraphEnd → X.GraphEnd :=
  Quotient.map' f.mapRay fun _ _ h ↦ mapRay_rayEquiv f h

private lemma mapGraphEnd_toEnd (f : X ≃g X) (r : X.Ray) :
    mapGraphEnd f r.toEnd = (f.mapRay r).toEnd := rfl

private lemma mapGraphEnd_refl (ω : X.GraphEnd) :
    mapGraphEnd (SimpleGraph.Iso.refl : X ≃g X) ω = ω := by
  induction ω using SimpleGraph.GraphEnd.ind with
  | h _ => rfl

private lemma mapGraphEnd_trans (f₁ f₂ : X ≃g X) (ω : X.GraphEnd) :
    mapGraphEnd (f₁.trans f₂) ω = mapGraphEnd f₂ (mapGraphEnd f₁ ω) := by
  induction ω using SimpleGraph.GraphEnd.ind with
  | h _ => rfl

private lemma mem_image_componentCompl_of_walk_avoiding {K : Set V} (f : X ≃g X)
    (C : X.ComponentCompl K) {a b : V} (ha : a ∈ f '' (C : Set V)) (p : X.Walk a b)
    (hp : ∀ z ∈ p.support, z ∉ f '' K) : b ∈ f '' (C : Set V) := by
  obtain ⟨a₀, ha₀, rfl⟩ := ha
  let p' : X.Walk a₀ (f.symm b) := (p.map f.symm.toHom).copy (f.symm_apply_apply a₀) rfl
  have hp' : ∀ z₀ ∈ p'.support, z₀ ∉ K := by
    intro z₀ hz₀ hz₀K
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hz₀
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz₀
    exact hp z hz ⟨f.symm z, hz₀K, f.apply_symm_apply z⟩
  have hb₀ : f.symm b ∈ C := SimpleGraph.ComponentCompl.mem_of_walk_avoiding ha₀ p' hp'
  exact ⟨f.symm b, hb₀, f.apply_symm_apply b⟩

private lemma exists_walk_first_entry {B : Set V} {a b : V} (ha : a ∉ B) (hb : b ∈ B)
    (p : X.Walk a b) :
    ∃ s t : V, s ∉ B ∧ t ∈ B ∧ X.Adj s t ∧ ∃ q : X.Walk a s, ∀ z ∈ q.support, z ∉ B := by
  induction p with
  | nil => exact absurd hb ha
  | @cons u d w hadj q ih =>
    by_cases hd : d ∈ B
    · exact ⟨u, d, ha, hd, hadj, .nil, fun z hz ↦ by simpa using (List.mem_singleton.mp hz) ▸ ha⟩
    · obtain ⟨s, t, hs, ht, hst, q', hq'⟩ := ih hd hb
      refine ⟨s, t, hs, ht, hst, .cons hadj q', fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ha
      · exact hq' z hz'

private lemma infinite_componentCompl_eq_or_eq_of_endCount_eq_two [X.LocallyFinite]
    [Fact X.Preconnected] (hend : X.endCount = 2) {K : Finset V}
    {A₀ A₁ A₂ : X.ComponentCompl (K : Set V)} (hA₀ : (A₀ : Set V).Infinite)
    (hA₁ : (A₁ : Set V).Infinite) (hA₂ : (A₂ : Set V).Infinite) (hne : A₀ ≠ A₁) :
    A₂ = A₀ ∨ A₂ = A₁ := by
  by_contra hnot
  push Not at hnot
  let ι : Fin 3 → { C : X.ComponentCompl (K : Set V) // (C : Set V).Infinite } :=
    fun i ↦ match i with
      | ⟨0, _⟩ => ⟨A₀, hA₀⟩
      | ⟨1, _⟩ => ⟨A₁, hA₁⟩
      | ⟨_ + 2, _⟩ => ⟨A₂, hA₂⟩
  have hinj : Function.Injective ι := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> dsimp [ι] at hval ⊢
    all_goals tauto
  have hsurj := SimpleGraph.eval_end_surjective_infinite_componentCompl X K
  have hcard_le :
      ENat.card { C : X.ComponentCompl (K : Set V) // (C : Set V).Infinite } ≤ 2 := by
    calc ENat.card { C : X.ComponentCompl (K : Set V) // (C : Set V).Infinite }
        ≤ ENat.card X.end := ENat.card_le_card_of_injective
          (Function.surjective_iff_hasRightInverse.mp hsurj).choose_spec.injective
      _ = X.endCount := (SimpleGraph.endCount_eq_enatCard_end X).symm
      _ = 2 := hend
  have h3le : (3 : ℕ∞) ≤ 2 := by
    calc (3 : ℕ∞) = ENat.card (Fin 3) := by simp
      _ ≤ ENat.card { C : X.ComponentCompl (K : Set V) // (C : Set V).Infinite } :=
        ENat.card_le_card_of_injective hinj
      _ ≤ 2 := hcard_le
  exact absurd h3le (by decide)

private lemma finite_union_finite_componentCompl [X.LocallyFinite] [Fact X.Preconnected]
    (K : Finset V) :
    (⋃ (C : { C : X.ComponentCompl (K : Set V) // (C : Set V).Finite }), (C.1 : Set V)).Finite := by
  have _ : Finite (X.ComponentCompl (K : Set V)) := X.componentCompl_finite K
  exact Set.finite_iUnion fun C ↦ C.2

end GraphEndAction

namespace Group

section TwoEndedCore

variable {G : Type*} [Group G]

private def rightCayleyEndPermHom (S : Set G) :
    G →* Equiv.Perm (SimpleGraph.rightCayley S).GraphEnd where
  toFun g :=
    { toFun := mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S g⁻¹)
      invFun := mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S g)
      left_inv := fun ω ↦ by
        rw [← mapGraphEnd_trans]
        have htrans : (SimpleGraph.rightCayleyMulRightIso S g⁻¹).trans
            (SimpleGraph.rightCayleyMulRightIso S g) = SimpleGraph.Iso.refl := by
          ext x; simp
        rw [htrans, mapGraphEnd_refl]
      right_inv := fun ω ↦ by
        rw [← mapGraphEnd_trans]
        have htrans : (SimpleGraph.rightCayleyMulRightIso S g).trans
            (SimpleGraph.rightCayleyMulRightIso S g⁻¹) = SimpleGraph.Iso.refl := by
          ext x; simp
        rw [htrans, mapGraphEnd_refl] }
  map_one' := by
    ext ω
    change mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S (1 : G)⁻¹) ω = ω
    have h1 : SimpleGraph.rightCayleyMulRightIso S (1 : G)⁻¹ = SimpleGraph.Iso.refl := by
      ext x; simp
    rw [h1, mapGraphEnd_refl]
  map_mul' g₁ g₂ := by
    ext ω
    change mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S (g₁ * g₂)⁻¹) ω =
      mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S g₁⁻¹)
        (mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S g₂⁻¹) ω)
    rw [← mapGraphEnd_trans]
    have hmul : SimpleGraph.rightCayleyMulRightIso S (g₁ * g₂)⁻¹ =
        (SimpleGraph.rightCayleyMulRightIso S g₂⁻¹).trans
          (SimpleGraph.rightCayleyMulRightIso S g₁⁻¹) := by
      ext x; simp [mul_assoc]
    rw [hmul]

private lemma nonempty_image_inter_endComponent_of_fix {S : Set G}
    (B : Finset G) (g : G) (ω : (SimpleGraph.rightCayley S).GraphEnd)
    (hfix : mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S g) ω = ω) :
    ((SimpleGraph.rightCayleyMulRightIso S g ''
        (ω.endComponent B.finite_toSet : Set G)) ∩
      (ω.endComponent B.finite_toSet : Set G)).Nonempty := by
  induction ω using SimpleGraph.GraphEnd.ind with
  | h r =>
    let ρ := SimpleGraph.rightCayleyMulRightIso S g
    have hr_eq : (ρ.mapRay r).endComponent B.finite_toSet = r.endComponent B.finite_toSet :=
      SimpleGraph.Ray.toEnd_eq_iff.mp hfix B.finite_toSet
    obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent B.finite_toSet
    obtain ⟨N₂, hN₂⟩ := (ρ.mapRay r).eventually_mem_endComponent B.finite_toSet
    let N := max N₁ N₂
    refine ⟨ρ (r.1 N), ⟨r.1 N, hN₁ N (le_max_left _ _), rfl⟩, ?_⟩
    change (ρ.mapRay r).1 N ∈ r.endComponent B.finite_toSet
    exact hr_eq ▸ hN₂ N (le_max_right _ _)

private lemma exists_discrete_crossing {P : ℤ → Prop} {a b : ℤ} (hab : a ≤ b)
    (ha : ¬ P a) (hb : P b) : ∃ k : ℤ, ¬ P k ∧ P (k + 1) := by
  classical
  let d : ℕ := (b - a).toNat
  have hbd : a + (d : ℤ) = b := by omega
  have hstep : ∀ m : ℕ, ¬ P a → P (a + (m : ℤ)) → ∃ k : ℤ, ¬ P k ∧ P (k + 1) := fun m ↦ by
    induction m with
    | zero => intro hnot hyes; exact absurd (by simpa using hyes) hnot
    | succ m ih =>
      intro hnot hyes
      by_cases hm : P (a + (m : ℤ))
      · exact ih hnot hm
      · refine ⟨a + (m : ℤ), hm, ?_⟩
        have heq : a + (m : ℤ) + 1 = a + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        exact heq.symm ▸ hyes
  exact hstep d ha (hbd.symm ▸ hb)

private lemma finiteIndex_zpowers_of_end_nesting {S : Set G} (hS : IsFiniteSymmGenSet S)
    (hend : (SimpleGraph.rightCayley S).endCount = 2)
    {R : ℕ} (B : Finset G)
    (hB_mem : ∀ x : G, x ∈ B ↔ (SimpleGraph.rightCayley S).dist 1 x ≤ R)
    (ω₀ ω₁ : (SimpleGraph.rightCayley S).GraphEnd)
    (hC_ne : ω₀.endComponent B.finite_toSet ≠ ω₁.endComponent B.finite_toSet)
    (g : G)
    (hfix₀ : mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S g) ω₀ = ω₀)
    (hfix₁ : mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S g) ω₁ = ω₁)
    (hg_dist : ∀ u ∈ B, u * g ∉ B)
    (hg_C₀ : g ∈ ω₀.endComponent B.finite_toSet) :
    (Subgroup.zpowers g).FiniteIndex ∧ IsCyclic (Subgroup.zpowers g) ∧
      Infinite (Subgroup.zpowers g) := by
  classical
  let X := SimpleGraph.rightCayley S
  let _ : X.LocallyFinite := SimpleGraph.locallyFiniteRightCayley hS.finite
  have hconn : X.Connected := SimpleGraph.connected_rightCayley ⟨hS.inv_eq_self, hS.closure_eq_top⟩
  let _ : Fact X.Preconnected := ⟨hconn.preconnected⟩
  let C₀ : X.ComponentCompl (B : Set G) := ω₀.endComponent B.finite_toSet
  let C₁ : X.ComponentCompl (B : Set G) := ω₁.endComponent B.finite_toSet
  have hC₀_inf : (C₀ : Set G).Infinite := by
    change (ω₀.endComponent B.finite_toSet : Set G).Infinite
    rw [← SimpleGraph.GraphEnd.toEnd_component]
    exact SimpleGraph.«end».component_infinite ω₀.toEnd B
  have hC₁_inf : (C₁ : Set G).Infinite := by
    change (ω₁.endComponent B.finite_toSet : Set G).Infinite
    rw [← SimpleGraph.GraphEnd.toEnd_component]
    exact SimpleGraph.«end».component_infinite ω₁.toEnd B
  have hC₀_disj_C₁ : Disjoint (C₀ : Set G) (C₁ : Set G) :=
    SimpleGraph.ComponentCompl.pairwise_disjoint hC_ne
  have h1B : (1 : G) ∈ B := (hB_mem 1).mpr (by simp)
  have hB_walk : ∀ u ∈ B, ∃ p : X.Walk 1 u, ∀ z ∈ p.support, z ∈ (B : Set G) := fun u hu ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 1 u
    refine ⟨p, fun z hz ↦ Finset.mem_coe.mpr ((hB_mem z).mpr ?_)⟩
    have hsub := SimpleGraph.Walk.length_takeUntil_le_length p hz
    exact (SimpleGraph.dist_le (p.takeUntil z hz)).trans
      (hsub.trans (hp.trans_le ((hB_mem u).mp hu)))
  let ρ : X ≃g X := SimpleGraph.rightCayleyMulRightIso S g
  have hρ_apply : ∀ x : G, ρ x = x * g := fun _ ↦ rfl
  have hρB_sub_C₀ : ρ '' (B : Set G) ⊆ (C₀ : Set G) := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨p, hp⟩ := hB_walk u (Finset.mem_coe.mp hu)
    have hg_eq : ρ 1 = g := one_mul g
    exact SimpleGraph.ComponentCompl.mem_of_walk_avoiding (hg_eq ▸ hg_C₀) (p.map ρ.toHom)
      fun w hw hwB ↦ by
        rw [SimpleGraph.Walk.support_map] at hw
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
        exact hg_dist z (Finset.mem_coe.mp (hp z hz)) (Finset.mem_coe.mp hwB)
  obtain ⟨w₀, hw₀_ρC₀, hw₀_C₀⟩ := nonempty_image_inter_endComponent_of_fix B g ω₀ hfix₀
  obtain ⟨w₁, hw₁_ρC₁, hw₁_C₁⟩ := nonempty_image_inter_endComponent_of_fix B g ω₁ hfix₁
  have hC₁_sub_ρC₁ : (C₁ : Set G) ⊆ ρ '' (C₁ : Set G) := by
    intro z hz
    obtain ⟨q, hq⟩ := C₁.exists_walk_mem hw₁_C₁ hz
    exact mem_image_componentCompl_of_walk_avoiding ρ C₁ hw₁_ρC₁ q fun y hy hyρB ↦
      Set.disjoint_left.mp hC₀_disj_C₁ (hρB_sub_C₀ hyρB) (hq y hy)
  have hB_sub_ρC₁ : (B : Set G) ⊆ ρ '' (C₁ : Set G) := by
    obtain ⟨p₀⟩ := hconn w₁ 1
    obtain ⟨s, t, hs_notB, ht_B, hst, q₀, hq₀⟩ :=
      exists_walk_first_entry (C₁.notMem_of_mem hw₁_C₁) (Finset.mem_coe.mpr h1B) p₀
    have hs_C₁ : s ∈ C₁ := SimpleGraph.ComponentCompl.mem_of_walk_avoiding hw₁_C₁ q₀ hq₀
    have hs_ρC₁ : s ∈ ρ '' (C₁ : Set G) := hC₁_sub_ρC₁ hs_C₁
    have ht_not_ρB : t ∉ ρ '' (B : Set G) := fun htρB ↦
      C₀.notMem_of_mem (hρB_sub_C₀ htρB) ht_B
    have ht_ρC₁ : t ∈ ρ '' (C₁ : Set G) :=
      mem_image_componentCompl_of_walk_avoiding ρ C₁ hs_ρC₁ (.cons hst .nil) fun y hy hyρB ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · obtain ⟨s₀, hs₀, rfl⟩ := hs_ρC₁
          obtain ⟨b₀, hb₀, hsb⟩ := hyρB
          exact C₁.notMem_of_mem hs₀ (ρ.injective hsb ▸ hb₀)
        · exact ht_not_ρB ((List.mem_singleton.mp hy') ▸ hyρB)
    intro u hu
    obtain ⟨pt, hpt⟩ := hB_walk t (Finset.mem_coe.mp ht_B)
    obtain ⟨pu, hpu⟩ := hB_walk u (Finset.mem_coe.mp hu)
    refine mem_image_componentCompl_of_walk_avoiding ρ C₁ ht_ρC₁ (pt.reverse.append pu)
      fun y hy hyρB ↦ ?_
    have hyB : y ∈ (B : Set G) := by
      rcases (SimpleGraph.Walk.mem_support_append_iff pt.reverse pu).mp hy with h₁ | h₂
      · rw [SimpleGraph.Walk.support_reverse] at h₁
        exact hpt y (List.mem_reverse.mp h₁)
      · exact hpu y h₂
    exact C₀.notMem_of_mem (hρB_sub_C₀ hyρB) hyB
  have hρC₀_disj_B : Disjoint (ρ '' (C₀ : Set G)) (B : Set G) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxB
    obtain ⟨y, hy, hxy⟩ := hB_sub_ρC₁ hxB
    exact Set.disjoint_left.mp hC₀_disj_C₁ hx (ρ.injective hxy ▸ hy)
  have hρC₀_sub_C₀ : ρ '' (C₀ : Set G) ⊆ (C₀ : Set G) := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨u₀, hu₀, hρu₀⟩ := hw₀_ρC₀
    obtain ⟨q, hq⟩ := C₀.exists_walk_mem hu₀ hu
    have hp_avoid : ∀ z ∈ (q.map ρ.toHom).support, z ∉ (B : Set G) := by
      intro z hz
      rw [SimpleGraph.Walk.support_map] at hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      exact Set.disjoint_left.mp hρC₀_disj_B ⟨w, hq w hw, rfl⟩
    exact SimpleGraph.ComponentCompl.mem_of_walk_avoiding (hρu₀ ▸ hw₀_C₀) (q.map ρ.toHom) hp_avoid
  have hg_pos_C₀ : ∀ n : ℕ, 1 ≤ n → g ^ (n : ℤ) ∈ (C₀ : Set G) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero => simpa using hg_C₀
    | succ k ih =>
      have hpow : g ^ ((1 + (k + 1) : ℕ) : ℤ) = ρ (g ^ ((1 + k : ℕ) : ℤ)) := by
        rw [hρ_apply, ← zpow_add_one]; push_cast; rfl
      rw [hpow]
      exact hρC₀_sub_C₀ ⟨_, ih, rfl⟩
  have hg_neg_C₁ : ∀ n : ℕ, 1 ≤ n → g ^ (-(n : ℤ)) ∈ (C₁ : Set G) := by
    have hginv : g⁻¹ ∈ (C₁ : Set G) := by
      obtain ⟨c, hc, h1c⟩ := hB_sub_ρC₁ (Finset.mem_coe.mpr h1B)
      have heq : c = g⁻¹ := eq_inv_of_mul_eq_one_left h1c
      exact heq ▸ hc
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero => simpa using hginv
    | succ k ih =>
      obtain ⟨c, hc, hc_eq⟩ := hC₁_sub_ρC₁ ih
      have heq : c = g ^ (-((1 + (k + 1) : ℕ) : ℤ)) := by
        apply mul_right_cancel (b := g)
        rw [show c * g = ρ c from rfl, hc_eq, ← zpow_add_one]
        congr 1; push_cast; omega
      exact heq ▸ hc
  have hg_zpow_inj : Function.Injective (fun k : ℤ ↦ g ^ k) := by
    intro k₁ k₂ hk
    dsimp only at hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : 1 ≤ (k₂ - k₁).toNat := by omega
      have h1 : g ^ ((k₂ - k₁).toNat : ℤ) = 1 := by
        rw [show ((k₂ - k₁).toNat : ℤ) = k₂ - k₁ by omega, zpow_sub, hk, mul_inv_cancel]
      exact C₀.notMem_of_mem (h1 ▸ hg_pos_C₀ _ hd) (Finset.mem_coe.mpr h1B)
    · have hd : 1 ≤ (k₁ - k₂).toNat := by omega
      have h1 : g ^ ((k₁ - k₂).toNat : ℤ) = 1 := by
        rw [show ((k₁ - k₂).toNat : ℤ) = k₁ - k₂ by omega, zpow_sub, hk, mul_inv_cancel]
      exact C₀.notMem_of_mem (h1 ▸ hg_pos_C₀ _ hd) (Finset.mem_coe.mpr h1B)
  have hInf_zpow : Infinite (Subgroup.zpowers g) :=
    Infinite.of_injective
      (fun k : ℤ ↦ (⟨g ^ k, Subgroup.zpow_mem_zpowers g k⟩ : Subgroup.zpowers g))
      fun k₁ k₂ h ↦ hg_zpow_inj (congrArg Subtype.val h)
  let U : Finset G := B ∪ B.image ρ
  have hU_coe : (U : Set G) = (B : Set G) ∪ ρ '' (B : Set G) := by
    simp [U, Finset.coe_union, Finset.coe_image]
  have hw₀_notU : w₀ ∉ (U : Set G) := by
    rw [hU_coe, Set.mem_union]
    rintro (hB | ⟨b, hb, hbw⟩)
    · exact C₀.notMem_of_mem hw₀_C₀ hB
    · obtain ⟨c, hc, hcw⟩ := hw₀_ρC₀
      exact C₀.notMem_of_mem hc (ρ.injective (hcw.trans hbw.symm) ▸ hb)
  have hw₁_notU : w₁ ∉ (U : Set G) := by
    rw [hU_coe, Set.mem_union]
    rintro (hB | hρB)
    · exact C₁.notMem_of_mem hw₁_C₁ hB
    · exact Set.disjoint_left.mp hC₀_disj_C₁ (hρB_sub_C₀ hρB) hw₁_C₁
  let D₀ : X.ComponentCompl (U : Set G) := X.componentComplMk hw₀_notU
  let D₁ : X.ComponentCompl (U : Set G) := X.componentComplMk hw₁_notU
  have hρC₀_sub_D₀ : ρ '' (C₀ : Set G) ⊆ (D₀ : Set G) := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨u₀, hu₀, hρu₀⟩ := hw₀_ρC₀
    obtain ⟨q, hq⟩ := C₀.exists_walk_mem hu₀ hu
    refine SimpleGraph.ComponentCompl.mem_of_walk_avoiding
      (hρu₀ ▸ X.componentComplMk_mem hw₀_notU) (q.map ρ.toHom) fun z hz hzU ↦ ?_
    rw [SimpleGraph.Walk.support_map] at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    rcases (hU_coe ▸ hzU) with hzB | ⟨b, hb, hbw⟩
    · exact Set.disjoint_left.mp hρC₀_disj_B ⟨w, hq w hw, rfl⟩ hzB
    · exact C₀.notMem_of_mem (hq w hw) (ρ.injective hbw ▸ hb)
  have hD₀_sub_ρC₀ : (D₀ : Set G) ⊆ ρ '' (C₀ : Set G) := by
    intro v hv
    obtain ⟨q, hq⟩ := D₀.exists_walk_avoiding (X.componentComplMk_mem hw₀_notU) hv
    exact mem_image_componentCompl_of_walk_avoiding ρ C₀ hw₀_ρC₀ q fun z hz hzρB ↦
      hq z hz (hU_coe ▸ Or.inr hzρB)
  have hC₁_sub_D₁ : (C₁ : Set G) ⊆ (D₁ : Set G) := by
    intro v hv
    obtain ⟨q, hq⟩ := C₁.exists_walk_mem hw₁_C₁ hv
    refine SimpleGraph.ComponentCompl.mem_of_walk_avoiding (X.componentComplMk_mem hw₁_notU) q
      fun z hz hzU ↦ ?_
    rcases (hU_coe ▸ hzU) with hzB | hzρB
    · exact C₁.notMem_of_mem (hq z hz) hzB
    · exact Set.disjoint_left.mp hC₀_disj_C₁ (hρB_sub_C₀ hzρB) (hq z hz)
  have hD₁_sub_C₁ : (D₁ : Set G) ⊆ (C₁ : Set G) := by
    intro v hv
    obtain ⟨q, hq⟩ := D₁.exists_walk_avoiding (X.componentComplMk_mem hw₁_notU) hv
    exact SimpleGraph.ComponentCompl.mem_of_walk_avoiding hw₁_C₁ q fun z hz hzB ↦
      hq z hz (hU_coe ▸ Or.inl hzB)
  have hD₀_inf : (D₀ : Set G).Infinite :=
    (hC₀_inf.image ρ.injective.injOn).mono hρC₀_sub_D₀
  have hD₁_inf : (D₁ : Set G).Infinite := hC₁_inf.mono hC₁_sub_D₁
  have hD_ne : D₀ ≠ D₁ := fun hEq ↦
    Set.disjoint_left.mp hC₀_disj_C₁ hw₀_C₀
      (hD₁_sub_C₁ (hEq ▸ X.componentComplMk_mem hw₀_notU))
  let T₀ : Set G := (C₀ : Set G) \ (ρ '' (C₀ : Set G))
  have hT₀_fin : T₀.Finite := by
    refine (U.finite_toSet.union (finite_union_finite_componentCompl (X := X) U)).subset ?_
    rintro y ⟨hyC₀, hy_not_ρC₀⟩
    by_cases hyU : y ∈ (U : Set G)
    · exact Or.inl hyU
    · refine Or.inr ?_
      let Dy := X.componentComplMk hyU
      have hDy_fin : (Dy : Set G).Finite := by
        by_contra hDy_inf
        have hDy_inf' : (Dy : Set G).Infinite := Set.not_finite.mp hDy_inf
        rcases infinite_componentCompl_eq_or_eq_of_endCount_eq_two hend hD₀_inf hD₁_inf hDy_inf'
            hD_ne with h0 | h1
        · exact hy_not_ρC₀ (hD₀_sub_ρC₀ (h0 ▸ X.componentComplMk_mem hyU))
        · exact Set.disjoint_left.mp hC₀_disj_C₁ hyC₀
            (hD₁_sub_C₁ (h1 ▸ X.componentComplMk_mem hyU))
      exact Set.mem_iUnion.mpr ⟨⟨Dy, hDy_fin⟩, X.componentComplMk_mem hyU⟩
  have hcov : ∀ x : G, ∃ k : ℤ, x * g ^ k ∈ T₀ := fun x ↦ by
    let L := X.dist 1 x
    have hball_fin : { z : G | X.dist 1 z ≤ R + L }.Finite := hconn.finite_dist_le 1 (R + L)
    have hex_pos : ∃ n₁ : ℕ, 1 ≤ n₁ ∧ R + L < X.dist 1 (g ^ (n₁ : ℤ)) := by
      by_contra hle; push Not at hle
      have hinj_pos : Function.Injective (fun n : ℕ ↦ g ^ ((n + 1 : ℕ) : ℤ)) :=
        fun a b hab ↦ by have := hg_zpow_inj hab; omega
      exact Set.infinite_univ ((hball_fin.preimage hinj_pos.injOn).subset fun n _ ↦
        hle (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
    have hex_neg : ∃ n₂ : ℕ, 1 ≤ n₂ ∧ R + L < X.dist 1 (g ^ (-(n₂ : ℤ))) := by
      by_contra hle; push Not at hle
      have hinj_neg : Function.Injective (fun n : ℕ ↦ g ^ (-((n + 1 : ℕ) : ℤ))) :=
        fun a b hab ↦ by have := hg_zpow_inj hab; omega
      exact Set.infinite_univ ((hball_fin.preimage hinj_neg.injOn).subset fun n _ ↦
        hle (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
    obtain ⟨n₁, hn₁, hdist₁⟩ := hex_pos
    obtain ⟨n₂, hn₂, hdist₂⟩ := hex_neg
    have hx_pos : x * g ^ (n₁ : ℤ) ∈ (C₀ : Set G) := by
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (g ^ (n₁ : ℤ)) (x * g ^ (n₁ : ℤ))
      have hpL : p.length = L := by
        have hmul_dist := SimpleGraph.dist_rightCayley_mul_right S (g ^ (n₁ : ℤ)) 1 x
        rw [one_mul] at hmul_dist
        exact hp.trans hmul_dist
      refine SimpleGraph.ComponentCompl.mem_of_walk_avoiding (hg_pos_C₀ n₁ hn₁) p
        fun z hz hzB ↦ ?_
      have hzR : X.dist 1 z ≤ R := (hB_mem z).mp (Finset.mem_coe.mp hzB)
      have hgz : X.dist (g ^ (n₁ : ℤ)) z ≤ L :=
        (SimpleGraph.dist_le (p.takeUntil z hz)).trans
          ((SimpleGraph.Walk.length_takeUntil_le_length p hz).trans hpL.le)
      have hzg : X.dist z (g ^ (n₁ : ℤ)) ≤ L := SimpleGraph.dist_comm (u := z) ▸ hgz
      have htri : X.dist 1 (g ^ (n₁ : ℤ)) ≤ X.dist 1 z + X.dist z (g ^ (n₁ : ℤ)) :=
        hconn.dist_triangle (u := 1) (v := z) (w := g ^ (n₁ : ℤ))
      omega
    have hx_neg : x * g ^ (-(n₂ : ℤ)) ∉ (C₀ : Set G) := by
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (g ^ (-(n₂ : ℤ))) (x * g ^ (-(n₂ : ℤ)))
      have hpL : p.length = L := by
        have hmul_dist := SimpleGraph.dist_rightCayley_mul_right S (g ^ (-(n₂ : ℤ))) 1 x
        rw [one_mul] at hmul_dist
        exact hp.trans hmul_dist
      have hmemC₁ : x * g ^ (-(n₂ : ℤ)) ∈ (C₁ : Set G) :=
        SimpleGraph.ComponentCompl.mem_of_walk_avoiding (hg_neg_C₁ n₂ hn₂) p fun z hz hzB ↦ by
          have hzR : X.dist 1 z ≤ R := (hB_mem z).mp (Finset.mem_coe.mp hzB)
          have hgz : X.dist (g ^ (-(n₂ : ℤ))) z ≤ L :=
            (SimpleGraph.dist_le (p.takeUntil z hz)).trans
              ((SimpleGraph.Walk.length_takeUntil_le_length p hz).trans hpL.le)
          have hzg : X.dist z (g ^ (-(n₂ : ℤ))) ≤ L := SimpleGraph.dist_comm (u := z) ▸ hgz
          have htri : X.dist 1 (g ^ (-(n₂ : ℤ))) ≤ X.dist 1 z + X.dist z (g ^ (-(n₂ : ℤ))) :=
            hconn.dist_triangle (u := 1) (v := z) (w := g ^ (-(n₂ : ℤ)))
          omega
      exact fun h0 ↦ Set.disjoint_left.mp hC₀_disj_C₁ h0 hmemC₁
    obtain ⟨k, hk_not, hk_succ⟩ := exists_discrete_crossing
      (P := fun m : ℤ ↦ x * g ^ m ∈ (C₀ : Set G)) (a := -(n₂ : ℤ)) (b := (n₁ : ℤ))
      (by omega) hx_neg hx_pos
    refine ⟨k + 1, hk_succ, ?_⟩
    rintro ⟨c, hc, hceq⟩
    have hmul : x * g ^ (k + 1) = (x * g ^ k) * g := by rw [zpow_add_one, mul_assoc]
    exact hk_not (mul_right_cancel (hmul.symm.trans hceq.symm) ▸ hc)
  have hsurj_quot : Function.Surjective
      (fun t : T₀ ↦ (QuotientGroup.mk t.1 : G ⧸ Subgroup.zpowers g)) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨k, hk⟩ := hcov x
      refine ⟨⟨x * g ^ k, hk⟩, QuotientGroup.eq.mpr ?_⟩
      have heq_inv : (x * g ^ k)⁻¹ * x = g ^ (-k) := by rw [zpow_neg]; group
      rw [heq_inv]
      exact Subgroup.zpow_mem_zpowers g (-k)
  let _ : Finite T₀ := hT₀_fin.to_subtype
  have _ : Finite (G ⧸ Subgroup.zpowers g) := Finite.of_surjective _ hsurj_quot
  exact ⟨Subgroup.finiteIndex_of_finite_quotient, Subgroup.isCyclic_zpowers g, hInf_zpow⟩

end TwoEndedCore

/-- **Hopf's Two-Ended Theorem** (proved under standard Lean axioms): every group `G` whose pair
end count `Group.pairEndCount G ⊥` equals `2` contains an infinite cyclic subgroup of finite
index. -/
theorem exists_finiteIndex_isCyclic_of_pairEndCount_eq_two {G : Type*} [Group G]
    (hend : pairEndCount G ⊥ = 2) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsCyclic H ∧ Infinite H := by
  classical
  have hfg : Group.FG G := by
    by_contra hnot
    rw [pairEndCount_eq_zero_of_not_fg ⊥ hnot] at hend
    exact absurd hend (by decide)
  obtain ⟨S, hS⟩ := @exists_isFiniteSymmGenSet G _ hfg
  let X := SimpleGraph.rightCayley S
  let _ : X.LocallyFinite := SimpleGraph.locallyFiniteRightCayley hS.finite
  have hconn : X.Connected := SimpleGraph.connected_rightCayley ⟨hS.inv_eq_self, hS.closure_eq_top⟩
  let _ : Fact X.Preconnected := ⟨hconn.preconnected⟩
  have hendX : X.endCount = 2 := by
    rwa [pairEndCount_eq_endCount_cosetSchreier ⊥ hS.finite hS.closure_eq_top,
      (SimpleGraph.cosetSchreierBotIsoRightCayley S).endCount_eq] at hend
  have hInfG : Infinite G := by
    by_contra hfin
    have _ : Finite G := not_infinite_iff_finite.mp hfin
    rw [SimpleGraph.endCount_eq_zero_of_finite X] at hendX
    exact absurd hendX (by decide)
  have hcard_ge : ENat.card X.GraphEnd = 2 := by
    rwa [← SimpleGraph.endCount_eq_enatCard_graphEnd X]
  have hfin_ge : Finite X.GraphEnd :=
    ENat.card_lt_top.mp (by rw [hcard_ge]; exact ENat.natCast_lt_top 2)
  have hfin_end : Finite X.end :=
    (SimpleGraph.finite_end_iff_endCount_lt_top X).mpr (by rw [hendX]; exact ENat.natCast_lt_top 2)
  have hnontriv_ge : Nontrivial X.GraphEnd := by
    by_contra hsub
    have _ : Subsingleton X.GraphEnd := not_nontrivial_iff_subsingleton.mp hsub
    have hle1 : ENat.card X.GraphEnd ≤ 1 := ENat.card_le_one
    rw [hcard_ge] at hle1
    exact absurd hle1 (by decide)
  obtain ⟨ω₀, ω₁, hω_ne⟩ := exists_pair_ne X.GraphEnd
  let φ := rightCayleyEndPermHom S
  let H_fix : Subgroup G := φ.ker
  have _ : Finite (Equiv.Perm X.GraphEnd) := by
    let _ := Fintype.ofFinite X.GraphEnd
    exact Finite.of_fintype _
  have _ : Finite (G ⧸ H_fix) :=
    Finite.of_injective (QuotientGroup.rangeKerLift φ) (QuotientGroup.rangeKerLift_injective φ)
  have hHfix_fi : H_fix.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hInf_Hfix : Infinite H_fix := by
    by_contra hfinH
    have _ : Finite H_fix := not_infinite_iff_finite.mp hfinH
    have hcard_mul := H_fix.card_mul_index
    have hpos1 : 0 < Nat.card H_fix := Nat.card_pos
    have hpos2 : 0 < H_fix.index := Nat.pos_of_ne_zero H_fix.index_ne_zero
    have hcardG_zero : Nat.card G = 0 := Nat.card_eq_zero_of_infinite
    rw [hcardG_zero] at hcard_mul
    exact Nat.mul_ne_zero hpos1.ne' hpos2.ne' hcard_mul
  obtain ⟨K₁, -, hbij₁, -⟩ :=
    SimpleGraph.exists_finset_end_bijective_infinite_componentCompl X ({(1 : G)} : Finset G)
  let R : ℕ := (K₁.sup fun u ↦ X.dist 1 u) + 1
  let B : Finset G := (hconn.finite_dist_le 1 R).toFinset
  have hB_mem : ∀ x : G, x ∈ B ↔ X.dist 1 x ≤ R := fun x ↦ by simp [B]
  have hK₁_sub_B : K₁ ⊆ B := fun u hu ↦
    (hB_mem u).mpr ((Finset.le_sup (f := fun z ↦ X.dist 1 z) hu).trans (Nat.le_succ _))
  have hC_ne : ω₀.endComponent B.finite_toSet ≠ ω₁.endComponent B.finite_toSet := by
    intro hEq
    have hhom := congrArg (SimpleGraph.ComponentCompl.hom (Finset.coe_subset.mpr hK₁_sub_B)) hEq
    rw [← SimpleGraph.GraphEnd.toEnd_component, ← SimpleGraph.GraphEnd.toEnd_component,
      SimpleGraph.«end».hom_component ω₀.toEnd hK₁_sub_B,
      SimpleGraph.«end».hom_component ω₁.toEnd hK₁_sub_B] at hhom
    have hend_eq : ω₀.toEnd = ω₁.toEnd := hbij₁.1 (Subtype.ext hhom)
    exact hω_ne (SimpleGraph.GraphEnd.toEnd_injective hend_eq)
  let F : Set G := ⋃ (C : { C : X.ComponentCompl (B : Set G) // (C : Set G).Finite }), (C.1 : Set G)
  have hF_fin : F.Finite := finite_union_finite_componentCompl (X := X) B
  let M : ℕ := max R ((B ∪ hF_fin.toFinset).sup fun u ↦ X.dist 1 u) + 1
  have houtside_BF : ∀ z : G, M ≤ X.dist 1 z →
      z ∈ (ω₀.endComponent B.finite_toSet : Set G) ∨
        z ∈ (ω₁.endComponent B.finite_toSet : Set G) := by
    intro z hzM
    have hz_notBF : z ∉ (B ∪ hF_fin.toFinset : Finset G) := fun hmem ↦ by
      have hsup := Finset.le_sup (f := fun u ↦ X.dist 1 u) hmem
      have hrm : (B ∪ hF_fin.toFinset).sup (fun u ↦ X.dist 1 u) ≤
          max R ((B ∪ hF_fin.toFinset).sup fun u ↦ X.dist 1 u) := le_max_right _ _
      omega
    have hz_notB : z ∉ (B : Set G) := fun hb ↦
      hz_notBF (Finset.mem_union_left _ (Finset.mem_coe.mp hb))
    have hz_notF : z ∉ F := fun hf ↦
      hz_notBF (Finset.mem_union_right _ (hF_fin.mem_toFinset.mpr hf))
    let Dz := X.componentComplMk hz_notB
    have hDz_inf : (Dz : Set G).Infinite := by
      by_contra hDz_inf_not
      exact hz_notF (Set.mem_iUnion.mpr
        ⟨⟨Dz, Set.not_infinite.mp hDz_inf_not⟩, X.componentComplMk_mem hz_notB⟩)
    have hC₀_inf : (ω₀.endComponent B.finite_toSet : Set G).Infinite := by
      rw [← SimpleGraph.GraphEnd.toEnd_component]
      exact SimpleGraph.«end».component_infinite ω₀.toEnd B
    have hC₁_inf : (ω₁.endComponent B.finite_toSet : Set G).Infinite := by
      rw [← SimpleGraph.GraphEnd.toEnd_component]
      exact SimpleGraph.«end».component_infinite ω₁.toEnd B
    rcases infinite_componentCompl_eq_or_eq_of_endCount_eq_two hendX hC₀_inf hC₁_inf hDz_inf
        hC_ne with h0 | h1
    · exact Or.inl (h0 ▸ X.componentComplMk_mem hz_notB)
    · exact Or.inr (h1 ▸ X.componentComplMk_mem hz_notB)
  have hex_g : ∃ g : H_fix, R + M < X.dist 1 g.1 := by
    by_contra hle; push Not at hle
    have hfin_univ : (Set.univ : Set H_fix).Finite :=
      ((hconn.finite_dist_le 1 (R + M)).preimage Subtype.val_injective.injOn).subset
        fun h _ ↦ hle h
    exact Set.infinite_univ hfin_univ
  obtain ⟨⟨g, hg_ker⟩, hg_far⟩ := hex_g
  have hg_far' : R + M < X.dist 1 g := hg_far
  have hfix : ∀ ω : X.GraphEnd, mapGraphEnd (SimpleGraph.rightCayleyMulRightIso S g) ω = ω := by
    intro ω
    have hginv : φ g⁻¹ = 1 := H_fix.inv_mem hg_ker
    have happ := Equiv.Perm.ext_iff.mp hginv ω
    simpa [φ, rightCayleyEndPermHom] using happ
  have hg_dist : ∀ u ∈ B, u * g ∉ B := fun u hu hug ↦ by
    have huR : X.dist 1 u ≤ R := (hB_mem u).mp hu
    have hugR : X.dist 1 (u * g) ≤ R := (hB_mem (u * g)).mp hug
    have hug_g : X.dist g (u * g) = X.dist 1 u := by
      have h := SimpleGraph.dist_rightCayley_mul_right S g 1 u
      rwa [one_mul] at h
    have hug_g' : X.dist (u * g) g = X.dist 1 u :=
      SimpleGraph.dist_comm (u := u * g) (v := g) ▸ hug_g
    have htri : X.dist 1 g ≤ X.dist 1 (u * g) + X.dist (u * g) g :=
      hconn.dist_triangle (u := 1) (v := u * g) (w := g)
    omega
  rcases houtside_BF g (by omega) with hg₀ | hg₁
  · obtain ⟨hfi, hcyc, hinf⟩ := finiteIndex_zpowers_of_end_nesting hS hendX B hB_mem ω₀ ω₁ hC_ne
      g (hfix ω₀) (hfix ω₁) hg_dist hg₀
    exact ⟨Subgroup.zpowers g, hfi, hcyc, hinf⟩
  · obtain ⟨hfi, hcyc, hinf⟩ := finiteIndex_zpowers_of_end_nesting hS hendX B hB_mem ω₁ ω₀
      hC_ne.symm g (hfix ω₁) (hfix ω₀) hg_dist hg₁
    exact ⟨Subgroup.zpowers g, hfi, hcyc, hinf⟩

/-- Every group `G` with `Group.pairEndCount G ⊥ = 2` is virtually free. -/
theorem isVirtuallyFree_of_pairEndCount_eq_two {G : Type*} [Group G]
    (hend : pairEndCount G ⊥ = 2) : IsVirtuallyFree G := by
  obtain ⟨H, hfi, ⟨⟨x, hx⟩⟩, hinf⟩ := exists_finiteIndex_isCyclic_of_pairEndCount_eq_two hend
  let _ : H.FiniteIndex := hfi
  let f : Multiplicative ℤ →* H := zpowersHom H x
  have hsurj : Function.Surjective f := fun y ↦ by obtain ⟨k, hk⟩ := hx y; exact ⟨.ofAdd k, hk⟩
  have hinj : Function.Injective f := by
    by_contra hnot_inj
    obtain ⟨m₁, m₂, hm_eq, hm_ne⟩ := Function.not_injective_iff.mp hnot_inj
    let m : Multiplicative ℤ := m₁⁻¹ * m₂
    have hm1 : m ≠ 1 := fun h1 ↦ hm_ne (inv_mul_eq_one.mp h1)
    have hm_ker : f m = 1 := by simp [m, map_mul, map_inv, hm_eq]
    have hm0 : Multiplicative.toAdd m ≠ 0 := fun h0 ↦ hm1 (Multiplicative.toAdd.injective h0)
    let d : ℕ := (Multiplicative.toAdd m).natAbs
    have hd_pos : 0 < d := Int.natAbs_pos.mpr hm0
    have _ : NeZero d := ⟨hd_pos.ne'⟩
    have hpow : x ^ d = 1 := by
      have hzpow : x ^ Multiplicative.toAdd m = 1 := hm_ker
      rcases le_or_gt 0 (Multiplicative.toAdd m) with hpos | hneg
      · rwa [← zpow_natCast, Int.natAbs_of_nonneg hpos]
      · have hneg' : x ^ (-Multiplicative.toAdd m) = 1 := by rw [zpow_neg, hzpow, inv_one]
        rwa [← zpow_natCast, Int.ofNat_natAbs_of_nonpos hneg.le]
    have hfinH : Finite H := by
      refine Finite.of_surjective (fun r : Fin d ↦ x ^ (r.1 : ℕ)) fun y ↦ ?_
      obtain ⟨k, rfl⟩ := hx y
      have hmod_lt : k % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hd_pos)
      have hmod_nn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (by exact_mod_cast hd_pos.ne')
      refine ⟨⟨(k % (d : ℤ)).toNat, by omega⟩, ?_⟩
      dsimp only
      have hdiv : k = (d : ℤ) * (k / (d : ℤ)) + k % (d : ℤ) := (Int.mul_ediv_add_emod k d).symm
      conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hpow, one_zpow,
        one_mul, ← Int.toNat_of_nonneg hmod_nn, zpow_natCast]
    exact _root_.not_finite H
  exact isVirtuallyFree_of_finiteIndex_mulEquiv_multiplicative_int H
    (MulEquiv.ofBijective f ⟨hinj, hsurj⟩)

/-- **Multi-ended non-elementary hyperbolic groups have at least `3` ends** (proved under standard
Lean axioms): if `G` is a non-elementary word-hyperbolic group
(`Group.IsNonElementaryWordHyperbolic G`) that is not one-ended (`¬ Group.IsOneEnded G`), then
`3 ≤ Group.pairEndCount G ⊥`. -/
theorem three_le_pairEndCount_of_isNonElementaryWordHyperbolic_of_not_isOneEnded {G : Type*}
    [Group G] (hG : IsNonElementaryWordHyperbolic G) (hnot1 : ¬ IsOneEnded G) :
    3 ≤ pairEndCount G ⊥ := by
  have hInf : Infinite G := by
    by_contra hfin
    have _ : Finite G := not_infinite_iff_finite.mp hfin
    exact not_isNonElementaryWordHyperbolic_of_finite G hG
  obtain ⟨S, hS, -⟩ := isNonElementaryWordHyperbolic_iff.mp hG
  let X := SimpleGraph.rightCayley S
  let _ : X.LocallyFinite := SimpleGraph.locallyFiniteRightCayley hS.finite
  have hconn : X.Connected := SimpleGraph.connected_rightCayley ⟨hS.inv_eq_self, hS.closure_eq_top⟩
  let _ : Fact X.Preconnected := ⟨hconn.preconnected⟩
  have hpair_eq : pairEndCount G ⊥ = X.endCount := by
    rw [pairEndCount_eq_endCount_cosetSchreier ⊥ hS.finite hS.closure_eq_top,
      (SimpleGraph.cosetSchreierBotIsoRightCayley S).endCount_eq]
  have hge1 : 1 ≤ pairEndCount G ⊥ := hpair_eq ▸ SimpleGraph.one_le_endCount_of_infinite X
  have hne1 : pairEndCount G ⊥ ≠ 1 := by rwa [isOneEnded_iff] at hnot1
  have hne2 : pairEndCount G ⊥ ≠ 2 := fun h2 ↦ by
    obtain ⟨H, hfi, hcyc, -⟩ := exists_finiteIndex_isCyclic_of_pairEndCount_eq_two h2
    let _ : H.FiniteIndex := hfi
    let _ : IsCyclic H := hcyc
    exact not_isNonElementaryWordHyperbolic_of_isCyclic H
      ((isNonElementaryWordHyperbolic_subgroup_iff H).mpr hG)
  rcases eq_top_or_lt_top (pairEndCount G ⊥) with htop | hlt
  · rw [htop]; exact le_top
  · lift pairEndCount G ⊥ to ℕ using hlt.ne with n hn
    have hn1 : 1 ≤ n := by exact_mod_cast hge1
    have hn_ne1 : n ≠ 1 := fun h ↦ hne1 (by simp [h])
    have hn_ne2 : n ≠ 2 := fun h ↦ hne2 (by simp [h])
    exact_mod_cast (show 3 ≤ n by omega)

end Group

end HopfTwoEnded
