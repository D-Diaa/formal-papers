module

public import PaperLib.AlgebraicGeometry.SurfaceSingularity.RationalPoincare

/-!
# Tree-Branch Poincaré Inversion on Rational Resolution Graphs

Pure (standard Lean axioms) proof of Campillo–Delgado–Gusein-Zade's tree-branch inversion theorem
for rational normal surface singularity resolution graphs:

* Tree decomposition at a root vertex `u` into acyclic branch components `branchComp H u w`
  (`TreeBranches`).
* Inductive evaluation of the rooted branch-cycle binomial sum (`branchSum_eq_ite_nonempty`) via
  upward closure along `lipmanClosure (basisCycle w')` and `sum_pi_filter_negOnePowChoose`.
* Interval-sum and Möbius-inversion formulas equating `mobiusCoeff (fun l ↦ χ(lipmanClosure l))`
  with `G.integralPoincareCoeff` (`sum_lipmanConeInterval_integralPoincareCoeff_eq_sub`,
  `cycleEuler_eq_sum_lipmanConeNotGe_integralPoincareCoeff`,
  `mobiusCoeff_cycleEuler_lipmanClosure_eq_integralPoincareCoeff`).

## Main declarations

* `AlgebraicGeometry.ResolutionGraph.sum_lipmanConeInterval_integralPoincareCoeff_eq_sub`
* `AlgebraicGeometry.ResolutionGraph.cycleEuler_eq_sum_lipmanConeNotGe_integralPoincareCoeff`
* `AlgebraicGeometry.ResolutionGraph.mobiusCoeff_cycleEuler_lipmanClosure_eq_integralPoincareCoeff`
-/

public section

namespace AlgebraicGeometry

namespace ResolutionGraph

section TreeBranches

private noncomputable def adjFinset {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u : β) : Finset β := by
  classical
  exact Finset.univ.filter fun w ↦ H.dualGraph.Adj u w

private lemma mem_adjFinset {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u w : β) : w ∈ adjFinset H u ↔ H.dualGraph.Adj u w := by
  classical simp [adjFinset]

private lemma valency_eq_card_adjFinset {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hsimple : ∀ i j : β, i ≠ j → H.interMatrix i j ≤ 1) (u : β) :
    H.valency u = (adjFinset H u).card := by
  rw [H.valency_eq_card_adj u (hsimple u)]
  congr 1; ext w; simp [adjFinset]

private lemma interMatrix_eq_one_of_mem_adjFinset {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hsimple : ∀ i j : β, i ≠ j → H.interMatrix i j ≤ 1)
    {u w : β} (hw : w ∈ adjFinset H u) :
    H.interMatrix u w = 1 ∧ H.interMatrix w u = 1 := by
  have hadj := (mem_adjFinset H u w).mp hw
  have h1 : H.interMatrix u w = 1 := le_antisymm (hsimple u w hadj.ne) hadj.2
  exact ⟨h1, by rw [H.interMatrix_isSymm.apply u w]; exact h1⟩

private noncomputable def branchComp {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u w : β) : Finset β := by
  classical
  exact Finset.univ.filter fun x ↦
    ∃ (hx : x ≠ u) (hw : w ≠ u),
      (H.dualGraph.induce {z : β | z ≠ u}).Reachable ⟨w, hw⟩ ⟨x, hx⟩

private lemma notMem_branchComp_self {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u w : β) : u ∉ branchComp H u w := by
  classical simp [branchComp]

private lemma mem_branchComp_self {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u : β) {w : β} (hw : w ∈ adjFinset H u) :
    w ∈ branchComp H u w := by
  classical
  have hwu : w ≠ u := ((mem_adjFinset H u w).mp hw).ne.symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, hwu, .refl _⟩

private lemma card_branchComp_lt {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u w : β) :
    (branchComp H u w).card < Fintype.card β := by
  rw [← Finset.card_univ]
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ ?_⟩
  exact notMem_branchComp_self H u w (hsub (Finset.mem_univ u))

private lemma walk_restrict_branchComp_of_induce {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u w : β) :
    ∀ {a b : ↥{z : β | z ≠ u}},
      (H.dualGraph.induce {z : β | z ≠ u}).Walk a b →
        ∀ ha : a.1 ∈ branchComp H u w,
          ∃ hb : b.1 ∈ branchComp H u w,
            (H.restrict (branchComp H u w)).dualGraph.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩
  | a, _, .nil, ha => ⟨ha, .refl _⟩
  | a, b, .cons (v := c) hadj q, ha => by
    classical
    obtain ⟨_, hwu, hreach⟩ := (Finset.mem_filter.mp ha).2
    have hcx : c.1 ≠ u := c.2
    have hreach_c : (H.dualGraph.induce {z : β | z ≠ u}).Reachable ⟨w, hwu⟩ c :=
      hreach.trans hadj.reachable
    have hc : c.1 ∈ branchComp H u w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c.1, hcx, hwu, hreach_c⟩
    obtain ⟨hb, hq⟩ := walk_restrict_branchComp_of_induce H u w q hc
    have hadj' : (H.restrict (branchComp H u w)).dualGraph.Adj ⟨a.1, ha⟩ ⟨c.1, hc⟩ := by
      refine ⟨fun h ↦ hadj.ne (Subtype.ext
        (congrArg (Subtype.val : ↥(branchComp H u w) → β) h)), ?_⟩
      change 0 < H.interMatrix a.1 c.1
      exact hadj.2
    exact ⟨hb, hadj'.reachable.trans hq⟩

private lemma isConnected_restrict_branchComp {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u : β) {w : β} (hw : w ∈ adjFinset H u) :
    (H.restrict (branchComp H u w)).IsConnected := by
  classical
  have hwB := mem_branchComp_self H u hw
  have : Nonempty ↥(branchComp H u w) := ⟨⟨w, hwB⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hfrom : ∀ z : ↥(branchComp H u w),
      (H.restrict (branchComp H u w)).dualGraph.Reachable ⟨w, hwB⟩ z := fun z ↦ by
    obtain ⟨_, _, hreach⟩ := (Finset.mem_filter.mp z.2).2
    obtain ⟨p⟩ := hreach
    obtain ⟨_, hr⟩ := walk_restrict_branchComp_of_induce H u w p hwB
    simpa using hr
  exact (hfrom x).symm.trans (hfrom y)

private def walk_induce_ne_of_notMem_support {β : Type*} (G : SimpleGraph β) (u : β) :
    ∀ {a b : β} (p : G.Walk a b) (ha : a ≠ u) (hb : b ≠ u), u ∉ p.support →
      (G.induce {z : β | z ≠ u}).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, b, .cons (v := c) hadj q, ha, hb, hnot => by
    have hc : c ≠ u := fun hcu ↦
      hnot (by subst hcu; simp [SimpleGraph.Walk.support_cons])
    have hnotq : u ∉ q.support := fun hmem ↦
      hnot (by simp [SimpleGraph.Walk.support_cons, hmem])
    have hadj' : (G.induce {z : β | z ≠ u}).Adj ⟨_, ha⟩ ⟨c, hc⟩ := hadj
    exact .cons hadj' (walk_induce_ne_of_notMem_support G u q hc hb hnotq)

private lemma mem_branchComp_of_ne {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hH : H.IsConnected) (u : β) {x : β} (hx : x ≠ u) :
    ∃ w ∈ adjFinset H u, x ∈ branchComp H u w := by
  classical
  obtain ⟨p⟩ := hH.preconnected u x
  rcases hq_path : p.toPath with ⟨q_walk, hq⟩
  cases q_walk with
  | nil => exact absurd rfl hx
  | cons hadj rest =>
    rename_i w
    have hnodup : (u :: rest.support).Nodup := by
      have hnd := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons] at hnd
      exact hnd
    have hnot : u ∉ rest.support := (List.nodup_cons.mp hnodup).1
    have hwu : w ≠ u := hadj.ne.symm
    have hw_walk := walk_induce_ne_of_notMem_support H.dualGraph u rest hwu hx hnot
    exact ⟨w, (mem_adjFinset H u w).mpr hadj,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hwu, ⟨hw_walk⟩⟩⟩

private abbrev induceNeHom {β : Type*} (G : SimpleGraph β) (u : β) :
    G.induce {z : β | z ≠ u} →g G where
  toFun z := z.1
  map_rel' h := h

private lemma disjoint_branchComp {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hacyc : H.dualGraph.IsAcyclic) (u : β)
    {w₁ w₂ : β} (hw₁ : w₁ ∈ adjFinset H u) (hw₂ : w₂ ∈ adjFinset H u) (hne : w₁ ≠ w₂) :
    Disjoint (branchComp H u w₁) (branchComp H u w₂) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨hxu, hw₁u, ⟨p₁⟩⟩ := (Finset.mem_filter.mp hx₁).2
  obtain ⟨_, hw₂u, ⟨p₂⟩⟩ := (Finset.mem_filter.mp hx₂).2
  let q₁ := p₁.toPath
  let q₂ := p₂.toPath
  have hf_inj : Function.Injective (induceNeHom H.dualGraph u) := Subtype.val_injective
  have hmap₁ : (q₁.1.map (induceNeHom H.dualGraph u)).IsPath := q₁.2.map hf_inj
  have hmap₂ : (q₂.1.map (induceNeHom H.dualGraph u)).IsPath := q₂.2.map hf_inj
  have hu₁ : u ∉ (q₁.1.map (induceNeHom H.dualGraph u)).support := by
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    rintro ⟨z, _, hzu⟩; exact z.2 hzu
  have hu₂ : u ∉ (q₂.1.map (induceNeHom H.dualGraph u)).support := by
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    rintro ⟨z, _, hzu⟩; exact z.2 hzu
  let path₁ : H.dualGraph.Path u x :=
    ⟨.cons ((mem_adjFinset H u w₁).mp hw₁) (q₁.1.map (induceNeHom H.dualGraph u)),
      hmap₁.cons hu₁⟩
  let path₂ : H.dualGraph.Path u x :=
    ⟨.cons ((mem_adjFinset H u w₂).mp hw₂) (q₂.1.map (induceNeHom H.dualGraph u)),
      hmap₂.cons hu₂⟩
  have hpeq : path₁ = path₂ := @Subsingleton.elim _ (hacyc.subsingleton_path u x) path₁ path₂
  have h1 : path₁.1.getVert 1 = w₁ := SimpleGraph.Walk.getVert_zero _
  have h2 : path₂.1.getVert 1 = w₂ := SimpleGraph.Walk.getVert_zero _
  rw [hpeq, h2] at h1
  exact hne h1.symm

private lemma adj_crossing_branchComp {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hacyc : H.dualGraph.IsAcyclic) (u : β)
    {w x y : β} (hw : w ∈ adjFinset H u) (hx : x ∈ branchComp H u w)
    (hy : y ∉ branchComp H u w) (hadj : H.dualGraph.Adj x y) :
    x = w ∧ y = u := by
  classical
  have hyu : y = u := by
    by_contra hy_ne
    obtain ⟨hxu, hwu, ⟨p⟩⟩ := (Finset.mem_filter.mp hx).2
    have hadj_ind : (H.dualGraph.induce {z : β | z ≠ u}).Adj ⟨x, hxu⟩ ⟨y, hy_ne⟩ := hadj
    exact hy (Finset.mem_filter.mpr
      ⟨Finset.mem_univ y, hy_ne, hwu, SimpleGraph.Reachable.trans ⟨p⟩ hadj_ind.reachable⟩)
  refine ⟨?_, hyu⟩
  have hadju : H.dualGraph.Adj x u := hyu ▸ hadj
  obtain ⟨hxu, hwu, ⟨p⟩⟩ := (Finset.mem_filter.mp hx).2
  rcases hq_path : p.toPath with ⟨q_walk, hq⟩
  have hmap : (q_walk.map (induceNeHom H.dualGraph u)).IsPath :=
    hq.map Subtype.val_injective
  have huq : u ∉ (q_walk.map (induceNeHom H.dualGraph u)).support := by
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    rintro ⟨z, _, hzu⟩; exact z.2 hzu
  let path₁ : H.dualGraph.Path u x :=
    ⟨.cons ((mem_adjFinset H u w).mp hw) (q_walk.map (induceNeHom H.dualGraph u)),
      hmap.cons huq⟩
  let path₂ : H.dualGraph.Path u x :=
    ⟨.cons hadju.symm .nil, (SimpleGraph.Walk.IsPath.nil).cons (by simpa using hxu.symm)⟩
  have hlen := congrArg (fun r : H.dualGraph.Path u x ↦ r.1.length)
    (@Subsingleton.elim _ (hacyc.subsingleton_path u x) path₁ path₂)
  cases q_walk with
  | nil => exact rfl
  | cons _ _ =>
    simp only [path₁, path₂, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil,
      SimpleGraph.Walk.length_map] at hlen
    omega

private lemma interMatrix_crossing_branchComp {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hacyc : H.dualGraph.IsAcyclic)
    (hsimple : ∀ i j : β, i ≠ j → H.interMatrix i j ≤ 1) (u : β)
    {w x y : β} (hw : w ∈ adjFinset H u) (hx : x ∈ branchComp H u w)
    (hy : y ∉ branchComp H u w) :
    H.interMatrix x y = if x = w ∧ y = u then 1 else 0 := by
  have hne : x ≠ y := fun h ↦ hy (h ▸ hx)
  have hnn := H.interMatrix_offDiag_nonneg x y hne
  by_cases hpos : 0 < H.interMatrix x y
  · have hadj : H.dualGraph.Adj x y := ⟨hne, hpos⟩
    have hc := adj_crossing_branchComp H hacyc u hw hx hy hadj
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hc hnot]
    exact le_antisymm (hsimple x y hne) hpos
  · have hzero : H.interMatrix x y = 0 := by omega
    rw [hzero]; symm
    refine ite_eq_right_iff.mpr fun hc ↦ by
      have hadj : H.dualGraph.Adj x y := by
        rw [hc.1, hc.2]; exact ((mem_adjFinset H u w).mp hw).symm
      have hpos' : 0 < H.interMatrix x y := hadj.2
      omega

private lemma valency_restrict_branchComp {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hacyc : H.dualGraph.IsAcyclic)
    (hsimple : ∀ i j : β, i ≠ j → H.interMatrix i j ≤ 1) (u : β)
    {w : β} (hw : w ∈ adjFinset H u) (x : ↥(branchComp H u w)) :
    (H.restrict (branchComp H u w)).valency x + (if x.1 = w then 1 else 0) = H.valency x.1 := by
  let B := branchComp H u w
  have hsum_in :
      (H.restrict B).valency x =
        ∑ y ∈ Finset.univ.erase x.1, if y ∈ B then (H.interMatrix x.1 y).toNat else 0 := by
    rw [ResolutionGraph.valency_def, ← Finset.sum_filter (p := fun y ↦ y ∈ B)]
    refine Finset.sum_bij (fun y _ ↦ y.1) ?_ ?_ ?_ ?_
    · intro y hy
      have hyne : y.1 ≠ x.1 := fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyne, Finset.mem_univ _⟩, y.2⟩
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro y hy
      obtain ⟨hy_er, hyB⟩ := Finset.mem_filter.mp hy
      exact ⟨⟨y, hyB⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hy_er).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
    · intro y _; rfl
  have hsum_out :
      (∑ y ∈ Finset.univ.erase x.1, if y ∉ B then (H.interMatrix x.1 y).toNat else 0) =
        if x.1 = w then 1 else 0 := by
    have hrewrite :
        (∑ y ∈ Finset.univ.erase x.1, if y ∉ B then (H.interMatrix x.1 y).toNat else 0) =
          ∑ y ∈ Finset.univ.erase x.1, if y = u then (if x.1 = w then 1 else 0) else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hyB : y ∈ B
      · have hyu : y ≠ u := fun h ↦ by
          have hyB' := hyB; rw [h] at hyB'
          exact notMem_branchComp_self H u w hyB'
        simp [hyB, hyu]
      · simp only [hyB, not_false_eq_true, ↓reduceIte,
          interMatrix_crossing_branchComp H hacyc hsimple u hw x.2 hyB]
        by_cases hyu : y = u
        · subst hyu; by_cases hxw : x.1 = w <;> simp [hxw]
        · simp [hyu]
    rw [hrewrite, Finset.sum_ite_eq']
    have hu_mem : u ∈ Finset.univ.erase x.1 := Finset.mem_erase.mpr
      ⟨fun h ↦ by have hx2 := x.2; rw [← h] at hx2; exact notMem_branchComp_self H u w hx2,
        Finset.mem_univ _⟩
    simp [hu_mem]
  rw [hsum_in, ← hsum_out, ← Finset.sum_add_distrib, H.valency_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hyB : y ∈ B <;> simp [hyB]

private noncomputable def glueCycle {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u : β) (k : ℤ)
    (ys : ∀ w : β, ExceptionalCycle ↥(branchComp H u w)) : ExceptionalCycle β :=
  fun x ↦ if x = u then k else
    ∑ w ∈ adjFinset H u, if hx : x ∈ branchComp H u w then ys w ⟨x, hx⟩ else 0

private lemma glueCycle_apply_self {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u : β) (k : ℤ)
    (ys : ∀ w : β, ExceptionalCycle ↥(branchComp H u w)) :
    glueCycle H u k ys u = k := by simp [glueCycle]

private lemma glueCycle_apply_branchComp {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hacyc : H.dualGraph.IsAcyclic) (u : β) (k : ℤ)
    (ys : ∀ w : β, ExceptionalCycle ↥(branchComp H u w))
    {w x : β} (hw : w ∈ adjFinset H u) (hx : x ∈ branchComp H u w) :
    glueCycle H u k ys x = ys w ⟨x, hx⟩ := by
  have hxu : x ≠ u := fun h ↦ by
    have hx' := hx; rw [h] at hx'; exact notMem_branchComp_self H u w hx'
  simp only [glueCycle, hxu, ↓reduceIte]
  rw [Finset.sum_eq_single w]
  · simp [hx]
  · intro w' hw' hne
    have hdisj := disjoint_branchComp H hacyc u hw' hw hne
    have hnot : x ∉ branchComp H u w' := Finset.disjoint_right.mp hdisj hx
    simp [hnot]
  · intro hw_not; exact absurd hw hw_not

private lemma eq_glueCycle_restrict {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hH : H.IsConnected) (hacyc : H.dualGraph.IsAcyclic)
    (u : β) (y : ExceptionalCycle β) :
    y = glueCycle H u (y u) (fun _ x ↦ y x.1) := by
  ext x
  by_cases hxu : x = u
  · subst hxu; rw [glueCycle_apply_self]
  · obtain ⟨w, hw, hx⟩ := mem_branchComp_of_ne H hH u hxu
    rw [glueCycle_apply_branchComp H hacyc u (y u) _ hw hx]

private lemma erase_eq_biUnion_branchComp {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hH : H.IsConnected) (u : β) :
    (Finset.univ : Finset β).erase u = (adjFinset H u).biUnion (branchComp H u) := by
  ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion]
  refine ⟨fun hx ↦ mem_branchComp_of_ne H hH u hx, fun ⟨w, _, hxw⟩ h ↦ ?_⟩
  rw [h] at hxw; exact notMem_branchComp_self H u w hxw

private lemma inter_glueCycle_self {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hH : H.IsConnected) (hacyc : H.dualGraph.IsAcyclic)
    (hsimple : ∀ i j : β, i ≠ j → H.interMatrix i j ≤ 1) (u : β) (k : ℤ)
    (ys : ∀ w : β, ExceptionalCycle ↥(branchComp H u w)) :
    H.inter (glueCycle H u k ys) (basisCycle u) =
      k * H.interMatrix u u +
        ∑ w ∈ (adjFinset H u).attach, ys w.1 ⟨w.1, mem_branchComp_self H u w.2⟩ := by
  rw [H.inter_basisCycle_right, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    glueCycle_apply_self]
  congr 1
  rw [erase_eq_biUnion_branchComp H hH u, Finset.sum_biUnion, ← Finset.sum_attach (adjFinset H u)]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single w.1]
    · rw [glueCycle_apply_branchComp H hacyc u k ys w.2 (mem_branchComp_self H u w.2)]
      have him := (interMatrix_eq_one_of_mem_adjFinset H hsimple w.2).2
      rw [him, mul_one]
    · intro x hx hxw
      rw [interMatrix_crossing_branchComp H hacyc hsimple u w.2 hx
        (notMem_branchComp_self H u w.1)]
      simp [hxw]
    · intro hnot; exact absurd (mem_branchComp_self H u w.2) hnot
  · intro w₁ hw₁ w₂ hw₂ hne
    exact disjoint_branchComp H hacyc u hw₁ hw₂ hne

private lemma inter_glueCycle_branchComp {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hacyc : H.dualGraph.IsAcyclic)
    (hsimple : ∀ i j : β, i ≠ j → H.interMatrix i j ≤ 1) (u : β) (k : ℤ)
    (ys : ∀ w : β, ExceptionalCycle ↥(branchComp H u w))
    {w : β} (hw : w ∈ adjFinset H u) (v : ↥(branchComp H u w)) :
    H.inter (glueCycle H u k ys) (basisCycle v.1) =
      (H.restrict (branchComp H u w)).inter (ys w) (basisCycle v) +
        (if v.1 = w then k else 0) := by
  let B := branchComp H u w
  rw [H.inter_basisCycle_right, (H.restrict B).inter_basisCycle_right]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : β ↦ x ∈ B)]
  have hin :
      (∑ x ∈ Finset.univ.filter (fun x : β ↦ x ∈ B),
          glueCycle H u k ys x * H.interMatrix x v.1) =
        ∑ x : ↥B, ys w x * (H.restrict B).interMatrix x v := by
    refine (Finset.sum_bij (fun x _ ↦ x.1)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      fun x _ ↦ ?_).symm
    rw [glueCycle_apply_branchComp H hacyc u k ys hw x.2]; rfl
  have hout :
      (∑ x ∈ Finset.univ.filter (fun x : β ↦ ¬ x ∈ B),
          glueCycle H u k ys x * H.interMatrix x v.1) =
        if v.1 = w then k else 0 := by
    have hrewrite :
        (∑ x ∈ Finset.univ.filter (fun x : β ↦ ¬ x ∈ B),
            glueCycle H u k ys x * H.interMatrix x v.1) =
          ∑ x ∈ Finset.univ.filter (fun x : β ↦ ¬ x ∈ B),
            if x = u then (if v.1 = w then k else 0) else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxB : x ∉ B := (Finset.mem_filter.mp hx).2
      rw [H.interMatrix_isSymm.apply v.1 x,
        interMatrix_crossing_branchComp H hacyc hsimple u hw v.2 hxB]
      by_cases hxu : x = u
      · subst hxu; rw [glueCycle_apply_self]
        by_cases hvw : v.1 = w <;> simp [hvw]
      · simp [hxu]
    rw [hrewrite, Finset.sum_ite_eq']
    have hu_not : u ∉ B := notMem_branchComp_self H u w
    simp [hu_not]
  rw [hin, hout]

private lemma lipmanClosure_basisCycle_root_eq_one {β : Type*} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hrat : H.IsRational) (u : β)
    {w : β} (hw : w ∈ adjFinset H u) :
    let B := branchComp H u w
    let w' : ↥B := ⟨w, mem_branchComp_self H u hw⟩
    ((H.restrict B).lipmanClosure (basisCycle w')) w' = 1 := by
  intro B w'
  let H_w := H.restrict B
  let Δ := H_w.lipmanClosure (basisCycle w')
  have hsphere := H.isRationalHomologySphere_of_isRational hrat
  have hle1 : 1 ≤ Δ w' := by
    have := H_w.le_lipmanClosure (basisCycle w') w'
    simpa [basisCycle_apply] using this
  have hge1 : Δ w' ≤ 1 := by
    let Δ_ext : ExceptionalCycle β := fun x ↦ if hx : x ∈ B then Δ ⟨x, hx⟩ else 0
    have hpos : 0 < Δ_ext + basisCycle u := by
      refine ⟨fun x ↦ ?_, fun hle ↦ ?_⟩
      · have hdx : 0 ≤ Δ_ext x := by
          dsimp only [Δ_ext]; split_ifs with hx
          · exact H_w.lipmanClosure_nonneg _ ⟨x, hx⟩
          · exact le_rfl
        exact add_nonneg hdx (basisCycle_nonneg u x)
      · have h0 := hle u
        have hdu : Δ_ext u = 0 :=
          dite_eq_right_iff.mpr fun hu ↦ absurd hu (notMem_branchComp_self H u w)
        simp only [Pi.add_apply, hdu, basisCycle_apply, ↓reduceIte, Pi.zero_apply] at h0
        omega
    have hrat_D := hrat (Δ_ext + basisCycle u) hpos
    rw [H.cycleEuler_add_basisCycle Δ_ext u, hsphere.1 u] at hrat_D
    have hce_ext : H.cycleEuler Δ_ext = H_w.cycleEuler Δ := (H.cycleEuler_restrict B Δ).symm
    have hce_Δ : H_w.cycleEuler Δ = 1 := by
      have hc := H_w.cycleEuler_lipmanClosure_add_basisCycle (hrat.restrict B)
        H_w.zero_mem_lipmanCone w'
      rw [zero_add, H_w.cycleEuler_basisCycle w', H.restrict_genus, hsphere.1 w] at hc
      exact hc
    have hinter : H.inter Δ_ext (basisCycle u) = Δ w' := by
      rw [H.inter_basisCycle_right, ← Finset.sum_subset (Finset.subset_univ B)
        (fun x _ hx ↦ by simp [Δ_ext, hx]), ← Finset.sum_coe_sort B]
      rw [Finset.sum_eq_single w']
      · simp only [Δ_ext, w'.2, ↓reduceDIte]
        have him := (interMatrix_eq_one_of_mem_adjFinset H hsphere.2.1 hw).2
        rw [show Δ ⟨w'.1, w'.2⟩ = Δ w' from rfl, show (w' : β) = w from rfl, him, mul_one]
      · intro x _ hxw
        simp only [Δ_ext, x.2, ↓reduceDIte]
        have him := interMatrix_crossing_branchComp H hsphere.2.2 hsphere.2.1 u hw x.2
          (notMem_branchComp_self H u w)
        have hne : x.1 ≠ w := fun h ↦ hxw (Subtype.ext h)
        simp [him, hne]
      · intro hnot; exact absurd (Finset.mem_univ w') hnot
    omega
  exact le_antisymm hge1 hle1

end TreeBranches

section BranchPoincareInduction

universe u

private lemma inter_smul_left {ι : Type u} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (c : ℤ) (A B : ι → ℤ) :
    G.inter (c • A) B = c * G.inter A B := by
  simp only [inter_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private noncomputable def branchCoordBound {β : Type u} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u : β) (s : β → ℤ) : ℤ :=
  let Smax : ℤ := ∑ v : β, ((s v).toNat : ℤ)
  let Dmax : ℤ := 1 + Finset.univ.sup' ⟨u, Finset.mem_univ u⟩
    fun v : β ↦ ((-H.interMatrix v v).toNat : ℤ)
  (fun B : ℤ ↦ Dmax * B + Smax)^[Fintype.card β] 0

private lemma branchCoord_le_bound_of_walk {β : Type u} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u : β) (s : β → ℤ) (y : ExceptionalCycle β)
    (hy_nn : ∀ x, 0 ≤ y x) (hy_le : ∀ x, H.inter y (basisCycle x) ≤ s x) :
    let Smax : ℤ := ∑ v : β, ((s v).toNat : ℤ)
    let Dmax : ℤ := 1 + Finset.univ.sup' ⟨u, Finset.mem_univ u⟩
      fun v : β ↦ ((-H.interMatrix v v).toNat : ℤ)
    let step : ℤ → ℤ := fun B ↦ Dmax * B + Smax
    ∀ {a b : β} (p : H.dualGraph.Walk a b) {B : ℤ}, 0 ≤ B → y a ≤ B →
      y b ≤ (step^[p.length]) B := by
  intro Smax Dmax step a b p
  have hS_nn : 0 ≤ Smax := Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
  have hD_ge : 1 ≤ Dmax := by
    have hsup : 0 ≤ Finset.univ.sup' ⟨u, Finset.mem_univ u⟩
        fun v : β ↦ ((-H.interMatrix v v).toNat : ℤ) :=
      le_trans (Int.natCast_nonneg _)
        (Finset.le_sup' (fun v : β ↦ ((-H.interMatrix v v).toNat : ℤ)) (Finset.mem_univ u))
    omega
  induction p with
  | nil => intro B _ hya; simpa using hya
  | @cons a c b hadj q ih =>
    intro B hB hya
    have hdiag : -H.interMatrix a a ≤ Dmax := by
      have h1 : ((-H.interMatrix a a).toNat : ℤ) ≤ Finset.univ.sup' ⟨u, Finset.mem_univ u⟩
          fun v : β ↦ ((-H.interMatrix v v).toNat : ℤ) :=
        Finset.le_sup' (fun v : β ↦ ((-H.interMatrix v v).toNat : ℤ)) (Finset.mem_univ a)
      omega
    have hsa : s a ≤ Smax :=
      le_trans (by omega : s a ≤ ((s a).toNat : ℤ))
        (Finset.single_le_sum (fun _ _ ↦ Int.natCast_nonneg _) (Finset.mem_univ a))
    have hsplit : H.inter y (basisCycle a) =
        y a * H.interMatrix a a + ∑ x ∈ Finset.univ.erase a, y x * H.interMatrix x a := by
      rw [H.inter_basisCycle_right, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hca_le : y c * H.interMatrix c a ≤
        ∑ x ∈ Finset.univ.erase a, y x * H.interMatrix x a :=
      Finset.single_le_sum
        (fun x hx ↦ mul_nonneg (hy_nn x)
          (H.interMatrix_offDiag_nonneg x a (Finset.mem_erase.mp hx).1))
        (Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ c⟩)
    have hca1 : 1 ≤ H.interMatrix c a := by
      rw [H.interMatrix_isSymm.apply a c]; exact hadj.2
    have hyc1 : y c ≤ y c * H.interMatrix c a := le_mul_of_one_le_right (hy_nn c) hca1
    have hmul : y a * (-H.interMatrix a a) ≤ Dmax * B :=
      (mul_le_mul hya hdiag (by have := H.interMatrix_diag_neg a; omega) (by omega)).trans_eq
        (mul_comm B Dmax)
    have hle_step : y c ≤ step B := by
      have hle_sa := hy_le a
      have heq : y a * (-H.interMatrix a a) = -(y a * H.interMatrix a a) := by ring
      dsimp only [step]
      omega
    have hB1 : 0 ≤ step B := add_nonneg (mul_nonneg (by omega) hB) hS_nn
    simpa [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply] using ih hB1 hle_step

private lemma branchCoord_le_branchCoordBound {β : Type u} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hH : H.IsConnected) (u : β) (s : β → ℤ)
    (y : ExceptionalCycle β) (hy_nn : ∀ x, 0 ≤ y x) (hy_u : y u = 0)
    (hy_le : ∀ x, H.inter y (basisCycle x) ≤ s x) (x : β) :
    y x ≤ branchCoordBound H u s := by
  let Smax : ℤ := ∑ v : β, ((s v).toNat : ℤ)
  let Dmax : ℤ := 1 + Finset.univ.sup' ⟨u, Finset.mem_univ u⟩
    fun v : β ↦ ((-H.interMatrix v v).toNat : ℤ)
  let step : ℤ → ℤ := fun B ↦ Dmax * B + Smax
  have hS_nn : 0 ≤ Smax := Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
  have hD_ge : 1 ≤ Dmax := by
    have hsup : 0 ≤ Finset.univ.sup' ⟨u, Finset.mem_univ u⟩
        fun v : β ↦ ((-H.interMatrix v v).toNat : ℤ) :=
      le_trans (Int.natCast_nonneg _)
        (Finset.le_sup' (fun v : β ↦ ((-H.interMatrix v v).toNat : ℤ)) (Finset.mem_univ u))
    omega
  have hstep_mono : ∀ ⦃a b : ℤ⦄, a ≤ b → step a ≤ step b := fun a b hab ↦ by
    dsimp only [step]; nlinarith
  have hstep_nn : ∀ n : ℕ, 0 ≤ (step^[n]) 0 := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact add_nonneg (mul_nonneg (by omega) ih) hS_nn
  have hstep_le : ∀ {m n : ℕ}, m ≤ n → (step^[m]) 0 ≤ (step^[n]) 0 := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      refine ih.trans ?_
      have hn := hstep_nn (m + k)
      dsimp only [step]
      nlinarith
  obtain ⟨p⟩ := hH.preconnected u x
  let q := p.toPath
  have hbound := branchCoord_le_bound_of_walk H u s y hy_nn hy_le q.1 le_rfl (by omega)
  exact hbound.trans (hstep_le q.2.length_lt.le)

private noncomputable def branchCycleFinset {β : Type u} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u : β) (s : β → ℤ) :
    Finset (ExceptionalCycle β) := by
  classical
  exact (Fintype.piFinset fun _ : β ↦ Finset.Icc (0 : ℤ) (branchCoordBound H u s)).filter
    fun y ↦ y u = 0 ∧ ∀ x, H.inter y (basisCycle x) ≤ s x

private lemma mem_branchCycleFinset {β : Type u} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hH : H.IsConnected) (u : β) (s : β → ℤ)
    (y : ExceptionalCycle β) :
    y ∈ branchCycleFinset H u s ↔
      (∀ x, 0 ≤ y x) ∧ y u = 0 ∧ ∀ x, H.inter y (basisCycle x) ≤ s x := by
  classical
  simp only [branchCycleFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun x ↦ (h1 x).1, h2, h3⟩, fun ⟨hy_nn, hy_u, hy_le⟩ ↦ ?_⟩
  exact ⟨fun x ↦ ⟨hy_nn x, branchCoord_le_branchCoordBound H hH u s y hy_nn hy_u hy_le x⟩,
    hy_u, hy_le⟩

private noncomputable def branchWeight {β : Type u} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (r_u : ℤ) (u : β) (s : β → ℤ) (y : ExceptionalCycle β) : ℤ :=
  by classical
  exact ∏ x : β, negOnePowChoose (if x = u then r_u else (H.valency x : ℤ) - 2)
    (s x - H.inter y (basisCycle x)).toNat

private noncomputable def branchSum {β : Type u} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (u : β) (s : β → ℤ) : ℤ :=
  ∑ y ∈ branchCycleFinset H u s, branchWeight H ((H.valency u : ℤ) - 1) u s y

private lemma branchCycleFinset_nonempty_succ {γ : Type u} [Fintype γ] [DecidableEq γ]
    (K : ResolutionGraph γ) (hK : K.IsConnected) (r : γ)
    {Δ : ExceptionalCycle γ} (hΔ_cone : Δ ∈ K.lipmanCone) (hΔ_nn : 0 ≤ Δ) (hΔ_r : Δ r = 1)
    (s : γ → ℤ) (m : ℕ)
    (hm : (branchCycleFinset K r (fun v ↦ s v - (m : ℤ) * K.interMatrix r v)).Nonempty) :
    (branchCycleFinset K r (fun v ↦ s v - ((m + 1 : ℕ) : ℤ) * K.interMatrix r v)).Nonempty := by
  obtain ⟨z, hz⟩ := hm
  rw [mem_branchCycleFinset K hK] at hz
  refine ⟨z + Δ - basisCycle r,
    (mem_branchCycleFinset K hK r _ _).mpr ⟨fun v ↦ ?_, ?_, fun v ↦ ?_⟩⟩
  · by_cases hvr : v = r
    · subst hvr; simp [hz.2.1, hΔ_r]
    · simp only [Pi.sub_apply, Pi.add_apply, basisCycle_apply, hvr, ↓reduceIte, sub_zero]
      exact add_nonneg (hz.1 v) (hΔ_nn v)
  · simp [hz.2.1, hΔ_r]
  · have hinter : K.inter (z + Δ - basisCycle r) (basisCycle v) =
        K.inter z (basisCycle v) + K.inter Δ (basisCycle v) -
          K.inter (basisCycle r) (basisCycle v) := by
      rw [K.inter_sub_left, K.inter_add_left]
    have hz_v := hz.2.2 v
    have hΔ_v := hΔ_cone v
    rw [hinter, K.inter_basisCycle_basisCycle r v]
    push_cast; linarith

private lemma branchCycleFinset_nonempty_of_le {γ : Type u} [Fintype γ] [DecidableEq γ]
    (K : ResolutionGraph γ) (hK : K.IsConnected) (r : γ)
    {Δ : ExceptionalCycle γ} (hΔ_cone : Δ ∈ K.lipmanCone) (hΔ_nn : 0 ≤ Δ) (hΔ_r : Δ r = 1)
    (s : γ → ℤ) {m n : ℕ} (hmn : m ≤ n)
    (hm : (branchCycleFinset K r (fun v ↦ s v - (m : ℤ) * K.interMatrix r v)).Nonempty) :
    (branchCycleFinset K r (fun v ↦ s v - (n : ℤ) * K.interMatrix r v)).Nonempty := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simpa using hm
  | succ d ih =>
    rw [← add_assoc]
    exact branchCycleFinset_nonempty_succ K hK r hΔ_cone hΔ_nn hΔ_r s (m + d) (ih (by omega))

private lemma sum_branchCycleFinset_eq_sum_pi_prod {β : Type u} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hH : H.IsConnected) (hsphere : H.IsRationalHomologySphere)
    (u : β) (r_u : ℤ) (s : β → ℤ) (hsu : 0 ≤ s u) :
    let T := adjFinset H u
    let M := (s u).toNat
    let K_all := (Fintype.piFinset fun w : β ↦ if w ∈ T then Finset.range (M + 1) else {0}).filter
      fun k ↦ ∑ w ∈ T, k w ≤ M
    let H_w (w : ↥T) := H.restrict (branchComp H u w.1)
    let w' (w : ↥T) : ↥(branchComp H u w.1) := ⟨w.1, mem_branchComp_self H u w.2⟩
    let s_w (w : ↥T) (m : ℕ) (v : ↥(branchComp H u w.1)) : ℤ :=
      s v.1 - (m : ℤ) * (H_w w).interMatrix (w' w) v
    ∑ y ∈ branchCycleFinset H u s, branchWeight H r_u u s y =
      ∑ k ∈ K_all, negOnePowChoose r_u (M - ∑ w ∈ T, k w) *
        ∏ w : ↥T, branchSum (H_w w) (w' w) (s_w w (k w.1)) := by
  classical
  intro T M K_all H_w w' s_w
  let hH_w (w : ↥T) := isConnected_restrict_branchComp H u w.2
  let π : ExceptionalCycle β → (β → ℕ) := fun y w ↦ if w ∈ T then (y w).toNat else 0
  have hmaps : ∀ y ∈ branchCycleFinset H u s, π y ∈ K_all := by
    intro y hy
    rw [mem_branchCycleFinset H hH] at hy
    have hglue := eq_glueCycle_restrict H hH hsphere.2.2 u y
    have hinter_u := congrArg (fun c ↦ H.inter c (basisCycle u)) hglue
    rw [inter_glueCycle_self H hH hsphere.2.2 hsphere.2.1 u (y u), hy.2.1, zero_mul, zero_add]
      at hinter_u
    have hsum_y : H.inter y (basisCycle u) = ∑ w ∈ T, y w := by
      rw [hinter_u]
      change ∑ w ∈ T.attach, y w.1 = ∑ w ∈ T, y w
      exact Finset.sum_attach T fun w ↦ y w
    have hsum_k : ∑ w ∈ T, π y w ≤ M := by
      have hcast : ((∑ w ∈ T, π y w : ℕ) : ℤ) = ∑ w ∈ T, y w := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        simp only [π, hw, ↓reduceIte]
        exact Int.toNat_of_nonneg (hy.1 w)
      have hle_u := hy.2.2 u
      omega
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun w ↦ ?_, hsum_k⟩
    by_cases hw : w ∈ T
    · have hle : π y w ≤ M := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw).trans hsum_k
      simpa [π, hw] using Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    · simp [π, hw]
  rw [← Finset.sum_fiberwise_of_maps_to (s := branchCycleFinset H u s) (t := K_all)
    (g := π) hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_mem := Finset.mem_filter.mp hk
  have hk_T : ∀ w ∉ T, k w = 0 := fun w hw ↦ by
    have hmem := Fintype.mem_piFinset.mp hk_mem.1 w
    simpa [hw] using hmem
  let S_w (w : ↥T) : Finset (ExceptionalCycle ↥(branchComp H u w.1)) :=
    branchCycleFinset (H_w w) (w' w) (s_w w (k w.1))
  let fwd (y : ExceptionalCycle β) (_ : y ∈ (branchCycleFinset H u s).filter fun y ↦ π y = k) :
      (w : ↥T) → ↥(S_w w) := fun w ↦
    ⟨(fun v ↦ y v.1) - (k w.1 : ℤ) • basisCycle (w' w), by
      have hy_orig := Finset.mem_filter.mp ‹_›
      have hy := (mem_branchCycleFinset H hH u s y).mp hy_orig.1
      have hπ := congrFun hy_orig.2 w.1
      simp only [π, w.2, ↓reduceIte] at hπ
      have hyw : y w.1 = (k w.1 : ℤ) := by rw [← hπ]; exact (Int.toNat_of_nonneg (hy.1 w.1)).symm
      rw [mem_branchCycleFinset _ (hH_w w)]
      refine ⟨fun v ↦ ?_, ?_, fun v ↦ ?_⟩
      · by_cases hvw : v = w' w
        · subst hvw; simp [w', hyw]
        · simp [basisCycle_apply, hvw, hy.1 v.1]
      · simp [w', hyw]
      · have hglue := eq_glueCycle_restrict H hH hsphere.2.2 u y
        have hint_v := congrArg (fun c ↦ H.inter c (basisCycle v.1)) hglue
        rw [inter_glueCycle_branchComp H hsphere.2.2 hsphere.2.1 u (y u) _ w.2 v,
          hy.2.1, ite_self, add_zero] at hint_v
        have hdecomp : (fun x : ↥(branchComp H u w.1) ↦ y x.1) =
            ((fun x ↦ y x.1) - (k w.1 : ℤ) • basisCycle (w' w)) +
              (k w.1 : ℤ) • basisCycle (w' w) := by abel
        have hstep : H.inter y (basisCycle v.1) =
            (H_w w).inter ((fun x ↦ y x.1) - (k w.1 : ℤ) • basisCycle (w' w)) (basisCycle v) +
              (k w.1 : ℤ) * (H_w w).interMatrix (w' w) v := by
          rw [hint_v]; conv_lhs => rw [hdecomp]
          rw [(H_w w).inter_add_left, inter_smul_left,
            (H_w w).inter_basisCycle_basisCycle]
        have hv_le := hy.2.2 v.1
        dsimp only [H_w, s_w] at hstep ⊢; omega⟩
  have hfiber :
      (∑ y ∈ (branchCycleFinset H u s).filter fun y ↦ π y = k, branchWeight H r_u u s y) =
        ∑ ys : (w : ↥T) → ↥(S_w w),
          negOnePowChoose r_u (M - ∑ w ∈ T, k w) *
            ∏ w : ↥T, branchWeight (H_w w) (((H_w w).valency (w' w) : ℤ) - 1)
              (w' w) (s_w w (k w.1)) (ys w).1 := by
    refine Finset.sum_bij fwd (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (mem_branchCycleFinset H hH u s y₁).mp (Finset.mem_filter.mp hy₁).1
      have h2 := (mem_branchCycleFinset H hH u s y₂).mp (Finset.mem_filter.mp hy₂).1
      ext x
      by_cases hxu : x = u
      · subst hxu; rw [h1.2.1, h2.2.1]
      · obtain ⟨w, hw, hx⟩ := mem_branchComp_of_ne H hH u hxu
        have heqw := congrArg (fun f : (w : ↥T) → ↥(S_w w) ↦ (f ⟨w, hw⟩).1 ⟨x, hx⟩) heq
        simp only [fwd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at heqw
        omega
    · intro ys _
      let branchFun : ∀ w : β, ExceptionalCycle ↥(branchComp H u w) := fun w ↦
        if hw : w ∈ T then (ys ⟨w, hw⟩).1 + (k w : ℤ) • basisCycle (w' ⟨w, hw⟩) else 0
      let y : ExceptionalCycle β := glueCycle H u 0 branchFun
      have hy_branch : ∀ (w : ↥T) (v : ↥(branchComp H u w.1)),
          y v.1 = (ys w).1 v + (k w.1 : ℤ) * basisCycle (w' w) v := fun w v ↦ by
        simp only [y, branchFun, glueCycle_apply_branchComp H hsphere.2.2 u 0 _ w.2 v.2,
          w.2, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hy_u : y u = 0 := glueCycle_apply_self H u 0 _
      have hy_nn : ∀ x, 0 ≤ y x := fun x ↦ by
        by_cases hxu : x = u
        · subst hxu; rw [hy_u]
        · obtain ⟨w, hw, hx⟩ := mem_branchComp_of_ne H hH u hxu
          have hmem := (mem_branchCycleFinset (H_w ⟨w, hw⟩) (hH_w ⟨w, hw⟩) (w' ⟨w, hw⟩)
            (s_w ⟨w, hw⟩ (k w)) (ys ⟨w, hw⟩).1).mp (ys ⟨w, hw⟩).2
          rw [show x = (⟨x, hx⟩ : ↥(branchComp H u w)).1 from rfl, hy_branch ⟨w, hw⟩ ⟨x, hx⟩]
          exact add_nonneg (hmem.1 ⟨x, hx⟩)
            (mul_nonneg (Int.natCast_nonneg _) (basisCycle_nonneg _ _))
      have hy_π : π y = k := by
        ext w
        by_cases hw : w ∈ T
        · have hmem := (mem_branchCycleFinset (H_w ⟨w, hw⟩) (hH_w ⟨w, hw⟩) (w' ⟨w, hw⟩)
            (s_w ⟨w, hw⟩ (k w)) (ys ⟨w, hw⟩).1).mp (ys ⟨w, hw⟩).2
          have hyw : y w = (k w : ℤ) := by
            conv_lhs => rw [show w = (w' ⟨w, hw⟩).1 from rfl, hy_branch ⟨w, hw⟩ (w' ⟨w, hw⟩)]
            have hr0 : (ys ⟨w, hw⟩).1 (w' ⟨w, hw⟩) = 0 := hmem.2.1
            simp only [hr0, basisCycle_apply, ↓reduceIte, mul_one, zero_add]
          simp [π, hw, hyw]
        · simp [π, hw, hk_T w hw]
      have hy_le : ∀ x, H.inter y (basisCycle x) ≤ s x := fun x ↦ by
        by_cases hxu : x = u
        · rw [hxu, show y = glueCycle H u 0 branchFun from rfl,
            inter_glueCycle_self H hH hsphere.2.2 hsphere.2.1 u 0, zero_mul, zero_add]
          have hsum_eq : ∑ w ∈ T.attach,
              branchFun w.1 ⟨w.1, mem_branchComp_self H u w.2⟩ = ∑ w ∈ T, (k w : ℤ) := by
            rw [← Finset.sum_attach T fun w ↦ (k w : ℤ)]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            have hmem := (mem_branchCycleFinset (H_w w) (hH_w w) (w' w) (s_w w (k w.1))
              (ys w).1).mp (ys w).2
            simp only [branchFun, w.2, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hr0 : (ys w).1 ⟨w.1, mem_branchComp_self H u w.2⟩ = 0 := hmem.2.1
            simp only [hr0, basisCycle_apply, w', ↓reduceIte, mul_one, zero_add]
          rw [hsum_eq, ← Nat.cast_sum]
          have hkm := hk_mem.2
          omega
        · obtain ⟨w, hw, hx⟩ := mem_branchComp_of_ne H hH u hxu
          have hmem := (mem_branchCycleFinset (H_w ⟨w, hw⟩) (hH_w ⟨w, hw⟩) (w' ⟨w, hw⟩)
            (s_w ⟨w, hw⟩ (k w)) (ys ⟨w, hw⟩).1).mp (ys ⟨w, hw⟩).2
          rw [show y = glueCycle H u 0 branchFun from rfl,
            show x = (⟨x, hx⟩ : ↥(branchComp H u w)).1 from rfl,
            inter_glueCycle_branchComp H hsphere.2.2 hsphere.2.1 u 0 _ hw ⟨x, hx⟩,
            ite_self, add_zero]
          have hbf : branchFun w =
              (ys ⟨w, hw⟩).1 + (k w : ℤ) • basisCycle (w' ⟨w, hw⟩) := by
            dsimp only [branchFun, T]; split_ifs; rfl
          rw [hbf, (H_w ⟨w, hw⟩).inter_add_left, inter_smul_left,
            (H_w ⟨w, hw⟩).inter_basisCycle_basisCycle]
          have hle := hmem.2.2 ⟨x, hx⟩
          dsimp only [s_w] at hle
          change (H_w ⟨w, hw⟩).inter (ys ⟨w, hw⟩).1 (basisCycle ⟨x, hx⟩) +
            (k w : ℤ) * (H_w ⟨w, hw⟩).interMatrix (w' ⟨w, hw⟩) ⟨x, hx⟩ ≤ s x
          linarith
      refine ⟨y, Finset.mem_filter.mpr ⟨(mem_branchCycleFinset H hH u s y).mpr
        ⟨hy_nn, hy_u, hy_le⟩, hy_π⟩, funext fun w ↦ Subtype.ext (funext fun v ↦ ?_)⟩
      simp only [fwd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hy_branch w v]
      simp
    · intro y hy
      have hy_orig := Finset.mem_filter.mp hy
      have hy_mem := (mem_branchCycleFinset H hH u s y).mp hy_orig.1
      have hglue := eq_glueCycle_restrict H hH hsphere.2.2 u y
      have hπ_u : H.inter y (basisCycle u) = ∑ w ∈ T, (k w : ℤ) := by
        have hinter_u := congrArg (fun c ↦ H.inter c (basisCycle u)) hglue
        rw [inter_glueCycle_self H hH hsphere.2.2 hsphere.2.1 u (y u), hy_mem.2.1, zero_mul,
          zero_add] at hinter_u
        rw [hinter_u, ← Finset.sum_attach T fun w ↦ (k w : ℤ)]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hπw := congrFun hy_orig.2 w.1
        dsimp only [π] at hπw
        have hwT : w.1 ∈ T := w.2
        simp only [hwT, ↓reduceIte] at hπw
        rw [← hπw, Int.toNat_of_nonneg (hy_mem.1 w.1)]
      dsimp only [branchWeight]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), ite_eq_left_iff.mpr (by simp),
        hπ_u, show (s u - ∑ w ∈ T, (k w : ℤ)).toNat = M - ∑ w ∈ T, k w by
          rw [← Nat.cast_sum]; omega]
      congr 1
      rw [erase_eq_biUnion_branchComp H hH u, Finset.prod_biUnion
        (fun w₁ hw₁ w₂ hw₂ hne ↦ disjoint_branchComp H hsphere.2.2 u hw₁ hw₂ hne)]
      rw [← Finset.prod_attach T]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [← Finset.prod_coe_sort (branchComp H u w.1)]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hxu : v.1 ≠ u := fun h ↦ by
        have hv2 := v.2; rw [h] at hv2; exact notMem_branchComp_self H u w.1 hv2
      have hval := valency_restrict_branchComp H hsphere.2.2 hsphere.2.1 u w.2 v
      dsimp only [H_w, w'] at hval ⊢
      have hexp : (if v.1 = u then r_u else (H.valency v.1 : ℤ) - 2) =
          if v = ⟨w.1, mem_branchComp_self H u w.2⟩ then
            ((H.restrict (branchComp H u w.1)).valency ⟨w.1, mem_branchComp_self H u w.2⟩ : ℤ) - 1
          else ((H.restrict (branchComp H u w.1)).valency v : ℤ) - 2 := by
        simp only [hxu, ↓reduceIte]
        by_cases hvw : v = ⟨w.1, mem_branchComp_self H u w.2⟩
        · subst hvw; simp only [↓reduceIte] at hval ⊢; omega
        · have hne1 : v.1 ≠ w.1 := fun h ↦ hvw (Subtype.ext h)
          simp only [hvw, hne1, ↓reduceIte, add_zero] at hval ⊢; omega
      have hint_v := congrArg (fun c ↦ H.inter c (basisCycle v.1)) hglue
      rw [inter_glueCycle_branchComp H hsphere.2.2 hsphere.2.1 u (y u) _ w.2 v,
        hy_mem.2.1, ite_self, add_zero] at hint_v
      have hdiff : s v.1 - H.inter y (basisCycle v.1) =
          s_w w (k w.1) v - (H_w w).inter ((fwd y hy w).1) (basisCycle v) := by
        dsimp only [fwd, s_w]
        rw [hint_v, (H_w w).inter_sub_left, inter_smul_left,
          (H_w w).inter_basisCycle_basisCycle]
        ring
      rw [hexp, hdiff]
  rw [hfiber, ← Finset.mul_sum]
  congr 1
  symm
  dsimp only [branchSum]
  have hprod_eq : (∏ w : ↥T, ∑ y ∈ S_w w,
      branchWeight (H_w w) (((H_w w).valency (w' w) : ℤ) - 1) (w' w) (s_w w (k w.1)) y) =
      ∑ ys : (w : ↥T) → ↥(S_w w),
        ∏ w : ↥T, branchWeight (H_w w) (((H_w w).valency (w' w) : ℤ) - 1)
          (w' w) (s_w w (k w.1)) (ys w).1 := by
    conv_lhs => arg 2; ext w; rw [← Finset.sum_coe_sort (S_w w)]
    exact Fintype.prod_sum fun w (y : ↥(S_w w)) ↦
      branchWeight (H_w w) (((H_w w).valency (w' w) : ℤ) - 1) (w' w) (s_w w (k w.1)) y.1
  exact hprod_eq

private lemma branchSum_eq_ite_nonempty {β : Type u} [Fintype β] [DecidableEq β]
    (H : ResolutionGraph β) (hH : H.IsConnected) (hrat : H.IsRational) (u : β) (s : β → ℤ) :
    branchSum H u s = if (branchCycleFinset H u s).Nonempty then 1 else 0 := by
  classical
  suffices h : ∀ (n : ℕ) {γ : Type u} [Fintype γ] [DecidableEq γ]
      (K : ResolutionGraph γ) (hK : K.IsConnected) (hkrat : K.IsRational),
      Fintype.card γ ≤ n → ∀ (r : γ) (t : γ → ℤ),
        branchSum K r t = if (branchCycleFinset K r t).Nonempty then 1 else 0 from
    h (Fintype.card β) H hH hrat le_rfl u s
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ _ _ K hK hkrat hcard r t
    by_cases htr : 0 ≤ t r
    · let hsphere := K.isRationalHomologySphere_of_isRational hkrat
      let T := adjFinset K r
      let M := (t r).toNat
      let K_all := (Fintype.piFinset fun w : γ ↦
        if w ∈ T then Finset.range (M + 1) else {0}).filter fun k ↦ ∑ w ∈ T, k w ≤ M
      let K_w (w : ↥T) := K.restrict (branchComp K r w.1)
      let hK_w (w : ↥T) := isConnected_restrict_branchComp K r w.2
      let hkrat_w (w : ↥T) := hkrat.restrict (branchComp K r w.1)
      let w' (w : ↥T) : ↥(branchComp K r w.1) := ⟨w.1, mem_branchComp_self K r w.2⟩
      let t_w (w : ↥T) (m : ℕ) (v : ↥(branchComp K r w.1)) : ℤ :=
        t v.1 - (m : ℤ) * (K_w w).interMatrix (w' w) v
      have hsplit :=
        sum_branchCycleFinset_eq_sum_pi_prod K hK hsphere r ((K.valency r : ℤ) - 1) t htr
      change branchSum K r t = _ at hsplit
      have hvalT : (K.valency r : ℤ) - 1 = (T.card : ℤ) - 1 := by
        rw [valency_eq_card_adjFinset K hsphere.2.1 r]
      have hih_w : ∀ (w : ↥T) (m : ℕ),
          branchSum (K_w w) (w' w) (t_w w m) =
            if (branchCycleFinset (K_w w) (w' w) (t_w w m)).Nonempty then 1 else 0 :=
        fun w m ↦ ih (Fintype.card ↥(branchComp K r w.1))
          ((Fintype.card_coe _ ▸ card_branchComp_lt K r w.1).trans_le hcard)
          (K_w w) (hK_w w) (hkrat_w w) le_rfl (w' w) (t_w w m)
      have hprod_simp : ∀ k ∈ K_all,
          negOnePowChoose ((K.valency r : ℤ) - 1) (M - ∑ w ∈ T, k w) *
              ∏ w : ↥T, branchSum (K_w w) (w' w) (t_w w (k w.1)) =
            if ∀ w : ↥T, (branchCycleFinset (K_w w) (w' w) (t_w w (k w.1))).Nonempty
            then negOnePowChoose ((T.card : ℤ) - 1) (M - ∑ w ∈ T, k w) else 0 := by
        intro k _
        simp_rw [hih_w]
        by_cases hall : ∀ w : ↥T,
            (branchCycleFinset (K_w w) (w' w) (t_w w (k w.1))).Nonempty
        · have hprod1 : (∏ w : ↥T,
              if (branchCycleFinset (K_w w) (w' w) (t_w w (k w.1))).Nonempty
              then (1 : ℤ) else 0) = 1 :=
            Finset.prod_eq_one fun w _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall w) h
          rw [hprod1, mul_one, hvalT, ite_eq_left_iff.mpr fun h ↦ absurd hall h]
        · rw [not_forall] at hall
          obtain ⟨w₀, hw₀⟩ := hall
          have hprod0 : (∏ w : ↥T,
              if (branchCycleFinset (K_w w) (w' w) (t_w w (k w.1))).Nonempty
              then (1 : ℤ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ w₀)
              (ite_eq_right_iff.mpr fun h ↦ absurd h hw₀)
          rw [hprod0, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd (h w₀) hw₀]
      rw [hsplit, Finset.sum_congr rfl hprod_simp]
      by_cases hne : (branchCycleFinset K r t).Nonempty
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
        obtain ⟨y₀, hy₀⟩ := hne
        have hy₀_mem := (mem_branchCycleFinset K hK r t y₀).mp hy₀
        have hglue₀ := eq_glueCycle_restrict K hK hsphere.2.2 r y₀
        have hinter_u₀ := congrArg (fun c ↦ K.inter c (basisCycle r)) hglue₀
        rw [inter_glueCycle_self K hK hsphere.2.2 hsphere.2.1 r (y₀ r), hy₀_mem.2.1, zero_mul,
          zero_add] at hinter_u₀
        have hsum_k₀ : ∑ w ∈ T, (y₀ w).toNat ≤ M := by
          have hcast : ((∑ w ∈ T, (y₀ w).toNat : ℕ) : ℤ) = K.inter y₀ (basisCycle r) := by
            rw [hinter_u₀, Nat.cast_sum]
            change ∑ w ∈ T, ((y₀ w).toNat : ℤ) = ∑ w ∈ T.attach, y₀ w.1
            rw [← Finset.sum_attach T fun w ↦ ((y₀ w).toNat : ℤ)]
            exact Finset.sum_congr rfl fun w _ ↦ Int.toNat_of_nonneg (hy₀_mem.1 w.1)
          have hle := hy₀_mem.2.2 r
          omega
        have hy₀_w : ∀ w : ↥T,
            (branchCycleFinset (K_w w) (w' w) (t_w w (y₀ w.1).toNat)).Nonempty := by
          intro w
          refine ⟨(fun v ↦ y₀ v.1) - ((y₀ w.1).toNat : ℤ) • basisCycle (w' w),
            (mem_branchCycleFinset _ (hK_w w) _ _ _).mpr ⟨fun v ↦ ?_, ?_, fun v ↦ ?_⟩⟩
          · by_cases hvw : v = w' w
            · subst hvw; simp [w', Int.toNat_of_nonneg (hy₀_mem.1 w.1)]
            · simp [basisCycle_apply, hvw, hy₀_mem.1 v.1]
          · simp [w', Int.toNat_of_nonneg (hy₀_mem.1 w.1)]
          · have hint_v := congrArg (fun c ↦ K.inter c (basisCycle v.1)) hglue₀
            rw [inter_glueCycle_branchComp K hsphere.2.2 hsphere.2.1 r (y₀ r) _ w.2 v,
              hy₀_mem.2.1, ite_self, add_zero] at hint_v
            have hdecomp : (fun x : ↥(branchComp K r w.1) ↦ y₀ x.1) =
                ((fun x ↦ y₀ x.1) - ((y₀ w.1).toNat : ℤ) • basisCycle (w' w)) +
                  ((y₀ w.1).toNat : ℤ) • basisCycle (w' w) := by abel
            have hstep : K.inter y₀ (basisCycle v.1) =
                (K_w w).inter ((fun x ↦ y₀ x.1) - ((y₀ w.1).toNat : ℤ) • basisCycle (w' w))
                  (basisCycle v) + ((y₀ w.1).toNat : ℤ) * (K_w w).interMatrix (w' w) v := by
              rw [hint_v]; conv_lhs => rw [hdecomp]
              rw [(K_w w).inter_add_left, inter_smul_left,
                (K_w w).inter_basisCycle_basisCycle]
            have hv_le := hy₀_mem.2.2 v.1
            dsimp only [K_w, t_w] at hstep ⊢; omega
        have hex_w : ∀ w : ↥T, ∃ m : ℕ,
            (branchCycleFinset (K_w w) (w' w) (t_w w m)).Nonempty :=
          fun w ↦ ⟨(y₀ w.1).toNat, hy₀_w w⟩
        let m₀ : γ → ℕ := fun w ↦ if hw : w ∈ T then Nat.find (hex_w ⟨w, hw⟩) else 0
        have hm₀_eq : ∀ w (hw : w ∈ T), m₀ w = Nat.find (hex_w ⟨w, hw⟩) := fun w hw ↦ by
          dsimp only [m₀]; split_ifs; rfl
        have hm₀_le_y₀ : ∀ w ∈ T, m₀ w ≤ (y₀ w).toNat := fun w hw ↦ by
          rw [hm₀_eq w hw]; exact Nat.find_le (hy₀_w ⟨w, hw⟩)
        have hm₀_sum_le : ∑ w ∈ T, m₀ w ≤ M :=
          (Finset.sum_le_sum fun w hw ↦ hm₀_le_y₀ w hw).trans hsum_k₀
        let M' : ℕ := M - ∑ w ∈ T, m₀ w
        have hup : ∀ (w : ↥T) (m : ℕ),
            (branchCycleFinset (K_w w) (w' w) (t_w w m)).Nonempty ↔ m₀ w.1 ≤ m := by
          intro w m
          refine ⟨fun hm ↦ ?_, fun hle ↦ ?_⟩
          · rw [hm₀_eq w.1 w.2]; exact Nat.find_le hm
          · have hmin_ne :
                (branchCycleFinset (K_w w) (w' w) (t_w w (m₀ w.1))).Nonempty := by
              rw [hm₀_eq w.1 w.2]; exact Nat.find_spec (hex_w w)
            have hΔ1 := lipmanClosure_basisCycle_root_eq_one K hkrat r w.2
            exact branchCycleFinset_nonempty_of_le (K_w w) (hK_w w) (w' w)
              ((K_w w).lipmanClosure_mem_lipmanCone _) ((K_w w).lipmanClosure_nonneg _)
              hΔ1 (fun v ↦ t v.1) hle hmin_ne
        have hall_iff : ∀ k : γ → ℕ, (∀ w : ↥T,
            (branchCycleFinset (K_w w) (w' w) (t_w w (k w.1))).Nonempty) ↔
            (∀ w ∈ T, m₀ w ≤ k w) := fun k ↦
          ⟨fun h w hw ↦ (hup ⟨w, hw⟩ (k w)).mp (h ⟨w, hw⟩),
            fun h w ↦ (hup w (k w.1)).mpr (h w.1 w.2)⟩
        have hfilt_eq :
            (∑ k ∈ K_all,
              if ∀ w : ↥T, (branchCycleFinset (K_w w) (w' w) (t_w w (k w.1))).Nonempty
              then negOnePowChoose ((T.card : ℤ) - 1) (M - ∑ w ∈ T, k w) else 0) =
            ∑ k ∈ K_all.filter (fun k ↦ ∀ w ∈ T, m₀ w ≤ k w),
              negOnePowChoose ((T.card : ℤ) - 1) (M - ∑ w ∈ T, k w) := by
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk_cond : ∀ w ∈ T, m₀ w ≤ k w
          · have hk_all := (hall_iff k).mpr hk_cond
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_all h,
              ite_eq_left_iff.mpr fun h ↦ absurd hk_cond h]
          · have hk_not : ¬ ∀ w : ↥T,
                (branchCycleFinset (K_w w) (w' w) (t_w w (k w.1))).Nonempty :=
              mt (hall_iff k).mp hk_cond
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_not,
              ite_eq_right_iff.mpr fun h ↦ absurd h hk_cond]
        rw [hfilt_eq]
        let K_filt := K_all.filter fun k ↦ ∀ w ∈ T, m₀ w ≤ k w
        let B_all := (Fintype.piFinset fun w : γ ↦
          if w ∈ T then Finset.range (M' + 1) else {0}).filter fun b ↦ ∑ w ∈ T, b w ≤ M'
        have hbij : ∑ k ∈ K_filt, negOnePowChoose ((T.card : ℤ) - 1) (M - ∑ w ∈ T, k w) =
            ∑ b ∈ B_all, negOnePowChoose ((T.card : ℤ) - 1) (M' - ∑ w ∈ T, b w) := by
          refine Finset.sum_bij (fun k _ w ↦ k w - m₀ w) ?_ ?_ ?_ ?_
          · intro k hk
            have hk1 := Finset.mem_filter.mp hk
            have hk_all := Finset.mem_filter.mp hk1.1
            have hsum_b : ∑ w ∈ T, (k w - m₀ w) ≤ M' := by
              have hsub_add : (∑ w ∈ T, (k w - m₀ w)) + ∑ w ∈ T, m₀ w = ∑ w ∈ T, k w := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun w hw ↦ Nat.sub_add_cancel (hk1.2 w hw)
              omega
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun w ↦ ?_, hsum_b⟩
            by_cases hw : w ∈ T
            · have hle : k w - m₀ w ≤ M' :=
                (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw).trans hsum_b
              simpa [hw] using Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
            · have hk0 : k w = 0 := by
                have := Fintype.mem_piFinset.mp hk_all.1 w; simpa [hw] using this
              simp [hw, hk0, m₀]
          · intro k₁ hk₁ k₂ hk₂ heq
            have h1 := (Finset.mem_filter.mp hk₁).2
            have h2 := (Finset.mem_filter.mp hk₂).2
            have ha1 := Finset.mem_filter.mp (Finset.mem_filter.mp hk₁).1
            have ha2 := Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1
            ext w
            by_cases hw : w ∈ T
            · have := congrFun heq w; have := h1 w hw; have := h2 w hw; omega
            · have h01 : k₁ w = 0 := by simpa [hw] using Fintype.mem_piFinset.mp ha1.1 w
              have h02 : k₂ w = 0 := by simpa [hw] using Fintype.mem_piFinset.mp ha2.1 w
              rw [h01, h02]
          · intro b hb
            have hb' := Finset.mem_filter.mp hb
            refine ⟨fun w ↦ b w + m₀ w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Fintype.mem_piFinset.mpr fun w ↦ ?_, ?_⟩, fun w _ ↦ Nat.le_add_left _ _⟩,
              funext fun w ↦ Nat.add_sub_cancel _ _⟩
            · by_cases hw : w ∈ T
              · simp only [hw, ↓reduceIte, Finset.mem_range]
                have hb_le : b w ≤ M' :=
                  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw).trans hb'.2
                have hm_le : m₀ w ≤ ∑ v ∈ T, m₀ v :=
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw
                omega
              · have hb0 : b w = 0 := by simpa [hw] using Fintype.mem_piFinset.mp hb'.1 w
                simp [hw, hb0, m₀]
            · rw [Finset.sum_add_distrib]
              have := hb'.2
              omega
          · intro k hk
            have hk1 := Finset.mem_filter.mp hk
            have hk_all := (Finset.mem_filter.mp hk1.1).2
            have hsub_add : (∑ w ∈ T, (k w - m₀ w)) + ∑ w ∈ T, m₀ w = ∑ w ∈ T, k w := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun w hw ↦ Nat.sub_add_cancel (hk1.2 w hw)
            congr 1; dsimp only [M'] at hsub_add ⊢; omega
        rw [hbij, sum_pi_filter_negOnePowChoose T ((T.card : ℤ) - 1) M']
        rw [show ((T.card : ℤ) - 1) - (T.card : ℤ) = -1 by ring, negOnePowChoose_neg_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        refine ite_eq_right_iff.mpr fun hall ↦ False.elim (hne ?_)
        have hk_mem := Finset.mem_filter.mp hk
        choose ys hys using hall
        let branchFun : ∀ w : γ, ExceptionalCycle ↥(branchComp K r w) := fun w ↦
          if hw : w ∈ T then ys ⟨w, hw⟩ + (k w : ℤ) • basisCycle (w' ⟨w, hw⟩) else 0
        let y : ExceptionalCycle γ := glueCycle K r 0 branchFun
        have hy_branch : ∀ (w : ↥T) (v : ↥(branchComp K r w.1)),
            y v.1 = ys w v + (k w.1 : ℤ) * basisCycle (w' w) v := fun w v ↦ by
          simp only [y, branchFun, glueCycle_apply_branchComp K hsphere.2.2 r 0 _ w.2 v.2,
            w.2, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨y, (mem_branchCycleFinset K hK r t y).mpr ⟨fun x ↦ ?_,
          glueCycle_apply_self K r 0 _, fun x ↦ ?_⟩⟩
        · by_cases hxr : x = r
          · rw [hxr, show y = glueCycle K r 0 branchFun from rfl, glueCycle_apply_self]
          · obtain ⟨w, hw, hx⟩ := mem_branchComp_of_ne K hK r hxr
            have hmem := (mem_branchCycleFinset (K_w ⟨w, hw⟩) (hK_w ⟨w, hw⟩)
              (w' ⟨w, hw⟩) (t_w ⟨w, hw⟩ (k w)) (ys ⟨w, hw⟩)).mp (hys ⟨w, hw⟩)
            rw [show x = (⟨x, hx⟩ : ↥(branchComp K r w)).1 from rfl, hy_branch ⟨w, hw⟩ ⟨x, hx⟩]
            exact add_nonneg (hmem.1 ⟨x, hx⟩)
              (mul_nonneg (Int.natCast_nonneg _) (basisCycle_nonneg _ _))
        · by_cases hxr : x = r
          · rw [hxr, show y = glueCycle K r 0 branchFun from rfl,
              inter_glueCycle_self K hK hsphere.2.2 hsphere.2.1 r 0, zero_mul, zero_add]
            have hsum_eq : ∑ w ∈ T.attach,
                branchFun w.1 ⟨w.1, mem_branchComp_self K r w.2⟩ = ∑ w ∈ T, (k w : ℤ) := by
              rw [← Finset.sum_attach T fun w ↦ (k w : ℤ)]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              have hmem := (mem_branchCycleFinset (K_w w) (hK_w w) (w' w) (t_w w (k w.1))
                (ys w)).mp (hys w)
              simp only [branchFun, w.2, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have hr0 : (ys w) ⟨w.1, mem_branchComp_self K r w.2⟩ = 0 := hmem.2.1
              simp only [hr0, basisCycle_apply, w', ↓reduceIte, mul_one, zero_add]
            rw [hsum_eq, ← Nat.cast_sum]
            have hkm := hk_mem.2
            omega
          · obtain ⟨w, hw, hx⟩ := mem_branchComp_of_ne K hK r hxr
            have hmem := (mem_branchCycleFinset (K_w ⟨w, hw⟩) (hK_w ⟨w, hw⟩)
              (w' ⟨w, hw⟩) (t_w ⟨w, hw⟩ (k w)) (ys ⟨w, hw⟩)).mp (hys ⟨w, hw⟩)
            rw [show y = glueCycle K r 0 branchFun from rfl,
              show x = (⟨x, hx⟩ : ↥(branchComp K r w)).1 from rfl,
              inter_glueCycle_branchComp K hsphere.2.2 hsphere.2.1 r 0 _ hw ⟨x, hx⟩,
              ite_self, add_zero]
            have hbf : branchFun w = ys ⟨w, hw⟩ + (k w : ℤ) • basisCycle (w' ⟨w, hw⟩) :=
              dite_eq_left hw
            rw [hbf, (K_w ⟨w, hw⟩).inter_add_left, inter_smul_left,
              (K_w ⟨w, hw⟩).inter_basisCycle_basisCycle]
            have hle := hmem.2.2 ⟨x, hx⟩
            dsimp only [t_w] at hle
            change (K_w ⟨w, hw⟩).inter (ys ⟨w, hw⟩) (basisCycle ⟨x, hx⟩) +
              (k w : ℤ) * (K_w ⟨w, hw⟩).interMatrix (w' ⟨w, hw⟩) ⟨x, hx⟩ ≤ t x
            linarith
    · have hempty : branchCycleFinset K r t = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_branchCycleFinset K hK] at hy
        have hpos : 0 ≤ K.inter y (basisCycle r) := by
          rw [K.inter_basisCycle_right, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
            hy.2.1, zero_mul, zero_add]
          exact Finset.sum_nonneg fun x hx ↦
            mul_nonneg (hy.1 x) (K.interMatrix_offDiag_nonneg x r (Finset.mem_erase.mp hx).1)
        have hle := hy.2.2 r
        omega
      dsimp only [branchSum]
      rw [hempty, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ absurd h Finset.not_nonempty_empty]

end BranchPoincareInduction

section TopLevelPoincareInversion

private lemma sum_lipmanConeInterval_add_basisCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (hG : G.IsConnected) (hrat : G.IsRational)
    {a : ExceptionalCycle ι} (ha : a ∈ G.lipmanCone) (j : ι) :
    ∑ l ∈ G.lipmanConeInterval hG a (a + basisCycle j), G.integralPoincareCoeff l =
      1 - G.inter a (basisCycle j) := by
  classical
  let s : ι → ℤ := fun v ↦ -G.inter a (basisCycle v)
  have hs_nn : ∀ v : ι, 0 ≤ s v := fun v ↦ neg_nonneg.mpr (ha v)
  let hsphere := G.isRationalHomologySphere_of_isRational hrat
  have hbij :
      (∑ l ∈ G.lipmanConeInterval hG a (a + basisCycle j), G.integralPoincareCoeff l) =
        ∑ y ∈ branchCycleFinset G j s, branchWeight G ((G.valency j : ℤ) - 2) j s y := by
    refine Finset.sum_bij (fun l _ ↦ l - a) ?_ ?_ ?_ ?_
    · intro l hl
      rw [mem_lipmanConeInterval] at hl
      rw [mem_branchCycleFinset G hG]
      refine ⟨fun v ↦ by simp [hl.2.1 v], ?_, fun v ↦ ?_⟩
      · by_contra hne
        have hpos : 0 < (l - a) j := by
          have h1 := hl.2.1 j
          dsimp at h1
          simp only [Pi.sub_apply] at hne ⊢
          omega
        refine hl.2.2 fun v ↦ ?_
        by_cases hvj : v = j
        · subst hvj
          have hpos' : 0 < l v - a v := by simpa [Pi.sub_apply] using hpos
          simp only [Pi.add_apply, basisCycle_apply, ↓reduceIte]
          omega
        · simp only [Pi.add_apply, basisCycle_apply, hvj, ↓reduceIte, add_zero]
          exact hl.2.1 v
      · have hle := hl.1 v
        rw [show l = a + (l - a) by abel, G.inter_add_left] at hle
        dsimp only [s]; omega
    · intro l₁ _ l₂ _ h; ext v; have := congrFun h v; simp only [Pi.sub_apply] at this; omega
    · intro y hy
      rw [mem_branchCycleFinset G hG] at hy
      refine ⟨a + y, (G.mem_lipmanConeInterval hG a (a + basisCycle j) (a + y)).mpr
        ⟨fun v ↦ ?_, fun v ↦ ?_, fun hle ↦ ?_⟩, add_sub_cancel_left a y⟩
      · rw [G.inter_add_left]; have := hy.2.2 v; dsimp only [s] at this; omega
      · have := hy.1 v; simp only [Pi.add_apply]; omega
      · have := hle j; simp only [Pi.add_apply, hy.2.1, basisCycle_apply, ↓reduceIte] at this
        omega
    · intro l hl
      rw [mem_lipmanConeInterval] at hl
      rw [G.integralPoincareCoeff_of_mem_lipmanCone hl.1]
      dsimp only [branchWeight]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hsub_eq : -G.inter l (basisCycle v) = s v - G.inter (l - a) (basisCycle v) := by
        rw [show l = a + (l - a) by abel, G.inter_add_left]; dsimp only [s]; ring_nf
      by_cases hv : v = j
      · subst hv; simp [hsub_eq]
      · simp [hv, hsub_eq]
  rw [hbij, sum_branchCycleFinset_eq_sum_pi_prod G hG hsphere j ((G.valency j : ℤ) - 2) s (hs_nn j)]
  have hprod_one : ∀ k : ι → ℕ,
      (∏ w : ↥(adjFinset G j),
        branchSum (G.restrict (branchComp G j w.1)) ⟨w.1, mem_branchComp_self G j w.2⟩
          (fun v ↦ s v.1 - (k w.1 : ℤ) *
            (G.restrict (branchComp G j w.1)).interMatrix
              ⟨w.1, mem_branchComp_self G j w.2⟩ v)) = 1 := fun k ↦ by
    refine Finset.prod_eq_one fun w _ ↦ ?_
    let G_w := G.restrict (branchComp G j w.1)
    let hG_w := isConnected_restrict_branchComp G j w.2
    let w' : ↥(branchComp G j w.1) := ⟨w.1, mem_branchComp_self G j w.2⟩
    have hrat_w : G_w.IsRational := hrat.restrict (branchComp G j w.1)
    rw [branchSum_eq_ite_nonempty G_w hG_w hrat_w w']
    refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ?_)
    have h0_mem :
        (branchCycleFinset G_w w' (fun v ↦ s v.1 - (0 : ℕ) * G_w.interMatrix w' v)).Nonempty :=
      ⟨0, (mem_branchCycleFinset G_w hG_w w' _ 0).mpr
        ⟨fun _ ↦ le_rfl, rfl, fun v ↦ by simpa using hs_nn v.1⟩⟩
    exact branchCycleFinset_nonempty_of_le G_w hG_w w' (G_w.lipmanClosure_mem_lipmanCone _)
      (G_w.lipmanClosure_nonneg _) (lipmanClosure_basisCycle_root_eq_one G hrat j w.2)
      (fun v ↦ s v.1) (Nat.zero_le (k w.1)) h0_mem
  have hval : (G.valency j : ℤ) - 2 = ((adjFinset G j).card : ℤ) - 2 := by
    rw [valency_eq_card_adjFinset G hsphere.2.1 j]
  simp only [hprod_one, mul_one, hval]
  rw [sum_pi_filter_negOnePowChoose (adjFinset G j) (((adjFinset G j).card : ℤ) - 2) (s j).toNat,
    show (((adjFinset G j).card : ℤ) - 2) - ((adjFinset G j).card : ℤ) = -2 by ring,
    negOnePowChoose_neg_two, Int.toNat_of_nonneg (hs_nn j)]
  dsimp only [s]; ring

private lemma sum_lipmanConeInterval_integralPoincareCoeff_eq_sub_of_mem {ι : Type*}
    [Fintype ι] [DecidableEq ι] (G : ResolutionGraph ι) (hG : G.IsConnected)
    (hrat : G.IsRational) {a b : ExceptionalCycle ι}
    (ha : a ∈ G.lipmanCone) (hb : b ∈ G.lipmanCone) (hab : a ≤ b) :
    ∑ l ∈ G.lipmanConeInterval hG a b, G.integralPoincareCoeff l =
      G.cycleEuler b - G.cycleEuler a := by
  suffices h : ∀ (n : ℕ) (a : ExceptionalCycle ι),
      a ∈ G.lipmanCone → a ≤ b → ∑ i : ι, (b i - a i).toNat ≤ n →
        ∑ l ∈ G.lipmanConeInterval hG a b, G.integralPoincareCoeff l =
          G.cycleEuler b - G.cycleEuler a from
    h _ a ha hab le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hab hn
    by_cases heq : a = b
    · subst heq
      have hempty : G.lipmanConeInterval hG a a = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro l hl; rw [mem_lipmanConeInterval] at hl; exact hl.2.2 hl.2.1
      rw [hempty, Finset.sum_empty, sub_self]
    · obtain ⟨j, hj⟩ : ∃ j : ι, a j < b j := by
        by_contra hall; push Not at hall
        exact heq (funext fun i ↦ le_antisymm (hab i) (hall i))
      let a' : ExceptionalCycle ι := G.lipmanClosure (a + basisCycle j)
      have ha'_mem : a' ∈ G.lipmanCone := G.lipmanClosure_mem_lipmanCone _
      have hstep_le : a + basisCycle j ≤ b := fun v ↦ by
        by_cases hvj : v = j
        · subst hvj; simp only [Pi.add_apply, basisCycle_apply, ↓reduceIte]; omega
        · simp only [Pi.add_apply, basisCycle_apply, hvj, ↓reduceIte, add_zero]; exact hab v
      have ha'_le : a' ≤ b := G.lipmanClosure_le hb hstep_le
      have ha_le' : a ≤ a' :=
        (le_add_of_nonneg_right (basisCycle_nonneg j)).trans (G.le_lipmanClosure _)
      have hpart : G.lipmanConeInterval hG a b =
          G.lipmanConeInterval hG a (a + basisCycle j) ∪ G.lipmanConeInterval hG a' b := by
        ext l; simp only [Finset.mem_union, mem_lipmanConeInterval]
        refine ⟨fun ⟨hl, hal, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases hcl : a' ≤ l
          · exact Or.inr ⟨hl, hcl, hnot⟩
          · refine Or.inl ⟨hl, hal, fun hstep ↦ hcl (G.lipmanClosure_le hl hstep)⟩
        · rcases h with ⟨hl, hal, hnot⟩ | ⟨hl, ha'l, hnot⟩
          · exact ⟨hl, hal, fun hbl ↦ hnot (hstep_le.trans hbl)⟩
          · exact ⟨hl, ha_le'.trans ha'l, hnot⟩
      have hdisj : Disjoint (G.lipmanConeInterval hG a (a + basisCycle j))
          (G.lipmanConeInterval hG a' b) := by
        rw [Finset.disjoint_left]
        intro l hl₁ hl₂
        rw [mem_lipmanConeInterval] at hl₁ hl₂
        exact hl₁.2.2 ((G.le_lipmanClosure (a + basisCycle j)).trans hl₂.2.1)
      have hlt : ∑ i : ι, (b i - a' i).toNat < n := by
        refine lt_of_lt_of_le ?_ hn
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · have hle_i := ha_le' i; dsimp at hle_i; omega
        · have hij : a j + 1 ≤ a' j := by
            have := G.le_lipmanClosure (a + basisCycle j) j
            simpa [basisCycle_apply] using this
          have hle_j := ha'_le j; dsimp at hle_j
          omega
      have h1 := sum_lipmanConeInterval_add_basisCycle G hG hrat ha j
      have h2 := ih _ hlt a' ha'_mem ha'_le le_rfl
      have hgen := (G.isRationalHomologySphere_of_isRational hrat).1 j
      have hce : G.cycleEuler a' - G.cycleEuler a = 1 - G.inter a (basisCycle j) := by
        dsimp only [a']
        rw [G.cycleEuler_lipmanClosure_add_basisCycle hrat ha j, G.cycleEuler_add_basisCycle, hgen]
        ring
      rw [hpart, Finset.sum_union hdisj, h1, h2]
      linarith

/-- Campillo–Delgado–Gusein-Zade interval-sum formula on a connected rational resolution graph:
for any `a ≤ b` in `ExceptionalCycle ι`,
`∑_{l ∈ 𝒮, a ≤ l, ¬(b ≤ l)} G.integralPoincareCoeff l = χ(lipmanClosure b) - χ(lipmanClosure a)`. -/
theorem sum_lipmanConeInterval_integralPoincareCoeff_eq_sub {ι : Type*}
    [Fintype ι] [DecidableEq ι] (G : ResolutionGraph ι) (hG : G.IsConnected)
    (hrat : G.IsRational) {a b : ExceptionalCycle ι} (hab : a ≤ b) :
    ∑ l ∈ G.lipmanConeInterval hG a b, G.integralPoincareCoeff l =
      G.cycleEuler (G.lipmanClosure b) - G.cycleEuler (G.lipmanClosure a) := by
  have hint_eq : G.lipmanConeInterval hG a b =
      G.lipmanConeInterval hG (G.lipmanClosure a) (G.lipmanClosure b) := by
    ext l; simp only [mem_lipmanConeInterval]
    refine and_congr_right fun hl ↦ and_congr ?_ (not_congr ?_)
    · exact ⟨G.lipmanClosure_le hl, (G.le_lipmanClosure a).trans⟩
    · exact ⟨G.lipmanClosure_le hl, (G.le_lipmanClosure b).trans⟩
  rw [hint_eq]
  exact sum_lipmanConeInterval_integralPoincareCoeff_eq_sub_of_mem G hG hrat
    (G.lipmanClosure_mem_lipmanCone a) (G.lipmanClosure_mem_lipmanCone b) (G.lipmanClosure_mono hab)

/-- For every cycle `l` on a connected rational resolution graph,
`χ(lipmanClosure l) = ∑_{l' ∈ 𝒮, ¬(l ≤ l')} G.integralPoincareCoeff l'`. -/
theorem cycleEuler_eq_sum_lipmanConeNotGe_integralPoincareCoeff {ι : Type*}
    [Fintype ι] [DecidableEq ι] (G : ResolutionGraph ι) (hG : G.IsConnected)
    (hrat : G.IsRational) (l : ExceptionalCycle ι) :
    G.cycleEuler (G.lipmanClosure l) =
      ∑ l' ∈ G.lipmanConeNotGe hG l, G.integralPoincareCoeff l' := by
  have hnotge : G.lipmanConeNotGe hG l = G.lipmanConeInterval hG 0 (l ⊔ 0) := by
    ext l'; simp only [mem_lipmanConeNotGe, mem_lipmanConeInterval]
    refine ⟨fun ⟨hl', hnot⟩ ↦ ⟨hl', (G.mem_lipmanCone_iff_isAntiNef.mp hl').nonneg,
      fun hle ↦ hnot (le_sup_left.trans hle)⟩, fun ⟨hl', _, hnot⟩ ↦ ⟨hl', fun hle ↦
        hnot (sup_le hle (G.mem_lipmanCone_iff_isAntiNef.mp hl').nonneg)⟩⟩
  rw [hnotge, sum_lipmanConeInterval_integralPoincareCoeff_eq_sub G hG hrat le_sup_right,
    G.lipmanClosure_zero, G.cycleEuler_zero, sub_zero, ← G.lipmanClosure_sup_zero]

/-- Campillo–Delgado–Gusein-Zade Möbius-inversion theorem on a connected rational resolution graph:
`mobiusCoeff (fun l ↦ G.cycleEuler (G.lipmanClosure l)) l = G.integralPoincareCoeff l` for every
cycle `l : ExceptionalCycle ι`. -/
theorem mobiusCoeff_cycleEuler_lipmanClosure_eq_integralPoincareCoeff {ι : Type*}
    [Fintype ι] [DecidableEq ι] (G : ResolutionGraph ι) (hG : G.IsConnected)
    (hrat : G.IsRational) (l : ExceptionalCycle ι) :
    mobiusCoeff (fun x ↦ G.cycleEuler (G.lipmanClosure x)) l = G.integralPoincareCoeff l := by
  by_cases hl : l ∈ G.lipmanCone
  · exact G.mobiusCoeff_of_sum_lipmanConeNotGe hG
      (G.cycleEuler_eq_sum_lipmanConeNotGe_integralPoincareCoeff hG hrat) hl
  · rw [G.mobiusCoeff_eq_zero_of_not_mem_lipmanCone
        (fun x ↦ by rw [G.lipmanClosure_idem]) hl,
      G.integralPoincareCoeff_of_notMem_lipmanCone hl]

end TopLevelPoincareInversion

end ResolutionGraph

end AlgebraicGeometry
