module

public import PaperLib.Analysis.MetricGraph.WalkReduction
import PaperLib.Analysis.MetricGraph.Geodesic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Stallings Folds, Immersions, and the Homotopy-Equivalence Criterion on Metric Graphs

Stallings' theory of graph immersions, elementary folds, fold factorizations, and the combinatorial
homotopy-equivalence criterion on rayless metric multigraphs `MetricGraph V E Empty` (John R.
Stallings, *Topology of Finite Graphs*, Invent. Math. 71 (1983), 551–565) under standard Lean
axioms.

## Main declarations
- `GraphMorphism.IsImmersion`, `GraphMorphism.IsImmersion.mapWalk_isReduced`,
  `GraphMorphism.IsImmersion.mapWalk_reduce`,
  `GraphMorphism.IsImmersion.eq_and_heq_of_steps_map_eq`,
  `GraphMorphism.isImmersion_iff_forall_exists_ball_injOn`
- `GraphMorphism.IsIso`, `GraphMorphism.IsIso.inv`, `GraphMorphism.IsIso.bettiNumber_eq`,
  `GraphMorphism.IsIso.toHomeomorph`, `GraphMorphism.IsIso.exists_homotopyEquiv`
- `foldGraph`, `foldMorphism`, `foldDescend`, `bettiNumber_foldGraph_of_ne`,
  `bettiNumber_foldGraph_of_eq`, `exists_homotopyEquiv_foldGraph_of_ne`
- `FoldChain`, `GraphMorphism.exists_stallingsFactorization`,
  `GraphMap.exists_homotopyEquiv_of_stallings`

`\label{sec:metric-graph-stallings-fold}`; Stallings, *Invent. Math.* 71 (1983, 551–565).
-/

@[expose] public section
open scoped ContinuousMap unitInterval
namespace MetricGraph

private lemma Dir.eq_or_eq_rev_of_edge_eq {E : Type*} {d₁ d₂ : Dir E} (h : d₁.edge = d₂.edge) :
    d₁ = d₂ ∨ d₁ = d₂.rev := by
  rcases d₁ with ⟨e₁, _ | _⟩ <;> rcases d₂ with ⟨e₂, _ | _⟩ <;> dsimp at h <;> subst h <;>
    simp [Dir.rev_def]

/-! ### 1. Stallings Immersions & Isomorphisms -/

section ImmersionsAndIsos
namespace GraphMorphism
variable {V₁ E₁ V₂ E₂ : Type*} {G₁ : MetricGraph V₁ E₁ Empty} {G₂ : MetricGraph V₂ E₂ Empty}

lemma exists_mapDir_eq_of_edge_eq (φ : GraphMorphism G₁ G₂) {d : Dir E₂} {e : E₁}
    (h : d.edge = (φ.onEdgeDir e).edge) : ∃ d' : Dir E₁, d'.edge = e ∧ φ.mapDir d' = d := by
  rcases Dir.eq_or_eq_rev_of_edge_eq h with rfl | rfl
  exacts [⟨.fwd e, rfl, rfl⟩, ⟨.bwd e, rfl, φ.mapDir_bwd e⟩]
lemma eq_of_edge_eq_of_mapDir_eq (φ : GraphMorphism G₁ G₂) {d₁ d₂ : Dir E₁}
    (he : d₁.edge = d₂.edge) (hm : φ.mapDir d₁ = φ.mapDir d₂) : d₁ = d₂ := by
  by_contra hne; exact φ.edge_ne_of_mapDir_eq hne hm he

/-- Combinatorial Stallings immersion (injectivity on stars of oriented bounded edges). -/
def IsImmersion (φ : GraphMorphism G₁ G₂) : Prop :=
  ∀ d₁ d₂ : Dir E₁, G₁.dirSrc d₁ = G₁.dirSrc d₂ → φ.mapDir d₁ = φ.mapDir d₂ → d₁ = d₂
@[grind =] lemma isImmersion_iff (φ : GraphMorphism G₁ G₂) :
    φ.IsImmersion ↔
      ∀ d₁ d₂ : Dir E₁, G₁.dirSrc d₁ = G₁.dirSrc d₂ → φ.mapDir d₁ = φ.mapDir d₂ → d₁ = d₂ :=
  Iff.rfl
/-- Oriented edges with distinct orientations mapped to the same oriented edge have distinct
underlying unoriented edges. -/
theorem IsImmersion.edge_ne_of_mapDir_eq {φ : GraphMorphism G₁ G₂} (_hφ : φ.IsImmersion)
    {d₁ d₂ : Dir E₁} (hne : d₁ ≠ d₂) (hmap : φ.mapDir d₁ = φ.mapDir d₂) : d₁.edge ≠ d₂.edge :=
  GraphMorphism.edge_ne_of_mapDir_eq hne hmap

/-- Pushforward of a reduced walk along a Stallings immersion remains reduced. -/
theorem IsImmersion.mapWalk_isReduced {φ : GraphMorphism G₁ G₂} (hφ : φ.IsImmersion) {u v : V₁}
    {p : G₁.Walk u v} (hp : p.IsReduced) : (φ.toGraphMap.mapWalk p).IsReduced := by
  rw [Walk.isReduced_iff, φ.steps_mapWalk_toGraphMap]
  induction p using Walk.recOnConsDir with
  | hnil _ => exact .nil
  | hcons d _ ht q ih =>
    cases q using Walk.recOnConsDir with
    | hnil _ => simp only [Walk.steps_consDir, Walk.steps_nil, List.map]; exact .singleton _
    | hcons d' hs' _ _ _ =>
      rw [Walk.isReduced_iff, Walk.steps_consDir, Walk.steps_consDir] at hp
      have htail := ih (by rw [Walk.isReduced_iff, Walk.steps_consDir]; exact hp.tail)
      rw [Walk.steps_consDir, List.map_cons] at htail
      simp only [Walk.steps_consDir, List.map_cons]
      exact .cons_cons (fun h ↦ (List.isChain_cons_cons.mp hp).1 <|
        hφ d.rev d' (by rw [G₁.dirSrc_rev, ht, hs']) (by rwa [φ.mapDir_rev])) htail

/-- Stallings immersions commute with canonical walk reduction. -/
theorem IsImmersion.mapWalk_reduce {φ : GraphMorphism G₁ G₂} (hφ : φ.IsImmersion) {u v : V₁}
    (p : G₁.Walk u v) : φ.toGraphMap.mapWalk p.reduce = (φ.toGraphMap.mapWalk p).reduce := by
  classical
  refine Walk.eq_of_steps_eq ?_
  rw [φ.steps_mapWalk_toGraphMap, Walk.steps_reduce (φ.toGraphMap.mapWalk p),
    φ.steps_mapWalk_toGraphMap]
  induction p using Walk.recOnConsDir with
  | hnil _ => rfl
  | hcons d _ ht q ih =>
    rw [Walk.reduce_consDir, Walk.steps_consReduced, Walk.steps_consDir, List.map_cons,
      Dir.reduceSteps_cons, ← ih]
    cases q.reduce using Walk.recOnConsDir with
    | hnil _ => rfl
    | hcons d' hs' _ r =>
      rw [Walk.steps_consDir, List.map_cons, Dir.consReducedSteps_cons, Dir.consReducedSteps_cons]
      by_cases h1 : d.rev = d'
      · have h2 : (φ.mapDir d).rev = φ.mapDir d' := by rw [← φ.mapDir_rev, h1]
        simp [h1, h2]
      · have h2 : (φ.mapDir d).rev ≠ φ.mapDir d' := fun hm ↦
          h1 (hφ d.rev d' ((G₁.dirSrc_rev d).trans (ht.trans hs'.symm)) ((φ.mapDir_rev d).trans hm))
        simp [h1, h2]

/-- Unique walk lifting for Stallings immersions from a common start vertex. -/
theorem IsImmersion.eq_and_heq_of_steps_map_eq {φ : GraphMorphism G₁ G₂} (hφ : φ.IsImmersion)
    {u v₁ v₂ : V₁} {p₁ : G₁.Walk u v₁} {p₂ : G₁.Walk u v₂}
    (h : p₁.steps.map φ.mapDir = p₂.steps.map φ.mapDir) : v₁ = v₂ ∧ HEq p₁ p₂ := by
  refine Walk.eq_and_heq_of_steps_eq ?_
  induction p₁ using Walk.recOnConsDir generalizing v₂ with
  | hnil _ =>
    cases p₂ using Walk.recOnConsDir with | hnil _ => rfl | hcons _ _ _ _ _ => simp at h
  | hcons d₁ hs₁ ht₁ q₁ ih =>
    cases p₂ using Walk.recOnConsDir with
    | hnil _ => simp at h
    | hcons d₂ hs₂ ht₂ q₂ _ =>
      simp only [Walk.steps_consDir, List.map_cons, List.cons.injEq] at h
      cases hφ d₁ d₂ (hs₁.trans hs₂.symm) h.1; cases ht₁.symm.trans ht₂; simpa using ih h.2

/-- Unique walk lifting for Stallings immersions phrased via `HEq` of pushforward walks. -/
theorem IsImmersion.eq_and_heq_of_mapWalk_heq {φ : GraphMorphism G₁ G₂} (hφ : φ.IsImmersion)
    {u v₁ v₂ : V₁} {p₁ : G₁.Walk u v₁} {p₂ : G₁.Walk u v₂}
    (hv : φ.onVertex v₁ = φ.onVertex v₂)
    (h : HEq (φ.toGraphMap.mapWalk p₁) (φ.toGraphMap.mapWalk p₂)) : v₁ = v₂ ∧ HEq p₁ p₂ := by
  refine hφ.eq_and_heq_of_steps_map_eq ?_
  rw [← φ.steps_mapWalk_toGraphMap, ← φ.steps_mapWalk_toGraphMap]
  have heq : ∀ {a b₁ b₂ : V₂} (q₁ : G₂.Walk a b₁) (q₂ : G₂.Walk a b₂),
      b₁ = b₂ → HEq q₁ q₂ → q₁.steps = q₂.steps := by
    intro a b₁ b₂ q₁ q₂ hb hq; subst hb; exact congrArg Walk.steps (eq_of_heq hq)
  exact heq _ _ hv h

private lemma dirEdgeMap_eq_edge {V E : Type*} (G : MetricGraph V E Empty) (d : Dir E) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (G.edgeLen d.edge)) :
    G.dirEdgeMap d s = .edge d.edge ⟨if d.isFwd then s else G.edgeLen d.edge - s, by
      rcases d with ⟨_, _ | _⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;>
        exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩⟩ := by
  rcases d with ⟨e, _ | _⟩
  exacts [G.edgeMap_of_mem_Ioo e ⟨by linarith [hs.2], by linarith [hs.1]⟩,
    G.edgeMap_of_mem_Ioo e hs]

private lemma dirEdgeMap_eq_iff_of_lt_half {V E : Type*} (G : MetricGraph V E Empty)
    {d₁ d₂ : Dir E} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁ ∧ s₁ < G.edgeLen d₁.edge / 2)
    (hs₂ : 0 < s₂ ∧ s₂ < G.edgeLen d₂.edge / 2)
    (heq : G.dirEdgeMap d₁ s₁ = G.dirEdgeMap d₂ s₂) : d₁ = d₂ ∧ s₁ = s₂ := by
  rw [dirEdgeMap_eq_edge G d₁ ⟨hs₁.1, by linarith [G.edgeLen_pos d₁.edge]⟩,
    dirEdgeMap_eq_edge G d₂ ⟨hs₂.1, by linarith [G.edgeLen_pos d₂.edge]⟩] at heq
  injection heq with he ht
  rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩; dsimp at he hs₁ hs₂; subst he
  have hval := congrArg Subtype.val (eq_of_heq ht); dsimp at hval
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hval
  exacts [⟨rfl, by linarith⟩, by linarith, by linarith, ⟨rfl, hval⟩]

/-- Equivalence between `φ.IsImmersion` and topological local injectivity of `φ.toGraphMap.toFun`
on `G₁.Point`. -/
theorem isImmersion_iff_forall_exists_ball_injOn [Fact G₁.IsPreconnected] [Finite E₁]
    (φ : GraphMorphism G₁ G₂) :
    φ.IsImmersion ↔ ∀ x : G₁.Point, ∃ r > 0, Set.InjOn φ.toGraphMap.toFun (Metric.ball x r) := by
  refine ⟨fun hφ x ↦ ?_, fun hloc d₁ d₂ hsrc hmap ↦ ?_⟩
  · obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ := Fact.out (p := G₁.HasPosInfEdgeLen)
    cases x with
    | ray r _ => exact r.elim
    | edge e t =>
      refine ⟨min t.1 (G₁.edgeLen e - t.1), lt_min t.2.1 (sub_pos.mpr t.2.2),
        fun y₁ hy₁ y₂ hy₂ h ↦ ?_⟩
      have hmem : ∀ y ∈ Metric.ball (Point.edge e t : G₁.Point)
          (min t.1 (G₁.edgeLen e - t.1)), y ∈ G₁.openEdgeSet e := fun y hy ↦ by
        by_contra hnot
        have hle := G₁.min_le_dist_edge_of_notMem_openEdgeSet e t hnot
        rw [Metric.mem_ball, dist_comm] at hy; linarith
      rcases hmem y₁ hy₁ with ⟨s₁, rfl⟩; rcases hmem y₂ hy₂ with ⟨s₂, rfl⟩
      let c := G₂.edgeLen (φ.onEdgeDir e).edge / G₁.edgeLen e
      have hc : 0 < c := div_pos (G₂.edgeLen_pos _) (G₁.edgeLen_pos e)
      have heval : ∀ s : Set.Ioo (0 : ℝ) (G₁.edgeLen e),
          φ.toGraphMap.toFun (.edge e s) = G₂.dirEdgeMap (φ.onEdgeDir e) (c * s.1) := fun s ↦ by
        rw [← G₁.edgeMap_coe_Ioo e s, ← dirEdgeMap_fwd]
        exact toFun_toGraphMap_dirEdgeMap φ (.fwd e) ⟨s.2.1.le, s.2.2.le⟩
      have hIoo : ∀ s : Set.Ioo (0 : ℝ) (G₁.edgeLen e),
          c * s.1 ∈ Set.Ioo 0 (G₂.edgeLen (φ.onEdgeDir e).edge) := fun s ↦ ⟨mul_pos hc s.2.1, by
        have h2 := mul_lt_mul_of_pos_left ((div_lt_one (G₁.edgeLen_pos e)).mpr s.2.2)
          (G₂.edgeLen_pos (φ.onEdgeDir e).edge)
        linarith [show G₂.edgeLen (φ.onEdgeDir e).edge * (s.1 / G₁.edgeLen e) = c * s.1 by
          dsimp [c]; ring]⟩
      rw [heval s₁, heval s₂, dirEdgeMap_eq_edge G₂ _ (hIoo s₁),
        dirEdgeMap_eq_edge G₂ _ (hIoo s₂)] at h
      injection h with _ hsub
      have hval := congrArg Subtype.val hsub; dsimp at hval
      exact congrArg (Point.edge e) (Subtype.ext (mul_left_cancel₀ hc.ne'
        (by split_ifs at hval <;> linarith)))
    | vertex v =>
      refine ⟨ℓ₀ / 2, half_pos hℓ₀_pos, ?_⟩
      have hdir_src : ∀ (d : Dir E₁) {s : ℝ}, 0 < s → s < ℓ₀ / 2 →
          dist (G₁.dirEdgeMap d s) (.vertex v) < ℓ₀ / 2 → G₁.dirSrc d = v :=
        fun d {s} hs0 _ hd ↦ by_contra fun hne ↦ by
          have hd0 : dist (Point.vertex (G₁.dirSrc d) : G₁.Point) (G₁.dirEdgeMap d s) ≤ s := by
            simpa [G₁.dirEdgeMap_zero d, abs_of_pos hs0] using G₁.dist_dirEdgeMap_le d 0 s
          linarith [G₁.le_dist_vertex_of_ne hℓ₀_pos hℓ₀ hne,
            dist_triangle (Point.vertex (G₁.dirSrc d) : G₁.Point) (G₁.dirEdgeMap d s) (.vertex v)]
      have hdecomp : ∀ y ∈ Metric.ball (Point.vertex v : G₁.Point) (ℓ₀ / 2),
          y = .vertex v ∨ ∃ (d : Dir E₁) (s : ℝ),
            G₁.dirSrc d = v ∧ 0 < s ∧ s < G₁.edgeLen d.edge / 2 ∧ y = G₁.dirEdgeMap d s := by
        intro y hy; rw [Metric.mem_ball] at hy; cases y with
        | ray r _ => exact r.elim
        | vertex w =>
          by_cases hw : w = v
          · exact Or.inl (congrArg Point.vertex hw)
          · linarith [G₁.le_dist_vertex_of_ne hℓ₀_pos hℓ₀ hw]
        | edge e s =>
          have hmin := (G₁.min_le_dist_edge_of_notMem_openEdgeSet e s
            fun ⟨_, h⟩ ↦ by cases h).trans_lt hy
          have hle_len : ℓ₀ ≤ G₁.edgeLen e := hℓ₀ e
          rcases min_lt_iff.mp hmin with hs_lt | hs_lt
          · have heq := (G₁.edgeMap_coe_Ioo e s).symm
            exact Or.inr ⟨.fwd e, s.1,
              hdir_src (.fwd e) s.2.1 hs_lt (by simpa [dirEdgeMap_fwd, ← heq] using hy),
              s.2.1, by rw [Dir.fwd_edge]; linarith, heq⟩
          · have heq : Point.edge e s = G₁.dirEdgeMap (.bwd e) (G₁.edgeLen e - s.1) := by
              rw [dirEdgeMap_bwd, sub_sub_cancel, G₁.edgeMap_coe_Ioo]
            exact Or.inr ⟨.bwd e, G₁.edgeLen e - s.1,
              hdir_src (.bwd e) (sub_pos.mpr s.2.2) hs_lt (by rwa [← heq]),
              sub_pos.mpr s.2.2, by rw [Dir.bwd_edge]; linarith, heq⟩
      have hlt_half : ∀ (d : Dir E₁) {s : ℝ}, 0 < s → s < G₁.edgeLen d.edge / 2 →
          0 < G₂.edgeLen (φ.mapDir d).edge / G₁.edgeLen d.edge * s ∧
            G₂.edgeLen (φ.mapDir d).edge / G₁.edgeLen d.edge * s <
              G₂.edgeLen (φ.mapDir d).edge / 2 := fun d {s} h0 hl ↦
        ⟨mul_pos (div_pos (G₂.edgeLen_pos _) (G₁.edgeLen_pos _)) h0, by
          have h1 : s / G₁.edgeLen d.edge < 1 / 2 :=
            (div_lt_iff₀ (G₁.edgeLen_pos d.edge)).mpr (by linarith)
          have h2 := mul_lt_mul_of_pos_left h1 (G₂.edgeLen_pos (φ.mapDir d).edge)
          linarith [show G₂.edgeLen (φ.mapDir d).edge * (s / G₁.edgeLen d.edge) =
            G₂.edgeLen (φ.mapDir d).edge / G₁.edgeLen d.edge * s by ring]⟩
      have hnot_v : ∀ (d : Dir E₁) {s : ℝ}, 0 < s → s < G₁.edgeLen d.edge / 2 →
          ∀ w : V₂, φ.toGraphMap.toFun (G₁.dirEdgeMap d s) ≠ .vertex w := fun d {_} hs0 hsl _ ↦ by
        obtain ⟨hu0, hul⟩ := hlt_half d hs0 hsl
        rw [toFun_toGraphMap_dirEdgeMap φ d ⟨hs0.le, by linarith⟩,
          dirEdgeMap_eq_edge G₂ (φ.mapDir d)
            ⟨hu0, by linarith [G₂.edgeLen_pos (φ.mapDir d).edge]⟩]; simp
      intro y₁ hy₁ y₂ hy₂ heq
      rcases hdecomp y₁ hy₁ with rfl | ⟨d₁, s₁, hv₁, hs₁0, hs₁l, rfl⟩ <;>
        rcases hdecomp y₂ hy₂ with rfl | ⟨d₂, s₂, hv₂, hs₂0, hs₂l, rfl⟩
      · rfl
      · exact absurd heq.symm (hnot_v d₂ hs₂0 hs₂l _)
      · exact absurd heq (hnot_v d₁ hs₁0 hs₁l _)
      · rw [toFun_toGraphMap_dirEdgeMap φ d₁ ⟨hs₁0.le, by linarith⟩,
          toFun_toGraphMap_dirEdgeMap φ d₂ ⟨hs₂0.le, by linarith⟩] at heq
        obtain ⟨hmd, hlen_eq⟩ := dirEdgeMap_eq_iff_of_lt_half G₂
          (hlt_half d₁ hs₁0 hs₁l) (hlt_half d₂ hs₂0 hs₂l) heq
        cases hφ d₁ d₂ (hv₁.trans hv₂.symm) hmd
        rw [mul_left_cancel₀ (div_ne_zero (G₂.edgeLen_ne_zero _) (G₁.edgeLen_ne_zero _)) hlen_eq]
  · obtain ⟨r, hr, hinj⟩ := hloc (.vertex (G₁.dirSrc d₁))
    let M := max (G₁.edgeLen d₁.edge) (G₁.edgeLen d₂.edge)
    have hM : 0 < M := lt_of_lt_of_le (G₁.edgeLen_pos d₁.edge) (le_max_left _ _)
    let α := min (1 / 4 : ℝ) (r / (2 * M))
    have hα0 : 0 < α := lt_min (by norm_num) (div_pos hr (by positivity))
    have hα4 : α ≤ 1 / 4 := min_le_left _ _
    have hball : ∀ (d : Dir E₁), G₁.dirSrc d = G₁.dirSrc d₁ →
        d.edge = d₁.edge ∨ d.edge = d₂.edge →
        G₁.dirEdgeMap d (α * G₁.edgeLen d.edge) ∈
          Metric.ball (Point.vertex (G₁.dirSrc d₁) : G₁.Point) r := fun d hd hedge ↦ by
      rw [Metric.mem_ball, ← hd, ← G₁.dirEdgeMap_zero d]
      have hleM : G₁.edgeLen d.edge ≤ M := by
        rcases hedge with h | h <;> rw [h]; exacts [le_max_left _ _, le_max_right _ _]
      calc dist (G₁.dirEdgeMap d (α * G₁.edgeLen d.edge)) (G₁.dirEdgeMap d 0)
          ≤ |0 - α * G₁.edgeLen d.edge| := G₁.dist_dirEdgeMap_le d _ 0
        _ = α * G₁.edgeLen d.edge := by
            rw [zero_sub, abs_neg, abs_of_pos (mul_pos hα0 (G₁.edgeLen_pos _))]
        _ ≤ r / (2 * M) * M := (mul_le_mul_of_nonneg_left hleM hα0.le).trans
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le)
        _ < r := by rw [show r / (2 * M) * M = r / 2 by field_simp [hM.ne']]; exact half_lt_self hr
    have himg : φ.toGraphMap.toFun (G₁.dirEdgeMap d₁ (α * G₁.edgeLen d₁.edge)) =
        φ.toGraphMap.toFun (G₁.dirEdgeMap d₂ (α * G₁.edgeLen d₂.edge)) := by
      rw [toFun_toGraphMap_dirEdgeMap φ d₁
          ⟨mul_nonneg hα0.le (G₁.edgeLen_nonneg _), by nlinarith [G₁.edgeLen_pos d₁.edge]⟩,
        toFun_toGraphMap_dirEdgeMap φ d₂
          ⟨mul_nonneg hα0.le (G₁.edgeLen_nonneg _), by nlinarith [G₁.edgeLen_pos d₂.edge]⟩, hmap]
      congr 1; field_simp [G₁.edgeLen_ne_zero d₁.edge, G₁.edgeLen_ne_zero d₂.edge]
    exact (dirEdgeMap_eq_iff_of_lt_half G₁
      ⟨mul_pos hα0 (G₁.edgeLen_pos _), by nlinarith [G₁.edgeLen_pos d₁.edge]⟩
      ⟨mul_pos hα0 (G₁.edgeLen_pos _), by nlinarith [G₁.edgeLen_pos d₂.edge]⟩
      (hinj (hball d₁ rfl (Or.inl rfl)) (hball d₂ hsrc.symm (Or.inr rfl)) himg)).1

/-- Stallings graph isomorphism: bijective on vertices and on underlying unoriented edges. -/
def IsIso (φ : GraphMorphism G₁ G₂) : Prop :=
  Function.Bijective φ.onVertex ∧ Function.Bijective (fun e : E₁ ↦ (φ.onEdgeDir e).edge)

@[grind =] lemma isIso_iff (φ : GraphMorphism G₁ G₂) :
    φ.IsIso ↔
      Function.Bijective φ.onVertex ∧ Function.Bijective (fun e : E₁ ↦ (φ.onEdgeDir e).edge) :=
  Iff.rfl

theorem IsIso.isImmersion {φ : GraphMorphism G₁ G₂} (hφ : φ.IsIso) : φ.IsImmersion :=
  fun _ _ _ hmap ↦ φ.eq_of_edge_eq_of_mapDir_eq
    (hφ.2.1 (by simpa [edge_mapDir] using congrArg Dir.edge hmap)) hmap

/-- Combinatorial inverse `GraphMorphism G₂ G₁` of a Stallings graph isomorphism `φ`. -/
noncomputable def IsIso.inv {φ : GraphMorphism G₁ G₂} (hφ : φ.IsIso) : GraphMorphism G₂ G₁ :=
  let vEq := Equiv.ofBijective φ.onVertex hφ.1
  let eEq := Equiv.ofBijective (fun e : E₁ ↦ (φ.onEdgeDir e).edge) hφ.2
  { onVertex := vEq.symm
    onEdgeDir e₂ := ⟨eEq.symm e₂, (φ.onEdgeDir (eEq.symm e₂)).isFwd⟩
    dirSrc_onEdgeDir e₂ := by
      apply vEq.injective; rw [vEq.apply_symm_apply]
      have he : (φ.onEdgeDir (eEq.symm e₂)).edge = e₂ := eEq.apply_symm_apply e₂
      have hs := φ.dirSrc_onEdgeDir (eEq.symm e₂); have ht := φ.dirTgt_onEdgeDir (eEq.symm e₂)
      rcases hd : φ.onEdgeDir (eEq.symm e₂) with ⟨_, _ | _⟩ <;>
        (rw [hd] at he hs ht; dsimp at he; subst he); exacts [ht.symm, hs.symm]
    dirTgt_onEdgeDir e₂ := by
      apply vEq.injective; rw [vEq.apply_symm_apply]
      have he : (φ.onEdgeDir (eEq.symm e₂)).edge = e₂ := eEq.apply_symm_apply e₂
      have hs := φ.dirSrc_onEdgeDir (eEq.symm e₂); have ht := φ.dirTgt_onEdgeDir (eEq.symm e₂)
      rcases hd : φ.onEdgeDir (eEq.symm e₂) with ⟨_, _ | _⟩ <;>
        (rw [hd] at he hs ht; dsimp at he; subst he); exacts [hs.symm, ht.symm] }

@[simp, grind =] theorem IsIso.inv_comp {φ : GraphMorphism G₁ G₂} (hφ : φ.IsIso) :
    hφ.inv.comp φ = GraphMorphism.id G₁ :=
  GraphMorphism.ext (funext fun v ↦ (Equiv.ofBijective φ.onVertex hφ.1).symm_apply_apply v)
    (funext fun e ↦ by
      rw [comp_onEdgeDir, id_onEdgeDir, mapDir_def]; dsimp only [IsIso.inv]
      have hsymm : (Equiv.ofBijective (fun e : E₁ ↦ (φ.onEdgeDir e).edge) hφ.2).symm
          (φ.onEdgeDir e).edge = e :=
        (Equiv.ofBijective (fun e : E₁ ↦ (φ.onEdgeDir e).edge) hφ.2).symm_apply_apply e
      rw [hsymm]; cases (φ.onEdgeDir e).isFwd <;> rfl)
@[simp, grind =] theorem IsIso.comp_inv {φ : GraphMorphism G₁ G₂} (hφ : φ.IsIso) :
    φ.comp hφ.inv = GraphMorphism.id G₂ :=
  GraphMorphism.ext (funext fun v ↦ (Equiv.ofBijective φ.onVertex hφ.1).apply_symm_apply v)
    (funext fun e ↦ by
      rw [comp_onEdgeDir, id_onEdgeDir, mapDir_def]; dsimp only [IsIso.inv]
      have h : ∀ d : Dir E₂, d.edge = e → (if d.isFwd = true then d else d.rev) = .fwd e := by
        rintro ⟨_, _ | _⟩ rfl <;> rfl
      exact h _ ((Equiv.ofBijective (fun e : E₁ ↦ (φ.onEdgeDir e).edge) hφ.2).apply_symm_apply e))
theorem IsIso.bettiNumber_eq [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
    {φ : GraphMorphism G₁ G₂} (hφ : φ.IsIso) : G₁.bettiNumber = G₂.bettiNumber := by
  rw [bettiNumber_def, bettiNumber_def, Fintype.card_of_bijective hφ.1,
    Fintype.card_of_bijective hφ.2]
/-- Canonical topological homeomorphism `G₁.Point ≃ₜ G₂.Point` induced by `hφ : φ.IsIso`. -/
noncomputable def IsIso.toHomeomorph [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    [Finite E₁] [Finite E₂] {φ : GraphMorphism G₁ G₂} (hφ : φ.IsIso) : G₁.Point ≃ₜ G₂.Point where
  toFun := φ.toGraphMap.toContinuousMap
  invFun := hφ.inv.toGraphMap.toContinuousMap
  left_inv x := by
    simpa [hφ.inv_comp] using (ContinuousMap.congr_fun (toContinuousMap_comp hφ.inv φ) x).symm
  right_inv y := by
    simpa [hφ.comp_inv] using (ContinuousMap.congr_fun (toContinuousMap_comp φ hφ.inv) y).symm
  continuous_toFun := φ.toGraphMap.continuous_toFun
  continuous_invFun := hφ.inv.toGraphMap.continuous_toFun
@[simp, grind =] lemma IsIso.toHomeomorph_toContinuousMap [Fact G₁.IsPreconnected]
    [Fact G₂.IsPreconnected] [Finite E₁] [Finite E₂] {φ : GraphMorphism G₁ G₂} (hφ : φ.IsIso) :
    (hφ.toHomeomorph : C(G₁.Point, G₂.Point)) = φ.toGraphMap.toContinuousMap := rfl
theorem IsIso.exists_homotopyEquiv [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    [Finite E₁] [Finite E₂] {φ : GraphMorphism G₁ G₂} (hφ : φ.IsIso) :
    ∃ e : G₁.Point ≃ₕ G₂.Point, e.toFun = φ.toGraphMap.toContinuousMap :=
  ⟨hφ.toHomeomorph.toHomotopyEquiv, rfl⟩

end GraphMorphism
end ImmersionsAndIsos

/-! ### 2. Elementary Stallings Folds (Type I & Type II) -/

section ElementaryFolds
universe u v
variable {V : Type u} {E : Type v}

/-- Quotient vertex carrier of an elementary Stallings fold identifying `d₂` into `d₁`. -/
abbrev FoldVertex (G : MetricGraph V E Empty) (d₁ d₂ : Dir E) : Type u :=
  {w : V // w = G.dirTgt d₂ → G.dirTgt d₁ = G.dirTgt d₂}
/-- Bounded-edge carrier of an elementary Stallings fold omitting `d₂.edge`. -/
abbrev FoldEdge (d₂ : Dir E) : Type v := {e : E // e ≠ d₂.edge}
/-- Canonical vertex projection `V → FoldVertex G d₁ d₂` sending `G.dirTgt d₂` to `G.dirTgt d₁`. -/
noncomputable def foldVertexMap (G : MetricGraph V E Empty) (d₁ d₂ : Dir E) :
    V → FoldVertex G d₁ d₂ := fun w ↦ by
  classical exact if hw : w = G.dirTgt d₂ then ⟨G.dirTgt d₁, id⟩ else ⟨w, fun h ↦ absurd h hw⟩

lemma foldVertexMap_val_of_ne (G : MetricGraph V E Empty) (d₁ d₂ : Dir E) {w : V}
    (hw : w ≠ G.dirTgt d₂) : (foldVertexMap G d₁ d₂ w).1 = w := by
  classical dsimp [foldVertexMap]; rw [dite_eq_right_of_eq_false (eq_false hw)]
@[simp, grind =] lemma foldVertexMap_dirTgt_left (G : MetricGraph V E Empty) (d₁ d₂ : Dir E) :
    foldVertexMap G d₁ d₂ (G.dirTgt d₁) = ⟨G.dirTgt d₁, id⟩ := by
  classical apply Subtype.ext; dsimp [foldVertexMap]; split_ifs <;> rfl
@[simp, grind =] lemma foldVertexMap_dirTgt_right (G : MetricGraph V E Empty) (d₁ d₂ : Dir E) :
    foldVertexMap G d₁ d₂ (G.dirTgt d₂) = foldVertexMap G d₁ d₂ (G.dirTgt d₁) := by
  classical rw [foldVertexMap_dirTgt_left]; apply Subtype.ext; dsimp [foldVertexMap]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
lemma foldVertexMap_coe (G : MetricGraph V E Empty) (d₁ d₂ : Dir E) (w : FoldVertex G d₁ d₂) :
    foldVertexMap G d₁ d₂ w.1 = w := by
  classical apply Subtype.ext; dsimp [foldVertexMap]; split_ifs with hw
  exacts [(w.2 hw).trans hw.symm, rfl]
theorem foldVertexMap_surjective (G : MetricGraph V E Empty) (d₁ d₂ : Dir E) :
    Function.Surjective (foldVertexMap G d₁ d₂) := fun w ↦ ⟨w.1, foldVertexMap_coe G d₁ d₂ w⟩

/-- Elementary Stallings fold metric graph obtained by folding `d₂` onto `d₁` when
`G.dirSrc d₁ = G.dirSrc d₂` and `d₁.edge ≠ d₂.edge`. -/
noncomputable def foldGraph (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (_hsrc : G.dirSrc d₁ = G.dirSrc d₂) (_hne : d₁.edge ≠ d₂.edge) :
    MetricGraph (FoldVertex G d₁ d₂) (FoldEdge d₂) Empty :=
  ofEdgeLen (fun e ↦ foldVertexMap G d₁ d₂ (G.src e.1))
    (fun e ↦ foldVertexMap G d₁ d₂ (G.tgt e.1))
    (fun e ↦ G.edgeLen e.1) (fun e ↦ G.edgeLen_pos e.1) Empty.elim

@[simp, grind =] lemma foldGraph_src (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) (e : FoldEdge d₂) :
    (foldGraph G d₁ d₂ hsrc hne).src e = foldVertexMap G d₁ d₂ (G.src e.1) := rfl
@[simp, grind =] lemma foldGraph_tgt (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) (e : FoldEdge d₂) :
    (foldGraph G d₁ d₂ hsrc hne).tgt e = foldVertexMap G d₁ d₂ (G.tgt e.1) := rfl
@[simp, grind =] lemma foldGraph_edgeLen (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) (e : FoldEdge d₂) :
    (foldGraph G d₁ d₂ hsrc hne).edgeLen e = G.edgeLen e.1 := ofEdgeLen_edgeLen _ _ _ _ _ e
@[simp, grind =] lemma foldGraph_dirSrc (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) (d : Dir (FoldEdge d₂)) :
    (foldGraph G d₁ d₂ hsrc hne).dirSrc d =
      foldVertexMap G d₁ d₂ (G.dirSrc ⟨d.edge.1, d.isFwd⟩) := by rcases d with ⟨_, _ | _⟩ <;> rfl
@[simp, grind =] lemma foldGraph_dirTgt (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) (d : Dir (FoldEdge d₂)) :
    (foldGraph G d₁ d₂ hsrc hne).dirTgt d =
      foldVertexMap G d₁ d₂ (G.dirTgt ⟨d.edge.1, d.isFwd⟩) := by rcases d with ⟨_, _ | _⟩ <;> rfl

/-- Canonical quotient Stallings `GraphMorphism G (foldGraph G d₁ d₂ hsrc hne)` identifying `d₂`
with `d₁`. -/
noncomputable def foldMorphism (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) :
    GraphMorphism G (foldGraph G d₁ d₂ hsrc hne) where
  onVertex := foldVertexMap G d₁ d₂
  onEdgeDir e := by
    classical
    exact if he : e = d₂.edge then ⟨⟨d₁.edge, hne⟩, d₁.isFwd == d₂.isFwd⟩ else .fwd ⟨e, he⟩
  dirSrc_onEdgeDir e := by
    classical split_ifs with he
    · rw [foldGraph_dirSrc]
      rcases d₁ with ⟨e₁, _ | _⟩ <;> rcases d₂ with ⟨e₂, _ | _⟩ <;> (dsimp at he hsrc ⊢; rw [he])
      exacts [(foldVertexMap_dirTgt_right G ⟨e₁, false⟩ ⟨e₂, false⟩).symm,
        congrArg (foldVertexMap G ⟨e₁, false⟩ ⟨e₂, true⟩) hsrc,
        (foldVertexMap_dirTgt_right G ⟨e₁, true⟩ ⟨e₂, false⟩).symm,
        congrArg (foldVertexMap G ⟨e₁, true⟩ ⟨e₂, true⟩) hsrc]
    · rfl
  dirTgt_onEdgeDir e := by
    classical split_ifs with he
    · rw [foldGraph_dirTgt]
      rcases d₁ with ⟨e₁, _ | _⟩ <;> rcases d₂ with ⟨e₂, _ | _⟩ <;> (dsimp at he hsrc ⊢; rw [he])
      exacts [congrArg (foldVertexMap G ⟨e₁, false⟩ ⟨e₂, false⟩) hsrc,
        (foldVertexMap_dirTgt_right G ⟨e₁, false⟩ ⟨e₂, true⟩).symm,
        congrArg (foldVertexMap G ⟨e₁, true⟩ ⟨e₂, false⟩) hsrc,
        (foldVertexMap_dirTgt_right G ⟨e₁, true⟩ ⟨e₂, true⟩).symm]
    · rfl
@[simp, grind =] lemma foldMorphism_onVertex (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) (w : V) :
    (foldMorphism G d₁ d₂ hsrc hne).onVertex w = foldVertexMap G d₁ d₂ w := rfl
lemma foldMorphism_mapDir_of_edge_ne (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) {d : Dir E}
    (hd : d.edge ≠ d₂.edge) :
    (foldMorphism G d₁ d₂ hsrc hne).mapDir d = ⟨⟨d.edge, hd⟩, d.isFwd⟩ := by
  classical rcases d with ⟨e, _ | _⟩
  · change ((foldMorphism G d₁ d₂ hsrc hne).onEdgeDir e).rev = ⟨⟨e, hd⟩, false⟩
    dsimp [foldMorphism]; rw [dite_eq_right_of_eq_false (eq_false hd)]; rfl
  · change (foldMorphism G d₁ d₂ hsrc hne).onEdgeDir e = ⟨⟨e, hd⟩, true⟩
    dsimp [foldMorphism]; rw [dite_eq_right_of_eq_false (eq_false hd)]; rfl
@[simp, grind =] theorem foldMorphism_mapDir_eq (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) :
    (foldMorphism G d₁ d₂ hsrc hne).mapDir d₂ = (foldMorphism G d₁ d₂ hsrc hne).mapDir d₁ := by
  classical rw [foldMorphism_mapDir_of_edge_ne G d₁ d₂ hsrc hne hne]
  rcases d₂ with ⟨e₂, b₂⟩; rw [GraphMorphism.mapDir_def]; dsimp only [foldMorphism]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]; cases b₂ <;> cases d₁.isFwd <;> rfl
theorem foldMorphism_mapDir_surjective (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) :
    Function.Surjective (foldMorphism G d₁ d₂ hsrc hne).mapDir := fun ⟨⟨e, he⟩, b⟩ ↦
  ⟨⟨e, b⟩, foldMorphism_mapDir_of_edge_ne G d₁ d₂ hsrc hne he⟩
/-- Universal descent of a `GraphMorphism G Δ` identifying `d₁` and `d₂` through `foldGraph`. -/
def foldDescend {V' E' : Type*} (G : MetricGraph V E Empty) {Δ : MetricGraph V' E' Empty}
    (d₁ d₂ : Dir E) (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge)
    (φ : GraphMorphism G Δ) (hφ : φ.mapDir d₁ = φ.mapDir d₂) :
    GraphMorphism (foldGraph G d₁ d₂ hsrc hne) Δ where
  onVertex w := φ.onVertex w.1
  onEdgeDir e := φ.onEdgeDir e.1
  dirSrc_onEdgeDir e := by
    classical rw [φ.dirSrc_onEdgeDir, foldGraph_src]; dsimp [foldVertexMap]; split_ifs with hw
    exacts [by rw [hw, ← φ.dirTgt_mapDir, ← φ.dirTgt_mapDir, hφ], rfl]
  dirTgt_onEdgeDir e := by
    classical rw [φ.dirTgt_onEdgeDir, foldGraph_tgt]; dsimp [foldVertexMap]; split_ifs with hw
    exacts [by rw [hw, ← φ.dirTgt_mapDir, ← φ.dirTgt_mapDir, hφ], rfl]
@[simp, grind =] theorem foldDescend_comp {V' E' : Type*} (G : MetricGraph V E Empty)
    {Δ : MetricGraph V' E' Empty} (d₁ d₂ : Dir E) (hsrc : G.dirSrc d₁ = G.dirSrc d₂)
    (hne : d₁.edge ≠ d₂.edge) (φ : GraphMorphism G Δ) (hφ : φ.mapDir d₁ = φ.mapDir d₂) :
    (foldDescend G d₁ d₂ hsrc hne φ hφ).comp (foldMorphism G d₁ d₂ hsrc hne) = φ := by
  classical refine GraphMorphism.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · change φ.onVertex (foldVertexMap G d₁ d₂ w).1 = φ.onVertex w
    dsimp [foldVertexMap]; split_ifs with hw
    exacts [by rw [hw, ← φ.dirTgt_mapDir, ← φ.dirTgt_mapDir, hφ], rfl]
  · change (foldDescend G d₁ d₂ hsrc hne φ hφ).mapDir
      ((foldMorphism G d₁ d₂ hsrc hne).onEdgeDir w) = φ.onEdgeDir w
    dsimp [foldMorphism]; split_ifs with hw
    · rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩; dsimp at hw; subst hw
      rw [GraphMorphism.mapDir_def, GraphMorphism.mapDir_def] at hφ
      rw [GraphMorphism.mapDir_def]; dsimp only [foldDescend]
      cases b₁ <;> cases b₂ <;> first
        | simpa using congrArg Dir.rev hφ
        | simpa using hφ
    · rfl
theorem foldDescend_unique {V' E' : Type*} (G : MetricGraph V E Empty)
    {Δ : MetricGraph V' E' Empty} (d₁ d₂ : Dir E) (hsrc : G.dirSrc d₁ = G.dirSrc d₂)
    (hne : d₁.edge ≠ d₂.edge) (φ : GraphMorphism G Δ) (hφ : φ.mapDir d₁ = φ.mapDir d₂)
    {ψ : GraphMorphism (foldGraph G d₁ d₂ hsrc hne) Δ}
    (hψ : ψ.comp (foldMorphism G d₁ d₂ hsrc hne) = φ) :
    ψ = foldDescend G d₁ d₂ hsrc hne φ hφ := by
  classical subst hψ; refine GraphMorphism.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · change ψ.onVertex w = ψ.onVertex (foldVertexMap G d₁ d₂ w.1); rw [foldVertexMap_coe]
  · change ψ.onEdgeDir w = ψ.mapDir ((foldMorphism G d₁ d₂ hsrc hne).onEdgeDir w.1)
    dsimp [foldMorphism]; rw [dite_eq_right_of_eq_false (eq_false w.2)]; rfl
theorem isPreconnected_foldGraph (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) (hG : G.IsPreconnected) :
    (foldGraph G d₁ d₂ hsrc hne).IsPreconnected :=
  (foldMorphism G d₁ d₂ hsrc hne).isPreconnected_of_surjective (foldVertexMap_surjective G d₁ d₂) hG
theorem isConnected_foldGraph (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) (hG : G.IsConnected) :
    (foldGraph G d₁ d₂ hsrc hne).IsConnected :=
  (foldMorphism G d₁ d₂ hsrc hne).isConnected_of_surjective (foldVertexMap_surjective G d₁ d₂) hG
/-- Propagate `[Fact G.IsPreconnected]` to `foldGraph G d₁ d₂ hsrc hne`. -/
instance instFactIsPreconnectedFoldGraph (G : MetricGraph V E Empty) [Fact G.IsPreconnected]
    (d₁ d₂ : Dir E) (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) :
    Fact (foldGraph G d₁ d₂ hsrc hne).IsPreconnected :=
  ⟨isPreconnected_foldGraph G d₁ d₂ hsrc hne Fact.out⟩
/-- Propagate `[Fact G.IsConnected]` to `foldGraph G d₁ d₂ hsrc hne`. -/
instance instFactIsConnectedFoldGraph (G : MetricGraph V E Empty) [Fact G.IsConnected]
    (d₁ d₂ : Dir E) (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) :
    Fact (foldGraph G d₁ d₂ hsrc hne).IsConnected :=
  ⟨isConnected_foldGraph G d₁ d₂ hsrc hne Fact.out⟩
private lemma card_foldEdge [Fintype E] (d₂ : Dir E) [Fintype (FoldEdge d₂)] :
    Fintype.card (FoldEdge d₂) + 1 = Fintype.card E := by
  classical
  have h := Fintype.card_subtype_compl (fun e : E ↦ e ≠ d₂.edge)
  have hle := Fintype.card_subtype_le (fun e : E ↦ e ≠ d₂.edge)
  have hc : Fintype.card {e : E // ¬ e ≠ d₂.edge} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨d₂.edge, not_not.mpr rfl⟩,
      fun ⟨e, he⟩ ↦ Subtype.ext (not_not.mp he)⟩
  have heq : Fintype.card (FoldEdge d₂) = Fintype.card {e : E // e ≠ d₂.edge} :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- A Type I elementary Stallings fold (`G.dirTgt d₁ ≠ G.dirTgt d₂`) preserves `bettiNumber`. -/
theorem bettiNumber_foldGraph_of_ne [Fintype V] [Fintype E] (G : MetricGraph V E Empty)
    (d₁ d₂ : Dir E) (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge)
    (htgt : G.dirTgt d₁ ≠ G.dirTgt d₂) [Fintype (FoldVertex G d₁ d₂)] [Fintype (FoldEdge d₂)] :
    (foldGraph G d₁ d₂ hsrc hne).bettiNumber = G.bettiNumber := by
  classical
  have hv : Fintype.card (FoldVertex G d₁ d₂) + 1 = Fintype.card V := by
    have h := Fintype.card_subtype_compl
      (fun w : V ↦ w = G.dirTgt d₂ → G.dirTgt d₁ = G.dirTgt d₂)
    have hle := Fintype.card_subtype_le
      (fun w : V ↦ w = G.dirTgt d₂ → G.dirTgt d₁ = G.dirTgt d₂)
    have hc : Fintype.card {w : V // ¬ (w = G.dirTgt d₂ → G.dirTgt d₁ = G.dirTgt d₂)} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨G.dirTgt d₂, fun f ↦ htgt (f rfl)⟩,
        fun ⟨w, hw⟩ ↦ Subtype.ext (by by_contra hne'; exact hw fun h ↦ absurd h hne')⟩
    have heq : Fintype.card (FoldVertex G d₁ d₂) =
        Fintype.card {w : V // w = G.dirTgt d₂ → G.dirTgt d₁ = G.dirTgt d₂} :=
      Fintype.card_congr (Equiv.refl _)
    omega
  have he := card_foldEdge d₂
  rw [bettiNumber_def, bettiNumber_def]; omega

/-- A Type II elementary Stallings fold (`G.dirTgt d₁ = G.dirTgt d₂`) on a finite connected graph
decreases `bettiNumber` by `1`. -/
theorem bettiNumber_foldGraph_of_eq [Fintype V] [Fintype E] (G : MetricGraph V E Empty)
    [Fact G.IsConnected] (d₁ d₂ : Dir E) (hsrc : G.dirSrc d₁ = G.dirSrc d₂)
    (hne : d₁.edge ≠ d₂.edge) (htgt : G.dirTgt d₁ = G.dirTgt d₂)
    [Fintype (FoldVertex G d₁ d₂)] [Fintype (FoldEdge d₂)] :
    (foldGraph G d₁ d₂ hsrc hne).bettiNumber + 1 = G.bettiNumber := by
  have hv : Fintype.card (FoldVertex G d₁ d₂) = Fintype.card V :=
    Fintype.card_of_bijective ⟨Subtype.val_injective, fun w ↦ ⟨⟨w, fun _ ↦ htgt⟩, rfl⟩⟩
  have he := card_foldEdge d₂
  have hle := (foldGraph G d₁ d₂ hsrc hne).card_vertex_le_card_bEdge_add_one Fact.out
  rw [bettiNumber_def, bettiNumber_def]; omega

private noncomputable def foldDeltaWalk (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (w : V) : G.Walk w (foldVertexMap G d₁ d₂ w).1 := by
  classical
  exact if hw : w = G.dirTgt d₂ then
    (Walk.consDir d₂.rev ((G.dirSrc_rev d₂).trans hw.symm) ((G.dirTgt_rev d₂).trans hsrc.symm)
      (Walk.consDir d₁ rfl rfl (Walk.nil (G := G) (G.dirTgt d₁)))).cast rfl
      (by dsimp [foldVertexMap]; rw [dite_eq_left_of_eq_true (eq_true hw)])
  else (Walk.nil (G := G) w).cast rfl (foldVertexMap_val_of_ne G d₁ d₂ hw).symm

private lemma foldDeltaWalk_steps_of_ne (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) {w : V} (hw : w ≠ G.dirTgt d₂) :
    (foldDeltaWalk G d₁ d₂ hsrc w).steps = [] := by
  classical dsimp [foldDeltaWalk]
  rw [dite_eq_right_of_eq_false (eq_false hw), Walk.steps_cast, Walk.steps_nil]
private lemma foldDeltaWalk_steps_dirTgt_right (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) :
    (foldDeltaWalk G d₁ d₂ hsrc (G.dirTgt d₂)).steps = [d₂.rev, d₁] := by
  classical dsimp [foldDeltaWalk]
  rw [dite_eq_left_of_eq_true (eq_true rfl), Walk.steps_cast, Walk.steps_consDir,
    Walk.steps_consDir, Walk.steps_nil]
private lemma reduceSteps_map_foldMorphism_foldDeltaWalk (G : MetricGraph V E Empty)
    (d₁ d₂ : Dir E) (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) (w : V) :
    Dir.reduceSteps
      (((foldDeltaWalk G d₁ d₂ hsrc w).steps).map (foldMorphism G d₁ d₂ hsrc hne).mapDir) = [] := by
  by_cases hw : w = G.dirTgt d₂
  · subst hw; rw [foldDeltaWalk_steps_dirTgt_right, List.map_cons, List.map_cons, List.map_nil,
      GraphMorphism.mapDir_rev, foldMorphism_mapDir_eq]
    have hc := Dir.reduceSteps_cons_rev_cons ((foldMorphism G d₁ d₂ hsrc hne).mapDir d₁).rev []
    rwa [Dir.rev_rev, Dir.reduceSteps_nil] at hc
  · rw [foldDeltaWalk_steps_of_ne G d₁ d₂ hsrc hw]; rfl

private noncomputable def foldTypeIInvMap (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) :
    GraphMap (foldGraph G d₁ d₂ hsrc hne) G where
  onVertex w := w.1
  onEdge e := (foldDeltaWalk G d₁ d₂ hsrc (G.src e.1)).reverse.append
    (Walk.consFwd e.1 rfl rfl (foldDeltaWalk G d₁ d₂ hsrc (G.tgt e.1)))

private lemma foldTypeIInvMap_mapDirWalk_steps (G : MetricGraph V E Empty) (d₁ d₂ : Dir E)
    (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge) (d : Dir (FoldEdge d₂)) :
    ((foldTypeIInvMap G d₁ d₂ hsrc hne).mapDirWalk d).steps =
      (foldDeltaWalk G d₁ d₂ hsrc (G.dirSrc ⟨d.edge.1, d.isFwd⟩)).steps.reverse.map Dir.rev ++
        ⟨d.edge.1, d.isFwd⟩ ::
          (foldDeltaWalk G d₁ d₂ hsrc (G.dirTgt ⟨d.edge.1, d.isFwd⟩)).steps := by
  rcases d with ⟨e, _ | _⟩
  · change ((foldTypeIInvMap G d₁ d₂ hsrc hne).onEdge e).reverse.steps = _
    dsimp [foldTypeIInvMap]
    simp only [Walk.steps_reverse, Walk.steps_append, Walk.steps_consFwd, List.append_assoc,
      List.map_append, List.reverse_append, List.map_reverse, List.reverse_reverse, List.map_map,
      List.map_cons, List.reverse_cons, List.singleton_append, Function.comp_def, Dir.rev_rev,
      List.map_id', Dir.rev_fwd]; rfl
  · change ((foldTypeIInvMap G d₁ d₂ hsrc hne).onEdge e).steps = _
    dsimp [foldTypeIInvMap]; rw [Walk.steps_append, Walk.steps_reverse, Walk.steps_consFwd]; rfl

/-- Every Type I elementary Stallings fold (`G.dirTgt d₁ ≠ G.dirTgt d₂`) induces a topological
homotopy equivalence `G.Point ≃ₕ (foldGraph G d₁ d₂ hsrc hne).Point`. -/
theorem exists_homotopyEquiv_foldGraph_of_ne (G : MetricGraph V E Empty) [Fact G.IsPreconnected]
    [Finite E] (d₁ d₂ : Dir E) (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge)
    (htgt : G.dirTgt d₁ ≠ G.dirTgt d₂) :
    ∃ equiv : G.Point ≃ₕ (foldGraph G d₁ d₂ hsrc hne).Point,
      equiv.toFun = (foldMorphism G d₁ d₂ hsrc hne).toGraphMap.toContinuousMap := by
  let G' := foldGraph G d₁ d₂ hsrc hne
  let φ := foldMorphism G d₁ d₂ hsrc hne
  let g := foldTypeIInvMap G d₁ d₂ hsrc hne
  have hleft_conj : ContinuousMap.Homotopic (g.comp φ.toGraphMap).toContinuousMap
      (GraphMap.id G).toContinuousMap := by
    let γ₁ : ∀ w : V, G.Walk ((g.comp φ.toGraphMap).onVertex w) ((GraphMap.id G).onVertex w) :=
      fun w ↦ (foldDeltaWalk G d₁ d₂ hsrc w).reverse
    have hγ₁ : ∀ w, (γ₁ w).steps = (foldDeltaWalk G d₁ d₂ hsrc w).steps.reverse.map Dir.rev :=
      fun w ↦ Walk.steps_reverse _
    refine GraphMap.homotopic_of_walk_conj (g.comp φ.toGraphMap) (GraphMap.id G) γ₁
      fun e ↦ Walk.eq_of_steps_eq ?_
    rw [Walk.steps_reduce, Walk.steps_reduce, Walk.steps_append, Walk.steps_append, hγ₁, hγ₁]
    have hg_comp : ((g.comp φ.toGraphMap).onEdge e).steps =
        (g.mapDirWalk (φ.onEdgeDir e)).steps := by
      have hmap_single : ∀ {a b : FoldVertex G d₁ d₂} (d' : Dir (FoldEdge d₂))
          (hs' : G'.dirSrc d' = a) (ht' : G'.dirTgt d' = b),
          (g.mapWalk (Walk.consDir d' hs' ht' (.nil b))).steps = (g.mapDirWalk d').steps := by
        rintro a b ⟨e₀, _ | _⟩ hs' ht'
        · change G'.dirSrc (.bwd e₀) = a at hs'; change G'.dirTgt (.bwd e₀) = b at ht'
          rw [G'.dirSrc_bwd] at hs'; rw [G'.dirTgt_bwd] at ht'
          change (g.mapWalk (Walk.consDir (.bwd e₀) hs' ht' (.nil b))).steps = _
          rw [Walk.consDir_bwd, g.mapWalk_consBwd, g.mapWalk_nil, Walk.append_nil, Walk.steps_cast]
          exact (congrArg Walk.steps (g.mapDirWalk_bwd e₀)).symm
        · change G'.dirSrc (.fwd e₀) = a at hs'; change G'.dirTgt (.fwd e₀) = b at ht'
          rw [G'.dirSrc_fwd] at hs'; rw [G'.dirTgt_fwd] at ht'
          change (g.mapWalk (Walk.consDir (.fwd e₀) hs' ht' (.nil b))).steps = _
          rw [Walk.consDir_fwd, g.mapWalk_consFwd, g.mapWalk_nil, Walk.append_nil, Walk.steps_cast]
          exact (congrArg Walk.steps (g.mapDirWalk_fwd e₀)).symm
      exact hmap_single (φ.onEdgeDir e) (φ.dirSrc_onEdgeDir e) (φ.dirTgt_onEdgeDir e)
    have hid_e : ((GraphMap.id G).onEdge e).steps = [.fwd e] := by
      change (Walk.consFwd e rfl rfl (Walk.nil _)).steps = [.fwd e]; simp
    rw [hg_comp, hid_e]
    by_cases he : e = d₂.edge
    · rcases Dir.eq_or_eq_rev_of_edge_eq (d₁ := .fwd e) (d₂ := d₂) he with hd₂ | hd₂
      · have hmd : φ.onEdgeDir e = ⟨⟨d₁.edge, hne⟩, d₁.isFwd⟩ := by
          change φ.mapDir (.fwd e) = _; rw [hd₂, foldMorphism_mapDir_eq,
            foldMorphism_mapDir_of_edge_ne G d₁ d₂ hsrc hne hne]
        have hsrc_e : G.dirSrc d₁ = G.src e := hsrc.trans (by rw [← hd₂]; rfl)
        have htgt_e : G.tgt e = G.dirTgt d₂ := by rw [← hd₂]; rfl
        rw [hmd, foldTypeIInvMap_mapDirWalk_steps, show (⟨d₁.edge, d₁.isFwd⟩ : Dir E) = d₁ from rfl,
          hsrc_e, foldDeltaWalk_steps_of_ne G d₁ d₂ hsrc htgt, htgt_e,
          foldDeltaWalk_steps_dirTgt_right]
        have hd₂' : d₂ = .fwd e := hd₂.symm
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
          List.map_nil, Dir.rev_rev, hd₂', List.append_assoc, List.cons_append]
        rw [← Dir.reduceSteps_append_reduceSteps, Dir.reduceSteps_cons_rev_cons,
          Dir.reduceSteps_append_reduceSteps]
      · have hd₂' : d₂ = .bwd e := by
          rcases d₂ with ⟨_, _ | _⟩ <;> simp_all [Dir.rev_def, Dir.fwd_def, Dir.bwd_def]
        have hmd : φ.onEdgeDir e = ⟨⟨d₁.edge, hne⟩, !d₁.isFwd⟩ := by
          change φ.mapDir (.fwd e) = _; rw [hd₂, φ.mapDir_rev, foldMorphism_mapDir_eq,
            foldMorphism_mapDir_of_edge_ne G d₁ d₂ hsrc hne hne]; rfl
        have htgt_e : G.dirSrc d₁ = G.tgt e := hsrc.trans (by rw [hd₂']; rfl)
        have hsrc_e : G.src e = G.dirTgt d₂ := by rw [hd₂']; rfl
        rw [hmd, foldTypeIInvMap_mapDirWalk_steps,
          show (⟨d₁.edge, !d₁.isFwd⟩ : Dir E) = d₁.rev from rfl, G.dirSrc_rev, G.dirTgt_rev,
          foldDeltaWalk_steps_of_ne G d₁ d₂ hsrc htgt, htgt_e, hsrc_e,
          foldDeltaWalk_steps_dirTgt_right]
        simp only [hd₂', Dir.rev_bwd, Dir.rev_fwd, List.reverse_nil, List.map_nil, List.nil_append,
          List.cons_append, List.reverse_cons, List.map_cons]
        rw [Dir.reduceSteps_cons, Dir.reduceSteps_append_reverse_map_rev, Dir.consReducedSteps_nil]
        symm; rw [Dir.reduceSteps_cons, show [Dir.bwd e, Dir.fwd e] =
          (Dir.bwd e) :: (Dir.bwd e).rev :: [] from rfl, Dir.reduceSteps_cons_rev_cons,
          Dir.reduceSteps_nil, Dir.consReducedSteps_nil]
    · have hmd : φ.onEdgeDir e = ⟨⟨e, he⟩, true⟩ :=
        foldMorphism_mapDir_of_edge_ne G d₁ d₂ hsrc hne (d := .fwd e) he
      rw [hmd, foldTypeIInvMap_mapDirWalk_steps,
        show (⟨e, true⟩ : Dir E) = .fwd e from rfl, G.dirSrc_fwd, G.dirTgt_fwd,
        show ((foldDeltaWalk G d₁ d₂ hsrc (G.src e)).steps.reverse.map Dir.rev ++
            Dir.fwd e :: (foldDeltaWalk G d₁ d₂ hsrc (G.tgt e)).steps) ++
            ((foldDeltaWalk G d₁ d₂ hsrc (G.tgt e)).steps.reverse.map Dir.rev) =
          ((foldDeltaWalk G d₁ d₂ hsrc (G.src e)).steps.reverse.map Dir.rev ++ [.fwd e]) ++
            ((foldDeltaWalk G d₁ d₂ hsrc (G.tgt e)).steps ++
              (foldDeltaWalk G d₁ d₂ hsrc (G.tgt e)).steps.reverse.map Dir.rev) by simp,
        ← Dir.reduceSteps_append_reduceSteps, Dir.reduceSteps_append_reverse_map_rev,
        List.append_nil]
  have hright_conj : ContinuousMap.Homotopic (φ.toGraphMap.comp g).toContinuousMap
      (GraphMap.id G').toContinuousMap := by
    let γ₂ : ∀ w : FoldVertex G d₁ d₂,
        G'.Walk ((φ.toGraphMap.comp g).onVertex w) ((GraphMap.id G').onVertex w) :=
      fun w ↦ (Walk.nil w).cast (foldVertexMap_coe G d₁ d₂ w).symm rfl
    refine GraphMap.homotopic_of_walk_conj (φ.toGraphMap.comp g) (GraphMap.id G') γ₂
      fun e ↦ Walk.eq_of_steps_eq ?_
    rw [Walk.steps_reduce, Walk.steps_reduce, Walk.steps_append, Walk.steps_append]
    have hγ₂ : ∀ w, (γ₂ w).steps = [] := fun w ↦ Walk.steps_cast _ _ _
    have hid_e : ((GraphMap.id G').onEdge e).steps = [.fwd e] := by
      change (Walk.consFwd e rfl rfl (Walk.nil _)).steps = [.fwd e]; simp
    have hcomp_e : ((φ.toGraphMap.comp g).onEdge e).steps =
        (((foldDeltaWalk G d₁ d₂ hsrc (G.src e.1)).steps).map φ.mapDir).reverse.map Dir.rev ++
          (.fwd e :: ((foldDeltaWalk G d₁ d₂ hsrc (G.tgt e.1)).steps).map φ.mapDir) := by
      change (φ.toGraphMap.mapWalk (g.onEdge e)).steps = _
      rw [φ.steps_mapWalk_toGraphMap]; dsimp [g, foldTypeIInvMap]
      rw [Walk.steps_append, Walk.steps_reverse, Walk.steps_consFwd, List.map_append,
        List.map_cons, foldMorphism_mapDir_of_edge_ne G d₁ d₂ hsrc hne (d := .fwd e.1) e.2,
        ← List.map_reverse, List.map_map, List.map_map,
        show φ.mapDir ∘ Dir.rev = Dir.rev ∘ φ.mapDir from funext φ.mapDir_rev]; rfl
    rw [hcomp_e, hγ₂, hγ₂, hid_e, List.append_nil, List.nil_append, Dir.reduceSteps_singleton,
      ← Dir.reduceSteps_reduceSteps_append, Dir.reduceSteps_reverse_map_rev,
      reduceSteps_map_foldMorphism_foldDeltaWalk, List.reverse_nil, List.map_nil, List.nil_append,
      show Dir.fwd e :: List.map φ.mapDir (foldDeltaWalk G d₁ d₂ hsrc (G.tgt e.1)).steps =
        [.fwd e] ++ List.map φ.mapDir (foldDeltaWalk G d₁ d₂ hsrc (G.tgt e.1)).steps from rfl,
      ← Dir.reduceSteps_append_reduceSteps [.fwd e], reduceSteps_map_foldMorphism_foldDeltaWalk,
      List.append_nil, Dir.reduceSteps_singleton]
  exact ⟨{ toFun := φ.toGraphMap.toContinuousMap, invFun := g.toContinuousMap
           left_inv := (GraphMorphism.toContinuousMap_id (G₁ := G)) ▸
             (GraphMap.toContinuousMap_comp_homotopic g φ.toGraphMap).symm.trans hleft_conj
           right_inv := (GraphMorphism.toContinuousMap_id (G₁ := G')) ▸
             (GraphMap.toContinuousMap_comp_homotopic φ.toGraphMap g).symm.trans hright_conj }, rfl⟩

end ElementaryFolds

/-! ### 3. Fold Chains, Stallings Factorization & Homotopy-Equivalence Criterion -/

section StallingsFactorization
universe u v

/-- A finite sequence of elementary Stallings folds starting at `G` and terminating at `G'`. -/
inductive FoldChain : ∀ {V : Type u} {E : Type v} {V' : Type u} {E' : Type v},
    MetricGraph V E Empty → MetricGraph V' E' Empty → Type (max (u + 1) (v + 1))
  | refl {V : Type u} {E : Type v} (G : MetricGraph V E Empty) : FoldChain G G
  | step {V : Type u} {E : Type v} {V' : Type u} {E' : Type v}
      {G : MetricGraph V E Empty} {G' : MetricGraph V' E' Empty}
      (d₁ d₂ : Dir E) (hsrc : G.dirSrc d₁ = G.dirSrc d₂) (hne : d₁.edge ≠ d₂.edge)
      (tail : FoldChain (foldGraph G d₁ d₂ hsrc hne) G') : FoldChain G G'

namespace FoldChain

/-- Composite Stallings `GraphMorphism G G'` of a finite `FoldChain`. -/
noncomputable def morphism : ∀ {V : Type u} {E : Type v} {V' : Type u} {E' : Type v}
    {G : MetricGraph V E Empty} {G' : MetricGraph V' E' Empty},
    FoldChain G G' → GraphMorphism G G'
  | _, _, _, _, G, _, .refl _ => GraphMorphism.id G
  | _, _, _, _, G, _, .step d₁ d₂ hsrc hne tail =>
      (morphism tail).comp (foldMorphism G d₁ d₂ hsrc hne)

/-- Predicate stating that every elementary fold in `c : FoldChain G G'` is of Type I. -/
def AllTypeI : ∀ {V : Type u} {E : Type v} {V' : Type u} {E' : Type v}
    {G : MetricGraph V E Empty} {G' : MetricGraph V' E' Empty}, FoldChain G G' → Prop
  | _, _, _, _, _, _, .refl _ => True
  | _, _, _, _, G, _, .step d₁ d₂ _ _ tail => G.dirTgt d₁ ≠ G.dirTgt d₂ ∧ AllTypeI tail

/-- Number of Type II elementary folds (`dirTgt d₁ = dirTgt d₂`) in `c : FoldChain G G'`. -/
noncomputable def typeIICount : ∀ {V : Type u} {E : Type v} {V' : Type u} {E' : Type v}
    {G : MetricGraph V E Empty} {G' : MetricGraph V' E' Empty}, FoldChain G G' → ℕ
  | _, _, _, _, _, _, .refl _ => 0
  | _, _, _, _, G, _, .step d₁ d₂ _ _ tail =>
      (@ite _ (G.dirTgt d₁ = G.dirTgt d₂) (Classical.propDecidable _) 1 0) + typeIICount tail

variable {V : Type u} {E : Type v} {V' : Type u} {E' : Type v}
  {G : MetricGraph V E Empty} {G' : MetricGraph V' E' Empty}

theorem allTypeI_iff_typeIICount_eq_zero (c : FoldChain G G') :
    c.AllTypeI ↔ c.typeIICount = 0 := by
  classical induction c with
  | refl _ => exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
  | @step W₀ F₀ W₁ F₁ G₀ G₁ d₁ d₂ hsrc hne tail ih =>
    change (G₀.dirTgt d₁ ≠ G₀.dirTgt d₂ ∧ tail.AllTypeI) ↔
      (@ite _ (G₀.dirTgt d₁ = G₀.dirTgt d₂) (Classical.propDecidable _) 1 0) +
        tail.typeIICount = 0
    split_ifs with htgt <;> simp [htgt, ih]

theorem isPreconnected (c : FoldChain G G') (hG : G.IsPreconnected) : G'.IsPreconnected := by
  induction c with
  | refl _ => exact hG
  | step d₁ d₂ hsrc hne _ ih => exact ih (isPreconnected_foldGraph _ d₁ d₂ hsrc hne hG)
theorem isConnected (c : FoldChain G G') (hG : G.IsConnected) : G'.IsConnected := by
  induction c with
  | refl _ => exact hG
  | step d₁ d₂ hsrc hne _ ih => exact ih (isConnected_foldGraph _ d₁ d₂ hsrc hne hG)
theorem finite_vertex (c : FoldChain G G') : Finite V → Finite V' := by
  induction c with | refl _ => exact id | step _ _ _ _ _ ih => intro _; exact ih Subtype.finite
theorem finite_edge (c : FoldChain G G') : Finite E → Finite E' := by
  induction c with | refl _ => exact id | step _ _ _ _ _ ih => intro _; exact ih Subtype.finite

theorem bettiNumber_add_typeIICount (c : FoldChain G G')
    [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] [Fact G.IsConnected] :
    G'.bettiNumber + c.typeIICount = G.bettiNumber := by
  suffices h : ∀ {W : Type u} {F : Type v} {W' : Type u} {F' : Type v}
      {H : MetricGraph W F Empty} {H' : MetricGraph W' F' Empty} (c' : FoldChain H H')
      [Fintype W] [Fintype F] [Fintype W'] [Fintype F'] [Fact H.IsConnected],
      H'.bettiNumber + c'.typeIICount = H.bettiNumber from h c
  intro W F W' F' H H' c'; induction c' with
  | refl H =>
    intro hW1 hF1 hW2 hF2 _
    cases Subsingleton.elim hW1 hW2; cases Subsingleton.elim hF1 hF2
    exact Nat.add_zero H.bettiNumber
  | @step W₀ F₀ W₁ F₁ G₀ G₁ d₁ d₂ hsrc hne tail ih =>
    intro hW hF hW' hF' hconn; classical
    let _ := Subtype.fintype (fun w : W₀ ↦ w = G₀.dirTgt d₂ → G₀.dirTgt d₁ = G₀.dirTgt d₂)
    let _ := Subtype.fintype (fun e : F₀ ↦ e ≠ d₂.edge)
    have htail := ih
    change G₁.bettiNumber +
      ((@ite _ (G₀.dirTgt d₁ = G₀.dirTgt d₂) (Classical.propDecidable _) 1 0) +
        tail.typeIICount) = G₀.bettiNumber
    split_ifs with htgt
    · have hstep := bettiNumber_foldGraph_of_eq G₀ d₁ d₂ hsrc hne htgt; omega
    · have hstep := bettiNumber_foldGraph_of_ne G₀ d₁ d₂ hsrc hne htgt; omega

/-- Every finite chain of Type I Stallings folds induces a homotopy equivalence
`G.Point ≃ₕ G'.Point` realizing `c.morphism.toGraphMap.toContinuousMap`. -/
theorem AllTypeI.exists_homotopyEquiv {c : FoldChain G G'} (hc : c.AllTypeI)
    [Fact G.IsPreconnected] [Fact G'.IsPreconnected] [Finite E] :
    ∃ equiv : G.Point ≃ₕ G'.Point, equiv.toFun = c.morphism.toGraphMap.toContinuousMap := by
  suffices h : ∀ {W : Type u} {F : Type v} {W' : Type u} {F' : Type v}
      {H : MetricGraph W F Empty} {H' : MetricGraph W' F' Empty} (c' : FoldChain H H'),
      c'.AllTypeI → [Fact H.IsPreconnected] → [Fact H'.IsPreconnected] → [Finite F] →
      ∃ equiv : H.Point ≃ₕ H'.Point,
        equiv.toFun = c'.morphism.toGraphMap.toContinuousMap from h c hc
  intro W F W' F' H H' c'; induction c' with
  | refl H =>
    intro _ h1 h2 _; cases Subsingleton.elim h1 h2
    exact ⟨ContinuousMap.HomotopyEquiv.refl H.Point,
      (GraphMorphism.toContinuousMap_id (G₁ := H)).symm⟩
  | step d₁ d₂ hsrc hne tail ih =>
    intro hstep h1 h2 hfin
    obtain ⟨e₁, he₁⟩ := MetricGraph.exists_homotopyEquiv_foldGraph_of_ne _ d₁ d₂ hsrc hne hstep.1
    obtain ⟨e₂, he₂⟩ := ih hstep.2
    refine ⟨e₁.trans e₂, ?_⟩
    change e₂.toFun.comp e₁.toFun =
      (tail.morphism.comp (foldMorphism _ d₁ d₂ hsrc hne)).toGraphMap.toContinuousMap
    rw [he₁, he₂, GraphMorphism.toContinuousMap_comp]

end FoldChain

/-- **Stallings' Fold Factorization Theorem**: every `GraphMorphism φ : G₁ → Δ` out of a graph with
finitely many bounded edges factors through a finite `FoldChain G₁ G'` followed by an immersion
`ψ : GraphMorphism G' Δ`. -/
theorem GraphMorphism.exists_stallingsFactorization {V₁ : Type u} {E₁ : Type v} {V₂ E₂ : Type*}
    {G₁ : MetricGraph V₁ E₁ Empty} {Δ : MetricGraph V₂ E₂ Empty} [Finite E₁]
    (φ : GraphMorphism G₁ Δ) :
    ∃ (V' : Type u) (E' : Type v) (G' : MetricGraph V' E' Empty) (c : FoldChain G₁ G')
      (ψ : GraphMorphism G' Δ), ψ.IsImmersion ∧ ψ.comp c.morphism = φ := by
  suffices h : ∀ (n : ℕ) {V : Type u} {E : Type v} [Finite E] {G : MetricGraph V E Empty}
      (φ : GraphMorphism G Δ), Nat.card E ≤ n →
      ∃ (V' : Type u) (E' : Type v) (G' : MetricGraph V' E' Empty) (c : FoldChain G G')
        (ψ : GraphMorphism G' Δ), ψ.IsImmersion ∧ ψ.comp c.morphism = φ from
    h (Nat.card E₁) φ le_rfl
  intro n; induction n with
  | zero =>
    intro V E _ G φ hcard
    have hempty : IsEmpty E := by
      let _ := Fintype.ofFinite E
      rwa [Nat.card_eq_fintype_card, Nat.le_zero, Fintype.card_eq_zero_iff] at hcard
    exact ⟨V, E, G, .refl G, φ, fun d₁ ↦ hempty.elim d₁.edge, φ.comp_id⟩
  | succ n ih =>
    intro V E _ G φ hcard
    by_cases himm : φ.IsImmersion
    · exact ⟨V, E, G, .refl G, φ, himm, φ.comp_id⟩
    · simp only [GraphMorphism.isImmersion_iff, not_forall] at himm
      obtain ⟨d₁, d₂, hsrc, hmap, hne_dir⟩ := himm
      have hne_edge : d₁.edge ≠ d₂.edge := GraphMorphism.edge_ne_of_mapDir_eq hne_dir hmap
      have hcard' : Nat.card (FoldEdge d₂) ≤ n := by
        let _ := Fintype.ofFinite E; classical
        let _ := Subtype.fintype (fun e : E ↦ e ≠ d₂.edge)
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        have hc := card_foldEdge d₂; omega
      obtain ⟨V', E', G', c, ψ, hψ_imm, hψ_eq⟩ :=
        ih (foldDescend G d₁ d₂ hsrc hne_edge φ hmap) hcard'
      refine ⟨V', E', G', .step d₁ d₂ hsrc hne_edge c, ψ, hψ_imm, ?_⟩
      change ψ.comp (c.morphism.comp (foldMorphism G d₁ d₂ hsrc hne_edge)) = φ
      rw [← GraphMorphism.comp_assoc, hψ_eq, foldDescend_comp]

/-- A Stallings immersion `ψ : G' → G` from a preconnected graph whose reduced loop action at `u₀`
surjects onto reduced loops at `ψ.onVertex u₀` is injective on vertices. -/
theorem GraphMorphism.IsImmersion.onVertex_injective_of_closedWalk_surj {V' E' V E : Type*}
    {G' : MetricGraph V' E' Empty} {G : MetricGraph V E Empty}
    (hG' : G'.IsPreconnected) {ψ : GraphMorphism G' G} (hψ : ψ.IsImmersion) (u₀ : V')
    (hsurj : ∀ w : G.Walk (ψ.onVertex u₀) (ψ.onVertex u₀), w.IsReduced →
      ∃ p : G'.Walk u₀ u₀, (ψ.toGraphMap.mapWalk p).reduce = w) :
    Function.Injective ψ.onVertex := by
  intro v₁ v₂ hv
  obtain ⟨α₁⟩ := hG' u₀ v₁; obtain ⟨α₂⟩ := hG' u₀ v₂
  let q₁ : G.Walk (ψ.onVertex u₀) (ψ.onVertex v₁) := ψ.toGraphMap.mapWalk α₁
  let q₂ : G.Walk (ψ.onVertex u₀) (ψ.onVertex v₂) := ψ.toGraphMap.mapWalk α₂
  let w : G.Walk (ψ.onVertex u₀) (ψ.onVertex u₀) := (q₁.cast rfl hv).append q₂.reverse
  obtain ⟨p, hp⟩ := hsurj w.reduce w.reduce_isReduced
  have hp_s : Dir.reduceSteps (ψ.toGraphMap.mapWalk p).steps = Dir.reduceSteps w.steps := by
    rw [← Walk.steps_reduce, ← Walk.steps_reduce]; exact congrArg Walk.steps hp
  have hsteps : (p.reverse.append α₁).reduce.steps.map ψ.mapDir =
      α₂.reduce.steps.map ψ.mapDir := by
    rw [← ψ.steps_mapWalk_toGraphMap, ← ψ.steps_mapWalk_toGraphMap, hψ.mapWalk_reduce,
      hψ.mapWalk_reduce, Walk.steps_reduce, Walk.steps_reduce, GraphMap.mapWalk_append,
      GraphMap.mapWalk_reverse, Walk.steps_append, Walk.steps_reverse,
      ← Dir.reduceSteps_reduceSteps_append, Dir.reduceSteps_reverse_map_rev, hp_s,
      ← Dir.reduceSteps_reverse_map_rev]
    have hw_s : w.steps = q₁.steps ++ q₂.steps.reverse.map Dir.rev := by
      simp [w, Walk.steps_append, Walk.steps_reverse]
    rw [hw_s, List.reverse_append, List.map_append, ← List.map_reverse, List.reverse_reverse,
      List.map_map, show (Dir.rev ∘ Dir.rev : Dir E → Dir E) = _root_.id from funext Dir.rev_rev,
      List.map_id, Dir.reduceSteps_reduceSteps_append, List.append_assoc,
      ← Dir.reduceSteps_append_reduceSteps q₂.steps]
    change Dir.reduceSteps (q₂.steps ++ Dir.reduceSteps (q₁.steps.reverse.map Dir.rev ++ q₁.steps))
      = Dir.reduceSteps q₂.steps
    rw [Dir.reduceSteps_reverse_map_rev_append, List.append_nil]
  exact (hψ.eq_and_heq_of_steps_map_eq hsteps).1

/-- A Stallings immersion that is injective on vertices is also injective on underlying unoriented
edges. -/
theorem GraphMorphism.IsImmersion.edge_injective_of_onVertex_injective {V' E' V E : Type*}
    {G' : MetricGraph V' E' Empty} {G : MetricGraph V E Empty}
    {ψ : GraphMorphism G' G} (hψ : ψ.IsImmersion) (hv : Function.Injective ψ.onVertex) :
    Function.Injective (fun e : E' ↦ (ψ.onEdgeDir e).edge) := by
  intro e₁ e₂ he; dsimp only at he
  rcases Dir.eq_or_eq_rev_of_edge_eq he with hdir | hdir
  · have hsrc : G'.src e₁ = G'.src e₂ := hv <| by
      rw [← ψ.dirSrc_onEdgeDir, ← ψ.dirSrc_onEdgeDir, hdir]
    injection hψ (.fwd e₁) (.fwd e₂) hsrc hdir
  · have hsrc : G'.src e₁ = G'.tgt e₂ := hv <| by
      rw [← ψ.dirSrc_onEdgeDir, hdir, G.dirSrc_rev, ψ.dirTgt_onEdgeDir]
    injection hψ (.fwd e₁) (.bwd e₂) hsrc (hdir.trans (ψ.mapDir_bwd e₂).symm)

/-- A Stallings immersion `ψ : G' → G` between preconnected graphs that surjects onto reduced loops
at `ψ.onVertex u₀` is an isomorphism whenever every edge of `G` belongs to some reduced closed walk
at `ψ.onVertex u₀` (i.e. `G` is a core graph with no hanging trees). -/
theorem GraphMorphism.IsImmersion.isIso_of_closedWalk_surj {V' E' V E : Type*}
    {G' : MetricGraph V' E' Empty} {G : MetricGraph V E Empty}
    (hG' : G'.IsPreconnected) (hG : G.IsPreconnected) {ψ : GraphMorphism G' G}
    (hψ : ψ.IsImmersion) (u₀ : V')
    (hsurj : ∀ w : G.Walk (ψ.onVertex u₀) (ψ.onVertex u₀), w.IsReduced →
      ∃ p : G'.Walk u₀ u₀, (ψ.toGraphMap.mapWalk p).reduce = w)
    (hcore : ∀ e : E, ∃ w : G.Walk (ψ.onVertex u₀) (ψ.onVertex u₀),
      w.IsReduced ∧ ∃ d ∈ w.steps, d.edge = e) : ψ.IsIso := by
  have hvinj := hψ.onVertex_injective_of_closedWalk_surj hG' u₀ hsurj
  have heinj := hψ.edge_injective_of_onVertex_injective hvinj
  have hesurj : Function.Surjective (fun e' : E' ↦ (ψ.onEdgeDir e').edge) := fun e ↦ by
    obtain ⟨w, hw_red, d, hd_mem, rfl⟩ := hcore e
    obtain ⟨p, hp⟩ := hsurj w hw_red
    have hd_red : d ∈ (ψ.toGraphMap.mapWalk p).reduce.steps := by rwa [congrArg Walk.steps hp]
    have hd_map := Walk.mem_steps_reduce hd_red
    rw [ψ.steps_mapWalk_toGraphMap, List.mem_map] at hd_map
    obtain ⟨d', _, rfl⟩ := hd_map; exact ⟨d'.edge, (ψ.edge_mapDir d').symm⟩
  refine ⟨⟨hvinj, fun v ↦ ?_⟩, ⟨heinj, hesurj⟩⟩
  obtain ⟨q⟩ := hG (ψ.onVertex u₀) v
  suffices hreach : ∀ {a b : V} (r : G.Walk a b),
      a ∈ Set.range ψ.onVertex → b ∈ Set.range ψ.onVertex from hreach q ⟨u₀, rfl⟩
  intro a b r ha; induction r using Walk.recOnConsDir with
  | hnil _ => exact ha
  | hcons d _ ht _ ih =>
    obtain ⟨e', he'⟩ := hesurj d.edge
    obtain ⟨d', _, hd'⟩ := ψ.exists_mapDir_eq_of_edge_eq he'.symm
    exact ih ⟨G'.dirTgt d', by rw [← ht, ← hd', ψ.dirTgt_mapDir]⟩

private lemma immersion_bridge_of_closedWalk_surj {V' E' V E : Type*}
    {G' : MetricGraph V' E' Empty} {G : MetricGraph V E Empty}
    (hG : G.IsPreconnected) {ψ : GraphMorphism G' G} (u₀ : V')
    (hsurj : ∀ w : G.Walk (ψ.onVertex u₀) (ψ.onVertex u₀), w.IsReduced →
      ∃ p : G'.Walk u₀ u₀, (ψ.toGraphMap.mapWalk p).reduce = w)
    {d : Dir E} (hd : d.edge ∉ Set.range (fun e' : E' ↦ (ψ.onEdgeDir e').edge))
    (β : G.Walk (G.dirTgt d) (G.dirSrc d)) : ¬ ∀ d' ∈ β.steps, d'.edge ≠ d.edge := fun hβ ↦ by
  obtain ⟨α⟩ := hG (ψ.onVertex u₀) (G.dirSrc d)
  let w₀ : G.Walk (ψ.onVertex u₀) (ψ.onVertex u₀) :=
    α.append ((Walk.consDir d rfl rfl β).append α.reverse)
  have hw₀ : w₀.toChain d.edge = 1 := by
    dsimp [w₀]; rw [Walk.toChain_append, Walk.toChain_append, Walk.toChain_consDir,
      Walk.toChain_reverse]
    simp only [Pi.add_apply, Walk.toChain_eq_zero_of_forall_edge_ne hβ, singleChain_self, zero_add]
    linear_combination (CharTwo.add_self_eq_zero (α.toChain d.edge))
  obtain ⟨p, hp⟩ := hsurj w₀.reduce w₀.reduce_isReduced
  have hp₀ : (ψ.toGraphMap.mapWalk p).toChain d.edge = 0 :=
    Walk.toChain_eq_zero_of_forall_edge_ne fun d' hd' heq ↦ hd <| by
      rw [ψ.steps_mapWalk_toGraphMap, List.mem_map] at hd'
      obtain ⟨d₀, _, rfl⟩ := hd'; exact ⟨d₀.edge, (ψ.edge_mapDir d₀).symm.trans heq⟩
  have h1 : (ψ.toGraphMap.mapWalk p).reduce.toChain d.edge = w₀.reduce.toChain d.edge :=
    congrArg (fun q ↦ q.toChain d.edge) hp
  rw [Walk.toChain_reduce, Walk.toChain_reduce, hp₀, hw₀] at h1; exact zero_ne_one h1

private lemma split_first_edge {V E : Type*} {G : MetricGraph V E Empty} {a b : V}
    (p : G.Walk a b) {e : E} (he : e ∈ p.steps.map Dir.edge) :
    ∃ (x y : V) (d' : Dir E) (mid : G.Walk a x) (tail : G.Walk y b),
      G.dirSrc d' = x ∧ G.dirTgt d' = y ∧ d'.edge = e ∧
      (∀ d₀ ∈ mid.steps, d₀.edge ≠ e) ∧ p.steps = mid.steps ++ d' :: tail.steps := by
  classical induction p using Walk.recOnConsDir with
  | hnil _ => simp at he
  | @hcons u₀ v₀ w₀ d₁ hs₁ ht₁ q ih =>
    by_cases h₁ : d₁.edge = e
    · exact ⟨u₀, v₀, d₁, .nil u₀, q, hs₁, ht₁, h₁, by simp, by simp⟩
    · rw [Walk.steps_consDir, List.map_cons, List.mem_cons] at he
      obtain ⟨x, y, d', mid, tail, hs', ht', hd', hmid, hsteps⟩ := ih (he.resolve_left (Ne.symm h₁))
      refine ⟨x, y, d', .consDir d₁ hs₁ ht₁ mid, tail, hs', ht', hd', fun d₀ hd₀ ↦ ?_, ?_⟩
      · rw [Walk.steps_consDir, List.mem_cons] at hd₀
        rcases hd₀ with rfl | hd₀; exacts [h₁, hmid d₀ hd₀]
      · simp [Walk.steps_consDir, hsteps]

private lemma nodup_edges_of_isReduced_avoid {V E : Type*} {G : MetricGraph V E Empty}
    {S : Set E} (hbridge : ∀ (d : Dir E), d.edge ∉ S →
      ∀ β : G.Walk (G.dirTgt d) (G.dirSrc d), ¬ ∀ d' ∈ β.steps, d'.edge ≠ d.edge)
    {a b : V} {γ : G.Walk a b} (hred : γ.IsReduced) (hmem : ∀ d ∈ γ.steps, d.edge ∉ S) :
    (γ.steps.map Dir.edge).Nodup := by
  induction γ using Walk.recOnConsDir with
  | hnil _ => exact List.nodup_nil
  | @hcons u₀ v₀ w₀ d hs ht rest ih =>
    rw [Walk.steps_consDir] at hmem ⊢
    have hrest_red : rest.IsReduced := by
      rw [Walk.isReduced_iff, Walk.steps_consDir] at hred; exact hred.tail
    have hnd := ih hrest_red fun d' hd' ↦ hmem d' (List.mem_cons_of_mem d hd')
    rw [List.map_cons, List.nodup_cons]; refine ⟨fun hin ↦ ?_, hnd⟩
    obtain ⟨x, y, d', mid, _, hs', _, hd', hmid, hsteps⟩ := split_first_edge rest hin
    rcases Dir.eq_or_eq_rev_of_edge_eq hd' with hd_eq | hd_eq
    · subst d'; exact hbridge d (hmem d List.mem_cons_self) (mid.cast ht.symm hs'.symm)
        (by simpa [Walk.steps_cast] using hmid)
    · subst d'; cases mid using Walk.recOnConsDir with
      | hnil _ =>
        rw [Walk.isReduced_iff, Walk.steps_consDir, hsteps, Walk.steps_nil, List.nil_append] at hred
        exact (List.isChain_cons_cons.mp hred).1 rfl
      | hcons d₀ hs₀ ht₀ mid' =>
        rw [hsteps, Walk.steps_consDir, List.cons_append, List.map_cons, List.map_append] at hnd
        have hnd_mid := (List.nodup_cons.mp hnd).1
        have hx : v₀ = x := by rw [← ht, ← G.dirSrc_rev d, hs']
        exact hbridge d₀
          (hmem d₀ (List.mem_cons_of_mem d (by rw [hsteps, Walk.steps_consDir]; simp)))
          (mid'.cast ht₀.symm (hs₀.trans hx).symm) fun d₁ hd₁ hEq ↦
            hnd_mid (List.mem_append_left _ (by
              rw [Walk.steps_cast] at hd₁; rw [← hEq]; exact List.mem_map_of_mem hd₁))

private lemma reduce_steps_eq_nil_of_avoid {V' E' V E : Type*}
    {G' : MetricGraph V' E' Empty} {G : MetricGraph V E Empty}
    (hG' : G'.IsPreconnected) (hG : G.IsPreconnected) {ψ : GraphMorphism G' G}
    (hψ : ψ.IsImmersion) (u₀ : V')
    (hsurj : ∀ w : G.Walk (ψ.onVertex u₀) (ψ.onVertex u₀), w.IsReduced →
      ∃ p : G'.Walk u₀ u₀, (ψ.toGraphMap.mapWalk p).reduce = w)
    {u₁ u₂ : V'} (p : G.Walk (ψ.onVertex u₁) (ψ.onVertex u₂))
    (hp : ∀ d ∈ p.steps, d.edge ∉ Set.range (fun e' : E' ↦ (ψ.onEdgeDir e').edge)) :
    u₁ = u₂ ∧ p.reduce.steps = [] := by
  have hvinj := hψ.onVertex_injective_of_closedWalk_surj hG' u₀ hsurj
  have hbr : ∀ (d : Dir E), d.edge ∉ Set.range (fun e' : E' ↦ (ψ.onEdgeDir e').edge) →
      ∀ β : G.Walk (G.dirTgt d) (G.dirSrc d), ¬ ∀ d' ∈ β.steps, d'.edge ≠ d.edge :=
    fun _ hd ↦ immersion_bridge_of_closedWalk_surj hG u₀ hsurj hd
  have hp_av : ∀ d ∈ p.reduce.steps, d.edge ∉ Set.range (fun e' : E' ↦ (ψ.onEdgeDir e').edge) :=
    fun d hd ↦ hp d (Walk.mem_steps_reduce hd)
  have hnd := nodup_edges_of_isReduced_avoid hbr p.reduce_isReduced hp_av
  have hgen : ∀ {a b : V} (r : G.Walk a b), a = ψ.onVertex u₁ → b = ψ.onVertex u₂ →
      (r.steps.map Dir.edge).Nodup →
      (∀ d ∈ r.steps, d.edge ∉ Set.range (fun e' : E' ↦ (ψ.onEdgeDir e').edge)) →
      u₁ = u₂ ∧ r.steps = [] := by
    intro a b r ha hb hnd_r hav_r; cases r using Walk.recOnConsDir with
    | hnil _ => exact ⟨hvinj (ha.symm.trans hb), rfl⟩
    | hcons d₀ hs₀ ht₀ q' =>
      rw [Walk.steps_consDir, List.map_cons, List.nodup_cons] at hnd_r
      obtain ⟨α⟩ := hG' u₂ u₁
      let qα : G.Walk (ψ.onVertex u₂) (ψ.onVertex u₁) := ψ.toGraphMap.mapWalk α
      have hqα : qα.steps = α.steps.map ψ.mapDir := ψ.steps_mapWalk_toGraphMap α
      refine False.elim (hbr d₀ (hav_r d₀ (by simp))
        ((q'.cast ht₀.symm hb).append (qα.cast rfl (hs₀.trans ha).symm)) fun d' hd' hEq ↦ ?_)
      simp only [Walk.steps_append, Walk.steps_cast, List.mem_append] at hd'
      rcases hd' with hd' | hd'
      · exact hnd_r.1 (hEq ▸ List.mem_map_of_mem hd')
      · rw [hqα, List.mem_map] at hd'; obtain ⟨d₁, _, rfl⟩ := hd'
        exact hav_r d₀ (by simp) ⟨d₁.edge, (ψ.edge_mapDir d₁).symm.trans hEq⟩
  exact hgen p.reduce rfl rfl hnd hp_av

private lemma exists_forest_retraction {V' E' V E : Type*}
    {G' : MetricGraph V' E' Empty} {G : MetricGraph V E Empty}
    (hG' : G'.IsPreconnected) (hG : G.IsPreconnected) {ψ : GraphMorphism G' G}
    (hψ : ψ.IsImmersion) (u₀ : V')
    (hsurj : ∀ w : G.Walk (ψ.onVertex u₀) (ψ.onVertex u₀), w.IsReduced →
      ∃ p : G'.Walk u₀ u₀, (ψ.toGraphMap.mapWalk p).reduce = w) :
    ∃ (ρ : V → V') (π : ∀ v : V, G.Walk v (ψ.onVertex (ρ v))),
      (∀ v, (π v).IsReduced) ∧
      (∀ v, ∀ d ∈ (π v).steps, d.edge ∉ Set.range (fun e' : E' ↦ (ψ.onEdgeDir e').edge)) ∧
      (∀ u', ρ (ψ.onVertex u') = u' ∧ (π (ψ.onVertex u')).steps = []) := by
  classical
  have hvinj := hψ.onVertex_injective_of_closedWalk_surj hG' u₀ hsurj
  have hwalk : ∀ {a b : V} (q : G.Walk a b), b ∈ Set.range ψ.onVertex →
      ∃ (u : V') (p : G.Walk a (ψ.onVertex u)),
        ∀ d ∈ p.steps, d.edge ∉ Set.range (fun e' : E' ↦ (ψ.onEdgeDir e').edge) := by
    intro a b q hb; induction q using Walk.recOnConsDir with
    | hnil v => obtain ⟨u, hu⟩ := hb; exact ⟨u, (Walk.nil v).cast rfl hu.symm, by simp⟩
    | @hcons v₁ v₂ _ d₀ hs ht _ ih =>
      by_cases hv₁ : v₁ ∈ Set.range ψ.onVertex
      · obtain ⟨u, hu⟩ := hv₁; exact ⟨u, (Walk.nil v₁).cast rfl hu.symm, by simp⟩
      · obtain ⟨u, p', hp'⟩ := ih hb
        refine ⟨u, .consDir d₀ hs ht p', fun d' hd' ↦ ?_⟩
        rw [Walk.steps_consDir, List.mem_cons] at hd'
        rcases hd' with hd_eq | hd'
        · subst d'; rintro ⟨e', he'⟩
          obtain ⟨d₁, _, hd₁⟩ := ψ.exists_mapDir_eq_of_edge_eq he'.symm
          exact hv₁ ⟨G'.dirSrc d₁, by rw [← hs, ← hd₁, ψ.dirSrc_mapDir]⟩
        · exact hp' d' hd'
  have hex : ∀ v : V, ∃ (u : V') (π : G.Walk v (ψ.onVertex u)), π.IsReduced ∧
      (∀ d ∈ π.steps, d.edge ∉ Set.range (fun e' : E' ↦ (ψ.onEdgeDir e').edge)) ∧
      (∀ u', v = ψ.onVertex u' → u = u' ∧ π.steps = []) := fun v ↦ by
    by_cases hv : v ∈ Set.range ψ.onVertex
    · exact ⟨hv.choose, (Walk.nil v).cast rfl hv.choose_spec.symm,
        by rw [Walk.isReduced_iff, Walk.steps_cast]; exact .nil, by simp [Walk.steps_cast],
        fun u' hu' ↦ ⟨hvinj (hv.choose_spec.trans hu'), Walk.steps_cast _ _ _⟩⟩
    · obtain ⟨u, q, hq⟩ := hwalk (Classical.choice (hG v (ψ.onVertex u₀))) ⟨u₀, rfl⟩
      exact ⟨u, q.reduce, q.reduce_isReduced, fun d hd ↦ hq d (Walk.mem_steps_reduce hd),
        fun u' hu' ↦ absurd ⟨u', hu'.symm⟩ hv⟩
  exact ⟨fun v ↦ (hex v).choose, fun v ↦ (hex v).choose_spec.choose,
    fun v ↦ (hex v).choose_spec.choose_spec.1, fun v ↦ (hex v).choose_spec.choose_spec.2.1,
    fun u' ↦ (hex (ψ.onVertex u')).choose_spec.choose_spec.2.2 u' rfl⟩

private lemma walk_eq_of_steps_nil {V E : Type*} {G : MetricGraph V E Empty} {a b : V}
    {q : G.Walk a b} (h : q.steps = []) : a = b := by
  cases q with | nil _ => rfl | consFwd _ _ _ _ | consBwd _ _ _ _ => simp at h

/-- A Stallings immersion `ψ : G' → G` between finite connected rayless metric graphs whose reduced
loop action at `u₀` surjects onto reduced loops at `ψ.onVertex u₀` preserves `bettiNumber`. -/
theorem GraphMorphism.IsImmersion.bettiNumber_eq_of_closedWalk_surj {V' E' V E : Type*}
    [Fintype V'] [Fintype E'] [Fintype V] [Fintype E]
    {G' : MetricGraph V' E' Empty} {G : MetricGraph V E Empty}
    [Fact G'.IsConnected] [Fact G.IsConnected] {ψ : GraphMorphism G' G} (hψ : ψ.IsImmersion)
    (u₀ : V') (hsurj : ∀ w : G.Walk (ψ.onVertex u₀) (ψ.onVertex u₀), w.IsReduced →
      ∃ p : G'.Walk u₀ u₀, (ψ.toGraphMap.mapWalk p).reduce = w) :
    G'.bettiNumber = G.bettiNumber := by
  classical
  have hG' : G'.IsPreconnected := (Fact.out : G'.IsConnected).isPreconnected
  have hG : G.IsPreconnected := (Fact.out : G.IsConnected).isPreconnected
  have hvinj := hψ.onVertex_injective_of_closedWalk_surj hG' u₀ hsurj
  have heinj := hψ.edge_injective_of_onVertex_injective hvinj
  let S : Set E := Set.range (fun e' : E' ↦ (ψ.onEdgeDir e').edge)
  obtain ⟨ρ, π, hπ_red, hπ_av, hπ_on⟩ := exists_forest_retraction hG' hG hψ u₀ hsurj
  have hπ_ne : ∀ v ∉ Set.range ψ.onVertex, (π v).steps ≠ [] :=
    fun v hv hnil ↦ hv ⟨ρ v, (walk_eq_of_steps_nil hnil).symm⟩
  let firstEdge : {v : V // v ∉ Set.range ψ.onVertex} → {e : E // e ∉ S} := fun ⟨v, hv⟩ ↦
    ⟨((π v).steps.head (hπ_ne v hv)).edge, hπ_av v _ (List.head_mem (hπ_ne v hv))⟩
  have hbij : Function.Bijective firstEdge := by
    refine ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hfe ↦ Subtype.ext ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hbr : ∀ (d : Dir E), d.edge ∉ S →
          ∀ β : G.Walk (G.dirTgt d) (G.dirSrc d), ¬ ∀ d' ∈ β.steps, d'.edge ≠ d.edge :=
        fun _ hd ↦ immersion_bridge_of_closedWalk_surj hG u₀ hsurj hd
      have hnd₁ := nodup_edges_of_isReduced_avoid hbr (hπ_red v₁) (hπ_av v₁)
      have hnd₂ := nodup_edges_of_isReduced_avoid hbr (hπ_red v₂) (hπ_av v₂)
      have hhead : ∀ {a b : V} (q : G.Walk a b) (_ : q.steps ≠ []),
          ∃ (w : V) (d : Dir E) (hs : G.dirSrc d = a) (ht : G.dirTgt d = w) (r : G.Walk w b),
            q = .consDir d hs ht r := by
        intro a b q hne; cases q using Walk.recOnConsDir with
        | hnil _ => exact absurd rfl hne | hcons d hs ht r => exact ⟨_, d, hs, ht, r, rfl⟩
      obtain ⟨w₁, d₁, hs₁, ht₁, q₁, hq₁⟩ := hhead (π v₁) (hπ_ne v₁ hv₁)
      obtain ⟨w₂, d₂, hs₂, ht₂, q₂, hq₂⟩ := hhead (π v₂) (hπ_ne v₂ hv₂)
      have hedge : d₁.edge = d₂.edge := by
        simpa [firstEdge, hq₁, hq₂] using congrArg Subtype.val hfe
      rcases Dir.eq_or_eq_rev_of_edge_eq hedge.symm with rfl | rfl
      · exact hs₁.symm.trans hs₂
      · rw [hq₁, Walk.steps_consDir, List.map_cons, List.nodup_cons] at hnd₁
        rw [hq₂, Walk.steps_consDir, List.map_cons, List.nodup_cons] at hnd₂
        obtain ⟨α⟩ := hG' (ρ v₁) (ρ v₂)
        let qα : G.Walk (ψ.onVertex (ρ v₁)) (ψ.onVertex (ρ v₂)) := ψ.toGraphMap.mapWalk α
        have hqα : qα.steps = α.steps.map ψ.mapDir := ψ.steps_mapWalk_toGraphMap α
        refine False.elim (hbr d₁ (hπ_av v₁ d₁ (by simp [hq₁]))
          ((q₁.append (qα.append q₂.reverse)).cast ht₁.symm (ht₂.symm.trans (G.dirTgt_rev d₁)))
          fun d' hd' hEq ↦ ?_)
        rw [Walk.steps_cast, Walk.steps_append, Walk.steps_append, List.mem_append,
          List.mem_append] at hd'
        rcases hd' with hd' | hd' | hd'
        · exact hnd₁.1 (hEq ▸ List.mem_map_of_mem hd')
        · rw [hqα, List.mem_map] at hd'
          obtain ⟨d₀, _, rfl⟩ := hd'
          exact hπ_av v₁ d₁ (by simp [hq₁]) ⟨d₀.edge, (ψ.edge_mapDir d₀).symm.trans hEq⟩
        · rw [Walk.steps_reverse, List.mem_map] at hd'
          obtain ⟨d₀, hd₀, rfl⟩ := hd'; rw [List.mem_reverse] at hd₀
          rw [Dir.edge_rev, show d₁.edge = d₁.rev.edge from (Dir.edge_rev d₁).symm] at hEq
          exact hnd₂.1 (hEq ▸ List.mem_map_of_mem hd₀)
    · let w := (π (G.src e)).reverse.append ((Walk.consFwd e rfl rfl (.nil _)).append (π (G.tgt e)))
      have hw_av : ∀ d ∈ w.steps, d.edge ∉ S := fun d hd ↦ by
        simp only [w, Walk.steps_append, Walk.steps_reverse, Walk.steps_consFwd, Walk.steps_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with hd | rfl | hd
        · rw [List.mem_map] at hd; obtain ⟨d₀, hd₀, rfl⟩ := hd
          rw [List.mem_reverse] at hd₀; rw [Dir.edge_rev]; exact hπ_av (G.src e) d₀ hd₀
        · exact he
        · exact hπ_av (G.tgt e) d hd
      obtain ⟨_, hw_nil⟩ := reduce_steps_eq_nil_of_avoid hG' hG hψ u₀ hsurj w hw_av
      have hcons_steps : Dir.consReducedSteps (.fwd e) (π (G.tgt e)).steps =
          (π (G.src e)).steps := by
        have hred_w : Dir.reduceSteps
            ((π (G.src e)).steps.reverse.map Dir.rev ++ (.fwd e :: (π (G.tgt e)).steps)) = [] := by
          rw [Walk.steps_reduce] at hw_nil
          simpa [w, Walk.steps_append, Walk.steps_reverse] using hw_nil
        calc Dir.consReducedSteps (.fwd e) (π (G.tgt e)).steps
            = Dir.reduceSteps (.fwd e :: (π (G.tgt e)).steps) := by
                rw [Dir.reduceSteps_cons, Dir.reduceSteps_eq_of_isChain (hπ_red (G.tgt e))]
          _ = Dir.reduceSteps (Dir.reduceSteps
                ((π (G.src e)).steps ++ (π (G.src e)).steps.reverse.map Dir.rev) ++
                (.fwd e :: (π (G.tgt e)).steps)) := by
                rw [Dir.reduceSteps_append_reverse_map_rev, List.nil_append]
          _ = Dir.reduceSteps ((π (G.src e)).steps ++
                Dir.reduceSteps ((π (G.src e)).steps.reverse.map Dir.rev ++
                  (.fwd e :: (π (G.tgt e)).steps))) := by
                rw [Dir.reduceSteps_reduceSteps_append, List.append_assoc,
                  Dir.reduceSteps_append_reduceSteps]
          _ = (π (G.src e)).steps := by
                rw [hred_w, List.append_nil, Dir.reduceSteps_eq_of_isChain (hπ_red (G.src e))]
      cases hst : (π (G.tgt e)).steps with
      | nil =>
        rw [hst] at hcons_steps
        have hnot : G.src e ∉ Set.range ψ.onVertex := by
          rintro ⟨u', hu'⟩; rw [← hu', (hπ_on u').2] at hcons_steps; cases hcons_steps
        exact ⟨⟨G.src e, hnot⟩,
          Subtype.ext (by simp [firstEdge, ← hcons_steps, Dir.consReducedSteps_nil])⟩
      | cons d₀ tl =>
        rw [hst, Dir.consReducedSteps_cons] at hcons_steps
        split_ifs at hcons_steps with hc
        · have ht_not : G.tgt e ∉ Set.range ψ.onVertex := by
            rintro ⟨u', hu'⟩; rw [← hu', (hπ_on u').2] at hst; cases hst
          have hd₀_edge : d₀.edge = e := by rw [← hc]; rfl
          exact ⟨⟨G.tgt e, ht_not⟩, Subtype.ext (by simp [firstEdge, hst, hd₀_edge])⟩
        · have hnot : G.src e ∉ Set.range ψ.onVertex := by
            rintro ⟨u', hu'⟩; rw [← hu', (hπ_on u').2] at hcons_steps; cases hcons_steps
          exact ⟨⟨G.src e, hnot⟩, Subtype.ext (by simp [firstEdge, ← hcons_steps])⟩
  have hcard_out := Fintype.card_of_bijective hbij
  have hcard_v : Fintype.card {v : V // v ∉ Set.range ψ.onVertex} + Fintype.card V' =
      Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (fun v : V ↦ v ∈ Set.range ψ.onVertex)
    have h2 := Fintype.card_subtype_le (fun v : V ↦ v ∈ Set.range ψ.onVertex)
    have h3 : Fintype.card {v : V // v ∈ Set.range ψ.onVertex} = Fintype.card V' :=
      (Fintype.card_of_bijective (Equiv.ofInjective ψ.onVertex hvinj).bijective).symm
    omega
  have hcard_e : Fintype.card {e : E // e ∉ S} + Fintype.card E' = Fintype.card E := by
    have h1 := Fintype.card_subtype_compl (fun e : E ↦ e ∈ S)
    have h2 := Fintype.card_subtype_le (fun e : E ↦ e ∈ S)
    have h3 : Fintype.card {e : E // e ∈ S} = Fintype.card E' :=
      (Fintype.card_of_bijective
        (Equiv.ofInjective (fun e' : E' ↦ (ψ.onEdgeDir e').edge) heinj).bijective).symm
    omega
  have hb' := G'.bettiNumber_add_card_vertex_eq Fact.out
  have hb := G.bettiNumber_add_card_vertex_eq Fact.out; omega

/-- A Stallings immersion `ψ : G' → G` between preconnected rayless metric graphs with finitely many
bounded edges whose reduced loop action at `u₀` surjects onto reduced loops at `ψ.onVertex u₀`
induces a topological homotopy equivalence `G'.Point ≃ₕ G.Point`. -/
theorem GraphMorphism.IsImmersion.exists_homotopyEquiv_of_closedWalk_surj {V' E' V E : Type*}
    {G' : MetricGraph V' E' Empty} {G : MetricGraph V E Empty}
    [Fact G'.IsPreconnected] [Fact G.IsPreconnected] [Finite E'] [Finite E]
    {ψ : GraphMorphism G' G} (hψ : ψ.IsImmersion) (u₀ : V')
    (hsurj : ∀ w : G.Walk (ψ.onVertex u₀) (ψ.onVertex u₀), w.IsReduced →
      ∃ p : G'.Walk u₀ u₀, (ψ.toGraphMap.mapWalk p).reduce = w) :
    ∃ equiv : G'.Point ≃ₕ G.Point, equiv.toFun = ψ.toGraphMap.toContinuousMap := by
  classical
  have hG' : G'.IsPreconnected := Fact.out; have hG : G.IsPreconnected := Fact.out
  have hvinj := hψ.onVertex_injective_of_closedWalk_surj hG' u₀ hsurj
  have heinj := hψ.edge_injective_of_onVertex_injective hvinj
  let S : Set E := Set.range (fun e' : E' ↦ (ψ.onEdgeDir e').edge)
  obtain ⟨ρ, π, _, hπ_av, hπ_on⟩ := exists_forest_retraction hG' hG hψ u₀ hsurj
  have hnotS : ∀ {e : E}, e ∉ S → ρ (G.src e) = ρ (G.tgt e) ∧
      (((π (G.src e)).reverse.append (Walk.consFwd e rfl rfl (.nil _))).append
        (π (G.tgt e))).reduce.steps = [] := fun {e} he ↦ by
    refine reduce_steps_eq_nil_of_avoid hG' hG hψ u₀ hsurj _ fun d hd ↦ ?_
    simp only [Walk.steps_append, Walk.steps_reverse, Walk.steps_consFwd, Walk.steps_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (hd | rfl) | hd
    · rw [List.mem_map] at hd; obtain ⟨d₀, hd₀, rfl⟩ := hd
      rw [List.mem_reverse] at hd₀; rw [Dir.edge_rev]; exact hπ_av (G.src e) d₀ hd₀
    · exact he
    · exact hπ_av (G.tgt e) d hd
  let liftDir : ∀ (e : E) (he : e ∈ S),
      {d' : Dir E' // d'.edge = he.choose ∧ ψ.mapDir d' = .fwd e} := fun e he ↦
    let h := ψ.exists_mapDir_eq_of_edge_eq (d := .fwd e) he.choose_spec.symm
    ⟨h.choose, h.choose_spec⟩
  let r : GraphMap G G' :=
    { onVertex := ρ
      onEdge := fun e ↦ if he : e ∈ S then
        Walk.consDir (liftDir e he).1
          (by rw [← (hπ_on (G'.dirSrc _)).1, ← ψ.dirSrc_mapDir, (liftDir e he).2.2]; rfl)
          (by rw [← (hπ_on (G'.dirTgt _)).1, ← ψ.dirTgt_mapDir, (liftDir e he).2.2]; rfl) (.nil _)
      else (Walk.nil (ρ (G.src e))).cast rfl (hnotS he).1 }
  have hr_mem : ∀ (e : E) (he : e ∈ S), (r.onEdge e).steps = [(liftDir e he).1] := fun e he ↦ by
    dsimp only [r]; rw [dite_eq_left_of_eq_true (eq_true he), Walk.steps_consDir, Walk.steps_nil]
  have hr_notMem : ∀ (e : E) (he : e ∉ S), (r.onEdge e).steps = [] := fun e he ↦ by
    dsimp only [r]; rw [dite_eq_right_of_eq_false (eq_false he), Walk.steps_cast, Walk.steps_nil]
  have hleft_conj : ContinuousMap.Homotopic (r.comp ψ.toGraphMap).toContinuousMap
      (GraphMap.id G').toContinuousMap := by
    let γ₁ : ∀ u' : V', G'.Walk ((r.comp ψ.toGraphMap).onVertex u')
        ((GraphMap.id G').onVertex u') := fun u' ↦ (Walk.nil u').cast (hπ_on u').1.symm rfl
    refine GraphMap.homotopic_of_walk_conj (r.comp ψ.toGraphMap) (GraphMap.id G') γ₁
      fun e' ↦ Walk.eq_of_steps_eq ?_
    rw [Walk.steps_reduce, Walk.steps_reduce, Walk.steps_append, Walk.steps_append]
    have hγ₁ : ∀ u', (γ₁ u').steps = [] := fun u' ↦ Walk.steps_cast _ _ _
    have hid_e : ((GraphMap.id G').onEdge e').steps = [.fwd e'] := by
      change (Walk.consFwd e' rfl rfl (Walk.nil _)).steps = [.fwd e']; simp
    have hcomp_steps : ((r.comp ψ.toGraphMap).onEdge e').steps = [.fwd e'] := by
      have hmap_single : ∀ {a b : V} (d₀ : Dir E) (hs₀ : G.dirSrc d₀ = a) (ht₀ : G.dirTgt d₀ = b)
          (he₀ : d₀.edge ∈ S), (r.mapWalk (Walk.consDir d₀ hs₀ ht₀ (.nil b))).steps =
            [if d₀.isFwd then (liftDir d₀.edge he₀).1 else ((liftDir d₀.edge he₀).1).rev] := by
        rintro a b ⟨e₀, _ | _⟩ hs₀ ht₀ he₀
        · change G.dirSrc (.bwd e₀) = a at hs₀; change G.dirTgt (.bwd e₀) = b at ht₀
          rw [G.dirSrc_bwd] at hs₀; rw [G.dirTgt_bwd] at ht₀
          change (r.mapWalk (Walk.consDir (.bwd e₀) hs₀ ht₀ (.nil b))).steps = _
          rw [Walk.consDir_bwd, r.mapWalk_consBwd, r.mapWalk_nil, Walk.append_nil,
            Walk.steps_cast, Walk.steps_reverse, hr_mem e₀ he₀]; rfl
        · change G.dirSrc (.fwd e₀) = a at hs₀; change G.dirTgt (.fwd e₀) = b at ht₀
          rw [G.dirSrc_fwd] at hs₀; rw [G.dirTgt_fwd] at ht₀
          change (r.mapWalk (Walk.consDir (.fwd e₀) hs₀ ht₀ (.nil b))).steps = _
          rw [Walk.consDir_fwd, r.mapWalk_consFwd, r.mapWalk_nil, Walk.append_nil,
            Walk.steps_cast, hr_mem e₀ he₀]; rfl
      have heS : (ψ.onEdgeDir e').edge ∈ S := ⟨e', rfl⟩
      rw [show ((r.comp ψ.toGraphMap).onEdge e').steps =
        (r.mapWalk (Walk.consDir (ψ.onEdgeDir e') (ψ.dirSrc_onEdgeDir e') (ψ.dirTgt_onEdgeDir e')
          (.nil _))).steps from rfl, hmap_single _ _ _ heS]
      refine congrArg (· :: []) ?_
      have hd'_e : (liftDir _ heS).1.edge = e' := (liftDir _ heS).2.1.trans (heinj heS.choose_spec)
      have hd'_m : ψ.mapDir (liftDir _ heS).1 = .fwd (ψ.onEdgeDir e').edge := (liftDir _ heS).2.2
      have hon : ψ.onEdgeDir e' = ⟨(ψ.onEdgeDir e').edge, (ψ.onEdgeDir e').isFwd⟩ := rfl
      cases hfwd : (ψ.onEdgeDir e').isFwd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ψ.eq_of_edge_eq_of_mapDir_eq ((Dir.edge_rev _).trans hd'_e)
          ((ψ.mapDir_rev _).trans (by rw [hd'_m, ψ.mapDir_fwd, hon, hfwd]; rfl))
      · simp only [↓reduceIte]
        exact ψ.eq_of_edge_eq_of_mapDir_eq hd'_e (by rw [hd'_m, ψ.mapDir_fwd, hon, hfwd]; rfl)
    rw [hcomp_steps, hγ₁, hγ₁, hid_e, List.append_nil, List.nil_append]
  have hright_conj : ContinuousMap.Homotopic (ψ.toGraphMap.comp r).toContinuousMap
      (GraphMap.id G).toContinuousMap := by
    let γ₂ : ∀ v : V, G.Walk ((ψ.toGraphMap.comp r).onVertex v) ((GraphMap.id G).onVertex v) :=
      fun v ↦ (π v).reverse
    have hγ₂ : ∀ v, (γ₂ v).steps = (π v).steps.reverse.map Dir.rev := fun v ↦ Walk.steps_reverse _
    refine GraphMap.homotopic_of_walk_conj (ψ.toGraphMap.comp r) (GraphMap.id G) γ₂
      fun e ↦ Walk.eq_of_steps_eq ?_
    rw [Walk.steps_reduce, Walk.steps_reduce, Walk.steps_append, Walk.steps_append, hγ₂, hγ₂]
    have hid_e : ((GraphMap.id G).onEdge e).steps = [.fwd e] := by
      change (Walk.consFwd e rfl rfl (Walk.nil _)).steps = [.fwd e]; simp
    have hcomp_s : ((ψ.toGraphMap.comp r).onEdge e).steps = (r.onEdge e).steps.map ψ.mapDir :=
      ψ.steps_mapWalk_toGraphMap (r.onEdge e)
    rw [hcomp_s, hid_e]
    by_cases he : e ∈ S
    · have hd' : ψ.mapDir (liftDir e he).1 = .fwd e := (liftDir e he).2.2
      have hs_eq : G.src e = ψ.onVertex (G'.dirSrc (liftDir e he).1) := by
        rw [← ψ.dirSrc_mapDir, hd']; rfl
      have ht_eq : G.tgt e = ψ.onVertex (G'.dirTgt (liftDir e he).1) := by
        rw [← ψ.dirTgt_mapDir, hd']; rfl
      rw [hr_mem e he, List.map_cons, List.map_nil, hd', hs_eq, ht_eq, (hπ_on _).2, (hπ_on _).2]
      rfl
    · rw [hr_notMem e he, List.map_nil, List.nil_append]
      have hnil := (hnotS he).2
      rw [Walk.steps_reduce, Walk.steps_append, Walk.steps_append, Walk.steps_reverse,
        Walk.steps_consFwd, Walk.steps_nil] at hnil
      symm
      calc Dir.reduceSteps ((π (G.src e)).steps.reverse.map Dir.rev ++ [.fwd e])
          = Dir.reduceSteps (((π (G.src e)).steps.reverse.map Dir.rev ++ [.fwd e]) ++
              Dir.reduceSteps
                ((π (G.tgt e)).steps ++ (π (G.tgt e)).steps.reverse.map Dir.rev)) := by
              rw [Dir.reduceSteps_append_reverse_map_rev, List.append_nil]
        _ = Dir.reduceSteps (Dir.reduceSteps
              (((π (G.src e)).steps.reverse.map Dir.rev ++ [.fwd e]) ++ (π (G.tgt e)).steps) ++
              (π (G.tgt e)).steps.reverse.map Dir.rev) := by
              rw [Dir.reduceSteps_append_reduceSteps, ← List.append_assoc,
                ← Dir.reduceSteps_reduceSteps_append]
        _ = Dir.reduceSteps ((π (G.tgt e)).steps.reverse.map Dir.rev) := by
              rw [hnil, List.nil_append]
  exact ⟨{ toFun := ψ.toGraphMap.toContinuousMap, invFun := r.toContinuousMap
           left_inv := (GraphMorphism.toContinuousMap_id (G₁ := G')) ▸
             (GraphMap.toContinuousMap_comp_homotopic r ψ.toGraphMap).symm.trans hleft_conj
           right_inv := (GraphMorphism.toContinuousMap_id (G₁ := G)) ▸
             (GraphMap.toContinuousMap_comp_homotopic ψ.toGraphMap r).symm.trans hright_conj },
    rfl⟩

/-- **Stallings' Fold Homotopy-Equivalence Criterion**: let `G` be a finite connected rayless
metric multigraph and `f : GraphMap G G` a non-collapsing combinatorial graph map. If at some base
vertex `v₀ : V` every reduced loop at `f.onVertex v₀` is the reduction of `f.mapWalk p` for some
closed walk `p` at `v₀`, then `f.toContinuousMap` is a topological homotopy equivalence
`G.Point ≃ₕ G.Point`. -/
theorem GraphMap.exists_homotopyEquiv_of_stallings {V E : Type*} [Finite V] [Finite E]
    {G : MetricGraph V E Empty} [Fact G.IsConnected] (f : GraphMap G G) (hf : f.IsNonCollapsing)
    (v₀ : V) (hsurj : ∀ w : G.Walk (f.onVertex v₀) (f.onVertex v₀), w.IsReduced →
      ∃ p : G.Walk v₀ v₀, (f.mapWalk p).reduce = w) :
    ∃ equiv : G.Point ≃ₕ G.Point, equiv.toFun = f.toContinuousMap := by
  classical
  obtain ⟨_⟩ := nonempty_fintype V; obtain ⟨_⟩ := nonempty_fintype E
  obtain ⟨V', E', G', c, ψ, hψ, hfac⟩ :=
    GraphMorphism.exists_stallingsFactorization (f.subdivMorphism hf)
  have hfinV' : Finite V' := c.finite_vertex inferInstance
  have hfinE' : Finite E' := c.finite_edge inferInstance
  obtain ⟨_⟩ := nonempty_fintype V'; obtain ⟨_⟩ := nonempty_fintype E'
  have hconnG' : Fact G'.IsConnected := ⟨c.isConnected Fact.out⟩
  let u₀ : V' := c.morphism.onVertex (.inl v₀)
  have hu₀ : ψ.onVertex u₀ = f.onVertex v₀ := by
    change (ψ.comp c.morphism).onVertex (.inl v₀) = f.onVertex v₀; rw [hfac]; rfl
  have hsurj_ψ : ∀ w : G.Walk (ψ.onVertex u₀) (ψ.onVertex u₀), w.IsReduced →
      ∃ p' : G'.Walk u₀ u₀, (ψ.toGraphMap.mapWalk p').reduce = w := fun w hw ↦ by
    obtain ⟨p, hp⟩ := hsurj (w.cast hu₀ hu₀) (by rwa [Walk.isReduced_iff, Walk.steps_cast])
    let p' : G'.Walk u₀ u₀ := c.morphism.toGraphMap.mapWalk (f.subdivLiftWalk hf p)
    have hp'_s : p'.steps = (f.subdivLiftWalk hf p).steps.map c.morphism.mapDir :=
      c.morphism.steps_mapWalk_toGraphMap (f.subdivLiftWalk hf p)
    refine ⟨p', Walk.eq_of_steps_eq ?_⟩
    have hmap : (ψ.toGraphMap.mapWalk p').steps = (f.mapWalk p).steps := by
      rw [ψ.steps_mapWalk_toGraphMap, hp'_s, List.map_map,
        show ψ.mapDir ∘ c.morphism.mapDir = (ψ.comp c.morphism).mapDir from
          funext fun d ↦ (GraphMorphism.comp_mapDir ψ c.morphism d).symm,
        hfac, ← (f.subdivMorphism hf).steps_mapWalk_toGraphMap,
        f.subdivMorphism_mapWalk_subdivLiftWalk hf p]; rfl
    rw [Walk.steps_reduce, hmap, ← Walk.steps_reduce, congrArg Walk.steps hp, Walk.steps_cast]; rfl
  have hbetti_ψ := hψ.bettiNumber_eq_of_closedWalk_surj u₀ hsurj_ψ
  have hbetti_c := c.bettiNumber_add_typeIICount
  have hbetti_sub := f.bettiNumber_subdivGraph hf
  have hc_typeI : c.AllTypeI := c.allTypeI_iff_typeIICount_eq_zero.mpr (by omega)
  obtain ⟨e_c, he_c⟩ := hc_typeI.exists_homotopyEquiv
  obtain ⟨e_ψ, he_ψ⟩ := hψ.exists_homotopyEquiv_of_closedWalk_surj u₀ hsurj_ψ
  let e₀ : G.Point ≃ₕ G.Point := ((f.subdivHomeomorph hf).toHomotopyEquiv.trans e_c).trans e_ψ
  have hhom : ContinuousMap.Homotopic e₀.toFun f.toContinuousMap := by
    have he₀ : e₀.toFun = (f.subdivMorphism hf).toGraphMap.toContinuousMap.comp
        (f.subdivHomeomorph hf : C(G.Point, (f.subdivGraph hf).Point)) := by
      change e_ψ.toFun.comp (e_c.toFun.comp
        (f.subdivHomeomorph hf : C(G.Point, (f.subdivGraph hf).Point))) = _
      rw [he_ψ, he_c, ← ContinuousMap.comp_assoc, ← GraphMorphism.toContinuousMap_comp, hfac]
    rw [he₀]; exact f.subdivMorphism_comp_subdivHomeomorph_homotopic hf
  obtain ⟨H⟩ := hhom.symm
  have hL : ContinuousMap.Homotopic (e₀.invFun.comp f.toContinuousMap)
      (e₀.invFun.comp e₀.toFun) :=
    ⟨{ toContinuousMap := e₀.invFun.comp H.toContinuousMap
       map_zero_left := fun x ↦ congrArg e₀.invFun (H.map_zero_left x)
       map_one_left := fun x ↦ congrArg e₀.invFun (H.map_one_left x) }⟩
  have hR : ContinuousMap.Homotopic (f.toContinuousMap.comp e₀.invFun)
      (e₀.toFun.comp e₀.invFun) :=
    ⟨{ toContinuousMap := H.toContinuousMap.comp (.prodMap (.id _) e₀.invFun)
       map_zero_left := fun y ↦ H.map_zero_left (e₀.invFun y)
       map_one_left := fun y ↦ H.map_one_left (e₀.invFun y) }⟩
  exact ⟨{ toFun := f.toContinuousMap, invFun := e₀.invFun
           left_inv := hL.trans e₀.left_inv, right_inv := hR.trans e₀.right_inv }, rfl⟩

end StallingsFactorization

/-! ### 4. Concrete Nontrivial Witnesses -/

section ConcreteWitnesses

/-- Two-edge star graph `K_{1,2}` on `Fin 3` (`0 → 1` and `0 → 2` of unit length), exhibiting a
Type I elementary Stallings fold that preserves `bettiNumber = 0` and induces a homotopy
equivalence. -/
noncomputable def starTwoGraph : MetricGraph (Fin 3) Bool Empty :=
  ofEdgeLen (fun _ ↦ 0) (fun b ↦ if b then 2 else 1) (fun _ ↦ 1) (fun _ ↦ one_pos) Empty.elim
theorem exists_typeIFold_starTwoGraph :
    ∃ d₁ d₂ : Dir Bool, starTwoGraph.dirSrc d₁ = starTwoGraph.dirSrc d₂ ∧
      d₁.edge ≠ d₂.edge ∧ starTwoGraph.dirTgt d₁ ≠ starTwoGraph.dirTgt d₂ ∧
      starTwoGraph.IsConnected ∧ starTwoGraph.bettiNumber = 0 := by
  refine ⟨.fwd false, .fwd true, rfl, by decide, by decide, ⟨⟨0⟩, fun u v ↦ ?_⟩, by decide⟩
  have h0 : ∀ w : Fin 3, Nonempty (starTwoGraph.Walk 0 w) := fun w ↦ by
    fin_cases w
    exacts [⟨.nil 0⟩, ⟨.consFwd false rfl rfl (.nil 1)⟩, ⟨.consFwd true rfl rfl (.nil 2)⟩]
  exact ⟨(Classical.choice (h0 u)).reverse.append (Classical.choice (h0 v))⟩
/-- Two-edge parallel bigon graph on `Bool` (`false → true` twice of unit length), exhibiting a
Type II elementary Stallings fold that drops `bettiNumber` from `1` to `0`. -/
noncomputable def bigonGraph : MetricGraph Bool Bool Empty :=
  ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ one_pos) Empty.elim
theorem exists_typeIIFold_bigonGraph :
    ∃ d₁ d₂ : Dir Bool, bigonGraph.dirSrc d₁ = bigonGraph.dirSrc d₂ ∧
      d₁.edge ≠ d₂.edge ∧ bigonGraph.dirTgt d₁ = bigonGraph.dirTgt d₂ ∧
      bigonGraph.IsConnected ∧ bigonGraph.bettiNumber = 1 := by
  refine ⟨.fwd false, .fwd true, rfl, by decide, rfl, ⟨⟨false⟩, fun u v ↦ ?_⟩, by decide⟩
  cases u <;> cases v
  exacts [⟨.nil false⟩, ⟨.consFwd false rfl rfl (.nil true)⟩,
    ⟨.consBwd false rfl rfl (.nil false)⟩, ⟨.nil true⟩]
end ConcreteWitnesses
end MetricGraph
