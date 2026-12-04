/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.LocalGraphTopology.LocalWeakConvergence
public import PaperLib.Combinatorics.LocalGraphTopology.Unimodular

/-!
# Doubly-Rooted Borel Structure, Mass-Transport Unimodularity, and Weak Limits

Develops the Borel measurable structure on `SimpleGraph.DoublyLocallyFiniteRootedClass`,
component-wise doubly-rooted vertex sums, mass-transport unimodularity on
`SimpleGraph.LocallyFiniteRootedClass`, weak-limit preservation of unimodularity, Salez's
full-measure component propagation lemma, and unimodularity of finite-graph empirical root
measures:
- **Doubly-rooted Borel structure and projections**: scoped `MeasurableSpace` and `BorelSpace`
  instances on `DoublyLocallyFiniteRootedClass`, together with continuity and Borel measurability
  of `fstRoot`, `sndRoot`, `rootSwap`, and `rootDist`.
- **Embeddings and doubly-rooted vertex sums**: embeddings
  `DoublyLocallyFiniteRootedClass.mkOfRooted` and `DoublyLocallyFiniteRootedClass.ofComponent`,
  the component vertex sum `LocallyFiniteRootedClass.vertexDoublySum`, and Borel measurability
  `measurable_vertexDoublySum`.
- **Unimodularity, weak limits, Salez's lemma, and finite empirical measures**: `IsUnimodular`,
  weak-limit stability `isUnimodular_of_tendsto` ([Bor16, Lemma 2.1]), almost-sure component
  propagation `ae_forall_sndRoot_mem_of_isUnimodular` and `ae_forall_component_mem_of_isUnimodular`
  ([Salez, Lemma 3]), and `isUnimodular_empiricalRootMeasure`.

## Main declarations

- `SimpleGraph.instMeasurableSpaceDoublyLocallyFiniteRootedClass`,
  `SimpleGraph.instBorelSpaceDoublyLocallyFiniteRootedClass`,
  `SimpleGraph.continuous_fstRoot`, `SimpleGraph.continuous_rootSwap`,
  `SimpleGraph.continuous_sndRoot`, `SimpleGraph.measurable_fstRoot`,
  `SimpleGraph.measurable_rootSwap`, `SimpleGraph.measurable_sndRoot`,
  `SimpleGraph.isLocallyConstant_rootDist`, `SimpleGraph.continuous_rootDist`,
  `SimpleGraph.measurable_rootDist`.
- `SimpleGraph.DoublyLocallyFiniteRootedClass.mkOfRooted`,
  `SimpleGraph.DoublyLocallyFiniteRootedClass.ofComponent`,
  `SimpleGraph.LocallyFiniteRootedClass.vertexDoublySum`,
  `SimpleGraph.LocallyFiniteRootedClass.vertexDoublySum_componentRootedClass`,
  `SimpleGraph.measurable_vertexDoublySum`.
- `SimpleGraph.IsUnimodular`, `SimpleGraph.isUnimodular_def`, `SimpleGraph.isUnimodular_iff`,
  `SimpleGraph.isUnimodular_of_tendsto`, `SimpleGraph.ae_forall_sndRoot_mem_of_isUnimodular`,
  `SimpleGraph.ae_forall_component_mem_of_isUnimodular`,
  `SimpleGraph.isUnimodular_empiricalRootMeasure`.
-/

public section
noncomputable section

namespace SimpleGraph

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

/-! ### Doubly-Rooted Borel Structure, Vertex Sums, and Unimodularity -/

section DoublyBorelAndUnimodular

/-- Scoped Borel measurable space on `DoublyLocallyFiniteRootedClass`. -/
noncomputable scoped instance instMeasurableSpaceDoublyLocallyFiniteRootedClass :
    MeasurableSpace DoublyLocallyFiniteRootedClass :=
  borel DoublyLocallyFiniteRootedClass

/-- `DoublyLocallyFiniteRootedClass` is a Borel measurable space in `SimpleGraph`. -/
scoped instance instBorelSpaceDoublyLocallyFiniteRootedClass :
    BorelSpace DoublyLocallyFiniteRootedClass := ⟨rfl⟩

private lemma mem_ball_iff_dist' {V : Type*} {G : SimpleGraph V}
    (hc : G.Connected) (o x : V) (R : ℕ) : x ∈ G.closedBallSet o R ↔ G.dist o x ≤ R := by
  rw [mem_closedBallSet, ← (hc o x).coe_dist_eq_edist]; exact Nat.cast_le

private lemma agreesUpTo_rootDist_eq' {z₁ z₂ : DoublyRootedClass} {R : ℕ}
    (h : z₁.AgreesUpTo z₂ R) : z₁.rootDist = z₂.rootDist ∧ z₁.rootDist ≤ R := by
  obtain ⟨w₁, rfl⟩ := DoublyRootedClass.exists_rep z₁
  obtain ⟨w₂, rfl⟩ := DoublyRootedClass.exists_rep z₂
  obtain ⟨hx₁, _, ⟨e⟩⟩ := h; have hd := e.dist_eq
  simp only [SimpleGraph.dist, edist_closedBallGraph_root] at hd
  exact ⟨hd.symm, (mem_ball_iff_dist' w₁.connected w₁.root₁ w₁.root₂ R).mp hx₁⟩

private lemma agreesUpTo_symm' {z₁ z₂ : DoublyRootedClass} {R : ℕ}
    (h : z₁.AgreesUpTo z₂ R) : z₂.AgreesUpTo z₁ R := by
  obtain ⟨w₁, rfl⟩ := DoublyRootedClass.exists_rep z₁
  obtain ⟨w₂, rfl⟩ := DoublyRootedClass.exists_rep z₂
  obtain ⟨h₁, h₂, ⟨e⟩⟩ := h; exact ⟨h₂, h₁, ⟨e.symm⟩⟩

private lemma agreesUpTo_trans' {z₁ z₂ z₃ : DoublyRootedClass} {R : ℕ}
    (h₁₂ : z₁.AgreesUpTo z₂ R) (h₂₃ : z₂.AgreesUpTo z₃ R) : z₁.AgreesUpTo z₃ R := by
  obtain ⟨w₁, rfl⟩ := DoublyRootedClass.exists_rep z₁
  obtain ⟨w₂, rfl⟩ := DoublyRootedClass.exists_rep z₂
  obtain ⟨w₃, rfl⟩ := DoublyRootedClass.exists_rep z₃
  obtain ⟨h₁, _, ⟨e₁₂⟩⟩ := h₁₂; obtain ⟨_, h₃, ⟨e₂₃⟩⟩ := h₂₃
  exact ⟨h₁, h₃, ⟨e₁₂.trans e₂₃⟩⟩

private lemma agreesUpTo_of_le' {z₁ z₂ : DoublyRootedClass} {k m : ℕ}
    (h : z₁.AgreesUpTo z₂ m) (hk : z₁.rootDist ≤ k) (hkm : k ≤ m) : z₁.AgreesUpTo z₂ k := by
  obtain ⟨w₁, rfl⟩ := DoublyRootedClass.exists_rep z₁
  obtain ⟨w₂, rfl⟩ := DoublyRootedClass.exists_rep z₂
  obtain ⟨hd_eq, _⟩ := agreesUpTo_rootDist_eq' h; obtain ⟨hx₁m, _, ⟨e⟩⟩ := h
  have hx₁k := (mem_ball_iff_dist' w₁.connected w₁.root₁ w₁.root₂ k).mpr hk
  have hx₂k := (mem_ball_iff_dist' w₂.connected w₂.root₁ w₂.root₂ k).mpr
    (by change (DoublyRootedClass.mk w₂).rootDist ≤ k; rw [← hd_eq]; exact hk)
  let ec := ((nestedClosedBallPointedIso w₁.graph w₁.root₁ hkm).symm.trans
    (e.toPointedIso₁.restrictClosedBall k)).trans (nestedClosedBallPointedIso w₂.graph w₂.root₁ hkm)
  refine ⟨hx₁k, hx₂k, ⟨⟨ec.toIso, ec.map_root, Subtype.ext ?_⟩⟩⟩
  change ((nestedClosedBallPointedIso w₂.graph w₂.root₁ hkm) ((e.toPointedIso₁.restrictClosedBall k)
    ((nestedClosedBallPointedIso w₁.graph w₁.root₁ hkm).symm ⟨w₁.root₂, hx₁k⟩))).1 = w₂.root₂
  rw [show (nestedClosedBallPointedIso w₁.graph w₁.root₁ hkm).symm ⟨w₁.root₂, hx₁k⟩ =
      ⟨⟨w₁.root₂, hx₁m⟩, by rw [mem_closedBallSet, edist_closedBallGraph_root]; exact hx₁k⟩ from
    Subtype.ext (Subtype.ext rfl)]
  exact congrArg Subtype.val e.map_root₂'

private lemma exists_half_pow_lt' {ε : ℝ} (hε : 0 < ε) : ∃ r : ℕ, (1 / 2 : ℝ) ^ (r + 1) < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨n, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)).trans_lt hn⟩

/-- Continuity of the first-root projection `fstRoot`. -/
theorem continuous_fstRoot : Continuous DoublyLocallyFiniteRootedClass.fstRoot := by
  rw [Metric.continuous_iff]; intro z ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt ε⁻¹
  have hexp : Real.exp (-(r : ℝ)) < ε := by
    rw [Real.exp_neg]
    have h1 : ε⁻¹ < Real.exp (r : ℝ) := hr.trans (by linarith [Real.add_one_le_exp (r : ℝ)])
    simpa [inv_inv] using (inv_lt_inv₀ (Real.exp_pos (r : ℝ)) (inv_pos.mpr hε)).mpr h1
  refine ⟨(1 / 2 : ℝ) ^ (r + 1), by positivity, fun z' hz' ↦ ?_⟩
  obtain ⟨m, hm, hzz'⟩ := doublyLocalDist_le_half_pow_iff.mp (le_of_lt hz')
  rcases z' with ⟨c', hc'⟩; rcases z with ⟨c, hc⟩
  obtain ⟨w', rfl⟩ := DoublyRootedClass.exists_rep c'
  obtain ⟨w, rfl⟩ := DoublyRootedClass.exists_rep c
  obtain ⟨_, _, ⟨e⟩⟩ := hzz'
  refine (localDist_le_exp_neg_iff.mpr
    (RootedCountableClass.ballClass_eq_of_le hm ?_)).trans_lt hexp
  have hw' := (DoublyRootedClass.isLocallyFinite_mk w').mp hc'
  have hw := (DoublyRootedClass.isLocallyFinite_mk w).mp hc
  rw [DoublyLocallyFiniteRootedClass.fstRoot_mk w' hw',
    DoublyLocallyFiniteRootedClass.fstRoot_mk w hw, RootedCountableClass.ballClass_mk,
    RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff]
  exact ⟨((w'.toRooted₁.closedBallPointedIso m).trans e.toPointedIso₁).trans
    (w.toRooted₁.closedBallPointedIso m).symm⟩

private lemma walk_edist_le_length' {V : Type*} {G : SimpleGraph V} {a b x : V}
    (p : G.Walk a b) (hx : x ∈ p.support) : G.edist a x ≤ p.length := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; simp [hx]
  | @cons a c b hadj q ih =>
    rcases List.mem_cons.mp hx with rfl | hxq
    · simp
    · calc G.edist a x ≤ G.edist a c + G.edist c x := G.edist_triangle
        _ ≤ 1 + q.length := add_le_add (edist_eq_one_iff_adj.mpr hadj).le (ih hxq)
        _ = (Walk.cons hadj q).length := by
            rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

private def liftWalkInduce' {V : Type*} {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s),
      (G.induce s).Walk ⟨a, hp a (Walk.start_mem_support p)⟩
        ⟨b, hp b (Walk.end_mem_support p)⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, hp =>
    .cons (induce_adj.mpr hadj) (liftWalkInduce' q fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))

private lemma liftWalkInduce_length' {V : Type*} {G : SimpleGraph V} {s : Set V} {a b : V}
    (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s) : (liftWalkInduce' p hp).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ (ih _)

private lemma mem_closedBallGraph_swap_iff {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (o x : V) {R M : ℕ} (hM : G.dist o x + R ≤ M) (hx : x ∈ G.closedBallSet o M)
    (u : G.closedBallSet o M) :
    u ∈ (G.closedBallGraph o M).closedBallSet ⟨x, hx⟩ R ↔ u.1 ∈ G.closedBallSet x R := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rw [mem_closedBallSet] at hu ⊢
    exact ((Embedding.induce (G := G) (G.closedBallSet o M)).toHom.edist_le ⟨x, hx⟩ u).trans hu
  · rw [mem_closedBallSet] at hu ⊢
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hu)
    have hsupp : ∀ v ∈ p.support, v ∈ G.closedBallSet o M := fun v hv ↦ by
      rw [mem_closedBallSet]
      calc G.edist o v ≤ G.edist o x + G.edist x v := G.edist_triangle
        _ ≤ (G.dist o x : ℕ∞) + R := by
            rw [← (hc o x).coe_dist_eq_edist]
            exact add_le_add le_rfl ((walk_edist_le_length' p hv).trans (hp.trans_le hu))
        _ ≤ M := by exact_mod_cast hM
    exact (liftWalkInduce' p hsupp).edist_le.trans
      (by rw [liftWalkInduce_length']; exact hp.trans_le hu)

private def closedBallSet_swap_pointedIso {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (o x : V) {R M : ℕ} (hM : G.dist o x + R ≤ M) :
    PointedIso ((G.closedBallGraph o M).closedBallGraph ⟨x,
        (mem_ball_iff_dist' hc o x M).mpr (by omega)⟩ R)
      ((G.closedBallGraph o M).closedBallRoot ⟨x,
        (mem_ball_iff_dist' hc o x M).mpr (by omega)⟩ R)
      (G.closedBallGraph x R) (G.closedBallRoot x R) :=
  let hxM := (mem_ball_iff_dist' hc o x M).mpr (by omega)
  ⟨RelIso.mk (Equiv.mk
      (fun u ↦ ⟨u.1.1, (mem_closedBallGraph_swap_iff hc o x hM hxM u.1).mp u.2⟩)
      (fun v ↦ ⟨⟨v.1, closedBallSet_mono G o hM (by
        rw [mem_closedBallSet]
        calc G.edist o v.1 ≤ G.edist o x + G.edist x v.1 := G.edist_triangle
          _ ≤ (G.dist o x : ℕ∞) + R := by
              rw [← (hc o x).coe_dist_eq_edist]; exact add_le_add le_rfl v.2
          _ = ((G.dist o x + R : ℕ) : ℕ∞) := by push_cast; rfl)⟩,
        (mem_closedBallGraph_swap_iff hc o x hM hxM _).mpr v.2⟩)
      (fun _ ↦ Subtype.ext (Subtype.ext rfl)) (fun _ ↦ Subtype.ext rfl))
    (fun {_ _} ↦ Iff.rfl), Subtype.ext rfl⟩

/-- Continuity of the root-swap involution `rootSwap` on `DoublyLocallyFiniteRootedClass`. -/
theorem continuous_rootSwap : Continuous DoublyLocallyFiniteRootedClass.rootSwap := by
  rw [Metric.continuous_iff]; intro z ε hε
  obtain ⟨r₁, hr₁⟩ := exists_half_pow_lt' hε
  let r := max r₁ z.1.rootDist; let M := z.1.rootDist + r
  refine ⟨(1 / 2 : ℝ) ^ (M + 1), by positivity, fun z' hz' ↦ ?_⟩
  obtain ⟨m, hm, hzz'⟩ := doublyLocalDist_le_half_pow_iff.mp (le_of_lt hz')
  have hag := agreesUpTo_of_le' hzz' (by rw [(agreesUpTo_rootDist_eq' hzz').1]; omega) hm
  refine (doublyLocalDist_le_half_pow_iff.mpr ⟨r, le_max_left _ _, ?_⟩).trans_lt hr₁
  have hd_eq := (agreesUpTo_rootDist_eq' hag).1
  rcases z' with ⟨c', hc'⟩; rcases z with ⟨c, hc⟩
  obtain ⟨w', rfl⟩ := DoublyRootedClass.exists_rep c'
  obtain ⟨w, rfl⟩ := DoublyRootedClass.exists_rep c
  have hw' := (DoublyRootedClass.isLocallyFinite_mk w').mp hc'
  have hw := (DoublyRootedClass.isLocallyFinite_mk w).mp hc
  rw [DoublyLocallyFiniteRootedClass.rootSwap_apply_mk w' hw',
    DoublyLocallyFiniteRootedClass.rootSwap_apply_mk w hw, DoublyRootedClass.agreesUpTo_mk_iff]
  obtain ⟨_, _, ⟨e⟩⟩ := hag
  change w'.graph.dist w'.root₁ w'.root₂ = w.graph.dist w.root₁ w.root₂ at hd_eq
  let r₀ := max r₁ (w.graph.dist w.root₁ w.root₂)
  let M₀ := w.graph.dist w.root₁ w.root₂ + r₀
  have ho'r : w'.root₁ ∈ w'.graph.closedBallSet w'.root₂ r₀ :=
    (mem_ball_iff_dist' w'.connected w'.root₂ w'.root₁ r₀).mpr
      (by rw [w'.graph.dist_comm, hd_eq]; exact le_max_right _ _)
  have hor : w.root₁ ∈ w.graph.closedBallSet w.root₂ r₀ :=
    (mem_ball_iff_dist' w.connected w.root₂ w.root₁ r₀).mpr
      (by rw [w.graph.dist_comm]; exact le_max_right _ _)
  have hx'M := (mem_ball_iff_dist' w'.connected w'.root₁ w'.root₂ M₀).mpr
    (hd_eq ▸ Nat.le_add_right _ _)
  have hxM := (mem_ball_iff_dist' w.connected w.root₁ w.root₂ M₀).mpr (Nat.le_add_right _ _)
  let e_sub : DoublyPointedIso (w'.graph.closedBallGraph w'.root₁ M₀)
      (w'.graph.closedBallRoot w'.root₁ M₀) ⟨w'.root₂, hx'M⟩
      (w.graph.closedBallGraph w.root₁ M₀) (w.graph.closedBallRoot w.root₁ M₀) ⟨w.root₂, hxM⟩ :=
    ⟨e.toIso, e.map_root₁', Subtype.ext (congrArg Subtype.val e.map_root₂')⟩
  have hM'_eq : w'.graph.dist w'.root₁ w'.root₂ + r₀ ≤ M₀ := hd_eq ▸ le_rfl
  let p₁ := closedBallSet_swap_pointedIso w'.connected w'.root₁ w'.root₂ hM'_eq
  let e_d := e_sub.swap.restrictClosedBall r₀
    ((mem_closedBallGraph_swap_iff w'.connected w'.root₁ w'.root₂ hM'_eq _ _).mpr ho'r)
  have hM_eq : w.graph.dist w.root₁ w.root₂ + r₀ ≤ M₀ := le_rfl
  let p₂ := closedBallSet_swap_pointedIso w.connected w.root₁ w.root₂ hM_eq
  let e_fin := (p₁.symm.trans e_d.toPointedIso₁).trans p₂
  refine ⟨ho'r, hor, ⟨⟨e_fin.toIso, e_fin.map_root, Subtype.ext ?_⟩⟩⟩
  have h1 : p₁.symm ⟨w'.swapRoots.root₂, ho'r⟩ =
      ⟨w'.graph.closedBallRoot w'.root₁ M₀,
        (mem_closedBallGraph_swap_iff w'.connected w'.root₁ w'.root₂ hM'_eq _ _).mpr ho'r⟩ :=
    Subtype.ext (Subtype.ext rfl)
  exact ((congrArg (fun q ↦ (p₂ (e_d q)).1) h1).trans
    (congrArg (fun q ↦ q.1.1) e_d.map_root₂'))

/-- Continuity of the second-root projection `sndRoot`. -/
theorem continuous_sndRoot : Continuous DoublyLocallyFiniteRootedClass.sndRoot := by
  rw [DoublyLocallyFiniteRootedClass.sndRoot_eq_fstRoot_comp_rootSwap]
  exact continuous_fstRoot.comp continuous_rootSwap

/-- Measurability of `fstRoot`. -/
theorem measurable_fstRoot : Measurable DoublyLocallyFiniteRootedClass.fstRoot :=
  continuous_fstRoot.measurable

/-- Measurability of `rootSwap`. -/
theorem measurable_rootSwap : Measurable DoublyLocallyFiniteRootedClass.rootSwap :=
  continuous_rootSwap.measurable

/-- Measurability of `sndRoot`. -/
theorem measurable_sndRoot : Measurable DoublyLocallyFiniteRootedClass.sndRoot :=
  continuous_sndRoot.measurable

/-- Local constancy of `rootDist` on `DoublyLocallyFiniteRootedClass`. -/
theorem isLocallyConstant_rootDist :
    IsLocallyConstant (fun z : DoublyLocallyFiniteRootedClass ↦ z.1.rootDist) :=
  IsLocallyConstant.iff_isOpen_fiber.mpr fun d ↦ isOpen_iff_mem_nhds.mpr fun z (hz : _ = d) ↦
    Metric.mem_nhds_iff.mpr ⟨(1 / 2 : ℝ) ^ (d + 1), by positivity, fun z' hz' ↦ by
      obtain ⟨_, _, hzz'⟩ := doublyLocalDist_le_half_pow_iff.mp (le_of_lt (Metric.mem_ball.mp hz'))
      exact (agreesUpTo_rootDist_eq' hzz').1.trans hz⟩

/-- Continuity of `rootDist` on `DoublyLocallyFiniteRootedClass`. -/
theorem continuous_rootDist :
    Continuous (fun z : DoublyLocallyFiniteRootedClass ↦ z.1.rootDist) :=
  isLocallyConstant_rootDist.continuous

/-- Borel measurability of `rootDist` on `DoublyLocallyFiniteRootedClass`. -/
theorem measurable_rootDist :
    Measurable (fun z : DoublyLocallyFiniteRootedClass ↦ z.1.rootDist) :=
  continuous_rootDist.measurable

/-- Construct a `DoublyLocallyFiniteRootedClass` from a locally finite `RootedCountableGraph`
and a second root `x : g.verts`. -/
def DoublyLocallyFiniteRootedClass.mkOfRooted (g : RootedCountableGraph)
    (hg : g.IsLocallyFinite) (x : g.verts) : DoublyLocallyFiniteRootedClass :=
  ⟨DoublyRootedClass.mk ⟨g.toCountableGraph, g.root, x⟩,
    (DoublyRootedClass.isLocallyFinite_mk _).mpr
      ((RootedCountableClass.isLocallyFinite_mk g).mp hg)⟩

/-- First-root projection of `DoublyLocallyFiniteRootedClass.mkOfRooted`. -/
@[simp] theorem DoublyLocallyFiniteRootedClass.fstRoot_mkOfRooted (g : RootedCountableGraph)
    (hg : g.IsLocallyFinite) (x : g.verts) :
    DoublyLocallyFiniteRootedClass.fstRoot (DoublyLocallyFiniteRootedClass.mkOfRooted g hg x) =
      ⟨RootedCountableClass.mk g, (RootedCountableClass.isLocallyFinite_mk g).mpr hg⟩ :=
  DoublyLocallyFiniteRootedClass.fstRoot_mk _ _

/-- Second-root projection of `DoublyLocallyFiniteRootedClass.mkOfRooted`. -/
@[simp] theorem DoublyLocallyFiniteRootedClass.sndRoot_mkOfRooted (g : RootedCountableGraph)
    (hg : g.IsLocallyFinite) (x : g.verts) :
    DoublyLocallyFiniteRootedClass.sndRoot (DoublyLocallyFiniteRootedClass.mkOfRooted g hg x) =
      ⟨RootedCountableClass.mk ⟨g.toCountableGraph, x⟩,
        (RootedCountableClass.isLocallyFinite_mk ⟨g.toCountableGraph, x⟩).mpr hg⟩ :=
  DoublyLocallyFiniteRootedClass.sndRoot_mk _ _

/-- Root-swap involution applied to `DoublyLocallyFiniteRootedClass.mkOfRooted`. -/
@[simp] theorem DoublyLocallyFiniteRootedClass.rootSwap_mkOfRooted (g : RootedCountableGraph)
    (hg : g.IsLocallyFinite) (x : g.verts) :
    DoublyLocallyFiniteRootedClass.rootSwap (DoublyLocallyFiniteRootedClass.mkOfRooted g hg x) =
      DoublyLocallyFiniteRootedClass.mkOfRooted ⟨g.toCountableGraph, x⟩ hg g.root :=
  DoublyLocallyFiniteRootedClass.rootSwap_apply_mk _ _

/-- Construct a `DoublyLocallyFiniteRootedClass` from a locally finite simple graph `G` and
two vertices `o, x` in the same connected component. -/
def DoublyLocallyFiniteRootedClass.ofComponent {V : Type*}
    (G : SimpleGraph V) (hG : G.IsLocallyFinite) (o x : V) (hx : G.Reachable o x) :
    DoublyLocallyFiniteRootedClass :=
  let C := G.connectedComponentMk o
  have hc := C.connected_toSimpleGraph; have hlf := hG.induce C.supp
  have _ := hc.countable_of_isLocallyFinite hlf
  let o₀ : C := ⟨o, ConnectedComponent.connectedComponentMk_mem⟩
  let g := RootedCountableGraph.ofCountable C.toSimpleGraph hc o₀
  let iso := RootedCountableGraph.ofCountablePointedIso C.toSimpleGraph hc o₀
  DoublyLocallyFiniteRootedClass.mkOfRooted g
    (CountableGraph.isLocallyFinite_iff.mpr (iso.toIso.isLocallyFinite_iff.mp hlf))
    (iso ⟨x, (ConnectedComponent.mem_supp_iff C x).mpr (ConnectedComponent.sound hx.symm)⟩)

/-- First-root projection of `DoublyLocallyFiniteRootedClass.ofComponent`. -/
@[simp] theorem DoublyLocallyFiniteRootedClass.fstRoot_ofComponent {V : Type*} (G : SimpleGraph V)
    (hG : G.IsLocallyFinite) (o x : V) (hx : G.Reachable o x) :
    DoublyLocallyFiniteRootedClass.fstRoot
        (DoublyLocallyFiniteRootedClass.ofComponent G hG o x hx) =
      componentRootedClass G hG o := by
  dsimp only [DoublyLocallyFiniteRootedClass.ofComponent]
  rw [DoublyLocallyFiniteRootedClass.fstRoot_mkOfRooted]; rfl

/-- Root-swap involution applied to `DoublyLocallyFiniteRootedClass.ofComponent`. -/
@[simp] theorem DoublyLocallyFiniteRootedClass.rootSwap_ofComponent {V : Type*}
    (G : SimpleGraph V) (hG : G.IsLocallyFinite) (o x : V) (hx : G.Reachable o x) :
    DoublyLocallyFiniteRootedClass.rootSwap
        (DoublyLocallyFiniteRootedClass.ofComponent G hG o x hx) =
      DoublyLocallyFiniteRootedClass.ofComponent G hG x o hx.symm := by
  let Co := G.connectedComponentMk o; let Cx := G.connectedComponentMk x
  have hco := Co.connected_toSimpleGraph; have hcx := Cx.connected_toSimpleGraph
  have _ := hco.countable_of_isLocallyFinite (hG.induce Co.supp)
  have _ := hcx.countable_of_isLocallyFinite (hG.induce Cx.supp)
  let o₀ : Co := ⟨o, ConnectedComponent.connectedComponentMk_mem⟩
  let x₀ : Co := ⟨x, (ConnectedComponent.mem_supp_iff Co x).mpr (ConnectedComponent.sound hx.symm)⟩
  let x₁ : Cx := ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
  let o₁ : Cx := ⟨o, (ConnectedComponent.mem_supp_iff Cx o).mpr (ConnectedComponent.sound hx)⟩
  let isoo := RootedCountableGraph.ofCountablePointedIso Co.toSimpleGraph hco o₀
  let isox := RootedCountableGraph.ofCountablePointedIso Cx.toSimpleGraph hcx x₁
  have hCoCx : Co = Cx := ConnectedComponent.sound hx
  let eC : Co.toSimpleGraph ≃g Cx.toSimpleGraph :=
    RelIso.mk (Equiv.mk
      (fun u ↦ ⟨u.1, hCoCx ▸ u.2⟩) (fun u ↦ ⟨u.1, hCoCx.symm ▸ u.2⟩)
      (fun _ ↦ Subtype.ext rfl) (fun _ ↦ Subtype.ext rfl)) (fun {_ _} ↦ Iff.rfl)
  dsimp only [DoublyLocallyFiniteRootedClass.ofComponent]
  rw [DoublyLocallyFiniteRootedClass.rootSwap_mkOfRooted]
  apply Subtype.ext; dsimp only [DoublyLocallyFiniteRootedClass.mkOfRooted]
  rw [DoublyRootedClass.mk_eq_iff]
  refine ⟨⟨(isoo.toIso.symm.trans eC).trans isox.toIso, ?_, ?_⟩⟩
  · change isox (eC (isoo.symm (isoo x₀))) = isox x₁
    rw [isoo.symm_apply_apply]; exact congrArg isox (Subtype.ext rfl)
  · change isox (eC (isoo.symm (RootedCountableGraph.ofCountable Co.toSimpleGraph hco o₀).root)) =
      isox o₁
    rw [isoo.symm.map_root]; exact congrArg isox (Subtype.ext rfl)

/-- Second-root projection of `DoublyLocallyFiniteRootedClass.ofComponent`. -/
@[simp] theorem DoublyLocallyFiniteRootedClass.sndRoot_ofComponent {V : Type*} (G : SimpleGraph V)
    (hG : G.IsLocallyFinite) (o x : V) (hx : G.Reachable o x) :
    DoublyLocallyFiniteRootedClass.sndRoot
        (DoublyLocallyFiniteRootedClass.ofComponent G hG o x hx) =
      componentRootedClass G hG x := by
  rw [DoublyLocallyFiniteRootedClass.sndRoot_eq_fstRoot_comp_rootSwap, Function.comp_apply,
    DoublyLocallyFiniteRootedClass.rootSwap_ofComponent,
    DoublyLocallyFiniteRootedClass.fstRoot_ofComponent]

/-- Sum of a doubly-rooted kernel `f` over all vertices in the connected component of the root. -/
def LocallyFiniteRootedClass.vertexDoublySum
    (f : DoublyLocallyFiniteRootedClass → ℝ≥0∞) (c : LocallyFiniteRootedClass) : ℝ≥0∞ :=
  RootedCountableClass.lift (fun g ↦ by
    classical exact if hg : g.IsLocallyFinite then
      ∑' x : g.verts, f (DoublyLocallyFiniteRootedClass.mkOfRooted g hg x)
    else 0) (fun g₁ g₂ h ↦ by
      classical
      obtain ⟨e⟩ := h; have hlf := e.toIso.isLocallyFinite_iff
      split_ifs with hg₁ hg₂ hg₂'
      · refine (tsum_congr fun x ↦ congrArg f (Subtype.ext (DoublyRootedClass.mk_eq_iff.mpr
            ⟨⟨e.toIso, e.map_root, rfl⟩⟩))).trans
          (Equiv.tsum_eq e.toIso.toEquiv fun y ↦
            f (DoublyLocallyFiniteRootedClass.mkOfRooted g₂ hg₂ y))
      · exact absurd (hlf.mp (CountableGraph.isLocallyFinite_iff.mp hg₁)) hg₂
      · exact absurd (CountableGraph.isLocallyFinite_iff.mpr
          (hlf.mpr (CountableGraph.isLocallyFinite_iff.mp hg₂'))) hg₁
      · rfl) c.1

/-- Evaluation of `LocallyFiniteRootedClass.vertexDoublySum` on a `RootedCountableGraph`
representative. -/
@[simp] theorem LocallyFiniteRootedClass.vertexDoublySum_mk
    (f : DoublyLocallyFiniteRootedClass → ℝ≥0∞)
    (g : RootedCountableGraph) (hg : g.IsLocallyFinite) :
    LocallyFiniteRootedClass.vertexDoublySum f
        (⟨RootedCountableClass.mk g, hg⟩ : LocallyFiniteRootedClass) =
      ∑' x : g.verts, f (DoublyLocallyFiniteRootedClass.mkOfRooted g hg x) := by
  classical
  dsimp only [LocallyFiniteRootedClass.vertexDoublySum]
  rw [RootedCountableClass.lift_mk]; split_ifs; rfl

/-- Evaluation of `LocallyFiniteRootedClass.vertexDoublySum` on a component rooted class
`componentRootedClass G hG o`. -/
theorem LocallyFiniteRootedClass.vertexDoublySum_componentRootedClass {V : Type*}
    (G : SimpleGraph V) (hG : G.IsLocallyFinite) (o : V)
    (f : DoublyLocallyFiniteRootedClass → ℝ≥0∞) :
    (componentRootedClass G hG o).vertexDoublySum f =
      ∑' x : G.connectedComponentMk o,
        f (DoublyLocallyFiniteRootedClass.ofComponent G hG o x.1
          (ConnectedComponent.exact x.2).symm) := by
  let C := G.connectedComponentMk o; have hc := C.connected_toSimpleGraph
  have hlf : C.toSimpleGraph.IsLocallyFinite := hG.induce C.supp
  have _ := hc.countable_of_isLocallyFinite hlf
  let o₀ : C := ⟨o, ConnectedComponent.connectedComponentMk_mem⟩
  let g := RootedCountableGraph.ofCountable C.toSimpleGraph hc o₀
  let iso := RootedCountableGraph.ofCountablePointedIso C.toSimpleGraph hc o₀
  have hg : g.IsLocallyFinite :=
    CountableGraph.isLocallyFinite_iff.mpr (iso.toIso.isLocallyFinite_iff.mp hlf)
  rw [show componentRootedClass G hG o =
      (⟨RootedCountableClass.mk g, hg⟩ : LocallyFiniteRootedClass) from Subtype.ext rfl,
    LocallyFiniteRootedClass.vertexDoublySum_mk _ g hg]
  exact (Equiv.tsum_eq iso.toIso.toEquiv fun y ↦
    f (DoublyLocallyFiniteRootedClass.mkOfRooted g hg y)).symm.trans
    (tsum_congr fun _ ↦ congrArg f (Subtype.ext rfl))

/-- A probability measure `μ` on `LocallyFiniteRootedClass` is **unimodular** if it satisfies the
mass-transport principle `∫ c, ∑_x f(G, o, x) dμ = ∫ c, ∑_x f(G, x, o) dμ` for all measurable
kernels `f : DoublyLocallyFiniteRootedClass → ℝ≥0∞`. -/
def IsUnimodular (μ : Measure LocallyFiniteRootedClass) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ f : DoublyLocallyFiniteRootedClass → ℝ≥0∞, Measurable f →
      ∫⁻ c, c.vertexDoublySum f ∂μ =
        ∫⁻ c, c.vertexDoublySum (f ∘ DoublyLocallyFiniteRootedClass.rootSwap) ∂μ

/-- Unfolding lemma for `SimpleGraph.IsUnimodular`. -/
theorem isUnimodular_def (μ : Measure LocallyFiniteRootedClass) :
    IsUnimodular μ = (IsProbabilityMeasure μ ∧
      ∀ f : DoublyLocallyFiniteRootedClass → ℝ≥0∞, Measurable f →
        ∫⁻ c, c.vertexDoublySum f ∂μ =
          ∫⁻ c, c.vertexDoublySum (f ∘ DoublyLocallyFiniteRootedClass.rootSwap) ∂μ) := by rfl

/-- Equivalence characterization for `SimpleGraph.IsUnimodular`. -/
theorem isUnimodular_iff (μ : Measure LocallyFiniteRootedClass) :
    IsUnimodular μ ↔ IsProbabilityMeasure μ ∧
      ∀ f : DoublyLocallyFiniteRootedClass → ℝ≥0∞, Measurable f →
        ∫⁻ c, c.vertexDoublySum f ∂μ =
          ∫⁻ c, c.vertexDoublySum (f ∘ DoublyLocallyFiniteRootedClass.rootSwap)
            ∂μ := by exact Iff.rfl

private lemma lfrc_exists (c : LocallyFiniteRootedClass) :
    ∃ (g : RootedCountableGraph) (hg : g.IsLocallyFinite),
      c = ⟨RootedCountableClass.mk g, (RootedCountableClass.isLocallyFinite_mk g).mpr hg⟩ := by
  rcases c with ⟨rc, hrc⟩; obtain ⟨g, rfl⟩ := RootedCountableClass.exists_rep rc
  exact ⟨g, (RootedCountableClass.isLocallyFinite_mk g).mp hrc, rfl⟩

private lemma vertexDoublySum_zero (c : LocallyFiniteRootedClass) : c.vertexDoublySum 0 = 0 := by
  obtain ⟨g, hg, rfl⟩ := lfrc_exists c
  rw [LocallyFiniteRootedClass.vertexDoublySum_mk _ g hg]; simp

private lemma vertexDoublySum_mono {f₁ f₂ : DoublyLocallyFiniteRootedClass → ℝ≥0∞}
    (h : ∀ z, f₁ z ≤ f₂ z) (c : LocallyFiniteRootedClass) :
    c.vertexDoublySum f₁ ≤ c.vertexDoublySum f₂ := by
  obtain ⟨g, hg, rfl⟩ := lfrc_exists c
  rw [LocallyFiniteRootedClass.vertexDoublySum_mk _ g hg,
    LocallyFiniteRootedClass.vertexDoublySum_mk _ g hg]
  exact tsum_le_tsum fun x ↦ h _

private lemma vertexDoublySum_add (f₁ f₂ : DoublyLocallyFiniteRootedClass → ℝ≥0∞)
    (c : LocallyFiniteRootedClass) :
    c.vertexDoublySum (f₁ + f₂) = c.vertexDoublySum f₁ + c.vertexDoublySum f₂ := by
  obtain ⟨g, hg, rfl⟩ := lfrc_exists c
  simp_rw [LocallyFiniteRootedClass.vertexDoublySum_mk _ g hg, Pi.add_apply]
  exact CompleteLattice.summable.tsum_add CompleteLattice.summable

private lemma vertexDoublySum_const_mul (a : ℝ≥0∞) (f : DoublyLocallyFiniteRootedClass → ℝ≥0∞)
    (c : LocallyFiniteRootedClass) :
    c.vertexDoublySum (fun z ↦ a * f z) = a * c.vertexDoublySum f := by
  obtain ⟨g, hg, rfl⟩ := lfrc_exists c
  simp_rw [LocallyFiniteRootedClass.vertexDoublySum_mk _ g hg]; exact ENNReal.tsum_mul_left

private lemma vertexDoublySum_tsum {ι : Type*} (f : ι → DoublyLocallyFiniteRootedClass → ℝ≥0∞)
    (c : LocallyFiniteRootedClass) :
    c.vertexDoublySum (fun z ↦ ∑' i, f i z) = ∑' i, c.vertexDoublySum (f i) := by
  obtain ⟨g, hg, rfl⟩ := lfrc_exists c
  simp_rw [LocallyFiniteRootedClass.vertexDoublySum_mk _ g hg]; exact tsum_comm

private lemma tsum_iSup_of_monotone {α : Type*} {F : ℕ → α → ℝ≥0∞}
    (hmono : Monotone F) : (∑' a : α, ⨆ n : ℕ, F n a) = ⨆ n : ℕ, ∑' a : α, F n a := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  simp_rw [← lintegral_count]; exact lintegral_iSup (fun _ _ _ ↦ trivial) hmono

private lemma vertexDoublySum_iSup_of_monotone {F : ℕ → DoublyLocallyFiniteRootedClass → ℝ≥0∞}
    (hmono : Monotone F) (c : LocallyFiniteRootedClass) :
    c.vertexDoublySum (fun z ↦ ⨆ n : ℕ, F n z) = ⨆ n : ℕ, c.vertexDoublySum (F n) := by
  obtain ⟨g, hg, rfl⟩ := lfrc_exists c
  simp_rw [LocallyFiniteRootedClass.vertexDoublySum_mk _ g hg]
  exact tsum_iSup_of_monotone fun _ _ hmn _ ↦ hmono hmn _

private def truncBall (k M : ℕ) (f : DoublyLocallyFiniteRootedClass → ℝ≥0∞)
    (z : DoublyLocallyFiniteRootedClass) : ℝ≥0∞ :=
  if z.1.rootDist ≤ k ∧ (DoublyLocallyFiniteRootedClass.fstRoot z).ballCard k ≤ M ∧
      (DoublyLocallyFiniteRootedClass.sndRoot z).ballCard k ≤ M then f z else 0

private lemma measurable_truncBall {k M : ℕ} {f : DoublyLocallyFiniteRootedClass → ℝ≥0∞}
    (hf : Measurable f) : Measurable (truncBall k M f) :=
  Measurable.ite (measurableSet_le measurable_rootDist measurable_const |>.inter
    ((measurableSet_le ((measurable_ballCard k).comp measurable_fstRoot) measurable_const).inter
      (measurableSet_le ((measurable_ballCard k).comp measurable_sndRoot) measurable_const)))
    hf measurable_const

private lemma truncBall_comp_rootSwap (k M : ℕ) (f : DoublyLocallyFiniteRootedClass → ℝ≥0∞) :
    truncBall k M (f ∘ DoublyLocallyFiniteRootedClass.rootSwap) =
      truncBall k M f ∘ DoublyLocallyFiniteRootedClass.rootSwap := by
  ext z
  have h1 : (DoublyLocallyFiniteRootedClass.rootSwap z).sndRoot = z.fstRoot := by
    rw [DoublyLocallyFiniteRootedClass.sndRoot_eq_fstRoot_comp_rootSwap, Function.comp_apply,
      DoublyLocallyFiniteRootedClass.rootSwap_involutive]
  have h2 : (DoublyLocallyFiniteRootedClass.rootSwap z).fstRoot = z.sndRoot :=
    (congrFun DoublyLocallyFiniteRootedClass.sndRoot_eq_fstRoot_comp_rootSwap z).symm
  simp only [truncBall, Function.comp_apply, DoublyLocallyFiniteRootedClass.rootDist_rootSwap, h1,
    h2]
  by_cases hR : z.1.rootDist ≤ k <;> by_cases hF : z.fstRoot.ballCard k ≤ M <;>
    by_cases hS : z.sndRoot.ballCard k ≤ M <;> simp [hR, hF, hS]

private lemma vertexDoublySum_truncBall_le (k M : ℕ) {f : DoublyLocallyFiniteRootedClass → ℝ≥0∞}
    (hf : ∀ z, f z ≤ 1) (c : LocallyFiniteRootedClass) :
    c.vertexDoublySum (truncBall k M f) ≤ M := by
  obtain ⟨g, hg, rfl⟩ := lfrc_exists c
  rw [LocallyFiniteRootedClass.vertexDoublySum_mk _ g hg]
  let c₀ : LocallyFiniteRootedClass :=
    ⟨RootedCountableClass.mk g, (RootedCountableClass.isLocallyFinite_mk g).mpr hg⟩
  by_cases hM : c₀.ballCard k ≤ M
  · have hfin := hg.finite_closedBallSet g.root k
    rw [tsum_eq_sum fun x hx ↦ by
      rw [hfin.mem_toFinset, mem_ball_iff_dist' g.connected] at hx
      have hnd : ¬ (DoublyLocallyFiniteRootedClass.mkOfRooted g hg x).1.rootDist ≤ k := hx
      simp [truncBall, hnd]]
    calc ∑ x ∈ hfin.toFinset, truncBall k M f (DoublyLocallyFiniteRootedClass.mkOfRooted g hg x)
        ≤ ∑ _x ∈ hfin.toFinset, (1 : ℝ≥0∞) := Finset.sum_le_sum fun x _ ↦ by
            dsimp [truncBall]; split_ifs <;> [exact hf _; exact zero_le_one]
      _ = ((g.graph.closedBallSet g.root k).ncard : ℝ≥0∞) := by
          simp [Set.ncard_eq_toFinset_card _ hfin]
      _ ≤ M := by exact_mod_cast (by
          simpa [c₀, LocallyFiniteRootedClass.ballCard_mk k g
            ((RootedCountableClass.isLocallyFinite_mk g).mpr hg)] using hM)
  · refine le_trans (le_of_eq (tsum_eq_zero_iff.mpr fun x ↦ ?_)) zero_le
    dsimp only [truncBall]
    rw [DoublyLocallyFiniteRootedClass.fstRoot_mkOfRooted]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hM

private lemma dist_eq_doublyLocalDist (z₁ z₂ : DoublyLocallyFiniteRootedClass) :
    Dist.dist z₁ z₂ = doublyLocalDist z₁.1 z₂.1 := rfl

private def doublyBallCyl (m : ℕ) (w : DoublyLocallyFiniteRootedClass) :
    Set DoublyLocallyFiniteRootedClass :=
  {z | w.1.AgreesUpTo z.1 m}

private lemma doublyBallCyl_eq_closedBall {m : ℕ} {w : DoublyLocallyFiniteRootedClass}
    (hw : w.1.rootDist ≤ m) :
    doublyBallCyl m w = Metric.closedBall w ((1 / 2 : ℝ) ^ (m + 1)) := by
  ext z; simp only [doublyBallCyl, Set.mem_ofPred_eq, Metric.mem_closedBall]
  rw [dist_eq_doublyLocalDist, doublyLocalDist_comm, doublyLocalDist_le_half_pow_iff]
  exact ⟨fun h ↦ ⟨m, le_rfl, h⟩, fun ⟨k, hk, hwk⟩ ↦ agreesUpTo_of_le' hwk hw hk⟩

private lemma isClopen_doublyBallCyl (m : ℕ) (w : DoublyLocallyFiniteRootedClass) :
    IsClopen (doublyBallCyl m w) := by
  by_cases hw : w.1.rootDist ≤ m
  · rw [doublyBallCyl_eq_closedBall hw]
    refine ⟨Metric.isClosed_closedBall, isOpen_iff_mem_nhds.mpr fun z hz ↦
      Metric.mem_nhds_iff.mpr ⟨(1 / 2 : ℝ) ^ (m + 1), by positivity, fun y hy ↦ ?_⟩⟩
    rw [Metric.mem_closedBall, dist_eq_doublyLocalDist] at hz ⊢
    rw [Metric.mem_ball, dist_eq_doublyLocalDist] at hy
    exact (doublyLocalDist_ultrametric y.1 z.1 w.1).trans (max_le hy.le hz)
  · have : doublyBallCyl m w = ∅ := by
      ext z; simp only [doublyBallCyl, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; have := (agreesUpTo_rootDist_eq' h).2; omega
    rw [this]; exact isClopen_empty

private def doublyCylSystem : Set (Set DoublyLocallyFiniteRootedClass) :=
  {A | ∃ m w, A = doublyBallCyl m w}

private lemma isPiSystem_doublyCylSystem : IsPiSystem doublyCylSystem := by
  rintro A₁ ⟨m₁, w₁, rfl⟩ A₂ ⟨m₂, w₂, rfl⟩ ⟨z, hz₁, hz₂⟩
  have hw₁ := (agreesUpTo_rootDist_eq' hz₁).2; have hw₂ := (agreesUpTo_rootDist_eq' hz₂).2
  have hzm : z.1.rootDist ≤ max m₁ m₂ := by
    rw [← (agreesUpTo_rootDist_eq' hz₁).1]; exact hw₁.trans (le_max_left _ _)
  refine ⟨max m₁ m₂, z, ?_⟩
  rw [doublyBallCyl_eq_closedBall hw₁, doublyBallCyl_eq_closedBall hw₂,
    doublyBallCyl_eq_closedBall hzm]
  rw [doublyBallCyl_eq_closedBall hw₁, Metric.mem_closedBall, dist_eq_doublyLocalDist] at hz₁
  rw [doublyBallCyl_eq_closedBall hw₂, Metric.mem_closedBall, dist_eq_doublyLocalDist] at hz₂
  ext y; simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_doublyLocalDist]
  refine ⟨fun ⟨hy₁, hy₂⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rcases le_total m₁ m₂ with hm | hm
    · rw [max_eq_right hm]
      exact (doublyLocalDist_ultrametric y.1 w₂.1 z.1).trans
        (max_le hy₂ (doublyLocalDist_comm z.1 w₂.1 ▸ hz₂))
    · rw [max_eq_left hm]
      exact (doublyLocalDist_ultrametric y.1 w₁.1 z.1).trans
        (max_le hy₁ (doublyLocalDist_comm z.1 w₁.1 ▸ hz₁))
  · refine ⟨(doublyLocalDist_ultrametric y.1 z.1 w₁.1).trans (max_le
      (hy.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))) hz₁),
      (doublyLocalDist_ultrametric y.1 z.1 w₂.1).trans (max_le
      (hy.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))) hz₂)⟩

private lemma doublyCyl_generates_borel :
    (inferInstance : MeasurableSpace DoublyLocallyFiniteRootedClass) =
      MeasurableSpace.generateFrom doublyCylSystem := by
  let J := Σ n : ℕ, {G : SimpleGraph (Fin (n + 1)) // G.Connected} × Fin (n + 1) × Fin (n + 1)
  have _ : Nonempty J := ⟨⟨0, ⟨⊥, ⟨fun u v ↦ by
    have : u = v := Fin.ext (by omega); subst this; exact Reachable.refl _⟩⟩, 0, 0⟩⟩
  let φ : J → DoublyLocallyFiniteRootedClass := fun ⟨_, ⟨G, hc⟩, o, x⟩ ↦
    ⟨DoublyRootedClass.mk (DoublyRootedGraph.ofCountable G hc o x),
      (DoublyRootedClass.isLocallyFinite_mk _).mpr (CountableGraph.isLocallyFinite_iff.mpr
        ((CountableGraph.ofCountableIso G hc).isLocallyFinite_iff.mp
          (IsLocallyFinite.of_finite G)))⟩
  obtain ⟨e, he⟩ := exists_surjective_nat J; let seqD := φ ∘ e
  have hcov : ∀ k z, z.1.rootDist ≤ k → ∃ n, z ∈ doublyBallCyl k (seqD n) := by
    intro k z hzk; rcases z with ⟨c, hc⟩; obtain ⟨w, rfl⟩ := DoublyRootedClass.exists_rep c
    have hw := (DoublyRootedClass.isLocallyFinite_mk w).mp hc
    let B := w.graph.closedBallGraph w.root₁ k
    have hBconn := connected_closedBallGraph w.graph w.root₁ k
    have _ : Fintype (w.graph.closedBallSet w.root₁ k) :=
      (hw.finite_closedBallSet w.root₁ k).fintype
    let cardB := Fintype.card (w.graph.closedBallSet w.root₁ k)
    have hpos : 0 < cardB := Fintype.card_pos_iff.mpr ⟨w.graph.closedBallRoot w.root₁ k⟩
    let n := cardB - 1; let eB := Fintype.equivFinOfCardEq (show cardB = n + 1 by omega)
    let G : SimpleGraph (Fin (n + 1)) :=
      { Adj := fun u v ↦ B.Adj (eB.symm u) (eB.symm v)
        symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ B.loopless.irrefl _ h⟩ }
    let isoB : B ≃g G := ⟨eB, fun {a b} ↦ by simp [G]⟩
    have hGc : G.Connected := ⟨fun u v ↦ by
      have hr := (hBconn (eB.symm u) (eB.symm v)).map isoB.toHom
      simpa [isoB] using hr⟩
    have hxk := (mem_ball_iff_dist' w.connected w.root₁ w.root₂ k).mpr hzk
    let o := eB (w.graph.closedBallRoot w.root₁ k); let x := eB ⟨w.root₂, hxk⟩
    obtain ⟨m, hm⟩ := he ⟨n, ⟨G, hGc⟩, o, x⟩; refine ⟨m, ?_⟩
    dsimp [seqD, φ]; rw [hm]
    have hGu : ∀ v : Fin (n + 1), v ∈ G.closedBallSet o k := fun v ↦ by
      rw [mem_closedBallSet]
      have h1 := isoB.toHom.edist_le (w.graph.closedBallRoot w.root₁ k) (eB.symm v)
      have h2 := isoB.symm.toHom.edist_le o v
      have hev : G.edist o v = B.edist (w.graph.closedBallRoot w.root₁ k) (eB.symm v) :=
        le_antisymm (by simpa [isoB, o] using h1) (by simpa [isoB, o] using h2)
      rw [hev, edist_closedBallGraph_root]; exact (eB.symm v).2
    let eG1 : G.closedBallGraph o k ≃g G :=
      RelIso.mk (Equiv.mk (fun v ↦ v.1) (fun v ↦ ⟨v, hGu v⟩)
        (fun _ ↦ Subtype.ext rfl) (fun _ ↦ rfl)) (fun {_ _} ↦ Iff.rfl)
    let eG : G.closedBallGraph o k ≃g B := eG1.trans isoB.symm
    let isoC := CountableGraph.ofCountableIso G hGc
    let isoD : DoublyPointedIso (DoublyRootedGraph.ofCountable G hGc o x).graph
        (DoublyRootedGraph.ofCountable G hGc o x).root₁
        (DoublyRootedGraph.ofCountable G hGc o x).root₂ G o x :=
      ⟨isoC.symm, isoC.symm_apply_apply o, isoC.symm_apply_apply x⟩
    have hxkD : (DoublyRootedGraph.ofCountable G hGc o x).root₂ ∈
        (DoublyRootedGraph.ofCountable G hGc o x).graph.closedBallSet
          (DoublyRootedGraph.ofCountable G hGc o x).root₁ k :=
      isoD.symm.map_root₂' ▸ isoD.symm.toPointedIso₁.toPointedCopy.mapsTo_closedBallSet k (hGu x)
    let e_GB : DoublyPointedIso (G.closedBallGraph o k) (G.closedBallRoot o k) ⟨x, hGu x⟩
        B (w.graph.closedBallRoot w.root₁ k) ⟨w.root₂, hxk⟩ :=
      ⟨eG, eB.symm_apply_apply _, eB.symm_apply_apply _⟩
    dsimp [doublyBallCyl]; rw [DoublyRootedClass.agreesUpTo_mk_iff]
    exact ⟨hxkD, hxk, ⟨(isoD.restrictClosedBall k hxkD).trans e_GB⟩⟩
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [(inferInstance : BorelSpace DoublyLocallyFiniteRootedClass).measurable_eq]
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    have hU_eq : U = ⋃ p : {p : ℕ × ℕ // doublyBallCyl p.1 (seqD p.2) ⊆ U},
        doublyBallCyl p.1.1 (seqD p.1.2) := by
      ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
        obtain ⟨r, hr⟩ := exists_half_pow_lt' hε
        let m := max r z.1.rootDist; obtain ⟨n, hzn⟩ := hcov m z (le_max_right _ _)
        refine Set.mem_iUnion.mpr ⟨⟨(m, n), fun y hy ↦ hball ?_⟩, hzn⟩
        rw [Metric.mem_ball, dist_eq_doublyLocalDist]
        have hzn' : (seqD n).1.AgreesUpTo z.1 m := hzn
        rw [doublyBallCyl_eq_closedBall (agreesUpTo_rootDist_eq' hzn').2,
          Metric.mem_closedBall, dist_eq_doublyLocalDist] at hzn hy
        exact ((doublyLocalDist_ultrametric y.1 (seqD n).1 z.1).trans
          (max_le hy (doublyLocalDist_comm z.1 (seqD n).1 ▸ hzn))).trans_lt
          ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt hr)
      · obtain ⟨⟨_, hsub⟩, hmem⟩ := Set.mem_iUnion.mp hz; exact hsub hmem
    rw [hU_eq]
    exact MeasurableSet.iUnion fun p ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨p.1.1, seqD p.1.2, rfl⟩
  · rintro _ ⟨m, w, rfl⟩; exact (isClopen_doublyBallCyl m w).isOpen.measurableSet

private lemma isLocalObservable_vertexDoublySum_cyl {k M m : ℕ}
    {A : Set DoublyLocallyFiniteRootedClass}
    (hA : ∀ z₁ z₂, z₁.1.rootDist = z₂.1.rootDist →
      (z₁.1.rootDist ≤ m → z₁.1.AgreesUpTo z₂.1 m) → (z₁ ∈ A ↔ z₂ ∈ A)) :
    IsLocalObservable (2 * k + m)
      (fun c ↦ c.vertexDoublySum (truncBall k M (A.indicator 1))) ∧
    IsLocalObservable (2 * k + m)
      (fun c ↦ c.vertexDoublySum (truncBall k M (A.indicator 1) ∘
        DoublyLocallyFiniteRootedClass.rootSwap)) := by
  have hmain : ∀ (sw : Bool), IsLocalObservable (2 * k + m) (fun c ↦
      c.vertexDoublySum (fun z ↦ truncBall k M (A.indicator 1)
        (if sw then DoublyLocallyFiniteRootedClass.rootSwap z else z))) := by
    intro sw c₁ c₂ hball
    rcases c₁ with ⟨rc₁, hrc₁⟩; rcases c₂ with ⟨rc₂, hrc₂⟩
    obtain ⟨g₁, rfl⟩ := RootedCountableClass.exists_rep rc₁
    obtain ⟨g₂, rfl⟩ := RootedCountableClass.exists_rep rc₂
    have hg₁ := (RootedCountableClass.isLocallyFinite_mk g₁).mp hrc₁
    have hg₂ := (RootedCountableClass.isLocallyFinite_mk g₂).mp hrc₂
    have hball' := hball
    rw [RootedCountableClass.ballClass_mk, RootedCountableClass.ballClass_mk,
      RootedCountableClass.mk_eq_iff] at hball'
    obtain ⟨e₀⟩ := hball'; let R := 2 * k + m
    let e := ((g₁.closedBallPointedIso R).symm.trans e₀).trans (g₂.closedBallPointedIso R)
    have hdist_le : ∀ {ga gb : RootedCountableGraph}
        (f : PointedIso (ga.graph.closedBallGraph ga.root R) (ga.graph.closedBallRoot ga.root R)
          (gb.graph.closedBallGraph gb.root R) (gb.graph.closedBallRoot gb.root R))
        {x : ga.verts} (hx : x ∈ ga.graph.closedBallSet ga.root k),
        (f ⟨x, closedBallSet_mono _ _ (by omega) hx⟩).1 ∈ gb.graph.closedBallSet gb.root k ∧
        ga.graph.dist ga.root x =
          gb.graph.dist gb.root (f ⟨x, closedBallSet_mono _ _ (by omega) hx⟩).1 := by
      intro ga gb f x hx
      have hde := f.toIso.dist_eq (u := ga.graph.closedBallRoot ga.root R)
        (v := ⟨x, closedBallSet_mono _ _ (by omega) hx⟩)
      rw [PointedIso.coe_toIso, f.map_root] at hde
      simp only [SimpleGraph.dist, edist_closedBallGraph_root] at hde
      have hde' : gb.graph.dist gb.root (f ⟨x, closedBallSet_mono _ _ (by omega) hx⟩).1 =
          ga.graph.dist ga.root x := by simpa [SimpleGraph.dist] using hde
      exact ⟨(mem_ball_iff_dist' gb.connected gb.root _ k).mpr
        (hde' ▸ (mem_ball_iff_dist' ga.connected ga.root x k).mp hx), hde'.symm⟩
    let hfin₁ := hg₁.finite_closedBallSet g₁.root k
    let hfin₂ := hg₂.finite_closedBallSet g₂.root k
    let B₁ := hfin₁.toFinset; let B₂ := hfin₂.toFinset
    let φ : B₁ ≃ B₂ := Equiv.mk
      (fun u ↦ ⟨(e ⟨u.1, closedBallSet_mono _ _ (by omega) (hfin₁.mem_toFinset.mp u.2)⟩).1,
        hfin₂.mem_toFinset.mpr (hdist_le e (hfin₁.mem_toFinset.mp u.2)).1⟩)
      (fun v ↦ ⟨(e.symm ⟨v.1, closedBallSet_mono _ _ (by omega) (hfin₂.mem_toFinset.mp v.2)⟩).1,
        hfin₁.mem_toFinset.mpr (hdist_le e.symm (hfin₂.mem_toFinset.mp v.2)).1⟩)
      (fun u ↦ Subtype.ext <| by
        have h1 : (⟨(e ⟨u.1, closedBallSet_mono _ _ (by omega) (hfin₁.mem_toFinset.mp u.2)⟩).1,
            closedBallSet_mono _ _ (by omega)
              (hdist_le e (hfin₁.mem_toFinset.mp u.2)).1⟩ :
            g₂.graph.closedBallSet g₂.root R) =
          e ⟨u.1, closedBallSet_mono _ _ (by omega) (hfin₁.mem_toFinset.mp u.2)⟩ :=
          Subtype.ext rfl
        exact (congrArg (fun p ↦ (e.symm p).1) h1).trans
          (congrArg Subtype.val (e.symm_apply_apply _)))
      (fun v ↦ Subtype.ext <| by
        have h1 : (⟨(e.symm ⟨v.1, closedBallSet_mono _ _ (by omega)
              (hfin₂.mem_toFinset.mp v.2)⟩).1,
            closedBallSet_mono _ _ (by omega)
              (hdist_le e.symm (hfin₂.mem_toFinset.mp v.2)).1⟩ :
            g₁.graph.closedBallSet g₁.root R) =
          e.symm ⟨v.1, closedBallSet_mono _ _ (by omega) (hfin₂.mem_toFinset.mp v.2)⟩ :=
          Subtype.ext rfl
        exact (congrArg (fun p ↦ (e p).1) h1).trans
          (congrArg Subtype.val (e.apply_symm_apply _)))
    dsimp only
    rw [LocallyFiniteRootedClass.vertexDoublySum_mk _ g₁ hg₁,
      LocallyFiniteRootedClass.vertexDoublySum_mk _ g₂ hg₂,
      tsum_eq_sum fun x hx ↦ by
        rw [hfin₁.mem_toFinset, mem_ball_iff_dist' g₁.connected] at hx
        cases sw
        · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [truncBall]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx
        · simp only [↓reduceIte]; dsimp only [truncBall]
          rw [DoublyLocallyFiniteRootedClass.rootDist_rootSwap]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx,
      tsum_eq_sum fun y hy ↦ by
        rw [hfin₂.mem_toFinset, mem_ball_iff_dist' g₂.connected] at hy
        cases sw
        · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [truncBall]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hy
        · simp only [↓reduceIte]; dsimp only [truncBall]
          rw [DoublyLocallyFiniteRootedClass.rootDist_rootSwap]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hy,
      ← Finset.sum_coe_sort B₁, ← Finset.sum_coe_sort B₂, ← φ.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdist1 : g₁.graph.dist g₁.root u.1 ≤ k :=
      (mem_ball_iff_dist' g₁.connected g₁.root u.1 k).mp (hfin₁.mem_toFinset.mp u.2)
    have hdist2 : g₂.graph.dist g₂.root (φ u).1 ≤ k :=
      (mem_ball_iff_dist' g₂.connected g₂.root (φ u).1 k).mp (hfin₂.mem_toFinset.mp (φ u).2)
    have hdeq : g₁.graph.dist g₁.root u.1 = g₂.graph.dist g₂.root (φ u).1 :=
      (hdist_le e (hfin₁.mem_toFinset.mp u.2)).2
    let z₁ := DoublyLocallyFiniteRootedClass.mkOfRooted g₁ hg₁ u.1
    let z₂ := DoublyLocallyFiniteRootedClass.mkOfRooted g₂ hg₂ (φ u).1
    have hfst : z₁.fstRoot.ballCard k = z₂.fstRoot.ballCard k := by
      simp only [z₁, z₂, DoublyLocallyFiniteRootedClass.fstRoot_mkOfRooted]
      exact LocallyFiniteRootedClass.ballCard_eq_of_ballClass_eq
        (RootedCountableClass.ballClass_eq_of_le (by omega) hball)
    let e_sub : DoublyPointedIso (g₁.graph.closedBallGraph g₁.root R)
        (g₁.graph.closedBallRoot g₁.root R) ⟨u.1, closedBallSet_mono _ _ (by omega)
          (hfin₁.mem_toFinset.mp u.2)⟩
        (g₂.graph.closedBallGraph g₂.root R) (g₂.graph.closedBallRoot g₂.root R)
        ⟨(φ u).1, closedBallSet_mono _ _ (by omega) (hfin₂.mem_toFinset.mp (φ u).2)⟩ :=
      ⟨e.toIso, e.map_root, Subtype.ext rfl⟩
    have hsnd : z₁.sndRoot.ballCard k = z₂.sndRoot.ballCard k := by
      refine LocallyFiniteRootedClass.ballCard_eq_of_ballClass_eq ?_
      simp only [z₁, z₂, DoublyLocallyFiniteRootedClass.sndRoot_mkOfRooted,
        RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff]
      have hru₁ : g₁.root ∈ g₁.graph.closedBallSet u.1 k :=
        (mem_ball_iff_dist' g₁.connected u.1 g₁.root k).mpr
          (by rw [g₁.graph.dist_comm]; exact hdist1)
      let p := ((closedBallSet_swap_pointedIso g₁.connected g₁.root u.1 (by omega)).symm.trans
        (e_sub.swap.restrictClosedBall k
          ((mem_closedBallGraph_swap_iff g₁.connected g₁.root u.1 (by omega) _ _).mpr
            hru₁)).toPointedIso₁).trans
        (closedBallSet_swap_pointedIso g₂.connected g₂.root (φ u).1 (by omega))
      exact ⟨((RootedCountableGraph.closedBallPointedIso ⟨g₁.toCountableGraph, u.1⟩ k).trans
          p).trans
        (RootedCountableGraph.closedBallPointedIso ⟨g₂.toCountableGraph, (φ u).1⟩ k).symm⟩
    have hmemA : (if sw then DoublyLocallyFiniteRootedClass.rootSwap z₁ else z₁) ∈ A ↔
        (if sw then DoublyLocallyFiniteRootedClass.rootSwap z₂ else z₂) ∈ A := by
      cases sw
      · refine hA z₁ z₂ hdeq fun hle ↦ ?_
        have h1 := (mem_ball_iff_dist' g₁.connected g₁.root u.1 m).mpr hle
        have h2 := (mem_ball_iff_dist' g₂.connected g₂.root (φ u).1 m).mpr (hdeq ▸ hle)
        let d := e_sub.restrictClosedBall m
          (by rw [mem_closedBallSet, edist_closedBallGraph_root]; exact h1)
        let q1 := nestedClosedBallPointedIso g₁.graph g₁.root (show m ≤ R by omega)
        let q2 := nestedClosedBallPointedIso g₂.graph g₂.root (show m ≤ R by omega)
        dsimp [z₁, z₂, DoublyLocallyFiniteRootedClass.mkOfRooted]
        rw [DoublyRootedClass.agreesUpTo_mk_iff]
        refine ⟨h1, h2, ⟨⟨((q1.symm.trans d.toPointedIso₁).trans q2).toIso,
          ((q1.symm.trans d.toPointedIso₁).trans q2).map_root, Subtype.ext ?_⟩⟩⟩
        change (q2 (d (q1.symm ⟨u.1, h1⟩))).1 = (φ u).1
        rw [show q1.symm ⟨u.1, h1⟩ = ⟨⟨u.1, closedBallSet_mono _ _ (by omega)
            (hfin₁.mem_toFinset.mp u.2)⟩, by
            rw [mem_closedBallSet, edist_closedBallGraph_root]; exact h1⟩ from
          Subtype.ext (Subtype.ext rfl)]
        exact congrArg (fun p ↦ p.1.1) d.map_root₂'
      · refine hA (DoublyLocallyFiniteRootedClass.rootSwap z₁)
          (DoublyLocallyFiniteRootedClass.rootSwap z₂)
          (by rw [DoublyLocallyFiniteRootedClass.rootDist_rootSwap,
            DoublyLocallyFiniteRootedClass.rootDist_rootSwap]; exact hdeq)
          fun hle ↦ ?_
        rw [DoublyLocallyFiniteRootedClass.rootDist_rootSwap] at hle
        have hle' : g₁.graph.dist u.1 g₁.root ≤ m := by
          rw [g₁.graph.dist_comm]; exact hle
        have h1 := (mem_ball_iff_dist' g₁.connected u.1 g₁.root m).mpr hle'
        have h2 := (mem_ball_iff_dist' g₂.connected (φ u).1 g₂.root m).mpr
          (by rw [g₂.graph.dist_comm, ← hdeq, g₁.graph.dist_comm]; exact hle')
        have hR1 : g₁.graph.dist g₁.root u.1 + m ≤ R := by omega
        have hR2 : g₂.graph.dist g₂.root (φ u).1 + m ≤ R := by omega
        let p₁ := closedBallSet_swap_pointedIso g₁.connected g₁.root u.1 hR1
        let e_d := e_sub.swap.restrictClosedBall m
          ((mem_closedBallGraph_swap_iff g₁.connected g₁.root u.1 hR1 _ _).mpr h1)
        let p₂ := closedBallSet_swap_pointedIso g₂.connected g₂.root (φ u).1 hR2
        let q := (p₁.symm.trans e_d.toPointedIso₁).trans p₂
        dsimp only [z₁, z₂]
        rw [DoublyLocallyFiniteRootedClass.rootSwap_mkOfRooted,
          DoublyLocallyFiniteRootedClass.rootSwap_mkOfRooted]
        dsimp only [DoublyLocallyFiniteRootedClass.mkOfRooted]
        rw [DoublyRootedClass.agreesUpTo_mk_iff]
        refine ⟨h1, h2, ⟨⟨q.toIso, q.map_root, Subtype.ext ?_⟩⟩⟩
        have hq1 : p₁.symm ⟨g₁.root, h1⟩ = ⟨g₁.graph.closedBallRoot g₁.root R,
            (mem_closedBallGraph_swap_iff g₁.connected g₁.root u.1 hR1 _ _).mpr h1⟩ :=
          Subtype.ext (Subtype.ext rfl)
        exact (congrArg (fun p ↦ (p₂ (e_d p)).1) hq1).trans
          (congrArg (fun p ↦ p.1.1) e_d.map_root₂')
    have hr : z₁.1.rootDist = z₂.1.rootDist := hdeq
    cases sw
    · change truncBall k M (A.indicator 1) z₁ = truncBall k M (A.indicator 1) z₂
      dsimp only [truncBall]; rw [hr, hfst, hsnd]
      split_ifs
      · have hmemA' : z₁ ∈ A ↔ z₂ ∈ A := by simpa using hmemA
        by_cases hz₁ : z₁ ∈ A
        · rw [Set.indicator_of_mem hz₁, Set.indicator_of_mem (hmemA'.mp hz₁)]; rfl
        · rw [Set.indicator_of_notMem hz₁, Set.indicator_of_notMem (mt hmemA'.mpr hz₁)]
      · rfl
    · change truncBall k M (A.indicator 1) z₁.rootSwap =
        truncBall k M (A.indicator 1) z₂.rootSwap
      dsimp only [truncBall]
      have h1 : (DoublyLocallyFiniteRootedClass.rootSwap z₁).fstRoot = z₁.sndRoot :=
        (congrFun DoublyLocallyFiniteRootedClass.sndRoot_eq_fstRoot_comp_rootSwap z₁).symm
      have h2 : (DoublyLocallyFiniteRootedClass.rootSwap z₂).fstRoot = z₂.sndRoot :=
        (congrFun DoublyLocallyFiniteRootedClass.sndRoot_eq_fstRoot_comp_rootSwap z₂).symm
      have h3 : (DoublyLocallyFiniteRootedClass.rootSwap z₁).sndRoot = z₁.fstRoot := by
        rw [DoublyLocallyFiniteRootedClass.sndRoot_eq_fstRoot_comp_rootSwap, Function.comp_apply,
          DoublyLocallyFiniteRootedClass.rootSwap_involutive]
      have h4 : (DoublyLocallyFiniteRootedClass.rootSwap z₂).sndRoot = z₂.fstRoot := by
        rw [DoublyLocallyFiniteRootedClass.sndRoot_eq_fstRoot_comp_rootSwap, Function.comp_apply,
          DoublyLocallyFiniteRootedClass.rootSwap_involutive]
      rw [DoublyLocallyFiniteRootedClass.rootDist_rootSwap,
        DoublyLocallyFiniteRootedClass.rootDist_rootSwap, hr, h1, h2, h3, h4, hfst, hsnd]
      split_ifs
      · have hmemA' : z₁.rootSwap ∈ A ↔ z₂.rootSwap ∈ A := by simpa using hmemA
        by_cases hz₁ : z₁.rootSwap ∈ A
        · rw [Set.indicator_of_mem hz₁, Set.indicator_of_mem (hmemA'.mp hz₁)]; rfl
        · rw [Set.indicator_of_notMem hz₁, Set.indicator_of_notMem (mt hmemA'.mpr hz₁)]
      · rfl
  exact ⟨by simpa using hmain false, by simpa [Function.comp_def] using hmain true⟩

private lemma cyl_agrees_prop (m : ℕ) (w : DoublyLocallyFiniteRootedClass) :
    ∀ z₁ z₂, z₁.1.rootDist = z₂.1.rootDist →
      (z₁.1.rootDist ≤ m → z₁.1.AgreesUpTo z₂.1 m) →
      (z₁ ∈ doublyBallCyl m w ↔ z₂ ∈ doublyBallCyl m w) := fun z₁ z₂ hr ha ↦ by
  simp only [doublyBallCyl, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ agreesUpTo_trans' h (ha ((agreesUpTo_rootDist_eq' h).1 ▸
      (agreesUpTo_rootDist_eq' h).2)),
    fun h ↦ agreesUpTo_trans' h (agreesUpTo_symm' (ha (hr ▸ ((agreesUpTo_rootDist_eq' h).1 ▸
      (agreesUpTo_rootDist_eq' h).2))))⟩

private lemma indicator_iUnion_one_eq_tsum {α : Type*} (g : ℕ → Set α)
    (hdisj : Pairwise (Function.onFun Disjoint g)) (z : α) :
    (⋃ i, g i).indicator (1 : α → ℝ≥0∞) z = ∑' i, (g i).indicator (1 : α → ℝ≥0∞) z := by
  by_cases hz : z ∈ ⋃ i, g i
  · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hz
    rw [Set.indicator_of_mem hz, tsum_eq_single i₀]
    · simp [hi₀]
    · intro j hj; have hdj := Set.disjoint_left.mp (hdisj hj)
      simp [show z ∉ g j from fun h ↦ hdj h hi₀]
  · rw [Set.indicator_of_notMem hz, eq_comm, tsum_eq_zero_iff]
    intro i; simp [show z ∉ g i from fun h ↦ hz (Set.mem_iUnion.mpr ⟨i, h⟩)]

private lemma measurable_truncBall_indicator (k M : ℕ)
    {s : Set DoublyLocallyFiniteRootedClass} (hs : MeasurableSet s) :
    Measurable (fun c : LocallyFiniteRootedClass ↦
      c.vertexDoublySum (truncBall k M (s.indicator 1))) := by
  have huniv := (isLocalObservable_vertexDoublySum_cyl (k := k) (M := M) (m := 0)
    (A := Set.univ) fun _ _ _ _ ↦ Iff.rfl).1
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ ↦ Measurable (fun c : LocallyFiniteRootedClass ↦
      c.vertexDoublySum (truncBall k M (t.indicator 1))))
    doublyCyl_generates_borel isPiSystem_doublyCylSystem ?_ ?_ ?_ ?_ s hs
  · have h0 : truncBall k M ((∅ : Set DoublyLocallyFiniteRootedClass).indicator 1) = 0 := by
      ext z; simp [truncBall]
    rw [h0]; simp_rw [vertexDoublySum_zero]; exact measurable_const
  · rintro _ ⟨m, w, rfl⟩
    exact (isLocalObservable_vertexDoublySum_cyl (cyl_agrees_prop m w)).1.measurable
  · intro t _ ih
    have hsub : (fun c : LocallyFiniteRootedClass ↦
        c.vertexDoublySum (truncBall k M (tᶜ.indicator 1))) =
        fun c ↦ c.vertexDoublySum (truncBall k M ((Set.univ : Set _).indicator 1)) -
          c.vertexDoublySum (truncBall k M (t.indicator 1)) := funext fun c ↦ by
      refine ENNReal.eq_sub_of_add_eq (vertexDoublySum_truncBall_le k M
        (fun z ↦ by by_cases hz : z ∈ t <;> simp [hz]) c |>.trans_lt (by simp) |>.ne) ?_
      rw [← vertexDoublySum_add]; congr 1; ext z; dsimp [truncBall]
      split_ifs with hc <;> [by_cases hz : z ∈ t <;> simp [hz]; simp]
    exact hsub ▸ huniv.measurable.sub ih
  · intro f hdisj _ ih
    have hsum : (fun c : LocallyFiniteRootedClass ↦
        c.vertexDoublySum (truncBall k M ((⋃ i, f i).indicator 1))) =
        fun c ↦ ∑' i : ℕ, c.vertexDoublySum (truncBall k M ((f i).indicator 1)) := funext fun c ↦ by
      rw [← vertexDoublySum_tsum]; congr 1; ext z; dsimp [truncBall]
      split_ifs <;> [exact indicator_iUnion_one_eq_tsum f hdisj z; simp]
    exact hsum ▸ Measurable.tsum ih

private lemma truncBall_eq_iSup (f : DoublyLocallyFiniteRootedClass → ℝ≥0∞)
    (z : DoublyLocallyFiniteRootedClass) :
    f z = ⨆ k : ℕ, ⨆ M : ℕ, truncBall k M f z := by
  let k₀ := z.1.rootDist
  let M₀ := max (z.fstRoot.ballCard k₀) (z.sndRoot.ballCard k₀)
  refine le_antisymm
    (le_iSup_of_le k₀ (le_iSup_of_le M₀ (by
      dsimp [truncBall]; split_ifs with h
      · exact le_rfl
      · exact absurd ⟨le_rfl, le_max_left _ _, le_max_right _ _⟩ h)))
    (iSup_le fun k ↦ iSup_le fun M ↦ by
      dsimp [truncBall]; split_ifs <;> [exact le_rfl; exact zero_le])

private lemma truncBall_mono_M (k : ℕ) (f : DoublyLocallyFiniteRootedClass → ℝ≥0∞) :
    Monotone (fun M : ℕ ↦ truncBall k M f) := fun _ _ hM z ↦ by
  dsimp [truncBall]; split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.1.trans hM, h1.2.2.trans hM⟩ h2
  · exact zero_le
  · exact zero_le

private lemma truncBall_iSup_M (k : ℕ) (f : DoublyLocallyFiniteRootedClass → ℝ≥0∞)
    (z : DoublyLocallyFiniteRootedClass) :
    (⨆ M : ℕ, truncBall k M f z) = if z.1.rootDist ≤ k then f z else 0 := by
  refine le_antisymm (iSup_le fun M ↦ by
      dsimp [truncBall]; split_ifs with h1 h2 <;>
        first | exact le_rfl | exact absurd h1.1 h2 | exact zero_le) ?_
  split_ifs with hk
  · refine le_iSup_of_le (max (z.fstRoot.ballCard k) (z.sndRoot.ballCard k)) ?_
    dsimp [truncBall]; split_ifs with h
    · exact le_rfl
    · exact absurd ⟨hk, le_max_left _ _, le_max_right _ _⟩ h
  · exact zero_le

private lemma truncBall_mono_k (f : DoublyLocallyFiniteRootedClass → ℝ≥0∞) :
    Monotone (fun k z ↦ ⨆ M : ℕ, truncBall k M f z) := fun _ _ hk z ↦ by
  dsimp only
  rw [truncBall_iSup_M, truncBall_iSup_M]; split_ifs <;> [exact le_rfl; omega; exact zero_le; rfl]

/-- Every measurable doubly-rooted kernel `f : DoublyLocallyFiniteRootedClass → ℝ≥0∞` has a
measurable vertex sum `c ↦ c.vertexDoublySum f` on `LocallyFiniteRootedClass`. -/
theorem measurable_vertexDoublySum {f : DoublyLocallyFiniteRootedClass → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun c : LocallyFiniteRootedClass ↦ c.vertexDoublySum f) := by
  refine Measurable.ennreal_induction
    (motive := fun f ↦ Measurable (fun c : LocallyFiniteRootedClass ↦ c.vertexDoublySum f))
    ?_ ?_ ?_ hf
  · intro a s hs
    have hfun : (fun c : LocallyFiniteRootedClass ↦
        c.vertexDoublySum (s.indicator fun _ ↦ a)) =
        fun c ↦ a * ⨆ k : ℕ, ⨆ M : ℕ, c.vertexDoublySum (truncBall k M (s.indicator 1)) :=
      funext fun c ↦ by
        rw [show (s.indicator fun _ ↦ a) =
              fun z ↦ a * ⨆ k : ℕ, ⨆ M : ℕ, truncBall k M (s.indicator 1) z from
            funext fun z ↦ by
              rw [← truncBall_eq_iSup (s.indicator 1) z]
              by_cases hz : z ∈ s <;> simp [hz],
          vertexDoublySum_const_mul, vertexDoublySum_iSup_of_monotone (truncBall_mono_k _)]
        congr 1; exact iSup_congr fun k ↦ vertexDoublySum_iSup_of_monotone (truncBall_mono_M k _) c
    exact hfun ▸ measurable_const.mul (Measurable.iSup fun k ↦ Measurable.iSup fun M ↦
      measurable_truncBall_indicator k M hs)
  · intro f g _ _ _ hf_m hg_m
    exact (funext fun c ↦ vertexDoublySum_add f g c :
      (fun c : LocallyFiniteRootedClass ↦ c.vertexDoublySum (f + g)) =
        fun c ↦ c.vertexDoublySum f + c.vertexDoublySum g) ▸ hf_m.add hg_m
  · intro F _ hmono ih
    exact (funext fun c ↦ vertexDoublySum_iSup_of_monotone hmono c :
      (fun c : LocallyFiniteRootedClass ↦ c.vertexDoublySum (fun z ↦ ⨆ n, F n z)) =
        fun c ↦ ⨆ n, c.vertexDoublySum (F n)) ▸ Measurable.iSup ih

private noncomputable def truncSwapMeasure (μ : Measure LocallyFiniteRootedClass) (k M : ℕ)
    (sw : Bool) : Measure DoublyLocallyFiniteRootedClass :=
  let ker (t : Set DoublyLocallyFiniteRootedClass) : DoublyLocallyFiniteRootedClass → ℝ≥0∞ :=
    if sw then truncBall k M (t.indicator 1) ∘ DoublyLocallyFiniteRootedClass.rootSwap
    else truncBall k M (t.indicator 1)
  Measure.ofMeasurable
    (fun t _ ↦ ∫⁻ c, c.vertexDoublySum (ker t) ∂μ)
    (by
      have h0 : ker ∅ = 0 := by ext z; cases sw <;> simp [ker, truncBall]
      simp [h0, vertexDoublySum_zero])
    (fun g hg hdisj ↦ by
      have hsum : (fun c : LocallyFiniteRootedClass ↦ c.vertexDoublySum (ker (⋃ i, g i))) =
          fun c ↦ ∑' i, c.vertexDoublySum (ker (g i)) := funext fun c ↦ by
        rw [← vertexDoublySum_tsum]; congr 1; ext z; cases sw <;> dsimp [ker, truncBall] <;>
          split_ifs <;> [exact indicator_iUnion_one_eq_tsum g hdisj _; simp;
            exact indicator_iUnion_one_eq_tsum g hdisj _; simp]
      rw [hsum, lintegral_tsum fun i ↦ (measurable_vertexDoublySum (by
        cases sw
        · exact measurable_truncBall (measurable_const.indicator (hg i))
        · exact (measurable_truncBall (measurable_const.indicator (hg i))).comp
            measurable_rootSwap)).aemeasurable])

/-- **[Bor16, Lemma 2.1]**: Any weak limit `μ` of unimodular probability measures on
`LocallyFiniteRootedClass` is unimodular. -/
theorem isUnimodular_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → ProbabilityMeasure LocallyFiniteRootedClass}
    {μ : ProbabilityMeasure LocallyFiniteRootedClass}
    (hμs : ∀ n, IsUnimodular (μs n : Measure LocallyFiniteRootedClass))
    (hlim : Tendsto μs l (nhds μ)) :
    IsUnimodular (μ : Measure LocallyFiniteRootedClass) := by
  refine ⟨inferInstance, fun f hf ↦ ?_⟩
  have htrunc_eq : ∀ k M (B : Set DoublyLocallyFiniteRootedClass) (m : ℕ),
      (∀ z₁ z₂, z₁.1.rootDist = z₂.1.rootDist →
        (z₁.1.rootDist ≤ m → z₁.1.AgreesUpTo z₂.1 m) → (z₁ ∈ B ↔ z₂ ∈ B)) →
      MeasurableSet B →
      ∫⁻ c, c.vertexDoublySum (truncBall k M (B.indicator 1))
        ∂(μ : Measure LocallyFiniteRootedClass) =
      ∫⁻ c, c.vertexDoublySum (truncBall k M (B.indicator 1) ∘
        DoublyLocallyFiniteRootedClass.rootSwap) ∂(μ : Measure LocallyFiniteRootedClass) := by
    intro k M B m hB hBm
    have hloc := isLocalObservable_vertexDoublySum_cyl (k := k) (M := M) hB
    let φ (sw : Bool) (c : LocallyFiniteRootedClass) : ℝ :=
      (c.vertexDoublySum (if sw then truncBall k M (B.indicator 1) ∘
        DoublyLocallyFiniteRootedClass.rootSwap else truncBall k M (B.indicator 1))).toReal
    have hbd : ∀ sw c, ‖φ sw c‖ ≤ M := fun sw c ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      refine ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) ?_
      cases sw
      · simpa [φ] using vertexDoublySum_truncBall_le k M
          (fun z ↦ by by_cases hz : z ∈ B <;> simp [hz]) c
      · simpa [φ, ← truncBall_comp_rootSwap] using vertexDoublySum_truncBall_le k M
          (fun z ↦ by by_cases hz : z.rootSwap ∈ B <;> simp [hz]) c
    have hlt_top : ∀ (sw : Bool) (c : LocallyFiniteRootedClass), c.vertexDoublySum
        (if sw then truncBall k M (B.indicator 1) ∘ DoublyLocallyFiniteRootedClass.rootSwap
         else truncBall k M (B.indicator 1)) < ∞ := by
      intro sw c; cases sw
      · exact (vertexDoublySum_truncBall_le k M (fun z ↦ by by_cases hz : z ∈ B <;> simp [hz])
          c).trans_lt (ENNReal.natCast_lt_top M)
      · simp only [↓reduceIte]; rw [← truncBall_comp_rootSwap]
        exact (vertexDoublySum_truncBall_le k M
          (fun z ↦ by by_cases hz : z.rootSwap ∈ B <;> simp [hz]) c).trans_lt
          (ENNReal.natCast_lt_top M)
    have hcont : ∀ sw, Continuous (φ sw) := fun sw ↦
      ENNReal.continuousOn_toReal.comp_continuous
        (by cases sw <;> [exact hloc.1.continuous; exact hloc.2.continuous])
        fun c ↦ (hlt_top sw c).ne
    have hto : ∀ sw (ν : ProbabilityMeasure LocallyFiniteRootedClass),
        ∫⁻ c, c.vertexDoublySum (if sw then truncBall k M (B.indicator 1) ∘
          DoublyLocallyFiniteRootedClass.rootSwap else truncBall k M (B.indicator 1))
          ∂(ν : Measure LocallyFiniteRootedClass) =
        ENNReal.ofReal (∫ c, φ sw c ∂(ν : Measure LocallyFiniteRootedClass)) := fun sw ν ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound
          (hcont sw).measurable.aestronglyMeasurable M (Eventually.of_forall (hbd sw)))
          (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      exact lintegral_congr fun c ↦ (ENNReal.ofReal_toReal (hlt_top sw c).ne).symm
    have hL := hto false μ; have hR := hto true μ
    simp only [Bool.false_eq_true, ↓reduceIte] at hL hR; rw [hL, hR]
    have ht : ∀ sw, Tendsto (fun n ↦ ENNReal.ofReal (∫ c, φ sw c
        ∂(μs n : Measure LocallyFiniteRootedClass))) l
        (𝓝 (ENNReal.ofReal (∫ c, φ sw c ∂(μ : Measure LocallyFiniteRootedClass)))) := fun sw ↦
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
          (BoundedContinuousFunction.ofNormedAddCommGroup (φ sw) (hcont sw) M (hbd sw)))
    exact tendsto_nhds_unique (ht false) ((ht true).congr fun n ↦ by
      have hnL := hto false (μs n); have hnR := hto true (μs n)
      simp only [Bool.false_eq_true, ↓reduceIte] at hnL hnR
      rw [← hnL, ← hnR]
      exact ((hμs n).2 _ (measurable_truncBall (measurable_const.indicator hBm))).symm)
  have hset_trunc : ∀ k M (s : Set DoublyLocallyFiniteRootedClass), MeasurableSet s →
      ∫⁻ c, c.vertexDoublySum (truncBall k M (s.indicator 1))
        ∂(μ : Measure LocallyFiniteRootedClass) =
      ∫⁻ c, c.vertexDoublySum (truncBall k M (s.indicator 1) ∘
        DoublyLocallyFiniteRootedClass.rootSwap) ∂(μ : Measure LocallyFiniteRootedClass) := by
    intro k M s hs
    let ν₁ := truncSwapMeasure (μ : Measure LocallyFiniteRootedClass) k M false
    let ν₂ := truncSwapMeasure (μ : Measure LocallyFiniteRootedClass) k M true
    have _ : IsFiniteMeasure ν₁ := ⟨by
      dsimp only [ν₁, truncSwapMeasure]
      rw [Measure.ofMeasurable_apply Set.univ MeasurableSet.univ]
      simp only [Bool.false_eq_true, ↓reduceIte]
      calc ∫⁻ c, c.vertexDoublySum (truncBall k M ((Set.univ : Set _).indicator 1))
            ∂(μ : Measure LocallyFiniteRootedClass)
          ≤ ∫⁻ _c : LocallyFiniteRootedClass, (M : ℝ≥0∞)
              ∂(μ : Measure LocallyFiniteRootedClass) :=
            lintegral_mono fun c ↦ vertexDoublySum_truncBall_le k M (fun _ ↦ by simp) c
        _ < ∞ := by simp⟩
    have heq : ν₁ = ν₂ := ext_of_generate_finite doublyCylSystem doublyCyl_generates_borel
      isPiSystem_doublyCylSystem
      (by
        rintro _ ⟨m, w, rfl⟩
        have hm := (isClopen_doublyBallCyl m w).isOpen.measurableSet
        dsimp only [ν₁, ν₂, truncSwapMeasure]
        rw [Measure.ofMeasurable_apply _ hm, Measure.ofMeasurable_apply _ hm]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact htrunc_eq k M (doublyBallCyl m w) m (cyl_agrees_prop m w) hm)
      (by
        dsimp only [ν₁, ν₂, truncSwapMeasure]
        rw [Measure.ofMeasurable_apply _ MeasurableSet.univ,
          Measure.ofMeasurable_apply _ MeasurableSet.univ]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact htrunc_eq k M Set.univ 0 (fun _ _ _ _ ↦ Iff.rfl) MeasurableSet.univ)
    simpa [ν₁, ν₂, truncSwapMeasure, Measure.ofMeasurable_apply s hs] using
      congrFun (congrArg DFunLike.coe heq) s
  have hset : ∀ (s : Set DoublyLocallyFiniteRootedClass), MeasurableSet s →
      ∫⁻ c, c.vertexDoublySum (s.indicator 1) ∂(μ : Measure LocallyFiniteRootedClass) =
      ∫⁻ c, c.vertexDoublySum (s.indicator 1 ∘ DoublyLocallyFiniteRootedClass.rootSwap)
        ∂(μ : Measure LocallyFiniteRootedClass) := by
    intro s hs
    have hM : ∀ k,
        ∫⁻ c, c.vertexDoublySum (fun z ↦ ⨆ M : ℕ, truncBall k M (s.indicator 1) z)
          ∂(μ : Measure LocallyFiniteRootedClass) =
        ∫⁻ c, c.vertexDoublySum (fun z ↦ ⨆ M : ℕ, truncBall k M (s.indicator 1)
          (DoublyLocallyFiniteRootedClass.rootSwap z)) ∂(μ : Measure LocallyFiniteRootedClass) := by
      intro k
      rw [show (fun c : LocallyFiniteRootedClass ↦
            c.vertexDoublySum (fun z ↦ ⨆ M : ℕ, truncBall k M (s.indicator 1) z)) =
          fun c ↦ ⨆ M : ℕ, c.vertexDoublySum (truncBall k M (s.indicator 1)) from
        funext fun c ↦ vertexDoublySum_iSup_of_monotone (truncBall_mono_M k _) c]
      rw [show (fun c : LocallyFiniteRootedClass ↦
            c.vertexDoublySum (fun z ↦ ⨆ M : ℕ, truncBall k M (s.indicator 1)
              (DoublyLocallyFiniteRootedClass.rootSwap z))) =
          fun c ↦ ⨆ M : ℕ, c.vertexDoublySum (truncBall k M (s.indicator 1) ∘
            DoublyLocallyFiniteRootedClass.rootSwap) from
        funext fun c ↦ vertexDoublySum_iSup_of_monotone
          (F := fun M z ↦ truncBall k M (s.indicator 1)
            (DoublyLocallyFiniteRootedClass.rootSwap z))
          (fun _ _ hM z ↦ truncBall_mono_M k _ hM _) c]
      rw [lintegral_iSup (fun M ↦ measurable_truncBall_indicator k M hs)
          (fun _ _ hM c ↦ vertexDoublySum_mono (fun z ↦ truncBall_mono_M k _ hM z) c)]
      rw [lintegral_iSup (fun M ↦ measurable_vertexDoublySum
          ((measurable_truncBall (show Measurable
            (s.indicator (1 : DoublyLocallyFiniteRootedClass → ℝ≥0∞)) from
              measurable_const.indicator hs)).comp measurable_rootSwap))
          (fun _ _ hM c ↦ vertexDoublySum_mono (fun z ↦ truncBall_mono_M k _ hM _) c)]
      exact iSup_congr fun M ↦ hset_trunc k M s hs
    have h1 : (fun c : LocallyFiniteRootedClass ↦ c.vertexDoublySum (s.indicator 1)) =
        fun c ↦ ⨆ k : ℕ, c.vertexDoublySum (fun z ↦ ⨆ M : ℕ, truncBall k M (s.indicator 1) z) :=
      funext fun c ↦ by
        rw [← vertexDoublySum_iSup_of_monotone (truncBall_mono_k _)]
        congr 1; ext z; exact truncBall_eq_iSup (s.indicator 1) z
    have h2 : (fun c : LocallyFiniteRootedClass ↦
        c.vertexDoublySum (s.indicator 1 ∘ DoublyLocallyFiniteRootedClass.rootSwap)) =
        fun c ↦ ⨆ k : ℕ, c.vertexDoublySum (fun z ↦ ⨆ M : ℕ,
          truncBall k M (s.indicator 1) (DoublyLocallyFiniteRootedClass.rootSwap z)) :=
      funext fun c ↦ by
        rw [← vertexDoublySum_iSup_of_monotone
          (F := fun k z ↦ ⨆ M : ℕ, truncBall k M (s.indicator 1)
            (DoublyLocallyFiniteRootedClass.rootSwap z))
          (fun _ _ hk z ↦ truncBall_mono_k _ hk _)]
        congr 1; ext z
        exact truncBall_eq_iSup (s.indicator 1) (DoublyLocallyFiniteRootedClass.rootSwap z)
    rw [h1, h2]
    rw [lintegral_iSup
        (f := fun k c ↦ c.vertexDoublySum (fun z ↦ ⨆ M : ℕ, truncBall k M (s.indicator 1) z))
        (fun k ↦ measurable_vertexDoublySum (by
          rw [show (fun z ↦ ⨆ M, truncBall k M (s.indicator 1) z) =
              fun z ↦ if z.1.rootDist ≤ k then s.indicator 1 z else 0 from
            funext fun z ↦ truncBall_iSup_M k _ z]
          exact Measurable.ite (measurableSet_le measurable_rootDist measurable_const)
            (measurable_const.indicator hs) measurable_const))
        (fun _ _ hk c ↦ vertexDoublySum_mono (fun z ↦ truncBall_mono_k _ hk z) c)]
    rw [lintegral_iSup
        (f := fun k c ↦ c.vertexDoublySum (fun z ↦ ⨆ M : ℕ,
          truncBall k M (s.indicator 1) (DoublyLocallyFiniteRootedClass.rootSwap z)))
        (fun k ↦ measurable_vertexDoublySum (by
          rw [show (fun z ↦ ⨆ M, truncBall k M (s.indicator 1)
                (DoublyLocallyFiniteRootedClass.rootSwap z)) =
              (fun z ↦ if z.1.rootDist ≤ k then s.indicator 1 z else 0) ∘
                DoublyLocallyFiniteRootedClass.rootSwap from
            funext fun z ↦ truncBall_iSup_M k _ (DoublyLocallyFiniteRootedClass.rootSwap z)]
          exact (Measurable.ite (measurableSet_le measurable_rootDist measurable_const)
            (measurable_const.indicator hs) measurable_const).comp measurable_rootSwap))
        (fun _ _ hk c ↦ vertexDoublySum_mono (fun z ↦ truncBall_mono_k _ hk _) c)]
    exact iSup_congr hM
  refine Measurable.ennreal_induction (motive := fun g ↦
    ∫⁻ c, c.vertexDoublySum g ∂(μ : Measure LocallyFiniteRootedClass) =
    ∫⁻ c, c.vertexDoublySum (g ∘ DoublyLocallyFiniteRootedClass.rootSwap)
      ∂(μ : Measure LocallyFiniteRootedClass)) ?_ ?_ ?_ hf
  · intro a s hs
    have hL : (fun c : LocallyFiniteRootedClass ↦ c.vertexDoublySum (s.indicator fun _ ↦ a)) =
        fun c ↦ a * c.vertexDoublySum (s.indicator 1) := funext fun c ↦ by
      rw [← vertexDoublySum_const_mul]; congr 1; ext z; by_cases hz : z ∈ s <;> simp [hz]
    have hR : (fun c : LocallyFiniteRootedClass ↦
        c.vertexDoublySum ((s.indicator fun _ ↦ a) ∘ DoublyLocallyFiniteRootedClass.rootSwap)) =
        fun c ↦ a * c.vertexDoublySum (s.indicator 1 ∘ DoublyLocallyFiniteRootedClass.rootSwap) :=
      funext fun c ↦ by
        rw [← vertexDoublySum_const_mul]; congr 1; ext z
        by_cases hz : z.rootSwap ∈ s <;> simp [hz]
    rw [hL, hR]
    rw [lintegral_const_mul _ (measurable_vertexDoublySum
      (show Measurable (s.indicator (1 : DoublyLocallyFiniteRootedClass → ℝ≥0∞)) from
        measurable_const.indicator hs))]
    rw [lintegral_const_mul _ (measurable_vertexDoublySum
      ((show Measurable (s.indicator (1 : DoublyLocallyFiniteRootedClass → ℝ≥0∞)) from
        measurable_const.indicator hs).comp measurable_rootSwap))]
    exact congrArg (a * ·) (hset s hs)
  · intro g₁ g₂ _ hg₁ _ ih₁ ih₂
    have hL : (fun c : LocallyFiniteRootedClass ↦ c.vertexDoublySum (g₁ + g₂)) =
        fun c ↦ c.vertexDoublySum g₁ + c.vertexDoublySum g₂ :=
      funext fun c ↦ vertexDoublySum_add g₁ g₂ c
    have hR : (fun c : LocallyFiniteRootedClass ↦
        c.vertexDoublySum ((g₁ + g₂) ∘ DoublyLocallyFiniteRootedClass.rootSwap)) =
        fun c ↦ c.vertexDoublySum (g₁ ∘ DoublyLocallyFiniteRootedClass.rootSwap) +
          c.vertexDoublySum (g₂ ∘ DoublyLocallyFiniteRootedClass.rootSwap) :=
      funext fun c ↦ vertexDoublySum_add _ _ c
    rw [hL, hR, lintegral_add_left (measurable_vertexDoublySum hg₁),
      lintegral_add_left (measurable_vertexDoublySum (hg₁.comp measurable_rootSwap)), ih₁, ih₂]
  · intro F hFm hmono ih
    have hL : (fun c : LocallyFiniteRootedClass ↦ c.vertexDoublySum (fun z ↦ ⨆ n, F n z)) =
        fun c ↦ ⨆ n, c.vertexDoublySum (F n) :=
      funext fun c ↦ vertexDoublySum_iSup_of_monotone hmono c
    have hR : (fun c : LocallyFiniteRootedClass ↦
        c.vertexDoublySum ((fun z ↦ ⨆ n, F n z) ∘ DoublyLocallyFiniteRootedClass.rootSwap)) =
        fun c ↦ ⨆ n, c.vertexDoublySum (F n ∘ DoublyLocallyFiniteRootedClass.rootSwap) :=
      funext fun c ↦ vertexDoublySum_iSup_of_monotone
        (F := fun n z ↦ F n (DoublyLocallyFiniteRootedClass.rootSwap z))
        (fun _ _ hmn z ↦ hmono hmn _) c
    rw [hL, hR, lintegral_iSup (fun n ↦ measurable_vertexDoublySum (hFm n))
        (fun _ _ hmn c ↦ vertexDoublySum_mono (fun z ↦ hmono hmn z) c),
      lintegral_iSup (fun n ↦ measurable_vertexDoublySum ((hFm n).comp measurable_rootSwap))
        (fun _ _ hmn c ↦ vertexDoublySum_mono (fun z ↦ hmono hmn _) c)]
    exact iSup_congr ih

/-- **[Salez, Lemma 3] (doubly-rooted form)**: if `μ` is unimodular and `M` has full `μ`-measure,
then for `μ`-a.e. `c`, every second root in the connected component of `c` belongs to `M`. -/
theorem ae_forall_sndRoot_mem_of_isUnimodular {μ : Measure LocallyFiniteRootedClass}
    (hμ : IsUnimodular μ) {M : Set LocallyFiniteRootedClass} (hMm : MeasurableSet M)
    (hM : ∀ᵐ c ∂μ, c ∈ M) :
    ∀ᵐ c ∂μ, c ∈ M ∧
      c.vertexDoublySum ((DoublyLocallyFiniteRootedClass.sndRoot ⁻¹' Mᶜ).indicator 1) = 0 := by
  let f : DoublyLocallyFiniteRootedClass → ℝ≥0∞ :=
    (DoublyLocallyFiniteRootedClass.sndRoot ⁻¹' Mᶜ).indicator 1
  have hf : Measurable f := measurable_const.indicator (measurable_sndRoot hMm.compl)
  have hswap_zero :
      ∀ᵐ c ∂μ, c.vertexDoublySum (f ∘ DoublyLocallyFiniteRootedClass.rootSwap) = 0 := by
    filter_upwards [hM] with c hc
    obtain ⟨g, hg, rfl⟩ := lfrc_exists c
    rw [LocallyFiniteRootedClass.vertexDoublySum_mk _ g hg, tsum_eq_zero_iff]
    intro x
    have hsnd : (DoublyLocallyFiniteRootedClass.rootSwap
        (DoublyLocallyFiniteRootedClass.mkOfRooted g hg x)).sndRoot =
        ⟨RootedCountableClass.mk g, (RootedCountableClass.isLocallyFinite_mk g).mpr hg⟩ := by
      rw [DoublyLocallyFiniteRootedClass.sndRoot_eq_fstRoot_comp_rootSwap, Function.comp_apply,
        DoublyLocallyFiniteRootedClass.rootSwap_involutive,
        DoublyLocallyFiniteRootedClass.fstRoot_mkOfRooted]
    dsimp only [f, Function.comp_apply]
    exact Set.indicator_of_notMem (by
      change (DoublyLocallyFiniteRootedClass.rootSwap
        (DoublyLocallyFiniteRootedClass.mkOfRooted g hg x)).sndRoot ∉ Mᶜ
      rw [hsnd]; exact not_not.mpr hc) _
  have hint0 : ∫⁻ c, c.vertexDoublySum f ∂μ = 0 := by
    rw [hμ.2 f hf, lintegral_congr_ae hswap_zero, lintegral_zero]
  exact hM.and ((lintegral_eq_zero_iff (measurable_vertexDoublySum hf)).mp hint0)

/-- **[Salez, Lemma 3] (component form)**: for `μ`-a.e. `c`, every vertex `x` reachable from the
root in any representative `(G, o)` of `c` satisfies `componentRootedClass G hG x ∈ M`. -/
theorem ae_forall_component_mem_of_isUnimodular {V : Type*} {μ : Measure LocallyFiniteRootedClass}
    (hμ : IsUnimodular μ) {M : Set LocallyFiniteRootedClass} (hMm : MeasurableSet M)
    (hM : ∀ᵐ c ∂μ, c ∈ M) :
    ∀ᵐ c ∂μ, ∀ (G : SimpleGraph V) (hG : G.IsLocallyFinite) (o : V),
      componentRootedClass G hG o = c → ∀ x : V, G.Reachable o x →
        componentRootedClass G hG x ∈ M := by
  filter_upwards [ae_forall_sndRoot_mem_of_isUnimodular hμ hMm hM] with c ⟨_, hsum⟩
  intro G hG o ho x hox
  rw [← ho, LocallyFiniteRootedClass.vertexDoublySum_componentRootedClass,
    tsum_eq_zero_iff] at hsum
  have hx := hsum ⟨x, (ConnectedComponent.mem_supp_iff _ x).mpr (ConnectedComponent.sound hox.symm)⟩
  by_contra hnot
  have hmem : DoublyLocallyFiniteRootedClass.ofComponent G hG o x hox ∈
      DoublyLocallyFiniteRootedClass.sndRoot ⁻¹' Mᶜ := by
    change (DoublyLocallyFiniteRootedClass.ofComponent G hG o x hox).sndRoot ∉ M
    rw [DoublyLocallyFiniteRootedClass.sndRoot_ofComponent]
    exact hnot
  rw [Set.indicator_of_mem hmem] at hx
  exact one_ne_zero hx

/-- The empirical root measure of any nonempty finite simple graph is unimodular. -/
theorem isUnimodular_empiricalRootMeasure {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : IsUnimodular (empiricalRootMeasure G) := by
  classical
  refine ⟨inferInstance, fun f hf ↦ ?_⟩
  have hmeas_eq : empiricalRootMeasure G =
      (Fintype.card V : ℝ≥0∞)⁻¹ •
        ∑ v : V, Measure.dirac (componentRootedClass G (IsLocallyFinite.of_finite G) v) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [empiricalRootMeasure_apply G hA, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    congr 1
    have hsum : ∀ s : Finset V,
        (∑ v ∈ s,
            Measure.dirac (componentRootedClass G (IsLocallyFinite.of_finite G) v)) A =
        ((s.filter fun v : V ↦
          componentRootedClass G (IsLocallyFinite.of_finite G) v ∈ A).card : ℝ≥0∞) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ hA, ih,
          Finset.filter_insert]
        by_cases hmem : componentRootedClass G (IsLocallyFinite.of_finite G) a ∈ A
        · have hnot : a ∉ s.filter (fun v : V ↦
              componentRootedClass G (IsLocallyFinite.of_finite G) v ∈ A) := by simp [ha]
          simp [hmem, Finset.card_insert_of_notMem hnot, add_comm]
        · simp [hmem]
    exact (hsum Finset.univ).symm
  have hlint : ∀ g : LocallyFiniteRootedClass → ℝ≥0∞, Measurable g →
      ∫⁻ c, g c ∂empiricalRootMeasure G =
      (Fintype.card V : ℝ≥0∞)⁻¹ *
        ∑ v : V, g (componentRootedClass G (IsLocallyFinite.of_finite G) v) := by
    intro g hg
    rw [hmeas_eq, lintegral_smul_measure, smul_eq_mul]
    congr 1
    have hsum : ∀ s : Finset V,
        ∫⁻ c, g c ∂(∑ v ∈ s,
            Measure.dirac (componentRootedClass G (IsLocallyFinite.of_finite G) v)) =
        ∑ v ∈ s, g (componentRootedClass G (IsLocallyFinite.of_finite G) v) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, lintegral_add_measure, lintegral_dirac' _ hg, ih,
          Finset.sum_insert ha]
    exact hsum Finset.univ
  rw [hlint _ (measurable_vertexDoublySum hf),
    hlint _ (measurable_vertexDoublySum (hf.comp measurable_rootSwap))]
  congr 1; let hG := IsLocallyFinite.of_finite G
  simp_rw [LocallyFiniteRootedClass.vertexDoublySum_componentRootedClass]
  have htsum_eq_fin : ∀ (g : DoublyLocallyFiniteRootedClass → ℝ≥0∞),
      ∑ o : V, ∑' x : G.connectedComponentMk o,
        g (DoublyLocallyFiniteRootedClass.ofComponent G hG o x.1
          (ConnectedComponent.exact x.2).symm) =
      ∑ p : {p : V × V // G.Reachable p.1 p.2},
        g (DoublyLocallyFiniteRootedClass.ofComponent G hG p.1.1 p.1.2 p.2) := by
    intro g
    have hσ : (∑ o : V, ∑' x : G.connectedComponentMk o,
        g (DoublyLocallyFiniteRootedClass.ofComponent G hG o x.1
          (ConnectedComponent.exact x.2).symm)) =
        ∑ p : Σ o : V, {x : V // G.Reachable o x},
          g (DoublyLocallyFiniteRootedClass.ofComponent G hG p.1 p.2.1 p.2.2) := by
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun o _ ↦ ?_; rw [tsum_fintype]
      let eqv : (G.connectedComponentMk o) ≃ {x : V // G.Reachable o x} :=
        Equiv.mk (fun x ↦ ⟨x.1, (ConnectedComponent.exact x.2).symm⟩)
          (fun x ↦ ⟨x.1, (ConnectedComponent.mem_supp_iff _ x.1).mpr
            (ConnectedComponent.sound x.2.symm)⟩)
          (fun _ ↦ Subtype.ext rfl) (fun _ ↦ Subtype.ext rfl)
      exact Equiv.sum_comp eqv fun y ↦
        g (DoublyLocallyFiniteRootedClass.ofComponent G hG o y.1 y.2)
    rw [hσ]
    let eqvP : (Σ o : V, {x : V // G.Reachable o x}) ≃ {p : V × V // G.Reachable p.1 p.2} :=
      Equiv.mk (fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩) (fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact Equiv.sum_comp eqvP fun p ↦
      g (DoublyLocallyFiniteRootedClass.ofComponent G hG p.1.1 p.1.2 p.2)
  rw [htsum_eq_fin f, htsum_eq_fin (f ∘ DoublyLocallyFiniteRootedClass.rootSwap)]
  let swapEqv : {p : V × V // G.Reachable p.1 p.2} ≃ {p : V × V // G.Reachable p.1 p.2} :=
    Equiv.mk (fun p ↦ ⟨(p.1.2, p.1.1), p.2.symm⟩) (fun p ↦ ⟨(p.1.2, p.1.1), p.2.symm⟩)
      (fun _ ↦ Subtype.ext rfl) (fun _ ↦ Subtype.ext rfl)
  exact (Equiv.sum_comp swapEqv fun p ↦
    f (DoublyLocallyFiniteRootedClass.ofComponent G hG p.1.1 p.1.2 p.2)).symm.trans
    (Finset.sum_congr rfl fun p _ ↦ by
      simp [swapEqv, DoublyLocallyFiniteRootedClass.rootSwap_ofComponent])

end DoublyBorelAndUnimodular

end SimpleGraph
