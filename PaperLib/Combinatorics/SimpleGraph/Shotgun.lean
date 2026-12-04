module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodProfile.RootedBall
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Graph Shotgun Reconstruction, Overlap Lemma, and Two-Matching Witness

Foundations for $r$-neighborhood reconstruction (the shotgun assembly problem) on simple graphs
under standard Lean axioms, following Mossel--Ross (`2019`): rooted metric-ball isomorphism
(`SimpleGraph.RootedBallIso`), `SimpleGraph.SameNeighborhoods`, reconstructability up to
isomorphism (`SimpleGraph.IsShotgunReconstructable`) and exact reconstructability
(`SimpleGraph.IsExactShotgunReconstructable`), diameter-bounded reconstructability and its infinite
sharpness failure, the Mossel--Ross overlap lemma and constructive overlap reconstructor, and the
`Fin 4` two-matching benchmark witness.

For `r = 1, 2` fingerprint subgraphs and reconstructors, see
`PaperLib.Combinatorics.SimpleGraph.ShotgunFingerprint`. For degree neighborhoods, canonical
degree-neighborhood vertex labeling, and unrooted universal-center identification, see
`PaperLib.Combinatorics.SimpleGraph.DegreeNeighborhood`.

## Main declarations

* **Rooted balls and `SameNeighborhoods`**:
  `SimpleGraph.RootedBallIso`, `SimpleGraph.RootedBallIso.refl`,
  `SimpleGraph.RootedBallIso.symm`, `SimpleGraph.RootedBallIso.trans`,
  `SimpleGraph.RootedBallIso.of_iso`, `SimpleGraph.RootedBallIso.adj_of_iso`,
  `SimpleGraph.RootedBallIso.degree_eq`, `SimpleGraph.RootedBallIso.mono_radius`,
  `SimpleGraph.rootedBallIso_iff_rootedBallClass_eq`, `SimpleGraph.SameNeighborhoods`,
  `SimpleGraph.SameNeighborhoods.anti_radius`, `SimpleGraph.SameNeighborhoods.degree_eq`.
* **Reconstructability and diameter bound**:
  `SimpleGraph.IsShotgunReconstructable`, `SimpleGraph.IsExactShotgunReconstructable`,
  `SimpleGraph.IsExactShotgunReconstructable.isShotgunReconstructable`,
  `SimpleGraph.IsShotgunReconstructable.mono_radius`,
  `SimpleGraph.IsExactShotgunReconstructable.mono_radius`,
  `SimpleGraph.Iso.isShotgunReconstructable_iff`,
  `SimpleGraph.IsExactShotgunReconstructable.comap_equiv`,
  `SimpleGraph.isShotgunReconstructable_of_ediam_le`,
  `SimpleGraph.exists_not_isShotgunReconstructable_ediam_le_infinite`.
* **Overlap lemma and constructive reconstructor**:
  `SimpleGraph.isExactShotgunReconstructable_of_pairwise_not_rootedBallIso`,
  `SimpleGraph.overlapReconstruct`, `SimpleGraph.overlapReconstruct_eq_of_forall_isIso`.
* **`Fin 4` two-matching benchmark witness**:
  `SimpleGraph.matchingZeroOne`, `SimpleGraph.matchingZeroTwo`,
  `SimpleGraph.matchingZeroOne_ne_matchingZeroTwo`,
  `SimpleGraph.matchingZeroOne_sameNeighborhoods_matchingZeroTwo`,
  `SimpleGraph.matchingZeroOne_isShotgunReconstructable_one`,
  `SimpleGraph.matchingZeroOne_not_isExactShotgunReconstructable`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph (FiniteGraph RootedGraph RootedIso RootedGraphClass)

/-! ### 1. Rooted Metric-Ball Isomorphisms and `SameNeighborhoods` -/

section RootedBalls

variable {V W U : Type*}

/-- Two rooted vertices `(G₁, v₁)` and `(G₂, v₂)` have **isomorphic closed `r`-balls**
(`RootedBallIso G₁ v₁ G₂ v₂ r`) if there is a graph isomorphism between the induced closed
`r`-balls sending `v₁` to `v₂`. -/
def RootedBallIso (G₁ : SimpleGraph V) (v₁ : V) (G₂ : SimpleGraph W) (v₂ : W) (r : ℕ) : Prop :=
  ∃ e : G₁.induce (G₁.metricBall v₁ r) ≃g G₂.induce (G₂.metricBall v₂ r),
    (e ⟨v₁, G₁.self_mem_metricBall v₁ r⟩ : W) = v₂

/-- Definitional expansion of `SimpleGraph.RootedBallIso`. -/
lemma rootedBallIso_def (G₁ : SimpleGraph V) (v₁ : V) (G₂ : SimpleGraph W) (v₂ : W) (r : ℕ) :
    RootedBallIso G₁ v₁ G₂ v₂ r =
      (∃ e : G₁.induce (G₁.metricBall v₁ r) ≃g G₂.induce (G₂.metricBall v₂ r),
        (e ⟨v₁, G₁.self_mem_metricBall v₁ r⟩ : W) = v₂) :=
  rfl

/-- Characterization of `SimpleGraph.RootedBallIso`. -/
@[simp, grind =]
lemma rootedBallIso_iff (G₁ : SimpleGraph V) (v₁ : V) (G₂ : SimpleGraph W) (v₂ : W) (r : ℕ) :
    RootedBallIso G₁ v₁ G₂ v₂ r ↔
      ∃ e : G₁.induce (G₁.metricBall v₁ r) ≃g G₂.induce (G₂.metricBall v₂ r),
        (e ⟨v₁, G₁.self_mem_metricBall v₁ r⟩ : W) = v₂ :=
  Iff.rfl

/-- Reflexivity of `SimpleGraph.RootedBallIso`. -/
lemma RootedBallIso.refl (G : SimpleGraph V) (v : V) (r : ℕ) : RootedBallIso G v G v r :=
  ⟨Iso.refl, rfl⟩

/-- Symmetry of `SimpleGraph.RootedBallIso`. -/
lemma RootedBallIso.symm {G₁ : SimpleGraph V} {v₁ : V} {G₂ : SimpleGraph W} {v₂ : W} {r : ℕ}
    (h : RootedBallIso G₁ v₁ G₂ v₂ r) : RootedBallIso G₂ v₂ G₁ v₁ r := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  have hsub : e ⟨v₁, G₁.self_mem_metricBall v₁ r⟩ = ⟨v₂, G₂.self_mem_metricBall v₂ r⟩ :=
    Subtype.ext he
  rw [← hsub, e.symm_apply_apply]

/-- Transitivity of `SimpleGraph.RootedBallIso`. -/
lemma RootedBallIso.trans {G₁ : SimpleGraph V} {v₁ : V} {G₂ : SimpleGraph W} {v₂ : W}
    {G₃ : SimpleGraph U} {v₃ : U} {r : ℕ}
    (h₁ : RootedBallIso G₁ v₁ G₂ v₂ r) (h₂ : RootedBallIso G₂ v₂ G₃ v₃ r) :
    RootedBallIso G₁ v₁ G₃ v₃ r := by
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  have hsub : e₁ ⟨v₁, G₁.self_mem_metricBall v₁ r⟩ = ⟨v₂, G₂.self_mem_metricBall v₂ r⟩ :=
    Subtype.ext he₁
  exact ⟨e₁.trans e₂, by simp [hsub, he₂]⟩

/-- Global graph isomorphisms induce `RootedBallIso` at every vertex and radius. -/
lemma RootedBallIso.of_iso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    (v : V) (r : ℕ) : RootedBallIso G₁ v G₂ (e v) r := by
  refine ⟨{
    toFun := fun x ↦ ⟨e x.1, mem_metricBall_iff.mpr (by
      rw [e.edist_eq]; exact mem_metricBall_iff.mp x.2)⟩
    invFun := fun y ↦ ⟨e.symm y.1, mem_metricBall_iff.mpr (by
      have hed := e.edist_eq v (e.symm y.1)
      rw [e.apply_symm_apply] at hed
      rw [← hed]; exact mem_metricBall_iff.mp y.2)⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
    map_rel_iff' := by intro a b; simp [e.map_adj_iff] }, rfl⟩

/-- Any two graphs have isomorphic `0`-balls at any pair of vertices. -/
lemma RootedBallIso.zero (G₁ : SimpleGraph V) (v₁ : V) (G₂ : SimpleGraph W) (v₂ : W) :
    RootedBallIso G₁ v₁ G₂ v₂ 0 := by
  have hz₁ : ∀ x : G₁.metricBall v₁ 0, x.1 = v₁ := fun x ↦ by
    simpa [metricBall_zero] using x.2
  have hz₂ : ∀ y : G₂.metricBall v₂ 0, y.1 = v₂ := fun y ↦ by
    simpa [metricBall_zero] using y.2
  refine ⟨{
    toFun := fun _ ↦ ⟨v₂, G₂.self_mem_metricBall v₂ 0⟩
    invFun := fun _ ↦ ⟨v₁, G₁.self_mem_metricBall v₁ 0⟩
    left_inv := fun x ↦ Subtype.ext (hz₁ x).symm
    right_inv := fun y ↦ Subtype.ext (hz₂ y).symm
    map_rel_iff' := by
      intro a b
      change G₂.Adj v₂ v₂ ↔ G₁.Adj a.1 b.1
      rw [hz₁ a, hz₁ b]
      simp }, rfl⟩

/-- An adjacent vertex lies in the closed `r`-ball whenever `1 ≤ r`. -/
lemma mem_metricBall_of_adj {G : SimpleGraph V} {u x : V} {r : ℕ}
    (hr : 1 ≤ r) (hux : G.Adj u x) : x ∈ G.metricBall u r :=
  G.metricBall_mono hr (mem_metricBall_iff.mpr (edist_eq_one_iff_adj.mpr hux).le)

/-- Under a rooted `r`-ball isomorphism `e` (`1 ≤ r`), any neighbor of `v₁` in `G₁` maps to a
neighbor of `v₂` in `G₂`. -/
lemma RootedBallIso.adj_of_iso {G₁ : SimpleGraph V} {v₁ : V} {G₂ : SimpleGraph W} {v₂ : W}
    {r : ℕ} (hr : 1 ≤ r)
    (e : G₁.induce (G₁.metricBall v₁ r) ≃g G₂.induce (G₂.metricBall v₂ r))
    (he : (e ⟨v₁, G₁.self_mem_metricBall v₁ r⟩ : W) = v₂)
    {x : V} (hx : G₁.Adj v₁ x) :
    G₂.Adj v₂ (e ⟨x, mem_metricBall_of_adj hr hx⟩ : W) := by
  have hsub : e ⟨v₁, G₁.self_mem_metricBall v₁ r⟩ = ⟨v₂, G₂.self_mem_metricBall v₂ r⟩ :=
    Subtype.ext he
  have hadj := e.map_rel_iff.mpr (show (G₁.induce (G₁.metricBall v₁ r)).Adj
    ⟨v₁, G₁.self_mem_metricBall v₁ r⟩ ⟨x, mem_metricBall_of_adj hr hx⟩ from hx)
  rw [hsub] at hadj
  exact hadj

/-- Under a rooted `r`-ball isomorphism (`1 ≤ r`), neighbor sets at the roots are in bijection. -/
def RootedBallIso.neighborSetEquiv {G₁ : SimpleGraph V} {v₁ : V} {G₂ : SimpleGraph W} {v₂ : W}
    {r : ℕ} (hr : 1 ≤ r)
    (e : G₁.induce (G₁.metricBall v₁ r) ≃g G₂.induce (G₂.metricBall v₂ r))
    (he : (e ⟨v₁, G₁.self_mem_metricBall v₁ r⟩ : W) = v₂) :
    G₁.neighborSet v₁ ≃ G₂.neighborSet v₂ where
  toFun x := ⟨(e ⟨x.1, mem_metricBall_of_adj hr x.2⟩ : W), RootedBallIso.adj_of_iso hr e he x.2⟩
  invFun y := ⟨(e.symm ⟨y.1, mem_metricBall_of_adj hr y.2⟩ : V), by
    have hsub : e.symm ⟨v₂, G₂.self_mem_metricBall v₂ r⟩ = ⟨v₁, G₁.self_mem_metricBall v₁ r⟩ := by
      have hroot : e ⟨v₁, G₁.self_mem_metricBall v₁ r⟩ = ⟨v₂, G₂.self_mem_metricBall v₂ r⟩ :=
        Subtype.ext he
      rw [← hroot, e.symm_apply_apply]
    have hadj := e.symm.map_rel_iff.mpr (show (G₂.induce (G₂.metricBall v₂ r)).Adj
      ⟨v₂, G₂.self_mem_metricBall v₂ r⟩ ⟨y.1, mem_metricBall_of_adj hr y.2⟩ from y.2)
    rw [hsub] at hadj; exact hadj⟩
  left_inv x := Subtype.ext <| by
    simpa only [Subtype.coe_eta] using
      congrArg Subtype.val (e.symm_apply_apply ⟨x.1, mem_metricBall_of_adj hr x.2⟩)
  right_inv y := Subtype.ext <| by
    simpa only [Subtype.coe_eta] using
      congrArg Subtype.val (e.apply_symm_apply ⟨y.1, mem_metricBall_of_adj hr y.2⟩)

/-- Rooted `r`-ball isomorphism (`1 ≤ r`) preserves vertex degrees. -/
theorem RootedBallIso.degree_eq {G₁ : SimpleGraph V} {v₁ : V} {G₂ : SimpleGraph W} {v₂ : W}
    {r : ℕ} (hr : 1 ≤ r) [Fintype (G₁.neighborSet v₁)] [Fintype (G₂.neighborSet v₂)]
    (h : RootedBallIso G₁ v₁ G₂ v₂ r) : G₁.degree v₁ = G₂.degree v₂ := by
  obtain ⟨e, he⟩ := h
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (RootedBallIso.neighborSetEquiv hr e he)

private lemma walk_lift_induce_metricBall {G : SimpleGraph V} {v : V} {R : ℕ} :
    ∀ {a c : V} (p : G.Walk a c) (hp : ∀ z ∈ p.support, z ∈ G.metricBall v R),
      (G.induce (G.metricBall v R)).edist
        ⟨a, hp a p.start_mem_support⟩ ⟨c, hp c p.end_mem_support⟩ ≤ p.length
  | _, _, .nil, _ => by simp
  | a, c, .cons hadj q, hp => by
    rename_i b
    have ha := hp a List.mem_cons_self
    have hb := hp b (List.mem_cons_of_mem a q.start_mem_support)
    have hq : ∀ z ∈ q.support, z ∈ G.metricBall v R := fun z hz ↦
      hp z (List.mem_cons_of_mem a hz)
    have hadj' : (G.induce (G.metricBall v R)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hadj
    calc
      (G.induce (G.metricBall v R)).edist ⟨a, ha⟩
          ⟨c, hp c (List.mem_cons_of_mem a q.end_mem_support)⟩
        ≤ (G.induce (G.metricBall v R)).edist ⟨a, ha⟩ ⟨b, hb⟩ +
            (G.induce (G.metricBall v R)).edist ⟨b, hb⟩
              ⟨c, hp c (List.mem_cons_of_mem a q.end_mem_support)⟩ :=
          (G.induce (G.metricBall v R)).edist_triangle
      _ ≤ 1 + (q.length : ℕ∞) :=
          add_le_add (Walk.cons hadj' .nil).edist_le (walk_lift_induce_metricBall q hq)
      _ = ((q.length + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

/-- Ambient extended distance is bounded above by extended distance in an induced metric ball. -/
lemma edist_val_le_induce_metricBall {G : SimpleGraph V} {v : V} {R : ℕ}
    (y z : G.metricBall v R) :
    G.edist y.1 z.1 ≤ (G.induce (G.metricBall v R)).edist y z :=
  SimpleGraph.Hom.edist_le
    ({ toFun := Subtype.val, map_rel' := fun h ↦ h } : G.induce (G.metricBall v R) →g G) y z

private lemma edist_induce_metricBall_eq_of_add {G : SimpleGraph V} {v : V} {R : ℕ}
    {y z : G.metricBall v R} (hsum : G.edist v y.1 + G.edist y.1 z.1 ≤ R) :
    (G.induce (G.metricBall v R)).edist y z = G.edist y.1 z.1 := by
  classical
  refine le_antisymm ?_ (edist_val_le_induce_metricBall y z)
  have hlt : G.edist y.1 z.1 ≤ R := le_trans le_add_self hsum
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hlt)
  have hsupp : ∀ w ∈ p.support, w ∈ G.metricBall v R := fun w hw ↦ by
    rw [mem_metricBall_iff]
    calc
      G.edist v w ≤ G.edist v y.1 + G.edist y.1 w := G.edist_triangle
      _ ≤ G.edist v y.1 + ((p.takeUntil w hw).length : ℕ∞) :=
          add_le_add le_rfl (p.takeUntil w hw).edist_le
      _ ≤ G.edist v y.1 + (p.length : ℕ∞) :=
          add_le_add le_rfl (Nat.cast_le.mpr (p.length_takeUntil_le_length hw))
      _ = G.edist v y.1 + G.edist y.1 z.1 := by rw [hp]
      _ ≤ R := hsum
  exact (walk_lift_induce_metricBall p hsupp).trans_eq hp

/-- Extended distance from the root in `G.induce (G.metricBall v R)` agrees with ambient
`G.edist`. -/
lemma edist_induce_metricBall_root {G : SimpleGraph V} {v : V} {R : ℕ}
    (y : G.metricBall v R) :
    (G.induce (G.metricBall v R)).edist ⟨v, G.self_mem_metricBall v R⟩ y = G.edist v y.1 :=
  edist_induce_metricBall_eq_of_add (by simpa using mem_metricBall_iff.mp y.2)

private lemma mem_metricBall_add_le {G : SimpleGraph V} {v y z : V} {δ s R : ℕ}
    (hR : δ + s ≤ R) (hy : y ∈ G.metricBall v δ) (hz : z ∈ G.metricBall y s) :
    z ∈ G.metricBall v R := by
  rw [mem_metricBall_iff] at hy hz ⊢
  calc
    G.edist v z ≤ G.edist v y + G.edist y z := G.edist_triangle
    _ ≤ (δ : ℕ∞) + (s : ℕ∞) := add_le_add hy hz
    _ = ((δ + s : ℕ) : ℕ∞) := (Nat.cast_add δ s).symm
    _ ≤ R := Nat.cast_le.mpr hR

private lemma induce_metricBall_edist_le_iff_le {G : SimpleGraph V} {v : V} {δ s R : ℕ}
    (hR : δ + s ≤ R) {y z : G.metricBall v R} (hy : y.1 ∈ G.metricBall v δ) :
    (G.induce (G.metricBall v R)).edist y z ≤ s ↔ z.1 ∈ G.metricBall y.1 s := by
  refine ⟨fun h ↦ mem_metricBall_iff.mpr ((edist_val_le_induce_metricBall y z).trans h),
    fun h ↦ ?_⟩
  rw [mem_metricBall_iff] at hy h
  have hsum : G.edist v y.1 + G.edist y.1 z.1 ≤ R := by
    calc
      G.edist v y.1 + G.edist y.1 z.1 ≤ (δ : ℕ∞) + (s : ℕ∞) := add_le_add hy h
      _ = ((δ + s : ℕ) : ℕ∞) := (Nat.cast_add δ s).symm
      _ ≤ R := Nat.cast_le.mpr hR
  rw [edist_induce_metricBall_eq_of_add hsum]; exact h

/-- Restriction of a rooted `R`-ball isomorphism to the `s`-ball around any vertex `y` in the
`δ`-ball whenever `δ + s ≤ R`. -/
lemma RootedBallIso.restrict_le {G₁ : SimpleGraph V} {v₁ : V} {G₂ : SimpleGraph W}
    {v₂ : W} {δ s R : ℕ} (hR : δ + s ≤ R)
    (e : G₁.induce (G₁.metricBall v₁ R) ≃g G₂.induce (G₂.metricBall v₂ R))
    (he : (e ⟨v₁, G₁.self_mem_metricBall v₁ R⟩ : W) = v₂)
    {y : V} (hy : y ∈ G₁.metricBall v₁ δ) :
    let y' : G₁.metricBall v₁ R :=
      ⟨y, G₁.metricBall_mono (Nat.le_trans (Nat.le_add_right δ s) hR) hy⟩
    (e y' : W) ∈ G₂.metricBall v₂ δ ∧ RootedBallIso G₁ y G₂ (e y' : W) s := by
  intro y'
  have hy₂ : (e y' : W) ∈ G₂.metricBall v₂ δ := by
    rw [mem_metricBall_iff, ← edist_induce_metricBall_root (G := G₂) (v := v₂) (R := R) (e y')]
    have hsub : e ⟨v₁, G₁.self_mem_metricBall v₁ R⟩ = ⟨v₂, G₂.self_mem_metricBall v₂ R⟩ :=
      Subtype.ext he
    rw [← hsub, e.edist_eq, edist_induce_metricBall_root (G := G₁) (v := v₁) (R := R) y']
    exact mem_metricBall_iff.mp hy
  refine ⟨hy₂, ?_⟩
  have hfwd : ∀ z : G₁.metricBall y s,
      (e ⟨z.1, mem_metricBall_add_le hR hy z.2⟩ : W) ∈ G₂.metricBall (e y' : W) s := fun z ↦ by
    rw [← induce_metricBall_edist_le_iff_le hR (y := e y')
      (z := e ⟨z.1, mem_metricBall_add_le hR hy z.2⟩) hy₂, e.edist_eq]
    exact (induce_metricBall_edist_le_iff_le hR (y := y')
      (z := ⟨z.1, mem_metricBall_add_le hR hy z.2⟩) hy).mpr z.2
  have hbwd : ∀ w : G₂.metricBall (e y' : W) s,
      (e.symm ⟨w.1, mem_metricBall_add_le hR hy₂ w.2⟩ : V) ∈ G₁.metricBall y s := fun w ↦ by
    rw [← induce_metricBall_edist_le_iff_le hR (y := y')
      (z := e.symm ⟨w.1, mem_metricBall_add_le hR hy₂ w.2⟩) hy]
    have hed : (G₁.induce (G₁.metricBall v₁ R)).edist y'
        (e.symm ⟨w.1, mem_metricBall_add_le hR hy₂ w.2⟩) =
        (G₂.induce (G₂.metricBall v₂ R)).edist (e y')
          ⟨w.1, mem_metricBall_add_le hR hy₂ w.2⟩ := by
      rw [← e.edist_eq, e.apply_symm_apply]
    rw [hed]
    exact (induce_metricBall_edist_le_iff_le hR (y := e y')
      (z := ⟨w.1, mem_metricBall_add_le hR hy₂ w.2⟩) hy₂).mpr w.2
  refine ⟨{
    toFun := fun z ↦ ⟨(e ⟨z.1, mem_metricBall_add_le hR hy z.2⟩ : W), hfwd z⟩
    invFun := fun w ↦ ⟨(e.symm ⟨w.1, mem_metricBall_add_le hR hy₂ w.2⟩ : V), hbwd w⟩
    left_inv := fun z ↦ Subtype.ext <| by
      simpa only [Subtype.coe_eta] using
        congrArg Subtype.val (e.symm_apply_apply ⟨z.1, mem_metricBall_add_le hR hy z.2⟩)
    right_inv := fun w ↦ Subtype.ext <| by
      simpa only [Subtype.coe_eta] using
        congrArg Subtype.val (e.apply_symm_apply ⟨w.1, mem_metricBall_add_le hR hy₂ w.2⟩)
    map_rel_iff' := fun {a b} ↦
      e.map_rel_iff (a := ⟨a.1, mem_metricBall_add_le hR hy a.2⟩)
        (b := ⟨b.1, mem_metricBall_add_le hR hy b.2⟩) }, rfl⟩

/-- An isomorphism of rooted `r₂`-balls restricts to an isomorphism of rooted `r₁`-balls whenever
`r₁ ≤ r₂`. -/
theorem RootedBallIso.mono_radius {G₁ : SimpleGraph V} {v₁ : V} {G₂ : SimpleGraph W} {v₂ : W}
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (h : RootedBallIso G₁ v₁ G₂ v₂ r₂) :
    RootedBallIso G₁ v₁ G₂ v₂ r₁ := by
  obtain ⟨e, he⟩ := h
  have hres := RootedBallIso.restrict_le (by omega : 0 + r₁ ≤ r₂) e he (G₁.self_mem_metricBall v₁ 0)
  have he' : (e ⟨v₁, G₁.metricBall_mono (Nat.le_trans (Nat.le_add_right 0 r₁)
      (by omega : 0 + r₁ ≤ r₂)) (G₁.self_mem_metricBall v₁ 0)⟩ : W) = v₂ := he
  simpa only [he'] using hres.2

private def rootedBallIsoFiniteGraphEquiv (G : FiniteGraph) (v : G.V) (r : ℕ) :
    G.graph.induce (G.graph.metricBall v r) ≃g (G.rootedBall r v).base.graph where
  toFun x := ⟨x.1, mem_closedBallFinset.mpr (mem_metricBall_iff.mp x.2)⟩
  invFun x := ⟨x.1, mem_metricBall_iff.mpr (mem_closedBallFinset.mp x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro a b; rw [FiniteGraph.rootedBall_adj]; rfl

/-- Bridge between `SimpleGraph.RootedBallIso` and equality of `FiniteGraph.rootedBallClass`. -/
theorem rootedBallIso_iff_rootedBallClass_eq (G₁ G₂ : FiniteGraph) (v₁ : G₁.V) (v₂ : G₂.V)
    (r : ℕ) :
    RootedBallIso G₁.graph v₁ G₂.graph v₂ r ↔
      G₁.rootedBallClass r v₁ = G₂.rootedBallClass r v₂ := by
  rw [FiniteGraph.rootedBallClass_eq_iff, RootedGraph.isIso_iff]
  constructor
  · rintro ⟨e, he⟩
    let φ : (G₁.rootedBall r v₁).base.graph ≃g (G₂.rootedBall r v₂).base.graph :=
      (rootedBallIsoFiniteGraphEquiv G₁ v₁ r).symm.trans
        (e.trans (rootedBallIsoFiniteGraphEquiv G₂ v₂ r))
    refine ⟨{ toIso := φ, map_root' := Subtype.ext ?_ }⟩
    change (e ⟨v₁, G₁.graph.self_mem_metricBall v₁ r⟩ : G₂.V) = (G₂.rootedBall r v₂).root.1
    rw [he, FiniteGraph.rootedBall_root]
  · rintro ⟨φ⟩
    let e : G₁.graph.induce (G₁.graph.metricBall v₁ r) ≃g
        G₂.graph.induce (G₂.graph.metricBall v₂ r) :=
      (rootedBallIsoFiniteGraphEquiv G₁ v₁ r).trans
        (φ.toIso.trans (rootedBallIsoFiniteGraphEquiv G₂ v₂ r).symm)
    refine ⟨e, ?_⟩
    change (φ.toIso ⟨v₁, mem_closedBallFinset.mpr (by simp)⟩).1 = v₂
    have hroot : (⟨v₁, mem_closedBallFinset.mpr (by simp)⟩ : (G₁.rootedBall r v₁).base.V) =
        (G₁.rootedBall r v₁).root := Subtype.ext (FiniteGraph.rootedBall_root G₁ r v₁).symm
    rw [hroot]
    change (φ (G₁.rootedBall r v₁).root).1 = v₂
    rw [φ.map_root, FiniteGraph.rootedBall_root]

/-- Specialization of `SimpleGraph.rootedBallIso_iff_rootedBallClass_eq` to
`FiniteGraph.ofSimpleGraph`. -/
theorem rootedBallIso_iff_rootedBallClass_ofSimpleGraph_eq {V W : Type}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v₁ : V) (v₂ : W) (r : ℕ) :
    RootedBallIso G₁ v₁ G₂ v₂ r ↔
      (FiniteGraph.ofSimpleGraph G₁).rootedBallClass r v₁ =
        (FiniteGraph.ofSimpleGraph G₂).rootedBallClass r v₂ :=
  rootedBallIso_iff_rootedBallClass_eq (FiniteGraph.ofSimpleGraph G₁)
    (FiniteGraph.ofSimpleGraph G₂) v₁ v₂ r

/-- Lift a `RootedIso` into `(FiniteGraph.ofSimpleGraph G).rootedBall r v` to an explicit
metric-ball isomorphism preserving the root and vertex values. -/
lemma rootedBallIso_of_rootedIso {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : RootedGraph} {v : V} {r : ℕ}
    (φ : RootedIso H ((FiniteGraph.ofSimpleGraph G).rootedBall r v)) :
    ∃ e : H.base.graph.induce (H.base.graph.metricBall H.root r) ≃g G.induce (G.metricBall v r),
      (e ⟨H.root, H.base.graph.self_mem_metricBall H.root r⟩ : V) = v ∧
      ∀ (x : H.base.V) (hx : x ∈ H.base.graph.metricBall H.root r), (e ⟨x, hx⟩ : V) = (φ x).1 := by
  let ψ : H.base.graph ≃g G.induce (G.metricBall v r) :=
    φ.toIso.trans (rootedBallIsoFiniteGraphEquiv (FiniteGraph.ofSimpleGraph G) v r).symm
  have hψ_root : (ψ H.root : V) = v := by
    change (φ H.root).1 = v
    rw [φ.map_root]
  have hψ_root_sub : ψ H.root = ⟨v, G.self_mem_metricBall v r⟩ := Subtype.ext hψ_root
  have hall : ∀ x : H.base.V, x ∈ H.base.graph.metricBall H.root r := fun x ↦ by
    rw [mem_metricBall_iff]
    have hed : H.base.graph.edist H.root x =
        (G.induce (G.metricBall v r)).edist (ψ H.root) (ψ x) := (ψ.edist_eq H.root x).symm
    rw [hed, hψ_root_sub, edist_induce_metricBall_root]
    exact mem_metricBall_iff.mp (ψ x).2
  let incl : H.base.graph.induce (H.base.graph.metricBall H.root r) ≃g H.base.graph :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, hall x⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact ⟨incl.trans ψ, hψ_root, fun _ _ ↦ rfl⟩

/-- Pulling back adjacency along a `RootedIso` into `(FiniteGraph.ofSimpleGraph G).rootedBall`. -/
lemma rootedIso_ball_adj_of_adj {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {H : RootedGraph} {u v : V}
    (φ : RootedIso H ((FiniteGraph.ofSimpleGraph G).rootedBall r u))
    (hvr : v ∈ G.closedBallFinset u r) (huv : G.Adj u v) :
    H.base.graph.Adj H.root (φ.symm ⟨v, hvr⟩) := by
  rw [← φ.map_adj_iff, φ.map_root]
  rw [φ.apply_symm_apply]
  have hroot := FiniteGraph.rootedBall_root (FiniteGraph.ofSimpleGraph G) r u
  refine (FiniteGraph.rootedBall_adj (FiniteGraph.ofSimpleGraph G) r u _ _).mpr ?_
  change G.Adj ((FiniteGraph.ofSimpleGraph G).rootedBall r u).root.1 v
  rw [hroot]; exact huv

/-- Two simple graphs `G₁` and `G₂` on the same vertex type `V` have the **same `r`-neighborhoods**
(`G₁.SameNeighborhoods G₂ r`) if every vertex `v : V` has rooted-isomorphic closed `r`-balls in
`G₁` and `G₂`. -/
def SameNeighborhoods (G₁ G₂ : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ v : V, RootedBallIso G₁ v G₂ v r

/-- Definitional expansion of `SimpleGraph.SameNeighborhoods`. -/
lemma sameNeighborhoods_def (G₁ G₂ : SimpleGraph V) (r : ℕ) :
    G₁.SameNeighborhoods G₂ r = (∀ v : V, RootedBallIso G₁ v G₂ v r) :=
  rfl

/-- Characterization of `SimpleGraph.SameNeighborhoods`. -/
@[simp, grind =]
lemma sameNeighborhoods_iff (G₁ G₂ : SimpleGraph V) (r : ℕ) :
    G₁.SameNeighborhoods G₂ r ↔ ∀ v : V, RootedBallIso G₁ v G₂ v r :=
  Iff.rfl

/-- Reflexivity of `SimpleGraph.SameNeighborhoods`. -/
lemma SameNeighborhoods.refl (G : SimpleGraph V) (r : ℕ) : G.SameNeighborhoods G r :=
  fun v ↦ RootedBallIso.refl G v r

/-- Symmetry of `SimpleGraph.SameNeighborhoods`. -/
lemma SameNeighborhoods.symm {G₁ G₂ : SimpleGraph V} {r : ℕ}
    (h : G₁.SameNeighborhoods G₂ r) : G₂.SameNeighborhoods G₁ r :=
  fun v ↦ (h v).symm

/-- Transitivity of `SimpleGraph.SameNeighborhoods`. -/
lemma SameNeighborhoods.trans {G₁ G₂ G₃ : SimpleGraph V} {r : ℕ}
    (h₁ : G₁.SameNeighborhoods G₂ r) (h₂ : G₂.SameNeighborhoods G₃ r) :
    G₁.SameNeighborhoods G₃ r :=
  fun v ↦ (h₁ v).trans (h₂ v)

/-- Any two graphs on `V` have the same `0`-neighborhoods. -/
lemma sameNeighborhoods_zero (G₁ G₂ : SimpleGraph V) : G₁.SameNeighborhoods G₂ 0 :=
  fun v ↦ RootedBallIso.zero G₁ v G₂ v

/-- Having the same `r₂`-neighborhoods implies having the same `r₁`-neighborhoods for `r₁ ≤ r₂`. -/
lemma SameNeighborhoods.anti_radius {G₁ G₂ : SimpleGraph V} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h : G₁.SameNeighborhoods G₂ r₂) : G₁.SameNeighborhoods G₂ r₁ :=
  fun v ↦ (h v).mono_radius hr

/-- Having the same `r`-neighborhoods (`1 ≤ r`) implies equal vertex degrees everywhere. -/
theorem SameNeighborhoods.degree_eq {G₁ G₂ : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    [G₁.LocallyFinite] [G₂.LocallyFinite] (h : G₁.SameNeighborhoods G₂ r) (v : V) :
    G₁.degree v = G₂.degree v :=
  (h v).degree_eq hr

end RootedBalls

/-! ### 2. Shotgun Reconstructability, Diameter Bound, and Infinite Sharpness -/

section Reconstructability

variable {V W : Type*}

/-- A graph `G` is **shotgun `r`-reconstructable up to isomorphism** if every graph `H` on the
same vertex type having the same rooted `r`-neighborhoods as `G` is isomorphic to `G`. -/
def IsShotgunReconstructable (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ H : SimpleGraph V, G.SameNeighborhoods H r → Nonempty (G ≃g H)

/-- Definitional expansion of `SimpleGraph.IsShotgunReconstructable`. -/
lemma isShotgunReconstructable_def (G : SimpleGraph V) (r : ℕ) :
    G.IsShotgunReconstructable r =
      (∀ H : SimpleGraph V, G.SameNeighborhoods H r → Nonempty (G ≃g H)) :=
  rfl

/-- Characterization of `SimpleGraph.IsShotgunReconstructable`. -/
@[simp, grind =]
lemma isShotgunReconstructable_iff (G : SimpleGraph V) (r : ℕ) :
    G.IsShotgunReconstructable r ↔
      ∀ H : SimpleGraph V, G.SameNeighborhoods H r → Nonempty (G ≃g H) :=
  Iff.rfl

/-- A graph `G` is **exactly shotgun `r`-reconstructable** if every graph `H` on the same vertex
type with `G.SameNeighborhoods H r` equals `G`. -/
def IsExactShotgunReconstructable (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ H : SimpleGraph V, G.SameNeighborhoods H r → G = H

/-- Definitional expansion of `SimpleGraph.IsExactShotgunReconstructable`. -/
lemma isExactShotgunReconstructable_def (G : SimpleGraph V) (r : ℕ) :
    G.IsExactShotgunReconstructable r =
      (∀ H : SimpleGraph V, G.SameNeighborhoods H r → G = H) :=
  rfl

/-- Characterization of `SimpleGraph.IsExactShotgunReconstructable`. -/
@[simp, grind =]
lemma isExactShotgunReconstructable_iff (G : SimpleGraph V) (r : ℕ) :
    G.IsExactShotgunReconstructable r ↔
      ∀ H : SimpleGraph V, G.SameNeighborhoods H r → G = H :=
  Iff.rfl

/-- Exact shotgun `r`-reconstructability implies shotgun `r`-reconstructability up to
isomorphism. -/
lemma IsExactShotgunReconstructable.isShotgunReconstructable {G : SimpleGraph V} {r : ℕ}
    (h : G.IsExactShotgunReconstructable r) : G.IsShotgunReconstructable r := by
  intro H hNH
  have heq : G = H := h H hNH
  subst heq
  exact ⟨Iso.refl⟩

/-- Shotgun reconstructability up to isomorphism is monotone in the ball radius `r`. -/
lemma IsShotgunReconstructable.mono_radius {G : SimpleGraph V} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h : G.IsShotgunReconstructable r₁) : G.IsShotgunReconstructable r₂ :=
  fun H hNH ↦ h H (hNH.anti_radius hr)

/-- Exact shotgun reconstructability is monotone in the ball radius `r`. -/
lemma IsExactShotgunReconstructable.mono_radius {G : SimpleGraph V} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h : G.IsExactShotgunReconstructable r₁) : G.IsExactShotgunReconstructable r₂ :=
  fun H hNH ↦ h H (hNH.anti_radius hr)

private lemma isShotgunReconstructable_of_iso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (r : ℕ) (h₁ : G₁.IsShotgunReconstructable r) :
    G₂.IsShotgunReconstructable r := by
  intro HB hNH
  let HA : SimpleGraph V := HB.comap e
  let e' : HA ≃g HB := { toEquiv := e.toEquiv, map_rel_iff' := Iff.rfl }
  have he' : ∀ v : V, e'.symm (e v) = v := fun v ↦ e.symm_apply_apply v
  have hNHA : G₁.SameNeighborhoods HA r := fun v ↦
    (RootedBallIso.of_iso e v r).trans
      ((hNH (e v)).trans (by simpa only [he' v] using RootedBallIso.of_iso e'.symm (e v) r))
  obtain ⟨ψ⟩ := h₁ HA hNHA
  exact ⟨e.symm.trans (ψ.trans e')⟩

/-- Shotgun reconstructability up to isomorphism is invariant under graph isomorphism. -/
theorem Iso.isShotgunReconstructable_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (r : ℕ) :
    G₁.IsShotgunReconstructable r ↔ G₂.IsShotgunReconstructable r :=
  ⟨isShotgunReconstructable_of_iso e r, isShotgunReconstructable_of_iso e.symm r⟩

/-- Exact shotgun reconstructability is preserved under pullback along a vertex equivalence. -/
theorem IsExactShotgunReconstructable.comap_equiv {f : V ≃ W} {H : SimpleGraph W} {r : ℕ}
    (h : H.IsExactShotgunReconstructable r) :
    (H.comap f).IsExactShotgunReconstructable r := by
  intro G' hNH
  let H' : SimpleGraph W := G'.comap f.symm
  let e₁ : H.comap f ≃g H := { toEquiv := f, map_rel_iff' := Iff.rfl }
  let e₂ : G' ≃g H' := { toEquiv := f, map_rel_iff' := fun {a b} ↦ by simp [H'] }
  have hNHH : H.SameNeighborhoods H' r := fun w ↦ by
    have hv := hNH (f.symm w)
    have h1 : e₁.symm w = f.symm w := rfl
    have h2 : e₂ (f.symm w) = w := f.apply_symm_apply w
    have h₁ : RootedBallIso H w (H.comap f) (f.symm w) r := by
      simpa only [h1] using RootedBallIso.of_iso e₁.symm w r
    have h₂ : RootedBallIso G' (f.symm w) H' w r := by
      simpa only [h2] using RootedBallIso.of_iso e₂ (f.symm w) r
    exact h₁.trans (hv.trans h₂)
  have heq : H = H' := h H' hNHH
  ext u v
  have hmem := congrFun (congrFun (congrArg SimpleGraph.Adj heq) (f u)) (f v)
  simpa [H', comap_adj] using hmem

/-- Every finite graph of extended diameter at most `r` is shotgun `r`-reconstructable up to
isomorphism. -/
theorem isShotgunReconstructable_of_ediam_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : ℕ} (hd : G.ediam ≤ r) : G.IsShotgunReconstructable r := by
  intro H hNH
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v₀⟩⟩
  · refine ⟨⟨Equiv.equivOfIsEmpty V V, fun {a} ↦ IsEmpty.elim hE a⟩⟩
  · obtain ⟨e, _⟩ := hNH v₀
    have hballG : ∀ y : V, y ∈ G.metricBall v₀ r := fun _ ↦
      mem_metricBall_iff.mpr (edist_le_ediam.trans hd)
    let isoG : G ≃g G.induce (G.metricBall v₀ r) :=
      { toFun := fun y ↦ ⟨y, hballG y⟩, invFun := Subtype.val,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    let inj : V → V := fun y ↦ (e (isoG y) : V)
    have hsurj : Function.Surjective inj := Finite.injective_iff_surjective.mp fun a b hab ↦
      isoG.injective (e.injective (Subtype.ext hab))
    have hballH : ∀ w : V, w ∈ H.metricBall v₀ r := fun w ↦ by
      obtain ⟨y, hy⟩ := hsurj w; rw [← hy]; exact (e (isoG y)).2
    let isoH : H.induce (H.metricBall v₀ r) ≃g H :=
      { toFun := Subtype.val, invFun := fun w ↦ ⟨w, hballH w⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact ⟨isoG.trans (e.trans isoH)⟩

private def evenOddCliques : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ x % 2 = y % 2
  symm := ⟨fun _ _ ⟨hne, hmod⟩ ↦ ⟨hne.symm, hmod.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Infinite sharpness counterexample for `SimpleGraph.isShotgunReconstructable_of_ediam_le`:
`(⊤ : SimpleGraph ℕ)` has extended diameter at most `1` and admits a non-isomorphic graph `H` on
`ℕ` (two disjoint infinite cliques on even and odd integers) with the same `1`-neighborhoods. -/
theorem exists_not_isShotgunReconstructable_ediam_le_infinite :
    (⊤ : SimpleGraph ℕ).ediam ≤ 1 ∧
      ¬ (⊤ : SimpleGraph ℕ).IsShotgunReconstructable 1 ∧
      ∃ H : SimpleGraph ℕ,
        (⊤ : SimpleGraph ℕ).SameNeighborhoods H 1 ∧
          ¬ Nonempty ((⊤ : SimpleGraph ℕ) ≃g H) := by
  have hed : (⊤ : SimpleGraph ℕ).ediam ≤ 1 := by rw [ediam_top]
  have hNH : (⊤ : SimpleGraph ℕ).SameNeighborhoods evenOddCliques 1 := fun v ↦ by
    have hTopBall : ∀ y : ℕ, y ∈ (⊤ : SimpleGraph ℕ).metricBall v 1 := fun y ↦ by
      rw [mem_metricBall_iff]
      by_cases hy : y = v
      · simp [hy]
      · rw [edist_top_of_ne (Ne.symm hy)]; exact le_rfl
    have hHBall : ∀ y : ℕ, y ∈ evenOddCliques.metricBall v 1 ↔ y % 2 = v % 2 := fun y ↦ by
      rw [mem_metricBall_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq]
      refine ⟨fun h ↦ by rcases h with ⟨_, hmod⟩ | rfl <;> first | exact hmod.symm | rfl,
        fun hmod ↦ if hy : y = v then Or.inr hy.symm else Or.inl ⟨Ne.symm hy, hmod.symm⟩⟩
    let b : ℕ ≃ evenOddCliques.metricBall v 1 :=
      { toFun := fun k ↦ ⟨2 * k + v % 2, (hHBall _).mpr (by omega)⟩
        invFun := fun y ↦ y.1 / 2
        left_inv := fun k ↦ by dsimp; have : v % 2 < 2 := Nat.mod_lt v (by decide); omega
        right_inv := fun y ↦ Subtype.ext (by have hy := (hHBall y.1).mp y.2; dsimp; omega) }
    let e₀ : (⊤ : SimpleGraph ℕ).metricBall v 1 ≃ evenOddCliques.metricBall v 1 :=
      { toFun := fun x ↦ b x.1, invFun := fun y ↦ ⟨b.symm y, hTopBall _⟩,
        left_inv := fun x ↦ Subtype.ext (b.symm_apply_apply x.1),
        right_inv := fun y ↦ b.apply_symm_apply y }
    let u₀ : (⊤ : SimpleGraph ℕ).metricBall v 1 := ⟨v, (⊤ : SimpleGraph ℕ).self_mem_metricBall v 1⟩
    let w₀ : evenOddCliques.metricBall v 1 := ⟨v, evenOddCliques.self_mem_metricBall v 1⟩
    let eqv := e₀.trans (Equiv.swap (e₀ u₀) w₀)
    refine ⟨{
      toEquiv := eqv
      map_rel_iff' := by
        intro x y
        change (eqv x).1 ≠ (eqv y).1 ∧ (eqv x).1 % 2 = (eqv y).1 % 2 ↔ x.1 ≠ y.1
        have hmod : (eqv x).1 % 2 = (eqv y).1 % 2 :=
          ((hHBall (eqv x).1).mp (eqv x).2).trans ((hHBall (eqv y).1).mp (eqv y).2).symm
        have hne : (eqv x).1 ≠ (eqv y).1 ↔ x.1 ≠ y.1 := by
          rw [Subtype.val_injective.ne_iff, eqv.injective.ne_iff, ← Subtype.val_injective.ne_iff]
        simp [hmod, hne] }, by change (eqv u₀).1 = v; simp [eqv, w₀]⟩
  have hniso : ¬ Nonempty ((⊤ : SimpleGraph ℕ) ≃g evenOddCliques) := by
    rintro ⟨φ⟩
    have h01 : ∀ k : ℕ, k ≠ 0 → (φ k) % 2 = (φ 0) % 2 := fun k hk ↦
      (φ.map_rel_iff.mpr hk.symm).2.symm
    let target : ℕ := 1 - (φ 0) % 2
    obtain ⟨k, hk⟩ := φ.surjective target
    by_cases hk0 : k = 0
    · subst hk0; have hmod := congrArg (· % 2) hk; dsimp [target] at hmod; omega
    · have hmod := h01 k hk0; rw [hk] at hmod; dsimp [target] at hmod; omega
  refine ⟨hed, fun hrec ↦ hniso (hrec evenOddCliques hNH), evenOddCliques, hNH, hniso⟩

end Reconstructability

/-! ### 3. The Overlap Lemma and Constructive Overlap Reconstructor -/

section Overlap

variable {V : Type*}

private lemma exact_adj_of_pairwise_not_rootedBallIso {G H : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (huniq : ∀ ⦃v w : V⦄, v ≠ w → ¬ RootedBallIso G v G w (r - 1))
    (hNH : G.SameNeighborhoods H r) {u v : V} (huv : G.Adj u v) : H.Adj u v := by
  obtain ⟨e, he⟩ := hNH u
  have hv₁ : v ∈ G.metricBall u 1 := mem_metricBall_of_adj le_rfl huv
  have hres := RootedBallIso.restrict_le (by omega : 1 + (r - 1) ≤ r) e he hv₁
  let w : V := (e ⟨v, mem_metricBall_of_adj hr huv⟩ : V)
  have hw_adj : H.Adj u w := RootedBallIso.adj_of_iso hr e he huv
  have hGv_Gw : RootedBallIso G v G w (r - 1) :=
    hres.2.trans ((hNH w).mono_radius (Nat.sub_le r 1)).symm
  have hvw : v = w := by by_contra hne; exact huniq hne hGv_Gw
  rwa [hvw]

/-- **Mossel--Ross Overlap Lemma**: if `1 ≤ r` and all `(r - 1)`-balls of `G` are pairwise
non-isomorphic as rooted graphs, then `G` is exactly shotgun `r`-reconstructable. -/
theorem isExactShotgunReconstructable_of_pairwise_not_rootedBallIso {G : SimpleGraph V}
    {r : ℕ} (hr : 1 ≤ r)
    (huniq : ∀ ⦃v w : V⦄, v ≠ w → ¬ RootedBallIso G v G w (r - 1)) :
    G.IsExactShotgunReconstructable r := by
  intro H hNH
  have huniqH : ∀ ⦃v w : V⦄, v ≠ w → ¬ RootedBallIso H v H w (r - 1) := fun v w hne hiso ↦
    let hNH' := hNH.anti_radius (Nat.sub_le r 1)
    huniq hne ((hNH' v).trans (hiso.trans (hNH' w).symm))
  ext u v
  exact ⟨exact_adj_of_pairwise_not_rootedBallIso hr huniq hNH,
    exact_adj_of_pairwise_not_rootedBallIso hr huniqH hNH.symm⟩

/-- Directed overlap predicate between two rooted graphs `H₁` and `H₂`: there exists a neighbor
`x` of `H₁.root` whose `(r - 1)`-ball in `H₁` is rooted-isomorphic to the `(r - 1)`-ball of
`H₂` around `H₂.root`. -/
def overlapDir (r : ℕ) (H₁ H₂ : RootedGraph) : Prop :=
  ∃ x : H₁.base.V, H₁.base.graph.Adj H₁.root x ∧
    RootedBallIso H₁.base.graph x H₂.base.graph H₂.root (r - 1)

/-- Constructive overlap reconstructor from a family `N : V → RootedGraph` of rooted `r`-balls. -/
def overlapReconstruct (r : ℕ) (N : V → RootedGraph) : SimpleGraph V where
  Adj u v := u ≠ v ∧ overlapDir r (N u) (N v) ∧ overlapDir r (N v) (N u)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization of `SimpleGraph.overlapReconstruct`. -/
@[simp]
lemma overlapReconstruct_adj (r : ℕ) (N : V → RootedGraph) (u v : V) :
    (overlapReconstruct r N).Adj u v ↔
      u ≠ v ∧
        (∃ x : (N u).base.V, (N u).base.graph.Adj (N u).root x ∧
          RootedBallIso (N u).base.graph x (N v).base.graph (N v).root (r - 1)) ∧
        (∃ y : (N v).base.V, (N v).base.graph.Adj (N v).root y ∧
          RootedBallIso (N v).base.graph y (N u).base.graph (N u).root (r - 1)) :=
  Iff.rfl

private lemma rootedIso_neighbor_ball {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) {H : RootedGraph} {u : V}
    (φ : RootedIso H ((FiniteGraph.ofSimpleGraph G).rootedBall r u))
    {x : H.base.V} (hx : H.base.graph.Adj H.root x) :
    G.Adj u (φ x).1 ∧ RootedBallIso H.base.graph x G (φ x).1 (r - 1) := by
  obtain ⟨e, he, hval⟩ := rootedBallIso_of_rootedIso φ
  have hvalx := hval x (mem_metricBall_of_adj hr hx)
  have hadj : G.Adj u (φ x).1 := by simpa only [hvalx] using RootedBallIso.adj_of_iso hr e he hx
  have hres := RootedBallIso.restrict_le (by omega : 1 + (r - 1) ≤ r) e he
    (mem_metricBall_of_adj le_rfl hx)
  refine ⟨hadj, ?_⟩
  simpa only [hvalx] using hres.2

/-- Correctness of `SimpleGraph.overlapReconstruct`: whenever `1 ≤ r`, `(r - 1)`-balls of `G` are
pairwise non-isomorphic, and each `N v` is rooted-isomorphic to the closed `r`-ball of `G` around
`v`, we have `overlapReconstruct r N = G`. -/
theorem overlapReconstruct_eq_of_forall_isIso {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) {N : V → RootedGraph}
    (huniq : ∀ ⦃v w : V⦄, v ≠ w → ¬ RootedBallIso G v G w (r - 1))
    (hN : ∀ v : V, (N v).IsIso ((FiniteGraph.ofSimpleGraph G).rootedBall r v)) :
    overlapReconstruct r N = G := by
  have φ : ∀ v : V, RootedIso (N v) ((FiniteGraph.ofSimpleGraph G).rootedBall r v) :=
    fun v ↦ Classical.choice (RootedGraph.isIso_iff.mp (hN v))
  have hball : ∀ v : V, RootedBallIso (N v).base.graph (N v).root G v (r - 1) := fun v ↦ by
    obtain ⟨e, he, _⟩ := rootedBallIso_of_rootedIso (φ v)
    exact RootedBallIso.mono_radius (Nat.sub_le r 1) ⟨e, he⟩
  have hdir_of_adj : ∀ {u v : V}, G.Adj u v → overlapDir r (N u) (N v) := fun {u v} huv ↦ by
    have hvr : v ∈ G.closedBallFinset u r :=
      mem_closedBallFinset.mpr ((edist_eq_one_iff_adj.mpr huv).le.trans (Nat.cast_le.mpr hr))
    let x := (φ u).symm ⟨v, hvr⟩
    have hx := rootedIso_ball_adj_of_adj (φ u) hvr huv
    have hxv : (φ u x).1 = v := congrArg Subtype.val ((φ u).apply_symm_apply _)
    have hnb := (rootedIso_neighbor_ball hr (φ u) hx).2
    rw [hxv] at hnb
    exact ⟨x, hx, hnb.trans (hball v).symm⟩
  ext u v
  rw [overlapReconstruct_adj]
  constructor
  · rintro ⟨_, ⟨x, hx, hx_iso⟩, _⟩
    obtain ⟨huy, hxy⟩ := rootedIso_neighbor_ball hr (φ u) hx
    have hGy_Gv : RootedBallIso G (φ u x).1 G v (r - 1) :=
      hxy.symm.trans (hx_iso.trans (hball v))
    have hyv : (φ u x).1 = v := by by_contra hne; exact huniq hne hGy_Gv
    rwa [← hyv]
  · intro huv; exact ⟨huv.ne, hdir_of_adj huv, hdir_of_adj huv.symm⟩

end Overlap

/-! ### 4. Concrete `Fin 4` Two-Matching Benchmark Witness -/

section Matchings

/-- Perfect matching `{0, 1}, {2, 3}` on `Fin 4`. -/
def matchingZeroOne : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp_all⟩

/-- Adjacency characterization of `SimpleGraph.matchingZeroOne`. -/
@[simp]
lemma matchingZeroOne_adj (u v : Fin 4) :
    matchingZeroOne.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) :=
  Iff.rfl

instance : DecidableRel matchingZeroOne.Adj := fun u v ↦
  inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- Perfect matching `{0, 2}, {1, 3}` on `Fin 4`. -/
def matchingZeroTwo : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp_all⟩

/-- Adjacency characterization of `SimpleGraph.matchingZeroTwo`. -/
@[simp]
lemma matchingZeroTwo_adj (u v : Fin 4) :
    matchingZeroTwo.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) :=
  Iff.rfl

instance : DecidableRel matchingZeroTwo.Adj := fun u v ↦
  inferInstanceAs
    (Decidable ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)))

/-- The two `Fin 4` matchings `matchingZeroOne` and `matchingZeroTwo` are distinct graphs. -/
theorem matchingZeroOne_ne_matchingZeroTwo : matchingZeroOne ≠ matchingZeroTwo := by
  intro heq
  have hadj : matchingZeroOne.Adj 0 1 := by simp
  rw [heq] at hadj
  simp at hadj

private def matchingIsoSwap12 : matchingZeroOne ≃g matchingZeroTwo where
  toEquiv := Equiv.swap (1 : Fin 4) 2
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

private def matchingIsoSwap03 : matchingZeroOne ≃g matchingZeroTwo where
  toEquiv := Equiv.swap (0 : Fin 4) 3
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

/-- `matchingZeroOne` and `matchingZeroTwo` have the same rooted `r`-neighborhoods for every
radius `r : ℕ`. -/
theorem matchingZeroOne_sameNeighborhoods_matchingZeroTwo (r : ℕ) :
    matchingZeroOne.SameNeighborhoods matchingZeroTwo r := fun v ↦ by
  fin_cases v
  · exact RootedBallIso.of_iso matchingIsoSwap12 0 r
  · exact RootedBallIso.of_iso matchingIsoSwap03 1 r
  · exact RootedBallIso.of_iso matchingIsoSwap03 2 r
  · exact RootedBallIso.of_iso matchingIsoSwap12 3 r

/-- `matchingZeroOne` is shotgun `1`-reconstructable up to isomorphism: every `1`-regular graph on
`Fin 4` is isomorphic to `matchingZeroOne`. -/
theorem matchingZeroOne_isShotgunReconstructable_one :
    matchingZeroOne.IsShotgunReconstructable 1 := by
  classical
  intro H hNH
  have hdeg : ∀ v : Fin 4, H.degree v = 1 := fun v ↦ by
    have hdv := (hNH.degree_eq le_rfl v).symm
    have h1 : matchingZeroOne.degree v = 1 := by fin_cases v <;> decide
    rw [hdv, h1]
  choose mate hmate_adj hmate_uniq using fun v : Fin 4 ↦
    degree_eq_one_iff_existsUnique_adj.mp (hdeg v)
  have hmate_invol : ∀ v : Fin 4, mate (mate v) = v := fun v ↦
    (hmate_uniq (mate v) v (hmate_adj v).symm).symm
  have hmate_ne : ∀ v : Fin 4, mate v ≠ v := fun v ↦ (hmate_adj v).ne.symm
  let a : Fin 4 := mate 0
  have ha0 : a ≠ 0 := hmate_ne 0
  obtain ⟨b, hb0, hba⟩ : ∃ b : Fin 4, b ≠ 0 ∧ b ≠ a := by
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha_cases with h | h | h | h
    · exact absurd h ha0
    · exact ⟨2, by decide, by rw [h]; decide⟩
    · exact ⟨1, by decide, by rw [h]; decide⟩
    · exact ⟨1, by decide, by rw [h]; decide⟩
  let c : Fin 4 := mate b
  have hcb : c ≠ b := hmate_ne b
  have hc0 : c ≠ 0 := fun h0 ↦ hba (hmate_uniq 0 b (h0 ▸ (hmate_adj b).symm))
  have hca : c ≠ a := fun ha ↦
    hb0 ((hmate_uniq a b (ha ▸ (hmate_adj b).symm)).trans (hmate_invol 0))
  let f : Fin 4 → Fin 4 := fun i ↦ match i with | 0 => 0 | 1 => a | 2 => b | 3 => c
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
      first | rfl | exact absurd hij ha0 | exact absurd hij.symm ha0 |
        exact absurd hij hb0 | exact absurd hij.symm hb0 |
        exact absurd hij hc0 | exact absurd hij.symm hc0 |
        exact absurd hij hba | exact absurd hij.symm hba |
        exact absurd hij hca | exact absurd hij.symm hca |
        exact absurd hij hcb | exact absurd hij.symm hcb
  let eqv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hadj_iff : ∀ u v : Fin 4, H.Adj u v ↔ v = mate u := fun u v ↦
    ⟨fun h ↦ hmate_uniq u v h, fun h ↦ h ▸ hmate_adj u⟩
  refine ⟨{
    toEquiv := eqv
    map_rel_iff' := by
      intro i j
      change H.Adj (f i) (f j) ↔ matchingZeroOne.Adj i j
      have h0a : H.Adj 0 a := hmate_adj 0
      have hbc : H.Adj b c := hmate_adj b
      have hn0b : ¬ H.Adj 0 b := by rw [hadj_iff]; exact hba
      have hn0c : ¬ H.Adj 0 c := by rw [hadj_iff]; exact hca
      have hnab : ¬ H.Adj a b := by rw [hadj_iff, hmate_invol 0]; exact hb0
      have hnac : ¬ H.Adj a c := by rw [hadj_iff, hmate_invol 0]; exact hc0
      have hn0b' : ¬ H.Adj b 0 := fun h ↦ hn0b h.symm
      have hn0c' : ¬ H.Adj c 0 := fun h ↦ hn0c h.symm
      have hnab' : ¬ H.Adj b a := fun h ↦ hnab h.symm
      have hnac' : ¬ H.Adj c a := fun h ↦ hnac h.symm
      fin_cases i <;> fin_cases j <;>
        simp [f, h0a, h0a.symm, hbc, hbc.symm,
          hn0b, hn0c, hnab, hnac, hn0b', hn0c', hnab', hnac'] }⟩

/-- For every radius `r : ℕ`, `matchingZeroOne` fails exact shotgun `r`-reconstructability,
witnessed by `matchingZeroTwo`. -/
theorem matchingZeroOne_not_isExactShotgunReconstructable (r : ℕ) :
    ¬ matchingZeroOne.IsExactShotgunReconstructable r := fun h ↦
  matchingZeroOne_ne_matchingZeroTwo
    (h matchingZeroTwo (matchingZeroOne_sameNeighborhoods_matchingZeroTwo r))

end Matchings

end SimpleGraph
