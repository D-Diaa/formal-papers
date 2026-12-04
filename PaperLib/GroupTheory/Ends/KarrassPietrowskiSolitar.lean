module

public import PaperLib.GroupTheory.Ends.FiniteBassSerre

/-!
# Vertex Blowups of Finite Graphs of Groups

This module establishes the vertex-blowup theorem for finite graphs of groups
(`TauCeti.GraphOfGroups.exists_vertexBlowup_pi1Tree_mulEquiv`): replacing each vertex group `D_v`
of a finite connected graph of groups `𝒟` with finite edge groups by a finite connected graph of
finite groups `𝒢_v` yields an isomorphic fundamental group over a single finite connected graph
of finite groups.

## Main declarations

* `TauCeti.GraphOfGroups.exists_vertexBlowup_pi1Tree_mulEquiv`
-/

public section
open TauCeti
universe u v w x u' v' w' x'
namespace TauCeti.GraphOfGroups

section VertexBlowup

private theorem of_vertex_congr {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    (T : Set Γ.E) {v₁ v₂ : Γ.V} (hv : v₁ = v₂) (g : 𝔸.vertexGroup v₁) :
    π₁Tree.of T v₁ g = π₁Tree.of T v₂ (MulEquiv.cast (M := 𝔸.vertexGroup) hv g) := by
  subst hv; rfl

private def blowupGraph {Δ : SerreGraph.{u, v}} (Γ_v : Δ.V → SerreGraph.{u', v'})
    (u_e : ∀ e : Δ.E, (Γ_v (Δ.tgt e)).V) : SerreGraph.{max u u', max u v' v} where
  V := Σ v : Δ.V, (Γ_v v).V
  E := (Σ v : Δ.V, (Γ_v v).E) ⊕ Δ.E
  src := Sum.elim (fun p ↦ ⟨p.1, (Γ_v p.1).src p.2⟩)
    (fun e ↦ ⟨Δ.src e, Δ.tgt_rev e ▸ u_e (Δ.rev e)⟩)
  rev := Sum.elim (fun p ↦ .inl ⟨p.1, (Γ_v p.1).rev p.2⟩) (fun e ↦ .inr (Δ.rev e))
  rev_rev := by rintro (⟨v, f⟩ | e) <;> simp [(Γ_v _).rev_rev, Δ.rev_rev]
  rev_ne := by
    rintro (⟨v, f⟩ | e) h
    · exact (Γ_v v).rev_ne f (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2)
    · exact Δ.rev_ne e (Sum.inr.inj h)

private def blowupDarts {Δ : SerreGraph.{u, v}} (T₀ : Δ.SpanningTree)
    {Γ_v : Δ.V → SerreGraph.{u', v'}} (T_v : ∀ v : Δ.V, (Γ_v v).SpanningTree)
    (u_e : ∀ e : Δ.E, (Γ_v (Δ.tgt e)).V) : Set (blowupGraph Γ_v u_e).E :=
  { e' | match e' with
    | .inl ⟨v, f⟩ => f ∈ (T_v v).darts
    | .inr e => e ∈ T₀.darts }

private theorem blowupDarts_rev {Δ : SerreGraph.{u, v}} (T₀ : Δ.SpanningTree)
    {Γ_v : Δ.V → SerreGraph.{u', v'}} (T_v : ∀ v : Δ.V, (Γ_v v).SpanningTree)
    (u_e : ∀ e : Δ.E, (Γ_v (Δ.tgt e)).V) :
    ∀ e' ∈ blowupDarts T₀ T_v u_e, (blowupGraph Γ_v u_e).rev e' ∈ blowupDarts T₀ T_v u_e := by
  rintro (⟨v, f⟩ | e) he
  · exact (T_v v).rev_mem f he
  · exact T₀.rev_mem e he

private def blowupProjStep {Δ : SerreGraph.{u, v}} (T₀ : Δ.SpanningTree)
    {Γ_v : Δ.V → SerreGraph.{u', v'}} (T_v : ∀ v : Δ.V, (Γ_v v).SpanningTree)
    (u_e : ∀ e : Δ.E, (Γ_v (Δ.tgt e)).V)
    {y z : ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
      (blowupDarts_rev T₀ T_v u_e)).V}
    (d : ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
      (blowupDarts_rev T₀ T_v u_e)).toQuiver.Hom y z) :
    (Δ.restrict T₀.darts T₀.rev_mem).Path y.1 z.1 :=
  match hd : d.1.1 with
  | .inl _ =>
    have hst : y.1 = z.1 := by
      have hs := congrArg Sigma.fst d.2.1
      have ht := congrArg Sigma.fst d.2.2
      dsimp [SerreGraph.restrict, blowupGraph, SerreGraph.tgt, SerreGraph.src] at hs ht
      rw [hd] at hs ht
      exact hs.symm.trans ht
    hst ▸ Quiver.Path.nil
  | .inr e =>
    have heT : e ∈ T₀.darts := by
      have h := d.1.2; dsimp [blowupDarts] at h; rw [hd] at h; exact h
    have hsrc : Δ.src e = y.1 := by
      have h := congrArg Sigma.fst d.2.1
      dsimp [SerreGraph.restrict, blowupGraph, SerreGraph.src] at h; rw [hd] at h; exact h
    have htgt : Δ.tgt e = z.1 := by
      have h := congrArg Sigma.fst d.2.2
      dsimp [SerreGraph.restrict, blowupGraph, SerreGraph.tgt, SerreGraph.src] at h
      rw [hd] at h; exact (Δ.src_rev e).symm.trans h
    Quiver.Path.nil.cons ⟨⟨e, heT⟩, hsrc, htgt⟩

private def blowupProjPath {Δ : SerreGraph.{u, v}} (T₀ : Δ.SpanningTree)
    {Γ_v : Δ.V → SerreGraph.{u', v'}} (T_v : ∀ v : Δ.V, (Γ_v v).SpanningTree)
    (u_e : ∀ e : Δ.E, (Γ_v (Δ.tgt e)).V) :
    ∀ {a b : ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
      (blowupDarts_rev T₀ T_v u_e)).V},
      ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
        (blowupDarts_rev T₀ T_v u_e)).Path a b →
        (Δ.restrict T₀.darts T₀.rev_mem).Path a.1 b.1
  | _, _, .nil => Quiver.Path.nil
  | _, _, .cons q d => (blowupProjPath T₀ T_v u_e q).comp (blowupProjStep T₀ T_v u_e d)

private theorem blowupProjPath_comp {Δ : SerreGraph.{u, v}} (T₀ : Δ.SpanningTree)
    {Γ_v : Δ.V → SerreGraph.{u', v'}} (T_v : ∀ v : Δ.V, (Γ_v v).SpanningTree)
    (u_e : ∀ e : Δ.E, (Γ_v (Δ.tgt e)).V)
    {a b c : ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
      (blowupDarts_rev T₀ T_v u_e)).V}
    (r₁ : ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
      (blowupDarts_rev T₀ T_v u_e)).Path a b)
    (r₂ : ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
      (blowupDarts_rev T₀ T_v u_e)).Path b c) :
    blowupProjPath T₀ T_v u_e (r₁.comp r₂) =
      (blowupProjPath T₀ T_v u_e r₁).comp (blowupProjPath T₀ T_v u_e r₂) := by
  induction r₂ with
  | nil => rw [Quiver.Path.comp_nil, blowupProjPath.eq_1, Quiver.Path.comp_nil]
  | cons r₂ d ih =>
    rw [Quiver.Path.comp_cons, blowupProjPath.eq_2, blowupProjPath.eq_2, ih, Quiver.Path.comp_assoc]

private theorem blowupProjPath_cons_inl {Δ : SerreGraph.{u, v}} (T₀ : Δ.SpanningTree)
    {Γ_v : Δ.V → SerreGraph.{u', v'}} (T_v : ∀ v : Δ.V, (Γ_v v).SpanningTree)
    (u_e : ∀ e : Δ.E, (Γ_v (Δ.tgt e)).V)
    {a y z : ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
      (blowupDarts_rev T₀ T_v u_e)).V}
    (q : ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
      (blowupDarts_rev T₀ T_v u_e)).Path a y)
    (d : ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
      (blowupDarts_rev T₀ T_v u_e)).toQuiver.Hom y z)
    {p : Σ v : Δ.V, (Γ_v v).E} (hd : d.1.1 = .inl p) (hyz : y.1 = z.1) :
    blowupProjPath T₀ T_v u_e (q.cons d) = hyz ▸ blowupProjPath T₀ T_v u_e q := by
  have hstep : blowupProjStep T₀ T_v u_e d = hyz ▸ Quiver.Path.nil := by
    unfold blowupProjStep
    split <;> rename_i heq
    · rfl
    · rw [hd] at heq; cases heq
  rw [blowupProjPath.eq_2, hstep]
  rcases y with ⟨vy, uy⟩
  rcases z with ⟨vz, uz⟩
  dsimp at hyz
  subst hyz
  rfl

private theorem blowupProjPath_cons_inr {Δ : SerreGraph.{u, v}} (T₀ : Δ.SpanningTree)
    {Γ_v : Δ.V → SerreGraph.{u', v'}} (T_v : ∀ v : Δ.V, (Γ_v v).SpanningTree)
    (u_e : ∀ e : Δ.E, (Γ_v (Δ.tgt e)).V)
    {a y z : ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
      (blowupDarts_rev T₀ T_v u_e)).V}
    (q : ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
      (blowupDarts_rev T₀ T_v u_e)).Path a y)
    (d : ((blowupGraph Γ_v u_e).restrict (blowupDarts T₀ T_v u_e)
      (blowupDarts_rev T₀ T_v u_e)).toQuiver.Hom y z)
    {e : Δ.E} (hd : d.1.1 = .inr e)
    (heT : e ∈ T₀.darts) (hsrc : Δ.src e = y.1) (htgt : Δ.tgt e = z.1) :
    blowupProjPath T₀ T_v u_e (q.cons d) =
      (blowupProjPath T₀ T_v u_e q).cons ⟨⟨e, heT⟩, hsrc, htgt⟩ := by
  have hstep : blowupProjStep T₀ T_v u_e d =
      (Quiver.Path.nil : (Δ.restrict T₀.darts T₀.rev_mem).Path _ _).cons
        ⟨⟨e, heT⟩, hsrc, htgt⟩ := by
    unfold blowupProjStep
    split <;> rename_i heq
    · rw [hd] at heq; cases heq
    · rw [hd] at heq; cases heq; rfl
  rw [blowupProjPath.eq_2, hstep]
  rfl

private def blowupSpanningTree {Δ : SerreGraph.{u, v}} (T₀ : Δ.SpanningTree)
    {Γ_v : Δ.V → SerreGraph.{u', v'}} (T_v : ∀ v : Δ.V, (Γ_v v).SpanningTree)
    (u_e : ∀ e : Δ.E, (Γ_v (Δ.tgt e)).V) : (blowupGraph Γ_v u_e).SpanningTree := by
  let Γ : SerreGraph.{max u u', max u v' v} := blowupGraph Γ_v u_e
  have h_eqRec_heq : ∀ {v₁ v₂ : Δ.V} (hv : v₁ = v₂) (u : (Γ_v v₁).V),
      HEq (hv ▸ u) u := by rintro v₁ v₂ rfl u; rfl
  have hΓ_tgt_inr : ∀ e : Δ.E, Γ.tgt (.inr e) = ⟨Δ.tgt e, u_e e⟩ := by
    intro e
    dsimp [SerreGraph.tgt, Γ, blowupGraph]
    have hs : Δ.src (Δ.rev e) = Δ.tgt e := Δ.src_rev e
    have hr : Δ.rev (Δ.rev e) = e := Δ.rev_rev e
    refine Sigma.ext hs ?_
    have h1 : HEq (Δ.tgt_rev (Δ.rev e) ▸ u_e (Δ.rev (Δ.rev e))) (u_e (Δ.rev (Δ.rev e))) :=
      h_eqRec_heq (Δ.tgt_rev (Δ.rev e)) (u_e (Δ.rev (Δ.rev e)))
    have h2 : HEq (u_e (Δ.rev (Δ.rev e))) (u_e e) := by rw [hr]
    exact h1.trans h2
  let T_darts : Set Γ.E := blowupDarts T₀ T_v u_e
  have hT_rev : ∀ e' ∈ T_darts, Γ.rev e' ∈ T_darts := blowupDarts_rev T₀ T_v u_e
  have h_fiber_path : ∀ (v : Δ.V) (u₁ u₂ : (Γ_v v).V),
      Nonempty ((Γ.restrict T_darts hT_rev).Path ⟨v, u₁⟩ ⟨v, u₂⟩) := by
    intro v u₁ u₂
    let rec liftPath : ∀ {a b : (Γ_v v).V},
        ((Γ_v v).restrict (T_v v).darts (T_v v).rev_mem).Path a b →
          (Γ.restrict T_darts hT_rev).Path ⟨v, a⟩ ⟨v, b⟩
      | _, _, .nil => .nil
      | a, b, .cons p d =>
        have hsrc : ((Γ.restrict T_darts hT_rev).src ⟨.inl ⟨v, d.1.1⟩, d.1.2⟩) =
            ⟨v, ((Γ_v v).restrict (T_v v).darts (T_v v).rev_mem).src d.1⟩ := rfl
        have htgt : ((Γ.restrict T_darts hT_rev).tgt ⟨.inl ⟨v, d.1.1⟩, d.1.2⟩) =
            ⟨v, ((Γ_v v).restrict (T_v v).darts (T_v v).rev_mem).tgt d.1⟩ := rfl
        have hstep : (Γ.restrict T_darts hT_rev).Path
            ⟨v, ((Γ_v v).restrict (T_v v).darts (T_v v).rev_mem).src d.1⟩
            ⟨v, ((Γ_v v).restrict (T_v v).darts (T_v v).rev_mem).tgt d.1⟩ :=
          Quiver.Path.nil.cons ⟨⟨.inl ⟨v, d.1.1⟩, d.1.2⟩, hsrc, htgt⟩
        have hsrc_v : (⟨v, ((Γ_v v).restrict (T_v v).darts (T_v v).rev_mem).src d.1⟩ :
            (Γ.restrict T_darts hT_rev).V) = ⟨v, _⟩ :=
          congrArg (Sigma.mk v) d.2.1
        have htgt_v : (⟨v, ((Γ_v v).restrict (T_v v).darts (T_v v).rev_mem).tgt d.1⟩ :
            (Γ.restrict T_darts hT_rev).V) = ⟨v, b⟩ :=
          congrArg (Sigma.mk v) d.2.2
        (liftPath p).comp (hsrc_v ▸ htgt_v ▸ hstep)
    obtain ⟨p⟩ :=
      (((Γ_v v).restrict (T_v v).darts (T_v v).rev_mem).preconnected_iff.mp
        (((Γ_v v).restrict (T_v v).darts (T_v v).rev_mem).connected_iff.mp
          (T_v v).isTree.connected).2) u₁ u₂
    exact ⟨liftPath p⟩
  have hΓT_conn : (Γ.restrict T_darts hT_rev).Connected := by
    obtain ⟨⟨v₀⟩, _⟩ := (Δ.restrict T₀.darts T₀.rev_mem).connected_iff.mp T₀.isTree.connected
    obtain ⟨⟨u₀⟩, _⟩ :=
      ((Γ_v v₀).restrict (T_v v₀).darts (T_v v₀).rev_mem).connected_iff.mp (T_v v₀).isTree.connected
    refine (Γ.restrict T_darts hT_rev).connected_iff.mpr
      ⟨⟨⟨v₀, u₀⟩⟩, (Γ.restrict T_darts hT_rev).preconnected_iff.mpr fun x y ↦ ?_⟩
    obtain ⟨q₀⟩ :=
      ((Δ.restrict T₀.darts T₀.rev_mem).preconnected_iff.mp
        ((Δ.restrict T₀.darts T₀.rev_mem).connected_iff.mp T₀.isTree.connected).2) x.1 y.1
    have h_base : ∀ {v₁ v₂ : Δ.V} (q : (Δ.restrict T₀.darts T₀.rev_mem).Path v₁ v₂)
        (u₁ : (Γ_v v₁).V) (u₂ : (Γ_v v₂).V),
        Nonempty ((Γ.restrict T_darts hT_rev).Path ⟨v₁, u₁⟩ ⟨v₂, u₂⟩) := by
      intro v₁ v₂ q
      induction q with
      | nil => intro u₁ u₂; exact h_fiber_path v₁ u₁ u₂
      | @cons b c q d ih =>
        intro u₁ u₂
        let hu_src : (Γ_v b).V := ((Δ.tgt_rev d.1.1).trans d.2.1) ▸ u_e (Δ.rev d.1.1)
        obtain ⟨p₁⟩ := ih u₁ hu_src
        have hsrc_e : (Γ.restrict T_darts hT_rev).src ⟨.inr d.1.1, d.1.2⟩ = ⟨b, hu_src⟩ :=
          Sigma.ext d.2.1
            ((h_eqRec_heq (Δ.tgt_rev d.1.1) (u_e (Δ.rev d.1.1))).trans
              (h_eqRec_heq ((Δ.tgt_rev d.1.1).trans d.2.1) (u_e (Δ.rev d.1.1))).symm)
        let hu_tgt : (Γ_v c).V := (d.2.2 : Δ.tgt d.1.1 = c) ▸ u_e d.1.1
        have htgt_e : (Γ.restrict T_darts hT_rev).tgt ⟨.inr d.1.1, d.1.2⟩ = ⟨c, hu_tgt⟩ :=
          (hΓ_tgt_inr d.1.1).trans
            (Sigma.ext d.2.2 (h_eqRec_heq (d.2.2 : Δ.tgt d.1.1 = c) (u_e d.1.1)).symm)
        let step : (Γ.restrict T_darts hT_rev).toQuiver.Hom ⟨b, hu_src⟩ ⟨c, hu_tgt⟩ :=
          ⟨⟨.inr d.1.1, d.1.2⟩, hsrc_e, htgt_e⟩
        obtain ⟨p₂⟩ := h_fiber_path c hu_tgt u₂
        exact ⟨(p₁.cons step).comp p₂⟩
    exact h_base q₀ x.2 y.2
  have hΓT_acyc : (Γ.restrict T_darts hT_rev).IsAcyclic := by
    refine (Γ.restrict T_darts hT_rev).isAcyclic_iff.mpr fun x₀ p hp ↦ ?_
    have h_no_inr : ∀ {a b : (Γ.restrict T_darts hT_rev).V}
        (q : (Γ.restrict T_darts hT_rev).Path a b),
        SerreGraph.Path.IsReduced (Γ.restrict T_darts hT_rev) q →
        (∀ d ∈ SerreGraph.Path.darts (Γ.restrict T_darts hT_rev) q, ∀ e : Δ.E, d.1 ≠ .inr e) →
        ∃ (hb : b.1 = a.1)
          (q_v : ((Γ_v a.1).restrict (T_v a.1).darts (T_v a.1).rev_mem).Path a.2 (hb ▸ b.2)),
          SerreGraph.Path.IsReduced ((Γ_v a.1).restrict (T_v a.1).darts (T_v a.1).rev_mem) q_v ∧
          q.length = q_v.length ∧
          ∀ (dl : T_darts) (dlv : (T_v a.1).darts),
            (SerreGraph.Path.darts (Γ.restrict T_darts hT_rev) q).getLast? = some dl →
            (SerreGraph.Path.darts ((Γ_v a.1).restrict (T_v a.1).darts (T_v a.1).rev_mem)
              q_v).getLast? = some dlv →
            dl.1 = .inl ⟨a.1, dlv.1⟩ := by
      intro a b q hq_red hno
      induction q with
      | nil =>
        exact ⟨rfl, .nil, SerreGraph.Path.isReduced_nil _ _, rfl, fun _ _ h _ ↦ by simp at h⟩
      | @cons y z q d ih =>
        obtain ⟨hy, q_v, hqv_red, hlen, hlast⟩ :=
          ih (hq_red.of_cons (Γ.restrict T_darts hT_rev)) fun d' hd' ↦ hno d' (by simp [hd'])
        cases hd : d.1.1 with
        | inr e => exact False.elim (hno d.1 (by simp) e hd)
        | inl p =>
          rcases p with ⟨v, f⟩
          have hv : v = a.1 := by
            have h1 : y.1 = v := by
              have := congrArg Sigma.fst d.2.1
              dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.src] at this
              rw [hd] at this; exact this.symm
            exact h1.symm.trans hy
          subst hv
          have hz : z.1 = a.1 := by
            have := congrArg Sigma.fst d.2.2
            dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.tgt, SerreGraph.src] at this
            rw [hd] at this; exact this.symm
          have hfT : f ∈ (T_v a.1).darts := by
            have h := d.1.2; dsimp [T_darts, blowupDarts] at h; rw [hd] at h; exact h
          rcases y with ⟨yv, yu⟩
          dsimp at hy
          subst hy
          dsimp only at q_v
          rcases z with ⟨zv, zu⟩
          dsimp at hz
          subst hz
          have hsrc_f : (Γ_v a.1).src f = yu := by
            have h1 := d.2.1
            dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.src] at h1; rw [hd] at h1
            exact eq_of_heq (Sigma.mk.inj h1).2
          have htgt_f : (Γ_v a.1).tgt f = zu := by
            have h1 := d.2.2
            dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.tgt, SerreGraph.src] at h1
            rw [hd] at h1
            exact eq_of_heq (Sigma.mk.inj h1).2
          let df : ((Γ_v a.1).restrict (T_v a.1).darts (T_v a.1).rev_mem).toQuiver.Hom yu zu :=
            ⟨⟨f, hfT⟩, hsrc_f, htgt_f⟩
          refine ⟨rfl, q_v.cons df, ?_, congrArg (· + 1) hlen, fun dl dlv hdl hdlv ↦ ?_⟩
          · cases q_v with
            | nil => exact SerreGraph.Path.isReduced_toPath _ df
            | cons q₀_v df₀ =>
              refine (SerreGraph.Path.isReduced_cons_cons _ q₀_v df₀ df).mpr ⟨hqv_red, ?_⟩
              have hq_cons : ∀ {p₁ p₂ : (Γ.restrict T_darts hT_rev).V}
                  (r : (Γ.restrict T_darts hT_rev).Path p₁ p₂)
                  (hr_pos : 0 < r.length)
                  (hr_last : ∀ (dl : T_darts),
                    (SerreGraph.Path.darts (Γ.restrict T_darts hT_rev) r).getLast? = some dl →
                    dl.1 = .inl ⟨a.1, df₀.1.1⟩)
                  (d' : (Γ.restrict T_darts hT_rev).toQuiver.Hom p₂ ⟨a.1, zu⟩)
                  (hd' : d'.1.1 = .inl ⟨a.1, f⟩)
                  (hrd_red : SerreGraph.Path.IsReduced (Γ.restrict T_darts hT_rev) (r.cons d')),
                  df.1 ≠ ((Γ_v a.1).restrict (T_v a.1).darts (T_v a.1).rev_mem).rev df₀.1 := by
                intro p₁ p₂ r hr_pos hr_last d' hd' hrd_red hrev
                cases r with
                | nil => simp at hr_pos
                | @cons w _ q₀ d₀ =>
                  have hd₀_eq := hr_last d₀.1
                    (by simp [SerreGraph.Path.darts_cons])
                  have hnot_rev := ((SerreGraph.Path.isReduced_cons_cons
                    (Γ.restrict T_darts hT_rev) q₀ d₀ d').mp hrd_red).2
                  apply hnot_rev
                  apply Subtype.ext
                  dsimp [SerreGraph.restrict]
                  rw [hd', hd₀_eq]
                  have hf_eq : f = (Γ_v a.1).rev df₀.1.1 := congrArg Subtype.val hrev
                  rw [hf_eq]
                  dsimp [Γ, blowupGraph]
              refine hq_cons q (by rw [hlen]; simp)
                (fun dl hdl ↦ hlast dl df₀.1 hdl (by simp [SerreGraph.Path.darts_cons]))
                d hd hq_red
          · have hdl1 : d.1.1 = dl.1 := by
              have hdc := SerreGraph.Path.darts_cons (Γ.restrict T_darts hT_rev) q d
              rw [hdc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil d.1 [])] at hdl
              exact congrArg Subtype.val (Option.some_injective _ hdl)
            have hdlv1 : df.1.1 = dlv.1 := by
              rw [SerreGraph.Path.darts_cons,
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil df.1 [])] at hdlv
              exact congrArg Subtype.val (Option.some_injective _ hdlv)
            rw [← hdl1, ← hdlv1]
            exact hd
    have h_proj_no_inr : ∀ {a b : (Γ.restrict T_darts hT_rev).V}
        (q : (Γ.restrict T_darts hT_rev).Path a b) (hab : a.1 = b.1),
        (∀ d ∈ SerreGraph.Path.darts (Γ.restrict T_darts hT_rev) q, ∀ e : Δ.E, d.1 ≠ .inr e) →
        blowupProjPath T₀ T_v u_e q = hab ▸ Quiver.Path.nil := by
      intro a b q
      induction q with
      | nil =>
        intro hab _
        have h : hab = rfl := Subsingleton.elim _ _
        cases h
        rw [blowupProjPath.eq_1]
      | @cons y z q d ih =>
        intro hab hno
        cases hd : d.1.1 with
        | inr e => exact False.elim (hno d.1 (by simp) e hd)
        | inl p =>
          have hyz : y.1 = z.1 := by
            have hs := congrArg Sigma.fst d.2.1
            have ht := congrArg Sigma.fst d.2.2
            dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.tgt, SerreGraph.src] at hs ht
            rw [hd] at hs ht
            exact hs.symm.trans ht
          rw [blowupProjPath_cons_inl T₀ T_v u_e q d hd hyz]
          rw [ih (hab.trans hyz.symm) fun d' hd' ↦ hno d' (by simp [hd'])]
          rcases a with ⟨va, ua⟩
          rcases y with ⟨vy, uy⟩
          rcases z with ⟨vz, uz⟩
          dsimp at hab hyz
          subst hab hyz
          rfl
    have h_decomp_inr : ∀ {a b : (Γ.restrict T_darts hT_rev).V}
        (q : (Γ.restrict T_darts hT_rev).Path a b),
        (∀ d ∈ SerreGraph.Path.darts (Γ.restrict T_darts hT_rev) q, ∀ e : Δ.E, d.1 ≠ .inr e) ∨
        ∃ (c₁ c₂ : (Γ.restrict T_darts hT_rev).V)
          (q₁ : (Γ.restrict T_darts hT_rev).Path a c₁)
          (d_last : (Γ.restrict T_darts hT_rev).toQuiver.Hom c₁ c₂)
          (q₂ : (Γ.restrict T_darts hT_rev).Path c₂ b) (e_last : Δ.E),
          q = (q₁.cons d_last).comp q₂ ∧ d_last.1.1 = .inr e_last ∧
          ∀ d ∈ SerreGraph.Path.darts (Γ.restrict T_darts hT_rev) q₂, ∀ e : Δ.E, d.1 ≠ .inr e := by
      intro a b q
      induction q with
      | nil => exact .inl fun d hd _ ↦ by simp at hd
      | @cons y z q d ih =>
        cases hd : d.1.1 with
        | inr e =>
          exact .inr ⟨y, z, q, d, .nil, e, rfl, hd, fun d' hd' _ ↦ by simp at hd'⟩
        | inl p =>
          rcases ih with hno | ⟨c₁, c₂, q₁, d_last, q₂, e_last, rfl, hlast, hno₂⟩
          · left
            intro d' hd' e
            rw [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hd'
            rcases hd' with hd' | rfl
            · exact hno d' hd' e
            · rw [hd]; intro h; cases h
          · right
            refine ⟨c₁, c₂, q₁, d_last, q₂.cons d, e_last, ?_, hlast, fun d' hd' e ↦ ?_⟩
            · rw [Quiver.Path.comp_cons]
            · rw [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hd'
              rcases hd' with hd' | rfl
              · exact hno₂ d' hd' e
              · rw [hd]; intro h; cases h
    by_cases hex_inr : ∃ d ∈ SerreGraph.Path.darts (Γ.restrict T_darts hT_rev) p,
        ∃ e : Δ.E, d.1 = .inr e
    · exfalso
      rcases hex_inr with ⟨d, hd, e, hde⟩
      have hproj_ne : blowupProjPath T₀ T_v u_e p ≠ Quiver.Path.nil := by
        have hlen_pos : ∀ {a b : (Γ.restrict T_darts hT_rev).V}
            (q : (Γ.restrict T_darts hT_rev).Path a b),
            ∀ d₀ ∈ SerreGraph.Path.darts (Γ.restrict T_darts hT_rev) q,
              (∃ e₀ : Δ.E, d₀.1 = .inr e₀) →
              0 < (blowupProjPath T₀ T_v u_e q).length := by
          intro a b q
          induction q with
          | nil => intro d₀ hd₀ _; simp at hd₀
          | @cons y z q d' ih =>
            intro d₀ hd₀ he₀
            rw [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hd₀
            rcases hd₀ with hd₀ | rfl
            · cases hd' : d'.1.1 with
              | inl p =>
                have hyz : y.1 = z.1 := by
                  have hs := congrArg Sigma.fst d'.2.1
                  have ht := congrArg Sigma.fst d'.2.2
                  dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.tgt, SerreGraph.src]
                    at hs ht
                  rw [hd'] at hs ht
                  exact hs.symm.trans ht
                rw [blowupProjPath_cons_inl T₀ T_v u_e q d' hd' hyz]
                rcases y with ⟨vy, uy⟩
                rcases z with ⟨vz, uz⟩
                dsimp at hyz
                subst hyz
                exact ih d₀ hd₀ he₀
              | inr e' =>
                have heT : e' ∈ T₀.darts := by
                  have h := d'.1.2; dsimp [T_darts, blowupDarts] at h; rw [hd'] at h; exact h
                have hsrc : Δ.src e' = y.1 := by
                  have h := congrArg Sigma.fst d'.2.1
                  dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.src, Sum.elim_inr] at h
                  rw [hd'] at h; exact h
                have htgt : Δ.tgt e' = z.1 := by
                  have h := congrArg Sigma.fst d'.2.2
                  dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.tgt, SerreGraph.src,
                    Sum.elim_inr] at h
                  rw [hd'] at h; exact (Δ.src_rev e').symm.trans h
                rw [blowupProjPath_cons_inr T₀ T_v u_e q d' hd' heT hsrc htgt]
                simp
            · cases hd' : d'.1.1 with
              | inl p => rcases he₀ with ⟨e', he'⟩; rw [hd'] at he'; cases he'
              | inr e' =>
                have heT : e' ∈ T₀.darts := by
                  have h := d'.1.2; dsimp [T_darts, blowupDarts] at h; rw [hd'] at h; exact h
                have hsrc : Δ.src e' = y.1 := by
                  have h := congrArg Sigma.fst d'.2.1
                  dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.src, Sum.elim_inr] at h
                  rw [hd'] at h; exact h
                have htgt : Δ.tgt e' = z.1 := by
                  have h := congrArg Sigma.fst d'.2.2
                  dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.tgt, SerreGraph.src,
                    Sum.elim_inr] at h
                  rw [hd'] at h; exact (Δ.src_rev e').symm.trans h
                rw [blowupProjPath_cons_inr T₀ T_v u_e q d' hd' heT hsrc htgt]
                simp
        have hl := hlen_pos p d hd ⟨e, hde⟩
        intro hnil; rw [hnil] at hl; simp at hl
      have hnot_red : ¬ SerreGraph.Path.IsReduced
          (Δ.restrict T₀.darts T₀.rev_mem) (blowupProjPath T₀ T_v u_e p) :=
        fun hr ↦ hproj_ne (T₀.isTree.eq_nil_of_isReduced _ _ hr)
      have h_red_cast : ∀ {v₁ v₂ v₃ : (Δ.restrict T₀.darts T₀.rev_mem).V} (hv : v₂ = v₃)
          (r : (Δ.restrict T₀.darts T₀.rev_mem).Path v₁ v₂),
          SerreGraph.Path.IsReduced (Δ.restrict T₀.darts T₀.rev_mem) r →
          SerreGraph.Path.IsReduced (Δ.restrict T₀.darts T₀.rev_mem) (hv ▸ r) := by
        rintro v₁ v₂ v₃ rfl r hr; exact hr
      have h_no_cancel : ∀ {a b : (Γ.restrict T_darts hT_rev).V}
          (q : (Γ.restrict T_darts hT_rev).Path a b),
          SerreGraph.Path.IsReduced (Γ.restrict T_darts hT_rev) q →
          SerreGraph.Path.IsReduced
            (Δ.restrict T₀.darts T₀.rev_mem) (blowupProjPath T₀ T_v u_e q) := by
        intro a b q
        induction q with
        | nil =>
          intro _
          rw [blowupProjPath.eq_1]
          exact SerreGraph.Path.isReduced_nil _ _
        | @cons y z q d ih =>
          intro hq
          have ih_red := ih (hq.of_cons (Γ.restrict T_darts hT_rev))
          cases hd : d.1.1 with
          | inl p =>
            have hyz : y.1 = z.1 := by
              have hs := congrArg Sigma.fst d.2.1
              have ht := congrArg Sigma.fst d.2.2
              dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.tgt, SerreGraph.src] at hs ht
              rw [hd] at hs ht
              exact hs.symm.trans ht
            rw [blowupProjPath_cons_inl T₀ T_v u_e q d hd hyz]
            exact h_red_cast _ _ ih_red
          | inr e =>
            have heT : e ∈ T₀.darts := by
              have h := d.1.2; dsimp [T_darts, blowupDarts] at h; rw [hd] at h; exact h
            have hsrc : Δ.src e = y.1 := by
              have h := congrArg Sigma.fst d.2.1
              dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.src, Sum.elim_inr] at h
              rw [hd] at h; exact h
            have htgt : Δ.tgt e = z.1 := by
              have h := congrArg Sigma.fst d.2.2
              dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.tgt, SerreGraph.src,
                Sum.elim_inr] at h
              rw [hd] at h; exact (Δ.src_rev e).symm.trans h
            rw [blowupProjPath_cons_inr T₀ T_v u_e q d hd heT hsrc htgt]
            rcases h_decomp_inr q with hno | ⟨c₁, c₂, q₁, d_last, q₂, e_last, rfl, hlast, hno₂⟩
            · obtain ⟨hb, _, _, _, _⟩ := h_no_inr q (hq.of_cons (Γ.restrict T_darts hT_rev)) hno
              rcases y with ⟨vy, uy⟩
              rcases a with ⟨va, ua⟩
              dsimp at hb
              subst hb
              rw [h_proj_no_inr q rfl hno]
              exact SerreGraph.Path.isReduced_toPath _ _
            · obtain ⟨hb₂, q₂_v, hq₂_red, hlen₂, _⟩ :=
                h_no_inr q₂ ((hq.of_cons (Γ.restrict T_darts hT_rev)).of_comp_right
                  (Γ.restrict T_darts hT_rev)) hno₂
              rcases y with ⟨vy, uy⟩
              rcases c₂ with ⟨vc₂, uc₂⟩
              dsimp at hb₂
              subst hb₂
              have hproj_r : blowupProjPath T₀ T_v u_e ((q₁.cons d_last).comp q₂) =
                  blowupProjPath T₀ T_v u_e (q₁.cons d_last) := by
                rw [blowupProjPath_comp T₀ T_v u_e (q₁.cons d_last) q₂,
                  h_proj_no_inr q₂ rfl hno₂]
                rfl
              rw [hproj_r]
              have heT_last : e_last ∈ T₀.darts := by
                have h := d_last.1.2; dsimp [T_darts, blowupDarts] at h; rw [hlast] at h; exact h
              have hsrc_last : Δ.src e_last = c₁.1 := by
                have h := congrArg Sigma.fst d_last.2.1
                dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.src, Sum.elim_inr] at h
                rw [hlast] at h; exact h
              have htgt_last : Δ.tgt e_last = vy := by
                have h := congrArg Sigma.fst d_last.2.2
                dsimp [SerreGraph.restrict, Γ, blowupGraph, SerreGraph.tgt, SerreGraph.src,
                  Sum.elim_inr] at h
                rw [hlast] at h; exact (Δ.src_rev e_last).symm.trans h
              rw [blowupProjPath_cons_inr T₀ T_v u_e q₁ d_last hlast
                heT_last hsrc_last htgt_last]
              refine (SerreGraph.Path.isReduced_cons_cons _ _ _ _).mpr ⟨?_, fun hrev ↦ ?_⟩
              · have h1 := ih_red
                rw [hproj_r, blowupProjPath_cons_inr T₀ T_v u_e q₁ d_last hlast
                  heT_last hsrc_last htgt_last] at h1
                exact h1
              · have he_eq : e = Δ.rev e_last := congrArg Subtype.val hrev
                have hel0 : e_last = Δ.rev e :=
                  (Δ.rev_rev e_last).symm.trans (congrArg Δ.rev he_eq).symm
                have hc₂_eq : (⟨vy, uc₂⟩ : (Γ.restrict T_darts hT_rev).V) = ⟨vy, uy⟩ := by
                  have hc₂_val : (⟨vy, uc₂⟩ : (Γ.restrict T_darts hT_rev).V) =
                      ⟨Δ.tgt e_last, u_e e_last⟩ := by
                    have hd_tgt : Γ.tgt d_last.1.1 = ⟨vy, uc₂⟩ := d_last.2.2
                    rw [← hd_tgt, hlast]
                    exact hΓ_tgt_inr e_last
                  have hy_val : (⟨vy, uy⟩ : (Γ.restrict T_darts hT_rev).V) =
                      ⟨Δ.src e, Δ.tgt_rev e ▸ u_e (Δ.rev e)⟩ := by
                    have hd_src : Γ.src d.1.1 = ⟨vy, uy⟩ := d.2.1
                    rw [← hd_src, hd]
                    rfl
                  rw [hc₂_val, hy_val]
                  subst hel0
                  exact (Sigma.ext (Δ.tgt_rev e) (h_eqRec_heq (Δ.tgt_rev e) (u_e (Δ.rev e))).symm :
                    (⟨Δ.tgt (Δ.rev e), u_e (Δ.rev e)⟩ : Γ.V) =
                      ⟨Δ.src e, Δ.tgt_rev e ▸ u_e (Δ.rev e)⟩)
                have huc : uc₂ = uy := eq_of_heq (Sigma.mk.inj hc₂_eq).2
                subst huc
                have hq₂v_nil : q₂_v = Quiver.Path.nil :=
                  (T_v vy).isTree.eq_nil_of_isReduced _ _ hq₂_red
                have hq₂_nil : q₂ = Quiver.Path.nil := by
                  have hq₂0 : q₂.length = 0 := by rw [hlen₂, hq₂v_nil]; rfl
                  cases q₂ with
                  | nil => rfl
                  | cons _ _ => dsimp [Quiver.Path.length] at hq₂0; omega
                subst hq₂_nil
                change SerreGraph.Path.IsReduced
                  (Γ.restrict T_darts hT_rev) ((q₁.cons d_last).cons d) at hq
                have hnot_rev := ((SerreGraph.Path.isReduced_cons_cons
                  (Γ.restrict T_darts hT_rev) q₁ d_last d).mp hq).2
                apply hnot_rev
                apply Subtype.ext
                dsimp [SerreGraph.restrict, Γ, blowupGraph]
                rw [hd, hlast, hel0]
                simp
      exact hnot_red (h_no_cancel p hp)
    · push Not at hex_inr
      obtain ⟨hb, q_v, hqv_red, hlen, _⟩ := h_no_inr p hp hex_inr
      have hbr : hb = rfl := Subsingleton.elim _ _
      cases hbr
      have hq_nil : q_v = Quiver.Path.nil :=
        (T_v x₀.1).isTree.eq_nil_of_isReduced _ _ hqv_red
      have hlen0 : q_v.length = 0 := by
        cases q_v with
        | nil => rfl
        | cons _ _ => cases hq_nil
      have hp0 : p.length = 0 := hlen.trans hlen0
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp0
  exact ⟨T_darts, hT_rev, ((Γ.restrict T_darts hT_rev).isTree_iff).mpr ⟨hΓT_conn, hΓT_acyc⟩⟩

private theorem blowupSpanningTree_darts {Δ : SerreGraph.{u, v}} (T₀ : Δ.SpanningTree)
    {Γ_v : Δ.V → SerreGraph.{u', v'}} (T_v : ∀ v : Δ.V, (Γ_v v).SpanningTree)
    (u_e : ∀ e : Δ.E, (Γ_v (Δ.tgt e)).V) :
    (blowupSpanningTree T₀ T_v u_e).darts = blowupDarts T₀ T_v u_e := rfl

/-- **Vertex Blowup of a Finite Graph of Groups**: replacing every vertex group `D_v` of a finite
connected graph of groups `𝒟` with finite edge groups by a finite connected graph of finite groups
`𝒢_v` yields an isomorphic fundamental group over a single finite connected graph of finite
groups. -/
theorem exists_vertexBlowup_pi1Tree_mulEquiv
    {Δ : SerreGraph.{u, v}} [Finite Δ.V] [Finite Δ.E]
    (𝒟 : GraphOfGroups.{u, v, w, x} Δ) [∀ y : Δ.GeomEdge, Finite (𝒟.edgeGroup y)]
    (T₀ : Δ.SpanningTree)
    (Γ_v : Δ.V → SerreGraph.{u', v'}) [∀ v : Δ.V, Finite (Γ_v v).V] [∀ v : Δ.V, Finite (Γ_v v).E]
    (𝒢_v : ∀ v : Δ.V, GraphOfGroups.{u', v', w', x'} (Γ_v v))
    [∀ (v : Δ.V) (u : (Γ_v v).V), Finite ((𝒢_v v).vertexGroup u)]
    (T_v : ∀ v : Δ.V, (Γ_v v).SpanningTree)
    (iso_v : ∀ v : Δ.V, 𝒟.vertexGroup v ≃* π₁Tree (𝒢_v v) (T_v v).darts) :
    ∃ (Γ : SerreGraph.{max u u', max u v' v})
      (𝒢 : GraphOfGroups.{max u u', max u v' v, w', max x x'} Γ) (T : Γ.SpanningTree),
      Finite Γ.V ∧ Finite Γ.E ∧ (∀ v : Γ.V, Finite (𝒢.vertexGroup v)) ∧
        Nonempty (π₁Tree 𝒟 T₀.darts ≃* π₁Tree 𝒢 T.darts) := by
  classical
  have hfin_edge_hom : ∀ e : Δ.E, Finite ((iso_v (Δ.tgt e)).toMonoidHom.comp (𝒟.ω e)).range :=
    fun e ↦ Set.finite_coe_iff.mpr (Set.finite_range _)
  let conjData : ∀ e : Δ.E, Σ' (u_e : (Γ_v (Δ.tgt e)).V)
      (c_e : π₁Tree (𝒢_v (Δ.tgt e)) (T_v (Δ.tgt e)).darts),
      ∀ z : 𝒟.edgeGroup (Δ.toGeomEdge e),
        c_e * iso_v (Δ.tgt e) (𝒟.ω e z) * c_e⁻¹ ∈ (π₁Tree.of (T_v (Δ.tgt e)).darts u_e).range :=
    fun e ↦
      let _ := hfin_edge_hom e
      let ex := π₁Tree.exists_conj_le_range_of_of_finite (T_v (Δ.tgt e))
        ((iso_v (Δ.tgt e)).toMonoidHom.comp (𝒟.ω e)).range
      ⟨ex.choose, ex.choose_spec.choose, fun z ↦ ex.choose_spec.choose_spec _ ⟨z, rfl⟩⟩
  let u_e : ∀ e : Δ.E, (Γ_v (Δ.tgt e)).V := fun e ↦ (conjData e).1
  let c_e : ∀ e : Δ.E, π₁Tree (𝒢_v (Δ.tgt e)) (T_v (Δ.tgt e)).darts := fun e ↦ (conjData e).2.1
  have hj_spec : ∀ (e : Δ.E) (z : 𝒟.edgeGroup (Δ.toGeomEdge e)),
      π₁Tree.of (T_v (Δ.tgt e)).darts (u_e e) (((conjData e).2.2 z).choose) =
        c_e e * iso_v (Δ.tgt e) (𝒟.ω e z) * (c_e e)⁻¹ := fun e z ↦ ((conjData e).2.2 z).choose_spec
  let j_e : ∀ e : Δ.E, 𝒟.edgeGroup (Δ.toGeomEdge e) →* (𝒢_v (Δ.tgt e)).vertexGroup (u_e e) :=
    fun e ↦
      { toFun := fun z ↦ ((conjData e).2.2 z).choose
        map_one' := π₁Tree.of_injective (T_v (Δ.tgt e)) (u_e e)
          ((hj_spec e 1).trans (by rw [map_one, map_one, mul_one, mul_inv_cancel, map_one]))
        map_mul' := fun z₁ z₂ ↦ π₁Tree.of_injective (T_v (Δ.tgt e)) (u_e e) (by
          rw [hj_spec e (z₁ * z₂), map_mul, map_mul, map_mul, hj_spec e z₁, hj_spec e z₂]
          group) }
  have hj_inj : ∀ e : Δ.E, Function.Injective (j_e e) := by
    intro e z₁ z₂ h
    have h1 : c_e e * iso_v (Δ.tgt e) (𝒟.ω e z₁) * (c_e e)⁻¹ =
        c_e e * iso_v (Δ.tgt e) (𝒟.ω e z₂) * (c_e e)⁻¹ := by
      rw [← hj_spec e z₁, ← hj_spec e z₂]
      exact congrArg (π₁Tree.of (T_v (Δ.tgt e)).darts (u_e e)) h
    exact 𝒟.ω_injective e ((iso_v (Δ.tgt e)).injective
      (mul_right_cancel (b := (c_e e)⁻¹)
        (mul_left_cancel (a := c_e e) (by simpa [mul_assoc] using h1))))
  let Γ : SerreGraph.{max u u', max u v' v} := blowupGraph Γ_v u_e
  have h_eqRec_heq : ∀ {v₁ v₂ : Δ.V} (hv : v₁ = v₂) (u : (Γ_v v₁).V),
      HEq (hv ▸ u) u := by rintro v₁ v₂ rfl u; rfl
  have hΓ_tgt_inr : ∀ e : Δ.E, Γ.tgt (.inr e) = ⟨Δ.tgt e, u_e e⟩ := by
    intro e
    dsimp [SerreGraph.tgt, Γ, blowupGraph]
    have hs : Δ.src (Δ.rev e) = Δ.tgt e := Δ.src_rev e
    have hr : Δ.rev (Δ.rev e) = e := Δ.rev_rev e
    refine Sigma.ext hs ?_
    have h1 : HEq (Δ.tgt_rev (Δ.rev e) ▸ u_e (Δ.rev (Δ.rev e))) (u_e (Δ.rev (Δ.rev e))) :=
      h_eqRec_heq (Δ.tgt_rev (Δ.rev e)) (u_e (Δ.rev (Δ.rev e)))
    have h2 : HEq (u_e (Δ.rev (Δ.rev e))) (u_e e) := by rw [hr]
    exact h1.trans h2
  let EdgeBundle := Σ' (G : Type (max x x')), Group G
  let edgeGroupRawBundle : Γ.E → EdgeBundle :=
    Sum.elim (fun p ↦ ⟨ULift.{x} ((𝒢_v p.1).edgeGroup ((Γ_v p.1).toGeomEdge p.2)), inferInstance⟩)
      (fun e ↦ ⟨ULift.{x'} (𝒟.edgeGroup (Δ.toGeomEdge e)), inferInstance⟩)
  have hedgeGroupRawBundle_rev : ∀ e' : Γ.E,
      edgeGroupRawBundle (Γ.rev e') = edgeGroupRawBundle e' := by
    rintro (⟨v, f⟩ | e)
    · dsimp only [edgeGroupRawBundle, Γ, blowupGraph, Sum.elim_inl]
      have h1 : (Γ_v v).toGeomEdge ((Γ_v v).rev f) = (Γ_v v).toGeomEdge f :=
        (Γ_v v).toGeomEdge_rev f
      generalize hy : (Γ_v v).toGeomEdge ((Γ_v v).rev f) = y at h1 ⊢
      subst h1
      rfl
    · dsimp only [edgeGroupRawBundle, Γ, blowupGraph, Sum.elim_inr]
      have h1 : Δ.toGeomEdge (Δ.rev e) = Δ.toGeomEdge e := Δ.toGeomEdge_rev e
      generalize hy : Δ.toGeomEdge (Δ.rev e) = y at h1 ⊢
      subst h1
      rfl
  let edgeGroupBundle : Γ.GeomEdge → EdgeBundle :=
    SerreGraph.GeomEdge.lift Γ edgeGroupRawBundle hedgeGroupRawBundle_rev
  let edgeGroupGeom : Γ.GeomEdge → Type (max x x') := fun y ↦ (edgeGroupBundle y).1
  let hedgeGroupGeom_group : ∀ y : Γ.GeomEdge, Group (edgeGroupGeom y) :=
    fun y ↦ (edgeGroupBundle y).2
  let h_raw_eq : ∀ e' : Γ.E, edgeGroupGeom (Γ.toGeomEdge e') = (edgeGroupRawBundle e').1 :=
    fun e' ↦ congrArg PSigma.fst
      (SerreGraph.GeomEdge.lift_toGeomEdge Γ edgeGroupRawBundle hedgeGroupRawBundle_rev e')
  let eEdge : ∀ e' : Γ.E, edgeGroupGeom (Γ.toGeomEdge e') ≃ (edgeGroupRawBundle e').1 :=
    fun e' ↦
      { toFun := cast (h_raw_eq e')
        invFun := cast (h_raw_eq e').symm
        left_inv := fun c ↦ cast_cast _ _ c
        right_inv := fun c ↦ cast_cast _ _ c }
  let h_bundle_equiv : ∀ (b₁ b₂ : EdgeBundle) (hb : b₁ = b₂),
      @MulEquiv b₁.1 b₂.1 b₁.2.toMul b₂.2.toMul :=
    fun b₁ b₂ hb ↦ hb ▸ @MulEquiv.refl b₁.1 b₁.2.toMul
  let eRawMul : ∀ e' : Γ.E,
      @MulEquiv (edgeGroupGeom (Γ.toGeomEdge e')) (edgeGroupRawBundle e').1
        (hedgeGroupGeom_group (Γ.toGeomEdge e')).toMul
        (edgeGroupRawBundle e').2.toMul :=
    fun e' ↦
      h_bundle_equiv (edgeGroupBundle (Γ.toGeomEdge e')) (edgeGroupRawBundle e')
        (SerreGraph.GeomEdge.lift_toGeomEdge Γ edgeGroupRawBundle hedgeGroupRawBundle_rev e')
  have h_bundle_equiv_eq_cast : ∀ (b₁ b₂ : EdgeBundle) (hb : b₁ = b₂) (x : b₁.1),
      h_bundle_equiv b₁ b₂ hb x = cast (congrArg PSigma.fst hb) x := by
    rintro b₁ b₂ rfl x; rfl
  have h_eRaw_eq_eEdge : ∀ (e' : Γ.E) (x : edgeGroupGeom (Γ.toGeomEdge e')),
      eRawMul e' x = eEdge e' x := fun e' x ↦
    h_bundle_equiv_eq_cast (edgeGroupBundle (Γ.toGeomEdge e')) (edgeGroupRawBundle e')
      (SerreGraph.GeomEdge.lift_toGeomEdge Γ edgeGroupRawBundle hedgeGroupRawBundle_rev e') x
  let toRawHom : ∀ e' : Γ.E,
      @MonoidHom (edgeGroupGeom (Γ.toGeomEdge e')) (edgeGroupRawBundle e').1
        (hedgeGroupGeom_group (Γ.toGeomEdge e')).toMulOneClass.toMulOne
        (edgeGroupRawBundle e').2.toMulOneClass.toMulOne :=
    fun e' ↦
      let : Group (edgeGroupRawBundle e').1 := (edgeGroupRawBundle e').2
      let : Group (edgeGroupGeom (Γ.toGeomEdge e')) := hedgeGroupGeom_group (Γ.toGeomEdge e')
      { toFun := eEdge e'
        map_one' := by
          rw [← h_eRaw_eq_eEdge]
          exact (eRawMul e').map_one
        map_mul' := fun c₁ c₂ ↦ by
          simp only [← h_eRaw_eq_eEdge]
          exact (eRawMul e').map_mul c₁ c₂ }
  have h_raw_inj : ∀ e' : Γ.E, Function.Injective (toRawHom e') :=
    fun e' ↦ (eEdge e').injective
  let fromRaw : ∀ e' : Γ.E, (edgeGroupRawBundle e').1 → edgeGroupGeom (Γ.toGeomEdge e') :=
    fun e' ↦ (eEdge e').symm
  let uliftInl : ∀ (v : Δ.V) (f : (Γ_v v).E),
      ULift.{x} ((𝒢_v v).edgeGroup ((Γ_v v).toGeomEdge f)) ≃*
        (𝒢_v v).edgeGroup ((Γ_v v).toGeomEdge f) := fun _ _ ↦
    { toFun := fun c ↦ c.down
      invFun := fun c ↦ ULift.up c
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let uliftInr : ∀ e : Δ.E,
      ULift.{x'} (𝒟.edgeGroup (Δ.toGeomEdge e)) ≃* 𝒟.edgeGroup (Δ.toGeomEdge e) := fun _ ↦
    { toFun := fun c ↦ c.down
      invFun := fun c ↦ ULift.up c
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let 𝒢 : GraphOfGroups.{max u u', max u v' v, w', max x x'} Γ :=
    { vertexGroup := fun p ↦ (𝒢_v p.1).vertexGroup p.2
      instGroupVertexGroup := fun p ↦ inferInstance
      edgeGroup := edgeGroupGeom
      instGroupEdgeGroup := hedgeGroupGeom_group
      ω := fun
        | .inl ⟨v, f⟩ =>
          ((𝒢_v v).ω f).comp ((uliftInl v f).toMonoidHom.comp (toRawHom (.inl ⟨v, f⟩)))
        | .inr e =>
          ((MulEquiv.cast (M := fun p : Γ.V ↦ (𝒢_v p.1).vertexGroup p.2)
            (hΓ_tgt_inr e).symm).toMonoidHom.comp (j_e e)).comp
            ((uliftInr e).toMonoidHom.comp (toRawHom (.inr e)))
      ω_injective := fun
        | .inl ⟨v, f⟩ =>
          ((𝒢_v v).ω_injective f).comp ((uliftInl v f).injective.comp (h_raw_inj (.inl ⟨v, f⟩)))
        | .inr e =>
          ((MulEquiv.cast (M := fun p : Γ.V ↦ (𝒢_v p.1).vertexGroup p.2)
            (hΓ_tgt_inr e).symm).injective.comp (hj_inj e)).comp
            ((uliftInr e).injective.comp (h_raw_inj (.inr e))) }
  let T_darts : Set Γ.E := blowupDarts T₀ T_v u_e
  let T : Γ.SpanningTree := blowupSpanningTree T₀ T_v u_e
  let ι_v : ∀ v : Δ.V, π₁Tree (𝒢_v v) (T_v v).darts →* π₁Tree 𝒢 T.darts := fun v ↦
    π₁Tree.lift
      (fun u ↦ π₁Tree.of (𝔸 := 𝒢) T.darts ⟨v, u⟩)
      (fun f ↦ π₁Tree.edge (𝔸 := 𝒢) T.darts (.inl ⟨v, f⟩))
      (fun f hf ↦ π₁Tree.edge_eq_one hf)
      (fun f ↦ π₁Tree.edge_rev (T := T.darts) (.inl ⟨v, f⟩))
      (fun f c ↦ by
        have hrel := π₁Tree.edge_mul_of_ω_mul_edge_inv (𝔸 := 𝒢) (T := T.darts)
          (e := .inl ⟨v, f⟩) (c := fromRaw (.inl ⟨v, f⟩) (ULift.up c))
        have h_lhs_eq : 𝒢.ω (.inl ⟨v, f⟩) (fromRaw (.inl ⟨v, f⟩) (ULift.up c)) =
            (𝒢_v v).ω f c := by
          dsimp [𝒢, toRawHom, uliftInl, fromRaw]
          exact congrArg ((𝒢_v v).ω f)
            (congrArg ULift.down ((eEdge (.inl ⟨v, f⟩)).apply_symm_apply (ULift.up c)))
        have h_rhs_eq : 𝒢.α (.inl ⟨v, f⟩) (fromRaw (.inl ⟨v, f⟩) (ULift.up c)) =
            (𝒢_v v).α f c := by
          rw [𝒢.α_apply (e := (.inl ⟨v, f⟩ : Γ.E))]
          have h_rev_in : 𝒢.ω (Γ.rev (.inl ⟨v, f⟩))
              (MulEquiv.cast (M := 𝒢.edgeGroup) (Γ.toGeomEdge_rev (.inl ⟨v, f⟩)).symm
                (fromRaw (.inl ⟨v, f⟩) (ULift.up c))) =
              (𝒢_v v).ω ((Γ_v v).rev f)
                (MulEquiv.cast (M := (𝒢_v v).edgeGroup)
                  ((Γ_v v).toGeomEdge_rev f).symm c) := by
            have h_ulift_cast_3_0' : ∀ {A B : Type x'} {C₁ C₂ : Type (max x x')}
                (hAB : A = B) (h1 : ULift.{x, x'} A = C₁) (h2 : C₁ = C₂)
                (h3 : C₂ = ULift.{x, x'} B) (a : A),
                cast h3 (cast h2 (cast h1 (ULift.up a))) = ULift.up (cast hAB a) := by
              rintro A B C₁ C₂ rfl h1 h2 h3 a
              subst h1; subst h2; rfl
            have h_step : ∀ (c₂ : 𝒢.edgeGroup (Γ.toGeomEdge (.inl ⟨v, (Γ_v v).rev f⟩)))
                (hc₂ : c₂ = MulEquiv.cast (M := 𝒢.edgeGroup)
                  (Γ.toGeomEdge_rev (.inl ⟨v, f⟩)).symm (fromRaw (.inl ⟨v, f⟩) (ULift.up c))),
                𝒢.ω (.inl ⟨v, (Γ_v v).rev f⟩) c₂ = (𝒢_v v).ω ((Γ_v v).rev f)
                  (MulEquiv.cast (M := (𝒢_v v).edgeGroup)
                    ((Γ_v v).toGeomEdge_rev f).symm c) := by
              intro c₂ hc₂
              subst hc₂
              dsimp [𝒢, toRawHom, uliftInl, eEdge, fromRaw]
              simp only [MulEquiv.cast_apply]
              exact congrArg ((𝒢_v v).ω ((Γ_v v).rev f))
                (congrArg ULift.down (h_ulift_cast_3_0' _ _ _ _ c))
            exact h_step _ rfl
          rw [h_rev_in, (𝒢_v v).α_apply]
          rfl
        rw [h_lhs_eq, h_rhs_eq] at hrel
        exact hrel)
  obtain ⟨⟨v₀⟩, _⟩ := (Δ.restrict T₀.darts T₀.rev_mem).connected_iff.mp T₀.isTree.connected
  let vertexCast : ∀ {v₁ v₂ : Δ.V} (hv : v₁ = v₂),
      π₁Tree (𝒢_v v₁) (T_v v₁).darts ≃* π₁Tree (𝒢_v v₂) (T_v v₂).darts := fun hv ↦
    MulEquiv.cast (M := fun v ↦ π₁Tree (𝒢_v v) (T_v v).darts) hv
  let cRev : ∀ e : Δ.E, π₁Tree (𝒢_v (Δ.src e)) (T_v (Δ.src e)).darts :=
    fun e ↦ vertexCast (Δ.tgt_rev e) (c_e (Δ.rev e))⁻¹
  have hcRev_rev : ∀ e : Δ.E, cRev (Δ.rev e) = vertexCast (Δ.src_rev e).symm (c_e e)⁻¹ := by
    intro e
    dsimp [cRev]
    have hcongr : ∀ {e₁ e₂ : Δ.E} (he : e₁ = e₂) (h1 : Δ.tgt e₁ = Δ.src (Δ.rev e))
        (h2 : Δ.tgt e₂ = Δ.src (Δ.rev e)),
        vertexCast h1 (c_e e₁)⁻¹ = vertexCast h2 (c_e e₂)⁻¹ := by
      rintro e₁ e₂ rfl h1 h2; rfl
    exact hcongr (Δ.rev_rev e) (Δ.tgt_rev (Δ.rev e)) (Δ.src_rev e).symm
  let γAux : ∀ {v : Δ.V}, Δ.Path v₀ v → π₁Tree 𝒢 T.darts :=
    @Quiver.Path.rec Δ.V Δ.toQuiver v₀ (fun v _ ↦ π₁Tree 𝒢 T.darts) 1
      fun {a b} _ d ih ↦ ih * ι_v (Δ.src d.1) (cRev d.1) * ι_v (Δ.tgt d.1) (c_e d.1)
  let δAux : ∀ {v : Δ.V}, Δ.Path v₀ v → π₁Tree 𝒟 T₀.darts :=
    @Quiver.Path.rec Δ.V Δ.toQuiver v₀ (fun v _ ↦ π₁Tree 𝒟 T₀.darts) 1
      fun {a b} _ d ih ↦
        π₁Tree.of T₀.darts (Δ.tgt d.1) ((iso_v (Δ.tgt d.1)).symm (c_e d.1)) *
          π₁Tree.of T₀.darts (Δ.src d.1) ((iso_v (Δ.src d.1)).symm (cRev d.1)) * ih
  let γ : Δ.V → π₁Tree 𝒢 T.darts := fun v ↦ γAux (T₀.path v₀ v)
  let δ : Δ.V → π₁Tree 𝒟 T₀.darts := fun v ↦ δAux (T₀.path v₀ v)
  have hι_congr : ∀ {v₁ v₂ : Δ.V} (hv : v₁ = v₂) (x : π₁Tree (𝒢_v v₁) (T_v v₁).darts),
      ι_v v₁ x = ι_v v₂ (vertexCast hv x) := by
    rintro v₁ v₂ rfl x; rfl
  have hOf_congr : ∀ {v₁ v₂ : Δ.V} (hv : v₁ = v₂) (x : π₁Tree (𝒢_v v₁) (T_v v₁).darts),
      π₁Tree.of T₀.darts v₁ ((iso_v v₁).symm x) =
        π₁Tree.of T₀.darts v₂ ((iso_v v₂).symm (vertexCast hv x)) := by
    rintro v₁ v₂ rfl x; rfl
  have hγ_step : ∀ e ∈ T₀.darts,
      γ (Δ.tgt e) = γ (Δ.src e) * ι_v (Δ.src e) (cRev e) * ι_v (Δ.tgt e) (c_e e) := by
    intro e heT
    rcases spanningTree_path_step T₀ v₀ heT with h1 | h2
    · change γAux (T₀.path v₀ (Δ.tgt e)) = _
      rw [h1]; dsimp [γAux]; rw [SerreGraph.dart_val Δ e]
    · have hγ_src : γ (Δ.src e) = γ (Δ.tgt e) *
          ι_v (Δ.src (Δ.rev e)) (cRev (Δ.rev e)) * ι_v (Δ.tgt (Δ.rev e)) (c_e (Δ.rev e)) := by
        dsimp [γ]; rw [h2]
      rw [hγ_src, hcRev_rev, (hι_congr (Δ.src_rev e).symm (c_e e)⁻¹).symm,
        (hι_congr (Δ.tgt_rev e) (c_e (Δ.rev e))⁻¹).symm, map_inv, map_inv]
      group
  have hδ_step : ∀ e ∈ T₀.darts,
      δ (Δ.tgt e) =
        π₁Tree.of T₀.darts (Δ.tgt e) ((iso_v (Δ.tgt e)).symm (c_e e)) *
          π₁Tree.of T₀.darts (Δ.src e) ((iso_v (Δ.src e)).symm (cRev e)) *
          δ (Δ.src e) := by
    intro e heT
    rcases spanningTree_path_step T₀ v₀ heT with h1 | h2
    · change δAux (T₀.path v₀ (Δ.tgt e)) = _
      rw [h1]; dsimp [δAux]; rw [SerreGraph.dart_val Δ e]
    · have hδ_src : δ (Δ.src e) =
          π₁Tree.of T₀.darts (Δ.tgt (Δ.rev e)) ((iso_v (Δ.tgt (Δ.rev e))).symm (c_e (Δ.rev e))) *
            π₁Tree.of T₀.darts (Δ.src (Δ.rev e)) ((iso_v (Δ.src (Δ.rev e))).symm (cRev (Δ.rev e))) *
            δ (Δ.tgt e) := by
        dsimp [δ]; rw [h2]
      rw [hδ_src, hcRev_rev, (hOf_congr (Δ.src_rev e).symm (c_e e)⁻¹).symm,
        (hOf_congr (Δ.tgt_rev e) (c_e (Δ.rev e))⁻¹).symm, map_inv, map_inv, map_inv, map_inv]
      group
  have h_ulift_cast_up : ∀ {A B : Type x} (hAB : A = B) (a : A),
      cast (congrArg ULift.{x', x} hAB) (ULift.up a) = ULift.up (cast hAB a) := by
    rintro A B rfl a; rfl
  have h_ulift_cast_3_2 : ∀ {A B : Type x} {C₁ C₂ D E : Type (max x x')}
      (hAB : A = B) (h1 : ULift.{x', x} A = C₁) (h2 : C₁ = C₂) (h3 : C₂ = D)
      (h4 : ULift.{x', x} B = E) (h5 : E = D) (a : A),
      cast h3 (cast h2 (cast h1 (ULift.up a))) = cast h5 (cast h4 (ULift.up (cast hAB a))) := by
    rintro A B C₁ C₂ D E rfl rfl rfl rfl rfl _ a; rfl
  let Ψ_v : ∀ v : Δ.V, 𝒟.vertexGroup v →* π₁Tree 𝒢 T.darts := fun v ↦
    (MulAut.conj (γ v)).toMonoidHom.comp ((ι_v v).comp (iso_v v).toMonoidHom)
  let Ψ_edge : Δ.E → π₁Tree 𝒢 T.darts := fun e ↦
    γ (Δ.src e) * ι_v (Δ.src e) (cRev e) *
      π₁Tree.edge T.darts (.inr e) * ι_v (Δ.tgt e) (c_e e) * (γ (Δ.tgt e))⁻¹
  let Ψ : π₁Tree 𝒟 T₀.darts →* π₁Tree 𝒢 T.darts :=
    π₁Tree.lift Ψ_v Ψ_edge
      (fun e heT ↦ by
        dsimp [Ψ_edge]
        rw [π₁Tree.edge_eq_one (𝔸 := 𝒢) (T := T.darts) (e := .inr e)
          (show (.inr e : Γ.E) ∈ T.darts from heT), mul_one, hγ_step e heT]
        group)
      (fun e ↦ by
        dsimp [Ψ_edge]
        have hedge_rev : π₁Tree.edge (𝔸 := 𝒢) T.darts (.inr (Δ.rev e)) =
            (π₁Tree.edge (𝔸 := 𝒢) T.darts (.inr e))⁻¹ :=
          π₁Tree.edge_rev (𝔸 := 𝒢) (T := T.darts) (.inr e)
        rw [hcRev_rev, hedge_rev, (hι_congr (Δ.src_rev e).symm (c_e e)⁻¹).symm,
          (hι_congr (Δ.tgt_rev e) (c_e (Δ.rev e))⁻¹).symm,
          congrArg γ (Δ.src_rev e), congrArg γ (Δ.tgt_rev e), map_inv, map_inv]
        group)
      (fun e z ↦ by
        dsimp [Ψ_edge, Ψ_v, MulAut.conj_apply]
        have h_conj_ω : π₁Tree.edge T.darts (.inr e) * ι_v (Δ.tgt e) (c_e e) *
            ι_v (Δ.tgt e) (iso_v (Δ.tgt e) (𝒟.ω e z)) * (ι_v (Δ.tgt e) (c_e e))⁻¹ *
            (π₁Tree.edge T.darts (.inr e))⁻¹ =
            (ι_v (Δ.src e) (cRev e))⁻¹ *
              ι_v (Δ.src e) (iso_v (Δ.src e) (𝒟.α e z)) *
              ι_v (Δ.src e) (cRev e) := by
          have h1 : c_e e * iso_v (Δ.tgt e) (𝒟.ω e z) * (c_e e)⁻¹ =
              π₁Tree.of (T_v (Δ.tgt e)).darts (u_e e) (j_e e z) := (hj_spec e z).symm
          have hL1 : ι_v (Δ.tgt e) (c_e e) * ι_v (Δ.tgt e) (iso_v (Δ.tgt e) (𝒟.ω e z)) *
              (ι_v (Δ.tgt e) (c_e e))⁻¹ =
              π₁Tree.of T.darts ⟨Δ.tgt e, u_e e⟩ (j_e e z) := by
            rw [← map_inv, ← map_mul, ← map_mul, h1]
            exact π₁Tree.lift_of ..
          let c_u : 𝒢.edgeGroup (Γ.toGeomEdge (.inr e)) := fromRaw (.inr e) (ULift.up z)
          have h_edge_rel :=
            π₁Tree.edge_mul_of_ω_mul_edge_inv (T := T.darts) (e := .inr e) (c := c_u)
          have h_tgt_of : π₁Tree.of T.darts (Γ.tgt (.inr e)) (𝒢.ω (.inr e) c_u) =
              π₁Tree.of T.darts ⟨Δ.tgt e, u_e e⟩ (j_e e z) := by
            dsimp [𝒢, toRawHom, uliftInr, c_u, fromRaw]
            exact (congrArg (π₁Tree.of T.darts (Γ.tgt (.inr e)))
              (congrArg (MulEquiv.cast (M := 𝒢.vertexGroup) (hΓ_tgt_inr e).symm ∘ j_e e)
                (congrArg ULift.down ((eEdge (.inr e)).apply_symm_apply (ULift.up z))))).trans
              (of_vertex_congr 𝒢 T.darts (hΓ_tgt_inr e).symm (j_e e z)).symm
          let z' : 𝒟.edgeGroup (Δ.toGeomEdge (Δ.rev e)) :=
            MulEquiv.cast (M := 𝒟.edgeGroup) (Δ.toGeomEdge_rev e).symm z
          let vtxCast : ∀ {p₁ p₂ : Γ.V} (hp : p₁ = p₂),
              (𝒢_v p₁.1).vertexGroup p₁.2 ≃* (𝒢_v p₂.1).vertexGroup p₂.2 :=
            fun hp ↦ MulEquiv.cast (M := fun p : Γ.V ↦ (𝒢_v p.1).vertexGroup p.2) hp
          have hp_src : (⟨Δ.tgt (Δ.rev e), u_e (Δ.rev e)⟩ : Γ.V) =
              ⟨Δ.src e, Δ.tgt_rev e ▸ u_e (Δ.rev e)⟩ :=
            Sigma.ext (Δ.tgt_rev e) (h_eqRec_heq (Δ.tgt_rev e) (u_e (Δ.rev e))).symm
          have h_src_of : π₁Tree.of T.darts (Γ.src (.inr e)) (𝒢.α (.inr e) c_u) =
              π₁Tree.of T.darts ⟨Δ.src e, Δ.tgt_rev e ▸ u_e (Δ.rev e)⟩
                (vtxCast hp_src (j_e (Δ.rev e) z')) := by
            rw [𝒢.α_apply (e := (.inr e : Γ.E))]
            have hcast_eq : MulEquiv.cast (M := 𝒢.edgeGroup)
                (Γ.toGeomEdge_rev (.inr e)).symm c_u =
                fromRaw (.inr (Δ.rev e)) (ULift.up z') := by
              apply (eEdge (.inr (Δ.rev e))).injective
              dsimp [eEdge, c_u, fromRaw, z']
              simp only [MulEquiv.cast_apply]
              exact h_ulift_cast_3_2 _ _ _ _ _ _ z
            rw [hcast_eq]
            have hcongr := of_vertex_congr 𝒢 T.darts hp_src (j_e (Δ.rev e) z')
            have h_rhs : π₁Tree.of T.darts (Γ.src (.inr e))
                (MulEquiv.cast (M := 𝒢.vertexGroup) (Γ.tgt_rev (.inr e))
                  (𝒢.ω (Γ.rev (.inr e)) (fromRaw (.inr (Δ.rev e)) (ULift.up z')))) =
                π₁Tree.of T.darts ⟨Δ.tgt (Δ.rev e), u_e (Δ.rev e)⟩ (j_e (Δ.rev e) z') := by
              dsimp [𝒢, toRawHom, uliftInr, fromRaw, Function.comp_apply]
              have h_step1 : π₁Tree.of T.darts (Γ.src (.inr e))
                  (MulEquiv.cast (M := 𝒢.vertexGroup) (Γ.tgt_rev (.inr e))
                    (MulEquiv.cast (M := 𝒢.vertexGroup) (hΓ_tgt_inr (Δ.rev e)).symm
                      (j_e (Δ.rev e)
                        ((eEdge (.inr (Δ.rev e)))
                          ((eEdge (.inr (Δ.rev e))).symm (ULift.up z'))).down))) =
                  π₁Tree.of T.darts (Γ.src (.inr e))
                    (MulEquiv.cast (M := 𝒢.vertexGroup) (Γ.tgt_rev (.inr e))
                      (MulEquiv.cast (M := 𝒢.vertexGroup) (hΓ_tgt_inr (Δ.rev e)).symm
                        (j_e (Δ.rev e) z'))) :=
                congrArg (π₁Tree.of T.darts (Γ.src (.inr e)))
                  (congrArg (MulEquiv.cast (M := 𝒢.vertexGroup) (Γ.tgt_rev (.inr e)))
                    (congrArg (fun u : ULift.{x', x} (𝒟.edgeGroup (Δ.toGeomEdge (Δ.rev e))) ↦
                        MulEquiv.cast (M := 𝒢.vertexGroup) (hΓ_tgt_inr (Δ.rev e)).symm
                          (j_e (Δ.rev e) u.down))
                      ((eEdge (.inr (Δ.rev e))).apply_symm_apply (ULift.up z'))))
              have h_step2 : ∀ {p₁ p₂ p₃ : Γ.V} (h₁ : p₁ = p₂) (h₂ : p₂ = p₃)
                  (y : 𝒢.vertexGroup p₁),
                  MulEquiv.cast (M := 𝒢.vertexGroup) h₂ (MulEquiv.cast (M := 𝒢.vertexGroup) h₁ y) =
                    MulEquiv.cast (M := 𝒢.vertexGroup) (h₁.trans h₂) y := by
                rintro p₁ p₂ p₃ rfl rfl y; rfl
              exact (h_step1.trans
                (congrArg (π₁Tree.of T.darts (Γ.src (.inr e)))
                  (h_step2 (hΓ_tgt_inr (Δ.rev e)).symm (Γ.tgt_rev (.inr e))
                    (j_e (Δ.rev e) z')))).trans
                (of_vertex_congr 𝒢 T.darts
                  ((hΓ_tgt_inr (Δ.rev e)).symm.trans (Γ.tgt_rev (.inr e)))
                  (j_e (Δ.rev e) z')).symm
            exact h_rhs.trans hcongr
          have h2 : (cRev e)⁻¹ * iso_v (Δ.src e) (𝒟.α e z) * cRev e =
              π₁Tree.of (T_v (Δ.src e)).darts (Δ.tgt_rev e ▸ u_e (Δ.rev e))
                (vtxCast hp_src (j_e (Δ.rev e) z')) := by
            have hα : 𝒟.α e z =
                MulEquiv.cast (M := 𝒟.vertexGroup) (Δ.tgt_rev e) (𝒟.ω (Δ.rev e) z') :=
              𝒟.α_apply e z
            have hspec_rev := congrArg (vertexCast (Δ.tgt_rev e)) (hj_spec (Δ.rev e) z')
            rw [map_mul, map_mul, map_inv] at hspec_rev
            have hc_eq : vertexCast (Δ.tgt_rev e) (c_e (Δ.rev e)) = (cRev e)⁻¹ := by
              dsimp [cRev]; rw [map_inv, inv_inv]
            have h_iso_cast : ∀ {v₁ v₂ : Δ.V} (hv : v₁ = v₂) (x : 𝒟.vertexGroup v₁),
                vertexCast hv (iso_v v₁ x) =
                  iso_v v₂ (MulEquiv.cast (M := 𝒟.vertexGroup) hv x) := by
              rintro v₁ v₂ rfl x; rfl
            have h_of_cast : ∀ {v₁ v₂ : Δ.V} (hv : v₁ = v₂) (u : (Γ_v v₁).V)
                (g : (𝒢_v v₁).vertexGroup u)
                (hg : (𝒢_v v₁).vertexGroup u = (𝒢_v v₂).vertexGroup (hv ▸ u)),
                vertexCast hv (π₁Tree.of (T_v v₁).darts u g) =
                  π₁Tree.of (T_v v₂).darts (hv ▸ u) (cast hg g) := by
              rintro v₁ v₂ rfl u g _; rfl
            rw [hc_eq, inv_inv, h_iso_cast, ← hα, h_of_cast] at hspec_rev
            exact hspec_rev.symm
          have hR1 : (ι_v (Δ.src e) (cRev e))⁻¹ *
              ι_v (Δ.src e) (iso_v (Δ.src e) (𝒟.α e z)) *
              ι_v (Δ.src e) (cRev e) =
              π₁Tree.of T.darts ⟨Δ.src e, Δ.tgt_rev e ▸ u_e (Δ.rev e)⟩
                (vtxCast hp_src (j_e (Δ.rev e) z')) := by
            rw [← map_inv, ← map_mul, ← map_mul, h2]
            exact π₁Tree.lift_of ..
          calc π₁Tree.edge T.darts (.inr e) * ι_v (Δ.tgt e) (c_e e) *
                ι_v (Δ.tgt e) (iso_v (Δ.tgt e) (𝒟.ω e z)) *
                (ι_v (Δ.tgt e) (c_e e))⁻¹ *
                (π₁Tree.edge T.darts (.inr e))⁻¹
            _ = π₁Tree.edge T.darts (.inr e) *
                  (ι_v (Δ.tgt e) (c_e e) * ι_v (Δ.tgt e) (iso_v (Δ.tgt e) (𝒟.ω e z)) *
                    (ι_v (Δ.tgt e) (c_e e))⁻¹) *
                  (π₁Tree.edge T.darts (.inr e))⁻¹ := by group
            _ = π₁Tree.edge T.darts (.inr e) *
                  π₁Tree.of T.darts (Γ.tgt (.inr e)) (𝒢.ω (.inr e) c_u) *
                  (π₁Tree.edge T.darts (.inr e))⁻¹ := by rw [hL1, ← h_tgt_of]
            _ = π₁Tree.of T.darts (Γ.src (.inr e)) (𝒢.α (.inr e) c_u) := h_edge_rel
            _ = (ι_v (Δ.src e) (cRev e))⁻¹ *
                  ι_v (Δ.src e) (iso_v (Δ.src e) (𝒟.α e z)) *
                  ι_v (Δ.src e) (cRev e) := h_src_of.trans hR1.symm
        have h_conj_ψ :
            γ (Δ.src e) * ι_v (Δ.src e) (cRev e) * π₁Tree.edge T.darts (.inr e) *
              ι_v (Δ.tgt e) (c_e e) * (γ (Δ.tgt e))⁻¹ *
              (γ (Δ.tgt e) * ι_v (Δ.tgt e) (iso_v (Δ.tgt e) (𝒟.ω e z)) * (γ (Δ.tgt e))⁻¹) *
              (γ (Δ.src e) * ι_v (Δ.src e) (cRev e) * π₁Tree.edge T.darts (.inr e) *
                ι_v (Δ.tgt e) (c_e e) * (γ (Δ.tgt e))⁻¹)⁻¹ =
            γ (Δ.src e) * ι_v (Δ.src e) (cRev e) *
              (π₁Tree.edge T.darts (.inr e) * ι_v (Δ.tgt e) (c_e e) *
                ι_v (Δ.tgt e) (iso_v (Δ.tgt e) (𝒟.ω e z)) * (ι_v (Δ.tgt e) (c_e e))⁻¹ *
                (π₁Tree.edge T.darts (.inr e))⁻¹) *
              (ι_v (Δ.src e) (cRev e))⁻¹ * (γ (Δ.src e))⁻¹ := by group
        rw [h_conj_ψ, h_conj_ω]; group)
  let Φ_v : ∀ p : Γ.V, 𝒢.vertexGroup p →* π₁Tree 𝒟 T₀.darts := fun ⟨v, u⟩ ↦
    (MulAut.conj (δ v)⁻¹).toMonoidHom.comp
      ((π₁Tree.of T₀.darts v).comp ((iso_v v).symm.toMonoidHom.comp (π₁Tree.of (T_v v).darts u)))
  let Φ_edge : Γ.E → π₁Tree 𝒟 T₀.darts := fun
    | .inl ⟨v, f⟩ =>
      (δ v)⁻¹ * π₁Tree.of T₀.darts v ((iso_v v).symm (π₁Tree.edge (T_v v).darts f)) * δ v
    | .inr e =>
      (δ (Δ.src e))⁻¹ * (π₁Tree.of T₀.darts (Δ.src e) ((iso_v (Δ.src e)).symm (cRev e)))⁻¹ *
        π₁Tree.edge T₀.darts e *
        (π₁Tree.of T₀.darts (Δ.tgt e) ((iso_v (Δ.tgt e)).symm (c_e e)))⁻¹ * δ (Δ.tgt e)
  let Φ : π₁Tree 𝒢 T.darts →* π₁Tree 𝒟 T₀.darts :=
    π₁Tree.lift Φ_v Φ_edge
      (fun e' heT ↦ by
        rcases e' with ⟨v, f⟩ | e
        · dsimp [Φ_edge]; rw [π₁Tree.edge_eq_one (T := (T_v v).darts) (e := f) heT]; simp
        · dsimp [Φ_edge]
          rw [π₁Tree.edge_eq_one (𝔸 := 𝒟) (T := T₀.darts) (e := e) heT, mul_one, hδ_step e heT]
          group)
      (fun e' ↦ by
        rcases e' with ⟨v, f⟩ | e
        · dsimp [Φ_edge, Γ, blowupGraph]; rw [π₁Tree.edge_rev, map_inv, map_inv]; group
        · dsimp [Φ_edge, Γ, blowupGraph]
          have h1 : π₁Tree.of T₀.darts (Δ.src (Δ.rev e))
              ((iso_v (Δ.src (Δ.rev e))).symm (cRev (Δ.rev e))) =
              π₁Tree.of T₀.darts (Δ.tgt e) ((iso_v (Δ.tgt e)).symm (c_e e)⁻¹) := by
            rw [hcRev_rev]; exact (hOf_congr (Δ.src_rev e).symm (c_e e)⁻¹).symm
          have h2 : π₁Tree.of T₀.darts (Δ.src e) ((iso_v (Δ.src e)).symm (cRev e)) =
              π₁Tree.of T₀.darts (Δ.tgt (Δ.rev e))
                ((iso_v (Δ.tgt (Δ.rev e))).symm (c_e (Δ.rev e))⁻¹) :=
            (hOf_congr (Δ.tgt_rev e) (c_e (Δ.rev e))⁻¹).symm
          rw [h1, h2, π₁Tree.edge_rev, congrArg δ (Δ.src_rev e), congrArg δ (Δ.tgt_rev e),
            map_inv, map_inv, map_inv, map_inv]; group)
      (fun e' c ↦ by
        rcases e' with ⟨v, f⟩ | e
        · let c0 := uliftInl v f (eEdge (.inl ⟨v, f⟩) c)
          have h_Φ_pt : ∀ (pt : Γ.V) (u : (Γ_v v).V) (hpt : pt = ⟨v, u⟩)
              (y : (𝒢_v v).vertexGroup u),
              Φ_v pt (MulEquiv.cast (M := 𝒢.vertexGroup) hpt.symm y) =
                (δ v)⁻¹ * π₁Tree.of T₀.darts v
                  ((iso_v v).symm (π₁Tree.of (T_v v).darts u y)) * δ v := by
            rintro _ u rfl y; dsimp [Φ_v, MulAut.conj_apply]; rw [inv_inv]; rfl
          have h_lhs_ω : Φ_v (Γ.tgt (.inl ⟨v, f⟩)) (𝒢.ω (.inl ⟨v, f⟩) c) =
              (δ v)⁻¹ * π₁Tree.of T₀.darts v
                ((iso_v v).symm (π₁Tree.of (T_v v).darts ((Γ_v v).tgt f) ((𝒢_v v).ω f c0))) *
              δ v :=
            h_Φ_pt (Γ.tgt (.inl ⟨v, f⟩)) ((Γ_v v).tgt f) rfl ((𝒢_v v).ω f c0)
          have h_rhs_α : Φ_v (Γ.src (.inl ⟨v, f⟩)) (𝒢.α (.inl ⟨v, f⟩) c) =
              (δ v)⁻¹ * π₁Tree.of T₀.darts v
                ((iso_v v).symm
                  (π₁Tree.of (T_v v).darts ((Γ_v v).tgt ((Γ_v v).rev f))
                    ((𝒢_v v).ω ((Γ_v v).rev f)
                      (MulEquiv.cast (M := (𝒢_v v).edgeGroup)
                        ((Γ_v v).toGeomEdge_rev f).symm c0)))) * δ v := by
            rw [𝒢.α_apply (e := (.inl ⟨v, f⟩ : Γ.E))]
            have hcast_edge : uliftInl v ((Γ_v v).rev f)
                (eEdge (.inl ⟨v, (Γ_v v).rev f⟩)
                  (MulEquiv.cast (M := 𝒢.edgeGroup) (Γ.toGeomEdge_rev (.inl ⟨v, f⟩)).symm c)) =
                MulEquiv.cast (M := (𝒢_v v).edgeGroup)
                  ((Γ_v v).toGeomEdge_rev f).symm c0 := by
              have hc : c = fromRaw (.inl ⟨v, f⟩) (ULift.up c0) := by
                dsimp [c0, uliftInl, fromRaw]
                exact ((eEdge (.inl ⟨v, f⟩)).symm_apply_apply c).symm
              have h_edge_aux : ∀ (c₂ : 𝒢.edgeGroup (Γ.toGeomEdge (Γ.rev (.inl ⟨v, f⟩))))
                  (hc₂ : c₂ = MulEquiv.cast (M := 𝒢.edgeGroup)
                    (Γ.toGeomEdge_rev (.inl ⟨v, f⟩)).symm c),
                  uliftInl v ((Γ_v v).rev f) (eEdge (.inl ⟨v, (Γ_v v).rev f⟩) c₂) =
                    MulEquiv.cast (M := (𝒢_v v).edgeGroup)
                      ((Γ_v v).toGeomEdge_rev f).symm c0 := by
                intro c₂ hc₂
                rw [hc₂, hc]
                have h_ulift_cast_3 : ∀ {A B : Type x'} {C₁ C₂ : Type (max x x')}
                    (hAB : A = B) (h1 : ULift.{x, x'} A = C₁) (h2 : C₁ = C₂)
                    (h3 : C₂ = ULift.{x, x'} B) (a : A),
                    cast h3 (cast h2 (cast h1 (ULift.up a))) = ULift.up (hAB ▸ a) := by
                  rintro A B C₁ C₂ rfl h1 h2 h3 a; subst h1; subst h2; rfl
                dsimp [uliftInl, eEdge, fromRaw]
                simp only [MulEquiv.cast_apply]
                exact congrArg ULift.down (h_ulift_cast_3 _ _ _ _ c0)
              exact h_edge_aux _ rfl
            have hω_rev : 𝒢.ω (Γ.rev (.inl ⟨v, f⟩))
                (MulEquiv.cast (M := 𝒢.edgeGroup) (Γ.toGeomEdge_rev (.inl ⟨v, f⟩)).symm c) =
                (𝒢_v v).ω ((Γ_v v).rev f)
                  (MulEquiv.cast (M := (𝒢_v v).edgeGroup)
                    ((Γ_v v).toGeomEdge_rev f).symm c0) :=
              congrArg ((𝒢_v v).ω ((Γ_v v).rev f)) hcast_edge
            rw [hω_rev]
            exact h_Φ_pt (Γ.src (.inl ⟨v, f⟩)) ((Γ_v v).tgt ((Γ_v v).rev f))
              (Γ.tgt_rev (.inl ⟨v, f⟩)).symm _
          dsimp [Φ_edge]
          rw [h_lhs_ω, h_rhs_α]
          have hrel := π₁Tree.edge_mul_of_ω_mul_edge_inv (T := (T_v v).darts) f c0
          have h_of_rev : ∀ {u₁ u₂ : (Γ_v v).V} (hu : u₁ = u₂) (y : (𝒢_v v).vertexGroup u₁),
              π₁Tree.of (T_v v).darts u₂ (MulEquiv.cast (M := (𝒢_v v).vertexGroup) hu y) =
                π₁Tree.of (T_v v).darts u₁ y := by rintro u₁ u₂ rfl y; rfl
          have h_inner : π₁Tree.edge (T_v v).darts f *
              π₁Tree.of (T_v v).darts ((Γ_v v).tgt f) ((𝒢_v v).ω f c0) *
              (π₁Tree.edge (T_v v).darts f)⁻¹ =
              π₁Tree.of (T_v v).darts ((Γ_v v).tgt ((Γ_v v).rev f))
                ((𝒢_v v).ω ((Γ_v v).rev f)
                  (MulEquiv.cast (M := (𝒢_v v).edgeGroup)
                    ((Γ_v v).toGeomEdge_rev f).symm c0)) := by
            rw [← h_of_rev ((Γ_v v).tgt_rev f), ← (𝒢_v v).α_apply f c0]; exact hrel
          have h_map : π₁Tree.of T₀.darts v ((iso_v v).symm (π₁Tree.edge (T_v v).darts f)) *
              π₁Tree.of T₀.darts v ((iso_v v).symm
                (π₁Tree.of (T_v v).darts ((Γ_v v).tgt f) ((𝒢_v v).ω f c0))) *
              (π₁Tree.of T₀.darts v ((iso_v v).symm (π₁Tree.edge (T_v v).darts f)))⁻¹ =
              π₁Tree.of T₀.darts v ((iso_v v).symm
                (π₁Tree.of (T_v v).darts ((Γ_v v).tgt ((Γ_v v).rev f))
                  ((𝒢_v v).ω ((Γ_v v).rev f)
                    (MulEquiv.cast (M := (𝒢_v v).edgeGroup)
                      ((Γ_v v).toGeomEdge_rev f).symm c0)))) := by
            rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul, h_inner]
          have h_conj1 :
              (δ v)⁻¹ * π₁Tree.of T₀.darts v ((iso_v v).symm (π₁Tree.edge (T_v v).darts f)) *
                δ v *
                ((δ v)⁻¹ * π₁Tree.of T₀.darts v ((iso_v v).symm
                  (π₁Tree.of (T_v v).darts ((Γ_v v).tgt f) ((𝒢_v v).ω f c0))) * δ v) *
                ((δ v)⁻¹ * π₁Tree.of T₀.darts v ((iso_v v).symm (π₁Tree.edge (T_v v).darts f)) *
                  δ v)⁻¹ =
              (δ v)⁻¹ *
                (π₁Tree.of T₀.darts v ((iso_v v).symm (π₁Tree.edge (T_v v).darts f)) *
                  π₁Tree.of T₀.darts v ((iso_v v).symm
                    (π₁Tree.of (T_v v).darts ((Γ_v v).tgt f) ((𝒢_v v).ω f c0))) *
                  (π₁Tree.of T₀.darts v ((iso_v v).symm (π₁Tree.edge (T_v v).darts f)))⁻¹) *
                δ v := by group
          rw [h_conj1, h_map]
        · dsimp [Φ_edge]
          let c0 := uliftInr e (eEdge (.inr e) c)
          have h_tgt : (π₁Tree.of T₀.darts (Δ.tgt e) ((iso_v (Δ.tgt e)).symm (c_e e)))⁻¹ *
              (δ (Δ.tgt e) * Φ_v (Γ.tgt (.inr e)) (𝒢.ω (.inr e) c) * (δ (Δ.tgt e))⁻¹) *
              π₁Tree.of T₀.darts (Δ.tgt e) ((iso_v (Δ.tgt e)).symm (c_e e)) =
              π₁Tree.of T₀.darts (Δ.tgt e) (𝒟.ω e c0) := by
            have h_of_tgt : Φ_v (Γ.tgt (.inr e)) (𝒢.ω (.inr e) c) =
                (δ (Δ.tgt e))⁻¹ *
                  π₁Tree.of T₀.darts (Δ.tgt e)
                    ((iso_v (Δ.tgt e)).symm (π₁Tree.of (T_v (Δ.tgt e)).darts (u_e e) (j_e e c0))) *
                  δ (Δ.tgt e) := by
              have h_match : ∀ (pt : Γ.V) (hpt : pt = ⟨Δ.tgt e, u_e e⟩)
                  (y : (𝒢_v (Δ.tgt e)).vertexGroup (u_e e)),
                  Φ_v pt (MulEquiv.cast (M := 𝒢.vertexGroup) hpt.symm y) =
                    (δ (Δ.tgt e))⁻¹ *
                      π₁Tree.of T₀.darts (Δ.tgt e)
                        ((iso_v (Δ.tgt e)).symm (π₁Tree.of (T_v (Δ.tgt e)).darts (u_e e) y)) *
                      δ (Δ.tgt e) := by
                rintro _ rfl y
                dsimp [Φ_v, MulAut.conj_apply]
                rw [inv_inv]
                rfl
              dsimp [𝒢, toRawHom, uliftInr]
              exact h_match _ (hΓ_tgt_inr e) (j_e e c0)
            have hjs : π₁Tree.of (T_v (Δ.tgt e)).darts (u_e e) (j_e e c0) =
                c_e e * iso_v (Δ.tgt e) (𝒟.ω e c0) * (c_e e)⁻¹ := hj_spec e c0
            rw [h_of_tgt, hjs, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
              (iso_v (Δ.tgt e)).symm_apply_apply]; group
          let z' : 𝒟.edgeGroup (Δ.toGeomEdge (Δ.rev e)) :=
            MulEquiv.cast (M := 𝒟.edgeGroup) (Δ.toGeomEdge_rev e).symm c0
          have hsrc_rev : Δ.tgt (Δ.rev e) = Δ.src e := Δ.tgt_rev e
          have h_src : (π₁Tree.of T₀.darts (Δ.src e) ((iso_v (Δ.src e)).symm (cRev e)))⁻¹ *
              π₁Tree.of T₀.darts (Δ.src e) (𝒟.α e c0) *
              π₁Tree.of T₀.darts (Δ.src e) ((iso_v (Δ.src e)).symm (cRev e)) =
              δ (Δ.src e) * Φ_v (Γ.src (.inr e)) (𝒢.α (.inr e) c) * (δ (Δ.src e))⁻¹ := by
            have h_of_src : Φ_v (Γ.src (.inr e)) (𝒢.α (.inr e) c) =
                (δ (Δ.src e))⁻¹ *
                  π₁Tree.of T₀.darts (Δ.src e)
                    ((iso_v (Δ.src e)).symm
                      (vertexCast hsrc_rev
                        (π₁Tree.of (T_v (Δ.tgt (Δ.rev e))).darts
                          (u_e (Δ.rev e)) (j_e (Δ.rev e) z')))) *
                  δ (Δ.src e) := by
              rw [𝒢.α_apply (e := (.inr e : Γ.E))]
              have hcast_eq : MulEquiv.cast (M := 𝒢.edgeGroup)
                  (Γ.toGeomEdge_rev (.inr e)).symm c =
                  fromRaw (.inr (Δ.rev e)) (ULift.up z') := by
                have hc_eq : c = fromRaw (.inr e) (ULift.up c0) := by
                  dsimp [c0, uliftInr, fromRaw]
                  exact ((eEdge (.inr e)).symm_apply_apply c).symm
                rw [hc_eq]
                apply (eEdge (.inr (Δ.rev e))).injective
                dsimp [eEdge, fromRaw, z']
                simp only [MulEquiv.cast_apply]
                exact h_ulift_cast_3_2 _ _ _ _ _ _ c0
              have hω_rev : 𝒢.ω (Γ.rev (.inr e))
                  (MulEquiv.cast (M := 𝒢.edgeGroup) (Γ.toGeomEdge_rev (.inr e)).symm c) =
                  MulEquiv.cast (M := 𝒢.vertexGroup) (hΓ_tgt_inr (Δ.rev e)).symm
                    (j_e (Δ.rev e) z') := by
                have h1 : 𝒢.ω (Γ.rev (.inr e))
                    (MulEquiv.cast (M := 𝒢.edgeGroup) (Γ.toGeomEdge_rev (.inr e)).symm c) =
                    𝒢.ω (.inr (Δ.rev e)) (fromRaw (.inr (Δ.rev e)) (ULift.up z')) := by
                  dsimp [Γ] at hcast_eq ⊢
                  exact congrArg (𝒢.ω (.inr (Δ.rev e))) hcast_eq
                refine h1.trans ?_
                dsimp [𝒢, toRawHom, uliftInr, fromRaw]
                exact congrArg
                  (MulEquiv.cast (M := 𝒢.vertexGroup) (hΓ_tgt_inr (Δ.rev e)).symm ∘
                    j_e (Δ.rev e))
                  (congrArg ULift.down ((eEdge (.inr (Δ.rev e))).apply_symm_apply (ULift.up z')))
              have h_Φ_src_match : ∀ (pt : Γ.V) (hpt : pt = ⟨Δ.tgt (Δ.rev e), u_e (Δ.rev e)⟩)
                  (y : (𝒢_v (Δ.tgt (Δ.rev e))).vertexGroup (u_e (Δ.rev e))),
                  Φ_v pt (MulEquiv.cast (M := 𝒢.vertexGroup) hpt.symm y) =
                    (δ (Δ.src e))⁻¹ *
                      π₁Tree.of T₀.darts (Δ.src e)
                        ((iso_v (Δ.src e)).symm
                          (vertexCast hsrc_rev
                            (π₁Tree.of (T_v (Δ.tgt (Δ.rev e))).darts (u_e (Δ.rev e)) y))) *
                      δ (Δ.src e) := by
                rintro _ rfl y
                dsimp [Φ_v, MulAut.conj_apply]
                have hd_eq : δ (Δ.tgt (Δ.rev e)) = δ (Δ.src e) := congrArg δ hsrc_rev
                rw [hd_eq, inv_inv, hOf_congr hsrc_rev]
                rfl
              have h_cast_merge_gen : ∀ {p₁ p₂ p₃ : Γ.V} (h₁ : p₁ = p₂) (h₂ : p₂ = p₃)
                  (y : 𝒢.vertexGroup p₁),
                  MulEquiv.cast (M := 𝒢.vertexGroup) h₂ (MulEquiv.cast (M := 𝒢.vertexGroup) h₁ y) =
                    MulEquiv.cast (M := 𝒢.vertexGroup) (h₁.trans h₂) y := by
                rintro p₁ p₂ p₃ rfl rfl y; rfl
              have h_cast_merge :
                  MulEquiv.cast (M := 𝒢.vertexGroup) (Γ.tgt_rev (.inr e))
                    (MulEquiv.cast (M := 𝒢.vertexGroup) (hΓ_tgt_inr (Δ.rev e)).symm
                      (j_e (Δ.rev e) z')) =
                    MulEquiv.cast (M := 𝒢.vertexGroup)
                      ((hΓ_tgt_inr (Δ.rev e)).symm.trans (Γ.tgt_rev (.inr e)))
                      (j_e (Δ.rev e) z') :=
                h_cast_merge_gen (hΓ_tgt_inr (Δ.rev e)).symm (Γ.tgt_rev (.inr e))
                  (j_e (Δ.rev e) z')
              rw [hω_rev, h_cast_merge]
              exact h_Φ_src_match _ ((Γ.tgt_rev (.inr e)).symm.trans (hΓ_tgt_inr (Δ.rev e))) _
            have hα : 𝒟.α e c0 =
                MulEquiv.cast (M := 𝒟.vertexGroup) hsrc_rev (𝒟.ω (Δ.rev e) z') := by
              rw [𝒟.α_apply]
            have hspec_rev :
                vertexCast hsrc_rev
                  (π₁Tree.of (T_v (Δ.tgt (Δ.rev e))).darts (u_e (Δ.rev e)) (j_e (Δ.rev e) z')) =
                (cRev e)⁻¹ * iso_v (Δ.src e) (𝒟.α e c0) * cRev e := by
              have h := congrArg (vertexCast hsrc_rev) (hj_spec (Δ.rev e) z')
              rw [map_mul, map_mul, map_inv] at h
              have h_c : vertexCast hsrc_rev (c_e (Δ.rev e)) = (cRev e)⁻¹ := by
                dsimp [cRev]; rw [map_inv, inv_inv]
              have h_iso_cast : ∀ {v₁ v₂ : Δ.V} (hv : v₁ = v₂) (x : 𝒟.vertexGroup v₁),
                  vertexCast hv (iso_v v₁ x) =
                    iso_v v₂ (MulEquiv.cast (M := 𝒟.vertexGroup) hv x) := by
                rintro v₁ v₂ rfl x; rfl
              have h_iso : vertexCast hsrc_rev (iso_v (Δ.tgt (Δ.rev e)) (𝒟.ω (Δ.rev e) z')) =
                  iso_v (Δ.src e) (𝒟.α e c0) := by rw [hα]; exact h_iso_cast hsrc_rev _
              rw [h_c, h_iso, inv_inv] at h; exact h
            rw [h_of_src, hspec_rev]; simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]; group
          let A := (δ (Δ.src e))⁻¹ *
            (π₁Tree.of T₀.darts (Δ.src e) ((iso_v (Δ.src e)).symm (cRev e)))⁻¹
          let B := π₁Tree.of T₀.darts (Δ.tgt e) ((iso_v (Δ.tgt e)).symm (c_e e))
          have h_conj : A * π₁Tree.edge T₀.darts e * B⁻¹ * δ (Δ.tgt e) *
              Φ_v (Γ.tgt (.inr e)) (𝒢.ω (.inr e) c) *
              (A * π₁Tree.edge T₀.darts e * B⁻¹ * δ (Δ.tgt e))⁻¹ =
              A * π₁Tree.edge T₀.darts e *
                (B⁻¹ * (δ (Δ.tgt e) * Φ_v (Γ.tgt (.inr e)) (𝒢.ω (.inr e) c) *
                  (δ (Δ.tgt e))⁻¹) * B) *
                (π₁Tree.edge T₀.darts e)⁻¹ * A⁻¹ := by group
          rw [h_conj, h_tgt]
          have h_edge : A * π₁Tree.edge T₀.darts e * π₁Tree.of T₀.darts (Δ.tgt e) (𝒟.ω e c0) *
              (π₁Tree.edge T₀.darts e)⁻¹ * A⁻¹ =
              (δ (Δ.src e))⁻¹ *
                ((π₁Tree.of T₀.darts (Δ.src e) ((iso_v (Δ.src e)).symm (cRev e)))⁻¹ *
                  (π₁Tree.edge T₀.darts e * π₁Tree.of T₀.darts (Δ.tgt e) (𝒟.ω e c0) *
                    (π₁Tree.edge T₀.darts e)⁻¹) *
                  π₁Tree.of T₀.darts (Δ.src e) ((iso_v (Δ.src e)).symm (cRev e))) *
                δ (Δ.src e) := by dsimp [A]; group
          rw [h_edge, π₁Tree.edge_mul_of_ω_mul_edge_inv, h_src]; group)
  have hΨ_edge_apply : ∀ e : Δ.E, Ψ (π₁Tree.edge T₀.darts e) = Ψ_edge e :=
    fun e ↦ π₁Tree.lift_edge ..
  have hΦ_of_apply : ∀ (p : Γ.V) (g : 𝒢.vertexGroup p), Φ (π₁Tree.of T.darts p g) = Φ_v p g :=
    fun p g ↦ π₁Tree.lift_of ..
  have hΦ_edge_apply : ∀ e' : Γ.E, Φ (π₁Tree.edge T.darts e') = Φ_edge e' :=
    fun e' ↦ π₁Tree.lift_edge ..
  have hι_of_apply : ∀ (v : Δ.V) (u : (Γ_v v).V) (g : (𝒢_v v).vertexGroup u),
      ι_v v (π₁Tree.of (T_v v).darts u g) = π₁Tree.of T.darts ⟨v, u⟩ g :=
    fun v u g ↦ π₁Tree.lift_of ..
  have hι_edge_apply : ∀ (v : Δ.V) (f : (Γ_v v).E),
      ι_v v (π₁Tree.edge (T_v v).darts f) = π₁Tree.edge T.darts (.inl ⟨v, f⟩) :=
    fun v f ↦ π₁Tree.lift_edge ..
  have hΦ_ι : ∀ (v : Δ.V) (x : π₁Tree (𝒢_v v) (T_v v).darts),
      Φ (ι_v v x) = (δ v)⁻¹ * π₁Tree.of T₀.darts v ((iso_v v).symm x) * δ v := by
    intro v x
    have hcomp : Φ.comp (ι_v v) =
        (MulAut.conj (δ v)⁻¹).toMonoidHom.comp
          ((π₁Tree.of T₀.darts v).comp (iso_v v).symm.toMonoidHom) := by
      refine π₁Tree.hom_ext (fun u ↦ MonoidHom.ext fun g ↦ ?_) (fun f ↦ ?_)
      · dsimp [MonoidHom.comp_apply, MulAut.conj_apply]
        rw [hι_of_apply, hΦ_of_apply ⟨v, u⟩]; rfl
      · dsimp [MonoidHom.comp_apply, MulAut.conj_apply]
        rw [hι_edge_apply, hΦ_edge_apply (.inl ⟨v, f⟩)]; dsimp [Φ_edge]; rw [inv_inv]
    have h := DFunLike.congr_fun hcomp x
    dsimp [MonoidHom.comp_apply, MulEquiv.toMonoidHom, MulAut.conj] at h
    rw [inv_inv] at h
    exact h
  have hΨ_of : ∀ (v : Δ.V) (g : 𝒟.vertexGroup v),
      Ψ (π₁Tree.of T₀.darts v g) = γ v * ι_v v (iso_v v g) * (γ v)⁻¹ :=
    fun v g ↦ (π₁Tree.lift_of Ψ_v Ψ_edge _ _ _ v g).trans rfl
  have hΦΨ_path : ∀ (n : ℕ) (v : Δ.V), (T₀.path v₀ v).length = n →
      Φ (γ v) = δ v ∧ Ψ (δ v) = γ v := by
    intro n
    induction n with
    | zero =>
      intro v hlen
      cases hp : T₀.path v₀ v with
      | nil => simp [γ, δ, γAux, δAux]
      | cons _ _ => rw [hp] at hlen; simp at hlen
    | succ n ih =>
      intro v hlen
      cases hp : T₀.path v₀ v with
      | nil => rw [hp] at hlen; simp at hlen
      | @cons u _ p d =>
        have hred_cons : SerreGraph.Path.IsReduced Δ (p.cons d) := by
          have hr := T₀.isReduced_path v₀ v; rw [hp] at hr; exact hr
        have hp_eq : T₀.path v₀ u = p :=
          (T₀.eq_path (hred_cons.of_cons Δ) fun d' hd' ↦
            T₀.mem_of_mem_darts_path (by rw [hp]; simp [hd'])).symm
        have hlen_u : (T₀.path v₀ u).length = n := by rw [hp_eq]; rw [hp] at hlen; simpa using hlen
        have hγv : γ v = γ u * ι_v (Δ.src d.1) (cRev d.1) * ι_v (Δ.tgt d.1) (c_e d.1) := by
          dsimp [γ]; rw [hp]; dsimp [γAux]; rw [hp_eq]
        have hδv : δ v = π₁Tree.of T₀.darts (Δ.tgt d.1) ((iso_v (Δ.tgt d.1)).symm (c_e d.1)) *
            π₁Tree.of T₀.darts (Δ.src d.1) ((iso_v (Δ.src d.1)).symm (cRev d.1)) * δ u := by
          dsimp [δ]; rw [hp]; dsimp [δAux]; rw [hp_eq]
        obtain ⟨ih_Φ, ih_Ψ⟩ := ih u hlen_u
        refine ⟨?_, ?_⟩
        · rw [hγv, map_mul, map_mul, ih_Φ, hΦ_ι, hΦ_ι, congrArg δ d.2.1, congrArg δ d.2.2, hδv]
          group
        · rw [hδv, map_mul, map_mul, ih_Ψ, hΨ_of, hΨ_of, (iso_v (Δ.tgt d.1)).apply_symm_apply,
            (iso_v (Δ.src d.1)).apply_symm_apply, congrArg γ d.2.1, congrArg γ d.2.2, hγv]; group
  have hΦ_γ : ∀ v : Δ.V, Φ (γ v) = δ v := fun v ↦ (hΦΨ_path _ v rfl).1
  have hΨ_δ : ∀ v : Δ.V, Ψ (δ v) = γ v := fun v ↦ (hΦΨ_path _ v rfl).2
  have hΦΨ : Φ.comp Ψ = MonoidHom.id (π₁Tree 𝒟 T₀.darts) :=
    π₁Tree.hom_ext
      (fun v ↦ MonoidHom.ext fun g ↦ by
        dsimp [MonoidHom.comp_apply, MonoidHom.id_apply]
        rw [hΨ_of, map_mul, map_mul, map_inv, hΦ_γ, hΦ_ι, (iso_v v).symm_apply_apply]; group)
      (fun e ↦ by
        dsimp [MonoidHom.comp_apply, MonoidHom.id_apply]
        rw [hΨ_edge_apply]
        dsimp [Ψ_edge]
        rw [map_mul, map_mul, map_mul, map_mul, map_inv,
          hΦ_γ, hΦ_ι, hΦ_ι, hΦ_γ, hΦ_edge_apply (.inr e)]
        dsimp [Φ_edge]; group)
  have hΨΦ : Ψ.comp Φ = MonoidHom.id (π₁Tree 𝒢 T.darts) :=
    π₁Tree.hom_ext
      (fun p ↦ MonoidHom.ext fun g ↦ by
        rcases (p : Σ v : Δ.V, (Γ_v v).V) with ⟨v, u⟩
        dsimp [MonoidHom.comp_apply, MonoidHom.id_apply]
        rw [hΦ_of_apply ⟨v, u⟩]
        dsimp [Φ_v, MulAut.conj_apply]
        rw [map_mul, map_mul, inv_inv, map_inv,
          hΨ_δ, hΨ_of, (iso_v v).apply_symm_apply, hι_of_apply v u]
        group)
      (fun e' ↦ by
        rcases (e' : (Σ v : Δ.V, (Γ_v v).E) ⊕ Δ.E) with ⟨v, f⟩ | e
        · dsimp [MonoidHom.comp_apply, MonoidHom.id_apply]
          rw [hΦ_edge_apply (.inl ⟨v, f⟩)]
          dsimp [Φ_edge]
          rw [map_mul, map_mul, map_inv, hΨ_δ, hΨ_of, (iso_v v).apply_symm_apply, hι_edge_apply]
          group
        · dsimp [MonoidHom.comp_apply, MonoidHom.id_apply]
          rw [hΦ_edge_apply (.inr e)]
          dsimp [Φ_edge]
          rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv,
            hΨ_δ, hΨ_δ, hΨ_of, hΨ_of,
            (iso_v (Δ.src e)).apply_symm_apply, (iso_v (Δ.tgt e)).apply_symm_apply,
            hΨ_edge_apply]
          dsimp [Ψ_edge]
          group)
  exact ⟨Γ, 𝒢, T, show Finite (Σ v : Δ.V, (Γ_v v).V) from inferInstance,
    show Finite ((Σ v : Δ.V, (Γ_v v).E) ⊕ Δ.E) from inferInstance, fun p ↦ inferInstance,
    ⟨MonoidHom.toMulEquiv Ψ Φ hΦΨ hΨΦ⟩⟩
end VertexBlowup
end TauCeti.GraphOfGroups
end
