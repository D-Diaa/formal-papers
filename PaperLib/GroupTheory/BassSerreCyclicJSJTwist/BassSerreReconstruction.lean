module

public import PaperLib.GroupTheory.BassSerreCyclicJSJTwist.UniversalTree
public import TauCeti.GroupTheory.GTree.Lifting

import Mathlib.Tactic.Group

/-!
# Bass–Serre Fundamental Reconstruction Theorem

For any group `G`, any inversion-free `G`-tree `T : TauCeti.GTree.{u, v} G`, and any spanning-tree
quotient lifting `L : T.Lifting` (from `TauCeti.GroupTheory.GTree.Lifting`), this module:
1. Constructs the quotient graph of groups `L.quotientGraphOfGroups` over `T.quotient` and the
   canonical homomorphism `L.toGroup : π₁Tree L.quotientGraphOfGroups L.tree.darts →* G`.
2. Constructs the `G`-equivariant Serre graph isomorphism
   `L.universalTreeIso v₀ : (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.Iso`
   `T.toSerreGraph` from the universal Bass–Serre tree of `L.quotientGraphOfGroups` onto `T`.
3. Proves Bass–Serre's fundamental group isomorphism `L.treeπ₁Equiv :
   π₁Tree L.quotientGraphOfGroups L.tree.darts ≃* G` and the full equivariant reconstruction
   theorem `TauCeti.GTree.exists_bassSerre_reconstruction`.
4. Instantiates reconstruction on `TauCeti.GTree.line` recovering `Multiplicative ℤ` and nontrivial
   translation under standard Lean axioms.
-/

public section

universe u v w x

namespace TauCeti.GTree

open TauCeti.SerreGraph TauCeti.GraphOfGroups

namespace Lifting

variable {G : Type w} [Group G] {T : GTree.{u, v} G} (L : T.Lifting)

/-- Edge-group stabilizer attached to a geometric edge `g` of `T.quotient` via `GeomEdge.out`. -/
@[expose] noncomputable def edgeStabilizer (g : T.quotient.GeomEdge) : Subgroup G :=
  MulAction.stabilizer G (L.dart (SerreGraph.GeomEdge.out T.quotient g))

/-- Definitional unfolding of `edgeStabilizer`. -/
theorem edgeStabilizer_def (g : T.quotient.GeomEdge) : L.edgeStabilizer g =
    MulAction.stabilizer G (L.dart (SerreGraph.GeomEdge.out T.quotient g)) := (rfl)

private noncomputable def edgeTwist (e : T.quotient.E) : G :=
  @ite _ (SerreGraph.GeomEdge.out T.quotient (T.quotient.toGeomEdge e) = e)
    (Classical.propDecidable _) (L.twist e)⁻¹ 1

/-- **Quotient Graph of Groups** `L.quotientGraphOfGroups` attached to `L : T.Lifting`. -/
@[expose] noncomputable def quotientGraphOfGroups : GraphOfGroups.{u, v, w, w} T.quotient where
  vertexGroup b := ↥(MulAction.stabilizer G (L.vertex b))
  edgeGroup g := ↥(L.edgeStabilizer g)
  ω e :=
    let t : G := @ite _ (SerreGraph.GeomEdge.out T.quotient (T.quotient.toGeomEdge e) = e)
      (Classical.propDecidable _) (L.twist e)⁻¹ 1
    { toFun := fun c ↦ ⟨t * c.1 * t⁻¹, by
        classical
        rw [MulAction.mem_stabilizer_iff]
        rcases SerreGraph.GeomEdge.out_toGeomEdge_eq_or_eq_rev T.quotient e with h | h
        · simp only [t, h, ↓reduceIte, inv_inv]
          have htgt := congrArg T.tgt ((congrArg (fun d ↦ c.1 • L.dart d = L.dart d) h).mp
            (MulAction.mem_stabilizer_iff.mp c.2))
          rw [T.tgt_smul, L.tgt_dart] at htgt
          rw [mul_smul, mul_smul, htgt, inv_smul_smul]
        · have hne : SerreGraph.GeomEdge.out T.quotient (T.quotient.toGeomEdge e) ≠ e :=
            h ▸ T.quotient.rev_ne e
          simp only [t, hne, ↓reduceIte, one_mul, inv_one, mul_one]
          have hsrc := congrArg T.src ((congrArg (fun d ↦ c.1 • L.dart d = L.dart d) h).mp
            (MulAction.mem_stabilizer_iff.mp c.2))
          rwa [T.src_smul, L.src_dart, T.quotient.src_rev] at hsrc⟩
      map_one' := Subtype.ext (by simp)
      map_mul' _ _ := Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  ω_injective _ _ _ h := Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))

private theorem ω_val (e : T.quotient.E)
    (c : L.quotientGraphOfGroups.edgeGroup (T.quotient.toGeomEdge e)) :
    (L.quotientGraphOfGroups.ω e c).1 = edgeTwist L e * c.1 * (edgeTwist L e)⁻¹ := rfl

private theorem mulEquiv_cast_edge_val {g₁ g₂ : T.quotient.GeomEdge} (hg : g₁ = g₂)
    (c : L.quotientGraphOfGroups.edgeGroup g₁) :
    (MulEquiv.cast (M := L.quotientGraphOfGroups.edgeGroup) hg c).1 = c.1 := by subst hg; rfl

private theorem mulEquiv_cast_vertex_val {b₁ b₂ : T.quotient.V} (hb : b₁ = b₂)
    (g : L.quotientGraphOfGroups.vertexGroup b₁) :
    (MulEquiv.cast (M := L.quotientGraphOfGroups.vertexGroup) hb g).1 = g.1 := by subst hb; rfl

private theorem twist_mul_ω_mul_twist_inv (e : T.quotient.E)
    (c : L.quotientGraphOfGroups.edgeGroup (T.quotient.toGeomEdge e)) :
    L.twist e * (L.quotientGraphOfGroups.ω e c).1 * (L.twist e)⁻¹ =
      (L.quotientGraphOfGroups.α e c).1 := by
  classical
  rw [ω_val, GraphOfGroups.α_apply, mulEquiv_cast_vertex_val, ω_val, mulEquiv_cast_edge_val]
  simp only [edgeTwist, T.quotient.toGeomEdge_rev, L.twist_rev, inv_inv]
  rcases SerreGraph.GeomEdge.out_toGeomEdge_eq_or_eq_rev T.quotient e with h | h
  · have hne : e ≠ T.quotient.rev e := (T.quotient.rev_ne e).symm
    simp only [h, hne, ↓reduceIte]; group
  · have hne : T.quotient.rev e ≠ e := T.quotient.rev_ne e
    simp only [h, hne, ↓reduceIte]; group

private theorem α_val_smul_dart (e : T.quotient.E)
    (c : L.quotientGraphOfGroups.edgeGroup (T.quotient.toGeomEdge e)) :
    (L.quotientGraphOfGroups.α e c).1 • L.dart e = L.dart e := by
  classical
  rw [← twist_mul_ω_mul_twist_inv L e c, ω_val]
  rcases SerreGraph.GeomEdge.out_toGeomEdge_eq_or_eq_rev T.quotient e with h | h
  · have hval : L.twist e * (L.edgeTwist e * c.1 * (L.edgeTwist e)⁻¹) * (L.twist e)⁻¹ = c.1 := by
      simp only [edgeTwist, h, ↓reduceIte, inv_inv]; group
    rw [hval]; exact (congrArg (fun d ↦ c.1 • L.dart d = L.dart d) h).mp
      (MulAction.mem_stabilizer_iff.mp c.2)
  · have hne : SerreGraph.GeomEdge.out T.quotient (T.quotient.toGeomEdge e) ≠ e :=
      h ▸ T.quotient.rev_ne e
    have hc : c.1 • L.dart (T.quotient.rev e) = L.dart (T.quotient.rev e) :=
      (congrArg (fun d ↦ c.1 • L.dart d = L.dart d) h).mp
        (MulAction.mem_stabilizer_iff.mp c.2)
    have hval : L.twist e * (L.edgeTwist e * c.1 * (L.edgeTwist e)⁻¹) * (L.twist e)⁻¹ =
        L.twist e * c.1 * (L.twist e)⁻¹ := by simp only [edgeTwist, hne, ↓reduceIte]; group
    rw [hval, ← T.rev_rev (L.dart e), ← L.twist_smul_dart_rev e]
    simp only [mul_smul, T.rev_smul, inv_smul_smul]; rw [← T.rev_smul, hc]

private theorem exists_α_eq_of_smul_dart_eq (e : T.quotient.E)
    (g : L.quotientGraphOfGroups.vertexGroup (T.quotient.src e))
    (hg : g.1 • L.dart e = L.dart e) :
    ∃ c : L.quotientGraphOfGroups.edgeGroup (T.quotient.toGeomEdge e),
      L.quotientGraphOfGroups.α e c = g := by
  classical
  rcases SerreGraph.GeomEdge.out_toGeomEdge_eq_or_eq_rev T.quotient e with h | h
  · let c₀ : L.quotientGraphOfGroups.edgeGroup (T.quotient.toGeomEdge e) := ⟨g.1, by
      rw [edgeStabilizer_def, MulAction.mem_stabilizer_iff, h]; exact hg⟩
    refine ⟨c₀, Subtype.ext ((twist_mul_ω_mul_twist_inv L e c₀).symm.trans ?_)⟩
    rw [ω_val]; dsimp only [c₀]; simp only [edgeTwist, h, ↓reduceIte, inv_inv]; group
  · have hrev : ((L.twist e)⁻¹ * g.1 * L.twist e) • L.dart (T.quotient.rev e) =
        L.dart (T.quotient.rev e) := by
      have h1 : g.1 • T.rev (L.dart e) = T.rev (L.dart e) := by rw [← T.rev_smul, hg]
      rw [← L.twist_smul_dart_rev e, ← mul_smul] at h1
      simpa only [← mul_smul, inv_mul_cancel, one_smul, mul_assoc] using
        congrArg ((L.twist e)⁻¹ • ·) h1
    let c₀ : L.quotientGraphOfGroups.edgeGroup (T.quotient.toGeomEdge e) :=
      ⟨(L.twist e)⁻¹ * g.1 * L.twist e, by
        rw [edgeStabilizer_def, MulAction.mem_stabilizer_iff, h]; exact hrev⟩
    have hne : SerreGraph.GeomEdge.out T.quotient (T.quotient.toGeomEdge e) ≠ e :=
      h ▸ T.quotient.rev_ne e
    refine ⟨c₀, Subtype.ext ((twist_mul_ω_mul_twist_inv L e c₀).symm.trans ?_)⟩
    rw [ω_val]; dsimp only [c₀]; simp only [edgeTwist, hne, ↓reduceIte]; group

/-- Canonical homomorphism `toGroup : π₁Tree L.quotientGraphOfGroups L.tree.darts →* G`. -/
noncomputable def toGroup : π₁Tree L.quotientGraphOfGroups L.tree.darts →* G :=
  π₁Tree.lift (fun b ↦ (MulAction.stabilizer G (L.vertex b)).subtype)
    L.twist L.twist_eq_one L.twist_rev (fun e c ↦ L.twist_mul_ω_mul_twist_inv e c)

/-- Definitional unfolding of `L.toGroup`. -/
theorem toGroup_def :
    L.toGroup = π₁Tree.lift (fun b ↦ (MulAction.stabilizer G (L.vertex b)).subtype)
      L.twist L.twist_eq_one L.twist_rev
      (fun e c ↦ by exact L.twist_mul_ω_mul_twist_inv e c) := by
  rfl

/-- Definitional evaluation of `L.toGroup` on vertex group generators. -/
@[simp, grind =] theorem toGroup_of (b : T.quotient.V) (g : L.quotientGraphOfGroups.vertexGroup b) :
    L.toGroup (π₁Tree.of L.tree.darts b g) = g.1 := by
  rw [toGroup_def]; exact π₁Tree.lift_of ..

/-- Definitional evaluation of `L.toGroup` on dart generators. -/
@[simp, grind =] theorem toGroup_edge (y : T.quotient.E) :
    L.toGroup (π₁Tree.edge L.tree.darts y) = L.twist y := by
  rw [toGroup_def]; exact π₁Tree.lift_edge ..

private theorem exists_bassSerreVertex_rep (v₀ : T.quotient.V)
    (x : (bassSerreTree L.quotientGraphOfGroups v₀).V) :
    ∃ p : L.quotientGraphOfGroups.Path ⟨v₀⟩
      ⟨(bassSerreProjection L.quotientGraphOfGroups v₀).mapV x⟩,
      bassSerreVertex p = x := by
  induction x using L.quotientGraphOfGroups.bassSerreTree_vertex_induction_on v₀ with | h p =>
  rw [bassSerreProjection_mapV_bassSerreVertex]
  exact ⟨p, rfl⟩

private theorem exists_bassSerreDart_rep (v₀ : T.quotient.V)
    (d : (bassSerreTree L.quotientGraphOfGroups v₀).E) :
    ∃ p : L.quotientGraphOfGroups.Path ⟨v₀⟩
      ⟨T.quotient.src ((bassSerreProjection L.quotientGraphOfGroups v₀).mapE d)⟩,
      bassSerreDart p
        (T.quotient.dart ((bassSerreProjection L.quotientGraphOfGroups v₀).mapE d)) = d := by
  induction d using L.quotientGraphOfGroups.bassSerreTree_dart_induction_on v₀ with | h y p =>
  rw [bassSerreProjection_mapE_bassSerreDart, T.quotient.dart_val]
  exact ⟨p, rfl⟩

private theorem universalTreeHom_mapV_aux {v₀ b₁ b₂ : T.quotient.V}
    {p₁ : L.quotientGraphOfGroups.Path ⟨v₀⟩ ⟨b₁⟩}
    {p₂ : L.quotientGraphOfGroups.Path ⟨v₀⟩ ⟨b₂⟩}
    (h : bassSerreVertex p₁ = bassSerreVertex p₂) :
    L.toGroup (p₁.toπ₁Tree L.tree.darts) • L.vertex b₁ =
      L.toGroup (p₂.toπ₁Tree L.tree.darts) • L.vertex b₂ := by
  have hb : b₁ = b₂ := by
    have hp := congrArg (bassSerreProjection L.quotientGraphOfGroups v₀).mapV h
    simpa only [bassSerreProjection_mapV_bassSerreVertex] using hp
  subst hb
  obtain ⟨g, hg⟩ := bassSerreVertex_eq_bassSerreVertex_iff.mp h
  rw [Path.Homotopic.toπ₁Tree_eq L.tree.darts hg, Path.toπ₁Tree_cons, map_mul,
    Letter.toπ₁Tree_vertex, toGroup_of, mul_smul, MulAction.mem_stabilizer_iff.mp g.2]

private theorem universalTreeHom_mapE_aux {v₀ : T.quotient.V} {y₁ y₂ : T.quotient.E}
    {p₁ : L.quotientGraphOfGroups.Path ⟨v₀⟩ ⟨T.quotient.src y₁⟩}
    {p₂ : L.quotientGraphOfGroups.Path ⟨v₀⟩ ⟨T.quotient.src y₂⟩}
    (h : bassSerreDart p₁ (T.quotient.dart y₁) =
      bassSerreDart p₂ (T.quotient.dart y₂)) :
    L.toGroup (p₁.toπ₁Tree L.tree.darts) • L.dart y₁ =
      L.toGroup (p₂.toπ₁Tree L.tree.darts) • L.dart y₂ := by
  have hy : y₁ = y₂ := by
    have hp := congrArg (bassSerreProjection L.quotientGraphOfGroups v₀).mapE h
    simpa only [bassSerreProjection_mapE_bassSerreDart, T.quotient.dart_val] using hp
  subst hy
  obtain ⟨_, c, hc⟩ := L.quotientGraphOfGroups.bassSerreDart_eq_dart_iff.mp h
  rw [cast_eq] at hc
  rw [Path.Homotopic.toπ₁Tree_eq L.tree.darts hc, Path.toπ₁Tree_cons, map_mul,
    Letter.toπ₁Tree_vertex, toGroup_of, mul_smul, L.α_val_smul_dart]

private theorem toGroup_toπ₁Tree_cast {v₀ b₁ b₂ : T.quotient.V} {hb : b₁ = b₂}
    (p : L.quotientGraphOfGroups.Path ⟨v₀⟩ ⟨b₁⟩) :
    L.toGroup ((cast (congrArg (fun u ↦ L.quotientGraphOfGroups.Path ⟨v₀⟩ ⟨u⟩) hb)
      p).toπ₁Tree L.tree.darts) = L.toGroup (p.toπ₁Tree L.tree.darts) := by
  subst hb; rfl

private noncomputable def universalTreeHomMapV (v₀ : T.quotient.V)
    (x : (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).V) : T.V :=
  L.toGroup ((exists_bassSerreVertex_rep L v₀ x).choose.toπ₁Tree L.tree.darts) •
    L.vertex ((bassSerreProjection L.quotientGraphOfGroups v₀).mapV x)

private theorem universalTreeHomMapV_mk (v₀ : T.quotient.V) {b : T.quotient.V}
    (p : L.quotientGraphOfGroups.Path ⟨v₀⟩ ⟨b⟩) :
    L.universalTreeHomMapV v₀ (bassSerreVertex p) =
      L.toGroup (p.toπ₁Tree L.tree.darts) • L.vertex b := by
  dsimp only [universalTreeHomMapV]
  exact L.universalTreeHom_mapV_aux
    (exists_bassSerreVertex_rep L v₀ (bassSerreVertex p)).choose_spec

private noncomputable def universalTreeHomMapE (v₀ : T.quotient.V)
    (d : (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).E) : T.E :=
  L.toGroup ((exists_bassSerreDart_rep L v₀ d).choose.toπ₁Tree L.tree.darts) •
    L.dart ((bassSerreProjection L.quotientGraphOfGroups v₀).mapE d)

private theorem universalTreeHomMapE_mk (v₀ : T.quotient.V) (y : T.quotient.E)
    (p : L.quotientGraphOfGroups.Path ⟨v₀⟩ ⟨T.quotient.src y⟩) :
    L.universalTreeHomMapE v₀ (bassSerreDart p (T.quotient.dart y)) =
      L.toGroup (p.toπ₁Tree L.tree.darts) • L.dart y := by
  dsimp only [universalTreeHomMapE]
  exact L.universalTreeHom_mapE_aux
    (exists_bassSerreDart_rep L v₀ (bassSerreDart p (T.quotient.dart y))).choose_spec

private theorem universalTreeHom_map_src (v₀ : T.quotient.V)
    (d : (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.E) :
    T.toSerreGraph.src (L.universalTreeHomMapE v₀ d) =
      L.universalTreeHomMapV v₀
        ((L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.src d) := by
  induction d using L.quotientGraphOfGroups.bassSerreTree_dart_induction_on v₀ with | h y p =>
  rw [universalTreeHomMapE_mk]
  change _ = L.universalTreeHomMapV v₀
    ((L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).src
      (bassSerreDart p (T.quotient.dart y)))
  rw [← treeDartMk_def L.quotientGraphOfGroups L.tree v₀ y p, treeBassSerre_src_mk,
    treeVertexMk_def, universalTreeHomMapV_mk, T.src_smul, L.src_dart]

private theorem universalTreeHom_map_rev (v₀ : T.quotient.V)
    (d : (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.E) :
    L.universalTreeHomMapE v₀
        ((L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.rev d) =
      T.toSerreGraph.rev (L.universalTreeHomMapE v₀ d) := by
  induction d using L.quotientGraphOfGroups.bassSerreTree_dart_induction_on v₀ with | h y p =>
  rw [universalTreeHomMapE_mk]
  change L.universalTreeHomMapE v₀
    ((L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).rev
      (bassSerreDart p (T.quotient.dart y))) = _
  rw [← treeDartMk_def L.quotientGraphOfGroups L.tree v₀ y p, treeBassSerre_rev_mk,
    treeDartMk_def, universalTreeHomMapE_mk,
    toGroup_toπ₁Tree_cast (hb := (T.quotient.src_rev y).symm), Path.toπ₁Tree_cons,
    Letter.toπ₁Tree_dart, T.quotient.dart_val, map_mul, toGroup_edge, mul_smul,
    L.twist_smul_dart_rev, T.rev_smul]

/-- Canonical `G`-equivariant Serre graph morphism
`X(L.quotientGraphOfGroups, L.tree) → T`. -/
noncomputable def universalTreeHom (v₀ : T.quotient.V) :
    (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.Hom T.toSerreGraph where
  mapV := L.universalTreeHomMapV v₀
  mapE := L.universalTreeHomMapE v₀
  map_src := L.universalTreeHom_map_src v₀
  map_rev := L.universalTreeHom_map_rev v₀

/-- Definitional unfolding of `L.universalTreeHom`. -/
theorem universalTreeHom_def (v₀ : T.quotient.V) :
    L.universalTreeHom v₀ =
      { mapV := fun x ↦
          L.toGroup ((by exact exists_bassSerreVertex_rep L v₀ x :
            ∃ p : L.quotientGraphOfGroups.Path ⟨v₀⟩
              ⟨(bassSerreProjection L.quotientGraphOfGroups v₀).mapV x⟩,
              bassSerreVertex p = x).choose.toπ₁Tree L.tree.darts) •
            L.vertex ((bassSerreProjection L.quotientGraphOfGroups v₀).mapV x)
        mapE := fun d ↦
          L.toGroup ((by exact exists_bassSerreDart_rep L v₀ d :
            ∃ p : L.quotientGraphOfGroups.Path ⟨v₀⟩
              ⟨T.quotient.src ((bassSerreProjection L.quotientGraphOfGroups v₀).mapE d)⟩,
              bassSerreDart p (T.quotient.dart
                ((bassSerreProjection L.quotientGraphOfGroups v₀).mapE d)) = d).choose.toπ₁Tree
              L.tree.darts) •
            L.dart ((bassSerreProjection L.quotientGraphOfGroups v₀).mapE d)
        map_src := by exact L.universalTreeHom_map_src v₀
        map_rev := by exact L.universalTreeHom_map_rev v₀ } := by
  rfl

/-- Vertex evaluation of `L.universalTreeHom v₀` on `treeVertexMk`. -/
@[simp, grind =] theorem universalTreeHom_mapV_mk (v₀ : T.quotient.V) {b : T.quotient.V}
    (p : L.quotientGraphOfGroups.Path ⟨v₀⟩ ⟨b⟩) :
    (L.universalTreeHom v₀).mapV (L.quotientGraphOfGroups.treeVertexMk L.tree v₀ p) =
      L.toGroup (p.toπ₁Tree L.tree.darts) • L.vertex b := by
  rw [treeVertexMk_def]
  exact L.universalTreeHomMapV_mk v₀ p

/-- Dart evaluation of `L.universalTreeHom v₀` on `treeDartMk`. -/
@[simp, grind =] theorem universalTreeHom_mapE_mk (v₀ : T.quotient.V) (y : T.quotient.E)
    (p : L.quotientGraphOfGroups.Path ⟨v₀⟩ ⟨T.quotient.src y⟩) :
    (L.universalTreeHom v₀).mapE (L.quotientGraphOfGroups.treeDartMk L.tree v₀ y p) =
      L.toGroup (p.toπ₁Tree L.tree.darts) • L.dart y := by
  rw [treeDartMk_def]
  exact L.universalTreeHomMapE_mk v₀ y p

private theorem pi1Tree_induction_path {Γ : SerreGraph.{u, v}}
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (S : Γ.SpanningTree) (a : Γ.V)
    {P : π₁Tree 𝔸 S.darts → Prop} (h : ∀ r : 𝔸.Path ⟨a⟩ ⟨a⟩, P (r.toπ₁Tree S.darts))
    (γ : π₁Tree 𝔸 S.darts) : P γ := by
  have hγ := (S.π₁Equivπ₁Tree a 𝔸).apply_symm_apply γ
  induction h0 : (S.π₁Equivπ₁Tree a 𝔸).symm γ using π₁.induction_on with | h r =>
  rw [h0, SerreGraph.SpanningTree.π₁Equivπ₁Tree_mk] at hγ; rw [← hγ]; exact h r

/-- `L.universalTreeHom v₀` is `L.toGroup`-equivariant on vertices. -/
theorem universalTreeHom_mapV_smul (v₀ : T.quotient.V)
    (γ : π₁Tree L.quotientGraphOfGroups L.tree.darts)
    (x : (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).V) :
    (L.universalTreeHom v₀).mapV (γ • x) = L.toGroup γ • (L.universalTreeHom v₀).mapV x := by
  induction γ using pi1Tree_induction_path L.quotientGraphOfGroups L.tree v₀ with | h r =>
  induction x using L.quotientGraphOfGroups.bassSerreTree_vertex_induction_on v₀ with | h p =>
  rw [← treeVertexMk_def L.quotientGraphOfGroups L.tree v₀ p,
    treeBassSerreGTree_smul_vertex_mk, universalTreeHom_mapV_mk, universalTreeHom_mapV_mk,
    Path.toπ₁Tree_comp, map_mul, mul_smul]

/-- `L.universalTreeHom v₀` is `L.toGroup`-equivariant on darts. -/
theorem universalTreeHom_mapE_smul (v₀ : T.quotient.V)
    (γ : π₁Tree L.quotientGraphOfGroups L.tree.darts)
    (d : (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).E) :
    (L.universalTreeHom v₀).mapE (γ • d) = L.toGroup γ • (L.universalTreeHom v₀).mapE d := by
  induction γ using pi1Tree_induction_path L.quotientGraphOfGroups L.tree v₀ with | h r =>
  induction d using L.quotientGraphOfGroups.bassSerreTree_dart_induction_on v₀ with | h y p =>
  rw [← treeDartMk_def L.quotientGraphOfGroups L.tree v₀ y p,
    treeBassSerreGTree_smul_dart_mk, universalTreeHom_mapE_mk, universalTreeHom_mapE_mk,
    Path.toπ₁Tree_comp, map_mul, mul_smul]

private theorem universalTree_preconnected (v₀ : T.quotient.V) :
    (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.Preconnected :=
  ((SerreGraph.connected_iff _).mp
    (bassSerreTree L.quotientGraphOfGroups v₀).isTree.connected).2

private theorem universalTreeHom_locallyInjective (v₀ : T.quotient.V) :
    ∀ e e' : (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.E,
      (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.src e =
        (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.src e' →
      (L.universalTreeHom v₀).mapE e = (L.universalTreeHom v₀).mapE e' → e = e' := by
  intro d₁ d₂ hsrc heq
  induction d₁ using L.quotientGraphOfGroups.bassSerreTree_dart_induction_on v₀ with | h y₁ p₁ =>
  induction d₂ using L.quotientGraphOfGroups.bassSerreTree_dart_induction_on v₀ with | h y₂ p₂ =>
  rw [← treeDartMk_def L.quotientGraphOfGroups L.tree v₀ y₁ p₁,
    ← treeDartMk_def L.quotientGraphOfGroups L.tree v₀ y₂ p₂] at hsrc heq ⊢
  rw [universalTreeHom_mapE_mk, universalTreeHom_mapE_mk] at heq
  have hy : y₁ = y₂ := by
    simpa only [T.quotientMap_mapE_smul, L.quotientMap_dart] using congrArg T.quotientMap.mapE heq
  subst hy
  rw [treeBassSerre_src_mk, treeBassSerre_src_mk, treeVertexMk_def, treeVertexMk_def] at hsrc
  obtain ⟨g, hg⟩ := bassSerreVertex_eq_bassSerreVertex_iff.mp hsrc.symm
  have hp₁ : L.toGroup (p₁.toπ₁Tree L.tree.darts) =
      L.toGroup (p₂.toπ₁Tree L.tree.darts) * g.1 := by
    rw [Path.Homotopic.toπ₁Tree_eq L.tree.darts hg, Path.toπ₁Tree_cons, map_mul,
      Letter.toπ₁Tree_vertex, toGroup_of]
  rw [hp₁, mul_smul] at heq
  have hg_smul : g.1 • L.dart y₁ = L.dart y₁ := by
    simpa only [← mul_smul, inv_mul_cancel_left, inv_mul_cancel, one_smul] using
      congrArg ((L.toGroup (p₂.toπ₁Tree L.tree.darts))⁻¹ • ·) heq
  obtain ⟨c, rfl⟩ := L.exists_α_eq_of_smul_dart_eq y₁ g hg_smul
  rw [treeDartMk_def, treeDartMk_def]
  exact L.quotientGraphOfGroups.bassSerreDart_eq_dart_iff.mpr
    ⟨rfl, c, by simpa only [cast_eq] using hg⟩

private theorem universalTreeHom_locallySurjective (v₀ : T.quotient.V) :
    ∀ d : T.toSerreGraph.E, T.toSerreGraph.src d ∈ Set.range (L.universalTreeHom v₀).mapV →
      d ∈ Set.range (L.universalTreeHom v₀).mapE := by
  intro d ⟨x, hx⟩
  induction x using L.quotientGraphOfGroups.bassSerreTree_vertex_induction_on v₀ with | @h b p =>
  rw [← treeVertexMk_def L.quotientGraphOfGroups L.tree v₀ p, universalTreeHom_mapV_mk] at hx
  set γ₁ := L.toGroup (p.toπ₁Tree L.tree.darts)
  have hsrc : T.src (γ₁⁻¹ • d) = L.vertex b := by rw [T.src_smul, ← hx, inv_smul_smul]
  obtain ⟨g, hg, hgd⟩ := L.exists_smul_dart_eq hsrc
  have he : T.quotient.src (T.quotientMap.mapE d) = b := by
    rw [T.quotientMap.map_src, ← hx, T.quotientMap_mapV_smul, L.quotientMap_vertex]
  rw [T.quotientMap_mapE_smul] at hgd; subst he
  let gv : L.quotientGraphOfGroups.vertexGroup (T.quotient.src (T.quotientMap.mapE d)) := ⟨g, hg⟩
  refine ⟨L.quotientGraphOfGroups.treeDartMk L.tree v₀ (T.quotientMap.mapE d)
    (p.cons (.vertex gv)), ?_⟩
  rw [universalTreeHom_mapE_mk, Path.toπ₁Tree_cons, map_mul, Letter.toπ₁Tree_vertex,
    toGroup_of, mul_smul, hgd, smul_inv_smul]

/-- **Bass–Serre Tree Reconstruction Isomorphism**: `X(L.quotientGraphOfGroups, L.tree) ≃ T`. -/
noncomputable def universalTreeIso (v₀ : T.quotient.V) :
    (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.Iso T.toSerreGraph :=
  have : Nonempty (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).V :=
    ⟨L.quotientGraphOfGroups.treeBaseVertex L.tree v₀ v₀⟩
  SerreGraph.Iso.ofLocallyBijective (L.universalTreeHom v₀) (L.universalTree_preconnected v₀)
    ((SerreGraph.connected_iff _).mp T.isTree.connected).2 T.isTree.isAcyclic
    (L.universalTreeHom_locallyInjective v₀) (L.universalTreeHom_locallySurjective v₀)

/-- Definitional unfolding of `L.universalTreeIso`. -/
theorem universalTreeIso_def (v₀ : T.quotient.V) :
    L.universalTreeIso v₀ =
      @SerreGraph.Iso.ofLocallyBijective _ _ (L.universalTreeHom v₀)
        ⟨L.quotientGraphOfGroups.treeBaseVertex L.tree v₀ v₀⟩
        (by exact L.universalTree_preconnected v₀)
        ((SerreGraph.connected_iff _).mp T.isTree.connected).2 T.isTree.isAcyclic
        (by exact L.universalTreeHom_locallyInjective v₀)
        (by exact L.universalTreeHom_locallySurjective v₀) := by
  rfl

/-- `L.universalTreeIso v₀` sends `treeBaseVertex L.tree v₀ b` to `L.vertex b`. -/
@[simp, grind =] theorem universalTreeIso_equivV_treeBaseVertex (v₀ b : T.quotient.V) :
    (L.universalTreeIso v₀).equivV (L.quotientGraphOfGroups.treeBaseVertex L.tree v₀ b) =
      L.vertex b := by
  rw [universalTreeIso_def, SerreGraph.Iso.ofLocallyBijective_equivV_apply, treeBaseVertex_def,
    ← treeVertexMk_def, universalTreeHom_mapV_mk, Path.toπ₁Tree_ofGraphPath_eq_one _ _
      (fun _ ↦ L.tree.mem_of_mem_darts_path), map_one, one_smul]

/-- `L.universalTreeIso v₀` sends `treeBaseDart L.tree v₀ y` to `L.dart y`. -/
@[simp, grind =] theorem universalTreeIso_equivE_treeBaseDart (v₀ : T.quotient.V)
    (y : T.quotient.E) : (L.universalTreeIso v₀).equivE
      (L.quotientGraphOfGroups.treeBaseDart L.tree v₀ y) = L.dart y := by
  rw [universalTreeIso_def, SerreGraph.Iso.ofLocallyBijective_equivE_apply, treeBaseDart_def,
    ← treeDartMk_def, universalTreeHom_mapE_mk, Path.toπ₁Tree_ofGraphPath_eq_one _ _
      (fun _ ↦ L.tree.mem_of_mem_darts_path), map_one, one_smul]

/-- `L.universalTreeIso v₀` is `L.toGroup`-equivariant on vertices. -/
@[simp, grind =] theorem universalTreeIso_equivV_smul (v₀ : T.quotient.V)
    (γ : π₁Tree L.quotientGraphOfGroups L.tree.darts)
    (x : (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).V) :
    (L.universalTreeIso v₀).equivV (γ • x) = L.toGroup γ • (L.universalTreeIso v₀).equivV x := by
  simp only [universalTreeIso_def, SerreGraph.Iso.ofLocallyBijective_equivV_apply]
  exact L.universalTreeHom_mapV_smul v₀ γ x

/-- `L.universalTreeIso v₀` is `L.toGroup`-equivariant on darts. -/
@[simp, grind =] theorem universalTreeIso_equivE_smul (v₀ : T.quotient.V)
    (γ : π₁Tree L.quotientGraphOfGroups L.tree.darts)
    (d : (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).E) :
    (L.universalTreeIso v₀).equivE (γ • d) = L.toGroup γ • (L.universalTreeIso v₀).equivE d := by
  simp only [universalTreeIso_def, SerreGraph.Iso.ofLocallyBijective_equivE_apply]
  exact L.universalTreeHom_mapE_smul v₀ γ d

/-- **Bass–Serre Fundamental Group Isomorphism** (bijectivity of `L.toGroup`). -/
theorem toGroup_bijective : Function.Bijective L.toGroup := by
  have : Nonempty T.V := ((SerreGraph.connected_iff _).mp T.quotient_connected).1.elim
    fun v ↦ ⟨L.vertex v⟩
  let v₀ : T.quotient.V := T.quotientMap.mapV (Classical.arbitrary T.V)
  let 𝔸 := L.quotientGraphOfGroups; let φ := L.universalTreeIso v₀
  have hinj : Function.Injective L.toGroup := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro γ hγ
    rw [MonoidHom.mem_ker] at hγ
    have hfix : γ ∈ MulAction.stabilizer (π₁Tree 𝔸 L.tree.darts)
        (𝔸.treeBaseVertex L.tree v₀ v₀) :=
      MulAction.mem_stabilizer_iff.mpr (φ.equivV.injective
        (by rw [L.universalTreeIso_equivV_smul, hγ, one_smul]))
    rw [𝔸.stabilizer_treeBaseVertex L.tree v₀ v₀, MonoidHom.mem_range] at hfix
    obtain ⟨g, rfl⟩ := hfix; rw [L.toGroup_of] at hγ
    have hg1 : g = 1 := Subtype.ext hγ; rw [hg1, map_one]
  refine ⟨hinj, fun g ↦ ?_⟩
  let y := φ.equivV.symm (g • L.vertex v₀)
  have hproj : (bassSerreProjection 𝔸 v₀).mapV y =
      (bassSerreProjection 𝔸 v₀).mapV (𝔸.treeBaseVertex L.tree v₀ v₀) := by
    have hmap : ∀ z : (𝔸.treeBassSerreGTree L.tree v₀).V,
        T.quotientMap.mapV (φ.equivV z) = (bassSerreProjection 𝔸 v₀).mapV z := by
      intro z
      induction z using 𝔸.bassSerreTree_vertex_induction_on v₀ with | h p =>
      rw [← treeVertexMk_def 𝔸 L.tree v₀ p]
      dsimp only [φ]
      rw [universalTreeIso_def, SerreGraph.Iso.ofLocallyBijective_equivV_apply,
        L.universalTreeHom_mapV_mk, T.quotientMap_mapV_smul, L.quotientMap_vertex,
        treeVertexMk_def, bassSerreProjection_mapV_bassSerreVertex]
    rw [← hmap y, Equiv.apply_symm_apply, T.quotientMap_mapV_smul, L.quotientMap_vertex,
      bassSerreProjection_mapV_treeBaseVertex]
  obtain ⟨γ₁, hγ₁⟩ :=
    (𝔸.orbit_treeBassSerreVertex_eq_iff L.tree v₀ (𝔸.treeBaseVertex L.tree v₀ v₀) y).mpr hproj.symm
  have h1 : L.toGroup γ₁ • L.vertex v₀ = g • L.vertex v₀ := by
    calc L.toGroup γ₁ • L.vertex v₀ = φ.equivV (γ₁ • 𝔸.treeBaseVertex L.tree v₀ v₀) := by
            rw [L.universalTreeIso_equivV_smul, L.universalTreeIso_equivV_treeBaseVertex]
      _ = φ.equivV y := congrArg φ.equivV hγ₁
      _ = g • L.vertex v₀ := φ.equivV.apply_symm_apply _
  have hstab : (L.toGroup γ₁)⁻¹ * g ∈ MulAction.stabilizer G (L.vertex v₀) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← h1, inv_smul_smul]
  let gv₀ : L.quotientGraphOfGroups.vertexGroup v₀ := ⟨(L.toGroup γ₁)⁻¹ * g, hstab⟩
  refine ⟨γ₁ * π₁Tree.of L.tree.darts v₀ gv₀, ?_⟩
  rw [map_mul, L.toGroup_of]; change L.toGroup γ₁ * ((L.toGroup γ₁)⁻¹ * g) = g; group

/-- **Bass–Serre Fundamental Group Isomorphism** `π₁Tree L.quotientGraphOfGroups L.tree.darts ≃* G`.
-/
noncomputable def treeπ₁Equiv : π₁Tree L.quotientGraphOfGroups L.tree.darts ≃* G :=
  MulEquiv.ofBijective L.toGroup L.toGroup_bijective

/-- Definitional unfolding of `L.treeπ₁Equiv`. -/
theorem treeπ₁Equiv_def :
    L.treeπ₁Equiv = MulEquiv.ofBijective L.toGroup L.toGroup_bijective := by
  rfl

/-- Inverse homomorphism `fromGroup : G →* π₁Tree L.quotientGraphOfGroups L.tree.darts`. -/
noncomputable def fromGroup : G →* π₁Tree L.quotientGraphOfGroups L.tree.darts :=
  L.treeπ₁Equiv.symm.toMonoidHom

/-- Definitional unfolding of `L.fromGroup`. -/
theorem fromGroup_def : L.fromGroup = L.treeπ₁Equiv.symm.toMonoidHom := by
  rfl

/-- Forward evaluation of `L.treeπ₁Equiv` equals `L.toGroup`. -/
theorem treeπ₁Equiv_apply (γ : π₁Tree L.quotientGraphOfGroups L.tree.darts) :
    L.treeπ₁Equiv γ = L.toGroup γ := (rfl)

/-- Inverse evaluation of `L.treeπ₁Equiv` equals `L.fromGroup`. -/
theorem treeπ₁Equiv_symm_apply (g : G) : L.treeπ₁Equiv.symm g = L.fromGroup g := by
  rfl

/-- Evaluation of `L.fromGroup` equals `L.treeπ₁Equiv.symm`. -/
theorem fromGroup_apply (g : G) : L.fromGroup g = L.treeπ₁Equiv.symm g := by
  rfl

/-- Evaluating `L.treeπ₁Equiv` on vertex group generators. -/
@[simp, grind =] theorem treeπ₁Equiv_of (b : T.quotient.V)
    (g : L.quotientGraphOfGroups.vertexGroup b) :
    L.treeπ₁Equiv (π₁Tree.of L.tree.darts b g) = g.1 := L.toGroup_of b g

/-- Evaluating `L.treeπ₁Equiv` on dart generators. -/
@[simp, grind =] theorem treeπ₁Equiv_edge (y : T.quotient.E) :
    L.treeπ₁Equiv (π₁Tree.edge L.tree.darts y) = L.twist y := L.toGroup_edge y

/-- `L.toGroup (L.fromGroup g) = g`. -/
@[simp, grind =] theorem toGroup_fromGroup (g : G) :
    L.toGroup (L.fromGroup g) = g := by
  rw [fromGroup_apply]
  exact L.treeπ₁Equiv.apply_symm_apply g

/-- `L.fromGroup (L.toGroup γ) = γ`. -/
@[simp, grind =] theorem fromGroup_toGroup (γ : π₁Tree L.quotientGraphOfGroups L.tree.darts) :
    L.fromGroup (L.toGroup γ) = γ := by
  rw [fromGroup_apply, ← treeπ₁Equiv_apply]
  exact L.treeπ₁Equiv.symm_apply_apply γ

/-- Inverse of `L.universalTreeIso v₀` is `L.fromGroup`-equivariant on vertices. -/
@[simp, grind =] theorem universalTreeIso_equivV_symm_smul (v₀ : T.quotient.V) (g : G) (y : T.V) :
    (L.universalTreeIso v₀).equivV.symm (g • y) =
      L.fromGroup g • (L.universalTreeIso v₀).equivV.symm y := by
  apply (L.universalTreeIso v₀).equivV.injective
  simp only [Equiv.apply_symm_apply, L.universalTreeIso_equivV_smul, L.toGroup_fromGroup]

/-- Inverse of `L.universalTreeIso v₀` is `L.fromGroup`-equivariant on darts. -/
@[simp, grind =] theorem universalTreeIso_equivE_symm_smul (v₀ : T.quotient.V) (g : G) (e : T.E) :
    (L.universalTreeIso v₀).equivE.symm (g • e) =
      L.fromGroup g • (L.universalTreeIso v₀).equivE.symm e := by
  apply (L.universalTreeIso v₀).equivE.injective
  simp only [Equiv.apply_symm_apply, L.universalTreeIso_equivE_smul, L.toGroup_fromGroup]

end Lifting

/-- **Bass–Serre Fundamental Reconstruction Theorem**: every `G`-tree `T` is equivariantly
isomorphic to the spanning-tree universal Bass–Serre tree of its quotient graph of groups. -/
theorem exists_bassSerre_reconstruction {G : Type w} [Group G] (T : GTree.{u, v} G)
    (T₀ : T.quotient.SpanningTree) :
    ∃ (v₀ : T.quotient.V) (L : T.Lifting) (_ : L.tree = T₀)
      (e : π₁Tree L.quotientGraphOfGroups L.tree.darts ≃* G)
      (φ : (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.Iso T.toSerreGraph),
      (∀ γ x, φ.equivV (γ • x) = e γ • φ.equivV x) ∧
      (∀ γ d, φ.equivE (γ • d) = e γ • φ.equivE d) := by
  obtain ⟨v⟩ := ((SerreGraph.connected_iff _).mp T.quotient_connected).1
  obtain ⟨x₀, -⟩ := T.quotientMap_mapV_surjective v
  obtain ⟨L, hT, -⟩ := T.exists_lifting T₀ x₀
  exact ⟨T.quotientMap.mapV x₀, L, hT, L.treeπ₁Equiv, L.universalTreeIso (T.quotientMap.mapV x₀),
    L.universalTreeIso_equivV_smul _, L.universalTreeIso_equivE_smul _⟩

/-- **Reconstruction Witness on `GTree.line`**: recovers `Multiplicative ℤ` and an equivariant
tree isomorphism with nontrivial translation by `Multiplicative.ofAdd 1`. -/
theorem exists_line_bassSerre_reconstruction :
    ∃ (T₀ : GTree.line.quotient.SpanningTree) (v₀ : GTree.line.quotient.V)
      (L : GTree.line.Lifting) (_ : L.tree = T₀)
      (e : π₁Tree L.quotientGraphOfGroups L.tree.darts ≃* Multiplicative ℤ)
      (φ : (L.quotientGraphOfGroups.treeBassSerreGTree L.tree v₀).toSerreGraph.Iso
        GTree.line.toSerreGraph),
      (∀ γ x, φ.equivV (γ • x) = e γ • φ.equivV x) ∧
      (∀ γ d, φ.equivE (γ • d) = e γ • φ.equivE d) ∧
      φ.equivV (e.symm (Multiplicative.ofAdd (1 : ℤ)) •
        L.quotientGraphOfGroups.treeBaseVertex L.tree v₀ v₀) ≠
        φ.equivV (L.quotientGraphOfGroups.treeBaseVertex L.tree v₀ v₀) := by
  obtain ⟨T₀⟩ := GTree.line.quotient.exists_spanningTree GTree.line.quotient_connected
  obtain ⟨v₀, L, hT, e, φ, hV, hE⟩ := exists_bassSerre_reconstruction GTree.line T₀
  refine ⟨T₀, v₀, L, hT, e, φ, hV, hE, fun h ↦ ?_⟩
  rw [hV, MulEquiv.apply_symm_apply] at h
  have hline := congrArg SerreGraph.lineVertexEquiv h
  rw [GTree.lineVertexEquiv_line_smul, toAdd_ofAdd] at hline; omega

end TauCeti.GTree
