/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Combinatorics.Polytope.Maniplex.Covering

/-!
# Quotient Premaniplexes, Symmetry Type Graphs, and Automorphism Lifting

Quotients of `n`-edge-colored graphs by subgroups of `ColorAut X`, universal property of quotient
premaniplexes, symmetry type graphs `X / ColorAut X`, automorphism projection criteria, and
Malnič's split-extension lifting theorem for voltage coverings of edge-colored graphs.

## Main declarations

* `PaperLib.Maniplex.quotientPremaniplex`,
  `PaperLib.Maniplex.isPremaniplex_quotientPremaniplex`,
  `PaperLib.Maniplex.connected_quotientPremaniplex`, `PaperLib.Maniplex.quotientProj`,
  `PaperLib.Maniplex.isCovering_quotientProj`, `PaperLib.Maniplex.quotientPremaniplexLift`,
  `PaperLib.Maniplex.symmetryTypeGraph`, `PaperLib.Maniplex.symmetryTypeGraphVertexEquiv`,
  `PaperLib.Maniplex.IsRegularGraph.subsingleton_symmetryTypeGraph`,
  `PaperLib.Maniplex.IsRegularGraph.unique_symmetryTypeGraph`.
* `PaperLib.Maniplex.ColorHom.projectsTo_of_exists`,
  `PaperLib.Maniplex.ColorHom.IsCovering.projectsTo_unique`,
  `PaperLib.Maniplex.ColorAut.projectsTo`, `PaperLib.Maniplex.liftedColorAutSubgroup`,
  `PaperLib.Maniplex.malnicLiftSectionColor`, `PaperLib.Maniplex.malnic_split_lifting_color`.
* `PaperLib.Maniplex.polygonDoubleVoltage`, `PaperLib.Maniplex.polygonDoubleCover`,
  `PaperLib.Maniplex.isManiplex_polygonDoubleCover`,
  `PaperLib.Maniplex.polygonDoubleCoverProj`,
  `PaperLib.Maniplex.isCovering_polygonDoubleCoverProj`,
  `PaperLib.Maniplex.unique_symmetryTypeGraph_polygonManiplex_four`,
  `PaperLib.Maniplex.not_isManiplex_symmetryTypeGraph_polygonManiplex_four`.

## References

* G. Cunningham, M. Del Río-Francos, I. Hubard, M. Toledo, *Symmetry Type Graphs of Polytopes
  and Maniplexes*, Annals of Combinatorics 19 (2015), 243–268, DOI: 10.1007/s00026-015-0263-z.
* A. Malnič, *Group actions, coverings and lifts of automorphisms*, Discrete Mathematics
  182 (1998), 203–218, DOI: 10.1016/s0012-365x(97)00141-6.
* A. Malnič, R. Nedela, M. Škoviera, *Lifting Graph Automorphisms by Voltage Assignments*,
  European Journal of Combinatorics 21 (2000), 927–947, DOI: 10.1006/eujc.2000.0390.
-/

public section

universe u v w x y z

namespace PaperLib.Maniplex

/-! ### 1. Quotients by automorphism subgroups and symmetry type graphs -/

section
variable {n : ℕ}

instance instMulActionSubgroupOpV (X : EdgeColoredGraph.{u, v} n) (A : Subgroup (ColorAut X)) :
    MulAction Aᵐᵒᵖ X.V where
  smul φ v := φ.unop.1.actV v; one_smul _ := rfl; mul_smul _ _ _ := rfl

@[simp, grind =] theorem subgroup_op_smul_eq_actV {X : EdgeColoredGraph.{u, v} n}
    {A : Subgroup (ColorAut X)} (φ : A) (v : X.V) : (MulOpposite.op φ) • v = φ.1.actV v := rfl

/-- Quotient `n`-edge-colored graph `X / A` on `Aᵐᵒᵖ`-orbits of vertices `X.V`. -/
@[expose] noncomputable def quotientPremaniplex (X : EdgeColoredGraph.{u, v} n)
    (A : Subgroup (ColorAut X)) : EdgeColoredGraph.{u, u} n :=
  EdgeColoredGraph.ofAdj
    (fun (q : MulAction.orbitRel.Quotient Aᵐᵒᵖ X.V) (i : Fin n) ↦
      Quotient.lift (fun v ↦ (⟦X.adj v i⟧ : MulAction.orbitRel.Quotient Aᵐᵒᵖ X.V))
        (fun u v h ↦ by
          rcases h with ⟨φ, hφ⟩; refine Quotient.sound ⟨φ, ?_⟩
          change φ.unop.1.actV (X.adj v i) = X.adj u i
          rw [ColorAut.actV_adj]; exact congrArg (fun x ↦ X.adj x i) hφ) q)
    fun q i ↦ by
      induction q using Quotient.ind with | _ v => exact Quotient.sound ⟨1, (X.adj_adj v i).symm⟩

@[simp, grind =] theorem quotientPremaniplex_adj (X : EdgeColoredGraph.{u, v} n)
    (A : Subgroup (ColorAut X)) (v : X.V) (i : Fin n) :
    (quotientPremaniplex X A).adj (⟦v⟧ : (quotientPremaniplex X A).V) i = ⟦X.adj v i⟧ :=
  EdgeColoredGraph.ofAdj_adj _ _ ⟦v⟧ i

/-- Canonical projection homomorphism `X → X / A`. -/
@[expose] noncomputable def quotientProj (X : EdgeColoredGraph.{u, v} n)
    (A : Subgroup (ColorAut X)) : ColorHom X (quotientPremaniplex X A) :=
  ColorHom.ofMapV (fun v ↦ (⟦v⟧ : (quotientPremaniplex X A).V))
    fun v i ↦ (quotientPremaniplex_adj X A v i).symm

@[simp, grind =] theorem quotientProj_mapV (X : EdgeColoredGraph.{u, v} n)
    (A : Subgroup (ColorAut X)) (v : X.V) :
    (quotientProj X A).mapV v = (⟦v⟧ : (quotientPremaniplex X A).V) := rfl

theorem isCovering_quotientProj (X : EdgeColoredGraph.{u, v} n) (A : Subgroup (ColorAut X)) :
    (quotientProj X A).IsCovering := Quotient.exists_rep

instance isPremaniplex_quotientPremaniplex (X : EdgeColoredGraph.{u, v} n) [IsPremaniplex X]
    (A : Subgroup (ColorAut X)) : IsPremaniplex (quotientPremaniplex X A) :=
  (isCovering_quotientProj X A).isPremaniplex_target

theorem connected_quotientPremaniplex {X : EdgeColoredGraph.{u, v} n}
    (hconn : X.toDartGraph.Connected) (A : Subgroup (ColorAut X)) :
    (quotientPremaniplex X A).toDartGraph.Connected :=
  (isCovering_quotientProj X A).connected_target hconn

/-- Universal property of `quotientPremaniplex X A`. -/
@[expose] noncomputable def quotientPremaniplexLift {X : EdgeColoredGraph.{u, v} n}
    {Y : EdgeColoredGraph.{w, x} n} {A : Subgroup (ColorAut X)} (f : ColorHom X Y)
    (hf : ∀ φ ∈ A, ∀ v : X.V, f.mapV (φ.actV v) = f.mapV v) :
    ColorHom (quotientPremaniplex X A) Y :=
  ColorHom.ofMapV
    (Quotient.lift f.mapV fun u v h ↦ by
      rcases h with ⟨φ, hφ⟩; change φ.unop.1.actV v = u at hφ
      rw [← hφ, hf φ.unop.1 φ.unop.2 v])
    fun q i ↦ by
      induction q using Quotient.ind with | _ v => rw [quotientPremaniplex_adj]; exact f.map_adj v i

@[simp, grind =] theorem quotientPremaniplexLift_comp {X : EdgeColoredGraph.{u, v} n}
    {Y : EdgeColoredGraph.{w, x} n} {A : Subgroup (ColorAut X)} (f : ColorHom X Y)
    (hf : ∀ φ ∈ A, ∀ v : X.V, f.mapV (φ.actV v) = f.mapV v) :
    (quotientPremaniplexLift f hf).comp (quotientProj X A) = f := ColorHom.ext_mapV fun _ ↦ rfl

@[simp, grind =] theorem quotientPremaniplexLift_mapV {X : EdgeColoredGraph.{u, v} n}
    {Y : EdgeColoredGraph.{w, x} n} {A : Subgroup (ColorAut X)} (f : ColorHom X Y)
    (hf : ∀ φ ∈ A, ∀ v : X.V, f.mapV (φ.actV v) = f.mapV v) (v : X.V) :
    (quotientPremaniplexLift f hf).mapV (⟦v⟧ : (quotientPremaniplex X A).V) = f.mapV v := rfl

theorem quotientPremaniplexLift_unique {X : EdgeColoredGraph.{u, v} n}
    {Y : EdgeColoredGraph.{w, x} n} {A : Subgroup (ColorAut X)} (f : ColorHom X Y)
    (hf : ∀ φ ∈ A, ∀ v : X.V, f.mapV (φ.actV v) = f.mapV v)
    (g : ColorHom (quotientPremaniplex X A) Y) (hg : g.comp (quotientProj X A) = f) :
    g = quotientPremaniplexLift f hf := ColorHom.ext_mapV fun q ↦ by
  induction q using Quotient.ind with | _ v => exact congrArg (fun k : ColorHom X Y ↦ k.mapV v) hg

/-- The symmetry type graph of `X`, defined as the quotient `X / ⊤` by `ColorAut X`. -/
@[expose] noncomputable def symmetryTypeGraph (X : EdgeColoredGraph.{u, v} n) :
    EdgeColoredGraph.{u, u} n := quotientPremaniplex X ⊤

theorem symmetryTypeGraph_def (X : EdgeColoredGraph.{u, v} n) :
    symmetryTypeGraph X = quotientPremaniplex X ⊤ := rfl

instance isPremaniplex_symmetryTypeGraph (X : EdgeColoredGraph.{u, v} n) [IsPremaniplex X] :
    IsPremaniplex (symmetryTypeGraph X) := isPremaniplex_quotientPremaniplex X ⊤

theorem connected_symmetryTypeGraph {X : EdgeColoredGraph.{u, v} n}
    (hconn : X.toDartGraph.Connected) : (symmetryTypeGraph X).toDartGraph.Connected :=
  connected_quotientPremaniplex hconn ⊤

/-- Canonical bijection between vertices of `symmetryTypeGraph X` and flag orbits of
`ColorAut X`. -/
@[expose] def symmetryTypeGraphVertexEquiv (X : EdgeColoredGraph.{u, v} n) :
    (symmetryTypeGraph X).V ≃ MulAction.orbitRel.Quotient (ColorAut X)ᵐᵒᵖ X.V where
  toFun := Quotient.lift (fun v ↦ ⟦v⟧) fun _ _ ⟨φ, hφ⟩ ↦
    Quotient.sound ⟨MulOpposite.op φ.unop.1, hφ⟩
  invFun := Quotient.lift (fun v ↦ (⟦v⟧ : (symmetryTypeGraph X).V)) fun _ _ ⟨φ, hφ⟩ ↦
    Quotient.sound ⟨MulOpposite.op ⟨φ.unop, Subgroup.mem_top _⟩, hφ⟩
  left_inv q := by induction q using Quotient.ind with | _ v => rfl
  right_inv q := by induction q using Quotient.ind with | _ v => rfl

theorem IsRegularGraph.subsingleton_symmetryTypeGraph {X : EdgeColoredGraph.{u, v} n}
    (hreg : IsRegularGraph X) : Subsingleton (symmetryTypeGraph X).V := by
  have hpre : MulAction.IsPretransitive (ColorAut X)ᵐᵒᵖ X.V := hreg.2
  have hsub := (MulAction.pretransitive_iff_subsingleton_quotient (ColorAut X)ᵐᵒᵖ X.V).mp hpre
  exact (symmetryTypeGraphVertexEquiv X).subsingleton

theorem IsRegularGraph.unique_symmetryTypeGraph {X : EdgeColoredGraph.{u, v} n}
    (hreg : IsRegularGraph X) : Nonempty (Unique (symmetryTypeGraph X).V) := by
  have hsub : Subsingleton (symmetryTypeGraph X).V := hreg.subsingleton_symmetryTypeGraph
  obtain ⟨v₀⟩ := hreg.1.1; exact ⟨⟨⟨⟦v₀⟧⟩, fun q ↦ Subsingleton.elim q ⟦v₀⟧⟩⟩
end

/-! ### 2. Automorphism projection and Malnič split-extension lifting -/

section
variable {n : ℕ}

theorem ColorHom.projectsTo_of_exists {M : EdgeColoredGraph.{u, v} n}
    {X : EdgeColoredGraph.{w, x} n} (hM : M.toDartGraph.Connected) (p : ColorHom M X)
    (τ' : ColorAut M) (τ : ColorAut X)
    (hΦ : ∃ Φ : M.V, p.mapV (τ'.actV Φ) = τ.actV (p.mapV Φ)) :
    p.comp τ'.toColorHom = τ.toColorHom.comp p := by
  obtain ⟨Φ, hΦ⟩ := hΦ; exact ColorHom.eq_of_apply_eq hM (v₀ := Φ) hΦ

theorem ColorHom.IsCovering.projectsTo_unique {M : EdgeColoredGraph.{u, v} n}
    {X : EdgeColoredGraph.{w, x} n} {p : ColorHom M X} (hp : p.IsCovering) (τ' : ColorAut M)
    {τ₁ τ₂ : ColorAut X} (h₁ : p.comp τ'.toColorHom = τ₁.toColorHom.comp p)
    (h₂ : p.comp τ'.toColorHom = τ₂.toColorHom.comp p) : τ₁ = τ₂ := by
  refine ColorAut.ext_actV fun x ↦ ?_; obtain ⟨v, rfl⟩ := hp x
  exact (congrArg (fun f : ColorHom M X ↦ f.mapV v) h₁).symm.trans
    (congrArg (fun f : ColorHom M X ↦ f.mapV v) h₂)

namespace ColorAut
variable {X : EdgeColoredGraph.{u, v} n} {G : Type w} [Group G]

/-- An automorphism `φ` of `X.derivedEdgeColored ξ hξ` *projects* to `τ : ColorAut X`. -/
@[expose] def projectsTo {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (φ : ColorAut (X.derivedEdgeColored ξ hξ)) (τ : ColorAut X) : Prop :=
  (X.derivedColorProj ξ hξ).comp φ.toColorHom = τ.toColorHom.comp (X.derivedColorProj ξ hξ)

theorem projectsTo_def {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (φ : ColorAut (X.derivedEdgeColored ξ hξ)) (τ : ColorAut X) :
    φ.projectsTo hξ τ = ((X.derivedColorProj ξ hξ).comp φ.toColorHom =
      τ.toColorHom.comp (X.derivedColorProj ξ hξ)) := rfl

theorem projectsTo_iff_dart {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (φ : ColorAut (X.derivedEdgeColored ξ hξ)) (τ : ColorAut X) :
    φ.projectsTo hξ τ ↔ X.toDartGraph.projectsTo hξ (toDartAutHom _ φ) (toDartAutHom X τ) := by
  let φ' : (X.toDartGraph.derivedGraph ξ hξ).Aut := toDartAutHom _ φ
  change _ ↔ X.toDartGraph.projectsTo hξ φ' (toDartAutHom X τ); rw [DartGraph.projectsTo_iff]
  constructor
  · intro h; refine ⟨fun v g ↦ ?_, fun d g ↦ ?_⟩
    · let vg : (X.derivedEdgeColored ξ hξ).V := (v, g)
      exact congrArg (fun f : ColorHom (X.derivedEdgeColored ξ hξ) X ↦ f.mapV vg) h
    · let dg : (X.derivedEdgeColored ξ hξ).D := (d, g)
      exact congrArg (fun f : ColorHom (X.derivedEdgeColored ξ hξ) X ↦ f.mapD dg) h
  · intro h; exact ColorHom.ext_mapV fun ⟨v, g⟩ ↦ h.1 v g

@[grind =] theorem projectsTo_iff {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (φ : ColorAut (X.derivedEdgeColored ξ hξ)) (τ : ColorAut X) :
    φ.projectsTo hξ τ ↔ ∀ (v : X.V) (g : G),
      (φ.actV ((v, g) : (X.derivedEdgeColored ξ hξ).V)).1 = τ.actV v := by
  refine ⟨fun h v g ↦ ?_, fun h ↦ ColorHom.ext_mapV fun ⟨v, g⟩ ↦ h v g⟩
  let vg : (X.derivedEdgeColored ξ hξ).V := (v, g)
  exact congrArg (fun f : ColorHom (X.derivedEdgeColored ξ hξ) X ↦ f.mapV vg) h

theorem projectsTo_one {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ) :
    projectsTo hξ (1 : ColorAut (X.derivedEdgeColored ξ hξ)) 1 := by
  rw [projectsTo_iff]; exact fun _ _ ↦ rfl

theorem projectsTo.mul {ξ : X.D → G} {hξ : X.toDartGraph.IsDartVoltage ξ}
    {φ₁ φ₂ : ColorAut (X.derivedEdgeColored ξ hξ)} {τ₁ τ₂ : ColorAut X}
    (h₁ : φ₁.projectsTo hξ τ₁) (h₂ : φ₂.projectsTo hξ τ₂) :
    (φ₁ * φ₂).projectsTo hξ (τ₁ * τ₂) := by
  rw [projectsTo] at h₁ h₂ ⊢; rw [toColorHom_mul, toColorHom_mul, ← ColorHom.comp_assoc, h₂,
    ColorHom.comp_assoc, h₁, ← ColorHom.comp_assoc]

theorem projectsTo.inv {ξ : X.D → G} {hξ : X.toDartGraph.IsDartVoltage ξ}
    {φ : ColorAut (X.derivedEdgeColored ξ hξ)} {τ : ColorAut X} (h : φ.projectsTo hξ τ) :
    φ⁻¹.projectsTo hξ τ⁻¹ := by
  rw [projectsTo_iff] at h ⊢; intro v g; let x : (X.derivedEdgeColored ξ hξ).V := (v, g)
  have hv := h (φ⁻¹.actV x).1 (φ⁻¹.actV x).2
  change (φ.actV (φ⁻¹.actV x)).1 = τ.actV (φ⁻¹.actV x).1 at hv
  rw [actV_inv_cancel] at hv; exact (actV_cancel_inv τ _).symm.trans (congrArg τ⁻¹.actV hv.symm)

theorem projectsTo_unique_proj {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    {φ : ColorAut (X.derivedEdgeColored ξ hξ)} {τ₁ τ₂ : ColorAut X}
    (h₁ : φ.projectsTo hξ τ₁) (h₂ : φ.projectsTo hξ τ₂) : τ₁ = τ₂ :=
  (isCovering_derivedColorProj X hξ).projectsTo_unique φ h₁ h₂

theorem eq_deckColorHom_of_projectsTo_one {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (hconn : (X.derivedEdgeColored ξ hξ).toDartGraph.Connected)
    {φ : ColorAut (X.derivedEdgeColored ξ hξ)} (h : φ.projectsTo hξ 1) :
    ∃ α : G, φ = X.deckColorHom hξ α := by
  obtain ⟨α, hα⟩ := X.toDartGraph.eq_deckHom_of_projectsTo_one hξ hconn
    ((projectsTo_iff_dart hξ φ 1).mp h)
  exact ⟨α, toDartAutHom_injective (X := X.derivedEdgeColored ξ hξ) hα⟩
end ColorAut

/-- Subgroup of `ColorAut (X.derivedEdgeColored ξ hξ)` consisting of all color automorphisms
projecting into `A ≤ ColorAut X`. -/
@[expose] def liftedColorAutSubgroup (X : EdgeColoredGraph.{u, v} n) {G : Type w} [Group G]
    {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ) (A : Subgroup (ColorAut X)) :
    Subgroup (ColorAut (X.derivedEdgeColored ξ hξ)) where
  carrier := {φ | ∃ τ ∈ A, φ.projectsTo hξ τ}
  one_mem' := ⟨1, A.one_mem, ColorAut.projectsTo_one hξ⟩
  mul_mem' := by rintro _ _ ⟨_, h₁, p₁⟩ ⟨_, h₂, p₂⟩; exact ⟨_, A.mul_mem h₁ h₂, p₁.mul p₂⟩
  inv_mem' := by rintro _ ⟨_, h, p⟩; exact ⟨_, A.inv_mem h, p.inv⟩

@[grind =] theorem mem_liftedColorAutSubgroup (X : EdgeColoredGraph.{u, v} n)
    {G : Type w} [Group G] {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (A : Subgroup (ColorAut X)) (φ : ColorAut (X.derivedEdgeColored ξ hξ)) :
    φ ∈ liftedColorAutSubgroup X hξ A ↔ ∃ τ ∈ A, φ.projectsTo hξ τ := Iff.rfl

private noncomputable def dartSubgroupEquiv {X : EdgeColoredGraph.{u, v} n}
    (A : Subgroup (ColorAut X)) : A ≃* A.map (ColorAut.toDartAutHom X) where
  toFun τ := ⟨ColorAut.toDartAutHom X τ.1, τ.1, τ.2, rfl⟩
  invFun σ := ⟨Exists.choose σ.2, (Exists.choose_spec σ.2).1⟩
  left_inv τ := Subtype.ext (ColorAut.toDartAutHom_injective
    (Exists.choose_spec (⟨τ.1, τ.2, rfl⟩ : ColorAut.toDartAutHom X τ.1 ∈
      A.map (ColorAut.toDartAutHom X))).2)
  right_inv σ := Subtype.ext (Exists.choose_spec σ.2).2
  map_mul' τ₁ τ₂ := Subtype.ext (map_mul (ColorAut.toDartAutHom X) τ₁.1 τ₂.1)

private lemma liftedSubgroup_hΩ_inv {X : EdgeColoredGraph.{u, v} n} {Ω : Set X.V}
    {A : Subgroup (ColorAut X)} (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω) :
    ∀ v ∈ Ω, ∀ τ ∈ A.map (ColorAut.toDartAutHom X), τ.actV v ∈ Ω := by
  rintro v hv _ ⟨τ, hτ, rfl⟩; exact hΩ_inv v hv τ hτ

private lemma liftedSubgroup_htriv {X : EdgeColoredGraph.{u, v} n} {G : Type w} [Group G]
    {ξ : X.D → G} {Ω : Set X.V} {A : Subgroup (ColorAut X)}
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.toDartGraph.Path u v,
      X.toDartGraph.pathVoltage ξ W = 1 → ∀ τ ∈ A,
      X.toDartGraph.pathVoltage ξ (W.map τ.toIso.toHom) = 1) :
    ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.toDartGraph.Path u v,
      X.toDartGraph.pathVoltage ξ W = 1 → ∀ τ ∈ A.map (ColorAut.toDartAutHom X),
      X.toDartGraph.pathVoltage ξ (W.actAut τ) = 1 := by
  rintro u hu v hv W hW _ ⟨τ, hτ, rfl⟩; exact h_triv u hu v hv W hW τ hτ

private noncomputable def liftedColorAutEquivDart (X : EdgeColoredGraph.{u, v} n)
    {G : Type w} [Group G] {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (A : Subgroup (ColorAut X)) :
    liftedColorAutSubgroup X hξ A ≃*
      X.toDartGraph.liftedAutSubgroup hξ (A.map (ColorAut.toDartAutHom X)) := by
  refine MulEquiv.ofBijective
    ({ toFun := fun φ ↦ ⟨ColorAut.toDartAutHom _ φ.1, by
         obtain ⟨τ, hτ, hp⟩ := φ.2
         exact ⟨ColorAut.toDartAutHom X τ, ⟨τ, hτ, rfl⟩,
           (ColorAut.projectsTo_iff_dart hξ φ.1 τ).mp hp⟩⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) } :
      liftedColorAutSubgroup X hξ A →*
        X.toDartGraph.liftedAutSubgroup hξ (A.map (ColorAut.toDartAutHom X)))
    ⟨fun φ₁ φ₂ h ↦ Subtype.ext (ColorAut.toDartAutHom_injective (congrArg Subtype.val h)),
     fun σ ↦ ?_⟩
  have hσ := σ.2; have hσ' := Exists.choose_spec hσ
  let τ := Exists.choose hσ'.1; have hτ := Exists.choose_spec hσ'.1
  have hp : X.toDartGraph.projectsTo hξ σ.1 (ColorAut.toDartAutHom X τ) := hτ.2 ▸ hσ'.2
  refine ⟨⟨{ toIso := σ.1, map_color := fun dg ↦ ?_ }, τ, hτ.1,
      (ColorAut.projectsTo_iff_dart hξ _ τ).mpr hp⟩, Subtype.ext rfl⟩
  change X.color (σ.1.actD (dg.1, dg.2)).1 = X.color dg.1
  rw [(X.toDartGraph.projectsTo_iff hξ σ.1 (ColorAut.toDartAutHom X τ)).mp hp |>.2 dg.1 dg.2]
  exact τ.map_color dg.1

/-- Canonical splitting homomorphism `A →* ColorAut (X.derivedEdgeColored ξ hξ)` lifted via
`DartGraph.malnicLiftSection`. -/
@[expose] noncomputable def malnicLiftSectionColor (X : EdgeColoredGraph.{u, v} n) {G : Type w}
    [Group G] {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (hconn : (X.derivedEdgeColored ξ hξ).toDartGraph.Connected) {Ω : Set X.V}
    (hΩ_ne : Ω.Nonempty) (A : Subgroup (ColorAut X))
    (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.toDartGraph.Path u v,
      X.toDartGraph.pathVoltage ξ W = 1 → ∀ τ ∈ A,
      X.toDartGraph.pathVoltage ξ (W.map τ.toIso.toHom) = 1) :
    A →* ColorAut (X.derivedEdgeColored ξ hξ) where
  toFun τ :=
    { toIso := X.toDartGraph.malnicLiftSection hξ hconn hΩ_ne (A.map (ColorAut.toDartAutHom X))
        (by rintro v hv _ ⟨σ, hσ, rfl⟩; exact hΩ_inv v hv σ hσ)
        (by rintro u hu v hv W hW _ ⟨σ, hσ, rfl⟩; exact h_triv u hu v hv W hW σ hσ)
        ⟨ColorAut.toDartAutHom X τ.1, τ.1, τ.2, rfl⟩
      map_color dg := by
        have hp := X.toDartGraph.malnicLiftSection_projectsTo hξ hconn hΩ_ne
          (A.map (ColorAut.toDartAutHom X))
          (by rintro v hv _ ⟨σ, hσ, rfl⟩; exact hΩ_inv v hv σ hσ)
          (by rintro u hu v hv W hW _ ⟨σ, hσ, rfl⟩; exact h_triv u hu v hv W hW σ hσ)
          ⟨ColorAut.toDartAutHom X τ.1, τ.1, τ.2, rfl⟩
        rw [DartGraph.projectsTo_iff] at hp; rcases dg with ⟨d, g⟩
        change X.color ((X.toDartGraph.malnicLiftSection hξ hconn hΩ_ne
          (A.map (ColorAut.toDartAutHom X)) _ _
          ⟨ColorAut.toDartAutHom X τ.1, τ.1, τ.2, rfl⟩).actD (d, g)).1 = X.color d
        rw [hp.2 d g]; exact τ.1.map_color d }
  map_one' := ColorAut.toDartAutHom_injective (by
    have h1 : (⟨ColorAut.toDartAutHom X (1 : A).1, (1 : A).1, (1 : A).2, rfl⟩ :
        A.map (ColorAut.toDartAutHom X)) = 1 := Subtype.ext (map_one _)
    change X.toDartGraph.malnicLiftSection hξ hconn hΩ_ne (A.map (ColorAut.toDartAutHom X)) _ _
      ⟨ColorAut.toDartAutHom X (1 : A).1, (1 : A).1, (1 : A).2, rfl⟩ = 1
    rw [h1, map_one])
  map_mul' τ₁ τ₂ := ColorAut.toDartAutHom_injective (by
    have hmul : (⟨ColorAut.toDartAutHom X (τ₁ * τ₂).1, (τ₁ * τ₂).1, (τ₁ * τ₂).2, rfl⟩ :
        A.map (ColorAut.toDartAutHom X)) =
        ⟨ColorAut.toDartAutHom X τ₁.1, τ₁.1, τ₁.2, rfl⟩ *
          ⟨ColorAut.toDartAutHom X τ₂.1, τ₂.1, τ₂.2, rfl⟩ :=
      Subtype.ext (map_mul (ColorAut.toDartAutHom X) τ₁.1 τ₂.1)
    change X.toDartGraph.malnicLiftSection hξ hconn hΩ_ne (A.map (ColorAut.toDartAutHom X)) _ _
      ⟨ColorAut.toDartAutHom X (τ₁ * τ₂).1, (τ₁ * τ₂).1, (τ₁ * τ₂).2, rfl⟩ = _ * _
    rw [hmul, map_mul])

theorem malnicLiftSectionColor_projectsTo (X : EdgeColoredGraph.{u, v} n) {G : Type w} [Group G]
    {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (hconn : (X.derivedEdgeColored ξ hξ).toDartGraph.Connected) {Ω : Set X.V}
    (hΩ_ne : Ω.Nonempty) (A : Subgroup (ColorAut X))
    (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.toDartGraph.Path u v,
      X.toDartGraph.pathVoltage ξ W = 1 → ∀ τ ∈ A,
      X.toDartGraph.pathVoltage ξ (W.map τ.toIso.toHom) = 1) (τ : A) :
    (malnicLiftSectionColor X hξ hconn hΩ_ne A hΩ_inv h_triv τ).projectsTo hξ τ.1 := by
  rw [ColorAut.projectsTo_iff_dart]
  exact X.toDartGraph.malnicLiftSection_projectsTo hξ hconn hΩ_ne
    (A.map (ColorAut.toDartAutHom X)) (liftedSubgroup_hΩ_inv hΩ_inv)
    (liftedSubgroup_htriv h_triv) (dartSubgroupEquiv A τ)

theorem malnicLiftSectionColor_actV_one (X : EdgeColoredGraph.{u, v} n) {G : Type w} [Group G]
    {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (hconn : (X.derivedEdgeColored ξ hξ).toDartGraph.Connected) {Ω : Set X.V}
    (hΩ_ne : Ω.Nonempty) (A : Subgroup (ColorAut X))
    (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.toDartGraph.Path u v,
      X.toDartGraph.pathVoltage ξ W = 1 → ∀ τ ∈ A,
      X.toDartGraph.pathVoltage ξ (W.map τ.toIso.toHom) = 1) (τ : A) {u : X.V}
    (hu : u ∈ Ω) :
    (malnicLiftSectionColor X hξ hconn hΩ_ne A hΩ_inv h_triv τ).actV
      ((u, 1) : (X.derivedEdgeColored ξ hξ).V) = ((τ.1.actV u, 1) : X.V × G) :=
  X.toDartGraph.malnicLiftSection_actV_one hξ hconn hΩ_ne
    (A.map (ColorAut.toDartAutHom X)) (liftedSubgroup_hΩ_inv hΩ_inv)
    (liftedSubgroup_htriv h_triv) (dartSubgroupEquiv A τ) hu

/-- **Malnič split-extension lifting theorem for edge-colored graphs**: when
`X.derivedEdgeColored ξ hξ` is connected, if `A ≤ ColorAut X` leaves `Ω ⊆ X.V` (`Ω.Nonempty`)
invariant and preserves triviality of voltages on paths with both endpoints in `Ω`, then every
`τ ∈ A` lifts to `ColorAut (X.derivedEdgeColored ξ hξ)` and `liftedColorAutSubgroup X hξ A` is
isomorphic to a semidirect product `G ⋊[φ] A`. -/
theorem malnic_split_lifting_color (X : EdgeColoredGraph.{u, v} n) {G : Type w} [Group G]
    {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (hconn : (X.derivedEdgeColored ξ hξ).toDartGraph.Connected) {Ω : Set X.V}
    (hΩ_ne : Ω.Nonempty) (A : Subgroup (ColorAut X))
    (hΩ_inv : ∀ v ∈ Ω, ∀ τ ∈ A, τ.actV v ∈ Ω)
    (h_triv : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ W : X.toDartGraph.Path u v,
      X.toDartGraph.pathVoltage ξ W = 1 → ∀ τ ∈ A,
      X.toDartGraph.pathVoltage ξ (W.map τ.toIso.toHom) = 1) :
    (∀ τ ∈ A, ∃ φ : ColorAut (X.derivedEdgeColored ξ hξ), φ.projectsTo hξ τ) ∧
      ∃ φ : A →* MulAut G, Nonempty (G ⋊[φ] A ≃* liftedColorAutSubgroup X hξ A) := by
  refine ⟨fun τ hτ ↦ ⟨malnicLiftSectionColor X hξ hconn hΩ_ne A hΩ_inv h_triv ⟨τ, hτ⟩,
    malnicLiftSectionColor_projectsTo X hξ hconn hΩ_ne A hΩ_inv h_triv ⟨τ, hτ⟩⟩, ?_⟩
  let A' := A.map (ColorAut.toDartAutHom X)
  let φ' := X.toDartGraph.malnicActionHom hξ hconn hΩ_ne A'
    (liftedSubgroup_hΩ_inv hΩ_inv) (liftedSubgroup_htriv h_triv)
  let eSemi := X.toDartGraph.malnicLiftedAutEquiv hξ hconn hΩ_ne A'
    (liftedSubgroup_hΩ_inv hΩ_inv) (liftedSubgroup_htriv h_triv)
  let eA := dartSubgroupEquiv A; let φ : A →* MulAut G := φ'.comp eA.toMonoidHom
  let eDom : G ⋊[φ] A ≃* G ⋊[φ'] A' :=
    { toFun := fun x ↦ ⟨x.left, eA x.right⟩, invFun := fun y ↦ ⟨y.left, eA.symm y.right⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨φ, ⟨(eDom.trans eSemi).trans (liftedColorAutEquivDart X hξ A).symm⟩⟩
end

/-! ### 3. Concrete benchmark witnesses -/

section

/-- `ℤ/2ℤ` dart voltage on `polygonManiplex 2` assigning `1` (multiplicatively) to the
`0`-edge over vertex first coordinate `0` and `0` (`1` multiplicatively) elsewhere. -/
@[expose] noncomputable def polygonDoubleVoltage :
    (polygonManiplex 2).D → Multiplicative (ZMod 2) :=
  fun d ↦ let c : Fin 2 := (polygonManiplex 2).color d
    let v : ZMod 2 × Bool := (polygonManiplex 2).src d
    if c = 0 ∧ v.1 = 0 then Multiplicative.ofAdd 1 else 1

theorem isDartVoltage_polygonDoubleVoltage :
    (polygonManiplex 2).toDartGraph.IsDartVoltage polygonDoubleVoltage := by
  intro d; change polygonDoubleVoltage ((polygonManiplex 2).inv d) = (polygonDoubleVoltage d)⁻¹
  have hcol : (polygonManiplex 2).color ((polygonManiplex 2).inv d) = (polygonManiplex 2).color d :=
    (polygonManiplex 2).color_inv_apply d
  by_cases hc : (polygonManiplex 2).color d = 0
  · have hsrc : ((polygonManiplex 2).src ((polygonManiplex 2).inv d) : ZMod 2 × Bool).1 =
        ((polygonManiplex 2).src d : ZMod 2 × Bool).1 := by
      have hi : ((polygonManiplex 2).src ((polygonManiplex 2).inv d) : ZMod 2 × Bool) =
          ((polygonManiplex 2).adj ((polygonManiplex 2).src d) 0 : ZMod 2 × Bool) := by
        rw [DartGraph.src_inv, ← (polygonManiplex 2).adj_src_color d, hc]
      rw [hi, polygonManiplex_adj_zero]
    simp only [polygonDoubleVoltage, hcol, hc, hsrc, true_and]; split_ifs
    · change Multiplicative.ofAdd (1 : ZMod 2) = (Multiplicative.ofAdd (1 : ZMod 2))⁻¹; decide
    · simp
  · have hc' : (polygonManiplex 2).color ((polygonManiplex 2).inv d) ≠ 0 := by rw [hcol]; exact hc
    simp only [polygonDoubleVoltage, hc, hc', false_and, ↓reduceIte, inv_one]

theorem isPremaniplexVoltage_polygonDoubleVoltage :
    @IsPremaniplexVoltage 2 (polygonManiplex 2) (isPremaniplex_polygonManiplex 2)
      (Multiplicative (ZMod 2)) _ polygonDoubleVoltage := by
  refine ⟨isDartVoltage_polygonDoubleVoltage, fun i j hij _ ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> exact absurd hij (by decide)

/-- Nontrivial `ℤ/2ℤ` double cover of `polygonManiplex 2` (a `2`-maniplex on `8` flags). -/
@[expose] noncomputable def polygonDoubleCover : EdgeColoredGraph.{0, 0} 2 :=
  (polygonManiplex 2).derivedEdgeColored polygonDoubleVoltage isDartVoltage_polygonDoubleVoltage

/-- Canonical covering projection `polygonDoubleCover → polygonManiplex 2`. -/
@[expose] noncomputable def polygonDoubleCoverProj :
    ColorHom polygonDoubleCover (polygonManiplex 2) :=
  (polygonManiplex 2).derivedColorProj polygonDoubleVoltage isDartVoltage_polygonDoubleVoltage

theorem isCovering_polygonDoubleCoverProj : polygonDoubleCoverProj.IsCovering :=
  isCovering_derivedColorProj (polygonManiplex 2) isDartVoltage_polygonDoubleVoltage

theorem isManiplex_polygonDoubleCover : IsManiplex polygonDoubleCover := by
  have : IsPremaniplex (polygonManiplex 2) := isPremaniplex_polygonManiplex 2
  have hm2 : IsManiplex (polygonManiplex 2) := isManiplex_polygonManiplex (Or.inr le_rfl)
  change IsManiplex ((polygonManiplex 2).derivedEdgeColored
    polygonDoubleVoltage isDartVoltage_polygonDoubleVoltage)
  rw [isManiplex_derivedEdgeColored_iff isPremaniplexVoltage_polygonDoubleVoltage]
  refine ⟨⟨hm2.connected.1, fun u v g ↦ ?_⟩,
    fun i v hvi ↦ False.elim (hm2.adj_ne_self i v hvi),
    fun hij v hvv ↦ False.elim (hm2.adj_ne_adj hij v hvv)⟩
  let u₀ : (polygonManiplex 2).V := ((0 : ZMod 2), false)
  let u₁ : (polygonManiplex 2).V := ((0 : ZMod 2), true)
  let u₂ : (polygonManiplex 2).V := ((1 : ZMod 2), false)
  let u₃ : (polygonManiplex 2).V := ((1 : ZMod 2), true)
  let d1 := (polygonManiplex 2).dartAt u₀ 0; let d2 := (polygonManiplex 2).dartAt u₁ 1
  let d3 := (polygonManiplex 2).dartAt u₂ 0; let d4 := (polygonManiplex 2).dartAt u₃ 1
  let L : (polygonManiplex 2).toDartGraph.Path u₀ u₀ :=
    (((DartGraph.Path.cons .nil d1 (EdgeColoredGraph.src_dartAt _ _ _)
        ((EdgeColoredGraph.tgt_dartAt _ _ _).trans (polygonManiplex_adj_zero 2 u₀))).cons
      d2 (EdgeColoredGraph.src_dartAt _ _ _) ((EdgeColoredGraph.tgt_dartAt _ _ _).trans
        ((polygonManiplex_adj_one 2 u₁).trans (Prod.ext (by decide) rfl)))).cons
      d3 (EdgeColoredGraph.src_dartAt _ _ _)
        ((EdgeColoredGraph.tgt_dartAt _ _ _).trans (polygonManiplex_adj_zero 2 u₂))).cons
      d4 (EdgeColoredGraph.src_dartAt _ _ _) ((EdgeColoredGraph.tgt_dartAt _ _ _).trans
        ((polygonManiplex_adj_one 2 u₃).trans (Prod.ext (by decide) rfl)))
  have hL : (polygonManiplex 2).toDartGraph.pathVoltage polygonDoubleVoltage L =
      Multiplicative.ofAdd 1 := by
    have h1 : polygonDoubleVoltage d1 = Multiplicative.ofAdd 1 := by
      change (if _ then _ else _) = _; split_ifs with h <;> [rfl;
        exact False.elim (h ⟨EdgeColoredGraph.color_dartAt _ _ _,
          congrArg Prod.fst (EdgeColoredGraph.src_dartAt (polygonManiplex 2) u₀ 0)⟩)]
    have h2 : polygonDoubleVoltage d2 = 1 := by
      change (if _ then _ else _) = _; split_ifs with h <;> [
        (have h0 := h.1; rw [EdgeColoredGraph.color_dartAt] at h0; cases h0); rfl]
    have h3 : polygonDoubleVoltage d3 = 1 := by
      change (if _ then _ else _) = _; split_ifs with h <;> [
        exact absurd ((congrArg Prod.fst (EdgeColoredGraph.src_dartAt
          (polygonManiplex 2) u₂ 0)).symm.trans h.2) (by decide); rfl]
    have h4 : polygonDoubleVoltage d4 = 1 := by
      change (if _ then _ else _) = _; split_ifs with h <;> [
        (have h0 := h.1; rw [EdgeColoredGraph.color_dartAt] at h0; cases h0); rfl]
    have hp : (polygonManiplex 2).toDartGraph.pathVoltage polygonDoubleVoltage L =
        polygonDoubleVoltage d4 * (polygonDoubleVoltage d3 *
          (polygonDoubleVoltage d2 * (polygonDoubleVoltage d1 * 1))) := rfl
    rw [hp, h1, h2, h3, h4, mul_one, one_mul, one_mul, one_mul]
  obtain ⟨p₀⟩ := hm2.connected.2 u₀ u; obtain ⟨p₁⟩ := hm2.connected.2 u v
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd
      (g * ((polygonManiplex 2).toDartGraph.pathVoltage polygonDoubleVoltage p₁)⁻¹)) with h0 | h1
  · exact ⟨p₁, (eq_of_mul_inv_eq_one (Equiv.injective Multiplicative.toAdd h0)).symm⟩
  · refine ⟨((p₀.reverse.append L).append p₀).append p₁, ?_⟩
    have h1' : g * ((polygonManiplex 2).toDartGraph.pathVoltage polygonDoubleVoltage p₁)⁻¹ =
        Multiplicative.ofAdd 1 := h1
    simp only [DartGraph.pathVoltage_append,
      DartGraph.pathVoltage_reverse _ isDartVoltage_polygonDoubleVoltage, hL]
    rw [mul_left_comm _ (Multiplicative.ofAdd 1), mul_inv_cancel, mul_one,
      ← h1', mul_comm _ (g * _), inv_mul_cancel_right]

theorem polygonDoubleCover_deck_nontrivial :
    (polygonManiplex 2).deckColorHom isDartVoltage_polygonDoubleVoltage
      (Multiplicative.ofAdd 1) ≠ 1 := by
  intro h
  have hv := congrArg (fun φ : ColorAut ((polygonManiplex 2).derivedEdgeColored
      polygonDoubleVoltage isDartVoltage_polygonDoubleVoltage) ↦
    (φ.actV ((((0 : ZMod 2), false), 1) : ((polygonManiplex 2).derivedEdgeColored
      polygonDoubleVoltage isDartVoltage_polygonDoubleVoltage).V)).2) h
  change Multiplicative.ofAdd (1 : ZMod 2) = 1 at hv; exact absurd hv (by decide)

theorem subsingleton_symmetryTypeGraph_polygonManiplex_four :
    Subsingleton (symmetryTypeGraph (polygonManiplex 4)).V :=
  (isRegular_polygonManiplex 4).subsingleton_symmetryTypeGraph

theorem unique_symmetryTypeGraph_polygonManiplex_four :
    Nonempty (Unique (symmetryTypeGraph (polygonManiplex 4)).V) :=
  (isRegular_polygonManiplex 4).unique_symmetryTypeGraph

theorem not_isManiplex_symmetryTypeGraph_polygonManiplex_four :
    ¬ IsManiplex (symmetryTypeGraph (polygonManiplex 4)) := by
  intro h; have hsub := subsingleton_symmetryTypeGraph_polygonManiplex_four
  let v₀ : (symmetryTypeGraph (polygonManiplex 4)).V := ⟦((0 : ZMod 4), false)⟧
  exact h.adj_ne_self 0 v₀ (Subsingleton.elim _ _)
end
end PaperLib.Maniplex
