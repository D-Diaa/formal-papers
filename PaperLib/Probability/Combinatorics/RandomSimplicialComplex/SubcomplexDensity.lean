module

public import PaperLib.Probability.Combinatorics.RandomSimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

/-!
# Simplicial Embeddings, Subcomplex Densities, and Balanced Complexes

This module develops simplicial embeddings on active vertices and the Babson–Hoffman–Kahle /
Costa–Farber–Kappeler subcomplex density invariants `μ_d(S)` and `μ̃_d(S)` for finite simplicial
precomplexes:

1. **Simplicial embeddings (`EmbedsVia`, `EmbedsInto`, `embeddedComplex`)**: injective maps on
   active vertices `{v : α // ({v} : Finset α) ∈ S} ↪ β` carrying faces of `S` into `Y` (requiring
   no `[DecidableEq]` binder), reflexivity, transitivity, contravariance in `S ≤ S'`, covariance in
   `Y ≤ Y'`, invariance under face-preserving vertex equivalences, face-count preservation of
   `embeddedComplex S φ`, and measurability of `{Y | EmbedsInto S Y}` on finite vertex types.
2. **Density invariants (`densityRatio`, `minSubcomplexDensity`, `IsBalancedComplex`)**:
   rational vertex-to-`d`-face ratio `densityRatio d S = f_0(S) / f_d(S)` and exact minimum
   subcomplex density `minSubcomplexDensity d S = min_{S' ≤ S, 0 < f_d(S')} densityRatio d S'`,
   pure-subcomplex attainment (`exists_le_densityRatio_eq_minSubcomplexDensity`,
   `minSubcomplexDensity_eq_min_isPure`), antitonicity in `S ≤ T`, strict positivity, and
   single-simplex / single-triangle balanced benchmarks.

## Main declarations

- `PaperLib.AbstractSimplicialComplex.LinialMeshulam.EmbedsVia`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.EmbedsInto`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.embedsInto_iff`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.embedsInto_refl`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.EmbedsInto.trans`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.EmbedsInto.of_le_left`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.EmbedsInto.of_le_right`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.embedsInto_congr`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.embeddedComplex`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.faceCount_embeddedComplex`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.measurableSet_embedsInto`: simplicial
  embeddings on active vertices.
- `PaperLib.AbstractSimplicialComplex.LinialMeshulam.densityRatio`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.minSubcomplexDensity`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.minSubcomplexDensity_le_densityRatio`,
`PaperLib.AbstractSimplicialComplex.LinialMeshulam.exists_le_densityRatio_eq_minSubcomplexDensity`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.minSubcomplexDensity_eq_min_isPure`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.minSubcomplexDensity_anti`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.minSubcomplexDensity_pos`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.IsBalancedComplex`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.isBalancedComplex_iff`: density invariants and
  balanced complexes.
- `PaperLib.AbstractSimplicialComplex.LinialMeshulam.densityRatio_simplex_top`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.minSubcomplexDensity_simplex_top`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.isBalancedComplex_simplex_top`,
  `PaperLib.AbstractSimplicialComplex.LinialMeshulam.minSubcomplexDensity_triangle`: single-simplex
  and triangle benchmarks.

## References

* N. Linial and R. Meshulam, *Homological connectivity of random 2-complexes*, Combinatorica
  26 (2006), 475–487.
* E. Babson, C. Hoffman, and M. Kahle, *The fundamental group of random 2-complexes*,
  J. Amer. Math. Soc. 24 (2011), 1–28.
* A. Costa and M. Farber, *Large random simplicial complexes, I*,
  J. Topol. Anal. 8 (2016), 399–429.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped PaperLib.AbstractSimplicialComplex.LinialMeshulam Finset

namespace PaperLib.AbstractSimplicialComplex.LinialMeshulam

/-! ### 1. Simplicial embeddings on active vertices -/

section SimplicialEmbeddings

variable {α β γ : Type*}

/-- `EmbedsVia S φ Y` holds when the vertex injection `φ : {v : α // ({v} : Finset α) ∈ S} ↪ β`
carries every face of `S` (pulled back to active vertices) to a face of `Y`. -/
def EmbedsVia (S : PreAbstractSimplicialComplex α)
    (φ : {v : α // ({v} : Finset α) ∈ S} ↪ β) (Y : PreAbstractSimplicialComplex β) : Prop :=
  ∀ σ : Finset {v : α // ({v} : Finset α) ∈ S},
    σ.map (Function.Embedding.subtype _) ∈ S → σ.map φ ∈ Y

/-- Definitional unfolding of `EmbedsVia`. -/
theorem embedsVia_def (S : PreAbstractSimplicialComplex α)
    (φ : {v : α // ({v} : Finset α) ∈ S} ↪ β) (Y : PreAbstractSimplicialComplex β) :
    EmbedsVia S φ Y =
      (∀ σ : Finset {v : α // ({v} : Finset α) ∈ S},
        σ.map (Function.Embedding.subtype _) ∈ S → σ.map φ ∈ Y) := by rfl

@[grind =]
theorem embedsVia_iff {S : PreAbstractSimplicialComplex α}
    {φ : {v : α // ({v} : Finset α) ∈ S} ↪ β} {Y : PreAbstractSimplicialComplex β} :
    EmbedsVia S φ Y ↔
      ∀ σ : Finset {v : α // ({v} : Finset α) ∈ S},
        σ.map (Function.Embedding.subtype _) ∈ S → σ.map φ ∈ Y := by exact Iff.rfl

/-- `EmbedsInto S Y` holds if there is a vertex embedding `φ : {v : α // ({v} : Finset α) ∈ S} ↪ β`
sending every face of `S` to a face of `Y`. -/
def EmbedsInto (S : PreAbstractSimplicialComplex α) (Y : PreAbstractSimplicialComplex β) : Prop :=
  ∃ φ : {v : α // ({v} : Finset α) ∈ S} ↪ β,
    ∀ σ : Finset {v : α // ({v} : Finset α) ∈ S},
      σ.map (Function.Embedding.subtype _) ∈ S → σ.map φ ∈ Y

/-- Definitional unfolding of `EmbedsInto`. -/
theorem embedsInto_def (S : PreAbstractSimplicialComplex α)
    (Y : PreAbstractSimplicialComplex β) :
    EmbedsInto S Y =
      (∃ φ : {v : α // ({v} : Finset α) ∈ S} ↪ β,
        ∀ σ : Finset {v : α // ({v} : Finset α) ∈ S},
          σ.map (Function.Embedding.subtype _) ∈ S → σ.map φ ∈ Y) := by rfl

/-- Characterization of `EmbedsInto S Y` via active-vertex embeddings
(`{v : α // ({v} : Finset α) ∈ S} ↪ β`). -/
@[grind =]
theorem embedsInto_iff {S : PreAbstractSimplicialComplex α}
    {Y : PreAbstractSimplicialComplex β} :
    EmbedsInto S Y ↔
      ∃ φ : {v : α // ({v} : Finset α) ∈ S} ↪ β,
        ∀ σ : Finset {v : α // ({v} : Finset α) ∈ S},
          σ.map (Function.Embedding.subtype _) ∈ S → σ.map φ ∈ Y := by exact Iff.rfl

/-- `EmbedsInto S Y` holds iff `∃ φ, EmbedsVia S φ Y`. -/
theorem embedsInto_iff_exists_embedsVia {S : PreAbstractSimplicialComplex α}
    {Y : PreAbstractSimplicialComplex β} :
    EmbedsInto S Y ↔ ∃ φ : {v : α // ({v} : Finset α) ∈ S} ↪ β, EmbedsVia S φ Y := by
  exact Iff.rfl

/-- Every simplicial precomplex embeds into itself via subtype inclusion. -/
@[refl]
theorem embedsInto_refl (S : PreAbstractSimplicialComplex α) : EmbedsInto S S :=
  ⟨Function.Embedding.subtype _, fun _ hσ ↦ hσ⟩

private lemma lift_face_to_vertices {S : PreAbstractSimplicialComplex α} {τ : Finset α}
    (hτ : τ ∈ S) :
    ∃ σ : Finset {v : α // ({v} : Finset α) ∈ S},
      σ.map (Function.Embedding.subtype _) = τ := by
  classical
  let f : {x : α // x ∈ τ} ↪ {v : α // ({v} : Finset α) ∈ S} :=
    ⟨fun x ↦ ⟨x.1, PreAbstractSimplicialComplex.singleton_mem_of_mem hτ x.2⟩,
      fun a b h ↦ Subtype.ext (congrArg (fun z : {v : α // ({v} : Finset α) ∈ S} ↦ z.1) h)⟩
  have hcomp : f.trans (Function.Embedding.subtype _) = Function.Embedding.subtype _ := by
    ext x; rfl
  refine ⟨τ.attach.map f, ?_⟩
  rw [Finset.map_map, hcomp, Finset.attach_map_val]

/-- Transitivity of simplicial embeddings. -/
theorem EmbedsInto.trans {S : PreAbstractSimplicialComplex α}
    {Y : PreAbstractSimplicialComplex β} {Z : PreAbstractSimplicialComplex γ}
    (hSY : EmbedsInto S Y) (hYZ : EmbedsInto Y Z) :
    EmbedsInto S Z := by
  obtain ⟨φ, hφ⟩ := hSY
  obtain ⟨ψ, hψ⟩ := hYZ
  have hmemY : ∀ u : {v : α // ({v} : Finset α) ∈ S}, ({φ u} : Finset β) ∈ Y := fun u ↦ by
    simpa using hφ {u} (by simpa using u.2)
  let φ' : {v : α // ({v} : Finset α) ∈ S} ↪ {w : β // ({w} : Finset β) ∈ Y} :=
    ⟨fun u ↦ ⟨φ u, hmemY u⟩,
      fun a b h ↦ φ.injective (congrArg (fun z : {w : β // ({w} : Finset β) ∈ Y} ↦ z.1) h)⟩
  refine ⟨φ'.trans ψ, fun σ hσ ↦ ?_⟩
  have hcomp : φ'.trans (Function.Embedding.subtype _) = φ := by
    ext u; rfl
  have hmap1 : (σ.map φ').map (Function.Embedding.subtype _) = σ.map φ := by
    rw [Finset.map_map, hcomp]
  have hmap2 : (σ.map φ').map ψ = σ.map (φ'.trans ψ) := by
    rw [Finset.map_map]
  rw [← hmap2]
  exact hψ (σ.map φ') (hmap1 ▸ hφ σ hσ)

/-- Contravariance of `EmbedsInto` in the source complex: if `S ≤ S'` and `EmbedsInto S' Y`, then
`EmbedsInto S Y`. -/
theorem EmbedsInto.of_le_left {S S' : PreAbstractSimplicialComplex α}
    {Y : PreAbstractSimplicialComplex β} (hle : S ≤ S') (h : EmbedsInto S' Y) :
    EmbedsInto S Y := by
  obtain ⟨φ, hφ⟩ := h
  let incl : {v : α // ({v} : Finset α) ∈ S} ↪ {v : α // ({v} : Finset α) ∈ S'} :=
    ⟨fun u ↦ ⟨u.1, hle u.2⟩,
      fun a b h ↦ Subtype.ext (congrArg (fun z : {v : α // ({v} : Finset α) ∈ S'} ↦ z.1) h)⟩
  refine ⟨incl.trans φ, fun σ hσ ↦ ?_⟩
  have hcomp : incl.trans (Function.Embedding.subtype _) = Function.Embedding.subtype _ := by
    ext u; rfl
  have hmap : (σ.map incl).map (Function.Embedding.subtype _) =
      σ.map (Function.Embedding.subtype _) := by
    rw [Finset.map_map, hcomp]
  rw [← Finset.map_map]
  exact hφ (σ.map incl) (hmap ▸ hle hσ)

/-- Covariance of `EmbedsInto` in the target complex: if `Y ≤ Y'` and `EmbedsInto S Y`, then
`EmbedsInto S Y'`. -/
theorem EmbedsInto.of_le_right {S : PreAbstractSimplicialComplex α}
    {Y Y' : PreAbstractSimplicialComplex β} (h : EmbedsInto S Y) (hle : Y ≤ Y') :
    EmbedsInto S Y' := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun σ hσ ↦ hle (hφ σ hσ)⟩

/-- Any ambient vertex equivalence `e : α ≃ β` preserving and reflecting faces induces a
simplicial embedding `EmbedsInto S S'`. -/
theorem embedsInto_of_equiv {S : PreAbstractSimplicialComplex α}
    {S' : PreAbstractSimplicialComplex β} (e : α ≃ β)
    (he : ∀ σ : Finset α, σ.map e.toEmbedding ∈ S' ↔ σ ∈ S) :
    EmbedsInto S S' := by
  refine ⟨(Function.Embedding.subtype _).trans e.toEmbedding, fun σ hσ ↦ ?_⟩
  rw [← Finset.map_map, he]
  exact hσ

/-- Invariance of `EmbedsInto` under face-preserving and face-reflecting vertex equivalences on
both source and target complexes. -/
theorem embedsInto_congr {α' β' : Type*}
    {S : PreAbstractSimplicialComplex α} {S' : PreAbstractSimplicialComplex α'}
    {Y : PreAbstractSimplicialComplex β} {Y' : PreAbstractSimplicialComplex β'}
    (eS : α ≃ α') (heS : ∀ σ : Finset α, σ.map eS.toEmbedding ∈ S' ↔ σ ∈ S)
    (eY : β ≃ β') (heY : ∀ σ : Finset β, σ.map eY.toEmbedding ∈ Y' ↔ σ ∈ Y) :
    EmbedsInto S Y ↔ EmbedsInto S' Y' := by
  have heS_symm : ∀ τ : Finset α', τ.map eS.symm.toEmbedding ∈ S ↔ τ ∈ S' := fun τ ↦ by
    rw [← heS, Finset.map_map]
    have hcomp : eS.symm.toEmbedding.trans eS.toEmbedding = Function.Embedding.refl α' := by
      ext x; simp
    rw [hcomp, Finset.map_refl]
  have heY_symm : ∀ τ : Finset β', τ.map eY.symm.toEmbedding ∈ Y ↔ τ ∈ Y' := fun τ ↦ by
    rw [← heY, Finset.map_map]
    have hcomp : eY.symm.toEmbedding.trans eY.toEmbedding = Function.Embedding.refl β' := by
      ext x; simp
    rw [hcomp, Finset.map_refl]
  exact ⟨fun h ↦ (embedsInto_of_equiv eS.symm heS_symm).trans
      (h.trans (embedsInto_of_equiv eY heY)),
    fun h ↦ (embedsInto_of_equiv eS heS).trans
      (h.trans (embedsInto_of_equiv eY.symm heY_symm))⟩

/-- If `S` has finitely many faces, its set of active vertices `{v : α | ({v} : Finset α) ∈ S}` is
finite. -/
theorem finite_activeVertices_of_finite_faces {S : PreAbstractSimplicialComplex α}
    (hS : S.faces.Finite) : {v : α | ({v} : Finset α) ∈ S}.Finite :=
  hS.preimage (f := fun v : α ↦ ({v} : Finset α)) Finset.singleton_injective.injOn

/-- Image simplicial precomplex of `S` along an active-vertex embedding `φ`, defined without any
`[DecidableEq]` requirement via `Finset.map`. -/
def embeddedComplex (S : PreAbstractSimplicialComplex α)
    (φ : {v : α // ({v} : Finset α) ∈ S} ↪ β) : PreAbstractSimplicialComplex β where
  faces := {τ : Finset β | ∃ σ : Finset {v : α // ({v} : Finset α) ∈ S},
    σ.map (Function.Embedding.subtype _) ∈ S ∧ σ.map φ = τ}
  isRelLowerSet_faces := by
    rintro τ ⟨σ, hσS, rfl⟩
    refine ⟨Finset.map_nonempty.mpr (Finset.map_nonempty.mp (S.isRelLowerSet_faces hσS).1),
      fun ρ hρ hρ_ne ↦ ?_⟩
    classical
    let ρPre : Finset {v : α // ({v} : Finset α) ∈ S} := σ.filter (fun u ↦ φ u ∈ ρ)
    have hρ_eq : ρPre.map φ = ρ := by
      ext b
      simp only [Finset.mem_map, Finset.mem_filter, ρPre]
      refine ⟨fun ⟨_u, ⟨_, hb⟩, hφu⟩ ↦ hφu ▸ hb, fun hb ↦ ?_⟩
      obtain ⟨u, huσ, hφu⟩ := Finset.mem_map.mp (hρ hb)
      exact ⟨u, ⟨huσ, hφu.symm ▸ hb⟩, hφu⟩
    have hsub : ρPre.map (Function.Embedding.subtype _) ⊆
        σ.map (Function.Embedding.subtype _) :=
      Finset.map_subset_map.mpr (Finset.filter_subset _ _)
    have hne : (ρPre.map (Function.Embedding.subtype _)).Nonempty := by
      rw [Finset.map_nonempty]
      rwa [← hρ_eq, Finset.map_nonempty] at hρ_ne
    exact ⟨ρPre, (S.isRelLowerSet_faces hσS).2 hsub hne, hρ_eq⟩

@[simp, grind =]
theorem mem_embeddedComplex {S : PreAbstractSimplicialComplex α}
    {φ : {v : α // ({v} : Finset α) ∈ S} ↪ β} {τ : Finset β} :
    τ ∈ embeddedComplex S φ ↔
      ∃ σ : Finset {v : α // ({v} : Finset α) ∈ S},
        σ.map (Function.Embedding.subtype _) ∈ S ∧ σ.map φ = τ := by exact Iff.rfl

/-- `EmbedsVia S φ Y` holds iff `embeddedComplex S φ ≤ Y`. -/
theorem embedsVia_iff_embeddedComplex_le {S : PreAbstractSimplicialComplex α}
    {φ : {v : α // ({v} : Finset α) ∈ S} ↪ β} {Y : PreAbstractSimplicialComplex β} :
    EmbedsVia S φ Y ↔ embeddedComplex S φ ≤ Y := by
  constructor
  · rintro hφ τ ⟨σ, hσS, rfl⟩
    exact hφ σ hσS
  · intro hle σ hσS
    exact hle ⟨σ, hσS, rfl⟩

/-- If `S` has finitely many faces, then `embeddedComplex S φ` has finitely many faces. -/
theorem finite_faces_embeddedComplex {S : PreAbstractSimplicialComplex α}
    (hS : S.faces.Finite) (φ : {v : α // ({v} : Finset α) ∈ S} ↪ β) :
    (embeddedComplex S φ).faces.Finite := by
  have : Finite {v : α // ({v} : Finset α) ∈ S} := finite_activeVertices_of_finite_faces hS
  exact Set.Finite.subset (Set.finite_range (fun σ : Finset {v : α // ({v} : Finset α) ∈ S} ↦
    σ.map φ)) fun _ ⟨σ, _, h⟩ ↦ ⟨σ, h⟩

/-- Every face of `embeddedComplex S φ` preserves the cardinality bound of `S`. -/
theorem card_le_of_mem_embeddedComplex {S : PreAbstractSimplicialComplex α} {m : ℕ}
    (hm : ∀ σ ∈ S, σ.card ≤ m) (φ : {v : α // ({v} : Finset α) ∈ S} ↪ β)
    {τ : Finset β} (hτ : τ ∈ embeddedComplex S φ) :
    τ.card ≤ m := by
  obtain ⟨σ, hσS, rfl⟩ := hτ
  have hcard : (σ.map (Function.Embedding.subtype _)).card = σ.card := Finset.card_map _
  rw [Finset.card_map, ← hcard]
  exact hm _ hσS

/-- `embeddedComplex S φ` preserves face counts in every dimension `k`. -/
@[simp]
theorem faceCount_embeddedComplex (S : PreAbstractSimplicialComplex α)
    (φ : {v : α // ({v} : Finset α) ∈ S} ↪ β) (k : ℕ) :
    (embeddedComplex S φ).faceCount k = S.faceCount k := by
  rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  symm
  refine Set.ncard_congr
    (fun ρ hρ ↦ (Classical.choose (lift_face_to_vertices hρ.1)).map φ) ?_ ?_ ?_
  · intro ρ ⟨hρS, hc⟩
    set σ := Classical.choose (lift_face_to_vertices hρS)
    have hσ : σ.map (Function.Embedding.subtype _) = ρ :=
      Classical.choose_spec (lift_face_to_vertices hρS)
    refine ⟨⟨σ, hσ.symm ▸ hρS, rfl⟩, ?_⟩
    rw [Finset.card_map, ← Finset.card_map (Function.Embedding.subtype _), hσ, hc]
  · intro ρ₁ ρ₂ ⟨hρ₁, _⟩ ⟨hρ₂, _⟩ heq
    have hσ₁ := Classical.choose_spec (lift_face_to_vertices hρ₁)
    have hσ₂ := Classical.choose_spec (lift_face_to_vertices hρ₂)
    have hmap_eq : Classical.choose (lift_face_to_vertices hρ₁) =
        Classical.choose (lift_face_to_vertices hρ₂) :=
      Finset.map_injective φ heq
    rw [← hσ₁, ← hσ₂, hmap_eq]
  · rintro τ ⟨⟨σ, hσS, rfl⟩, hc⟩
    refine ⟨σ.map (Function.Embedding.subtype _), ⟨hσS, ?_⟩, ?_⟩
    · rwa [Finset.card_map, ← Finset.card_map φ]
    · have hspec := Classical.choose_spec (lift_face_to_vertices hσS)
      have heq_σ : Classical.choose (lift_face_to_vertices hσS) = σ :=
        Finset.map_injective (Function.Embedding.subtype _) hspec
      rw [heq_σ]

/-- When `S` has finitely many faces and `V` is finite, the containment event
`{Y : AbstractSimplicialComplex V | EmbedsInto S Y.toPreAbstractSimplicialComplex}` is measurable.
-/
theorem measurableSet_embedsInto {V : Type*} [Finite V]
    {S : PreAbstractSimplicialComplex α} (hS : S.faces.Finite) :
    MeasurableSet
      {Y : AbstractSimplicialComplex V | EmbedsInto S Y.toPreAbstractSimplicialComplex} := by
  have : Finite {v : α // ({v} : Finset α) ∈ S} := finite_activeVertices_of_finite_faces hS
  have heq : {Y : AbstractSimplicialComplex V | EmbedsInto S Y.toPreAbstractSimplicialComplex} =
      ⋃ φ : {v : α // ({v} : Finset α) ∈ S} ↪ V,
        {Y : AbstractSimplicialComplex V |
          embeddedComplex S φ ≤ Y.toPreAbstractSimplicialComplex} := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, embedsInto_iff_exists_embedsVia,
      embedsVia_iff_embeddedComplex_le]
  rw [heq]
  exact MeasurableSet.iUnion fun φ ↦
    measurableSet_le_toPreAbstractSimplicialComplex
      (finite_faces_embeddedComplex hS φ)

end SimplicialEmbeddings

/-! ### 2. Subcomplex density invariants `densityRatio` and `minSubcomplexDensity` -/

section DensityInvariants

variable {α : Type*}

/-- The `d`-dimensional **density ratio** `μ_d(S) = f_0(S) / f_d(S)` in `ℚ`. -/
noncomputable def densityRatio (d : ℕ) (S : PreAbstractSimplicialComplex α) : ℚ :=
  (S.faceCount 0 : ℚ) / (S.faceCount d : ℚ)

/-- Definitional unfolding of `densityRatio`. -/
theorem densityRatio_def (d : ℕ) (S : PreAbstractSimplicialComplex α) :
    densityRatio d S = (S.faceCount 0 : ℚ) / (S.faceCount d : ℚ) := by rfl

/-- For any simplicial precomplex `S`, `{v : α | ({v} : Finset α) ∈ S}.ncard = S.faceCount 0`. -/
theorem ncard_activeVertices_eq_faceCount_zero (S : PreAbstractSimplicialComplex α) :
    {v : α | ({v} : Finset α) ∈ S}.ncard = S.faceCount 0 := by
  rw [PreAbstractSimplicialComplex.faceCount_def]
  refine Set.ncard_congr (fun v _ ↦ ({v} : Finset α))
    (fun v hv ↦ ⟨hv, Finset.card_singleton v⟩)
    (fun _ _ _ _ h ↦ Finset.singleton_injective h) ?_
  rintro σ ⟨hσ, hc⟩
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
  exact ⟨v, hσ, rfl⟩

/-- Monotonicity of `faceCount` on finite simplicial precomplexes. -/
theorem faceCount_mono {S T : PreAbstractSimplicialComplex α} (hST : S ≤ T)
    (hT : T.faces.Finite) (k : ℕ) :
    S.faceCount k ≤ T.faceCount k := by
  rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  exact Set.ncard_le_ncard (fun _ ⟨hσ, hc⟩ ↦ ⟨hST hσ, hc⟩) (hT.subset fun _ h ↦ h.1)

/-- For any complex `S` with finitely many faces, the set of subcomplexes `S' ≤ S` is finite. -/
theorem finite_subcomplexes {S : PreAbstractSimplicialComplex α} (hS : S.faces.Finite) :
    {S' : PreAbstractSimplicialComplex α | S' ≤ S}.Finite := by
  refine Set.Finite.of_finite_image (f := PreAbstractSimplicialComplex.faces)
    (hS.finite_subsets.subset ?_) (fun _ _ _ _ h ↦ PreAbstractSimplicialComplex.ext h)
  rintro _ ⟨S', hS', rfl⟩
  exact hS'

/-- For any complex `S` with finitely many faces, the set of subcomplexes `S' ≤ S` with
`0 < S'.faceCount d` is finite. -/
theorem finite_pos_subcomplexes (d : ℕ) {S : PreAbstractSimplicialComplex α}
    (hS : S.faces.Finite) :
    {S' : PreAbstractSimplicialComplex α | S' ≤ S ∧ 0 < S'.faceCount d}.Finite :=
  (finite_subcomplexes hS).subset fun _ h ↦ h.1

/-- The **minimum subcomplex density** `μ̃_d(S) = min_{S' ≤ S, 0 < f_d(S')} μ_d(S')` in `ℚ` when
`S.faces.Finite` and `0 < S.faceCount d` (returning `0` outside that domain). -/
noncomputable def minSubcomplexDensity (d : ℕ) (S : PreAbstractSimplicialComplex α) : ℚ := by
  classical
  exact if h : S.faces.Finite ∧ 0 < S.faceCount d then
    (((finite_pos_subcomplexes d h.1).toFinset).image (densityRatio d)).min'
      (Finset.image_nonempty.mpr ⟨S, (finite_pos_subcomplexes d h.1).mem_toFinset.mpr
        ⟨le_rfl, h.2⟩⟩)
  else 0

/-- Definitional characterization of `minSubcomplexDensity` via `Finset.min'` when
`S.faces.Finite` and `0 < S.faceCount d`. -/
theorem minSubcomplexDensity_def (d : ℕ) (S : PreAbstractSimplicialComplex α) :
    minSubcomplexDensity d S =
      by
        classical
        exact if h : S.faces.Finite ∧ 0 < S.faceCount d then
          (((finite_pos_subcomplexes d h.1).toFinset).image (densityRatio d)).min'
            (Finset.image_nonempty.mpr ⟨S, (finite_pos_subcomplexes d h.1).mem_toFinset.mpr
              ⟨le_rfl, h.2⟩⟩)
        else 0 := by rfl

/-- Lower-bound property: for every subcomplex `S' ≤ S` of a finite complex `S` with
`0 < S'.faceCount d`, `minSubcomplexDensity d S ≤ densityRatio d S'`. -/
theorem minSubcomplexDensity_le_densityRatio {d : ℕ} {S' S : PreAbstractSimplicialComplex α}
    (hS'S : S' ≤ S) (hS : S.faces.Finite) (hpos' : 0 < S'.faceCount d) :
    minSubcomplexDensity d S ≤ densityRatio d S' := by
  classical
  have hposS : 0 < S.faceCount d := lt_of_lt_of_le hpos' (faceCount_mono hS'S hS d)
  rw [minSubcomplexDensity_def]
  split_ifs with hcond
  · exact Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨S', (finite_pos_subcomplexes d hcond.1).mem_toFinset.mpr ⟨hS'S, hpos'⟩, rfl⟩)
  · exact False.elim (hcond ⟨hS, hposS⟩)

/-- For any finite complex `S` with `0 < S.faceCount d`,
`minSubcomplexDensity d S ≤ densityRatio d S`. -/
theorem minSubcomplexDensity_le_self {d : ℕ} {S : PreAbstractSimplicialComplex α}
    (hS : S.faces.Finite) (hpos : 0 < S.faceCount d) :
    minSubcomplexDensity d S ≤ densityRatio d S :=
  minSubcomplexDensity_le_densityRatio le_rfl hS hpos

private lemma exists_subcomplex_eq_minSubcomplexDensity {d : ℕ}
    {S : PreAbstractSimplicialComplex α} (hS : S.faces.Finite) (hpos : 0 < S.faceCount d) :
    ∃ S₀ ≤ S, 0 < S₀.faceCount d ∧ densityRatio d S₀ = minSubcomplexDensity d S := by
  classical
  have hmem := Finset.min'_mem
    (((finite_pos_subcomplexes d hS).toFinset).image (densityRatio d))
    (Finset.image_nonempty.mpr ⟨S, (finite_pos_subcomplexes d hS).mem_toFinset.mpr
      ⟨le_rfl, hpos⟩⟩)
  obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := Finset.mem_image.mp hmem
  obtain ⟨hS₀_le, hS₀_pos⟩ := (finite_pos_subcomplexes d hS).mem_toFinset.mp hS₀_mem
  refine ⟨S₀, hS₀_le, hS₀_pos, ?_⟩
  rw [minSubcomplexDensity_def]
  split_ifs with hc
  · exact hS₀_eq
  · exact False.elim (hc ⟨hS, hpos⟩)

/-- Pure `d`-dimensional subcomplex generated by a set `T` of `(d + 1)`-element faces of `S`. -/
def pureSpanSubcomplex (d : ℕ) (S : PreAbstractSimplicialComplex α) (T : Set (Finset α)) :
    PreAbstractSimplicialComplex α where
  faces := {σ : Finset α | σ.Nonempty ∧ ∃ τ ∈ T, τ ∈ S ∧ τ.card = d + 1 ∧ σ ⊆ τ}
  isRelLowerSet_faces := fun {_} ⟨hne, τ, hτT, hτS, hc, hστ⟩ ↦
    ⟨hne, fun _ hρσ hρ_ne ↦ ⟨hρ_ne, τ, hτT, hτS, hc, hρσ.trans hστ⟩⟩

@[simp]
theorem mem_pureSpanSubcomplex {d : ℕ} {S : PreAbstractSimplicialComplex α}
    {T : Set (Finset α)} {σ : Finset α} :
    σ ∈ pureSpanSubcomplex d S T ↔
      σ.Nonempty ∧ ∃ τ ∈ T, τ ∈ S ∧ τ.card = d + 1 ∧ σ ⊆ τ := by exact Iff.rfl

/-- The pure span subcomplex `pureSpanSubcomplex d S T` is contained in `S`. -/
theorem pureSpanSubcomplex_le (d : ℕ) (S : PreAbstractSimplicialComplex α) (T : Set (Finset α)) :
    pureSpanSubcomplex d S T ≤ S := by
  rintro σ ⟨hne, τ, _, hτS, _, hστ⟩
  exact (S.isRelLowerSet_faces hτS).2 hστ hne

/-- The subcomplex `pureSpanSubcomplex d S T` is pure of dimension `d`. -/
theorem isPure_pureSpanSubcomplex (d : ℕ) (S : PreAbstractSimplicialComplex α)
    (T : Set (Finset α)) :
    (pureSpanSubcomplex d S T).IsPure d := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  rintro σ ⟨_, τ, hτT, hτS, hc, hστ⟩
  refine ⟨τ, ?_, hστ, hc⟩
  exact ⟨Finset.card_pos.mp (by omega), τ, hτT, hτS, hc, Finset.Subset.rfl⟩

/-- When every `τ ∈ T` is a `d`-simplex of `S`, `pureSpanSubcomplex d S T` has `T.ncard`
`d`-simplices. -/
theorem faceCount_top_pureSpanSubcomplex {d : ℕ} {S : PreAbstractSimplicialComplex α}
    {T : Set (Finset α)} (hTS : ∀ τ ∈ T, τ ∈ S ∧ τ.card = d + 1) :
    (pureSpanSubcomplex d S T).faceCount d = T.ncard := by
  rw [PreAbstractSimplicialComplex.faceCount_def]
  have heq : {σ : Finset α | σ ∈ pureSpanSubcomplex d S T ∧ σ.card = d + 1} = T := by
    ext σ
    simp only [Set.mem_ofPred_eq, mem_pureSpanSubcomplex]
    constructor
    · rintro ⟨⟨_, τ, hτT, _, hcτ, hστ⟩, hcσ⟩
      have heq_στ : σ = τ := Finset.eq_of_subset_of_card_le hστ (by omega)
      rwa [heq_στ]
    · intro hσT
      obtain ⟨hσS, hcσ⟩ := hTS σ hσT
      exact ⟨⟨Finset.card_pos.mp (by omega), σ, hσT, hσS, hcσ, Finset.Subset.rfl⟩, hcσ⟩
  rw [heq]

/-- **Pure-subcomplex attainment of `minSubcomplexDensity`**: when `S.faces.Finite` and
`0 < S.faceCount d`, there exists a pure `d`-dimensional subcomplex `S' ≤ S` with
`0 < S'.faceCount d` achieving `densityRatio d S' = minSubcomplexDensity d S`. -/
theorem exists_le_densityRatio_eq_minSubcomplexDensity {d : ℕ}
    {S : PreAbstractSimplicialComplex α} (hS : S.faces.Finite) (hpos : 0 < S.faceCount d) :
    ∃ S' ≤ S, S'.IsPure d ∧ 0 < S'.faceCount d ∧
      densityRatio d S' = minSubcomplexDensity d S := by
  obtain ⟨S₀, hS₀_le, hS₀_pos, hS₀_eq⟩ := exists_subcomplex_eq_minSubcomplexDensity hS hpos
  let T : Set (Finset α) := {τ : Finset α | τ ∈ S₀ ∧ τ.card = d + 1}
  let S' := pureSpanSubcomplex d S₀ T
  have hS'_le_S₀ : S' ≤ S₀ := pureSpanSubcomplex_le d S₀ T
  have hS'_le_S : S' ≤ S := hS'_le_S₀.trans hS₀_le
  have hS'_pure : S'.IsPure d := isPure_pureSpanSubcomplex d S₀ T
  have hS'_fd : S'.faceCount d = S₀.faceCount d := by
    rw [faceCount_top_pureSpanSubcomplex (fun _ h ↦ h),
      PreAbstractSimplicialComplex.faceCount_def]
  have hS'_pos : 0 < S'.faceCount d := hS'_fd.symm ▸ hS₀_pos
  have hS'_f0 : S'.faceCount 0 ≤ S₀.faceCount 0 :=
    faceCount_mono hS'_le_S₀ (hS.subset hS₀_le) 0
  have hle_ratio : densityRatio d S' ≤ densityRatio d S₀ := by
    rw [densityRatio_def, densityRatio_def, hS'_fd]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hS'_f0) (Nat.cast_nonneg _)
  have hge_ratio : minSubcomplexDensity d S ≤ densityRatio d S' :=
    minSubcomplexDensity_le_densityRatio hS'_le_S hS hS'_pos
  exact ⟨S', hS'_le_S, hS'_pure, hS'_pos, le_antisymm (hle_ratio.trans_eq hS₀_eq) hge_ratio⟩

/-- Characterization of `minSubcomplexDensity d S` as the minimum of `densityRatio d S'` over pure
`d`-dimensional subcomplexes `S' ≤ S` with `0 < S'.faceCount d`. -/
theorem minSubcomplexDensity_eq_min_isPure {d : ℕ}
    {S : PreAbstractSimplicialComplex α} (hS : S.faces.Finite) (hpos : 0 < S.faceCount d) :
    IsLeast
      (densityRatio d ''
        {S' : PreAbstractSimplicialComplex α | S' ≤ S ∧ S'.IsPure d ∧ 0 < S'.faceCount d})
      (minSubcomplexDensity d S) := by
  obtain ⟨S', hS'_le, hS'_pure, hS'_pos, hS'_eq⟩ :=
    exists_le_densityRatio_eq_minSubcomplexDensity hS hpos
  refine ⟨⟨S', ⟨hS'_le, hS'_pure, hS'_pos⟩, hS'_eq⟩, ?_⟩
  rintro _ ⟨S'', ⟨hS''_le, _, hS''_pos⟩, rfl⟩
  exact minSubcomplexDensity_le_densityRatio hS''_le hS hS''_pos

/-- **Antitonicity of `minSubcomplexDensity`**: if `S ≤ T`, `T.faces.Finite`, and
`0 < S.faceCount d`, then `minSubcomplexDensity d T ≤ minSubcomplexDensity d S`. -/
theorem minSubcomplexDensity_anti {d : ℕ} {S T : PreAbstractSimplicialComplex α}
    (hST : S ≤ T) (hT : T.faces.Finite) (hposS : 0 < S.faceCount d) :
    minSubcomplexDensity d T ≤ minSubcomplexDensity d S := by
  have hS : S.faces.Finite := hT.subset hST
  obtain ⟨S₀, hS₀_le, hS₀_pos, hS₀_eq⟩ := exists_subcomplex_eq_minSubcomplexDensity hS hposS
  rw [← hS₀_eq]
  exact minSubcomplexDensity_le_densityRatio (hS₀_le.trans hST) hT hS₀_pos

/-- If `0 < K.faceCount d` and `K.faces.Finite`, then `0 < K.faceCount 0`. -/
theorem faceCount_zero_pos_of_faceCount_pos {d : ℕ} {K : PreAbstractSimplicialComplex α}
    (hK : K.faces.Finite) (hpos : 0 < K.faceCount d) :
    0 < K.faceCount 0 := by
  have hfin : {σ : Finset α | σ ∈ K ∧ σ.card = d + 1}.Finite := hK.subset fun _ h ↦ h.1
  rw [PreAbstractSimplicialComplex.faceCount_def, Set.ncard_pos hfin] at hpos
  obtain ⟨σ, hσK, hc⟩ := hpos
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
  have hfin0 : {τ : Finset α | τ ∈ K ∧ τ.card = 1}.Finite := hK.subset fun _ h ↦ h.1
  rw [PreAbstractSimplicialComplex.faceCount_def, Set.ncard_pos hfin0]
  exact ⟨{v}, PreAbstractSimplicialComplex.singleton_mem_of_mem hσK hv, Finset.card_singleton v⟩

/-- **Strict positivity of `minSubcomplexDensity`**: for any finite simplicial precomplex `S` with
`0 < S.faceCount d`, `0 < minSubcomplexDensity d S`. -/
theorem minSubcomplexDensity_pos {d : ℕ} {S : PreAbstractSimplicialComplex α}
    (hS : S.faces.Finite) (hpos : 0 < S.faceCount d) :
    0 < minSubcomplexDensity d S := by
  obtain ⟨S₀, hS₀_le, hS₀_pos, hS₀_eq⟩ := exists_subcomplex_eq_minSubcomplexDensity hS hpos
  have hf0 : 0 < S₀.faceCount 0 := faceCount_zero_pos_of_faceCount_pos (hS.subset hS₀_le) hS₀_pos
  rw [← hS₀_eq, densityRatio_def]
  exact div_pos (by exact_mod_cast hf0) (by exact_mod_cast hS₀_pos)

/-- A simplicial precomplex `S` is **`d`-balanced** when
`minSubcomplexDensity d S = densityRatio d S`. -/
def IsBalancedComplex (d : ℕ) (S : PreAbstractSimplicialComplex α) : Prop :=
  minSubcomplexDensity d S = densityRatio d S

/-- Definitional unfolding of `IsBalancedComplex`. -/
theorem isBalancedComplex_def (d : ℕ) (S : PreAbstractSimplicialComplex α) :
    IsBalancedComplex d S = (minSubcomplexDensity d S = densityRatio d S) := by rfl

@[simp, grind =]
theorem isBalancedComplex_iff {d : ℕ} {S : PreAbstractSimplicialComplex α} :
    IsBalancedComplex d S ↔ minSubcomplexDensity d S = densityRatio d S := by exact Iff.rfl

/-- Characterization of `IsBalancedComplex d S` for finite `S` with `0 < S.faceCount d`: every
subcomplex `S' ≤ S` with `0 < S'.faceCount d` satisfies `densityRatio d S ≤ densityRatio d S'`. -/
theorem isBalancedComplex_iff_forall_le {d : ℕ} {S : PreAbstractSimplicialComplex α}
    (hS : S.faces.Finite) (hpos : 0 < S.faceCount d) :
    IsBalancedComplex d S ↔
      ∀ S' ≤ S, 0 < S'.faceCount d → densityRatio d S ≤ densityRatio d S' := by
  rw [isBalancedComplex_iff]
  refine ⟨fun heq S' hS' hpos' ↦ heq ▸ minSubcomplexDensity_le_densityRatio hS' hS hpos',
    fun hall ↦ ?_⟩
  obtain ⟨S₀, hS₀_le, hS₀_pos, hS₀_eq⟩ := exists_subcomplex_eq_minSubcomplexDensity hS hpos
  exact le_antisymm (minSubcomplexDensity_le_self hS hpos)
    (hS₀_eq ▸ hall S₀ hS₀_le hS₀_pos)

/-- For any `(d + 1)`-vertex finite set `W`, the standard `d`-simplex `simplex W` has
`densityRatio d (simplex W) = d + 1`. -/
@[simp]
theorem densityRatio_simplex_top {W : Finset α} {d : ℕ} (hW : W.card = d + 1) :
    densityRatio d (PreAbstractSimplicialComplex.simplex W) = (d + 1 : ℚ) := by
  rw [densityRatio_def, PreAbstractSimplicialComplex.faceCount_simplex,
    PreAbstractSimplicialComplex.faceCount_simplex, hW, Nat.choose_one_right, Nat.choose_self]
  simp

/-- For any `(d + 1)`-vertex finite set `W`, every subcomplex `S' ≤ simplex W` with
`0 < S'.faceCount d` equals `simplex W`, so `minSubcomplexDensity d (simplex W) = d + 1`. -/
@[simp]
theorem minSubcomplexDensity_simplex_top {W : Finset α} {d : ℕ} (hW : W.card = d + 1) :
    minSubcomplexDensity d (PreAbstractSimplicialComplex.simplex W) = (d + 1 : ℚ) := by
  have hfin : (PreAbstractSimplicialComplex.simplex W).faces.Finite := by
    classical
    exact W.powerset.finite_toSet.subset fun σ hσ ↦
      Finset.mem_powerset.mpr (PreAbstractSimplicialComplex.mem_simplex.mp hσ).2
  have hpos : 0 < (PreAbstractSimplicialComplex.simplex W).faceCount d := by
    rw [PreAbstractSimplicialComplex.faceCount_simplex, hW, Nat.choose_self]
    exact Nat.zero_lt_one
  obtain ⟨S₀, hS₀_le, hS₀_pos, hS₀_eq⟩ := exists_subcomplex_eq_minSubcomplexDensity hfin hpos
  have hfin0 : {σ : Finset α | σ ∈ S₀ ∧ σ.card = d + 1}.Finite :=
    (hfin.subset hS₀_le).subset fun _ h ↦ h.1
  rw [PreAbstractSimplicialComplex.faceCount_def, Set.ncard_pos hfin0] at hS₀_pos
  obtain ⟨σ, hσS₀, hc⟩ := hS₀_pos
  have hσW : σ = W :=
    Finset.eq_of_subset_of_card_le
      (PreAbstractSimplicialComplex.mem_simplex.mp (hS₀_le hσS₀)).2 (by omega)
  have hS₀_eq_W : S₀ = PreAbstractSimplicialComplex.simplex W := by
    refine le_antisymm hS₀_le fun τ hτ ↦ ?_
    obtain ⟨hne, hτW⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hτ
    exact (S₀.isRelLowerSet_faces (hσW ▸ hσS₀)).2 hτW hne
  rw [← hS₀_eq, hS₀_eq_W, densityRatio_simplex_top hW]

/-- Every `(d + 1)`-vertex `d`-simplex `simplex W` is `d`-balanced. -/
theorem isBalancedComplex_simplex_top {W : Finset α} {d : ℕ} (hW : W.card = d + 1) :
    IsBalancedComplex d (PreAbstractSimplicialComplex.simplex W) := by
  rw [isBalancedComplex_iff, minSubcomplexDensity_simplex_top hW, densityRatio_simplex_top hW]

/-- Concrete `d = 2` benchmark: the filled triangle `S₀ = simplex Finset.univ` on `Fin 3` satisfies
`densityRatio 2 S₀ = 3`, `minSubcomplexDensity 2 S₀ = 3`, and `IsBalancedComplex 2 S₀`. -/
theorem minSubcomplexDensity_triangle :
    let S₀ : PreAbstractSimplicialComplex (Fin 3) :=
      PreAbstractSimplicialComplex.simplex Finset.univ
    densityRatio 2 S₀ = 3 ∧ minSubcomplexDensity 2 S₀ = 3 ∧ IsBalancedComplex 2 S₀ := by
  intro S₀
  have hcard : (Finset.univ : Finset (Fin 3)).card = 2 + 1 := by simp
  refine ⟨?_, ?_, isBalancedComplex_simplex_top hcard⟩
  · change densityRatio 2 (PreAbstractSimplicialComplex.simplex Finset.univ) = 3
    rw [densityRatio_simplex_top hcard]
    norm_num
  · change minSubcomplexDensity 2 (PreAbstractSimplicialComplex.simplex Finset.univ) = 3
    rw [minSubcomplexDensity_simplex_top hcard]
    norm_num

end DensityInvariants

end PaperLib.AbstractSimplicialComplex.LinialMeshulam
