module

public import TauCeti.Topology.GTopology.SlightlyFiner
public import TauCeti.Topology.GTopology.StalkMap

import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Homeomorphisms and Refinement of G-Topologies

This module develops the refinement preorder `PaperLib.GTopology.IsFiner`, the identity-only
cover G-topology `PaperLib.GTopology.indiscreteCovers`, transitivity and generated-topology
invariance for `GTopology.SlightlyFiner`, and bundled homeomorphisms
`PaperLib.GTopology.Homeomorph` between spaces equipped with G-topologies.

Every homeomorphism of G-topologies induces an order isomorphism of admissible opens, a dense
categorical equivalence of admissible-open sites, an equivalence of sheaf categories with
coefficients in an arbitrary category via `CategoryTheory.Equivalence.sheafCongr`, and stalk
isomorphisms at every classical point.

## Main declarations

* `PaperLib.GTopology.indiscreteCovers`: the coarsest G-topology on a fixed meet-semilattice of
  admissible subsets, where only singleton identity covers `{U}` are admissible.
* `PaperLib.GTopology.not_saturated_indiscreteCovers_set`: on a nontrivial carrier, the
  identity-only G-topology on all subsets fails saturation condition (G2).
* `PaperLib.GTopology.IsFiner`: refinement preorder on G-topologies on the same underlying space,
  defined by continuity of the identity map.
* `PaperLib.GTopology.SlightlyFiner.trans`: transitivity of `GTopology.SlightlyFiner`.
* `PaperLib.GTopology.SlightlyFiner.generateFrom_eq`: slightly finer G-topologies generate the same
  underlying topology.
* `PaperLib.GTopology.Homeomorph`: bundled homeomorphisms between G-topological spaces.
* `PaperLib.GTopology.Homeomorph.comapOrderIso`: induced order isomorphism on admissible opens.
* `PaperLib.GTopology.Homeomorph.siteEquivalence`: induced equivalence of admissible-open sites.
* `PaperLib.GTopology.Homeomorph.sheafEquiv`: equivalence of sheaf categories induced by a
  homeomorphism of G-topologies.
* `PaperLib.GTopology.Homeomorph.isIso_stalkPushforward`: stalk pushforward along a homeomorphism
  of G-topologies is an isomorphism.
* `PaperLib.GTopology.Homeomorph.topologicalEquiv`: equivalence between ordinary topological
  homeomorphisms `X ≃ₜ Y` and homeomorphisms of `GTopology.topological`.
-/

public section

namespace PaperLib.GTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open TauCeti TauCeti.GTopology

universe u v u' v' u'' v'' w w'

section IndiscreteCovers

variable {X : Type u} {B : Type v} [SemilatticeInf B] [OrderTop B]

/-- The coarsest G-topology on a meet-closed family of subsets `ι : B ↪o Set X` containing `univ`,
in which the only admissible cover of `U` is the singleton cover `{U}`. -/
def indiscreteCovers (ι : B ↪o Set X) (htop : ι ⊤ = Set.univ)
    (hinf : ∀ U V, ι (U ⊓ V) = ι U ∩ ι V) : GTopology ι where
  map_top := htop
  map_inf := hinf
  Covers U S := S = {U}
  subset := by
    rintro U _ rfl V hV
    rw [Set.mem_singleton_iff] at hV
    exact hV.le
  union_eq := by
    rintro U _ rfl
    simp
  identity _ := rfl
  restriction := by
    rintro U _ rfl V hVU
    simp [inf_eq_right.mpr hVU]
  transitive := by
    rintro U _ T rfl hT
    have hU : T U = {U} := hT U (Set.mem_singleton U)
    simp [hU]

/-- Explicit unfolding equation for `indiscreteCovers`. -/
theorem indiscreteCovers_def (ι : B ↪o Set X) (htop : ι ⊤ = Set.univ)
    (hinf : ∀ U V, ι (U ⊓ V) = ι U ∩ ι V) :
    (indiscreteCovers ι htop hinf).Covers = fun U S ↦ S = {U} := (rfl)

/-- A family `S` covers `U` in `indiscreteCovers` if and only if `S = {U}`. -/
@[simp, grind =] theorem indiscreteCovers_covers_iff {ι : B ↪o Set X} {htop : ι ⊤ = Set.univ}
    {hinf : ∀ U V, ι (U ⊓ V) = ι U ∩ ι V} {U : B} {S : Set B} :
    (indiscreteCovers ι htop hinf).Covers U S ↔ S = {U} := Iff.rfl

/-- In the Grothendieck topology associated to `indiscreteCovers`, only the maximal sieve covers. -/
@[simp, grind =]
theorem mem_indiscreteCovers_grothendieckTopology_iff {ι : B ↪o Set X} {htop : ι ⊤ = Set.univ}
    {hinf : ∀ U V, ι (U ⊓ V) = ι U ∩ ι V} {U : B} {R : Sieve U} :
    R ∈ (indiscreteCovers ι htop hinf).grothendieckTopology U ↔ ⊤ ≤ R := by
  rw [mem_grothendieckTopology_iff]
  constructor
  · rintro ⟨S, hS, hSR⟩ V f -
    rw [indiscreteCovers_covers_iff] at hS
    subst hS
    have hU : R.arrows (𝟙 U) := hSR U (𝟙 U) (by simp)
    simpa using R.downward_closed hU f
  · intro hR
    exact ⟨{U}, rfl, le_trans le_top hR⟩

/-- On any nontrivial set `X`, the identity-only G-topology on `Set X` fails saturation (G2),
because `{Set.univ, ∅}` covers `Set.univ` and is refined by `{Set.univ}` without being equal to
`{Set.univ}`. -/
theorem not_saturated_indiscreteCovers_set [Nontrivial X] :
    ¬ (indiscreteCovers (OrderIso.refl (Set X)).toOrderEmbedding (by simp)
        (fun _ _ ↦ by simp)).Saturated := by
  intro hsat
  have hunion :
      ⋃₀ ((OrderIso.refl (Set X)).toOrderEmbedding '' ({Set.univ, ∅} : Set (Set X))) =
        (OrderIso.refl (Set X)).toOrderEmbedding (⊤ : Set X) := by simp
  have href :
      ∀ W ∈ ({(⊤ : Set X)} : Set (Set X)), ∃ W' ∈ ({Set.univ, ∅} : Set (Set X)), W ≤ W' := by
    intro W hW
    rw [Set.mem_singleton_iff] at hW
    exact ⟨Set.univ, Set.mem_insert _ _, hW.le⟩
  have hcov :
      (indiscreteCovers (OrderIso.refl (Set X)).toOrderEmbedding (by simp)
        (fun _ _ ↦ by simp)).Covers ⊤ {Set.univ, ∅} :=
    hsat.covers_of_refinement hunion
      ((indiscreteCovers (OrderIso.refl (Set X)).toOrderEmbedding (by simp)
        (fun _ _ ↦ by simp)).identity ⊤) href
  change ({Set.univ, ∅} : Set (Set X)) = {⊤} at hcov
  have hempty : (∅ : Set X) ∈ ({(⊤ : Set X)} : Set (Set X)) := by
    rw [← hcov]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton ∅)
  rw [Set.mem_singleton_iff] at hempty
  obtain ⟨x, -⟩ := exists_pair_ne X
  have hx : x ∈ (∅ : Set X) := by
    rw [hempty]
    trivial
  exact Set.notMem_empty x hx

/-- On any nontrivial topological space `X`, the identity-only G-topology on `Opens X` is not
saturated. -/
theorem not_saturated_indiscreteCovers_opens [TopologicalSpace X] [Nontrivial X] :
    ¬ (indiscreteCovers (opensEmbedding X) (topological X).map_top
        (topological X).map_inf).Saturated := by
  intro hsat
  have hunion :
      ⋃₀ (opensEmbedding X '' ({⊤, ⊥} : Set (Opens X))) = opensEmbedding X (⊤ : Opens X) := by simp
  have href :
      ∀ W ∈ ({(⊤ : Opens X)} : Set (Opens X)), ∃ W' ∈ ({⊤, ⊥} : Set (Opens X)), W ≤ W' := by
    intro W hW
    rw [Set.mem_singleton_iff] at hW
    exact ⟨⊤, Set.mem_insert _ _, hW.le⟩
  have hcov :
      (indiscreteCovers (opensEmbedding X) (topological X).map_top
        (topological X).map_inf).Covers ⊤ {⊤, ⊥} :=
    hsat.covers_of_refinement hunion
      ((indiscreteCovers (opensEmbedding X) (topological X).map_top
        (topological X).map_inf).identity ⊤) href
  rw [indiscreteCovers_covers_iff] at hcov
  have hbot : (⊥ : Opens X) ∈ ({(⊤ : Opens X)} : Set (Opens X)) := by
    rw [← hcov]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton ⊥)
  rw [Set.mem_singleton_iff] at hbot
  obtain ⟨x, -⟩ := exists_pair_ne X
  have hx : x ∈ ((⊥ : Opens X) : Set X) := by
    rw [hbot]
    trivial
  exact Set.notMem_empty x hx

/-- Non-vacuity and non-tautology witness for `GTopology.Saturated` on any nontrivial topological
space: `topological X` is saturated whereas `indiscreteCovers` on the same admissible opens is
not. -/
theorem exists_saturated_and_not_saturated (X : Type u) [TopologicalSpace X] [Nontrivial X] :
    (∃ G : GTopology (opensEmbedding X), G.Saturated) ∧
      (∃ G : GTopology (opensEmbedding X), ¬ G.Saturated) :=
  ⟨⟨topological X, saturated_topological X⟩,
    ⟨indiscreteCovers (opensEmbedding X) (topological X).map_top (topological X).map_inf,
      not_saturated_indiscreteCovers_opens⟩⟩

end IndiscreteCovers

section IsFiner

variable {X : Type u}
  {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}
  {B' : Type v'} [SemilatticeInf B'] [OrderTop B'] {ι' : B' ↪o Set X}
  {B'' : Type v''} [SemilatticeInf B''] [OrderTop B''] {ι'' : B'' ↪o Set X}

/-- A G-topology `G'` on `X` is finer than `G` if the identity map of `X` is continuous from `G'`
to `G`, i.e. every `G`-admissible open is `G'`-admissible and every `G`-admissible cover is a
`G'`-admissible cover. -/
def IsFiner (G' : GTopology ι') (G : GTopology ι) : Prop :=
  ∃ f : G'.ContinuousMap G, ∀ x, f x = x

/-- Explicit unfolding equivalence for `IsFiner`. -/
theorem isFiner_def (G' : GTopology ι') (G : GTopology ι) :
    IsFiner G' G ↔ ∃ f : G'.ContinuousMap G, ∀ x, f x = x := Iff.rfl

/-- `G'` is finer than `G` if and only if there is a map `φ : B → B'` preserving underlying sets
and sending `G`-admissible covers to `G'`-admissible covers. -/
theorem isFiner_iff_exists_comap {G' : GTopology ι'} {G : GTopology ι} :
    IsFiner G' G ↔
      ∃ φ : B → B', (∀ U, ι' (φ U) = ι U) ∧ ∀ {U S}, G.Covers U S → G'.Covers (φ U) (φ '' S) := by
  rw [isFiner_def]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comap, ContinuousMap.coe_comap_of_forall_eq hf, f.covers_comap⟩
  · rintro ⟨φ, hφ, hcov⟩
    exact ⟨⟨id, φ, fun U ↦ (hφ U).trans Set.preimage_id.symm, hcov⟩, fun _ ↦ rfl⟩

/-- Set-level characterization of `IsFiner`: every `G`-admissible subset belongs to `Set.range ι'`,
and every `G`-admissible cover remains `G'`-admissible for the corresponding elements of `B'`. -/
theorem isFiner_iff {G' : GTopology ι'} {G : GTopology ι} :
    IsFiner G' G ↔
      Set.range ι ⊆ Set.range ι' ∧
        ∀ {U : B} {S : Set B} {V : B'} {S' : Set B'},
          G.Covers U S → ι' V = ι U → ι' '' S' = ι '' S → G'.Covers V S' := by
  rw [isFiner_iff_exists_comap]
  constructor
  · rintro ⟨φ, hφ, hcov⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨U, rfl⟩
      exact ⟨φ U, hφ U⟩
    · intro U S V S' hS hV hS'
      obtain rfl : V = φ U := ι'.injective (hV.trans (hφ U).symm)
      have himg : ι' '' S' = ι' '' (φ '' S) := by
        rw [hS', Set.image_image]
        exact Set.image_congr fun W _ ↦ (hφ W).symm
      obtain rfl : S' = φ '' S := Set.image_injective.mpr ι'.injective himg
      exact hcov hS
  · rintro ⟨hrange, hcov⟩
    classical
    choose φ hφ using fun U : B ↦ hrange ⟨U, rfl⟩
    refine ⟨φ, hφ, fun {U S} hS ↦ hcov hS (hφ U) ?_⟩
    rw [Set.image_image]
    exact Set.image_congr fun W _ ↦ hφ W

namespace IsFiner

/-- The continuous identity map from `G'` to `G` witnessing `h : IsFiner G' G`. -/
noncomputable def toContinuousMap {G' : GTopology ι'} {G : GTopology ι} (h : IsFiner G' G) :
    G'.ContinuousMap G := h.choose

/-- Pointwise evaluation of `h.toContinuousMap` is the identity on `X`. -/
@[simp, grind =]
theorem toContinuousMap_apply {G' : GTopology ι'} {G : GTopology ι} (h : IsFiner G' G) (x : X) :
    h.toContinuousMap x = x := h.choose_spec x

/-- Any continuous map from `G'` to `G` with underlying function `id` equals
`h.toContinuousMap`. -/
theorem eq_toContinuousMap {G' : GTopology ι'} {G : GTopology ι} (h : IsFiner G' G)
    (f : G'.ContinuousMap G) (hf : ∀ x, f x = x) :
    f = h.toContinuousMap :=
  TauCeti.GTopology.ContinuousMap.ext fun x ↦ (hf x).trans (h.toContinuousMap_apply x).symm

/-- Preimage of `U` along `h.toContinuousMap` has the same underlying subset `ι U`. -/
@[grind =]
theorem coe_comap {G' : GTopology ι'} {G : GTopology ι} (h : IsFiner G' G) (U : B) :
    ι' (h.toContinuousMap.comap U) = ι U :=
  ContinuousMap.coe_comap_of_forall_eq h.toContinuousMap_apply U

/-- Reflexivity of the refinement relation on G-topologies. -/
protected theorem refl (G : GTopology ι) : IsFiner G G :=
  ⟨TauCeti.GTopology.ContinuousMap.id G, fun _ ↦ by simp⟩

/-- Transitivity of the refinement relation on G-topologies. -/
protected theorem trans {G'' : GTopology ι''} {G' : GTopology ι'} {G : GTopology ι}
    (h₁ : IsFiner G'' G') (h₂ : IsFiner G' G) : IsFiner G'' G :=
  ⟨h₂.toContinuousMap.comp h₁.toContinuousMap, fun _ ↦ by simp⟩

/-- If `G'` is finer than `G`, the topology generated by `G'`-admissible opens is finer than
(`≤` in Mathlib's `TopologicalSpace` order) the topology generated by `G`-admissible opens. -/
theorem generateFrom_le {G' : GTopology ι'} {G : GTopology ι} (h : IsFiner G' G) :
    generateFrom (Set.range ι') ≤ generateFrom (Set.range ι) := by
  rw [le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨U, rfl⟩
  exact isOpen_generateFrom_of_mem ⟨h.toContinuousMap.comap U, h.coe_comap U⟩

end IsFiner

/-- Every G-topology is finer than the identity-only G-topology on the same admissible opens. -/
theorem isFiner_indiscreteCovers (G : GTopology ι) :
    IsFiner G (indiscreteCovers ι G.map_top G.map_inf) := by
  rw [isFiner_iff_exists_comap]
  refine ⟨id, fun _ ↦ rfl, ?_⟩
  rintro U _ rfl
  simpa using G.identity U

/-- On a nontrivial carrier equipped with the discrete topology `⊥`, the identity-only G-topology
is strictly coarser than `topological X`: `topological X` is finer, but `indiscreteCovers` is not
finer than `topological X`. -/
theorem not_isFiner_indiscreteCovers_topological_bot [Nontrivial X] :
    ¬ IsFiner (@indiscreteCovers X (@Opens X ⊥) _ _ (@opensEmbedding X ⊥)
        (@topological X ⊥).map_top (@topological X ⊥).map_inf) (@topological X ⊥) := by
  let _ : TopologicalSpace X := ⊥
  intro hfin
  rw [isFiner_iff_exists_comap] at hfin
  obtain ⟨φ, hφ, hcov⟩ := hfin
  have hφ_eq : ∀ U : Opens X, φ U = U := fun U ↦ (opensEmbedding X).injective (hφ U)
  have htop_cov : (topological X).Covers ⊤ {⊤, ⊥} := by simp
  have hind := hcov htop_cov
  rw [indiscreteCovers_covers_iff] at hind
  have hbot : (⊥ : Opens X) ∈ ({φ ⊤} : Set (Opens X)) := by
    rw [← hind]
    exact ⟨⊥, Set.mem_insert_of_mem _ (Set.mem_singleton ⊥), hφ_eq ⊥⟩
  rw [Set.mem_singleton_iff, hφ_eq ⊤] at hbot
  obtain ⟨x, -⟩ := exists_pair_ne X
  have hx : x ∈ ((⊥ : Opens X) : Set X) := by
    rw [hbot]
    trivial
  exact Set.notMem_empty x hx

/-- Non-vacuity and strict-refinement witness for `IsFiner` on any nontrivial type `X`: under the
discrete topology, `topological X` is finer than `indiscreteCovers` while the converse fails. -/
theorem exists_isFiner_and_not_isFiner (X : Type u) [Nontrivial X] :
    IsFiner (@topological X ⊥)
      (@indiscreteCovers X (@Opens X ⊥) _ _ (@opensEmbedding X ⊥)
        (@topological X ⊥).map_top (@topological X ⊥).map_inf) ∧
      ¬ IsFiner (@indiscreteCovers X (@Opens X ⊥) _ _ (@opensEmbedding X ⊥)
          (@topological X ⊥).map_top (@topological X ⊥).map_inf) (@topological X ⊥) :=
  ⟨isFiner_indiscreteCovers (@topological X ⊥), not_isFiner_indiscreteCovers_topological_bot⟩

end IsFiner

section SlightlyFiner

variable {X : Type u}
  {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}
  {B' : Type v'} [SemilatticeInf B'] [OrderTop B'] {ι' : B' ↪o Set X}
  {B'' : Type v''} [SemilatticeInf B''] [OrderTop B''] {ι'' : B'' ↪o Set X}

namespace SlightlyFiner

/-- If `G'` is slightly finer than `G`, then `G'` is finer than `G`. -/
theorem isFiner {G' : GTopology ι'} {G : GTopology ι} (h : G'.SlightlyFiner G) :
    IsFiner G' G := h.exists_continuousMap

/-- Every G-topology is slightly finer than itself. -/
protected theorem refl (G : GTopology ι) : G.SlightlyFiner G where
  exists_continuousMap := IsFiner.refl G
  exists_covers U := ⟨{U}, G.identity U, fun W hW ↦ ⟨W, rfl⟩⟩
  exists_refinement {U V S} hVU hS := by
    obtain rfl : V = U := ι.injective hVU
    exact ⟨S, hS, fun W hW ↦ ⟨W, hW, Set.Subset.rfl⟩⟩

/-- Transitivity of `SlightlyFiner`: if `G''` is slightly finer than `G'` and `G'` is slightly
finer than `G`, then `G''` is slightly finer than `G`. -/
protected theorem trans {G'' : GTopology ι''} {G' : GTopology ι'} {G : GTopology ι}
    (h₂ : G''.SlightlyFiner G') (h₁ : G'.SlightlyFiner G) :
    G''.SlightlyFiner G where
  exists_continuousMap := (isFiner h₂).trans (isFiner h₁)
  exists_covers V'' := by
    classical
    obtain ⟨S'', hS'', hS''G'⟩ := h₂.exists_covers V''
    let f₂ := (isFiner h₂).toContinuousMap
    have hf₂ (V' : B') : ι'' (f₂.comap V') = ι' V' := (isFiner h₂).coe_comap V'
    choose U' hU' using fun W'' (hW'' : W'' ∈ S'') ↦ hS''G' W'' hW''
    choose S' hS' hS'G using fun V' : B' ↦ h₁.exists_covers V'
    let T : B'' → Set B'' := fun W'' ↦
      if hW'' : W'' ∈ S'' then f₂.comap '' S' (U' W'' hW'') else ∅
    have hT : ∀ W'' ∈ S'', G''.Covers W'' (T W'') := by
      intro W'' hW''
      have hcov : G''.Covers (f₂.comap (U' W'' hW'')) (f₂.comap '' S' (U' W'' hW'')) :=
        f₂.covers_comap (hS' (U' W'' hW''))
      have heq : f₂.comap (U' W'' hW'') = W'' :=
        ι''.injective ((hf₂ _).trans (hU' W'' hW''))
      rw [heq] at hcov
      simpa only [T, dite_eq_left hW''] using hcov
    refine ⟨⋃ W'' ∈ S'', T W'', G''.transitive hS'' hT, ?_⟩
    intro Z hZ
    simp only [Set.mem_iUnion] at hZ
    obtain ⟨W'', hW'', hZT⟩ := hZ
    simp only [T, dite_eq_left hW''] at hZT
    obtain ⟨Z', hZ', rfl⟩ := hZT
    obtain ⟨U, hU⟩ := hS'G (U' W'' hW'') Z' hZ'
    exact ⟨U, hU.trans (hf₂ Z').symm⟩
  exists_refinement {U V'' S''} hV''U hS'' := by
    classical
    let f₁ := (isFiner h₁).toContinuousMap
    have hf₁ : ι' (f₁.comap U) = ι U := (isFiner h₁).coe_comap U
    obtain ⟨R', hR', hR'S''⟩ := h₂.exists_refinement (hV''U.trans hf₁.symm) hS''
    obtain ⟨R, hR, hRR'⟩ := h₁.exists_refinement hf₁ hR'
    refine ⟨R, hR, fun W hW ↦ ?_⟩
    obtain ⟨W', hW', hWW'⟩ := hRR' W hW
    obtain ⟨W'', hW'', hW'W''⟩ := hR'S'' W' hW'
    exact ⟨W'', hW'', hWW'.trans hW'W''⟩

/-- Slightly finer G-topologies generate the exact same topology on the underlying set `X`. -/
theorem generateFrom_eq {G' : GTopology ι'} {G : GTopology ι} (h : G'.SlightlyFiner G) :
    generateFrom (Set.range ι') = generateFrom (Set.range ι) := by
  apply le_antisymm (isFiner h).generateFrom_le
  rw [le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨V', rfl⟩
  rw [Set.mem_ofPred_eq, G.isOpen_generateFrom_range_iff]
  intro x hx
  obtain ⟨S', hS', hS'G⟩ := h.exists_covers V'
  rw [← G'.union_eq hS'] at hx
  obtain ⟨_, ⟨W', hW', rfl⟩, hxW'⟩ := hx
  obtain ⟨U, hU⟩ := hS'G W' hW'
  exact ⟨U, hU ▸ hxW', hU ▸ ι'.monotone (G'.subset hS' W' hW')⟩

/-- If `G'` is slightly finer than `G`, then `G.finestSlightlyFiner` is slightly finer than `G'`. -/
theorem finestSlightlyFiner_slightlyFiner {G' : GTopology ι'} {G : GTopology ι}
    (h : G'.SlightlyFiner G) :
    G.finestSlightlyFiner.SlightlyFiner G' where
  exists_continuousMap := h.exists_continuousMap_finestSlightlyFiner
  exists_covers V := by
    have htop := G.slightlyFiner_finestSlightlyFiner
    obtain ⟨S, hS, hSG⟩ := htop.exists_covers V
    refine ⟨S, hS, fun W hW ↦ ?_⟩
    obtain ⟨U, hU⟩ := hSG W hW
    exact ⟨(isFiner h).toContinuousMap.comap U, ((isFiner h).coe_comap U).trans hU⟩
  exists_refinement {V' V S} hVV' hS := by
    classical
    obtain ⟨C', hC', hC'G⟩ := h.exists_covers V'
    choose U hU using fun W' (hW' : W' ∈ C') ↦ hC'G W' hW'
    have hsub (W' : B') (hW' : W' ∈ C') : ι (U W' hW') ⊆ (V : Set X) := by
      rw [← generatedOpensEmbedding_apply, hVV', hU W' hW']
      exact ι'.monotone (G'.subset hC' W' hW')
    choose R hR hRS using fun W' (hW' : W' ∈ C') ↦
      ((finestSlightlyFiner_covers_iff G).mp hS).2 (U W' hW') (hsub W' hW')
    let f₁ := (isFiner h).toContinuousMap
    have hf₁ (Z : B) : ι' (f₁.comap Z) = ι Z := (isFiner h).coe_comap Z
    let T : B' → Set B' := fun W' ↦
      if hW' : W' ∈ C' then f₁.comap '' R W' hW' else ∅
    have hT : ∀ W' ∈ C', G'.Covers W' (T W') := by
      intro W' hW'
      have hcov : G'.Covers (f₁.comap (U W' hW')) (f₁.comap '' R W' hW') :=
        f₁.covers_comap (hR W' hW')
      have heq : f₁.comap (U W' hW') = W' :=
        ι'.injective ((hf₁ _).trans (hU W' hW'))
      rw [heq] at hcov
      simpa only [T, dite_eq_left hW'] using hcov
    refine ⟨⋃ W' ∈ C', T W', G'.transitive hC' hT, ?_⟩
    intro Z' hZ'
    simp only [Set.mem_iUnion] at hZ'
    obtain ⟨W', hW', hZT⟩ := hZ'
    simp only [T, dite_eq_left hW'] at hZT
    obtain ⟨Z, hZ, rfl⟩ := hZT
    obtain ⟨W₀, hW₀, hZW₀⟩ := hRS W' hW' Z hZ
    exact ⟨W₀, hW₀,
      (hf₁ Z).trans_subset (hZW₀.trans (generatedOpensEmbedding_apply W₀).symm.subset)⟩

end SlightlyFiner

end SlightlyFiner

section Homeomorph

variable {X : Type u} {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}
  {Y : Type u'} {B' : Type v'} [SemilatticeInf B'] [OrderTop B'] {ι' : B' ↪o Set Y}
  {Z : Type u''} {B'' : Type v''} [SemilatticeInf B''] [OrderTop B''] {ι'' : B'' ↪o Set Z}

/-- A homeomorphism between spaces equipped with G-topologies: a pair of mutually inverse
continuous maps of G-topologies.

This is the G-topology counterpart of `_root_.Homeomorph` (`X ≃ₜ Y`), paralleling
`TauCeti.GTopology.ContinuousMap` (G-topologies are not `TopologicalSpace`s) and agreeing with
`X ≃ₜ Y` on `GTopology.topological` via `Homeomorph.topologicalEquiv`. -/
structure Homeomorph (G : GTopology ι) (G' : GTopology ι') where
  /-- The forward continuous map of G-topologies. -/
  toContinuousMap : G.ContinuousMap G'
  /-- The inverse continuous map of G-topologies. -/
  invContinuousMap : G'.ContinuousMap G
  /-- The inverse map is a left inverse to the forward map. -/
  left_inv : Function.LeftInverse invContinuousMap toContinuousMap
  /-- The inverse map is a right inverse to the forward map. -/
  right_inv : Function.RightInverse invContinuousMap toContinuousMap

namespace Homeomorph

variable {G : GTopology ι} {G' : GTopology ι'} {G'' : GTopology ι''}

/-- The underlying bijection `X ≃ Y` of a homeomorphism of G-topologies. -/
def toEquiv (e : Homeomorph G G') : X ≃ Y where
  toFun := e.toContinuousMap
  invFun := e.invContinuousMap
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- A homeomorphism of G-topologies is uniquely determined by its underlying bijection `X ≃ Y`. -/
theorem toEquiv_injective : Function.Injective (toEquiv : Homeomorph G G' → (X ≃ Y)) := by
  rintro ⟨f₁, g₁, _, _⟩ ⟨f₂, g₂, _, _⟩ h
  have hf : f₁ = f₂ := TauCeti.GTopology.ContinuousMap.ext fun x ↦ Equiv.congr_fun h x
  have hg : g₁ = g₂ :=
    TauCeti.GTopology.ContinuousMap.ext fun y ↦ congrArg (fun e : X ≃ Y ↦ e.symm y) h
  subst hf hg
  rfl

/-- Homeomorphisms of G-topologies implement `EquivLike`. -/
instance instEquivLike : EquivLike (Homeomorph G G') X Y where
  coe e := e.toContinuousMap
  inv e := e.invContinuousMap
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁
    cases e₂
    congr
    · exact TauCeti.GTopology.ContinuousMap.ext (congrFun h₁)
    · exact TauCeti.GTopology.ContinuousMap.ext (congrFun h₂)

/-- Two homeomorphisms of G-topologies are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : Homeomorph G G'} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The coercion of a constructed `Homeomorph` to a function is its forward map. -/
@[simp] theorem coe_mk (f : G.ContinuousMap G') (g : G'.ContinuousMap G) (hl) (hr) :
    ⇑(⟨f, g, hl, hr⟩ : Homeomorph G G') = f := (rfl)

/-- Evaluating `e.toContinuousMap` at `x` agrees with evaluating `e` at `x`. -/
@[simp, grind =]
theorem toContinuousMap_eval (e : Homeomorph G G') (x : X) : e.toContinuousMap x = e x := (rfl)

/-- Coercing `e.toContinuousMap` to a function coincides with coercing `e`. -/
@[simp] theorem coe_toContinuousMap_eq (e : Homeomorph G G') : ⇑e.toContinuousMap = e := (rfl)

/-- Coercing `e.toEquiv` to a function coincides with coercing `e`. -/
@[simp] theorem coe_toEquiv (e : Homeomorph G G') : ⇑e.toEquiv = e := (rfl)

/-- The identity homeomorphism of a G-topology. -/
protected def refl (G : GTopology ι) : Homeomorph G G where
  toContinuousMap := TauCeti.GTopology.ContinuousMap.id G
  invContinuousMap := TauCeti.GTopology.ContinuousMap.id G
  left_inv _ := by simp
  right_inv _ := by simp

/-- The inverse homeomorphism of a homeomorphism of G-topologies. -/
@[symm] protected def symm (e : Homeomorph G G') : Homeomorph G' G where
  toContinuousMap := e.invContinuousMap
  invContinuousMap := e.toContinuousMap
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition of homeomorphisms of G-topologies. -/
@[trans]
protected def trans (e₁ : Homeomorph G G') (e₂ : Homeomorph G' G'') : Homeomorph G G'' where
  toContinuousMap := e₂.toContinuousMap.comp e₁.toContinuousMap
  invContinuousMap := e₁.invContinuousMap.comp e₂.invContinuousMap
  left_inv x := by
    simp only [TauCeti.GTopology.ContinuousMap.coe_comp, Function.comp_apply]
    rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by
    simp only [TauCeti.GTopology.ContinuousMap.coe_comp, Function.comp_apply]
    rw [e₁.right_inv, e₂.right_inv]

/-- The identity homeomorphism acts as the identity function. -/
@[simp, grind =] theorem refl_apply (x : X) : Homeomorph.refl G x = x := by
  change TauCeti.GTopology.ContinuousMap.id G x = x; simp

/-- Taking the inverse of a homeomorphism twice recovers the original homeomorphism. -/
@[simp, grind =] theorem symm_symm (e : Homeomorph G G') : e.symm.symm = e := (rfl)

/-- The forward continuous map of `e.symm` is `e.invContinuousMap`. -/
@[simp] theorem symm_toContinuousMap (e : Homeomorph G G') :
    e.symm.toContinuousMap = e.invContinuousMap := (rfl)

/-- The inverse continuous map of `e.symm` is `e.toContinuousMap`. -/
@[simp] theorem symm_invContinuousMap (e : Homeomorph G G') :
    e.symm.invContinuousMap = e.toContinuousMap := (rfl)

/-- Evaluating `e.invContinuousMap` at `y` agrees with evaluating `e.symm` at `y`. -/
@[simp, grind =]
theorem invContinuousMap_apply (e : Homeomorph G G') (y : Y) : e.invContinuousMap y = e.symm y :=
  (rfl)

/-- The inverse of the identity homeomorphism is the identity homeomorphism. -/
@[simp, grind =] theorem symm_refl : (Homeomorph.refl G).symm = Homeomorph.refl G := (rfl)

/-- Pointwise evaluation of a composite homeomorphism `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : Homeomorph G G') (e₂ : Homeomorph G' G'') (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := by
  change (e₂.toContinuousMap.comp e₁.toContinuousMap) x = e₂ (e₁ x); simp

/-- Precomposing a homeomorphism with `Homeomorph.refl` is the identity. -/
@[simp, grind =]
theorem refl_trans (e : Homeomorph G G') : (Homeomorph.refl G).trans e = e := by ext x; simp

/-- Postcomposing a homeomorphism with `Homeomorph.refl` is the identity. -/
@[simp, grind =]
theorem trans_refl (e : Homeomorph G G') : e.trans (Homeomorph.refl G') = e := by ext x; simp

/-- Left-inverse cancellation `e.symm (e x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (e : Homeomorph G G') (x : X) : e.symm (e x) = x :=
  e.left_inv x

/-- Right-inverse cancellation `e (e.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (e : Homeomorph G G') (y : Y) : e (e.symm y) = y :=
  e.right_inv y

/-- Composing `e.invContinuousMap` after `e.toContinuousMap` yields the identity continuous map. -/
@[simp, grind =] theorem invContinuousMap_comp_toContinuousMap (e : Homeomorph G G') :
    e.invContinuousMap.comp e.toContinuousMap = TauCeti.GTopology.ContinuousMap.id G :=
  TauCeti.GTopology.ContinuousMap.ext fun x ↦ by simp

/-- Composing `e.toContinuousMap` after `e.invContinuousMap` yields the identity continuous map. -/
@[simp, grind =] theorem toContinuousMap_comp_invContinuousMap (e : Homeomorph G G') :
    e.toContinuousMap.comp e.invContinuousMap = TauCeti.GTopology.ContinuousMap.id G' :=
  TauCeti.GTopology.ContinuousMap.ext fun y ↦ by simp

private lemma inv_comap_to_comap (e : Homeomorph G G') (V : B') :
    e.invContinuousMap.comap (e.toContinuousMap.comap V) = V := by
  have h := congrFun (congrArg ContinuousMap.comap e.toContinuousMap_comp_invContinuousMap) V
  simpa only [ContinuousMap.comap_comp, Function.comp_apply, ContinuousMap.comap_id, id_eq]
    using h

private lemma to_comap_inv_comap (e : Homeomorph G G') (U : B) :
    e.toContinuousMap.comap (e.invContinuousMap.comap U) = U := by
  have h := congrFun (congrArg ContinuousMap.comap e.invContinuousMap_comp_toContinuousMap) U
  simpa only [ContinuousMap.comap_comp, Function.comp_apply, ContinuousMap.comap_id, id_eq]
    using h

/-- A homeomorphism of G-topologies induces an order isomorphism between the lattices of
admissible opens `B' ≃o B` via preimage. -/
def comapOrderIso (e : Homeomorph G G') : B' ≃o B where
  toFun := e.toContinuousMap.comap
  invFun := e.invContinuousMap.comap
  left_inv := e.inv_comap_to_comap
  right_inv := e.to_comap_inv_comap
  map_rel_iff' {V W} := by
    change e.toContinuousMap.comap V ≤ e.toContinuousMap.comap W ↔ V ≤ W
    constructor
    · intro h
      have h' := e.invContinuousMap.monotone_comap h
      rwa [e.inv_comap_to_comap, e.inv_comap_to_comap] at h'
    · exact fun h ↦ e.toContinuousMap.monotone_comap h

/-- Applying `e.comapOrderIso` to `V` yields `e.toContinuousMap.comap V`. -/
@[simp, grind =] theorem comapOrderIso_apply (e : Homeomorph G G') (V : B') :
    e.comapOrderIso V = e.toContinuousMap.comap V := (rfl)

/-- Applying `e.comapOrderIso.symm` to `U` yields `e.invContinuousMap.comap U`. -/
@[simp, grind =] theorem comapOrderIso_symm_apply (e : Homeomorph G G') (U : B) :
    e.comapOrderIso.symm U = e.invContinuousMap.comap U := (rfl)

/-- The order isomorphism induced by `Homeomorph.refl G` is `OrderIso.refl B`. -/
@[simp, grind =] theorem comapOrderIso_refl (G : GTopology ι) :
    (Homeomorph.refl G).comapOrderIso = OrderIso.refl B :=
  DFunLike.ext _ _ fun U ↦ by
    change (TauCeti.GTopology.ContinuousMap.id G).comap U = U
    simp

/-- The order isomorphism induced by `e.symm` is `e.comapOrderIso.symm`. -/
@[simp, grind =] theorem comapOrderIso_symm (e : Homeomorph G G') :
    e.symm.comapOrderIso = e.comapOrderIso.symm := (rfl)

/-- Contravariant functoriality of `comapOrderIso` under composition of homeomorphisms. -/
@[simp, grind =] theorem comapOrderIso_trans (e₁ : Homeomorph G G') (e₂ : Homeomorph G' G'') :
    (e₁.trans e₂).comapOrderIso = e₂.comapOrderIso.trans e₁.comapOrderIso :=
  DFunLike.ext _ _ fun W ↦ by
    change (e₂.toContinuousMap.comp e₁.toContinuousMap).comap W =
      e₁.toContinuousMap.comap (e₂.toContinuousMap.comap W)
    simp

/-- Preimage under `comapOrderIso` transports `V : B'` to `e ⁻¹' ι' V` as a subset of `X`. -/
@[grind =] theorem coe_comapOrderIso (e : Homeomorph G G') (V : B') :
    ι (e.comapOrderIso V) = e ⁻¹' ι' V := e.toContinuousMap.coe_comap V

/-- The inverse of `comapOrderIso` transports an admissible open `U : B` to its forward image
`e '' ι U` as a subset of `Y`. -/
@[grind =] theorem coe_comapOrderIso_symm_eq_image (e : Homeomorph G G') (U : B) :
    ι' (e.comapOrderIso.symm U) = e '' ι U := by
  rw [comapOrderIso_symm_apply, e.invContinuousMap.coe_comap]
  ext y
  simp only [invContinuousMap_apply, Set.mem_preimage, Set.mem_image]
  constructor
  · intro hy
    exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

/-- A family `S` covers `V` in `G'` if and only if its preimage family covers `e.comapOrderIso V`
in `G`. -/
theorem covers_iff (e : Homeomorph G G') {V : B'} {S : Set B'} :
    G'.Covers V S ↔ G.Covers (e.comapOrderIso V) (e.comapOrderIso '' S) := by
  constructor
  · exact e.toContinuousMap.covers_comap
  · intro h
    have h' := e.invContinuousMap.covers_comap h
    have hV : e.invContinuousMap.comap (e.comapOrderIso V) = V :=
      e.comapOrderIso.left_inv V
    have hS : e.invContinuousMap.comap '' (e.comapOrderIso '' S) = S := by
      rw [Set.image_image]
      convert Set.image_id S
      exact e.comapOrderIso.left_inv _
    rwa [hV, hS] at h'

private lemma saturated_map (f : Homeomorph G G') (hG : G.Saturated) : G'.Saturated := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨U₀, hU₀⟩ := hG.empty_mem_range
    refine ⟨f.comapOrderIso.symm U₀, ?_⟩
    rw [f.coe_comapOrderIso_symm_eq_image, hU₀, Set.image_empty]
  · intro V S hS T hTV hTS
    have hpre : (f ⁻¹' T) ⊆ ι (f.comapOrderIso V) := by
      rw [f.coe_comapOrderIso]
      exact Set.preimage_mono hTV
    have hinter : ∀ W₁ ∈ f.comapOrderIso '' S, (f ⁻¹' T) ∩ ι W₁ ∈ Set.range ι := by
      rintro _ ⟨W, hW, rfl⟩
      obtain ⟨Z, hZ⟩ := hTS W hW
      refine ⟨f.comapOrderIso Z, ?_⟩
      rw [f.coe_comapOrderIso, hZ, Set.preimage_inter, f.coe_comapOrderIso]
    obtain ⟨U, hU⟩ := hG.mem_range_of_covers (f.toContinuousMap.covers_comap hS) (f ⁻¹' T)
      hpre hinter
    refine ⟨f.comapOrderIso.symm U, ?_⟩
    rw [f.coe_comapOrderIso_symm_eq_image, hU]
    exact f.toEquiv.image_preimage T
  · intro V S R hS hR hRS
    rw [f.covers_iff]
    refine hG.covers_of_refinement ?_ (f.toContinuousMap.covers_comap hR) ?_
    · rw [Set.image_image]
      calc
        ⋃₀ ((fun W ↦ ι (f.comapOrderIso W)) '' S)
            = ⋃₀ ((fun W ↦ f ⁻¹' ι' W) '' S) :=
              congrArg Set.sUnion (Set.image_congr fun W _ ↦ f.coe_comapOrderIso W)
        _ = f ⁻¹' ⋃₀ (ι' '' S) := by ext x; simp
        _ = f ⁻¹' ι' V := by rw [hS]
        _ = ι (f.comapOrderIso V) := (f.coe_comapOrderIso V).symm
    · rintro _ ⟨W, hW, rfl⟩
      obtain ⟨W', hW', hWW'⟩ := hRS W hW
      exact ⟨f.comapOrderIso W', ⟨W', hW', rfl⟩, f.comapOrderIso.monotone hWW'⟩

/-- Saturation (conditions (G0)–(G2)) is invariant under homeomorphisms of G-topologies. -/
theorem saturated_iff (e : Homeomorph G G') : G.Saturated ↔ G'.Saturated :=
  ⟨e.saturated_map, e.symm.saturated_map⟩

/-- Non-tautology witness for `Homeomorph`: on any nontrivial topological space `X`, the
identity-only G-topology on `Opens X` is not homeomorphic to `topological X`. -/
theorem isEmpty_indiscreteCovers_topological (X : Type u) [TopologicalSpace X] [Nontrivial X] :
    IsEmpty (Homeomorph (indiscreteCovers (opensEmbedding X) (topological X).map_top
      (topological X).map_inf) (topological X)) :=
  ⟨fun e ↦ not_saturated_indiscreteCovers_opens (e.saturated_iff.mpr (saturated_topological X))⟩

/-- Two mutually finer G-topologies on the same space `X` are homeomorphic via the identity map. -/
noncomputable def ofIsFiner {B₂ : Type*} [SemilatticeInf B₂] [OrderTop B₂] {ι₂ : B₂ ↪o Set X}
    {G₂ : GTopology ι₂} (h₁ : IsFiner G₂ G) (h₂ : IsFiner G G₂) : Homeomorph G₂ G where
  toContinuousMap := h₁.toContinuousMap
  invContinuousMap := h₂.toContinuousMap
  left_inv x := by simp
  right_inv x := by simp

/-- Pointwise evaluation of `ofIsFiner` is the identity on `X`. -/
@[simp, grind =]
theorem ofIsFiner_apply {B₂ : Type*} [SemilatticeInf B₂] [OrderTop B₂] {ι₂ : B₂ ↪o Set X}
    {G₂ : GTopology ι₂} (h₁ : IsFiner G₂ G) (h₂ : IsFiner G G₂) (x : X) :
    ofIsFiner h₁ h₂ x = x := h₁.toContinuousMap_apply x

end Homeomorph

section FinestSlightlyFinerHomeomorph

variable {G : GTopology ι}

/-- If `G₂` is slightly finer than `G`, their finest slightly finer G-topologies are homeomorphic
via the identity map of `X`. -/
noncomputable def SlightlyFiner.finestSlightlyFinerHomeomorph
    {B₂ : Type*} [SemilatticeInf B₂] [OrderTop B₂] {ι₂ : B₂ ↪o Set X} {G₂ : GTopology ι₂}
    (h : G₂.SlightlyFiner G) :
    Homeomorph G₂.finestSlightlyFiner G.finestSlightlyFiner :=
  Homeomorph.ofIsFiner
    (SlightlyFiner.finestSlightlyFiner_slightlyFiner h).exists_continuousMap_finestSlightlyFiner
    (SlightlyFiner.trans G₂.slightlyFiner_finestSlightlyFiner
      h).exists_continuousMap_finestSlightlyFiner

/-- Pointwise evaluation of `SlightlyFiner.finestSlightlyFinerHomeomorph` is the identity on `X`. -/
@[simp, grind =] theorem SlightlyFiner.finestSlightlyFinerHomeomorph_apply
    {B₂ : Type*} [SemilatticeInf B₂] [OrderTop B₂] {ι₂ : B₂ ↪o Set X} {G₂ : GTopology ι₂}
    (h : G₂.SlightlyFiner G) (x : X) :
    SlightlyFiner.finestSlightlyFinerHomeomorph h x = x := Homeomorph.ofIsFiner_apply _ _ x

/-- Taking `finestSlightlyFiner` is idempotent up to canonical identity homeomorphism. -/
noncomputable def finestSlightlyFinerIdempotentHomeomorph (G : GTopology ι) :
    Homeomorph G.finestSlightlyFiner.finestSlightlyFiner G.finestSlightlyFiner :=
  SlightlyFiner.finestSlightlyFinerHomeomorph G.slightlyFiner_finestSlightlyFiner

/-- Pointwise evaluation of `finestSlightlyFinerIdempotentHomeomorph` is the identity on `X`. -/
@[simp, grind =] theorem finestSlightlyFinerIdempotentHomeomorph_apply (G : GTopology ι) (x : X) :
    finestSlightlyFinerIdempotentHomeomorph G x = x :=
  SlightlyFiner.finestSlightlyFinerHomeomorph_apply _ x

end FinestSlightlyFinerHomeomorph

namespace Homeomorph

section SiteAndSheaves

variable {G : GTopology ι} {G' : GTopology ι'}

/-- The equivalence of admissible-open categories `B' ≌ B` induced by a homeomorphism `e` of
G-topologies. -/
def siteEquivalence (e : Homeomorph G G') : B' ≌ B := e.comapOrderIso.equivalence

/-- The forward functor of `siteEquivalence` coincides with the preimage functor of the forward
continuous map. -/
theorem siteEquivalence_functor (e : Homeomorph G G') :
    e.siteEquivalence.functor = e.toContinuousMap.comapFunctor :=
  CategoryTheory.Functor.ext (fun _ ↦ by simp [siteEquivalence])
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The inverse functor of `siteEquivalence` coincides with the preimage functor of the inverse
continuous map. -/
theorem siteEquivalence_inverse (e : Homeomorph G G') :
    e.siteEquivalence.inverse = e.invContinuousMap.comapFunctor :=
  CategoryTheory.Functor.ext (fun _ ↦ by simp [siteEquivalence])
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The forward preimage functor of a homeomorphism exhibits `B'` as a dense subsite of `B`. -/
instance isDenseSubsite_comapFunctor (e : Homeomorph G G') :
    e.toContinuousMap.comapFunctor.IsDenseSubsite
      G'.grothendieckTopology G.grothendieckTopology := by
  have hfull : e.toContinuousMap.comapFunctor.Full := by
    rw [← e.siteEquivalence_functor]
    infer_instance
  have hfaith : e.toContinuousMap.comapFunctor.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have hcd : e.toContinuousMap.comapFunctor.IsCoverDense G.grothendieckTopology := by
    rw [← e.siteEquivalence_functor]
    infer_instance
  refine { functorPushforward_mem_iff := fun {V R} ↦ ⟨fun hR ↦ ?_, fun hR ↦
    e.toContinuousMap.coverPreserving_comapFunctor.cover_preserve hR⟩ }
  have hpush := e.invContinuousMap.coverPreserving_comapFunctor.cover_preserve hR
  obtain ⟨S, hS, hSR⟩ := (mem_grothendieckTopology_iff G').mp hpush
  have hV : e.invContinuousMap.comapFunctor.obj (e.toContinuousMap.comapFunctor.obj V) = V := by
    simpa using e.comapOrderIso.left_inv V
  have hS' : G'.Covers V S := by rwa [hV] at hS
  refine (mem_grothendieckTopology_iff G').mpr ⟨S, hS', fun W f hW ↦ ?_⟩
  have hWmem : W ∈ S := (coverPresieve_apply S f).mp hW
  obtain ⟨U, g, k, hg, -⟩ :=
    hSR W (homOfLE (hV.symm ▸ leOfHom f)) ((coverPresieve_apply S _).mpr hWmem)
  obtain ⟨Z, a, b, ha, -⟩ := hg
  have hWZ : W ≤ Z := by
    have hWU : W ≤ e.invContinuousMap.comap U := by simpa using leOfHom k
    have hUZ : U ≤ e.toContinuousMap.comap Z := by simpa using leOfHom b
    calc
      W ≤ e.invContinuousMap.comap U := hWU
      _ ≤ e.invContinuousMap.comap (e.toContinuousMap.comap Z) :=
          e.invContinuousMap.monotone_comap hUZ
      _ = Z := e.comapOrderIso.left_inv Z
  simpa only [Subsingleton.elim f (homOfLE hWZ ≫ a)] using R.downward_closed ha (homOfLE hWZ)

/-- The forward functor of `siteEquivalence` exhibits `B'` as a dense subsite of `B`. -/
instance isDenseSubsite_siteEquivalence_functor (e : Homeomorph G G') :
    e.siteEquivalence.functor.IsDenseSubsite
      G'.grothendieckTopology G.grothendieckTopology := by
  rw [e.siteEquivalence_functor]
  infer_instance

/-- The inverse functor of `siteEquivalence` exhibits `B` as a dense subsite of `B'`. -/
instance isDenseSubsite_siteEquivalence_inverse (e : Homeomorph G G') :
    e.siteEquivalence.inverse.IsDenseSubsite
      G.grothendieckTopology G'.grothendieckTopology := by
  rw [e.siteEquivalence_inverse]
  exact e.symm.isDenseSubsite_comapFunctor

/-- Equivalence of sheaf categories `Sheaf G A ≌ Sheaf G' A` induced by a homeomorphism `e` of
G-topologies via `CategoryTheory.Equivalence.sheafCongr`, with no extra limit assumptions on `A`. -/
noncomputable def sheafEquiv (e : Homeomorph G G') (A : Type w) [Category.{w'} A] :
    Sheaf G.grothendieckTopology A ≌ Sheaf G'.grothendieckTopology A :=
  have : e.siteEquivalence.symm.inverse.IsDenseSubsite
      G'.grothendieckTopology G.grothendieckTopology :=
    e.isDenseSubsite_siteEquivalence_functor
  e.siteEquivalence.symm.sheafCongr G.grothendieckTopology G'.grothendieckTopology A

/-- The underlying presheaf of `(e.sheafEquiv A).functor.obj F` is pullback along
`e.siteEquivalence.functor`. -/
@[simp] theorem sheafEquiv_functor_obj_obj (e : Homeomorph G G') {A : Type w} [Category.{w'} A]
    (F : Sheaf G.grothendieckTopology A) :
    ((e.sheafEquiv A).functor.obj F).obj = e.siteEquivalence.functor.op ⋙ F.obj := (rfl)

/-- The underlying presheaf of `(e.sheafEquiv A).inverse.obj F` is pullback along
`e.siteEquivalence.inverse`. -/
@[simp] theorem sheafEquiv_inverse_obj_obj (e : Homeomorph G G') {A : Type w} [Category.{w'} A]
    (F : Sheaf G'.grothendieckTopology A) :
    ((e.sheafEquiv A).inverse.obj F).obj = e.siteEquivalence.inverse.op ⋙ F.obj := (rfl)

private lemma isIso_stalkPushforward_of_eq_id {k : G.ContinuousMap G}
    (hk : k = TauCeti.GTopology.ContinuousMap.id G) {A : Type w} [Category.{w'} A]
    [HasColimitsOfSize.{v, v} A] (P : Bᵒᵖ ⥤ A) (x : X) :
    IsIso (k.stalkPushforward P x) := by
  subst hk
  rw [ContinuousMap.stalkPushforward_id]
  infer_instance

private lemma isIso_comp_stalkPushforward (e : Homeomorph G G') {A : Type w} [Category.{w'} A]
    [HasColimitsOfSize.{v, v} A] [HasColimitsOfSize.{v', v'} A] (P : Bᵒᵖ ⥤ A) (x : X) :
    IsIso (e.invContinuousMap.stalkPushforward (e.toContinuousMap.comapFunctor.op ⋙ P) (e x) ≫
      e.toContinuousMap.stalkPushforward P x) := by
  have hcomp : IsIso ((e.invContinuousMap.comp e.toContinuousMap).stalkPushforward P x) :=
    isIso_stalkPushforward_of_eq_id e.invContinuousMap_comp_toContinuousMap P x
  rw [ContinuousMap.stalkPushforward_comp, isIso_comp_left_iff, isIso_comp_left_iff] at hcomp
  exact hcomp

private lemma mono_stalkPushforward_of_eq {y x : X} (hy : y = x) (e : Homeomorph G G')
    {A : Type w} [Category.{w'} A] [HasColimitsOfSize.{v, v} A] [HasColimitsOfSize.{v', v'} A]
    {Q P : Bᵒᵖ ⥤ A} (hQP : Q = P) (hm : Mono (e.toContinuousMap.stalkPushforward Q y)) :
    Mono (e.toContinuousMap.stalkPushforward P x) := by
  subst hy hQP
  exact hm

/-- For a homeomorphism `e : Homeomorph G G'` of G-topologies, a presheaf `P : Bᵒᵖ ⥤ A`, and a
point `x : X`, the direct-image stalk map `e.toContinuousMap.stalkPushforward P x` is an
isomorphism. -/
theorem isIso_stalkPushforward (e : Homeomorph G G') {A : Type w} [Category.{w'} A]
    [HasColimitsOfSize.{v, v} A] [HasColimitsOfSize.{v', v'} A] (P : Bᵒᵖ ⥤ A) (x : X) :
    IsIso (e.toContinuousMap.stalkPushforward P x) := by
  have := isIso_comp_stalkPushforward e P x
  let g :=
    inv (e.invContinuousMap.stalkPushforward (e.toContinuousMap.comapFunctor.op ⋙ P) (e x) ≫
        e.toContinuousMap.stalkPushforward P x) ≫
      e.invContinuousMap.stalkPushforward (e.toContinuousMap.comapFunctor.op ⋙ P) (e x)
  have hgf : g ≫ e.toContinuousMap.stalkPushforward P x = 𝟙 _ := by simp [g, Category.assoc]
  have : IsIso (e.toContinuousMap.stalkPushforward
      (e.invContinuousMap.comapFunctor.op ⋙ e.toContinuousMap.comapFunctor.op ⋙ P)
      (e.symm (e x)) ≫
      e.symm.toContinuousMap.stalkPushforward (e.toContinuousMap.comapFunctor.op ⋙ P) (e x)) :=
    isIso_comp_stalkPushforward e.symm (e.toContinuousMap.comapFunctor.op ⋙ P) (e x)
  have hmono₀ : Mono (e.toContinuousMap.stalkPushforward
      (e.invContinuousMap.comapFunctor.op ⋙ e.toContinuousMap.comapFunctor.op ⋙ P)
      (e.symm (e x))) :=
    mono_of_mono _
      (e.symm.toContinuousMap.stalkPushforward (e.toContinuousMap.comapFunctor.op ⋙ P) (e x))
  have hP : e.invContinuousMap.comapFunctor.op ⋙ e.toContinuousMap.comapFunctor.op ⋙ P = P := by
    change (e.invContinuousMap.comapFunctor ⋙ e.toContinuousMap.comapFunctor).op ⋙ P =
      (𝟭 B).op ⋙ P
    rw [← ContinuousMap.comapFunctor_comp, e.invContinuousMap_comp_toContinuousMap,
      ContinuousMap.comapFunctor_id]
  have hmono : Mono (e.toContinuousMap.stalkPushforward P x) :=
    mono_stalkPushforward_of_eq (e.symm_apply_apply x) e hP hmono₀
  exact ⟨⟨g, (cancel_mono (e.toContinuousMap.stalkPushforward P x)).mp
    (by simp [Category.assoc, hgf]), hgf⟩⟩

end SiteAndSheaves

section Topological

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Equivalence between ordinary topological homeomorphisms `X ≃ₜ Y` and homeomorphisms of the
associated G-topologies `topological X` and `topological Y`. -/
def topologicalEquiv : (X ≃ₜ Y) ≃ Homeomorph (topological X) (topological Y) where
  toFun h :=
    { toContinuousMap := ContinuousMap.ofContinuousMap ⟨h, h.continuous⟩
      invContinuousMap := ContinuousMap.ofContinuousMap ⟨h.symm, h.continuous_symm⟩
      left_inv x := by simp
      right_inv y := by simp }
  invFun e := ⟨e.toEquiv, e.toContinuousMap.continuous, e.invContinuousMap.continuous⟩
  left_inv h := by
    ext x
    change (ContinuousMap.ofContinuousMap ⟨h, h.continuous⟩) x = h x
    simp
  right_inv e := by
    ext x
    simp only [coe_mk, ContinuousMap.coe_ofContinuousMap]
    rfl

/-- Evaluating `topologicalEquiv h` at `x` agrees with `h x`. -/
@[simp, grind =] theorem topologicalEquiv_apply (h : X ≃ₜ Y) (x : X) :
    topologicalEquiv h x = h x := by simp [topologicalEquiv]

/-- Evaluating `topologicalEquiv.symm e` at `x` agrees with `e x`. -/
@[simp, grind =]
theorem topologicalEquiv_symm_apply (e : Homeomorph (topological X) (topological Y)) (x : X) :
    topologicalEquiv.symm e x = e x := (rfl)

/-- `topologicalEquiv` sends the identity topological homeomorphism to `Homeomorph.refl`. -/
@[simp, grind =] theorem topologicalEquiv_refl :
    topologicalEquiv (_root_.Homeomorph.refl X) = Homeomorph.refl (topological X) := by ext x; simp

/-- `topologicalEquiv` commutes with inverses. -/
@[simp, grind =] theorem topologicalEquiv_symm (h : X ≃ₜ Y) :
    topologicalEquiv h.symm = (topologicalEquiv h).symm := by ext y; rfl

/-- `topologicalEquiv` commutes with composition. -/
@[simp, grind =] theorem topologicalEquiv_trans [TopologicalSpace Z] (h₁ : X ≃ₜ Y) (h₂ : Y ≃ₜ Z) :
    topologicalEquiv (h₁.trans h₂) = (topologicalEquiv h₁).trans (topologicalEquiv h₂) := by
  ext x
  simp

end Topological

end Homeomorph

end Homeomorph

end PaperLib.GTopology
