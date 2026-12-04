/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedMultipartite.DeltaSet
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.SetTheory.Cardinal.PartitionCalculus

/-!
# Morphism-Extension Homogeneity, Cones, Ages, and Infinite Degrees

Foundational theory of morphism-extension homogeneity classes for simple graphs on
canonical Mathlib `SimpleGraph` carriers:

1. **Extended-natural independence number**: `SimpleGraph.indepNumENat` in `ℕ∞` with
   finite-witness and `IndepSetFree` characterizations, `indepNum` agreement, embedding
   monotonicity, isomorphism invariance, and `⊥`/`⊤` evaluations.
2. **Monomorphisms, bimorphisms, and bimorphism-equivalence**: `SimpleGraph.IsMonomorphism`,
   `SimpleGraph.IsBimorphism`, `SimpleGraph.IsBimorphismEquiv`, equivalence-relation API,
   complement reversal, independence-number invariance, and spanning-subgraph characterization.
3. **Morphism-extension homogeneity classes**: `SimpleGraph.IsHHHomogeneous`,
   `SimpleGraph.IsMHHomogeneous`, `SimpleGraph.IsMBHomogeneous`, `SimpleGraph.IsIHHomogeneous`,
   `SimpleGraph.IsIAHomogeneous`, inclusion chain, `Iso` transport, finite-domain extension, and
   `⊤`/`⊥`/bipartite/multipartite-complement benchmarks.
4. **Cones, co-cones, and graph age**: `SimpleGraph.HasConeProperty`,
   `SimpleGraph.HasCoConeProperty`, complement duality, infinity bounds, `SimpleGraph.Age` with
   the surjective-homomorphism partial order, `SimpleGraph.ageOfFinset`, `SimpleGraph.ageCones`,
   and `SimpleGraph.ageNoCones`.
5. **Structural consequences of `HH`-homogeneity**: closedness under common-neighborhood induction,
   componentwise `edist ≤ 2` bound, uniform infinite-degree dichotomy and connectedness criterion,
   age-cone characterization on countable graphs, and infinite cliques in realizable cones.

## Main declarations

- `SimpleGraph.indepNumENat`, `SimpleGraph.le_indepNumENat_iff`, `SimpleGraph.indepNumENat_le_iff`,
  `SimpleGraph.indepNumENat_eq_top_iff`, `SimpleGraph.indepNumENat_lt_top_iff`,
  `SimpleGraph.indepNumENat_eq_natCast_of_ne_top`, `SimpleGraph.Embedding.indepNumENat_le`,
  `SimpleGraph.Iso.indepNumENat_eq`, `SimpleGraph.indepNumENat_of_isEmpty`,
  `SimpleGraph.indepNumENat_bot`, `SimpleGraph.indepNumENat_top`.
- `SimpleGraph.IsMonomorphism`, `SimpleGraph.IsBimorphism`, `SimpleGraph.IsBimorphismEquiv`,
  `SimpleGraph.IsBimorphism.isMonomorphism`, `SimpleGraph.isBimorphismEquiv_refl`,
  `SimpleGraph.IsBimorphismEquiv.symm`, `SimpleGraph.IsBimorphismEquiv.trans`,
  `SimpleGraph.Iso.isBimorphismEquiv`, `SimpleGraph.exists_isBimorphism_compl_of`,
  `SimpleGraph.isBimorphismEquiv_compl_iff`, `SimpleGraph.exists_isBimorphism_iff_exists_le_iso`,
  `SimpleGraph.IsBimorphism.indepNumENat_le`, `SimpleGraph.IsBimorphismEquiv.indepNumENat_eq`.
- `SimpleGraph.IsHHHomogeneous`, `SimpleGraph.IsMHHomogeneous`, `SimpleGraph.IsMBHomogeneous`,
  `SimpleGraph.IsIHHomogeneous`, `SimpleGraph.IsIAHomogeneous`, inclusion theorems, `Iso`
  transport, `SimpleGraph.IsHHHomogeneous.exists_hom_of_finite`,
  `SimpleGraph.isIAHomogeneous_top`, `SimpleGraph.isHHHomogeneous_top`,
  `SimpleGraph.isIAHomogeneous_bot`, `SimpleGraph.isHHHomogeneous_bot`.
- `SimpleGraph.HasConeProperty`, `SimpleGraph.HasCoConeProperty`,
  `SimpleGraph.hasCoConeProperty_iff_hasConeProperty_compl`, `SimpleGraph.Iso.hasConeProperty_iff`,
  `SimpleGraph.Iso.hasCoConeProperty_iff`, `SimpleGraph.HasConeProperty.infinite_vertex`,
  `SimpleGraph.HasConeProperty.infinite_neighborSet`.
- `SimpleGraph.Age`, `SimpleGraph.Age.mk`, `SimpleGraph.Age.exists_rep`,
  `SimpleGraph.Age.mk_eq_mk_iff`, `SimpleGraph.Age.mk_le_mk_iff`,
  `SimpleGraph.instPartialOrderAge`, `SimpleGraph.ageOfFinset`, `SimpleGraph.ageCones`,
  `SimpleGraph.ageNoCones`, `SimpleGraph.ageCones_union_ageNoCones`,
  `SimpleGraph.ageOfFinset_mem_ageCones_iff`,
  `SimpleGraph.isUpperSet_ageCones_iff_isLowerSet_ageNoCones`,
  `SimpleGraph.ageOfFinset_le_of_surjective_hom`.
- `SimpleGraph.IsHHHomogeneous.induce_commonNeighborsOf`,
  `SimpleGraph.IsHHHomogeneous.induce_neighborSet`,
  `SimpleGraph.IsHHHomogeneous.edist_le_two_of_reachable`,
  `SimpleGraph.isHHHomogeneous_iff_ageCones`, `SimpleGraph.isHHHomogeneous_iff_ageNoCones`,
- Witnesses: `SimpleGraph.isHHHomogeneous_top_nat`, `SimpleGraph.isHHHomogeneous_bot_nat`,
  `SimpleGraph.not_isHHHomogeneous_completeBipartite_bool`,
  `SimpleGraph.isHHHomogeneous_compl_completeMultipartite_nat`,
  `SimpleGraph.infinite_neighborSet_and_not_hasConeProperty_compl_completeMultipartite_nat`,
  `SimpleGraph.not_hasConeProperty_top_fin_three`, `SimpleGraph.hasCoConeProperty_bot_nat`,
  `SimpleGraph.not_hasCoConeProperty_top_nat`, `SimpleGraph.indepNumENat_bot_nat`,
  `SimpleGraph.indepNumENat_top_nat`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph (mem_commonNeighborsOf commonNeighborsOf_singleton)

/-! ### 1. Extended-Natural Independence Number -/

section IndepNumENat

variable {V W : Type*}

/-- Extended-natural independence number $\alpha_\infty(G) \in \mathbb{N}_\infty$. -/
@[expose] noncomputable def indepNumENat (G : SimpleGraph V) : ℕ∞ :=
  ⨆ s : {s : Set V // G.IsIndepSet s}, s.1.encard

/-- Definitional expansion of `SimpleGraph.indepNumENat`. -/
lemma indepNumENat_def (G : SimpleGraph V) :
    G.indepNumENat = ⨆ s : {s : Set V // G.IsIndepSet s}, s.1.encard := rfl

/-- Any independent set `s` satisfies `s.encard ≤ G.indepNumENat`. -/
theorem IsIndepSet.encard_le_indepNumENat {G : SimpleGraph V} {s : Set V}
    (hs : G.IsIndepSet s) : s.encard ≤ G.indepNumENat :=
  le_iSup (fun t : {t : Set V // G.IsIndepSet t} ↦ t.1.encard) ⟨s, hs⟩

private theorem indepNumENat_le_iff_forall {G : SimpleGraph V} {n : ℕ∞} :
    G.indepNumENat ≤ n ↔ ∀ s : Set V, G.IsIndepSet s → s.encard ≤ n := by
  simp [indepNumENat_def]

/-- `(n : ℕ∞) ≤ G.indepNumENat` iff `G` contains an `n`-element independent finset. -/
theorem le_indepNumENat_iff {G : SimpleGraph V} {n : ℕ} :
    (n : ℕ∞) ≤ G.indepNumENat ↔ ∃ s : Finset V, G.IsNIndepSet n s := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · cases n with
    | zero => exact ⟨∅, ⟨by simp [IsIndepSet], rfl⟩⟩
    | succ m =>
      have hlt : (m : ℕ∞) < G.indepNumENat :=
        lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) h
      obtain ⟨⟨s, hs⟩, hms⟩ := lt_iSup_iff.mp hlt
      obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hms)
      obtain ⟨u, rfl⟩ := (Set.finite_of_encard_eq_coe htc).exists_finset_coe
      refine ⟨u, hs.mono hts, ?_⟩
      rw [Set.encard_coe_eq_coe_finsetCard] at htc
      exact Nat.cast_injective htc
  · rw [show ((n : ℕ) : ℕ∞) = (s : Set V).encard by
      rw [Set.encard_coe_eq_coe_finsetCard, hs.card_eq]]
    exact hs.isIndepSet.encard_le_indepNumENat

private lemma le_natCast_iff_not_succ_le (x : ℕ∞) (n : ℕ) :
    x ≤ (n : ℕ∞) ↔ ¬ ((n + 1 : ℕ) : ℕ∞) ≤ x := by
  cases x with | top => simp | coe m => norm_cast; omega

/-- `G.indepNumENat ≤ n` iff `G` has no `(n + 1)`-element independent set. -/
theorem indepNumENat_le_iff {G : SimpleGraph V} {n : ℕ} :
    G.indepNumENat ≤ (n : ℕ∞) ↔ G.IndepSetFree (n + 1) := by
  rw [le_natCast_iff_not_succ_le, le_indepNumENat_iff]; simp [IndepSetFree]

/-- `G.indepNumENat = ⊤` iff `G` admits finite independent sets of every size. -/
theorem indepNumENat_eq_top_iff {G : SimpleGraph V} :
    G.indepNumENat = ⊤ ↔ ∀ n : ℕ, ∃ s : Finset V, G.IsNIndepSet n s := by
  simp_rw [← le_indepNumENat_iff]
  refine ⟨fun h n ↦ h ▸ le_top, fun h ↦ eq_top_iff.mpr ?_⟩
  rcases eq_or_ne G.indepNumENat ⊤ with htop | hne
  · exact htop.ge
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    have hle := hk ▸ h (k + 1)
    norm_cast at hle; omega

/-- `G.indepNumENat < ⊤` iff `G` is `(n + 1)`-independent-set-free for some `n`. -/
theorem indepNumENat_lt_top_iff {G : SimpleGraph V} :
    G.indepNumENat < ⊤ ↔ ∃ n : ℕ, G.IndepSetFree (n + 1) := by
  simp_rw [← indepNumENat_le_iff, lt_top_iff_ne_top, ENat.ne_top_iff_exists]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm.le⟩, fun ⟨n, hn⟩ ↦
    ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hn)⟩

/-- Whenever `G.indepNumENat ≠ ⊤`, it agrees with Mathlib's `ℕ`-valued `G.indepNum`. -/
theorem indepNumENat_eq_natCast_of_ne_top {G : SimpleGraph V} (h : G.indepNumENat ≠ ⊤) :
    G.indepNumENat = (G.indepNum : ℕ∞) := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
  have hk_mem : k ∈ {n : ℕ | ∃ s : Finset V, G.IsNIndepSet n s} := le_indepNumENat_iff.mp hk.le
  have hk_free : G.IndepSetFree (k + 1) := indepNumENat_le_iff.mp hk.symm.le
  have hle_k : ∀ m ∈ {n : ℕ | ∃ s : Finset V, G.IsNIndepSet n s}, m ≤ k := by
    rintro m ⟨s, hs⟩
    by_contra hm
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ s.card by
      rw [hs.card_eq]; omega)
    exact hk_free t ⟨hs.isIndepSet.mono hts, htc⟩
  have hind : G.indepNum = k :=
    le_antisymm (csSup_le ⟨k, hk_mem⟩ hle_k) (le_csSup ⟨k, hle_k⟩ hk_mem)
  rw [hind, hk]

/-- The extended independence number is bounded above by `ENat.card V`. -/
theorem indepNumENat_le_card (G : SimpleGraph V) : G.indepNumENat ≤ ENat.card V :=
  indepNumENat_le_iff_forall.mpr fun _ _ ↦ Set.encard_le_card

/-- Graph embeddings preserve or increase `indepNumENat`. -/
theorem Embedding.indepNumENat_le {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.indepNumENat ≤ H.indepNumENat := by
  refine indepNumENat_le_iff_forall.mpr fun s hs ↦ ?_
  have himg : H.IsIndepSet (f '' s) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv hadj
    exact hs hu hv (fun h ↦ huv (congrArg f h)) (f.map_adj_iff.mp hadj)
  rw [← f.injective.encard_image s]
  exact himg.encard_le_indepNumENat

/-- Graph isomorphisms preserve `indepNumENat`. -/
theorem Iso.indepNumENat_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNumENat = H.indepNumENat :=
  le_antisymm e.toEmbedding.indepNumENat_le e.symm.toEmbedding.indepNumENat_le

/-- On an empty vertex type, `G.indepNumENat = 0`. -/
@[simp] theorem indepNumENat_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.indepNumENat = 0 :=
  le_antisymm (indepNumENat_le_iff_forall.mpr fun s _ ↦ by
    rw [Set.eq_empty_of_isEmpty s, Set.encard_empty]) bot_le

/-- On the edgeless graph `⊥`, `indepNumENat` equals `ENat.card V`. -/
@[simp] theorem indepNumENat_bot (V : Type*) : (⊥ : SimpleGraph V).indepNumENat = ENat.card V := by
  refine le_antisymm (indepNumENat_le_card ⊥) ?_
  rw [← Set.encard_univ V]
  exact IsIndepSet.encard_le_indepNumENat (G := (⊥ : SimpleGraph V)) (fun _ _ _ _ _ h ↦ h)

/-- On any vertex type, `(⊤ : SimpleGraph V).indepNumENat ≤ 1`. -/
theorem indepNumENat_top_le_one (V : Type*) : (⊤ : SimpleGraph V).indepNumENat ≤ 1 :=
  indepNumENat_le_iff_forall.mpr fun _ hs ↦ Set.encard_le_one_iff_subsingleton.mpr
    fun _ hx _ hy ↦ by_contra fun hxy ↦ hs hx hy hxy hxy

/-- On a nonempty vertex type, `(⊤ : SimpleGraph V).indepNumENat = 1`. -/
@[simp] theorem indepNumENat_top [Nonempty V] : (⊤ : SimpleGraph V).indepNumENat = 1 := by
  refine le_antisymm (indepNumENat_top_le_one V) ?_
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using IsIndepSet.encard_le_indepNumENat (G := (⊤ : SimpleGraph V))
    (Set.pairwise_singleton v _)

end IndepNumENat

/-! ### 2. Monomorphisms, Bimorphisms, and Bimorphism-Equivalence -/

section MonomorphismBimorphism

variable {V W X : Type*}

/-- A graph homomorphism `f : G →g H` is a **monomorphism** if its vertex map is injective. -/
@[expose] def IsMonomorphism {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) : Prop :=
  Function.Injective f

/-- Definitional expansion of `SimpleGraph.IsMonomorphism`. -/
lemma isMonomorphism_def {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    IsMonomorphism f = Function.Injective f := rfl

/-- Characterization of `SimpleGraph.IsMonomorphism`. -/
@[simp, grind =] theorem isMonomorphism_iff {G : SimpleGraph V} {H : SimpleGraph W} {f : G →g H} :
    IsMonomorphism f ↔ Function.Injective f := Iff.rfl

/-- A graph homomorphism `f : G →g H` is a **bimorphism** if its vertex map is bijective. -/
@[expose] def IsBimorphism {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) : Prop :=
  Function.Bijective f

/-- Definitional expansion of `SimpleGraph.IsBimorphism`. -/
lemma isBimorphism_def {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    IsBimorphism f = Function.Bijective f := rfl

/-- Characterization of `SimpleGraph.IsBimorphism`. -/
@[simp, grind =] theorem isBimorphism_iff {G : SimpleGraph V} {H : SimpleGraph W} {f : G →g H} :
    IsBimorphism f ↔ Function.Bijective f := Iff.rfl

/-- Every bimorphism is a monomorphism. -/
theorem IsBimorphism.isMonomorphism {G : SimpleGraph V} {H : SimpleGraph W} {f : G →g H}
    (hf : IsBimorphism f) : IsMonomorphism f := hf.injective

/-- Two graphs `G` and `H` are **bimorphism-equivalent** if bimorphisms `G →g H` and `H →g G`
both exist. -/
@[expose] def IsBimorphismEquiv (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  (∃ f : G →g H, IsBimorphism f) ∧ (∃ g : H →g G, IsBimorphism g)

/-- Definitional expansion of `SimpleGraph.IsBimorphismEquiv`. -/
lemma isBimorphismEquiv_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsBimorphismEquiv H = ((∃ f : G →g H, IsBimorphism f) ∧ (∃ g : H →g G, IsBimorphism g)) :=
  rfl

/-- Characterization of `SimpleGraph.IsBimorphismEquiv`. -/
@[simp, grind =] theorem isBimorphismEquiv_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsBimorphismEquiv H ↔ (∃ f : G →g H, IsBimorphism f) ∧ (∃ g : H →g G, IsBimorphism g) :=
  Iff.rfl

/-- Bimorphism-equivalence is reflexive. -/
theorem isBimorphismEquiv_refl (G : SimpleGraph V) : G.IsBimorphismEquiv G :=
  ⟨⟨Hom.id, Function.bijective_id⟩, ⟨Hom.id, Function.bijective_id⟩⟩

/-- Bimorphism-equivalence is symmetric. -/
theorem IsBimorphismEquiv.symm {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsBimorphismEquiv H) : H.IsBimorphismEquiv G := ⟨h.2, h.1⟩

/-- Bimorphism-equivalence is transitive. -/
theorem IsBimorphismEquiv.trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}
    (h₁ : G.IsBimorphismEquiv H) (h₂ : H.IsBimorphismEquiv K) : G.IsBimorphismEquiv K :=
  ⟨⟨h₂.1.choose.comp h₁.1.choose, h₂.1.choose_spec.comp h₁.1.choose_spec⟩,
    ⟨h₁.2.choose.comp h₂.2.choose, h₁.2.choose_spec.comp h₂.2.choose_spec⟩⟩

/-- Isomorphic graphs are bimorphism-equivalent. -/
theorem Iso.isBimorphismEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsBimorphismEquiv H :=
  ⟨⟨e.toHom, e.bijective⟩, ⟨e.symm.toHom, e.symm.bijective⟩⟩

/-- The inverse bijection of a bimorphism `G →g H` is a bimorphism `Hᶜ →g Gᶜ`. -/
theorem exists_isBimorphism_compl_of {G : SimpleGraph V} {H : SimpleGraph W}
    (h : ∃ f : G →g H, IsBimorphism f) : ∃ g : Hᶜ →g Gᶜ, IsBimorphism g := by
  obtain ⟨f, hf⟩ := h
  let e := Equiv.ofBijective f hf
  refine ⟨⟨e.symm, fun {w₁ w₂} hw ↦ ⟨e.symm.injective.ne hw.ne, fun hadj ↦ hw.2 ?_⟩⟩,
    e.symm.bijective⟩
  have he : ∀ w, f (e.symm w) = w := e.apply_symm_apply
  simpa [he] using f.map_adj hadj

/-- Bimorphism-equivalence is invariant under graph complementation. -/
theorem isBimorphismEquiv_compl_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    Gᶜ.IsBimorphismEquiv Hᶜ ↔ G.IsBimorphismEquiv H := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have h₂' := exists_isBimorphism_compl_of h₂; rwa [compl_compl, compl_compl] at h₂'
  · have h₁' := exists_isBimorphism_compl_of h₁; rwa [compl_compl, compl_compl] at h₁'
  · exact ⟨exists_isBimorphism_compl_of h₂, exists_isBimorphism_compl_of h₁⟩

/-- A bimorphism `G →g H` exists iff `G` is isomorphic to a spanning subgraph of `H`. -/
theorem exists_isBimorphism_iff_exists_le_iso {G : SimpleGraph V} {H : SimpleGraph W} :
    (∃ f : G →g H, IsBimorphism f) ↔ ∃ H' ≤ H, Nonempty (G ≃g H') := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨H', hle, ⟨e⟩⟩ ↦ ⟨(Hom.ofLE hle).comp e.toHom, e.bijective⟩⟩
  let e : V ≃ W := Equiv.ofBijective f hf
  exact ⟨G.map e, by rintro _ _ ⟨_, x, y, hxy, rfl, rfl⟩; exact f.map_adj hxy, ⟨Iso.map e G⟩⟩

/-- A bimorphism `G →g H` yields `H.indepNumENat ≤ G.indepNumENat`. -/
theorem IsBimorphism.indepNumENat_le {G : SimpleGraph V} {H : SimpleGraph W} {f : G →g H}
    (hf : IsBimorphism f) : H.indepNumENat ≤ G.indepNumENat := by
  refine indepNumENat_le_iff_forall.mpr fun s hs ↦ ?_
  have hpre : G.IsIndepSet (f ⁻¹' s) := fun u hu v hv huv hadj ↦
    hs hu hv (fun h ↦ huv (hf.injective h)) (f.map_adj hadj)
  rw [← Set.encard_preimage_of_bijective hf s]
  exact hpre.encard_le_indepNumENat

/-- Bimorphism-equivalent graphs have the same extended independence number. -/
theorem IsBimorphismEquiv.indepNumENat_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsBimorphismEquiv H) : G.indepNumENat = H.indepNumENat :=
  le_antisymm h.2.choose_spec.indepNumENat_le h.1.choose_spec.indepNumENat_le

end MonomorphismBimorphism

/-! ### 3. Morphism-Extension Homogeneity Classes -/

section HomogeneityClasses

variable {V W : Type*}

/-- `G` is **HH-homogeneous** if every homomorphism `G[A] →g G` (`A` finite) extends to `G →g G`. -/
@[expose] def IsHHHomogeneous (G : SimpleGraph V) : Prop :=
  ∀ (A : Finset V) (f : G.induce (A : Set V) →g G), ∃ F : G →g G, ∀ x : A, F x = f x

/-- `G` is **MH-homogeneous** if every injective homomorphism `G[A] →g G` (`A` finite) extends to
`G →g G`. -/
@[expose] def IsMHHomogeneous (G : SimpleGraph V) : Prop :=
  ∀ (A : Finset V) (f : G.induce (A : Set V) →g G), Function.Injective f →
    ∃ F : G →g G, ∀ x : A, F x = f x

/-- `G` is **MB-homogeneous** if every injective homomorphism `G[A] →g G` (`A` finite) extends to
a bijective endomorphism `G →g G`. -/
@[expose] def IsMBHomogeneous (G : SimpleGraph V) : Prop :=
  ∀ (A : Finset V) (f : G.induce (A : Set V) →g G), Function.Injective f →
    ∃ F : G →g G, Function.Bijective F ∧ ∀ x : A, F x = f x

/-- `G` is **IH-homogeneous** if every embedding `G[A] ↪g G` (`A` finite) extends to `G →g G`. -/
@[expose] def IsIHHomogeneous (G : SimpleGraph V) : Prop :=
  ∀ (A : Finset V) (f : G.induce (A : Set V) ↪g G), ∃ F : G →g G, ∀ x : A, F x = f x

/-- `G` is **IA-homogeneous** if every embedding `G[A] ↪g G` (`A` finite) extends to `G ≃g G`. -/
@[expose] def IsIAHomogeneous (G : SimpleGraph V) : Prop :=
  ∀ (A : Finset V) (f : G.induce (A : Set V) ↪g G), ∃ F : G ≃g G, ∀ x : A, F x = f x

/-- Definitional expansion of `SimpleGraph.IsHHHomogeneous`. -/
lemma isHHHomogeneous_def (G : SimpleGraph V) :
    G.IsHHHomogeneous =
      (∀ (A : Finset V) (f : G.induce (A : Set V) →g G), ∃ F : G →g G, ∀ x : A, F x = f x) := rfl

/-- Characterization of `SimpleGraph.IsHHHomogeneous`. -/
@[simp, grind =] theorem isHHHomogeneous_iff {G : SimpleGraph V} :
    G.IsHHHomogeneous ↔
      ∀ (A : Finset V) (f : G.induce (A : Set V) →g G), ∃ F : G →g G, ∀ x : A, F x = f x :=
  Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsMHHomogeneous`. -/
lemma isMHHomogeneous_def (G : SimpleGraph V) :
    G.IsMHHomogeneous =
      (∀ (A : Finset V) (f : G.induce (A : Set V) →g G), Function.Injective f →
        ∃ F : G →g G, ∀ x : A, F x = f x) := rfl

/-- Characterization of `SimpleGraph.IsMHHomogeneous`. -/
@[simp, grind =] theorem isMHHomogeneous_iff {G : SimpleGraph V} :
    G.IsMHHomogeneous ↔
      ∀ (A : Finset V) (f : G.induce (A : Set V) →g G), Function.Injective f →
        ∃ F : G →g G, ∀ x : A, F x = f x := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsMBHomogeneous`. -/
lemma isMBHomogeneous_def (G : SimpleGraph V) :
    G.IsMBHomogeneous =
      (∀ (A : Finset V) (f : G.induce (A : Set V) →g G), Function.Injective f →
        ∃ F : G →g G, Function.Bijective F ∧ ∀ x : A, F x = f x) := rfl

/-- Characterization of `SimpleGraph.IsMBHomogeneous`. -/
@[simp, grind =] theorem isMBHomogeneous_iff {G : SimpleGraph V} :
    G.IsMBHomogeneous ↔
      ∀ (A : Finset V) (f : G.induce (A : Set V) →g G), Function.Injective f →
        ∃ F : G →g G, Function.Bijective F ∧ ∀ x : A, F x = f x := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsIHHomogeneous`. -/
lemma isIHHomogeneous_def (G : SimpleGraph V) :
    G.IsIHHomogeneous =
      (∀ (A : Finset V) (f : G.induce (A : Set V) ↪g G), ∃ F : G →g G, ∀ x : A, F x = f x) := rfl

/-- Characterization of `SimpleGraph.IsIHHomogeneous`. -/
@[simp, grind =] theorem isIHHomogeneous_iff {G : SimpleGraph V} :
    G.IsIHHomogeneous ↔
      ∀ (A : Finset V) (f : G.induce (A : Set V) ↪g G), ∃ F : G →g G, ∀ x : A, F x = f x :=
  Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsIAHomogeneous`. -/
lemma isIAHomogeneous_def (G : SimpleGraph V) :
    G.IsIAHomogeneous =
      (∀ (A : Finset V) (f : G.induce (A : Set V) ↪g G), ∃ F : G ≃g G, ∀ x : A, F x = f x) := rfl

/-- Characterization of `SimpleGraph.IsIAHomogeneous`. -/
@[simp, grind =] theorem isIAHomogeneous_iff {G : SimpleGraph V} :
    G.IsIAHomogeneous ↔
      ∀ (A : Finset V) (f : G.induce (A : Set V) ↪g G), ∃ F : G ≃g G, ∀ x : A, F x = f x :=
  Iff.rfl

/-- Every `HH`-homogeneous graph is `MH`-homogeneous. -/
theorem IsHHHomogeneous.isMHHomogeneous {G : SimpleGraph V} (h : G.IsHHHomogeneous) :
    G.IsMHHomogeneous := fun A f _ ↦ h A f

/-- Every `MH`-homogeneous graph is `IH`-homogeneous. -/
theorem IsMHHomogeneous.isIHHomogeneous {G : SimpleGraph V} (h : G.IsMHHomogeneous) :
    G.IsIHHomogeneous := fun A f ↦ h A f.toHom f.injective

/-- Every `HH`-homogeneous graph is `IH`-homogeneous. -/
theorem IsHHHomogeneous.isIHHomogeneous {G : SimpleGraph V} (h : G.IsHHHomogeneous) :
    G.IsIHHomogeneous := h.isMHHomogeneous.isIHHomogeneous

/-- Every `MB`-homogeneous graph is `MH`-homogeneous. -/
theorem IsMBHomogeneous.isMHHomogeneous {G : SimpleGraph V} (h : G.IsMBHomogeneous) :
    G.IsMHHomogeneous := fun A f hf ↦ let ⟨F, _, hF⟩ := h A f hf; ⟨F, hF⟩

/-- Every `MB`-homogeneous graph is `IH`-homogeneous. -/
theorem IsMBHomogeneous.isIHHomogeneous {G : SimpleGraph V} (h : G.IsMBHomogeneous) :
    G.IsIHHomogeneous := h.isMHHomogeneous.isIHHomogeneous

/-- Every `IA`-homogeneous graph is `IH`-homogeneous. -/
theorem IsIAHomogeneous.isIHHomogeneous {G : SimpleGraph V} (h : G.IsIAHomogeneous) :
    G.IsIHHomogeneous := fun A f ↦ let ⟨F, hF⟩ := h A f; ⟨F.toHom, hF⟩

private noncomputable def isoInduceMapSymm {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (A : Finset W) :
    G.induce ((A.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) ≃g H.induce (A : Set W) :=
  (e.symm.induce (by rw [Finset.coe_map]; exact e.symm.injective.injOn.bijOn_image)).symm

private lemma isoConj_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {A : Finset W}
    (F : V → V) (f : A → W)
    (hF : ∀ b : A.map e.symm.toEquiv.toEmbedding, F b = e.symm (f (isoInduceMapSymm e A b))) :
    ∀ x : A, e (F (e.symm x)) = f x := fun x ↦ by
  let b : A.map e.symm.toEquiv.toEmbedding := ⟨e.symm x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  have hFb := hF b
  rw [show isoInduceMapSymm e A b = x from Subtype.ext (e.apply_symm_apply x.1)] at hFb
  change e (F b.1) = f x
  rw [hFb, e.apply_symm_apply]

private lemma isHHHomogeneous_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsHHHomogeneous) : H.IsHHHomogeneous := fun A f ↦
  let ⟨F, hF⟩ := hG (A.map e.symm.toEquiv.toEmbedding)
    (e.symm.toHom.comp (f.comp (isoInduceMapSymm e A).toHom))
  ⟨e.toHom.comp (F.comp e.symm.toHom), isoConj_eq e F f hF⟩

private lemma isMHHomogeneous_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsMHHomogeneous) : H.IsMHHomogeneous := fun A f hf ↦
  let ⟨F, hF⟩ := hG (A.map e.symm.toEquiv.toEmbedding)
    (e.symm.toHom.comp (f.comp (isoInduceMapSymm e A).toHom))
    (e.symm.injective.comp (hf.comp (isoInduceMapSymm e A).injective))
  ⟨e.toHom.comp (F.comp e.symm.toHom), isoConj_eq e F f hF⟩

private lemma isMBHomogeneous_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsMBHomogeneous) : H.IsMBHomogeneous := fun A f hf ↦
  let ⟨F, hFbij, hF⟩ := hG (A.map e.symm.toEquiv.toEmbedding)
    (e.symm.toHom.comp (f.comp (isoInduceMapSymm e A).toHom))
    (e.symm.injective.comp (hf.comp (isoInduceMapSymm e A).injective))
  ⟨e.toHom.comp (F.comp e.symm.toHom), e.bijective.comp (hFbij.comp e.symm.bijective),
    isoConj_eq e F f hF⟩

private lemma isIHHomogeneous_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsIHHomogeneous) : H.IsIHHomogeneous := fun A f ↦
  let ⟨F, hF⟩ := hG (A.map e.symm.toEquiv.toEmbedding)
    (e.symm.toEmbedding.comp (f.comp (isoInduceMapSymm e A).toEmbedding))
  ⟨e.toHom.comp (F.comp e.symm.toHom), isoConj_eq e F f hF⟩

private lemma isIAHomogeneous_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsIAHomogeneous) : H.IsIAHomogeneous := fun A f ↦
  let ⟨F, hF⟩ := hG (A.map e.symm.toEquiv.toEmbedding)
    (e.symm.toEmbedding.comp (f.comp (isoInduceMapSymm e A).toEmbedding))
  ⟨e.symm.trans (F.trans e), isoConj_eq e F f hF⟩

/-- `IsHHHomogeneous` is invariant under graph isomorphisms. -/
theorem Iso.isHHHomogeneous_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsHHHomogeneous ↔ H.IsHHHomogeneous :=
  ⟨isHHHomogeneous_of_iso e, isHHHomogeneous_of_iso e.symm⟩

/-- `IsMHHomogeneous` is invariant under graph isomorphisms. -/
theorem Iso.isMHHomogeneous_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsMHHomogeneous ↔ H.IsMHHomogeneous :=
  ⟨isMHHomogeneous_of_iso e, isMHHomogeneous_of_iso e.symm⟩

/-- `IsMBHomogeneous` is invariant under graph isomorphisms. -/
theorem Iso.isMBHomogeneous_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsMBHomogeneous ↔ H.IsMBHomogeneous :=
  ⟨isMBHomogeneous_of_iso e, isMBHomogeneous_of_iso e.symm⟩

/-- `IsIHHomogeneous` is invariant under graph isomorphisms. -/
theorem Iso.isIHHomogeneous_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsIHHomogeneous ↔ H.IsIHHomogeneous :=
  ⟨isIHHomogeneous_of_iso e, isIHHomogeneous_of_iso e.symm⟩

/-- `IsIAHomogeneous` is invariant under graph isomorphisms. -/
theorem Iso.isIAHomogeneous_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsIAHomogeneous ↔ H.IsIAHomogeneous :=
  ⟨isIAHomogeneous_of_iso e, isIAHomogeneous_of_iso e.symm⟩

/-- Every homomorphism from a `Set.Finite` induced subgraph of an `HH`-homogeneous graph extends
to a global endomorphism. -/
theorem IsHHHomogeneous.exists_hom_of_finite {G : SimpleGraph V} (hG : G.IsHHHomogeneous)
    {A : Set V} (hA : A.Finite) (f : G.induce A →g G) :
    ∃ F : G →g G, ∀ x : A, F x = f x := by
  let e : G.induce (hA.toFinset : Set V) ≃g G.induce A :=
    Iso.refl.induce (by rw [hA.coe_toFinset]; exact Set.bijOn_id A)
  obtain ⟨F, hF⟩ := hG hA.toFinset (f.comp e.toHom)
  refine ⟨F, fun x ↦ ?_⟩
  let x₀ : hA.toFinset := ⟨x.1, hA.mem_toFinset.mpr x.2⟩
  simpa [show e x₀ = x from Subtype.ext rfl] using hF x₀

private lemma exists_equiv_agree_of_injective (A : Finset V) (f : A → V)
    (hf : Function.Injective f) : ∃ σ : V ≃ V, ∀ x : A, σ x = f x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨Equiv.refl V, fun x ↦ isEmptyElim x⟩
  | @insert a A' ha ih =>
    let f' : A' → V := fun x ↦ f ⟨x.1, Finset.mem_insert_of_mem x.2⟩
    have hf' : Function.Injective f' := fun x y hxy ↦
      Subtype.ext (congrArg (Subtype.val : ↥(insert a A') → V) (hf hxy))
    obtain ⟨σ', hσ'⟩ := ih f' hf'
    let y : V := σ' a
    let z : V := f ⟨a, Finset.mem_insert_self a A'⟩
    refine ⟨σ'.trans (Equiv.swap y z), fun x ↦ ?_⟩
    rcases Finset.mem_insert.mp x.2 with hxa | hxA'
    · rw [show x = ⟨a, Finset.mem_insert_self a A'⟩ from Subtype.ext hxa]; simp [y, z]
    · have hne_y : σ' x.1 ≠ y := fun heq ↦ ha (σ'.injective heq ▸ hxA')
      have hne_z : σ' x.1 ≠ z := by
        rw [hσ' ⟨x.1, hxA'⟩]
        intro heq
        have hxeq : x.1 = a := congrArg (Subtype.val : ↥(insert a A') → V)
          (hf (a₁ := ⟨x.1, Finset.mem_insert_of_mem hxA'⟩)
            (a₂ := ⟨a, Finset.mem_insert_self a A'⟩) heq)
        exact ha (hxeq ▸ hxA')
      simpa [Equiv.swap_apply_of_ne_of_ne hne_y hne_z] using hσ' ⟨x.1, hxA'⟩

/-- Every complete graph `⊤` is `IA`-homogeneous. -/
theorem isIAHomogeneous_top (V : Type*) : (⊤ : SimpleGraph V).IsIAHomogeneous := fun A f ↦
  let ⟨σ, hσ⟩ := exists_equiv_agree_of_injective A f f.injective
  ⟨Iso.completeGraph σ, hσ⟩

/-- Every complete graph `⊤` is `HH`-homogeneous. -/
theorem isHHHomogeneous_top (V : Type*) : (⊤ : SimpleGraph V).IsHHHomogeneous := fun A f ↦
  let hinj : Function.Injective f := fun x y hxy ↦ by_contra fun hne ↦
    f.map_adj (show ((⊤ : SimpleGraph V).induce (A : Set V)).Adj x y from
      Subtype.coe_ne_coe.mpr hne) hxy
  let ⟨σ, hσ⟩ := exists_equiv_agree_of_injective A f hinj
  ⟨(Iso.completeGraph σ).toHom, hσ⟩

/-- Every edgeless graph `⊥` is `IA`-homogeneous. -/
theorem isIAHomogeneous_bot (V : Type*) : (⊥ : SimpleGraph V).IsIAHomogeneous := fun A f ↦
  let ⟨σ, hσ⟩ := exists_equiv_agree_of_injective A f f.injective
  ⟨⟨σ, by simp⟩, hσ⟩

/-- Every edgeless graph `⊥` is `HH`-homogeneous. -/
theorem isHHHomogeneous_bot (V : Type*) : (⊥ : SimpleGraph V).IsHHHomogeneous := by
  classical
  intro A f
  exact ⟨⟨fun v ↦ if hv : v ∈ A then f ⟨v, hv⟩ else v, fun hadj ↦ False.elim hadj⟩,
    fun x ↦ by simp⟩

end HomogeneityClasses

/-! ### 4. Cones, Co-Cones, and Properties `(△)` and `(∴)` -/

section ConeProperties

variable {V W : Type*}

/-- Property `(△)`: every finite vertex subset `S` has a cone. -/
@[expose] def HasConeProperty (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, (PaperLib.SimpleGraph.commonNeighborsOf G (S : Set V)).Nonempty

/-- Definitional expansion of `SimpleGraph.HasConeProperty`. -/
lemma hasConeProperty_def (G : SimpleGraph V) :
    G.HasConeProperty =
      ∀ S : Finset V, (PaperLib.SimpleGraph.commonNeighborsOf G (S : Set V)).Nonempty := rfl

/-- Characterization of `SimpleGraph.HasConeProperty`. -/
@[simp, grind =] theorem hasConeProperty_iff {G : SimpleGraph V} :
    G.HasConeProperty ↔
      ∀ S : Finset V, (PaperLib.SimpleGraph.commonNeighborsOf G (S : Set V)).Nonempty := Iff.rfl

/-- Property `(∴)`: every finite vertex subset `S` has a co-cone outside `S`. -/
@[expose] def HasCoConeProperty (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, ∃ d ∉ S, ∀ x ∈ S, ¬ G.Adj d x

/-- Definitional expansion of `SimpleGraph.HasCoConeProperty`. -/
lemma hasCoConeProperty_def (G : SimpleGraph V) :
    G.HasCoConeProperty = ∀ S : Finset V, ∃ d ∉ S, ∀ x ∈ S, ¬ G.Adj d x := rfl

/-- Characterization of `SimpleGraph.HasCoConeProperty`. -/
@[simp, grind =] theorem hasCoConeProperty_iff {G : SimpleGraph V} :
    G.HasCoConeProperty ↔ ∀ S : Finset V, ∃ d ∉ S, ∀ x ∈ S, ¬ G.Adj d x := Iff.rfl

/-- Property `(∴)` for `G` is equivalent to property `(△)` for the complement `Gᶜ`. -/
theorem hasCoConeProperty_iff_hasConeProperty_compl (G : SimpleGraph V) :
    G.HasCoConeProperty ↔ Gᶜ.HasConeProperty := by
  refine forall_congr' fun S ↦ exists_congr fun d ↦ ?_
  simp only [mem_commonNeighborsOf, Finset.mem_coe, compl_adj, G.adj_comm]
  exact ⟨fun ⟨hd, hadj⟩ x hx ↦ ⟨fun hxd ↦ hd (hxd ▸ hx), hadj x hx⟩,
    fun h ↦ ⟨fun hd ↦ (h d hd).1 rfl, fun x hx ↦ (h x hx).2⟩⟩

/-- Property `(△)` is invariant under graph isomorphisms. -/
theorem Iso.hasConeProperty_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasConeProperty ↔ H.HasConeProperty := by
  refine ⟨fun hG S ↦ ?_, fun hH S ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hG (S.map e.symm.toEquiv.toEmbedding)
    refine ⟨e c, mem_commonNeighborsOf.mpr fun w hw ↦ ?_⟩
    rw [← e.apply_symm_apply w]
    exact e.map_adj_iff.mpr (mem_commonNeighborsOf.mp hc _ (Finset.mem_map.mpr ⟨w, hw, rfl⟩))
  · obtain ⟨c, hc⟩ := hH (S.map e.toEquiv.toEmbedding)
    refine ⟨e.symm c, mem_commonNeighborsOf.mpr fun v hv ↦ ?_⟩
    simpa using e.symm.map_adj_iff.mpr
      (mem_commonNeighborsOf.mp hc (e v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩))

/-- Property `(∴)` is invariant under graph isomorphisms. -/
theorem Iso.hasCoConeProperty_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasCoConeProperty ↔ H.HasCoConeProperty := by
  let ec : Gᶜ ≃g Hᶜ :=
    ⟨e.toEquiv, fun {u v} ↦ by simp [compl_adj, e.injective.eq_iff, e.map_adj_iff]⟩
  rw [hasCoConeProperty_iff_hasConeProperty_compl, hasCoConeProperty_iff_hasConeProperty_compl]
  exact ec.hasConeProperty_iff

/-- Any graph with property `(△)` has an infinite vertex set. -/
theorem HasConeProperty.infinite_vertex {G : SimpleGraph V} (h : G.HasConeProperty) :
    Infinite V := by
  by_contra hfin
  have : Finite V := not_infinite_iff_finite.mp hfin
  let _ := Fintype.ofFinite V
  obtain ⟨c, hc⟩ := h Finset.univ
  exact G.loopless.irrefl c (mem_commonNeighborsOf.mp hc c (Finset.mem_univ c))

/-- Any graph with property `(△)` has infinite vertex neighborhoods everywhere. -/
theorem HasConeProperty.infinite_neighborSet {G : SimpleGraph V} (h : G.HasConeProperty) (v : V) :
    (G.neighborSet v).Infinite := by
  classical
  intro hfin
  obtain ⟨c, hc⟩ := h (insert v hfin.toFinset)
  have hvc : G.Adj v c := mem_commonNeighborsOf.mp hc v (by simp)
  exact G.loopless.irrefl c (mem_commonNeighborsOf.mp hc c (by simp [mem_neighborSet, hvc]))

end ConeProperties

/-! ### 5. Graph Age, Surjective-Homomorphism Order, and Cone Subsets -/

section AgeOrder

variable {V : Type*}

private abbrev AgeRep (G : SimpleGraph V) : Type :=
  Σ n : ℕ, {H : SimpleGraph (Fin n) // Nonempty (H ↪g G)}

private def finGraphSetoid (G : SimpleGraph V) : Setoid (AgeRep G) where
  r a b := Nonempty (a.2.1 ≃g b.2.1)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- The **age** of a graph `G`, isomorphism classes of finite induced subgraphs on `Fin n`. -/
def Age (G : SimpleGraph V) : Type := Quotient (finGraphSetoid G)

/-- Construct an element of `G.Age` from `H : SimpleGraph (Fin n)` and `e : H ↪g G`. -/
def Age.mk {G : SimpleGraph V} {n : ℕ} (H : SimpleGraph (Fin n)) (e : H ↪g G) : G.Age :=
  Quotient.mk (finGraphSetoid G) ⟨n, H, ⟨e⟩⟩

/-- Every element of `G.Age` is represented by some `H : SimpleGraph (Fin n)` and `e : H ↪g G`. -/
theorem Age.exists_rep {G : SimpleGraph V} (a : G.Age) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (e : H ↪g G), a = Age.mk H e :=
  Quotient.inductionOn a fun ⟨n, H, ⟨e⟩⟩ ↦ ⟨n, H, e, rfl⟩

/-- `Age.mk H₁ e₁ = Age.mk H₂ e₂` iff `H₁` and `H₂` are isomorphic. -/
theorem Age.mk_eq_mk_iff {G : SimpleGraph V} {n₁ n₂ : ℕ} {H₁ : SimpleGraph (Fin n₁)}
    {H₂ : SimpleGraph (Fin n₂)} (e₁ : H₁ ↪g G) (e₂ : H₂ ↪g G) :
    Age.mk H₁ e₁ = Age.mk H₂ e₂ ↔ Nonempty (H₁ ≃g H₂) :=
  Quotient.eq (r := finGraphSetoid G)

private def ageLeFun {G : SimpleGraph V} (a b : AgeRep G) : Prop :=
  ∃ h : a.2.1 →g b.2.1, Function.Surjective h

private lemma ageLeFun_respects {G : SimpleGraph V} (a₁ b₁ a₂ b₂ : AgeRep G)
    (ha : (finGraphSetoid G).r a₁ a₂) (hb : (finGraphSetoid G).r b₁ b₂) :
    ageLeFun a₁ b₁ = ageLeFun a₂ b₂ := by
  obtain ⟨e₁⟩ := ha
  obtain ⟨e₂⟩ := hb
  exact propext
    ⟨fun ⟨h, hs⟩ ↦ ⟨e₂.toHom.comp (h.comp e₁.symm.toHom),
      e₂.surjective.comp (hs.comp e₁.symm.surjective)⟩,
    fun ⟨h, hs⟩ ↦ ⟨e₂.symm.toHom.comp (h.comp e₁.toHom),
      e₂.symm.surjective.comp (hs.comp e₁.surjective)⟩⟩

private lemma ageLeFun_antisymm {n₁ n₂ : ℕ} {H₁ : SimpleGraph (Fin n₁)}
    {H₂ : SimpleGraph (Fin n₂)} (f : H₁ →g H₂) (hf : Function.Surjective f)
    (g : H₂ →g H₁) (hg : Function.Surjective g) : Nonempty (H₁ ≃g H₂) := by
  classical
  have hle₁ : n₂ ≤ n₁ := by simpa [Fintype.card_fin] using Fintype.card_le_of_surjective f hf
  have hle₂ : n₁ ≤ n₂ := by simpa [Fintype.card_fin] using Fintype.card_le_of_surjective g hg
  have hcard : Fintype.card (Fin n₁) = Fintype.card (Fin n₂) := by simp [le_antisymm hle₂ hle₁]
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩
  have hgbij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg, hcard.symm⟩
  let E₁ : Finset (Fin n₁ × Fin n₁) := Finset.univ.filter (fun p ↦ H₁.Adj p.1 p.2)
  let E₂ : Finset (Fin n₂ × Fin n₂) := Finset.univ.filter (fun q ↦ H₂.Adj q.1 q.2)
  let F : Fin n₁ × Fin n₁ ↪ Fin n₂ × Fin n₂ := ⟨fun p ↦ (f p.1, f p.2), fun p q hpq ↦
    Prod.ext (hfbij.1 (congrArg Prod.fst hpq)) (hfbij.1 (congrArg Prod.snd hpq))⟩
  let Gmap : Fin n₂ × Fin n₂ ↪ Fin n₁ × Fin n₁ := ⟨fun q ↦ (g q.1, g q.2), fun p q hpq ↦
    Prod.ext (hgbij.1 (congrArg Prod.fst hpq)) (hgbij.1 (congrArg Prod.snd hpq))⟩
  have hsub₁ : E₁.map F ⊆ E₂ := fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.map_adj (Finset.mem_filter.mp hp).2⟩
  have hsub₂ : E₂.map Gmap ⊆ E₁ := fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.map_adj (Finset.mem_filter.mp hq).2⟩
  have heq : E₁.map F = E₂ := Finset.eq_of_subset_of_card_le hsub₁
    (by simpa using Finset.card_le_card hsub₂)
  refine ⟨⟨Equiv.ofBijective f hfbij, fun {u v} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ f.map_adj hadj⟩⟩⟩
  have hmem : (f u, f v) ∈ E₁.map F := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
  obtain ⟨⟨u', v'⟩, hmem', huv⟩ := Finset.mem_map.mp hmem
  rw [← hfbij.1 (congrArg Prod.fst huv), ← hfbij.1 (congrArg Prod.snd huv)]
  exact (Finset.mem_filter.mp hmem').2

/-- The surjective-homomorphism relation on `G.Age`. -/
def Age.le {G : SimpleGraph V} (a b : G.Age) : Prop :=
  Quotient.lift₂ ageLeFun ageLeFun_respects a b

/-- Reflexivity of `Age.le`. -/
theorem Age.le_refl {G : SimpleGraph V} (a : G.Age) : Age.le a a :=
  Quotient.inductionOn a fun _ ↦ ⟨Hom.id, fun x ↦ ⟨x, rfl⟩⟩

/-- Transitivity of `Age.le`. -/
theorem Age.le_trans {G : SimpleGraph V} (a b c : G.Age) (h₁ : Age.le a b) (h₂ : Age.le b c) :
    Age.le a c :=
  Quotient.inductionOn₃ a b c (fun _ _ _ ⟨f₁, hs₁⟩ ⟨f₂, hs₂⟩ ↦
    ⟨f₂.comp f₁, hs₂.comp hs₁⟩) h₁ h₂

/-- Antisymmetry of `Age.le`. -/
theorem Age.le_antisymm {G : SimpleGraph V} (a b : G.Age) (h₁ : Age.le a b) (h₂ : Age.le b a) :
    a = b :=
  Quotient.inductionOn₂ a b (fun _ _ ⟨f, hf⟩ ⟨g, hg⟩ ↦
    Quotient.sound (ageLeFun_antisymm f hf g hg)) h₁ h₂

/-- The surjective-homomorphism partial order on `G.Age`. -/
instance instPartialOrderAge (G : SimpleGraph V) : PartialOrder G.Age where
  le := Age.le
  le_refl := Age.le_refl
  le_trans := Age.le_trans
  le_antisymm := Age.le_antisymm

/-- Characterization of `≤` on `G.Age` via surjective homomorphisms between representatives. -/
theorem Age.mk_le_mk_iff {G : SimpleGraph V} {n₁ n₂ : ℕ} {H₁ : SimpleGraph (Fin n₁)}
    {H₂ : SimpleGraph (Fin n₂)} (e₁ : H₁ ↪g G) (e₂ : H₂ ↪g G) :
    Age.mk H₁ e₁ ≤ Age.mk H₂ e₂ ↔ ∃ h : H₁ →g H₂, Function.Surjective h := by
  change Quotient.lift₂ ageLeFun ageLeFun_respects (Quotient.mk _ _) (Quotient.mk _ _) ↔ _
  rfl

private noncomputable def finsetRepGraph (G : SimpleGraph V) (A : Finset V) :
    SimpleGraph (Fin A.card) :=
  (G.induce (A : Set V)).comap (Finset.equivFin A).symm

private noncomputable def finsetRepEmb (G : SimpleGraph V) (A : Finset V) :
    finsetRepGraph G A ↪g G :=
  (Embedding.induce (A : Set V)).comp (Iso.comap (Finset.equivFin A).symm _).toEmbedding

private lemma range_finsetRepEmb (G : SimpleGraph V) (A : Finset V) :
    Set.range (finsetRepEmb G A) = (A : Set V) := by
  ext v; simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((Finset.equivFin A).symm i).2,
    fun hv ↦ ⟨Finset.equivFin A ⟨v, hv⟩,
      congrArg Subtype.val ((Finset.equivFin A).symm_apply_apply ⟨v, hv⟩)⟩⟩

/-- The age element in `G.Age` represented by a finite induced subgraph `G[A]`. -/
noncomputable def ageOfFinset (G : SimpleGraph V) (A : Finset V) : G.Age :=
  Age.mk (finsetRepGraph G A) (finsetRepEmb G A)

/-- Any embedding `e : H ↪g G` whose range equals `(A : Set V)` represents `G.ageOfFinset A`. -/
theorem ageOfFinset_eq_mk_of_range_eq {G : SimpleGraph V} {A : Finset V} {n : ℕ}
    {H : SimpleGraph (Fin n)} (e : H ↪g G) (hrange : Set.range e = (A : Set V)) :
    G.ageOfFinset A = Age.mk H e := by
  let φ : H ≃g G.induce (A : Set V) :=
    e.isoInduceRange.trans (Iso.refl.induce (by rw [hrange]; exact Set.bijOn_id _))
  exact (Age.mk_eq_mk_iff (finsetRepEmb G A) e).mpr
    ⟨(Iso.comap (Finset.equivFin A).symm (G.induce (A : Set V))).trans φ.symm⟩

/-- A surjective homomorphism `G[A] →g G[B]` yields `G.ageOfFinset A ≤ G.ageOfFinset B`. -/
theorem ageOfFinset_le_of_surjective_hom {G : SimpleGraph V} {A B : Finset V}
    (f : G.induce (A : Set V) →g G.induce (B : Set V)) (hf : Function.Surjective f) :
    G.ageOfFinset A ≤ G.ageOfFinset B :=
  (Age.mk_le_mk_iff (finsetRepEmb G A) (finsetRepEmb G B)).mpr
    ⟨(Iso.comap (Finset.equivFin B).symm _).symm.toHom.comp
      (f.comp (Iso.comap (Finset.equivFin A).symm _).toHom),
    (Finset.equivFin B).surjective.comp (hf.comp (Finset.equivFin A).symm.surjective)⟩

/-- `G.ageCones` ($\mathcal{K}(G)$): age classes admitting an embedding into `G` with a cone. -/
def ageCones (G : SimpleGraph V) : Set G.Age :=
  {a : G.Age | ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (e : H ↪g G),
    a = Age.mk H e ∧ (PaperLib.SimpleGraph.commonNeighborsOf G (Set.range e)).Nonempty}

/-- `G.ageNoCones` ($\overline{\mathcal{K}}(G)$): age classes admitting an embedding with no
cone. -/
def ageNoCones (G : SimpleGraph V) : Set G.Age :=
  {a : G.Age | ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (e : H ↪g G),
    a = Age.mk H e ∧ PaperLib.SimpleGraph.commonNeighborsOf G (Set.range e) = ∅}

private lemma range_comp_iso {V : Type*} {G : SimpleGraph V} {n₁ n₂ : ℕ}
    {H : SimpleGraph (Fin n₁)} {H' : SimpleGraph (Fin n₂)} (e' : H' ↪g G) (φ : H ≃g H') :
    Set.range (e'.comp φ.toEmbedding) = Set.range e' := by
  ext v; simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨φ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨φ.symm j, by simpa using hj⟩⟩

/-- Membership characterization in `G.ageCones` for `Age.mk H e`. -/
theorem Age.mk_mem_ageCones_iff {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)}
    (e : H ↪g G) :
    Age.mk H e ∈ G.ageCones ↔
      ∃ e' : H ↪g G, (PaperLib.SimpleGraph.commonNeighborsOf G (Set.range e')).Nonempty := by
  refine ⟨fun ⟨_, _, e', heq, hne⟩ ↦ ?_, fun ⟨e', hne⟩ ↦
    ⟨n, H, e', (Age.mk_eq_mk_iff e e').mpr ⟨Iso.refl⟩, hne⟩⟩
  obtain ⟨φ⟩ := (Age.mk_eq_mk_iff e e').mp heq
  exact ⟨e'.comp φ.toEmbedding, by rwa [range_comp_iso e' φ]⟩

/-- Membership characterization in `G.ageNoCones` for `Age.mk H e`. -/
theorem Age.mk_mem_ageNoCones_iff {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)}
    (e : H ↪g G) :
    Age.mk H e ∈ G.ageNoCones ↔
      ∃ e' : H ↪g G, PaperLib.SimpleGraph.commonNeighborsOf G (Set.range e') = ∅ := by
  refine ⟨fun ⟨_, _, e', heq, hemp⟩ ↦ ?_, fun ⟨e', hemp⟩ ↦
    ⟨n, H, e', (Age.mk_eq_mk_iff e e').mpr ⟨Iso.refl⟩, hemp⟩⟩
  obtain ⟨φ⟩ := (Age.mk_eq_mk_iff e e').mp heq
  exact ⟨e'.comp φ.toEmbedding, by rwa [range_comp_iso e' φ]⟩

/-- Every age element of `G` belongs to `G.ageCones ∪ G.ageNoCones`. -/
theorem ageCones_union_ageNoCones (G : SimpleGraph V) : G.ageCones ∪ G.ageNoCones = Set.univ := by
  ext a; simp only [Set.mem_union, Set.mem_univ, iff_true]
  obtain ⟨n, H, e, rfl⟩ := Age.exists_rep a
  rcases (PaperLib.SimpleGraph.commonNeighborsOf G (Set.range e)).eq_empty_or_nonempty with
      hemp | hne
  · exact Or.inr ⟨n, H, e, rfl, hemp⟩
  · exact Or.inl ⟨n, H, e, rfl, hne⟩

/-- If `A` has a cone in `G`, then `G.ageOfFinset A ∈ G.ageCones`. -/
theorem ageOfFinset_mem_ageCones_of_nonempty {G : SimpleGraph V} {A : Finset V}
    (h : (PaperLib.SimpleGraph.commonNeighborsOf G (A : Set V)).Nonempty) :
    G.ageOfFinset A ∈ G.ageCones :=
  ⟨A.card, finsetRepGraph G A, finsetRepEmb G A, rfl, by rwa [range_finsetRepEmb]⟩

/-- If `A` has no cone in `G`, then `G.ageOfFinset A ∈ G.ageNoCones`. -/
theorem ageOfFinset_mem_ageNoCones_of_eq_empty {G : SimpleGraph V} {A : Finset V}
    (h : PaperLib.SimpleGraph.commonNeighborsOf G (A : Set V) = ∅) :
    G.ageOfFinset A ∈ G.ageNoCones :=
  ⟨A.card, finsetRepGraph G A, finsetRepEmb G A, rfl, by rwa [range_finsetRepEmb]⟩

/-- Under disjointness, `G.ageOfFinset A ∈ G.ageCones` iff `A` has a cone in `G`. -/
theorem ageOfFinset_mem_ageCones_iff {G : SimpleGraph V}
    (hdisj : Disjoint G.ageCones G.ageNoCones) {A : Finset V} :
    G.ageOfFinset A ∈ G.ageCones ↔
      (PaperLib.SimpleGraph.commonNeighborsOf G (A : Set V)).Nonempty := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, ageOfFinset_mem_ageCones_of_nonempty⟩
  rw [Set.not_nonempty_iff_eq_empty] at hne
  exact Set.disjoint_left.mp hdisj h (ageOfFinset_mem_ageNoCones_of_eq_empty hne)

/-- Under disjointness, `IsUpperSet G.ageCones ↔ IsLowerSet G.ageNoCones`. -/
theorem isUpperSet_ageCones_iff_isLowerSet_ageNoCones {G : SimpleGraph V}
    (hdisj : Disjoint G.ageCones G.ageNoCones) :
    IsUpperSet G.ageCones ↔ IsLowerSet G.ageNoCones := by
  have hcompl : G.ageNoCones = G.ageConesᶜ := by
    ext a
    refine ⟨fun ha hc ↦ Set.disjoint_left.mp hdisj hc ha, fun hc ↦ ?_⟩
    have huniv : a ∈ G.ageCones ∪ G.ageNoCones := by rw [G.ageCones_union_ageNoCones]; trivial
    exact huniv.resolve_left hc
  rw [hcompl, isLowerSet_compl]

end AgeOrder

/-! ### 6. Structural Consequences of `HH`-Homogeneity -/

section StructuralConsequences

variable {V : Type*}

/-- Every common neighborhood induced subgraph of an `HH`-homogeneous graph is `HH`-homogeneous. -/
theorem IsHHHomogeneous.induce_commonNeighborsOf {G : SimpleGraph V} (hG : G.IsHHHomogeneous)
    (S : Finset V) :
    (G.induce (PaperLib.SimpleGraph.commonNeighborsOf G (S : Set V))).IsHHHomogeneous := by
  classical
  intro A f
  let N := PaperLib.SimpleGraph.commonNeighborsOf G (S : Set V)
  let AV : Finset V := A.map (Function.Embedding.subtype _)
  have hAV_mem : ∀ v, v ∈ AV → ∃ h : v ∈ N, (⟨v, h⟩ : N) ∈ A := fun v hv ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv; exact ⟨u.2, hu⟩
  have hdisj : ∀ s ∈ S, s ∉ AV := fun s hs hAV ↦
    G.loopless.irrefl s (mem_commonNeighborsOf.mp (hAV_mem s hAV).1 s hs)
  let fFun : (AV ∪ S : Finset V) → V := fun x ↦
    if hx : x.1 ∈ AV then (f ⟨⟨x.1, (hAV_mem x.1 hx).1⟩, (hAV_mem x.1 hx).2⟩).1 else x.1
  let f' : G.induce ((AV ∪ S : Finset V) : Set V) →g G :=
    { toFun := fFun
      map_rel' := fun {x y} hadj ↦ by
        dsimp [fFun]
        by_cases hx : x.1 ∈ AV <;> by_cases hy : y.1 ∈ AV
        · simp only [hx, hy]
          exact f.map_adj (show ((G.induce N).induce (A : Set N)).Adj _ _ from hadj)
        · have hyS : y.1 ∈ S := (Finset.mem_union.mp y.2).resolve_left hy
          simp only [hx, hy]
          exact (mem_commonNeighborsOf.mp
            (f ⟨⟨x.1, (hAV_mem x.1 hx).1⟩, (hAV_mem x.1 hx).2⟩).2 y.1 hyS).symm
        · have hxS : x.1 ∈ S := (Finset.mem_union.mp x.2).resolve_left hx
          simp only [hx, hy]
          exact mem_commonNeighborsOf.mp
            (f ⟨⟨y.1, (hAV_mem y.1 hy).1⟩, (hAV_mem y.1 hy).2⟩).2 x.1 hxS
        · simp only [hx, hy]; exact hadj }
  obtain ⟨F, hF⟩ := hG (AV ∪ S) f'
  have hmaps : Set.MapsTo F N N := fun u hu ↦ mem_commonNeighborsOf.mpr fun s hs ↦ by
    have hFs : F s = s := by
      simpa [f', fFun, hdisj s hs] using hF ⟨s, Finset.mem_union_right AV hs⟩
    rw [← hFs]; exact F.map_adj (mem_commonNeighborsOf.mp hu s hs)
  refine ⟨induceHom F hmaps, fun x ↦ Subtype.ext ?_⟩
  have hxAV : x.1.1 ∈ AV := Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩
  simpa [f', fFun, hxAV] using hF ⟨x.1.1, Finset.mem_union_left S hxAV⟩

/-- Every vertex neighborhood induced subgraph of an `HH`-homogeneous graph is `HH`-homogeneous. -/
theorem IsHHHomogeneous.induce_neighborSet {G : SimpleGraph V} (hG : G.IsHHHomogeneous) (v : V) :
    (G.induce (G.neighborSet v)).IsHHHomogeneous := by
  have h := hG.induce_commonNeighborsOf {v}
  rwa [Finset.coe_singleton, commonNeighborsOf_singleton] at h

/-- In an `HH`-homogeneous graph, any two vertices in the same component have `edist ≤ 2`. -/
theorem IsHHHomogeneous.edist_le_two_of_reachable {G : SimpleGraph V} (hG : G.IsHHHomogeneous)
    {u v : V} (huv : G.Reachable u v) : G.edist u v ≤ 2 := by
  classical
  by_contra hlt
  rw [not_le, ← huv.coe_dist_eq_edist] at hlt
  have hdist : 3 ≤ G.dist u v := by exact_mod_cast hlt
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  rw [← hp] at hdist
  match p with
  | .cons h01 (.cons h12 (.cons h23 q)) =>
    rename_i v₁ v₂ v₃
    have hp_len : G.dist u v = q.length + 3 := by simpa [Walk.length_cons] using hp.symm
    have hne02 : u ≠ v₂ := by rintro rfl; have hle := G.dist_le (q.cons h23); simp at hle; omega
    have hnadj02 : ¬ G.Adj u v₂ := fun hadj ↦ by
      have hle := G.dist_le ((q.cons h23).cons hadj); simp at hle; omega
    let A : Finset V := {u, v₂}
    let f : G.induce (A : Set V) →g G :=
      { toFun := fun x ↦ if x.1 = u then u else v₃
        map_rel' := fun {x y} hadj ↦ by
          have hadj' : G.Adj x.1 y.1 := hadj
          rcases Finset.mem_insert.mp x.2 with hx | hx <;>
            rcases Finset.mem_insert.mp y.2 with hy | hy
          · rw [hx, hy] at hadj'; exact False.elim (G.loopless.irrefl u hadj')
          · rw [hx, Finset.mem_singleton.mp hy] at hadj'; exact False.elim (hnadj02 hadj')
          · rw [Finset.mem_singleton.mp hx, hy] at hadj'; exact False.elim (hnadj02 hadj'.symm)
          · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hadj'
            exact False.elim (G.loopless.irrefl v₂ hadj') }
    obtain ⟨F, hF⟩ := hG A f
    have hFu : F u = u := by simpa [f] using hF ⟨u, by simp [A]⟩
    have hFv2 : F v₂ = v₃ := by simpa [f, hne02.symm] using hF ⟨v₂, by simp [A]⟩
    have hle := G.dist_le ((q.cons (hFv2 ▸ F.map_adj h12)).cons (hFu ▸ F.map_adj h01))
    simp at hle; omega

private lemma exists_hom_push_cone {G : SimpleGraph V} (hG : G.IsHHHomogeneous)
    {n₁ n₂ : ℕ} {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    (e₁' : H₁ ↪g G) (h : H₁ →g H₂) (e₂ : H₂ ↪g G) (hsurj : Function.Surjective h)
    {c : V} (hc : c ∈ PaperLib.SimpleGraph.commonNeighborsOf G (Set.range e₁')) :
    ∃ c' : V, c' ∈ PaperLib.SimpleGraph.commonNeighborsOf G (Set.range e₂) := by
  classical
  let A : Finset V := Finset.univ.image e₁'
  let e_iso : G.induce (A : Set V) ≃g H₁ :=
    (Iso.refl.induce (by rw [show (A : Set V) = Set.range e₁' by ext v; simp [A]]
                         exact Set.bijOn_id _)).trans e₁'.isoInduceRange.symm
  obtain ⟨F, hF⟩ := hG A (e₂.toHom.comp (h.comp e_iso.toHom))
  refine ⟨F c, mem_commonNeighborsOf.mpr fun w ⟨j, hj⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hsurj j
  have hiA : e₁' i ∈ A := Finset.mem_image_of_mem e₁' (Finset.mem_univ i)
  have hiso : e_iso ⟨e₁' i, hiA⟩ = i :=
    e₁'.injective (congrArg Subtype.val (e₁'.isoInduceRange.apply_symm_apply ⟨e₁' i, ⟨i, rfl⟩⟩))
  have hFe : F (e₁' i) = e₂ j := by simpa [hiso, hi] using hF ⟨e₁' i, hiA⟩
  rw [← hj, ← hFe]; exact F.map_adj (mem_commonNeighborsOf.mp hc (e₁' i) ⟨i, rfl⟩)

/-- In any `HH`-homogeneous graph, `G.ageCones` and `G.ageNoCones` are disjoint. -/
theorem IsHHHomogeneous.disjoint_ageCones_ageNoCones {G : SimpleGraph V}
    (hG : G.IsHHHomogeneous) : Disjoint G.ageCones G.ageNoCones := by
  refine Set.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
  obtain ⟨_, _, e₁, rfl⟩ := Age.exists_rep a
  obtain ⟨e₁', c, hc⟩ := (Age.mk_mem_ageCones_iff e₁).mp ha₁
  obtain ⟨e₂', hemp⟩ := (Age.mk_mem_ageNoCones_iff e₁).mp ha₂
  obtain ⟨c', hc'⟩ := exists_hom_push_cone hG e₁' Hom.id e₂' (fun x ↦ ⟨x, rfl⟩) hc
  rw [hemp] at hc'; exact hc'

/-- In any `HH`-homogeneous graph, `G.ageCones` is upward closed in `G.Age`. -/
theorem IsHHHomogeneous.isUpperSet_ageCones {G : SimpleGraph V}
    (hG : G.IsHHHomogeneous) : IsUpperSet G.ageCones := by
  intro a b hab ha
  obtain ⟨_, _, e₁, rfl⟩ := Age.exists_rep a
  obtain ⟨_, _, e₂, rfl⟩ := Age.exists_rep b
  obtain ⟨e₁', c, hc⟩ := (Age.mk_mem_ageCones_iff e₁).mp ha
  obtain ⟨h, hsurj⟩ := (Age.mk_le_mk_iff e₁ e₂).mp hab
  exact (Age.mk_mem_ageCones_iff e₂).mpr ⟨e₂, exists_hom_push_cone hG e₁' h e₂ hsurj hc⟩

private lemma isHHHomogeneous_step_extend [DecidableEq V] {G : SimpleGraph V}
    (hdisj : Disjoint G.ageCones G.ageNoCones) (hup : IsUpperSet G.ageCones)
    (A : Finset V) (f : G.induce (A : Set V) →g G) (a : V) :
    ∃ f' : G.induce ((insert a A : Finset V) : Set V) →g G,
      ∀ (x : V) (hx : x ∈ A), f' ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)⟩ =
        f ⟨x, hx⟩ := by
  classical
  by_cases ha : a ∈ A
  · exact ⟨⟨fun x ↦ f ⟨x.1, by simpa [ha] using x.2⟩, fun hadj ↦ f.map_adj hadj⟩, fun _ _ ↦ rfl⟩
  · let C : Finset V := A.filter (fun x ↦ G.Adj a x)
    have hCage : G.ageOfFinset C ∈ G.ageCones := ageOfFinset_mem_ageCones_of_nonempty
      ⟨a, mem_commonNeighborsOf.mpr fun x hx ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.symm⟩
    let D : Finset V := C.attach.image (fun x ↦ f ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)
    let fC : G.induce (C : Set V) →g G.induce (D : Set V) :=
      { toFun := fun x ↦ ⟨f ⟨x.1, (Finset.mem_filter.mp x.2).1⟩, Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨x.1, x.2⟩, Finset.mem_attach C _, rfl⟩)⟩
        map_rel' := fun hadj ↦ f.map_adj hadj }
    have hfC_surj : Function.Surjective fC := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact ⟨⟨x.1, x.2⟩, rfl⟩
    obtain ⟨d, hd⟩ := (ageOfFinset_mem_ageCones_iff hdisj).mp
      (hup (ageOfFinset_le_of_surjective_hom fC hfC_surj) hCage)
    refine ⟨⟨fun x ↦ if hx : x.1 ∈ A then f ⟨x.1, hx⟩ else d, fun {x y} hadj ↦ ?_⟩,
      fun x hx ↦ by simp [hx]⟩
    have hadj' : G.Adj x.1 y.1 := hadj
    by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A
    · simp only [hx, hy, ↓reduceDIte]; exact f.map_adj hadj
    · rw [(Finset.mem_insert.mp (Finset.mem_coe.mp y.2)).resolve_right hy] at hadj'
      simp only [hx, hy, ↓reduceDIte]
      exact mem_commonNeighborsOf.mp hd _ (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨x.1, Finset.mem_filter.mpr ⟨hx, hadj'.symm⟩⟩, Finset.mem_attach C _, rfl⟩))
    · rw [(Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_right hx] at hadj'
      simp only [hx, hy, ↓reduceDIte]
      exact (mem_commonNeighborsOf.mp hd _ (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨y.1, Finset.mem_filter.mpr ⟨hy, hadj'⟩⟩, Finset.mem_attach C _, rfl⟩))).symm
    · rw [(Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_right hx,
        (Finset.mem_insert.mp (Finset.mem_coe.mp y.2)).resolve_right hy] at hadj'
      exact False.elim (G.loopless.irrefl a hadj')

/-- On a countable vertex set, `G` is `HH`-homogeneous iff `G.ageCones` and `G.ageNoCones` are
disjoint and `G.ageCones` is upward closed in `G.Age`. -/
theorem isHHHomogeneous_iff_ageCones [Countable V] {G : SimpleGraph V} :
    G.IsHHHomogeneous ↔ Disjoint G.ageCones G.ageNoCones ∧ IsUpperSet G.ageCones := by
  classical
  refine ⟨fun hG ↦ ⟨hG.disjoint_ageCones_ageNoCones, hG.isUpperSet_ageCones⟩,
    fun ⟨hdisj, hup⟩ A f ↦ ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨Hom.id, fun x ↦ isEmptyElim x.1⟩
  · obtain ⟨enum, henum⟩ := exists_surjective_nat V
    let seq : ℕ → Σ B : Finset V, (G.induce (B : Set V) →g G) := Nat.rec ⟨A, f⟩ fun n p ↦
      ⟨insert (enum n) p.1,
        Classical.choose (isHHHomogeneous_step_extend hdisj hup p.1 p.2 (enum n))⟩
    have hseq_mono : ∀ {m n : ℕ}, m ≤ n → (seq m).1 ⊆ (seq n).1 := fun hmn ↦ by
      induction hmn with
      | refl => exact Finset.Subset.rfl
      | step _ ih => exact ih.trans fun _ hv ↦ Finset.mem_insert_of_mem hv
    have hseq_agree : ∀ {m n : ℕ} (hmn : m ≤ n) (v : V) (hv : v ∈ (seq m).1),
        (seq n).2 ⟨v, hseq_mono hmn hv⟩ = (seq m).2 ⟨v, hv⟩ := fun hmn v hv ↦ by
      induction hmn with
      | refl => rfl
      | step hle ih =>
        rw [Classical.choose_spec (isHHHomogeneous_step_extend hdisj hup (seq _).1 (seq _).2
          (enum _)) v (hseq_mono hle hv), ih]
    have hcover : ∀ v : V, ∃ n : ℕ, v ∈ (seq n).1 := fun v ↦
      let ⟨n, hn⟩ := henum v; ⟨n + 1, by simp [seq, hn]⟩
    let FFun : V → V := fun v ↦ (seq (Classical.choose (hcover v))).2
      ⟨v, Classical.choose_spec (hcover v)⟩
    have hFFun_eq : ∀ (n : ℕ) (v : V) (hv : v ∈ (seq n).1), FFun v = (seq n).2 ⟨v, hv⟩ :=
      fun n v hv ↦ by
      rcases le_total (Classical.choose (hcover v)) n with hmn | hnm
      · exact (hseq_agree hmn v (Classical.choose_spec (hcover v))).symm
      · exact hseq_agree hnm v hv
    refine ⟨⟨FFun, fun {u v} hadj ↦ ?_⟩, fun x ↦ hFFun_eq 0 x.1 x.2⟩
    obtain ⟨n₁, hn₁⟩ := hcover u
    obtain ⟨n₂, hn₂⟩ := hcover v
    rw [hFFun_eq (max n₁ n₂) u (hseq_mono (le_max_left n₁ n₂) hn₁),
      hFFun_eq (max n₁ n₂) v (hseq_mono (le_max_right n₁ n₂) hn₂)]
    exact (seq (max n₁ n₂)).2.map_adj hadj

/-- On a countable vertex set, `G` is `HH`-homogeneous iff `G.ageCones` and `G.ageNoCones` are
disjoint and `G.ageNoCones` is downward closed in `G.Age`. -/
theorem isHHHomogeneous_iff_ageNoCones [Countable V] {G : SimpleGraph V} :
    G.IsHHHomogeneous ↔ Disjoint G.ageCones G.ageNoCones ∧ IsLowerSet G.ageNoCones := by
  rw [isHHHomogeneous_iff_ageCones]
  exact ⟨fun ⟨hd, hu⟩ ↦ ⟨hd, (isUpperSet_ageCones_iff_isLowerSet_ageNoCones hd).mp hu⟩,
    fun ⟨hd, hl⟩ ↦ ⟨hd, (isUpperSet_ageCones_iff_isLowerSet_ageNoCones hd).mpr hl⟩⟩

end StructuralConsequences

/-! ### 7. Benchmark Witnesses -/

section Witnesses

/-- Positive witness: `(⊤ : SimpleGraph ℕ)` is `HH`-homogeneous. -/
theorem isHHHomogeneous_top_nat : (⊤ : SimpleGraph ℕ).IsHHHomogeneous := isHHHomogeneous_top ℕ

/-- Positive witness: `(⊥ : SimpleGraph ℕ)` is `HH`-homogeneous. -/
theorem isHHHomogeneous_bot_nat : (⊥ : SimpleGraph ℕ).IsHHHomogeneous := isHHHomogeneous_bot ℕ

/-- Negative witness: the complete bipartite graph `K_{2,2}` (`C₄`) is not `HH`-homogeneous. -/
theorem not_isHHHomogeneous_completeBipartite_bool :
    ¬ (completeBipartiteGraph Bool Bool).IsHHHomogeneous := by
  intro h
  let G := completeBipartiteGraph Bool Bool
  let A : Finset (Bool ⊕ Bool) := {Sum.inl false, Sum.inl true}
  let f : G.induce (A : Set (Bool ⊕ Bool)) →g G :=
    { toFun := fun x ↦ if x.1 = Sum.inl false then Sum.inl false else Sum.inr false
      map_rel' := fun {x y} hadj ↦ by
        have hx := x.2; have hy := y.2
        simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [G, hx, hy] at hadj }
  obtain ⟨F, hF⟩ := h A f
  have h1 : F (Sum.inl false) = Sum.inl false := by
    simpa [f] using hF ⟨Sum.inl false, by simp [A]⟩
  have h2 : F (Sum.inl true) = Sum.inr false := by
    simpa [f] using hF ⟨Sum.inl true, by simp [A]⟩
  have hb1 : G.Adj (F (Sum.inr false)) (Sum.inl false) := by
    have h := F.map_adj (show G.Adj (Sum.inr false) (Sum.inl false) by simp [G]); rwa [h1] at h
  have hb2 : G.Adj (F (Sum.inr false)) (Sum.inr false) := by
    have h := F.map_adj (show G.Adj (Sum.inr false) (Sum.inl true) by simp [G]); rwa [h2] at h
  rcases hz : F (Sum.inr false) with b | b <;> simp [G, hz] at hb1 hb2

private lemma compl_completeMultipartite_adj {a b : Σ _ : ℕ, ℕ} :
    (completeMultipartiteGraph (fun _ : ℕ ↦ ℕ))ᶜ.Adj a b ↔ a ≠ b ∧ a.1 = b.1 := by
  simp [compl_adj, completeMultipartiteGraph]

/-- Non-`⊤`, non-`⊥` infinite witness: `ω · K_ω` (`(completeMultipartiteGraph fun _ : ℕ ↦ ℕ)ᶜ`)
is `HH`-homogeneous. -/
theorem isHHHomogeneous_compl_completeMultipartite_nat :
    (completeMultipartiteGraph (fun _ : ℕ ↦ ℕ))ᶜ.IsHHHomogeneous := by
  classical
  let G := (completeMultipartiteGraph (fun _ : ℕ ↦ ℕ))ᶜ
  intro A f
  have hpart : ∀ i : ℕ, (A.filter (fun p ↦ p.1 = i)).Nonempty →
      ∃ c : ℕ, ∀ x (hx : x ∈ A), x.1 = i → (f ⟨x, hx⟩).1 = c := by
    intro i ⟨p, hp⟩
    have hpi : p.1 = i := (Finset.mem_filter.mp hp).2
    have hpA : p ∈ A := (Finset.mem_filter.mp hp).1
    refine ⟨(f ⟨p, hpA⟩).1, fun x hx hxi ↦ ?_⟩
    by_cases hxp : x = p
    · subst hxp; rfl
    · have hadj : G.Adj p x := compl_completeMultipartite_adj.mpr ⟨Ne.symm hxp, hpi.trans hxi.symm⟩
      exact (compl_completeMultipartite_adj.mp (f.map_adj
        (show (G.induce (A : Set (Σ _ : ℕ, ℕ))).Adj ⟨p, hpA⟩ ⟨x, hx⟩ from hadj))).2.symm
  have hfib : ∀ i : ℕ, ∃ σ : ℕ ≃ ℕ, ∃ c : ℕ,
      ∀ x (hx : x ∈ A), x.1 = i → f ⟨x, hx⟩ = ⟨c, σ x.2⟩ := by
    intro i
    by_cases hne : (A.filter (fun p ↦ p.1 = i)).Nonempty
    · obtain ⟨c, hc⟩ := hpart i hne
      let Ai : Finset ℕ := (A.filter (fun p ↦ p.1 = i)).image Sigma.snd
      have hAi : ∀ n ∈ Ai, (⟨i, n⟩ : Σ _ : ℕ, ℕ) ∈ A := fun n hn ↦ by
        obtain ⟨⟨j, m⟩, hm, rfl⟩ := Finset.mem_image.mp hn
        exact (Finset.mem_filter.mp hm).2 ▸ (Finset.mem_filter.mp hm).1
      let g : Ai → ℕ := fun n ↦ (f ⟨⟨i, n.1⟩, hAi n.1 n.2⟩).2
      have hginj : Function.Injective g := fun n₁ n₂ hgn ↦ by
        by_contra hne_n
        have hadj : G.Adj ⟨i, n₁.1⟩ ⟨i, n₂.1⟩ := compl_completeMultipartite_adj.mpr
          ⟨fun h ↦ hne_n (Subtype.ext (eq_of_heq (Sigma.ext_iff.mp h).2)), rfl⟩
        have hfadj := compl_completeMultipartite_adj.mp (f.map_adj
          (show (G.induce (A : Set (Σ _ : ℕ, ℕ))).Adj
            ⟨⟨i, n₁.1⟩, hAi n₁.1 n₁.2⟩ ⟨⟨i, n₂.1⟩, hAi n₂.1 n₂.2⟩ from hadj))
        have heq1 : (f ⟨⟨i, n₁.1⟩, hAi n₁.1 n₁.2⟩).1 = (f ⟨⟨i, n₂.1⟩, hAi n₂.1 n₂.2⟩).1 :=
          (hc _ (hAi n₁.1 n₁.2) rfl).trans (hc _ (hAi n₂.1 n₂.2) rfl).symm
        exact hfadj.1 (Sigma.ext heq1 (heq_of_eq hgn))
      obtain ⟨σ, hσ⟩ := exists_equiv_agree_of_injective Ai g hginj
      refine ⟨σ, c, fun ⟨j, m⟩ hx hji ↦ ?_⟩
      subst hji
      have hm : m ∈ Ai := Finset.mem_image.mpr ⟨⟨j, m⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩
      exact Sigma.ext (hc ⟨j, m⟩ hx rfl) (heq_of_eq (hσ ⟨m, hm⟩).symm)
    · exact ⟨Equiv.refl ℕ, i, fun x hx hxi ↦ False.elim (hne ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩)⟩
  let FFun : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p ↦
    ⟨Classical.choose (Classical.choose_spec (hfib p.1)), Classical.choose (hfib p.1) p.2⟩
  refine ⟨⟨FFun, fun {p q} hadj ↦ ?_⟩, fun x ↦ ?_⟩
  · rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
    obtain ⟨hpq, hij⟩ := compl_completeMultipartite_adj.mp hadj
    dsimp at hij; subst hij
    have hne_xy : x ≠ y := fun h ↦ hpq (by subst h; rfl)
    refine compl_completeMultipartite_adj.mpr ⟨fun h ↦ hne_xy
      ((Classical.choose (hfib i)).injective (eq_of_heq (Sigma.ext_iff.mp h).2)), rfl⟩
  · exact ((Classical.choose_spec (Classical.choose_spec (hfib x.1.1))) x.1 x.2 rfl).symm

/-- On `ω · K_ω`, every vertex has infinite neighborhood while property `(△)` fails. -/
theorem infinite_neighborSet_and_not_hasConeProperty_compl_completeMultipartite_nat :
    (∀ v : Σ _ : ℕ, ℕ,
      ((completeMultipartiteGraph (fun _ : ℕ ↦ ℕ))ᶜ.neighborSet v).Infinite) ∧
    ¬ (completeMultipartiteGraph (fun _ : ℕ ↦ ℕ))ᶜ.HasConeProperty := by
  refine ⟨fun ⟨i, x⟩ ↦ ?_, fun h ↦ ?_⟩
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ (⟨i, x + n + 1⟩ : Σ _ : ℕ, ℕ))
      (fun a b hab ↦ by simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at hab; omega)
      fun n ↦ compl_completeMultipartite_adj.mpr ⟨fun h ↦ by
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at h; omega, rfl⟩
  · obtain ⟨c, hc⟩ := h {⟨0, 0⟩, ⟨1, 0⟩}
    have h0 := (compl_completeMultipartite_adj.mp (mem_commonNeighborsOf.mp hc ⟨0, 0⟩ (by simp))).2
    have h1 := (compl_completeMultipartite_adj.mp (mem_commonNeighborsOf.mp hc ⟨1, 0⟩ (by simp))).2
    dsimp at h0 h1; omega

/-- Negative witness: `(⊤ : SimpleGraph (Fin 3))` does not satisfy property `(△)`. -/
theorem not_hasConeProperty_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).HasConeProperty := by
  intro h
  obtain ⟨c, hc⟩ := h Finset.univ
  exact (⊤ : SimpleGraph (Fin 3)).loopless.irrefl c
    (mem_commonNeighborsOf.mp hc c (Finset.mem_univ c))

/-- Positive witness: `(⊥ : SimpleGraph ℕ)` satisfies property `(∴)`. -/
theorem hasCoConeProperty_bot_nat : (⊥ : SimpleGraph ℕ).HasCoConeProperty := fun S ↦
  ⟨S.sup id + 1, fun hmem ↦ Nat.not_succ_le_self _ (Finset.le_sup (f := id) hmem), fun _ _ h ↦ h⟩

/-- Negative witness: `(⊤ : SimpleGraph ℕ)` does not satisfy property `(∴)`. -/
theorem not_hasCoConeProperty_top_nat : ¬ (⊤ : SimpleGraph ℕ).HasCoConeProperty := by
  intro h
  obtain ⟨d, hd, hadj⟩ := h {0}
  exact hadj 0 (Finset.mem_singleton_self 0) (Finset.mem_singleton.not.mp hd)

/-- Witness: `(⊥ : SimpleGraph ℕ).indepNumENat = ⊤`. -/
theorem indepNumENat_bot_nat : (⊥ : SimpleGraph ℕ).indepNumENat = ⊤ := by simp

/-- Witness: `(⊤ : SimpleGraph ℕ).indepNumENat = 1`. -/
theorem indepNumENat_top_nat : (⊤ : SimpleGraph ℕ).indepNumENat = 1 := by simp

end Witnesses

end SimpleGraph
