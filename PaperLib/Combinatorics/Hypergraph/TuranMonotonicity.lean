module

public import PaperLib.Combinatorics.Hypergraph.TuranDensity

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Homomorphism Monotonicity of Hypergraph Turán Density

This module develops complete-hypergraph Turán vanishing, finite homomorphic image families,
hypergraph blowups, the Erdős `v`-partite `v`-graph supersaturation lemma, and homomorphism
monotonicity of Turán density over `TauCeti.UniformHypergraph`
(`PaperLib.Combinatorics.Hypergraph.TuranDensity`):

1. **Complete-hypergraph Turán numbers and densities**: `singleTuranNumber_complete_self_eq_zero`
   and `singleTuranDensity_complete_self_eq_zero` for all uniformities `r : ℕ`.
2. **Homomorphic images and hom-freeness equivalence**: `homImage`, `homImagesFamily`,
   `finite_homImagesFamily`, and `isFree_homImagesFamily_iff`, reducing homomorphism-freeness to
   embedding-freeness of the finite family of homomorphic images.
3. **Hypergraph blowups**: `blowup`, `isHom_fst_blowup`, and `embeds_blowup_of_isHom` (every
   homomorphism `F → F'` induces an embedding of `F` into `F'.blowup |V(F)|`).
4. **Erdős (1964) `v`-partite `v`-graph lemma**: `exists_complete_multipartite_of_dense_tuples`
   and `exists_blowup_embeds_of_many_copies`.
5. **Homomorphism monotonicity of Turán density**: `turanDensity_mono_of_forall_exists_isHom`,
   `turanDensity_homImagesFamily`, `singleTuranDensity_mono_of_isHom`, and non-vacuity/separation
   witnesses via the `4`-cycle `SimpleGraph.cycleGraph 4`.

## Main declarations

- `TauCeti.UniformHypergraph.singleTuranNumber_complete_self_eq_zero`,
  `TauCeti.UniformHypergraph.singleTuranDensity_complete_self_eq_zero`
- `TauCeti.UniformHypergraph.homImage`, `TauCeti.UniformHypergraph.homImagesFamily`,
  `TauCeti.UniformHypergraph.finite_homImagesFamily`,
  `TauCeti.UniformHypergraph.isFree_homImagesFamily_iff`
- `TauCeti.UniformHypergraph.blowup`, `TauCeti.UniformHypergraph.isHom_fst_blowup`,
  `TauCeti.UniformHypergraph.embeds_blowup_of_isHom`
- `TauCeti.UniformHypergraph.exists_complete_multipartite_of_dense_tuples`,
  `TauCeti.UniformHypergraph.exists_blowup_embeds_of_many_copies`
- `TauCeti.UniformHypergraph.turanDensity_mono_of_forall_exists_isHom`,
  `TauCeti.UniformHypergraph.turanDensity_homImagesFamily`,
  `TauCeti.UniformHypergraph.singleTuranDensity_mono_of_isHom`,
  `TauCeti.UniformHypergraph.singleTuranDensity_cycleGraph_four_eq_zero`

## References

- P. Erdős, "On extremal problems of graphs and generalized graphs", Israel J. Math. 2 (1964),
  183–190.
- G. Katona, T. Nemetz, and M. Simonovits, "On a problem of Turán in the theory of graphs",
  Mat. Lapok 15 (1964), 228–238.
- W. G. Brown and M. Simonovits, "Digraph extremal problems, hypergraph extremal problems, and
  the densities of graph structures", Discrete Math. 48 (1984), 147–162.
-/

public section

open Finset Filter

namespace TauCeti.UniformHypergraph

/-! ### Complete hypergraph Turán vanishing -/

section CompleteSelf

/-- For every uniformity `r : ℕ` and vertex count `n : ℕ`, the single-hypergraph Turán number
`singleTuranNumber (complete r (Fin r)) n` is `0`, since any hypergraph with an edge embeds
`complete r (Fin r)`. -/
@[simp] theorem singleTuranNumber_complete_self_eq_zero (r n : ℕ) :
    singleTuranNumber (complete r (Fin r)) n = 0 := by
  rw [singleTuranNumber_def, turanNumber_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
  rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
  suffices hzero : H.edges = ∅ by simp [hzero]
  by_contra hne
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, he⟩
  let eFin : Fin r ≃ ↥e := (e.equivFinOfCardEq (H.edge_card e he)).symm
  let f : Fin r → Fin n := fun i ↦ (eFin i).1
  refine hH (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨Subtype.val_injective.comp eFin.injective,
    isHom_iff.mpr fun a ha ↦ ?_⟩⟩)
  have himg : a.image f = e := by
    rw [Finset.eq_univ_of_card a (by simpa using mem_edges_complete.mp ha)]
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eFin i).2, fun hx ↦ ⟨eFin.symm ⟨x, hx⟩, by simp [f]⟩⟩
  rwa [himg]

/-- For every uniformity `r : ℕ`, the Turán density of the single-edge hypergraph
`complete r (Fin r)` is `0`. -/
@[simp] theorem singleTuranDensity_complete_self_eq_zero (r : ℕ) :
    singleTuranDensity (complete r (Fin r)) = 0 := by
  refine le_antisymm ?_ (singleTuranDensity_nonneg _)
  have h := singleTuranDensity_le_singleTuranNumber_div_choose (complete r (Fin r)) (n := r) le_rfl
  rw [singleTuranNumber_complete_self_eq_zero] at h
  simpa using h

end CompleteSelf

/-! ### Homomorphic images and hom-freeness equivalence -/

section HomImages

variable {r : ℕ}

/-- The **homomorphic image** of an `r`-uniform hypergraph `F` along a vertex map `f : U → V`
that is injective on every edge of `F`. -/
def homImage {U V : Type*} [DecidableEq V] (F : UniformHypergraph r U) (f : U → V)
    (hf : ∀ e ∈ F.edges, Set.InjOn f e) : UniformHypergraph r V where
  edges := F.edges.image (Finset.image f)
  edge_card _ he' := by
    rcases mem_image.mp he' with ⟨e, he, rfl⟩
    rw [card_image_of_injOn (hf e he)]
    exact F.edge_card e he

/-- Definitional unfolding of `F.homImage f hf`. -/
lemma homImage_def {U V : Type*} [DecidableEq V] (F : UniformHypergraph r U) (f : U → V)
    (hf : ∀ e ∈ F.edges, Set.InjOn f e) :
    F.homImage f hf = ⟨F.edges.image (Finset.image f), fun _ he' ↦ by
      rcases mem_image.mp he' with ⟨e, he, rfl⟩
      rw [card_image_of_injOn (hf e he)]
      exact F.edge_card e he⟩ := by rfl

/-- The edge finset of `F.homImage f hf` is `F.edges.image (Finset.image f)`. -/
@[simp, grind =] lemma edges_homImage {U V : Type*} [DecidableEq V] (F : UniformHypergraph r U)
    (f : U → V) (hf : ∀ e ∈ F.edges, Set.InjOn f e) :
    (F.homImage f hf).edges = F.edges.image (Finset.image f) := by rfl

/-- Membership characterization for edges of `F.homImage f hf`. -/
lemma mem_edges_homImage_iff {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U} {f : U → V} {hf : ∀ e ∈ F.edges, Set.InjOn f e}
    {e' : Finset V} : e' ∈ (F.homImage f hf).edges ↔ ∃ e ∈ F.edges, e.image f = e' := by
  rw [edges_homImage, mem_image]

/-- The map `f` is a hypergraph homomorphism from `F` to `F.homImage f hf`. -/
lemma isHom_homImage {U V : Type*} [DecidableEq V] (F : UniformHypergraph r U) (f : U → V)
    (hf : ∀ e ∈ F.edges, Set.InjOn f e) : F.IsHom (F.homImage f hf) f :=
  isHom_iff.mpr fun e he ↦ mem_edges_homImage_iff.mpr ⟨e, he, rfl⟩

/-- Homomorphisms out of `F.homImage f hf` correspond to homomorphisms out of `F` factoring
through `f`. -/
@[simp, grind =] lemma isHom_homImage_iff {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {f : U → V} {hf : ∀ e ∈ F.edges, Set.InjOn f e}
    {H : UniformHypergraph r W} {g : V → W} :
    (F.homImage f hf).IsHom H g ↔ F.IsHom H (g ∘ f) := by
  simp only [isHom_iff, mem_edges_homImage_iff]
  refine ⟨fun h e he ↦ ?_, fun h e' ⟨e, he, heq⟩ ↦ ?_⟩
  · simpa only [image_image] using h (e.image f) ⟨e, he, rfl⟩
  · subst heq; simpa only [image_image] using h e he

/-- The homomorphic image of the empty hypergraph is empty. -/
@[simp] lemma homImage_empty {U V : Type*} [DecidableEq V] (f : U → V)
    (hf : ∀ e ∈ (empty r U).edges, Set.InjOn f e) :
    (empty r U).homImage f hf = empty r V := by
  ext e'
  rw [mem_edges_homImage_iff]
  simp only [edges_empty, notMem_empty, false_and, exists_false]

/-- Taking a homomorphic image does not increase the edge count. -/
lemma card_edges_homImage_le {U V : Type*} [DecidableEq V] (F : UniformHypergraph r U) (f : U → V)
    (hf : ∀ e ∈ F.edges, Set.InjOn f e) : #(F.homImage f hf).edges ≤ #F.edges := by
  rw [edges_homImage]; exact card_image_le

/-- The family of all homomorphic images `⟨m', F'⟩` (`m' ≤ m`) of members `⟨m, F⟩ ∈ ℱ`. -/
def homImagesFamily (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    Set (Σ m : ℕ, UniformHypergraph r (Fin m)) :=
  {G | ∃ F ∈ ℱ, ∃ φ : Fin F.1 → Fin G.1, F.2.IsHom G.2 φ ∧ G.1 ≤ F.1}

/-- Definitional unfolding of `homImagesFamily ℱ`. -/
lemma homImagesFamily_def (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    homImagesFamily ℱ =
      {G | ∃ F ∈ ℱ, ∃ φ : Fin F.1 → Fin G.1, F.2.IsHom G.2 φ ∧ G.1 ≤ F.1} := by rfl

/-- Membership characterization for `homImagesFamily ℱ`. -/
@[simp, grind =] lemma mem_homImagesFamily_iff
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {G : Σ m : ℕ, UniformHypergraph r (Fin m)} :
    G ∈ homImagesFamily ℱ ↔
      ∃ F ∈ ℱ, ∃ φ : Fin F.1 → Fin G.1, F.2.IsHom G.2 φ ∧ G.1 ≤ F.1 := Iff.rfl

/-- Every family `ℱ` is contained in `homImagesFamily ℱ`. -/
lemma subset_homImagesFamily (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    ℱ ⊆ homImagesFamily ℱ := fun F hF ↦
  ⟨F, hF, id, isHom_id F.2, le_rfl⟩

private lemma finite_sigma_le (r M : ℕ) :
    ({G : Σ m : ℕ, UniformHypergraph r (Fin m) | G.1 ≤ M}).Finite := by
  have hsub : {G : Σ m : ℕ, UniformHypergraph r (Fin m) | G.1 ≤ M} ⊆
      ⋃ m ∈ (Finset.range (M + 1) : Set ℕ),
        Set.range (fun H : UniformHypergraph r (Fin m) ↦
          (⟨m, H⟩ : Σ k : ℕ, UniformHypergraph r (Fin k))) := by
    rintro ⟨m, H⟩ hm
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
      ⟨H, rfl⟩
  refine (Set.Finite.biUnion (Finset.finite_toSet _) fun m _ ↦ ?_).subset hsub
  have : Finite (UniformHypergraph r (Fin m)) :=
    Finite.of_injective UniformHypergraph.edges (fun _ _ h ↦ UniformHypergraph.ext h)
  exact Set.finite_range _

/-- If `ℱ` is finite, then its homomorphic-image closure `homImagesFamily ℱ` is finite. -/
theorem finite_homImagesFamily {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hℱ : ℱ.Finite) : (homImagesFamily ℱ).Finite := by
  have hsub : homImagesFamily ℱ ⊆
      ⋃ F ∈ ℱ, {G : Σ m : ℕ, UniformHypergraph r (Fin m) | G.1 ≤ F.1} := by
    intro G hG
    rcases mem_homImagesFamily_iff.mp hG with ⟨F, hF, _, _, hle⟩
    exact Set.mem_biUnion hF hle
  exact (hℱ.biUnion fun F _ ↦ finite_sigma_le r F.1).subset hsub

/-- **Hom-freeness vs. embedding-freeness**: `H` is `(homImagesFamily ℱ)`-free if and only if
no `F ∈ ℱ` admits a homomorphism into `H`. -/
theorem isFree_homImagesFamily_iff {W : Type*} [DecidableEq W]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {H : UniformHypergraph r W} :
    H.IsFree (homImagesFamily ℱ) ↔ ∀ F ∈ ℱ, ∀ φ : Fin F.1 → W, ¬ F.2.IsHom H φ := by
  rw [isFree_iff]
  refine ⟨fun hfree F hF φ hφ ↦ ?_, fun hno G hG hGemb ↦ ?_⟩
  · let S : Finset W := (univ : Finset (Fin F.1)).image φ
    let eS : ↥S ≃ Fin #S := S.equivFinOfCardEq rfl
    let φ₀ : Fin F.1 → Fin #S := fun i ↦ eS ⟨φ i, mem_image_of_mem φ (mem_univ i)⟩
    let ψ : Fin #S → W := fun j ↦ (eS.symm j).1
    have hcomp : ψ ∘ φ₀ = φ := funext fun i ↦ by simp [ψ, φ₀]
    have hinj : ∀ e ∈ F.2.edges, Set.InjOn φ₀ e := fun e he x hx y hy hxy ↦ by
      have hxy' : φ x = φ y := by
        calc φ x = ψ (φ₀ x) := congrFun hcomp.symm x
          _ = ψ (φ₀ y) := by rw [hxy]
          _ = φ y := congrFun hcomp y
      exact hφ.injOn he hx hy hxy'
    let F' : UniformHypergraph r (Fin #S) := F.2.homImage φ₀ hinj
    have hmem : ⟨#S, F'⟩ ∈ homImagesFamily ℱ :=
      mem_homImagesFamily_iff.mpr ⟨F, hF, φ₀, F.2.isHom_homImage φ₀ hinj,
        card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin F.1))⟩
    have hψ_inj : Function.Injective ψ := Subtype.val_injective.comp eS.symm.injective
    have hψ_hom : F'.IsHom H ψ :=
      isHom_homImage_iff.mpr (hcomp.symm ▸ hφ)
    exact hfree ⟨#S, F'⟩ hmem (embeds_iff.mpr ⟨ψ, isEmbed_iff.mpr ⟨hψ_inj, hψ_hom⟩⟩)
  · rcases mem_homImagesFamily_iff.mp hG with ⟨F, hF, φ, hφ, _⟩
    rcases embeds_iff.mp hGemb with ⟨ψ, hψ⟩
    exact hno F hF (ψ ∘ φ) ((isEmbed_iff.mp hψ).2.comp hφ)

end HomImages

/-! ### Hypergraph blowups -/

section Blowup

variable {r : ℕ} {U V : Type*}

/-- The **`t`-blowup** `F.blowup t` of an `r`-uniform hypergraph `F` on `U`: vertices are
`U × Fin t`, and an `r`-element subset `e'` is an edge iff `e'.image Prod.fst ∈ F.edges`. -/
def blowup [DecidableEq U] (F : UniformHypergraph r U) (t : ℕ) :
    UniformHypergraph r (U × Fin t) where
  edges := ((F.edges.biUnion id ×ˢ (univ : Finset (Fin t))).powersetCard r).filter
    fun e' ↦ e'.image Prod.fst ∈ F.edges
  edge_card _ he' := (mem_powersetCard.mp (mem_filter.mp he').1).2

/-- Definitional unfolding of `F.blowup t`. -/
lemma blowup_def [DecidableEq U] (F : UniformHypergraph r U) (t : ℕ) :
    F.blowup t = ⟨((F.edges.biUnion id ×ˢ (univ : Finset (Fin t))).powersetCard r).filter
      fun e' ↦ e'.image Prod.fst ∈ F.edges,
      fun _ he' ↦ (mem_powersetCard.mp (mem_filter.mp he').1).2⟩ := by rfl

/-- The hyperedge finset of `F.blowup t`. -/
lemma edges_blowup [DecidableEq U] (F : UniformHypergraph r U) (t : ℕ) :
    (F.blowup t).edges =
      ((F.edges.biUnion id ×ˢ (univ : Finset (Fin t))).powersetCard r).filter
        fun e' ↦ e'.image Prod.fst ∈ F.edges := by rfl

/-- Membership characterization for edges of `F.blowup t`. -/
@[simp, grind =] lemma mem_edges_blowup_iff [DecidableEq U] {F : UniformHypergraph r U} {t : ℕ}
    {e' : Finset (U × Fin t)} :
    e' ∈ (F.blowup t).edges ↔ e'.image Prod.fst ∈ F.edges ∧ #e' = r := by
  rw [edges_blowup, mem_filter, mem_powersetCard]
  refine ⟨fun ⟨⟨_, hcard⟩, himg⟩ ↦ ⟨himg, hcard⟩, fun ⟨himg, hcard⟩ ↦ ⟨⟨?_, hcard⟩, himg⟩⟩
  intro p hp
  exact mem_product.mpr ⟨mem_biUnion.mpr ⟨e'.image Prod.fst, himg, mem_image_of_mem _ hp⟩,
    mem_univ _⟩

/-- The projection `Prod.fst` is injective on every edge of `F.blowup t`. -/
lemma injOn_fst_of_mem_edges_blowup [DecidableEq U] {F : UniformHypergraph r U} {t : ℕ}
    {e' : Finset (U × Fin t)} (he' : e' ∈ (F.blowup t).edges) :
    Set.InjOn Prod.fst (e' : Set (U × Fin t)) := by
  rcases mem_edges_blowup_iff.mp he' with ⟨himg, hcard⟩
  exact Finset.injOn_of_card_image_eq (by rw [F.edge_card _ himg, hcard])

/-- First-coordinate projection is a homomorphism from `F.blowup t` to `F`. -/
lemma isHom_fst_blowup [DecidableEq U] (F : UniformHypergraph r U) (t : ℕ) :
    (F.blowup t).IsHom F Prod.fst :=
  isHom_iff.mpr fun _ he' ↦ (mem_edges_blowup_iff.mp he').1

/-- The `t`-blowup of the empty hypergraph is empty. -/
@[simp] lemma blowup_empty [DecidableEq U] (t : ℕ) :
    (empty r U).blowup t = empty r (U × Fin t) := by
  ext e'; simp

/-- Subhypergraph inclusion passes to blowups. -/
lemma blowup_mono [DecidableEq U] {F₁ F₂ : UniformHypergraph r U} (h : F₁.edges ⊆ F₂.edges)
    (t : ℕ) : (F₁.blowup t).edges ⊆ (F₂.blowup t).edges := fun _ he' ↦ by
  rcases mem_edges_blowup_iff.mp he' with ⟨himg, hcard⟩
  exact mem_edges_blowup_iff.mpr ⟨h himg, hcard⟩

/-- A smaller blowup embeds into a larger blowup. -/
lemma blowup_embeds_blowup_of_le [DecidableEq U] (F : UniformHypergraph r U) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : (F.blowup t₁).Embeds (F.blowup t₂) := by
  let f : U × Fin t₁ → U × Fin t₂ := fun p ↦ (p.1, Fin.castLE ht p.2)
  have hfinj : Function.Injective f := fun p₁ p₂ hEq ↦ by
    rcases Prod.ext_iff.mp hEq with ⟨h1, h2⟩
    exact Prod.ext h1 (Fin.castLE_injective ht h2)
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e' he' ↦ ?_⟩⟩
  rcases mem_edges_blowup_iff.mp he' with ⟨himg, hcard⟩
  refine mem_edges_blowup_iff.mpr ⟨?_, by rw [card_image_of_injective _ hfinj, hcard]⟩
  rwa [image_image]

/-- **Homomorphism-to-blowup embedding**: if `F` admits a homomorphism `φ` into `F'`, then `F`
embeds into `F'.blowup (Fintype.card U)`. -/
theorem embeds_blowup_of_isHom [Fintype U] [DecidableEq V] {F : UniformHypergraph r U}
    {F' : UniformHypergraph r V} {φ : U → V} (hφ : F.IsHom F' φ) :
    F.Embeds (F'.blowup (Fintype.card U)) := by
  let idx : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let ψ : U → V × Fin (Fintype.card U) := fun u ↦ (φ u, idx u)
  have hψinj : Function.Injective ψ := fun _ _ hEq ↦ idx.injective (Prod.ext_iff.mp hEq).2
  refine embeds_iff.mpr ⟨ψ, isEmbed_iff.mpr ⟨hψinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  refine mem_edges_blowup_iff.mpr ⟨?_, ?_⟩
  · have himg : (e.image ψ).image Prod.fst = e.image φ := by
      ext v; simp [ψ]
    rw [himg]
    exact hφ.image_mem he
  · rw [card_image_of_injective _ hψinj, F.edge_card e he]

end Blowup

/-! ### Erdős `v`-partite `v`-graph lemma and blowup supersaturation -/

section ErdosPartite

private lemma pow_le_two_pow_mul_factorial_mul_choose_add (d t : ℕ) :
    d ^ t ≤ 2 ^ t * (t.factorial * d.choose t) + (2 * t) ^ t := by
  by_cases hd : d < 2 * t
  · exact (Nat.pow_le_pow_left hd.le t).trans (Nat.le_add_left _ _)
  · have hd_ge : 2 * t ≤ d := not_lt.mp hd
    refine le_trans ?_ (Nat.le_add_right _ _)
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      ← show (∏ _j ∈ range t, 2) = 2 ^ t by simp, ← prod_mul_distrib,
      ← show (∏ _j ∈ range t, d) = d ^ t by simp]
    refine Finset.prod_le_prod fun j hj ↦ ?_
    have hjlt : j < t := mem_range.mp hj
    omega

private lemma exists_pairwiseDisjoint_subset_card_eq {α : Type*} (t : ℕ) :
    ∀ {k : ℕ} (A : Fin k → Finset α), (∀ i, k * t ≤ #(A i)) →
      ∃ B : Fin k → Finset α, (∀ i, B i ⊆ A i) ∧ (∀ i, #(B i) = t) ∧
        Pairwise (fun i j ↦ Disjoint (B i) (B j))
  | 0, _, _ => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | k + 1, A, hA => by
    classical
    have hA' : ∀ i : Fin k, k * t ≤ #(A i.castSucc) := fun i ↦
      (Nat.mul_le_mul_right t (Nat.le_succ k)).trans (hA i.castSucc)
    rcases exists_pairwiseDisjoint_subset_card_eq t (fun i : Fin k ↦ A i.castSucc) hA' with
      ⟨B₀, hBsub, hBcard, hBdisj⟩
    let U : Finset α := (univ : Finset (Fin k)).biUnion B₀
    have hUcard : #U ≤ k * t := by
      calc #U ≤ ∑ i : Fin k, #(B₀ i) := card_biUnion_le
        _ = ∑ _i : Fin k, t := sum_congr rfl fun i _ ↦ hBcard i
        _ = k * t := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hdiff : t ≤ #(A (Fin.last k) \ U) := by
      have hle : #(A (Fin.last k)) ≤ #(A (Fin.last k) \ U) + #U := by
        calc #(A (Fin.last k)) ≤ #(A (Fin.last k) ∪ U) := card_le_card subset_union_left
          _ = #((A (Fin.last k) \ U) ∪ U) := by rw [sdiff_union_self_eq_union]
          _ ≤ #(A (Fin.last k) \ U) + #U := card_union_le _ _
      have hlast := hA (Fin.last k)
      rw [Nat.succ_mul] at hlast
      omega
    rcases Finset.exists_subset_card_eq hdiff with ⟨Bk, hBksub, hBkcard⟩
    refine ⟨Fin.snoc B₀ Bk, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hBksub.trans sdiff_subset
      | cast j => simpa using hBsub j
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using hBkcard
      | cast j => simpa using hBcard j
    · intro i₁ i₂ hne
      cases i₁ using Fin.lastCases with
      | last =>
        cases i₂ using Fin.lastCases with
        | last => exact absurd rfl hne
        | cast j₂ =>
          rw [Fin.snoc_last, Fin.snoc_castSucc, Finset.disjoint_left]
          intro x hx₁ hx₂
          exact (mem_sdiff.mp (hBksub hx₁)).2 (mem_biUnion.mpr ⟨j₂, mem_univ _, hx₂⟩)
      | cast j₁ =>
        cases i₂ using Fin.lastCases with
        | last =>
          rw [Fin.snoc_castSucc, Fin.snoc_last, Finset.disjoint_right]
          intro x hx₂ hx₁
          exact (mem_sdiff.mp (hBksub hx₂)).2 (mem_biUnion.mpr ⟨j₁, mem_univ _, hx₁⟩)
        | cast j₂ =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hBdisj fun hEq ↦ hne (congrArg Fin.castSucc hEq)

/-- **Erdős (1964) `v`-partite `v`-graph lemma**: for any `v t : ℕ` and `c > 0`, every
sufficiently large `n` and every `C ⊆ (Fin v → Fin n)` with `#C ≥ c * n ^ v` contains a complete
`v`-partite grid `∏ i, S i` with `#(S i) = t` for every `i : Fin v`. -/
theorem exists_complete_multipartite_of_dense_tuples (v t : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ C : Finset (Fin v → Fin n),
      c * (n : ℝ) ^ v ≤ (#C : ℝ) →
      ∃ S : Fin v → Finset (Fin n),
        (∀ i, #(S i) = t) ∧ (∀ x : Fin v → Fin n, (∀ i, x i ∈ S i) → x ∈ C) := by
  induction v generalizing c with
  | zero =>
    refine ⟨0, fun n _ C hcC ↦ ?_⟩
    have hCpos : 0 < #C := by
      have hc1 : 0 < (#C : ℝ) := lt_of_lt_of_le (by simpa using hc) (by simpa using hcC)
      exact Nat.cast_pos.mp hc1
    rcases Finset.card_pos.mp hCpos with ⟨x₀, hx₀⟩
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun x _ ↦ ?_⟩
    rwa [Subsingleton.elim x x₀]
  | succ v ih =>
    by_cases ht : t = 0
    · refine ⟨0, fun n _ C _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ by simp [ht], fun x hx ↦ ?_⟩⟩
      exact absurd (hx ⟨0, Nat.succ_pos v⟩) (notMem_empty _)
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
      let c' : ℝ := c ^ t / (2 ^ (t + 1) * (t.factorial : ℝ))
      have hc' : 0 < c' := by positivity
      rcases ih hc' with ⟨N₁, hN₁⟩
      let N₂ : ℕ := Nat.ceil (2 * (2 * (t : ℝ)) ^ t / c ^ t) + 1
      refine ⟨max N₁ (max t N₂), fun n hn C hcC ↦ ?_⟩
      have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have htn : t ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hnN₂
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      let U : Finset (Fin v → Fin n) := univ
      have hUcard : #U = n ^ v := by simp [U]
      have hUpos : (0 : ℝ) < (#U : ℝ) := by rw [hUcard]; positivity
      let d : (Fin v → Fin n) → ℕ := fun u ↦ #(univ.filter fun b : Fin n ↦ Fin.snoc u b ∈ C)
      have hsum_d : ∑ u ∈ U, d u = #C := by
        rw [← card_sigma]
        refine card_bij (fun p _ ↦ Fin.snoc p.1 p.2)
          (fun _ hp ↦ (mem_filter.mp (mem_sigma.mp hp).2).2)
          (fun _ _ _ _ hEq ↦ Sigma.ext (Fin.snoc_inj.mp hEq).1
            (heq_of_eq (Fin.snoc_inj.mp hEq).2))
          (fun x hx ↦ ⟨⟨Fin.init x, x (Fin.last v)⟩,
            mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
              by rwa [Fin.snoc_init_self]⟩⟩, Fin.snoc_init_self x⟩)
      have hpow_sum : c ^ t * (n : ℝ) ^ (v + t) ≤ ∑ u ∈ U, (d u : ℝ) ^ t := by
        let w : (Fin v → Fin n) → ℝ := fun _ ↦ 1 / (#U : ℝ)
        have hw0 : ∀ u ∈ U, 0 ≤ w u := fun _ _ ↦ by positivity
        have hw1 : ∑ u ∈ U, w u = 1 := by
          rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hUpos.ne']
        have hjensen := Real.pow_arith_mean_le_arith_mean_pow U w (fun u ↦ (d u : ℝ))
          hw0 hw1 (fun _ _ ↦ Nat.cast_nonneg _) t
        have hmean_ge : c * (n : ℝ) ≤ ∑ u ∈ U, w u * (d u : ℝ) := by
          rw [← mul_sum, ← Nat.cast_sum, hsum_d, hUcard, Nat.cast_pow, one_div,
            inv_mul_eq_div, le_div_iff₀ (pow_pos hn_pos v)]
          calc c * (n : ℝ) * (n : ℝ) ^ v = c * (n : ℝ) ^ (v + 1) := by rw [pow_succ]; ring
            _ ≤ (#C : ℝ) := hcC
        have hpow_mean : (c * (n : ℝ)) ^ t ≤ (∑ u ∈ U, w u * (d u : ℝ)) ^ t :=
          pow_le_pow_left₀ (by positivity) hmean_ge t
        have hrhs : (∑ u ∈ U, w u * (d u : ℝ) ^ t) * (#U : ℝ) = ∑ u ∈ U, (d u : ℝ) ^ t := by
          dsimp only [w]
          rw [← mul_sum]
          field_simp [hUpos.ne']
        calc c ^ t * (n : ℝ) ^ (v + t)
            = (c * (n : ℝ)) ^ t * (n : ℝ) ^ v := by rw [mul_pow, pow_add]; ring
          _ = (c * (n : ℝ)) ^ t * (#U : ℝ) := by rw [hUcard, Nat.cast_pow]
          _ ≤ (∑ u ∈ U, w u * (d u : ℝ) ^ t) * (#U : ℝ) :=
              mul_le_mul_of_nonneg_right (hpow_mean.trans hjensen) hUpos.le
          _ = ∑ u ∈ U, (d u : ℝ) ^ t := hrhs
      have herr_bound : (n : ℝ) ^ v * (2 * (t : ℝ)) ^ t ≤ (1 / 2) * c ^ t * (n : ℝ) ^ (v + t) := by
        have hN₂_le : 2 * (2 * (t : ℝ)) ^ t / c ^ t ≤ (n : ℝ) := by
          have h1 : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN₂
          have h2 : 2 * (2 * (t : ℝ)) ^ t / c ^ t ≤ (N₂ : ℝ) := by
            have := Nat.le_ceil (2 * (2 * (t : ℝ)) ^ t / c ^ t)
            dsimp only [N₂]; push_cast; linarith
          exact h2.trans h1
        have hnt_le : (n : ℝ) ≤ (n : ℝ) ^ t := le_self_pow₀ (by exact_mod_cast hn1) ht
        have h2t_le : (2 * (t : ℝ)) ^ t ≤ (c ^ t / 2) * (n : ℝ) ^ t := by
          have hdiv := (div_le_iff₀ (by positivity : 0 < c ^ t)).mp (hN₂_le.trans hnt_le)
          linarith
        calc (n : ℝ) ^ v * (2 * (t : ℝ)) ^ t
            ≤ (n : ℝ) ^ v * ((c ^ t / 2) * (n : ℝ) ^ t) :=
              mul_le_mul_of_nonneg_left h2t_le (by positivity)
          _ = (1 / 2) * c ^ t * (n : ℝ) ^ (v + t) := by rw [pow_add]; ring
      have hsum_choose_ge :
          c' * (n : ℝ) ^ (v + t) ≤ ∑ u ∈ U, ((d u).choose t : ℝ) := by
        have hstep : ∀ u ∈ U, (d u : ℝ) ^ t ≤
            (2 : ℝ) ^ t * (t.factorial : ℝ) * ((d u).choose t : ℝ) + (2 * (t : ℝ)) ^ t := by
          intro u _
          have hnat := pow_le_two_pow_mul_factorial_mul_choose_add (d u) t
          have hcast : (d u : ℝ) ^ t ≤
              (2 : ℝ) ^ t * ((t.factorial : ℝ) * ((d u).choose t : ℝ)) + (2 * (t : ℝ)) ^ t := by
            exact_mod_cast hnat
          linarith
        have hsum_step : ∑ u ∈ U, (d u : ℝ) ^ t ≤
            (2 : ℝ) ^ t * (t.factorial : ℝ) * ∑ u ∈ U, ((d u).choose t : ℝ) +
              (n : ℝ) ^ v * (2 * (t : ℝ)) ^ t := by
          calc ∑ u ∈ U, (d u : ℝ) ^ t
              ≤ ∑ u ∈ U, ((2 : ℝ) ^ t * (t.factorial : ℝ) * ((d u).choose t : ℝ) +
                  (2 * (t : ℝ)) ^ t) := sum_le_sum hstep
            _ = (2 : ℝ) ^ t * (t.factorial : ℝ) * ∑ u ∈ U, ((d u).choose t : ℝ) +
                  (n : ℝ) ^ v * (2 * (t : ℝ)) ^ t := by
                rw [sum_add_distrib, ← mul_sum, sum_const, hUcard, nsmul_eq_mul, Nat.cast_pow]
        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ t * (t.factorial : ℝ) := by positivity
        have hmul_le : (1 / 2) * c ^ t * (n : ℝ) ^ (v + t) ≤
            (2 : ℝ) ^ t * (t.factorial : ℝ) * ∑ u ∈ U, ((d u).choose t : ℝ) := by
          linarith
        calc c' * (n : ℝ) ^ (v + t)
            = ((1 / 2) * c ^ t * (n : ℝ) ^ (v + t)) / ((2 : ℝ) ^ t * (t.factorial : ℝ)) := by
              dsimp only [c']; rw [pow_succ]; ring
          _ ≤ ∑ u ∈ U, ((d u).choose t : ℝ) := (div_le_iff₀ hden_pos).mpr (by linarith)
      let C_B : Finset (Fin n) → Finset (Fin v → Fin n) :=
        fun B ↦ U.filter fun u ↦ ∀ b ∈ B, Fin.snoc u b ∈ C
      have hdouble :
          ∑ B ∈ (univ : Finset (Fin n)).powersetCard t, #(C_B B) = ∑ u ∈ U, (d u).choose t := by
        have hlhs : ∑ B ∈ (univ : Finset (Fin n)).powersetCard t, #(C_B B) =
            ∑ B ∈ (univ : Finset (Fin n)).powersetCard t,
              ∑ u ∈ U, (if ∀ b ∈ B, Fin.snoc u b ∈ C then 1 else 0) := by
          refine sum_congr rfl fun B _ ↦ ?_
          rw [card_eq_sum_ones, sum_filter]
        have hrhs : ∑ u ∈ U, (d u).choose t =
            ∑ u ∈ U, ∑ B ∈ (univ : Finset (Fin n)).powersetCard t,
              (if ∀ b ∈ B, Fin.snoc u b ∈ C then 1 else 0) := by
          refine sum_congr rfl fun u _ ↦ ?_
          rw [← card_powersetCard, ← sum_filter, ← card_eq_sum_ones]
          congr 1; ext B
          simp only [mem_powersetCard, subset_univ, true_and, mem_filter]
          exact ⟨fun ⟨hsub, hcard⟩ ↦ ⟨hcard, fun b hb ↦ (mem_filter.mp (hsub hb)).2⟩,
            fun ⟨hcard, hmem⟩ ↦ ⟨fun b hb ↦ mem_filter.mpr ⟨mem_univ b, hmem b hb⟩, hcard⟩⟩
        rw [hlhs, sum_comm, hrhs]
      have hsum_CB : ∑ _B ∈ (univ : Finset (Fin n)).powersetCard t, (c' * (n : ℝ) ^ v) ≤
          ∑ B ∈ (univ : Finset (Fin n)).powersetCard t, (#(C_B B) : ℝ) := by
        have hchoose_le : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by
          have : n.choose t ≤ n ^ t :=
            (Nat.choose_le_descFactorial n t).trans (Nat.descFactorial_le_pow n t)
          exact_mod_cast this
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Nat.cast_sum, hdouble, Nat.cast_sum]
        calc (n.choose t : ℝ) * (c' * (n : ℝ) ^ v)
            ≤ (n : ℝ) ^ t * (c' * (n : ℝ) ^ v) :=
              mul_le_mul_of_nonneg_right hchoose_le (by positivity)
          _ = c' * (n : ℝ) ^ (v + t) := by rw [pow_add]; ring
          _ ≤ ∑ u ∈ U, ((d u).choose t : ℝ) := hsum_choose_ge
      have hne_pow : ((univ : Finset (Fin n)).powersetCard t).Nonempty :=
        card_pos.mp (by
          rw [card_powersetCard, card_univ, Fintype.card_fin]; exact Nat.choose_pos htn)
      rcases exists_le_of_sum_le hne_pow hsum_CB with ⟨B, hBmem, hBc⟩
      rcases hN₁ n hnN₁ (C_B B) hBc with ⟨S₀, hS₀card, hS₀mem⟩
      refine ⟨Fin.snoc S₀ B, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases with
        | last => simpa using (mem_powersetCard.mp hBmem).2
        | cast j => simpa using hS₀card j
      · intro x hx
        have hx_init : Fin.init x ∈ C_B B := hS₀mem (Fin.init x) fun i ↦ by
          simpa [Fin.init] using hx i.castSucc
        have hx_last : x (Fin.last v) ∈ B := by simpa using hx (Fin.last v)
        have hsnoc := (mem_filter.mp hx_init).2 (x (Fin.last v)) hx_last
        rwa [Fin.snoc_init_self] at hsnoc

/-- Decidability of `F.IsEmbed H` on finite decidable vertex types. -/
instance instDecidablePredIsEmbed {r : ℕ} {U V : Type*}
    [Fintype U] [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    DecidablePred (F.IsEmbed H) := fun f ↦
  decidable_of_iff (Function.Injective f ∧ F.IsHom H f) isEmbed_iff.symm

/-- **Dense-copy blowup embedding**: for any `r`-uniform hypergraph `F'` on `Fin v`, blowup
factor `t : ℕ`, and constant `c > 0`, every sufficiently large host `H` on `Fin n` with at least
`c * n ^ v` embeddings of `F'` contains an embedding of `F'.blowup t`. -/
theorem exists_blowup_embeds_of_many_copies {r v : ℕ} (F' : UniformHypergraph r (Fin v))
    (t : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ (H : UniformHypergraph r (Fin n)),
      c * (n : ℝ) ^ v ≤ (#{f : Fin v ↪ Fin n | F'.IsEmbed H f} : ℝ) →
      (F'.blowup t).Embeds H := by
  classical
  rcases exists_complete_multipartite_of_dense_tuples v (v * t) hc with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 1, fun n hn H hdense ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  let E : Finset (Fin v ↪ Fin n) := univ.filter fun f ↦ F'.IsEmbed H f
  let C : Finset (Fin v → Fin n) := E.image (fun f : Fin v ↪ Fin n ↦ (f : Fin v → Fin n))
  have hCcard : #C = #E :=
    card_image_of_injective E (fun _ _ h ↦ DFunLike.coe_injective h)
  have hCdense : c * (n : ℝ) ^ v ≤ (#C : ℝ) := by rw [hCcard]; exact hdense
  rcases hN₁ n (le_trans (le_max_left _ _) hn) C hCdense with ⟨S, hScard, hSmem⟩
  rcases exists_pairwiseDisjoint_subset_card_eq t S (fun i ↦ (hScard i).ge) with
    ⟨B, hBsub, hBcard, hBdisj⟩
  let eB : ∀ i : Fin v, Fin t ≃ ↥(B i) := fun i ↦ ((B i).equivFinOfCardEq (hBcard i)).symm
  let ψ : Fin v × Fin t → Fin n := fun p ↦ (eB p.1 p.2).1
  have hψinj : Function.Injective ψ := by
    intro p₁ p₂ hEq
    by_cases hi : p₁.1 = p₂.1
    · rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
      dsimp only at hi; subst hi
      have hj : j₁ = j₂ := (eB i₁).injective (Subtype.ext hEq)
      rw [hj]
    · have hmem₁ : ψ p₁ ∈ B p₁.1 := (eB p₁.1 p₁.2).2
      have hmem₂ : ψ p₁ ∈ B p₂.1 := hEq ▸ (eB p₂.1 p₂.2).2
      exact absurd hmem₂ (Finset.disjoint_left.mp (hBdisj hi) hmem₁)
  refine embeds_iff.mpr ⟨ψ, isEmbed_iff.mpr ⟨hψinj, isHom_iff.mpr fun e' he' ↦ ?_⟩⟩
  rcases mem_edges_blowup_iff.mp he' with ⟨he'F, _⟩
  by_cases ht : t = 0
  · subst ht
    have hCpos : 0 < #C := by
      have hpos : 0 < c * (n : ℝ) ^ v := mul_pos hc (pow_pos (Nat.cast_pos.mpr hn1) v)
      exact Nat.cast_pos.mp (hpos.trans_le hCdense)
    rcases Finset.card_pos.mp hCpos with ⟨x₀, hx₀⟩
    rcases mem_image.mp hx₀ with ⟨f₀, hf₀E, rfl⟩
    have he'_empty : e' = ∅ := Finset.eq_empty_of_forall_notMem fun p _ ↦ p.2.elim0
    subst he'_empty
    have he'F' : (∅ : Finset (Fin v)).image f₀ ∈ H.edges :=
      (isEmbed_iff.mp (mem_filter.mp hf₀E).2).2.image_mem (by simpa using he'F)
    simpa [Finset.image_empty] using he'F'
  · have hBne : ∀ i : Fin v, (B i).Nonempty := fun i ↦
      card_pos.mp (by rw [hBcard i]; exact Nat.pos_of_ne_zero ht)
    let pick : Fin v → Fin n := fun i ↦ (hBne i).choose
    let x : Fin v → Fin n := fun i ↦
      if h : ∃ j : Fin t, (i, j) ∈ e' then ψ (i, h.choose) else pick i
    have hx_mem : ∀ i, x i ∈ S i := fun i ↦ by
      dsimp only [x]
      split_ifs with h
      · exact hBsub i (eB i h.choose).2
      · exact hBsub i (hBne i).choose_spec
    rcases mem_image.mp (hSmem x hx_mem) with ⟨f, hfE, hf_eq⟩
    have hf_hom : F'.IsHom H f := (isEmbed_iff.mp (mem_filter.mp hfE).2).2
    have himg : e'.image ψ = (e'.image Prod.fst).image f := by
      rw [image_image]
      refine image_congr fun p hp ↦ ?_
      have h : ∃ j : Fin t, (p.1, j) ∈ e' := ⟨p.2, hp⟩
      have hfst := injOn_fst_of_mem_edges_blowup he'
      have hj_eq : (p.1, h.choose) = p := hfst h.choose_spec hp rfl
      have hx_val : x p.1 = ψ p := by
        dsimp only [x]
        rw [dite_eq_left h, hj_eq]
      rw [← hx_val, hf_eq]
      rfl
    rw [himg]
    exact hf_hom.image_mem he'F

end ErdosPartite

/-! ### Homomorphism monotonicity of Turán density and concrete witnesses -/

section Monotonicity

private lemma freeHypergraphs_eq_empty_of_not_isFree_empty {r n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (h : ¬ (empty r (Fin n)).IsFree ℱ) :
    freeHypergraphs r ℱ n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro G hG
  exact h ((mem_freeHypergraphs_iff.mp hG).mono_edges (by simp))

private lemma turanNumber_eq_zero_of_not_isFree_empty {r n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (h : ¬ (empty r (Fin n)).IsFree ℱ) :
    turanNumber r ℱ n = 0 := by
  rw [turanNumber_def, freeHypergraphs_eq_empty_of_not_isFree_empty h, Finset.sup_empty,
    bot_eq_zero]

private lemma turanDensity_eq_zero_of_empty_edge_mem {r : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {F : Σ m : ℕ, UniformHypergraph r (Fin m)} (hF : F ∈ ℱ) (hedge : F.2.edges = ∅) :
    turanDensity r ℱ = 0 := by
  refine le_antisymm ?_ (turanDensity_nonneg r ℱ)
  let N := max r F.1
  have hnot : ¬ (empty r (Fin N)).IsFree ℱ := by
    intro hfree
    have hle : F.1 ≤ N := le_max_right _ _
    have hemb : F.2.Embeds (empty r (Fin N)) :=
      embeds_iff.mpr ⟨Fin.castLE hle, isEmbed_iff.mpr ⟨Fin.castLE_injective hle,
        isHom_iff.mpr fun e he ↦ by rw [hedge] at he; exact absurd he (notMem_empty _)⟩⟩
    exact isFree_iff.mp hfree F hF hemb
  have hle := turanDensity_le_turanNumber_div_choose ℱ (le_max_left r F.1 : r ≤ N)
  rw [turanNumber_eq_zero_of_not_isFree_empty hnot] at hle
  simpa using hle

private lemma pow_le_two_pow_mul_factorial_mul_choose {n k : ℕ} (hk : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * (k.factorial * n.choose k) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  calc n ^ k = ∏ _j ∈ range k, n := by simp
    _ ≤ ∏ _j ∈ range k, (2 * (n + 1 - k)) :=
        Finset.prod_le_prod fun _ _ ↦ by omega
    _ = 2 ^ k * (n + 1 - k) ^ k := by rw [prod_const, card_range, mul_pow]
    _ ≤ 2 ^ k * n.descFactorial k := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n k)

private lemma card_powersetCard_superset_le {n m k : ℕ} {A : Finset (Fin n)} (hA : #A = k) :
    #(((univ : Finset (Fin n)).powersetCard m).filter (A ⊆ ·)) ≤ (n - k).choose (m - k) := by
  have hle : #(((univ : Finset (Fin n)).powersetCard m).filter (A ⊆ ·)) ≤
      #((univ \ A).powersetCard (m - k)) := by
    refine card_le_card_of_injOn (· \ A) (fun U hU ↦ ?_) fun U₁ hU₁ U₂ hU₂ hEq ↦ ?_
    · rcases mem_filter.mp (mem_coe.mp hU) with ⟨hUm, hAU⟩
      rcases mem_powersetCard.mp hUm with ⟨_, hUcard⟩
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ U) Subset.rfl,
        by rw [card_sdiff_of_subset hAU, hUcard, hA]⟩
    · have h1 := (mem_filter.mp (mem_coe.mp hU₁)).2
      have h2 := (mem_filter.mp (mem_coe.mp hU₂)).2
      rw [← union_sdiff_of_subset h1, ← union_sdiff_of_subset h2]
      exact congrArg (A ∪ ·) hEq
  rwa [card_powersetCard, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin,
    hA] at hle

private lemma subtype_val_image_eq {V : Type*} [DecidableEq V] {U f : Finset V} (hfU : f ⊆ U) :
    (f.subtype (· ∈ U)).image Subtype.val = f := by
  ext x
  simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfU hx, hx⟩⟩

private def restrictSub {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (U : Finset V) : UniformHypergraph r ↥U where
  edges := (H.induce U).edges.image (Finset.subtype (· ∈ U))
  edge_card _ he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rw [← card_image_of_injective _ Subtype.val_injective, subtype_val_image_eq hfU]
    exact H.edge_card f hfH

private lemma card_edges_restrictSub {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) : #(restrictSub H U).edges = #(H.induce U).edges :=
  card_image_of_injOn fun _ h₁ _ h₂ hEq ↦ by
    rw [← subtype_val_image_eq (mem_induce_edges_iff.mp h₁).2,
      ← subtype_val_image_eq (mem_induce_edges_iff.mp h₂).2, hEq]

private lemma isEmbed_val_restrictSub {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) : (restrictSub H U).IsEmbed H Subtype.val :=
  isEmbed_iff.mpr ⟨Subtype.val_injective, isHom_iff.mpr fun _ he ↦ by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rwa [subtype_val_image_eq hfU]⟩

/-- **Homomorphism monotonicity of Turán density**: if every hypergraph `F' ∈ ℱ'` receives a
homomorphism from some `F ∈ ℱ`, then `turanDensity r ℱ ≤ turanDensity r ℱ'`. -/
theorem turanDensity_mono_of_forall_exists_isHom {r : ℕ}
    {ℱ ℱ' : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (h : ∀ F' ∈ ℱ', ∃ F ∈ ℱ, ∃ φ : Fin F.1 → Fin F'.1, F.2.IsHom F'.2 φ) :
    turanDensity r ℱ ≤ turanDensity r ℱ' := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_contra! hlt
  let π' : ℝ := turanDensity r ℱ'
  have htend := tendsto_turanNumber_div_choose_turanDensity r ℱ'
  rcases eventually_atTop.mp (htend.eventually (gt_mem_nhds (show π' < π' + ε / 2 by linarith)))
      with ⟨M₀, hM₀⟩
  let M : ℕ := max M₀ r
  have hMr : r ≤ M := le_max_right M₀ r
  have hM_bound : (turanNumber r ℱ' M : ℝ) / (M.choose r : ℝ) < π' + ε / 2 :=
    hM₀ M (le_max_left M₀ r)
  by_cases hemptyM : (empty r (Fin M)).IsFree ℱ'
  · let 𝒮 : Set (Σ m : ℕ, UniformHypergraph r (Fin m)) := {F' ∈ ℱ' | F'.1 ≤ M}
    have h𝒮fin : 𝒮.Finite := (finite_sigma_le r M).subset fun _ hF' ↦ hF'.2
    let 𝒮f : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)) := h𝒮fin.toFinset
    let cF : (Σ m : ℕ, UniformHypergraph r (Fin m)) → ℝ := fun F' ↦
      ε / (2 * (max (#𝒮f) 1 : ℝ) * (M.choose F'.1 : ℝ) * (2 : ℝ) ^ F'.1 *
        (F'.1.factorial : ℝ))
    have hblow : ∀ F' ∈ 𝒮f, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ H : UniformHypergraph r (Fin n),
        cF F' * (n : ℝ) ^ F'.1 ≤ (#{f : Fin F'.1 ↪ Fin n | F'.2.IsEmbed H f} : ℝ) →
        ¬ H.IsFree ℱ := by
      intro F' hF'
      have hF'_mem : F' ∈ ℱ' ∧ F'.1 ≤ M := h𝒮fin.mem_toFinset.mp hF'
      rcases h F' hF'_mem.1 with ⟨F, hF, φ, hφ⟩
      have hcF_pos : 0 < cF F' := by
        have hch : 0 < M.choose F'.1 := Nat.choose_pos hF'_mem.2
        have hSpos : (0 : ℝ) < (max (#𝒮f) 1 : ℝ) := by positivity
        dsimp only [cF]
        positivity
      rcases exists_blowup_embeds_of_many_copies F'.2 F.1 hcF_pos with ⟨N₀, hN₀⟩
      refine ⟨N₀, fun n hn H hdense hHfree ↦ ?_⟩
      have hblow_emb : (F'.2.blowup F.1).Embeds H := hN₀ n hn H hdense
      have hF_emb_blow : F.2.Embeds (F'.2.blowup F.1) := by
        have htmp := embeds_blowup_of_isHom hφ
        rwa [Fintype.card_fin] at htmp
      rcases embeds_iff.mp hF_emb_blow with ⟨g₁, hg₁⟩
      rcases embeds_iff.mp hblow_emb with ⟨g₂, hg₂⟩
      exact isFree_iff.mp hHfree F hF (hg₂.comp hg₁).embeds
    let Nmax : ℕ := 𝒮f.sup fun F' ↦ if hF' : F' ∈ 𝒮f then (hblow F' hF').choose else 0
    let n : ℕ := max Nmax (max (2 * M) (max M 1))
    have hMn : M ≤ n :=
      le_trans (le_max_left M 1) (le_trans (le_max_right (2 * M) _) (le_max_right _ _))
    have h2Mn : 2 * M ≤ n := le_trans (le_max_left (2 * M) _) (le_max_right _ _)
    have hrn : r ≤ n := hMr.trans hMn
    have hnNmax : Nmax ≤ n := le_max_left _ _
    have hTuran_gt : π' + ε < (turanNumber r ℱ n : ℝ) / (n.choose r : ℝ) :=
      hlt.trans_le (turanDensity_le_turanNumber_div_choose ℱ hrn)
    have hempty_n : (empty r (Fin n)).IsFree ℱ := by
      by_contra hnot
      rw [turanNumber_eq_zero_of_not_isFree_empty hnot, Nat.cast_zero, zero_div] at hTuran_gt
      have hπ'0 : 0 ≤ π' := turanDensity_nonneg r ℱ'
      linarith
    rcases exists_isFree_card_edges_eq_turanNumber hempty_n with ⟨H, hHfree, hHcard⟩
    let PM := (univ : Finset (Fin n)).powersetCard M
    let Good := PM.filter fun U ↦ turanNumber r ℱ' M < #(H.induce U).edges
    have havg : #H.edges * (n - r).choose (M - r) = ∑ U ∈ PM, #(H.induce U).edges := by
      simpa [PM, card_univ, Fintype.card_fin] using
        (H.sum_card_edges_induce_powersetCard (univ : Finset (Fin n)) hMr
          (by simpa using hMn)).symm
    have hsum_ub : ∑ U ∈ PM, #(H.induce U).edges ≤
        #Good * M.choose r + n.choose M * turanNumber r ℱ' M := by
      have hsplit : ∑ U ∈ PM, #(H.induce U).edges ≤
          ∑ U ∈ PM, ((if U ∈ Good then M.choose r else 0) + turanNumber r ℱ' M) := by
        refine sum_le_sum fun U hU ↦ ?_
        split_ifs with hUG
        · have hle : #(H.induce U).edges ≤ M.choose r := by
            have hUcard : Fintype.card ↥U = M := by
              rw [Fintype.card_coe]; exact (mem_powersetCard.mp hU).2
            rw [← card_edges_restrictSub, ← hUcard]
            exact (restrictSub H U).card_edges_le
          omega
        · have hnot : ¬ turanNumber r ℱ' M < #(H.induce U).edges := fun hltU ↦
            hUG (mem_filter.mpr ⟨hU, hltU⟩)
          omega
      refine hsplit.trans_eq ?_
      rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (filter_subset _ _), sum_const,
        sum_const, smul_eq_mul, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
    have hGood_lb : (ε / 2) * (n.choose M : ℝ) < (#Good : ℝ) := by
      have hch_mul : (n.choose M : ℝ) * (M.choose r : ℝ) =
          (n.choose r : ℝ) * ((n - r).choose (M - r) : ℝ) := by
        exact_mod_cast Nat.choose_mul hMr
      have hMr_pos : (0 : ℝ) < (M.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hMr
      have hnM_pos : (0 : ℝ) < (n.choose M : ℝ) := by exact_mod_cast Nat.choose_pos hMn
      have hnr_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
      have hnMr_pos : (0 : ℝ) < ((n - r).choose (M - r) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hMn r)
      have havgR : (#H.edges : ℝ) * ((n - r).choose (M - r) : ℝ) ≤
          (#Good : ℝ) * (M.choose r : ℝ) + (n.choose M : ℝ) * (turanNumber r ℱ' M : ℝ) := by
        exact_mod_cast havg ▸ hsum_ub
      have hdiv_step : (#H.edges : ℝ) / (n.choose r : ℝ) ≤
          (#Good : ℝ) / (n.choose M : ℝ) + (turanNumber r ℱ' M : ℝ) / (M.choose r : ℝ) := by
        have h1 : (#H.edges : ℝ) * ((n - r).choose (M - r) : ℝ) /
            ((n.choose M : ℝ) * (M.choose r : ℝ)) = (#H.edges : ℝ) / (n.choose r : ℝ) := by
          rw [hch_mul]; field_simp [hnr_pos.ne', hnMr_pos.ne', hnM_pos.ne', hMr_pos.ne']
        have h2 : ((#Good : ℝ) * (M.choose r : ℝ) +
            (n.choose M : ℝ) * (turanNumber r ℱ' M : ℝ)) /
            ((n.choose M : ℝ) * (M.choose r : ℝ)) =
            (#Good : ℝ) / (n.choose M : ℝ) + (turanNumber r ℱ' M : ℝ) / (M.choose r : ℝ) := by
          field_simp [hnM_pos.ne', hMr_pos.ne']
        rw [← h1, ← h2]
        exact div_le_div_of_nonneg_right havgR (by positivity)
      rw [hHcard] at hdiv_step
      have hdiff_gt : ε / 2 < (#Good : ℝ) / (n.choose M : ℝ) := by linarith
      exact (lt_div_iff₀ hnM_pos).mp hdiff_gt
    have hGood_pos : 0 < #Good := by
      have hnM_pos : (0 : ℝ) < (n.choose M : ℝ) := by exact_mod_cast Nat.choose_pos hMn
      have hpos : (0 : ℝ) < (ε / 2) * (n.choose M : ℝ) := by positivity
      exact Nat.cast_pos.mp (hpos.trans hGood_lb)
    have hGood_cov : ∀ U ∈ Good, ∃ F' ∈ 𝒮f, F'.2.Embeds (restrictSub H U) := by
      intro U hU
      have hUcard : Fintype.card ↥U = M := by
        rw [Fintype.card_coe]; exact (mem_powersetCard.mp (mem_filter.mp hU).1).2
      have hnot_free : ¬ (restrictSub H U).IsFree ℱ' := fun hUfree ↦ by
        have hle := card_edges_le_turanNumber_of_fintype hUfree
        rw [hUcard, card_edges_restrictSub] at hle
        exact absurd hle (not_le.mpr (mem_filter.mp hU).2)
      rw [isFree_iff] at hnot_free; push Not at hnot_free
      rcases hnot_free with ⟨F', hF', hF'emb⟩
      rcases embeds_iff.mp hF'emb with ⟨g, hg⟩
      have hF'le : F'.1 ≤ M := by
        simpa [hUcard] using Fintype.card_le_of_injective g (isEmbed_iff.mp hg).1
      exact ⟨F', h𝒮fin.mem_toFinset.mpr ⟨hF', hF'le⟩, hF'emb⟩
    have hGood_sub :
        Good ⊆ 𝒮f.biUnion fun F' ↦ Good.filter fun U ↦ F'.2.Embeds (restrictSub H U) := by
      intro U hU
      rcases hGood_cov U hU with ⟨F', hF', hF'emb⟩
      exact mem_biUnion.mpr ⟨F', hF', mem_filter.mpr ⟨hU, hF'emb⟩⟩
    have hsum_pig : (#Good : ℝ) ≤
        ∑ F' ∈ 𝒮f, (#(Good.filter fun U ↦ F'.2.Embeds (restrictSub H U)) : ℝ) := by
      exact_mod_cast (card_le_card hGood_sub).trans card_biUnion_le
    have h𝒮f_ne : 𝒮f.Nonempty := by
      rcases card_pos.mp hGood_pos with ⟨U, hU⟩
      rcases hGood_cov U hU with ⟨F', hF', _⟩
      exact ⟨F', hF'⟩
    have hsum_const : ∑ _F' ∈ 𝒮f, ((#Good : ℝ) / (#𝒮f : ℝ)) ≤
        ∑ F' ∈ 𝒮f, (#(Good.filter fun U ↦ F'.2.Embeds (restrictSub H U)) : ℝ) := by
      have hSpos : (0 : ℝ) < (#𝒮f : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h𝒮f_ne)
      rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hSpos.ne']
      exact hsum_pig
    rcases exists_le_of_sum_le h𝒮f_ne hsum_const with ⟨F', hF'𝒮, hBad_ge⟩
    let Bad := Good.filter fun U ↦ F'.2.Embeds (restrictSub H U)
    have hF'_mem : F' ∈ ℱ' ∧ F'.1 ≤ M := h𝒮fin.mem_toFinset.mp hF'𝒮
    let E_f : Finset (Fin F'.1 ↪ Fin n) := univ.filter fun f ↦ F'.2.IsEmbed H f
    have hBad_cov : Bad ⊆ E_f.biUnion fun f ↦
        PM.filter fun U ↦ (univ.image fun i ↦ f i) ⊆ U := by
      intro U hU
      rcases mem_filter.mp hU with ⟨hUG, hF'emb⟩
      rcases embeds_iff.mp hF'emb with ⟨g, hg⟩
      let f : Fin F'.1 ↪ Fin n :=
        Function.Embedding.trans ⟨g, (isEmbed_iff.mp hg).1⟩ (Function.Embedding.subtype (· ∈ U))
      have hf_emb : F'.2.IsEmbed H f :=
        (isEmbed_val_restrictSub H U).comp hg
      refine mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hf_emb⟩,
        mem_filter.mpr ⟨(mem_filter.mp hUG).1, fun x hx ↦ ?_⟩⟩
      rcases mem_image.mp hx with ⟨i, _, rfl⟩
      exact (g i).2
    have hBad_le : #Bad ≤ #E_f * (n - F'.1).choose (M - F'.1) := by
      calc #Bad ≤ ∑ f ∈ E_f, #(PM.filter fun U ↦ (univ.image fun i ↦ f i) ⊆ U) :=
            (card_le_card hBad_cov).trans card_biUnion_le
        _ ≤ ∑ _f ∈ E_f, (n - F'.1).choose (M - F'.1) := sum_le_sum fun f _ ↦ by
            refine card_powersetCard_superset_le ?_
            rw [card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]
        _ = #E_f * (n - F'.1).choose (M - F'.1) := by rw [sum_const, smul_eq_mul]
    have hBad_lb : (ε / (2 * (#𝒮f : ℝ))) * (n.choose M : ℝ) < (#Bad : ℝ) := by
      have hSpos : (0 : ℝ) < (#𝒮f : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h𝒮f_ne)
      have h1 : (ε / (2 * (#𝒮f : ℝ))) * (n.choose M : ℝ) < (#Good : ℝ) / (#𝒮f : ℝ) := by
        rw [lt_div_iff₀ hSpos]
        calc (ε / (2 * (#𝒮f : ℝ))) * (n.choose M : ℝ) * (#𝒮f : ℝ)
            = (ε / 2) * (n.choose M : ℝ) := by field_simp [hSpos.ne']
          _ < (#Good : ℝ) := hGood_lb
      exact h1.trans_le hBad_ge
    have hEf_dense : cF F' * (n : ℝ) ^ F'.1 ≤ (#E_f : ℝ) := by
      have hF'M : F'.1 ≤ M := hF'_mem.2
      have h2F'n : 2 * F'.1 ≤ n := by omega
      have hnMF'_pos : (0 : ℝ) < ((n - F'.1).choose (M - F'.1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : M - F'.1 ≤ n - F'.1)
      have hMF'_pos : (0 : ℝ) < (M.choose F'.1 : ℝ) := by
        exact_mod_cast Nat.choose_pos hF'M
      have hch_mul : (n.choose M : ℝ) * (M.choose F'.1 : ℝ) =
          (n.choose F'.1 : ℝ) * ((n - F'.1).choose (M - F'.1) : ℝ) := by
        exact_mod_cast Nat.choose_mul hF'M
      have hBad_leR : (#Bad : ℝ) ≤ (#E_f : ℝ) * ((n - F'.1).choose (M - F'.1) : ℝ) := by
        exact_mod_cast hBad_le
      have hEf_choose : (ε / (2 * (#𝒮f : ℝ) * (M.choose F'.1 : ℝ))) * (n.choose F'.1 : ℝ) ≤
          (#E_f : ℝ) := by
        have hSpos : (0 : ℝ) < (#𝒮f : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h𝒮f_ne)
        have hmul1 : (ε / (2 * (#𝒮f : ℝ))) * (n.choose M : ℝ) * (M.choose F'.1 : ℝ) ≤
            (#E_f : ℝ) * ((n - F'.1).choose (M - F'.1) : ℝ) * (M.choose F'.1 : ℝ) := by
          exact mul_le_mul_of_nonneg_right (hBad_lb.le.trans hBad_leR) hMF'_pos.le
        have hmul2 : (ε / (2 * (#𝒮f : ℝ) * (M.choose F'.1 : ℝ))) * (n.choose F'.1 : ℝ) *
            ((n - F'.1).choose (M - F'.1) : ℝ) * (M.choose F'.1 : ℝ) ≤
            (#E_f : ℝ) * ((n - F'.1).choose (M - F'.1) : ℝ) * (M.choose F'.1 : ℝ) := by
          have hlhs : (ε / (2 * (#𝒮f : ℝ) * (M.choose F'.1 : ℝ))) * (n.choose F'.1 : ℝ) *
              ((n - F'.1).choose (M - F'.1) : ℝ) * (M.choose F'.1 : ℝ) =
              (ε / (2 * (#𝒮f : ℝ))) * (n.choose M : ℝ) * (M.choose F'.1 : ℝ) := by
            rw [mul_assoc _ (n.choose F'.1 : ℝ), ← hch_mul]
            field_simp [hSpos.ne', hMF'_pos.ne']
          rwa [hlhs]
        exact le_of_mul_le_mul_right (le_of_mul_le_mul_right hmul2 hMF'_pos) hnMF'_pos
      have hpow_choose : (n : ℝ) ^ F'.1 ≤
          (2 : ℝ) ^ F'.1 * (F'.1.factorial : ℝ) * (n.choose F'.1 : ℝ) := by
        have hnat : n ^ F'.1 ≤ 2 ^ F'.1 * (F'.1.factorial * n.choose F'.1) :=
          pow_le_two_pow_mul_factorial_mul_choose h2F'n
        have hcast :
            (n : ℝ) ^ F'.1 ≤ (2 : ℝ) ^ F'.1 * ((F'.1.factorial : ℝ) * (n.choose F'.1 : ℝ)) := by
          exact_mod_cast hnat
        linarith
      have hmaxS : (#𝒮f : ℝ) ≤ (max (#𝒮f) 1 : ℝ) := by exact_mod_cast le_max_left _ 1
      have hSpos : (0 : ℝ) < (#𝒮f : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h𝒮f_ne)
      have hSmax_pos : (0 : ℝ) < (max (#𝒮f) 1 : ℝ) := by positivity
      calc cF F' * (n : ℝ) ^ F'.1
          ≤ cF F' * ((2 : ℝ) ^ F'.1 * (F'.1.factorial : ℝ) * (n.choose F'.1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_choose (by positivity)
        _ = (ε / (2 * (max (#𝒮f) 1 : ℝ) * (M.choose F'.1 : ℝ))) * (n.choose F'.1 : ℝ) := by
            dsimp only [cF]
            field_simp [hSmax_pos.ne', hMF'_pos.ne']
        _ ≤ (ε / (2 * (#𝒮f : ℝ) * (M.choose F'.1 : ℝ))) * (n.choose F'.1 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact div_le_div_of_nonneg_left hε.le (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmaxS (by norm_num))
                hMF'_pos.le)
        _ ≤ (#E_f : ℝ) := hEf_choose
    have hn_N₀ : (hblow F' hF'𝒮).choose ≤ n := by
      have h1 : (if h : F' ∈ 𝒮f then (hblow F' h).choose else 0) ≤ Nmax :=
        Finset.le_sup (f := fun G ↦ if hG : G ∈ 𝒮f then (hblow G hG).choose else 0) hF'𝒮
      rw [dite_eq_left hF'𝒮] at h1
      exact h1.trans hnNmax
    exact (hblow F' hF'𝒮).choose_spec n hn_N₀ H hEf_dense hHfree
  · rw [isFree_iff] at hemptyM; push Not at hemptyM
    rcases hemptyM with ⟨F', hF', hF'emb⟩
    have hF'edges : F'.2.edges = ∅ := by
      rcases embeds_iff.mp hF'emb with ⟨g, hg⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have himg := (isEmbed_iff.mp hg).2.image_mem he
      rw [edges_empty] at himg
      exact notMem_empty _ himg
    rcases h F' hF' with ⟨F, hF, φ, hφ⟩
    have hFedges : F.2.edges = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have himg := hφ.image_mem he
      rw [hF'edges] at himg
      exact notMem_empty _ himg
    have hzero : turanDensity r ℱ = 0 := turanDensity_eq_zero_of_empty_edge_mem hF hFedges
    have hπ'0 : 0 ≤ π' := turanDensity_nonneg r ℱ'
    linarith

/-- Taking the finite homomorphic-image closure preserves Turán density. -/
@[simp] theorem turanDensity_homImagesFamily {r : ℕ}
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    turanDensity r (homImagesFamily ℱ) = turanDensity r ℱ := by
  refine le_antisymm (turanDensity_mono_family (subset_homImagesFamily ℱ)) ?_
  refine turanDensity_mono_of_forall_exists_isHom fun G hG ↦ ?_
  rcases mem_homImagesFamily_iff.mp hG with ⟨F, hF, φ, hφ, _⟩
  exact ⟨F, hF, φ, hφ⟩

/-- **Single-hypergraph homomorphism monotonicity**: if `F.IsHom F' φ`, then
`singleTuranDensity F ≤ singleTuranDensity F'`. -/
theorem singleTuranDensity_mono_of_isHom {r : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {F' : UniformHypergraph r V} {φ : U → V}
    (hφ : F.IsHom F' φ) : singleTuranDensity F ≤ singleTuranDensity F' := by
  rw [singleTuranDensity_def, singleTuranDensity_def]
  refine turanDensity_mono_of_forall_exists_isHom fun G' hG' ↦ ?_
  rw [singletonFamily_def] at hG'
  rcases hG' with ⟨_, hiso⟩
  rcases isIso_iff.mp hiso with ⟨ψ⟩
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  refine ⟨⟨Fintype.card U, F.mapEquiv eU⟩,
    by rw [singletonFamily_def]; exact ⟨rfl, isIso_iff.mpr ⟨F.isoMapEquiv eU⟩⟩,
    fun i ↦ ψ (φ (eU.symm i)), isHom_iff.mpr fun e he ↦ ?_⟩
  have h1 : (e.map eU.symm.toEmbedding).image φ ∈ F'.edges :=
    hφ.image_mem (mem_mapEquiv_edges_iff.mp he)
  have himg : e.image (fun i ↦ ψ (φ (eU.symm i))) =
      ((e.map eU.symm.toEmbedding).image φ).map ψ.toEquiv.toEmbedding := by
    ext w
    simp only [mem_image, Finset.mem_map]
    exact ⟨fun ⟨i, hi, hw⟩ ↦ ⟨φ (eU.symm i), ⟨eU.symm i, ⟨i, hi, rfl⟩, rfl⟩, hw⟩,
      fun ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, hw⟩ ↦ ⟨i, hi, hw⟩⟩
  rw [himg]
  exact ψ.map_mem_edges_iff.mpr h1

end Monotonicity

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma cycleGraph_four_isHom_complete_two :
    (SimpleGraph.cycleGraph 4).toUniformHypergraph.IsHom (complete 2 (Fin 2))
      (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩) := by
  rw [isHom_iff]
  intro e he
  rcases Finset.card_eq_two.mp ((SimpleGraph.cycleGraph 4).toUniformHypergraph.edge_card e he)
    with ⟨a, b, _, rfl⟩
  have hadj : (SimpleGraph.cycleGraph 4).Adj a b :=
    SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he
  have hmod : a.val % 2 ≠ b.val % 2 := by
    clear he
    revert a b hadj
    decide
  have hne : (⟨a.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) ≠
      ⟨b.val % 2, Nat.mod_lt _ (by omega)⟩ := fun hEq ↦ hmod (congrArg Fin.val hEq)
  rw [mem_edges_complete, image_insert, image_singleton, card_pair hne]

/-- Non-vacuity witness: the `4`-cycle `(SimpleGraph.cycleGraph 4).toUniformHypergraph` maps
homomorphically into `complete 2 (Fin 2)` without embedding into it, so its Turán density is
`0`. -/
theorem singleTuranDensity_cycleGraph_four_eq_zero :
    singleTuranDensity (SimpleGraph.cycleGraph 4).toUniformHypergraph = 0 := by
  refine le_antisymm ?_ (singleTuranDensity_nonneg _)
  calc singleTuranDensity (SimpleGraph.cycleGraph 4).toUniformHypergraph
      ≤ singleTuranDensity (complete 2 (Fin 2)) :=
        singleTuranDensity_mono_of_isHom cycleGraph_four_isHom_complete_two
    _ = 0 := singleTuranDensity_complete_self_eq_zero 2

/-- Separation witness for hom-freeness vs. embedding-freeness: `complete 2 (Fin 2)` does not
embed `(SimpleGraph.cycleGraph 4).toUniformHypergraph`, yet it is not
`(homImagesFamily (singletonFamily (SimpleGraph.cycleGraph 4).toUniformHypergraph))`-free. -/
theorem exists_nontrivial_homImagesFamily_separation :
    (complete 2 (Fin 2)).IsFree (singletonFamily (SimpleGraph.cycleGraph 4).toUniformHypergraph) ∧
      ¬ (complete 2 (Fin 2)).IsFree
        (homImagesFamily (singletonFamily (SimpleGraph.cycleGraph 4).toUniformHypergraph)) := by
  refine ⟨isFree_singletonFamily_iff.mpr fun hemb ↦ ?_, fun hfree ↦ ?_⟩
  · rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hle := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
    simp at hle
  · refine isFree_homImagesFamily_iff.mp hfree
      ⟨4, (SimpleGraph.cycleGraph 4).toUniformHypergraph⟩ ?_
      (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩)
      cycleGraph_four_isHom_complete_two
    rw [singletonFamily_def]
    exact ⟨rfl, isIso_refl _⟩

end Witnesses

end TauCeti.UniformHypergraph
