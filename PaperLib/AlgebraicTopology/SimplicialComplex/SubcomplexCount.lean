module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective

/-!
# Ordered and Unordered Subcomplex Copy Counts

Decidability-free embedding pushforwards of simplicial precomplexes, active-vertex face-count and
dimension preservation, ordered and unordered subcomplex copy sets and counts $n_o(F, G)$ and
$n(F, G)$, the automorphism orbit–stabilizer identity $n_o(F, G) = |\mathrm{Aut}(G)| \cdot n(F, G)$,
equivalence invariance, face-count obstructions, skeleton truncation invariance, and exact
evaluations on complete skeletons $K_{k,n}$ and standard $j$-simplices $\sigma_j$.

## Main declarations

- `PreAbstractSimplicialComplex.mapEmb`, `PreAbstractSimplicialComplex.faceCount_mapEmb`,
  `PreAbstractSimplicialComplex.dimension_mapEmb`,
  `PreAbstractSimplicialComplex.faceCount_activeComplex`,
  `PreAbstractSimplicialComplex.dimension_activeComplex`,
  `PreAbstractSimplicialComplex.card_activeVertices_eq_faceCount_zero`,
  `AbstractSimplicialComplex.faceCount_zero`:
  embedding pushforward and active-vertex count/dimension preservation.
- `PreAbstractSimplicialComplex.orderedCopySet`, `PreAbstractSimplicialComplex.orderedCopyCount`,
  `PreAbstractSimplicialComplex.unorderedCopySet`,
  `PreAbstractSimplicialComplex.unorderedCopyCount`,
  `PreAbstractSimplicialComplex.mem_unorderedCopySet_iff_exists_simplicialEquiv`,
  `AbstractSimplicialComplex.orderedCopyCount`, `AbstractSimplicialComplex.unorderedCopyCount`:
  ordered and unordered subcomplex copy sets and counts.
- `PreAbstractSimplicialComplex.orderedCopyCount_eq_card_aut_mul_unorderedCopyCount`,
  `PreAbstractSimplicialComplex.unorderedCopyCount_le_orderedCopyCount`,
  `PreAbstractSimplicialComplex.card_simplicialAut_pos`,
  `PreAbstractSimplicialComplex.card_simplicialAut_le_factorial`,
  `PreAbstractSimplicialComplex.orderedCopyCount_congr`,
  `PreAbstractSimplicialComplex.unorderedCopyCount_congr`:
  orbit–stabilizer identity, automorphism bounds, and invariance under `SimplicialEquiv`.
- `PreAbstractSimplicialComplex.orderedCopyCount_eq_zero_of_lt_faceCount`,
  `PreAbstractSimplicialComplex.unorderedCopyCount_eq_zero_of_lt_faceCount`,
  `PreAbstractSimplicialComplex.orderedCopyCount_le_descFactorial`,
  `PreAbstractSimplicialComplex.orderedCopyCount_skeleton_eq`,
  `PreAbstractSimplicialComplex.unorderedCopyCount_skeleton_eq`,
  `AbstractSimplicialComplex.orderedCopyCount_skeleton_eq`,
  `AbstractSimplicialComplex.unorderedCopyCount_skeleton_eq`,
  `AbstractSimplicialComplex.completeSkeleton`,
  `AbstractSimplicialComplex.faceCount_completeSkeleton`,
  `AbstractSimplicialComplex.orderedCopyCount_completeSkeleton`,
  `AbstractSimplicialComplex.card_simplicialAut_top_fin`,
  `PreAbstractSimplicialComplex.unorderedCopyCount_top_fin`,
  `PreAbstractSimplicialComplex.orderedCopyCount_top_fin`:
  obstructions, bounds, skeleton truncation, complete skeletons $K_{k,n}$, and standard simplices.
- `AbstractSimplicialComplex.unorderedCopyCount_top_fin_three_top_fin_two`,
  `AbstractSimplicialComplex.orderedCopyCount_top_fin_three_top_fin_two`,
  `AbstractSimplicialComplex.unorderedCopyCount_standardSuccSimplexBoundary_one_top_fin_three`,
  `AbstractSimplicialComplex.unorderedCopyCount_standardSuccSimplexBoundary_one_top_fin_two`:
  concrete positive and negative witnesses on `Fin 3`.
-/

@[expose] public section

open PaperLib.PreAbstractSimplicialComplex (activeComplex mem_activeComplex_iff)

/-! ### 1. Embedding pushforward `mapEmb` and active-complex preservation -/

namespace PreAbstractSimplicialComplex

section MapEmb

variable {α β γ : Type*}

/-- Pushforward of a simplicial precomplex along an injective vertex embedding `f : α ↪ β`,
requiring no decidable equality on either vertex type. -/
def mapEmb (K : PreAbstractSimplicialComplex α) (f : α ↪ β) : PreAbstractSimplicialComplex β where
  faces := {τ | ∃ σ ∈ K, σ.map f = τ}
  isRelLowerSet_faces := by
    classical
    rintro τ ⟨σ, hσ, rfl⟩
    refine ⟨(K.isRelLowerSet_faces hσ).1.map, fun ρ hρsub hρne ↦ ?_⟩
    let σ' : Finset α := σ.filter fun x ↦ f x ∈ ρ
    have hmap : σ'.map f = ρ := by
      ext y
      simp only [Finset.mem_map, σ', Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hfx⟩, hxy⟩ ↦ hxy ▸ hfx, fun hy ↦
        let ⟨x, hx, hxy⟩ := Finset.mem_map.mp (hρsub hy); ⟨x, ⟨hx, hxy.symm ▸ hy⟩, hxy⟩⟩
    exact ⟨σ', (K.isRelLowerSet_faces hσ).2 (Finset.filter_subset _ σ)
      (Finset.map_nonempty.mp (hmap.symm ▸ hρne)), hmap⟩

theorem mapEmb_def (K : PreAbstractSimplicialComplex α) (f : α ↪ β) :
    (K.mapEmb f).faces = {τ | ∃ σ ∈ K, σ.map f = τ} := rfl

@[simp, grind =] theorem mem_mapEmb_iff {K : PreAbstractSimplicialComplex α} {f : α ↪ β}
    {τ : Finset β} : τ ∈ K.mapEmb f ↔ ∃ σ ∈ K, σ.map f = τ := Iff.rfl

/-- Over `[DecidableEq β]`, `K.mapEmb f` coincides with `K.map f`. -/
theorem mapEmb_eq_map [DecidableEq β] (K : PreAbstractSimplicialComplex α) (f : α ↪ β) :
    K.mapEmb f = K.map f :=
  SetLike.ext fun τ ↦ by simp [mem_mapEmb_iff, mem_map_iff, Finset.map_eq_image]

@[simp] theorem mapEmb_refl (K : PreAbstractSimplicialComplex α) :
    K.mapEmb (Function.Embedding.refl α) = K :=
  SetLike.ext fun τ ↦ by simp [mem_mapEmb_iff]

@[simp] theorem mapEmb_trans (K : PreAbstractSimplicialComplex α) (f : α ↪ β) (g : β ↪ γ) :
    (K.mapEmb f).mapEmb g = K.mapEmb (f.trans g) := by
  refine SetLike.ext fun ω ↦ ?_
  simp only [mem_mapEmb_iff]
  exact ⟨fun ⟨_, ⟨σ, hσ, rfl⟩, h⟩ ↦ ⟨σ, hσ, h ▸ (Finset.map_map f g σ).symm⟩,
    fun ⟨σ, hσ, h⟩ ↦ ⟨σ.map f, ⟨σ, hσ, rfl⟩, (Finset.map_map f g σ).trans h⟩⟩

/-- Pushing forward along an embedding is monotone in the precomplex. -/
theorem mapEmb_mono {K L : PreAbstractSimplicialComplex α} (h : K ≤ L) (f : α ↪ β) :
    K.mapEmb f ≤ L.mapEmb f := fun _ ⟨σ, hσ, hEq⟩ ↦ ⟨σ, h hσ, hEq⟩

/-- A pushforward `K.mapEmb f` is a subcomplex of `L` iff `f` maps every face of `K` into `L`. -/
theorem mapEmb_le_iff {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f : α ↪ β} : K.mapEmb f ≤ L ↔ ∀ σ ∈ K, σ.map f ∈ L :=
  ⟨fun h σ hσ ↦ h (mem_mapEmb_iff.mpr ⟨σ, hσ, rfl⟩),
    fun h _ hτ ↦ let ⟨σ, hσ, hEq⟩ := mem_mapEmb_iff.mp hτ; hEq ▸ h σ hσ⟩

/-- An embedding reflects face membership in its pushforward `K.mapEmb f`. -/
theorem map_mem_mapEmb_iff {K : PreAbstractSimplicialComplex α} {f : α ↪ β} {σ : Finset α} :
    σ.map f ∈ K.mapEmb f ↔ σ ∈ K :=
  ⟨fun h ↦ let ⟨_, hσ', hEq⟩ := mem_mapEmb_iff.mp h; Finset.map_injective f hEq ▸ hσ',
    fun h ↦ mem_mapEmb_iff.mpr ⟨σ, h, rfl⟩⟩

/-- The active vertices of `K.mapEmb f` are the `f`-image of the active vertices of `K`. -/
theorem vertices_mapEmb (K : PreAbstractSimplicialComplex α) (f : α ↪ β) :
    (K.mapEmb f).vertices = f '' K.vertices := by
  ext y
  simp only [mem_vertices, mem_mapEmb_iff, Set.mem_image]
  refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ ?_, fun ⟨x, hx, hEq⟩ ↦ ⟨{x}, hx, hEq ▸ Finset.map_singleton f x⟩⟩
  have hc := congrArg Finset.card hEq
  rw [Finset.card_map, Finset.card_singleton] at hc
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
  rw [Finset.map_singleton] at hEq
  exact ⟨x, hσ, Finset.singleton_injective hEq⟩

/-- Pushing forward along an embedding preserves all face counts. -/
theorem faceCount_mapEmb (K : PreAbstractSimplicialComplex α) (f : α ↪ β) (i : ℕ) :
    (K.mapEmb f).faceCount i = K.faceCount i := by
  have himg : {τ : Finset β | τ ∈ K.mapEmb f ∧ τ.card = i + 1} =
      (fun σ : Finset α ↦ σ.map f) '' {σ : Finset α | σ ∈ K ∧ σ.card = i + 1} := by
    ext τ
    simp only [Set.mem_ofPred_eq, mem_mapEmb_iff, Set.mem_image]
    exact ⟨fun ⟨⟨σ, hσ, hEq⟩, hc⟩ ↦ ⟨σ, ⟨hσ, by rw [← Finset.card_map f, hEq, hc]⟩, hEq⟩,
      fun ⟨σ, ⟨hσ, hc⟩, hEq⟩ ↦ ⟨⟨σ, hσ, hEq⟩, by rw [← hEq, Finset.card_map, hc]⟩⟩
  rw [faceCount_def, faceCount_def, himg, Set.ncard_image_of_injective _ (Finset.map_injective f)]

/-- Pushing forward along an embedding preserves the combinatorial dimension. -/
theorem dimension_mapEmb (K : PreAbstractSimplicialComplex α) (f : α ↪ β) :
    (K.mapEmb f).dimension = K.dimension := by
  refine le_antisymm (dimension_le_iff.mpr fun _ hτ ↦ ?_) (dimension_le_iff.mpr fun σ hσ ↦ ?_)
  · obtain ⟨σ, hσ, rfl⟩ := mem_mapEmb_iff.mp hτ
    rw [Finset.card_map]; exact le_dimension hσ
  · rw [← Finset.card_map f (s := σ)]
    exact le_dimension (mem_mapEmb_iff.mpr ⟨σ, hσ, rfl⟩)

/-- Pushing forward along the underlying equivalence of a `SimplicialEquiv` recovers the target. -/
theorem SimplicialEquiv.mapEmb_eq {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (e : SimplicialEquiv K L) :
    K.mapEmb e.toEquiv.toEmbedding = L := by
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_mapEmb_iff]
  refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ hEq ▸ (e.map_mem_iff σ).mpr hσ, fun hτ ↦ ?_⟩
  have hcomp : (τ.map e.toEquiv.symm.toEmbedding).map e.toEquiv.toEmbedding = τ := by ext y; simp
  exact ⟨τ.map e.toEquiv.symm.toEmbedding, (e.map_mem_iff _).mp (hcomp.symm ▸ hτ), hcomp⟩

end MapEmb

section ActiveComplex

variable {α : Type*}

/-- Pushing `K.activeComplex` forward along the subtype inclusion recovers `K`. -/
theorem mapEmb_subtype_activeComplex (K : PreAbstractSimplicialComplex α) :
    (activeComplex K).toPreAbstractSimplicialComplex.mapEmb
      (Function.Embedding.subtype fun v : α ↦ ({v} : Finset α) ∈ K) = K := by
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_mapEmb_iff]
  refine ⟨fun ⟨_, hσ, hEq⟩ ↦ hEq ▸ hσ, fun hτ ↦ ?_⟩
  let g : {v : α // v ∈ τ} ↪ {v : α // ({v} : Finset α) ∈ K} :=
    ⟨fun x ↦ ⟨x.1, singleton_mem_of_mem hτ x.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {v : α // ({v} : Finset α) ∈ K} → α) h)⟩
  have hmap : (τ.attach.map g).map
      (Function.Embedding.subtype fun v : α ↦ ({v} : Finset α) ∈ K) = τ := by
    ext y
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coe_subtype,
      Subtype.exists, g]
    refine ⟨fun ⟨w, _, ⟨z, hz, hzw⟩, hzy⟩ ↦ ?_,
      fun hy ↦ ⟨y, singleton_mem_of_mem hτ hy, ⟨y, hy, rfl⟩, rfl⟩⟩
    have hzw' : z = w := congrArg (Subtype.val : {v : α // ({v} : Finset α) ∈ K} → α) hzw
    exact hzy ▸ hzw' ▸ hz
  exact ⟨τ.attach.map g, by
    rwa [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_activeComplex_iff, hmap],
    hmap⟩

/-- Restricting a precomplex to its active vertices preserves every face count. -/
theorem faceCount_activeComplex (K : PreAbstractSimplicialComplex α) (i : ℕ) :
    (activeComplex K).faceCount i = K.faceCount i := by
  rw [AbstractSimplicialComplex.faceCount_def, ← faceCount_mapEmb _
    (Function.Embedding.subtype fun v : α ↦ ({v} : Finset α) ∈ K), mapEmb_subtype_activeComplex]

/-- Restricting a precomplex to its active vertices preserves the combinatorial dimension. -/
theorem dimension_activeComplex (K : PreAbstractSimplicialComplex α) :
    (activeComplex K).dimension = K.dimension := by
  rw [← AbstractSimplicialComplex.dimension_toPreAbstractSimplicialComplex, ← dimension_mapEmb _
    (Function.Embedding.subtype fun v : α ↦ ({v} : Finset α) ∈ K), mapEmb_subtype_activeComplex]

/-- `Nat.card` of the active vertex type of `K` equals `K.faceCount 0`. -/
theorem card_activeVertices_eq_faceCount_zero (K : PreAbstractSimplicialComplex α) :
    Nat.card {v : α // ({v} : Finset α) ∈ K} = K.faceCount 0 := by
  have himg : {σ : Finset α | σ ∈ K ∧ σ.card = 0 + 1} =
      (fun v : α ↦ ({v} : Finset α)) '' K.vertices := by
    ext σ
    simp only [Set.mem_ofPred_eq, zero_add, Set.mem_image, mem_vertices]
    exact ⟨fun ⟨hσ, hc⟩ ↦ let ⟨v, hv⟩ := Finset.card_eq_one.mp hc; ⟨v, hv ▸ hσ, hv.symm⟩,
      fun ⟨v, hv, hEq⟩ ↦ hEq ▸ ⟨hv, Finset.card_singleton v⟩⟩
  rw [faceCount_def, himg, Set.ncard_image_of_injective _ Finset.singleton_injective, Set.ncard_def]
  rfl

/-- Face counts are monotone under subcomplex inclusion on a finite ambient vertex type. -/
theorem faceCount_mono [Finite α] {K L : PreAbstractSimplicialComplex α} (h : K ≤ L) (i : ℕ) :
    K.faceCount i ≤ L.faceCount i := by
  rw [faceCount_def, faceCount_def]
  exact Set.ncard_le_ncard (fun _ ⟨hσ, hc⟩ ↦ ⟨h hσ, hc⟩) (Set.toFinite _)

end ActiveComplex

/-! ### 2. Ordered and unordered subcomplex copy sets and counts -/

section CopySetsAndCounts

variable {α β : Type*}

/-- The set of **ordered copies** (simplicial embeddings) of an abstract simplicial complex `G`
into a simplicial precomplex `F`: embeddings `f : α ↪ β` sending every face of `G` into `F`. -/
def orderedCopySet (F : PreAbstractSimplicialComplex β) (G : AbstractSimplicialComplex α) :
    Set (α ↪ β) :=
  {f | ∀ σ : Finset α, σ ∈ G → σ.map f ∈ F}

theorem orderedCopySet_def (F : PreAbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) :
    F.orderedCopySet G = {f | ∀ σ : Finset α, σ ∈ G → σ.map f ∈ F} := rfl

@[simp, grind =] theorem mem_orderedCopySet_iff {F : PreAbstractSimplicialComplex β}
    {G : AbstractSimplicialComplex α} {f : α ↪ β} :
    f ∈ F.orderedCopySet G ↔ ∀ σ : Finset α, σ ∈ G → σ.map f ∈ F := Iff.rfl

/-- An embedding `f` is an ordered copy of `G` in `F` iff `G.mapEmb f ≤ F`. -/
theorem mem_orderedCopySet_iff_mapEmb_le {F : PreAbstractSimplicialComplex β}
    {G : AbstractSimplicialComplex α} {f : α ↪ β} :
    f ∈ F.orderedCopySet G ↔ G.toPreAbstractSimplicialComplex.mapEmb f ≤ F := mapEmb_le_iff.symm

/-- The ordered copy set is monotone in the ambient complex `F`. -/
theorem orderedCopySet_mono {F₁ F₂ : PreAbstractSimplicialComplex β} (h : F₁ ≤ F₂)
    (G : AbstractSimplicialComplex α) : F₁.orderedCopySet G ⊆ F₂.orderedCopySet G :=
  fun _ hf σ hσ ↦ h (hf σ hσ)

/-- Between finite vertex types, the ordered copy set is finite. -/
theorem orderedCopySet_finite [Finite α] [Finite β] (F : PreAbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) : (F.orderedCopySet G).Finite := by
  have : Finite (α ↪ β) := Finite.of_injective (fun f : α ↪ β ↦ (f : α → β)) DFunLike.coe_injective
  exact Set.toFinite _

/-- The **ordered subcomplex copy count** `n_o(F, G)` of `G` in `F`. -/
noncomputable def orderedCopyCount (F : PreAbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) : ℕ :=
  Set.ncard (F.orderedCopySet G)

theorem orderedCopyCount_def (F : PreAbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) :
    F.orderedCopyCount G = Set.ncard (F.orderedCopySet G) := rfl

/-- Between finite vertex types, `orderedCopyCount` is monotone in the ambient complex `F`. -/
theorem orderedCopyCount_mono [Finite α] [Finite β] {F₁ F₂ : PreAbstractSimplicialComplex β}
    (h : F₁ ≤ F₂) (G : AbstractSimplicialComplex α) :
    F₁.orderedCopyCount G ≤ F₂.orderedCopyCount G := by
  rw [orderedCopyCount_def, orderedCopyCount_def]
  exact Set.ncard_le_ncard (orderedCopySet_mono h G) (F₂.orderedCopySet_finite G)

/-- The set of **unordered copies** of an abstract simplicial complex `G` in a simplicial
precomplex `F`: subcomplexes `H ≤ F` equal to `G.mapEmb f` for some embedding `f : α ↪ β`. -/
def unorderedCopySet (F : PreAbstractSimplicialComplex β) (G : AbstractSimplicialComplex α) :
    Set (PreAbstractSimplicialComplex β) :=
  {H | H ≤ F ∧ ∃ f : α ↪ β, G.toPreAbstractSimplicialComplex.mapEmb f = H}

theorem unorderedCopySet_def (F : PreAbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) :
    F.unorderedCopySet G =
      {H | H ≤ F ∧ ∃ f : α ↪ β, G.toPreAbstractSimplicialComplex.mapEmb f = H} := rfl

@[simp, grind =] theorem mem_unorderedCopySet_iff {F : PreAbstractSimplicialComplex β}
    {G : AbstractSimplicialComplex α} {H : PreAbstractSimplicialComplex β} :
    H ∈ F.unorderedCopySet G ↔
      H ≤ F ∧ ∃ f : α ↪ β, G.toPreAbstractSimplicialComplex.mapEmb f = H := Iff.rfl

/-- The unordered copy set is the image of the ordered copy set under `mapEmb`. -/
theorem unorderedCopySet_eq_image_orderedCopySet (F : PreAbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) :
    F.unorderedCopySet G =
      (fun f : α ↪ β ↦ G.toPreAbstractSimplicialComplex.mapEmb f) '' F.orderedCopySet G := by
  ext H
  simp only [mem_unorderedCopySet_iff, Set.mem_image, mem_orderedCopySet_iff_mapEmb_le]
  exact ⟨fun ⟨hHF, f, hf⟩ ↦ ⟨f, hf.symm ▸ hHF, hf⟩, fun ⟨f, hfF, hfH⟩ ↦ ⟨hfH ▸ hfF, f, hfH⟩⟩

/-- The unordered copy set is monotone in the ambient complex `F`. -/
theorem unorderedCopySet_mono {F₁ F₂ : PreAbstractSimplicialComplex β} (h : F₁ ≤ F₂)
    (G : AbstractSimplicialComplex α) : F₁.unorderedCopySet G ⊆ F₂.unorderedCopySet G :=
  fun _ ⟨hHF, hex⟩ ↦ ⟨hHF.trans h, hex⟩

/-- Between finite vertex types, the unordered copy set is finite. -/
theorem unorderedCopySet_finite [Finite α] [Finite β] (F : PreAbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) : (F.unorderedCopySet G).Finite := by
  rw [unorderedCopySet_eq_image_orderedCopySet]
  exact (F.orderedCopySet_finite G).image _

/-- A subcomplex `H` belongs to `F.unorderedCopySet G` iff `H ≤ F` and `G` is simplicially
equivalent to `H.activeComplex`. -/
theorem mem_unorderedCopySet_iff_exists_simplicialEquiv {F : PreAbstractSimplicialComplex β}
    {G : AbstractSimplicialComplex α} {H : PreAbstractSimplicialComplex β} :
    H ∈ F.unorderedCopySet G ↔
      H ≤ F ∧ Nonempty (SimplicialEquiv G.toPreAbstractSimplicialComplex
        (activeComplex H).toPreAbstractSimplicialComplex) := by
  rw [mem_unorderedCopySet_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    let toAct : α → {v : β // ({v} : Finset β) ∈ G.toPreAbstractSimplicialComplex.mapEmb f} :=
      fun x ↦ ⟨f x, mem_mapEmb_iff.mpr ⟨{x}, G.singleton_mem x, Finset.map_singleton f x⟩⟩
    have hbij : Function.Bijective toAct :=
      ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, _, rfl⟩ : y ∈ f '' G.toPreAbstractSimplicialComplex.vertices := by
          rwa [← vertices_mapEmb]
        exact ⟨x, rfl⟩⟩
    let e : α ≃ {v : β // ({v} : Finset β) ∈ G.toPreAbstractSimplicialComplex.mapEmb f} :=
      Equiv.ofBijective toAct hbij
    refine ⟨⟨e, fun σ ↦ ?_⟩⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_activeComplex_iff,
      Finset.map_map]
    have hcomp : e.toEmbedding.trans
        (Function.Embedding.subtype fun v : β ↦
          ({v} : Finset β) ∈ G.toPreAbstractSimplicialComplex.mapEmb f) = f :=
      Function.Embedding.ext fun _ ↦ rfl
    rw [hcomp, map_mem_mapEmb_iff]
  · rintro ⟨e⟩
    let emb : α ↪ β := e.toEquiv.toEmbedding.trans
      (Function.Embedding.subtype fun v : β ↦ ({v} : Finset β) ∈ H)
    exact ⟨emb, by rw [← mapEmb_trans, e.mapEmb_eq, mapEmb_subtype_activeComplex]⟩

/-- The **unordered subcomplex copy count** `n(F, G)` of `G` in `F`. -/
noncomputable def unorderedCopyCount (F : PreAbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) : ℕ :=
  Set.ncard (F.unorderedCopySet G)

theorem unorderedCopyCount_def (F : PreAbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) :
    F.unorderedCopyCount G = Set.ncard (F.unorderedCopySet G) := rfl

/-- Between finite vertex types, `unorderedCopyCount` is monotone in the ambient complex `F`. -/
theorem unorderedCopyCount_mono [Finite α] [Finite β] {F₁ F₂ : PreAbstractSimplicialComplex β}
    (h : F₁ ≤ F₂) (G : AbstractSimplicialComplex α) :
    F₁.unorderedCopyCount G ≤ F₂.unorderedCopyCount G := by
  rw [unorderedCopyCount_def, unorderedCopyCount_def]
  exact Set.ncard_le_ncard (unorderedCopySet_mono h G) (F₂.unorderedCopySet_finite G)

end CopySetsAndCounts

/-! ### 3. Automorphism orbit–stabilizer identity and equivalence invariance -/

section AutomorphismsAndOrbitStabilizer

variable {α β : Type*}

/-- When the domain vertex type is finite, `SimplicialEquiv K L` is finite. -/
instance instFiniteSimplicialEquiv [Finite α]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} :
    Finite (SimplicialEquiv K L) :=
  Finite.of_injective (fun e : SimplicialEquiv K L ↦ e.toEquiv) fun _ _ h ↦ SimplicialEquiv.ext h

/-- The simplicial automorphism group of an abstract simplicial complex on a finite vertex type
has positive cardinality. -/
theorem card_simplicialAut_pos [Finite α] (G : AbstractSimplicialComplex α) :
    0 < Nat.card (SimplicialAut G.toPreAbstractSimplicialComplex) := by
  have : Nonempty (SimplicialAut G.toPreAbstractSimplicialComplex) := ⟨SimplicialEquiv.refl _⟩
  exact Nat.card_pos

/-- The simplicial automorphism group of an abstract simplicial complex on `α` has cardinality at
most `(Fintype.card α)!`. -/
theorem card_simplicialAut_le_factorial [Fintype α] (G : AbstractSimplicialComplex α) :
    Nat.card (SimplicialAut G.toPreAbstractSimplicialComplex) ≤ (Fintype.card α).factorial := by
  classical
  have hinj : Function.Injective
      (fun e : SimplicialAut G.toPreAbstractSimplicialComplex ↦ e.toEquiv) :=
    fun _ _ h ↦ SimplicialEquiv.ext h
  calc
    Nat.card (SimplicialAut G.toPreAbstractSimplicialComplex)
        ≤ Nat.card (Equiv.Perm α) := Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card (Equiv.Perm α) := Nat.card_eq_fintype_card
    _ = (Fintype.card α).factorial := Fintype.card_perm

private theorem mapEmb_eq_mapEmb_iff_exists_simplicialAut {G : AbstractSimplicialComplex α}
    {f f₀ : α ↪ β} :
    G.toPreAbstractSimplicialComplex.mapEmb f = G.toPreAbstractSimplicialComplex.mapEmb f₀ ↔
      ∃ φ : SimplicialAut G.toPreAbstractSimplicialComplex, φ.toEquiv.toEmbedding.trans f₀ = f := by
  refine ⟨fun hEq ↦ ?_, fun ⟨φ, hφ⟩ ↦ by rw [← hφ, ← mapEmb_trans, φ.mapEmb_eq]⟩
  have hV : G.toPreAbstractSimplicialComplex.vertices = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ G.singleton_mem x
  have hrange : Set.range f = Set.range f₀ := by
    have hv := congrArg vertices hEq
    rwa [vertices_mapEmb, vertices_mapEmb, hV, Set.image_univ, Set.image_univ] at hv
  let eRng : Set.range f ≃ Set.range f₀ :=
    ⟨fun y ↦ ⟨y.1, hrange ▸ y.2⟩, fun y ↦ ⟨y.1, hrange.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : α ≃ α :=
    ((Equiv.ofInjective f f.injective).trans eRng).trans (Equiv.ofInjective f₀ f₀.injective).symm
  have hecomp : e.toEmbedding.trans f₀ = f := Function.Embedding.ext fun x ↦ by
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, e, Equiv.trans_apply,
      Equiv.ofInjective_apply, eRng, Equiv.coe_fn_mk]
    exact Equiv.apply_ofInjective_symm f₀.injective ⟨f x, hrange ▸ ⟨x, rfl⟩⟩
  refine ⟨⟨e, fun σ ↦ ?_⟩, hecomp⟩
  rw [← map_mem_mapEmb_iff (f := f₀), Finset.map_map, hecomp, ← hEq, map_mem_mapEmb_iff]

/-- **Automorphism orbit–stabilizer identity**: between finite vertex types,
`n_o(F, G) = |Aut(G)| · n(F, G)`. -/
theorem orderedCopyCount_eq_card_aut_mul_unorderedCopyCount [Finite α] [Finite β]
    (F : PreAbstractSimplicialComplex β) (G : AbstractSimplicialComplex α) :
    F.orderedCopyCount G =
      Nat.card (SimplicialAut G.toPreAbstractSimplicialComplex) * F.unorderedCopyCount G := by
  classical
  have hOrdFin : (F.orderedCopySet G).Finite := F.orderedCopySet_finite G
  have hUnordFin : (F.unorderedCopySet G).Finite := F.unorderedCopySet_finite G
  let : Fintype (SimplicialAut G.toPreAbstractSimplicialComplex) := Fintype.ofFinite _
  rw [orderedCopyCount_def, unorderedCopyCount_def,
    Set.ncard_eq_toFinset_card _ hOrdFin, Set.ncard_eq_toFinset_card _ hUnordFin,
    Nat.card_eq_fintype_card]
  have hmaps : ∀ f ∈ hOrdFin.toFinset,
      G.toPreAbstractSimplicialComplex.mapEmb f ∈ hUnordFin.toFinset := fun f hf ↦ by
    rw [Set.Finite.mem_toFinset, unorderedCopySet_eq_image_orderedCopySet]
    exact ⟨f, hOrdFin.mem_toFinset.mp hf, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ H ∈ hUnordFin.toFinset,
      (hOrdFin.toFinset.filter fun f ↦ G.toPreAbstractSimplicialComplex.mapEmb f = H).card =
        Fintype.card (SimplicialAut G.toPreAbstractSimplicialComplex) := fun H hH ↦ by
    obtain ⟨hHF, f₀, rfl⟩ := mem_unorderedCopySet_iff.mp (hUnordFin.mem_toFinset.mp hH)
    symm
    refine Finset.card_bij (fun (φ : SimplicialAut G.toPreAbstractSimplicialComplex) _ ↦
        φ.toEquiv.toEmbedding.trans f₀) ?_ ?_ ?_
    · intro φ _
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_orderedCopySet_iff_mapEmb_le]
      have hmap : G.toPreAbstractSimplicialComplex.mapEmb (φ.toEquiv.toEmbedding.trans f₀) =
          G.toPreAbstractSimplicialComplex.mapEmb f₀ := by rw [← mapEmb_trans, φ.mapEmb_eq]
      exact ⟨hmap.symm ▸ hHF, hmap⟩
    · intro φ₁ _ φ₂ _ hEq
      exact SimplicialEquiv.ext (Equiv.ext fun x ↦ f₀.injective (DFunLike.congr_fun hEq x))
    · intro f hf
      obtain ⟨φ, hφ⟩ := mapEmb_eq_mapEmb_iff_exists_simplicialAut.mp (Finset.mem_filter.mp hf).2
      exact ⟨φ, Finset.mem_univ φ, hφ⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Between finite vertex types, the unordered copy count never exceeds the ordered copy count. -/
theorem unorderedCopyCount_le_orderedCopyCount [Finite α] [Finite β]
    (F : PreAbstractSimplicialComplex β) (G : AbstractSimplicialComplex α) :
    F.unorderedCopyCount G ≤ F.orderedCopyCount G := by
  rw [orderedCopyCount_eq_card_aut_mul_unorderedCopyCount]
  exact Nat.le_mul_of_pos_left _ (card_simplicialAut_pos G)

/-- Ordered copy counts are invariant under simplicial equivalences of both `F` and `G`. -/
theorem orderedCopyCount_congr {α₁ α₂ β₁ β₂ : Type*}
    {F₁ : PreAbstractSimplicialComplex β₁} {F₂ : PreAbstractSimplicialComplex β₂}
    {G₁ : AbstractSimplicialComplex α₁} {G₂ : AbstractSimplicialComplex α₂}
    (eF : SimplicialEquiv F₁ F₂)
    (eG : SimplicialEquiv G₁.toPreAbstractSimplicialComplex G₂.toPreAbstractSimplicialComplex) :
    F₁.orderedCopyCount G₁ = F₂.orderedCopyCount G₂ := by
  let Ψ : (α₁ ↪ β₁) ≃ (α₂ ↪ β₂) :=
    ⟨fun f ↦ eG.symm.toEquiv.toEmbedding.trans (f.trans eF.toEquiv.toEmbedding),
      fun g ↦ eG.toEquiv.toEmbedding.trans (g.trans eF.symm.toEquiv.toEmbedding),
      fun _ ↦ Function.Embedding.ext fun _ ↦ by simp,
      fun _ ↦ Function.Embedding.ext fun _ ↦ by simp⟩
  have himg : Ψ '' F₁.orderedCopySet G₁ = F₂.orderedCopySet G₂ := by
    ext g
    simp only [Set.mem_image, mem_orderedCopySet_iff_mapEmb_le]
    constructor
    · rintro ⟨f, hf, rfl⟩
      change G₂.toPreAbstractSimplicialComplex.mapEmb
        (eG.symm.toEquiv.toEmbedding.trans (f.trans eF.toEquiv.toEmbedding)) ≤ F₂
      rw [← mapEmb_trans, ← mapEmb_trans, eG.symm.mapEmb_eq]
      exact (mapEmb_mono hf eF.toEquiv.toEmbedding).trans_eq eF.mapEmb_eq
    · intro hg
      refine ⟨Ψ.symm g, ?_, Ψ.apply_symm_apply g⟩
      change G₁.toPreAbstractSimplicialComplex.mapEmb
        (eG.toEquiv.toEmbedding.trans (g.trans eF.symm.toEquiv.toEmbedding)) ≤ F₁
      rw [← mapEmb_trans, ← mapEmb_trans, eG.mapEmb_eq]
      exact (mapEmb_mono hg eF.symm.toEquiv.toEmbedding).trans_eq eF.symm.mapEmb_eq
  rw [orderedCopyCount_def, orderedCopyCount_def, ← himg,
    Set.ncard_image_of_injective _ Ψ.injective]

/-- Unordered copy counts are invariant under simplicial equivalences of both `F` and `G`. -/
theorem unorderedCopyCount_congr {α₁ α₂ β₁ β₂ : Type*}
    {F₁ : PreAbstractSimplicialComplex β₁} {F₂ : PreAbstractSimplicialComplex β₂}
    {G₁ : AbstractSimplicialComplex α₁} {G₂ : AbstractSimplicialComplex α₂}
    (eF : SimplicialEquiv F₁ F₂)
    (eG : SimplicialEquiv G₁.toPreAbstractSimplicialComplex G₂.toPreAbstractSimplicialComplex) :
    F₁.unorderedCopyCount G₁ = F₂.unorderedCopyCount G₂ := by
  let Φ : PreAbstractSimplicialComplex β₁ ≃ PreAbstractSimplicialComplex β₂ :=
    ⟨fun H ↦ H.mapEmb eF.toEquiv.toEmbedding, fun H ↦ H.mapEmb eF.symm.toEquiv.toEmbedding,
      fun H ↦ by
        dsimp only; rw [mapEmb_trans]
        have h : eF.toEquiv.toEmbedding.trans eF.symm.toEquiv.toEmbedding =
            Function.Embedding.refl β₁ := Function.Embedding.ext fun _ ↦ by simp
        rw [h, mapEmb_refl],
      fun H ↦ by
        dsimp only; rw [mapEmb_trans]
        have h : eF.symm.toEquiv.toEmbedding.trans eF.toEquiv.toEmbedding =
            Function.Embedding.refl β₂ := Function.Embedding.ext fun _ ↦ by simp
        rw [h, mapEmb_refl]⟩
  have himg : Φ '' F₁.unorderedCopySet G₁ = F₂.unorderedCopySet G₂ := by
    ext H₂
    simp only [Set.mem_image, mem_unorderedCopySet_iff]
    constructor
    · rintro ⟨H₁, ⟨hH₁, f, rfl⟩, rfl⟩
      refine ⟨(mapEmb_mono hH₁ eF.toEquiv.toEmbedding).trans_eq eF.mapEmb_eq,
        eG.symm.toEquiv.toEmbedding.trans (f.trans eF.toEquiv.toEmbedding), ?_⟩
      rw [← mapEmb_trans, ← mapEmb_trans, eG.symm.mapEmb_eq]; rfl
    · rintro ⟨hH₂, g, rfl⟩
      refine ⟨(G₂.toPreAbstractSimplicialComplex.mapEmb g).mapEmb eF.symm.toEquiv.toEmbedding,
        ⟨(mapEmb_mono hH₂ eF.symm.toEquiv.toEmbedding).trans_eq eF.symm.mapEmb_eq,
          eG.toEquiv.toEmbedding.trans (g.trans eF.symm.toEquiv.toEmbedding), ?_⟩,
        Φ.apply_symm_apply _⟩
      rw [← mapEmb_trans, ← mapEmb_trans, eG.mapEmb_eq]
  rw [unorderedCopyCount_def, unorderedCopyCount_def, ← himg,
    Set.ncard_image_of_injective _ Φ.injective]

end AutomorphismsAndOrbitStabilizer

/-! ### 4. Obstructions, bounds, skeleton truncation, and standard simplices -/

section ObstructionsAndSkeletons

variable {α β : Type*}

/-- If `F` has strictly fewer `i`-faces than `G`, then `G` has no ordered copies in `F`. -/
theorem orderedCopyCount_eq_zero_of_lt_faceCount [Finite β]
    {F : PreAbstractSimplicialComplex β} {G : AbstractSimplicialComplex α} {i : ℕ}
    (h : F.faceCount i < G.faceCount i) : F.orderedCopyCount G = 0 := by
  have hempty : F.orderedCopySet G = ∅ := Set.eq_empty_of_forall_notMem fun f hf ↦ by
    have hle : G.faceCount i ≤ F.faceCount i := by
      rw [AbstractSimplicialComplex.faceCount_def, ← faceCount_mapEmb _ f]
      exact faceCount_mono (mem_orderedCopySet_iff_mapEmb_le.mp hf) i
    omega
  rw [orderedCopyCount_def, hempty, Set.ncard_empty]

/-- If `F` has strictly fewer `i`-faces than `G`, then `G` has no unordered copies in `F`. -/
theorem unorderedCopyCount_eq_zero_of_lt_faceCount [Finite β]
    {F : PreAbstractSimplicialComplex β} {G : AbstractSimplicialComplex α} {i : ℕ}
    (h : F.faceCount i < G.faceCount i) : F.unorderedCopyCount G = 0 := by
  have hempty : F.unorderedCopySet G = ∅ := Set.eq_empty_of_forall_notMem fun H hH ↦ by
    obtain ⟨hHF, f, rfl⟩ := mem_unorderedCopySet_iff.mp hH
    have hle : G.faceCount i ≤ F.faceCount i := by
      rw [AbstractSimplicialComplex.faceCount_def, ← faceCount_mapEmb _ f]
      exact faceCount_mono hHF i
    omega
  rw [unorderedCopyCount_def, hempty, Set.ncard_empty]

/-- Every vertex embedding into `⊤` is an ordered copy of `G`, so `n_o(⊤, G) = (|β|)_{|α|}`. -/
theorem orderedCopyCount_top [Fintype α] [Fintype β] (G : AbstractSimplicialComplex α) :
    (⊤ : PreAbstractSimplicialComplex β).orderedCopyCount G =
      (Fintype.card β).descFactorial (Fintype.card α) := by
  classical
  have huniv : (⊤ : PreAbstractSimplicialComplex β).orderedCopySet G = Set.univ :=
    Set.eq_univ_of_forall fun _ _ hσ ↦ (G.isRelLowerSet_faces hσ).1.map
  rw [orderedCopyCount_def, huniv, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq]

/-- The ordered copy count of `G` in `F` is at most the falling factorial `(|β|)_{|α|}`. -/
theorem orderedCopyCount_le_descFactorial [Fintype α] [Fintype β]
    (F : PreAbstractSimplicialComplex β) (G : AbstractSimplicialComplex α) :
    F.orderedCopyCount G ≤ (Fintype.card β).descFactorial (Fintype.card α) :=
  (orderedCopyCount_mono (_root_.le_top (a := F)) G).trans_eq (orderedCopyCount_top G)

/-- Truncating `F` to its `k`-skeleton preserves `orderedCopySet` when `G.dimension ≤ k`. -/
theorem orderedCopySet_skeleton_eq (F : PreAbstractSimplicialComplex β)
    {G : AbstractSimplicialComplex α} {k : ℕ} (hG : G.dimension ≤ (k : WithBot ℕ∞)) :
    (F.skeleton k).orderedCopySet G = F.orderedCopySet G := by
  ext f
  simp only [mem_orderedCopySet_iff, mem_skeleton]
  refine ⟨fun h σ hσ ↦ (h σ hσ).1, fun h σ hσ ↦ ⟨h σ hσ, ?_⟩⟩
  have hsub : σ.card - 1 ≤ k := by
    exact_mod_cast AbstractSimplicialComplex.dimension_le_iff.mp hG σ hσ
  rw [Finset.card_map]; omega

/-- Truncating `F` to its `k`-skeleton preserves `unorderedCopySet` when `G.dimension ≤ k`. -/
theorem unorderedCopySet_skeleton_eq (F : PreAbstractSimplicialComplex β)
    {G : AbstractSimplicialComplex α} {k : ℕ} (hG : G.dimension ≤ (k : WithBot ℕ∞)) :
    (F.skeleton k).unorderedCopySet G = F.unorderedCopySet G := by
  rw [unorderedCopySet_eq_image_orderedCopySet, unorderedCopySet_eq_image_orderedCopySet,
    orderedCopySet_skeleton_eq F hG]

/-- **Skeleton truncation invariance for ordered copy counts**: if `G.dimension ≤ k`, then
`n_o(sk_k(F), G) = n_o(F, G)`. -/
theorem orderedCopyCount_skeleton_eq (F : PreAbstractSimplicialComplex β)
    {G : AbstractSimplicialComplex α} {k : ℕ} (hG : G.dimension ≤ (k : WithBot ℕ∞)) :
    (F.skeleton k).orderedCopyCount G = F.orderedCopyCount G := by
  rw [orderedCopyCount_def, orderedCopyCount_def, orderedCopySet_skeleton_eq F hG]

/-- **Skeleton truncation invariance for unordered copy counts**: if `G.dimension ≤ k`, then
`n(sk_k(F), G) = n(F, G)`. -/
theorem unorderedCopyCount_skeleton_eq (F : PreAbstractSimplicialComplex β)
    {G : AbstractSimplicialComplex α} {k : ℕ} (hG : G.dimension ≤ (k : WithBot ℕ∞)) :
    (F.skeleton k).unorderedCopyCount G = F.unorderedCopyCount G := by
  rw [unorderedCopyCount_def, unorderedCopyCount_def, unorderedCopySet_skeleton_eq F hG]

end ObstructionsAndSkeletons

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

section LiftAndCompleteSkeleton

variable {α β : Type*}

/-- For an abstract simplicial complex on a vertex type `α`, `f_0(K) = Nat.card α`. -/
theorem faceCount_zero (K : AbstractSimplicialComplex α) :
    K.faceCount 0 = Nat.card α := by
  rw [faceCount_def, ← K.toPreAbstractSimplicialComplex.card_activeVertices_eq_faceCount_zero]
  exact Nat.card_congr ⟨Subtype.val, fun v ↦ ⟨v, K.singleton_mem v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The **ordered subcomplex copy count** `n_o(F, G)` of `G` in `F`. -/
noncomputable def orderedCopyCount (F : AbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) : ℕ :=
  F.toPreAbstractSimplicialComplex.orderedCopyCount G

theorem orderedCopyCount_def (F : AbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) :
    F.orderedCopyCount G = F.toPreAbstractSimplicialComplex.orderedCopyCount G := rfl

@[simp, grind =] theorem toPreAbstractSimplicialComplex_orderedCopyCount
    (F : AbstractSimplicialComplex β) (G : AbstractSimplicialComplex α) :
    F.toPreAbstractSimplicialComplex.orderedCopyCount G = F.orderedCopyCount G := rfl

/-- Between finite vertex types, `AbstractSimplicialComplex.orderedCopyCount` is monotone in `F`. -/
theorem orderedCopyCount_mono [Finite α] [Finite β] {F₁ F₂ : AbstractSimplicialComplex β}
    (h : F₁ ≤ F₂) (G : AbstractSimplicialComplex α) :
    F₁.orderedCopyCount G ≤ F₂.orderedCopyCount G :=
  PreAbstractSimplicialComplex.orderedCopyCount_mono (toPreAbstractSimplicialComplex_le_iff.mpr h) G

/-- The **unordered subcomplex copy count** `n(F, G)` of `G` in `F`. -/
noncomputable def unorderedCopyCount (F : AbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) : ℕ :=
  F.toPreAbstractSimplicialComplex.unorderedCopyCount G

theorem unorderedCopyCount_def (F : AbstractSimplicialComplex β)
    (G : AbstractSimplicialComplex α) :
    F.unorderedCopyCount G = F.toPreAbstractSimplicialComplex.unorderedCopyCount G := rfl

@[simp, grind =] theorem toPreAbstractSimplicialComplex_unorderedCopyCount
    (F : AbstractSimplicialComplex β) (G : AbstractSimplicialComplex α) :
    F.toPreAbstractSimplicialComplex.unorderedCopyCount G = F.unorderedCopyCount G := rfl

/-- Between finite vertex types, `AbstractSimplicialComplex.unorderedCopyCount` is monotone in
`F`. -/
theorem unorderedCopyCount_mono [Finite α] [Finite β] {F₁ F₂ : AbstractSimplicialComplex β}
    (h : F₁ ≤ F₂) (G : AbstractSimplicialComplex α) :
    F₁.unorderedCopyCount G ≤ F₂.unorderedCopyCount G :=
  PreAbstractSimplicialComplex.unorderedCopyCount_mono
    (toPreAbstractSimplicialComplex_le_iff.mpr h) G

/-- **Automorphism orbit–stabilizer identity** for abstract simplicial complexes on finite vertex
types: `n_o(F, G) = |Aut(G)| · n(F, G)`. -/
theorem orderedCopyCount_eq_card_aut_mul_unorderedCopyCount [Finite α] [Finite β]
    (F : AbstractSimplicialComplex β) (G : AbstractSimplicialComplex α) :
    F.orderedCopyCount G =
      Nat.card (PreAbstractSimplicialComplex.SimplicialAut G.toPreAbstractSimplicialComplex) *
        F.unorderedCopyCount G :=
  F.toPreAbstractSimplicialComplex.orderedCopyCount_eq_card_aut_mul_unorderedCopyCount G

/-- **Skeleton truncation invariance for ordered copy counts** of abstract simplicial complexes:
if `G.dimension ≤ k`, then `n_o(sk_k(F), G) = n_o(F, G)`. -/
theorem orderedCopyCount_skeleton_eq (F : AbstractSimplicialComplex β)
    {G : AbstractSimplicialComplex α} {k : ℕ} (hG : G.dimension ≤ (k : WithBot ℕ∞)) :
    (F.skeleton k).orderedCopyCount G = F.orderedCopyCount G :=
  F.toPreAbstractSimplicialComplex.orderedCopyCount_skeleton_eq hG

/-- **Skeleton truncation invariance for unordered copy counts** of abstract simplicial complexes:
if `G.dimension ≤ k`, then `n(sk_k(F), G) = n(F, G)`. -/
theorem unorderedCopyCount_skeleton_eq (F : AbstractSimplicialComplex β)
    {G : AbstractSimplicialComplex α} {k : ℕ} (hG : G.dimension ≤ (k : WithBot ℕ∞)) :
    (F.skeleton k).unorderedCopyCount G = F.unorderedCopyCount G :=
  F.toPreAbstractSimplicialComplex.unorderedCopyCount_skeleton_eq hG

/-- The **complete `k`-skeleton on `n` vertices** `K_{k, n} = sk_k(⊤_{Fin n})`, whose faces are
all nonempty subsets of `Fin n` of cardinality at most `k + 1`. -/
def completeSkeleton (n k : ℕ) : AbstractSimplicialComplex (Fin n) :=
  (⊤ : AbstractSimplicialComplex (Fin n)).skeleton k

theorem completeSkeleton_def (n k : ℕ) :
    completeSkeleton n k = (⊤ : AbstractSimplicialComplex (Fin n)).skeleton k := rfl

@[simp, grind =] theorem mem_completeSkeleton_iff {n k : ℕ} {σ : Finset (Fin n)} :
    σ ∈ completeSkeleton n k ↔ σ.Nonempty ∧ σ.card ≤ k + 1 := by
  rw [completeSkeleton_def, mem_skeleton, TauCeti.AbstractSimplicialComplex.mem_top_iff]

/-- Exact face counts of `completeSkeleton n k`: `C(n, i + 1)` for `i ≤ k` and `0` otherwise. -/
theorem faceCount_completeSkeleton (n k i : ℕ) :
    (completeSkeleton n k).faceCount i = if i ≤ k then n.choose (i + 1) else 0 := by
  by_cases hik : i ≤ k
  · rw [ite_eq_left hik, faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
    have heq : {σ : Finset (Fin n) |
        σ ∈ (completeSkeleton n k).toPreAbstractSimplicialComplex ∧ σ.card = i + 1} =
        ((Finset.univ : Finset (Fin n)).powersetCard (i + 1) : Set (Finset (Fin n))) := by
      ext σ
      simp only [Set.mem_ofPred_eq, mem_toPreAbstractSimplicialComplex, mem_completeSkeleton_iff,
        Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨⟨Finset.card_pos.mp (by omega), by omega⟩, hc⟩⟩
    rw [heq, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right hik]
    exact faceCount_eq_zero_of_bound (d := k + 1)
      (fun _ hσ ↦ (mem_completeSkeleton_iff.mp hσ).2) (by omega)

/-- Exact ordered copy count of any complex `G` of dimension at most `k` inside the complete
`k`-skeleton `K_{k, n}`: `n_o(K_{k, n}, G) = (n)_{|α|}`. -/
theorem orderedCopyCount_completeSkeleton [Fintype α] {G : AbstractSimplicialComplex α} {n k : ℕ}
    (hG : G.dimension ≤ (k : WithBot ℕ∞)) :
    (completeSkeleton n k).orderedCopyCount G = n.descFactorial (Fintype.card α) := by
  rw [completeSkeleton_def, orderedCopyCount_skeleton_eq _ hG, orderedCopyCount_def,
    top_toPreAbstractSimplicialComplex, PreAbstractSimplicialComplex.orderedCopyCount_top,
    Fintype.card_fin]

/-- The automorphism group of the full simplex on `Fin m` has cardinality `m!`. -/
theorem card_simplicialAut_top_fin (m : ℕ) :
    Nat.card (PreAbstractSimplicialComplex.SimplicialAut
      (⊤ : AbstractSimplicialComplex (Fin m)).toPreAbstractSimplicialComplex) = m.factorial := by
  let e : PreAbstractSimplicialComplex.SimplicialAut
      (⊤ : AbstractSimplicialComplex (Fin m)).toPreAbstractSimplicialComplex ≃
      Equiv.Perm (Fin m) :=
    ⟨fun φ ↦ φ.toEquiv,
      fun π ↦ ⟨π, fun _ ↦ by
        simp only [mem_toPreAbstractSimplicialComplex,
          TauCeti.AbstractSimplicialComplex.mem_top_iff, Finset.map_nonempty]⟩,
      fun _ ↦ PreAbstractSimplicialComplex.SimplicialEquiv.ext rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

end LiftAndCompleteSkeleton

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

section StandardSimplexCopies

variable {β : Type*}

private theorem simplex_injective :
    Function.Injective (simplex : Finset β → PreAbstractSimplicialComplex β) := fun _ _ h ↦
  Finset.Subset.antisymm (simplex_le_simplex_iff.mp h.le) (simplex_le_simplex_iff.mp h.ge)

private theorem mapEmb_top_fin_eq_simplex {m : ℕ} (f : Fin m ↪ β) :
    (⊤ : AbstractSimplicialComplex (Fin m)).toPreAbstractSimplicialComplex.mapEmb f =
      simplex (Finset.univ.map f) := by
  classical
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_mapEmb_iff, mem_simplex]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨(TauCeti.AbstractSimplicialComplex.mem_top_iff.mp hσ).map,
      Finset.map_subset_map.mpr (Finset.subset_univ σ)⟩
  · rintro ⟨hne, hsub⟩
    let σ : Finset (Fin m) := Finset.univ.filter fun x ↦ f x ∈ ω
    have hmap : σ.map f = ω := by
      ext y
      simp only [Finset.mem_map, σ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hfx, hxy⟩ ↦ hxy ▸ hfx, fun hy ↦
        let ⟨x, _, hxy⟩ := Finset.mem_map.mp (hsub hy); ⟨x, hxy.symm ▸ hy, hxy⟩⟩
    exact ⟨σ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
      (Finset.map_nonempty.mp (hmap.symm ▸ hne)), hmap⟩

/-- The unordered copies of the standard `j`-simplex `⊤` on `Fin (j + 1)` inside `F` correspond
bijectively to the `j`-dimensional faces of `F`, so `n(F, σ_j) = f_j(F)`. -/
theorem unorderedCopyCount_top_fin (F : PreAbstractSimplicialComplex β) (j : ℕ) :
    F.unorderedCopyCount (⊤ : AbstractSimplicialComplex (Fin (j + 1))) = F.faceCount j := by
  have himg : F.unorderedCopySet (⊤ : AbstractSimplicialComplex (Fin (j + 1))) =
      simplex '' {τ : Finset β | τ ∈ F ∧ τ.card = j + 1} := by
    ext H
    simp only [mem_unorderedCopySet_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hHF, f, rfl⟩
      rw [mapEmb_top_fin_eq_simplex] at hHF ⊢
      have hc : (Finset.univ.map f).card = j + 1 := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact ⟨Finset.univ.map f, ⟨simplex_le_iff.mp hHF (Finset.card_pos.mp (by omega)), hc⟩, rfl⟩
    · rintro ⟨τ, ⟨hτF, hc⟩, rfl⟩
      refine ⟨simplex_le_iff.mpr fun _ ↦ hτF, ?_⟩
      let f : Fin (j + 1) ↪ β :=
        (τ.equivFinOfCardEq hc).symm.toEmbedding.trans (Function.Embedding.subtype fun x ↦ x ∈ τ)
      have hmap : Finset.univ.map f = τ := by
        ext y
        simp only [Finset.mem_map, Finset.mem_univ, true_and, f, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ ((τ.equivFinOfCardEq hc).symm k).2,
          fun hy ↦ ⟨τ.equivFinOfCardEq hc ⟨y, hy⟩, by simp⟩⟩
      exact ⟨f, by rw [mapEmb_top_fin_eq_simplex, hmap]⟩
  rw [unorderedCopyCount_def, faceCount_def, himg,
    Set.ncard_image_of_injective _ simplex_injective]

/-- The ordered copies of the standard `j`-simplex `⊤` on `Fin (j + 1)` inside `F` satisfy
`n_o(F, σ_j) = (j + 1)! · f_j(F)`. -/
theorem orderedCopyCount_top_fin [Finite β] (F : PreAbstractSimplicialComplex β) (j : ℕ) :
    F.orderedCopyCount (⊤ : AbstractSimplicialComplex (Fin (j + 1))) =
      (j + 1).factorial * F.faceCount j := by
  rw [orderedCopyCount_eq_card_aut_mul_unorderedCopyCount,
    AbstractSimplicialComplex.card_simplicialAut_top_fin, unorderedCopyCount_top_fin]

end StandardSimplexCopies

end PreAbstractSimplicialComplex

/-! ### 5. Concrete witnesses on `Fin 3` -/

namespace AbstractSimplicialComplex

section Witnesses

/-- Positive witness: the filled triangle `⊤` on `Fin 3` contains `3` unordered copies of the
standard `1`-simplex `⊤` on `Fin 2`. -/
theorem unorderedCopyCount_top_fin_three_top_fin_two :
    (⊤ : AbstractSimplicialComplex (Fin 3)).unorderedCopyCount
      (⊤ : AbstractSimplicialComplex (Fin 2)) = 3 := by
  rw [unorderedCopyCount_def, PreAbstractSimplicialComplex.unorderedCopyCount_top_fin,
    top_toPreAbstractSimplicialComplex, ← PreAbstractSimplicialComplex.simplex_univ,
    PreAbstractSimplicialComplex.faceCount_simplex, Finset.card_univ, Fintype.card_fin]
  decide

/-- Positive witness: the filled triangle `⊤` on `Fin 3` contains `6` ordered copies of the
standard `1`-simplex `⊤` on `Fin 2`. -/
theorem orderedCopyCount_top_fin_three_top_fin_two :
    (⊤ : AbstractSimplicialComplex (Fin 3)).orderedCopyCount
      (⊤ : AbstractSimplicialComplex (Fin 2)) = 6 := by
  rw [orderedCopyCount_eq_card_aut_mul_unorderedCopyCount, card_simplicialAut_top_fin,
    unorderedCopyCount_top_fin_three_top_fin_two]
  decide

/-- Negative witness: the hollow triangle `standardSuccSimplexBoundary 1` on `Fin 3` contains `0`
unordered copies of the filled triangle `⊤` on `Fin 3`. -/
theorem unorderedCopyCount_standardSuccSimplexBoundary_one_top_fin_three :
    (standardSuccSimplexBoundary 1).unorderedCopyCount
      (⊤ : AbstractSimplicialComplex (Fin 3)) = 0 := by
  rw [unorderedCopyCount_def, PreAbstractSimplicialComplex.unorderedCopyCount_top_fin]
  refine PreAbstractSimplicialComplex.faceCount_eq_zero_of_bound (d := 2) (fun σ hσ ↦ ?_) le_rfl
  rw [mem_toPreAbstractSimplicialComplex, mem_standardSuccSimplexBoundary_iff] at hσ
  have hlt : σ.card < (Finset.univ : Finset (Fin 3)).card := Finset.card_lt_card hσ.2
  rw [Finset.card_univ, Fintype.card_fin] at hlt; omega

/-- Positive witness: the hollow triangle `standardSuccSimplexBoundary 1` on `Fin 3` still contains
all `3` unordered edge copies of `⊤` on `Fin 2` (matching skeleton truncation at `k = 1`). -/
theorem unorderedCopyCount_standardSuccSimplexBoundary_one_top_fin_two :
    (standardSuccSimplexBoundary 1).unorderedCopyCount
      (⊤ : AbstractSimplicialComplex (Fin 2)) = 3 := by
  have heq : standardSuccSimplexBoundary 1 = completeSkeleton 3 1 := by
    refine toPreAbstractSimplicialComplex_injective (SetLike.ext fun σ ↦ ?_)
    rw [mem_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex,
      mem_standardSuccSimplexBoundary_iff, mem_completeSkeleton_iff]
    refine and_congr_right fun _ ↦ ⟨fun hss ↦ ?_, fun hle ↦ ?_⟩
    · have hlt : σ.card < (Finset.univ : Finset (Fin 3)).card := Finset.card_lt_card hss
      rw [Finset.card_univ, Fintype.card_fin] at hlt; omega
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ σ, fun h ↦ ?_⟩
      rw [h, Finset.card_univ, Fintype.card_fin] at hle; omega
  rw [heq, unorderedCopyCount_def, PreAbstractSimplicialComplex.unorderedCopyCount_top_fin,
    toPreAbstractSimplicialComplex_faceCount, faceCount_completeSkeleton]
  decide

end Witnesses

end AbstractSimplicialComplex
