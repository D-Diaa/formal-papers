module

public import PaperLib.Combinatorics.ExtremalGraphTheory.InfinitePlanarity
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays

/-!
# Minor Ubiquity, Andreae's Conjectures, Ray-Minor Extraction, and Cut-Vertex Localization

Foundations (under standard Lean axioms) for infinite minor packings, minor ubiquity, Andreae's
ubiquity conjectures
for locally finite graphs, ubiquity of finite graphs, ray-minor extraction, and cut-vertex
localization of biconnected minor models:

1. **Infinite minor packings (`HasInfiniteMinorPacking`)**: countable and `[Infinite ι]` families,
   finiteness obstruction, minor/iso congruence, and $H_1 \oplus H_2$ packing/extraction.
2. **Minor ubiquity and Andreae's conjectures (`IsMinorUbiquitous`, `AndreaeUbiquityConjecture`,
   `ConnectedAndreaeUbiquityConjecture`)**: universe-polymorphic ubiquity, `ULift` counterexample
   transfer, and canonical open conjecture `Prop` statements for locally finite graphs.
3. **Finite-support trimming & ubiquity of finite graphs**: finite-support submodels and greedy
   pigeonhole ubiquity for finite graphs.
4. **Ray-minor extraction**: singleton `rayGraph` models from rays and ray extraction inside
   supports of `rayGraph`-minor models.
5. **Cut-vertex localization**: localization of biconnected (`K.Connected` and
   `∀ w, (K.induce {w}ᶜ).Connected`) minor models across cut-vertex separations, biconnectivity of
   $K_5$ and $K_{3,3}$, tight-cardinality singleton rigidity, and $K_5$/$K_{3,3}$ non-containment.
6. **Witnesses**: infinite-packing, finite ubiquity ($K_2$, $P_3$), and cut-vertex sharpness
   witnesses ($P_3$ and $\bot$ on `Fin 2`).

## Main declarations

* Infinite packings: `HasInfiniteMinorPacking`, `hasInfiniteMinorPacking_def`,
  `hasInfiniteMinorPacking_iff`, `HasInfiniteMinorPacking.of_infinite`,
  `hasInfiniteMinorPacking_iff_exists_infinite`, `HasInfiniteMinorPacking.hasMinorPacking`,
  `HasInfiniteMinorPacking.infinite_of_nonempty`, `not_hasInfiniteMinorPacking_of_finite`,
  `HasInfiniteMinorPacking.of_isMinor_left`, `HasInfiniteMinorPacking.of_isMinor_right`,
  `Iso.hasInfiniteMinorPacking_congr_left`, `Iso.hasInfiniteMinorPacking_congr_right`,
  `hasMinorPacking_sum_of_disjoint_sets`, `HasInfiniteMinorPacking.sum_extract`
* Ubiquity & conjectures: `IsMinorUbiquitous`, `isMinorUbiquitous_def`, `isMinorUbiquitous_iff`,
  `Iso.isMinorUbiquitous_iff`, `not_isMinorUbiquitous_of_counterexample`,
  `AndreaeUbiquityConjecture`, `andreaeUbiquityConjecture_def`, `andreaeUbiquityConjecture_iff`,
  `andreaeUbiquityConjecture_iff_finite_neighborSet`, `ConnectedAndreaeUbiquityConjecture`,
  `connectedAndreaeUbiquityConjecture_def`, `connectedAndreaeUbiquityConjecture_iff`,
  `connectedAndreaeUbiquityConjecture_iff_finite_neighborSet`,
  `connectedAndreaeUbiquityConjecture_of_andreaeUbiquityConjecture`
* Finite ubiquity & rays: `IsMinorModel.exists_finite_submodel`, `isMinorUbiquitous_of_finite`,
  `minorModelSupp_ray_singleton`, `Ray.isMinorModel_rayGraph`, `IsMinorModel.exists_ray_subset`
* Cut-vertex localization: `connected_of_forall_induce_compl_connected`,
  `completeGraph_fin5_induce_compl_connected`, `completeBipartiteGraph_fin3_induce_compl_connected`,
  `IsMinorModel.localize_left_of_subset`, `IsMinorModel.localize_of_cutVertex_separation`,
  `IsMinorModel.eq_singleton_of_card_eq`,
  `not_isMinor_completeGraph_fin5_completeBipartiteGraph_fin3`,
  `not_isMinor_completeBipartiteGraph_fin3_completeGraph_fin5`
* Witnesses: `hasInfiniteMinorPacking_completeGraph_fin2_top_nat`,
  `not_hasInfiniteMinorPacking_completeGraph_fin2_completeGraph_fin3`,
  `isMinorUbiquitous_completeGraph_fin2`, `isMinorUbiquitous_pathGraph_three`,
  `pathGraph_three_cutVertex_not_localized`, `not_localize_bot_fin2_of_induce_compl_connected`
-/

@[expose] public section

namespace SimpleGraph

section InfiniteMinorPacking

variable {W W₁ W₂ V V₁ V₂ : Type*}

/-- A simple graph $G$ *has an infinite minor packing* of $H$ if there exists a countable family
`B : ℕ → W → Set V` of minor models of $H$ in $G$ with pairwise disjoint supports. -/
def HasInfiniteMinorPacking (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : ℕ → W → Set V, (∀ i, IsMinorModel H G (B i)) ∧
    Pairwise (fun i j ↦ Disjoint (minorModelSupp (B i)) (minorModelSupp (B j)))

/-- Definitional expansion of `SimpleGraph.HasInfiniteMinorPacking`. -/
lemma hasInfiniteMinorPacking_def (H : SimpleGraph W) (G : SimpleGraph V) :
    HasInfiniteMinorPacking H G = (∃ B : ℕ → W → Set V, (∀ i, IsMinorModel H G (B i)) ∧
      Pairwise (fun i j ↦ Disjoint (minorModelSupp (B i)) (minorModelSupp (B j)))) := rfl

/-- Characterization of `SimpleGraph.HasInfiniteMinorPacking`. -/
@[simp, grind =]
lemma hasInfiniteMinorPacking_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    HasInfiniteMinorPacking H G ↔ ∃ B : ℕ → W → Set V, (∀ i, IsMinorModel H G (B i)) ∧
      Pairwise (fun i j ↦ Disjoint (minorModelSupp (B i)) (minorModelSupp (B j))) := Iff.rfl

/-- Any pairwise support-disjoint family of minor models indexed by an `[Infinite ι]` type yields
an infinite minor packing. -/
theorem HasInfiniteMinorPacking.of_infinite {ι : Type*} [Infinite ι]
    {H : SimpleGraph W} {G : SimpleGraph V} {B : ι → W → Set V}
    (hB : ∀ i, IsMinorModel H G (B i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (minorModelSupp (B i)) (minorModelSupp (B j)))) :
    HasInfiniteMinorPacking H G :=
  let e : ℕ ↪ ι := Infinite.natEmbedding ι
  ⟨fun n ↦ B (e n), fun n ↦ hB (e n), fun _ _ hne ↦ hdisj (e.injective.ne hne)⟩

/-- `HasInfiniteMinorPacking H G` holds if and only if there exists an infinite index type `ι`
indexing pairwise support-disjoint minor models of `H` in `G`. -/
theorem hasInfiniteMinorPacking_iff_exists_infinite (H : SimpleGraph W) (G : SimpleGraph V) :
    HasInfiniteMinorPacking H G ↔
      ∃ (ι : Type) (_ : Infinite ι) (B : ι → W → Set V), (∀ i, IsMinorModel H G (B i)) ∧
        Pairwise (fun i j ↦ Disjoint (minorModelSupp (B i)) (minorModelSupp (B j))) :=
  ⟨fun ⟨B, hB, hdisj⟩ ↦ ⟨ℕ, inferInstance, B, hB, hdisj⟩,
   fun ⟨_, _, _, hB, hdisj⟩ ↦ HasInfiniteMinorPacking.of_infinite hB hdisj⟩

/-- Every infinite minor packing yields an `n`-minor packing for every `n : ℕ`. -/
theorem HasInfiniteMinorPacking.hasMinorPacking {H : SimpleGraph W} {G : SimpleGraph V}
    (h : HasInfiniteMinorPacking H G) (n : ℕ) : HasMinorPacking H G n :=
  let ⟨B, hB, hdisj⟩ := h
  ⟨fun i ↦ B i.val, fun i ↦ hB i.val, fun _ _ hij ↦ hdisj (Fin.val_ne_of_ne hij)⟩

/-- If `H` has nonempty vertex type and `HasInfiniteMinorPacking H G`, then `V` is infinite. -/
theorem HasInfiniteMinorPacking.infinite_of_nonempty [Nonempty W]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : HasInfiniteMinorPacking H G) : Infinite V := by
  obtain ⟨B, hB, hdisj⟩ := h; obtain ⟨w⟩ := ‹Nonempty W›
  refine Infinite.of_injective (fun n : ℕ ↦ (hB n |>.nonempty w).some) fun m n heq ↦ ?_
  by_contra hne
  have hmeq : (hB m |>.nonempty w).some = (hB n |>.nonempty w).some := heq
  exact Set.disjoint_left.mp (hdisj hne)
    (mem_minorModelSupp_iff.mpr ⟨w, (hB m |>.nonempty w).some_mem⟩)
    (hmeq ▸ mem_minorModelSupp_iff.mpr ⟨w, (hB n |>.nonempty w).some_mem⟩)

/-- No finite host graph can admit an infinite minor packing of a nonempty pattern graph. -/
theorem not_hasInfiniteMinorPacking_of_finite [Finite V] [Nonempty W]
    (H : SimpleGraph W) (G : SimpleGraph V) : ¬ HasInfiniteMinorPacking H G := fun h ↦ by
  have : Infinite V := h.infinite_of_nonempty; exact not_finite V

/-- Minor contravariance of `SimpleGraph.HasInfiniteMinorPacking` in the pattern graph. -/
theorem HasInfiniteMinorPacking.of_isMinor_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} (hH : IsMinor H₁ H₂) (hpack : HasInfiniteMinorPacking H₂ G) :
    HasInfiniteMinorPacking H₁ G := by
  obtain ⟨A, hA⟩ := hH; obtain ⟨B, hB, hdisj⟩ := hpack
  refine ⟨fun i u ↦ ⋃ w ∈ A u, B i w, fun i ↦ hA.comp (hB i), fun i j hij ↦ ?_⟩
  have hsub (m : ℕ) : minorModelSupp (fun u ↦ ⋃ w ∈ A u, B m w) ⊆ minorModelSupp (B m) := by
    rintro v hv; obtain ⟨u, hu⟩ := mem_minorModelSupp_iff.mp hv
    obtain ⟨w, -, hvw⟩ := Set.mem_iUnion₂.mp hu; exact mem_minorModelSupp_iff.mpr ⟨w, hvw⟩
  exact (hdisj hij).mono (hsub i) (hsub j)

/-- Minor covariance of `SimpleGraph.HasInfiniteMinorPacking` in the host graph. -/
theorem HasInfiniteMinorPacking.of_isMinor_right {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hpack : HasInfiniteMinorPacking H G₁)
    (hG : IsMinor G₁ G₂) : HasInfiniteMinorPacking H G₂ := by
  obtain ⟨B, hB, hdisj⟩ := hpack; obtain ⟨M, hM⟩ := hG
  refine ⟨fun i w ↦ ⋃ v ∈ B i w, M v, fun i ↦ (hB i).comp hM, fun i j hij ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  obtain ⟨w₁, hw₁⟩ := mem_minorModelSupp_iff.mp hx₁
  obtain ⟨v₁, hv₁, hxv₁⟩ := Set.mem_iUnion₂.mp hw₁
  obtain ⟨w₂, hw₂⟩ := mem_minorModelSupp_iff.mp hx₂
  obtain ⟨v₂, hv₂, hxv₂⟩ := Set.mem_iUnion₂.mp hw₂
  by_cases hv : v₁ = v₂
  · subst hv; exact Set.disjoint_left.mp (hdisj hij)
      (mem_minorModelSupp_iff.mpr ⟨w₁, hv₁⟩) (mem_minorModelSupp_iff.mpr ⟨w₂, hv₂⟩)
  · exact Set.disjoint_left.mp (hM.disjoint hv) hxv₁ hxv₂

/-- Graph isomorphism invariance of `SimpleGraph.HasInfiniteMinorPacking` in the pattern graph. -/
theorem Iso.hasInfiniteMinorPacking_congr_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} (e : H₁ ≃g H₂) :
    HasInfiniteMinorPacking H₁ G ↔ HasInfiniteMinorPacking H₂ G :=
  ⟨fun h ↦ h.of_isMinor_left (e.isMinor_congr_left.mp (IsMinor.refl H₁)),
   fun h ↦ h.of_isMinor_left (e.symm.isMinor_congr_left.mp (IsMinor.refl H₂))⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasInfiniteMinorPacking` in the host graph. -/
theorem Iso.hasInfiniteMinorPacking_congr_right {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    HasInfiniteMinorPacking H G₁ ↔ HasInfiniteMinorPacking H G₂ :=
  ⟨fun h ↦ h.of_isMinor_right (e.isMinor_congr_right.mp (IsMinor.refl G₁)),
   fun h ↦ h.of_isMinor_right (e.symm.isMinor_congr_right.mp (IsMinor.refl G₂))⟩

private lemma connected_image_induce {G : SimpleGraph V} {S : Set V} {A : Set S}
    (hconn : ((G.induce S).induce A).Connected) : (G.induce (Subtype.val '' A)).Connected :=
  Iso.connected_iff
    { toEquiv := Equiv.Set.image Subtype.val A Subtype.val_injective, map_rel_iff' := Iff.rfl }
    |>.mp hconn

/-- Combining `n`-packings of `H₁` in `G.induce S₁` and `H₂` in `G.induce S₂` across disjoint
vertex subsets `S₁, S₂ : Set V` yields an `n`-packing of `H₁ ⊕g H₂` in `G`. -/
theorem hasMinorPacking_sum_of_disjoint_sets {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂) {n : ℕ}
    (h₁ : HasMinorPacking H₁ (G.induce S₁) n) (h₂ : HasMinorPacking H₂ (G.induce S₂) n) :
    HasMinorPacking (H₁ ⊕g H₂) G n := by
  obtain ⟨B₁, hB₁, hdisj₁⟩ := (hasMinorPacking_iff _ _ _).mp h₁
  obtain ⟨B₂, hB₂, hdisj₂⟩ := (hasMinorPacking_iff _ _ _).mp h₂
  let B : Fin n → W₁ ⊕ W₂ → Set V := fun i ↦
    Sum.elim (fun w ↦ Subtype.val '' B₁ i w) (fun w ↦ Subtype.val '' B₂ i w)
  refine (hasMinorPacking_iff _ _ _).mpr ⟨B, fun i ↦ (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩,
    fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_⟩
  · rintro (w | w) <;> [exact ((hB₁ i).nonempty w).image _; exact ((hB₂ i).nonempty w).image _]
  · rintro (w | w) <;> [exact connected_image_induce ((hB₁ i).connected w);
      exact connected_image_induce ((hB₂ i).connected w)]
  · rintro (u | u) (v | v) hne
    · exact Set.disjoint_image_of_injective Subtype.val_injective
        ((hB₁ i).disjoint fun h ↦ hne (congrArg Sum.inl h))
    · exact hdisj.mono (by rintro _ ⟨y, _, rfl⟩; exact y.2) (by rintro _ ⟨y, _, rfl⟩; exact y.2)
    · exact hdisj.symm.mono
        (by rintro _ ⟨y, _, rfl⟩; exact y.2) (by rintro _ ⟨y, _, rfl⟩; exact y.2)
    · exact Set.disjoint_image_of_injective Subtype.val_injective
        ((hB₂ i).disjoint fun h ↦ hne (congrArg Sum.inr h))
  · rintro (u | u) (v | v) hadj
    · obtain ⟨x, hx, y, hy, hxy⟩ := (hB₁ i).exists_adj (sum_adj_inl.mp hadj)
      exact ⟨x.1, ⟨x, hx, rfl⟩, y.1, ⟨y, hy, rfl⟩, hxy⟩
    · exact False.elim (not_adj_sum_inl_inr u v hadj)
    · exact False.elim (not_adj_sum_inl_inr v u hadj.symm)
    · obtain ⟨x, hx, y, hy, hxy⟩ := (hB₂ i).exists_adj (sum_adj_inr.mp hadj)
      exact ⟨x.1, ⟨x, hx, rfl⟩, y.1, ⟨y, hy, rfl⟩, hxy⟩
  · obtain ⟨u | u, hu⟩ := mem_minorModelSupp_iff.mp hxi <;>
      obtain ⟨v | v, hv⟩ := mem_minorModelSupp_iff.mp hxj
    · obtain ⟨y₁, hy₁, rfl⟩ := hu; obtain ⟨y₂, hy₂, heq⟩ := hv; obtain rfl := Subtype.ext heq.symm
      exact Set.disjoint_left.mp (hdisj₁ hij)
        (mem_minorModelSupp_iff.mpr ⟨u, hy₁⟩) (mem_minorModelSupp_iff.mpr ⟨v, hy₂⟩)
    · obtain ⟨y₁, -, rfl⟩ := hu; obtain ⟨y₂, -, heq⟩ := hv
      exact Set.disjoint_left.mp hdisj y₁.2 (heq ▸ y₂.2)
    · obtain ⟨y₁, -, rfl⟩ := hu; obtain ⟨y₂, -, heq⟩ := hv
      exact Set.disjoint_left.mp hdisj (heq ▸ y₂.2) y₁.2
    · obtain ⟨y₁, hy₁, rfl⟩ := hu; obtain ⟨y₂, hy₂, heq⟩ := hv; obtain rfl := Subtype.ext heq.symm
      exact Set.disjoint_left.mp (hdisj₂ hij)
        (mem_minorModelSupp_iff.mpr ⟨u, hy₁⟩) (mem_minorModelSupp_iff.mpr ⟨v, hy₂⟩)

/-- From an infinite minor packing of `H₁ ⊕g H₂` in `G`, extract one `H₂`-minor model `B₂` (from
index `0`) and an infinite `H₁`-minor packing `B₁` (from indices `k + 1`) whose supports are all
pairwise disjoint and disjoint from `minorModelSupp B₂`. -/
theorem HasInfiniteMinorPacking.sum_extract {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} (h : HasInfiniteMinorPacking (H₁ ⊕g H₂) G) :
    ∃ (B₂ : W₂ → Set V) (B₁ : ℕ → W₁ → Set V),
      IsMinorModel H₂ G B₂ ∧ (∀ k, IsMinorModel H₁ G (B₁ k)) ∧
      Pairwise (fun i j ↦ Disjoint (minorModelSupp (B₁ i)) (minorModelSupp (B₁ j))) ∧
      (∀ k, Disjoint (minorModelSupp (B₁ k)) (minorModelSupp B₂)) := by
  obtain ⟨B, hB, hdisj⟩ := h
  let B₂ : W₂ → Set V := fun w ↦ B 0 (.inr w)
  let B₁ : ℕ → W₁ → Set V := fun k w ↦ B (k + 1) (.inl w)
  have hsub₂ : minorModelSupp B₂ ⊆ minorModelSupp (B 0) := fun _ hx ↦
    let ⟨w, hw⟩ := mem_minorModelSupp_iff.mp hx; mem_minorModelSupp_iff.mpr ⟨.inr w, hw⟩
  have hsub₁ : ∀ k, minorModelSupp (B₁ k) ⊆ minorModelSupp (B (k + 1)) := fun _ _ hx ↦
    let ⟨w, hw⟩ := mem_minorModelSupp_iff.mp hx; mem_minorModelSupp_iff.mpr ⟨.inl w, hw⟩
  exact ⟨B₂, B₁, (isMinorModel_iff _ _ _).mpr ⟨fun w ↦ (hB 0).nonempty (.inr w),
    fun w ↦ (hB 0).connected (.inr w), fun _ _ hne ↦ (hB 0).disjoint fun h ↦ hne (Sum.inr.inj h),
    fun {_ _} hadj ↦ (hB 0).exists_adj (sum_adj_inr.mpr hadj)⟩,
    fun k ↦ (isMinorModel_iff _ _ _).mpr ⟨fun w ↦ (hB (k + 1)).nonempty (.inl w),
      fun w ↦ (hB (k + 1)).connected (.inl w),
      fun _ _ hne ↦ (hB (k + 1)).disjoint fun h ↦ hne (Sum.inl.inj h),
      fun {_ _} hadj ↦ (hB (k + 1)).exists_adj (sum_adj_inl.mpr hadj)⟩,
    fun i j hij ↦ (hdisj (by omega : i + 1 ≠ j + 1)).mono (hsub₁ i) (hsub₁ j),
    fun k ↦ (hdisj (Nat.succ_ne_zero k)).mono (hsub₁ k) hsub₂⟩

end InfiniteMinorPacking

section MinorUbiquity

/-- A simple graph $H$ on `W : Type u` is *minor-ubiquitous* for host graphs in `Type v`
(`SimpleGraph.IsMinorUbiquitous.{v, u} H`) if every host graph $G$ on `V : Type v` admitting
arbitrarily large finite minor packings of $H$ admits an infinite minor packing of $H$. -/
def IsMinorUbiquitous.{v, u} {W : Type u} (H : SimpleGraph W) : Prop :=
  ∀ {V : Type v} (G : SimpleGraph V), (∀ n : ℕ, HasMinorPacking H G n) → HasInfiniteMinorPacking H G

/-- Definitional expansion of `SimpleGraph.IsMinorUbiquitous`. -/
lemma isMinorUbiquitous_def.{v, u} {W : Type u} (H : SimpleGraph W) : IsMinorUbiquitous.{v, u} H =
    (∀ {V : Type v} (G : SimpleGraph V),
      (∀ n : ℕ, HasMinorPacking H G n) → HasInfiniteMinorPacking H G) := rfl

/-- Characterization of `SimpleGraph.IsMinorUbiquitous`. -/
@[simp, grind =]
lemma isMinorUbiquitous_iff.{v, u} {W : Type u} (H : SimpleGraph W) : IsMinorUbiquitous.{v, u} H ↔
    ∀ {V : Type v} (G : SimpleGraph V),
      (∀ n : ℕ, HasMinorPacking H G n) → HasInfiniteMinorPacking H G := Iff.rfl

/-- Graph isomorphism invariance of `SimpleGraph.IsMinorUbiquitous`. -/
theorem Iso.isMinorUbiquitous_iff.{v, u₁, u₂} {W₁ : Type u₁} {W₂ : Type u₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    IsMinorUbiquitous.{v, u₁} H₁ ↔ IsMinorUbiquitous.{v, u₂} H₂ :=
  ⟨fun h _ G hpack ↦ e.hasInfiniteMinorPacking_congr_left.mp
    (h G fun n ↦ (e.hasMinorPacking_congr_left n).mpr (hpack n)),
   fun h _ G hpack ↦ e.hasInfiniteMinorPacking_congr_left.mpr
    (h G fun n ↦ (e.hasMinorPacking_congr_left n).mp (hpack n))⟩

/-- A counterexample to minor ubiquity in `Type 0` refutes `IsMinorUbiquitous.{v}` across every
universe level `v` via `ULift.{v}`. -/
theorem not_isMinorUbiquitous_of_counterexample.{v, u} {W : Type u} {H : SimpleGraph W}
    {V : Type} {G : SimpleGraph V}
    (h : (∀ n : ℕ, HasMinorPacking H G n) ∧ ¬ HasInfiniteMinorPacking H G) :
    ¬ IsMinorUbiquitous.{v, u} H := by
  intro hubiq; let e : G.comap Equiv.ulift ≃g G := Iso.comap Equiv.ulift G
  exact h.2 (e.hasInfiniteMinorPacking_congr_right.mp
    (hubiq (G.comap Equiv.ulift) fun n ↦ (e.hasMinorPacking_congr_right n).mpr (h.1 n)))

/-- **Andreae's Ubiquity Conjecture**: every locally finite simple graph is minor-ubiquitous. -/
def AndreaeUbiquityConjecture.{u, v} : Prop :=
  ∀ {W : Type u} (H : SimpleGraph W) [H.LocallyFinite], IsMinorUbiquitous.{v, u} H

/-- Definitional expansion of `SimpleGraph.AndreaeUbiquityConjecture`. -/
lemma andreaeUbiquityConjecture_def.{u, v} : AndreaeUbiquityConjecture.{u, v} =
    (∀ {W : Type u} (H : SimpleGraph W) [H.LocallyFinite], IsMinorUbiquitous.{v, u} H) := rfl

/-- Characterization of `SimpleGraph.AndreaeUbiquityConjecture`. -/
@[simp, grind =]
lemma andreaeUbiquityConjecture_iff.{u, v} : AndreaeUbiquityConjecture.{u, v} ↔
    ∀ {W : Type u} (H : SimpleGraph W) [H.LocallyFinite], IsMinorUbiquitous.{v, u} H := Iff.rfl

/-- Characterization of `SimpleGraph.AndreaeUbiquityConjecture` using `(H.neighborSet w).Finite`
in place of the `H.LocallyFinite` typeclass. -/
theorem andreaeUbiquityConjecture_iff_finite_neighborSet.{u, v} : AndreaeUbiquityConjecture.{u, v} ↔
    ∀ {W : Type u} (H : SimpleGraph W), (∀ w : W, (H.neighborSet w).Finite) →
      IsMinorUbiquitous.{v, u} H :=
  ⟨fun h {_} H hfin ↦ @h _ H (fun w ↦ (hfin w).fintype),
   fun h {_} H _ ↦ h H fun _ ↦ Set.toFinite _⟩

/-- **Connected Andreae Ubiquity Conjecture**: every connected locally finite simple graph is
minor-ubiquitous. -/
def ConnectedAndreaeUbiquityConjecture.{u, v} : Prop :=
  ∀ {W : Type u} (H : SimpleGraph W) [H.LocallyFinite], H.Connected → IsMinorUbiquitous.{v, u} H

/-- Definitional expansion of `SimpleGraph.ConnectedAndreaeUbiquityConjecture`. -/
lemma connectedAndreaeUbiquityConjecture_def.{u, v} : ConnectedAndreaeUbiquityConjecture.{u, v} =
    (∀ {W : Type u} (H : SimpleGraph W) [H.LocallyFinite],
      H.Connected → IsMinorUbiquitous.{v, u} H) := rfl

/-- Characterization of `SimpleGraph.ConnectedAndreaeUbiquityConjecture`. -/
@[simp, grind =]
lemma connectedAndreaeUbiquityConjecture_iff.{u, v} : ConnectedAndreaeUbiquityConjecture.{u, v} ↔
    ∀ {W : Type u} (H : SimpleGraph W) [H.LocallyFinite],
      H.Connected → IsMinorUbiquitous.{v, u} H := Iff.rfl

/-- Characterization of `SimpleGraph.ConnectedAndreaeUbiquityConjecture` using
`(H.neighborSet w).Finite`. -/
theorem connectedAndreaeUbiquityConjecture_iff_finite_neighborSet.{u, v} :
    ConnectedAndreaeUbiquityConjecture.{u, v} ↔ ∀ {W : Type u} (H : SimpleGraph W),
      (∀ w : W, (H.neighborSet w).Finite) → H.Connected → IsMinorUbiquitous.{v, u} H :=
  ⟨fun h {_} H hfin hconn ↦ @h _ H (fun w ↦ (hfin w).fintype) hconn,
   fun h {_} H _ hconn ↦ h H (fun _ ↦ Set.toFinite _) hconn⟩

/-- Full `AndreaeUbiquityConjecture` implies `ConnectedAndreaeUbiquityConjecture`. -/
theorem connectedAndreaeUbiquityConjecture_of_andreaeUbiquityConjecture.{u, v}
    (h : AndreaeUbiquityConjecture.{u, v}) : ConnectedAndreaeUbiquityConjecture.{u, v} :=
  fun {_} H inst _ ↦ @h _ H inst

end MinorUbiquity

section FiniteUbiquity

/-- Every minor model of a finite simple graph `H` in `G` contains a finite-support minor model
`B'` of `H` in `G` with `B' u ⊆ B u` for every `u : W`. -/
theorem IsMinorModel.exists_finite_submodel {W V : Type*} [Finite W]
    {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B) :
    ∃ B' : W → Set V, IsMinorModel H G B' ∧ (∀ u, B' u ⊆ B u) ∧ (minorModelSupp B').Finite := by
  classical
  let x₀ : ∀ u : W, B u := fun u ↦ ⟨(hB.nonempty u).some, (hB.nonempty u).some_mem⟩
  let wit : ∀ {u v : W}, H.Adj u v → B u × B v := fun {u v} hadj ↦ let h := hB.exists_adj hadj
    (⟨h.choose, h.choose_spec.1⟩, ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩)
  let T : ∀ u : W, Set (B u) := fun u ↦
    {x₀ u} ∪ (⋃ (v : W) (h : H.Adj u v), {(wit h).1}) ∪ (⋃ (v : W) (h : H.Adj v u), {(wit h).2})
  have hT_fin : ∀ u : W, (T u).Finite := fun u ↦ ((Set.finite_singleton _).union (Set.finite_iUnion
    fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _)).union
    (Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _)
  let walkTo : ∀ {u : W} (y : B u), (G.induce (B u)).Walk (x₀ u) y := fun {u} y ↦
    ((hB.connected u).preconnected (x₀ u) y).some
  let B' : W → Set V := fun u ↦
    {z : V | ∃ hz : z ∈ B u, ∃ y ∈ T u, (⟨z, hz⟩ : B u) ∈ (walkTo y).support}
  have hmem_B' : ∀ {u : W} {y : B u}, y ∈ T u → y.1 ∈ B' u := fun {u y} hy ↦
    ⟨y.2, y, hy, Walk.end_mem_support _⟩
  have hsub : ∀ u, B' u ⊆ B u := fun _ _ ⟨hz, _⟩ ↦ hz
  refine ⟨B', (isMinorModel_iff _ _ _).mpr ⟨fun u ↦ ⟨(x₀ u).1, hmem_B' (Or.inl (Or.inl rfl))⟩,
    fun u ↦ ?_, fun _ _ hne ↦ (hB.disjoint hne).mono (hsub _) (hsub _),
    fun {u v} hadj ↦ ⟨(wit hadj).1.1,
      hmem_B' (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨v, hadj, rfl⟩))), (wit hadj).2.1,
      hmem_B' (Or.inr (Set.mem_iUnion₂.mpr ⟨u, hadj, rfl⟩)),
      (hB.exists_adj hadj).choose_spec.2.choose_spec.2⟩⟩, hsub, ?_⟩
  · refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨(x₀ u).1, hmem_B' (Or.inl (Or.inl rfl))⟩⟩⟩
    have hreach : ∀ z : B' u, (G.induce (B' u)).Reachable
        ⟨(x₀ u).1, hmem_B' (Or.inl (Or.inl rfl))⟩ z := by
      rintro ⟨z, hz, y, hyT, hsupp⟩
      have hwalk : ∀ {a b : B u} (r : (G.induce (B u)).Walk a b) (hr : ∀ w ∈ r.support, w.1 ∈ B' u),
          (G.induce (B' u)).Reachable ⟨a.1, hr a (Walk.start_mem_support r)⟩
            ⟨b.1, hr b (Walk.end_mem_support r)⟩ := by
        intro a b r; induction r with | nil => intro _; exact .refl _ | @cons a₁ a₂ _ hadj r' ih =>
          intro hr; exact (show (G.induce (B' u)).Adj ⟨a₁.1, hr a₁ (Walk.start_mem_support _)⟩
            ⟨a₂.1, hr a₂ (List.mem_cons_of_mem a₁ (Walk.start_mem_support r'))⟩ from hadj)
            |>.reachable.trans (ih fun w hw ↦ hr w (List.mem_cons_of_mem a₁ hw))
      exact hwalk ((walkTo y).takeUntil ⟨z, hz⟩ hsupp) fun w hw ↦
        ⟨w.2, y, hyT, Walk.support_takeUntil_subset_support _ hsupp hw⟩
    exact (hreach a).symm.trans (hreach b)
  · refine Set.finite_iUnion fun u ↦ ?_
    have hset : B' u = Subtype.val '' (⋃ y ∈ T u, ((walkTo y).support.toFinset : Set (B u))) := by
      ext z; simp only [Set.mem_image, Set.mem_iUnion, Finset.mem_coe, List.mem_toFinset]
      exact ⟨fun ⟨hz, y, hy, hsupp⟩ ↦ ⟨⟨z, hz⟩, ⟨y, hy, hsupp⟩, rfl⟩,
        fun ⟨a, ⟨y, hy, hsupp⟩, heq⟩ ↦ heq ▸ ⟨a.2, y, hy, hsupp⟩⟩
    rw [hset]; exact ((hT_fin u).biUnion fun _ _ ↦ Finset.finite_toSet _).image Subtype.val

/-- **Ubiquity of finite graphs**: every simple graph on a finite vertex type is minor-ubiquitous
in every host universe `Type v`. -/
theorem isMinorUbiquitous_of_finite.{v, u} {W : Type u} [Finite W] (H : SimpleGraph W) :
    IsMinorUbiquitous.{v, u} H := by
  classical
  intro V G hpack
  let P := {B : W → Set V // IsMinorModel H G B ∧ (minorModelSupp B).Finite}
  have step : ∀ (k : ℕ) (f : Fin k → P),
      ∃ B' : P, ∀ j : Fin k, Disjoint (minorModelSupp B'.1) (minorModelSupp (f j).1) := by
    intro k f; let S : Set V := ⋃ j : Fin k, minorModelSupp (f j).1
    have hSfin : S.Finite := Set.finite_iUnion fun j ↦ (f j).2.2; let m : ℕ := S.ncard
    obtain ⟨B, hB, hdisj⟩ := (hasMinorPacking_iff _ _ _).mp (hpack (m + 1))
    have hex : ∃ i : Fin (m + 1), Disjoint (minorModelSupp (B i)) S := by
      by_contra! hall
      have hmem : ∀ i : Fin (m + 1), ∃ x, x ∈ minorModelSupp (B i) ∧ x ∈ S := fun i ↦
        Set.not_disjoint_iff.mp (hall i)
      let g : Fin (m + 1) → S := fun i ↦ ⟨(hmem i).choose, (hmem i).choose_spec.2⟩
      have hginj : Function.Injective g := fun i j heq ↦ by
        by_contra hne; have hij : (hmem i).choose = (hmem j).choose := Subtype.ext_iff.mp heq
        exact Set.disjoint_left.mp (hdisj hne) (hmem i).choose_spec.1 (hij ▸ (hmem j).choose_spec.1)
      let _ : Fintype S := hSfin.fintype; have hle := Fintype.card_le_of_injective g hginj
      have hcardS : Fintype.card S = m := by
        rw [← Set.toFinset_card S, ← Set.ncard_eq_toFinset_card' S]
      rw [Fintype.card_fin, hcardS] at hle; omega
    obtain ⟨i, hi⟩ := hex; obtain ⟨B', hB', hsub, hfin'⟩ := (hB i).exists_finite_submodel
    have hsupp_sub : minorModelSupp B' ⊆ minorModelSupp (B i) := fun _ hx ↦
      let ⟨u, hu⟩ := mem_minorModelSupp_iff.mp hx; mem_minorModelSupp_iff.mpr ⟨u, hsub u hu⟩
    exact ⟨⟨B', hB', hfin'⟩, fun j ↦ (hi.mono_left hsupp_sub).mono_right
      (Set.subset_iUnion (fun q : Fin k ↦ minorModelSupp (f q).1) j)⟩
  let seq : ℕ → P := Nat.lt_wfRel.wf.fix fun k ih ↦ (step k fun j : Fin k ↦ ih j.1 j.2).choose
  have hseq_eq : ∀ k : ℕ, seq k = (step k fun j : Fin k ↦ seq j.1).choose := fun k ↦
    WellFounded.fix_eq Nat.lt_wfRel.wf _ k
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · dsimp only; rw [hseq_eq j]; exact ((step j fun m : Fin j ↦ seq m.1).choose_spec ⟨i, hlt⟩).symm
  · dsimp only; rw [hseq_eq i]; exact (step i fun m : Fin i ↦ seq m.1).choose_spec ⟨j, hgt⟩

end FiniteUbiquity

section RayMinors

variable {V : Type*}

/-- The singleton branch-set family `n ↦ {r.1 n}` of a ray `r` has support `Set.range r.1`. -/
@[simp]
theorem minorModelSupp_ray_singleton {G : SimpleGraph V} (r : G.Ray) :
    minorModelSupp (fun n ↦ {r.1 n}) = Set.range r.1 := by
  ext x; simp [mem_minorModelSupp_iff, eq_comm]

/-- Every ray `r : G.Ray` yields a singleton minor model of `SimpleGraph.rayGraph` in `G`. -/
theorem Ray.isMinorModel_rayGraph {G : SimpleGraph V} (r : G.Ray) :
    IsMinorModel rayGraph G (fun n ↦ {r.1 n}) := by
  refine (isMinorModel_iff _ _ _).mpr ⟨fun _ ↦ Set.singleton_nonempty _, fun n ↦
    (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨r.1 n, Set.mem_singleton _⟩⟩⟩,
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (r.injective.ne hne), fun {m n} hadj ↦ ?_⟩
  rcases (rayGraph_adj m n).mp hadj with rfl | rfl
  · exact ⟨r.1 m, rfl, r.1 (m + 1), rfl, r.adj m⟩
  · exact ⟨r.1 (n + 1), rfl, r.1 n, rfl, (r.adj n).symm⟩

/-- Every minor model of `SimpleGraph.rayGraph` in `G` contains a ray of `G` inside its
support. -/
theorem IsMinorModel.exists_ray_subset {G : SimpleGraph V} {B : ℕ → Set V}
    (hB : IsMinorModel rayGraph G B) : ∃ r : G.Ray, Set.range r.1 ⊆ minorModelSupp B := by
  classical
  have hedge : ∀ n : ℕ, ∃ a ∈ B n, ∃ b ∈ B (n + 1), G.Adj a b := fun n ↦
    hB.exists_adj ((rayGraph_adj n (n + 1)).mpr (Or.inl rfl))
  let a : ℕ → V := fun n ↦ (hedge n).choose; let b : ℕ → V := fun n ↦ (hedge n).choose_spec.2.choose
  have hpath : ∀ n : ℕ, ∃ p : (G.induce (B (n + 1))).Walk
      ⟨b n, (hedge n).choose_spec.2.choose_spec.1⟩ ⟨a (n + 1), (hedge (n + 1)).choose_spec.1⟩,
      p.IsPath := fun n ↦ (hB.connected (n + 1)).exists_isPath _ _
  let p := fun n ↦ (hpath n).choose
  let L : ℕ → ℕ := fun k ↦ match k with | 0 => 1 | n + 1 => (p n).length + 1
  have hL_pos : ∀ k, 0 < L k := fun k ↦ match k with | 0 => Nat.one_pos | _ + 1 => Nat.succ_pos _
  let val : ∀ k : ℕ, Fin (L k) → V := fun k ↦ match k with
    | 0 => fun _ ↦ a 0 | n + 1 => fun j ↦ ((p n).getVert j.1).1
  have hval_mem : ∀ k (j : Fin (L k)), val k j ∈ B k := fun k ↦ match k with
    | 0 => fun _ ↦ (hedge 0).choose_spec.1 | n + 1 => fun j ↦ ((p n).getVert j.1).2
  have hval_start : ∀ n : ℕ, val (n + 1) ⟨0, hL_pos (n + 1)⟩ = b n := fun n ↦ by simp [val]
  have hval_last : ∀ k : ℕ, val k ⟨L k - 1, Nat.sub_lt (hL_pos k) Nat.one_pos⟩ = a k :=
    fun k ↦ match k with | 0 => rfl | n + 1 => by simp [val, L]
  have hval_inj : ∀ k : ℕ, Function.Injective (val k) := fun k ↦ match k with
    | 0 => fun j₁ j₂ _ ↦ by
      have hj₁ : j₁.1 < 1 := j₁.isLt; have hj₂ : j₂.1 < 1 := j₂.isLt; exact Fin.ext (by omega)
    | n + 1 => fun j₁ j₂ heq ↦ by
      have hsub : (p n).getVert j₁.1 = (p n).getVert j₂.1 := Subtype.ext heq
      rw [(p n).getVert_eq_support_getElem (Nat.lt_succ_iff.mp j₁.2),
        (p n).getVert_eq_support_getElem (Nat.lt_succ_iff.mp j₂.2)] at hsub
      exact Fin.ext ((hpath n).choose_spec.support_nodup.getElem_inj_iff.mp hsub)
  let step : (Σ k : ℕ, Fin (L k)) → (Σ k : ℕ, Fin (L k)) := fun ⟨k, j⟩ ↦
    if h : j.1 + 1 < L k then ⟨k, ⟨j.1 + 1, h⟩⟩ else ⟨k + 1, ⟨0, hL_pos (k + 1)⟩⟩
  let idx : ℕ → Σ k : ℕ, Fin (L k) := Nat.rec ⟨0, ⟨0, hL_pos 0⟩⟩ fun _ q ↦ step q
  let lexLt : (Σ k : ℕ, Fin (L k)) → (Σ k : ℕ, Fin (L k)) → Prop := fun q₁ q₂ ↦
    q₁.1 < q₂.1 ∨ (q₁.1 = q₂.1 ∧ q₁.2.1 < q₂.2.1)
  have hlex_trans : ∀ {q₁ q₂ q₃}, lexLt q₁ q₂ → lexLt q₂ q₃ → lexLt q₁ q₃ := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ ⟨k₃, j₃⟩ (h₁ | ⟨rfl, h₁⟩) (h₂ | ⟨rfl, h₂⟩) <;> first
      | exact Or.inl (h₁.trans h₂) | exact Or.inl h₁
      | exact Or.inl h₂ | exact Or.inr ⟨rfl, h₁.trans h₂⟩
  have hlex_step : ∀ q, lexLt q (step q) := fun ⟨k, j⟩ ↦ by
    dsimp [step]; split_ifs with h <;>
      [exact Or.inr ⟨rfl, Nat.lt_succ_self _⟩; exact Or.inl (Nat.lt_succ_self _)]
  have hlex_lt : ∀ {m n : ℕ}, m < n → lexLt (idx m) (idx n) := fun {m n} hmn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    induction d with | zero => simpa using hlex_step (idx m) | succ d ih =>
      rw [show m + (d + 1) + 1 = (m + d + 1) + 1 by omega]
      exact hlex_trans (ih (by omega)) (hlex_step (idx (m + d + 1)))
  have hidx_inj : Function.Injective idx := fun m n heq ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have := hlex_lt hlt; rw [heq] at this; rcases this with h | ⟨_, h⟩ <;> omega
    · rfl
    · have := hlex_lt hgt; rw [heq] at this; rcases this with h | ⟨_, h⟩ <;> omega
  let rseq : ℕ → V := fun m ↦ val (idx m).1 (idx m).2
  have hrseq_inj : Function.Injective rseq := fun m n heq ↦ by
    have hk : (idx m).1 = (idx n).1 := by
      by_contra hne
      have hm := hval_mem (idx m).1 (idx m).2
      rw [show val (idx m).1 (idx m).2 = val (idx n).1 (idx n).2 from heq] at hm
      exact Set.disjoint_left.mp (hB.disjoint hne) hm (hval_mem (idx n).1 (idx n).2)
    apply hidx_inj; rcases hm_eq : idx m with ⟨k₁, j₁⟩; rcases hn_eq : idx n with ⟨k₂, j₂⟩
    obtain rfl : k₁ = k₂ := by simpa [hm_eq, hn_eq] using hk
    have heq' : val k₁ j₁ = val k₁ j₂ := by dsimp [rseq] at heq; rwa [hm_eq, hn_eq] at heq
    rw [hval_inj k₁ heq']
  have hrseq_adj : ∀ m : ℕ, G.Adj (rseq m) (rseq (m + 1)) := fun m ↦ by
    dsimp only [rseq]; rw [show idx (m + 1) = step (idx m) from rfl]
    rcases hidx : idx m with ⟨k, j⟩
    by_cases h : j.1 + 1 < L k
    · have hs : step ⟨k, j⟩ = ⟨k, ⟨j.1 + 1, h⟩⟩ := by dsimp only [step]; split_ifs; rfl
      rw [hs]; cases k with | zero => simp [L] at h | succ n =>
        exact (p n).adj_getVert_succ (by simpa [L] using h)
    · have hs : step ⟨k, j⟩ = ⟨k + 1, ⟨0, hL_pos (k + 1)⟩⟩ := by dsimp only [step]; split_ifs; rfl
      rw [hs]; have hj_lt : j.1 < L k := j.isLt
      have hj_eq : j = ⟨L k - 1, Nat.sub_lt (hL_pos k) Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq, hval_last k, hval_start k]; exact (hedge k).choose_spec.2.choose_spec.2
  refine ⟨⟨rseq, hrseq_inj, hrseq_adj⟩, ?_⟩
  rintro _ ⟨m, rfl⟩; exact mem_minorModelSupp_iff.mpr ⟨(idx m).1, hval_mem (idx m).1 (idx m).2⟩

end RayMinors

section CutVertexLocalization

variable {W V : Type*}

/-- If every single-vertex deletion of `K` on at least `3` vertices is connected, then `K` itself
is connected. -/
theorem connected_of_forall_induce_compl_connected {K : SimpleGraph W}
    (h2 : ∀ w : W, (K.induce {w}ᶜ).Connected)
    (h3 : ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c) : K.Connected := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h3
  refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨a⟩⟩
  have hex : ∃ w : W, w ≠ u ∧ w ≠ v := by
    by_cases hau : a = u
    · by_cases hbv : b = v
      · exact ⟨c, fun h ↦ hac (hau.trans h.symm), fun h ↦ hbc (hbv.trans h.symm)⟩
      · exact ⟨b, fun h ↦ hab (hau.trans h.symm), hbv⟩
    · by_cases hav : a = v
      · by_cases hbu : b = u
        · exact ⟨c, fun h ↦ hbc (hbu.trans h.symm), fun h ↦ hac (hav.trans h.symm)⟩
        · exact ⟨b, hbu, fun h ↦ hab (hav.trans h.symm)⟩
      · exact ⟨a, hau, hav⟩
  obtain ⟨w, hwu, hwv⟩ := hex
  exact ((h2 w).preconnected ⟨u, hwu.symm⟩ ⟨v, hwv.symm⟩).map (Embedding.induce {w}ᶜ).toHom

/-- Every single-vertex deletion of $K_5$ is connected. -/
theorem completeGraph_fin5_induce_compl_connected (w : Fin 5) :
    ((completeGraph (Fin 5)).induce {w}ᶜ).Connected := by
  obtain ⟨u₀, hu₀⟩ : ∃ u : Fin 5, u ≠ w := if h0 : w = 0 then ⟨1, by omega⟩ else ⟨0, Ne.symm h0⟩
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨u₀, hu₀⟩⟩⟩
  by_cases hxy : x = y
  · subst hxy; exact .refl _
  · exact Adj.reachable (Subtype.val_injective.ne hxy)

/-- Every single-vertex deletion of $K_{3,3}$ is connected. -/
theorem completeBipartiteGraph_fin3_induce_compl_connected (w : Fin 3 ⊕ Fin 3) :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).induce {w}ᶜ).Connected := by
  have hinl : ∀ i : Fin 3,
      ((completeBipartiteGraph (Fin 3) (Fin 3)).induce {Sum.inl i}ᶜ).Connected := fun i ↦ by
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 3, j ≠ i := if h0 : i = 0 then ⟨1, by omega⟩ else ⟨0, Ne.symm h0⟩
    let base : ({Sum.inl i}ᶜ : Set (Fin 3 ⊕ Fin 3)) := ⟨Sum.inr 0, by simp⟩
    have hreach : ∀ x : ({Sum.inl i}ᶜ : Set (Fin 3 ⊕ Fin 3)),
        ((completeBipartiteGraph (Fin 3) (Fin 3)).induce {Sum.inl i}ᶜ).Reachable base x := by
      rintro ⟨a | a, ha⟩
      · exact Adj.reachable (by simp [base, completeBipartiteGraph_adj])
      · exact (show ((completeBipartiteGraph (Fin 3) (Fin 3)).induce {Sum.inl i}ᶜ).Adj
            base ⟨Sum.inl j₀, by simpa using hj₀⟩ from by simp [base, completeBipartiteGraph_adj])
          |>.reachable.trans (Adj.reachable (by simp [completeBipartiteGraph_adj]))
    exact (connected_iff _).mpr ⟨fun x y ↦ (hreach x).symm.trans (hreach y), ⟨base⟩⟩
  cases w with
  | inl i => exact hinl i
  | inr i =>
    let φ : (completeBipartiteGraph (Fin 3) (Fin 3)).induce {Sum.inl i}ᶜ ≃g
        (completeBipartiteGraph (Fin 3) (Fin 3)).induce {Sum.inr i}ᶜ :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x.swap, by cases x <;> simp_all⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x.swap, by cases x <;> simp_all⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Sum.swap_swap x)
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Sum.swap_swap x)
        map_rel_iff' := fun {x y} ↦ by
          rcases x with ⟨a | a, _⟩ <;> rcases y with ⟨b | b, _⟩ <;>
            simp [completeBipartiteGraph_adj] }
    exact φ.connected_iff.mp (hinl i)

private lemma subset_sdiff_of_connected_of_notMem {G : SimpleGraph V}
    {V₁ V₂ S : Set V} {c : V} (hunion : V₁ ∪ V₂ = Set.univ)
    (hnoedge : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ c → y ≠ c → ¬ G.Adj x y)
    (hconn : (G.induce S).Connected) (hc : c ∉ S) (hne : (S ∩ (V₁ \ {c})).Nonempty) :
    S ⊆ V₁ \ {c} := by
  obtain ⟨x₀, hx₀S, hx₀V⟩ := hne; intro y hyS
  obtain ⟨p⟩ := hconn.preconnected ⟨x₀, hx₀S⟩ ⟨y, hyS⟩
  have hwalk : ∀ {a b : S} (q : (G.induce S).Walk a b), a.1 ∈ V₁ \ {c} → b.1 ∈ V₁ \ {c} := by
    intro a b q ha; induction q with
    | nil => exact ha
    | @cons _ a₂ _ hadj _ ih =>
      apply ih; have ha₂_ne : a₂.1 ≠ c := fun h ↦ hc (h ▸ a₂.2)
      rcases (Set.mem_union _ _ _).mp (hunion ▸ Set.mem_univ a₂.1) with ha₂₁ | ha₂₂
      · exact ⟨ha₂₁, ha₂_ne⟩
      · exact False.elim (hnoedge _ ha.1 a₂.1 ha₂₂ ha.2 ha₂_ne hadj)
  exact hwalk p hx₀V

private lemma reachable_cutVertex_induce_inter {G : SimpleGraph V}
    {V₁ V₂ S : Set V} {c : V} (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {c})
    (hnoedge : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ c → y ≠ c → ¬ G.Adj x y)
    (hcS : c ∈ S) (hconn : (G.induce S).Connected) : (G.induce (S ∩ V₁)).Connected := by
  classical
  have hcV₁ : c ∈ V₁ := (hinter ▸ Set.mem_singleton c : c ∈ V₁ ∩ V₂).1
  have hwalk : ∀ {a b : S} (q : (G.induce S).Walk a b) (ha : a.1 ∈ V₁), b.1 = c →
      (G.induce (S ∩ V₁)).Reachable ⟨a.1, a.2, ha⟩ ⟨c, hcS, hcV₁⟩ := by
    intro a b q; induction q with
    | nil => intro ha hb; subst hb; exact .refl _
    | @cons a₁ a₂ _ hadj _ ih =>
      intro ha₁ hb; by_cases ha₁c : a₁.1 = c
      · exact (Subtype.ext ha₁c : (⟨a₁.1, a₁.2, ha₁⟩ : ↥(S ∩ V₁)) = ⟨c, hcS, hcV₁⟩) ▸ .refl _
      · by_cases ha₂c : a₂.1 = c
        · exact (show (G.induce (S ∩ V₁)).Adj ⟨a₁.1, a₁.2, ha₁⟩ ⟨c, hcS, hcV₁⟩ from by
            change G.Adj a₁.1 c; rw [← ha₂c]; exact hadj).reachable
        · have ha₂V₁ : a₂.1 ∈ V₁ := by
            rcases (Set.mem_union _ _ _).mp (hunion ▸ Set.mem_univ a₂.1) with h1 | h2
            · exact h1
            · exact False.elim (hnoedge a₁.1 ha₁ a₂.1 h2 ha₁c ha₂c hadj)
          exact (show (G.induce (S ∩ V₁)).Adj ⟨a₁.1, a₁.2, ha₁⟩
            ⟨a₂.1, a₂.2, ha₂V₁⟩ from hadj).reachable.trans (ih ha₂V₁ hb)
  have hreach_c : ∀ x : ↥(S ∩ V₁),
      (G.induce (S ∩ V₁)).Reachable x ⟨c, hcS, hcV₁⟩ := fun x ↦ by
    obtain ⟨p⟩ := hconn.preconnected ⟨x.1, x.2.1⟩ ⟨c, hcS⟩; exact hwalk p x.2.2 rfl
  exact (connected_iff _).mpr ⟨fun x y ↦ (hreach_c x).trans (hreach_c y).symm, ⟨⟨c, hcS, hcV₁⟩⟩⟩

private lemma induce_preimage_connected_of_inter {G : SimpleGraph V}
    {V₁ B : Set V} (hconn : (G.induce (B ∩ V₁)).Connected) :
    ((G.induce V₁).induce (Subtype.val ⁻¹' B)).Connected :=
  Iso.connected_iff
    { toFun := fun ⟨x, hxB, hxV⟩ ↦ ⟨⟨x, hxV⟩, hxB⟩, invFun := fun ⟨⟨x, hxV⟩, hxB⟩ ↦ ⟨x, hxB, hxV⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl } |>.mp hconn

/-- **Left localization across a cut-vertex separation**: if `K` is biconnected (`K.Connected` and
`∀ w, (K.induce {w}ᶜ).Connected`) and a minor model `B` of `K` in `G` places at least one branch set
`B u₀` inside `V₁ \ {c}`, then every branch set avoiding `c` lies inside `V₁ \ {c}`, every branch
set meets `V₁`, and `u ↦ Subtype.val ⁻¹' B u` is a minor model of `K` in `G.induce V₁`. -/
theorem IsMinorModel.localize_left_of_subset {K : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel K G B) (hconn : K.Connected)
    (h2 : ∀ w : W, (K.induce {w}ᶜ).Connected)
    {V₁ V₂ : Set V} {c : V} (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {c})
    (hnoedge : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ c → y ≠ c → ¬ G.Adj x y)
    (hsub : ∃ u₀ : W, B u₀ ⊆ V₁ \ {c}) :
    (∀ u : W, c ∉ B u → B u ⊆ V₁ \ {c}) ∧ (∀ u : W, (B u ∩ V₁).Nonempty) ∧
    IsMinorModel K (G.induce V₁) (fun u ↦ Subtype.val ⁻¹' B u) := by
  classical
  obtain ⟨u₀, hu₀⟩ := hsub; have hcV₁ : c ∈ V₁ := (hinter ▸ Set.mem_singleton c : c ∈ V₁ ∩ V₂).1
  have hstep : ∀ {u v : W}, K.Adj u v → B u ⊆ V₁ \ {c} → c ∉ B v → B v ⊆ V₁ \ {c} := by
    intro u v hadj hu hv; obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    have hxV := hu hx; have hyc : y ≠ c := fun h ↦ hv (h ▸ hy)
    have hyV : y ∈ V₁ \ {c} := by
      rcases (Set.mem_union _ _ _).mp (hunion ▸ Set.mem_univ y) with h1 | h2
      · exact ⟨h1, hyc⟩
      · exact False.elim (hnoedge x hxV.1 y h2 hxV.2 hyc hxy)
    exact subset_sdiff_of_connected_of_notMem hunion hnoedge (hB.connected v) hv ⟨y, hy, hyV⟩
  have h1 : ∀ u : W, c ∉ B u → B u ⊆ V₁ \ {c} := fun u hu ↦ by
    by_cases hcw : ∃ w : W, c ∈ B w
    · obtain ⟨w, hw⟩ := hcw
      obtain ⟨p⟩ := (h2 w).preconnected ⟨u₀, fun h ↦ (hu₀ (h ▸ hw)).2 rfl⟩ ⟨u, fun h ↦ hu (h ▸ hw)⟩
      have hwalk : ∀ {a b : ({w}ᶜ : Set W)} (q : (K.induce {w}ᶜ).Walk a b),
          B a.1 ⊆ V₁ \ {c} → B b.1 ⊆ V₁ \ {c} := fun q ha ↦ by
        induction q with | nil => exact ha | @cons _ a₂ _ hadj _ ih =>
          exact ih (hstep hadj ha fun hmem ↦ Set.disjoint_left.mp (hB.disjoint a₂.2) hmem hw)
      exact hwalk p hu₀
    · push Not at hcw; obtain ⟨p⟩ := hconn.preconnected u₀ u
      have hwalk : ∀ {a b : W} (q : K.Walk a b), B a ⊆ V₁ \ {c} → B b ⊆ V₁ \ {c} := fun q ha ↦ by
        induction q with
        | nil => exact ha | @cons _ a₂ _ hadj _ ih => exact ih (hstep hadj ha (hcw a₂))
      exact hwalk p hu₀
  have h2_ne : ∀ u : W, (B u ∩ V₁).Nonempty := fun u ↦ by
    by_cases hc : c ∈ B u
    · exact ⟨c, hc, hcV₁⟩
    · obtain ⟨x, hx⟩ := hB.nonempty u; exact ⟨x, hx, (h1 u hc hx).1⟩
  refine ⟨h1, h2_ne, (isMinorModel_iff _ _ _).mpr ⟨fun u ↦ ?_, fun u ↦ ?_,
    fun _ _ hne ↦ (hB.disjoint hne).preimage _, fun {u v} hadj ↦ ?_⟩⟩
  · obtain ⟨x, hxB, hxV⟩ := h2_ne u; exact ⟨⟨x, hxV⟩, hxB⟩
  · by_cases hc : c ∈ B u
    · exact induce_preimage_connected_of_inter
        (reachable_cutVertex_induce_inter hunion hinter hnoedge hc (hB.connected u))
    · have hinter_eq : B u ∩ V₁ = B u := Set.inter_eq_left.mpr fun x hx ↦ (h1 u hc hx).1
      exact induce_preimage_connected_of_inter (hinter_eq.symm ▸ hB.connected u)
  · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    by_cases hcu : c ∈ B u
    · have hyV := h1 v (fun h ↦ Set.disjoint_left.mp (hB.disjoint hadj.ne) hcu h) hy
      have hxV₁ : x ∈ V₁ := by
        by_cases hxc : x = c; · exact hxc ▸ hcV₁
        · rcases (Set.mem_union _ _ _).mp (hunion ▸ Set.mem_univ x) with h1' | h2'
          · exact h1'
          · exact False.elim (hnoedge y hyV.1 x h2' hyV.2 hxc hxy.symm)
      exact ⟨⟨x, hxV₁⟩, hx, ⟨y, hyV.1⟩, hy, hxy⟩
    · have hxV := h1 u hcu hx
      by_cases hcv : c ∈ B v
      · have hyV₁ : y ∈ V₁ := by
          by_cases hyc : y = c; · exact hyc ▸ hcV₁
          · rcases (Set.mem_union _ _ _).mp (hunion ▸ Set.mem_univ y) with h1' | h2'
            · exact h1'
            · exact False.elim (hnoedge x hxV.1 y h2' hxV.2 hyc hxy)
        exact ⟨⟨x, hxV.1⟩, hx, ⟨y, hyV₁⟩, hy, hxy⟩
      · exact ⟨⟨x, hxV.1⟩, hx, ⟨y, (h1 v hcv hy).1⟩, hy, hxy⟩

/-- **Cut-vertex localization dichotomy for biconnected minors**: any minor model of a biconnected
graph `K` in `G` across a cut-vertex separation `(V₁, V₂)` at `c` restricts to a minor model in
either `G.induce V₁` or `G.induce V₂`. -/
theorem IsMinorModel.localize_of_cutVertex_separation {K : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel K G B) (hconn : K.Connected)
    (h2 : ∀ w : W, (K.induce {w}ᶜ).Connected)
    {V₁ V₂ : Set V} {c : V} (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {c})
    (hnoedge : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ c → y ≠ c → ¬ G.Adj x y) :
    IsMinorModel K (G.induce V₁) (fun u ↦ Subtype.val ⁻¹' B u) ∨
    IsMinorModel K (G.induce V₂) (fun u ↦ Subtype.val ⁻¹' B u) := by
  classical
  by_cases hsub₁ : ∃ u₀ : W, B u₀ ⊆ V₁ \ {c}
  · exact Or.inl (hB.localize_left_of_subset hconn h2 hunion hinter hnoedge hsub₁).2.2
  · by_cases hc_all : ∀ u : W, c ∈ B u
    · left
      have hsubsing : Subsingleton W := ⟨fun u v ↦ by
        by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) (hc_all u) (hc_all v)⟩
      have hcV₁ : c ∈ V₁ := (hinter ▸ Set.mem_singleton c : c ∈ V₁ ∩ V₂).1
      refine (isMinorModel_iff _ _ _).mpr ⟨fun u ↦ ⟨⟨c, hcV₁⟩, hc_all u⟩, fun u ↦
        induce_preimage_connected_of_inter
          (reachable_cutVertex_induce_inter hunion hinter hnoedge (hc_all u) (hB.connected u)),
        fun _ _ hne ↦ False.elim (hne (Subsingleton.elim _ _)),
        fun {_ _} hadj ↦ False.elim (hadj.ne (Subsingleton.elim _ _))⟩
    · push Not at hc_all; obtain ⟨u₀, hu₀c⟩ := hc_all
      have hnoedge' : ∀ x ∈ V₂, ∀ y ∈ V₁, x ≠ c → y ≠ c → ¬ G.Adj x y :=
        fun x hx y hy hxc hyc hadj ↦ hnoedge y hy x hx hyc hxc hadj.symm
      obtain ⟨x₀, hx₀⟩ := hB.nonempty u₀; have hx₀c : x₀ ≠ c := fun h ↦ hu₀c (h ▸ hx₀)
      have hu₀_sub₂ : B u₀ ⊆ V₂ \ {c} := by
        rcases (Set.mem_union _ _ _).mp (hunion ▸ Set.mem_univ x₀) with hx₁ | hx₂
        · exact False.elim (hsub₁ ⟨u₀, subset_sdiff_of_connected_of_notMem hunion hnoedge
            (hB.connected u₀) hu₀c ⟨x₀, hx₀, hx₁, hx₀c⟩⟩)
        · exact subset_sdiff_of_connected_of_notMem (Set.union_comm _ _ ▸ hunion) hnoedge'
            (hB.connected u₀) hu₀c ⟨x₀, hx₀, hx₂, hx₀c⟩
      exact Or.inr (hB.localize_left_of_subset hconn h2 (Set.union_comm _ _ ▸ hunion)
        (Set.inter_comm _ _ ▸ hinter) hnoedge' ⟨u₀, hu₀_sub₂⟩).2.2

/-- In any minor model between finite graphs of equal vertex cardinality, every branch set is a
singleton and the support is all of `V`. -/
theorem IsMinorModel.eq_singleton_of_card_eq [Fintype W] [Fintype V]
    {K : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (hB : IsMinorModel K G B) (hcard : Fintype.card W = Fintype.card V) :
    (∀ u : W, ∃ x : V, B u = {x}) ∧ minorModelSupp B = Set.univ := by
  classical
  let f : W → V := fun u ↦ (hB.nonempty u).some
  have hf_mem : ∀ u, f u ∈ B u := fun u ↦ (hB.nonempty u).some_mem
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun u v heq ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem u) (heq ▸ hf_mem v),
     hcard⟩
  have hsing : ∀ u : W, B u = {f u} := fun u ↦ by
    ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hf_mem u⟩
    obtain ⟨v, rfl⟩ := hf_bij.2 y
    by_cases huv : u = v; · subst huv; rfl
    · exact False.elim (Set.disjoint_left.mp (hB.disjoint huv) hy (hf_mem v))
  refine ⟨fun u ↦ ⟨f u, hsing u⟩, ?_⟩
  ext y; obtain ⟨u, rfl⟩ := hf_bij.2 y; simp [mem_minorModelSupp_iff, hsing]

/-- $K_5$ is not a minor of $K_{3,3}$ (since $|E(K_5)| = 10 > 9 = |E(K_{3,3})|$). -/
theorem not_isMinor_completeGraph_fin5_completeBipartiteGraph_fin3 :
    ¬ IsMinor (completeGraph (Fin 5)) (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  intro h; have hle := h.ncard_edgeSet_le
  have h5 : (completeGraph (Fin 5)).edgeSet.ncard = 10 := by
    rw [← (completeGraph (Fin 5)).coe_edgeFinset, Set.ncard_coe_finset]; decide
  have h33 : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard = 9 := by
    let f : Fin 3 × Fin 3 → Sym2 (Fin 3 ⊕ Fin 3) := fun p ↦ s(Sum.inl p.1, Sum.inr p.2)
    have hfinj : Function.Injective f := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · exact Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂)
      · exact absurd h₁ (by simp)
    have hrange : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet = Set.range f := by
      ext ⟨u, v⟩; rcases u with i | i <;> rcases v with j | j <;>
        simp [f, completeBipartiteGraph_adj]
    rw [hrange, Set.ncard_range_of_injective hfinj, Nat.card_prod, Nat.card_fin]
  omega

/-- $K_{3,3}$ is not a minor of $K_5$ (since $|V(K_{3,3})| = 6 > 5 = |V(K_5)|$). -/
theorem not_isMinor_completeBipartiteGraph_fin3_completeGraph_fin5 :
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (completeGraph (Fin 5)) := by
  intro h; have hle := h.card_le; simp only [Fintype.card_sum, Fintype.card_fin] at hle; omega

end CutVertexLocalization

section Witnesses

private lemma pathGraph_three_cut_sep :
    let V₁ : Set (Fin 3) := {0, 1}; let V₂ : Set (Fin 3) := {1, 2}
    V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = ({1} : Set (Fin 3)) ∧
    ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ 1 → y ≠ 1 → ¬ (pathGraph 3).Adj x y := by
  refine ⟨by ext x; fin_cases x <;> simp, by ext x; fin_cases x <;> simp,
    fun x hx y hy hxc hyc h ↦ ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact absurd rfl hxc | exact absurd rfl hyc | (rw [pathGraph_adj] at h; omega)

/-- Positive infinite packing witness: `(⊤ : SimpleGraph ℕ)` admits an infinite minor packing of
$K_2$ (`completeGraph (Fin 2)`). -/
theorem hasInfiniteMinorPacking_completeGraph_fin2_top_nat :
    HasInfiniteMinorPacking (completeGraph (Fin 2)) (⊤ : SimpleGraph ℕ) := by
  let B : ℕ → Fin 2 → Set ℕ := fun i u ↦ {2 * i + u.1}
  refine ⟨B, fun i ↦ (isMinorModel_iff _ _ _).mpr ⟨fun u ↦ ⟨2 * i + u.1, rfl⟩,
    fun u ↦ (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨2 * i + u.1, rfl⟩⟩⟩,
    fun u v hne ↦ Set.disjoint_singleton.mpr (by omega), fun {u v} hadj ↦ ⟨2 * i + u.1, rfl,
      2 * i + v.1, rfl, by change 2 * i + u.1 ≠ 2 * i + v.1; have := Fin.val_ne_of_ne hadj.ne
                           omega⟩⟩, fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_⟩
  obtain ⟨u, rfl⟩ := mem_minorModelSupp_iff.mp hxi; obtain ⟨v, hv⟩ := mem_minorModelSupp_iff.mp hxj
  have heq' : 2 * i + u.1 = 2 * j + v.1 := Set.mem_singleton_iff.mp hv; omega

/-- Negative infinite packing witness: $K_3$ does not admit an infinite minor packing of $K_2$. -/
theorem not_hasInfiniteMinorPacking_completeGraph_fin2_completeGraph_fin3 :
    ¬ HasInfiniteMinorPacking (completeGraph (Fin 2)) (completeGraph (Fin 3)) :=
  not_hasInfiniteMinorPacking_of_finite (completeGraph (Fin 2)) (completeGraph (Fin 3))

/-- Positive ubiquity witness: $K_2$ is minor-ubiquitous in every host universe. -/
theorem isMinorUbiquitous_completeGraph_fin2.{v} :
    IsMinorUbiquitous.{v, 0} (completeGraph (Fin 2)) :=
  isMinorUbiquitous_of_finite (completeGraph (Fin 2))

/-- Positive ubiquity witness: `pathGraph 3` is minor-ubiquitous in every host universe. -/
theorem isMinorUbiquitous_pathGraph_three.{v} : IsMinorUbiquitous.{v, 0} (pathGraph 3) :=
  isMinorUbiquitous_of_finite (pathGraph 3)

/-- Sharpness witness for cut-vertex localization: `pathGraph 3` is connected (yet has cut vertex
`1`) and its identity minor model split across `{0, 1}` and `{1, 2}` at `c = 1` does not localize
to either side. -/
theorem pathGraph_three_cutVertex_not_localized :
    let V₁ : Set (Fin 3) := {0, 1}; let V₂ : Set (Fin 3) := {1, 2}
    let B : Fin 3 → Set (Fin 3) := fun u ↦ {u}
    IsMinorModel (pathGraph 3) (pathGraph 3) B ∧ (pathGraph 3).Connected ∧
    ¬ ((pathGraph 3).induce ({1}ᶜ : Set (Fin 3))).Connected ∧
    V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = ({1} : Set (Fin 3)) ∧
    (∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ 1 → y ≠ 1 → ¬ (pathGraph 3).Adj x y) ∧
    ¬ IsMinorModel (pathGraph 3) ((pathGraph 3).induce V₁) (fun u ↦ Subtype.val ⁻¹' B u) ∧
    ¬ IsMinorModel (pathGraph 3) ((pathGraph 3).induce V₂) (fun u ↦ Subtype.val ⁻¹' B u) := by
  dsimp only
  refine ⟨(isMinorModel_iff _ _ _).mpr ⟨fun u ↦ ⟨u, rfl⟩, fun u ↦ (connected_iff _).mpr
    ⟨Preconnected.of_subsingleton, ⟨⟨u, rfl⟩⟩⟩, fun _ _ hne ↦ Set.disjoint_singleton.mpr hne,
    fun {_ _} hadj ↦ ⟨_, rfl, _, rfl, hadj⟩⟩, ?_, ?_, pathGraph_three_cut_sep.1,
    pathGraph_three_cut_sep.2.1, pathGraph_three_cut_sep.2.2, ?_, ?_⟩
  · have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
    have h0 : ∀ w : Fin 3, (pathGraph 3).Reachable 0 w := fun w ↦ by
      fin_cases w <;> [exact .refl _; exact h01.reachable; exact h01.reachable.trans h12.reachable]
    exact (connected_iff _).mpr ⟨fun u v ↦ (h0 u).symm.trans (h0 v), ⟨0⟩⟩
  · intro hconn; obtain ⟨p⟩ := hconn.preconnected ⟨0, by decide⟩ ⟨2, by decide⟩
    cases p with | @cons _ b _ hadj _ =>
      have hadj' : (pathGraph 3).Adj 0 b.1 := hadj; rw [pathGraph_adj] at hadj'
      have hb := b.2; simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hb
      rcases b with ⟨b, _⟩; fin_cases b <;> simp_all
  · intro hM; obtain ⟨⟨_, hx⟩, hm⟩ := hM.nonempty 2; simp only [Set.mem_preimage] at hm; simp_all
  · intro hM; obtain ⟨⟨_, hx⟩, hm⟩ := hM.nonempty 0; simp only [Set.mem_preimage] at hm; simp_all

/-- Sharpness witness for `K.Connected` in cut-vertex localization: `⊥ : SimpleGraph (Fin 2)`
satisfies `∀ w, (K.induce {w}ᶜ).Connected` vacuously yet fails localization in `pathGraph 3`. -/
theorem not_localize_bot_fin2_of_induce_compl_connected :
    let K : SimpleGraph (Fin 2) := ⊥; let G : SimpleGraph (Fin 3) := pathGraph 3
    let V₁ : Set (Fin 3) := {0, 1}; let V₂ : Set (Fin 3) := {1, 2}
    let B : Fin 2 → Set (Fin 3) | 0 => {0} | 1 => {2}
    (∀ w : Fin 2, (K.induce {w}ᶜ).Connected) ∧ IsMinorModel K G B ∧
    V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = ({1} : Set (Fin 3)) ∧
    (∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ 1 → y ≠ 1 → ¬ G.Adj x y) ∧ (∃ u₀ : Fin 2, B u₀ ⊆ V₁ \ {1}) ∧
    ¬ IsMinorModel K (G.induce V₁) (fun u ↦ Subtype.val ⁻¹' B u) ∧
    ¬ IsMinorModel K (G.induce V₂) (fun u ↦ Subtype.val ⁻¹' B u) := by
  let B₀ : Fin 2 → Set (Fin 3) | 0 => {0} | 1 => {2}
  change (∀ w : Fin 2, ((⊥ : SimpleGraph (Fin 2)).induce {w}ᶜ).Connected) ∧
    IsMinorModel (⊥ : SimpleGraph (Fin 2)) (pathGraph 3) B₀ ∧ _
  refine ⟨fun w ↦ (connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      fin_cases w <;> fin_cases x <;> fin_cases y <;>
        first | rfl | exact False.elim (hx (by decide)) | exact False.elim (hy (by decide)),
      by fin_cases w <;> [exact ⟨⟨1, by decide⟩⟩; exact ⟨⟨0, by decide⟩⟩]⟩,
    (isMinorModel_iff _ _ _).mpr ⟨fun u ↦ by fin_cases u <;> simp [B₀], fun u ↦ by
      fin_cases u <;> [(exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton,
        ⟨⟨0, by simp [B₀]⟩⟩⟩); (exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton,
        ⟨⟨2, by simp [B₀]⟩⟩⟩)],
      fun u v hne ↦ by fin_cases u <;> fin_cases v <;> simp_all [B₀], fun {_ _} hadj ↦ hadj.elim⟩,
    pathGraph_three_cut_sep.1, pathGraph_three_cut_sep.2.1, pathGraph_three_cut_sep.2.2,
    ⟨0, fun x hx ↦ by simp at hx; simp [hx]⟩, ?_, ?_⟩
  · intro hM; obtain ⟨⟨_, hx⟩, hm⟩ := hM.nonempty 1; simp only [Set.mem_preimage] at hm; simp_all
  · intro hM; obtain ⟨⟨_, hx⟩, hm⟩ := hM.nonempty 0; simp only [Set.mem_preimage] at hm; simp_all

end Witnesses

end SimpleGraph
