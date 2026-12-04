module

public import PaperLib.Topology.Hyperspace.Chabauty
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.UnitInterval

/-!
# The Fell `U(K, F)` Basis and Compact Metric Hausdorff–Fell Correspondence

This module develops the explicit Fell neighborhood basis `U(K, F)` on the Chabauty–Fell
hyperspace `TopologicalSpace.ChabautyCloseds Y`, isolates the empty closed set over compact spaces,
identifies `ChabautyCloseds X` with `TopologicalSpace.Compacts X` over compact Hausdorff spaces,
establishes the compact metric Hausdorff–Fell correspondence (`Beer93` Corollary 5.1.11) via
explicit homeomorphisms onto `TopologicalSpace.Closeds X` and `TopologicalSpace.NonemptyCompacts X`
without introducing a `TopologicalSpace` diamond on `ChabautyCloseds X`, and provides concrete
witnesses on `unitInterval`.

## Main declarations

- `TopologicalSpace.ChabautyCloseds.fellBasisSet`,
  `TopologicalSpace.ChabautyCloseds.fellBasisSet_def`,
  `TopologicalSpace.ChabautyCloseds.mem_fellBasisSet`,
  `TopologicalSpace.ChabautyCloseds.isOpen_fellBasisSet`,
  `TopologicalSpace.ChabautyCloseds.isTopologicalBasis_fellBasis`,
  `TopologicalSpace.ChabautyCloseds.mem_nhds_iff_fellBasis`: explicit Fell `U(K, F)` basic sets
  for compact `K` and finite families `F` of nonempty open sets, forming a topological basis on
  `ChabautyCloseds Y` for every topological space `Y`.
- `TopologicalSpace.ChabautyCloseds.isClosed_singleton_bot`,
  `TopologicalSpace.ChabautyCloseds.isOpen_singleton_bot_of_compactSpace`,
  `TopologicalSpace.ChabautyCloseds.isClopen_singleton_bot_of_compactSpace`,
  `TopologicalSpace.ChabautyCloseds.tendsto_bot_iff_eventually_eq_bot`: isolation of `{⊥}` in
  `ChabautyCloseds Y` when `Y` is compact.
- `TopologicalSpace.ChabautyCloseds.mapHomeomorph`,
  `TopologicalSpace.ChabautyCloseds.toCompactsHomeomorph`: functorial homeomorphism invariance of
  `ChabautyCloseds` and the canonical homeomorphism `ChabautyCloseds X ≃ₜ Compacts X` over compact
  Hausdorff spaces `X`.
- `TopologicalSpace.ChabautyCloseds.toClosedsHomeomorph`,
  `TopologicalSpace.ChabautyCloseds.nonemptyHomeomorph`,
  `TopologicalSpace.ChabautyCloseds.tendsto_iff_hausdorffEDist`,
  `TopologicalSpace.ChabautyCloseds.tendsto_iff_hausdorffDist_of_nonempty`,
  `TopologicalSpace.ChabautyCloseds.homeomorph_closeds_of_equiv`,
  `TopologicalSpace.ChabautyCloseds.nonempty_homeomorph_nonemptyCompacts_of_equiv`: compact
  uniform/metric Hausdorff–Fell homeomorphisms onto `Closeds X` (equipped with
  `Metric.hausdorffEDist`) and `NonemptyCompacts X` (equipped with real-valued
  `Metric.hausdorffDist`), filter convergence characterizations, and homeomorphism transport.
- `TopologicalSpace.Closeds.hausdorffEDist_bot_top_unitInterval`,
  `TopologicalSpace.NonemptyCompacts.hausdorffDist_singleton_zero_one_unitInterval`,
  `TopologicalSpace.ChabautyCloseds.exists_fellBasisSet_separating_unitInterval`: concrete
  witnesses on `unitInterval` (`[0, 1]`).
-/

@[expose] public section

open Filter Function Set Topology

namespace TopologicalSpace

namespace ChabautyCloseds

/-! ### Part 1: Explicit Fell `U(K, F)` Basis on `ChabautyCloseds Y` -/

section FellBasis

variable {Y : Type*} [TopologicalSpace Y]

/-- The Fell basic neighborhood `U(K, F)` of closed subsets of `Y` disjoint from `K` and
meeting every member `A ∈ F`. -/
def fellBasisSet (K : Set Y) (F : Set (Set Y)) : Set (ChabautyCloseds Y) :=
  {C | Disjoint (C : Set Y) K ∧ ∀ A ∈ F, ((C : Set Y) ∩ A).Nonempty}

/-- Definitional unfolding of `ChabautyCloseds.fellBasisSet`. -/
theorem fellBasisSet_def (K : Set Y) (F : Set (Set Y)) :
    fellBasisSet K F =
      {C : ChabautyCloseds Y | Disjoint (C : Set Y) K ∧ ∀ A ∈ F, ((C : Set Y) ∩ A).Nonempty} :=
  rfl

/-- Membership characterization for `ChabautyCloseds.fellBasisSet`. -/
@[simp, grind =]
theorem mem_fellBasisSet {K : Set Y} {F : Set (Set Y)} {C : ChabautyCloseds Y} :
    C ∈ fellBasisSet K F ↔ Disjoint (C : Set Y) K ∧ ∀ A ∈ F, ((C : Set Y) ∩ A).Nonempty :=
  Iff.rfl

/-- Decomposition of `ChabautyCloseds.fellBasisSet` into a miss set intersected with hit sets. -/
theorem fellBasisSet_eq (K : Set Y) (F : Set (Set Y)) :
    fellBasisSet K F = chabautyMiss K ∩ ⋂ A ∈ F, chabautyHit A := by
  ext C
  simp only [mem_fellBasisSet, mem_inter_iff, mem_chabautyMiss, mem_iInter, mem_chabautyHit]

/-- When `F = ∅`, `ChabautyCloseds.fellBasisSet K ∅` reduces to `chabautyMiss K`. -/
@[simp, grind =]
theorem fellBasisSet_empty (K : Set Y) : fellBasisSet K (∅ : Set (Set Y)) = chabautyMiss K := by
  ext C
  simp only [mem_fellBasisSet, mem_empty_iff_false, false_implies, implies_true, and_true,
    mem_chabautyMiss]

/-- Inserting a hit set `A` into `F` intersects `ChabautyCloseds.fellBasisSet K F` with
`chabautyHit A`. -/
@[simp, grind =]
theorem fellBasisSet_insert (K A : Set Y) (F : Set (Set Y)) :
    fellBasisSet K (insert A F) = fellBasisSet K F ∩ chabautyHit A := by
  ext C
  simp only [mem_fellBasisSet, mem_insert_iff, forall_eq_or_imp, mem_inter_iff, mem_chabautyHit]
  tauto

/-- Finite intersection formula for `ChabautyCloseds.fellBasisSet`. -/
@[simp, grind =]
theorem fellBasisSet_inter (K₁ K₂ : Set Y) (F₁ F₂ : Set (Set Y)) :
    fellBasisSet K₁ F₁ ∩ fellBasisSet K₂ F₂ = fellBasisSet (K₁ ∪ K₂) (F₁ ∪ F₂) := by
  ext C
  simp only [mem_inter_iff, mem_fellBasisSet, disjoint_union_right, mem_union]
  exact ⟨fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ ↦ ⟨⟨h1, h2⟩, fun A hA ↦ hA.elim (h3 A) (h4 A)⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, fun A hA ↦ h3 A (Or.inl hA)⟩, ⟨h2, fun A hA ↦ h3 A (Or.inr hA)⟩⟩⟩

/-- Compatibility between `ChabautyCloseds.fellBasisSet` over `Set.range O` and
`chabautyBasic`. -/
theorem fellBasisSet_range (K : Set Y) {n : ℕ} (O : Fin n → Set Y) :
    fellBasisSet K (Set.range O) = chabautyBasic K O := by
  ext C
  simp only [mem_fellBasisSet, mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    mem_chabautyBasic]

/-- Every `fellBasisSet K F` with `K` compact, `F` finite, and every `A ∈ F` open is open in
`ChabautyCloseds Y`. -/
theorem isOpen_fellBasisSet {K : Set Y} {F : Set (Set Y)} (hK : IsCompact K) (hF : F.Finite)
    (hFopen : ∀ A ∈ F, IsOpen A) : IsOpen (fellBasisSet K F) := by
  rw [fellBasisSet_eq]
  exact (isOpen_chabautyMiss hK).inter
    (hF.isOpen_biInter fun A hA ↦ isOpen_chabautyHit (hFopen A hA))

/-- **Fell basis theorem**: the sets `fellBasisSet K F` indexed by compact `K ⊆ Y` and finite
families `F` of nonempty open subsets of `Y` form a topological basis for `ChabautyCloseds Y`. -/
theorem isTopologicalBasis_fellBasis :
    IsTopologicalBasis
      {B : Set (ChabautyCloseds Y) |
        ∃ (K : Set Y) (F : Set (Set Y)),
          IsCompact K ∧ F.Finite ∧ (∀ A ∈ F, IsOpen A ∧ A.Nonempty) ∧
            B = fellBasisSet K F} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun C W hCW hW ↦ ?_
  · rintro _ ⟨K, F, hK, hF, hFopen, rfl⟩
    exact isOpen_fellBasisSet hK hF fun A hA ↦ (hFopen A hA).1
  · obtain ⟨K, n, O, hK, hO, hCB, hBW⟩ := mem_nhds_iff.mp (hW.mem_nhds hCW)
    refine ⟨fellBasisSet K (Set.range O), ⟨K, Set.range O, hK, Set.finite_range O, ?_, rfl⟩,
      ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨hO i, ?_⟩
      obtain ⟨y, -, hyO⟩ := (mem_iInter.mp hCB.2 i : ((C : Set Y) ∩ O i).Nonempty)
      exact ⟨y, hyO⟩
    · rw [fellBasisSet_range]
      exact mem_chabautyBasic.mpr ⟨mem_chabautyMiss.mp hCB.1, fun i ↦ mem_iInter.mp hCB.2 i⟩
    · rw [fellBasisSet_range]
      intro D hD
      exact hBW ⟨mem_chabautyMiss.mpr (mem_chabautyBasic.mp hD).1,
        mem_iInter.mpr fun i ↦ mem_chabautyHit.mpr ((mem_chabautyBasic.mp hD).2 i)⟩

/-- Neighborhood basis characterization in `ChabautyCloseds Y` via `fellBasisSet`. -/
theorem mem_nhds_iff_fellBasis {C : ChabautyCloseds Y} {W : Set (ChabautyCloseds Y)} :
    W ∈ 𝓝 C ↔
      ∃ (K : Set Y) (F : Set (Set Y)),
        IsCompact K ∧ F.Finite ∧ (∀ A ∈ F, IsOpen A ∧ A.Nonempty) ∧
          C ∈ fellBasisSet K F ∧ fellBasisSet K F ⊆ W := by
  rw [isTopologicalBasis_fellBasis.mem_nhds_iff]
  exact ⟨fun ⟨_, ⟨K, F, hK, hF, hFopen, rfl⟩, hCB, hBW⟩ ↦ ⟨K, F, hK, hF, hFopen, hCB, hBW⟩,
    fun ⟨K, F, hK, hF, hFopen, hCB, hBW⟩ ↦ ⟨fellBasisSet K F, ⟨K, F, hK, hF, hFopen, rfl⟩,
      hCB, hBW⟩⟩

end FellBasis

/-! ### Part 2: Isolated Empty Set, Functoriality, and Identification with `Compacts X` -/

section BotAndFunctor

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A closed set in `ChabautyCloseds Y` coerces to `∅` iff it equals `⊥`. -/
@[simp, grind =]
theorem coe_eq_empty {F : ChabautyCloseds Y} : (F : Set Y) = ∅ ↔ F = ⊥ :=
  SetLike.coe_injective.eq_iff' rfl

/-- A closed set in `ChabautyCloseds Y` has nonempty carrier iff it is distinct from `⊥`. -/
@[simp, grind =]
theorem coe_nonempty {F : ChabautyCloseds Y} : (F : Set Y).Nonempty ↔ F ≠ ⊥ :=
  nonempty_iff_ne_empty.trans coe_eq_empty.not

/-- The miss set of `Set.univ` in `ChabautyCloseds Y` is the singleton `{⊥}`. -/
@[simp, grind =]
theorem chabautyMiss_univ : chabautyMiss (Set.univ : Set Y) = {(⊥ : ChabautyCloseds Y)} := by
  ext F
  simp only [mem_chabautyMiss, Set.disjoint_iff_inter_eq_empty, Set.inter_univ, coe_eq_empty,
    mem_singleton_iff]

/-- The hit set of `Set.univ` in `ChabautyCloseds Y` is the complement of `{⊥}`. -/
@[simp, grind =]
theorem chabautyHit_univ : chabautyHit (Set.univ : Set Y) = {(⊥ : ChabautyCloseds Y)}ᶜ := by
  ext F
  simp only [mem_chabautyHit, inter_univ, coe_nonempty, mem_compl_iff, mem_singleton_iff]

/-- For every topological space `Y`, the singleton `{⊥}` is closed in `ChabautyCloseds Y`. -/
theorem isClosed_singleton_bot : IsClosed {(⊥ : ChabautyCloseds Y)} := by
  rw [← chabautyMiss_univ]
  exact isClosed_chabautyMiss isOpen_univ

/-- When `Y` is compact, `{⊥}` is open in `ChabautyCloseds Y` (`chabautyMiss Set.univ`). -/
theorem isOpen_singleton_bot_of_compactSpace [CompactSpace Y] :
    IsOpen {(⊥ : ChabautyCloseds Y)} := by
  rw [← chabautyMiss_univ]
  exact isOpen_chabautyMiss isCompact_univ

/-- When `Y` is compact, `{⊥}` is clopen (hence `⊥` is isolated) in `ChabautyCloseds Y`. -/
theorem isClopen_singleton_bot_of_compactSpace [CompactSpace Y] :
    IsClopen {(⊥ : ChabautyCloseds Y)} :=
  ⟨isClosed_singleton_bot, isOpen_singleton_bot_of_compactSpace⟩

/-- Over a compact space `Y`, convergence to `⊥` in `ChabautyCloseds Y` holds iff the family is
eventually identically `⊥`. -/
theorem tendsto_bot_iff_eventually_eq_bot [CompactSpace Y] {ι : Type*} {l : Filter ι}
    {u : ι → ChabautyCloseds Y} :
    Tendsto u l (𝓝 (⊥ : ChabautyCloseds Y)) ↔ ∀ᶠ i in l, u i = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using h.eventually (isOpen_singleton_bot_of_compactSpace.mem_nhds rfl)
  · exact tendsto_const_nhds.congr' (h.mono fun _ hi ↦ hi.symm)

private lemma continuous_mapHomeomorph_aux {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) :
    Continuous (fun F : ChabautyCloseds A ↦
      (⟨⟨e '' (F : Set A), e.isClosed_image.mpr F.isClosed⟩⟩ : ChabautyCloseds B)) := by
  rw [continuous_generateFrom_iff]
  rintro _ (⟨K, hK, rfl⟩ | ⟨U, hU, rfl⟩)
  · have hpre :
        (fun F : ChabautyCloseds A ↦
          (⟨⟨e '' (F : Set A), e.isClosed_image.mpr F.isClosed⟩⟩ : ChabautyCloseds B)) ⁻¹'
          chabautyMiss K = chabautyMiss (e ⁻¹' K) := by
      ext F
      simp only [mem_preimage, mem_chabautyMiss, coe_mk, Closeds.coe_mk]
      exact ⟨fun h ↦ Set.disjoint_left.mpr fun x hxF hxK ↦
          Set.disjoint_left.mp h ⟨x, hxF, rfl⟩ hxK,
        fun h ↦ Set.disjoint_left.mpr fun _ ⟨x, hxF, hxy⟩ heK ↦
          Set.disjoint_left.mp h hxF (Set.mem_preimage.mpr (hxy ▸ heK))⟩
    rw [hpre]
    have hEq : e ⁻¹' K = e.symm '' K := by
      ext x
      exact ⟨fun h ↦ ⟨e x, h, e.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy⟩
    have hKc : IsCompact (e ⁻¹' K) := hEq ▸ hK.image e.symm.continuous
    exact isOpen_chabautyMiss hKc
  · have hpre :
        (fun F : ChabautyCloseds A ↦
          (⟨⟨e '' (F : Set A), e.isClosed_image.mpr F.isClosed⟩⟩ : ChabautyCloseds B)) ⁻¹'
          chabautyHit U = chabautyHit (e ⁻¹' U) := by
      ext F
      simp only [mem_preimage, mem_chabautyHit, coe_mk, Closeds.coe_mk, Set.Nonempty,
        mem_inter_iff, mem_image]
      exact ⟨fun ⟨_, ⟨x, hxF, rfl⟩, hxU⟩ ↦ ⟨x, hxF, hxU⟩,
        fun ⟨x, hxF, hxU⟩ ↦ ⟨e x, ⟨x, hxF, rfl⟩, hxU⟩⟩
    rw [hpre]
    exact isOpen_chabautyHit (hU.preimage e.continuous)

/-- Functorial homeomorphism `ChabautyCloseds X ≃ₜ ChabautyCloseds Y` induced by `e : X ≃ₜ Y`. -/
def mapHomeomorph (e : X ≃ₜ Y) : ChabautyCloseds X ≃ₜ ChabautyCloseds Y where
  toFun F := ⟨⟨e '' (F : Set X), e.isClosed_image.mpr F.isClosed⟩⟩
  invFun G := ⟨⟨e.symm '' (G : Set Y), e.symm.isClosed_image.mpr G.isClosed⟩⟩
  left_inv F := SetLike.coe_injective <| by
    simp only [coe_mk, Closeds.coe_mk, ← image_comp, e.symm_comp_self, image_id]
  right_inv G := SetLike.coe_injective <| by
    simp only [coe_mk, Closeds.coe_mk, ← image_comp, e.self_comp_symm, image_id]
  continuous_toFun := by exact continuous_mapHomeomorph_aux e
  continuous_invFun := by exact continuous_mapHomeomorph_aux e.symm

/-- Definitional unfolding of `ChabautyCloseds.mapHomeomorph`. -/
theorem mapHomeomorph_def (e : X ≃ₜ Y) (F : ChabautyCloseds X) :
    mapHomeomorph e F = ⟨⟨e '' (F : Set X), e.isClosed_image.mpr F.isClosed⟩⟩ := rfl

/-- Underlying carrier set of `ChabautyCloseds.mapHomeomorph e F`. -/
@[simp, grind =]
theorem coe_mapHomeomorph (e : X ≃ₜ Y) (F : ChabautyCloseds X) :
    (mapHomeomorph e F : Set Y) = e '' (F : Set X) := rfl

/-- `ChabautyCloseds.mapHomeomorph` commutes with inversion. -/
@[simp, grind =]
theorem mapHomeomorph_symm (e : X ≃ₜ Y) : (mapHomeomorph e).symm = mapHomeomorph e.symm := rfl

/-- `ChabautyCloseds.mapHomeomorph` preserves the identity homeomorphism. -/
@[simp, grind =]
theorem mapHomeomorph_refl :
    mapHomeomorph (Homeomorph.refl X) = Homeomorph.refl (ChabautyCloseds X) := by
  ext F x
  simp

/-- `ChabautyCloseds.mapHomeomorph` is functorial under composition. -/
@[simp, grind =]
theorem mapHomeomorph_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    mapHomeomorph (e₁.trans e₂) = (mapHomeomorph e₁).trans (mapHomeomorph e₂) := by
  ext F z
  simp [Set.image_image]

end BotAndFunctor

section CompactHausdorffCompacts

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Canonical homeomorphism `ChabautyCloseds X ≃ₜ Compacts X` over any compact Hausdorff space
`X`, identifying the Chabauty–Fell topology with the Vietoris topology on compact subsets. -/
def toCompactsHomeomorph : ChabautyCloseds X ≃ₜ Compacts X where
  toFun F := ⟨F, F.isClosed.isCompact⟩
  invFun K := ⟨K.toCloseds⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_induced_rng, continuous_generateFrom_iff]
    rintro _ (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)
    · have hpre :
          (SetLike.coe ∘ fun F : ChabautyCloseds X ↦
            (⟨F, F.isClosed.isCompact⟩ : Compacts X)) ⁻¹' U.powerset = chabautyMiss Uᶜ := by
        ext F
        simp only [mem_preimage, Function.comp_apply, Compacts.coe_mk, mem_powerset_iff,
          mem_chabautyMiss, disjoint_compl_right_iff_subset]
      rw [hpre]
      exact isOpen_chabautyMiss hU.isClosed_compl.isCompact
    · exact isOpen_chabautyHit hV
  continuous_invFun := by
    rw [continuous_generateFrom_iff]
    rintro _ (⟨K, hK, rfl⟩ | ⟨U, hU, rfl⟩)
    · have hpre :
          (fun C : Compacts X ↦ (⟨C.toCloseds⟩ : ChabautyCloseds X)) ⁻¹' chabautyMiss K =
            Compacts.vietorisUpper Kᶜ := by
        ext C
        simp only [mem_preimage, mem_chabautyMiss, coe_mk, Compacts.coe_toCloseds,
          Compacts.mem_vietorisUpper_iff]
        exact Set.subset_compl_iff_disjoint_right.symm
      rw [hpre]
      exact Compacts.isOpen_vietorisUpper hK.isClosed.isOpen_compl
    · exact Compacts.isOpen_vietorisLower hU

/-- Definitional unfolding of `ChabautyCloseds.toCompactsHomeomorph`. -/
theorem toCompactsHomeomorph_def :
    (toCompactsHomeomorph : ChabautyCloseds X → Compacts X) =
      fun F ↦ ⟨F, F.isClosed.isCompact⟩ := rfl

/-- Forward evaluation of `ChabautyCloseds.toCompactsHomeomorph`. -/
@[simp, grind =]
theorem toCompactsHomeomorph_apply (F : ChabautyCloseds X) :
    toCompactsHomeomorph F = ⟨F, F.isClosed.isCompact⟩ := rfl

/-- Inverse evaluation of `ChabautyCloseds.toCompactsHomeomorph`. -/
@[simp, grind =]
theorem toCompactsHomeomorph_symm_apply (K : Compacts X) :
    (toCompactsHomeomorph : ChabautyCloseds X ≃ₜ Compacts X).symm K = ⟨K.toCloseds⟩ := rfl

end CompactHausdorffCompacts

/-! ### Part 3: Compact Metric Hausdorff–Fell Correspondence -/

section CompactUniformAndMetric

/-- Over a compact Hausdorff uniform space `X` (in particular over any compact metric space), the
Chabauty–Fell hyperspace `ChabautyCloseds X` is homeomorphic to `Closeds X` equipped with the
Hausdorff uniformity (and hence `Metric.hausdorffEDist` when `X` is an `EMetricSpace` or
`MetricSpace`). -/
noncomputable def toClosedsHomeomorph {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X] :
    ChabautyCloseds X ≃ₜ Closeds X where
  toEquiv := orderIsoCloseds.toEquiv
  continuous_toFun := Compacts.continuous_toCloseds.comp toCompactsHomeomorph.continuous
  continuous_invFun := by
    have hEmb : IsEmbedding (fun F : ChabautyCloseds X ↦ F.toCloseds) :=
      Compacts.isEmbedding_toCloseds.comp toCompactsHomeomorph.isEmbedding
    rw [continuous_iff_continuousAt]
    intro C
    rw [hEmb.isInducing.continuousAt_iff]
    exact continuousAt_id

/-- Definitional unfolding of `ChabautyCloseds.toClosedsHomeomorph`. -/
theorem toClosedsHomeomorph_def {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X] :
    (toClosedsHomeomorph : ChabautyCloseds X → Closeds X) = fun F ↦ F.toCloseds := rfl

/-- Forward evaluation of `ChabautyCloseds.toClosedsHomeomorph`. -/
@[simp, grind =]
theorem toClosedsHomeomorph_apply {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X]
    (F : ChabautyCloseds X) : toClosedsHomeomorph F = F.toCloseds := rfl

/-- Inverse evaluation of `ChabautyCloseds.toClosedsHomeomorph`. -/
@[simp, grind =]
theorem toClosedsHomeomorph_symm_apply {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X]
    (C : Closeds X) :
    (toClosedsHomeomorph : ChabautyCloseds X ≃ₜ Closeds X).symm C = ⟨C⟩ := rfl

/-- Over any compact Hausdorff space `X` (in particular over any compact metric space), the
subspace `{F : ChabautyCloseds X // (F : Set X).Nonempty}` of nonempty closed subsets is
homeomorphic to `NonemptyCompacts X` (which carries the finite Hausdorff metric
`Metric.hausdorffDist` whenever `X` is a `MetricSpace`). -/
def nonemptyHomeomorph {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    {F : ChabautyCloseds X // (F : Set X).Nonempty} ≃ₜ NonemptyCompacts X where
  toFun F := ⟨toCompactsHomeomorph F.1, F.2⟩
  invFun K := ⟨toCompactsHomeomorph.symm K.toCompacts, K.nonempty⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := NonemptyCompacts.ext rfl
  continuous_toFun :=
    NonemptyCompacts.isEmbedding_toCompacts.continuous_iff.mpr <|
      toCompactsHomeomorph.continuous.comp continuous_subtype_val
  continuous_invFun :=
    Continuous.subtype_mk
      (toCompactsHomeomorph.symm.continuous.comp NonemptyCompacts.continuous_toCompacts) _

/-- Definitional unfolding of `ChabautyCloseds.nonemptyHomeomorph`. -/
theorem nonemptyHomeomorph_def {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (nonemptyHomeomorph :
      {F : ChabautyCloseds X // (F : Set X).Nonempty} → NonemptyCompacts X) =
      fun F ↦ ⟨toCompactsHomeomorph F.1, F.2⟩ := rfl

/-- Forward evaluation of `ChabautyCloseds.nonemptyHomeomorph`. -/
@[simp, grind =]
theorem nonemptyHomeomorph_apply {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : {F : ChabautyCloseds X // (F : Set X).Nonempty}) :
    nonemptyHomeomorph F = ⟨toCompactsHomeomorph F.1, F.2⟩ := rfl

/-- Inverse evaluation of `ChabautyCloseds.nonemptyHomeomorph`. -/
@[simp, grind =]
theorem nonemptyHomeomorph_symm_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (K : NonemptyCompacts X) :
    (nonemptyHomeomorph :
      {F : ChabautyCloseds X // (F : Set X).Nonempty} ≃ₜ NonemptyCompacts X).symm K =
      ⟨toCompactsHomeomorph.symm K.toCompacts, K.nonempty⟩ := rfl

/-- Carrier set of `ChabautyCloseds.nonemptyHomeomorph F`. -/
theorem coe_nonemptyHomeomorph {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : {F : ChabautyCloseds X // (F : Set X).Nonempty}) :
    (nonemptyHomeomorph F : Set X) = F.1 := rfl

/-- Underlying `ChabautyCloseds` element of `(ChabautyCloseds.nonemptyHomeomorph).symm K`. -/
theorem coe_nonemptyHomeomorph_symm {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (K : NonemptyCompacts X) :
    ((nonemptyHomeomorph.symm K : {F : ChabautyCloseds X // (F : Set X).Nonempty}).1 : Set X) =
      K := rfl

/-- Over a compact extended metric space (in particular a compact metric space), filter convergence
in the Chabauty–Fell topology on `ChabautyCloseds X` coincides with convergence to `0` in the
extended Hausdorff distance `Metric.hausdorffEDist`. -/
theorem tendsto_iff_hausdorffEDist {X : Type*} [EMetricSpace X] [CompactSpace X] {ι : Type*}
    {l : Filter ι} {u : ι → ChabautyCloseds X} {F : ChabautyCloseds X} :
    Tendsto u l (𝓝 F) ↔
      Tendsto (fun i ↦ Metric.hausdorffEDist (u i : Set X) F) l (𝓝 0) := by
  rw [toClosedsHomeomorph.isInducing.tendsto_nhds_iff, tendsto_iff_edist_tendsto_0]
  simp only [Function.comp_def, toClosedsHomeomorph_apply, Closeds.edist_eq, coe_toCloseds]

/-- Over a compact metric space `X`, for an eventually nonempty family `u : ι → ChabautyCloseds X`
and nonempty closed limit `F`, filter convergence in `ChabautyCloseds X` coincides with
convergence to `0` in the real-valued Hausdorff distance `Metric.hausdorffDist` (explicitly
guarding Mathlib's totalized default `Metric.hausdorffDist s ∅ = 0`). -/
theorem tendsto_iff_hausdorffDist_of_nonempty {X : Type*} [MetricSpace X] [CompactSpace X]
    {ι : Type*} {l : Filter ι} {u : ι → ChabautyCloseds X} {F : ChabautyCloseds X}
    (hu : ∀ᶠ i in l, (u i : Set X).Nonempty) (hF : (F : Set X).Nonempty) :
    Tendsto u l (𝓝 F) ↔
      Tendsto (fun i ↦ Metric.hausdorffDist (u i : Set X) F) l (𝓝 0) := by
  rw [tendsto_iff_hausdorffEDist]
  have hne : ∀ᶠ i in l, Metric.hausdorffEDist (u i : Set X) F ≠ ⊤ :=
    hu.mono fun i hi ↦ Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hi hF
      (u i).isClosed.isCompact.isBounded F.isClosed.isCompact.isBounded
  constructor
  · intro h
    simpa only [Metric.hausdorffDist, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  · intro h
    have hofReal : Tendsto (fun i ↦ ENNReal.ofReal (Metric.hausdorffDist (u i : Set X) F)) l
        (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal h
    refine hofReal.congr' (hne.mono fun i hi ↦ ?_)
    exact ENNReal.ofReal_toReal hi

/-- Transport of the Hausdorff–Fell correspondence along a homeomorphism `e : X ≃ₜ Y` from a
topological space `X` onto a compact Hausdorff uniform space `Y` (in particular a compact metric
space). -/
theorem homeomorph_closeds_of_equiv {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    [CompactSpace Y] [T2Space Y] (e : X ≃ₜ Y) :
    Nonempty (ChabautyCloseds X ≃ₜ Closeds Y) :=
  ⟨(mapHomeomorph e).trans toClosedsHomeomorph⟩

/-- Transport of the nonempty Hausdorff–Fell correspondence along a homeomorphism `e : X ≃ₜ Y`
from a topological space `X` onto a compact Hausdorff space `Y` (in particular a compact metric
space). -/
theorem nonempty_homeomorph_nonemptyCompacts_of_equiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (e : X ≃ₜ Y) :
    Nonempty ({F : ChabautyCloseds X // (F : Set X).Nonempty} ≃ₜ NonemptyCompacts Y) :=
  let hto : ∀ F : {F : ChabautyCloseds X // (F : Set X).Nonempty},
      ((mapHomeomorph e F.1 : ChabautyCloseds Y) : Set Y).Nonempty :=
    fun F ↦ (coe_mapHomeomorph e F.1).symm ▸ F.2.image e
  let hinv : ∀ G : {G : ChabautyCloseds Y // (G : Set Y).Nonempty},
      (((mapHomeomorph e).symm G.1 : ChabautyCloseds X) : Set X).Nonempty :=
    fun G ↦ (coe_mapHomeomorph e.symm G.1).symm ▸ G.2.image e.symm
  let g : {F : ChabautyCloseds X // (F : Set X).Nonempty} ≃ₜ
      {G : ChabautyCloseds Y // (G : Set Y).Nonempty} :=
    { toFun := fun F ↦ ⟨mapHomeomorph e F.1, hto F⟩
      invFun := fun G ↦ ⟨(mapHomeomorph e).symm G.1, hinv G⟩
      left_inv := fun F ↦ Subtype.ext ((mapHomeomorph e).symm_apply_apply F.1)
      right_inv := fun G ↦ Subtype.ext ((mapHomeomorph e).apply_symm_apply G.1)
      continuous_toFun :=
        ((mapHomeomorph e).continuous.comp continuous_subtype_val).subtype_mk hto
      continuous_invFun :=
        ((mapHomeomorph e).symm.continuous.comp continuous_subtype_val).subtype_mk hinv }
  ⟨g.trans nonemptyHomeomorph⟩

end CompactUniformAndMetric

end ChabautyCloseds

/-! ### Part 4: Domain-Authentic Witnesses on `unitInterval` -/

section UnitIntervalWitnesses

/-- On `unitInterval` (`[0, 1]`), the extended Hausdorff distance between `⊥` (`∅`) and `⊤`
(`Set.univ`) is `⊤`, showing why `Closeds unitInterval` uses `ℝ≥0∞`-valued `EMetricSpace`. -/
theorem Closeds.hausdorffEDist_bot_top_unitInterval :
    Metric.hausdorffEDist ((⊥ : Closeds unitInterval) : Set unitInterval)
      (⊤ : Closeds unitInterval) = ⊤ := by
  rw [Metric.hausdorffEDist_comm, Closeds.coe_bot]
  exact Metric.hausdorffEDist_empty ⟨0, trivial⟩

/-- On `unitInterval` (`[0, 1]`), the real-valued Hausdorff distance between `{0}` and `{1}` in
`NonemptyCompacts unitInterval` equals `1`. -/
theorem NonemptyCompacts.hausdorffDist_singleton_zero_one_unitInterval :
    Metric.hausdorffDist (({0} : NonemptyCompacts unitInterval) : Set unitInterval)
      ({1} : NonemptyCompacts unitInterval) = 1 ∧
      dist ({0} : NonemptyCompacts unitInterval) {1} = 1 := by
  have h01 : dist (0 : unitInterval) (1 : unitInterval) = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    norm_num
  refine ⟨?_, ?_⟩
  · simp [NonemptyCompacts.coe_singleton, h01]
  · simpa [NonemptyCompacts.dist_eq, NonemptyCompacts.coe_singleton] using h01

/-- Concrete Fell `fellBasisSet` neighborhood separation in `ChabautyCloseds unitInterval`:
`{0}` and `{0, 1}` are separated by disjoint Fell basic sets `fellBasisSet K₁ F₁` and
`fellBasisSet K₂ F₂` with compact miss sets and finite families of nonempty open hit sets. -/
theorem ChabautyCloseds.exists_fellBasisSet_separating_unitInterval :
    ∃ (K₁ : Set unitInterval) (F₁ : Set (Set unitInterval))
      (K₂ : Set unitInterval) (F₂ : Set (Set unitInterval)),
      IsCompact K₁ ∧ F₁.Finite ∧ (∀ A ∈ F₁, IsOpen A ∧ A.Nonempty) ∧
      IsCompact K₂ ∧ F₂.Finite ∧ (∀ A ∈ F₂, IsOpen A ∧ A.Nonempty) ∧
      ChabautyCloseds.singleton (0 : unitInterval) ∈ ChabautyCloseds.fellBasisSet K₁ F₁ ∧
      ChabautyCloseds.singleton (0 : unitInterval) ⊔ ChabautyCloseds.singleton 1 ∈
        ChabautyCloseds.fellBasisSet K₂ F₂ ∧
      Disjoint (ChabautyCloseds.fellBasisSet K₁ F₁) (ChabautyCloseds.fellBasisSet K₂ F₂) := by
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let K₁ : Set unitInterval := Set.Ici m
  let A : Set unitInterval := Set.Iio m
  let B : Set unitInterval := Set.Ioi m
  have hK₁ : IsCompact K₁ := isClosed_Ici.isCompact
  have hA : IsOpen A := isOpen_Iio
  have hB : IsOpen B := isOpen_Ioi
  have hAne : A.Nonempty := ⟨0, show (0 : ℝ) < 1 / 2 by norm_num⟩
  have hBne : B.Nonempty := ⟨1, show (1 / 2 : ℝ) < 1 by norm_num⟩
  refine ⟨K₁, {A}, ∅, {A, B}, hK₁, finite_singleton A, ?_, isCompact_empty, by simp, ?_,
    ?_, ?_, ?_⟩
  · rintro _ rfl; exact ⟨hA, hAne⟩
  · rintro _ (rfl | rfl) <;> [exact ⟨hA, hAne⟩; exact ⟨hB, hBne⟩]
  · rw [ChabautyCloseds.mem_fellBasisSet]
    refine ⟨?_, ?_⟩
    · rw [ChabautyCloseds.coe_singleton, disjoint_singleton_left]
      intro hm
      change (1 / 2 : ℝ) ≤ 0 at hm
      norm_num at hm
    · rintro _ rfl
      refine ⟨0, ChabautyCloseds.mem_singleton.mpr rfl, ?_⟩
      change (0 : ℝ) < 1 / 2
      norm_num
  · rw [ChabautyCloseds.mem_fellBasisSet]
    refine ⟨disjoint_empty _, ?_⟩
    rintro _ (rfl | rfl)
    · refine ⟨0, Or.inl (ChabautyCloseds.mem_singleton.mpr rfl), ?_⟩
      change (0 : ℝ) < 1 / 2
      norm_num
    · refine ⟨1, Or.inr (ChabautyCloseds.mem_singleton.mpr rfl), ?_⟩
      change (1 / 2 : ℝ) < 1
      norm_num
  · rw [Set.disjoint_left]
    intro C hC₁ hC₂
    rw [ChabautyCloseds.mem_fellBasisSet] at hC₁ hC₂
    obtain ⟨x, hxC, hxB⟩ := hC₂.2 B (by simp)
    exact Disjoint.notMem_of_mem_left hC₁.1 hxC (le_of_lt hxB)

end UnitIntervalWitnesses

end TopologicalSpace
