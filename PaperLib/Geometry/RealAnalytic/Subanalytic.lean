module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Hausdorff
public import PaperLib.Geometry.RealAnalytic.SemianalyticMap
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import PaperLib.Analysis.AnalyticOMinimality.CellSlicing
import PaperLib.Analysis.AnalyticOMinimality.GabrielovSubanalytic
import PaperLib.Analysis.AnalyticOMinimality.OpenProjections
import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology
import TauCeti.Topology.LocallyClosed

/-!
# Subanalytic Sets, Intrinsic Dimension, Fiber Bounds, and Codimension-One Nullity
Develops `Manifold.SubanalyticAt`, `Manifold.IsSubanalytic`, and `Manifold.subanalyticDim` under
standard Lean axioms; see Bierstone–Milman, *Publ. Math. IHÉS* **67** (1988), 5–42.
-/

public section
open Filter Function IsManifold MeasureTheory Set Topology
open OpenPartialHomeomorph (extendTrans_source extendTrans_apply extendTrans_symm_apply)
open scoped ContDiff ENNReal Manifold NNReal

namespace Manifold

local instance instBoundarylessProd {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless] :
    (I.prod I').Boundaryless :=
  ⟨by rw [ModelWithCorners.range_prod, I.range_eq_univ, I'.range_eq_univ, univ_prod_univ]⟩

private noncomputable def modelLinearEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (LinearEquiv.ofFinrankEq E (Fin (Module.finrank ℝ E) → ℝ) (by simp)).toContinuousLinearEquiv

private noncomputable abbrev mChart {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] (x : M) :=
  (chartAt H x).extendTrans I (modelLinearEquiv E).toHomeomorph

section Dimension
variable {M : Type*} [TopologicalSpace M]
/-- Intrinsic submanifold dimension of `s ⊆ M`. -/
noncomputable def subanalyticDim (s : Set M) : WithBot ℕ∞ := ⨆ (t : Set M) (_ : t ⊆ s)
  (_ : t.Nonempty) (d : ℕ) (_ : ∃ f : t → (Fin d → ℝ), IsOpenEmbedding f), (d : WithBot ℕ∞)

/-- Defining formula for `Manifold.subanalyticDim`. -/
theorem subanalyticDim_def (s : Set M) : subanalyticDim s = ⨆ (t : Set M) (_ : t ⊆ s)
    (_ : t.Nonempty) (d : ℕ) (_ : ∃ f : t → (Fin d → ℝ), IsOpenEmbedding f), (d : WithBot ℕ∞) :=
  by rfl

/-- Upper-bound characterization of `Manifold.subanalyticDim`. -/
theorem subanalyticDim_le_iff {s : Set M} {k : WithBot ℕ∞} :
    subanalyticDim s ≤ k ↔ ∀ t ⊆ s, t.Nonempty → ∀ (d : ℕ) (f : t → (Fin d → ℝ)),
      IsOpenEmbedding f → (d : WithBot ℕ∞) ≤ k := by
  simp only [subanalyticDim, iSup_le_iff]; exact forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ ⟨fun h f hf ↦ h ⟨f, hf⟩, fun h ⟨f, hf⟩ ↦ h f hf⟩

/-- A nonempty space embedding into `s` and openly into `Fin d → ℝ` bounds `subanalyticDim s`. -/
theorem le_subanalyticDim {X : Type*} [TopologicalSpace X] [Nonempty X] {s : Set M} {g : X → M}
    (hg : IsEmbedding g) (hgs : range g ⊆ s) {d : ℕ} {f : X → (Fin d → ℝ)}
    (hf : IsOpenEmbedding f) : (d : WithBot ℕ∞) ≤ subanalyticDim s :=
  le_iSup₂_of_le (range g) hgs <| le_iSup_of_le (range_nonempty g) <| le_iSup₂_of_le d
    ⟨f ∘ hg.toHomeomorph.symm, hf.comp hg.toHomeomorph.symm.isOpenEmbedding⟩ le_rfl

/-- `Manifold.subanalyticDim s = ⊥` iff `s = ∅`. -/
@[simp] theorem subanalyticDim_eq_bot_iff {s : Set M} : subanalyticDim s = ⊥ ↔ s = ∅ :=
  ⟨fun h ↦ by_contra fun hs ↦ by
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hs
    have h0 := le_subanalyticDim (X := ({x} : Set M)) .subtypeVal (by simpa using hx)
      (Homeomorph.homeomorphOfUnique ({x} : Set M) (Fin 0 → ℝ)).isOpenEmbedding
    simp [h] at h0,
   fun h ↦ h ▸ le_bot_iff.1 (subanalyticDim_le_iff.2 fun _ ht hne ↦
    absurd (subset_empty_iff.1 ht) hne.ne_empty)⟩

/-- The empty set has `Manifold.subanalyticDim` equal to `⊥`. -/
@[simp] theorem subanalyticDim_empty : subanalyticDim (∅ : Set M) = ⊥ :=
  subanalyticDim_eq_bot_iff.2 rfl

/-- Monotonicity of `Manifold.subanalyticDim` under inclusion. -/
theorem subanalyticDim_mono {s t : Set M} (h : s ⊆ t) : subanalyticDim s ≤ subanalyticDim t :=
  subanalyticDim_le_iff.2 fun _ hu hne _ _ hf ↦
    have := hne.to_subtype; le_subanalyticDim .subtypeVal (by simpa using hu.trans h) hf

/-- On `Fin n → ℝ`, `Manifold.subanalyticDim` agrees with `TauCeti.semialgebraicDim`. -/
theorem subanalyticDim_eq_semialgebraicDim {n : ℕ} (s : Set (Fin n → ℝ)) :
    subanalyticDim s = TauCeti.semialgebraicDim s :=
  le_antisymm (subanalyticDim_le_iff.2 fun _ ht hne _ _ hf ↦ have := hne.to_subtype
      TauCeti.le_semialgebraicDim .subtypeVal (by simpa using ht) hf)
    (TauCeti.semialgebraicDim_le_iff.2 fun _ ht hne _ _ hf ↦ have := hne.to_subtype
      le_subanalyticDim .subtypeVal (by simpa using ht) hf)

/-- Topological embeddings do not increase `Manifold.subanalyticDim`. -/
theorem subanalyticDim_le_of_isEmbedding {N : Type*} [TopologicalSpace N] {t : Set N} {s : Set M}
    {g : t → M} (hg : IsEmbedding g) (hgs : range g ⊆ s) : subanalyticDim t ≤ subanalyticDim s :=
  subanalyticDim_le_iff.2 fun _ hu hne _ _ hf ↦ have := hne.to_subtype
    le_subanalyticDim (hg.comp (.inclusion hu)) ((range_comp_subset_range _ _).trans hgs) hf

/-- Topological embeddings preserve `Manifold.subanalyticDim` on images. -/
@[simp] theorem subanalyticDim_image_of_isEmbedding {N : Type*} [TopologicalSpace N] {f : M → N}
    (hf : IsEmbedding f) (s : Set M) : subanalyticDim (f '' s) = subanalyticDim s :=
  le_antisymm (subanalyticDim_le_of_isEmbedding (hf.toHomeomorph.symm.isEmbedding.comp
      (.inclusion (image_subset_range f s))) (by rintro _ ⟨⟨_, x, hx, rfl⟩, rfl⟩; simpa using hx))
    (subanalyticDim_le_of_isEmbedding (hf.comp .subtypeVal) fun _ ⟨x, h⟩ ↦ h ▸ ⟨x.1, x.2, rfl⟩)

/-- Homeomorphisms preserve `Manifold.subanalyticDim`. -/
@[simp] theorem subanalyticDim_image_homeomorph {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N)
    (s : Set M) : subanalyticDim (e '' s) = subanalyticDim s :=
  subanalyticDim_image_of_isEmbedding e.isEmbedding s

/-- A nonempty subset openly embedding into `Fin d → ℝ` has `subanalyticDim` equal to `d`. -/
theorem subanalyticDim_eq_of_isOpenEmbedding {s : Set M} (hs : s.Nonempty) {d : ℕ}
    {f : s → (Fin d → ℝ)} (hf : IsOpenEmbedding f) : subanalyticDim s = d :=
  have := hs.to_subtype
  le_antisymm (subanalyticDim_le_iff.2 fun _ ht hne _ _ hg ↦ by
    have := hne.to_subtype
    have h := hg.finrank_le_of_isEmbedding (E := Fin d → ℝ) (hf.isEmbedding.comp (.inclusion ht))
    simp only [Module.finrank_fin_fun] at h; exact_mod_cast h)
    (le_subanalyticDim .subtypeVal (by simp) hf)

private lemma isEmbedding_oph_restrict {N : Type*} [TopologicalSpace N]
    (φ : OpenPartialHomeomorph M N) (t : Set M) :
    IsEmbedding (fun u : ((Subtype.val : t → M) ⁻¹' φ.source) ↦ φ u.1.1) :=
  (IsEmbedding.subtypeVal.comp φ.toHomeomorphSourceTarget.isEmbedding).comp (IsEmbedding.of_comp
    (f := fun u : ((Subtype.val : t → M) ⁻¹' φ.source) ↦ (⟨u.1.1, u.2⟩ : φ.source)) (by continuity)
    continuous_subtype_val (by simpa [Function.comp_def] using
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal))

private theorem subanalyticDim_oph_image {N : Type*} [TopologicalSpace N]
    (φ : OpenPartialHomeomorph M N) {s : Set M} (hs : s ⊆ φ.source) :
    subanalyticDim (φ '' s) = subanalyticDim s := by
  rw [show φ '' s = (Subtype.val ∘ φ.toHomeomorphSourceTarget) '' (Subtype.val ⁻¹' s) from
      Set.ext fun _ ↦ ⟨fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hs hy⟩, hy, h⟩, fun ⟨⟨y, _⟩, hy, h⟩ ↦ ⟨y, hy, h⟩⟩,
    subanalyticDim_image_of_isEmbedding
      (IsEmbedding.subtypeVal.comp φ.toHomeomorphSourceTarget.isEmbedding),
    ← subanalyticDim_image_of_isEmbedding IsEmbedding.subtypeVal, Subtype.image_preimage_coe,
    inter_eq_right.2 hs]

private theorem isLocallyClosed_oph_symm_image {N : Type*} [TopologicalSpace N]
    (φ : OpenPartialHomeomorph M N) {C : Set N} (hCt : C ⊆ φ.target) (hC : IsLocallyClosed C) :
    IsLocallyClosed (φ.symm '' C) := by
  rcases hC with ⟨U, F, hUo, hFc, rfl⟩
  exact (Set.ext fun x ↦ ⟨fun ⟨v, hv, h⟩ ↦ h ▸ ⟨⟨φ.map_target (hCt hv), by
      simpa [φ.right_inv (hCt hv)] using hv.1⟩, fun h' ↦
      h'.2 (by simpa [φ.right_inv (hCt hv)] using hv.2)⟩,
    fun ⟨⟨hx, hU⟩, hF⟩ ↦ ⟨φ x, ⟨hU, not_not.1 fun h ↦ hF ⟨hx, h⟩⟩, φ.left_inv hx⟩⟩ :
      φ.symm '' (U ∩ F) = (φ.source ∩ φ ⁻¹' U) ∩ (φ.source ∩ φ ⁻¹' Fᶜ)ᶜ) ▸
    (φ.continuousOn.isOpen_inter_preimage φ.open_source hUo).isLocallyClosed.inter
      (φ.continuousOn.isOpen_inter_preimage
        φ.open_source hFc.isOpen_compl).isClosed_compl.isLocallyClosed

/-- On a boundaryless charted space modeled on `E`, `subanalyticDim s ≤ Module.finrank ℝ E`. -/
theorem subanalyticDim_le_finrank {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [ChartedSpace H M] (s : Set M) : subanalyticDim s ≤ (Module.finrank ℝ E : WithBot ℕ∞) :=
  subanalyticDim_le_iff.2 fun t _ ⟨x₀, hx₀⟩ _ _ hf ↦ by
    let φ := mChart I x₀
    have : Nonempty ((Subtype.val : t → M) ⁻¹' φ.source) :=
      ⟨⟨⟨x₀, hx₀⟩, by rw [mem_preimage, extendTrans_source]; exact mem_chart_source H x₀⟩⟩
    have h := (hf.comp (φ.open_source.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
      ).finrank_le_of_isEmbedding (isEmbedding_oph_restrict φ t)
    simp only [Module.finrank_fin_fun] at h; exact_mod_cast h

/-- Every nonempty open subset of a boundaryless charted space has `subanalyticDim = finrank`. -/
theorem subanalyticDim_eq_of_isOpen {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [ChartedSpace H M] {U : Set M} (hU : IsOpen U) (hUne : U.Nonempty) :
    subanalyticDim U = (Module.finrank ℝ E : WithBot ℕ∞) := by
  refine le_antisymm (subanalyticDim_le_finrank I U) ?_; obtain ⟨x₀, hx₀⟩ := hUne
  let φ := mChart I x₀
  have : Nonempty (U ∩ φ.source : Set M) :=
    ⟨⟨x₀, hx₀, by rw [extendTrans_source]; exact mem_chart_source H x₀⟩⟩
  exact le_subanalyticDim .subtypeVal (by simp : range (Subtype.val : ↥(U ∩ φ.source) → M) ⊆ U)
    (.of_continuous_injective_isOpenMap (φ.continuousOn.comp_continuous continuous_subtype_val
        fun v ↦ v.2.2) (fun a b h ↦ Subtype.ext (φ.injOn a.2.2 b.2.2 h)) fun W hW ↦ by
      simpa [image_image] using φ.isOpen_image_of_subset_source
        ((hU.inter φ.open_source).isOpenMap_subtype_val W hW) fun _ ⟨v, _, h⟩ ↦ h ▸ v.2.2)

/-- For `1 ≤ q`, `subanalyticDim s < q ↔ subanalyticDim s ≤ q - 1`. -/
theorem subanalyticDim_lt_natCast_iff_le_pred {s : Set M} {q : ℕ} (hq : 1 ≤ q) :
    subanalyticDim s < (q : WithBot ℕ∞) ↔ subanalyticDim s ≤ ((q - 1 : ℕ) : WithBot ℕ∞) :=
  ⟨fun hlt ↦ subanalyticDim_le_iff.2 fun _ ht hne _ _ hf ↦ by
    have := hne.to_subtype; exact_mod_cast Nat.le_sub_one_of_lt
      (by exact_mod_cast (le_subanalyticDim .subtypeVal (by simpa using ht) hf).trans_lt hlt),
   fun hle ↦ hle.trans_lt (by exact_mod_cast Nat.sub_lt hq zero_lt_one)⟩

/-- Countable locally closed union law for `Manifold.subanalyticDim`. -/
theorem subanalyticDim_iUnion_of_isLocallyClosed {ι : Sort*} [Countable ι] {u : ι → Set M}
    (hu : ∀ i, IsLocallyClosed (u i)) : subanalyticDim (⋃ i, u i) = ⨆ i, subanalyticDim (u i) := by
  refine le_antisymm (subanalyticDim_le_iff.2 fun t ht hne _ _ hf ↦ ?_)
    (iSup_le fun i ↦ subanalyticDim_mono (subset_iUnion u i))
  have := hne.to_subtype; have := hf.isOpen_range.baireSpace
  have := hf.toHomeomorph.symm.baireSpace
  have hex : ∃ i, (interior ((Subtype.val : t → M) ⁻¹' u i)).Nonempty := by
    by_contra! hemp
    obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen (fun _ ↦ isClosed_closure.isOpen_compl) fun i ↦
      interior_eq_empty_iff_dense_compl.1
        (((hu i).preimage continuous_subtype_val).isNowhereDense_iff.2 (hemp i))).nonempty
    obtain ⟨i, hxi⟩ := mem_iUnion.1 (ht x.2); exact mem_iInter.1 hx i (subset_closure hxi)
  obtain ⟨i, x, hx⟩ := hex; have : Nonempty (interior ((Subtype.val : t → M) ⁻¹' u i)) := ⟨⟨x, hx⟩⟩
  exact le_iSup_of_le i <| le_subanalyticDim (X := interior ((Subtype.val : t → M) ⁻¹' u i))
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) (fun _ ⟨y, h⟩ ↦ h ▸ interior_subset
      (s := (Subtype.val : t → M) ⁻¹' u i) y.2) (hf.comp isOpen_interior.isOpenEmbedding_subtypeVal)

/-- Countable set-indexed locally closed union law for `Manifold.subanalyticDim`. -/
theorem subanalyticDim_biUnion_of_isLocallyClosed {ι : Type*} {J : Set ι} (hJ : J.Countable)
    {u : ι → Set M} (hu : ∀ i ∈ J, IsLocallyClosed (u i)) :
    subanalyticDim (⋃ i ∈ J, u i) = ⨆ i ∈ J, subanalyticDim (u i) :=
  have := hJ.to_subtype
  by rw [biUnion_eq_iUnion, subanalyticDim_iUnion_of_isLocallyClosed (u := fun i : J ↦ u i.1)
    fun i ↦ hu i.1 i.2, iSup_subtype']
end Dimension

section SubanalyticSets
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
/-- Local subanalyticity of `s ⊆ M` at `x ∈ M`. -/
def SubanalyticAt (I : ModelWithCorners ℝ E H) (s : Set M) (x : M) : Prop :=
  ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ (m : ℕ) (A : Set (M × (Fin m → ℝ))),
    IsCompact (closure A) ∧ TauCeti.IsMSemianalytic (I.prod 𝓘(ℝ, Fin m → ℝ)) A ∧
    s ∩ U = Prod.fst '' A

/-- Defining formula for `Manifold.SubanalyticAt`. -/
theorem subanalyticAt_def {I : ModelWithCorners ℝ E H} {s : Set M} {x : M} :
    SubanalyticAt I s x ↔ ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ (m : ℕ) (A : Set (M × (Fin m → ℝ))),
      IsCompact (closure A) ∧ TauCeti.IsMSemianalytic (I.prod 𝓘(ℝ, Fin m → ℝ)) A ∧
      s ∩ U = Prod.fst '' A := by rfl

/-- Global subanalyticity of `s ⊆ M` with respect to `I`. -/
def IsSubanalytic (I : ModelWithCorners ℝ E H) (s : Set M) : Prop := ∀ x : M, SubanalyticAt I s x

/-- Defining formula for `Manifold.IsSubanalytic`. -/
theorem isSubanalytic_def {I : ModelWithCorners ℝ E H} {s : Set M} :
    IsSubanalytic I s ↔ ∀ x : M, SubanalyticAt I s x := by rfl

/-- Pointwise characterization of `Manifold.IsSubanalytic`. -/
theorem isSubanalytic_iff {I : ModelWithCorners ℝ E H} {s : Set M} :
    IsSubanalytic I s ↔ ∀ x : M, SubanalyticAt I s x := by rfl

/-- Global subanalyticity implies local subanalyticity at every point. -/
theorem IsSubanalytic.subanalyticAt {I : ModelWithCorners ℝ E H} {s : Set M}
    (hs : IsSubanalytic I s) (x : M) : SubanalyticAt I s x := hs x

/-- The empty subset is subanalytic at every point. -/
@[simp] theorem subanalyticAt_empty {I : ModelWithCorners ℝ E H} {x : M} :
    SubanalyticAt I (∅ : Set M) x :=
  ⟨univ, isOpen_univ, mem_univ x, 0, ∅, by simp, TauCeti.isMSemianalytic_empty, by simp⟩

/-- The empty subset is globally subanalytic. -/
@[simp] theorem isSubanalytic_empty (I : ModelWithCorners ℝ E H) : IsSubanalytic I (∅ : Set M) :=
  fun _ ↦ subanalyticAt_empty

private theorem isMSemianalytic_oph_image {E' H' M' : Type*} {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
    [T2Space M'] (φ : OpenPartialHomeomorph M M') {K S : Set M} (hK : IsCompact K)
    (hKsrc : K ⊆ φ.source) (hSK : S ⊆ K) (hS : TauCeti.IsMSemianalytic I S)
    (hcd : ∀ v ∈ φ.target, ContMDiffAt I' I ω φ.symm v) : TauCeti.IsMSemianalytic I' (φ '' S) :=
  TauCeti.isMSemianalytic_iff.2 fun v ↦ by
    by_cases hv : v ∈ φ.target
    · refine ((hS.mSemianalyticAt _).preimage (hcd v hv)).congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [φ.open_target.mem_nhds hv] with w hw
      exact ⟨fun h ↦ ⟨φ.symm w, h, φ.right_inv hw⟩,
        fun ⟨_, hy, h⟩ ↦ by rw [mem_preimage, ← h, φ.left_inv (hKsrc (hSK hy))]; exact hy⟩
    · refine TauCeti.mSemianalyticAt_empty.congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [(hK.image_of_continuousOn (φ.continuousOn.mono hKsrc)).isClosed.isOpen_compl
        |>.mem_nhds (fun ⟨_, hy, h⟩ ↦ hv (h ▸ φ.map_source (hKsrc hy)))] with _ hw
      exact ⟨False.elim, fun h ↦ hw (image_mono hSK h)⟩

private theorem contMDiffAt_extendTrans_symm (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [IsManifold I ω M] {N : ℕ} (Ψ : E ≃L[ℝ] (Fin N → ℝ)) (x : M) {w : Fin N → ℝ}
    (hw : w ∈ ((chartAt H x).extendTrans I Ψ.toHomeomorph).target) :
    ContMDiffAt 𝓘(ℝ, Fin N → ℝ) I ω ((chartAt H x).extendTrans I Ψ.toHomeomorph).symm w :=
  (((contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds <| by
    rw [extChartAt_target]; exact ⟨by simpa using hw, by rw [I.range_eq_univ]; trivial⟩)).comp w
    Ψ.symm.contDiff.contMDiff.contMDiffAt).congr_of_eventuallyEq (.of_forall fun _ ↦ by
      simp only [Function.comp_apply, extendTrans_symm_apply, extChartAt,
        OpenPartialHomeomorph.extend_coe_symm]; rfl)

private theorem exists_open_compact_mSemianalytic_chart_ball [FiniteDimensional ℝ E]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ω M] [T2Space M] {W : Set M}
    (hW : IsOpen W) {x : M} (hxW : x ∈ W) :
    ∃ V K : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ K ∧ IsCompact K ∧ K ⊆ W ∩ (mChart I x).source ∧
      TauCeti.IsMSemianalytic I V ∧ TauCeti.IsMSemianalytic I K := by
  let Ψ := modelLinearEquiv E; let φ := mChart I x
  have hxsrc : x ∈ φ.source := by rw [extendTrans_source]; exact mem_chart_source H x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hW) (φ x)
    ⟨φ.map_source hxsrc, by simpa [φ.left_inv hxsrc] using hxW⟩
  have hsub := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hCt := hsub.trans inter_subset_left
  have hmk {T} (hT : T ⊆ Metric.closedBall (φ x) (ε / 2)) (hTa : TauCeti.IsSemialgebraic T) :
      TauCeti.IsMSemianalytic I (φ.symm '' T) :=
    isMSemianalytic_oph_image (I := 𝓘(ℝ, _)) φ.symm (isCompact_closedBall _ _) hCt hT
      (TauCeti.isMSemianalytic_model_iff.2 hTa.isSemianalytic) fun z hz ↦
        (Ψ.contDiff.contMDiff.contMDiffAt.comp z (contMDiffAt_extChartAt' (x := x)
          (by simpa [φ, mChart, extendTrans_source] using hz))).congr_of_eventuallyEq
          (.of_forall fun _ ↦ by simp only [Function.comp_apply, φ, mChart,
            OpenPartialHomeomorph.symm_symm, extendTrans_apply, extChartAt]; rfl)
  exact ⟨φ.symm '' Metric.ball (φ x) (ε / 2), φ.symm '' Metric.closedBall (φ x) (ε / 2),
    φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (by simpa using Metric.ball_subset_closedBall.trans hCt),
    ⟨φ x, Metric.mem_ball_self (half_pos hε), φ.left_inv hxsrc⟩,
    image_mono Metric.ball_subset_closedBall,
    (isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hCt),
    fun _ ⟨_, hw, h⟩ ↦ h ▸ ⟨(hsub hw).2, φ.map_target (hCt hw)⟩,
    hmk Metric.ball_subset_closedBall (TauCeti.isSemialgebraic_ball _ _),
    hmk Subset.rfl (TauCeti.isSemialgebraic_closedBall _ _)⟩

private theorem liftFiber_props (I : ModelWithCorners ℝ E H) [I.Boundaryless] [T2Space M]
    {k m : ℕ} (h : k ≤ m) {A : Set (M × (Fin k → ℝ))} (hAc : IsCompact (closure A))
    (hAs : TauCeti.IsMSemianalytic (I.prod 𝓘(ℝ, Fin k → ℝ)) A) :
    ∃ B : Set (M × (Fin m → ℝ)), IsCompact (closure B) ∧
      TauCeti.IsMSemianalytic (I.prod 𝓘(ℝ, Fin m → ℝ)) B ∧ Prod.fst '' B = Prod.fst '' A := by
  let padL : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) :=
    .pi fun j ↦ if hj : (j : ℕ) < k then .proj (R := ℝ) ⟨j, hj⟩ else 0
  let L : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) := .pi fun i ↦ .proj (R := ℝ) (Fin.castLE h i)
  let B : Set (M × (Fin m → ℝ)) :=
    (fun p ↦ (p.1, L p.2)) ⁻¹' A ∩ ⋂ j : {j : Fin m // k ≤ (j : ℕ)}, {p | p.2 j.1 = 0}
  have heq : B = (fun q : M × (Fin k → ℝ) ↦ (q.1, padL q.2)) '' A := Set.ext fun p ↦
    ⟨fun ⟨hA, hZ⟩ ↦ ⟨(p.1, L p.2), hA, Prod.ext rfl <| funext fun j ↦ by
      by_cases hj : (j : ℕ) < k
      · simp [padL, L, hj]
      · simp [padL, hj, (mem_iInter.1 hZ ⟨j, Nat.le_of_not_lt hj⟩).symm]⟩,
     fun ⟨q, hqA, hqp⟩ ↦ hqp ▸ ⟨by
        have : L (padL q.2) = q.2 := funext fun i ↦ by simp [L, padL, i.isLt]
        simpa [this] using hqA, mem_iInter.2 fun j ↦ by simp [padL, Nat.not_lt.2 j.2]⟩⟩
  have hc : Continuous (fun q : M × (Fin k → ℝ) ↦ (q.1, padL q.2)) :=
    continuous_fst.prodMk (padL.continuous.comp continuous_snd)
  exact ⟨B, (hAc.image hc).of_isClosed_subset isClosed_closure
      (heq ▸ closure_minimal (image_mono subset_closure) (hAc.image hc).isClosed),
    (hAs.preimage (contMDiff_fst.prodMk (L.contDiff.comp_contMDiff contMDiff_snd))).inter
      (TauCeti.IsMSemianalytic.iInter fun j ↦ TauCeti.isMSemianalytic_iff.2 fun _ ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j.1).contDiff.comp_contMDiff
          contMDiff_snd).contMDiffAt.mSemianalyticAt_setOf_eq_zero),
    by rw [heq, ← image_comp]; rfl⟩

private lemma inter_subset_fst_image {M α : Type*} {s U V : Set M} {A : Set (M × α)}
    (hV : V ⊆ U) (hA : s ∩ U = Prod.fst '' A) : s ∩ V = Prod.fst '' (A ∩ (V ×ˢ univ)) :=
  Set.ext fun y ↦ ⟨fun ⟨hys, hyV⟩ ↦ let ⟨p, hp, hpy⟩ := (hA ▸ ⟨hys, hV hyV⟩ : y ∈ Prod.fst '' A)
    ⟨p, ⟨hp, hpy.symm ▸ hyV, trivial⟩, hpy⟩,
   fun ⟨p, ⟨hp, hpV, _⟩, hpy⟩ ↦ ⟨(hA.symm ▸ ⟨p, hp, hpy⟩ : y ∈ s ∩ U).1, hpy ▸ hpV⟩⟩

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ω M]
  [T2Space M]
/-- Local subanalyticity at `x` depends only on the set germ at `x`. -/
theorem SubanalyticAt.congr {s t : Set M} {x : M} (hs : SubanalyticAt I s x)
    (hst : s =ᶠ[𝓝 x] t) : SubanalyticAt I t x := by
  obtain ⟨U, hUo, hxU, m, A, hAc, hAs, hsU⟩ := hs
  obtain ⟨V, _, hVo, hxV, hVK, _, hKW, hVsa, _⟩ := exists_open_compact_mSemianalytic_chart_ball I
    (hUo.inter isOpen_interior) ⟨hxU, mem_interior_iff_mem_nhds.2 (eventuallyEqSet_iff.1 hst)⟩
  have hVW := (hVK.trans hKW).trans inter_subset_left
  exact ⟨V, hVo, hxV, m, A ∩ (V ×ˢ univ), hAc.of_isClosed_subset isClosed_closure
      (closure_mono inter_subset_left), hAs.inter (hVsa.prod TauCeti.isMSemianalytic_univ),
    (Set.ext fun _ ↦ and_congr_left fun h ↦ (interior_subset (hVW h).2).symm : t ∩ V = s ∩ V
      ).trans (inter_subset_fst_image (fun _ hy ↦ (hVW hy).1) hsU)⟩

/-- Binary union stability of `Manifold.SubanalyticAt`. -/
theorem SubanalyticAt.union {s₁ s₂ : Set M} {x : M} (hs₁ : SubanalyticAt I s₁ x)
    (hs₂ : SubanalyticAt I s₂ x) : SubanalyticAt I (s₁ ∪ s₂) x := by
  obtain ⟨U₁, hU₁o, hxU₁, m₁, A₁, hA₁c, hA₁s, h₁⟩ := hs₁
  obtain ⟨U₂, hU₂o, hxU₂, m₂, A₂, hA₂c, hA₂s, h₂⟩ := hs₂
  obtain ⟨V, _, hVo, hxV, hVK, _, hKW, hVsa, _⟩ :=
    exists_open_compact_mSemianalytic_chart_ball I (hU₁o.inter hU₂o) ⟨hxU₁, hxU₂⟩
  have hVU := (hVK.trans hKW).trans inter_subset_left
  obtain ⟨B₁, hc₁, hs₁', hp₁⟩ := liftFiber_props I (Nat.le_max_left m₁ m₂)
    (hA₁c.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left))
    (hA₁s.inter (hVsa.prod TauCeti.isMSemianalytic_univ))
  obtain ⟨B₂, hc₂, hs₂', hp₂⟩ := liftFiber_props I (Nat.le_max_right m₁ m₂)
    (hA₂c.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left))
    (hA₂s.inter (hVsa.prod TauCeti.isMSemianalytic_univ))
  exact ⟨V, hVo, hxV, max m₁ m₂, B₁ ∪ B₂, by rw [closure_union]; exact hc₁.union hc₂,
    hs₁'.union hs₂', by rw [image_union, hp₁, hp₂, union_inter_distrib_right,
      inter_subset_fst_image (hVU.trans inter_subset_left) h₁,
      inter_subset_fst_image (hVU.trans inter_subset_right) h₂]⟩

/-- Binary union stability of `Manifold.IsSubanalytic`. -/
theorem IsSubanalytic.union {s₁ s₂ : Set M} (hs₁ : IsSubanalytic I s₁)
    (hs₂ : IsSubanalytic I s₂) : IsSubanalytic I (s₁ ∪ s₂) := fun x ↦ (hs₁ x).union (hs₂ x)

/-- Finite set-indexed union stability of `Manifold.IsSubanalytic`. -/
theorem IsSubanalytic.biUnion {ι : Type*} {J : Set ι} (hJ : J.Finite) {f : ι → Set M}
    (hf : ∀ i ∈ J, IsSubanalytic I (f i)) : IsSubanalytic I (⋃ i ∈ J, f i) := by
  classical
  have : ∀ F : Finset ι, (∀ i ∈ F, IsSubanalytic I (f i)) → IsSubanalytic I (⋃ i ∈ F, f i) :=
    fun F ↦ Finset.induction_on F (fun _ ↦ by simp [isSubanalytic_empty]) fun a F _ ih hF ↦ by
      rw [Finset.set_biUnion_insert]
      exact (hF a (by simp)).union (ih fun i hi ↦ hF i (by simp [hi]))
  simpa using this hJ.toFinset fun i hi ↦ hf i (hJ.mem_toFinset.1 hi)

/-- Any locally finite union of subanalytic subsets is subanalytic. -/
theorem isSubanalytic_iUnion_of_locallyFinite {ι : Type*} {f : ι → Set M} (hfin : LocallyFinite f)
    (hf : ∀ i, IsSubanalytic I (f i)) : IsSubanalytic I (⋃ i, f i) := fun x ↦ by
  obtain ⟨W, hW_nhds, hJ⟩ := hfin x
  refine ((IsSubanalytic.biUnion hJ fun i _ ↦ hf i) x).congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hW_nhds] with y hyW; simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨i, _, hyi⟩ ↦ ⟨i, hyi⟩, fun ⟨i, hyi⟩ ↦ ⟨i, ⟨y, hyi, hyW⟩, hyi⟩⟩

/-- Any finite indexed union of subanalytic subsets is subanalytic. -/
theorem IsSubanalytic.iUnion {ι : Type*} [Finite ι] {f : ι → Set M}
    (hf : ∀ i, IsSubanalytic I (f i)) : IsSubanalytic I (⋃ i, f i) :=
  isSubanalytic_iUnion_of_locallyFinite (locallyFinite_of_finite f) hf

/-- Every manifold semianalytic subset is subanalytic. -/
theorem isSubanalytic_of_isMSemianalytic {s : Set M} (hs : TauCeti.IsMSemianalytic I s) :
    IsSubanalytic I s := fun x ↦ by
  obtain ⟨V, K, hVo, hxV, hVK, hKc, _, hVsa, _⟩ :=
    exists_open_compact_mSemianalytic_chart_ball I isOpen_univ (mem_univ x)
  exact ⟨V, hVo, hxV, 0, (s ∩ V) ×ˢ univ, (hKc.prod isCompact_univ).of_isClosed_subset
    isClosed_closure (closure_minimal (prod_mono (inter_subset_right.trans hVK) Subset.rfl)
      (hKc.prod isCompact_univ).isClosed),
    (hs.inter hVsa).prod TauCeti.isMSemianalytic_univ, by ext; simp⟩
end SubanalyticSets

section ZeroSetAndExhaustion
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
/-- Zero locus of a non-zero real-analytic map on preconnected `M` has `subanalyticDim < q`. -/
theorem isMSemianalytic_and_subanalyticDim_zeroSet_lt {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [IsManifold I ω M] [PreconnectedSpace M] {𝕂 : Type*} [RCLike 𝕂] {f : M → 𝕂}
    (hf : ContMDiff I 𝓘(ℝ, 𝕂) ω f) (hne : ∃ x₀, f x₀ ≠ 0) :
    TauCeti.IsMSemianalytic I (f ⁻¹' {0}) ∧
      subanalyticDim (f ⁻¹' {0}) < (Module.finrank ℝ E : WithBot ℕ∞) := by
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ω
      (fun x ↦ RCLike.re (f x) * RCLike.re (f x) + RCLike.im (f x) * RCLike.im (f x)) :=
    ((contDiff_fst.mul contDiff_fst).add (contDiff_snd.mul contDiff_snd)).comp_contMDiff
      ((RCLike.reCLM.contDiff.comp_contMDiff hf).prodMk_space
        (RCLike.imCLM.contDiff.comp_contMDiff hf))
  refine ⟨(Set.ext fun x ↦ by simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]; rw [←
      RCLike.normSq_apply (f x), map_eq_zero] :
      f ⁻¹' {0} = {x | RCLike.re (f x) * RCLike.re (f x) + RCLike.im (f x) * RCLike.im (f x) = 0}
    ) ▸ TauCeti.isMSemianalytic_iff.2 fun _ ↦ hg.contMDiffAt.mSemianalyticAt_setOf_eq_zero, ?_⟩
  have hlt (t) (ht : t ⊆ f ⁻¹' {0}) (hne_t : t.Nonempty) (d : ℕ) (h : t → (Fin d → ℝ))
      (hh : IsOpenEmbedding h) : d < Module.finrank ℝ E := by
    obtain ⟨y₀, hy₀⟩ := hne_t; have : Nonempty t := ⟨⟨y₀, hy₀⟩⟩
    refine lt_of_le_of_ne (by exact_mod_cast (le_subanalyticDim .subtypeVal
      (by simpa using ht) hh).trans (subanalyticDim_le_finrank I _)) fun hdq ↦ ?_
    let φ := mChart I y₀; let Ut : Set t := Subtype.val ⁻¹' φ.source
    have hy₀_Ut : (⟨y₀, hy₀⟩ : t) ∈ Ut := by
      rw [mem_preimage, extendTrans_source]; exact mem_chart_source H y₀
    let hh₁ := hh.comp (φ.open_source.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
    have hφy₀_int : φ y₀ ∈ interior (range fun u : Ut ↦ φ u.1.1) := by
      have h1 := ((hh₁.toHomeomorph.symm.trans
        (isEmbedding_oph_restrict φ t).toHomeomorph).coe_apply_mem_interior_iff
        (E := Fin d → ℝ) (F := Fin (Module.finrank ℝ E) → ℝ) (by simpa using hdq)
        (hh₁.toHomeomorph ⟨⟨y₀, hy₀⟩, hy₀_Ut⟩)).2
        (by rw [hh₁.isOpen_range.interior_eq]; exact mem_range_self _)
      rwa [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at h1
    have hfev : f =ᶠ[𝓝 y₀] (fun _ ↦ (0 : 𝕂)) := by
      filter_upwards [φ.open_source.mem_nhds hy₀_Ut, (φ.continuousAt hy₀_Ut).preimage_mem_nhds
        (isOpen_interior.mem_nhds hφy₀_int)] with z h1 h2
      obtain ⟨u, hu⟩ := interior_subset h2; exact ht ((φ.injOn u.2 h1 hu) ▸ u.1.2)
    obtain ⟨x₀, hx₀⟩ := hne; exact hx₀ (congrFun (hf.eq_of_eventuallyEq contMDiff_const hfev) x₀)
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hq0 | hq_pos
  · exact (le_bot_iff.1 (subanalyticDim_le_iff.2 fun t ht htne d h hh ↦
      absurd (hq0 ▸ hlt t ht htne d h hh) (Nat.not_lt_zero d))).trans_lt
      (by rw [hq0]; exact WithBot.bot_lt_coe 0)
  · exact (subanalyticDim_lt_natCast_iff_le_pred hq_pos).2 (subanalyticDim_le_iff.2 fun t ht htne
      d h hh ↦ by exact_mod_cast Nat.le_sub_one_of_lt (hlt t ht htne d h hh))

/-- Positive-dimension bound from `Manifold.isMSemianalytic_and_subanalyticDim_zeroSet_lt`. -/
theorem subanalyticDim_zeroSet_le_pred {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [IsManifold I ω M] [PreconnectedSpace M] {𝕂 : Type*} [RCLike 𝕂] (hq : 1 ≤ Module.finrank ℝ E)
    {f : M → 𝕂} (hf : ContMDiff I 𝓘(ℝ, 𝕂) ω f) (hne : ∃ x₀, f x₀ ≠ 0) :
    subanalyticDim (f ⁻¹' {0}) ≤ ((Module.finrank ℝ E - 1 : ℕ) : WithBot ℕ∞) :=
  (subanalyticDim_lt_natCast_iff_le_pred hq).1
    (isMSemianalytic_and_subanalyticDim_zeroSet_lt hf hne).2

private theorem exists_countable_chart_seq (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [IsManifold I ω M] [SecondCountableTopology M] [T2Space M] [Nonempty M] :
    ∃ (g : ℕ → M) (K : ℕ → Set M), (⋃ n, K n) = univ ∧ ∀ n, IsCompact (K n) ∧
      K n ⊆ (mChart I (g n)).source ∧ TauCeti.IsMSemianalytic I (K n) := by
  choose _ Kpt hVo hxV hVK hKc hKsrc _ hKsa using
    fun x : M ↦ exists_open_compact_mSemianalytic_chart_ball I isOpen_univ (mem_univ x)
  obtain ⟨s, hsc, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (fun x ↦ Filter.mem_of_superset ((hVo x).mem_nhds (hxV x)) (hVK x))
  obtain ⟨g, rfl⟩ := hsc.exists_eq_range <| nonempty_iff_ne_empty.2 fun (hs0 : s = ∅) ↦
    (Set.univ_nonempty : (univ : Set M).Nonempty).ne_empty (by simpa [hs0] using hcov.symm)
  exact ⟨g, fun n ↦ Kpt (g n), by simpa [biUnion_range] using hcov,
    fun n ↦ ⟨hKc (g n), (hKsrc (g n)).trans inter_subset_right, hKsa (g n)⟩⟩

/-- Second-countable real-analytic manifolds have countable compact semianalytic covers. -/
theorem exists_countable_compact_isMSemianalytic_cover (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [IsManifold I ω M] [SecondCountableTopology M] [T2Space M] :
    ∃ K : ℕ → Set M,
      (⋃ n, K n) = univ ∧ ∀ n, IsCompact (K n) ∧ TauCeti.IsMSemianalytic I (K n) := by
  by_cases hM : Nonempty M
  · obtain ⟨_, K, hcov, hK⟩ := exists_countable_chart_seq I (M := M)
    exact ⟨K, hcov, fun n ↦ ⟨(hK n).1, (hK n).2.2⟩⟩
  · have := not_nonempty_iff.1 hM
    exact ⟨fun _ ↦ ∅, eq_univ_of_forall isEmptyElim,
      fun _ ↦ ⟨isCompact_empty, TauCeti.isMSemianalytic_empty⟩⟩
end ZeroSetAndExhaustion

section FiberAndNullity
open Real (OMinimalStructure)
open Real.OMinimalStructure (CellType splitLeft splitRight splitLeft_append splitRight_append)
private abbrev Ran := Real.restrictedAnalyticOMinimalStructure

private noncomputable def appendCLE {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {p n : ℕ} (Ψ₁ : E₁ ≃L[ℝ] (Fin p → ℝ)) (Ψ₂ : E₂ ≃L[ℝ] (Fin n → ℝ)) :
    (E₁ × E₂) ≃L[ℝ] (Fin (p + n) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun uv ↦ Fin.append (Ψ₁ uv.1) (Ψ₂ uv.2)
      invFun := fun z ↦ (Ψ₁.symm (splitLeft z), Ψ₂.symm (splitRight z))
      map_add' := fun _ _ ↦ by ext j; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp
      map_smul' := fun _ _ ↦ by ext j; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }

private noncomputable abbrev prodMChart {E₁ H₁ M₁ E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
    (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless] [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
    (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    (x₁ : M₁) (x₂ : M₂) :=
  (chartAt (ModelProd H₁ H₂) (x₁, x₂)).extendTrans (I₁.prod I₂)
    (appendCLE (modelLinearEquiv E₁) (modelLinearEquiv E₂)).toHomeomorph

private lemma lipschitzWith_comp_coord {M N : ℕ} (f : Fin M → Fin N) :
    LipschitzWith 1 (fun z : Fin N → ℝ ↦ fun i ↦ z (f i)) := .of_dist_le_mul fun x y ↦ by
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]; exact (pi_norm_le_iff_of_nonneg
    (norm_nonneg (x - y))).2 fun i ↦ by simpa [Pi.sub_apply] using norm_le_pi_norm (x - y) (f i)

private theorem isDefinable_restrictedAnalytic_of_isSemianalytic {N : ℕ} {A : Set (Fin N → ℝ)}
    (hAc : IsCompact (closure A)) (hAs : TauCeti.IsSemianalytic A) : Ran.IsDefinable A := by
  have hloc (x : Fin N → ℝ) : ∃ δ > (0 : ℝ),
      Ran.IsDefinable (A ∩ Real.compactBox (fun i ↦ x i - δ) (fun i ↦ x i + δ)) := by
    obtain ⟨W, hW, t, ht_bool, hAt⟩ := TauCeti.semianalyticAt_def.1 (hAs.semianalyticAt x)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
    let a : Fin N → ℝ := fun i ↦ x i - ε / 2; let b : Fin N → ℝ := fun i ↦ x i + ε / 2
    have hBoxB : Real.compactBox a b ⊆ Metric.ball x ε := fun y hy ↦ Metric.mem_ball.2 <|
      ((dist_pi_le_iff (half_pos hε).le).2 fun i ↦ by
        obtain ⟨h1, h2⟩ := mem_Icc.1 ((Real.compactBox_def a b ▸ hy) i trivial)
        dsimp only [a, b] at h1 h2; rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
      ).trans_lt (half_lt_self hε)
    have hBD : Ran.IsDefinable (Real.compactBox a b) :=
      Real.compactBox_def a b ▸ Ran.isDefinable_pi_Icc a b
    have hAlg : IsSetAlgebra {s | Ran.IsDefinable (s ∩ Real.compactBox a b)} :=
      ⟨show Ran.IsDefinable (∅ ∩ Real.compactBox a b) by
         simpa only [empty_inter] using OMinimalStructure.IsDefinable.empty Ran N,
       fun _ hs ↦ (hBD.sdiff hs).of_eq (by ext; simp; tauto),
       fun _ _ h₁ h₂ ↦ show Ran.IsDefinable ((_ ∪ _) ∩ Real.compactBox a b) from
         (h₁.union h₂).of_eq (union_inter_distrib_right _ _ _).symm⟩
    have hAB := congrArg (· ∩ Metric.ball x ε) hAt
    rw [inter_assoc, inter_assoc, inter_eq_self_of_subset_right hball] at hAB
    exact ⟨ε / 2, half_pos hε, (TauCeti.setOf_isAnalyticBooleanCombination_subset hAlg (fun _ hg ↦
      (OMinimalStructure.IsDefinable.lt_fun (.const hBD 0)
        (Real.isDefinableFun_compactBox_restrictedAnalytic_of_analyticOnNhd
          (fun _ ↦ by dsimp only [a, b]; linarith [half_pos hε])
          Metric.isOpen_ball hBoxB hg)).of_eq (by ext; simp [and_comm]))
      (ht_bool.mono hball)).of_eq
      (by rw [← inter_eq_self_of_subset_right hBoxB, ← inter_assoc, ← hAB, inter_assoc])⟩
  choose δ hδ hBox_def using hloc
  obtain ⟨F, hcov⟩ := hAc.elim_finite_subcover
    (fun x : Fin N → ℝ ↦ Set.pi univ fun i ↦ Ioo (x i - δ x) (x i + δ x))
    (fun _ ↦ isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
    (fun x _ ↦ mem_iUnion.2 ⟨x, fun _ _ ↦ ⟨sub_lt_self _ (hδ x), lt_add_of_pos_right _ (hδ x)⟩⟩)
  exact (Set.ext fun y ↦ ⟨fun hyA ↦ let ⟨x, hxF, hyO⟩ := mem_iUnion₂.1 (hcov (subset_closure hyA))
      mem_biUnion hxF ⟨hyA, Real.compactBox_def _ _ ▸ fun i hi ↦ Ioo_subset_Icc_self (hyO i hi)⟩,
    fun h ↦ (mem_iUnion₂.1 h).choose_spec.2.1⟩ :
      A = ⋃ x ∈ F, A ∩ Real.compactBox (fun i ↦ x i - δ x) (fun i ↦ x i + δ x)) ▸
    OMinimalStructure.IsDefinable.biUnion_finset F fun x _ ↦ hBox_def x

private theorem isDefinable_prod_mChart_image {E₁ H₁ M₁ E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
    (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless] [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ ω M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless] [TopologicalSpace M₂]
    [ChartedSpace H₂ M₂] [IsManifold I₂ ω M₂] (x₁ : M₁) (x₂ : M₂) {K S : Set (M₁ × M₂)}
    (hK : IsCompact K) (hKsrc : K ⊆ (mChart I₁ x₁).source ×ˢ (mChart I₂ x₂).source) (hSK : S ⊆ K)
    (hS : TauCeti.IsMSemianalytic (I₁.prod I₂) S) :
    K ⊆ (prodMChart I₁ I₂ x₁ x₂).source ∧
      (∀ p, prodMChart I₁ I₂ x₁ x₂ p = Fin.append (mChart I₁ x₁ p.1) (mChart I₂ x₂ p.2)) ∧
      Ran.IsDefinable (prodMChart I₁ I₂ x₁ x₂ '' S) := by
  let φ := prodMChart I₁ I₂ x₁ x₂
  have hsrc : K ⊆ φ.source := fun p hp ↦ by
    rw [extendTrans_source]
    exact ⟨by simpa [mChart, extendTrans_source] using (hKsrc hp).1,
      by simpa [mChart, extendTrans_source] using (hKsrc hp).2⟩
  have hφK := hK.image_of_continuousOn (φ.continuousOn.mono hsrc)
  exact ⟨hsrc, fun _ ↦ by simp only [prodMChart, mChart, extendTrans_apply]; rfl,
    isDefinable_restrictedAnalytic_of_isSemianalytic
      (hφK.of_isClosed_subset isClosed_closure (closure_minimal (image_mono hSK) hφK.isClosed))
      (TauCeti.isMSemianalytic_model_iff.1 (isMSemianalytic_oph_image (I := I₁.prod I₂)
        (I' := 𝓘(ℝ, _)) φ hK hsrc hSK hS fun _ hv ↦ contMDiffAt_extendTrans_symm (I₁.prod I₂)
          (appendCLE (modelLinearEquiv E₁) (modelLinearEquiv E₂)) (x₁, x₂) hv))⟩

private theorem smoothCell_geom {D : OMinimalStructure} {N : ℕ} {τ : CellType N}
    {C : Set (Fin N → ℝ)} (hC : D.IsSmoothCell 1 τ C) :
    IsLocallyClosed C ∧ subanalyticDim C = (τ.dim : WithBot ℕ∞) ∧ dimH C = (τ.dim : ℝ≥0∞) := by
  obtain ⟨hWo, Ψ, _, hΨ_cd, hΨ_in, hΨ_inv⟩ := hC.exists_param; let W := τ.openProj '' C
  let e : C ≃ₜ W :=
    { toFun := fun z ↦ ⟨τ.openProj z.1, mem_image_of_mem _ z.2⟩
      invFun := fun u ↦ ⟨Ψ u.1, (hΨ_in u.1 u.2).1⟩
      left_inv := fun z ↦ Subtype.ext (hΨ_inv z.1 z.2)
      right_inv := fun u ↦ Subtype.ext (hΨ_in u.1 u.2).2
      continuous_toFun := (τ.continuous_openProj.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hΨ_cd.continuousOn.comp_continuous
        continuous_subtype_val fun u ↦ u.2).subtype_mk _ }
  have hWd : dimH W = (τ.dim : ℝ≥0∞) := by
    simpa [Module.finrank_fin_fun] using Real.dimH_of_nonempty_interior
      (E := Fin τ.dim → ℝ) (s := W) (by rw [hWo.interior_eq]; exact hC.nonempty.image _)
  have hΨW : Ψ '' W = C := Set.ext fun z ↦
    ⟨fun ⟨u, huW, h⟩ ↦ h ▸ (hΨ_in u huW).1, fun hz ↦ ⟨τ.openProj z, ⟨z, hz, rfl⟩, hΨ_inv z hz⟩⟩
  exact ⟨Real.IsProjOpenCompact.isLocallyClosed_of_isSmoothCell hC,
    subanalyticDim_eq_of_isOpenEmbedding hC.nonempty
      (hWo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding),
    le_antisymm (hΨW ▸ hWd ▸ (hΨ_cd.differentiableOn (by simp)).dimH_image_le)
      (hWd ▸ (lipschitzWith_comp_coord τ.coordIdx).dimH_image_le C)⟩

private theorem smoothCell_splitLeft {D : OMinimalStructure} {p : ℕ} :
    ∀ {n : ℕ} {τ : CellType (p + n)} {C : Set (Fin (p + n) → ℝ)}, D.IsSmoothCell 1 τ C →
      D.IsSmoothCell 1 (CellType.leftPrefix (p := p) (n := n) τ) (splitLeft '' C)
  | 0, _, _, hC => hC.of_eq (by
      rw [show splitLeft (p := p) (n := 0) = id from by ext; rfl, image_id])
  | n + 1, _, _, hC => by
    have hsp : ∀ z : Fin (p + (n + 1)) → ℝ, splitLeft (p := p) (n := n + 1) z =
        splitLeft (p := p) (n := n) (Fin.init (n := p + n) z) := fun _ ↦ funext fun _ ↦ rfl
    have go {τ' : CellType (p + n)} {B : Set (Fin (p + n) → ℝ)} {C' : Set (Fin (p + n + 1) → ℝ)}
        (hB : D.IsSmoothCell 1 τ' B) (h1 : ∀ z ∈ C', Fin.init z ∈ B)
        (h2 : ∀ x ∈ B, ∃ t, Fin.snoc x t ∈ C') : D.IsSmoothCell 1
          (CellType.leftPrefix (p := p) (n := n) τ') (splitLeft (p := p) (n := n + 1) '' C') :=
      (smoothCell_splitLeft hB).of_eq <| Set.ext fun w ↦
        ⟨fun ⟨x, hxB, hw⟩ ↦ let ⟨t, ht⟩ := h2 x hxB
          ⟨Fin.snoc x t, ht, by rw [hsp, Fin.init_snoc, hw]⟩,
         fun ⟨z, hz, hw⟩ ↦ hw ▸ hsp z ▸ ⟨Fin.init z, h1 z hz, rfl⟩⟩
    cases hC with
    | @graph _ _ _ f hB _ => exact go hB (fun _ h ↦ h.1) fun x hx ↦ ⟨f x, by simp [hx]⟩
    | @bandOpen _ _ _ hB => exact go hB (fun _ h ↦ h) fun x hx ↦ ⟨0, by simp [hx]⟩
    | @bandLower _ _ _ f hB _ => exact go hB (fun _ h ↦ h.1) fun x hx ↦ ⟨f x + 1, by simp [hx]⟩
    | @bandUpper _ _ _ g hB _ => exact go hB (fun _ h ↦ h.1) fun x hx ↦ ⟨g x - 1, by simp [hx]⟩
    | @bandBounded _ _ _ f g hB _ _ hfg => exact go hB (fun _ h ↦ h.1) fun x hx ↦
        ⟨(f x + g x) / 2, by
          have h1 : Fin.init (Fin.snoc (α := fun _ ↦ ℝ) x ((f x + g x) / 2)) = x :=
            Fin.init_snoc _ _
          have h2 : Fin.snoc (α := fun _ ↦ ℝ) x ((f x + g x) / 2) (Fin.last (p.add n)) =
              (f x + g x) / 2 := Fin.snoc_last _ _
          refine ⟨h1.symm ▸ hx, ?_, ?_⟩ <;> rw [h1, h2] <;> linarith [hfg x hx]⟩

private theorem definable_cells_and_dim {N : ℕ} {A : Set (Fin N → ℝ)} (hA : Ran.IsDefinable A) :
    (∃ 𝒞 : Finset (Set (Fin N → ℝ)), A = ⋃ C ∈ 𝒞, C ∧
      ∀ C ∈ 𝒞, ∃ τ : CellType N, Ran.IsSmoothCell 1 τ C) ∧
    (∀ d : ℕ, subanalyticDim A ≤ (d : WithBot ℕ∞) ↔ dimH A ≤ (d : ℝ≥0∞)) := by
  classical
  obtain ⟨𝒟, ⟨hcells, _, hcov⟩, hcompat⟩ :=
    OMinimalStructure.exists_cellPartition_smooth (D := Ran) (k := 1) (by omega) {A}
      (fun _ h ↦ (Finset.mem_singleton.1 h) ▸ hA)
  let 𝒞 := 𝒟.filter (· ⊆ A)
  have hA_eq : A = ⋃ C ∈ 𝒞, C := Set.ext fun z ↦ by
    simp only [𝒞, Finset.mem_filter, mem_iUnion, exists_prop]
    exact ⟨fun hzA ↦ let ⟨C, hC𝒟, hzC⟩ := mem_iUnion₂.1 (hcov.symm ▸ mem_univ z)
      (hcompat C hC𝒟 A (Finset.mem_singleton_self A)).elim (fun hCA ↦ ⟨C, ⟨hC𝒟, hCA⟩, hzC⟩)
      fun hd ↦ absurd hzA (Set.disjoint_left.1 hd hzC), fun ⟨_, ⟨_, hCA⟩, hzC⟩ ↦ hCA hzC⟩
  have h𝒞 : ∀ C ∈ 𝒞, ∃ τ, Ran.IsSmoothCell 1 τ C := fun C hC ↦ hcells C (Finset.mem_filter.1 hC).1
  refine ⟨⟨𝒞, hA_eq, h𝒞⟩, fun d ↦ ?_⟩
  rw [show A = ⋃ C : 𝒞, C.1 by rw [hA_eq]; ext; simp, subanalyticDim_iUnion_of_isLocallyClosed
      (fun C : 𝒞 ↦ (smoothCell_geom (h𝒞 C.1 C.2).choose_spec).1),
    dimH_iUnion, iSup_le_iff, iSup_le_iff]
  refine forall_congr' fun C ↦ ?_
  obtain ⟨_, hsd, hhd⟩ := smoothCell_geom (h𝒞 C.1 C.2).choose_spec
  rw [hsd, hhd]; exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

private theorem subanalyticDim_le_of_countable_definable_cover {Z ι : Type*} [TopologicalSpace Z]
    [Countable ι] {N : ℕ} (φ : ι → OpenPartialHomeomorph Z (Fin N → ℝ)) {S : Set Z}
    {F : ι → Set Z} (hcov : S = ⋃ i, F i) (hFsrc : ∀ i, F i ⊆ (φ i).source)
    (hDef : ∀ i, Ran.IsDefinable (φ i '' F i)) {B : WithBot ℕ∞}
    (hdim : ∀ i, subanalyticDim (φ i '' F i) ≤ B) : subanalyticDim S ≤ B := by
  classical
  have hG (i : ι) : ∃ G : Finset (Set Z), F i = ⋃ C ∈ G, C ∧
      ∀ C ∈ G, IsLocallyClosed C ∧ subanalyticDim C ≤ B := by
    obtain ⟨⟨𝒞, h_eq, h𝒞⟩, _⟩ := definable_cells_and_dim (hDef i)
    have h1 : (φ i).symm '' ((φ i) '' F i) = F i :=
      (φ i).toPartialEquiv.symm_image_image_of_subset_source (hFsrc i)
    refine ⟨𝒞.image ((φ i).symm '' ·), by rw [← h1, h_eq, image_iUnion₂]; simp, fun D' hD' ↦ ?_⟩
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hD'
    have hCS : C ⊆ φ i '' F i := fun _ hz ↦ h_eq ▸ mem_biUnion hC hz
    exact ⟨isLocallyClosed_oph_symm_image (φ i) (hCS.trans ((image_mono (hFsrc i)).trans
        (φ i).mapsTo.image_subset)) (smoothCell_geom (h𝒞 C hC).choose_spec).1,
      (subanalyticDim_mono (h1 ▸ image_mono hCS)).trans
        ((subanalyticDim_oph_image (φ i) (hFsrc i)).symm.trans_le (hdim i))⟩
  choose G hG_eq hG_lc using hG
  rw [show S = ⋃ q : Σ i : ι, G i, q.2.1 by
      rw [hcov]; ext; simp only [mem_iUnion]
      exact ⟨fun ⟨i, hz⟩ ↦ let ⟨C, hC, hzC⟩ := mem_iUnion₂.1 (hG_eq i ▸ hz); ⟨⟨i, ⟨C, hC⟩⟩, hzC⟩,
        fun ⟨⟨i, C⟩, hzC⟩ ↦ ⟨i, (hG_eq i).symm ▸ mem_biUnion C.2 hzC⟩⟩,
    subanalyticDim_iUnion_of_isLocallyClosed (u := fun q : Σ i : ι, G i ↦ q.2.1)
      fun q ↦ (hG_lc q.1 q.2.1 q.2.2).1]
  exact iSup_le fun q ↦ (hG_lc q.1 q.2.1 q.2.2).2

section ProdBounds
variable {E_X H_X X E_Y H_Y Y : Type*} [NormedAddCommGroup E_X] [NormedSpace ℝ E_X]
  [FiniteDimensional ℝ E_X] [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X}
  [I_X.Boundaryless] [TopologicalSpace X] [ChartedSpace H_X X] [IsManifold I_X ω X] [T2Space X]
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y] [TopologicalSpace H_Y]
  {I_Y : ModelWithCorners ℝ E_Y H_Y} [I_Y.Boundaryless] [TopologicalSpace Y]
  [ChartedSpace H_Y Y] [IsManifold I_Y ω Y]
omit [T2Space X] in
private theorem isSubanalytic_snd_of_compact_chart [T2Space Y] {E_tilde : Set (X × Y)}
    (hEsa : TauCeti.IsMSemianalytic (I_X.prod I_Y) E_tilde) {x₀ : X} {K : Set X}
    (hKc : IsCompact K) (hKsrc : K ⊆ (mChart I_X x₀).source)
    (hKsa : TauCeti.IsMSemianalytic I_X K) :
    IsSubanalytic I_Y (Prod.snd '' (E_tilde ∩ (K ×ˢ univ))) := fun y₀ ↦ by
  let φ := mChart I_X x₀
  obtain ⟨U, MY, hUo, hyU, hUM, hMYc, _, hUsa, _⟩ :=
    exists_open_compact_mSemianalytic_chart_ball I_Y isOpen_univ (mem_univ y₀)
  let ψ : OpenPartialHomeomorph (X × Y) (Y × (Fin (Module.finrank ℝ E_X) → ℝ)) :=
    (φ.prod (.refl Y)).trans (Homeomorph.prodComm _ Y).toOpenPartialHomeomorph
  have hψ : ∀ x y, ψ (x, y) = (y, φ x) := fun _ _ ↦ rfl
  have hKM : K ×ˢ MY ⊆ ψ.source := fun _ hp ↦ ⟨⟨hKsrc hp.1, trivial⟩, trivial⟩
  have hQ := (hKc.prod hMYc).image_of_continuousOn (ψ.continuousOn.mono hKM)
  refine ⟨U, hUo, hyU, Module.finrank ℝ E_X, ψ '' (E_tilde ∩ (K ×ˢ U)),
    hQ.of_isClosed_subset isClosed_closure (closure_minimal
      (image_mono (inter_subset_right.trans (prod_mono Subset.rfl hUM))) hQ.isClosed),
    isMSemianalytic_oph_image (I := I_X.prod I_Y) (I' := I_Y.prod 𝓘(ℝ, _)) ψ (hKc.prod hMYc) hKM
      (inter_subset_right.trans (prod_mono Subset.rfl hUM)) (hEsa.inter (hKsa.prod hUsa))
      (fun ⟨y, w⟩ hw ↦ ((contMDiffAt_extendTrans_symm I_X (modelLinearEquiv E_X) x₀
        hw.2.1).comp (y, w) contMDiffAt_snd).prodMk contMDiffAt_fst), ?_⟩
  ext y; simp only [mem_inter_iff, mem_image, mem_prod, mem_univ, and_true, Prod.exists, hψ]
  exact ⟨fun ⟨⟨x, _, ⟨hE, hxK⟩, rfl⟩, hy⟩ ↦ ⟨y, φ x, ⟨x, y, ⟨hE, hxK, hy⟩, rfl⟩, rfl⟩,
    fun ⟨_, _, ⟨x, _, ⟨hE, hxK, hy⟩, h1⟩, h2⟩ ↦ by
      obtain ⟨rfl, _⟩ := Prod.mk.inj h1; subst h2; exact ⟨⟨x, _, ⟨hE, hxK⟩, rfl⟩, hy⟩⟩

/-- Fiber-dimension bound and second-projection subanalyticity on real-analytic manifolds. -/
theorem subanalyticDim_prod_and_isSubanalytic_snd [SecondCountableTopology Y] [T2Space Y]
    {P : Set X} (hPc : IsCompact (closure P)) {p : ℕ}
    (hPdim : subanalyticDim P ≤ (p : WithBot ℕ∞)) {E_tilde : Set (X × Y)}
    (hE_sub : E_tilde ⊆ P ×ˢ univ) (hEsa : TauCeti.IsMSemianalytic (I_X.prod I_Y) E_tilde) {k : ℕ}
    (hfiber : ∀ x ∈ P, subanalyticDim {y : Y | (x, y) ∈ E_tilde} ≤ (k : WithBot ℕ∞)) :
    subanalyticDim E_tilde ≤ ((p + k : ℕ) : WithBot ℕ∞) ∧
      IsSubanalytic I_Y (Prod.snd '' E_tilde) ∧
      subanalyticDim (Prod.snd '' E_tilde) ≤ subanalyticDim E_tilde := by
  choose VX KX hVXo hxVX hVXKX hKXc hKXsrc _ hKXsa using
    fun x : X ↦ exists_open_compact_mSemianalytic_chart_ball I_X isOpen_univ (mem_univ x)
  obtain ⟨FX, hFXcov⟩ := hPc.elim_finite_subcover VX hVXo (fun x _ ↦ mem_iUnion.2 ⟨x, hxVX x⟩)
  have hPcov : P ⊆ ⋃ x ∈ FX, KX x := fun z hz ↦
    let ⟨x, hxFX, hzV⟩ := mem_iUnion₂.1 (hFXcov (subset_closure hz))
    mem_iUnion₂.2 ⟨x, hxFX, hVXKX x hzV⟩
  have hSubY : IsSubanalytic I_Y (Prod.snd '' E_tilde) := by
    rw [show Prod.snd '' E_tilde = ⋃ x ∈ FX, Prod.snd '' (E_tilde ∩ (KX x ×ˢ univ)) by
      ext y; simp only [mem_image, mem_iUnion, exists_prop, mem_inter_iff, mem_prod, mem_univ,
        and_true]
      exact ⟨fun ⟨⟨x, _⟩, hxy, rfl⟩ ↦ let ⟨z, hzF, hxz⟩ := mem_iUnion₂.1 (hPcov (hE_sub hxy).1)
        ⟨z, hzF, (x, y), ⟨hxy, hxz⟩, rfl⟩, fun ⟨_, _, xy, ⟨hxy, _⟩, hy⟩ ↦ ⟨xy, hxy, hy⟩⟩]
    exact IsSubanalytic.biUnion FX.finite_toSet fun x₀ _ ↦
      isSubanalytic_snd_of_compact_chart hEsa (hKXc x₀)
        ((hKXsrc x₀).trans inter_subset_right) (hKXsa x₀)
  by_cases hY : Nonempty Y
  · obtain ⟨gY, MY, hMYcov, hMY⟩ := exists_countable_chart_seq (M := Y) I_Y
    let E_lm (idx : FX × ℕ) : Set (X × Y) := E_tilde ∩ (KX idx.1.1 ×ˢ MY idx.2)
    have hE_cov : E_tilde = ⋃ idx : FX × ℕ, E_lm idx := by
      ext ⟨x, y⟩; simp only [mem_iUnion, E_lm, mem_inter_iff, mem_prod]
      exact ⟨fun hxy ↦ let ⟨x₀, hx₀F, hxK⟩ := mem_iUnion₂.1 (hPcov (hE_sub hxy).1)
        let ⟨m, hyM⟩ := mem_iUnion.1 (hMYcov.symm ▸ mem_univ y)
        ⟨(⟨x₀, hx₀F⟩, m), hxy, hxK, hyM⟩, fun ⟨_, hxy, _⟩ ↦ hxy⟩
    have hpc (idx : FX × ℕ) : let φ := prodMChart I_X I_Y idx.1.1 (gY idx.2)
        E_lm idx ⊆ φ.source ∧ Prod.snd '' E_lm idx ⊆ (mChart I_Y (gY idx.2)).source ∧
        Ran.IsDefinable (φ '' E_lm idx) ∧
        subanalyticDim (φ '' E_lm idx) ≤ ((p + k : ℕ) : WithBot ℕ∞) ∧
        Ran.IsDefinable (mChart I_Y (gY idx.2) '' (Prod.snd '' E_lm idx)) ∧
        subanalyticDim (mChart I_Y (gY idx.2) '' (Prod.snd '' E_lm idx)) ≤
          subanalyticDim E_tilde := by
      intro φ; let φX := mChart I_X idx.1.1; let φY := mChart I_Y (gY idx.2); let E₀ := E_lm idx
      have hKsrc := (hKXsrc idx.1.1).trans inter_subset_right; have hMsrc := (hMY idx.2).2.1
      obtain ⟨hKM, hφ_app, hA_def⟩ := isDefinable_prod_mChart_image I_X I_Y idx.1.1 (gY idx.2)
        ((hKXc idx.1.1).prod (hMY idx.2).1) (prod_mono hKsrc hMsrc) inter_subset_right
        (hEsa.inter ((hKXsa idx.1.1).prod (hMY idx.2).2.2))
      obtain ⟨⟨𝒞A, hA_eq, h𝒞A⟩, hA_iff⟩ := definable_cells_and_dim hA_def
      have hbase : subanalyticDim (splitLeft '' (φ '' E₀)) ≤ p :=
        (subanalyticDim_mono (show _ ⊆ φX '' (P ∩ KX idx.1.1) by
          rintro _ ⟨_, ⟨⟨x, _⟩, ⟨hE, hxK, _⟩, rfl⟩, rfl⟩
          rw [hφ_app, splitLeft_append]; exact ⟨x, ⟨(hE_sub hE).1, hxK⟩, rfl⟩)).trans
          ((subanalyticDim_oph_image φX (inter_subset_right.trans hKsrc)).trans_le
            ((subanalyticDim_mono inter_subset_left).trans hPdim))
      have hfib (w) : subanalyticDim {v | Fin.append w v ∈ φ '' E₀} ≤ k := by
        by_cases hw : ∃ x ∈ P ∩ KX idx.1.1, φX x = w
        · obtain ⟨x, ⟨hxP, hxK⟩, rfl⟩ := hw
          refine (subanalyticDim_mono (show _ ⊆ φY '' ({y : Y | (x, y) ∈ E_tilde} ∩ MY idx.2) by
            rintro v ⟨⟨x', y'⟩, ⟨hE, hxK', hyM'⟩, heq⟩; rw [hφ_app] at heq
            have h1 := congrArg splitLeft heq; have h2 := congrArg splitRight heq
            simp only [splitLeft_append, splitRight_append] at h1 h2
            exact ⟨y', ⟨(φX.injOn (hKsrc hxK') (hKsrc hxK) h1) ▸ hE, hyM'⟩, h2⟩)).trans
            ((subanalyticDim_oph_image φY (inter_subset_right.trans hMsrc)).trans_le
              ((subanalyticDim_mono inter_subset_left).trans (hfiber x hxP)))
        · rw [show {v | Fin.append w v ∈ φ '' E₀} = ∅ from eq_empty_iff_forall_notMem.2
            fun _ ⟨xy, hxy, heq⟩ ↦ by
              have h1 := congrArg splitLeft (hφ_app xy ▸ heq)
              simp only [splitLeft_append] at h1
              exact hw ⟨xy.1, ⟨(hE_sub hxy.1).1, hxy.2.1⟩, h1⟩]; simp
      have hA_pk : subanalyticDim (φ '' E₀) ≤ ((p + k : ℕ) : WithBot ℕ∞) := by
        rw [show φ '' E₀ = ⋃ C : 𝒞A, C.1 by rw [hA_eq]; ext; simp,
          subanalyticDim_iUnion_of_isLocallyClosed fun C : 𝒞A ↦
            (smoothCell_geom (h𝒞A C.1 C.2).choose_spec).1]
        refine iSup_le fun C ↦ ?_; obtain ⟨τ, hτ⟩ := h𝒞A C.1 C.2; obtain ⟨z₀, hz₀⟩ := hτ.nonempty
        have hCA : C.1 ⊆ φ '' E₀ := fun _ hz ↦ hA_eq ▸ mem_biUnion C.2 hz
        have hlp : τ.leftPrefix.dim ≤ p := by
          exact_mod_cast (smoothCell_geom (smoothCell_splitLeft hτ)).2.1 ▸
            (subanalyticDim_mono (image_mono hCA)).trans hbase
        have hrk : τ.rightSuffix.dim ≤ k := by
          exact_mod_cast (smoothCell_geom (hτ.fiber_left (splitLeft z₀)
            ⟨splitRight z₀, by simpa using hz₀⟩)).2.1 ▸
            (subanalyticDim_mono (s := {y | Fin.append (splitLeft z₀) y ∈ C.1})
              fun _ hv ↦ hCA hv).trans (hfib _)
        rw [(smoothCell_geom hτ).2.1, τ.dim_leftPrefix_add_rightSuffix]
        exact_mod_cast Nat.add_le_add hlp hrk
      have hB_img : φY '' (Prod.snd '' E₀) = splitRight '' (φ '' E₀) := by
        ext; simp only [φ, φY, image_image, mem_image, Prod.exists, hφ_app, splitRight_append]
      have hB_def : Ran.IsDefinable (φY '' (Prod.snd '' E₀)) :=
        hB_img ▸ hA_def.image_map (OMinimalStructure.isDefinableMap_iff.2 ⟨.univ _ _, fun j ↦
          .proj (.univ _ _) (Fin.natAdd (Module.finrank ℝ E_X) j)⟩) (subset_univ _)
      refine ⟨inter_subset_right.trans hKM, fun _ ⟨⟨_, _⟩, hxy, rfl⟩ ↦ hMsrc hxy.2.2,
        hA_def, hA_pk, hB_def, ?_⟩
      rcases h : subanalyticDim (φ '' E₀) with _ | _ | d
      · rw [hB_img, subanalyticDim_eq_bot_iff.1 h, image_empty, subanalyticDim_empty]
        exact bot_le
      · exact absurd ((h ▸ hA_pk).trans_lt (WithBot.coe_lt_coe.2 (ENat.natCast_lt_top _)))
          not_top_lt
      · exact (((definable_cells_and_dim hB_def).2 d).2 (hB_img ▸ ((lipschitzWith_comp_coord
          (Fin.natAdd (Module.finrank ℝ E_X))).dimH_image_le _).trans ((hA_iff d).1 h.le))).trans
          (h.symm.trans_le ((subanalyticDim_oph_image φ
            (inter_subset_right.trans hKM)).trans_le (subanalyticDim_mono inter_subset_left)))
    have : Countable FX := Finite.to_countable
    exact ⟨subanalyticDim_le_of_countable_definable_cover
        (fun idx : FX × ℕ ↦ prodMChart I_X I_Y idx.1.1 (gY idx.2)) hE_cov
        (fun i ↦ (hpc i).1) (fun i ↦ (hpc i).2.2.1) (fun i ↦ (hpc i).2.2.2.1),
      hSubY, subanalyticDim_le_of_countable_definable_cover
        (fun idx : FX × ℕ ↦ mChart I_Y (gY idx.2)) (by conv_lhs => rw [hE_cov, image_iUnion])
        (fun i ↦ (hpc i).2.1) (fun i ↦ (hpc i).2.2.2.2.1) (fun i ↦ (hpc i).2.2.2.2.2)⟩
  · have := not_nonempty_iff.1 hY
    simp [eq_empty_iff_forall_notMem.2 fun ⟨_, y⟩ (_ : _ ∈ E_tilde) ↦ isEmptyElim y,
      isSubanalytic_empty]
end ProdBounds

section Nullity
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M] [SecondCountableTopology M] [T2Space M]
/-- For subanalytic `s`, `subanalyticDim s ≤ d` implies `manifoldDimH I s ≤ d`. -/
theorem manifoldDimH_le_of_isSubanalytic_of_subanalyticDim_le {s : Set M} (hs : IsSubanalytic I s)
    {d : ℕ} (hd : subanalyticDim s ≤ (d : WithBot ℕ∞)) : manifoldDimH I s ≤ (d : ℝ≥0∞) := by
  by_cases hM : Nonempty M
  · let Ψ := modelLinearEquiv E
    have hloc (x₀ : M) : ∃ V ∈ 𝓝 x₀, manifoldDimH I (s ∩ V) ≤ (d : ℝ≥0∞) := by
      obtain ⟨U₀, hU₀o, hxU₀, m, A, hAc, hAsa, hsU₀⟩ := hs x₀
      obtain ⟨V, K, hVo, hxV, hVK, hKc, hKW, hVsa, _⟩ :=
        exists_open_compact_mSemianalytic_chart_ball I hU₀o hxU₀
      let φ := mChart I x₀; have hKsrc := hKW.trans inter_subset_right; let A' := A ∩ (V ×ˢ univ)
      obtain ⟨_, hφp, hA'_def⟩ := isDefinable_prod_mChart_image I 𝓘(ℝ, Fin m → ℝ) x₀ 0
        (hAc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left))
        ((closure_minimal (inter_subset_right.trans (prod_mono hVK Subset.rfl))
          (hKc.isClosed.prod isClosed_univ)).trans
            (prod_mono hKsrc (by simp [mChart, extendTrans_source])))
        subset_closure (hAsa.inter (hVsa.prod TauCeti.isMSemianalytic_univ))
      have hS_eq : φ '' (s ∩ V) =
          {v | ∃ w, Fin.append v w ∈ prodMChart I 𝓘(ℝ, Fin m → ℝ) x₀ 0 '' A'} := by
        rw [inter_subset_fst_image ((hVK.trans hKW).trans inter_subset_left) hsU₀]
        refine Set.ext fun v ↦ ⟨fun ⟨_, ⟨⟨a, b⟩, hab, h1⟩, h2⟩ ↦
          ⟨mChart 𝓘(ℝ, Fin m → ℝ) 0 b, (a, b), hab, h2 ▸ h1 ▸ hφp (a, b)⟩,
          fun ⟨_, ⟨a, b⟩, hab, hw⟩ ↦ ?_⟩
        have h1 := congrArg splitLeft (hφp (a, b) ▸ hw)
        simp only [splitLeft_append] at h1; exact ⟨a, ⟨(a, b), hab, rfl⟩, h1⟩
      have hSd : dimH (φ '' (s ∩ V)) ≤ (d : ℝ≥0∞) :=
        ((definable_cells_and_dim (hA'_def.exists_append.of_eq hS_eq.symm)).2 d).1 <| by
          rw [subanalyticDim_oph_image φ (inter_subset_right.trans (hVK.trans hKsrc))]
          exact (subanalyticDim_mono inter_subset_left).trans hd
      refine ⟨V, hVo.mem_nhds hxV, (manifoldDimH_def I (s ∩ V)).symm ▸ iSup_le fun y ↦ ?_⟩
      let φy := mChart I y
      have hθ : ContDiffOn ℝ 1 (extChartAt I y ∘ φ.symm) ((φ.symm ≫ₕ φy).source) :=
        (Ψ.symm.contDiff.comp_contDiffOn
          ((OpenPartialHomeomorph.contDiffOn_extendTrans_comp_symm I (chart_mem_maximalAtlas x₀)
            (chart_mem_maximalAtlas y) (Ψ₁ := Ψ.toHomeomorph) (Ψ₂ := Ψ.toHomeomorph)
            Ψ.symm.contDiff Ψ.contDiff).of_le (by simp : (1 : ℕ∞ω) ≤ ω))).congr fun _ _ ↦ by
          simp only [Function.comp_apply, φ, mChart, Ψ, extendTrans_apply, extendTrans_symm_apply,
            extChartAt, OpenPartialHomeomorph.extend_coe, ContinuousLinearEquiv.coe_toHomeomorph,
            ContinuousLinearEquiv.symm_apply_apply]
      have hsub : extChartAt I y '' ((s ∩ V) ∩ (extChartAt I y).source) ⊆
          (extChartAt I y ∘ φ.symm) '' ((φ '' (s ∩ V)) ∩ (φ.symm ≫ₕ φy).source) := by
        rintro _ ⟨z, ⟨hzsV, hzy⟩, rfl⟩; have hzsrc : z ∈ φ.source := hKsrc (hVK hzsV.2)
        refine ⟨φ z, ⟨⟨z, hzsV, rfl⟩, OpenPartialHomeomorph.trans_source φ.symm φy ▸
          ⟨φ.map_source hzsrc, by rw [mem_preimage, φ.left_inv hzsrc, extendTrans_source]
                                  exact (extChartAt_source I y).symm ▸ hzy⟩⟩,
          by change extChartAt I y (φ.symm (φ z)) = _; rw [φ.left_inv hzsrc]⟩
      exact (dimH_mono hsub).trans ((((hθ.mono inter_subset_right).differentiableOn
        (by simp)).dimH_image_le).trans ((dimH_mono inter_subset_left).trans hSd))
    choose Vpt hVnhds hVdimH using hloc
    obtain ⟨c, hcc, hcov⟩ := TopologicalSpace.countable_cover_nhds hVnhds
    rw [show s = ⋃ x ∈ c, s ∩ Vpt x by rw [← inter_iUnion₂, hcov, inter_univ],
      manifoldDimH_biUnion hcc]
    exact iSup₂_le fun x _ ↦ hVdimH x
  · have := not_nonempty_iff.1 hM
    simp [eq_empty_iff_forall_notMem.2 fun x (_ : x ∈ s) ↦ isEmptyElim x]

/-- Codimension-one Haar-nullity theorem for subanalytic sets. -/
theorem isNullSet_of_isSubanalytic_of_subanalyticDim_lt [MeasurableSpace E] [BorelSpace E]
    {s : Set M} (hs : IsSubanalytic I s)
    (hdim : subanalyticDim s < (Module.finrank ℝ E : WithBot ℕ∞)) :
    manifoldDimH I s ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) ∧ TauCeti.IsNullSet I s := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hq0 | hq_pos
  · have hbot : subanalyticDim s = ⊥ := by
      rcases h : subanalyticDim s with _ | a
      · rfl
      · exact absurd (WithBot.coe_lt_coe.1 (h ▸ hq0 ▸ hdim)) (not_lt_of_ge zero_le)
    rw [subanalyticDim_eq_bot_iff.1 hbot]
    exact ⟨by simp, (isChartHausdorffMeasureZero_finrank_iff_isNullSet I ∅).1
      (isChartHausdorffMeasureZero_empty I _)⟩
  · have hdimH := manifoldDimH_le_of_isSubanalytic_of_subanalyticDim_le hs
      ((subanalyticDim_lt_natCast_iff_le_pred hq_pos).1 hdim)
    exact ⟨hdimH, (isChartHausdorffMeasureZero_finrank_iff_isNullSet I s).1 (by
      simpa using isChartHausdorffMeasureZero_of_manifoldDimH_lt
        (hdimH.trans_lt (by exact_mod_cast Nat.sub_lt hq_pos zero_lt_one :
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) < ((Module.finrank ℝ E : ℝ≥0) : ℝ≥0∞))))⟩
end Nullity

private lemma isMSemianalytic_Ioo_real (a b : ℝ) : TauCeti.IsMSemianalytic 𝓘(ℝ, ℝ) (Ioo a b) :=
  TauCeti.isMSemianalytic_model_iff.2 <|
    (show Ioo a b = {x : ℝ | 0 < x - a} ∩ {x : ℝ | 0 < b - x} by ext; simp [Ioo, sub_pos]) ▸
      ((analyticOnNhd_id.fun_sub analyticOnNhd_const).isSemianalytic_setOf_pos).inter
        ((analyticOnNhd_const.fun_sub analyticOnNhd_id).isSemianalytic_setOf_pos)

/-- Benchmark: the unit circle in `Fin 2 → ℝ` is subanalytic of dimension ≤ 1 and Haar-null. -/
theorem isSubanalytic_unitCircle_and_isNullSet :
    let S1 : Set (Fin 2 → ℝ) := {p | p 0 * p 0 + p 1 * p 1 - 1 = 0}
    IsSubanalytic 𝓘(ℝ, Fin 2 → ℝ) S1 ∧ subanalyticDim S1 ≤ 1 ∧
      manifoldDimH 𝓘(ℝ, Fin 2 → ℝ) S1 ≤ 1 ∧ TauCeti.IsNullSet 𝓘(ℝ, Fin 2 → ℝ) S1 := by
  intro S1; let p (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := .proj (R := ℝ) (φ := fun _ ↦ ℝ) i
  have hf : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) ω (fun q : Fin 2 → ℝ ↦ q 0 * q 0 + q 1 * q 1 - 1) :=
    ((((p 0).contDiff.mul (p 0).contDiff).add ((p 1).contDiff.mul (p 1).contDiff)).sub
      contDiff_const).contMDiff
  obtain ⟨hsa, hdim⟩ := isMSemianalytic_and_subanalyticDim_zeroSet_lt hf ⟨0, by simp⟩
  have hsub := isSubanalytic_of_isMSemianalytic hsa
  obtain ⟨hdimH, hnull⟩ := isNullSet_of_isSubanalytic_of_subanalyticDim_lt hsub hdim
  have hS1 : (fun q : Fin 2 → ℝ ↦ q 0 * q 0 + q 1 * q 1 - 1) ⁻¹' {0} = S1 := rfl
  exact ⟨hsub, by simpa [hS1, Module.finrank_fin_fun] using
    (subanalyticDim_lt_natCast_iff_le_pred (by simp : 1 ≤ Module.finrank ℝ _)).1 hdim,
    by simpa [hS1] using hdimH, hnull⟩

/-- Benchmark: every nonempty open interval `(a, b) ⊆ ℝ` has dimension 1 and is not Haar-null. -/
theorem isSubanalytic_and_not_isNullSet_Ioo_real {a b : ℝ} (hab : a < b) :
    IsSubanalytic 𝓘(ℝ, ℝ) (Ioo a b) ∧ subanalyticDim (Ioo a b) = 1 ∧
      ¬ TauCeti.IsNullSet 𝓘(ℝ, ℝ) (Ioo a b) :=
  ⟨isSubanalytic_of_isMSemianalytic (isMSemianalytic_Ioo_real a b),
    by simpa using subanalyticDim_eq_of_isOpen 𝓘(ℝ, ℝ) isOpen_Ioo (nonempty_Ioo.2 hab),
    fun hnull ↦ (nonempty_Ioo.2 hab).ne_empty
      ((isOpen_Ioo (a := a) (b := b)).interior_eq ▸ hnull.interior_eq_empty)⟩

/-- Benchmark: the restricted parabola projects to `[0, 1) ⊆ ℝ` (subanalytic of dim ≤ 1). -/
theorem isSubanalytic_snd_openParabola_real :
    let Γ : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-1) 1 ∧ p.2 = p.1 ^ 2}
    subanalyticDim Γ ≤ 1 ∧ IsSubanalytic 𝓘(ℝ, ℝ) (Prod.snd '' Γ) ∧
      subanalyticDim (Prod.snd '' Γ) ≤ 1 ∧ Prod.snd '' Γ = Ico 0 1 := by
  intro Γ; let P : Set ℝ := Ioo (-1) 1; have hPsa := isMSemianalytic_Ioo_real (-1) 1
  have hΓsa : TauCeti.IsMSemianalytic (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) Γ :=
    (show Γ = (P ×ˢ univ) ∩ {p : ℝ × ℝ | p.2 - p.1 * p.1 = 0} by
      ext; simp [Γ, P, sq, sub_eq_zero]) ▸
      (hPsa.prod TauCeti.isMSemianalytic_univ).inter (TauCeti.isMSemianalytic_iff.2 fun _ ↦
        ((contDiff_snd.sub (contDiff_fst.mul contDiff_fst)).comp_contMDiff
          (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffAt.mSemianalyticAt_setOf_eq_zero)
  have hfib : ∀ x ∈ P, subanalyticDim {y : ℝ | (x, y) ∈ Γ} ≤ (0 : WithBot ℕ∞) := fun x hx ↦ by
    rw [show {y : ℝ | (x, y) ∈ Γ} = {x ^ 2} from Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩,
      subanalyticDim_eq_of_isOpenEmbedding (singleton_nonempty _)
        (Homeomorph.homeomorphOfUnique ({x ^ 2} : Set ℝ) (Fin 0 → ℝ)).isOpenEmbedding]; simp
  obtain ⟨hΓdim, hSnd, hSnd_dim⟩ := subanalyticDim_prod_and_isSubanalytic_snd
    (by simpa [P, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] using isCompact_Icc)
    (by simpa [Module.finrank_self] using subanalyticDim_le_finrank 𝓘(ℝ, ℝ) P :
      subanalyticDim P ≤ ((1 : ℕ) : WithBot ℕ∞))
    (fun (p : ℝ × ℝ) (hp : p ∈ Γ) ↦ ⟨hp.1, trivial⟩) hΓsa hfib
  exact ⟨by simpa using hΓdim, hSnd, by simpa using hSnd_dim.trans hΓdim, Set.ext fun y ↦
    ⟨fun ⟨p, ⟨⟨_, _⟩, hp2⟩, hy⟩ ↦ hy ▸ ⟨hp2 ▸ sq_nonneg p.1, by rw [hp2]; nlinarith⟩,
     fun ⟨hy0, hy1⟩ ↦ ⟨(Real.sqrt y, y), ⟨⟨by linarith [Real.sqrt_nonneg y],
       (Real.sqrt_lt' zero_lt_one).2 (by simpa using hy1)⟩, (Real.sq_sqrt hy0).symm⟩, rfl⟩⟩⟩
end FiberAndNullity

end Manifold
