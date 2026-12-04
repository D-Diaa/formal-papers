module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Euclidean Neighborhood Retracts and Local Euclidean Neighborhood Retracts

This module develops the general topological theory of Euclidean neighborhood retracts (`ENR`) and
local Euclidean neighborhood retracts (`local ENR`) for arbitrary universe-polymorphic topological
spaces `T : Type*`.

## Main declarations

* `EuclideanRetract.IsEuclideanNeighborhoodRetract`: a topological space `T` admitting a topological
  embedding `ι : T → EuclideanSpace ℝ (Fin N)` together with an open neighborhood `U ⊇ Set.range ι`
  and a continuous retraction `r : U → T` satisfying `r ⟨ι t, _⟩ = t`.
* `EuclideanRetract.isEuclideanNeighborhoodRetract_iff_image_retract`: equivalence with Borsuk's
  classical image formulation (`Set.range ι` is a neighborhood retract inside `ℝ^N`).
* `EuclideanRetract.IsLocalENR`, `EuclideanRetract.isLocalENR_iff_exists_nhds`: spaces in which
  every point possesses an open (equivalently arbitrary) `ENR` neighborhood.
* `EuclideanRetract.IsEuclideanNeighborhoodRetract.of_isOpen`,
  `EuclideanRetract.IsLocalENR.of_isOpen`: stability of `ENR` and `local ENR` under passing to open
  subspaces.
* `EuclideanRetract.isEuclideanNeighborhoodRetract_euclideanSpace`,
  `EuclideanRetract.IsEuclideanNeighborhoodRetract.prod`,
  `EuclideanRetract.isEuclideanNeighborhoodRetract_iff_of_homeomorph`: concrete Euclidean instances,
  finite products, and homeomorphism invariance.
* `EuclideanRetract.IsEuclideanNeighborhoodRetract.t2Space`,
  `EuclideanRetract.IsEuclideanNeighborhoodRetract.secondCountableTopology`,
  `EuclideanRetract.IsEuclideanNeighborhoodRetract.locallyCompactSpace`,
  `EuclideanRetract.IsEuclideanNeighborhoodRetract.sigmaCompactSpace`,
  `EuclideanRetract.IsLocalENR.locallyCompactSpace`: Hausdorffness, second countability,
  `σ`-compactness, and local compactness of `ENR`s and `local ENR`s.
-/

@[expose] public section

namespace EuclideanRetract

open Filter Set Topology

section Definitions

/-- A topological space `T` is a *Euclidean neighborhood retract* (`ENR`) if there exist an ambient
dimension `N : ℕ`, a topological embedding `ι : T → EuclideanSpace ℝ (Fin N)`, an open set
`U ⊆ EuclideanSpace ℝ (Fin N)` containing `Set.range ι`, and a continuous retraction `r : U → T`
such that `r ⟨ι t, _⟩ = t` for all `t : T`. -/
def IsEuclideanNeighborhoodRetract (T : Type*) [TopologicalSpace T] : Prop :=
  ∃ (N : ℕ) (ι : T → EuclideanSpace ℝ (Fin N)) (U : Set (EuclideanSpace ℝ (Fin N))),
    Topology.IsEmbedding ι ∧ IsOpen U ∧
      ∃ (hsub : Set.range ι ⊆ U) (r : U → T),
        Continuous r ∧ ∀ t : T, r ⟨ι t, hsub ⟨t, rfl⟩⟩ = t

/-- Definitional unfolding of `IsEuclideanNeighborhoodRetract`. -/
theorem isEuclideanNeighborhoodRetract_def (T : Type*) [TopologicalSpace T] :
    IsEuclideanNeighborhoodRetract T ↔
      ∃ (N : ℕ) (ι : T → EuclideanSpace ℝ (Fin N)) (U : Set (EuclideanSpace ℝ (Fin N))),
        Topology.IsEmbedding ι ∧ IsOpen U ∧
          ∃ (hsub : Set.range ι ⊆ U) (r : U → T),
            Continuous r ∧ ∀ t : T, r ⟨ι t, hsub ⟨t, rfl⟩⟩ = t :=
  Iff.rfl

/-- Equivalence between `IsEuclideanNeighborhoodRetract` and the classical image formulation in
which `Set.range ι ⊆ ℝ^N` is a continuous retract of an open neighborhood `U ⊆ ℝ^N`. -/
theorem isEuclideanNeighborhoodRetract_iff_image_retract (T : Type*) [TopologicalSpace T] :
    IsEuclideanNeighborhoodRetract T ↔
      ∃ (N : ℕ) (ι : T → EuclideanSpace ℝ (Fin N)) (U : Set (EuclideanSpace ℝ (Fin N))),
        Topology.IsEmbedding ι ∧ IsOpen U ∧
          ∃ (hsub : Set.range ι ⊆ U) (ρ : U → Set.range ι),
            Continuous ρ ∧ ∀ y : Set.range ι, ρ ⟨y.1, hsub y.2⟩ = y := by
  constructor
  · rintro ⟨N, ι, U, hι, hU, hsub, r, hr, hret⟩
    refine ⟨N, ι, U, hι, hU, hsub, fun u ↦ ⟨ι (r u), ⟨r u, rfl⟩⟩,
      Continuous.subtype_mk (hι.continuous.comp hr) _, ?_⟩
    rintro ⟨_, ⟨t, rfl⟩⟩
    exact Subtype.ext (congrArg ι (hret t))
  · rintro ⟨N, ι, U, hι, hU, hsub, ρ, hρ, hret⟩
    let e : T ≃ₜ Set.range ι := hι.toHomeomorph
    refine ⟨N, ι, U, hι, hU, hsub, e.symm ∘ ρ, e.symm.continuous.comp hρ, fun t ↦ ?_⟩
    change e.symm (ρ ⟨(e t).1, hsub (e t).2⟩) = t
    rw [hret (e t), e.symm_apply_apply]

/-- A topological space `T` is a *local Euclidean neighborhood retract* (`local ENR`) if every
point `t : T` admits an open neighborhood `V ⊆ T` which is an `ENR` in the subspace topology. -/
def IsLocalENR (T : Type*) [TopologicalSpace T] : Prop :=
  ∀ t : T, ∃ V : Set T, IsOpen V ∧ t ∈ V ∧ IsEuclideanNeighborhoodRetract V

/-- Definitional unfolding of `IsLocalENR`. -/
theorem isLocalENR_def (T : Type*) [TopologicalSpace T] :
    IsLocalENR T ↔
      ∀ t : T, ∃ V : Set T, IsOpen V ∧ t ∈ V ∧ IsEuclideanNeighborhoodRetract V :=
  Iff.rfl

end Definitions

section ConstructionsAndOpenSubspaces

/-- Homeomorphism invariance of `IsEuclideanNeighborhoodRetract`. -/
theorem isEuclideanNeighborhoodRetract_iff_of_homeomorph {T S : Type*} [TopologicalSpace T]
    [TopologicalSpace S] (e : T ≃ₜ S) :
    IsEuclideanNeighborhoodRetract T ↔ IsEuclideanNeighborhoodRetract S := by
  constructor
  · rintro ⟨N, ι, U, hι, hU, hsub, r, hr, hret⟩
    have hrange : Set.range (ι ∘ e.symm) ⊆ U := by
      rintro _ ⟨s, rfl⟩
      exact hsub ⟨e.symm s, rfl⟩
    refine ⟨N, ι ∘ e.symm, U, hι.comp e.symm.isEmbedding, hU, hrange, e ∘ r,
      e.continuous.comp hr, fun s ↦ ?_⟩
    simp [Function.comp_apply, hret (e.symm s)]
  · rintro ⟨N, ι, U, hι, hU, hsub, r, hr, hret⟩
    have hrange : Set.range (ι ∘ e) ⊆ U := by
      rintro _ ⟨t, rfl⟩
      exact hsub ⟨e t, rfl⟩
    refine ⟨N, ι ∘ e, U, hι.comp e.isEmbedding, hU, hrange, e.symm ∘ r,
      e.symm.continuous.comp hr, fun t ↦ ?_⟩
    simp [Function.comp_apply, hret (e t)]

/-- Every open subset `V` of an `ENR` `T` is itself an `ENR`. -/
theorem IsEuclideanNeighborhoodRetract.of_isOpen {T : Type*} [TopologicalSpace T]
    (hT : IsEuclideanNeighborhoodRetract T) {V : Set T} (hV : IsOpen V) :
    IsEuclideanNeighborhoodRetract V := by
  rcases hT with ⟨N, ι, U, hι, hU, hsub, r, hr, hret⟩
  let W : Set (EuclideanSpace ℝ (Fin N)) := Subtype.val '' (r ⁻¹' V)
  have hW_open : IsOpen W := hU.isOpenMap_subtype_val _ (hV.preimage hr)
  have hιV : Topology.IsEmbedding (ι ∘ (Subtype.val : V → T)) :=
    hι.comp Topology.IsEmbedding.subtypeVal
  have hsubW : Set.range (ι ∘ (Subtype.val : V → T)) ⊆ W := by
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    refine ⟨⟨ι v, hsub ⟨v, rfl⟩⟩, ?_, rfl⟩
    simpa [Set.mem_preimage, hret v] using hv
  have hmemU : ∀ w : W, w.1 ∈ U := by
    rintro ⟨_, ⟨u, _, rfl⟩⟩
    exact u.2
  have hrV : ∀ w : W, r ⟨w.1, hmemU w⟩ ∈ V := by
    rintro ⟨_, ⟨⟨x, hxU⟩, hxV, rfl⟩⟩
    exact hxV
  let rW : W → V := fun w ↦ ⟨r ⟨w.1, hmemU w⟩, hrV w⟩
  have hrW_cont : Continuous rW :=
    Continuous.subtype_mk (hr.comp (Continuous.subtype_mk continuous_subtype_val hmemU)) hrV
  refine ⟨N, ι ∘ Subtype.val, W, hιV, hW_open, hsubW, rW, hrW_cont, ?_⟩
  rintro ⟨v, hv⟩
  ext
  exact hret v

/-- Every `ENR` is a `local ENR`. -/
theorem IsEuclideanNeighborhoodRetract.isLocalENR {T : Type*} [TopologicalSpace T]
    (hT : IsEuclideanNeighborhoodRetract T) :
    IsLocalENR T := by
  intro t
  refine ⟨Set.univ, isOpen_univ, mem_univ t, ?_⟩
  exact (isEuclideanNeighborhoodRetract_iff_of_homeomorph (Homeomorph.Set.univ T)).mpr hT

/-- Characterization of `IsLocalENR` via arbitrary (not necessarily open) neighborhoods in `𝓝 t`. -/
theorem isLocalENR_iff_exists_nhds (T : Type*) [TopologicalSpace T] :
    IsLocalENR T ↔ ∀ t : T, ∃ W ∈ 𝓝 t, IsEuclideanNeighborhoodRetract W := by
  constructor
  · intro h t
    rcases h t with ⟨V, hV_open, htV, hVENR⟩
    exact ⟨V, hV_open.mem_nhds htV, hVENR⟩
  · intro h t
    rcases h t with ⟨W, hW_nhds, hWENR⟩
    rcases mem_nhds_iff.mp hW_nhds with ⟨V, hVW, hV_open, htV⟩
    let V' : Set W := (Subtype.val : W → T) ⁻¹' V
    have hV'_open : IsOpen V' := hV_open.preimage continuous_subtype_val
    have hV'_enr : IsEuclideanNeighborhoodRetract V' := hWENR.of_isOpen hV'_open
    let e : V' ≃ₜ V :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hVW y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _
        continuous_invFun :=
          (continuous_subtype_val.subtype_mk fun y ↦ hVW y.2).subtype_mk fun y ↦ y.2 }
    exact ⟨V, hV_open, htV, (isEuclideanNeighborhoodRetract_iff_of_homeomorph e).mp hV'_enr⟩

/-- Every open subset of a `local ENR` is a `local ENR`. -/
theorem IsLocalENR.of_isOpen {T : Type*} [TopologicalSpace T] (hT : IsLocalENR T)
    {U : Set T} (hU : IsOpen U) :
    IsLocalENR U := by
  rw [isLocalENR_iff_exists_nhds]
  rintro ⟨t, htU⟩
  rcases hT t with ⟨V, hV_open, htV, hVENR⟩
  let W : Set U := (Subtype.val : U → T) ⁻¹' (U ∩ V)
  have hW_open : IsOpen W := (hU.inter hV_open).preimage continuous_subtype_val
  have htW : (⟨t, htU⟩ : U) ∈ W := ⟨htU, htV⟩
  let V_sub : Set V := (Subtype.val : V → T) ⁻¹' U
  have hV_sub_open : IsOpen V_sub := hU.preimage continuous_subtype_val
  have hV_sub_enr : IsEuclideanNeighborhoodRetract V_sub := hVENR.of_isOpen hV_sub_open
  let e : V_sub ≃ₜ W :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, ⟨x.2, x.1.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1.1, y.2.2⟩, y.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _).subtype_mk _ }
  exact ⟨W, hW_open.mem_nhds htW,
    (isEuclideanNeighborhoodRetract_iff_of_homeomorph e).mp hV_sub_enr⟩

/-- Homeomorphism invariance of `IsLocalENR`. -/
theorem isLocalENR_iff_of_homeomorph {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    (e : T ≃ₜ S) :
    IsLocalENR T ↔ IsLocalENR S := by
  constructor
  · intro hT s
    rcases hT (e.symm s) with ⟨V, hV_open, hsV, hVENR⟩
    let W : Set S := e.symm ⁻¹' V
    have hW_open : IsOpen W := hV_open.preimage e.symm.continuous
    let eV : V ≃ₜ W :=
      { toFun := fun v ↦ ⟨e v.1, by simp [W, v.2]⟩
        invFun := fun w ↦ ⟨e.symm w.1, w.2⟩
        left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
        right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
        continuous_toFun :=
          (e.continuous.comp continuous_subtype_val).subtype_mk fun v ↦ by simp [W, v.2]
        continuous_invFun :=
          (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun w ↦ w.2 }
    exact ⟨W, hW_open, hsV, (isEuclideanNeighborhoodRetract_iff_of_homeomorph eV).mp hVENR⟩
  · intro hS t
    rcases hS (e t) with ⟨W, hW_open, htW, hWENR⟩
    let V : Set T := e ⁻¹' W
    have hV_open : IsOpen V := hW_open.preimage e.continuous
    let eW : W ≃ₜ V :=
      { toFun := fun w ↦ ⟨e.symm w.1, by simp [V, w.2]⟩
        invFun := fun v ↦ ⟨e v.1, v.2⟩
        left_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
        right_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
        continuous_toFun :=
          (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun w ↦ by simp [V, w.2]
        continuous_invFun :=
          (e.continuous.comp continuous_subtype_val).subtype_mk fun v ↦ v.2 }
    exact ⟨V, hV_open, htW, (isEuclideanNeighborhoodRetract_iff_of_homeomorph eW).mp hWENR⟩

/-- Euclidean space `ℝ^N` is an `ENR`. -/
theorem isEuclideanNeighborhoodRetract_euclideanSpace (N : ℕ) :
    IsEuclideanNeighborhoodRetract (EuclideanSpace ℝ (Fin N)) :=
  ⟨N, id, Set.univ, Topology.IsEmbedding.id, isOpen_univ, subset_univ _, Subtype.val,
    continuous_subtype_val, fun _ ↦ rfl⟩

/-- Any empty topological space is an `ENR`. -/
theorem isEuclideanNeighborhoodRetract_of_isEmpty (T : Type*) [TopologicalSpace T] [IsEmpty T] :
    IsEuclideanNeighborhoodRetract T := by
  have : DiscreteTopology T := Subsingleton.discreteTopology
  have hind : Topology.IsInducing (isEmptyElim : T → EuclideanSpace ℝ (Fin 0)) :=
    ⟨TopologicalSpace.ext (funext fun s ↦ propext
      ⟨fun _ ↦ @isOpen_discrete _ (TopologicalSpace.induced _ _)
        (@Subsingleton.discreteTopology _ (TopologicalSpace.induced _ _) _) s,
        fun _ ↦ isOpen_discrete s⟩)⟩
  refine ⟨0, isEmptyElim, ∅, ⟨hind, fun x ↦ isEmptyElim x⟩,
    isOpen_empty, ?_, fun u ↦ False.elim u.2, continuous_of_discreteTopology, fun t ↦ isEmptyElim t⟩
  rintro _ ⟨t, _⟩
  exact isEmptyElim t

/-- Any one-point topological space (`Unique T`) is an `ENR`. -/
theorem isEuclideanNeighborhoodRetract_of_unique (T : Type*) [TopologicalSpace T] [Unique T] :
    IsEuclideanNeighborhoodRetract T := by
  let e : T ≃ₜ EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ default
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact (isEuclideanNeighborhoodRetract_iff_of_homeomorph e).mpr
    (isEuclideanNeighborhoodRetract_euclideanSpace 0)

private noncomputable def finPiProdHomeomorph (N₁ N₂ : ℕ) :
    ((Fin N₁ → ℝ) × (Fin N₂ → ℝ)) ≃ₜ (Fin (N₁ + N₂) → ℝ) where
  toFun p k := if hk : k.1 < N₁ then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - N₁, by omega⟩
  invFun f := (fun i ↦ f (Fin.castAdd N₂ i), fun j ↦ f (Fin.natAdd N₁ j))
  left_inv p := by
    ext i
    · simp [i.2]
    · have hnot : ¬ (N₁ + i.1 < N₁) := by omega
      simp [Fin.natAdd, hnot]
  right_inv f := by
    ext k
    by_cases hk : k.1 < N₁
    · simp [hk, Fin.castAdd, Fin.castLE]
    · simp only [hk, ↓reduceDIte]
      congr 1
      ext
      simp [Fin.natAdd]
      omega
  continuous_toFun := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k.1 < N₁
    · simp only [hk, ↓reduceDIte]
      exact (continuous_apply (⟨k.1, hk⟩ : Fin N₁)).comp continuous_fst
    · simp only [hk, ↓reduceDIte]
      exact (continuous_apply (⟨k.1 - N₁, by omega⟩ : Fin N₂)).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_apply (Fin.castAdd N₂ i)).prodMk
      (continuous_pi fun j ↦ continuous_apply (Fin.natAdd N₁ j))

private noncomputable def euclideanProdHomeomorph (N₁ N₂ : ℕ) :
    (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) ≃ₜ
      EuclideanSpace ℝ (Fin (N₁ + N₂)) :=
  (((EuclideanSpace.equiv (Fin N₁) ℝ).toHomeomorph.prodCongr
      (EuclideanSpace.equiv (Fin N₂) ℝ).toHomeomorph).trans
    (finPiProdHomeomorph N₁ N₂)).trans
    (EuclideanSpace.equiv (Fin (N₁ + N₂)) ℝ).symm.toHomeomorph

/-- Finite products of `ENR`s are `ENR`s. -/
theorem IsEuclideanNeighborhoodRetract.prod {T₁ T₂ : Type*} [TopologicalSpace T₁]
    [TopologicalSpace T₂] (h₁ : IsEuclideanNeighborhoodRetract T₁)
    (h₂ : IsEuclideanNeighborhoodRetract T₂) :
    IsEuclideanNeighborhoodRetract (T₁ × T₂) := by
  rcases h₁ with ⟨N₁, ι₁, U₁, hι₁, hU₁, hsub₁, r₁, hr₁, hret₁⟩
  rcases h₂ with ⟨N₂, ι₂, U₂, hι₂, hU₂, hsub₂, r₂, hr₂, hret₂⟩
  let eProd := euclideanProdHomeomorph N₁ N₂
  let ι : T₁ × T₂ → EuclideanSpace ℝ (Fin (N₁ + N₂)) := fun p ↦ eProd (ι₁ p.1, ι₂ p.2)
  have hι : Topology.IsEmbedding ι :=
    eProd.isEmbedding.comp (hι₁.prodMap hι₂)
  let U : Set (EuclideanSpace ℝ (Fin (N₁ + N₂))) := eProd.symm ⁻¹' (U₁ ×ˢ U₂)
  have hU : IsOpen U := (hU₁.prod hU₂).preimage eProd.symm.continuous
  have hsub : Set.range ι ⊆ U := by
    rintro _ ⟨⟨t₁, t₂⟩, rfl⟩
    simp only [U, ι, Set.mem_preimage, Homeomorph.symm_apply_apply, Set.mem_prod]
    exact ⟨hsub₁ ⟨t₁, rfl⟩, hsub₂ ⟨t₂, rfl⟩⟩
  let r : U → T₁ × T₂ := fun u ↦
    (r₁ ⟨(eProd.symm u.1).1, u.2.1⟩, r₂ ⟨(eProd.symm u.1).2, u.2.2⟩)
  have hr₁' : Continuous fun u : U ↦ (⟨(eProd.symm u.1).1, u.2.1⟩ : U₁) :=
    (continuous_fst.comp (eProd.symm.continuous.comp continuous_subtype_val)).subtype_mk
      fun u ↦ u.2.1
  have hr₂' : Continuous fun u : U ↦ (⟨(eProd.symm u.1).2, u.2.2⟩ : U₂) :=
    (continuous_snd.comp (eProd.symm.continuous.comp continuous_subtype_val)).subtype_mk
      fun u ↦ u.2.2
  have hr : Continuous r := (hr₁.comp hr₁').prodMk (hr₂.comp hr₂')
  refine ⟨N₁ + N₂, ι, U, hι, hU, hsub, r, hr, ?_⟩
  rintro ⟨t₁, t₂⟩
  ext
  · simp [r, ι, hret₁ t₁]
  · simp [r, ι, hret₂ t₂]

end ConstructionsAndOpenSubspaces

section TopologicalProperties

/-- Every `ENR` is a Hausdorff (`T₂`) space. -/
theorem IsEuclideanNeighborhoodRetract.t2Space {T : Type*} [TopologicalSpace T]
    (hT : IsEuclideanNeighborhoodRetract T) :
    T2Space T := by
  rcases hT with ⟨_, _, _, hι, _, _, _, _, _⟩
  exact hι.t2Space

/-- Every `ENR` is second-countable. -/
theorem IsEuclideanNeighborhoodRetract.secondCountableTopology {T : Type*} [TopologicalSpace T]
    (hT : IsEuclideanNeighborhoodRetract T) :
    SecondCountableTopology T := by
  rcases hT with ⟨_, _, _, hι, _, _, _, _, _⟩
  exact hι.isInducing.secondCountableTopology

/-- Every `ENR` is locally compact: its image in the open set `U ⊆ ℝ^N` is closed in `U` because it
is the fixed-point locus of the continuous idempotent `ι ∘ r : U → U`. -/
theorem IsEuclideanNeighborhoodRetract.locallyCompactSpace {T : Type*} [TopologicalSpace T]
    (hT : IsEuclideanNeighborhoodRetract T) :
    LocallyCompactSpace T := by
  rcases hT with ⟨N, ι, U, hι, hU, hsub, r, hr, hret⟩
  have hclosed_in_U : IsClosed ((Subtype.val : U → EuclideanSpace ℝ (Fin N)) ⁻¹' Set.range ι) := by
    have heq : (Subtype.val : U → EuclideanSpace ℝ (Fin N)) ⁻¹' Set.range ι =
        {u : U | ι (r u) = u.1} := by
      ext u
      constructor
      · rintro ⟨t, ht⟩
        have hu : u = ⟨ι t, hsub ⟨t, rfl⟩⟩ := Subtype.ext ht.symm
        change ι (r u) = u.1
        rw [hu, hret t]
      · intro h
        exact ⟨r u, h⟩
    rw [heq]
    exact isClosed_eq (hι.continuous.comp hr) continuous_subtype_val
  have hLCU : LocallyCompactSpace U := hU.locallyCompactSpace
  let subRange : Set U := (Subtype.val : U → EuclideanSpace ℝ (Fin N)) ⁻¹' Set.range ι
  have hLCSub : LocallyCompactSpace subRange :=
    @IsClosed.locallyCompactSpace U _ hLCU subRange hclosed_in_U
  let e : T ≃ₜ subRange :=
    { toFun := fun t ↦ ⟨⟨ι t, hsub ⟨t, rfl⟩⟩, ⟨t, rfl⟩⟩
      invFun := fun y ↦ r y.1
      left_inv := fun t ↦ hret t
      right_inv := by
        rintro ⟨u, ⟨t, ht⟩⟩
        apply Subtype.ext
        apply Subtype.ext
        change ι (r u) = u.1
        have hu : u = ⟨ι t, hsub ⟨t, rfl⟩⟩ := Subtype.ext ht.symm
        rw [hu, hret t]
      continuous_toFun := (hι.continuous.subtype_mk _).subtype_mk _
      continuous_invFun := hr.comp continuous_subtype_val }
  exact @Topology.IsClosedEmbedding.locallyCompactSpace T subRange _ _ hLCSub e
    e.isClosedEmbedding

/-- Every `ENR` is `σ`-compact, being locally compact and second-countable. -/
theorem IsEuclideanNeighborhoodRetract.sigmaCompactSpace {T : Type*} [TopologicalSpace T]
    (hT : IsEuclideanNeighborhoodRetract T) :
    SigmaCompactSpace T := by
  have hLC : LocallyCompactSpace T := hT.locallyCompactSpace
  have hSC : SecondCountableTopology T := hT.secondCountableTopology
  choose K hK_nhds _ hK_comp using fun t : T ↦
    @LocallyCompactSpace.local_compact_nhds T _ hLC t Set.univ Filter.univ_mem
  have hcov_int : (⋃ t : T, interior (K t)) = Set.univ :=
    Set.eq_univ_of_forall fun t ↦
      Set.mem_iUnion.mpr ⟨t, mem_interior_iff_mem_nhds.mpr (hK_nhds t)⟩
  rcases @TopologicalSpace.isOpen_iUnion_countable T _ hSC T (fun t ↦ interior (K t))
      (fun _ ↦ isOpen_interior) with ⟨S, hS_cnt, hS_eq⟩
  refine ⟨?_⟩
  have hcov : (⋃ t ∈ S, K t) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ by
      have hx : x ∈ ⋃ t ∈ S, interior (K t) := by rw [hS_eq, hcov_int]; trivial
      rcases Set.mem_iUnion₂.mp hx with ⟨t, htS, hxt⟩
      exact Set.mem_iUnion₂.mpr ⟨t, htS, interior_subset hxt⟩
  rw [← hcov]
  exact isSigmaCompact_biUnion hS_cnt fun t _ ↦ (hK_comp t).isSigmaCompact

/-- Every `local ENR` is locally compact. -/
theorem IsLocalENR.locallyCompactSpace {T : Type*} [TopologicalSpace T] (hT : IsLocalENR T) :
    LocallyCompactSpace T := by
  refine ⟨fun t n hn ↦ ?_⟩
  rcases hT t with ⟨V, hV_open, htV, hVENR⟩
  have hLCV : LocallyCompactSpace V := hVENR.locallyCompactSpace
  have hnV : (Subtype.val : V → T) ⁻¹' (n ∩ V) ∈ 𝓝 (⟨t, htV⟩ : V) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Filter.inter_mem hn (hV_open.mem_nhds htV))
  rcases @LocallyCompactSpace.local_compact_nhds V _ hLCV ⟨t, htV⟩ _ hnV with
    ⟨K, hK_nhds, hK_sub, hK_comp⟩
  refine ⟨Subtype.val '' K, hV_open.isOpenMap_subtype_val.image_mem_nhds hK_nhds, ?_,
    hK_comp.image continuous_subtype_val⟩
  rintro _ ⟨k, hk, rfl⟩
  exact (hK_sub hk).1

end TopologicalProperties

end EuclideanRetract
