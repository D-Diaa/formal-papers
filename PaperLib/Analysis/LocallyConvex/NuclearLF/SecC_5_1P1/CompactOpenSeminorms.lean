/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P1.CompactSupport
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P1.StrictInductiveLimit
public import Mathlib.Topology.Compactness.SigmaCompact

import Mathlib.Topology.ContinuousMap.LocallyConvex

/-!
# Compact-Open Seminorms for Locally Convex Targets

For a topological space `X` and a locally convex (polynormable) topological `𝕜`-vector space `E`,
every compact subset `K : TopologicalSpace.Compacts X` and every continuous seminorm
`ν : Seminorm 𝕜 E` induce the compact-open seminorm
`q_{K, ν}(f) := ⨆ x : K, ν (f x)` on `C(X, E)` (Bourbaki, *Topological Vector Spaces*, Ch. III,
§1; Section C.5.1, eq. (C.5.1.2)).

Note on naming: `PaperLib.Topology.CompactOpen.CompactSeminorm` defines
`ContinuousMap.compactSeminorm` specifically for normed targets `E`. To remain collision-free
across `PaperLib` while generalizing to arbitrary locally convex targets `E`, this module
places the general locally convex compact-open seminorm `compactOpenSeminorm` and its API in
`namespace ContinuousMap` (with matching theorems for `ContinuousMapSupportedIn` and
`CompactlySupportedContinuousMap`).

## Main declarations

- **General locally convex compact-open seminorms on `C(X, E)`**:
  - `ContinuousMap.compactOpenSeminorm`: given `K : Compacts X` and a continuous seminorm
    `ν : Seminorm 𝕜 E` (`hν : Continuous ν`), defines `f ↦ ⨆ x : K, ν (f x)` as a
    `Seminorm 𝕜 C(X, E)`.
  - `ContinuousMap.compactOpenSeminorm_apply`, `ContinuousMap.compactOpenSeminorm_apply_nonneg`,
    `ContinuousMap.apply_le_compactOpenSeminorm`, `ContinuousMap.compactOpenSeminorm_le_iff`,
    `ContinuousMap.compactOpenSeminorm_lt_iff`,
    `ContinuousMap.compactOpenSeminorm_eq_zero_of_empty`,
    `ContinuousMap.compactOpenSeminorm_mono`, `ContinuousMap.continuous_compactOpenSeminorm`.
- **`WithSeminorms`, polynormability, and fundamental systems for `C(X, E)`**:
  - `ContinuousMap.withSeminorms_compactOpenSeminorm`: for any generating family `p` on `E`
    (`WithSeminorms p`), the family `(K, i) ↦ compactOpenSeminorm K (p i) _` generates the
    compact-open topology on `C(X, E)`.
  - `ContinuousMap.withSeminorms_allContinuousSeminorms`: specialization to all continuous
    seminorms on a `PolynormableSpace 𝕜 E`, yielding `ContinuousMap.polynormableSpace`.
  - `ContinuousMap.isFundamentalSeminormSystem_compactOpenSeminorm` and
    `ContinuousMap.isFundamentalSeminormSystem_allContinuousSeminorms`: directed generating
    families and all continuous seminorms produce fundamental systems of seminorms on `C(X, E)`.
- **Hausdorffness, compact exhaustions, Fréchet property, and fixed-support spaces**:
  - `ContinuousMap.compactOpenSeminorm_eq_zero_iff`,
    `ContinuousMap.eq_zero_of_forall_compactOpenSeminorm_eq_zero`: separation of points for
    `T2Space E`.
  - `ContinuousMap.withSeminorms_compactExhaustion`: countable generating family on `C(X, E)`
    from a `CompactExhaustion X` and `WithSeminorms (p : ℕ → Seminorm 𝕜 E)`.
  - `ContinuousMap.isFrechetSpace` and `ContinuousMap.isFrechetSpace_of_weaklyLocallyCompact`:
    Fréchet structure on `C(X, E)` when `X` is compactly coherent with a compact exhaustion and
    `E` is a Fréchet space.
  - `ContinuousMapSupportedIn.withSeminorms_compactOpenSeminorm`: for compact `K`, the single
    compact set `K` generates the topology of `ContinuousMapSupportedIn X (K : Set X) E`.
- **Strict countable locally convex inductive limit structure of `C_c(X, E)`**:
  - `CompactlySupportedContinuousMap.exists_continuous_seminorm_extension_exhaustion`:
    extension of continuous seminorms from `ContinuousMapSupportedIn X (K n) E` to `C_c(X, E)`
    with `inductiveTopology X E` via `StrictInductiveLimit.exists_continuous_seminorm_extension`.
  - `CompactlySupportedContinuousMap.isEmbedding_toCompactlySupported_exhaustion`,
    `CompactlySupportedContinuousMap.isClosedEmbedding_toCompactlySupported_exhaustion`,
    `CompactlySupportedContinuousMap.t2Space_inductiveTopology_exhaustion`: direct connection of
    `inductiveTopology X E` along a `CompactExhaustion` to `StrictInductiveLimit`.
  - `ContinuousMap.isFrechetSpace_real_complex`: concrete non-vacuity witness that `C(ℝ, ℂ)` is a
    nontrivial Fréchet space over `ℂ`.

## Source correspondence

- Bourbaki, *Topological Vector Spaces*, Ch. III, §1 and Section C.5.1, eq. (C.5.1.2).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped CompactlySupported NNReal

noncomputable section

/-! ### Section 1: Compact-open seminorms on `C(X, E)` for locally convex targets -/

namespace ContinuousMap

section BddAbove

variable {𝕜 X E : Type*} [SeminormedRing 𝕜] [TopologicalSpace X]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- On a compact set `K`, `x ↦ ν (f x)` is bounded above for any continuous seminorm `ν` and
continuous map `f : C(X, E)`. -/
theorem bddAbove_range_seminorm_comp (K : Compacts X) (ν : Seminorm 𝕜 E) (hν : Continuous ν)
    (f : C(X, E)) : BddAbove (Set.range fun x : K ↦ ν (f x)) := by
  have hcomp : IsCompact (Set.range fun x : K ↦ ν (f x)) :=
    isCompact_range (hν.comp (f.continuous.comp continuous_subtype_val))
  exact hcomp.bddAbove

end BddAbove

section CompactOpenSeminormDef

variable {𝕜 X E : Type*} [SeminormedRing 𝕜] [TopologicalSpace X]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul 𝕜 E]

/-- The compact-open seminorm `q_{K, ν}(f) := ⨆ x : K, ν (f x)` on `C(X, E)` associated to a
compact subset `K : Compacts X` and a continuous seminorm `ν : Seminorm 𝕜 E`. -/
def compactOpenSeminorm (K : Compacts X) (ν : Seminorm 𝕜 E) (hν : Continuous ν) :
    Seminorm 𝕜 C(X, E) where
  toFun f := ⨆ x : K, ν (f x)
  map_zero' := by
    simp only [coe_zero, Pi.zero_apply, map_zero]
    exact Real.iSup_const_zero
  add_le' f g := by
    rcases isEmpty_or_nonempty K with hE | hNE
    · simp
    · refine ciSup_le fun x ↦ ?_
      have h1 : ν (f x) ≤ ⨆ y : K, ν (f y) :=
        le_ciSup (bddAbove_range_seminorm_comp K ν hν f) x
      have h2 : ν (g x) ≤ ⨆ y : K, ν (g y) :=
        le_ciSup (bddAbove_range_seminorm_comp K ν hν g) x
      exact (map_add_le_add ν (f x) (g x)).trans (add_le_add h1 h2)
  neg' f := by
    simp only [coe_neg, Pi.neg_apply, map_neg_eq_map]
  smul' c f := by
    simp only [coe_smul, Pi.smul_apply, map_smul_eq_mul]
    rw [← Real.mul_iSup_of_nonneg (norm_nonneg c)]

/-- Definitional formula for `compactOpenSeminorm`. -/
theorem compactOpenSeminorm_def (K : Compacts X) (ν : Seminorm 𝕜 E) (hν : Continuous ν) :
    (compactOpenSeminorm K ν hν : C(X, E) → ℝ) = fun f ↦ ⨆ x : K, ν (f x) := rfl

@[simp, grind =]
theorem compactOpenSeminorm_apply (K : Compacts X) (ν : Seminorm 𝕜 E) (hν : Continuous ν)
    (f : C(X, E)) : compactOpenSeminorm K ν hν f = ⨆ x : K, ν (f x) := rfl

/-- `compactOpenSeminorm K ν hν f` is always nonnegative. -/
theorem compactOpenSeminorm_apply_nonneg (K : Compacts X) (ν : Seminorm 𝕜 E) (hν : Continuous ν)
    (f : C(X, E)) : 0 ≤ compactOpenSeminorm K ν hν f :=
  apply_nonneg (compactOpenSeminorm K ν hν) f

/-- Pointwise domination on `K`: `ν (f x) ≤ compactOpenSeminorm K ν hν f` for every `x ∈ K`. -/
theorem apply_le_compactOpenSeminorm {K : Compacts X} {ν : Seminorm 𝕜 E} (hν : Continuous ν)
    (f : C(X, E)) {x : X} (hx : x ∈ K) :
    ν (f x) ≤ compactOpenSeminorm K ν hν f :=
  le_ciSup (bddAbove_range_seminorm_comp K ν hν f) ⟨x, hx⟩

/-- Closed-ball characterization of `compactOpenSeminorm` for `0 ≤ C`. -/
theorem compactOpenSeminorm_le_iff {K : Compacts X} {ν : Seminorm 𝕜 E} (hν : Continuous ν)
    {f : C(X, E)} {C : ℝ} (hC : 0 ≤ C) :
    compactOpenSeminorm K ν hν f ≤ C ↔ ∀ x ∈ K, ν (f x) ≤ C := by
  constructor
  · intro h x hx
    exact (apply_le_compactOpenSeminorm hν f hx).trans h
  · intro h
    rcases isEmpty_or_nonempty K with hE | hNE
    · simpa [compactOpenSeminorm_apply] using hC
    · exact ciSup_le fun x ↦ h x.1 x.2

/-- Strict-inequality characterization of `compactOpenSeminorm` for `0 < r`. -/
theorem compactOpenSeminorm_lt_iff {K : Compacts X} {ν : Seminorm 𝕜 E} (hν : Continuous ν)
    {f : C(X, E)} {r : ℝ} (hr : 0 < r) :
    compactOpenSeminorm K ν hν f < r ↔ ∀ x ∈ K, ν (f x) < r := by
  constructor
  · intro h x hx
    exact (apply_le_compactOpenSeminorm hν f hx).trans_lt h
  · intro h
    rcases (K : Set X).eq_empty_or_nonempty with hE | hNE
    · have : IsEmpty K := Set.isEmpty_coe_sort.mpr hE
      simpa [compactOpenSeminorm_apply] using hr
    · obtain ⟨x₀, hx₀K, hx₀max⟩ :=
        K.isCompact.exists_isMaxOn hNE (hν.comp f.continuous).continuousOn
      have hle : compactOpenSeminorm K ν hν f ≤ ν (f x₀) :=
        (compactOpenSeminorm_le_iff hν (apply_nonneg ν (f x₀))).mpr fun x hx ↦ hx₀max hx
      exact hle.trans_lt (h x₀ hx₀K)

/-- Over an empty compact set, `compactOpenSeminorm` vanishes identically. -/
theorem compactOpenSeminorm_eq_zero_of_empty {K : Compacts X} (hK : (K : Set X) = ∅)
    (ν : Seminorm 𝕜 E) (hν : Continuous ν) (f : C(X, E)) :
    compactOpenSeminorm K ν hν f = 0 := by
  have : IsEmpty K := Set.isEmpty_coe_sort.mpr hK
  simp [compactOpenSeminorm_apply]

/-- Over `⊥ : Compacts X`, `compactOpenSeminorm` is the zero seminorm. -/
@[simp, grind =]
theorem compactOpenSeminorm_bot (ν : Seminorm 𝕜 E) (hν : Continuous ν) :
    compactOpenSeminorm (⊥ : Compacts X) ν hν = 0 := by
  ext f
  exact compactOpenSeminorm_eq_zero_of_empty rfl ν hν f

/-- Over a singleton `{x} : Compacts X`, `compactOpenSeminorm` evaluates to `ν (f x)`. -/
@[grind =]
theorem compactOpenSeminorm_singleton (x : X) (ν : Seminorm 𝕜 E) (hν : Continuous ν)
    (f : C(X, E)) : compactOpenSeminorm ({x} : Compacts X) ν hν f = ν (f x) := by
  apply le_antisymm
  · rw [compactOpenSeminorm_le_iff hν (apply_nonneg ν (f x))]
    intro y hy
    have hyx : y = x := hy
    rw [hyx]
  · exact apply_le_compactOpenSeminorm hν f (Set.mem_singleton x)

/-- Monotonicity of `compactOpenSeminorm` in both the compact set `K` and the seminorm `ν`. -/
theorem compactOpenSeminorm_mono {K₁ K₂ : Compacts X} (hK : K₁ ≤ K₂)
    {ν₁ ν₂ : Seminorm 𝕜 E} (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂) (hν : ν₁ ≤ ν₂) :
    compactOpenSeminorm K₁ ν₁ hν₁ ≤ compactOpenSeminorm K₂ ν₂ hν₂ := by
  intro f
  rw [compactOpenSeminorm_le_iff hν₁ (compactOpenSeminorm_apply_nonneg K₂ ν₂ hν₂ f)]
  intro x hx
  exact (hν (f x)).trans (apply_le_compactOpenSeminorm hν₂ f (hK hx))

/-- Supremum law for `compactOpenSeminorm` under union of compact sets. -/
theorem compactOpenSeminorm_sup_left (K₁ K₂ : Compacts X) (ν : Seminorm 𝕜 E) (hν : Continuous ν) :
    compactOpenSeminorm (K₁ ⊔ K₂) ν hν =
      compactOpenSeminorm K₁ ν hν ⊔ compactOpenSeminorm K₂ ν hν := by
  ext f
  simp only [Seminorm.sup_apply]
  refine le_antisymm ?_ (max_le
    (compactOpenSeminorm_mono le_sup_left hν hν le_rfl f)
    (compactOpenSeminorm_mono le_sup_right hν hν le_rfl f))
  rw [compactOpenSeminorm_le_iff hν
    (le_max_of_le_left (compactOpenSeminorm_apply_nonneg K₁ ν hν f))]
  rintro x (hx | hx)
  · exact (apply_le_compactOpenSeminorm hν f hx).trans (le_max_left _ _)
  · exact (apply_le_compactOpenSeminorm hν f hx).trans (le_max_right _ _)

/-- Supremum law for `compactOpenSeminorm` under binary supremum of seminorms. -/
theorem compactOpenSeminorm_sup_right (K : Compacts X) {ν₁ ν₂ : Seminorm 𝕜 E}
    (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂) :
    compactOpenSeminorm K (ν₁ ⊔ ν₂) (hν₁.max hν₂) =
      compactOpenSeminorm K ν₁ hν₁ ⊔ compactOpenSeminorm K ν₂ hν₂ := by
  ext f
  simp only [Seminorm.sup_apply]
  refine le_antisymm ?_ (max_le
    (compactOpenSeminorm_mono le_rfl hν₁ (hν₁.max hν₂) le_sup_left f)
    (compactOpenSeminorm_mono le_rfl hν₂ (hν₁.max hν₂) le_sup_right f))
  rw [compactOpenSeminorm_le_iff (hν₁.max hν₂)
    (le_max_of_le_left (compactOpenSeminorm_apply_nonneg K ν₁ hν₁ f))]
  intro x hx
  simp only [Seminorm.sup_apply]
  exact max_le
    ((apply_le_compactOpenSeminorm hν₁ f hx).trans (le_max_left _ _))
    ((apply_le_compactOpenSeminorm hν₂ f hx).trans (le_max_right _ _))

/-- Open `r`-ball around `0` for `compactOpenSeminorm K ν hν` equals the compact-open set
`{f : C(X, E) | MapsTo f K (ν.ball 0 r)}`. -/
theorem compactOpenSeminorm_ball_zero_eq (K : Compacts X) (ν : Seminorm 𝕜 E) (hν : Continuous ν)
    {r : ℝ} (hr : 0 < r) :
    (compactOpenSeminorm K ν hν).ball 0 r =
      {f : C(X, E) | MapsTo f (K : Set X) (ν.ball 0 r)} := by
  ext f
  simp only [Seminorm.mem_ball_zero, compactOpenSeminorm_lt_iff hν hr, Set.mem_ofPred_eq, MapsTo,
    SetLike.mem_coe]

/-- Continuity of `compactOpenSeminorm K ν hν` with respect to the compact-open topology on
`C(X, E)`. -/
@[fun_prop]
theorem continuous_compactOpenSeminorm (K : Compacts X) (ν : Seminorm 𝕜 E) (hν : Continuous ν) :
    Continuous (compactOpenSeminorm K ν hν) := by
  refine Seminorm.continuous_of_forall fun r hr ↦ ?_
  rw [compactOpenSeminorm_ball_zero_eq K ν hν hr]
  have hopen : IsOpen (ν.ball 0 r) := by
    rw [Seminorm.ball_zero_eq]
    exact isOpen_lt hν continuous_const
  exact (isOpen_setOfPred_mapsTo K.isCompact hopen).mem_nhds fun x _ ↦ by
    simp [hr]

end CompactOpenSeminormDef

/-! ### Section 2: `WithSeminorms`, polynormability, and fundamental systems for `C(X, E)` -/

section WithSeminormsCompactOpen

variable {𝕜 X E ι : Type*} [NormedField 𝕜] [TopologicalSpace X]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul 𝕜 E]

/-- **Generating seminorm family for `C(X, E)`**: if `p : SeminormFamily 𝕜 E ι` generates the
topology of `E` (`WithSeminorms p`), then the family
`(K, i) ↦ compactOpenSeminorm K (p i) (hp.continuous_seminorm i)` generates the compact-open
topology on `C(X, E)`. -/
theorem withSeminorms_compactOpenSeminorm {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) :
    WithSeminorms
      (fun Ki : Compacts X × ι ↦
        compactOpenSeminorm Ki.1 (p Ki.2) (hp.continuous_seminorm Ki.2)) := by
  classical
  let q : SeminormFamily 𝕜 C(X, E) (Compacts X × ι) :=
    fun Ki ↦ compactOpenSeminorm Ki.1 (p Ki.2) (hp.continuous_seminorm Ki.2)
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun Ki ↦ ?_
    rw [← Filter.tendsto_iff_comap]
    exact (continuous_compactOpenSeminorm Ki.1 (p Ki.2)
      (hp.continuous_seminorm Ki.2)).tendsto' 0 0 (map_zero _)
  · intro U hU
    have hbasis := hp.hasBasis_zero_ball.nhds_continuousMapConst (X := X)
    change U ∈ 𝓝 (ContinuousMap.const X (0 : E)) at hU
    obtain ⟨⟨Kset, ⟨s, r⟩⟩, ⟨hKcomp, hr⟩, hsub⟩ := hbasis.mem_iff.mp hU
    let K : Compacts X := ⟨Kset, hKcomp⟩
    let S : Finset (Compacts X × ι) := s.image (fun i ↦ (K, i))
    have hmem : (S.sup q).ball 0 r ∈ ⨅ Ki, (𝓝 0).comap (q Ki) := by
      rw [← q.filter_eq_iInf]
      exact q.moduleFilterBasis.toFilterBasis.mem_filter_of_mem (q.basisSets_mem S hr)
    refine Filter.mem_of_superset hmem fun f hf ↦ hsub ?_
    intro x hx
    rw [Seminorm.mem_ball_zero] at hf ⊢
    refine Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_
    have hle : q (K, i) f ≤ (S.sup q) f :=
      (Finset.le_sup (f := q) (Finset.mem_image_of_mem _ hi)) f
    exact (apply_le_compactOpenSeminorm (hp.continuous_seminorm i) f hx).trans_lt (hle.trans_lt hf)

/-- For any polynormable space `E`, the family of all compact-open seminorms
`(K, ν) ↦ compactOpenSeminorm K ν.1 ν.2`, indexed by
`Compacts X × {ν : Seminorm 𝕜 E // Continuous ν}`, generates the compact-open topology on
`C(X, E)`. -/
theorem withSeminorms_allContinuousSeminorms [PolynormableSpace 𝕜 E] :
    WithSeminorms
      (fun Kν : Compacts X × {ν : Seminorm 𝕜 E // Continuous ν} ↦
        compactOpenSeminorm Kν.1 Kν.2.1 Kν.2.2) := by
  simpa using withSeminorms_compactOpenSeminorm (X := X) (PolynormableSpace.withSeminorms 𝕜 E)

/-- For any polynormable space `E` over a normed field `𝕜`, `C(X, E)` with the compact-open
topology is a `PolynormableSpace 𝕜 C(X, E)`. (Provided as a theorem to avoid conflicting with
`TauCeti`'s normed-target instance `ContinuousMap.instPolynormableSpace`.) -/
theorem polynormableSpace [PolynormableSpace 𝕜 E] :
    PolynormableSpace 𝕜 C(X, E) :=
  (withSeminorms_allContinuousSeminorms (𝕜 := 𝕜) (X := X) (E := E)).toPolynormableSpace

end WithSeminormsCompactOpen

section FundamentalSystem

variable {𝕜 X E ι : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul 𝕜 E]

/-- If `p : SeminormFamily 𝕜 E ι` is a directed nonempty family with `WithSeminorms p`, then the
compact-open seminorm family `(K, i) ↦ compactOpenSeminorm K (p i) _` is a fundamental system of
seminorms on `C(X, E)`. -/
theorem isFundamentalSeminormSystem_compactOpenSeminorm [Nonempty ι]
    {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) (hdir : Directed (· ≤ ·) p) :
    IsFundamentalSeminormSystem
      (fun Ki : Compacts X × ι ↦
        compactOpenSeminorm Ki.1 (p Ki.2) (hp.continuous_seminorm Ki.2)) := by
  have : Nonempty (Compacts X × ι) := ⟨(⊥, Classical.arbitrary ι)⟩
  refine (withSeminorms_compactOpenSeminorm (X := X) hp).isFundamentalSeminormSystem ?_
  rintro ⟨K₁, i₁⟩ ⟨K₂, i₂⟩
  obtain ⟨i, hi₁, hi₂⟩ := hdir i₁ i₂
  exact ⟨(K₁ ⊔ K₂, i),
    compactOpenSeminorm_mono le_sup_left
      (hp.continuous_seminorm i₁) (hp.continuous_seminorm i) hi₁,
    compactOpenSeminorm_mono le_sup_right
      (hp.continuous_seminorm i₂) (hp.continuous_seminorm i) hi₂⟩

/-- For any polynormable space `E` over a nontrivially normed field `𝕜`, the family of all
compact-open seminorms `(K, ν) ↦ compactOpenSeminorm K ν.1 ν.2` is a fundamental system of
seminorms on `C(X, E)` (directed via `K₁ ⊔ K₂` and `ν₁ ⊔ ν₂`). -/
theorem isFundamentalSeminormSystem_allContinuousSeminorms [PolynormableSpace 𝕜 E] :
    IsFundamentalSeminormSystem
      (fun Kν : Compacts X × {ν : Seminorm 𝕜 E // Continuous ν} ↦
        compactOpenSeminorm Kν.1 Kν.2.1 Kν.2.2) := by
  have : Nonempty {ν : Seminorm 𝕜 E // Continuous ν} := ⟨⟨0, continuous_const⟩⟩
  have hdir : Directed (· ≤ ·) (fun ν : {ν : Seminorm 𝕜 E // Continuous ν} ↦ ν.1) := by
    rintro ⟨ν₁, hν₁⟩ ⟨ν₂, hν₂⟩
    exact ⟨⟨ν₁ ⊔ ν₂, hν₁.max hν₂⟩, le_sup_left, le_sup_right⟩
  simpa using isFundamentalSeminormSystem_compactOpenSeminorm (X := X)
    (PolynormableSpace.withSeminorms 𝕜 E) hdir

end FundamentalSystem

/-! ### Section 3: Separation, compact exhaustions, and Fréchet structure on `C(X, E)` -/

section SeparationAndFrechet

section Separation

variable {𝕜 X E : Type*} [NormedField 𝕜] [TopologicalSpace X]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul 𝕜 E]

/-- `compactOpenSeminorm K ν hν f = 0` if and only if `ν (f x) = 0` for every `x ∈ K`. -/
theorem compactOpenSeminorm_eq_zero_iff (K : Compacts X) (ν : Seminorm 𝕜 E) (hν : Continuous ν)
    (f : C(X, E)) :
    compactOpenSeminorm K ν hν f = 0 ↔ ∀ x ∈ K, ν (f x) = 0 := by
  constructor
  · intro h x hx
    exact le_antisymm ((apply_le_compactOpenSeminorm hν f hx).trans_eq h) (apply_nonneg ν (f x))
  · intro h
    refine le_antisymm ?_ (compactOpenSeminorm_apply_nonneg K ν hν f)
    rw [compactOpenSeminorm_le_iff hν le_rfl]
    intro x hx
    exact (h x hx).le

/-- Separation of points by compact-open seminorms when `E` is Hausdorff and has a generating
seminorm family `p`. -/
theorem eq_zero_of_forall_compactOpenSeminorm_eq_zero {ι : Type*} [T2Space E]
    {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) {f : C(X, E)}
    (hf : ∀ (K : Compacts X) (i : ι),
      compactOpenSeminorm K (p i) (hp.continuous_seminorm i) f = 0) :
    f = 0 := by
  ext x
  by_contra hne
  obtain ⟨i, hi⟩ := hp.separating_of_T1 (f x) hne
  have h0 := hf ({x} : Compacts X) i
  rw [compactOpenSeminorm_singleton] at h0
  exact hi h0

end Separation

section Exhaustion

variable {𝕜 X E : Type*} [NormedField 𝕜] [TopologicalSpace X]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul 𝕜 E]

/-- Given a `CompactExhaustion` `K` of `X` and a countable generating family
`p : ℕ → Seminorm 𝕜 E` (`WithSeminorms p`), the countable family
`(n, m) ↦ compactOpenSeminorm ⟨K n, K.isCompact n⟩ (p m) _` generates the compact-open topology
on `C(X, E)`. -/
theorem withSeminorms_compactExhaustion (K : CompactExhaustion X)
    {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) :
    WithSeminorms
      (fun nm : ℕ × ℕ ↦
        compactOpenSeminorm ⟨K nm.1, K.isCompact nm.1⟩ (p nm.2) (hp.continuous_seminorm nm.2)) := by
  have hfull := withSeminorms_compactOpenSeminorm (X := X) hp
  refine hfull.congr ?_ ?_
  · rintro ⟨n, m⟩
    exact ⟨{(⟨K n, K.isCompact n⟩, m)}, 1, by simp⟩
  · rintro ⟨L, m⟩
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact L.isCompact
    refine ⟨{(n, m)}, 1, fun f ↦ ?_⟩
    simpa only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply] using
      compactOpenSeminorm_mono (K₁ := L) (K₂ := ⟨K n, K.isCompact n⟩) hn
        (hp.continuous_seminorm m) (hp.continuous_seminorm m) le_rfl f

end Exhaustion

section Frechet

variable {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
  [CompactlyCoherentSpace X] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsUniformAddGroup E] [ContinuousConstSMul 𝕜 E]

/-- **Fréchet structure on `C(X, E)`**: if `X` is compactly coherent and admits a
`CompactExhaustion`, and `E` is a Fréchet space over `𝕜`, then `C(X, E)` with the compact-open
topology (and compact-convergence uniformity) is a Fréchet space over `𝕜`. -/
theorem isFrechetSpace (K : CompactExhaustion X) [hE : IsFrechetSpace 𝕜 E] :
    IsFrechetSpace 𝕜 C(X, E) := by
  have : T2Space E := hE.t2Space
  have : CompleteSpace E := hE.completeSpace
  obtain ⟨p, _, hp⟩ := hE.exists_monotone_nat
  exact IsFrechetSpace.of_withSeminorms (withSeminorms_compactExhaustion K hp)

/-- **Fréchet structure on `C(X, E)` for weakly locally compact σ-compact domains**: if `X` is
weakly locally compact and σ-compact and `E` is a Fréchet space over `𝕜`, then `C(X, E)` is a
Fréchet space over `𝕜`. -/
theorem isFrechetSpace_of_weaklyLocallyCompact [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] [IsFrechetSpace 𝕜 E] :
    IsFrechetSpace 𝕜 C(X, E) :=
  isFrechetSpace (CompactExhaustion.choice X)

end Frechet

end SeparationAndFrechet

end ContinuousMap

/-! ### Section 4: `WithSeminorms` on fixed-support spaces `ContinuousMapSupportedIn X K E` -/

namespace ContinuousMapSupportedIn

section LinearToContinuousMap

/-- The canonical inclusion `ContinuousMapSupportedIn X K E →ₗ[𝕜] C(X, E)` as a `𝕜`-linear map. -/
def toContinuousMapLM (𝕜 : Type*) [Semiring 𝕜] {X : Type*} (K : Set X) {E : Type*}
    [TopologicalSpace X] [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] :
    ContinuousMapSupportedIn X K E →ₗ[𝕜] C(X, E) where
  toFun f := f.toContinuousMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end LinearToContinuousMap

section LinearToContinuousMapSimp

variable {𝕜 X E : Type*} [Semiring 𝕜] [TopologicalSpace X]
  [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] [Module 𝕜 E]
  [ContinuousConstSMul 𝕜 E]

@[simp, grind =]
theorem toContinuousMapLM_apply (K : Set X) (f : ContinuousMapSupportedIn X K E) :
    toContinuousMapLM 𝕜 K f = f.toContinuousMap := rfl

end LinearToContinuousMapSimp

section WithSeminormsSupportedIn

variable {𝕜 X E ι : Type*} [NormedField 𝕜] [TopologicalSpace X]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul 𝕜 E]

/-- **Generating seminorms on `ContinuousMapSupportedIn X (K : Set X) E`**: for a compact set
`K : Compacts X` and a generating seminorm family `p : SeminormFamily 𝕜 E ι` on `E`, the single
compact set `K` suffices—the pulled-back family
`i ↦ (ContinuousMap.compactOpenSeminorm K (p i) _).comp (toContinuousMapLM 𝕜 (K : Set X))`
generates the topology on `ContinuousMapSupportedIn X (K : Set X) E`. -/
theorem withSeminorms_compactOpenSeminorm (K : Compacts X)
    {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) :
    WithSeminorms
      (fun i : ι ↦
        (ContinuousMap.compactOpenSeminorm K (p i) (hp.continuous_seminorm i)).comp
          (toContinuousMapLM 𝕜 (K : Set X))) := by
  have hco := ContinuousMap.withSeminorms_compactOpenSeminorm (X := X) hp
  have hind : WithSeminorms
      (SeminormFamily.comp
        (fun Ki : Compacts X × ι ↦
          ContinuousMap.compactOpenSeminorm Ki.1 (p Ki.2) (hp.continuous_seminorm Ki.2))
        (toContinuousMapLM 𝕜 (K : Set X))) :=
    (LinearMap.isInducing_iff_withSeminorms_comp hco
      (toContinuousMapLM 𝕜 (K : Set X))).mp isEmbedding_toContinuousMap.isInducing
  refine hind.congr ?_ ?_
  · intro i
    exact ⟨{(K, i)}, 1, by simp [SeminormFamily.comp_apply]⟩
  · rintro ⟨L, i⟩
    refine ⟨{i}, 1, fun f ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, SeminormFamily.comp_apply, Seminorm.comp_apply,
      LinearMap.id_apply, toContinuousMapLM_apply]
    rw [ContinuousMap.compactOpenSeminorm_le_iff (hp.continuous_seminorm i)
      (ContinuousMap.compactOpenSeminorm_apply_nonneg K (p i) (hp.continuous_seminorm i) _)]
    intro x _
    by_cases hxK : x ∈ (K : Set X)
    · exact ContinuousMap.apply_le_compactOpenSeminorm (hp.continuous_seminorm i)
        f.toContinuousMap hxK
    · have hfx : f.toContinuousMap x = 0 := f.apply_eq_zero_of_notMem hxK
      rw [hfx, map_zero]
      exact ContinuousMap.compactOpenSeminorm_apply_nonneg K (p i) (hp.continuous_seminorm i) _

/-- For any compact `K : Compacts X` and any polynormable space `E` over `𝕜`,
`ContinuousMapSupportedIn X (K : Set X) E` is polynormable over `𝕜`. -/
theorem polynormableSpace (K : Compacts X) [PolynormableSpace 𝕜 E] :
    PolynormableSpace 𝕜 (ContinuousMapSupportedIn X (K : Set X) E) :=
  (withSeminorms_compactOpenSeminorm K (PolynormableSpace.withSeminorms 𝕜 E)).toPolynormableSpace

end WithSeminormsSupportedIn

end ContinuousMapSupportedIn

/-! ### Section 5: Strict countable locally convex inductive limit structure of `C_c(X, E)` -/

namespace CompactlySupportedContinuousMap

section ExhaustionHelpers

variable {𝕜 X E : Type*} [RCLike 𝕜] [TopologicalSpace X]
  [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E]

private def exhaustionBond (K : CompactExhaustion X) (n : ℕ) :
    ContinuousMapSupportedIn X (K n) E →ₗ[𝕜] ContinuousMapSupportedIn X (K (n + 1)) E :=
  ContinuousMapSupportedIn.extendOfSubset 𝕜 (K.subset_succ n)

private lemma isInducing_exhaustionBond (K : CompactExhaustion X) (n : ℕ) :
    Topology.IsInducing (exhaustionBond (𝕜 := 𝕜) (E := E) K n) :=
  (ContinuousMapSupportedIn.isEmbedding_extendOfSubset 𝕜 (K.subset_succ n)).isInducing

private def exhaustionIncl [T2Space X] (K : CompactExhaustion X) (n : ℕ) :
    ContinuousMapSupportedIn X (K n) E →ₗ[𝕜] C_c(X, E) :=
  ContinuousMapSupportedIn.toCompactlySupported 𝕜 ⟨K n, K.isCompact n⟩

private lemma exhaustionIncl_comp_bond [T2Space X] (K : CompactExhaustion X) (n : ℕ) :
    (exhaustionIncl (𝕜 := 𝕜) (E := E) K (n + 1)).comp (exhaustionBond K n) =
      exhaustionIncl K n := by
  ext f x
  rfl

private lemma injective_exhaustionIncl [T2Space X] (K : CompactExhaustion X) (n : ℕ) :
    Function.Injective (exhaustionIncl (𝕜 := 𝕜) (E := E) K n) :=
  ContinuousMapSupportedIn.toCompactlySupported_injective 𝕜 ⟨K n, K.isCompact n⟩

private lemma exhaustion_cover [T2Space X] (K : CompactExhaustion X) (f : C_c(X, E)) :
    ∃ (n : ℕ) (g : ContinuousMapSupportedIn X (K n) E),
      exhaustionIncl (𝕜 := 𝕜) (E := E) K n g = f := by
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
  refine ⟨n, ⟨f.toContinuousMap, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hn h)⟩,
    ?_⟩
  ext x
  rfl

end ExhaustionHelpers

section StrictInductiveLimitExhaustion

open scoped ComplexOrder

variable {𝕜 X E : Type*} [RCLike 𝕜] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

omit [T2Space X] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E] in
private lemma isScalarTower_compactlySupported : IsScalarTower ℝ 𝕜 C_c(X, E) :=
  ⟨fun r c f ↦ CompactlySupportedContinuousMap.ext fun x ↦ smul_assoc r c (f x)⟩

/-- **Seminorm extension from fixed-support stages to `C_c(X, E)`**: for a Hausdorff space `X`
admitting a `CompactExhaustion` `K` and a locally convex space `E` over `𝕜` (`[RCLike 𝕜]`), every
continuous `𝕜`-seminorm `p₀` on `ContinuousMapSupportedIn X (K n₀) E` extends to a continuous
`𝕜`-seminorm `P` on `C_c(X, E)` equipped with `inductiveTopology X E`. -/
theorem exists_continuous_seminorm_extension_exhaustion (K : CompactExhaustion X) (n₀ : ℕ)
    {p₀ : Seminorm 𝕜 (ContinuousMapSupportedIn X (K n₀) E)} (hp₀ : Continuous p₀) :
    let _ := inductiveTopology X E
    ∃ P : Seminorm 𝕜 C_c(X, E),
      Continuous P ∧
        P.comp (ContinuousMapSupportedIn.toCompactlySupported 𝕜 ⟨K n₀, K.isCompact n₀⟩) = p₀ := by
  have : IsScalarTower ℝ 𝕜 C_c(X, E) := isScalarTower_compactlySupported
  rw [inductiveTopology_eq_exhaustion K]
  exact StrictInductiveLimit.exists_continuous_seminorm_extension
    (𝕜 := 𝕜) (E := fun n ↦ ContinuousMapSupportedIn X (K n) E)
    (exhaustionBond K) (isInducing_exhaustionBond K) (exhaustionIncl K)
    (exhaustionIncl_comp_bond K) (injective_exhaustionIncl K) (exhaustion_cover K) n₀ hp₀

/-- Direct strict-inductive-limit embedding of each exhaustion stage `C(X, K n₀; E)` into
`C_c(X, E)` with `inductiveTopology X E`. -/
theorem isEmbedding_toCompactlySupported_exhaustion (K : CompactExhaustion X) (n₀ : ℕ) :
    @Topology.IsEmbedding (ContinuousMapSupportedIn X (K n₀) E) C_c(X, E)
      inferInstance (inductiveTopology X E)
      (ContinuousMapSupportedIn.toCompactlySupported 𝕜 ⟨K n₀, K.isCompact n₀⟩) := by
  have : IsScalarTower ℝ 𝕜 C_c(X, E) := isScalarTower_compactlySupported
  rw [inductiveTopology_eq_exhaustion K]
  exact StrictInductiveLimit.isEmbedding_inclusions
    (𝕜 := 𝕜) (E := fun n ↦ ContinuousMapSupportedIn X (K n) E)
    (exhaustionBond K) (isInducing_exhaustionBond K) (exhaustionIncl K)
    (exhaustionIncl_comp_bond K) (injective_exhaustionIncl K) (exhaustion_cover K) n₀

/-- Direct strict-inductive-limit closed embedding of each exhaustion stage `C(X, K n₀; E)` into
`C_c(X, E)` with `inductiveTopology X E` when `E` is Hausdorff. -/
theorem isClosedEmbedding_toCompactlySupported_exhaustion [T2Space E] (K : CompactExhaustion X)
    (n₀ : ℕ) :
    @Topology.IsClosedEmbedding (ContinuousMapSupportedIn X (K n₀) E) C_c(X, E)
      inferInstance (inductiveTopology X E)
      (ContinuousMapSupportedIn.toCompactlySupported 𝕜 ⟨K n₀, K.isCompact n₀⟩) := by
  have : IsScalarTower ℝ 𝕜 C_c(X, E) := isScalarTower_compactlySupported
  rw [inductiveTopology_eq_exhaustion K]
  exact StrictInductiveLimit.isClosedEmbedding_inclusions
    (𝕜 := 𝕜) (E := fun n ↦ ContinuousMapSupportedIn X (K n) E)
    (exhaustionBond K) (isInducing_exhaustionBond K)
    (fun n ↦ (ContinuousMapSupportedIn.isClosedEmbedding_extendOfSubset 𝕜
      (K.subset_succ n)).isClosed_range)
    (exhaustionIncl K) (exhaustionIncl_comp_bond K) (injective_exhaustionIncl K)
    (exhaustion_cover K) n₀

/-- Hausdorffness of `C_c(X, E)` with `inductiveTopology X E` via the strict countable inductive
limit along a `CompactExhaustion` `K`. -/
theorem t2Space_inductiveTopology_exhaustion [T2Space E] (K : CompactExhaustion X) :
    @T2Space C_c(X, E) (inductiveTopology X E) := by
  rw [inductiveTopology_eq_exhaustion K]
  exact StrictInductiveLimit.t2Space (𝕜 := ℝ) (E := fun n ↦ ContinuousMapSupportedIn X (K n) E)
    (exhaustionBond K) (isInducing_exhaustionBond K) (exhaustionIncl K)
    (exhaustionIncl_comp_bond K) (injective_exhaustionIncl K) (exhaustion_cover K)

end StrictInductiveLimitExhaustion

end CompactlySupportedContinuousMap

/-! ### Section 6: Concrete non-vacuity witnesses -/

namespace ContinuousMap

/-- Positive intended-domain non-vacuity witness: `C(ℝ, ℂ)` is a nontrivial Fréchet space over `ℂ`.
-/
theorem isFrechetSpace_real_complex : Nontrivial C(ℝ, ℂ) ∧ IsFrechetSpace ℂ C(ℝ, ℂ) := by
  have : IsFrechetSpace ℂ ℂ := IsFrechetSpace.of_normed
  refine ⟨⟨0, ContinuousMap.const ℝ (1 : ℂ), fun h ↦ ?_⟩,
    isFrechetSpace_of_weaklyLocallyCompact⟩
  have h0 := congrArg (fun f : C(ℝ, ℂ) ↦ f 0) h
  simp at h0

/-- Concrete witness evaluating `compactOpenSeminorm` on `C(ℝ, ℂ)` with `K = [0, 1]` and the
norm seminorm on `ℂ`: on `f(x) = 1`, `compactOpenSeminorm [0, 1] ‖·‖ f = 1`. -/
theorem compactOpenSeminorm_Icc_real_complex_one :
    compactOpenSeminorm (⟨Set.Icc (0 : ℝ) 1, isCompact_Icc⟩ : Compacts ℝ)
      (normSeminorm ℂ ℂ) continuous_norm (ContinuousMap.const ℝ (1 : ℂ)) = 1 := by
  apply le_antisymm
  · rw [compactOpenSeminorm_le_iff continuous_norm zero_le_one]
    intro x _
    simp
  · simpa using apply_le_compactOpenSeminorm
      (K := (⟨Set.Icc (0 : ℝ) 1, isCompact_Icc⟩ : Compacts ℝ))
      (ν := normSeminorm ℂ ℂ) continuous_norm (ContinuousMap.const ℝ (1 : ℂ))
      (x := (0 : ℝ)) (Set.left_mem_Icc.mpr zero_le_one)

end ContinuousMap

namespace CompactlySupportedContinuousMap

/-- Concrete witness that the strict countable inductive limit topology on `C_c(ℝ, ℂ)` via a
compact exhaustion is Hausdorff and admits continuous seminorm extension from every stage. -/
theorem t2Space_inductiveTopology_real_complex :
    @T2Space C_c(ℝ, ℂ) (inductiveTopology ℝ ℂ) :=
  t2Space_inductiveTopology_exhaustion (CompactExhaustion.choice ℝ)

end CompactlySupportedContinuousMap
