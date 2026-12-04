module

public import TauCeti.Topology.Grassmannian.Infinite
public import PaperLib.Topology.Grassmannian.GeodesicMetric
public import PaperLib.Topology.Grassmannian.RankPadding

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The Doubly Infinite Grassmannian and Ye–Lim Subspace Metrics

For a field `𝕜`, this module defines the **doubly infinite Grassmannian**
`Grassmannian.DoublyInfinite 𝕜`, representing the disjoint union
`⨆ k : ℕ, TauCeti.infiniteGrassmannian 𝕜 k` of all finite-dimensional subspaces of the countable
coordinate space `ℕ →₀ 𝕜`, together with the canonical embeddings `ofFinite` and `ofSubmodule`.

Over `𝕜` satisfying `RCLike 𝕜` (`ℝ` or `ℂ`), this module develops:

1. **Principal angles and premetrics** on `DoublyInfinite 𝕜`: `principalAngles : ℕ → ℝ`
   (ascending in `[0, π / 2]` for `i < min X.dim Y.dim` and `0` thereafter), `chordalPremetric`,
   `grassmannPremetric`, and `procrustesPremetric`, together with symmetry, unitary/orthogonal
   invariance on common ambient spaces, and the zero-premetric characterization
   `premetric X Y = 0 ↔ X.toSubmodule ≤ Y.toSubmodule ∨ Y.toSubmodule ≤ X.toSubmodule`
   (Ye and Lim, 2016, Lemma 13).
2. **Dimension-agnostic Grassmannian metrics** on `DoublyInfinite 𝕜`: `chordalDist`,
   `grassmannDist`, and `procrustesDist` (matching the normalized Ye–Lim Table 2 convention
   `d_π(V, U) = √(|k - l| + 2 ∑ sin^2(θ_i / 2)) = (1 / √2) * finiteProcrustesDist (pad V) (pad U)`),
   their unified squared decomposition `d_*^2 = δ_*^2 + α_*^2 * |dim X - dim Y|`, full
   metric-space axioms (proved directly via `Grassmannian.padToRank` from the equal-rank finite
   Grassmannian metrics), unitary and orthogonal invariance, and the `MetricSpace` wrappers
   `WithChordal`, `WithGrassmann`, and `WithProcrustes`.
3. **Concrete witnesses** over `ℝ` establishing nontriviality and exact distance evaluations for
   both orthogonal equal-dimension subspaces and nested subspaces of differing dimensions.

## Main declarations

* `Grassmannian.DoublyInfinite`, `DoublyInfinite.toSubmodule`, `DoublyInfinite.ext`,
  `DoublyInfinite.ofFinite`, `DoublyInfinite.ofSubmodule`, `DoublyInfinite.exists_common_ambient`
* `Grassmannian.DoublyInfinite.principalAngles`, `principalAngles_ofFinite`,
  `principalAngles_eq_zero_iff`
* `Grassmannian.DoublyInfinite.chordalPremetric`, `grassmannPremetric`, `procrustesPremetric`,
  `chordalPremetric_eq_zero_iff`, `grassmannPremetric_eq_zero_iff`,
  `procrustesPremetric_eq_zero_iff`
* `Grassmannian.DoublyInfinite.chordalDist`, `grassmannDist`, `procrustesDist`,
  `chordalDist_triangle`, `grassmannDist_triangle`, `procrustesDist_triangle`,
  `chordalDist_eq_zero_iff`, `grassmannDist_eq_zero_iff`, `procrustesDist_eq_zero_iff`
* `Grassmannian.DoublyInfinite.WithChordal`, `WithGrassmann`, `WithProcrustes`,
  `instMetricSpaceWithChordal`, `instMetricSpaceWithGrassmann`, `instMetricSpaceWithProcrustes`
-/

public section

open Module Set TauCeti TauCeti.finiteGrassmannian
open scoped InnerProductSpace Matrix

namespace Grassmannian

/-! ### 1. Carrier: the doubly infinite Grassmannian -/

/-- The doubly infinite Grassmannian `Gr(∞, ∞)` over a field `𝕜`: the disjoint union over `k : ℕ`
of all `k`-dimensional subspaces of the countable coordinate space `ℕ →₀ 𝕜`. -/
structure DoublyInfinite (𝕜 : Type*) [Field 𝕜] where
  /-- Dimension of the finite-dimensional subspace. -/
  dim : ℕ
  /-- The `dim`-dimensional subspace in `TauCeti.infiniteGrassmannian 𝕜 dim`. -/
  plane : TauCeti.infiniteGrassmannian 𝕜 dim

namespace DoublyInfinite

section Carrier

variable {𝕜 : Type*} [Field 𝕜]

/-- Underlying finite-dimensional `𝕜`-subspace of `ℕ →₀ 𝕜`. -/
def toSubmodule (X : DoublyInfinite 𝕜) : Submodule 𝕜 (ℕ →₀ 𝕜) :=
  X.plane.1

/-- Definitional equation for `DoublyInfinite.toSubmodule`. -/
theorem toSubmodule_def (X : DoublyInfinite 𝕜) : X.toSubmodule = X.plane.1 := by rfl

/-- The cardinal rank of `X.toSubmodule` equals `X.dim`. -/
theorem rank_toSubmodule (X : DoublyInfinite 𝕜) : Module.rank 𝕜 X.toSubmodule = X.dim :=
  X.plane.2

/-- Every point of `DoublyInfinite 𝕜` represents a finite-dimensional subspace of `ℕ →₀ 𝕜`. -/
instance instFiniteDimensionalToSubmodule (X : DoublyInfinite 𝕜) :
    FiniteDimensional 𝕜 X.toSubmodule := by
  obtain ⟨N, V, hV⟩ := TauCeti.infiniteGrassmannian.exists_toInfinite_eq X.plane
  have hsub : X.toSubmodule = V.1.map (Finsupp.coordinateInclusion N) := by
    rw [toSubmodule_def, ← hV, TauCeti.finiteGrassmannian.coe_toInfinite]
  rw [hsub]
  infer_instance

/-- The finite dimension `finrank` of `X.toSubmodule` equals `X.dim`. -/
@[simp]
theorem finrank_toSubmodule (X : DoublyInfinite 𝕜) : Module.finrank 𝕜 X.toSubmodule = X.dim := by
  have h := X.rank_toSubmodule
  rw [← Module.finrank_eq_rank] at h
  exact Nat.cast_injective h

/-- Two points of `DoublyInfinite 𝕜` coincide if and only if their underlying subspaces of
`ℕ →₀ 𝕜` coincide. -/
@[ext]
theorem ext {X Y : DoublyInfinite 𝕜} (h : X.toSubmodule = Y.toSubmodule) : X = Y := by
  cases X with | mk d₁ p₁ =>
  cases Y with | mk d₂ p₂ =>
  have hsub : p₁.1 = p₂.1 := h
  have hd : d₁ = d₂ := by
    have hr : (d₁ : Cardinal) = (d₂ : Cardinal) := by
      rw [← p₁.2, ← p₂.2, hsub]
    exact Nat.cast_injective hr
  subst hd
  congr 1
  exact Subtype.ext hsub

/-- Canonical embedding of a finite Grassmannian `Gr_k(𝕜^N)` into `DoublyInfinite 𝕜`. -/
noncomputable def ofFinite {k N : ℕ} (V : finiteGrassmannian 𝕜 k N) : DoublyInfinite 𝕜 :=
  ⟨k, V.toInfinite⟩

/-- Definitional equation for `DoublyInfinite.ofFinite`. -/
theorem ofFinite_def {k N : ℕ} (V : finiteGrassmannian 𝕜 k N) :
    ofFinite V = ⟨k, V.toInfinite⟩ := by rfl

/-- Dimension of `ofFinite V`. -/
@[simp]
theorem dim_ofFinite {k N : ℕ} (V : finiteGrassmannian 𝕜 k N) : (ofFinite V).dim = k := by rfl

/-- Underlying subspace of `ofFinite V`. -/
@[simp]
theorem toSubmodule_ofFinite {k N : ℕ} (V : finiteGrassmannian 𝕜 k N) :
    (ofFinite V).toSubmodule = V.1.map (Finsupp.coordinateInclusion N) := by
  rw [toSubmodule_def, ofFinite_def, TauCeti.finiteGrassmannian.coe_toInfinite]

/-- Ambient inclusion preserves the image in `DoublyInfinite 𝕜`. -/
@[simp]
theorem ofFinite_ambientInclusion {k N M : ℕ} (h : N ≤ M) (V : finiteGrassmannian 𝕜 k N) :
    ofFinite (ambientInclusion h V) = ofFinite V := by
  apply ext
  change (toInfinite (ambientInclusion h V)).1 = (toInfinite V).1
  rw [toInfinite_ambientInclusion]

/-- Ambient stabilization preserves the image in `DoublyInfinite 𝕜`. -/
@[simp]
theorem ofFinite_ambientStabilization {k N : ℕ} (V : finiteGrassmannian 𝕜 k N) :
    ofFinite (ambientStabilization V) = ofFinite V := by
  rw [← ambientInclusion_succ, ofFinite_ambientInclusion]

/-- `ofFinite` is injective on each finite Grassmannian `Gr_k(𝕜^N)`. -/
theorem ofFinite_injective (k N : ℕ) :
    Function.Injective (ofFinite (𝕜 := 𝕜) (k := k) (N := N)) := by
  intro V W h
  have hsub : (ofFinite V).toSubmodule = (ofFinite W).toSubmodule := congrArg toSubmodule h
  rw [toSubmodule_ofFinite, toSubmodule_ofFinite] at hsub
  exact Subtype.ext (Submodule.map_injective_of_injective
    (Finsupp.coordinateInclusion_injective N) hsub)

/-- Injectivity equivalence for `ofFinite`. -/
@[simp]
theorem ofFinite_inj {k N : ℕ} {V W : finiteGrassmannian 𝕜 k N} :
    ofFinite V = ofFinite W ↔ V = W :=
  (ofFinite_injective k N).eq_iff

/-- Inclusion of underlying subspaces of `ofFinite` representatives on a common ambient space
coincides with inclusion of the finite-dimensional subspaces. -/
theorem toSubmodule_ofFinite_le_iff {k l N : ℕ} {V : finiteGrassmannian 𝕜 k N}
    {W : finiteGrassmannian 𝕜 l N} :
    (ofFinite V).toSubmodule ≤ (ofFinite W).toSubmodule ↔ V.1 ≤ W.1 := by
  rw [toSubmodule_ofFinite, toSubmodule_ofFinite]
  constructor
  · intro h x hx
    have hx' : Finsupp.coordinateInclusion N x ∈ W.1.map (Finsupp.coordinateInclusion N) :=
      h ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx'
    rwa [Finsupp.coordinateInclusion_injective N hyx] at hy
  · exact Submodule.map_mono

/-- Canonical embedding of any subspace of `Fin N → 𝕜` into `DoublyInfinite 𝕜`. -/
noncomputable def ofSubmodule {N : ℕ} (V : Submodule 𝕜 (Fin N → 𝕜)) : DoublyInfinite 𝕜 :=
  ofFinite (⟨V, rfl⟩ : finiteGrassmannian 𝕜 (Module.finrank 𝕜 V) N)

/-- Definitional equation for `DoublyInfinite.ofSubmodule`. -/
theorem ofSubmodule_def {N : ℕ} (V : Submodule 𝕜 (Fin N → 𝕜)) :
    ofSubmodule V = ofFinite (⟨V, rfl⟩ : finiteGrassmannian 𝕜 (Module.finrank 𝕜 V) N) := by rfl

/-- Dimension of `ofSubmodule V`. -/
@[simp]
theorem dim_ofSubmodule {N : ℕ} (V : Submodule 𝕜 (Fin N → 𝕜)) :
    (ofSubmodule V).dim = Module.finrank 𝕜 V := by rfl

/-- Underlying subspace of `ofSubmodule V`. -/
@[simp]
theorem toSubmodule_ofSubmodule {N : ℕ} (V : Submodule 𝕜 (Fin N → 𝕜)) :
    (ofSubmodule V).toSubmodule = V.map (Finsupp.coordinateInclusion N) := by
  rw [ofSubmodule_def, toSubmodule_ofFinite]

/-- `ofSubmodule` is injective on all subspaces of `Fin N → 𝕜`. -/
theorem ofSubmodule_injective (N : ℕ) :
    Function.Injective (ofSubmodule (𝕜 := 𝕜) (N := N)) := by
  intro U V h
  have hsub : (ofSubmodule U).toSubmodule = (ofSubmodule V).toSubmodule := congrArg toSubmodule h
  rw [toSubmodule_ofSubmodule, toSubmodule_ofSubmodule] at hsub
  exact Submodule.map_injective_of_injective (Finsupp.coordinateInclusion_injective N) hsub

/-- Injectivity equivalence for `ofSubmodule`. -/
@[simp]
theorem ofSubmodule_inj {N : ℕ} {U V : Submodule 𝕜 (Fin N → 𝕜)} :
    ofSubmodule U = ofSubmodule V ↔ U = V :=
  (ofSubmodule_injective N).eq_iff

/-- Every point of `DoublyInfinite 𝕜` lies in the image of some finite Grassmannian. -/
theorem exists_ofFinite_eq (X : DoublyInfinite 𝕜) :
    ∃ (N : ℕ) (V : finiteGrassmannian 𝕜 X.dim N), ofFinite V = X := by
  obtain ⟨N, V, hV⟩ := TauCeti.infiniteGrassmannian.exists_toInfinite_eq X.plane
  exact ⟨N, V, ext (by change (toInfinite V).1 = X.plane.1; rw [hV])⟩

/-- Any two points of `DoublyInfinite 𝕜` admit finite-Grassmannian representatives in a common
ambient coordinate space `𝕜^N`. -/
theorem exists_common_ambient (X Y : DoublyInfinite 𝕜) :
    ∃ (N : ℕ) (V : finiteGrassmannian 𝕜 X.dim N) (W : finiteGrassmannian 𝕜 Y.dim N),
      ofFinite V = X ∧ ofFinite W = Y := by
  obtain ⟨N₁, V₁, hV₁⟩ := exists_ofFinite_eq X
  obtain ⟨N₂, W₂, hW₂⟩ := exists_ofFinite_eq Y
  refine ⟨max N₁ N₂, ambientInclusion (le_max_left N₁ N₂) V₁,
    ambientInclusion (le_max_right N₁ N₂) W₂, ?_, ?_⟩
  · rw [ofFinite_ambientInclusion, hV₁]
  · rw [ofFinite_ambientInclusion, hW₂]

/-- Any three points of `DoublyInfinite 𝕜` admit finite-Grassmannian representatives in a common
ambient coordinate space `𝕜^N`. -/
theorem exists_common_ambient_three (X Y Z : DoublyInfinite 𝕜) :
    ∃ (N : ℕ) (V : finiteGrassmannian 𝕜 X.dim N) (W : finiteGrassmannian 𝕜 Y.dim N)
      (U : finiteGrassmannian 𝕜 Z.dim N),
      ofFinite V = X ∧ ofFinite W = Y ∧ ofFinite U = Z := by
  obtain ⟨N₁, V₁, hV₁⟩ := exists_ofFinite_eq X
  obtain ⟨N₂, W₂, hW₂⟩ := exists_ofFinite_eq Y
  obtain ⟨N₃, U₃, hU₃⟩ := exists_ofFinite_eq Z
  let N := max N₁ (max N₂ N₃)
  refine ⟨N, ambientInclusion (le_max_left _ _) V₁,
    ambientInclusion ((le_max_left _ _).trans (le_max_right _ _)) W₂,
    ambientInclusion ((le_max_right _ _).trans (le_max_right _ _)) U₃, ?_, ?_, ?_⟩
  · rw [ofFinite_ambientInclusion, hV₁]
  · rw [ofFinite_ambientInclusion, hW₂]
  · rw [ofFinite_ambientInclusion, hU₃]

end Carrier

/-! ### 2. Principal angles, premetrics, and Ye–Lim metrics -/

section Metrics

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma principalCosines_ambientInclusion {k l N M : ℕ} (h : N ≤ M)
    (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N) :
    (ambientInclusion h V).toEuclidean.principalCosines (ambientInclusion h W).toEuclidean =
      V.toEuclidean.principalCosines W.toEuclidean := by
  rw [ambientInclusion_eq_mapLinearIsometry, ambientInclusion_eq_mapLinearIsometry,
    toEuclidean_mapLinearIsometry, toEuclidean_mapLinearIsometry,
    Submodule.principalCosines_map_linearIsometry]

private lemma principalCosines_eq_of_ofFinite_eq {k l N₁ N₂ : ℕ}
    {V₁ : finiteGrassmannian 𝕜 k N₁} {W₁ : finiteGrassmannian 𝕜 l N₁}
    {V₂ : finiteGrassmannian 𝕜 k N₂} {W₂ : finiteGrassmannian 𝕜 l N₂}
    (hV : ofFinite V₁ = ofFinite V₂) (hW : ofFinite W₁ = ofFinite W₂) :
    V₁.toEuclidean.principalCosines W₁.toEuclidean =
      V₂.toEuclidean.principalCosines W₂.toEuclidean := by
  let M := max N₁ N₂
  have hV' : ambientInclusion (le_max_left N₁ N₂) V₁ = ambientInclusion (le_max_right N₁ N₂) V₂ :=
    ofFinite_injective k M (by rw [ofFinite_ambientInclusion, ofFinite_ambientInclusion, hV])
  have hW' : ambientInclusion (le_max_left N₁ N₂) W₁ = ambientInclusion (le_max_right N₁ N₂) W₂ :=
    ofFinite_injective l M (by rw [ofFinite_ambientInclusion, ofFinite_ambientInclusion, hW])
  rw [← principalCosines_ambientInclusion (le_max_left N₁ N₂) V₁ W₁,
    ← principalCosines_ambientInclusion (le_max_right N₁ N₂) V₂ W₂, hV', hW']

/-- Ascending principal angles `θ_0 ≤ θ_1 ≤ … ≤ θ_{min(k, l) - 1}` in `[0, π / 2]` between two
subspaces `X, Y : DoublyInfinite 𝕜`, extended by `0` for `i ≥ min X.dim Y.dim`. -/
noncomputable def principalAngles (X Y : DoublyInfinite 𝕜) (i : ℕ) : ℝ :=
  if i < min X.dim Y.dim then
    let h := exists_common_ambient X Y
    let V := Classical.choose (Classical.choose_spec h)
    let W := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    Real.arccos (V.toEuclidean.principalCosines W.toEuclidean i)
  else 0

/-- Evaluation of `principalAngles` for `i < min k l` on any common finite-Grassmannian
representatives. -/
theorem principalAngles_ofFinite {k l N : ℕ} (V : finiteGrassmannian 𝕜 k N)
    (W : finiteGrassmannian 𝕜 l N) {i : ℕ} (hi : i < min k l) :
    principalAngles (ofFinite V) (ofFinite W) i =
      Real.arccos (V.toEuclidean.principalCosines W.toEuclidean i) := by
  unfold principalAngles
  have hi' : i < min (ofFinite V).dim (ofFinite W).dim := by
    simpa only [dim_ofFinite] using hi
  simp only [hi', ↓reduceIte]
  set h := exists_common_ambient (ofFinite V) (ofFinite W)
  set V₀ := Classical.choose (Classical.choose_spec h)
  set W₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  rw [principalCosines_eq_of_ofFinite_eq hspec.1 hspec.2]
  rfl

/-- Principal angles vanish for indices `i ≥ min X.dim Y.dim`. -/
theorem principalAngles_of_min_le (X Y : DoublyInfinite 𝕜) {i : ℕ} (hi : min X.dim Y.dim ≤ i) :
    principalAngles X Y i = 0 := by
  unfold principalAngles
  have hnot : ¬(i < min X.dim Y.dim) := Nat.not_lt.mpr hi
  simp only [hnot, ↓reduceIte]

/-- Principal angles are nonnegative. -/
theorem principalAngles_nonneg (X Y : DoublyInfinite 𝕜) (i : ℕ) :
    0 ≤ principalAngles X Y i := by
  unfold principalAngles
  split_ifs
  · exact Real.arccos_nonneg _
  · exact le_rfl

/-- Principal angles are at most `π / 2`. -/
theorem principalAngles_le_pi_div_two (X Y : DoublyInfinite 𝕜) (i : ℕ) :
    principalAngles X Y i ≤ Real.pi / 2 := by
  by_cases hi : i < min X.dim Y.dim
  · obtain ⟨N, V, W, hV, hW⟩ := exists_common_ambient X Y
    rw [← hV, ← hW, principalAngles_ofFinite _ _ hi]
    exact Real.arccos_le_pi_div_two.mpr (V.toEuclidean.principalCosines_nonneg W.toEuclidean i)
  · rw [principalAngles_of_min_le X Y (Nat.le_of_not_lt hi)]
    linarith [Real.pi_pos]

/-- Principal angles lie in `[0, π / 2]`. -/
theorem principalAngles_mem_Icc (X Y : DoublyInfinite 𝕜) (i : ℕ) :
    principalAngles X Y i ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨principalAngles_nonneg X Y i, principalAngles_le_pi_div_two X Y i⟩

/-- Principal angles are monotone nondecreasing on `[0, min X.dim Y.dim)`. -/
theorem principalAngles_mono (X Y : DoublyInfinite 𝕜) {i j : ℕ}
    (hij : i ≤ j) (hj : j < min X.dim Y.dim) :
    principalAngles X Y i ≤ principalAngles X Y j := by
  obtain ⟨N, V, W, hV, hW⟩ := exists_common_ambient X Y
  rw [← hV, ← hW, principalAngles_ofFinite _ _ (lt_of_le_of_lt hij hj),
    principalAngles_ofFinite _ _ hj]
  exact Real.arccos_le_arccos (V.toEuclidean.principalCosines_antitone W.toEuclidean hij)

/-- Symmetry of principal angles on `DoublyInfinite 𝕜`. -/
theorem principalAngles_comm (X Y : DoublyInfinite 𝕜) (i : ℕ) :
    principalAngles X Y i = principalAngles Y X i := by
  by_cases hi : i < min X.dim Y.dim
  · obtain ⟨N, V, W, hV, hW⟩ := exists_common_ambient X Y
    have hi' : i < min Y.dim X.dim := by rwa [min_comm]
    rw [← hV, ← hW, principalAngles_ofFinite _ _ hi, principalAngles_ofFinite _ _ hi',
      Submodule.principalCosines_comm]
  · have hi' : min Y.dim X.dim ≤ i := by rw [min_comm]; exact Nat.le_of_not_lt hi
    rw [principalAngles_of_min_le X Y (Nat.le_of_not_lt hi),
      principalAngles_of_min_le Y X hi']

/-- Principal angles of a subspace with itself all vanish. -/
@[simp]
theorem principalAngles_self (X : DoublyInfinite 𝕜) (i : ℕ) :
    principalAngles X X i = 0 := by
  by_cases hi : i < min X.dim X.dim
  · obtain ⟨N, V, hV⟩ := exists_ofFinite_eq X
    rw [← hV, principalAngles_ofFinite _ _ hi]
    have hi' : i < X.dim := by rwa [min_self] at hi
    have hcos := Submodule.cos_principalAngles_sub V.toEuclidean V.toEuclidean
      (by rw [V.finrank_toEuclidean]; exact hi')
    rw [Submodule.principalAngles_self, Finsupp.zero_apply, Real.cos_zero] at hcos
    rw [← hcos, Real.arccos_one]
  · exact principalAngles_of_min_le X X (Nat.le_of_not_lt hi)

/-- Principal angles on equal-dimension subspaces agree with `ascendingPrincipalAngles`. -/
theorem principalAngles_ofFinite_same_dim {k N : ℕ} (V W : finiteGrassmannian 𝕜 k N)
    (i : Fin k) :
    principalAngles (ofFinite V) (ofFinite W) i.1 = ascendingPrincipalAngles V W i := by
  rw [principalAngles_ofFinite V W (by rw [min_self]; exact i.2),
    ascendingPrincipalAngles_eq_arccos_principalCosines]

/-- Unitary invariance of principal angles on a common ambient space `𝕜^N`. -/
theorem principalAngles_unitaryGroup_smul {k l N : ℕ} (Q : Matrix.unitaryGroup (Fin N) 𝕜)
    (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N) (i : ℕ) :
    principalAngles (ofFinite (Q • V)) (ofFinite (Q • W)) i =
      principalAngles (ofFinite V) (ofFinite W) i := by
  by_cases hi : i < min k l
  · rw [principalAngles_ofFinite _ _ hi, principalAngles_ofFinite _ _ hi,
      ← mapLinearIsometryEquiv_unitary Q V, ← mapLinearIsometryEquiv_unitary Q W,
      mapLinearIsometryEquiv_apply, mapLinearIsometryEquiv_apply,
      toEuclidean_mapLinearIsometry, toEuclidean_mapLinearIsometry,
      Submodule.principalCosines_map_linearIsometry]
  · have hge : min k l ≤ i := Nat.le_of_not_lt hi
    rw [principalAngles_of_min_le _ _ (by simpa using hge),
      principalAngles_of_min_le _ _ (by simpa using hge)]

/-- Orthogonal invariance of principal angles on a common real ambient space `ℝ^N`. -/
theorem principalAngles_orthogonalGroup_smul {k l N : ℕ} (Q : Matrix.orthogonalGroup (Fin N) ℝ)
    (V : finiteGrassmannian ℝ k N) (W : finiteGrassmannian ℝ l N) (i : ℕ) :
    principalAngles (ofFinite (Q • V)) (ofFinite (Q • W)) i =
      principalAngles (ofFinite V) (ofFinite W) i :=
  principalAngles_unitaryGroup_smul Q V W i

/-- All principal angles between `X` and `Y` vanish if and only if one underlying subspace is
contained in the other (Ye–Lim, Lemma 13). -/
theorem principalAngles_eq_zero_iff {X Y : DoublyInfinite 𝕜} :
    (∀ i < min X.dim Y.dim, principalAngles X Y i = 0) ↔
      X.toSubmodule ≤ Y.toSubmodule ∨ Y.toSubmodule ≤ X.toSubmodule := by
  obtain ⟨N, V, W, hV, hW⟩ := exists_common_ambient X Y
  have hle_iff : ∀ {a b : ℕ} (A : finiteGrassmannian 𝕜 a N) (B : finiteGrassmannian 𝕜 b N),
      (∀ i < a, Real.arccos (A.toEuclidean.principalCosines B.toEuclidean i) = 0) ↔
        A.1 ≤ B.1 := by
    intro a b A B
    have hA : Module.finrank 𝕜 A.toEuclidean = a := A.finrank_toEuclidean
    constructor
    · intro h
      have hang : A.toEuclidean.principalAngles B.toEuclidean = 0 := by
        ext j
        by_cases hj : j < a
        · have hi : a - 1 - j < a := by omega
          have hsub := Submodule.principalAngles_sub_eq_arccos_principalCosines
            A.toEuclidean B.toEuclidean (i := a - 1 - j) (by rw [hA]; exact hi)
          have hidx : Module.finrank 𝕜 A.toEuclidean - 1 - (a - 1 - j) = j := by omega
          rw [hidx] at hsub
          rw [hsub, Finsupp.zero_apply]
          exact h (a - 1 - j) hi
        · rw [A.toEuclidean.principalAngles_of_finrank_le B.toEuclidean (by rw [hA]; omega),
            Finsupp.zero_apply]
      exact fun x hx ↦ TauCeti.finiteGrassmannian.mem_toEuclidean.mp
        (((Submodule.principalAngles_eq_zero_iff A.toEuclidean B.toEuclidean).mp hang)
          (TauCeti.finiteGrassmannian.mem_toEuclidean.mpr hx))
    · intro h i hi
      have hsubE : A.toEuclidean ≤ B.toEuclidean := fun x hx ↦
        TauCeti.finiteGrassmannian.mem_toEuclidean.mpr
          (h (TauCeti.finiteGrassmannian.mem_toEuclidean.mp hx))
      have hang : A.toEuclidean.principalAngles B.toEuclidean = 0 :=
        (Submodule.principalAngles_eq_zero_iff A.toEuclidean B.toEuclidean).mpr hsubE
      have hsub := Submodule.principalAngles_sub_eq_arccos_principalCosines
        A.toEuclidean B.toEuclidean (i := i) (by rw [hA]; exact hi)
      rw [← hsub, hang, Finsupp.zero_apply]
  rw [← hV, ← hW, toSubmodule_ofFinite_le_iff, toSubmodule_ofFinite_le_iff,
    dim_ofFinite, dim_ofFinite]
  rcases le_total X.dim Y.dim with hkl | hlk
  · rw [min_eq_left hkl]
    constructor
    · intro h
      left
      refine (hle_iff V W).mp fun i hi ↦ ?_
      have := h i hi
      rwa [principalAngles_ofFinite V W (by rw [min_eq_left hkl]; exact hi)] at this
    · rintro (hVW | hWV) i hi
      · rw [principalAngles_ofFinite V W (by rw [min_eq_left hkl]; exact hi)]
        exact (hle_iff V W).mpr hVW i hi
      · have heq : W.1 = V.1 :=
          Submodule.eq_of_le_of_finrank_le hWV (by rw [V.2, W.2]; exact hkl)
        rw [principalAngles_ofFinite V W (by rw [min_eq_left hkl]; exact hi)]
        exact (hle_iff V W).mpr heq.symm.le i hi
  · rw [min_eq_right hlk]
    constructor
    · intro h
      right
      refine (hle_iff W V).mp fun i hi ↦ ?_
      have := h i hi
      rw [principalAngles_ofFinite V W (by rw [min_eq_right hlk]; exact hi),
        Submodule.principalCosines_comm] at this
      exact this
    · rintro (hVW | hWV) i hi
      · have heq : V.1 = W.1 :=
          Submodule.eq_of_le_of_finrank_le hVW (by rw [V.2, W.2]; exact hlk)
        rw [principalAngles_ofFinite V W (by rw [min_eq_right hlk]; exact hi),
          Submodule.principalCosines_comm]
        exact (hle_iff W V).mpr heq.symm.le i hi
      · rw [principalAngles_ofFinite V W (by rw [min_eq_right hlk]; exact hi),
          Submodule.principalCosines_comm]
        exact (hle_iff W V).mpr hWV i hi

/-! #### Premetrics `δ_κ`, `δ_γ`, `δ_π` -/

/-- Chordal premetric `δ_κ(X, Y) = (∑_{i < min(k, l)} sin^2 θ_i)^{1/2}`. -/
noncomputable def chordalPremetric (X Y : DoublyInfinite 𝕜) : ℝ :=
  √(∑ i ∈ Finset.range (min X.dim Y.dim), Real.sin (principalAngles X Y i) ^ 2)

/-- Grassmann premetric `δ_γ(X, Y) = (∑_{i < min(k, l)} θ_i^2)^{1/2}`. -/
noncomputable def grassmannPremetric (X Y : DoublyInfinite 𝕜) : ℝ :=
  √(∑ i ∈ Finset.range (min X.dim Y.dim), principalAngles X Y i ^ 2)

/-- Procrustes premetric `δ_π(X, Y) = (2 ∑_{i < min(k, l)} sin^2 (θ_i / 2))^{1/2}`. -/
noncomputable def procrustesPremetric (X Y : DoublyInfinite 𝕜) : ℝ :=
  √(2 * ∑ i ∈ Finset.range (min X.dim Y.dim), Real.sin (principalAngles X Y i / 2) ^ 2)

/-- Definitional equation for `chordalPremetric`. -/
theorem chordalPremetric_def (X Y : DoublyInfinite 𝕜) :
    chordalPremetric X Y =
      √(∑ i ∈ Finset.range (min X.dim Y.dim), Real.sin (principalAngles X Y i) ^ 2) := by rfl

/-- Definitional equation for `grassmannPremetric`. -/
theorem grassmannPremetric_def (X Y : DoublyInfinite 𝕜) :
    grassmannPremetric X Y =
      √(∑ i ∈ Finset.range (min X.dim Y.dim), principalAngles X Y i ^ 2) := by rfl

/-- Definitional equation for `procrustesPremetric`. -/
theorem procrustesPremetric_def (X Y : DoublyInfinite 𝕜) :
    procrustesPremetric X Y =
      √(2 * ∑ i ∈ Finset.range (min X.dim Y.dim),
        Real.sin (principalAngles X Y i / 2) ^ 2) := by rfl

/-- Nonnegativity of `chordalPremetric`. -/
theorem chordalPremetric_nonneg (X Y : DoublyInfinite 𝕜) : 0 ≤ chordalPremetric X Y :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `grassmannPremetric`. -/
theorem grassmannPremetric_nonneg (X Y : DoublyInfinite 𝕜) : 0 ≤ grassmannPremetric X Y :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `procrustesPremetric`. -/
theorem procrustesPremetric_nonneg (X Y : DoublyInfinite 𝕜) : 0 ≤ procrustesPremetric X Y :=
  Real.sqrt_nonneg _

/-- Squared formula for `chordalPremetric`. -/
theorem sq_chordalPremetric (X Y : DoublyInfinite 𝕜) :
    chordalPremetric X Y ^ 2 =
      ∑ i ∈ Finset.range (min X.dim Y.dim), Real.sin (principalAngles X Y i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared formula for `grassmannPremetric`. -/
theorem sq_grassmannPremetric (X Y : DoublyInfinite 𝕜) :
    grassmannPremetric X Y ^ 2 =
      ∑ i ∈ Finset.range (min X.dim Y.dim), principalAngles X Y i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared formula for `procrustesPremetric`. -/
theorem sq_procrustesPremetric (X Y : DoublyInfinite 𝕜) :
    procrustesPremetric X Y ^ 2 =
      2 * ∑ i ∈ Finset.range (min X.dim Y.dim), Real.sin (principalAngles X Y i / 2) ^ 2 :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Symmetry of `chordalPremetric`. -/
theorem chordalPremetric_comm (X Y : DoublyInfinite 𝕜) :
    chordalPremetric X Y = chordalPremetric Y X := by
  simp only [chordalPremetric_def, min_comm X.dim Y.dim, principalAngles_comm X Y]

/-- Symmetry of `grassmannPremetric`. -/
theorem grassmannPremetric_comm (X Y : DoublyInfinite 𝕜) :
    grassmannPremetric X Y = grassmannPremetric Y X := by
  simp only [grassmannPremetric_def, min_comm X.dim Y.dim, principalAngles_comm X Y]

/-- Symmetry of `procrustesPremetric`. -/
theorem procrustesPremetric_comm (X Y : DoublyInfinite 𝕜) :
    procrustesPremetric X Y = procrustesPremetric Y X := by
  simp only [procrustesPremetric_def, min_comm X.dim Y.dim, principalAngles_comm X Y]

/-- Reflexivity of `chordalPremetric`. -/
@[simp]
theorem chordalPremetric_self (X : DoublyInfinite 𝕜) : chordalPremetric X X = 0 := by
  simp [chordalPremetric_def]

/-- Reflexivity of `grassmannPremetric`. -/
@[simp]
theorem grassmannPremetric_self (X : DoublyInfinite 𝕜) : grassmannPremetric X X = 0 := by
  simp [grassmannPremetric_def]

/-- Reflexivity of `procrustesPremetric`. -/
@[simp]
theorem procrustesPremetric_self (X : DoublyInfinite 𝕜) : procrustesPremetric X X = 0 := by
  simp [procrustesPremetric_def]

/-- Zero-premetric characterization for `chordalPremetric` (Ye–Lim, Lemma 13). -/
theorem chordalPremetric_eq_zero_iff {X Y : DoublyInfinite 𝕜} :
    chordalPremetric X Y = 0 ↔ X.toSubmodule ≤ Y.toSubmodule ∨ Y.toSubmodule ≤ X.toSubmodule := by
  rw [← principalAngles_eq_zero_iff, chordalPremetric_def,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h i hi
    have hsin : Real.sin (principalAngles X Y i) = 0 :=
      sq_eq_zero_iff.mp (h i (Finset.mem_range.mpr hi))
    have hmem := principalAngles_mem_Icc X Y i
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos, hmem.1])
      (by linarith [Real.pi_pos, hmem.2])).mp hsin
  · intro h i hi
    rw [h i (Finset.mem_range.mp hi), Real.sin_zero, zero_pow two_ne_zero]

/-- Zero-premetric characterization for `grassmannPremetric` (Ye–Lim, Lemma 13). -/
theorem grassmannPremetric_eq_zero_iff {X Y : DoublyInfinite 𝕜} :
    grassmannPremetric X Y = 0 ↔ X.toSubmodule ≤ Y.toSubmodule ∨ Y.toSubmodule ≤ X.toSubmodule := by
  rw [← principalAngles_eq_zero_iff, grassmannPremetric_def,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h i hi
    exact sq_eq_zero_iff.mp (h i (Finset.mem_range.mpr hi))
  · intro h i hi
    rw [h i (Finset.mem_range.mp hi), zero_pow two_ne_zero]

/-- Zero-premetric characterization for `procrustesPremetric` (Ye–Lim, Lemma 13). -/
theorem procrustesPremetric_eq_zero_iff {X Y : DoublyInfinite 𝕜} :
    procrustesPremetric X Y = 0 ↔
      X.toSubmodule ≤ Y.toSubmodule ∨ Y.toSubmodule ≤ X.toSubmodule := by
  rw [← principalAngles_eq_zero_iff, procrustesPremetric_def,
    Real.sqrt_eq_zero (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
    mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h i hi
    have hsin : Real.sin (principalAngles X Y i / 2) = 0 :=
      sq_eq_zero_iff.mp (h i (Finset.mem_range.mpr hi))
    have hmem := principalAngles_mem_Icc X Y i
    have h0 : principalAngles X Y i / 2 = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos, hmem.1])
        (by linarith [Real.pi_pos, hmem.2])).mp hsin
    linarith
  · intro h i hi
    rw [h i (Finset.mem_range.mp hi), zero_div, Real.sin_zero, zero_pow two_ne_zero]

/-! #### Dimension-agnostic Grassmannian metrics `d_κ`, `d_γ`, `d_π` -/

/-- Chordal metric on `DoublyInfinite 𝕜`:
`d_κ(X, Y) = √(|dim X - dim Y| + ∑_{i < min(k, l)} sin^2 θ_i)`. -/
noncomputable def chordalDist (X Y : DoublyInfinite 𝕜) : ℝ :=
  √(|(X.dim : ℝ) - Y.dim| +
    ∑ i ∈ Finset.range (min X.dim Y.dim), Real.sin (principalAngles X Y i) ^ 2)

/-- Grassmann geodesic metric on `DoublyInfinite 𝕜`:
`d_γ(X, Y) = √(|dim X - dim Y| * (π / 2)^2 + ∑_{i < min(k, l)} θ_i^2)`. -/
noncomputable def grassmannDist (X Y : DoublyInfinite 𝕜) : ℝ :=
  √(|(X.dim : ℝ) - Y.dim| * (Real.pi / 2) ^ 2 +
    ∑ i ∈ Finset.range (min X.dim Y.dim), principalAngles X Y i ^ 2)

/-- Normalized Procrustes metric on `DoublyInfinite 𝕜`:
`d_π(X, Y) = √(|dim X - dim Y| + 2 ∑_{i < min(k, l)} sin^2 (θ_i / 2))`.
This matches the Ye–Lim Table 2 normalization, equaling `(1 / √2)` times the equal-rank
Frobenius-Procrustes distance `TauCeti.finiteGrassmannian.procrustesDist` after rank padding. -/
noncomputable def procrustesDist (X Y : DoublyInfinite 𝕜) : ℝ :=
  √(|(X.dim : ℝ) - Y.dim| +
    2 * ∑ i ∈ Finset.range (min X.dim Y.dim), Real.sin (principalAngles X Y i / 2) ^ 2)

/-- Definitional equation for `chordalDist`. -/
theorem chordalDist_def (X Y : DoublyInfinite 𝕜) :
    chordalDist X Y =
      √(|(X.dim : ℝ) - Y.dim| +
        ∑ i ∈ Finset.range (min X.dim Y.dim), Real.sin (principalAngles X Y i) ^ 2) := by rfl

/-- Definitional equation for `grassmannDist`. -/
theorem grassmannDist_def (X Y : DoublyInfinite 𝕜) :
    grassmannDist X Y =
      √(|(X.dim : ℝ) - Y.dim| * (Real.pi / 2) ^ 2 +
        ∑ i ∈ Finset.range (min X.dim Y.dim), principalAngles X Y i ^ 2) := by rfl

/-- Definitional equation for `procrustesDist`. -/
theorem procrustesDist_def (X Y : DoublyInfinite 𝕜) :
    procrustesDist X Y =
      √(|(X.dim : ℝ) - Y.dim| +
        2 * ∑ i ∈ Finset.range (min X.dim Y.dim),
          Real.sin (principalAngles X Y i / 2) ^ 2) := by rfl

/-- Unified squared decomposition for `chordalDist`: `d_κ^2 = δ_κ^2 + |dim X - dim Y|`. -/
theorem sq_chordalDist_eq (X Y : DoublyInfinite 𝕜) :
    chordalDist X Y ^ 2 = chordalPremetric X Y ^ 2 + |(X.dim : ℝ) - Y.dim| := by
  rw [chordalDist_def, Real.sq_sqrt (add_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), sq_chordalPremetric, add_comm]

/-- Unified squared decomposition for `grassmannDist`:
`d_γ^2 = δ_γ^2 + (π / 2)^2 * |dim X - dim Y|`. -/
theorem sq_grassmannDist_eq (X Y : DoublyInfinite 𝕜) :
    grassmannDist X Y ^ 2 =
      grassmannPremetric X Y ^ 2 + (Real.pi / 2) ^ 2 * |(X.dim : ℝ) - Y.dim| := by
  rw [grassmannDist_def, Real.sq_sqrt (add_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), sq_grassmannPremetric]
  ring

/-- Unified squared decomposition for `procrustesDist`:
`d_π^2 = δ_π^2 + |dim X - dim Y|`. -/
theorem sq_procrustesDist_eq (X Y : DoublyInfinite 𝕜) :
    procrustesDist X Y ^ 2 = procrustesPremetric X Y ^ 2 + |(X.dim : ℝ) - Y.dim| := by
  rw [procrustesDist_def, Real.sq_sqrt (add_nonneg (abs_nonneg _)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))),
    sq_procrustesPremetric, add_comm]

/-- Nonnegativity of `chordalDist`. -/
theorem chordalDist_nonneg (X Y : DoublyInfinite 𝕜) : 0 ≤ chordalDist X Y :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `grassmannDist`. -/
theorem grassmannDist_nonneg (X Y : DoublyInfinite 𝕜) : 0 ≤ grassmannDist X Y :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `procrustesDist`. -/
theorem procrustesDist_nonneg (X Y : DoublyInfinite 𝕜) : 0 ≤ procrustesDist X Y :=
  Real.sqrt_nonneg _

/-- Reduction of `DoublyInfinite.chordalDist` to the equal-rank finite chordal metric via
`padToRank`. -/
theorem chordalDist_ofFinite_eq_padToRank {k l N r : ℕ} (hkr : k ≤ r) (hlr : l ≤ r)
    (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N) :
    chordalDist (ofFinite V) (ofFinite W) =
      TauCeti.finiteGrassmannian.chordalDist (padToRank hkr V) (padToRank hlr W) := by
  have hL := chordalDist_nonneg (ofFinite V) (ofFinite W)
  have hR := TauCeti.finiteGrassmannian.chordalDist_nonneg (padToRank hkr V) (padToRank hlr W)
  have hsq : chordalDist (ofFinite V) (ofFinite W) ^ 2 =
      TauCeti.finiteGrassmannian.chordalDist (padToRank hkr V) (padToRank hlr W) ^ 2 := by
    rw [sq_chordalDist_eq, sq_chordalPremetric, dim_ofFinite, dim_ofFinite,
      TauCeti.finiteGrassmannian.sq_chordalDist_eq_sum_sq_sin_ascendingPrincipalAngles,
      sum_comp_ascendingPrincipalAngles_padToRank hkr hlr V W (fun θ ↦ Real.sin θ ^ 2)
        (by simp), Real.sin_pi_div_two, one_pow, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [principalAngles_ofFinite V W (Finset.mem_range.mp hi)]
  nlinarith

/-- Reduction of `DoublyInfinite.grassmannDist` to the equal-rank finite Grassmann metric via
`padToRank`. -/
theorem grassmannDist_ofFinite_eq_padToRank {k l N r : ℕ} (hkr : k ≤ r) (hlr : l ≤ r)
    (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N) :
    grassmannDist (ofFinite V) (ofFinite W) =
      TauCeti.finiteGrassmannian.grassmannDist (padToRank hkr V) (padToRank hlr W) := by
  have hL := grassmannDist_nonneg (ofFinite V) (ofFinite W)
  have hR := TauCeti.finiteGrassmannian.grassmannDist_nonneg (padToRank hkr V) (padToRank hlr W)
  have hsq : grassmannDist (ofFinite V) (ofFinite W) ^ 2 =
      TauCeti.finiteGrassmannian.grassmannDist (padToRank hkr V) (padToRank hlr W) ^ 2 := by
    rw [sq_grassmannDist_eq, sq_grassmannPremetric, dim_ofFinite, dim_ofFinite,
      TauCeti.finiteGrassmannian.sq_grassmannDist_eq_sum_sq_ascendingPrincipalAngles,
      sum_comp_ascendingPrincipalAngles_padToRank hkr hlr V W (fun θ ↦ θ ^ 2) (by simp)]
    have hsum : ∑ i ∈ Finset.range (min k l), principalAngles (ofFinite V) (ofFinite W) i ^ 2 =
        ∑ i ∈ Finset.range (min k l),
          Real.arccos (V.toEuclidean.principalCosines W.toEuclidean i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [principalAngles_ofFinite V W (Finset.mem_range.mp hi)]
    rw [hsum]
    ring
  nlinarith

/-- Reduction of `DoublyInfinite.procrustesDist` to `(1 / √2)` times the equal-rank finite
Procrustes metric via `padToRank`. -/
theorem procrustesDist_ofFinite_eq_padToRank {k l N r : ℕ} (hkr : k ≤ r) (hlr : l ≤ r)
    (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N) :
    procrustesDist (ofFinite V) (ofFinite W) =
      TauCeti.finiteGrassmannian.procrustesDist (padToRank hkr V) (padToRank hlr W) / √2 := by
  have hL := procrustesDist_nonneg (ofFinite V) (ofFinite W)
  have hR : 0 ≤
      TauCeti.finiteGrassmannian.procrustesDist (padToRank hkr V) (padToRank hlr W) / √2 :=
    div_nonneg (TauCeti.finiteGrassmannian.procrustesDist_nonneg _ _) (Real.sqrt_nonneg _)
  have hsin : Real.sin (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq : procrustesDist (ofFinite V) (ofFinite W) ^ 2 =
      (TauCeti.finiteGrassmannian.procrustesDist (padToRank hkr V) (padToRank hlr W) / √2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num),
      TauCeti.finiteGrassmannian.sq_procrustesDist_eq_four_mul_sum_sq_sin_half,
      sq_procrustesDist_eq, sq_procrustesPremetric, dim_ofFinite, dim_ofFinite,
      sum_comp_ascendingPrincipalAngles_padToRank hkr hlr V W (fun θ ↦ Real.sin (θ / 2) ^ 2)
        (by simp), hsin]
    have hsum : ∑ i ∈ Finset.range (min k l),
        Real.sin (principalAngles (ofFinite V) (ofFinite W) i / 2) ^ 2 =
        ∑ i ∈ Finset.range (min k l),
          Real.sin (Real.arccos (V.toEuclidean.principalCosines W.toEuclidean i) / 2) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [principalAngles_ofFinite V W (Finset.mem_range.mp hi)]
    rw [hsum]
    ring
  nlinarith

private lemma sum_range_principalAngles_same_dim {k N : ℕ} (V W : finiteGrassmannian 𝕜 k N)
    (f : ℝ → ℝ) :
    ∑ i ∈ Finset.range k, f (principalAngles (ofFinite V) (ofFinite W) i) =
      ∑ i : Fin k, f (ascendingPrincipalAngles V W i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ f (principalAngles (ofFinite V) (ofFinite W) i)) k]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [principalAngles_ofFinite_same_dim V W i]

/-- On equal-rank subspaces, `DoublyInfinite.chordalDist` coincides with
`TauCeti.finiteGrassmannian.chordalDist`. -/
theorem chordalDist_ofFinite_same_dim {k N : ℕ} (V W : finiteGrassmannian 𝕜 k N) :
    chordalDist (ofFinite V) (ofFinite W) = TauCeti.finiteGrassmannian.chordalDist V W := by
  have hL := chordalDist_nonneg (ofFinite V) (ofFinite W)
  have hR := TauCeti.finiteGrassmannian.chordalDist_nonneg V W
  have hsq : chordalDist (ofFinite V) (ofFinite W) ^ 2 =
      TauCeti.finiteGrassmannian.chordalDist V W ^ 2 := by
    rw [sq_chordalDist_eq, sq_chordalPremetric, dim_ofFinite, dim_ofFinite, sub_self, abs_zero,
      add_zero, min_self,
      TauCeti.finiteGrassmannian.sq_chordalDist_eq_sum_sq_sin_ascendingPrincipalAngles]
    exact sum_range_principalAngles_same_dim V W (fun θ ↦ Real.sin θ ^ 2)
  nlinarith

/-- On equal-rank subspaces, `DoublyInfinite.grassmannDist` coincides with
`TauCeti.finiteGrassmannian.grassmannDist`. -/
theorem grassmannDist_ofFinite_same_dim {k N : ℕ} (V W : finiteGrassmannian 𝕜 k N) :
    grassmannDist (ofFinite V) (ofFinite W) = TauCeti.finiteGrassmannian.grassmannDist V W := by
  have hL := grassmannDist_nonneg (ofFinite V) (ofFinite W)
  have hR := TauCeti.finiteGrassmannian.grassmannDist_nonneg V W
  have hsq : grassmannDist (ofFinite V) (ofFinite W) ^ 2 =
      TauCeti.finiteGrassmannian.grassmannDist V W ^ 2 := by
    rw [sq_grassmannDist_eq, sq_grassmannPremetric, dim_ofFinite, dim_ofFinite, sub_self, abs_zero,
      mul_zero, add_zero, min_self,
      TauCeti.finiteGrassmannian.sq_grassmannDist_eq_sum_sq_ascendingPrincipalAngles]
    exact sum_range_principalAngles_same_dim V W (fun θ ↦ θ ^ 2)
  nlinarith

/-- On equal-rank subspaces, `DoublyInfinite.procrustesDist` equals `(1 / √2)` times
`TauCeti.finiteGrassmannian.procrustesDist`. -/
theorem procrustesDist_ofFinite_same_dim {k N : ℕ} (V W : finiteGrassmannian 𝕜 k N) :
    procrustesDist (ofFinite V) (ofFinite W) =
      TauCeti.finiteGrassmannian.procrustesDist V W / √2 := by
  have hL := procrustesDist_nonneg (ofFinite V) (ofFinite W)
  have hR : 0 ≤ TauCeti.finiteGrassmannian.procrustesDist V W / √2 :=
    div_nonneg (TauCeti.finiteGrassmannian.procrustesDist_nonneg V W) (Real.sqrt_nonneg _)
  have hsq : procrustesDist (ofFinite V) (ofFinite W) ^ 2 =
      (TauCeti.finiteGrassmannian.procrustesDist V W / √2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), sq_procrustesDist_eq, sq_procrustesPremetric,
      dim_ofFinite, dim_ofFinite, sub_self, abs_zero, add_zero, min_self,
      TauCeti.finiteGrassmannian.sq_procrustesDist_eq_four_mul_sum_sq_sin_half,
      sum_range_principalAngles_same_dim V W (fun θ ↦ Real.sin (θ / 2) ^ 2)]
    ring
  nlinarith

/-- Reflexivity of `chordalDist`. -/
@[simp]
theorem chordalDist_self (X : DoublyInfinite 𝕜) : chordalDist X X = 0 := by
  have h := sq_chordalDist_eq X X
  rw [chordalPremetric_self, zero_pow two_ne_zero, sub_self, abs_zero, add_zero] at h
  exact sq_eq_zero_iff.mp h

/-- Reflexivity of `grassmannDist`. -/
@[simp]
theorem grassmannDist_self (X : DoublyInfinite 𝕜) : grassmannDist X X = 0 := by
  have h := sq_grassmannDist_eq X X
  rw [grassmannPremetric_self, zero_pow two_ne_zero, sub_self, abs_zero, mul_zero, add_zero] at h
  exact sq_eq_zero_iff.mp h

/-- Reflexivity of `procrustesDist`. -/
@[simp]
theorem procrustesDist_self (X : DoublyInfinite 𝕜) : procrustesDist X X = 0 := by
  have h := sq_procrustesDist_eq X X
  rw [procrustesPremetric_self, zero_pow two_ne_zero, sub_self, abs_zero, add_zero] at h
  exact sq_eq_zero_iff.mp h

/-- Symmetry of `chordalDist`. -/
theorem chordalDist_comm (X Y : DoublyInfinite 𝕜) : chordalDist X Y = chordalDist Y X := by
  have h1 := chordalDist_nonneg X Y
  have h2 := chordalDist_nonneg Y X
  have hsq : chordalDist X Y ^ 2 = chordalDist Y X ^ 2 := by
    rw [sq_chordalDist_eq, sq_chordalDist_eq, chordalPremetric_comm, abs_sub_comm]
  nlinarith

/-- Symmetry of `grassmannDist`. -/
theorem grassmannDist_comm (X Y : DoublyInfinite 𝕜) : grassmannDist X Y = grassmannDist Y X := by
  have h1 := grassmannDist_nonneg X Y
  have h2 := grassmannDist_nonneg Y X
  have hsq : grassmannDist X Y ^ 2 = grassmannDist Y X ^ 2 := by
    rw [sq_grassmannDist_eq, sq_grassmannDist_eq, grassmannPremetric_comm, abs_sub_comm]
  nlinarith

/-- Symmetry of `procrustesDist`. -/
theorem procrustesDist_comm (X Y : DoublyInfinite 𝕜) : procrustesDist X Y = procrustesDist Y X := by
  have h1 := procrustesDist_nonneg X Y
  have h2 := procrustesDist_nonneg Y X
  have hsq : procrustesDist X Y ^ 2 = procrustesDist Y X ^ 2 := by
    rw [sq_procrustesDist_eq, sq_procrustesDist_eq, procrustesPremetric_comm, abs_sub_comm]
  nlinarith

private lemma eq_of_dim_eq_and_le_or_le {X Y : DoublyInfinite 𝕜} (hdim : X.dim = Y.dim)
    (hle : X.toSubmodule ≤ Y.toSubmodule ∨ Y.toSubmodule ≤ X.toSubmodule) : X = Y := by
  rcases hle with hXY | hYX
  · exact ext (Submodule.eq_of_le_of_finrank_le hXY (by simp [hdim]))
  · exact ext (Submodule.eq_of_le_of_finrank_le hYX (by simp [hdim])).symm

/-- Definiteness of `chordalDist`: `chordalDist X Y = 0 ↔ X = Y`. -/
theorem chordalDist_eq_zero_iff {X Y : DoublyInfinite 𝕜} : chordalDist X Y = 0 ↔ X = Y := by
  constructor
  · intro h
    have hsq := sq_chordalDist_eq X Y
    rw [h, zero_pow two_ne_zero] at hsq
    have h1 : 0 ≤ chordalPremetric X Y ^ 2 := sq_nonneg _
    have h2 : 0 ≤ |(X.dim : ℝ) - Y.dim| := abs_nonneg _
    have hdim_abs : |(X.dim : ℝ) - Y.dim| = 0 := by linarith
    have hdim : X.dim = Y.dim :=
      Nat.cast_injective (sub_eq_zero.mp (abs_eq_zero.mp hdim_abs))
    have hpre : chordalPremetric X Y = 0 := sq_eq_zero_iff.mp (by linarith)
    exact eq_of_dim_eq_and_le_or_le hdim (chordalPremetric_eq_zero_iff.mp hpre)
  · rintro rfl; exact chordalDist_self X

/-- Definiteness of `grassmannDist`: `grassmannDist X Y = 0 ↔ X = Y`. -/
theorem grassmannDist_eq_zero_iff {X Y : DoublyInfinite 𝕜} : grassmannDist X Y = 0 ↔ X = Y := by
  constructor
  · intro h
    have hsq := sq_grassmannDist_eq X Y
    rw [h, zero_pow two_ne_zero] at hsq
    have hpi : (0 : ℝ) < (Real.pi / 2) ^ 2 := sq_pos_of_pos (by linarith [Real.pi_pos])
    have h1 : 0 ≤ grassmannPremetric X Y ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (Real.pi / 2) ^ 2 * |(X.dim : ℝ) - Y.dim| := mul_nonneg hpi.le (abs_nonneg _)
    have hdim_abs : |(X.dim : ℝ) - Y.dim| = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hpi.ne'
    have hdim : X.dim = Y.dim := Nat.cast_injective (sub_eq_zero.mp (abs_eq_zero.mp hdim_abs))
    have hpre : grassmannPremetric X Y = 0 :=
      sq_eq_zero_iff.mp (by rw [hdim_abs, mul_zero, add_zero] at hsq; linarith)
    exact eq_of_dim_eq_and_le_or_le hdim (grassmannPremetric_eq_zero_iff.mp hpre)
  · rintro rfl; exact grassmannDist_self X

/-- Definiteness of `procrustesDist`: `procrustesDist X Y = 0 ↔ X = Y`. -/
theorem procrustesDist_eq_zero_iff {X Y : DoublyInfinite 𝕜} : procrustesDist X Y = 0 ↔ X = Y := by
  constructor
  · intro h
    have hsq := sq_procrustesDist_eq X Y
    rw [h, zero_pow two_ne_zero] at hsq
    have h1 : 0 ≤ procrustesPremetric X Y ^ 2 := sq_nonneg _
    have h2 : 0 ≤ |(X.dim : ℝ) - Y.dim| := abs_nonneg _
    have hdim_abs : |(X.dim : ℝ) - Y.dim| = 0 := by linarith
    have hdim : X.dim = Y.dim :=
      Nat.cast_injective (sub_eq_zero.mp (abs_eq_zero.mp hdim_abs))
    have hpre : procrustesPremetric X Y = 0 := sq_eq_zero_iff.mp (by linarith)
    exact eq_of_dim_eq_and_le_or_le hdim (procrustesPremetric_eq_zero_iff.mp hpre)
  · rintro rfl; exact procrustesDist_self X

/-- Positivity characterization for `chordalDist`. -/
theorem chordalDist_pos_iff {X Y : DoublyInfinite 𝕜} : 0 < chordalDist X Y ↔ X ≠ Y := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right (chordalDist_nonneg X Y), not_iff_not,
    chordalDist_eq_zero_iff]

/-- Positivity characterization for `grassmannDist`. -/
theorem grassmannDist_pos_iff {X Y : DoublyInfinite 𝕜} : 0 < grassmannDist X Y ↔ X ≠ Y := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right (grassmannDist_nonneg X Y), not_iff_not,
    grassmannDist_eq_zero_iff]

/-- Positivity characterization for `procrustesDist`. -/
theorem procrustesDist_pos_iff {X Y : DoublyInfinite 𝕜} : 0 < procrustesDist X Y ↔ X ≠ Y := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right (procrustesDist_nonneg X Y), not_iff_not,
    procrustesDist_eq_zero_iff]

private lemma triangle_of_padToRank (d : DoublyInfinite 𝕜 → DoublyInfinite 𝕜 → ℝ)
    (dfin : ∀ (r M : ℕ), finiteGrassmannian 𝕜 r M → finiteGrassmannian 𝕜 r M → ℝ)
    (htri : ∀ (r M : ℕ) (A B C : finiteGrassmannian 𝕜 r M),
      dfin r M A C ≤ dfin r M A B + dfin r M B C)
    (hpad : ∀ (k l N r : ℕ) (hkr : k ≤ r) (hlr : l ≤ r)
      (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N),
      d (ofFinite V) (ofFinite W) = dfin r (N + r) (padToRank hkr V) (padToRank hlr W))
    (X Y Z : DoublyInfinite 𝕜) : d X Z ≤ d X Y + d Y Z := by
  obtain ⟨N, V, W, U, hV, hW, hU⟩ := exists_common_ambient_three X Y Z
  let r := max X.dim (max Y.dim Z.dim)
  have hXr : X.dim ≤ r := le_max_left _ _
  have hYr : Y.dim ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hZr : Z.dim ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  rw [← hV, ← hW, ← hU, hpad _ _ _ _ hXr hZr V U, hpad _ _ _ _ hXr hYr V W,
    hpad _ _ _ _ hYr hZr W U]
  exact htri r (N + r) (padToRank hXr V) (padToRank hYr W) (padToRank hZr U)

/-- Triangle inequality for `chordalDist` on `DoublyInfinite 𝕜` (Ye–Lim, Theorem 3 / Table 2). -/
theorem chordalDist_triangle (X Y Z : DoublyInfinite 𝕜) :
    chordalDist X Z ≤ chordalDist X Y + chordalDist Y Z :=
  triangle_of_padToRank chordalDist (fun _ _ ↦ TauCeti.finiteGrassmannian.chordalDist)
    (fun _ _ ↦ TauCeti.finiteGrassmannian.chordalDist_triangle)
    (fun _ _ _ _ hkr hlr V W ↦ chordalDist_ofFinite_eq_padToRank hkr hlr V W) X Y Z

/-- Triangle inequality for `grassmannDist` on `DoublyInfinite 𝕜` (Ye–Lim, Theorem 3 / Table 2). -/
theorem grassmannDist_triangle (X Y Z : DoublyInfinite 𝕜) :
    grassmannDist X Z ≤ grassmannDist X Y + grassmannDist Y Z :=
  triangle_of_padToRank grassmannDist (fun _ _ ↦ TauCeti.finiteGrassmannian.grassmannDist)
    (fun _ _ ↦ TauCeti.finiteGrassmannian.grassmannDist_triangle)
    (fun _ _ _ _ hkr hlr V W ↦ grassmannDist_ofFinite_eq_padToRank hkr hlr V W) X Y Z

/-- Triangle inequality for `procrustesDist` on `DoublyInfinite 𝕜` (Ye–Lim, Theorem 3 / Table 2). -/
theorem procrustesDist_triangle (X Y Z : DoublyInfinite 𝕜) :
    procrustesDist X Z ≤ procrustesDist X Y + procrustesDist Y Z :=
  triangle_of_padToRank procrustesDist
    (fun _ _ A B ↦ TauCeti.finiteGrassmannian.procrustesDist A B / √2)
    (fun _ _ A B C ↦ by
      rw [← add_div]
      exact div_le_div_of_nonneg_right
        (TauCeti.finiteGrassmannian.procrustesDist_triangle A B C) (Real.sqrt_nonneg _))
    (fun _ _ _ _ hkr hlr V W ↦ procrustesDist_ofFinite_eq_padToRank hkr hlr V W) X Y Z

/-- Unitary invariance of `chordalDist` on a common ambient space `𝕜^N`. -/
theorem chordalDist_unitaryGroup_smul {k l N : ℕ} (Q : Matrix.unitaryGroup (Fin N) 𝕜)
    (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N) :
    chordalDist (ofFinite (Q • V)) (ofFinite (Q • W)) = chordalDist (ofFinite V) (ofFinite W) := by
  simp only [chordalDist_def, dim_ofFinite, principalAngles_unitaryGroup_smul]

/-- Unitary invariance of `grassmannDist` on a common ambient space `𝕜^N`. -/
theorem grassmannDist_unitaryGroup_smul {k l N : ℕ} (Q : Matrix.unitaryGroup (Fin N) 𝕜)
    (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N) :
    grassmannDist (ofFinite (Q • V)) (ofFinite (Q • W)) =
      grassmannDist (ofFinite V) (ofFinite W) := by
  simp only [grassmannDist_def, dim_ofFinite, principalAngles_unitaryGroup_smul]

/-- Unitary invariance of `procrustesDist` on a common ambient space `𝕜^N`. -/
theorem procrustesDist_unitaryGroup_smul {k l N : ℕ} (Q : Matrix.unitaryGroup (Fin N) 𝕜)
    (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N) :
    procrustesDist (ofFinite (Q • V)) (ofFinite (Q • W)) =
      procrustesDist (ofFinite V) (ofFinite W) := by
  simp only [procrustesDist_def, dim_ofFinite, principalAngles_unitaryGroup_smul]

/-- Orthogonal invariance of `chordalDist` on a common real ambient space `ℝ^N`. -/
theorem chordalDist_orthogonalGroup_smul {k l N : ℕ} (Q : Matrix.orthogonalGroup (Fin N) ℝ)
    (V : finiteGrassmannian ℝ k N) (W : finiteGrassmannian ℝ l N) :
    chordalDist (ofFinite (Q • V)) (ofFinite (Q • W)) = chordalDist (ofFinite V) (ofFinite W) :=
  chordalDist_unitaryGroup_smul Q V W

/-- Orthogonal invariance of `grassmannDist` on a common real ambient space `ℝ^N`. -/
theorem grassmannDist_orthogonalGroup_smul {k l N : ℕ} (Q : Matrix.orthogonalGroup (Fin N) ℝ)
    (V : finiteGrassmannian ℝ k N) (W : finiteGrassmannian ℝ l N) :
    grassmannDist (ofFinite (Q • V)) (ofFinite (Q • W)) =
      grassmannDist (ofFinite V) (ofFinite W) :=
  grassmannDist_unitaryGroup_smul Q V W

/-- Orthogonal invariance of `procrustesDist` on a common real ambient space `ℝ^N`. -/
theorem procrustesDist_orthogonalGroup_smul {k l N : ℕ} (Q : Matrix.orthogonalGroup (Fin N) ℝ)
    (V : finiteGrassmannian ℝ k N) (W : finiteGrassmannian ℝ l N) :
    procrustesDist (ofFinite (Q • V)) (ofFinite (Q • W)) =
      procrustesDist (ofFinite V) (ofFinite W) :=
  procrustesDist_unitaryGroup_smul Q V W

end Metrics

/-! ### 3. Metric-space carriers -/

/-- Wrapper equipping `DoublyInfinite 𝕜` with the chordal metric `chordalDist`. -/
@[ext]
structure WithChordal (𝕜 : Type*) [RCLike 𝕜] where
  /-- Underlying point of `DoublyInfinite 𝕜`. -/
  val : DoublyInfinite 𝕜

/-- Wrapper equipping `DoublyInfinite 𝕜` with the Grassmann geodesic metric `grassmannDist`. -/
@[ext]
structure WithGrassmann (𝕜 : Type*) [RCLike 𝕜] where
  /-- Underlying point of `DoublyInfinite 𝕜`. -/
  val : DoublyInfinite 𝕜

/-- Wrapper equipping `DoublyInfinite 𝕜` with the normalized Procrustes metric
`procrustesDist`. -/
@[ext]
structure WithProcrustes (𝕜 : Type*) [RCLike 𝕜] where
  /-- Underlying point of `DoublyInfinite 𝕜`. -/
  val : DoublyInfinite 𝕜

section MetricCarriers

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Equivalence between `DoublyInfinite 𝕜` and `WithChordal 𝕜`. -/
def toWithChordal : DoublyInfinite 𝕜 ≃ WithChordal 𝕜 where
  toFun := WithChordal.mk
  invFun := WithChordal.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `DoublyInfinite 𝕜` and `WithGrassmann 𝕜`. -/
def toWithGrassmann : DoublyInfinite 𝕜 ≃ WithGrassmann 𝕜 where
  toFun := WithGrassmann.mk
  invFun := WithGrassmann.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `DoublyInfinite 𝕜` and `WithProcrustes 𝕜`. -/
def toWithProcrustes : DoublyInfinite 𝕜 ≃ WithProcrustes 𝕜 where
  toFun := WithProcrustes.mk
  invFun := WithProcrustes.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Metric space structure on `WithChordal 𝕜` induced by `chordalDist`. -/
noncomputable instance instMetricSpaceWithChordal : MetricSpace (WithChordal 𝕜) where
  dist X Y := chordalDist X.val Y.val
  dist_self X := chordalDist_self X.val
  dist_comm X Y := chordalDist_comm X.val Y.val
  dist_triangle X Y Z := chordalDist_triangle X.val Y.val Z.val
  eq_of_dist_eq_zero h := WithChordal.ext (chordalDist_eq_zero_iff.mp h)

/-- Metric space structure on `WithGrassmann 𝕜` induced by `grassmannDist`. -/
noncomputable instance instMetricSpaceWithGrassmann : MetricSpace (WithGrassmann 𝕜) where
  dist X Y := grassmannDist X.val Y.val
  dist_self X := grassmannDist_self X.val
  dist_comm X Y := grassmannDist_comm X.val Y.val
  dist_triangle X Y Z := grassmannDist_triangle X.val Y.val Z.val
  eq_of_dist_eq_zero h := WithGrassmann.ext (grassmannDist_eq_zero_iff.mp h)

/-- Metric space structure on `WithProcrustes 𝕜` induced by `procrustesDist`. -/
noncomputable instance instMetricSpaceWithProcrustes : MetricSpace (WithProcrustes 𝕜) where
  dist X Y := procrustesDist X.val Y.val
  dist_self X := procrustesDist_self X.val
  dist_comm X Y := procrustesDist_comm X.val Y.val
  dist_triangle X Y Z := procrustesDist_triangle X.val Y.val Z.val
  eq_of_dist_eq_zero h := WithProcrustes.ext (procrustesDist_eq_zero_iff.mp h)

/-- Distance on `WithChordal 𝕜`. -/
@[simp]
theorem dist_withChordal (X Y : WithChordal 𝕜) : dist X Y = chordalDist X.val Y.val := rfl

/-- Distance on `WithGrassmann 𝕜`. -/
@[simp]
theorem dist_withGrassmann (X Y : WithGrassmann 𝕜) : dist X Y = grassmannDist X.val Y.val := rfl

/-- Distance on `WithProcrustes 𝕜`. -/
@[simp]
theorem dist_withProcrustes (X Y : WithProcrustes 𝕜) : dist X Y = procrustesDist X.val Y.val := rfl

end MetricCarriers

/-! ### 4. Concrete witnesses over `ℝ` -/

section Witnesses

private noncomputable def lineE0 : finiteGrassmannian ℝ 1 2 :=
  ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)

private noncomputable def lineE1 : finiteGrassmannian ℝ 1 2 :=
  ofUnitVec (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp)

private lemma lineE0_ne_lineE1 : lineE0 ≠ lineE1 := by
  intro h
  have h0 : TauCeti.finiteGrassmannian.chordalDist lineE0 lineE1 = 0 := by
    rw [h, TauCeti.finiteGrassmannian.chordalDist_self]
  have h1 : TauCeti.finiteGrassmannian.chordalDist lineE0 lineE1 = 1 :=
    TauCeti.finiteGrassmannian.chordalDist_e0_e1_eq_one
  linarith

/-- `WithChordal ℝ` is nontrivial. -/
instance instNontrivialWithChordal : Nontrivial (WithChordal ℝ) :=
  ⟨⟨toWithChordal (ofFinite lineE0), toWithChordal (ofFinite lineE1), fun h ↦
    lineE0_ne_lineE1 (ofFinite_injective 1 2 (congrArg WithChordal.val h))⟩⟩

/-- `WithGrassmann ℝ` is nontrivial. -/
instance instNontrivialWithGrassmann : Nontrivial (WithGrassmann ℝ) :=
  ⟨⟨toWithGrassmann (ofFinite lineE0), toWithGrassmann (ofFinite lineE1), fun h ↦
    lineE0_ne_lineE1 (ofFinite_injective 1 2 (congrArg WithGrassmann.val h))⟩⟩

/-- `WithProcrustes ℝ` is nontrivial. -/
instance instNontrivialWithProcrustes : Nontrivial (WithProcrustes ℝ) :=
  ⟨⟨toWithProcrustes (ofFinite lineE0), toWithProcrustes (ofFinite lineE1), fun h ↦
    lineE0_ne_lineE1 (ofFinite_injective 1 2 (congrArg WithProcrustes.val h))⟩⟩

private lemma principalAngles_lineE0_lineE1 :
    principalAngles (ofFinite lineE0) (ofFinite lineE1) 0 = Real.pi / 2 := by
  have h1 : TauCeti.finiteGrassmannian.chordalDist lineE0 lineE1 = 1 :=
    TauCeti.finiteGrassmannian.chordalDist_e0_e1_eq_one
  have hsq := TauCeti.finiteGrassmannian.sq_chordalDist_eq_sum_sq_sin_ascendingPrincipalAngles
    lineE0 lineE1
  rw [h1, one_pow, Fin.sum_univ_one] at hsq
  have hsin : Real.sin (ascendingPrincipalAngles lineE0 lineE1 0) = 1 := by
    have hnn : 0 ≤ Real.sin (ascendingPrincipalAngles lineE0 lineE1 0) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (ascendingPrincipalAngles_nonneg _ _ _)
        (by linarith [ascendingPrincipalAngles_le_pi_div_two lineE0 lineE1 0, Real.pi_pos])
    nlinarith
  have hmem := ascendingPrincipalAngles_mem_Icc lineE0 lineE1 0
  have hang : ascendingPrincipalAngles lineE0 lineE1 0 = Real.pi / 2 := by
    have := congrArg Real.arcsin hsin
    rw [Real.arcsin_sin (by linarith [hmem.1, Real.pi_pos]) hmem.2, Real.arcsin_one] at this
    exact this
  rw [← hang, ← principalAngles_ofFinite_same_dim lineE0 lineE1 0]
  rfl

/-- Chordal distance between the orthogonal coordinate lines `ℝ e_0` and `ℝ e_1` in `ℝ^2` is `1`. -/
theorem chordalDist_e0_e1_real :
    chordalDist (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
      (ofFinite (ofUnitVec (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp))) = 1 := by
  change chordalDist (ofFinite lineE0) (ofFinite lineE1) = 1
  rw [chordalDist_ofFinite_same_dim]
  exact TauCeti.finiteGrassmannian.chordalDist_e0_e1_eq_one

/-- Grassmann distance between the orthogonal coordinate lines `ℝ e_0` and `ℝ e_1` in `ℝ^2` is
`π / 2`. -/
theorem grassmannDist_e0_e1_real :
    grassmannDist (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
      (ofFinite (ofUnitVec (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp))) =
      Real.pi / 2 := by
  change grassmannDist (ofFinite lineE0) (ofFinite lineE1) = Real.pi / 2
  rw [grassmannDist_def, dim_ofFinite, dim_ofFinite, sub_self, abs_zero, zero_mul, zero_add,
    min_self, Finset.sum_range_one, principalAngles_lineE0_lineE1,
    Real.sqrt_sq (by linarith [Real.pi_pos])]

/-- Procrustes distance between the orthogonal coordinate lines `ℝ e_0` and `ℝ e_1` in `ℝ^2` is
`1`. -/
theorem procrustesDist_e0_e1_real :
    procrustesDist (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
      (ofFinite (ofUnitVec (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp))) = 1 := by
  change procrustesDist (ofFinite lineE0) (ofFinite lineE1) = 1
  rw [procrustesDist_def, dim_ofFinite, dim_ofFinite, sub_self, abs_zero, zero_add, min_self,
    Finset.sum_range_one, principalAngles_lineE0_lineE1, div_div,
    show (2 : ℝ) * 2 = 4 by norm_num, Real.sin_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Chordal premetric between the line `ℝ e_0` and the full plane `ℝ^2` vanishes since
`ℝ e_0 ⊆ ℝ^2`. -/
theorem chordalPremetric_e0_top_real :
    chordalPremetric (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
      (ofFinite (⟨⊤, by simp⟩ : finiteGrassmannian ℝ 2 2)) = 0 := by
  rw [chordalPremetric_eq_zero_iff]
  left
  rw [toSubmodule_ofFinite_le_iff]
  exact le_top

/-- Chordal distance between the line `ℝ e_0` and the full plane `ℝ^2` is `1`. -/
theorem chordalDist_e0_top_real :
    chordalDist (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
      (ofFinite (⟨⊤, by simp⟩ : finiteGrassmannian ℝ 2 2)) = 1 := by
  have hpre := chordalPremetric_e0_top_real
  have hsq := sq_chordalDist_eq
    (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
    (ofFinite (⟨⊤, by simp⟩ : finiteGrassmannian ℝ 2 2))
  rw [hpre, zero_pow two_ne_zero, zero_add, dim_ofFinite, dim_ofFinite] at hsq
  have habs : |(1 : ℝ) - 2| = 1 := by norm_num
  rw [Nat.cast_one, Nat.cast_ofNat, habs] at hsq
  have hnn := chordalDist_nonneg
    (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
    (ofFinite (⟨⊤, by simp⟩ : finiteGrassmannian ℝ 2 2))
  nlinarith

/-- Grassmann distance between the line `ℝ e_0` and the full plane `ℝ^2` is `π / 2`. -/
theorem grassmannDist_e0_top_real :
    grassmannDist (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
      (ofFinite (⟨⊤, by simp⟩ : finiteGrassmannian ℝ 2 2)) = Real.pi / 2 := by
  have hpre : grassmannPremetric
      (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
      (ofFinite (⟨⊤, by simp⟩ : finiteGrassmannian ℝ 2 2)) = 0 := by
    rw [grassmannPremetric_eq_zero_iff]
    left
    rw [toSubmodule_ofFinite_le_iff]
    exact le_top
  have hsq := sq_grassmannDist_eq
    (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
    (ofFinite (⟨⊤, by simp⟩ : finiteGrassmannian ℝ 2 2))
  rw [hpre, zero_pow two_ne_zero, zero_add, dim_ofFinite, dim_ofFinite] at hsq
  have habs : |(1 : ℝ) - 2| = 1 := by norm_num
  rw [Nat.cast_one, Nat.cast_ofNat, habs, mul_one] at hsq
  have hnn := grassmannDist_nonneg
    (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
    (ofFinite (⟨⊤, by simp⟩ : finiteGrassmannian ℝ 2 2))
  have hpi : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  nlinarith

/-- Procrustes distance between the line `ℝ e_0` and the full plane `ℝ^2` is `1`. -/
theorem procrustesDist_e0_top_real :
    procrustesDist (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
      (ofFinite (⟨⊤, by simp⟩ : finiteGrassmannian ℝ 2 2)) = 1 := by
  have hpre : procrustesPremetric
      (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
      (ofFinite (⟨⊤, by simp⟩ : finiteGrassmannian ℝ 2 2)) = 0 := by
    rw [procrustesPremetric_eq_zero_iff]
    left
    rw [toSubmodule_ofFinite_le_iff]
    exact le_top
  have hsq := sq_procrustesDist_eq
    (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
    (ofFinite (⟨⊤, by simp⟩ : finiteGrassmannian ℝ 2 2))
  rw [hpre, zero_pow two_ne_zero, zero_add, dim_ofFinite, dim_ofFinite] at hsq
  have habs : |(1 : ℝ) - 2| = 1 := by norm_num
  rw [Nat.cast_one, Nat.cast_ofNat, habs] at hsq
  have hnn := procrustesDist_nonneg
    (ofFinite (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)))
    (ofFinite (⟨⊤, by simp⟩ : finiteGrassmannian ℝ 2 2))
  nlinarith

end Witnesses

end DoublyInfinite

end Grassmannian
