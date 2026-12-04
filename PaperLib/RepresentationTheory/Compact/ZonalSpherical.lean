/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Compact.GelfandPair

import PaperLib.RepresentationTheory.PositiveDefinite.Basic

/-!
# Zonal Spherical Functions and Gelfand Spherical Classification

Zonal spherical functions on compact pairs `(G, K)`, model zonal spherical functions attached to
irreducible unitary models, unit-vector matrix-coefficient and character-average formulas, positive
definiteness, $L^2$-norm and convolution orthogonality identities, multiplicative functional
characterization, and complete classification on compact Gelfand pairs.

## Main definitions

* `PaperLib.RepresentationTheory.Compact.IsZonalSpherical`: predicate on `ω : C(G, ℂ)` asserting
  `K`-bi-invariance, `ω 1 = 1`, and the spherical product formula
  `∫ k : K, ω (x * k * y) ∂haarProb K = ω x * ω y`.
* `PaperLib.RepresentationTheory.Compact.modelZonalSpherical`: the model zonal spherical candidate
  `x ↦ tr(m.rep x ∘L subgroupProjector K m.rep m.continuous_rep)` attached to `m : IrrepModel ℂ G`.
* `PaperLib.RepresentationTheory.Compact.permSignSpherical`: the non-constant alternating spherical
  function `(g, h) ↦ sign(g * h⁻¹)` on `(S_3 × S_3, Δ(S_3))`.

## Main results

* `PaperLib.RepresentationTheory.Compact.isZonalSpherical_iff`,
  `PaperLib.RepresentationTheory.Compact.IsZonalSpherical.isBiInvariant`,
  `PaperLib.RepresentationTheory.Compact.IsZonalSpherical.mem_biInvariantStarSubalgebra`,
  `PaperLib.RepresentationTheory.Compact.IsZonalSpherical.map_one`,
  `PaperLib.RepresentationTheory.Compact.IsZonalSpherical.integral_mul_eq`,
  `PaperLib.RepresentationTheory.Compact.IsZonalSpherical.ne_zero`: structural API for zonal
  spherical functions.
* `PaperLib.RepresentationTheory.Compact.smul_modelZonalSpherical_eq_bochnerTerm`,
  `PaperLib.RepresentationTheory.Compact.isBiInvariant_modelZonalSpherical`,
  `PaperLib.RepresentationTheory.Compact.modelZonalSpherical_mem_biInvariantStarSubalgebra`,
  `PaperLib.RepresentationTheory.Compact.modelZonalSpherical_apply_eq_integral_character`,
  `PaperLib.RepresentationTheory.Compact.modelZonalSpherical_apply_eq_inner`,
  `PaperLib.RepresentationTheory.Compact.modelZonalSpherical_eq_star_matrixCoeff`,
  `PaperLib.RepresentationTheory.Compact.isPositiveType_modelZonalSpherical`,
  `PaperLib.RepresentationTheory.Compact.isZonalSpherical_modelZonalSpherical`: formulas,
  positive definiteness, and sphericality for `modelZonalSpherical`.
* `PaperLib.RepresentationTheory.Compact.norm_toLp_modelZonalSpherical_sq`,
  `PaperLib.RepresentationTheory.Compact.fourierOp_modelZonalSpherical_self`,
  `PaperLib.RepresentationTheory.Compact.fourierOp_modelZonalSpherical_of_ne`,
  `PaperLib.RepresentationTheory.Compact.continuousConv_modelZonalSpherical`: $L^2$-norm, Fourier
  operators, and convolution orthogonality/idempotence on compact groups.
* `PaperLib.RepresentationTheory.Compact.exists_biInvariant_integral_mul_inv_ne_zero`,
  `PaperLib.RepresentationTheory.Compact.isZonalSpherical_iff_continuousConv_integral_mul`,
  `PaperLib.RepresentationTheory.Compact.existsUnique_eq_modelZonalSpherical`: multiplicative
  functional characterization and complete Gelfand spherical classification.
* `PaperLib.RepresentationTheory.Compact.isZonalSpherical_permSignSpherical`,
  `PaperLib.RepresentationTheory.Compact.permSignSpherical_ne_const`,
  `PaperLib.RepresentationTheory.Compact.isBiInvariant_half_one_add_permSignSpherical`,
  `PaperLib.RepresentationTheory.Compact.half_one_add_permSignSpherical_one`,
  `PaperLib.RepresentationTheory.Compact.not_isZonalSpherical_half_one_add_permSignSpherical`:
  alternating spherical function and non-spherical average examples on `(S_3 × S_3, Δ(S_3))`.

## References

* R. Godement, *A Theory of Spherical Functions. I*, Trans. Amer. Math. Soc. 73 (1952), 496–556,
  `doi:10.1090/s0002-9947-1952-0052444-2`.
* S. Helgason, *Groups and Geometric Analysis*, Mathematical Surveys and Monographs, vol. 83,
  Amer. Math. Soc., 2000, `doi:10.1090/surv/083`.
* T. Ceccherini-Silberstein, F. Scarabotti, and F. Tolli, *Harmonic Analysis on Finite Groups*,
  Cambridge University Press, 2008, `doi:10.1017/cbo9780511619823`.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace

namespace PaperLib.RepresentationTheory.Compact

/-! ### Zonal spherical functions and classification -/

section ZonalSphericalPredicates
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- A continuous function `ω : C(G, ℂ)` is a *zonal spherical function* for `(G, K)` if `ω` is
`K`-bi-invariant, `ω 1 = 1`, and `∫ k : K, ω (x * k * y) ∂haarProb K = ω x * ω y` for all
`x, y : G`. -/
def IsZonalSpherical (K : Subgroup G) [CompactSpace K] (ω : C(G, ℂ)) : Prop :=
  IsBiInvariant K ω ∧ ω 1 = 1 ∧ ∀ x y : G, ∫ k : K, ω (x * (k : G) * y) ∂haarProb K = ω x * ω y

/-- Characterization of `PaperLib.RepresentationTheory.Compact.IsZonalSpherical`. -/
theorem isZonalSpherical_iff {K : Subgroup G} [CompactSpace K] {ω : C(G, ℂ)} :
    IsZonalSpherical K ω ↔
      IsBiInvariant K ω ∧ ω 1 = 1 ∧
        ∀ x y : G, ∫ k : K, ω (x * (k : G) * y) ∂haarProb K = ω x * ω y := Iff.rfl

/-- A zonal spherical function is `K`-bi-invariant. -/
theorem IsZonalSpherical.isBiInvariant {K : Subgroup G} [CompactSpace K] {ω : C(G, ℂ)}
    (hω : IsZonalSpherical K ω) : IsBiInvariant K ω := hω.1

/-- Every zonal spherical function belongs to the `K`-bi-invariant star-subalgebra
`biInvariantStarSubalgebra ℂ K`. -/
theorem IsZonalSpherical.mem_biInvariantStarSubalgebra {K : Subgroup G} [CompactSpace K]
    {ω : C(G, ℂ)} (hω : IsZonalSpherical K ω) :
    ω ∈ biInvariantStarSubalgebra ℂ K (A := ℂ) :=
  mem_biInvariantStarSubalgebra_iff.mpr hω.isBiInvariant

/-- A zonal spherical function evaluates to `1` at `1 : G`. -/
theorem IsZonalSpherical.map_one {K : Subgroup G} [CompactSpace K] {ω : C(G, ℂ)}
    (hω : IsZonalSpherical K ω) : ω 1 = 1 := hω.2.1

/-- Spherical product formula `∫ k : K, ω (x * k * y) ∂haarProb K = ω x * ω y`. -/
theorem IsZonalSpherical.integral_mul_eq {K : Subgroup G} [CompactSpace K] {ω : C(G, ℂ)}
    (hω : IsZonalSpherical K ω) (x y : G) :
    ∫ k : K, ω (x * (k : G) * y) ∂haarProb K = ω x * ω y := hω.2.2 x y

/-- Every zonal spherical function is nonzero. -/
theorem IsZonalSpherical.ne_zero {K : Subgroup G} [CompactSpace K] {ω : C(G, ℂ)}
    (hω : IsZonalSpherical K ω) : ω ≠ 0 := by
  intro hz; have h1 := hω.map_one; rw [hz, ContinuousMap.zero_apply] at h1; exact zero_ne_one h1

/-- The *model zonal spherical candidate* `modelZonalSpherical K m : C(G, ℂ)` attached to
`m : IrrepModel ℂ G`, sending `x` to `tr(m.rep x ∘L subgroupProjector K m.rep m.continuous_rep)`. -/
noncomputable def modelZonalSpherical (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G) :
    C(G, ℂ) where
  toFun x := LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
    (m.rep x ∘L ContRepresentation.subgroupProjector K m.rep m.continuous_rep).toLinearMap
  continuous_toFun := by
    have hc : Continuous fun x : G ↦
        m.rep x ∘L ContRepresentation.subgroupProjector K m.rep m.continuous_rep :=
      m.continuous_rep.clm_comp continuous_const
    exact ((traceCLM ℂ (EuclideanSpace ℂ (Fin m.dim))).continuous.comp hc).congr
      fun _ ↦ traceCLM_apply _

/-- Pointwise evaluation of `PaperLib.RepresentationTheory.Compact.modelZonalSpherical`. -/
@[grind =] theorem modelZonalSpherical_apply (K : Subgroup G) [CompactSpace K]
    (m : IrrepModel ℂ G) (x : G) :
    modelZonalSpherical K m x = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
      (m.rep x ∘L ContRepresentation.subgroupProjector K m.rep m.continuous_rep).toLinearMap := by
  rw [modelZonalSpherical]; rfl

/-- Scaling `modelZonalSpherical K m` by `m.dim` recovers `bochnerTerm` of `P_K`. -/
theorem smul_modelZonalSpherical_eq_bochnerTerm (K : Subgroup G) [CompactSpace K]
    (m : IrrepModel ℂ G) :
    (m.dim : ℂ) • modelZonalSpherical K m =
      bochnerTerm m (ContRepresentation.subgroupProjector K m.rep m.continuous_rep) := by
  ext x; simp [bochnerTerm_apply, modelZonalSpherical_apply]

/-- `modelZonalSpherical K m` is `K`-bi-invariant. -/
theorem isBiInvariant_modelZonalSpherical (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G) :
    IsBiInvariant K (modelZonalSpherical K m) := by
  have hd : (m.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.dim_pos.ne'
  have hsmul : modelZonalSpherical K m = (m.dim : ℂ)⁻¹ •
      bochnerTerm m (ContRepresentation.subgroupProjector K m.rep m.continuous_rep) := by
    rw [← smul_modelZonalSpherical_eq_bochnerTerm, inv_smul_smul₀ hd]
  rw [hsmul]; exact (isBiInvariant_bochnerTerm K m (by simp)).smul _

/-- Every model zonal spherical candidate belongs to the `K`-bi-invariant star-subalgebra
`biInvariantStarSubalgebra ℂ K`. -/
theorem modelZonalSpherical_mem_biInvariantStarSubalgebra (K : Subgroup G) [CompactSpace K]
    (m : IrrepModel ℂ G) :
    modelZonalSpherical K m ∈ biInvariantStarSubalgebra ℂ K (A := ℂ) :=
  mem_biInvariantStarSubalgebra_iff.mpr (isBiInvariant_modelZonalSpherical K m)

/-- Character-average formula `modelZonalSpherical K m x = ∫ k : K, χ_m (x * k) ∂haarProb K`. -/
theorem modelZonalSpherical_apply_eq_integral_character (K : Subgroup G) [CompactSpace K]
    (m : IrrepModel ℂ G) (x : G) :
    modelZonalSpherical K m x =
      ∫ k : K, ContRepresentation.character m.rep m.continuous_rep (x * (k : G)) ∂haarProb K := by
  rw [modelZonalSpherical_apply]
  let L : (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) →L[ℂ] ℂ :=
    (traceCLM ℂ (EuclideanSpace ℂ (Fin m.dim))).comp (ContinuousLinearMap.compL ℂ _ _ _ (m.rep x))
  let Φ : C(K, EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) :=
    ⟨fun k ↦ m.rep (k : G), m.continuous_rep.comp continuous_subtype_val⟩
  have hP : ContRepresentation.subgroupProjector K m.rep m.continuous_rep =
      ∫ k : K, Φ k ∂haarProb K := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContRepresentation.subgroupProjector_apply]
    simpa [Φ] using
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin m.dim)) v).integral_comp_comm
        (integrable_continuousMap K Φ)
  have hL (T : EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) :
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim)) (m.rep x ∘L T).toLinearMap = L T :=
    (traceCLM_apply _).symm
  rw [hL, hP, ← L.integral_comp_comm (integrable_continuousMap K Φ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only [L, Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousMap.coe_mk]
  rw [traceCLM_apply, ← ContinuousLinearMap.mul_def, ← map_mul, ContRepresentation.character_apply]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private lemma starProjection_eq_smulRight_of_finrank_eq_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {S : Submodule ℂ V} [FiniteDimensional ℂ S] [S.HasOrthogonalProjection]
    (hdim : Module.finrank ℂ S = 1) {u : V} (hu_mem : u ∈ S) (hu_norm : ‖u‖ = 1) :
    S.starProjection = (innerSL ℂ u).smulRight u := by
  have hu_ne : (⟨u, hu_mem⟩ : S) ≠ 0 := fun h0 ↦ by
    have hn : ‖u‖ = 0 := by simpa using congrArg (fun z : S ↦ ‖(z : V)‖) h0
    linarith
  have hspan : Submodule.span ℂ ({(⟨u, hu_mem⟩ : S)} : Set S) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu_ne, hdim])
  have hu_inner : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have htop : (⟨S.starProjection v, S.starProjection_apply_mem v⟩ : S) ∈ (⊤ : Submodule ℂ S) :=
    Submodule.mem_top
  rw [← hspan, Submodule.mem_span_singleton] at htop
  obtain ⟨c, hc⟩ := htop
  have hpv : S.starProjection v = c • u := (congrArg Subtype.val hc).symm
  have hc_eq : c = ⟪u, v⟫_ℂ := by
    calc c = c * ⟪u, u⟫_ℂ := by rw [hu_inner, mul_one]
      _ = ⟪u, c • u⟫_ℂ := by rw [inner_smul_right]
      _ = ⟪u, S.starProjection v⟫_ℂ := by rw [← hpv]
      _ = ⟪S.starProjection u, v⟫_ℂ := (Submodule.inner_starProjection_left_eq_right S u v).symm
      _ = ⟪u, v⟫_ℂ := by rw [Submodule.starProjection_eq_self_iff.mpr hu_mem]
  rw [hpv, hc_eq]; rfl

/-- **Unit-vector independence and matrix-coefficient formula:** when `dim_ℂ V_m^K = 1`, for ANY
unit vector `u ∈ V_m^K` (`‖u‖ = 1`), `modelZonalSpherical K m x = ⟪u, m.rep x u⟫_ℂ`. -/
theorem modelZonalSpherical_apply_eq_inner (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G)
    (hdim : Module.finrank ℂ ((m.rep.restrict K.subtype).invariants) = 1)
    {u : EuclideanSpace ℂ (Fin m.dim)} (hu_mem : u ∈ (m.rep.restrict K.subtype).invariants)
    (hu_norm : ‖u‖ = 1) (x : G) :
    modelZonalSpherical K m x = ⟪u, m.rep x u⟫_ℂ := by
  rw [modelZonalSpherical_apply,
    ContRepresentation.subgroupProjector_eq_starProjection K m.rep m.continuous_rep m.isUnitary,
    starProjection_eq_smulRight_of_finrank_eq_one hdim hu_mem hu_norm]
  have hrank : (m.rep x ∘L (innerSL ℂ u).smulRight u) =
      InnerProductSpace.rankOne ℂ (m.rep x u) u := by
    ext v; simp [InnerProductSpace.rankOne_apply]
  rw [hrank, InnerProductSpace.trace_rankOne]

/-- When `dim_ℂ V_m^K = 1` and `‖u‖ = 1` in `V_m^K`, `modelZonalSpherical K m = star c^m_{u, u}`. -/
theorem modelZonalSpherical_eq_star_matrixCoeff (K : Subgroup G) [CompactSpace K]
    (m : IrrepModel ℂ G) (hdim : Module.finrank ℂ ((m.rep.restrict K.subtype).invariants) = 1)
    {u : EuclideanSpace ℂ (Fin m.dim)} (hu_mem : u ∈ (m.rep.restrict K.subtype).invariants)
    (hu_norm : ‖u‖ = 1) :
    modelZonalSpherical K m = star (ContRepresentation.matrixCoeff m.rep m.continuous_rep u u) := by
  ext x
  rw [modelZonalSpherical_apply_eq_inner K m hdim hu_mem hu_norm, ContinuousMap.star_apply,
    ContRepresentation.matrixCoeff_apply, RCLike.star_def, inner_conj_symm]

/-- `modelZonalSpherical K m` is of positive type on `G` (`Group.IsPositiveType`). -/
theorem isPositiveType_modelZonalSpherical (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G) :
    Group.IsPositiveType (modelZonalSpherical K m) := by
  set P := ContRepresentation.subgroupProjector K m.rep m.continuous_rep
  set S := (m.rep.restrict K.subtype).invariants
  set b := stdOrthonormalBasis ℂ S
  have hsum : (modelZonalSpherical K m : G → ℂ) =
      ∑ r : Fin (Module.finrank ℂ S), fun x : G ↦ ⟪(b r : EuclideanSpace ℂ (Fin m.dim)),
        m.rep x (b r : EuclideanSpace ℂ (Fin m.dim))⟫_ℂ := by
    ext x
    rw [Finset.sum_apply, modelZonalSpherical_apply, LinearMap.trace_eq_sum_inner _ m.basis]
    have hP_proj : P = S.starProjection :=
      ContRepresentation.subgroupProjector_eq_starProjection K m.rep m.continuous_rep m.isUnitary
    have hPb (v : EuclideanSpace ℂ (Fin m.dim)) :
        P v = ∑ r : Fin (Module.finrank ℂ S), ⟪(b r : EuclideanSpace ℂ (Fin m.dim)), v⟫_ℂ •
          (b r : EuclideanSpace ℂ (Fin m.dim)) := by
      rw [hP_proj]
      have hrep := b.sum_repr (⟨S.starProjection v, S.starProjection_apply_mem v⟩ : S)
      have hval := congrArg (S.subtype : S →ₗ[ℂ] EuclideanSpace ℂ (Fin m.dim)) hrep.symm
      rw [map_sum] at hval
      refine hval.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [map_smul, Submodule.coe_subtype, OrthonormalBasis.repr_apply_apply]
      congr 1
      change ⟪(b r : S), ⟨S.starProjection v, _⟩⟫_ℂ = ⟪(b r : EuclideanSpace ℂ (Fin m.dim)), v⟫_ℂ
      rw [Submodule.coe_inner, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (b r).2]
    have hterm : ∑ i : Fin m.dim,
        ⟪m.basis i,
          (m.rep x ∘L ContRepresentation.subgroupProjector K m.rep m.continuous_rep).toLinearMap
            (m.basis i)⟫_ℂ =
        ∑ i : Fin m.dim, ∑ r : Fin (Module.finrank ℂ S),
          ⟪(b r : EuclideanSpace ℂ (Fin m.dim)), m.basis i⟫_ℂ *
            ⟪m.basis i, m.rep x (b r : EuclideanSpace ℂ (Fin m.dim))⟫_ℂ :=
      Finset.sum_congr rfl fun k _ ↦ by
        change ⟪m.basis k, (m.rep x ∘L P) (m.basis k)⟫_ℂ = _
        rw [ContinuousLinearMap.comp_apply, hPb (m.basis k), map_sum, inner_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, inner_smul_right]
    rw [hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp := m.basis.sum_repr' (m.rep x (b r : EuclideanSpace ℂ (Fin m.dim)))
    conv_rhs => rw [← hexp]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, mul_comm]
  rw [hsum]
  exact Group.IsPositiveType.sum _ fun r _ ↦ m.isUnitary.isPositiveType_inner _

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_unit_mem_invariants_of_finrank_eq_one (K : Subgroup G) (m : IrrepModel ℂ G)
    (hdim : Module.finrank ℂ ((m.rep.restrict K.subtype).invariants) = 1) :
    ∃ u : EuclideanSpace ℂ (Fin m.dim),
      u ∈ (m.rep.restrict K.subtype).invariants ∧ ‖u‖ = 1 ∧ ⟪u, u⟫_ℂ = 1 := by
  set S := (m.rep.restrict K.subtype).invariants
  have h0 : 0 < Module.finrank ℂ S := by omega
  let u₀ : S := stdOrthonormalBasis ℂ S ⟨0, h0⟩
  have hu_norm : ‖(u₀ : EuclideanSpace ℂ (Fin m.dim))‖ = 1 := by
    rw [Submodule.norm_coe]
    exact (stdOrthonormalBasis ℂ S).orthonormal.1 _
  have hu_inner : ⟪(u₀ : EuclideanSpace ℂ (Fin m.dim)), (u₀ : EuclideanSpace ℂ (Fin m.dim))⟫_ℂ =
      1 := by
    rw [inner_self_eq_norm_sq_to_K, hu_norm]
    norm_num
  exact ⟨u₀, u₀.2, hu_norm, hu_inner⟩

/-- When `dim_ℂ V_m^K = 1`, `modelZonalSpherical K m` is a zonal spherical function. -/
theorem isZonalSpherical_modelZonalSpherical (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G)
    (hdim : Module.finrank ℂ ((m.rep.restrict K.subtype).invariants) = 1) :
    IsZonalSpherical K (modelZonalSpherical K m) := by
  obtain ⟨u, hu_mem, hu_norm, hu_inner⟩ :=
    exists_unit_mem_invariants_of_finrank_eq_one K m hdim
  refine ⟨isBiInvariant_modelZonalSpherical K m, ?_, fun x y ↦ ?_⟩
  · rw [modelZonalSpherical_apply_eq_inner K m hdim hu_mem hu_norm 1, map_one,
      one_apply_eq_self, hu_inner]
  · simp_rw [modelZonalSpherical_apply_eq_inner K m hdim hu_mem hu_norm]
    let φ : C(K, EuclideanSpace ℂ (Fin m.dim)) := ⟨fun k ↦ m.rep (k : G) (m.rep y u),
      (ContinuousLinearMap.apply ℂ _ (m.rep y u)).continuous.comp
        (m.continuous_rep.comp continuous_subtype_val)⟩
    have hproj : ∫ k : K, φ k ∂haarProb K =
        ContRepresentation.subgroupProjector K m.rep m.continuous_rep (m.rep y u) :=
      (ContRepresentation.subgroupProjector_apply K m.rep m.continuous_rep (m.rep y u)).symm
    have hPu : ContRepresentation.subgroupProjector K m.rep m.continuous_rep (m.rep y u) =
        ⟪u, m.rep y u⟫_ℂ • u := by
      rw [ContRepresentation.subgroupProjector_eq_starProjection K m.rep m.continuous_rep
        m.isUnitary, starProjection_eq_smulRight_of_finrank_eq_one hdim hu_mem hu_norm]; rfl
    have hint : ∀ k : K, ⟪u, m.rep (x * (k : G) * y) u⟫_ℂ = ⟪m.rep x⁻¹ u, φ k⟫_ℂ := fun k ↦ by
      change ⟪u, m.rep (x * (k : G) * y) u⟫_ℂ = ⟪m.rep x⁻¹ u, m.rep (k : G) (m.rep y u)⟫_ℂ
      rw [mul_assoc, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        m.isUnitary.inner_map_right]
    simp_rw [hint]
    rw [integral_inner (integrable_continuousMap K φ) (m.rep x⁻¹ u), hproj, hPu,
      inner_smul_right, ← m.isUnitary.inner_map_right, mul_comm]

end ZonalSphericalPredicates

section ZonalSphericalClassification
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- When `dim_ℂ V_m^K = 1`, `‖modelZonalSpherical K m‖_{L²(G)}^2 = (m.dim : ℝ)⁻¹`. -/
theorem norm_toLp_modelZonalSpherical_sq (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G)
    (hdim : Module.finrank ℂ ((m.rep.restrict K.subtype).invariants) = 1) :
    ‖ContinuousMap.toLp 2 (haarProb G) ℂ (modelZonalSpherical K m)‖ ^ 2 = (m.dim : ℝ)⁻¹ := by
  obtain ⟨u, hu_mem, hu_norm, hu_inner⟩ :=
    exists_unit_mem_invariants_of_finrank_eq_one K m hdim
  have hinner : ⟪ContinuousMap.toLp 2 (haarProb G) ℂ (modelZonalSpherical K m),
      ContinuousMap.toLp 2 (haarProb G) ℂ (modelZonalSpherical K m)⟫_ℂ = (m.dim : ℂ)⁻¹ := by
    rw [ContinuousMap.inner_toLp,
      modelZonalSpherical_eq_star_matrixCoeff K m hdim hu_mem hu_norm]
    have hpt (x : G) :
        star (ContRepresentation.matrixCoeff m.rep m.continuous_rep u u) x *
          (starRingEnd ℂ) (star (ContRepresentation.matrixCoeff m.rep m.continuous_rep u u) x) =
          ContRepresentation.matrixCoeff m.rep m.continuous_rep u u x *
            (starRingEnd ℂ) (ContRepresentation.matrixCoeff m.rep m.continuous_rep u u x) := by
      rw [ContinuousMap.star_apply, RCLike.star_def, RCLike.conj_conj, mul_comm]
    simp_rw [hpt]
    rw [← ContinuousMap.inner_toLp, ← ContRepresentation.matrixCoeffLp_def,
      m.rep.schur_orthogonality_self m.continuous_rep m.isUnitary m.isIrreducible,
      finrank_euclideanSpace_fin, hu_inner, map_one, one_mul, mul_one]
  have hre := congrArg (RCLike.re (K := ℂ)) hinner
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, Complex.inv_re,
    Complex.natCast_re, Complex.normSq_natCast, div_eq_mul_inv, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr m.dim_pos.ne'), one_mul] at hre
  exact hre

/-- Diagonal Fourier operator of `modelZonalSpherical K (models i)` equals `d_i⁻¹ • P_i`. -/
@[simp] theorem fourierOp_modelZonalSpherical_self {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (K : Subgroup G) [CompactSpace K] (i : ι) :
    (models i).fourierOp (modelZonalSpherical K (models i)) =
      ((models i).dim : ℂ)⁻¹ •
        ContRepresentation.subgroupProjector K (models i).rep (models i).continuous_rep := by
  have hd : ((models i).dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (models i).dim_pos.ne'
  have hsmul : (modelZonalSpherical K (models i) : G → ℂ) = ((models i).dim : ℂ)⁻¹ •
      (bochnerTerm (models i)
        (ContRepresentation.subgroupProjector K (models i).rep (models i).continuous_rep) :
        G → ℂ) := by
    rw [← ContinuousMap.coe_smul, ← smul_modelZonalSpherical_eq_bochnerTerm, inv_smul_smul₀ hd]
  rw [hsmul, (models i).fourierOp_smul, fourierOp_bochnerTerm_self h i]

/-- Off-diagonal Fourier vanishing `(models j).fourierOp (modelZonalSpherical K (models i)) = 0`. -/
theorem fourierOp_modelZonalSpherical_of_ne {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (K : Subgroup G) [CompactSpace K] {i j : ι} (hji : j ≠ i) :
    (models j).fourierOp (modelZonalSpherical K (models i)) = 0 := by
  have hd : ((models i).dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (models i).dim_pos.ne'
  have hsmul : (modelZonalSpherical K (models i) : G → ℂ) = ((models i).dim : ℂ)⁻¹ •
      (bochnerTerm (models i)
        (ContRepresentation.subgroupProjector K (models i).rep (models i).continuous_rep) :
        G → ℂ) := by
    rw [← ContinuousMap.coe_smul, ← smul_modelZonalSpherical_eq_bochnerTerm, inv_smul_smul₀ hd]
  rw [hsmul, (models j).fourierOp_smul, fourierOp_bochnerTerm_of_ne h hji]
  exact ContinuousLinearMap.ext fun _ ↦ by simp

/-- **Convolution orthogonality and idempotence of zonal spherical functions:**
`ω_i * ω_j = if i = j then d_i⁻¹ • ω_i else 0`. -/
theorem continuousConv_modelZonalSpherical {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) [DecidableEq ι] (K : Subgroup G) [CompactSpace K] (i j : ι) :
    continuousConv (modelZonalSpherical K (models i)) (modelZonalSpherical K (models j)) =
      if i = j then ((models i).dim : ℂ)⁻¹ • modelZonalSpherical K (models i) else 0 := by
  refine h.eq_of_fourierOp_eq_continuousMap fun r ↦ ?_
  rw [(models r).fourierOp_continuousConv]
  split_ifs with hij
  · subst hij
    rw [ContinuousMap.coe_smul, (models r).fourierOp_smul]
    by_cases hri : r = i
    · subst hri
      rw [fourierOp_modelZonalSpherical_self h K r, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, ContRepresentation.subgroupProjector_comp_self, smul_smul]
    · rw [fourierOp_modelZonalSpherical_of_ne h K hri, ContinuousLinearMap.zero_comp]
      exact ContinuousLinearMap.ext fun _ ↦ by simp
  · by_cases hri : r = i
    · subst hri
      rw [fourierOp_modelZonalSpherical_of_ne h K hij, ContinuousLinearMap.zero_comp,
        ContinuousMap.coe_zero, (models r).fourierOp_zero]
    · rw [fourierOp_modelZonalSpherical_of_ne h K hri, ContinuousLinearMap.comp_zero,
        ContinuousMap.coe_zero, (models r).fourierOp_zero]

private lemma integral_continuousConv_biInvariant_mul_inv (K : Subgroup G) [CompactSpace K]
    {f₁ f₂ ω : C(G, ℂ)} (hf₁ : IsBiInvariant K f₁) :
    ∫ z : G, continuousConv f₁ f₂ z * ω z⁻¹ ∂haarProb G =
      ∫ y : G, f₁ y *
        (∫ w : G, f₂ w * (∫ k : K, ω (w⁻¹ * (k : G) * y⁻¹) ∂haarProb K) ∂haarProb G)
        ∂haarProb G := by
  let Ψ : C(G, C(G, ℂ)) :=
    ContinuousMap.curry ⟨fun p : G × G ↦ f₁ p.1 * f₂ (p.1⁻¹ * p.2), by fun_prop⟩
  have hint : Integrable Ψ (haarProb G) := integrable_continuousMap G Ψ
  have h12 : continuousConv f₁ f₂ = ∫ y, Ψ y ∂haarProb G := by
    ext z; rw [continuousConv_apply_eq_integral_inv_mul]
    simpa [Ψ] using (ContinuousMap.evalCLM ℂ z).integral_comp_comm hint
  let mulInvCLM : C(G, ℂ) →L[ℂ] C(G, ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun F ↦ ⟨fun z ↦ F z * ω z⁻¹, F.continuous.mul (ω.continuous.comp continuous_inv)⟩
        map_add' := fun _ _ ↦ by ext z; exact add_mul _ _ _
        map_smul' := fun _ _ ↦ by ext z; exact mul_assoc _ _ _ }
      ‖ω‖ fun F ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun z ↦ by
        change ‖F z * ω z⁻¹‖ ≤ ‖ω‖ * ‖F‖
        rw [norm_mul, mul_comm]
        exact mul_le_mul (ω.norm_coe_le_norm z⁻¹) (F.norm_coe_le_norm z)
          (norm_nonneg _) (norm_nonneg _)
  let Lω : C(G, ℂ) →L[ℂ] ℂ := (haarAverage G (𝕜 := ℂ) (V := ℂ)).comp mulInvCLM
  have hLω_apply (F : C(G, ℂ)) : Lω F = ∫ z, F z * ω z⁻¹ ∂haarProb G := by
    change haarAverage G (𝕜 := ℂ) (mulInvCLM F) = _; rw [haarAverage_apply]; rfl
  rw [← hLω_apply (continuousConv f₁ f₂), h12, ← Lω.integral_comp_comm hint]
  have h_step1 (y : G) : Lω (Ψ y) = f₁ y * ∫ w : G, f₂ w * ω (w⁻¹ * y⁻¹) ∂haarProb G := by
    rw [hLω_apply]
    dsimp only [Ψ, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
    simp_rw [mul_assoc]; rw [integral_const_mul]; congr 1
    rw [← integral_mul_left_eq_self (fun z ↦ f₂ (y⁻¹ * z) * ω z⁻¹) y]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
      dsimp only; rw [inv_mul_cancel_left, mul_inv_rev])
  simp_rw [h_step1]
  have h_shift (k : K) :
      ∫ y : G, f₁ y * (∫ w : G, f₂ w * ω (w⁻¹ * y⁻¹) ∂haarProb G) ∂haarProb G =
        ∫ y : G, f₁ y * (∫ w : G, f₂ w * ω (w⁻¹ * (k : G) * y⁻¹) ∂haarProb G) ∂haarProb G := by
    rw [← integral_mul_right_eq_self
      (fun y : G ↦ f₁ y * ∫ w : G, f₂ w * ω (w⁻¹ * y⁻¹) ∂haarProb G) ((k⁻¹ : K) : G)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hf₁.mul_right y k⁻¹, Subgroup.coe_inv, mul_inv_rev, inv_inv]; simp_rw [mul_assoc]
  let innerCM : C(K × G, ℂ) :=
    ((haarAverage G (𝕜 := ℂ) (V := ℂ) : C(C(G, ℂ), ℂ)).comp
      (ContinuousMap.curry ⟨fun q : (K × G) × G ↦ f₂ q.2 * ω (q.2⁻¹ * (q.1.1 : G) * q.1.2⁻¹),
        (f₂.continuous.comp continuous_snd).mul
          (ω.continuous.comp (((continuous_snd.inv.mul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
              (continuous_snd.comp continuous_fst).inv)))⟩))
  let Ω : C(K, C(G, ℂ)) :=
    ContinuousMap.curry ⟨fun p : K × G ↦ f₁ p.2 * innerCM p,
      (f₁.continuous.comp continuous_snd).mul innerCM.continuous⟩
  have hΩ_int : Integrable Ω (haarProb K) := integrable_continuousMap K Ω
  have h_avg : ∫ y : G, f₁ y * (∫ w : G, f₂ w * ω (w⁻¹ * y⁻¹) ∂haarProb G) ∂haarProb G =
      (haarAverage G (𝕜 := ℂ) (V := ℂ)) (∫ k : K, Ω k ∂haarProb K) := by
    rw [← (haarAverage G (𝕜 := ℂ) (V := ℂ)).integral_comp_comm hΩ_int]
    have hconst (k : K) : (haarAverage G (𝕜 := ℂ) (V := ℂ)) (Ω k) =
        ∫ y : G, f₁ y * (∫ w : G, f₂ w * ω (w⁻¹ * y⁻¹) ∂haarProb G) ∂haarProb G := by
      rw [h_shift k, haarAverage_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      change f₁ y * haarAverage G (𝕜 := ℂ) _ = _; rw [haarAverage_apply]; rfl
    simp [hconst]
  rw [h_avg, haarAverage_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hy : ∫ k : K, Ω k y ∂haarProb K = (∫ k : K, Ω k ∂haarProb K) y :=
    (ContinuousMap.evalCLM ℂ y).integral_comp_comm hΩ_int
  rw [← hy]
  change ∫ k : K, f₁ y * innerCM (k, y) ∂haarProb K = _
  rw [integral_const_mul]; congr 1
  let Ξ : C(K, C(G, ℂ)) :=
    ContinuousMap.curry ⟨fun q : K × G ↦ f₂ q.2 * ω (q.2⁻¹ * (q.1 : G) * y⁻¹), by fun_prop⟩
  have hΞ : Integrable Ξ (haarProb K) := integrable_continuousMap K Ξ
  have hcomm := (haarAverage G (𝕜 := ℂ) (V := ℂ)).integral_comp_comm hΞ
  refine (integral_congr_ae
    (Filter.Eventually.of_forall fun k ↦ (rfl : _ = haarAverage G (Ξ k)))).trans ?_
  rw [hcomm, haarAverage_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  have hw : ∫ k : K, Ξ k w ∂haarProb K = (∫ k : K, Ξ k ∂haarProb K) w :=
    (ContinuousMap.evalCLM ℂ w).integral_comp_comm hΞ
  rw [← hw]
  change ∫ k : K, f₂ w * ω (w⁻¹ * (k : G) * y⁻¹) ∂haarProb K = _
  rw [integral_const_mul]

private lemma eq_zero_of_star_integral_mul_eq_zero {f : C(G, ℂ)}
    (h0 : ∫ x : G, star f x * f x ∂haarProb G = 0) : f = 0 := by
  have hlp : ContinuousMap.toLp 2 (haarProb G) ℂ f = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp; rw [ContinuousMap.inner_toLp]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      rw [ContinuousMap.star_apply, RCLike.star_def, mul_comm])).trans h0
  exact ContinuousMap.toLp_injective (E := ℂ) (𝕜 := ℂ) (p := 2) (haarProb G)
    (hlp.trans (map_zero _).symm)

/-- For any nonzero `K`-bi-invariant `ω : C(G, ℂ)`, the pairing `f ↦ ∫ x, f x * ω x⁻¹ ∂haarProb G`
is nonvanishing on `biInvariantSubmodule ℂ K ℂ`. -/
theorem exists_biInvariant_integral_mul_inv_ne_zero (K : Subgroup G)
    {ω : C(G, ℂ)} (hω : IsBiInvariant K ω) (hne : ω ≠ 0) :
    ∃ f : C(G, ℂ), IsBiInvariant K f ∧ ∫ x : G, f x * ω x⁻¹ ∂haarProb G ≠ 0 := by
  refine ⟨convInvolution ω, hω.convInvolution, fun hint ↦ ?_⟩
  let ω_inv : C(G, ℂ) := ⟨fun x : G ↦ ω x⁻¹, ω.continuous.comp continuous_inv⟩
  have hω_inv_ne : ω_inv ≠ 0 := fun hz ↦
    hne (by ext x; simpa [ω_inv] using DFunLike.congr_fun hz x⁻¹)
  refine hω_inv_ne (eq_zero_of_star_integral_mul_eq_zero ?_)
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans hint
  dsimp only [ω_inv, ContinuousMap.star_apply, ContinuousMap.coe_mk]
  rw [convInvolution_apply]

private noncomputable def sphericalDefect (K : Subgroup G) [CompactSpace K] (ω : C(G, ℂ)) :
    C(G, C(G, ℂ)) :=
  ContinuousMap.curry ⟨fun p : G × G ↦
    haarAverage K (𝕜 := ℂ) (ContinuousMap.curry
      ⟨fun q : (G × G) × K ↦ ω (q.1.1⁻¹ * (q.2 : G) * q.1.2⁻¹),
        ω.continuous.comp ((((continuous_fst.comp continuous_fst).inv.mul
          (continuous_subtype_val.comp continuous_snd)).mul
            (continuous_snd.comp continuous_fst).inv))⟩ p) - ω p.1⁻¹ * ω p.2⁻¹, by fun_prop⟩

omit [CompactSpace G] in
private lemma sphericalDefect_apply (K : Subgroup G) [CompactSpace K] (ω : C(G, ℂ)) (w u : G) :
    sphericalDefect K ω w u =
      (∫ k : K, ω (w⁻¹ * (k : G) * u⁻¹) ∂haarProb K) - ω w⁻¹ * ω u⁻¹ := by
  dsimp only [sphericalDefect, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
  rw [haarAverage_apply]; rfl

omit [CompactSpace G] in
private lemma isBiInvariant_sphericalDefect_right (K : Subgroup G) [CompactSpace K] {ω : C(G, ℂ)}
    (hω : IsBiInvariant K ω) (w : G) : IsBiInvariant K (sphericalDefect K ω w) := by
  rw [isBiInvariant_iff]
  intro u k₁ k₂
  rw [sphericalDefect_apply, sphericalDefect_apply,
    show ω ((k₁ : G) * u * (k₂ : G))⁻¹ = ω u⁻¹ from hω.comp_inv.apply u k₁ k₂]
  congr 1
  rw [show ((k₁ : G) * u * (k₂ : G))⁻¹ = ((k₂⁻¹ : K) : G) * u⁻¹ * ((k₁⁻¹ : K) : G) by
    simp [mul_assoc]]
  have h_in (k : K) : ω (w⁻¹ * (k : G) * (((k₂⁻¹ : K) : G) * u⁻¹ * ((k₁⁻¹ : K) : G))) =
      ω (w⁻¹ * (((k * k₂⁻¹ : K) : G)) * u⁻¹) := by
    rw [show w⁻¹ * (k : G) * (((k₂⁻¹ : K) : G) * u⁻¹ * ((k₁⁻¹ : K) : G)) =
      (1 : G) * (w⁻¹ * (((k * k₂⁻¹ : K) : G)) * u⁻¹) * ((k₁⁻¹ : K) : G) by simp [mul_assoc]]
    exact hω.apply _ 1 k₁⁻¹
  simp_rw [h_in]
  exact integral_mul_right_eq_self (fun k : K ↦ ω (w⁻¹ * (k : G) * u⁻¹)) k₂⁻¹

omit [CompactSpace G] in
private lemma isBiInvariant_sphericalDefect_left (K : Subgroup G) [CompactSpace K] {ω : C(G, ℂ)}
    (hω : IsBiInvariant K ω) (u : G) :
    IsBiInvariant K fun w ↦ sphericalDefect K ω w u := by
  rw [isBiInvariant_iff]
  intro w k₁ k₂
  rw [sphericalDefect_apply, sphericalDefect_apply,
    show ω ((k₁ : G) * w * (k₂ : G))⁻¹ = ω w⁻¹ from hω.comp_inv.apply w k₁ k₂]
  congr 1
  rw [show ((k₁ : G) * w * (k₂ : G))⁻¹ = ((k₂⁻¹ : K) : G) * w⁻¹ * ((k₁⁻¹ : K) : G) by
    simp [mul_assoc]]
  have h_in (k : K) : ω ((((k₂⁻¹ : K) : G) * w⁻¹ * ((k₁⁻¹ : K) : G)) * (k : G) * u⁻¹) =
      ω (w⁻¹ * (((k₁⁻¹ * k : K) : G)) * u⁻¹) := by
    rw [show (((k₂⁻¹ : K) : G) * w⁻¹ * ((k₁⁻¹ : K) : G)) * (k : G) * u⁻¹ =
      ((k₂⁻¹ : K) : G) * (w⁻¹ * (((k₁⁻¹ * k : K) : G)) * u⁻¹) * (1 : G) by simp [mul_assoc]]
    exact hω.apply _ k₂⁻¹ 1
  simp_rw [h_in]
  exact integral_mul_left_eq_self (fun k : K ↦ ω (w⁻¹ * (k : G) * u⁻¹)) k₁⁻¹

private lemma integral_sphericalDefect (K : Subgroup G) [CompactSpace K] {f₁ f₂ ω : C(G, ℂ)}
    (hf₁ : IsBiInvariant K f₁) :
    (∫ z : G, continuousConv f₁ f₂ z * ω z⁻¹ ∂haarProb G) -
      (∫ u : G, f₁ u * ω u⁻¹ ∂haarProb G) * (∫ w : G, f₂ w * ω w⁻¹ ∂haarProb G) =
      ∫ u : G, f₁ u * (∫ w : G, f₂ w * sphericalDefect K ω w u ∂haarProb G) ∂haarProb G := by
  rw [integral_continuousConv_biInvariant_mul_inv K hf₁]
  have hrhs : (∫ u : G, f₁ u * ω u⁻¹ ∂haarProb G) * (∫ w : G, f₂ w * ω w⁻¹ ∂haarProb G) =
      ∫ u : G, f₁ u * (∫ w : G, f₂ w * (ω w⁻¹ * ω u⁻¹) ∂haarProb G) ∂haarProb G := by
    have hp (u : G) : (∫ w : G, f₂ w * (ω w⁻¹ * ω u⁻¹) ∂haarProb G) =
        ω u⁻¹ * ∫ w : G, f₂ w * ω w⁻¹ ∂haarProb G := by
      simp_rw [← mul_assoc]; rw [integral_mul_const, mul_comm]
    simp_rw [hp, ← mul_assoc]; rw [integral_mul_const]
  rw [hrhs]
  let k_cur : C(G, C(G, ℂ)) := ContinuousMap.curry ⟨fun p : G × G ↦
    haarAverage K (𝕜 := ℂ) (ContinuousMap.curry
      ⟨fun q : (G × G) × K ↦ ω (q.1.2⁻¹ * (q.2 : G) * q.1.1⁻¹),
        ω.continuous.comp ((((continuous_snd.comp continuous_fst).inv.mul
          (continuous_subtype_val.comp continuous_snd)).mul
            (continuous_fst.comp continuous_fst).inv))⟩ p), by fun_prop⟩
  let A_cm : C(G, ℂ) := ⟨fun u ↦ haarAverage G (𝕜 := ℂ) (f₂ * k_cur u),
    (haarAverage G (𝕜 := ℂ) (V := ℂ)).continuous.comp (continuous_const.mul k_cur.continuous)⟩
  let B_cm : C(G, ℂ) := ⟨fun u ↦ (∫ w : G, f₂ w * ω w⁻¹ ∂haarProb G) * ω u⁻¹, by fun_prop⟩
  have hA_eq (u : G) : A_cm u =
      ∫ w : G, f₂ w * (∫ k : K, ω (w⁻¹ * (k : G) * u⁻¹) ∂haarProb K) ∂haarProb G := by
    change haarAverage G (𝕜 := ℂ) _ = _; rw [haarAverage_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    change f₂ w * haarAverage K (𝕜 := ℂ) _ = _; rw [haarAverage_apply]; rfl
  have hB_eq (u : G) : B_cm u = ∫ w : G, f₂ w * (ω w⁻¹ * ω u⁻¹) ∂haarProb G := by
    dsimp only [B_cm, ContinuousMap.coe_mk]; simp_rw [← mul_assoc]
    exact (integral_mul_const _ _).symm
  simp_rw [← hA_eq, ← hB_eq]
  change (∫ u : G, (f₁ * A_cm : C(G, ℂ)) u ∂haarProb G) -
    (∫ u : G, (f₁ * B_cm : C(G, ℂ)) u ∂haarProb G) = _
  rw [← integral_sub (integrable_continuousMap G (f₁ * A_cm))
    (integrable_continuousMap G (f₁ * B_cm))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  change f₁ u * A_cm u - f₁ u * B_cm u = _
  rw [← mul_sub]; congr 1
  let m_cm : C(G, ℂ) := ⟨fun w ↦ ω w⁻¹ * ω u⁻¹,
    (ω.continuous.comp continuous_inv).mul continuous_const⟩
  rw [hA_eq u, hB_eq u]
  have hk_eq : (∫ w : G, f₂ w * (∫ k : K, ω (w⁻¹ * (k : G) * u⁻¹) ∂haarProb K) ∂haarProb G) =
      ∫ w : G, (f₂ * k_cur u : C(G, ℂ)) w ∂haarProb G :=
    integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
      change _ = f₂ w * haarAverage K (𝕜 := ℂ) _; rw [haarAverage_apply]; rfl)
  rw [hk_eq, show (∫ w : G, f₂ w * (ω w⁻¹ * ω u⁻¹) ∂haarProb G) =
      ∫ w : G, (f₂ * m_cm : C(G, ℂ)) w ∂haarProb G from rfl,
    ← integral_sub (integrable_continuousMap G (f₂ * k_cur u))
      (integrable_continuousMap G (f₂ * m_cm))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
    change f₂ w * k_cur u w - f₂ w * m_cm w = f₂ w * sphericalDefect K ω w u
    rw [sphericalDefect_apply, ← mul_sub]
    congr 2; change haarAverage K (𝕜 := ℂ) _ = _; rw [haarAverage_apply]; rfl)

/-- **Multiplicative functional characterization of zonal spherical functions:** for `ω : C(G, ℂ)`
with `IsBiInvariant K ω` and `ω ≠ 0`, `ω` is zonal spherical iff `f ↦ ∫ x, f x * ω x⁻¹ ∂haarProb G`
is multiplicative on `(biInvariantSubmodule ℂ K ℂ, continuousConv)`. -/
theorem isZonalSpherical_iff_continuousConv_integral_mul (K : Subgroup G) [CompactSpace K]
    {ω : C(G, ℂ)} (hω : IsBiInvariant K ω) (hne : ω ≠ 0) :
    IsZonalSpherical K ω ↔
      ∀ f₁ f₂ : C(G, ℂ), IsBiInvariant K f₁ → IsBiInvariant K f₂ →
        ∫ x : G, continuousConv f₁ f₂ x * ω x⁻¹ ∂haarProb G =
          (∫ x : G, f₁ x * ω x⁻¹ ∂haarProb G) * (∫ x : G, f₂ x * ω x⁻¹ ∂haarProb G) := by
  constructor
  · -- Step 1: A zonal spherical function annihilates `sphericalDefect`, giving multiplicativity.
    intro hz f₁ f₂ hf₁ _
    rw [← sub_eq_zero, integral_sphericalDefect K hf₁]
    have h0 (w u : G) : sphericalDefect K ω w u = 0 := by
      rw [sphericalDefect_apply, hz.integral_mul_eq, sub_self]
    simp [h0]
  · -- Step 2: Multiplicativity forces `G₂(u) = ∫ f₂(w) D_ω(w, u)` to vanish via `f₁ = star G₂`.
    intro hmult
    let Δflip : C(G, C(G, ℂ)) := ContinuousMap.curry
      ⟨fun p : G × G ↦ sphericalDefect K ω p.2 p.1,
        (ContinuousMap.uncurry (sphericalDefect K ω)).continuous.comp
          (continuous_snd.prodMk continuous_fst)⟩
    have hΔ_bi_w (u : G) : IsBiInvariant K (Δflip u) := isBiInvariant_sphericalDefect_left K hω u
    have h_inner_zero : ∀ (f₂ : C(G, ℂ)), IsBiInvariant K f₂ → ∀ u : G,
        ∫ w : G, f₂ w * sphericalDefect K ω w u ∂haarProb G = 0 := by
      intro f₂ hf₂
      let G₂ : C(G, ℂ) := ⟨fun u ↦ haarAverage G (𝕜 := ℂ) (f₂ * Δflip u),
        (haarAverage G (𝕜 := ℂ) (V := ℂ)).continuous.comp (continuous_const.mul Δflip.continuous)⟩
      have hG₂_eq (u : G) : G₂ u = ∫ w : G, f₂ w * sphericalDefect K ω w u ∂haarProb G := by
        change haarAverage G (𝕜 := ℂ) _ = _; rw [haarAverage_apply]; rfl
      have hG₂_bi : IsBiInvariant K G₂ := by
        rw [isBiInvariant_iff]
        intro u k₁ k₂
        rw [hG₂_eq, hG₂_eq]
        exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦
          congrArg (f₂ w * ·)
            ((isBiInvariant_sphericalDefect_right K hω w).apply u k₁ k₂))
      have hG₂_zero : G₂ = 0 := eq_zero_of_star_integral_mul_eq_zero <| by
        have hG₂_star : IsBiInvariant K (star G₂ : C(G, ℂ)) := hG₂_bi.star
        have hdef := integral_sphericalDefect K (f₂ := f₂) (ω := ω) hG₂_star
        refine (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)).trans
          (hdef.symm.trans (sub_eq_zero.mpr (hmult (star G₂) f₂ hG₂_star hf₂)))
        rw [hG₂_eq]
      exact fun u ↦ (hG₂_eq u).symm.trans (DFunLike.congr_fun hG₂_zero u)
    -- Step 3: Testing with `f₂ = star (Δflip y⁻¹)` yields `sphericalDefect = 0`, hence `ω 1 = 1`.
    have hprod : ∀ x y : G, ∫ k : K, ω (x * (k : G) * y) ∂haarProb K = ω x * ω y := fun x y ↦ by
      have h0 : Δflip y⁻¹ = 0 := eq_zero_of_star_integral_mul_eq_zero
        (h_inner_zero (star (Δflip y⁻¹)) (hΔ_bi_w y⁻¹).star y⁻¹)
      have hxy : sphericalDefect K ω x⁻¹ y⁻¹ = 0 := DFunLike.congr_fun h0 x⁻¹
      rwa [sphericalDefect_apply, inv_inv, inv_inv, sub_eq_zero] at hxy
    have h1 : ω 1 = 1 := by
      obtain ⟨y₀, hy₀⟩ : ∃ y₀ : G, ω y₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (ContinuousMap.ext hall)
      have heq := hprod 1 y₀
      have hconst (k : K) : ω (1 * (k : G) * y₀) = ω y₀ := by rw [one_mul]; exact hω.mul_left y₀ k
      simp_rw [hconst, integral_const, probReal_univ, one_smul] at heq
      exact mul_right_cancel₀ hy₀ (by linear_combination -heq)
    exact ⟨hω, h1, hprod⟩

private lemma integral_bochnerTerm_mul_inv (m : IrrepModel ℂ G)
    (T : EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) (ω : C(G, ℂ)) :
    ∫ x : G, bochnerTerm m T x * ω x⁻¹ ∂haarProb G =
      (m.dim : ℂ) * LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
        (m.fourierOp ω ∘L T).toLinearMap := by
  simp_rw [bochnerTerm_apply, mul_assoc]
  rw [integral_const_mul, ← integral_inv_eq_self
    (fun x : G ↦ LinearMap.trace ℂ _ (m.rep x ∘L T).toLinearMap * ω x⁻¹) (haarProb G)]
  congr 1
  let L : (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) →L[ℂ] ℂ :=
    (traceCLM ℂ (EuclideanSpace ℂ (Fin m.dim))).comp
      ((ContinuousLinearMap.compL ℂ
        (EuclideanSpace ℂ (Fin m.dim)) (EuclideanSpace ℂ (Fin m.dim))
        (EuclideanSpace ℂ (Fin m.dim))).flip T)
  have hint := m.integrable_smul_adjoint (integrable_continuousMap G ω)
  rw [m.fourierOp_def, show LinearMap.trace ℂ _
      ((∫ x, ω x • (m.rep x).adjoint ∂haarProb G) ∘L T).toLinearMap =
      L (∫ x, ω x • (m.rep x).adjoint ∂haarProb G) from (traceCLM_apply _).symm,
    ← L.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  rw [inv_inv, ContinuousLinearMap.smul_comp, map_smul, traceCLM_apply, smul_eq_mul,
    m.isUnitary.adjoint_eq_inv, mul_comm]

/-- **Classification of zonal spherical functions on a compact Gelfand pair:** under
`IsCompactGelfandPair G K` and `h : IsIrrepSkeleton models`, every zonal spherical function
`ω : C(G, ℂ)` equals `modelZonalSpherical K (models i)` for a unique `i : ι` with
`dim_ℂ V_i^K = 1`. -/
theorem existsUnique_eq_modelZonalSpherical {ι : Type*}
    {models : ι → IrrepModel ℂ G} (h : IsIrrepSkeleton models) (K : Subgroup G) [CompactSpace K]
    (hgelf : IsCompactGelfandPair G K) {ω : C(G, ℂ)} (hω : IsZonalSpherical K ω) :
    ∃! i : ι,
      Module.finrank ℂ (((models i).rep.restrict K.subtype).invariants) = 1 ∧
        ω = modelZonalSpherical K (models i) := by
  classical
  have hmult_dim := (h.isCompactGelfandPair_iff K).mp hgelf
  have hmult_alg :=
    (isZonalSpherical_iff_continuousConv_integral_mul K hω.isBiInvariant hω.ne_zero).mp hω
  have hex_i : ∃ i : ι, (models i).fourierOp ω ≠ 0 := by
    by_contra hall; push Not at hall
    exact hω.ne_zero (h.eq_of_fourierOp_eq_continuousMap fun i ↦ by
      rw [hall i, ContinuousMap.coe_zero, (models i).fourierOp_zero])
  obtain ⟨i, hi_ne⟩ := hex_i
  set P : ∀ j : ι,
      EuclideanSpace ℂ (Fin (models j).dim) →L[ℂ] EuclideanSpace ℂ (Fin (models j).dim) :=
    fun j ↦ ContRepresentation.subgroupProjector K (models j).rep (models j).continuous_rep
  have hscalar (j : ι) : ∃ c : ℂ, (models j).fourierOp ω = c • P j :=
    eq_smul_of_compressed_finrank_le_one (P j)
      (ContRepresentation.subgroupProjector_mem_invariants K _ _)
      (fun v hv ↦ ContRepresentation.subgroupProjector_eq_self_of_mem K _ _ hv)
      (hmult_dim j)
      ((models j).fourierOp_eq_subgroupProjector_comp_of_isBiInvariant K hω.isBiInvariant)
  choose c hc using hscalar
  have hPi_ne : P i ≠ 0 := fun h0 ↦
    hi_ne ((hc i).trans (ContinuousLinearMap.ext fun v ↦ by simp [h0]))
  have hci_ne : c i ≠ 0 := fun h0 ↦
    hi_ne ((hc i).trans (ContinuousLinearMap.ext fun v ↦ by simp [h0]))
  have hdim_i : Module.finrank ℂ (((models i).rep.restrict K.subtype).invariants) = 1 := by
    have hle := hmult_dim i
    rcases Nat.eq_zero_or_pos
      (Module.finrank ℂ (((models i).rep.restrict K.subtype).invariants)) with h0 | hpos
    · exfalso; apply hPi_ne
      have hS0 := Submodule.finrank_eq_zero.mp h0
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hm := ContRepresentation.subgroupProjector_mem_invariants K
        (models i).rep (models i).continuous_rep v
      rwa [hS0, Submodule.mem_bot] at hm
    · omega
  let e : ι → C(G, ℂ) := fun j ↦ ((models j).dim : ℂ) • modelZonalSpherical K (models j)
  have he_bi (j : ι) : IsBiInvariant K (e j) := (isBiInvariant_modelZonalSpherical K _).smul _
  have he_conv (j₁ j₂ : ι) :
      continuousConv (e j₁) (e j₂) = if j₁ = j₂ then e j₁ else 0 := by
    dsimp only [e]
    rw [continuousConv_smul_left, continuousConv_smul_right,
      continuousConv_modelZonalSpherical h K j₁ j₂]
    split_ifs with h12
    · subst h12
      have hd : ((models j₁).dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (models j₁).dim_pos.ne'
      rw [smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hd, mul_one]
    · simp
  have hΛ_e (j : ι) :
      ∫ x : G, e j x * ω x⁻¹ ∂haarProb G =
        ((models j).dim : ℂ) * c j *
          (Module.finrank ℂ (((models j).rep.restrict K.subtype).invariants) : ℂ) := by
    have he_syn : e j = bochnerTerm (models j) (P j) :=
      smul_modelZonalSpherical_eq_bochnerTerm K (models j)
    rw [he_syn, integral_bochnerTerm_mul_inv, hc j, ContinuousLinearMap.smul_comp,
      ContRepresentation.subgroupProjector_comp_self]
    change ((models j).dim : ℂ) * LinearMap.trace ℂ _ (c j • (P j).toLinearMap) = _
    rw [map_smul, smul_eq_mul,
      (ContRepresentation.isProj_subgroupProjector K (models j).rep
        (models j).continuous_rep).trace, ← mul_assoc]
  have hΛ_ei : ∫ x : G, e i x * ω x⁻¹ ∂haarProb G = 1 := by
    have hidem := hmult_alg (e i) (e i) (he_bi i) (he_bi i)
    simp only [he_conv i i, ↓reduceIte] at hidem
    have hΛ_ne : ∫ x : G, e i x * ω x⁻¹ ∂haarProb G ≠ 0 := by
      rw [hΛ_e i, hdim_i, Nat.cast_one, mul_one]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (models i).dim_pos.ne') hci_ne
    exact mul_left_cancel₀ hΛ_ne (by linear_combination -hidem)
  have hci_eq : c i = ((models i).dim : ℂ)⁻¹ := by
    have h1 := hΛ_ei
    rw [hΛ_e i, hdim_i, Nat.cast_one, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hcj_zero (j : ι) (hji : j ≠ i) : c j • P j = 0 := by
    rcases Nat.eq_zero_or_pos
      (Module.finrank ℂ (((models j).rep.restrict K.subtype).invariants)) with h0 | hpos
    · have hS0 := Submodule.finrank_eq_zero.mp h0
      have hPj0 : P j = 0 := ContinuousLinearMap.ext fun v ↦ by
        have hm := ContRepresentation.subgroupProjector_mem_invariants K
          (models j).rep (models j).continuous_rep v
        rwa [hS0, Submodule.mem_bot] at hm
      exact ContinuousLinearMap.ext fun v ↦ by simp [hPj0]
    · have hdim_j : Module.finrank ℂ (((models j).rep.restrict K.subtype).invariants) = 1 := by
        have hle := hmult_dim j; omega
      have northog := hmult_alg (e i) (e j) (he_bi i) (he_bi j)
      simp only [he_conv i j, hji.symm, ↓reduceIte, hΛ_ei, one_mul] at northog
      have h0_int : ∫ x : G, (0 : C(G, ℂ)) x * ω x⁻¹ ∂haarProb G = 0 := by simp
      rw [h0_int, hΛ_e j, hdim_j, Nat.cast_one, mul_one] at northog
      have hd : ((models j).dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (models j).dim_pos.ne'
      have hcj0 : c j = 0 := (mul_eq_zero.mp northog.symm).resolve_left hd
      exact ContinuousLinearMap.ext fun v ↦ by simp [hcj0]
  have hω_eq : ω = modelZonalSpherical K (models i) := by
    refine h.eq_of_fourierOp_eq_continuousMap fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      rw [hc j, hci_eq, fourierOp_modelZonalSpherical_self h K j]
    · rw [hc j, hcj_zero j hji, fourierOp_modelZonalSpherical_of_ne h K hji]
  refine ⟨i, ⟨hdim_i, hω_eq⟩, fun j ⟨hdim_j, hω_j⟩ ↦ ?_⟩
  by_contra hji
  have hf_eq : (models j).fourierOp ω = (models j).fourierOp (modelZonalSpherical K (models j)) :=
    congrArg (fun F : C(G, ℂ) ↦ (models j).fourierOp F) hω_j
  rw [hω_eq, fourierOp_modelZonalSpherical_of_ne h K hji,
    fourierOp_modelZonalSpherical_self h K j] at hf_eq
  have hd : ((models j).dim : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (models j).dim_pos.ne')
  have hPj0 : P j = 0 := (smul_eq_zero.mp hf_eq.symm).resolve_left hd
  have htr0 := congrArg (fun T : EuclideanSpace ℂ (Fin (models j).dim) →L[ℂ] _ ↦
    LinearMap.trace ℂ _ T.toLinearMap) hPj0
  rw [(ContRepresentation.isProj_subgroupProjector K (models j).rep
    (models j).continuous_rep).trace, hdim_j, Nat.cast_one, ContinuousLinearMap.toLinearMap_zero,
    map_zero] at htr0
  exact one_ne_zero htr0

end ZonalSphericalClassification

/-! ### Examples on `(S_3 × S_3, Δ(S_3))` -/

section ZonalSphericalWitnesses

/-- Discrete topology on `Equiv.Perm (Fin 3)` for zonal spherical function examples. -/
local instance instTopologicalSpacePermFinThreeZonal :
    TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥

/-- `DiscreteTopology` instance for `Equiv.Perm (Fin 3)` in zonal spherical examples. -/
local instance instDiscreteTopologyPermFinThreeZonal :
    DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- Borel measurable space on `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)` for zonal examples. -/
local instance instMeasurableSpaceProdPermFinThreeZonal :
    MeasurableSpace (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) :=
  borel (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))

/-- `BorelSpace` instance on `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)` for zonal examples. -/
local instance instBorelSpaceProdPermFinThreeZonal :
    BorelSpace (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- The non-constant alternating spherical function `(g, h) ↦ sign(g * h⁻¹)` on the non-abelian
compact Gelfand pair `(S_3 × S_3, Δ(S_3))`. -/
def permSignSpherical : C(Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3), ℂ) :=
  ⟨fun p ↦ ((Equiv.Perm.sign (p.1 * p.2⁻¹) : ℤ) : ℂ), continuous_of_discreteTopology⟩

/-- Pointwise evaluation of `PaperLib.RepresentationTheory.Compact.permSignSpherical`. -/
@[grind =] theorem permSignSpherical_apply (p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) :
    permSignSpherical p = ((Equiv.Perm.sign (p.1 * p.2⁻¹) : ℤ) : ℂ) := by
  rw [permSignSpherical]; rfl

/-- `permSignSpherical` is a non-constant zonal spherical function on the non-abelian compact
Gelfand pair `(S_3 × S_3, Δ(S_3))`. -/
theorem isZonalSpherical_permSignSpherical :
    IsZonalSpherical (Subgroup.diagonal (Equiv.Perm (Fin 3))) permSignSpherical := by
  refine isZonalSpherical_iff.mpr
    ⟨(isBiInvariant_iff _).mpr fun p k₁ k₂ ↦ ?_, by simp [permSignSpherical_apply], fun x y ↦ ?_⟩
  · have h1 : k₁.1.2 = k₁.1.1 := by simpa using k₁.2.symm
    have h2 : k₂.1.2 = k₂.1.1 := by simpa using k₂.2.symm
    rw [permSignSpherical_apply, permSignSpherical_apply]
    change ((Equiv.Perm.sign ((k₁.1.1 * p.1 * k₂.1.1) * (k₁.1.2 * p.2 * k₂.1.2)⁻¹) : ℤ) : ℂ) =
      ((Equiv.Perm.sign (p.1 * p.2⁻¹) : ℤ) : ℂ)
    rw [h1, h2]
    have hconj : (k₁.1.1 * p.1 * k₂.1.1) * (k₁.1.1 * p.2 * k₂.1.1)⁻¹ =
        k₁.1.1 * (p.1 * p.2⁻¹) * k₁.1.1⁻¹ := by group
    rw [hconj, map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign k₁.1.1), mul_inv_cancel_right]
  · have hconst (k : Subgroup.diagonal (Equiv.Perm (Fin 3))) :
        permSignSpherical (x * (k : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) * y) =
          permSignSpherical x * permSignSpherical y := by
      have hk : k.1.2 = k.1.1 := by simpa using k.2.symm
      rw [permSignSpherical_apply, permSignSpherical_apply, permSignSpherical_apply]
      change ((Equiv.Perm.sign ((x.1 * k.1.1 * y.1) * (x.2 * k.1.2 * y.2)⁻¹) : ℤ) : ℂ) =
        ((Equiv.Perm.sign (x.1 * x.2⁻¹) : ℤ) : ℂ) * ((Equiv.Perm.sign (y.1 * y.2⁻¹) : ℤ) : ℂ)
      rw [hk]
      have hmul : (x.1 * k.1.1 * y.1) * (x.2 * k.1.1 * y.2)⁻¹ =
          x.1 * k.1.1 * y.1 * y.2⁻¹ * k.1.1⁻¹ * x.2⁻¹ := by group
      rw [hmul, map_mul, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv,
        map_mul, map_mul, map_inv, map_inv]
      have hab : Equiv.Perm.sign x.1 * Equiv.Perm.sign k.1.1 * Equiv.Perm.sign y.1 *
          (Equiv.Perm.sign y.2)⁻¹ * (Equiv.Perm.sign k.1.1)⁻¹ * (Equiv.Perm.sign x.2)⁻¹ =
          Equiv.Perm.sign x.1 * (Equiv.Perm.sign x.2)⁻¹ *
            (Equiv.Perm.sign y.1 * (Equiv.Perm.sign y.2)⁻¹) := by
        calc _ = (Equiv.Perm.sign k.1.1 * (Equiv.Perm.sign k.1.1)⁻¹) *
              (Equiv.Perm.sign x.1 * (Equiv.Perm.sign x.2)⁻¹ *
                (Equiv.Perm.sign y.1 * (Equiv.Perm.sign y.2)⁻¹)) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel, one_mul]
      rw [hab, Units.val_mul, Int.cast_mul]
    simp_rw [hconst, integral_const, probReal_univ, one_smul]

/-- `permSignSpherical` is non-constant on `S_3 × S_3`. -/
theorem permSignSpherical_ne_const (c : ℂ) :
    permSignSpherical ≠ ContinuousMap.const _ c := by
  intro h
  have h1 := DFunLike.congr_fun h (1, 1)
  have h2 := DFunLike.congr_fun h (Equiv.swap 0 1, 1)
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  rw [permSignSpherical_apply, ContinuousMap.const_apply] at h1 h2
  change ((Equiv.Perm.sign ((1 : Equiv.Perm (Fin 3)) * 1⁻¹) : ℤ) : ℂ) = c at h1
  change ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * 1⁻¹) : ℤ) : ℂ) = c at h2
  rw [inv_one, mul_one, map_one, Units.val_one, Int.cast_one] at h1
  rw [inv_one, mul_one, hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h2
  rw [← h1] at h2; norm_num at h2

/-- `(1 / 2) • (1 + permSignSpherical)` is `Δ(S_3)`-bi-invariant on `S_3 × S_3`. -/
theorem isBiInvariant_half_one_add_permSignSpherical :
    IsBiInvariant (Subgroup.diagonal (Equiv.Perm (Fin 3)))
      ((2 : ℂ)⁻¹ •
        ((1 : C(Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3), ℂ)) + permSignSpherical)) := by
  rw [isBiInvariant_iff]
  intro p k₁ k₂
  change (2 : ℂ)⁻¹ * (1 + permSignSpherical ((k₁ : _) * p * (k₂ : _))) =
    (2 : ℂ)⁻¹ * (1 + permSignSpherical p)
  rw [isZonalSpherical_permSignSpherical.isBiInvariant.apply]

/-- `(1 / 2) • (1 + permSignSpherical)` evaluates to `1` at `(1, 1)`. -/
theorem half_one_add_permSignSpherical_one :
    ((2 : ℂ)⁻¹ •
      ((1 : C(Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3), ℂ)) + permSignSpherical)) (1, 1) = 1 := by
  change (2 : ℂ)⁻¹ * (1 + permSignSpherical 1) = 1
  rw [isZonalSpherical_permSignSpherical.map_one]
  norm_num

/-- **Negative `[Nontrivial]` witness for `IsZonalSpherical`:** `(1 / 2) • (1 + permSignSpherical)`
is `Δ(S_3)`-bi-invariant and evaluates to `1` at `(1, 1)`, yet fails the spherical product
formula on `(S_3 × S_3, Δ(S_3))`. -/
theorem not_isZonalSpherical_half_one_add_permSignSpherical :
    ¬ IsZonalSpherical (Subgroup.diagonal (Equiv.Perm (Fin 3)))
      ((2 : ℂ)⁻¹ •
        ((1 : C(Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3), ℂ)) + permSignSpherical)) := by
  intro hz
  set x : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) := (Equiv.swap 0 1, 1)
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := Equiv.Perm.sign_swap (by decide)
  have hωx : permSignSpherical x = -1 := by
    rw [permSignSpherical_apply]
    change ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * 1⁻¹) : ℤ) : ℂ) = -1
    rw [inv_one, mul_one, hs]; norm_num
  have hmul : ∀ k : Subgroup.diagonal (Equiv.Perm (Fin 3)),
      ((2 : ℂ)⁻¹ • ((1 : C(Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3), ℂ)) + permSignSpherical))
        (x * (k : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) * x) = 1 := fun k ↦ by
    have hk : k.1.2 = k.1.1 := by simpa using k.2.symm
    have hsign :
        permSignSpherical (x * (k : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) * x) = 1 := by
      rw [permSignSpherical_apply]
      change ((Equiv.Perm.sign ((Equiv.swap 0 1 * k.1.1 * Equiv.swap 0 1) *
        (1 * k.1.2 * 1)⁻¹) : ℤ) : ℂ) = 1
      rw [hk]
      have hconj : (Equiv.swap 0 1 * k.1.1 * Equiv.swap 0 1) * (1 * k.1.1 * 1)⁻¹ =
          Equiv.swap 0 1 * k.1.1 * Equiv.swap 0 1 * k.1.1⁻¹ := by group
      rw [hconj, map_mul, map_mul, map_mul, map_inv, hs]
      simp [mul_comm]
    change (2 : ℂ)⁻¹ * (1 + permSignSpherical (x * (k : _) * x)) = 1
    rw [hsign]; norm_num
  have hprod := hz.integral_mul_eq x x
  simp_rw [hmul, integral_const, probReal_univ, one_smul] at hprod
  change (1 : ℂ) = ((2 : ℂ)⁻¹ * (1 + permSignSpherical x)) *
    ((2 : ℂ)⁻¹ * (1 + permSignSpherical x)) at hprod
  rw [hωx] at hprod; norm_num at hprod

end ZonalSphericalWitnesses

end PaperLib.RepresentationTheory.Compact
