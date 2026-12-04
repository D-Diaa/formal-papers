module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.PDE.AlexandrovDirichlet.ConvexEnvelope
public import PaperLib.Analysis.Viscosity.ConeComparison
public import PaperLib.Analysis.Viscosity.NormalizedPLaplacian.Jet
public import PaperLib.Geometry.WeakFinsler.MinkowskiFun
public import Mathlib.Topology.Order.LocalExtr

import PaperLib.Analysis.PDE.FullyNonlinear.ConvexOperator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Viscosity Theory and Comparison Principle for the Convex Envelope PDE

Develops the coordinate-free viscosity solution theory on finite-dimensional real inner product
spaces for `-λ₁(D²u) = 0`, where `λ₁(D²φ)(x) = TauCeti.PDE.symmMinEigenvalue
(TauCeti.hessianOperator φ x)`, characterizing `TauCeti.boundaryConvexEnvelope`:

- **Strict convexity domain bridges**:
  `PaperLib.Convex.IsStrictlyConvexDomain.hasStrictSupportingHyperplanes`,
  `PaperLib.Convex.isStrictlyConvexDomain_iff_pde`,
  `PaperLib.Convex.isStrictlyConvexDomain_iff_hasStrictSupportingHyperplanes`, and
  `PaperLib.Convex.IsStrictlyConvexDomain.openSegment_subset_of_mem_closure`.
- **Hessian eigenvalue & operator shift API**:
  `PaperLib.FullyNonlinearElliptic.symmMinEigenvalue_add_smul_id`,
  `hessianOperator_{affine,add_const,add_affine,add_quad_sub}`,
  `symmMinEigenvalue_hessianOperator_add_quad_sub`, `norm_hessianOperator_sub_eq`,
  `abs_symmMinEigenvalue_hessianOperator_sub_le`, and
  `symmMinEigenvalue_hessianOperator_eq_minEigenvalue`.
- **Viscosity theory & comparison**:
  `PaperLib.FullyNonlinearElliptic.IsConvexEnvelopeViscositySubsol` (`_def`, `_iff`,
  `_iff_isViscosityConvexOn`, `_iff_isLocalMaxOn`), `IsConvexEnvelopeViscositySupersol` (`_def`,
  `_iff`, `_iff_isLocalMinOn`), `IsConvexEnvelopeViscositySol` (`_def`, `_iff`),
  `isConvexEnvelopeViscositySubsol_of_convexOn`,
  `convexOn_of_isConvexEnvelopeViscositySubsol_of_continuousOn`,
  `convexOn_of_isConvexEnvelopeViscositySubsol`, and `convexEnvelopeViscosityComparison`.
- **Convex envelope PDE characterization & witnesses**:
  `isConvexEnvelopeViscositySol_boundaryConvexEnvelope`,
  `eq_boundaryConvexEnvelope_of_isConvexEnvelopeViscositySol`,
  `fin2_affine_isConvexEnvelopeViscositySol`, and
  `fin2_neg_normSq_not_isConvexEnvelopeViscositySubsol`.
-/

public section

noncomputable section

open Convex Filter InnerProductSpace Matrix Set Topology
open scoped InnerProductSpace

namespace PaperLib.Convex

section StrictConvexityBridges

private lemma exists_add_smul_mem_open {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set E} (hopen : IsOpen Ω) {z : E} (hz : z ∈ Ω)
    {v : E} (hv : v ≠ 0) : ∃ t : ℝ, 0 < t ∧ z + t • v ∈ Ω := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z hz
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht_pos : 0 < ε / (2 * ‖v‖) := div_pos hε (mul_pos two_pos hv_pos)
  refine ⟨ε / (2 * ‖v‖), ht_pos, hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
  calc ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp [hv_pos.ne']
    _ < ε := half_lt_self hε

private lemma inner_le_on_closure_of_intrinsic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set E} (hopen : IsOpen Ω) {a : E} {b : ℝ}
    (hle : ∀ y ∈ intrinsicInterior ℝ Ω, ⟪a, y⟫_ℝ ≤ b) :
    ∀ y ∈ closure Ω, ⟪a, y⟫_ℝ ≤ b :=
  closure_minimal
    (fun y hy ↦ hle y (interior_subset_intrinsicInterior (hopen.interior_eq.symm ▸ hy)))
    (isClosed_le (innerSL ℝ a).continuous continuous_const)

private lemma not_mem_open_of_mem_supporting_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set E} (hopen : IsOpen Ω) {a : E} {b : ℝ} (ha : a ≠ 0)
    (hle : ∀ y ∈ closure Ω, ⟪a, y⟫_ℝ ≤ b) {z : E} (hz_eq : ⟪a, z⟫_ℝ = b) : z ∉ Ω := by
  intro hzΩ
  obtain ⟨t, ht_pos, hwΩ⟩ := exists_add_smul_mem_open hopen hzΩ ha
  have hle_w := hle (z + t • a) (subset_closure hwΩ)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hz_eq] at hle_w
  linarith [mul_pos ht_pos (sq_pos_of_pos (norm_pos_iff.mpr ha))]

/-- Every strictly convex domain in a finite-dimensional real inner product space has strict
supporting hyperplanes at every frontier point. -/
theorem IsStrictlyConvexDomain.hasStrictSupportingHyperplanes {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsStrictlyConvexDomain Ω) :
    TauCeti.HasStrictSupportingHyperplanes Ω := by
  rw [TauCeti.hasStrictSupportingHyperplanes_iff]
  intro x hx
  obtain ⟨A, hA⟩ := exists_isSupportHyperplaneAt_of_mem_frontier hΩ.convex hx
  obtain ⟨_, a, b, ha_ne, rfl, hle_ri⟩ := hA.1
  have hx_eq : ⟪a, x⟫_ℝ = b := hA.2.2
  have hle_cl : ∀ y ∈ closure Ω, ⟪a, y⟫_ℝ ≤ b := inner_le_on_closure_of_intrinsic hΩ.isOpen hle_ri
  have huniq := (isStrictlyConvexDomain_iff_unique_frontier_inter hΩ.isOpen hΩ.convex).mp hΩ
    (PaperLib.AffineSubspace.innerEqHyperplane a b) ⟨hA.1.1, a, b, ha_ne, rfl, hle_ri⟩
  refine ⟨a, fun y hy hyx ↦ ?_⟩
  rw [inner_sub_right, hx_eq]
  refine sub_lt_zero.mpr (lt_of_le_of_ne (hle_cl y hy) fun heq ↦ ?_)
  have hy_not : y ∉ Ω := not_mem_open_of_mem_supporting_eq hΩ.isOpen ha_ne hle_cl heq
  have hy_fr : y ∈ frontier Ω := ⟨hy, hΩ.isOpen.interior_eq.symm ▸ hy_not⟩
  obtain ⟨z₀, _, hz₀_uniq⟩ := huniq
  exact hyx ((hz₀_uniq y ⟨hy_fr, heq⟩).trans (hz₀_uniq x ⟨hx, hx_eq⟩).symm)

/-- In a complete real inner product space, `Convex.IsStrictlyConvexDomain` agrees with
`TauCeti.PDE.IsStrictlyConvexDomain`. -/
theorem isStrictlyConvexDomain_iff_pde {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} :
    IsStrictlyConvexDomain Ω ↔ TauCeti.PDE.IsStrictlyConvexDomain Ω := by
  constructor
  · intro hΩ
    refine (TauCeti.PDE.isStrictlyConvexDomain_iff Ω).mpr ⟨hΩ.isOpen, hΩ.convex, fun H hH ↦ ?_⟩
    rw [TauCeti.PDE.isSupportingHyperplane_iff] at hH
    obtain ⟨q, α, hq_ne, rfl, hle_cl, z₀, hz₀_cl, hz₀_H⟩ := hH
    let A := PaperLib.AffineSubspace.innerEqHyperplane q α
    have hA : IsSupportHyperplane Ω A := by
      refine ⟨⟨z₀, hz₀_cl, hz₀_H⟩, q, α, hq_ne, rfl, fun y hy ↦ ?_⟩
      exact hle_cl y (subset_closure (intrinsicInterior_subset hy))
    obtain ⟨x₀, hx₀, hx₀_uniq⟩ :=
      (isStrictlyConvexDomain_iff_unique_frontier_inter hΩ.isOpen hΩ.convex).mp hΩ A hA
    refine ⟨x₀, ⟨hx₀.1.1, hx₀.2⟩, fun y ⟨hy_cl, hy_H⟩ ↦ ?_⟩
    have hy_not : y ∉ Ω := not_mem_open_of_mem_supporting_eq hΩ.isOpen hq_ne hle_cl hy_H
    exact hx₀_uniq y ⟨⟨hy_cl, hΩ.isOpen.interior_eq.symm ▸ hy_not⟩, hy_H⟩
  · intro hΩ
    rcases (TauCeti.PDE.isStrictlyConvexDomain_iff Ω).mp hΩ with ⟨hopen, hconv, huniq⟩
    refine isStrictlyConvexDomain_iff.mpr ⟨hopen, hconv, fun x y hx hy hxy hseg ↦ ?_⟩
    have hne : Ω.Nonempty := closure_nonempty_iff.mp ⟨x, hx.1⟩
    set m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hm_fr : m ∈ frontier Ω :=
      hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    obtain ⟨H, hH, hmH⟩ := TauCeti.PDE.exists_isSupportingHyperplane_of_convex hopen hconv hne hm_fr
    rw [TauCeti.PDE.isSupportingHyperplane_iff] at hH
    obtain ⟨q, α, hq_ne, rfl, hle_cl, _⟩ := hH
    have hm_eq : ⟪q, m⟫_ℝ = α := hmH
    have hx_le : ⟪q, x⟫_ℝ ≤ α := hle_cl x hx.1
    have hy_le : ⟪q, y⟫_ℝ ≤ α := hle_cl y hy.1
    have hm_val : ⟪q, m⟫_ℝ = (1 / 2 : ℝ) * ⟪q, x⟫_ℝ + (1 / 2 : ℝ) * ⟪q, y⟫_ℝ := by
      simp only [m, inner_add_right, real_inner_smul_right]
    have hx_eq : ⟪q, x⟫_ℝ = α := by linarith
    have hy_eq : ⟪q, y⟫_ℝ = α := by linarith
    obtain ⟨z₀, _, hz₀_uniq⟩ := huniq {z : E | ⟪q, z⟫_ℝ = α}
      ((TauCeti.PDE.isSupportingHyperplane_iff _ _).mpr
        ⟨q, α, hq_ne, rfl, hle_cl, ⟨m, hm_fr.1, hmH⟩⟩)
    exact hxy ((hz₀_uniq x ⟨hx.1, hx_eq⟩).trans (hz₀_uniq y ⟨hy.1, hy_eq⟩).symm)

/-- On an open convex domain in a finite-dimensional real inner product space, strict convexity
is equivalent to `TauCeti.HasStrictSupportingHyperplanes`. -/
theorem isStrictlyConvexDomain_iff_hasStrictSupportingHyperplanes {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) :
    IsStrictlyConvexDomain Ω ↔ TauCeti.HasStrictSupportingHyperplanes Ω := by
  refine ⟨fun hΩ ↦ PaperLib.Convex.IsStrictlyConvexDomain.hasStrictSupportingHyperplanes hΩ,
    fun hstrict ↦ ?_⟩
  refine isStrictlyConvexDomain_iff.mpr ⟨hopen, hconv, fun x y hx hy hxy hseg ↦ ?_⟩
  set m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm_fr : m ∈ frontier Ω :=
    hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨q, hq⟩ := (TauCeti.hasStrictSupportingHyperplanes_iff.mp hstrict) m hm_fr
  have hxm : x ≠ m := fun heq ↦ hxy (by
    have h1 : (1 / 2 : ℝ) • (x - y) = 0 := by
      calc (1 / 2 : ℝ) • (x - y) = x - m := by dsimp only [m]; module
        _ = 0 := sub_eq_zero.mpr heq
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (by norm_num)))
  have hym : y ≠ m := fun heq ↦ hxy (by
    have h1 : (1 / 2 : ℝ) • (y - x) = 0 := by
      calc (1 / 2 : ℝ) • (y - x) = y - m := by dsimp only [m]; module
        _ = 0 := sub_eq_zero.mpr heq
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (by norm_num))).symm)
  have h1 := hq x hx.1 hxm
  have h2 := hq y hy.1 hym
  have hsum : (x - m) + (y - m) = 0 := by dsimp only [m]; module
  have hzero : ⟪q, (x - m) + (y - m)⟫_ℝ = 0 := by rw [hsum, inner_zero_right]
  rw [inner_add_right] at hzero
  linarith

/-- In a finite-dimensional real inner product space, every open line segment between distinct
points of `closure Ω` for a strictly convex domain `Ω` lies strictly inside `Ω`. -/
theorem IsStrictlyConvexDomain.openSegment_subset_of_mem_closure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsStrictlyConvexDomain Ω)
    {x y : E} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) (hxy : x ≠ y) :
    openSegment ℝ x y ⊆ Ω := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  have hz_cl : a • x + b • y ∈ closure Ω := hΩ.convex.closure hx hy ha.le hb.le hab
  by_contra hz_not
  have hz_fr : a • x + b • y ∈ frontier Ω := ⟨hz_cl, hΩ.isOpen.interior_eq.symm ▸ hz_not⟩
  obtain ⟨q, hq⟩ := (TauCeti.hasStrictSupportingHyperplanes_iff.mp
    (PaperLib.Convex.IsStrictlyConvexDomain.hasStrictSupportingHyperplanes hΩ)) _ hz_fr
  have hxz : x ≠ a • x + b • y := by
    intro heq
    have hdiff : b • (x - y) = 0 := by
      calc b • (x - y) = (a + b) • x - (a • x + b • y) := by module
        _ = x - (a • x + b • y) := by rw [hab, one_smul]
        _ = 0 := sub_eq_zero.mpr heq
    exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hb.ne'))
  have hyz : y ≠ a • x + b • y := by
    intro heq
    have hdiff : a • (y - x) = 0 := by
      calc a • (y - x) = (a + b) • y - (a • x + b • y) := by module
        _ = y - (a • x + b • y) := by rw [hab, one_smul]
        _ = 0 := sub_eq_zero.mpr heq
    exact hxy.symm (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left ha.ne'))
  have h1 := hq x hx hxz
  have h2 := hq y hy hyz
  have hsum : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = 0 := by
    calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
        = (1 - (a + b)) • (a • x + b • y) := by module
      _ = 0 := by rw [hab, sub_self, zero_smul]
  have hzero : ⟪q, a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))⟫_ℝ = 0 := by
    rw [hsum, inner_zero_right]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hzero
  nlinarith [mul_neg_of_pos_of_neg ha h1, mul_neg_of_pos_of_neg hb h2]

end StrictConvexityBridges

end PaperLib.Convex

namespace PaperLib.FullyNonlinearElliptic

section HessianEigenvalueShifts

private lemma hasFDerivAt_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  convert h using 1
  · ext w; simp
  · ext v; simp [real_inner_comm]; ring

private lemma upperSemicontinuousOn_sub_lower {α : Type*} [TopologicalSpace α] {s : Set α}
    {u v : α → ℝ} (hu : UpperSemicontinuousOn u s) (hv : LowerSemicontinuousOn v s) :
    UpperSemicontinuousOn (fun z ↦ u z - v z) s := by
  intro x hx y hy
  set ε : ℝ := (y - (u x - v x)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hy)
  have hev1 : ∀ᶠ x' in 𝓝[s] x, u x' < u x + ε := hu x hx (u x + ε) (by linarith)
  have hev2 : ∀ᶠ x' in 𝓝[s] x, v x - ε < v x' := hv x hx (v x - ε) (by linarith)
  refine (hev1.and hev2).mono fun x' ⟨h1, h2⟩ ↦ ?_
  dsimp only [ε] at h1 h2 ⊢
  linarith

section OperatorRayleigh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adding a scalar multiple of the identity operator shifts `TauCeti.PDE.symmMinEigenvalue` by
that scalar on any nontrivial inner product space. -/
theorem symmMinEigenvalue_add_smul_id [Nontrivial E] (X : E →L[ℝ] E) (a : ℝ) :
    TauCeti.PDE.symmMinEigenvalue (X + a • ContinuousLinearMap.id ℝ E) =
      TauCeti.PDE.symmMinEigenvalue X + a := by
  have hne : ((fun v : E ↦ ⟪X v, v⟫_ℝ) '' Metric.sphere 0 1).Nonempty :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).image _
  have hne_shift :
      ((fun v : E ↦ ⟪(X + a • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ) ''
        Metric.sphere 0 1).Nonempty :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).image _
  have hle_shift : ∀ v ∈ Metric.sphere (0 : E) 1,
      ⟪(X + a • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ = ⟪X v, v⟫_ℝ + a := fun v hv ↦ by
    have hnv : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hnv, one_pow, mul_one]
  apply le_antisymm
  · have hle : TauCeti.PDE.symmMinEigenvalue (X + a • ContinuousLinearMap.id ℝ E) - a ≤
        TauCeti.PDE.symmMinEigenvalue X := by
      rw [TauCeti.PDE.symmMinEigenvalue_def X]
      refine le_csInf hne ?_
      rintro _ ⟨v, hv, rfl⟩
      have h1 := TauCeti.PDE.symmMinEigenvalue_le_inner_of_mem_sphere
        (X + a • ContinuousLinearMap.id ℝ E) hv
      rw [hle_shift v hv] at h1
      linarith
    linarith
  · rw [TauCeti.PDE.symmMinEigenvalue_def (X + a • ContinuousLinearMap.id ℝ E)]
    refine le_csInf hne_shift ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [hle_shift v hv]
    linarith [TauCeti.PDE.symmMinEigenvalue_le_inner_of_mem_sphere X hv]

end OperatorRayleigh

section HessianOperatorAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Adding a constant leaves `TauCeti.hessianOperator` unchanged. -/
theorem hessianOperator_add_const (φ : E → ℝ) (c : ℝ) (x₀ : E) :
    TauCeti.hessianOperator (fun y ↦ φ y + c) x₀ = TauCeti.hessianOperator φ x₀ := by
  rw [TauCeti.hessianOperator_eq_continuousLinearMapOfBilin,
    TauCeti.hessianOperator_eq_continuousLinearMapOfBilin]
  have hfd : fderiv ℝ (fun y ↦ φ y + c) = fderiv ℝ φ := by
    funext y
    exact fderiv_add_const c
  rw [hfd]

/-- Affine functions have zero `TauCeti.hessianOperator`. -/
theorem hessianOperator_affine (ℓ : E →L[ℝ] ℝ) (c : ℝ) (x₀ : E) :
    TauCeti.hessianOperator (fun y ↦ ℓ y + c) x₀ = 0 := by
  rw [hessianOperator_add_const]
  have hfd : fderiv ℝ (fun y : E ↦ ℓ y) = fun _ ↦ ℓ := by
    funext y
    exact ℓ.hasFDerivAt.fderiv
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_right ℝ; intro w
  rw [TauCeti.inner_hessianOperator_left, hfd, fderiv_const_apply]
  simp

/-- Adding an affine function preserves `TauCeti.hessianOperator` at a `C²` point. -/
theorem hessianOperator_add_affine {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀)
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    TauCeti.hessianOperator (fun y ↦ φ y + ℓ y + c) x₀ = TauCeti.hessianOperator φ x₀ := by
  rw [hessianOperator_add_const]
  have hev_diff : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hev_fd : fderiv ℝ (fun y ↦ φ y + ℓ y) =ᶠ[𝓝 x₀] fun y ↦ fderiv ℝ φ y + ℓ := by
    refine hev_diff.mono fun y hy ↦ ?_
    exact (hy.hasFDerivAt.add ℓ.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x₀ :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_right ℝ; intro w
  rw [TauCeti.inner_hessianOperator_left, TauCeti.inner_hessianOperator_left, hev_fd.fderiv_eq]
  have hadd := (hd.hasFDerivAt.add (hasFDerivAt_const ℓ x₀)).fderiv
  rw [show (fun y ↦ fderiv ℝ φ y + ℓ) = fderiv ℝ φ + fun _ ↦ ℓ from rfl, hadd]
  simp

/-- Adding `c * ‖y - x₀‖ ^ 2` shifts `TauCeti.hessianOperator` at `x₀` by
`(2 * c) • ContinuousLinearMap.id ℝ E`. -/
theorem hessianOperator_add_quad_sub {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) (c : ℝ) :
    TauCeti.hessianOperator (fun y ↦ φ y + c * ‖y - x₀‖ ^ 2) x₀ =
      TauCeti.hessianOperator φ x₀ + (2 * c) • ContinuousLinearMap.id ℝ E := by
  have hev_diff : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hev_fd : fderiv ℝ (fun y ↦ φ y + c * ‖y - x₀‖ ^ 2) =ᶠ[𝓝 x₀]
      fun y ↦ fderiv ℝ φ y + (2 * c) • innerSL ℝ (y - x₀) := by
    refine hev_diff.mono fun y hy ↦ ?_
    have hsub : HasFDerivAt (fun w : E ↦ w - x₀) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const x₀
    have hcomp : HasFDerivAt (fun w : E ↦ ‖w - x₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - x₀)) y := by
      have h0 := (hasFDerivAt_norm_sq (y - x₀)).comp y hsub
      exact h0.congr_fderiv (ContinuousLinearMap.comp_id _)
    have hquad : HasFDerivAt (fun w : E ↦ c * ‖w - x₀‖ ^ 2)
        ((2 * c) • innerSL ℝ (y - x₀)) y :=
      (hcomp.const_mul c).congr_fderiv (by ext v; simp; ring)
    exact (hy.hasFDerivAt.add hquad).fderiv
  have hd1 : DifferentiableAt ℝ (fderiv ℝ φ) x₀ :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let inCLM : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hd2 : HasFDerivAt (fun y : E ↦ (2 * c) • innerSL ℝ (y - x₀)) ((2 * c) • inCLM) x₀ :=
    ((inCLM.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)).const_smul
      (2 * c)).congr_fderiv (by ext y v; simp [inCLM])
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_right ℝ; intro w
  rw [TauCeti.inner_hessianOperator_left, hev_fd.fderiv_eq]
  have hadd := hd1.hasFDerivAt.add hd2
  rw [show (fun y ↦ fderiv ℝ φ y + (2 * c) • innerSL ℝ (y - x₀)) =
    fderiv ℝ φ + fun y ↦ (2 * c) • innerSL ℝ (y - x₀) from rfl, hadd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_smul_left, TauCeti.inner_hessianOperator_left, inCLM, smul_eq_mul]
  rw [innerSL_apply_apply]

/-- Quadratic shift law for `TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator φ x₀)`. -/
theorem symmMinEigenvalue_hessianOperator_add_quad_sub [Nontrivial E]
    {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) (c : ℝ) :
    TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator (fun y ↦ φ y + c * ‖y - x₀‖ ^ 2) x₀) =
      TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator φ x₀) + 2 * c := by
  rw [hessianOperator_add_quad_sub hφ c, symmMinEigenvalue_add_smul_id]

/-- Operator norm of a Hessian operator difference coincides with the second Fréchet derivative
operator norm difference. -/
theorem norm_hessianOperator_sub_eq (φ : E → ℝ) (x y : E) :
    ‖TauCeti.hessianOperator φ x - TauCeti.hessianOperator φ y‖ =
      ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ := by
  have hnorm_v : ∀ v : E,
      ‖(TauCeti.hessianOperator φ x - TauCeti.hessianOperator φ y) v‖ =
        ‖(fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y) v‖ := fun v ↦ by
    rw [← (InnerProductSpace.toDual ℝ E).norm_map, sub_apply, map_sub]
    have hx : (InnerProductSpace.toDual ℝ E) (TauCeti.hessianOperator φ x v) =
        fderiv ℝ (fderiv ℝ φ) x v := by
      ext w
      rw [InnerProductSpace.toDual_apply_apply, TauCeti.inner_hessianOperator_left]
    have hy : (InnerProductSpace.toDual ℝ E) (TauCeti.hessianOperator φ y v) =
        fderiv ℝ (fderiv ℝ φ) y v := by
      ext w
      rw [InnerProductSpace.toDual_apply_apply, TauCeti.inner_hessianOperator_left]
    rw [hx, hy, sub_apply]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg (fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y)) fun v ↦ ?_
    rw [hnorm_v]
    exact ContinuousLinearMap.le_opNorm _ v
  · refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg (TauCeti.hessianOperator φ x - TauCeti.hessianOperator φ y)) fun v ↦ ?_
    rw [← hnorm_v]
    exact ContinuousLinearMap.le_opNorm _ v

/-- Operator-norm Lipschitz bound for `TauCeti.PDE.symmMinEigenvalue ∘ TauCeti.hessianOperator`. -/
theorem abs_symmMinEigenvalue_hessianOperator_sub_le (φ : E → ℝ) (x y : E) :
    |TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator φ x) -
        TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator φ y)| ≤
      ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ :=
  (TauCeti.PDE.abs_symmMinEigenvalue_sub_le _ _).trans_eq (norm_hessianOperator_sub_eq φ x y)

/-- On `EuclideanSpace ℝ (Fin d)` with `0 < d`,
`TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator φ x)` coincides with
`Matrix.minEigenvalue (PaperLib.Analysis.PDE.coordHessianMatrix φ x)` whenever `φ` is `C²` at `x`.
-/
theorem symmMinEigenvalue_hessianOperator_eq_minEigenvalue {d : ℕ} (hd : 0 < d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator φ x) =
      Matrix.minEigenvalue (PaperLib.Analysis.PDE.coordHessianMatrix φ x) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hsymm : (PaperLib.Analysis.PDE.coordHessianMatrix φ x).IsSymm :=
    PaperLib.Analysis.PDE.isSymm_hessianMatrix hφ
  have hentry : ∀ i j : Fin d,
      PaperLib.Analysis.PDE.coordHessianMatrix φ x i j =
        ⟪TauCeti.hessianOperator φ x (EuclideanSpace.single j 1),
          EuclideanSpace.single i 1⟫_ℝ := fun i j ↦ by
    have hfd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [PaperLib.Analysis.PDE.coordHessianMatrix_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
      PaperLib.Analysis.PDE.partialDeriv_def, fderiv_clm_apply hfd (differentiableAt_const _)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply, TauCeti.inner_hessianOperator_left]
    exact hφ.isSymmSndFDerivAt (by norm_num) _ _
  have hquad : ∀ w : EuclideanSpace ℝ (Fin d),
      (w : Fin d → ℝ) ⬝ᵥ (PaperLib.Analysis.PDE.coordHessianMatrix φ x *ᵥ (w : Fin d → ℝ)) =
        ⟪TauCeti.hessianOperator φ x w, w⟫_ℝ := fun w ↦ by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hw_exp : w = ∑ i : Fin d, (w i) • EuclideanSpace.single i 1 := by
      simpa only [b, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (b.sum_repr w).symm
    conv_rhs => rw [hw_exp]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, dotProduct, Matrix.mulVec, hentry]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm :
        ⟪TauCeti.hessianOperator φ x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ =
        ⟪TauCeti.hessianOperator φ x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
      linarith [hentry i j, hentry j i, hsymm.apply i j]
    rw [hcomm]; ring
  have hunit : ∀ w : EuclideanSpace ℝ (Fin d),
      w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↔
        (w : Fin d → ℝ) ⬝ᵥ (w : Fin d → ℝ) = 1 := fun w ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    have hdot : (w : Fin d → ℝ) ⬝ᵥ (w : Fin d → ℝ) = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hdot]
    exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg w]⟩
  rw [TauCeti.PDE.symmMinEigenvalue_def, Matrix.minEigenvalue_def]
  congr 1
  ext r
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨(w : Fin d → ℝ), (hunit w).mp hw⟩, hquad w⟩
  · rintro ⟨⟨v, hv⟩, rfl⟩
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    exact ⟨w, (hunit w).mpr hv, (hquad w).symm⟩

end HessianOperatorAPI

end HessianEigenvalueShifts

section ViscosityDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Viscosity subsolution of `-λ₁(D²u) = 0` on `D` (`λ₁(D²φ)(x₀) ≥ 0` whenever `φ` is `C²` at
`x₀ ∈ D` and touches `u` from above on `D` at `x₀`). -/
def IsConvexEnvelopeViscositySubsol (D : Set E) (u : E → ℝ) : Prop :=
  ∀ x₀ ∈ D, ∀ φ : E → ℝ,
    ContDiffAt ℝ 2 φ x₀ → TauCeti.PDE.TouchesFromAboveOn D u φ x₀ →
      0 ≤ TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator φ x₀)

theorem isConvexEnvelopeViscositySubsol_def (D : Set E) (u : E → ℝ) :
    IsConvexEnvelopeViscositySubsol D u =
      ∀ x₀ ∈ D, ∀ φ : E → ℝ,
        ContDiffAt ℝ 2 φ x₀ → TauCeti.PDE.TouchesFromAboveOn D u φ x₀ →
          0 ≤ TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator φ x₀) := by
  rw [IsConvexEnvelopeViscositySubsol]

@[grind =]
theorem isConvexEnvelopeViscositySubsol_iff {D : Set E} {u : E → ℝ} :
    IsConvexEnvelopeViscositySubsol D u ↔
      ∀ x₀ ∈ D, ∀ φ : E → ℝ,
        ContDiffAt ℝ 2 φ x₀ → TauCeti.PDE.TouchesFromAboveOn D u φ x₀ →
          0 ≤ TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator φ x₀) := by
  rw [IsConvexEnvelopeViscositySubsol]

/-- Viscosity supersolution of `-λ₁(D²u) = 0` on `D` (`λ₁(D²ψ)(x₀) ≤ 0` whenever `ψ` is `C²` at
`x₀ ∈ D` and touches `u` from below on `D` at `x₀`). -/
def IsConvexEnvelopeViscositySupersol (D : Set E) (u : E → ℝ) : Prop :=
  ∀ x₀ ∈ D, ∀ ψ : E → ℝ,
    ContDiffAt ℝ 2 ψ x₀ → TauCeti.PDE.TouchesFromBelowOn D u ψ x₀ →
      TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator ψ x₀) ≤ 0

theorem isConvexEnvelopeViscositySupersol_def (D : Set E) (u : E → ℝ) :
    IsConvexEnvelopeViscositySupersol D u =
      ∀ x₀ ∈ D, ∀ ψ : E → ℝ,
        ContDiffAt ℝ 2 ψ x₀ → TauCeti.PDE.TouchesFromBelowOn D u ψ x₀ →
          TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator ψ x₀) ≤ 0 := by
  rw [IsConvexEnvelopeViscositySupersol]

@[grind =]
theorem isConvexEnvelopeViscositySupersol_iff {D : Set E} {u : E → ℝ} :
    IsConvexEnvelopeViscositySupersol D u ↔
      ∀ x₀ ∈ D, ∀ ψ : E → ℝ,
        ContDiffAt ℝ 2 ψ x₀ → TauCeti.PDE.TouchesFromBelowOn D u ψ x₀ →
          TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator ψ x₀) ≤ 0 := by
  rw [IsConvexEnvelopeViscositySupersol]

/-- Viscosity solution of `-λ₁(D²u) = 0` on `D` (both a viscosity subsolution and
supersolution). -/
def IsConvexEnvelopeViscositySol (D : Set E) (u : E → ℝ) : Prop :=
  IsConvexEnvelopeViscositySubsol D u ∧ IsConvexEnvelopeViscositySupersol D u

theorem isConvexEnvelopeViscositySol_def (D : Set E) (u : E → ℝ) :
    IsConvexEnvelopeViscositySol D u =
      (IsConvexEnvelopeViscositySubsol D u ∧ IsConvexEnvelopeViscositySupersol D u) := by
  rw [IsConvexEnvelopeViscositySol]

@[simp, grind =]
theorem isConvexEnvelopeViscositySol_iff {D : Set E} {u : E → ℝ} :
    IsConvexEnvelopeViscositySol D u ↔
      IsConvexEnvelopeViscositySubsol D u ∧ IsConvexEnvelopeViscositySupersol D u := by
  rw [IsConvexEnvelopeViscositySol]

/-- Exact equivalence between `IsConvexEnvelopeViscositySubsol` and
`TauCeti.PDE.IsViscosityConvexOn` from `PaperLib.Analysis.Viscosity.ConeComparison`. -/
theorem isConvexEnvelopeViscositySubsol_iff_isViscosityConvexOn {D : Set E} {u : E → ℝ} :
    IsConvexEnvelopeViscositySubsol D u ↔ TauCeti.PDE.IsViscosityConvexOn D u := by
  constructor
  · intro hsub x₀ hx₀ φ hφ ht w
    have hge := hsub x₀ hx₀ φ hφ ht
    have hray := TauCeti.PDE.symmMinEigenvalue_mul_norm_sq_le (TauCeti.hessianOperator φ x₀) w
    exact le_trans (mul_nonneg hge (sq_nonneg ‖w‖)) hray
  · intro hvisc x₀ hx₀ φ hφ ht
    by_cases hE : Nontrivial E
    · rw [TauCeti.PDE.symmMinEigenvalue_def]
      refine le_csInf ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _) ?_
      rintro _ ⟨v, _, rfl⟩
      exact hvisc x₀ hx₀ φ hφ ht v
    · rw [not_nontrivial_iff_subsingleton] at hE
      have hsp : Metric.sphere (0 : E) 1 = ∅ := by
        ext z; simp [Subsingleton.elim z 0]
      rw [TauCeti.PDE.symmMinEigenvalue_def, hsp, Set.image_empty, Real.sInf_empty]

/-- Equivalent characterization of `IsConvexEnvelopeViscositySubsol` using
`IsLocalMaxOn (u - φ)`. -/
theorem isConvexEnvelopeViscositySubsol_iff_isLocalMaxOn {D : Set E} {u : E → ℝ} :
    IsConvexEnvelopeViscositySubsol D u ↔
      ∀ x₀ ∈ D, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → IsLocalMaxOn (u - φ) D x₀ →
        0 ≤ TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator φ x₀) := by
  constructor
  · intro hsub x₀ hx₀ φ hφ hmax
    let φ₁ : E → ℝ := fun y ↦ φ y + (u x₀ - φ x₀)
    have hφ₁_cd : ContDiffAt ℝ 2 φ₁ x₀ := hφ.add contDiffAt_const
    have htouch : TauCeti.PDE.TouchesFromAboveOn D u φ₁ x₀ :=
      TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx₀, by dsimp [φ₁]; ring, by
        filter_upwards [hmax] with y hy
        dsimp only [φ₁, Pi.sub_apply] at hy ⊢
        linarith⟩
    have hres := hsub x₀ hx₀ φ₁ hφ₁_cd htouch
    rwa [hessianOperator_add_const] at hres
  · intro h x₀ hx₀ φ hφ ht
    rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
    refine h x₀ hx₀ φ hφ ?_
    rw [IsLocalMaxOn, IsMaxFilter]
    filter_upwards [ht.2.2] with y hy
    change u y - φ y ≤ u x₀ - φ x₀
    linarith [ht.2.1]

/-- Equivalent characterization of `IsConvexEnvelopeViscositySupersol` using
`IsLocalMinOn (u - ψ)`. -/
theorem isConvexEnvelopeViscositySupersol_iff_isLocalMinOn {D : Set E} {u : E → ℝ} :
    IsConvexEnvelopeViscositySupersol D u ↔
      ∀ x₀ ∈ D, ∀ ψ : E → ℝ, ContDiffAt ℝ 2 ψ x₀ → IsLocalMinOn (u - ψ) D x₀ →
        TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator ψ x₀) ≤ 0 := by
  constructor
  · intro hsup x₀ hx₀ ψ hψ hmin
    let ψ₁ : E → ℝ := fun y ↦ ψ y + (u x₀ - ψ x₀)
    have hψ₁_cd : ContDiffAt ℝ 2 ψ₁ x₀ := hψ.add contDiffAt_const
    have htouch : TauCeti.PDE.TouchesFromBelowOn D u ψ₁ x₀ :=
      TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨hx₀, by dsimp [ψ₁]; ring, by
        filter_upwards [hmin] with y hy
        dsimp only [ψ₁, Pi.sub_apply] at hy ⊢
        linarith⟩
    have hres := hsup x₀ hx₀ ψ₁ hψ₁_cd htouch
    rwa [hessianOperator_add_const] at hres
  · intro h x₀ hx₀ ψ hψ ht
    rw [TauCeti.PDE.touchesFromBelowOn_iff] at ht
    refine h x₀ hx₀ ψ hψ ?_
    rw [IsLocalMinOn, IsMinFilter]
    filter_upwards [ht.2.2] with y hy
    change u x₀ - ψ x₀ ≤ u y - ψ y
    linarith [ht.2.1]

/-- A convex function on an open set `D` is a viscosity subsolution of `-λ₁(D²u) = 0`. -/
theorem isConvexEnvelopeViscositySubsol_of_convexOn {D : Set E} (hD : IsOpen D) {u : E → ℝ}
    (hu : ConvexOn ℝ D u) : IsConvexEnvelopeViscositySubsol D u :=
  isConvexEnvelopeViscositySubsol_iff_isViscosityConvexOn.mpr
    (TauCeti.PDE.isViscosityConvexOn_of_convexOn hu hD)

/-- A continuous viscosity subsolution on an open convex domain in finite dimensions is convex. -/
theorem convexOn_of_isConvexEnvelopeViscositySubsol_of_continuousOn [FiniteDimensional ℝ E]
    {D : Set E} (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {u : E → ℝ}
    (hu_cont : ContinuousOn u D) (hsub : IsConvexEnvelopeViscositySubsol D u) :
    ConvexOn ℝ D u :=
  TauCeti.PDE.convexOn_of_isViscosityConvexOn hD_open hD_conv hu_cont
    (isConvexEnvelopeViscositySubsol_iff_isViscosityConvexOn.mp hsub)

/-- Every upper semicontinuous viscosity subsolution of `-λ₁(D²u) = 0` on an open convex set `D`
in a finite-dimensional real inner product space is convex on `D`. -/
theorem convexOn_of_isConvexEnvelopeViscositySubsol [FiniteDimensional ℝ E] {D : Set E}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {u : E → ℝ}
    (hu_usc : UpperSemicontinuousOn u D) (hsub : IsConvexEnvelopeViscositySubsol D u) :
    ConvexOn ℝ D u := by
  refine ⟨hD_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hxy : x ≠ y := by
    rintro rfl
    have h1 : (1 - b) • x + b • x = x := by rw [← add_smul, hab, one_smul]
    rw [h1] at hnot
    simp only [smul_eq_mul] at hnot
    linarith
  have hb0 : 0 < b := by
    rcases eq_or_lt_of_le hb with rfl | hpos
    · simp at hnot
    · exact hpos
  have hb1 : b < 1 := by
    rcases eq_or_lt_of_le ha with hzero | hpos
    · have : b = 1 := by linarith
      subst this; simp at hnot
    · linarith
  set L : ℝ := ‖y - x‖
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  set e : E := L⁻¹ • (y - x)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne']
  set Δ : ℝ := u ((1 - b) • x + b • y) - ((1 - b) * u x + b * u y)
  have hΔ : 0 < Δ := by simp only [Δ, smul_eq_mul] at hnot ⊢; linarith
  set δ : ℝ := Δ / 2
  have hδ : 0 < δ := half_pos hΔ
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  let g : ℝ → ℝ := fun t ↦ u (γ t) - ((1 - t) * u x + t * u y) - δ * t * (1 - t)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D := fun t ht ↦
    hD_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hlin_cont : Continuous (fun t : ℝ ↦ (1 - t) * u x + t * u y + δ * t * (1 - t)) := by
    fun_prop
  have hg_usc : UpperSemicontinuousOn g (Icc (0 : ℝ) 1) := by
    simpa only [g, Function.comp_def, sub_sub] using
      upperSemicontinuousOn_sub_lower (hu_usc.comp hγ_cont.continuousOn hγ_mem)
        (hlin_cont.lowerSemicontinuous.lowerSemicontinuousOn (Icc (0 : ℝ) 1))
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    hg_usc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) isCompact_Icc
  have hgb_pos : 0 < g b := by
    have hquad_le : b * (1 - b) ≤ 1 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
    simp only [g, γ, Δ, δ]
    nlinarith
  have hgt₀_pos : 0 < g t₀ := lt_of_lt_of_le hgb_pos (ht₀_max ⟨hb0.le, hb1.le⟩)
  have ht₀_ne0 : t₀ ≠ 0 := by rintro rfl; simp [g, γ] at hgt₀_pos
  have ht₀_ne1 : t₀ ≠ 1 := by rintro rfl; simp [g, γ] at hgt₀_pos
  have ht₀_oo : t₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₀_mem.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀_mem.2 ht₀_ne1⟩
  set x₀ : E := γ t₀
  have hx₀_mem : x₀ ∈ D := hγ_mem t₀ ht₀_mem
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hD_open x₀ hx₀_mem
  set r : ℝ := min (r₀ / 2) ((min t₀ (1 - t₀)) * L / 2)
  have hr_pos : 0 < r :=
    lt_min (half_pos hr₀_pos) (half_pos (mul_pos (lt_min ht₀_oo.1 (sub_pos.mpr ht₀_oo.2)) hL))
  let sCoord : E → ℝ := fun z ↦ ⟪z - x₀, e⟫_ℝ
  let wVec : E → E := fun z ↦ (z - x₀) - sCoord z • e
  have hs_cont : Continuous sCoord := (continuous_id.sub continuous_const).inner continuous_const
  have hw_cont : Continuous wVec :=
    (continuous_id.sub continuous_const).sub (hs_cont.smul continuous_const)
  have hpyth : ∀ z, ‖z - x₀‖ ^ 2 = sCoord z ^ 2 + ‖wVec z‖ ^ 2 := by
    intro z
    have horth : ⟪sCoord z • e, wVec z⟫_ℝ = 0 := by
      have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
      have hs : ⟪sCoord z • e, z - x₀⟫_ℝ = sCoord z * ⟪e, z - x₀⟫_ℝ :=
        real_inner_smul_left e (z - x₀) (sCoord z)
      have hs2 : ⟪sCoord z • e, sCoord z • e⟫_ℝ = sCoord z * sCoord z := by
        rw [real_inner_smul_left e (sCoord z • e) (sCoord z),
          real_inner_smul_right e e (sCoord z), hee, mul_one]
      dsimp only [wVec]
      rw [inner_sub_right, hs, hs2]
      dsimp only [sCoord]
      rw [real_inner_comm]
      ring
    have hsum : z - x₀ = sCoord z • e + wVec z := by simp only [wVec]; abel
    rw [hsum, norm_add_sq_real, horth, norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  let B : Set E := {z | |sCoord z| ≤ r ∧ ‖wVec z‖ ≤ r}
  have hB_closed : IsClosed B :=
    (isClosed_le hs_cont.abs continuous_const).inter (isClosed_le hw_cont.norm continuous_const)
  have hB_sub_ball : B ⊆ Metric.ball x₀ r₀ := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖z - x₀‖ ^ 2 ≤ 2 * r ^ 2 := by
      rw [hpyth]
      have hs2 : sCoord z ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hr_pos] using hz.1)
      have hw2 : ‖wVec z‖ ^ 2 ≤ r ^ 2 := by nlinarith [hz.2, norm_nonneg (wVec z)]
      linarith
    have hnorm : ‖z - x₀‖ ≤ Real.sqrt 2 * r := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hr_pos.le, ← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt hsq
    have hr_le : r ≤ r₀ / 2 := min_le_left _ _
    have hsqrt2 : Real.sqrt 2 < 2 := by
      calc
        Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith
  have hB_compact : IsCompact B :=
    (ProperSpace.isCompact_closedBall x₀ r₀).of_isClosed_subset hB_closed
      (hB_sub_ball.trans Metric.ball_subset_closedBall)
  have hB_sub_D : B ⊆ D := hB_sub_ball.trans hr₀_sub
  have hline_eq : ∀ s : ℝ, x₀ + s • e = γ (t₀ + s / L) := by
    intro s
    have hLe : L • e = y - x := smul_inv_smul₀ hL.ne' (y - x)
    have hse : s • e = (s / L) • (y - x) := by simp only [e, div_eq_mul_inv, mul_smul]
    simp only [x₀, γ, hse]; module
  let c₁ : ℝ := (u y - u x) / L + δ * (1 - 2 * t₀) / L
  let c₂ : ℝ := δ / (2 * L ^ 2)
  let φ₀ : E → ℝ := fun z ↦ u x₀ + c₁ * sCoord z - c₂ * sCoord z ^ 2
  have hφ₀_cont : Continuous φ₀ := by fun_prop
  have hline_bound : ∀ s : ℝ, |s| ≤ r →
      u (x₀ + s • e) ≤ u x₀ + c₁ * s - 2 * c₂ * s ^ 2 := by
    intro s hs
    have hr_lin : r ≤ min t₀ (1 - t₀) * L / 2 := min_le_right _ _
    have hsL : |s / L| ≤ min t₀ (1 - t₀) / 2 := by
      rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]; linarith
    have ht_mem : t₀ + s / L ∈ Icc (0 : ℝ) 1 := by
      have hmin_pos : 0 < min t₀ (1 - t₀) := lt_min ht₀_oo.1 (sub_pos.mpr ht₀_oo.2)
      have h1 : -min t₀ (1 - t₀) ≤ s / L := by linarith [(abs_le.mp hsL).1]
      have h2 : s / L ≤ min t₀ (1 - t₀) := by linarith [(abs_le.mp hsL).2]
      exact ⟨by linarith [min_le_left t₀ (1 - t₀)], by linarith [min_le_right t₀ (1 - t₀)]⟩
    have hmax_s : g (t₀ + s / L) ≤ g t₀ := ht₀_max ht_mem
    rw [hline_eq s]
    simp only [g, x₀] at hmax_s ⊢
    have h_alg : ((1 - (t₀ + s / L)) * u x + (t₀ + s / L) * u y) +
        δ * (t₀ + s / L) * (1 - (t₀ + s / L)) =
        ((1 - t₀) * u x + t₀ * u y) + δ * t₀ * (1 - t₀) + c₁ * s - 2 * c₂ * s ^ 2 := by
      simp only [c₁, c₂]; field_simp [hL.ne']; ring
    linarith
  have h_top_bound : ∃ C₀ : ℝ, ∀ z ∈ B, u z - φ₀ z ≤ C₀ := by
    have hsub_usc := upperSemicontinuousOn_sub_lower (hu_usc.mono hB_sub_D)
      (hφ₀_cont.lowerSemicontinuous.lowerSemicontinuousOn B)
    obtain ⟨z₁, _, hz₁⟩ := hsub_usc.exists_isMaxOn
      ⟨x₀, by simp [B, sCoord, wVec, hr_pos.le]⟩ hB_compact
    exact ⟨u z₁ - φ₀ z₁, fun z hz ↦ hz₁ hz⟩
  obtain ⟨C₀, hC₀⟩ := h_top_bound
  let M : ℝ := (|C₀| + 1) / r ^ 2
  let φ : E → ℝ := fun z ↦ φ₀ z + M * ‖wVec z‖ ^ 2
  have hlat_strict : ∀ z ∈ B, ‖wVec z‖ = r → u z < φ z := by
    intro z hz hw
    have h1 := hC₀ z hz
    simp only [φ, M, hw]
    have hcancel : (|C₀| + 1) / r ^ 2 * r ^ 2 = |C₀| + 1 :=
      div_mul_cancel₀ _ (sq_pos_of_pos hr_pos).ne'
    linarith [le_abs_self C₀]
  have hend_strict : ∀ s₀ : ℝ, |s₀| = r →
      ∃ η > 0, ∀ z ∈ B, |sCoord z - s₀| < η → ‖wVec z‖ < η → u z < φ z := by
    intro s₀ hs₀
    have hs_base : sCoord (x₀ + s₀ • e) = s₀ := by simp [sCoord, real_inner_smul_left, he_norm]
    have hw_base : wVec (x₀ + s₀ • e) = 0 := by simp [wVec, hs_base]
    have hbase : u (x₀ + s₀ • e) < φ (x₀ + s₀ • e) := by
      have hb := hline_bound s₀ hs₀.le
      simp only [φ, φ₀, hs_base, hw_base, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero]
      have hc₂_pos : 0 < c₂ * s₀ ^ 2 := by
        rw [show s₀ ^ 2 = r ^ 2 by rw [← sq_abs, hs₀]]; positivity
      linarith
    have hmem_base : x₀ + s₀ • e ∈ D :=
      hB_sub_D (by simp [B, hs_base, hw_base, hs₀.le, hr_pos.le])
    have hφ_cont : Continuous φ := hφ₀_cont.add (continuous_const.mul (hw_cont.norm.pow 2))
    have husc_diff : UpperSemicontinuousAt (fun z ↦ u z - φ z) (x₀ + s₀ • e) := by
      have hsub := upperSemicontinuousOn_sub_lower hu_usc
        (hφ_cont.lowerSemicontinuous.lowerSemicontinuousOn D) (x₀ + s₀ • e) hmem_base
      intro y hy
      simpa only [nhdsWithin_eq_nhds.mpr (hD_open.mem_nhds hmem_base)] using hsub y hy
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp (husc_diff 0 (sub_lt_zero.mpr hbase))
    refine ⟨ρ / 2, half_pos hρ_pos, fun z _ hs hw ↦ ?_⟩
    have hdist : dist z (x₀ + s₀ • e) < ρ := by
      rw [dist_eq_norm, show z - (x₀ + s₀ • e) = (sCoord z - s₀) • e + wVec z by
        simp only [wVec]; module]
      calc
        ‖(sCoord z - s₀) • e + wVec z‖ ≤ ‖(sCoord z - s₀) • e‖ + ‖wVec z‖ := norm_add_le _ _
        _ = |sCoord z - s₀| + ‖wVec z‖ := by
          rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs]
        _ < ρ / 2 + ρ / 2 := add_lt_add hs hw
        _ = ρ := add_halves ρ
    exact sub_lt_zero.mp (hρ hdist)
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := hend_strict r (abs_of_pos hr_pos)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := hend_strict (-r) (by rw [abs_neg, abs_of_pos hr_pos])
  let η : ℝ := min (min η₁ η₂) r
  have hη_pos : 0 < η := lt_min (lt_min hη₁_pos hη₂_pos) hr_pos
  let M' : ℝ := max M ((|C₀| + 1) / η ^ 2)
  have hM_le_M' : M ≤ M' := le_max_left _ _
  let φ' : E → ℝ := fun z ↦ φ₀ z + M' * ‖wVec z‖ ^ 2
  have hφ'_cd : ContDiff ℝ 2 φ' := by
    have hs_cd : ContDiff ℝ 2 sCoord := ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
    have hw_cd : ContDiff ℝ 2 wVec :=
      (contDiff_id.sub contDiff_const).sub (hs_cd.smul contDiff_const)
    have hφ₀_cd : ContDiff ℝ 2 φ₀ :=
      (contDiff_const.add (contDiff_const.mul hs_cd)).sub (contDiff_const.mul (hs_cd.pow 2))
    exact hφ₀_cd.add (contDiff_const.mul ((contDiff_norm_sq ℝ).comp hw_cd))
  have hφ_le_φ' : ∀ z, φ z ≤ φ' z := fun z ↦ by simp only [φ, φ']; gcongr
  have hφ'_x₀ : φ' x₀ = u x₀ := by simp [φ', φ₀, sCoord, wVec]
  have hbnd_strict : ∀ z ∈ B, |sCoord z| = r ∨ ‖wVec z‖ = r → u z < φ' z := by
    intro z hz hbd
    rcases hbd with hs | hw
    · by_cases hw_lt : ‖wVec z‖ < η
      · rcases (abs_eq hr_pos.le).mp hs with hpos | hneg
        · exact lt_of_lt_of_le (hη₁ z hz (by simp [hpos, hη₁_pos])
            (lt_of_lt_of_le hw_lt ((min_le_left _ _).trans (min_le_left _ _)))) (hφ_le_φ' z)
        · exact lt_of_lt_of_le (hη₂ z hz (by simp [hneg, hη₂_pos])
            (lt_of_lt_of_le hw_lt ((min_le_left _ _).trans (min_le_right _ _)))) (hφ_le_φ' z)
      · push Not at hw_lt
        have h1 := hC₀ z hz
        simp only [φ']
        have hprod : |C₀| + 1 ≤ M' * ‖wVec z‖ ^ 2 := by
          calc
            |C₀| + 1 = ((|C₀| + 1) / η ^ 2) * η ^ 2 :=
              (div_mul_cancel₀ _ (sq_pos_of_pos hη_pos).ne').symm
            _ ≤ M' * ‖wVec z‖ ^ 2 :=
              mul_le_mul (le_max_right _ _) (by nlinarith) (sq_nonneg η) (by positivity)
        linarith [le_abs_self C₀]
    · exact lt_of_lt_of_le (hlat_strict z hz hw) (hφ_le_φ' z)
  have hsub' := upperSemicontinuousOn_sub_lower (hu_usc.mono hB_sub_D)
    (hφ'_cd.continuous.lowerSemicontinuous.lowerSemicontinuousOn B)
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ := hsub'.exists_isMaxOn
    ⟨x₀, by simp [B, sCoord, wVec, hr_pos.le]⟩ hB_compact
  have hzStar_ge0 : 0 ≤ (u - φ') zStar := by
    have h0_le : (u - φ') x₀ ≤ (u - φ') zStar :=
      hzStar_max (show x₀ ∈ B by simp [B, sCoord, wVec, hr_pos.le])
    simp only [Pi.sub_apply, hφ'_x₀, sub_self] at h0_le
    exact h0_le
  have hzStar_int : |sCoord zStar| < r ∧ ‖wVec zStar‖ < r := by
    refine ⟨lt_of_le_of_ne hzStar_mem.1 fun hs ↦ ?_, lt_of_le_of_ne hzStar_mem.2 fun hw ↦ ?_⟩
    · have := hbnd_strict zStar hzStar_mem (Or.inl hs)
      simp only [Pi.sub_apply] at hzStar_ge0; linarith
    · have := hbnd_strict zStar hzStar_mem (Or.inr hw)
      simp only [Pi.sub_apply] at hzStar_ge0; linarith
  have hB_nhds : B ∈ 𝓝 zStar :=
    Filter.mem_of_superset
      (Filter.inter_mem ((isOpen_lt hs_cont.abs continuous_const).mem_nhds hzStar_int.1)
        ((isOpen_lt hw_cont.norm continuous_const).mem_nhds hzStar_int.2))
      fun z hz ↦ ⟨hz.1.le, hz.2.le⟩
  have hloc_max : IsLocalMaxOn (u - φ') D zStar := by
    rw [IsLocalMaxOn, IsMaxFilter]
    exact Filter.mem_of_superset (nhdsWithin_le_nhds hB_nhds) fun z hz ↦ hzStar_max hz
  have hline_φ' : ∀ h : ℝ, φ' (zStar + h • e) = φ' zStar +
      (c₁ - 2 * c₂ * sCoord zStar) * h - c₂ * h ^ 2 := by
    intro h
    have hs_shift : sCoord (zStar + h • e) = sCoord zStar + h := by
      simp [sCoord, add_sub_right_comm, inner_add_left, real_inner_smul_left, he_norm]
    have hw_shift : wVec (zStar + h • e) = wVec zStar := by simp only [wVec, hs_shift]; module
    simp only [φ', φ₀, hs_shift, hw_shift]; ring
  have hquad_neg : ⟪TauCeti.hessianOperator φ' zStar e, e⟫_ℝ = -2 * c₂ := by
    have hd1 : ∀ h : ℝ,
        fderiv ℝ φ' (zStar + h • e) e = (c₁ - 2 * c₂ * sCoord zStar) - 2 * c₂ * h := fun h ↦ by
      have hline : HasDerivAt (fun τ : ℝ ↦ zStar + τ • e) e h := by
        simpa using ((hasDerivAt_id h).smul_const e).const_add zStar
      have hfd1 : HasDerivAt (fun τ : ℝ ↦ φ' (zStar + τ • e))
          (fderiv ℝ φ' (zStar + h • e) e) h :=
        ((hφ'_cd.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt
          h hline
      have hfd2 : HasDerivAt (fun τ : ℝ ↦ φ' (zStar + τ • e))
          ((c₁ - 2 * c₂ * sCoord zStar) - 2 * c₂ * h) h := by
        rw [show (fun τ : ℝ ↦ φ' (zStar + τ • e)) =
          fun τ ↦ φ' zStar + (c₁ - 2 * c₂ * sCoord zStar) * τ - c₂ * τ ^ 2 from funext hline_φ']
        have hlin := ((hasDerivAt_id h).const_mul (c₁ - 2 * c₂ * sCoord zStar)).const_add
          (φ' zStar)
        have hsq := (hasDerivAt_pow 2 h).const_mul c₂
        exact (hlin.sub hsq).congr_deriv (by ring)
      exact hfd1.unique hfd2
    have hfd_fderiv : HasDerivAt (fun τ : ℝ ↦ fderiv ℝ φ' (zStar + τ • e) e)
        (fderiv ℝ (fderiv ℝ φ') zStar e e) 0 := by
      have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ φ') zStar :=
        (hφ'_cd.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
      have hline : HasDerivAt (fun τ : ℝ ↦ zStar + τ • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add zStar
      have hd_at0 : DifferentiableAt ℝ (fderiv ℝ φ') (zStar + (0 : ℝ) • e) := by
        simpa using hd_fderiv
      have hd := (ev.hasFDerivAt.comp (zStar + (0 : ℝ) • e) hd_at0.hasFDerivAt).comp_hasDerivAt 0
        hline
      exact hd.congr_deriv (by simp [ev])
    have hd2 : HasDerivAt (fun τ : ℝ ↦ (c₁ - 2 * c₂ * sCoord zStar) - 2 * c₂ * τ)
        (-2 * c₂) 0 :=
      ((hasDerivAt_const (0 : ℝ) (c₁ - 2 * c₂ * sCoord zStar)).sub
        ((hasDerivAt_id 0).const_mul (2 * c₂))).congr_deriv (by ring)
    rw [TauCeti.inner_hessianOperator_left]
    exact hfd_fderiv.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall hd1))
  have hsub_ge := (isConvexEnvelopeViscositySubsol_iff_isLocalMaxOn.mp hsub)
    zStar (hB_sub_D hzStar_mem) φ' hφ'_cd.contDiffAt hloc_max
  have hle_eig := TauCeti.PDE.symmMinEigenvalue_le_inner_of_mem_sphere
    (TauCeti.hessianOperator φ' zStar) (by simpa [Metric.mem_sphere, dist_zero_right] using he_norm)
  have hc₂_pos : 0 < c₂ := by simp only [c₂]; positivity
  linarith

/-- Comparison principle for viscosity sub- and supersolutions of `-λ₁(D²u) = 0` on a bounded
open convex domain `D` in a nontrivial finite-dimensional real inner product space. -/
theorem convexEnvelopeViscosityComparison [FiniteDimensional ℝ E] [Nontrivial E] {D : Set E}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hD_conv : Convex ℝ D)
    {u v : E → ℝ}
    (hu_usc : UpperSemicontinuousOn u (closure D)) (hu_sub : IsConvexEnvelopeViscositySubsol D u)
    (hv_lsc : LowerSemicontinuousOn v (closure D)) (hv_sup : IsConvexEnvelopeViscositySupersol D v)
    (hbnd : ∀ x ∈ frontier D, u x ≤ v x) :
    ∀ x ∈ closure D, u x ≤ v x := by
  have hu_conv : ConvexOn ℝ D u :=
    convexOn_of_isConvexEnvelopeViscositySubsol hD_open hD_conv (hu_usc.mono subset_closure) hu_sub
  have hu_cont_D : ContinuousOn u D := hu_conv.continuousOn hD_open
  have hcl_compact : IsCompact (closure D) := hD_bdd.isCompact_closure
  obtain ⟨R, hR_pos, hR_bound⟩ : ∃ R > 0, ∀ x ∈ closure D, ‖x‖ ≤ R := by
    obtain ⟨C, hC⟩ := hcl_compact.bddAbove_image continuous_norm.continuousOn
    refine ⟨max C 1, by positivity, fun x hx ↦ (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  let nsq : E → ℝ := fun z ↦ ‖z‖ ^ 2
  have h_eps : ∀ ε > 0, ∀ x ∈ closure D, u x ≤ v x + ε * (R ^ 2 + nsq x) := by
    intro ε hε
    let vEps : E → ℝ := fun x ↦ v x - ε * nsq x
    have hdiff_usc : UpperSemicontinuousOn (fun x ↦ u x - vEps x) (closure D) := by
      have hquad : UpperSemicontinuousOn (fun x : E ↦ ε * nsq x) (closure D) :=
        (continuous_const.mul (continuous_norm.pow 2)).upperSemicontinuous.upperSemicontinuousOn
          (closure D)
      have hsub := (upperSemicontinuousOn_sub_lower hu_usc hv_lsc).add hquad
      convert hsub using 1
      ext x; simp [vEps]; ring
    by_cases hcl_ne : (closure D).Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hdiff_usc.exists_isMaxOn hcl_ne hcl_compact
      by_cases hM : u x₀ - vEps x₀ ≤ ε * R ^ 2
      · intro x hx
        have h1 : u x - vEps x ≤ u x₀ - vEps x₀ := hx₀_max hx
        simp only [vEps] at h1 hM
        have h2 : u x - v x + ε * nsq x ≤ ε * R ^ 2 := by
          have : u x - (v x - ε * nsq x) ≤ ε * R ^ 2 := h1.trans hM
          linarith
        have h3 : 0 ≤ ε * nsq x := mul_nonneg hε.le (sq_nonneg _)
        rw [show ε * (R ^ 2 + nsq x) = ε * R ^ 2 + ε * nsq x by ring]
        linarith
      · push Not at hM
        have hx₀_not_front : x₀ ∉ frontier D := by
          intro hfront
          have hb := hbnd x₀ hfront
          have hnorm := hR_bound x₀ hx₀_mem
          have hsq : nsq x₀ ≤ R ^ 2 := by dsimp only [nsq]; nlinarith [norm_nonneg x₀]
          simp only [vEps] at hM; nlinarith
        have hx₀_int : x₀ ∈ D := by
          have : x₀ ∈ closure D \ frontier D := ⟨hx₀_mem, hx₀_not_front⟩
          rwa [closure_sdiff_frontier, hD_open.interior_eq] at this
        let epi : Set (E × ℝ) := {p | p.1 ∈ D ∧ u p.1 < p.2}
        have hepi_conv : Convex ℝ epi := by
          rintro ⟨x₁, t₁⟩ ⟨hx₁, ht₁⟩ ⟨x₂, t₂⟩ ⟨hx₂, ht₂⟩ a b ha hb hab
          refine ⟨hD_conv hx₁ hx₂ ha hb hab, ?_⟩
          have hc := hu_conv.2 hx₁ hx₂ ha hb hab
          simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc ht₁ ht₂ ⊢
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_add] at hab; subst hab; nlinarith
          · nlinarith
        have hepi_open : IsOpen epi := by
          rw [isOpen_iff_mem_nhds]
          rintro ⟨x₁, t₁⟩ ⟨hx₁, ht₁⟩
          have hcont_at : ContinuousAt u x₁ :=
            (hu_cont_D x₁ hx₁).continuousAt (IsOpen.mem_nhds hD_open hx₁)
          have hev_u : ∀ᶠ x in 𝓝 x₁, u x < (u x₁ + t₁) / 2 :=
            hcont_at.tendsto (Iio_mem_nhds (by linarith))
          have hev_t : ∀ᶠ t in 𝓝 t₁, (u x₁ + t₁) / 2 < t :=
            Ioi_mem_nhds (by linarith)
          have hprod : ({p : E × ℝ | p.1 ∈ D} ∩
              ({p | u p.1 < (u x₁ + t₁) / 2} ∩ {p | (u x₁ + t₁) / 2 < p.2})) ∈ 𝓝 (x₁, t₁) :=
            Filter.inter_mem (continuousAt_fst.preimage_mem_nhds (IsOpen.mem_nhds hD_open hx₁))
              (Filter.inter_mem
                (Filter.mem_of_superset (continuousAt_fst.preimage_mem_nhds hev_u) fun p hp ↦ hp)
                (Filter.mem_of_superset (continuousAt_snd.preimage_mem_nhds hev_t) fun p hp ↦ hp))
          exact Filter.mem_of_superset hprod fun ⟨x', t'⟩ ⟨hx', hu', ht'⟩ ↦ ⟨hx', hu'.trans ht'⟩
        have hnot_mem : (x₀, u x₀) ∉ epi := fun h ↦ lt_irrefl _ h.2
        obtain ⟨Λ, hΛ⟩ := geometric_hahn_banach_open_point hepi_conv hepi_open hnot_mem
        have hα_neg : Λ (0, 1) < 0 := by
          have h1 := hΛ (x₀, u x₀ + 1) ⟨hx₀_int, by linarith⟩
          have hsplit : (x₀, u x₀ + 1) = (x₀, u x₀) + (0, (1 : ℝ)) := by ext <;> simp
          rw [hsplit, map_add] at h1
          linarith
        let α : ℝ := -Λ (0, 1)
        have hα_pos : 0 < α := neg_pos.mpr hα_neg
        let ℓ : E →L[ℝ] ℝ := α⁻¹ • Λ.comp (ContinuousLinearMap.inl ℝ E ℝ)
        have hsupp : ∀ x ∈ D, u x₀ + ℓ (x - x₀) ≤ u x := by
          intro x hx
          by_contra hlt
          push Not at hlt
          have hsep := hΛ (x, u x₀ + ℓ (x - x₀)) ⟨hx, hlt⟩
          have hdecomp : (x, u x₀ + ℓ (x - x₀)) =
              (x₀, u x₀) + (x - x₀, 0) + (ℓ (x - x₀)) • (0, (1 : ℝ)) := by
            ext <;> simp [smul_eq_mul]
          rw [hdecomp, map_add, map_add, map_smul, smul_eq_mul] at hsep
          have hℓ_eq : Λ (x - x₀, 0) = α * ℓ (x - x₀) := by
            simp only [ℓ, smul_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.inl_apply, smul_eq_mul]
            rw [mul_inv_cancel_left₀ hα_pos.ne']
          have hα_def : Λ (0, 1) = -α := by simp [α]
          rw [hℓ_eq, hα_def] at hsep
          linarith
        let ψ : E → ℝ := fun x ↦ vEps x₀ + ℓ (x - x₀) + ε * ‖x‖ ^ 2
        have hψ_cd : ContDiff ℝ 2 ψ := by
          have haff : ContDiff ℝ 2 (fun x ↦ vEps x₀ + ℓ (x - x₀)) :=
            contDiff_const.add (ℓ.contDiff.comp (contDiff_id.sub contDiff_const))
          exact haff.add (contDiff_const.mul (contDiff_norm_sq ℝ))
        have hloc_min : IsLocalMinOn (v - ψ) D x₀ := by
          rw [IsLocalMinOn, IsMinFilter]
          refine Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦ ?_
          change (v - ψ) x₀ ≤ (v - ψ) x
          have h1 : u x - vEps x ≤ u x₀ - vEps x₀ := hx₀_max (subset_closure hx)
          have h2 : u x₀ + ℓ (x - x₀) ≤ u x := hsupp x hx
          simp only [Pi.sub_apply, ψ, vEps, nsq, sub_self, map_zero, add_zero] at h1 ⊢
          linarith
        have hsup_le := (isConvexEnvelopeViscositySupersol_iff_isLocalMinOn.mp hv_sup)
          x₀ hx₀_int ψ hψ_cd.contDiffAt hloc_min
        let ℓ' : E →L[ℝ] ℝ := ℓ + (2 * ε) • innerSL ℝ x₀
        let c' : ℝ := vEps x₀ - ℓ x₀ - ε * ‖x₀‖ ^ 2
        have haff_cd : ContDiffAt ℝ 2 (fun x ↦ ℓ' x + c') x₀ :=
          (ℓ'.contDiff.add contDiff_const).contDiffAt
        have heig_ψ : TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator ψ x₀) = 2 * ε := by
          have hfun : ψ = fun x ↦ (ℓ' x + c') + ε * ‖x - x₀‖ ^ 2 := by
            ext x
            have hnorm : ‖x - x₀‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x₀, x⟫_ℝ + ‖x₀‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq x,
                ← real_inner_self_eq_norm_sq x₀, inner_sub_left, inner_sub_right, inner_sub_right,
                real_inner_comm x x₀]
              ring
            simp only [ψ, ℓ', c', add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
              map_sub, hnorm]
            ring
          rw [hfun, symmMinEigenvalue_hessianOperator_add_quad_sub haff_cd ε,
            hessianOperator_affine, TauCeti.PDE.symmMinEigenvalue_zero, zero_add]
        linarith
    · intro x hx
      exact absurd ⟨x, hx⟩ hcl_ne
  intro x hx
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hpos_denom : 0 < R ^ 2 + ‖x‖ ^ 2 := by positivity
  have h1 := h_eps (δ / (R ^ 2 + ‖x‖ ^ 2)) (div_pos hδ hpos_denom) x hx
  rwa [div_mul_cancel₀ _ hpos_denom.ne'] at h1

end ViscosityDefinitions

section ConvexEnvelopeViscosityPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

private lemma nonneg_on_Icc_of_deriv_nonneg {f : ℝ → ℝ} {r : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 r)) (hf_diff : ∀ t ∈ Icc (0 : ℝ) r, DifferentiableAt ℝ f t)
    (hf0 : f 0 = 0) (hderiv : ∀ t ∈ Icc (0 : ℝ) r, 0 ≤ deriv f t) :
    ∀ s ∈ Icc (0 : ℝ) r, 0 ≤ f s := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp [hf0]
  · have hsub : Icc 0 s ⊆ Icc 0 r := fun t ht ↦ ⟨ht.1, ht.2.trans hs.2⟩
    have hd_on : DifferentiableOn ℝ f (Ioo 0 s) := fun t ht ↦
      (hf_diff t (hsub (Ioo_subset_Icc_self ht))).differentiableWithinAt
    obtain ⟨c, hc, hceq⟩ :=
      exists_deriv_eq_slope f hs_pos (hf_cont.mono hsub) hd_on
    have hc_ge := hderiv c (hsub (Ioo_subset_Icc_self hc))
    rw [hf0, sub_zero] at hceq
    have hceq' : deriv f c = f s / s := by simpa using hceq
    rw [eq_div_iff hs_pos.ne'] at hceq'
    nlinarith

/-- The Dirichlet convex envelope `TauCeti.boundaryConvexEnvelope D f` is a viscosity solution of
`-λ₁(D²u) = 0` on `D`. -/
theorem isConvexEnvelopeViscositySol_boundaryConvexEnvelope
    {D : Set E} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) (hD_ne : D.Nonempty)
    (hD_strict : TauCeti.HasStrictSupportingHyperplanes D)
    {f : E → ℝ} (hf : ContinuousOn f (frontier D)) :
    IsConvexEnvelopeViscositySol D (TauCeti.boundaryConvexEnvelope D f) := by
  have hconv_cl : ConvexOn ℝ (closure D) (TauCeti.boundaryConvexEnvelope D f) :=
    TauCeti.convexOn_boundaryConvexEnvelope hD_open hD_conv hD_bdd hD_ne hf
  refine ⟨isConvexEnvelopeViscositySubsol_of_convexOn hD_open
    (hconv_cl.subset subset_closure hD_conv), ?_⟩
  rw [isConvexEnvelopeViscositySupersol_iff_isLocalMinOn]
  intro x₀ hx₀ ψ hψ hmin
  by_contra hpos
  push Not at hpos
  set μ : ℝ := TauCeti.PDE.symmMinEigenvalue (TauCeti.hessianOperator ψ x₀) / 2
  have hμ : 0 < μ := half_pos hpos
  let g : E → ℝ :=
    fun x ↦ ψ x - ψ x₀ - fderiv ℝ ψ x₀ (x - x₀) - (μ / 2) * ‖x - x₀‖ ^ 2
  obtain ⟨r₀, hr₀_pos, hr₀_cd⟩ := Metric.eventually_nhds_iff.mp (hψ.eventually (by norm_num))
  have hψ_on : ContDiffOn ℝ 2 ψ (Metric.ball x₀ r₀) := fun y hy ↦
    (hr₀_cd (Metric.mem_ball.mp hy)).contDiffWithinAt
  have hg_on : ContDiffOn ℝ 2 g (Metric.ball x₀ r₀) := by
    have hlin : ContDiffOn ℝ 2 (fun x ↦ ψ x - ψ x₀ - fderiv ℝ ψ x₀ (x - x₀))
        (Metric.ball x₀ r₀) :=
      (hψ_on.sub contDiffOn_const).sub
        ((fderiv ℝ ψ x₀).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
    exact hlin.sub
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).contDiffOn
  have hg_at : ∀ y ∈ Metric.ball x₀ r₀, ContDiffAt ℝ 2 g y := fun y hy ↦
    hg_on.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
  have hfd_g : ∀ x ∈ Metric.ball x₀ r₀,
      fderiv ℝ g x = fderiv ℝ ψ x - fderiv ℝ ψ x₀ - μ • innerSL ℝ (x - x₀) := by
    intro x hx
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
      ((hr₀_cd (Metric.mem_ball.mp hx)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt (fun w ↦ fderiv ℝ ψ x₀ (w - x₀)) (fderiv ℝ ψ x₀) x := by
      have hsub : HasFDerivAt (fun w : E ↦ w - x₀) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).sub_const x₀
      simpa [Function.comp_def] using (fderiv ℝ ψ x₀).hasFDerivAt.comp x hsub
    have h3 : HasFDerivAt (fun w ↦ (μ / 2) * ‖w - x₀‖ ^ 2) (μ • innerSL ℝ (x - x₀)) x := by
      have hsub : HasFDerivAt (fun w : E ↦ w - x₀) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).sub_const x₀
      exact (((hasFDerivAt_norm_sq (x - x₀)).comp x hsub).const_mul (μ / 2)).congr_fderiv
        (by ext v; simp; ring)
    exact (((h1.sub_const (ψ x₀)).sub h2).sub h3).fderiv
  have hball_pos : ∃ r > 0, r < r₀ ∧ Metric.closedBall x₀ r ⊆ D ∧
      (∀ w ∈ Metric.closedBall x₀ r,
        TauCeti.boundaryConvexEnvelope D f x₀ - ψ x₀ ≤
          TauCeti.boundaryConvexEnvelope D f w - ψ w) ∧
      (∀ y ∈ Metric.closedBall x₀ r, ∀ z : E, ‖z‖ = 1 →
        μ / 2 ≤ fderiv ℝ (fderiv ℝ g) y z z) := by
    have hmin_nhds : IsLocalMin (TauCeti.boundaryConvexEnvelope D f - ψ) x₀ :=
      hmin.isLocalMin (IsOpen.mem_nhds hD_open hx₀)
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
      (hmin_nhds.and (Filter.mem_of_superset (IsOpen.mem_nhds hD_open hx₀) fun y hy ↦ hy))
    have hcont_f2 : ContinuousOn (fderiv ℝ (fderiv ℝ g)) (Metric.ball x₀ r₀) :=
      ((hg_on.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).fderiv_of_isOpen
        Metric.isOpen_ball (m := 0) (by norm_num)).continuousOn
    have hpsd_x₀ : ∀ z : E, ‖z‖ = 1 → μ ≤ fderiv ℝ (fderiv ℝ g) x₀ z z := by
      intro z hz
      have hev_fd : fderiv ℝ g =ᶠ[𝓝 x₀]
          fun x ↦ fderiv ℝ ψ x - fderiv ℝ ψ x₀ - μ • innerSL ℝ (x - x₀) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr₀_pos) fun x hx ↦ hfd_g x hx
      have hd1 : DifferentiableAt ℝ (fderiv ℝ ψ) x₀ :=
        (hψ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      let inCLM : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
      have hd2 : HasFDerivAt (fun x ↦ μ • innerSL ℝ (x - x₀)) (μ • inCLM) x₀ :=
        ((inCLM.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)).const_smul μ).congr_fderiv
          (by ext x v; simp [inCLM])
      have hsub_fd : HasFDerivAt (fun x ↦ fderiv ℝ ψ x - fderiv ℝ ψ x₀ - μ • innerSL ℝ (x - x₀))
          (fderiv ℝ (fderiv ℝ ψ) x₀ - μ • inCLM) x₀ :=
        (hd1.hasFDerivAt.sub_const _).sub hd2
      rw [hev_fd.fderiv_eq, hsub_fd.fderiv]
      have hzz : inCLM z z = 1 := by
        dsimp only [inCLM]
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hz, one_pow]
      simp only [sub_apply, smul_apply, smul_eq_mul, hzz, mul_one]
      have hle := TauCeti.PDE.symmMinEigenvalue_le_inner_of_mem_sphere
        (TauCeti.hessianOperator ψ x₀) (by simpa [Metric.mem_sphere, dist_zero_right] using hz)
      rw [TauCeti.inner_hessianOperator_left] at hle
      dsimp only [μ] at hle ⊢
      linarith
    have huc_f2 : UniformContinuousOn (fderiv ℝ (fderiv ℝ g)) (Metric.closedBall x₀ (r₀ / 2)) :=
      (isCompact_closedBall x₀ (r₀ / 2)).uniformContinuousOn_of_continuous
        (hcont_f2.mono (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)))
    obtain ⟨r₂, hr₂_pos, hr₂_prop⟩ :=
      Metric.uniformContinuousOn_iff.mp huc_f2 (μ / 2) (half_pos hμ)
    set r : ℝ := min (r₁ / 2) (min (r₂ / 2) (r₀ / 2))
    have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (lt_min (half_pos hr₂_pos) (half_pos hr₀_pos))
    have hr_lt_r₀ : r < r₀ := by
      have : r ≤ r₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    refine ⟨r, hr_pos, hr_lt_r₀, fun w hw ↦ ?_, fun w hw ↦ ?_, fun y hy z hz ↦ ?_⟩
    · rw [Metric.mem_closedBall] at hw
      exact (hr₁ (lt_of_le_of_lt hw (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)))).2
    · rw [Metric.mem_closedBall] at hw
      exact (hr₁ (lt_of_le_of_lt hw (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)))).1
    · rw [Metric.mem_closedBall] at hy
      have hy_r₀2 : y ∈ Metric.closedBall x₀ (r₀ / 2) :=
        Metric.mem_closedBall.mpr (hy.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hy_r₂ : dist y x₀ < r₂ :=
        lt_of_le_of_lt hy (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
          (half_lt_self hr₂_pos))
      have hop : ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x₀‖ < μ / 2 := by
        simpa [dist_eq_norm] using hr₂_prop y hy_r₀2 x₀
          (Metric.mem_closedBall_self (half_pos hr₀_pos).le) hy_r₂
      have hdiff_le : |(fderiv ℝ (fderiv ℝ g) x₀ - fderiv ℝ (fderiv ℝ g) y) z z| ≤
          ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x₀‖ := by
        have h1 : |(fderiv ℝ (fderiv ℝ g) x₀ - fderiv ℝ (fderiv ℝ g) y) z z| ≤
            ‖(fderiv ℝ (fderiv ℝ g) x₀ - fderiv ℝ (fderiv ℝ g) y) z‖ * ‖z‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
        have h2 : ‖(fderiv ℝ (fderiv ℝ g) x₀ - fderiv ℝ (fderiv ℝ g) y) z‖ ≤
            ‖fderiv ℝ (fderiv ℝ g) x₀ - fderiv ℝ (fderiv ℝ g) y‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ _
        calc |(fderiv ℝ (fderiv ℝ g) x₀ - fderiv ℝ (fderiv ℝ g) y) z z|
            ≤ ‖fderiv ℝ (fderiv ℝ g) x₀ - fderiv ℝ (fderiv ℝ g) y‖ * ‖z‖ * ‖z‖ :=
              h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))
          _ = ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x₀‖ := by
              rw [norm_sub_rev, hz, mul_one, mul_one]
      have hsub_eq : (fderiv ℝ (fderiv ℝ g) x₀ - fderiv ℝ (fderiv ℝ g) y) z z =
          fderiv ℝ (fderiv ℝ g) x₀ z z - fderiv ℝ (fderiv ℝ g) y z z := rfl
      linarith [hpsd_x₀ z hz, (abs_le.mp (hdiff_le.trans hop.le)).2, hsub_eq]
  obtain ⟨r, hr_pos, hr_lt_r₀, hr_sub_D, hr_min, hr_psd⟩ := hball_pos
  have hg_sphere : ∀ w ∈ Metric.sphere x₀ r, (μ / 4) * r ^ 2 ≤ g w := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    set z : E := r⁻¹ • (w - x₀)
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hw, inv_mul_cancel₀ hr_pos.ne']
    have hw_eq : w = x₀ + r • z := by simp only [z, smul_inv_smul₀ hr_pos.ne']; abel
    rw [hw_eq]
    let h : ℝ → ℝ := fun t ↦ g (x₀ + t • z)
    have hmem_r₀ : ∀ t ∈ Icc (0 : ℝ) r, x₀ + t • z ∈ Metric.ball x₀ r₀ := fun t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hz_norm, mul_one,
        Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hr_lt_r₀
    have hh_cd : ∀ t ∈ Icc (0 : ℝ) r, ContDiffAt ℝ 2 h t := fun t ht ↦
      (hg_at _ (hmem_r₀ t ht)).comp t (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    have hh0 : h 0 = 0 := by simp [h, g]
    have hdh : ∀ t ∈ Icc (0 : ℝ) r, deriv h t = fderiv ℝ g (x₀ + t • z) z := fun t ht ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • z) z t := by
        simpa using ((hasDerivAt_id t).smul_const z).const_add x₀
      have hgd : HasFDerivAt g (fderiv ℝ g (x₀ + t • z)) (x₀ + t • z) :=
        ((hg_at _ (hmem_r₀ t ht)).differentiableAt (by norm_num)).hasFDerivAt
      exact (hgd.comp_hasDerivAt t hline).deriv
    have hdh0 : deriv h 0 = 0 := by
      rw [hdh 0 ⟨le_rfl, hr_pos.le⟩, zero_smul, add_zero, hfd_g x₀ (Metric.mem_ball_self hr₀_pos)]
      simp
    have hdh_at : ∀ t ∈ Icc (0 : ℝ) r,
        HasDerivAt (deriv h) (fderiv ℝ (fderiv ℝ g) (x₀ + t • z) z z) t := fun t ht ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • z) z t := by
        simpa using ((hasDerivAt_id t).smul_const z).const_add x₀
      have hgd : DifferentiableAt ℝ (fderiv ℝ g) (x₀ + t • z) :=
        ((hg_at _ (hmem_r₀ t ht)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hev : deriv h =ᶠ[𝓝 t] fun s ↦ fderiv ℝ g (x₀ + s • z) z := by
        have hr_sub_pos : 0 < r₀ - t := sub_pos.mpr (ht.2.trans_lt hr_lt_r₀)
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds t hr_sub_pos) fun s hs ↦ ?_
        have hs_mem : x₀ + s • z ∈ Metric.ball x₀ r₀ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hz_norm, mul_one,
            Real.norm_eq_abs]
          have hst : |s - t| < r₀ - t := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
          have h1 : |s| ≤ |s - t| + |t| := by simpa using abs_add_le (s - t) t
          have h2 : |t| = t := abs_of_nonneg ht.1
          linarith
        have hline_s : HasDerivAt (fun u : ℝ ↦ x₀ + u • z) z s := by
          simpa using ((hasDerivAt_id s).smul_const z).const_add x₀
        have hgd_s : HasFDerivAt g (fderiv ℝ g (x₀ + s • z)) (x₀ + s • z) :=
          ((hg_at _ hs_mem).differentiableAt (by norm_num)).hasFDerivAt
        exact (hgd_s.comp_hasDerivAt s hline_s).deriv
      have hcomp :=
        ((ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp _ hgd.hasFDerivAt).comp_hasDerivAt
          t hline
      exact (hcomp.congr_of_eventuallyEq hev).congr_deriv (by simp)
    have hddh : ∀ t ∈ Icc (0 : ℝ) r, μ / 2 ≤ deriv (deriv h) t := fun t ht ↦ by
      rw [(hdh_at t ht).deriv]
      have hmem_ball : x₀ + t • z ∈ Metric.closedBall x₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hz_norm, mul_one,
          Real.norm_of_nonneg ht.1]
        exact ht.2
      exact hr_psd (x₀ + t • z) hmem_ball z hz_norm
    have hdh_diff : ∀ t ∈ Icc (0 : ℝ) r,
        DifferentiableAt ℝ (fun s ↦ deriv h s - (μ / 2) * s) t := fun t ht ↦
      (hdh_at t ht).differentiableAt.sub (differentiableAt_id.const_mul (μ / 2))
    have hdh_cont : ContinuousOn (fun s ↦ deriv h s - (μ / 2) * s) (Icc 0 r) := fun t ht ↦
      (hdh_diff t ht).continuousAt.continuousWithinAt
    have hdh_ge : ∀ s ∈ Icc (0 : ℝ) r, (μ / 2) * s ≤ deriv h s := by
      have hnonneg := nonneg_on_Icc_of_deriv_nonneg hdh_cont hdh_diff (by simp [hdh0])
        fun t ht ↦ by
          have hd_lin : HasDerivAt (fun s : ℝ ↦ (μ / 2) * s) (μ / 2) t := by
            simpa using (hasDerivAt_id t).const_mul (μ / 2)
          change 0 ≤ deriv (deriv h - fun s : ℝ ↦ (μ / 2) * s) t
          rw [deriv_sub (hdh_at t ht).differentiableAt hd_lin.differentiableAt, hd_lin.deriv]
          linarith [hddh t ht]
      intro s hs
      have := hnonneg s hs
      linarith
    have hh_diff : ∀ t ∈ Icc (0 : ℝ) r,
        DifferentiableAt ℝ (fun s ↦ h s - (μ / 4) * s ^ 2) t := fun t ht ↦
      ((hh_cd t ht).differentiableAt (by norm_num)).sub ((differentiableAt_id.pow 2).const_mul _)
    have hh_cont : ContinuousOn (fun s ↦ h s - (μ / 4) * s ^ 2) (Icc 0 r) := fun t ht ↦
      (hh_diff t ht).continuousAt.continuousWithinAt
    have hh_ge : (μ / 4) * r ^ 2 ≤ h r := by
      have hnonneg := nonneg_on_Icc_of_deriv_nonneg hh_cont hh_diff (by simp [hh0])
        fun t ht ↦ by
          have hd_q : HasDerivAt (fun s : ℝ ↦ (μ / 4) * s ^ 2) ((μ / 2) * t) t :=
            ((hasDerivAt_pow 2 t).const_mul (μ / 4)).congr_deriv (by ring)
          have hh_d : DifferentiableAt ℝ h t := (hh_cd t ht).differentiableAt (by norm_num)
          change 0 ≤ deriv (h - fun s : ℝ ↦ (μ / 4) * s ^ 2) t
          rw [deriv_sub hh_d hd_q.differentiableAt, hd_q.deriv]
          linarith [hdh_ge t ht]
      have := hnonneg r ⟨hr_pos.le, le_rfl⟩
      linarith
    exact hh_ge
  let p₀ : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ψ x₀)
  have hp₀ : ∀ w : E, ⟪p₀, w⟫_ℝ = fderiv ℝ ψ x₀ w := fun w ↦
    InnerProductSpace.toDual_symm_apply
  let c₀ : ℝ := TauCeti.boundaryConvexEnvelope D f x₀ - ⟪p₀, x₀⟫_ℝ + (μ / 4) * r ^ 2
  have hadm : ∀ z ∈ frontier D, ⟪p₀, z⟫_ℝ + c₀ ≤ f z := by
    intro z hz
    have hz_not_ball : z ∉ Metric.closedBall x₀ r := fun hmem ↦ by
      have hzD : z ∈ D := hr_sub_D hmem
      have : z ∉ D := by rw [frontier, hD_open.interior_eq] at hz; exact hz.2
      exact this hzD
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz_not_ball
    have hdist_pos : 0 < ‖z - x₀‖ := lt_trans hr_pos hz_not_ball
    set tStar : ℝ := r / ‖z - x₀‖
    have htStar_pos : 0 < tStar := div_pos hr_pos hdist_pos
    have htStar_lt1 : tStar < 1 := (div_lt_one hdist_pos).mpr hz_not_ball
    set w : E := (1 - tStar) • x₀ + tStar • z
    have hw_sub : w - x₀ = tStar • (z - x₀) := by simp only [w]; module
    have hw_sphere : w ∈ Metric.sphere x₀ r := by
      rw [Metric.mem_sphere, dist_eq_norm, hw_sub, norm_smul, Real.norm_of_nonneg htStar_pos.le]
      simp only [tStar]
      exact div_mul_cancel₀ r hdist_pos.ne'
    have hgw := hg_sphere w hw_sphere
    have hmin_w := hr_min w (Metric.sphere_subset_closedBall hw_sphere)
    have hu_w_ge :
        TauCeti.boundaryConvexEnvelope D f x₀ + ⟪p₀, w - x₀⟫_ℝ + (μ / 4) * r ^ 2 ≤
          TauCeti.boundaryConvexEnvelope D f w := by
      simp only [g] at hgw
      have hnorm_w : ‖w - x₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hw_sphere
      rw [hnorm_w, ← hp₀ (w - x₀)] at hgw
      have : 0 ≤ (μ / 2) * r ^ 2 := by positivity
      linarith
    have hconv_seg := hconv_cl.2 (subset_closure hx₀) (frontier_subset_closure hz)
      (sub_nonneg.mpr htStar_lt1.le) htStar_pos.le (sub_add_cancel 1 tStar)
    have hfr_eq := TauCeti.boundaryConvexEnvelope_eqOn_frontier
      hD_open hD_conv hD_bdd hD_ne hD_strict hf hz
    rw [hfr_eq, smul_eq_mul, smul_eq_mul] at hconv_seg
    rw [hw_sub, real_inner_smul_right] at hu_w_ge
    have hstep1 : tStar * ⟪p₀, z - x₀⟫_ℝ + (μ / 4) * r ^ 2 ≤
        tStar * (f z - TauCeti.boundaryConvexEnvelope D f x₀) := by linarith
    have hstep2 : tStar * ((μ / 4) * r ^ 2) ≤ (μ / 4) * r ^ 2 :=
      mul_le_of_le_one_left (by positivity) htStar_lt1.le
    have hstep3 : tStar * (⟪p₀, z - x₀⟫_ℝ + (μ / 4) * r ^ 2) ≤
        tStar * (f z - TauCeti.boundaryConvexEnvelope D f x₀) := by linarith
    have hstep4 : ⟪p₀, z - x₀⟫_ℝ + (μ / 4) * r ^ 2 ≤
        f z - TauCeti.boundaryConvexEnvelope D f x₀ :=
      le_of_mul_le_mul_left hstep3 htStar_pos
    simp only [c₀, inner_sub_right] at hstep4 ⊢
    linarith
  have hle_sup := TauCeti.affine_le_boundaryConvexEnvelope
    hD_open hD_conv hD_bdd hD_ne hf hadm (subset_closure hx₀)
  have hval_x₀ : ⟪p₀, x₀⟫_ℝ + c₀ = TauCeti.boundaryConvexEnvelope D f x₀ + (μ / 4) * r ^ 2 := by
    simp only [c₀]; ring
  have hstrict : 0 < (μ / 4) * r ^ 2 := by positivity
  linarith

/-- Uniqueness of continuous viscosity solutions to `-λ₁(D²u) = 0` on `D` with boundary datum
`f`: every such solution coincides on `closure D` with `TauCeti.boundaryConvexEnvelope D f`. -/
theorem eq_boundaryConvexEnvelope_of_isConvexEnvelopeViscositySol
    {D : Set E} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) (hD_ne : D.Nonempty)
    (hD_strict : TauCeti.HasStrictSupportingHyperplanes D)
    {f u : E → ℝ} (hf : ContinuousOn f (frontier D)) (hu_cont : ContinuousOn u (closure D))
    (hu_sol : IsConvexEnvelopeViscositySol D u) (hu_bnd : EqOn u f (frontier D)) :
    EqOn u (TauCeti.boundaryConvexEnvelope D f) (closure D) := by
  have henv_cont :=
    TauCeti.continuousOn_boundaryConvexEnvelope hD_open hD_conv hD_bdd hD_ne hD_strict hf
  have henv_sol :=
    isConvexEnvelopeViscositySol_boundaryConvexEnvelope hD_open hD_conv hD_bdd hD_ne hD_strict hf
  have henv_fr :=
    TauCeti.boundaryConvexEnvelope_eqOn_frontier hD_open hD_conv hD_bdd hD_ne hD_strict hf
  intro x hx
  apply le_antisymm
  · refine convexEnvelopeViscosityComparison hD_open hD_bdd hD_conv
      hu_cont.upperSemicontinuousOn hu_sol.1 henv_cont.lowerSemicontinuousOn henv_sol.2
      (fun y hy ↦ ?_) x hx
    rw [hu_bnd hy, henv_fr hy]
  · refine convexEnvelopeViscosityComparison hD_open hD_bdd hD_conv
      henv_cont.upperSemicontinuousOn henv_sol.1 hu_cont.lowerSemicontinuousOn hu_sol.2
      (fun y hy ↦ ?_) x hx
    rw [hu_bnd hy, henv_fr hy]

end ConvexEnvelopeViscosityPDE

section Witnesses

/-- Non-vacuity witness on `ℝ²`: every affine function is a viscosity solution of `-λ₁(D²u) = 0`
on the unit disk. -/
theorem fin2_affine_isConvexEnvelopeViscositySol (ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c : ℝ) :
    IsConvexEnvelopeViscositySol (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun x ↦ ℓ x + c) := by
  refine ⟨?_, ?_⟩
  · refine isConvexEnvelopeViscositySubsol_of_convexOn Metric.isOpen_ball ?_
    refine ⟨convex_ball _ _, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    have hc : c = (a + b) * c := by rw [hab, one_mul]
    linarith
  · rw [isConvexEnvelopeViscositySupersol_iff_isLocalMinOn]
    intro x₀ hx₀ ψ hψ hmin
    obtain ⟨z, hz_mem, hz_eq⟩ := TauCeti.PDE.exists_mem_sphere_inner_eq_symmMinEigenvalue
      (TauCeti.hessianOperator ψ x₀)
    have hz_norm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz_mem
    rw [← hz_eq, TauCeti.inner_hessianOperator_left]
    have hmin_nhds : IsLocalMin ((fun x ↦ ℓ x + c) - ψ) x₀ :=
      hmin.isLocalMin (IsOpen.mem_nhds Metric.isOpen_ball hx₀)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hmin_nhds
    have hsymm_diff : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        (t ^ 2)⁻¹ • (ψ (x₀ + t • z) - 2 • ψ x₀ + ψ (x₀ - t • z)) ≤ 0 := by
      have hball : ∀ᶠ t : ℝ in 𝓝[≠] 0, dist t 0 < r :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr_pos)
      refine hball.mono fun t ht ↦ ?_
      rw [Real.dist_eq, sub_zero] at ht
      have hplus_dist : dist (x₀ + t • z) x₀ < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hz_norm, mul_one, Real.norm_eq_abs]
        exact ht
      have hminus_dist : dist (x₀ - t • z) x₀ < r := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hz_norm, mul_one,
          Real.norm_eq_abs]
        exact ht
      have hle_plus := hr_sub hplus_dist
      have hle_minus := hr_sub hminus_dist
      simp only [Pi.sub_apply, map_add, map_sub, map_smul, smul_eq_mul] at hle_plus hle_minus
      rw [smul_eq_mul, nsmul_eq_mul]
      have hnum : ψ (x₀ + t • z) - 2 * ψ x₀ + ψ (x₀ - t • z) ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg t)) hnum
    have hlim : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ • (ψ (x₀ + t • z) - 2 • ψ x₀ + ψ (x₀ - t • z)))
        (𝓝[≠] 0) (𝓝 (fderiv ℝ (fderiv ℝ ψ) x₀ z z)) := by
      simpa [pureSecondDeriv_def] using
        tendsto_secondSymmDiffQuot hψ z
    exact le_of_tendsto hlim hsymm_diff

/-- Sharpness witness on `ℝ²`: `u(x) = -‖x‖²` is strictly concave and fails to be a viscosity
subsolution of `-λ₁(D²u) = 0` on the unit disk. -/
theorem fin2_neg_normSq_not_isConvexEnvelopeViscositySubsol :
    ¬ IsConvexEnvelopeViscositySubsol (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(‖x‖ ^ 2)) := by
  intro hsub
  have hcd : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(‖x‖ ^ 2)) 0 :=
    (contDiff_norm_sq ℝ).neg.contDiffAt
  have htouch : TauCeti.PDE.TouchesFromAboveOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(‖x‖ ^ 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(‖x‖ ^ 2)) 0 :=
    TauCeti.PDE.touchesFromAboveOn_iff.mpr
      ⟨Metric.mem_ball_self zero_lt_one, rfl, .of_forall fun _ ↦ le_rfl⟩
  have hge := hsub 0 (Metric.mem_ball_self zero_lt_one) _ hcd htouch
  have heig : TauCeti.PDE.symmMinEigenvalue
      (TauCeti.hessianOperator (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(‖x‖ ^ 2)) 0) = -2 := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(‖x‖ ^ 2)) =
        fun x ↦ (0 : ℝ) + (-1 : ℝ) * ‖x - 0‖ ^ 2 := by
      ext x; simp
    rw [heq, symmMinEigenvalue_hessianOperator_add_quad_sub
      (contDiffAt_const (c := (0 : ℝ)) (x := (0 : EuclideanSpace ℝ (Fin 2)))) (-1),
      show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) =
        fun y ↦ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y + 0 from by ext; simp,
      hessianOperator_affine, TauCeti.PDE.symmMinEigenvalue_zero, zero_add]
    norm_num
  linarith

end Witnesses

end PaperLib.FullyNonlinearElliptic
