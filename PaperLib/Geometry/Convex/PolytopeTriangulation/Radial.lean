module

public import PaperLib.Geometry.Convex.PolytopeTriangulation.Stellar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.Convex.Measure
public import TauCeti.Analysis.Convex.SimplicialComplex.Map

import Mathlib.Topology.LocallyFinite
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation
import TauCeti.Analysis.Normed.Affine.Generic

/-!
# Radial Boundary Projections and Piecewise-Linear Radial Pushouts

This module develops radial boundary projections, generic center selection for finite point
arrangements, and piecewise-linear radial pushout deformations of boundary simplicial complexes:

- **Radial boundary characterization and projections**: for any compact convex set `Q ⊆ E` with
  center `c ∈ interior Q`, a point `y ∈ E` lies on `frontier Q` iff `y ≠ c` and
  `radialFun ((-c) +ᵥ Q) (y - c) = 1` (`Convex.mem_frontier_iff_radialFun_neg_vadd_eq_one`), while
  points in `interior Q \ {c}` satisfy `1 < radialFun ((-c) +ᵥ Q) (p - c)`. The radial projection
  `Convex.radialProjToFrontier Q c` maps every point `p ≠ c` onto `frontier Q` (`y ↦ y` on
  `frontier Q`), and in spaces of dimension `≥ 2`,
  `Convex.exists_interior_generic_center_of_two_le_finrank` selects `c ∈ interior Q` avoiding all
  points and pairwise lines of a finite set `P`, making `radialProjToFrontier Q c` injective on `P`.
- **Piecewise-linear radial pushout (`Convex.radialPushMap`, `Convex.radialPushComplex`)**:
  interpolating `v ↦ c + ψ v • (v - c)` (`0 < ψ v` on `K.vertices`) across a finite boundary
  simplicial complex `K` of `frontier Q` yields a continuous simplexwise-affine map injective on
  `K.space` (`Convex.injOn_radialPushMap`), preserving simplicial complex structure (`K.map`) and
  cell purity (`Convex.pure_card_radialPushComplex`).
- **Induced star bodies, exact radial formula, and strict Haar volume decrease**:
  the image `radialPushMap '' K.space` is radially homeomorphic to `Metric.sphere (0 : E) 1` and
  coincides with `frontier (Convex.radialPushBody ...)`. Its radial function satisfies an explicit
  barycentric harmonic-mean formula (`Convex.radialPushSphereFun_eq`), proving inclusion
  monotonicity for `ψ₂ ≤ ψ₁`, equality with `Q` at `ψ ≡ 1`, and strict additive Haar volume
  decrease `μ (radialPushBody ... ψ₂) < μ (radialPushBody ... ψ₁)` whenever `ψ₂ v₀ < ψ₁ v₀`.
- **Concrete witnesses**: a full volume-decrease witness on a subdivided boundary of
  `TauCeti.fullSimplex 2` and a sharpness witness on `EuclideanSpace ℝ (Fin 1)` for `2 ≤ finrank`.

## Main declarations

- `Convex.IsStarBody.mem_frontier_iff_radialFun_eq_one`,
  `Convex.mem_frontier_iff_radialFun_neg_vadd_eq_one`,
  `Convex.one_lt_radialFun_neg_vadd_of_mem_interior`,
  `Convex.radialProjToFrontier`, `Convex.radialProjToFrontier_def`,
  `Convex.radialProjToFrontier_mem_frontier_of_ne`,
  `Convex.radialProjToFrontier_eq_self_of_mem_frontier`,
  `Convex.radialProjToFrontier_injOn_of_notMem_affineSpan`,
  `Convex.exists_interior_generic_center_of_two_le_finrank`.
- `Convex.radialPushMap`, `Convex.continuousOn_radialPushMap`,
  `Convex.radialPushMap_vertex`, `Convex.radialPushMap_affine_on_face`,
  `Convex.injOn_radialPushMap`, `Convex.radialPushMap_ne_of_mem_space`,
  `Convex.eqOn_radialPushMap_id_of_ones`, `Convex.radialPushComplex`,
  `Convex.mem_radialPushComplex_faces`, `Convex.finite_faces_radialPushComplex`,
  `Convex.space_radialPushComplex`, `Convex.vertices_radialPushComplex`,
  `Convex.pure_card_radialPushComplex`.
- `Convex.radialPushDirectionEquiv`, `Convex.coe_radialPushDirectionEquiv_apply`,
  `Convex.radialPushSphereFun`, `Convex.radialPushSphereFun_pos`,
  `Convex.continuous_radialPushSphereFun`, `Convex.radialPushSphereFun_eq`,
  `Convex.radialPushSphereFun_vertex`, `Convex.radialPushBody`,
  `Convex.isStarBody_neg_vadd_radialPushBody`, `Convex.isCompact_radialPushBody`,
  `Convex.isClosed_radialPushBody`, `Convex.mem_radialPushBody_iff_norm_le`,
  `Convex.frontier_radialPushBody`, `Convex.radialPushBody_eq_self_of_ones`,
  `Convex.radialPushBody_subset_of_le`, `Convex.measure_radialPushBody_lt`.
- `Convex.radialPushBody_fullSimplex_two_witness`,
  `Convex.exists_not_avoid_affineSpan_fin_one`.
-/

public section

open Metric Set Filter Topology MeasureTheory
open scoped Pointwise

namespace Convex

/-! ### 1. Radial boundary coordinates, projections, and generic centers -/

section RadialProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_unit_smul' {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma norm_smul_unit_self {x : E} (hx : x ≠ 0) : ‖x‖ • (‖x‖⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma inv_norm_smul_pos {t : ℝ} (ht : 0 < t) {x : E} :
    ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul, mul_comm t⁻¹ ‖x‖⁻¹,
    mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

private lemma isStarBody_neg_vadd_of_compact_convex {Q : Set E} (hQc : IsCompact Q)
    (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q) : IsStarBody ((-c) +ᵥ Q) :=
  IsCompact.isStarBody_of_convex_zero_mem_interior (hQc.vadd (-c)) (hQv.vadd (-c)) <| by
    have h : (-c) +ᵥ c ∈ (-c) +ᵥ interior Q := vadd_mem_vadd_set hc
    simpa [vadd_eq_add, interior_vadd] using h

omit [NormedSpace ℝ E] in
private lemma mem_frontier_neg_vadd_iff {Q : Set E} {c y : E} :
    y ∈ frontier Q ↔ y - c ∈ frontier ((-c) +ᵥ Q) := by
  have heq : (Homeomorph.addLeft (-c)) '' frontier Q = frontier ((-c) +ᵥ Q) := by
    rw [(Homeomorph.addLeft (-c)).image_frontier]
    congr 1
  rw [← heq]
  constructor
  · intro hy; exact ⟨y, hy, by simp [sub_eq_add_neg, add_comm]⟩
  · rintro ⟨a, ha, hae⟩
    have hay : a = y := by
      have := congrArg (· + c) hae
      simpa [add_assoc, add_comm] using this
    rwa [hay] at ha

/-- For a star body `L`, a vector `z` lies on `frontier L` if and only if `z ≠ 0` and
`radialFun L z = 1`. -/
theorem IsStarBody.mem_frontier_iff_radialFun_eq_one {L : Set E} (hL : IsStarBody L) {z : E} :
    z ∈ frontier L ↔ z ≠ 0 ∧ radialFun L z = 1 := by
  constructor
  · intro hz
    have hz_ne : z ≠ 0 := fun h0 ↦ hz.2 (h0 ▸ hL.zero_mem_interior)
    have hsph := (hL.radialScaleToBall_mem_sphere_iff (hL.isClosed.frontier_subset hz)).mpr hz
    have hnorm : ‖radialScaleToBall L z‖ = 1 := mem_sphere_zero_iff_norm.mp hsph
    rw [radialScaleToBall_of_ne_zero L hz_ne, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (radialFun_nonneg L _))] at hnorm
    have hhom : radialFun L (‖z‖⁻¹ • z) = ‖z‖ * radialFun L z := by
      have := radialFun_smul_pos L (inv_pos.mpr (norm_pos_iff.mpr hz_ne)) z
      simpa [inv_inv] using this
    rw [hhom] at hnorm
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    refine ⟨hz_ne, ?_⟩
    have hmul : (‖z‖ * radialFun L z)⁻¹ * ‖z‖ = (radialFun L z)⁻¹ := by
      calc (‖z‖ * radialFun L z)⁻¹ * ‖z‖ = (radialFun L z)⁻¹ * ‖z‖⁻¹ * ‖z‖ := by
            rw [mul_inv_rev]
        _ = (radialFun L z)⁻¹ * (‖z‖⁻¹ * ‖z‖) := by rw [mul_assoc]
        _ = (radialFun L z)⁻¹ := by rw [inv_mul_cancel₀ hnz.ne', mul_one]
    rw [hmul] at hnorm
    exact inv_eq_one.mp hnorm
  · rintro ⟨hz_ne, hrad⟩
    have hnorm : ‖radialScaleToBall L z‖ = 1 := by
      rw [radialScaleToBall_of_ne_zero L hz_ne, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (radialFun_nonneg L _))]
      have hhom : radialFun L (‖z‖⁻¹ • z) = ‖z‖ * radialFun L z := by
        have := radialFun_smul_pos L (inv_pos.mpr (norm_pos_iff.mpr hz_ne)) z
        simpa [inv_inv] using this
      rw [hhom, hrad, mul_one, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
    have hzL : z ∈ L := by
      rw [mem_iff_norm_le_radialFun hL.isCompact hL.starConvex hz_ne]
      have hhom : radialFun L (‖z‖⁻¹ • z) = ‖z‖ * radialFun L z := by
        have := radialFun_smul_pos L (inv_pos.mpr (norm_pos_iff.mpr hz_ne)) z
        simpa [inv_inv] using this
      rw [hhom, hrad, mul_one]
    exact (hL.radialScaleToBall_mem_sphere_iff hzL).mp (mem_sphere_zero_iff_norm.mpr hnorm)

/-- For a compact convex set `Q ⊆ E` with `c ∈ interior Q`, a point `y` lies on `frontier Q` if
and only if `y ≠ c` and `radialFun ((-c) +ᵥ Q) (y - c) = 1`. -/
theorem mem_frontier_iff_radialFun_neg_vadd_eq_one {Q : Set E} (hQc : IsCompact Q)
    (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q) {y : E} :
    y ∈ frontier Q ↔ y ≠ c ∧ radialFun ((-c) +ᵥ Q) (y - c) = 1 := by
  have hL := isStarBody_neg_vadd_of_compact_convex hQc hQv hc
  rw [mem_frontier_neg_vadd_iff, hL.mem_frontier_iff_radialFun_eq_one]
  exact and_congr_left' sub_ne_zero

/-- For a compact convex set `Q ⊆ E` and `c, p ∈ interior Q` with `p ≠ c`, we have
`1 < radialFun ((-c) +ᵥ Q) (p - c)`. -/
theorem one_lt_radialFun_neg_vadd_of_mem_interior {Q : Set E} (hQc : IsCompact Q)
    {c p : E} (hp : p ∈ interior Q) (hpc : p ≠ c) :
    1 < radialFun ((-c) +ᵥ Q) (p - c) := by
  have hp_vadd : p - c ∈ interior ((-c) +ᵥ Q) := by
    have h : (-c) +ᵥ p ∈ (-c) +ᵥ interior Q := vadd_mem_vadd_set hp
    simpa [vadd_eq_add, interior_vadd, sub_eq_add_neg, add_comm] using h
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (p - c) hp_vadd
  have hne : p - c ≠ 0 := sub_ne_zero.mpr hpc
  have hnorm_pos : 0 < ‖p - c‖ := norm_pos_iff.mpr hne
  let ε : ℝ := δ / (2 * ‖p - c‖)
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  have hmem : (1 + ε) • (p - c) ∈ (-c) +ᵥ Q := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε_pos.le]
    calc ε * ‖p - c‖ = δ / 2 := by dsimp [ε]; field_simp [hnorm_pos.ne']
      _ < δ := half_lt_self hδ_pos
  have hbd := bddAbove_radialSet (hQc.vadd (-c)) hne
  exact lt_of_lt_of_le (by linarith) (le_csSup hbd ⟨by positivity, hmem⟩)

/-- Radial boundary projection from `c` onto `frontier Q`: `p ↦ c + ρ_{(-c)+ᵥ Q}(p - c) • (p - c)`.
-/
@[expose] noncomputable def radialProjToFrontier (Q : Set E) (c p : E) : E :=
  c + radialFun ((-c) +ᵥ Q) (p - c) • (p - c)

/-- Definitional unfolding of `Convex.radialProjToFrontier`. -/
theorem radialProjToFrontier_def (Q : Set E) (c p : E) :
    radialProjToFrontier Q c p = c + radialFun ((-c) +ᵥ Q) (p - c) • (p - c) := rfl

/-- For `p ≠ c` and `c ∈ interior Q` (`Q` compact convex), `radialProjToFrontier Q c p` lies on
`frontier Q`. -/
theorem radialProjToFrontier_mem_frontier_of_ne {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q)
    {c p : E} (hc : c ∈ interior Q) (hpc : p ≠ c) :
    radialProjToFrontier Q c p ∈ frontier Q := by
  have hL := isStarBody_neg_vadd_of_compact_convex hQc hQv hc
  have hne : p - c ≠ 0 := sub_ne_zero.mpr hpc
  have ht_pos : 0 < radialFun ((-c) +ᵥ Q) (p - c) := hL.radialFun_pos hne
  rw [mem_frontier_iff_radialFun_neg_vadd_eq_one hQc hQv hc, radialProjToFrontier_def,
    add_sub_cancel_left]
  refine ⟨fun h ↦ smul_ne_zero ht_pos.ne' hne (add_eq_left.mp h), ?_⟩
  rw [radialFun_smul_pos _ ht_pos]
  exact inv_mul_cancel₀ ht_pos.ne'

/-- Every boundary point `y ∈ frontier Q` is fixed by `radialProjToFrontier Q c`. -/
theorem radialProjToFrontier_eq_self_of_mem_frontier {Q : Set E} (hQc : IsCompact Q)
    (hQv : Convex ℝ Q) {c y : E} (hc : c ∈ interior Q) (hy : y ∈ frontier Q) :
    radialProjToFrontier Q c y = y := by
  have hrad := ((mem_frontier_iff_radialFun_neg_vadd_eq_one hQc hQv hc).mp hy).2
  rw [radialProjToFrontier_def, hrad, one_smul, add_sub_cancel]

/-- If `c ∉ S` and `c ∉ affineSpan ℝ ({p, q} : Set E)` for distinct `p, q ∈ S`, then
`radialProjToFrontier Q c` is injective on `S`. -/
theorem radialProjToFrontier_injOn_of_notMem_affineSpan {Q : Set E} (hQc : IsCompact Q)
    (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q) {S : Set E} (hcS : c ∉ S)
    (haff : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → c ∉ affineSpan ℝ ({p, q} : Set E)) :
    InjOn (radialProjToFrontier Q c) S := by
  have hL := isStarBody_neg_vadd_of_compact_convex hQc hQv hc
  intro p hp q hq hpq_eq
  by_contra hpq
  have hp_ne : p ≠ c := fun h ↦ hcS (h ▸ hp)
  have hq_ne : q ≠ c := fun h ↦ hcS (h ▸ hq)
  set tp : ℝ := radialFun ((-c) +ᵥ Q) (p - c)
  set tq : ℝ := radialFun ((-c) +ᵥ Q) (q - c)
  have htp_pos : 0 < tp := hL.radialFun_pos (sub_ne_zero.mpr hp_ne)
  have htq_pos : 0 < tq := hL.radialFun_pos (sub_ne_zero.mpr hq_ne)
  have hsmul : tp • (p - c) = tq • (q - c) := by
    have h1 := congrArg (· - c) hpq_eq
    simpa [radialProjToFrontier_def, tp, tq] using h1
  rcases eq_or_ne tp tq with hteq | htne
  · rw [hteq] at hsmul
    have hsub := smul_right_injective E htq_pos.ne' hsmul
    exact hpq (by calc p = (p - c) + c := (sub_add_cancel p c).symm
      _ = (q - c) + c := by rw [hsub]
      _ = q := sub_add_cancel q c)
  · have hden : tp - tq ≠ 0 := sub_ne_zero.mpr htne
    let a : ℝ := tp / (tp - tq)
    let b : ℝ := -tq / (tp - tq)
    have hlin : tp • p - tp • c = tq • q - tq • c := by simpa [smul_sub] using hsmul
    have hcomb : tp • p + (-tq) • q = (tp - tq) • c := by
      calc tp • p + (-tq) • q = tp • p - tq • q := by rw [neg_smul, sub_eq_add_neg]
        _ = tp • c - tq • c := by rw [sub_eq_sub_iff_sub_eq_sub.mp hlin]
        _ = (tp - tq) • c := by rw [sub_smul]
    have hdiv := congrArg ((tp - tq)⁻¹ • ·) hcomb
    rw [smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hden, one_smul] at hdiv
    have hc_eq : a • p + b • q = c := by simpa [a, b, div_eq_inv_mul] using hdiv
    have hc_mem : c ∈ affineSpan ℝ ({p, q} : Set E) := by
      rw [← hc_eq]
      have ha : p ∈ affineSpan ℝ ({p, q} : Set E) :=
        subset_affineSpan ℝ _ (Set.mem_insert _ _)
      have hb : q ∈ affineSpan ℝ ({p, q} : Set E) :=
        subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [hden]; ring
      have hline := AffineMap.lineMap_mem b ha hb
      rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] at hline
      exact hline
    exact haff p hp q hq hpq hc_mem

/-- In a finite-dimensional real normed space of dimension `≥ 2`, any nonempty open set `U`
contains a generic point avoiding all points of a finite set `P` and all lines spanned by pairs of
distinct points of `P`. -/
theorem exists_interior_generic_center_of_two_le_finrank [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) (P : Finset E) {U : Set E} (hU : IsOpen U)
    (hUne : U.Nonempty) :
    ∃ c ∈ U, c ∉ (P : Set E) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → c ∉ affineSpan ℝ ({p, q} : Set E) := by
  classical
  let ι := {z : P × P // (z.1 : E) ≠ (z.2 : E)} ⊕ P
  let A : ι → AffineSubspace ℝ E := fun
    | .inl ⟨⟨p, q⟩, _⟩ => affineSpan ℝ ({(p : E), (q : E)} : Set E)
    | .inr p => affineSpan ℝ ({(p : E)} : Set E)
  have hA : ∀ i : ι, A i ≠ ⊤ := by
    rintro (⟨⟨p, q⟩, _⟩ | p)
    · intro htop
      have htop' : affineSpan ℝ ({(p : E), (q : E)} : Set E) = ⊤ := htop
      have hle : Module.finrank ℝ (affineSpan ℝ ({(p : E), (q : E)} : Set E)).direction ≤ 1 := by
        rw [direction_affineSpan, vectorSpan_pair]
        exact (finrank_span_le_card ({(p : E) -ᵥ (q : E)} : Set E)).trans (by simp)
      have hrank : Module.finrank ℝ E =
          Module.finrank ℝ (affineSpan ℝ ({(p : E), (q : E)} : Set E)).direction := by
        have := congrArg (fun S : AffineSubspace ℝ E ↦ Module.finrank ℝ S.direction) htop'
        rw [AffineSubspace.direction_top, finrank_top] at this
        exact this.symm
      omega
    · intro htop
      have htop' : affineSpan ℝ ({(p : E)} : Set E) = ⊤ := htop
      have hle : Module.finrank ℝ (affineSpan ℝ ({(p : E)} : Set E)).direction = 0 := by simp
      have hrank : Module.finrank ℝ E =
          Module.finrank ℝ (affineSpan ℝ ({(p : E)} : Set E)).direction := by
        have := congrArg (fun S : AffineSubspace ℝ E ↦ Module.finrank ℝ S.direction) htop'
        rw [AffineSubspace.direction_top, finrank_top] at this
        exact this.symm
      omega
  obtain ⟨c, hcU, hcA⟩ := AffineSubspace.exists_mem_open_genericLocus A hA hU hUne
  refine ⟨c, hcU, fun hcP ↦ ?_, fun p hp q hq hpq hc_span ↦ ?_⟩
  · exact hcA (.inr ⟨c, hcP⟩) (subset_affineSpan ℝ _ (Set.mem_singleton c))
  · exact hcA (.inl ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hpq⟩) hc_span

end RadialProjection

/-! ### 2. Piecewise-linear radial pushout maps and image complexes -/

section RadialPushMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Continuous simplexwise-affine radial pushout map on a finite simplicial complex `K`,
sending each vertex `v ∈ K.vertices` to `c + ψ v • (v - c)`. -/
noncomputable def radialPushMap {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    (c : E) (ψ : E → ℝ) : E → E :=
  (let _ : Finite K.faces := hKfin.to_subtype
   Geometry.SimplicialComplex.exists_continuousOn_simplexwise_affine K (locallyFinite_of_finite _)
     (fun v ↦ c + ψ v • (v - c))).choose

/-- `radialPushMap` is continuous on `K.space`. -/
theorem continuousOn_radialPushMap {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    (c : E) (ψ : E → ℝ) : ContinuousOn (radialPushMap hKfin c ψ) K.space :=
  (let _ : Finite K.faces := hKfin.to_subtype
   Geometry.SimplicialComplex.exists_continuousOn_simplexwise_affine K (locallyFinite_of_finite _)
     (fun v ↦ c + ψ v • (v - c))).choose_spec.1

/-- On every vertex `v ∈ K.vertices`, `radialPushMap` equals `c + ψ v • (v - c)`. -/
@[simp, grind =]
theorem radialPushMap_vertex {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    (c : E) (ψ : E → ℝ) {v : E} (hv : v ∈ K.vertices) :
    radialPushMap hKfin c ψ v = c + ψ v • (v - c) :=
  (let _ : Finite K.faces := hKfin.to_subtype
   Geometry.SimplicialComplex.exists_continuousOn_simplexwise_affine K (locallyFinite_of_finite _)
     (fun v ↦ c + ψ v • (v - c))).choose_spec.2.1 hv

/-- On each face `s ∈ K.faces`, `radialPushMap` agrees with a continuous affine map matching
`v ↦ c + ψ v • (v - c)` on `s`. -/
theorem radialPushMap_affine_on_face {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    (c : E) (ψ : E → ℝ) {s : Finset E} (hs : s ∈ K.faces) :
    ∃ A : E →ᴬ[ℝ] E,
      EqOn A (fun v ↦ c + ψ v • (v - c)) (s : Set E) ∧
      EqOn (radialPushMap hKfin c ψ) A (convexHull ℝ (s : Set E)) :=
  (let _ : Finite K.faces := hKfin.to_subtype
   Geometry.SimplicialComplex.exists_continuousOn_simplexwise_affine K (locallyFinite_of_finite _)
     (fun v ↦ c + ψ v • (v - c))).choose_spec.2.2 s hs

/-- When `ψ ≡ 1` on `K.vertices`, `radialPushMap` equals the identity on `K.space`. -/
theorem eqOn_radialPushMap_id_of_ones {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    (c : E) {ψ : E → ℝ} (hones : ∀ v ∈ K.vertices, ψ v = 1) :
    EqOn (radialPushMap hKfin c ψ) id K.space := by
  refine Geometry.SimplicialComplex.eqOn_of_simplexwise_affine (K := K) (fun s hs ↦ ?_)
    (fun s _ ↦ ⟨AffineMap.id ℝ E, fun _ _ ↦ rfl⟩) (fun v hv ↦ ?_)
  · obtain ⟨A, -, hAf⟩ := radialPushMap_affine_on_face hKfin c ψ hs
    exact ⟨A.toAffineMap, hAf⟩
  · simp [radialPushMap_vertex hKfin c ψ hv, hones v hv]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma exists_pos_weight_of_sum_one {s : Finset E} {w : E → ℝ} (hw1 : ∑ v ∈ s, w v = 1) :
    ∃ v ∈ s, 0 < w v := by
  have hlt : ∑ v ∈ s, (0 : ℝ) < ∑ v ∈ s, w v := by simp [hw1]
  exact Finset.exists_lt_of_sum_lt hlt

private lemma radialPushMap_eval_convexComb {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) (c : E) (ψ : E → ℝ) {s : Finset E} (hs : s ∈ K.faces)
    {w : E → ℝ} (hw1 : ∑ v ∈ s, w v = 1)
    (hx : (∑ v ∈ s, w v • v) ∈ convexHull ℝ (s : Set E)) :
    radialPushMap hKfin c ψ (∑ v ∈ s, w v • v) =
      c + ∑ v ∈ s, (w v * ψ v) • (v - c) := by
  obtain ⟨A, hAs, hAf⟩ := radialPushMap_affine_on_face hKfin c ψ hs
  have h1 : s.affineCombination ℝ id w = ∑ v ∈ s, w v • v := by
    rw [Finset.affineCombination_eq_linear_combination s id w hw1]
    rfl
  have h2 : s.affineCombination ℝ (A.toAffineMap ∘ id) w = ∑ v ∈ s, w v • A v := by
    rw [Finset.affineCombination_eq_linear_combination s (A.toAffineMap ∘ id) w hw1]
    rfl
  rw [hAf hx, ← h1]
  change A.toAffineMap (s.affineCombination ℝ id w) = _
  rw [Finset.map_affineCombination s id w hw1 A.toAffineMap, h2]
  have h3 : ∑ v ∈ s, w v • A v = ∑ v ∈ s, w v • (c + ψ v • (v - c)) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [hAs (Finset.mem_coe.mpr hv)]
  rw [h3]
  simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul, hw1, one_smul]

private lemma radialPushMap_ray_of_mem_simplex {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) (c : E) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ S : ℝ, 0 < S ∧ ∃ y ∈ convexHull ℝ (s : Set E),
      radialPushMap hKfin c ψ x = c + S • (y - c) ∧
      (x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) →
        y ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  have hS_pos : 0 < ∑ v ∈ s, w v * ψ v := by
    obtain ⟨v₀, hv₀, hwv₀⟩ := exists_pos_weight_of_sum_one hw1
    have hψv₀ : 0 < ψ v₀ := hψ v₀ (K.down_closed hs (Finset.singleton_subset_iff.mpr hv₀)
      (Finset.singleton_nonempty v₀))
    have hnonneg : ∀ v ∈ s, 0 ≤ w v * ψ v := fun v hv ↦ mul_nonneg (hw0 v hv)
      (hψ v (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v))).le
    exact lt_of_lt_of_le (mul_pos hwv₀ hψv₀) (Finset.single_le_sum hnonneg hv₀)
  set S : ℝ := ∑ v ∈ s, w v * ψ v
  let w' : E → ℝ := fun v ↦ (w v * ψ v) / S
  let y : E := ∑ v ∈ s, w' v • v
  have hw'0 : ∀ v ∈ s, 0 ≤ w' v := fun v hv ↦ div_nonneg (mul_nonneg (hw0 v hv)
    (hψ v (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))).le) hS_pos.le
  have hw'1 : ∑ v ∈ s, w' v = 1 := by
    dsimp [w']
    rw [← Finset.sum_div, div_self hS_pos.ne']
  have hy_mem : y ∈ convexHull ℝ (s : Set E) :=
    Finset.mem_convexHull'.mpr ⟨w', hw'0, hw'1, rfl⟩
  have hcomb : radialPushMap hKfin c ψ x = c + S • (y - c) := by
    have hx' : (∑ v ∈ s, w v • v) ∈ convexHull ℝ (s : Set E) := hwx ▸ hx
    rw [← hwx, radialPushMap_eval_convexComb hKfin c ψ hs hw1 hx']
    congr 1
    have hyc : S • (y - c) = S • y - S • c := smul_sub S y c
    have hSy : S • y = ∑ v ∈ s, (w v * ψ v) • v := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [smul_smul]
      dsimp [w']
      rw [mul_div_cancel₀ _ hS_pos.ne']
    have hSc : S • c = ∑ v ∈ s, (w v * ψ v) • c := by rw [← Finset.sum_smul]
    rw [hyc, hSy, hSc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [smul_sub]
  refine ⟨S, hS_pos, y, hy_mem, hcomb, fun hxint ↦ ?_⟩
  obtain ⟨u, hu0, hu1, hux⟩ := (Convex.mem_intrinsicInterior_convexHull_finset_iff (K.indep hs)).mp
    hxint
  let u₀ : E → ℝ := fun v ↦ if hv : v ∈ s then u ⟨v, hv⟩ else 0
  have hu0_1 : ∑ v ∈ s, u₀ v = 1 := by
    rw [← Finset.sum_coe_sort s u₀]
    simpa [u₀] using hu1
  have hu0_x : ∑ v ∈ s, u₀ v • v = x := by
    rw [← Finset.sum_coe_sort s (fun v ↦ u₀ v • v)]
    simpa [u₀] using hux
  have hw_eq : ∀ v ∈ s, w v = u₀ v := (K.indep hs).eq_of_sum_eq_sum_subtype
    (hw1.trans hu0_1.symm) (hwx.trans hu0_x.symm)
  rw [Convex.mem_intrinsicInterior_convexHull_finset_iff (K.indep hs)]
  refine ⟨fun v ↦ w' v.1, fun v ↦ ?_, ?_, ?_⟩
  · have hwpos : 0 < w v.1 := by
      rw [hw_eq v.1 v.2]
      simpa [u₀, v.2] using hu0 v
    have hψpos : 0 < ψ v.1 := hψ v.1 (K.down_closed hs (Finset.singleton_subset_iff.mpr v.2)
      (Finset.singleton_nonempty v.1))
    exact div_pos (mul_pos hwpos hψpos) hS_pos
  · rw [Finset.sum_coe_sort s w', hw'1]
  · rw [Finset.sum_coe_sort s (fun v ↦ w' v • v)]

omit [FiniteDimensional ℝ E] in
private lemma eq_of_same_ray_mem_frontier {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q)
    {c y₁ y₂ : E} (hc : c ∈ interior Q) (hy₁ : y₁ ∈ frontier Q) (hy₂ : y₂ ∈ frontier Q)
    (hdir : ‖y₁ - c‖⁻¹ • (y₁ - c) = ‖y₂ - c‖⁻¹ • (y₂ - c)) : y₁ = y₂ := by
  have hL := isStarBody_neg_vadd_of_compact_convex hQc hQv hc
  have hy₁_frL : y₁ - c ∈ frontier ((-c) +ᵥ Q) := mem_frontier_neg_vadd_iff.mp hy₁
  have hy₂_frL : y₂ - c ∈ frontier ((-c) +ᵥ Q) := mem_frontier_neg_vadd_iff.mp hy₂
  have hy₁_ne : y₁ - c ≠ 0 :=
    sub_ne_zero.mpr ((mem_frontier_iff_radialFun_neg_vadd_eq_one hQc hQv hc).mp hy₁).1
  have hy₂_ne : y₂ - c ≠ 0 :=
    sub_ne_zero.mpr ((mem_frontier_iff_radialFun_neg_vadd_eq_one hQc hQv hc).mp hy₂).1
  have hn₁ : ‖y₁ - c‖ = radialFun ((-c) +ᵥ Q) (‖y₁ - c‖⁻¹ • (y₁ - c)) := by
    have hr1 := (hL.mem_frontier_iff_radialFun_eq_one.mp hy₁_frL).2
    have := radialFun_smul_pos ((-c) +ᵥ Q) (inv_pos.mpr (norm_pos_iff.mpr hy₁_ne)) (y₁ - c)
    simpa [inv_inv, hr1] using this.symm
  have hn₂ : ‖y₂ - c‖ = radialFun ((-c) +ᵥ Q) (‖y₂ - c‖⁻¹ • (y₂ - c)) := by
    have hr1 := (hL.mem_frontier_iff_radialFun_eq_one.mp hy₂_frL).2
    have := radialFun_smul_pos ((-c) +ᵥ Q) (inv_pos.mpr (norm_pos_iff.mpr hy₂_ne)) (y₂ - c)
    simpa [inv_inv, hr1] using this.symm
  have hsub : y₁ - c = y₂ - c := by
    calc y₁ - c = ‖y₁ - c‖ • (‖y₁ - c‖⁻¹ • (y₁ - c)) := (norm_smul_unit_self hy₁_ne).symm
      _ = radialFun ((-c) +ᵥ Q) (‖y₁ - c‖⁻¹ • (y₁ - c)) • (‖y₁ - c‖⁻¹ • (y₁ - c)) := by
            nth_rw 1 [hn₁]
      _ = radialFun ((-c) +ᵥ Q) (‖y₂ - c‖⁻¹ • (y₂ - c)) • (‖y₂ - c‖⁻¹ • (y₂ - c)) := by
            rw [hdir]
      _ = ‖y₂ - c‖ • (‖y₂ - c‖⁻¹ • (y₂ - c)) := by nth_rw 1 [← hn₂]
      _ = y₂ - c := norm_smul_unit_self hy₂_ne
  calc y₁ = (y₁ - c) + c := (sub_add_cancel y₁ c).symm
    _ = (y₂ - c) + c := by rw [hsub]
    _ = y₂ := sub_add_cancel y₂ c

private lemma radialPushMap_ray_inj_aux {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (hKsp : K.space = frontier Q) {ψ : E → ℝ}
    (hψ : ∀ v ∈ K.vertices, 0 < ψ v) {x₁ x₂ : E} (hx₁ : x₁ ∈ K.space) (hx₂ : x₂ ∈ K.space)
    (hdir : ‖radialPushMap hKfin c ψ x₁ - c‖⁻¹ • (radialPushMap hKfin c ψ x₁ - c) =
      ‖radialPushMap hKfin c ψ x₂ - c‖⁻¹ • (radialPushMap hKfin c ψ x₂ - c)) :
    x₁ = x₂ := by
  classical
  obtain ⟨s₁, ⟨hs₁, hx₁s₁⟩, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hx₁
  obtain ⟨s₂, ⟨hs₂, hx₂s₂⟩, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hx₂
  obtain ⟨S₁, hS₁_pos, y₁, hy₁_mem, hy₁_eq, hy₁_int⟩ :=
    radialPushMap_ray_of_mem_simplex hKfin c hψ hs₁ (intrinsicInterior_subset hx₁s₁)
  obtain ⟨S₂, hS₂_pos, y₂, hy₂_mem, hy₂_eq, hy₂_int⟩ :=
    radialPushMap_ray_of_mem_simplex hKfin c hψ hs₂ (intrinsicInterior_subset hx₂s₂)
  have hy₁_fr : y₁ ∈ frontier Q := hKsp ▸ K.convexHull_subset_space hs₁ hy₁_mem
  have hy₂_fr : y₂ ∈ frontier Q := hKsp ▸ K.convexHull_subset_space hs₂ hy₂_mem
  have hu₁ : ‖radialPushMap hKfin c ψ x₁ - c‖⁻¹ • (radialPushMap hKfin c ψ x₁ - c) =
      ‖y₁ - c‖⁻¹ • (y₁ - c) := by
    rw [hy₁_eq, add_sub_cancel_left]
    exact inv_norm_smul_pos hS₁_pos
  have hu₂ : ‖radialPushMap hKfin c ψ x₂ - c‖⁻¹ • (radialPushMap hKfin c ψ x₂ - c) =
      ‖y₂ - c‖⁻¹ • (y₂ - c) := by
    rw [hy₂_eq, add_sub_cancel_left]
    exact inv_norm_smul_pos hS₂_pos
  have hy_eq : y₁ = y₂ :=
    eq_of_same_ray_mem_frontier hQc hQv hc hy₁_fr hy₂_fr (hu₁.symm.trans (hdir.trans hu₂))
  have hs_eq : s₁ = s₂ := Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior hs₁ hs₂
    (hy₁_int hx₁s₁) (hy_eq ▸ hy₂_int hx₂s₂)
  subst hs_eq
  obtain ⟨w₁, hw₁0, hw₁1, hwx₁⟩ := Finset.mem_convexHull'.mp (intrinsicInterior_subset hx₁s₁)
  obtain ⟨w₂, hw₂0, hw₂1, hwx₂⟩ := Finset.mem_convexHull'.mp (intrinsicInterior_subset hx₂s₂)
  have hx₁_ray := radialPushMap_eval_convexComb hKfin c ψ hs₁ hw₁1
    (hwx₁ ▸ intrinsicInterior_subset hx₁s₁)
  have hx₂_ray := radialPushMap_eval_convexComb hKfin c ψ hs₁ hw₂1
    (hwx₂ ▸ intrinsicInterior_subset hx₂s₂)
  rw [hwx₁] at hx₁_ray
  rw [hwx₂] at hx₂_ray
  set T₁ : ℝ := ∑ v ∈ s₁, w₁ v * ψ v
  set T₂ : ℝ := ∑ v ∈ s₁, w₂ v * ψ v
  have hT₁_pos : 0 < T₁ := by
    obtain ⟨v₀, hv₀, hwv₀⟩ := exists_pos_weight_of_sum_one hw₁1
    have hψv₀ := hψ v₀ (K.down_closed hs₁ (Finset.singleton_subset_iff.mpr hv₀)
      (Finset.singleton_nonempty v₀))
    refine lt_of_lt_of_le (mul_pos hwv₀ hψv₀) (Finset.single_le_sum (fun v hv ↦ mul_nonneg
      (hw₁0 v hv) (hψ v (K.down_closed hs₁ (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v))).le) hv₀)
  have hT₂_pos : 0 < T₂ := by
    obtain ⟨v₀, hv₀, hwv₀⟩ := exists_pos_weight_of_sum_one hw₂1
    have hψv₀ := hψ v₀ (K.down_closed hs₁ (Finset.singleton_subset_iff.mpr hv₀)
      (Finset.singleton_nonempty v₀))
    refine lt_of_lt_of_le (mul_pos hwv₀ hψv₀) (Finset.single_le_sum (fun v hv ↦ mul_nonneg
      (hw₂0 v hv) (hψ v (K.down_closed hs₁ (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v))).le) hv₀)
  let z₁ : E := ∑ v ∈ s₁, ((w₁ v * ψ v) / T₁) • v
  let z₂ : E := ∑ v ∈ s₁, ((w₂ v * ψ v) / T₂) • v
  have hz₁_sum : ∑ v ∈ s₁, (w₁ v * ψ v) / T₁ = 1 := by
    rw [← Finset.sum_div, div_self hT₁_pos.ne']
  have hz₂_sum : ∑ v ∈ s₁, (w₂ v * ψ v) / T₂ = 1 := by
    rw [← Finset.sum_div, div_self hT₂_pos.ne']
  have hz₁_eq : radialPushMap hKfin c ψ x₁ = c + T₁ • (z₁ - c) := by
    rw [hx₁_ray]; congr 1
    rw [smul_sub, Finset.smul_sum]
    have hz1' : ∑ v ∈ s₁, T₁ • (((w₁ v * ψ v) / T₁) • v) = ∑ v ∈ s₁, (w₁ v * ψ v) • v :=
      Finset.sum_congr rfl fun v _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hT₁_pos.ne']
    have hSc₁ : T₁ • c = ∑ v ∈ s₁, (w₁ v * ψ v) • c := by rw [← Finset.sum_smul]
    rw [hz1', hSc₁, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_sub]
  have hz₂_eq : radialPushMap hKfin c ψ x₂ = c + T₂ • (z₂ - c) := by
    rw [hx₂_ray]; congr 1
    rw [smul_sub, Finset.smul_sum]
    have hz2' : ∑ v ∈ s₁, T₂ • (((w₂ v * ψ v) / T₂) • v) = ∑ v ∈ s₁, (w₂ v * ψ v) • v :=
      Finset.sum_congr rfl fun v _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hT₂_pos.ne']
    have hSc₂ : T₂ • c = ∑ v ∈ s₁, (w₂ v * ψ v) • c := by rw [← Finset.sum_smul]
    rw [hz2', hSc₂, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_sub]
  have hz₁_mem : z₁ ∈ frontier Q := hKsp ▸ K.convexHull_subset_space hs₁
    (Finset.mem_convexHull'.mpr ⟨fun v ↦ (w₁ v * ψ v) / T₁, fun v hv ↦ div_nonneg
      (mul_nonneg (hw₁0 v hv) (hψ v (K.down_closed hs₁ (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v))).le) hT₁_pos.le, hz₁_sum, rfl⟩)
  have hz₂_mem : z₂ ∈ frontier Q := hKsp ▸ K.convexHull_subset_space hs₁
    (Finset.mem_convexHull'.mpr ⟨fun v ↦ (w₂ v * ψ v) / T₂, fun v hv ↦ div_nonneg
      (mul_nonneg (hw₂0 v hv) (hψ v (K.down_closed hs₁ (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v))).le) hT₂_pos.le, hz₂_sum, rfl⟩)
  have hz_dir : ‖z₁ - c‖⁻¹ • (z₁ - c) = ‖z₂ - c‖⁻¹ • (z₂ - c) := by
    have h1 : ‖radialPushMap hKfin c ψ x₁ - c‖⁻¹ • (radialPushMap hKfin c ψ x₁ - c) =
        ‖z₁ - c‖⁻¹ • (z₁ - c) := by
      rw [hz₁_eq, add_sub_cancel_left]; exact inv_norm_smul_pos hT₁_pos
    have h2 : ‖radialPushMap hKfin c ψ x₂ - c‖⁻¹ • (radialPushMap hKfin c ψ x₂ - c) =
        ‖z₂ - c‖⁻¹ • (z₂ - c) := by
      rw [hz₂_eq, add_sub_cancel_left]; exact inv_norm_smul_pos hT₂_pos
    exact h1.symm.trans (hdir.trans h2)
  have hz_eq : z₁ = z₂ := eq_of_same_ray_mem_frontier hQc hQv hc hz₁_mem hz₂_mem hz_dir
  have hwt_eq : ∀ v ∈ s₁, (w₁ v * ψ v) / T₁ = (w₂ v * ψ v) / T₂ :=
    (K.indep hs₁).eq_of_sum_eq_sum_subtype (hz₁_sum.trans hz₂_sum.symm) hz_eq
  have hdiv_eq : ∀ v ∈ s₁, w₁ v / T₁ = w₂ v / T₂ := fun v hv ↦ by
    have hψv : ψ v ≠ 0 := (hψ v (K.down_closed hs₁ (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))).ne'
    have he := hwt_eq v hv
    rw [mul_div_right_comm, mul_div_right_comm] at he
    exact mul_right_cancel₀ hψv he
  have hT_inv : T₁⁻¹ = T₂⁻¹ := by
    calc T₁⁻¹ = (∑ v ∈ s₁, w₁ v) / T₁ := by rw [hw₁1, one_div]
      _ = ∑ v ∈ s₁, w₁ v / T₁ := Finset.sum_div _ _ _
      _ = ∑ v ∈ s₁, w₂ v / T₂ := Finset.sum_congr rfl hdiv_eq
      _ = (∑ v ∈ s₁, w₂ v) / T₂ := (Finset.sum_div _ _ _).symm
      _ = T₂⁻¹ := by rw [hw₂1, one_div]
  have hT_eq : T₁ = T₂ := inv_injective hT_inv
  have hw_final : ∀ v ∈ s₁, w₁ v = w₂ v := fun v hv ↦ by
    have h := hdiv_eq v hv
    rw [hT_eq] at h
    exact (div_left_inj₀ hT₂_pos.ne').mp h
  calc x₁ = ∑ v ∈ s₁, w₁ v • v := hwx₁.symm
    _ = ∑ v ∈ s₁, w₂ v • v := Finset.sum_congr rfl fun v hv ↦ by rw [hw_final v hv]
    _ = x₂ := hwx₂

/-- The radial pushout map `radialPushMap hKfin c ψ` is injective on `K.space`. -/
theorem injOn_radialPushMap {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v) :
    InjOn (radialPushMap hKfin c ψ) K.space := fun _ hx₁ _ hx₂ hfx ↦
  radialPushMap_ray_inj_aux hKfin hQc hQv hc hKsp hψ hx₁ hx₂ (by rw [hfx])

/-- For `x ∈ K.space`, `radialPushMap hKfin c ψ x ≠ c`. -/
theorem radialPushMap_ne_of_mem_space {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v)
    {x : E} (hx : x ∈ K.space) : radialPushMap hKfin c ψ x ≠ c := by
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨S, hS_pos, y, hy_mem, hy_eq, -⟩ := radialPushMap_ray_of_mem_simplex hKfin c hψ hs hxs
  have hy_fr : y ∈ frontier Q := hKsp ▸ K.convexHull_subset_space hs hy_mem
  have hy_ne : y - c ≠ 0 :=
    sub_ne_zero.mpr ((mem_frontier_iff_radialFun_neg_vadd_eq_one hQc hQv hc).mp hy_fr).1
  rw [hy_eq]
  exact fun h ↦ smul_ne_zero hS_pos.ne' hy_ne (add_eq_left.mp h)

/-- Image simplicial complex `K.map (radialPushMap hKfin c ψ) ...`. -/
noncomputable def radialPushComplex {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v) :
    Geometry.SimplicialComplex ℝ E :=
  K.map (radialPushMap hKfin c ψ) (injOn_radialPushMap hKfin hQc hQv hc hKsp hψ)
    fun _ hs ↦ let ⟨A, _, hAf⟩ := radialPushMap_affine_on_face hKfin c ψ hs; ⟨A.toAffineMap, hAf⟩

/-- Face characterization of `Convex.radialPushComplex`. -/
@[simp]
theorem mem_radialPushComplex_faces {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v)
    {t : Finset E} :
    t ∈ (radialPushComplex hKfin hQc hQv hc hKsp hψ).faces ↔
      ∃ s ∈ K.faces, radialPushMap hKfin c ψ '' (s : Set E) = t :=
  Geometry.SimplicialComplex.mem_map_faces

/-- `radialPushComplex` has finitely many faces. -/
theorem finite_faces_radialPushComplex {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (hKsp : K.space = frontier Q) {ψ : E → ℝ}
    (hψ : ∀ v ∈ K.vertices, 0 < ψ v) :
    (radialPushComplex hKfin hQc hQv hc hKsp hψ).faces.Finite :=
  Geometry.SimplicialComplex.finite_faces_map hKfin

/-- The underlying space of `radialPushComplex` is `radialPushMap '' K.space`. -/
@[simp]
theorem space_radialPushComplex {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v) :
    (radialPushComplex hKfin hQc hQv hc hKsp hψ).space =
      radialPushMap hKfin c ψ '' K.space :=
  Geometry.SimplicialComplex.space_map

/-- The vertex set of `radialPushComplex` is `radialPushMap '' K.vertices`. -/
@[simp]
theorem vertices_radialPushComplex {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v) :
    (radialPushComplex hKfin hQc hQv hc hKsp hψ).vertices =
      radialPushMap hKfin c ψ '' K.vertices :=
  Geometry.SimplicialComplex.vertices_map

/-- Purity (every face extends to a `k`-element face) is preserved by `radialPushComplex`. -/
theorem pure_card_radialPushComplex {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v) {k : ℕ}
    (hcof : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = k) :
    ∀ t ∈ (radialPushComplex hKfin hQc hQv hc hKsp hψ).faces,
      ∃ σ ∈ (radialPushComplex hKfin hQc hQv hc hKsp hψ).faces, t ⊆ σ ∧ σ.card = k := by
  classical
  intro t ht
  obtain ⟨s, hs, hst⟩ := (mem_radialPushComplex_faces hKfin hQc hQv hc hKsp hψ).mp ht
  obtain ⟨σ, hσ, hsσ, hσk⟩ := hcof s hs
  refine ⟨σ.image (radialPushMap hKfin c ψ),
    (mem_radialPushComplex_faces hKfin hQc hQv hc hKsp hψ).mpr ⟨σ, hσ, by simp⟩, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ (t : Set E) := hy
    rw [← hst] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    exact Finset.mem_image_of_mem _ (hsσ hx)
  · rw [Finset.card_image_of_injOn
      ((injOn_radialPushMap hKfin hQc hQv hc hKsp hψ).mono (K.subset_space hσ))]
    exact hσk

end RadialPushMap

/-! ### 3. Induced star bodies, radial-radius formula, and strict Haar volume decrease -/

section RadialPushBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma compact_space_of_finite_faces {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) : IsCompact K.space := by
  rw [show K.space = ⋃ s ∈ hKfin.toFinset, convexHull ℝ (s : Set E) by
    ext x
    simp [Geometry.SimplicialComplex.mem_space_iff]]
  exact hKfin.toFinset.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ

private lemma radialPushMap_preimage_ray {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) (c : E) {Q : Set E} {ψ : E → ℝ}
    (hψ : ∀ v ∈ K.vertices, 0 < ψ v) {s : Finset E} (hs : s ∈ K.faces)
    {u : sphere (0 : E) 1} {w : E → ℝ} (hw0 : ∀ v ∈ s, 0 ≤ w v) (hw1 : ∑ v ∈ s, w v = 1)
    (hy_eq : ∑ v ∈ s, w v • v = c + radialFun ((-c) +ᵥ Q) u.1 • u.1) :
    let T : ℝ := ∑ v ∈ s, w v / ψ v
    let x : E := ∑ v ∈ s, ((w v / ψ v) / T) • v
    0 < T ∧ x ∈ convexHull ℝ (s : Set E) ∧
      radialPushMap hKfin c ψ x = c + (T⁻¹ * radialFun ((-c) +ᵥ Q) u.1) • u.1 := by
  classical
  intro T x
  have hψ_pos : ∀ v ∈ s, 0 < ψ v := fun v hv ↦
    hψ v (K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
  have hT_pos : 0 < T := by
    obtain ⟨v₀, hv₀, hwv₀⟩ := exists_pos_weight_of_sum_one hw1
    exact lt_of_lt_of_le (div_pos hwv₀ (hψ_pos v₀ hv₀))
      (Finset.single_le_sum (fun v hv ↦ div_nonneg (hw0 v hv) (hψ_pos v hv).le) hv₀)
  have hx0 : ∀ v ∈ s, 0 ≤ (w v / ψ v) / T :=
    fun v hv ↦ div_nonneg (div_nonneg (hw0 v hv) (hψ_pos v hv).le) hT_pos.le
  have hx1 : ∑ v ∈ s, (w v / ψ v) / T = 1 := by
    dsimp [T]
    rw [← Finset.sum_div, div_self hT_pos.ne']
  have hx_mem : x ∈ convexHull ℝ (s : Set E) := Finset.mem_convexHull'.mpr ⟨_, hx0, hx1, rfl⟩
  refine ⟨hT_pos, hx_mem, ?_⟩
  rw [radialPushMap_eval_convexComb hKfin c ψ hs hx1 hx_mem]
  have hcoef : ∀ v ∈ s, ((w v / ψ v) / T) * ψ v = T⁻¹ * w v := fun v hv ↦ by
    have hne := (hψ_pos v hv).ne'
    field_simp [hne, hT_pos.ne']
  have hsum_v : ∑ v ∈ s, (((w v / ψ v) / T) * ψ v) • (v - c) =
      T⁻¹ • ∑ v ∈ s, w v • (v - c) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hcoef v hv, smul_smul]
  have hdiff : ∑ v ∈ s, w v • (v - c) = radialFun ((-c) +ᵥ Q) u.1 • u.1 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hy_eq,
      add_sub_cancel_left]
  rw [hsum_v, hdiff, smul_smul]

omit [FiniteDimensional ℝ E] in
private lemma ray_mem_frontier {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (u : sphere (0 : E) 1) :
    c + radialFun ((-c) +ᵥ Q) u.1 • u.1 ∈ frontier Q := by
  have hL := isStarBody_neg_vadd_of_compact_convex hQc hQv hc
  have hu_ne : u.1 ≠ 0 := fun h0 ↦ by
    have := mem_sphere_zero_iff_norm.mp u.2; simp [h0] at this
  have hrad_pos : 0 < radialFun ((-c) +ᵥ Q) u.1 := hL.radialFun_pos hu_ne
  rw [mem_frontier_iff_radialFun_neg_vadd_eq_one hQc hQv hc, add_sub_cancel_left]
  refine ⟨fun h ↦ smul_ne_zero hrad_pos.ne' hu_ne (add_eq_left.mp h), ?_⟩
  rw [radialFun_smul_pos _ hrad_pos]
  exact inv_mul_cancel₀ hrad_pos.ne'

/-- Explicit homeomorphism from the pushed surface `radialPushMap hKfin c ψ '' K.space` onto
`Metric.sphere (0 : E) 1`, given by unit radial projection `y ↦ ‖y - c‖⁻¹ • (y - c)`. -/
noncomputable def radialPushDirectionEquiv {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (hKsp : K.space = frontier Q) {ψ : E → ℝ}
    (hψ : ∀ v ∈ K.vertices, 0 < ψ v) :
    (radialPushMap hKfin c ψ '' K.space) ≃ₜ sphere (0 : E) 1 := by
  let f : (radialPushMap hKfin c ψ '' K.space) → sphere (0 : E) 1 := fun y ↦
    ⟨‖(y : E) - c‖⁻¹ • ((y : E) - c), by
      obtain ⟨x, hx, hxy⟩ := y.2
      have hne : (y : E) - c ≠ 0 :=
        sub_ne_zero.mpr (hxy ▸ radialPushMap_ne_of_mem_space hKfin hQc hQv hc hKsp hψ hx)
      exact mem_sphere_zero_iff_norm.mpr (norm_unit_smul' hne)⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have hsub : Continuous (fun y : (radialPushMap hKfin c ψ '' K.space) ↦ (y : E) - c) :=
      continuous_subtype_val.sub continuous_const
    have hne : ∀ y : (radialPushMap hKfin c ψ '' K.space), ‖(y : E) - c‖ ≠ 0 := fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := y.2
      exact norm_ne_zero_iff.mpr
        (sub_ne_zero.mpr (hxy ▸ radialPushMap_ne_of_mem_space hKfin hQc hQv hc hKsp hψ hx))
    exact ((continuous_norm.comp hsub).inv₀ hne).smul hsub
  have hf_inj : Function.Injective f := by
    rintro ⟨_, x₁, hx₁, rfl⟩ ⟨_, x₂, hx₂, rfl⟩ hfeq
    have hdir := congrArg Subtype.val hfeq
    exact Subtype.ext (congrArg (radialPushMap hKfin c ψ)
      (radialPushMap_ray_inj_aux hKfin hQc hQv hc hKsp hψ hx₁ hx₂ hdir))
  have hf_surj : Function.Surjective f := by
    intro u
    have hL := isStarBody_neg_vadd_of_compact_convex hQc hQv hc
    let y₀ : E := c + radialFun ((-c) +ᵥ Q) u.1 • u.1
    have hu_ne : u.1 ≠ 0 := fun h0 ↦ by
      have := mem_sphere_zero_iff_norm.mp u.2
      simp [h0] at this
    have hrad_pos : 0 < radialFun ((-c) +ᵥ Q) u.1 := hL.radialFun_pos hu_ne
    have hy₀K : y₀ ∈ K.space := hKsp ▸ ray_mem_frontier hQc hQv hc u
    obtain ⟨s, hs, hy₀s⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy₀K
    obtain ⟨w, hw0, hw1, hwy₀⟩ := Finset.mem_convexHull'.mp hy₀s
    obtain ⟨hT_pos, hx_mem, hx_eq⟩ := radialPushMap_preimage_ray hKfin c hψ hs hw0 hw1 hwy₀
    set T := ∑ v ∈ s, w v / ψ v
    set x := ∑ v ∈ s, ((w v / ψ v) / T) • v
    have hxK : x ∈ K.space := K.convexHull_subset_space hs hx_mem
    refine ⟨⟨radialPushMap hKfin c ψ x, x, hxK, rfl⟩, Subtype.ext ?_⟩
    dsimp [f]
    rw [hx_eq, add_sub_cancel_left, inv_norm_smul_pos (mul_pos (inv_pos.mpr hT_pos) hrad_pos)]
    simp [mem_sphere_zero_iff_norm.mp u.2]
  have instCompact : CompactSpace (radialPushMap hKfin c ψ '' K.space) :=
    isCompact_iff_compactSpace.mp
      ((compact_space_of_finite_faces hKfin).image_of_continuousOn
        (continuousOn_radialPushMap hKfin c ψ))
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

/-- Evaluation formula for `Convex.radialPushDirectionEquiv`. -/
@[simp, grind =]
theorem coe_radialPushDirectionEquiv_apply {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (hKsp : K.space = frontier Q) {ψ : E → ℝ}
    (hψ : ∀ v ∈ K.vertices, 0 < ψ v) (y : radialPushMap hKfin c ψ '' K.space) :
    (radialPushDirectionEquiv hKfin hQc hQv hc hKsp hψ y : E) =
      ‖(y : E) - c‖⁻¹ • ((y : E) - c) := by
  rfl

/-- Continuous positive radial distance function on `sphere (0 : E) 1` induced by
`radialPushMap hKfin c ψ`. -/
noncomputable def radialPushSphereFun {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (hKsp : K.space = frontier Q) {ψ : E → ℝ}
    (hψ : ∀ v ∈ K.vertices, 0 < ψ v) (u : sphere (0 : E) 1) : ℝ :=
  ‖((radialPushDirectionEquiv hKfin hQc hQv hc hKsp hψ).symm u : E) - c‖

/-- `radialPushSphereFun` is strictly positive on every unit direction `u : sphere (0 : E) 1`. -/
theorem radialPushSphereFun_pos {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v)
    (u : sphere (0 : E) 1) :
    0 < radialPushSphereFun hKfin hQc hQv hc hKsp hψ u := by
  obtain ⟨x, hx, hxy⟩ := ((radialPushDirectionEquiv hKfin hQc hQv hc hKsp hψ).symm u).2
  exact norm_pos_iff.mpr
    (sub_ne_zero.mpr (hxy ▸ radialPushMap_ne_of_mem_space hKfin hQc hQv hc hKsp hψ hx))

/-- `radialPushSphereFun` is continuous on `Metric.sphere (0 : E) 1`. -/
theorem continuous_radialPushSphereFun {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v) :
    Continuous (radialPushSphereFun hKfin hQc hQv hc hKsp hψ) :=
  ((continuous_subtype_val.comp
    (radialPushDirectionEquiv hKfin hQc hQv hc hKsp hψ).symm.continuous).sub
      continuous_const).norm

/-- **Exact barycentric formula** for `radialPushSphereFun`: if the boundary point
`c + radialFun ((-c) +ᵥ Q) u.1 • u.1` lies in `convexHull ℝ (s : Set E)` (`s ∈ K.faces`) with
barycentric weights `w`, then `radialPushSphereFun u = (∑ v ∈ s, w v / ψ v)⁻¹ * radialFun _ u.1`. -/
theorem radialPushSphereFun_eq {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v)
    {u : sphere (0 : E) 1} {s : Finset E} (hs : s ∈ K.faces) {w : E → ℝ}
    (hw0 : ∀ v ∈ s, 0 ≤ w v) (hw1 : ∑ v ∈ s, w v = 1)
    (hy_eq : ∑ v ∈ s, w v • v = c + radialFun ((-c) +ᵥ Q) u.1 • u.1) :
    radialPushSphereFun hKfin hQc hQv hc hKsp hψ u =
      (∑ v ∈ s, w v / ψ v)⁻¹ * radialFun ((-c) +ᵥ Q) u.1 := by
  have hL := isStarBody_neg_vadd_of_compact_convex hQc hQv hc
  have hu_ne : u.1 ≠ 0 := fun h0 ↦ by
    have := mem_sphere_zero_iff_norm.mp u.2; simp [h0] at this
  have hrad_pos : 0 < radialFun ((-c) +ᵥ Q) u.1 := hL.radialFun_pos hu_ne
  obtain ⟨hT_pos, hx_mem, hx_eq⟩ := radialPushMap_preimage_ray hKfin c hψ hs hw0 hw1 hy_eq
  set T : ℝ := ∑ v ∈ s, w v / ψ v
  set x : E := ∑ v ∈ s, ((w v / ψ v) / T) • v
  have hxK : x ∈ K.space := K.convexHull_subset_space hs hx_mem
  let y : radialPushMap hKfin c ψ '' K.space := ⟨radialPushMap hKfin c ψ x, x, hxK, rfl⟩
  have hy_eq_u : radialPushDirectionEquiv hKfin hQc hQv hc hKsp hψ y = u := by
    apply Subtype.ext
    rw [coe_radialPushDirectionEquiv_apply, show (y : E) = radialPushMap hKfin c ψ x from rfl,
      hx_eq, add_sub_cancel_left, inv_norm_smul_pos (mul_pos (inv_pos.mpr hT_pos) hrad_pos)]
    simp [mem_sphere_zero_iff_norm.mp u.2]
  have hsymm : (radialPushDirectionEquiv hKfin hQc hQv hc hKsp hψ).symm u = y := by
    rw [← hy_eq_u, Homeomorph.symm_apply_apply]
  dsimp [radialPushSphereFun]
  rw [hsymm, show (y : E) = radialPushMap hKfin c ψ x from rfl, hx_eq, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg (mul_pos (inv_pos.mpr hT_pos) hrad_pos).le,
    mem_sphere_zero_iff_norm.mp u.2, mul_one]

/-- Vertex specialization of `radialPushSphereFun_eq`: at any vertex `v₀ ∈ K.vertices`, the
radial distance in direction `‖v₀ - c‖⁻¹ • (v₀ - c)` is `ψ v₀ * ‖v₀ - c‖`. -/
theorem radialPushSphereFun_vertex {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v)
    {v₀ : E} (hv₀ : v₀ ∈ K.vertices) :
    let hv_ne : v₀ - c ≠ 0 :=
      sub_ne_zero.mpr ((mem_frontier_iff_radialFun_neg_vadd_eq_one hQc hQv hc).mp
        (hKsp ▸ K.subset_space hv₀ (Finset.mem_coe.mpr (Finset.mem_singleton_self v₀)))).1
    let u₀ : sphere (0 : E) 1 :=
      ⟨‖v₀ - c‖⁻¹ • (v₀ - c), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)])⟩
    radialPushSphereFun hKfin hQc hQv hc hKsp hψ u₀ = ψ v₀ * ‖v₀ - c‖ := by
  intro hv_ne u₀
  have hv₀_fr : v₀ ∈ frontier Q :=
    hKsp ▸ K.subset_space hv₀ (Finset.mem_coe.mpr (Finset.mem_singleton_self v₀))
  have hrad1 := ((mem_frontier_iff_radialFun_neg_vadd_eq_one hQc hQv hc).mp hv₀_fr).2
  have hrad_u₀ : radialFun ((-c) +ᵥ Q) u₀.1 = ‖v₀ - c‖ := by
    have := radialFun_smul_pos ((-c) +ᵥ Q) (inv_pos.mpr (norm_pos_iff.mpr hv_ne)) (v₀ - c)
    simpa [u₀, inv_inv, hrad1] using this
  have hy_eq : ∑ v ∈ ({v₀} : Finset E), (fun _ ↦ (1 : ℝ)) v • v =
      c + radialFun ((-c) +ᵥ Q) u₀.1 • u₀.1 := by
    rw [Finset.sum_singleton, one_smul, hrad_u₀, show u₀.1 = ‖v₀ - c‖⁻¹ • (v₀ - c) from rfl,
      norm_smul_unit_self hv_ne, add_sub_cancel]
  have hform := radialPushSphereFun_eq hKfin hQc hQv hc hKsp hψ hv₀
    (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (by simp) hy_eq
  simpa [hrad_u₀, inv_inv, one_div] using hform

/-- The compact star-shaped body bounded by the pushed surface `radialPushMap hKfin c ψ '' K.space`,
defined by translating `starSetOfSphereFun (radialPushSphereFun ...)` to center `c`. -/
noncomputable def radialPushBody {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v) : Set E :=
  c +ᵥ starSetOfSphereFun (radialPushSphereFun hKfin hQc hQv hc hKsp hψ)

/-- The `-c` translate of `radialPushBody` is a star body (`Convex.IsStarBody`). -/
theorem isStarBody_neg_vadd_radialPushBody {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (hKsp : K.space = frontier Q) {ψ : E → ℝ}
    (hψ : ∀ v ∈ K.vertices, 0 < ψ v) :
    IsStarBody ((-c) +ᵥ radialPushBody hKfin hQc hQv hc hKsp hψ) := by
  have heq : (-c) +ᵥ radialPushBody hKfin hQc hQv hc hKsp hψ =
      starSetOfSphereFun (radialPushSphereFun hKfin hQc hQv hc hKsp hψ) := by
    simp [radialPushBody, vadd_vadd]
  rw [heq]
  exact isStarBody_starSetOfSphereFun
    (continuous_radialPushSphereFun hKfin hQc hQv hc hKsp hψ)
    (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ)

/-- `radialPushBody` is compact. -/
theorem isCompact_radialPushBody {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v) :
    IsCompact (radialPushBody hKfin hQc hQv hc hKsp hψ) := by
  have hstar := isStarBody_starSetOfSphereFun
    (continuous_radialPushSphereFun hKfin hQc hQv hc hKsp hψ)
    (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ)
  exact hstar.isCompact.vadd c

/-- `radialPushBody` is closed. -/
theorem isClosed_radialPushBody {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v) :
    IsClosed (radialPushBody hKfin hQc hQv hc hKsp hψ) :=
  (isCompact_radialPushBody hKfin hQc hQv hc hKsp hψ).isClosed

/-- Membership criterion for `radialPushBody` away from the center `c`. -/
theorem mem_radialPushBody_iff_norm_le {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v)
    {x : E} (hxc : x ≠ c) :
    x ∈ radialPushBody hKfin hQc hQv hc hKsp hψ ↔
      ‖x - c‖ ≤ radialPushSphereFun hKfin hQc hQv hc hKsp hψ
        ⟨‖x - c‖⁻¹ • (x - c), mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxc))])⟩ := by
  have hstar := isStarBody_starSetOfSphereFun
    (continuous_radialPushSphereFun hKfin hQc hQv hc hKsp hψ)
    (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ)
  have hnonneg : ∀ u, 0 ≤ radialPushSphereFun hKfin hQc hQv hc hKsp hψ u :=
    fun u ↦ (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ u).le
  have hvadd : x ∈ radialPushBody hKfin hQc hQv hc hKsp hψ ↔
      x - c ∈ starSetOfSphereFun (radialPushSphereFun hKfin hQc hQv hc hKsp hψ) := by
    simp [radialPushBody, mem_vadd_set_iff_neg_vadd_mem, sub_eq_neg_add]
  let u : sphere (0 : E) 1 := ⟨‖x - c‖⁻¹ • (x - c), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxc))])⟩
  rw [hvadd, mem_iff_norm_le_radialFun hstar.isCompact hstar.starConvex (sub_ne_zero.mpr hxc)]
  change ‖x - c‖ ≤ radialFun (starSetOfSphereFun (radialPushSphereFun hKfin hQc hQv hc hKsp hψ))
      u.1 ↔ ‖x - c‖ ≤ radialPushSphereFun hKfin hQc hQv hc hKsp hψ u
  rw [radialFun_starSetOfSphereFun hnonneg]

/-- The topological frontier of `radialPushBody` equals the pushed surface
`radialPushMap hKfin c ψ '' K.space`. -/
theorem frontier_radialPushBody {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ : E → ℝ} (hψ : ∀ v ∈ K.vertices, 0 < ψ v) :
    frontier (radialPushBody hKfin hQc hQv hc hKsp hψ) = radialPushMap hKfin c ψ '' K.space := by
  let S := starSetOfSphereFun (radialPushSphereFun hKfin hQc hQv hc hKsp hψ)
  have hstar : IsStarBody S := isStarBody_starSetOfSphereFun
    (continuous_radialPushSphereFun hKfin hQc hQv hc hKsp hψ)
    (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ)
  have hnonneg : ∀ u, 0 ≤ radialPushSphereFun hKfin hQc hQv hc hKsp hψ u :=
    fun u ↦ (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ u).le
  have hbody : radialPushBody hKfin hQc hQv hc hKsp hψ = Homeomorph.addLeft c '' S := by
    ext z
    simp only [radialPushBody, S, mem_vadd_set, vadd_eq_add, mem_image, Homeomorph.coe_addLeft]
  have hfr_vadd : frontier (radialPushBody hKfin hQc hQv hc hKsp hψ) =
      Homeomorph.addLeft c '' frontier S := by
    rw [hbody, (Homeomorph.addLeft c).image_frontier]
  rw [hfr_vadd]
  ext z
  simp only [mem_image, Homeomorph.coe_addLeft]
  constructor
  · rintro ⟨w, hw, rfl⟩
    let u := hstar.frontierHomeomorphUnitSphere.symm ⟨w, hw⟩
    have hw_eq : w = radialPushSphereFun hKfin hQc hQv hc hKsp hψ u • u.1 := by
      have h1 := congrArg Subtype.val (hstar.frontierHomeomorphUnitSphere.apply_symm_apply ⟨w, hw⟩)
      rw [IsStarBody.coe_frontierHomeomorphUnitSphere_apply] at h1
      have hu_ne : u.1 ≠ 0 := fun h0 ↦ by
        have := mem_sphere_zero_iff_norm.mp u.2; simp [h0] at this
      rw [radialScaleFromBall_of_ne_zero _ hu_ne, mem_sphere_zero_iff_norm.mp u.2, inv_one,
        one_smul, radialFun_starSetOfSphereFun hnonneg] at h1
      exact h1.symm
    let y := (radialPushDirectionEquiv hKfin hQc hQv hc hKsp hψ).symm u
    have hdir_y : ‖(y : E) - c‖⁻¹ • ((y : E) - c) = u.1 := by
      have h := congrArg Subtype.val
        ((radialPushDirectionEquiv hKfin hQc hQv hc hKsp hψ).apply_symm_apply u)
      dsimp only [y] at h ⊢
      rwa [coe_radialPushDirectionEquiv_apply] at h
    have hy_eq : (y : E) - c = radialPushSphereFun hKfin hQc hQv hc hKsp hψ u • u.1 := by
      have hy_ne : (y : E) - c ≠ 0 := by
        obtain ⟨x, hx, hxy⟩ := y.2
        exact sub_ne_zero.mpr (hxy ▸ radialPushMap_ne_of_mem_space hKfin hQc hQv hc hKsp hψ hx)
      calc (y : E) - c = ‖(y : E) - c‖ • (‖(y : E) - c‖⁻¹ • ((y : E) - c)) :=
            (norm_smul_unit_self hy_ne).symm
        _ = radialPushSphereFun hKfin hQc hQv hc hKsp hψ u • u.1 := by
              rw [hdir_y]; rfl
    have hcy : c + w = (y : E) := by rw [hw_eq, ← hy_eq]; abel
    rw [hcy]
    exact y.2
  · intro hz
    let y : radialPushMap hKfin c ψ '' K.space := ⟨z, hz⟩
    let u := radialPushDirectionEquiv hKfin hQc hQv hc hKsp hψ y
    have hdir_y : ‖z - c‖⁻¹ • (z - c) = u.1 := by
      dsimp [u, y]
      rw [coe_radialPushDirectionEquiv_apply]
    have hy_ne : z - c ≠ 0 := by
      obtain ⟨x, hx, hxy⟩ := hz
      exact sub_ne_zero.mpr (hxy ▸ radialPushMap_ne_of_mem_space hKfin hQc hQv hc hKsp hψ hx)
    have hsymm_u : (radialPushDirectionEquiv hKfin hQc hQv hc hKsp hψ).symm u = y :=
      (radialPushDirectionEquiv hKfin hQc hQv hc hKsp hψ).symm_apply_apply y
    have hrad_u : radialPushSphereFun hKfin hQc hQv hc hKsp hψ u = ‖z - c‖ := by
      dsimp [radialPushSphereFun]
      rw [hsymm_u]
    have hw_fr : z - c ∈ frontier S := by
      have hu_ne : u.1 ≠ 0 := fun h0 ↦ by
        have := mem_sphere_zero_iff_norm.mp u.2; simp [h0] at this
      have hsc : z - c = radialScaleFromBall S u.1 := by
        rw [radialScaleFromBall_of_ne_zero _ hu_ne, mem_sphere_zero_iff_norm.mp u.2, inv_one,
          one_smul, radialFun_starSetOfSphereFun hnonneg, hrad_u, ← hdir_y]
        exact (norm_smul_unit_self hy_ne).symm
      rw [hsc, hstar.radialScaleFromBall_mem_frontier_iff (sphere_subset_closedBall u.2)]
      exact mem_sphere_zero_iff_norm.mp u.2
    exact ⟨z - c, hw_fr, by abel⟩

/-- When `ψ ≡ 1` on `K.vertices`, `radialPushBody` recovers the original convex body `Q`. -/
theorem radialPushBody_eq_self_of_ones {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (hKsp : K.space = frontier Q) {ψ : E → ℝ}
    (hψ : ∀ v ∈ K.vertices, 0 < ψ v) (hones : ∀ v ∈ K.vertices, ψ v = 1) :
    radialPushBody hKfin hQc hQv hc hKsp hψ = Q := by
  have hL := isStarBody_neg_vadd_of_compact_convex hQc hQv hc
  have hstar := isStarBody_neg_vadd_radialPushBody hKfin hQc hQv hc hKsp hψ
  have hnonneg : ∀ u, 0 ≤ radialPushSphereFun hKfin hQc hQv hc hKsp hψ u :=
    fun u ↦ (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ u).le
  have hrad_eq : ∀ u : sphere (0 : E) 1,
      radialFun ((-c) +ᵥ radialPushBody hKfin hQc hQv hc hKsp hψ) u.1 =
        radialFun ((-c) +ᵥ Q) u.1 := by
    intro u
    have heq_s : ((-c) +ᵥ radialPushBody hKfin hQc hQv hc hKsp hψ) =
        starSetOfSphereFun (radialPushSphereFun hKfin hQc hQv hc hKsp hψ) := by
      simp [radialPushBody, vadd_vadd]
    rw [heq_s, radialFun_starSetOfSphereFun hnonneg u]
    obtain ⟨s, hs, hys⟩ :=
      Geometry.SimplicialComplex.mem_space_iff.mp (hKsp ▸ ray_mem_frontier hQc hQv hc u)
    obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.mp hys
    rw [radialPushSphereFun_eq hKfin hQc hQv hc hKsp hψ hs hw0 hw1 hwy]
    have hsum1 : ∑ v ∈ s, w v / ψ v = 1 := by
      calc ∑ v ∈ s, w v / ψ v = ∑ v ∈ s, w v := Finset.sum_congr rfl fun v hv ↦ by
            rw [hones v (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
              (Finset.singleton_nonempty v)), div_one]
        _ = 1 := hw1
    rw [hsum1, inv_one, one_mul]
  have hvadd_eq := hstar.eq_of_radialFun_eq hL hrad_eq
  calc radialPushBody hKfin hQc hQv hc hKsp hψ
      = c +ᵥ ((-c) +ᵥ radialPushBody hKfin hQc hQv hc hKsp hψ) := by simp [vadd_vadd]
    _ = c +ᵥ ((-c) +ᵥ Q) := by rw [hvadd_eq]
    _ = Q := by simp [vadd_vadd]

/-- Pointwise decrease of vertex weights implies inclusion of the induced star bodies:
if `ψ₂ v ≤ ψ₁ v` on `K.vertices`, then `radialPushBody ... ψ₂ ⊆ radialPushBody ... ψ₁`. -/
theorem radialPushBody_subset_of_le {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ₁ ψ₂ : E → ℝ} (hψ₁ : ∀ v ∈ K.vertices, 0 < ψ₁ v)
    (hψ₂ : ∀ v ∈ K.vertices, 0 < ψ₂ v) (hle : ∀ v ∈ K.vertices, ψ₂ v ≤ ψ₁ v) :
    radialPushBody hKfin hQc hQv hc hKsp hψ₂ ⊆
      radialPushBody hKfin hQc hQv hc hKsp hψ₁ := by
  have hr_le : ∀ u : sphere (0 : E) 1,
      radialPushSphereFun hKfin hQc hQv hc hKsp hψ₂ u ≤
        radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁ u := by
    intro u
    have hL := isStarBody_neg_vadd_of_compact_convex hQc hQv hc
    have hu_ne : u.1 ≠ 0 := fun h0 ↦ by
      have := mem_sphere_zero_iff_norm.mp u.2; simp [h0] at this
    have hrad_pos : 0 < radialFun ((-c) +ᵥ Q) u.1 := hL.radialFun_pos hu_ne
    obtain ⟨s, hs, hys⟩ :=
      Geometry.SimplicialComplex.mem_space_iff.mp (hKsp ▸ ray_mem_frontier hQc hQv hc u)
    obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.mp hys
    rw [radialPushSphereFun_eq hKfin hQc hQv hc hKsp hψ₂ hs hw0 hw1 hwy,
      radialPushSphereFun_eq hKfin hQc hQv hc hKsp hψ₁ hs hw0 hw1 hwy]
    refine mul_le_mul_of_nonneg_right ?_ hrad_pos.le
    have hψ₁_s : ∀ v ∈ s, 0 < ψ₁ v := fun v hv ↦
      hψ₁ v (K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
    have hψ₂_s : ∀ v ∈ s, 0 < ψ₂ v := fun v hv ↦
      hψ₂ v (K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
    have hsum_pos₁ : 0 < ∑ v ∈ s, w v / ψ₁ v := by
      obtain ⟨v₀, hv₀, hwv₀⟩ := exists_pos_weight_of_sum_one hw1
      exact lt_of_lt_of_le (div_pos hwv₀ (hψ₁_s v₀ hv₀))
        (Finset.single_le_sum (fun v hv ↦ div_nonneg (hw0 v hv) (hψ₁_s v hv).le) hv₀)
    have hsum_le : ∑ v ∈ s, w v / ψ₁ v ≤ ∑ v ∈ s, w v / ψ₂ v :=
      Finset.sum_le_sum fun v hv ↦ div_le_div_of_nonneg_left (hw0 v hv) (hψ₂_s v hv)
        (hle v (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v)))
    exact (inv_le_inv₀ (hsum_pos₁.trans_le hsum_le) hsum_pos₁).mpr hsum_le
  intro x hx
  rcases eq_or_ne x c with rfl | hxc
  · have hstar₁ := isStarBody_neg_vadd_radialPushBody hKfin hQc hQv hc hKsp hψ₁
    exact ⟨0, by simpa [radialPushBody] using hstar₁.zero_mem, by simp⟩
  · rw [mem_radialPushBody_iff_norm_le hKfin hQc hQv hc hKsp hψ₁ hxc]
    rw [mem_radialPushBody_iff_norm_le hKfin hQc hQv hc hKsp hψ₂ hxc] at hx
    exact hx.trans (hr_le _)

/-- **Strict additive Haar volume decrease** under radial pushout: whenever `ψ₂ ≤ ψ₁` on
`K.vertices` with strict inequality `ψ₂ v₀ < ψ₁ v₀` at some vertex `v₀ ∈ K.vertices`, the
induced star body satisfies `μ (radialPushBody ... ψ₂) < μ (radialPushBody ... ψ₁)`. -/
theorem measure_radialPushBody_lt [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] {K : Geometry.SimplicialComplex ℝ E} (hKfin : K.faces.Finite)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {ψ₁ ψ₂ : E → ℝ} (hψ₁ : ∀ v ∈ K.vertices, 0 < ψ₁ v)
    (hψ₂ : ∀ v ∈ K.vertices, 0 < ψ₂ v) (hle : ∀ v ∈ K.vertices, ψ₂ v ≤ ψ₁ v)
    {v₀ : E} (hv₀ : v₀ ∈ K.vertices) (hlt : ψ₂ v₀ < ψ₁ v₀) :
    μ (radialPushBody hKfin hQc hQv hc hKsp hψ₂) <
      μ (radialPushBody hKfin hQc hQv hc hKsp hψ₁) := by
  let L₁ := radialPushBody hKfin hQc hQv hc hKsp hψ₁
  let L₂ := radialPushBody hKfin hQc hQv hc hKsp hψ₂
  have hsub : L₂ ⊆ L₁ := radialPushBody_subset_of_le hKfin hQc hQv hc hKsp hψ₁ hψ₂ hle
  have hv₀_fr : v₀ ∈ frontier Q :=
    hKsp ▸ K.subset_space hv₀ (Finset.mem_coe.mpr (Finset.mem_singleton_self v₀))
  have hv_ne : v₀ - c ≠ 0 :=
    sub_ne_zero.mpr ((mem_frontier_iff_radialFun_neg_vadd_eq_one hQc hQv hc).mp hv₀_fr).1
  let u₀ : sphere (0 : E) 1 :=
    ⟨‖v₀ - c‖⁻¹ • (v₀ - c), mem_sphere_zero_iff_norm.mpr (norm_unit_smul' hv_ne)⟩
  have hnorm_pos : 0 < ‖v₀ - c‖ := norm_pos_iff.mpr hv_ne
  have hr₁ : radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁ u₀ = ψ₁ v₀ * ‖v₀ - c‖ :=
    radialPushSphereFun_vertex hKfin hQc hQv hc hKsp hψ₁ hv₀
  have hr₂ : radialPushSphereFun hKfin hQc hQv hc hKsp hψ₂ u₀ = ψ₂ v₀ * ‖v₀ - c‖ :=
    radialPushSphereFun_vertex hKfin hQc hQv hc hKsp hψ₂ hv₀
  have hr_lt : radialPushSphereFun hKfin hQc hQv hc hKsp hψ₂ u₀ <
      radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁ u₀ := by
    rw [hr₁, hr₂]
    exact mul_lt_mul_of_pos_right hlt hnorm_pos
  set rmid : ℝ := (radialPushSphereFun hKfin hQc hQv hc hKsp hψ₂ u₀ +
      radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁ u₀) / 2
  have hrmid_pos : 0 < rmid :=
    div_pos (add_pos (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ₂ u₀)
      (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ₁ u₀)) zero_lt_two
  have hrmid_gt : radialPushSphereFun hKfin hQc hQv hc hKsp hψ₂ u₀ < rmid := by
    dsimp [rmid]; linarith
  have hrmid_lt : rmid < radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁ u₀ := by
    dsimp [rmid]; linarith
  let z₀ : E := c + rmid • u₀.1
  have hz₀_ne : z₀ ≠ c := fun h ↦ by
    have hz0 : rmid • u₀.1 = 0 := add_eq_left.mp h
    have hu0 : u₀.1 = 0 := (smul_eq_zero.mp hz0).resolve_left hrmid_pos.ne'
    have := mem_sphere_zero_iff_norm.mp u₀.2
    simp [hu0] at this
  have hz₀_int : z₀ ∈ interior L₁ := by
    have hS₁ : IsStarBody (starSetOfSphereFun (radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁)) :=
      isStarBody_starSetOfSphereFun
        (continuous_radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁)
        (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ₁)
    let x₀ : E := (rmid / radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁ u₀) • u₀.1
    have hratio_pos : 0 < rmid / radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁ u₀ :=
      div_pos hrmid_pos (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ₁ u₀)
    have hratio_lt : rmid / radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁ u₀ < 1 :=
      (div_lt_one (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ₁ u₀)).mpr hrmid_lt
    have hx₀_ball : x₀ ∈ Metric.ball (0 : E) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hratio_pos.le,
        mem_sphere_zero_iff_norm.mp u₀.2, mul_one]
      exact hratio_lt
    have hx₀_int : x₀ ∈ interior (closedBall (0 : E) 1) :=
      Metric.ball_subset_interior_closedBall hx₀_ball
    have hsc_x₀ : hS₁.radialScaleHomeomorph x₀ = rmid • u₀.1 := by
      rw [IsStarBody.radialScaleHomeomorph_apply, radialScaleFromBall_of_ne_zero _ (by
        refine smul_ne_zero hratio_pos.ne' (fun h0 ↦ ?_)
        have := mem_sphere_zero_iff_norm.mp u₀.2; simp [h0] at this)]
      rw [inv_norm_smul_pos hratio_pos, mem_sphere_zero_iff_norm.mp u₀.2, inv_one, one_smul,
        radialFun_starSetOfSphereFun (fun u ↦
          (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ₁ u).le), smul_smul,
        mul_div_cancel₀ _ (radialPushSphereFun_pos hKfin hQc hQv hc hKsp hψ₁ u₀).ne']
    have hmem_intS : rmid • u₀.1 ∈
        interior (starSetOfSphereFun (radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁)) := by
      have himg : hS₁.radialScaleHomeomorph '' interior (closedBall (0 : E) 1) =
          interior (starSetOfSphereFun (radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁)) := by
        rw [hS₁.radialScaleHomeomorph.image_interior, hS₁.image_radialScaleHomeomorph_closedBall]
      rw [← himg, ← hsc_x₀]
      exact mem_image_of_mem _ hx₀_int
    have hL₁_eq : L₁ = Homeomorph.addLeft c ''
        starSetOfSphereFun (radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁) := by
      ext y
      simp only [L₁, radialPushBody, mem_vadd_set, vadd_eq_add, mem_image,
        Homeomorph.coe_addLeft]
    have hmem_vadd : z₀ ∈ (Homeomorph.addLeft c) ''
        interior (starSetOfSphereFun (radialPushSphereFun hKfin hQc hQv hc hKsp hψ₁)) :=
      ⟨rmid • u₀.1, hmem_intS, rfl⟩
    rw [(Homeomorph.addLeft c).image_interior, ← hL₁_eq] at hmem_vadd
    exact hmem_vadd
  have hz₀_notL₂ : z₀ ∉ L₂ := by
    rw [mem_radialPushBody_iff_norm_le hKfin hQc hQv hc hKsp hψ₂ hz₀_ne, not_le]
    have hdir_z₀ : ‖z₀ - c‖⁻¹ • (z₀ - c) = u₀.1 := by
      rw [show z₀ - c = rmid • u₀.1 by dsimp [z₀]; abel, inv_norm_smul_pos hrmid_pos,
        mem_sphere_zero_iff_norm.mp u₀.2, inv_one, one_smul]
    have hu_eq : (⟨‖z₀ - c‖⁻¹ • (z₀ - c), mem_sphere_zero_iff_norm.mpr
        (norm_unit_smul' (sub_ne_zero.mpr hz₀_ne))⟩ : sphere (0 : E) 1) = u₀ :=
      Subtype.ext hdir_z₀
    rw [hu_eq, show z₀ - c = rmid • u₀.1 by dsimp [z₀]; abel, norm_smul,
      Real.norm_of_nonneg hrmid_pos.le, mem_sphere_zero_iff_norm.mp u₀.2, mul_one]
    exact hrmid_gt
  have hdiff_pos : 0 < μ (L₁ \ L₂) := by
    have hopen : IsOpen (interior L₁ \ L₂) :=
      isOpen_interior.sdiff (isClosed_radialPushBody hKfin hQc hQv hc hKsp hψ₂)
    have hne : (interior L₁ \ L₂).Nonempty := ⟨z₀, hz₀_int, hz₀_notL₂⟩
    exact (hopen.measure_pos μ hne).trans_le (measure_mono fun _ hx ↦ ⟨interior_subset hx.1, hx.2⟩)
  have hL₂_meas : MeasurableSet L₂ :=
    (isClosed_radialPushBody hKfin hQc hQv hc hKsp hψ₂).measurableSet
  have hL₂_fin : μ L₂ ≠ ⊤ :=
    (isCompact_radialPushBody hKfin hQc hQv hc hKsp hψ₂).measure_lt_top.ne
  have hsplit : μ L₁ = μ (L₁ \ L₂) + μ L₂ := by
    have hunion := measure_union (μ := μ) (disjoint_sdiff_self_left : Disjoint (L₁ \ L₂) L₂)
      hL₂_meas
    rwa [Set.sdiff_union_of_subset hsub] at hunion
  change μ L₂ < μ L₁
  rw [hsplit]
  by_contra hle_m
  push Not at hle_m
  have heq : μ (L₁ \ L₂) + μ L₂ = 0 + μ L₂ :=
    le_antisymm (hle_m.trans (by simp)) (by simp)
  exact hdiff_pos.ne' ((ENNReal.add_left_inj hL₂_fin).mp heq)

end RadialPushBody

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- Positive witness on `TauCeti.fullSimplex 2`: subdividing a boundary simplicial complex at
`(1/3, 0)` on edge `{0, e₀}` and pushing `(1/3, 0)` radially inward toward `c = (1/4, 1/4)` by
`ψ = 1/2` gives a compact star-shaped body `L ⊆ TauCeti.fullSimplex 2` with
`MeasureTheory.volume L < MeasureTheory.volume (TauCeti.fullSimplex 2)`. -/
theorem radialPushBody_fullSimplex_two_witness :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.fullSimplex 2
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • e₀
    ∃ L : Set (EuclideanSpace ℝ (Fin 2)),
      IsStarBody ((-c) +ᵥ L) ∧
      L ⊆ Q ∧
      c + (1 / 2 : ℝ) • (x - c) ∈ frontier L ∧
      MeasureTheory.volume L < MeasureTheory.volume Q := by
  classical
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.fullSimplex 2
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let x : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • e₀
  have hc_int : c ∈ interior Q := by
    have hball : Metric.ball c (1 / 8 : ℝ) ⊆ Q := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hcoord : ∀ i : Fin 2, |z i - c i| ≤ ‖z - c‖ := fun i ↦ by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z - c) i
      have hz0 : |z 0 - 1 / 4| < 1 / 8 := by
        have := (hcoord 0).trans_lt hz
        simpa [c] using this
      have hz1 : |z 1 - 1 / 4| < 1 / 8 := by
        have := (hcoord 1).trans_lt hz
        simpa [c] using this
      rw [abs_sub_lt_iff] at hz0 hz1
      refine TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact show 0 ≤ z 0 by linarith
        · exact show 0 ≤ z 1 by linarith
      · rw [Fin.sum_univ_two]; linarith
    exact mem_interior.mpr ⟨Metric.ball c (1 / 8), hball, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
  have hQc : IsCompact Q := TauCeti.isCompact_fullSimplex 2
  have hQv : Convex ℝ Q := TauCeti.convex_fullSimplex 2
  obtain ⟨ℬ, -, hℬprop, hℬcov, hinter⟩ := exists_boundary_triangulation_fullSimplex_two
  let K₀ := simplicialComplexOfTriangulation ℬ
    (fun V hV ↦ ⟨(hℬprop V hV).1, (hℬprop V hV).2.1⟩) hinter
  have hK₀fin : K₀.faces.Finite := finite_faces_simplicialComplexOfTriangulation _ _
  have hK₀cof : ∀ s ∈ K₀.faces, ∃ σ ∈ K₀.faces, s ⊆ σ ∧ σ.card = 2 := fun s hs ↦ by
    obtain ⟨-, V, hV, hsV⟩ := mem_simplicialComplexOfTriangulation_faces_iff.mp hs
    exact ⟨V, mem_simplicialComplexOfTriangulation_faces_iff.mpr
      ⟨(hℬprop V hV).1, V, hV, Finset.Subset.rfl⟩, hsV, (hℬprop V hV).2.2.2⟩
  have hx_fr : x ∈ frontier Q := by
    rw [(TauCeti.isClosed_fullSimplex 2).frontier_eq]
    have hx0 : x 0 = 1 / 3 := by simp [x, e₀]
    have hx1 : x 1 = 0 := by simp [x, e₀]
    refine ⟨TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩, fun hxint ↦ ?_⟩
    · fin_cases i
      · exact hx0.symm ▸ by norm_num
      · exact hx1.symm ▸ le_rfl
    · rw [Fin.sum_univ_two, hx0, hx1]; norm_num
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
      let y : EuclideanSpace ℝ (Fin 2) := x - (r / 2) • e₁
      have he1_norm : ‖e₁‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
      have hy_ball : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x = -((r / 2) • e₁) := by ext i; simp [y, sub_eq_neg_add]
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (half_pos hr).le, he1_norm, mul_one]
        exact half_lt_self hr
      have hy1 := (TauCeti.mem_fullSimplex_iff.mp (interior_subset (hball hy_ball))).1 1
      have hy1_eq : y 1 = -(r / 2) := by simp [y, e₁, hx1]
      linarith
  have hxK₀ : x ∈ K₀.space := by rwa [space_simplicialComplexOfTriangulation, hℬcov]
  obtain ⟨K, hKfin, hKsub, hKvert, -, -⟩ :=
    Geometry.SimplicialComplex.exists_finite_subdivision_inserting_finset hK₀fin hK₀cof {x}
      (by simpa using hxK₀)
  have hKsp : K.space = frontier Q := hKsub.space_eq.trans <| by
    rw [space_simplicialComplexOfTriangulation, hℬcov]
  have hxK : x ∈ K.vertices := hKvert ▸ Set.mem_union_right _ (by simp)
  let ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ if v = x then 1 / 2 else 1
  have hψ₁ : ∀ v ∈ K.vertices, 0 < ψ₁ v := fun _ _ ↦ zero_lt_one
  have hψ₂ : ∀ v ∈ K.vertices, 0 < ψ₂ v := fun v _ ↦ by
    dsimp [ψ₂]; split_ifs <;> norm_num
  have hle : ∀ v ∈ K.vertices, ψ₂ v ≤ ψ₁ v := fun v _ ↦ by
    dsimp [ψ₁, ψ₂]; split_ifs <;> norm_num
  have hlt : ψ₂ x < ψ₁ x := by norm_num [ψ₁, ψ₂]
  let L := radialPushBody hKfin hQc hQv hc_int hKsp hψ₂
  have hL₁_eq : radialPushBody hKfin hQc hQv hc_int hKsp hψ₁ = Q :=
    radialPushBody_eq_self_of_ones hKfin hQc hQv hc_int hKsp hψ₁ (fun _ _ ↦ rfl)
  refine ⟨L, isStarBody_neg_vadd_radialPushBody hKfin hQc hQv hc_int hKsp hψ₂, ?_, ?_, ?_⟩
  · change L ⊆ Q
    rw [← hL₁_eq]
    exact radialPushBody_subset_of_le hKfin hQc hQv hc_int hKsp hψ₁ hψ₂ hle
  · change c + (1 / 2 : ℝ) • (x - c) ∈ frontier L
    rw [frontier_radialPushBody hKfin hQc hQv hc_int hKsp hψ₂]
    refine ⟨x, K.subset_space hxK (Finset.mem_coe.mpr (Finset.mem_singleton_self x)), ?_⟩
    rw [radialPushMap_vertex hKfin c ψ₂ hxK]
    simp [ψ₂]
  · change MeasureTheory.volume L < MeasureTheory.volume Q
    rw [← hL₁_eq]
    exact measure_radialPushBody_lt MeasureTheory.volume hKfin hQc hQv hc_int hKsp hψ₁ hψ₂
      hle hxK hlt

/-- Sharpness witness for `2 ≤ Module.finrank ℝ E` in
`exists_interior_generic_center_of_two_le_finrank`: in 1-dimensional `EuclideanSpace ℝ (Fin 1)`,
on `{0, e₀, 2 • e₀}`, `affineSpan ℝ {0, 2 • e₀} = ⊤`, so NO center `c` in any nonempty set can
avoid all pairwise affine spans. -/
theorem exists_not_avoid_affineSpan_fin_one :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 ∧
      ∀ c : EuclideanSpace ℝ (Fin 1), c ∈ affineSpan ℝ ({(0 : EuclideanSpace ℝ (Fin 1)),
        (2 : ℝ) • e₀} : Set (EuclideanSpace ℝ (Fin 1))) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  refine ⟨by rw [finrank_euclideanSpace_fin], fun c ↦ ?_⟩
  have hc_eq : c = (1 - c 0 / 2) • (0 : EuclideanSpace ℝ (Fin 1)) +
      (c 0 / 2) • ((2 : ℝ) • e₀) := by
    ext i
    fin_cases i
    simp [e₀]
  rw [hc_eq]
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ affineSpan ℝ
      ({(0 : EuclideanSpace ℝ (Fin 1)), (2 : ℝ) • e₀} : Set (EuclideanSpace ℝ (Fin 1))) :=
    subset_affineSpan ℝ _ (Set.mem_insert _ _)
  have h2 : (2 : ℝ) • e₀ ∈ affineSpan ℝ
      ({(0 : EuclideanSpace ℝ (Fin 1)), (2 : ℝ) • e₀} : Set (EuclideanSpace ℝ (Fin 1))) :=
    subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simpa [AffineMap.lineMap_apply_module] using AffineMap.lineMap_mem (c 0 / 2) h0 h2

end Witnesses

end Convex
