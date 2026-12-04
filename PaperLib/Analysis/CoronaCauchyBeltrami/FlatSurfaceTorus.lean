module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.ConstantCurvature

/-!
# Compact Flat Oriented Surfaces Are Diffeomorphic to the Euclidean 2-Torus

This module proves that any compact, connected, Hausdorff, oriented smooth surface carrying a
smooth flat Riemannian metric (vanishing sectional curvature everywhere) is $C^\infty$-diffeomorphic
to the flat $2$-torus $\mathbb{R}^2 / \mathbb{Z}^2$.

The proof uses the Riemannian exponential map `F : ℝ² → M` at a chosen basepoint, which by
compactness is globally defined and surjective, and by vanishing sectional curvature is a global
local Riemannian isometry. Its deck transformations are orientation-preserving Euclidean
isometries with no fixed points, hence pure translations forming a discrete cocompact lattice
$\Lambda \subset \mathbb{R}^2$. Choosing a $\mathbb{Z}$-basis of $\Lambda$ linearizes the
covering map and produces an explicit $C^\infty$-diffeomorphism
`M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ ℝ² / ℤ²`.

## Main results

- `Manifold.nonempty_diffeomorph_torus_of_flat`: a compact connected Hausdorff oriented smooth
  surface with a smooth flat Riemannian metric is $C^\infty$-diffeomorphic to
  $\mathbb{R}^2 / \mathbb{Z}^2$.
-/

public section

namespace Manifold

open Bundle Function Metric Module Set Topology
open TauCeti TauCeti.Manifold
open scoped Bundle ContDiff InnerProductSpace Manifold

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev stdLattice2 : Submodule ℤ E2 :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)

private noncomputable abbrev StdTorus2 : Type := AddAction.orbitRel.Quotient stdLattice2 E2

private noncomputable def rot90 (v : E2) : E2 :=
  WithLp.toLp 2 ![-(v.ofLp 1), v.ofLp 0]

private lemma rot90_inner_self (v : E2) : ⟪v, rot90 v⟫_ℝ = 0 := by
  simp only [rot90, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma norm_rot90 (v : E2) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [rot90, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

private lemma eq_inner_smul_add_rot90 (u x : E2) (hu : ‖u‖ = 1) :
    x = ⟪x, u⟫_ℝ • u + ⟪x, rot90 u⟫_ℝ • rot90 u := by
  have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ ↦ r ^ 2) hu
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rot90, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(x.ofLp 0) * hu2
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rot90, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(x.ofLp 1) * hu2

private lemma norm_sq_eq_inner_sq_add_rot90_sq (u x : E2) (hu : ‖u‖ = 1) :
    ‖x‖ ^ 2 = ⟪x, u⟫_ℝ ^ 2 + ⟪x, rot90 u⟫_ℝ ^ 2 := by
  have hx := eq_inner_smul_add_rot90 u x hu
  conv_lhs => rw [hx]
  rw [norm_add_sq_real, norm_smul, norm_smul, hu, norm_rot90, hu, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, rot90_inner_self]
  ring

/-- An orientation-preserving linear isometry of `ℝ²` fixing a nonzero vector is the identity. -/
private lemma linearIsometryEquiv_eq_refl_of_det_pos_of_fix
    (A : E2 ≃ₗᵢ[ℝ] E2) (hdet : 0 < LinearMap.det A.toLinearMap)
    {v : E2} (hv : v ≠ 0) (hfix : A v = v) :
    A = LinearIsometryEquiv.refl ℝ E2 := by
  obtain ⟨u, hu_eq⟩ : ∃ u : E2, u = ‖v‖⁻¹ • v := ⟨_, rfl⟩
  have hu_norm : ‖u‖ = 1 := by
    rw [hu_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hAu : A u = u := by
    rw [hu_eq, map_smul, hfix]
  let w : E2 := rot90 u
  have hw_norm : ‖w‖ = 1 := by simpa [w] using (norm_rot90 u).trans hu_norm
  have huw : ⟪u, w⟫_ℝ = 0 := rot90_inner_self u
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
  have hAw_u : ⟪A w, u⟫_ℝ = 0 := by
    calc ⟪A w, u⟫_ℝ = ⟪A w, A u⟫_ℝ := by rw [hAu]
      _ = ⟪w, u⟫_ℝ := A.inner_map_map w u
      _ = 0 := by rw [real_inner_comm, huw]
  let c : ℝ := ⟪A w, w⟫_ℝ
  have hAw : A w = c • w := by
    have h := eq_inner_smul_add_rot90 u (A w) hu_norm
    rw [hAw_u, zero_smul, zero_add] at h
    exact h
  have hc_sq : c ^ 2 = 1 := by
    have hn : ‖A w‖ = 1 := (A.norm_map w).trans hw_norm
    have hnsq : ‖A w‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [hAw, norm_smul, hw_norm, mul_one, Real.norm_eq_abs, sq_abs] at hnsq
    exact hnsq
  -- Build the basis `{u, w}` of `E2` and evaluate `det A = c`.
  have hli : LinearIndependent ℝ ![u, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • u + g 1 • w = 0 := by simpa [Fin.sum_univ_two] using hg
    have h1 : ⟪g 0 • u + g 1 • w, u⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
    have h2 : ⟪g 0 • u + g 1 • w, w⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, huu,
      real_inner_comm u w, huw] at h1
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, huw, hww] at h2
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; linarith
    · simp only [Fin.mk_one, Fin.isValue]; linarith
  let b : Module.Basis (Fin 2) ℝ E2 :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb0 : b 0 = u := by simp [b]
  have hb1 : b 1 = w := by simp [b]
  have hM : LinearMap.toMatrix b b A.toLinearMap = !![1, 0; 0, c] := by
    ext i j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, LinearMap.toMatrix_apply]
      have h0 : A.toLinearMap (b 0) = (1 : ℝ) • b 0 := by simp [hb0, hAu]
      rw [h0, map_smul, b.repr_self]
      fin_cases i <;> simp
    · simp only [Fin.mk_one, Fin.isValue, LinearMap.toMatrix_apply]
      have h1 : A.toLinearMap (b 1) = c • b 1 := by simp [hb1, hAw]
      rw [h1, map_smul, b.repr_self]
      fin_cases i <;> simp
  have hdet_eq : LinearMap.det A.toLinearMap = c := by
    rw [← LinearMap.det_toMatrix b, hM, Matrix.det_fin_two]
    simp
  have hc_pos : 0 < c := hdet_eq ▸ hdet
  have hc_one : c = 1 := by nlinarith
  ext1 x
  change A x = x
  rw [eq_inner_smul_add_rot90 u x hu_norm]
  simp only [map_add, map_smul, hAu]
  change ⟪x, u⟫_ℝ • u + ⟪x, w⟫_ℝ • A w = ⟪x, u⟫_ℝ • u + ⟪x, w⟫_ℝ • w
  rw [hAw, hc_one, one_smul]

/-- If `A ∈ SO(2)` is not the identity, then `id - A` is surjective on `ℝ²`. -/
private lemma surjective_id_sub_of_det_pos_of_ne_refl
    (A : E2 ≃ₗᵢ[ℝ] E2) (hdet : 0 < LinearMap.det A.toLinearMap)
    (hne : A ≠ LinearIsometryEquiv.refl ℝ E2) :
    Function.Surjective (LinearMap.id (R := ℝ) (M := E2) - A.toLinearMap) := by
  rw [← LinearMap.injective_iff_surjective]
  intro x y hxy
  have hsub : (LinearMap.id (R := ℝ) (M := E2) - A.toLinearMap) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hfix : A (x - y) = x - y := by
    have : (x - y) - A (x - y) = 0 := by simpa using hsub
    exact (sub_eq_zero.mp this).symm
  by_contra hne_xy
  exact hne (linearIsometryEquiv_eq_refl_of_det_pos_of_fix A hdet (sub_ne_zero.mpr hne_xy) hfix)

/-- Every uniformly discrete, relatively dense additive subgroup of `ℝ²` has a `ℤ`-basis that
is also an `ℝ`-basis of `ℝ²`. -/
private lemma exists_linearEquiv_preimage_eq_stdLattice2
    (Λ : AddSubgroup E2) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hdisc : ∀ v ∈ Λ, v ≠ 0 → r ≤ ‖v‖)
    (hcoc : ∀ x : E2, ∃ v ∈ Λ, ‖x - v‖ < R) :
    ∃ T : E2 ≃L[ℝ] E2, ∀ x : E2, T x ∈ Λ ↔ x ∈ stdLattice2 := by
  classical
  -- Step 1: Any bounded subset of `Λ` is finite.
  have hfin_ball : ∀ C : ℝ, ((Λ : Set E2) ∩ Metric.closedBall 0 C).Finite := by
    intro C
    have hcl : IsClosed (Λ : Set E2) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u a hu ha
      have hev : ∀ᶠ n in Filter.atTop, ‖u n - a‖ < r / 2 :=
        (tendsto_iff_norm_sub_tendsto_zero.mp ha).eventually (gt_mem_nhds (half_pos hr))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      have hconst : ∀ n ≥ N, u n = u N := by
        intro n hn
        by_contra hne
        have hmem : u n - u N ∈ Λ := Λ.sub_mem (hu n) (hu N)
        have hge : r ≤ ‖u n - u N‖ := hdisc _ hmem (sub_ne_zero.mpr hne)
        have hlt : ‖u n - u N‖ < r := by
          calc ‖u n - u N‖ = ‖(u n - a) - (u N - a)‖ := by abel_nf
            _ ≤ ‖u n - a‖ + ‖u N - a‖ := norm_sub_le _ _
            _ < r / 2 + r / 2 := add_lt_add (hN n hn) (hN N le_rfl)
            _ = r := add_halves r
        linarith
      have hlim : u N = a := tendsto_nhds_unique
        (tendsto_const_nhds.congr'
          (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ (hconst n hn).symm⟩))
        ha
      exact hlim ▸ hu N
    have hcomp : IsCompact ((Λ : Set E2) ∩ Metric.closedBall 0 C) :=
      (isCompact_closedBall (0 : E2) C).inter_left hcl
    have hdis : IsDiscrete ((Λ : Set E2) ∩ Metric.closedBall 0 C) := by
      rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
      intro ⟨x, hxΛ, _⟩
      rw [isOpen_induced_iff]
      refine ⟨Metric.ball x r, Metric.isOpen_ball, ?_⟩
      ext ⟨y, hyΛ, hyC⟩
      simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_singleton_iff]
      rw [Subtype.ext_iff]
      dsimp only
      constructor
      · intro hlt
        by_contra hne
        have hge := hdisc (y - x) (Λ.sub_mem hyΛ hxΛ) (sub_ne_zero.mpr hne)
        linarith
      · rintro rfl; simp [hr]
    exact hcomp.finite hdis
  -- Step 2: Pick a shortest nonzero vector `v₁ ∈ Λ`.
  let e0 : E2 := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  obtain ⟨w₀, hw₀Λ, hw₀dist⟩ := hcoc ((R + 1) • e0)
  have hw₀_ne : w₀ ≠ 0 := by
    rintro rfl
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by linarith), he0_norm, mul_one] at hw₀dist
    linarith
  have hw₀_le : ‖w₀‖ ≤ 2 * R + 1 := by
    have := norm_sub_le ((R + 1) • e0) (((R + 1) • e0) - w₀)
    have heq : ((R + 1) • e0) - (((R + 1) • e0) - w₀) = w₀ := by abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by linarith), he0_norm, mul_one] at this
    linarith
  let S₁ : Set E2 := ((Λ : Set E2) ∩ Metric.closedBall 0 (2 * R + 1)) \ {0}
  have hS₁_fin : S₁.Finite := (hfin_ball (2 * R + 1)).sdiff
  have hS₁_ne : S₁.Nonempty :=
    ⟨w₀, ⟨hw₀Λ, by simpa [Metric.mem_closedBall] using hw₀_le⟩, hw₀_ne⟩
  obtain ⟨v₁, hv₁S₁, hv₁_min⟩ := Set.exists_min_image S₁ norm hS₁_fin hS₁_ne
  have hv₁Λ : v₁ ∈ Λ := hv₁S₁.1.1
  have hv₁_ne : v₁ ≠ 0 := hv₁S₁.2
  have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne
  have hv₁_global_min : ∀ v ∈ Λ, v ≠ 0 → ‖v₁‖ ≤ ‖v‖ := by
    intro v hvΛ hvne
    by_cases hle : ‖v‖ ≤ 2 * R + 1
    · exact hv₁_min v ⟨⟨hvΛ, by simpa [Metric.mem_closedBall] using hle⟩, hvne⟩
    · have hv₁_bd : ‖v₁‖ ≤ 2 * R + 1 := by
        simpa [Metric.mem_closedBall] using hv₁S₁.1.2
      linarith
  -- Any real multiple of `v₁` lying in `Λ` is an integer multiple of `v₁`.
  have hmult_v₁ : ∀ t : ℝ, t • v₁ ∈ Λ → ∃ k : ℤ, t = k := by
    intro t ht
    refine ⟨⌊t⌋, ?_⟩
    have hrem : (t - (⌊t⌋ : ℝ)) • v₁ ∈ Λ := by
      have : (t - (⌊t⌋ : ℝ)) • v₁ = t • v₁ - ⌊t⌋ • v₁ := by
        rw [sub_smul, Int.cast_smul_eq_zsmul ℝ]
      rw [this]
      exact Λ.sub_mem ht (Λ.zsmul_mem hv₁Λ ⌊t⌋)
    have h0 : 0 ≤ t - (⌊t⌋ : ℝ) := Int.fract_nonneg t
    have h1 : t - (⌊t⌋ : ℝ) < 1 := Int.fract_lt_one t
    have hzero : (t - (⌊t⌋ : ℝ)) • v₁ = 0 := by
      by_contra hne
      have hge := hv₁_global_min _ hrem hne
      rw [norm_smul, Real.norm_of_nonneg h0] at hge
      nlinarith
    rcases smul_eq_zero.mp hzero with h | h
    · linarith
    · exact absurd h hv₁_ne
  -- Step 3: Orthonormal frame `(u₁, u₂)` adapted to `v₁`.
  let u₁ : E2 := ‖v₁‖⁻¹ • v₁
  have hu₁_norm : ‖u₁‖ = 1 := by
    simp [u₁, norm_smul, inv_mul_cancel₀ hv₁_pos.ne']
  let u₂ : E2 := rot90 u₁
  have hu₂_norm : ‖u₂‖ = 1 := (norm_rot90 u₁).trans hu₁_norm
  have hv₁_u₂ : ⟪v₁, u₂⟫_ℝ = 0 := by
    have : v₁ = ‖v₁‖ • u₁ := by simp [u₁, smul_smul, mul_inv_cancel₀ hv₁_pos.ne']
    rw [this, real_inner_smul_left, rot90_inner_self, mul_zero]
  have hv₁_u₁ : ⟪v₁, u₁⟫_ℝ = ‖v₁‖ := by
    have : v₁ = ‖v₁‖ • u₁ := by simp [u₁, smul_smul, mul_inv_cancel₀ hv₁_pos.ne']
    conv_lhs => rw [this]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu₁_norm]
    ring
  -- Shifting any vector in `Λ` by an integer multiple of `v₁` puts its `u₁`-coord in `[0, ‖v₁‖)`.
  have hshift : ∀ w ∈ Λ, ∃ m : ℤ,
      0 ≤ ⟪w - m • v₁, u₁⟫_ℝ ∧ ⟪w - m • v₁, u₁⟫_ℝ < ‖v₁‖ ∧
        ⟪w - m • v₁, u₂⟫_ℝ = ⟪w, u₂⟫_ℝ := by
    intro w _
    let m : ℤ := ⌊⟪w, u₁⟫_ℝ / ‖v₁‖⌋
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hv₁_u₁]
      have := Int.floor_le (⟪w, u₁⟫_ℝ / ‖v₁‖)
      nlinarith [(le_div_iff₀ hv₁_pos).mp this]
    · rw [inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hv₁_u₁]
      have := Int.lt_floor_add_one (⟪w, u₁⟫_ℝ / ‖v₁‖)
      have := (div_lt_iff₀ hv₁_pos).mp this
      linarith
    · rw [inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
        hv₁_u₂, mul_zero, sub_zero]
  -- Find a vector in `Λ` with positive `|⟪·, u₂⟫| ≤ 2 * R + 1`.
  obtain ⟨z₀, hz₀Λ, hz₀dist⟩ := hcoc ((R + 1) • u₂)
  obtain ⟨m₀, hm₀_ge, hm₀_lt, hm₀_eq⟩ := hshift z₀ hz₀Λ
  let z₁ : E2 := z₀ - m₀ • v₁
  have hz₁Λ : z₁ ∈ Λ := Λ.sub_mem hz₀Λ (Λ.zsmul_mem hv₁Λ m₀)
  have hz₁_u₂_pos : 0 < |⟪z₁, u₂⟫_ℝ| := by
    rw [hm₀_eq]
    have hdiff : |⟪(R + 1) • u₂ - z₀, u₂⟫_ℝ| < R := by
      calc |⟪(R + 1) • u₂ - z₀, u₂⟫_ℝ|
            ≤ ‖(R + 1) • u₂ - z₀‖ * ‖u₂‖ := abs_real_inner_le_norm _ _
        _ = ‖(R + 1) • u₂ - z₀‖ := by rw [hu₂_norm, mul_one]
        _ < R := hz₀dist
    have heq : ⟪(R + 1) • u₂ - z₀, u₂⟫_ℝ = (R + 1) - ⟪z₀, u₂⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₂_norm]
      ring
    rw [heq, abs_lt] at hdiff
    have : 1 < ⟪z₀, u₂⟫_ℝ := by linarith
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hz₁_u₂_le : |⟪z₁, u₂⟫_ℝ| ≤ 2 * R + 1 := by
    rw [hm₀_eq]
    have hdiff : |⟪(R + 1) • u₂ - z₀, u₂⟫_ℝ| < R := by
      calc |⟪(R + 1) • u₂ - z₀, u₂⟫_ℝ|
            ≤ ‖(R + 1) • u₂ - z₀‖ * ‖u₂‖ := abs_real_inner_le_norm _ _
        _ = ‖(R + 1) • u₂ - z₀‖ := by rw [hu₂_norm, mul_one]
        _ < R := hz₀dist
    have heq : ⟪(R + 1) • u₂ - z₀, u₂⟫_ℝ = (R + 1) - ⟪z₀, u₂⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₂_norm]
      ring
    rw [heq, abs_lt] at hdiff
    rw [abs_le]
    constructor <;> linarith
  -- Finite nonempty set of candidates for `v₂`.
  let C₂ : ℝ := ‖v₁‖ + (2 * R + 1)
  let S₂ : Set E2 := {v ∈ (Λ : Set E2) ∩ Metric.closedBall 0 C₂ | 0 < |⟪v, u₂⟫_ℝ|}
  have hS₂_fin : S₂.Finite := (hfin_ball C₂).subset fun _ hv ↦ hv.1
  have hz₁_norm_le : ‖z₁‖ ≤ C₂ := by
    have hsq := norm_sq_eq_inner_sq_add_rot90_sq u₁ z₁ hu₁_norm
    have h1 : ⟪z₁, u₁⟫_ℝ ^ 2 ≤ ‖v₁‖ ^ 2 := by nlinarith
    have h2 : ⟪z₁, u₂⟫_ℝ ^ 2 ≤ (2 * R + 1) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ⟪z₁, u₂⟫_ℝ]
    have hC₂_nonneg : 0 ≤ C₂ := by dsimp [C₂]; linarith
    have hsq_le : ‖z₁‖ ^ 2 ≤ C₂ ^ 2 := by
      change ‖z₁‖ ^ 2 ≤ (‖v₁‖ + (2 * R + 1)) ^ 2
      have : ‖z₁‖ ^ 2 = ⟪z₁, u₁⟫_ℝ ^ 2 + ⟪z₁, u₂⟫_ℝ ^ 2 := hsq
      nlinarith
    nlinarith [norm_nonneg z₁]
  have hS₂_ne : S₂.Nonempty :=
    ⟨z₁, ⟨hz₁Λ, by simpa [Metric.mem_closedBall] using hz₁_norm_le⟩, hz₁_u₂_pos⟩
  obtain ⟨v₂, hv₂S₂, hv₂_min⟩ :=
    Set.exists_min_image S₂ (fun v ↦ |⟪v, u₂⟫_ℝ|) hS₂_fin hS₂_ne
  have hv₂Λ : v₂ ∈ Λ := hv₂S₂.1.1
  have hv₂_u₂_pos : 0 < |⟪v₂, u₂⟫_ℝ| := hv₂S₂.2
  have hv₂_u₂_ne : ⟪v₂, u₂⟫_ℝ ≠ 0 := abs_pos.mp hv₂_u₂_pos
  have hv₂_global_min :
      ∀ v ∈ Λ, ⟪v, u₂⟫_ℝ ≠ 0 → |⟪v₂, u₂⟫_ℝ| ≤ |⟪v, u₂⟫_ℝ| := by
    intro v hvΛ hne
    by_cases hle : |⟪v, u₂⟫_ℝ| ≤ 2 * R + 1
    · obtain ⟨m, hm_ge, hm_lt, hm_eq⟩ := hshift v hvΛ
      let v' := v - m • v₁
      have hv'Λ : v' ∈ Λ := Λ.sub_mem hvΛ (Λ.zsmul_mem hv₁Λ m)
      have hv'_norm : ‖v'‖ ≤ C₂ := by
        have hsq := norm_sq_eq_inner_sq_add_rot90_sq u₁ v' hu₁_norm
        have h1 : ⟪v', u₁⟫_ℝ ^ 2 ≤ ‖v₁‖ ^ 2 := by nlinarith
        have h2 : ⟪v', u₂⟫_ℝ ^ 2 ≤ (2 * R + 1) ^ 2 := by
          rw [← sq_abs, hm_eq]; nlinarith [abs_nonneg ⟪v, u₂⟫_ℝ]
        have hC₂_nonneg : 0 ≤ C₂ := by dsimp [C₂]; linarith
        have hsq_le : ‖v'‖ ^ 2 ≤ C₂ ^ 2 := by
          change ‖v'‖ ^ 2 ≤ (‖v₁‖ + (2 * R + 1)) ^ 2
          have : ‖v'‖ ^ 2 = ⟪v', u₁⟫_ℝ ^ 2 + ⟪v', u₂⟫_ℝ ^ 2 := hsq
          nlinarith
        nlinarith [norm_nonneg v']
      have hv'S₂ : v' ∈ S₂ :=
        ⟨⟨hv'Λ, by simpa [Metric.mem_closedBall] using hv'_norm⟩,
          by rw [hm_eq]; exact abs_pos.mpr hne⟩
      have := hv₂_min v' hv'S₂
      rwa [hm_eq] at this
    · have hv₂_le : |⟪v₂, u₂⟫_ℝ| ≤ |⟪z₁, u₂⟫_ℝ| :=
        hv₂_min z₁
          ⟨⟨hz₁Λ, by simpa [Metric.mem_closedBall] using hz₁_norm_le⟩, hz₁_u₂_pos⟩
      linarith
  -- Step 4: `{v₁, v₂}` is an `ℝ`-basis of `E2` and a `ℤ`-basis of `Λ`.
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • v₁ + g 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      have h := congrArg (fun x ↦ ⟪x, u₂⟫_ℝ) hsum
      simp only [inner_add_left, real_inner_smul_left, hv₁_u₂, mul_zero, zero_add,
        inner_zero_left] at h
      exact (mul_eq_zero.mp h).resolve_right hv₂_u₂_ne
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hv₁_ne
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  let b : Module.Basis (Fin 2) ℝ E2 :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb0 : b 0 = v₁ := by simp [b]
  have hb1 : b 1 = v₂ := by simp [b]
  let e : E2 ≃ₗ[ℝ] E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.equiv b (Equiv.refl _)
  let T : E2 ≃L[ℝ] E2 := e.toContinuousLinearEquiv
  have hT_apply : ∀ x : E2, T x = x.ofLp 0 • v₁ + x.ofLp 1 • v₂ := by
    intro x
    have hx : x = x.ofLp 0 • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 +
        x.ofLp 1 • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hx]
    change e _ = _
    rw [map_add, map_smul, map_smul]
    simp only [e, Module.Basis.equiv_apply, Equiv.refl_apply, hb0, hb1]
  refine ⟨T, fun x ↦ ?_⟩
  rw [hT_apply, (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.mem_span_iff_repr_mem ℤ]
  constructor
  · intro hmem
    let bcoeff : ℝ := x.ofLp 1
    let k₁ : ℤ := ⌊bcoeff⌋
    have hremΛ : x.ofLp 0 • v₁ + (bcoeff - (k₁ : ℝ)) • v₂ ∈ Λ := by
      have : x.ofLp 0 • v₁ + (bcoeff - (k₁ : ℝ)) • v₂ =
          (x.ofLp 0 • v₁ + x.ofLp 1 • v₂) - k₁ • v₂ := by
        rw [← Int.cast_smul_eq_zsmul ℝ, sub_smul]; abel
      rw [this]
      exact Λ.sub_mem hmem (Λ.zsmul_mem hv₂Λ k₁)
    have hrem_u₂ : ⟪x.ofLp 0 • v₁ + (bcoeff - (k₁ : ℝ)) • v₂, u₂⟫_ℝ =
        (bcoeff - (k₁ : ℝ)) * ⟪v₂, u₂⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hv₁_u₂,
        mul_zero, zero_add]
    have hrem_zero : bcoeff - (k₁ : ℝ) = 0 := by
      by_contra hne
      have hne_ip : ⟪x.ofLp 0 • v₁ + (bcoeff - (k₁ : ℝ)) • v₂, u₂⟫_ℝ ≠ 0 := by
        rw [hrem_u₂]; exact mul_ne_zero hne hv₂_u₂_ne
      have hge := hv₂_global_min _ hremΛ hne_ip
      rw [hrem_u₂, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le bcoeff))] at hge
      have hlt1 : bcoeff - (k₁ : ℝ) < 1 := Int.fract_lt_one bcoeff
      nlinarith
    have hx1_eq : x.ofLp 1 = (k₁ : ℝ) := sub_eq_zero.mp hrem_zero
    have hx0_mem : x.ofLp 0 • v₁ ∈ Λ := by
      have : x.ofLp 0 • v₁ = (x.ofLp 0 • v₁ + x.ofLp 1 • v₂) - k₁ • v₂ := by
        rw [hx1_eq, ← Int.cast_smul_eq_zsmul ℝ]; abel
      rw [this]
      exact Λ.sub_mem hmem (Λ.zsmul_mem hv₂Λ k₁)
    obtain ⟨k₀, hk₀⟩ := hmult_v₁ (x.ofLp 0) hx0_mem
    intro i; fin_cases i
    · simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        Set.mem_range]
      exact ⟨k₀, hk₀.symm⟩
    · simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        Set.mem_range]
      exact ⟨k₁, hx1_eq.symm⟩
  · intro hmem
    have h0 := hmem 0
    have h1 := hmem 1
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      Set.mem_range] at h0 h1
    obtain ⟨k₀, hk₀⟩ := h0
    obtain ⟨k₁, hk₁⟩ := h1
    rw [← hk₀, ← hk₁]
    simp only [eq_intCast, Int.cast_smul_eq_zsmul]
    exact Λ.add_mem (Λ.zsmul_mem hv₁Λ k₀) (Λ.zsmul_mem hv₂Λ k₁)

private noncomputable def tangentCast {M : Type*} [TopologicalSpace M]
    [ChartedSpace E2 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    {a b : M} (h : a = b) : TangentSpace (𝓡 2) a ≃ₗᵢ[ℝ] TangentSpace (𝓡 2) b := by
  subst h
  exact LinearIsometryEquiv.refl ℝ _

private lemma riemannianExp_tangentCast {M : Type*} [TopologicalSpace M]
    [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : M ↦ TangentSpace (𝓡 2) x)]
    {a b : M} (h : a = b) (v : TangentSpace (𝓡 2) a) :
    riemannianExp (𝓡 2) M b (tangentCast h v) = riemannianExp (𝓡 2) M a v := by
  subst h; rfl

private lemma orientation_map_tangentCast {M : Type*} [TopologicalSpace M]
    [ChartedSpace E2 M] [IsManifold (𝓡 2) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (o : TauCeti.Manifold.Orientation (𝓡 2) M (Fin 2))
    {a b : M} (h : a = b) :
    _root_.Orientation.map (Fin 2) (tangentCast h).toLinearEquiv (o.orientationAt a) =
      o.orientationAt b := by
  subst h; simp [tangentCast]

private noncomputable def modelTangentIsom (x : E2) : E2 ≃ₗᵢ[ℝ] TangentSpace (𝓡 2) x :=
  LinearEquiv.isometryOfInner (NormedSpace.fromTangentSpace x).symm.toLinearEquiv
    (fun _ _ ↦ rfl)

/-- **Compact flat oriented surfaces are diffeomorphic to $\mathbb{T}^2$.**
Every compact, connected, Hausdorff, oriented smooth surface equipped with a smooth flat
Riemannian metric is $C^\infty$-diffeomorphic to $\mathbb{R}^2 / \mathbb{Z}^2$. -/
theorem nonempty_diffeomorph_torus_of_flat
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (o : TauCeti.Manifold.Orientation (𝓡 2) M (Fin 2))
    (hflat : ∀ x : M,
      (CovariantDerivative.leviCivitaConnection (𝓡 2) M).HasSectionalCurvatureAt
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 2)) x 0) :
    Nonempty (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      AddAction.orbitRel.Quotient
        (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis))
        (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let p : M := Classical.arbitrary M
  have hfin_p : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
    rw [TauCeti.finrank_tangentSpace]; simp
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    Module.finite_of_finrank_pos (by omega)
  let ι : E2 ≃ₗᵢ[ℝ] TangentSpace (𝓡 2) p :=
    ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr hfin_p)).repr.symm
  let F : E2 → M := fun v ↦ riemannianExp (𝓡 2) M p (ι v)
  -- Step 1: `F` is smooth, surjective, and a local Riemannian isometry (hence local diffeo).
  have hexp_dom : expDomain (𝓡 2) M p = Set.univ := expDomain_eq_univ_of_compactSpace p
  have hexp_smooth :
      ContMDiff 𝓘(ℝ, TangentSpace (𝓡 2) p) (𝓡 2) ∞ (riemannianExp (𝓡 2) M p) := by
    rw [← contMDiffOn_univ, ← hexp_dom]
    exact contMDiffOn_riemannianExp p
  have hι_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, TangentSpace (𝓡 2) p) ∞ ι :=
    ι.toContinuousLinearMap.contDiff.contMDiff
  have hF_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ F := hexp_smooth.comp hι_smooth
  have hF_surj : Function.Surjective F :=
    (surjective_riemannianExp_of_compactSpace p).comp ι.surjective
  have hF_mfderiv : ∀ x w : E2,
      mfderiv (𝓡 2) (𝓡 2) F x w =
        mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) p) (𝓡 2)
          (riemannianExp (𝓡 2) M p) (ι x) (ι w) := by
    intro x w
    have hcomp := mfderiv_comp
      (I := 𝓡 2) (I' := 𝓘(ℝ, TangentSpace (𝓡 2) p)) (I'' := 𝓡 2) x
      (hexp_smooth.mdifferentiableAt (by simp)) (hι_smooth.mdifferentiableAt (by simp))
    have hιd :
        mfderiv (𝓡 2) 𝓘(ℝ, TangentSpace (𝓡 2) p) ι x = ι.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]; exact ι.toContinuousLinearMap.fderiv
    change (mfderiv (𝓡 2) (𝓡 2) (riemannianExp (𝓡 2) M p ∘ ι) x) w = _
    rw [hcomp, hιd]
    rfl
  have hF_inner : ∀ (x : E2) (w z : TangentSpace (𝓡 2) x),
      ⟪mfderiv (𝓡 2) (𝓡 2) F x w, mfderiv (𝓡 2) (𝓡 2) F x z⟫_ℝ = ⟪w, z⟫_ℝ := by
    intro x w z
    rw [hF_mfderiv x w, hF_mfderiv x z,
      inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
        (by rw [hexp_dom]; trivial) (fun t _ ↦ hflat _)]
    simp only [zero_mul, curvatureSine_zero_left, one_pow, one_mul]
    set P := (ℝ ∙ ι x).starProjection
    have h1 : ⟪P (ι w), ι z - P (ι z)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
    have h2 : ⟪ι w - P (ι w), P (ι z)⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
    have hsum :
        ⟪P (ι w), P (ι z)⟫_ℝ + ⟪ι w - P (ι w), ι z - P (ι z)⟫_ℝ = ⟪ι w, ι z⟫_ℝ := by
      have hw : ι w = P (ι w) + (ι w - P (ι w)) := (add_sub_cancel _ _).symm
      have hz : ι z = P (ι z) + (ι z - P (ι z)) := (add_sub_cancel _ _).symm
      conv_rhs => rw [hw, hz]
      rw [inner_add_left, inner_add_right, inner_add_right, h1, h2]
      ring
    exact hsum.trans (ι.inner_map_map w z)
  have hF_inv : ∀ x : E2, (mfderiv (𝓡 2) (𝓡 2) F x).IsInvertible := by
    intro x
    have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) (F x)) :=
      Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
    have hinj : Function.Injective (mfderiv (𝓡 2) (𝓡 2) F x).toLinearMap := by
      intro u v huv
      have h0 : (mfderiv (𝓡 2) (𝓡 2) F x) (u - v) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr huv
      have hnorm : ⟪u - v, u - v⟫_ℝ = 0 := by
        rw [← hF_inner x (u - v) (u - v), h0, inner_zero_left]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)
    have hfin_eq :
        Module.finrank ℝ (TangentSpace (𝓡 2) x) =
          Module.finrank ℝ (TangentSpace (𝓡 2) (F x)) := by
      rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
    have hbij : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) F x).toLinearMap :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
    let L : TangentSpace (𝓡 2) x ≃L[ℝ] TangentSpace (𝓡 2) (F x) :=
      (LinearEquiv.ofBijective
        (mfderiv (𝓡 2) (𝓡 2) F x).toLinearMap hbij).toContinuousLinearEquiv
    refine ⟨L, ?_⟩
    ext v
    rfl
  have hF_iso : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) F :=
    ⟨hF_smooth, hF_inv, hF_inner⟩
  have hF_loc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ F := by
    intro x
    obtain ⟨L, hL⟩ := hF_inv x
    exact isLocalDiffeomorphAt_of_mfderiv_eq hF_smooth.contMDiffOn isOpen_univ (mem_univ x)
      (by simp [ModelWithCorners.IsInteriorPoint]) (by simp) hL
  -- Step 2: Geodesic translation formula `F (x + w) = exp_{F x} (dF_x w)`.
  have hF_add : ∀ x w : E2,
      F (x + w) = riemannianExp (𝓡 2) M (F x) (mfderiv (𝓡 2) (𝓡 2) F x w) := by
    intro x w
    let γ₀ : ℝ → E2 := fun t ↦ x + t • w
    have hγ₀ : IsGeodesicCurveOnFrom (𝓡 2) γ₀ univ x w :=
      isGeodesicCurveOnFrom_add_smul x w
    have hγ : IsGeodesicCurveOn (𝓡 2) (F ∘ γ₀) univ :=
      hF_iso.isGeodesicCurveOn_comp hγ₀.isGeodesicCurveOn
    have hγ_from : IsGeodesicCurveOnFrom (𝓡 2) (F ∘ γ₀) univ (F x)
        (mfderiv (𝓡 2) (𝓡 2) F x w) := by
      refine ⟨hγ, mem_univ 0, ?_⟩
      have hinitial := congrArg (tangentMap (𝓡 2) (𝓡 2) F) hγ₀.initial_eq
      calc
        TotalSpace.mk' E2 ((F ∘ γ₀) 0) (curveVelocityWithin (𝓡 2) (F ∘ γ₀) univ 0) =
            curveVelocityLiftWithin (𝓡 2) (F ∘ γ₀) univ 0 :=
          (curveVelocityLiftWithin_apply (I := 𝓡 2) (F ∘ γ₀) univ 0).symm
        _ = tangentMap (𝓡 2) (𝓡 2) F (curveVelocityLiftWithin (𝓡 2) γ₀ univ 0) :=
          (tangentMap_curveVelocityLiftWithin (hF_iso.mdifferentiableAt (γ₀ 0))
            (hγ₀.isGeodesicCurveOn.mdifferentiableOn 0 (mem_univ 0))
            (uniqueDiffOn_univ 0 (mem_univ 0)).uniqueMDiffWithinAt).symm
        _ = tangentMap (𝓡 2) (𝓡 2) F (TotalSpace.mk' E2 x w) := by
          simpa only [curveVelocityLiftWithin_apply] using hinitial
        _ = TotalSpace.mk' E2 (F x) (mfderiv (𝓡 2) (𝓡 2) F x w) :=
          TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)
    have h1 := hγ_from.eq_maximalGeodesic_of_univ 1
    rw [riemannianExp_def]
    simpa [γ₀] using h1.symm
  -- Step 3: Orientation consistency on connected `E2`: replace `o` by `±o` so `F` preserves it.
  let oE : TauCeti.Manifold.Orientation (𝓡 2) E2 (Fin 2) :=
    TauCeti.Manifold.Orientation.model
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp)
  have hF_orient : ∃ o' : TauCeti.Manifold.Orientation (𝓡 2) M (Fin 2),
      ∀ x : E2, TauCeti.Manifold.Orientation.IsOrientationPreservingAt oE o' F x := by
    let Upos : Set E2 := {x | TauCeti.Manifold.Orientation.IsOrientationPreservingAt oE o F x}
    let Uneg : Set E2 := {x | TauCeti.Manifold.Orientation.IsOrientationReversingAt oE o F x}
    have hUpos_open : IsOpen Upos := isOpen_iff_eventually.mpr fun x hx ↦
      TauCeti.Manifold.Orientation.eventually_isOrientationPreservingAt
        (hF_smooth.contMDiffAt.of_le (by simp)) hx
    have hUneg_open : IsOpen Uneg := isOpen_iff_eventually.mpr fun x hx ↦
      TauCeti.Manifold.Orientation.eventually_isOrientationReversingAt
        (hF_smooth.contMDiffAt.of_le (by simp)) hx
    have hdisj : Disjoint Upos Uneg := Set.disjoint_left.mpr fun x hpos hneg ↦ by
      obtain ⟨e₁, he₁, hm₁⟩ :=
        (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff oE o F x).mp hpos
      obtain ⟨e₂, he₂, hm₂⟩ :=
        (TauCeti.Manifold.Orientation.isOrientationReversingAt_iff oE o F x).mp hneg
      have heq : e₁ = e₂ := ContinuousLinearEquiv.coe_injective (he₁.trans he₂.symm)
      rw [heq, hm₂] at hm₁
      exact Module.Ray.ne_neg_self (o.orientationAt (F x)) hm₁.symm
    have hcov : Upos ∪ Uneg = Set.univ := Set.eq_univ_of_forall fun x ↦
      (hF_loc x).isOrientationPreservingAt_or_isOrientationReversingAt (by simp) oE o
    have hUpos_clopen : IsClopen Upos := by
      refine ⟨?_, hUpos_open⟩
      rw [← isOpen_compl_iff]
      have hcompl : Uposᶜ = Uneg := by
        ext x
        constructor
        · intro hx
          rcases (Set.ext_iff.mp hcov x).mpr trivial with h | h
          · exact absurd h hx
          · exact h
        · intro hx hpos
          exact Set.disjoint_left.mp hdisj hpos hx
      rwa [hcompl]
    rcases (hF_loc 0).isOrientationPreservingAt_or_isOrientationReversingAt (by simp) oE o with
      h0 | h0
    · refine ⟨o, fun x ↦ ?_⟩
      have hsub : (Set.univ : Set E2) ⊆ Upos :=
        isPreconnected_univ.subset_isClopen hUpos_clopen ⟨0, trivial, h0⟩
      exact hsub (mem_univ x)
    · refine ⟨-o, fun x ↦ ?_⟩
      have hUneg_clopen : IsClopen Uneg := by
        refine ⟨?_, hUneg_open⟩
        rw [← isOpen_compl_iff]
        have hcompl : Unegᶜ = Upos := by
          ext x
          constructor
          · intro hx
            rcases (Set.ext_iff.mp hcov x).mpr trivial with h | h
            · exact h
            · exact absurd h hx
          · intro hx hneg
            exact Set.disjoint_left.mp hdisj hx hneg
        rwa [hcompl]
      have hsub : (Set.univ : Set E2) ⊆ Uneg :=
        isPreconnected_univ.subset_isClopen hUneg_clopen ⟨0, trivial, h0⟩
      exact (TauCeti.Manifold.Orientation.isOrientationPreservingAt_neg_right oE o F x).mpr
        (hsub (mem_univ x))
  obtain ⟨o', hF_pres⟩ := hF_orient
  -- Step 4: Every fiber pair differs by a global translation symmetry of `F`.
  have hF_trans : ∀ {x₁ x₂ : E2}, F x₁ = F x₂ → ∀ y : E2,
      F (y + (x₂ - x₁)) = F y := by
    intro x₁ x₂ h12
    obtain ⟨L₁, hL₁⟩ := hF_iso.exists_linearIsometryEquiv_eq_mfderiv x₁
    obtain ⟨L₂, hL₂⟩ := hF_iso.exists_linearIsometryEquiv_eq_mfderiv x₂
    let A : E2 ≃ₗᵢ[ℝ] E2 :=
      (modelTangentIsom x₁).trans
        (L₁.trans ((tangentCast h12).trans (L₂.symm.trans (modelTangentIsom x₂).symm)))
    let γ : E2 → E2 := fun y ↦ x₂ + A (y - x₁)
    have hF_γ : ∀ y : E2, F (γ y) = F y := by
      intro y
      have hA_apply :
          L₂ (modelTangentIsom x₂ (A (y - x₁))) =
            tangentCast h12 (L₁ (modelTangentIsom x₁ (y - x₁))) := by
        simp [A]
      calc F (γ y) = F (x₂ + A (y - x₁)) := rfl
        _ = riemannianExp (𝓡 2) M (F x₂)
              (mfderiv (𝓡 2) (𝓡 2) F x₂ (modelTangentIsom x₂ (A (y - x₁)))) :=
              hF_add _ _
        _ = riemannianExp (𝓡 2) M (F x₂) (L₂ (modelTangentIsom x₂ (A (y - x₁)))) := by
              rw [← hL₂]
        _ = riemannianExp (𝓡 2) M (F x₂)
              (tangentCast h12 (L₁ (modelTangentIsom x₁ (y - x₁)))) := by
              rw [hA_apply]
        _ = riemannianExp (𝓡 2) M (F x₁) (L₁ (modelTangentIsom x₁ (y - x₁))) :=
              riemannianExp_tangentCast h12 _
        _ = riemannianExp (𝓡 2) M (F x₁)
              (mfderiv (𝓡 2) (𝓡 2) F x₁ (modelTangentIsom x₁ (y - x₁))) := by
              rw [hL₁]
        _ = F (x₁ + (y - x₁)) := (hF_add x₁ (y - x₁)).symm
        _ = F y := by rw [add_sub_cancel]
    have hdet_pos : 0 < LinearMap.det A.toLinearMap := by
      have hpres₁ : _root_.Orientation.map (Fin 2) L₁.toLinearEquiv (oE.orientationAt x₁) =
          o'.orientationAt (F x₁) :=
        (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
          oE o' F x₁ L₁.toContinuousLinearEquiv (by ext v; exact hL₁ v)).mp (hF_pres x₁)
      have hpres₂ : _root_.Orientation.map (Fin 2) L₂.toLinearEquiv (oE.orientationAt x₂) =
          o'.orientationAt (F x₂) :=
        (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
          oE o' F x₂ L₂.toContinuousLinearEquiv (by ext v; exact hL₂ v)).mp (hF_pres x₂)
      let ω₀ : _root_.Orientation ℝ E2 (Fin 2) :=
        _root_.Orientation.map (Fin 2) (modelTangentIsom x₁).symm.toLinearEquiv
          (oE.orientationAt x₁)
      have hmapA : _root_.Orientation.map (Fin 2) A.toLinearEquiv ω₀ = ω₀ := by
        have htrans : A.toLinearEquiv =
            (modelTangentIsom x₁).toLinearEquiv.trans
              (L₁.toLinearEquiv.trans
                ((tangentCast h12).toLinearEquiv.trans
                  (L₂.toLinearEquiv.symm.trans (modelTangentIsom x₂).symm.toLinearEquiv))) :=
          rfl
        rw [htrans, _root_.Orientation.map_trans, _root_.Orientation.map_trans,
          _root_.Orientation.map_trans, _root_.Orientation.map_trans]
        have hstep0 :
            _root_.Orientation.map (Fin 2) (modelTangentIsom x₁).toLinearEquiv ω₀ =
              oE.orientationAt x₁ := by
          change _root_.Orientation.map (Fin 2) (modelTangentIsom x₁).toLinearEquiv
            (_root_.Orientation.map (Fin 2) (modelTangentIsom x₁).toLinearEquiv.symm
              (oE.orientationAt x₁)) = oE.orientationAt x₁
          rw [← _root_.Orientation.map_symm]
          exact Equiv.apply_symm_apply _ _
        change _root_.Orientation.map (Fin 2) (modelTangentIsom x₂).symm.toLinearEquiv
          (_root_.Orientation.map (Fin 2) L₂.toLinearEquiv.symm
            (_root_.Orientation.map (Fin 2) (tangentCast h12).toLinearEquiv
              (_root_.Orientation.map (Fin 2) L₁.toLinearEquiv
                (_root_.Orientation.map (Fin 2) (modelTangentIsom x₁).toLinearEquiv ω₀)))) = ω₀
        rw [hstep0, hpres₁, orientation_map_tangentCast o' h12, ← hpres₂,
          ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]
        dsimp only [ω₀]
        rw [TauCeti.Manifold.Orientation.orientationAt_eq_orientationAt oE x₂ x₁]
        rfl
      exact (_root_.Orientation.map_eq_iff_det_pos ω₀ A.toLinearEquiv (by simp)).mp hmapA
    have hA_refl : A = LinearIsometryEquiv.refl ℝ E2 := by
      by_contra hne
      obtain ⟨y₀, hy₀⟩ :=
        surjective_id_sub_of_det_pos_of_ne_refl A hdet_pos hne (x₂ - A x₁)
      have hfix : γ y₀ = y₀ := by
        have h1 : y₀ - A y₀ = x₂ - A x₁ := by simpa using hy₀
        change x₂ + A (y₀ - x₁) = y₀
        rw [map_sub]
        have : x₂ + (A y₀ - A x₁) = (x₂ - A x₁) + A y₀ := by abel
        rw [this, ← h1]
        abel
      have hγ_has : HasFDerivAt γ A.toContinuousLinearMap y₀ := by
        have hsub : HasFDerivAt (fun y : E2 ↦ y - x₁) (ContinuousLinearMap.id ℝ E2) y₀ :=
          (hasFDerivAt_id y₀).sub_const x₁
        have hA' : HasFDerivAt (fun y : E2 ↦ A (y - x₁)) A.toContinuousLinearMap y₀ := by
          have h1 := A.toContinuousLinearMap.hasFDerivAt.comp y₀ hsub
          rw [ContinuousLinearMap.comp_id] at h1
          exact h1
        exact hA'.const_add x₂
      have hcomp_eq :
          mfderiv (𝓡 2) (𝓡 2) (F ∘ γ) y₀ = mfderiv (𝓡 2) (𝓡 2) F y₀ := by
        have hfun : F ∘ γ = F := funext hF_γ
        rw [hfun]
      have hchain : mfderiv (𝓡 2) (𝓡 2) (F ∘ γ) y₀ =
          (mfderiv (𝓡 2) (𝓡 2) F (γ y₀)).comp (mfderiv (𝓡 2) (𝓡 2) γ y₀) :=
        mfderiv_comp y₀ (hF_iso.mdifferentiableAt (γ y₀))
          hγ_has.differentiableAt.mdifferentiableAt
      rw [hchain, hfix, mfderiv_eq_fderiv, hγ_has.fderiv] at hcomp_eq
      apply hne
      ext1 v
      have hv := congrArg (fun L ↦ L v) hcomp_eq
      exact hF_iso.mfderiv_injective y₀ hv
    intro y
    have hy := hF_γ y
    dsimp only [γ] at hy
    rw [hA_refl] at hy
    change F (x₂ + (y - x₁)) = F y at hy
    have heq : x₂ + (y - x₁) = y + (x₂ - x₁) := by abel
    rwa [heq] at hy
  -- Step 5: Define the period lattice `Λ = F⁻¹{p}` and prove discreteness and cocompactness.
  have hF_zero : F 0 = p := by simp [F, riemannianExp_zero]
  have hF_eq_iff : ∀ x y : E2, F x = F y ↔ F (x - y) = p := by
    intro x y
    constructor
    · intro hxy
      have := hF_trans hxy.symm 0
      simpa [hF_zero] using this
    · intro hsub
      have h2 := hF_trans (hF_zero.trans hsub.symm) y
      have heq2 : y + (x - y - 0) = x := by abel
      rwa [heq2] at h2
  let Λ : AddSubgroup E2 :=
    { carrier := {v : E2 | F v = p}
      zero_mem' := hF_zero
      add_mem' := fun {a b} ha hb ↦ by
        have h := hF_trans (hF_zero.trans hb.symm) a
        rw [sub_zero] at h
        exact h.trans ha
      neg_mem' := fun {a} ha ↦ by
        have := (hF_eq_iff 0 a).mp (hF_zero.trans ha.symm)
        simpa using this }
  have hF_eq_iff_mem : ∀ x y : E2, F x = F y ↔ x - y ∈ Λ := hF_eq_iff
  obtain ⟨r, hr, hnorm_ball⟩ := exists_isNormalDomain_ball (I := 𝓡 2) p
  have hdisc : ∀ v ∈ Λ, v ≠ 0 → r ≤ ‖v‖ := by
    intro v hvΛ hvne
    by_contra hlt
    push Not at hlt
    have hv_ball : ι v ∈ Metric.ball (0 : TangentSpace (𝓡 2) p) r := by
      simpa [Metric.mem_ball, dist_eq_norm, ι.norm_map] using hlt
    have h0_ball : (0 : TangentSpace (𝓡 2) p) ∈ Metric.ball (0 : TangentSpace (𝓡 2) p) r :=
      Metric.mem_ball_self hr
    have heq : ι v = 0 :=
      hnorm_ball.injOn hv_ball h0_ball (hvΛ.trans (riemannianExp_zero (I := 𝓡 2) p).symm)
    exact hvne (ι.injective (heq.trans (map_zero ι).symm))
  -- Open cover `{F '' ball 0 n}` of compact `M` yields a finite covering radius `R`.
  have hcov_M : (Set.univ : Set M) ⊆ ⋃ n : ℕ, F '' Metric.ball (0 : E2) (n + 1 : ℝ) := by
    intro q _
    obtain ⟨v, rfl⟩ := hF_surj q
    obtain ⟨n, hn⟩ := exists_nat_gt ‖v‖
    refine Set.mem_iUnion.mpr ⟨n, v, ?_, rfl⟩
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℕ ↦ F '' Metric.ball (0 : E2) (n + 1 : ℝ))
    (fun n ↦ hF_loc.isOpenMap _ Metric.isOpen_ball) hcov_M
  let N : ℕ := s.sup id
  let R : ℝ := (N : ℝ) + 1
  have hR : 0 < R := by positivity
  have hcoc : ∀ x : E2, ∃ v ∈ Λ, ‖x - v‖ < R := by
    intro x
    have hmem := hs (mem_univ (F x))
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨n, hns, z, hz_ball, hz_eq⟩ := hmem
    have hle : n ≤ N := Finset.le_sup (f := id) hns
    have hzR : ‖z‖ < R := by
      simp only [Metric.mem_ball, dist_zero_right] at hz_ball
      have hcast : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hle
      dsimp [R]; linarith
    refine ⟨x - z, (hF_eq_iff_mem x z).mp hz_eq.symm, ?_⟩
    simpa [sub_sub_cancel] using hzR
  -- Step 6: Linearize `Λ` to `stdLattice2` and descend `F ∘ T` to `StdTorus2 ≃ₘ^∞ M`.
  obtain ⟨T, hT⟩ := exists_linearEquiv_preimage_eq_stdLattice2 Λ hr hR hdisc hcoc
  let G : E2 → M := F ∘ T
  have hG_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ G := hF_smooth.comp T.contDiff.contMDiff
  have hG_surj : Function.Surjective G := hF_surj.comp T.surjective
  have hG_loc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ G := by
    intro x
    obtain ⟨L, hL⟩ := hF_inv (T x)
    let eT : TangentSpace (𝓡 2) x ≃L[ℝ] TangentSpace (𝓡 2) (T x) := T
    refine isLocalDiffeomorphAt_of_mfderiv_eq hG_smooth.contMDiffOn isOpen_univ (mem_univ x)
      (by simp [ModelWithCorners.IsInteriorPoint]) (by simp) (e := eT.trans L) ?_
    have hchain := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 2) x
      (hF_smooth.mdifferentiableAt (by simp))
      ((T.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    have hTd : mfderiv (𝓡 2) (𝓡 2) T x = (T : E2 →L[ℝ] E2) := by
      rw [mfderiv_eq_fderiv]; exact T.toContinuousLinearMap.fderiv
    change L.toContinuousLinearMap.comp (T : E2 →L[ℝ] E2) =
      mfderiv (𝓡 2) (𝓡 2) (F ∘ T) x
    rw [hchain, hTd, hL]
    ext v; rfl
  have hG_iff : ∀ x y : E2, G x = G y ↔
      (_root_.Quotient.mk (AddAction.orbitRel stdLattice2 E2) x =
        _root_.Quotient.mk (AddAction.orbitRel stdLattice2 E2) y) := by
    intro x y
    rw [stdLattice2.orbitRelQuotient_mk_eq_mk_iff]
    change F (T x) = F (T y) ↔ x - y ∈ stdLattice2
    rw [hF_eq_iff_mem, ← map_sub, hT]
  let ψfun : StdTorus2 → M :=
    _root_.Quotient.lift G (fun x y hxy ↦ (hG_iff x y).mpr (_root_.Quotient.sound hxy))
  have hψ_comp :
      ∀ x : E2, ψfun (_root_.Quotient.mk (AddAction.orbitRel stdLattice2 E2) x) = G x :=
    fun _ ↦ rfl
  have hψ_bij : Function.Bijective ψfun := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := _root_.Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := _root_.Quotient.exists_rep b
      exact (hG_iff x y).mp hab
    · intro q
      obtain ⟨x, rfl⟩ := hG_surj q
      exact ⟨_root_.Quotient.mk _ x, rfl⟩
  let e : StdTorus2 ≃ M := Equiv.ofBijective ψfun hψ_bij
  have he_comp :
      (e : StdTorus2 → M) ∘ _root_.Quotient.mk (AddAction.orbitRel stdLattice2 E2) = G :=
    funext hψ_comp
  have he_symm_comp : (e.symm : M → StdTorus2) ∘ G =
      _root_.Quotient.mk (AddAction.orbitRel stdLattice2 E2) := by
    funext x
    exact e.symm_apply_eq.mpr (hψ_comp x).symm
  have hπ_loc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞
      (_root_.Quotient.mk (AddAction.orbitRel stdLattice2 E2)) :=
    TauCeti.isLocalDiffeomorph_addQuotientMk
  have he_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ e :=
    (hπ_loc.contMDiff_comp_iff _root_.Quotient.mk_surjective le_rfl).mp
      (he_comp.symm ▸ hG_smooth)
  have he_symm_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ e.symm :=
    (hG_loc.contMDiff_comp_iff hG_surj le_rfl).mp (he_symm_comp.symm ▸ hπ_loc.contMDiff)
  let Φ : StdTorus2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M :=
    { toEquiv := e
      contMDiff_toFun := he_smooth
      contMDiff_invFun := he_symm_smooth }
  exact ⟨Φ.symm⟩

end Manifold
