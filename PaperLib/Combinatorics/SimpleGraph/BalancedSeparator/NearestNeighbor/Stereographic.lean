/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.Sphere.Cap

import PaperLib.Geometry.Convex.Tverberg
import PaperLib.Geometry.Sphere.LinearIsometry

/-!
# K-Ply Ball Families, Stereographic Projection, and Möbius Conformal Centering

This module develops the conformal sphere-mapping infrastructure for the
Miller–Teng–Thurston–Vavasis geometric separator theory in `ℝ^d` (`d ≥ 1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ball-ply predicate (`PaperLib.SimpleGraph.HasBallPly`)**: upper bound `K` on the number of
   open balls `B(p i, r i)` covering any point `x ∈ ℝ^d`, with `Finset.filter` and injective
   restriction lemmas.
2. **Inverse stereographic projection and Möbius radial dilation
   (`PaperLib.SimpleGraph.invStereographic`, `PaperLib.SimpleGraph.mobiusDilation`)**:
   explicit coordinate maps `Π : ℝ^d → S^d \ {N}` and `Ψ_λ : S^d → S^d`, continuity,
   bijectivity with explicit inverses, and open-ball / open-spherical-cap transport.
3. **Conformal centering (`PaperLib.SimpleGraph.exists_conformal_centerpoint_map`)**: combining
   Rado's affine centerpoint theorem (`Convex.exists_mem_convexHull_isCenterpoint`) with orthogonal
   pole alignment (`LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq`) and Möbius
   radial dilation to obtain a continuous injective conformal map `T : ℝ^d → S^d` with centerpoint
   depth `|I| / (d + 2)` around `0 ∈ ℝ^{d + 1}`.

## Main declarations

* `PaperLib.SimpleGraph.HasBallPly`: `K`-ply predicate for open Euclidean ball families.
* `PaperLib.SimpleGraph.euclideanSnoc`, `PaperLib.SimpleGraph.euclideanInit`,
  `PaperLib.SimpleGraph.northPole`: Euclidean split coordinates and north pole.
* `PaperLib.SimpleGraph.invStereographic`, `PaperLib.SimpleGraph.stereographic`,
  `PaperLib.SimpleGraph.mobiusDilationDenom`, `PaperLib.SimpleGraph.mobiusDilation`: conformal
  sphere maps and open-cap transport.
* `PaperLib.SimpleGraph.exists_conformal_centerpoint_map`: conformal centering on `S^d`.

## References

* G. L. Miller, S.-H. Teng, W. P. Thurston, and S. A. Vavasis, "Separators for sphere-packings
  and nearest neighbor graphs", *Journal of the ACM* **44** (1997), no. 1, 1–29,
  `doi:10.1145/256292.256294`.
* R. Rado, "A theorem on general measure", *Journal of the London Mathematical Society*
  **s1-21** (1946), no. 4, 291–300, `doi:10.1112/jlms/s1-21.4.291`.
-/

public section

open scoped BigOperators Finset InnerProductSpace

namespace PaperLib.SimpleGraph

/-! ### 1. K-Ply Ball Families and Euclidean Split Coordinates -/

section BallPly

/-- A finite indexed family of open Euclidean balls `{B(p i, r i)}_{i ∈ I}` in `ℝ^d` has **ply at
most `K`** if every point `x ∈ ℝ^d` belongs to at most `K` of the open balls. -/
@[expose] def HasBallPly {d : ℕ} {I : Type*}
    (p : I → EuclideanSpace ℝ (Fin d)) (r : I → ℝ) (K : ℕ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), Set.ncard {i : I | x ∈ Metric.ball (p i) (r i)} ≤ K

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasBallPly`. -/
lemma hasBallPly_def {d : ℕ} {I : Type*}
    (p : I → EuclideanSpace ℝ (Fin d)) (r : I → ℝ) (K : ℕ) :
    HasBallPly p r K =
      ∀ x : EuclideanSpace ℝ (Fin d), Set.ncard {i : I | x ∈ Metric.ball (p i) (r i)} ≤ K :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.HasBallPly` via `Finset.card`. -/
theorem hasBallPly_iff_card_filter {d : ℕ} {I : Type*} [Fintype I]
    {p : I → EuclideanSpace ℝ (Fin d)} {r : I → ℝ} {K : ℕ} :
    HasBallPly p r K ↔
      ∀ x : EuclideanSpace ℝ (Fin d),
        by classical exact #{i : I | x ∈ Metric.ball (p i) (r i)} ≤ K := by
  classical
  refine forall_congr' fun x ↦ ?_
  simp only [← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_univ, true_and]

/-- Restricting a `K`-ply ball family along an injective reindexing preserves ply at most `K`. -/
theorem HasBallPly.comp_injective {d : ℕ} {I J : Type*} [Finite I]
    {p : I → EuclideanSpace ℝ (Fin d)} {r : I → ℝ} {K : ℕ} (h : HasBallPly p r K)
    {ι : J → I} (hι : Function.Injective ι) :
    HasBallPly (p ∘ ι) (r ∘ ι) K := by
  intro x
  have himg : ι '' {j : J | x ∈ Metric.ball (p (ι j)) (r (ι j))} ⊆
      {i : I | x ∈ Metric.ball (p i) (r i)} := by
    rintro _ ⟨j, hj, rfl⟩
    exact hj
  have hfin : {i : I | x ∈ Metric.ball (p i) (r i)}.Finite := Set.toFinite _
  rw [← Set.ncard_image_of_injective _ hι]
  exact (Set.ncard_le_ncard himg hfin).trans (h x)

end BallPly

section SplitCoords

/-- Embeds `(y', y_{d+1}) ∈ ℝ^d × ℝ` as a vector in `EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def euclideanSnoc {d : ℕ} (y' : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ y' i) t)

/-- Extracts the first `d` coordinates of `y ∈ ℝ^{d + 1}` as a vector in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanInit {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Fin.init (fun i : Fin (d + 1) ↦ y i))

/-- The north pole `(0, 1) ∈ S^d ⊆ ℝ^{d + 1}`. -/
noncomputable def northPole (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  euclideanSnoc 0 1

@[simp]
private lemma euclideanSnoc_castSucc {d : ℕ} (y' : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    euclideanSnoc y' t i.castSucc = y' i := by
  simp [euclideanSnoc, Fin.snoc_castSucc]

@[simp]
private lemma euclideanSnoc_last {d : ℕ} (y' : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    euclideanSnoc y' t (Fin.last d) = t := by
  simp [euclideanSnoc, Fin.snoc_last]

@[simp]
private lemma euclideanInit_apply {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    euclideanInit y i = y i.castSucc := by
  simp [euclideanInit, Fin.init]

@[simp]
private lemma euclideanSnoc_init_last {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) :
    euclideanSnoc (euclideanInit y) (y (Fin.last d)) = y := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j; simp

@[simp]
private lemma euclideanInit_snoc {d : ℕ} (y' : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    euclideanInit (euclideanSnoc y' t) = y' := by
  ext i; simp

private lemma norm_sq_euclideanSpace {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_euclideanSnoc {d : ℕ} (y' : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖euclideanSnoc y' t‖ ^ 2 = ‖y'‖ ^ 2 + t ^ 2 := by
  rw [norm_sq_euclideanSpace, Fin.sum_univ_castSucc, norm_sq_euclideanSpace]
  simp

private lemma norm_sq_eq_euclideanInit_add_last {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖y‖ ^ 2 = ‖euclideanInit y‖ ^ 2 + (y (Fin.last d)) ^ 2 := by
  have hy := norm_sq_euclideanSnoc (euclideanInit y) (y (Fin.last d))
  rwa [euclideanSnoc_init_last] at hy

private lemma inner_euclideanSpace {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, u i * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_euclideanSnoc {d : ℕ} (y' z' : EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    ⟪euclideanSnoc y' t, euclideanSnoc z' s⟫_ℝ = ⟪y', z'⟫_ℝ + t * s := by
  rw [inner_euclideanSpace, Fin.sum_univ_castSucc, inner_euclideanSpace]
  simp

private lemma inner_eq_euclideanInit_add_last {d : ℕ}
    (y z : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪y, z⟫_ℝ = ⟪euclideanInit y, euclideanInit z⟫_ℝ + y (Fin.last d) * z (Fin.last d) := by
  have hyz := inner_euclideanSnoc (euclideanInit y) (euclideanInit z)
    (y (Fin.last d)) (z (Fin.last d))
  rwa [euclideanSnoc_init_last, euclideanSnoc_init_last] at hyz

private lemma northPole_mem_sphere (d : ℕ) :
    northPole d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖northPole d‖ ^ 2 = 1 := by
    rw [northPole, norm_sq_euclideanSnoc, norm_zero, sq, mul_zero, zero_add, one_pow]
  nlinarith [norm_nonneg (northPole d)]

private lemma continuous_euclideanSnoc {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ euclideanSnoc p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simpa [Fin.snoc_last] using continuous_snd
  · intro j
    simp_rw [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp
      (continuous_fst : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1))

private lemma continuous_euclideanInit {d : ℕ} :
    Continuous (euclideanInit (d := d)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  simpa [Fin.init] using PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) i.castSucc

end SplitCoords

/-! ### 2. Inverse Stereographic Projection, Möbius Radial Dilation, and Cap Transport -/

section StereographicMobius

/-- Inverse stereographic projection `Π : ℝ^d → S^d \ {N}`, defined by
`Π(x) = (2 x / (‖x‖^2 + 1), (‖x‖^2 - 1) / (‖x‖^2 + 1))`. -/
noncomputable def invStereographic {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  euclideanSnoc ((2 / (‖x‖ ^ 2 + 1)) • x) ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1))

/-- Explicit inverse of `invStereographic`, mapping `S^d \ {N}` to `ℝ^d` via
`y ↦ (1 - y_{d+1})⁻¹ • y'`. -/
noncomputable def stereographic {d : ℕ} (y : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  (1 - y (Fin.last d))⁻¹ • euclideanInit y

/-- Positive denominator `D_λ(y) = (1 + λ^2) + (λ^2 - 1) y_{d+1}` of the Möbius radial
dilation `Ψ_λ`. -/
noncomputable def mobiusDilationDenom {d : ℕ} (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (1 + lam ^ 2) + (lam ^ 2 - 1) * y (Fin.last d)

/-- Möbius radial dilation `Ψ_λ : ℝ^{d+1} → ℝ^{d+1}` preserving the unit sphere `S^d` for
`λ > 0`. -/
noncomputable def mobiusDilation {d : ℕ} (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  euclideanSnoc ((2 * lam / mobiusDilationDenom lam y) • euclideanInit y)
    ((lam ^ 2 * (1 + y (Fin.last d)) - (1 - y (Fin.last d))) / mobiusDilationDenom lam y)

/-- Definitional unfolding of `PaperLib.SimpleGraph.invStereographic`. -/
lemma invStereographic_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    invStereographic x =
      euclideanSnoc ((2 / (‖x‖ ^ 2 + 1)) • x) ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)) := by rfl

/-- Definitional unfolding of `PaperLib.SimpleGraph.mobiusDilationDenom`. -/
lemma mobiusDilationDenom_def {d : ℕ} (lam : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    mobiusDilationDenom lam y = (1 + lam ^ 2) + (lam ^ 2 - 1) * y (Fin.last d) := by rfl

/-- Definitional unfolding of `PaperLib.SimpleGraph.mobiusDilation`. -/
lemma mobiusDilation_def {d : ℕ} (lam : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    mobiusDilation lam y =
      euclideanSnoc ((2 * lam / mobiusDilationDenom lam y) • euclideanInit y)
        ((lam ^ 2 * (1 + y (Fin.last d)) - (1 - y (Fin.last d))) /
          mobiusDilationDenom lam y) := by rfl

/-- `invStereographic` is continuous on `ℝ^d`. -/
theorem continuous_invStereographic {d : ℕ} :
    Continuous (invStereographic (d := d)) := by
  refine continuous_euclideanSnoc.comp (Continuous.prodMk ?_ ?_)
  · exact (continuous_const.div (continuous_norm.pow 2 |>.add continuous_const)
      (fun x ↦ (by positivity : 0 < ‖x‖ ^ 2 + 1).ne')).smul continuous_id
  · exact ((continuous_norm.pow 2 |>.sub continuous_const).div
      (continuous_norm.pow 2 |>.add continuous_const)
      (fun x ↦ (by positivity : 0 < ‖x‖ ^ 2 + 1).ne'))

/-- Every point `Π(x)` lies on the unit sphere `S^d` and avoids the north pole `N`. -/
theorem invStereographic_mem_sphere_diff_northPole {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    invStereographic x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 \ {northPole d} := by
  have hden : 0 < ‖x‖ ^ 2 + 1 := by positivity
  refine ⟨mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
  · have hsq : ‖invStereographic x‖ ^ 2 = 1 := by
      rw [invStereographic_def, norm_sq_euclideanSnoc, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      field_simp [hden.ne']
      ring
    nlinarith [norm_nonneg (invStereographic x)]
  · intro heq
    have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.last d)) heq
    simp only [invStereographic_def, northPole, euclideanSnoc_last] at hlast
    have : ‖x‖ ^ 2 - 1 = ‖x‖ ^ 2 + 1 := by
      calc ‖x‖ ^ 2 - 1 = ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)) * (‖x‖ ^ 2 + 1) := by
            field_simp [hden.ne']
        _ = 1 * (‖x‖ ^ 2 + 1) := by rw [hlast]
        _ = ‖x‖ ^ 2 + 1 := one_mul _
    linarith

/-- Left inverse `stereographic (invStereographic x) = x`. -/
theorem stereographic_invStereographic {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    stereographic (invStereographic x) = x := by
  have hden : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [stereographic, invStereographic_def, euclideanInit_snoc, euclideanSnoc_last, smul_smul]
  have hscalar : (1 - (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1))⁻¹ * (2 / (‖x‖ ^ 2 + 1)) = 1 := by
    field_simp [hden]
    ring
  rw [hscalar, one_smul]

/-- Right inverse `invStereographic (stereographic y) = y` for `y ∈ S^d \ {N}`. -/
theorem invStereographic_stereographic {d : ℕ} {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 \ {northPole d}) :
    invStereographic (stereographic y) = y := by
  have hnorm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy.1
  have hsq : ‖euclideanInit y‖ ^ 2 + (y (Fin.last d)) ^ 2 = 1 := by
    rw [← norm_sq_eq_euclideanInit_add_last, hnorm, one_pow]
  have hlast_le : y (Fin.last d) ≤ 1 := by
    nlinarith [sq_nonneg (norm (euclideanInit y))]
  have hlast_lt : y (Fin.last d) < 1 := by
    refine lt_of_le_of_ne hlast_le fun heq ↦ hy.2 ?_
    have hinit0 : ‖euclideanInit y‖ = 0 := by
      have : ‖euclideanInit y‖ ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp this
    rw [← euclideanSnoc_init_last y, norm_eq_zero.mp hinit0, heq, northPole]
    exact Set.mem_singleton _
  have h1m : 0 < 1 - y (Fin.last d) := sub_pos.mpr hlast_lt
  have hinit_sq : ‖euclideanInit y‖ ^ 2 = (1 - y (Fin.last d)) * (1 + y (Fin.last d)) := by
    linarith
  have hx_sq : ‖stereographic y‖ ^ 2 = (1 + y (Fin.last d)) / (1 - y (Fin.last d)) := by
    rw [stereographic, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1m.le), mul_pow,
      inv_pow, hinit_sq]
    field_simp [h1m.ne']
  have hden : ‖stereographic y‖ ^ 2 + 1 = 2 / (1 - y (Fin.last d)) := by
    rw [hx_sq]; field_simp [h1m.ne']; ring
  have hnum : ‖stereographic y‖ ^ 2 - 1 = 2 * y (Fin.last d) / (1 - y (Fin.last d)) := by
    rw [hx_sq]; field_simp [h1m.ne']; ring
  nth_rw 2 [← euclideanSnoc_init_last y]
  rw [invStereographic_def, hnum, hden]
  congr 1
  · rw [stereographic, smul_smul]
    have hsc : (2 / (2 / (1 - y (Fin.last d)))) * (1 - y (Fin.last d))⁻¹ = 1 := by
      field_simp [h1m.ne']
    rw [hsc, one_smul]
  · field_simp [h1m.ne']

/-- `invStereographic` is a bijection from `ℝ^d` onto `S^d \ {N}`. -/
theorem invStereographic_bijOn (d : ℕ) :
    Set.BijOn (invStereographic (d := d)) Set.univ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 \ {northPole d}) := by
  refine ⟨fun x _ ↦ invStereographic_mem_sphere_diff_northPole x, ?_, ?_⟩
  · intro x₁ _ x₂ _ h
    simpa [stereographic_invStereographic] using congrArg stereographic h
  · intro y hy
    exact ⟨stereographic y, Set.mem_univ _, invStereographic_stereographic hy⟩

/-- Lower bound `D_λ(y) ≥ 2 * min 1 (λ^2) > 0` for every `y ∈ S^d` and `λ > 0`. -/
theorem mobiusDilationDenom_ge {d : ℕ} {lam : ℝ} (_hlam : 0 < lam)
    {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    2 * min 1 (lam ^ 2) ≤ mobiusDilationDenom lam y := by
  have hnorm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have hsq : ‖euclideanInit y‖ ^ 2 + (y (Fin.last d)) ^ 2 = 1 := by
    rw [← norm_sq_eq_euclideanInit_add_last, hnorm, one_pow]
  have hy_abs : (y (Fin.last d)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (norm (euclideanInit y))]
  have hy_ge : -1 ≤ y (Fin.last d) := by nlinarith
  have hy_le : y (Fin.last d) ≤ 1 := by nlinarith
  have h1p : 0 ≤ 1 + y (Fin.last d) := by linarith
  have h1m : 0 ≤ 1 - y (Fin.last d) := by linarith
  have hrew : mobiusDilationDenom lam y =
      lam ^ 2 * (1 + y (Fin.last d)) + 1 * (1 - y (Fin.last d)) := by
    rw [mobiusDilationDenom_def]; ring
  rw [hrew]
  calc 2 * min 1 (lam ^ 2)
      = min 1 (lam ^ 2) * ((1 + y (Fin.last d)) + (1 - y (Fin.last d))) := by ring
    _ = min 1 (lam ^ 2) * (1 + y (Fin.last d)) + min 1 (lam ^ 2) * (1 - y (Fin.last d)) := by ring
    _ ≤ lam ^ 2 * (1 + y (Fin.last d)) + 1 * (1 - y (Fin.last d)) :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) h1p)
          (mul_le_mul_of_nonneg_right (min_le_left _ _) h1m)

/-- Strict positivity of `mobiusDilationDenom lam y` for `lam > 0` and `y ∈ S^d`. -/
theorem mobiusDilationDenom_pos {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    0 < mobiusDilationDenom lam y := by
  have hmin : 0 < 2 * min 1 (lam ^ 2) := by positivity
  exact lt_of_lt_of_le hmin (mobiusDilationDenom_ge hlam hy)

/-- `mobiusDilation lam` maps `S^d` into `S^d`. -/
theorem mobiusDilation_mem_sphere {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    mobiusDilation lam y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
  have hden := mobiusDilationDenom_pos hlam hy
  have hnorm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have hinit_sq : ‖euclideanInit y‖ ^ 2 = (1 + y (Fin.last d)) * (1 - y (Fin.last d)) := by
    have hsq : ‖euclideanInit y‖ ^ 2 + (y (Fin.last d)) ^ 2 = 1 := by
      rw [← norm_sq_eq_euclideanInit_add_last, hnorm, one_pow]
    linarith
  have hden_eq : mobiusDilationDenom lam y =
      lam ^ 2 * (1 + y (Fin.last d)) + (1 - y (Fin.last d)) := by
    rw [mobiusDilationDenom_def]; ring
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖mobiusDilation lam y‖ ^ 2 = 1 := by
    rw [mobiusDilation_def, norm_sq_euclideanSnoc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnum : (2 * lam / mobiusDilationDenom lam y) ^ 2 * ‖euclideanInit y‖ ^ 2 +
        ((lam ^ 2 * (1 + y (Fin.last d)) - (1 - y (Fin.last d))) /
          mobiusDilationDenom lam y) ^ 2 = 1 := by
      rw [hinit_sq, div_pow, div_pow]
      field_simp [hden.ne']
      rw [hden_eq]
      ring
    exact hnum
  nlinarith [norm_nonneg (mobiusDilation lam y)]

/-- `mobiusDilation lam` is continuous on the unit sphere `S^d` for `lam > 0`. -/
theorem continuousOn_mobiusDilation {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (mobiusDilation (d := d) lam)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have hden_cont : Continuous (mobiusDilationDenom (d := d) lam) := by
    unfold mobiusDilationDenom
    exact continuous_const.add (continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)))
  have hcont_at : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ContinuousAt (mobiusDilation (d := d) lam) y := by
    intro y hy
    have hne : mobiusDilationDenom lam y ≠ 0 := (mobiusDilationDenom_pos hlam hy).ne'
    refine (continuous_euclideanSnoc.continuousAt.comp (ContinuousAt.prodMk ?_ ?_))
    · exact ((continuousAt_const.div hden_cont.continuousAt hne).smul
        continuous_euclideanInit.continuousAt)
    · have hlast : ContinuousAt
          (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z (Fin.last d)) y :=
        (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).continuousAt
      exact (((continuousAt_const.mul (continuousAt_const.add hlast)).sub
        (continuousAt_const.sub hlast)).div hden_cont.continuousAt hne)
  exact fun y hy ↦ (hcont_at y hy).continuousWithinAt

/-- Inversion identity `mobiusDilation lam⁻¹ (mobiusDilation lam y) = y` for `y ∈ S^d` and
`lam > 0`. -/
theorem mobiusDilation_inv_mobiusDilation {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    mobiusDilation lam⁻¹ (mobiusDilation lam y) = y := by
  have hden : mobiusDilationDenom lam y ≠ 0 := (mobiusDilationDenom_pos hlam hy).ne'
  set D := mobiusDilationDenom lam y
  set z := mobiusDilation lam y
  have hz_last : z (Fin.last d) =
      (lam ^ 2 * (1 + y (Fin.last d)) - (1 - y (Fin.last d))) / D := by
    simp [z, mobiusDilation_def, D]
  have hz_init : euclideanInit z = (2 * lam / D) • euclideanInit y := by
    simp [z, mobiusDilation_def, D]
  have hD_eq : D = lam ^ 2 * (1 + y (Fin.last d)) + (1 - y (Fin.last d)) := by
    simp [D, mobiusDilationDenom_def]; ring
  have h1pz : 1 + z (Fin.last d) = 2 * lam ^ 2 * (1 + y (Fin.last d)) / D := by
    rw [hz_last]; field_simp [hden]; rw [hD_eq]; ring
  have h1mz : 1 - z (Fin.last d) = 2 * (1 - y (Fin.last d)) / D := by
    rw [hz_last]; field_simp [hden]; rw [hD_eq]; ring
  have hDinv : mobiusDilationDenom lam⁻¹ z = 4 / D := by
    have hrew : mobiusDilationDenom lam⁻¹ z =
        lam⁻¹ ^ 2 * (1 + z (Fin.last d)) + (1 - z (Fin.last d)) := by
      rw [mobiusDilationDenom_def]; ring
    rw [hrew, h1pz, h1mz]
    calc lam⁻¹ ^ 2 * (2 * lam ^ 2 * (1 + y (Fin.last d)) / D) + 2 * (1 - y (Fin.last d)) / D
        = (lam⁻¹ ^ 2 * lam ^ 2) * (2 * (1 + y (Fin.last d)) / D) +
            2 * (1 - y (Fin.last d)) / D := by ring
      _ = 1 * (2 * (1 + y (Fin.last d)) / D) + 2 * (1 - y (Fin.last d)) / D := by
            rw [← mul_pow, inv_mul_cancel₀ hlam.ne', one_pow]
      _ = (2 * (1 + y (Fin.last d)) + 2 * (1 - y (Fin.last d))) / D := by ring
      _ = 4 / D := by ring
  conv_rhs => rw [← euclideanSnoc_init_last y]
  rw [mobiusDilation_def, hz_init, h1pz, h1mz, hDinv, smul_smul]
  congr 1
  · have hsc : (2 * lam⁻¹ / (4 / D)) * (2 * lam / D) = 1 := by
      field_simp [hden, hlam.ne']; ring
    rw [hsc, one_smul]
  · field_simp [hden, hlam.ne']
    ring

/-- `mobiusDilation lam` is a bijection from `S^d` onto `S^d` for `lam > 0`. -/
theorem mobiusDilation_bijOn {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Set.BijOn (mobiusDilation (d := d) lam)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  refine ⟨fun y hy ↦ mobiusDilation_mem_sphere hlam hy, ?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ h
    have h1 := congrArg (mobiusDilation lam⁻¹) h
    rwa [mobiusDilation_inv_mobiusDilation hlam hy₁,
      mobiusDilation_inv_mobiusDilation hlam hy₂] at h1
  · intro z hz
    refine ⟨mobiusDilation lam⁻¹ z, mobiusDilation_mem_sphere (inv_pos.mpr hlam) hz, ?_⟩
    simpa only [inv_inv] using mobiusDilation_inv_mobiusDilation (inv_pos.mpr hlam) hz

/-- Image of an open Euclidean ball `B(p, r)` (`r > 0`) under inverse stereographic projection
is an open spherical cap `{y ∈ S^d | b < ⟪a, y⟫}` with `‖a‖^2 - b^2 = 4 r^2 > 0`. -/
theorem invStereographic_image_ball {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    let a : EuclideanSpace ℝ (Fin (d + 1)) := euclideanSnoc ((2 : ℝ) • p) (‖p‖ ^ 2 - r ^ 2 - 1)
    let b : ℝ := ‖p‖ ^ 2 - r ^ 2 + 1
    invStereographic '' Metric.ball p r =
      {y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | b < ⟪a, y⟫_ℝ} ∧
      ‖a‖ ^ 2 - b ^ 2 = 4 * r ^ 2 := by
  intro a b
  have hnorm_ab : ‖a‖ ^ 2 - b ^ 2 = 4 * r ^ 2 := by
    simp only [a, b, norm_sq_euclideanSnoc, norm_smul, Real.norm_of_nonneg zero_le_two]
    ring
  refine ⟨?_, hnorm_ab⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx_lt : ‖x - p‖ ^ 2 < r ^ 2 := by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      exact sq_lt_sq' (by linarith [norm_nonneg (x - p)]) hx
    have hden : 0 < ‖x‖ ^ 2 + 1 := by positivity
    refine ⟨(invStereographic_mem_sphere_diff_northPole x).1, ?_⟩
    rw [invStereographic_def, show a = euclideanSnoc ((2 : ℝ) • p) (‖p‖ ^ 2 - r ^ 2 - 1) from rfl,
      inner_euclideanSnoc, real_inner_smul_left, real_inner_smul_right]
    have hnorm_sub : ‖x - p‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪p, x⟫_ℝ + ‖p‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have h_ineq : ‖x‖ ^ 2 - 2 * ⟪p, x⟫_ℝ + ‖p‖ ^ 2 < r ^ 2 := by linarith
    have hcross : b * (‖x‖ ^ 2 + 1) <
        2 * 2 * ⟪p, x⟫_ℝ + (‖p‖ ^ 2 - r ^ 2 - 1) * (‖x‖ ^ 2 - 1) := by
      dsimp only [b]; linarith
    rw [show b = b * (‖x‖ ^ 2 + 1) / (‖x‖ ^ 2 + 1) by field_simp [hden.ne']]
    calc b * (‖x‖ ^ 2 + 1) / (‖x‖ ^ 2 + 1)
        < (2 * 2 * ⟪p, x⟫_ℝ + (‖p‖ ^ 2 - r ^ 2 - 1) * (‖x‖ ^ 2 - 1)) / (‖x‖ ^ 2 + 1) :=
          div_lt_div_of_pos_right hcross hden
      _ = (2 : ℝ) * (2 / (‖x‖ ^ 2 + 1) * ⟪p, x⟫_ℝ) +
            (‖p‖ ^ 2 - r ^ 2 - 1) * ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)) := by ring
  · rintro ⟨hy_sph, hy_lt⟩
    have hy_ne_N : y ≠ northPole d := by
      intro heq
      rw [heq, northPole, show a = euclideanSnoc ((2 : ℝ) • p) (‖p‖ ^ 2 - r ^ 2 - 1) from rfl,
        inner_euclideanSnoc, inner_zero_right, zero_add, mul_one] at hy_lt
      dsimp only [b] at hy_lt
      linarith
    have hy_diff : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 \ {northPole d} :=
      ⟨hy_sph, hy_ne_N⟩
    obtain ⟨x, -, hx_eq⟩ := (invStereographic_bijOn d).surjOn hy_diff
    refine ⟨x, ?_, hx_eq⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hden : 0 < ‖x‖ ^ 2 + 1 := by positivity
    rw [← hx_eq, invStereographic_def,
      show a = euclideanSnoc ((2 : ℝ) • p) (‖p‖ ^ 2 - r ^ 2 - 1) from rfl,
      inner_euclideanSnoc, real_inner_smul_left, real_inner_smul_right] at hy_lt
    have hcross : b * (‖x‖ ^ 2 + 1) <
        2 * 2 * ⟪p, x⟫_ℝ + (‖p‖ ^ 2 - r ^ 2 - 1) * (‖x‖ ^ 2 - 1) := by
      have hmul := mul_lt_mul_of_pos_right hy_lt hden
      have hEq : ((2 : ℝ) * (2 / (‖x‖ ^ 2 + 1)) * ⟪p, x⟫_ℝ +
          (‖p‖ ^ 2 - r ^ 2 - 1) * ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1))) * (‖x‖ ^ 2 + 1) =
          2 * 2 * ⟪p, x⟫_ℝ + (‖p‖ ^ 2 - r ^ 2 - 1) * (‖x‖ ^ 2 - 1) := by
        field_simp [hden.ne']
      linarith
    have hnorm_sq : ‖x - p‖ ^ 2 < r ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
      dsimp only [b] at hcross
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hnorm_sq

/-- Image of an open spherical cap `{y ∈ S^d | b < ⟪a, y⟫}` (`b^2 < ‖a‖^2`) under
Möbius radial dilation `Ψ_λ` (`λ > 0`) is `{z ∈ S^d | b̃ < ⟪ã, z⟫}` with
`‖ã‖^2 - b̃^2 = 4 λ^{-2} (‖a‖^2 - b^2) > 0`. -/
theorem mobiusDilation_image_open_cap {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (a : EuclideanSpace ℝ (Fin (d + 1))) (b : ℝ) :
    let atilde : EuclideanSpace ℝ (Fin (d + 1)) :=
      euclideanSnoc ((2 * lam⁻¹) • euclideanInit a)
        ((lam⁻¹ ^ 2 + 1) * a (Fin.last d) - (lam⁻¹ ^ 2 - 1) * b)
    let btilde : ℝ := (lam⁻¹ ^ 2 + 1) * b - (lam⁻¹ ^ 2 - 1) * a (Fin.last d)
    mobiusDilation lam ''
        {y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | b < ⟪a, y⟫_ℝ} =
      {z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | btilde < ⟪atilde, z⟫_ℝ} ∧
      ‖atilde‖ ^ 2 - btilde ^ 2 = 4 * lam⁻¹ ^ 2 * (‖a‖ ^ 2 - b ^ 2) := by
  intro atilde btilde
  have hnorm_tilde : ‖atilde‖ ^ 2 - btilde ^ 2 = 4 * lam⁻¹ ^ 2 * (‖a‖ ^ 2 - b ^ 2) := by
    rw [norm_sq_eq_euclideanInit_add_last a]
    simp only [atilde, btilde, norm_sq_euclideanSnoc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  refine ⟨?_, hnorm_tilde⟩
  ext z
  constructor
  · rintro ⟨y, ⟨hy_sph, hy_lt⟩, rfl⟩
    have hz_sph := mobiusDilation_mem_sphere hlam hy_sph
    refine ⟨hz_sph, ?_⟩
    have hinv : mobiusDilation lam⁻¹ (mobiusDilation lam y) = y :=
      mobiusDilation_inv_mobiusDilation hlam hy_sph
    have hden_pos : 0 < mobiusDilationDenom lam⁻¹ (mobiusDilation lam y) :=
      mobiusDilationDenom_pos (inv_pos.mpr hlam) hz_sph
    have hlt_inv : b < ⟪a, mobiusDilation lam⁻¹ (mobiusDilation lam y)⟫_ℝ := by
      rwa [hinv]
    have hmul := mul_lt_mul_of_pos_right hlt_inv hden_pos
    set D := mobiusDilationDenom lam⁻¹ (mobiusDilation lam y)
    have hlt_scaled : b * D <
        2 * lam⁻¹ * ⟪euclideanInit a, euclideanInit (mobiusDilation lam y)⟫_ℝ +
          a (Fin.last d) * (lam⁻¹ ^ 2 * (1 + mobiusDilation lam y (Fin.last d)) -
            (1 - mobiusDilation lam y (Fin.last d))) := by
      rw [mobiusDilation_def, inner_eq_euclideanInit_add_last a, euclideanInit_snoc,
        euclideanSnoc_last, real_inner_smul_right] at hmul
      have h_eq : (⟪euclideanInit a, euclideanInit (mobiusDilation lam y)⟫_ℝ *
          (2 * lam⁻¹ / D) + a (Fin.last d) *
          ((lam⁻¹ ^ 2 * (1 + mobiusDilation lam y (Fin.last d)) -
            (1 - mobiusDilation lam y (Fin.last d))) / D)) * D =
          2 * lam⁻¹ * ⟪euclideanInit a, euclideanInit (mobiusDilation lam y)⟫_ℝ +
          a (Fin.last d) * (lam⁻¹ ^ 2 * (1 + mobiusDilation lam y (Fin.last d)) -
            (1 - mobiusDilation lam y (Fin.last d))) := by
        field_simp [hden_pos.ne']
      linarith
    rw [show atilde = euclideanSnoc ((2 * lam⁻¹) • euclideanInit a)
        ((lam⁻¹ ^ 2 + 1) * a (Fin.last d) - (lam⁻¹ ^ 2 - 1) * b) from rfl,
      inner_eq_euclideanInit_add_last, euclideanInit_snoc, euclideanSnoc_last, real_inner_smul_left]
    simp only [D, mobiusDilationDenom_def] at hlt_scaled
    dsimp only [btilde]
    linarith
  · rintro ⟨hz_sph, hz_lt⟩
    refine ⟨mobiusDilation lam⁻¹ z, ⟨mobiusDilation_mem_sphere (inv_pos.mpr hlam) hz_sph, ?_⟩, ?_⟩
    · have hden_pos : 0 < mobiusDilationDenom lam⁻¹ z :=
        mobiusDilationDenom_pos (inv_pos.mpr hlam) hz_sph
      rw [show atilde = euclideanSnoc ((2 * lam⁻¹) • euclideanInit a)
          ((lam⁻¹ ^ 2 + 1) * a (Fin.last d) - (lam⁻¹ ^ 2 - 1) * b) from rfl,
        inner_eq_euclideanInit_add_last, euclideanInit_snoc, euclideanSnoc_last,
        real_inner_smul_left] at hz_lt
      have hlt_scaled : b * mobiusDilationDenom lam⁻¹ z <
          2 * lam⁻¹ * ⟪euclideanInit a, euclideanInit z⟫_ℝ +
          a (Fin.last d) * (lam⁻¹ ^ 2 * (1 + z (Fin.last d)) - (1 - z (Fin.last d))) := by
        rw [mobiusDilationDenom_def]
        dsimp only [btilde] at hz_lt
        linarith
      rw [mobiusDilation_def, inner_eq_euclideanInit_add_last a, euclideanInit_snoc,
        euclideanSnoc_last, real_inner_smul_right]
      have hdiv := div_lt_div_of_pos_right hlt_scaled hden_pos
      calc b = b * mobiusDilationDenom lam⁻¹ z / mobiusDilationDenom lam⁻¹ z := by
            field_simp [hden_pos.ne']
        _ < (2 * lam⁻¹ * ⟪euclideanInit a, euclideanInit z⟫_ℝ +
              a (Fin.last d) * (lam⁻¹ ^ 2 * (1 + z (Fin.last d)) -
                (1 - z (Fin.last d)))) / mobiusDilationDenom lam⁻¹ z := hdiv
        _ = 2 * lam⁻¹ / mobiusDilationDenom lam⁻¹ z * ⟪euclideanInit a, euclideanInit z⟫_ℝ +
              a (Fin.last d) * ((lam⁻¹ ^ 2 * (1 + z (Fin.last d)) -
                (1 - z (Fin.last d))) / mobiusDilationDenom lam⁻¹ z) := by ring
    · simpa only [inv_inv] using mobiusDilation_inv_mobiusDilation (inv_pos.mpr hlam) hz_sph

/-- Normalizes `{z ∈ S^d | b < ⟪a, z⟫}` (`b^2 < ‖a‖^2`) to `Metric.openSphericalCap u t` with
`‖u‖ = 1` and `t ∈ (-1, 1)`. -/
theorem open_cap_eq_openSphericalCap {d : ℕ}
    {a : EuclideanSpace ℝ (Fin (d + 1))} {b : ℝ} (hab : b ^ 2 < ‖a‖ ^ 2) :
    let u : EuclideanSpace ℝ (Fin (d + 1)) := (‖a‖)⁻¹ • a
    let t : ℝ := b / ‖a‖
    u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ∧ t ∈ Set.Ioo (-1 : ℝ) 1 ∧
      Subtype.val ⁻¹' {z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | b < ⟪a, z⟫_ℝ} =
        Metric.openSphericalCap u t := by
  intro u t
  have ha_pos : 0 < ‖a‖ := by
    by_contra hle
    have h0 : ‖a‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hab
    linarith [sq_nonneg b]
  have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), ha_pos.ne']
  have habs_lt : |b| < ‖a‖ := by
    rw [← abs_of_pos ha_pos]
    exact sq_lt_sq.mp hab
  have ht_mem : t ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo, lt_div_iff₀ ha_pos, div_lt_iff₀ ha_pos]
    rcases abs_lt.mp habs_lt with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  refine ⟨hu_mem, ht_mem, ?_⟩
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_openSphericalCap, u, t,
    real_inner_smul_right, real_inner_comm (z : EuclideanSpace ℝ (Fin (d + 1))) a, z.2, true_and]
  rw [div_lt_iff₀ ha_pos, mul_comm, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]

/-- Conformal centering of a finite point set `f : I → ℝ^d` (`|I| > d + 2`) on `S^d`:
there exist a linear isometry `Q` of `ℝ^{d + 1}` and a dilation `λ > 0` such that
`T := Ψ_λ ∘ Q ∘ Π : ℝ^d → S^d` is continuous, injective, and maps `f(I)` to a sphere configuration
with centerpoint depth `|I| / (d + 2)` around `0 ∈ ℝ^{d + 1}`. -/
theorem exists_conformal_centerpoint_map {d : ℕ} (hd : 1 ≤ d) {I : Type*} [Fintype I]
    (hcard : d + 2 < Fintype.card I) {f : I → EuclideanSpace ℝ (Fin d)}
    (hf : Function.Injective f) :
    ∃ (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
      (lam : ℝ), 0 < lam ∧
      let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) :=
        fun x ↦ mobiusDilation lam (Q (invStereographic x))
      Continuous T ∧ Function.Injective T ∧
      (∀ x, T x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
      (∀ w : EuclideanSpace ℝ (Fin (d + 1)),
        (Fintype.card I : ℝ) / ((d : ℝ) + 2) ≤
          (by classical exact (#{i : I | 0 ≤ ⟪w, T (f i)⟫_ℝ} : ℝ))) ∧
      (∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (by classical exact (#{i : I | 0 < ⟪w, T (f i)⟫_ℝ} : ℝ)) ≤
          ((d : ℝ) + 1) / ((d : ℝ) + 2) * (Fintype.card I : ℝ)) ∧
      (∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (by classical exact (#{i : I | ⟪w, T (f i)⟫_ℝ < 0} : ℝ)) ≤
          ((d : ℝ) + 1) / ((d : ℝ) + 2) * (Fintype.card I : ℝ)) := by
  classical
  have hI_ne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let g : I → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦ invStereographic (f i)
  have hg_sph : ∀ i, g i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := fun i ↦
    (invStereographic_mem_sphere_diff_northPole (f i)).1
  have hg_inj : Function.Injective g := by
    intro i j hij
    exact hf ((invStereographic_bijOn d).injOn (Set.mem_univ _) (Set.mem_univ _) hij)
  obtain ⟨c, hc_hull, hc_cp⟩ := Convex.exists_mem_convexHull_isCenterpoint g
  have hc_cb : c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    refine convexHull_min ?_ (convex_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) hc_hull
    rintro _ ⟨i, rfl⟩
    exact Metric.sphere_subset_closedBall (hg_sph i)
  have hc_norm_le : ‖c‖ ≤ 1 := mem_closedBall_zero_iff.mp hc_cb
  have hc_norm_lt : ‖c‖ < 1 := by
    refine lt_of_le_of_ne hc_norm_le fun hc1 ↦ ?_
    have hdepth := (Convex.isCenterpoint_iff_card_filter.mp hc_cp) (innerSL ℝ c : _ →ₗ[ℝ] ℝ)
    rw [finrank_euclideanSpace_fin] at hdepth
    set F := Finset.univ.filter (fun i : I ↦ ⟪c, c⟫_ℝ ≤ ⟪c, g i⟫_ℝ)
    have hF_one_lt : 1 < F.card := by
      by_contra hle
      have hle' : F.card ≤ 1 := not_lt.mp hle
      have hle_card : Fintype.card I ≤ (d + 1 + 1) * F.card := hdepth
      have : Fintype.card I ≤ d + 2 := by nlinarith
      omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hF_one_lt
    have h_eq : ∀ i ∈ F, g i = c := by
      intro i hi
      have hle : ⟪c, c⟫_ℝ ≤ ⟪c, g i⟫_ℝ := (Finset.mem_filter.mp hi).2
      have hcc : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hc1, one_pow]
      have hgi1 : ‖g i‖ = 1 := mem_sphere_zero_iff_norm.mp (hg_sph i)
      have hcs : ⟪c, g i⟫_ℝ ≤ 1 := by
        calc ⟪c, g i⟫_ℝ ≤ ‖c‖ * ‖g i‖ := real_inner_le_norm c (g i)
          _ = 1 := by rw [hc1, hgi1, mul_one]
      have hinner : ⟪c, g i⟫_ℝ = 1 := le_antisymm hcs (hcc ▸ hle)
      have hsq0 : ‖c - g i‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hc1, hgi1, hinner]
        ring
      have hnorm0 : ‖c - g i‖ = 0 := sq_eq_zero_iff.mp hsq0
      exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
    exact hne (hg_inj ((h_eq i₁ hi₁).trans (h_eq i₂ hi₂).symm))
  set α : ℝ := ‖c‖
  have hα_nonneg : 0 ≤ α := norm_nonneg c
  have hQ_ex : ∃ Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      Q c = euclideanSnoc 0 α := by
    by_cases hc0 : c = 0
    · refine ⟨LinearIsometryEquiv.refl ℝ _, ?_⟩
      have hα0 : α = 0 := by simp [α, hc0]
      rw [hc0, map_zero, hα0]
      ext i
      refine Fin.lastCases ?_ ?_ i <;> simp
    · have hc_unit : α⁻¹ • c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_nonneg),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)]
      obtain ⟨Q, hQ⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq
        (𝕜 := ℝ) hc_unit (northPole_mem_sphere d)
      refine ⟨Q, ?_⟩
      have hc_eq : c = α • (α⁻¹ • c) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc0), one_smul]
      conv_lhs => rw [hc_eq]
      rw [map_smul, hQ, northPole]
      ext i
      refine Fin.lastCases ?_ ?_ i <;> simp
  obtain ⟨Q, hQc⟩ := hQ_ex
  set lam : ℝ := Real.sqrt ((1 - α) / (1 + α))
  have h1pα : 0 < 1 + α := by linarith
  have h1mα : 0 < 1 - α := by linarith
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos h1mα h1pα)
  have hlam_sq : lam ^ 2 = (1 - α) / (1 + α) := Real.sq_sqrt (div_pos h1mα h1pα).le
  refine ⟨Q, lam, hlam_pos, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_mobiusDilation hlam_pos).comp_continuous
      (Q.continuous.comp continuous_invStereographic) fun x ↦ by
        rw [mem_sphere_zero_iff_norm, Q.norm_map]
        exact mem_sphere_zero_iff_norm.mp (invStereographic_mem_sphere_diff_northPole x).1
  · intro x₁ x₂ hx
    have h1 : Q (invStereographic x₁) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, Q.norm_map]
      exact mem_sphere_zero_iff_norm.mp
        (invStereographic_mem_sphere_diff_northPole x₁).1
    have h2 : Q (invStereographic x₂) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, Q.norm_map]
      exact mem_sphere_zero_iff_norm.mp
        (invStereographic_mem_sphere_diff_northPole x₂).1
    have hQeq := (mobiusDilation_bijOn hlam_pos).injOn h1 h2 hx
    have hPeq := Q.injective hQeq
    exact (invStereographic_bijOn d).injOn (Set.mem_univ _) (Set.mem_univ _) hPeq
  · intro x
    refine mobiusDilation_mem_sphere hlam_pos ?_
    rw [mem_sphere_zero_iff_norm, Q.norm_map]
    exact mem_sphere_zero_iff_norm.mp
      (invStereographic_mem_sphere_diff_northPole x).1
  have hge_nonneg : ∀ w : EuclideanSpace ℝ (Fin (d + 1)),
      (Fintype.card I : ℝ) / ((d : ℝ) + 2) ≤
        (#{i : I | 0 ≤ ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ} : ℝ) := by
    intro w
    set u : EuclideanSpace ℝ (Fin (d + 1)) :=
      euclideanSnoc (lam • euclideanInit w) (w (Fin.last d) / (1 + α))
    have hdepth := (Convex.isCenterpoint_iff_card_filter.mp hc_cp)
      (innerSL ℝ (Q.symm u) : _ →ₗ[ℝ] ℝ)
    rw [finrank_euclideanSpace_fin] at hdepth
    change Fintype.card I ≤ (d + 1 + 1) * #{i : I | ⟪Q.symm u, c⟫_ℝ ≤ ⟪Q.symm u, g i⟫_ℝ} at hdepth
    have hcard_eq : #{i : I | ⟪Q.symm u, c⟫_ℝ ≤ ⟪Q.symm u, g i⟫_ℝ} =
        #{i : I | 0 ≤ ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ} := by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      set y := Q (g i)
      have hy_sph : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm, Q.norm_map]
        exact mem_sphere_zero_iff_norm.mp (hg_sph i)
      have hden_pos : 0 < mobiusDilationDenom lam y := mobiusDilationDenom_pos hlam_pos hy_sph
      have hinner_mob : ⟪w, mobiusDilation lam y⟫_ℝ =
          (2 / mobiusDilationDenom lam y) * ⟪u, y - Q c⟫_ℝ := by
        rw [mobiusDilation_def, inner_eq_euclideanInit_add_last w, euclideanInit_snoc,
          euclideanSnoc_last, real_inner_smul_right, hQc]
        have hsub : y - euclideanSnoc 0 α =
            euclideanSnoc (euclideanInit y) (y (Fin.last d) - α) := by
          ext k
          refine Fin.lastCases ?_ ?_ k <;> simp
        rw [hsub, show u =
            euclideanSnoc (lam • euclideanInit w) (w (Fin.last d) / (1 + α)) from rfl,
          inner_euclideanSnoc, real_inner_smul_left]
        have hlast_id : lam ^ 2 * (1 + y (Fin.last d)) - (1 - y (Fin.last d)) =
            2 * (y (Fin.last d) - α) / (1 + α) := by
          rw [hlam_sq]; field_simp [h1pα.ne']; ring
        rw [hlast_id]
        ring
      have hQ_inner : ⟪u, y - Q c⟫_ℝ = ⟪Q.symm u, g i⟫_ℝ - ⟪Q.symm u, c⟫_ℝ := by
        have h1 : ⟪u, y - Q c⟫_ℝ = ⟪u, Q (g i - c)⟫_ℝ := by simp [y, map_sub]
        rw [h1, ← Q.symm.inner_map_map, Q.symm_apply_apply, inner_sub_right]
      rw [hinner_mob, hQ_inner, mul_nonneg_iff_of_pos_left (div_pos two_pos hden_pos)]
      exact ⟨fun h ↦ sub_nonneg.mpr h, fun h ↦ sub_nonneg.mp h⟩
    have hnat : Fintype.card I ≤ (d + 2) * #{i : I | 0 ≤ ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ} := by
      simpa only [← hcard_eq, Nat.add_assoc] using hdepth
    have hreal : (Fintype.card I : ℝ) ≤
        ((d : ℝ) + 2) * (#{i : I | 0 ≤ ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ} : ℝ) := by
      exact_mod_cast hnat
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 2)).mpr (by linarith)
  have hle_lt : ∀ w : EuclideanSpace ℝ (Fin (d + 1)),
      (#{i : I | ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ < 0} : ℝ) ≤
        ((d : ℝ) + 1) / ((d : ℝ) + 2) * (Fintype.card I : ℝ) := by
    intro w
    have hpart : #{i : I | ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ < 0} +
        #{i : I | 0 ≤ ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ} = Fintype.card I := by
      have hcomp : Finset.univ.filter (fun i : I ↦ ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ < 0) =
          (Finset.univ.filter (fun i : I ↦ 0 ≤ ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ))ᶜ := by
        ext i; simp [not_le]
      rw [hcomp, Finset.card_compl]
      have hle_card := Finset.card_le_univ
        (Finset.univ.filter (fun i : I ↦ 0 ≤ ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ))
      omega
    have hpart_real : (#{i : I | ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ < 0} : ℝ) +
        (#{i : I | 0 ≤ ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ} : ℝ) = (Fintype.card I : ℝ) := by
      exact_mod_cast hpart
    have hw := hge_nonneg w
    have hdpos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    linarith [show (Fintype.card I : ℝ) - (Fintype.card I : ℝ) / ((d : ℝ) + 2) =
      ((d : ℝ) + 1) / ((d : ℝ) + 2) * (Fintype.card I : ℝ) by field_simp [hdpos.ne']; ring]
  refine ⟨hge_nonneg, ?_, fun w _ ↦ hle_lt w⟩
  intro w _
  have hneg := hle_lt (-w)
  have heq_neg : #{i : I | 0 < ⟪w, mobiusDilation lam (Q (g i))⟫_ℝ} =
      #{i : I | ⟪-w, mobiusDilation lam (Q (g i))⟫_ℝ < 0} := by
    congr 1; ext i; simp [inner_neg_left]
  simpa only [g, ← heq_neg] using hneg

end StereographicMobius


end SimpleGraph

end PaperLib
