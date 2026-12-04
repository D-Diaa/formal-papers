module

public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs

import PaperLib.Geometry.Convex.MixedVolume.RadialProjection
import PaperLib.Geometry.Convex.PolarSection
import Mathlib.Analysis.MeanInequalities

/-!
# Space-Form Quermassintegrals: Euclidean Firey and Heil–Lutwak Blaschke–Santaló Inequalities

Unconditional formalization (under standard Lean axioms) of the Euclidean Firey critical-sum
Blaschke–Santaló inequality ($i + j = n$) and the supercritical Heil–Lutwak Blaschke–Santaló
inequality ($i + j \ge n$) via orthogonal projection averaging, polar duality, Kubota's formula,
and Alexandrov–Fenchel log-concavity of mixed quermassintegrals.

## Main declarations

* `SpaceForm.zero_mem_interior_neg_vadd`, `SpaceForm.euclideanPolarAt`,
  `SpaceForm.euclideanPolarAt_def`, `SpaceForm.coe_euclideanPolarAt`: Euclidean polar dual
  `K_z^*` as a bundled `ConvexBody`.
* `SpaceForm.firey_quermass_blaschkeSantalo`: Euclidean Firey critical-sum Blaschke–Santaló
  inequality ($i + j = n$).
* `SpaceForm.heilLutwak_quermass_blaschkeSantalo`: Heil–Lutwak supercritical Euclidean
  Blaschke–Santaló inequality ($i + j \ge n$).
-/

public section
noncomputable section

open MeasureTheory Metric Set
open scoped Matrix Pointwise RealInnerProductSpace

namespace SpaceForm

/-! ### 1. Translated Euclidean Polar Dual -/

/-- Shifting a convex body `K` by `-z` puts `0` in `interior ((-z +ᵥ K : ConvexBody _))`. -/
theorem zero_mem_interior_neg_vadd {n : ℕ} (K : ConvexBody (EuclideanAmbient n))
    (z : EuclideanAmbient n) (hz : z ∈ interior (K : Set (EuclideanAmbient n))) :
    (0 : EuclideanAmbient n) ∈ interior (((-z) +ᵥ K : ConvexBody (EuclideanAmbient n)) :
      Set (EuclideanAmbient n)) := by
  rw [ConvexBody.coe_vadd]
  have himg := (Homeomorph.vadd (-z)).image_interior (K : Set (EuclideanAmbient n))
  have hset : ((-z) +ᵥ (K : Set (EuclideanAmbient n))) =
      (Homeomorph.vadd (-z)) '' (K : Set (EuclideanAmbient n)) := Set.image_vadd.symm
  rw [hset, ← himg]
  exact ⟨z, hz, by simp⟩

/-- Euclidean polar dual `K_z^* = z + (K - z)^\circ` as a bundled `ConvexBody`. -/
@[expose] def euclideanPolarAt {n : ℕ} (K : ConvexBody (EuclideanAmbient n))
    (z : EuclideanAmbient n) (hz : z ∈ interior (K : Set (EuclideanAmbient n))) :
    ConvexBody (EuclideanAmbient n) :=
  z +ᵥ ((-z) +ᵥ K).polarBody (zero_mem_interior_neg_vadd K z hz)

/-- Definitional unfolding of `SpaceForm.euclideanPolarAt`. -/
theorem euclideanPolarAt_def {n : ℕ} (K : ConvexBody (EuclideanAmbient n))
    (z : EuclideanAmbient n) (hz : z ∈ interior (K : Set (EuclideanAmbient n))) :
    euclideanPolarAt K z hz =
      z +ᵥ ((-z) +ᵥ K).polarBody (zero_mem_interior_neg_vadd K z hz) := rfl

/-- Set-level identification `(euclideanPolarAt K z hz : Set _) = euclideanDual z (K : Set _)`. -/
@[simp, grind =] theorem coe_euclideanPolarAt {n : ℕ} (K : ConvexBody (EuclideanAmbient n))
    (z : EuclideanAmbient n) (hz : z ∈ interior (K : Set (EuclideanAmbient n))) :
    (euclideanPolarAt K z hz : Set (EuclideanAmbient n)) =
      euclideanDual z (K : Set (EuclideanAmbient n)) := by
  ext y
  rw [euclideanPolarAt_def, ConvexBody.coe_vadd, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    SetLike.mem_coe, ConvexBody.mem_polarBody, mem_euclideanDual_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x' ⟨x, hx, hx'⟩ ↦ ?_⟩
  · simpa [sub_eq_add_neg, add_comm] using h (-z + x) ⟨x, hx, by simp [vadd_eq_add]⟩
  · simpa [← hx', vadd_eq_add, sub_eq_add_neg, add_comm] using h x hx

/-! ### 2. Tail-Swap Coordinate Duality and Pointwise Radial Reciprocity -/

section TailSwapDuality

private lemma norm_euclideanSingle_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [PiLp.norm_single, norm_one]

private def swapTailFun (d p q : ℕ) (hpq : p + q = d + 1) (hq : 1 ≤ q) (i : Fin d) : Fin d :=
  if h0 : i.1 = 0 then i
  else if hlt : i.1 < q then ⟨p + i.1 - 1, by omega⟩
  else ⟨i.1 - q + 1, by omega⟩

private def swapTailEquiv (d p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = d + 1) :
    Equiv.Perm (Fin d) where
  toFun := swapTailFun d p q hpq hq
  invFun := swapTailFun d q p (by omega) hp
  left_inv i := by
    apply Fin.ext
    dsimp only [swapTailFun]
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte]
    · by_cases hlt : i.1 < q
      · simp only [h0, hlt, ↓reduceDIte]
        have h1 : ¬ ((⟨p + i.1 - 1, by omega⟩ : Fin d).1 = 0) := by dsimp; omega
        have h2 : ¬ ((⟨p + i.1 - 1, by omega⟩ : Fin d).1 < p) := by dsimp; omega
        simp only [h1, h2, ↓reduceDIte]
        omega
      · simp only [h0, hlt, ↓reduceDIte]
        have h1 : ¬ ((⟨i.1 - q + 1, by omega⟩ : Fin d).1 = 0) := by dsimp; omega
        have h2 : (⟨i.1 - q + 1, by omega⟩ : Fin d).1 < p := by dsimp; omega
        simp only [h1, h2, ↓reduceDIte]
        omega
  right_inv i := by
    apply Fin.ext
    dsimp only [swapTailFun]
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte]
    · by_cases hlt : i.1 < p
      · simp only [h0, hlt, ↓reduceDIte]
        have h1 : ¬ ((⟨q + i.1 - 1, by omega⟩ : Fin d).1 = 0) := by dsimp; omega
        have h2 : ¬ ((⟨q + i.1 - 1, by omega⟩ : Fin d).1 < q) := by dsimp; omega
        simp only [h1, h2, ↓reduceDIte]
        omega
      · simp only [h0, hlt, ↓reduceDIte]
        have h1 : ¬ ((⟨i.1 - p + 1, by omega⟩ : Fin d).1 = 0) := by dsimp; omega
        have h2 : (⟨i.1 - p + 1, by omega⟩ : Fin d).1 < q := by dsimp; omega
        simp only [h1, h2, ↓reduceDIte]
        omega

private lemma swapTailEquiv_apply_zero (d p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : p + q = d + 1) (hd : 1 ≤ d) :
    swapTailEquiv d p q hp hq hpq ⟨0, hd⟩ = ⟨0, hd⟩ := by
  simp [swapTailEquiv, swapTailFun]

private lemma swapTailEquiv_symm_lt_self {d p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : p + q = d + 1) {k : Fin d} (hk0 : k.1 ≠ 0) (hkp : k.1 < p) :
    ¬ ((swapTailEquiv d p q hp hq hpq).symm k).1 < q := by
  change ¬ (swapTailFun d q p (by omega) hp k).1 < q
  simp only [swapTailFun, hk0, hkp, ↓reduceDIte]
  omega

private def permOrth {d : ℕ} (σ : Equiv.Perm (Fin d)) : Matrix.orthogonalGroup (Fin d) ℝ :=
  ⟨Matrix.of fun i j ↦ if i = σ j then 1 else 0, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro k _ hk
      have hne : i ≠ σ k := fun h ↦ hk (σ.eq_symm_apply.mpr h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private lemma orthToLinearIsometryEquiv_permOrth_apply_ofLp {d : ℕ} (σ : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (orthToLinearIsometryEquiv (permOrth σ) x).ofLp i = x.ofLp (σ.symm i) := by
  rw [orthToLinearIsometryEquiv_apply]
  change (permOrth σ).1.mulVec x.ofLp i = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (σ.symm i)]
  · simp [permOrth]
  · intro k _ hk
    have hne : i ≠ σ k := fun h ↦ hk (σ.eq_symm_apply.mpr h.symm)
    simp [permOrth, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma orthToLinearIsometryEquiv_symm_permOrth_apply_ofLp {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ((orthToLinearIsometryEquiv (permOrth σ)).symm x).ofLp i = x.ofLp (σ i) := by
  have h := orthToLinearIsometryEquiv_permOrth_apply_ofLp σ
    ((orthToLinearIsometryEquiv (permOrth σ)).symm x) (σ i)
  rw [LinearIsometryEquiv.apply_symm_apply, Equiv.symm_apply_apply] at h
  exact h.symm

private lemma orthToLinearIsometryEquiv_permOrth_single_zero {d : ℕ} (hd : 1 ≤ d)
    {σ : Equiv.Perm (Fin d)} (h0 : σ ⟨0, hd⟩ = ⟨0, hd⟩) :
    orthToLinearIsometryEquiv (permOrth σ) (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) =
      EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
  apply WithLp.ofLp_injective 2; funext i
  rw [orthToLinearIsometryEquiv_permOrth_apply_ofLp]
  simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  simp only [show (σ.symm i = ⟨0, hd⟩) ↔ (i = ⟨0, hd⟩) from by rw [Equiv.symm_apply_eq, h0]]

private lemma orthConjProj_swapTail_apply_of_mem_stdCoordSubspace {d p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpd : p ≤ d) (hqd : q ≤ d) (hpq : p + q = d + 1)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ stdCoordSubspace d p hpd) :
    (orthConjProj (permOrth (swapTailEquiv d p q hp hq hpq)) (stdCoordProj d q hqd)).1 w =
      ⟪w, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)⟫ •
        EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  have hd : 1 ≤ d := by omega
  have hPw : (stdCoordProj d p hpd).1 w = w := by
    rw [coe_stdCoordProj]; exact Submodule.starProjection_eq_self_iff.mpr hw
  have hinner : ⟪w, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)⟫ = w.ofLp ⟨0, hd⟩ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro k _ hk; simp [EuclideanSpace.single, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply WithLp.ofLp_injective 2; funext k
  rw [orthConjProj_apply, orthToLinearIsometryEquiv_permOrth_apply_ofLp,
    stdCoordProj_apply_ofLp, orthToLinearIsometryEquiv_symm_permOrth_apply_ofLp,
    Equiv.apply_symm_apply, hinner, WithLp.ofLp_smul, Pi.smul_apply, EuclideanSpace.single,
    PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
  by_cases hk0 : k.1 = 0
  · have hkeq : k = ⟨0, hd⟩ := Fin.ext hk0
    have hsym0 : ((swapTailEquiv d p q hp hq hpq).symm ⟨0, hd⟩).1 = 0 :=
      congrArg Fin.val ((Equiv.symm_apply_eq _).mpr
        (swapTailEquiv_apply_zero d p q hp hq hpq hd).symm)
    subst hkeq
    have h0q : ((swapTailEquiv d p q hp hq hpq).symm ⟨0, hd⟩).1 < q := by omega
    simp [h0q]
  · have hk_ne : k ≠ ⟨0, hd⟩ := fun h ↦ hk0 (congrArg Fin.val h)
    by_cases hkp : k.1 < p
    · have hnot : ¬ ((swapTailEquiv d p q hp hq hpq).symm k).1 < q :=
        swapTailEquiv_symm_lt_self hp hq hpq hk0 hkp
      simp [hnot, hk_ne]
    · have hw0 : w.ofLp k = 0 := by
        have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp k) hPw
        rw [stdCoordProj_apply_ofLp, ite_eq_right hkp] at hk
        exact hk.symm
      simp [hw0, hk_ne]

private lemma radialFun_proj_interior_pos {d m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    {M : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hM0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (M : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d)} (hu_norm : ‖u‖ = 1) (hPu : P.1 u = u) :
    0 < Convex.radialFun (P.1 '' (M : Set (EuclideanSpace ℝ (Fin d)))) u := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hM0)
  have hmem : r • u ∈ P.1 '' (M : Set (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨r • u, hr_sub ?_, by rw [map_smul, hPu]⟩
    rw [mem_closedBall_zero_iff, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr_pos.le]
  refine hr_pos.trans_le ?_
  rw [Convex.radialFun_def]
  exact le_csSup (Convex.bddAbove_radialSet (M.isCompact.image P.1.continuous) hu_ne)
    ⟨hr_pos.le, hmem⟩

private lemma one_le_radialFun_proj_mul_swap {d p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpd : p ≤ d) (hqd : q ≤ d) (hpq : p + q = d + 1)
    (L : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hL0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin d))))
    (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    let P₀ := stdCoordProj d p hpd
    let Q₀ := orthConjProj (permOrth (swapTailEquiv d p q hp hq hpq)) (stdCoordProj d q hqd)
    let Pg := orthConjProj g P₀
    let Qg := orthConjProj g Q₀
    let ug := orthToLinearIsometryEquiv g e0
    0 < Convex.radialFun (Pg.1 '' (L : Set (EuclideanSpace ℝ (Fin d)))) ug ∧
      0 < Convex.radialFun (Qg.1 '' (L.polarBody hL0 : Set (EuclideanSpace ℝ (Fin d)))) ug ∧
      1 ≤ Convex.radialFun (Pg.1 '' (L : Set (EuclideanSpace ℝ (Fin d)))) ug *
        Convex.radialFun (Qg.1 '' (L.polarBody hL0 : Set (EuclideanSpace ℝ (Fin d)))) ug := by
  have hd : 1 ≤ d := by omega
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  let σ₀ := permOrth (swapTailEquiv d p q hp hq hpq)
  let P₀ := stdCoordProj d p hpd
  let Q₀ := orthConjProj σ₀ (stdCoordProj d q hqd)
  let Pg := orthConjProj g P₀
  let Qg := orthConjProj g Q₀
  let ug := orthToLinearIsometryEquiv g e0
  have hug_norm : ‖ug‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_euclideanSingle_one]
  have hug_ne : ug ≠ 0 := fun h ↦ by simp [h] at hug_norm
  have hσ₀e : orthToLinearIsometryEquiv σ₀ e0 = e0 :=
    orthToLinearIsometryEquiv_permOrth_single_zero hd (swapTailEquiv_apply_zero d p q hp hq hpq hd)
  have hQ₀e : Q₀.1 e0 = e0 := by
    rw [orthConjProj_apply, show (orthToLinearIsometryEquiv σ₀).symm e0 = e0 from
      (LinearIsometryEquiv.symm_apply_eq _).mpr hσ₀e.symm,
      ConvexBody.stdCoordProj_single_zero hq hqd, hσ₀e]
  have hPg_ug : Pg.1 ug = ug := by
    rw [orthConjProj_apply, LinearIsometryEquiv.symm_apply_apply,
      ConvexBody.stdCoordProj_single_zero hp hpd]
  have hQg_ug : Qg.1 ug = ug := by
    rw [orthConjProj_apply, LinearIsometryEquiv.symm_apply_apply, hQ₀e]
  have hρ₁_pos := radialFun_proj_interior_pos Pg hL0 hug_norm hPg_ug
  have hLpol0 := ConvexBody.zero_mem_interior_polarBody L hL0
  have hρ₂_pos := radialFun_proj_interior_pos Qg hLpol0 hug_norm hQg_ug
  let Hg := LinearMap.range Pg.1.toLinearMap
  let Pcod : EuclideanSpace ℝ (Fin d) →L[ℝ] Hg := Pg.1.codRestrict Hg fun x ↦ ⟨x, rfl⟩
  let Lproj : ConvexBody Hg := L.map Pcod
  have h0_proj : (0 : Hg) ∈ interior (Lproj : Set Hg) :=
    ConvexBody.zero_mem_interior_map_codRestrict_proj Pg L hL0
  let u_sub : Hg := ⟨ug, ⟨ug, hPg_ug⟩⟩
  have hu_sub_ne : u_sub ≠ 0 := fun h ↦ hug_ne (congrArg Subtype.val h)
  have hρ_eq : Convex.radialFun (Pg.1 '' (L : Set (EuclideanSpace ℝ (Fin d)))) ug =
      Convex.radialFun (Lproj : Set Hg) u_sub := by
    rw [Convex.radialFun_def, Convex.radialFun_def]
    congr 1; ext c
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, ConvexBody.coe_map, Lproj, Pcod]
    exact ⟨fun ⟨hc, x, hx, hcx⟩ ↦ ⟨hc, x, hx, Subtype.ext hcx⟩,
      fun ⟨hc, x, hx, hcx⟩ ↦ ⟨hc, x, hx, congrArg Subtype.val hcx⟩⟩
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ :=
    ConvexBody.exists_mem_inner_eq_innerSupportFun (Lproj.polarBody h0_proj) u_sub
  rw [ConvexBody.innerSupportFun_polarBody_eq_inv_radialFun Lproj h0_proj hu_sub_ne,
    ← hρ_eq] at hw₀_eq
  have hw₀_Lpol : w₀.1 ∈ L.polarBody hL0 := by
    rw [ConvexBody.mem_polarBody]
    intro x hx
    have hPw : Pg.1 w₀.1 = w₀.1 := by
      rw [← MeasureTheory.starProjection_range_eq_self_of_mem_projectionGrassmannian Pg.2]
      exact Submodule.starProjection_eq_self_iff.mpr w₀.2
    have hsa : Pg.1.adjoint = Pg.1 :=
      (MeasureTheory.isSelfAdjoint_of_mem_projectionGrassmannian Pg.2).adjoint_eq
    have hpair : ⟪x, w₀.1⟫ = ⟪Pcod x, w₀⟫ := by
      calc ⟪x, w₀.1⟫ = ⟪x, Pg.1 w₀.1⟫ := by rw [hPw]
        _ = ⟪x, Pg.1.adjoint w₀.1⟫ := by rw [hsa]
        _ = ⟪Pg.1 x, w₀.1⟫ := ContinuousLinearMap.adjoint_inner_right Pg.1 x w₀.1
        _ = ⟪Pcod x, w₀⟫ := rfl
    rw [hpair]
    exact (ConvexBody.mem_polarBody.mp hw₀_mem) (Pcod x) (ConvexBody.mem_map.mpr ⟨x, hx, rfl⟩)
  have hw₀_range : w₀.1 ∈ (stdCoordSubspace d p hpd).map
      (orthToLinearIsometryEquiv g).toLinearMap := by
    rw [← range_stdCoordProj d p hpd, ← range_orthConjProj g P₀]; exact w₀.2
  obtain ⟨v, hv_sub, hv_eq⟩ := hw₀_range
  change orthToLinearIsometryEquiv g v = w₀.1 at hv_eq
  have hv_inner : ⟪v, e0⟫ =
      (Convex.radialFun (Pg.1 '' (L : Set (EuclideanSpace ℝ (Fin d)))) ug)⁻¹ := by
    calc ⟪v, e0⟫ = ⟪orthToLinearIsometryEquiv g v, orthToLinearIsometryEquiv g e0⟫ :=
          ((orthToLinearIsometryEquiv g).inner_map_map v e0).symm
      _ = ⟪w₀.1, ug⟫ := by rw [hv_eq]
      _ = ⟪w₀, u_sub⟫ := rfl
      _ = (Convex.radialFun (Pg.1 '' (L : Set (EuclideanSpace ℝ (Fin d)))) ug)⁻¹ := hw₀_eq
  have hQg_w₀ : Qg.1 w₀.1 =
      (Convex.radialFun (Pg.1 '' (L : Set (EuclideanSpace ℝ (Fin d)))) ug)⁻¹ • ug := by
    calc Qg.1 w₀.1 = orthToLinearIsometryEquiv g (Q₀.1 ((orthToLinearIsometryEquiv g).symm w₀.1)) :=
          orthConjProj_apply g Q₀ w₀.1
      _ = orthToLinearIsometryEquiv g (Q₀.1 v) := by
          rw [← hv_eq, LinearIsometryEquiv.symm_apply_apply]
      _ = orthToLinearIsometryEquiv g (⟪v, e0⟫ • e0) := by
          rw [orthConjProj_swapTail_apply_of_mem_stdCoordSubspace hp hq hpd hqd hpq hv_sub]
      _ = (Convex.radialFun (Pg.1 '' (L : Set (EuclideanSpace ℝ (Fin d)))) ug)⁻¹ • ug := by
          rw [hv_inner, map_smul]
  have hinv_le : (Convex.radialFun (Pg.1 '' (L : Set (EuclideanSpace ℝ (Fin d)))) ug)⁻¹ ≤
      Convex.radialFun (Qg.1 '' (L.polarBody hL0 : Set (EuclideanSpace ℝ (Fin d)))) ug := by
    rw [Convex.radialFun_def]
    exact le_csSup
      (Convex.bddAbove_radialSet ((L.polarBody hL0).isCompact.image Qg.1.continuous) hug_ne)
      ⟨inv_nonneg.mpr hρ₁_pos.le, ⟨w₀.1, hw₀_Lpol, hQg_w₀⟩⟩
  refine ⟨hρ₁_pos, hρ₂_pos,
    ((inv_le_iff_one_le_mul₀ hρ₁_pos).mp hinv_le).trans_eq (mul_comm _ _)⟩

end TailSwapDuality

/-! ### 3. Weighted Young–Haar Integral Inequality, Equality Rigidity, and Ball Witness -/

section YoungAndBallWitness

private lemma firey_young_integral_ineq {d p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {I₁ I₂ : ℝ} (hI₁_pos : 0 < I₁) (hI₂_pos : 0 < I₂)
    {ρ₁ ρ₂ : Matrix.orthogonalGroup (Fin d) ℝ → ℝ}
    (hρ₁_cont : Continuous ρ₁) (hρ₂_cont : Continuous ρ₂)
    (hI₁_int : I₁ = ∫ g : Matrix.orthogonalGroup (Fin d) ℝ, ρ₁ g ^ p ∂orthogonalHaarProbMeasure d)
    (hI₂_int : I₂ = ∫ g : Matrix.orthogonalGroup (Fin d) ℝ, ρ₂ g ^ q ∂orthogonalHaarProbMeasure d)
    (hrec : ∀ g, 0 < ρ₁ g ∧ 0 < ρ₂ g ∧ 1 ≤ ρ₁ g * ρ₂ g) :
    1 ≤ I₁ ^ q * I₂ ^ p ∧
      (I₁ ^ q * I₂ ^ p = 1 →
        ∃ r : ℝ, 0 < r ∧ (∀ g, ρ₁ g = r) ∧ (∀ g, ρ₂ g = r⁻¹)) := by
  let γ := orthogonalHaarProbMeasure d
  have hpos1 : ∀ g, 0 < ρ₁ g := fun g ↦ (hrec g).1
  have hpos2 : ∀ g, 0 < ρ₂ g := fun g ↦ (hrec g).2.1
  have hmul1 : ∀ g, 1 ≤ ρ₁ g * ρ₂ g := fun g ↦ (hrec g).2.2
  set s : ℝ := (p : ℝ) + (q : ℝ)
  have hs_pos : 0 < s := by positivity
  set α : ℝ := (q : ℝ) / s
  set β : ℝ := (p : ℝ) / s
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hαβ : α + β = 1 := by dsimp [α, β, s]; field_simp [hs_pos.ne']; ring
  set M : ℝ := I₁ ^ α * I₂ ^ β
  have hM_pos : 0 < M := mul_pos (Real.rpow_pos_of_pos hI₁_pos _) (Real.rpow_pos_of_pos hI₂_pos _)
  have hpow_eq : ∀ g, (ρ₁ g ^ p / I₁) ^ α * (ρ₂ g ^ q / I₂) ^ β =
      (ρ₁ g * ρ₂ g) ^ (((p : ℝ) * (q : ℝ)) / s) / M := fun g ↦ by
    rw [Real.div_rpow (pow_nonneg (hpos1 g).le p) hI₁_pos.le,
      Real.div_rpow (pow_nonneg (hpos2 g).le q) hI₂_pos.le,
      ← Real.rpow_natCast (ρ₁ g) p, ← Real.rpow_natCast (ρ₂ g) q,
      ← Real.rpow_mul (hpos1 g).le, ← Real.rpow_mul (hpos2 g).le,
      show (p : ℝ) * α = ((p : ℝ) * (q : ℝ)) / s by dsimp [α]; ring,
      show (q : ℝ) * β = ((p : ℝ) * (q : ℝ)) / s by dsimp [β]; ring,
      div_mul_div_comm, ← Real.mul_rpow (hpos1 g).le (hpos2 g).le]
  have hpt_amgm : ∀ g, (ρ₁ g ^ p / I₁) ^ α * (ρ₂ g ^ q / I₂) ^ β ≤
      α * (ρ₁ g ^ p / I₁) + β * (ρ₂ g ^ q / I₂) := fun g ↦
    Real.geom_mean_le_arith_mean2_weighted hα_pos.le hβ_pos.le
      (div_nonneg (pow_nonneg (hpos1 g).le p) hI₁_pos.le)
      (div_nonneg (pow_nonneg (hpos2 g).le q) hI₂_pos.le) hαβ
  have hpt_inv : ∀ g, M⁻¹ ≤ (ρ₁ g ^ p / I₁) ^ α * (ρ₂ g ^ q / I₂) ^ β := fun g ↦ by
    rw [hpow_eq, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (Real.one_le_rpow (hmul1 g) (by positivity)) hM_pos.le
  have hpt : ∀ g, M⁻¹ ≤ α * (ρ₁ g ^ p / I₁) + β * (ρ₂ g ^ q / I₂) :=
    fun g ↦ (hpt_inv g).trans (hpt_amgm g)
  have h1_int : Integrable (fun g ↦ ρ₁ g ^ p / I₁) γ :=
    ((hρ₁_cont.pow p).div_const I₁).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2_int : Integrable (fun g ↦ ρ₂ g ^ q / I₂) γ :=
    ((hρ₂_cont.pow q).div_const I₂).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrhs_int : Integrable (fun g ↦ α * (ρ₁ g ^ p / I₁) + β * (ρ₂ g ^ q / I₂)) γ :=
    (h1_int.const_mul α).add (h2_int.const_mul β)
  have hrhs_int_eq : (∫ g, α * (ρ₁ g ^ p / I₁) + β * (ρ₂ g ^ q / I₂) ∂γ) = 1 := by
    rw [integral_add (h1_int.const_mul α) (h2_int.const_mul β),
      integral_const_mul, integral_const_mul, integral_div, integral_div,
      ← hI₁_int, ← hI₂_int, div_self hI₁_pos.ne', div_self hI₂_pos.ne', mul_one, mul_one, hαβ]
  have hM_ge : 1 ≤ M := by
    have hle_int := integral_mono (integrable_const M⁻¹) hrhs_int hpt
    rw [integral_const, probReal_univ, one_smul, hrhs_int_eq] at hle_int
    have hmul := mul_le_mul_of_nonneg_right hle_int hM_pos.le
    rwa [inv_mul_cancel₀ hM_pos.ne', one_mul] at hmul
  have hMs_eq : M ^ s = I₁ ^ q * I₂ ^ p := by
    dsimp only [M]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hI₁_pos _).le (Real.rpow_pos_of_pos hI₂_pos _).le,
      ← Real.rpow_mul hI₁_pos.le, ← Real.rpow_mul hI₂_pos.le,
      show α * s = (q : ℝ) by dsimp [α]; field_simp [hs_pos.ne'],
      show β * s = (p : ℝ) by dsimp [β]; field_simp [hs_pos.ne'],
      Real.rpow_natCast, Real.rpow_natCast]
  refine ⟨by rw [← hMs_eq]; exact Real.one_le_rpow hM_ge hs_pos.le, fun hI_eq ↦ ?_⟩
  have hM_eq : M = 1 := by
    calc M = (M ^ s) ^ s⁻¹ := by
          rw [← Real.rpow_mul hM_pos.le, mul_inv_cancel₀ hs_pos.ne', Real.rpow_one]
      _ = (1 : ℝ) ^ s⁻¹ := by rw [hMs_eq, hI_eq]
      _ = 1 := Real.one_rpow _
  let gap : Matrix.orthogonalGroup (Fin d) ℝ → ℝ := fun g ↦
    α * (ρ₁ g ^ p / I₁) + β * (ρ₂ g ^ q / I₂) - 1
  have hgap_nn : ∀ g, 0 ≤ gap g := fun g ↦ by
    have hg := hpt g; rw [hM_eq, inv_one] at hg; exact sub_nonneg.mpr hg
  have hgap_cont : Continuous gap :=
    ((hρ₁_cont.pow p).div_const I₁).const_mul α |>.add
      (((hρ₂_cont.pow q).div_const I₂).const_mul β) |>.sub continuous_const
  have hgap_integral : ∫ g, gap g ∂γ = 0 := by
    rw [integral_sub hrhs_int (integrable_const 1), hrhs_int_eq, integral_const,
      probReal_univ, one_smul, sub_self]
  have hgap_ae : gap =ᵐ[γ] 0 :=
    (integral_eq_zero_iff_of_nonneg hgap_nn (hrhs_int.sub (integrable_const 1))).mp hgap_integral
  have hgap_zero : ∀ g, gap g = 0 := fun g₀ ↦ by
    by_contra hne
    have hpos : 0 < gap g₀ := lt_of_le_of_ne (hgap_nn g₀) (Ne.symm hne)
    have hU_pos : 0 < γ (gap ⁻¹' Set.Ioi 0) :=
      (isOpen_Ioi.preimage hgap_cont).measure_pos γ ⟨g₀, hpos⟩
    have hU_zero : γ (gap ⁻¹' Set.Ioi 0) = 0 :=
      measure_mono_null (fun g hg ↦ show gap g ≠ 0 from ne_of_gt hg) (ae_iff.mp hgap_ae)
    exact hU_pos.ne' hU_zero
  have h1_const : ∀ g, ρ₁ g ^ p / I₁ = 1 ∧ (ρ₁ g * ρ₂ g) ^ (((p : ℝ) * (q : ℝ)) / s) = 1 :=
    fun g ↦ by
      have hsum1 : α * (ρ₁ g ^ p / I₁) + β * (ρ₂ g ^ q / I₂) = 1 := sub_eq_zero.mp (hgap_zero g)
      have hinv1 : (1 : ℝ) ≤ (ρ₁ g ^ p / I₁) ^ α * (ρ₂ g ^ q / I₂) ^ β := by
        simpa [hM_eq] using hpt_inv g
      have hgm_am : (ρ₁ g ^ p / I₁) ^ α * (ρ₂ g ^ q / I₂) ^ β =
          α * (ρ₁ g ^ p / I₁) + β * (ρ₂ g ^ q / I₂) :=
        le_antisymm (hpt_amgm g) (hsum1.symm ▸ hinv1)
      have hxy : ρ₁ g ^ p / I₁ = ρ₂ g ^ q / I₂ :=
        (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hα_pos hβ_pos
          (div_pos (pow_pos (hpos1 g) p) hI₁_pos).le
          (div_pos (pow_pos (hpos2 g) q) hI₂_pos).le hαβ).mp hgm_am
      have hx1 : ρ₁ g ^ p / I₁ = 1 := by
        have h1 := hsum1; rw [← hxy, ← add_mul, hαβ, one_mul] at h1; exact h1
      have hpq1 : (ρ₁ g * ρ₂ g) ^ (((p : ℝ) * (q : ℝ)) / s) = 1 := by
        have hdiv : (ρ₁ g * ρ₂ g) ^ (((p : ℝ) * (q : ℝ)) / s) =
            (ρ₁ g * ρ₂ g) ^ (((p : ℝ) * (q : ℝ)) / s) / M := by rw [hM_eq, div_one]
        rw [hdiv, ← hpow_eq, hgm_am, hsum1]
      exact ⟨hx1, hpq1⟩
  refine ⟨ρ₁ 1, hpos1 1, fun g ↦ ?_, fun g ↦ ?_⟩
  · have hp_eq : ρ₁ g ^ p = ρ₁ 1 ^ p :=
      ((div_eq_one_iff_eq hI₁_pos.ne').mp (h1_const g).1).trans
        ((div_eq_one_iff_eq hI₁_pos.ne').mp (h1_const 1).1).symm
    exact (pow_left_inj₀ (hpos1 g).le (hpos1 1).le (by omega : p ≠ 0)).mp hp_eq
  · set e : ℝ := ((p : ℝ) * (q : ℝ)) / s
    have he_pos : 0 < e := by positivity
    have hmul : ρ₁ g * ρ₂ g = 1 := by
      calc ρ₁ g * ρ₂ g = ((ρ₁ g * ρ₂ g) ^ e) ^ e⁻¹ := by
            rw [← Real.rpow_mul (mul_pos (hpos1 g) (hpos2 g)).le,
              mul_inv_cancel₀ he_pos.ne', Real.rpow_one]
        _ = (1 : ℝ) ^ e⁻¹ := by rw [(h1_const g).2]
        _ = 1 := Real.one_rpow _
    have hρ1 : ρ₁ g = ρ₁ 1 :=
      (pow_left_inj₀ (hpos1 g).le (hpos1 1).le (by omega : p ≠ 0)).mp
        (((div_eq_one_iff_eq hI₁_pos.ne').mp (h1_const g).1).trans
          ((div_eq_one_iff_eq hI₁_pos.ne').mp (h1_const 1).1).symm)
    rw [hρ1] at hmul
    exact eq_inv_of_mul_eq_one_right hmul

private lemma heilLutwak_ball_witness {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (K : ConvexBody (EuclideanAmbient n)) (z : EuclideanAmbient n)
    (hz : z ∈ interior (K : Set (EuclideanAmbient n))) {r : ℝ} (hr_pos : 0 < r)
    (hr_eq : (K : Set (EuclideanAmbient n)) = euclideanGeodesicBall z r) :
    ConvexBody.quermassintegralMixed i K ^ (n + 1 - j) *
        ConvexBody.quermassintegralMixed j (euclideanPolarAt K z hz) ^ (n + 1 - i) =
      ConvexBody.unitBallVol (n + 1) ^ (2 * n + 2 - i - j) := by
  set V := ConvexBody.unitBallVol (n + 1)
  have hsmul : ∀ (t : ℝ) (ht : 0 < t),
      ConvexBody.closedBall (0 : EuclideanAmbient n) _ ht.le = t • ConvexBody.unitBall (n + 1) := by
    intro t ht; apply SetLike.coe_injective
    rw [ConvexBody.coe_closedBall, ConvexBody.coe_smul, ConvexBody.coe_unitBall]
    ext x; simp [mem_smul_set_iff_inv_smul_mem₀ ht.ne', norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_le_iff₀ ht]
  have hK_ball : (-z) +ᵥ K = ConvexBody.closedBall (0 : EuclideanAmbient n) _ hr_pos.le := by
    apply SetLike.coe_injective
    rw [ConvexBody.coe_vadd, hr_eq, euclideanGeodesicBall_def, ConvexBody.coe_closedBall]
    ext x; simp [dist_eq_norm, sub_eq_add_neg, add_comm]
  have hKz_ball : euclideanPolarAt K z hz =
      z +ᵥ ConvexBody.closedBall (0 : EuclideanAmbient n) _ (inv_pos.mpr hr_pos).le := by
    apply SetLike.coe_injective
    rw [euclideanPolarAt_def, ConvexBody.coe_vadd, ConvexBody.coe_vadd]
    congr 1
    have hEq : ((-z) +ᵥ K).polarBody (zero_mem_interior_neg_vadd K z hz) =
        (ConvexBody.closedBall (0 : EuclideanAmbient n) _ hr_pos.le).polarBody
          (ConvexBody.zero_mem_interior_closedBall hr_pos) := by congr 1
    rw [hEq, ConvexBody.polarBody_closedBall hr_pos, ConvexBody.coe_closedBall]
  have hKi : ConvexBody.quermassintegralMixed i K = r ^ (n + 1 - i) * V := by
    have h := congrArg (ConvexBody.quermassintegralMixed i) hK_ball
    rwa [ConvexBody.quermassintegralMixed_vadd, hsmul r hr_pos,
      ConvexBody.quermassintegralMixed_smul (by omega) hr_pos.le,
      ConvexBody.quermassintegralMixed_unitBall] at h
  have hKzj : ConvexBody.quermassintegralMixed j (euclideanPolarAt K z hz) =
      (r⁻¹) ^ (n + 1 - j) * V := by
    rw [hKz_ball, ConvexBody.quermassintegralMixed_vadd, hsmul r⁻¹ (inv_pos.mpr hr_pos),
      ConvexBody.quermassintegralMixed_smul (by omega) (inv_nonneg.mpr hr_pos.le),
      ConvexBody.quermassintegralMixed_unitBall]
  rw [hKi, hKzj, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    show r ^ ((n + 1 - i) * (n + 1 - j)) * V ^ (n + 1 - j) *
        ((r⁻¹) ^ ((n + 1 - j) * (n + 1 - i)) * V ^ (n + 1 - i)) =
      (r * r⁻¹) ^ ((n + 1 - i) * (n + 1 - j)) * (V ^ (n + 1 - j) * V ^ (n + 1 - i)) by
      rw [mul_pow, show (n + 1 - j) * (n + 1 - i) = (n + 1 - i) * (n + 1 - j) by ring]; ring,
    mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul, ← pow_add,
    show (n + 1 - j) + (n + 1 - i) = 2 * n + 2 - i - j by omega]

end YoungAndBallWitness

/-! ### 4. Main Theorems: Euclidean Firey and Heil–Lutwak Blaschke–Santaló Inequalities -/

/-- **Euclidean Firey critical-sum Blaschke–Santaló inequality** (Firey, 1973; Lutwak, 1975):
for $n \ge 1$, $0 \le i, j \le n$ with $i + j = n$, and a convex body $K \subset \mathbb{R}^{n+1}$
with $z \in \mathrm{int}(K)$,
$$W_i(K)^{n+1-j} W_j(K_z^*)^{n+1-i} \ge |\mathbb{B}^{n+1}|^{2n+2-i-j},$$
with equality iff $K$ is a Euclidean closed ball centered at $z$. -/
theorem firey_quermass_blaschkeSantalo {n i j : ℕ} (hn : 1 ≤ n) (hij : i + j = n)
    (K : ConvexBody (EuclideanAmbient n)) (z : EuclideanAmbient n)
    (hz : z ∈ interior (K : Set (EuclideanAmbient n))) :
    ConvexBody.quermassintegralMixed i K ^ (n + 1 - j) *
        ConvexBody.quermassintegralMixed j (euclideanPolarAt K z hz) ^ (n + 1 - i) ≥
      ConvexBody.unitBallVol (n + 1) ^ (2 * n + 2 - i - j) ∧
      (ConvexBody.quermassintegralMixed i K ^ (n + 1 - j) *
          ConvexBody.quermassintegralMixed j (euclideanPolarAt K z hz) ^ (n + 1 - i) =
        ConvexBody.unitBallVol (n + 1) ^ (2 * n + 2 - i - j) ↔
        ∃ r : ℝ, 0 < r ∧ (K : Set (EuclideanAmbient n)) = euclideanGeodesicBall z r) := by
  let L : ConvexBody (EuclideanAmbient n) := (-z) +ᵥ K
  have hL0 : (0 : EuclideanAmbient n) ∈ interior (L : Set (EuclideanAmbient n)) :=
    zero_mem_interior_neg_vadd K z hz
  let Lpol : ConvexBody (EuclideanAmbient n) := L.polarBody hL0
  have hLpol0 : (0 : EuclideanAmbient n) ∈ interior (Lpol : Set (EuclideanAmbient n)) :=
    ConvexBody.zero_mem_interior_polarBody L hL0
  have hWK : ConvexBody.quermassintegralMixed i K = ConvexBody.quermassintegralMixed i L :=
    (ConvexBody.quermassintegralMixed_vadd i (-z) K).symm
  have hWKz : ConvexBody.quermassintegralMixed j (euclideanPolarAt K z hz) =
      ConvexBody.quermassintegralMixed j Lpol := by
    rw [euclideanPolarAt_def, ConvexBody.quermassintegralMixed_vadd]
  rw [hWK, hWKz]
  set d := n + 1; set p := n + 1 - i; set q := n + 1 - j
  have hd : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hp1 : 1 ≤ p := by omega
  have hpd : p ≤ d := by omega
  have hq1 : 1 ≤ q := by omega
  have hqd : q ≤ d := by omega
  have hpq : p + q = d + 1 := by omega
  have hdp : d - p = i := by omega
  have hdq : d - q = j := by omega
  rw [show 2 * n + 2 - i - j = p + q by omega]
  set V := ConvexBody.unitBallVol d
  have hV_pos : 0 < V := ConvexBody.unitBallVol_pos d
  set I₁ := ConvexBody.quermassintegralMixed i L / V
  set I₂ := ConvexBody.quermassintegralMixed j Lpol / V
  have hI₁_pos : 0 < I₁ :=
    div_pos (ConvexBody.quermassintegralMixed_pos_of_nonempty_interior i ⟨0, hL0⟩) hV_pos
  have hI₂_pos : 0 < I₂ :=
    div_pos (ConvexBody.quermassintegralMixed_pos_of_nonempty_interior j ⟨0, hLpol0⟩) hV_pos
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd1⟩ (1 : ℝ)
  let σ₀ := permOrth (swapTailEquiv d p q hp1 hq1 hpq)
  let P₀ := stdCoordProj d p hpd
  let Q₀ := orthConjProj σ₀ (stdCoordProj d q hqd)
  let γ := orthogonalHaarProbMeasure d
  let ρ₁ : Matrix.orthogonalGroup (Fin d) ℝ → ℝ := fun g ↦
    Convex.radialFun ((orthConjProj g P₀).1 '' (L : Set (EuclideanSpace ℝ (Fin d))))
      (orthToLinearIsometryEquiv g e₀)
  let ρ₂ : Matrix.orthogonalGroup (Fin d) ℝ → ℝ := fun g ↦
    Convex.radialFun ((orthConjProj g Q₀).1 '' (Lpol : Set (EuclideanSpace ℝ (Fin d))))
      (orthToLinearIsometryEquiv g e₀)
  have hσ₀e : orthToLinearIsometryEquiv σ₀ e₀ = e₀ :=
    orthToLinearIsometryEquiv_permOrth_single_zero hd1
      (swapTailEquiv_apply_zero d p q hp1 hq1 hpq hd1)
  have hI₁_int : I₁ = ∫ g : Matrix.orthogonalGroup (Fin d) ℝ, ρ₁ g ^ p ∂γ := by
    simpa [I₁, V, ρ₁, P₀, e₀, hdp] using
      ConvexBody.quermassintegralMixed_div_unitBallVol_eq hd hp1 hpd L hL0
  have hI₂_int : I₂ = ∫ g : Matrix.orthogonalGroup (Fin d) ℝ, ρ₂ g ^ q ∂γ := by
    have hraw := ConvexBody.quermassintegralMixed_div_unitBallVol_eq hd hq1 hqd Lpol hLpol0
    rw [hdq] at hraw
    refine hraw.trans ?_
    rw [← integral_mul_right_eq_self _ σ₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only [ρ₂, Q₀, e₀]
    rw [orthConjProj_mul, map_mul]
    change Convex.radialFun _
        (orthToLinearIsometryEquiv g (orthToLinearIsometryEquiv σ₀ e₀)) ^ q =
      Convex.radialFun _ (orthToLinearIsometryEquiv g e₀) ^ q
    rw [hσ₀e]
  have hρ₁_cont : Continuous ρ₁ :=
    ConvexBody.continuous_radialFun_orthConjProj_single_zero hp1 hpd L hL0
  have hρ₂_cont : Continuous ρ₂ := by
    refine ((ConvexBody.continuous_radialFun_orthConjProj_single_zero hq1 hqd Lpol hLpol0).comp
      (continuous_id.mul (continuous_const (y := σ₀)))).congr fun g ↦ ?_
    change Convex.radialFun ((orthConjProj (g * σ₀) (stdCoordProj d q hqd)).1 ''
        (Lpol : Set (EuclideanSpace ℝ (Fin d)))) (orthToLinearIsometryEquiv (g * σ₀) e₀) = ρ₂ g
    rw [orthConjProj_mul g σ₀ (stdCoordProj d q hqd), map_mul]
    change Convex.radialFun ((orthConjProj g Q₀).1 '' (Lpol : Set (EuclideanSpace ℝ (Fin d))))
        (orthToLinearIsometryEquiv g (orthToLinearIsometryEquiv σ₀ e₀)) = ρ₂ g
    rw [hσ₀e]
  obtain ⟨hI_prod, hI_eq_iff⟩ := firey_young_integral_ineq hp1 hq1 hI₁_pos hI₂_pos hρ₁_cont
    hρ₂_cont hI₁_int hI₂_int fun g ↦
      one_le_radialFun_proj_mul_swap hp1 hq1 hpd hqd hpq L hL0 g
  have hineq : V ^ (p + q) ≤ ConvexBody.quermassintegralMixed i L ^ q *
      ConvexBody.quermassintegralMixed j Lpol ^ p := by
    have hdiv_ge : 1 ≤ (ConvexBody.quermassintegralMixed i L ^ q *
        ConvexBody.quermassintegralMixed j Lpol ^ p) / V ^ (p + q) := by
      simpa [I₁, I₂, div_pow, div_mul_div_comm, ← pow_add, add_comm] using hI_prod
    exact (one_le_div (pow_pos hV_pos (p + q))).mp hdiv_ge
  refine ⟨hineq, ⟨fun heq ↦ ?_, fun ⟨r, hr_pos, hr_eq⟩ ↦ ?_⟩⟩
  · have hI_eq : I₁ ^ q * I₂ ^ p = 1 := by
      calc I₁ ^ q * I₂ ^ p = (ConvexBody.quermassintegralMixed i L ^ q *
              ConvexBody.quermassintegralMixed j Lpol ^ p) / V ^ (p + q) := by
            simp [I₁, I₂, div_pow, div_mul_div_comm, ← pow_add, add_comm]
        _ = 1 := by rw [heq, div_self (pow_pos hV_pos (p + q)).ne']
    obtain ⟨r, hr_pos, hρ₁_eq, hρ₂_eq⟩ := hI_eq_iff hI_eq
    have hL_le : L ≤ ConvexBody.closedBall 0 _ hr_pos.le :=
      ConvexBody.le_closedBall_of_forall_radialFun_proj_le hd1 P₀
        (ConvexBody.stdCoordProj_single_zero hp1 hpd) L hr_pos.le fun g ↦ (hρ₁_eq g).le
    have hQ₀e : Q₀.1 e₀ = e₀ := by
      dsimp only [Q₀]
      rw [orthConjProj_apply, show (orthToLinearIsometryEquiv σ₀).symm e₀ = e₀ from
        (LinearIsometryEquiv.symm_apply_eq _).mpr hσ₀e.symm,
        ConvexBody.stdCoordProj_single_zero hq1 hqd, hσ₀e]
    have hLpol_le : Lpol ≤ ConvexBody.closedBall 0 _ (inv_nonneg.mpr hr_pos.le) :=
      ConvexBody.le_closedBall_of_forall_radialFun_proj_le hd1 Q₀ hQ₀e Lpol
        (inv_nonneg.mpr hr_pos.le) fun g ↦ (hρ₂_eq g).le
    have hball_le : ConvexBody.closedBall (0 : EuclideanAmbient n) _ hr_pos.le ≤ L := by
      rw [← ConvexBody.polarBody_le_polarBody_iff
          hL0 (ConvexBody.zero_mem_interior_closedBall hr_pos),
        ConvexBody.polarBody_closedBall hr_pos]
      exact hLpol_le
    have hK_eq : K = z +ᵥ ConvexBody.closedBall (0 : EuclideanAmbient n) _ hr_pos.le := by
      rw [← le_antisymm hL_le hball_le]; simp [L]
    refine ⟨r, hr_pos, ?_⟩
    rw [hK_eq, ConvexBody.coe_vadd, ConvexBody.coe_closedBall, euclideanGeodesicBall_def]
    ext x; simp [dist_eq_norm, sub_eq_add_neg]
  · rw [← hWK, ← hWKz]
    have hbw := heilLutwak_ball_witness (i := i) (j := j) (by omega) (by omega) K z hz hr_pos hr_eq
    simpa [d, p, q, V, show 2 * n + 2 - i - j = p + q by omega] using hbw

private lemma nat_exp_heilLutwak {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : n ≤ i + j) :
    (2 * n + 2 - i - (n - i)) * (n + 1 - j) + (i + j - n) * (n + 1 - i) =
      (2 * n + 2 - i - j) * (i + 1) := by
  have ha : 2 * n + 2 - i - (n - i) = (n + 1 - i) + (i + 1) := by omega
  have hb : 2 * n + 2 - i - j = (n + 1 - i) + (n + 1 - j) := by omega
  have hc : i + j - n = (i + 1) - (n + 1 - j) := by omega
  rw [ha, hb, hc]; zify [show n + 1 - j ≤ i + 1 by omega]; ring

private lemma heilLutwak_power_lhs {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : n ≤ i + j)
    (Wni V : ℝ) :
    Wni ^ ((n + 1 - i) * (n + 1 - j)) * (V ^ (2 * n + 2 - i - j)) ^ (i + 1) =
      (V ^ (2 * n + 2 - i - (n - i))) ^ (n + 1 - j) *
        (Wni ^ (n + 1 - j) * V ^ (i + j - n)) ^ (n + 1 - i) := by
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    show (n + 1 - j) * (n + 1 - i) = (n + 1 - i) * (n + 1 - j) by ring,
    mul_left_comm, ← pow_add, nat_exp_heilLutwak hi hj hij]

private lemma heilLutwak_power_rhs (a b c : ℕ) (Wi Wni Wj : ℝ) :
    Wni ^ (a * b) * (Wi ^ b * Wj ^ a) ^ c = (Wi ^ c * Wni ^ a) ^ b * (Wj ^ c) ^ a := by
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul]; ring_nf

/-- **Heil–Lutwak supercritical Euclidean Blaschke–Santaló inequality** (Heil, 1976; Lutwak, 1976):
for $n \ge 1$, $0 \le i, j \le n$ with $i + j \ge n$, and a convex body $K \subset \mathbb{R}^{n+1}$
with $z \in \mathrm{int}(K)$,
$$W_i(K)^{n+1-j} W_j(K_z^*)^{n+1-i} \ge |\mathbb{B}^{n+1}|^{2n+2-i-j},$$
with equality iff $K$ is a Euclidean closed ball centered at $z$. -/
theorem heilLutwak_quermass_blaschkeSantalo {n i j : ℕ} (hn : 1 ≤ n)
    (hi : i ≤ n) (hj : j ≤ n) (hij : n ≤ i + j)
    (K : ConvexBody (EuclideanAmbient n)) (z : EuclideanAmbient n)
    (hz : z ∈ interior (K : Set (EuclideanAmbient n))) :
    ConvexBody.quermassintegralMixed i K ^ (n + 1 - j) *
        ConvexBody.quermassintegralMixed j (euclideanPolarAt K z hz) ^ (n + 1 - i) ≥
      ConvexBody.unitBallVol (n + 1) ^ (2 * n + 2 - i - j) ∧
      (ConvexBody.quermassintegralMixed i K ^ (n + 1 - j) *
          ConvexBody.quermassintegralMixed j (euclideanPolarAt K z hz) ^ (n + 1 - i) =
        ConvexBody.unitBallVol (n + 1) ^ (2 * n + 2 - i - j) ↔
        ∃ r : ℝ, 0 < r ∧ (K : Set (EuclideanAmbient n)) = euclideanGeodesicBall z r) := by
  set Kz := euclideanPolarAt K z hz; set V := ConvexBody.unitBallVol (n + 1)
  have hV_pos : 0 < V := ConvexBody.unitBallVol_pos (n + 1)
  have hKz_int : (interior (Kz : Set (EuclideanAmbient n))).Nonempty := by
    change (interior (euclideanPolarAt K z hz : Set (EuclideanAmbient n))).Nonempty
    rw [euclideanPolarAt_def, ConvexBody.coe_vadd]
    have himg := (Homeomorph.vadd z).image_interior
      ((((-z) +ᵥ K).polarBody (zero_mem_interior_neg_vadd K z hz) :
        ConvexBody (EuclideanAmbient n)) : Set (EuclideanAmbient n))
    have hset : z +ᵥ ((((-z) +ᵥ K).polarBody (zero_mem_interior_neg_vadd K z hz) :
          ConvexBody (EuclideanAmbient n)) : Set (EuclideanAmbient n)) =
        (Homeomorph.vadd z) ''
          ((((-z) +ᵥ K).polarBody (zero_mem_interior_neg_vadd K z hz) :
            ConvexBody (EuclideanAmbient n)) : Set (EuclideanAmbient n)) := Set.image_vadd.symm
    rw [hset, ← himg]
    exact ⟨z +ᵥ (0 : EuclideanAmbient n), (0 : EuclideanAmbient n),
      ConvexBody.zero_mem_interior_polarBody ((-z) +ᵥ K) (zero_mem_interior_neg_vadd K z hz), rfl⟩
  have hWi_pos := ConvexBody.quermassintegralMixed_pos_of_nonempty_interior i ⟨z, hz⟩
  have hWj_pos := ConvexBody.quermassintegralMixed_pos_of_nonempty_interior j hKz_int
  have hWni_pos := ConvexBody.quermassintegralMixed_pos_of_nonempty_interior (n - i) hKz_int
  obtain ⟨hfirey_le, hfirey_eq⟩ :=
    firey_quermass_blaschkeSantalo (i := i) (j := n - i) hn (by omega) K z hz
  rw [show n + 1 - (n - i) = i + 1 by omega] at hfirey_le hfirey_eq
  have hlog : ConvexBody.quermassintegralMixed (n - i) Kz ^ (n + 1 - j) * V ^ (i + j - n) ≤
      ConvexBody.quermassintegralMixed j Kz ^ (i + 1) := by
    let a : Fin (i + 2) → ℝ := fun s ↦ ConvexBody.quermassintegralMixed (n - i + s.1) Kz
    have hpow := ConvexBody.pow_ge_mul_pow_of_log_concave (a := a) (by omega)
      (fun s ↦ ConvexBody.quermassintegralMixed_pos_of_nonempty_interior _ hKz_int)
      (fun s hs1 hs2 ↦ by
        have hlc := ConvexBody.quermassintegralMixed_pred_mul_succ_le_sq
          (d := n + 1) (r := n - i + s) (by omega) (by omega) Kz
        simpa only [a, show n - i + (s - 1) = n - i + s - 1 by omega,
          show n - i + (s + 1) = n - i + s + 1 by omega] using hlc)
      (j - (n - i)) (by omega)
    have ha0 : a 0 = ConvexBody.quermassintegralMixed (n - i) Kz := by simp [a]
    have ham : a ⟨i + 1, by omega⟩ = V := by
      simp only [a, show n - i + (i + 1) = n + 1 by omega, ConvexBody.quermassintegralMixed_self, V]
    have har : a ⟨j - (n - i), by omega⟩ = ConvexBody.quermassintegralMixed j Kz := by
      simp only [a, show n - i + (j - (n - i)) = j by omega]
    rw [ha0, ham, har] at hpow
    rwa [show i + 1 - (j - (n - i)) = n + 1 - j by omega,
      show j - (n - i) = i + j - n by omega] at hpow
  have hineq : ConvexBody.quermassintegralMixed i K ^ (n + 1 - j) *
        ConvexBody.quermassintegralMixed j Kz ^ (n + 1 - i) ≥ V ^ (2 * n + 2 - i - j) := by
    refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero i)
      (mul_nonneg (pow_nonneg hWi_pos.le _) (pow_nonneg hWj_pos.le _))
      (le_of_mul_le_mul_left ?_ (pow_pos hWni_pos ((n + 1 - i) * (n + 1 - j))))
    rw [heilLutwak_power_lhs hi hj hij, heilLutwak_power_rhs]
    exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg hV_pos.le _) hfirey_le _)
      (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hWni_pos.le _) (pow_nonneg hV_pos.le _)) hlog _)
      (pow_nonneg (mul_nonneg (pow_nonneg hWni_pos.le _) (pow_nonneg hV_pos.le _)) _)
      (pow_nonneg (mul_nonneg (pow_nonneg hWi_pos.le _) (pow_nonneg hWni_pos.le _)) _)
  refine ⟨hineq, ⟨fun heq ↦ hfirey_eq.mp (le_antisymm ?_ hfirey_le),
    fun ⟨r, hr_pos, hr_eq⟩ ↦ heilLutwak_ball_witness hi hj K z hz hr_pos hr_eq⟩⟩
  by_contra hnot
  have hlt : V ^ (2 * n + 2 - i - (n - i)) <
      ConvexBody.quermassintegralMixed i K ^ (i + 1) *
        ConvexBody.quermassintegralMixed (n - i) Kz ^ (n + 1 - i) := lt_of_not_ge hnot
  have hprod_gt := lt_of_lt_of_le
    (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hlt (pow_nonneg hV_pos.le _) (by omega : n + 1 - j ≠ 0))
      (pow_pos (mul_pos (pow_pos hWni_pos (n + 1 - j)) (pow_pos hV_pos (i + j - n)))
        (n + 1 - i)))
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hWni_pos.le _) (pow_nonneg hV_pos.le _)) hlog
        (n + 1 - i))
      (pow_nonneg (mul_nonneg (pow_nonneg hWi_pos.le _) (pow_nonneg hWni_pos.le _)) _))
  change (V ^ (2 * n + 2 - i - (n - i))) ^ (n + 1 - j) *
      (ConvexBody.quermassintegralMixed (n - i) Kz ^ (n + 1 - j) * V ^ (i + j - n)) ^ (n + 1 - i) <
    (ConvexBody.quermassintegralMixed i K ^ (i + 1) *
        ConvexBody.quermassintegralMixed (n - i) Kz ^ (n + 1 - i)) ^ (n + 1 - j) *
      (ConvexBody.quermassintegralMixed j Kz ^ (i + 1)) ^ (n + 1 - i) at hprod_gt
  rw [← heilLutwak_power_lhs hi hj hij, ← heilLutwak_power_rhs] at hprod_gt
  have hprod_eq : ConvexBody.quermassintegralMixed (n - i) Kz ^ ((n + 1 - i) * (n + 1 - j)) *
        (V ^ (2 * n + 2 - i - j)) ^ (i + 1) =
      ConvexBody.quermassintegralMixed (n - i) Kz ^ ((n + 1 - i) * (n + 1 - j)) *
        (ConvexBody.quermassintegralMixed i K ^ (n + 1 - j) *
          ConvexBody.quermassintegralMixed j Kz ^ (n + 1 - i)) ^ (i + 1) := by
    rw [heq]
  exact lt_irrefl _ (hprod_eq ▸ hprod_gt)

end SpaceForm
