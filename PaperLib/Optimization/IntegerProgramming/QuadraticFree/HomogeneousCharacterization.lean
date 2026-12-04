/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ConicRepresentation
public import PaperLib.Optimization.IntegerProgramming.QuadraticFree.Basic

import PaperLib.Analysis.Convex.Straszewicz
import PaperLib.Optimization.Conic.ProperCone
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Characterization of Full-Dimensional Maximal Homogeneous Quadratic-Free Sets

Finite-dimensional characterization of full-dimensional maximal `quadCone E F`-free closed convex
sets via non-expansive sphere maps (Muñoz, Paat, and Serrano 2025, Theorems 1.1 and 1.2), together
with bounded-multiplier conic representation on compact subsets of the unit sphere:

1. **Cone structure and representation (`exists_isSphereNonexpansive_eq_gammaCone`)**: every
   full-dimensional maximal `quadCone E F`-free closed convex set `K` in `WithLp 2 (E × F)` (for
   finite-dimensional real inner product spaces with `Nontrivial F`) is a closed convex cone
   equal to `gammaCone (fun β ↦ (Γ β : E))` for a sphere-nonexpansive map
   `Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1` satisfying
   `(0 : E) ∉ convexHull ℝ (Set.range (fun β ↦ (Γ β : E)))`.
2. **Exact characterization (`isMaximalQuadFree_gammaCone_iff`)**: for any sphere map
   `Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1` on finite-dimensional real inner
   product spaces with `Nontrivial F`, `gammaCone (fun β ↦ (Γ β : E))` is a full-dimensional
   maximal `quadCone E F`-free set if and only if `IsSphereNonexpansive Γ` and
   `(0 : E) ∉ convexHull ℝ (Set.range (fun β ↦ (Γ β : E)))`. The sufficiency direction constructs
   explicit exposing sequences in `quadCone E F` for every exposed ray of the polar cone.
3. **Uniformly bounded conic representation**
   (`exists_finrank_conic_rep_of_isClosed_gammaConeSlice`): when `Γ : Metric.sphere (0 : F) 1 → E`
   is continuous and `gammaCone Γ` is full-dimensional, any valid linear inequality `⟪w, z⟫_ℝ ≤ 0`
   on `gammaConeSlice Γ J` (for closed `J ⊆ sphere 0 1`) is represented by at most
   `Module.finrank ℝ (WithLp 2 (E × F))` normals `gammaNormal Γ β_i` with `β_i ∈ J` and nonnegative
   weights bounded uniformly by `τ * ‖w‖`.
4. **Non-vacuity and sharpness witnesses**: confirmation of the maximal `orthogonalPairGamma`
   witness via `isMaximalQuadFree_gammaCone_iff`, failure of the representation when `F` is
   trivial (`EuclideanSpace ℝ (Fin 0)`), and failure of conic representation without continuity
   of `Γ` on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.Optimization.QuadraticFree.isCone_of_isMaximalQuadFree_quadCone`
- `PaperLib.Optimization.QuadraticFree.exists_finrank_conic_rep_of_isClosed_gammaConeSlice`
- `PaperLib.Optimization.QuadraticFree.exists_isExposingSeq_quadCone_of_isExposedRay_gammaNormal`
- `PaperLib.Optimization.QuadraticFree.exists_isSphereNonexpansive_eq_gammaCone`
- `PaperLib.Optimization.QuadraticFree.isMaximalQuadFree_gammaCone_of_isSphereNonexpansive`
- `PaperLib.Optimization.QuadraticFree.isSphereNonexpansive_of_isMaximalQuadFree_gammaCone`
- `PaperLib.Optimization.QuadraticFree.isMaximalQuadFree_gammaCone_iff`
-/

public section

open Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace PaperLib.Optimization.QuadraticFree

private lemma withLp_prod_ext' {p : ENNReal} {α β : Type*}
    {x y : WithLp p (α × β)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  (WithLp.equiv p (α × β)).injective (Prod.ext h1 h2)

private lemma withLp_sum_fst {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → WithLp 2 (E × F)) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (WithLp.fstL 2 ℝ E F) f s

private lemma withLp_sum_snd {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → WithLp 2 (E × F)) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  map_sum (WithLp.sndL 2 ℝ E F) f s

private lemma eucl_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private def flipFst {E F : Type*} [Neg E] (z : WithLp 2 (E × F)) : WithLp 2 (E × F) :=
  WithLp.toLp 2 (-z.fst, z.snd)

@[simp] private lemma flipFst_fst {E F : Type*} [Neg E] (z : WithLp 2 (E × F)) :
    (flipFst z).fst = -z.fst := rfl

@[simp] private lemma flipFst_snd {E F : Type*} [Neg E] (z : WithLp 2 (E × F)) :
    (flipFst z).snd = z.snd := rfl

@[simp] private lemma flipFst_zero {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] :
    flipFst (0 : WithLp 2 (E × F)) = 0 :=
  withLp_prod_ext' (by simp) (by simp)

private lemma flipFst_flipFst {E F : Type*} [InvolutiveNeg E] (z : WithLp 2 (E × F)) :
    flipFst (flipFst z) = z :=
  withLp_prod_ext' (neg_neg _) rfl

private lemma continuous_flipFst {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] :
    Continuous (flipFst : WithLp 2 (E × F) → WithLp 2 (E × F)) :=
  (WithLp.prod_continuous_toLp 2 E F).comp
    ((WithLp.continuous_fst 2 E F).neg.prodMk (WithLp.continuous_snd 2 E F))

private lemma continuous_gammaNormal' {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {Γ : Metric.sphere (0 : F) 1 → E} (hΓ : Continuous Γ) : Continuous (gammaNormal Γ) := by
  rw [show gammaNormal Γ = fun β ↦ WithLp.toLp 2 (-Γ β, (β : F)) from funext (gammaNormal_def Γ)]
  exact (WithLp.prod_continuous_toLp 2 E F).comp (hΓ.neg.prodMk continuous_subtype_val)

private lemma norm_flipFst {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (z : WithLp 2 (E × F)) : ‖flipFst z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  simp [flipFst]

private lemma inner_flipFst_comm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z w : WithLp 2 (E × F)) :
    ⟪z, flipFst w⟫_ℝ = ⟪w, flipFst z⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, flipFst_fst, flipFst_snd, inner_neg_right]
  rw [real_inner_comm z.fst w.fst, real_inner_comm z.snd w.snd]

private lemma quadDiff_add_smul {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z w : WithLp 2 (E × F)) (t : ℝ) :
    ‖(z + t • w).snd‖ ^ 2 - ‖(z + t • w).fst‖ ^ 2 =
      (‖z.snd‖ ^ 2 - ‖z.fst‖ ^ 2) + 2 * t * ⟪z, flipFst w⟫_ℝ +
        t ^ 2 * (‖w.snd‖ ^ 2 - ‖w.fst‖ ^ 2) := by
  have h1 : ‖z.fst + t • w.fst‖ ^ 2 =
      ‖z.fst‖ ^ 2 + 2 * t * ⟪z.fst, w.fst⟫_ℝ + t ^ 2 * ‖w.fst‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have h2 : ‖z.snd + t • w.snd‖ ^ 2 =
      ‖z.snd‖ ^ 2 + 2 * t * ⟪z.snd, w.snd⟫_ℝ + t ^ 2 * ‖w.snd‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd]
  rw [h1, h2, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, flipFst_fst, flipFst_snd, inner_neg_right]; ring

/-! ### 1. Conical structure of full-dimensional maximal `Q_h`-free sets -/

section ConeStructure

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every full-dimensional maximal `quadCone E F`-free closed convex set `K` is a cone:
`0 ∈ K` and `t • z ∈ K` for all `z ∈ K` and `0 ≤ t`. -/
theorem isCone_of_isMaximalQuadFree_quadCone [Nontrivial F] {K : Set (WithLp 2 (E × F))}
    (hfull : IsFullDim K) (hmax : IsMaximalQuadFree (quadCone E F) K) :
    (0 : WithLp 2 (E × F)) ∈ K ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃z : WithLp 2 (E × F)⦄, z ∈ K → t • z ∈ K := by
  let C : Set (WithLp 2 (E × F)) := closure (PointedCone.hull ℝ K : Set (WithLp 2 (E × F)))
  have hK_sub : K ⊆ C := Set.Subset.trans PointedCone.subset_hull subset_closure
  have hhull_le : ∀ w ∈ (PointedCone.hull ℝ K : Set (WithLp 2 (E × F))), ‖w.snd‖ ≤ ‖w.fst‖ := by
    intro w hw
    rw [PointedCone.coe_hull_eq_setOf_smul_convexHull hfull.nonempty,
      hmax.convex.convexHull_eq] at hw
    obtain ⟨t, _, k, hk, rfl⟩ := hw
    rw [WithLp.smul_snd, WithLp.smul_fst, norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left
      (norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim hmax.isQuadFree hfull hk) (norm_nonneg t)
  have hC_le : ∀ w ∈ C, ‖w.snd‖ ≤ ‖w.fst‖ :=
    closure_minimal (fun w hw ↦ hhull_le w hw) <|
      isClosed_le (continuous_norm.comp (WithLp.continuous_snd 2 E F))
        (continuous_norm.comp (WithLp.continuous_fst 2 E F))
  have hC_qf : IsQuadFree (quadCone E F) C :=
    isQuadFree_quadCone_of_forall_norm_snd_le isClosed_closure
      (PointedCone.hull ℝ K).convex.closure hC_le
  have hC_eq : C = K := hmax.eq_of_subset hC_qf hK_sub
  refine ⟨hC_eq ▸ subset_closure (PointedCone.hull ℝ K).zero_mem, fun t ht z hz ↦ ?_⟩
  rw [← hC_eq]
  exact subset_closure ((PointedCone.hull ℝ K).smul_mem ht (PointedCone.subset_hull hz))

end ConeStructure

/-! ### 2. Necessity: `thmHCGamma` and `(⇒)` of `thmHQuad` -/

section Necessity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private noncomputable def coneOfMaximalQuadFree [Nontrivial F] {K : Set (WithLp 2 (E × F))}
    (hfull : IsFullDim K) (hmax : IsMaximalQuadFree (quadCone E F) K) :
    ProperCone ℝ (WithLp 2 (E × F)) where
  carrier := K
  add_mem' {x y} hx hy := by
    have hcone := isCone_of_isMaximalQuadFree_quadCone hfull hmax
    have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y ∈ K :=
      hmax.convex hx hy (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_add, smul_smul] using hcone.2 (by norm_num : (0 : ℝ) ≤ 2) hmid
  zero_mem' := (isCone_of_isMaximalQuadFree_quadCone hfull hmax).1
  smul_mem' c _ hz := (isCone_of_isMaximalQuadFree_quadCone hfull hmax).2 c.2 hz
  isClosed' := hmax.isClosed

private lemma flipFst_mem_of_mem_polar_of_norm_le [Nontrivial F] {K : Set (WithLp 2 (E × F))}
    (hfull : IsFullDim K) (hmax : IsMaximalQuadFree (quadCone E F) K)
    {p : WithLp 2 (E × F)}
    (hp : p ∈ (coneOfMaximalQuadFree hfull hmax).polar) (hnorm : ‖p.snd‖ ≤ ‖p.fst‖) :
    flipFst p ∈ K := by
  let q := flipFst p
  let Kalg : Set (WithLp 2 (E × F)) := {w | ∃ z ∈ K, ∃ t : ℝ, 0 ≤ t ∧ w = z + t • q}
  let C : Set (WithLp 2 (E × F)) := closure Kalg
  have hKalg_conv : Convex ℝ Kalg := by
    rintro _ ⟨z₁, hz₁, t₁, ht₁, rfl⟩ _ ⟨z₂, hz₂, t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a • z₁ + b • z₂, hmax.convex hz₁ hz₂ ha hb hab, a * t₁ + b * t₂, by positivity, ?_⟩
    simp only [smul_add, smul_smul]; rw [add_smul]; abel
  have hKalg_le : ∀ w ∈ Kalg, ‖w.snd‖ ≤ ‖w.fst‖ := by
    rintro _ ⟨z, hz, t, ht, rfl⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_nonpos]
    have h1 : ‖z.snd‖ ^ 2 - ‖z.fst‖ ^ 2 ≤ 0 := by
      rw [sub_nonpos, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      exact norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim hmax.isQuadFree hfull hz
    have h2 : ⟪z, flipFst q⟫_ℝ ≤ 0 := by
      rw [show flipFst q = p from flipFst_flipFst p]
      exact (ProperCone.mem_polar_iff.mp hp) z hz
    have h3 : ‖q.snd‖ ^ 2 - ‖q.fst‖ ^ 2 ≤ 0 := by
      rw [sub_nonpos, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]; simpa [q] using hnorm
    rw [quadDiff_add_smul]; nlinarith [sq_nonneg t]
  have hC_le : ∀ w ∈ C, ‖w.snd‖ ≤ ‖w.fst‖ :=
    closure_minimal (fun w hw ↦ hKalg_le w hw) <|
      isClosed_le (continuous_norm.comp (WithLp.continuous_snd 2 E F))
        (continuous_norm.comp (WithLp.continuous_fst 2 E F))
  have hC_qf : IsQuadFree (quadCone E F) C :=
    isQuadFree_quadCone_of_forall_norm_snd_le isClosed_closure hKalg_conv.closure hC_le
  have hC_eq : C = K :=
    hmax.eq_of_subset hC_qf (fun z hz ↦ subset_closure ⟨z, hz, 0, le_rfl, by simp⟩)
  rw [← hC_eq]
  exact subset_closure ⟨0, (coneOfMaximalQuadFree hfull hmax).zero_mem, 1, zero_le_one, by simp [q]⟩

private lemma flipFst_mem_polar_of_norm_eq [Nontrivial F] {K : Set (WithLp 2 (E × F))}
    (hfull : IsFullDim K) (hmax : IsMaximalQuadFree (quadCone E F) K)
    {m : WithLp 2 (E × F)} (hm : m ∈ K) (hnorm : ‖m.fst‖ = ‖m.snd‖) :
    flipFst m ∈ (coneOfMaximalQuadFree hfull hmax).polar := by
  let Kcone := coneOfMaximalQuadFree hfull hmax
  rw [ProperCone.mem_polar_iff]; intro z hz; by_contra hpos; push Not at hpos
  let d : ℝ := ‖z.fst‖ ^ 2 - ‖z.snd‖ ^ 2
  have hd_nonneg : 0 ≤ d := by
    rw [sub_nonneg, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim hmax.isQuadFree hfull hz
  let t : ℝ := ⟪z, flipFst m⟫_ℝ / (d + 1)
  have ht_pos : 0 < t := div_pos hpos (by positivity)
  have hmtz : m + t • z ∈ Kcone := Kcone.add_mem hm (Kcone.smul_mem hz ht_pos.le)
  have hle0 : ‖(m + t • z).snd‖ ^ 2 - ‖(m + t • z).fst‖ ^ 2 ≤ 0 := by
    rw [sub_nonpos, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim hmax.isQuadFree hfull hmtz
  rw [quadDiff_add_smul, hnorm, sub_self, zero_add] at hle0
  have hquad : 2 * t * ⟪m, flipFst z⟫_ℝ + t ^ 2 * (-d) = t * (2 * ⟪z, flipFst m⟫_ℝ - t * d) := by
    rw [inner_flipFst_comm]; ring
  rw [show ‖z.snd‖ ^ 2 - ‖z.fst‖ ^ 2 = -d by dsimp [d]; ring, hquad] at hle0
  have htd : t * d < ⟪z, flipFst m⟫_ℝ := by
    change (⟪z, flipFst m⟫_ℝ / (d + 1)) * d < ⟪z, flipFst m⟫_ℝ
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith
  nlinarith

private lemma polar_not_subset_ray [Nontrivial F] {K : Set (WithLp 2 (E × F))}
    (hfull : IsFullDim K) (hmax : IsMaximalQuadFree (quadCone E F) K)
    (p : WithLp 2 (E × F)) :
    ¬ ((coneOfMaximalQuadFree hfull hmax).polar : Set (WithLp 2 (E × F))) ⊆
        {q | ∃ t : ℝ, 0 ≤ t ∧ q = t • p} := by
  intro hsub; let Kcone := coneOfMaximalQuadFree hfull hmax
  have hmem_of_inner : ∀ z : WithLp 2 (E × F), ⟪z, p⟫_ℝ ≤ 0 → z ∈ K := fun z hz ↦ by
    have hzpol : z ∈ Kcone.polar.polar := ProperCone.mem_polar_iff.mpr fun q hq ↦ by
      obtain ⟨t, ht, rfl⟩ := hsub hq; rw [real_inner_smul_left, real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos ht hz
    rwa [ProperCone.polar_polar] at hzpol
  by_cases hpsnd : p.snd = 0
  · obtain ⟨y₀, hy₀⟩ := exists_ne (0 : F)
    have hle := norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim hmax.isQuadFree hfull
      (hmem_of_inner (WithLp.toLp 2 (0, y₀)) (by rw [WithLp.prod_inner_apply]; simp [hpsnd]))
    simp only [WithLp.toLp_snd, WithLp.toLp_fst, norm_zero] at hle
    exact hy₀ (norm_le_zero_iff.mp hle)
  · have hzK : WithLp.toLp 2 (0, -p.snd) ∈ K := hmem_of_inner _ (by
      rw [WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, inner_zero_left, inner_neg_left, zero_add,
        Right.neg_nonpos_iff]; exact real_inner_self_nonneg)
    have hle := norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim hmax.isQuadFree hfull hzK
    simp only [WithLp.toLp_snd, WithLp.toLp_fst, norm_neg, norm_zero] at hle
    exact hpsnd (norm_le_zero_iff.mp hle)

private lemma norm_fst_eq_norm_snd_of_isExposedRay_polar [Nontrivial F]
    {K : Set (WithLp 2 (E × F))} (hfull : IsFullDim K)
    (hmax : IsMaximalQuadFree (quadCone E F) K) {p : WithLp 2 (E × F)}
    (hp : PointedCone.IsExposedRay
      ((coneOfMaximalQuadFree hfull hmax).polar : Set (WithLp 2 (E × F))) p) :
    ‖p.fst‖ = ‖p.snd‖ := by
  let Kcone := coneOfMaximalQuadFree hfull hmax
  change PointedCone.IsExposedRay (Kcone.polar.toPointedCone : Set (WithLp 2 (E × F))) p at hp
  rw [PointedCone.isExposedRay_coe_iff_exists_inner] at hp
  obtain ⟨hp0, hp_mem, w, hw_nonpos, hw_zero⟩ := hp
  have hwK : w ∈ K := by
    have h1 : w ∈ Kcone.polar.polar := ProperCone.mem_polar_iff.mpr fun q hq ↦ by
      rw [real_inner_comm]; exact hw_nonpos q hq
    rwa [ProperCone.polar_polar] at h1
  have hnw_notK : -w ∉ K := fun hnw ↦ polar_not_subset_ray hfull hmax p fun q hq ↦ by
    have h2 : ⟪-w, q⟫_ℝ ≤ 0 := (ProperCone.mem_polar_iff.mp hq) (-w) hnw
    rw [inner_neg_left, neg_nonpos] at h2
    exact (hw_zero q hq).mp (le_antisymm (hw_nonpos q hq) h2)
  have hz_seq : ∀ k : ℕ, ∃ z ∈ K,
      ‖(z + (w + ((k : ℝ) + 1)⁻¹ • p)).fst‖ < ‖(z + (w + ((k : ℝ) + 1)⁻¹ • p)).snd‖ := by
    intro k
    let w_k := w + ((k : ℝ) + 1)⁻¹ • p
    have hw_k_notK : w_k ∉ K := by
      intro hmem
      have hle : ⟪w_k, p⟫_ℝ ≤ 0 := (ProperCone.mem_polar_iff.mp hp_mem) w_k hmem
      have hw_p : ⟪w, p⟫_ℝ = 0 := (hw_zero p hp_mem).mpr ⟨1, zero_le_one, (one_smul ℝ p).symm⟩
      rw [inner_add_left, hw_p, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
      have hpos : 0 < ((k : ℝ) + 1)⁻¹ * ‖p‖ ^ 2 := by positivity
      linarith
    let S_k : Set (WithLp 2 (E × F)) := {u | ∃ z ∈ K, ∃ t : ℝ, 0 ≤ t ∧ u = z + t • w_k}
    have hS_conv : Convex ℝ S_k := by
      rintro _ ⟨z₁, hz₁, t₁, ht₁, rfl⟩ _ ⟨z₂, hz₂, t₂, ht₂, rfl⟩ a b ha hb hab
      refine ⟨a • z₁ + b • z₂, hmax.convex hz₁ hz₂ ha hb hab, a * t₁ + b * t₂, by positivity, ?_⟩
      simp only [smul_add, smul_smul]; rw [add_smul]; abel
    have hK_sub : K ⊆ closure S_k := fun z hz ↦ subset_closure ⟨z, hz, 0, le_rfl, by simp⟩
    have hw_k_mem : w_k ∈ closure S_k :=
      subset_closure ⟨0, Kcone.zero_mem, 1, zero_le_one, by simp⟩
    have hnot_qf : ¬ IsQuadFree (quadCone E F) (closure S_k) := fun hqf ↦
      hw_k_notK (hmax.eq_of_subset hqf hK_sub ▸ hw_k_mem)
    have hnot_le : ¬ ∀ u ∈ closure S_k, ‖u.snd‖ ≤ ‖u.fst‖ := fun hle ↦
      hnot_qf (isQuadFree_quadCone_of_forall_norm_snd_le isClosed_closure hS_conv.closure hle)
    push Not at hnot_le
    obtain ⟨u, hu_cl, hu_lt⟩ := hnot_le
    let U : Set (WithLp 2 (E × F)) := {v | ‖v.fst‖ < ‖v.snd‖}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_norm.comp (WithLp.continuous_fst 2 E F))
        (continuous_norm.comp (WithLp.continuous_snd 2 E F))
    obtain ⟨v, hv_U, hv_S⟩ := mem_closure_iff.mp hu_cl U hU_open hu_lt
    obtain ⟨z, hzK, t, ht, rfl⟩ := hv_S
    have ht_pos : 0 < t := lt_of_le_of_ne ht fun ht0 ↦ by
      subst ht0
      have h1 : ‖z.snd‖ ≤ ‖z.fst‖ :=
        norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim hmax.isQuadFree hfull hzK
      have h2 : ‖z.fst‖ < ‖z.snd‖ := by simpa [U] using hv_U
      linarith
    refine ⟨t⁻¹ • z, Kcone.smul_mem hzK (inv_nonneg.mpr ht_pos.le), ?_⟩
    have hsmul : t⁻¹ • (z + t • w_k) = t⁻¹ • z + w_k := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    change ‖(t⁻¹ • z + w_k).fst‖ < ‖(t⁻¹ • z + w_k).snd‖
    rw [← hsmul, WithLp.smul_fst, WithLp.smul_snd, norm_smul, norm_smul]
    exact mul_lt_mul_of_pos_left hv_U (norm_pos_iff.mpr (inv_ne_zero ht_pos.ne'))
  choose z hzK hzlt using hz_seq
  let lam : ℕ → ℝ := fun k ↦ (1 + ‖z k‖)⁻¹
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ inv_pos.mpr (by positivity)
  have hlam_le : ∀ k, lam k ≤ 1 := fun k ↦ inv_le_one_of_one_le₀ (by linarith [norm_nonneg (z k)])
  let seq : ℕ → WithLp 2 (E × F) × ℝ := fun k ↦ (lam k • z k, lam k)
  let B : Set (WithLp 2 (E × F) × ℝ) :=
    Metric.closedBall (0 : WithLp 2 (E × F)) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hB_comp : IsCompact B := (isCompact_closedBall _ 1).prod isCompact_Icc
  have hseq_mem : ∀ k, seq k ∈ B := fun k ↦ by
    refine ⟨?_, ⟨(hlam_pos k).le, hlam_le k⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (hlam_pos k).le,
      show lam k * ‖z k‖ = ‖z k‖ / (1 + ‖z k‖) by dsimp [lam]; rw [div_eq_mul_inv, mul_comm],
      div_le_one (by positivity)]
    linarith
  obtain ⟨⟨z_inf, t_inf⟩, hzB, φ, hφ_mono, hφ_tend⟩ := hB_comp.tendsto_subseq hseq_mem
  have ht_z : Tendsto (fun k ↦ lam (φ k) • z (φ k)) atTop (𝓝 z_inf) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have ht_t : Tendsto (fun k ↦ lam (φ k)) atTop (𝓝 t_inf) :=
    (continuous_snd.tendsto _).comp hφ_tend
  have hz_inf_K : z_inf ∈ K := hmax.isClosed.mem_of_tendsto ht_z
    (Eventually.of_forall fun k ↦ Kcone.smul_mem (hzK (φ k)) (hlam_pos (φ k)).le)
  let wseq : ℕ → WithLp 2 (E × F) := fun k ↦ w + ((φ k : ℝ) + 1)⁻¹ • p
  have hw_seq_tend : Tendsto wseq atTop (𝓝 w) := by
    have hnat : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    simpa [wseq] using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp hnat).smul_const p)
  have hnorm_sum_eq : ‖z_inf‖ + t_inf = 1 := by
    have h1 : ∀ k, ‖lam (φ k) • z (φ k)‖ + lam (φ k) = 1 := fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hlam_pos (φ k)).le]
      dsimp [lam]
      have hpos : 0 < 1 + ‖z (φ k)‖ := by positivity
      field_simp [hpos.ne']; ring
    have hconst : (fun k ↦ ‖lam (φ k) • z (φ k)‖ + lam (φ k)) = fun _ ↦ (1 : ℝ) := funext h1
    exact tendsto_nhds_unique (ht_z.norm.add ht_t) (hconst ▸ tendsto_const_nhds)
  have hn_eq : ∀ n : WithLp 2 (E × F), n ≠ 0 → n ∈ Kcone.polar → ‖n.fst‖ = ‖n.snd‖ →
      ⟪w, n⟫_ℝ = 0 → ‖p.fst‖ = ‖p.snd‖ := by
    intro n hn0 hn_pol hnn hwn
    obtain ⟨c, hc, hnc⟩ := (hw_zero n hn_pol).mp hwn
    have hc_ne : c ≠ 0 := fun hc0 ↦ hn0 (by simpa [hc0] using hnc)
    have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc_ne)
    have h1 : c * ‖p.fst‖ = c * ‖p.snd‖ := by
      calc c * ‖p.fst‖ = ‖c • p.fst‖ := by
            rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
        _ = ‖(c • p).fst‖ := rfl
        _ = ‖n.fst‖ := by rw [← hnc]
        _ = ‖n.snd‖ := hnn
        _ = ‖(c • p).snd‖ := by rw [hnc]
        _ = ‖c • p.snd‖ := rfl
        _ = c * ‖p.snd‖ := by rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    exact mul_left_cancel₀ hc_pos.ne' h1
  rcases eq_or_lt_of_le hzB.2.1 with ht0 | ht_pos
  · have hz_inf_norm : ‖z_inf‖ = 1 := by linarith
    have hz_inf_ne : z_inf ≠ 0 := fun h0 ↦ by simp [h0] at hz_inf_norm
    have hcomb_tend : Tendsto (fun k ↦ lam (φ k) • (z (φ k) + wseq k)) atTop (𝓝 z_inf) := by
      have h2 : Tendsto (fun k ↦ lam (φ k) • wseq k) atTop (𝓝 0) := by
        have hsm := ht_t.smul hw_seq_tend
        rwa [show t_inf = 0 from ht0.symm, zero_smul] at hsm
      simpa [smul_add] using ht_z.add h2
    have hfst_le_snd : ‖z_inf.fst‖ ≤ ‖z_inf.snd‖ := by
      refine le_of_tendsto_of_tendsto
        ((continuous_norm.comp (WithLp.continuous_fst 2 E F)).tendsto z_inf |>.comp hcomb_tend)
        ((continuous_norm.comp (WithLp.continuous_snd 2 E F)).tendsto z_inf |>.comp hcomb_tend)
        (Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_def]
      rw [WithLp.smul_fst, WithLp.smul_snd, norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hzlt (φ k)).le (norm_nonneg _)
    have hz_inf_eq : ‖z_inf.fst‖ = ‖z_inf.snd‖ :=
      le_antisymm hfst_le_snd
        (norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim hmax.isQuadFree hfull hz_inf_K)
    let n := flipFst z_inf
    have hn_pol : n ∈ Kcone.polar := flipFst_mem_polar_of_norm_eq hfull hmax hz_inf_K hz_inf_eq
    have hn_ne : n ≠ 0 := fun h0 ↦ hz_inf_ne (by
      have := congrArg flipFst h0; simpa [n, flipFst_flipFst] using this)
    have hnn : ‖n.fst‖ = ‖n.snd‖ := by simpa [n] using hz_inf_eq
    have hwn_ge : 0 ≤ ⟪w, n⟫_ℝ := by
      have hterm_pos : ∀ k, 0 < 2 * ⟪wseq k, flipFst (lam (φ k) • z (φ k))⟫_ℝ +
          lam (φ k) * (‖(wseq k).snd‖ ^ 2 - ‖(wseq k).fst‖ ^ 2) := fun k ↦ by
        have hlt_sq : 0 < ‖(z (φ k) + wseq k).snd‖ ^ 2 - ‖(z (φ k) + wseq k).fst‖ ^ 2 :=
          sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hzlt (φ k)))
        rw [← one_smul ℝ (wseq k), quadDiff_add_smul, one_pow, one_mul] at hlt_sq
        have hzk : ‖(z (φ k)).snd‖ ^ 2 - ‖(z (φ k)).fst‖ ^ 2 ≤ 0 := by
          rw [sub_nonpos, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
          exact norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim hmax.isQuadFree hfull (hzK (φ k))
        have hmid : 0 < 2 * ⟪z (φ k), flipFst (wseq k)⟫_ℝ +
            (‖(wseq k).snd‖ ^ 2 - ‖(wseq k).fst‖ ^ 2) := by linarith
        have hmul := mul_pos (hlam_pos (φ k)) hmid
        rw [inner_flipFst_comm] at hmul
        have hsmul_flip : lam (φ k) • flipFst (z (φ k)) = flipFst (lam (φ k) • z (φ k)) :=
          withLp_prod_ext' (by simp [flipFst]) (by simp [flipFst])
        have hre : lam (φ k) * (2 * ⟪wseq k, flipFst (z (φ k))⟫_ℝ +
            (‖(wseq k).snd‖ ^ 2 - ‖(wseq k).fst‖ ^ 2)) =
            2 * ⟪wseq k, flipFst (lam (φ k) • z (φ k))⟫_ℝ +
            lam (φ k) * (‖(wseq k).snd‖ ^ 2 - ‖(wseq k).fst‖ ^ 2) := by
          rw [← hsmul_flip, real_inner_smul_right]; ring
        rwa [hre] at hmul
      have hflip_tend : Tendsto (fun k ↦ flipFst (lam (φ k) • z (φ k))) atTop (𝓝 n) :=
        (continuous_flipFst.tendsto z_inf).comp ht_z
      have hquad_tend : Tendsto (fun k ↦
          2 * ⟪wseq k, flipFst (lam (φ k) • z (φ k))⟫_ℝ +
            lam (φ k) * (‖(wseq k).snd‖ ^ 2 - ‖(wseq k).fst‖ ^ 2))
          atTop (𝓝 (2 * ⟪w, n⟫_ℝ + 0)) := by
        refine (tendsto_const_nhds.mul (hw_seq_tend.inner hflip_tend)).add ?_
        have hsq_tend : Tendsto (fun k ↦ ‖(wseq k).snd‖ ^ 2 - ‖(wseq k).fst‖ ^ 2)
            atTop (𝓝 (‖w.snd‖ ^ 2 - ‖w.fst‖ ^ 2)) :=
          (((continuous_norm.comp (WithLp.continuous_snd 2 E F)).tendsto w).comp
            hw_seq_tend |>.pow 2).sub
            (((continuous_norm.comp (WithLp.continuous_fst 2 E F)).tendsto w).comp
              hw_seq_tend |>.pow 2)
        have hmul := ht_t.mul hsq_tend
        rwa [show t_inf = 0 from ht0.symm, zero_mul] at hmul
      have hlim := ge_of_tendsto hquad_tend (Eventually.of_forall fun k ↦ (hterm_pos k).le)
      linarith
    exact hn_eq n hn_ne hn_pol hnn (le_antisymm (hw_nonpos n hn_pol) hwn_ge)
  · have hz_tend : Tendsto (fun k ↦ z (φ k)) atTop (𝓝 (t_inf⁻¹ • z_inf)) := by
      have hinv : Tendsto (fun k ↦ (lam (φ k))⁻¹) atTop (𝓝 t_inf⁻¹) := ht_t.inv₀ ht_pos.ne'
      simpa [smul_smul, fun k ↦ inv_mul_cancel₀ (hlam_pos (φ k)).ne'] using hinv.smul ht_z
    let z₀ : WithLp 2 (E × F) := t_inf⁻¹ • z_inf
    have hz₀K : z₀ ∈ K := hmax.isClosed.mem_of_tendsto hz_tend
      (Eventually.of_forall fun k ↦ hzK (φ k))
    let m : WithLp 2 (E × F) := z₀ + w
    have hmK : m ∈ K := Kcone.add_mem hz₀K hwK
    have hm_ne : m ≠ 0 := fun h0 ↦ hnw_notK (by
      have hnw : -w = z₀ := eq_neg_of_add_eq_zero_right h0 |>.symm ▸ by simp
      exact hnw ▸ hz₀K)
    have hcomb_tend : Tendsto (fun k ↦ z (φ k) + wseq k) atTop (𝓝 m) := hz_tend.add hw_seq_tend
    have hfst_le_snd : ‖m.fst‖ ≤ ‖m.snd‖ := by
      refine le_of_tendsto_of_tendsto
        ((continuous_norm.comp (WithLp.continuous_fst 2 E F)).tendsto m |>.comp hcomb_tend)
        ((continuous_norm.comp (WithLp.continuous_snd 2 E F)).tendsto m |>.comp hcomb_tend)
        (Eventually.of_forall fun k ↦ (hzlt (φ k)).le)
    have hm_eq : ‖m.fst‖ = ‖m.snd‖ :=
      le_antisymm hfst_le_snd
        (norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim hmax.isQuadFree hfull hmK)
    let n := flipFst m
    have hn_pol : n ∈ Kcone.polar := flipFst_mem_polar_of_norm_eq hfull hmax hmK hm_eq
    have hn_ne : n ≠ 0 := fun h0 ↦ hm_ne (by
      have := congrArg flipFst h0; simpa [n, flipFst_flipFst] using this)
    have hnn : ‖n.fst‖ = ‖n.snd‖ := by simpa [n] using hm_eq
    have hmn0 : ⟪m, n⟫_ℝ = 0 := by
      rw [WithLp.prod_inner_apply]
      simp only [n, WithLp.ofLp_fst, WithLp.ofLp_snd, flipFst_fst, flipFst_snd, inner_neg_right,
        real_inner_self_eq_norm_sq, hm_eq]
      ring
    have hz₀_le : ⟪z₀, n⟫_ℝ ≤ 0 := (ProperCone.mem_polar_iff.mp hn_pol) z₀ hz₀K
    have hw_le : ⟪w, n⟫_ℝ ≤ 0 := hw_nonpos n hn_pol
    have hadd : ⟪z₀, n⟫_ℝ + ⟪w, n⟫_ℝ = 0 := by simpa [m, inner_add_left] using hmn0
    exact hn_eq n hn_ne hn_pol hnn (by linarith)

private lemma norm_snd_le_norm_fst_of_mem_polar [Nontrivial F] {K : Set (WithLp 2 (E × F))}
    (hfull : IsFullDim K) (hmax : IsMaximalQuadFree (quadCone E F) K) :
    ∀ q ∈ (coneOfMaximalQuadFree hfull hmax).polar, ‖q.snd‖ ≤ ‖q.fst‖ := by
  let Kcone := coneOfMaximalQuadFree hfull hmax
  have hsolid : Kcone.IsSolid := ProperCone.isSolid_iff.mpr (isFullDim_iff.mp hfull)
  have hdual_sal : (ProperCone.innerDual (Kcone : Set (WithLp 2 (E × F)))).IsSalient :=
    ProperCone.isSalient_innerDual_iff_isSolid.mpr hsolid
  have hpol_sal : ∀ p ∈ Kcone.polar, -p ∈ Kcone.polar → p = 0 := fun p hp hnp ↦ by
    have h1 : -p ∈ ProperCone.innerDual (Kcone : Set (WithLp 2 (E × F))) :=
      ProperCone.mem_polar_iff_neg_mem_innerDual.mp hp
    have h2 : -(-p) ∈ ProperCone.innerDual (Kcone : Set (WithLp 2 (E × F))) :=
      ProperCone.mem_polar_iff_neg_mem_innerDual.mp hnp
    simpa using hdual_sal h1 h2
  let R : Set (WithLp 2 (E × F)) :=
    {p ∈ (Kcone.polar : Set (WithLp 2 (E × F))) |
      PointedCone.IsExposedRay (Kcone.polar : Set (WithLp 2 (E × F))) p}
  have hgen : (Kcone.polar : Set (WithLp 2 (E × F))) = closure (PointedCone.hull ℝ R : Set _) :=
    PointedCone.eq_closure_hull_exposedRayGenerators Kcone.polar.toPointedCone
      Kcone.polar.isClosed hpol_sal
  have hR_norm : ∀ p ∈ R, ‖p.fst‖ = ‖p.snd‖ := fun p hp ↦
    norm_fst_eq_norm_snd_of_isExposedRay_polar hfull hmax hp.2
  have hR_pair : ∀ p₁ ∈ R, ∀ p₂ ∈ R,
      ⟪p₁.snd, p₂.snd⟫_ℝ ≤ ⟪-p₁.fst, -p₂.fst⟫_ℝ := by
    intro p₁ hp₁ p₂ hp₂
    have hq₁K : flipFst p₁ ∈ K :=
      flipFst_mem_of_mem_polar_of_norm_le hfull hmax hp₁.1 (hR_norm p₁ hp₁).symm.le
    have hle : ⟪flipFst p₁, p₂⟫_ℝ ≤ 0 := (ProperCone.mem_polar_iff.mp hp₂.1) (flipFst p₁) hq₁K
    rw [WithLp.prod_inner_apply] at hle
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, flipFst_fst, flipFst_snd, inner_neg_left] at hle
    rw [inner_neg_left, inner_neg_right, neg_neg]
    linarith
  have hhull_le : ∀ q ∈ (PointedCone.hull ℝ R : Set (WithLp 2 (E × F))), ‖q.snd‖ ≤ ‖q.fst‖ := by
    intro q hq
    obtain ⟨c, hcsupp, hc0, rfl⟩ := PointedCone.mem_hull_set.mp hq
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    have hfst : (c.sum fun p r ↦ r • p).fst = ∑ p ∈ c.support, c p • p.fst :=
      withLp_sum_fst c.support _
    have hsnd : (c.sum fun p r ↦ r • p).snd = ∑ p ∈ c.support, c p • p.snd :=
      withLp_sum_snd c.support _
    rw [hfst, hsnd, sum_inner, sum_inner]
    refine Finset.sum_le_sum fun p₁ hp₁ ↦ ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_le_sum fun p₂ hp₂ ↦ ?_
    simp only [real_inner_smul_left, real_inner_smul_right]
    have hprod : 0 ≤ c p₂ * c p₁ := mul_nonneg (hc0 p₂) (hc0 p₁)
    have hp_ineq := hR_pair p₁ (hcsupp hp₁) p₂ (hcsupp hp₂)
    rw [inner_neg_left, inner_neg_right, neg_neg] at hp_ineq
    nlinarith
  have hcl_le : ∀ q ∈ closure (PointedCone.hull ℝ R : Set (WithLp 2 (E × F))),
      ‖q.snd‖ ≤ ‖q.fst‖ :=
    closure_minimal (fun q hq ↦ hhull_le q hq) <|
      isClosed_le (continuous_norm.comp (WithLp.continuous_snd 2 E F))
        (continuous_norm.comp (WithLp.continuous_fst 2 E F))
  intro q hq
  exact hcl_le q (hgen ▸ hq)

/-- **Muñoz–Paat–Serrano (2025), Theorem 1.1 (`thmHCGamma`)**: every full-dimensional maximal
`quadCone E F`-free closed convex set `K ⊆ WithLp 2 (E × F)` (with `Nontrivial F` in finite
dimension) has the form `gammaCone (fun β ↦ (Γ β : E))` for a sphere-nonexpansive map
`Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1` satisfying
`(0 : E) ∉ convexHull ℝ (Set.range (fun β ↦ (Γ β : E)))`. -/
theorem exists_isSphereNonexpansive_eq_gammaCone [Nontrivial F] {K : Set (WithLp 2 (E × F))}
    (hfull : IsFullDim K) (hmax : IsMaximalQuadFree (quadCone E F) K) :
    ∃ Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1,
      IsSphereNonexpansive Γ ∧
      (0 : E) ∉ convexHull ℝ (Set.range fun β ↦ (Γ β : E)) ∧
      K = gammaCone fun β ↦ (Γ β : E) := by
  let Kcone := coneOfMaximalQuadFree hfull hmax
  have hexists_u : ∀ β : Metric.sphere (0 : F) 1,
      ∃ u : Metric.sphere (0 : E) 1, WithLp.toLp 2 (-(u : E), (β : F)) ∈ Kcone.polar := by
    intro β
    let φ : E → WithLp 2 (E × F) := fun u ↦ WithLp.toLp 2 (-u, (β : F))
    have hφ_aff : ∀ (a b : ℝ), a + b = 1 → ∀ u₁ u₂ : E, φ (a • u₁ + b • u₂) = a • φ u₁ + b • φ u₂ :=
      fun a b hab u₁ u₂ ↦ withLp_prod_ext'
        (by simp [φ, smul_neg]; abel)
        (by simp only [φ, WithLp.toLp_snd, WithLp.add_snd, WithLp.smul_snd, ← add_smul, hab,
          one_smul])
    have hφ_cont : Continuous φ :=
      (WithLp.prod_continuous_toLp 2 E F).comp (continuous_neg.prodMk continuous_const)
    let Sβ : Set (WithLp 2 (E × F)) := φ '' Metric.closedBall (0 : E) 1
    have hS_conv : Convex ℝ Sβ := by
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
      refine ⟨a • u₁ + b • u₂, (convex_closedBall (0 : E) 1) hu₁ hu₂ ha hb hab, ?_⟩
      exact hφ_aff a b hab u₁ u₂
    have hS_comp : IsCompact Sβ := (isCompact_closedBall (0 : E) 1).image hφ_cont
    have hnot_disj : ¬ Disjoint Sβ (Kcone.polar : Set (WithLp 2 (E × F))) := by
      intro hdisj
      obtain ⟨f, u, v, hu_sep, huv, hv_sep⟩ := geometric_hahn_banach_compact_closed
        hS_conv hS_comp Kcone.polar.convex Kcone.polar.isClosed hdisj
      have hv_neg : v < 0 := by simpa using hv_sep 0 Kcone.polar.zero_mem
      have hf_le0 : ∀ q ∈ Kcone.polar, 0 ≤ f q := fun q hq ↦ by
        by_contra hlt
        push Not at hlt
        have hq' := hv_sep ((v * (f q)⁻¹) • q)
          (Kcone.polar.smul_mem hq (mul_pos_of_neg_of_neg hv_neg (inv_lt_zero.mpr hlt)).le)
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hlt.ne, mul_one] at hq'
        exact hq'.false
      let z : WithLp 2 (E × F) := -(InnerProductSpace.toDual ℝ (WithLp 2 (E × F))).symm f
      have hzK : z ∈ K := by
        have hpol2 : z ∈ Kcone.polar.polar := by
          rw [ProperCone.mem_polar_iff]
          intro q hq
          have hz_eq : ⟪q, z⟫_ℝ = -f q := by
            simp only [z, inner_neg_right]
            rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
          linarith [hf_le0 q hq]
        rwa [ProperCone.polar_polar] at hpol2
      have hfz_gt : ∀ x ∈ Metric.closedBall (0 : E) 1, ⟪z.fst, x⟫_ℝ < ⟪z.snd, (β : F)⟫_ℝ := by
        intro x hx
        have hx_sep : f (φ x) < 0 := (hu_sep (φ x) ⟨x, hx, rfl⟩).trans (huv.trans hv_neg)
        have hcalc : -f (φ x) = -⟪z.fst, x⟫_ℝ + ⟪z.snd, (β : F)⟫_ℝ := by
          have : f (φ x) = -⟪z, φ x⟫_ℝ := by
            simp only [z, inner_neg_left, neg_neg]
            rw [InnerProductSpace.toDual_symm_apply]
          rw [this, WithLp.prod_inner_apply]
          simp only [φ, WithLp.ofLp_fst, WithLp.ofLp_snd, inner_neg_right]
          ring
        linarith
      have hz_fst_lt : ‖z.fst‖ < ⟪z.snd, (β : F)⟫_ℝ := by
        by_cases hzf : z.fst = 0
        · simpa [hzf] using hfz_gt 0 (Metric.mem_closedBall_self zero_le_one)
        · have hpos : 0 < ‖z.fst‖ := norm_pos_iff.mpr hzf
          have hu_mem : ‖z.fst‖⁻¹ • z.fst ∈ Metric.closedBall (0 : E) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
          have hlt := hfz_gt (‖z.fst‖⁻¹ • z.fst) hu_mem
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hpos.ne', one_mul] at hlt
          exact hlt
      have hcs : ⟪z.snd, (β : F)⟫_ℝ ≤ ‖z.snd‖ := by
        calc ⟪z.snd, (β : F)⟫_ℝ ≤ ‖z.snd‖ * ‖(β : F)‖ := real_inner_le_norm z.snd (β : F)
          _ = ‖z.snd‖ := by rw [norm_eq_of_mem_sphere β, mul_one]
      have hnormK := norm_snd_le_norm_fst_of_isQuadFree_of_isFullDim hmax.isQuadFree hfull hzK
      linarith
    rw [Set.not_disjoint_iff] at hnot_disj
    obtain ⟨q, ⟨u, hu_ball, rfl⟩, hq_pol⟩ := hnot_disj
    have hu_le : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball
    have hu_ge : 1 ≤ ‖u‖ := by
      have h := norm_snd_le_norm_fst_of_mem_polar hfull hmax _ hq_pol
      simpa [φ, norm_eq_of_mem_sphere β] using h
    exact ⟨⟨u, by simp [le_antisymm hu_le hu_ge]⟩, hq_pol⟩
  choose Γ hΓ_pol using hexists_u
  have hΓ_nonexp : IsSphereNonexpansive Γ := by
    rw [isSphereNonexpansive_iff_inner_le]
    intro β₁ β₂
    have hq₁ : WithLp.toLp 2 ((Γ β₁ : E), (β₁ : F)) ∈ K := by
      have hflip : flipFst (WithLp.toLp 2 (-(Γ β₁ : E), (β₁ : F))) =
          WithLp.toLp 2 ((Γ β₁ : E), (β₁ : F)) :=
        withLp_prod_ext' (by simp [flipFst]) (by simp [flipFst])
      rw [← hflip]
      exact flipFst_mem_of_mem_polar_of_norm_le hfull hmax (hΓ_pol β₁)
        (by simp [norm_eq_of_mem_sphere])
    have hineq : ⟪WithLp.toLp 2 ((Γ β₁ : E), (β₁ : F)),
        WithLp.toLp 2 (-(Γ β₂ : E), (β₂ : F))⟫_ℝ ≤ 0 :=
      (ProperCone.mem_polar_iff.mp (hΓ_pol β₂)) _ hq₁
    rw [WithLp.prod_inner_apply] at hineq
    simp only [inner_neg_right] at hineq
    linarith
  have hK_sub : K ⊆ gammaCone fun β ↦ (Γ β : E) := by
    intro z hz
    rw [mem_gammaCone_iff]
    intro β
    have hineq := (ProperCone.mem_polar_iff.mp (hΓ_pol β)) z hz
    rw [WithLp.prod_inner_apply] at hineq
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, inner_neg_right, real_inner_comm] at hineq
    exact hineq
  have hK_eq : K = gammaCone fun β ↦ (Γ β : E) :=
    (hmax.eq_of_subset (isQuadFree_gammaCone_coe Γ) hK_sub).symm
  have h0_notMem : (0 : E) ∉ convexHull ℝ (Set.range fun β ↦ (Γ β : E)) :=
    zero_notMem_convexHull_of_isFullDim_gammaCone hΓ_nonexp (hK_eq ▸ hfull)
  exact ⟨Γ, hΓ_nonexp, h0_notMem, hK_eq⟩

end Necessity

/-! ### 3. Bounded conic representation on `gammaConeSlice` (`lemma:lambdabounded`) -/

section BoundedConicRep

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Uniformly bounded conic representation on closed sphere slices**: when
`Γ : Metric.sphere (0 : F) 1 → E` is continuous and `gammaCone Γ` is full-dimensional, there
exists `τ > 0` (depending only on `Γ`) such that for every closed `J ⊆ Metric.sphere (0 : F) 1`
and every nonzero valid outer normal `w` on `gammaConeSlice Γ J`, `w` can be expressed as a
conic combination of at most `Module.finrank ℝ (WithLp 2 (E × F))` vectors `gammaNormal Γ (β i)`
with `β i ∈ J` and weights `0 ≤ lam i ≤ τ * ‖w‖`. -/
theorem exists_finrank_conic_rep_of_isClosed_gammaConeSlice
    {Γ : Metric.sphere (0 : F) 1 → E} (hcont : Continuous Γ) (hfull : IsFullDim (gammaCone Γ)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {J : Set (Metric.sphere (0 : F) 1)}, IsClosed J →
      ∀ {w : WithLp 2 (E × F)}, w ≠ 0 → (∀ z ∈ gammaConeSlice Γ J, ⟪w, z⟫_ℝ ≤ 0) →
      ∃ (β : Fin (Module.finrank ℝ (WithLp 2 (E × F))) → Metric.sphere (0 : F) 1)
        (lam : Fin (Module.finrank ℝ (WithLp 2 (E × F))) → ℝ),
        (∀ i, β i ∈ J) ∧ (∀ i, 0 ≤ lam i ∧ lam i ≤ τ * ‖w‖) ∧
        w = ∑ i, lam i • gammaNormal Γ (β i) := by
  obtain ⟨z₀, hz₀⟩ := isFullDim_iff.mp hfull
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  have hz₀_gap : ∀ β : Metric.sphere (0 : F) 1,
      ⟪gammaNormal Γ β, z₀⟫_ℝ ≤ -(r / 2) * ‖gammaNormal Γ β‖ := fun β ↦ by
    have hnorm_pos : 0 < ‖gammaNormal Γ β‖ := norm_pos_iff.mpr (gammaNormal_ne_zero Γ β)
    let δ : ℝ := r / (2 * ‖gammaNormal Γ β‖)
    let z' : WithLp 2 (E × F) := z₀ + δ • gammaNormal Γ β
    have hdist : dist z' z₀ < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        show δ * ‖gammaNormal Γ β‖ = r / 2 by dsimp [δ]; field_simp [hnorm_pos.ne']]
      exact half_lt_self hr
    have hz'_mem := mem_gammaCone_iff_inner_gammaNormal.mp (interior_subset (hball hdist)) β
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hz'_mem
    have h2 : δ * ‖gammaNormal Γ β‖ ^ 2 = (r / 2) * ‖gammaNormal Γ β‖ := by
      dsimp [δ]; field_simp [hnorm_pos.ne']
    linarith
  have hz₀_neg : ∀ β : Metric.sphere (0 : F) 1, ⟪gammaNormal Γ β, z₀⟫_ℝ ≤ -(r / 2) := fun β ↦ by
    have hge1 : 1 ≤ ‖gammaNormal Γ β‖ := by
      rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), norm_gammaNormal_sq, one_pow]
      linarith [sq_nonneg ‖Γ β‖]
    have h1 := hz₀_gap β; nlinarith
  let τ : ℝ := (2 * (‖z₀‖ + 1)) / r
  refine ⟨τ, by positivity, fun {J} hJ {w} hw_ne hw_valid ↦ ?_⟩
  let φ : Metric.sphere (0 : F) 1 → WithLp 2 (E × F) × ℝ := fun β ↦ (gammaNormal Γ β, (0 : ℝ))
  let I_star : Set (WithLp 2 (E × F) × ℝ) := φ '' J
  let _ : CompactSpace (Metric.sphere (0 : F) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : F) 1)
  have hI_comp : IsCompact I_star :=
    hJ.isCompact.image ((continuous_gammaNormal' hcont).prodMk continuous_const)
  have hI_zero : ((0 : WithLp 2 (E × F)), (0 : ℝ)) ∉ I_star := fun ⟨β, _, heq⟩ ↦
    gammaNormal_ne_zero Γ β (congrArg Prod.fst heq)
  have hB_eq : {z : WithLp 2 (E × F) | ∀ p ∈ I_star, ⟪p.1, z⟫_ℝ ≤ p.2} = gammaConeSlice Γ J := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_gammaConeSlice_iff, I_star, mem_image, forall_exists_index,
      and_imp]
    refine ⟨fun h β hβ ↦ by simpa [φ, inner_gammaNormal_left] using h (φ β) β hβ rfl,
      fun h p β hβ hp ↦ by subst hp; simpa [φ, inner_gammaNormal_left] using h β hβ⟩
  have hint_B : (interior {z : WithLp 2 (E × F) | ∀ p ∈ I_star, ⟪p.1, z⟫_ℝ ≤ p.2}).Nonempty := by
    rw [hB_eq]; exact ⟨z₀, (interior_mono (gammaCone_subset_gammaConeSlice Γ J)) hz₀⟩
  obtain ⟨p, lam, hp, hlam, hw_sum, _⟩ := (InnerProductSpace.valid_linear_ineq_of_compact_system_iff
    hI_comp hI_zero hint_B hw_ne (μ := 0)).mp (hB_eq ▸ hw_valid)
  choose β hβJ hβp using hp
  have hsum_eq : w = ∑ i, lam i • gammaNormal Γ (β i) :=
    hw_sum.trans (Finset.sum_congr rfl fun i _ ↦ by rw [← congrArg Prod.fst (hβp i)])
  have hsum_bd : ∑ i, lam i ≤ τ * ‖w‖ := by
    have hinner : -⟪w, z₀⟫_ℝ = ∑ i, lam i * (-⟪gammaNormal Γ (β i), z₀⟫_ℝ) := by
      rw [hsum_eq, sum_inner, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]; ring
    have hlow : (r / 2) * ∑ i, lam i ≤ -⟪w, z₀⟫_ℝ := by
      rw [hinner, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by have h1 := hz₀_neg (β i); nlinarith [hlam i]
    have hupp : -⟪w, z₀⟫_ℝ ≤ ‖w‖ * ‖z₀‖ := by
      simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-w) z₀
    have hstep : (r / 2) * ∑ i, lam i ≤ ‖w‖ * (‖z₀‖ + 1) := by nlinarith [norm_nonneg w]
    calc ∑ i, lam i ≤ (‖w‖ * (‖z₀‖ + 1)) / (r / 2) := (le_div_iff₀ (half_pos hr)).mpr (by linarith)
      _ = τ * ‖w‖ := by dsimp [τ]; ring
  refine ⟨β, lam, hβJ, fun i ↦ ⟨hlam i, ?_⟩, hsum_eq⟩
  exact (Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i)).trans hsum_bd

end BoundedConicRep

/-! ### 4. Sufficiency and exact characterization (`thmHQuad`) -/

section SufficiencyAndIff

private lemma quadNorm_perturb_nonpos {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x₀ x_bar : E} {y₀ y_bar : F} (hx₀ : ‖x₀‖ = 1) (hy₀ : ‖y₀‖ = 1)
    (hinner : ⟪x₀, x_bar⟫_ℝ = ⟪y₀, y_bar⟫_ℝ) {ε : ℝ} (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hbd : ε * (|‖x_bar‖ ^ 2 - ‖y_bar‖ ^ 2| + 2 * |⟪y₀, y_bar⟫_ℝ| + 2) ≤ 1) :
    WithLp.toLp 2 (x₀ + ε ^ 2 • x_bar, (1 + ε ^ 3) • y₀ + ε ^ 2 • y_bar) ∈ quadCone E F := by
  rw [mem_quadCone_iff_sub_sq_nonpos]
  let x_hat := x₀ + ε ^ 2 • x_bar; let y_hat := (1 + ε ^ 3) • y₀ + ε ^ 2 • y_bar
  have hnorm_x : ‖x_hat‖ ^ 2 = 1 + 2 * ε ^ 2 * ⟪x₀, x_bar⟫_ℝ + ε ^ 4 * ‖x_bar‖ ^ 2 := by
    dsimp [x_hat]; rw [norm_add_sq_real, hx₀, one_pow, norm_smul, mul_pow, real_inner_smul_right,
      Real.norm_eq_abs, sq_abs]; ring
  have hnorm_y : ‖y_hat‖ ^ 2 =
      1 + 2 * ε ^ 3 + ε ^ 6 + 2 * ε ^ 2 * ⟪y₀, y_bar⟫_ℝ +
        2 * ε ^ 5 * ⟪y₀, y_bar⟫_ℝ + ε ^ 4 * ‖y_bar‖ ^ 2 := by
    dsimp [y_hat]; rw [norm_add_sq_real, norm_smul, norm_smul, hy₀, mul_one, mul_pow,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right]; ring
  have hsub : ‖x_hat‖ ^ 2 - ‖y_hat‖ ^ 2 =
      ε ^ 3 * (-2 + ε * (‖x_bar‖ ^ 2 - ‖y_bar‖ ^ 2 - 2 * ε * ⟪y₀, y_bar⟫_ℝ - ε ^ 2)) := by
    rw [hnorm_x, hnorm_y, hinner]; ring
  have habs : |‖x_bar‖ ^ 2 - ‖y_bar‖ ^ 2 - 2 * ε * ⟪y₀, y_bar⟫_ℝ - ε ^ 2| ≤
      |‖x_bar‖ ^ 2 - ‖y_bar‖ ^ 2| + 2 * |⟪y₀, y_bar⟫_ℝ| + 2 := by
    have h1 := abs_sub (‖x_bar‖ ^ 2 - ‖y_bar‖ ^ 2) (2 * ε * ⟪y₀, y_bar⟫_ℝ)
    have h2 := abs_sub (‖x_bar‖ ^ 2 - ‖y_bar‖ ^ 2 - 2 * ε * ⟪y₀, y_bar⟫_ℝ) (ε ^ 2)
    have h3 : |2 * ε * ⟪y₀, y_bar⟫_ℝ| ≤ 2 * |⟪y₀, y_bar⟫_ℝ| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hε_pos]
      nlinarith [abs_nonneg ⟪y₀, y_bar⟫_ℝ]
    have h4 : |ε ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    linarith
  have hbr : ε * (‖x_bar‖ ^ 2 - ‖y_bar‖ ^ 2 - 2 * ε * ⟪y₀, y_bar⟫_ℝ - ε ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs) hε_pos.le).trans hbd
  change ‖x_hat‖ ^ 2 - ‖y_hat‖ ^ 2 ≤ 0
  rw [hsub]; exact mul_nonpos_of_nonneg_of_nonpos (pow_pos hε_pos 3).le (by linarith)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Explicit exposing-sequence construction in `quadCone E F` for every exposed ray generator
`gammaNormal (fun β ↦ (Γ β : E)) β₀` of `PointedCone.hull ℝ (Set.range gammaNormal)`. -/
theorem exists_isExposingSeq_quadCone_of_isExposedRay_gammaNormal
    {Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1}
    (hΓ : IsSphereNonexpansive Γ)
    (h0 : (0 : E) ∉ convexHull ℝ (Set.range fun β ↦ (Γ β : E)))
    {β₀ : Metric.sphere (0 : F) 1}
    (hexp : PointedCone.IsExposedRay
      (PointedCone.hull ℝ (Set.range (gammaNormal fun β ↦ (Γ β : E))) :
        Set (WithLp 2 (E × F)))
      (gammaNormal (fun β ↦ (Γ β : E)) β₀)) :
    ∃ u : ℕ → WithLp 2 (E × F),
      IsExposingSeq (gammaCone fun β ↦ (Γ β : E))
        (gammaNormal (fun β ↦ (Γ β : E)) β₀) 0 u ∧
      ∀ t : ℕ, u t ∈ quadCone E F := by
  let Γ' : Metric.sphere (0 : F) 1 → E := fun β ↦ (Γ β : E)
  let S : Set (WithLp 2 (E × F)) := Set.range (gammaNormal Γ')
  rw [PointedCone.isExposedRay_coe_iff_exists_inner] at hexp
  obtain ⟨_, _, z_bar, hz_nonpos, hz_zero⟩ := hexp
  have hz_lt : ∀ β : Metric.sphere (0 : F) 1, β ≠ β₀ → ⟪gammaNormal Γ' β, z_bar⟫_ℝ < 0 := by
    intro β hne
    have hmem : gammaNormal Γ' β ∈ PointedCone.hull ℝ S := PointedCone.subset_hull ⟨β, rfl⟩
    refine lt_of_le_of_ne (by rw [real_inner_comm]; exact hz_nonpos _ hmem) fun heq ↦ ?_
    rw [real_inner_comm] at heq
    obtain ⟨t, ht_nn, ht⟩ := (hz_zero _ hmem).mp heq
    have hnorm : Real.sqrt 2 = |t| * Real.sqrt 2 := by
      have h1 : ‖gammaNormal Γ' β‖ = ‖t • gammaNormal Γ' β₀‖ := congrArg norm ht
      rwa [norm_smul, Real.norm_eq_abs, norm_gammaNormal_of_norm_eq_one (norm_eq_of_mem_sphere _),
        norm_gammaNormal_of_norm_eq_one (norm_eq_of_mem_sphere _)] at h1
    have ht1 : t = 1 := by
      have habs : |t| = 1 := mul_right_cancel₀ (Real.sqrt_pos.mpr two_pos).ne' (by linarith)
      rwa [abs_of_nonneg ht_nn] at habs
    have hsnd := congrArg (fun v : WithLp 2 (E × F) ↦ v.snd) ht
    simp only [ht1, one_smul, gammaNormal_snd] at hsnd
    exact hne (Subtype.ext hsnd)
  have hz_eq0 : ⟪gammaNormal Γ' β₀, z_bar⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (hz_zero _ (PointedCone.subset_hull ⟨β₀, rfl⟩)).mpr ⟨1, zero_le_one, (one_smul _ _).symm⟩
  let x_bar := z_bar.fst
  let y_bar := z_bar.snd
  have hinner_bar : ⟪Γ' β₀, x_bar⟫_ℝ = ⟪(β₀ : F), y_bar⟫_ℝ := by
    have h := hz_eq0; rw [inner_gammaNormal_left] at h; linarith
  let K : ℝ := |‖x_bar‖ ^ 2 - ‖y_bar‖ ^ 2| + 2 * |⟪(β₀ : F), y_bar⟫_ℝ| + 2
  let c : ℝ := K⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  have hc_le1 : c ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    dsimp [K]; linarith [abs_nonneg (‖x_bar‖ ^ 2 - ‖y_bar‖ ^ 2), abs_nonneg ⟪(β₀ : F), y_bar⟫_ℝ]
  let ε : ℕ → ℝ := fun t ↦ c / ((t : ℝ) + 1)
  have hε_pos : ∀ t, 0 < ε t := fun t ↦ div_pos hc_pos (by positivity)
  have hε_le_c : ∀ t, ε t ≤ c := fun t ↦
    div_le_self hc_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have hε_le1 : ∀ t, ε t ≤ 1 := fun t ↦ (hε_le_c t).trans hc_le1
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have hnat : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [ε, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnat)
  let u : ℕ → WithLp 2 (E × F) := fun t ↦
    WithLp.toLp 2 (Γ' β₀ + (ε t) ^ 2 • x_bar, (1 + (ε t) ^ 3) • (β₀ : F) + (ε t) ^ 2 • y_bar)
  refine ⟨u, ?_, fun t ↦ ?_⟩
  · rw [isExposingSeq_iff_tendsto_and_tendsto]
    intro δ r hnorm hvalid hsep
    have hfull : IsFullDim (gammaCone Γ') :=
      isFullDim_gammaCone_of_zero_notMem_convexHull (Γ := Γ') hΓ.continuous_coe h0
    obtain ⟨τ, hτ_pos, hrep⟩ := exists_finrank_conic_rep_of_isClosed_gammaConeSlice
      (Γ := Γ') hΓ.continuous_coe hfull
    let d := Module.finrank ℝ (WithLp 2 (E × F))
    have hnorm_δ : ∀ t, ‖δ t‖ = Real.sqrt 2 := fun t ↦ by
      rw [hnorm t, norm_gammaNormal_of_norm_eq_one (Γ := Γ') (norm_eq_of_mem_sphere (Γ β₀))]
    have hδ_ne : ∀ t, δ t ≠ 0 := fun t h0 ↦ by
      have h := hnorm_δ t; rw [h0, norm_zero] at h; linarith [Real.sqrt_pos.mpr two_pos]
    have hr_nonneg : ∀ t, 0 ≤ r t := fun t ↦ by simpa using hvalid t 0 (zero_mem_gammaCone Γ')
    have hδ_cone : ∀ t, ∀ z ∈ gammaCone Γ', ⟪δ t, z⟫_ℝ ≤ 0 := fun t z hz ↦ by
      by_contra hpos
      push Not at hpos
      let k : ℝ := (r t + 1) / ⟪δ t, z⟫_ℝ
      have hk_pos : 0 < k := div_pos (by linarith [hr_nonneg t]) hpos
      have hle := hvalid t (k • z) (smul_mem_gammaCone hk_pos.le hz)
      rw [real_inner_smul_right] at hle
      have hmul : k * ⟪δ t, z⟫_ℝ = r t + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith
    have hchoice : ∀ t, ∃ (β : Fin d → Metric.sphere (0 : F) 1) (lam : Fin d → ℝ),
        (∀ i, 0 ≤ lam i ∧ lam i ≤ τ * Real.sqrt 2) ∧
        δ t = ∑ i, lam i • gammaNormal Γ' (β i) := fun t ↦ by
      obtain ⟨β, lam, _, hlam, hsum⟩ :=
        hrep isClosed_univ (hδ_ne t) (gammaCone_def Γ' ▸ hδ_cone t)
      exact ⟨β, lam, fun i ↦ ⟨(hlam i).1, by simpa [hnorm_δ t] using (hlam i).2⟩, hsum⟩
    choose β lam hlam hδ_eq using hchoice
    let M : ℝ := (d : ℝ) * (τ * Real.sqrt 2) + 1
    have hM_pos : 0 < M := by positivity
    have hsum_lam : ∀ t, ∑ i : Fin d, lam t i ≤ M := fun t ↦ by
      have hle := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
        (hlam t i).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      linarith
    have hu_inner_formula : ∀ t (α : Metric.sphere (0 : F) 1),
        ⟪gammaNormal Γ' α, u t⟫_ℝ = (-⟪Γ' α, Γ' β₀⟫_ℝ + ⟪(α : F), (β₀ : F)⟫_ℝ) +
          (ε t) ^ 2 * ⟪gammaNormal Γ' α, z_bar⟫_ℝ + (ε t) ^ 3 * ⟪(α : F), (β₀ : F)⟫_ℝ :=
      fun t α ↦ by
        rw [inner_gammaNormal_left]
        simp only [u, WithLp.toLp_fst, WithLp.toLp_snd, inner_add_right, real_inner_smul_right,
          inner_gammaNormal_left]
        ring
    have hu_single_bound : ∀ t (α : Metric.sphere (0 : F) 1),
        ⟪gammaNormal Γ' α, u t⟫_ℝ ≤ (ε t) ^ 2 * ⟪gammaNormal Γ' α, z_bar⟫_ℝ + (ε t) ^ 3 := by
      intro t α; rw [hu_inner_formula]
      have h1 : -⟪Γ' α, Γ' β₀⟫_ℝ + ⟪(α : F), (β₀ : F)⟫_ℝ ≤ 0 := by linarith [hΓ.inner_le α β₀]
      have h2 : ⟪(α : F), (β₀ : F)⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans <| by
        rw [norm_eq_of_mem_sphere α, norm_eq_of_mem_sphere β₀, mul_one]
      nlinarith [pow_pos (hε_pos t) 3]
    have hr_bound : ∀ t, r t ≤ M * (ε t) ^ 3 := fun t ↦ by
      have h1 : r t ≤ ⟪δ t, u t⟫_ℝ := hsep t
      rw [hδ_eq t, sum_inner] at h1
      have h2 : ∑ i : Fin d, ⟪lam t i • gammaNormal Γ' (β t i), u t⟫_ℝ ≤
          ∑ i : Fin d, lam t i * (ε t) ^ 3 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [real_inner_smul_left]
        refine mul_le_mul_of_nonneg_left ?_ (hlam t i).1
        have hzle : ⟪gammaNormal Γ' (β t i), z_bar⟫_ℝ ≤ 0 := by
          rw [real_inner_comm]; exact hz_nonpos _ (PointedCone.subset_hull ⟨β t i, rfl⟩)
        nlinarith [hu_single_bound t (β t i), sq_nonneg (ε t)]
      rw [← Finset.sum_mul] at h2
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (hsum_lam t) (pow_pos (hε_pos t) 3).le))
    have hlam_gap : ∀ t (k : Fin d),
        lam t k * (-⟪gammaNormal Γ' (β t k), z_bar⟫_ℝ) ≤ M * ε t := by
      intro t k
      have h1 : 0 ≤ ⟪δ t, u t⟫_ℝ := (hr_nonneg t).trans (hsep t)
      rw [hδ_eq t, sum_inner] at h1
      have h2 : ∑ i : Fin d, ⟪lam t i • gammaNormal Γ' (β t i), u t⟫_ℝ ≤
          lam t k * ((ε t) ^ 2 * ⟪gammaNormal Γ' (β t k), z_bar⟫_ℝ) +
            ∑ i : Fin d, lam t i * (ε t) ^ 3 := by
        have hsplit : ∑ i : Fin d, ⟪lam t i • gammaNormal Γ' (β t i), u t⟫_ℝ ≤
            ∑ i : Fin d, lam t i * ((ε t) ^ 2 * ⟪gammaNormal Γ' (β t i), z_bar⟫_ℝ + (ε t) ^ 3) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [real_inner_smul_left]
            exact mul_le_mul_of_nonneg_left (hu_single_bound t (β t i)) (hlam t i).1
        have hexp : (∑ i : Fin d,
            lam t i * ((ε t) ^ 2 * ⟪gammaNormal Γ' (β t i), z_bar⟫_ℝ + (ε t) ^ 3)) =
            (∑ i : Fin d, lam t i * ((ε t) ^ 2 * ⟪gammaNormal Γ' (β t i), z_bar⟫_ℝ)) +
              (∑ i : Fin d, lam t i * (ε t) ^ 3) := by
          simp only [mul_add, Finset.sum_add_distrib]
        have hdrop : ∑ i : Fin d, lam t i * ((ε t) ^ 2 * ⟪gammaNormal Γ' (β t i), z_bar⟫_ℝ) ≤
            lam t k * ((ε t) ^ 2 * ⟪gammaNormal Γ' (β t k), z_bar⟫_ℝ) := by
          rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib]
          have hnn : ∀ i ∈ (Finset.univ : Finset (Fin d)),
              0 ≤ -(lam t i * ((ε t) ^ 2 * ⟪gammaNormal Γ' (β t i), z_bar⟫_ℝ)) := fun i _ ↦ by
            have hzle : ⟪gammaNormal Γ' (β t i), z_bar⟫_ℝ ≤ 0 := by
              rw [real_inner_comm]; exact hz_nonpos _ (PointedCone.subset_hull ⟨β t i, rfl⟩)
            rw [neg_nonneg]
            exact mul_nonpos_of_nonneg_of_nonpos (hlam t i).1
              (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (ε t)) hzle)
          exact Finset.single_le_sum hnn (Finset.mem_univ k)
        linarith [hsplit, hexp, hdrop]
      have h3 : 0 ≤ lam t k * ((ε t) ^ 2 * ⟪gammaNormal Γ' (β t k), z_bar⟫_ℝ) +
          M * (ε t) ^ 3 := by
        rw [← Finset.sum_mul] at h2
        have := mul_le_mul_of_nonneg_right (hsum_lam t) (pow_pos (hε_pos t) 3).le
        linarith
      have h4 : (ε t) ^ 2 * (lam t k * (-⟪gammaNormal Γ' (β t k), z_bar⟫_ℝ)) ≤
          (ε t) ^ 2 * (M * ε t) := by linarith
      exact le_of_mul_le_mul_left h4 (sq_pos_of_pos (hε_pos t))
    constructor
    · rw [Metric.tendsto_atTop]
      intro ε₀ hε₀
      let η : ℝ := min 1 (ε₀ / (4 * M * Real.sqrt 2 + 1))
      have hη_pos : 0 < η := by positivity
      let f_gap : Metric.sphere (0 : F) 1 → ℝ := fun α ↦ -⟪gammaNormal Γ' α, z_bar⟫_ℝ
      have hf_cont : Continuous f_gap :=
        ((continuous_gammaNormal' hΓ.continuous_coe).inner continuous_const).neg
      let A : Set (Metric.sphere (0 : F) 1) := {α | η ≤ dist α β₀}
      have hA_closed : IsClosed A :=
        isClosed_le continuous_const (continuous_id.dist continuous_const)
      let _ : CompactSpace (Metric.sphere (0 : F) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere (0 : F) 1)
      have hA_comp : IsCompact A := hA_closed.isCompact
      obtain ⟨m_η, hm_pos, hm_le⟩ : ∃ m_η : ℝ, 0 < m_η ∧ ∀ α ∈ A, m_η ≤ f_gap α := by
        rcases A.eq_empty_or_nonempty with hA_emp | hA_ne
        · exact ⟨1, zero_lt_one, fun α hα ↦ by rw [hA_emp] at hα; exact False.elim hα⟩
        · obtain ⟨α_min, hα_minA, hmin⟩ := hA_comp.exists_isMinOn hA_ne hf_cont.continuousOn
          have hne : α_min ≠ β₀ := fun heq ↦ by
            have h1 : η ≤ dist α_min β₀ := hα_minA; rw [heq, dist_self] at h1; linarith
          exact ⟨f_gap α_min, neg_pos.mpr (hz_lt α_min hne), fun α hα ↦ hmin hα⟩
      have hε_small : ∃ N : ℕ, ∀ t ≥ N,
          ((d : ℝ) + 1) * (M * ε t / m_η) * Real.sqrt 2 < ε₀ / 4 := by
        have hlim : Tendsto (fun t ↦ ((d : ℝ) + 1) * (M * ε t / m_η) * Real.sqrt 2)
            atTop (𝓝 0) := by
          simpa using (((hε_tend.const_mul M).div_const m_η).const_mul ((d : ℝ) + 1)).mul_const
            (Real.sqrt 2)
        exact (Metric.tendsto_atTop.mp hlim (ε₀ / 4) (by linarith)).imp fun N hN t ht ↦ by
          have h := hN t ht
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      obtain ⟨N, hN⟩ := hε_small
      refine ⟨N, fun t ht ↦ ?_⟩
      rw [dist_eq_norm]
      let S₁ : Finset (Fin d) := Finset.univ.filter fun i ↦ dist (β t i) β₀ < η
      let S₂ : Finset (Fin d) := Finset.univ.filter fun i ↦ η ≤ dist (β t i) β₀
      let s_t : ℝ := ∑ i ∈ S₁, lam t i
      have hs_nonneg : 0 ≤ s_t := Finset.sum_nonneg fun i _ ↦ (hlam t i).1
      have hsplit_δ : δ t - s_t • gammaNormal Γ' β₀ =
          (∑ i ∈ S₁, lam t i • (gammaNormal Γ' (β t i) - gammaNormal Γ' β₀)) +
          (∑ i ∈ S₂, lam t i • gammaNormal Γ' (β t i)) := by
        have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin d ↦ dist (β t i) β₀ < η) (fun i ↦ lam t i • gammaNormal Γ' (β t i))
        simp only [not_lt] at hpart
        have hs_smul : s_t • gammaNormal Γ' β₀ = ∑ i ∈ S₁, lam t i • gammaNormal Γ' β₀ :=
          Finset.sum_smul
        rw [hδ_eq t, ← hpart, hs_smul]
        simp only [smul_sub, Finset.sum_sub_distrib]; abel
      have hnorm_S₁ : ‖∑ i ∈ S₁, lam t i • (gammaNormal Γ' (β t i) - gammaNormal Γ' β₀)‖ ≤
          M * Real.sqrt 2 * η := by
        have hstep1 := norm_sum_le S₁ fun i ↦ lam t i • (gammaNormal Γ' (β t i) - gammaNormal Γ' β₀)
        have hstep2 : ∑ i ∈ S₁, ‖lam t i • (gammaNormal Γ' (β t i) - gammaNormal Γ' β₀)‖ ≤
            ∑ i ∈ S₁, lam t i * (Real.sqrt 2 * η) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hlam t i).1]
          refine mul_le_mul_of_nonneg_left ?_ (hlam t i).1
          have hdist_lt : dist (β t i) β₀ < η := (Finset.mem_filter.mp hi).2
          have hdiff_sq : ‖gammaNormal Γ' (β t i) - gammaNormal Γ' β₀‖ ^ 2 ≤
              (Real.sqrt 2 * η) ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            simp only [WithLp.sub_fst, WithLp.sub_snd, gammaNormal_fst, gammaNormal_snd,
              neg_sub_neg]
            have hL1 : ‖Γ' (β t i) - Γ' β₀‖ ≤ ‖(β t i : F) - (β₀ : F)‖ :=
              isSphereNonexpansive_iff.mp hΓ (β t i) β₀
            have hL2 : ‖(β t i : F) - (β₀ : F)‖ = dist (β t i) β₀ :=
              (dist_eq_norm _ _).symm.trans (Subtype.dist_eq _ _).symm
            have hL3 : ‖Γ' β₀ - Γ' (β t i)‖ ≤ η := by
              rw [norm_sub_rev]; exact hL1.trans (hL2 ▸ hdist_lt.le)
            have hL4 : ‖(β t i : F) - (β₀ : F)‖ ≤ η := hL2 ▸ hdist_lt.le
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
            nlinarith [(sq_le_sq₀ (norm_nonneg _) hη_pos.le).mpr hL3,
              (sq_le_sq₀ (norm_nonneg _) hη_pos.le).mpr hL4]
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hdiff_sq
        have hstep3 : ∑ i ∈ S₁, lam t i * (Real.sqrt 2 * η) ≤ M * Real.sqrt 2 * η := by
          rw [← Finset.sum_mul]
          have hs_le : s_t ≤ M := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ ↦ (hlam t i).1).trans (hsum_lam t)
          nlinarith [mul_nonneg (Real.sqrt_nonneg 2) hη_pos.le]
        exact hstep1.trans (hstep2.trans hstep3)
      have hnorm_S₂ : ‖∑ i ∈ S₂, lam t i • gammaNormal Γ' (β t i)‖ < ε₀ / 4 := by
        have hstep1 : ‖∑ i ∈ S₂, lam t i • gammaNormal Γ' (β t i)‖ ≤
            ∑ i ∈ S₂, lam t i * Real.sqrt 2 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (hlam t i).1,
            norm_gammaNormal_of_norm_eq_one (norm_eq_of_mem_sphere _)]
        have hstep2 : ∑ i ∈ S₂, lam t i * Real.sqrt 2 ≤
            ((d : ℝ) + 1) * (M * ε t / m_η) * Real.sqrt 2 := by
          have hterm : ∀ i ∈ S₂, lam t i * Real.sqrt 2 ≤ (M * ε t / m_η) * Real.sqrt 2 := by
            intro i hi
            have hgap := hm_le (β t i) (Finset.mem_filter.mp hi).2
            have hlam_le_i : lam t i ≤ M * ε t / m_η := by
              rw [le_div_iff₀ hm_pos]
              exact (mul_le_mul_of_nonneg_left hgap (hlam t i).1).trans (hlam_gap t i)
            exact mul_le_mul_of_nonneg_right hlam_le_i (Real.sqrt_nonneg 2)
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (S₂.card : ℝ) ≤ (d : ℝ) + 1 := by
            exact_mod_cast (Finset.card_le_univ S₂).trans (by simp [Fintype.card_fin])
          nlinarith [mul_nonneg (div_nonneg (mul_nonneg hM_pos.le (hε_pos t).le) hm_pos.le)
            (Real.sqrt_nonneg 2)]
        exact (hstep1.trans hstep2).trans_lt (hN t ht)
      have hη_bound : M * Real.sqrt 2 * η < ε₀ / 4 := by
        have h1 : η ≤ ε₀ / (4 * M * Real.sqrt 2 + 1) := min_le_right _ _
        have hden : 0 < 4 * M * Real.sqrt 2 + 1 := by positivity
        have h2 : η * (4 * M * Real.sqrt 2 + 1) ≤ ε₀ := (le_div_iff₀ hden).mp h1
        nlinarith
      have hdiff_s : ‖δ t - s_t • gammaNormal Γ' β₀‖ < ε₀ / 2 := by
        have htri := norm_add_le
          (∑ i ∈ S₁, lam t i • (gammaNormal Γ' (β t i) - gammaNormal Γ' β₀))
          (∑ i ∈ S₂, lam t i • gammaNormal Γ' (β t i))
        rw [← hsplit_δ] at htri; linarith
      have hnorm_s : ‖s_t • gammaNormal Γ' β₀‖ = s_t * Real.sqrt 2 := by
        rw [norm_smul, Real.norm_of_nonneg hs_nonneg,
          norm_gammaNormal_of_norm_eq_one (norm_eq_of_mem_sphere _)]
      have hrev : |Real.sqrt 2 - s_t * Real.sqrt 2| ≤ ‖δ t - s_t • gammaNormal Γ' β₀‖ := by
        simpa only [hnorm_δ t, hnorm_s] using
          abs_norm_sub_norm_le (δ t) (s_t • gammaNormal Γ' β₀)
      have hdiff_1s : ‖(s_t - 1) • gammaNormal Γ' β₀‖ < ε₀ / 2 := by
        rw [norm_smul, norm_gammaNormal_of_norm_eq_one (Γ := Γ') (norm_eq_of_mem_sphere _),
          Real.norm_eq_abs, ← abs_of_nonneg (Real.sqrt_nonneg 2), ← abs_mul,
          show (s_t - 1) * Real.sqrt 2 = -(Real.sqrt 2 - s_t * Real.sqrt 2) by ring, abs_neg]
        exact hrev.trans_lt hdiff_s
      have htri2 := norm_add_le (δ t - s_t • gammaNormal Γ' β₀) ((s_t - 1) • gammaNormal Γ' β₀)
      have heq_sum : (δ t - s_t • gammaNormal Γ' β₀) + (s_t - 1) • gammaNormal Γ' β₀ =
          δ t - gammaNormal Γ' β₀ := by rw [sub_smul, one_smul]; abel
      rw [heq_sum] at htri2
      linarith
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((hε_tend.pow 3).const_mul M |>.trans (by simp)) hr_nonneg hr_bound
  · exact quadNorm_perturb_nonpos (norm_eq_of_mem_sphere (Γ β₀)) (norm_eq_of_mem_sphere β₀)
      hinner_bar (hε_pos t) (hε_le1 t) <| by
      calc ε t * (|‖x_bar‖ ^ 2 - ‖y_bar‖ ^ 2| + 2 * |⟪(β₀ : F), y_bar⟫_ℝ| + 2)
          ≤ c * K := mul_le_mul_of_nonneg_right (hε_le_c t) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)

/-- **Muñoz–Paat–Serrano (2025), Theorem 1.2 (sufficiency)**: on finite-dimensional real inner
product spaces with `Nontrivial F`, if `Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1` is
sphere-nonexpansive and `(0 : E) ∉ convexHull ℝ (Set.range (fun β ↦ (Γ β : E)))`, then
`gammaCone (fun β ↦ (Γ β : E))` is full-dimensional and maximal `quadCone E F`-free. -/
theorem isMaximalQuadFree_gammaCone_of_isSphereNonexpansive [Nontrivial F]
    {Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1}
    (hΓ : IsSphereNonexpansive Γ)
    (h0 : (0 : E) ∉ convexHull ℝ (Set.range fun β ↦ (Γ β : E))) :
    IsFullDim (gammaCone fun β ↦ (Γ β : E)) ∧
      IsMaximalQuadFree (quadCone E F) (gammaCone fun β ↦ (Γ β : E)) := by
  let Γ' : Metric.sphere (0 : F) 1 → E := fun β ↦ (Γ β : E)
  have hfull : IsFullDim (gammaCone Γ') :=
    isFullDim_gammaCone_of_zero_notMem_convexHull hΓ.continuous_coe h0
  refine ⟨hfull, isMaximalQuadFree_iff.mpr
    ⟨isQuadFree_gammaCone_coe Γ, fun K' hK' hsub ↦ Subset.antisymm ?_ hsub⟩⟩
  let S : Set (WithLp 2 (E × F)) := Set.range (gammaNormal Γ')
  have hcont_gn : Continuous (gammaNormal Γ') := continuous_gammaNormal' hΓ.continuous_coe
  let _ : CompactSpace (Metric.sphere (0 : F) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : F) 1)
  have hS_comp : IsCompact S := isCompact_range hcont_gn
  have h0_notMem_S : (0 : WithLp 2 (E × F)) ∉ convexHull ℝ S := by
    intro h0S
    apply h0
    let L : WithLp 2 (E × F) →ₗ[ℝ] E := -WithLp.fstL 2 ℝ E F
    have hL_im : L '' S = Set.range Γ' := by
      ext x
      simp only [L, S, mem_image, mem_range, LinearMap.neg_apply]
      exact ⟨fun ⟨_, ⟨β, rfl⟩, hx⟩ ↦ ⟨β, by simpa using hx⟩,
        fun ⟨β, hx⟩ ↦ ⟨gammaNormal Γ' β, ⟨β, rfl⟩, by simpa using hx⟩⟩
    have hmem : L 0 ∈ convexHull ℝ (L '' S) :=
      (L.image_convexHull S) ▸ Set.mem_image_of_mem L h0S
    simpa [hL_im] using hmem
  have hgen := PointedCone.eq_closure_hull_exposedRayGenerators_of_isCompact hS_comp h0_notMem_S
  let I : Set (Metric.sphere (0 : F) 1) :=
    {β | PointedCone.IsExposedRay (PointedCone.hull ℝ S : Set (WithLp 2 (E × F)))
      (gammaNormal Γ' β)}
  have hslice_eq : gammaConeSlice Γ' I = gammaCone Γ' := by
    refine Subset.antisymm (fun z hz ↦ ?_) (gammaCone_subset_gammaConeSlice Γ' I)
    rw [mem_gammaCone_iff_inner_gammaNormal]
    intro β
    have hmem_S : gammaNormal Γ' β ∈ (PointedCone.hull ℝ S : Set (WithLp 2 (E × F))) :=
      PointedCone.subset_hull ⟨β, rfl⟩
    rw [hgen] at hmem_S
    have hsub_le : (PointedCone.hull ℝ
        {v ∈ S | PointedCone.IsExposedRay (PointedCone.hull ℝ S : Set (WithLp 2 (E × F))) v} :
        Set (WithLp 2 (E × F))) ⊆ {v | ⟪v, z⟫_ℝ ≤ 0} := by
      intro v hv
      obtain ⟨c, hcsupp, hc0, rfl⟩ := PointedCone.mem_hull_set.mp hv
      change ⟪c.sum fun p r ↦ r • p, z⟫_ℝ ≤ 0
      rw [Finsupp.sum, sum_inner]
      refine Finset.sum_nonpos fun w hw ↦ ?_
      rw [real_inner_smul_left]
      obtain ⟨⟨α, rfl⟩, hray⟩ := hcsupp hw
      exact mul_nonpos_of_nonneg_of_nonpos (hc0 _)
        ((mem_gammaConeSlice_iff_inner_gammaNormal.mp hz) α hray)
    exact closure_minimal hsub_le (isClosed_le (continuous_id.inner continuous_const)
      continuous_const) hmem_S
  intro z hzK'
  rw [← hslice_eq, mem_gammaConeSlice_iff_inner_gammaNormal]
  intro β hβI
  obtain ⟨u, hu_exp, hu_quad⟩ :=
    exists_isExposingSeq_quadCone_of_isExposedRay_gammaNormal hΓ h0 hβI
  exact inner_le_of_isExposingSeq_of_notMem_interior hK'.convex
    (isFullDim_iff.mp (hfull.mono hsub)) hsub hu_exp
    (fun t ht_int ↦ Set.disjoint_left.mp hK'.disjoint_interior ht_int (hu_quad t)) z hzK'

/-- **Muñoz–Paat–Serrano (2025), Theorem 1.2 (necessity for arbitrary `Γ`)**: in finite dimension
with `Nontrivial F`, if `gammaCone (fun β ↦ (Γ β : E))` is full-dimensional and maximal
`quadCone E F`-free for `Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1`, then `Γ` is
sphere-nonexpansive and `(0 : E) ∉ convexHull ℝ (Set.range (fun β ↦ (Γ β : E)))`. -/
theorem isSphereNonexpansive_of_isMaximalQuadFree_gammaCone [Nontrivial F]
    {Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1}
    (hfull : IsFullDim (gammaCone fun β ↦ (Γ β : E)))
    (hmax : IsMaximalQuadFree (quadCone E F) (gammaCone fun β ↦ (Γ β : E))) :
    IsSphereNonexpansive Γ ∧ (0 : E) ∉ convexHull ℝ (Set.range fun β ↦ (Γ β : E)) := by
  obtain ⟨Γstar, hΓstar, h0, hK_eq⟩ := exists_isSphereNonexpansive_eq_gammaCone hfull hmax
  have hEq : Γ = Γstar := funext fun β ↦ by
    have hmem : WithLp.toLp 2 ((Γstar β : E), (β : F)) ∈
        gammaCone fun α ↦ (Γstar α : E) :=
      mem_gammaCone_iff.mpr fun α ↦ by
        simp only [WithLp.toLp_fst, WithLp.toLp_snd]; linarith [hΓstar.inner_le α β]
    rw [← hK_eq, mem_gammaCone_iff] at hmem
    have hself := hmem β
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere β, one_pow] at hself
    have hdiff_sq : ‖(Γ β : E) - (Γstar β : E)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere (Γ β), norm_eq_of_mem_sphere (Γstar β)]
      linarith
    exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp
      ((sq_le_sq₀ (norm_nonneg _) le_rfl).mp (by simpa using hdiff_sq))))
  subst hEq; exact ⟨hΓstar, h0⟩

/-- **Muñoz–Paat–Serrano (2025), Theorems 1.1 and 1.2 (`thmHQuad`)**: for finite-dimensional real
inner product spaces `E, F` with `Nontrivial F` and any map
`Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1`, `gammaCone (fun β ↦ (Γ β : E))` is a
full-dimensional maximal `quadCone E F`-free closed convex set if and only if
`IsSphereNonexpansive Γ` and `(0 : E) ∉ convexHull ℝ (Set.range (fun β ↦ (Γ β : E)))`. -/
theorem isMaximalQuadFree_gammaCone_iff [Nontrivial F]
    (Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1) :
    (IsFullDim (gammaCone fun β ↦ (Γ β : E)) ∧
        IsMaximalQuadFree (quadCone E F) (gammaCone fun β ↦ (Γ β : E))) ↔
      IsSphereNonexpansive Γ ∧ (0 : E) ∉ convexHull ℝ (Set.range fun β ↦ (Γ β : E)) :=
  ⟨fun h ↦ isSphereNonexpansive_of_isMaximalQuadFree_gammaCone h.1 h.2,
    fun h ↦ isMaximalQuadFree_gammaCone_of_isSphereNonexpansive h.1 h.2⟩

end SufficiencyAndIff

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Confirmation of the `orthogonalPairGamma` maximality witness via
`isMaximalQuadFree_gammaCone_iff`. -/
theorem isMaximalQuadFree_orthogonalPairGamma_via_iff :
    IsFullDim (gammaCone fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))) ∧
      IsMaximalQuadFree (quadCone (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
        (gammaCone fun β ↦ (orthogonalPairGamma β : EuclideanSpace ℝ (Fin 2))) :=
  (isMaximalQuadFree_gammaCone_iff orthogonalPairGamma).mpr
    ⟨isSphereNonexpansive_orthogonalPairGamma, zero_notMem_convexHull_orthogonalPairGamma⟩

/-- **Sharpness of `Nontrivial F`**: on `EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)`,
`{z | 0 ≤ z.fst 0}` is a full-dimensional maximal `quadCone`-free set, yet `Metric.sphere 0 1`
in `EuclideanSpace ℝ (Fin 0)` is empty so `gammaCone Γ = Set.univ` is never `quadCone`-free. -/
theorem exists_isMaximalQuadFree_not_gammaCone_of_subsingleton :
    let E := EuclideanSpace ℝ (Fin 1)
    let F := EuclideanSpace ℝ (Fin 0)
    let K : Set (WithLp 2 (E × F)) := {z | 0 ≤ z.fst 0}
    IsFullDim K ∧ IsMaximalQuadFree (quadCone E F) K ∧
      ∀ Γ : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1,
        K ≠ gammaCone fun β ↦ (Γ β : E) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let F := EuclideanSpace ℝ (Fin 0)
  let K : Set (WithLp 2 (E × F)) := {z | 0 ≤ z.fst 0}
  have hU_open : IsOpen {z : WithLp 2 (E × F) | 0 < z.fst 0} :=
    isOpen_lt continuous_const
      ((EuclideanSpace.proj 0).continuous.comp (WithLp.continuous_fst 2 E F))
  have hU_sub : {z : WithLp 2 (E × F) | 0 < z.fst 0} ⊆ K := fun _ (hz : 0 < _) ↦ hz.le
  have hfull : IsFullDim K := by
    let z₁ : WithLp 2 (E × F) := WithLp.toLp 2 (EuclideanSpace.single 0 (1 : ℝ), 0)
    exact isFullDim_iff.mpr ⟨z₁, interior_maximal hU_sub hU_open (by simp [z₁])⟩
  have hquad_eq : quadCone E F = {0} := by
    ext z; simp only [mem_quadCone_iff, mem_singleton_iff]
    constructor
    · intro hle
      have h0 : z.snd = 0 := Subsingleton.elim _ _
      exact withLp_prod_ext' (norm_le_zero_iff.mp (by simpa [h0] using hle)) h0
    · rintro rfl; simp
  have hqf : IsQuadFree (quadCone E F) K := by
    refine isQuadFree_iff.mpr ⟨isClosed_le continuous_const ((EuclideanSpace.proj 0).continuous.comp
        (WithLp.continuous_fst 2 E F)),
      fun x hx y hy a b ha hb _ ↦ ?_, Set.disjoint_left.mpr fun z hz_int hz_quad ↦ ?_⟩
    · change 0 ≤ (a • x + b • y).fst 0
      simp only [WithLp.add_fst, WithLp.smul_fst]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    · rw [hquad_eq, mem_singleton_iff] at hz_quad; subst hz_quad
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hz_int
      let w : WithLp 2 (E × F) := WithLp.toLp 2 (EuclideanSpace.single 0 (-(r / 2)), 0)
      have hw_dist : dist w 0 < r := by
        rw [dist_zero_right, WithLp.norm_toLp_fst 2 E F, PiLp.norm_single, Real.norm_eq_abs,
          abs_neg, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      have hw_mem : 0 ≤ w.fst 0 := interior_subset (hball hw_dist)
      simp only [w, WithLp.toLp_fst, PiLp.single_apply, ↓reduceIte] at hw_mem
      linarith
  have hmax : IsMaximalQuadFree (quadCone E F) K := by
    refine isMaximalQuadFree_iff.mpr
      ⟨hqf, fun K' hK' hsub ↦ Subset.antisymm (fun z hzK' ↦ ?_) hsub⟩
    by_contra hnot; change ¬ (0 ≤ z.fst 0) at hnot; push Not at hnot
    let p₁ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × F) :=
      WithLp.toLp 2 (EuclideanSpace.single 0 (1 : ℝ), 0)
    have hp₁_int : p₁ ∈ interior K' :=
      interior_mono hsub (interior_maximal hU_sub hU_open (by simp [p₁]))
    have h0_not : (0 : WithLp 2 (E × F)) ∉ interior K' := fun h0_int ↦
      Set.disjoint_left.mp hK'.disjoint_interior h0_int (hquad_eq ▸ rfl)
    let t : ℝ := (-z.fst 0) / (1 - z.fst 0)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have hcomb : (1 - t) • z + t • p₁ = 0 := by
      refine withLp_prod_ext' (PiLp.ext fun i ↦ ?_) (Subsingleton.elim _ _)
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hcoord : ((1 - t) • z + t • p₁).fst 0 = (1 - t) * z.fst 0 + t := by
        let zf : EuclideanSpace ℝ (Fin 1) := z.fst
        let pf : EuclideanSpace ℝ (Fin 1) := p₁.fst
        change ((1 - t) • zf + t • pf) 0 = (1 - t) * zf 0 + t
        have hp10 : pf 0 = 1 := by simp [pf, p₁]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp10, mul_one]
      rw [hcoord, WithLp.zero_fst, PiLp.zero_apply]
      dsimp [t]; field_simp [show (1 - z.fst 0) ≠ 0 by linarith]; ring
    have hmem_int := hK'.convex.combo_self_interior_mem_interior hzK' hp₁_int
      (a := 1 - t) (b := t)
      (by dsimp [t]; rw [sub_nonneg, div_le_one (by linarith)]; linarith) ht_pos (by ring)
    exact h0_not (hcomb ▸ hmem_int)
  refine ⟨hfull, hmax, fun Γ heq ↦ ?_⟩
  have h_empty : IsEmpty (Metric.sphere (0 : F) 1) := ⟨fun β ↦ by
    have h0 : (β : F) = 0 := Subsingleton.elim _ _
    have h1 : ‖(β : F)‖ = 1 := norm_eq_of_mem_sphere β; simp [h0] at h1⟩
  have huniv : gammaCone (fun β ↦ (Γ β : E)) = Set.univ := by ext z; simp [mem_gammaCone_iff]
  have hle0 : (0 : ℝ) ≤ (-WithLp.toLp 2 (EuclideanSpace.single 0 (1 : ℝ), (0 : F))).fst 0 := by
    have hmem : (-WithLp.toLp 2 (EuclideanSpace.single 0 (1 : ℝ), (0 : F))) ∈ K := by
      dsimp only [K] at heq ⊢; rw [heq, huniv]; trivial
    exact hmem
  simp only [WithLp.neg_fst, WithLp.toLp_fst, PiLp.neg_apply, PiLp.single_apply, ↓reduceIte] at hle0
  linarith

/-- **Sharpness of `Continuous Γ` in `exists_finrank_conic_rep_of_isClosed_gammaConeSlice`**:
on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`, modifying a constant sphere map at a
single point preserves `IsFullDim (gammaCone Γ)` while destroying finite conic representability of
the valid outer inequality `(-e₀, e₀)`. -/
theorem exists_not_conic_rep_of_not_continuous_fin2 :
    ∃ (Γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      IsFullDim (gammaCone fun β ↦ (Γ β : EuclideanSpace ℝ (Fin 2))) ∧ w ≠ 0 ∧
      (∀ z ∈ gammaCone (fun β ↦ (Γ β : EuclideanSpace ℝ (Fin 2))), ⟪w, z⟫_ℝ ≤ 0) ∧
      ¬ ∃ (k : ℕ) (β : Fin k → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (lam : Fin k → ℝ), (∀ i, 0 ≤ lam i) ∧
          w = ∑ i, lam i • gammaNormal (fun α ↦ (Γ α : EuclideanSpace ℝ (Fin 2))) (β i) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let e₀S : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨e₀, by simp [e₀]⟩
  let e₁S : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨e₁, by simp [e₁]⟩
  let Γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun β ↦
    if (β : EuclideanSpace ℝ (Fin 2)) = e₀ then e₁S else e₀S
  let w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (-e₀, e₀)
  refine ⟨Γ, w, ?_, ?_, ?_, ?_⟩
  · let z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 2 ↦ (3 : ℝ)), e₀)
    have hball : Metric.ball z₀ (1 / 2) ⊆
        gammaCone fun β ↦ (Γ β : EuclideanSpace ℝ (Fin 2)) := by
      intro z hz; rw [Metric.mem_ball, dist_eq_norm] at hz
      have hsq_lt : ‖z.fst - z₀.fst‖ ^ 2 + ‖z.snd - z₀.snd‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        simpa [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd] using
          (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hz
      have hfst_bd : ‖z.fst - z₀.fst‖ ≤ 1 / 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
        (by linarith [sq_nonneg ‖z.snd - z₀.snd‖])
      have hsnd_bd : ‖z.snd - z₀.snd‖ ≤ 1 / 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
        (by linarith [sq_nonneg ‖z.fst - z₀.fst‖])
      rw [mem_gammaCone_iff]; intro β
      have h1 : ⟪(Γ β : EuclideanSpace ℝ (Fin 2)), z₀.fst⟫_ℝ = 3 := by
        dsimp only [Γ, e₀S, e₁S, e₀, e₁]
        split_ifs <;> (rw [EuclideanSpace.inner_single_left]; simp [z₀])
      have h2 : ⟪(β : EuclideanSpace ℝ (Fin 2)), z₀.snd⟫_ℝ ≤ 1 :=
        (real_inner_le_norm _ _).trans <| by simp [norm_eq_of_mem_sphere β, z₀, e₀]
      have herr1 : -⟪(Γ β : EuclideanSpace ℝ (Fin 2)), z.fst - z₀.fst⟫_ℝ ≤ 1 / 2 :=
        ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans <| by
          simpa [norm_eq_of_mem_sphere (Γ β)] using hfst_bd
      have herr2 : ⟪(β : EuclideanSpace ℝ (Fin 2)), z.snd - z₀.snd⟫_ℝ ≤ 1 / 2 :=
        (real_inner_le_norm _ _).trans <| by simpa [norm_eq_of_mem_sphere β] using hsnd_bd
      have hsplit : -⟪(Γ β : EuclideanSpace ℝ (Fin 2)), z.fst⟫_ℝ +
            ⟪(β : EuclideanSpace ℝ (Fin 2)), z.snd⟫_ℝ =
          (-⟪(Γ β : EuclideanSpace ℝ (Fin 2)), z₀.fst⟫_ℝ +
            ⟪(β : EuclideanSpace ℝ (Fin 2)), z₀.snd⟫_ℝ) -
            ⟪(Γ β : EuclideanSpace ℝ (Fin 2)), z.fst - z₀.fst⟫_ℝ +
            ⟪(β : EuclideanSpace ℝ (Fin 2)), z.snd - z₀.snd⟫_ℝ := by
        rw [inner_sub_right, inner_sub_right]; ring
      linarith
    exact isFullDim_iff.mpr
      ⟨z₀, interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))⟩
  · intro hw0
    have h0 := congrArg (fun v :
        WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦ v.snd 0) hw0
    simp [w, e₀] at h0
  · intro z hz
    let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then ((k + 2 : ℝ) ^ 2 - 1) / ((k + 2 : ℝ) ^ 2 + 1)
      else 2 * (k + 2 : ℝ) / ((k + 2 : ℝ) ^ 2 + 1)
    have hv_norm : ∀ k, ‖v k‖ = 1 := fun k ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [v, Real.norm_eq_abs, sq_abs, one_ne_zero, ↓reduceIte, one_pow]
      have hden : ((k + 2 : ℝ) ^ 2 + 1) ≠ 0 := by positivity
      field_simp [hden]; ring
    have hv_ne : ∀ k, v k ≠ e₀ := fun k heq ↦ by
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq
      have hv1 : 0 < v k 1 := by
        change 0 < 2 * ((k : ℝ) + 2) / (((k : ℝ) + 2) ^ 2 + 1)
        positivity
      have he1 : e₀ 1 = 0 := by simp [e₀]
      linarith
    have hv_ineq : ∀ k, -⟪e₀, z.fst⟫_ℝ + ⟪v k, z.snd⟫_ℝ ≤ 0 := fun k ↦ by
      let βk : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨v k, by simp [hv_norm k]⟩
      have hk := mem_gammaCone_iff.mp hz βk
      have hΓk : (Γ βk : EuclideanSpace ℝ (Fin 2)) = e₀ := by simp [Γ, βk, hv_ne k, e₀S]
      simpa [hΓk, βk] using hk
    have hv_tend : Tendsto v atTop (𝓝 e₀) := by
      have ht0 : Tendsto (fun k : ℕ ↦ ((k + 2 : ℝ) ^ 2 - 1) / ((k + 2 : ℝ) ^ 2 + 1))
          atTop (𝓝 1) := by
        have hrew : (fun k : ℕ ↦ ((k + 2 : ℝ) ^ 2 - 1) / ((k + 2 : ℝ) ^ 2 + 1)) =
            fun k : ℕ ↦ 1 - 2 / ((k + 2 : ℝ) ^ 2 + 1) := funext fun k ↦ by
          have hden : (k + 2 : ℝ) ^ 2 + 1 ≠ 0 := by positivity
          field_simp [hden]; ring
        rw [hrew]
        have hnat : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ) ^ 2 + 1) atTop atTop :=
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_add
            tendsto_const_nhds
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hnat)
      have ht1 : Tendsto (fun k : ℕ ↦ 2 * (k + 2 : ℝ) / ((k + 2 : ℝ) ^ 2 + 1)) atTop (𝓝 0) := by
        have ht1_upp : Tendsto (fun k : ℕ ↦ (2 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 0) := by
          have hnat : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          simpa using tendsto_const_nhds.div_atTop hnat
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht1_upp
          (fun k ↦ by positivity) fun k ↦ ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hpi : Tendsto (fun (k : ℕ) (i : Fin 2) ↦
          if i = 0 then ((k + 2 : ℝ) ^ 2 - 1) / ((k + 2 : ℝ) ^ 2 + 1)
          else 2 * (k + 2 : ℝ) / ((k + 2 : ℝ) ^ 2 + 1))
          atTop (𝓝 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
        rw [tendsto_pi_nhds]; intro i; fin_cases i
        · simpa using ht0
        · simpa using ht1
      have he₀_eq : (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) = e₀ := by
        apply PiLp.ext; intro i; fin_cases i <;> simp [e₀]
      change Tendsto (WithLp.toLp 2 ∘ fun k i ↦ _) atTop (𝓝 e₀)
      rw [← he₀_eq]
      exact ((PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).tendsto _).comp hpi
    have hlim := le_of_tendsto (tendsto_const_nhds.add (hv_tend.inner tendsto_const_nhds))
      (Eventually.of_forall hv_ineq)
    simpa [w, WithLp.prod_inner_apply] using hlim
  · rintro ⟨k, β, lam, hlam, hw_eq⟩
    have hfst1 : w.fst 1 = ∑ i, lam i * (-(Γ (β i) : EuclideanSpace ℝ (Fin 2)) 1) := by
      have h := congrArg (fun z :
          WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦ z.fst 1) hw_eq
      rw [withLp_sum_fst, eucl_sum_apply] at h
      simpa [WithLp.smul_fst, gammaNormal_fst] using h
    have hβ₀_zero : ∀ i, (β i : EuclideanSpace ℝ (Fin 2)) = e₀ → lam i = 0 := fun i hbi ↦ by
      have hw1 : w.fst 1 = 0 := by simp [w, e₀]
      have hterm_le : ∀ j, lam j * (-(Γ (β j) : EuclideanSpace ℝ (Fin 2)) 1) ≤ 0 := fun j ↦ by
        dsimp only [Γ]; split_ifs
        · rw [show (e₁S : EuclideanSpace ℝ (Fin 2)) 1 = 1 by simp [e₁S, e₁]]
          linarith [hlam j]
        · rw [show (e₀S : EuclideanSpace ℝ (Fin 2)) 1 = 0 by simp [e₀S, e₀]]
          norm_num
      have hmem := (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hterm_le j).mp
        (hfst1.symm.trans hw1) i (Finset.mem_univ i)
      simp only [Γ, hbi, ↓reduceIte, e₁S, e₁, PiLp.single_apply, Fin.isValue] at hmem
      linarith
    have hfst0_snd0 : w.fst 0 + w.snd 0 =
        ∑ i, lam i * (-(Γ (β i) : EuclideanSpace ℝ (Fin 2)) 0 +
          (β i : EuclideanSpace ℝ (Fin 2)) 0) := by
      have h1 := congrArg (fun z :
          WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦ z.fst 0) hw_eq
      have h2 := congrArg (fun z :
          WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦ z.snd 0) hw_eq
      rw [withLp_sum_fst, eucl_sum_apply] at h1
      rw [withLp_sum_snd, eucl_sum_apply] at h2
      rw [h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
    have hw_lhs : w.fst 0 + w.snd 0 = 0 := by simp [w, e₀]
    have hterm_nonpos : ∀ i, lam i * (-(Γ (β i) : EuclideanSpace ℝ (Fin 2)) 0 +
        (β i : EuclideanSpace ℝ (Fin 2)) 0) ≤ 0 := fun i ↦ by
      by_cases hbi : (β i : EuclideanSpace ℝ (Fin 2)) = e₀
      · simp [hβ₀_zero i hbi]
      · have hΓi : (Γ (β i) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp [Γ, hbi, e₀S, e₀]
        have hβi_le : (β i : EuclideanSpace ℝ (Fin 2)) 0 ≤ 1 := by
          have h1 : ‖(β i : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
            rw [norm_eq_of_mem_sphere (β i), one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
            Real.norm_eq_abs, sq_abs] at h1
          nlinarith [sq_nonneg ((β i : EuclideanSpace ℝ (Fin 2)) 0 - 1)]
        rw [hΓi]; exact mul_nonpos_of_nonneg_of_nonpos (hlam i) (by linarith)
    have hzero_terms := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hterm_nonpos i).mp
      (hfst0_snd0.symm.trans hw_lhs)
    have hlam_zero : ∀ i, lam i = 0 := fun i ↦ by
      by_cases hbi : (β i : EuclideanSpace ℝ (Fin 2)) = e₀
      · exact hβ₀_zero i hbi
      · have hzero := hzero_terms i (Finset.mem_univ i)
        have hΓi : (Γ (β i) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp [Γ, hbi, e₀S, e₀]
        have hβi_lt : (β i : EuclideanSpace ℝ (Fin 2)) 0 < 1 := by
          have h1 : ‖(β i : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
            rw [norm_eq_of_mem_sphere (β i), one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
            Real.norm_eq_abs, sq_abs] at h1
          refine lt_of_le_of_ne (by nlinarith [sq_nonneg ((β i : EuclideanSpace ℝ (Fin 2)) 0 - 1)])
            fun h0eq ↦ hbi ?_
          have h1eq : (β i : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by nlinarith
          ext j; fin_cases j <;> simp [e₀, h0eq, h1eq]
        rw [hΓi] at hzero
        exact (mul_eq_zero.mp hzero).resolve_right (by linarith)
    have hw_zero : w = 0 := by
      rw [hw_eq]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hlam_zero i]
    have h0 := congrArg (fun v :
        WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦ v.snd 0) hw_zero
    simp [w, e₀] at h0

end Witnesses

end PaperLib.Optimization.QuadraticFree
