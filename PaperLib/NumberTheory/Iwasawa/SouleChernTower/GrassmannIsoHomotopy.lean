/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannNdrPair

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Grassmannian Linear-Isometry and Cancellation Homotopy Calculus in `BU`

Develops the stable Grassmannian homotopy calculus inside the true classifying space
`complexBU = SeqColimit buStep`:

1. **Canonical Embeddings `Gr_r(ℂ^N) → complexBU`**: embeds every finite Grassmannian (`r ≤ N`)
   into `complexBU` via iterated rank stabilization and ambient inclusion, proving strict
   invariance under `rankStabilization` and `ambientInclusion`.
2. **Linear-Isometry & Coordinate-Embedding Homotopy Invariance**: proves that any two linear
   isometries `ℂ^{N₁} →ₗᵢ[ℂ] ℂ^{N₂}` induce homotopic maps into `complexBU`, hence any two
   Grassmannian-valued maps linked by a constant coordinate injection `GrassmannEmbed f g` are
   homotopic in `complexBU`.
3. **Orthogonal-Complement Nullhomotopy & Stable Cancellation**: proves `V ⊕ Vᗮ` deforms to a
   constant plane, `V ⊕ C ≃ V` in `complexBU`, and deduces the stable cancellation principle
   `homotopic_grassmannToComplexBU_of_cancel`.
-/

public noncomputable section

open CategoryTheory Module Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannNdrPair
open scoped BigOperators InnerProductSpace Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy

/-! ### 1. Canonical Embeddings and Linear-Isometry Homotopy Invariance -/

section LinearIsometryHomotopy

private lemma continuous_clm_comp {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : X → E →L[ℂ] E} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X ↦ (f x).comp (g x)) :=
  (ContinuousLinearMap.compL ℂ E E E).continuous₂.comp (hf.prodMk hg)

/-- Iterate `rankStabilization` `k` times on a finite Grassmannian. -/
def iterRankStab {r N : ℕ} : (k : ℕ) → finiteGrassmannian ℂ r N →
    finiteGrassmannian ℂ (r + k) (N + k)
  | 0, V => V
  | k + 1, V => rankStabilization (iterRankStab k V)

@[fun_prop] theorem continuous_iterRankStab (r N : ℕ) :
    ∀ k : ℕ, Continuous (iterRankStab (r := r) (N := N) k)
  | 0 => continuous_id
  | k + 1 => (continuous_rankStabilization (𝕜 := ℂ)).comp (continuous_iterRankStab r N k)

private lemma mem_iterRankStab {a b : ℕ} (k : ℕ) (W : finiteGrassmannian ℂ a b)
    (u : Fin (b + k) → ℂ) :
    u ∈ (iterRankStab k W).1 ↔ (fun i : Fin b ↦ u ⟨i.1 + k, by omega⟩) ∈ W.1 := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    rw [iterRankStab, mem_rankStabilization, ihk]; rfl

/-- Canonical embedding `Gr_r(ℂ^N) → buStage N = Gr_N(ℂ^{2N})` for `r ≤ N`, applying
`rankStabilization` `N - r` times followed by `ambientInclusion`. -/
def grassmannToBuStage {r N : ℕ} (h : r ≤ N) (V : finiteGrassmannian ℂ r N) : buStage N :=
  let W := iterRankStab (N - r) V
  let W1 : finiteGrassmannian ℂ N (N + (N - r)) := ⟨W.1, by rw [W.2]; omega⟩
  ambientInclusion (by omega : N + (N - r) ≤ 2 * N) W1

theorem mem_grassmannToBuStage {r N : ℕ} (h : r ≤ N) (V : finiteGrassmannian ℂ r N)
    (v : Fin (2 * N) → ℂ) :
    v ∈ (grassmannToBuStage h V).1 ↔
      (fun i : Fin N ↦ v ⟨i.1 + (N - r), by omega⟩) ∈ V.1 ∧
        ∀ j : Fin (2 * N), N + (N - r) ≤ j.1 → v j = 0 := by
  simp only [grassmannToBuStage, mem_ambientInclusion, mem_iterRankStab, Function.comp_apply,
    Fin.castLE_mk]

@[fun_prop] theorem continuous_grassmannToBuStage {r N : ℕ} (h : r ≤ N) :
    Continuous (grassmannToBuStage h) := by
  have hCast : Continuous (fun W : finiteGrassmannian ℂ (r + (N - r)) (N + (N - r)) ↦
      (⟨W.1, by rw [W.2]; omega⟩ : finiteGrassmannian ℂ N (N + (N - r)))) := by
    refine (isClosedEmbedding_starProjection_toEuclidean N (N + (N - r))).continuous_iff.mpr ?_
    refine (continuous_starProjection_toEuclidean (𝕜 := ℂ)).congr fun W ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1; apply Submodule.ext; intro x; simp [finiteGrassmannian.mem_toEuclidean]
  exact (continuous_ambientInclusion (𝕜 := ℂ) (by omega : N + (N - r) ≤ 2 * N)).comp
    (hCast.comp (continuous_iterRankStab r N (N - r)))

/-- Canonical continuous map `Gr_r(ℂ^N) → complexBU` for `r ≤ N` (`\label{def:sct-gih-tobu}`). -/
def grassmannToComplexBU {r N : ℕ} (h : r ≤ N) : C(finiteGrassmannian ℂ r N, complexBU) :=
  (buStageToComplexBU N).hom.comp ⟨grassmannToBuStage h, continuous_grassmannToBuStage h⟩

private def grassmannMapIsoLin {N₁ N₂ : ℕ}
    (Φ : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂)) :
    (Fin N₁ → ℂ) →ₗ[ℂ] (Fin N₂ → ℂ) :=
  (WithLp.linearEquiv 2 ℂ (Fin N₂ → ℂ)).toLinearMap.comp
    (Φ.toLinearMap.comp (WithLp.linearEquiv 2 ℂ (Fin N₁ → ℂ)).symm.toLinearMap)

private lemma grassmannMapIsoLin_injective {N₁ N₂ : ℕ}
    (Φ : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂)) :
    Function.Injective (grassmannMapIsoLin Φ) := fun _ _ hxy ↦
  (WithLp.linearEquiv 2 ℂ _).symm.injective
    (Φ.injective ((WithLp.linearEquiv 2 ℂ _).injective hxy))

/-- Linear-isometry Grassmannian map induced by any `Φ : ℂ^{N₁} →ₗᵢ[ℂ] ℂ^{N₂}`. -/
def grassmannMapIso {r N₁ N₂ : ℕ}
    (Φ : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂))
    (V : finiteGrassmannian ℂ r N₁) : finiteGrassmannian ℂ r N₂ :=
  finiteGrassmannian.map (grassmannMapIsoLin Φ) (grassmannMapIsoLin_injective Φ) V

@[fun_prop] theorem continuous_grassmannMapIso {r N₁ N₂ : ℕ}
    (Φ : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂)) :
    Continuous (grassmannMapIso (r := r) Φ) :=
  finiteGrassmannian.continuous_map _ _ (LinearMap.continuous_of_finiteDimensional _)

private lemma toEuclidean_grassmannMapIso {r N₁ N₂ : ℕ}
    (Φ : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂))
    (V : finiteGrassmannian ℂ r N₁) :
    (grassmannMapIso Φ V).toEuclidean = V.toEuclidean.map Φ.toLinearMap := by
  ext x
  rw [finiteGrassmannian.mem_toEuclidean, grassmannMapIso, finiteGrassmannian.coe_map,
    Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, hwx⟩
    refine ⟨WithLp.toLp 2 w, finiteGrassmannian.mem_toEuclidean.mpr hw, ?_⟩
    exact WithLp.ofLp_injective (p := 2) hwx
  · rintro ⟨y, hy, rfl⟩
    exact ⟨WithLp.ofLp y, finiteGrassmannian.mem_toEuclidean.mp hy, rfl⟩

/-- **Orthogonal-Range Isometries Are Homotopic**: if `ι₁, ι₂ : ℂ^{N₁} →ₗᵢ[ℂ] ℂ^{N₂}` have
orthogonal ranges (`∀ x y, ⟪ι₁ x, ι₂ y⟫ = 0`), then `grassmannMapIso ι₁` and `grassmannMapIso ι₂`
are homotopic via `cos(πt/2) ι₁ + sin(πt/2) ι₂` (`\label{lem:sct-gih-ortho-iso}`). -/
theorem homotopic_grassmannMapIso_of_orth {r N₁ N₂ : ℕ}
    (ι₁ ι₂ : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂))
    (horth : ∀ x y, ⟪ι₁ x, ι₂ y⟫_ℂ = 0) :
    (⟨grassmannMapIso (r := r) ι₁, continuous_grassmannMapIso ι₁⟩ :
        C(finiteGrassmannian ℂ r N₁, finiteGrassmannian ℂ r N₂)).Homotopic
      ⟨grassmannMapIso (r := r) ι₂, continuous_grassmannMapIso ι₂⟩ := by
  let θ (t : I) : ℝ := (t : ℝ) * (Real.pi / 2)
  let Φ (t : I) : EuclideanSpace ℂ (Fin N₁) →L[ℂ] EuclideanSpace ℂ (Fin N₂) :=
    ((Real.cos (θ t) : ℝ) : ℂ) • ι₁.toContinuousLinearMap +
      ((Real.sin (θ t) : ℝ) : ℂ) • ι₂.toContinuousLinearMap
  have hIso (t : I) (x y : EuclideanSpace ℂ (Fin N₁)) : ⟪Φ t x, Φ t y⟫_ℂ = ⟪x, y⟫_ℂ := by
    have h21 : ⟪ι₂ x, ι₁ y⟫_ℂ = 0 := by rw [← inner_conj_symm, horth y x]; simp
    have hsc : ((Real.cos (θ t) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ t) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ t)
    have hΦx : Φ t x = ((Real.cos (θ t) : ℝ) : ℂ) • ι₁ x + ((Real.sin (θ t) : ℝ) : ℂ) • ι₂ x :=
      rfl
    have hΦy : Φ t y = ((Real.cos (θ t) : ℝ) : ℂ) • ι₁ y + ((Real.sin (θ t) : ℝ) : ℂ) • ι₂ y :=
      rfl
    rw [hΦx, hΦy]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ι₁.inner_map_map, ι₂.inner_map_map, horth x y, h21,
      mul_zero, add_zero, zero_add]
    linear_combination ⟪x, y⟫_ℂ * hsc
  let Φiso (t : I) : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂) :=
    { toLinearMap := (Φ t).toLinearMap
      norm_map' := fun x ↦ by
        change ‖Φ t x‖ = ‖x‖
        have h := congrArg Complex.re (hIso t x x)
        simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
          Complex.ofReal_re] at h
        nlinarith [norm_nonneg (Φ t x), norm_nonneg x] }
  have hΦ_cont : Continuous Φ := by
    have hθ : Continuous θ := continuous_subtype_val.mul continuous_const
    exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)).smul continuous_const).add
      ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)).smul continuous_const)
  have hCont : Continuous (fun p : I × finiteGrassmannian ℂ r N₁ ↦
      grassmannMapIso (Φiso p.1) p.2) := by
    refine (isClosedEmbedding_starProjection_toEuclidean r N₂).continuous_iff.mpr ?_
    let T (p : I × finiteGrassmannian ℂ r N₁) :
        EuclideanSpace ℂ (Fin N₁) →L[ℂ] EuclideanSpace ℂ (Fin N₂) :=
      (Φ p.1).comp p.2.toEuclidean.starProjection
    have hT : Continuous T :=
      (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin N₁)) (EuclideanSpace ℂ (Fin N₁))
        (EuclideanSpace ℂ (Fin N₂))).continuous₂.comp
        ((hΦ_cont.comp continuous_fst).prodMk
          (continuous_starProjection_toEuclidean.comp continuous_snd))
    have hAdj : Continuous (fun p ↦ ContinuousLinearMap.adjoint (T p)) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin N₁))
        (F := EuclideanSpace ℂ (Fin N₂))).continuous.comp hT
    have hTT : Continuous (fun p ↦ (T p).comp (ContinuousLinearMap.adjoint (T p))) :=
      (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin N₂)) (EuclideanSpace ℂ (Fin N₁))
        (EuclideanSpace ℂ (Fin N₂))).continuous₂.comp (hT.prodMk hAdj)
    refine hTT.congr fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [toEuclidean_grassmannMapIso]
    apply ContinuousLinearMap.ext; intro w
    have hMem : T p ((ContinuousLinearMap.adjoint (T p)) w) ∈
        p.2.toEuclidean.map (Φiso p.1).toLinearMap :=
      ⟨p.2.toEuclidean.starProjection ((ContinuousLinearMap.adjoint (T p)) w),
        Submodule.starProjection_apply_mem _ _, rfl⟩
    have hOrth : w - T p ((ContinuousLinearMap.adjoint (T p)) w) ∈
        (p.2.toEuclidean.map (Φiso p.1).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨v, hv, rfl⟩ := hu
      rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left (T p)]
      have hTv : (ContinuousLinearMap.adjoint (T p)) (Φ p.1 v) = v := by
        apply ext_inner_right ℂ; intro z
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪Φ p.1 v, Φ p.1 (p.2.toEuclidean.starProjection z)⟫_ℂ = ⟪v, z⟫_ℂ
        rw [hIso p.1]
        have horth' := (Submodule.mem_orthogonal _ _).mp
          (Submodule.sub_starProjection_mem_orthogonal z) v hv
        rw [inner_sub_right, sub_eq_zero] at horth'
        exact horth'.symm
      have hTTv : T p v = Φ p.1 v := by
        change Φ p.1 (p.2.toEuclidean.starProjection v) = Φ p.1 v
        rw [Submodule.starProjection_eq_self_iff.mpr hv]
      change ⟪Φ p.1 v, w⟫_ℂ - ⟪(ContinuousLinearMap.adjoint (T p)) (Φ p.1 v),
        (ContinuousLinearMap.adjoint (T p)) w⟫_ℂ = 0
      rw [hTv, ContinuousLinearMap.adjoint_inner_right, hTTv, sub_self]
    exact (Submodule.eq_starProjection_of_mem_orthogonal' hMem hOrth (by
      change w = T p ((ContinuousLinearMap.adjoint (T p)) w) +
        (w - T p ((ContinuousLinearMap.adjoint (T p)) w)); abel)).symm
  refine ⟨{
    toFun := fun p ↦ grassmannMapIso (Φiso p.1) p.2
    continuous_toFun := hCont
    map_zero_left := fun V ↦ by
      apply finiteGrassmannian.toEuclidean_injective
      dsimp only [ContinuousMap.coe_mk]
      rw [toEuclidean_grassmannMapIso, toEuclidean_grassmannMapIso]
      congr 1; ext x; simp [Φiso, Φ, θ]
    map_one_left := fun V ↦ by
      apply finiteGrassmannian.toEuclidean_injective
      dsimp only [ContinuousMap.coe_mk]
      rw [toEuclidean_grassmannMapIso, toEuclidean_grassmannMapIso]
      congr 1; ext x; simp [Φiso, Φ, θ] }⟩

/-- Ambient linear isometry `ℂ^{N₁} →ₗᵢ[ℂ] ℂ^{N₂}` induced by `ι : Fin N₁ ↪ Fin N₂`. -/
def embedLinearIsometry {N₁ N₂ : ℕ} (ι : Fin N₁ ↪ Fin N₂) :
    EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂) where
  toLinearMap := (WithLp.linearEquiv 2 ℂ (Fin N₂ → ℂ)).symm.toLinearMap.comp
    ((Function.ExtendByZero.linearMap ℂ ℂ ι).comp
      (WithLp.linearEquiv 2 ℂ (Fin N₁ → ℂ)).toLinearMap)
  norm_map' x := by
    change ‖WithLp.toLp 2 (Function.ExtendByZero.linearMap ℂ ℂ ι (WithLp.ofLp x))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (Function.ExtendByZero.linearMap ℂ ℂ ι (WithLp.ofLp x))‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Function.ExtendByZero.linearMap_apply_of_injective ℂ ι.injective]
      · intro j _ hj
        have hnot : j ∉ range ι := fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)
        simp [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
    nlinarith [norm_nonneg (WithLp.toLp 2 (Function.ExtendByZero.linearMap ℂ ℂ ι (WithLp.ofLp x))),
      norm_nonneg x]

private lemma grassmannMapIso_embedLinearIsometry {r N₁ N₂ : ℕ} (ι : Fin N₁ ↪ Fin N₂)
    (V : finiteGrassmannian ℂ r N₁) :
    (grassmannMapIso (embedLinearIsometry ι) V).1 =
      V.1.map (Function.ExtendByZero.linearMap ℂ ℂ ι) := by
  rw [grassmannMapIso, finiteGrassmannian.coe_map]
  apply Submodule.ext; intro v
  simp only [Submodule.mem_map, grassmannMapIsoLin, LinearMap.comp_apply, embedLinearIsometry,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- Any two linear isometries `ι₁, ι₂ : ℂ^{N₁} →ₗᵢ[ℂ] ℂ^{N₂}` induce homotopic maps into
`Gr_r(ℂ^{N₂ + N₁})` after `ambientInclusion` (`\label{lem:sct-gih-any-iso}`). -/
theorem homotopic_ambientInclusion_grassmannMapIso {r N₁ N₂ : ℕ}
    (ι₁ ι₂ : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂)) :
    let inc : C(finiteGrassmannian ℂ r N₂, finiteGrassmannian ℂ r (N₂ + N₁)) :=
      ⟨ambientInclusion (Nat.le_add_right N₂ N₁), continuous_ambientInclusion _⟩
    (inc.comp ⟨grassmannMapIso ι₁, continuous_grassmannMapIso ι₁⟩).Homotopic
      (inc.comp ⟨grassmannMapIso ι₂, continuous_grassmannMapIso ι₂⟩) := by
  intro inc
  let jL : EuclideanSpace ℂ (Fin N₂) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (N₂ + N₁)) :=
    embedLinearIsometry ⟨Fin.castAdd N₁, Fin.castAdd_injective N₂ N₁⟩
  let jR : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (N₂ + N₁)) :=
    embedLinearIsometry ⟨Fin.natAdd N₂, Fin.natAdd_injective N₁ N₂⟩
  have horth (ι : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂)) :
      ∀ x y, ⟪(jL.comp ι) x, jR y⟫_ℂ = 0 := fun x y ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 < N₂
    · have hnot : k ∉ range (Fin.natAdd N₂) := by rintro ⟨j, rfl⟩; simp at hk
      simp [jR, embedLinearIsometry,
        Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
    · have hnot : k ∉ range (Fin.castAdd N₁) := by rintro ⟨j, rfl⟩; exact hk j.isLt
      simp [jL, embedLinearIsometry,
        Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
  have hEq (ι : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂)) :
      inc.comp ⟨grassmannMapIso ι, continuous_grassmannMapIso ι⟩ =
        ⟨grassmannMapIso (jL.comp ι), continuous_grassmannMapIso (jL.comp ι)⟩ := by
    apply ContinuousMap.ext; intro V; apply finiteGrassmannian.toEuclidean_injective
    dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, inc]
    rw [toEuclidean_grassmannMapIso]
    ext x
    simp only [finiteGrassmannian.mem_toEuclidean, mem_ambientInclusion, Submodule.mem_map]
    constructor
    · rintro ⟨hx1, hx2⟩
      have hx' : WithLp.toLp 2 (WithLp.ofLp x ∘ Fin.castLE (Nat.le_add_right N₂ N₁)) ∈
          (grassmannMapIso ι V).toEuclidean := finiteGrassmannian.mem_toEuclidean.mpr hx1
      rw [toEuclidean_grassmannMapIso, Submodule.mem_map] at hx'
      obtain ⟨y, hy, hyEq⟩ := hx'
      refine ⟨y, finiteGrassmannian.mem_toEuclidean.mp hy,
        WithLp.ofLp_injective (p := 2) (funext fun k ↦ ?_)⟩
      change Function.ExtendByZero.linearMap ℂ ℂ (Fin.castAdd N₁) (WithLp.ofLp (ι y)) k =
        WithLp.ofLp x k
      by_cases hk : k.1 < N₂
      · have hkEq : k = Fin.castAdd N₁ ⟨k.1, hk⟩ := Fin.ext rfl
        rw [hkEq, Function.ExtendByZero.linearMap_apply_of_injective ℂ
          (Fin.castAdd_injective N₂ N₁)]
        have := congrFun (congrArg WithLp.ofLp hyEq) ⟨k.1, hk⟩
        simpa [Function.comp_apply] using this
      · have hnot : k ∉ range (Fin.castAdd N₁) := by rintro ⟨j, rfl⟩; exact hk j.isLt
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot,
          hx2 k (Nat.le_of_not_gt hk)]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, fun k hk ↦ ?_⟩
      · have h1 : (WithLp.ofLp ((jL.comp ι).toLinearMap y) ∘
            Fin.castLE (Nat.le_add_right N₂ N₁)) = WithLp.ofLp (ι y) := funext fun i ↦ by
          change Function.ExtendByZero.linearMap ℂ ℂ (Fin.castAdd N₁) (WithLp.ofLp (ι y))
            (Fin.castLE (Nat.le_add_right N₂ N₁) i) = _
          have hEq' : Fin.castLE (Nat.le_add_right N₂ N₁) i = Fin.castAdd N₁ i := Fin.ext rfl
          rw [hEq', Function.ExtendByZero.linearMap_apply_of_injective ℂ
            (Fin.castAdd_injective N₂ N₁)]
        rw [h1]
        exact finiteGrassmannian.mem_toEuclidean.mp
          (by rw [toEuclidean_grassmannMapIso]
              exact ⟨y, finiteGrassmannian.mem_toEuclidean.mpr hy, rfl⟩)
      · have hnot : k ∉ range (Fin.castAdd N₁) := by
          rintro ⟨j, rfl⟩; simp only [Fin.val_castAdd] at hk; have := j.isLt; omega
        exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot
  rw [hEq ι₁, hEq ι₂]
  exact (homotopic_grassmannMapIso_of_orth (jL.comp ι₁) jR (horth ι₁)).trans
    (homotopic_grassmannMapIso_of_orth (jL.comp ι₂) jR (horth ι₂)).symm

/-- `ambientInclusion` commutes strictly with `grassmannToComplexBU`
(`\label{thm:sct-gih-tobu-iso}`). -/
theorem homotopic_grassmannToComplexBU_ambientInclusion {r N M : ℕ} (h : r ≤ N) (hNM : N ≤ M) :
    ((grassmannToComplexBU (h.trans hNM)).comp
      ⟨ambientInclusion hNM, continuous_ambientInclusion hNM⟩).Homotopic
      (grassmannToComplexBU h) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  induction d with
  | zero =>
    have hEq : (grassmannToComplexBU (h.trans (Nat.le_add_right N 0))).comp
        ⟨ambientInclusion (Nat.le_add_right N 0), continuous_ambientInclusion _⟩ =
        grassmannToComplexBU h := ContinuousMap.ext fun V ↦ by
      simp [grassmannToComplexBU, grassmannToBuStage]
    rw [hEq]
  | succ d ih =>
    have hstep1 : ((grassmannToComplexBU (by omega : r ≤ N + d + 1)).comp
        ⟨ambientStabilization, continuous_ambientStabilization⟩).Homotopic
        (grassmannToComplexBU (by omega : r ≤ N + d)) := by
      let K := N + d
      have hK : r ≤ K := by omega
      have hStrict : ∀ V : finiteGrassmannian ℂ r K,
          grassmannToBuStage (by omega : r ≤ K + 1) (ambientStabilization V) =
            buStep K (grassmannToBuStage hK V) := fun V ↦ by
        apply Subtype.ext; apply Submodule.ext; intro v
        have hLHS : v ∈ (grassmannToBuStage (by omega : r ≤ K + 1) (ambientStabilization V)).1 ↔
            (fun i : Fin K ↦ v ⟨i.1 + (K + 1 - r), by omega⟩) ∈ V.1 ∧
            v ⟨K + (K + 1 - r), by omega⟩ = 0 ∧
            ∀ j : Fin (2 * (K + 1)), (K + 1) + (K + 1 - r) ≤ j.1 → v j = 0 := by
          simp only [grassmannToBuStage, mem_ambientInclusion]
          constructor
          · rintro ⟨hv1, hv2⟩
            rw [mem_iterRankStab] at hv1
            simp only [Function.comp_apply, mem_ambientStabilization] at hv1
            refine ⟨hv1.1, ?_, hv2⟩
            simpa [Fin.last] using hv1.2
          · rintro ⟨hv1, hv2, hv3⟩
            refine ⟨?_, hv3⟩
            rw [mem_iterRankStab]
            simp only [Function.comp_apply, mem_ambientStabilization]
            exact ⟨hv1, by simpa [Fin.last] using hv2⟩
        have hRHS : v ∈ (buStep K (grassmannToBuStage hK V)).1 ↔
            (fun i : Fin K ↦ v ⟨i.1 + (K + 1 - r), by omega⟩) ∈ V.1 ∧
            (∀ j : Fin (2 * K), K + (K - r) ≤ j.1 → v ⟨j.1 + 1, by omega⟩ = 0) ∧
            v (Fin.last (2 * K + 1)) = 0 := by
          have hbu : buStep K (grassmannToBuStage hK V) =
              ambientStabilization (rankStabilization (grassmannToBuStage hK V)) := rfl
          rw [hbu, mem_ambientStabilization, mem_rankStabilization]
          simp only [grassmannToBuStage, mem_ambientInclusion]
          constructor
          · rintro ⟨⟨hv1, hv2⟩, hv3⟩
            rw [mem_iterRankStab] at hv1
            refine ⟨?_, fun j hj ↦ ?_, hv3⟩
            · convert hv1 using 1
              ext i; simp only [Fin.tail, Fin.init, Function.comp_apply]
              exact congrArg v (Fin.ext (by simp; omega))
            · convert hv2 j hj using 1
              exact congrArg v (Fin.ext (by simp))
          · rintro ⟨hv1, hv2, hv3⟩
            refine ⟨⟨?_, fun j hj ↦ ?_⟩, hv3⟩
            · rw [mem_iterRankStab]
              convert hv1 using 1
              ext i; simp only [Fin.tail, Fin.init, Function.comp_apply]
              exact congrArg v (Fin.ext (by simp; omega))
            · convert hv2 j hj using 1
              exact congrArg v (Fin.ext (by simp))
        rw [hLHS, hRHS]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, fun j hj ↦ ?_, ?_⟩
          · by_cases hj0 : j.1 = K + (K - r)
            · convert h2 using 2; apply Fin.ext; dsimp; omega
            · exact h3 ⟨j.1 + 1, by omega⟩ (by dsimp; omega)
          · by_cases hr0 : r = 0
            · convert h2 using 2; apply Fin.ext; simp only [Fin.val_last]; omega
            · exact h3 (Fin.last (2 * K + 1)) (by simp only [Fin.val_last]; omega)
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, ?_, fun j hj ↦ ?_⟩
          · by_cases hr0 : r = 0
            · convert h3 using 2; apply Fin.ext; simp only [Fin.val_last]; omega
            · convert h2 ⟨K + (K - r), by omega⟩ le_rfl using 2
              apply Fin.ext; dsimp; omega
          · by_cases hjl : j.1 = 2 * K + 1
            · convert h3 using 2; apply Fin.ext; simpa [Fin.last] using hjl
            · convert h2 ⟨j.1 - 1, by omega⟩ (by dsimp; omega) using 2
              apply Fin.ext; dsimp; omega
      have hMapEq : (grassmannToComplexBU (by omega : r ≤ K + 1)).comp
          ⟨ambientStabilization, continuous_ambientStabilization⟩ =
          grassmannToComplexBU hK := ContinuousMap.ext fun V ↦ by
        change seqIncl buStep (K + 1) (grassmannToBuStage (by omega : r ≤ K + 1)
            (ambientStabilization V)) = seqIncl buStep K (grassmannToBuStage hK V)
        rw [hStrict V, seqIncl_step]
      rw [hMapEq]
    have hComp : (grassmannToComplexBU (by omega : r ≤ N + (d + 1))).comp
        ⟨ambientInclusion (Nat.le_add_right N (d + 1)), continuous_ambientInclusion _⟩ =
        ((grassmannToComplexBU (by omega : r ≤ N + d + 1)).comp
          ⟨ambientStabilization, continuous_ambientStabilization⟩).comp
        ⟨ambientInclusion (Nat.le_add_right N d), continuous_ambientInclusion _⟩ :=
      ContinuousMap.ext fun V ↦ by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ← ambientInclusion_succ,
          ambientInclusion_ambientInclusion]
    rw [hComp]
    exact (hstep1.comp (ContinuousMap.Homotopic.refl _)).trans (ih (Nat.le_add_right N d))

/-- **Linear-Isometry Invariance in `complexBU`**: if `Φ : ℂ^{N₁} →ₗᵢ[ℂ] ℂ^{N₂}` is any constant
linear isometry (`r ≤ N₁ ≤ N₂`), then `grassmannToComplexBU ∘ grassmannMapIso Φ ≃
grassmannToComplexBU` (`\label{thm:sct-gih-tobu-iso}`). -/
theorem homotopic_grassmannToComplexBU_mapIso {r N₁ N₂ : ℕ} (h1 : r ≤ N₁) (h12 : N₁ ≤ N₂)
    (Φ : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂)) :
    ((grassmannToComplexBU (h1.trans h12)).comp
      ⟨grassmannMapIso Φ, continuous_grassmannMapIso Φ⟩).Homotopic
      (grassmannToComplexBU h1) := by
  let emb : Fin N₁ ↪ Fin N₂ := ⟨Fin.castLE h12, Fin.castLE_injective h12⟩
  let ι₀ : EuclideanSpace ℂ (Fin N₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N₂) :=
    embedLinearIsometry emb
  have h1' := homotopic_ambientInclusion_grassmannMapIso (r := r) Φ ι₀
  have h2' := (ContinuousMap.Homotopic.refl
    (grassmannToComplexBU (by omega : r ≤ N₂ + N₁))).comp h1'
  have hL : (grassmannToComplexBU (by omega : r ≤ N₂ + N₁)).comp
      ((⟨ambientInclusion (Nat.le_add_right N₂ N₁), continuous_ambientInclusion _⟩ :
        C(finiteGrassmannian ℂ r N₂, _)).comp
        ⟨grassmannMapIso Φ, continuous_grassmannMapIso Φ⟩) =
      ((grassmannToComplexBU (by omega : r ≤ N₂ + N₁)).comp
        ⟨ambientInclusion (Nat.le_add_right N₂ N₁), continuous_ambientInclusion _⟩).comp
        ⟨grassmannMapIso Φ, continuous_grassmannMapIso Φ⟩ := rfl
  have hR : (grassmannToComplexBU (by omega : r ≤ N₂ + N₁)).comp
      ((⟨ambientInclusion (Nat.le_add_right N₂ N₁), continuous_ambientInclusion _⟩ :
        C(finiteGrassmannian ℂ r N₂, _)).comp
        ⟨grassmannMapIso ι₀, continuous_grassmannMapIso ι₀⟩) =
      ((grassmannToComplexBU (by omega : r ≤ N₂ + N₁)).comp
        ⟨ambientInclusion (Nat.le_add_right N₂ N₁), continuous_ambientInclusion _⟩).comp
        ⟨grassmannMapIso ι₀, continuous_grassmannMapIso ι₀⟩ := rfl
  have hStepA := (homotopic_grassmannToComplexBU_ambientInclusion (h1.trans h12)
    (Nat.le_add_right N₂ N₁)).comp (ContinuousMap.Homotopic.refl
      ⟨grassmannMapIso Φ, continuous_grassmannMapIso Φ⟩)
  have hStepB := (homotopic_grassmannToComplexBU_ambientInclusion (h1.trans h12)
    (Nat.le_add_right N₂ N₁)).comp (ContinuousMap.Homotopic.refl
      ⟨grassmannMapIso ι₀, continuous_grassmannMapIso ι₀⟩)
  have hι₀ : (⟨grassmannMapIso ι₀, continuous_grassmannMapIso ι₀⟩ :
      C(finiteGrassmannian ℂ r N₁, finiteGrassmannian ℂ r N₂)) =
      ⟨ambientInclusion h12, continuous_ambientInclusion h12⟩ := by
    apply ContinuousMap.ext; intro V; apply Subtype.ext
    dsimp only [ContinuousMap.coe_mk]
    rw [grassmannMapIso_embedLinearIsometry]
    apply Submodule.ext; intro v
    rw [mem_ambientInclusion, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, fun j hj ↦ ?_⟩
      · convert hw using 1; ext i
        exact Function.ExtendByZero.linearMap_apply_of_injective ℂ emb.injective w i
      · have hnot : j ∉ range emb := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [emb] at this; omega
        exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot
    · rintro ⟨hv1, hv2⟩
      refine ⟨v ∘ Fin.castLE h12, hv1, funext fun j ↦ ?_⟩
      by_cases hj : j.1 < N₁
      · have hEq : j = emb ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hEq, Function.ExtendByZero.linearMap_apply_of_injective ℂ emb.injective]; rfl
      · have hnot : j ∉ range emb := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [emb] at this; omega
        rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot,
          hv2 j (Nat.le_of_not_gt hj)]
  exact (hStepA.symm.trans ((hL ▸ h2').trans (hR.symm ▸ hStepB))).trans
    (hι₀ ▸ homotopic_grassmannToComplexBU_ambientInclusion h1 h12)

private lemma finrank_map_extendByZero {N₁ N₂ : ℕ} (ι : Fin N₁ ↪ Fin N₂)
    (S : Submodule ℂ (Fin N₁ → ℂ)) :
    finrank ℂ (S.map (Function.ExtendByZero.linearMap ℂ ℂ ι)) = finrank ℂ S := by
  have hInj : Function.Injective ((Function.ExtendByZero.linearMap ℂ ℂ ι).domRestrict S) :=
    fun a b hab ↦ Subtype.ext (Function.extend_injective ι.injective 0 hab)
  have hRg : S.map (Function.ExtendByZero.linearMap ℂ ℂ ι) =
      LinearMap.range ((Function.ExtendByZero.linearMap ℂ ℂ ι).domRestrict S) := by
    ext w; simp [Submodule.mem_map]
  exact hRg ▸ LinearMap.finrank_range_of_inj hInj

/-- **Coordinate-Embedding Relation** on Grassmannian-valued maps: `GrassmannEmbed f g` means a
constant coordinate injection `ι : Fin N₁ ↪ Fin N₂` carries every fiber `f x` onto `g x`
(`\label{def:sct-gih-embed}`). -/
def GrassmannEmbed {X : Type*} {r₁ N₁ r₂ N₂ : ℕ}
    (f : X → finiteGrassmannian ℂ r₁ N₁) (g : X → finiteGrassmannian ℂ r₂ N₂) : Prop :=
  ∃ ι : Fin N₁ ↪ Fin N₂, ∀ x : X, (g x).1 = (f x).1.map (Function.ExtendByZero.linearMap ℂ ℂ ι)

theorem GrassmannEmbed.refl {X : Type*} {r N : ℕ} (f : X → finiteGrassmannian ℂ r N) :
    GrassmannEmbed f f :=
  ⟨Function.Embedding.refl _, fun x ↦ by
    rw [show Function.ExtendByZero.linearMap ℂ ℂ (Function.Embedding.refl (Fin N)) = LinearMap.id
      from LinearMap.ext fun v ↦ funext fun i ↦
        Function.ExtendByZero.linearMap_apply_of_injective ℂ Function.injective_id v i,
      Submodule.map_id]⟩

theorem GrassmannEmbed.trans {X : Type*} {r₁ N₁ r₂ N₂ r₃ N₃ : ℕ}
    {f : X → finiteGrassmannian ℂ r₁ N₁} {g : X → finiteGrassmannian ℂ r₂ N₂}
    {h : X → finiteGrassmannian ℂ r₃ N₃}
    (h1 : GrassmannEmbed f g) (h2 : GrassmannEmbed g h) : GrassmannEmbed f h := by
  obtain ⟨ι₁, hι₁⟩ := h1
  obtain ⟨ι₂, hι₂⟩ := h2
  refine ⟨ι₁.trans ι₂, fun x ↦ ?_⟩
  rw [hι₂ x, hι₁ x, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext; intro v; funext k
  change Function.ExtendByZero.linearMap ℂ ℂ ι₂ (Function.ExtendByZero.linearMap ℂ ℂ ι₁ v) k =
    Function.ExtendByZero.linearMap ℂ ℂ (ι₁.trans ι₂) v k
  by_cases hk : k ∈ range (ι₁.trans ι₂)
  · rcases hk with ⟨i, rfl⟩
    change Function.ExtendByZero.linearMap ℂ ℂ ι₂ (Function.ExtendByZero.linearMap ℂ ℂ ι₁ v)
        (ι₂ (ι₁ i)) = Function.ExtendByZero.linearMap ℂ ℂ (ι₁.trans ι₂) v ((ι₁.trans ι₂) i)
    rw [Function.ExtendByZero.linearMap_apply_of_injective ℂ ι₂.injective,
      Function.ExtendByZero.linearMap_apply_of_injective ℂ ι₁.injective,
      Function.ExtendByZero.linearMap_apply_of_injective ℂ (ι₁.trans ι₂).injective]
  · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ v hk]
    by_cases hk2 : k ∈ range ι₂
    · rcases hk2 with ⟨j, rfl⟩
      rw [Function.ExtendByZero.linearMap_apply_of_injective ℂ ι₂.injective]
      have hnot1 : j ∉ range ι₁ := fun ⟨i, hi⟩ ↦ hk ⟨i, by simp [hi]⟩
      exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ v hnot1
    · exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hk2

/-- Any two maps related by `GrassmannEmbed` induce homotopic maps into `complexBU`
(`\label{thm:sct-gih-embed-homot}`). -/
theorem homotopic_grassmannToComplexBU_of_embed {X : Type*} [TopologicalSpace X]
    {r₁ N₁ r₂ N₂ : ℕ} (h1 : r₁ ≤ N₁) (h2 : r₂ ≤ N₂)
    (f : C(X, finiteGrassmannian ℂ r₁ N₁)) (g : C(X, finiteGrassmannian ℂ r₂ N₂))
    (hEmb : GrassmannEmbed f g) :
    ((grassmannToComplexBU h1).comp f).Homotopic ((grassmannToComplexBU h2).comp g) := by
  by_cases hX : IsEmpty X
  · exact ⟨{ toFun := fun p ↦ hX.elim p.2
             continuous_toFun := continuous_of_discreteTopology
             map_zero_left := fun x ↦ hX.elim x
             map_one_left := fun x ↦ hX.elim x }⟩
  rw [not_isEmpty_iff] at hX
  obtain ⟨x₀⟩ := hX
  obtain ⟨ι, hι⟩ := hEmb
  have h12 : N₁ ≤ N₂ := by simpa using Fintype.card_le_of_injective ι ι.injective
  have hr : r₁ = r₂ := by
    have := congrArg (fun S : Submodule ℂ (Fin N₂ → ℂ) ↦ finrank ℂ S) (hι x₀)
    rw [(g x₀).2, finrank_map_extendByZero ι (f x₀).1, (f x₀).2] at this
    exact this.symm
  subst hr
  have hgEq : g = (⟨grassmannMapIso (embedLinearIsometry ι),
      continuous_grassmannMapIso (embedLinearIsometry ι)⟩ :
      C(finiteGrassmannian ℂ r₁ N₁, finiteGrassmannian ℂ r₁ N₂)).comp f := by
    apply ContinuousMap.ext; intro x; apply Subtype.ext
    exact (hι x).trans (grassmannMapIso_embedLinearIsometry ι (f x)).symm
  rw [hgEq]
  exact ((homotopic_grassmannToComplexBU_mapIso h1 h12 (embedLinearIsometry ι)).comp
    (ContinuousMap.Homotopic.refl f)).symm

/-- **Rank-Stabilization Invariance in `complexBU`**: `rankStabilization V` agrees strictly with
`V` in `complexBU` (`\label{thm:sct-gih-rankstab}`). -/
theorem grassmannToComplexBU_rankStabilization {r N : ℕ} (h : r ≤ N)
    (V : finiteGrassmannian ℂ r N) :
    grassmannToComplexBU (Nat.succ_le_succ h) (rankStabilization V) =
      grassmannToComplexBU h V := by
  have hStrict : grassmannToBuStage (Nat.succ_le_succ h) (rankStabilization V) =
      buStep N (grassmannToBuStage h V) := by
    apply Subtype.ext; apply Submodule.ext; intro v
    have hLHS : v ∈ (grassmannToBuStage (Nat.succ_le_succ h) (rankStabilization V)).1 ↔
        (fun i : Fin N ↦ v ⟨i.1 + (N - r + 1), by omega⟩) ∈ V.1 ∧
        ∀ j : Fin (2 * (N + 1)), (N + 1) + (N - r) ≤ j.1 → v j = 0 := by
      simp only [grassmannToBuStage, mem_ambientInclusion, Nat.succ_sub_succ_eq_sub]
      constructor
      · rintro ⟨hv1, hv2⟩
        rw [mem_iterRankStab, mem_rankStabilization] at hv1
        refine ⟨?_, hv2⟩
        convert hv1 using 1
        ext i; simp only [Fin.tail, Function.comp_apply]
        congr 1; apply Fin.ext; dsimp; omega
      · rintro ⟨hv1, hv2⟩
        refine ⟨?_, hv2⟩
        rw [mem_iterRankStab, mem_rankStabilization]
        convert hv1 using 1
        ext i; simp only [Fin.tail, Function.comp_apply]
        congr 1; apply Fin.ext; dsimp; omega
    have hRHS : v ∈ (buStep N (grassmannToBuStage h V)).1 ↔
        (fun i : Fin N ↦ v ⟨i.1 + (N - r + 1), by omega⟩) ∈ V.1 ∧
        (∀ j : Fin (2 * N), N + (N - r) ≤ j.1 → v ⟨j.1 + 1, by omega⟩ = 0) ∧
        v (Fin.last (2 * N + 1)) = 0 := by
      have hbu : buStep N (grassmannToBuStage h V) =
          ambientStabilization (rankStabilization (grassmannToBuStage h V)) := rfl
      rw [hbu, mem_ambientStabilization, mem_rankStabilization]
      simp only [grassmannToBuStage, mem_ambientInclusion]
      constructor
      · rintro ⟨⟨hv1, hv2⟩, hv3⟩
        rw [mem_iterRankStab] at hv1
        refine ⟨?_, fun j hj ↦ ?_, hv3⟩
        · convert hv1 using 1
          ext i; simp only [Fin.tail, Fin.init, Function.comp_apply]
          exact congrArg v (Fin.ext (by simp; omega))
        · convert hv2 j hj using 1
          exact congrArg v (Fin.ext (by simp))
      · rintro ⟨hv1, hv2, hv3⟩
        refine ⟨⟨?_, fun j hj ↦ ?_⟩, hv3⟩
        · rw [mem_iterRankStab]
          convert hv1 using 1
          ext i; simp only [Fin.tail, Fin.init, Function.comp_apply]
          exact congrArg v (Fin.ext (by simp; omega))
        · convert hv2 j hj using 1
          exact congrArg v (Fin.ext (by simp))
    rw [hLHS, hRHS]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj ↦ h2 ⟨j.1 + 1, by omega⟩ (by dsimp; omega),
        h2 (Fin.last (2 * N + 1)) (by simp only [Fin.val_last]; omega)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun j hj ↦ ?_⟩
      by_cases hjl : j.1 = 2 * N + 1
      · convert h3 using 2; apply Fin.ext; simpa [Fin.last] using hjl
      · convert h2 ⟨j.1 - 1, by omega⟩ (by dsimp; omega) using 2
        apply Fin.ext; dsimp; omega
  change seqIncl buStep (N + 1) (grassmannToBuStage (Nat.succ_le_succ h) (rankStabilization V)) =
    seqIncl buStep N (grassmannToBuStage h V)
  rw [hStrict, seqIncl_step]

/-- Iterated `rankStabilization` preserves `grassmannToComplexBU` strictly
(`\label{thm:sct-gih-rankstab}`). -/
theorem grassmannToComplexBU_iterRankStab {r N : ℕ} (h : r ≤ N) (k : ℕ)
    (V : finiteGrassmannian ℂ r N) :
    grassmannToComplexBU (by omega : r + k ≤ N + k) (iterRankStab k V) =
      grassmannToComplexBU h V := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [iterRankStab] using
      (grassmannToComplexBU_rankStabilization (by omega : r + k ≤ N + k)
        (iterRankStab k V)).trans ih

end LinearIsometryHomotopy

/-! ### 2. Orthogonal-Complement Nullhomotopy and Stable Cancellation -/

section CancellationCalculus

/-- **`V ⊕ Vᗮ` Deforms to a Constant Plane Inside `Gr_N(ℂ^{2N})`**: for any `f : C(X, Gr_r(ℂ^N))`,
`blockSum f (orthoComplement f)` is homotopic inside `Gr_{r + (N - r)}(ℂ^{N + N})` to a constant
subspace (`\label{thm:sct-gih-orth-null}`). -/
theorem exists_const_homotopic_blockSum_orthoComplement {X : Type*} [TopologicalSpace X]
    {r N : ℕ} (h : r ≤ N) (f : C(X, finiteGrassmannian ℂ r N)) :
    let g : C(X, finiteGrassmannian ℂ (r + (N - r)) (N + N)) :=
      ⟨fun x ↦ blockSum (f x) (orthoComplement (f x)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (f.continuous.prodMk ((continuous_orthoComplement r N).comp f.continuous))⟩
    ∃ Wc : finiteGrassmannian ℂ (r + (N - r)) (N + N),
      g.Homotopic (ContinuousMap.const X Wc) := by
  intro g
  let θ (t : I) : ℝ := (t : ℝ) * (Real.pi / 2)
  let R (t : I) : EuclideanSpace ℂ (Fin (N + N)) →L[ℂ] EuclideanSpace ℂ (Fin (N + N)) :=
    ({ toFun := fun z ↦ WithLp.toLp 2 (Fin.addCases
          (fun i : Fin N ↦ z (Fin.castAdd N i) +
            ((Real.sin (θ t) : ℝ) : ℂ) * z (Fin.natAdd N i))
          (fun j : Fin N ↦ ((Real.cos (θ t) : ℝ) : ℂ) * z (Fin.natAdd N j)))
       map_add' := fun u v ↦ WithLp.ofLp_injective (p := 2) <| funext fun k ↦
         Fin.addCases
           (fun i ↦ by
             simp only [PiLp.add_apply, Fin.addCases_left]; ring)
           (fun j ↦ by
             simp only [PiLp.add_apply, Fin.addCases_right]; ring) k
       map_smul' := fun c u ↦ WithLp.ofLp_injective (p := 2) <| funext fun k ↦
         Fin.addCases
           (fun i ↦ by
             simp only [PiLp.smul_apply, smul_eq_mul,
               RingHom.id_apply, Fin.addCases_left]; ring)
           (fun j ↦ by
             simp only [PiLp.smul_apply, smul_eq_mul,
               RingHom.id_apply, Fin.addCases_right]; ring) k } :
      EuclideanSpace ℂ (Fin (N + N)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (N + N))).toContinuousLinearMap
  have hIso (t : I) (x : X) : ∀ a ∈ (g x).toEuclidean, ∀ b ∈ (g x).toEuclidean,
      ⟪R t a, R t b⟫_ℂ = ⟪a, b⟫_ℂ := by
    intro a ha b hb
    have ha' := (mem_blockSum _ _ _).mp (finiteGrassmannian.mem_toEuclidean.mp ha)
    have hb' := (mem_blockSum _ _ _).mp (finiteGrassmannian.mem_toEuclidean.mp hb)
    have ha1 : WithLp.toLp 2 (fun i : Fin N ↦ a (Fin.castAdd N i)) ∈ (f x).toEuclidean :=
      finiteGrassmannian.mem_toEuclidean.mpr ha'.1
    have ha2 : WithLp.toLp 2 (fun i : Fin N ↦ a (Fin.natAdd N i)) ∈ (f x).toEuclideanᗮ := by
      rw [← toEuclidean_orthoComplement]; exact finiteGrassmannian.mem_toEuclidean.mpr ha'.2
    have hb1 : WithLp.toLp 2 (fun i : Fin N ↦ b (Fin.castAdd N i)) ∈ (f x).toEuclidean :=
      finiteGrassmannian.mem_toEuclidean.mpr hb'.1
    have hb2 : WithLp.toLp 2 (fun i : Fin N ↦ b (Fin.natAdd N i)) ∈ (f x).toEuclideanᗮ := by
      rw [← toEuclidean_orthoComplement]; exact finiteGrassmannian.mem_toEuclidean.mpr hb'.2
    have h12 : ∑ i : Fin N, starRingEnd ℂ (a (Fin.castAdd N i)) * b (Fin.natAdd N i) = 0 := by
      have h0 := (Submodule.mem_orthogonal _ _).mp hb2 _ ha1
      simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h0
    have h21 : ∑ i : Fin N, starRingEnd ℂ (a (Fin.natAdd N i)) * b (Fin.castAdd N i) = 0 := by
      have h0 := (Submodule.mem_orthogonal _ _).mp ha2 _ hb1
      have h0' := congrArg (starRingEnd ℂ) h0
      simp only [PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at h0'
      exact h0'
    have hsc : ((Real.sin (θ t) : ℝ) : ℂ) * ((Real.sin (θ t) : ℝ) : ℂ) +
        ((Real.cos (θ t) : ℝ) : ℂ) * ((Real.cos (θ t) : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by rw [← sq, ← sq, Real.sin_sq_add_cos_sq] :
        Real.sin (θ t) * Real.sin (θ t) + Real.cos (θ t) * Real.cos (θ t) = 1)
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [R, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Fin.addCases_left, Fin.addCases_right, RCLike.inner_apply, map_add,
      map_mul, Complex.conj_ofReal]
    have hExp :
        ∑ i : Fin N, (b (Fin.castAdd N i) + (Real.sin (θ t) : ℂ) * b (Fin.natAdd N i)) *
          (starRingEnd ℂ (a (Fin.castAdd N i)) +
            (Real.sin (θ t) : ℂ) * starRingEnd ℂ (a (Fin.natAdd N i))) +
        ∑ i : Fin N, (Real.cos (θ t) : ℂ) * b (Fin.natAdd N i) *
          ((Real.cos (θ t) : ℂ) * starRingEnd ℂ (a (Fin.natAdd N i))) =
        (∑ i : Fin N, b (Fin.castAdd N i) * starRingEnd ℂ (a (Fin.castAdd N i))) +
        (Real.sin (θ t) : ℂ) *
          (∑ i : Fin N, starRingEnd ℂ (a (Fin.castAdd N i)) * b (Fin.natAdd N i)) +
        (Real.sin (θ t) : ℂ) *
          (∑ i : Fin N, starRingEnd ℂ (a (Fin.natAdd N i)) * b (Fin.castAdd N i)) +
        ((Real.sin (θ t) : ℂ) * (Real.sin (θ t) : ℂ) +
          (Real.cos (θ t) : ℂ) * (Real.cos (θ t) : ℂ)) *
          (∑ i : Fin N, b (Fin.natAdd N i) * starRingEnd ℂ (a (Fin.natAdd N i))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hExp, h12, h21, hsc]; ring
  let Hgr (p : I × X) : finiteGrassmannian ℂ (r + (N - r)) (N + N) :=
    ⟨((g p.2).toEuclidean.map (R p.1).toLinearMap).map (WithLp.linearEquiv 2 ℂ _).toLinearMap, by
      rw [LinearEquiv.finrank_map_eq]
      have hInj : Function.Injective ((R p.1).toLinearMap.domRestrict (g p.2).toEuclidean) := by
        intro u v huv
        have h0 : R p.1 (u.1 - v.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr huv
        have hn : ⟪u.1 - v.1, u.1 - v.1⟫_ℂ = 0 := by
          rw [← hIso p.1 p.2 _ (Submodule.sub_mem _ u.2 v.2) _ (Submodule.sub_mem _ u.2 v.2),
            h0, inner_zero_left]
        exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hn))
      have hRg : (g p.2).toEuclidean.map (R p.1).toLinearMap =
          LinearMap.range ((R p.1).toLinearMap.domRestrict (g p.2).toEuclidean) := by
        ext w; simp [Submodule.mem_map]
      exact hRg ▸ (LinearMap.finrank_range_of_inj hInj).trans (finrank_toEuclidean (g p.2))⟩
  have hHgr_toEuc (p : I × X) :
      (Hgr p).toEuclidean = (g p.2).toEuclidean.map (R p.1).toLinearMap := by
    ext z; simp only [finiteGrassmannian.mem_toEuclidean, Hgr, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ (WithLp.ofLp_injective (p := 2) hxy) ▸ hy, fun hz ↦ ⟨z, hz, rfl⟩⟩
  have hR_cont : Continuous R := by
    let T0 : EuclideanSpace ℂ (Fin (N + N)) →L[ℂ] EuclideanSpace ℂ (Fin (N + N)) :=
      ({ toFun := fun z ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ z (Fin.castAdd N i)) (fun _ ↦ 0))
         map_add' := fun _ _ ↦ WithLp.ofLp_injective (p := 2) <| funext fun k ↦
           Fin.addCases
             (fun _ ↦ by simp only [PiLp.add_apply, Fin.addCases_left])
             (fun _ ↦ by simp only [PiLp.add_apply, Fin.addCases_right, add_zero]) k
         map_smul' := fun _ _ ↦ WithLp.ofLp_injective (p := 2) <| funext fun k ↦
           Fin.addCases
             (fun _ ↦ by
               simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.addCases_left])
             (fun _ ↦ by
               simp only [PiLp.smul_apply, smul_eq_mul,
                 RingHom.id_apply, Fin.addCases_right, mul_zero]) k } :
        _ →ₗ[ℂ] _).toContinuousLinearMap
    let Ts : EuclideanSpace ℂ (Fin (N + N)) →L[ℂ] EuclideanSpace ℂ (Fin (N + N)) :=
      ({ toFun := fun z ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ z (Fin.natAdd N i)) (fun _ ↦ 0))
         map_add' := fun _ _ ↦ WithLp.ofLp_injective (p := 2) <| funext fun k ↦
           Fin.addCases
             (fun _ ↦ by simp only [PiLp.add_apply, Fin.addCases_left])
             (fun _ ↦ by simp only [PiLp.add_apply, Fin.addCases_right, add_zero]) k
         map_smul' := fun _ _ ↦ WithLp.ofLp_injective (p := 2) <| funext fun k ↦
           Fin.addCases
             (fun _ ↦ by
               simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.addCases_left])
             (fun _ ↦ by
               simp only [PiLp.smul_apply, smul_eq_mul,
                 RingHom.id_apply, Fin.addCases_right, mul_zero]) k } :
        _ →ₗ[ℂ] _).toContinuousLinearMap
    let Tc : EuclideanSpace ℂ (Fin (N + N)) →L[ℂ] EuclideanSpace ℂ (Fin (N + N)) :=
      ({ toFun := fun z ↦ WithLp.toLp 2 (Fin.addCases (fun _ ↦ 0) (fun j ↦ z (Fin.natAdd N j)))
         map_add' := fun _ _ ↦ WithLp.ofLp_injective (p := 2) <| funext fun k ↦
           Fin.addCases
             (fun _ ↦ by simp only [PiLp.add_apply, Fin.addCases_left, add_zero])
             (fun _ ↦ by simp only [PiLp.add_apply, Fin.addCases_right]) k
         map_smul' := fun _ _ ↦ WithLp.ofLp_injective (p := 2) <| funext fun k ↦
           Fin.addCases
             (fun _ ↦ by
               simp only [PiLp.smul_apply, smul_eq_mul,
                 RingHom.id_apply, Fin.addCases_left, mul_zero])
             (fun _ ↦ by
               simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.addCases_right]) k } :
        _ →ₗ[ℂ] _).toContinuousLinearMap
    have hEq : R = fun t ↦ T0 + ((Real.sin (θ t) : ℝ) : ℂ) • Ts +
        ((Real.cos (θ t) : ℝ) : ℂ) • Tc := funext fun t ↦ by
      apply ContinuousLinearMap.ext; intro z
      apply WithLp.ofLp_injective (p := 2); funext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [R, T0, Ts, Tc, add_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Fin.addCases_left, mul_zero, add_zero]
      · simp only [R, T0, Ts, Tc, add_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Fin.addCases_right, mul_zero, zero_add]
    rw [hEq]
    have hθ : Continuous θ := continuous_subtype_val.mul continuous_const
    exact (continuous_const.add
      ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)).smul continuous_const)).add
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)).smul continuous_const)
  have hHgr_cont : Continuous Hgr := by
    refine (isClosedEmbedding_starProjection_toEuclidean
      (r + (N - r)) (N + N)).continuous_iff.mpr ?_
    let T (p : I × X) : EuclideanSpace ℂ (Fin (N + N)) →L[ℂ] EuclideanSpace ℂ (Fin (N + N)) :=
      (R p.1).comp (g p.2).toEuclidean.starProjection
    have hT : Continuous T :=
      continuous_clm_comp (hR_cont.comp continuous_fst)
        (continuous_starProjection_toEuclidean.comp (g.continuous.comp continuous_snd))
    have hAdj : Continuous (fun p ↦ ContinuousLinearMap.adjoint (T p)) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin (N + N)))
        (F := EuclideanSpace ℂ (Fin (N + N)))).continuous.comp hT
    refine (continuous_clm_comp hT hAdj).congr fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hHgr_toEuc]
    apply ContinuousLinearMap.ext; intro w
    have hMem : T p ((ContinuousLinearMap.adjoint (T p)) w) ∈
        (g p.2).toEuclidean.map (R p.1).toLinearMap :=
      ⟨(g p.2).toEuclidean.starProjection ((ContinuousLinearMap.adjoint (T p)) w),
        Submodule.starProjection_apply_mem _ _, rfl⟩
    have hOrth : w - T p ((ContinuousLinearMap.adjoint (T p)) w) ∈
        ((g p.2).toEuclidean.map (R p.1).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨v, hv, rfl⟩ := hu
      rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left (T p)]
      have hTv : (ContinuousLinearMap.adjoint (T p)) (R p.1 v) = v := by
        apply ext_inner_right ℂ; intro z
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪R p.1 v, R p.1 ((g p.2).toEuclidean.starProjection z)⟫_ℂ = ⟪v, z⟫_ℂ
        rw [hIso p.1 p.2 v hv _ (Submodule.starProjection_apply_mem _ _)]
        have horth' := (Submodule.mem_orthogonal _ _).mp
          (Submodule.sub_starProjection_mem_orthogonal z) v hv
        rw [inner_sub_right, sub_eq_zero] at horth'
        exact horth'.symm
      have hTTv : T p v = R p.1 v := by
        change R p.1 ((g p.2).toEuclidean.starProjection v) = R p.1 v
        rw [Submodule.starProjection_eq_self_iff.mpr hv]
      change ⟪R p.1 v, w⟫_ℂ - ⟪(ContinuousLinearMap.adjoint (T p)) (R p.1 v),
        (ContinuousLinearMap.adjoint (T p)) w⟫_ℂ = 0
      rw [hTv, ContinuousLinearMap.adjoint_inner_right, hTTv, sub_self]
    exact (Submodule.eq_starProjection_of_mem_orthogonal' hMem hOrth (by
      change w = T p ((ContinuousLinearMap.adjoint (T p)) w) +
        (w - T p ((ContinuousLinearMap.adjoint (T p)) w)); abel)).symm
  let WcSub : Submodule ℂ (Fin (N + N) → ℂ) :=
    { carrier := {v | ∀ j : Fin N, v (Fin.natAdd N j) = 0}
      add_mem' := fun ha hb j ↦ by
        simp only [Pi.add_apply, Set.mem_ofPred_eq.mp ha j, Set.mem_ofPred_eq.mp hb j, add_zero]
      zero_mem' := fun _ ↦ rfl
      smul_mem' := fun c _ ha j ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Set.mem_ofPred_eq.mp ha j, mul_zero] }
  let Wc : finiteGrassmannian ℂ (r + (N - r)) (N + N) :=
    ⟨WcSub, by
      let φ : (Fin N → ℂ) →ₗ[ℂ] (Fin (N + N) → ℂ) :=
        Function.ExtendByZero.linearMap ℂ ℂ (Fin.castAdd N)
      have hRg : WcSub = LinearMap.range φ := by
        ext v; simp only [WcSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, LinearMap.mem_range]
        constructor
        · intro hv
          refine ⟨fun i ↦ v (Fin.castAdd N i), funext fun k ↦ ?_⟩
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · simp [φ, Function.ExtendByZero.linearMap_apply_of_injective ℂ
              (Fin.castAdd_injective N N)]
          · have hnot : Fin.natAdd N j ∉ range (Fin.castAdd N) := by
              rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
            rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot, hv j]
        · rintro ⟨w, rfl⟩ j
          have hnot : Fin.natAdd N j ∉ range (Fin.castAdd N) := by
            rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
          exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot
      rw [hRg, LinearMap.finrank_range_of_inj (Function.extend_injective
        (Fin.castAdd_injective N N) 0), finrank_fin_fun]; omega⟩
  have hHgr_zero (x : X) : Hgr (0, x) = g x := by
    apply finiteGrassmannian.toEuclidean_injective
    rw [hHgr_toEuc]
    have hR0 : R 0 = 1 := by
      apply ContinuousLinearMap.ext; intro z; apply WithLp.ofLp_injective (p := 2); funext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [R, θ, Icc.coe_zero, zero_mul, Real.sin_zero, Complex.ofReal_zero, zero_mul,
          add_zero, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp, Fin.addCases_left, one_apply_eq_self]
      · simp only [R, θ, Icc.coe_zero, zero_mul, Real.cos_zero, Complex.ofReal_one, one_mul,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp, Fin.addCases_right, one_apply_eq_self]
    rw [hR0, show (1 : EuclideanSpace ℂ (Fin (N + N)) →L[ℂ] _).toLinearMap = LinearMap.id from rfl,
      Submodule.map_id]
  have hHgr_one (x : X) : Hgr (1, x) = Wc := by
    apply Subtype.ext
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((Hgr (1, x)).2.trans Wc.2.symm)
    rintro v ⟨u, ⟨z, _, rfl⟩, rfl⟩
    intro j
    change ((R 1 z).ofLp) (Fin.natAdd N j) = 0
    simp only [R, θ, Icc.coe_one, one_mul, Real.cos_pi_div_two, Complex.ofReal_zero, zero_mul,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Fin.addCases_right]
  exact ⟨Wc, ⟨{
    toFun := Hgr
    continuous_toFun := hHgr_cont
    map_zero_left := hHgr_zero
    map_one_left := hHgr_one }⟩⟩

/-- **`V ⊕ Vᗮ` Is Nullhomotopic in `complexBU`** (`\label{thm:sct-gih-orth-null}`). -/
theorem homotopic_grassmannToComplexBU_blockSum_orthoComplement {X : Type*} [TopologicalSpace X]
    {r N : ℕ} (h : r ≤ N) (f : C(X, finiteGrassmannian ℂ r N)) :
    let g : C(X, finiteGrassmannian ℂ (r + (N - r)) (N + N)) :=
      ⟨fun x ↦ blockSum (f x) (orthoComplement (f x)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (f.continuous.prodMk ((continuous_orthoComplement r N).comp f.continuous))⟩
    ((grassmannToComplexBU (by omega : r + (N - r) ≤ N + N)).comp g).Homotopic
      (ContinuousMap.const X complexBUBase) := by
  intro g
  obtain ⟨Wc, hToConst⟩ := exists_const_homotopic_blockSum_orthoComplement h f
  obtain ⟨γ⟩ := pathConnectedSpace_complexBU.joined
    (grassmannToComplexBU (by omega : r + (N - r) ≤ N + N) Wc) complexBUBase
  have hConstH : ((grassmannToComplexBU (by omega : r + (N - r) ≤ N + N)).comp
      (ContinuousMap.const X Wc)).Homotopic (ContinuousMap.const X complexBUBase) :=
    ⟨{ toFun := fun p ↦ γ p.1
       continuous_toFun := γ.continuous.comp continuous_fst
       map_zero_left := fun _ ↦ γ.source
       map_one_left := fun _ ↦ γ.target }⟩
  exact ((ContinuousMap.Homotopic.refl _).comp hToConst).trans hConstH

/-- **Adding a Constant Bundle Preserves the Homotopy Class in `complexBU`**: for any
`f : C(X, Gr_r(ℂ^N))` and any constant plane `C : Gr_c(ℂ^M)`, `blockSum f (const C)` is homotopic
to `f` in `complexBU` (`\label{thm:sct-gih-const-add}`). -/
theorem homotopic_grassmannToComplexBU_blockSum_const {X : Type*} [TopologicalSpace X]
    {r N c M : ℕ} (hr : r ≤ N) (hc : c ≤ M) (f : C(X, finiteGrassmannian ℂ r N))
    (C : finiteGrassmannian ℂ c M) :
    let g : C(X, finiteGrassmannian ℂ (r + c) (N + M)) :=
      ⟨fun x ↦ blockSum (f x) C, (continuous_blockSum (𝕜 := ℂ)).comp
        (f.continuous.prodMk continuous_const)⟩
    ((grassmannToComplexBU (by omega : r + c ≤ N + M)).comp g).Homotopic
      ((grassmannToComplexBU hr).comp f) := by
  intro g
  let bC : OrthonormalBasis (Fin c) ℂ C.toEuclidean :=
    stdOrthonormalBasis ℂ C.toEuclidean |>.reindex (finCongr (finrank_toEuclidean C))
  let Φ : EuclideanSpace ℂ (Fin (N + c)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (N + M)) :=
    { toLinearMap :=
        { toFun := fun v ↦ WithLp.toLp 2 (Fin.addCases
            (fun i : Fin N ↦ v ⟨i.1 + c, by omega⟩)
            (fun j : Fin M ↦ ∑ k : Fin c, v ⟨k.1, by omega⟩ * (bC k).1 j))
          map_add' := fun u v ↦ WithLp.ofLp_injective (p := 2) <| funext fun idx ↦
            Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp [add_mul, Finset.sum_add_distrib]) idx
          map_smul' := fun s u ↦ WithLp.ofLp_injective (p := 2) <| funext fun idx ↦
            Fin.addCases (fun i ↦ by simp)
              (fun j ↦ by simp [Finset.mul_sum, mul_assoc]) idx }
      norm_map' := fun v ↦ by
        let out : EuclideanSpace ℂ (Fin (N + M)) :=
          WithLp.toLp 2 (Fin.addCases (motive := fun _ ↦ ℂ)
            (fun i : Fin N ↦ v ⟨i.1 + c, by omega⟩)
            (fun j : Fin M ↦ ∑ k : Fin c, v ⟨k.1, by omega⟩ * (bC k).1 j))
        change ‖out‖ = ‖v‖
        let wR : EuclideanSpace ℂ (Fin M) := ∑ k : Fin c, v ⟨k.1, by omega⟩ • (bC k).1
        have hwR_sq : ‖wR‖ ^ 2 = ∑ k : Fin c, ‖v ⟨k.1, by omega⟩‖ ^ 2 := by
          have h1 : ⟪wR, wR⟫_ℂ = ∑ k : Fin c, ((‖v ⟨k.1, by omega⟩‖ ^ 2 : ℝ) : ℂ) := by
            simp only [wR, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_eq_single k]
            · have horth := orthonormal_iff_ite.mp bC.orthonormal k k
              have hval : ⟪(bC k).1, (bC k).1⟫_ℂ = 1 := by
                simpa only [Submodule.coe_inner, ↓reduceIte] using horth
              rw [hval, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            · intro l _ hlk
              have horth := orthonormal_iff_ite.mp bC.orthonormal l k
              have hval : ⟪(bC l).1, (bC k).1⟫_ℂ = 0 := by
                simpa only [Submodule.coe_inner, hlk, ↓reduceIte] using horth
              rw [hval, mul_zero]
            · intro h; exact absurd (Finset.mem_univ k) h
          have hr1 := congrArg Complex.re h1
          simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
            Complex.ofReal_re, Complex.re_sum] using hr1
        have hsq : ‖out‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
          simp only [out, Fin.addCases_left, Fin.addCases_right]
          have hR_eq : ∑ j : Fin M, ‖∑ k : Fin c, v ⟨k.1, by omega⟩ * (bC k).1 j‖ ^ 2 =
              ‖wR‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1; simp [wR, Finset.sum_apply, smul_eq_mul]
          rw [hR_eq, hwR_sq, EuclideanSpace.norm_sq_eq]
          let eShift : Fin (c + N) ≃ Fin (N + c) := finCongr (Nat.add_comm c N)
          rw [← Equiv.sum_comp eShift, Fin.sum_univ_add, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 2; exact congrArg v.ofLp (Fin.ext (by simp [eShift]))
        nlinarith [norm_nonneg out, norm_nonneg v] }
  have hMapEq : g = (⟨grassmannMapIso Φ, continuous_grassmannMapIso Φ⟩ :
      C(finiteGrassmannian ℂ (r + c) (N + c), finiteGrassmannian ℂ (r + c) (N + M))).comp
      ⟨fun x ↦ iterRankStab c (f x), (continuous_iterRankStab r N c).comp f.continuous⟩ := by
    apply ContinuousMap.ext; intro x; apply finiteGrassmannian.toEuclidean_injective
    dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, g]
    rw [toEuclidean_grassmannMapIso]
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rintro w ⟨v, hv, rfl⟩
      rw [finiteGrassmannian.mem_toEuclidean, mem_blockSum]
      have hv' := (mem_iterRankStab c (f x) (WithLp.ofLp v)).mp
        (finiteGrassmannian.mem_toEuclidean.mp hv)
      refine ⟨?_, ?_⟩
      · convert hv' using 1; ext i; simp [Φ]
      · have hmemC : ∑ k : Fin c, v ⟨k.1, by omega⟩ • (bC k).1 ∈ C.toEuclidean :=
          Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (bC k).2
        convert finiteGrassmannian.mem_toEuclidean.mp hmemC using 1
        ext j; simp [Φ, Finset.sum_apply, smul_eq_mul]
    · have hRg : (iterRankStab c (f x)).toEuclidean.map Φ.toLinearMap =
          LinearMap.range (Φ.toLinearMap.domRestrict (iterRankStab c (f x)).toEuclidean) := by
        ext w; simp [Submodule.mem_map]
      exact hRg ▸ (LinearMap.finrank_range_of_inj
        (fun a b hab ↦ Subtype.ext (Φ.injective hab))).trans
        ((finrank_toEuclidean _).trans (finrank_toEuclidean _).symm)
  rw [hMapEq]
  have h1 := (homotopic_grassmannToComplexBU_mapIso (by omega : r + c ≤ N + c)
    (by omega : N + c ≤ N + M) Φ).comp
    (ContinuousMap.Homotopic.refl
      ⟨fun x ↦ iterRankStab c (f x), (continuous_iterRankStab r N c).comp f.continuous⟩)
  have h2 : (grassmannToComplexBU (by omega : r + c ≤ N + c)).comp
      ⟨fun x ↦ iterRankStab c (f x), (continuous_iterRankStab r N c).comp f.continuous⟩ =
      (grassmannToComplexBU hr).comp f := ContinuousMap.ext fun x ↦
    grassmannToComplexBU_iterRankStab hr c (f x)
  exact h2 ▸ h1

/-- **Stable Cancellation Principle in `complexBU`**: if `blockSum f (orthoComplement g)` admits a
`GrassmannEmbed` from `blockSum h (orthoComplement h)`, then `f` and `g` induce homotopic maps
into `complexBU` (`\label{thm:sct-gih-cancel}`). -/
theorem homotopic_grassmannToComplexBU_of_cancel {X : Type*} [TopologicalSpace X]
    {r₁ N₁ r₂ N₂ r₃ N₃ : ℕ} (h1 : r₁ ≤ N₁) (h2 : r₂ ≤ N₂) (h3 : r₃ ≤ N₃)
    (f : C(X, finiteGrassmannian ℂ r₁ N₁)) (g : C(X, finiteGrassmannian ℂ r₂ N₂))
    (h : C(X, finiteGrassmannian ℂ r₃ N₃))
    (hEmb : GrassmannEmbed
      (fun x ↦ blockSum (h x) (orthoComplement (h x)))
      (fun x ↦ blockSum (f x) (orthoComplement (g x)))) :
    ((grassmannToComplexBU h1).comp f).Homotopic ((grassmannToComplexBU h2).comp g) := by
  let fgO : C(X, finiteGrassmannian ℂ (r₁ + (N₂ - r₂)) (N₁ + N₂)) :=
    ⟨fun x ↦ blockSum (f x) (orthoComplement (g x)),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (f.continuous.prodMk ((continuous_orthoComplement r₂ N₂).comp g.continuous))⟩
  let hhO : C(X, finiteGrassmannian ℂ (r₃ + (N₃ - r₃)) (N₃ + N₃)) :=
    ⟨fun x ↦ blockSum (h x) (orthoComplement (h x)),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (h.continuous.prodMk ((continuous_orthoComplement r₃ N₃).comp h.continuous))⟩
  let gOg : C(X, finiteGrassmannian ℂ (r₂ + (N₂ - r₂)) (N₂ + N₂)) :=
    ⟨fun x ↦ blockSum (g x) (orthoComplement (g x)),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (g.continuous.prodMk ((continuous_orthoComplement r₂ N₂).comp g.continuous))⟩
  let L : C(X, finiteGrassmannian ℂ ((r₁ + (N₂ - r₂)) + r₂) ((N₁ + N₂) + N₂)) :=
    ⟨fun x ↦ blockSum (fgO x) (g x),
      (continuous_blockSum (𝕜 := ℂ)).comp (fgO.continuous.prodMk g.continuous)⟩
  let R : C(X, finiteGrassmannian ℂ (r₁ + (r₂ + (N₂ - r₂))) (N₁ + (N₂ + N₂))) :=
    ⟨fun x ↦ blockSum (f x) (gOg x),
      (continuous_blockSum (𝕜 := ℂ)).comp (f.continuous.prodMk gOg.continuous)⟩
  have hLR : GrassmannEmbed L R := by
    let ePerm : Fin ((N₁ + N₂) + N₂) ≃ Fin (N₁ + (N₂ + N₂)) :=
      { toFun := fun k ↦
          Fin.addCases (fun ab ↦ Fin.addCases (fun a ↦ Fin.castAdd (N₂ + N₂) a)
            (fun b ↦ Fin.natAdd N₁ (Fin.natAdd N₂ b)) ab)
            (fun c ↦ Fin.natAdd N₁ (Fin.castAdd N₂ c)) k
        invFun := fun k ↦
          Fin.addCases (fun a ↦ Fin.castAdd N₂ (Fin.castAdd N₂ a))
            (fun bc ↦ Fin.addCases (fun c ↦ Fin.natAdd (N₁ + N₂) c)
              (fun b ↦ Fin.castAdd N₂ (Fin.natAdd N₁ b)) bc) k
        left_inv := fun k ↦ by
          refine Fin.addCases (fun ab ↦ Fin.addCases
            (fun _ ↦ by simp only [Fin.addCases_left])
            (fun _ ↦ by simp only [Fin.addCases_left, Fin.addCases_right]) ab)
            (fun _ ↦ by simp only [Fin.addCases_right, Fin.addCases_left]) k
        right_inv := fun k ↦ by
          refine Fin.addCases (fun _ ↦ by simp only [Fin.addCases_left])
            (fun bc ↦ Fin.addCases
              (fun _ ↦ by simp only [Fin.addCases_right, Fin.addCases_left])
              (fun _ ↦ by simp only [Fin.addCases_right, Fin.addCases_left]) bc) k }
    refine ⟨ePerm.toEmbedding, fun x ↦ ?_⟩
    apply Submodule.ext; intro v
    rw [Submodule.mem_map]
    change v ∈ (blockSum (f x) (blockSum (g x) (orthoComplement (g x)))).1 ↔ _
    rw [mem_blockSum, mem_blockSum]
    constructor
    · rintro ⟨hv1, hv2, hv3⟩
      refine ⟨v ∘ ePerm, ?_, funext fun k ↦ ?_⟩
      · change (v ∘ ePerm) ∈ (blockSum (blockSum (f x) (orthoComplement (g x))) (g x)).1
        rw [mem_blockSum, mem_blockSum]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · convert hv1 using 1; ext a; simp only [Function.comp_apply, ePerm, Equiv.coe_fn_mk,
            Fin.addCases_left]
        · convert hv3 using 1; ext b; simp only [Function.comp_apply, ePerm, Equiv.coe_fn_mk,
            Fin.addCases_left, Fin.addCases_right]
        · convert hv2 using 1; ext c; simp only [Function.comp_apply, ePerm, Equiv.coe_fn_mk,
            Fin.addCases_right]
      · have hEq : k = ePerm.toEmbedding (ePerm.symm k) := (ePerm.apply_symm_apply k).symm
        conv_lhs => rw [hEq]
        rw [Function.ExtendByZero.linearMap_apply_of_injective ℂ ePerm.toEmbedding.injective]
        exact congrArg v hEq.symm
    · rintro ⟨w, hw, rfl⟩
      change w ∈ (blockSum (blockSum (f x) (orthoComplement (g x))) (g x)).1 at hw
      rw [mem_blockSum, mem_blockSum] at hw
      have hApp (k : Fin ((N₁ + N₂) + N₂)) :
          Function.ExtendByZero.linearMap ℂ ℂ ePerm.toEmbedding w (ePerm.toEmbedding k) = w k :=
        Function.ExtendByZero.linearMap_apply_of_injective ℂ ePerm.toEmbedding.injective w k
      refine ⟨?_, ?_, ?_⟩
      · convert hw.1.1 using 1; ext a
        simpa only [ePerm, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Fin.addCases_left] using
          hApp (Fin.castAdd N₂ (Fin.castAdd N₂ a))
      · convert hw.2 using 1; ext c
        simpa only [ePerm, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Fin.addCases_right] using
          hApp (Fin.natAdd (N₁ + N₂) c)
      · convert hw.1.2 using 1; ext b
        simpa only [ePerm, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Fin.addCases_left,
          Fin.addCases_right] using hApp (Fin.castAdd N₂ (Fin.natAdd N₁ b))
  obtain ⟨Wc, hWc⟩ := exists_const_homotopic_blockSum_orthoComplement h2 g
  have hR_to_f :
      ((grassmannToComplexBU (by omega : r₁ + (r₂ + (N₂ - r₂)) ≤ N₁ + (N₂ + N₂))).comp
        R).Homotopic ((grassmannToComplexBU h1).comp f) := by
    obtain ⟨Hg⟩ := hWc
    have hRC : R.Homotopic ⟨fun x ↦ blockSum (f x) Wc,
        (continuous_blockSum (𝕜 := ℂ)).comp (f.continuous.prodMk continuous_const)⟩ :=
      ⟨{ toFun := fun p ↦ blockSum (f p.2) (Hg p)
         continuous_toFun := (continuous_blockSum (𝕜 := ℂ)).comp
           ((f.continuous.comp continuous_snd).prodMk Hg.continuous)
         map_zero_left := fun x ↦ by simp [R, gOg, Hg.apply_zero]
         map_one_left := fun x ↦ by simp [Hg.apply_one] }⟩
    exact ((ContinuousMap.Homotopic.refl _).comp hRC).trans
      (homotopic_grassmannToComplexBU_blockSum_const h1
        (by omega : r₂ + (N₂ - r₂) ≤ N₂ + N₂) f Wc)
  have hL_to_g :
      ((grassmannToComplexBU (by omega : (r₁ + (N₂ - r₂)) + r₂ ≤ (N₁ + N₂) + N₂)).comp
        L).Homotopic ((grassmannToComplexBU h2).comp g) := by
    by_cases hX : IsEmpty X
    · exact ⟨{ toFun := fun p ↦ hX.elim p.2
               continuous_toFun := continuous_of_discreteTopology
               map_zero_left := fun x ↦ hX.elim x
               map_one_left := fun x ↦ hX.elim x }⟩
    rw [not_isEmpty_iff] at hX
    obtain ⟨x₀⟩ := hX
    obtain ⟨ι, hι⟩ := hEmb
    have hrEq : r₃ + (N₃ - r₃) = r₁ + (N₂ - r₂) := by
      have := congrArg (fun S : Submodule ℂ (Fin (N₁ + N₂) → ℂ) ↦ finrank ℂ S) (hι x₀)
      dsimp only at this
      rw [(blockSum (f x₀) (orthoComplement (g x₀))).2, finrank_map_extendByZero ι,
        (blockSum (h x₀) (orthoComplement (h x₀))).2] at this
      exact this.symm
    obtain ⟨Wh, hWh⟩ := exists_const_homotopic_blockSum_orthoComplement h3 h
    obtain ⟨Hh⟩ := hWh
    let mapι (W : finiteGrassmannian ℂ (r₃ + (N₃ - r₃)) (N₃ + N₃)) :
        finiteGrassmannian ℂ (r₁ + (N₂ - r₂)) (N₁ + N₂) :=
      ⟨W.1.map (Function.ExtendByZero.linearMap ℂ ℂ ι), by
        rw [finrank_map_extendByZero ι, W.2, hrEq]⟩
    have hmapι_cont : Continuous mapι := by
      refine (isClosedEmbedding_starProjection_toEuclidean _ _).continuous_iff.mpr ?_
      refine ((continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp
        (continuous_grassmannMapIso (embedLinearIsometry ι))).congr fun W ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1; apply Submodule.ext; intro z
      simp only [finiteGrassmannian.mem_toEuclidean, mapι, grassmannMapIso_embedLinearIsometry]
    have hfgO_C : fgO.Homotopic (ContinuousMap.const X (mapι Wh)) :=
      ⟨{ toFun := fun p ↦ mapι (Hh p)
         continuous_toFun := hmapι_cont.comp Hh.continuous
         map_zero_left := fun x ↦ Subtype.ext <| by
           change (Hh (0, x)).1.map (Function.ExtendByZero.linearMap ℂ ℂ ι) = (fgO x).1
           rw [Hh.apply_zero]
           exact (hι x).symm
         map_one_left := fun x ↦ by simp [Hh.apply_one] }⟩
    obtain ⟨Hfg⟩ := hfgO_C
    let Lg : C(X, finiteGrassmannian ℂ (r₂ + (r₁ + (N₂ - r₂))) (N₂ + (N₁ + N₂))) :=
      ⟨fun x ↦ blockSum (g x) (mapι Wh),
        (continuous_blockSum (𝕜 := ℂ)).comp (g.continuous.prodMk continuous_const)⟩
    let Lc : C(X, finiteGrassmannian ℂ ((r₁ + (N₂ - r₂)) + r₂) ((N₁ + N₂) + N₂)) :=
      ⟨fun x ↦ blockSum (mapι Wh) (g x),
        (continuous_blockSum (𝕜 := ℂ)).comp (continuous_const.prodMk g.continuous)⟩
    have hLLc : L.Homotopic Lc :=
      ⟨{ toFun := fun p ↦ blockSum (Hfg p) (g p.2)
         continuous_toFun := (continuous_blockSum (𝕜 := ℂ)).comp
           (Hfg.continuous.prodMk (g.continuous.comp continuous_snd))
         map_zero_left := fun x ↦ by simp [L, Hfg.apply_zero]
         map_one_left := fun x ↦ by simp [Lc, Hfg.apply_one] }⟩
    have hSwap : GrassmannEmbed Lc Lg := by
      let eSw : Fin ((N₁ + N₂) + N₂) ≃ Fin (N₂ + (N₁ + N₂)) :=
        { toFun := fun k ↦
            Fin.addCases (fun a ↦ Fin.natAdd N₂ a) (fun b ↦ Fin.castAdd (N₁ + N₂) b) k
          invFun := fun k ↦
            Fin.addCases (fun b ↦ Fin.natAdd (N₁ + N₂) b) (fun a ↦ Fin.castAdd N₂ a) k
          left_inv := fun k ↦ Fin.addCases
            (fun _ ↦ by simp only [Fin.addCases_left, Fin.addCases_right])
            (fun _ ↦ by simp only [Fin.addCases_right, Fin.addCases_left]) k
          right_inv := fun k ↦ Fin.addCases
            (fun _ ↦ by simp only [Fin.addCases_left, Fin.addCases_right])
            (fun _ ↦ by simp only [Fin.addCases_right, Fin.addCases_left]) k }
      refine ⟨eSw.toEmbedding, fun x ↦ ?_⟩
      apply Submodule.ext; intro v
      rw [Submodule.mem_map]
      change v ∈ (blockSum (g x) (mapι Wh)).1 ↔ _
      rw [mem_blockSum]
      constructor
      · rintro ⟨hv1, hv2⟩
        refine ⟨v ∘ eSw, ?_, funext fun k ↦ ?_⟩
        · change (v ∘ eSw) ∈ (blockSum (mapι Wh) (g x)).1
          rw [mem_blockSum]
          exact ⟨by convert hv2 using 1; ext a; simp only [Function.comp_apply, eSw,
              Equiv.coe_fn_mk, Fin.addCases_left],
            by convert hv1 using 1; ext b; simp only [Function.comp_apply, eSw,
              Equiv.coe_fn_mk, Fin.addCases_right]⟩
        · have hEq : k = eSw.toEmbedding (eSw.symm k) := (eSw.apply_symm_apply k).symm
          conv_lhs => rw [hEq]
          rw [Function.ExtendByZero.linearMap_apply_of_injective ℂ eSw.toEmbedding.injective]
          exact congrArg v hEq.symm
      · rintro ⟨w, hw, rfl⟩
        change w ∈ (blockSum (mapι Wh) (g x)).1 at hw
        rw [mem_blockSum] at hw
        have hApp (k : Fin ((N₁ + N₂) + N₂)) :
            Function.ExtendByZero.linearMap ℂ ℂ eSw.toEmbedding w (eSw.toEmbedding k) = w k :=
          Function.ExtendByZero.linearMap_apply_of_injective ℂ eSw.toEmbedding.injective w k
        refine ⟨?_, ?_⟩
        · convert hw.2 using 1; ext b
          simpa only [eSw, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Fin.addCases_right] using
            hApp (Fin.natAdd (N₁ + N₂) b)
        · convert hw.1 using 1; ext a
          simpa only [eSw, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Fin.addCases_left] using
            hApp (Fin.castAdd N₂ a)
    exact ((ContinuousMap.Homotopic.refl _).comp hLLc).trans
      ((homotopic_grassmannToComplexBU_of_embed _ _ Lc Lg hSwap).trans
        (homotopic_grassmannToComplexBU_blockSum_const h2 (by omega) g (mapι Wh)))
  exact hR_to_f.symm.trans
    ((homotopic_grassmannToComplexBU_of_embed _ _ L R hLR).symm.trans hL_to_g)

end CancellationCalculus

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `GrassmannIsoHomotopy`:
1. `grassmannToComplexBU` on `Gr_0(ℂ^0)` and `rankStabilization` at `r = 0, N = 0` agree;
2. `GrassmannEmbed` is reflexive on `buStage 1`;
3. Sharpness: `Gr_1(ℂ^2) = ℂP¹` is non-subsingleton (two distinct lines), so linear-isometry
   homotopy invariance is genuinely nontrivial (`\label{prop:sct-gih-ground}`). -/
theorem ground_and_sharpness_grassmannIsoHomotopy :
    (∀ V : finiteGrassmannian ℂ 0 0,
      grassmannToComplexBU (Nat.succ_le_succ (le_refl 0)) (rankStabilization V) =
        grassmannToComplexBU (le_refl 0) V) ∧
    GrassmannEmbed (id : buStage 1 → buStage 1) id ∧
    (∃ V W : buStage 1, V ≠ W) := by
  refine ⟨fun V ↦ grassmannToComplexBU_rankStabilization (le_refl 0) V, GrassmannEmbed.refl _, ?_⟩
  let V : buStage 1 :=
    ⟨Submodule.span ℂ ({Pi.single (0 : Fin 2) (1 : ℂ)} : Set (Fin 2 → ℂ)), by
      rw [finrank_span_singleton]
      intro h0; have := congrFun h0 0; simp at this⟩
  let W : buStage 1 :=
    ⟨Submodule.span ℂ ({Pi.single (1 : Fin 2) (1 : ℂ)} : Set (Fin 2 → ℂ)), by
      rw [finrank_span_singleton]
      intro h0; have := congrFun h0 1; simp at this⟩
  refine ⟨V, W, fun hEq ↦ ?_⟩
  have hmem : Pi.single (0 : Fin 2) (1 : ℂ) ∈ W.1 := by
    rw [← hEq]; exact Submodule.subset_span (mem_singleton _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have := congrFun hc 0
  simp at this

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
