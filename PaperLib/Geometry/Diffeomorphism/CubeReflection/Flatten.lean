/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Diffeomorphism.CubeReflection.BoxSwap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Geometry.Diffeomorphism.EuclideanGluing
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Diffeomorphism.Group
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace

/-!
# Local Flattening of Volume-Preserving Diffeomorphisms on Disjoint Subcubes

This module proves the local flattening lemma
(`EuclideanSpace.exists_diffeomorph_flatten_on_subcubes`) needed in the Besicovitch iteration of
the Goldstein–Hajłasz cube reflection theorem: near any point `p` in an open set
`U ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`), any `C^∞` volume-preserving diffeomorphism `F`
(`det DF ≡ 1`) can be modified inside a small ball `ball p r ⊆ U` to a `C^∞` volume-preserving
diffeomorphism `G` (`det DG ≡ 1`) that acts as a pure translation on finitely many pairwise
disjoint closed coordinate cubes `Q_j ⊆ ball p r` occupying more than half the volume of
`closedBall p r`.

## Main declarations

* `EuclideanSpace.composeDiffeo`: sequential composition of a finite family of `C^∞`
  diffeomorphisms, acting pointwise on pairwise disjoint supports.
* `EuclideanSpace.exists_diffeomorph_flatten_on_subcubes`: local linearization, `GL(n)^+` frame
  connection, point rearrangement, and Dacorogna–Moser correction flattening `F` on disjoint
  subcubes covering `> (1 / 2) * volume (closedBall p r)`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace EuclideanSpace

/-! ### 1. Disjoint-Support Composition of Diffeomorphisms -/

section DisjointCompose

/-- Prefix composition helper for `composeDiffeo`. -/
def composeDiffeoPrefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℕ) (φ : Fin M → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) :
    ℕ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E
  | 0 => Diffeomorph.refl 𝓘(ℝ, E) E ∞
  | k + 1 =>
    (composeDiffeoPrefix M φ k).trans
      (if hk : k < M then φ ⟨k, hk⟩ else Diffeomorph.refl 𝓘(ℝ, E) E ∞)

/-- Sequential composition of a finite family `φ : Fin M → E ≃ₘ^∞ E` of `C^∞` diffeomorphisms. -/
def composeDiffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℕ) (φ : Fin M → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) :
    E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
  composeDiffeoPrefix M φ M

private lemma composeDiffeo_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} (φ : Fin M → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    {U K : Fin M → Set E} (hU_disj : Pairwise (Disjoint on U))
    (hKU : ∀ j, K j ⊆ U j) (hφ_out : ∀ j, ∀ x ∉ K j, φ j x = x) :
    ∀ k ≤ M,
      (∀ x ∉ ⋃ j, K j, composeDiffeoPrefix M φ k x = x) ∧
      (∀ j : Fin M, ∀ x ∈ U j,
        composeDiffeoPrefix M φ k x = if j.1 < k then φ j x else x) := by
  intro k hk
  have hφ_U : ∀ (j : Fin M) (x : E), x ∈ U j → φ j x ∈ U j := fun j x hx ↦ by
    by_cases hxK : x ∈ K j
    · by_contra hy
      have hfix : φ j (φ j x) = φ j x := hφ_out j (φ j x) fun hK ↦ hy (hKU j hK)
      exact hy (((φ j).injective hfix).symm ▸ hx)
    · rwa [hφ_out j x hxK]
  induction k with
  | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_succ_le hk)
    have hkm : k < M := hk
    refine ⟨fun x hx ↦ ?_, fun j x hxU ↦ ?_⟩
    · have hxK : x ∉ K ⟨k, hkm⟩ := fun h ↦ hx (mem_iUnion.mpr ⟨⟨k, hkm⟩, h⟩)
      change (if hk' : k < M then φ ⟨k, hk'⟩ else Diffeomorph.refl 𝓘(ℝ, E) E ∞)
        (composeDiffeoPrefix M φ k x) = x
      simp only [hkm, ↓reduceDIte]
      rw [ih_out x hx, hφ_out ⟨k, hkm⟩ x hxK]
    · change (if hk' : k < M then φ ⟨k, hk'⟩ else Diffeomorph.refl 𝓘(ℝ, E) E ∞)
        (composeDiffeoPrefix M φ k x) = _
      simp only [hkm, ↓reduceDIte]
      rw [ih_in j x hxU]
      rcases lt_trichotomy j.1 k with hjk | hjk | hjk
      · have hjk' : j.1 < k + 1 := Nat.lt_succ_of_lt hjk
        simp only [hjk, hjk', ↓reduceIte]
        have hmem : φ j x ∈ U j := hφ_U j x hxU
        have hdisj : Disjoint (U j) (U ⟨k, hkm⟩) := hU_disj (Fin.ne_of_val_ne hjk.ne)
        exact hφ_out ⟨k, hkm⟩ _ fun hK ↦ hdisj.notMem_of_mem_left hmem (hKU _ hK)
      · have hnjk : ¬ j.1 < k := hjk ▸ lt_irrefl k
        have hjk' : j.1 < k + 1 := hjk ▸ Nat.lt_succ_self k
        simp only [hnjk, hjk', ↓reduceIte]
        congr 2; exact Fin.ext hjk.symm
      · have hn1 : ¬ j.1 < k := Nat.not_lt.mpr hjk.le
        have hn2 : ¬ j.1 < k + 1 := Nat.not_lt.mpr hjk
        simp only [hn1, hn2, ↓reduceIte]
        have hdisj : Disjoint (U j) (U ⟨k, hkm⟩) := hU_disj (Fin.ne_of_val_ne hjk.ne')
        exact hφ_out ⟨k, hkm⟩ _ fun hK ↦ hdisj.notMem_of_mem_left hxU (hKU _ hK)

theorem composeDiffeo_eq_self_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} (φ : Fin M → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    {U K : Fin M → Set E} (hU_disj : Pairwise (Disjoint on U))
    (hKU : ∀ j, K j ⊆ U j) (hφ_out : ∀ j, ∀ x ∉ K j, φ j x = x)
    {x : E} (hx : x ∉ ⋃ j, K j) :
    composeDiffeo M φ x = x :=
  (composeDiffeo_aux φ hU_disj hKU hφ_out M le_rfl).1 x hx

theorem composeDiffeo_eq_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} (φ : Fin M → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    {U K : Fin M → Set E} (hU_disj : Pairwise (Disjoint on U))
    (hKU : ∀ j, K j ⊆ U j) (hφ_out : ∀ j, ∀ x ∉ K j, φ j x = x)
    {j : Fin M} {x : E} (hx : x ∈ U j) :
    composeDiffeo M φ x = φ j x := by
  have h := (composeDiffeo_aux φ hU_disj hKU hφ_out M le_rfl).2 j x hx
  simp only [j.isLt, ↓reduceIte] at h; exact h

theorem composeDiffeo_det_eq_one {n : ℕ} {M : ℕ}
    (φ : Fin M → EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n))
    (hdet : ∀ j x,
      LinearMap.det (fderiv ℝ (φ j) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1) :
    ∀ x, LinearMap.det (fderiv ℝ (composeDiffeo M φ) x :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hrec : ∀ k ≤ M, ∀ x : E,
      LinearMap.det (fderiv ℝ (composeDiffeoPrefix M φ k) x : E →ₗ[ℝ] E) = 1 := by
    intro k hk
    induction k with
    | zero =>
      intro x
      have hid : (composeDiffeoPrefix M φ 0 : E → E) = id := rfl
      rw [hid]; simp
    | succ k ih =>
      intro x
      have hkm : k < M := hk
      let g : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := composeDiffeoPrefix M φ k
      have hg_cd : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.mp g.contMDiff
      have hφ_cd : ContDiff ℝ ∞ (φ ⟨k, hkm⟩) := contMDiff_iff_contDiff.mp (φ ⟨k, hkm⟩).contMDiff
      have heq : (composeDiffeoPrefix M φ (k + 1) : E → E) = φ ⟨k, hkm⟩ ∘ g := by
        ext y i
        change ((if hk' : k < M then φ ⟨k, hk'⟩ else Diffeomorph.refl 𝓘(ℝ, E) E ∞) (g y)) i =
          (φ ⟨k, hkm⟩ (g y)) i
        simp only [hkm, ↓reduceDIte]
      rw [heq, fderiv_comp x ((hφ_cd.differentiable (by simp)) (g x))
          (hg_cd.differentiable (by simp) x),
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hdet ⟨k, hkm⟩ (g x),
        ih (Nat.le_of_succ_le hk) x, mul_one]
  exact hrec M le_rfl

end DisjointCompose

/-! ### 2. Linearization with Unit Jacobian Determinant -/

section LinearizeUnitDet

private lemma one_sub_mul_le_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * t ≤ (1 - t) ^ k
  | 0 => by simp
  | k + 1 => by
    have hih := one_sub_mul_le_pow ht0 ht1 k
    have hmul : (1 - t) * (1 - (k : ℝ) * t) ≤ (1 - t) ^ (k + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr ht1)
    have hexp : 1 - ((k + 1 : ℕ) : ℝ) * t ≤ (1 - t) * (1 - (k : ℝ) * t) := by
      push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)]
    exact hexp.trans hmul

private lemma fderiv_diffeomorph_isInvertible {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ F x).IsInvertible := by
  let E := EuclideanSpace ℝ (Fin n)
  have hF_cd : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.mp F.contMDiff
  have hFinv_cd : ContDiff ℝ ∞ F.symm := contMDiff_iff_contDiff.mp F.symm.contMDiff
  have h1 : fderiv ℝ F.symm (F x) ∘L fderiv ℝ F x = ContinuousLinearMap.id ℝ E := by
    have hcomp := fderiv_comp x ((hFinv_cd.differentiable (by simp)) (F x))
      ((hF_cd.differentiable (by simp)) x)
    rw [show F.symm ∘ F = id from funext F.left_inv, fderiv_id] at hcomp; exact hcomp.symm
  have h2 : fderiv ℝ F x ∘L fderiv ℝ F.symm (F x) = ContinuousLinearMap.id ℝ E := by
    have hcomp := fderiv_comp (F x)
      ((hF_cd.differentiable (by simp)) (F.symm (F x)))
      ((hFinv_cd.differentiable (by simp)) (F x))
    rw [show F ∘ F.symm = id from funext F.right_inv, fderiv_id] at hcomp
    rw [show F.symm (F x) = x from F.left_inv x] at hcomp
    exact hcomp.symm
  let e : E ≃L[ℝ] E :=
    { toFun := fderiv ℝ F x
      invFun := fderiv ℝ F.symm (F x)
      map_add' := (fderiv ℝ F x).map_add
      map_smul' := (fderiv ℝ F x).map_smul
      left_inv := fun v ↦ by simpa using congrArg (fun T : E →L[ℝ] E ↦ T v) h1
      right_inv := fun v ↦ by simpa using congrArg (fun T : E →L[ℝ] E ↦ T v) h2
      continuous_toFun := (fderiv ℝ F x).continuous
      continuous_invFun := (fderiv ℝ F.symm (F x)).continuous }
  exact ⟨e, rfl⟩

private lemma exists_linearization_diffeomorph_det_eq_one {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (F : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n))
    (hF_det : ∀ x, LinearMap.det (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ U) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ r ∈ Set.Ioo 0 δ₀, ∃ ρ ∈ Set.Ioo 0 r, closedBall p r ⊆ U ∧
      (4 / 5 : ℝ) ≤ (ρ / r) ^ n ∧
      ∃ K_flat ⊆ ball p r, IsCompact K_flat ∧
        ∃ F_flat : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
          𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
          (∀ x ∉ K_flat, F_flat x = F x) ∧
          (∀ x ∈ closedBall p ρ, F_flat x = F p + fderiv ℝ F p (x - p)) ∧
          (∀ x, LinearMap.det (fderiv ℝ F_flat x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let A : E →L[ℝ] E := fderiv ℝ F p
  let S : E → E := fun x ↦ F p + A (x - p)
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
    (contMDiff_iff_contDiff.mp F.contMDiff).of_le (by simp)
  have hF_inv : ∀ x ∈ U, (fderiv ℝ F x).IsInvertible := fun x _ ↦
    fderiv_diffeomorph_isInvertible F x
  let lam : ℝ := 1 - 1 / (10 * (n : ℝ))
  let lam' : ℝ := (1 + lam) / 2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam : lam ∈ Ioo 0 1 := by
    refine ⟨sub_pos.mpr ?_, sub_lt_self _ (by positivity)⟩
    rw [div_lt_one (by positivity)]; nlinarith
  have hlam' : lam' ∈ Ioo 0 1 :=
    ⟨by dsimp [lam']; linarith [hlam.1], by dsimp [lam']; linarith [hlam.2]⟩
  have hlam_lt : lam < lam' := by dsimp [lam']; linarith [hlam.2]
  obtain ⟨r₀, hr₀_pos, hr₀_U, hlin⟩ :=
    exists_linearization_and_inverse_linearization hU le_top hF_cd.contDiffOn
      F.injective.injOn hF_inv hp hlam'
  let α : ℝ := 1 + 1 / (10 * (n : ℝ))
  have hα_gt : 1 < α := lt_add_of_pos_right _ (by positivity)
  have hα_lt : α < 2 := by
    dsimp [α]; have : 1 / (10 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  let r_lin : ℝ := min (r₀ / 2) (δ₀ / 4)
  have hr_lin_pos : 0 < r_lin := lt_min (half_pos hr₀_pos) (by positivity)
  have hr_lin_le : r_lin ≤ r₀ := (min_le_left _ _).trans (half_le_self hr₀_pos.le)
  let r : ℝ := α * r_lin
  have hr_pos : 0 < r := mul_pos (zero_lt_one.trans hα_gt) hr_lin_pos
  have hr_lt_δ₀ : r < δ₀ := by
    have h1 : r_lin ≤ δ₀ / 4 := min_le_right _ _
    dsimp [r]; nlinarith
  have hr_le_r₀ : r ≤ r₀ := by
    have h1 : r_lin ≤ r₀ / 2 := min_le_left _ _
    dsimp [r]; nlinarith
  have hr_U : closedBall p r ⊆ U := (closedBall_subset_closedBall hr_le_r₀).trans hr₀_U
  let ρ : ℝ := lam * r_lin
  have hρ_pos : 0 < ρ := mul_pos hlam.1 hr_lin_pos
  have hρ_lt_r : ρ < r := mul_lt_mul_of_pos_right (hlam.2.trans hα_gt) hr_lin_pos
  have hρ_lt_lam' : ρ < lam' * r_lin := mul_lt_mul_of_pos_right hlam_lt hr_lin_pos
  have hr_lin_lt_r : r_lin < r := lt_mul_of_one_lt_left hr_lin_pos hα_gt
  have hratio : (4 / 5 : ℝ) ≤ (ρ / r) ^ n := by
    have hdiv : ρ / r = lam / α := by
      dsimp [ρ, r]; rw [mul_div_mul_right _ _ hr_lin_pos.ne']
    have hge : 1 - 1 / (5 * (n : ℝ)) ≤ lam / α := by
      rw [le_div_iff₀ (zero_lt_one.trans hα_gt)]
      dsimp [lam, α]
      have h1 : (1 - 1 / (5 * (n : ℝ))) * (1 + 1 / (10 * (n : ℝ))) =
          1 - 1 / (10 * (n : ℝ)) - 1 / (50 * (n : ℝ) ^ 2) := by
        field_simp [hn_pos.ne']; ring
      have h2 : 0 ≤ 1 / (50 * (n : ℝ) ^ 2) := by positivity
      linarith
    have hbern : 4 / 5 ≤ (1 - 1 / (5 * (n : ℝ))) ^ n := by
      have hb := one_sub_mul_le_pow (t := 1 / (5 * (n : ℝ))) (by positivity)
        (by rw [div_le_one (by positivity)]; nlinarith) n
      have hne : (n : ℝ) * (1 / (5 * (n : ℝ))) = 1 / 5 := by field_simp [hn_pos.ne']
      linarith
    rw [hdiv]
    exact hbern.trans (pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith)
      hge n)
  obtain ⟨H₁, -, ⟨hH₁_cd, hH₁_inj, hH₁_inv, hH₁_img, hH₁_in, hH₁_out⟩, -⟩ :=
    hlin r_lin ⟨hr_lin_pos, hr_lin_le⟩
  let ψ := diffeomorphOfContDiffOn hU hH₁_cd hH₁_inj hH₁_inv
  have hF_img_open : IsOpen (F '' U) := F.toHomeomorph.isOpenMap U hU
  let F₁_toFun : E → E := fun x ↦ if x ∈ U then H₁ x else F x
  let F₁_invFun : E → E := fun y ↦
    if hy : y ∈ F '' U then (ψ.symm ⟨y, hH₁_img.symm.subset hy⟩ : E) else F.symm y
  have hF₁_left : LeftInverse F₁_invFun F₁_toFun := fun x ↦ by
    dsimp [F₁_toFun, F₁_invFun]
    by_cases hx : x ∈ U
    · have hfx : H₁ x ∈ F '' U := hH₁_img ▸ ⟨x, hx, rfl⟩
      rw [ite_eq_left hx, dite_eq_left hfx]
      have hψx : (ψ ⟨x, hx⟩ : E) = H₁ x :=
        diffeomorphOfContDiffOn_apply_coe hU hH₁_cd hH₁_inj hH₁_inv ⟨x, hx⟩
      have hsub : ψ.symm ⟨H₁ x, hH₁_img.symm.subset hfx⟩ = ⟨x, hx⟩ :=
        ψ.symm_apply_eq.mpr (Subtype.ext hψx.symm)
      exact congrArg Subtype.val hsub
    · have hfx : F x ∉ F '' U := fun ⟨z, hz, hzx⟩ ↦ hx (F.injective hzx ▸ hz)
      rw [ite_eq_right hx, dite_eq_right hfx]
      exact F.left_inv x
  have hF₁_right : RightInverse F₁_invFun F₁_toFun := fun y ↦ by
    dsimp [F₁_toFun, F₁_invFun]
    by_cases hy : y ∈ F '' U
    · let z := ψ.symm ⟨y, hH₁_img.symm.subset hy⟩
      have hzU : (z : E) ∈ U := z.2
      rw [dite_eq_left hy]
      change (if (z : E) ∈ U then H₁ z else F z) = y
      rw [ite_eq_left hzU]
      have hψz : (ψ z : E) = H₁ z :=
        diffeomorphOfContDiffOn_apply_coe hU hH₁_cd hH₁_inj hH₁_inv z
      rw [← hψz]
      exact congrArg Subtype.val (ψ.right_inv ⟨y, hH₁_img.symm.subset hy⟩)
    · have hny : F.symm y ∉ U := fun h ↦ hy ⟨F.symm y, h, F.apply_symm_apply y⟩
      rw [dite_eq_right hy, ite_eq_right hny]
      exact F.apply_symm_apply y
  have hcb_lin_U : closedBall p r_lin ⊆ U :=
    (closedBall_subset_closedBall hr_lin_lt_r.le).trans hr_U
  have hF₁_out_lin : ∀ x ∉ ball p r_lin, F₁_toFun x = F x := fun x hx ↦ by
    dsimp [F₁_toFun]; split_ifs with hxU
    · exact hH₁_out ⟨hxU, hx⟩
    · rfl
  have hF₁_cd : ContDiff ℝ ∞ F₁_toFun := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hxU : x ∈ U
    · exact (hH₁_cd.contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ by simp [F₁_toFun, hy])
    · have hx_out : x ∉ closedBall p r_lin := fun h ↦ hxU (hcb_lin_U h)
      exact (hF_cd.contDiffAt).congr_of_eventuallyEq
        (eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx_out) fun y hy ↦
          hF₁_out_lin y fun hb ↦ hy (ball_subset_closedBall hb))
  have hF₁_inv_out : ∀ w ∉ F '' closedBall p r_lin, F₁_invFun w = F.symm w :=
    fun w hw ↦ by
    have hmem : F.symm w ∉ ball p r_lin := fun h ↦
      hw ⟨F.symm w, ball_subset_closedBall h, F.apply_symm_apply w⟩
    have heq : F₁_toFun (F.symm w) = w := (hF₁_out_lin _ hmem).trans (F.apply_symm_apply w)
    calc F₁_invFun w = F₁_invFun (F₁_toFun (F.symm w)) := by rw [heq]
      _ = F.symm w := hF₁_left (F.symm w)
  have hF₁_inv_cont : Continuous F₁_invFun := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ F '' U
    · have hcont_sub :
          Continuous (fun w : ↥(F '' U) ↦ (ψ.symm ⟨w.1, hH₁_img.symm.subset w.2⟩ : E)) :=
        continuous_subtype_val.comp (ψ.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))
      have hev : F₁_invFun =ᶠ[𝓝 y] fun w ↦
          if hw : w ∈ F '' U then (ψ.symm ⟨w, hH₁_img.symm.subset hw⟩ : E) else 0 :=
        eventually_of_mem (hF_img_open.mem_nhds hy) fun w hw ↦ by
          dsimp [F₁_invFun]; rw [dite_eq_left hw, dite_eq_left hw]
      have hsub_at : ContinuousAt (fun w : E ↦
          if hw : w ∈ F '' U then (ψ.symm ⟨w, hH₁_img.symm.subset hw⟩ : E) else 0) y := by
        have h1 : ContinuousOn (fun w : E ↦
            if hw : w ∈ F '' U then (ψ.symm ⟨w, hH₁_img.symm.subset hw⟩ : E) else 0)
            (F '' U) :=
          continuousOn_iff_continuous_domRestrict.mpr
            (hcont_sub.congr fun w ↦ by simp only [domRestrict_apply, dite_eq_left w.2])
        exact h1.continuousAt (hF_img_open.mem_nhds hy)
      exact hsub_at.congr_of_eventuallyEq hev
    · have hcl : IsClosed (F '' closedBall p r_lin) :=
        ((isCompact_closedBall p r_lin).image F.continuous).isClosed
      have hny : y ∉ F '' closedBall p r_lin :=
        fun ⟨x, hx, hxy⟩ ↦ hy ⟨x, hcb_lin_U hx, hxy⟩
      have hF_inv_cont : ContinuousAt F.symm y :=
        (contMDiff_iff_contDiff.mp F.symm.contMDiff).continuous.continuousAt
      exact hF_inv_cont.congr_of_eventuallyEq
        (eventually_of_mem (hcl.isOpen_compl.mem_nhds hny) hF₁_inv_out)
  let F₁_homeo : E ≃ₜ E :=
    { toFun := F₁_toFun, invFun := F₁_invFun, left_inv := hF₁_left, right_inv := hF₁_right
      continuous_toFun := hF₁_cd.continuous, continuous_invFun := hF₁_inv_cont }
  have hF₁_all_inv : ∀ x : E, (fderiv ℝ F₁_homeo x).IsInvertible := fun x ↦ by
    by_cases hxU : x ∈ U
    · have hev : F₁_toFun =ᶠ[𝓝 x] H₁ :=
        eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ by simp [F₁_toFun, hy]
      change (fderiv ℝ F₁_toFun x).IsInvertible
      rw [hev.fderiv_eq]; exact hH₁_inv x hxU
    · have hx_out : x ∉ closedBall p r_lin := fun h ↦ hxU (hcb_lin_U h)
      have hev : F₁_toFun =ᶠ[𝓝 x] F :=
        eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx_out) fun y hy ↦
          hF₁_out_lin y fun hb ↦ hy (ball_subset_closedBall hb)
      change (fderiv ℝ F₁_toFun x).IsInvertible
      rw [hev.fderiv_eq]; exact fderiv_diffeomorph_isInvertible F x
  have hF₁_inv_cd : ContDiff ℝ ∞ F₁_homeo.symm := contDiffOn_univ.mp <|
    F₁_homeo.toOpenPartialHomeomorph.contDiffOn_symm_of_isInvertible_fderiv
      hF₁_cd.contDiffOn (fun x _ ↦ hF₁_all_inv x)
  let F₁ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    { toEquiv := F₁_homeo.toEquiv
      contMDiff_toFun := contMDiff_iff_contDiff.2 hF₁_cd
      contMDiff_invFun := contMDiff_iff_contDiff.2 hF₁_inv_cd }
  have hF₁_eq_S : ∀ x ∈ closedBall p (lam' * r_lin), F₁ x = S x := fun x hx ↦ by
    have hxU : x ∈ U := hcb_lin_U (closedBall_subset_closedBall (mul_le_of_le_one_left
      hr_lin_pos.le hlam'.2.le) hx)
    change F₁_toFun x = S x; simp only [F₁_toFun, hxU, ↓reduceIte]; exact hH₁_in hx
  have hF₁_eq_F : ∀ x ∉ ball p r_lin, F₁ x = F x := hF₁_out_lin
  let Ω_ann : Set E := ball p r \ closedBall p ρ
  have hΩ_open : IsOpen Ω_ann := isOpen_ball.sdiff isClosed_closedBall
  have hΩ_bdd : Bornology.IsBounded Ω_ann := isBounded_ball.subset sdiff_subset
  have hΩ_pc : IsPathConnected Ω_ann := isPathConnected_ball_sdiff_closedBall hn p hρ_pos hρ_lt_r
  have hdet_S : ∀ x, LinearMap.det (fderiv ℝ S x : E →ₗ[ℝ] E) = 1 := fun x ↦ by
    have hfd : fderiv ℝ S x = A :=
      (((A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)).const_add (F p)).congr_fderiv
        (by simp)).fderiv
    rw [hfd]; exact hF_det p
  have hF₁_det_pos : ∀ x ∈ Ω_ann, 0 < LinearMap.det (fderiv ℝ F₁ x : E →ₗ[ℝ] E) := by
    let d : E → ℝ := fun x ↦ LinearMap.det (fderiv ℝ F₁ x : E →ₗ[ℝ] E)
    have hd_cont : Continuous d :=
      (ContinuousLinearMap.contDiff_det.comp (hF₁_cd.fderiv_right (m := ∞) (by simp))).continuous
    have hd_ne : ∀ x, d x ≠ 0 := fun x ↦ by
      obtain ⟨e, he⟩ := hF₁_all_inv x
      have hcomp : (e.symm : E →L[ℝ] E) ∘L fderiv ℝ F₁ x = ContinuousLinearMap.id ℝ E := by
        rw [show fderiv ℝ (F₁ : E → E) x = (e : E →L[ℝ] E) from he.symm]; ext v; simp
      have hcomp_lm : ((e.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) ∘ₗ (fderiv ℝ F₁ x : E →ₗ[ℝ] E) =
          LinearMap.id :=
        LinearMap.ext fun v ↦ congrArg (fun T : E →L[ℝ] E ↦ T v) hcomp
      have hmul := congrArg LinearMap.det hcomp_lm
      rw [LinearMap.det_comp, LinearMap.det_id] at hmul
      exact right_ne_zero_of_mul_eq_one hmul
    let e0 : E := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e0, PiLp.single_apply]
    have hpos_coef : 0 ≤ (ρ + lam' * r_lin) / 2 := by
      have : 0 < lam' * r_lin := mul_pos hlam'.1 hr_lin_pos
      linarith
    let z₀ : E := p + ((ρ + lam' * r_lin) / 2) • e0
    have hz₀_dist : ‖z₀ - p‖ = (ρ + lam' * r_lin) / 2 := by
      simp [z₀, norm_smul, Real.norm_of_nonneg hpos_coef, he0_norm]
    have hz₀_ann : z₀ ∈ Ω_ann := ⟨mem_ball_iff_norm.mpr (by rw [hz₀_dist]; linarith [hρ_lt_r,
      show lam' * r_lin < r from (mul_lt_of_lt_one_left hr_lin_pos hlam'.2).trans hr_lin_lt_r]),
      fun h ↦ by linarith [mem_closedBall_iff_norm.mp h, hz₀_dist]⟩
    have hz₀_lam' : z₀ ∈ ball p (lam' * r_lin) :=
      mem_ball_iff_norm.mpr (by rw [hz₀_dist]; linarith)
    have hd_z₀ : d z₀ = 1 := by
      have hev : (F₁ : E → E) =ᶠ[𝓝 z₀] S :=
        eventually_of_mem (isOpen_ball.mem_nhds hz₀_lam') fun y hy ↦
          hF₁_eq_S y (ball_subset_closedBall hy)
      simp only [d, hev.fderiv_eq]; exact hdet_S z₀
    intro x hx
    obtain ⟨γ, hγ⟩ := hΩ_pc.joinedIn z₀ hz₀_ann x hx
    have hdγ_cont : Continuous (d ∘ γ.extend) := hd_cont.comp γ.continuous_extend
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hd_ne x heq
    · have hmem : (0 : ℝ) ∈ Icc ((d ∘ γ.extend) 1) ((d ∘ γ.extend) 0) := by
        simp only [comp_apply, Path.extend_zero, Path.extend_one, hd_z₀]
        exact ⟨hlt.le, zero_le_one⟩
      obtain ⟨t, ht, hdt⟩ := intermediate_value_Icc' zero_le_one hdγ_cont.continuousOn hmem
      exact hd_ne (γ.extend t) hdt
  have hF₁_one_in : ∃ K₀ ⊆ Ω_ann, IsCompact K₀ ∧
      ∀ x ∈ Ω_ann \ K₀, LinearMap.det (fderiv ℝ F₁ x : E →ₗ[ℝ] E) = 1 := by
    let K₀ : Set E := closedBall p r_lin \ ball p (lam' * r_lin)
    refine ⟨K₀, fun x hx ↦ ⟨closedBall_subset_ball hr_lin_lt_r hx.1, fun h ↦ hx.2
      (closedBall_subset_ball hρ_lt_lam' h)⟩,
      isCompact_closedBall p r_lin |>.diff isOpen_ball, fun x hx ↦ ?_⟩
    by_cases hx1 : x ∈ ball p (lam' * r_lin)
    · have hev : (F₁ : E → E) =ᶠ[𝓝 x] S :=
        eventually_of_mem (isOpen_ball.mem_nhds hx1) fun y hy ↦
          hF₁_eq_S y (ball_subset_closedBall hy)
      rw [hev.fderiv_eq]; exact hdet_S x
    · have hx2 : x ∉ closedBall p r_lin := fun h ↦ hx.2 ⟨h, hx1⟩
      have hev : (F₁ : E → E) =ᶠ[𝓝 x] F :=
        eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx2) fun y hy ↦
          hF₁_eq_F y fun hb ↦ hy (ball_subset_closedBall hb)
      rw [hev.fderiv_eq]; exact hF_det x
  have hF₁_one_out : ∀ x ∉ Ω_ann, LinearMap.det (fderiv ℝ F₁ x : E →ₗ[ℝ] E) = 1 := fun x hx ↦ by
    by_cases hxr : x ∈ ball p r
    · have hxρ : x ∈ closedBall p ρ := by by_contra h; exact hx ⟨hxr, h⟩
      have hev : (F₁ : E → E) =ᶠ[𝓝 x] S :=
        eventually_of_mem (isOpen_ball.mem_nhds (closedBall_subset_ball hρ_lt_lam' hxρ)) fun y hy ↦
          hF₁_eq_S y (ball_subset_closedBall hy)
      rw [hev.fderiv_eq]; exact hdet_S x
    · have hx2 : x ∉ closedBall p r_lin := fun h ↦ hxr (closedBall_subset_ball hr_lin_lt_r h)
      have hev : (F₁ : E → E) =ᶠ[𝓝 x] F :=
        eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx2) fun y hy ↦
          hF₁_eq_F y fun hb ↦ hy (ball_subset_closedBall hb)
      rw [hev.fderiv_eq]; exact hF_det x
  have hS_cle : ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A := hF_inv p hp
  let hS_homeo : E ≃ₜ E := (hS_cle.choose.toHomeomorph).trans (Homeomorph.addLeft (F p - A p))
  have hS_coe : (hS_homeo : E → E) = S := by
    funext x
    change (F p - A p) + hS_cle.choose x = F p + A (x - p)
    rw [show hS_cle.choose x = A x from congrArg (fun T : E →L[ℝ] E ↦ T x) hS_cle.choose_spec]
    rw [map_sub]; abel
  have hS_mp : MeasurePreserving S volume volume := by
    have hS_diff : Differentiable ℝ (hS_homeo : E → E) := by
      rw [hS_coe]
      exact ((contDiff_const (n := ∞)).add
        (A.contDiff.comp (contDiff_id.sub contDiff_const))).differentiable (by simp)
    have hS_det1 : ∀ x, LinearMap.det (fderiv ℝ (hS_homeo : E → E) x : E →ₗ[ℝ] E) = 1 := by
      rw [hS_coe]; exact hdet_S
    rw [← hS_coe]
    exact measurePreserving_of_contDiff_det_eq_one hS_homeo hS_diff hS_det1
  have hF_mp : MeasurePreserving F volume volume :=
    measurePreserving_of_contDiff_det_eq_one F.toHomeomorph (hF_cd.differentiable (by simp)) hF_det
  have hF₁_vol : volume (F₁ '' Ω_ann) = volume Ω_ann := by
    have him_ball : F₁ '' ball p r = F '' ball p r := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hx_lin : x ∈ ball p r_lin
        · have hxU : x ∈ U := hcb_lin_U (ball_subset_closedBall hx_lin)
          have h1 : F₁ x ∈ F '' ball p r_lin := by
            by_contra hnot
            have hyU : F₁ x ∈ F '' U := by
              change F₁_toFun x ∈ F '' U
              dsimp [F₁_toFun]; split_ifs
              rw [← hH₁_img]; exact ⟨x, hxU, rfl⟩
            obtain ⟨z, hzU, hz_eq⟩ := hyU
            have hz_nball : z ∉ ball p r_lin := fun h ↦ hnot ⟨z, h, hz_eq⟩
            have hFz : F₁ z = F z := hF₁_eq_F z hz_nball
            exact hz_nball (F₁.injective (hz_eq.symm.trans hFz.symm) ▸ hx_lin)
          exact image_mono (ball_subset_ball hr_lin_lt_r.le) h1
        · rw [hF₁_eq_F x hx_lin]; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        by_cases hx_lin : x ∈ ball p r_lin
        · refine ⟨F₁.symm (F x), ?_, F₁.apply_symm_apply (F x)⟩
          by_contra hnot
          have h2 : F₁.symm (F x) ∉ ball p r_lin := fun h ↦
            hnot (ball_subset_ball hr_lin_lt_r.le h)
          have h3 := hF₁_eq_F (F₁.symm (F x)) h2
          rw [F₁.apply_symm_apply] at h3
          exact hnot (F.injective h3 ▸ ball_subset_ball hr_lin_lt_r.le hx_lin)
        · exact ⟨x, hx, hF₁_eq_F x hx_lin⟩
    have him_cb : F₁ '' closedBall p ρ = S '' closedBall p ρ :=
      image_congr fun x hx ↦ hF₁_eq_S x (closedBall_subset_closedBall hρ_lt_lam'.le hx)
    have hsub : closedBall p ρ ⊆ ball p r := closedBall_subset_ball hρ_lt_r
    rw [show Ω_ann = ball p r \ closedBall p ρ from rfl,
      image_sdiff (f := (F₁ : E → E)) F₁.injective, him_ball, him_cb]
    have hvol_ball : volume (F '' ball p r) = volume (ball p r) := by
      change volume (F.toHomeomorph '' ball p r) = volume (ball p r)
      rw [F.toHomeomorph.image_eq_preimage_symm]
      exact (hF_mp.symm F.toHomeomorph.toMeasurableEquiv).measure_preimage
        measurableSet_ball.nullMeasurableSet
    have hvol_cb : volume (S '' closedBall p ρ) = volume (closedBall p ρ) := by
      have hS_mp' : MeasurePreserving hS_homeo volume volume := hS_coe.symm ▸ hS_mp
      rw [← hS_coe, hS_homeo.image_eq_preimage_symm]
      exact (hS_mp'.symm hS_homeo.toMeasurableEquiv).measure_preimage
        isClosed_closedBall.measurableSet.nullMeasurableSet
    have hfin_cb : volume (closedBall p ρ) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hsub_img : S '' closedBall p ρ ⊆ F '' ball p r := by
      rw [← him_cb, ← him_ball]; exact image_mono hsub
    have hmeas_cb : NullMeasurableSet (S '' closedBall p ρ) volume := by
      rw [← hS_coe, hS_homeo.image_eq_preimage_symm]
      exact (isClosed_closedBall.measurableSet.preimage
        hS_homeo.symm.continuous.measurable).nullMeasurableSet
    rw [measure_sdiff hsub_img hmeas_cb (hvol_cb ▸ hfin_cb), hvol_ball, hvol_cb,
      measure_sdiff hsub isClosed_closedBall.measurableSet.nullMeasurableSet hfin_cb]
  obtain ⟨K_dm, hK_dm_Ω, hK_dm_cpt, F_flat, hF_flat_eq, hF_flat_det⟩ :=
    exists_diffeomorph_det_eq_one_of_volume_image_eq hΩ_open hΩ_bdd hΩ_pc.isConnected.isPreconnected
      F₁ hF₁_det_pos hF₁_one_in hF₁_one_out hF₁_vol
  refine ⟨r, ⟨hr_pos, hr_lt_δ₀⟩, ρ, ⟨hρ_pos, hρ_lt_r⟩, hr_U, hratio,
    closedBall p r_lin ∪ K_dm, union_subset (closedBall_subset_ball hr_lin_lt_r)
      (hK_dm_Ω.trans sdiff_subset), (isCompact_closedBall p r_lin).union hK_dm_cpt, F_flat,
    fun x hx ↦ ?_, fun x hx ↦ ?_, hF_flat_det⟩
  · simp only [mem_union, not_or] at hx
    rw [hF_flat_eq x hx.2, hF₁_eq_F x fun hb ↦ hx.1 (ball_subset_closedBall hb)]
  · have hx_nK : x ∉ K_dm := fun h ↦ (hK_dm_Ω h).2 hx
    rw [hF_flat_eq x hx_nK, hF₁_eq_S x (closedBall_subset_closedBall hρ_lt_lam'.le hx)]

end LinearizeUnitDet

/-! ### 3. Equal-Volume Coordinate Cube Packing -/

section CubePacking

private lemma exists_cube_packing_same_size {n : ℕ} (hn : 2 ≤ n)
    (p : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
    (S : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hS_mp : MeasurePreserving S volume volume) :
    ∃ (M : ℕ) (_hM : 0 < M) (s δ_pad : ℝ), 0 < s ∧ 0 < δ_pad ∧
      ∃ (q_lo k_lo : Fin M → (Fin n → ℝ)),
        let Q := fun j ↦ box (q_lo j) (fun i ↦ q_lo j i + s)
        let Q_plus := fun j ↦
          interior (box (fun i ↦ q_lo j i - δ_pad) (fun i ↦ q_lo j i + s + δ_pad))
        let K_plus := fun j ↦
          interior (box (fun i ↦ k_lo j i - δ_pad) (fun i ↦ k_lo j i + s + δ_pad))
        Pairwise (Disjoint on Q_plus) ∧ Pairwise (Disjoint on K_plus) ∧
        (∀ j, Q_plus j ⊆ ball p ρ) ∧ (∀ j, K_plus j ⊆ S '' ball p ρ) ∧
        (3 / 4 : ℝ≥0∞) * volume (ball p ρ) < ∑ j : Fin M, volume (Q j) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let Ω₁ : Set E := ball p ρ
  let Ω₂ : Set E := S '' ball p ρ
  have hΩ₁_open : IsOpen Ω₁ := isOpen_ball
  have hΩ₂_open : IsOpen Ω₂ := S.isOpenMap _ isOpen_ball
  have hvol_pos : 0 < volume Ω₁ := measure_ball_pos volume p hρ
  have hvol_lt_top : volume Ω₁ < ⊤ := measure_ball_lt_top
  have hvol_eq : volume Ω₂ = volume Ω₁ := by
    change volume (S '' ball p ρ) = volume (ball p ρ)
    rw [S.image_eq_preimage_symm]
    exact (hS_mp.symm S.toMeasurableEquiv).measure_preimage measurableSet_ball.nullMeasurableSet
  have heps_ne : ((1 / 8 : ℝ≥0∞) * volume Ω₁) ≠ 0 :=
    (ENNReal.mul_pos (by norm_num) hvol_pos.ne').ne'
  obtain ⟨C₁, hC₁_sub, hC₁_cpt, hC₁_diff⟩ :=
    hΩ₁_open.measurableSet.exists_isCompact_sdiff_lt hvol_lt_top.ne heps_ne
  obtain ⟨C₂, hC₂_sub, hC₂_cpt, hC₂_diff⟩ :=
    hΩ₂_open.measurableSet.exists_isCompact_sdiff_lt (hvol_eq ▸ hvol_lt_top).ne heps_ne
  have hvol_C₁ : (7 / 8 : ℝ≥0∞) * volume Ω₁ < volume C₁ := by
    have h1 := measure_sdiff hC₁_sub hC₁_cpt.isClosed.nullMeasurableSet
      (ne_top_of_le_ne_top hvol_lt_top.ne (measure_mono hC₁_sub))
    rw [h1] at hC₁_diff
    have hsum : (7 / 8 : ℝ≥0∞) * volume Ω₁ + (1 / 8 : ℝ≥0∞) * volume Ω₁ = volume Ω₁ := by
      rw [← add_mul, ← ENNReal.add_div, show (7 + 1 : ℝ≥0∞) = 8 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num), one_mul]
    by_contra hle; push Not at hle
    have h2 : volume Ω₁ < (7 / 8 : ℝ≥0∞) * volume Ω₁ + (1 / 8 : ℝ≥0∞) * volume Ω₁ := by
      calc volume Ω₁ < volume C₁ + (1 / 8 : ℝ≥0∞) * volume Ω₁ := by
              have h3 := ENNReal.add_lt_add_left
                (ne_top_of_le_ne_top hvol_lt_top.ne (measure_mono hC₁_sub)) hC₁_diff
              rwa [add_comm (volume C₁), tsub_add_cancel_of_le (measure_mono hC₁_sub)] at h3
        _ ≤ (7 / 8 : ℝ≥0∞) * volume Ω₁ + (1 / 8 : ℝ≥0∞) * volume Ω₁ := add_le_add_left hle _
    exact (hsum ▸ h2).false
  have hvol_C₂ : (7 / 8 : ℝ≥0∞) * volume Ω₁ < volume C₂ := by
    have hvol₂_lt : volume Ω₂ ≠ ⊤ := hvol_eq ▸ hvol_lt_top.ne
    have h1 := measure_sdiff hC₂_sub hC₂_cpt.isClosed.nullMeasurableSet
      (ne_top_of_le_ne_top hvol₂_lt (measure_mono hC₂_sub))
    rw [h1, hvol_eq] at hC₂_diff
    have hsum : (7 / 8 : ℝ≥0∞) * volume Ω₁ + (1 / 8 : ℝ≥0∞) * volume Ω₁ = volume Ω₁ := by
      rw [← add_mul, ← ENNReal.add_div, show (7 + 1 : ℝ≥0∞) = 8 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num), one_mul]
    by_contra hle; push Not at hle
    have h2 : volume Ω₁ < (7 / 8 : ℝ≥0∞) * volume Ω₁ + (1 / 8 : ℝ≥0∞) * volume Ω₁ := by
      calc volume Ω₁ < volume C₂ + (1 / 8 : ℝ≥0∞) * volume Ω₁ := by
              have h3 := ENNReal.add_lt_add_left
                (ne_top_of_le_ne_top hvol₂_lt (measure_mono hC₂_sub)) hC₂_diff
              have hle_sub : volume C₂ ≤ volume Ω₁ := hvol_eq ▸ measure_mono hC₂_sub
              rwa [add_comm (volume C₂), tsub_add_cancel_of_le hle_sub] at h3
        _ ≤ (7 / 8 : ℝ≥0∞) * volume Ω₁ + (1 / 8 : ℝ≥0∞) * volume Ω₁ := add_le_add_left hle _
    exact (hsum ▸ h2).false
  obtain ⟨d₁, hd₁_pos, hd₁_sub⟩ := hC₁_cpt.exists_thickening_subset_open hΩ₁_open hC₁_sub
  obtain ⟨d₂, hd₂_pos, hd₂_sub⟩ := hC₂_cpt.exists_thickening_subset_open hΩ₂_open hC₂_sub
  let d : ℝ := min d₁ d₂
  have hd_pos : 0 < d := lt_min hd₁_pos hd₂_pos
  let h : ℝ := d / (2 * (Real.sqrt n + 1))
  have hh_pos : 0 < h := by positivity
  have hh_diam : h * Real.sqrt n < d / 2 := by
    dsimp [h]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_nonneg n]
  let η : ℝ := 1 / (32 * (n : ℝ))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < 1 / 4 := by
    dsimp [η]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let s : ℝ := (1 - 2 * η) * h
  let δ_pad : ℝ := (η / 2) * h
  have hs_pos : 0 < s := mul_pos (by linarith) hh_pos
  have hδ_pad_pos : 0 < δ_pad := mul_pos (half_pos hη_pos) hh_pos
  have hbern : (15 / 16 : ℝ) ≤ (1 - 2 * η) ^ n := by
    have hb := one_sub_mul_le_pow (t := 2 * η) (by positivity) (by linarith) n
    have hne : (n : ℝ) * (2 * η) = 1 / 16 := by dsimp [η]; field_simp [hn_pos.ne']; ring
    linarith
  let G : (Fin n → ℤ) → Set E := fun k ↦ box (fun i ↦ k i * h) (fun i ↦ (k i + 1) * h)
  have hG_vol : ∀ k, volume (G k) = ENNReal.ofReal (h ^ n) := fun k ↦ by
    dsimp [G]; rw [volume_box]
    have hsub : ∀ i : Fin n, ENNReal.ofReal (((k i : ℝ) + 1) * h - (k i : ℝ) * h) =
        ENNReal.ofReal h := fun i ↦ by congr 1; ring
    simp_rw [hsub, Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow hh_pos.le]
  have hG_diam : ∀ k, ∀ x ∈ G k, ∀ z ∈ G k, dist x z < d := fun k x hx z hz ↦ by
    have hcoord : ∀ i : Fin n, dist (x i) (z i) ≤ h := fun i ↦ by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(hx i).1, (hz i).2], by linarith [(hx i).2, (hz i).1]⟩
    rw [EuclideanSpace.dist_eq]
    calc Real.sqrt (∑ i : Fin n, dist (x i) (z i) ^ 2)
        ≤ Real.sqrt (∑ _i : Fin n, h ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          exact sq_le_sq' (by linarith [dist_nonneg (x := x i) (y := z i), hcoord i]) (hcoord i)
      _ = Real.sqrt (n * h ^ 2) := by simp
      _ = h * Real.sqrt n := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hh_pos.le, mul_comm]
      _ < d / 2 := hh_diam
      _ < d := half_lt_self hd_pos
  obtain ⟨R, hR⟩ := (hC₁_cpt.union hC₂_cpt).isBounded.subset_closedBall (0 : E)
  let R' : ℝ := max R 1
  let N : ℤ := Int.ceil (R' / h) + 2
  let allGrid : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-N) N
  let F₁ : Finset (Fin n → ℤ) := allGrid.filter fun k ↦ (C₁ ∩ G k).Nonempty
  let F₂ : Finset (Fin n → ℤ) := allGrid.filter fun k ↦ (C₂ ∩ G k).Nonempty
  have hcov : ∀ {C : Set E}, C ⊆ C₁ ∪ C₂ → ∀ x ∈ C, ∃ k ∈ allGrid, x ∈ G k :=
    fun hC x hx ↦ by
      let k : Fin n → ℤ := fun i ↦ ⌊x i / h⌋
      have hnorm : ‖x‖ ≤ R' :=
        (mem_closedBall_zero_iff.mp (hR (hC hx))).trans (le_max_left R 1)
      have hhk : ∀ i : Fin n, k i ∈ Finset.Icc (-N) N := fun i ↦ by
        rw [Finset.mem_Icc]
        have hxi : |x i| ≤ R' :=
          (PiLp.norm_apply_le x i).trans (by simpa [Real.norm_eq_abs] using hnorm)
        have hdiv : |x i / h| ≤ R' / h := by
          rw [abs_div, abs_of_pos hh_pos]; exact div_le_div_of_nonneg_right hxi hh_pos.le
        have hle_ceil : R' / h ≤ Int.ceil (R' / h) := Int.le_ceil _
        have hfl1 : (k i : ℝ) ≤ x i / h := Int.floor_le _
        have hfl2 : x i / h - 1 < (k i : ℝ) := Int.sub_one_lt_floor _
        have hN : (N : ℝ) = (Int.ceil (R' / h) : ℝ) + 2 := by push_cast [N]; rfl
        have hk1 : (-(N : ℝ)) < k i := by
          have : -(R' / h) ≤ x i / h := (abs_le.mp hdiv).1
          linarith
        have hk2 : (k i : ℝ) ≤ N := by
          have : x i / h ≤ R' / h := (abs_le.mp hdiv).2
          linarith
        exact ⟨by exact_mod_cast hk1.le, by exact_mod_cast hk2⟩
      refine ⟨k, Fintype.mem_piFinset.mpr hhk, fun i ↦ ?_⟩
      have hfl1 : (k i : ℝ) ≤ x i / h := Int.floor_le _
      have hfl2 : x i / h < (k i : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨(le_div_iff₀ hh_pos).mp hfl1, ((div_lt_iff₀ hh_pos).mp hfl2).le⟩
  have hC₁_cov : C₁ ⊆ ⋃ k ∈ F₁, G k := fun x hx ↦ by
    obtain ⟨k, hk_all, hk_G⟩ := hcov subset_union_left x hx
    exact mem_biUnion (Finset.mem_filter.mpr ⟨hk_all, ⟨x, hx, hk_G⟩⟩) hk_G
  have hC₂_cov : C₂ ⊆ ⋃ k ∈ F₂, G k := fun x hx ↦ by
    obtain ⟨k, hk_all, hk_G⟩ := hcov subset_union_right x hx
    exact mem_biUnion (Finset.mem_filter.mpr ⟨hk_all, ⟨x, hx, hk_G⟩⟩) hk_G
  have hF₁_sub : ∀ k ∈ F₁, G k ⊆ Ω₁ := fun k hk x hx ↦ by
    obtain ⟨z, hzC, hzG⟩ := (Finset.mem_filter.mp hk).2
    exact hd₁_sub (mem_thickening_iff.mpr
      ⟨z, hzC, (hG_diam k x hx z hzG).trans_le (min_le_left _ _)⟩)
  have hF₂_sub : ∀ k ∈ F₂, G k ⊆ Ω₂ := fun k hk x hx ↦ by
    obtain ⟨z, hzC, hzG⟩ := (Finset.mem_filter.mp hk).2
    exact hd₂_sub (mem_thickening_iff.mpr
      ⟨z, hzC, (hG_diam k x hx z hzG).trans_le (min_le_right _ _)⟩)
  have hF₁_vol :
      (7 / 8 : ℝ≥0∞) * volume Ω₁ < (F₁.card : ℝ≥0∞) * ENNReal.ofReal (h ^ n) := by
    calc (7 / 8 : ℝ≥0∞) * volume Ω₁ < volume C₁ := hvol_C₁
      _ ≤ volume (⋃ k ∈ F₁, G k) := measure_mono hC₁_cov
      _ ≤ ∑ k ∈ F₁, volume (G k) := measure_biUnion_finset_le _ _
      _ = (F₁.card : ℝ≥0∞) * ENNReal.ofReal (h ^ n) := by simp [hG_vol]
  have hF₂_vol :
      (7 / 8 : ℝ≥0∞) * volume Ω₁ < (F₂.card : ℝ≥0∞) * ENNReal.ofReal (h ^ n) := by
    calc (7 / 8 : ℝ≥0∞) * volume Ω₁ < volume C₂ := hvol_C₂
      _ ≤ volume (⋃ k ∈ F₂, G k) := measure_mono hC₂_cov
      _ ≤ ∑ k ∈ F₂, volume (G k) := measure_biUnion_finset_le _ _
      _ = (F₂.card : ℝ≥0∞) * ENNReal.ofReal (h ^ n) := by simp [hG_vol]
  let M : ℕ := min F₁.card F₂.card
  have hM_vol : (7 / 8 : ℝ≥0∞) * volume Ω₁ < (M : ℝ≥0∞) * ENNReal.ofReal (h ^ n) := by
    rcases le_total F₁.card F₂.card with h12 | h21
    · simpa [M, min_eq_left h12] using hF₁_vol
    · simpa [M, min_eq_right h21] using hF₂_vol
  have hM_pos : 0 < M := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0
    rw [h0, Nat.cast_zero, zero_mul] at hM_vol
    exact ((ENNReal.mul_pos (by norm_num) hvol_pos.ne').trans hM_vol).false
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ :=
    Finset.exists_subset_card_eq (min_le_left F₁.card F₂.card : M ≤ F₁.card)
  obtain ⟨S₂, hS₂_sub, hS₂_card⟩ :=
    Finset.exists_subset_card_eq (min_le_right F₁.card F₂.card : M ≤ F₂.card)
  let e₁ : Fin M ≃ S₁ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₁_card])).symm
  let e₂ : Fin M ≃ S₂ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₂_card])).symm
  let idx₁ : Fin M → (Fin n → ℤ) := fun j ↦ (e₁ j).1
  let idx₂ : Fin M → (Fin n → ℤ) := fun j ↦ (e₂ j).1
  have hidx₁_inj : Injective idx₁ := fun a b hab ↦ e₁.injective (Subtype.ext hab)
  have hidx₂_inj : Injective idx₂ := fun a b hab ↦ e₂.injective (Subtype.ext hab)
  let q_lo : Fin M → (Fin n → ℝ) := fun j i ↦ ((idx₁ j i : ℝ) + η) * h
  let k_lo : Fin M → (Fin n → ℝ) := fun j i ↦ ((idx₂ j i : ℝ) + η) * h
  have hdisj_grid : ∀ {u₁ u₂ : Fin n → ℤ}, u₁ ≠ u₂ →
      Disjoint
        (interior (box (fun i ↦ (u₁ i + η / 2) * h) (fun i ↦ (u₁ i + 1 - η / 2) * h)))
        (interior (box (fun i ↦ (u₂ i + η / 2) * h) (fun i ↦ (u₂ i + 1 - η / 2) * h))) := by
    intro u₁ u₂ hu
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    rw [disjoint_left]; intro x hx₁ hx₂
    rw [mem_interior_box] at hx₁ hx₂
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hle : (u₁ i : ℝ) + 1 ≤ u₂ i := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have h1 : x i < ((u₁ i : ℝ) + 1 - η / 2) * h := (hx₁ i).2
      have h2 : ((u₂ i : ℝ) + η / 2) * h < x i := (hx₂ i).1
      nlinarith [hh_pos, hη_pos]
    · have hle : (u₂ i : ℝ) + 1 ≤ u₁ i := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have h1 : x i < ((u₂ i : ℝ) + 1 - η / 2) * h := (hx₂ i).2
      have h2 : ((u₁ i : ℝ) + η / 2) * h < x i := (hx₁ i).1
      nlinarith [hh_pos, hη_pos]
  have hplus_sub_G : ∀ u : Fin n → ℤ,
      interior (box (fun i ↦ (u i + η / 2) * h) (fun i ↦ (u i + 1 - η / 2) * h)) ⊆ G u :=
    fun u x hx i ↦ by
      have hxi := mem_interior_box.mp hx i
      exact ⟨by nlinarith [hxi.1, hη_pos, hh_pos], by nlinarith [hxi.2, hη_pos, hh_pos]⟩
  refine ⟨M, hM_pos, s, δ_pad, hs_pos, hδ_pad_pos, q_lo, k_lo, ?_, ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ hj
    have heq : ∀ j, interior (box (fun i ↦ q_lo j i - δ_pad) (fun i ↦ q_lo j i + s + δ_pad)) =
        interior (box (fun i ↦ (idx₁ j i + η / 2) * h)
          (fun i ↦ (idx₁ j i + 1 - η / 2) * h)) :=
      fun j ↦ by congr 2 <;> ext i <;> dsimp [q_lo, s, δ_pad] <;> ring
    dsimp only [onFun]
    rw [heq j₁, heq j₂]; exact hdisj_grid (fun h ↦ hj (hidx₁_inj h))
  · intro j₁ j₂ hj
    have heq : ∀ j, interior (box (fun i ↦ k_lo j i - δ_pad) (fun i ↦ k_lo j i + s + δ_pad)) =
        interior (box (fun i ↦ (idx₂ j i + η / 2) * h)
          (fun i ↦ (idx₂ j i + 1 - η / 2) * h)) :=
      fun j ↦ by congr 2 <;> ext i <;> dsimp [k_lo, s, δ_pad] <;> ring
    dsimp only [onFun]
    rw [heq j₁, heq j₂]; exact hdisj_grid (fun h ↦ hj (hidx₂_inj h))
  · intro j
    have heq : interior (box (fun i ↦ q_lo j i - δ_pad) (fun i ↦ q_lo j i + s + δ_pad)) =
        interior (box (fun i ↦ (idx₁ j i + η / 2) * h)
          (fun i ↦ (idx₁ j i + 1 - η / 2) * h)) := by
      congr 2 <;> ext i <;> dsimp [q_lo, s, δ_pad] <;> ring
    dsimp only; rw [heq]; exact (hplus_sub_G (idx₁ j)).trans (hF₁_sub _ (hS₁_sub (e₁ j).2))
  · intro j
    have heq : interior (box (fun i ↦ k_lo j i - δ_pad) (fun i ↦ k_lo j i + s + δ_pad)) =
        interior (box (fun i ↦ (idx₂ j i + η / 2) * h)
          (fun i ↦ (idx₂ j i + 1 - η / 2) * h)) := by
      congr 2 <;> ext i <;> dsimp [k_lo, s, δ_pad] <;> ring
    dsimp only; rw [heq]; exact (hplus_sub_G (idx₂ j)).trans (hF₂_sub _ (hS₂_sub (e₂ j).2))
  · have hQ_vol : ∀ j : Fin M,
        volume (box (q_lo j) (fun i ↦ q_lo j i + s)) =
          ENNReal.ofReal ((1 - 2 * η) ^ n) * ENNReal.ofReal (h ^ n) := fun j ↦ by
      rw [volume_box]
      have hterm : ∀ i : Fin n,
          ENNReal.ofReal ((q_lo j i + s) - q_lo j i) = ENNReal.ofReal s :=
        fun _ ↦ by congr 1; ring
      simp_rw [hterm, Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow hs_pos.le]
      rw [show s = (1 - 2 * η) * h from rfl, mul_pow,
        ENNReal.ofReal_mul (pow_nonneg (by linarith) n)]
    simp_rw [hQ_vol, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [mul_left_comm]
    have h1 : (3 / 4 : ℝ≥0∞) * volume Ω₁ <
        ENNReal.ofReal (15 / 16) * ((7 / 8 : ℝ≥0∞) * volume Ω₁) := by
      rw [← mul_assoc]
      refine ENNReal.mul_lt_mul_left hvol_pos.ne' hvol_lt_top.ne ?_
      rw [show (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
        show (7 / 8 : ℝ≥0∞) = ENNReal.ofReal (7 / 8) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num
    have h2 : ENNReal.ofReal (15 / 16) * ((7 / 8 : ℝ≥0∞) * volume Ω₁) ≤
        ENNReal.ofReal ((1 - 2 * η) ^ n) * ((M : ℝ≥0∞) * ENNReal.ofReal (h ^ n)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hbern) hM_vol.le
    exact h1.trans_le h2

end CubePacking

/-! ### 4. Main Local Flattening Lemma -/

section Flatten

/-- **Local flattening of a volume-preserving diffeomorphism on disjoint subcubes**:
for `2 ≤ n`, an open set `U ⊆ EuclideanSpace ℝ (Fin n)`, a `C^∞` diffeomorphism `F` with
`det DF ≡ 1`, `p ∈ U`, and `δ₀ > 0`, there exist `r ∈ (0, δ₀)` with `closedBall p r ⊆ U`,
a finite family of `M > 0` pairwise disjoint closed coordinate boxes `Q_j = box (q_lo j) (q_hi j)`
inside `ball p r`, and a `C^∞` diffeomorphism `G` of `EuclideanSpace ℝ (Fin n)` such that:
- `G = F` outside a compact subset `K_G ⊆ ball p r`,
- `∀ x, LinearMap.det (fderiv ℝ G x : E →ₗ[ℝ] E) = 1` (`MeasurePreserving G volume volume`),
- `∑ j : Fin M, volume (Q_j) > (1 / 2) * volume (closedBall p r)`, and
- on each box `Q_j`, `G` is a pure translation `x ↦ x + c_j`. -/
theorem exists_diffeomorph_flatten_on_subcubes {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (F : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n))
    (hF_det : ∀ x, LinearMap.det (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ U) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ r ∈ Set.Ioo 0 δ₀, closedBall p r ⊆ U ∧
      ∃ K_G ⊆ ball p r, IsCompact K_G ∧
        ∃ (M : ℕ) (_ : 0 < M) (q_lo q_hi : Fin M → (Fin n → ℝ))
          (c : Fin M → EuclideanSpace ℝ (Fin n)),
          (∀ j i, q_lo j i < q_hi j i) ∧
          (∀ j, box (q_lo j) (q_hi j) ⊆ ball p r) ∧
          Pairwise (Disjoint on fun j ↦ box (q_lo j) (q_hi j)) ∧
          (1 / 2 : ℝ≥0∞) * volume (closedBall p r) <
            ∑ j : Fin M, volume (box (q_lo j) (q_hi j)) ∧
          ∃ G : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
            𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
            (∀ x ∉ K_G, G x = F x) ∧
            (∀ x, LinearMap.det (fderiv ℝ G x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1) ∧
            (∀ j, ∀ x ∈ box (q_lo j) (q_hi j), G x = x + c j) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨r, hr_Ioo, ρ, hρ_Ioo, hr_U, hratio, K_flat, hK_flat_sub, hK_flat_cpt,
    F_flat, hF_flat_out, hF_flat_in, hF_flat_det⟩ :=
    exists_linearization_diffeomorph_det_eq_one hn hU F hF_det hp hδ₀
  let A_clm : E →L[ℝ] E := fderiv ℝ F p
  obtain ⟨A, hA_eq⟩ := fderiv_diffeomorph_isInvertible F p
  have hA_det : LinearMap.det (A : E →ₗ[ℝ] E) = 1 := by
    have : (A : E →ₗ[ℝ] E) = (A_clm : E →ₗ[ℝ] E) := congrArg ContinuousLinearMap.toLinearMap hA_eq
    rw [this]; exact hF_det p
  let S_diffeo : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    (Diffeomorph.smulAdd ∞ (1 : ℝ) (-p) one_ne_zero).trans
      ((A.toContDiffDiffeomorph ∞).trans
        (Diffeomorph.smulAdd ∞ (1 : ℝ) (F p) one_ne_zero))
  have hS_apply : ∀ x : E, S_diffeo x = F p + A (x - p) := fun x ↦ by
    simp only [S_diffeo, Diffeomorph.coe_trans, comp_apply, Diffeomorph.smulAdd_apply,
      one_smul, ContinuousLinearEquiv.coe_toContDiffDiffeomorph]
    rw [show x + -p = x - p from sub_eq_add_neg x p, add_comm (A (x - p)) (F p)]
  have hS_det : ∀ x : E, LinearMap.det (fderiv ℝ S_diffeo x : E →ₗ[ℝ] E) = 1 := fun x ↦ by
    have hfd : fderiv ℝ S_diffeo x = (A : E →L[ℝ] E) := by
      have heq : (S_diffeo : E → E) = fun y ↦ F p + A (y - p) := funext hS_apply
      rw [heq]
      exact ((((A : E →L[ℝ] E).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const p)).const_add (F p)).congr_fderiv (by simp)).fderiv
    rw [hfd]; exact hA_det
  have hS_mp : MeasurePreserving S_diffeo volume volume :=
    measurePreserving_of_contDiff_det_eq_one S_diffeo.toHomeomorph
      ((contMDiff_iff_contDiff.mp S_diffeo.contMDiff).differentiable (by simp)) hS_det
  obtain ⟨M, hM_pos, s, δ_pad, hs_pos, hδ_pad_pos, q_lo, k_lo, hQ_plus_disj, hK_plus_disj,
    hQ_plus_sub, hK_plus_sub, hvol_pack⟩ :=
    exists_cube_packing_same_size hn p hρ_Ioo.1 S_diffeo.toHomeomorph hS_mp
  let q_hi : Fin M → (Fin n → ℝ) := fun j i ↦ q_lo j i + s
  let k_hi : Fin M → (Fin n → ℝ) := fun j i ↦ k_lo j i + s
  let Q : Fin M → Set E := fun j ↦ box (q_lo j) (q_hi j)
  let Q_mid : Fin M → Set E := fun j ↦
    box (fun i ↦ q_lo j i - δ_pad / 2) (fun i ↦ q_hi j i + δ_pad / 2)
  let Q_plus : Fin M → Set E := fun j ↦
    interior (box (fun i ↦ q_lo j i - δ_pad) (fun i ↦ q_hi j i + δ_pad))
  let K : Fin M → Set E := fun j ↦ box (k_lo j) (k_hi j)
  let K_mid : Fin M → Set E := fun j ↦
    box (fun i ↦ k_lo j i - δ_pad / 2) (fun i ↦ k_hi j i + δ_pad / 2)
  let K_plus : Fin M → Set E := fun j ↦
    interior (box (fun i ↦ k_lo j i - δ_pad) (fun i ↦ k_hi j i + δ_pad))
  let c₀ : Fin M → E := fun j ↦ WithLp.toLp 2 (fun i ↦ q_lo j i + s / 2)
  let d₀ : Fin M → E := fun j ↦ WithLp.toLp 2 (fun i ↦ k_lo j i + s / 2)
  let trans : Fin M → E := fun j ↦ d₀ j - c₀ j
  have hQ_sub_mid : ∀ j, Q j ⊆ interior (Q_mid j) := fun j x hx ↦
    mem_interior_box.mpr fun i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hQ_mid_sub_plus : ∀ j, Q_mid j ⊆ Q_plus j := fun j x hx ↦
    mem_interior_box.mpr fun i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hK_sub_mid : ∀ j, K j ⊆ interior (K_mid j) := fun j x hx ↦
    mem_interior_box.mpr fun i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hK_mid_sub_plus : ∀ j, K_mid j ⊆ K_plus j := fun j x hx ↦
    mem_interior_box.mpr fun i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hc₀_mem_Q : ∀ j, c₀ j ∈ Q j := fun j i ↦
    ⟨by dsimp [c₀]; linarith, by dsimp [c₀, q_hi]; linarith⟩
  have hd₀_mem_K : ∀ j, d₀ j ∈ K j := fun j i ↦
    ⟨by dsimp [d₀]; linarith, by dsimp [d₀, k_hi]; linarith⟩
  have hc₀_inj : Injective c₀ := fun j₁ j₂ h ↦ by
    by_contra hne
    exact (hQ_plus_disj hne).notMem_of_mem_left
      (hQ_mid_sub_plus j₁ (interior_subset (hQ_sub_mid j₁ (hc₀_mem_Q j₁))))
      (h ▸ hQ_mid_sub_plus j₂ (interior_subset (hQ_sub_mid j₂ (hc₀_mem_Q j₂))))
  have hd₀_inj : Injective d₀ := fun j₁ j₂ h ↦ by
    by_contra hne
    exact (hK_plus_disj hne).notMem_of_mem_left
      (hK_mid_sub_plus j₁ (interior_subset (hK_sub_mid j₁ (hd₀_mem_K j₁))))
      (h ▸ hK_mid_sub_plus j₂ (interior_subset (hK_sub_mid j₂ (hd₀_mem_K j₂))))
  have hS_inj : Injective S_diffeo := S_diffeo.injective
  let Sc₀ : Fin M → E := fun j ↦ S_diffeo (c₀ j)
  have hSc₀_inj : Injective Sc₀ := hS_inj.comp hc₀_inj
  have hSc₀_mem : Set.range Sc₀ ⊆ S_diffeo '' ball p ρ := by
    rintro _ ⟨j, rfl⟩
    exact ⟨c₀ j, hQ_plus_sub j (hQ_mid_sub_plus j (interior_subset
      (hQ_sub_mid j (hc₀_mem_Q j)))), rfl⟩
  have hd₀_mem : Set.range d₀ ⊆ S_diffeo '' ball p ρ := by
    rintro _ ⟨j, rfl⟩
    exact hK_plus_sub j (hK_mid_sub_plus j (interior_subset (hK_sub_mid j (hd₀_mem_K j))))
  have hS_open : IsOpen (S_diffeo '' ball p ρ) := S_diffeo.toHomeomorph.isOpenMap _ isOpen_ball
  have hS_conn : IsPreconnected (S_diffeo '' ball p ρ) :=
    (convex_ball p ρ).isPreconnected.image _ S_diffeo.continuous.continuousOn
  obtain ⟨ε_rearr, hε_rearr, K_rearr, hK_rearr_cpt, hK_rearr_sub,
      H_rearr, hH_rearr_out, hH_rearr_in⟩ :=
    exists_diffeomorph_rearrange_points hn hS_open hS_conn Sc₀ d₀ hSc₀_inj hd₀_inj
      hSc₀_mem hd₀_mem
  let r_gl : ℝ := min (min (δ_pad / 2) (ε_rearr / (‖(A : E →L[ℝ] E)‖ + 1))) 1
  have hr_gl_pos : 0 < r_gl := by positivity
  let θ_gl : ℝ := min (1 / 2) (1 / (2 * (‖(A.symm : E →L[ℝ] E)‖ + 1)))
  have hθ_gl : θ_gl ∈ Ioo 0 1 := ⟨by positivity, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hA_norm_lt : ‖((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm.trans
      A.symm : E →L[ℝ] E)‖ < θ_gl⁻¹ := by
    have h1 : ‖(A.symm : E →L[ℝ] E)‖ < 2 * (‖(A.symm : E →L[ℝ] E)‖ + 1) := by
      linarith [norm_nonneg (A.symm : E →L[ℝ] E)]
    have h2 : 2 * (‖(A.symm : E →L[ℝ] E)‖ + 1) ≤ θ_gl⁻¹ := by
      rw [← one_div, le_one_div (by positivity) hθ_gl.1]; exact min_le_right _ _
    change ‖(A.symm : E →L[ℝ] E).comp ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)‖ <
      θ_gl⁻¹
    simpa using h1.trans_le h2
  have hgl_sub : closure ((ContinuousLinearEquiv.refl ℝ E) '' ball 0 (θ_gl * r_gl)) ⊆
      A '' ball 0 r_gl :=
    (closure_image_ball_subset_image_ball_iff_opNorm_lt (by omega) hr_gl_pos hθ_gl.1
      (ContinuousLinearEquiv.refl ℝ E) A).mpr (by simpa using hA_norm_lt)
  obtain ⟨L_gl, hL_gl_in, hL_gl_out⟩ :=
    exists_diffeomorph_eq_cle_ball_eq_cle_of_det_pos hr_gl_pos hθ_gl
      (ContinuousLinearEquiv.refl ℝ E) A
      (by change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E); simp)
      (by rw [hA_det]; norm_num) hgl_sub
  let L_loc : Fin M → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun j ↦
    S_diffeo⁻¹ * (Diffeomorph.smulAdd ∞ (1 : ℝ) (Sc₀ j) one_ne_zero) * L_gl *
      (Diffeomorph.smulAdd ∞ (1 : ℝ) (-c₀ j) one_ne_zero)
  have hL_loc_out : ∀ j, ∀ x ∉ closedBall (c₀ j) r_gl, L_loc j x = x := fun j x hx ↦ by
    have hxm : x - c₀ j ∉ ball 0 r_gl := fun h ↦
      hx (mem_closedBall_iff_norm.mpr (mem_ball_zero_iff.mp h).le)
    simp only [L_loc, Diffeomorph.coe_mul, comp_apply, Diffeomorph.smulAdd_apply, one_smul]
    rw [show x + -c₀ j = x - c₀ j from sub_eq_add_neg x (c₀ j), hL_gl_out _ hxm]
    have heq : A (x - c₀ j) + Sc₀ j = S_diffeo x := by
      dsimp [Sc₀]; rw [hS_apply, hS_apply]; simp only [map_sub]; abel
    rw [heq]; exact S_diffeo.left_inv x
  have hL_loc_in : ∀ j, ∀ x ∈ ball (c₀ j) (θ_gl * r_gl),
      L_loc j x = S_diffeo.symm (x + (Sc₀ j - c₀ j)) := fun j x hx ↦ by
    have hxm : x - c₀ j ∈ ball 0 (θ_gl * r_gl) := mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp hx)
    simp only [L_loc, Diffeomorph.coe_mul, comp_apply, Diffeomorph.smulAdd_apply, one_smul]
    rw [show x + -c₀ j = x - c₀ j from sub_eq_add_neg x (c₀ j), hL_gl_in _ hxm]
    change S_diffeo.symm ((x - c₀ j) + Sc₀ j) = S_diffeo.symm (x + (Sc₀ j - c₀ j))
    congr 1; abel
  have hcb_Q_plus : ∀ j, closedBall (c₀ j) r_gl ⊆ Q_plus j := fun j x hx ↦ by
    have hnorm : ‖x - c₀ j‖ ≤ r_gl := mem_closedBall_iff_norm.mp hx
    have hr_le : r_gl ≤ δ_pad / 2 := (min_le_left _ _).trans (min_le_left _ _)
    rw [mem_interior_box]; intro i
    have hxi : |x i - c₀ j i| ≤ δ_pad / 2 :=
      ((PiLp.norm_apply_le (x - c₀ j) i).trans hnorm).trans hr_le
    rw [abs_le] at hxi
    dsimp [c₀, q_hi] at hxi ⊢
    exact ⟨by linarith [hxi.1, hs_pos, hδ_pad_pos], by linarith [hxi.2, hs_pos, hδ_pad_pos]⟩
  let L_all : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := S_diffeo * composeDiffeo M L_loc
  have hL_all_out : ∀ x ∉ ⋃ j, closedBall (c₀ j) r_gl, L_all x = S_diffeo x := fun x hx ↦ by
    change S_diffeo (composeDiffeo M L_loc x) = S_diffeo x
    rw [composeDiffeo_eq_self_of_notMem L_loc hQ_plus_disj hcb_Q_plus hL_loc_out hx]
  have hL_all_in : ∀ j, ∀ x ∈ ball (c₀ j) (θ_gl * r_gl), L_all x = x + (Sc₀ j - c₀ j) :=
    fun j x hx ↦ by
      have hxQ : x ∈ Q_plus j :=
        hcb_Q_plus j (ball_subset_closedBall
          (ball_subset_ball (mul_le_of_le_one_left hr_gl_pos.le hθ_gl.2.le) hx))
      change S_diffeo (composeDiffeo M L_loc x) = _
      rw [composeDiffeo_eq_of_mem L_loc hQ_plus_disj hcb_Q_plus hL_loc_out hxQ,
        hL_loc_in j x hx, S_diffeo.apply_symm_apply]
  have hrad_rearr : θ_gl * r_gl ≤ ε_rearr := by
    have h1 : θ_gl * r_gl ≤ r_gl := mul_le_of_le_one_left hr_gl_pos.le hθ_gl.2.le
    have h2 : r_gl ≤ ε_rearr / (‖(A : E →L[ℝ] E)‖ + 1) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h3 : ε_rearr / (‖(A : E →L[ℝ] E)‖ + 1) ≤ ε_rearr :=
      div_le_self hε_rearr.le (by linarith [norm_nonneg (A : E →L[ℝ] E)])
    linarith
  let D_box : ℝ := Real.sqrt n * (s + δ_pad + 1)
  have hD_box_pos : 0 < D_box := by
    have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    positivity
  let t_exp : ℝ := Real.log ((θ_gl * r_gl) / (2 * D_box))
  have ht_exp_neg : t_exp ≤ 0 := by
    refine Real.log_nonpos (by positivity) ?_
    rw [div_le_one (by positivity)]
    have h1 : θ_gl * r_gl ≤ 1 :=
      (mul_le_of_le_one_left hr_gl_pos.le hθ_gl.2.le).trans (min_le_right _ _)
    have h2 : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    nlinarith
  have hQ_contract : ∀ j : Fin M, ∃ K_u ⊆ Q_plus j, IsCompact K_u ∧
      ∃ Υ_j : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
        (∀ x ∉ K_u, Υ_j x = x) ∧
        (∀ x ∈ Q_mid j, Υ_j x = c₀ j + Real.exp t_exp • (x - c₀ j)) := fun j ↦
    exists_diffeomorph_contract_compact_convex (isCompact_box _ _) (convex_box _ _)
      isOpen_interior (fun x hx ↦ hQ_mid_sub_plus j hx)
      (interior_subset (hQ_sub_mid j (hc₀_mem_Q j))) ht_exp_neg
  have hK_contract : ∀ j : Fin M, ∃ K_v ⊆ K_plus j, IsCompact K_v ∧
      ∃ Ζ_j : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
        (∀ x ∉ K_v, Ζ_j x = x) ∧
        (∀ x ∈ K_mid j, Ζ_j x = d₀ j + Real.exp t_exp • (x - d₀ j)) := fun j ↦
    exists_diffeomorph_contract_compact_convex (isCompact_box _ _) (convex_box _ _)
      isOpen_interior (fun x hx ↦ hK_mid_sub_plus j hx)
      (interior_subset (hK_sub_mid j (hd₀_mem_K j))) ht_exp_neg
  choose Ku hKu_sub hKu_cpt Υ_fn hΥ_out hΥ_in using hQ_contract
  choose Kv hKv_sub hKv_cpt Ζ_fn hΖ_out hΖ_in using hK_contract
  let Υ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := composeDiffeo M Υ_fn
  let Ζ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := composeDiffeo M Ζ_fn
  let G₀ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := Ζ⁻¹ * (H_rearr * L_all) * Υ
  have hG₀_in : ∀ j, ∀ x ∈ Q_mid j, G₀ x = x + trans j := fun j x hx ↦ by
    have hx_plus : x ∈ Q_plus j := hQ_mid_sub_plus j hx
    have hΥx : Υ x = c₀ j + Real.exp t_exp • (x - c₀ j) :=
      (composeDiffeo_eq_of_mem Υ_fn hQ_plus_disj hKu_sub hΥ_out hx_plus).trans (hΥ_in j x hx)
    have hdist_x : ‖x - c₀ j‖ < D_box := by
      have hcoord : ∀ i : Fin n, |x i - c₀ j i| ≤ s + δ_pad := fun i ↦ by
        have hxi := hx i
        rw [abs_le]
        constructor
        · dsimp [c₀, q_hi] at *; linarith [hxi.1, hs_pos, hδ_pad_pos]
        · dsimp [c₀, q_hi] at *; linarith [hxi.2, hs_pos, hδ_pad_pos]
      rw [EuclideanSpace.norm_eq]
      calc Real.sqrt (∑ i : Fin n, ‖x i - c₀ j i‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin n, (s + δ_pad) ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (x i - c₀ j i), hcoord i]) (hcoord i)
        _ = Real.sqrt (n * (s + δ_pad) ^ 2) := by simp
        _ = Real.sqrt n * (s + δ_pad) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
        _ < D_box := by
            have hsqrt : 0 < Real.sqrt n :=
              Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
            dsimp [D_box]; nlinarith
    have hΥ_ball : Υ x ∈ ball (c₀ j) (θ_gl * r_gl) := by
      rw [mem_ball_iff_norm, hΥx, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_log (by positivity)]
      calc (θ_gl * r_gl) / (2 * D_box) * ‖x - c₀ j‖
          ≤ (θ_gl * r_gl) / (2 * D_box) * D_box :=
            mul_le_mul_of_nonneg_left hdist_x.le (by positivity)
        _ = (θ_gl * r_gl) / 2 := by field_simp [hD_box_pos.ne']
        _ < θ_gl * r_gl := half_lt_self (mul_pos hθ_gl.1 hr_gl_pos)
    have hL_eq : L_all (Υ x) = Υ x + (Sc₀ j - c₀ j) := hL_all_in j (Υ x) hΥ_ball
    have hL_ball : L_all (Υ x) ∈ ball (Sc₀ j) ε_rearr := by
      refine ball_subset_ball hrad_rearr ?_
      rw [mem_ball_iff_norm, hL_eq, show Υ x + (Sc₀ j - c₀ j) - Sc₀ j = Υ x - c₀ j by abel]
      exact mem_ball_iff_norm.mp hΥ_ball
    have hH_eq : H_rearr (L_all (Υ x)) = d₀ j + Real.exp t_exp • (x - c₀ j) := by
      rw [hH_rearr_in j (L_all (Υ x)) hL_ball, hL_eq, hΥx]; abel
    have htr_mem : x + trans j ∈ K_mid j := fun i ↦ by
      have hxi := hx i
      have hdiff : trans j i = k_lo j i - q_lo j i := by
        dsimp [trans]; rw [PiLp.sub_apply]; dsimp [d₀, c₀]; ring
      rw [PiLp.add_apply, hdiff]
      exact ⟨by dsimp [k_hi, q_hi] at *; linarith [hxi.1],
        by dsimp [k_hi, q_hi] at *; linarith [hxi.2]⟩
    have hΖ_eq : Ζ (x + trans j) = d₀ j + Real.exp t_exp • (x - c₀ j) := by
      rw [composeDiffeo_eq_of_mem Ζ_fn hK_plus_disj hKv_sub hΖ_out (hK_mid_sub_plus j htr_mem),
        hΖ_in j (x + trans j) htr_mem]
      congr 2; dsimp [trans]; abel
    change Ζ.symm (H_rearr (L_all (Υ x))) = x + trans j
    rw [hH_eq, ← hΖ_eq, Ζ.symm_apply_apply]
  let K₀_sub : Set E := (⋃ j, Ku j) ∪ (⋃ j, closedBall (c₀ j) r_gl) ∪
    (S_diffeo.symm '' K_rearr) ∪ (S_diffeo.symm '' (⋃ j, Kv j))
  have hK₀_sub_ball : K₀_sub ⊆ ball p ρ := by
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
    · exact iUnion_subset fun j ↦ (hKu_sub j).trans (hQ_plus_sub j)
    · exact iUnion_subset fun j ↦ (hcb_Q_plus j).trans (hQ_plus_sub j)
    · rintro x ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hK_rearr_sub hy
      change S_diffeo z = y at hzy
      rw [← hzy, show S_diffeo.symm (S_diffeo z) = z from S_diffeo.left_inv z]; exact hz
    · rintro x ⟨y, hy, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      obtain ⟨z, hz, hzy⟩ := hK_plus_sub j (hKv_sub j hj)
      change S_diffeo z = y at hzy
      rw [← hzy, show S_diffeo.symm (S_diffeo z) = z from S_diffeo.left_inv z]; exact hz
  have hK₀_sub_cpt : IsCompact K₀_sub :=
    ((isCompact_iUnion hKu_cpt).union (isCompact_iUnion fun j ↦ isCompact_closedBall _ _)).union
      (hK_rearr_cpt.image S_diffeo.symm.continuous) |>.union
      ((isCompact_iUnion hKv_cpt).image S_diffeo.symm.continuous)
  have hG₀_out : ∀ x ∉ K₀_sub, G₀ x = S_diffeo x := fun x hx ↦ by
    have hx1 : x ∉ ⋃ j, Ku j := fun h ↦ hx (Or.inl (Or.inl (Or.inl h)))
    have hx2 : x ∉ ⋃ j, closedBall (c₀ j) r_gl := fun h ↦ hx (Or.inl (Or.inl (Or.inr h)))
    have hx3 : S_diffeo x ∉ K_rearr := fun h ↦
      hx (Or.inl (Or.inr ⟨S_diffeo x, h, S_diffeo.left_inv x⟩))
    have hx4 : S_diffeo x ∉ ⋃ j, Kv j := fun h ↦
      hx (Or.inr ⟨S_diffeo x, h, S_diffeo.left_inv x⟩)
    change Ζ.symm (H_rearr (L_all (Υ x))) = S_diffeo x
    rw [composeDiffeo_eq_self_of_notMem Υ_fn hQ_plus_disj hKu_sub hΥ_out hx1,
      hL_all_out x hx2, hH_rearr_out _ hx3]
    have hΖS : Ζ (S_diffeo x) = S_diffeo x :=
      composeDiffeo_eq_self_of_notMem Ζ_fn hK_plus_disj hKv_sub hΖ_out hx4
    exact Ζ.symm_apply_eq.mpr hΖS.symm
  let G₁ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := G₀ * S_diffeo⁻¹ * F_flat
  have hF_flat_S : ∀ x ∈ closedBall p ρ, F_flat x = S_diffeo x := fun x hx ↦ by
    rw [hF_flat_in x hx, hS_apply, ← hA_eq]; rfl
  have hG₁_in_cb : ∀ x ∈ closedBall p ρ, G₁ x = G₀ x := fun x hx ↦ by
    change G₀ (S_diffeo.symm (F_flat x)) = G₀ x
    rw [hF_flat_S x hx, show S_diffeo.symm (S_diffeo x) = x from S_diffeo.left_inv x]
  have hG₁_out_K₀ : ∀ x ∉ K₀_sub, G₁ x = F_flat x := fun x hx ↦ by
    change G₀ (S_diffeo.symm (F_flat x)) = F_flat x
    by_cases hxcb : x ∈ closedBall p ρ
    · rw [hF_flat_S x hxcb, show S_diffeo.symm (S_diffeo x) = x from S_diffeo.left_inv x,
        hG₀_out x hx]
    · have hmem : S_diffeo.symm (F_flat x) ∉ K₀_sub := fun h ↦ by
        have hcb : S_diffeo.symm (F_flat x) ∈ closedBall p ρ :=
          ball_subset_closedBall (hK₀_sub_ball h)
        have h1 : F_flat (S_diffeo.symm (F_flat x)) = S_diffeo (S_diffeo.symm (F_flat x)) :=
          hF_flat_S _ hcb
        rw [S_diffeo.apply_symm_apply] at h1
        exact hxcb (F_flat.injective h1.symm ▸ hcb)
      rw [hG₀_out _ hmem, S_diffeo.apply_symm_apply]
  have hG₁_in_mid : ∀ j, ∀ x ∈ Q_mid j, G₁ x = x + trans j := fun j x hx ↦ by
    have hxb : x ∈ closedBall p ρ :=
      ball_subset_closedBall (hQ_plus_sub j (hQ_mid_sub_plus j hx))
    exact (hG₁_in_cb x hxb).trans (hG₀_in j x hx)
  let Ω : Set E := ball p ρ \ ⋃ j : Fin M, Q j
  have hΩ_open : IsOpen Ω :=
    isOpen_ball.sdiff (isClosed_iUnion_of_finite fun j ↦ isClosed_box _ _)
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball.subset sdiff_subset
  have hQ_sub_ball : ∀ j, Q j ⊆ ball p ρ := fun j x hx ↦
    hQ_plus_sub j (hQ_mid_sub_plus j (interior_subset (hQ_sub_mid j hx)))
  have hQ_disj : Pairwise (Disjoint on Q) := fun i j hij ↦
    (hQ_plus_disj hij).mono (fun _ hx ↦ hQ_mid_sub_plus i (interior_subset (hQ_sub_mid i hx)))
      (fun _ hx ↦ hQ_mid_sub_plus j (interior_subset (hQ_sub_mid j hx)))
  have hΩ_pc : IsPathConnected Ω := by
    have hpc := isPathConnected_sdiff_finset_closedBox hn isOpen_ball
      ((convex_ball p ρ).isPathConnected (nonempty_ball.mpr hρ_Ioo.1))
      Finset.univ q_lo q_hi (fun j _ i ↦ by dsimp [q_hi]; linarith)
      (fun j _ ↦ hQ_sub_ball j) (fun i _ j _ hij ↦ hQ_disj hij)
    simpa [Ω, Q] using hpc
  have hG₁_cd : ContDiff ℝ ∞ G₁ := contMDiff_iff_contDiff.mp G₁.contMDiff
  have hG₁_det_pos : ∀ x ∈ Ω, 0 < LinearMap.det (fderiv ℝ G₁ x : E →ₗ[ℝ] E) := by
    let d : E → ℝ := fun x ↦ LinearMap.det (fderiv ℝ G₁ x : E →ₗ[ℝ] E)
    have hd_cont : Continuous d :=
      (ContinuousLinearMap.contDiff_det.comp
        (hG₁_cd.fderiv_right (m := ∞) (by simp))).continuous
    have hd_ne : ∀ x, d x ≠ 0 := fun x ↦ by
      obtain ⟨e, he⟩ := fderiv_diffeomorph_isInvertible G₁ x
      have hcomp : (e.symm : E →L[ℝ] E) ∘L fderiv ℝ G₁ x = ContinuousLinearMap.id ℝ E := by
        rw [← he]; ext v; simp
      have hcomp_lm : ((e.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) ∘ₗ (fderiv ℝ G₁ x : E →ₗ[ℝ] E) =
          LinearMap.id :=
        LinearMap.ext fun v ↦ congrArg (fun T : E →L[ℝ] E ↦ T v) hcomp
      have hmul := congrArg LinearMap.det hcomp_lm
      rw [LinearMap.det_comp, LinearMap.det_id] at hmul
      exact right_ne_zero_of_mul_eq_one hmul
    let j0 : Fin M := ⟨0, hM_pos⟩
    let z₀ : E := WithLp.toLp 2 fun i ↦ q_lo j0 i - δ_pad / 4
    have hz₀_mid : z₀ ∈ interior (Q_mid j0) := mem_interior_box.mpr fun i ↦ by
      dsimp [z₀, q_hi]; exact ⟨by linarith, by linarith⟩
    have hz₀_nQ : z₀ ∉ ⋃ j, Q j := fun h ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      by_cases hij : j = j0
      · subst hij; have := hj ⟨0, by omega⟩; dsimp [z₀] at this; linarith [this.1]
      · exact (hQ_plus_disj hij).notMem_of_mem_left
          (hQ_mid_sub_plus j (interior_subset (hQ_sub_mid j hj)))
          (hQ_mid_sub_plus j0 (interior_subset hz₀_mid))
    have hz₀_Ω : z₀ ∈ Ω :=
      ⟨hQ_plus_sub j0 (hQ_mid_sub_plus j0 (interior_subset hz₀_mid)), hz₀_nQ⟩
    have hd_z₀ : d z₀ = 1 := by
      have hev : (G₁ : E → E) =ᶠ[𝓝 z₀] fun y ↦ y + trans j0 :=
        eventually_of_mem (isOpen_interior.mem_nhds hz₀_mid) fun y hy ↦
          hG₁_in_mid j0 y (interior_subset hy)
      have hfd : fderiv ℝ (fun y : E ↦ y + trans j0) z₀ = ContinuousLinearMap.id ℝ E :=
        ((hasFDerivAt_id z₀).add_const _).fderiv
      simp [d, hev.fderiv_eq, hfd]
    intro x hx
    obtain ⟨γ, -⟩ := hΩ_pc.joinedIn z₀ hz₀_Ω x hx
    have hdγ_cont : Continuous (d ∘ γ.extend) := hd_cont.comp γ.continuous_extend
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hd_ne x heq
    · have hmem : (0 : ℝ) ∈ Icc ((d ∘ γ.extend) 1) ((d ∘ γ.extend) 0) := by
        simp only [comp_apply, Path.extend_zero, Path.extend_one, hd_z₀]
        exact ⟨hlt.le, zero_le_one⟩
      obtain ⟨t, _, hdt⟩ := intermediate_value_Icc' zero_le_one hdγ_cont.continuousOn hmem
      exact hd_ne (γ.extend t) hdt
  have hG₁_one_in : ∃ K₀ ⊆ Ω, IsCompact K₀ ∧
      ∀ x ∈ Ω \ K₀, LinearMap.det (fderiv ℝ G₁ x : E →ₗ[ℝ] E) = 1 := by
    let K₀ : Set E := K₀_sub \ ⋃ j, interior (Q_mid j)
    refine ⟨K₀, fun x hx ↦ ⟨hK₀_sub_ball hx.1, fun h ↦ hx.2 ?_⟩,
      hK₀_sub_cpt.diff (isOpen_iUnion fun _ ↦ isOpen_interior), fun x hx ↦ ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨j, hQ_sub_mid j hj⟩
    · by_cases hxK : x ∈ K₀_sub
      · have hxmid : x ∈ ⋃ j, interior (Q_mid j) := by by_contra h; exact hx.2 ⟨hxK, h⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp hxmid
        have hev : (G₁ : E → E) =ᶠ[𝓝 x] fun y ↦ y + trans j :=
          eventually_of_mem (isOpen_interior.mem_nhds hj) fun y hy ↦
            hG₁_in_mid j y (interior_subset hy)
        have hfd : fderiv ℝ (fun y : E ↦ y + trans j) x = ContinuousLinearMap.id ℝ E :=
          ((hasFDerivAt_id x).add_const _).fderiv
        rw [hev.fderiv_eq, hfd]; simp
      · have hev : (G₁ : E → E) =ᶠ[𝓝 x] F_flat :=
          eventually_of_mem (hK₀_sub_cpt.isClosed.isOpen_compl.mem_nhds hxK) hG₁_out_K₀
        rw [hev.fderiv_eq]; exact hF_flat_det x
  have hG₁_one_out : ∀ x ∉ Ω, LinearMap.det (fderiv ℝ G₁ x : E →ₗ[ℝ] E) = 1 := fun x hx ↦ by
    by_cases hxb : x ∈ ball p ρ
    · have hxQ : x ∈ ⋃ j, Q j := by by_contra h; exact hx ⟨hxb, h⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxQ
      have hev : (G₁ : E → E) =ᶠ[𝓝 x] fun y ↦ y + trans j :=
        eventually_of_mem (isOpen_interior.mem_nhds (hQ_sub_mid j hj)) fun y hy ↦
          hG₁_in_mid j y (interior_subset hy)
      have hfd : fderiv ℝ (fun y : E ↦ y + trans j) x = ContinuousLinearMap.id ℝ E :=
        ((hasFDerivAt_id x).add_const _).fderiv
      rw [hev.fderiv_eq, hfd]; simp
    · have hxK : x ∉ K₀_sub := fun h ↦ hxb (hK₀_sub_ball h)
      have hev : (G₁ : E → E) =ᶠ[𝓝 x] F_flat :=
        eventually_of_mem (hK₀_sub_cpt.isClosed.isOpen_compl.mem_nhds hxK) hG₁_out_K₀
      rw [hev.fderiv_eq]; exact hF_flat_det x
  have hG₁_vol : volume (G₁ '' Ω) = volume Ω := by
    let D₀ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := G₀ * S_diffeo⁻¹
    have hD₀_out : ∀ y ∉ S_diffeo '' K₀_sub, D₀ y = y := fun y hy ↦ by
      have hmem : S_diffeo.symm y ∉ K₀_sub := fun h ↦
        hy ⟨S_diffeo.symm y, h, S_diffeo.apply_symm_apply y⟩
      change G₀ (S_diffeo.symm y) = y
      rw [hG₀_out _ hmem, S_diffeo.apply_symm_apply]
    have hD₀_img : D₀ '' (S_diffeo '' ball p ρ) = S_diffeo '' ball p ρ := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases hwK : w ∈ S_diffeo '' K₀_sub
        · by_contra hy
          have hfix : D₀ (D₀ w) = D₀ w := hD₀_out (D₀ w) fun ⟨z, hz, hzw⟩ ↦
            hy (hzw ▸ ⟨z, hK₀_sub_ball hz, rfl⟩)
          exact hy ((D₀.injective hfix).symm ▸ hw)
        · rw [hD₀_out w hwK]; exact hw
      · intro hy
        refine ⟨D₀.symm y, ?_, D₀.apply_symm_apply y⟩
        by_contra hw
        have hfix : D₀ (D₀.symm y) = D₀.symm y := hD₀_out (D₀.symm y) fun ⟨z, hz, hzw⟩ ↦
          hw (hzw ▸ ⟨z, hK₀_sub_ball hz, rfl⟩)
        rw [D₀.apply_symm_apply] at hfix; exact hw (hfix ▸ hy)
    have him_ball : G₁ '' ball p ρ = S_diffeo '' ball p ρ := by
      have hG₁_G₀ : G₁ '' ball p ρ = G₀ '' ball p ρ :=
        image_congr fun x hx ↦ hG₁_in_cb x (ball_subset_closedBall hx)
      have hG₀_D₀ : G₀ '' ball p ρ = D₀ '' (S_diffeo '' ball p ρ) := by
        rw [← image_comp]; exact image_congr fun x _ ↦ by
          change G₀ x = G₀ (S_diffeo.symm (S_diffeo x))
          rw [show S_diffeo.symm (S_diffeo x) = x from S_diffeo.left_inv x]
      rw [hG₁_G₀, hG₀_D₀, hD₀_img]
    have hG₁_K : ∀ j, G₁ '' Q j = K j := fun j ↦ by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hG₁_in_mid j x (interior_subset (hQ_sub_mid j hx))]
        intro i
        have hxi := hx i
        have hdiff : trans j i = k_lo j i - q_lo j i := by
          dsimp [trans]; rw [PiLp.sub_apply]; dsimp [d₀, c₀]; ring
        rw [PiLp.add_apply, hdiff]
        exact ⟨by dsimp [k_hi, q_hi] at *; linarith [hxi.1],
          by dsimp [k_hi, q_hi] at *; linarith [hxi.2]⟩
      · intro hy
        refine ⟨y - trans j, fun i ↦ ?_, ?_⟩
        · have hyi := hy i
          have hdiff : trans j i = k_lo j i - q_lo j i := by
            dsimp [trans]; rw [PiLp.sub_apply]; dsimp [d₀, c₀]; ring
          rw [PiLp.sub_apply, hdiff]
          exact ⟨by dsimp [k_hi, q_hi] at *; linarith [hyi.1],
            by dsimp [k_hi, q_hi] at *; linarith [hyi.2]⟩
        · rw [hG₁_in_mid j _ (interior_subset (hQ_sub_mid j fun i ↦ by
            have hyi := hy i
            have hdiff : trans j i = k_lo j i - q_lo j i := by
              dsimp [trans]; rw [PiLp.sub_apply]; dsimp [d₀, c₀]; ring
            rw [PiLp.sub_apply, hdiff]
            exact ⟨by dsimp [k_hi, q_hi] at *; linarith [hyi.1],
              by dsimp [k_hi, q_hi] at *; linarith [hyi.2]⟩))]
          abel
    have him_Q : G₁ '' (⋃ j : Fin M, Q j) = ⋃ j : Fin M, K j := by
      rw [image_iUnion]; exact iUnion_congr hG₁_K
    have hK_disj : Pairwise (Disjoint on K) := fun i j hij ↦
      (hK_plus_disj hij).mono (fun _ hx ↦ hK_mid_sub_plus i (interior_subset (hK_sub_mid i hx)))
        (fun _ hx ↦ hK_mid_sub_plus j (interior_subset (hK_sub_mid j hx)))
    have hQK_vol : ∀ j, volume (K j) = volume (Q j) := fun j ↦ by
      dsimp [K, Q, k_hi, q_hi]; rw [volume_box, volume_box]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; ring_nf
    have hvol_U_Q : volume (⋃ j : Fin M, Q j) = ∑ j : Fin M, volume (Q j) :=
      (measure_iUnion hQ_disj fun j ↦ (isClosed_box _ _).measurableSet).trans (tsum_fintype _)
    have hvol_U_K : volume (⋃ j : Fin M, K j) = volume (⋃ j : Fin M, Q j) := by
      rw [(measure_iUnion hK_disj fun j ↦ (isClosed_box _ _).measurableSet).trans (tsum_fintype _),
        hvol_U_Q]
      exact Finset.sum_congr rfl fun j _ ↦ hQK_vol j
    have hvol_ball : volume (S_diffeo '' ball p ρ) = volume (ball p ρ) := by
      change volume (S_diffeo.toHomeomorph '' ball p ρ) = volume (ball p ρ)
      rw [S_diffeo.toHomeomorph.image_eq_preimage_symm]
      exact (hS_mp.symm S_diffeo.toHomeomorph.toMeasurableEquiv).measure_preimage
        measurableSet_ball.nullMeasurableSet
    have hU_Q_sub : (⋃ j : Fin M, Q j) ⊆ ball p ρ := iUnion_subset hQ_sub_ball
    have hU_K_sub : (⋃ j : Fin M, K j) ⊆ S_diffeo '' ball p ρ := by
      rw [← him_Q, ← him_ball]; exact image_mono hU_Q_sub
    have hmeas_Q : NullMeasurableSet (⋃ j : Fin M, Q j) volume :=
      (MeasurableSet.iUnion fun j ↦ (isClosed_box _ _).measurableSet).nullMeasurableSet
    have hmeas_K : NullMeasurableSet (⋃ j : Fin M, K j) volume :=
      (MeasurableSet.iUnion fun j ↦ (isClosed_box _ _).measurableSet).nullMeasurableSet
    have hfin_Q : volume (⋃ j : Fin M, Q j) ≠ ⊤ :=
      ((measure_mono hU_Q_sub).trans_lt measure_ball_lt_top).ne
    have hfin_K : volume (⋃ j : Fin M, K j) ≠ ⊤ := hvol_U_K ▸ hfin_Q
    rw [show Ω = ball p ρ \ ⋃ j : Fin M, Q j from rfl,
      image_sdiff (f := (G₁ : E → E)) G₁.injective, him_ball, him_Q,
      measure_sdiff hU_K_sub hmeas_K hfin_K, hvol_ball, hvol_U_K,
      measure_sdiff hU_Q_sub hmeas_Q hfin_Q]
  obtain ⟨K_dm, hK_dm_Ω, hK_dm_cpt, G, hG_eq, hG_det⟩ :=
    exists_diffeomorph_det_eq_one_of_volume_image_eq hΩ_open hΩ_bdd
      hΩ_pc.isConnected.isPreconnected G₁ hG₁_det_pos hG₁_one_in hG₁_one_out hG₁_vol
  have hvol_pack_r : (1 / 2 : ℝ≥0∞) * volume (closedBall p r) < ∑ j : Fin M, volume (Q j) := by
    have : Nontrivial E := Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
    have h1 : (1 / 2 : ℝ≥0∞) * volume (closedBall p r) < (3 / 4 : ℝ≥0∞) * volume (ball p ρ) := by
      rw [Measure.addHaar_closedBall volume p hr_Ioo.1.le,
        Measure.addHaar_ball volume p hρ_Ioo.1.le, finrank_euclideanSpace_fin]
      have hdiv_pow : (ρ / r) ^ n * r ^ n = ρ ^ n := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr_Ioo.1.ne')]
      have h45 : (4 / 5 : ℝ≥0∞) * ENNReal.ofReal (r ^ n) ≤ ENNReal.ofReal (ρ ^ n) := by
        rw [show (4 / 5 : ℝ≥0∞) = ENNReal.ofReal (4 / 5) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← hdiv_pow]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hratio (pow_nonneg hr_Ioo.1.le n))
      have hlt_coef : (1 / 2 : ℝ≥0∞) < (3 / 4 : ℝ≥0∞) * (4 / 5 : ℝ≥0∞) := by
        rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
          show (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
          show (4 / 5 : ℝ≥0∞) = ENNReal.ofReal (4 / 5) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
        norm_num
      have hr_pos_e : (0 : ℝ≥0∞) < ENNReal.ofReal (r ^ n) :=
        ENNReal.ofReal_pos.mpr (pow_pos hr_Ioo.1 n)
      have hr_ne_top : ENNReal.ofReal (r ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hball_pos : 0 < volume (ball (0 : E) 1) := measure_ball_pos volume 0 zero_lt_one
      have hball_ne_top : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
      calc (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (r ^ n) * volume (ball (0 : E) 1))
          = (ENNReal.ofReal (r ^ n) * volume (ball (0 : E) 1)) * (1 / 2 : ℝ≥0∞) := mul_comm _ _
        _ < (ENNReal.ofReal (r ^ n) * volume (ball (0 : E) 1)) *
            ((3 / 4 : ℝ≥0∞) * (4 / 5 : ℝ≥0∞)) :=
          ENNReal.mul_lt_mul_right (ENNReal.mul_pos hr_pos_e.ne' hball_pos.ne').ne'
            (ENNReal.mul_ne_top hr_ne_top hball_ne_top) hlt_coef
        _ = (3 / 4 : ℝ≥0∞) *
            (((4 / 5 : ℝ≥0∞) * ENNReal.ofReal (r ^ n)) * volume (ball (0 : E) 1)) := by ring
        _ ≤ (3 / 4 : ℝ≥0∞) * (ENNReal.ofReal (ρ ^ n) * volume (ball (0 : E) 1)) := by gcongr
    exact h1.trans hvol_pack
  refine ⟨r, hr_Ioo, hr_U, K_flat ∪ K₀_sub ∪ K_dm,
    union_subset (union_subset hK_flat_sub (hK₀_sub_ball.trans (ball_subset_ball hρ_Ioo.2.le)))
      ((hK_dm_Ω.trans sdiff_subset).trans (ball_subset_ball hρ_Ioo.2.le)),
    (hK_flat_cpt.union hK₀_sub_cpt).union hK_dm_cpt, M, hM_pos, q_lo, q_hi, trans,
    fun j i ↦ by dsimp [q_hi]; linarith,
    fun j ↦ (hQ_sub_ball j).trans (ball_subset_ball hρ_Ioo.2.le), hQ_disj, hvol_pack_r, G,
    fun x hx ↦ ?_, hG_det, fun j x hx ↦ ?_⟩
  · simp only [mem_union, not_or] at hx
    rw [hG_eq x hx.2, hG₁_out_K₀ x hx.1.2, hF_flat_out x hx.1.1]
  · have hx_nKdm : x ∉ K_dm := fun h ↦ (hK_dm_Ω h).2 (mem_iUnion.mpr ⟨j, hx⟩)
    rw [hG_eq x hx_nKdm]
    exact hG₁_in_mid j x (interior_subset (hQ_sub_mid j hx))

end Flatten

end EuclideanSpace

end

