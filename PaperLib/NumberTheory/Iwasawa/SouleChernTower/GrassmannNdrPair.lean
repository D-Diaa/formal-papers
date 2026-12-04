/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
public import TauCeti.Topology.Homotopy.Extension.NDRPair

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NDR Cofibration Structure on `BU` and Sequential Homotopy Strictification

Establishes the topological cofibration and sequential homotopy strictification infrastructure on
the true classifying space `complexBU = SeqColimit buStep`:

1. **Unitary Reflection-Product Deformation & `NDRPair (range (buStep n))`**:
   constructs an explicit continuous unitary deformation `unitarySendTo u e` sending any unit
   vector `u` with `‖u - e‖ < 1` to `e` while fixing `{u, e}ᗮ` and acting as the identity at
   `u = e`. Applying this successively to `e₀` and `eLast` gives explicit `TauCeti.NDRPair` data
   and `HasHomotopyExtensionProperty` for `range (buStep n)` at every stage `n : ℕ`.
2. **NDR Homotopy Strictification for Sequential Colimits**:
   any homotopy-commutative sequence `g n : C(X n, Y)` along closed embeddings with the homotopy
   extension property strictifies inductively to a continuous map `φ : C(SeqColimit f, Y)` with
   `φ ∘ seqIncl f n ≃ g n` for all `n` and `φ (seqIncl f 0 x) = g 0 x`.
-/

public noncomputable section

open CategoryTheory Module Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open scoped BigOperators InnerProductSpace Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannNdrPair

/-! ### 1. Unitary Reflection-Product Deformation -/

section UnitaryReflection

private lemma continuous_clm_comp {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : X → E →L[ℂ] E} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X ↦ (f x).comp (g x)) :=
  (ContinuousLinearMap.compL ℂ E E E).continuous₂.comp (hf.prodMk hg)

/-- Rank-one operator `z ↦ ⟪u, z⟫_ℂ • v` on `EuclideanSpace ℂ (Fin N)`. -/
private def rankOneCLM {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  ContinuousLinearMap.smulRight (innerSL ℂ u) v

private lemma continuous_rankOneCLM (N : ℕ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) ↦
      rankOneCLM p.1 p.2) := by
  let E := EuclideanSpace ℂ (Fin N)
  have h1 : Continuous (fun u : E ↦ innerSL ℂ u) := (innerSL ℂ : E →L⋆[ℂ] E →L[ℂ] ℂ).continuous
  exact (ContinuousLinearMap.smulRightL ℂ E E).continuous₂.comp
    ((h1.comp continuous_fst).prodMk continuous_snd)

/-- Householder reflection `H_v(z) = z - (2 / ‖v‖²) ⟪v, z⟫ v` (equals `1` if `v = 0`). -/
private def householderCLM {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  1 - ((2 / (‖v‖ ^ 2 : ℝ) : ℝ) : ℂ) • rankOneCLM v v

private lemma householderCLM_apply {N : ℕ} (v z : EuclideanSpace ℂ (Fin N)) :
    householderCLM v z = z - ((2 / (‖v‖ ^ 2 : ℝ) : ℝ) : ℂ) • (⟪v, z⟫_ℂ • v) := rfl

private lemma householderCLM_inner_eq {N : ℕ} {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0)
    (x y : EuclideanSpace ℂ (Fin N)) :
    ⟪householderCLM v x, householderCLM v y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hn2 : (‖v‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  set c : ℂ := ((2 / (‖v‖ ^ 2 : ℝ) : ℝ) : ℂ) with hc_def
  have hc_conj : starRingEnd ℂ c = c := Complex.conj_ofReal _
  have hc_sq : c * c * ((‖v‖ ^ 2 : ℝ) : ℂ) = 2 * c := by
    simp only [hc_def, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat]
    congr 1; field_simp [hn2]
  rw [householderCLM_apply, householderCLM_apply, ← hc_def]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hc_conj, hvv]
  have hconj : starRingEnd ℂ ⟪v, x⟫_ℂ = ⟪x, v⟫_ℂ := inner_conj_symm x v
  rw [hconj]
  linear_combination (⟪x, v⟫_ℂ * ⟪v, y⟫_ℂ) * hc_sq

private lemma householderCLM_self {N : ℕ} {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0) :
    householderCLM v v = -v := by
  have hn2 : (‖v‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [householderCLM_apply, hvv, smul_smul]
  have h2 : ((2 / (‖v‖ ^ 2 : ℝ) : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) = (2 : ℂ) := by
    rw [← Complex.ofReal_mul]; norm_cast; field_simp [hn2]
  rw [h2, show (2 : ℂ) • v = v + v from two_smul ℂ v, sub_add_cancel_left]

private lemma householderCLM_of_orth {N : ℕ} {v z : EuclideanSpace ℂ (Fin N)}
    (h : ⟪v, z⟫_ℂ = 0) : householderCLM v z = z := by
  rw [householderCLM_apply, h, zero_smul, smul_zero, sub_zero]

private lemma householderCLM_invol {N : ℕ} {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0)
    (z : EuclideanSpace ℂ (Fin N)) : householderCLM v (householderCLM v z) = z := by
  rw [householderCLM_apply v z, map_sub, map_smul, map_smul, householderCLM_self hv,
    householderCLM_apply, smul_neg, smul_neg, sub_neg_eq_add, sub_add_cancel]

/-- Phase-alignment unitary operator `V₁(u, e)(z) = z + (α - 1) ⟪u, z⟫ u` where
`α = ⟪u, e⟫ / ‖⟪u, e⟫‖`. -/
private def phaseAlignCLM {N : ℕ} (u e : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  let α : ℂ := ⟪u, e⟫_ℂ / ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ)
  1 + (α - 1) • rankOneCLM u u

private lemma re_inner_gt_half_of_dist_lt_one {N : ℕ} {u e : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hd : ‖u - e‖ < 1) :
    (1 / 2 : ℝ) < (⟪u, e⟫_ℂ).re := by
  have hsq : ‖u - e‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪u, e⟫_ℂ).re + ‖e‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using norm_sub_sq (𝕜 := ℂ) u e
  have hlt : ‖u - e‖ ^ 2 < 1 := by nlinarith [norm_nonneg (u - e)]
  rw [hu, he] at hsq
  linarith

private lemma norm_inner_gt_half_of_dist_lt_one {N : ℕ} {u e : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hd : ‖u - e‖ < 1) :
    (1 / 2 : ℝ) < ‖⟪u, e⟫_ℂ‖ :=
  (re_inner_gt_half_of_dist_lt_one hu he hd).trans_le (Complex.re_le_norm _)

private lemma phaseAlignCLM_inner_eq {N : ℕ} {u e : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hd : ‖u - e‖ < 1) (x y : EuclideanSpace ℂ (Fin N)) :
    ⟪phaseAlignCLM u e x, phaseAlignCLM u e y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hpos : 0 < ‖⟪u, e⟫_ℂ‖ := by linarith [norm_inner_gt_half_of_dist_lt_one hu he hd]
  set α : ℂ := ⟪u, e⟫_ℂ / ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ)
  have hα_mul : starRingEnd ℂ α * α = 1 := by
    have hne : ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hmul : starRingEnd ℂ ⟪u, e⟫_ℂ * ⟪u, e⟫_ℂ = ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
    simp only [α, map_div₀, Complex.conj_ofReal]
    field_simp [hne]; exact hmul
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  change ⟪x + (α - 1) • (⟪u, x⟫_ℂ • u), y + (α - 1) • (⟪u, y⟫_ℂ • u)⟫_ℂ = ⟪x, y⟫_ℂ
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, huu, mul_one,
    map_sub, map_one, inner_conj_symm x u]
  linear_combination (⟪x, u⟫_ℂ * ⟪u, y⟫_ℂ) * hα_mul

/-- Explicit unitary reflection-product `unitarySendTo u e` sending unit vector `u` to unit vector
`e` whenever `‖u - e‖ < 1`, acting as `1` when `u = e` and fixing `{u, e}ᗮ`. -/
private def unitarySendTo {N : ℕ} (u e : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  let α : ℂ := ⟪u, e⟫_ℂ / ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ)
  let w : EuclideanSpace ℂ (Fin N) := α • u
  (householderCLM e).comp ((householderCLM (w + e)).comp (phaseAlignCLM u e))

private lemma unitarySendTo_norm_w_add_e_pos {N : ℕ} {u e : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hd : ‖u - e‖ < 1) :
    let α : ℂ := ⟪u, e⟫_ℂ / ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ)
    let w := α • u
    ‖w‖ = 1 ∧ ⟪w, e⟫_ℂ = ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ) ∧
      ‖w + e‖ ^ 2 = 2 + 2 * ‖⟪u, e⟫_ℂ‖ ∧ w + e ≠ 0 := by
  intro α w
  have hpos : 0 < ‖⟪u, e⟫_ℂ‖ := by linarith [norm_inner_gt_half_of_dist_lt_one hu he hd]
  have hα_norm : ‖α‖ = 1 := by
    simp only [α, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, hα_norm, hu]
  have hwe : ⟪w, e⟫_ℂ = ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ) := by
    have hne : ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hmul : starRingEnd ℂ ⟪u, e⟫_ℂ * ⟪u, e⟫_ℂ = ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
    simp only [w, α, inner_smul_left, map_div₀, Complex.conj_ofReal]
    field_simp [hne]; exact hmul
  have hsq : ‖w + e‖ ^ 2 = 2 + 2 * ‖⟪u, e⟫_ℂ‖ := by
    have h0 := norm_add_sq (𝕜 := ℂ) w e
    rw [hw_norm, he, hwe, RCLike.re_to_complex, Complex.ofReal_re] at h0
    linarith
  have hne : w + e ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hsq; linarith
  exact ⟨hw_norm, hwe, hsq, hne⟩

private lemma unitarySendTo_inner_eq {N : ℕ} {u e : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hd : ‖u - e‖ < 1) (x y : EuclideanSpace ℂ (Fin N)) :
    ⟪unitarySendTo u e x, unitarySendTo u e y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hwe_ne := (unitarySendTo_norm_w_add_e_pos hu he hd).2.2.2
  change ⟪householderCLM e (householderCLM _ (phaseAlignCLM u e x)),
      householderCLM e (householderCLM _ (phaseAlignCLM u e y))⟫_ℂ = ⟪x, y⟫_ℂ
  rw [householderCLM_inner_eq he_ne, householderCLM_inner_eq hwe_ne,
    phaseAlignCLM_inner_eq hu he hd]

private lemma unitarySendTo_apply_self {N : ℕ} {u e : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hd : ‖u - e‖ < 1) :
    unitarySendTo u e u = e := by
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  obtain ⟨hw_norm, hwe, hsq, _⟩ := unitarySendTo_norm_w_add_e_pos hu he hd
  have hpos : 0 < ‖⟪u, e⟫_ℂ‖ := by linarith [norm_inner_gt_half_of_dist_lt_one hu he hd]
  set α : ℂ := ⟪u, e⟫_ℂ / ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ)
  set w : EuclideanSpace ℂ (Fin N) := α • u
  have hV1 : phaseAlignCLM u e u = w := by
    have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
    change u + (α - 1) • (⟪u, u⟫_ℂ • u) = α • u
    rw [huu, one_smul, sub_smul, one_smul]; abel
  have hHwe : householderCLM (w + e) w = -e := by
    rw [householderCLM_apply, hsq]
    have hww : ⟪w, w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw_norm]; simp
    have hew : ⟪e, w⟫_ℂ = ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hwe, Complex.conj_ofReal]
    have hcoeff : ((2 / (2 + 2 * ‖⟪u, e⟫_ℂ‖) : ℝ) : ℂ) * (1 + ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ)) = 1 := by
      have hden : (2 : ℝ) + 2 * ‖⟪u, e⟫_ℂ‖ ≠ 0 := by linarith
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul]
      norm_cast; field_simp [hden]
    rw [inner_add_left, hww, hew, smul_smul, hcoeff, one_smul]
    abel
  change householderCLM e (householderCLM (w + e) (phaseAlignCLM u e u)) = e
  rw [hV1, hHwe, map_neg, householderCLM_self he_ne, neg_neg]

private lemma unitarySendTo_self_eq_one {N : ℕ} {e : EuclideanSpace ℂ (Fin N)} (he : ‖e‖ = 1) :
    unitarySendTo e e = 1 := by
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  have hα : ⟪e, e⟫_ℂ / ((‖⟪e, e⟫_ℂ‖ : ℝ) : ℂ) = 1 := by rw [hee]; simp
  have hV1 : phaseAlignCLM e e = 1 := by
    apply ContinuousLinearMap.ext; intro z
    change z + (⟪e, e⟫_ℂ / ((‖⟪e, e⟫_ℂ‖ : ℝ) : ℂ) - 1) • (⟪e, z⟫_ℂ • e) = z
    rw [hα, sub_self, zero_smul, add_zero]
  have hH2e : ∀ z, householderCLM (e + e) z = householderCLM e z := fun z ↦ by
    rw [householderCLM_apply, householderCLM_apply, ← two_smul ℝ e, norm_smul,
      Real.norm_of_nonneg zero_le_two, he, mul_one, one_pow,
      show (2 : ℝ) • e = (2 : ℂ) • e from rfl, inner_smul_left, smul_smul, smul_smul, smul_smul]
    congr 2
    simp only [map_ofNat]; push_cast; ring
  apply ContinuousLinearMap.ext; intro z
  change householderCLM e (householderCLM ((⟪e, e⟫_ℂ / ((‖⟪e, e⟫_ℂ‖ : ℝ) : ℂ)) • e + e)
    (phaseAlignCLM e e z)) = z
  rw [hα, one_smul, hV1, one_apply_eq_self, hH2e, householderCLM_invol he_ne]

private lemma unitarySendTo_of_orth {N : ℕ} {u e z : EuclideanSpace ℂ (Fin N)}
    (hu : ⟪u, z⟫_ℂ = 0) (he : ⟪e, z⟫_ℂ = 0) :
    unitarySendTo u e z = z := by
  set α : ℂ := ⟪u, e⟫_ℂ / ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ)
  have hV1 : phaseAlignCLM u e z = z := by
    change z + (α - 1) • (⟪u, z⟫_ℂ • u) = z
    rw [hu, zero_smul, smul_zero, add_zero]
  have hwe : ⟪α • u + e, z⟫_ℂ = 0 := by
    rw [inner_add_left, inner_smul_left, hu, he, mul_zero, add_zero]
  change householderCLM e (householderCLM (α • u + e) (phaseAlignCLM u e z)) = z
  rw [hV1, householderCLM_of_orth hwe, householderCLM_of_orth he]

private lemma norm_unitarySendTo_sub_of_orth_fst {N : ℕ} {u e b : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hb : ‖b‖ = 1) (hd : ‖u - e‖ < 1) (hub : ⟪u, b⟫_ℂ = 0) :
    ‖unitarySendTo u e b - b‖ ≤ 4 * ‖u - e‖ := by
  obtain ⟨_, _, hsq, _⟩ := unitarySendTo_norm_w_add_e_pos hu he hd
  have hpos : 0 < ‖⟪u, e⟫_ℂ‖ := by linarith [norm_inner_gt_half_of_dist_lt_one hu he hd]
  set α : ℂ := ⟪u, e⟫_ℂ / ((‖⟪u, e⟫_ℂ‖ : ℝ) : ℂ)
  set w : EuclideanSpace ℂ (Fin N) := α • u
  have hV1 : phaseAlignCLM u e b = b := by
    change b + (α - 1) • (⟪u, b⟫_ℂ • u) = b
    rw [hub, zero_smul, smul_zero, add_zero]
  have heb_le : ‖⟪e, b⟫_ℂ‖ ≤ ‖u - e‖ := by
    have hEq : ⟪e, b⟫_ℂ = -⟪u - e, b⟫_ℂ := by rw [inner_sub_left, hub, zero_sub, neg_neg]
    rw [hEq, norm_neg]
    exact (norm_inner_le_norm (u - e) b).trans (by rw [hb, mul_one])
  have hwb : ⟪w + e, b⟫_ℂ = ⟪e, b⟫_ℂ := by
    rw [inner_add_left, inner_smul_left, hub, mul_zero, zero_add]
  have hStep1 : ‖householderCLM (w + e) b - b‖ ≤ 2 * ‖u - e‖ := by
    rw [householderCLM_apply, sub_sub_cancel_left, norm_neg, norm_smul, norm_smul, hwb,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm_ge : (1 : ℝ) ≤ ‖w + e‖ := by
      have : (1 : ℝ) ^ 2 ≤ ‖w + e‖ ^ 2 := by rw [hsq]; linarith
      nlinarith [norm_nonneg (w + e)]
    have hdiv : 2 / ‖w + e‖ ^ 2 * ‖w + e‖ = 2 / ‖w + e‖ := by
      have hne : ‖w + e‖ ≠ 0 := by linarith
      field_simp [hne]
    calc 2 / ‖w + e‖ ^ 2 * (‖⟪e, b⟫_ℂ‖ * ‖w + e‖)
        = (2 / ‖w + e‖) * ‖⟪e, b⟫_ℂ‖ := by rw [← hdiv]; ring
      _ ≤ 2 * ‖⟪e, b⟫_ℂ‖ := mul_le_mul_of_nonneg_right
          (div_le_self zero_le_two hnorm_ge) (norm_nonneg _)
      _ ≤ 2 * ‖u - e‖ := mul_le_mul_of_nonneg_left heb_le zero_le_two
  have hStep2 : ‖householderCLM e b - b‖ ≤ 2 * ‖u - e‖ := by
    rw [householderCLM_apply, he, one_pow, div_one, sub_sub_cancel_left, norm_neg, norm_smul,
      norm_smul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left heb_le zero_le_two
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hIso : ‖householderCLM e (householderCLM (w + e) b - b)‖ =
      ‖householderCLM (w + e) b - b‖ := by
    have h1 := householderCLM_inner_eq he_ne (householderCLM (w + e) b - b)
      (householderCLM (w + e) b - b)
    have h2 : ‖householderCLM e (householderCLM (w + e) b - b)‖ ^ 2 =
        ‖householderCLM (w + e) b - b‖ ^ 2 := by
      have hr := congrArg Complex.re h1
      simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] using hr
    nlinarith [norm_nonneg (householderCLM e (householderCLM (w + e) b - b)),
      norm_nonneg (householderCLM (w + e) b - b)]
  change ‖householderCLM e (householderCLM (w + e) (phaseAlignCLM u e b)) - b‖ ≤ 4 * ‖u - e‖
  rw [hV1]
  have htri : householderCLM e (householderCLM (w + e) b) - b =
      householderCLM e (householderCLM (w + e) b - b) + (householderCLM e b - b) := by
    rw [map_sub]; abel
  rw [htri]
  calc ‖householderCLM e (householderCLM (w + e) b - b) + (householderCLM e b - b)‖
      ≤ ‖householderCLM e (householderCLM (w + e) b - b)‖ + ‖householderCLM e b - b‖ :=
        norm_add_le _ _
    _ = ‖householderCLM (w + e) b - b‖ + ‖householderCLM e b - b‖ := by rw [hIso]
    _ ≤ 2 * ‖u - e‖ + 2 * ‖u - e‖ := add_le_add hStep1 hStep2
    _ = 4 * ‖u - e‖ := by ring

private lemma continuous_householderCLM_comp {X : Type*} [TopologicalSpace X] {N : ℕ}
    {v : X → EuclideanSpace ℂ (Fin N)} (hv : Continuous v) (hne : ∀ x, v x ≠ 0) :
    Continuous (fun x ↦ householderCLM (v x)) :=
  continuous_const.sub ((Complex.continuous_ofReal.comp
    (continuous_const.div (hv.norm.pow 2)
      (fun x ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne x))))).smul
    ((continuous_rankOneCLM N).comp (hv.prodMk hv)))

private lemma continuous_unitarySendTo_comp {X : Type*} [TopologicalSpace X] {N : ℕ}
    {u e : X → EuclideanSpace ℂ (Fin N)} (hu : Continuous u) (he : Continuous e)
    (hUnitU : ∀ x, ‖u x‖ = 1) (hUnitE : ∀ x, ‖e x‖ = 1) (hDist : ∀ x, ‖u x - e x‖ < 1) :
    Continuous (fun x : X ↦ unitarySendTo (u x) (e x)) := by
  have hInn : Continuous (fun x ↦ ⟪u x, e x⟫_ℂ) := hu.inner he
  have hNormInn : Continuous (fun x ↦ ‖⟪u x, e x⟫_ℂ‖) := hInn.norm
  have hNormInn_ne : ∀ x, ((‖⟪u x, e x⟫_ℂ‖ : ℝ) : ℂ) ≠ 0 := fun x ↦ by
    have hgt := norm_inner_gt_half_of_dist_lt_one (hUnitU x) (hUnitE x) (hDist x)
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hα : Continuous (fun x ↦ ⟪u x, e x⟫_ℂ / ((‖⟪u x, e x⟫_ℂ‖ : ℝ) : ℂ)) :=
    hInn.div (Complex.continuous_ofReal.comp hNormInn) hNormInn_ne
  have hw : Continuous (fun x ↦ (⟪u x, e x⟫_ℂ / ((‖⟪u x, e x⟫_ℂ‖ : ℝ) : ℂ)) • u x) :=
    hα.smul hu
  have hV1 : Continuous (fun x ↦ phaseAlignCLM (u x) (e x)) :=
    continuous_const.add ((hα.sub continuous_const).smul
      ((continuous_rankOneCLM N).comp (hu.prodMk hu)))
  have hHwe : Continuous (fun x ↦ householderCLM
      ((⟪u x, e x⟫_ℂ / ((‖⟪u x, e x⟫_ℂ‖ : ℝ) : ℂ)) • u x + e x)) :=
    continuous_householderCLM_comp (hw.add he) (fun x ↦
      (unitarySendTo_norm_w_add_e_pos (hUnitU x) (hUnitE x) (hDist x)).2.2.2)
  have hHe : Continuous (fun x ↦ householderCLM (e x)) :=
    continuous_householderCLM_comp he (fun x ↦ norm_ne_zero_iff.mp (by rw [hUnitE x]; norm_num))
  exact continuous_clm_comp hHe (continuous_clm_comp hHwe hV1)

/-- Normalized linear interpolation `p_t(u, e) = ((1-t) u + t e) / ‖(1-t) u + t e‖`. -/
private def unitPath {N : ℕ} (t : I) (u e : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  let v := ((1 - (t : ℝ) : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • e
  ((‖v‖⁻¹ : ℝ) : ℂ) • v

private lemma unitPath_props {N : ℕ} (t : I) {u e : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hd : ‖u - e‖ < 1) :
    let v := ((1 - (t : ℝ) : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • e
    0 < ‖v‖ ∧ ‖unitPath t u e‖ = 1 ∧ ‖u - unitPath t u e‖ < 1 := by
  intro v
  have hre : (1 / 2 : ℝ) < (⟪u, e⟫_ℂ).re := re_inner_gt_half_of_dist_lt_one hu he hd
  have hreV : (1 / 2 : ℝ) < (⟪u, v⟫_ℂ).re := by
    have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
    have hEq : (⟪u, v⟫_ℂ).re = (1 - (t : ℝ)) + (t : ℝ) * (⟪u, e⟫_ℂ).re := by
      simp only [v, inner_add_right, inner_smul_right, huu, mul_one, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hEq]
    by_cases ht : (t : ℝ) = 0
    · rw [ht]; norm_num
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      nlinarith [t.2.2]
  have hv_le : ‖v‖ ≤ 1 := by
    calc ‖v‖ ≤ ‖((1 - (t : ℝ) : ℝ) : ℂ) • u‖ + ‖((t : ℝ) : ℂ) • e‖ := norm_add_le _ _
      _ = (1 - (t : ℝ)) + (t : ℝ) := by
          rw [norm_smul, norm_smul, hu, he, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [t.2.2]), Real.norm_of_nonneg t.2.1]
      _ = 1 := by ring
  have hv_pos : 0 < ‖v‖ := by
    have h1 : (⟪u, v⟫_ℂ).re ≤ ‖u‖ * ‖v‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm u v)
    rw [hu, one_mul] at h1; linarith
  have hp_norm : ‖unitPath t u e‖ = 1 := by
    change ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have hreP : (1 / 2 : ℝ) < (⟪u, unitPath t u e⟫_ℂ).re := by
    have hEq : (⟪u, unitPath t u e⟫_ℂ).re = ‖v‖⁻¹ * (⟪u, v⟫_ℂ).re := by
      change (⟪u, ((‖v‖⁻¹ : ℝ) : ℂ) • v⟫_ℂ).re = ‖v‖⁻¹ * (⟪u, v⟫_ℂ).re
      rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hEq]
    have hinv : (1 : ℝ) ≤ ‖v‖⁻¹ := (one_le_inv₀ hv_pos).mpr hv_le
    nlinarith
  have hp_dist : ‖u - unitPath t u e‖ < 1 := by
    have hsq : ‖u - unitPath t u e‖ ^ 2 = 2 - 2 * (⟪u, unitPath t u e⟫_ℂ).re := by
      have h0 := norm_sub_sq (𝕜 := ℂ) u (unitPath t u e)
      rw [hu, hp_norm, RCLike.re_to_complex] at h0; linarith
    have hlt : ‖u - unitPath t u e‖ ^ 2 < 1 := by linarith
    nlinarith [norm_nonneg (u - unitPath t u e)]
  exact ⟨hv_pos, hp_norm, hp_dist⟩

private lemma unitPath_zero {N : ℕ} {u e : EuclideanSpace ℂ (Fin N)} (hu : ‖u‖ = 1) :
    unitPath 0 u e = u := by
  simp [unitPath, hu]

private lemma unitPath_one {N : ℕ} {u e : EuclideanSpace ℂ (Fin N)} (he : ‖e‖ = 1) :
    unitPath 1 u e = e := by
  simp [unitPath, he]

private lemma unitPath_self {N : ℕ} (t : I) {e : EuclideanSpace ℂ (Fin N)} (he : ‖e‖ = 1) :
    unitPath t e e = e := by
  have hv : ((1 - (t : ℝ) : ℝ) : ℂ) • e + ((t : ℝ) : ℂ) • e = e := by
    rw [← add_smul, ← Complex.ofReal_add]; simp
  change ((‖((1 - (t : ℝ) : ℝ) : ℂ) • e + ((t : ℝ) : ℂ) • e‖⁻¹ : ℝ) : ℂ) •
    (((1 - (t : ℝ) : ℝ) : ℂ) • e + ((t : ℝ) : ℂ) • e) = e
  rw [hv, he]; simp

private lemma continuous_unitPath_comp {X : Type*} [TopologicalSpace X] {N : ℕ}
    {u : X → EuclideanSpace ℂ (Fin N)} (hu : Continuous u) (e : EuclideanSpace ℂ (Fin N))
    (hUnitU : ∀ x, ‖u x‖ = 1) (he : ‖e‖ = 1) (hDist : ∀ x, ‖u x - e‖ < 1) :
    Continuous (fun p : I × X ↦ unitPath p.1 (u p.2) e) := by
  have hv : Continuous (fun p : I × X ↦
      ((1 - (p.1 : ℝ) : ℝ) : ℂ) • u p.2 + ((p.1 : ℝ) : ℂ) • e) :=
    ((Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).smul
        (hu.comp continuous_snd)).add
      ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst)).smul continuous_const)
  have hne : ∀ p : I × X,
      ‖((1 - (p.1 : ℝ) : ℝ) : ℂ) • u p.2 + ((p.1 : ℝ) : ℂ) • e‖ ≠ 0 := fun p ↦
    (unitPath_props p.1 (hUnitU p.2) he (hDist p.2)).1.ne'
  exact (Complex.continuous_ofReal.comp (hv.norm.inv₀ hne)).smul hv

private lemma continuous_unitarySendTo_unitPath {X : Type*} [TopologicalSpace X] {N : ℕ}
    {u : X → EuclideanSpace ℂ (Fin N)} (hu : Continuous u) (e : EuclideanSpace ℂ (Fin N))
    (hUnitU : ∀ x, ‖u x‖ = 1) (he : ‖e‖ = 1) (hDist : ∀ x, ‖u x - e‖ < 1) :
    Continuous (fun p : I × X ↦ unitarySendTo (u p.2) (unitPath p.1 (u p.2) e)) :=
  continuous_unitarySendTo_comp (hu.comp continuous_snd)
    (continuous_unitPath_comp hu e hUnitU he hDist)
    (fun p ↦ hUnitU p.2)
    (fun p ↦ (unitPath_props p.1 (hUnitU p.2) he (hDist p.2)).2.1)
    (fun p ↦ (unitPath_props p.1 (hUnitU p.2) he (hDist p.2)).2.2)

private lemma continuous_eval_at_one {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : I → X → E →L[ℂ] E} (hU : Continuous fun p : I × X ↦ U p.1 p.2)
    {v : X → E} (hv : Continuous v) :
    Continuous (fun x : X ↦ U 1 x (v x)) :=
  (hU.comp (continuous_const.prodMk continuous_id)).clm_apply hv

private lemma continuous_concat_clm {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U1 U2 : I → X → E →L[ℂ] E}
    (hU1 : Continuous fun p : I × X ↦ U1 p.1 p.2)
    (hU2 : Continuous fun p : I × X ↦ U2 p.1 p.2) :
    Continuous (fun p : I × X ↦
      (U2 (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1)) p.2).comp
        (U1 (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ))) p.2)) := by
  have ht1 : Continuous (fun p : I × X ↦ projIcc 0 1 zero_le_one (2 * (p.1 : ℝ))) :=
    continuous_projIcc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
  have ht2 : Continuous (fun p : I × X ↦ projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1)) :=
    continuous_projIcc.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
  exact continuous_clm_comp (hU2.comp (ht2.prodMk continuous_snd))
    (hU1.comp (ht1.prodMk continuous_snd))

end UnitaryReflection

/-! ### 2. `NDRPair (range (buStep n))` and Homotopy Extension Property -/

section BuStepNDR

private def buLastIdx (n : ℕ) : Fin (2 * (n + 1)) := ⟨2 * n + 1, by omega⟩

private def buE0 (n : ℕ) : EuclideanSpace ℂ (Fin (2 * (n + 1))) :=
  WithLp.toLp 2 (Pi.single (0 : Fin (2 * (n + 1))) (1 : ℂ))

private def buELast (n : ℕ) : EuclideanSpace ℂ (Fin (2 * (n + 1))) :=
  WithLp.toLp 2 (Pi.single (buLastIdx n) (1 : ℂ))

private lemma norm_buE0 (n : ℕ) : ‖buE0 n‖ = 1 := by
  have hsq : ‖buE0 n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (0 : Fin (2 * (n + 1)))]
    · simp [buE0]
    · intro i _ hi; simp [buE0, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg (buE0 n)]

private lemma norm_buELast (n : ℕ) : ‖buELast n‖ = 1 := by
  have hsq : ‖buELast n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (buLastIdx n)]
    · simp [buELast]
    · intro i _ hi; simp [buELast, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg (buELast n)]

private lemma inner_buE0_buELast (n : ℕ) : ⟪buE0 n, buELast n⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : (0 : Fin (2 * (n + 1))) ≠ buLastIdx n := by
    intro h; have := congrArg Fin.val h; simp [buLastIdx] at this
  by_cases hi : i = 0
  · subst hi; simp [buE0, buELast, hne]
  · simp [buE0, hi]

private lemma starProjection_eq_zero_of_mem_orth {N : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin N))) {x : EuclideanSpace ℂ (Fin N)} (hx : x ∈ Sᗮ) :
    S.starProjection x = 0 :=
  Submodule.eq_starProjection_of_mem_orthogonal' S.zero_mem hx (zero_add x).symm

private lemma mem_range_buStep_iff (n : ℕ) (W : buStage (n + 1)) :
    W ∈ range (buStep n) ↔ buE0 n ∈ W.toEuclidean ∧ buELast n ∈ W.toEuclideanᗮ := by
  constructor
  · rintro ⟨V, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [finiteGrassmannian.mem_toEuclidean]
      change Pi.single (0 : Fin (2 * (n + 1))) (1 : ℂ) ∈
        (ambientStabilization (rankStabilization V)).1
      rw [mem_ambientStabilization, mem_rankStabilization]
      refine ⟨?_, ?_⟩
      · convert V.1.zero_mem using 1
        ext i; simp [Fin.tail, Fin.init]
      · simp [Fin.ext_iff]
    · rw [Submodule.mem_orthogonal]
      intro v hv
      have hv' := (mem_ambientStabilization _ _).mp (finiteGrassmannian.mem_toEuclidean.mp hv)
      have hlast : v.ofLp (buLastIdx n) = 0 := hv'.2
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = buLastIdx n
      · subst hi; simp [buELast, hlast]
      · simp [buELast, hi]
  · rintro ⟨h0, hL⟩
    have hLast0 : ∀ v ∈ W.1, v (buLastIdx n) = 0 := fun v hv ↦ by
      have horth := (Submodule.mem_orthogonal _ _).mp hL (WithLp.toLp 2 v)
        (finiteGrassmannian.mem_toEuclidean.mpr hv)
      rw [PiLp.inner_apply, Finset.sum_eq_single (buLastIdx n)] at horth
      · simpa [buELast] using horth
      · intro i _ hi; simp [buELast, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    let W_amb : finiteGrassmannian ℂ (n + 1) (2 * n + 1) :=
      ⟨W.1.map (LinearMap.funLeft ℂ ℂ Fin.castSucc), by
        have hInj : Function.Injective
            ((LinearMap.funLeft ℂ ℂ Fin.castSucc).domRestrict W.1) := by
          intro a b hab
          apply Subtype.ext; ext i
          cases i using Fin.lastCases with
          | last => exact (hLast0 a.1 a.2).trans (hLast0 b.1 b.2).symm
          | cast j => exact congrFun hab j
        have hRg : W.1.map (LinearMap.funLeft ℂ ℂ Fin.castSucc) =
            LinearMap.range ((LinearMap.funLeft ℂ ℂ Fin.castSucc).domRestrict W.1) := by
          ext w; simp [Submodule.mem_map]
        exact hRg ▸ (LinearMap.finrank_range_of_inj hInj).trans W.2⟩
    have hAmbEq : ambientStabilization W_amb = W := by
      apply Subtype.ext; apply Submodule.ext; intro v
      rw [mem_ambientStabilization]
      constructor
      · rintro ⟨⟨w, hw, hwf⟩, hvl⟩
        have hEq : v = w := funext fun i ↦ by
          cases i using Fin.lastCases with
          | last => exact hvl.trans (hLast0 w hw).symm
          | cast j => exact (congrFun hwf j).symm
        exact hEq ▸ hw
      · intro hv
        exact ⟨⟨v, hv, rfl⟩, hLast0 v hv⟩
    have h0_amb : Pi.single (0 : Fin (2 * n + 1)) (1 : ℂ) ∈ W_amb.1 := by
      refine ⟨Pi.single (0 : Fin (2 * (n + 1))) (1 : ℂ),
        finiteGrassmannian.mem_toEuclidean.mp h0, funext fun j ↦ ?_⟩
      by_cases hj : j = 0
      · subst hj; simp [LinearMap.funLeft]
      · have hne : j.castSucc ≠ (0 : Fin (2 * n + 2)) := fun h ↦
          hj (Fin.castSucc_eq_zero_iff.mp h)
        simp [LinearMap.funLeft, hj, hne]
    obtain ⟨V, hV⟩ := (mem_range_rankStabilization W_amb).mpr h0_amb
    exact ⟨V, by change ambientStabilization (rankStabilization V) = W; rw [hV, hAmbEq]⟩

/-- Unitary action `U • W` on `finiteGrassmannian ℂ r N` by an inner-product-preserving operator
`U` on `EuclideanSpace ℂ (Fin N)`. -/
private def grassmannActCLM {r N : ℕ}
    (U : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (hIso : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) (W : finiteGrassmannian ℂ r N) :
    finiteGrassmannian ℂ r N :=
  ⟨(W.toEuclidean.map U.toLinearMap).map (WithLp.linearEquiv 2 ℂ _).toLinearMap, by
    rw [LinearEquiv.finrank_map_eq]
    have hInj : Function.Injective (U.toLinearMap.domRestrict W.toEuclidean) := by
      intro a b hab
      have h0 : U (a.1 - b.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hab
      have hn : ⟪a.1 - b.1, a.1 - b.1⟫_ℂ = 0 := by rw [← hIso, h0, inner_zero_left]
      exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hn))
    have hRg : W.toEuclidean.map U.toLinearMap =
        LinearMap.range (U.toLinearMap.domRestrict W.toEuclidean) := by
      ext w; simp [Submodule.mem_map]
    exact hRg ▸ (LinearMap.finrank_range_of_inj hInj).trans (finrank_toEuclidean W)⟩

private lemma toEuclidean_grassmannActCLM {r N : ℕ}
    (U : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (hIso : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) (W : finiteGrassmannian ℂ r N) :
    (grassmannActCLM U hIso W).toEuclidean = W.toEuclidean.map U.toLinearMap := by
  ext x; simp only [finiteGrassmannian.mem_toEuclidean, grassmannActCLM, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ (WithLp.ofLp_injective (p := 2) hxy) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma starProjection_grassmannActCLM {r N : ℕ}
    (U : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (hIso : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) (W : finiteGrassmannian ℂ r N) :
    (grassmannActCLM U hIso W).toEuclidean.starProjection =
      (U.comp W.toEuclidean.starProjection).comp
        (ContinuousLinearMap.adjoint (U.comp W.toEuclidean.starProjection)) := by
  rw [toEuclidean_grassmannActCLM]
  let T := U.comp W.toEuclidean.starProjection
  apply ContinuousLinearMap.ext; intro w
  have hTmem : T ((ContinuousLinearMap.adjoint T) w) ∈ W.toEuclidean.map U.toLinearMap :=
    ⟨W.toEuclidean.starProjection ((ContinuousLinearMap.adjoint T) w),
      Submodule.starProjection_apply_mem _ _, rfl⟩
  have hOrth : w - T ((ContinuousLinearMap.adjoint T) w) ∈ (W.toEuclidean.map U.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro x hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left T]
    have hTv : (ContinuousLinearMap.adjoint T) (U v) = v := by
      apply ext_inner_right ℂ; intro z
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪U v, U (W.toEuclidean.starProjection z)⟫_ℂ = ⟪v, z⟫_ℂ
      rw [hIso]
      have horth := (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal z) v hv
      rw [inner_sub_right, sub_eq_zero] at horth
      exact horth.symm
    have hTTv : T v = U v := by
      change U (W.toEuclidean.starProjection v) = U v
      rw [Submodule.starProjection_eq_self_iff.mpr hv]
    change ⟪U v, w⟫_ℂ - ⟪(ContinuousLinearMap.adjoint T) (U v),
      (ContinuousLinearMap.adjoint T) w⟫_ℂ = 0
    rw [hTv, ContinuousLinearMap.adjoint_inner_right, hTTv, sub_self]
  exact Submodule.eq_starProjection_of_mem_orthogonal' hTmem hOrth (by
    change w = T ((ContinuousLinearMap.adjoint T) w) +
      (w - T ((ContinuousLinearMap.adjoint T) w)); abel)

private lemma continuous_grassmannActCLM {X : Type*} [TopologicalSpace X] {r N : ℕ}
    (U : X → EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) (hU : Continuous U)
    (hIso : ∀ x a b, ⟪U x a, U x b⟫_ℂ = ⟪a, b⟫_ℂ)
    (W : X → finiteGrassmannian ℂ r N) (hW : Continuous W) :
    Continuous (fun x : X ↦ grassmannActCLM (U x) (hIso x) (W x)) := by
  refine (isClosedEmbedding_starProjection_toEuclidean r N).continuous_iff.mpr ?_
  have hP : Continuous (fun x ↦ (W x).toEuclidean.starProjection) :=
    continuous_starProjection_toEuclidean.comp hW
  have hT : Continuous (fun x ↦ (U x).comp (W x).toEuclidean.starProjection) :=
    continuous_clm_comp hU hP
  have hAdj : Continuous (fun x ↦ ContinuousLinearMap.adjoint
      ((U x).comp (W x).toEuclidean.starProjection)) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin N))
      (F := EuclideanSpace ℂ (Fin N))).continuous.comp hT
  exact (continuous_clm_comp hT hAdj).congr fun x ↦ (starProjection_grassmannActCLM _ _ _).symm

private lemma norm_unitize_sub_le {N : ℕ} (e w : EuclideanSpace ℂ (Fin N))
    (he : ‖e‖ = 1) (h : ‖e - w‖ < 1 / 2) :
    0 < ‖w‖ ∧ ‖((‖w‖⁻¹ : ℝ) : ℂ) • w - e‖ ≤ 2 * ‖e - w‖ := by
  have hw_ge : 1 / 2 < ‖w‖ := by
    have h1 := norm_sub_norm_le e w
    rw [he] at h1; linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  refine ⟨hw_pos, ?_⟩
  have hdiff : ((‖w‖⁻¹ : ℝ) : ℂ) • w - e =
      (((‖w‖⁻¹ - 1 : ℝ) : ℂ) • w) - (e - w) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
  rw [hdiff]
  have h1 : ‖(((‖w‖⁻¹ - 1 : ℝ) : ℂ) • w)‖ = |1 - ‖w‖| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      show |‖w‖⁻¹ - 1| * ‖w‖ = |(‖w‖⁻¹ - 1) * ‖w‖| from by
        rw [abs_mul, abs_of_pos hw_pos],
      sub_mul, inv_mul_cancel₀ hw_pos.ne', one_mul]
  have h2 : |1 - ‖w‖| ≤ ‖e - w‖ := by
    rw [← he]; exact abs_norm_sub_norm_le e w
  have h3 := norm_sub_le (((‖w‖⁻¹ - 1 : ℝ) : ℂ) • w) (e - w)
  linarith

private def buDist (n : ℕ) (W : buStage (n + 1)) : ℝ :=
  ‖buE0 n - W.toEuclidean.starProjection (buE0 n)‖ +
    ‖W.toEuclidean.starProjection (buELast n)‖

private lemma continuous_buDist (n : ℕ) : Continuous (buDist n) :=
  (continuous_const.sub
    (continuous_starProjection_toEuclidean.clm_apply continuous_const)).norm.add
    (continuous_starProjection_toEuclidean.clm_apply continuous_const).norm

private def buControlF (n : ℕ) : C(buStage (n + 1), I) :=
  ⟨fun W ↦ projIcc 0 1 zero_le_one (16 * buDist n W),
    continuous_projIcc.comp (continuous_const.mul (continuous_buDist n))⟩

private def buNbhd (n : ℕ) : Set (buStage (n + 1)) := {W | 16 * buDist n W < 1}

private lemma buControlF_eq_zero_iff (n : ℕ) (W : buStage (n + 1)) :
    buControlF n W = 0 ↔ W ∈ range (buStep n) := by
  rw [← Subtype.coe_inj, Icc.coe_zero]
  change (projIcc 0 1 zero_le_one (16 * buDist n W) : ℝ) = 0 ↔ W ∈ range (buStep n)
  have hgn : 0 ≤ buDist n W := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Set.coe_projIcc, max_eq_right (le_min zero_le_one (by linarith)), min_eq_iff]
  constructor
  · intro h
    have hg0 : buDist n W = 0 := by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have h1 : ‖buE0 n - W.toEuclidean.starProjection (buE0 n)‖ = 0 := by
      have := norm_nonneg (W.toEuclidean.starProjection (buELast n))
      have := norm_nonneg (buE0 n - W.toEuclidean.starProjection (buE0 n))
      unfold buDist at hg0; linarith
    have h2 : ‖W.toEuclidean.starProjection (buELast n)‖ = 0 := by
      have := norm_nonneg (buE0 n - W.toEuclidean.starProjection (buE0 n))
      have := norm_nonneg (W.toEuclidean.starProjection (buELast n))
      unfold buDist at hg0; linarith
    rw [mem_range_buStep_iff]
    refine ⟨?_, ?_⟩
    · have hEq : W.toEuclidean.starProjection (buE0 n) = buE0 n :=
        (sub_eq_zero.mp (norm_eq_zero.mp h1)).symm
      rw [← hEq]; exact Submodule.starProjection_apply_mem _ _
    · have h0 : W.toEuclidean.starProjection (buELast n) = 0 := norm_eq_zero.mp h2
      rw [Submodule.mem_orthogonal]; intro v hv
      have horth := (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal (buELast n)) v hv
      rwa [h0, sub_zero] at horth
  · intro hA
    rw [mem_range_buStep_iff] at hA
    have h1 : W.toEuclidean.starProjection (buE0 n) = buE0 n :=
      Submodule.starProjection_eq_self_iff.mpr hA.1
    have h2 : W.toEuclidean.starProjection (buELast n) = 0 :=
      starProjection_eq_zero_of_mem_orth _ hA.2
    right; refine ⟨by simp [buDist, h1, h2], by simp [buDist, h1, h2]⟩

private lemma buNbhd_bounds (n : ℕ) (W : buNbhd n) :
    ‖buE0 n - W.1.toEuclidean.starProjection (buE0 n)‖ < 1 / 16 ∧
      ‖W.1.toEuclidean.starProjection (buELast n)‖ < 1 / 16 := by
  have hlt : 16 * buDist n W.1 < 1 := W.2
  have h1 := norm_nonneg (buE0 n - W.1.toEuclidean.starProjection (buE0 n))
  have h2 := norm_nonneg (W.1.toEuclidean.starProjection (buELast n))
  unfold buDist at hlt
  exact ⟨by linarith, by linarith⟩

private def buVecA (n : ℕ) (W : buNbhd n) : EuclideanSpace ℂ (Fin (2 * (n + 1))) :=
  let w := W.1.toEuclidean.starProjection (buE0 n)
  ((‖w‖⁻¹ : ℝ) : ℂ) • w

private def buVecB (n : ℕ) (W : buNbhd n) : EuclideanSpace ℂ (Fin (2 * (n + 1))) :=
  let w := buELast n - W.1.toEuclidean.starProjection (buELast n)
  ((‖w‖⁻¹ : ℝ) : ℂ) • w

private lemma buVecA_props (n : ℕ) (W : buNbhd n) :
    buVecA n W ∈ W.1.toEuclidean ∧ ‖buVecA n W‖ = 1 ∧ ‖buVecA n W - buE0 n‖ < 1 / 8 := by
  have h1 := (buNbhd_bounds n W).1
  obtain ⟨hpos, hle⟩ := norm_unitize_sub_le (buE0 n) (W.1.toEuclidean.starProjection (buE0 n))
    (norm_buE0 n) (by linarith)
  refine ⟨Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _), ?_, by
    change ‖((‖W.1.toEuclidean.starProjection (buE0 n)‖⁻¹ : ℝ) : ℂ) •
      W.1.toEuclidean.starProjection (buE0 n) - buE0 n‖ < 1 / 8; linarith⟩
  change ‖((‖W.1.toEuclidean.starProjection (buE0 n)‖⁻¹ : ℝ) : ℂ) •
    W.1.toEuclidean.starProjection (buE0 n)‖ = 1
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

private lemma buVecB_props (n : ℕ) (W : buNbhd n) :
    buVecB n W ∈ W.1.toEuclideanᗮ ∧ ‖buVecB n W‖ = 1 ∧ ‖buVecB n W - buELast n‖ < 1 / 8 := by
  have h2 := (buNbhd_bounds n W).2
  have hsub : ‖buELast n - (buELast n - W.1.toEuclidean.starProjection (buELast n))‖ < 1 / 16 := by
    simpa [sub_sub_cancel] using h2
  obtain ⟨hpos, hle⟩ := norm_unitize_sub_le (buELast n)
    (buELast n - W.1.toEuclidean.starProjection (buELast n)) (norm_buELast n) (by linarith)
  refine ⟨Submodule.smul_mem _ _ (Submodule.sub_starProjection_mem_orthogonal (buELast n)), ?_, by
    change ‖((‖buELast n - W.1.toEuclidean.starProjection (buELast n)‖⁻¹ : ℝ) : ℂ) •
      (buELast n - W.1.toEuclidean.starProjection (buELast n)) - buELast n‖ < 1 / 8; linarith⟩
  change ‖((‖buELast n - W.1.toEuclidean.starProjection (buELast n)‖⁻¹ : ℝ) : ℂ) •
    (buELast n - W.1.toEuclidean.starProjection (buELast n))‖ = 1
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

private lemma continuous_buVecA (n : ℕ) : Continuous (buVecA n) := by
  have hw : Continuous (fun W : buNbhd n ↦ W.1.toEuclidean.starProjection (buE0 n)) :=
    (continuous_starProjection_toEuclidean.comp continuous_subtype_val).clm_apply continuous_const
  have hne : ∀ W : buNbhd n, ‖W.1.toEuclidean.starProjection (buE0 n)‖ ≠ 0 := fun W ↦
    (norm_unitize_sub_le (buE0 n) (W.1.toEuclidean.starProjection (buE0 n))
      (norm_buE0 n) (by linarith [(buNbhd_bounds n W).1])).1.ne'
  exact (Complex.continuous_ofReal.comp (hw.norm.inv₀ hne)).smul hw

private lemma continuous_buVecB (n : ℕ) : Continuous (buVecB n) := by
  have hw : Continuous (fun W : buNbhd n ↦
      buELast n - W.1.toEuclidean.starProjection (buELast n)) :=
    continuous_const.sub
      ((continuous_starProjection_toEuclidean.comp continuous_subtype_val).clm_apply
        continuous_const)
  have hne : ∀ W : buNbhd n, ‖buELast n - W.1.toEuclidean.starProjection (buELast n)‖ ≠ 0 :=
    fun W ↦ by
      have hsub : ‖buELast n - (buELast n - W.1.toEuclidean.starProjection (buELast n))‖ < 1 / 2 :=
        by simpa [sub_sub_cancel] using (buNbhd_bounds n W).2.trans (by norm_num)
      exact (norm_unitize_sub_le (buELast n) _ (norm_buELast n) hsub).1.ne'
  exact (Complex.continuous_ofReal.comp (hw.norm.inv₀ hne)).smul hw

private def buStepU1 (n : ℕ) (s : I) (W : buNbhd n) :
    EuclideanSpace ℂ (Fin (2 * (n + 1))) →L[ℂ] EuclideanSpace ℂ (Fin (2 * (n + 1))) :=
  unitarySendTo (buVecA n W) (unitPath s (buVecA n W) (buE0 n))

private lemma buStepU1_iso (n : ℕ) (s : I) (W : buNbhd n)
    (x y : EuclideanSpace ℂ (Fin (2 * (n + 1)))) :
    ⟪buStepU1 n s W x, buStepU1 n s W y⟫_ℂ = ⟪x, y⟫_ℂ := by
  obtain ⟨_, ha1, haD⟩ := buVecA_props n W
  obtain ⟨_, hp1, hpD⟩ := unitPath_props s ha1 (norm_buE0 n) (by linarith)
  exact unitarySendTo_inner_eq ha1 hp1 hpD x y

private lemma continuous_buStepU1 (n : ℕ) :
    Continuous (fun p : I × buNbhd n ↦ buStepU1 n p.1 p.2) :=
  continuous_unitarySendTo_unitPath (continuous_buVecA n) (buE0 n)
    (fun W ↦ (buVecA_props n W).2.1) (norm_buE0 n)
    (fun W ↦ by linarith [(buVecA_props n W).2.2])

private def buVecB' (n : ℕ) (W : buNbhd n) : EuclideanSpace ℂ (Fin (2 * (n + 1))) :=
  buStepU1 n 1 W (buVecB n W)

private lemma buVecB'_props (n : ℕ) (W : buNbhd n) :
    ‖buVecB' n W‖ = 1 ∧ ‖buVecB' n W - buELast n‖ < 1 ∧ ⟪buE0 n, buVecB' n W⟫_ℂ = 0 := by
  obtain ⟨haM, ha1, haD⟩ := buVecA_props n W
  obtain ⟨hbM, hb1, hbD⟩ := buVecB_props n W
  have hab : ⟪buVecA n W, buVecB n W⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hbM _ haM
  have hU1_eq : buStepU1 n 1 W = unitarySendTo (buVecA n W) (buE0 n) := by
    simp only [buStepU1, unitPath_one (norm_buE0 n)]
  have hb'1 : ‖buVecB' n W‖ = 1 := by
    have hsq : ‖buVecB' n W‖ ^ 2 = 1 := by
      have h := buStepU1_iso n 1 W (buVecB n W) (buVecB n W)
      have hr := congrArg Complex.re h
      simpa only [buVecB', inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
        ← Complex.ofReal_pow, Complex.ofReal_re, hb1, one_pow] using hr
    nlinarith [norm_nonneg (buVecB' n W)]
  have hb'D : ‖buVecB' n W - buELast n‖ < 1 := by
    have hstep : ‖buVecB' n W - buVecB n W‖ ≤ 4 * ‖buVecA n W - buE0 n‖ := by
      change ‖buStepU1 n 1 W (buVecB n W) - buVecB n W‖ ≤ _; rw [hU1_eq]
      exact norm_unitarySendTo_sub_of_orth_fst ha1 (norm_buE0 n) hb1 (by linarith) hab
    calc ‖buVecB' n W - buELast n‖
        = ‖(buVecB' n W - buVecB n W) + (buVecB n W - buELast n)‖ := by abel_nf
      _ ≤ ‖buVecB' n W - buVecB n W‖ + ‖buVecB n W - buELast n‖ := norm_add_le _ _
      _ < 1 := by linarith
  have horth : ⟪buE0 n, buVecB' n W⟫_ℂ = 0 := by
    have he0 : buStepU1 n 1 W (buVecA n W) = buE0 n := by
      rw [hU1_eq]; exact unitarySendTo_apply_self ha1 (norm_buE0 n) (by linarith)
    rw [← he0, buVecB', buStepU1_iso n 1 W (buVecA n W) (buVecB n W), hab]
  exact ⟨hb'1, hb'D, horth⟩

private lemma continuous_buVecB' (n : ℕ) : Continuous (buVecB' n) :=
  continuous_eval_at_one (continuous_buStepU1 n) (continuous_buVecB n)

private def buStepU2 (n : ℕ) (s : I) (W : buNbhd n) :
    EuclideanSpace ℂ (Fin (2 * (n + 1))) →L[ℂ] EuclideanSpace ℂ (Fin (2 * (n + 1))) :=
  unitarySendTo (buVecB' n W) (unitPath s (buVecB' n W) (buELast n))

private lemma buStepU2_iso (n : ℕ) (s : I) (W : buNbhd n)
    (x y : EuclideanSpace ℂ (Fin (2 * (n + 1)))) :
    ⟪buStepU2 n s W x, buStepU2 n s W y⟫_ℂ = ⟪x, y⟫_ℂ := by
  obtain ⟨hb'1, hb'D, _⟩ := buVecB'_props n W
  obtain ⟨_, hp1, hpD⟩ := unitPath_props s hb'1 (norm_buELast n) hb'D
  exact unitarySendTo_inner_eq hb'1 hp1 hpD x y

private lemma continuous_buStepU2 (n : ℕ) :
    Continuous (fun p : I × buNbhd n ↦ buStepU2 n p.1 p.2) :=
  continuous_unitarySendTo_unitPath (continuous_buVecB' n) (buELast n)
    (fun W ↦ (buVecB'_props n W).1) (norm_buELast n) (fun W ↦ (buVecB'_props n W).2.1)

private def buStepUall (n : ℕ) (t : I) (W : buNbhd n) :
    EuclideanSpace ℂ (Fin (2 * (n + 1))) →L[ℂ] EuclideanSpace ℂ (Fin (2 * (n + 1))) :=
  (buStepU2 n (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) W).comp
    (buStepU1 n (projIcc 0 1 zero_le_one (2 * (t : ℝ))) W)

private lemma clm_toLinearMap_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (T : E →L[ℂ] E) (v : E) : T.toLinearMap v = T v := rfl

private lemma buStepUall_eq (n : ℕ) (t : I) (W : buNbhd n) :
    buStepUall n t W =
      (buStepU2 n (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) W).comp
        (buStepU1 n (projIcc 0 1 zero_le_one (2 * (t : ℝ))) W) := rfl

private lemma buStepUall_apply (n : ℕ) (t : I) (W : buNbhd n)
    (v : EuclideanSpace ℂ (Fin (2 * (n + 1)))) :
    buStepUall n t W v =
      buStepU2 n (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) W
        (buStepU1 n (projIcc 0 1 zero_le_one (2 * (t : ℝ))) W v) := by
  rw [buStepUall_eq, ContinuousLinearMap.comp_apply]

private lemma buStepUall_iso (n : ℕ) (t : I) (W : buNbhd n)
    (x y : EuclideanSpace ℂ (Fin (2 * (n + 1)))) :
    ⟪buStepUall n t W x, buStepUall n t W y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [buStepUall_apply, buStepUall_apply, buStepU2_iso, buStepU1_iso]

private lemma continuous_buStepUall (n : ℕ) :
    Continuous (fun p : I × buNbhd n ↦ buStepUall n p.1 p.2) :=
  continuous_concat_clm (continuous_buStepU1 n) (continuous_buStepU2 n)

private def buStepDraw (n : ℕ) (p : I × buNbhd n) : buStage (n + 1) :=
  grassmannActCLM (buStepUall n p.1 p.2) (buStepUall_iso n p.1 p.2) p.2.1

private lemma continuous_buStepDraw (n : ℕ) : Continuous (buStepDraw n) :=
  continuous_grassmannActCLM (fun p : I × buNbhd n ↦ buStepUall n p.1 p.2)
    (continuous_buStepUall n) (fun p ↦ buStepUall_iso n p.1 p.2)
    (fun p : I × buNbhd n ↦ p.2.1) (continuous_subtype_val.comp continuous_snd)

private lemma buStepDraw_zero (n : ℕ) (W : buNbhd n) : buStepDraw n (0, W) = W.1 := by
  apply finiteGrassmannian.toEuclidean_injective
  have hEq : buStepUall n 0 W = 1 := by
    have hp1 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0 := by
      apply Subtype.ext; simp
    have hp2 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ) - 1) = 0 := by
      apply Subtype.ext; simp
    have hU1 : buStepU1 n 0 W = 1 := by
      simp only [buStepU1, unitPath_zero (buVecA_props n W).2.1,
        unitarySendTo_self_eq_one (buVecA_props n W).2.1]
    have hU2 : buStepU2 n 0 W = 1 := by
      simp only [buStepU2, unitPath_zero (buVecB'_props n W).1,
        unitarySendTo_self_eq_one (buVecB'_props n W).1]
    unfold buStepUall
    rw [hp1, hp2, hU1, hU2]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  rw [buStepDraw, toEuclidean_grassmannActCLM, hEq,
    show (1 : EuclideanSpace ℂ (Fin (2 * (n + 1))) →L[ℂ] _).toLinearMap = LinearMap.id from rfl,
    Submodule.map_id]

private lemma buStepDraw_one_mem (n : ℕ) (W : buNbhd n) :
    buStepDraw n (1, W) ∈ range (buStep n) := by
  rw [mem_range_buStep_iff, buStepDraw, toEuclidean_grassmannActCLM]
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ)) = 1 := by
    apply Subtype.ext; norm_num
  have hp2 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1 := by
    apply Subtype.ext; norm_num
  have hU1_a : buStepU1 n 1 W (buVecA n W) = buE0 n := by
    simp only [buStepU1, unitPath_one (norm_buE0 n)]
    exact unitarySendTo_apply_self (buVecA_props n W).2.1 (norm_buE0 n)
      (by linarith [(buVecA_props n W).2.2])
  have hU2_e0 : buStepU2 n 1 W (buE0 n) = buE0 n := by
    simp only [buStepU2, unitPath_one (norm_buELast n)]
    exact unitarySendTo_of_orth
      (by rw [← inner_conj_symm, (buVecB'_props n W).2.2]; simp)
      (by rw [← inner_conj_symm, inner_buE0_buELast n]; simp)
  have hU2_b' : buStepU2 n 1 W (buVecB' n W) = buELast n := by
    simp only [buStepU2, unitPath_one (norm_buELast n)]
    exact unitarySendTo_apply_self (buVecB'_props n W).1 (norm_buELast n)
      (buVecB'_props n W).2.1
  have hAllApp (v : EuclideanSpace ℂ (Fin (2 * (n + 1)))) :
      buStepUall n 1 W v = buStepU2 n 1 W (buStepU1 n 1 W v) := by
    rw [buStepUall_apply, hp1, hp2]
  refine ⟨?_, ?_⟩
  · refine ⟨buVecA n W, (buVecA_props n W).1, ?_⟩
    rw [clm_toLinearMap_apply, hAllApp, hU1_a, hU2_e0]
  · rw [Submodule.mem_orthogonal]; intro x hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [clm_toLinearMap_apply, hAllApp, ← hU2_b', buStepU2_iso, buVecB', buStepU1_iso]
    exact (Submodule.mem_orthogonal _ _).mp (buVecB_props n W).1 v hv

private lemma buStepDraw_memA (n : ℕ) (t : I) (W : buNbhd n) (hWA : W.1 ∈ range (buStep n)) :
    buStepDraw n (t, W) = W.1 := by
  rw [mem_range_buStep_iff] at hWA
  have ha_eq : buVecA n W = buE0 n := by
    have h1 : W.1.toEuclidean.starProjection (buE0 n) = buE0 n :=
      Submodule.starProjection_eq_self_iff.mpr hWA.1
    simp [buVecA, h1, norm_buE0 n]
  have hb_eq : buVecB n W = buELast n := by
    have h2 : W.1.toEuclidean.starProjection (buELast n) = 0 :=
      starProjection_eq_zero_of_mem_orth _ hWA.2
    simp [buVecB, h2, norm_buELast n]
  have hU1_eq (s : I) : buStepU1 n s W = 1 := by
    simp only [buStepU1, ha_eq, unitPath_self s (norm_buE0 n),
      unitarySendTo_self_eq_one (norm_buE0 n)]
  have hb'_eq : buVecB' n W = buELast n := by simp [buVecB', hU1_eq 1, hb_eq]
  have hU2_eq (s : I) : buStepU2 n s W = 1 := by
    simp only [buStepU2, hb'_eq, unitPath_self s (norm_buELast n),
      unitarySendTo_self_eq_one (norm_buELast n)]
  have hAll : buStepUall n t W = 1 := by
    unfold buStepUall; rw [hU1_eq, hU2_eq]; exact ContinuousLinearMap.ext fun _ ↦ rfl
  apply finiteGrassmannian.toEuclidean_injective
  rw [buStepDraw, toEuclidean_grassmannActCLM, hAll,
    show (1 : EuclideanSpace ℂ (Fin (2 * (n + 1))) →L[ℂ] _).toLinearMap = LinearMap.id from rfl,
    Submodule.map_id]

/-- **Explicit NDR Pair Structure on `range (buStep n)`**: every stabilization inclusion
`buStep n : Gr_n(ℂ^{2n}) ↪ Gr_{n+1}(ℂ^{2n+2})` is a closed cofibration with explicit
unitary-reflection neighborhood deformation retraction (`\label{thm:sct-gnp-ndr}`). -/
def ndrPairBuStep (n : ℕ) : NDRPair (range (buStep n)) := by
  classical
  let f := buControlF n
  let U := buNbhd n
  have hAU : range (buStep n) ⊆ U := fun W hW ↦ by
    have h0 : (f W : ℝ) = 0 := congrArg Subtype.val ((buControlF_eq_zero_iff n W).mpr hW)
    have hgn : 0 ≤ buDist n W := add_nonneg (norm_nonneg _) (norm_nonneg _)
    change (projIcc 0 1 zero_le_one (16 * buDist n W) : ℝ) = 0 at h0
    rw [Set.coe_projIcc, max_eq_right (le_min zero_le_one (by linarith))] at h0
    change 16 * buDist n W < 1
    rcases min_eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hfU : ∀ W, f W < 1 → W ∈ U := fun W hW ↦ by
    have hlt : (projIcc 0 1 zero_le_one (16 * buDist n W) : ℝ) < 1 := Subtype.coe_lt_coe.mpr hW
    have hgn : 0 ≤ buDist n W := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Set.coe_projIcc, max_eq_right (le_min zero_le_one (by linarith))] at hlt
    exact (min_lt_iff.mp hlt).resolve_left (lt_irrefl 1)
  let cutoffT (p : I × buStage (n + 1)) : I :=
    p.1 * projIcc 0 1 zero_le_one (3 - 4 * (f p.2 : ℝ))
  have hcutT_cont : Continuous cutoffT :=
    continuous_fst.mul (continuous_projIcc.comp
      (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp
        (f.continuous.comp continuous_snd)))))
  let defFun (p : I × buStage (n + 1)) : buStage (n + 1) :=
    if h : p.2 ∈ U then buStepDraw n (cutoffT p, ⟨p.2, h⟩) else p.2
  have hdef_le (W : buStage (n + 1)) (hW : 3 / 4 ≤ (f W : ℝ)) (t : I) : defFun (t, W) = W := by
    by_cases h : W ∈ U
    · have h0 : cutoffT (t, W) = 0 := by
        dsimp only [cutoffT]
        rw [projIcc_eq_zero.mpr (by linarith), mul_zero]
      simp [defFun, h, h0, buStepDraw_zero]
    · simp [defFun, h]
  have hdef_cont : Continuous defFun := by
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    rcases lt_or_ge (f p.2 : ℝ) 1 with hp | hp
    · have hopen : IsOpen ((univ : Set I) ×ˢ {W : buStage (n + 1) | f W < 1}) :=
        isOpen_univ.prod (isOpen_lt f.continuous continuous_const)
      have hOn : ContinuousOn defFun ((univ : Set I) ×ˢ {W | f W < 1}) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hU' (q : (univ ×ˢ {W : buStage (n + 1) | f W < 1} : Set (I × buStage (n + 1)))) :
            q.1.2 ∈ U := hfU q.1.2 q.2.2
        refine ((continuous_buStepDraw n).comp ((hcutT_cont.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) hU'))).congr
            fun q ↦ ?_
        simp only [Function.comp_apply, Set.domRestrict_apply, defFun, hU' q, ↓reduceDIte]
      exact hOn.continuousAt (hopen.mem_nhds ⟨mem_univ _, Subtype.coe_lt_coe.mp hp⟩)
    · have hlt : (3 / 4 : ℝ) < f p.2 := by linarith
      refine continuousAt_snd.congr (Filter.eventuallyEq_of_mem
        (prod_mem_nhds Filter.univ_mem ((isOpen_lt continuous_const
          (continuous_subtype_val.comp f.continuous)).mem_nhds hlt))
        fun q hq ↦ (hdef_le q.2 (le_of_lt hq.2) q.1).symm)
  exact
    { control := ⟨fun W ↦ projIcc 0 1 zero_le_one (2 * (f W : ℝ)),
        continuous_projIcc.comp (continuous_const.mul (continuous_subtype_val.comp f.continuous))⟩
      control_eq_zero_iff := fun W ↦ by
        rw [← buControlF_eq_zero_iff n W, ContinuousMap.coe_mk, ← Subtype.coe_inj,
          ← Subtype.coe_inj, Set.coe_projIcc, Icc.coe_zero,
          max_eq_right (le_min zero_le_one (mul_nonneg zero_le_two (f W).2.1))]
        constructor <;> intro h
        · rcases min_eq_iff.mp h with h1 | h1 <;> linarith [h1.1, (f W).2.1]
        · simp [f, h]
      deformation := ⟨defFun, hdef_cont⟩
      deformation_zero := fun W ↦ by
        by_cases h : W ∈ U
        · have h0 : cutoffT (0, W) = 0 := by simp [cutoffT]
          simp [defFun, h, h0, buStepDraw_zero]
        · simp [defFun, h]
      deformation_of_mem := fun t W hW ↦ by
        simp [defFun, hAU hW, buStepDraw_memA n _ ⟨W, hAU hW⟩ hW]
      deformation_one_mem := fun {W} hW ↦ by
        have hf_lt : (f W : ℝ) < 1 / 2 := by
          have h1 := Subtype.coe_lt_coe.mpr hW
          rw [ContinuousMap.coe_mk, Set.coe_projIcc, Icc.coe_one,
            max_eq_right (le_min zero_le_one (mul_nonneg zero_le_two (f W).2.1))] at h1
          linarith [(min_lt_iff.mp h1).resolve_left (lt_irrefl 1)]
        have hWU : W ∈ U := hfU W (Subtype.coe_lt_coe.mp (by rw [Icc.coe_one]; linarith))
        have h1 : cutoffT (1, W) = 1 := by
          dsimp only [cutoffT]
          rw [projIcc_eq_one.mpr (by linarith), one_mul]
        simpa [defFun, hWU, h1] using buStepDraw_one_mem n ⟨W, hWU⟩ }

/-- Every `buStep n` inclusion has the homotopy extension property
(`\label{thm:sct-gnp-ndr}`). -/
theorem hasHomotopyExtensionProperty_buStep (n : ℕ) :
    HasHomotopyExtensionProperty (range (buStep n)) :=
  (ndrPairBuStep n).hasHomotopyExtensionProperty

end BuStepNDR

/-! ### 3. NDR Homotopy Strictification for Sequential Colimits -/

section SequentialStrictification

/-- Universal property of `SeqColimit f`: a compatible family of continuous maps `g n : C(X n, Y)`
descends to a unique continuous map `C(SeqColimit f, Y)` (`\label{def:sct-gnp-desc}`). -/
def seqColimitDesc {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n, X n → X (n + 1)) {Y : Type*} [TopologicalSpace Y]
    (g : ∀ n, C(X n, Y)) (hcompat : ∀ n x, g (n + 1) (f n x) = g n x) :
    C(SeqColimit f, Y) :=
  let toFun : SeqColimit f → Y :=
    Quotient.lift (fun p : Σ n, X n ↦ g p.1 p.2) fun ⟨m, x⟩ ⟨n, y⟩ ⟨k, hm, hn, hk⟩ ↦ by
      have hTrans : ∀ {a b : ℕ} (hab : a ≤ b) (z : X a), g b (seqTrans f hab z) = g a z := by
        intro a b hab z
        induction b with
        | zero =>
          obtain rfl : a = 0 := Nat.le_zero.mp hab
          rw [seqTrans_refl]
        | succ b ih =>
          by_cases h : a = b + 1
          · subst h; rw [seqTrans_refl]
          · have hle : a ≤ b := Nat.le_of_lt_succ (lt_of_le_of_ne hab h)
            rw [seqTrans_succ f hle, hcompat b, ih hle]
      rw [← hTrans hm x, hk, hTrans hn y]
  { toFun := toFun
    continuous_toFun := by
      rw [continuous_iff_le_induced]
      change (⨆ n, TopologicalSpace.coinduced (seqIncl f n) inferInstance) ≤
        TopologicalSpace.induced toFun inferInstance
      refine iSup_le fun n ↦ ?_
      intro s ⟨t, ht, hs⟩
      rw [isOpen_coinduced, ← hs]
      exact (g n).continuous.isOpen_preimage t ht }

@[simp] theorem seqColimitDesc_seqIncl {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n, X n → X (n + 1)) {Y : Type*} [TopologicalSpace Y]
    (g : ∀ n, C(X n, Y)) (hcompat : ∀ n x, g (n + 1) (f n x) = g n x) (n : ℕ) (x : X n) :
    seqColimitDesc f g hcompat (seqIncl f n x) = g n x := by
  rfl

/-- **NDR Homotopy Strictification for Sequential Colimits**: if `f n : X n → X (n + 1)` are closed
embeddings whose images satisfy the homotopy extension property, then any homotopy-commutative
family `g n : C(X n, Y)` (`g (n + 1) ∘ f n ≃ g n`) strictifies to a continuous map
`φ : C(SeqColimit f, Y)` with `φ ∘ seqIncl f n ≃ g n` for every `n` and
`φ (seqIncl f 0 x) = g 0 x` (`\label{thm:sct-gnp-strict}`). -/
theorem exists_strict_seqColimit_map {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n, X n → X (n + 1)) (hf : ∀ n, IsClosedEmbedding (f n))
    (hHEP : ∀ n, HasHomotopyExtensionProperty (range (f n)))
    {Y : Type} [TopologicalSpace Y]
    (g : ∀ n, C(X n, Y))
    (hH : ∀ n, ((g (n + 1)).comp ⟨f n, (hf n).continuous⟩).Homotopic (g n)) :
    ∃ φ : C(SeqColimit f, Y),
      (∀ x : X 0, φ (seqIncl f 0 x) = g 0 x) ∧
      ∀ n : ℕ, (φ.comp ⟨seqIncl f n, continuous_seqIncl f n⟩).Homotopic (g n) := by
  let S (n : ℕ) := Σ g' : C(X n, Y), g'.Homotopy (g n)
  have step (n : ℕ) (s : S n) :
      ∃ s' : S (n + 1), ∀ x : X n, s'.1 (f n x) = s.1 x := by
    obtain ⟨Hn⟩ := hH n
    let L0 : ((g (n + 1)).comp ⟨f n, (hf n).continuous⟩).Homotopy s.1 := Hn.trans s.2.symm
    let eR : X n ≃ₜ range (f n) := (hf n).isEmbedding.toHomeomorph
    let L : C(I × range (f n), Y) :=
      L0.toContinuousMap.comp ((ContinuousMap.id I).prodMap ⟨eR.symm, eR.symm.continuous⟩)
    have hL0 : ∀ a : range (f n), L (0, a) = g (n + 1) a := fun a ↦ by
      have h1 : L (0, a) = g (n + 1) (f n (eR.symm a)) := L0.apply_zero (eR.symm a)
      rw [h1]
      have h2 : f n (eR.symm a) = a.1 := congrArg Subtype.val (eR.apply_symm_apply a)
      rw [h2]
    obtain ⟨G, hG0, hG1⟩ := (hHEP n).exists_extension (g (n + 1)) L hL0
    let g' : C(X (n + 1), Y) :=
      ⟨fun y ↦ G (1, y), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let K : g'.Homotopy (g (n + 1)) :=
      ContinuousMap.Homotopy.symm
        { toContinuousMap := G
          map_zero_left := hG0
          map_one_left := fun _ ↦ rfl }
    refine ⟨⟨g', K⟩, fun x ↦ ?_⟩
    have h1 := hG1 1 ⟨f n x, mem_range_self x⟩
    have h2 : eR.symm ⟨f n x, mem_range_self x⟩ = x := eR.symm_apply_apply x
    change G (1, f n x) = s.1 x
    rw [h1]
    change L0 (1, eR.symm ⟨f n x, mem_range_self x⟩) = s.1 x
    rw [h2]
    exact L0.apply_one x
  choose next hnext using step
  let recSeq : ∀ n, S n := fun n ↦
    Nat.rec ⟨g 0, ContinuousMap.Homotopy.refl (g 0)⟩ (fun k s ↦ next k s) n
  have hCompat (n : ℕ) (x : X n) : (recSeq (n + 1)).1 (f n x) = (recSeq n).1 x :=
    hnext n (recSeq n) x
  let φ : C(SeqColimit f, Y) := seqColimitDesc f (fun n ↦ (recSeq n).1) hCompat
  refine ⟨φ, fun x ↦ seqColimitDesc_seqIncl f (fun k ↦ (recSeq k).1) hCompat 0 x, fun n ↦ ?_⟩
  have hEq : φ.comp ⟨seqIncl f n, continuous_seqIncl f n⟩ = (recSeq n).1 :=
    ContinuousMap.ext fun x ↦ by
      dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      exact seqColimitDesc_seqIncl f (fun k ↦ (recSeq k).1) hCompat n x
  rw [hEq]
  exact ⟨(recSeq n).2⟩

end SequentialStrictification

/-! ### 4. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `GrassmannNdrPair`:
1. `HasHomotopyExtensionProperty (range (buStep 0))` and `(range (buStep 1))`;
2. Sharpness: `buStep 0` is not surjective onto `buStage 1 = ℂP¹`, so `range (buStep 0)` is a
   proper closed NDR cofibration (`\label{prop:sct-gnp-ground}`). -/
theorem ground_and_sharpness_grassmannNdrPair :
    HasHomotopyExtensionProperty (range (buStep 0)) ∧
      HasHomotopyExtensionProperty (range (buStep 1)) ∧
      (∃ W : buStage 1, W ∉ range (buStep 0)) := by
  refine ⟨hasHomotopyExtensionProperty_buStep 0, hasHomotopyExtensionProperty_buStep 1, ?_⟩
  let W : buStage 1 :=
    ⟨Submodule.span ℂ ({Pi.single (1 : Fin 2) (1 : ℂ)} : Set (Fin 2 → ℂ)), by
      rw [finrank_span_singleton]
      intro h0
      have := congrFun h0 (1 : Fin 2)
      simp at this⟩
  refine ⟨W, fun hmem ↦ ?_⟩
  have h0 := ((mem_range_buStep_iff 0 W).mp hmem).1
  have h1 : Pi.single (0 : Fin 2) (1 : ℂ) ∈ W.1 := finiteGrassmannian.mem_toEuclidean.mp h0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  have hc0 := congrFun hc (0 : Fin 2)
  simp at hc0

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannNdrPair
