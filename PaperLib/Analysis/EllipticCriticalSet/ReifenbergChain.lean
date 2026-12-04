/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticCriticalSet.ReifenbergMap

/-!
# Multi-Scale Reifenberg Map Chains

Under standard Lean axioms, this module develops the multi-scale Reifenberg map iteration theorem
in `ℝ^d`: given a sequence of separated nets `(Z m)` at geometric scales `r_m = r₀ * ρ ^ m`
(`r₀ > 0`, `0 < ρ ≤ 1 / 8`) equipped with approximating affine `k`-planes `(p m z, w m z)`, local
tilt bounds `τ m z`, and cumulative cone square-summability `∑ τ² ≤ ε²` below `chainEpsMax d ρ`,
the iterated gluing maps `T_m = σ_m ∘ T_{m-1}` satisfy global `2`-Lipschitz control, uniform tail
stabilization, interior derivative-Lipschitz recurrence, and local section preimages near every
active node up to any terminal scale `M : ℕ` (`exists_reifenberg_chain_map`).

## Main definitions

* `PaperLib.Analysis.Reifenberg.geomScale`: geometric scale sequence `r₀ * ρ ^ m`.
* `PaperLib.Analysis.Reifenberg.chainEpsMax`: dimension- and ratio-dependent smallness threshold
  `(100 * reifenbergDerivConst d * (reifenbergDerivConst d + ρ⁻¹))⁻¹`.
* `PaperLib.Analysis.Reifenberg.ReifenbergChain`: multi-scale separated net, approximating affine
  `k`-plane, local tilt, and cone square-summability data.

## Main results

* `PaperLib.Analysis.Reifenberg.geomScale_pos`, `PaperLib.Analysis.Reifenberg.geomScale_zero`,
  `PaperLib.Analysis.Reifenberg.geomScale_succ`, `PaperLib.Analysis.Reifenberg.geomScale_add`,
  `PaperLib.Analysis.Reifenberg.geomScale_le_of_le`,
  `PaperLib.Analysis.Reifenberg.sum_geomScale_range_le`,
  `PaperLib.Analysis.Reifenberg.chainEpsMax_pos`.
* `PaperLib.Analysis.Reifenberg.exists_reifenberg_chain_map`: builds a globally `2`-Lipschitz map
  `T : ℝ^k → ℝ^d` with domain localization and `(D.parentTol + 3 * D.ε) * r_m` pullback error
  at every scale `m ≤ M`.

## References

* E. R. Reifenberg, "Solution of the Plateau problem for `m`-dimensional surfaces of varying
  topological type", *Acta Math.* 104 (1960), 1–92.
* P. W. Jones, "Rectifiable sets and the Traveling Salesman Problem", *Invent. Math.* 102 (1990),
  1–15.
* A. Naber and D. Valtorta, "Rectifiable-Reifenberg and the regularity of stationary and
  minimizing harmonic maps", *Ann. of Math.* 185 (2017), 131–227.
-/

open scoped InnerProductSpace BigOperators Topology
open Metric Set

public section

noncomputable section

namespace PaperLib.Analysis.Reifenberg

/-- Geometric scale sequence `r₀ * ρ ^ m` with initial radius `r₀` and contraction ratio `ρ`. -/
@[expose] def geomScale (r₀ ρ : ℝ) (m : ℕ) : ℝ :=
  r₀ * ρ ^ m

/-- Definitional expansion of `geomScale`. -/
theorem geomScale_eq (r₀ ρ : ℝ) (m : ℕ) :
    geomScale r₀ ρ m = r₀ * ρ ^ m :=
  rfl

/-- Positivity of `geomScale r₀ ρ m` for `r₀ > 0` and `ρ > 0`. -/
theorem geomScale_pos {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ) (m : ℕ) :
    0 < geomScale r₀ ρ m := by
  unfold geomScale; positivity

@[simp]
theorem geomScale_zero (r₀ ρ : ℝ) : geomScale r₀ ρ 0 = r₀ := by
  simp [geomScale]

/-- One-step scaling identity `geomScale r₀ ρ (m + 1) = ρ * geomScale r₀ ρ m`. -/
theorem geomScale_succ (r₀ ρ : ℝ) (m : ℕ) :
    geomScale r₀ ρ (m + 1) = ρ * geomScale r₀ ρ m := by
  unfold geomScale; rw [pow_succ]; ring

/-- Additive shift identity `geomScale r₀ ρ (j + m) = ρ ^ j * geomScale r₀ ρ m`. -/
theorem geomScale_add (r₀ ρ : ℝ) (j m : ℕ) :
    geomScale r₀ ρ (j + m) = ρ ^ j * geomScale r₀ ρ m := by
  unfold geomScale; rw [pow_add]; ring

/-- Monotonicity of `geomScale r₀ ρ` for `r₀ ≥ 0` and `0 ≤ ρ ≤ 1`. -/
theorem geomScale_le_of_le {r₀ ρ : ℝ} (hr₀ : 0 ≤ r₀) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    geomScale r₀ ρ m₂ ≤ geomScale r₀ ρ m₁ := by
  unfold geomScale
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ₀ hρ₁ h) hr₀

/-- Finite geometric series bound for `geomScale r₀ ρ` when `0 ≤ ρ < 1`. -/
theorem sum_geomScale_range_le {r₀ ρ : ℝ} (hr₀ : 0 ≤ r₀) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (a b : ℕ) :
    ∑ j ∈ Finset.Ico a b, geomScale r₀ ρ j ≤ (1 - ρ)⁻¹ * geomScale r₀ ρ a := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hga : 0 ≤ geomScale r₀ ρ a := by unfold geomScale; positivity
  by_cases hab : a ≤ b
  · have haux : ∀ n : ℕ,
        ∑ t ∈ Finset.range n, geomScale r₀ ρ (a + t) ≤
          (1 - ρ)⁻¹ * geomScale r₀ ρ a := by
      intro n
      induction n with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
      | succ n ih =>
        have hstep : ∑ t ∈ Finset.range (n + 1), geomScale r₀ ρ (a + t) =
            geomScale r₀ ρ a +
              ρ * ∑ t ∈ Finset.range n, geomScale r₀ ρ (a + t) := by
          rw [Finset.sum_range_succ', add_zero, Finset.mul_sum, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [show a + (t + 1) = (a + t) + 1 by omega, geomScale_succ]
        have hmul := mul_le_mul_of_nonneg_left ih hρ₀
        have hinv : 1 + ρ * (1 - ρ)⁻¹ = (1 - ρ)⁻¹ := by
          field_simp [h1m.ne']; ring
        have hid : geomScale r₀ ρ a + ρ * ((1 - ρ)⁻¹ * geomScale r₀ ρ a) =
            (1 - ρ)⁻¹ * geomScale r₀ ρ a := by
          calc geomScale r₀ ρ a + ρ * ((1 - ρ)⁻¹ * geomScale r₀ ρ a)
              = (1 + ρ * (1 - ρ)⁻¹) * geomScale r₀ ρ a := by ring
            _ = (1 - ρ)⁻¹ * geomScale r₀ ρ a := by rw [hinv]
        linarith
    have hbij : ∑ j ∈ Finset.Ico a b, geomScale r₀ ρ j =
        ∑ t ∈ Finset.range (b - a), geomScale r₀ ρ (a + t) := by
      refine Finset.sum_bij (fun j _ ↦ j - a) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ _; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro t ht; rw [Finset.mem_range] at ht
        exact ⟨a + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj; congr 1; omega
    rw [hbij]; exact haux (b - a)
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity

/-- Uniform smallness threshold for `ReifenbergChain.ε` in terms of ambient dimension `d`
and scale contraction ratio `ρ`. -/
@[expose] def chainEpsMax (d : ℕ) (ρ : ℝ) : ℝ :=
  (100 * reifenbergDerivConst d * (reifenbergDerivConst d + ρ⁻¹))⁻¹

/-- Definitional expansion of `chainEpsMax`. -/
theorem chainEpsMax_eq (d : ℕ) (ρ : ℝ) :
    chainEpsMax d ρ =
      (100 * reifenbergDerivConst d * (reifenbergDerivConst d + ρ⁻¹))⁻¹ :=
  rfl

/-- Positivity of `chainEpsMax d ρ` when `0 < ρ`. -/
theorem chainEpsMax_pos (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < chainEpsMax d ρ := by
  unfold chainEpsMax
  have := reifenbergDerivConst_pos d
  positivity

/-- Packaged multi-scale Reifenberg net and affine `k`-plane data with scale parameters `(r₀, ρ)`,
local tilt budget `τ`, and cumulative cone square-summability `ε²`. -/
structure ReifenbergChain (d k : ℕ) where
  /-- Ambient-dimension compatibility `k ≤ d` for normal `(d - k)`-frames. -/
  hk : k ≤ d
  /-- Initial scale radius at level `0`. -/
  r₀ : ℝ
  /-- Scale contraction ratio (`0 < ρ ≤ 1 / 8`). -/
  ρ : ℝ
  /-- Root center at scale `0`. -/
  z₀ : EuclideanSpace ℝ (Fin d)
  /-- Separated net of active centers at each scale `m`. -/
  Z : ℕ → Finset (EuclideanSpace ℝ (Fin d))
  /-- Basepoint of the approximating affine `k`-plane at `(m, z)`. -/
  p : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Orthonormal normal frame of the approximating `k`-plane at `(m, z)`. -/
  w : ℕ → EuclideanSpace ℝ (Fin d) → Fin (d - k) → EuclideanSpace ℝ (Fin d)
  /-- Local plane-tilt error budget at `(m, z)`. -/
  τ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Global cone square-summability threshold. -/
  ε : ℝ
  /-- Initial basepoint offset bound `‖p 0 z₀ - z₀‖ ≤ baseOffset`. -/
  baseOffset : ℝ
  /-- Parent-plane normal deviation tolerance factor (`0 ≤ parentTol ≤ ρ / 100`). -/
  parentTol : ℝ
  /-- Same-scale plane comparison radius factor (`12 ≤ sameRadius`). -/
  sameRadius : ℝ
  /-- Parent-scale plane comparison radius factor (`6 ≤ parentRadius`). -/
  parentRadius : ℝ
  /-- Cumulative cone radius factor (`7 ≤ coneRadius`). -/
  coneRadius : ℝ
  hr₀_pos : 0 < r₀
  hρ_pos : 0 < ρ
  hρ_le : ρ ≤ 1 / 8
  hε_pos : 0 < ε
  hbase_nn : 0 ≤ baseOffset
  hpar_nn : 0 ≤ parentTol
  hpar_le : parentTol ≤ ρ / 100
  hsame_ge : 12 ≤ sameRadius
  hparRad_ge : 6 ≤ parentRadius
  hconeRad_ge : 7 ≤ coneRadius
  hZ0 : Z 0 = {z₀}
  hsep : ∀ m, ∀ z₁ ∈ Z m, ∀ z₂ ∈ Z m, z₁ ≠ z₂ →
    geomScale r₀ ρ m ≤ ‖z₁ - z₂‖
  hw : ∀ m, ∀ z ∈ Z m, Orthonormal ℝ (w m z)
  hp0 : ‖p 0 z₀ - z₀‖ ≤ baseOffset
  hparent : ∀ m, ∀ z ∈ Z (m + 1), ∃ z' ∈ Z m,
    ‖z - z'‖ < geomScale r₀ ρ m ∧
    ‖normalProjCLM (w m z') (z - p m z')‖ ≤ parentTol * geomScale r₀ ρ m
  hτ_nn : ∀ m z, 0 ≤ τ m z
  hτ_le : ∀ m, ∀ z ∈ Z m, τ m z ≤ ε
  hangle_same : ∀ m, ∀ z₁ ∈ Z m, ∀ z₂ ∈ Z m,
    ‖z₂ - z₁‖ < sameRadius * geomScale r₀ ρ m →
    ‖tangentProjCLM (w m z₂) - tangentProjCLM (w m z₁)‖ ≤ τ m z₁
  hplane_same : ∀ m, ∀ z₁ ∈ Z m, ∀ z₂ ∈ Z m,
    ‖z₂ - z₁‖ < sameRadius * geomScale r₀ ρ m →
    ∀ y, ‖y - z₁‖ < parentRadius * geomScale r₀ ρ m →
    ‖affinePlaneProj (p m z₂) (w m z₂) y - affinePlaneProj (p m z₁) (w m z₁) y‖ ≤
      τ m z₁ * geomScale r₀ ρ m
  hangle_parent : ∀ m, ∀ z ∈ Z (m + 1), ∀ z' ∈ Z m,
    ‖z - z'‖ < parentRadius * geomScale r₀ ρ m →
    ‖tangentProjCLM (w (m + 1) z) - tangentProjCLM (w m z')‖ ≤ τ (m + 1) z
  hplane_parent : ∀ m, ∀ z ∈ Z (m + 1), ∀ z' ∈ Z m,
    ‖z - z'‖ < parentRadius * geomScale r₀ ρ m →
    ∀ y, ‖y - z‖ < parentRadius * geomScale r₀ ρ (m + 1) →
    ‖affinePlaneProj (p (m + 1) z) (w (m + 1) z) y - affinePlaneProj (p m z') (w m z') y‖ ≤
      τ (m + 1) z * geomScale r₀ ρ (m + 1)
  hcone : ∀ m (zm : EuclideanSpace ℝ (Fin d)), zm ∈ Z m →
    ∀ seq : ℕ → EuclideanSpace ℝ (Fin d),
    (∀ j ≤ m, seq j ∈ Z j ∧ ‖seq j - zm‖ < coneRadius * geomScale r₀ ρ j) →
    ∑ j ∈ Finset.range (m + 1), (τ j (seq j)) ^ 2 ≤ ε ^ 2

private lemma norm_sub_tri3 {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖b - a‖ + ‖b - c‖ + ‖c - d‖ := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub a b d
  have h2 := norm_sub_le_norm_sub_add_norm_sub b c d
  rw [norm_sub_rev a b] at h1
  linarith

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hai0 : 0 ≤ a i := h0 i (Finset.mem_insert_self i s)
    have hai1 : a i ≤ 1 := h1 i (Finset.mem_insert_self i s)
    have hih := ih (fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ h1 j (Finset.mem_insert_of_mem hj))
    have hsum_nn : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj)
    nlinarith

private lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (1 + a i) ≤ Real.exp (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add]
    have hai0 : 0 ≤ a i := h0 i (Finset.mem_insert_self i s)
    have h1 : 1 + a i ≤ Real.exp (a i) := by
      have := Real.add_one_le_exp (a i); linarith
    have hih := ih (fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
    exact mul_le_mul h1 hih (Finset.prod_nonneg fun j hj ↦ by
      linarith [h0 j (Finset.mem_insert_of_mem hj)]) (Real.exp_pos _).le

private lemma geomScale_inv_mul {d k : ℕ} (D : ReifenbergChain d k) (m : ℕ) :
    geomScale D.r₀ D.ρ m = D.ρ⁻¹ * geomScale D.r₀ D.ρ (m + 1) := by
  rw [geomScale_succ]; field_simp [D.hρ_pos.ne']

private lemma geomScale_step_le {d k : ℕ} (D : ReifenbergChain d k) {j m : ℕ} (h : j < m) :
    geomScale D.r₀ D.ρ m ≤ (1 / 8 : ℝ) * geomScale D.r₀ D.ρ j := by
  have hs := geomScale_le_of_le D.hr₀_pos.le D.hρ_pos.le
    (by linarith [D.hρ_le]) (Nat.succ_le_of_lt h)
  rw [geomScale_succ] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right D.hρ_le (geomScale_pos D.hr₀_pos D.hρ_pos j).le)

private lemma exists_ancestor_dist_lt {d k : ℕ} (D : ReifenbergChain d k)
    {j m : ℕ} (hjm : j ≤ m) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ D.Z m) :
    ∃ zj ∈ D.Z j, ‖z - zj‖ ≤ ∑ t ∈ Finset.Ico j m, geomScale D.r₀ D.ρ t := by
  induction m generalizing z with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjm
    subst hj0; exact ⟨z, hz, by simp⟩
  | succ m ih =>
    rcases hjm.eq_or_lt with rfl | hlt
    · exact ⟨z, hz, by simp⟩
    · obtain ⟨z', hz', hdist, _⟩ := D.hparent m z hz
      obtain ⟨zj, hzj, hsum⟩ := ih (Nat.lt_succ_iff.mp hlt) hz'
      refine ⟨zj, hzj, ?_⟩
      have hico : Finset.Ico j (m + 1) = insert m (Finset.Ico j m) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      have htri := norm_sub_le_norm_sub_add_norm_sub z z' zj
      linarith

private lemma exists_ancestor_dist_std {d k : ℕ} (D : ReifenbergChain d k)
    {j m : ℕ} (hjm : j ≤ m) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ D.Z m) :
    ∃ zj ∈ D.Z j, ‖z - zj‖ ≤ (1 - D.ρ)⁻¹ * geomScale D.r₀ D.ρ j := by
  obtain ⟨zj, hzj, hsum⟩ := exists_ancestor_dist_lt D hjm hz
  exact ⟨zj, hzj, hsum.trans (sum_geomScale_range_le D.hr₀_pos.le D.hρ_pos.le
    (by linarith [D.hρ_le]) j m)⟩

private def chainMap {d k : ℕ} (D : ReifenbergChain d k)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)
  | 0 => fun q ↦ D.p 0 D.z₀ + ι₀ q
  | m + 1 => fun q ↦ reifenbergStep (D.Z (m + 1)) (geomScale D.r₀ D.ρ (m + 1))
      (D.p (m + 1)) (D.w (m + 1)) (chainMap D ι₀ m q)

private lemma chainMap_zero {d k : ℕ} (D : ReifenbergChain d k)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin k)) :
    chainMap D ι₀ 0 q = D.p 0 D.z₀ + ι₀ q := rfl

private lemma chainMap_succ {d k : ℕ} (D : ReifenbergChain d k)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (m : ℕ) (q : EuclideanSpace ℝ (Fin k)) :
    chainMap D ι₀ (m + 1) q = reifenbergStep (D.Z (m + 1)) (geomScale D.r₀ D.ρ (m + 1))
      (D.p (m + 1)) (D.w (m + 1)) (chainMap D ι₀ m q) := rfl

private lemma chainMap_differentiableAt {d k : ℕ} (D : ReifenbergChain d k)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (m : ℕ) (q : EuclideanSpace ℝ (Fin k)) :
    DifferentiableAt ℝ (chainMap D ι₀ m) q := by
  induction m with
  | zero => exact (differentiableAt_const _).add ι₀.toContinuousLinearMap.differentiableAt
  | succ m ih =>
    exact (differentiableAt_reifenbergStep _ (geomScale_pos D.hr₀_pos D.hρ_pos _) _ _ _).comp
      q ih

private lemma chainMap_fderiv_zero {d k : ℕ} (D : ReifenbergChain d k)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (chainMap D ι₀ 0) q = ι₀.toContinuousLinearMap :=
  (ι₀.toContinuousLinearMap.hasFDerivAt.const_add (D.p 0 D.z₀)).fderiv

private lemma chainMap_fderiv_succ {d k : ℕ} (D : ReifenbergChain d k)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (m : ℕ) (q : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (chainMap D ι₀ (m + 1)) q =
      (fderiv ℝ (reifenbergStep (D.Z (m + 1)) (geomScale D.r₀ D.ρ (m + 1))
        (D.p (m + 1)) (D.w (m + 1))) (chainMap D ι₀ m q)).comp
          (fderiv ℝ (chainMap D ι₀ m) q) :=
  fderiv_comp q (differentiableAt_reifenbergStep (D.Z (m + 1))
    (geomScale_pos D.hr₀_pos D.hρ_pos (m + 1)) (D.p (m + 1)) (D.w (m + 1))
    (chainMap D ι₀ m q)) (chainMap_differentiableAt D ι₀ m q)

private lemma forty_le_reifenbergDerivConst (d : ℕ) :
    (40 : ℝ) ≤ reifenbergDerivConst d := by
  rw [reifenbergDerivConst_eq]
  have h15 : (1 : ℝ) ≤ (15 : ℝ) ^ (2 * d) := one_le_pow₀ (by norm_num)
  linarith

private lemma chainEps_bounds {d k : ℕ} (D : ReifenbergChain d k)
    (hε : D.ε ≤ chainEpsMax d D.ρ) :
    let Cd := reifenbergDerivConst d
    let K := Cd + D.ρ⁻¹
    100 * Cd * K * D.ε ≤ 1 ∧
    (D.ρ⁻¹ + 2) * D.ε ≤ 1 / 100 ∧
    (D.ρ⁻¹ + 2) * (1 - D.ρ)⁻¹ * D.ε ≤ 1 / 1000 ∧
    Cd * D.ε ≤ 1 / 4800 ∧
    24 * Cd ^ 2 * K ^ 2 * D.ε ^ 2 ≤ 1 / 100 ∧
    (1 - D.ρ)⁻¹ ≤ 8 / 7 ∧
    8 ≤ D.ρ⁻¹ := by
  dsimp only
  set Cd := reifenbergDerivConst d
  set K := Cd + D.ρ⁻¹
  have hCd := forty_le_reifenbergDerivConst d
  have hρ_pos := D.hρ_pos
  have hρ_le := D.hρ_le
  have hε_pos := D.hε_pos
  have h8_inv : 8 ≤ D.ρ⁻¹ := by
    have h1 : (1 / 8 : ℝ)⁻¹ ≤ D.ρ⁻¹ := inv_anti₀ hρ_pos hρ_le
    norm_num at h1; exact h1
  have h1m_inv : (1 - D.ρ)⁻¹ ≤ 8 / 7 := by
    have h1 : (1 - D.ρ)⁻¹ ≤ (7 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    norm_num at h1; exact h1
  have h100 : 100 * Cd * K * D.ε ≤ 1 := by
    have h1 : D.ε ≤ (100 * Cd * K)⁻¹ := by simpa only [chainEpsMax_eq] using hε
    have h2 : 0 < 100 * Cd * K := by positivity
    calc 100 * Cd * K * D.ε
        ≤ 100 * Cd * K * (100 * Cd * K)⁻¹ := mul_le_mul_of_nonneg_left h1 h2.le
      _ = 1 := mul_inv_cancel₀ h2.ne'
  have hK_ge : 48 ≤ K := by dsimp only [K]; linarith
  have hρ2_le : D.ρ⁻¹ + 2 ≤ K := by dsimp only [K]; linarith
  have hKε : K * D.ε ≤ 1 / 4000 := by nlinarith
  have hρ2ε : (D.ρ⁻¹ + 2) * D.ε ≤ 1 / 4000 :=
    (mul_le_mul_of_nonneg_right hρ2_le hε_pos.le).trans hKε
  have h1m_nn : 0 ≤ (1 - D.ρ)⁻¹ := (inv_pos.mpr (by linarith)).le
  have htailε : (D.ρ⁻¹ + 2) * (1 - D.ρ)⁻¹ * D.ε ≤ 1 / 1000 := by
    calc (D.ρ⁻¹ + 2) * (1 - D.ρ)⁻¹ * D.ε
        = ((D.ρ⁻¹ + 2) * D.ε) * (1 - D.ρ)⁻¹ := by ring
      _ ≤ (1 / 4000) * (8 / 7) := mul_le_mul hρ2ε h1m_inv h1m_nn (by norm_num)
      _ ≤ 1 / 1000 := by norm_num
  have hCdε : Cd * D.ε ≤ 1 / 4800 := by nlinarith
  have hsq : (100 * Cd * K * D.ε) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (by positivity) h100 2
  refine ⟨h100, by linarith, htailε, hCdε, ?_, h1m_inv, h8_inv⟩
  nlinarith

private lemma chainMap_disp_norm {d k : ℕ} (D : ReifenbergChain d k)
    (hε : D.ε ≤ chainEpsMax d D.ρ)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι₀_ker : ∀ q, normalProjCLM (D.w 0 D.z₀) (ι₀ q) = 0)
    (m : ℕ) (q : EuclideanSpace ℝ (Fin k)) :
    (∀ z ∈ D.Z m, ‖chainMap D ι₀ m q - z‖ < 4 * geomScale D.r₀ D.ρ m →
      ‖normalProjCLM (D.w m z) (chainMap D ι₀ m q - D.p m z)‖ ≤
        D.τ m z * geomScale D.r₀ D.ρ m) ∧
    ‖chainMap D ι₀ (m + 1) q - chainMap D ι₀ m q‖ ≤
      (D.ρ⁻¹ + 2) * D.ε * geomScale D.r₀ D.ρ (m + 1) := by
  have hdisp_eps := (chainEps_bounds D hε).2.1
  have hz0_mem : D.z₀ ∈ D.Z 0 := by rw [D.hZ0]; exact Finset.mem_singleton_self _
  have hε_pos := D.hε_pos
  have hr₀_pos := D.hr₀_pos
  have hρ_pos := D.hρ_pos
  have hρ_le := D.hρ_le
  have hinv_nn : 0 ≤ D.ρ⁻¹ := (inv_pos.mpr hρ_pos).le
  induction m with
  | zero =>
    have hnorm0 : ∀ z ∈ D.Z 0, ‖chainMap D ι₀ 0 q - z‖ < 4 * geomScale D.r₀ D.ρ 0 →
        ‖normalProjCLM (D.w 0 z) (chainMap D ι₀ 0 q - D.p 0 z)‖ ≤
          D.τ 0 z * geomScale D.r₀ D.ρ 0 := by
      intro z hz _
      have hzeq : z = D.z₀ := by rw [D.hZ0] at hz; exact Finset.mem_singleton.mp hz
      subst hzeq
      rw [chainMap_zero, add_sub_cancel_left, hι₀_ker q, norm_zero]
      exact mul_nonneg (D.hτ_nn 0 D.z₀) (geomScale_pos hr₀_pos hρ_pos 0).le
    refine ⟨hnorm0, ?_⟩
    have hr1 := geomScale_pos hr₀_pos hρ_pos 1
    by_cases hex : ∃ z ∈ D.Z 1, ‖chainMap D ι₀ 0 q - z‖ < 6 * geomScale D.r₀ D.ρ 1
    · obtain ⟨z, hz, hy⟩ := hex
      obtain ⟨z', hz', _, _⟩ := D.hparent 0 z hz
      have hz'eq : z' = D.z₀ := by rw [D.hZ0] at hz'; exact Finset.mem_singleton.mp hz'
      subst hz'eq
      have hclose : ‖z - D.z₀‖ < D.parentRadius * geomScale D.r₀ D.ρ 0 := by
        have hr0 := geomScale_pos hr₀_pos hρ_pos 0; have := D.hparRad_ge; nlinarith
      have hy_par : ‖chainMap D ι₀ 0 q - z‖ < D.parentRadius * geomScale D.r₀ D.ρ 1 :=
        lt_of_lt_of_le hy (mul_le_mul_of_nonneg_right D.hparRad_ge hr1.le)
      have hpar := D.hplane_parent 0 z hz D.z₀ hz0_mem hclose (chainMap D ι₀ 0 q) hy_par
      have hdist_z : ‖normalProjCLM (D.w 1 z) (chainMap D ι₀ 0 q - D.p 1 z)‖ ≤
          D.τ 1 z * geomScale D.r₀ D.ρ 1 := by
        have h0 : affinePlaneProj (D.p 0 D.z₀) (D.w 0 D.z₀) (chainMap D ι₀ 0 q) =
            chainMap D ι₀ 0 q := by
          rw [affinePlaneProj_apply, chainMap_zero, add_sub_cancel_left, hι₀_ker q, sub_zero]
        have hrew : normalProjCLM (D.w 1 z) (chainMap D ι₀ 0 q - D.p 1 z) =
            -(affinePlaneProj (D.p 1 z) (D.w 1 z) (chainMap D ι₀ 0 q) -
              affinePlaneProj (D.p 0 D.z₀) (D.w 0 D.z₀) (chainMap D ι₀ 0 q)) := by
          rw [h0, affinePlaneProj_apply]; abel
        rw [hrew, norm_neg]; exact hpar
      have hdisp := reifenbergStep_displacement_le hr1 hy
        (D.hτ_nn 1 z) (D.hτ_nn 1 z)
        (fun w' hw' hcl ↦ D.hplane_same 1 z hz w' hw'
          (lt_of_lt_of_le hcl (mul_le_mul_of_nonneg_right D.hsame_ge hr1.le))
          (chainMap D ι₀ 0 q) hy_par)
        hdist_z
      rw [chainMap_succ]
      have hτ1 : D.τ 1 z ≤ D.ε := D.hτ_le 1 z hz
      exact hdisp.trans (mul_le_mul_of_nonneg_right (by nlinarith) hr1.le)
    · push Not at hex
      rw [chainMap_succ, reifenbergStep_eq_self hr1 _ _ hex, sub_self, norm_zero]
      positivity
  | succ m ih =>
    have hr1 := geomScale_pos hr₀_pos hρ_pos (m + 1)
    have hr2 := geomScale_pos hr₀_pos hρ_pos (m + 2)
    have hnorm_succ : ∀ z ∈ D.Z (m + 1),
        ‖chainMap D ι₀ (m + 1) q - z‖ < 4 * geomScale D.r₀ D.ρ (m + 1) →
        ‖normalProjCLM (D.w (m + 1) z) (chainMap D ι₀ (m + 1) q - D.p (m + 1) z)‖ ≤
          D.τ (m + 1) z * geomScale D.r₀ D.ρ (m + 1) := by
      intro z hz hy_after
      have hprev_disp := ih.2
      have hprev_in : ‖chainMap D ι₀ m q - z‖ < 5 * geomScale D.r₀ D.ρ (m + 1) := by
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (chainMap D ι₀ m q) (chainMap D ι₀ (m + 1) q) z
        rw [norm_sub_rev (chainMap D ι₀ m q) (chainMap D ι₀ (m + 1) q)] at htri
        nlinarith
      rw [chainMap_succ]
      exact reifenbergStep_normal_dist_le hr1 hz (D.hw (m + 1) z hz)
        hprev_in.le (D.hτ_nn (m + 1) z) fun w' hw' hcl ↦
          D.hplane_same (m + 1) z hz w' hw'
            (lt_of_lt_of_le hcl (mul_le_mul_of_nonneg_right D.hsame_ge hr1.le))
            (chainMap D ι₀ m q)
            (lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_right D.hparRad_ge hr1.le))
    refine ⟨hnorm_succ, ?_⟩
    by_cases hex : ∃ z ∈ D.Z (m + 2),
        ‖chainMap D ι₀ (m + 1) q - z‖ < 6 * geomScale D.r₀ D.ρ (m + 2)
    · obtain ⟨z, hz, hy⟩ := hex
      obtain ⟨z', hz', hzz', _⟩ := D.hparent (m + 1) z hz
      have hclose : ‖z - z'‖ < D.parentRadius * geomScale D.r₀ D.ρ (m + 1) := by
        have := D.hparRad_ge; nlinarith
      have hy_z' : ‖chainMap D ι₀ (m + 1) q - z'‖ < 4 * geomScale D.r₀ D.ρ (m + 1) := by
        have htri := norm_sub_le_norm_sub_add_norm_sub (chainMap D ι₀ (m + 1) q) z z'
        have hsc2 := geomScale_step_le D (Nat.lt_succ_self (m + 1))
        linarith
      have hdist_z' := hnorm_succ z' hz' hy_z'
      have hy_par : ‖chainMap D ι₀ (m + 1) q - z‖ <
          D.parentRadius * geomScale D.r₀ D.ρ (m + 2) :=
        lt_of_lt_of_le hy (mul_le_mul_of_nonneg_right D.hparRad_ge hr2.le)
      have hpar := D.hplane_parent (m + 1) z hz z' hz' hclose (chainMap D ι₀ (m + 1) q) hy_par
      have hscale := geomScale_inv_mul D (m + 1)
      have hdist_z :
          ‖normalProjCLM (D.w (m + 2) z) (chainMap D ι₀ (m + 1) q - D.p (m + 2) z)‖ ≤
          (D.ρ⁻¹ * D.τ (m + 1) z' + D.τ (m + 2) z) * geomScale D.r₀ D.ρ (m + 2) := by
        have hrew : normalProjCLM (D.w (m + 2) z) (chainMap D ι₀ (m + 1) q - D.p (m + 2) z) =
            normalProjCLM (D.w (m + 1) z') (chainMap D ι₀ (m + 1) q - D.p (m + 1) z') -
            (affinePlaneProj (D.p (m + 2) z) (D.w (m + 2) z) (chainMap D ι₀ (m + 1) q) -
              affinePlaneProj (D.p (m + 1) z') (D.w (m + 1) z')
                (chainMap D ι₀ (m + 1) q)) := by
          simp only [affinePlaneProj_apply]; abel
        rw [hrew]
        calc ‖normalProjCLM (D.w (m + 1) z') (chainMap D ι₀ (m + 1) q - D.p (m + 1) z') -
                (affinePlaneProj (D.p (m + 2) z) (D.w (m + 2) z) (chainMap D ι₀ (m + 1) q) -
                  affinePlaneProj (D.p (m + 1) z') (D.w (m + 1) z')
                    (chainMap D ι₀ (m + 1) q))‖
            ≤ ‖normalProjCLM (D.w (m + 1) z') (chainMap D ι₀ (m + 1) q - D.p (m + 1) z')‖ +
              ‖affinePlaneProj (D.p (m + 2) z) (D.w (m + 2) z) (chainMap D ι₀ (m + 1) q) -
                affinePlaneProj (D.p (m + 1) z') (D.w (m + 1) z')
                  (chainMap D ι₀ (m + 1) q)‖ := norm_sub_le _ _
          _ ≤ D.τ (m + 1) z' * geomScale D.r₀ D.ρ (m + 1) +
                D.τ (m + 2) z * geomScale D.r₀ D.ρ (m + 2) := add_le_add hdist_z' hpar
          _ = (D.ρ⁻¹ * D.τ (m + 1) z' + D.τ (m + 2) z) * geomScale D.r₀ D.ρ (m + 2) := by
              rw [hscale]; ring
      have hdisp := reifenbergStep_displacement_le hr2 hy
        (D.hτ_nn (m + 2) z) (add_nonneg (mul_nonneg hinv_nn (D.hτ_nn (m + 1) z'))
          (D.hτ_nn (m + 2) z))
        (fun w' hw' hcl ↦ D.hplane_same (m + 2) z hz w' hw'
          (lt_of_lt_of_le hcl (mul_le_mul_of_nonneg_right D.hsame_ge hr2.le))
          (chainMap D ι₀ (m + 1) q) hy_par)
        hdist_z
      rw [chainMap_succ]
      have hτ1 : D.τ (m + 1) z' ≤ D.ε := D.hτ_le (m + 1) z' hz'
      have hτ2 : D.τ (m + 2) z ≤ D.ε := D.hτ_le (m + 2) z hz
      have hcoeff : D.τ (m + 2) z + (D.ρ⁻¹ * D.τ (m + 1) z' + D.τ (m + 2) z) ≤
          (D.ρ⁻¹ + 2) * D.ε := by nlinarith
      exact hdisp.trans (mul_le_mul_of_nonneg_right hcoeff hr2.le)
    · push Not at hex
      rw [chainMap_succ, reifenbergStep_eq_self hr2 _ _ hex, sub_self, norm_zero]
      positivity

private lemma chainMap_disp_tail {d k : ℕ} (D : ReifenbergChain d k)
    (hε : D.ε ≤ chainEpsMax d D.ρ)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι₀_ker : ∀ q, normalProjCLM (D.w 0 D.z₀) (ι₀ q) = 0)
    {a b : ℕ} (hab : a ≤ b) (q : EuclideanSpace ℝ (Fin k)) :
    ‖chainMap D ι₀ b q - chainMap D ι₀ a q‖ ≤
      (D.ρ⁻¹ + 2) * D.ε * ((1 - D.ρ)⁻¹ * geomScale D.r₀ D.ρ (a + 1)) := by
  have hε_pos := D.hε_pos
  have hρ_pos := D.hρ_pos
  have htele : ‖chainMap D ι₀ b q - chainMap D ι₀ a q‖ ≤
      ∑ j ∈ Finset.Ico a b, ‖chainMap D ι₀ (j + 1) q - chainMap D ι₀ j q‖ := by
    induction b with
    | zero => rw [Nat.eq_zero_of_le_zero hab]; simp
    | succ b ih =>
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      · have hico : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.sum_insert (by simp)]
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (chainMap D ι₀ (b + 1) q) (chainMap D ι₀ b q) (chainMap D ι₀ a q)
        linarith [ih (Nat.lt_succ_iff.mp hlt)]
  have hsum : ∑ j ∈ Finset.Ico a b, ‖chainMap D ι₀ (j + 1) q - chainMap D ι₀ j q‖ ≤
      (D.ρ⁻¹ + 2) * D.ε * ∑ j ∈ Finset.Ico (a + 1) (b + 1), geomScale D.r₀ D.ρ j := by
    rw [Finset.mul_sum]
    have hshift : ∑ j ∈ Finset.Ico (a + 1) (b + 1), (D.ρ⁻¹ + 2) * D.ε * geomScale D.r₀ D.ρ j =
        ∑ j ∈ Finset.Ico a b, (D.ρ⁻¹ + 2) * D.ε * geomScale D.r₀ D.ρ (j + 1) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ _; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj; congr 2; omega
    rw [hshift]
    exact Finset.sum_le_sum fun j _ ↦ (chainMap_disp_norm D hε ι₀ hι₀_ker j q).2
  exact (htele.trans hsum).trans (mul_le_mul_of_nonneg_left
    (sum_geomScale_range_le D.hr₀_pos.le D.hρ_pos.le (by linarith [D.hρ_le]) (a + 1) (b + 1))
    (by positivity))

private lemma chainMap_disp_tail_std {d k : ℕ} (D : ReifenbergChain d k)
    (hε : D.ε ≤ chainEpsMax d D.ρ)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι₀_ker : ∀ q, normalProjCLM (D.w 0 D.z₀) (ι₀ q) = 0)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a - 1 ≤ b) (q : EuclideanSpace ℝ (Fin k)) :
    ‖chainMap D ι₀ b q - chainMap D ι₀ (a - 1) q‖ ≤
      (1 / 1000 : ℝ) * geomScale D.r₀ D.ρ a := by
  have h1 := chainMap_disp_tail D hε ι₀ hι₀_ker hab q
  rw [Nat.sub_add_cancel ha] at h1
  have h2 : (D.ρ⁻¹ + 2) * D.ε * ((1 - D.ρ)⁻¹ * geomScale D.r₀ D.ρ a) =
      ((D.ρ⁻¹ + 2) * (1 - D.ρ)⁻¹ * D.ε) * geomScale D.r₀ D.ρ a := by ring
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (chainEps_bounds D hε).2.2.1
    (geomScale_pos D.hr₀_pos D.hρ_pos a).le)

private lemma chainMap_freeze {d k : ℕ} (D : ReifenbergChain d k)
    (hε : D.ε ≤ chainEpsMax d D.ρ)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι₀_ker : ∀ q, normalProjCLM (D.w 0 D.z₀) (ι₀ q) = 0)
    {j₀ j : ℕ} {q : EuclideanSpace ℝ (Fin k)} (hj₀ : 1 ≤ j₀) (hlt : j₀ < j)
    (hout : ∀ z ∈ D.Z j₀,
      5 * geomScale D.r₀ D.ρ j₀ ≤ ‖chainMap D ι₀ (j₀ - 1) q - z‖) :
    ∀ z ∈ D.Z j, 6 * geomScale D.r₀ D.ρ j ≤ ‖chainMap D ι₀ (j - 1) q - z‖ := by
  have h1m_inv := (chainEps_bounds D hε).2.2.2.2.2.1
  intro z hz
  obtain ⟨zj₀, hzj₀, hanc⟩ := exists_ancestor_dist_std D hlt.le hz
  have hrj₀ := geomScale_pos D.hr₀_pos D.hρ_pos j₀
  have hanc_le : ‖z - zj₀‖ ≤ (8 / 7 : ℝ) * geomScale D.r₀ D.ρ j₀ :=
    hanc.trans (mul_le_mul_of_nonneg_right h1m_inv hrj₀.le)
  have hdisp_le := chainMap_disp_tail_std D hε ι₀ hι₀_ker hj₀ (by omega : j₀ - 1 ≤ j - 1) q
  have hout' := hout zj₀ hzj₀
  have htri := norm_sub_tri3 (chainMap D ι₀ (j₀ - 1) q) (chainMap D ι₀ (j - 1) q) z zj₀
  have hrj_le := geomScale_step_le D hlt
  nlinarith

private lemma chainMap_step_deriv {d k : ℕ} (D : ReifenbergChain d k)
    (hε : D.ε ≤ chainEpsMax d D.ρ)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι₀_ker : ∀ q, normalProjCLM (D.w 0 D.z₀) (ι₀ q) = 0)
    (q h : EuclideanSpace ℝ (Fin k))
    (j : ℕ) (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ D.Z (j + 1))
    (z' : EuclideanSpace ℝ (Fin d)) (hz' : z' ∈ D.Z j)
    (hzz' : ‖z - z'‖ < geomScale D.r₀ D.ρ j)
    (hy : ‖chainMap D ι₀ j q - z‖ < 6 * geomScale D.r₀ D.ρ (j + 1))
    (hangle_prev : ‖normalProjCLM (D.w j z') (fderiv ℝ (chainMap D ι₀ j) q h)‖ ≤
      2 * reifenbergDerivConst d * D.τ j z' * ‖fderiv ℝ (chainMap D ι₀ j) q h‖) :
    let Cd := reifenbergDerivConst d
    let K := Cd + D.ρ⁻¹
    let v := fderiv ℝ (chainMap D ι₀ j) q h
    let v' := fderiv ℝ (chainMap D ι₀ (j + 1)) q h
    let A := 12 * Cd ^ 2 * K ^ 2 * (D.τ j z' ^ 2 + D.τ (j + 1) z ^ 2)
    (1 - A) * ‖v‖ ≤ ‖v'‖ ∧ ‖v'‖ ≤ (1 + A) * ‖v‖ ∧
    (‖chainMap D ι₀ j q - z‖ < 5 * geomScale D.r₀ D.ρ (j + 1) →
      ‖normalProjCLM (D.w (j + 1) z) v'‖ ≤ 2 * Cd * D.τ (j + 1) z * ‖v'‖) := by
  dsimp only
  let Cd := reifenbergDerivConst d
  let K := Cd + D.ρ⁻¹
  let v := fderiv ℝ (chainMap D ι₀ j) q h
  let v' := fderiv ℝ (chainMap D ι₀ (j + 1)) q h
  have hCd_ge40 : (40 : ℝ) ≤ Cd := forty_le_reifenbergDerivConst d
  obtain ⟨_, _, _, hCdε, hA_eps, _, h8_inv⟩ := chainEps_bounds D hε
  have hK_ge48 : (48 : ℝ) ≤ K := by dsimp only [K]; linarith
  have hCd_le_K : Cd ≤ K := by dsimp only [K]; linarith [(inv_pos.mpr D.hρ_pos).le]
  have hv'_eq : v' = fderiv ℝ (reifenbergStep (D.Z (j + 1)) (geomScale D.r₀ D.ρ (j + 1))
      (D.p (j + 1)) (D.w (j + 1))) (chainMap D ι₀ j q) v := by
    dsimp only [v', v]; rw [chainMap_fderiv_succ, ContinuousLinearMap.comp_apply]
  have hrj := geomScale_pos D.hr₀_pos D.hρ_pos j
  have hrj1 := geomScale_pos D.hr₀_pos D.hρ_pos (j + 1)
  have hclose : ‖z - z'‖ < D.parentRadius * geomScale D.r₀ D.ρ j := by
    have := D.hparRad_ge; nlinarith
  have hy_z' : ‖chainMap D ι₀ j q - z'‖ < 4 * geomScale D.r₀ D.ρ j := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (chainMap D ι₀ j q) z z'
    have hsc1 := geomScale_step_le D (Nat.lt_succ_self j)
    linarith
  have hdist_z' := (chainMap_disp_norm D hε ι₀ hι₀_ker j q).1 z' hz' hy_z'
  have hy_par : ‖chainMap D ι₀ j q - z‖ < D.parentRadius * geomScale D.r₀ D.ρ (j + 1) :=
    lt_of_lt_of_le hy (mul_le_mul_of_nonneg_right D.hparRad_ge hrj1.le)
  have hpar := D.hplane_parent j z hz z' hz' hclose (chainMap D ι₀ j q) hy_par
  have hscale := geomScale_inv_mul D j
  have hdist_z : ‖normalProjCLM (D.w (j + 1) z) (chainMap D ι₀ j q - D.p (j + 1) z)‖ ≤
      (D.ρ⁻¹ * D.τ j z' + D.τ (j + 1) z) * geomScale D.r₀ D.ρ (j + 1) := by
    have hrew : normalProjCLM (D.w (j + 1) z) (chainMap D ι₀ j q - D.p (j + 1) z) =
        normalProjCLM (D.w j z') (chainMap D ι₀ j q - D.p j z') -
        (affinePlaneProj (D.p (j + 1) z) (D.w (j + 1) z) (chainMap D ι₀ j q) -
          affinePlaneProj (D.p j z') (D.w j z') (chainMap D ι₀ j q)) := by
      simp only [affinePlaneProj_apply]; abel
    rw [hrew]
    calc ‖normalProjCLM (D.w j z') (chainMap D ι₀ j q - D.p j z') -
            (affinePlaneProj (D.p (j + 1) z) (D.w (j + 1) z) (chainMap D ι₀ j q) -
              affinePlaneProj (D.p j z') (D.w j z') (chainMap D ι₀ j q))‖
        ≤ ‖normalProjCLM (D.w j z') (chainMap D ι₀ j q - D.p j z')‖ +
          ‖affinePlaneProj (D.p (j + 1) z) (D.w (j + 1) z) (chainMap D ι₀ j q) -
            affinePlaneProj (D.p j z') (D.w j z') (chainMap D ι₀ j q)‖ := norm_sub_le _ _
      _ ≤ D.τ j z' * geomScale D.r₀ D.ρ j + D.τ (j + 1) z * geomScale D.r₀ D.ρ (j + 1) :=
          add_le_add hdist_z' hpar
      _ = (D.ρ⁻¹ * D.τ j z' + D.τ (j + 1) z) * geomScale D.r₀ D.ρ (j + 1) := by
          rw [hscale]; ring
  let β := D.τ (j + 1) z
  let αd := D.ρ⁻¹ * D.τ j z' + D.τ (j + 1) z
  let αv := 2 * Cd * D.τ j z' + β
  have hτ'_nn : 0 ≤ D.τ j z' := D.hτ_nn j z'
  have hβ_nn : 0 ≤ β := D.hτ_nn (j + 1) z
  have hτ'_le : D.τ j z' ≤ D.ε := D.hτ_le j z' hz'
  have hβ_le : β ≤ D.ε := D.hτ_le (j + 1) z hz
  have hαd_nn : 0 ≤ αd := by dsimp only [αd]; have := D.hρ_pos; positivity
  have hαv_nn : 0 ≤ αv := by dsimp only [αv]; positivity
  have hαv_le1 : αv ≤ 1 := by dsimp only [αv]; nlinarith
  have hang_z : ‖normalProjCLM (D.w (j + 1) z) v‖ ≤ αv * ‖v‖ := by
    have hdiff_op : ‖normalProjCLM (D.w (j + 1) z) - normalProjCLM (D.w j z')‖ ≤ β := by
      rw [norm_normalProjCLM_sub_eq]; exact D.hangle_parent j z hz z' hz' hclose
    have hrew : normalProjCLM (D.w (j + 1) z) v =
        normalProjCLM (D.w j z') v +
          (normalProjCLM (D.w (j + 1) z) - normalProjCLM (D.w j z')) v := by
      simp only [sub_apply]; abel
    rw [hrew]
    calc ‖normalProjCLM (D.w j z') v +
            (normalProjCLM (D.w (j + 1) z) - normalProjCLM (D.w j z')) v‖
        ≤ ‖normalProjCLM (D.w j z') v‖ +
          ‖(normalProjCLM (D.w (j + 1) z) - normalProjCLM (D.w j z')) v‖ := norm_add_le _ _
      _ ≤ 2 * Cd * D.τ j z' * ‖v‖ + β * ‖v‖ :=
          add_le_add hangle_prev ((ContinuousLinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right hdiff_op (norm_nonneg v)))
      _ = αv * ‖v‖ := by dsimp only [αv]; ring
  obtain ⟨hpar_b, hperp_b, hint_b⟩ := reifenbergStep_pythagorean_bounds
    hrj1 (D.hsep (j + 1)) (D.hw (j + 1)) hz hy hβ_nn hαd_nn hαv_nn
    (fun w' hw' hcl ↦ D.hangle_same (j + 1) z hz w' hw'
      (lt_of_lt_of_le hcl (mul_le_mul_of_nonneg_right D.hsame_ge hrj1.le)))
    (fun w' hw' hcl ↦ D.hplane_same (j + 1) z hz w' hw'
      (lt_of_lt_of_le hcl (mul_le_mul_of_nonneg_right D.hsame_ge hrj1.le))
      (chainMap D ι₀ j q) hy_par)
    hdist_z v hang_z
  rw [← hv'_eq] at hpar_b hperp_b hint_b
  obtain ⟨hlo, hhi⟩ := reifenbergStep_bilip_step (D.hw (j + 1) z hz)
    (by positivity : 0 ≤ Cd * β * (β + αd + αv)) (by positivity : 0 ≤ Cd * (β + αd + αv))
    hαv_nn hαv_le1 hang_z hpar_b hperp_b
  have hsum_le : β + αd + αv ≤ 2 * K * (D.τ j z' + β) := by
    dsimp only [αd, αv, K]; nlinarith only [hCd_ge40, h8_inv, hτ'_nn, hβ_nn]
  have hsq_sum : (D.τ j z' + β) ^ 2 ≤ 2 * (D.τ j z' ^ 2 + β ^ 2) := by
    nlinarith only [sq_nonneg (D.τ j z' - β)]
  have hη1_le : Cd * β * (β + αd + αv) ≤ 4 * Cd * K * (D.τ j z' ^ 2 + β ^ 2) := by
    have h1 : Cd * β * (β + αd + αv) ≤ 2 * Cd * K * (β * (D.τ j z' + β)) := by
      have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ Cd * β)
      linarith only [hm]
    have h2 : β * (D.τ j z' + β) ≤ 2 * (D.τ j z' ^ 2 + β ^ 2) := by
      nlinarith only [sq_nonneg (D.τ j z' - β), hτ'_nn, hβ_nn]
    nlinarith only [h1, mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Cd * K)]
  have hαv_sq : αv ^ 2 ≤ 8 * K ^ 2 * (D.τ j z' ^ 2 + β ^ 2) := by
    have h1 : αv ≤ 2 * K * (D.τ j z' + β) := by
      dsimp only [αv]; nlinarith only [hCd_le_K, hK_ge48, hτ'_nn, hβ_nn]
    have h2 : αv ^ 2 ≤ (2 * K * (D.τ j z' + β)) ^ 2 := pow_le_pow_left₀ hαv_nn h1 2
    have h3 : (2 * K * (D.τ j z' + β)) ^ 2 ≤ 8 * K ^ 2 * (D.τ j z' ^ 2 + β ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hsq_sum (by positivity : 0 ≤ 4 * K ^ 2)
      linarith only [hm]
    linarith only [h2, h3]
  have hη2_sq : (Cd * (β + αd + αv)) ^ 2 ≤ 8 * Cd ^ 2 * K ^ 2 * (D.τ j z' ^ 2 + β ^ 2) := by
    have h1 : Cd * (β + αd + αv) ≤ 2 * Cd * K * (D.τ j z' + β) := by
      have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ Cd)
      linarith only [hm]
    have h2 : (Cd * (β + αd + αv)) ^ 2 ≤ (2 * Cd * K * (D.τ j z' + β)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (2 * Cd * K * (D.τ j z' + β)) ^ 2 ≤ 8 * Cd ^ 2 * K ^ 2 * (D.τ j z' ^ 2 + β ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hsq_sum (by positivity : 0 ≤ 4 * Cd ^ 2 * K ^ 2)
      linarith only [hm]
    linarith only [h2, h3]
  have hsq_nn : 0 ≤ D.τ j z' ^ 2 + β ^ 2 := by positivity
  have hCdK_le : Cd * K ≤ Cd ^ 2 * K ^ 2 := by
    have h1 : 1 ≤ Cd * K := by nlinarith only [hCd_ge40, hK_ge48]
    nlinarith only [h1, hCd_ge40, hK_ge48]
  have hK2_le : K ^ 2 ≤ Cd ^ 2 * K ^ 2 := by
    have h1 : 1 ≤ Cd ^ 2 := by nlinarith only [hCd_ge40]
    nlinarith only [h1, hK_ge48]
  have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
  have hlo' : (1 - 12 * Cd ^ 2 * K ^ 2 * (D.τ j z' ^ 2 + β ^ 2)) * ‖v‖ ≤ ‖v'‖ := by
    have hA_lo : Cd * β * (β + αd + αv) + αv ^ 2 ≤
        12 * Cd ^ 2 * K ^ 2 * (D.τ j z' ^ 2 + β ^ 2) := by
      nlinarith only [hη1_le, hαv_sq, hCdK_le, hK2_le, hsq_nn]
    nlinarith only [hlo, hA_lo, hv_nn]
  have hhi' : ‖v'‖ ≤ (1 + 12 * Cd ^ 2 * K ^ 2 * (D.τ j z' ^ 2 + β ^ 2)) * ‖v‖ := by
    have hA_hi : Cd * β * (β + αd + αv) + (Cd * (β + αd + αv)) ^ 2 ≤
        12 * Cd ^ 2 * K ^ 2 * (D.τ j z' ^ 2 + β ^ 2) := by
      nlinarith only [hη1_le, hη2_sq, hCdK_le, hsq_nn]
    nlinarith only [hhi, hA_hi, hv_nn]
  refine ⟨hlo', hhi', fun hint ↦ ?_⟩
  have hA_half : 12 * Cd ^ 2 * K ^ 2 * (D.τ j z' ^ 2 + β ^ 2) ≤ 1 / 2 := by
    have hsum2 : D.τ j z' ^ 2 + β ^ 2 ≤ 2 * D.ε ^ 2 :=
      (add_le_add (pow_le_pow_left₀ hτ'_nn hτ'_le 2) (pow_le_pow_left₀ hβ_nn hβ_le 2)).trans_eq
        (by ring)
    have h3 := mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ 12 * Cd ^ 2 * K ^ 2)
    linarith only [h3, hA_eps]
  have hv_le_2v' : ‖v‖ ≤ 2 * ‖v'‖ := by nlinarith only [hlo', hA_half, hv_nn]
  calc ‖normalProjCLM (D.w (j + 1) z) v'‖ ≤ Cd * β * ‖v‖ := hint_b hint
    _ ≤ Cd * β * (2 * ‖v'‖) := mul_le_mul_of_nonneg_left hv_le_2v' (by positivity)
    _ = 2 * Cd * β * ‖v'‖ := by ring

private lemma chainMap_int_angle {d k : ℕ} (D : ReifenbergChain d k)
    (hε : D.ε ≤ chainEpsMax d D.ρ)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι₀_ker : ∀ q, normalProjCLM (D.w 0 D.z₀) (ι₀ q) = 0)
    (q h : EuclideanSpace ℝ (Fin k)) (t : ℕ)
    (_hall : ∀ j, 1 ≤ j → j ≤ t →
      ∃ z ∈ D.Z j, ‖chainMap D ι₀ (j - 1) q - z‖ < 5 * geomScale D.r₀ D.ρ j) :
    ∀ j ≤ t, ∀ z ∈ D.Z j,
      (1 ≤ j → ‖chainMap D ι₀ (j - 1) q - z‖ < 5 * geomScale D.r₀ D.ρ j) →
      ‖normalProjCLM (D.w j z) (fderiv ℝ (chainMap D ι₀ j) q h)‖ ≤
        2 * reifenbergDerivConst d * D.τ j z * ‖fderiv ℝ (chainMap D ι₀ j) q h‖ := by
  have hdisp_eps := (chainEps_bounds D hε).2.1
  have hCd_pos := reifenbergDerivConst_pos d
  intro j hj
  induction j with
  | zero =>
    intro z hz _
    have hzeq : z = D.z₀ := by rw [D.hZ0] at hz; exact Finset.mem_singleton.mp hz
    subst hzeq
    rw [chainMap_fderiv_zero]
    change ‖normalProjCLM (D.w 0 D.z₀) (ι₀ h)‖ ≤ _
    rw [hι₀_ker h, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (D.hτ_nn 0 D.z₀)) (norm_nonneg _)
  | succ j ihj =>
    intro z hz hy_int
    have hy5 : ‖chainMap D ι₀ j q - z‖ < 5 * geomScale D.r₀ D.ρ (j + 1) := hy_int (Nat.succ_pos j)
    obtain ⟨z', hz', hzz', _⟩ := D.hparent j z hz
    have hprev_ang : ‖normalProjCLM (D.w j z') (fderiv ℝ (chainMap D ι₀ j) q h)‖ ≤
        2 * reifenbergDerivConst d * D.τ j z' * ‖fderiv ℝ (chainMap D ι₀ j) q h‖ := by
      refine ihj (Nat.le_of_succ_le hj) z' hz' fun hj1 ↦ ?_
      have hdisp_j := (chainMap_disp_norm D hε ι₀ hι₀_ker (j - 1) q).2
      rw [Nat.sub_add_cancel hj1] at hdisp_j
      have htri := norm_sub_tri3 (chainMap D ι₀ (j - 1) q) (chainMap D ι₀ j q) z z'
      have hrj := geomScale_pos D.hr₀_pos D.hρ_pos j
      have hsc1 := geomScale_step_le D (Nat.lt_succ_self j)
      nlinarith
    exact (chainMap_step_deriv D hε ι₀ hι₀_ker q h j z hz z' hz' hzz'
      (by linarith [geomScale_pos D.hr₀_pos D.hρ_pos (j + 1)]) hprev_ang).2.2 hy5

private lemma chainMap_bilip {d k : ℕ} (D : ReifenbergChain d k)
    (hε : D.ε ≤ chainEpsMax d D.ρ)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι₀_ker : ∀ q, normalProjCLM (D.w 0 D.z₀) (ι₀ q) = 0)
    (m : ℕ) (q h : EuclideanSpace ℝ (Fin k)) :
    (9 / 10 : ℝ) * ‖h‖ ≤ ‖fderiv ℝ (chainMap D ι₀ m) q h‖ ∧
    ‖fderiv ℝ (chainMap D ι₀ m) q h‖ ≤ (11 / 10 : ℝ) * ‖h‖ ∧
    (∀ z ∈ D.Z m, 1 ≤ m → ‖chainMap D ι₀ (m - 1) q - z‖ < 5 * geomScale D.r₀ D.ρ m →
      ‖normalProjCLM (D.w m z) (fderiv ℝ (chainMap D ι₀ m) q h)‖ ≤
        2 * reifenbergDerivConst d * D.τ m z * ‖fderiv ℝ (chainMap D ι₀ m) q h‖) := by
  classical
  let Cd := reifenbergDerivConst d
  let K := Cd + D.ρ⁻¹
  obtain ⟨_, hdisp_eps, _, _, hA_eps, h1m_inv, _⟩ := chainEps_bounds D hε
  have hz0_mem : D.z₀ ∈ D.Z 0 := by rw [D.hZ0]; exact Finset.mem_singleton_self _
  have hex_stop : ∃ k₀ ≤ m,
      (∀ j, 1 ≤ j → j < k₀ →
        ∃ z ∈ D.Z j, ‖chainMap D ι₀ (j - 1) q - z‖ < 5 * geomScale D.r₀ D.ρ j) ∧
      (∀ j, k₀ < j → j ≤ m →
        ∀ z ∈ D.Z j, 6 * geomScale D.r₀ D.ρ j ≤ ‖chainMap D ι₀ (j - 1) q - z‖) ∧
      (1 ≤ k₀ →
        ∃ z ∈ D.Z k₀, ‖chainMap D ι₀ (k₀ - 1) q - z‖ < 6 * geomScale D.r₀ D.ρ k₀) := by
    by_cases hall : ∀ j, 1 ≤ j → j ≤ m →
        ∃ z ∈ D.Z j, ‖chainMap D ι₀ (j - 1) q - z‖ < 5 * geomScale D.r₀ D.ρ j
    · refine ⟨m, le_rfl, fun j hj1 hjm ↦ hall j hj1 hjm.le, fun _ _ _ ↦ by omega, fun hm1 ↦ ?_⟩
      obtain ⟨z, hz, hy⟩ := hall m hm1 le_rfl
      exact ⟨z, hz, by linarith [geomScale_pos D.hr₀_pos D.hρ_pos m]⟩
    · push Not at hall
      have hex_out : ∃ j, 1 ≤ j ∧ j ≤ m ∧
          ∀ z ∈ D.Z j, 5 * geomScale D.r₀ D.ρ j ≤ ‖chainMap D ι₀ (j - 1) q - z‖ := by
        obtain ⟨j, hj1, hjm, hout⟩ := hall; exact ⟨j, hj1, hjm, hout⟩
      let j₀ := Nat.find hex_out
      obtain ⟨hj₀1, hj₀m, hj₀_out⟩ := Nat.find_spec hex_out
      have hlt_int : ∀ j, 1 ≤ j → j < j₀ →
          ∃ z ∈ D.Z j, ‖chainMap D ι₀ (j - 1) q - z‖ < 5 * geomScale D.r₀ D.ρ j := by
        intro j hj1 hjj₀; have hnot := Nat.find_min hex_out hjj₀; push Not at hnot
        exact hnot hj1 (by omega)
      by_cases hann : ∃ z ∈ D.Z j₀,
          ‖chainMap D ι₀ (j₀ - 1) q - z‖ < 6 * geomScale D.r₀ D.ρ j₀
      · exact ⟨j₀, hj₀m, hlt_int,
          fun j hj _ z hz ↦ chainMap_freeze D hε ι₀ hι₀_ker hj₀1 hj hj₀_out z hz, fun _ ↦ hann⟩
      · push Not at hann
        refine ⟨j₀ - 1, by omega, fun j hj1 hlt ↦ hlt_int j hj1 (by omega), ?_, ?_⟩
        · intro j hj _ z hz
          rcases (Nat.lt_iff_add_one_le.mp hj).eq_or_lt with heq | hgt
          · have hjeq : j = j₀ := by omega
            subst hjeq; exact hann z hz
          · exact chainMap_freeze D hε ι₀ hι₀_ker hj₀1 (by omega) hj₀_out z hz
        · intro hj₀2
          obtain ⟨z, hz, hy⟩ := hlt_int (j₀ - 1) hj₀2 (by omega)
          exact ⟨z, hz, by linarith [geomScale_pos D.hr₀_pos D.hρ_pos (j₀ - 1)]⟩
  obtain ⟨k₀, hk₀m, hk₀_int, hk₀_id, hk₀_last⟩ := hex_stop
  have hconst_after : ∀ j, k₀ ≤ j → j ≤ m →
      fderiv ℝ (chainMap D ι₀ j) q = fderiv ℝ (chainMap D ι₀ k₀) q := by
    intro j hkj hjm
    induction j with
    | zero => rw [Nat.eq_zero_of_le_zero hkj]
    | succ j ih =>
      rcases hkj.eq_or_lt with rfl | hlt
      · rfl
      · have hid := hk₀_id (j + 1) hlt hjm; rw [Nat.add_sub_cancel] at hid
        rw [chainMap_fderiv_succ,
          fderiv_reifenbergStep_eq_id (geomScale_pos D.hr₀_pos D.hρ_pos (j + 1)) _ _ hid,
          ContinuousLinearMap.id_comp, ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hjm)]
  have hnorm_eq_k0 : ‖fderiv ℝ (chainMap D ι₀ m) q h‖ =
      ‖fderiv ℝ (chainMap D ι₀ k₀) q h‖ := by rw [hconst_after m hk₀m le_rfl]
  have hchoose : ∀ j ≤ k₀, ∃ z ∈ D.Z j,
      (1 ≤ j → ‖chainMap D ι₀ (j - 1) q - z‖ < 6 * geomScale D.r₀ D.ρ j) ∧
      (1 ≤ j → j < k₀ → ‖chainMap D ι₀ (j - 1) q - z‖ < 5 * geomScale D.r₀ D.ρ j) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · exact ⟨D.z₀, hz0_mem, fun h ↦ by omega, fun h ↦ by omega⟩
    · rcases hj.eq_or_lt with rfl | hlt
      · obtain ⟨z, hz, hy⟩ := hk₀_last hj1; exact ⟨z, hz, fun _ ↦ hy, fun _ h ↦ by omega⟩
      · obtain ⟨z, hz, hy⟩ := hk₀_int j hj1 hlt
        exact ⟨z, hz, fun _ ↦ by linarith [geomScale_pos D.hr₀_pos D.hρ_pos j], fun _ _ ↦ hy⟩
  choose seq hseqZ hseq6 hseq5 using fun j (hj : j ≤ k₀) ↦ hchoose j hj
  let seq' : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ if hj : j ≤ k₀ then seq j hj else D.z₀
  have hseq_cone : ∀ j ≤ k₀,
      seq' j ∈ D.Z j ∧ ‖seq' j - seq' k₀‖ < D.coneRadius * geomScale D.r₀ D.ρ j := by
    intro j hj
    simp only [seq', hj, le_rfl, ↓reduceDIte]
    refine ⟨hseqZ j hj, ?_⟩
    have hrj := geomScale_pos D.hr₀_pos D.hρ_pos j
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right D.hconeRad_ge hrj.le)
    rcases hj.eq_or_lt with rfl | hlt
    · rw [sub_self, norm_zero]; positivity
    · rcases Nat.eq_zero_or_pos j with rfl | hj1
      · have h0 : seq 0 hj = D.z₀ := by
          have := hseqZ 0 hj; rw [D.hZ0] at this; exact Finset.mem_singleton.mp this
        rw [h0, norm_sub_rev]
        obtain ⟨z0', hz0', hanc⟩ := exists_ancestor_dist_std D (Nat.zero_le k₀) (hseqZ k₀ le_rfl)
        have hz0'eq : z0' = D.z₀ := by rw [D.hZ0] at hz0'; exact Finset.mem_singleton.mp hz0'
        subst hz0'eq
        linarith [hanc.trans (mul_le_mul_of_nonneg_right h1m_inv hrj.le)]
      · have hk₀1 : 1 ≤ k₀ := by omega
        have h1 := hseq6 j hj hj1
        have h2 := hseq6 k₀ le_rfl hk₀1
        have hdisp := chainMap_disp_tail_std D hε ι₀ hι₀_ker hj1 (by omega : j - 1 ≤ k₀ - 1) q
        have hrk₀ := geomScale_step_le D hlt
        have htri := norm_sub_tri3 (seq j hj) (chainMap D ι₀ (j - 1) q)
          (chainMap D ι₀ (k₀ - 1) q) (seq k₀ le_rfl)
        rw [norm_sub_rev (chainMap D ι₀ (j - 1) q) (chainMap D ι₀ (k₀ - 1) q)] at htri
        linarith
  have hpar_ex : ∀ j, j < k₀ →
      ∃ z' ∈ D.Z j, ‖seq' (j + 1) - z'‖ < geomScale D.r₀ D.ρ j := by
    intro j hj
    obtain ⟨z', hz', hdist, _⟩ := D.hparent j (seq' (j + 1)) (hseq_cone (j + 1) (by omega)).1
    exact ⟨z', hz', hdist⟩
  choose par hparZ hpardist using fun j (hj : j < k₀) ↦ hpar_ex j hj
  let par' : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ if hj : j < k₀ then par j hj else seq' k₀
  have hpar_cone : ∀ j ≤ k₀,
      par' j ∈ D.Z j ∧ ‖par' j - seq' k₀‖ < D.coneRadius * geomScale D.r₀ D.ρ j := by
    intro j hj
    rcases hj.eq_or_lt with rfl | hlt
    · simp only [par', lt_irrefl, ↓reduceDIte]; exact hseq_cone j le_rfl
    · simp only [par', hlt, ↓reduceDIte]; refine ⟨hparZ j hlt, ?_⟩
      have h1 := hpardist j hlt
      have h2 := (hseq_cone (j + 1) (Nat.succ_le_of_lt hlt)).2
      have htri := norm_sub_le_norm_sub_add_norm_sub (par j hlt) (seq' (j + 1)) (seq' k₀)
      rw [norm_sub_rev (par j hlt) (seq' (j + 1))] at htri
      have hrj := geomScale_pos D.hr₀_pos D.hρ_pos j
      have hCR_nn : 0 ≤ D.coneRadius := by linarith [D.hconeRad_ge]
      have hsc_cone : D.coneRadius * geomScale D.r₀ D.ρ (j + 1) ≤
          D.coneRadius * ((1 / 8 : ℝ) * geomScale D.r₀ D.ρ j) :=
        mul_le_mul_of_nonneg_left (geomScale_step_le D (Nat.lt_succ_self j)) hCR_nn
      have h8 : 1 * geomScale D.r₀ D.ρ j + D.coneRadius * ((1 / 8 : ℝ) * geomScale D.r₀ D.ρ j) ≤
          D.coneRadius * geomScale D.r₀ D.ρ j := by
        have h7 : 1 + D.coneRadius * (1 / 8 : ℝ) ≤ D.coneRadius := by linarith [D.hconeRad_ge]
        nlinarith [mul_le_mul_of_nonneg_right h7 hrj.le]
      linarith
  have hsum_seq := D.hcone k₀ (seq' k₀) (hseq_cone k₀ le_rfl).1 seq' hseq_cone
  have hsum_par := D.hcone k₀ (seq' k₀) (hseq_cone k₀ le_rfl).1 par' hpar_cone
  let a : ℕ → ℝ := fun j ↦
    12 * Cd ^ 2 * K ^ 2 * (D.τ j (par' j) ^ 2 + D.τ (j + 1) (seq' (j + 1)) ^ 2)
  have ha_nn : ∀ j ∈ Finset.range k₀, 0 ≤ a j := fun j _ ↦ by
    dsimp only [a]; have := D.hρ_pos; positivity
  have ha_sum : ∑ j ∈ Finset.range k₀, a j ≤ 1 / 100 := by
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ k₀)) (fun _ _ _ ↦ sq_nonneg _)).trans hsum_par
    have h2 : ∑ j ∈ Finset.range k₀, D.τ (j + 1) (seq' (j + 1)) ^ 2 ≤ D.ε ^ 2 := by
      have hshift : ∑ j ∈ Finset.range k₀, D.τ (j + 1) (seq' (j + 1)) ^ 2 ≤
          ∑ j ∈ Finset.range (k₀ + 1), D.τ j (seq' j) ^ 2 := by
        rw [Finset.sum_range_succ']; linarith [sq_nonneg (D.τ 0 (seq' 0))]
      exact hshift.trans hsum_seq
    have hsplit : ∑ j ∈ Finset.range k₀, a j =
        12 * Cd ^ 2 * K ^ 2 * ((∑ j ∈ Finset.range k₀, D.τ j (par' j) ^ 2) +
          ∑ j ∈ Finset.range k₀, D.τ (j + 1) (seq' (j + 1)) ^ 2) := by
      dsimp only [a]; rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsplit]
    have hCK_nn : 0 ≤ Cd ^ 2 * K ^ 2 := by dsimp only [Cd, K]; positivity
    nlinarith
  have ha_le1 : ∀ j ∈ Finset.range k₀, a j ≤ 1 := fun j hj ↦ by
    linarith [Finset.single_le_sum ha_nn hj]
  have hprod : ∀ t ≤ k₀,
      (∏ j ∈ Finset.range t, (1 - a j)) * ‖h‖ ≤ ‖fderiv ℝ (chainMap D ι₀ t) q h‖ ∧
      ‖fderiv ℝ (chainMap D ι₀ t) q h‖ ≤ (∏ j ∈ Finset.range t, (1 + a j)) * ‖h‖ := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.prod_empty, one_mul, chainMap_fderiv_zero]
      change ‖h‖ ≤ ‖ι₀ h‖ ∧ ‖ι₀ h‖ ≤ ‖h‖
      rw [ι₀.norm_map]; exact ⟨le_rfl, le_rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨ih_lo, ih_hi⟩ := ih (Nat.le_of_succ_le ht)
      have ht_lt : t < k₀ := Nat.lt_of_succ_le ht
      have hzt : seq' (t + 1) ∈ D.Z (t + 1) := (hseq_cone (t + 1) ht).1
      have hzt' : par' t ∈ D.Z t := (hpar_cone t (Nat.le_of_succ_le ht)).1
      have hdist_par : ‖seq' (t + 1) - par' t‖ < geomScale D.r₀ D.ρ t := by
        simp only [par', ht_lt, ↓reduceDIte]; exact hpardist t ht_lt
      have hy_t : ‖chainMap D ι₀ t q - seq' (t + 1)‖ < 6 * geomScale D.r₀ D.ρ (t + 1) := by
        simp only [seq', ht, ↓reduceDIte]; exact hseq6 (t + 1) ht (Nat.succ_pos t)
      have hang_prev :
          ‖normalProjCLM (D.w t (par' t)) (fderiv ℝ (chainMap D ι₀ t) q h)‖ ≤
          2 * Cd * D.τ t (par' t) * ‖fderiv ℝ (chainMap D ι₀ t) q h‖ := by
        refine chainMap_int_angle D hε ι₀ hι₀_ker q h t
          (fun j hj1 hjt ↦ hk₀_int j hj1 (lt_of_le_of_lt hjt ht_lt))
          t le_rfl (par' t) hzt' fun ht1 ↦ ?_
        have hdisp_t := (chainMap_disp_norm D hε ι₀ hι₀_ker (t - 1) q).2
        rw [Nat.sub_add_cancel ht1] at hdisp_t
        have htri := norm_sub_tri3 (chainMap D ι₀ (t - 1) q) (chainMap D ι₀ t q)
          (seq' (t + 1)) (par' t)
        have hrt := geomScale_pos D.hr₀_pos D.hρ_pos t
        have hsc1 := geomScale_step_le D (Nat.lt_succ_self t)
        nlinarith
      obtain ⟨hlo_t, hhi_t, _⟩ := chainMap_step_deriv D hε ι₀ hι₀_ker q h t
        (seq' (t + 1)) hzt (par' t) hzt' hdist_par hy_t hang_prev
      have hat_mem : t ∈ Finset.range k₀ := Finset.mem_range.mpr ht_lt
      have h1m_nn : 0 ≤ 1 - a t := by linarith [ha_le1 t hat_mem]
      have h1p_nn : 0 ≤ 1 + a t := by linarith [ha_nn t hat_mem]
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_left ih_lo h1m_nn],
        by nlinarith [mul_le_mul_of_nonneg_left ih_hi h1p_nn]⟩
  obtain ⟨hk₀_lo, hk₀_hi⟩ := hprod k₀ le_rfl
  have hprod_lo : (9 / 10 : ℝ) ≤ ∏ j ∈ Finset.range k₀, (1 - a j) := by
    linarith [prod_one_sub_ge_one_sub_sum (Finset.range k₀) a ha_nn ha_le1]
  have hprod_hi : ∏ j ∈ Finset.range k₀, (1 + a j) ≤ 11 / 10 := by
    have h1 := prod_one_add_le_exp_sum (Finset.range k₀) a ha_nn
    have h2 : Real.exp (∑ j ∈ Finset.range k₀, a j) ≤ Real.exp (1 / 100 : ℝ) :=
      Real.exp_le_exp.mpr ha_sum
    have h3 : Real.exp (1 / 100 : ℝ) ≤ 11 / 10 := by
      have := Real.exp_bound' (x := (1 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 2)
        (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, pow_one, div_one, Nat.cast_one, Nat.cast_mul,
        Nat.cast_ofNat] at this
      norm_num at this; linarith
    linarith
  rw [hnorm_eq_k0]
  refine ⟨(mul_le_mul_of_nonneg_right hprod_lo (norm_nonneg h)).trans hk₀_lo,
    hk₀_hi.trans (mul_le_mul_of_nonneg_right hprod_hi (norm_nonneg h)), ?_⟩
  intro z hz hm1 hy5
  rw [← hconst_after m hk₀m le_rfl]
  have hall_int : ∀ j, 1 ≤ j → j ≤ m →
      ∃ zj ∈ D.Z j, ‖chainMap D ι₀ (j - 1) q - zj‖ < 5 * geomScale D.r₀ D.ρ j := by
    intro j hj1 hjm
    rcases hjm.eq_or_lt with rfl | hlt
    · exact ⟨z, hz, hy5⟩
    · obtain ⟨zj, hzj, hanc⟩ := exists_ancestor_dist_std D hlt.le hz
      refine ⟨zj, hzj, ?_⟩
      have hrj := geomScale_pos D.hr₀_pos D.hρ_pos j
      have hanc_le : ‖z - zj‖ ≤ (8 / 7 : ℝ) * geomScale D.r₀ D.ρ j :=
        hanc.trans (mul_le_mul_of_nonneg_right h1m_inv hrj.le)
      have hdisp := chainMap_disp_tail_std D hε ι₀ hι₀_ker hj1 (by omega : j - 1 ≤ m - 1) q
      have hrm := geomScale_step_le D hlt
      have htri := norm_sub_tri3 (chainMap D ι₀ (j - 1) q) (chainMap D ι₀ (m - 1) q) z zj
      linarith
  exact chainMap_int_angle D hε ι₀ hι₀_ker q h m hall_int m le_rfl z hz (fun _ ↦ hy5)

private lemma chainMap_opNorm_le {d k : ℕ} (D : ReifenbergChain d k)
    (hε : D.ε ≤ chainEpsMax d D.ρ)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι₀_ker : ∀ q, normalProjCLM (D.w 0 D.z₀) (ι₀ q) = 0)
    (m : ℕ) (q : EuclideanSpace ℝ (Fin k)) :
    ‖fderiv ℝ (chainMap D ι₀ m) q‖ ≤ 11 / 10 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦
    (chainMap_bilip D hε ι₀ hι₀_ker m q h).2.1

private lemma chainMap_lip {d k : ℕ} (D : ReifenbergChain d k)
    (hε : D.ε ≤ chainEpsMax d D.ρ)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι₀_ker : ∀ q, normalProjCLM (D.w 0 D.z₀) (ι₀ q) = 0)
    (m : ℕ) (q₁ q₂ : EuclideanSpace ℝ (Fin k)) :
    ‖chainMap D ι₀ m q₁ - chainMap D ι₀ m q₂‖ ≤ (11 / 10 : ℝ) * ‖q₁ - q₂‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := chainMap D ι₀ m) (s := Set.univ)
    (fun q _ ↦ chainMap_differentiableAt D ι₀ m q)
    (fun q _ ↦ chainMap_opNorm_le D hε ι₀ hι₀_ker m q)
    convex_univ (Set.mem_univ q₂) (Set.mem_univ q₁)

private lemma chainMap_deriv_lip {d k : ℕ} (D : ReifenbergChain d k)
    (hε : D.ε ≤ chainEpsMax d D.ρ)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι₀_ker : ∀ q, normalProjCLM (D.w 0 D.z₀) (ι₀ q) = 0)
    (m : ℕ) (q₁ q₂ : EuclideanSpace ℝ (Fin k))
    (hint : ∀ j, 1 ≤ j → j ≤ m →
      ∃ z ∈ D.Z j, chainMap D ι₀ (j - 1) q₁ ∈ ball z (5 * geomScale D.r₀ D.ρ j) ∧
        chainMap D ι₀ (j - 1) q₂ ∈ ball z (5 * geomScale D.r₀ D.ρ j)) :
    ‖fderiv ℝ (chainMap D ι₀ m) q₁ - fderiv ℝ (chainMap D ι₀ m) q₂‖ ≤
      4 * (200 * (15 : ℝ) ^ (3 * d)) * D.ε / geomScale D.r₀ D.ρ m * ‖q₁ - q₂‖ := by
  let CL : ℝ := 200 * (15 : ℝ) ^ (3 * d)
  have hCL_pos : 0 < CL := by dsimp only [CL]; positivity
  have hε_pos := D.hε_pos
  have hCdε := (chainEps_bounds D hε).2.2.2.1
  induction m with
  | zero =>
    rw [chainMap_fderiv_zero, chainMap_fderiv_zero, sub_self, norm_zero]
    have := geomScale_pos D.hr₀_pos D.hρ_pos 0; positivity
  | succ m ih =>
    obtain ⟨z, hz, hy₁, hy₂⟩ := hint (m + 1) (Nat.succ_pos m) le_rfl
    have hih := ih fun j hj1 hjm ↦ hint j hj1 (Nat.le_succ_of_le hjm)
    let σ := reifenbergStep (D.Z (m + 1)) (geomScale D.r₀ D.ρ (m + 1))
      (D.p (m + 1)) (D.w (m + 1))
    have hr1 := geomScale_pos D.hr₀_pos D.hρ_pos (m + 1)
    obtain ⟨hσ_op, hσ_lip⟩ := reifenbergStep_fderiv_lip_on_interior
      hr1 (D.hsep (m + 1)) hz (D.hw (m + 1) z hz) (D.hτ_nn (m + 1) z)
      (fun w' hw' hcl ↦ D.hangle_same (m + 1) z hz w' hw'
        (lt_of_lt_of_le hcl (mul_le_mul_of_nonneg_right D.hsame_ge hr1.le)))
      (fun w' hw' hcl y hy ↦ D.hplane_same (m + 1) z hz w' hw'
        (lt_of_lt_of_le hcl (mul_le_mul_of_nonneg_right D.hsame_ge hr1.le)) y
        (by have hlt : ‖y - z‖ < 5 * geomScale D.r₀ D.ρ (m + 1) := by
              simpa only [mem_ball, dist_eq_norm] using hy
            have := D.hparRad_ge; nlinarith))
    have hσ_op2 : ‖fderiv ℝ σ (chainMap D ι₀ m q₂)‖ ≤ 2 := by
      have h1 := hσ_op (chainMap D ι₀ m q₂) hy₂
      have hτ : D.τ (m + 1) z ≤ D.ε := D.hτ_le (m + 1) z hz
      have hCd_eq : (15 : ℝ) ^ (2 * d) = reifenbergDerivConst d / 40 := by
        rw [reifenbergDerivConst_eq]; ring
      have := reifenbergDerivConst_pos d; nlinarith
    have hσ_lip' :
        ‖fderiv ℝ σ (chainMap D ι₀ m q₁) - fderiv ℝ σ (chainMap D ι₀ m q₂)‖ ≤
        CL * D.ε / geomScale D.r₀ D.ρ (m + 1) * ((11 / 10 : ℝ) * ‖q₁ - q₂‖) := by
      have h1 := hσ_lip (chainMap D ι₀ m q₁) hy₁ (chainMap D ι₀ m q₂) hy₂
      have hτ : D.τ (m + 1) z ≤ D.ε := D.hτ_le (m + 1) z hz
      have h2 : CL * D.τ (m + 1) z / geomScale D.r₀ D.ρ (m + 1) ≤
          CL * D.ε / geomScale D.r₀ D.ρ (m + 1) := by gcongr
      exact h1.trans (mul_le_mul h2 (chainMap_lip D hε ι₀ hι₀_ker m q₁ q₂)
        (norm_nonneg _) (by positivity))
    rw [chainMap_fderiv_succ, chainMap_fderiv_succ]
    have hsplit :
        (fderiv ℝ σ (chainMap D ι₀ m q₁)).comp (fderiv ℝ (chainMap D ι₀ m) q₁) -
          (fderiv ℝ σ (chainMap D ι₀ m q₂)).comp (fderiv ℝ (chainMap D ι₀ m) q₂) =
        (fderiv ℝ σ (chainMap D ι₀ m q₁) - fderiv ℝ σ (chainMap D ι₀ m q₂)).comp
          (fderiv ℝ (chainMap D ι₀ m) q₁) +
        (fderiv ℝ σ (chainMap D ι₀ m q₂)).comp
          (fderiv ℝ (chainMap D ι₀ m) q₁ - fderiv ℝ (chainMap D ι₀ m) q₂) := by
      apply ContinuousLinearMap.ext; intro v; simp [ContinuousLinearMap.comp_apply]
    rw [hsplit]
    have hscale := geomScale_succ D.r₀ D.ρ m
    have hrm := geomScale_pos D.hr₀_pos D.hρ_pos m
    have hterm1 :
        ‖(fderiv ℝ σ (chainMap D ι₀ m q₁) - fderiv ℝ σ (chainMap D ι₀ m q₂)).comp
          (fderiv ℝ (chainMap D ι₀ m) q₁)‖ ≤
        (121 / 100 : ℝ) * (CL * D.ε / geomScale D.r₀ D.ρ (m + 1)) * ‖q₁ - q₂‖ := by
      have hcomp := ContinuousLinearMap.opNorm_comp_le
        (fderiv ℝ σ (chainMap D ι₀ m q₁) - fderiv ℝ σ (chainMap D ι₀ m q₂))
        (fderiv ℝ (chainMap D ι₀ m) q₁)
      have hmul := mul_le_mul hσ_lip' (chainMap_opNorm_le D hε ι₀ hι₀_ker m q₁)
        (norm_nonneg _) (by positivity)
      linarith only [hcomp, hmul, show (CL * D.ε / geomScale D.r₀ D.ρ (m + 1) *
        ((11 / 10 : ℝ) * ‖q₁ - q₂‖)) * (11 / 10 : ℝ) =
        (121 / 100 : ℝ) * (CL * D.ε / geomScale D.r₀ D.ρ (m + 1)) * ‖q₁ - q₂‖ by ring]
    have hterm2 :
        ‖(fderiv ℝ σ (chainMap D ι₀ m q₂)).comp
          (fderiv ℝ (chainMap D ι₀ m) q₁ - fderiv ℝ (chainMap D ι₀ m) q₂)‖ ≤
        1 * (CL * D.ε / geomScale D.r₀ D.ρ (m + 1)) * ‖q₁ - q₂‖ := by
      have h8ρ : 8 * D.ρ ≤ 1 := by linarith [D.hρ_le]
      have hnn : 0 ≤ CL * D.ε / geomScale D.r₀ D.ρ (m + 1) * ‖q₁ - q₂‖ := by positivity
      have hcomp := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ σ (chainMap D ι₀ m q₂))
        (fderiv ℝ (chainMap D ι₀ m) q₁ - fderiv ℝ (chainMap D ι₀ m) q₂)
      have hmul := mul_le_mul hσ_op2 hih (norm_nonneg _) (by norm_num)
      have heq : 2 * (4 * CL * D.ε / geomScale D.r₀ D.ρ m * ‖q₁ - q₂‖) =
          (8 * D.ρ) * (CL * D.ε / geomScale D.r₀ D.ρ (m + 1) * ‖q₁ - q₂‖) := by
        rw [hscale]; field_simp [D.hρ_pos.ne', hrm.ne']; ring
      have hbd := mul_le_mul_of_nonneg_right h8ρ hnn
      linarith only [hcomp, hmul, heq, hbd]
    have htri := norm_add_le
      ((fderiv ℝ σ (chainMap D ι₀ m q₁) - fderiv ℝ σ (chainMap D ι₀ m q₂)).comp
        (fderiv ℝ (chainMap D ι₀ m) q₁))
      ((fderiv ℝ σ (chainMap D ι₀ m q₂)).comp
        (fderiv ℝ (chainMap D ι₀ m) q₁ - fderiv ℝ (chainMap D ι₀ m) q₂))
    have hnn : 0 ≤ CL * D.ε / geomScale D.r₀ D.ρ (m + 1) * ‖q₁ - q₂‖ := by positivity
    linarith [htri, hterm1, hterm2, show 4 * CL * D.ε / geomScale D.r₀ D.ρ (m + 1) * ‖q₁ - q₂‖ =
      4 * (CL * D.ε / geomScale D.r₀ D.ρ (m + 1) * ‖q₁ - q₂‖) by ring]

private lemma chainMap_section {d k : ℕ} (D : ReifenbergChain d k)
    (hε : D.ε ≤ chainEpsMax d D.ρ)
    (ι₀ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι₀_ker : ∀ q, normalProjCLM (D.w 0 D.z₀) (ι₀ q) = 0)
    (hι₀_surj : ∀ v, normalProjCLM (D.w 0 D.z₀) v = 0 → ∃ q, ι₀ q = v)
    (m : ℕ) :
    ∀ z ∈ D.Z m, ∀ u : EuclideanSpace ℝ (Fin d),
      normalProjCLM (D.w m z) (u - D.p m z) = 0 →
      ‖u - z‖ ≤ (5 / 4 : ℝ) * geomScale D.r₀ D.ρ m →
      ∃ q : EuclideanSpace ℝ (Fin k),
        affinePlaneProj (D.p m z) (D.w m z) (chainMap D ι₀ m q) = u ∧
        ‖chainMap D ι₀ m q - u‖ ≤ D.τ m z * geomScale D.r₀ D.ρ m := by
  let Cd := reifenbergDerivConst d
  let CL : ℝ := 200 * (15 : ℝ) ^ (3 * d)
  obtain ⟨h100, hdisp_eps, _, hCdε, _, h1m_inv, _⟩ := chainEps_bounds D hε
  have hε_pos := D.hε_pos
  have hCd_pos := reifenbergDerivConst_pos d
  have hCL_eps : 12 * CL * D.ε ≤ 1 / 5 := by
    have h15 : (15 : ℝ) ^ (3 * d) ≤ (15 : ℝ) ^ (4 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hCd2 : Cd ^ 2 = 1600 * (15 : ℝ) ^ (4 * d) := by
      dsimp only [Cd]
      rw [reifenbergDerivConst_eq, mul_pow, ← pow_mul, show 2 * d * 2 = 4 * d by omega]; norm_num
    have h1 : 12 * CL ≤ 2 * Cd ^ 2 := by dsimp only [CL]; nlinarith
    have hCdK : Cd ^ 2 * D.ε ≤ Cd * (Cd + D.ρ⁻¹) * D.ε := by
      have hK_le : Cd ≤ Cd + D.ρ⁻¹ := by linarith [(inv_pos.mpr D.hρ_pos).le]
      have hmul := mul_le_mul_of_nonneg_left hK_le hCd_pos.le
      have hmul2 := mul_le_mul_of_nonneg_right hmul hε_pos.le
      linarith only [hmul2]
    nlinarith [mul_le_mul_of_nonneg_right h1 hε_pos.le]
  induction m with
  | zero =>
    intro z hz u hu _
    have hzeq : z = D.z₀ := by rw [D.hZ0] at hz; exact Finset.mem_singleton.mp hz
    subst hzeq
    obtain ⟨q, hq⟩ := hι₀_surj (u - D.p 0 D.z₀) hu
    have hTq : chainMap D ι₀ 0 q = u := by rw [chainMap_zero, hq]; abel
    refine ⟨q, by rw [hTq, affinePlaneProj_apply, hu, sub_zero], ?_⟩
    rw [hTq, sub_self, norm_zero]
    exact mul_nonneg (D.hτ_nn 0 D.z₀) (geomScale_pos D.hr₀_pos D.hρ_pos 0).le
  | succ m ih =>
    intro z hz u hu huz
    obtain ⟨z', hz', hzz', hznorm⟩ := D.hparent m z hz
    let u' := affinePlaneProj (D.p m z') (D.w m z') z
    have hu'_ker : normalProjCLM (D.w m z') (u' - D.p m z') = 0 :=
      normalProjCLM_affinePlaneProj_sub (D.p m z') (D.hw m z' hz') z
    have hu'_dist_z : ‖u' - z‖ ≤ D.parentTol * geomScale D.r₀ D.ρ m := by
      have hrew : u' - z = -normalProjCLM (D.w m z') (z - D.p m z') := by
        dsimp only [u']; rw [affinePlaneProj_apply]; abel
      rw [hrew, norm_neg]; exact hznorm
    have hrm := geomScale_pos D.hr₀_pos D.hρ_pos m
    have hr1 := geomScale_pos D.hr₀_pos D.hρ_pos (m + 1)
    have hpar_le_quarter : D.parentTol ≤ 1 / 4 := by linarith [D.hpar_le, D.hρ_le]
    have hu'_dist_z' : ‖u' - z'‖ ≤ (5 / 4 : ℝ) * geomScale D.r₀ D.ρ m := by
      nlinarith only [norm_sub_le_norm_sub_add_norm_sub u' z z', hu'_dist_z, hzz',
        hrm, hpar_le_quarter]
    obtain ⟨q₀, _, hq₀_dist⟩ := ih z' hz' u' hu'_ker hu'_dist_z'
    have hscale := geomScale_inv_mul D m
    have hpar_inv : D.parentTol * D.ρ⁻¹ ≤ 1 / 100 := by
      have := mul_le_mul_of_nonneg_right D.hpar_le (inv_pos.mpr D.hρ_pos).le
      calc D.parentTol * D.ρ⁻¹ ≤ (D.ρ / 100) * D.ρ⁻¹ := this
        _ = 1 / 100 := by field_simp [D.hρ_pos.ne']
    have hε_inv : D.ε * D.ρ⁻¹ ≤ 1 / 100 := by
      have hinv_nn := (inv_pos.mpr D.hρ_pos).le; nlinarith only [hdisp_eps, hinv_nn]
    have hTq₀_prev :
        ‖chainMap D ι₀ m q₀ - z‖ ≤ (1 / 50 : ℝ) * geomScale D.r₀ D.ρ (m + 1) := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (chainMap D ι₀ m q₀) u' z
      have hτ' : D.τ m z' ≤ D.ε := D.hτ_le m z' hz'
      rw [hscale] at hq₀_dist hu'_dist_z
      have h1 : D.τ m z' * (D.ρ⁻¹ * geomScale D.r₀ D.ρ (m + 1)) ≤
          (1 / 100 : ℝ) * geomScale D.r₀ D.ρ (m + 1) := by
        calc D.τ m z' * (D.ρ⁻¹ * geomScale D.r₀ D.ρ (m + 1))
            ≤ (D.ε * D.ρ⁻¹) * geomScale D.r₀ D.ρ (m + 1) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hτ' (inv_pos.mpr D.hρ_pos).le) hr1.le
          _ ≤ (1 / 100 : ℝ) * geomScale D.r₀ D.ρ (m + 1) := mul_le_mul_of_nonneg_right hε_inv hr1.le
      have h2 : D.parentTol * (D.ρ⁻¹ * geomScale D.r₀ D.ρ (m + 1)) ≤
          (1 / 100 : ℝ) * geomScale D.r₀ D.ρ (m + 1) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpar_inv hr1.le
      linarith
    have hTq₀_cur :
        ‖chainMap D ι₀ (m + 1) q₀ - z‖ ≤ (1 / 25 : ℝ) * geomScale D.r₀ D.ρ (m + 1) := by
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (chainMap D ι₀ (m + 1) q₀) (chainMap D ι₀ m q₀) z
      nlinarith only [htri, (chainMap_disp_norm D hε ι₀ hι₀_ker m q₀).2, hTq₀_prev, hdisp_eps, hr1]
    have hclose_u :
        ‖chainMap D ι₀ (m + 1) q₀ - u‖ ≤ (3 / 2 : ℝ) * geomScale D.r₀ D.ρ (m + 1) := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (chainMap D ι₀ (m + 1) q₀) z u
      rw [norm_sub_rev z u] at htri; linarith only [htri, hTq₀_cur, huz, hr1]
    have hexp : ∀ h : EuclideanSpace ℝ (Fin k),
        (4 / 5 : ℝ) * ‖h‖ ≤
          ‖tangentProjCLM (D.w (m + 1) z) (fderiv ℝ (chainMap D ι₀ (m + 1)) q₀ h)‖ := by
      intro h
      obtain ⟨hlo, hhi, hang⟩ := chainMap_bilip D hε ι₀ hι₀_ker (m + 1) q₀ h
      have hang0 := hang z hz (Nat.succ_pos m)
        (by rw [Nat.add_sub_cancel]; linarith only [hTq₀_prev, hr1])
      have htri : ‖fderiv ℝ (chainMap D ι₀ (m + 1)) q₀ h‖ ≤
          ‖tangentProjCLM (D.w (m + 1) z) (fderiv ℝ (chainMap D ι₀ (m + 1)) q₀ h)‖ +
          ‖normalProjCLM (D.w (m + 1) z) (fderiv ℝ (chainMap D ι₀ (m + 1)) q₀ h)‖ := by
        have : fderiv ℝ (chainMap D ι₀ (m + 1)) q₀ h =
            tangentProjCLM (D.w (m + 1) z) (fderiv ℝ (chainMap D ι₀ (m + 1)) q₀ h) +
            normalProjCLM (D.w (m + 1) z) (fderiv ℝ (chainMap D ι₀ (m + 1)) q₀ h) := by
          rw [tangentProjCLM_apply]; abel
        conv_lhs => rw [this]
        exact norm_add_le _ _
      have hτz : D.τ (m + 1) z ≤ D.ε := D.hτ_le (m + 1) z hz
      have hperp_le :
          ‖normalProjCLM (D.w (m + 1) z) (fderiv ℝ (chainMap D ι₀ (m + 1)) q₀ h)‖ ≤
          (1 / 10 : ℝ) * ‖h‖ := by
        have h1 : 2 * Cd * D.τ (m + 1) z ≤ 2 * Cd * D.ε := by nlinarith only [hτz, hCd_pos]
        have h2 : 2 * Cd * D.ε * (11 / 10 : ℝ) ≤ 1 / 10 := by linarith only [hCdε]
        calc ‖normalProjCLM (D.w (m + 1) z) (fderiv ℝ (chainMap D ι₀ (m + 1)) q₀ h)‖
            ≤ 2 * Cd * D.τ (m + 1) z * ‖fderiv ℝ (chainMap D ι₀ (m + 1)) q₀ h‖ := hang0
          _ ≤ (2 * Cd * D.ε) * ((11 / 10 : ℝ) * ‖h‖) :=
              mul_le_mul h1 hhi (norm_nonneg _) (by positivity)
          _ ≤ (1 / 10 : ℝ) * ‖h‖ := by
              rw [show (2 * Cd * D.ε) * ((11 / 10 : ℝ) * ‖h‖) =
                (2 * Cd * D.ε * (11 / 10 : ℝ)) * ‖h‖ by ring]
              exact mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
      linarith only [hlo, htri, hperp_le]
    have hball_int : ∀ q ∈ closedBall q₀ (3 * geomScale D.r₀ D.ρ (m + 1)),
        ∀ j, 1 ≤ j → j ≤ m + 1 →
        ∃ zj ∈ D.Z j, chainMap D ι₀ (j - 1) q ∈ ball zj (5 * geomScale D.r₀ D.ρ j) ∧
          chainMap D ι₀ (j - 1) q₀ ∈ ball zj (5 * geomScale D.r₀ D.ρ j) := by
      intro q hq j hj1 hjm
      rw [mem_closedBall, dist_eq_norm] at hq
      obtain ⟨zj, hzj, hanc⟩ := exists_ancestor_dist_std D hjm hz
      have hrj := geomScale_pos D.hr₀_pos D.hρ_pos j
      have hdisp_q0 := chainMap_disp_tail_std D hε ι₀ hι₀_ker hj1 (by omega : j - 1 ≤ m) q₀
      have hanc_le : ‖z - zj‖ ≤ (8 / 7 : ℝ) * geomScale D.r₀ D.ρ j :=
        hanc.trans (mul_le_mul_of_nonneg_right h1m_inv hrj.le)
      have hrm1_le : geomScale D.r₀ D.ρ (m + 1) ≤ geomScale D.r₀ D.ρ j :=
        geomScale_le_of_le D.hr₀_pos.le D.hρ_pos.le (by linarith [D.hρ_le]) hjm
      have htri0 := norm_sub_tri3 (chainMap D ι₀ (j - 1) q₀) (chainMap D ι₀ m q₀) z zj
      refine ⟨zj, hzj, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have hq_q0 : ‖chainMap D ι₀ (j - 1) q - chainMap D ι₀ (j - 1) q₀‖ ≤
            (11 / 10 : ℝ) * (3 * geomScale D.r₀ D.ρ (m + 1)) :=
          (chainMap_lip D hε ι₀ hι₀_ker (j - 1) q q₀).trans
            (mul_le_mul_of_nonneg_left hq (by norm_num))
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (chainMap D ι₀ (j - 1) q) (chainMap D ι₀ (j - 1) q₀) zj
        rcases hjm.eq_or_lt with rfl | hlt
        · nlinarith only [htri, htri0, hq_q0, hdisp_q0, hTq₀_prev, hanc_le, hrm1_le, hrj]
        · have hrm_lt := geomScale_step_le D hlt
          nlinarith only [htri, htri0, hq_q0, hdisp_q0, hTq₀_prev, hanc_le, hrm_lt, hrj]
      · rw [mem_ball, dist_eq_norm]
        nlinarith only [htri0, hdisp_q0, hTq₀_prev, hanc_le, hrm1_le, hrj]
    have hlip_ball : ∀ q ∈ closedBall q₀ (3 * geomScale D.r₀ D.ρ (m + 1)),
        ‖fderiv ℝ (chainMap D ι₀ (m + 1)) q - fderiv ℝ (chainMap D ι₀ (m + 1)) q₀‖ ≤ 1 / 5 := by
      intro q hq
      have h1 := chainMap_deriv_lip D hε ι₀ hι₀_ker (m + 1) q q₀ (hball_int q hq)
      have hq_le : ‖q - q₀‖ ≤ 3 * geomScale D.r₀ D.ρ (m + 1) := by
        simpa only [mem_closedBall, dist_eq_norm] using hq
      calc ‖fderiv ℝ (chainMap D ι₀ (m + 1)) q - fderiv ℝ (chainMap D ι₀ (m + 1)) q₀‖
          ≤ 4 * CL * D.ε / geomScale D.r₀ D.ρ (m + 1) * ‖q - q₀‖ := h1
        _ ≤ 4 * CL * D.ε / geomScale D.r₀ D.ρ (m + 1) * (3 * geomScale D.r₀ D.ρ (m + 1)) :=
            mul_le_mul_of_nonneg_left hq_le (by positivity)
        _ = 12 * CL * D.ε := by field_simp [hr1.ne']; ring
        _ ≤ 1 / 5 := hCL_eps
    obtain ⟨q, hq_mem, hq_proj⟩ :=
      exists_section_of_approx_deriv D.hk hr1 (D.hw (m + 1) z hz) hu
        (fun q _ ↦ chainMap_differentiableAt D ι₀ (m + 1) q) hclose_u hexp hlip_ball
    refine ⟨q, hq_proj, ?_⟩
    have hTq_m : ‖chainMap D ι₀ m q - z‖ ≤ 5 * geomScale D.r₀ D.ρ (m + 1) := by
      have hq_le : ‖q - q₀‖ ≤ 3 * geomScale D.r₀ D.ρ (m + 1) := by
        simpa only [mem_closedBall, dist_eq_norm] using hq_mem
      have htri := norm_sub_le_norm_sub_add_norm_sub (chainMap D ι₀ m q) (chainMap D ι₀ m q₀) z
      have hlip_m := (chainMap_lip D hε ι₀ hι₀_ker m q q₀).trans
        (mul_le_mul_of_nonneg_left hq_le (by norm_num))
      linarith only [htri, hlip_m, hTq₀_prev, hr1]
    have hdist_final := reifenbergStep_normal_dist_le hr1 hz (D.hw (m + 1) z hz) hTq_m
      (D.hτ_nn (m + 1) z) fun w' hw' hcl ↦
        D.hplane_same (m + 1) z hz w' hw'
          (lt_of_lt_of_le hcl (mul_le_mul_of_nonneg_right D.hsame_ge hr1.le))
          (chainMap D ι₀ m q) (by have := D.hparRad_ge; nlinarith)
    have hrew : chainMap D ι₀ (m + 1) q - u =
        normalProjCLM (D.w (m + 1) z) (chainMap D ι₀ (m + 1) q - D.p (m + 1) z) := by
      rw [← hq_proj, affinePlaneProj_apply]; abel
    rw [hrew, chainMap_succ]
    exact hdist_final

/-- **Multi-scale Reifenberg map theorem**: for any terminal scale `M : ℕ`, builds a globally
`2`-Lipschitz map `T : ℝ^k → ℝ^d` from `ReifenbergChain` satisfying domain localization and
local pullback error `(D.parentTol + 3 * D.ε) * geomScale D.r₀ D.ρ m` at every scale
`m ≤ M`. -/
theorem exists_reifenberg_chain_map {d k : ℕ}
    (D : ReifenbergChain d k) (hε : D.ε ≤ chainEpsMax d D.ρ) (M : ℕ) :
    ∃ T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ q₁ q₂, ‖T q₁ - T q₂‖ ≤ 2 * ‖q₁ - q₂‖) ∧
      (∀ q, ‖q‖ ≤ ‖T q - D.z₀‖ + D.baseOffset + D.r₀ / 2) ∧
      (∀ m ≤ M, ∀ z ∈ D.Z m, ∀ y : EuclideanSpace ℝ (Fin d),
        ‖y - z‖ < geomScale D.r₀ D.ρ m →
        ‖normalProjCLM (D.w m z) (y - D.p m z)‖ ≤ D.parentTol * geomScale D.r₀ D.ρ m →
        ∃ q : EuclideanSpace ℝ (Fin k),
          ‖T q - y‖ ≤ (D.parentTol + 3 * D.ε) * geomScale D.r₀ D.ρ m) := by
  have hz0_mem : D.z₀ ∈ D.Z 0 := by rw [D.hZ0]; exact Finset.mem_singleton_self _
  obtain ⟨ι₀, hι₀_ker, hι₀_surj⟩ :=
    exists_orthonormal_tangent_isometry D.hk (D.hw 0 D.z₀ hz0_mem)
  obtain ⟨_, _, htailε, _, _, h1m_inv, _⟩ := chainEps_bounds D hε
  refine ⟨chainMap D ι₀ M, ?_, ?_, ?_⟩
  · intro q₁ q₂
    exact (chainMap_lip D hε ι₀ hι₀_ker M q₁ q₂).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  · intro q
    have hdisp := chainMap_disp_tail D hε ι₀ hι₀_ker (Nat.zero_le M) q
    have hr0 := D.hr₀_pos
    have hdisp_bd : ‖chainMap D ι₀ M q - chainMap D ι₀ 0 q‖ ≤ D.r₀ / 2 := by
      have hsc1 : geomScale D.r₀ D.ρ 1 = D.ρ * D.r₀ := by rw [geomScale_succ, geomScale_zero]
      rw [hsc1] at hdisp
      have h1 : (D.ρ⁻¹ + 2) * D.ε * ((1 - D.ρ)⁻¹ * (D.ρ * D.r₀)) =
          ((D.ρ⁻¹ + 2) * (1 - D.ρ)⁻¹ * D.ε) * D.ρ * D.r₀ := by ring
      rw [h1] at hdisp
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul htailε D.hρ_le D.hρ_pos.le (by norm_num)) hr0.le
      linarith
    have hq_eq : ‖q‖ = ‖chainMap D ι₀ 0 q - D.p 0 D.z₀‖ := by
      rw [chainMap_zero, add_sub_cancel_left, ι₀.norm_map]
    rw [hq_eq]
    have htri := norm_sub_tri3 (chainMap D ι₀ 0 q) (chainMap D ι₀ M q) D.z₀ (D.p 0 D.z₀)
    rw [norm_sub_rev D.z₀ (D.p 0 D.z₀)] at htri
    linarith [D.hp0]
  · intro m hm z hz y hyz hynorm
    let u := affinePlaneProj (D.p m z) (D.w m z) y
    have hu_ker : normalProjCLM (D.w m z) (u - D.p m z) = 0 :=
      normalProjCLM_affinePlaneProj_sub (D.p m z) (D.hw m z hz) y
    have hu_y : ‖u - y‖ ≤ D.parentTol * geomScale D.r₀ D.ρ m := by
      have hrew : u - y = -normalProjCLM (D.w m z) (y - D.p m z) := by
        dsimp only [u]; rw [affinePlaneProj_apply]; abel
      rw [hrew, norm_neg]; exact hynorm
    have hrm := geomScale_pos D.hr₀_pos D.hρ_pos m
    have hpar_quarter : D.parentTol ≤ 1 / 4 := by linarith [D.hpar_le, D.hρ_le]
    have hu_z : ‖u - z‖ ≤ (5 / 4 : ℝ) * geomScale D.r₀ D.ρ m := by
      have htri := norm_sub_le_norm_sub_add_norm_sub u y z
      nlinarith only [htri, hu_y, hyz, hrm, hpar_quarter]
    obtain ⟨q, _, hq_u⟩ :=
      chainMap_section D hε ι₀ hι₀_ker hι₀_surj m z hz u hu_ker hu_z
    refine ⟨q, ?_⟩
    have hdisp := chainMap_disp_tail D hε ι₀ hι₀_ker hm q
    rw [geomScale_succ] at hdisp
    have htail_bd : ‖chainMap D ι₀ M q - chainMap D ι₀ m q‖ ≤
        2 * D.ε * geomScale D.r₀ D.ρ m := by
      have h1 : (D.ρ⁻¹ + 2) * D.ε * ((1 - D.ρ)⁻¹ * (D.ρ * geomScale D.r₀ D.ρ m)) =
          (1 + 2 * D.ρ) * (1 - D.ρ)⁻¹ * D.ε * geomScale D.r₀ D.ρ m := by
        field_simp [D.hρ_pos.ne']
      rw [h1] at hdisp
      have h2 : (1 + 2 * D.ρ) * (1 - D.ρ)⁻¹ ≤ 2 := by
        have h12 : 1 + 2 * D.ρ ≤ 5 / 4 := by linarith [D.hρ_le]
        exact (mul_le_mul h12 h1m_inv (inv_pos.mpr (by linarith [D.hρ_le])).le
          (by norm_num)).trans (by norm_num)
      exact hdisp.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 D.hε_pos.le) hrm.le)
    have hτz : D.τ m z ≤ D.ε := D.hτ_le m z hz
    have htri := norm_sub_tri3 (chainMap D ι₀ M q) (chainMap D ι₀ m q) u y
    rw [norm_sub_rev (chainMap D ι₀ m q) (chainMap D ι₀ M q)] at htri
    nlinarith only [htri, htail_bd, hq_u, hu_y, hτz, hrm]

/-- Non-vacuity witness: a nontrivial `1`-plane chain in `ℝ²` satisfying `ε ≤ chainEpsMax 2 ρ`. -/
example : ∃ D : ReifenbergChain 2 1, D.ε ≤ chainEpsMax 2 D.ρ := by
  let w0 : Fin (2 - 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 1 1
  have hw0 : Orthonormal ℝ w0 := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := by ext; omega
    subst hij
    simp [w0]
  refine ⟨⟨by norm_num, 1, 1 / 8, 0, fun _ ↦ {0}, fun _ _ ↦ 0, fun _ _ ↦ w0,
      fun _ _ ↦ 0, chainEpsMax 2 (1 / 8), 0, 0, 12, 6, 7,
      by norm_num, by norm_num, by norm_num, chainEpsMax_pos 2 (by norm_num),
      le_rfl, le_rfl, by norm_num, le_rfl, le_rfl, le_rfl, rfl,
      ?_, fun _ _ _ ↦ hw0, by simp, ?_, fun _ _ ↦ le_rfl,
      fun _ _ _ ↦ (chainEpsMax_pos 2 (by norm_num)).le, ?_, ?_, ?_, ?_, ?_⟩, le_rfl⟩
  · intro m z₁ hz₁ z₂ hz₂ hne
    rw [Finset.mem_singleton] at hz₁ hz₂
    exact False.elim (hne (hz₁.trans hz₂.symm))
  · intro m z hz
    rw [Finset.mem_singleton] at hz; subst hz
    refine ⟨0, Finset.mem_singleton_self _, ?_, ?_⟩
    · simpa only [sub_self, norm_zero] using
        geomScale_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 8) m
    · simp
  · intro m z₁ hz₁ z₂ hz₂ _
    rw [Finset.mem_singleton] at hz₁ hz₂; subst hz₁; subst hz₂; simp
  · intro m z₁ hz₁ z₂ hz₂ _ y _
    rw [Finset.mem_singleton] at hz₁ hz₂; subst hz₁; subst hz₂; simp
  · intro m z hz z' hz' _
    rw [Finset.mem_singleton] at hz hz'; subst hz; subst hz'; simp
  · intro m z hz z' hz' _ y _
    rw [Finset.mem_singleton] at hz hz'; subst hz; subst hz'; simp
  · intro m _ _ _ _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact sq_nonneg _

end PaperLib.Analysis.Reifenberg

end
