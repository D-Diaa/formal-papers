/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.HeatHilbert
public import PaperLib.Geometry.IndexTheory.DiracBochner
public import TauCeti.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Spectral Theory of the Heat Operator and McKean–Singer Cancellation

On a closed oriented smooth Riemannian manifold `(M, g, o)` of dimension `4 * k` (`1 ≤ k`) equipped
with a finite normal frame cover `C : NormalFrameCover hdim o`, this module establishes the
spectral decomposition of `heatOpH C hk one_pos` on `FormL2Subspace C` and computes the
eigenspace traces of the involutive Hodge star `hodgeStarH C`.

## Main definitions and results

* `TauCeti.mcKeanSingerOp`: the antisymmetric operator `T = d* d - d d*` on smooth `2k`-forms,
  satisfying `⋆ ∘ T = -T ∘ ⋆`, `Δ ∘ T = T ∘ Δ`, and `T ∘ T = Δ ∘ Δ`.
* `TauCeti.eigenForm`: the smooth `2k`-form representative `μ⁻¹ • heatLift C 1 u` of an
  eigenvector `u` of `heatOpH C hk one_pos` with eigenvalue `μ ≠ 0`.
* `TauCeti.exists_heatOpH_eigenbasis`: orthonormal eigenbasis `b` of `FormL2Subspace C` for
  `heatOpH C hk one_pos` with eigenvalues `0 < μ i ≤ 1`.
* `TauCeti.heatOpH_eigen_rpow`, `TauCeti.heatOp_eigenForm`: semigroup eigenvalue law
  `heatOpH C hk ht u = (μ ^ t) • u` for all `t > 0`, proved via elementary telescoping roots for
  rational times and Lipschitz continuity in time.
* `TauCeti.hodgeLaplacian_eigenForm`: every eigenform of `heatOpH C hk one_pos` with eigenvalue `μ`
  is an eigenform of the Hodge Laplacian with eigenvalue `-Real.log μ`.
* `TauCeti.heatOp_of_hodgeLaplacian_eq_smul`: conversely, if `Δ α = lam • α`, then
  `heatOp C t α.1 = Real.exp (-t * lam) • α.1` for all `t > 0`.
* `TauCeti.sum_fiber_one_inner_hodgeStarH`: on the eigenvalue-`1` fiber (`Δ = 0`), the fiber trace
  of `hodgeStarH C` equals `(harmonicSignatureIndex o _ : ℝ)`.
* `TauCeti.sum_fiber_lt_one_inner_hodgeStarH`: for `0 < ν < 1`, `mcKeanSingerOp` induces a linear
  equivalence between the self-dual and anti-self-dual eigenspaces, forcing the fiber trace of
  `hodgeStarH C` to vanish (**McKean–Singer cancellation**).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open PaperLib.Geometry.IndexTheory
open scoped Manifold ContDiff InnerProductSpace BigOperators

namespace TauCeti

/-! ### 1. Reindexing helpers and the McKean–Singer operator `T = d* d - d d*` -/

section McKeanSingerAlgebra

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

theorem hodgeStar_reindex_finCongr {m p : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m)) (h : p + p = m)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ p) :
    SmoothForm.hodgeStar (o.reindex (finCongr h.symm)) rfl α =
      SmoothForm.hodgeStar o h α := by
  subst h
  have ho : o.reindex (finCongr rfl) = o := by ext x; simp
  rw [ho]

theorem hodgeLaplacian_reindex_finCongr {m p : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m)) (h : p + p = m)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ p) :
    SmoothForm.hodgeLaplacian (o.reindex (finCongr h.symm)) rfl α =
      SmoothForm.hodgeLaplacian o h α := by
  subst h
  have ho : o.reindex (finCongr rfl) = o := by ext x; simp
  rw [ho]

/-- The McKean–Singer operator `T = d* d - d d*` on smooth middle-degree `2k`-forms (`1 ≤ k`). -/
def mcKeanSingerOp {k : ℕ} (hk : 1 ≤ k) (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))) :
    SmoothForm 𝓘(ℝ, E) M ℝ (2 * k) →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ (2 * k) :=
  match k, hk with
  | k' + 1, _ =>
    (SmoothForm.codifferential o
        (by omega : (2 * k' + 1) + 1 + 1 + (2 * k' + 1) = 4 * (k' + 1))).comp
        (mextDerivₗ 𝓘(ℝ, E) ((2 * k' + 1) + 1)) -
      (mextDerivₗ 𝓘(ℝ, E) (2 * k' + 1)).comp
        (SmoothForm.codifferential o
          (by omega : (2 * k' + 1) + 1 + ((2 * k' + 1) + 1) = 4 * (k' + 1)))

@[simp]
theorem mcKeanSingerOp_zero {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))) :
    mcKeanSingerOp hk o 0 = 0 :=
  map_zero _

private theorem hodgeStar_codiff_d {m q l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m)) (h1 : q + 1 + l = m) (h2 : q + (l + 1) = m)
    (h3 : l + 1 + q = m) (α : SmoothForm 𝓘(ℝ, E) M ℝ q) :
    SmoothForm.hodgeStar o h2 (SmoothForm.codifferential o h1 (mextDerivₗ 𝓘(ℝ, E) q α)) =
      mextDerivₗ 𝓘(ℝ, E) l
        (SmoothForm.codifferential o h3 (SmoothForm.hodgeStar o h2 α)) := by
  have hsq : ((-1 : ℝ) ^ (q + 1)) * (-1 : ℝ) ^ (q + 1) = 1 := by
    rw [← mul_pow]; norm_num
  rw [SmoothForm.hodgeStar_codifferential o h1 h2, SmoothForm.hodgeStar_mextDeriv o h2 h3 h1,
    map_smul, smul_smul, hsq, one_smul]

private theorem hodgeStar_d_codiff {m q l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m)) (h1 : q + 1 + l = m) (h2 : q + (l + 1) = m)
    (h3 : l + 1 + q = m) (α : SmoothForm 𝓘(ℝ, E) M ℝ (q + 1)) :
    SmoothForm.hodgeStar o h1 (mextDerivₗ 𝓘(ℝ, E) q (SmoothForm.codifferential o h1 α)) =
      SmoothForm.codifferential o h3
        (mextDerivₗ 𝓘(ℝ, E) l (SmoothForm.hodgeStar o h1 α)) := by
  have hsq : ((-1 : ℝ) ^ (q + 1)) * (-1 : ℝ) ^ (q + 1) = 1 := by
    rw [← mul_pow]; norm_num
  rw [SmoothForm.hodgeStar_mextDeriv o h2 h3 h1, SmoothForm.hodgeStar_codifferential o h1 h2,
    map_smul, smul_smul, hsq, one_smul]

/-- `T = d* d - d d*` anticommutes with the Hodge star on middle-degree `2k`-forms. -/
theorem hodgeStar_mcKeanSingerOp {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k)))
    (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    SmoothForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) (mcKeanSingerOp hk o α) =
      -mcKeanSingerOp hk o (SmoothForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α) := by
  cases k with
  | zero => omega
  | succ k' =>
    have h24 : 2 * (k' + 1) + 2 * (k' + 1) = 4 * (k' + 1) := by omega
    have hup : (2 * k' + 1) + 1 + 1 + (2 * k' + 1) = 4 * (k' + 1) := by omega
    have hdn : (2 * k' + 1) + 1 + ((2 * k' + 1) + 1) = 4 * (k' + 1) := by omega
    change SmoothForm.hodgeStar o h24
        (SmoothForm.codifferential o hup (mextDerivₗ 𝓘(ℝ, E) ((2 * k' + 1) + 1) α) -
         mextDerivₗ 𝓘(ℝ, E) (2 * k' + 1) (SmoothForm.codifferential o hdn α)) =
      -(SmoothForm.codifferential o hup
          (mextDerivₗ 𝓘(ℝ, E) ((2 * k' + 1) + 1) (SmoothForm.hodgeStar o h24 α)) -
        mextDerivₗ 𝓘(ℝ, E) (2 * k' + 1)
          (SmoothForm.codifferential o hdn (SmoothForm.hodgeStar o h24 α)))
    rw [map_sub,
      hodgeStar_codiff_d (q := 2 * k' + 2) (l := 2 * k' + 1) o hup h24 hdn,
      hodgeStar_d_codiff (q := 2 * k' + 1) (l := 2 * k' + 2) o hdn (by omega) hup]
    abel

private theorem mcKeanSinger_decomp (k' : ℕ)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k' + 1)))) :
    ∃ (A B : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (k' + 1)) →ₗ[ℝ]
        SmoothForm 𝓘(ℝ, E) M ℝ (2 * (k' + 1))),
      (∀ β, A (B β) = 0) ∧ (∀ β, B (A β) = 0) ∧
      (∀ β, SmoothForm.hodgeLaplacian o
        (by omega : 2 * (k' + 1) + 2 * (k' + 1) = 4 * (k' + 1)) β = A β + B β) ∧
      (∀ β, mcKeanSingerOp (by omega : 1 ≤ k' + 1) o β = A β - B β) := by
  let q := 2 * k' + 1
  let A : SmoothForm 𝓘(ℝ, E) M ℝ (q + 1) →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ (q + 1) :=
    (SmoothForm.codifferential o (by omega : q + 1 + 1 + q = 4 * (k' + 1))).comp
      (mextDerivₗ 𝓘(ℝ, E) (q + 1))
  let B : SmoothForm 𝓘(ℝ, E) M ℝ (q + 1) →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ (q + 1) :=
    (mextDerivₗ 𝓘(ℝ, E) q).comp
      (SmoothForm.codifferential o (by omega : q + 1 + (q + 1) = 4 * (k' + 1)))
  refine ⟨A, B, fun β ↦ ?_, fun β ↦ ?_, fun β ↦ ?_, fun _ ↦ rfl⟩
  · change SmoothForm.codifferential o _
      ((mextDerivₗ 𝓘(ℝ, E) (q + 1) ∘ₗ mextDerivₗ 𝓘(ℝ, E) q)
        (SmoothForm.codifferential o _ β)) = 0
    rw [mextDerivₗ_comp_mextDerivₗ]; simp
  · change mextDerivₗ 𝓘(ℝ, E) q
      (SmoothForm.codifferential o _ (SmoothForm.codifferential o _
        (mextDerivₗ 𝓘(ℝ, E) (q + 1) β))) = 0
    rw [SmoothForm.codifferential_codifferential]; simp
  · exact SmoothForm.hodgeLaplacian_add_one_add_one o (k := q) (l := q) (by omega) (by omega) β

/-- `T = d* d - d d*` commutes with the Hodge Laplacian `Δ = d* d + d d*`. -/
theorem hodgeLaplacian_mcKeanSingerOp {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k)))
    (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    SmoothForm.hodgeLaplacian o (by omega : 2 * k + 2 * k = 4 * k) (mcKeanSingerOp hk o α) =
      mcKeanSingerOp hk o (SmoothForm.hodgeLaplacian o (by omega : 2 * k + 2 * k = 4 * k) α) := by
  cases k with
  | zero => omega
  | succ k' =>
    obtain ⟨A, B, hAB, hBA, hΔ, hT⟩ := mcKeanSinger_decomp k' o
    rw [hΔ, hT, hT, hΔ, map_sub, map_sub, map_add, map_add, hAB, hBA]
    abel

/-- `T² = Δ²` on smooth middle-degree `2k`-forms (`1 ≤ k`). -/
theorem mcKeanSingerOp_mcKeanSingerOp {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k)))
    (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    mcKeanSingerOp hk o (mcKeanSingerOp hk o α) =
      SmoothForm.hodgeLaplacian o (by omega : 2 * k + 2 * k = 4 * k)
        (SmoothForm.hodgeLaplacian o (by omega : 2 * k + 2 * k = 4 * k) α) := by
  cases k with
  | zero => omega
  | succ k' =>
    obtain ⟨A, B, hAB, hBA, hΔ, hT⟩ := mcKeanSinger_decomp k' o
    rw [hT, hT, hΔ, hΔ, map_sub, map_sub, map_add, map_add, hAB, hBA]
    abel

end McKeanSingerAlgebra

/-! ### 2. Smooth eigenforms, semigroup eigenvalue formula, and Hodge Laplacian PDE -/

section HeatSpectralTheory

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Smooth `2k`-form representative `μ⁻¹ • heatLift C 1 u` associated with an `L²` eigenvector `u`
of `heatOpH C hk one_pos` with eigenvalue `μ ≠ 0`. -/
def eigenForm (C : NormalFrameCover hdim o) (hk : 1 ≤ k) (μ : ℝ) (u : FormL2Subspace C) :
    SmoothForm 𝓘(ℝ, E) M ℝ (2 * k) :=
  μ⁻¹ • ⟨heatLift C 1 (u : FormL2Ambient C),
    (isSmoothForm_heatLift hk C one_pos (u : FormL2Ambient C)).mem_smoothBundleForms⟩

theorem eigenForm_add (C : NormalFrameCover hdim o) (hk : 1 ≤ k) (μ : ℝ)
    (u v : FormL2Subspace C) :
    eigenForm C hk μ (u + v) = eigenForm C hk μ u + eigenForm C hk μ v := by
  apply Subtype.ext
  change (μ⁻¹ • heatLift C 1 ((u + v : FormL2Subspace C) : FormL2Ambient C)) =
    μ⁻¹ • heatLift C 1 (u : FormL2Ambient C) + μ⁻¹ • heatLift C 1 (v : FormL2Ambient C)
  rw [Submodule.coe_add, heatLift_add hk C one_pos (u : FormL2Ambient C) (v : FormL2Ambient C),
    smul_add]

theorem eigenForm_smul (C : NormalFrameCover hdim o) (hk : 1 ≤ k) (μ c : ℝ)
    (u : FormL2Subspace C) :
    eigenForm C hk μ (c • u) = c • eigenForm C hk μ u := by
  apply Subtype.ext
  change (μ⁻¹ • heatLift C 1 ((c • u : FormL2Subspace C) : FormL2Ambient C)) =
    c • (μ⁻¹ • heatLift C 1 (u : FormL2Ambient C))
  rw [Submodule.coe_smul_of_tower, heatLift_smul hk C one_pos c (u : FormL2Ambient C),
    smul_comm]

theorem smoothToSubspace_eigenForm (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {μ : ℝ}
    (hμ : μ ≠ 0) {u : FormL2Subspace C} (hu : heatOpH C hk one_pos u = μ • u) :
    smoothToSubspace C (eigenForm C hk μ u) = u := by
  rw [eigenForm, smoothToSubspace_smul, ← heatOpH_apply C hk one_pos u, hu, smul_smul,
    inv_mul_cancel₀ hμ, one_smul]

theorem eigenval_pos_of_ne_zero (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {μ : ℝ}
    {u : FormL2Subspace C} (hu_ne : u ≠ 0) (hu : heatOpH C hk one_pos u = μ • u) :
    0 < μ := by
  have hnn : 0 ≤ μ := by
    have h1 := inner_heatOpH_self_nonneg C hk one_pos u
    rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have hnorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    nlinarith
  have hne : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hu
    have hmem : u ∈ LinearMap.ker (heatOpH C hk one_pos).toLinearMap := hu
    rw [ker_heatOpH_eq_bot C hk one_pos, Submodule.mem_bot] at hmem
    exact hu_ne hmem
  exact lt_of_le_of_ne hnn hne.symm

private theorem iterate_clm_sub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : W →L[ℝ] W) (n : ℕ) (u v : W) :
    T^[n] (u - v) = T^[n] u - T^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

private theorem iterate_clm_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : W →L[ℝ] W) (n : ℕ) (c : ℝ) (u : W) :
    T^[n] (c • u) = c • T^[n] u := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_smul]

theorem heatOpH_iterate (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (u : FormL2Subspace C) :
    (heatOpH C hk ht)^[n + 1] u =
      heatOpH C hk (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) ht) u := by
  induction n with
  | zero =>
    change heatOpH C hk ht u = _
    exact congrArg (fun L : FormL2Subspace C →L[ℝ] FormL2Subspace C ↦ L u)
      (heatOpH_congr C hk ht _ (by simp))
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hcomp := heatOpH_comp_heatOpH C hk ht
      (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) ht)
    have heq : t + ((n + 1 : ℕ) : ℝ) * t = ((n + 2 : ℕ) : ℝ) * t := by push_cast; ring
    have h2 := congrArg (fun L : FormL2Subspace C →L[ℝ] FormL2Subspace C ↦ L u)
      (hcomp.trans (heatOpH_congr C hk _
        (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos (n + 1))) ht) heq))
    exact h2

private theorem unit_frac_of_pos {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : W →L[ℝ] W) (hpos : ∀ n : ℕ, ∀ v : W, 0 ≤ ⟪T^[n] v, v⟫_ℝ)
    {μ : ℝ} (hμ : 0 < μ) {u : W} {q : ℕ} (hq : 1 ≤ q) (hTq : T^[q] u = μ • u) :
    T u = (μ ^ ((1 : ℝ) / q)) • u := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := μ ^ ((1 : ℝ) / q)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hμ _
  have hcq : c ^ q = μ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  let w : W := T u - c • u
  have htel : ∑ j ∈ Finset.range q, c ^ (q - 1 - j) • (T^[j] w) = 0 := by
    let f : ℕ → W := fun j ↦ c ^ (q - j) • (T^[j] u)
    have hterm : ∀ j ∈ Finset.range q,
        c ^ (q - 1 - j) • (T^[j] w) = f (j + 1) - f j := fun j hj ↦ by
      have hjq : j < q := Finset.mem_range.mp hj
      have hlin_sub : T^[j] w = T^[j + 1] u - c • (T^[j] u) := by
        dsimp only [w]
        rw [iterate_clm_sub T j (T u) (c • u), iterate_clm_smul T j c u,
          ← Function.iterate_succ_apply T j u]
      rw [hlin_sub, smul_sub, smul_smul]
      have hexp1 : q - (j + 1) = q - 1 - j := by omega
      have hexp2 : c ^ (q - 1 - j) * c = c ^ (q - j) := by
        rw [← pow_succ, show q - 1 - j + 1 = q - j by omega]
      dsimp only [f]
      rw [hexp1, hexp2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub f q]
    dsimp only [f]
    simp only [Nat.sub_self, pow_zero, one_smul, Nat.sub_zero, Function.iterate_zero_apply,
      hTq, hcq, sub_self]
  have hinner : ∑ j ∈ Finset.range q, c ^ (q - 1 - j) * ⟪T^[j] w, w⟫_ℝ = 0 := by
    have h0 : ⟪∑ j ∈ Finset.range q, c ^ (q - 1 - j) • (T^[j] w), w⟫_ℝ = 0 := by
      rw [htel, inner_zero_left]
    rw [sum_inner] at h0
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h0
    rw [real_inner_smul_left]
  have hterm_nn : ∀ j ∈ Finset.range q, 0 ≤ c ^ (q - 1 - j) * ⟪T^[j] w, w⟫_ℝ := fun j _ ↦
    mul_nonneg (pow_nonneg hc_pos.le _) (hpos j w)
  have hle : c ^ (q - 1) * ⟪w, w⟫_ℝ ≤ 0 := by
    have h0 := Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (by omega : 0 < q))
    simpa [hinner] using h0
  have hnorm_sq : ‖w‖ ^ 2 ≤ 0 := by
    rw [real_inner_self_eq_norm_sq] at hle
    have hc_pow : 0 < c ^ (q - 1) := pow_pos hc_pos _
    nlinarith
  have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _)))
  exact sub_eq_zero.mp hw0

theorem heatOpH_unit_frac (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ)
    {u : FormL2Subspace C} (hu : heatOpH C hk one_pos u = μ • u) {q : ℕ} (hq : 1 ≤ q) :
    heatOpH C hk (div_pos one_pos (Nat.cast_pos.mpr (by omega : 0 < q))) u =
      (μ ^ ((1 : ℝ) / q)) • u := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have htq : 0 < (1 : ℝ) / q := div_pos one_pos hq_pos
  refine unit_frac_of_pos (heatOpH C hk htq) (fun j v ↦ ?_) hμ hq ?_
  · cases j with
    | zero =>
      simp only [Function.iterate_zero_apply, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    | succ j' =>
      rw [heatOpH_iterate C hk htq j' v]
      exact inner_heatOpH_self_nonneg C hk _ v
  · cases q with
    | zero => omega
    | succ q' =>
      rw [heatOpH_iterate C hk htq q' u]
      have heq : ((q' + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((q' + 1 : ℕ) : ℝ)) = 1 :=
        mul_one_div_cancel hq_pos.ne'
      exact (congrArg (fun L : FormL2Subspace C →L[ℝ] FormL2Subspace C ↦ L u)
        (heatOpH_congr C hk _ one_pos heq)).trans hu

theorem heatOpH_rat (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ)
    {u : FormL2Subspace C} (hu : heatOpH C hk one_pos u = μ • u)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    heatOpH C hk (div_pos (Nat.cast_pos.mpr (by omega : 0 < p))
      (Nat.cast_pos.mpr (by omega : 0 < q))) u =
      (μ ^ ((p : ℝ) / q)) • u := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have htq : 0 < (1 : ℝ) / q := div_pos one_pos hq_pos
  have hstep := heatOpH_unit_frac C hk hμ hu hq
  have hiter : ∀ n : ℕ, (heatOpH C hk htq)^[n] u = ((μ ^ ((1 : ℝ) / q)) ^ n) • u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hstep, smul_smul, pow_succ]
  cases p with
  | zero => omega
  | succ p' =>
    have h1 := heatOpH_iterate C hk htq p' u
    rw [hiter (p' + 1)] at h1
    have hteq : ((p' + 1 : ℕ) : ℝ) * ((1 : ℝ) / q) = ((p' + 1 : ℕ) : ℝ) / q := by ring
    have h2 : heatOpH C hk (div_pos (Nat.cast_pos.mpr (Nat.succ_pos p')) hq_pos) u =
        ((μ ^ ((1 : ℝ) / q)) ^ (p' + 1)) • u :=
      ((congrArg (fun L : FormL2Subspace C →L[ℝ] FormL2Subspace C ↦ L u)
        (heatOpH_congr C hk _ _ hteq.symm)).trans h1.symm)
    rw [h2]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le]
    congr 1
    ring

theorem heatOp_eigenForm (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ)
    {u : FormL2Subspace C} (hu : heatOpH C hk one_pos u = μ • u) {t : ℝ} (ht : 0 < t) :
    heatOp C t (eigenForm C hk μ u).1 = (μ ^ t) • (eigenForm C hk μ u).1 := by
  let ψ := eigenForm C hk μ u
  have hψ_sub : smoothToSubspace C ψ = u := smoothToSubspace_eigenForm C hk hμ.ne' hu
  have hrat_eq : ∀ {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q),
      heatOp C ((p : ℝ) / q) ψ.1 = (μ ^ ((p : ℝ) / q)) • ψ.1 := fun {p q} hp hq ↦ by
    have hpos : 0 < (p : ℝ) / q := div_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (by omega))
    have hH := heatOpH_rat C hk hμ hu hp hq
    rw [← hψ_sub, heatOpH_smoothToSubspace, ← smoothToSubspace_smul] at hH
    exact congrArg Subtype.val (smoothToSubspace_injective hk C hH)
  funext x
  have hfn_zero : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
      (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) = 0 := by
    by_contra hne
    have hε : 0 < formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) :=
      lt_of_le_of_ne (formNorm_nonneg _ _) (Ne.symm hne)
    obtain ⟨B, hB_nn, hB⟩ := exists_lipschitz_heatOp_on_Icc hk C (t₁ := t / 2) (t₂ := t + 1)
      (half_pos ht) (by linarith) (ψ.isSmoothForm.of_le (by simp))
    have hcont : ContinuousAt (fun s : ℝ ↦ μ ^ s) t :=
      (continuous_const.rpow continuous_id fun _ ↦ Or.inl hμ.ne').continuousAt
    have hη : 0 < (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x)) /
        (2 * (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (ψ.1 x) + 1)) := by
      have hden : 0 < 2 * (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (ψ.1 x) + 1) := by
        have := formNorm_nonneg (2 * k) (ψ.1 x); linarith
      exact div_pos hε hden
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont _ hη
    let δ : ℝ := min (min δ₁ 1)
      (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) /
        (2 * (B + 1)))
    have hδ_pos : 0 < δ := by
      refine lt_min (lt_min hδ₁_pos zero_lt_one) (div_pos hε (by linarith))
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (by linarith : t < t + δ)
    have hr_pos : (0 : ℝ) < (r : ℝ) := ht.trans hr1
    have hr_num_pos : 0 < r.num := by
      have h0 : (0 : ℚ) < r := by exact_mod_cast hr_pos
      exact Rat.num_pos.mpr h0
    let p : ℕ := r.num.toNat
    let q : ℕ := r.den
    have hp : 1 ≤ p := by omega
    have hq : 1 ≤ q := r.pos
    have hr_cast : (r : ℝ) = (p : ℝ) / q := by
      rw [Rat.cast_def]
      congr 1
      have : (r.num : ℝ) = (p : ℝ) := by
        dsimp only [p]
        exact_mod_cast (Int.toNat_of_nonneg hr_num_pos.le).symm
      exact this
    have hdist : |(r : ℝ) - t| < δ := by
      rw [abs_of_pos (by linarith)]
      linarith
    have hdist_le_1 : (r : ℝ) ≤ t + 1 := by
      have h1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hr_mem : (r : ℝ) ∈ Set.Icc (t / 2) (t + 1) := ⟨by linarith, hdist_le_1⟩
    have ht_mem : t ∈ Set.Icc (t / 2) (t + 1) := ⟨by linarith, by linarith⟩
    have hdiff_eq : heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x =
        (heatOp C t ψ.1 x - heatOp C (r : ℝ) ψ.1 x) +
        (μ ^ (r : ℝ) - μ ^ t) • ψ.1 x := by
      have hre : heatOp C (r : ℝ) ψ.1 x = (μ ^ (r : ℝ)) • ψ.1 x := by
        rw [hr_cast, hrat_eq hp hq]; rfl
      rw [hre, sub_smul]; abel
    have hlip : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C t ψ.1 x - heatOp C (r : ℝ) ψ.1 x) <
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) / 2 := by
      have h1 := hB (r : ℝ) hr_mem t ht_mem x
      have h2 : |t - (r : ℝ)| = |(r : ℝ) - t| := abs_sub_comm _ _
      rw [h2] at h1
      have h3 : δ ≤ formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) / (2 * (B + 1)) := min_le_right _ _
      calc formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (heatOp C t ψ.1 x - heatOp C (r : ℝ) ψ.1 x)
          ≤ B * |(r : ℝ) - t| := h1
        _ < (B + 1) * δ := by
            have h4 : B * |(r : ℝ) - t| ≤ B * δ :=
              mul_le_mul_of_nonneg_left hdist.le hB_nn
            nlinarith
        _ ≤ (B + 1) * (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) / (2 * (B + 1))) :=
            mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) / 2 := by
            have hBp : B + 1 ≠ 0 := by linarith
            field_simp [hBp]
    have hpow : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        ((μ ^ (r : ℝ) - μ ^ t) • ψ.1 x) <
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) / 2 := by
      rw [formNorm_smul]
      have hlt_δ1 : dist (r : ℝ) t < δ₁ := by
        rw [Real.dist_eq]
        exact hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hnear : |μ ^ (r : ℝ) - μ ^ t| <
          formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) /
          (2 * (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (ψ.1 x) + 1)) := by
        simpa [Real.dist_eq] using hδ₁ hlt_δ1
      have hψnn := formNorm_nonneg (2 * k) (ψ.1 x)
      calc |μ ^ (r : ℝ) - μ ^ t| * formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (ψ.1 x)
          ≤ |μ ^ (r : ℝ) - μ ^ t| * (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (ψ.1 x) + 1) := by
            nlinarith [abs_nonneg (μ ^ (r : ℝ) - μ ^ t)]
        _ < (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) /
              (2 * (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (ψ.1 x) + 1))) *
            (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (ψ.1 x) + 1) :=
            mul_lt_mul_of_pos_right hnear (by linarith)
        _ = formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) / 2 := by
            have hdn : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (ψ.1 x) + 1 ≠ 0 := by linarith
            field_simp [hdn]
    have htri := (congrArg (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)) hdiff_eq).le.trans
      (formNorm_add_le (2 * k) _ _)
    linarith
  have hsq : alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
      (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) (heatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) = 0 := by
    rw [← formNorm_sq, hfn_zero]; norm_num
  exact sub_eq_zero.mp (alternatingFormInner_self_eq_zero.mp hsq)

theorem heatOpH_eigen_rpow (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ)
    {u : FormL2Subspace C} (hu : heatOpH C hk one_pos u = μ • u) {t : ℝ} (ht : 0 < t) :
    heatOpH C hk ht u = (μ ^ t) • u := by
  have hψ_sub : smoothToSubspace C (eigenForm C hk μ u) = u :=
    smoothToSubspace_eigenForm C hk hμ.ne' hu
  rw [← hψ_sub, heatOpH_smoothToSubspace, ← smoothToSubspace_smul]
  congr 1; apply Subtype.ext
  exact heatOp_eigenForm C hk hμ hu ht

/-- Every eigenvector `u` of `heatOpH C hk one_pos` with eigenvalue `μ > 0` has smooth
representative `ψ := eigenForm C hk μ u` satisfying `Δ ψ = (-Real.log μ) • ψ`. -/
theorem hodgeLaplacian_eigenForm (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ)
    {u : FormL2Subspace C} (hu : heatOpH C hk one_pos u = μ • u) :
    SmoothForm.hodgeLaplacian o (by omega : 2 * k + 2 * k = 4 * k) (eigenForm C hk μ u) =
      (-Real.log μ) • eigenForm C hk μ u := by
  let ψ := eigenForm C hk μ u
  apply Subtype.ext
  funext x
  have hd1 := hasDerivAt_heatOpApprox hk C (N := 2 * k + 3) (le_refl _) one_pos
    (ψ.isSmoothForm.of_le (by simp)) x
  have h1_val : heatOpApprox C (2 * k + 3) 1 ψ.1 = μ • ψ.1 := by
    change heatOp C 1 ψ.1 = μ • ψ.1
    rw [heatOp_eigenForm C hk hμ hu one_pos, Real.rpow_one]
  rw [h1_val, roughMidLaplacian_smul, roughMidLaplacian_coe_smoothForm] at hd1
  have hev : (fun s : ℝ ↦ heatOpApprox C (2 * k + 3) s ψ.1 x) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ Real.exp (Real.log μ * s) • ψ.1 x := by
    filter_upwards [Ioi_mem_nhds one_pos] with s hs
    change heatOp C s ψ.1 x = Real.exp (Real.log μ * s) • ψ.1 x
    rw [heatOp_eigenForm C hk hμ hu hs]
    change (μ ^ s) • ψ.1 x = Real.exp (Real.log μ * s) • ψ.1 x
    rw [Real.rpow_def_of_pos hμ]
  have hd2_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (Real.log μ * s))
      (Real.exp (Real.log μ * 1) * (Real.log μ * 1)) 1 := by
    have hmul : HasDerivAt (fun s : ℝ ↦ Real.log μ * s) (Real.log μ * 1) 1 :=
      (hasDerivAt_id (1 : ℝ)).const_mul (Real.log μ)
    exact hmul.exp
  have hd2 : HasDerivAt (fun s : ℝ ↦ heatOpApprox C (2 * k + 3) s ψ.1 x)
      ((μ * Real.log μ) • ψ.1 x) 1 := by
    have hsm := hd2_exp.smul_const (ψ.1 x)
    rw [mul_one, Real.exp_log hμ] at hsm
    exact hsm.congr_of_eventuallyEq hev
  have heq := hd1.unique hd2
  have h24 : 2 * k + 2 * k = 4 * k := by omega
  have hscaled : (μ⁻¹ : ℝ) • (-(μ • (SmoothForm.hodgeLaplacian o h24 ψ).1 x)) =
      (μ⁻¹ : ℝ) • ((μ * Real.log μ) • ψ.1 x) := congrArg (fun w ↦ (μ⁻¹ : ℝ) • w) heq
  rw [smul_neg, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ hμ.ne', one_mul] at hscaled
  have hneg : (SmoothForm.hodgeLaplacian o h24 ψ).1 x = (-Real.log μ) • ψ.1 x := by
    have h1 := congrArg Neg.neg hscaled
    simpa [neg_smul] using h1
  exact hneg

theorem eigenval_le_one_of_ne_zero (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {μ : ℝ}
    {u : FormL2Subspace C} (hu_ne : u ≠ 0) (hu : heatOpH C hk one_pos u = μ • u) :
    μ ≤ 1 := by
  have hμ : 0 < μ := eigenval_pos_of_ne_zero C hk hu_ne hu
  let ψ := eigenForm C hk μ u
  have hlap := hodgeLaplacian_eigenForm C hk hμ hu
  have hnn := integral_inner_roughMidLaplacian_self_nonneg hk o
    (ψ.isSmoothForm.of_le (by simp))
  have hrough : roughMidLaplacian hk o ψ.1 = (-Real.log μ) • ψ.1 := by
    rw [roughMidLaplacian_coe_smoothForm, hlap]; rfl
  rw [hrough] at hnn
  have heq_int : ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
      (((-Real.log μ) • ψ.1) x) (ψ.1 x) ∂riemannianVolume 𝓘(ℝ, E) M =
      (-Real.log μ) * ‖u‖ ^ 2 := by
    have hpt : ∀ x : M, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (((-Real.log μ) • ψ.1) x) (ψ.1 x) =
        (-Real.log μ) * alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (ψ.1 x) (ψ.1 x) := fun x ↦ by
      change alternatingFormInner _ _ ((-Real.log μ) • ψ.1 x) (ψ.1 x) = _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [hpt, integral_const_mul]
    rw [← inner_smoothToSubspace C ψ ψ, smoothToSubspace_eigenForm C hk hμ.ne' hu,
      real_inner_self_eq_norm_sq]
  rw [heq_int] at hnn
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hlog_nonpos : Real.log μ ≤ 0 := by nlinarith
  have hexp : Real.exp (Real.log μ) ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog_nonpos
  simpa [Real.exp_log hμ] using hexp

/-- **Spectral converse**: if a smooth `2k`-form `α` satisfies `Δ α = lam • α`, then
`heatOp C t α.1 = Real.exp (-t * lam) • α.1` for all `t > 0`. -/
theorem heatOp_of_hodgeLaplacian_eq_smul (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {lam : ℝ} {α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : SmoothForm.hodgeLaplacian o (by omega : 2 * k + 2 * k = 4 * k) α = lam • α)
    {t : ℝ} (ht : 0 < t) :
    heatOp C t α.1 = Real.exp (-t * lam) • α.1 := by
  let w : ℝ → RoughForm 𝓘(ℝ, E) M ℝ (2 * k) :=
    fun s ↦ heatOp C s α.1 - Real.exp (-s * lam) • α.1
  have hα_lap : roughMidLaplacian hk o α.1 = lam • α.1 := by
    rw [roughMidLaplacian_coe_smoothForm, hα]; rfl
  have hsm : ∀ {s : ℝ}, 0 < s → IsSmoothForm 𝓘(ℝ, E) 2 (w s) := fun {s} hs ↦ by
    have h1 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C s α.1) :=
      (isSmoothForm_heatOp hk C hs (α.isSmoothForm.of_le (by simp))).of_le (by simp)
    have h2 : IsSmoothForm 𝓘(ℝ, E) 2 (Real.exp (-s * lam) • α.1) :=
      ((Real.exp (-s * lam) • α).isSmoothForm).of_le (by simp)
    exact isSmoothForm_sub_mid h1 h2
  have hlap_w : ∀ {s : ℝ}, 0 < s →
      roughMidLaplacian hk o (w s) =
        roughMidLaplacian hk o (heatOp C s α.1) - (Real.exp (-s * lam) * lam) • α.1 :=
    fun {s} hs ↦ by
      have h1 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C s α.1) :=
        (isSmoothForm_heatOp hk C hs (α.isSmoothForm.of_le (by simp))).of_le (by simp)
      have h2 : IsSmoothForm 𝓘(ℝ, E) 2 (-(Real.exp (-s * lam) • α.1)) :=
        ((-(Real.exp (-s * lam) • α)).isSmoothForm).of_le (by simp)
      have hadd := roughMidLaplacian_add hk o h1 h2
      have hsub_eq : w s = heatOp C s α.1 + (-(Real.exp (-s * lam) • α.1)) := by
        dsimp only [w]; abel
      rw [hsub_eq, hadd, ← neg_smul, roughMidLaplacian_smul, hα_lap, smul_smul]
      ext x v
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      ring
  have hpde : ∀ {s : ℝ}, 0 < s → ∀ x : M,
      HasDerivAt (fun τ ↦ w τ x) (-roughMidLaplacian hk o (w s) x) s := fun {s} hs x ↦ by
    have hd1 : HasDerivAt (fun τ ↦ heatOp C τ α.1 x)
        (-roughMidLaplacian hk o (heatOp C s α.1) x) s := by
      have h := hasDerivAt_heatOpApprox hk C (N := 2 * k + 3) (le_refl _) hs
        (α.isSmoothForm.of_le (by simp)) x
      have heq : (fun τ ↦ heatOp C τ α.1 x) = fun τ ↦ heatOpApprox C (2 * k + 3) τ α.1 x :=
        rfl
      have heq_s : heatOpApprox C (2 * k + 3) s α.1 = heatOp C s α.1 :=
        rfl
      rw [heq, ← heq_s]
      exact h
    have hd2_exp : HasDerivAt (fun τ ↦ Real.exp (-τ * lam))
        (Real.exp (-s * lam) * (-lam)) s := by
      have hlin : HasDerivAt (fun τ ↦ -τ * lam) (-1 * lam) s :=
        ((hasDerivAt_id s).neg).mul_const lam
      have h2 := hlin.exp
      simpa [neg_one_mul] using h2
    have hd2 : HasDerivAt (fun τ ↦ Real.exp (-τ * lam) • α.1 x)
        ((Real.exp (-s * lam) * (-lam)) • α.1 x) s := hd2_exp.smul_const (α.1 x)
    have hdiff := hd1.sub hd2
    have hrhs : -roughMidLaplacian hk o (heatOp C s α.1) x -
        (Real.exp (-s * lam) * (-lam)) • α.1 x = -roughMidLaplacian hk o (w s) x := by
      rw [hlap_w hs]
      change -roughMidLaplacian hk o (heatOp C s α.1) x - (Real.exp (-s * lam) * -lam) • α.1 x =
        -(roughMidLaplacian hk o (heatOp C s α.1) x - (Real.exp (-s * lam) * lam) • α.1 x)
      rw [mul_neg, neg_smul]; abel
    rw [hrhs] at hdiff
    exact hdiff
  obtain ⟨Mα, hMα⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_formNorm_of_isSmoothForm (α.isSmoothForm.of_le (by simp))).continuousOn
  have hMα_bd : ∀ x : M, formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α.1 x) ≤ max Mα 0 :=
    fun x ↦ by
      have h := hMα x (Set.mem_univ x)
      rw [Real.norm_eq_abs, abs_of_nonneg (formNorm_nonneg _ _)] at h
      exact h.trans (le_max_left _ _)
  let K : ℝ := max Mα 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hbd : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc t₁ t₂, ∀ x : M,
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (w s x) ≤ B ∧
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (roughMidLaplacian hk o (w s) x) ≤ B :=
    fun {t₁ t₂} ht₁ ht₁₂ ↦ by
      obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc hk C
        (le_refl (2 * k + 3)) ht₁ ht₁₂ (α.isSmoothForm.of_le (by simp))
      obtain ⟨Emax, hEmax⟩ := (isCompact_Icc (a := t₁) (b := t₂)).exists_bound_of_continuousOn
        (Continuous.continuousOn (Real.continuous_exp.comp
          (continuous_neg.mul continuous_const) : Continuous fun s : ℝ ↦ Real.exp (-s * lam)))
      let E₀ := max Emax 0
      have hE₀_nn : 0 ≤ E₀ := le_max_right _ _
      refine ⟨B₁ + E₀ * (1 + |lam|) * K, by positivity, fun s hs x ↦ ?_⟩
      have hEs : Real.exp (-s * lam) ≤ E₀ := by
        have h := hEmax s hs
        dsimp only [Function.comp_apply] at h
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
        exact h.trans (le_max_left _ _)
      have hB1s := hB₁ s hs x
      have hw1 : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (w s x) ≤ B₁ + E₀ * K := by
        have heq : w s x = heatOp C s α.1 x + (-(Real.exp (-s * lam) • α.1 x)) := by
          dsimp only [w]; change heatOp C s α.1 x - Real.exp (-s * lam) • α.1 x = _; abel
        rw [heq]
        refine (formNorm_add_le (2 * k) _ _).trans (add_le_add ?_ ?_)
        · exact hB1s.1
        · rw [formNorm_neg, formNorm_smul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul hEs (hMα_bd x) (formNorm_nonneg _ _) hE₀_nn
      have hw2 : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (roughMidLaplacian hk o (w s) x) ≤
          B₁ + E₀ * |lam| * K := by
        have hsp := ht₁.trans_le hs.1
        rw [hlap_w hsp]
        have heq : (roughMidLaplacian hk o (heatOp C s α.1) -
              (Real.exp (-s * lam) * lam) • α.1) x =
            roughMidLaplacian hk o (heatOp C s α.1) x +
              (-((Real.exp (-s * lam) * lam) • α.1 x)) := by
          rw [Pi.sub_apply, sub_eq_add_neg]; rfl
        rw [heq]
        refine (formNorm_add_le (2 * k) _ _).trans (add_le_add ?_ ?_)
        · exact hB1s.2
        · rw [formNorm_neg, formNorm_smul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hEs (abs_nonneg _))
            (hMα_bd x) (formNorm_nonneg _ _) (mul_nonneg hE₀_nn (abs_nonneg _))
      constructor
      · exact hw1.trans (by nlinarith [mul_nonneg hE₀_nn (abs_nonneg lam)])
      · exact hw2.trans (by nlinarith)
  have hinit : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (w s x) < ε := fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_approx_id_heatOpApprox C (N := 2 * k + 3)
      (by omega) (by omega) (α.isSmoothForm.of_le (by simp)) (half_pos hε)
    have hcont0 : ContinuousAt (fun s : ℝ ↦ Real.exp (-s * lam)) 0 :=
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont0
      (ε / (2 * (K + 1))) (div_pos hε (by linarith))
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s hs x ↦ ?_⟩
    have hs1 : s ∈ Set.Ioo 0 δ₁ := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hnear1 : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C s α.1 x - α.1 x) < ε / 2 :=
      hδ₁ s hs1 x
    have hs2 : dist s 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_le (min_le_right _ _)
    have hnear2 : |Real.exp (-s * lam) - 1| < ε / (2 * (K + 1)) := by
      simpa [Real.dist_eq] using hδ₂ hs2
    have hsplit : w s x = (heatOp C s α.1 x - α.1 x) + (-(Real.exp (-s * lam) - 1) • α.1 x) := by
      dsimp only [w]
      change heatOp C s α.1 x - Real.exp (-s * lam) • α.1 x = _
      rw [neg_smul, sub_smul, one_smul]; abel
    rw [hsplit]
    refine (formNorm_add_le (2 * k) _ _).trans_lt ?_
    have h2 : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (-(Real.exp (-s * lam) - 1) • α.1 x) < ε / 2 := by
      rw [formNorm_smul, abs_neg]
      calc |Real.exp (-s * lam) - 1| * formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α.1 x)
          ≤ |Real.exp (-s * lam) - 1| * (K + 1) := by
            have hle := hMα_bd x
            have ha := abs_nonneg (Real.exp (-s * lam) - 1)
            nlinarith
        _ < (ε / (2 * (K + 1))) * (K + 1) := mul_lt_mul_of_pos_right hnear2 (by linarith)
        _ = ε / 2 := by
            have hKp : K + 1 ≠ 0 := by linarith
            field_simp [hKp]
    linarith
  have hw0 : w t = 0 := eq_zero_of_heat_solution hk hsm hpde hbd hinit ht
  exact sub_eq_zero.mp hw0

theorem heatOpH_of_hodgeLaplacian_eq_smul (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {lam : ℝ} {α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : SmoothForm.hodgeLaplacian o (by omega : 2 * k + 2 * k = 4 * k) α = lam • α)
    {t : ℝ} (ht : 0 < t) :
    heatOpH C hk ht (smoothToSubspace C α) = Real.exp (-t * lam) • smoothToSubspace C α := by
  rw [heatOpH_smoothToSubspace, ← smoothToSubspace_smul]
  congr 1; apply Subtype.ext
  exact heatOp_of_hodgeLaplacian_eq_smul C hk hα ht

/-! ### 3. Orthonormal eigenbasis, finiteness, countability, and eigenspace traces -/

/-- Existence of an orthonormal eigenbasis of `FormL2Subspace C` for `heatOpH C hk one_pos` with
all eigenvalues in `(0, 1]`. -/
theorem exists_heatOpH_eigenbasis (C : NormalFrameCover hdim o) (hk : 1 ≤ k) :
    ∃ (s : Set (FormL2Subspace C)) (b : HilbertBasis s ℝ (FormL2Subspace C)) (μ : s → ℝ),
      (∀ i : s, 0 < μ i) ∧ (∀ i : s, μ i ≤ 1) ∧
      ∀ i : s, heatOpH C hk one_pos (b i) = μ i • b i := by
  obtain ⟨s, b, μ, hb_eq, _, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (isCompactOperator_heatOpH C hk one_pos)
      (isSymmetric_heatOpH C hk one_pos)
      (ker_heatOpH_eq_bot C hk one_pos)
  have hact : ∀ i : s, heatOpH C hk one_pos (b i) = μ i • b i := fun i ↦ by
    have h1 := Module.End.mem_eigenspace_iff.mp (hev i).1
    have hbi : b i = (i : FormL2Subspace C) := congrFun hb_eq i
    rw [hbi]
    exact h1
  have hne : ∀ i : s, b i ≠ 0 := fun i ↦ by
    rw [congrFun hb_eq i]
    exact (hev i).2
  refine ⟨s, b, μ, fun i ↦ eigenval_pos_of_ne_zero C hk (hne i) (hact i),
    fun i ↦ eigenval_le_one_of_ne_zero C hk (hne i) (hact i), hact⟩

theorem summable_eigenval_sq {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C)) (hk : 1 ≤ k) {μ : ι → ℝ}
    (hb : ∀ i : ι, heatOpH C hk one_pos (b i) = μ i • b i) :
    Summable fun i : ι ↦ (μ i) ^ 2 := by
  have h := summable_norm_sq_heatOpH b hk one_pos
  have heq : (fun i : ι ↦ ‖heatOpH C hk one_pos (b i)‖ ^ 2) = fun i : ι ↦ (μ i) ^ 2 := by
    funext i
    rw [hb i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
  rwa [heq] at h

theorem finite_eigenval_fiber {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C)) (hk : 1 ≤ k) {μ : ι → ℝ}
    (hb : ∀ i : ι, heatOpH C hk one_pos (b i) = μ i • b i) {ν : ℝ} (hν : ν ≠ 0) :
    Set.Finite {i : ι | μ i = ν} := by
  have hs := (summable_eigenval_sq b hk hb).tendsto_cofinite_zero
  have hev : ∀ᶠ i in Filter.cofinite, (μ i) ^ 2 < ν ^ 2 :=
    hs.eventually (Iio_mem_nhds (sq_pos_of_ne_zero hν))
  have hfin : {i : ι | ¬ (μ i) ^ 2 < ν ^ 2}.Finite := Filter.eventually_cofinite.mp hev
  exact hfin.subset fun i (hi : μ i = ν) ↦ by simp [hi]

theorem countable_eigenbasis {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C)) (hk : 1 ≤ k) {μ : ι → ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i)
    (hb : ∀ i : ι, heatOpH C hk one_pos (b i) = μ i • b i) :
    Countable ι := by
  have hsupp : Function.support (fun i : ι ↦ (μ i) ^ 2) = Set.univ := by
    ext i
    simp [Function.mem_support, (hμ_pos i).ne']
  have hc := (summable_eigenval_sq b hk hb).countable_support
  rw [hsupp, Set.countable_univ_iff] at hc
  exact hc

/-- Restricted involutive Hodge star endomorphism on the `ν`-eigenspace of `heatOpH C hk one_pos`.
-/
def hodgeStarOnEigenspace (C : NormalFrameCover hdim o) (hk : 1 ≤ k) (ν : ℝ) :
    Module.End ℝ (Module.End.eigenspace (heatOpH C hk one_pos).toLinearMap ν) :=
  LinearMap.restrict (hodgeStarH C).toLinearMap fun u hu ↦ by
    rw [Module.End.mem_eigenspace_iff] at hu ⊢
    change heatOpH C hk one_pos u = ν • u at hu
    have hcomm : hodgeStarH C (heatOpH C hk one_pos u) = heatOpH C hk one_pos (hodgeStarH C u) := by
      have h := congrArg (fun L : FormL2Subspace C →L[ℝ] FormL2Subspace C ↦ L u)
        (hodgeStarH_comp_heatOpH C hk one_pos)
      simpa only [ContinuousLinearMap.comp_apply] using h
    change heatOpH C hk one_pos (hodgeStarH C u) = ν • hodgeStarH C u
    rw [← hcomm, hu, map_smul]

@[simp]
theorem hodgeStarOnEigenspace_apply_val (C : NormalFrameCover hdim o) (hk : 1 ≤ k) (ν : ℝ)
    (u : Module.End.eigenspace (heatOpH C hk one_pos).toLinearMap ν) :
    (hodgeStarOnEigenspace C hk ν u).1 = hodgeStarH C u.1 := by rfl

theorem hodgeStarOnEigenspace_sq (C : NormalFrameCover hdim o) (hk : 1 ≤ k) (ν : ℝ)
    (u : Module.End.eigenspace (heatOpH C hk one_pos).toLinearMap ν) :
    hodgeStarOnEigenspace C hk ν (hodgeStarOnEigenspace C hk ν u) = u := by
  apply Subtype.ext
  exact hodgeStarH_apply_hodgeStarH C u.1

private theorem trace_involution_eq_sub_finrank_aux {W ι : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (b : HilbertBasis ι ℝ W) (T J : W →L[ℝ] W)
    (hTsym : ∀ x y : W, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {μ : ι → ℝ} (hb : ∀ i : ι, T (b i) = μ i • b i) {ν : ℝ}
    (hfin : Set.Finite {i : ι | μ i = ν})
    (hmaps : ∀ u ∈ Module.End.eigenspace T.toLinearMap ν,
      J.toLinearMap u ∈ Module.End.eigenspace T.toLinearMap ν)
    (hJsq : ∀ u : W, J (J u) = u) :
    let V := Module.End.eigenspace T.toLinearMap ν
    let S : Module.End ℝ V := LinearMap.restrict J.toLinearMap hmaps
    ∑ i ∈ hfin.toFinset, ⟪J (b i), b i⟫_ℝ =
      (Module.finrank ℝ (Module.End.eigenspace S 1) : ℝ) -
        (Module.finrank ℝ (Module.End.eigenspace S (-1)) : ℝ) := by
  classical
  let V := Module.End.eigenspace T.toLinearMap ν
  let S : Module.End ℝ V := LinearMap.restrict J.toLinearMap hmaps
  let F : Finset ι := hfin.toFinset
  have hmemF : ∀ i : ι, i ∈ F ↔ μ i = ν := fun i ↦ by
    simp [F, Set.Finite.mem_toFinset]
  let v : F → V := fun i ↦
    ⟨b i.1, Module.End.mem_eigenspace_iff.mpr (by
      change T (b i.1) = ν • b i.1
      rw [hb i.1, (hmemF i.1).mp i.2])⟩
  have hon : Orthonormal ℝ v := by
    refine ⟨fun i ↦ b.orthonormal.1 i.1, fun i j hij ↦ ?_⟩
    exact b.orthonormal.2 (fun h ↦ hij (Subtype.ext h))
  have horth : ∀ (u : V) (j : ι), μ j ≠ ν → ⟪b j, u.1⟫_ℝ = 0 := fun u j hj ↦ by
    have hu : T u.1 = ν • u.1 := Module.End.mem_eigenspace_iff.mp u.2
    have hsym := hTsym (b j) u.1
    rw [hb j, hu, real_inner_smul_left, real_inner_smul_right] at hsym
    have hne : μ j - ν ≠ 0 := sub_ne_zero.mpr hj
    have h0 : (μ j - ν) * ⟪b j, u.1⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hsp : (⊤ : Submodule ℝ V) ≤ Submodule.span ℝ (Set.range v) := by
    intro u _
    have hrepr : HasSum (fun j : ι ↦ ⟪b j, u.1⟫_ℝ • b j) u.1 := by
      have h0 := b.hasSum_repr u.1
      simpa only [b.repr_apply_apply] using h0
    have hzero : ∀ j ∉ F, ⟪b j, u.1⟫_ℝ • b j = 0 := fun j hj ↦ by
      rw [horth u j (mt (hmemF j).mpr hj), zero_smul]
    have hsum_val : u.1 = ∑ j ∈ F, ⟪b j, u.1⟫_ℝ • b j := by
      have hfin_s : HasSum (fun j : ι ↦ ⟪b j, u.1⟫_ℝ • b j)
          (∑ j ∈ F, ⟪b j, u.1⟫_ℝ • b j) := hasSum_sum_of_ne_finset_zero hzero
      exact hrepr.unique hfin_s
    have hsum_V : u = ∑ i : F, ⟪b i.1, u.1⟫_ℝ • v i := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [SetLike.val_smul]
      conv_lhs => rw [hsum_val]
      exact (Finset.sum_attach F fun j ↦ ⟪b j, u.1⟫_ℝ • b j).symm
    rw [hsum_V]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let e : OrthonormalBasis F ℝ V := OrthonormalBasis.mk hon hsp
  have he : ∀ i : F, e i = v i := fun i ↦ congrFun (OrthonormalBasis.coe_mk hon hsp) i
  have _ : FiniteDimensional ℝ V := Module.Finite.of_basis e.toBasis
  have htr1 : S.trace ℝ V = ∑ i ∈ F, ⟪J (b i), b i⟫_ℝ := by
    rw [LinearMap.trace_eq_sum_inner S e]
    have h1 : (∑ i : F, ⟪e i, S (e i)⟫_ℝ) = ∑ i : F, ⟪J (b i.1), b i.1⟫_ℝ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [he i]
      change ⟪b i.1, J (b i.1)⟫_ℝ = ⟪J (b i.1), b i.1⟫_ℝ
      exact real_inner_comm _ _
    rw [h1]
    exact Finset.sum_attach F (fun i ↦ ⟪J (b i), b i⟫_ℝ)
  have hSsq : ∀ x : V, S (S x) = x := fun x ↦ Subtype.ext (hJsq x.1)
  let Vp := Module.End.eigenspace S 1
  let Vm := Module.End.eigenspace S (-1)
  have hmem_p : ∀ x : V, (1 / 2 : ℝ) • (x + S x) ∈ Vp := fun x ↦ by
    rw [Module.End.mem_eigenspace_iff, map_smul, map_add, hSsq, one_smul, add_comm]
  have hmem_m : ∀ x : V, (1 / 2 : ℝ) • (x - S x) ∈ Vm := fun x ↦ by
    rw [Module.End.mem_eigenspace_iff, map_smul, map_sub, hSsq,
      neg_one_smul, ← smul_neg, neg_sub]
  let eqv : V ≃ₗ[ℝ] Vp × Vm :=
    { toFun := fun x ↦ (⟨(1 / 2 : ℝ) • (x + S x), hmem_p x⟩,
        ⟨(1 / 2 : ℝ) • (x - S x), hmem_m x⟩)
      invFun := fun p ↦ p.1.1 + p.2.1
      map_add' := fun x y ↦ by
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add] <;> module
      map_smul' := fun c x ↦ by
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
            SetLike.val_smul, map_smul] <;> module
      left_inv := fun x ↦ by dsimp only; module
      right_inv := fun p ↦ by
        have hp : S p.1.1 = p.1.1 := by
          simpa using Module.End.mem_eigenspace_iff.mp p.1.2
        have hm : S p.2.1 = -p.2.1 := by
          simpa using Module.End.mem_eigenspace_iff.mp p.2.2
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [map_add, hp, hm] <;> module }
  have hconj : eqv.conj S = LinearMap.prodMap (LinearMap.id : Vp →ₗ[ℝ] Vp)
      (-LinearMap.id : Vm →ₗ[ℝ] Vm) := by
    apply LinearMap.ext; rintro ⟨x, y⟩
    have hx : S x.1 = x.1 := by simpa using Module.End.mem_eigenspace_iff.mp x.2
    have hy : S y.1 = -y.1 := by simpa using Module.End.mem_eigenspace_iff.mp y.2
    have hSxy : S (x.1 + y.1) = x.1 - y.1 := by rw [map_add, hx, hy, sub_eq_add_neg]
    have hSSxy : S (x.1 - y.1) = x.1 + y.1 := by rw [map_sub, hx, hy, sub_neg_eq_add]
    change eqv (S (x.1 + y.1)) = (x, -y)
    rw [hSxy]
    apply Prod.ext <;> apply Subtype.ext
    · change (1 / 2 : ℝ) • ((x.1 - y.1) + S (x.1 - y.1)) = x.1
      rw [hSSxy]; module
    · change (1 / 2 : ℝ) • ((x.1 - y.1) - S (x.1 - y.1)) = -y.1
      rw [hSSxy]; module
  have htr2 : S.trace ℝ V =
      (Module.finrank ℝ Vp : ℝ) - (Module.finrank ℝ Vm : ℝ) := by
    rw [← LinearMap.trace_conj' S eqv, hconj, LinearMap.trace_prodMap', map_neg,
      LinearMap.trace_id, LinearMap.trace_id]
    ring
  rw [← htr1, htr2]

theorem sum_fiber_inner_hodgeStarH_eq_sub_finrank {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C)) (hk : 1 ≤ k) {μ : ι → ℝ}
    (hb : ∀ i : ι, heatOpH C hk one_pos (b i) = μ i • b i) {ν : ℝ} (hν : ν ≠ 0) :
    let S := hodgeStarOnEigenspace C hk ν
    ∑ i ∈ (finite_eigenval_fiber b hk hb hν).toFinset, ⟪hodgeStarH C (b i), b i⟫_ℝ =
      (Module.finrank ℝ (Module.End.eigenspace S 1) : ℝ) -
        (Module.finrank ℝ (Module.End.eigenspace S (-1)) : ℝ) :=
  trace_involution_eq_sub_finrank_aux b (heatOpH C hk one_pos) (hodgeStarH C)
    (isSymmetric_heatOpH C hk one_pos) hb (finite_eigenval_fiber b hk hb hν)
    (fun u hu ↦ by
      rw [Module.End.mem_eigenspace_iff] at hu ⊢
      change heatOpH C hk one_pos u = ν • u at hu
      have hcomm : hodgeStarH C (heatOpH C hk one_pos u) =
          heatOpH C hk one_pos (hodgeStarH C u) := by
        have h := congrArg (fun L : FormL2Subspace C →L[ℝ] FormL2Subspace C ↦ L u)
          (hodgeStarH_comp_heatOpH C hk one_pos)
        simpa only [ContinuousLinearMap.comp_apply] using h
      change heatOpH C hk one_pos (hodgeStarH C u) = ν • hodgeStarH C u
      rw [← hcomm, hu, map_smul])
    (hodgeStarH_apply_hodgeStarH C)

/-! ### 4. Harmonic signature at `ν = 1` and McKean–Singer cancellation for `0 < ν < 1` -/

private def eigenspaceEquivOfMaps {W A : Type*}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup A] [Module ℝ A]
    (T J : W →ₗ[ℝ] W) (ν sgn : ℝ)
    (hmaps : ∀ u ∈ Module.End.eigenspace T ν, J u ∈ Module.End.eigenspace T ν)
    (f : A →ₗ[ℝ] W)
    (g : (u : W) → T u = ν • u → J u = sgn • u → A)
    (hfT : ∀ a, T (f a) = ν • f a) (hfJ : ∀ a, J (f a) = sgn • f a)
    (hleft : ∀ a, g (f a) (hfT a) (hfJ a) = a)
    (hright : ∀ u hu hJ, f (g u hu hJ) = u) :
    A ≃ₗ[ℝ] Module.End.eigenspace (LinearMap.restrict J hmaps) sgn where
  toFun a :=
    ⟨⟨f a, Module.End.mem_eigenspace_iff.mpr (hfT a)⟩, by
      rw [Module.End.mem_eigenspace_iff]
      apply Subtype.ext
      exact hfJ a⟩
  invFun u :=
    g u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2)
      (by
        have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp u.2)
        rw [SetLike.val_smul] at h
        exact h)
  map_add' a b := by
    apply Subtype.ext; apply Subtype.ext; exact map_add f a b
  map_smul' c a := by
    apply Subtype.ext; apply Subtype.ext; exact map_smul f c a
  left_inv a := hleft a
  right_inv u := by
    apply Subtype.ext; apply Subtype.ext
    exact hright u.1.1 _ _

private theorem trace_involution_eq_sub_finrank_of_maps_aux {W ι A B : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (b : HilbertBasis ι ℝ W) (T J : W →L[ℝ] W)
    (hTsym : ∀ x y : W, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {μ : ι → ℝ} (hb : ∀ i : ι, T (b i) = μ i • b i) {ν : ℝ}
    (hfin : Set.Finite {i : ι | μ i = ν})
    (hcomm : ∀ u : W, T u = ν • u → T (J u) = ν • J u)
    (hJsq : ∀ u : W, J (J u) = u)
    (fA : A →ₗ[ℝ] W) (gA : (u : W) → T u = ν • u → J u = (1 : ℝ) • u → A)
    (hfAT : ∀ a, T (fA a) = ν • fA a) (hfAJ : ∀ a, J (fA a) = (1 : ℝ) • fA a)
    (hleftA : ∀ a, gA (fA a) (hfAT a) (hfAJ a) = a)
    (hrightA : ∀ u hu hJ, fA (gA u hu hJ) = u)
    (fB : B →ₗ[ℝ] W) (gB : (u : W) → T u = ν • u → J u = (-1 : ℝ) • u → B)
    (hfBT : ∀ x, T (fB x) = ν • fB x) (hfBJ : ∀ x, J (fB x) = (-1 : ℝ) • fB x)
    (hleftB : ∀ x, gB (fB x) (hfBT x) (hfBJ x) = x)
    (hrightB : ∀ u hu hJ, fB (gB u hu hJ) = u) :
    ∑ i ∈ hfin.toFinset, ⟪J (b i), b i⟫_ℝ =
      (Module.finrank ℝ A : ℝ) - (Module.finrank ℝ B : ℝ) := by
  have hmaps : ∀ u ∈ Module.End.eigenspace T.toLinearMap ν,
      J.toLinearMap u ∈ Module.End.eigenspace T.toLinearMap ν := fun u hu ↦
    Module.End.mem_eigenspace_iff.mpr (hcomm u (Module.End.mem_eigenspace_iff.mp hu))
  rw [trace_involution_eq_sub_finrank_aux b T J hTsym hb hfin hmaps hJsq]
  have eA := eigenspaceEquivOfMaps T.toLinearMap J.toLinearMap ν 1 hmaps
    fA gA hfAT hfAJ hleftA hrightA
  have eB := eigenspaceEquivOfMaps T.toLinearMap J.toLinearMap ν (-1) hmaps
    fB gB hfBT hfBJ hleftB hrightB
  rw [eA.finrank_eq, eB.finrank_eq]

private theorem trace_involution_eq_zero_aux {W ι : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (b : HilbertBasis ι ℝ W) (T J : W →L[ℝ] W)
    (hTsym : ∀ x y : W, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {μ : ι → ℝ} (hb : ∀ i : ι, T (b i) = μ i • b i) {ν : ℝ}
    (hfin : Set.Finite {i : ι | μ i = ν})
    (hcomm : ∀ u : W, T u = ν • u → T (J u) = ν • J u)
    (hJsq : ∀ u : W, J (J u) = u)
    (K : W →ₗ[ℝ] W)
    (hKT : ∀ u : W, T u = ν • u → T (K u) = ν • K u)
    (hKinv : ∀ u : W, T u = ν • u → K (K u) = u)
    (hKanti : ∀ u : W, T u = ν • u → ∀ sgn : ℝ, J u = sgn • u → J (K u) = (-sgn) • K u) :
    ∑ i ∈ hfin.toFinset, ⟪J (b i), b i⟫_ℝ = 0 := by
  have hmaps : ∀ u ∈ Module.End.eigenspace T.toLinearMap ν,
      J.toLinearMap u ∈ Module.End.eigenspace T.toLinearMap ν := fun u hu ↦
    Module.End.mem_eigenspace_iff.mpr (hcomm u (Module.End.mem_eigenspace_iff.mp hu))
  let S := LinearMap.restrict J.toLinearMap hmaps
  let eqv : Module.End.eigenspace S 1 ≃ₗ[ℝ] Module.End.eigenspace S (-1) :=
    { toFun := fun u ↦
        ⟨⟨K u.1.1, Module.End.mem_eigenspace_iff.mpr
            (hKT u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2))⟩, by
          rw [Module.End.mem_eigenspace_iff]
          apply Subtype.ext
          have huJ : J u.1.1 = (1 : ℝ) • u.1.1 := by
            have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp u.2)
            rw [SetLike.val_smul] at h
            exact h
          exact hKanti u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2) 1 huJ⟩
      invFun := fun u ↦
        ⟨⟨K u.1.1, Module.End.mem_eigenspace_iff.mpr
            (hKT u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2))⟩, by
          rw [Module.End.mem_eigenspace_iff]
          apply Subtype.ext
          have huJ : J u.1.1 = (-1 : ℝ) • u.1.1 := by
            have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp u.2)
            rw [SetLike.val_smul] at h
            exact h
          have h := hKanti u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2) (-1) huJ
          rw [neg_neg] at h
          exact h⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext; apply Subtype.ext; exact map_add K u.1.1 v.1.1
      map_smul' := fun c u ↦ by
        apply Subtype.ext; apply Subtype.ext; exact map_smul K c u.1.1
      left_inv := fun u ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact hKinv u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2)
      right_inv := fun u ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact hKinv u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2) }
  rw [trace_involution_eq_sub_finrank_aux b T J hTsym hb hfin hmaps hJsq,
    eqv.finrank_eq, sub_self]

private theorem hodgeStarH_comm_heatOpH_eigen (C : NormalFrameCover hdim o) (hk : 1 ≤ k) {ν : ℝ}
    (u : FormL2Subspace C) (hu : heatOpH C hk one_pos u = ν • u) :
    heatOpH C hk one_pos (hodgeStarH C u) = ν • hodgeStarH C u := by
  have hcomm : hodgeStarH C (heatOpH C hk one_pos u) = heatOpH C hk one_pos (hodgeStarH C u) := by
    have h := congrArg (fun L : FormL2Subspace C →L[ℝ] FormL2Subspace C ↦ L u)
      (hodgeStarH_comp_heatOpH C hk one_pos)
    simpa only [ContinuousLinearMap.comp_apply] using h
  rw [← hcomm, hu, map_smul]

private theorem eigenForm_hodgeLaplacian_zero (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    (h24 : 2 * k + 2 * k = 4 * k)
    {u : FormL2Subspace C} (hu : heatOpH C hk one_pos u = (1 : ℝ) • u) :
    SmoothForm.hodgeLaplacian o h24 (eigenForm C hk 1 u) = 0 := by
  have hlap := hodgeLaplacian_eigenForm C hk one_pos hu
  simpa using hlap

private theorem eigenForm_hodgeStar_eq_smul (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    (h24 : 2 * k + 2 * k = 4 * k) {ν : ℝ} (hν : ν ≠ 0) {u : FormL2Subspace C}
    (hu : heatOpH C hk one_pos u = ν • u) (sgn : ℝ) (hS : hodgeStarH C u = sgn • u) :
    SmoothForm.hodgeStar o h24 (eigenForm C hk ν u) = sgn • eigenForm C hk ν u := by
  apply smoothToSubspace_injective hk C
  rw [← hodgeStarH_smoothToSubspace C (eigenForm C hk ν u), smoothToSubspace_smul,
    smoothToSubspace_eigenForm C hk hν hu, hS]

/-- On the eigenvalue-`1` fiber (`Δ = 0`), the trace of `hodgeStarH C` equals
`(harmonicSignatureIndex o _ : ℝ)`. -/
theorem sum_fiber_one_inner_hodgeStarH {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C)) (hk : 1 ≤ k) {μ : ι → ℝ}
    (hb : ∀ i : ι, heatOpH C hk one_pos (b i) = μ i • b i) :
    ∑ i ∈ (finite_eigenval_fiber b hk hb one_ne_zero).toFinset, ⟪hodgeStarH C (b i), b i⟫_ℝ =
      (harmonicSignatureIndex o (by omega : 2 * k + 2 * k = 4 * k) : ℝ) := by
  have h24 : 2 * k + 2 * k = 4 * k := by omega
  rw [harmonicSignatureIndex_def]
  push_cast
  let A := harmonicSelfDualForms (o.reindex (finCongr h24.symm))
  let B := harmonicAntiSelfDualForms (o.reindex (finCongr h24.symm))
  let fA : A →ₗ[ℝ] FormL2Subspace C :=
    { toFun := fun α ↦ smoothToSubspace C α.1
      map_add' := fun α β ↦ smoothToSubspace_add C α.1 β.1
      map_smul' := fun c α ↦ smoothToSubspace_smul C c α.1 }
  let fB : B →ₗ[ℝ] FormL2Subspace C :=
    { toFun := fun α ↦ smoothToSubspace C α.1
      map_add' := fun α β ↦ smoothToSubspace_add C α.1 β.1
      map_smul' := fun c α ↦ smoothToSubspace_smul C c α.1 }
  have hT_harm : ∀ (α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)),
      α ∈ harmonicForms (o.reindex (finCongr h24.symm)) rfl →
      heatOpH C hk one_pos (smoothToSubspace C α) = (1 : ℝ) • smoothToSubspace C α :=
    fun α hα ↦ by
      rw [mem_harmonicForms, hodgeLaplacian_reindex_finCongr o h24] at hα
      have h0 := heatOpH_of_hodgeLaplacian_eq_smul C hk (lam := 0) (by simpa using hα) one_pos
      simpa using h0
  refine trace_involution_eq_sub_finrank_of_maps_aux b (heatOpH C hk one_pos) (hodgeStarH C)
    (isSymmetric_heatOpH C hk one_pos) hb (finite_eigenval_fiber b hk hb one_ne_zero)
    (fun u hu ↦ hodgeStarH_comm_heatOpH_eigen C hk u hu) (hodgeStarH_apply_hodgeStarH C)
    fA (fun u hu hJ ↦ ⟨eigenForm C hk 1 u, (mem_harmonicSelfDualForms _ _).mpr
      ⟨by rw [mem_harmonicForms, hodgeLaplacian_reindex_finCongr o h24]
          exact eigenForm_hodgeLaplacian_zero C hk h24 hu,
       by rw [SmoothForm.mem_selfDualForms, hodgeStar_reindex_finCongr o h24]
          simpa using eigenForm_hodgeStar_eq_smul C hk h24 one_ne_zero hu 1 hJ⟩⟩)
    (fun a ↦ hT_harm a.1 ((mem_harmonicSelfDualForms _ _).mp a.2).1)
    (fun a ↦ by
      have hs := SmoothForm.mem_selfDualForms.mp ((mem_harmonicSelfDualForms _ _).mp a.2).2
      rw [hodgeStar_reindex_finCongr o h24] at hs
      change hodgeStarH C (smoothToSubspace C a.1) = (1 : ℝ) • smoothToSubspace C a.1
      rw [hodgeStarH_smoothToSubspace, hs, one_smul])
    (fun a ↦ Subtype.ext (smoothToSubspace_injective hk C
      (smoothToSubspace_eigenForm C hk one_ne_zero
        (hT_harm a.1 ((mem_harmonicSelfDualForms _ _).mp a.2).1))))
    (fun u hu _ ↦ smoothToSubspace_eigenForm C hk one_ne_zero hu)
    fB (fun u hu hJ ↦ ⟨eigenForm C hk 1 u, (mem_harmonicAntiSelfDualForms _ _).mpr
      ⟨by rw [mem_harmonicForms, hodgeLaplacian_reindex_finCongr o h24]
          exact eigenForm_hodgeLaplacian_zero C hk h24 hu,
       by rw [SmoothForm.mem_antiSelfDualForms, hodgeStar_reindex_finCongr o h24]
          simpa using eigenForm_hodgeStar_eq_smul C hk h24 one_ne_zero hu (-1) hJ⟩⟩)
    (fun a ↦ hT_harm a.1 ((mem_harmonicAntiSelfDualForms _ _).mp a.2).1)
    (fun a ↦ by
      have hs := SmoothForm.mem_antiSelfDualForms.mp ((mem_harmonicAntiSelfDualForms _ _).mp a.2).2
      rw [hodgeStar_reindex_finCongr o h24] at hs
      change hodgeStarH C (smoothToSubspace C a.1) = (-1 : ℝ) • smoothToSubspace C a.1
      rw [hodgeStarH_smoothToSubspace, hs, ← neg_one_smul ℝ a.1, smoothToSubspace_smul])
    (fun a ↦ Subtype.ext (smoothToSubspace_injective hk C
      (smoothToSubspace_eigenForm C hk one_ne_zero
        (hT_harm a.1 ((mem_harmonicAntiSelfDualForms _ _).mp a.2).1))))
    (fun u hu _ ↦ smoothToSubspace_eigenForm C hk one_ne_zero hu)

private theorem smul_cancel_sq {W : Type*} [AddCommGroup W] [Module ℝ W]
    {lam : ℝ} (hlam : lam ≠ 0) (x : W) :
    lam⁻¹ • (lam⁻¹ • (lam • (lam • x))) = x := by
  rw [inv_smul_smul₀ hlam, inv_smul_smul₀ hlam]

private theorem mcKeanSinger_eigen (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {ν : ℝ} (hν0 : 0 < ν) {u : FormL2Subspace C} (hu : heatOpH C hk one_pos u = ν • u) :
    heatOpH C hk one_pos
        ((-Real.log ν)⁻¹ • smoothToSubspace C (mcKeanSingerOp hk o (eigenForm C hk ν u))) =
      ν • ((-Real.log ν)⁻¹ • smoothToSubspace C (mcKeanSingerOp hk o (eigenForm C hk ν u))) := by
  have h24 : 2 * k + 2 * k = 4 * k := by omega
  let lam : ℝ := -Real.log ν
  have hlap : SmoothForm.hodgeLaplacian o h24 (eigenForm C hk ν u) =
      lam • eigenForm C hk ν u := hodgeLaplacian_eigenForm C hk hν0 hu
  have hTlap : SmoothForm.hodgeLaplacian o h24 (mcKeanSingerOp hk o (eigenForm C hk ν u)) =
      lam • mcKeanSingerOp hk o (eigenForm C hk ν u) := by
    rw [hodgeLaplacian_mcKeanSingerOp, hlap, map_smul]
  have hact := heatOpH_of_hodgeLaplacian_eq_smul C hk hTlap one_pos
  have hexp : Real.exp (-(1 : ℝ) * lam) = ν := by
    dsimp only [lam]; rw [neg_one_mul, neg_neg, Real.exp_log hν0]
  rw [hexp] at hact
  rw [map_smul, hact, smul_comm]

private theorem mcKeanSinger_inv (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {u : FormL2Subspace C}
    (hu : heatOpH C hk one_pos u = ν • u) :
    let lam := -Real.log ν
    let w := lam⁻¹ • smoothToSubspace C (mcKeanSingerOp hk o (eigenForm C hk ν u))
    lam⁻¹ • smoothToSubspace C (mcKeanSingerOp hk o (eigenForm C hk ν w)) = u := by
  have h24 : 2 * k + 2 * k = 4 * k := by omega
  let lam : ℝ := -Real.log ν
  have hlam_ne : lam ≠ 0 := by
    have := Real.log_neg hν0 hν1
    dsimp only [lam]; linarith
  have hlap : SmoothForm.hodgeLaplacian o h24 (eigenForm C hk ν u) =
      lam • eigenForm C hk ν u := hodgeLaplacian_eigenForm C hk hν0 hu
  have hm := mcKeanSinger_eigen C hk hν0 hu
  have hTeig : eigenForm C hk ν
      (lam⁻¹ • smoothToSubspace C (mcKeanSingerOp hk o (eigenForm C hk ν u))) =
      lam⁻¹ • mcKeanSingerOp hk o (eigenForm C hk ν u) := by
    apply smoothToSubspace_injective hk C
    rw [smoothToSubspace_eigenForm C hk hν0.ne' hm, smoothToSubspace_smul]
  dsimp only
  rw [hTeig, map_smul, mcKeanSingerOp_mcKeanSingerOp, hlap, map_smul, hlap,
    smoothToSubspace_smul, smoothToSubspace_smul, smoothToSubspace_smul,
    smoothToSubspace_eigenForm C hk hν0.ne' hu]
  exact smul_cancel_sq hlam_ne u

private theorem mcKeanSinger_anticomm_star (C : NormalFrameCover hdim o) (hk : 1 ≤ k)
    {ν : ℝ} (hν0 : 0 < ν) {u : FormL2Subspace C} (hu : heatOpH C hk one_pos u = ν • u)
    (sgn : ℝ) (hsgn : hodgeStarH C u = sgn • u) :
    let lam := -Real.log ν
    hodgeStarH C (lam⁻¹ • smoothToSubspace C (mcKeanSingerOp hk o (eigenForm C hk ν u))) =
      (-sgn) • (lam⁻¹ • smoothToSubspace C (mcKeanSingerOp hk o (eigenForm C hk ν u))) := by
  have h24 : 2 * k + 2 * k = 4 * k := by omega
  have hψ_star : SmoothForm.hodgeStar o h24 (eigenForm C hk ν u) =
      sgn • eigenForm C hk ν u :=
    eigenForm_hodgeStar_eq_smul C hk h24 hν0.ne' hu sgn hsgn
  have hmc : SmoothForm.hodgeStar o h24 (mcKeanSingerOp hk o (eigenForm C hk ν u)) =
      (-sgn) • mcKeanSingerOp hk o (eigenForm C hk ν u) := by
    rw [hodgeStar_mcKeanSingerOp, hψ_star, map_smul, ← neg_smul]
  dsimp only
  rw [map_smul, hodgeStarH_smoothToSubspace, hmc, smoothToSubspace_smul, smul_comm]

/-- **McKean–Singer cancellation**: for every eigenvalue `ν ∈ (0, 1)`, the trace of `hodgeStarH C`
on the `ν`-eigenspace vanishes because `(-Real.log ν)⁻¹ • mcKeanSingerOp hk o` exchanges the
self-dual and anti-self-dual eigenspaces isomorphically. -/
theorem sum_fiber_lt_one_inner_hodgeStarH {C : NormalFrameCover hdim o} {ι : Type*}
    (b : HilbertBasis ι ℝ (FormL2Subspace C)) (hk : 1 ≤ k) {μ : ι → ℝ}
    (hb : ∀ i : ι, heatOpH C hk one_pos (b i) = μ i • b i)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∑ i ∈ (finite_eigenval_fiber b hk hb hν0.ne').toFinset, ⟪hodgeStarH C (b i), b i⟫_ℝ = 0 := by
  let lam : ℝ := -Real.log ν
  let K : FormL2Subspace C →ₗ[ℝ] FormL2Subspace C :=
    { toFun := fun u ↦ lam⁻¹ • smoothToSubspace C (mcKeanSingerOp hk o (eigenForm C hk ν u))
      map_add' := fun u v ↦ by
        rw [eigenForm_add, map_add, smoothToSubspace_add, smul_add]
      map_smul' := fun c u ↦ by
        rw [eigenForm_smul, map_smul, smoothToSubspace_smul, smul_comm]; rfl }
  exact trace_involution_eq_zero_aux b (heatOpH C hk one_pos) (hodgeStarH C)
    (isSymmetric_heatOpH C hk one_pos) hb (finite_eigenval_fiber b hk hb hν0.ne')
    (fun u hu ↦ hodgeStarH_comm_heatOpH_eigen C hk u hu) (hodgeStarH_apply_hodgeStarH C)
    K (fun u hu ↦ mcKeanSinger_eigen C hk hν0 hu)
    (fun u hu ↦ mcKeanSinger_inv C hk hν0 hν1 hu)
    (fun u hu sgn hsgn ↦ mcKeanSinger_anticomm_star C hk hν0 hu sgn hsgn)

end HeatSpectralTheory

end TauCeti
