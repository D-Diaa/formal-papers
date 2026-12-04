/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinHilbert
public import TauCeti.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Spectral Theory of the Spin Heat Operator and McKean–Singer Cancellation

On a closed oriented smooth Riemannian manifold `(M, g, o)` of dimension `4 * (k + 1)` equipped
with a finite spin frame cover `C : SpinFrameCover hdim o P S`, this module establishes the
spectral decomposition of `spinHeatOpH C one_pos` on `SpinL2Subspace C` and computes the
eigenspace traces of the chirality grading involution `spinGradingH C`.

## Main definitions and results

* `TauCeti.eigenSpinor`: the smooth spinor representative `μ⁻¹ • spinHeatLift C 1 u` of an `L²`
  eigenvector `u` of `spinHeatOpH C one_pos` with eigenvalue `μ ≠ 0`.
* `TauCeti.exists_spinHeatOpH_eigenbasis`: orthonormal eigenbasis `b` of `SpinL2Subspace C` for
  `spinHeatOpH C one_pos` with eigenvalues `0 < μ i ≤ 1`.
* `TauCeti.spinHeatOpH_eigen_rpow`, `TauCeti.spinHeatOp_eigenSpinor`: semigroup eigenvalue law
  `spinHeatOpH C ht u = (μ ^ t) • u` for all `t > 0`.
* `TauCeti.spinLaplacianFun_eigenSpinor`: every eigenspinor of `spinHeatOpH C one_pos` with
  eigenvalue `μ > 0` satisfies `D² σ = (-Real.log μ) • σ`.
* `TauCeti.spinHeatOpH_of_spinLaplacianFun_eq_smul`: spectral converse: if `D² σ = lam • σ`, then
  `spinHeatOp C t σ.1 = Real.exp (-t * lam) • σ.1` for all `t > 0`.
* `TauCeti.sum_fiber_one_inner_spinGradingH`: on the eigenvalue-`1` fiber (`D² = 0`, hence
  `D = 0`), the real fiber trace of `spinGradingH C` equals
  `2 * ((Module.finrank ℂ (LinearMap.ker (geomDiracPosCLinear P S)) : ℝ) -
    (Module.finrank ℂ (LinearMap.ker (geomDiracNegCLinear P S)) : ℝ))`.
* `TauCeti.sum_fiber_lt_one_inner_spinGradingH`: for `0 < ν < 1`, `(Real.sqrt (-Real.log ν))⁻¹ • D`
  exchanges the `+1` and `-1` eigenspaces of `spinGradingH C`, forcing the fiber trace to vanish
  (**McKean–Singer cancellation**).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinGrading spinGrading_apply spinDiracFun
  spinDiracFun_apply_prod spinLaplacianFun spinLaplacianFun_apply_prod)

section SpinSpectralTheory

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-! ### 1. Smooth eigenspinors, semigroup eigenvalue law, and Dirac Laplacian PDE -/

/-- Smooth spinor representative `μ⁻¹ • spinHeatLift C 1 u` associated with an `L²` eigenvector `u`
of `spinHeatOpH C one_pos` with eigenvalue `μ ≠ 0`. -/
def eigenSpinor {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (μ : ℝ) (u : SpinL2Subspace C) : SmoothSpinor P :=
  μ⁻¹ • ⟨spinHeatLift C 1 (u : SpinL2Ambient C),
    isSmoothSpinor_spinHeatLift C one_pos (u : SpinL2Ambient C)⟩

theorem eigenSpinor_add {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (μ : ℝ) (u v : SpinL2Subspace C) :
    eigenSpinor C μ (u + v) = eigenSpinor C μ u + eigenSpinor C μ v := by
  apply Subtype.ext
  change (μ⁻¹ • spinHeatLift C 1 ((u + v : SpinL2Subspace C) : SpinL2Ambient C)) =
    μ⁻¹ • spinHeatLift C 1 (u : SpinL2Ambient C) +
      μ⁻¹ • spinHeatLift C 1 (v : SpinL2Ambient C)
  rw [Submodule.coe_add, spinHeatLift_add C one_pos (u : SpinL2Ambient C) (v : SpinL2Ambient C),
    smul_add]

theorem eigenSpinor_smul {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (μ c : ℝ) (u : SpinL2Subspace C) :
    eigenSpinor C μ (c • u) = c • eigenSpinor C μ u := by
  apply Subtype.ext
  change (μ⁻¹ • spinHeatLift C 1 ((c • u : SpinL2Subspace C) : SpinL2Ambient C)) =
    c • (μ⁻¹ • spinHeatLift C 1 (u : SpinL2Ambient C))
  rw [Submodule.coe_smul_of_tower, spinHeatLift_smul C one_pos c (u : SpinL2Ambient C), smul_comm]

theorem smoothSpinorToSubspace_eigenSpinor {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {μ : ℝ} (hμ : μ ≠ 0) {u : SpinL2Subspace C} (hu : spinHeatOpH C one_pos u = μ • u) :
    smoothSpinorToSubspace C (eigenSpinor C μ u) = u := by
  rw [eigenSpinor, smoothSpinorToSubspace_smul, ← spinHeatOpH_apply C one_pos u, hu, smul_smul,
    inv_mul_cancel₀ hμ, one_smul]

theorem eigenval_pos_of_ne_zero_spin {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {μ : ℝ} {u : SpinL2Subspace C} (hu_ne : u ≠ 0)
    (hu : spinHeatOpH C one_pos u = μ • u) : 0 < μ := by
  have hnn : 0 ≤ μ := by
    have h1 := inner_spinHeatOpH_self_nonneg C one_pos u
    rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have hnorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    nlinarith
  have hne : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hu
    have hmem : u ∈ LinearMap.ker (spinHeatOpH C one_pos).toLinearMap := hu
    rw [ker_spinHeatOpH_eq_bot C one_pos, Submodule.mem_bot] at hmem
    exact hu_ne hmem
  exact lt_of_le_of_ne hnn hne.symm

private theorem spinIterate_clm_sub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : W →L[ℝ] W) (n : ℕ) (u v : W) :
    T^[n] (u - v) = T^[n] u - T^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

private theorem spinIterate_clm_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : W →L[ℝ] W) (n : ℕ) (c : ℝ) (u : W) :
    T^[n] (c • u) = c • T^[n] u := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_smul]

theorem spinHeatOpH_iterate {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t : ℝ} (ht : 0 < t) (n : ℕ) (u : SpinL2Subspace C) :
    (spinHeatOpH C ht)^[n + 1] u =
      spinHeatOpH C (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) ht) u := by
  induction n with
  | zero =>
    change spinHeatOpH C ht u = _
    exact congrArg (fun L : SpinL2Subspace C →L[ℝ] SpinL2Subspace C ↦ L u)
      (spinHeatOpH_congr C ht _ (by simp))
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hcomp := spinHeatOpH_comp_spinHeatOpH C ht
      (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) ht)
    have heq : t + ((n + 1 : ℕ) : ℝ) * t = ((n + 2 : ℕ) : ℝ) * t := by push_cast; ring
    exact congrArg (fun L : SpinL2Subspace C →L[ℝ] SpinL2Subspace C ↦ L u)
      (hcomp.trans (spinHeatOpH_congr C _
        (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos (n + 1))) ht) heq))

private theorem spin_unit_frac_of_pos {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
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
        rw [spinIterate_clm_sub T j (T u) (c • u), spinIterate_clm_smul T j c u,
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

theorem spinHeatOpH_unit_frac {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {μ : ℝ} (hμ : 0 < μ) {u : SpinL2Subspace C}
    (hu : spinHeatOpH C one_pos u = μ • u) {q : ℕ} (hq : 1 ≤ q) :
    spinHeatOpH C (div_pos one_pos (Nat.cast_pos.mpr (by omega : 0 < q))) u =
      (μ ^ ((1 : ℝ) / q)) • u := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have htq : 0 < (1 : ℝ) / q := div_pos one_pos hq_pos
  refine spin_unit_frac_of_pos (spinHeatOpH C htq) (fun j v ↦ ?_) hμ hq ?_
  · cases j with
    | zero =>
      simp only [Function.iterate_zero_apply, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    | succ j' =>
      rw [spinHeatOpH_iterate C htq j' v]
      exact inner_spinHeatOpH_self_nonneg C _ v
  · cases q with
    | zero => omega
    | succ q' =>
      rw [spinHeatOpH_iterate C htq q' u]
      have heq : ((q' + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((q' + 1 : ℕ) : ℝ)) = 1 :=
        mul_one_div_cancel hq_pos.ne'
      exact (congrArg (fun L : SpinL2Subspace C →L[ℝ] SpinL2Subspace C ↦ L u)
        (spinHeatOpH_congr C _ one_pos heq)).trans hu

theorem spinHeatOpH_rat {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {μ : ℝ} (hμ : 0 < μ) {u : SpinL2Subspace C}
    (hu : spinHeatOpH C one_pos u = μ • u) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    spinHeatOpH C (div_pos (Nat.cast_pos.mpr (by omega : 0 < p))
      (Nat.cast_pos.mpr (by omega : 0 < q))) u =
      (μ ^ ((p : ℝ) / q)) • u := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have htq : 0 < (1 : ℝ) / q := div_pos one_pos hq_pos
  have hstep := spinHeatOpH_unit_frac C hμ hu hq
  have hiter : ∀ n : ℕ, (spinHeatOpH C htq)^[n] u = ((μ ^ ((1 : ℝ) / q)) ^ n) • u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hstep, smul_smul, pow_succ]
  cases p with
  | zero => omega
  | succ p' =>
    have h1 := spinHeatOpH_iterate C htq p' u
    rw [hiter (p' + 1)] at h1
    have hteq : ((p' + 1 : ℕ) : ℝ) * ((1 : ℝ) / q) = ((p' + 1 : ℕ) : ℝ) / q := by ring
    have h2 : spinHeatOpH C (div_pos (Nat.cast_pos.mpr (Nat.succ_pos p')) hq_pos) u =
        ((μ ^ ((1 : ℝ) / q)) ^ (p' + 1)) • u :=
      ((congrArg (fun L : SpinL2Subspace C →L[ℝ] SpinL2Subspace C ↦ L u)
        (spinHeatOpH_congr C _ _ hteq.symm)).trans h1.symm)
    rw [h2]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le]
    congr 1; ring

theorem spinHeatOp_eigenSpinor {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {μ : ℝ} (hμ : 0 < μ) {u : SpinL2Subspace C}
    (hu : spinHeatOpH C one_pos u = μ • u) {t : ℝ} (ht : 0 < t) :
    spinHeatOp C t (eigenSpinor C μ u).1 = (μ ^ t) • (eigenSpinor C μ u).1 := by
  let ψ := eigenSpinor C μ u
  have hψ_sub : smoothSpinorToSubspace C ψ = u :=
    smoothSpinorToSubspace_eigenSpinor C hμ.ne' hu
  have hrat_eq : ∀ {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q),
      spinHeatOp C ((p : ℝ) / q) ψ.1 = (μ ^ ((p : ℝ) / q)) • ψ.1 := fun {p q} hp hq ↦ by
    have hH := spinHeatOpH_rat C hμ hu hp hq
    rw [← hψ_sub, spinHeatOpH_smoothSpinorToSubspace, ← smoothSpinorToSubspace_smul] at hH
    exact congrArg Subtype.val (smoothSpinorToSubspace_injective C hH)
  funext x
  have hfn_zero : spinNorm P x (spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) = 0 := by
    by_contra hne
    have hε : 0 < spinNorm P x (spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) :=
      lt_of_le_of_ne (spinNorm_nonneg P x _) (Ne.symm hne)
    obtain ⟨B, hB_nn, hB⟩ := exists_lipschitz_spinHeatOp_on_Icc C (t₁ := t / 2) (t₂ := t + 1)
      (half_pos ht) (by linarith) (ψ.2.of_le (by simp))
    have hcont : ContinuousAt (fun s : ℝ ↦ μ ^ s) t :=
      (continuous_const.rpow continuous_id fun _ ↦ Or.inl hμ.ne').continuousAt
    have hη : 0 < (spinNorm P x (spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x)) /
        (2 * (spinNorm P x (ψ.1 x) + 1)) := by
      have hden : 0 < 2 * (spinNorm P x (ψ.1 x) + 1) := by
        have := spinNorm_nonneg P x (ψ.1 x); linarith
      exact div_pos hε hden
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont _ hη
    let δ : ℝ := min (min δ₁ 1)
      (spinNorm P x (spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) / (2 * (B + 1)))
    have hδ_pos : 0 < δ :=
      lt_min (lt_min hδ₁_pos zero_lt_one) (div_pos hε (by linarith))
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
      dsimp only [p]
      exact_mod_cast (Int.toNat_of_nonneg hr_num_pos.le).symm
    have hdist : |(r : ℝ) - t| < δ := by rw [abs_of_pos (by linarith)]; linarith
    have hdist_le_1 : (r : ℝ) ≤ t + 1 := by
      have h1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hr_mem : (r : ℝ) ∈ Set.Icc (t / 2) (t + 1) := ⟨by linarith, hdist_le_1⟩
    have ht_mem : t ∈ Set.Icc (t / 2) (t + 1) := ⟨by linarith, by linarith⟩
    have hdiff_eq : spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x =
        (spinHeatOp C t ψ.1 x - spinHeatOp C (r : ℝ) ψ.1 x) +
        (μ ^ (r : ℝ) - μ ^ t) • ψ.1 x := by
      have hre : spinHeatOp C (r : ℝ) ψ.1 x = (μ ^ (r : ℝ)) • ψ.1 x := by
        rw [hr_cast, hrat_eq hp hq]; rfl
      rw [hre, sub_smul]; abel
    have hlip : spinNorm P x (spinHeatOp C t ψ.1 x - spinHeatOp C (r : ℝ) ψ.1 x) <
        spinNorm P x (spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) / 2 := by
      have h1 := hB (r : ℝ) hr_mem t ht_mem x
      rw [abs_sub_comm] at h1
      have h3 : δ ≤ spinNorm P x (spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) / (2 * (B + 1)) :=
        min_le_right _ _
      calc spinNorm P x (spinHeatOp C t ψ.1 x - spinHeatOp C (r : ℝ) ψ.1 x)
          ≤ B * |(r : ℝ) - t| := h1
        _ < (B + 1) * δ := by
            have h4 : B * |(r : ℝ) - t| ≤ B * δ := mul_le_mul_of_nonneg_left hdist.le hB_nn
            nlinarith
        _ ≤ (B + 1) * (spinNorm P x (spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) /
              (2 * (B + 1))) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = spinNorm P x (spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) / 2 := by
            have hBp : B + 1 ≠ 0 := by linarith
            field_simp [hBp]
    have hpow : spinNorm P x ((μ ^ (r : ℝ) - μ ^ t) • ψ.1 x) <
        spinNorm P x (spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) / 2 := by
      rw [spinNorm_smul]
      have hlt_δ1 : dist (r : ℝ) t < δ₁ := by
        rw [Real.dist_eq]
        exact hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hnear : |μ ^ (r : ℝ) - μ ^ t| <
          spinNorm P x (spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) /
          (2 * (spinNorm P x (ψ.1 x) + 1)) := by
        simpa [Real.dist_eq] using hδ₁ hlt_δ1
      have hψnn := spinNorm_nonneg P x (ψ.1 x)
      calc |μ ^ (r : ℝ) - μ ^ t| * spinNorm P x (ψ.1 x)
          ≤ |μ ^ (r : ℝ) - μ ^ t| * (spinNorm P x (ψ.1 x) + 1) := by
            nlinarith [abs_nonneg (μ ^ (r : ℝ) - μ ^ t)]
        _ < (spinNorm P x (spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) /
              (2 * (spinNorm P x (ψ.1 x) + 1))) * (spinNorm P x (ψ.1 x) + 1) :=
            mul_lt_mul_of_pos_right hnear (by linarith)
        _ = spinNorm P x (spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x) / 2 := by
            have hdn : spinNorm P x (ψ.1 x) + 1 ≠ 0 := by linarith
            field_simp [hdn]
    have htri := (congrArg (spinNorm P x) hdiff_eq).le.trans (spinNorm_add_le P x _ _)
    linarith
  have hsq : ⟪spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x,
      spinHeatOp C t ψ.1 x - (μ ^ t) • ψ.1 x⟫_ℝ = 0 := by
    rw [← spinNorm_sq, hfn_zero]; norm_num
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsq)

theorem spinHeatOpH_eigen_rpow {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {μ : ℝ} (hμ : 0 < μ) {u : SpinL2Subspace C}
    (hu : spinHeatOpH C one_pos u = μ • u) {t : ℝ} (ht : 0 < t) :
    spinHeatOpH C ht u = (μ ^ t) • u := by
  have hψ_sub : smoothSpinorToSubspace C (eigenSpinor C μ u) = u :=
    smoothSpinorToSubspace_eigenSpinor C hμ.ne' hu
  rw [← hψ_sub, spinHeatOpH_smoothSpinorToSubspace, ← smoothSpinorToSubspace_smul]
  congr 1; apply Subtype.ext
  exact spinHeatOp_eigenSpinor C hμ hu ht

/-- Every eigenvector `u` of `spinHeatOpH C one_pos` with eigenvalue `μ > 0` has smooth
representative `ψ := eigenSpinor C μ u` satisfying `D² ψ = (-Real.log μ) • ψ`. -/
theorem spinLaplacianFun_eigenSpinor {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {μ : ℝ} (hμ : 0 < μ) {u : SpinL2Subspace C}
    (hu : spinHeatOpH C one_pos u = μ • u) :
    spinLaplacianFun P S (eigenSpinor C μ u).1 = (-Real.log μ) • (eigenSpinor C μ u).1 := by
  let ψ := eigenSpinor C μ u
  funext x
  have hd1 := hasDerivAt_spinHeatOpApprox C (N := 2 * (k + 1) + 3) (le_refl _) one_pos
    (ψ.2.of_le (by simp)) x
  have h1_val : spinHeatOpApprox C (2 * (k + 1) + 3) 1 ψ.1 = μ • ψ.1 := by
    funext y
    rw [← spinHeatOp_def C 1 ψ.1 y, spinHeatOp_eigenSpinor C hμ hu one_pos, Real.rpow_one]
  have hsm : spinLaplacianFun P S (μ • ψ.1) x = μ • spinLaplacianFun P S ψ.1 x :=
    spinLaplacianFun_smul P S (ψ.2.of_le (by simp)) μ x
  rw [h1_val, hsm] at hd1
  have hev : (fun s : ℝ ↦ spinHeatOpApprox C (2 * (k + 1) + 3) s ψ.1 x) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ Real.exp (Real.log μ * s) • ψ.1 x := by
    filter_upwards [Ioi_mem_nhds one_pos] with s hs
    rw [← spinHeatOp_def C s ψ.1 x, spinHeatOp_eigenSpinor C hμ hu hs]
    change (μ ^ s) • ψ.1 x = Real.exp (Real.log μ * s) • ψ.1 x
    rw [Real.rpow_def_of_pos hμ]
  have hd2_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (Real.log μ * s))
      (Real.exp (Real.log μ * 1) * (Real.log μ * 1)) 1 :=
    ((hasDerivAt_id (1 : ℝ)).const_mul (Real.log μ)).exp
  have hd2 : HasDerivAt (fun s : ℝ ↦ spinHeatOpApprox C (2 * (k + 1) + 3) s ψ.1 x)
      ((μ * Real.log μ) • ψ.1 x) 1 := by
    have hsm := hd2_exp.smul_const (ψ.1 x)
    rw [mul_one, Real.exp_log hμ] at hsm
    exact hsm.congr_of_eventuallyEq hev
  have heq := hd1.unique hd2
  have hscaled : (μ⁻¹ : ℝ) • (-(μ • spinLaplacianFun P S ψ.1 x)) =
      (μ⁻¹ : ℝ) • ((μ * Real.log μ) • ψ.1 x) := congrArg (fun w ↦ (μ⁻¹ : ℝ) • w) heq
  rw [smul_neg, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ hμ.ne', one_mul] at hscaled
  have hneg : spinLaplacianFun P S ψ.1 x = (-Real.log μ) • ψ.1 x := by
    have h1 := congrArg Neg.neg hscaled
    simpa [neg_smul] using h1
  exact hneg

theorem eigenval_le_one_of_ne_zero_spin {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {μ : ℝ} {u : SpinL2Subspace C} (hu_ne : u ≠ 0)
    (hu : spinHeatOpH C one_pos u = μ • u) : μ ≤ 1 := by
  have hμ : 0 < μ := eigenval_pos_of_ne_zero_spin C hu_ne hu
  let ψ := eigenSpinor C μ u
  have hlap := spinLaplacianFun_eigenSpinor C hμ hu
  have hnn := integral_spinInner_spinLaplacianFun_self_nonneg P S ψ.2
  rw [hlap] at hnn
  have heq_int : ∫ x, ⟪((-Real.log μ) • ψ.1) x, ψ.1 x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M =
      (-Real.log μ) * ‖u‖ ^ 2 := by
    have hpt : ∀ x : M, ⟪((-Real.log μ) • ψ.1) x, ψ.1 x⟫_ℝ =
        (-Real.log μ) * ⟪ψ.1 x, ψ.1 x⟫_ℝ := fun x ↦ by
      rw [Pi.smul_apply, real_inner_smul_left]
    simp_rw [hpt, integral_const_mul]
    rw [← inner_smoothSpinorToSubspace C ψ ψ, smoothSpinorToSubspace_eigenSpinor C hμ.ne' hu,
      real_inner_self_eq_norm_sq]
  rw [heq_int] at hnn
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hlog_nonpos : Real.log μ ≤ 0 := by nlinarith
  have hexp : Real.exp (Real.log μ) ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog_nonpos
  simpa [Real.exp_log hμ] using hexp

/-- **Spectral converse**: if a smooth spinor section `σ` satisfies `D² σ = lam • σ`, then
`spinHeatOp C t σ.1 = Real.exp (-t * lam) • σ.1` for all `t > 0`. -/
theorem spinHeatOp_of_spinLaplacianFun_eq_smul {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {lam : ℝ} {σ : SmoothSpinor P} (hσ : spinLaplacianFun P S σ.1 = lam • σ.1)
    {t : ℝ} (ht : 0 < t) :
    spinHeatOp C t σ.1 = Real.exp (-t * lam) • σ.1 := by
  let w : ℝ → Π x : M, SpinSpace P x :=
    fun s ↦ spinHeatOp C s σ.1 - Real.exp (-s * lam) • σ.1
  have hsm : ∀ {s : ℝ}, 0 < s → IsSmoothSpinor P 2 (w s) := fun {s} hs ↦ by
    have h1 : IsSmoothSpinor P 2 (spinHeatOp C s σ.1) :=
      (isSmoothSpinor_spinHeatOp C hs (σ.2.of_le (by simp))).of_le (by simp)
    have h2 : IsSmoothSpinor P 2 (Real.exp (-s * lam) • σ.1) :=
      ((Real.exp (-s * lam) • σ).2).of_le (by simp)
    exact isSmoothSpinor_sub h1 h2
  have hlap_w : ∀ {s : ℝ}, 0 < s →
      spinLaplacianFun P S (w s) =
        spinLaplacianFun P S (spinHeatOp C s σ.1) - (Real.exp (-s * lam) * lam) • σ.1 :=
    fun {s} hs ↦ by
      have h1 : IsSmoothSpinor P ∞ (spinHeatOp C s σ.1) :=
        isSmoothSpinor_spinHeatOp C hs (σ.2.of_le (by simp))
      have h2 : IsSmoothSpinor P ∞ (-(Real.exp (-s * lam) • σ.1)) :=
        (-(Real.exp (-s * lam) • σ)).2
      have hadd := spinLaplacianFun_add P S h1 h2
      have hsub_eq : w s = spinHeatOp C s σ.1 + (-(Real.exp (-s * lam) • σ.1)) := by
        dsimp only [w]; abel
      funext x
      have hadd_x : spinLaplacianFun P S
          (spinHeatOp C s σ.1 + (-(Real.exp (-s * lam) • σ.1))) x =
          spinLaplacianFun P S (spinHeatOp C s σ.1) x +
            spinLaplacianFun P S (-(Real.exp (-s * lam) • σ.1)) x := hadd x
      have hsm_x : spinLaplacianFun P S (-(Real.exp (-s * lam) • σ.1)) x =
          (-Real.exp (-s * lam)) • spinLaplacianFun P S σ.1 x := by
        rw [← neg_smul]
        exact spinLaplacianFun_smul P S (σ.2.of_le (by simp)) (-Real.exp (-s * lam)) x
      rw [hsub_eq, hadd_x, hsm_x, hσ, Pi.smul_apply, smul_smul]
      simp only [Pi.sub_apply, Pi.smul_apply]
      module
  have hpde : ∀ {s : ℝ}, 0 < s → ∀ x : M,
      HasDerivAt (fun τ ↦ w τ x) (-spinLaplacianFun P S (w s) x) s := fun {s} hs x ↦ by
    have hd1 : HasDerivAt (fun τ ↦ spinHeatOp C τ σ.1 x)
        (-spinLaplacianFun P S (spinHeatOp C s σ.1) x) s := by
      have h := hasDerivAt_spinHeatOpApprox C (N := 2 * (k + 1) + 3) (le_refl _) hs
        (σ.2.of_le (by simp)) x
      have heq : (fun τ ↦ spinHeatOp C τ σ.1 x) =
          fun τ ↦ spinHeatOpApprox C (2 * (k + 1) + 3) τ σ.1 x :=
        funext fun τ ↦ spinHeatOp_def C τ σ.1 x
      have heq_s : spinHeatOpApprox C (2 * (k + 1) + 3) s σ.1 = spinHeatOp C s σ.1 :=
        funext fun y ↦ (spinHeatOp_def C s σ.1 y).symm
      rw [heq, ← heq_s]
      exact h
    have hd2_exp : HasDerivAt (fun τ ↦ Real.exp (-τ * lam))
        (Real.exp (-s * lam) * (-lam)) s := by
      have hlin : HasDerivAt (fun τ ↦ -τ * lam) (-1 * lam) s :=
        ((hasDerivAt_id s).neg).mul_const lam
      simpa [neg_one_mul] using hlin.exp
    have hd2 : HasDerivAt (fun τ ↦ Real.exp (-τ * lam) • σ.1 x)
        ((Real.exp (-s * lam) * (-lam)) • σ.1 x) s := hd2_exp.smul_const (σ.1 x)
    have hdiff := hd1.sub hd2
    have hrhs : -spinLaplacianFun P S (spinHeatOp C s σ.1) x -
        (Real.exp (-s * lam) * (-lam)) • σ.1 x = -spinLaplacianFun P S (w s) x := by
      rw [hlap_w hs]
      change -spinLaplacianFun P S (spinHeatOp C s σ.1) x -
          (Real.exp (-s * lam) * -lam) • σ.1 x =
        -(spinLaplacianFun P S (spinHeatOp C s σ.1) x - (Real.exp (-s * lam) * lam) • σ.1 x)
      rw [mul_neg, neg_smul]; abel
    rw [hrhs] at hdiff
    exact hdiff
  obtain ⟨Mσ, hMσ⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_spinNorm P (σ.2.of_le (by simp))).continuousOn
  have hMσ_bd : ∀ x : M, spinNorm P x (σ.1 x) ≤ max Mσ 0 := fun x ↦ by
    have h := hMσ x (Set.mem_univ x)
    rw [Real.norm_eq_abs, abs_of_nonneg (spinNorm_nonneg P x _)] at h
    exact h.trans (le_max_left _ _)
  let K : ℝ := max Mσ 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hbd : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc t₁ t₂, ∀ x : M,
        spinNorm P x (w s x) ≤ B ∧ spinNorm P x (spinLaplacianFun P S (w s) x) ≤ B :=
    fun {t₁ t₂} ht₁ ht₁₂ ↦ by
      obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc C
        (le_refl (2 * (k + 1) + 3)) ht₁ ht₁₂ (σ.2.of_le (by simp))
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
      have hw1 : spinNorm P x (w s x) ≤ B₁ + E₀ * K := by
        have heq : w s x = spinHeatOp C s σ.1 x + (-(Real.exp (-s * lam) • σ.1 x)) := by
          dsimp only [w]; change spinHeatOp C s σ.1 x - Real.exp (-s * lam) • σ.1 x = _; abel
        rw [heq]
        refine (spinNorm_add_le P x _ _).trans (add_le_add ?_ ?_)
        · rw [spinHeatOp_def]; exact hB1s.1
        · rw [spinNorm_eq_norm, norm_neg, ← spinNorm_eq_norm, spinNorm_smul,
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul hEs (hMσ_bd x) (spinNorm_nonneg P x _) hE₀_nn
      have hw2 : spinNorm P x (spinLaplacianFun P S (w s) x) ≤ B₁ + E₀ * |lam| * K := by
        have hsp := ht₁.trans_le hs.1
        rw [hlap_w hsp]
        have heq : (spinLaplacianFun P S (spinHeatOp C s σ.1) -
              (Real.exp (-s * lam) * lam) • σ.1) x =
            spinLaplacianFun P S (spinHeatOp C s σ.1) x +
              (-((Real.exp (-s * lam) * lam) • σ.1 x)) := by
          rw [Pi.sub_apply, sub_eq_add_neg]; rfl
        rw [heq]
        refine (spinNorm_add_le P x _ _).trans (add_le_add ?_ ?_)
        · rw [spinHeatOp_eq]; exact hB1s.2
        · rw [spinNorm_eq_norm, norm_neg, ← spinNorm_eq_norm, spinNorm_smul, abs_mul,
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hEs (abs_nonneg _))
            (hMσ_bd x) (spinNorm_nonneg P x _) (mul_nonneg hE₀_nn (abs_nonneg _))
      exact ⟨hw1.trans (by nlinarith [mul_nonneg hE₀_nn (abs_nonneg lam)]),
        hw2.trans (by nlinarith)⟩
  have hinit : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      spinNorm P x (w s x) < ε := fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_approx_id_spinHeatOpApprox C (N := 2 * (k + 1) + 3)
      (by omega) (by omega) (σ.2.of_le (by simp)) (half_pos hε)
    have hcont0 : ContinuousAt (fun s : ℝ ↦ Real.exp (-s * lam)) 0 :=
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont0
      (ε / (2 * (K + 1))) (div_pos hε (by linarith))
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s hs x ↦ ?_⟩
    have hs1 : s ∈ Set.Ioo 0 δ₁ := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hnear1 : spinNorm P x (spinHeatOp C s σ.1 x - σ.1 x) < ε / 2 := by
      rw [spinHeatOp_def]; exact hδ₁ s hs1 x
    have hs2 : dist s 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_le (min_le_right _ _)
    have hnear2 : |Real.exp (-s * lam) - 1| < ε / (2 * (K + 1)) := by
      simpa [Real.dist_eq] using hδ₂ hs2
    have hsplit : w s x =
        (spinHeatOp C s σ.1 x - σ.1 x) + (-(Real.exp (-s * lam) - 1) • σ.1 x) := by
      dsimp only [w]
      change spinHeatOp C s σ.1 x - Real.exp (-s * lam) • σ.1 x = _
      rw [neg_smul, sub_smul, one_smul]; abel
    rw [hsplit]
    refine (spinNorm_add_le P x _ _).trans_lt ?_
    have h2 : spinNorm P x (-(Real.exp (-s * lam) - 1) • σ.1 x) < ε / 2 := by
      rw [spinNorm_smul, abs_neg]
      calc |Real.exp (-s * lam) - 1| * spinNorm P x (σ.1 x)
          ≤ |Real.exp (-s * lam) - 1| * (K + 1) := by
            have hle := hMσ_bd x
            have ha := abs_nonneg (Real.exp (-s * lam) - 1)
            nlinarith
        _ < (ε / (2 * (K + 1))) * (K + 1) := mul_lt_mul_of_pos_right hnear2 (by linarith)
        _ = ε / 2 := by
            have hKp : K + 1 ≠ 0 := by linarith
            field_simp [hKp]
    linarith
  have hw0 : w t = 0 := eq_zero_of_spinHeat_solution hdim o P S hsm hpde hbd hinit ht
  exact sub_eq_zero.mp hw0

theorem spinHeatOpH_of_spinLaplacianFun_eq_smul {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {lam : ℝ} {σ : SmoothSpinor P} (hσ : spinLaplacianFun P S σ.1 = lam • σ.1)
    {t : ℝ} (ht : 0 < t) :
    spinHeatOpH C ht (smoothSpinorToSubspace C σ) =
      Real.exp (-t * lam) • smoothSpinorToSubspace C σ := by
  rw [spinHeatOpH_smoothSpinorToSubspace, ← smoothSpinorToSubspace_smul]
  congr 1; apply Subtype.ext
  exact spinHeatOp_of_spinLaplacianFun_eq_smul C hσ ht

/-! ### 2. Orthonormal eigenbasis, finiteness, countability, and eigenspace traces -/

/-- Existence of an orthonormal eigenbasis of `SpinL2Subspace C` for `spinHeatOpH C one_pos` with
all eigenvalues in `(0, 1]`. -/
theorem exists_spinHeatOpH_eigenbasis {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) :
    ∃ (s : Set (SpinL2Subspace C)) (b : HilbertBasis s ℝ (SpinL2Subspace C)) (μ : s → ℝ),
      (∀ i : s, 0 < μ i) ∧ (∀ i : s, μ i ≤ 1) ∧
      ∀ i : s, spinHeatOpH C one_pos (b i) = μ i • b i := by
  obtain ⟨s, b, μ, hb_eq, _, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (isCompactOperator_spinHeatOpH C one_pos)
      (isSymmetric_spinHeatOpH C one_pos)
      (ker_spinHeatOpH_eq_bot C one_pos)
  have hact : ∀ i : s, spinHeatOpH C one_pos (b i) = μ i • b i := fun i ↦ by
    have h1 := Module.End.mem_eigenspace_iff.mp (hev i).1
    have hbi : b i = (i : SpinL2Subspace C) := congrFun hb_eq i
    rw [hbi]
    exact h1
  have hne : ∀ i : s, b i ≠ 0 := fun i ↦ by
    rw [congrFun hb_eq i]
    exact (hev i).2
  refine ⟨s, b, μ, fun i ↦ eigenval_pos_of_ne_zero_spin C (hne i) (hact i),
    fun i ↦ eigenval_le_one_of_ne_zero_spin C (hne i) (hact i), hact⟩

theorem summable_eigenval_sq_spin {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    {C : SpinFrameCover hdim o P S} {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {μ : ι → ℝ}
    (hb : ∀ i : ι, spinHeatOpH C one_pos (b i) = μ i • b i) :
    Summable fun i : ι ↦ (μ i) ^ 2 := by
  have h := summable_norm_sq_spinHeatOpH C b one_pos
  have heq : (fun i : ι ↦ ‖spinHeatOpH C one_pos (b i)‖ ^ 2) = fun i : ι ↦ (μ i) ^ 2 := by
    funext i
    rw [hb i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
  rwa [heq] at h

theorem finite_eigenval_fiber_spin {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    {C : SpinFrameCover hdim o P S} {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {μ : ι → ℝ}
    (hb : ∀ i : ι, spinHeatOpH C one_pos (b i) = μ i • b i) {ν : ℝ} (hν : ν ≠ 0) :
    Set.Finite {i : ι | μ i = ν} := by
  have hs := (summable_eigenval_sq_spin b hb).tendsto_cofinite_zero
  have hev : ∀ᶠ i in Filter.cofinite, (μ i) ^ 2 < ν ^ 2 :=
    hs.eventually (Iio_mem_nhds (sq_pos_of_ne_zero hν))
  have hfin : {i : ι | ¬ (μ i) ^ 2 < ν ^ 2}.Finite := Filter.eventually_cofinite.mp hev
  exact hfin.subset fun i (hi : μ i = ν) ↦ by simp [hi]

theorem countable_eigenbasis_spin {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    {C : SpinFrameCover hdim o P S} {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {μ : ι → ℝ}
    (hμ_pos : ∀ i : ι, 0 < μ i)
    (hb : ∀ i : ι, spinHeatOpH C one_pos (b i) = μ i • b i) :
    Countable ι := by
  have hsupp : Function.support (fun i : ι ↦ (μ i) ^ 2) = Set.univ := by
    ext i
    simp [Function.mem_support, (hμ_pos i).ne']
  have hc := (summable_eigenval_sq_spin b hb).countable_support
  rw [hsupp, Set.countable_univ_iff] at hc
  exact hc

private theorem trace_involution_eq_sub_finrank_spin {W ι : Type*}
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
  have hmemF : ∀ i : ι, i ∈ F ↔ μ i = ν := fun i ↦ by simp [F, Set.Finite.mem_toFinset]
  let v : F → V := fun i ↦
    ⟨b i.1, Module.End.mem_eigenspace_iff.mpr (by
      change T (b i.1) = ν • b i.1
      rw [hb i.1, (hmemF i.1).mp i.2])⟩
  have hon : Orthonormal ℝ v := ⟨fun i ↦ b.orthonormal.1 i.1, fun i j hij ↦
    b.orthonormal.2 (fun h ↦ hij (Subtype.ext h))⟩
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
    have hsum_val : u.1 = ∑ j ∈ F, ⟪b j, u.1⟫_ℝ • b j :=
      hrepr.unique (hasSum_sum_of_ne_finset_zero hzero)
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
    rw [Module.End.mem_eigenspace_iff, map_smul, map_sub, hSsq, neg_one_smul, ← smul_neg, neg_sub]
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
        have hp : S p.1.1 = p.1.1 := by simpa using Module.End.mem_eigenspace_iff.mp p.1.2
        have hm : S p.2.1 = -p.2.1 := by simpa using Module.End.mem_eigenspace_iff.mp p.2.2
        apply Prod.ext <;> apply Subtype.ext <;> simp only [map_add, hp, hm] <;> module }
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
  have htr2 : S.trace ℝ V = (Module.finrank ℝ Vp : ℝ) - (Module.finrank ℝ Vm : ℝ) := by
    rw [← LinearMap.trace_conj' S eqv, hconj, LinearMap.trace_prodMap', map_neg,
      LinearMap.trace_id, LinearMap.trace_id]
    ring
  rw [← htr1, htr2]

private def spinEigenspaceEquivOfMaps {W A : Type*}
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
      rw [Module.End.mem_eigenspace_iff]; apply Subtype.ext; exact hfJ a⟩
  invFun u :=
    g u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2)
      (by
        have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp u.2)
        rw [SetLike.val_smul] at h
        exact h)
  map_add' a b := by apply Subtype.ext; apply Subtype.ext; exact map_add f a b
  map_smul' c a := by apply Subtype.ext; apply Subtype.ext; exact map_smul f c a
  left_inv a := hleft a
  right_inv u := by apply Subtype.ext; apply Subtype.ext; exact hright u.1.1 _ _

private theorem trace_involution_eq_sub_finrank_of_maps_spin {W ι A B : Type*}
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
  rw [trace_involution_eq_sub_finrank_spin b T J hTsym hb hfin hmaps hJsq]
  have eA := spinEigenspaceEquivOfMaps T.toLinearMap J.toLinearMap ν 1 hmaps
    fA gA hfAT hfAJ hleftA hrightA
  have eB := spinEigenspaceEquivOfMaps T.toLinearMap J.toLinearMap ν (-1) hmaps
    fB gB hfBT hfBJ hleftB hrightB
  rw [eA.finrank_eq, eB.finrank_eq]

private theorem trace_involution_eq_zero_spin {W ι : Type*}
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
          rw [Module.End.mem_eigenspace_iff]; apply Subtype.ext
          have huJ : J u.1.1 = (1 : ℝ) • u.1.1 := by
            have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp u.2)
            rw [SetLike.val_smul] at h; exact h
          exact hKanti u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2) 1 huJ⟩
      invFun := fun u ↦
        ⟨⟨K u.1.1, Module.End.mem_eigenspace_iff.mpr
            (hKT u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2))⟩, by
          rw [Module.End.mem_eigenspace_iff]; apply Subtype.ext
          have huJ : J u.1.1 = (-1 : ℝ) • u.1.1 := by
            have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp u.2)
            rw [SetLike.val_smul] at h; exact h
          have h := hKanti u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2) (-1) huJ
          rwa [neg_neg] at h⟩
      map_add' := fun u v ↦ by apply Subtype.ext; apply Subtype.ext; exact map_add K u.1.1 v.1.1
      map_smul' := fun c u ↦ by apply Subtype.ext; apply Subtype.ext; exact map_smul K c u.1.1
      left_inv := fun u ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact hKinv u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2)
      right_inv := fun u ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact hKinv u.1.1 (Module.End.mem_eigenspace_iff.mp u.1.2) }
  rw [trace_involution_eq_sub_finrank_spin b T J hTsym hb hfin hmaps hJsq, eqv.finrank_eq, sub_self]

/-! ### 3. Harmonic Dirac kernel at `ν = 1` and McKean–Singer cancellation for `0 < ν < 1` -/

private theorem spinGradingH_comm_spinHeatOpH_eigen {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {ν : ℝ}
    (u : SpinL2Subspace C) (hu : spinHeatOpH C one_pos u = ν • u) :
    spinHeatOpH C one_pos (spinGradingH C u) = ν • spinGradingH C u := by
  have hcomm : spinGradingH C (spinHeatOpH C one_pos u) =
      spinHeatOpH C one_pos (spinGradingH C u) := by
    have h := congrArg (fun L : SpinL2Subspace C →L[ℝ] SpinL2Subspace C ↦ L u)
      (spinGradingH_comp_spinHeatOpH C one_pos)
    simpa only [ContinuousLinearMap.comp_apply] using h
  rw [← hcomm, hu, map_smul]

private theorem spinDiracFun_add {P : SpinHermitianPair hD} (S : SpinCliffordConnection hD P)
    {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P ∞ σ₁) (h₂ : IsSmoothSpinor P ∞ σ₂) :
    spinDiracFun P S (σ₁ + σ₂) = spinDiracFun P S σ₁ + spinDiracFun P S σ₂ := by
  rw [isSmoothSpinor_iff_prod] at h₁ h₂
  funext x
  let ψ₁ : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ := ⟨fun y ↦ (σ₁ y).1, h₁.1⟩
  let φ₁ : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ := ⟨fun y ↦ (σ₁ y).2, h₁.2⟩
  let ψ₂ : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ := ⟨fun y ↦ (σ₂ y).1, h₂.1⟩
  let φ₂ : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ := ⟨fun y ↦ (σ₂ y).2, h₂.2⟩
  have hpos := congrArg (fun f : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ ↦ f x)
    ((geomDiracPos P S).1.map_add ψ₁ ψ₂)
  have hneg := congrArg (fun f : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ ↦ f x)
    ((geomDiracNeg P S).1.map_add φ₁ φ₂)
  simp only [geomDiracPos_apply, geomDiracNeg_apply] at hpos hneg
  have h1' := spinDiracFun_apply_prod P S (σ₁ + σ₂) x
  have h2' := spinDiracFun_apply_prod P S σ₁ x
  have h3' := spinDiracFun_apply_prod P S σ₂ x
  exact h1'.trans ((Prod.ext hneg hpos).trans (congrArg₂ (· + ·) h2' h3').symm)

private theorem spinDiracFun_smul {P : SpinHermitianPair hD} (S : SpinCliffordConnection hD P)
    (c : ℝ) {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P ∞ σ) :
    spinDiracFun P S (c • σ) = c • spinDiracFun P S σ := by
  rw [isSmoothSpinor_iff_prod] at hσ
  funext x
  let ψ : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ := ⟨fun y ↦ (σ y).1, hσ.1⟩
  let φ : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ := ⟨fun y ↦ (σ y).2, hσ.2⟩
  have hpos := congrArg (fun f : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ ↦ f x)
    ((geomDiracPos P S).1.map_smul c ψ)
  have hneg := congrArg (fun f : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ ↦ f x)
    ((geomDiracNeg P S).1.map_smul c φ)
  simp only [geomDiracPos_apply, geomDiracNeg_apply] at hpos hneg
  have h1' := spinDiracFun_apply_prod P S (c • σ) x
  have h2' := spinDiracFun_apply_prod P S σ x
  exact h1'.trans ((Prod.ext hneg hpos).trans (congrArg (c • ·) h2').symm)

private def smoothSpinorDirac {P : SpinHermitianPair hD} (S : SpinCliffordConnection hD P) :
    SmoothSpinor P →ₗ[ℝ] SmoothSpinor P where
  toFun σ := ⟨spinDiracFun P S σ.1, isSmoothSpinor_spinDiracFun P S σ.2⟩
  map_add' σ₁ σ₂ := Subtype.ext (spinDiracFun_add S σ₁.2 σ₂.2)
  map_smul' c σ := Subtype.ext (spinDiracFun_smul S c σ.2)

private theorem spinGrading_smoothSpinorDirac {P : SpinHermitianPair hD}
    (S : SpinCliffordConnection hD P) (σ : SmoothSpinor P) :
    SmoothSpinor.grading P (smoothSpinorDirac S σ) =
      -(smoothSpinorDirac S (SmoothSpinor.grading P σ)) := by
  apply Subtype.ext; funext x
  exact spinGrading_spinDiracFun P S σ.2 x

private theorem smoothSpinorDirac_comp_self {P : SpinHermitianPair hD}
    (S : SpinCliffordConnection hD P) (σ : SmoothSpinor P) :
    (smoothSpinorDirac S (smoothSpinorDirac S σ)).1 = spinLaplacianFun P S σ.1 :=
  rfl

private theorem spinLaplacianFun_spinDiracFun {P : SpinHermitianPair hD}
    (S : SpinCliffordConnection hD P) (σ : Π x : M, SpinSpace P x) :
    spinLaplacianFun P S (spinDiracFun P S σ) = spinDiracFun P S (spinLaplacianFun P S σ) :=
  rfl

private def smoothPosToSpinor {P : SpinHermitianPair hD} (ψ : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯) :
    SmoothSpinor P :=
  ⟨fun x ↦ (ψ x, 0), (isSmoothSpinor_iff_prod (P := P) (n := ∞)
    (σ := fun x ↦ ((ψ x, 0) : SpinSpace P x))).mpr
    ⟨ψ.contMDiff, (0 : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯).contMDiff⟩⟩

private def smoothNegToSpinor {P : SpinHermitianPair hD} (φ : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯) :
    SmoothSpinor P :=
  ⟨fun x ↦ (0, φ x), (isSmoothSpinor_iff_prod (P := P) (n := ∞)
    (σ := fun x ↦ ((0, φ x) : SpinSpace P x))).mpr
    ⟨(0 : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯).contMDiff, φ.contMDiff⟩⟩

private theorem eigenSpinor_one_dirac_zero {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {u : SpinL2Subspace C} (hu : spinHeatOpH C one_pos u = (1 : ℝ) • u) :
    spinDiracFun P S (eigenSpinor C 1 u).1 = 0 := by
  let σ := eigenSpinor C 1 u
  have hlap : spinLaplacianFun P S σ.1 = 0 := by
    have h1 := spinLaplacianFun_eigenSpinor C one_pos hu
    simpa using h1
  have hnorm : ∫ x, ⟪spinDiracFun P S σ.1 x, spinDiracFun P S σ.1 x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M =
      0 := by
    rw [← integral_spinInner_spinLaplacianFun_eq_dirichlet P S σ.2 σ.2, hlap]
    simp
  exact eq_zero_of_integral_spinInner_self_eq_zero P
    ((isSmoothSpinor_spinDiracFun P S σ.2).of_le (by simp)) hnorm

private theorem eigenSpinor_one_pos_zero {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {u : SpinL2Subspace C} (hu : spinHeatOpH C one_pos u = (1 : ℝ) • u)
    (hJ : spinGradingH C u = (1 : ℝ) • u) :
    ∀ x : M, ((eigenSpinor C 1 u).1 x).2 = 0 := by
  have hgr : SmoothSpinor.grading P (eigenSpinor C 1 u) = eigenSpinor C 1 u := by
    apply smoothSpinorToSubspace_injective C
    rw [← spinGradingH_smoothSpinorToSubspace,
      smoothSpinorToSubspace_eigenSpinor C one_ne_zero hu, hJ, one_smul]
  intro x
  have h2 := congrArg (fun τ : SmoothSpinor P ↦ (τ.1 x).2) hgr
  have h_gr_snd : ((SmoothSpinor.grading P (eigenSpinor C 1 u)).1 x).2 =
      -((eigenSpinor C 1 u).1 x).2 :=
    congrArg Prod.snd
      (spinGrading_apply P x ((eigenSpinor C 1 u).1 x).1 ((eigenSpinor C 1 u).1 x).2)
  rw [h_gr_snd] at h2
  have hsum : (2 : ℝ) • ((eigenSpinor C 1 u).1 x).2 = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h2.symm
  simpa using congrArg ((1 / 2 : ℝ) • ·) hsum

private theorem eigenSpinor_one_neg_zero {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {u : SpinL2Subspace C} (hu : spinHeatOpH C one_pos u = (1 : ℝ) • u)
    (hJ : spinGradingH C u = (-1 : ℝ) • u) :
    ∀ x : M, ((eigenSpinor C 1 u).1 x).1 = 0 := by
  have hgr : SmoothSpinor.grading P (eigenSpinor C 1 u) = -eigenSpinor C 1 u := by
    apply smoothSpinorToSubspace_injective C
    rw [← spinGradingH_smoothSpinorToSubspace,
      smoothSpinorToSubspace_eigenSpinor C one_ne_zero hu]
    rw [← neg_one_smul ℝ (eigenSpinor C 1 u), smoothSpinorToSubspace_smul,
      smoothSpinorToSubspace_eigenSpinor C one_ne_zero hu]
    exact hJ
  intro x
  have h1 := congrArg (fun τ : SmoothSpinor P ↦ (τ.1 x).1) hgr
  have h_gr_fst : ((SmoothSpinor.grading P (eigenSpinor C 1 u)).1 x).1 =
      ((eigenSpinor C 1 u).1 x).1 := by
    change (spinGrading P x (((eigenSpinor C 1 u).1 x).1, ((eigenSpinor C 1 u).1 x).2)).1 = _
    rw [spinGrading_apply]
  rw [h_gr_fst, SmoothSpinor.coe_neg, Pi.neg_apply] at h1
  change ((eigenSpinor C 1 u).1 x).1 = -((eigenSpinor C 1 u).1 x).1 at h1
  have hsum : (2 : ℝ) • ((eigenSpinor C 1 u).1 x).1 = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h1
  simpa using congrArg ((1 / 2 : ℝ) • ·) hsum

private def kerDiracPosMap {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) :
    LinearMap.ker (geomDiracPosCLinear P S) →ₗ[ℝ] SpinL2Subspace C where
  toFun ψ := smoothSpinorToSubspace C (smoothPosToSpinor ψ.1)
  map_add' ψ₁ ψ₂ := by
    rw [← smoothSpinorToSubspace_add]
    congr 1; apply Subtype.ext; ext x : 1
    exact Prod.ext rfl (add_zero (0 : Sneg x)).symm
  map_smul' c ψ := by
    rw [RingHom.id_apply, ← smoothSpinorToSubspace_smul]
    congr 1; apply Subtype.ext; ext x : 1
    exact Prod.ext rfl (smul_zero c : c • (0 : Sneg x) = 0).symm

private def kerDiracNegMap {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) :
    LinearMap.ker (geomDiracNegCLinear P S) →ₗ[ℝ] SpinL2Subspace C where
  toFun φ := smoothSpinorToSubspace C (smoothNegToSpinor φ.1)
  map_add' φ₁ φ₂ := by
    rw [← smoothSpinorToSubspace_add]
    congr 1; apply Subtype.ext; ext x : 1
    exact Prod.ext (add_zero (0 : Spos x)).symm rfl
  map_smul' c φ := by
    rw [RingHom.id_apply, ← smoothSpinorToSubspace_smul]
    congr 1; apply Subtype.ext; ext x : 1
    exact Prod.ext (smul_zero c : c • (0 : Spos x) = 0).symm rfl

private def eigPosToKer {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (u : SpinL2Subspace C)
    (hu : spinHeatOpH C one_pos u = (1 : ℝ) • u) (_ : spinGradingH C u = (1 : ℝ) • u) :
    LinearMap.ker (geomDiracPosCLinear P S) :=
  ⟨⟨fun x ↦ ((eigenSpinor C 1 u).1 x).1,
      ((isSmoothSpinor_iff_prod (P := P)).mp (eigenSpinor C 1 u).2).1⟩, by
    rw [LinearMap.mem_ker]; ext x
    change geomDiracPosFun P S (fun y ↦ ((eigenSpinor C 1 u).1 y).1) x = 0
    have h0 := congrArg Prod.snd (congrFun (eigenSpinor_one_dirac_zero C hu) x)
    rw [spinDiracFun_apply_prod] at h0
    exact h0⟩

private def eigNegToKer {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (u : SpinL2Subspace C)
    (hu : spinHeatOpH C one_pos u = (1 : ℝ) • u) (_ : spinGradingH C u = (-1 : ℝ) • u) :
    LinearMap.ker (geomDiracNegCLinear P S) :=
  ⟨⟨fun x ↦ ((eigenSpinor C 1 u).1 x).2,
      ((isSmoothSpinor_iff_prod (P := P)).mp (eigenSpinor C 1 u).2).2⟩, by
    rw [LinearMap.mem_ker]; ext x
    change geomDiracNegFun P S (fun y ↦ ((eigenSpinor C 1 u).1 y).2) x = 0
    have h0 := congrArg Prod.fst (congrFun (eigenSpinor_one_dirac_zero C hu) x)
    rw [spinDiracFun_apply_prod] at h0
    exact h0⟩

private theorem kerDiracPosMap_heat {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (a : LinearMap.ker (geomDiracPosCLinear P S)) :
    spinHeatOpH C one_pos (kerDiracPosMap C a) = (1 : ℝ) • kerDiracPosMap C a := by
  have hker : geomDiracPosFun P S a.1 = 0 := funext fun x ↦
    congrArg (fun f : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ ↦ f x) (LinearMap.mem_ker.mp a.2)
  have hzeroNeg : geomDiracNegFun P S (0 : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯) = 0 := funext fun x ↦
    congrArg (fun f : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ ↦ f x) (geomDiracNeg P S).1.map_zero
  have hzeroPos : geomDiracPosFun P S (0 : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯) = 0 := funext fun x ↦
    congrArg (fun f : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ ↦ f x) (geomDiracPos P S).1.map_zero
  have hlap : spinLaplacianFun P S (smoothPosToSpinor a.1).1 =
      (0 : ℝ) • (smoothPosToSpinor a.1).1 := by
    funext x
    refine (spinLaplacianFun_apply_prod P S (smoothPosToSpinor a.1).1 x).trans ?_
    refine (Prod.ext ?_ ?_).trans (zero_smul ℝ ((smoothPosToSpinor a.1).1 x)).symm
    · change geomDiracNegFun P S (fun y ↦ geomDiracPosFun P S a.1 y) x = 0
      rw [hker]
      exact congrFun hzeroNeg x
    · change geomDiracPosFun P S
        (fun y ↦ geomDiracNegFun P S (0 : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯) y) x = 0
      rw [hzeroNeg]
      exact congrFun hzeroPos x
  change spinHeatOpH C one_pos (smoothSpinorToSubspace C (smoothPosToSpinor a.1)) =
    (1 : ℝ) • smoothSpinorToSubspace C (smoothPosToSpinor a.1)
  have hres :
      spinHeatOpH C one_pos (smoothSpinorToSubspace C (smoothPosToSpinor a.1)) =
        Real.exp (-(1 : ℝ) * 0) • smoothSpinorToSubspace C (smoothPosToSpinor a.1) :=
    spinHeatOpH_of_spinLaplacianFun_eq_smul C hlap one_pos
  rw [mul_zero, Real.exp_zero] at hres
  exact hres

private theorem kerDiracNegMap_heat {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (b_el : LinearMap.ker (geomDiracNegCLinear P S)) :
    spinHeatOpH C one_pos (kerDiracNegMap C b_el) = (1 : ℝ) • kerDiracNegMap C b_el := by
  have hker : geomDiracNegFun P S b_el.1 = 0 := funext fun y ↦
    congrArg (fun f : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ ↦ f y) (LinearMap.mem_ker.mp b_el.2)
  have hzeroPos : geomDiracPosFun P S (0 : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯) = 0 := funext fun y ↦
    congrArg (fun f : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ ↦ f y) (geomDiracPos P S).1.map_zero
  have hzeroNeg : geomDiracNegFun P S (0 : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯) = 0 := funext fun y ↦
    congrArg (fun f : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ ↦ f y) (geomDiracNeg P S).1.map_zero
  have hlap : spinLaplacianFun P S (smoothNegToSpinor b_el.1).1 =
      (0 : ℝ) • (smoothNegToSpinor b_el.1).1 := by
    funext y
    refine (spinLaplacianFun_apply_prod P S (smoothNegToSpinor b_el.1).1 y).trans ?_
    refine (Prod.ext ?_ ?_).trans (zero_smul ℝ ((smoothNegToSpinor b_el.1).1 y)).symm
    · change geomDiracNegFun P S
        (fun z ↦ geomDiracPosFun P S (0 : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯) z) y = 0
      rw [hzeroPos]
      exact congrFun hzeroNeg y
    · change geomDiracPosFun P S (fun z ↦ geomDiracNegFun P S b_el.1 z) y = 0
      rw [hker]
      exact congrFun hzeroPos y
  change spinHeatOpH C one_pos (smoothSpinorToSubspace C (smoothNegToSpinor b_el.1)) =
    (1 : ℝ) • smoothSpinorToSubspace C (smoothNegToSpinor b_el.1)
  have hres :
      spinHeatOpH C one_pos (smoothSpinorToSubspace C (smoothNegToSpinor b_el.1)) =
        Real.exp (-(1 : ℝ) * 0) • smoothSpinorToSubspace C (smoothNegToSpinor b_el.1) :=
    spinHeatOpH_of_spinLaplacianFun_eq_smul C hlap one_pos
  rw [mul_zero, Real.exp_zero] at hres
  exact hres

private theorem kerDiracPosMap_grading {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (a : LinearMap.ker (geomDiracPosCLinear P S)) :
    spinGradingH C (kerDiracPosMap C a) = (1 : ℝ) • kerDiracPosMap C a := by
  change spinGradingH C (smoothSpinorToSubspace C (smoothPosToSpinor a.1)) =
    (1 : ℝ) • smoothSpinorToSubspace C (smoothPosToSpinor a.1)
  refine (spinGradingH_smoothSpinorToSubspace C (smoothPosToSpinor a.1)).trans ?_
  refine (congrArg (smoothSpinorToSubspace C) ?_).trans
    (one_smul ℝ (smoothSpinorToSubspace C (smoothPosToSpinor a.1))).symm
  apply Subtype.ext; funext x
  change spinGrading P x (a.1 x, 0) = (a.1 x, 0)
  rw [spinGrading_apply, neg_zero]

private theorem kerDiracNegMap_grading {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (x : LinearMap.ker (geomDiracNegCLinear P S)) :
    spinGradingH C (kerDiracNegMap C x) = (-1 : ℝ) • kerDiracNegMap C x := by
  change spinGradingH C (smoothSpinorToSubspace C (smoothNegToSpinor x.1)) =
    (-1 : ℝ) • smoothSpinorToSubspace C (smoothNegToSpinor x.1)
  refine (spinGradingH_smoothSpinorToSubspace C (smoothNegToSpinor x.1)).trans ?_
  refine (congrArg (smoothSpinorToSubspace C) ?_).trans
    (smoothSpinorToSubspace_smul C (-1 : ℝ) (smoothNegToSpinor x.1))
  apply Subtype.ext; funext y
  change spinGrading P y (0, x.1 y) = (-1 : ℝ) • ((0, x.1 y) : SpinSpace P y)
  rw [spinGrading_apply]
  exact Prod.ext (smul_zero (-1 : ℝ)).symm (neg_one_smul ℝ (x.1 y)).symm

private theorem kerDiracPosMap_left_inv {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (a : LinearMap.ker (geomDiracPosCLinear P S)) :
    eigPosToKer C (kerDiracPosMap C a) (kerDiracPosMap_heat C a)
      (kerDiracPosMap_grading C a) = a := by
  apply Subtype.ext; ext x : 1
  have h1 := congrFun (congrArg Subtype.val
    (smoothSpinorToSubspace_injective C
      (smoothSpinorToSubspace_eigenSpinor C one_ne_zero (kerDiracPosMap_heat C a)))) x
  exact congrArg Prod.fst h1

private theorem kerDiracPosMap_right_inv {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (u : SpinL2Subspace C) (hu : spinHeatOpH C one_pos u = (1 : ℝ) • u)
    (hJ : spinGradingH C u = (1 : ℝ) • u) :
    kerDiracPosMap C (eigPosToKer C u hu hJ) = u := by
  change smoothSpinorToSubspace C _ = u
  have heq : smoothPosToSpinor (eigPosToKer C u hu hJ).1 = eigenSpinor C 1 u := by
    apply Subtype.ext; funext x
    exact Prod.ext rfl (eigenSpinor_one_pos_zero C hu hJ x).symm
  rw [heq, smoothSpinorToSubspace_eigenSpinor C one_ne_zero hu]

private theorem kerDiracNegMap_left_inv {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (x : LinearMap.ker (geomDiracNegCLinear P S)) :
    eigNegToKer C (kerDiracNegMap C x) (kerDiracNegMap_heat C x)
      (kerDiracNegMap_grading C x) = x := by
  apply Subtype.ext; ext y : 1
  have h1 := congrFun (congrArg Subtype.val
    (smoothSpinorToSubspace_injective C
      (smoothSpinorToSubspace_eigenSpinor C one_ne_zero (kerDiracNegMap_heat C x)))) y
  exact congrArg Prod.snd h1

private theorem kerDiracNegMap_right_inv {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (u : SpinL2Subspace C) (hu : spinHeatOpH C one_pos u = (1 : ℝ) • u)
    (hJ : spinGradingH C u = (-1 : ℝ) • u) :
    kerDiracNegMap C (eigNegToKer C u hu hJ) = u := by
  change smoothSpinorToSubspace C _ = u
  have heq : smoothNegToSpinor (eigNegToKer C u hu hJ).1 = eigenSpinor C 1 u := by
    apply Subtype.ext; funext x
    exact Prod.ext (eigenSpinor_one_neg_zero C hu hJ x).symm rfl
  rw [heq, smoothSpinorToSubspace_eigenSpinor C one_ne_zero hu]

private theorem finrank_real_eq_two_mul_complex (V : Type*)
    [AddCommGroup V] [Module ℂ V] :
    Module.finrank ℝ V = 2 * Module.finrank ℂ V := by
  have h := Module.finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex] at h
  exact h.symm

/-- On the eigenvalue-`1` fiber (`D² = 0`), the real fiber trace of `spinGradingH C` equals
twice the complex index of `(geomDiracPosCLinear P S, geomDiracNegCLinear P S)`. -/
theorem sum_fiber_one_inner_spinGradingH {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} {C : SpinFrameCover hdim o P S} {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {μ : ι → ℝ}
    (hb : ∀ i : ι, spinHeatOpH C one_pos (b i) = μ i • b i) :
    ∑ i ∈ (finite_eigenval_fiber_spin b hb one_ne_zero).toFinset,
        ⟪spinGradingH C (b i), b i⟫_ℝ =
      2 * ((Module.finrank ℂ (LinearMap.ker (geomDiracPosCLinear P S)) : ℝ) -
        (Module.finrank ℂ (LinearMap.ker (geomDiracNegCLinear P S)) : ℝ)) := by
  have hreal_fin :
      ∑ i ∈ (finite_eigenval_fiber_spin b hb one_ne_zero).toFinset,
          ⟪spinGradingH C (b i), b i⟫_ℝ =
        (Module.finrank ℝ (LinearMap.ker (geomDiracPosCLinear P S)) : ℝ) -
          (Module.finrank ℝ (LinearMap.ker (geomDiracNegCLinear P S)) : ℝ) :=
    trace_involution_eq_sub_finrank_of_maps_spin b (spinHeatOpH C one_pos)
      (spinGradingH C) (isSymmetric_spinHeatOpH C one_pos) hb
      (finite_eigenval_fiber_spin b hb one_ne_zero)
      (fun u hu ↦ spinGradingH_comm_spinHeatOpH_eigen C u hu)
      (spinGradingH_apply_spinGradingH C)
      (kerDiracPosMap C) (eigPosToKer C) (kerDiracPosMap_heat C) (kerDiracPosMap_grading C)
      (kerDiracPosMap_left_inv C) (kerDiracPosMap_right_inv C)
      (kerDiracNegMap C) (eigNegToKer C) (kerDiracNegMap_heat C) (kerDiracNegMap_grading C)
      (kerDiracNegMap_left_inv C) (kerDiracNegMap_right_inv C)
  rw [hreal_fin, finrank_real_eq_two_mul_complex (LinearMap.ker (geomDiracPosCLinear P S)),
    finrank_real_eq_two_mul_complex (LinearMap.ker (geomDiracNegCLinear P S))]
  push_cast
  ring

private theorem smul_cancel_sqrt_spin {W : Type*} [AddCommGroup W] [Module ℝ W]
    {lam : ℝ} (hlam : 0 < lam) (x : W) :
    (Real.sqrt lam)⁻¹ • ((Real.sqrt lam)⁻¹ • (lam • x)) = x := by
  have hsq : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [smul_smul, ← mul_inv, Real.mul_self_sqrt hlam.le, inv_smul_smul₀ hlam.ne']

private def diracOpInvMap {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (ν : ℝ) :
    SpinL2Subspace C →ₗ[ℝ] SpinL2Subspace C where
  toFun u := (Real.sqrt (-Real.log ν))⁻¹ •
    smoothSpinorToSubspace C (smoothSpinorDirac S (eigenSpinor C ν u))
  map_add' u v := by
    rw [eigenSpinor_add, map_add, smoothSpinorToSubspace_add, smul_add]
  map_smul' r u := by
    rw [eigenSpinor_smul, map_smul, smoothSpinorToSubspace_smul, smul_comm]; rfl

private theorem diracOpInvMap_apply {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (ν : ℝ) (u : SpinL2Subspace C) :
    diracOpInvMap C ν u = (Real.sqrt (-Real.log ν))⁻¹ •
      smoothSpinorToSubspace C (smoothSpinorDirac S (eigenSpinor C ν u)) :=
  rfl

private theorem diracOp_eigen {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {ν : ℝ} (hν0 : 0 < ν) {u : SpinL2Subspace C}
    (hu : spinHeatOpH C one_pos u = ν • u) :
    spinHeatOpH C one_pos (diracOpInvMap C ν u) = ν • diracOpInvMap C ν u := by
  let lam : ℝ := -Real.log ν
  have hlap : spinLaplacianFun P S (eigenSpinor C ν u).1 = lam • (eigenSpinor C ν u).1 :=
    spinLaplacianFun_eigenSpinor C hν0 hu
  have hDlap : spinLaplacianFun P S (smoothSpinorDirac S (eigenSpinor C ν u)).1 =
      lam • (smoothSpinorDirac S (eigenSpinor C ν u)).1 := by
    change spinLaplacianFun P S (spinDiracFun P S (eigenSpinor C ν u).1) =
      lam • spinDiracFun P S (eigenSpinor C ν u).1
    rw [spinLaplacianFun_spinDiracFun, hlap,
      spinDiracFun_smul S lam (eigenSpinor C ν u).2]
  have hact := spinHeatOpH_of_spinLaplacianFun_eq_smul C hDlap one_pos
  have hexp : Real.exp (-(1 : ℝ) * lam) = ν := by
    dsimp only [lam]; rw [neg_one_mul, neg_neg, Real.exp_log hν0]
  rw [hexp] at hact
  rw [diracOpInvMap_apply, map_smul, hact, smul_comm]

private theorem diracOp_inv {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {u : SpinL2Subspace C} (hu : spinHeatOpH C one_pos u = ν • u) :
    diracOpInvMap C ν (diracOpInvMap C ν u) = u := by
  let lam : ℝ := -Real.log ν
  have hlam_pos : 0 < lam := by
    have := Real.log_neg hν0 hν1
    dsimp only [lam]; linarith
  have hm := diracOp_eigen C hν0 hu
  have hDeig : eigenSpinor C ν (diracOpInvMap C ν u) =
      (Real.sqrt lam)⁻¹ • smoothSpinorDirac S (eigenSpinor C ν u) := by
    apply smoothSpinorToSubspace_injective C
    rw [smoothSpinorToSubspace_eigenSpinor C hν0.ne' hm, smoothSpinorToSubspace_smul]
    rfl
  rw [diracOpInvMap_apply, hDeig, map_smul, smoothSpinorToSubspace_smul]
  have hlap : spinLaplacianFun P S (eigenSpinor C ν u).1 = lam • (eigenSpinor C ν u).1 :=
    spinLaplacianFun_eigenSpinor C hν0 hu
  have hval : smoothSpinorToSubspace C
      (smoothSpinorDirac S (smoothSpinorDirac S (eigenSpinor C ν u))) =
      smoothSpinorToSubspace C (lam • eigenSpinor C ν u) :=
    congrArg (smoothSpinorToSubspace C)
      (Subtype.ext ((smoothSpinorDirac_comp_self S _).trans hlap))
  rw [hval, smoothSpinorToSubspace_smul, smoothSpinorToSubspace_eigenSpinor C hν0.ne' hu]
  exact smul_cancel_sqrt_spin hlam_pos u

private theorem diracOp_anticomm_grading {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {ν : ℝ} (hν0 : 0 < ν) {u : SpinL2Subspace C} (hu : spinHeatOpH C one_pos u = ν • u)
    (sgn : ℝ) (hsgn : spinGradingH C u = sgn • u) :
    spinGradingH C (diracOpInvMap C ν u) = (-sgn) • diracOpInvMap C ν u := by
  have hψ_gr : SmoothSpinor.grading P (eigenSpinor C ν u) = sgn • eigenSpinor C ν u := by
    apply smoothSpinorToSubspace_injective C
    rw [← spinGradingH_smoothSpinorToSubspace, smoothSpinorToSubspace_smul,
      smoothSpinorToSubspace_eigenSpinor C hν0.ne' hu, hsgn]
  have hmc : SmoothSpinor.grading P (smoothSpinorDirac S (eigenSpinor C ν u)) =
      (-sgn) • smoothSpinorDirac S (eigenSpinor C ν u) := by
    rw [spinGrading_smoothSpinorDirac, hψ_gr, map_smul, ← neg_smul]
  rw [diracOpInvMap_apply, map_smul, spinGradingH_smoothSpinorToSubspace, hmc,
    smoothSpinorToSubspace_smul, smul_comm]

/-- **McKean–Singer cancellation**: for every eigenvalue `ν ∈ (0, 1)`, the real trace of
`spinGradingH C` on the `ν`-eigenspace vanishes because `(Real.sqrt (-Real.log ν))⁻¹ • D`
exchanges the `+1` and `-1` chirality eigenspaces isomorphically. -/
theorem sum_fiber_lt_one_inner_spinGradingH {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} {C : SpinFrameCover hdim o P S} {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {μ : ι → ℝ}
    (hb : ∀ i : ι, spinHeatOpH C one_pos (b i) = μ i • b i)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∑ i ∈ (finite_eigenval_fiber_spin b hb hν0.ne').toFinset,
        ⟪spinGradingH C (b i), b i⟫_ℝ = 0 :=
  trace_involution_eq_zero_spin b (spinHeatOpH C one_pos) (spinGradingH C)
    (isSymmetric_spinHeatOpH C one_pos) hb (finite_eigenval_fiber_spin b hb hν0.ne')
    (fun u hu ↦ spinGradingH_comm_spinHeatOpH_eigen C u hu)
    (spinGradingH_apply_spinGradingH C) (diracOpInvMap C ν)
    (fun _ hu ↦ diracOp_eigen C hν0 hu)
    (fun _ hu ↦ diracOp_inv C hν0 hν1 hu)
    (fun _ hu sgn hsgn ↦ diracOp_anticomm_grading C hν0 hu sgn hsgn)

end SpinSpectralTheory

end IndexTheory
