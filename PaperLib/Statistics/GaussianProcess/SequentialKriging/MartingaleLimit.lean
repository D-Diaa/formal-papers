/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import PaperLib.Statistics.GaussianProcess.SequentialKriging.SequentialUpdate

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Statistics.GaussianProcess.SequentialKriging.Convergence
import PaperLib.Statistics.GaussianProcess.SequentialKriging.PathIntegrability

/-!
# Sequential Kriging Martingale Limits and Unconditional Covariance Convergence

This module establishes asymptotic convergence theorems for sequential Gaussian process
conditioning (kriging) along adaptive observation sequences. All results are proved unconditionally
under standard Lean axioms and live in `namespace PaperLib.ProbabilityTheory`.

1. **Unconditional sequential covariance and standard-deviation limits**:
   defines the pointwise limiting covariance `gpSeqLimitCov` and standard deviation `gpSeqLimitStd`
   along any deterministic component schedule and adaptive observation sites, proves deterministic
   pointwise convergence via a finite-versus-infinite hit dichotomy, establishes kernel
   preservation, nonnegativity, symmetry, and prior-variance dominance, and deduces joint
   continuity and uniform convergence on compacta from continuous prior kernels.
2. **Banach-space Lévy upward convergence of the sequential conditional mean**:
   defines the limiting sequential conditional mean `gpSeqLimitMean` and bundled adaptive
   observation filtration `seqObsFiltrationObj`, deduces unconditional Gaussianity of component
   processes from trivial initial conditioning `m₀ = ⊥`, and proves almost-sure uniform convergence
   on compacta and global almost-sure continuity with locally uniform convergence on weakly locally
   compact σ-compact spaces.

## Main definitions

* `PaperLib.ProbabilityTheory.gpSeqLimitCov`: pointwise limit of the sequential conditional
  covariance kernel along the observation horizon.
* `PaperLib.ProbabilityTheory.gpSeqLimitStd`: limiting sequential conditional standard deviation
  `√(gpSeqLimitCov K₀ obsIdx obsSite k ω s s)`.
* `PaperLib.ProbabilityTheory.gpSeqLimitMean`: pointwise limit of the sequential conditional mean
  along the observation horizon.
* `PaperLib.ProbabilityTheory.seqObsFiltrationObj`: bundled `Filtration ℕ mΩ` for the adaptive
  observation σ-algebras `seqObsFiltration m₀ obsVal`.

## Main results

* `PaperLib.ProbabilityTheory.tendsto_seqCondCov`,
  `PaperLib.ProbabilityTheory.tendsto_seqCondStd`: deterministic pointwise convergence of
  sequential conditional covariances and standard deviations.
* `PaperLib.ProbabilityTheory.isCovarianceKernel_gpSeqLimitCov`,
  `PaperLib.ProbabilityTheory.gpSeqLimitCov_nonneg`,
  `PaperLib.ProbabilityTheory.gpSeqLimitCov_le_prior`,
  `PaperLib.ProbabilityTheory.gpSeqLimitCov_symm`,
  `PaperLib.ProbabilityTheory.gpSeqLimitStd_nonneg`,
  `PaperLib.ProbabilityTheory.gpSeqLimitStd_sq`: covariance-kernel preservation and bounds for the
  limiting sequential covariance and standard deviation.
* `PaperLib.ProbabilityTheory.continuous_gpSeqLimitCov`,
  `PaperLib.ProbabilityTheory.continuous_gpSeqLimitStd`,
  `PaperLib.ProbabilityTheory.tendstoUniformlyOn_seqCondCov_of_isCompact`,
  `PaperLib.ProbabilityTheory.tendstoUniformlyOn_seqCondStd_of_isCompact`: continuity of the limits
  and unconditional uniform convergence on compacta.
* `PaperLib.ProbabilityTheory.IsCondIndepGaussianFamily.isGaussianProcess_of_bot`: unconditional
  Gaussianity of each component process under trivial initial conditioning `m₀ = ⊥`.
* `PaperLib.ProbabilityTheory.tendstoUniformlyOn_seqCondMean_of_isCompact`,
  `PaperLib.ProbabilityTheory.ae_continuous_and_tendstoUniformlyOn_seqCondMean`,
  `PaperLib.ProbabilityTheory.ae_continuous_and_tendstoUniformlyOn_seqCondMean_of_bot`:
  almost-sure compact-uniform and global locally uniform martingale convergence of the sequential
  conditional mean to a continuous limit path.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1.
* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007,
  doi:10.1007/978-0-387-48116-6.
* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999,
  ISBN 0-387-98629-4.

## Tags

Gaussian process, sequential kriging, martingale convergence, Lévy upward theorem, covariance kernel
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Unconditional sequential covariance and standard-deviation limits -/

section SequentialCovLimit

/-- Limiting sequential conditional covariance
`gpSeqLimitCov K₀ obsIdx obsSite k ω s t = lim_{n → ∞} seqCondCov K₀ obsIdx obsSite n k ω s t`. -/
noncomputable def gpSeqLimitCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K₀ : ∀ k : α, T k → T k → ℝ) (obsIdx : ℕ → α)
    (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (k : α) (ω : Ω) (s t : T k) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n ↦ seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω s t)

/-- Unfolding equation for `PaperLib.ProbabilityTheory.gpSeqLimitCov`. -/
theorem gpSeqLimitCov_def {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K₀ : ∀ k : α, T k → T k → ℝ) (obsIdx : ℕ → α)
    (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (k : α) (ω : Ω) (s t : T k) :
    gpSeqLimitCov K₀ obsIdx obsSite k ω s t =
      Filter.limUnder Filter.atTop
        (fun n ↦ seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω s t) := by rfl

/-- Limiting sequential conditional standard deviation `√(gpSeqLimitCov K₀ obsIdx obsSite k ω s s)`.
-/
noncomputable def gpSeqLimitStd {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K₀ : ∀ k : α, T k → T k → ℝ) (obsIdx : ℕ → α)
    (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (k : α) (ω : Ω) (s : T k) : ℝ :=
  √(gpSeqLimitCov K₀ obsIdx obsSite k ω s s)

/-- Unfolding equation for `PaperLib.ProbabilityTheory.gpSeqLimitStd`. -/
theorem gpSeqLimitStd_def {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K₀ : ∀ k : α, T k → T k → ℝ) (obsIdx : ℕ → α)
    (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (k : α) (ω : Ω) (s : T k) :
    gpSeqLimitStd K₀ obsIdx obsSite k ω s = √(gpSeqLimitCov K₀ obsIdx obsSite k ω s s) := by rfl

private def seqCount {α : Type*} [DecidableEq α] (obsIdx : ℕ → α) (k : α) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if obsIdx n = k then seqCount obsIdx k n + 1 else seqCount obsIdx k n

private lemma seqCount_zero {α : Type*} [DecidableEq α] (obsIdx : ℕ → α) (k : α) :
    seqCount obsIdx k 0 = 0 := rfl

private lemma seqCount_succ_of_eq {α : Type*} [DecidableEq α] (obsIdx : ℕ → α) (k : α) (n : ℕ)
    (hk : obsIdx n = k) : seqCount obsIdx k (n + 1) = seqCount obsIdx k n + 1 := by
  simp [seqCount, hk]

private lemma seqCount_succ_of_ne {α : Type*} [DecidableEq α] (obsIdx : ℕ → α) (k : α) (n : ℕ)
    (hk : obsIdx n ≠ k) : seqCount obsIdx k (n + 1) = seqCount obsIdx k n := by
  simp [seqCount, hk]

private lemma seqCount_mono {α : Type*} [DecidableEq α] (obsIdx : ℕ → α) (k : α) :
    Monotone (seqCount obsIdx k) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [seqCount]
  split_ifs <;> omega

private lemma krigingStepCov_of_eq {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K : ∀ k : α, Ω → T k → T k → ℝ) {k₀ k : α} (hk : k₀ = k) (Z : Ω → T k₀)
    (ω : Ω) (s t : T k) :
    krigingStepCov K k₀ Z k ω s t =
      krigingUpdateCov (K k ω) (hk ▸ Z ω) s t := by
  subst hk
  exact krigingStepCov_self K _ Z ω s t

private lemma cast_site_eq' {α Ω : Type*} {T : α → Type*}
    (obsIdx : ℕ → α) (obsSite : ∀ i : ℕ, Ω → T (obsIdx i))
    {k : α} {a b : ℕ} (ha : obsIdx a = k) (hb : obsIdx b = k) (hab : a = b) (ω : Ω) :
    (ha ▸ obsSite a ω : T k) = (hb ▸ obsSite b ω : T k) := by
  subst hab
  rfl

private lemma gpKrigingCov_finCast' {T : Type*} {m₁ m₂ : ℕ} (h : m₁ = m₂) (K : T → T → ℝ)
    (z : ℕ → T) (s t : T) :
    gpKrigingCov K (fun i : Fin m₁ ↦ z i.1) s t =
      gpKrigingCov K (fun i : Fin m₂ ↦ z i.1) s t := by
  subst h
  rfl

private lemma seqCondCov_eq_of_forall_ne {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K₀ : ∀ k : α, Ω → T k → T k → ℝ) (obsIdx : ℕ → α)
    (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (k : α) (ω : Ω) {N₀ : ℕ}
    (hne : ∀ n ≥ N₀, obsIdx n ≠ k) {n : ℕ} (hn : N₀ ≤ n) :
    seqCondCov K₀ obsIdx obsSite n k ω = seqCondCov K₀ obsIdx obsSite N₀ k ω := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => rfl
  | succ d ih =>
    have hge : N₀ ≤ N₀ + d := Nat.le_add_right N₀ d
    have hk : k ≠ obsIdx (N₀ + d) := Ne.symm (hne (N₀ + d) hge)
    ext s t
    rw [← Nat.add_assoc, seqCondCov_succ, krigingStepCov_of_ne _ hk, ih hge]

private lemma seqCondCov_dichotomy {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} (hK₀ : ∀ k, IsCovarianceKernel (K₀ k))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (k : α) (ω : Ω) :
    (∃ N₀ : ℕ, ∀ n ≥ N₀,
      seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω =
        seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite N₀ k ω) ∨
    (∃ (cnt : ℕ → ℕ) (z : ℕ → T k), Tendsto cnt atTop atTop ∧
      ∀ n : ℕ, seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω =
        gpKrigingCov (K₀ k) (fun i : Fin (cnt n) ↦ z i.1)) := by
  by_cases hinf : ∀ M : ℕ, ∃ n : ℕ, M ≤ seqCount obsIdx k n
  · -- Step 1: Infinite-hit branch — reindex observations on component `k` as a single sequence `z`.
    right
    classical
    have hex (m : ℕ) : ∃ n : ℕ, m + 1 ≤ seqCount obsIdx k (n + 1) := by
      obtain ⟨N, hN⟩ := hinf (m + 1)
      cases N with
      | zero => rw [seqCount_zero] at hN; omega
      | succ n => exact ⟨n, hN⟩
    let τ (m : ℕ) : ℕ := Nat.find (hex m)
    have hτ_ge (m : ℕ) : m + 1 ≤ seqCount obsIdx k (τ m + 1) := Nat.find_spec (hex m)
    have hτ_le (m : ℕ) : seqCount obsIdx k (τ m) ≤ m := by
      by_cases hτ0 : τ m = 0
      · rw [hτ0, seqCount_zero]
        omega
      · have hpos : 0 < τ m := Nat.pos_of_ne_zero hτ0
        have hlt : ¬ (m + 1 ≤ seqCount obsIdx k ((τ m - 1) + 1)) :=
          Nat.find_min (hex m) (Nat.sub_lt hpos zero_lt_one)
        have heq : (τ m - 1) + 1 = τ m := Nat.sub_add_cancel hpos
        rw [heq] at hlt
        omega
    have hτ_idx (m : ℕ) : obsIdx (τ m) = k := by
      by_contra hne
      have heq : seqCount obsIdx k (τ m + 1) = seqCount obsIdx k (τ m) :=
        seqCount_succ_of_ne obsIdx k (τ m) hne
      have h1 := hτ_ge m
      have h2 := hτ_le m
      omega
    let z (m : ℕ) : T k := hτ_idx m ▸ obsSite (τ m) ω
    have hseq (n : ℕ) : seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω =
        gpKrigingCov (K₀ k) (fun i : Fin (seqCount obsIdx k n) ↦ z i.1) := by
      induction n with
      | zero =>
        have hempty : IsEmpty (Fin (seqCount obsIdx k 0)) := by rw [seqCount_zero]; infer_instance
        ext s t
        rw [seqCondCov_zero, gpKrigingCov_isEmpty]
      | succ n ih =>
        by_cases hk : obsIdx n = k
        · have hc : seqCount obsIdx k (n + 1) = seqCount obsIdx k n + 1 :=
            seqCount_succ_of_eq obsIdx k n hk
          have hfind : τ (seqCount obsIdx k n) = n := by
            refine (Nat.find_eq_iff (hex (seqCount obsIdx k n))).mpr ⟨?_, ?_⟩
            · rw [hc]
            · intro j hj
              have hmono : seqCount obsIdx k (j + 1) ≤ seqCount obsIdx k n :=
                seqCount_mono obsIdx k hj
              omega
          have hsite_eq : (hk ▸ obsSite n ω : T k) = z (seqCount obsIdx k n) :=
            cast_site_eq' obsIdx obsSite hk (hτ_idx _) hfind.symm ω
          have hsnoc : Fin.snoc (α := fun _ ↦ T k)
              (fun i : Fin (seqCount obsIdx k n) ↦ z i.1) (hk ▸ obsSite n ω) =
              fun i : Fin (seqCount obsIdx k n + 1) ↦ z i.1 := by
            ext i
            induction hi : i using Fin.lastCases with
            | last => simp [hsite_eq]
            | cast q => simp
          ext s t
          rw [seqCondCov_succ, krigingStepCov_of_eq _ hk, ih,
            krigingUpdateCov_gpKrigingCov (hK₀ k), hsnoc, gpKrigingCov_finCast' hc.symm]
        · have hc : seqCount obsIdx k (n + 1) = seqCount obsIdx k n :=
            seqCount_succ_of_ne obsIdx k n hk
          ext s t
          rw [seqCondCov_succ, krigingStepCov_of_ne _ (Ne.symm hk), ih,
            gpKrigingCov_finCast' hc.symm]
    have htend : Tendsto (seqCount obsIdx k) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N, hN⟩ := hinf M
      exact ⟨N, fun n hn ↦ hN.trans (seqCount_mono obsIdx k hn)⟩
    exact ⟨seqCount obsIdx k, z, htend, hseq⟩
  · -- Step 2: Finite-hit branch — component `k` is eventually never observed again.
    left
    have hfin : ∃ N₀ : ℕ, ∀ n ≥ N₀, obsIdx n ≠ k := by
      by_contra! hne
      apply hinf
      intro M
      induction M with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ M ih =>
        obtain ⟨n₀, hn₀⟩ := ih
        obtain ⟨n, hn_ge, hn_eq⟩ := hne n₀
        refine ⟨n + 1, ?_⟩
        have hmono : seqCount obsIdx k n₀ ≤ seqCount obsIdx k n := seqCount_mono obsIdx k hn_ge
        rw [seqCount_succ_of_eq obsIdx k n hn_eq]
        omega
    obtain ⟨N₀, hN₀⟩ := hfin
    exact ⟨N₀, fun n hn ↦
      seqCondCov_eq_of_forall_ne (fun j _ ↦ K₀ j) obsIdx obsSite k ω hN₀ hn⟩

private lemma tendsto_seqCondCov_of_eventually_eq {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} {obsIdx : ℕ → α} {obsSite : ∀ n : ℕ, Ω → T (obsIdx n)}
    {k : α} {ω : Ω} {N₀ : ℕ}
    (hconst : ∀ n ≥ N₀,
      seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω =
        seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite N₀ k ω)
    (s t : T k) :
    Tendsto (fun n ↦ seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω s t) atTop
      (𝓝 (seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite N₀ k ω s t)) := by
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  dsimp only
  rw [hconst n hn]

private lemma tendsto_seqCondCov_of_gpKrigingCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} (hK₀ : ∀ k, IsCovarianceKernel (K₀ k))
    {obsIdx : ℕ → α} {obsSite : ∀ n : ℕ, Ω → T (obsIdx n)} {k : α} {ω : Ω}
    {cnt : ℕ → ℕ} {z : ℕ → T k} (htend : Tendsto cnt atTop atTop)
    (hseq : ∀ n : ℕ, seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω =
      gpKrigingCov (K₀ k) (fun i : Fin (cnt n) ↦ z i.1))
    (s t : T k) :
    Tendsto (fun n ↦ seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω s t) atTop
      (𝓝 (gpLimitCov (K₀ k) z s t)) := by
  have hcomp := (tendsto_gpKrigingCov (hK₀ k) z s t).comp htend
  exact hcomp.congr fun n ↦ by
    simpa [Function.comp_def] using (congrFun (congrFun (hseq n) s) t).symm

/-- **Pointwise convergence of sequential kriging conditional covariance**: for any family of prior
covariance kernels `K₀`, deterministic component schedule `obsIdx`, and adaptive observation sites
`obsSite`, `seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω s t` converges to
`gpSeqLimitCov ... k ω s t` as `n → ∞`. -/
theorem tendsto_seqCondCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} (hK₀ : ∀ k, IsCovarianceKernel (K₀ k))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n))
    (k : α) (ω : Ω) (s t : T k) :
    Tendsto (fun n ↦ seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω s t) atTop
      (𝓝 (gpSeqLimitCov K₀ obsIdx obsSite k ω s t)) := by
  have hconv : ∃ L : ℝ,
      Tendsto (fun n ↦ seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω s t) atTop (𝓝 L) := by
    rcases seqCondCov_dichotomy hK₀ obsIdx obsSite k ω with
      ⟨N₀, hconst⟩ | ⟨cnt, z, htend, hseq⟩
    · exact ⟨_, tendsto_seqCondCov_of_eventually_eq hconst s t⟩
    · exact ⟨_, tendsto_seqCondCov_of_gpKrigingCov hK₀ htend hseq s t⟩
  rw [gpSeqLimitCov_def]
  exact tendsto_nhds_limUnder hconv

private lemma gpSeqLimitCov_eq_of_eventually_eq {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} (hK₀ : ∀ k, IsCovarianceKernel (K₀ k))
    {obsIdx : ℕ → α} {obsSite : ∀ n : ℕ, Ω → T (obsIdx n)} {k : α} {ω : Ω} {N₀ : ℕ}
    (hconst : ∀ n ≥ N₀,
      seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω =
        seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite N₀ k ω) :
    gpSeqLimitCov K₀ obsIdx obsSite k ω =
      seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite N₀ k ω := by
  ext s t
  exact tendsto_nhds_unique (tendsto_seqCondCov hK₀ obsIdx obsSite k ω s t)
    (tendsto_seqCondCov_of_eventually_eq hconst s t)

private lemma gpSeqLimitCov_eq_gpLimitCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} (hK₀ : ∀ k, IsCovarianceKernel (K₀ k))
    {obsIdx : ℕ → α} {obsSite : ∀ n : ℕ, Ω → T (obsIdx n)} {k : α} {ω : Ω}
    {cnt : ℕ → ℕ} {z : ℕ → T k} (htend : Tendsto cnt atTop atTop)
    (hseq : ∀ n : ℕ, seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω =
      gpKrigingCov (K₀ k) (fun i : Fin (cnt n) ↦ z i.1)) :
    gpSeqLimitCov K₀ obsIdx obsSite k ω = gpLimitCov (K₀ k) z := by
  ext s t
  exact tendsto_nhds_unique (tendsto_seqCondCov hK₀ obsIdx obsSite k ω s t)
    (tendsto_seqCondCov_of_gpKrigingCov hK₀ htend hseq s t)

/-- **Pointwise convergence of sequential kriging conditional standard deviation**:
`√(seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω s s)` converges to
`gpSeqLimitStd K₀ obsIdx obsSite k ω s` as `n → ∞`. -/
theorem tendsto_seqCondStd {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} (hK₀ : ∀ k, IsCovarianceKernel (K₀ k))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n))
    (k : α) (ω : Ω) (s : T k) :
    Tendsto (fun n ↦ √(seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω s s)) atTop
      (𝓝 (gpSeqLimitStd K₀ obsIdx obsSite k ω s)) :=
  (tendsto_seqCondCov hK₀ obsIdx obsSite k ω s s).sqrt

/-- `gpSeqLimitCov K₀ obsIdx obsSite k ω s s` is nonnegative. -/
theorem gpSeqLimitCov_nonneg {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} (hK₀ : ∀ k, IsCovarianceKernel (K₀ k))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n))
    (k : α) (ω : Ω) (s : T k) :
    0 ≤ gpSeqLimitCov K₀ obsIdx obsSite k ω s s := by
  refine ge_of_tendsto (tendsto_seqCondCov hK₀ obsIdx obsSite k ω s s)
    (Eventually.of_forall fun n ↦ ?_)
  exact (isCovarianceKernel_seqCondCov (fun j _ ↦ hK₀ j) obsIdx obsSite n k ω).diag_nonneg s

/-- `gpSeqLimitStd K₀ obsIdx obsSite k ω s` is nonnegative. -/
theorem gpSeqLimitStd_nonneg {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (K₀ : ∀ k : α, T k → T k → ℝ) (obsIdx : ℕ → α)
    (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (k : α) (ω : Ω) (s : T k) :
    0 ≤ gpSeqLimitStd K₀ obsIdx obsSite k ω s :=
  Real.sqrt_nonneg _

/-- Squaring `gpSeqLimitStd` recovers `gpSeqLimitCov K₀ obsIdx obsSite k ω s s`. -/
theorem gpSeqLimitStd_sq {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} (hK₀ : ∀ k, IsCovarianceKernel (K₀ k))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n))
    (k : α) (ω : Ω) (s : T k) :
    gpSeqLimitStd K₀ obsIdx obsSite k ω s ^ 2 = gpSeqLimitCov K₀ obsIdx obsSite k ω s s :=
  Real.sq_sqrt (gpSeqLimitCov_nonneg hK₀ obsIdx obsSite k ω s)

/-- Limiting sequential conditional variance never exceeds the prior variance:
`gpSeqLimitCov K₀ obsIdx obsSite k ω s s ≤ K₀ k s s`. -/
theorem gpSeqLimitCov_le_prior {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} (hK₀ : ∀ k, IsCovarianceKernel (K₀ k))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n))
    (k : α) (ω : Ω) (s : T k) :
    gpSeqLimitCov K₀ obsIdx obsSite k ω s s ≤ K₀ k s s := by
  refine le_of_tendsto (tendsto_seqCondCov hK₀ obsIdx obsSite k ω s s)
    (Eventually.of_forall fun n ↦ ?_)
  rw [seqCondCov_eq_gpKrigingCov hK₀ obsIdx obsSite n k ω]
  exact gpKrigingCov_le_prior (hK₀ k) _ s

/-- `gpSeqLimitCov K₀ obsIdx obsSite k ω` is symmetric. -/
theorem gpSeqLimitCov_symm {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} (hK₀ : ∀ k, IsCovarianceKernel (K₀ k))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n))
    (k : α) (ω : Ω) (s t : T k) :
    gpSeqLimitCov K₀ obsIdx obsSite k ω s t = gpSeqLimitCov K₀ obsIdx obsSite k ω t s :=
  tendsto_nhds_unique (tendsto_seqCondCov hK₀ obsIdx obsSite k ω s t)
    ((tendsto_seqCondCov hK₀ obsIdx obsSite k ω t s).congr fun n ↦
      (isCovarianceKernel_seqCondCov (fun j _ ↦ hK₀ j) obsIdx obsSite n k ω).symm t s)

/-- `gpSeqLimitCov K₀ obsIdx obsSite k ω` is a covariance kernel on `T k`. -/
theorem isCovarianceKernel_gpSeqLimitCov {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    {K₀ : ∀ k : α, T k → T k → ℝ} (hK₀ : ∀ k, IsCovarianceKernel (K₀ k))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (k : α) (ω : Ω) :
    IsCovarianceKernel (gpSeqLimitCov K₀ obsIdx obsSite k ω) := by
  rcases seqCondCov_dichotomy hK₀ obsIdx obsSite k ω with
    ⟨N₀, hconst⟩ | ⟨cnt, z, htend, hseq⟩
  · rw [gpSeqLimitCov_eq_of_eventually_eq hK₀ hconst]
    exact isCovarianceKernel_seqCondCov (fun j _ ↦ hK₀ j) obsIdx obsSite N₀ k ω
  · rw [gpSeqLimitCov_eq_gpLimitCov hK₀ htend hseq]
    exact isCovarianceKernel_gpLimitCov (hK₀ k) z

/-- Joint continuity of `gpSeqLimitCov K₀ obsIdx obsSite k ω` when `K₀ k` is jointly continuous. -/
theorem continuous_gpSeqLimitCov {α Ω : Type*} [DecidableEq α] {T : α → Type*} (k : α)
    [TopologicalSpace (T k)] {K₀ : ∀ k : α, T k → T k → ℝ}
    (hK₀ : ∀ j, IsCovarianceKernel (K₀ j))
    (hK₀_cont : Continuous (Function.uncurry (K₀ k)))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (ω : Ω) :
    Continuous (Function.uncurry (gpSeqLimitCov K₀ obsIdx obsSite k ω)) := by
  rcases seqCondCov_dichotomy hK₀ obsIdx obsSite k ω with
    ⟨N₀, hconst⟩ | ⟨cnt, z, htend, hseq⟩
  · rw [gpSeqLimitCov_eq_of_eventually_eq hK₀ hconst,
      seqCondCov_eq_gpKrigingCov hK₀ obsIdx obsSite N₀ k ω]
    exact continuous_gpKrigingCov hK₀_cont _
  · rw [gpSeqLimitCov_eq_gpLimitCov hK₀ htend hseq]
    exact continuous_gpLimitCov (hK₀ k) hK₀_cont z

/-- Continuity of `gpSeqLimitStd K₀ obsIdx obsSite k ω` when `K₀ k` is jointly continuous. -/
theorem continuous_gpSeqLimitStd {α Ω : Type*} [DecidableEq α] {T : α → Type*} (k : α)
    [TopologicalSpace (T k)] {K₀ : ∀ k : α, T k → T k → ℝ}
    (hK₀ : ∀ j, IsCovarianceKernel (K₀ j))
    (hK₀_cont : Continuous (Function.uncurry (K₀ k)))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (ω : Ω) :
    Continuous (gpSeqLimitStd K₀ obsIdx obsSite k ω) :=
  ((continuous_gpSeqLimitCov k hK₀ hK₀_cont obsIdx obsSite ω).comp
    (continuous_id.prodMk continuous_id)).sqrt

/-- **Unconditional uniform convergence of `seqCondCov` on compacta**: for any continuous prior
covariance kernel family `K₀`, deterministic component schedule `obsIdx`, adaptive observation
sites `obsSite`, and compact set `C : Set (T k)`,
`(s, t) ↦ seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω s t` converges uniformly on `C ×ˢ C` to
`gpSeqLimitCov K₀ obsIdx obsSite k ω s t` for every `ω : Ω`. -/
theorem tendstoUniformlyOn_seqCondCov_of_isCompact {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (k : α) [TopologicalSpace (T k)] {K₀ : ∀ k : α, T k → T k → ℝ}
    (hK₀ : ∀ j, IsCovarianceKernel (K₀ j))
    (hK₀_cont : Continuous (Function.uncurry (K₀ k)))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n))
    (ω : Ω) {C : Set (T k)} (hC : IsCompact C) :
    TendstoUniformlyOn
      (fun n (p : T k × T k) ↦ seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω p.1 p.2)
      (fun p : T k × T k ↦ gpSeqLimitCov K₀ obsIdx obsSite k ω p.1 p.2) atTop (C ×ˢ C) := by
  rcases seqCondCov_dichotomy hK₀ obsIdx obsSite k ω with
    ⟨N₀, hconst⟩ | ⟨cnt, z, htend, hseq⟩
  · have hlim := gpSeqLimitCov_eq_of_eventually_eq hK₀ hconst
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine eventually_atTop.mpr ⟨N₀, fun n hn p _ ↦ ?_⟩
    rw [hlim, hconst n hn, dist_self]
    exact hε
  · have heq := gpSeqLimitCov_eq_gpLimitCov hK₀ htend hseq
    have hunif := tendstoUniformlyOn_gpKrigingCov_of_isCompact (hK₀ k) hK₀_cont z hC
    intro u hu
    refine (htend.eventually (hunif u hu)).mono fun n hn p hp ↦ ?_
    simpa [heq, hseq n] using hn p hp

/-- **Unconditional uniform convergence of `seqCondStd` on compacta**: for every `ω : Ω` and compact
set `C : Set (T k)`, `s ↦ √(seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω s s)` converges
uniformly on `C` to `gpSeqLimitStd K₀ obsIdx obsSite k ω`. -/
theorem tendstoUniformlyOn_seqCondStd_of_isCompact {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (k : α) [TopologicalSpace (T k)] {K₀ : ∀ k : α, T k → T k → ℝ}
    (hK₀ : ∀ j, IsCovarianceKernel (K₀ j))
    (hK₀_cont : Continuous (Function.uncurry (K₀ k)))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n))
    (ω : Ω) {C : Set (T k)} (hC : IsCompact C) :
    TendstoUniformlyOn
      (fun n (s : T k) ↦ √(seqCondCov (fun j _ ↦ K₀ j) obsIdx obsSite n k ω s s))
      (gpSeqLimitStd K₀ obsIdx obsSite k ω) atTop C := by
  rcases seqCondCov_dichotomy hK₀ obsIdx obsSite k ω with
    ⟨N₀, hconst⟩ | ⟨cnt, z, htend, hseq⟩
  · have hlim := gpSeqLimitCov_eq_of_eventually_eq hK₀ hconst
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine eventually_atTop.mpr ⟨N₀, fun n hn s _ ↦ ?_⟩
    rw [gpSeqLimitStd_def, hlim, hconst n hn, dist_self]
    exact hε
  · have hlim := gpSeqLimitCov_eq_gpLimitCov hK₀ htend hseq
    have heq : gpSeqLimitStd K₀ obsIdx obsSite k ω = gpLimitStd (K₀ k) z := by
      ext s
      rw [gpSeqLimitStd_def, gpLimitStd_def, hlim]
    have hunif := tendstoUniformlyOn_gpKrigingStd_of_isCompact (hK₀ k) hK₀_cont z hC
    intro u hu
    refine (htend.eventually (hunif u hu)).mono fun n hn s hs ↦ ?_
    simpa [heq, gpKrigingStd_def, hseq n] using hn s hs

end SequentialCovLimit

/-! ### 2. Banach-space Lévy upward convergence of `seqCondMean` -/

section SequentialMeanLimit

/-- Limiting sequential conditional mean
`gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω s =`
`lim_{n → ∞} seqCondMean μ₀ K₀ obsIdx obsSite obsVal n k ω s`. -/
noncomputable def gpSeqLimitMean {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (μ₀ : ∀ k : α, Ω → T k → ℝ) (K₀ : ∀ k : α, Ω → T k → T k → ℝ)
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (obsVal : ℕ → Ω → ℝ)
    (k : α) (ω : Ω) (s : T k) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n ↦ seqCondMean μ₀ K₀ obsIdx obsSite obsVal n k ω s)

/-- Unfolding equation for `PaperLib.ProbabilityTheory.gpSeqLimitMean`. -/
theorem gpSeqLimitMean_def {α Ω : Type*} [DecidableEq α] {T : α → Type*}
    (μ₀ : ∀ k : α, Ω → T k → ℝ) (K₀ : ∀ k : α, Ω → T k → T k → ℝ)
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (obsVal : ℕ → Ω → ℝ)
    (k : α) (ω : Ω) (s : T k) :
    gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω s =
      Filter.limUnder Filter.atTop
        (fun n ↦ seqCondMean μ₀ K₀ obsIdx obsSite obsVal n k ω s) := by rfl

private lemma eq_of_measurable_bot {Ω : Type*} (ω₀ ω : Ω) {g : Ω → ℝ}
    (hg : Measurable[⊥] g) : g ω = g ω₀ := by
  have hset : MeasurableSet[⊥] (g ⁻¹' {g ω₀}) := hg (measurableSet_singleton (g ω₀))
  rw [MeasurableSpace.measurableSet_bot_iff] at hset
  rcases hset with h_empty | h_univ
  · exact absurd (Set.mem_preimage.mpr rfl : ω₀ ∈ g ⁻¹' {g ω₀}) (by simp [h_empty])
  · have hmem : ω ∈ g ⁻¹' {g ω₀} := by simp [h_univ]
    exact hmem

/-- **Unconditional Gaussian process property from `m₀ = ⊥`**: if `f` is a `⊥`-conditionally
independent Gaussian process family under a probability measure `P`, then each component `f k` is
an unconditional `IsGaussianProcess (f k) P`. -/
theorem IsCondIndepGaussianFamily.isGaussianProcess_of_bot {α Ω : Type*} [Fintype α]
    {T : α → Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {μ₀ : ∀ k : α, Ω → T k → ℝ}
    {K₀ : ∀ k : α, Ω → T k → T k → ℝ}
    (h : IsCondIndepGaussianFamily ⊥ f μ₀ K₀ P) :
    ∀ k : α, IsGaussianProcess (f k) P := by
  classical
  -- Step 1: Extract a basepoint `ω₀ : Ω` so `⊥`-measurable moments are constant.
  have hne : Nonempty Ω := by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    have h1 := measure_univ (μ := P)
    simp [Set.univ_eq_empty_iff.mpr h_empty] at h1
  obtain ⟨ω₀⟩ := hne
  intro k
  refine ⟨fun I ↦ ?_⟩
  let X (ω : Ω) : I → ℝ := I.restrict (f k · ω)
  have hX_meas : AEMeasurable X P :=
    AEMeasurable.of_eval fun i ↦ h.aemeasurable k i.1
  -- Step 2: Characterize every continuous linear functional `L` on finite marginals via `charFun`.
  have hX_gauss : IsGaussian (P.map X) := by
    refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
    let c : I → ℝ := fun i ↦ L (Pi.single i 1)
    have hL_eq (v : I → ℝ) : L v = ∑ i : I, c i * v i := by
      have hv : v = ∑ i : I, v i • Pi.single i 1 := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, smul_eq_mul, c, mul_comm]
    let m_L : ℝ := ∑ i : I, c i * μ₀ k ω₀ i.1
    let v_L : ℝ≥0 := (∑ i : I, ∑ j : I, c i * K₀ k ω₀ i.1 j.1 * c j).toNNReal
    refine ⟨m_L, v_L, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hX_meas]
    apply Measure.ext_of_charFun
    ext t
    have hcf_lhs : charFun (P.map (L ∘ X)) t =
        ∫ ω, Complex.exp ((∑ i : I, (t * c i) * f k i.1 ω : ℝ) * Complex.I) ∂P := by
      rw [charFun_apply_real,
        integral_map (L.continuous.aemeasurable.comp_aemeasurable hX_meas) (by fun_prop)]
      congr 1 with ω
      dsimp only [Function.comp_def]
      rw [hL_eq (X ω)]
      congr 2
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [X, Finset.restrict_def]
      ring
    -- Step 3: Evaluate `h.condExp_charFun_fintype` on `⊥` for queries supported on component `k`.
    let κ (j : α) : Type _ := Subtype (fun _ : ↥I ↦ j = k)
    let u (j : α) (a : κ j) : T j := a.2 ▸ a.1.1
    let θ (j : α) (a : κ j) : ℝ := t * c a.1
    have hcf_cond := h.condExp_charFun_fintype u θ
    rw [condExp_bot] at hcf_cond
    let heqv : κ k ≃ ↥I :=
      { toFun := fun a ↦ a.1
        invFun := fun i ↦ ⟨i, rfl⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsum_f (ω : Ω) : (∑ j, ∑ a : κ j, θ j a * f j (u j a) ω) =
        ∑ i : I, (t * c i) * f k i.1 ω := by
      rw [Finset.sum_eq_single k]
      · exact Fintype.sum_equiv heqv _ _ fun a ↦ rfl
      · intro j _ hj
        have hempty : IsEmpty (κ j) := ⟨fun a ↦ hj a.2⟩
        simp
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hsum_m (ω : Ω) : (∑ a : κ k, θ k a * μ₀ k ω (u k a)) =
        t * m_L := by
      have hm_const (i : I) : μ₀ k ω i.1 = μ₀ k ω₀ i.1 :=
        eq_of_measurable_bot ω₀ ω (h.measurable_mean k i.1)
      have h1 : (∑ a : κ k, θ k a * μ₀ k ω (u k a)) =
          ∑ i : I, t * (c i * μ₀ k ω₀ i.1) := by
        refine Fintype.sum_equiv heqv _ _ fun a ↦ ?_
        rcases a with ⟨i, ha⟩
        dsimp [θ, u, heqv]
        rw [hm_const i]
        ring
      rw [h1, ← Finset.mul_sum]
    have hsum_K (ω : Ω) :
        (∑ a : κ k, ∑ b : κ k, θ k a * K₀ k ω (u k a) (u k b) * θ k b) =
          (∑ i : I, ∑ j : I, c i * K₀ k ω₀ i.1 j.1 * c j) * t ^ 2 := by
      have hK_const (i j : I) : K₀ k ω i.1 j.1 = K₀ k ω₀ i.1 j.1 :=
        eq_of_measurable_bot ω₀ ω (h.measurable_cov k i.1 j.1)
      have h1 : (∑ a : κ k, ∑ b : κ k, θ k a * K₀ k ω (u k a) (u k b) * θ k b) =
          ∑ i : I, ∑ j : I, (c i * K₀ k ω₀ i.1 j.1 * c j) * t ^ 2 := by
        refine Fintype.sum_equiv heqv _ _ fun a ↦ ?_
        refine Fintype.sum_equiv heqv _ _ fun b ↦ ?_
        rcases a with ⟨i, ha⟩
        rcases b with ⟨j, hb⟩
        dsimp [θ, u, heqv]
        rw [hK_const i j]
        ring
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
    have hrhs_const (ω : Ω) :
        (∏ j : α, Complex.exp
          ((∑ a : κ j, θ j a * μ₀ j ω (u j a) : ℝ) * Complex.I -
            ((∑ a : κ j, ∑ b : κ j, θ j a * K₀ j ω (u j a) (u j b) * θ j b : ℝ) : ℂ) / 2)) =
          Complex.exp ((t * m_L : ℝ) * Complex.I -
            (((∑ i : I, ∑ j : I, c i * K₀ k ω₀ i.1 j.1 * c j : ℝ) * t ^ 2 : ℝ) : ℂ) / 2) := by
      rw [Finset.prod_eq_single k]
      · rw [hsum_m ω, hsum_K ω]
      · intro j _ hj
        have hempty : IsEmpty (κ j) := ⟨fun a ↦ hj a.2⟩
        simp
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hsum_f, hrhs_const] at hcf_cond
    have hconst_eq := hcf_cond.exists.choose_spec
    dsimp only at hconst_eq
    have hpsd : (kernelGramMatrix (K₀ k ω₀) (Subtype.val : ↥I → T k)).PosSemidef :=
      (h.isCovarianceKernel ω₀ k).posSemidef_kernelGramMatrix (Subtype.val : ↥I → T k)
    have hquad_nn : 0 ≤ ∑ i : I, ∑ j : I, c i * K₀ k ω₀ i.1 j.1 * c j := by
      have hq := hpsd.dotProduct_mulVec_nonneg c
      simpa [dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Finset.mul_sum,
        mul_assoc] using hq
    rw [hcf_lhs, hconst_eq, charFun_gaussianReal]
    congr 2
    · push_cast; ring
    · rw [Real.coe_toNNReal _ hquad_nn]
      push_cast; ring
  exact ⟨hX_meas, hX_gauss⟩

/-- Bundled `Filtration ℕ mΩ` object for the adaptive observation filtration
`seqObsFiltration m₀ obsVal`. -/
def seqObsFiltrationObj {Ω : Type*} {mΩ m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ)
    {obsVal : ℕ → Ω → ℝ} (hY : ∀ n, Measurable[mΩ] (obsVal n)) : Filtration ℕ mΩ where
  seq := seqObsFiltration m₀ obsVal
  mono' := seqObsFiltration_mono m₀ obsVal
  le' := seqObsFiltration_le hm₀ hY

/-- Application identity `(seqObsFiltrationObj hm₀ hY) n = seqObsFiltration m₀ obsVal n`. -/
@[simp, grind =]
theorem seqObsFiltrationObj_apply {Ω : Type*} {mΩ m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ)
    {obsVal : ℕ → Ω → ℝ} (hY : ∀ n, Measurable[mΩ] (obsVal n)) (n : ℕ) :
    seqObsFiltrationObj hm₀ hY n = seqObsFiltration m₀ obsVal n := by rfl

/-- **Almost-sure uniform convergence of `seqCondMean` on compact sets**: for an adapted
observation sequence along a conditionally independent Gaussian process family whose component
`f k` is a Gaussian process on a second-countable pseudometric Borel space `T k`, on every compact
`C ⊆ T k`, `seqCondMean` converges uniformly on `C` to the continuous restriction of
`gpSeqLimitMean` on `C`, `P`-almost everywhere. -/
theorem tendstoUniformlyOn_seqCondMean_of_isCompact {α Ω : Type*} [Fintype α] [DecidableEq α]
    {T : α → Type*} {mΩ m₀ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {μ₀ : ∀ k : α, Ω → T k → ℝ}
    {K₀ : ∀ k : α, Ω → T k → T k → ℝ}
    (h₀ : IsCondIndepGaussianFamily m₀ f μ₀ K₀ P)
    [∀ k, PseudoMetricSpace (T k)] [∀ k, SecondCountableTopology (T k)]
    [∀ k, MeasurableSpace (T k)] [∀ k, BorelSpace (T k)]
    (hf_cont : ∀ k ω, Continuous (f k · ω))
    (hμ₀_cont : ∀ k ω, Continuous (μ₀ k ω))
    (hK₀_cont : ∀ k ω, Continuous (Function.uncurry (K₀ k ω)))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (obsVal : ℕ → Ω → ℝ)
    (hZ : ∀ n, Measurable[seqObsFiltration m₀ obsVal n] (obsSite n))
    (hY_eq : ∀ n ω, obsVal n ω = f (obsIdx n) (obsSite n ω) ω)
    (hY_meas : ∀ n, Measurable[mΩ] (obsVal n))
    (k : α) (hf_gp : IsGaussianProcess (f k) P) {C : Set (T k)} (hC : IsCompact C) :
    ∀ᵐ ω ∂P, ContinuousOn (gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω) C ∧
      TendstoUniformlyOn
        (fun n ↦ seqCondMean μ₀ K₀ obsIdx obsSite obsVal n k ω)
        (gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω) atTop C := by
  -- Step 1: Restrict sample paths to `C(C, ℝ)` and establish Bochner integrability via Fernique.
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let _ : SecondCountableTopology C := inferInstance
  let _ : LocallyCompactSpace C := inferInstance
  let f_res : C → Ω → ℝ := fun s ω ↦ f k s.1 ω
  have hf_res_gp : IsGaussianProcess f_res P := hf_gp.restrict C
  have hf_res_cont (ω : Ω) : Continuous (f_res · ω) := (hf_cont k ω).comp continuous_subtype_val
  let f_C : Ω → C(C, ℝ) := continuousPathGP f_res hf_res_cont
  have hf_C_int : Integrable f_C P := integrable_continuousPathGP hf_res_gp hf_res_cont
  let ℱ : Filtration ℕ mΩ := seqObsFiltrationObj h₀.le hY_meas
  have hfam (n : ℕ) :
      IsCondIndepGaussianFamily (ℱ n) f
        (seqCondMean μ₀ K₀ obsIdx obsSite obsVal n)
        (seqCondCov K₀ obsIdx obsSite n) P := by
    rw [seqObsFiltrationObj_apply]
    exact isCondIndepGaussianFamily_seqCond h₀ hf_cont hμ₀_cont hK₀_cont obsIdx obsSite obsVal
      hZ hY_eq hY_meas n
  let M_C (n : ℕ) (ω : Ω) : C(C, ℝ) :=
    ⟨fun s : C ↦ seqCondMean μ₀ K₀ obsIdx obsSite obsVal n k ω s.1,
      (continuous_seqCondMean hμ₀_cont hK₀_cont obsIdx obsSite obsVal n k ω).comp
        continuous_subtype_val⟩
  -- Step 2: Identify `M_C n` with the Banach-space conditional expectation `P[f_C | ℱ n]`.
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C
  have hM_eq (n : ℕ) : M_C n =ᵐ[P] P[f_C | ℱ n] := by
    have hev_d : ∀ d ∈ D, ∀ᵐ ω ∂P, M_C n ω d = (P[f_C | ℱ n] ω) d := by
      intro d _
      have hcomm := (ContinuousMap.evalCLM ℝ d).comp_condExp_comm hf_C_int (m := ℱ n)
      have hcomp_eq : ContinuousMap.evalCLM ℝ d ∘ f_C = f k d.1 := by
        ext ω
        simp [f_C, f_res]
      have hfd_int : Integrable (f k d.1) P := (hf_gp.hasGaussianLaw_eval d.1).integrable
      have hce := (hfam n).condExp_eq k d.1 hfd_int
      rw [hcomp_eq] at hcomm
      filter_upwards [hcomm, hce] with ω hω1 hω2
      have h1 : (P[f_C | ℱ n] ω) d = (P[f k d.1 | ℱ n]) ω := hω1
      rw [h1, hω2]
      rfl
    have hall := (ae_ball_iff hD_count).mpr hev_d
    filter_upwards [hall] with ω hω
    ext s
    exact congrArg (fun g : C → ℝ ↦ g s)
      (Continuous.ext_on hD_dense (M_C n ω).continuous (P[f_C | ℱ n] ω).continuous hω)
  -- Step 3: Apply separable Banach-space Lévy upward convergence in `C(C, ℝ)`.
  have hae_mart := MeasureTheory.tendsto_ae_condExp_of_secondCountable (ℱ := ℱ) (μ := P) f_C
  have hae_M_all : ∀ᵐ ω ∂P, ∀ n : ℕ, M_C n ω = P[f_C | ℱ n] ω := ae_all_iff.mpr hM_eq
  filter_upwards [hae_mart, hae_M_all] with ω hω_tend hω_eq
  set L_C : C(C, ℝ) := (P[f_C | ⨆ n, ℱ n]) ω
  have hM_tend : Tendsto (fun n ↦ M_C n ω) atTop (𝓝 L_C) :=
    hω_tend.congr fun n ↦ (hω_eq n).symm
  rw [ContinuousMap.tendsto_iff_tendstoUniformly] at hM_tend
  have hlim_eq : ∀ s : C, gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω s.1 = L_C s := by
    intro s
    exact (hM_tend.tendsto_at s).limUnder_eq
  have hres_eq : C.domRestrict (gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω) = ⇑L_C := by
    ext s
    exact hlim_eq s
  refine ⟨?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, hres_eq]
    exact L_C.continuous
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, ← tendstoUniformlyOn_univ]
    have hM_unif : TendstoUniformlyOn (fun n (s : C) ↦ M_C n ω s) L_C atTop univ :=
      tendstoUniformlyOn_univ.mpr hM_tend
    exact hM_unif.congr_right fun s _ ↦ (hlim_eq s).symm

/-- **Global almost-sure continuity and locally uniform convergence of `seqCondMean`**: if
`T k` is a weakly locally compact σ-compact second-countable pseudometric Borel space and `f k` is
a Gaussian process under `P`, then on a single `P`-full-measure event, `seqCondMean ... n k ω`
converges pointwise everywhere on `T k` and uniformly on every compact `C ⊆ T k` to the continuous
limit path `gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω`. -/
theorem ae_continuous_and_tendstoUniformlyOn_seqCondMean {α Ω : Type*} [Fintype α] [DecidableEq α]
    {T : α → Type*} {mΩ m₀ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {μ₀ : ∀ k : α, Ω → T k → ℝ}
    {K₀ : ∀ k : α, Ω → T k → T k → ℝ}
    (h₀ : IsCondIndepGaussianFamily m₀ f μ₀ K₀ P)
    [∀ k, PseudoMetricSpace (T k)] [∀ k, SecondCountableTopology (T k)]
    [∀ k, MeasurableSpace (T k)] [∀ k, BorelSpace (T k)]
    (hf_cont : ∀ k ω, Continuous (f k · ω))
    (hμ₀_cont : ∀ k ω, Continuous (μ₀ k ω))
    (hK₀_cont : ∀ k ω, Continuous (Function.uncurry (K₀ k ω)))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (obsVal : ℕ → Ω → ℝ)
    (hZ : ∀ n, Measurable[seqObsFiltration m₀ obsVal n] (obsSite n))
    (hY_eq : ∀ n ω, obsVal n ω = f (obsIdx n) (obsSite n ω) ω)
    (hY_meas : ∀ n, Measurable[mΩ] (obsVal n))
    (k : α) [WeaklyLocallyCompactSpace (T k)] [SigmaCompactSpace (T k)]
    (hf_gp : IsGaussianProcess (f k) P) :
    ∀ᵐ ω ∂P,
      (∀ s : T k, Tendsto (fun n ↦ seqCondMean μ₀ K₀ obsIdx obsSite obsVal n k ω s) atTop
        (𝓝 (gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω s))) ∧
      Continuous (gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω) ∧
      ∀ C : Set (T k), IsCompact C →
        TendstoUniformlyOn
          (fun n ↦ seqCondMean μ₀ K₀ obsIdx obsSite obsVal n k ω)
          (gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω) atTop C := by
  let K_exh := CompactExhaustion.choice (T k)
  have hae_exh : ∀ m : ℕ, ∀ᵐ ω ∂P,
      ContinuousOn (gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω) (K_exh m) ∧
      TendstoUniformlyOn
        (fun n ↦ seqCondMean μ₀ K₀ obsIdx obsSite obsVal n k ω)
        (gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω) atTop (K_exh m) :=
    fun m ↦ tendstoUniformlyOn_seqCondMean_of_isCompact h₀ hf_cont hμ₀_cont hK₀_cont obsIdx obsSite
      obsVal hZ hY_eq hY_meas k hf_gp (K_exh.isCompact m)
  filter_upwards [ae_all_iff.mpr hae_exh] with ω hω
  refine ⟨fun s ↦ ?_, continuous_iff_continuousAt.mpr fun s ↦ ?_, fun C hC ↦ ?_⟩
  · obtain ⟨m, hm⟩ := K_exh.exists_mem s
    exact (hω m).2.tendsto_at hm
  · obtain ⟨m, hm⟩ := K_exh.exists_mem_nhds s
    exact (hω m).1.continuousAt hm
  · obtain ⟨m, hm⟩ := K_exh.exists_superset_of_isCompact hC
    exact (hω m).2.mono hm

/-- **Unconditional (`m₀ = ⊥`) global almost-sure continuity and locally uniform convergence of
`seqCondMean`**: derives `IsGaussianProcess (f k) P` automatically from
`h₀ : IsCondIndepGaussianFamily ⊥ f μ₀ K₀ P` under `[IsProbabilityMeasure P]`. -/
theorem ae_continuous_and_tendstoUniformlyOn_seqCondMean_of_bot {α Ω : Type*} [Fintype α]
    [DecidableEq α] {T : α → Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {μ₀ : ∀ k : α, Ω → T k → ℝ}
    {K₀ : ∀ k : α, Ω → T k → T k → ℝ}
    (h₀ : IsCondIndepGaussianFamily ⊥ f μ₀ K₀ P)
    [∀ k, PseudoMetricSpace (T k)] [∀ k, SecondCountableTopology (T k)]
    [∀ k, MeasurableSpace (T k)] [∀ k, BorelSpace (T k)]
    (hf_cont : ∀ k ω, Continuous (f k · ω))
    (hμ₀_cont : ∀ k ω, Continuous (μ₀ k ω))
    (hK₀_cont : ∀ k ω, Continuous (Function.uncurry (K₀ k ω)))
    (obsIdx : ℕ → α) (obsSite : ∀ n : ℕ, Ω → T (obsIdx n)) (obsVal : ℕ → Ω → ℝ)
    (hZ : ∀ n, Measurable[seqObsFiltration ⊥ obsVal n] (obsSite n))
    (hY_eq : ∀ n ω, obsVal n ω = f (obsIdx n) (obsSite n ω) ω)
    (hY_meas : ∀ n, Measurable (obsVal n))
    (k : α) [WeaklyLocallyCompactSpace (T k)] [SigmaCompactSpace (T k)] :
    ∀ᵐ ω ∂P,
      (∀ s : T k, Tendsto (fun n ↦ seqCondMean μ₀ K₀ obsIdx obsSite obsVal n k ω s) atTop
        (𝓝 (gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω s))) ∧
      Continuous (gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω) ∧
      ∀ C : Set (T k), IsCompact C →
        TendstoUniformlyOn
          (fun n ↦ seqCondMean μ₀ K₀ obsIdx obsSite obsVal n k ω)
          (gpSeqLimitMean μ₀ K₀ obsIdx obsSite obsVal k ω) atTop C :=
  ae_continuous_and_tendstoUniformlyOn_seqCondMean h₀ hf_cont hμ₀_cont hK₀_cont obsIdx obsSite
    obsVal hZ hY_eq hY_meas k (IsCondIndepGaussianFamily.isGaussianProcess_of_bot h₀ k)

end SequentialMeanLimit

end PaperLib.ProbabilityTheory
