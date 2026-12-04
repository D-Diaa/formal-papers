/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.UniformHyperbolic.Modulus
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Krasnoselskii--Mann Iterations, Goebel--Kirk Identity, and Quantitative Ishikawa Bounds

This module develops the general metric fixed-point theory of Krasnoselskii--Mann iterations in
spaces equipped with a conical geodesic bicombing (including all Kohlenbach $W$-hyperbolic spaces,
real normed spaces, Busemann spaces, and $\mathrm{CAT}(0)$ spaces):

- Recursive definition of Krasnoselskii--Mann iterates (`PaperLib.UniformHyperbolic.mannIterate`),
  time-shift composition (`mannIterate_add`), subset invariance, bridge to normed-space
  `krasnoselskiiAvg`, and $\lambda_n$-asymptotic regularity
  (`PaperLib.UniformHyperbolic.IsMannAsymptoticallyRegularOn`).
- Monotonicity of residuals `n ↦ dist (x_n) (T x_n)` (`antitone_dist_mannIterate_apply`) and
  one-step / multi-step drift bounds against any reference point `y ∈ C`
  (`dist_mannIterate_succ_le`, `dist_mannIterate_le_add_sum`).
- Goebel--Kirk's exact two-parameter telescopic inequality (`one_add_sum_mul_dist_mannIterate_le`).
- Kohlenbach--Leuștean's uniform exponential rate of asymptotic regularity
  (`ishikawaExpRate`, `dist_mannIterate_lt_of_ge_ishikawaExpRate`), Goebel--Kirk's approximate
  fixed-point property on bounded convex subsets (`exists_dist_apply_lt_of_isBounded`), and
  Ishikawa's asymptotic regularity theorem (`isMannAsymptoticallyRegularOn_of_not_summable`,
  `tendsto_mannIterate_norm_sub_zero`).

## Main definitions

* `PaperLib.UniformHyperbolic.mannIterate`: recursive Krasnoselskii--Mann iteration along a
  conical geodesic bicombing.
* `PaperLib.UniformHyperbolic.IsMannAsymptoticallyRegularOn`: $\lambda_n$-asymptotic regularity on
  a subset `C`.
* `PaperLib.UniformHyperbolic.ishikawaExpRate`: Kohlenbach--Leuștean uniform exponential rate
  bound.

## Main results

* `PaperLib.UniformHyperbolic.ofNormedSpace_mannIterate_const`,
  `PaperLib.UniformHyperbolic.isMannAsymptoticallyRegularOn_const_iff_krasnoselskiiAvg`.
* `PaperLib.UniformHyperbolic.antitone_dist_mannIterate_apply`,
  `PaperLib.UniformHyperbolic.dist_mannIterate_succ_le`,
  `PaperLib.UniformHyperbolic.dist_mannIterate_le_add_sum`.
* `PaperLib.UniformHyperbolic.one_add_sum_mul_dist_mannIterate_le`: Goebel--Kirk two-parameter
  telescopic inequality.
* `PaperLib.UniformHyperbolic.dist_mannIterate_lt_of_ge_ishikawaExpRate`,
  `PaperLib.UniformHyperbolic.exists_dist_apply_lt_of_isBounded`,
  `PaperLib.UniformHyperbolic.isMannAsymptoticallyRegularOn_of_not_summable`,
  `PaperLib.UniformHyperbolic.tendsto_mannIterate_norm_sub_zero`.

## References

* U. Kohlenbach, *Applied Proof Theory: Proof Interpretations and Their Use in Mathematics*,
  Springer Monographs in Mathematics, Springer, 2008, `doi:10.1007/978-3-540-77533-1`.
* U. Kohlenbach and L. Leuștean, *Mann iterates of directionally nonexpansive mappings in
  hyperbolic spaces*, Abstract and Applied Analysis **2003** (2003), no. 8, 449–477,
  `doi:10.1155/S1085337503212021`.
* U. Kohlenbach, *On quantitative versions of theorems due to F. E. Browder and R. Wittmann*,
  Adv. Math. **226** (2011), no. 3, 2764–2795, `doi:10.1016/j.aim.2010.10.002`.
* W. Takahashi, *A convexity in metric space and nonexpansive mappings. I*, Kodai Math. Sem. Rep.
  **22** (1970), 142–149, `doi:10.2996/kmj/1138846111`.
* K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge Studies in Advanced
  Mathematics, vol. 28, Cambridge University Press, 1990, `doi:10.1017/CBO9780511526152`.
-/

public section
noncomputable section

open Filter Finset Metric Set
open Metric (ConicalBicombing)
open scoped BigOperators Topology NNReal

namespace PaperLib.UniformHyperbolic

/-! ### 1. Krasnoselskii--Mann Iterates and Basic Drift / Monotonicity Lemmas -/

section MannIterate

variable {X : Type*} [PseudoMetricSpace X]

/-- Krasnoselskii--Mann iteration `x_{n + 1} = σ x_n (T x_n) (lam n)` starting at `x_0 = x`. -/
@[expose] def mannIterate (σ : ConicalBicombing X) (T : X → X) (lam : ℕ → ℝ) (x : X) : ℕ → X
  | 0 => x
  | n + 1 => σ (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) (lam n)

/-- Initial value `mannIterate σ T lam x 0 = x`. -/
@[simp, grind =]
theorem mannIterate_zero (σ : ConicalBicombing X) (T : X → X) (lam : ℕ → ℝ) (x : X) :
    mannIterate σ T lam x 0 = x :=
  rfl

/-- One-step recurrence `mannIterate σ T lam x (n + 1) = σ x_n (T x_n) (lam n)`. -/
@[simp, grind =]
theorem mannIterate_succ (σ : ConicalBicombing X) (T : X → X) (lam : ℕ → ℝ) (x : X) (n : ℕ) :
    mannIterate σ T lam x (n + 1) =
      σ (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) (lam n) :=
  rfl

/-- Time-shift identity for Krasnoselskii--Mann iterates. -/
theorem mannIterate_add (σ : ConicalBicombing X) (T : X → X) (lam : ℕ → ℝ) (x : X) (m n : ℕ) :
    mannIterate σ T lam x (m + n) =
      mannIterate σ T (fun k ↦ lam (m + k)) (mannIterate σ T lam x m) n := by
  induction n with
  | zero => rfl
  | succ n ihn => rw [← Nat.add_assoc, mannIterate_succ, ihn, mannIterate_succ]

/-- Invariance of a `σ`-convex `T`-invariant subset `C` along Krasnoselskii--Mann iterates. -/
theorem mannIterate_mem (σ : ConicalBicombing X) {C : Set X} (hC : σ.IsConvex C) {T : X → X}
    (hT : MapsTo T C C) {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) {x : X} (hx : x ∈ C)
    (n : ℕ) :
    mannIterate σ T lam x n ∈ C := by
  induction n with
  | zero => exact hx
  | succ n ihn => exact hC ihn (hT ihn) (hlam n)

/-- `lam`-asymptotic regularity of `T` on `C`: for every `x ∈ C`, `dist x_n (T x_n) → 0`. -/
@[expose] def IsMannAsymptoticallyRegularOn (σ : ConicalBicombing X) (C : Set X) (T : X → X)
    (lam : ℕ → ℝ) : Prop :=
  ∀ x ∈ C,
    Tendsto (fun n ↦ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n))) atTop (𝓝 0)

/-- Definitional equality for `PaperLib.UniformHyperbolic.IsMannAsymptoticallyRegularOn`. -/
theorem isMannAsymptoticallyRegularOn_def (σ : ConicalBicombing X) (C : Set X) (T : X → X)
    (lam : ℕ → ℝ) :
    IsMannAsymptoticallyRegularOn σ C T lam =
      (∀ x ∈ C,
        Tendsto (fun n ↦ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)))
          atTop (𝓝 0)) :=
  rfl

/-- Unfolding equivalence for `PaperLib.UniformHyperbolic.IsMannAsymptoticallyRegularOn`. -/
@[grind =]
theorem isMannAsymptoticallyRegularOn_iff {σ : ConicalBicombing X} {C : Set X} {T : X → X}
    {lam : ℕ → ℝ} :
    IsMannAsymptoticallyRegularOn σ C T lam ↔
      ∀ x ∈ C,
        Tendsto (fun n ↦ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)))
          atTop (𝓝 0) :=
  Iff.rfl

/-- Step-length identity `dist x_n x_{n + 1} = lam n * dist x_n (T x_n)` for `lam n ∈ [0, 1]`. -/
theorem dist_mannIterate_succ_self (σ : ConicalBicombing X) (T : X → X) {lam : ℕ → ℝ} (x : X)
    {n : ℕ} (hn : lam n ∈ Icc (0 : ℝ) 1) :
    dist (mannIterate σ T lam x n) (mannIterate σ T lam x (n + 1)) =
      lam n * dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) :=
  σ.dist_source_apply _ _ hn

/-- Remaining-distance identity `dist x_{n + 1} (T x_n) = (1 - lam n) * dist x_n (T x_n)`. -/
theorem dist_mannIterate_succ_apply (σ : ConicalBicombing X) (T : X → X) {lam : ℕ → ℝ} (x : X)
    {n : ℕ} (hn : lam n ∈ Icc (0 : ℝ) 1) :
    dist (mannIterate σ T lam x (n + 1)) (T (mannIterate σ T lam x n)) =
      (1 - lam n) * dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) :=
  σ.dist_apply_target _ _ hn

/-- Along Krasnoselskii--Mann iterates of a nonexpansive self-map of `C`, the sequence of
displacements `n ↦ dist x_n (T x_n)` is non-increasing (`Antitone`). -/
theorem antitone_dist_mannIterate_apply (σ : ConicalBicombing X) {C : Set X} (hC : σ.IsConvex C)
    {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C) {lam : ℕ → ℝ}
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) {x : X} (hx : x ∈ C) :
    Antitone (fun n ↦ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n))) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hxn : mannIterate σ T lam x n ∈ C := mannIterate_mem σ hC hMaps hlam hx n
  have hxn1 : mannIterate σ T lam x (n + 1) ∈ C := mannIterate_mem σ hC hMaps hlam hx (n + 1)
  have hT_le : dist (T (mannIterate σ T lam x n)) (T (mannIterate σ T lam x (n + 1))) ≤
      dist (mannIterate σ T lam x n) (mannIterate σ T lam x (n + 1)) := by
    simpa using (lipschitzOnWith_iff_dist_le_mul.1 hLip) _ hxn _ hxn1
  calc
    dist (mannIterate σ T lam x (n + 1)) (T (mannIterate σ T lam x (n + 1)))
      ≤ dist (mannIterate σ T lam x (n + 1)) (T (mannIterate σ T lam x n)) +
          dist (T (mannIterate σ T lam x n)) (T (mannIterate σ T lam x (n + 1))) :=
        dist_triangle _ _ _
    _ ≤ (1 - lam n) * dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) +
          lam n * dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) := by
        rw [← dist_mannIterate_succ_apply σ T x (hlam n),
          ← dist_mannIterate_succ_self σ T x (hlam n)]
        linarith
    _ = dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) := by ring

/-- One-step drift bound `dist x_{n + 1} y ≤ dist x_n y + lam n * dist y (T y)` for `x, y ∈ C`. -/
theorem dist_mannIterate_succ_le (σ : ConicalBicombing X) {C : Set X} (hC : σ.IsConvex C)
    {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C) {lam : ℕ → ℝ}
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) {x y : X} (hx : x ∈ C) (hy : y ∈ C) (n : ℕ) :
    dist (mannIterate σ T lam x (n + 1)) y ≤
      dist (mannIterate σ T lam x n) y + lam n * dist y (T y) := by
  have hxn : mannIterate σ T lam x n ∈ C := mannIterate_mem σ hC hMaps hlam hx n
  have hT_le : dist (T (mannIterate σ T lam x n)) (T y) ≤ dist (mannIterate σ T lam x n) y := by
    simpa using (lipschitzOnWith_iff_dist_le_mul.1 hLip) _ hxn _ hy
  have h1 := dist_apply_le_convex_comb σ (mannIterate σ T lam x n)
    (T (mannIterate σ T lam x n)) y (hlam n)
  have h2 : dist (T (mannIterate σ T lam x n)) y ≤
      dist (mannIterate σ T lam x n) y + dist y (T y) := by
    have htri := dist_triangle (T (mannIterate σ T lam x n)) (T y) y
    rw [dist_comm (T y) y] at htri
    linarith
  calc
    dist (mannIterate σ T lam x (n + 1)) y
      ≤ (1 - lam n) * dist (mannIterate σ T lam x n) y +
          lam n * dist (T (mannIterate σ T lam x n)) y := h1
    _ ≤ (1 - lam n) * dist (mannIterate σ T lam x n) y +
          lam n * (dist (mannIterate σ T lam x n) y + dist y (T y)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (hlam n).1)
    _ = dist (mannIterate σ T lam x n) y + lam n * dist y (T y) := by ring

/-- Multi-step drift bound `dist x_n y ≤ dist x y + (∑ i ∈ range n, lam i) * dist y (T y)`. -/
theorem dist_mannIterate_le_add_sum (σ : ConicalBicombing X) {C : Set X} (hC : σ.IsConvex C)
    {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C) {lam : ℕ → ℝ}
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) {x y : X} (hx : x ∈ C) (hy : y ∈ C) (n : ℕ) :
    dist (mannIterate σ T lam x n) y ≤
      dist x y + (∑ i ∈ Finset.range n, lam i) * dist y (T y) := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [Finset.sum_range_succ, add_mul, ← add_assoc]
    exact (dist_mannIterate_succ_le σ hC hMaps hLip hlam hx hy n).trans
      (add_le_add ihn le_rfl)

/-- On `ofNormedSpace E`, constant-step Krasnoselskii--Mann iteration coincides with Picard
iteration of `krasnoselskiiAvg t T`. -/
@[simp]
theorem ofNormedSpace_mannIterate_const {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (t : ℝ) (x : E) (n : ℕ) :
    mannIterate (ConicalBicombing.ofNormedSpace E) T (fun _ ↦ t) x n =
      (krasnoselskiiAvg t T)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ihn =>
    rw [mannIterate_succ, ihn, Function.iterate_succ_apply', ConicalBicombing.ofNormedSpace_apply,
      krasnoselskiiAvg_apply]

end MannIterate

/-- On a real normed space, constant-step `λ`-asymptotic regularity (`λ ≠ 0`) is equivalent to
`IsAsymptoticallyRegularOn C (krasnoselskiiAvg λ T)`. -/
theorem isMannAsymptoticallyRegularOn_const_iff_krasnoselskiiAvg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {T : E → E} {t : ℝ} (ht : t ≠ 0) :
    IsMannAsymptoticallyRegularOn (ConicalBicombing.ofNormedSpace E) C T (fun _ ↦ t) ↔
      IsAsymptoticallyRegularOn C (krasnoselskiiAvg t T) := by
  rw [isMannAsymptoticallyRegularOn_iff, isAsymptoticallyRegularOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  have hrel : ∀ n : ℕ, ‖(krasnoselskiiAvg t T)^[n + 1] x - (krasnoselskiiAvg t T)^[n] x‖ =
      |t| * dist (mannIterate (ConicalBicombing.ofNormedSpace E) T (fun _ ↦ t) x n)
        (T (mannIterate (ConicalBicombing.ofNormedSpace E) T (fun _ ↦ t) x n)) := fun n ↦ by
    rw [ofNormedSpace_mannIterate_const, Function.iterate_succ_apply',
      krasnoselskiiAvg_sub_self, norm_smul, Real.norm_eq_abs, dist_comm, dist_eq_norm]
  simp_rw [hrel]
  refine ⟨fun h ↦ by simpa using h.const_mul |t|, fun h ↦ ?_⟩
  have h' := h.const_mul |t|⁻¹
  simpa [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 ht)] using h'

/-! ### 2. Goebel--Kirk Fundamental Inequality and Quantitative Ishikawa Bound -/

section GoebelKirk

variable {X : Type*} [PseudoMetricSpace X]

private lemma one_add_sum_le_prod_inv_one_sub {n : ℕ} {u : ℕ → ℝ}
    (hu : ∀ k < n, u k ∈ Ico (0 : ℝ) 1) :
    1 + ∑ k ∈ Finset.range n, u k ≤ ∏ k ∈ Finset.range n, (1 - u k)⁻¹ := by
  induction n with
  | zero => simp
  | succ m ihm =>
    have hu_m : u m ∈ Ico (0 : ℝ) 1 := hu m (Nat.lt_succ_self m)
    have hpos : 0 < 1 - u m := sub_pos.2 hu_m.2
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, u k :=
      Finset.sum_nonneg fun k hk ↦ (hu k (Nat.lt_succ_of_lt (Finset.mem_range.1 hk))).1
    have ih := ihm (fun k hk ↦ hu k (Nat.lt_succ_of_lt hk))
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← div_eq_mul_inv, le_div_iff₀ hpos]
    nlinarith [sq_nonneg (u m), mul_nonneg hu_m.1 hsum_nn]

private lemma one_add_sum_range_mul_dist_le (σ : ConicalBicombing X) {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C) :
    ∀ (n : ℕ) {lam : ℕ → ℝ} {x : X}, x ∈ C →
      (∀ k, lam k ∈ Icc (0 : ℝ) 1) → (∀ k < n, lam k < 1) →
      (1 + ∑ k ∈ Finset.range n, lam k) * dist x (T x) ≤
        dist (T (mannIterate σ T lam x n)) x +
          (∏ k ∈ Finset.range n, (1 - lam k)⁻¹) *
            (dist x (T x) - dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n))) := by
  intro n
  induction n with
  | zero =>
    intro lam x _ _ _
    simp [dist_comm]
  | succ m ihm =>
    intro lam x hx hlam hlt
    let x₁ := mannIterate σ T lam x 1
    let lam' : ℕ → ℝ := fun k ↦ lam (1 + k)
    have hx₁ : x₁ ∈ C := mannIterate_mem σ hC hMaps hlam hx 1
    have hlam' : ∀ k, lam' k ∈ Icc (0 : ℝ) 1 := fun k ↦ hlam (1 + k)
    have hlt' : ∀ k < m, lam' k < 1 := fun k hk ↦ hlt (1 + k) (by omega)
    have ih := ihm hx₁ hlam' hlt'
    have hx_end_eq : mannIterate σ T lam' x₁ m = mannIterate σ T lam x (m + 1) := by
      rw [← mannIterate_add σ T lam x 1 m, Nat.add_comm 1 m]
    rw [hx_end_eq] at ih
    set x_end := mannIterate σ T lam x (m + 1)
    set S : ℝ := ∑ k ∈ Finset.range m, lam' k
    set P : ℝ := ∏ k ∈ Finset.range m, (1 - lam' k)⁻¹
    set d₀ : ℝ := dist x (T x)
    set d₁ : ℝ := dist x₁ (T x₁)
    set d_end : ℝ := dist x_end (T x_end)
    have hd₁_le_d₀ : d₁ ≤ d₀ :=
      antitone_dist_mannIterate_apply σ hC hMaps hLip hlam hx (Nat.zero_le 1)
    have hSP : 1 + S ≤ P :=
      one_add_sum_le_prod_inv_one_sub fun k hk ↦ ⟨(hlam' k).1, hlt' k hk⟩
    have hih_rew : (1 + S) * d_end ≤ dist (T x_end) x₁ + (P - 1 - S) * (d₀ - d_end) := by
      have hmono : (P - 1 - S) * (d₁ - d_end) ≤ (P - 1 - S) * (d₀ - d_end) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hw1 : dist (T x_end) x₁ ≤
        (1 - lam 0) * dist (T x_end) x + lam 0 * dist (T x_end) (T x) :=
      dist_le_convex_comb σ (T x_end) x (T x) (hlam 0)
    have hx_end_mem : x_end ∈ C := mannIterate_mem σ hC hMaps hlam hx (m + 1)
    have hT_lip : dist (T x_end) (T x) ≤ dist x_end x := by
      simpa using (lipschitzOnWith_iff_dist_le_mul.1 hLip) _ hx_end_mem _ hx
    have hdisp : dist x x_end ≤ (lam 0 + S) * d₀ := by
      have hanti := antitone_dist_mannIterate_apply σ hC hMaps hLip hlam hx
      have hstep : ∀ r : ℕ, dist x (mannIterate σ T lam x r) ≤
          (∑ k ∈ Finset.range r, lam k) * d₀ := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ, add_mul]
          have htr := dist_triangle x (mannIterate σ T lam x r) (mannIterate σ T lam x (r + 1))
          have hs := dist_mannIterate_succ_self σ T x (hlam r)
          have hdr : dist (mannIterate σ T lam x r) (T (mannIterate σ T lam x r)) ≤ d₀ :=
            hanti (Nat.zero_le r)
          exact htr.trans (by nlinarith [(hlam r).1])
      have hsum_eq : ∑ k ∈ Finset.range (m + 1), lam k = lam 0 + S := by
        rw [Finset.sum_range_succ']
        dsimp [S, lam']
        ring_nf
      simpa [x_end, hsum_eq] using hstep (m + 1)
    have hsum_eq : ∑ k ∈ Finset.range (m + 1), lam k = lam 0 + S := by
      rw [Finset.sum_range_succ']
      dsimp [S, lam']
      ring_nf
    have hprod_eq : ∏ k ∈ Finset.range (m + 1), (1 - lam k)⁻¹ = P * (1 - lam 0)⁻¹ := by
      rw [Finset.prod_range_succ']
      dsimp [P, lam']
      congr 2 with k
      rw [Nat.add_comm]
    rw [hsum_eq, hprod_eq]
    have hpos0 : 0 < 1 - lam 0 := sub_pos.2 (hlt 0 (Nat.zero_lt_succ m))
    have hT_bound : dist (T x_end) (T x) ≤ (lam 0 + S) * d₀ := by
      rw [dist_comm x_end x] at hT_lip
      exact hT_lip.trans hdisp
    have hcomb : (1 + S) * d_end ≤
        (1 - lam 0) * dist (T x_end) x + lam 0 * ((lam 0 + S) * d₀) +
          (P - 1 - S) * (d₀ - d_end) := by
      nlinarith [(hlam 0).1]
    have hmul : ((1 + (lam 0 + S)) * d₀ - dist (T x_end) x) * (1 - lam 0) ≤ P * (d₀ - d_end) := by
      nlinarith
    have hdiv := (le_div_iff₀ hpos0).2 hmul
    rw [div_eq_mul_inv, mul_assoc] at hdiv
    linarith [show P * ((1 - lam 0)⁻¹ * (d₀ - d_end)) = P * (1 - lam 0)⁻¹ * (d₀ - d_end) by ring]

/-- **Goebel--Kirk Fundamental Inequality**: for any `i, n : ℕ`, if `lam s ∈ [0, 1)` for
`i ≤ s < i + n`, then
`(1 + ∑ s ∈ Ico i (i + n), lam s) * dist x_i (T x_i) ≤ dist (T x_{i + n}) x_i +
  (∏ s ∈ Ico i (i + n), (1 - lam s)⁻¹) * (dist x_i (T x_i) - dist x_{i + n} (T x_{i + n}))`. -/
theorem one_add_sum_mul_dist_mannIterate_le (σ : ConicalBicombing X) {C : Set X}
    (hC : σ.IsConvex C) {T : X → X} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1) {x : X} (hx : x ∈ C) (i n : ℕ)
    (hlt : ∀ s ∈ Finset.Ico i (i + n), lam s < 1) :
    (1 + ∑ s ∈ Finset.Ico i (i + n), lam s) *
        dist (mannIterate σ T lam x i) (T (mannIterate σ T lam x i)) ≤
      dist (T (mannIterate σ T lam x (i + n))) (mannIterate σ T lam x i) +
        (∏ s ∈ Finset.Ico i (i + n), (1 - lam s)⁻¹) *
          (dist (mannIterate σ T lam x i) (T (mannIterate σ T lam x i)) -
            dist (mannIterate σ T lam x (i + n)) (T (mannIterate σ T lam x (i + n)))) := by
  have hxi : mannIterate σ T lam x i ∈ C := mannIterate_mem σ hC hMaps hlam hx i
  have hbase := one_add_sum_range_mul_dist_le σ hC hMaps hLip n hxi (fun k ↦ hlam (i + k))
    (fun k hk ↦ hlt (i + k) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
  rw [← mannIterate_add σ T lam x i n] at hbase
  have hsum : ∑ k ∈ Finset.range n, lam (i + k) = ∑ s ∈ Finset.Ico i (i + n), lam s := by
    simpa [Nat.add_comm] using (Finset.sum_Ico_eq_sum_range lam i (i + n)).symm
  have hprod : ∏ k ∈ Finset.range n, (1 - lam (i + k))⁻¹ =
      ∏ s ∈ Finset.Ico i (i + n), (1 - lam s)⁻¹ := by
    simpa [Nat.add_comm] using
      (Finset.prod_Ico_eq_prod_range (fun s ↦ (1 - lam s)⁻¹) i (i + n)).symm
  rwa [hsum, hprod] at hbase

private lemma prod_inv_one_sub_le_exp (s : Finset ℕ) {lam : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlam0 : ∀ k ∈ s, 0 ≤ lam k) (hlam1 : ∀ k ∈ s, c ≤ 1 - lam k) :
    ∏ k ∈ s, (1 - lam k)⁻¹ ≤ Real.exp (c⁻¹ * ∑ k ∈ s, lam k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha0 : 0 ≤ lam a := hlam0 a (Finset.mem_insert_self a t)
    have ha1 : c ≤ 1 - lam a := hlam1 a (Finset.mem_insert_self a t)
    have hpos : 0 < 1 - lam a := hc.trans_le ha1
    have hstep : (1 - lam a)⁻¹ ≤ Real.exp (c⁻¹ * lam a) := by
      have h1 : (1 - lam a)⁻¹ = lam a / (1 - lam a) + 1 := by field_simp [hpos.ne']; ring
      have h2 : lam a / (1 - lam a) ≤ c⁻¹ * lam a := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hc ha1) ha0
      calc
        (1 - lam a)⁻¹ = lam a / (1 - lam a) + 1 := h1
        _ ≤ Real.exp (lam a / (1 - lam a)) := Real.add_one_le_exp _
        _ ≤ Real.exp (c⁻¹ * lam a) := Real.exp_le_exp.2 h2
    have iht := ih (fun k hk ↦ hlam0 k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hlam1 k (Finset.mem_insert_of_mem hk))
    rw [Finset.prod_insert hat, Finset.sum_insert hat, mul_add, Real.exp_add]
    exact mul_le_mul hstep iht (Finset.prod_nonneg fun k hk ↦ inv_nonneg.2
      (hc.le.trans (hlam1 k (Finset.mem_insert_of_mem hk)))) (Real.exp_pos _).le

private lemma exists_minimal_sum_block {lam : ℕ → ℝ} (hlam_hi : ∀ k, lam k ≤ 1) (i : ℕ) {B : ℝ}
    (hB : 0 ≤ B) {N_max : ℕ} (hsum_max : B ≤ ∑ s ∈ Finset.Ico i (i + N_max), lam s) :
    ∃ m : ℕ, m ≤ N_max ∧
      B ≤ ∑ s ∈ Finset.Ico i (i + m), lam s ∧
      ∑ s ∈ Finset.Ico i (i + m), lam s ≤ B + 1 := by
  classical
  have hex : ∃ m : ℕ, m ≤ N_max ∧ B ≤ ∑ s ∈ Finset.Ico i (i + m), lam s :=
    ⟨N_max, le_rfl, hsum_max⟩
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  refine ⟨m, hm_spec.1, hm_spec.2, ?_⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0]
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
    linarith
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hnot := Nat.find_min hex (hr ▸ Nat.lt_succ_self r)
    have hlt_B : ∑ s ∈ Finset.Ico i (i + r), lam s < B := by
      by_contra hge
      exact hnot ⟨by omega, not_lt.1 hge⟩
    rw [hr, show i + (r + 1) = (i + r) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : i ≤ i + r)]
    linarith [hlam_hi (i + r)]

/-- Kohlenbach--Leuștean exponential rate bound
`ishikawaExpRate d K M = K * M * ⌈2 * d * exp (K * (M + 1))⌉`. -/
noncomputable def ishikawaExpRate (d : ℝ) (K M : ℕ) : ℕ :=
  K * M * Nat.ceil (2 * d * Real.exp ((K : ℝ) * ((M : ℝ) + 1)))

/-- Definitional equality for `PaperLib.UniformHyperbolic.ishikawaExpRate`. -/
theorem ishikawaExpRate_def (d : ℝ) (K M : ℕ) :
    ishikawaExpRate d K M = K * M * Nat.ceil (2 * d * Real.exp ((K : ℝ) * ((M : ℝ) + 1))) := by
  rw [ishikawaExpRate]

/-- **Kohlenbach--Leuștean Quantitative Asymptotic Regularity Bound**:
if `C` is nonempty, `σ`-convex, and bounded with `Metric.diam C ≤ d`, `K ≥ 2`,
`lam n ∈ [1 / K, 1 - 1 / K]` for all `n`, `ε > 0`, and `(M : ℝ) ≥ (1 + 2 * d) / ε`, then for every
`x ∈ C` and every `n ≥ ishikawaExpRate d K M`, `dist x_n (T x_n) < ε`. -/
theorem dist_mannIterate_lt_of_ge_ishikawaExpRate {Y : Type*} [MetricSpace Y]
    (σ : ConicalBicombing Y) {C : Set Y} (hC : σ.IsConvex C) (hBdd : Bornology.IsBounded C)
    {T : Y → Y} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C) {K : ℕ} (hK : 2 ≤ K)
    {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc ((K : ℝ)⁻¹) (1 - (K : ℝ)⁻¹)) {d ε : ℝ}
    (hd : Metric.diam C ≤ d) (hε : 0 < ε) {M : ℕ} (hM : (1 + 2 * d) / ε ≤ (M : ℝ)) {x : Y}
    (hx : x ∈ C) {n : ℕ} (hn : ishikawaExpRate d K M ≤ n) :
    dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) < ε := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_inv_pos : (0 : ℝ) < (K : ℝ)⁻¹ := inv_pos.2 hK_pos
  have hlam01 : ∀ k, lam k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨hK_inv_pos.le.trans (hlam k).1, (hlam k).2.trans (sub_le_self 1 hK_inv_pos.le)⟩
  have hd_nn : 0 ≤ d := Metric.diam_nonneg.trans hd
  rcases hd_nn.eq_or_lt with rfl | hd_pos
  · have hxn : mannIterate σ T lam x n ∈ C := mannIterate_mem σ hC hMaps hlam01 hx n
    have hd0 : dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) ≤ 0 :=
      (Metric.dist_le_diam_of_mem hBdd hxn (hMaps hxn)).trans hd
    exact hd0.trans_lt hε
  · by_contra hge
    have hε_le : ε ≤ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) := not_lt.1 hge
    have hanti := antitone_dist_mannIterate_apply σ hC hMaps hLip hlam01 hx
    let E_exp : ℝ := Real.exp ((K : ℝ) * ((M : ℝ) + 1))
    have hE_pos : 0 < E_exp := Real.exp_pos _
    let L : ℕ := Nat.ceil (2 * d * E_exp)
    -- Construct L consecutive minimal blocks
    have hstep_drop : ∀ i : ℕ, ∃ m : ℕ, m ≤ K * M ∧
        (i + m ≤ n →
          E_exp⁻¹ ≤
            dist (mannIterate σ T lam x i) (T (mannIterate σ T lam x i)) -
              dist (mannIterate σ T lam x (i + m)) (T (mannIterate σ T lam x (i + m)))) := by
      intro i
      have hsum_KM : (M : ℝ) ≤ ∑ s ∈ Finset.Ico i (i + K * M), lam s := by
        calc
          (M : ℝ) = ((K * M : ℕ) : ℝ) * (K : ℝ)⁻¹ := by push_cast; field_simp [hK_pos.ne']
          _ = ∑ _s ∈ Finset.Ico i (i + K * M), (K : ℝ)⁻¹ := by simp
          _ ≤ ∑ s ∈ Finset.Ico i (i + K * M), lam s :=
              Finset.sum_le_sum fun s _ ↦ (hlam s).1
      obtain ⟨m, hm_le, hm_lo, hm_hi⟩ :=
        exists_minimal_sum_block (fun k ↦ (hlam01 k).2) i (Nat.cast_nonneg M) hsum_KM
      refine ⟨m, hm_le, fun him ↦ ?_⟩
      have hgk := one_add_sum_mul_dist_mannIterate_le σ hC hMaps hLip hlam01 hx i m
        (fun s _ ↦ (hlam s).2.trans_lt (sub_lt_self 1 hK_inv_pos))
      have hprod : ∏ s ∈ Finset.Ico i (i + m), (1 - lam s)⁻¹ ≤ E_exp := by
        have hp :=
          prod_inv_one_sub_le_exp (Finset.Ico i (i + m)) hK_inv_pos (fun s _ ↦ (hlam01 s).1)
          (fun s _ ↦ by linarith [(hlam s).2])
        rw [inv_inv] at hp
        exact hp.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hm_hi hK_pos.le))
      have hxi : mannIterate σ T lam x i ∈ C := mannIterate_mem σ hC hMaps hlam01 hx i
      have hxim : mannIterate σ T lam x (i + m) ∈ C := mannIterate_mem σ hC hMaps hlam01 hx (i + m)
      have hdiam_le : dist (T (mannIterate σ T lam x (i + m))) (mannIterate σ T lam x i) ≤ d :=
        (Metric.dist_le_diam_of_mem hBdd (hMaps hxim) hxi).trans hd
      have hdi_ge : ε ≤ dist (mannIterate σ T lam x i) (T (mannIterate σ T lam x i)) :=
        hε_le.trans (hanti (him.trans' (Nat.le_add_right i m)))
      have hdiff_nn : 0 ≤ dist (mannIterate σ T lam x i) (T (mannIterate σ T lam x i)) -
          dist (mannIterate σ T lam x (i + m)) (T (mannIterate σ T lam x (i + m))) := by
        linarith [hanti (Nat.le_add_right i m)]
      have hM_mul : 1 + 2 * d ≤ (M : ℝ) * ε := (div_le_iff₀ hε).1 hM
      have hlhs : 1 + d < (1 + ∑ s ∈ Finset.Ico i (i + m), lam s) *
          dist (mannIterate σ T lam x i) (T (mannIterate σ T lam x i)) - d := by
        have h1 : (1 + (M : ℝ)) * ε ≤ (1 + ∑ s ∈ Finset.Ico i (i + m), lam s) *
            dist (mannIterate σ T lam x i) (T (mannIterate σ T lam x i)) :=
          mul_le_mul (by linarith) hdi_ge hε.le (by linarith [Nat.cast_nonneg (α := ℝ) M])
        nlinarith
      have hrhs : E_exp * (dist (mannIterate σ T lam x i) (T (mannIterate σ T lam x i)) -
          dist (mannIterate σ T lam x (i + m)) (T (mannIterate σ T lam x (i + m)))) ≥ 1 := by
        nlinarith [mul_le_mul_of_nonneg_right hprod hdiff_nn]
      exact (inv_le_iff_one_le_mul₀' hE_pos).2 hrhs
    -- Iterate L times
    have hiter : ∀ r ≤ L, ∃ idx : ℕ, idx ≤ r * (K * M) ∧
        (r : ℝ) * E_exp⁻¹ ≤
          dist x (T x) - dist (mannIterate σ T lam x idx) (T (mannIterate σ T lam x idx)) := by
      intro r hrL
      induction r with
      | zero => exact ⟨0, by simp, by simp⟩
      | succ r ihr =>
        obtain ⟨idx, hidx_le, hidx_drop⟩ := ihr (Nat.le_of_succ_le hrL)
        obtain ⟨m, hm_le, hm_drop⟩ := hstep_drop idx
        have hidx_m : idx + m ≤ (r + 1) * (K * M) := by
          calc
            idx + m ≤ r * (K * M) + K * M := Nat.add_le_add hidx_le hm_le
            _ = (r + 1) * (K * M) := by ring
        refine ⟨idx + m, hidx_m, ?_⟩
        · have him_n : idx + m ≤ n := by
            calc
              idx + m ≤ (r + 1) * (K * M) := hidx_m
              _ ≤ L * (K * M) := Nat.mul_le_mul_right (K * M) hrL
              _ = ishikawaExpRate d K M := by rw [ishikawaExpRate_def]; ring
              _ ≤ n := hn
          have hd_step := hm_drop him_n
          push_cast
          linarith
    obtain ⟨idx, _, htot⟩ := hiter L le_rfl
    have hd0_le : dist x (T x) ≤ d := (Metric.dist_le_diam_of_mem hBdd hx (hMaps hx)).trans hd
    have hL_ge : 2 * d * E_exp ≤ (L : ℝ) := Nat.le_ceil _
    have h2d : 2 * d ≤ (L : ℝ) * E_exp⁻¹ := by
      calc
        2 * d = (2 * d * E_exp) * E_exp⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hE_pos.ne', mul_one]
        _ ≤ (L : ℝ) * E_exp⁻¹ := mul_le_mul_of_nonneg_right hL_ge (inv_nonneg.2 hE_pos.le)
    linarith [dist_nonneg (x := mannIterate σ T lam x idx) (y := T (mannIterate σ T lam x idx))]

/-- Under `lam n ∈ [1 / K, 1 - 1 / K]` (`K ≥ 2`) on a bounded `σ`-convex subset `C`, every
nonexpansive self-map `T : C → C` is `lam`-asymptotically regular. -/
theorem isMannAsymptoticallyRegularOn_of_mem_Icc_inv {Y : Type*} [MetricSpace Y]
    (σ : ConicalBicombing Y) {C : Set Y} (hC : σ.IsConvex C) (hBdd : Bornology.IsBounded C)
    {T : Y → Y} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C) {K : ℕ} (hK : 2 ≤ K)
    {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc ((K : ℝ)⁻¹) (1 - (K : ℝ)⁻¹)) :
    IsMannAsymptoticallyRegularOn σ C T lam := by
  intro x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℕ := Nat.ceil ((1 + 2 * Metric.diam C) / ε)
  refine ⟨ishikawaExpRate (Metric.diam C) K M, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact dist_mannIterate_lt_of_ge_ishikawaExpRate σ hC hBdd hMaps hLip hK hlam le_rfl hε
    (Nat.le_ceil _) hx hn

/-- **Goebel--Kirk Approximate Fixed-Point Theorem**:
every nonexpansive self-map `T : C → C` of a nonempty bounded `σ`-convex subset `C` of a metric
space with conical bicombing `σ` admits `δ`-approximate fixed points in `C` for every `δ > 0`. -/
theorem exists_dist_apply_lt_of_isBounded {Y : Type*} [MetricSpace Y] (σ : ConicalBicombing Y)
    {C : Set Y} (hCne : C.Nonempty) (hC : σ.IsConvex C) (hBdd : Bornology.IsBounded C)
    {T : Y → Y} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ C, dist y (T y) < δ := by
  obtain ⟨x, hx⟩ := hCne
  let M : ℕ := Nat.ceil ((1 + 2 * Metric.diam C) / δ)
  let N : ℕ := ishikawaExpRate (Metric.diam C) 2 M
  have hlam : ∀ n : ℕ, (1 / 2 : ℝ) ∈ Icc ((2 : ℕ)⁻¹ : ℝ) (1 - ((2 : ℕ)⁻¹ : ℝ)) :=
    fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hlam01 : ∀ n : ℕ, (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨mannIterate σ T (fun _ ↦ (1 / 2 : ℝ)) x N,
    mannIterate_mem σ hC hMaps hlam01 hx N, ?_⟩
  exact dist_mannIterate_lt_of_ge_ishikawaExpRate σ hC hBdd hMaps hLip (le_refl 2) hlam le_rfl hδ
    (Nat.le_ceil _) hx le_rfl

/-- **Ishikawa's Asymptotic Regularity Theorem in Conical-Bicombing Spaces**:
if `C` is bounded and `σ`-convex, `T : C → C` is nonexpansive, `lam n ∈ [0, 1]` is not summable
(`∑ lam_n = +∞`), and `∃ κ > 0, ∀ᶠ n in atTop, lam n ≤ 1 - κ`, then `T` is `lam`-asymptotically
regular on `C`. -/
theorem isMannAsymptoticallyRegularOn_of_not_summable {Y : Type*} [MetricSpace Y]
    (σ : ConicalBicombing Y) {C : Set Y} (hC : σ.IsConvex C) (hBdd : Bornology.IsBounded C)
    {T : Y → Y} (hMaps : MapsTo T C C) (hLip : LipschitzOnWith 1 T C) {lam : ℕ → ℝ}
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hdiv : ¬ Summable lam) {κ : ℝ} (hκ : 0 < κ)
    (hhi : ∀ᶠ n in atTop, lam n ≤ 1 - κ) :
    IsMannAsymptoticallyRegularOn σ C T lam := by
  intro x hx
  have hanti := antitone_dist_mannIterate_apply σ hC hMaps hLip hlam hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hge_all : ∀ n : ℕ, ε ≤ dist (mannIterate σ T lam x n) (T (mannIterate σ T lam x n)) := by
    intro n
    obtain ⟨m, hmn, hm⟩ := hnot n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hm
    exact hm.trans (hanti hmn)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hhi
  let d : ℝ := Metric.diam C + 1
  have hd_pos : 0 < d := by linarith [Metric.diam_nonneg (s := C)]
  let B : ℝ := (1 + 2 * d) / ε
  have hB_nn : 0 ≤ B := by positivity
  let E_exp : ℝ := Real.exp (κ⁻¹ * (B + 1))
  have hE_pos : 0 < E_exp := Real.exp_pos _
  let R : ℕ := Nat.ceil (2 * d * E_exp)
  have htail_unbdd : ∀ i : ℕ, ∃ N_max : ℕ, B ≤ ∑ s ∈ Finset.Ico i (i + N_max), lam s := by
    intro i
    by_contra hbdd
    push Not at hbdd
    have hsum_tail : Summable (fun k ↦ lam (k + i)) :=
      summable_of_sum_range_le (fun k ↦ (hlam (k + i)).1) fun N ↦ by
        have h1 := (hbdd N).le
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h1
        refine le_trans (Finset.sum_congr rfl fun k _ ↦ ?_).le h1
        rw [Nat.add_comm]
    exact hdiv ((summable_nat_add_iff i).1 hsum_tail)
  have hstep : ∀ i ≥ N₀, ∃ m : ℕ,
      E_exp⁻¹ ≤
        dist (mannIterate σ T lam x i) (T (mannIterate σ T lam x i)) -
          dist (mannIterate σ T lam x (i + m)) (T (mannIterate σ T lam x (i + m))) := by
    intro i hi
    obtain ⟨N_max, hN_max⟩ := htail_unbdd i
    obtain ⟨m, _, hm_lo, hm_hi⟩ :=
      exists_minimal_sum_block (fun k ↦ (hlam k).2) i hB_nn hN_max
    refine ⟨m, ?_⟩
    have hgk := one_add_sum_mul_dist_mannIterate_le σ hC hMaps hLip hlam hx i m fun s hs ↦ by
      have hsi : N₀ ≤ s := hi.trans (Finset.mem_Ico.1 hs).1
      exact (hN₀ s hsi).trans_lt (sub_lt_self 1 hκ)
    have hprod : ∏ s ∈ Finset.Ico i (i + m), (1 - lam s)⁻¹ ≤ E_exp := by
      have hp := prod_inv_one_sub_le_exp (Finset.Ico i (i + m)) hκ
        (fun s _ ↦ (hlam s).1) fun s hs ↦ by
        have hsi : N₀ ≤ s := hi.trans (Finset.mem_Ico.1 hs).1
        linarith [hN₀ s hsi]
      exact hp.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hm_hi (inv_nonneg.2 hκ.le)))
    have hxi : mannIterate σ T lam x i ∈ C := mannIterate_mem σ hC hMaps hlam hx i
    have hxim : mannIterate σ T lam x (i + m) ∈ C := mannIterate_mem σ hC hMaps hlam hx (i + m)
    have hdiam_le : dist (T (mannIterate σ T lam x (i + m))) (mannIterate σ T lam x i) ≤ d :=
      (Metric.dist_le_diam_of_mem hBdd (hMaps hxim) hxi).trans (by dsimp [d]; linarith)
    have hdi_ge := hge_all i
    have hdiff_nn : 0 ≤ dist (mannIterate σ T lam x i) (T (mannIterate σ T lam x i)) -
        dist (mannIterate σ T lam x (i + m)) (T (mannIterate σ T lam x (i + m))) := by
      linarith [hanti (Nat.le_add_right i m)]
    have hB_mul : B * ε = 1 + 2 * d := div_mul_cancel₀ _ hε.ne'
    have hlhs : (1 + B) * ε ≤ (1 + ∑ s ∈ Finset.Ico i (i + m), lam s) *
        dist (mannIterate σ T lam x i) (T (mannIterate σ T lam x i)) :=
      mul_le_mul (by linarith) hdi_ge hε.le (by linarith)
    have hrhs : 1 ≤ E_exp * (dist (mannIterate σ T lam x i) (T (mannIterate σ T lam x i)) -
        dist (mannIterate σ T lam x (i + m)) (T (mannIterate σ T lam x (i + m)))) := by
      nlinarith [mul_le_mul_of_nonneg_right hprod hdiff_nn]
    exact (inv_le_iff_one_le_mul₀' hE_pos).2 hrhs
  have hiter : ∀ r : ℕ, ∃ idx ≥ N₀,
      (r : ℝ) * E_exp⁻¹ ≤
        dist (mannIterate σ T lam x N₀) (T (mannIterate σ T lam x N₀)) -
          dist (mannIterate σ T lam x idx) (T (mannIterate σ T lam x idx)) := by
    intro r
    induction r with
    | zero => exact ⟨N₀, le_rfl, by simp⟩
    | succ r ihr =>
      obtain ⟨idx, hidx_ge, hidx_drop⟩ := ihr
      obtain ⟨m, hm_drop⟩ := hstep idx hidx_ge
      exact ⟨idx + m, hidx_ge.trans (Nat.le_add_right idx m), by push_cast; linarith⟩
  obtain ⟨idx, _, htot⟩ := hiter R
  have hxN0 : mannIterate σ T lam x N₀ ∈ C := mannIterate_mem σ hC hMaps hlam hx N₀
  have hdN0 : dist (mannIterate σ T lam x N₀) (T (mannIterate σ T lam x N₀)) ≤ d :=
    (Metric.dist_le_diam_of_mem hBdd hxN0 (hMaps hxN0)).trans (by dsimp [d]; linarith)
  have hR_ge : 2 * d * E_exp ≤ (R : ℝ) := Nat.le_ceil _
  have h2d : 2 * d ≤ (R : ℝ) * E_exp⁻¹ := by
    calc
      2 * d = (2 * d * E_exp) * E_exp⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hE_pos.ne', mul_one]
      _ ≤ (R : ℝ) * E_exp⁻¹ := mul_le_mul_of_nonneg_right hR_ge (inv_nonneg.2 hE_pos.le)
  linarith [dist_nonneg (x := mannIterate σ T lam x idx) (y := T (mannIterate σ T lam x idx))]

end GoebelKirk

/-- **Ishikawa's Theorem on Real Normed Spaces**:
for any bounded convex subset `C` of a real normed space `E`, any nonexpansive self-map `T : C → C`,
and any `lam n ∈ [0, 1]` satisfying `¬ Summable lam` and `∃ b < 1, ∀ᶠ n in atTop, lam n ≤ b`,
`IsMannAsymptoticallyRegularOn (ConicalBicombing.ofNormedSpace E) C T lam` holds. -/
theorem tendsto_mannIterate_norm_sub_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C) (hBdd : Bornology.IsBounded C) {T : E → E}
    (hMaps : MapsTo T C C) (hT : IsNonexpansiveOn C T) {lam : ℕ → ℝ}
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hdiv : ¬ Summable lam) {b : ℝ} (hb : b < 1)
    (hhi : ∀ᶠ n in atTop, lam n ≤ b) :
    IsMannAsymptoticallyRegularOn (ConicalBicombing.ofNormedSpace E) C T lam :=
  isMannAsymptoticallyRegularOn_of_not_summable (ConicalBicombing.ofNormedSpace E)
    (ConicalBicombing.convex_iff_isConvex_ofNormedSpace.1 hC) hBdd hMaps
    (isNonexpansiveOn_iff_lipschitzOnWith_one.1 hT) hlam hdiv (sub_pos.2 hb)
    (hhi.mono fun _ hn ↦ by linarith)

end PaperLib.UniformHyperbolic

end
