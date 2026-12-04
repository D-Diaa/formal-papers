module

public import PaperLib.Analysis.PDE.EulerAlignment.Defs

import PaperLib.Analysis.PDE.EulerAlignment.Conservation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Kernel-Uniform Higher Derivative Bounds for Periodic Euler-Alignment Solutions

Kernel-uniform `C^N` spacetime derivative bounds on `[-T₁, T₁] × ℝ` for smooth `1`-periodic
solutions `(ρ, u)` of the one-dimensional Euler-alignment system, depending only on the smooth
`1`-periodic initial data `(ρ₀, u₀)`, the kernel `L¹` bound `Mψ`, the time horizon `T₁`, and
uniform `L^∞` bounds on `ρ`, the effective flux `G = u_x + ψ * ρ`, and `u`, under standard Lean
axioms.

## Main declarations

* `PDE.EulerAlignment.exists_uniform_iteratedFDeriv_bound`
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PDE.EulerAlignment

section MixedPartialDerivatives

/-- Mixed `(m, k)` spacetime partial derivative `∂_t^m ∂_x^k f(t, x)` of `f : ℝ × ℝ → ℝ`. -/
private noncomputable def partialDeriv (m k : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  iteratedDeriv m (fun τ ↦ iteratedDeriv k (fun y ↦ f (τ, y)) q.2) q.1

private lemma partialDeriv_zero_zero (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialDeriv 0 0 f q = f q := by
  simp only [partialDeriv, iteratedDeriv_zero]

private lemma hasDerivAt_time {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    HasDerivAt (fun τ ↦ f (τ, x)) (fderiv ℝ f (t, x) (1, 0)) t :=
  (((hf.differentiable (by simp)) (t, x)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_space {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    HasDerivAt (fun y ↦ f (t, y)) (fderiv ℝ f (t, x) (0, 1)) x :=
  (((hf.differentiable (by simp)) (t, x)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))

private lemma contDiff_deriv_time {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, q.2)) q.1) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, q.2)) q.1) =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)) (fderiv ℝ f q) := by
    ext q; exact (hasDerivAt_time hf q.1 q.2).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp
    (hf.fderiv_right (m := ∞) (by simp))

private lemma contDiff_deriv_space {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f (q.1, y)) q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f (q.1, y)) q.2) =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)) (fderiv ℝ f q) := by
    ext q; exact (hasDerivAt_space hf q.1 q.2).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp
    (hf.fderiv_right (m := ∞) (by simp))

private lemma contDiff_partialDeriv_zero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (partialDeriv 0 k f) := by
  induction k with
  | zero =>
    have heq : partialDeriv 0 0 f = f := funext fun q ↦ partialDeriv_zero_zero f q
    rwa [heq]
  | succ k ih =>
    have heq : partialDeriv 0 (k + 1) f =
        fun q : ℝ × ℝ ↦ deriv (fun y ↦ partialDeriv 0 k f (q.1, y)) q.2 := by
      ext q; simp only [partialDeriv, iteratedDeriv_zero, iteratedDeriv_succ]
    rw [heq]
    exact contDiff_deriv_space ih

private lemma contDiff_partialDeriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m k : ℕ) :
    ContDiff ℝ ∞ (partialDeriv m k f) := by
  induction m with
  | zero => exact contDiff_partialDeriv_zero hf k
  | succ m ih =>
    have heq : partialDeriv (m + 1) k f =
        fun q : ℝ × ℝ ↦ deriv (fun τ ↦ partialDeriv m k f (τ, q.2)) q.1 := by
      ext q; simp only [partialDeriv, iteratedDeriv_succ]
    rw [heq]
    exact contDiff_deriv_time ih

private lemma contDiff_slice_space {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ f (t, y)) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_slice_time {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    ContDiff ℝ ∞ (fun τ : ℝ ↦ f (τ, x)) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma periodic_partialDeriv_zero {f : ℝ × ℝ → ℝ}
    (hper : ∀ t, Periodic (fun x ↦ f (t, x)) 1) (k : ℕ) (t : ℝ) :
    Periodic (fun x ↦ partialDeriv 0 k f (t, x)) 1 := by
  induction k with
  | zero => simpa only [partialDeriv, iteratedDeriv_zero] using hper t
  | succ k ih =>
    have heq : (fun x ↦ partialDeriv 0 (k + 1) f (t, x)) =
        deriv (fun y ↦ partialDeriv 0 k f (t, y)) := by
      ext x; simp only [partialDeriv, iteratedDeriv_zero, iteratedDeriv_succ]
    rw [heq]
    exact periodic_deriv_of_periodic ih

private lemma periodic_partialDeriv {f : ℝ × ℝ → ℝ}
    (hper : ∀ t, Periodic (fun x ↦ f (t, x)) 1) (m k : ℕ) (t : ℝ) :
    Periodic (fun x ↦ partialDeriv m k f (t, x)) 1 := by
  intro x
  simp only [partialDeriv]
  congr 1
  ext τ
  exact periodic_partialDeriv_zero hper k τ x

private lemma deriv_time_space_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    deriv (fun τ ↦ deriv (fun y ↦ f (τ, y)) x) t =
      deriv (fun y ↦ deriv (fun τ ↦ f (τ, y)) t) x := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hdf_at := ((hdf.differentiable (by simp)) (t, x)).hasFDerivAt
  let L₁ := ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)
  let L₂ := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)
  have h1 : HasDerivAt (fun τ : ℝ ↦ (τ, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have h2 : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
  have hd_tx : HasDerivAt (fun τ ↦ deriv (fun y ↦ f (τ, y)) x)
      (fderiv ℝ (fderiv ℝ f) (t, x) (1, 0) (0, 1)) t := by
    have hcomp := (L₁.hasFDerivAt.comp (t, x) hdf_at).comp_hasDerivAt t h1
    exact hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ (hasDerivAt_space hf τ x).deriv)
  have hd_xt : HasDerivAt (fun y ↦ deriv (fun τ ↦ f (τ, y)) t)
      (fderiv ℝ (fderiv ℝ f) (t, x) (0, 1) (1, 0)) x := by
    have hcomp := (L₂.hasFDerivAt.comp (t, x) hdf_at).comp_hasDerivAt x h2
    exact hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (hasDerivAt_time hf t y).deriv)
  rw [hd_tx.deriv, hd_xt.deriv]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma partialDeriv_deriv_space (f : ℝ × ℝ → ℝ) (m k : ℕ) (q : ℝ × ℝ) :
    partialDeriv m k (fun p ↦ deriv (fun y ↦ f (p.1, y)) p.2) q =
      partialDeriv m (k + 1) f q := by
  simp only [partialDeriv, ← iteratedDeriv_succ']

private lemma partialDeriv_zero_deriv_time {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (t x : ℝ) :
    partialDeriv 0 k (fun p ↦ deriv (fun τ ↦ f (τ, p.2)) p.1) (t, x) =
      deriv (fun τ ↦ partialDeriv 0 k f (τ, x)) t := by
  induction k generalizing x with
  | zero => simp only [partialDeriv, iteratedDeriv_zero]
  | succ k ih =>
    have hstep1 : partialDeriv 0 (k + 1) (fun p ↦ deriv (fun τ ↦ f (τ, p.2)) p.1) (t, x) =
        deriv (fun y ↦ deriv (fun τ ↦ partialDeriv 0 k f (τ, y)) t) x := by
      simp only [partialDeriv, iteratedDeriv_zero, iteratedDeriv_succ]
      congr 1; ext y; exact ih y
    rw [hstep1, ← deriv_time_space_comm (contDiff_partialDeriv_zero hf k) t x]
    simp only [partialDeriv, iteratedDeriv_zero, iteratedDeriv_succ]

private lemma partialDeriv_deriv_time {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (m k : ℕ) (q : ℝ × ℝ) :
    partialDeriv m k (fun p ↦ deriv (fun τ ↦ f (τ, p.2)) p.1) q =
      partialDeriv (m + 1) k f q := by
  have hfun : (fun τ ↦ iteratedDeriv k (fun y ↦ deriv (fun s ↦ f (s, y)) τ) q.2) =
      deriv (fun τ ↦ iteratedDeriv k (fun y ↦ f (τ, y)) q.2) := by
    ext τ
    simpa only [partialDeriv, iteratedDeriv_zero] using partialDeriv_zero_deriv_time hf k τ q.2
  simp only [partialDeriv, hfun, ← iteratedDeriv_succ']

private lemma iteratedDeriv_congr_Icc {a b : ℝ} (hab : a < b) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (heq : ∀ t ∈ Icc a b, f₁ t = f₂ t) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDeriv n f₁ t = iteratedDeriv n f₂ t := by
  induction n generalizing t with
  | zero => simpa only [iteratedDeriv_zero] using heq t ht
  | succ n ih =>
    have hIoo : EqOn (iteratedDeriv (n + 1) f₁) (iteratedDeriv (n + 1) f₂) (Ioo a b) := by
      intro s hs
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with τ hτ
      exact ih hτ
    have hc1 : Continuous (iteratedDeriv (n + 1) f₁) :=
      (hf₁.continuous_iteratedDeriv (n + 1) (by simp))
    have hc2 : Continuous (iteratedDeriv (n + 1) f₂) :=
      (hf₂.continuous_iteratedDeriv (n + 1) (by simp))
    have hcl : t ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ht
    exact hIoo.closure hc1 hc2 hcl

private lemma partialDeriv_congr_slab {a b : ℝ} (hab : a < b) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (heq : ∀ t ∈ Icc a b, ∀ x : ℝ, f₁ (t, x) = f₂ (t, x))
    (m k : ℕ) {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    partialDeriv m k f₁ (t, x) = partialDeriv m k f₂ (t, x) := by
  have hg1 : ContDiff ℝ ∞ (fun τ ↦ partialDeriv 0 k f₁ (τ, x)) :=
    contDiff_slice_time (contDiff_partialDeriv_zero hf₁ k) x
  have hg2 : ContDiff ℝ ∞ (fun τ ↦ partialDeriv 0 k f₂ (τ, x)) :=
    contDiff_slice_time (contDiff_partialDeriv_zero hf₂ k) x
  have h0 : ∀ s ∈ Icc a b, partialDeriv 0 k f₁ (s, x) = partialDeriv 0 k f₂ (s, x) := by
    intro s hs
    simp only [partialDeriv, iteratedDeriv_zero]
    congr 1; ext y; exact heq s hs y
  simpa only [partialDeriv, iteratedDeriv_zero] using
    iteratedDeriv_congr_Icc hab hg1 hg2 h0 m ht

private lemma partialDeriv_add {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (m k : ℕ) (q : ℝ × ℝ) :
    partialDeriv m k (fun p ↦ f p + g p) q = partialDeriv m k f q + partialDeriv m k g q := by
  have hspace : ∀ τ : ℝ, iteratedDeriv k (fun y ↦ f (τ, y) + g (τ, y)) q.2 =
      iteratedDeriv k (fun y ↦ f (τ, y)) q.2 + iteratedDeriv k (fun y ↦ g (τ, y)) q.2 :=
    fun τ ↦ iteratedDeriv_add ((contDiff_slice_space hf τ).contDiffAt.of_le (by simp))
      ((contDiff_slice_space hg τ).contDiffAt.of_le (by simp))
  simp only [partialDeriv, hspace]
  exact iteratedDeriv_add
    ((contDiff_slice_time (contDiff_partialDeriv_zero hf k) q.2).contDiffAt.of_le (by simp))
    ((contDiff_slice_time (contDiff_partialDeriv_zero hg k) q.2).contDiffAt.of_le (by simp))

private lemma partialDeriv_neg (f : ℝ × ℝ → ℝ) (m k : ℕ) (q : ℝ × ℝ) :
    partialDeriv m k (fun p ↦ -f p) q = -partialDeriv m k f q := by
  have hspace : ∀ τ : ℝ, iteratedDeriv k (fun y ↦ -f (τ, y)) q.2 =
      -iteratedDeriv k (fun y ↦ f (τ, y)) q.2 :=
    fun τ ↦ iteratedDeriv_neg k (fun y ↦ f (τ, y)) q.2
  simp only [partialDeriv, hspace]
  exact iteratedDeriv_neg m _ q.1

private lemma partialDeriv_sub {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (m k : ℕ) (q : ℝ × ℝ) :
    partialDeriv m k (fun p ↦ f p - g p) q = partialDeriv m k f q - partialDeriv m k g q := by
  simpa only [sub_eq_add_neg, partialDeriv_neg] using partialDeriv_add hf hg.neg m k q

private lemma abs_partialDeriv_mul_le {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {m k : ℕ} {q : ℝ × ℝ} {B₁ B₂ : ℝ}
    (hB₁ : 0 ≤ B₁)
    (hf_bd : ∀ i ≤ m, ∀ j ≤ k, |partialDeriv i j f q| ≤ B₁)
    (hg_bd : ∀ i ≤ m, ∀ j ≤ k, |partialDeriv i j g q| ≤ B₂) :
    |partialDeriv m k (fun p ↦ f p * g p) q| ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ k * B₁ * B₂ := by
  have hspace : (fun τ ↦ iteratedDeriv k (fun y ↦ f (τ, y) * g (τ, y)) q.2) =
      fun τ ↦ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (partialDeriv 0 j f (τ, q.2) * partialDeriv 0 (k - j) g (τ, q.2)) := by
    ext τ
    change iteratedDeriv k ((fun y ↦ f (τ, y)) * (fun y ↦ g (τ, y))) q.2 = _
    have hmul := iteratedDeriv_mul (n := k) (x := q.2)
      ((contDiff_slice_space hf τ).contDiffAt.of_le (by simp))
      ((contDiff_slice_space hg τ).contDiffAt.of_le (by simp))
    simpa only [partialDeriv, iteratedDeriv_zero, mul_assoc] using hmul
  have hsum_cd : ∀ j ∈ Finset.range (k + 1), ContDiffAt ℝ m
      (fun τ ↦ (k.choose j : ℝ) *
        (partialDeriv 0 j f (τ, q.2) * partialDeriv 0 (k - j) g (τ, q.2))) q.1 := by
    intro j _
    exact (contDiffAt_const.mul
      (((contDiff_slice_time (contDiff_partialDeriv_zero hf j) q.2).mul
        (contDiff_slice_time (contDiff_partialDeriv_zero hg (k - j)) q.2)).contDiffAt.of_le
          (by simp)))
  have hexpand : partialDeriv m k (fun p ↦ f p * g p) q =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          partialDeriv i j f q * partialDeriv (m - i) (k - j) g q := by
    change iteratedDeriv m (fun τ ↦ iteratedDeriv k (fun y ↦ f (τ, y) * g (τ, y)) q.2) q.1 = _
    rw [hspace, show (fun τ ↦ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        (partialDeriv 0 j f (τ, q.2) * partialDeriv 0 (k - j) g (τ, q.2))) =
        ∑ j ∈ Finset.range (k + 1), fun τ ↦ (k.choose j : ℝ) *
          (partialDeriv 0 j f (τ, q.2) * partialDeriv 0 (k - j) g (τ, q.2)) by ext τ; simp,
      iteratedDeriv_sum hsum_cd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_const_mul_field]
    congr 1
    change iteratedDeriv m
      ((fun τ ↦ partialDeriv 0 j f (τ, q.2)) * (fun τ ↦ partialDeriv 0 (k - j) g (τ, q.2))) q.1 = _
    have hmul_t := iteratedDeriv_mul (n := m) (x := q.1)
      ((contDiff_slice_time (contDiff_partialDeriv_zero hf j) q.2).contDiffAt.of_le (by simp))
      ((contDiff_slice_time (contDiff_partialDeriv_zero hg (k - j)) q.2).contDiffAt.of_le (by simp))
    simpa only [partialDeriv, iteratedDeriv_zero] using hmul_t
  rw [hexpand]
  have hinner : ∀ j ∈ Finset.range (k + 1),
      |∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        partialDeriv i j f q * partialDeriv (m - i) (k - j) g q| ≤ (2 : ℝ) ^ m * (B₁ * B₂) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc _ ≤ ∑ i ∈ Finset.range (m + 1),
              |(m.choose i : ℝ) * partialDeriv i j f q * partialDeriv (m - i) (k - j) g q| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (B₁ * B₂) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hf_bd i him j hjk) (hg_bd (m - i) (Nat.sub_le _ _) (k - j)
                (Nat.sub_le _ _)) (abs_nonneg _) hB₁) (Nat.cast_nonneg _)
      _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (B₁ * B₂) := (Finset.sum_mul ..).symm
      _ = (2 : ℝ) ^ m * (B₁ * B₂) := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ ∑ j ∈ Finset.range (k + 1), |(k.choose j : ℝ) *
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              partialDeriv i j f q * partialDeriv (m - i) (k - j) g q| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ((2 : ℝ) ^ m * (B₁ * B₂)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hinner j hj) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * ((2 : ℝ) ^ m * (B₁ * B₂)) :=
          (Finset.sum_mul ..).symm
    _ = (2 : ℝ) ^ m * (2 : ℝ) ^ k * B₁ * B₂ := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring

private lemma norm_iteratedFDeriv_le_of_partialDeriv (N : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ {q : ℝ × ℝ} {M : ℝ}, 0 ≤ M →
      (∀ m k : ℕ, m + k = N → |partialDeriv m k f q| ≤ M) →
      ‖iteratedFDeriv ℝ N f q‖ ≤ (2 : ℝ) ^ N * M := by
  induction N with
  | zero =>
    intro f _ q M _ hbd
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul]
    simpa only [partialDeriv_zero_zero] using hbd 0 0 rfl
  | succ N ih =>
    intro f hf q M hM hbd
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    set w : ℝ × ℝ := v (Fin.last N)
    let L : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    have hcomp : (iteratedFDeriv ℝ (N + 1) f q) v =
        (iteratedFDeriv ℝ N (L ∘ fderiv ℝ f) q) (Fin.init v) := by
      have h1 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := f) (n := N) (x := q) v
      have h2 := L.iteratedFDeriv_comp_left (x := q)
        ((hf.fderiv_right (m := ∞) (by simp)).contDiffAt) (i := N) (by simp)
      have h3 := ContinuousMultilinearMap.ext_iff.mp h2 (Fin.init v)
      simpa only [L, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.apply_apply, h1] using h3.symm
    let ft : ℝ × ℝ → ℝ := fun p ↦ deriv (fun τ ↦ f (τ, p.2)) p.1
    let fx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ f (p.1, y)) p.2
    have hft_cd : ContDiff ℝ ∞ ft := contDiff_deriv_time hf
    have hfx_cd : ContDiff ℝ ∞ fx := contDiff_deriv_space hf
    have hL_eq : L ∘ fderiv ℝ f = (w.1 • ft) + (w.2 • fx) := by
      ext p
      simp only [Function.comp_apply, L, ContinuousLinearMap.apply_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, ft, fx]
      have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp
      conv_lhs => rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [(hasDerivAt_time hf p.1 p.2).deriv, (hasDerivAt_space hf p.1 p.2).deriv]
    have hsplit : iteratedFDeriv ℝ N (L ∘ fderiv ℝ f) q (Fin.init v) =
        w.1 * iteratedFDeriv ℝ N ft q (Fin.init v) +
          w.2 * iteratedFDeriv ℝ N fx q (Fin.init v) := by
      have h1 : ContDiffAt ℝ N (w.1 • ft) q := (hft_cd.const_smul w.1).contDiffAt.of_le (by simp)
      have h2 : ContDiffAt ℝ N (w.2 • fx) q := (hfx_cd.const_smul w.2).contDiffAt.of_le (by simp)
      rw [hL_eq, iteratedFDeriv_add_apply h1 h2]
      simp only [add_apply,
        iteratedFDeriv_const_smul_apply (hft_cd.contDiffAt.of_le (by simp)),
        iteratedFDeriv_const_smul_apply (hfx_cd.contDiffAt.of_le (by simp)),
        smul_apply, smul_eq_mul]
    have hft_norm : ‖iteratedFDeriv ℝ N ft q‖ ≤ (2 : ℝ) ^ N * M := by
      refine ih hft_cd hM fun m k hmk ↦ ?_
      rw [partialDeriv_deriv_time hf m k q]
      exact hbd (m + 1) k (by omega)
    have hfx_norm : ‖iteratedFDeriv ℝ N fx q‖ ≤ (2 : ℝ) ^ N * M := by
      refine ih hfx_cd hM fun m k hmk ↦ ?_
      rw [partialDeriv_deriv_space f m k q]
      exact hbd m (k + 1) (by omega)
    have hprod : ∏ i : Fin (N + 1), ‖v i‖ = (∏ i : Fin N, ‖Fin.init v i‖) * ‖w‖ := by
      rw [Fin.prod_univ_castSucc]; rfl
    have h1 : ‖w.1 * iteratedFDeriv ℝ N ft q (Fin.init v)‖ ≤
        ‖w‖ * ((2 : ℝ) ^ N * M * ∏ i : Fin N, ‖Fin.init v i‖) := by
      rw [norm_mul]
      refine mul_le_mul (norm_fst_le w) ?_ (norm_nonneg _) (norm_nonneg _)
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hft_norm (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    have h2 : ‖w.2 * iteratedFDeriv ℝ N fx q (Fin.init v)‖ ≤
        ‖w‖ * ((2 : ℝ) ^ N * M * ∏ i : Fin N, ‖Fin.init v i‖) := by
      rw [norm_mul]
      refine mul_le_mul (norm_snd_le w) ?_ (norm_nonneg _) (norm_nonneg _)
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hfx_norm (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    rw [hcomp, hsplit, hprod]
    calc ‖w.1 * iteratedFDeriv ℝ N ft q (Fin.init v) +
            w.2 * iteratedFDeriv ℝ N fx q (Fin.init v)‖
      _ ≤ ‖w.1 * iteratedFDeriv ℝ N ft q (Fin.init v)‖ +
            ‖w.2 * iteratedFDeriv ℝ N fx q (Fin.init v)‖ := norm_add_le _ _
      _ ≤ ‖w‖ * ((2 : ℝ) ^ N * M * ∏ i : Fin N, ‖Fin.init v i‖) +
            ‖w‖ * ((2 : ℝ) ^ N * M * ∏ i : Fin N, ‖Fin.init v i‖) := add_le_add h1 h2
      _ = (2 : ℝ) ^ (N + 1) * M * ((∏ i : Fin N, ‖Fin.init v i‖) * ‖w‖) := by
            rw [pow_succ]; ring

end MixedPartialDerivatives

section TorusConvEstimates

private lemma abs_torusConv_le {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    {Mψ B : ℝ} (hψ_bd : (∫ z : UnitAddCircle, |ψ z|) ≤ Mψ) (hB : 0 ≤ B)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bd : ∀ y : ℝ, |f y| ≤ B) (x : ℝ) :
    |torusConv ψ f x| ≤ Mψ * B := by
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hψ_i : IntervalIntegrable (fun y : ℝ ↦ |ψ (y : UnitAddCircle)|) volume (-1 / 2) (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    have hint := (UnitAddCircle.measurePreserving_mk (-1 / 2)).integrable_comp_of_integrable
      hψ_int.abs
    rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hint
  have hψ_eq : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |ψ (y : UnitAddCircle)|) =
      ∫ z : UnitAddCircle, |ψ z| := by
    have h := AddCircle.intervalIntegral_preimage (1 : ℝ) (-1 / 2) (fun z : UnitAddCircle ↦ |ψ z|)
    rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  have hnorm_int : IntervalIntegrable (fun y : ℝ ↦ ‖ψ (y : UnitAddCircle) * f (x - y)‖)
      volume (-1 / 2) (1 / 2) := by
    have heq : (fun y : ℝ ↦ ‖ψ (y : UnitAddCircle) * f (x - y)‖) =
        fun y : ℝ ↦ |ψ (y : UnitAddCircle)| * |f (x - y)| := by
      ext y; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [heq]
    exact hψ_i.mul_continuousOn
      (hf_cont.abs.comp (continuous_const.sub continuous_id)).continuousOn
  rw [torusConv_apply, ← Real.norm_eq_abs]
  calc ‖∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ (y : UnitAddCircle) * f (x - y)‖
    _ ≤ ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖ψ (y : UnitAddCircle) * f (x - y)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |ψ (y : UnitAddCircle)| * B := by
        refine intervalIntegral.integral_mono_on hle hnorm_int (hψ_i.mul_const B) fun y _ ↦ ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hf_bd (x - y)) (abs_nonneg _)
    _ = (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |ψ (y : UnitAddCircle)|) * B :=
        intervalIntegral.integral_mul_const B _
    _ = (∫ z : UnitAddCircle, |ψ z|) * B := by rw [hψ_eq]
    _ ≤ Mψ * B := mul_le_mul_of_nonneg_right hψ_bd hB

private lemma partialDeriv_zero_torusConv {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hF_per : ∀ t, Periodic (fun x ↦ F (t, x)) 1)
    (k : ℕ) (t x : ℝ) :
    partialDeriv 0 k (fun p ↦ torusConv ψ (fun y ↦ F (p.1, y)) p.2) (t, x) =
      torusConv ψ (fun y ↦ partialDeriv 0 k F (t, y)) x := by
  induction k generalizing x with
  | zero => simp only [partialDeriv, iteratedDeriv_zero]
  | succ k ih =>
    have hfun : (fun y ↦ partialDeriv 0 k (fun p ↦ torusConv ψ (fun z ↦ F (p.1, z)) p.2) (t, y)) =
        torusConv ψ (fun y ↦ partialDeriv 0 k F (t, y)) := funext fun y ↦ ih y
    have hcd1 : ContDiff ℝ 1 (fun y ↦ partialDeriv 0 k F (t, y)) :=
      (contDiff_slice_space (contDiff_partialDeriv_zero hF k) t).of_le (by simp)
    have hper : Periodic (fun y ↦ partialDeriv 0 k F (t, y)) 1 :=
      periodic_partialDeriv_zero hF_per k t
    have hstep : partialDeriv 0 (k + 1) (fun p ↦ torusConv ψ (fun z ↦ F (p.1, z)) p.2) (t, x) =
        deriv (fun y ↦ partialDeriv 0 k (fun p ↦ torusConv ψ (fun z ↦ F (p.1, z)) p.2) (t, y))
          x := by
      simp only [partialDeriv, iteratedDeriv_zero, iteratedDeriv_succ]
    rw [hstep, hfun, deriv_torusConv hψ hcd1 hper]
    congr 1; ext y; simp only [partialDeriv, iteratedDeriv_zero, iteratedDeriv_succ]

private lemma partialDeriv_torusConv {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hF_per : ∀ t, Periodic (fun x ↦ F (t, x)) 1)
    (m k : ℕ) (q : ℝ × ℝ) :
    partialDeriv m k (fun p ↦ torusConv ψ (fun y ↦ F (p.1, y)) p.2) q =
      torusConv ψ (fun y ↦ partialDeriv m k F (q.1, y)) q.2 := by
  rcases q with ⟨t, x⟩
  induction m generalizing t with
  | zero => exact partialDeriv_zero_torusConv hψ hF hF_per k t x
  | succ m ih =>
    have hstep : partialDeriv (m + 1) k (fun p ↦ torusConv ψ (fun y ↦ F (p.1, y)) p.2) (t, x) =
        deriv (fun τ ↦ torusConv ψ (fun y ↦ partialDeriv m k F (τ, y)) x) t := by
      simp only [partialDeriv, iteratedDeriv_succ]
      congr 1; ext τ; exact ih τ
    rw [hstep]
    have hcd1 : ContDiff ℝ 1 (partialDeriv m k F) :=
      (contDiff_partialDeriv hF m k).of_le (by simp)
    have hper : ∀ τ, Periodic (fun y ↦ partialDeriv m k F (τ, y)) 1 :=
      periodic_partialDeriv hF_per m k
    rw [(hasDerivAt_torusConv_time hψ hcd1 hper t x).deriv]
    congr 1; ext y; simp only [partialDeriv, iteratedDeriv_succ]

end TorusConvEstimates

section TransportMaximumPrinciple

private lemma nonneg_deriv_of_strict_max_left {y : ℝ → ℝ} {t₁ y' : ℝ}
    (ht₁ : 0 < t₁) (hy_eq : y t₁ = 0) (hy_lt : ∀ s ∈ Ico 0 t₁, y s < 0)
    (hderiv : HasDerivAt y y' t₁) : 0 ≤ y' := by
  have hslope : Tendsto (slope y t₁) (𝓝[<] t₁) (𝓝 y') :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left <|
      nhdsWithin_mono t₁ fun _ hs ↦ ne_of_lt hs
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsLT ht₁] with s hs
  simpa only [slope_def_field, hy_eq] using
    div_nonneg_of_nonpos (by linarith [hy_lt s ⟨hs.1.le, hs.2⟩]) (sub_neg.mpr hs.2).le

private lemma transport_gronwall_nonneg {T₁ C₀ A L : ℝ}
    (hT₁ : 0 < T₁) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hL : 0 ≤ L)
    {u r g : ℝ × ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) (hg : ContDiff ℝ ∞ g)
    (hr_per : ∀ t : ℝ, Periodic (fun x ↦ r (t, x)) 1)
    (hg_per : ∀ t : ℝ, Periodic (fun x ↦ g (t, x)) 1)
    (hinit : (⨆ x : ℝ, |r (0, x)|) + (⨆ x : ℝ, |g (0, x)|) ≤ C₀)
    (hr_est : ∀ t ∈ Icc 0 T₁, ∀ x : ℝ,
      |deriv (fun τ ↦ r (τ, x)) t + u (t, x) * deriv (fun y ↦ r (t, y)) x| ≤
        A + L * ((⨆ z : ℝ, |r (t, z)|) + (⨆ z : ℝ, |g (t, z)|)))
    (hg_est : ∀ t ∈ Icc 0 T₁, ∀ x : ℝ,
      |deriv (fun τ ↦ g (τ, x)) t + u (t, x) * deriv (fun y ↦ g (t, y)) x| ≤
        A + L * ((⨆ z : ℝ, |r (t, z)|) + (⨆ z : ℝ, |g (t, z)|))) :
    ∀ t ∈ Icc 0 T₁, ∀ x : ℝ,
      |r (t, x)| ≤ (C₀ + 2 * A * T₁) * Real.exp (2 * L * T₁) ∧
      |g (t, x)| ≤ (C₀ + 2 * A * T₁) * Real.exp (2 * L * T₁) := by
  have hbdd_r : ∀ t : ℝ, BddAbove (range fun x : ℝ ↦ |r (t, x)|) := fun t ↦
    bddAbove_range_of_continuous_periodic
      (hr.continuous.abs.comp (continuous_const.prodMk continuous_id)) ((hr_per t).comp abs)
  have hbdd_g : ∀ t : ℝ, BddAbove (range fun x : ℝ ↦ |g (t, x)|) := fun t ↦
    bddAbove_range_of_continuous_periodic
      (hg.continuous.abs.comp (continuous_const.prodMk continuous_id)) ((hg_per t).comp abs)
  have hbar : ∀ ε > 0, ∀ t ∈ Icc 0 T₁, ∀ x y : ℝ,
      |r (t, x)| + |g (t, y)| ≤ (C₀ + ε + (2 * A + ε) * t) * Real.exp (2 * L * t) := by
    intro ε hε
    let M : ℝ → ℝ := fun s ↦ (C₀ + ε + (2 * A + ε) * s) * Real.exp (2 * L * s)
    let F : ℝ × ℝ × ℝ → ℝ := fun q ↦ |r (q.1, q.2.1)| + |g (q.1, q.2.2)| - M q.1
    have hM_cont : Continuous M := by
      dsimp only [M]; fun_prop
    have hF_cont : Continuous F :=
      ((hr.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).abs.add
        (hg.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).abs).sub
        (hM_cont.comp continuous_fst)
    by_contra! hnot
    obtain ⟨t₀, ht₀, x₀, y₀, hgt⟩ := hnot
    let B : Set (ℝ × ℝ × ℝ) :=
      (Icc 0 T₁ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∩ F ⁻¹' Ici 0
    have hB_ne : B.Nonempty := by
      obtain ⟨x₀', hx₀'_mem, hx₀'_eq⟩ := (hr_per t₀).exists_mem_Ico₀ one_pos x₀
      obtain ⟨y₀', hy₀'_mem, hy₀'_eq⟩ := (hg_per t₀).exists_mem_Ico₀ one_pos y₀
      refine ⟨(t₀, x₀', y₀'), ⟨⟨ht₀,
        ⟨Ico_subset_Icc_self (by simpa [zero_add] using hx₀'_mem),
          Ico_subset_Icc_self (by simpa [zero_add] using hy₀'_mem)⟩⟩, ?_⟩⟩
      change 0 ≤ |r (t₀, x₀')| + |g (t₀, y₀')| - M t₀
      rw [← hx₀'_eq, ← hy₀'_eq]; linarith
    have hB_compact : IsCompact B :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
        (isClosed_Ici.preimage hF_cont)
    obtain ⟨q₁, hq₁_mem, hq₁_min⟩ := hB_compact.exists_isMinOn hB_ne continuousOn_fst
    let t₁ : ℝ := q₁.1; let x₁ : ℝ := q₁.2.1; let y₁ : ℝ := q₁.2.2
    have ht₁_mem : t₁ ∈ Icc 0 T₁ := hq₁_mem.1.1
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h0 ↦ by
      have h0_le : |r (0, x₁)| + |g (0, y₁)| ≤ C₀ :=
        (add_le_add (le_ciSup (hbdd_r 0) x₁) (le_ciSup (hbdd_g 0) y₁)).trans hinit
      have hM0 : M 0 = C₀ + ε := by simp [M]
      have hmem : 0 ≤ F (t₁, x₁, y₁) := hq₁_mem.2
      rw [← h0] at hmem
      dsimp only [F] at hmem; linarith
    have hF_neg_before : ∀ s ∈ Ico 0 t₁, ∀ x y : ℝ, F (s, x, y) < 0 := fun s hs x y ↦ by
      obtain ⟨x', hx'_mem, hx'_eq⟩ := (hr_per s).exists_mem_Ico₀ one_pos x
      obtain ⟨y', hy'_mem, hy'_eq⟩ := (hg_per s).exists_mem_Ico₀ one_pos y
      by_contra! hle
      have hmem : (s, x', y') ∈ B := ⟨⟨⟨hs.1, hs.2.le.trans ht₁_mem.2⟩,
        ⟨Ico_subset_Icc_self (by simpa [zero_add] using hx'_mem),
          Ico_subset_Icc_self (by simpa [zero_add] using hy'_mem)⟩⟩, by
        change 0 ≤ |r (s, x')| + |g (s, y')| - M s
        rw [← hx'_eq, ← hy'_eq]; exact hle⟩
      exact (hq₁_min hmem).not_gt hs.2
    have hF_t₁_le : ∀ x y : ℝ, F (t₁, x, y) ≤ 0 := fun x y ↦ by
      have htend : Tendsto (fun s ↦ F (s, x, y)) (𝓝[<] t₁) (𝓝 (F (t₁, x, y))) :=
        ((hF_cont.comp (continuous_id.prodMk continuous_const)).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs
      exact (hF_neg_before s ⟨hs.1.le, hs.2⟩ x y).le
    have hF_eq_zero : F (t₁, x₁, y₁) = 0 := le_antisymm (hF_t₁_le x₁ y₁) hq₁_mem.2
    have hY_le_M : (⨆ x : ℝ, |r (t₁, x)|) + (⨆ y : ℝ, |g (t₁, y)|) ≤ M t₁ := by
      have h1 : ∀ y : ℝ, (⨆ x : ℝ, |r (t₁, x)|) ≤ M t₁ - |g (t₁, y)| := fun y ↦
        ciSup_le fun x ↦ by have hxy := hF_t₁_le x y; dsimp only [F] at hxy; linarith
      have h2 : (⨆ y : ℝ, |g (t₁, y)|) ≤ M t₁ - (⨆ x : ℝ, |r (t₁, x)|) :=
        ciSup_le fun y ↦ by linarith [h1 y]
      linarith
    let σ₁ : ℝ := if 0 ≤ r (t₁, x₁) then 1 else -1
    let σ₂ : ℝ := if 0 ≤ g (t₁, y₁) then 1 else -1
    have hσ₁_ne : σ₁ ≠ 0 := by dsimp only [σ₁]; split_ifs <;> norm_num
    have hσ₂_ne : σ₂ ≠ 0 := by dsimp only [σ₂]; split_ifs <;> norm_num
    have hσ₁_eq : σ₁ * r (t₁, x₁) = |r (t₁, x₁)| := by
      dsimp only [σ₁]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hσ₂_eq : σ₂ * g (t₁, y₁) = |g (t₁, y₁)| := by
      dsimp only [σ₂]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hσ₁_le : ∀ z : ℝ, σ₁ * z ≤ |z| := fun z ↦ by
      dsimp only [σ₁]; split_ifs
      · rw [one_mul]; exact le_abs_self z
      · rw [neg_one_mul]; exact neg_le_abs z
    have hσ₂_le : ∀ z : ℝ, σ₂ * z ≤ |z| := fun z ↦ by
      dsimp only [σ₂]; split_ifs
      · rw [one_mul]; exact le_abs_self z
      · rw [neg_one_mul]; exact neg_le_abs z
    have hdr_x : deriv (fun x ↦ r (t₁, x)) x₁ = 0 := by
      have hmax : ∀ x : ℝ, σ₁ * r (t₁, x) ≤ σ₁ * r (t₁, x₁) := fun x ↦ by
        have h1 := hF_t₁_le x y₁
        dsimp only [F] at h1 hF_eq_zero
        linarith [hσ₁_le (r (t₁, x)), hσ₁_eq]
      have h0 := IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hmax)
      rw [deriv_const_mul σ₁ ((contDiff_slice_space hr t₁).differentiable (by simp) x₁),
        mul_eq_zero] at h0
      exact h0.resolve_left hσ₁_ne
    have hdg_y : deriv (fun y ↦ g (t₁, y)) y₁ = 0 := by
      have hmax : ∀ y : ℝ, σ₂ * g (t₁, y) ≤ σ₂ * g (t₁, y₁) := fun y ↦ by
        have h1 := hF_t₁_le x₁ y
        dsimp only [F] at h1 hF_eq_zero
        linarith [hσ₂_le (g (t₁, y)), hσ₂_eq]
      have h0 := IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hmax)
      rw [deriv_const_mul σ₂ ((contDiff_slice_space hg t₁).differentiable (by simp) y₁),
        mul_eq_zero] at h0
      exact h0.resolve_left hσ₂_ne
    have hM_deriv : HasDerivAt M
        ((2 * A + ε) * Real.exp (2 * L * t₁) + 2 * L * M t₁) t₁ := by
      have hlin : HasDerivAt (fun s ↦ C₀ + ε + (2 * A + ε) * s) (2 * A + ε) t₁ := by
        simpa only [mul_one] using ((hasDerivAt_id' t₁).const_mul (2 * A + ε)).const_add (C₀ + ε)
      have hexp : HasDerivAt (fun s ↦ Real.exp (2 * L * s))
          (2 * L * Real.exp (2 * L * t₁)) t₁ := by
        have h2 : HasDerivAt (fun s ↦ 2 * L * s) (2 * L) t₁ := by
          simpa only [mul_one] using (hasDerivAt_id' t₁).const_mul (2 * L)
        simpa only [mul_comm] using h2.exp
      exact (hlin.mul hexp).congr_deriv (by dsimp only [M]; ring)
    let Φ : ℝ → ℝ := fun s ↦ σ₁ * r (s, x₁) + σ₂ * g (s, y₁) - M s
    have hΦ_deriv : HasDerivAt Φ
        (σ₁ * deriv (fun τ ↦ r (τ, x₁)) t₁ + σ₂ * deriv (fun τ ↦ g (τ, y₁)) t₁ -
          ((2 * A + ε) * Real.exp (2 * L * t₁) + 2 * L * M t₁)) t₁ := by
      have hd1 := ((hasDerivAt_time hr t₁ x₁).differentiableAt.hasDerivAt).const_mul σ₁
      have hd2 := ((hasDerivAt_time hg t₁ y₁).differentiableAt.hasDerivAt).const_mul σ₂
      exact (hd1.add hd2).sub hM_deriv
    have hΦ_eq : Φ t₁ = 0 := by
      dsimp only [Φ, F] at hF_eq_zero ⊢; rw [hσ₁_eq, hσ₂_eq]; exact hF_eq_zero
    have hΦ_lt : ∀ s ∈ Ico 0 t₁, Φ s < 0 := fun s hs ↦ by
      have h1 := hF_neg_before s hs x₁ y₁
      dsimp only [Φ, F] at h1 ⊢
      linarith [hσ₁_le (r (s, x₁)), hσ₂_le (g (s, y₁))]
    have hΦ'_nn : 0 ≤ σ₁ * deriv (fun τ ↦ r (τ, x₁)) t₁ + σ₂ * deriv (fun τ ↦ g (τ, y₁)) t₁ -
        ((2 * A + ε) * Real.exp (2 * L * t₁) + 2 * L * M t₁) :=
      nonneg_deriv_of_strict_max_left ht₁_pos hΦ_eq hΦ_lt hΦ_deriv
    have hr_dt : |deriv (fun τ ↦ r (τ, x₁)) t₁| ≤ A + L * M t₁ := by
      have h1 := hr_est t₁ ht₁_mem x₁
      rw [hdr_x, mul_zero, add_zero] at h1
      linarith [mul_le_mul_of_nonneg_left hY_le_M hL]
    have hg_dt : |deriv (fun τ ↦ g (τ, y₁)) t₁| ≤ A + L * M t₁ := by
      have h1 := hg_est t₁ ht₁_mem y₁
      rw [hdg_y, mul_zero, add_zero] at h1
      linarith [mul_le_mul_of_nonneg_left hY_le_M hL]
    have hexp_ge : 1 ≤ Real.exp (2 * L * t₁) :=
      Real.one_le_exp (by nlinarith [ht₁_mem.1])
    have hterm_ge : 2 * A + ε ≤ (2 * A + ε) * Real.exp (2 * L * t₁) := by nlinarith
    linarith [hσ₁_le (deriv (fun τ ↦ r (τ, x₁)) t₁), hσ₂_le (deriv (fun τ ↦ g (τ, y₁)) t₁)]
  intro t ht x
  have hsum_le : |r (t, x)| + |g (t, x)| ≤ (C₀ + 2 * A * T₁) * Real.exp (2 * L * T₁) := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let K : ℝ := (1 + T₁) * Real.exp (2 * L * T₁)
    have hK_pos : 0 < K := by positivity
    let ε : ℝ := δ / K
    have hε : 0 < ε := div_pos hδ hK_pos
    have h1 := hbar ε hε t ht x x
    have h2 : (C₀ + ε + (2 * A + ε) * t) * Real.exp (2 * L * t) ≤
        (C₀ + ε + (2 * A + ε) * T₁) * Real.exp (2 * L * T₁) :=
      mul_le_mul (by nlinarith [ht.2]) (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
        (Real.exp_pos _).le (by positivity)
    have h3 : (C₀ + ε + (2 * A + ε) * T₁) * Real.exp (2 * L * T₁) =
        (C₀ + 2 * A * T₁) * Real.exp (2 * L * T₁) + ε * K := by
      dsimp only [K]; ring
    have hεK : ε * K = δ := div_mul_cancel₀ δ hK_pos.ne'
    linarith
  exact ⟨by linarith [abs_nonneg (g (t, x))], by linarith [abs_nonneg (r (t, x))]⟩

private lemma transport_gronwall_two_sided {T₁ C₀ A L : ℝ}
    (hT₁ : 0 < T₁) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hL : 0 ≤ L)
    {u r g : ℝ × ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) (hg : ContDiff ℝ ∞ g)
    (hr_per : ∀ t : ℝ, Periodic (fun x ↦ r (t, x)) 1)
    (hg_per : ∀ t : ℝ, Periodic (fun x ↦ g (t, x)) 1)
    (hinit : (⨆ x : ℝ, |r (0, x)|) + (⨆ x : ℝ, |g (0, x)|) ≤ C₀)
    (hr_est : ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
      |deriv (fun τ ↦ r (τ, x)) t + u (t, x) * deriv (fun y ↦ r (t, y)) x| ≤
        A + L * ((⨆ z : ℝ, |r (t, z)|) + (⨆ z : ℝ, |g (t, z)|)))
    (hg_est : ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
      |deriv (fun τ ↦ g (τ, x)) t + u (t, x) * deriv (fun y ↦ g (t, y)) x| ≤
        A + L * ((⨆ z : ℝ, |r (t, z)|) + (⨆ z : ℝ, |g (t, z)|))) :
    ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
      |r (t, x)| ≤ (C₀ + 2 * A * T₁) * Real.exp (2 * L * T₁) ∧
      |g (t, x)| ≤ (C₀ + 2 * A * T₁) * Real.exp (2 * L * T₁) := by
  intro t ht x
  rcases le_total 0 t with h0t | ht0
  · exact transport_gronwall_nonneg hT₁ hC₀ hA hL hr hg hr_per hg_per hinit
      (fun s hs y ↦ hr_est s ⟨by linarith [hs.1], hs.2⟩ y)
      (fun s hs y ↦ hg_est s ⟨by linarith [hs.1], hs.2⟩ y) t ⟨h0t, ht.2⟩ x
  · let r' : ℝ × ℝ → ℝ := fun q ↦ r (-q.1, q.2)
    let g' : ℝ × ℝ → ℝ := fun q ↦ g (-q.1, q.2)
    let u' : ℝ × ℝ → ℝ := fun q ↦ -u (-q.1, q.2)
    have hr' : ContDiff ℝ ∞ r' := hr.comp (contDiff_fst.neg.prodMk contDiff_snd)
    have hg' : ContDiff ℝ ∞ g' := hg.comp (contDiff_fst.neg.prodMk contDiff_snd)
    have hneg_dt : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ s y : ℝ,
        deriv (fun τ ↦ f (-τ, y)) s = -deriv (fun τ ↦ f (τ, y)) (-s) := fun hf s y ↦ by
      have hd := ((hasDerivAt_time hf (-s) y).differentiableAt.hasDerivAt).comp s (hasDerivAt_neg s)
      simpa only [Function.comp_def, mul_neg_one] using hd.deriv
    have hres := transport_gronwall_nonneg (u := u') hT₁ hC₀ hA hL hr' hg'
      (fun s ↦ hr_per (-s)) (fun s ↦ hg_per (-s))
      (by simpa only [r', g', neg_zero] using hinit)
      (fun s hs y ↦ by
        have h1 := hr_est (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ y
        dsimp only [r', g', u']
        rw [hneg_dt hr s y, show -deriv (fun τ ↦ r (τ, y)) (-s) +
          -u (-s, y) * deriv (fun z ↦ r (-s, z)) y =
          -(deriv (fun τ ↦ r (τ, y)) (-s) + u (-s, y) * deriv (fun z ↦ r (-s, z)) y) by ring,
          abs_neg]
        exact h1)
      (fun s hs y ↦ by
        have h1 := hg_est (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ y
        dsimp only [r', g', u']
        rw [hneg_dt hg s y, show -deriv (fun τ ↦ g (τ, y)) (-s) +
          -u (-s, y) * deriv (fun z ↦ g (-s, z)) y =
          -(deriv (fun τ ↦ g (τ, y)) (-s) + u (-s, y) * deriv (fun z ↦ g (-s, z)) y) by ring,
          abs_neg]
        exact h1)
      (-t) ⟨by linarith, by linarith [ht.1]⟩ x
    simpa only [r', g', neg_neg] using hres

end TransportMaximumPrinciple

section SpatialDerivativeInduction

private lemma effectiveFlux_pde_symm {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle)) {T₁ : ℝ} (hT₁ : 0 < T₁)
    {ρ u : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hu : ContDiff ℝ ∞ u)
    (hper : ∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1)
    (hpde : ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
      deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
      deriv (fun τ ↦ u (τ, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x =
        torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x) :
    let G : ℝ × ℝ → ℝ :=
      fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2
    ContDiff ℝ ∞ G ∧ (∀ t : ℝ, Periodic (fun x ↦ G (t, x)) 1) ∧
      ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
        deriv (fun τ ↦ G (τ, x)) t + deriv (fun y ↦ G (t, y) * u (t, y)) x = 0 := by
  intro G
  let ρs : ℝ × ℝ → ℝ := fun q ↦ ρ (q.1 - T₁, q.2)
  let us : ℝ × ℝ → ℝ := fun q ↦ u (q.1 - T₁, q.2)
  have hρs : ContDiff ℝ ∞ ρs := hρ.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hus : ContDiff ℝ ∞ us := hu.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hsol_s : IsSmoothPeriodicAlignmentSolOn ψ (fun x ↦ ρ (-T₁, x)) (fun x ↦ u (-T₁, x))
      (2 * T₁) ρs us := by
    refine isSmoothPeriodicAlignmentSolOn_iff.mpr ⟨by linarith, hρs, hus,
      fun s ↦ hper (s - T₁), fun x ↦ by simp [ρs, us], fun s hs x ↦ ?_⟩
    have hmem : s - T₁ ∈ Icc (-T₁) T₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdt_ρ : deriv (fun τ ↦ ρs (τ, x)) s = deriv (fun τ ↦ ρ (τ, x)) (s - T₁) :=
      deriv_comp_sub_const (fun τ ↦ ρ (τ, x)) T₁ s
    have hdt_u : deriv (fun τ ↦ us (τ, x)) s = deriv (fun τ ↦ u (τ, x)) (s - T₁) :=
      deriv_comp_sub_const (fun τ ↦ u (τ, x)) T₁ s
    rw [hdt_ρ, hdt_u]
    exact hpde (s - T₁) hmem x
  have heff := isSmoothPeriodicEffectiveSolOn_iff.mp (hsol_s.isSmoothPeriodicEffectiveSolOn hψ)
  have hG_eq : G = fun q ↦
      torusEffectiveFlux ψ (fun y ↦ ρs (q.1 + T₁, y)) (fun y ↦ us (q.1 + T₁, y)) q.2 := by
    ext q; simp [G, ρs, us]
  refine ⟨?_, fun t ↦ periodic_torusEffectiveFlux ψ (hper t).1 (hper t).2, fun t ht x ↦ ?_⟩
  · rw [hG_eq]
    exact heff.2.2.2.1.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  · have hs : t + T₁ ∈ Icc 0 (2 * T₁) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hflux := (heff.2.2.2.2.2.2 (t + T₁) hs x).2.1
    have hdt_G : deriv (fun τ ↦ torusEffectiveFlux ψ (fun y ↦ ρs (τ, y))
        (fun y ↦ us (τ, y)) x) (t + T₁) = deriv (fun τ ↦ G (τ, x)) t := by
      have hc := deriv_comp_add_const
        (fun τ ↦ torusEffectiveFlux ψ (fun y ↦ ρs (τ, y)) (fun y ↦ us (τ, y)) x) T₁ t
      simpa only [ρs, us, G, add_sub_cancel_right] using hc.symm
    have hmul_eq : (fun y ↦ us (t + T₁, y) *
        torusEffectiveFlux ψ (fun z ↦ ρs (t + T₁, z)) (fun z ↦ us (t + T₁, z)) y) =
        fun y ↦ G (t, y) * u (t, y) := by
      ext y; simp only [ρs, us, G, add_sub_cancel_right]; ring
    rwa [hdt_G, hmul_eq] at hflux

private lemma partialDeriv_zero_u_succ {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle))
    {ρ u : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hu : ContDiff ℝ ∞ u)
    (hρ_per : ∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1) (j : ℕ) (t x : ℝ) :
    let G : ℝ × ℝ → ℝ :=
      fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2
    partialDeriv 0 (j + 1) u (t, x) =
      partialDeriv 0 j G (t, x) - torusConv ψ (fun y ↦ partialDeriv 0 j ρ (t, y)) x := by
  intro G
  have hG_cd : ContDiff ℝ ∞ G := by
    have heq : G = fun q ↦
        deriv (fun y ↦ u (q.1, y)) q.2 + torusConv ψ (fun y ↦ ρ (q.1, y)) q.2 := by
      ext q; exact torusEffectiveFlux_apply _ _ _ _
    rw [heq]
    exact (contDiff_deriv_space hu).add (contDiff_torusConv_spacetime hψ hρ hρ_per)
  have hux : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ u (q.1, y)) q.2) =
      fun q ↦ G q - torusConv ψ (fun y ↦ ρ (q.1, y)) q.2 := by
    ext q; simp only [G, torusEffectiveFlux_apply]; ring
  rw [← partialDeriv_deriv_space u 0 j (t, x), hux,
    partialDeriv_sub hG_cd (contDiff_torusConv_spacetime hψ hρ hρ_per) 0 j (t, x),
    partialDeriv_zero_torusConv hψ hρ hρ_per j t x]

private lemma transport_rhs_bound_of_conservation {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ (volume : Measure UnitAddCircle))
    {Mψ T₁ B : ℝ} (hMψ : 0 ≤ Mψ) (hψ_bd : (∫ z : UnitAddCircle, |ψ z|) ≤ Mψ) (hB : 0 ≤ B)
    {ρ u f : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hρ_per : ∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1)
    (hu_per : ∀ t : ℝ, Periodic (fun x ↦ u (t, x)) 1)
    (hf_pde : ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
      deriv (fun τ ↦ f (τ, x)) t + deriv (fun y ↦ f (t, y) * u (t, y)) x = 0)
    (k : ℕ)
    (hf_prev : ∀ j ≤ k, ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ, |partialDeriv 0 j f (t, x)| ≤ B)
    (hρ_prev : ∀ j ≤ k, ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ, |partialDeriv 0 j ρ (t, x)| ≤ B)
    (hG_prev : ∀ j ≤ k, ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
      |partialDeriv 0 j
        (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2) (t, x)| ≤ B)
    {t : ℝ} (ht : t ∈ Icc (-T₁) T₁) (x : ℝ) :
    let G : ℝ × ℝ → ℝ :=
      fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2
    let Y : ℝ := (⨆ z : ℝ, |partialDeriv 0 (k + 1) ρ (t, z)|) +
      (⨆ z : ℝ, |partialDeriv 0 (k + 1) G (t, z)|)
    |partialDeriv 0 (k + 1) f (t, x)| ≤ Y →
    |deriv (fun τ ↦ partialDeriv 0 (k + 1) f (τ, x)) t +
      u (t, x) * deriv (fun y ↦ partialDeriv 0 (k + 1) f (t, y)) x| ≤
      (2 : ℝ) ^ (k + 2) * (1 + Mψ) * B ^ 2 + ((k + 3 : ℝ) * (1 + Mψ) * B) * Y := by
  intro G Y hfk_le_Y
  have hG_cd : ContDiff ℝ ∞ G := by
    have heq : G = fun q ↦
        deriv (fun y ↦ u (q.1, y)) q.2 + torusConv ψ (fun y ↦ ρ (q.1, y)) q.2 := by
      ext q; exact torusEffectiveFlux_apply _ _ _ _
    rw [heq]
    exact (contDiff_deriv_space hu).add (contDiff_torusConv_spacetime hψ hρ hρ_per)
  have hG_per : ∀ s : ℝ, Periodic (fun z ↦ G (s, z)) 1 :=
    fun s ↦ periodic_torusEffectiveFlux ψ (hρ_per s) (hu_per s)
  have hbdd_rk : BddAbove (range fun z : ℝ ↦ |partialDeriv 0 (k + 1) ρ (t, z)|) :=
    bddAbove_range_of_continuous_periodic
      ((contDiff_partialDeriv_zero hρ (k + 1)).continuous.abs.comp
        (continuous_const.prodMk continuous_id))
      ((periodic_partialDeriv_zero hρ_per (k + 1) t).comp abs)
  have hbdd_gk : BddAbove (range fun z : ℝ ↦ |partialDeriv 0 (k + 1) G (t, z)|) :=
    bddAbove_range_of_continuous_periodic
      ((contDiff_partialDeriv_zero hG_cd (k + 1)).continuous.abs.comp
        (continuous_const.prodMk continuous_id))
      ((periodic_partialDeriv_zero hG_per (k + 1) t).comp abs)
  have hsup_r_nn : 0 ≤ ⨆ z : ℝ, |partialDeriv 0 (k + 1) ρ (t, z)| :=
    le_ciSup_of_le hbdd_rk 0 (abs_nonneg _)
  have hsup_g_nn : 0 ≤ ⨆ z : ℝ, |partialDeriv 0 (k + 1) G (t, z)| :=
    le_ciSup_of_le hbdd_gk 0 (abs_nonneg _)
  have hw_le_prev : ∀ m ≤ k, ∀ y : ℝ,
      |partialDeriv 0 (m + 1) u (t, y)| ≤ (1 + Mψ) * B := fun m hm y ↦ by
    rw [partialDeriv_zero_u_succ hψ hρ hu hρ_per m t y]
    have h1 := hG_prev m hm t ht y
    have h2 := abs_torusConv_le hψ hψ_bd hB (f := fun z ↦ partialDeriv 0 m ρ (t, z))
      ((contDiff_partialDeriv_zero hρ m).continuous.comp (continuous_const.prodMk continuous_id))
      (fun z ↦ hρ_prev m hm t ht z) y
    have htri := abs_sub (partialDeriv 0 m G (t, y))
      (torusConv ψ (fun z ↦ partialDeriv 0 m ρ (t, z)) y)
    dsimp only [G] at htri; nlinarith
  have hw_top : |partialDeriv 0 (k + 2) u (t, x)| ≤ (1 + Mψ) * Y := by
    rw [partialDeriv_zero_u_succ hψ hρ hu hρ_per (k + 1) t x]
    have h1 : |partialDeriv 0 (k + 1) G (t, x)| ≤ ⨆ z : ℝ, |partialDeriv 0 (k + 1) G (t, z)| :=
      le_ciSup hbdd_gk x
    have h2 := abs_torusConv_le hψ hψ_bd hsup_r_nn (f := fun z ↦ partialDeriv 0 (k + 1) ρ (t, z))
      ((contDiff_partialDeriv_zero hρ (k + 1)).continuous.comp
        (continuous_const.prodMk continuous_id))
      (fun z ↦ le_ciSup hbdd_rk z) x
    have htri := abs_sub (partialDeriv 0 (k + 1) G (t, x))
      (torusConv ψ (fun z ↦ partialDeriv 0 (k + 1) ρ (t, z)) x)
    dsimp only [G, Y] at h1 htri ⊢; nlinarith
  have hdt_eq : deriv (fun τ ↦ partialDeriv 0 (k + 1) f (τ, x)) t =
      -iteratedDeriv (k + 2) (fun y ↦ f (t, y) * u (t, y)) x := by
    rw [← partialDeriv_zero_deriv_time hf (k + 1) t x]
    have hfun : (fun y ↦ deriv (fun τ ↦ f (τ, y)) t) =
        fun y ↦ -deriv (fun z ↦ f (t, z) * u (t, z)) y :=
      funext fun y ↦ by linarith [hf_pde t ht y]
    change iteratedDeriv (k + 1) (fun y ↦ deriv (fun τ ↦ f (τ, y)) t) x = _
    rw [hfun, show (fun y ↦ -deriv (fun z ↦ f (t, z) * u (t, z)) y) =
        -(deriv (fun z ↦ f (t, z) * u (t, z))) from rfl, iteratedDeriv_neg, ← iteratedDeriv_succ']
  have hleib : iteratedDeriv (k + 2) (fun y ↦ f (t, y) * u (t, y)) x =
      (∑ j ∈ Finset.range (k + 2), ((k + 2).choose j : ℝ) *
        partialDeriv 0 j f (t, x) * partialDeriv 0 (k + 2 - j) u (t, x)) +
      u (t, x) * deriv (fun y ↦ partialDeriv 0 (k + 1) f (t, y)) x := by
    have hmul := iteratedDeriv_mul (n := k + 2) (x := x)
      ((contDiff_slice_space hf t).contDiffAt.of_le (by simp))
      ((contDiff_slice_space hu t).contDiffAt.of_le (by simp))
    change iteratedDeriv (k + 2) ((fun y ↦ f (t, y)) * (fun y ↦ u (t, y))) x = _
    rw [hmul, Finset.sum_range_succ]
    congr 1
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
      partialDeriv, iteratedDeriv_succ]
    ring
  have htrans : deriv (fun τ ↦ partialDeriv 0 (k + 1) f (τ, x)) t +
      u (t, x) * deriv (fun y ↦ partialDeriv 0 (k + 1) f (t, y)) x =
      -∑ j ∈ Finset.range (k + 2), ((k + 2).choose j : ℝ) *
        partialDeriv 0 j f (t, x) * partialDeriv 0 (k + 2 - j) u (t, x) := by
    rw [hdt_eq, hleib]; ring
  rw [htrans, abs_neg]
  have hsplit_sum :
      |∑ j ∈ Finset.range (k + 2), ((k + 2).choose j : ℝ) *
        partialDeriv 0 j f (t, x) * partialDeriv 0 (k + 2 - j) u (t, x)| ≤
      (∑ i ∈ Finset.range k, ((k + 2).choose (i + 1) : ℝ) *
        |partialDeriv 0 (i + 1) f (t, x)| * |partialDeriv 0 (k + 2 - (i + 1)) u (t, x)|) +
      |partialDeriv 0 0 f (t, x)| * |partialDeriv 0 (k + 2) u (t, x)| +
      (k + 2 : ℝ) * |partialDeriv 0 (k + 1) f (t, x)| * |partialDeriv 0 1 u (t, x)| := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have htri1 := abs_add_le
      ((∑ i ∈ Finset.range k, ((k + 2).choose (i + 1) : ℝ) *
          partialDeriv 0 (i + 1) f (t, x) * partialDeriv 0 (k + 2 - (i + 1)) u (t, x)) +
        ((k + 2).choose 0 : ℝ) * partialDeriv 0 0 f (t, x) * partialDeriv 0 (k + 2 - 0) u (t, x))
      (((k + 2).choose (k + 1) : ℝ) * partialDeriv 0 (k + 1) f (t, x) *
        partialDeriv 0 (k + 2 - (k + 1)) u (t, x))
    have htri2 := abs_add_le
      (∑ i ∈ Finset.range k, ((k + 2).choose (i + 1) : ℝ) *
        partialDeriv 0 (i + 1) f (t, x) * partialDeriv 0 (k + 2 - (i + 1)) u (t, x))
      (((k + 2).choose 0 : ℝ) * partialDeriv 0 0 f (t, x) * partialDeriv 0 (k + 2 - 0) u (t, x))
    have hsum_abs :
        |∑ i ∈ Finset.range k, ((k + 2).choose (i + 1) : ℝ) *
          partialDeriv 0 (i + 1) f (t, x) * partialDeriv 0 (k + 2 - (i + 1)) u (t, x)| ≤
        ∑ i ∈ Finset.range k, ((k + 2).choose (i + 1) : ℝ) *
          |partialDeriv 0 (i + 1) f (t, x)| * |partialDeriv 0 (k + 2 - (i + 1)) u (t, x)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hc0 : |((k + 2).choose 0 : ℝ) * partialDeriv 0 0 f (t, x) *
        partialDeriv 0 (k + 2 - 0) u (t, x)| =
        |partialDeriv 0 0 f (t, x)| * |partialDeriv 0 (k + 2) u (t, x)| := by
      simp [abs_mul]
    have hck : |((k + 2).choose (k + 1) : ℝ) * partialDeriv 0 (k + 1) f (t, x) *
        partialDeriv 0 (k + 2 - (k + 1)) u (t, x)| =
        (k + 2 : ℝ) * |partialDeriv 0 (k + 1) f (t, x)| * |partialDeriv 0 1 u (t, x)| := by
      rw [Nat.choose_succ_self_right, show k + 2 - (k + 1) = 1 by omega, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k + 2 : ℕ))]
      push_cast; rfl
    linarith
  have hmid :
      ∑ i ∈ Finset.range k, ((k + 2).choose (i + 1) : ℝ) *
        |partialDeriv 0 (i + 1) f (t, x)| * |partialDeriv 0 (k + 2 - (i + 1)) u (t, x)| ≤
      (2 : ℝ) ^ (k + 2) * (1 + Mψ) * B ^ 2 := by
    have h1 :
        ∑ i ∈ Finset.range k, ((k + 2).choose (i + 1) : ℝ) *
          |partialDeriv 0 (i + 1) f (t, x)| * |partialDeriv 0 (k + 2 - (i + 1)) u (t, x)| ≤
        ∑ i ∈ Finset.range k, ((k + 2).choose (i + 1) : ℝ) * ((1 + Mψ) * B ^ 2) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hf_i : |partialDeriv 0 (i + 1) f (t, x)| ≤ B := hf_prev (i + 1) (by omega) t ht x
      have hu_i : |partialDeriv 0 (k + 2 - (i + 1)) u (t, x)| ≤ (1 + Mψ) * B := by
        rw [show k + 2 - (i + 1) = (k - i) + 1 by omega]
        exact hw_le_prev (k - i) (Nat.sub_le k i) x
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc |partialDeriv 0 (i + 1) f (t, x)| * |partialDeriv 0 (k + 2 - (i + 1)) u (t, x)|
        _ ≤ B * ((1 + Mψ) * B) := mul_le_mul hf_i hu_i (abs_nonneg _) hB
        _ = (1 + Mψ) * B ^ 2 := by ring
    have hchoose : (∑ i ∈ Finset.range k, ((k + 2).choose (i + 1) : ℝ)) ≤ (2 : ℝ) ^ (k + 2) := by
      have hall : ∑ j ∈ Finset.range (k + 3), ((k + 2).choose j : ℝ) = (2 : ℝ) ^ (k + 2) := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      rw [← hall, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']
      have hnn1 : (0 : ℝ) ≤ ((k + 2).choose 0 : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ ((k + 2).choose (k + 1) : ℝ) := Nat.cast_nonneg _
      have hnn3 : (0 : ℝ) ≤ ((k + 2).choose (k + 2) : ℝ) := Nat.cast_nonneg _
      linarith
    rw [← Finset.sum_mul] at h1
    calc _ ≤ (∑ i ∈ Finset.range k, ((k + 2).choose (i + 1) : ℝ)) * ((1 + Mψ) * B ^ 2) := h1
      _ ≤ (2 : ℝ) ^ (k + 2) * ((1 + Mψ) * B ^ 2) :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ = (2 : ℝ) ^ (k + 2) * (1 + Mψ) * B ^ 2 := by ring
  have hterm0 : |partialDeriv 0 0 f (t, x)| * |partialDeriv 0 (k + 2) u (t, x)| ≤
      B * ((1 + Mψ) * Y) :=
    mul_le_mul (hf_prev 0 (Nat.zero_le k) t ht x) hw_top (abs_nonneg _) hB
  have htermk : (k + 2 : ℝ) * |partialDeriv 0 (k + 1) f (t, x)| * |partialDeriv 0 1 u (t, x)| ≤
      (k + 2 : ℝ) * Y * ((1 + Mψ) * B) := by
    have h1 := mul_le_mul_of_nonneg_left hfk_le_Y (by positivity : (0 : ℝ) ≤ k + 2)
    exact mul_le_mul h1 (hw_le_prev 0 (Nat.zero_le k) x) (abs_nonneg _) (by positivity)
  linarith

private lemma exists_uniform_spatial_bound
    {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    {Mψ R₀ G₀_bd U₀_bd T₁ : ℝ}
    (hMψ : 0 ≤ Mψ) (hR₀ : 0 ≤ R₀) (hG₀ : 0 ≤ G₀_bd) (hU₀ : 0 ≤ U₀_bd) (hT₁ : 0 < T₁) :
    ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ {ψ : UnitAddCircle → ℝ}, Integrable ψ (volume : Measure UnitAddCircle) →
        (∫ z : UnitAddCircle, |ψ z|) ≤ Mψ →
      ∀ {ρ u : ℝ × ℝ → ℝ},
        ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ u →
        (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) →
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) →
        (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
          deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
          deriv (fun τ ↦ u (τ, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x =
            torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x) →
        (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ, |ρ (t, x)| ≤ R₀) →
        (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
          |torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x| ≤ G₀_bd) →
        (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ, |u (t, x)| ≤ U₀_bd) →
        ∀ j ≤ k, ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
          |partialDeriv 0 j ρ (t, x)| ≤ B ∧
          |partialDeriv 0 j
            (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2) (t, x)| ≤
            B ∧
          |partialDeriv 0 j u (t, x)| ≤ B := by
  intro k
  induction k with
  | zero =>
    refine ⟨R₀ + G₀_bd + U₀_bd, add_nonneg (add_nonneg hR₀ hG₀) hU₀, ?_⟩
    intro ψ _ _ ρ u _ _ _ _ _ hρ_bd hG_bd hu_bd j hj t ht x
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    simp only [partialDeriv_zero_zero]
    exact ⟨by linarith [hρ_bd t ht x], by linarith [hG_bd t ht x], by linarith [hu_bd t ht x]⟩
  | succ k ih =>
    obtain ⟨B, hB_nn, hB⟩ := ih
    have hper_iter : ∀ (g : ℝ → ℝ), Periodic g 1 → ∀ n : ℕ, Periodic (iteratedDeriv n g) 1 := by
      intro g hg n
      induction n with
      | zero => simpa only [iteratedDeriv_zero] using hg
      | succ n ihn =>
        rw [iteratedDeriv_succ]
        exact periodic_deriv_of_periodic ihn
    have hbdd_r0 : BddAbove (range fun x : ℝ ↦ |iteratedDeriv (k + 1) ρ₀ x|) :=
      bddAbove_range_of_continuous_periodic
        (hρ₀_smooth.continuous_iteratedDeriv (k + 1) (by simp)).abs
        ((hper_iter ρ₀ hρ₀_per (k + 1)).comp abs)
    have hbdd_u0 : BddAbove (range fun x : ℝ ↦ |iteratedDeriv (k + 2) u₀ x|) :=
      bddAbove_range_of_continuous_periodic
        (hu₀_smooth.continuous_iteratedDeriv (k + 2) (by simp)).abs
        ((hper_iter u₀ hu₀_per (k + 2)).comp abs)
    let R0_s : ℝ := ⨆ x : ℝ, |iteratedDeriv (k + 1) ρ₀ x|
    let U0_s : ℝ := ⨆ x : ℝ, |iteratedDeriv (k + 2) u₀ x|
    have hR0_s_nn : 0 ≤ R0_s := le_ciSup_of_le hbdd_r0 0 (abs_nonneg _)
    have hU0_s_nn : 0 ≤ U0_s := le_ciSup_of_le hbdd_u0 0 (abs_nonneg _)
    let C₀ : ℝ := (1 + Mψ) * R0_s + U0_s
    let A : ℝ := (2 : ℝ) ^ (k + 2) * (1 + Mψ) * B ^ 2
    let L : ℝ := (k + 3 : ℝ) * (1 + Mψ) * B
    let B_top : ℝ := (C₀ + 2 * A * T₁) * Real.exp (2 * L * T₁)
    have hC₀_nn : 0 ≤ C₀ := by positivity
    have hA_nn : 0 ≤ A := by positivity
    have hL_nn : 0 ≤ L := by positivity
    refine ⟨max B (max B_top ((1 + Mψ) * B)), le_trans hB_nn (le_max_left _ _), ?_⟩
    intro ψ hψ hψ_bd ρ u hρ hu hper hinit hpde hρ_bd hG_bd hu_bd j hj t ht x
    have hprev := hB hψ hψ_bd hρ hu hper hinit hpde hρ_bd hG_bd hu_bd
    rcases Nat.lt_or_eq_of_le hj with hj_lt | rfl
    · have hjk : j ≤ k := Nat.lt_succ_iff.mp hj_lt
      obtain ⟨h1, h2, h3⟩ := hprev j hjk t ht x
      exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _)⟩
    · let G : ℝ × ℝ → ℝ :=
        fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2
      obtain ⟨hG_cd, hG_per, hG_pde⟩ := effectiveFlux_pde_symm hψ hT₁ hρ hu hper hpde
      let r : ℝ × ℝ → ℝ := partialDeriv 0 (k + 1) ρ
      let g : ℝ × ℝ → ℝ := partialDeriv 0 (k + 1) G
      have hr_cd : ContDiff ℝ ∞ r := contDiff_partialDeriv_zero hρ (k + 1)
      have hg_cd : ContDiff ℝ ∞ g := contDiff_partialDeriv_zero hG_cd (k + 1)
      have hr_per : ∀ s : ℝ, Periodic (fun z ↦ r (s, z)) 1 :=
        periodic_partialDeriv_zero (fun s ↦ (hper s).1) (k + 1)
      have hg_per : ∀ s : ℝ, Periodic (fun z ↦ g (s, z)) 1 :=
        periodic_partialDeriv_zero hG_per (k + 1)
      have hinit_r : (⨆ z : ℝ, |r (0, z)|) ≤ R0_s := by
        refine ciSup_le fun z ↦ ?_
        have hEq : r (0, z) = iteratedDeriv (k + 1) ρ₀ z := by
          simp only [r, partialDeriv, iteratedDeriv_zero]
          congr 1; ext y; exact (hinit y).1
        rw [hEq]; exact le_ciSup hbdd_r0 z
      have hinit_g : (⨆ z : ℝ, |g (0, z)|) ≤ U0_s + Mψ * R0_s := by
        refine ciSup_le fun z ↦ ?_
        have hEq : g (0, z) =
            iteratedDeriv (k + 2) u₀ z + torusConv ψ (iteratedDeriv (k + 1) ρ₀) z := by
          have hG0 : (fun y ↦ G (0, y)) = fun y ↦ deriv u₀ y + torusConv ψ ρ₀ y := by
            ext y; dsimp only [G]
            rw [torusEffectiveFlux_apply,
              show (fun w ↦ ρ (0, w)) = ρ₀ from funext fun w ↦ (hinit w).1,
              show (fun w ↦ u (0, w)) = u₀ from funext fun w ↦ (hinit w).2]
          change iteratedDeriv (k + 1) (fun y ↦ G (0, y)) z = _
          have hdu₀_cd : ContDiff ℝ (k + 1 : ℕ) (deriv u₀) := by
            have h : ContDiff ℝ (((k + 1 : ℕ) : WithTop ℕ∞) + 1) u₀ :=
              hu₀_smooth.of_le (by simp)
            exact (contDiff_succ_iff_deriv.mp h).2.2
          rw [hG0, show (fun y ↦ deriv u₀ y + torusConv ψ ρ₀ y) = deriv u₀ + torusConv ψ ρ₀ from
              rfl,
            iteratedDeriv_add hdu₀_cd.contDiffAt
              ((contDiff_torusConv hψ hρ₀_smooth hρ₀_per).contDiffAt.of_le (by simp)),
            ← iteratedDeriv_succ']
          congr 1
          have hconv : iteratedDeriv (k + 1) (torusConv ψ ρ₀) z =
              torusConv ψ (iteratedDeriv (k + 1) ρ₀) z := by
            have hconst := partialDeriv_zero_torusConv hψ (F := fun q : ℝ × ℝ ↦ ρ₀ q.2)
              (hρ₀_smooth.comp contDiff_snd) (fun _ ↦ hρ₀_per) (k + 1) 0 z
            simpa only [partialDeriv, iteratedDeriv_zero] using hconst
          exact hconv
        rw [hEq]
        have h1 : |iteratedDeriv (k + 2) u₀ z| ≤ U0_s := le_ciSup hbdd_u0 z
        have h2 := abs_torusConv_le hψ hψ_bd hR0_s_nn
          (hρ₀_smooth.continuous_iteratedDeriv (k + 1) (by simp))
          (fun y ↦ le_ciSup hbdd_r0 y) z
        linarith [abs_add_le (iteratedDeriv (k + 2) u₀ z)
          (torusConv ψ (iteratedDeriv (k + 1) ρ₀) z)]
      have hinit_Y : (⨆ z : ℝ, |r (0, z)|) + (⨆ z : ℝ, |g (0, z)|) ≤ C₀ := by
        dsimp only [C₀]; linarith
      have hr_est : ∀ s ∈ Icc (-T₁) T₁, ∀ z : ℝ,
          |deriv (fun τ ↦ r (τ, z)) s + u (s, z) * deriv (fun y ↦ r (s, y)) z| ≤
            A + L * ((⨆ w : ℝ, |r (s, w)|) + (⨆ w : ℝ, |g (s, w)|)) := by
        intro s hs z
        have hbdd_rs : BddAbove (range fun w : ℝ ↦ |r (s, w)|) :=
          bddAbove_range_of_continuous_periodic
            (hr_cd.continuous.abs.comp (continuous_const.prodMk continuous_id))
              ((hr_per s).comp abs)
        have hbdd_gs : BddAbove (range fun w : ℝ ↦ |g (s, w)|) :=
          bddAbove_range_of_continuous_periodic
            (hg_cd.continuous.abs.comp (continuous_const.prodMk continuous_id))
              ((hg_per s).comp abs)
        have hr_le_Y : |r (s, z)| ≤ (⨆ w : ℝ, |r (s, w)|) + (⨆ w : ℝ, |g (s, w)|) := by
          have h1 := le_ciSup hbdd_rs z
          have h2 : 0 ≤ ⨆ w : ℝ, |g (s, w)| := le_ciSup_of_le hbdd_gs 0 (abs_nonneg _)
          linarith
        exact transport_rhs_bound_of_conservation hψ hMψ hψ_bd hB_nn hρ hu hρ
          (fun τ ↦ (hper τ).1) (fun τ ↦ (hper τ).2) (fun τ hτ y ↦ (hpde τ hτ y).1) k
          (fun j hj τ hτ y ↦ (hprev j hj τ hτ y).1) (fun j hj τ hτ y ↦ (hprev j hj τ hτ y).1)
          (fun j hj τ hτ y ↦ (hprev j hj τ hτ y).2.1) hs z hr_le_Y
      have hg_est : ∀ s ∈ Icc (-T₁) T₁, ∀ z : ℝ,
          |deriv (fun τ ↦ g (τ, z)) s + u (s, z) * deriv (fun y ↦ g (s, y)) z| ≤
            A + L * ((⨆ w : ℝ, |r (s, w)|) + (⨆ w : ℝ, |g (s, w)|)) := by
        intro s hs z
        have hbdd_rs : BddAbove (range fun w : ℝ ↦ |r (s, w)|) :=
          bddAbove_range_of_continuous_periodic
            (hr_cd.continuous.abs.comp (continuous_const.prodMk continuous_id))
              ((hr_per s).comp abs)
        have hbdd_gs : BddAbove (range fun w : ℝ ↦ |g (s, w)|) :=
          bddAbove_range_of_continuous_periodic
            (hg_cd.continuous.abs.comp (continuous_const.prodMk continuous_id))
              ((hg_per s).comp abs)
        have hg_le_Y : |g (s, z)| ≤ (⨆ w : ℝ, |r (s, w)|) + (⨆ w : ℝ, |g (s, w)|) := by
          have h1 : 0 ≤ ⨆ w : ℝ, |r (s, w)| := le_ciSup_of_le hbdd_rs 0 (abs_nonneg _)
          have h2 := le_ciSup hbdd_gs z
          linarith
        exact transport_rhs_bound_of_conservation hψ hMψ hψ_bd hB_nn hρ hu hG_cd
          (fun τ ↦ (hper τ).1) (fun τ ↦ (hper τ).2) hG_pde k
          (fun j hj τ hτ y ↦ (hprev j hj τ hτ y).2.1) (fun j hj τ hτ y ↦ (hprev j hj τ hτ y).1)
          (fun j hj τ hτ y ↦ (hprev j hj τ hτ y).2.1) hs z hg_le_Y
      obtain ⟨hr_tx, hg_tx⟩ := transport_gronwall_two_sided hT₁ hC₀_nn hA_nn hL_nn
        hr_cd hg_cd hr_per hg_per hinit_Y hr_est hg_est t ht x
      have hu_tx : |partialDeriv 0 (k + 1) u (t, x)| ≤ (1 + Mψ) * B := by
        rw [partialDeriv_zero_u_succ hψ hρ hu (fun s ↦ (hper s).1) k t x]
        have h1 := (hprev k le_rfl t ht x).2.1
        have h2 := abs_torusConv_le hψ hψ_bd hB_nn (f := fun z ↦ partialDeriv 0 k ρ (t, z))
          ((contDiff_partialDeriv_zero hρ k).continuous.comp
            (continuous_const.prodMk continuous_id))
          (fun z ↦ (hprev k le_rfl t ht z).1) x
        have htri := abs_sub (partialDeriv 0 k G (t, x))
          (torusConv ψ (fun z ↦ partialDeriv 0 k ρ (t, z)) x)
        dsimp only [G] at htri; nlinarith
      exact ⟨hr_tx.trans ((le_max_left _ _).trans (le_max_right _ _)),
        hg_tx.trans ((le_max_left _ _).trans (le_max_right _ _)),
        hu_tx.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end SpatialDerivativeInduction

section MixedDerivativeInduction

private lemma exists_uniform_mixed_bound
    {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    {Mψ R₀ G₀_bd U₀_bd T₁ : ℝ}
    (hMψ : 0 ≤ Mψ) (hR₀ : 0 ≤ R₀) (hG₀ : 0 ≤ G₀_bd) (hU₀ : 0 ≤ U₀_bd) (hT₁ : 0 < T₁) :
    ∀ m k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ψ : UnitAddCircle → ℝ}, Integrable ψ (volume : Measure UnitAddCircle) →
        (∫ z : UnitAddCircle, |ψ z|) ≤ Mψ →
      ∀ {ρ u : ℝ × ℝ → ℝ},
        ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ u →
        (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) →
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) →
        (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
          deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
          deriv (fun τ ↦ u (τ, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x =
            torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x) →
        (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ, |ρ (t, x)| ≤ R₀) →
        (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
          |torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x| ≤ G₀_bd) →
        (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ, |u (t, x)| ≤ U₀_bd) →
        ∀ i ≤ m, ∀ j ≤ k, ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
          |partialDeriv i j ρ (t, x)| ≤ C ∧ |partialDeriv i j u (t, x)| ≤ C := by
  intro m
  induction m with
  | zero =>
    intro k
    obtain ⟨B, hB_nn, hB⟩ := exists_uniform_spatial_bound hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per
      hMψ hR₀ hG₀ hU₀ hT₁ k
    refine ⟨B, hB_nn, ?_⟩
    intro ψ hψ hψ_bd ρ u hρ hu hper hinit hpde hρ_bd hG_bd hu_bd i hi j hj t ht x
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    obtain ⟨h1, _, h3⟩ := hB hψ hψ_bd hρ hu hper hinit hpde hρ_bd hG_bd hu_bd j hj t ht x
    exact ⟨h1, h3⟩
  | succ m ih =>
    intro k
    obtain ⟨C, hC_nn, hC⟩ := ih (k + 1)
    let C' : ℝ := max C ((1 + 2 * Mψ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (k + 1) * C ^ 2)
    refine ⟨C', le_trans hC_nn (le_max_left _ _), ?_⟩
    intro ψ hψ hψ_bd ρ u hρ hu hper hinit hpde hρ_bd hG_bd hu_bd i hi j hj t ht x
    have hprev := hC hψ hψ_bd hρ hu hper hinit hpde hρ_bd hG_bd hu_bd
    rcases Nat.lt_or_eq_of_le hi with hi_lt | rfl
    · obtain ⟨h1, h2⟩ := hprev i (Nat.lt_succ_iff.mp hi_lt) j (hj.trans (Nat.le_succ k)) t ht x
      exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩
    · have hneg_lt : -T₁ < T₁ := by linarith
      have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (hj.trans (Nat.le_succ k))
      have hpow_le1 : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hj)
      have hρ_next : |partialDeriv (m + 1) j ρ (t, x)| ≤
          (1 + 2 * Mψ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (k + 1) * C ^ 2 := by
        rw [← partialDeriv_deriv_time hρ m j (t, x)]
        have hcongr := partialDeriv_congr_slab hneg_lt (contDiff_deriv_time hρ)
          (contDiff_deriv_space (hρ.mul hu)).neg
          (fun s hs y ↦ by dsimp only; linarith [(hpde s hs y).1]) m j ht x
        rw [hcongr, partialDeriv_neg, abs_neg, partialDeriv_deriv_space (fun p ↦ ρ p * u p) m j]
        have hmul := abs_partialDeriv_mul_le hρ hu (m := m) (k := j + 1) (q := (t, x)) hC_nn
          (fun i' hi' j' hj' ↦ (hprev i' hi' j' (hj'.trans (Nat.succ_le_succ hj)) t ht x).1)
          (fun i' hi' j' hj' ↦ (hprev i' hi' j' (hj'.trans (Nat.succ_le_succ hj)) t ht x).2)
        have h1 : (2 : ℝ) ^ m * (2 : ℝ) ^ (j + 1) * C * C ≤
            (2 : ℝ) ^ m * (2 : ℝ) ^ (k + 1) * C ^ 2 := by
          have := mul_le_mul_of_nonneg_left hpow_le1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
          nlinarith [sq_nonneg C]
        have h2 : (2 : ℝ) ^ m * (2 : ℝ) ^ (k + 1) * C ^ 2 ≤
            (1 + 2 * Mψ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (k + 1) * C ^ 2 := by
          have : 0 ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (k + 1) * C ^ 2 := by positivity
          nlinarith
        exact (hmul.trans h1).trans h2
      have hu_next : |partialDeriv (m + 1) j u (t, x)| ≤
          (1 + 2 * Mψ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (k + 1) * C ^ 2 := by
        let f1 : ℝ × ℝ → ℝ := fun p ↦ -(u p * deriv (fun y ↦ u (p.1, y)) p.2)
        let f2 : ℝ × ℝ → ℝ := fun p ↦ torusConv ψ (fun y ↦ ρ (p.1, y) * u (p.1, y)) p.2
        let f3 : ℝ × ℝ → ℝ := fun p ↦ u p * torusConv ψ (fun y ↦ ρ (p.1, y)) p.2
        have hρu_per : ∀ s : ℝ, Periodic (fun y ↦ ρ (s, y) * u (s, y)) 1 := fun s y ↦ by
          have h1 : ρ (s, y + 1) = ρ (s, y) := (hper s).1 y
          have h2 : u (s, y + 1) = u (s, y) := (hper s).2 y
          change ρ (s, y + 1) * u (s, y + 1) = ρ (s, y) * u (s, y)
          rw [h1, h2]
        have hf1_cd : ContDiff ℝ ∞ f1 := (hu.mul (contDiff_deriv_space hu)).neg
        have hf2_cd : ContDiff ℝ ∞ f2 := contDiff_torusConv_spacetime hψ (hρ.mul hu) hρu_per
        have hf3_cd : ContDiff ℝ ∞ f3 :=
          hu.mul (contDiff_torusConv_spacetime hψ hρ fun s ↦ (hper s).1)
        rw [← partialDeriv_deriv_time hu m j (t, x)]
        have hcongr := partialDeriv_congr_slab hneg_lt (contDiff_deriv_time hu)
          ((hf1_cd.add hf2_cd).sub hf3_cd)
          (fun s hs y ↦ by
            have hm := (hpde s hs y).2
            rw [torusAlignForce_apply] at hm
            dsimp only [f1, f2, f3]; linarith) m j ht x
        rw [hcongr, partialDeriv_sub (hf1_cd.add hf2_cd) hf3_cd, partialDeriv_add hf1_cd hf2_cd]
        have hb1 : |partialDeriv m j f1 (t, x)| ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ j * C ^ 2 := by
          change |partialDeriv m j (fun p ↦ -(u p * deriv (fun y ↦ u (p.1, y)) p.2)) (t, x)| ≤ _
          rw [partialDeriv_neg, abs_neg]
          have hmul := abs_partialDeriv_mul_le hu (contDiff_deriv_space hu) (m := m) (k := j)
            (q := (t, x)) hC_nn
            (fun i' hi' j' hj' ↦ (hprev i' hi' j' (hj'.trans (hj.trans (Nat.le_succ k))) t ht x).2)
            (fun i' hi' j' hj' ↦ by
              rw [partialDeriv_deriv_space u i' j' (t, x)]
              exact (hprev i' hi' (j' + 1) (Nat.succ_le_succ (hj'.trans hj)) t ht x).2)
          nlinarith
        have hb2 : |partialDeriv m j f2 (t, x)| ≤ Mψ * ((2 : ℝ) ^ m * (2 : ℝ) ^ j * C ^ 2) := by
          dsimp only [f2]
          rw [partialDeriv_torusConv hψ (hρ.mul hu) hρu_per m j (t, x)]
          refine abs_torusConv_le hψ hψ_bd (by positivity)
            (f := fun y ↦ partialDeriv m j (fun p ↦ ρ p * u p) (t, y))
            ((contDiff_partialDeriv (hρ.mul hu) m j).continuous.comp
              (continuous_const.prodMk continuous_id)) (fun y ↦ ?_) x
          have hmul := abs_partialDeriv_mul_le hρ hu (m := m) (k := j) (q := (t, y)) hC_nn
            (fun i' hi' j' hj' ↦ (hprev i' hi' j' (hj'.trans (hj.trans (Nat.le_succ k))) t ht y).1)
            (fun i' hi' j' hj' ↦ (hprev i' hi' j' (hj'.trans (hj.trans (Nat.le_succ k))) t ht y).2)
          nlinarith
        have hb3 : |partialDeriv m j f3 (t, x)| ≤ Mψ * ((2 : ℝ) ^ m * (2 : ℝ) ^ j * C ^ 2) := by
          have hconv_bd : ∀ i' ≤ m, ∀ j' ≤ j,
              |partialDeriv i' j' (fun p ↦ torusConv ψ (fun y ↦ ρ (p.1, y)) p.2) (t, x)| ≤
                Mψ * C := fun i' hi' j' hj' ↦ by
            rw [partialDeriv_torusConv hψ hρ (fun s ↦ (hper s).1) i' j' (t, x)]
            exact abs_torusConv_le hψ hψ_bd hC_nn (f := fun y ↦ partialDeriv i' j' ρ (t, y))
              ((contDiff_partialDeriv hρ i' j').continuous.comp
                (continuous_const.prodMk continuous_id))
              (fun y ↦ (hprev i' hi' j' (hj'.trans (hj.trans (Nat.le_succ k))) t ht y).1) x
          have hmul := abs_partialDeriv_mul_le hu
            (contDiff_torusConv_spacetime hψ hρ fun s ↦ (hper s).1) (m := m) (k := j) (q := (t, x))
            hC_nn
            (fun i' hi' j' hj' ↦ (hprev i' hi' j' (hj'.trans (hj.trans (Nat.le_succ k))) t ht x).2)
            hconv_bd
          nlinarith
        have htri1 := abs_sub (partialDeriv m j f1 (t, x) + partialDeriv m j f2 (t, x))
          (partialDeriv m j f3 (t, x))
        have htri2 := abs_add_le (partialDeriv m j f1 (t, x)) (partialDeriv m j f2 (t, x))
        have hsum_le : (1 + 2 * Mψ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ j * C ^ 2) ≤
            (1 + 2 * Mψ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (k + 1) * C ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hpow_le
            (by positivity : (0 : ℝ) ≤ (1 + 2 * Mψ) * (2 : ℝ) ^ m)
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg C)
          linarith
        linarith
      exact ⟨hρ_next.trans (le_max_right _ _), hu_next.trans (le_max_right _ _)⟩

/-- Kernel-uniform `C^N` spacetime derivative bounds on `[-T₁, T₁] × ℝ` for smooth `1`-periodic
Euler-alignment solutions `(ρ, u)` with fixed smooth `1`-periodic initial data `(ρ₀, u₀)`,
uniform kernel `L¹` bound `∫ |ψ| ≤ Mψ`, and uniform `L^∞` bounds on `ρ`, the effective flux
`G = u_x + ψ * ρ`, and `u`. -/
theorem exists_uniform_iteratedFDeriv_bound
    {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    {Mψ R₀ G₀_bd U₀_bd T₁ : ℝ}
    (hMψ : 0 ≤ Mψ) (hR₀ : 0 ≤ R₀) (hG₀ : 0 ≤ G₀_bd) (hU₀ : 0 ≤ U₀_bd) (hT₁ : 0 < T₁) :
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ψ : UnitAddCircle → ℝ}, Integrable ψ (volume : Measure UnitAddCircle) →
        (∫ z : UnitAddCircle, |ψ z|) ≤ Mψ →
      ∀ {ρ u : ℝ × ℝ → ℝ},
        ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ u →
        (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) →
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) →
        (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
          deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
          deriv (fun τ ↦ u (τ, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x =
            torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x) →
        (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ, |ρ (t, x)| ≤ R₀) →
        (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
          |torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x| ≤ G₀_bd) →
        (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ, |u (t, x)| ≤ U₀_bd) →
        ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
          ‖iteratedFDeriv ℝ N ρ (t, x)‖ ≤ C ∧ ‖iteratedFDeriv ℝ N u (t, x)‖ ≤ C := by
  intro N
  obtain ⟨M, hM_nn, hM⟩ := exists_uniform_mixed_bound hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per
    hMψ hR₀ hG₀ hU₀ hT₁ N N
  refine ⟨(2 : ℝ) ^ N * M, by positivity, ?_⟩
  intro ψ hψ hψ_bd ρ u hρ hu hper hinit hpde hρ_bd hG_bd hu_bd t ht x
  have hbd := hM hψ hψ_bd hρ hu hper hinit hpde hρ_bd hG_bd hu_bd
  refine ⟨norm_iteratedFDeriv_le_of_partialDeriv N hρ hM_nn fun m k hmk ↦ ?_,
    norm_iteratedFDeriv_le_of_partialDeriv N hu hM_nn fun m k hmk ↦ ?_⟩
  · exact (hbd m (by omega) k (by omega) t ht x).1
  · exact (hbd m (by omega) k (by omega) t ht x).2

end MixedDerivativeInduction

end PDE.EulerAlignment

