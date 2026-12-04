module

public import PaperLib.Analysis.Approximation.ChebyshevSystem
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Chebyshevian Spline Spaces and Generalized Schoenberg–Whitney Collocation

Chebyshevian spline spaces associated with a tuple having nonvanishing leading principal Wronskians
on a strictly increasing knot grid, exact dimension formula, the Spline Rolle/Pólya zero bound, and
the generalized Schoenberg–Whitney collocation theorem (real and complex).

## Main declarations

* `Real.chebyshevSplineDim`, `Real.chebyshevSplineKnots`, `Real.IsChebyshevSplineOn`,
  `Real.chebyshevSplineSubspace`, `Complex.IsChebyshevSplineOn`.
* `Real.chebyshevSplineSubspace_finiteDimensional`, `Real.chebyshevSplineSubspace_finrank`.
* `Real.HasNonvanishingWronskiansOn.chebyshevSpline_eq_zero_of_eval_eq_zero`,
  `Real.HasNonvanishingWronskiansOn.chebyshevSpline_eval_bijective`,
  `Complex.chebyshevSpline_eq_zero_of_eval_eq_zero`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace Real

/-! ### 1. Chebyshevian Spline Spaces and Extended Knot Sequences -/

section Defs

/-- Dimension `n + (L - 1) * (n - d)` of a Chebyshevian spline space of order `n` on `L` cells
with `C^(d - 1)` smoothness across the `L - 1` interior knots. -/
def chebyshevSplineDim (n L d : ℕ) : ℕ := n + (L - 1) * (n - d)

theorem chebyshevSplineDim_def (n L d : ℕ) :
    chebyshevSplineDim n L d = n + (L - 1) * (n - d) := rfl

@[simp, grind =] theorem chebyshevSplineDim_one (n d : ℕ) :
    chebyshevSplineDim n 1 d = n := by simp [chebyshevSplineDim]

@[simp, grind =] theorem chebyshevSplineDim_self (n L : ℕ) :
    chebyshevSplineDim n L n = n := by simp [chebyshevSplineDim]

/-- Extended clamped knot sequence associated with a knot grid `κ : Fin (L + 1) → ℝ`, order `n`,
and interior smoothness `d`: `n` copies of `κ 0`, `n - d` copies of each interior knot
`κ 1, ..., κ (L - 1)`, and `κ L` from index `n + (L - 1) * (n - d)` onward. -/
def chebyshevSplineKnots {L : ℕ} (κ : Fin (L + 1) → ℝ) (n d : ℕ) (j : ℕ) : ℝ :=
  if j < n then κ 0
  else if j < n + (L - 1) * (n - d) then κ ⟨min ((j - n) / (n - d) + 1) L, by omega⟩
  else κ ⟨L, Nat.lt_succ_self L⟩

theorem chebyshevSplineKnots_def {L : ℕ} (κ : Fin (L + 1) → ℝ) (n d j : ℕ) :
    chebyshevSplineKnots κ n d j =
      if j < n then κ 0
      else if j < n + (L - 1) * (n - d) then κ ⟨min ((j - n) / (n - d) + 1) L, by omega⟩
      else κ ⟨L, Nat.lt_succ_self L⟩ := rfl

@[simp, grind =] theorem chebyshevSplineKnots_of_lt {L : ℕ} (κ : Fin (L + 1) → ℝ) {n d j : ℕ}
    (hj : j < n) : chebyshevSplineKnots κ n d j = κ 0 := by simp [chebyshevSplineKnots, hj]

@[simp, grind =] theorem chebyshevSplineKnots_of_ge {L : ℕ} (κ : Fin (L + 1) → ℝ) {n d j : ℕ}
    (hj : chebyshevSplineDim n L d ≤ j) :
    chebyshevSplineKnots κ n d j = κ ⟨L, Nat.lt_succ_self L⟩ := by
  rw [chebyshevSplineDim_def] at hj
  simp [chebyshevSplineKnots, show ¬ j < n by omega, show ¬ j < n + (L - 1) * (n - d) by omega]

/-- For an interior extended-knot index `n ≤ j < chebyshevSplineDim n L d` with
`(j - n) / (n - d) + 1 < L + 1`, `chebyshevSplineKnots κ n d j` equals the knot
`κ ⟨(j - n) / (n - d) + 1, hq⟩`. -/
theorem chebyshevSplineKnots_mid {L : ℕ} (κ : Fin (L + 1) → ℝ) {n d j : ℕ}
    (hj1 : n ≤ j) (hj2 : j < chebyshevSplineDim n L d) (hq : (j - n) / (n - d) + 1 < L + 1) :
    chebyshevSplineKnots κ n d j = κ ⟨(j - n) / (n - d) + 1, hq⟩ := by
  rw [chebyshevSplineDim_def] at hj2
  rw [chebyshevSplineKnots_def, ite_eq_right (not_lt.mpr hj1), ite_eq_left hj2]
  congr 1; exact Fin.ext (Nat.min_eq_left (by omega))

/-- The extended clamped knot sequence `chebyshevSplineKnots κ n d` is monotone whenever the knot
grid `κ` is monotone. -/
theorem chebyshevSplineKnots_monotone {L : ℕ} {κ : Fin (L + 1) → ℝ} (hκ : Monotone κ) (n d : ℕ) :
    Monotone (chebyshevSplineKnots κ n d) := by
  intro i j hij; rw [chebyshevSplineKnots_def, chebyshevSplineKnots_def]
  split_ifs with hi1 hj1 hj2 hi2 hj2'
  · exact le_rfl
  · exact hκ (Fin.zero_le _)
  · exact hκ (Fin.zero_le _)
  · omega
  · exact hκ (Fin.mk_le_mk.mpr (min_le_min_right L
      (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)))
  · exact hκ (Fin.mk_le_mk.mpr (Nat.min_le_right _ L))
  · omega
  · omega
  · exact le_rfl

/-- A function `f : ℝ → ℝ` is a **Chebyshevian spline** on `(κ 0, κ L)` with respect to `u`,
knot grid `κ : Fin (L + 1) → ℝ`, and smoothness order `d` if `f` is `C^(d - 1)` on `(κ 0, κ L)`
(when `1 ≤ d`) and agrees with a linear combination of `u` on every open cell
`(κ r.castSucc, κ r.succ)`. -/
def IsChebyshevSplineOn {n L : ℕ} (u : Fin n → ℝ → ℝ) (κ : Fin (L + 1) → ℝ) (d : ℕ)
    (f : ℝ → ℝ) : Prop :=
  (1 ≤ d → ContDiffOn ℝ ((d - 1 : ℕ) : WithTop ℕ∞) f (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩))) ∧
    ∀ r : Fin L, ∃ c : Fin n → ℝ,
      EqOn f (fun x ↦ ∑ i, c i * u i x) (Ioo (κ r.castSucc) (κ r.succ))

@[grind =] theorem isChebyshevSplineOn_iff {n L : ℕ} {u : Fin n → ℝ → ℝ}
    {κ : Fin (L + 1) → ℝ} {d : ℕ} {f : ℝ → ℝ} :
    IsChebyshevSplineOn u κ d f ↔
      (1 ≤ d → ContDiffOn ℝ ((d - 1 : ℕ) : WithTop ℕ∞) f (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩))) ∧
        ∀ r : Fin L, ∃ c : Fin n → ℝ,
          EqOn f (fun x ↦ ∑ i, c i * u i x) (Ioo (κ r.castSucc) (κ r.succ)) := Iff.rfl

/-- For a monotone knot grid `κ`, any function agreeing with a Chebyshevian spline `f` on the open
interval `(κ 0, κ L)` is also a Chebyshevian spline with the same parameters. -/
theorem IsChebyshevSplineOn.congr {n L : ℕ} {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ}
    (hκ : Monotone κ) {d : ℕ} {f g : ℝ → ℝ} (hf : IsChebyshevSplineOn u κ d f)
    (hfg : EqOn g f (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩))) : IsChebyshevSplineOn u κ d g := by
  refine ⟨fun hd ↦ (hf.1 hd).congr hfg, fun r ↦ ?_⟩
  obtain ⟨c, hc⟩ := hf.2 r
  exact ⟨c, fun x hx ↦ (hfg ⟨lt_of_le_of_lt (hκ (Fin.zero_le _)) hx.1,
    lt_of_lt_of_le hx.2 (hκ (Fin.le_def.mpr (Nat.succ_le_of_lt r.isLt)))⟩).trans (hc hx)⟩

/-- The zero function is a Chebyshevian spline for any system `u`, knot grid `κ`, and smoothness
order `d`. -/
theorem isChebyshevSplineOn_zero {n L : ℕ} (u : Fin n → ℝ → ℝ) (κ : Fin (L + 1) → ℝ) (d : ℕ) :
    IsChebyshevSplineOn u κ d 0 := ⟨fun _ ↦ contDiffOn_const, fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩

/-- The pointwise sum of two Chebyshevian splines with the same parameters is a Chebyshevian
spline. -/
theorem IsChebyshevSplineOn.add {n L : ℕ} {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ} {d : ℕ}
    {f g : ℝ → ℝ} (hf : IsChebyshevSplineOn u κ d f) (hg : IsChebyshevSplineOn u κ d g) :
    IsChebyshevSplineOn u κ d (f + g) := by
  refine ⟨fun hd ↦ (hf.1 hd).add (hg.1 hd), fun r ↦ ?_⟩
  obtain ⟨cf, hcf⟩ := hf.2 r; obtain ⟨cg, hcg⟩ := hg.2 r
  exact ⟨cf + cg, fun x hx ↦ by
    simp only [Pi.add_apply, hcf hx, hcg hx, ← Finset.sum_add_distrib, add_mul]⟩

/-- A real scalar multiple of a Chebyshevian spline is a Chebyshevian spline with the same
parameters. -/
theorem IsChebyshevSplineOn.smul {n L : ℕ} {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ} {d : ℕ}
    {f : ℝ → ℝ} (a : ℝ) (hf : IsChebyshevSplineOn u κ d f) :
    IsChebyshevSplineOn u κ d (a • f) := by
  refine ⟨fun hd ↦ (hf.1 hd).const_smul a, fun r ↦ ?_⟩
  obtain ⟨c, hc⟩ := hf.2 r
  exact ⟨a • c, fun x hx ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hc hx, Finset.mul_sum, mul_assoc]⟩

/-- The `ℝ`-vector space of restrictions to `(κ 0, κ L)` of Chebyshevian splines with respect to
`u`, knot grid `κ`, and interior smoothness order `d`. -/
def chebyshevSplineSubspace {n L : ℕ} (u : Fin n → ℝ → ℝ) (κ : Fin (L + 1) → ℝ) (d : ℕ) :
    Submodule ℝ (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) → ℝ) where
  carrier := {g | ∃ f : ℝ → ℝ, IsChebyshevSplineOn u κ d f ∧ ∀ x, g x = f x}
  zero_mem' := ⟨0, isChebyshevSplineOn_zero u κ d, fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, hfg⟩ ⟨f', hf', hf'g⟩
    exact ⟨f + f', hf.add hf', fun x ↦ by simp [hfg x, hf'g x]⟩
  smul_mem' := by
    rintro a _ ⟨f, hf, hfg⟩; exact ⟨a • f, hf.smul a, fun x ↦ by simp [hfg x]⟩

@[simp, grind =] theorem mem_chebyshevSplineSubspace_iff {n L : ℕ} {u : Fin n → ℝ → ℝ}
    {κ : Fin (L + 1) → ℝ} {d : ℕ} {g : Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) → ℝ} :
    g ∈ chebyshevSplineSubspace u κ d ↔
      ∃ f : ℝ → ℝ, IsChebyshevSplineOn u κ d f ∧ ∀ x, g x = f x := Iff.rfl

/-- The restriction of a Chebyshevian spline `f` to `(κ 0, κ L)` belongs to
`chebyshevSplineSubspace u κ d`. -/
theorem IsChebyshevSplineOn.restrict_mem_chebyshevSplineSubspace {n L : ℕ} {u : Fin n → ℝ → ℝ}
    {κ : Fin (L + 1) → ℝ} {d : ℕ} {f : ℝ → ℝ} (hf : IsChebyshevSplineOn u κ d f) :
    (fun x : Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) ↦ f x) ∈ chebyshevSplineSubspace u κ d :=
  ⟨f, hf, fun _ ↦ rfl⟩

end Defs

/-! ### 2. Knot-Matching Characterization, Dimension, Zero Bound, and Schoenberg–Whitney -/

section SplineTheory

private def cellFun {n : ℕ} (u : Fin n → ℝ → ℝ) (c : Fin n → ℝ) (x : ℝ) : ℝ := ∑ i, c i * u i x

private lemma cellFun_contDiffAt {n : ℕ} {u : Fin n → ℝ → ℝ} {A B x : ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo A B)) (hx : x ∈ Ioo A B) (c : Fin n → ℝ) :
    ContDiffAt ℝ ((n - 1 : ℕ) : WithTop ℕ∞) (cellFun u c) x :=
  ContDiffAt.sum fun i _ ↦ (contDiffAt_const (c := c i)).mul (hu.1 i x hx)

private lemma continuousAt_iteratedDeriv_of_contDiffOn {k j : ℕ} (hjk : j ≤ k) {a b x : ℝ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (k : ℕ) f (Ioo a b)) (hx : x ∈ Ioo a b) :
    ContinuousAt (iteratedDeriv j f) x :=
  ((hf.continuousOn_iteratedDerivWithin (m := j) (Nat.cast_le.mpr hjk)
    isOpen_Ioo.uniqueDiffOn).continuousAt (Ioo_mem_nhds hx.1 hx.2)).congr
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ ht ↦
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
        ((hf.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).of_le (Nat.cast_le.mpr hjk)) ht)

private lemma eq_of_continuousAt_eqOn_Ioo {a b x : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hx : x ∈ Icc a b) (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (heq : EqOn f g (Ioo a b)) : f x = g x := by
  rcases eq_or_lt_of_le hx.1 with rfl | h1
  · exact tendsto_nhds_unique (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
      ((hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))).congr'
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hab) fun t ht ↦ (heq ht).symm))
  · rcases eq_or_lt_of_le hx.2 with rfl | h2
    · exact tendsto_nhds_unique (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x)))
        ((hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x))).congr'
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hab) fun t ht ↦ (heq ht).symm))
    · exact heq ⟨h1, h2⟩

private lemma iteratedDeriv_cellFun {n : ℕ} {u : Fin n → ℝ → ℝ} {A B x : ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo A B)) (hx : x ∈ Ioo A B) (c : Fin n → ℝ)
    {j : ℕ} (hj : j < n) :
    iteratedDeriv j (cellFun u c) x = ∑ i, c i * iteratedDeriv j (u i) x := by
  have hle : (j : WithTop ℕ∞) ≤ ((n - 1 : ℕ) : WithTop ℕ∞) := Nat.cast_le.mpr (by omega)
  rw [show cellFun u c = ∑ i : Fin n, (fun t ↦ c i * u i t) by ext t; simp [cellFun],
    iteratedDeriv_sum fun i _ ↦ (contDiffAt_const (c := c i)).mul ((hu.1 i x hx).of_le hle)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_const_mul_field]

private lemma iteratedDeriv_div_vanish {f g : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g x) (hg0 : g x ≠ 0)
    (hvan : ∀ j ≤ m, iteratedDeriv j f x = 0) :
    ∀ j ≤ m, iteratedDeriv j (fun t ↦ f t / g t) x = 0 := by
  have hinv_ev : f =ᶠ[𝓝 x] (fun t ↦ (f t / g t) * g t) :=
    (hg.continuousAt.eventually_ne hg0).mono fun _ ht ↦ (div_mul_cancel₀ _ ht).symm
  have hdiv_cd : ContDiffAt ℝ m (fun t ↦ f t / g t) x := hf.div hg hg0
  intro j hj; induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hf0 := hvan j hj; rw [hinv_ev.iteratedDeriv_eq j] at hf0
    change iteratedDeriv j ((fun t ↦ f t / g t) * g) x = 0 at hf0
    rw [iteratedDeriv_mul (hdiv_cd.of_le (Nat.cast_le.mpr hj)) (hg.of_le (Nat.cast_le.mpr hj)),
      Finset.sum_range_succ, Finset.sum_eq_zero] at hf0
    · simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        iteratedDeriv_zero] at hf0
      exact (mul_eq_zero.mp hf0).resolve_right hg0
    · intro k hk; have hkj := Finset.mem_range.mp hk; rw [ih k hkj (le_trans hkj.le hj)]; ring

private lemma deriv_div_cellFun {n : ℕ} {A B : ℝ} {u : Fin (n + 1) → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo A B)) (hn : 1 ≤ n) (c : Fin (n + 1) → ℝ)
    {x : ℝ} (hx : x ∈ Ioo A B) :
    deriv (fun t ↦ cellFun u c t / u 0 t) x = cellFun (quotientDerivSystem u) (Fin.tail c) x := by
  have hu0_ne : u 0 x ≠ 0 := by simpa using hu.2 1 (by omega) x hx
  have h1 : (1 : WithTop ℕ∞) ≤ ((n + 1 - 1 : ℕ) : WithTop ℕ∞) := Nat.cast_le.mpr (by omega)
  have hg_eq : (fun t ↦ cellFun u c t / u 0 t) = (fun t ↦ c 0 * (u 0 t / u 0 t)) +
      fun t ↦ ∑ j : Fin n, c j.succ * (u j.succ t / u 0 t) := by
    ext t; simp only [cellFun, Pi.add_apply]
    rw [Fin.sum_univ_succ, add_div, Finset.sum_div, mul_div_assoc]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_assoc]
  have hev_const : (fun t ↦ c 0 * (u 0 t / u 0 t)) =ᶠ[𝓝 x] (fun _ ↦ c 0) :=
    ((hu.1 0 x hx).continuousAt.eventually_ne hu0_ne).mono fun _ ht ↦ by simp [div_self ht]
  have hdiff_q : ∀ j : Fin n, DifferentiableAt ℝ (fun t ↦ u j.succ t / u 0 t) x := fun j ↦
    (((hu.1 j.succ x hx).of_le h1).differentiableAt one_ne_zero).div
      (((hu.1 0 x hx).of_le h1).differentiableAt one_ne_zero) hu0_ne
  rw [hg_eq, deriv_add ((differentiableAt_const _).congr_of_eventuallyEq hev_const)
    (DifferentiableAt.fun_sum fun j _ ↦ (hdiff_q j).const_mul _),
    hev_const.deriv_eq, deriv_const, zero_add,
    show (fun t ↦ ∑ j : Fin n, c j.succ * (u j.succ t / u 0 t)) =
      ∑ j : Fin n, (fun t ↦ c j.succ * (u j.succ t / u 0 t)) by ext t; simp,
    deriv_sum fun j _ ↦ (hdiff_q j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [deriv_const_mul _ (hdiff_q j)]; rfl

private def KnotMatched {n L : ℕ} (u : Fin n → ℝ → ℝ) (κ : Fin (L + 1) → ℝ) (d : ℕ)
    (c : Fin L → Fin n → ℝ) : Prop :=
  ∀ (r : ℕ) (hr : r + 1 < L) (j : ℕ), j < d →
    iteratedDeriv j (cellFun u (c ⟨r, by omega⟩)) (κ ⟨r + 1, by omega⟩) =
      iteratedDeriv j (cellFun u (c ⟨r + 1, hr⟩)) (κ ⟨r + 1, by omega⟩)

private def HasSplineZeroMult {n L : ℕ} (u : Fin n → ℝ → ℝ) (κ : Fin (L + 1) → ℝ) (d : ℕ)
    (c : Fin L → Fin n → ℝ) (Z : Finset ℝ) (m : ℝ → ℕ) : Prop :=
  ∀ x ∈ Z, ∀ r : Fin L, x ∈ Icc (κ r.castSucc) (κ r.succ) →
    ((x = κ r.castSucc ∨ x = κ r.succ) → m x ≤ d) ∧
    ∀ j < m x, iteratedDeriv j (cellFun u (c r)) x = 0

private lemma exists_cell_of_mem_Icc {L : ℕ} (hL : 1 ≤ L) {κ : Fin (L + 1) → ℝ}
    (hκ : StrictMono κ) {x : ℝ} (hx : x ∈ Icc (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)) :
    ∃ r : Fin L, x ∈ Icc (κ r.castSucc) (κ r.succ) := by
  classical
  let S := Finset.univ.filter fun i : Fin (L + 1) ↦ κ i ≤ x
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
  let i := S.max' hne
  have hi_le : κ i ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  by_cases hiL : i.1 = L
  · refine ⟨⟨L - 1, by omega⟩, (hκ.monotone (Fin.le_def.mpr (show L - 1 ≤ L by omega))).trans_eq
      (le_antisymm hx.2 ((Fin.ext hiL : i = ⟨L, Nat.lt_succ_self L⟩) ▸ hi_le)).symm,
      (Fin.ext (by simp; omega) :
        (⟨L - 1, by omega⟩ : Fin L).succ = (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1))) ▸ hx.2⟩
  · refine ⟨⟨i.1, by omega⟩, hi_le, ?_⟩
    by_contra hgt; push Not at hgt
    have hle := Finset.le_max' S (⟨i.1 + 1, by omega⟩ : Fin (L + 1))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)
    simp only [Fin.le_def] at hle; omega

private noncomputable def piecewiseCell {n L : ℕ} (u : Fin n → ℝ → ℝ)
    (κ : Fin (L + 1) → ℝ) (c : Fin L → Fin n → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ r : Fin L, x ∈ Icc (κ r.castSucc) (κ r.succ) then cellFun u (c h.choose) x else 0

private lemma piecewiseCell_eq_on_Icc {n L d : ℕ} (hd : 1 ≤ d) {u : Fin n → ℝ → ℝ}
    {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ) {c : Fin L → Fin n → ℝ}
    (hmatch : KnotMatched u κ d c) (r : Fin L) {x : ℝ}
    (hx : x ∈ Icc (κ r.castSucc) (κ r.succ)) :
    piecewiseCell u κ c x = cellFun u (c r) x := by
  have hex : ∃ s : Fin L, x ∈ Icc (κ s.castSucc) (κ s.succ) := ⟨r, hx⟩
  rw [piecewiseCell, dite_eq_left hex]
  suffices h : ∀ s₁ s₂ : Fin L, x ∈ Icc (κ s₁.castSucc) (κ s₁.succ) →
      x ∈ Icc (κ s₂.castSucc) (κ s₂.succ) → cellFun u (c s₁) x = cellFun u (c s₂) x from
    h hex.choose r hex.choose_spec hx
  intro s₁ s₂ hs₁ hs₂; by_cases hEq : s₁ = s₂
  · rw [hEq]
  · wlog hlt : s₁.1 < s₂.1 generalizing s₁ s₂
    · exact (this s₂ s₁ hs₂ hs₁ (Ne.symm hEq) (by omega)).symm
    have hadj : s₁.1 + 1 = s₂.1 := by
      by_contra hne
      linarith [hκ (show s₁.succ < s₂.castSucc from Fin.lt_def.mpr (by simp; omega)), hs₁.2, hs₂.1]
    have hxk : x = κ s₁.succ :=
      le_antisymm hs₁.2 ((Fin.ext (by simp [hadj]) : s₁.succ = s₂.castSucc) ▸ hs₂.1)
    have hm0 := hmatch s₁.1 (by omega) 0 (by omega)
    rw [iteratedDeriv_zero, iteratedDeriv_zero, show (⟨s₁.1, by omega⟩ : Fin L) = s₁ from rfl,
      show (⟨s₁.1 + 1, by omega⟩ : Fin L) = s₂ from Fin.ext hadj,
      show (⟨s₁.1 + 1, by omega⟩ : Fin (L + 1)) = s₁.succ from rfl] at hm0
    rw [hxk, hm0]

private lemma knot_mem_Ioo {L : ℕ} {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ) {k : ℕ}
    (hk0 : 0 < k) (hkL : k < L) : κ ⟨k, by omega⟩ ∈ Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) :=
  ⟨hκ (show (0 : Fin (L + 1)) < ⟨k, by omega⟩ from Fin.lt_def.mpr hk0),
   hκ (show (⟨k, by omega⟩ : Fin (L + 1)) < ⟨L, _⟩ from Fin.lt_def.mpr hkL)⟩

private lemma contDiffOn_piecewise_glue : ∀ (k : ℕ) {a b c : ℝ}, a < b → b < c →
    ∀ {f g h : ℝ → ℝ}, ContDiffOn ℝ (k : ℕ) g (Ioo a c) → ContDiffOn ℝ (k : ℕ) h (Ioo a c) →
    EqOn f g (Ioo a b) → EqOn f h (Ico b c) →
    (∀ j ≤ k, iteratedDeriv j g b = iteratedDeriv j h b) → ContDiffOn ℝ (k : ℕ) f (Ioo a c)
  | 0, a, b, c, hab, hbc, f, g, h, hg, hh, hfg, hfh, hmatch => by
      rw [Nat.cast_zero, contDiffOn_zero] at hg hh ⊢
      have hgb : g b = h b := by simpa [iteratedDeriv_zero] using hmatch 0 le_rfl
      intro x hx; rcases lt_trichotomy x b with hlt | rfl | hgt
      · refine ((hg.continuousAt (Ioo_mem_nhds hx.1 hx.2)).congr ?_).continuousWithinAt
        filter_upwards [Ioo_mem_nhds hx.1 hlt] with t ht; exact (hfg ht).symm
      · have hfb : f x = h x := hfh ⟨le_rfl, hbc⟩
        have hL : ContinuousWithinAt f (Iic x) x :=
          (hg.continuousAt (Ioo_mem_nhds hab hbc)).continuousWithinAt.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (Ioc_mem_nhdsLE hab) fun t ht ↦
              (eq_or_lt_of_le ht.2).elim (fun e ↦ e ▸ hfb.trans hgb.symm) fun l ↦ hfg ⟨ht.1, l⟩)
            (hfb.trans hgb.symm)
        have hR : ContinuousWithinAt f (Ici x) x :=
          (hh.continuousAt (Ioo_mem_nhds hab hbc)).continuousWithinAt.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hbc) fun t ht ↦ hfh ⟨ht.1, ht.2⟩) hfb
        exact (by simpa [Iic_union_Ici] using hL.union hR :
          ContinuousWithinAt f univ x).mono (subset_univ _)
      · refine ((hh.continuousAt (Ioo_mem_nhds hx.1 hx.2)).congr ?_).continuousWithinAt
        filter_upwards [Ioo_mem_nhds hgt hx.2] with t ht; exact (hfh ⟨ht.1.le, ht.2⟩).symm
  | k + 1, a, b, c, hab, hbc, f, g, h, hg, hh, hfg, hfh, hmatch => by
      have h1 : (1 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := Nat.cast_le.mpr (by omega)
      have hgb : g b = h b := by simpa [iteratedDeriv_zero] using hmatch 0 (Nat.zero_le _)
      have hdgb : deriv g b = deriv h b := by simpa [iteratedDeriv_one] using hmatch 1 (by omega)
      have hfb : f b = h b := hfh ⟨le_rfl, hbc⟩
      have hdg := (hg.of_le h1).differentiableOn one_ne_zero
      have hdh := (hh.of_le h1).differentiableOn one_ne_zero
      have hdiff_b : HasDerivAt f (deriv h b) b := by
        have hL : HasDerivWithinAt f (deriv h b) (Iic b) b := by
          rw [← hdgb]
          exact (hdg.differentiableAt (Ioo_mem_nhds hab hbc)).hasDerivAt.hasDerivWithinAt
            |>.congr_of_eventuallyEq_of_mem (Filter.eventuallyEq_of_mem (Ioc_mem_nhdsLE hab)
              fun t ht ↦ (eq_or_lt_of_le ht.2).elim (fun e ↦ e ▸ hfb.trans hgb.symm)
                fun l ↦ hfg ⟨ht.1, l⟩) (mem_Iic.mpr le_rfl)
        have hR : HasDerivWithinAt f (deriv h b) (Ici b) b :=
          (hdh.differentiableAt (Ioo_mem_nhds hab hbc)).hasDerivAt.hasDerivWithinAt
            |>.congr_of_eventuallyEq_of_mem (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hbc)
              fun t ht ↦ hfh ⟨ht.1, ht.2⟩) (mem_Ici.mpr le_rfl)
        exact hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using hL.union hR)
      have hdiff_on : DifferentiableOn ℝ f (Ioo a c) := fun x hx ↦ by
        rcases lt_trichotomy x b with hlt | rfl | hgt
        · exact ((hdg.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hlt) hfg)).differentiableWithinAt
        · exact hdiff_b.differentiableAt.differentiableWithinAt
        · exact ((hdh.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt hx.2) fun t ht ↦
              hfh ⟨ht.1.le, ht.2⟩)).differentiableWithinAt
      have hcd_deriv : ContDiffOn ℝ (k : ℕ) (deriv f) (Ioo a c) :=
        contDiffOn_piecewise_glue k hab hbc
          ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp (by simpa using hg)).2.2
          ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp (by simpa using hh)).2.2
          (fun x hx ↦ (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hfg).deriv_eq)
          (fun x hx ↦ (eq_or_lt_of_le hx.1).elim (fun h ↦ h ▸ hdiff_b.deriv) fun hgt ↦
            (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt hx.2) fun t ht ↦
              hfh ⟨ht.1.le, ht.2⟩).deriv_eq)
          fun j hj ↦ by
            rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact hmatch (j + 1) (by omega)
      simpa using (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo (n := (k : ℕ))).mpr
        ⟨hdiff_on, fun h ↦ by simp at h, hcd_deriv⟩

private lemma isChebyshevSplineOn_piecewiseCell {n L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hdn : d ≤ n) {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ)
    (hu : HasNonvanishingWronskiansOn u (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)))
    {c : Fin L → Fin n → ℝ} (hmatch : KnotMatched u κ d c) :
    IsChebyshevSplineOn u κ d (piecewiseCell u κ c) := by
  refine ⟨fun _ x hx ↦ (ContDiffAt.contDiffWithinAt ?_), fun r ↦ ⟨c r, fun x hx ↦
    piecewiseCell_eq_on_Icc hd hκ hmatch r (Ioo_subset_Icc_self hx)⟩⟩
  obtain ⟨r, hxr⟩ := exists_cell_of_mem_Icc hL hκ (Ioo_subset_Icc_self hx)
  have hcd_cell : ∀ s : Fin L, ContDiffOn ℝ ((d - 1 : ℕ) : WithTop ℕ∞) (cellFun u (c s))
      (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)) := fun s t ht ↦
    ((cellFun_contDiffAt hu ht (c s)).of_le (Nat.cast_le.mpr (by omega))).contDiffWithinAt
  have hglue := fun (r₁ r₂ : Fin L) (hr12 : r₁.1 + 1 = r₂.1) (hxk : x = κ r₁.succ) ↦ by
    have hrc : r₁.succ = r₂.castSucc := Fin.ext (by simp [hr12])
    have hsub : Ioo (κ r₁.castSucc) (κ r₂.succ) ⊆ Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) :=
      Ioo_subset_Ioo (hκ.monotone (Fin.zero_le _))
        (hκ.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt r₂.isLt)))
    have hlt1 : κ r₁.castSucc < κ r₁.succ := hκ (Fin.lt_def.mpr (by simp))
    have hlt2 : κ r₁.succ < κ r₂.succ := hrc ▸ hκ (Fin.lt_def.mpr (by simp))
    exact (contDiffOn_piecewise_glue (d - 1) hlt1 hlt2 ((hcd_cell r₁).mono hsub)
      ((hcd_cell r₂).mono hsub)
      (fun t ht ↦ piecewiseCell_eq_on_Icc hd hκ hmatch r₁ (Ioo_subset_Icc_self ht))
      (fun t ht ↦ piecewiseCell_eq_on_Icc hd hκ hmatch r₂ ⟨hrc ▸ ht.1, ht.2.le⟩)
      fun j hj ↦ by
        have hm := hmatch r₁.1 (by omega) j (by omega)
        rwa [show (⟨r₁.1, by omega⟩ : Fin L) = r₁ from Fin.ext rfl,
          show (⟨r₁.1 + 1, by omega⟩ : Fin L) = r₂ from Fin.ext hr12,
          show (⟨r₁.1 + 1, by omega⟩ : Fin (L + 1)) = r₁.succ from Fin.ext rfl] at hm)
      |>.contDiffAt (Ioo_mem_nhds (hxk ▸ hlt1) (hxk ▸ hlt2))
  by_cases hlt1 : κ r.castSucc < x
  · by_cases hlt2 : x < κ r.succ
    · exact ((hcd_cell r).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hlt1 hlt2) fun t ht ↦
          piecewiseCell_eq_on_Icc hd hκ hmatch r (Ioo_subset_Icc_self ht))
    · have hr1 : r.1 + 1 < L := by
        by_contra hge
        have : r.succ = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by simp; omega)
        linarith [le_antisymm hxr.2 (not_lt.mp hlt2), this ▸ hx.2]
      exact hglue r ⟨r.1 + 1, hr1⟩ rfl (le_antisymm hxr.2 (not_lt.mp hlt2))
  · have hr0 : 0 < r.1 := by
      by_contra h0
      have : r.castSucc = 0 := Fin.ext (by simp; omega)
      linarith [le_antisymm (not_lt.mp hlt1) hxr.1, this ▸ hx.1]
    have hrc : (⟨r.1 - 1, by omega⟩ : Fin L).succ = r.castSucc := Fin.ext (by simp; omega)
    exact hglue ⟨r.1 - 1, by omega⟩ r (by dsimp; omega)
      ((le_antisymm (not_lt.mp hlt1) hxr.1).trans (congrArg κ hrc.symm))

private lemma knotMatched_of_isChebyshevSplineOn {n L d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ)
    (hu : HasNonvanishingWronskiansOn u (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)))
    {f : ℝ → ℝ} (hf : IsChebyshevSplineOn u κ d f) {c : Fin L → Fin n → ℝ}
    (hc : ∀ r : Fin L, EqOn f (cellFun u (c r)) (Ioo (κ r.castSucc) (κ r.succ))) :
    KnotMatched u κ d c := by
  intro r hr j hj
  have hk_oo := knot_mem_Ioo hκ (by omega : 0 < r + 1) hr
  have hcont_f := continuousAt_iteratedDeriv_of_contDiffOn (by omega : j ≤ d - 1) (hf.1 hd) hk_oo
  have hside : ∀ s : Fin L, κ ⟨r + 1, by omega⟩ ∈ Icc (κ s.castSucc) (κ s.succ) →
      iteratedDeriv j (cellFun u (c s)) (κ ⟨r + 1, by omega⟩) =
        iteratedDeriv j f (κ ⟨r + 1, by omega⟩) := fun s hs ↦
    eq_of_continuousAt_eqOn_Ioo (hκ (Fin.lt_def.mpr (by simp))) hs
      (continuousAt_iteratedDeriv_of_contDiffOn (by omega : j ≤ n - 1)
        (fun t ht ↦ (cellFun_contDiffAt hu ht (c s)).contDiffWithinAt) hk_oo)
      hcont_f fun t ht ↦ (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun y hy ↦
        (hc s hy).symm).iteratedDeriv_eq j
  exact (hside ⟨r, by omega⟩ ⟨(hκ (Fin.lt_def.mpr (by dsimp; omega))).le, le_rfl⟩).trans
    (hside ⟨r + 1, hr⟩ ⟨le_rfl, (hκ (Fin.lt_def.mpr (by dsimp; omega))).le⟩).symm

private lemma spline_eq_piecewiseCell {n L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (hdn : d ≤ n)
    {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ)
    (hu : HasNonvanishingWronskiansOn u (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)))
    {f : ℝ → ℝ} (hf : IsChebyshevSplineOn u κ d f) {c : Fin L → Fin n → ℝ}
    (hc : ∀ r : Fin L, EqOn f (cellFun u (c r)) (Ioo (κ r.castSucc) (κ r.succ))) :
    ∀ x ∈ Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩), f x = piecewiseCell u κ c x := by
  have hmatch := knotMatched_of_isChebyshevSplineOn hd hdn hκ hu hf hc
  intro x hx; obtain ⟨r, hxr⟩ := exists_cell_of_mem_Icc hL hκ (Ioo_subset_Icc_self hx)
  rw [piecewiseCell_eq_on_Icc hd hκ hmatch r hxr]
  exact eq_of_continuousAt_eqOn_Ioo (hκ (Fin.lt_def.mpr (by simp))) hxr
    ((hf.1 hd).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).continuousAt
    (cellFun_contDiffAt hu hx (c r)).continuousAt (hc r)

private noncomputable def knotMatchingLinearMap {n L : ℕ} (u : Fin n → ℝ → ℝ)
    (κ : Fin (L + 1) → ℝ) (d : ℕ) : (Fin L → Fin n → ℝ) →ₗ[ℝ] (Fin (L - 1) → Fin d → ℝ) where
  toFun c r j := ∑ i, (c ⟨r.1 + 1, by omega⟩ i - c ⟨r.1, by omega⟩ i) *
    iteratedDeriv j.1 (u i) (κ ⟨r.1 + 1, by omega⟩)
  map_add' _ _ := by
    ext r j; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' _ _ := by
    ext r j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma knotMatchingLinearMap_surjective {n L d : ℕ} (hdn : d ≤ n)
    {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ)
    (hu : HasNonvanishingWronskiansOn u (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩))) :
    Function.Surjective (knotMatchingLinearMap u κ d) := by
  classical
  intro y
  let W : Fin (L - 1) → Matrix (Fin d) (Fin d) ℝ := fun r ↦
    smoothWronskianMatrix (fun i : Fin d ↦ u ⟨i.1, lt_of_lt_of_le i.2 hdn⟩) (κ ⟨r.1 + 1, by omega⟩)
  have hW_det : ∀ r : Fin (L - 1), (W r).det ≠ 0 := fun r ↦
    hu.2 d hdn _ (knot_mem_Ioo hκ (by omega) (by omega))
  let δ : Fin (L - 1) → Fin n → ℝ := fun r i ↦
    if hi : i.1 < d then ((W r)⁻¹.mulVec (y r)) ⟨i.1, hi⟩ else 0
  let c : Fin L → Fin n → ℝ := fun s i ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin (L - 1) ↦ r.1 < s.1), δ r i
  refine ⟨c, funext fun r ↦ funext fun j ↦ ?_⟩
  have hdiff : ∀ i : Fin n, c ⟨r.1 + 1, by omega⟩ i - c ⟨r.1, by omega⟩ i = δ r i := fun i ↦ by
    have hfilt : Finset.univ.filter (fun q : Fin (L - 1) ↦ q.1 < r.1 + 1) =
        insert r (Finset.univ.filter (fun q : Fin (L - 1) ↦ q.1 < r.1)) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hq ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hq)).elim (fun h ↦ Or.inl (Fin.ext h))
        Or.inr, fun h ↦ h.elim (fun h ↦ h ▸ Nat.lt_succ_self _) fun h ↦ Nat.lt_succ_of_lt h⟩
    have hnot : r ∉ Finset.univ.filter (fun q : Fin (L - 1) ↦ q.1 < r.1) := by simp
    simp only [c, hfilt, Finset.sum_insert hnot, add_sub_cancel_right]
  simp only [knotMatchingLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hdiff]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < d),
      δ r i * iteratedDeriv j.1 (u i) (κ ⟨r.1 + 1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [δ, (Finset.mem_filter.mp hi).2]
  have hsum_d : ∑ i : Fin n, δ r i * iteratedDeriv j.1 (u i) (κ ⟨r.1 + 1, by omega⟩) =
      ∑ i : Fin d, ((W r)⁻¹.mulVec (y r)) i * W r j i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < d),
      hzero, add_zero]
    refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin d))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨⟨b.1, lt_of_lt_of_le b.2 hdn⟩, by simp, Fin.ext rfl⟩) fun i hi ↦ by
        simp [δ, (Finset.mem_filter.mp hi).2, W, smoothWronskianMatrix_apply]
  rw [hsum_d]
  have hmul := congrFun (by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (W r) (isUnit_iff_ne_zero.mpr (hW_det r)),
      Matrix.one_mulVec] : (W r).mulVec ((W r)⁻¹.mulVec (y r)) = y r) j
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hmul

private noncomputable def chebyshevSplineKerEquiv {n L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hdn : d ≤ n) {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ)
    (hu : HasNonvanishingWronskiansOn u (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩))) :
    LinearMap.ker (knotMatchingLinearMap u κ d) ≃ₗ[ℝ] chebyshevSplineSubspace u κ d := by
  have hmem_ker : ∀ c : Fin L → Fin n → ℝ,
      c ∈ LinearMap.ker (knotMatchingLinearMap u κ d) ↔ KnotMatched u κ d c := fun c ↦ by
    rw [LinearMap.mem_ker, funext_iff]
    refine ⟨fun h r hr j hj ↦ ?_, fun h r ↦ funext fun j ↦ ?_⟩
    · have hk := knot_mem_Ioo hκ (by omega : 0 < r + 1) hr
      have h0 := congrFun (h ⟨r, by omega⟩) ⟨j, hj⟩
      simp only [knotMatchingLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib, sub_eq_zero] at h0
      rw [iteratedDeriv_cellFun hu hk _ (lt_of_lt_of_le hj hdn),
        iteratedDeriv_cellFun hu hk _ (lt_of_lt_of_le hj hdn), h0]
    · have hk := knot_mem_Ioo hκ (by omega : 0 < r.1 + 1) (by omega)
      have hm := h r.1 (by omega) j.1 j.2
      rw [iteratedDeriv_cellFun hu hk _ (lt_of_lt_of_le j.2 hdn),
        iteratedDeriv_cellFun hu hk _ (lt_of_lt_of_le j.2 hdn)] at hm
      simp [knotMatchingLinearMap, sub_mul, Finset.sum_sub_distrib, hm]
  let Φ : LinearMap.ker (knotMatchingLinearMap u κ d) →ₗ[ℝ] chebyshevSplineSubspace u κ d :=
    { toFun := fun c ↦ ⟨fun x ↦ piecewiseCell u κ c.1 x,
        (isChebyshevSplineOn_piecewiseCell hL hd hdn hκ hu
          ((hmem_ker c.1).mp c.2)).restrict_mem_chebyshevSplineSubspace⟩
      map_add' := fun c₁ c₂ ↦ by
        ext ⟨x, hx⟩; obtain ⟨r, hxr⟩ := exists_cell_of_mem_Icc hL hκ (Ioo_subset_Icc_self hx)
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [piecewiseCell_eq_on_Icc hd hκ ((hmem_ker _).mp (Submodule.add_mem _ c₁.2 c₂.2)) r hxr,
          piecewiseCell_eq_on_Icc hd hκ ((hmem_ker c₁.1).mp c₁.2) r hxr,
          piecewiseCell_eq_on_Icc hd hκ ((hmem_ker c₂.1).mp c₂.2) r hxr]
        simp [cellFun, ← Finset.sum_add_distrib, add_mul]
      map_smul' := fun a c ↦ by
        ext ⟨x, hx⟩; obtain ⟨r, hxr⟩ := exists_cell_of_mem_Icc hL hκ (Ioo_subset_Icc_self hx)
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [piecewiseCell_eq_on_Icc hd hκ ((hmem_ker _).mp (Submodule.smul_mem _ a c.2)) r hxr,
          piecewiseCell_eq_on_Icc hd hκ ((hmem_ker c.1).mp c.2) r hxr]
        simp [cellFun, Finset.mul_sum, mul_assoc] }
  refine LinearEquiv.ofBijective Φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro c hc0; ext r i
    have hsub : Ioo (κ r.castSucc) (κ r.succ) ⊆ Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) :=
      Ioo_subset_Ioo (hκ.monotone (Fin.zero_le _))
        (hκ.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt r.isLt)))
    have hli := (hu.mono hsub).linearIndependent_on_Ioo (hκ (Fin.lt_def.mpr (by simp)))
    rw [Fintype.linearIndependent_iff] at hli
    refine hli (c.1 r) (funext fun ⟨x, hx⟩ ↦ ?_) i
    have h0 := congrFun (congrArg Subtype.val hc0) ⟨x, hsub hx⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, Pi.zero_apply] at h0
    rw [piecewiseCell_eq_on_Icc hd hκ ((hmem_ker c.1).mp c.2) r (Ioo_subset_Icc_self hx)] at h0
    simpa [cellFun, smul_eq_mul] using h0
  · rintro ⟨g, f, hf, hgf⟩; choose c hc using hf.2
    refine ⟨⟨c, (hmem_ker c).mpr (knotMatched_of_isChebyshevSplineOn hd hdn hκ hu hf hc)⟩,
      Subtype.ext (funext fun ⟨x, hx⟩ ↦ ?_)⟩
    change piecewiseCell u κ c x = g ⟨x, hx⟩
    rw [hgf ⟨x, hx⟩, spline_eq_piecewiseCell hL hd hdn hκ hu hf hc x hx]

/-- The Chebyshevian spline subspace on `L ≥ 1` cells with `1 ≤ d ≤ n` and nonvanishing leading
principal Wronskians on `(κ 0, κ L)` is finite-dimensional. -/
theorem chebyshevSplineSubspace_finiteDimensional {n L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hdn : d ≤ n) {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ)
    (hu : HasNonvanishingWronskiansOn u (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩))) :
    FiniteDimensional ℝ (chebyshevSplineSubspace u κ d) :=
  (chebyshevSplineKerEquiv hL hd hdn hκ hu).finiteDimensional

/-- Exact dimension formula:
`Module.finrank ℝ (chebyshevSplineSubspace u κ d) = n + (L - 1) * (n - d)`. -/
theorem chebyshevSplineSubspace_finrank {n L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (hdn : d ≤ n)
    {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ)
    (hu : HasNonvanishingWronskiansOn u (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩))) :
    Module.finrank ℝ (chebyshevSplineSubspace u κ d) = chebyshevSplineDim n L d := by
  rw [← (chebyshevSplineKerEquiv hL hd hdn hκ hu).finrank_eq]
  have hrk := LinearMap.finrank_range_add_finrank_ker (knotMatchingLinearMap u κ d)
  rw [LinearMap.range_eq_top.mpr (knotMatchingLinearMap_surjective hdn hκ hu), finrank_top] at hrk
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hrk
  rw [chebyshevSplineDim_def]
  have h1 : L * n = n + (L - 1) * n := by
    conv_lhs => rw [show L = 1 + (L - 1) by omega, Nat.add_mul, one_mul]
  have h2 : (L - 1) * n = (L - 1) * d + (L - 1) * (n - d) := by rw [← Nat.mul_add]; congr 1; omega
  omega

private lemma knotMatched_tail {n L d : ℕ} {A B : ℝ} {u : Fin (n + 1) → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo A B)) (hd : 1 ≤ d) (hdn : d ≤ n)
    {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ) (hA : A ≤ κ 0)
    (hB : κ ⟨L, Nat.lt_succ_self L⟩ ≤ B)
    {c : Fin L → Fin (n + 1) → ℝ} (hmatch : KnotMatched u κ (d + 1) c) :
    KnotMatched (quotientDerivSystem u) κ d (fun r ↦ Fin.tail (c r)) := by
  intro r hr j hj
  let k := κ ⟨r + 1, by omega⟩
  have hk_oo : k ∈ Ioo A B := Ioo_subset_Ioo hA hB (knot_mem_Ioo hκ (by omega) hr)
  have hu0_ne : u 0 k ≠ 0 := by simpa using hu.2 1 (by omega) k hk_oo
  let diff := cellFun u (c ⟨r, by omega⟩ - c ⟨r + 1, hr⟩)
  have hdiff_eq : diff = fun t ↦ cellFun u (c ⟨r, by omega⟩) t - cellFun u (c ⟨r + 1, hr⟩) t := by
    ext t; simp [diff, cellFun, sub_mul, Finset.sum_sub_distrib]
  have hdiff_van : ∀ l ≤ d, iteratedDeriv l diff k = 0 := fun l hl ↦ by
    have hcd : (l : WithTop ℕ∞) ≤ ((n + 1 - 1 : ℕ) : WithTop ℕ∞) := Nat.cast_le.mpr (by omega)
    rw [hdiff_eq, iteratedDeriv_fun_sub ((cellFun_contDiffAt hu hk_oo _).of_le hcd)
      ((cellFun_contDiffAt hu hk_oo _).of_le hcd), hmatch r hr l (by omega), sub_self]
  have hdiv_van := iteratedDeriv_div_vanish
    ((cellFun_contDiffAt hu hk_oo _).of_le (Nat.cast_le.mpr (by omega)))
    ((hu.1 0 k hk_oo).of_le (Nat.cast_le.mpr (by omega))) hu0_ne hdiff_van (j + 1) (by omega)
  have hev : deriv (fun t ↦ diff t / u 0 t) =ᶠ[𝓝 k]
      (fun t ↦ cellFun (quotientDerivSystem u) (Fin.tail (c ⟨r, by omega⟩)) t -
        cellFun (quotientDerivSystem u) (Fin.tail (c ⟨r + 1, hr⟩)) t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hk_oo] with t ht
    rw [deriv_div_cellFun hu (by omega) _ ht]
    simp [cellFun, Fin.tail, sub_mul, Finset.sum_sub_distrib]
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq j] at hdiv_van
  have hcd_v : (j : WithTop ℕ∞) ≤ ((n - 1 : ℕ) : WithTop ℕ∞) := Nat.cast_le.mpr (by omega)
  rw [iteratedDeriv_fun_sub ((cellFun_contDiffAt hu.quotientDerivSystem hk_oo _).of_le hcd_v)
    ((cellFun_contDiffAt hu.quotientDerivSystem hk_oo _).of_le hcd_v)] at hdiv_van
  linarith

private lemma deriv_piecewiseCell_div_eq {n L d : ℕ} {A B : ℝ} {u : Fin (n + 1) → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo A B)) (hd : 1 ≤ d) (hdn : d ≤ n) (hL : 1 ≤ L)
    {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ) (hA : A ≤ κ 0)
    (hB : κ ⟨L, Nat.lt_succ_self L⟩ ≤ B) {c : Fin L → Fin (n + 1) → ℝ}
    (hmatch : KnotMatched u κ (d + 1) c) {x : ℝ}
    (hx : x ∈ Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)) (r : Fin L)
    (hxr : x ∈ Icc (κ r.castSucc) (κ r.succ)) :
    deriv (fun t ↦ piecewiseCell u κ c t / u 0 t) x =
      cellFun (quotientDerivSystem u) (Fin.tail (c r)) x := by
  have hsub := Ioo_subset_Ioo hA hB
  have hsp := isChebyshevSplineOn_piecewiseCell hL (by omega : 1 ≤ d + 1) (by omega) hκ
    (hu.mono hsub) hmatch
  have hcd_q : ContDiffOn ℝ (d : ℕ) (fun t ↦ piecewiseCell u κ c t / u 0 t)
      (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)) :=
    (by simpa using hsp.1 (by omega) : ContDiffOn ℝ (d : ℕ) _ _).div
      (fun t ht ↦ ((hu.1 0 t (hsub ht)).of_le (Nat.cast_le.mpr (by omega))).contDiffWithinAt)
      fun t ht ↦ by simpa using hu.2 1 (by omega) t (hsub ht)
  exact eq_of_continuousAt_eqOn_Ioo (hκ (Fin.lt_def.mpr (by simp))) hxr
    (by simpa [iteratedDeriv_one] using continuousAt_iteratedDeriv_of_contDiffOn hd hcd_q hx)
    (cellFun_contDiffAt hu.quotientDerivSystem (hsub hx) _).continuousAt fun t ht ↦ by
      have hev : (fun s ↦ piecewiseCell u κ c s / u 0 s) =ᶠ[𝓝 t]
          (fun s ↦ cellFun u (c r) s / u 0 s) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
          rw [piecewiseCell_eq_on_Icc (by omega) hκ hmatch r (Ioo_subset_Icc_self hs)]
      rw [hev.deriv_eq, deriv_div_cellFun hu (by omega) (c r)
        (hsub (Ioo_subset_Ioo (hκ.monotone (Fin.zero_le _))
          (hκ.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt r.isLt))) ht))]

private lemma continuousOn_piecewiseCell_div {n L d : ℕ} {A B : ℝ} {u : Fin (n + 1) → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo A B)) (hd : 1 ≤ d) (hdn : d ≤ n) (hL : 1 ≤ L)
    {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ) (hA : A ≤ κ 0)
    (hB : κ ⟨L, Nat.lt_succ_self L⟩ ≤ B) {c : Fin L → Fin (n + 1) → ℝ}
    (hmatch : KnotMatched u κ (d + 1) c) {a b : ℝ}
    (hab : Icc a b ⊆ Icc (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)) (hAB : Icc a b ⊆ Ioo A B) :
    ContinuousOn (fun t ↦ piecewiseCell u κ c t / u 0 t) (Icc a b) := by
  have hsp := isChebyshevSplineOn_piecewiseCell hL (by omega : 1 ≤ d + 1) (by omega) hκ
    (hu.mono (Ioo_subset_Ioo hA hB)) hmatch
  intro x hx; have hx_oo := hAB hx
  have hu0_ne : u 0 x ≠ 0 := by simpa using hu.2 1 (by omega) x hx_oo
  by_cases hxL : x = κ 0
  · let r0 : Fin L := ⟨0, by omega⟩; have hlt : x < κ r0.succ := hxL ▸ hκ (Fin.lt_def.mpr (by simp))
    refine (((cellFun_contDiffAt hu hx_oo (c r0)).continuousAt.div (hu.1 0 x hx_oo).continuousAt
      hu0_ne).continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hlt) fun t ht ↦ by
        rw [piecewiseCell_eq_on_Icc (by omega) hκ hmatch r0 ⟨hxL ▸ ht.1, ht.2.le⟩]; rfl)
      (by rw [piecewiseCell_eq_on_Icc (by omega) hκ hmatch r0 ⟨hxL.ge, hlt.le⟩]; rfl)).mono
      fun t ht ↦ hxL ▸ (hab ht).1
  · by_cases hxR : x = κ ⟨L, Nat.lt_succ_self L⟩
    · let rL : Fin L := ⟨L - 1, by omega⟩
      have hs : rL.succ = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by simp [rL]; omega)
      have hlt : κ rL.castSucc < x := hxR ▸ hs ▸ hκ (Fin.lt_def.mpr (by simp))
      refine (((cellFun_contDiffAt hu hx_oo (c rL)).continuousAt.div (hu.1 0 x hx_oo).continuousAt
        hu0_ne).continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioc_mem_nhdsLE hlt) fun t ht ↦ by
          rw [piecewiseCell_eq_on_Icc (by omega) hκ hmatch rL ⟨ht.1.le, hs ▸ hxR ▸ ht.2⟩]; rfl)
        (by rw [piecewiseCell_eq_on_Icc (by omega) hκ hmatch rL ⟨hlt.le, (hs ▸ hxR).le⟩]; rfl)).mono
        fun t ht ↦ hxR ▸ (hab ht).2
    · have hx_in : x ∈ Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) :=
        ⟨lt_of_le_of_ne (hab hx).1 (Ne.symm hxL), lt_of_le_of_ne (hab hx).2 hxR⟩
      exact (((hsp.1 (by omega)).contDiffAt (Ioo_mem_nhds hx_in.1 hx_in.2)).continuousAt.div
        (hu.1 0 x hx_oo).continuousAt hu0_ne).continuousWithinAt

private lemma spline_zero_bound_base {n L : ℕ} {A B : ℝ} {u : Fin n → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo A B)) (hL : 1 ≤ L)
    {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ) {c : Fin L → Fin n → ℝ} (hc : ∀ r, c r ≠ 0)
    {Z : Finset ℝ} (hZ_cc : ↑Z ⊆ Icc (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)) (hZ_amb : ↑Z ⊆ Ioo A B)
    {m : ℝ → ℕ} (hm : HasSplineZeroMult u κ 1 c Z m) : ∑ x ∈ Z, m x ≤ L * (n - 1) := by
  classical
  have hcell_le : ∀ r : Fin L,
      ∑ x ∈ Z.filter (fun x ↦ κ r.castSucc ≤ x ∧ x ≤ κ r.succ), m x ≤ n - 1 := fun r ↦
    hu.sum_zero_multiplicity_le (hc r) (fun x hx ↦ hZ_amb (Finset.mem_filter.mp hx).1) m
      fun x hx ↦ (hm x (Finset.mem_filter.mp hx).1 r (Finset.mem_filter.mp hx).2).2
  calc ∑ x ∈ Z, m x ≤ ∑ x ∈ Z, ∑ r : Fin L, if κ r.castSucc ≤ x ∧ x ≤ κ r.succ then m x else 0 :=
        Finset.sum_le_sum fun x hx ↦ by
          obtain ⟨r, hxr⟩ := exists_cell_of_mem_Icc hL hκ (hZ_cc hx)
          calc m x = if κ r.castSucc ≤ x ∧ x ≤ κ r.succ then m x else 0 := by simp [hxr.1, hxr.2]
            _ ≤ _ := Finset.single_le_sum
                (f := fun r : Fin L ↦ if κ r.castSucc ≤ x ∧ x ≤ κ r.succ then m x else 0)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    _ = ∑ r : Fin L, ∑ x ∈ Z.filter (fun x ↦ κ r.castSucc ≤ x ∧ x ≤ κ r.succ), m x := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_filter _ _).symm
    _ ≤ ∑ _r : Fin L, (n - 1) := Finset.sum_le_sum fun r _ ↦ hcell_le r
    _ = L * (n - 1) := by simp

private def subKnots {L : ℕ} (κ : Fin (L + 1) → ℝ) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ L) :
    Fin ((q - p) + 1) → ℝ := fun i ↦ κ ⟨p + i.1, by omega⟩

private def subCoeffs {n L : ℕ} (c : Fin L → Fin n → ℝ) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ L) :
    Fin (q - p) → Fin n → ℝ := fun r ↦ c ⟨p + r.1, by omega⟩

private lemma subKnots_strictMono {L : ℕ} {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ)
    {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ L) : StrictMono (subKnots κ hpq hq) :=
  fun _ _ hij ↦ hκ (Fin.lt_def.mpr (by dsimp; omega))

private lemma knotMatched_sub {n L d : ℕ} {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ}
    {c : Fin L → Fin n → ℝ} (hmatch : KnotMatched u κ d c) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ L) :
    KnotMatched u (subKnots κ hpq hq) d (subCoeffs c hpq hq) := fun r hr j hj ↦ by
  have hm := hmatch (p + r) (by omega) j hj; have h1 : p + (r + 1) = p + r + 1 := by omega
  simpa [subKnots, subCoeffs, h1] using hm

private lemma hasSplineZeroMult_sub {n L d : ℕ} {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ}
    {c : Fin L → Fin n → ℝ} {Z Zsub : Finset ℝ} {m : ℝ → ℕ} (hsub : Zsub ⊆ Z)
    (hm : HasSplineZeroMult u κ d c Z m) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ L) :
    HasSplineZeroMult u (subKnots κ hpq hq) d (subCoeffs c hpq hq) Zsub m := fun x hx r hxr ↦ by
  have h1 : (⟨p + r.1, by omega⟩ : Fin (L + 1)) = (⟨p + r.1, by omega⟩ : Fin L).castSucc := rfl
  have h2 : (⟨p + (r.1 + 1), by omega⟩ : Fin (L + 1)) = (⟨p + r.1, by omega⟩ : Fin L).succ :=
    Fin.ext (by simp; omega)
  have hxr' : x ∈ Icc (κ (⟨p + r.1, by omega⟩ : Fin L).castSucc)
      (κ (⟨p + r.1, by omega⟩ : Fin L).succ) := ⟨h1 ▸ hxr.1, h2 ▸ hxr.2⟩
  refine ⟨fun h ↦ (hm x (hsub hx) ⟨p + r.1, by omega⟩ hxr').1 (h.elim
    (fun e ↦ Or.inl (by dsimp [subKnots] at e; exact h1 ▸ e))
    (fun e ↦ Or.inr (by dsimp [subKnots] at e; exact h2 ▸ e))),
    (hm x (hsub hx) ⟨p + r.1, by omega⟩ hxr').2⟩

private lemma mem_optSing {p : Prop} [Decidable p] {a x : ℝ} :
    x ∈ (if p then ({a} : Finset ℝ) else ∅) ↔ p ∧ x = a := by by_cases h : p <;> simp [h]

private lemma sum_optSing {p : Prop} [Decidable p] (a : ℝ) (f : ℝ → ℕ) :
    ∑ x ∈ (if p then ({a} : Finset ℝ) else ∅), f x = if p then f a else 0 := by
  by_cases h : p <;> simp [h]

/-- Every Schoenberg–Whitney node `t i` lies strictly inside `(κ 0, κ L)`. -/
theorem mem_Ioo_of_schoenbergWhitney {n L d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) {κ : Fin (L + 1) → ℝ}
    (hκ : StrictMono κ) {t : Fin (chebyshevSplineDim n L d) → ℝ}
    (hsw : ∀ i, chebyshevSplineKnots κ n d i.1 < t i ∧ t i < chebyshevSplineKnots κ n d (i.1 + n))
    (i : Fin (chebyshevSplineDim n L d)) : t i ∈ Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) :=
  ⟨lt_of_le_of_lt (by simpa [chebyshevSplineKnots_of_lt κ (by omega : 0 < n)] using
      chebyshevSplineKnots_monotone hκ.monotone n d (Nat.zero_le i.1)) (hsw i).1,
   lt_of_lt_of_le (hsw i).2 (by
      by_cases hge : chebyshevSplineDim n L d ≤ i.1 + n
      · rw [chebyshevSplineKnots_of_ge κ hge]
      · rw [← chebyshevSplineKnots_of_ge κ (le_refl (chebyshevSplineDim n L d))]
        exact chebyshevSplineKnots_monotone hκ.monotone n d (by omega))⟩

private lemma cell_vanish_quotient {n : ℕ} {A B : ℝ} {u : Fin (n + 1) → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo A B)) (hn : 1 ≤ n) {c : Fin (n + 1) → ℝ}
    (hc : c ≠ 0) {x : ℝ} (hx : x ∈ Ioo A B) {M : ℕ}
    (hM : ∀ j < M, iteratedDeriv j (cellFun u c) x = 0) :
    ∀ j < M - 1, iteratedDeriv j (cellFun (quotientDerivSystem u) (Fin.tail c)) x = 0 := by
  intro j hj
  have hM_le : M ≤ n + 1 := by
    by_contra hgt; push Not at hgt
    exact hc (Matrix.eq_zero_of_mulVec_eq_zero
      (smoothWronskian_def u x ▸ hu.2 (n + 1) le_rfl x hx) (funext fun l ↦ by
        simp only [Matrix.mulVec, dotProduct, smoothWronskianMatrix_apply, Pi.zero_apply]
        have hml := hM l.1 (lt_trans l.isLt hgt)
        rw [iteratedDeriv_cellFun hu hx c l.isLt] at hml; simpa [mul_comm] using hml))
  have hcd : ((M - 1 : ℕ) : WithTop ℕ∞) ≤ ((n + 1 - 1 : ℕ) : WithTop ℕ∞) :=
    Nat.cast_le.mpr (by omega)
  have hev : deriv (fun t ↦ cellFun u c t / u 0 t) =ᶠ[𝓝 x]
      cellFun (quotientDerivSystem u) (Fin.tail c) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ deriv_div_cellFun hu hn c ht
  rw [← hev.iteratedDeriv_eq j, ← iteratedDeriv_succ']
  exact iteratedDeriv_div_vanish ((cellFun_contDiffAt hu hx c).of_le hcd)
    ((hu.1 0 x hx).of_le hcd) (by simpa using hu.2 1 (by omega) x hx)
    (fun l hl ↦ hM l (by omega)) (j + 1) (by omega)

private lemma spline_zero_bound_active_step {d n L : ℕ} {A B : ℝ} {u : Fin (n + 1) → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo A B)) (hd1 : 1 ≤ d + 1) (hdn' : d + 1 ≤ n)
    (hL : 1 ≤ L) {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ) (hA : A ≤ κ 0)
    (hB : κ ⟨L, Nat.lt_succ_self L⟩ ≤ B) {c : Fin L → Fin (n + 1) → ℝ}
    (hc : ∀ r, c r ≠ 0) (hmatch : KnotMatched u κ (d + 2) c)
    {Z : Finset ℝ} (hZ_cc : ↑Z ⊆ Icc (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)) (hZ_amb : ↑Z ⊆ Ioo A B)
    {m : ℝ → ℕ} (hm_pos : ∀ x ∈ Z, 0 < m x) (hzm : HasSplineZeroMult u κ (d + 2) c Z m)
    (hZ_ne : Z.Nonempty) (bL bR : Bool)
    (hbL : bL = true → κ 0 ∈ Ioo A B ∧ κ 0 ∉ Z ∧
      ∀ j < d + 1, iteratedDeriv j (cellFun (quotientDerivSystem u) (Fin.tail (c ⟨0, by omega⟩)))
        (κ 0) = 0)
    (hbR : bR = true → κ ⟨L, Nat.lt_succ_self L⟩ ∈ Ioo A B ∧ κ ⟨L, Nat.lt_succ_self L⟩ ∉ Z ∧
      ∀ j < d + 1, iteratedDeriv j (cellFun (quotientDerivSystem u)
        (Fin.tail (c ⟨L - 1, by omega⟩))) (κ ⟨L, Nat.lt_succ_self L⟩) = 0)
    (ih : ∀ {Zg : Finset ℝ} {mg : ℝ → ℕ}, ↑Zg ⊆ Icc (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) →
      ↑Zg ⊆ Ioo A B → HasSplineZeroMult (quotientDerivSystem u) κ (d + 1)
        (fun r ↦ Fin.tail (c r)) Zg mg → ∑ x ∈ Zg, mg x ≤ d + L * (n - (d + 1))) :
    (∑ x ∈ Z, m x) + (if bL then d + 1 else 0) + (if bR then d + 1 else 0) ≤
      (d + 1) + L * (n - (d + 1)) := by
  classical
  let k := Z.card; have hk_pos : 0 < k := Finset.card_pos.mpr hZ_ne
  let z : Fin k ↪o ℝ := Z.orderEmbOfFin rfl
  have hz_mem : ∀ i : Fin k, z i ∈ Z := fun i ↦ Finset.orderEmbOfFin_mem Z rfl i
  have hQ_zero : ∀ i : Fin k, piecewiseCell u κ c (z i) / u 0 (z i) = 0 := fun i ↦ by
    obtain ⟨r, hxr⟩ := exists_cell_of_mem_Icc hL hκ (hZ_cc (hz_mem i))
    rw [piecewiseCell_eq_on_Icc (by omega) hκ hmatch r hxr]
    have h0 := (hzm _ (hz_mem i) r hxr).2 0 (hm_pos _ (hz_mem i))
    simp only [iteratedDeriv_zero] at h0; simp [h0]
  have hrolle : ∀ j : Fin (k - 1), ∃ y ∈ Ioo (z ⟨j.1, by omega⟩) (z ⟨j.1 + 1, by omega⟩),
      deriv (fun t ↦ piecewiseCell u κ c t / u 0 t) y = 0 := fun j ↦
    exists_deriv_eq_zero (z.strictMono (by simp))
      (continuousOn_piecewiseCell_div hu hd1 hdn' hL hκ hA hB hmatch
        (Icc_subset_Icc (hZ_cc (hz_mem _)).1 (hZ_cc (hz_mem _)).2)
        (Icc_subset_Ioo (hZ_amb (hz_mem _)).1 (hZ_amb (hz_mem _)).2))
      ((hQ_zero _).trans (hQ_zero _).symm)
  choose y hy_mem hy_deriv using hrolle
  have hy_inj : Function.Injective y := StrictMono.injective fun i₁ i₂ hlt ↦ by
    have := z.monotone (show (⟨i₁.1 + 1, by omega⟩ : Fin k) ≤ ⟨i₂.1, by omega⟩ from
      Fin.le_def.mpr (by dsimp; omega))
    linarith [(hy_mem i₁).2, (hy_mem i₂).1]
  let R : Finset ℝ := Finset.univ.image y
  have hR_card : R.card = k - 1 := by rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin]
  have hR_oo : ∀ x ∈ R, x ∈ Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) := fun x hx ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨lt_of_le_of_lt (hZ_cc (hz_mem _)).1 (hy_mem j).1,
      lt_of_lt_of_le (hy_mem j).2 (hZ_cc (hz_mem _)).2⟩
  have hR_disj : Disjoint Z R := Finset.disjoint_left.mpr fun x hxZ hxR ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxR
    obtain ⟨i, hi⟩ := (Z.orderIsoOfFin rfl).surjective ⟨y j, hxZ⟩
    have hzx : z i = y j := congrArg Subtype.val hi
    rcases le_or_gt i.1 j.1 with hle | hgt
    · linarith [z.monotone (show i ≤ ⟨j.1, by omega⟩ from Fin.le_def.mpr hle), (hy_mem j).1]
    · linarith [z.monotone (show (⟨j.1 + 1, by omega⟩ : Fin k) ≤ i from
        Fin.le_def.mpr (by dsimp; omega)), (hy_mem j).2]
  let BL : Finset ℝ := if bL = true then {κ 0} else ∅
  let BR : Finset ℝ := if bR = true then {κ ⟨L, Nat.lt_succ_self L⟩} else ∅
  let Zg : Finset ℝ := Z ∪ R ∪ BL ∪ BR
  let mg : ℝ → ℕ := fun x ↦
    if x ∈ Z then m x - 1 else if x ∈ R then 1 else if x ∈ BL ∪ BR then d + 1 else 0
  have hdisj_BL : Disjoint (Z ∪ R) BL := Finset.disjoint_right.mpr fun x hx hZR ↦ by
    obtain ⟨hb, rfl⟩ := mem_optSing.mp hx
    exact (Finset.mem_union.mp hZR).elim (hbL hb).2.1 fun hR ↦ (hR_oo _ hR).1.ne rfl
  have hdisj_BR : Disjoint (Z ∪ R ∪ BL) BR := Finset.disjoint_right.mpr fun x hx hZRB ↦ by
    obtain ⟨hb, rfl⟩ := mem_optSing.mp hx
    rcases Finset.mem_union.mp hZRB with hZR | hBL
    · exact (Finset.mem_union.mp hZR).elim (hbR hb).2.1 fun hR ↦ (hR_oo _ hR).2.ne' rfl
    · exact (hκ (show (0 : Fin (L + 1)) < ⟨L, _⟩ from Fin.lt_def.mpr (by dsimp; omega))).ne'
        (mem_optSing.mp hBL).2
  have hZg_cc : ↑Zg ⊆ Icc (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) := fun x hx ↦ by
    simp only [Zg, Finset.coe_union, mem_union, Finset.mem_coe] at hx
    rcases hx with ((h | h) | h) | h
    · exact hZ_cc h
    · exact Ioo_subset_Icc_self (hR_oo x h)
    · rw [(mem_optSing.mp h).2]; exact ⟨le_rfl, hκ.monotone (Fin.zero_le _)⟩
    · rw [(mem_optSing.mp h).2]; exact ⟨hκ.monotone (Fin.zero_le _), le_rfl⟩
  have hZg_amb : ↑Zg ⊆ Ioo A B := fun x hx ↦ by
    simp only [Zg, Finset.coe_union, mem_union, Finset.mem_coe] at hx
    rcases hx with ((h | h) | h) | h
    · exact hZ_amb h
    · exact Ioo_subset_Ioo hA hB (hR_oo x h)
    · obtain ⟨hb, rfl⟩ := mem_optSing.mp h; exact (hbL hb).1
    · obtain ⟨hb, rfl⟩ := mem_optSing.mp h; exact (hbR hb).1
  have hZg_mult : HasSplineZeroMult (quotientDerivSystem u) κ (d + 1)
      (fun r ↦ Fin.tail (c r)) Zg mg := fun x hx r hxr ↦ by
    by_cases hxZ : x ∈ Z
    · simp only [mg, hxZ, ↓reduceIte]
      exact ⟨fun hk ↦ by have := (hzm x hxZ r hxr).1 hk; omega,
        cell_vanish_quotient hu (by omega) (hc r) (hZg_amb hx) (hzm x hxZ r hxr).2⟩
    · by_cases hxR : x ∈ R
      · simp only [mg, hxZ, hxR, ↓reduceIte]; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxR
        refine ⟨fun _ ↦ by omega, fun j hj ↦ ?_⟩
        rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero,
          ← deriv_piecewiseCell_div_eq hu hd1 hdn' hL hκ hA hB hmatch (hR_oo (y i) hxR) r hxr,
          hy_deriv i]
      · have hxB : x ∈ BL ∪ BR := by
          simp only [Zg, Finset.mem_union] at hx
          rcases hx with ((h | h) | h) | h
          · exact (hxZ h).elim
          · exact (hxR h).elim
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ h
        simp only [mg, hxZ, hxR, hxB, ↓reduceIte]; refine ⟨fun _ ↦ le_rfl, fun j hj ↦ ?_⟩
        rcases Finset.mem_union.mp hxB with hxL | hxR'
        · obtain ⟨hb, rfl⟩ := mem_optSing.mp hxL
          have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by
            have := hκ.le_iff_le.mp hxr.1
            simp only [Fin.le_def, Fin.val_castSucc, Fin.val_zero] at this; dsimp; omega)
          rw [hr0]; exact (hbL hb).2.2 j hj
        · obtain ⟨hb, rfl⟩ := mem_optSing.mp hxR'
          have hrL : r = ⟨L - 1, by omega⟩ := Fin.ext (by
            have := hκ.le_iff_le.mp hxr.2
            simp only [Fin.le_def, Fin.val_succ] at this; dsimp; omega)
          rw [hrL]; exact (hbR hb).2.2 j hj
  have hbound := ih hZg_cc hZg_amb hZg_mult
  have hsum_Zg : ∑ x ∈ Zg, mg x =
      (∑ x ∈ Z, (m x - 1)) + (k - 1) + (if bL then d + 1 else 0) + (if bR then d + 1 else 0) := by
    rw [show Zg = (Z ∪ R ∪ BL) ∪ BR from rfl, Finset.sum_union hdisj_BR,
      Finset.sum_union hdisj_BL, Finset.sum_union hR_disj, sum_optSing, sum_optSing]
    have h1 : ∑ x ∈ Z, mg x = ∑ x ∈ Z, (m x - 1) := Finset.sum_congr rfl fun x hx ↦ by simp [mg, hx]
    have h2 : ∑ x ∈ R, mg x = k - 1 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun x hx ↦ by
        simp [mg, Finset.disjoint_right.mp hR_disj hx, hx]]; simp [hR_card]
    have h3 : (if bL = true then mg (κ 0) else 0) = if bL = true then d + 1 else 0 := by
      cases bL
      · rfl
      · have hnot := Finset.disjoint_right.mp hdisj_BL (by simp [BL] : κ 0 ∈ BL)
        simp only [Finset.mem_union, not_or] at hnot; simp [mg, BL, hnot.1, hnot.2]
    have h4 : (if bR = true then mg (κ ⟨L, Nat.lt_succ_self L⟩) else 0) =
        if bR = true then d + 1 else 0 := by
      cases bR
      · rfl
      · have hnot := Finset.disjoint_right.mp hdisj_BR
          (by simp [BR] : κ ⟨L, Nat.lt_succ_self L⟩ ∈ BR)
        simp only [Finset.mem_union, not_or] at hnot; simp [mg, BR, hnot.1.1, hnot.1.2]
    omega
  have hsum_rel : ∑ x ∈ Z, m x = (∑ x ∈ Z, (m x - 1)) + k := by
    rw [Finset.sum_congr rfl (g := fun x ↦ (m x - 1) + 1) fun x hx ↦ by
      have := hm_pos x hx; omega, Finset.sum_add_distrib]; simp [k]
  omega

private lemma spline_zero_bound_aux : ∀ (d : ℕ), 1 ≤ d →
    ∀ {n L : ℕ}, d ≤ n → 1 ≤ L →
    ∀ {A B : ℝ} (u : Fin n → ℝ → ℝ), HasNonvanishingWronskiansOn u (Ioo A B) →
    ∀ {κ : Fin (L + 1) → ℝ}, StrictMono κ → A ≤ κ 0 → κ ⟨L, Nat.lt_succ_self L⟩ ≤ B →
    ∀ {c : Fin L → Fin n → ℝ}, (∀ r, c r ≠ 0) → KnotMatched u κ d c →
    ∀ {Z : Finset ℝ}, ↑Z ⊆ Icc (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) → ↑Z ⊆ Ioo A B →
    ∀ {m : ℝ → ℕ}, HasSplineZeroMult u κ d c Z m → ∑ x ∈ Z, m x ≤ (d - 1) + L * (n - d)
  | 0, hd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, _, n, L, hdn, hL, A, B, u, hu, κ, hκ, _, _, c, hc, _, Z, hZ_cc, hZ_amb, m, hm => by
      simpa using spline_zero_bound_base hu hL hκ hc hZ_cc hZ_amb hm
  | d + 2, _, n + 1, L, hdn, hL, A, B, u, hu, κ, hκ, hA, hB, c, hc, hmatch, Z, hZ_cc, hZ_amb, m,
      hm => by
    classical
    have hd1 : 1 ≤ d + 1 := by omega
    have hdn' : d + 1 ≤ n := by omega
    have hstrong : ∀ (L' : ℕ) (hL' : 1 ≤ L')
        (κ' : Fin (L' + 1) → ℝ), StrictMono κ' → A ≤ κ' 0 → κ' ⟨L', Nat.lt_succ_self L'⟩ ≤ B →
        ∀ (c' : Fin L' → Fin (n + 1) → ℝ), (∀ r, c' r ≠ 0) → KnotMatched u κ' (d + 2) c' →
        ∀ (Z' : Finset ℝ), ↑Z' ⊆ Icc (κ' 0) (κ' ⟨L', Nat.lt_succ_self L'⟩) → ↑Z' ⊆ Ioo A B →
        ∀ (m' : ℝ → ℕ), (∀ x ∈ Z', 0 < m' x) → HasSplineZeroMult u κ' (d + 2) c' Z' m' →
        Z'.Nonempty → ∀ (bL bR : Bool),
          (bL = true → κ' 0 ∈ Ioo A B ∧ κ' 0 ∉ Z' ∧
            ∀ j < d + 1, iteratedDeriv j (cellFun (quotientDerivSystem u)
              (Fin.tail (c' ⟨0, by omega⟩))) (κ' 0) = 0) →
          (bR = true → κ' ⟨L', Nat.lt_succ_self L'⟩ ∈ Ioo A B ∧ κ' ⟨L', Nat.lt_succ_self L'⟩ ∉ Z' ∧
            ∀ j < d + 1, iteratedDeriv j (cellFun (quotientDerivSystem u)
              (Fin.tail (c' ⟨L' - 1, by omega⟩))) (κ' ⟨L', Nat.lt_succ_self L'⟩) = 0) →
          (∑ x ∈ Z', m' x) + (if bL then d + 1 else 0) + (if bR then d + 1 else 0) ≤
            (d + 1) + L' * (n - (d + 1)) := by
      intro L'; induction L' using Nat.strong_induction_on with
      | ind L' ihL =>
        intro hL' κ' hκ' hA' hB' c' hc' hmatch' Z' hZ'cc hZ'amb m' hm'pos hzm' hZ'ne bL bR hbL hbR
        have hmatch_tail := knotMatched_tail hu hd1 hdn' hκ' hA' hB' hmatch'
        by_cases hall : ∀ r : Fin L', Fin.tail (c' r) ≠ 0
        · exact spline_zero_bound_active_step hu hd1 hdn' hL' hκ' hA' hB' hc' hmatch' hZ'cc
            hZ'amb hm'pos hzm' hZ'ne bL bR hbL hbR fun hZg_cc hZg_amb hZg_mult ↦ by
              simpa using spline_zero_bound_aux (d + 1) hd1 hdn' hL' (quotientDerivSystem u)
                hu.quotientDerivSystem hκ' hA' hB' hall hmatch_tail hZg_cc hZg_amb hZg_mult
        · push Not at hall; obtain ⟨r₀, hr₀_zero⟩ := hall
          have hc0_ne : c' r₀ 0 ≠ 0 := fun h0 ↦ hc' r₀ (funext fun i ↦ Fin.cases h0
            (fun j ↦ by simpa [Fin.tail] using congrFun hr₀_zero j) i)
          have hno_in_r0 : ∀ x ∈ Z', ¬ (κ' r₀.castSucc ≤ x ∧ x ≤ κ' r₀.succ) := fun x hx hxr ↦ by
            have hf0 := (hzm' x hx r₀ hxr).2 0 (hm'pos x hx)
            rw [iteratedDeriv_zero, cellFun, Fin.sum_univ_succ, Finset.sum_eq_zero (fun j _ ↦ by
              simp [show c' r₀ j.succ = 0 by simpa [Fin.tail] using congrFun hr₀_zero j]),
              add_zero] at hf0
            exact hc0_ne ((mul_eq_zero.mp hf0).resolve_right
              (by simpa using hu.2 1 (by omega) x (hZ'amb hx)))
          let Z1 := Z'.filter (fun x ↦ x < κ' r₀.castSucc)
          let Z2 := Z'.filter (fun x ↦ κ' r₀.succ < x)
          have hZ_split : Z' = Z1 ∪ Z2 := by
            ext x; simp only [Z1, Z2, Finset.mem_union, Finset.mem_filter]
            refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
            rcases lt_or_ge x (κ' r₀.castSucc) with hlt | hge
            · exact Or.inl ⟨hx, hlt⟩
            · exact (lt_or_ge (κ' r₀.succ) x).elim (fun h ↦ Or.inr ⟨hx, h⟩)
                fun h ↦ (hno_in_r0 x hx ⟨hge, h⟩).elim
          have hZ12_disj : Disjoint Z1 Z2 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
            linarith [hκ' (Fin.lt_def.mpr (by simp) : r₀.castSucc < r₀.succ),
              (Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2]
          have hsum_split : ∑ x ∈ Z', m' x = (∑ x ∈ Z1, m' x) + (∑ x ∈ Z2, m' x) := by
            rw [hZ_split, Finset.sum_union hZ12_disj]
          have hzero_cell : cellFun (quotientDerivSystem u) (0 : Fin n → ℝ) = fun _ ↦ 0 := by
            ext t; simp [cellFun]
          have hleft : Z1.Nonempty → (∑ x ∈ Z1, m' x) + (if bL then d + 1 else 0) + (d + 1) ≤
              (d + 1) + r₀.1 * (n - (d + 1)) := fun ⟨x₁, hx₁⟩ ↦ by
            have hr0_pos : 1 ≤ r₀.1 := by
              by_contra h0
              linarith [(Fin.ext (by simp; omega) : r₀.castSucc = 0) ▸ (Finset.mem_filter.mp hx₁).2,
                (hZ'cc (Finset.mem_filter.mp hx₁).1).1]
            have hq : r₀.1 ≤ L' := r₀.isLt.le
            have hr0c : (⟨0 + r₀.1, by omega⟩ : Fin (L' + 1)) = r₀.castSucc := Fin.ext (by simp)
            simpa using ihL (r₀.1 - 0) (by omega) (by omega) (subKnots κ' (Nat.zero_le _) hq)
              (subKnots_strictMono hκ' (Nat.zero_le _) hq) (by simpa [subKnots] using hA')
              (le_trans (hκ'.monotone (Fin.le_def.mpr (by dsimp; omega))) hB')
              (subCoeffs c' (Nat.zero_le _) hq) (fun _ ↦ hc' _)
              (knotMatched_sub hmatch' (Nat.zero_le _) hq) Z1
              (fun x hx ↦ ⟨by simpa [subKnots] using (hZ'cc (Finset.mem_filter.mp hx).1).1,
                by dsimp [subKnots]; rw [hr0c]; exact (Finset.mem_filter.mp hx).2.le⟩)
              (fun x hx ↦ hZ'amb (Finset.mem_filter.mp hx).1) m'
              (fun x hx ↦ hm'pos x (Finset.mem_filter.mp hx).1)
              (hasSplineZeroMult_sub (Finset.filter_subset _ _) hzm' (Nat.zero_le _) hq)
              ⟨x₁, hx₁⟩ bL true
              (fun h ↦ ⟨by simpa [subKnots] using (hbL h).1,
                fun hm ↦ (hbL h).2.1 (by simpa [subKnots] using (Finset.mem_filter.mp hm).1),
                by simpa [subKnots, subCoeffs] using (hbL h).2.2⟩)
              (fun _ ↦ ⟨by
                  simpa [subKnots] using Ioo_subset_Ioo hA' hB' (knot_mem_Ioo hκ' hr0_pos r₀.isLt),
                fun hm ↦ by
                  have hlt := (Finset.mem_filter.mp hm).2; dsimp [subKnots] at hlt
                  rw [hr0c] at hlt; exact lt_irrefl _ hlt,
                fun j hj ↦ by
                  have hm := hmatch_tail (r₀.1 - 1) (by omega) j hj; dsimp only at hm
                  rw [show (⟨r₀.1 - 1 + 1, by omega⟩ : Fin L') = r₀ from Fin.ext (by simp; omega),
                    hr₀_zero, hzero_cell, iteratedDeriv_const, ite_self] at hm
                  simpa [subKnots, subCoeffs, show (⟨r₀.1 - 1 + 1, by omega⟩ : Fin (L' + 1)) =
                    ⟨r₀.1, by omega⟩ from Fin.ext (by simp; omega)] using hm⟩)
          have hright : Z2.Nonempty → (∑ x ∈ Z2, m' x) + (d + 1) + (if bR then d + 1 else 0) ≤
              (d + 1) + (L' - 1 - r₀.1) * (n - (d + 1)) := fun ⟨x₂, hx₂⟩ ↦ by
            have hrem_pos : 1 ≤ L' - 1 - r₀.1 := by
              by_contra h0
              have hs : r₀.succ = ⟨L', Nat.lt_succ_self L'⟩ := Fin.ext (by simp; omega)
              linarith [hs ▸ (Finset.mem_filter.mp hx₂).2, (hZ'cc (Finset.mem_filter.mp hx₂).1).2]
            let p := r₀.1 + 1; have hpL : p ≤ L' := by omega
            have hEqB : (⟨p + (L' - p), by omega⟩ : Fin (L' + 1)) = ⟨L', Nat.lt_succ_self L'⟩ :=
              Fin.ext (by dsimp; omega)
            have hEqC : (⟨p + (L' - p - 1), by omega⟩ : Fin L') = ⟨L' - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hEq0 : (⟨p + 0, by omega⟩ : Fin (L' + 1)) = r₀.succ := Fin.ext (by dsimp [p])
            simpa [show L' - p = L' - 1 - r₀.1 by omega] using
              ihL (L' - p) (by omega) (by omega) (subKnots κ' hpL le_rfl)
                (subKnots_strictMono hκ' hpL le_rfl) (le_trans hA' (hκ'.monotone (Fin.zero_le _)))
                (by simpa [subKnots, hEqB] using hB') (subCoeffs c' hpL le_rfl) (fun _ ↦ hc' _)
                (knotMatched_sub hmatch' hpL le_rfl) Z2
                (fun x hx ↦ ⟨by dsimp [subKnots]; rw [hEq0]; exact (Finset.mem_filter.mp hx).2.le,
                  by simpa [subKnots, hEqB] using (hZ'cc (Finset.mem_filter.mp hx).1).2⟩)
                (fun x hx ↦ hZ'amb (Finset.mem_filter.mp hx).1) m'
                (fun x hx ↦ hm'pos x (Finset.mem_filter.mp hx).1)
                (hasSplineZeroMult_sub (Finset.filter_subset _ _) hzm' hpL le_rfl) ⟨x₂, hx₂⟩ true bR
                (fun _ ↦ ⟨Ioo_subset_Ioo hA' hB' (knot_mem_Ioo hκ' (by dsimp [p]; omega)
                    (by dsimp [p]; omega)),
                  fun hm ↦ by
                    have hlt := (Finset.mem_filter.mp hm).2; dsimp [subKnots] at hlt
                    rw [hEq0] at hlt; exact lt_irrefl _ hlt,
                  fun j hj ↦ by
                    have hm := hmatch_tail r₀.1 (by omega) j hj; dsimp only at hm
                    rw [show (⟨r₀.1, by omega⟩ : Fin L') = r₀ from Fin.ext rfl, hr₀_zero,
                      hzero_cell, iteratedDeriv_const, ite_self] at hm
                    simpa [subKnots, subCoeffs, p] using hm.symm⟩)
                (fun h ↦ ⟨by simpa [subKnots, hEqB] using (hbR h).1,
                  fun hm ↦ (hbR h).2.1
                    (by simpa [subKnots, hEqB] using (Finset.mem_filter.mp hm).1),
                  by simpa [subKnots, subCoeffs, hEqB, hEqC] using (hbR h).2.2⟩)
          by_cases h1 : Z1.Nonempty
          · by_cases h2 : Z2.Nonempty
            · have := hleft h1; have := hright h2
              have : r₀.1 * (n - (d + 1)) + (L' - 1 - r₀.1) * (n - (d + 1)) =
                  (L' - 1) * (n - (d + 1)) := by rw [← Nat.add_mul]; congr 1; omega
              have := Nat.mul_le_mul_right (n - (d + 1)) (Nat.sub_le L' 1); omega
            · have hZ2e := Finset.not_nonempty_iff_eq_empty.mp h2; have := hleft h1
              have : (if bR = true then d + 1 else 0) ≤ d + 1 := by cases bR <;> simp
              have := Nat.mul_le_mul_right (n - (d + 1)) r₀.isLt.le
              rw [hZ2e, Finset.sum_empty, add_zero] at hsum_split; omega
          · have hZ1e := Finset.not_nonempty_iff_eq_empty.mp h1
            have := hright (by rw [hZ_split, hZ1e, Finset.empty_union] at hZ'ne; exact hZ'ne)
            have : (if bL = true then d + 1 else 0) ≤ d + 1 := by cases bL <;> simp
            have := Nat.mul_le_mul_right (n - (d + 1)) (show L' - 1 - r₀.1 ≤ L' by omega)
            rw [hZ1e, Finset.sum_empty, zero_add] at hsum_split; omega
    let Zpos := Z.filter (fun x ↦ 0 < m x)
    have hzero : ∑ x ∈ Z.filter (fun x ↦ ¬ 0 < m x), m x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by have := (Finset.mem_filter.mp hx).2; omega
    rw [show ∑ x ∈ Z, m x = ∑ x ∈ Zpos, m x by
      rw [← Finset.sum_filter_add_sum_filter_not Z (fun x ↦ 0 < m x), hzero, add_zero]]
    by_cases hZne : Zpos.Nonempty
    · simpa [Nat.succ_sub_succ_eq_sub] using hstrong L hL κ hκ hA hB c hc hmatch Zpos
        (fun x hx ↦ hZ_cc (Finset.mem_filter.mp hx).1)
        (fun x hx ↦ hZ_amb (Finset.mem_filter.mp hx).1) m (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        (fun x hx ↦ hm x (Finset.mem_filter.mp hx).1) hZne false false
        (fun h ↦ by simp at h) (fun h ↦ by simp at h)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hZne]; simp

private lemma exists_maximal_active_block {L : ℕ} {P : Fin L → Prop} (hex : ∃ r, P r) :
    ∃ (a b : ℕ) (hab : a < b) (hb : b ≤ L),
      (∀ r : Fin L, a ≤ r.1 → r.1 < b → P r) ∧
      (∀ ha : 0 < a, ¬ P ⟨a - 1, by omega⟩) ∧ (∀ hbL : b < L, ¬ P ⟨b, hbL⟩) := by
  classical
  obtain ⟨r₀, hr₀⟩ := hex
  let S_left := (Finset.range (r₀.1 + 1)).filter fun a ↦ ∀ r : Fin L, a ≤ r.1 → r.1 ≤ r₀.1 → P r
  have hLne : S_left.Nonempty := ⟨r₀.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    fun r h1 h2 ↦ (Fin.ext (by omega) : r = r₀) ▸ hr₀⟩⟩
  let a := S_left.min' hLne; have ha_mem := Finset.mem_filter.mp (Finset.min'_mem S_left hLne)
  have ha_le : a ≤ r₀.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_mem.1)
  let S_right := (Finset.Icc (r₀.1 + 1) L).filter fun b ↦ ∀ r : Fin L, r₀.1 ≤ r.1 → r.1 < b → P r
  have hRne : S_right.Nonempty := ⟨r₀.1 + 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, r₀.isLt⟩, fun r h1 h2 ↦ (Fin.ext (by omega) : r = r₀) ▸ hr₀⟩⟩
  let b := S_right.max' hRne; have hb_mem := Finset.mem_filter.mp (Finset.max'_mem S_right hRne)
  have hb_ge := (Finset.mem_Icc.mp hb_mem.1).1; have hb_le := (Finset.mem_Icc.mp hb_mem.1).2
  refine ⟨a, b, by omega, hb_le,
    fun r h1 h2 ↦ (le_or_gt r.1 r₀.1).elim (ha_mem.2 r h1) (fun h ↦ hb_mem.2 r h.le h2),
    fun ha0 hPa ↦ ?_, fun hbL hPb ↦ ?_⟩
  · have := Finset.min'_le S_left (a - 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      fun r h1 h2 ↦ (eq_or_lt_of_le h1).elim (fun h ↦ (Fin.ext h.symm : r = ⟨a - 1, _⟩) ▸ hPa)
        fun h ↦ ha_mem.2 r (by omega) h2⟩); omega
  · have := Finset.le_max' S_right (b + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun r h1 h2 ↦
        (eq_or_lt_of_le (Nat.lt_succ_iff.mp h2)).elim
          (fun h ↦ (Fin.ext h : r = ⟨b, hbL⟩) ▸ hPb) fun h ↦ hb_mem.2 r h1 h⟩); omega

private lemma sw_active_block_count {n L d a b : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hab : a < b) (hbL : b ≤ L) {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ)
    {t : Fin (chebyshevSplineDim n L d) → ℝ} (ht : StrictMono t)
    (hsw : ∀ i : Fin (chebyshevSplineDim n L d),
      chebyshevSplineKnots κ n d i.1 < t i ∧ t i < chebyshevSplineKnots κ n d (i.1 + n)) :
    ∃ Zint : Finset ℝ,
      (∀ x ∈ Zint, x ∈ Ioo (κ ⟨a, by omega⟩) (κ ⟨b, by omega⟩) ∧ ∃ i, t i = x) ∧
      d + (b - a) * (n - d) ≤ Zint.card + (if 0 < a then d else 0) + (if b < L then d else 0) := by
  classical
  let N := chebyshevSplineDim n L d
  let i_lo : ℕ := if a = 0 then 0 else n + (a - 1) * (n - d)
  let i_hi : ℕ := if b = L then N else b * (n - d)
  let idx := Finset.univ.filter fun i : Fin N ↦ i_lo ≤ i.1 ∧ i.1 < i_hi
  refine ⟨idx.image t, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hidx := (Finset.mem_filter.mp hi).2; refine ⟨⟨?_, ?_⟩, i, rfl⟩
    · by_cases ha0 : a = 0
      · rw [show (⟨a, by omega⟩ : Fin (L + 1)) = 0 from Fin.ext ha0]
        exact (mem_Ioo_of_schoenbergWhitney hd hdn hκ hsw i).1
      · have hnd : 0 < n - d := by
          by_contra h0; push Not at h0; have hnd0 := Nat.le_zero.mp h0
          have hN : N = n := by simp [N, chebyshevSplineDim, hnd0]
          have : i_lo = n := by simp [i_lo, ha0, hnd0]
          have := i.2; omega
        have hlo_lt : i_lo < N := by
          have := Nat.mul_lt_mul_of_pos_right (show a - 1 < L - 1 by omega) hnd
          simp only [i_lo, ha0, ↓reduceIte, N, chebyshevSplineDim]; omega
        have hknot : chebyshevSplineKnots κ n d i_lo = κ ⟨a, by omega⟩ := by
          rw [chebyshevSplineKnots_mid κ (by simp [i_lo, ha0]) hlo_lt (by
            simp only [i_lo, ha0, ↓reduceIte, Nat.add_sub_cancel_left,
              Nat.mul_div_cancel _ hnd]; omega)]
          congr 1; apply Fin.ext
          simp only [i_lo, ha0, ↓reduceIte, Nat.add_sub_cancel_left,
            Nat.mul_div_cancel _ hnd]; omega
        exact lt_of_le_of_lt (hknot ▸ chebyshevSplineKnots_monotone hκ.monotone n d hidx.1)
          (hsw i).1
    · by_cases hb : b = L
      · rw [show (⟨b, by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ from Fin.ext hb]
        exact (mem_Ioo_of_schoenbergWhitney hd hdn hκ hsw i).2
      · have hnd : 0 < n - d := by
          by_contra h0; push Not at h0; have : i_hi = 0 := by simp [i_hi, hb, Nat.le_zero.mp h0]
          omega
        have hlt_b : i.1 < b * (n - d) := by simpa [i_hi, hb] using hidx.2
        have hin_lt : i.1 + n < N := by
          have := Nat.mul_le_mul_right (n - d) (show b ≤ L - 1 by omega)
          simp only [N, chebyshevSplineDim]; omega
        have hdiv := (Nat.div_lt_iff_lt_mul hnd).mpr hlt_b
        have hknot : chebyshevSplineKnots κ n d (i.1 + n) ≤ κ ⟨b, by omega⟩ := by
          rw [chebyshevSplineKnots_mid κ (by omega) hin_lt (by rw [Nat.add_sub_cancel]; omega)]
          exact hκ.monotone (Fin.le_def.mpr (by dsimp; rw [Nat.add_sub_cancel]; omega))
        exact lt_of_lt_of_le (hsw i).2 hknot
  · rw [Finset.card_image_of_injective _ ht.injective]
    have hhi_le : i_hi ≤ N := by
      by_cases hb : b = L
      · simp [i_hi, hb]
      · simp only [i_hi, hb, ↓reduceIte, N, chebyshevSplineDim]
        have := Nat.mul_le_mul_right (n - d) (show b ≤ L - 1 by omega); omega
    rw [Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_Ico.mp hj).2
        hhi_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hj⟩, rfl⟩),
      Nat.card_Ico]
    by_cases ha0 : a = 0 <;> by_cases hb : b = L
    · simp only [i_lo, i_hi, ha0, hb, ↓reduceIte, lt_self_iff_false, Nat.sub_zero, add_zero, N,
        chebyshevSplineDim]
      have : L * (n - d) = (n - d) + (L - 1) * (n - d) := by
        conv_lhs => rw [show L = 1 + (L - 1) by omega, Nat.add_mul, one_mul]
      omega
    · have hb_lt : b < L := by omega
      simp only [i_lo, i_hi, ha0, hb, hb_lt, ↓reduceIte, lt_self_iff_false, Nat.sub_zero, add_zero]
      omega
    · have ha_pos : 0 < a := by omega
      simp only [i_lo, i_hi, ha0, ha_pos, hb, ↓reduceIte, lt_self_iff_false, add_zero, N,
        chebyshevSplineDim]
      have : (L - 1) * (n - d) = (a - 1) * (n - d) + (L - a) * (n - d) := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    · have ha_pos : 0 < a := by omega
      have hb_lt : b < L := by omega
      simp only [i_lo, i_hi, ha0, ha_pos, hb, hb_lt, ↓reduceIte]
      have h1 : b * (n - d) = (a - 1) * (n - d) + (b - a + 1) * (n - d) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h2 : (b - a + 1) * (n - d) = (b - a) * (n - d) + (n - d) := by rw [Nat.add_mul, one_mul]
      omega

/-- **Generalized Schoenberg–Whitney collocation theorem**: if `u : Fin n → ℝ → ℝ` has
nonvanishing leading principal Wronskians on `(κ 0, κ L)` (`1 ≤ L`, `1 ≤ d ≤ n`, `κ` strictly
increasing) and `t : Fin (chebyshevSplineDim n L d) → ℝ` is strictly increasing and satisfies the
interlacing condition `chebyshevSplineKnots κ n d i < t i < chebyshevSplineKnots κ n d (i + n)`,
then any Chebyshevian spline `f` vanishing at every `t i` vanishes identically on `(κ 0, κ L)`. -/
theorem HasNonvanishingWronskiansOn.chebyshevSpline_eq_zero_of_eval_eq_zero
    {n L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (hdn : d ≤ n)
    {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ)
    (hu : HasNonvanishingWronskiansOn u (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)))
    {t : Fin (chebyshevSplineDim n L d) → ℝ} (ht : StrictMono t)
    (hsw : ∀ i : Fin (chebyshevSplineDim n L d),
      chebyshevSplineKnots κ n d i.1 < t i ∧ t i < chebyshevSplineKnots κ n d (i.1 + n))
    {f : ℝ → ℝ} (hf : IsChebyshevSplineOn u κ d f) (heval : ∀ i, f (t i) = 0) :
    ∀ x ∈ Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩), f x = 0 := by
  classical
  choose c hc using hf.2
  have hmatch := knotMatched_of_isChebyshevSplineOn hd hdn hκ hu hf hc
  have hf_eq := spline_eq_piecewiseCell hL hd hdn hκ hu hf hc
  by_contra hnot; push Not at hnot; obtain ⟨x₀, hx₀_oo, hx₀_ne⟩ := hnot
  have hex_active : ∃ r : Fin L, c r ≠ 0 := by
    obtain ⟨r, hxr⟩ := exists_cell_of_mem_Icc hL hκ (Ioo_subset_Icc_self hx₀_oo)
    refine ⟨r, fun h0 ↦ hx₀_ne ?_⟩
    rw [hf_eq x₀ hx₀_oo, piecewiseCell_eq_on_Icc hd hκ hmatch r hxr, h0]; simp [cellFun]
  obtain ⟨a, b, hab, hbL, hact, ha_left, hb_right⟩ := exists_maximal_active_block hex_active
  obtain ⟨Zint, hZint_mem, hge⟩ := sw_active_block_count hL hd hdn hab hbL hκ ht hsw
  let BL : Finset ℝ := if 0 < a then {κ ⟨a, by omega⟩} else ∅
  let BR : Finset ℝ := if b < L then {κ ⟨b, by omega⟩} else ∅
  let Z : Finset ℝ := Zint ∪ BL ∪ BR
  let m : ℝ → ℕ := fun x ↦ if x ∈ Zint then 1 else d
  have hdisj_BL : Disjoint Zint BL := Finset.disjoint_right.mpr fun x hx hm ↦
    (hZint_mem _ hm).1.1.ne (mem_optSing.mp hx).2.symm
  have hdisj_BR : Disjoint (Zint ∪ BL) BR := Finset.disjoint_right.mpr fun x hx hm ↦ by
    obtain ⟨_, rfl⟩ := mem_optSing.mp hx
    rcases Finset.mem_union.mp hm with hI | hL'
    · exact (hZint_mem _ hI).1.2.ne' rfl
    · exact (hκ (show (⟨a, by omega⟩ : Fin (L + 1)) < ⟨b, by omega⟩ from
        Fin.lt_def.mpr hab)).ne' (mem_optSing.mp hL').2
  have hzero_cell : cellFun u (0 : Fin n → ℝ) = fun _ ↦ 0 := by ext s; simp [cellFun]
  have hEqB : (⟨a + (b - a), by omega⟩ : Fin (L + 1)) = ⟨b, by omega⟩ := Fin.ext (by dsimp; omega)
  have hZ_cc : ↑Z ⊆ Icc (subKnots κ hab.le hbL 0)
      (subKnots κ hab.le hbL ⟨b - a, Nat.lt_succ_self _⟩) := fun x hx ↦ by
    simp only [Z, Finset.coe_union, mem_union, Finset.mem_coe] at hx
    rcases hx with (h | h) | h
    · exact ⟨by simpa [subKnots] using (hZint_mem x h).1.1.le,
        by simpa [subKnots, hEqB] using (hZint_mem x h).1.2.le⟩
    · rw [(mem_optSing.mp h).2]
      exact ⟨by simp [subKnots], by simpa [subKnots, hEqB] using
        (hκ (show (⟨a, _⟩ : Fin (L + 1)) < ⟨b, _⟩ from Fin.lt_def.mpr hab)).le⟩
    · rw [(mem_optSing.mp h).2]
      exact ⟨by simpa [subKnots] using
        (hκ (show (⟨a, _⟩ : Fin (L + 1)) < ⟨b, _⟩ from Fin.lt_def.mpr hab)).le,
        by simp [subKnots, hEqB]⟩
  have hZ_amb : ↑Z ⊆ Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩) := fun x hx ↦ by
    simp only [Z, Finset.coe_union, mem_union, Finset.mem_coe] at hx
    rcases hx with (h | h) | h
    · exact Ioo_subset_Ioo (hκ.monotone (Fin.zero_le _))
        (hκ.monotone (Fin.le_def.mpr (by dsimp; omega))) (hZint_mem x h).1
    · obtain ⟨ha0, rfl⟩ := mem_optSing.mp h; exact knot_mem_Ioo hκ ha0 (by omega)
    · obtain ⟨hb, rfl⟩ := mem_optSing.mp h; exact knot_mem_Ioo hκ (by omega) hb
  have hZ_mult : HasSplineZeroMult u (subKnots κ hab.le hbL) d (subCoeffs c hab.le hbL) Z m := by
    intro x hx r hxr
    by_cases hxI : x ∈ Zint
    · simp only [m, hxI, ↓reduceIte]; obtain ⟨_, i, rfl⟩ := hZint_mem x hxI
      refine ⟨fun _ ↦ hd, fun j hj ↦ ?_⟩
      rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero]; dsimp only [subCoeffs]
      have h2 : (⟨a + (r.1 + 1), by omega⟩ : Fin (L + 1)) = (⟨a + r.1, by omega⟩ : Fin L).succ :=
        Fin.ext (by simp; omega)
      have hmem : t i ∈ Icc (κ (⟨a + r.1, by omega⟩ : Fin L).castSucc)
          (κ (⟨a + r.1, by omega⟩ : Fin L).succ) := ⟨hxr.1, h2 ▸ hxr.2⟩
      rw [← piecewiseCell_eq_on_Icc hd hκ hmatch ⟨a + r.1, by omega⟩ hmem,
        ← hf_eq (t i) (hZ_amb hx), heval i]
    · simp only [m, hxI, ↓reduceIte]; refine ⟨fun _ ↦ le_rfl, fun j hj ↦ ?_⟩
      have hxB : x ∈ BL ∪ BR := by
        simp only [Z, Finset.mem_union] at hx
        rcases hx with (h | h) | h
        · exact (hxI h).elim
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
      rcases Finset.mem_union.mp hxB with hxL | hxR
      · obtain ⟨ha0, rfl⟩ := mem_optSing.mp hxL
        have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by
          have h1 := hκ.le_iff_le.mp hxr.1
          simp only [Fin.le_def, Fin.val_castSucc] at h1; dsimp; omega)
        have hm := hmatch (a - 1) (by omega) j hj
        rw [not_ne_iff.mp (ha_left ha0), hzero_cell, iteratedDeriv_const, ite_self,
          show (⟨a - 1 + 1, by omega⟩ : Fin L) = ⟨a, by omega⟩ from Fin.ext (by dsimp; omega),
          show (⟨a - 1 + 1, by omega⟩ : Fin (L + 1)) = ⟨a, by omega⟩ from
            Fin.ext (by dsimp; omega)] at hm
        rw [hr0]; simpa [subCoeffs] using hm.symm
      · obtain ⟨hb, rfl⟩ := mem_optSing.mp hxR
        have hrB : r = ⟨b - a - 1, by omega⟩ := Fin.ext (by
          have h1 := hκ.le_iff_le.mp hxr.2
          simp only [Fin.le_def, Fin.val_succ] at h1; dsimp; omega)
        have hm := hmatch (b - 1) (by omega) j hj
        rw [show (⟨b - 1 + 1, by omega⟩ : Fin L) = ⟨b, hb⟩ from Fin.ext (by dsimp; omega),
          show (⟨b - 1 + 1, by omega⟩ : Fin (L + 1)) = ⟨b, by omega⟩ from Fin.ext (by dsimp; omega),
          not_ne_iff.mp (hb_right hb), hzero_cell, iteratedDeriv_const, ite_self] at hm
        rw [hrB]; simpa [subCoeffs, show (⟨a + (b - a - 1), by omega⟩ : Fin L) = ⟨b - 1, by omega⟩
          from Fin.ext (by dsimp; omega)] using hm
  have hbound := spline_zero_bound_aux d hd hdn (by omega : 1 ≤ b - a) u hu
    (subKnots_strictMono hκ hab.le hbL) (hκ.monotone (Fin.zero_le _))
    (hκ.monotone (Fin.le_def.mpr (by dsimp; omega)))
    (fun r ↦ hact ⟨a + r.1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    (knotMatched_sub hmatch hab.le hbL) hZ_cc hZ_amb hZ_mult
  have hsum_Z : ∑ x ∈ Z, m x = Zint.card + (if 0 < a then d else 0) + (if b < L then d else 0) := by
    rw [show Z = (Zint ∪ BL) ∪ BR from rfl, Finset.sum_union hdisj_BR, Finset.sum_union hdisj_BL,
      sum_optSing, sum_optSing]
    have h1 : ∑ x ∈ Zint, m x = Zint.card := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun x hx ↦ by simp [m, hx]]; simp
    have h2 : (if 0 < a then m (κ ⟨a, by omega⟩) else 0) = if 0 < a then d else 0 := by
      by_cases ha0 : 0 < a <;> [
        (have := Finset.disjoint_right.mp hdisj_BL (by simp [BL, ha0] : κ ⟨a, by omega⟩ ∈ BL);
         simp [m, ha0, this]); simp [ha0]]
    have h3 : (if b < L then m (κ ⟨b, by omega⟩) else 0) = if b < L then d else 0 := by
      by_cases hb : b < L <;> [
        (have hnot := Finset.disjoint_right.mp hdisj_BR (by simp [BR, hb] : κ ⟨b, by omega⟩ ∈ BR);
         simp only [Finset.mem_union, not_or] at hnot; simp [m, hb, hnot.1]); simp [hb]]
    omega
  omega

/-- Evaluation of Chebyshevian splines at `chebyshevSplineDim n L d` Schoenberg–Whitney nodes is
bijective. -/
theorem HasNonvanishingWronskiansOn.chebyshevSpline_eval_bijective
    {n L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (hdn : d ≤ n)
    {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ)
    (hu : HasNonvanishingWronskiansOn u (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)))
    {t : Fin (chebyshevSplineDim n L d) → ℝ} (ht : StrictMono t)
    (hsw : ∀ i : Fin (chebyshevSplineDim n L d),
      chebyshevSplineKnots κ n d i.1 < t i ∧ t i < chebyshevSplineKnots κ n d (i.1 + n)) :
    Function.Bijective (fun (g : chebyshevSplineSubspace u κ d)
      (i : Fin (chebyshevSplineDim n L d)) ↦
      g.1 ⟨t i, mem_Ioo_of_schoenbergWhitney hd hdn hκ hsw i⟩) := by
  have := chebyshevSplineSubspace_finiteDimensional hL hd hdn hκ hu
  let E : chebyshevSplineSubspace u κ d →ₗ[ℝ] (Fin (chebyshevSplineDim n L d) → ℝ) :=
    { toFun := fun g i ↦ g.1 ⟨t i, mem_Ioo_of_schoenbergWhitney hd hdn hκ hsw i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨g, f, hf, hgf⟩ h0; ext ⟨x, hx⟩; change g ⟨x, hx⟩ = 0; rw [hgf ⟨x, hx⟩]
    exact hu.chebyshevSpline_eq_zero_of_eval_eq_zero hL hd hdn hκ ht hsw hf
      (fun i ↦ by have := congrFun h0 i; simpa [E, hgf] using this) x hx
  have hfin : Module.finrank ℝ (chebyshevSplineSubspace u κ d) =
      Module.finrank ℝ (Fin (chebyshevSplineDim n L d) → ℝ) := by
    rw [chebyshevSplineSubspace_finrank hL hd hdn hκ hu, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

end SplineTheory

end Real

/-! ### 3. Complex Chebyshevian Splines and Collocation -/

namespace Complex

/-- A complex-valued function `f : ℝ → ℂ` is a **Chebyshevian spline** on `(κ 0, κ L)` with
respect to a real system `u`, knot grid `κ`, and interior smoothness `d` if `f` is `C^(d - 1)` on
`(κ 0, κ L)` (for `1 ≤ d`) and agrees with a `ℂ`-linear combination of `u` on every open cell. -/
def IsChebyshevSplineOn {n L : ℕ} (u : Fin n → ℝ → ℝ) (κ : Fin (L + 1) → ℝ) (d : ℕ)
    (f : ℝ → ℂ) : Prop :=
  (1 ≤ d → ContDiffOn ℝ ((d - 1 : ℕ) : WithTop ℕ∞) f (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩))) ∧
    ∀ r : Fin L, ∃ c : Fin n → ℂ,
      EqOn f (fun x ↦ ∑ i, c i * (u i x : ℂ)) (Ioo (κ r.castSucc) (κ r.succ))

/-- Definitional characterization of `Complex.IsChebyshevSplineOn`. -/
theorem isChebyshevSplineOn_iff {n L : ℕ} {u : Fin n → ℝ → ℝ}
    {κ : Fin (L + 1) → ℝ} {d : ℕ} {f : ℝ → ℂ} :
    Complex.IsChebyshevSplineOn u κ d f ↔
      (1 ≤ d → ContDiffOn ℝ ((d - 1 : ℕ) : WithTop ℕ∞) f (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩))) ∧
        ∀ r : Fin L, ∃ c : Fin n → ℂ,
          EqOn f (fun x ↦ ∑ i, c i * (u i x : ℂ)) (Ioo (κ r.castSucc) (κ r.succ)) := Iff.rfl

/-- A complex-valued function is a Chebyshevian spline if and only if its real and imaginary parts
are real Chebyshevian splines. -/
@[simp, grind =] theorem isChebyshevSplineOn_iff_re_im {n L : ℕ} {u : Fin n → ℝ → ℝ}
    {κ : Fin (L + 1) → ℝ} {d : ℕ} {f : ℝ → ℂ} :
    Complex.IsChebyshevSplineOn u κ d f ↔
      Real.IsChebyshevSplineOn u κ d (fun x ↦ (f x).re) ∧
      Real.IsChebyshevSplineOn u κ d (fun x ↦ (f x).im) := by
  refine ⟨fun ⟨hcd, hcell⟩ ↦ ⟨⟨fun hd ↦ Complex.reCLM.contDiff.comp_contDiffOn (hcd hd),
      fun r ↦ ?_⟩,
    ⟨fun hd ↦ Complex.imCLM.contDiff.comp_contDiffOn (hcd hd), fun r ↦ ?_⟩⟩,
    fun ⟨⟨hre_cd, hre_cell⟩, ⟨him_cd, him_cell⟩⟩ ↦ ⟨fun hd ↦ ?_, fun r ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := hcell r; exact ⟨fun i ↦ (c i).re, fun x hx ↦ by dsimp only; rw [hc hx]; simp⟩
  · obtain ⟨c, hc⟩ := hcell r; exact ⟨fun i ↦ (c i).im, fun x hx ↦ by dsimp only; rw [hc hx]; simp⟩
  · exact (Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
      ((hre_cd hd).prodMk (him_cd hd))).congr fun x _ ↦
        (Complex.equivRealProdCLM.symm_apply_apply (f x)).symm
  · obtain ⟨a, ha⟩ := hre_cell r; obtain ⟨b, hb⟩ := him_cell r
    refine ⟨fun i ↦ (a i : ℂ) + (b i : ℂ) * Complex.I, fun x hx ↦ Complex.ext ?_ ?_⟩
    · simp [ha hx]
    · simp [hb hx]

/-- **Complex generalized Schoenberg–Whitney collocation theorem**. -/
theorem chebyshevSpline_eq_zero_of_eval_eq_zero {n L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (hdn : d ≤ n)
    {u : Fin n → ℝ → ℝ} {κ : Fin (L + 1) → ℝ} (hκ : StrictMono κ)
    (hu : Real.HasNonvanishingWronskiansOn u (Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩)))
    {t : Fin (Real.chebyshevSplineDim n L d) → ℝ} (ht : StrictMono t)
    (hsw : ∀ i : Fin (Real.chebyshevSplineDim n L d),
      Real.chebyshevSplineKnots κ n d i.1 < t i ∧
      t i < Real.chebyshevSplineKnots κ n d (i.1 + n))
    {f : ℝ → ℂ} (hf : Complex.IsChebyshevSplineOn u κ d f) (heval : ∀ i, f (t i) = 0) :
    ∀ x ∈ Ioo (κ 0) (κ ⟨L, Nat.lt_succ_self L⟩), f x = 0 := by
  obtain ⟨hre, him⟩ := isChebyshevSplineOn_iff_re_im.mp hf
  exact fun x hx ↦ Complex.ext
    (hu.chebyshevSpline_eq_zero_of_eval_eq_zero hL hd hdn hκ ht hsw hre
      (fun i ↦ by simp [heval i]) x hx)
    (hu.chebyshevSpline_eq_zero_of_eval_eq_zero hL hd hdn hκ ht hsw him
      (fun i ↦ by simp [heval i]) x hx)

end Complex
