module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Order
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.OrderClosed

/-!
# One-Dimensional Diffeomorphism Cocycles and Denjoy–Kopell Bounded Distortion

This module develops the logarithmic derivative cocycle, half-open interval contractions,
fundamental-domain telescopic orbit length identities, and the classical Denjoy–Kopell
(Szekeres–Mather) bounded-distortion inequalities for one-dimensional $C^{1+\mathrm{BV}}$ and
$C^2$ diffeomorphisms on half-open intervals $[0, a)$.

## Main declarations

- `Dynamics.IntervalDiffeo.logDerivCocycle`: additive logarithmic derivative cocycle
  $\sum_{k < n} \log (f'(f^{[k]}(x)))$ along forward orbits, together with its two-sided
  $\mathbb{Z}$-extension `Dynamics.IntervalDiffeo.logDerivCocycleInt` on `Equiv.Perm ℝ`.
- `Dynamics.IntervalDiffeo.IsContractionOnHalfOpen`: orientation-preserving topological
  contractions of $[0, a)$ fixing $0$ with $f(x) < x$ on $(0, a)$, with forward and two-sided
  orbit convergence and telescopic fundamental-domain length identities.
- `Dynamics.IntervalDiffeo.boundedVariationDistortion` and
  `Dynamics.IntervalDiffeo.deriv_iterate_div_le_exp_eVariationOn`: Denjoy–Kopell bounded
  distortion for forward iterates of $C^{1+\mathrm{BV}}$ contractions on any fundamental
  interval $[f(x_0), x_0]$, plus the two-sided $\mathbb{Z}$-iterate counterparts
  `Dynamics.IntervalDiffeo.boundedVariationDistortion_int` and
  `Dynamics.IntervalDiffeo.deriv_zpow_div_le_exp_eVariationOn`.
- `Dynamics.IntervalDiffeo.boundedVariationOn_log_deriv_of_contDiffOn_two` and
  `Dynamics.IntervalDiffeo.c2_distortion`: bounded variation of $\log f'$ and uniform
  distortion control for $C^2$ diffeomorphisms.
- `Dynamics.IntervalDiffeo.mobiusContractionMap` and
  `Dynamics.IntervalDiffeo.parabolicPolyMap`: explicit nonlinear hyperbolic and parabolic
  $C^2$ contraction witnesses verifying non-vacuity and nontrivial distortion.

## Source correspondence

References: A. Navas, *Groups of Circle Diffeomorphisms* (Univ. Chicago Press, 2011, Ch. 1 & 4.1);
N. Kopell, *Commuting diffeomorphisms* (Proc. Symp. Pure Math. 14, AMS, 1970, 165–184);
B. Deroin, A. Navas, and C. Rivas, *Groups, Orders, and Dynamics* (2016, Ch. 3).
-/

public section

namespace Dynamics.IntervalDiffeo

open Filter Set Topology

/-! ### Logarithmic derivative cocycle -/

/-- The additive logarithmic derivative cocycle of a map `f : ℝ → ℝ` at forward iterate `n : ℕ`
and point `x : ℝ`, defined as the Birkhoff sum `∑ k ∈ Finset.range n, Real.log (deriv f (f^[k] x))`.
For an orientation-preserving $C^1$ map on an invariant open set, this equals
`Real.log (deriv (f^[n]) x)`. -/
noncomputable def logDerivCocycle (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, Real.log (deriv f (f^[k] x))

lemma logDerivCocycle_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    logDerivCocycle f n x = ∑ k ∈ Finset.range n, Real.log (deriv f (f^[k] x)) := by rfl

@[simp, grind =]
lemma logDerivCocycle_zero (f : ℝ → ℝ) (x : ℝ) : logDerivCocycle f 0 x = 0 := by
  simp [logDerivCocycle_def]

@[simp, grind =]
lemma logDerivCocycle_one (f : ℝ → ℝ) (x : ℝ) :
    logDerivCocycle f 1 x = Real.log (deriv f x) := by
  simp [logDerivCocycle_def]

lemma logDerivCocycle_succ (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    logDerivCocycle f (n + 1) x = logDerivCocycle f n x + Real.log (deriv f (f^[n] x)) := by
  simp [logDerivCocycle_def, Finset.sum_range_succ]

/-- The additive cocycle identity for `logDerivCocycle` along forward iterates:
`logDerivCocycle f (m + n) x = logDerivCocycle f m x + logDerivCocycle f n (f^[m] x)`. -/
theorem logDerivCocycle_add (f : ℝ → ℝ) (m n : ℕ) (x : ℝ) :
    logDerivCocycle f (m + n) x =
      logDerivCocycle f m x + logDerivCocycle f n (f^[m] x) := by
  simp only [logDerivCocycle_def, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm m k, Function.iterate_add_apply]

/-- The two-sided integer logarithmic derivative cocycle of a permutation `e : Equiv.Perm ℝ`
at step `n : ℤ` and point `x : ℝ`. For `n ≥ 0` it agrees with `logDerivCocycle e n x`, and for
`n = -(k + 1)` it equals `-logDerivCocycle e (k + 1) ((e ^ (-(k + 1 : ℤ))) x)`. -/
noncomputable def logDerivCocycleInt (e : Equiv.Perm ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  match n with
  | Int.ofNat k => logDerivCocycle e k x
  | Int.negSucc k => -logDerivCocycle e (k + 1) ((e ^ (-(k + 1 : ℤ))) x)

lemma logDerivCocycleInt_def (e : Equiv.Perm ℝ) (n : ℤ) (x : ℝ) :
    logDerivCocycleInt e n x =
      match n with
      | Int.ofNat k => logDerivCocycle e k x
      | Int.negSucc k => -logDerivCocycle e (k + 1) ((e ^ (-(k + 1 : ℤ))) x) := by rfl

@[simp, grind =]
lemma logDerivCocycleInt_ofNat (e : Equiv.Perm ℝ) (n : ℕ) (x : ℝ) :
    logDerivCocycleInt e (n : ℤ) x = logDerivCocycle e n x := by rfl

@[simp, grind =]
lemma logDerivCocycleInt_zero (e : Equiv.Perm ℝ) (x : ℝ) :
    logDerivCocycleInt e 0 x = 0 := by
  exact logDerivCocycle_zero e x

@[simp, grind =]
lemma logDerivCocycleInt_one (e : Equiv.Perm ℝ) (x : ℝ) :
    logDerivCocycleInt e 1 x = Real.log (deriv e x) := by
  exact logDerivCocycle_one e x

lemma logDerivCocycleInt_neg_ofNat (e : Equiv.Perm ℝ) (n : ℕ) (x : ℝ) :
    logDerivCocycleInt e (-(n : ℤ)) x = -logDerivCocycle e n ((e ^ (-(n : ℤ))) x) := by
  cases n with
  | zero => simp
  | succ k =>
    have hneg : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := rfl
    rw [hneg, logDerivCocycleInt_def]
    dsimp only
    congr 3

private lemma perm_zpow_add_apply (e : Equiv.Perm ℝ) (m n : ℤ) (x : ℝ) :
    (e ^ (m + n)) x = (e ^ n) ((e ^ m) x) := by
  rw [add_comm, zpow_add, Equiv.Perm.coe_mul, Function.comp_apply]

private lemma perm_zpow_natCast_apply (e : Equiv.Perm ℝ) (n : ℕ) (x : ℝ) :
    (e ^ (n : ℤ)) x = (⇑e)^[n] x := by
  rw [zpow_natCast, Equiv.Perm.coe_pow]

private lemma perm_inv_mapsTo {s : Set ℝ} {e : Equiv.Perm ℝ} (hbij : BijOn e s s) :
    MapsTo (⇑e⁻¹) s s := fun y hy ↦ by
  obtain ⟨z, hz, hzy⟩ := hbij.surjOn hy
  have hinv : e⁻¹ y = z := by
    rw [← hzy, Equiv.Perm.inv_def]
    exact e.symm_apply_apply z
  simpa [hinv] using hz

/-- Negation formula for the integer logarithmic derivative cocycle. -/
theorem logDerivCocycleInt_neg (e : Equiv.Perm ℝ) (n : ℤ) (x : ℝ) :
    logDerivCocycleInt e (-n) x = -logDerivCocycleInt e n ((e ^ (-n)) x) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, logDerivCocycleInt_neg_ofNat, logDerivCocycleInt_ofNat]
  | negSucc k =>
    have hneg : -Int.negSucc k = ((k + 1 : ℕ) : ℤ) := rfl
    have hneg' : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    rw [hneg, hneg', logDerivCocycleInt_ofNat, logDerivCocycleInt_neg_ofNat, neg_neg]
    congr 1
    rw [← perm_zpow_add_apply, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id]

/-- The additive cocycle identity for `logDerivCocycleInt` for all `m, n : ℤ`:
`logDerivCocycleInt e (m + n) x = logDerivCocycleInt e m x + logDerivCocycleInt e n ((e ^ m) x)`. -/
theorem logDerivCocycleInt_add (e : Equiv.Perm ℝ) (m n : ℤ) (x : ℝ) :
    logDerivCocycleInt e (m + n) x =
      logDerivCocycleInt e m x + logDerivCocycleInt e n ((e ^ m) x) := by
  have hnat_sub (a b : ℕ) (y : ℝ) :
      logDerivCocycleInt e ((a : ℤ) - (b : ℤ)) y =
        logDerivCocycle e a y - logDerivCocycle e b ((e ^ ((a : ℤ) - (b : ℤ))) y) := by
    by_cases hba : b ≤ a
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      have hsub : ((b + d : ℕ) : ℤ) - (b : ℤ) = (d : ℤ) := by omega
      rw [hsub, logDerivCocycleInt_ofNat, add_comm b d, logDerivCocycle_add,
        perm_zpow_natCast_apply]
      ring
    · push Not at hba
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hba.le
      have hsub : (a : ℤ) - (b : ℤ) = -(d : ℤ) := by omega
      rw [hsub, logDerivCocycleInt_neg_ofNat, hd, add_comm a d, logDerivCocycle_add]
      have hshift : (⇑e)^[d] ((e ^ (-(d : ℤ))) y) = y := by
        rw [← perm_zpow_natCast_apply, ← perm_zpow_add_apply, neg_add_cancel, zpow_zero,
          Equiv.Perm.coe_one, id]
      rw [hshift]
      ring
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, ← Nat.cast_add, logDerivCocycleInt_ofNat,
        perm_zpow_natCast_apply]
      exact logDerivCocycle_add e a b x
    | negSucc b =>
      have hn : Int.negSucc b = -((b + 1 : ℕ) : ℤ) := rfl
      rw [Int.ofNat_eq_natCast, hn, ← sub_eq_add_neg, hnat_sub a (b + 1) x,
        logDerivCocycleInt_ofNat, logDerivCocycleInt_neg_ofNat, sub_eq_add_neg]
      congr 2
      rw [← perm_zpow_add_apply, ← sub_eq_add_neg]
  | negSucc a =>
    have hm : Int.negSucc a = -((a + 1 : ℕ) : ℤ) := rfl
    cases n with
    | ofNat b =>
      rw [Int.ofNat_eq_natCast, hm, add_comm, ← sub_eq_add_neg, hnat_sub b (a + 1) x,
        logDerivCocycleInt_neg_ofNat, logDerivCocycleInt_ofNat]
      have hshift : logDerivCocycle e b ((e ^ (-((a + 1 : ℕ) : ℤ))) x) +
          logDerivCocycle e (a + 1) ((e ^ ((b : ℤ) - ((a + 1 : ℕ) : ℤ))) x) =
          logDerivCocycle e (a + 1) ((e ^ (-((a + 1 : ℕ) : ℤ))) x) +
          logDerivCocycle e b x := by
        have h1 : logDerivCocycle e (b + (a + 1)) ((e ^ (-((a + 1 : ℕ) : ℤ))) x) =
            logDerivCocycle e b ((e ^ (-((a + 1 : ℕ) : ℤ))) x) +
            logDerivCocycle e (a + 1) ((e ^ ((b : ℤ) - ((a + 1 : ℕ) : ℤ))) x) := by
          rw [logDerivCocycle_add, ← perm_zpow_natCast_apply, ← perm_zpow_add_apply,
            sub_eq_add_neg, add_comm (-((a + 1 : ℕ) : ℤ)) (b : ℤ)]
        have h2 : logDerivCocycle e ((a + 1) + b) ((e ^ (-((a + 1 : ℕ) : ℤ))) x) =
            logDerivCocycle e (a + 1) ((e ^ (-((a + 1 : ℕ) : ℤ))) x) +
            logDerivCocycle e b x := by
          rw [logDerivCocycle_add, ← perm_zpow_natCast_apply, ← perm_zpow_add_apply,
            neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id]
        rw [← h1, add_comm b (a + 1), h2]
      linarith
    | negSucc b =>
      have hn : Int.negSucc b = -((b + 1 : ℕ) : ℤ) := rfl
      rw [hm, hn]
      have hsum : -((a + 1 : ℕ) : ℤ) + -((b + 1 : ℕ) : ℤ) = -(((b + 1) + (a + 1) : ℕ) : ℤ) := by
        omega
      rw [hsum, logDerivCocycleInt_neg_ofNat, logDerivCocycleInt_neg_ofNat,
        logDerivCocycleInt_neg_ofNat, logDerivCocycle_add, ← perm_zpow_natCast_apply,
        ← perm_zpow_add_apply, ← perm_zpow_add_apply]
      have hidx1 : -(((b + 1) + (a + 1) : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ) = -((a + 1 : ℕ) : ℤ) := by
        omega
      have hidx2 : -((a + 1 : ℕ) : ℤ) + -((b + 1 : ℕ) : ℤ) = -(((b + 1) + (a + 1) : ℕ) : ℤ) := by
        omega
      rw [hidx1, hidx2]
      ring

/-- Chain rule for forward iterates on an `f`-invariant set `s`: if `f` is differentiable at every
point of `s`, then `f^[n]` has derivative `∏ k ∈ Finset.range n, deriv f (f^[k] x)` at every
`x ∈ s`. -/
theorem hasDerivAt_iterate_eq_prod {s : Set ℝ} {f : ℝ → ℝ} (hmaps : MapsTo f s s)
    (hdiff : ∀ y ∈ s, DifferentiableAt ℝ f y) (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (f^[n]) (∏ k ∈ Finset.range n, deriv f (f^[k] x)) x := by
  induction n with
  | zero =>
    simpa using hasDerivAt_id x
  | succ n ih =>
    rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
    have hfnx : f^[n] x ∈ s := hmaps.iterate n hx
    exact (hdiff (f^[n] x) hfnx).hasDerivAt.comp x ih

/-- Multiplicative chain rule for forward iterates on an `f`-invariant set `s`. -/
theorem deriv_iterate_eq_prod {s : Set ℝ} {f : ℝ → ℝ} (hmaps : MapsTo f s s)
    (hdiff : ∀ y ∈ s, DifferentiableAt ℝ f y) (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    deriv (f^[n]) x = ∏ k ∈ Finset.range n, deriv f (f^[k] x) :=
  (hasDerivAt_iterate_eq_prod hmaps hdiff n hx).deriv

/-- Strict positivity of the derivative of forward iterates on an `f`-invariant set `s`. -/
theorem deriv_iterate_pos {s : Set ℝ} {f : ℝ → ℝ} (hmaps : MapsTo f s s)
    (hdiff : ∀ y ∈ s, DifferentiableAt ℝ f y) (hpos : ∀ y ∈ s, 0 < deriv f y)
    (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    0 < deriv (f^[n]) x := by
  rw [deriv_iterate_eq_prod hmaps hdiff n hx]
  exact Finset.prod_pos fun k _ ↦ hpos _ (hmaps.iterate k hx)

/-- Logarithmic chain rule identifying `Real.log (deriv (f^[n]) x)` with `logDerivCocycle f n x`
for every `x ∈ s` and `n : ℕ`. -/
theorem log_deriv_iterate_eq_logDerivCocycle {s : Set ℝ} {f : ℝ → ℝ} (hmaps : MapsTo f s s)
    (hdiff : ∀ y ∈ s, DifferentiableAt ℝ f y) (hpos : ∀ y ∈ s, 0 < deriv f y)
    (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    Real.log (deriv (f^[n]) x) = logDerivCocycle f n x := by
  rw [deriv_iterate_eq_prod hmaps hdiff n hx, logDerivCocycle_def, Real.log_prod]
  intro k _
  exact (hpos _ (hmaps.iterate k hx)).ne'

/-- Exponential form of the logarithmic derivative cocycle along forward iterates. -/
theorem deriv_iterate_eq_exp_logDerivCocycle {s : Set ℝ} {f : ℝ → ℝ} (hmaps : MapsTo f s s)
    (hdiff : ∀ y ∈ s, DifferentiableAt ℝ f y) (hpos : ∀ y ∈ s, 0 < deriv f y)
    (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    deriv (f^[n]) x = Real.exp (logDerivCocycle f n x) := by
  rw [← log_deriv_iterate_eq_logDerivCocycle hmaps hdiff hpos n hx,
    Real.exp_log (deriv_iterate_pos hmaps hdiff hpos n hx)]

/-- Derivative of the inverse permutation on an open invariant set via the local inverse function
theorem. -/
theorem hasDerivAt_perm_inv {s : Set ℝ} (hs : IsOpen s) {e : Equiv.Perm ℝ}
    (hbij : BijOn e s s) (hcont : ContinuousOn (⇑e⁻¹) s)
    (hdiff : ∀ y ∈ s, DifferentiableAt ℝ e y) (hpos : ∀ y ∈ s, 0 < deriv e y)
    {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (⇑e⁻¹) (deriv e (e⁻¹ x))⁻¹ x := by
  have hinv_mem : e⁻¹ x ∈ s := perm_inv_mapsTo hbij hx
  have hcontAt : ContinuousAt (⇑e⁻¹) x := hcont.continuousAt (hs.mem_nhds hx)
  refine HasDerivAt.of_local_left_inverse hcontAt (hdiff _ hinv_mem).hasDerivAt
    (hpos _ hinv_mem).ne' ?_
  filter_upwards with y
  rw [Equiv.Perm.inv_def]
  exact e.apply_symm_apply y

/-- Logarithmic chain rule for all integer iterates `n : ℤ` of an orientation-preserving $C^1$
permutation `e : Equiv.Perm ℝ` on an open `e`-invariant set `s`. -/
theorem log_deriv_zpow_eq_logDerivCocycleInt {s : Set ℝ} (hs : IsOpen s) {e : Equiv.Perm ℝ}
    (hbij : BijOn e s s) (hcont_inv : ContinuousOn (⇑e⁻¹) s)
    (hdiff : ∀ y ∈ s, DifferentiableAt ℝ e y) (hpos : ∀ y ∈ s, 0 < deriv e y)
    (n : ℤ) {x : ℝ} (hx : x ∈ s) :
    Real.log (deriv (⇑(e ^ n)) x) = logDerivCocycleInt e n x := by
  have hmaps_inv : MapsTo (⇑e⁻¹) s s := perm_inv_mapsTo hbij
  cases n with
  | ofNat k =>
    have hfun : (⇑(e ^ (k : ℤ)) : ℝ → ℝ) = (⇑e)^[k] := by
      funext y
      exact perm_zpow_natCast_apply e k y
    rw [Int.ofNat_eq_natCast, hfun, logDerivCocycleInt_ofNat]
    exact log_deriv_iterate_eq_logDerivCocycle hbij.mapsTo hdiff hpos k hx
  | negSucc k =>
    have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    rw [hneg, logDerivCocycleInt_neg_ofNat]
    have hfun : (⇑(e ^ (-((k + 1 : ℕ) : ℤ))) : ℝ → ℝ) = (⇑e⁻¹)^[k + 1] := by
      funext y
      rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]
    have hdiff_inv : ∀ y ∈ s, DifferentiableAt ℝ (⇑e⁻¹) y := fun y hy ↦
      (hasDerivAt_perm_inv hs hbij hcont_inv hdiff hpos hy).differentiableAt
    have hder_inv : HasDerivAt (⇑(e ^ (-((k + 1 : ℕ) : ℤ))))
        (∏ j ∈ Finset.range (k + 1), deriv (⇑e⁻¹) ((⇑e⁻¹)^[j] x)) x := by
      rw [hfun]
      exact hasDerivAt_iterate_eq_prod hmaps_inv hdiff_inv (k + 1) hx
    have hmem_neg : (e ^ (-((k + 1 : ℕ) : ℤ))) x ∈ s := by
      rw [hfun]
      exact hmaps_inv.iterate (k + 1) hx
    have hder_pos : HasDerivAt ((⇑e)^[k + 1])
        (deriv ((⇑e)^[k + 1]) ((e ^ (-((k + 1 : ℕ) : ℤ))) x))
        ((e ^ (-((k + 1 : ℕ) : ℤ))) x) :=
      (hasDerivAt_iterate_eq_prod hbij.mapsTo hdiff (k + 1) hmem_neg).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (((⇑e)^[k + 1]) ∘ ⇑(e ^ (-((k + 1 : ℕ) : ℤ))))
        (deriv ((⇑e)^[k + 1]) ((e ^ (-((k + 1 : ℕ) : ℤ))) x) *
          deriv (⇑(e ^ (-((k + 1 : ℕ) : ℤ)))) x) x :=
      hder_pos.comp x hder_inv.differentiableAt.hasDerivAt
    have hcomp_id : (((⇑e)^[k + 1]) ∘ ⇑(e ^ (-((k + 1 : ℕ) : ℤ)))) = id := by
      funext y
      simp only [Function.comp_apply, id]
      rw [← perm_zpow_natCast_apply, ← perm_zpow_add_apply, neg_add_cancel, zpow_zero,
        Equiv.Perm.coe_one, id]
    rw [hcomp_id] at hcomp
    have hmul : deriv ((⇑e)^[k + 1]) ((e ^ (-((k + 1 : ℕ) : ℤ))) x) *
        deriv (⇑(e ^ (-((k + 1 : ℕ) : ℤ)))) x = 1 :=
      hcomp.unique (hasDerivAt_id x)
    have hinv_eq : deriv (⇑(e ^ (-((k + 1 : ℕ) : ℤ)))) x =
        (deriv ((⇑e)^[k + 1]) ((e ^ (-((k + 1 : ℕ) : ℤ))) x))⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul
    rw [hinv_eq, Real.log_inv,
      log_deriv_iterate_eq_logDerivCocycle hbij.mapsTo hdiff hpos (k + 1) hmem_neg]

/-- Positivity of `deriv (⇑(e ^ n)) x` for every `n : ℤ` and `x ∈ s` on an open `e`-invariant
set `s`. -/
theorem deriv_zpow_pos {s : Set ℝ} (hs : IsOpen s) {e : Equiv.Perm ℝ}
    (hbij : BijOn e s s) (hcont_inv : ContinuousOn (⇑e⁻¹) s)
    (hdiff : ∀ y ∈ s, DifferentiableAt ℝ e y) (hpos : ∀ y ∈ s, 0 < deriv e y)
    (n : ℤ) {x : ℝ} (hx : x ∈ s) :
    0 < deriv (⇑(e ^ n)) x := by
  have hmaps_inv : MapsTo (⇑e⁻¹) s s := perm_inv_mapsTo hbij
  cases n with
  | ofNat k =>
    have hfun : (⇑(e ^ (k : ℤ)) : ℝ → ℝ) = (⇑e)^[k] := by
      funext y
      exact perm_zpow_natCast_apply e k y
    rw [Int.ofNat_eq_natCast, hfun]
    exact deriv_iterate_pos hbij.mapsTo hdiff hpos k hx
  | negSucc k =>
    have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    rw [hneg]
    have hfun : (⇑(e ^ (-((k + 1 : ℕ) : ℤ))) : ℝ → ℝ) = (⇑e⁻¹)^[k + 1] := by
      funext y
      rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]
    have hdiff_inv : ∀ y ∈ s, DifferentiableAt ℝ (⇑e⁻¹) y := fun y hy ↦
      (hasDerivAt_perm_inv hs hbij hcont_inv hdiff hpos hy).differentiableAt
    have hpos_inv : ∀ y ∈ s, 0 < deriv (⇑e⁻¹) y := fun y hy ↦ by
      rw [(hasDerivAt_perm_inv hs hbij hcont_inv hdiff hpos hy).deriv]
      exact inv_pos.mpr (hpos _ (hmaps_inv hy))
    rw [hfun]
    exact deriv_iterate_pos hmaps_inv hdiff_inv hpos_inv (k + 1) hx

/-! ### Half-open contractions and fundamental-domain telescopic sums -/

/-- A map `f : ℝ → ℝ` is an orientation-preserving topological contraction on the half-open
interval `[0, a)` (`a > 0`) if it maps `[0, a)` into itself, is continuous and strictly increasing
on `[0, a)`, fixes `0`, and satisfies `f x < x` for every `x ∈ (0, a)`. -/
def IsContractionOnHalfOpen (a : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < a ∧ MapsTo f (Ico 0 a) (Ico 0 a) ∧ ContinuousOn f (Ico 0 a) ∧
    StrictMonoOn f (Ico 0 a) ∧ f 0 = 0 ∧ ∀ x ∈ Ioo 0 a, f x < x

lemma isContractionOnHalfOpen_def (a : ℝ) (f : ℝ → ℝ) :
    IsContractionOnHalfOpen a f =
      (0 < a ∧ MapsTo f (Ico 0 a) (Ico 0 a) ∧ ContinuousOn f (Ico 0 a) ∧
        StrictMonoOn f (Ico 0 a) ∧ f 0 = 0 ∧ ∀ x ∈ Ioo 0 a, f x < x) := by rfl

@[simp, grind =]
lemma isContractionOnHalfOpen_iff (a : ℝ) (f : ℝ → ℝ) :
    IsContractionOnHalfOpen a f ↔
      0 < a ∧ MapsTo f (Ico 0 a) (Ico 0 a) ∧ ContinuousOn f (Ico 0 a) ∧
        StrictMonoOn f (Ico 0 a) ∧ f 0 = 0 ∧ ∀ x ∈ Ioo 0 a, f x < x := by rfl

namespace IsContractionOnHalfOpen

variable {a : ℝ} {f : ℝ → ℝ}

lemma pos (hf : IsContractionOnHalfOpen a f) : 0 < a := hf.1

lemma mapsTo (hf : IsContractionOnHalfOpen a f) : MapsTo f (Ico 0 a) (Ico 0 a) := hf.2.1

lemma continuousOn (hf : IsContractionOnHalfOpen a f) : ContinuousOn f (Ico 0 a) := hf.2.2.1

lemma strictMonoOn (hf : IsContractionOnHalfOpen a f) : StrictMonoOn f (Ico 0 a) := hf.2.2.2.1

lemma map_zero (hf : IsContractionOnHalfOpen a f) : f 0 = 0 := hf.2.2.2.2.1

lemma lt_self (hf : IsContractionOnHalfOpen a f) {x : ℝ} (hx : x ∈ Ioo 0 a) : f x < x :=
  hf.2.2.2.2.2 x hx

/-- A contraction on `[0, a)` maps the open interval `(0, a)` into itself. -/
lemma mapsTo_Ioo (hf : IsContractionOnHalfOpen a f) : MapsTo f (Ioo 0 a) (Ioo 0 a) := by
  intro x hx
  refine ⟨?_, (hf.lt_self hx).trans hx.2⟩
  rw [← hf.map_zero]
  exact hf.strictMonoOn ⟨le_rfl, hf.pos⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-- Forward iterates of a contraction on `[0, a)` map `(0, a)` into `(0, a)`. -/
lemma iterate_mem_Ioo (hf : IsContractionOnHalfOpen a f) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 a) :
    f^[n] x ∈ Ioo 0 a :=
  hf.mapsTo_Ioo.iterate n hx

/-- Forward iterates of a contraction on `[0, a)` are strictly increasing on `[0, a)`. -/
lemma strictMonoOn_iterate (hf : IsContractionOnHalfOpen a f) (n : ℕ) :
    StrictMonoOn (f^[n]) (Ico 0 a) := by
  induction n with
  | zero => exact strictMonoOn_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact hf.strictMonoOn.comp ih (hf.mapsTo.iterate n)

/-- Forward iterates of any `x₀ ∈ (0, a)` form a strictly decreasing sequence. -/
lemma strictAnti_iterate (hf : IsContractionOnHalfOpen a f) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 a) :
    StrictAnti (fun n : ℕ ↦ f^[n] x₀) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [Function.iterate_succ_apply']
  exact hf.lt_self (hf.iterate_mem_Ioo n hx₀)

/-- Every forward iterate `f^[n] x₀` of `x₀ ∈ (0, a)` converges to `0` as `n → ∞`. -/
theorem tendsto_iterate_zero (hf : IsContractionOnHalfOpen a f) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 a) :
    Tendsto (fun n : ℕ ↦ f^[n] x₀) atTop (𝓝 0) := by
  have hant : Antitone (fun n : ℕ ↦ f^[n] x₀) := (hf.strictAnti_iterate hx₀).antitone
  have hbdd : BddBelow (range (fun n : ℕ ↦ f^[n] x₀)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (hf.iterate_mem_Ioo n hx₀).1.le⟩
  have hlim : Tendsto (fun n : ℕ ↦ f^[n] x₀) atTop (𝓝 (⨅ n, f^[n] x₀)) :=
    tendsto_atTop_ciInf hant hbdd
  set L := ⨅ n, f^[n] x₀
  have hL0 : 0 ≤ L := le_ciInf fun n ↦ (hf.iterate_mem_Ioo n hx₀).1.le
  have hLx₀ : L ≤ x₀ := ciInf_le hbdd 0
  have hLmem : L ∈ Ico 0 a := ⟨hL0, hLx₀.trans_lt hx₀.2⟩
  have hlim_within : Tendsto (fun n : ℕ ↦ f^[n] x₀) atTop (𝓝[Ico 0 a] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun n ↦ ⟨(hf.iterate_mem_Ioo n hx₀).1.le,
        (hf.iterate_mem_Ioo n hx₀).2⟩)
  have hf_lim : Tendsto (fun n : ℕ ↦ f (f^[n] x₀)) atTop (𝓝 (f L)) :=
    (hf.continuousOn L hLmem).tendsto.comp hlim_within
  have hshift_lim : Tendsto (fun n : ℕ ↦ f (f^[n] x₀)) atTop (𝓝 L) := by
    have : (fun n : ℕ ↦ f (f^[n] x₀)) = fun n : ℕ ↦ f^[n + 1] x₀ := by
      funext n
      exact (Function.iterate_succ_apply' f n x₀).symm
    rw [this]
    exact hlim.comp (tendsto_add_atTop_nat 1)
  have hfix : f L = L := tendsto_nhds_unique hf_lim hshift_lim
  have hL_eq : L = 0 := by
    by_contra hne
    have hposL : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
    exact (hf.lt_self ⟨hposL, hLmem.2⟩).ne hfix
  simpa [hL_eq] using hlim

/-- Finite telescopic orbit-length identity for a contraction on `[0, a)`:
`∑ k ∈ Finset.range n, |f^[k + 1] x₀ - f^[k] x₀| = x₀ - f^[n] x₀`. -/
theorem sum_range_abs_orbit_step (hf : IsContractionOnHalfOpen a f) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 a) (n : ℕ) :
    ∑ k ∈ Finset.range n, |f^[k + 1] x₀ - f^[k] x₀| = x₀ - f^[n] x₀ := by
  have habs : ∀ k : ℕ, |f^[k + 1] x₀ - f^[k] x₀| = f^[k] x₀ - f^[k + 1] x₀ := fun k ↦ by
    have hlt : f^[k + 1] x₀ < f^[k] x₀ := hf.strictAnti_iterate hx₀ (Nat.lt_succ_self k)
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  simp_rw [habs]
  rw [Finset.sum_range_sub' (fun k : ℕ ↦ f^[k] x₀) n, Function.iterate_zero_apply]

/-- The orbit step lengths `|f^[k + 1] x₀ - f^[k] x₀|` are summable over `ℕ` and sum exactly
to `x₀`. -/
theorem hasSum_orbit_step (hf : IsContractionOnHalfOpen a f) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 a) :
    HasSum (fun k : ℕ ↦ |f^[k + 1] x₀ - f^[k] x₀|) x₀ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ abs_nonneg _)]
  simp_rw [hf.sum_range_abs_orbit_step hx₀]
  have h := (tendsto_const_nhds (x := x₀)).sub (hf.tendsto_iterate_zero hx₀)
  simpa using h

/-- The infinite telescopic sum of forward fundamental-domain lengths equals `x₀`. -/
theorem tsum_orbit_step_eq (hf : IsContractionOnHalfOpen a f) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 a) :
    ∑' k : ℕ, |f^[k + 1] x₀ - f^[k] x₀| = x₀ :=
  (hf.hasSum_orbit_step hx₀).tsum_eq

/-- For a bijective contraction `e : Equiv.Perm ℝ` of `[0, a)` onto `[0, a)`, the inverse
`e⁻¹` maps `(0, a)` into `(0, a)`. -/
lemma mapsTo_inv_Ioo {e : Equiv.Perm ℝ} (he : IsContractionOnHalfOpen a e)
    (hbij : BijOn e (Ico 0 a) (Ico 0 a)) :
    MapsTo (⇑e⁻¹) (Ioo 0 a) (Ioo 0 a) := by
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hbij.surjOn ⟨hy.1.le, hy.2⟩
  have hinv : e⁻¹ y = z := by
    rw [← hzy, Equiv.Perm.inv_def]
    exact e.symm_apply_apply z
  rw [hinv]
  refine ⟨?_, hz.2⟩
  by_contra hle
  push Not at hle
  have hz0 : z = 0 := le_antisymm hle hz.1
  rw [hz0, he.map_zero] at hzy
  linarith [hy.1]

/-- For a bijective contraction `e : Equiv.Perm ℝ` of `[0, a)` onto `[0, a)`, every integer
iterate `(e ^ k) x₀` of `x₀ ∈ (0, a)` stays in `(0, a)`. -/
lemma zpow_mem_Ioo {e : Equiv.Perm ℝ} (he : IsContractionOnHalfOpen a e)
    (hbij : BijOn e (Ico 0 a) (Ico 0 a)) (k : ℤ) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 a) :
    (e ^ k) x₀ ∈ Ioo 0 a := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, perm_zpow_natCast_apply]
    exact he.iterate_mem_Ioo n hx₀
  | negSucc n =>
    have hfun : (e ^ Int.negSucc n) x₀ = (⇑e⁻¹)^[n + 1] x₀ := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    rw [hfun]
    exact (he.mapsTo_inv_Ioo hbij).iterate (n + 1) hx₀

/-- For a bijective contraction `e : Equiv.Perm ℝ` of `[0, a)` onto `[0, a)`, the inverse
`e⁻¹` is strictly increasing on `[0, a)`. -/
lemma strictMonoOn_inv {e : Equiv.Perm ℝ} (he : IsContractionOnHalfOpen a e)
    (hbij : BijOn e (Ico 0 a) (Ico 0 a)) :
    StrictMonoOn (⇑e⁻¹) (Ico 0 a) := by
  have hmaps_inv : MapsTo (⇑e⁻¹) (Ico 0 a) (Ico 0 a) := perm_inv_mapsTo hbij
  intro x hx y hy hxy
  by_contra hge
  push Not at hge
  have hle : e (e⁻¹ y) ≤ e (e⁻¹ x) :=
    he.strictMonoOn.monotoneOn (hmaps_inv hy) (hmaps_inv hx) hge
  rw [Equiv.Perm.inv_def, e.apply_symm_apply, e.apply_symm_apply] at hle
  linarith

/-- For a bijective contraction `e : Equiv.Perm ℝ` of `[0, a)` onto `[0, a)`, the inverse
`e⁻¹` is continuous on `[0, a)` (and hence on `(0, a)`). -/
lemma continuousOn_inv {e : Equiv.Perm ℝ} (he : IsContractionOnHalfOpen a e)
    (hbij : BijOn e (Ico 0 a) (Ico 0 a)) :
    ContinuousOn (⇑e⁻¹) (Ico 0 a) := by
  have hmaps_inv : MapsTo (⇑e⁻¹) (Ico 0 a) (Ico 0 a) := perm_inv_mapsTo hbij
  have hmono_inv := he.strictMonoOn_inv hbij
  let iso : Ico (0 : ℝ) a ≃o Ico (0 : ℝ) a :=
    { toFun := fun x ↦ ⟨e⁻¹ x.1, hmaps_inv x.2⟩
      invFun := fun x ↦ ⟨e x.1, he.mapsTo x.2⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only; rw [Equiv.Perm.inv_def]; exact e.apply_symm_apply x.1)
      right_inv := fun x ↦ Subtype.ext (by
        dsimp only; rw [Equiv.Perm.inv_def]; exact e.symm_apply_apply x.1)
      map_rel_iff' := by
        intro x y
        exact hmono_inv.le_iff_le x.2 y.2 }
  have hcont_sub : Continuous (fun x : Ico (0 : ℝ) a ↦ (iso x : ℝ)) :=
    continuous_subtype_val.comp iso.toHomeomorph.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  exact hcont_sub

/-- For a bijective contraction `e : Equiv.Perm ℝ` of `[0, a)` onto `[0, a)`, the two-sided
orbit `k : ℤ ↦ (e ^ k) x₀` of any `x₀ ∈ (0, a)` is strictly decreasing in `k ∈ ℤ`. -/
lemma strictAnti_zpow {e : Equiv.Perm ℝ} (he : IsContractionOnHalfOpen a e)
    (hbij : BijOn e (Ico 0 a) (Ico 0 a)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 a) :
    StrictAnti (fun k : ℤ ↦ (e ^ k) x₀) := by
  refine strictAnti_int_of_succ_lt fun k ↦ ?_
  rw [perm_zpow_add_apply, zpow_one]
  exact he.lt_self (he.zpow_mem_Ioo hbij k hx₀)

/-- For a bijective contraction `e : Equiv.Perm ℝ` of `[0, a)` onto `[0, a)`, the backward
iterates `(e ^ (-(n : ℤ))) x₀` converge to `a` as `n → ∞`. -/
theorem tendsto_zpow_neg_right {e : Equiv.Perm ℝ} (he : IsContractionOnHalfOpen a e)
    (hbij : BijOn e (Ico 0 a) (Ico 0 a)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 a) :
    Tendsto (fun n : ℕ ↦ (e ^ (-(n : ℤ))) x₀) atTop (𝓝 a) := by
  have hmono : Monotone (fun n : ℕ ↦ (e ^ (-(n : ℤ))) x₀) := by
    intro m n hmn
    have hle : (-(n : ℤ)) ≤ -(m : ℤ) := by omega
    exact (he.strictAnti_zpow hbij hx₀).antitone hle
  have hmem_Ioo : ∀ n : ℕ, (e ^ (-(n : ℤ))) x₀ ∈ Ioo 0 a := fun n ↦
    he.zpow_mem_Ioo hbij (-(n : ℤ)) hx₀
  have hbdd : BddAbove (range (fun n : ℕ ↦ (e ^ (-(n : ℤ))) x₀)) :=
    ⟨a, by rintro _ ⟨n, rfl⟩; exact (hmem_Ioo n).2.le⟩
  set L : ℝ := ⨆ n : ℕ, (e ^ (-(n : ℤ))) x₀
  have hlim : Tendsto (fun n : ℕ ↦ (e ^ (-(n : ℤ))) x₀) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hmono hbdd
  have hLx₀ : x₀ ≤ L := by
    have h0 : (e ^ (-((0 : ℕ) : ℤ))) x₀ ≤ L := le_ciSup hbdd 0
    simpa using h0
  have hLa : L ≤ a := ciSup_le fun n ↦ (hmem_Ioo n).2.le
  have hL_eq : L = a := by
    by_contra hne
    have hLlt : L < a := lt_of_le_of_ne hLa hne
    have hLmem : L ∈ Ico 0 a := ⟨hx₀.1.le.trans hLx₀, hLlt⟩
    have hlim_within : Tendsto (fun n : ℕ ↦ (e ^ (-(n : ℤ))) x₀) atTop (𝓝[Ico 0 a] L) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun n ↦ ⟨(hmem_Ioo n).1.le, (hmem_Ioo n).2⟩)
    have he_lim : Tendsto (fun n : ℕ ↦ e ((e ^ (-(n : ℤ))) x₀)) atTop (𝓝 (e L)) :=
      (he.continuousOn L hLmem).tendsto.comp hlim_within
    have hshift : Tendsto (fun n : ℕ ↦ e ((e ^ (-((n + 1 : ℕ) : ℤ))) x₀)) atTop (𝓝 (e L)) :=
      he_lim.comp (tendsto_add_atTop_nat 1)
    have hEq : (fun n : ℕ ↦ e ((e ^ (-((n + 1 : ℕ) : ℤ))) x₀)) =
        fun n : ℕ ↦ (e ^ (-(n : ℤ))) x₀ := by
      funext n
      calc e ((e ^ (-((n + 1 : ℕ) : ℤ))) x₀)
          = (e ^ (1 : ℤ)) ((e ^ (-((n + 1 : ℕ) : ℤ))) x₀) := by rw [zpow_one]
        _ = (e ^ (-((n + 1 : ℕ) : ℤ) + 1)) x₀ := (perm_zpow_add_apply e _ 1 x₀).symm
        _ = (e ^ (-(n : ℤ))) x₀ := by congr 2; omega
    rw [hEq] at hshift
    have hfix : e L = L := tendsto_nhds_unique hshift hlim
    exact (he.lt_self ⟨hx₀.1.trans_le hLx₀, hLlt⟩).ne hfix
  simpa [hL_eq] using hlim

/-- The two-sided `ℤ`-indexed fundamental-domain step lengths `|(e ^ (k + 1)) x₀ - (e ^ k) x₀|`
of a bijective contraction on `[0, a)` are summable over `ℤ` and sum to `a`. -/
theorem hasSum_zpow_step {e : Equiv.Perm ℝ} (he : IsContractionOnHalfOpen a e)
    (hbij : BijOn e (Ico 0 a) (Ico 0 a)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 a) :
    HasSum (fun k : ℤ ↦ |(e ^ (k + 1)) x₀ - (e ^ k) x₀|) a := by
  let g : ℤ → ℝ := fun k ↦ |(e ^ (k + 1)) x₀ - (e ^ k) x₀|
  have hpos_part : HasSum (fun n : ℕ ↦ g (Int.ofNat n)) x₀ := by
    have hEq : (fun n : ℕ ↦ g (Int.ofNat n)) =
        fun n : ℕ ↦ |(⇑e)^[n + 1] x₀ - (⇑e)^[n] x₀| := by
      funext n
      simp only [g, Int.ofNat_eq_natCast]
      rw [← Nat.cast_succ, perm_zpow_natCast_apply, perm_zpow_natCast_apply]
    rw [hEq]
    exact he.hasSum_orbit_step hx₀
  have hneg_part : HasSum (fun n : ℕ ↦ g (Int.negSucc n)) (a - x₀) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ abs_nonneg _)]
    have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, g (Int.negSucc n) =
        (e ^ (-(N : ℤ))) x₀ - x₀ := by
      intro N
      have hterm : ∀ n : ℕ, g (Int.negSucc n) =
          (e ^ (-((n + 1 : ℕ) : ℤ))) x₀ - (e ^ (-(n : ℤ))) x₀ := fun n ↦ by
        simp only [g]
        have h1 : Int.negSucc n + 1 = -(n : ℤ) := by omega
        have h2 : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
        rw [h1, h2]
        have hlt : (e ^ (-(n : ℤ))) x₀ < (e ^ (-((n + 1 : ℕ) : ℤ))) x₀ :=
          he.strictAnti_zpow hbij hx₀ (by omega)
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun n : ℕ ↦ (e ^ (-(n : ℤ))) x₀) N, Nat.cast_zero, neg_zero,
        zpow_zero, Equiv.Perm.coe_one, id]
    have hsum_eq : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, g (Int.negSucc n)) =
        fun N : ℕ ↦ (e ^ (-(N : ℤ))) x₀ - x₀ := funext hsum
    rw [hsum_eq]
    exact (he.tendsto_zpow_neg_right hbij hx₀).sub tendsto_const_nhds
  let g₁ : ℤ → ℝ := fun k ↦ if 0 ≤ k then g k else 0
  let g₂ : ℤ → ℝ := fun k ↦ if k < 0 then g k else 0
  have hg₁ : HasSum g₁ x₀ := by
    refine (Function.Injective.hasSum_iff (g := Int.ofNat) (f := g₁)
      (fun m n h ↦ Int.ofNat.inj h) ?_).mp ?_
    · intro k hk
      cases k with
      | ofNat n => exact (hk ⟨n, rfl⟩).elim
      | negSucc n => simp [g₁]
    · convert hpos_part using 1
      funext n
      simp [g₁]
  have hg₂ : HasSum g₂ (a - x₀) := by
    refine (Function.Injective.hasSum_iff (g := Int.negSucc) (f := g₂)
      (fun m n h ↦ Int.negSucc.inj h) ?_).mp ?_
    · intro k hk
      cases k with
      | ofNat n => simp [g₂]
      | negSucc n => exact (hk ⟨n, rfl⟩).elim
    · convert hneg_part using 1
      funext n
      simp [g₂]
  have hsum_add := hg₁.add hg₂
  have hfun_eq : (fun k : ℤ ↦ g₁ k + g₂ k) = g := by
    funext k
    simp only [g₁, g₂]
    by_cases hk : 0 ≤ k
    · have hnot : ¬ k < 0 := not_lt.mpr hk
      simp [hk, hnot]
    · have hlt : k < 0 := lt_of_not_ge hk
      simp [hk, hlt]
  simpa [hfun_eq, add_sub_cancel] using hsum_add

/-- The two-sided `ℤ`-indexed telescopic sum of fundamental-domain lengths equals `a`. -/
theorem tsum_zpow_step_eq {e : Equiv.Perm ℝ} (he : IsContractionOnHalfOpen a e)
    (hbij : BijOn e (Ico 0 a) (Ico 0 a)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 a) :
    ∑' k : ℤ, |(e ^ (k + 1)) x₀ - (e ^ k) x₀| = a :=
  (he.hasSum_zpow_step hbij hx₀).tsum_eq

end IsContractionOnHalfOpen

/-! ### Denjoy–Kopell bounded-variation distortion inequalities -/

/-- The sum of oscillations `∑ k < n, edist (φ (x k)) (φ (y k))` over pairs `(x k, y k)`
lying in pairwise ordered intervals `[l k, r k] ⊆ s` (`r k ≤ l (k + 1)`) is bounded above by
`eVariationOn φ s`. -/
theorem sum_edist_le_eVariationOn_of_ordered_intervals {φ : ℝ → ℝ} {s : Set ℝ}
    {l r x y : ℕ → ℝ} {n : ℕ}
    (hlr : ∀ k < n, l k ≤ r k)
    (hstep : ∀ k, k + 1 < n → r k ≤ l (k + 1))
    (hx : ∀ k < n, x k ∈ Icc (l k) (r k))
    (hy : ∀ k < n, y k ∈ Icc (l k) (r k))
    (hsub : ∀ k < n, Icc (l k) (r k) ⊆ s) :
    ∑ k ∈ Finset.range n, edist (φ (x k)) (φ (y k)) ≤ eVariationOn φ s := by
  cases n with
  | zero => simp
  | succ m =>
    let w : ℕ → ℝ := fun j ↦
      if j % 2 = 0 then min (x (j / 2)) (y (j / 2)) else max (x (j / 2)) (y (j / 2))
    have hw_even : ∀ k, w (2 * k) = min (x k) (y k) := fun k ↦ by
      simp [w, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hw_odd : ∀ k, w (2 * k + 1) = max (x k) (y k) := fun k ↦ by
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [w, hmod, hdiv]
    have hw_mem : ∀ j ≤ 2 * m + 1, w j ∈ s := by
      intro j hj
      have hk : j / 2 < m + 1 := by omega
      have hxmin : min (x (j / 2)) (y (j / 2)) ∈ Icc (l (j / 2)) (r (j / 2)) :=
        ⟨le_min (hx _ hk).1 (hy _ hk).1, min_le_of_left_le (hx _ hk).2⟩
      have hxmax : max (x (j / 2)) (y (j / 2)) ∈ Icc (l (j / 2)) (r (j / 2)) :=
        ⟨le_max_of_le_left (hx _ hk).1, max_le (hx _ hk).2 (hy _ hk).2⟩
      by_cases hpar : j % 2 = 0
      · simp only [w, hpar, ite_true]
        exact hsub _ hk hxmin
      · simp only [w, hpar, ite_false]
        exact hsub _ hk hxmax
    have hw_mono : MonotoneOn w (Iic (2 * m + 1)) := by
      have hsucc : ∀ j < 2 * m + 1, w j ≤ w (j + 1) := by
        intro j hj
        by_cases hpar : j % 2 = 0
        · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
          rw [hw_even, hw_odd]
          exact min_le_max
        · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
          have hk1 : k + 1 < m + 1 := by omega
          have hk : k < m + 1 := by omega
          have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
          rw [hw_odd, h2, hw_even]
          exact (max_le (hx k hk).2 (hy k hk).2).trans
            ((hstep k hk1).trans (le_min (hx (k + 1) hk1).1 (hy (k + 1) hk1).1))
      intro i hi j hj hij
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep_le : w (i + d) ≤ w (i + d + 1) := hsucc (i + d) (by
          change i + (d + 1) ≤ 2 * m + 1 at hj; omega)
        exact (ih (by change i + d ≤ 2 * m + 1; change i + (d + 1) ≤ 2 * m + 1 at hj; omega)
          (Nat.le_add_right i d)).trans hstep_le
    have hvar := eVariationOn.sum_le_of_monotoneOn_Iic (f := φ) hw_mono hw_mem
    have hpair : ∀ k ∈ Finset.range (m + 1),
        edist (φ (x k)) (φ (y k)) = edist (φ (w (2 * k + 1))) (φ (w (2 * k))) := fun k _ ↦ by
      rw [hw_even, hw_odd]
      rcases le_total (x k) (y k) with hxy | hyx
      · rw [min_eq_left hxy, max_eq_right hxy, edist_comm]
      · rw [min_eq_right hyx, max_eq_left hyx]
    calc ∑ k ∈ Finset.range (m + 1), edist (φ (x k)) (φ (y k))
        = ∑ k ∈ Finset.range (m + 1), edist (φ (w (2 * k + 1))) (φ (w (2 * k))) :=
          Finset.sum_congr rfl hpair
      _ = ∑ j ∈ (Finset.range (m + 1)).image (fun k ↦ 2 * k),
            edist (φ (w (j + 1))) (φ (w j)) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          dsimp only at hab
          omega
      _ ≤ ∑ j ∈ Finset.range (2 * m + 1), edist (φ (w (j + 1))) (φ (w j)) := by
          refine Finset.sum_le_sum_of_subset ?_
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk ⊢
          omega
      _ ≤ eVariationOn φ s := hvar

/-- Real-valued oscillation sum bound over decreasing chains of intervals `[l k, r k] ⊆ s`
(`r (k + 1) ≤ l k`) when `φ` has bounded variation on `s`. -/
theorem sum_abs_sub_le_eVariationOn_of_antitone_intervals {φ : ℝ → ℝ} {s : Set ℝ}
    (hbv : BoundedVariationOn φ s) {l r x y : ℕ → ℝ} {n : ℕ}
    (hlr : ∀ k < n, l k ≤ r k)
    (hstep : ∀ k, k + 1 < n → r (k + 1) ≤ l k)
    (hx : ∀ k < n, x k ∈ Icc (l k) (r k))
    (hy : ∀ k < n, y k ∈ Icc (l k) (r k))
    (hsub : ∀ k < n, Icc (l k) (r k) ⊆ s) :
    ∑ k ∈ Finset.range n, |φ (x k) - φ (y k)| ≤ (eVariationOn φ s).toReal := by
  let l' : ℕ → ℝ := fun k ↦ l (n - 1 - k)
  let r' : ℕ → ℝ := fun k ↦ r (n - 1 - k)
  let x' : ℕ → ℝ := fun k ↦ x (n - 1 - k)
  let y' : ℕ → ℝ := fun k ↦ y (n - 1 - k)
  have hed : ∑ k ∈ Finset.range n, edist (φ (x' k)) (φ (y' k)) ≤ eVariationOn φ s := by
    refine sum_edist_le_eVariationOn_of_ordered_intervals
      (fun k hk ↦ hlr _ (by omega))
      (fun k hk ↦ ?_)
      (fun k hk ↦ hx _ (by omega))
      (fun k hk ↦ hy _ (by omega))
      (fun k hk ↦ hsub _ (by omega))
    have hidx : n - 1 - (k + 1) + 1 = n - 1 - k := by omega
    have hstep' := hstep (n - 1 - (k + 1)) (by omega)
    simpa [l', r', hidx] using hstep'
  have hrev : ∑ k ∈ Finset.range n, edist (φ (x k)) (φ (y k)) =
      ∑ k ∈ Finset.range n, edist (φ (x' k)) (φ (y' k)) := by
    symm
    exact Finset.sum_range_reflect (fun k ↦ edist (φ (x k)) (φ (y k))) n
  rw [← hrev] at hed
  have htoReal : (∑ k ∈ Finset.range n, edist (φ (x k)) (φ (y k))).toReal ≤
      (eVariationOn φ s).toReal :=
    ENNReal.toReal_mono hbv hed
  have hsum_eq : (∑ k ∈ Finset.range n, edist (φ (x k)) (φ (y k))).toReal =
      ∑ k ∈ Finset.range n, |φ (x k) - φ (y k)| := by
    rw [ENNReal.toReal_sum (fun k _ ↦ edist_ne_top _ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [edist_dist, Real.dist_eq]
  simpa [hsum_eq] using htoReal

/-- **Denjoy–Kopell bounded-distortion inequality ($C^{1+\mathrm{BV}}$ forward iterates)**:
if `f` is an orientation-preserving contraction on `[0, a)` with `log ∘ deriv f` of bounded
variation on `(0, x₀]` (`x₀ ∈ (0, a)`), then for every `n : ℕ` and all `x, y` in the fundamental
interval `[f x₀, x₀]`, the logarithmic derivative cocycle differs by at most the total variation
of `log ∘ deriv f` on `(0, x₀]`. -/
theorem boundedVariationDistortion {a x₀ : ℝ} {f : ℝ → ℝ}
    (hf : IsContractionOnHalfOpen a f) (hx₀ : x₀ ∈ Ioo 0 a)
    (hbv : BoundedVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc 0 x₀))
    (n : ℕ) {x y : ℝ} (hx : x ∈ Icc (f x₀) x₀) (hy : y ∈ Icc (f x₀) x₀) :
    |logDerivCocycle f n x - logDerivCocycle f n y| ≤
      (eVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc 0 x₀)).toReal := by
  have hfx₀ : f x₀ ∈ Ioo 0 a := hf.mapsTo_Ioo hx₀
  have hsub_fund : Icc (f x₀) x₀ ⊆ Ico 0 a :=
    Icc_subset_Ico hfx₀.1.le hx₀.2
  have hstep_sum : |logDerivCocycle f n x - logDerivCocycle f n y| ≤
      ∑ k ∈ Finset.range n,
        |Real.log (deriv f (f^[k] x)) - Real.log (deriv f (f^[k] y))| := by
    rw [logDerivCocycle_def, logDerivCocycle_def, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  refine hstep_sum.trans ?_
  refine sum_abs_sub_le_eVariationOn_of_antitone_intervals hbv
    (l := fun k ↦ f^[k + 1] x₀) (r := fun k ↦ f^[k] x₀)
    (x := fun k ↦ f^[k] x) (y := fun k ↦ f^[k] y)
    (fun k _ ↦ (hf.strictAnti_iterate hx₀ (Nat.lt_succ_self k)).le)
    (fun k _ ↦ le_rfl)
    (fun k _ ↦ ?_)
    (fun k _ ↦ ?_)
    (fun k _ ↦ ?_)
  · have hmono := (hf.strictMonoOn_iterate k).monotoneOn
    exact ⟨Function.iterate_succ_apply f k x₀ ▸ hmono (hsub_fund ⟨le_rfl, (hf.lt_self hx₀).le⟩)
      (hsub_fund hx) hx.1, hmono (hsub_fund hx) ⟨hx₀.1.le, hx₀.2⟩ hx.2⟩
  · have hmono := (hf.strictMonoOn_iterate k).monotoneOn
    exact ⟨Function.iterate_succ_apply f k x₀ ▸ hmono (hsub_fund ⟨le_rfl, (hf.lt_self hx₀).le⟩)
      (hsub_fund hy) hy.1, hmono (hsub_fund hy) ⟨hx₀.1.le, hx₀.2⟩ hy.2⟩
  · intro t ht
    exact ⟨(hf.iterate_mem_Ioo (k + 1) hx₀).1.trans_le ht.1,
      ht.2.trans ((hf.strictAnti_iterate hx₀).antitone (Nat.zero_le k))⟩

/-- Multiplicative derivative-ratio form of the Denjoy–Kopell bounded-distortion inequality
for forward iterates `n : ℕ`. -/
theorem deriv_iterate_div_le_exp_eVariationOn {a x₀ : ℝ} {f : ℝ → ℝ}
    (hf : IsContractionOnHalfOpen a f) (hx₀ : x₀ ∈ Ioo 0 a)
    (hdiff : ∀ t ∈ Ioo 0 a, DifferentiableAt ℝ f t)
    (hpos : ∀ t ∈ Ioo 0 a, 0 < deriv f t)
    (hbv : BoundedVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc 0 x₀))
    (n : ℕ) {x y : ℝ} (hx : x ∈ Icc (f x₀) x₀) (hy : y ∈ Icc (f x₀) x₀) :
    deriv (f^[n]) x / deriv (f^[n]) y ≤
      Real.exp (eVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc 0 x₀)).toReal := by
  have hfx₀ : f x₀ ∈ Ioo 0 a := hf.mapsTo_Ioo hx₀
  have hx_ioo : x ∈ Ioo 0 a := ⟨hfx₀.1.trans_le hx.1, hx.2.trans_lt hx₀.2⟩
  have hy_ioo : y ∈ Ioo 0 a := ⟨hfx₀.1.trans_le hy.1, hy.2.trans_lt hx₀.2⟩
  rw [deriv_iterate_eq_exp_logDerivCocycle hf.mapsTo_Ioo hdiff hpos n hx_ioo,
    deriv_iterate_eq_exp_logDerivCocycle hf.mapsTo_Ioo hdiff hpos n hy_ioo,
    ← Real.exp_sub]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans
    (boundedVariationDistortion hf hx₀ hbv n hx hy))

/-- **Two-sided Denjoy–Kopell bounded-distortion inequality (`n : ℤ`)**: for a bijective
contraction `e : Equiv.Perm ℝ` of `[0, a)` onto `[0, a)` whose `log ∘ deriv e` has bounded
variation on `(0, a)`, the logarithmic derivative cocycle `logDerivCocycleInt e n` has uniformly
bounded oscillation on any fundamental interval `[e x₀, x₀]` across all `n : ℤ`. -/
theorem boundedVariationDistortion_int {a x₀ : ℝ} {e : Equiv.Perm ℝ}
    (he : IsContractionOnHalfOpen a e) (hbij : BijOn e (Ico 0 a) (Ico 0 a))
    (hx₀ : x₀ ∈ Ioo 0 a)
    (hbv : BoundedVariationOn (fun t ↦ Real.log (deriv e t)) (Ioo 0 a))
    (n : ℤ) {x y : ℝ} (hx : x ∈ Icc (e x₀) x₀) (hy : y ∈ Icc (e x₀) x₀) :
    |logDerivCocycleInt e n x - logDerivCocycleInt e n y| ≤
      (eVariationOn (fun t ↦ Real.log (deriv e t)) (Ioo 0 a)).toReal := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, logDerivCocycleInt_ofNat, logDerivCocycleInt_ofNat]
    have hsub : Ioc 0 x₀ ⊆ Ioo 0 a := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hx₀.2⟩
    have hbv' : BoundedVariationOn (fun t ↦ Real.log (deriv e t)) (Ioc 0 x₀) := hbv.mono hsub
    exact (boundedVariationDistortion he hx₀ hbv' k hx hy).trans
      (ENNReal.toReal_mono hbv (eVariationOn.mono _ hsub))
  | negSucc k =>
    have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    rw [hneg, logDerivCocycleInt_neg_ofNat, logDerivCocycleInt_neg_ofNat]
    have hrew : -logDerivCocycle e (k + 1) ((e ^ (-((k + 1 : ℕ) : ℤ))) x) -
        -logDerivCocycle e (k + 1) ((e ^ (-((k + 1 : ℕ) : ℤ))) y) =
        -(logDerivCocycle e (k + 1) ((e ^ (-((k + 1 : ℕ) : ℤ))) x) -
          logDerivCocycle e (k + 1) ((e ^ (-((k + 1 : ℕ) : ℤ))) y)) := by ring
    rw [hrew, abs_neg]
    have hstep_sum :
        |logDerivCocycle e (k + 1) ((e ^ (-((k + 1 : ℕ) : ℤ))) x) -
          logDerivCocycle e (k + 1) ((e ^ (-((k + 1 : ℕ) : ℤ))) y)| ≤
        ∑ j ∈ Finset.range (k + 1),
          |Real.log (deriv e ((⇑e)^[j] ((e ^ (-((k + 1 : ℕ) : ℤ))) x))) -
            Real.log (deriv e ((⇑e)^[j] ((e ^ (-((k + 1 : ℕ) : ℤ))) y)))| := by
      rw [logDerivCocycle_def, logDerivCocycle_def, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    refine hstep_sum.trans ?_
    have hstrict_zpow : ∀ m : ℤ, StrictMonoOn (⇑(e ^ m)) (Ico 0 a) := fun m ↦ by
      cases m with
      | ofNat r =>
        have hfun : (⇑(e ^ (r : ℤ)) : ℝ → ℝ) = (⇑e)^[r] := by
          funext t; exact perm_zpow_natCast_apply e r t
        rw [Int.ofNat_eq_natCast, hfun]
        exact he.strictMonoOn_iterate r
      | negSucc r =>
        have hfun : (⇑(e ^ Int.negSucc r) : ℝ → ℝ) = (⇑e⁻¹)^[r + 1] := by
          funext t; rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
        have hmaps_inv : MapsTo (⇑e⁻¹) (Ico 0 a) (Ico 0 a) := perm_inv_mapsTo hbij
        have hsm_inv := he.strictMonoOn_inv hbij
        rw [hfun]
        clear hfun
        induction (r + 1) with
        | zero => exact strictMonoOn_id
        | succ d ih =>
          rw [Function.iterate_succ']
          exact hsm_inv.comp ih (hmaps_inv.iterate d)
    have hmem_zpow : ∀ m : ℤ, (e ^ m) x₀ ∈ Ioo 0 a := fun m ↦ he.zpow_mem_Ioo hbij m hx₀
    have hex₀ : e x₀ ∈ Ioo 0 a := he.mapsTo_Ioo hx₀
    have hsub_fund : Icc (e x₀) x₀ ⊆ Ico 0 a := Icc_subset_Ico hex₀.1.le hx₀.2
    have hiter_eq : ∀ (j : ℕ) (t : ℝ),
        (⇑e)^[j] ((e ^ (-((k + 1 : ℕ) : ℤ))) t) = (e ^ ((j : ℤ) - ((k + 1 : ℕ) : ℤ))) t := by
      intro j t
      rw [← perm_zpow_natCast_apply, ← perm_zpow_add_apply, sub_eq_add_neg, add_comm]
    refine sum_abs_sub_le_eVariationOn_of_antitone_intervals hbv
      (l := fun j ↦ (e ^ ((j : ℤ) - ((k + 1 : ℕ) : ℤ) + 1)) x₀)
      (r := fun j ↦ (e ^ ((j : ℤ) - ((k + 1 : ℕ) : ℤ))) x₀)
      (x := fun j ↦ (⇑e)^[j] ((e ^ (-((k + 1 : ℕ) : ℤ))) x))
      (y := fun j ↦ (⇑e)^[j] ((e ^ (-((k + 1 : ℕ) : ℤ))) y))
      (fun j _ ↦ (he.strictAnti_zpow hbij hx₀ (by omega)).le)
      (fun j _ ↦ by
        have hidx : ((j + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) =
            (j : ℤ) - ((k + 1 : ℕ) : ℤ) + 1 := by omega
        rw [hidx])
      (fun j _ ↦ ?_)
      (fun j _ ↦ ?_)
      (fun j _ ↦ ?_)
    · rw [hiter_eq]
      have hmono := (hstrict_zpow ((j : ℤ) - ((k + 1 : ℕ) : ℤ))).monotoneOn
      have hleft : (e ^ ((j : ℤ) - ((k + 1 : ℕ) : ℤ) + 1)) x₀ =
          (e ^ ((j : ℤ) - ((k + 1 : ℕ) : ℤ))) (e x₀) := by
        rw [add_comm, perm_zpow_add_apply, zpow_one]
      rw [hleft]
      exact ⟨hmono (hsub_fund ⟨le_rfl, (he.lt_self hx₀).le⟩) (hsub_fund hx) hx.1,
        hmono (hsub_fund hx) ⟨hx₀.1.le, hx₀.2⟩ hx.2⟩
    · rw [hiter_eq]
      have hmono := (hstrict_zpow ((j : ℤ) - ((k + 1 : ℕ) : ℤ))).monotoneOn
      have hleft : (e ^ ((j : ℤ) - ((k + 1 : ℕ) : ℤ) + 1)) x₀ =
          (e ^ ((j : ℤ) - ((k + 1 : ℕ) : ℤ))) (e x₀) := by
        rw [add_comm, perm_zpow_add_apply, zpow_one]
      rw [hleft]
      exact ⟨hmono (hsub_fund ⟨le_rfl, (he.lt_self hx₀).le⟩) (hsub_fund hy) hy.1,
        hmono (hsub_fund hy) ⟨hx₀.1.le, hx₀.2⟩ hy.2⟩
    · intro t ht
      exact ⟨(hmem_zpow _).1.trans_le ht.1, ht.2.trans_lt (hmem_zpow _).2⟩

/-- Multiplicative derivative-ratio form of the two-sided Denjoy–Kopell bounded-distortion
inequality across all `n : ℤ`. -/
theorem deriv_zpow_div_le_exp_eVariationOn {a x₀ : ℝ} {e : Equiv.Perm ℝ}
    (he : IsContractionOnHalfOpen a e) (hbij : BijOn e (Ico 0 a) (Ico 0 a))
    (hx₀ : x₀ ∈ Ioo 0 a)
    (hdiff : ∀ t ∈ Ioo 0 a, DifferentiableAt ℝ e t)
    (hpos : ∀ t ∈ Ioo 0 a, 0 < deriv e t)
    (hbv : BoundedVariationOn (fun t ↦ Real.log (deriv e t)) (Ioo 0 a))
    (n : ℤ) {x y : ℝ} (hx : x ∈ Icc (e x₀) x₀) (hy : y ∈ Icc (e x₀) x₀) :
    deriv (⇑(e ^ n)) x / deriv (⇑(e ^ n)) y ≤
      Real.exp (eVariationOn (fun t ↦ Real.log (deriv e t)) (Ioo 0 a)).toReal := by
  have hex₀ : e x₀ ∈ Ioo 0 a := he.mapsTo_Ioo hx₀
  have hx_ioo : x ∈ Ioo 0 a := ⟨hex₀.1.trans_le hx.1, hx.2.trans_lt hx₀.2⟩
  have hy_ioo : y ∈ Ioo 0 a := ⟨hex₀.1.trans_le hy.1, hy.2.trans_lt hx₀.2⟩
  have hbij_ioo : BijOn e (Ioo 0 a) (Ioo 0 a) := by
    refine ⟨he.mapsTo_Ioo, he.strictMonoOn.injOn.mono Ioo_subset_Ico_self, fun y hy ↦ ?_⟩
    obtain ⟨z, hz, hzy⟩ := hbij.surjOn ⟨hy.1.le, hy.2⟩
    refine ⟨z, ⟨?_, hz.2⟩, hzy⟩
    by_contra hle
    push Not at hle
    have hz0 : z = 0 := le_antisymm hle hz.1
    rw [hz0, he.map_zero] at hzy
    linarith [hy.1]
  have hcont_inv : ContinuousOn (⇑e⁻¹) (Ioo 0 a) :=
    (he.continuousOn_inv hbij).mono Ioo_subset_Ico_self
  have hpx := deriv_zpow_pos isOpen_Ioo hbij_ioo hcont_inv hdiff hpos n hx_ioo
  have hpy := deriv_zpow_pos isOpen_Ioo hbij_ioo hcont_inv hdiff hpos n hy_ioo
  rw [← Real.exp_log hpx, ← Real.exp_log hpy, ← Real.exp_sub,
    log_deriv_zpow_eq_logDerivCocycleInt isOpen_Ioo hbij_ioo hcont_inv hdiff hpos n hx_ioo,
    log_deriv_zpow_eq_logDerivCocycleInt isOpen_Ioo hbij_ioo hcont_inv hdiff hpos n hy_ioo]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans
    (boundedVariationDistortion_int he hbij hx₀ hbv n hx hy))

/-! ### $C^2$ bounded variation and distortion corollaries -/

/-- Any $C^2$ map on `[0, a)` with strictly positive derivative within `[0, a)` has
`log ∘ deriv f` of bounded variation on `(0, b]` for every `b ∈ (0, a)`. -/
theorem boundedVariationOn_log_deriv_of_contDiffOn_two {a b : ℝ} {f : ℝ → ℝ}
    (hb : b ∈ Ioo 0 a) (hf_c2 : ContDiffOn ℝ 2 f (Ico 0 a))
    (hf_pos : ∀ x ∈ Ico 0 a, 0 < derivWithin f (Ico 0 a) x) :
    BoundedVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc 0 b) := by
  have hu : UniqueDiffOn ℝ (Ico 0 a) := uniqueDiffOn_Ico (0 : ℝ) a
  have hsub : Icc 0 b ⊆ Ico 0 a := Icc_subset_Ico_right hb.2
  have hdf_c1 : ContDiffOn ℝ 1 (derivWithin f (Ico 0 a)) (Icc 0 b) :=
    (hf_c2.derivWithin hu (m := 1) (by norm_num)).mono hsub
  have hlog_c1 : ContDiffOn ℝ 1 (fun t ↦ Real.log (derivWithin f (Ico 0 a) t)) (Icc 0 b) :=
    hdf_c1.log fun t ht ↦ (hf_pos t (hsub ht)).ne'
  have hu_icc : UniqueDiffOn ℝ (Icc 0 b) := uniqueDiffOn_Icc hb.1
  have hlog_deriv_cont :
      ContinuousOn (derivWithin (fun t ↦ Real.log (derivWithin f (Ico 0 a) t)) (Icc 0 b))
        (Icc 0 b) :=
    (hlog_c1.derivWithin hu_icc (m := 0) (by norm_num)).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hlog_deriv_cont
  let C' : NNReal := ⟨max C 0, le_max_right C 0⟩
  have hlip : LipschitzOnWith C' (fun t ↦ Real.log (derivWithin f (Ico 0 a) t)) (Icc 0 b) := by
    refine (convex_Icc 0 b).lipschitzOnWith_of_nnNorm_derivWithin_le
      (hlog_c1.differentiableOn (by norm_num)) fun t ht ↦ ?_
    exact (hC t ht).trans (le_max_left C 0)
  have hbv_icc : BoundedVariationOn (fun t ↦ Real.log (derivWithin f (Ico 0 a) t)) (Icc 0 b) :=
    hlip.comp_boundedVariationOn (mapsTo_id (Icc 0 b)) (BoundedVariationOn.id_Icc 0 b)
  have hbv_ioc : BoundedVariationOn (fun t ↦ Real.log (derivWithin f (Ico 0 a) t)) (Ioc 0 b) :=
    hbv_icc.mono Ioc_subset_Icc_self
  have heq : EqOn (fun t ↦ Real.log (derivWithin f (Ico 0 a) t))
      (fun t ↦ Real.log (deriv f t)) (Ioc 0 b) := by
    intro t ht
    have ht_ioo : t ∈ Ioo 0 a := ⟨ht.1, ht.2.trans_lt hb.2⟩
    dsimp only
    rw [derivWithin_of_mem_nhds
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_ioo) Ioo_subset_Ico_self)]
  change eVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc 0 b) ≠ ⊤
  rw [← eVariationOn.congr heq]
  exact hbv_ioc

/-- **Denjoy–Kopell $C^2$ bounded-distortion corollary**: for any $C^2$ contraction `f` on
`[0, a)` with strictly positive derivative within `[0, a)` and any `x₀ ∈ (0, a)`, the derivative
ratios `deriv (f^[n]) x / deriv (f^[n]) y` are uniformly bounded over all `n : ℕ` and all
`x, y ∈ [f x₀, x₀]`. -/
theorem c2_distortion {a x₀ : ℝ} {f : ℝ → ℝ}
    (hf : IsContractionOnHalfOpen a f) (hx₀ : x₀ ∈ Ioo 0 a)
    (hf_c2 : ContDiffOn ℝ 2 f (Ico 0 a))
    (hf_pos : ∀ t ∈ Ico 0 a, 0 < derivWithin f (Ico 0 a) t) :
    ∃ C > 0, ∀ (n : ℕ), ∀ x ∈ Icc (f x₀) x₀, ∀ y ∈ Icc (f x₀) x₀,
      deriv (f^[n]) x / deriv (f^[n]) y ≤ C := by
  have hbv := boundedVariationOn_log_deriv_of_contDiffOn_two hx₀ hf_c2 hf_pos
  have hdiff : ∀ t ∈ Ioo 0 a, DifferentiableAt ℝ f t := fun t ht ↦
    (hf_c2.differentiableOn (by norm_num)).differentiableAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)
  have hpos : ∀ t ∈ Ioo 0 a, 0 < deriv f t := fun t ht ↦ by
    have hdw : derivWithin f (Ico 0 a) t = deriv f t :=
      derivWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)
    rw [← hdw]
    exact hf_pos t (Ioo_subset_Ico_self ht)
  exact ⟨Real.exp (eVariationOn (fun t ↦ Real.log (deriv f t)) (Ioc 0 x₀)).toReal,
    Real.exp_pos _, fun n x hx y hy ↦
      deriv_iterate_div_le_exp_eVariationOn hf hx₀ hdiff hpos hbv n hx hy⟩

/-! ### Non-vacuity and explicit nonlinear $C^2$ contraction witnesses -/

/-- Explicit nonlinear hyperbolic Möbius contraction `x ↦ x / (2 - x)` on `[0, 1)`, fixing `0`
with derivative `2 / (2 - x)²` and strictly positive total variation of `log ∘ deriv`. -/
noncomputable def mobiusContractionMap (x : ℝ) : ℝ := x / (2 - x)

lemma mobiusContractionMap_def (x : ℝ) : mobiusContractionMap x = x / (2 - x) := by rfl

@[simp, grind =]
lemma mobiusContractionMap_zero : mobiusContractionMap 0 = 0 := by
  simp [mobiusContractionMap_def]

/-- `mobiusContractionMap` has derivative `2 / (2 - x)²` at every `x ≠ 2`. -/
theorem hasDerivAt_mobiusContractionMap {x : ℝ} (hx : x ≠ 2) :
    HasDerivAt mobiusContractionMap (2 / (2 - x) ^ 2) x := by
  have hne : 2 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1) x := (hasDerivAt_id x).const_sub (2 : ℝ)
  have hq : HasDerivAt (fun t : ℝ ↦ t / (2 - t))
      ((1 * (2 - x) - x * -1) / (2 - x) ^ 2) x := h1.div h2 hne
  have hfun : mobiusContractionMap = fun t : ℝ ↦ t / (2 - t) := funext mobiusContractionMap_def
  rw [hfun]
  convert hq using 1
  ring

/-- `mobiusContractionMap` is an orientation-preserving topological contraction on `[0, 1)`. -/
theorem isContractionOnHalfOpen_mobiusContractionMap :
    IsContractionOnHalfOpen 1 mobiusContractionMap := by
  refine ⟨zero_lt_one, ?_, ?_, ?_, mobiusContractionMap_zero, ?_⟩
  · intro x hx
    have hden : 0 < 2 - x := by linarith [hx.2]
    refine ⟨div_nonneg hx.1 hden.le, ?_⟩
    rw [mobiusContractionMap_def, div_lt_one hden]
    linarith [hx.2]
  · have hfun : mobiusContractionMap = fun t : ℝ ↦ t / (2 - t) := funext mobiusContractionMap_def
    rw [hfun]
    refine ContinuousOn.div continuousOn_id (continuousOn_const.sub continuousOn_id) ?_
    intro x hx
    linarith [hx.2]
  · intro x hx y hy hxy
    have hdx : 0 < 2 - x := by linarith [hx.2]
    have hdy : 0 < 2 - y := by linarith [hy.2]
    rw [mobiusContractionMap_def, mobiusContractionMap_def, div_lt_div_iff₀ hdx hdy]
    nlinarith
  · intro x hx
    have hden : 1 < 2 - x := by linarith [hx.2]
    rw [mobiusContractionMap_def, div_lt_iff₀ (by linarith)]
    nlinarith [hx.1]

/-- `mobiusContractionMap` is `C²` on `[0, 1)`. -/
theorem contDiffOn_two_mobiusContractionMap :
    ContDiffOn ℝ 2 mobiusContractionMap (Ico 0 1) := by
  have hfun : mobiusContractionMap = fun t : ℝ ↦ t / (2 - t) := funext mobiusContractionMap_def
  rw [hfun]
  refine ContDiffOn.div contDiffOn_id (contDiffOn_const.sub contDiffOn_id) ?_
  intro x hx
  linarith [hx.2]

/-- `mobiusContractionMap` has strictly positive logarithmic derivative variation on `(0, 1/2]`,
demonstrating non-triviality of `boundedVariationDistortion` beyond affine maps. -/
theorem eVariationOn_log_deriv_mobiusContractionMap_pos :
    0 < eVariationOn (fun t ↦ Real.log (deriv mobiusContractionMap t)) (Ioc 0 (1 / 2)) := by
  have h1 : (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have h2 : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hd1 : deriv mobiusContractionMap (1 / 4) = 2 / (2 - 1 / 4 : ℝ) ^ 2 :=
    (hasDerivAt_mobiusContractionMap (by norm_num)).deriv
  have hd2 : deriv mobiusContractionMap (1 / 2) = 2 / (2 - 1 / 2 : ℝ) ^ 2 :=
    (hasDerivAt_mobiusContractionMap (by norm_num)).deriv
  have hne : Real.log (deriv mobiusContractionMap (1 / 4)) ≠
      Real.log (deriv mobiusContractionMap (1 / 2)) := by
    rw [hd1, hd2]
    intro heq
    have hpos1 : (0 : ℝ) < 2 / (2 - 1 / 4 : ℝ) ^ 2 := by norm_num
    have hpos2 : (0 : ℝ) < 2 / (2 - 1 / 2 : ℝ) ^ 2 := by norm_num
    have harg := Real.log_injOn_pos hpos1 hpos2 heq
    norm_num at harg
  exact lt_of_lt_of_le (edist_pos.mpr hne)
    (eVariationOn.edist_le (fun t ↦ Real.log (deriv mobiusContractionMap t)) h1 h2)

/-- Explicit parabolic $C^\infty$ polynomial contraction `x ↦ x - x² (1 - x) / 4` on `[0, 1)`,
with `f(0) = 0`, `f(1) = 1`, `f'(0) = 1` (parabolic at `0`), and `f'(x) ≥ 11 / 12 > 0`
everywhere on `ℝ`. -/
noncomputable def parabolicPolyMap (x : ℝ) : ℝ := x - x ^ 2 * (1 - x) / 4

lemma parabolicPolyMap_def (x : ℝ) : parabolicPolyMap x = x - x ^ 2 * (1 - x) / 4 := by rfl

@[simp, grind =]
lemma parabolicPolyMap_zero : parabolicPolyMap 0 = 0 := by
  simp [parabolicPolyMap_def]

@[simp, grind =]
lemma parabolicPolyMap_one : parabolicPolyMap 1 = 1 := by
  simp [parabolicPolyMap_def]

/-- `parabolicPolyMap` has global derivative `1 - x / 2 + 3 * x² / 4`. -/
theorem hasDerivAt_parabolicPolyMap (x : ℝ) :
    HasDerivAt parabolicPolyMap (1 - x / 2 + 3 * x ^ 2 / 4) x := by
  have hpoly : parabolicPolyMap = fun t : ℝ ↦ t - t ^ 2 / 4 + t ^ 3 / 4 := by
    funext t
    rw [parabolicPolyMap_def]
    ring
  rw [hpoly]
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (2 * x / 4) x := by
    simpa using (hasDerivAt_pow 2 x).div_const (4 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 4) (3 * x ^ 2 / 4) x := by
    simpa using (hasDerivAt_pow 3 x).div_const (4 : ℝ)
  convert (h1.sub h2).add h3 using 1
  ring

/-- `parabolicPolyMap` has strictly positive derivative at every `x : ℝ`. -/
theorem deriv_parabolicPolyMap_pos (x : ℝ) : 0 < deriv parabolicPolyMap x := by
  rw [(hasDerivAt_parabolicPolyMap x).deriv]
  nlinarith [sq_nonneg (x - 1 / 3)]

/-- `parabolicPolyMap` is parabolic at `0`: its derivative at `0` equals `1`. -/
theorem deriv_parabolicPolyMap_zero : deriv parabolicPolyMap 0 = 1 := by
  rw [(hasDerivAt_parabolicPolyMap 0).deriv]
  norm_num

/-- `parabolicPolyMap` is globally $C^2$ on `ℝ`. -/
theorem contDiff_two_parabolicPolyMap : ContDiff ℝ 2 parabolicPolyMap := by
  have hpoly : parabolicPolyMap = fun t : ℝ ↦ t - t ^ 2 * (1 - t) / 4 :=
    funext parabolicPolyMap_def
  rw [hpoly]
  fun_prop

/-- `parabolicPolyMap` is strictly increasing on all of `ℝ`. -/
theorem strictMono_parabolicPolyMap : StrictMono parabolicPolyMap :=
  strictMono_of_deriv_pos deriv_parabolicPolyMap_pos

/-- `parabolicPolyMap` is an orientation-preserving topological contraction on `[0, 1)`. -/
theorem isContractionOnHalfOpen_parabolicPolyMap :
    IsContractionOnHalfOpen 1 parabolicPolyMap := by
  refine ⟨zero_lt_one, ?_, contDiff_two_parabolicPolyMap.continuous.continuousOn,
    strictMono_parabolicPolyMap.strictMonoOn _, parabolicPolyMap_zero, ?_⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [← parabolicPolyMap_zero]
      exact strictMono_parabolicPolyMap.monotone hx.1
    · rw [← parabolicPolyMap_one]
      exact strictMono_parabolicPolyMap hx.2
  · intro x hx
    rw [parabolicPolyMap_def]
    have hpos : 0 < x ^ 2 * (1 - x) / 4 := by
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      positivity
    linarith

/-- `parabolicPolyMap` maps `[0, 1)` bijectively onto `[0, 1)`. -/
theorem bijOn_parabolicPolyMap_Ico :
    BijOn parabolicPolyMap (Ico 0 1) (Ico 0 1) := by
  refine ⟨isContractionOnHalfOpen_parabolicPolyMap.mapsTo,
    strictMono_parabolicPolyMap.injective.injOn, ?_⟩
  intro y hy
  have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    contDiff_two_parabolicPolyMap.continuous.continuousOn
  rw [parabolicPolyMap_zero, parabolicPolyMap_one] at hivt
  obtain ⟨x, hx, hxy⟩ := hivt ⟨hy.1, hy.2.le⟩
  refine ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2 fun hx1 ↦ ?_⟩, hxy⟩
  rw [hx1, parabolicPolyMap_one] at hxy
  linarith [hy.2]

end Dynamics.IntervalDiffeo

end
