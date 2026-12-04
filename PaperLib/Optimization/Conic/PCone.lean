/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.VolumeCharacteristic
public import PaperLib.Optimization.Conic.SmoothCone
public import Mathlib.Basic.Real.ConjExponents

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# $\ell_p$-Cones, Polar Duality, Strict Convexity, and Smoothness

This module develops the geometric, topological, and Hilbert-space polar duality theory of
finite-dimensional $\ell_p$-cones (`PaperLib.Optimization.Conic.pCone d p`) and circular cones
(`ProperCone.circularCone d θ`) in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`, proved under
standard Lean axioms:

1. **Definition and regularity of $\ell_p$-cones**: `PaperLib.Optimization.Conic.pCone d p` for
   `1 ≤ p` with carrier `{(t, x) | (∑ i, |x_i|^p)^(1/p) ≤ t}`, membership, interior
   characterization `(∑ i, |x_i|^p)^(1/p) < t`, salience, solidity, regularity, and the
   specialization
   `PaperLib.Optimization.Conic.pCone d 2 = ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))`.
2. **Strict convexity**: strict triangle inequality for the $\ell_p$ norm on non-collinear
   vectors when `1 < p`, yielding `PaperLib.Optimization.Conic.isStrictlyConvex_pCone` for `1 < p`
   and `PaperLib.Optimization.Conic.isStrictlyConvex_circularCone` for `0 < θ < π / 2`.
3. **Polar duality and smoothness**: Hölder-conjugate polar duality
   `w ∈ (pCone d p).polar ↔ -w ∈ pCone d q` for `p.HolderConjugate q` (`1 < p, q`),
   complementary-angle polar duality
   `w ∈ (circularCone d θ).polar ↔ -w ∈ circularCone d (π / 2 - θ)` for `0 < θ < π / 2`, and
   smoothness and strict-convexity-plus-smoothness (`isSmooth_pCone`,
   `isStrictlyConvexAndSmooth_pCone`, `isSmooth_circularCone`,
   `isStrictlyConvexAndSmooth_circularCone`) for all `d : ℕ`.
4. **Concrete witnesses on `Fin 2`**: smoothness of `pCone 2 3` and `circularCone 2 (π / 3)`,
   membership examples, and failure of strict convexity and smoothness for the $\ell_1$-cone
   `pCone 2 1`.

## Main declarations

- `PaperLib.Optimization.Conic.pCone`, `PaperLib.Optimization.Conic.pCone_def`,
  `PaperLib.Optimization.Conic.mem_pCone_iff`,
  `PaperLib.Optimization.Conic.fst_nonneg_of_mem_pCone`,
  `PaperLib.Optimization.Conic.mem_interior_pCone_iff`,
  `PaperLib.Optimization.Conic.isSalient_pCone`, `PaperLib.Optimization.Conic.isSolid_pCone`,
  `PaperLib.Optimization.Conic.isRegular_pCone`,
  `PaperLib.Optimization.Conic.pCone_two_eq_secondOrderCone`.
- `PaperLib.Optimization.Conic.isStrictlyConvex_pCone`,
  `PaperLib.Optimization.Conic.isStrictlyConvex_circularCone`.
- `PaperLib.Optimization.Conic.mem_polar_pCone_iff`,
  `PaperLib.Optimization.Conic.isSmooth_pCone`,
  `PaperLib.Optimization.Conic.isStrictlyConvexAndSmooth_pCone`,
  `PaperLib.Optimization.Conic.mem_polar_circularCone_iff`,
  `PaperLib.Optimization.Conic.isSmooth_circularCone`,
  `PaperLib.Optimization.Conic.isStrictlyConvexAndSmooth_circularCone`.
- `PaperLib.Optimization.Conic.isSmooth_pCone_fin_two_three`,
  `PaperLib.Optimization.Conic.isSmooth_circularCone_fin_two_pi_div_three`,
  `PaperLib.Optimization.Conic.not_isStrictlyConvex_pCone_fin_two_one`,
  `PaperLib.Optimization.Conic.not_isSmooth_pCone_fin_two_one`.

## References

- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
- G. P. Barker, *Theory of cones*, Linear Algebra Appl. 39 (1981), 263–291,
  DOI `10.1016/0024-3795(81)90310-4`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, DOI `10.1007/978-3-319-48311-5`.
-/

public section

open Set ProperCone
open scoped InnerProductSpace Pointwise

namespace PaperLib.Optimization.Conic

open PaperLib.ProperCone (circularCone mem_circularCone_iff isSalient_circularCone
  isSolid_circularCone)

/-! ### Private Helpers for $\ell_p$ Norms -/

private lemma prodLp_ext_pCone {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

private noncomputable def lPNorm {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, |x.ofLp i| ^ p) ^ (1 / p)

private lemma lPNorm_nonneg {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ lPNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x.ofLp i)) p) _

private lemma lPNorm_zero {d : ℕ} {p : ℝ} (hp : 0 < p) :
    lPNorm p (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp only [lPNorm, WithLp.ofLp_zero, Pi.zero_apply, abs_zero,
    Real.zero_rpow hp.ne', Finset.sum_const_zero]
  exact Real.zero_rpow (one_div_pos.mpr hp).ne'

private lemma lPNorm_neg {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lPNorm p (-x) = lPNorm p x := by
  simp only [lPNorm, WithLp.ofLp_neg, Pi.neg_apply, abs_neg]

private lemma lPNorm_smul_of_nonneg {d : ℕ} {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin d)) :
    lPNorm p (c • x) = c * lPNorm p x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [lPNorm_zero hp]
  · simp only [lPNorm, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg hc]
    have hsum : ∑ i : Fin d, (c * |x.ofLp i|) ^ p = c ^ p * ∑ i : Fin d, |x.ofLp i| ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Real.mul_rpow hc (abs_nonneg _)
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg hc p)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma lPNorm_add_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (x y : EuclideanSpace ℝ (Fin d)) :
    lPNorm p (x + y) ≤ lPNorm p x + lPNorm p y :=
  Real.Lp_add_le Finset.univ x.ofLp y.ofLp hp

private lemma lPNorm_eq_zero_iff {d : ℕ} {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin d)) :
    lPNorm p x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ lPNorm_zero hp⟩
  have hpow : (lPNorm p x) ^ p = 0 := by rw [h0, Real.zero_rpow hp.ne']
  dsimp only [lPNorm] at hpow
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p] at hpow
  ext i
  have hi := hpow i (Finset.mem_univ i)
  have habs : |x.ofLp i| = 0 := by
    by_contra hne
    have hpos : 0 < |x.ofLp i| := lt_of_le_of_ne' (abs_nonneg _) hne
    linarith [Real.rpow_pos_of_pos hpos p]
  exact abs_eq_zero.mp habs

private lemma lPNorm_pos_of_ne_zero {d : ℕ} {p : ℝ} (hp : 0 < p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < lPNorm p x :=
  lt_of_le_of_ne' (lPNorm_nonneg p x) fun h0 ↦ hx ((lPNorm_eq_zero_iff hp x).mp h0)

private lemma continuous_lPNorm {d : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    Continuous (lPNorm (d := d) p) := by
  unfold lPNorm
  have hsum : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, |x.ofLp i| ^ p := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ |x.ofLp a| ^ p :=
        (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a)).rpow_const
          (fun _ ↦ Or.inr hp)
      exact ha_cont.add ih
  exact hsum.rpow_const (fun _ ↦ Or.inr (one_div_nonneg.mpr hp))

private lemma lPNorm_add_lt_of_not_collinear {d : ℕ} {p : ℝ} (hp : 1 < p)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) (hv : v ≠ 0)
    (hnot_col : ∀ r : ℝ, 0 < r → v ≠ r • u) :
    lPNorm p (u + v) < lPNorm p u + lPNorm p v := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let A : ℝ := lPNorm p u
  let B : ℝ := lPNorm p v
  have hA : 0 < A := lPNorm_pos_of_ne_zero hp_pos hu
  have hB : 0 < B := lPNorm_pos_of_ne_zero hp_pos hv
  have hAB : 0 < A + B := add_pos hA hB
  let u₀ : EuclideanSpace ℝ (Fin d) := A⁻¹ • u
  let v₀ : EuclideanSpace ℝ (Fin d) := B⁻¹ • v
  have hu₀_norm : lPNorm p u₀ = 1 := by
    dsimp only [u₀]
    rw [lPNorm_smul_of_nonneg hp_pos (inv_nonneg.mpr hA.le), inv_mul_cancel₀ hA.ne']
  have hv₀_norm : lPNorm p v₀ = 1 := by
    dsimp only [v₀]
    rw [lPNorm_smul_of_nonneg hp_pos (inv_nonneg.mpr hB.le), inv_mul_cancel₀ hB.ne']
  have hu₀v₀ : u₀ ≠ v₀ := by
    intro heq
    apply hnot_col (B / A) (div_pos hB hA)
    have h1 : B • (A⁻¹ • u) = B • (B⁻¹ • v) := congrArg (B • ·) heq
    rw [smul_inv_smul₀ hB.ne', smul_smul, ← div_eq_mul_inv] at h1
    exact h1.symm
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, u₀.ofLp i ≠ v₀.ofLp i := by
    by_contra hall
    push Not at hall
    exact hu₀v₀ (WithLp.ofLp_injective 2 (funext hall))
  let α : ℝ := A / (A + B)
  let β : ℝ := B / (A + B)
  have hα : 0 < α := div_pos hA hAB
  have hβ : 0 < β := div_pos hB hAB
  have hαβ : α + β = 1 := by
    dsimp only [α, β]
    rw [← add_div, div_self hAB.ne']
  have hcomb : α • u₀ + β • v₀ = (A + B)⁻¹ • (u + v) := by
    ext i
    simp only [α, β, u₀, v₀, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp
  have hsc := strictConvexOn_rpow hp
  have hconv := hsc.convexOn
  have hle_term : ∀ i : Fin d,
      |(α • u₀ + β • v₀).ofLp i| ^ p ≤ α * |u₀.ofLp i| ^ p + β * |v₀.ofLp i| ^ p := by
    intro i
    have htri : |(α • u₀ + β • v₀).ofLp i| ≤ α * |u₀.ofLp i| + β * |v₀.ofLp i| := by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |α * u₀.ofLp i + β * v₀.ofLp i|
          ≤ |α * u₀.ofLp i| + |β * v₀.ofLp i| := abs_add_le _ _
        _ = α * |u₀.ofLp i| + β * |v₀.ofLp i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα.le, abs_of_nonneg hβ.le]
    have h1 := Real.rpow_le_rpow (abs_nonneg _) htri hp_pos.le
    have h2 := hconv.2 (mem_Ici.mpr (abs_nonneg (u₀.ofLp i)))
      (mem_Ici.mpr (abs_nonneg (v₀.ofLp i))) hα.le hβ.le hαβ
    simp only [smul_eq_mul] at h2
    exact h1.trans h2
  have hlt_term :
      |(α • u₀ + β • v₀).ofLp i₀| ^ p < α * |u₀.ofLp i₀| ^ p + β * |v₀.ofLp i₀| ^ p := by
    by_cases habs_eq : |u₀.ofLp i₀| = |v₀.ofLp i₀|
    · have hv_neg : v₀.ofLp i₀ = -u₀.ofLp i₀ := by
        rcases abs_eq_abs.mp habs_eq with hsame | hopp
        · exact False.elim (hi₀ hsame)
        · rw [hopp, neg_neg]
      have hu_pos : 0 < |u₀.ofLp i₀| := by
        refine lt_of_le_of_ne' (abs_nonneg _) fun h0 ↦ hi₀ ?_
        have hu0 : u₀.ofLp i₀ = 0 := abs_eq_zero.mp h0
        rw [hv_neg, hu0, neg_zero]
      have habs_lt : |α * u₀.ofLp i₀ + β * v₀.ofLp i₀| <
          α * |u₀.ofLp i₀| + β * |v₀.ofLp i₀| := by
        rw [hv_neg, abs_neg, show α * u₀.ofLp i₀ + β * (-u₀.ofLp i₀) =
          (α - β) * u₀.ofLp i₀ by ring, abs_mul, ← add_mul]
        refine mul_lt_mul_of_pos_right ?_ hu_pos
        rw [abs_lt]
        exact ⟨by linarith, by linarith⟩
      have h1 : |(α • u₀ + β • v₀).ofLp i₀| ^ p < (α * |u₀.ofLp i₀| + β * |v₀.ofLp i₀|) ^ p := by
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact Real.rpow_lt_rpow (abs_nonneg _) habs_lt hp_pos
      have h2 := hconv.2 (mem_Ici.mpr (abs_nonneg (u₀.ofLp i₀)))
        (mem_Ici.mpr (abs_nonneg (v₀.ofLp i₀))) hα.le hβ.le hαβ
      simp only [smul_eq_mul] at h2
      exact h1.trans_le h2
    · have htri : |(α • u₀ + β • v₀).ofLp i₀| ≤ α * |u₀.ofLp i₀| + β * |v₀.ofLp i₀| := by
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc |α * u₀.ofLp i₀ + β * v₀.ofLp i₀|
            ≤ |α * u₀.ofLp i₀| + |β * v₀.ofLp i₀| := abs_add_le _ _
          _ = α * |u₀.ofLp i₀| + β * |v₀.ofLp i₀| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hα.le, abs_of_nonneg hβ.le]
      have h1 := Real.rpow_le_rpow (abs_nonneg _) htri hp_pos.le
      have h2 := hsc.2 (mem_Ici.mpr (abs_nonneg (u₀.ofLp i₀)))
        (mem_Ici.mpr (abs_nonneg (v₀.ofLp i₀))) habs_eq hα hβ hαβ
      simp only [smul_eq_mul] at h2
      exact h1.trans_lt h2
  have hsum_lt : ∑ i : Fin d, |(α • u₀ + β • v₀).ofLp i| ^ p < 1 := by
    have hlt_sum : ∑ i : Fin d, |(α • u₀ + β • v₀).ofLp i| ^ p <
        ∑ i : Fin d, (α * |u₀.ofLp i| ^ p + β * |v₀.ofLp i| ^ p) :=
      Finset.sum_lt_sum (fun i _ ↦ hle_term i) ⟨i₀, Finset.mem_univ i₀, hlt_term⟩
    have hu₀_sum : ∑ i : Fin d, |u₀.ofLp i| ^ p = 1 := by
      have h := congrArg (fun t : ℝ ↦ t ^ p) hu₀_norm
      dsimp only [lPNorm] at h
      rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.one_rpow] at h
      exact h
    have hv₀_sum : ∑ i : Fin d, |v₀.ofLp i| ^ p = 1 := by
      have h := congrArg (fun t : ℝ ↦ t ^ p) hv₀_norm
      dsimp only [lPNorm] at h
      rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.one_rpow] at h
      exact h
    have hrhs : ∑ i : Fin d, (α * |u₀.ofLp i| ^ p + β * |v₀.ofLp i| ^ p) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu₀_sum, hv₀_sum]
      linarith
    exact hlt_sum.trans_eq hrhs
  have hnorm_lt_one : lPNorm p (α • u₀ + β • v₀) < 1 := by
    dsimp only [lPNorm]
    calc (∑ i : Fin d, |(α • u₀ + β • v₀).ofLp i| ^ p) ^ (1 / p)
        < (1 : ℝ) ^ (1 / p) :=
          Real.rpow_lt_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
            hsum_lt (one_div_pos.mpr hp_pos)
      _ = 1 := Real.one_rpow _
  rw [hcomb, lPNorm_smul_of_nonneg hp_pos (inv_nonneg.mpr hAB.le)] at hnorm_lt_one
  have hmul := mul_lt_mul_of_pos_left hnorm_lt_one hAB
  rw [mul_inv_cancel_left₀ hAB.ne', mul_one] at hmul
  exact hmul

private lemma norm_add_lt_of_not_collinear_euclid {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) (hv : v ≠ 0)
    (hnot_col : ∀ r : ℝ, 0 < r → v ≠ r • u) :
    ‖u + v‖ < ‖u‖ + ‖v‖ := by
  refine lt_of_le_of_ne (norm_add_le u v) fun heq ↦ ?_
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq : ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2 := by rw [heq]
  rw [norm_add_sq_real] at hsq
  have hinner : inner ℝ u v = ‖u‖ * ‖v‖ := by linarith
  have hdiff_sq : ‖‖u‖ • v - ‖v‖ • u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hu_pos.le,
      Real.norm_of_nonneg hv_pos.le, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm, hinner]
    ring
  have hdiff_zero : ‖u‖ • v - ‖v‖ • u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  have hcol : ‖u‖ • v = ‖v‖ • u := sub_eq_zero.mp hdiff_zero
  apply hnot_col (‖v‖ / ‖u‖) (div_pos hv_pos hu_pos)
  calc v = ‖u‖⁻¹ • (‖u‖ • v) := (inv_smul_smul₀ hu_pos.ne' v).symm
    _ = ‖u‖⁻¹ • (‖v‖ • u) := by rw [hcol]
    _ = (‖v‖ / ‖u‖) • u := by rw [smul_smul, div_eq_mul_inv, mul_comm]

/-! ### $\ell_p$-Cone Definition and Regularity -/

/-- The finite-dimensional *$\ell_p$-cone*
$\mathcal{K}_p^d = \{(t, x) \in \mathbb{R} \times \mathbb{R}^d : \|x\|_p \le t\}$
for `1 ≤ p` inside `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
noncomputable def pCone (d : ℕ) (p : ℝ) :
    ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) where
  carrier := {z | (∑ i : Fin d, |z.snd.ofLp i| ^ max p 1) ^ (1 / max p 1) ≤ z.fst}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd] at ha hb ⊢
    exact (lPNorm_add_le (le_max_right p 1) a.snd b.snd).trans (add_le_add ha hb)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, WithLp.zero_fst, WithLp.zero_snd]
    exact le_of_eq (lPNorm_zero (zero_lt_one.trans_le (le_max_right p 1)))
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change lPNorm (max p 1) (c.1 • a.snd) ≤ c.1 * a.fst
    rw [lPNorm_smul_of_nonneg (zero_lt_one.trans_le (le_max_right p 1)) c.2]
    exact mul_le_mul_of_nonneg_left ha c.2
  isClosed' := isClosed_le (continuous_lPNorm (zero_le_one.trans (le_max_right p 1)) |>.comp
    (by fun_prop)) (by fun_prop)

/-- Definitional carrier equality for `PaperLib.Optimization.Conic.pCone d p`. -/
lemma pCone_def (d : ℕ) (p : ℝ) :
    (pCone d p : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
      {z | (∑ i : Fin d, |z.snd.ofLp i| ^ max p 1) ^ (1 / max p 1) ≤ z.fst} := by
  ext z; simp [pCone]

/-- For `1 ≤ p`, membership in `PaperLib.Optimization.Conic.pCone d p` is equivalent to
`(∑ i : Fin d, |z.snd.ofLp i| ^ p) ^ (1 / p) ≤ z.fst`. -/
@[simp, grind =] lemma mem_pCone_iff {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    z ∈ pCone d p ↔ (∑ i : Fin d, |z.snd.ofLp i| ^ p) ^ (1 / p) ≤ z.fst := by
  change (∑ i : Fin d, |z.snd.ofLp i| ^ max p 1) ^ (1 / max p 1) ≤ z.fst ↔ _
  rw [max_eq_left hp]

/-- Every element of `PaperLib.Optimization.Conic.pCone d p` (`1 ≤ p`) has nonnegative scalar
coordinate. -/
theorem fst_nonneg_of_mem_pCone {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} (hz : z ∈ pCone d p) :
    0 ≤ z.fst :=
  (lPNorm_nonneg p z.snd).trans ((mem_pCone_iff hp).mp hz)

/-- For `1 ≤ p`, the topological interior of `PaperLib.Optimization.Conic.pCone d p` consists of
pairs `(t, x)` satisfying `(∑ i : Fin d, |x_i| ^ p) ^ (1 / p) < t`. -/
theorem mem_interior_pCone_iff {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    z ∈ interior (pCone d p : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) ↔
      (∑ i : Fin d, |z.snd.ofLp i| ^ p) ^ (1 / p) < z.fst := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    let δ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 (r / 2, 0)
    have hmem : z - δ ∈ pCone d p := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, WithLp.norm_toLp_fst,
        Real.norm_of_nonneg (by positivity)]
      linarith)
    rw [mem_pCone_iff hp, WithLp.sub_snd, WithLp.sub_fst] at hmem
    simp only [δ, WithLp.toLp_snd, WithLp.toLp_fst, sub_zero] at hmem
    linarith
  · exact mem_interior.mpr
      ⟨{w | lPNorm p w.snd < w.fst},
        fun _ hw ↦ (mem_pCone_iff hp).mpr (le_of_lt (Set.mem_ofPred_eq.mp hw)),
        isOpen_lt ((continuous_lPNorm (zero_le_one.trans hp)).comp (by fun_prop)) (by fun_prop),
        hz⟩

/-- For `1 ≤ p`, `PaperLib.Optimization.Conic.pCone d p` is salient. -/
theorem isSalient_pCone (d : ℕ) {p : ℝ} (hp : 1 ≤ p) : (pCone d p).IsSalient := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  intro z hz hnz
  rw [mem_pCone_iff hp] at hz hnz
  rw [WithLp.neg_fst, WithLp.neg_snd] at hnz
  change lPNorm p z.snd ≤ z.fst at hz
  change lPNorm p (-z.snd) ≤ -z.fst at hnz
  rw [lPNorm_neg] at hnz
  have hfst : z.fst = 0 := by linarith [lPNorm_nonneg p z.snd]
  have hsnd : z.snd = 0 := (lPNorm_eq_zero_iff hp_pos z.snd).mp
    (le_antisymm (hz.trans_eq hfst) (lPNorm_nonneg p z.snd))
  exact prodLp_ext_pCone hfst hsnd

/-- For `1 ≤ p`, `PaperLib.Optimization.Conic.pCone d p` is solid (has nonempty interior). -/
theorem isSolid_pCone (d : ℕ) {p : ℝ} (hp : 1 ≤ p) : (pCone d p).IsSolid := by
  rw [isSolid_iff]
  refine ⟨WithLp.toLp 2 (1, 0), (mem_interior_pCone_iff hp).mpr ?_⟩
  change lPNorm p (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).snd <
    (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).fst
  simp only [WithLp.toLp_snd, WithLp.toLp_fst, lPNorm_zero (zero_lt_one.trans_le hp)]
  exact zero_lt_one

/-- For `1 ≤ p`, `PaperLib.Optimization.Conic.pCone d p` is regular (salient and solid). -/
theorem isRegular_pCone (d : ℕ) {p : ℝ} (hp : 1 ≤ p) : (pCone d p).IsRegular :=
  ProperCone.isRegular_iff.mpr ⟨isSalient_pCone d hp, isSolid_pCone d hp⟩

/-- At `p = 2`, `PaperLib.Optimization.Conic.pCone d 2` coincides with
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))`. -/
theorem pCone_two_eq_secondOrderCone (d : ℕ) :
    pCone d 2 = secondOrderCone (EuclideanSpace ℝ (Fin d)) := by
  ext z
  rw [mem_pCone_iff (by norm_num), mem_secondOrderCone_iff, EuclideanSpace.norm_eq,
    Real.sqrt_eq_rpow]
  have hsum : (∑ i : Fin d, |z.snd.ofLp i| ^ (2 : ℝ)) =
      ∑ i : Fin d, ‖z.snd.ofLp i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, Real.rpow_two]
  rw [hsum]

/-! ### Strict Convexity of $\ell_p$-Cones and Circular Cones -/

/-- For `1 < p`, the $\ell_p$-cone `PaperLib.Optimization.Conic.pCone d p` is strictly convex. -/
theorem isStrictlyConvex_pCone {d : ℕ} {p : ℝ} (hp : 1 < p) :
    IsStrictlyConvex (pCone d p) := by
  have hp1 : 1 ≤ p := hp.le
  have hp_pos : 0 < p := zero_lt_one.trans hp
  rw [isStrictlyConvex_iff_openSegment_subset_interior (isRegular_pCone d hp1)]
  intro z₁ z₂ hz₁ hz₁0 hz₂ hz₂0 hnot_col z hz_seg
  obtain ⟨a, b, ha, hb, _, rfl⟩ := hz_seg
  let w₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := a • z₁
  let w₂ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := b • z₂
  have hw₁ : w₁ ∈ pCone d p := (pCone d p).smul_mem hz₁ ha.le
  have hw₂ : w₂ ∈ pCone d p := (pCone d p).smul_mem hz₂ hb.le
  have hw₁0 : w₁ ≠ 0 := smul_ne_zero ha.ne' hz₁0
  have hw₂0 : w₂ ≠ 0 := smul_ne_zero hb.ne' hz₂0
  have hw_not_col : ∀ r : ℝ, 0 < r → w₂ ≠ r • w₁ := by
    intro r hr hcol
    apply hnot_col (r * a / b) (div_pos (mul_pos hr ha) hb)
    have h1 : b⁻¹ • (b • z₂) = b⁻¹ • (r • (a • z₁)) := congrArg (b⁻¹ • ·) hcol
    rw [inv_smul_smul₀ hb.ne', smul_smul, smul_smul] at h1
    convert h1 using 2
    ring
  rw [mem_interior_pCone_iff hp1]
  change lPNorm p (w₁.snd + w₂.snd) < w₁.fst + w₂.fst
  have hw₁_le : lPNorm p w₁.snd ≤ w₁.fst := (mem_pCone_iff hp1).mp hw₁
  have hw₂_le : lPNorm p w₂.snd ≤ w₂.fst := (mem_pCone_iff hp1).mp hw₂
  by_cases hsnd₁ : w₁.snd = 0
  · have hfst₁ : 0 < w₁.fst :=
      lt_of_le_of_ne' (fst_nonneg_of_mem_pCone hp1 hw₁) fun h0 ↦
        hw₁0 (prodLp_ext_pCone h0 hsnd₁)
    rw [hsnd₁, zero_add]
    linarith
  · by_cases hsnd₂ : w₂.snd = 0
    · have hfst₂ : 0 < w₂.fst :=
        lt_of_le_of_ne' (fst_nonneg_of_mem_pCone hp1 hw₂) fun h0 ↦
          hw₂0 (prodLp_ext_pCone h0 hsnd₂)
      rw [hsnd₂, add_zero]
      linarith
    · by_cases hcol_snd : ∃ r : ℝ, 0 < r ∧ w₂.snd = r • w₁.snd
      · obtain ⟨r, hr, hr_eq⟩ := hcol_snd
        have hfst_ne : w₂.fst ≠ r * w₁.fst := fun hfst_eq ↦
          hw_not_col r hr (prodLp_ext_pCone hfst_eq hr_eq)
        have hstrict_one : lPNorm p w₁.snd < w₁.fst ∨ lPNorm p w₂.snd < w₂.fst := by
          by_contra hboth
          push Not at hboth
          have h1 : lPNorm p w₁.snd = w₁.fst := le_antisymm hw₁_le hboth.1
          have h2 : lPNorm p w₂.snd = w₂.fst := le_antisymm hw₂_le hboth.2
          apply hfst_ne
          rw [← h2, hr_eq, lPNorm_smul_of_nonneg hp_pos hr.le, h1]
        rcases hstrict_one with hlt₁ | hlt₂
        · exact (lPNorm_add_le hp1 w₁.snd w₂.snd).trans_lt (add_lt_add_of_lt_of_le hlt₁ hw₂_le)
        · exact (lPNorm_add_le hp1 w₁.snd w₂.snd).trans_lt (add_lt_add_of_le_of_lt hw₁_le hlt₂)
      · push Not at hcol_snd
        exact (lPNorm_add_lt_of_not_collinear hp hsnd₁ hsnd₂ hcol_snd).trans_le
          (add_le_add hw₁_le hw₂_le)

/-- For `0 < θ < π / 2`, the circular cone `ProperCone.circularCone d θ` is strictly convex. -/
theorem isStrictlyConvex_circularCone {d : ℕ} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    IsStrictlyConvex (circularCone d θ) := by
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ₀ hθ₁
  have hreg : (circularCone d θ).IsRegular :=
    ProperCone.isRegular_iff.mpr ⟨isSalient_circularCone d θ, isSolid_circularCone hθ₀ hθ₁⟩
  rw [isStrictlyConvex_iff_openSegment_subset_interior hreg]
  intro z₁ z₂ hz₁ hz₁0 hz₂ hz₂0 hnot_col z hz_seg
  obtain ⟨a, b, ha, hb, _, rfl⟩ := hz_seg
  let w₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := a • z₁
  let w₂ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := b • z₂
  have hw₁ : w₁ ∈ circularCone d θ := (circularCone d θ).smul_mem hz₁ ha.le
  have hw₂ : w₂ ∈ circularCone d θ := (circularCone d θ).smul_mem hz₂ hb.le
  have hw₁0 : w₁ ≠ 0 := smul_ne_zero ha.ne' hz₁0
  have hw₂0 : w₂ ≠ 0 := smul_ne_zero hb.ne' hz₂0
  have hw_not_col : ∀ r : ℝ, 0 < r → w₂ ≠ r • w₁ := by
    intro r hr hcol
    apply hnot_col (r * a / b) (div_pos (mul_pos hr ha) hb)
    have h1 : b⁻¹ • (b • z₂) = b⁻¹ • (r • (a • z₁)) := congrArg (b⁻¹ • ·) hcol
    rw [inv_smul_smul₀ hb.ne', smul_smul, smul_smul] at h1
    convert h1 using 2
    ring
  rw [mem_circularCone_iff] at hw₁ hw₂
  have hfst₁_pos : 0 < w₁.fst :=
    lt_of_le_of_ne' hw₁.1 fun h0 ↦ hw₁0
      (prodLp_ext_pCone h0 (norm_le_zero_iff.mp (by simpa [h0] using hw₁.2)))
  have hfst₂_pos : 0 < w₂.fst :=
    lt_of_le_of_ne' hw₂.1 fun h0 ↦ hw₂0
      (prodLp_ext_pCone h0 (norm_le_zero_iff.mp (by simpa [h0] using hw₂.2)))
  have hfst_cont : Continuous fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ q.fst :=
    continuous_fst.comp
      (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv.continuous
  have hsnd_cont : Continuous fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ q.snd :=
    continuous_snd.comp
      (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv.continuous
  refine mem_interior.mpr ⟨{q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
      0 < q.fst ∧ ‖q.snd‖ < q.fst * Real.tan θ},
    fun q hq ↦ ⟨hq.1.le, hq.2.le⟩,
    (isOpen_lt continuous_const hfst_cont).inter
      (isOpen_lt (continuous_norm.comp hsnd_cont) (hfst_cont.mul continuous_const)),
    ⟨add_pos hfst₁_pos hfst₂_pos, ?_⟩⟩
  change ‖w₁.snd + w₂.snd‖ < (w₁.fst + w₂.fst) * Real.tan θ
  by_cases hsnd₁ : w₁.snd = 0
  · rw [hsnd₁, zero_add]
    calc ‖w₂.snd‖ ≤ w₂.fst * Real.tan θ := hw₂.2
      _ < (w₁.fst + w₂.fst) * Real.tan θ :=
        mul_lt_mul_of_pos_right (by linarith) htan
  · by_cases hsnd₂ : w₂.snd = 0
    · rw [hsnd₂, add_zero]
      calc ‖w₁.snd‖ ≤ w₁.fst * Real.tan θ := hw₁.2
        _ < (w₁.fst + w₂.fst) * Real.tan θ :=
          mul_lt_mul_of_pos_right (by linarith) htan
    · by_cases hcol_snd : ∃ r : ℝ, 0 < r ∧ w₂.snd = r • w₁.snd
      · obtain ⟨r, hr, hr_eq⟩ := hcol_snd
        have hfst_ne : w₂.fst ≠ r * w₁.fst := fun hfst_eq ↦
          hw_not_col r hr (prodLp_ext_pCone hfst_eq hr_eq)
        have hstrict_one : ‖w₁.snd‖ < w₁.fst * Real.tan θ ∨
            ‖w₂.snd‖ < w₂.fst * Real.tan θ := by
          by_contra hboth
          push Not at hboth
          have h1 : ‖w₁.snd‖ = w₁.fst * Real.tan θ := le_antisymm hw₁.2 hboth.1
          have h2 : ‖w₂.snd‖ = w₂.fst * Real.tan θ := le_antisymm hw₂.2 hboth.2
          apply hfst_ne
          have hmul_eq : w₂.fst * Real.tan θ = (r * w₁.fst) * Real.tan θ := by
            rw [← h2, hr_eq, norm_smul, Real.norm_of_nonneg hr.le, h1, mul_assoc]
          exact mul_right_cancel₀ htan.ne' hmul_eq
        rw [add_mul]
        rcases hstrict_one with hlt₁ | hlt₂
        · exact (norm_add_le w₁.snd w₂.snd).trans_lt (add_lt_add_of_lt_of_le hlt₁ hw₂.2)
        · exact (norm_add_le w₁.snd w₂.snd).trans_lt (add_lt_add_of_le_of_lt hw₁.2 hlt₂)
      · push Not at hcol_snd
        rw [add_mul]
        exact (norm_add_lt_of_not_collinear_euclid hsnd₁ hsnd₂ hcol_snd).trans_le
          (add_le_add hw₁.2 hw₂.2)

/-! ### Polar Cones and Smoothness -/

/-- **Polar cone of an $\ell_p$-cone**: for Hölder-conjugate exponents `1 < p, q`,
`w ∈ (pCone d p).polar` if and only if `-w ∈ pCone d q`. -/
theorem mem_polar_pCone_iff {d : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : p.HolderConjugate q) {w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    w ∈ (pCone d p).polar ↔ -w ∈ pCone d q := by
  have hp1 : 1 ≤ p := hp.le
  have hq1 : 1 ≤ q := hq.le
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  rw [mem_polar_iff, mem_pCone_iff hq1, WithLp.neg_fst, WithLp.neg_snd]
  change (∀ z ∈ pCone d p, inner ℝ z w ≤ 0) ↔ lPNorm q (-w.snd) ≤ -w.fst
  rw [lPNorm_neg]
  refine ⟨fun hw ↦ ?_, fun hq_le z hz ↦ ?_⟩
  · by_cases hw_snd : w.snd = 0
    · have hz0 : WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) ∈ pCone d p := by
        rw [mem_pCone_iff hp1]
        change lPNorm p (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).snd ≤
          (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).fst
        simp only [WithLp.toLp_snd, WithLp.toLp_fst, lPNorm_zero hp_pos]
        exact zero_le_one
      have h0 := hw _ hz0
      rw [WithLp.prod_inner_apply] at h0
      simp only [RCLike.inner_apply, RCLike.conj_to_real, inner_zero_left, add_zero] at h0
      rw [hw_snd, lPNorm_zero hq_pos]
      change w.fst * 1 ≤ 0 at h0
      linarith
    · let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦
        if 0 ≤ w.snd.ofLp i then -(|w.snd.ofLp i| ^ (q - 1)) else |w.snd.ofLp i| ^ (q - 1)
      have hu_abs : ∀ i : Fin d, |u.ofLp i| = |w.snd.ofLp i| ^ (q - 1) := by
        intro i
        dsimp only [u, WithLp.toLp_ofLp]
        split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hu_pow : ∀ i : Fin d, |u.ofLp i| ^ p = |w.snd.ofLp i| ^ q := by
        intro i
        rw [hu_abs i, ← Real.rpow_mul (abs_nonneg _), hpq.symm.sub_one_mul_conj]
      have hu_norm : lPNorm p u = (∑ i : Fin d, |w.snd.ofLp i| ^ q) ^ (1 / p) := by
        dsimp only [lPNorm]
        simp only [hu_pow]
      have hu_inner_term : ∀ i : Fin d, w.snd.ofLp i * u.ofLp i = -(|w.snd.ofLp i| ^ q) := by
        intro i
        dsimp only [u, WithLp.toLp_ofLp]
        by_cases hwi0 : w.snd.ofLp i = 0
        · simp [hwi0, Real.zero_rpow hq_pos.ne']
        · have habs_pos : 0 < |w.snd.ofLp i| := abs_pos.mpr hwi0
          have hrpow_id : |w.snd.ofLp i| * |w.snd.ofLp i| ^ (q - 1) = |w.snd.ofLp i| ^ q := by
            have h1 : |w.snd.ofLp i| ^ (1 : ℝ) * |w.snd.ofLp i| ^ (q - 1) =
                |w.snd.ofLp i| ^ ((1 : ℝ) + (q - 1)) :=
              (Real.rpow_add habs_pos 1 (q - 1)).symm
            simpa [Real.rpow_one, add_sub_cancel] using h1
          split_ifs with hnonneg
          · rw [abs_of_nonneg hnonneg] at hrpow_id ⊢
            linarith
          · have hneg : w.snd.ofLp i < 0 := lt_of_not_ge hnonneg
            rw [abs_of_neg hneg] at hrpow_id ⊢
            linarith
      let S : ℝ := ∑ i : Fin d, |w.snd.ofLp i| ^ q
      have hS_pos : 0 < S := by
        have hq_norm := lPNorm_pos_of_ne_zero hq_pos hw_snd
        by_contra hS_le
        have hS0 : S = 0 := le_antisymm (not_lt.mp hS_le)
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        dsimp only [lPNorm] at hq_norm
        change S ^ (1 / q) > 0 at hq_norm
        rw [hS0, Real.zero_rpow (one_div_pos.mpr hq_pos).ne'] at hq_norm
        exact lt_irrefl 0 hq_norm
      have hSp_pos : 0 < S ^ (1 / p) := Real.rpow_pos_of_pos hS_pos _
      let z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 (lPNorm p u, -u)
      have hz_mem : z ∈ pCone d p := by
        rw [mem_pCone_iff hp1]
        change lPNorm p (-u) ≤ lPNorm p u
        rw [lPNorm_neg]
      have hinner := hw z hz_mem
      rw [WithLp.prod_inner_apply, PiLp.inner_apply] at hinner
      simp only [z, RCLike.inner_apply, RCLike.conj_to_real] at hinner
      have hsum_inner : ∑ i : Fin d, w.snd.ofLp i * (-u).ofLp i = S := by
        dsimp only [S]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [WithLp.ofLp_neg, Pi.neg_apply, mul_neg, hu_inner_term i, neg_neg]
      change w.fst * lPNorm p u + ∑ i : Fin d, w.snd.ofLp i * (-u).ofLp i ≤ 0 at hinner
      rw [hsum_inner, hu_norm] at hinner
      have hdiv : S / S ^ (1 / p) ≤ -w.fst := by
        rw [div_le_iff₀ hSp_pos]
        change w.fst * S ^ (1 / p) + S ≤ 0 at hinner
        rw [one_div] at hinner ⊢
        ring_nf at hinner ⊢
        linarith
      have hpow_div : S / S ^ (1 / p) = S ^ (1 / q) := by
        have h1 : S ^ (1 : ℝ) / S ^ (1 / p) = S ^ ((1 : ℝ) - 1 / p) :=
          (Real.rpow_sub hS_pos 1 (1 / p)).symm
        rw [Real.rpow_one] at h1
        rw [h1]
        congr 1
        have hinv := hpq.inv_add_inv_eq_one
        rw [one_div, one_div]
        linarith
      rw [hpow_div] at hdiv
      exact hdiv
  · rw [mem_pCone_iff hp1] at hz
    rw [WithLp.prod_inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    have hholder : ∑ i : Fin d, z.snd.ofLp i * w.snd.ofLp i ≤
        lPNorm p z.snd * lPNorm q w.snd :=
      Real.inner_le_Lp_mul_Lq Finset.univ z.snd.ofLp w.snd.ofLp hpq
    have hmul : lPNorm p z.snd * lPNorm q w.snd ≤ z.fst * (-w.fst) :=
      mul_le_mul hz hq_le (lPNorm_nonneg q w.snd) ((lPNorm_nonneg p z.snd).trans hz)
    change w.fst * z.fst + ∑ i : Fin d, w.snd.ofLp i * z.snd.ofLp i ≤ 0
    simp_rw [mul_comm (w.snd.ofLp _) (z.snd.ofLp _)]
    linarith

/-- For `1 < p`, the $\ell_p$-cone `PaperLib.Optimization.Conic.pCone d p` is smooth. -/
theorem isSmooth_pCone {d : ℕ} {p : ℝ} (hp : 1 < p) :
    IsSmooth (pCone d p) := by
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq : 1 < q := (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)
  rw [isSmooth_iff_isStrictlyConvex_polar]
  have hq_sc := isStrictlyConvex_pCone (d := d) hq
  rw [isStrictlyConvex_iff_openSegment_subset_interior
    (isRegular_polar_iff.mpr (isRegular_pCone d hp.le))]
  intro x y hx_pol hx0 hy_pol hy0 hnot_col z hz_seg
  have hx_q : -x ∈ pCone d q := (mem_polar_pCone_iff hp hq hpq).mp hx_pol
  have hy_q : -y ∈ pCone d q := (mem_polar_pCone_iff hp hq hpq).mp hy_pol
  have hnot_col_neg : ∀ r : ℝ, 0 < r → -y ≠ r • (-x) := fun r hr hcol ↦
    hnot_col r hr (neg_injective (by simpa [smul_neg] using hcol))
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
  have hmid_int : a • (-x) + b • (-y) ∈
      interior (pCone d q : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :=
    (isStrictlyConvex_iff_openSegment_subset_interior (isRegular_pCone d hq.le)).mp hq_sc
      hx_q (neg_ne_zero.mpr hx0) hy_q (neg_ne_zero.mpr hy0) hnot_col_neg
      ⟨a, b, ha, hb, hab, rfl⟩
  let e : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₜ
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := Homeomorph.neg _
  have hset : ((pCone d p).polar : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
      e ⁻¹' (pCone d q : Set _) := by
    ext w
    exact mem_polar_pCone_iff hp hq hpq
  have hint := e.preimage_interior (pCone d q : Set _)
  rw [← hset] at hint
  rw [← hint]
  change -(a • x + b • y) ∈ interior (pCone d q : Set _)
  have hneg_eq : -(a • x + b • y) = a • (-x) + b • (-y) := by module
  rwa [hneg_eq]

/-- For `1 < p`, the $\ell_p$-cone `PaperLib.Optimization.Conic.pCone d p` is strictly convex and
smooth. -/
theorem isStrictlyConvexAndSmooth_pCone {d : ℕ} {p : ℝ} (hp : 1 < p) :
    IsStrictlyConvexAndSmooth (pCone d p) :=
  isStrictlyConvexAndSmooth_iff.mpr ⟨isStrictlyConvex_pCone hp, isSmooth_pCone hp⟩

/-- **Polar cone of a circular cone**: for opening angle `0 < θ < π / 2`,
`w ∈ (circularCone d θ).polar` if and only if `-w ∈ circularCone d (π / 2 - θ)`. -/
theorem mem_polar_circularCone_iff {d : ℕ} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    w ∈ (circularCone d θ).polar ↔ -w ∈ circularCone d (Real.pi / 2 - θ) := by
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ₀ hθ₁
  have htan_comp : Real.tan (Real.pi / 2 - θ) = (Real.tan θ)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      Real.tan_eq_sin_div_cos, inv_div]
  rw [mem_polar_iff, mem_circularCone_iff, WithLp.neg_fst, WithLp.neg_snd, norm_neg, htan_comp]
  refine ⟨fun hw ↦ ?_, fun ⟨hw_fst, hw_norm⟩ z hz ↦ ?_⟩
  · have hz0 : WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) ∈ circularCone d θ := by
      rw [mem_circularCone_iff]
      simp [htan_pos.le]
    have h0 := hw _ hz0
    rw [WithLp.prod_inner_apply] at h0
    simp only [RCLike.inner_apply, RCLike.conj_to_real, inner_zero_left, add_zero] at h0
    change w.fst * 1 ≤ 0 at h0
    refine ⟨by linarith, ?_⟩
    by_cases hw_snd : w.snd = 0
    · rw [hw_snd, norm_zero]
      exact mul_nonneg (by linarith) (inv_nonneg.mpr htan_pos.le)
    · have hnorm_pos : 0 < ‖w.snd‖ := norm_pos_iff.mpr hw_snd
      let z₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
        WithLp.toLp 2 (‖w.snd‖ / Real.tan θ, w.snd)
      have hz₁_mem : z₁ ∈ circularCone d θ := by
        rw [mem_circularCone_iff]
        simp only [z₁, WithLp.toLp_fst, WithLp.toLp_snd]
        refine ⟨div_nonneg (norm_nonneg _) htan_pos.le, ?_⟩
        rw [div_mul_cancel₀ _ htan_pos.ne']
      have h1 := hw z₁ hz₁_mem
      rw [WithLp.prod_inner_apply] at h1
      simp only [z₁, RCLike.inner_apply, RCLike.conj_to_real] at h1
      change w.fst * (‖w.snd‖ / Real.tan θ) + inner ℝ w.snd w.snd ≤ 0 at h1
      rw [real_inner_self_eq_norm_sq] at h1
      have hle_sq : ‖w.snd‖ ^ 2 ≤ (-w.fst) * (‖w.snd‖ * (Real.tan θ)⁻¹) := by
        rw [← div_eq_mul_inv]
        linarith
      rw [sq, mul_left_comm] at hle_sq
      exact le_of_mul_le_mul_left hle_sq hnorm_pos
  · rw [mem_circularCone_iff] at hz
    rw [WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    change w.fst * z.fst + inner ℝ z.snd w.snd ≤ 0
    have hcs : inner ℝ z.snd w.snd ≤ ‖z.snd‖ * ‖w.snd‖ := real_inner_le_norm z.snd w.snd
    have hmul : ‖z.snd‖ * ‖w.snd‖ ≤ z.fst * (-w.fst) := by
      calc ‖z.snd‖ * ‖w.snd‖
          ≤ (z.fst * Real.tan θ) * ((-w.fst) * (Real.tan θ)⁻¹) :=
            mul_le_mul hz.2 hw_norm (norm_nonneg _) (mul_nonneg hz.1 htan_pos.le)
        _ = (z.fst * (-w.fst)) * (Real.tan θ * (Real.tan θ)⁻¹) := by ring
        _ = z.fst * (-w.fst) := by rw [mul_inv_cancel₀ htan_pos.ne', mul_one]
    linarith

/-- For `0 < θ < π / 2`, the circular cone `ProperCone.circularCone d θ` is smooth. -/
theorem isSmooth_circularCone {d : ℕ} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    IsSmooth (circularCone d θ) := by
  have hθ'_pos : 0 < Real.pi / 2 - θ := sub_pos.mpr hθ₁
  have hθ'_lt : Real.pi / 2 - θ < Real.pi / 2 := sub_lt_self _ hθ₀
  have hreg : (circularCone d θ).IsRegular :=
    ProperCone.isRegular_iff.mpr ⟨isSalient_circularCone d θ, isSolid_circularCone hθ₀ hθ₁⟩
  rw [isSmooth_iff_isStrictlyConvex_polar]
  have hcomp_sc := isStrictlyConvex_circularCone (d := d) hθ'_pos hθ'_lt
  have hcomp_reg : (circularCone d (Real.pi / 2 - θ)).IsRegular :=
    ProperCone.isRegular_iff.mpr ⟨isSalient_circularCone d _, isSolid_circularCone hθ'_pos hθ'_lt⟩
  rw [isStrictlyConvex_iff_openSegment_subset_interior (isRegular_polar_iff.mpr hreg)]
  intro x y hx_pol hx0 hy_pol hy0 hnot_col z hz_seg
  have hx_c : -x ∈ circularCone d (Real.pi / 2 - θ) :=
    (mem_polar_circularCone_iff hθ₀ hθ₁).mp hx_pol
  have hy_c : -y ∈ circularCone d (Real.pi / 2 - θ) :=
    (mem_polar_circularCone_iff hθ₀ hθ₁).mp hy_pol
  have hnot_col_neg : ∀ r : ℝ, 0 < r → -y ≠ r • (-x) := fun r hr hcol ↦
    hnot_col r hr (neg_injective (by simpa [smul_neg] using hcol))
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
  have hmid_int : a • (-x) + b • (-y) ∈
      interior (circularCone d (Real.pi / 2 - θ) :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :=
    (isStrictlyConvex_iff_openSegment_subset_interior hcomp_reg).mp hcomp_sc
      hx_c (neg_ne_zero.mpr hx0) hy_c (neg_ne_zero.mpr hy0) hnot_col_neg
      ⟨a, b, ha, hb, hab, rfl⟩
  let e : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₜ
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := Homeomorph.neg _
  have hset : ((circularCone d θ).polar : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
      e ⁻¹' (circularCone d (Real.pi / 2 - θ) : Set _) := by
    ext w
    exact mem_polar_circularCone_iff hθ₀ hθ₁
  have hint := e.preimage_interior (circularCone d (Real.pi / 2 - θ) : Set _)
  rw [← hset] at hint
  rw [← hint]
  change -(a • x + b • y) ∈ interior (circularCone d (Real.pi / 2 - θ) : Set _)
  have hneg_eq : -(a • x + b • y) = a • (-x) + b • (-y) := by module
  rwa [hneg_eq]

/-- For `0 < θ < π / 2`, the circular cone `ProperCone.circularCone d θ` is strictly convex and
smooth. -/
theorem isStrictlyConvexAndSmooth_circularCone {d : ℕ} {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) : IsStrictlyConvexAndSmooth (circularCone d θ) :=
  isStrictlyConvexAndSmooth_iff.mpr ⟨isStrictlyConvex_circularCone hθ₀ hθ₁,
    isSmooth_circularCone hθ₀ hθ₁⟩

/-! ### Concrete Witnesses on `Fin 2` -/

/-- Positive and negative membership witnesses for `PaperLib.Optimization.Conic.pCone 2 3`. -/
example :
    WithLp.toLp 2 ((2 : ℝ), (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))) ∈ pCone 2 3 ∧
      WithLp.toLp 2 ((1 : ℝ), (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))) ∉ pCone 2 3 := by
  have hsum : (∑ i : Fin 2, |(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)).ofLp i| ^ (3 : ℝ)) =
    2 := by
    simp [Fin.sum_univ_two]
    norm_num
  rw [mem_pCone_iff (by norm_num), mem_pCone_iff (by norm_num)]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, hsum]
  refine ⟨?_, ?_⟩
  · calc (2 : ℝ) ^ (1 / (3 : ℝ)) ≤ (8 : ℝ) ^ (1 / (3 : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by norm_num
      _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  · rw [not_le]
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / (3 : ℝ)) := (Real.one_rpow _).symm
      _ < (2 : ℝ) ^ (1 / (3 : ℝ)) :=
          Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)

/-- `PaperLib.Optimization.Conic.pCone 2 3` is smooth. -/
theorem isSmooth_pCone_fin_two_three : IsSmooth (pCone 2 3) :=
  isSmooth_pCone (by norm_num)

/-- `ProperCone.circularCone 2 (Real.pi / 3)` is smooth. -/
theorem isSmooth_circularCone_fin_two_pi_div_three :
    IsSmooth (circularCone 2 (Real.pi / 3)) :=
  isSmooth_circularCone (by positivity) (by linarith [Real.pi_pos])

/-- The $\ell_1$-cone `PaperLib.Optimization.Conic.pCone 2 1` is not strictly convex, since the
open segment between `(1, (1, 0))` and `(1, (0, 1))` lies in its boundary. -/
theorem not_isStrictlyConvex_pCone_fin_two_one : ¬ IsStrictlyConvex (pCone 2 1) := by
  intro hSC
  let x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ((1 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
  let y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ((1 : ℝ), (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
  have hx : x ∈ pCone 2 1 := by
    rw [mem_pCone_iff le_rfl]
    simp [x, Fin.sum_univ_two]
  have hy : y ∈ pCone 2 1 := by
    rw [mem_pCone_iff le_rfl]
    simp [y, Fin.sum_univ_two]
  have hx0 : x ≠ 0 := by
    intro h0
    have := congrArg WithLp.fst h0
    simp [x] at this
  have hy0 : y ≠ 0 := by
    intro h0
    have := congrArg WithLp.fst h0
    simp [y] at this
  have hnot_col : ∀ r : ℝ, 0 < r → y ≠ r • x := by
    intro r _ hcol
    have := congrFun (congrArg WithLp.ofLp (congrArg WithLp.snd hcol)) 1
    simp [x, y] at this
  have hmid_int :=
    (isStrictlyConvex_iff_openSegment_subset_interior (isRegular_pCone 2 le_rfl)).mp hSC
      hx hx0 hy hy0 hnot_col
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  rw [mem_interior_pCone_iff le_rfl] at hmid_int
  simp only [x, y, Fin.sum_univ_two, WithLp.add_snd, WithLp.smul_snd, WithLp.toLp_snd,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add,
    Real.rpow_one, one_div, inv_one, WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst] at hmid_int
  norm_num at hmid_int

/-- The $\ell_1$-cone `PaperLib.Optimization.Conic.pCone 2 1` is not smooth, since its polar cone
contains non-collinear vectors `(-1, (1, 1))` and `(-1, (1, -1))` whose midpoint `(-1, (1, 0))`
lies on the boundary. -/
theorem not_isSmooth_pCone_fin_two_one : ¬ IsSmooth (pCone 2 1) := by
  intro hSm
  have hPol : IsStrictlyConvex (pCone 2 1).polar := hSm.isStrictlyConvex_polar
  let n₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ((-1 : ℝ), (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)))
  let n₂ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ((-1 : ℝ), (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)))
  have hn₁ : n₁ ∈ (pCone 2 1).polar := by
    rw [mem_polar_iff]
    intro z hz
    rw [mem_pCone_iff le_rfl] at hz
    simp only [Fin.sum_univ_two, Real.rpow_one, one_div, inv_one] at hz
    rw [WithLp.prod_inner_apply, PiLp.inner_apply]
    simp only [n₁, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change (-1 : ℝ) * z.fst + (1 * z.snd.ofLp 0 + 1 * z.snd.ofLp 1) ≤ 0
    linarith [le_abs_self (z.snd.ofLp 0), le_abs_self (z.snd.ofLp 1)]
  have hn₂ : n₂ ∈ (pCone 2 1).polar := by
    rw [mem_polar_iff]
    intro z hz
    rw [mem_pCone_iff le_rfl] at hz
    simp only [Fin.sum_univ_two, Real.rpow_one, one_div, inv_one] at hz
    rw [WithLp.prod_inner_apply, PiLp.inner_apply]
    simp only [n₂, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change (-1 : ℝ) * z.fst + (1 * z.snd.ofLp 0 + (-1) * z.snd.ofLp 1) ≤ 0
    linarith [le_abs_self (z.snd.ofLp 0), neg_le_abs (z.snd.ofLp 1)]
  have hn₁0 : n₁ ≠ 0 := by
    intro h0
    have := congrArg WithLp.fst h0
    simp [n₁] at this
  have hn₂0 : n₂ ≠ 0 := by
    intro h0
    have := congrArg WithLp.fst h0
    simp [n₂] at this
  have hnot_col : ∀ r : ℝ, 0 < r → n₂ ≠ r • n₁ := by
    intro r _ hcol
    have hfst := congrArg WithLp.fst hcol
    have hsnd := congrFun (congrArg WithLp.ofLp (congrArg WithLp.snd hcol)) 1
    simp [n₁, n₂] at hfst hsnd
    linarith
  have hm_int :=
    (isStrictlyConvex_iff_openSegment_subset_interior hPol.isRegular).mp hPol
      hn₁ hn₁0 hn₂ hn₂0 hnot_col
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hm_int)
  let δ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (r / 2, 0)
  have hmem : (1 / 2 : ℝ) • n₁ + (1 / 2 : ℝ) • n₂ + δ ∈ (pCone 2 1).polar := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, WithLp.norm_toLp_fst,
      Real.norm_of_nonneg (by positivity)]
    linarith)
  let x₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ((1 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
  have hx₀ : x₀ ∈ pCone 2 1 := by
    rw [mem_pCone_iff le_rfl]
    simp [x₀, Fin.sum_univ_two]
  have hinner := (mem_polar_iff).mp hmem x₀ hx₀
  rw [WithLp.prod_inner_apply, PiLp.inner_apply] at hinner
  simp only [x₀, n₁, n₂, δ, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_two,
    WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.cons_val_zero, Matrix.cons_val_one] at hinner
  change (1 / 2 * (-1 : ℝ) + 1 / 2 * (-1 : ℝ) + r / 2) * 1 +
    ((1 / 2 * (1 : ℝ) + 1 / 2 * (1 : ℝ) + 0) * 1 +
      (1 / 2 * (1 : ℝ) + 1 / 2 * (-1 : ℝ) + 0) * 0) ≤ 0 at hinner
  linarith

end PaperLib.Optimization.Conic
