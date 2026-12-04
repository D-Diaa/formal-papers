/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.BoundaryHierarchy
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.StokesOseenExterior.AnnularBogovskii.SmoothSolver
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Annular Bogovskii Solver for Arbitrary Aspect Ratios

Arbitrary-dimension ($n \ge 2$) radial rescaling and dyadic shell extension for smooth compactly
supported Bogovskii divergence right inverses on spherical shells
$A_{R, L}^{(n)} = \{y \in \mathbb{R}^n : R < \|y\| < L R\}$ ($R > 0$, $1 < L < \infty$),
upgrading bounded-aspect-ratio ($1 < L \le 4$) gradient bounds $O((L - 1)^{-q})$ to all
$1 < L < \infty$ with the sharp bound $O((L / (L - 1))^q)$, plus an unconditional 3D solver.

## Main results

* `PaperLib.Analysis.AnnularBogovskii.rescale_annularBogovskii`: radial rescaling $A_{1,L}^{(n)}
  \to A_{R,L}^{(n)}$ preserving $C_c^\infty$, $\mathrm{div}$, and exact $L^q$ scaling for all
  $n \in \mathbb{N}$ and $q \in \mathbb{R}$.
* `PaperLib.Analysis.AnnularBogovskii.exists_annularBogovskii_smooth_of_boundedAspect`:
  $n \ge 2$, $q > 1$ extension from $1 < L \le 4$ to all $1 < L < \infty$.
* `PaperLib.Analysis.AnnularBogovskii.exists_annularBogovskii_operator_of_boundedAspect`:
  $n \ge 2$ exponent-independent solver operator extension bounded for every $q \in (1, \infty)$.
* `PaperLib.Analysis.AnnularBogovskii.exists_annularBogovskii_smooth`: unconditional 3D smooth
  compactly supported annular Bogovskii solver for all $q > 1$, $R > 0$, and $1 < L < \infty$.

## References

* W. Borchers and H. Sohr, Hokkaido Math. J. 19 (1990), 67–87, doi:10.14492/hokmj/1381517172.
* R. G. Durán and M. A. Muschietti, Studia Math. 148 (2001), 207–219, doi:10.4064/sm148-3-2.
* G. Acosta, R. G. Durán, and M. A. Muschietti, Adv. Math. 206 (2006), 373–401,
  doi:10.1016/j.aim.2005.09.004.
* G. P. Galdi, *Navier-Stokes Equations*, 2nd ed., Springer, 2011, doi:10.1007/978-0-387-09620-9.
-/

noncomputable section

namespace PaperLib.Analysis.AnnularBogovskii

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev shell (n : ℕ) (r₁ r₂ : ℝ) : Set (E n) := TauCeti.PDE.sphericalShell n r₁ r₂

/-! ### Elementary convexity, finite-overlap, and discrete Hardy inequalities -/

private lemma sq_sum_le_three_mul_sum_sq {s : Finset ℕ} (hs : s.card ≤ 3) (c : ℕ → ℝ) :
    (∑ k ∈ s, c k) ^ 2 ≤ 3 * ∑ k ∈ s, c k ^ 2 :=
  (sq_sum_le_card_mul_sum_sq (s := s) (f := c)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma sum_rpow_le_three_rpow_mul_sum_rpow {s : Finset ℕ} (hs : s.card ≤ 3) {p : ℝ}
    (hp : 0 < p) {a : ℕ → ℝ} (ha : ∀ k ∈ s, 0 ≤ a k) :
    (∑ k ∈ s, a k) ^ p ≤ (3 : ℝ) ^ p * ∑ k ∈ s, a k ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow hp.ne']
  · obtain ⟨k₀, hk₀, hmax⟩ := s.exists_max_image a hne
    have hsum_le : ∑ k ∈ s, a k ≤ 3 * a k₀ := (Finset.sum_le_sum hmax).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (ha k₀ hk₀))
    exact ((Real.rpow_le_rpow (Finset.sum_nonneg ha) hsum_le hp.le).trans_eq
      (Real.mul_rpow (by norm_num) (ha k₀ hk₀))).trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k hk ↦ Real.rpow_nonneg (ha k hk) p) hk₀)
        (Real.rpow_nonneg (by norm_num) p))

private lemma sum_three_rpow_le {q : ℝ} (hq : 1 ≤ q) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ q ≤ (3 : ℝ) ^ (q - 1) * (a ^ q + b ^ q + c ^ q) := by
  have h1 := (convexOn_rpow hq).2 (mem_Ici.mpr ha) (mem_Ici.mpr (by positivity :
    0 ≤ (1 / 2 : ℝ) * b + (1 / 2 : ℝ) * c)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  have h2 := (convexOn_rpow hq).2 (mem_Ici.mpr hb) (mem_Ici.mpr hc)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  rw [show (1 / 3 : ℝ) * a + 2 / 3 * (1 / 2 * b + 1 / 2 * c) = (a + b + c) / 3 by ring,
    Real.div_rpow (by positivity) (by norm_num)] at h1
  have h3q : (0 : ℝ) < (3 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have h3p : (3 : ℝ) ^ q = (3 : ℝ) ^ (q - 1) * 3 := by
    rw [← Real.rpow_add_one (by norm_num : (3 : ℝ) ≠ 0)]; ring_nf
  have hmul := mul_le_mul_of_nonneg_left h1 h3q.le; rw [mul_div_cancel₀ _ h3q.ne'] at hmul
  have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg h3q.le (by norm_num : (0 : ℝ) ≤ 2 / 3))
  have heq : (3 : ℝ) ^ q * (1 / 3 * a ^ q + 2 / 3 * (1 / 2 * b ^ q + 1 / 2 * c ^ q)) =
      (3 : ℝ) ^ (q - 1) * (a ^ q + b ^ q + c ^ q) := by rw [h3p]; ring
  linarith

private lemma sum_triangular_swap (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1), f k j =
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.Ico j (N + 1), f k j := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨k, j⟩ hp ↦ ?_)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) (fun ⟨j, k⟩ hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico, Nat.lt_succ_iff] at hp ⊢
    exact ⟨hp.2.trans hp.1, hp.2, hp.1⟩
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico, Nat.lt_succ_iff] at hp ⊢
    exact ⟨⟨k, j⟩, ⟨hp.2.2, hp.2.1⟩, rfl⟩

private lemma discrete_hardy_dyadic {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 1 < q) (N : ℕ)
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ (-(n : ℝ) * (k : ℝ) * (q - 1)) *
      (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((n : ℝ) * (j : ℝ) * (1 - 1 / q)) * a j) ^ q ≤
      (1 - (2 : ℝ) ^ (-(n : ℝ) * (1 - 1 / q))) ^ (-q) * ∑ j ∈ Finset.range (N + 1), a j ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let α : ℝ := (n : ℝ) * (1 - 1 / q); let r : ℝ := (2 : ℝ) ^ (-α); let p : ℝ := q / (q - 1)
  have hα_pos : 0 < α := mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr ((div_lt_one hq0).mpr hq))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have h1r_pos : 0 < 1 - r := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα_pos))
  have hgeom : ∀ M : ℕ, ∑ m ∈ Finset.range M, r ^ m ≤ (1 - r)⁻¹ := fun M ↦ by
    rw [inv_eq_one_div, le_div_iff₀' h1r_pos]
    linarith [geom_sum_mul_neg r M, pow_nonneg hr_pos.le M]
  have hpq : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hq1).mpr (sub_lt_self q zero_lt_one),
      by dsimp only [p]; field_simp [hq0.ne', hq1.ne']; ring⟩
  have h1p : 1 / p = 1 - 1 / q := by dsimp only [p]; field_simp [hq0.ne', hq1.ne']
  have hk_bound : ∀ k : ℕ, (2 : ℝ) ^ (-(n : ℝ) * (k : ℝ) * (q - 1)) *
        (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((n : ℝ) * (j : ℝ) * (1 - 1 / q)) * a j) ^ q ≤
        (1 - r) ^ (-(q - 1)) * ∑ j ∈ Finset.range (k + 1), r ^ (k - j) * a j ^ q := fun k ↦ by
    have hscale : (2 : ℝ) ^ (-α * (k : ℝ)) *
        (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((n : ℝ) * (j : ℝ) * (1 - 1 / q)) * a j) =
        ∑ j ∈ Finset.range (k + 1), r ^ (k - j) * a j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← mul_assoc, ← Real.rpow_add two_pos]; dsimp only [r, α]
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; congr 1; ring_nf
    have hpow : ((2 : ℝ) ^ (-α * (k : ℝ))) ^ q = (2 : ℝ) ^ (-(n : ℝ) * (k : ℝ) * (q - 1)) := by
      rw [← Real.rpow_mul two_pos.le]; congr 1; dsimp only [α]; field_simp [hq0.ne']
    rw [← hpow, ← Real.mul_rpow (Real.rpow_nonneg two_pos.le _)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg two_pos.le _) (ha j)), hscale]
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range (k + 1))
      (f := fun j ↦ (r ^ (k - j)) ^ (1 / p)) (g := fun j ↦ (r ^ (k - j)) ^ (1 / q) * a j) hpq
      (fun _ _ ↦ Real.rpow_nonneg (pow_nonneg hr_pos.le _) _)
      (fun j _ ↦ mul_nonneg (Real.rpow_nonneg (pow_nonneg hr_pos.le _) _) (ha j))
    simp_rw [show ∀ j, (r ^ (k - j)) ^ (1 / p) * ((r ^ (k - j)) ^ (1 / q) * a j) =
        r ^ (k - j) * a j from fun j ↦ by
          rw [← mul_assoc, ← Real.rpow_add (pow_pos hr_pos _)]
          simp only [one_div]; rw [hpq.inv_add_inv_eq_one, Real.rpow_one],
      show ∀ j, ((r ^ (k - j)) ^ (1 / p)) ^ p = r ^ (k - j) from fun j ↦ by
        rw [← Real.rpow_mul (pow_nonneg hr_pos.le _), one_div_mul_cancel hpq.ne_zero,
          Real.rpow_one],
      show ∀ j, ((r ^ (k - j)) ^ (1 / q) * a j) ^ q = r ^ (k - j) * a j ^ q from fun j ↦ by
        rw [Real.mul_rpow (Real.rpow_nonneg (pow_nonneg hr_pos.le _) _) (ha j),
          ← Real.rpow_mul (pow_nonneg hr_pos.le _), one_div_mul_cancel hq0.ne', Real.rpow_one]]
      at hholder
    have hsr : 0 ≤ ∑ j ∈ Finset.range (k + 1), r ^ (k - j) :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr_pos.le _
    have hsra : 0 ≤ ∑ j ∈ Finset.range (k + 1), r ^ (k - j) * a j ^ q :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hr_pos.le _) (Real.rpow_nonneg (ha j) q)
    have hhq := Real.rpow_le_rpow
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hr_pos.le _) (ha j)) hholder hq0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hsr _) (Real.rpow_nonneg hsra _), ← Real.rpow_mul hsr,
      ← Real.rpow_mul hsra, one_div_mul_cancel hq0.ne', Real.rpow_one, h1p,
      show (1 - 1 / q) * q = q - 1 by field_simp [hq0.ne']] at hhq
    have hrev : ∑ j ∈ Finset.range (k + 1), r ^ (k - j) ≤ (1 - r)⁻¹ := by
      have href := Finset.sum_range_reflect (fun m ↦ r ^ m) (k + 1)
      simp only [Nat.add_sub_cancel] at href; rw [href]; exact hgeom (k + 1)
    exact hhq.trans (mul_le_mul_of_nonneg_right (by
      rw [Real.rpow_neg h1r_pos.le, ← Real.inv_rpow h1r_pos.le]
      exact Real.rpow_le_rpow hsr hrev hq1.le) hsra)
  have h1 : ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ (-(n : ℝ) * (k : ℝ) * (q - 1)) *
      (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((n : ℝ) * (j : ℝ) * (1 - 1 / q)) * a j) ^ q ≤
      (1 - r) ^ (-(q - 1)) *
        ∑ j ∈ Finset.range (N + 1), a j ^ q * ∑ k ∈ Finset.Ico j (N + 1), r ^ (k - j) := by
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun k _ ↦ hk_bound k).trans_eq ?_
    rw [← Finset.mul_sum, sum_triangular_swap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h2 : ∑ j ∈ Finset.range (N + 1), a j ^ q * ∑ k ∈ Finset.Ico j (N + 1), r ^ (k - j) ≤
      ∑ j ∈ Finset.range (N + 1), a j ^ q * (1 - r)⁻¹ := Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_left (by
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hadd := Finset.sum_Ico_add (fun m ↦ r ^ (m - j)) 0 (N + 1 - j) j
      simp only [zero_add, Nat.add_sub_cancel_left, Nat.Ico_zero_eq_range] at hadd
      rw [← show N + 1 - j + j = N + 1 by omega, ← hadd]; exact hgeom _)
      (Real.rpow_nonneg (ha j) q)
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h1r_pos.le _))).trans_eq ?_
  rw [← Finset.sum_mul, ← mul_assoc, ← Real.rpow_neg_one (1 - r), mul_right_comm,
    ← Real.rpow_add h1r_pos]
  rw [show 1 - r = 1 - (2 : ℝ) ^ (-(n : ℝ) * (1 - 1 / q)) by dsimp only [r, α]; ring_nf]
  congr 1; ring_nf

private lemma exists_pow_two_succ_ge (L : ℝ) : ∃ m : ℕ, L ≤ (2 : ℝ) ^ (m + 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt L one_lt_two
  exact ⟨n, hn.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ n))⟩

private def dyadicAspectNat (L : ℝ) : ℕ := Nat.find (exists_pow_two_succ_ge L)

private lemma dyadicAspectNat_spec {L : ℝ} (hL : 2 < L) :
    1 ≤ dyadicAspectNat L ∧ (2 : ℝ) ^ dyadicAspectNat L < L ∧
      L ≤ (2 : ℝ) ^ (dyadicAspectNat L + 1) := by
  have hN_le : L ≤ (2 : ℝ) ^ (dyadicAspectNat L + 1) := Nat.find_spec (exists_pow_two_succ_ge L)
  have hN_pos : 1 ≤ dyadicAspectNat L := by
    by_contra h0; rw [(by omega : dyadicAspectNat L = 0), zero_add, pow_one] at hN_le; linarith
  have hmin : ¬ L ≤ (2 : ℝ) ^ (dyadicAspectNat L - 1 + 1) :=
    Nat.find_min (exists_pow_two_succ_ge L) (Nat.sub_lt hN_pos zero_lt_one)
  rw [Nat.sub_add_cancel hN_pos] at hmin; exact ⟨hN_pos, lt_of_not_ge hmin, hN_le⟩

private lemma integrable_sum_nat {n : ℕ} {μ : Measure (E n)} (s : Finset ℕ)
    {f : ℕ → E n → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, f k x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    convert (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) using 1
    ext x; exact Finset.sum_insert hk

private lemma integral_sum_nat {n : ℕ} {μ : Measure (E n)} (s : Finset ℕ)
    {f : ℕ → E n → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ x, ∑ k ∈ s, f k x ∂μ = ∑ k ∈ s, ∫ x, f k x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [integral_add (hf k (Finset.mem_insert_self k s))
      (integrable_sum_nat s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-! ### Scaling change of variables and radial rescaling reduction -/

private def gradFrobSq {n : ℕ} (w : E n → E n) (y : E n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single j 1)) ^ 2

private lemma gradFrobSq_nonneg {n : ℕ} (w : E n → E n) (y : E n) : 0 ≤ gradFrobSq w y :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma contDiff_coord {n : ℕ} (u : E n → E n) (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ (fun z ↦ u z i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).contDiff.comp hu

private lemma hasCompactSupport_and_tsupport_subset {n : ℕ} {F : Type*} [Zero F]
    (f : E n → F) (K : Set (E n)) (hK : IsCompact K) (hf_zero : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f ∧ tsupport f ⊆ K := by
  have hsub : tsupport f ⊆ K :=
    closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx (hf_zero x hxK)) hK.isClosed
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport f).trans hsub), hsub⟩

private lemma smul_image_sphericalShell {n : ℕ} {c r₁ r₂ : ℝ} (hc : 0 < c) :
    (fun x : E n ↦ c • x) '' shell n r₁ r₂ = shell n (c * r₁) (c * r₂) := by
  ext y; simp only [mem_image, TauCeti.PDE.mem_sphericalShell]
  refine ⟨fun ⟨x, ⟨h1, h2⟩, hx⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨c⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ hc.ne' y⟩⟩
  · subst hx; rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact ⟨mul_lt_mul_of_pos_left h1 hc, mul_lt_mul_of_pos_left h2 hc⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← div_eq_inv_mul, lt_div_iff₀' hc]
    exact h1
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← div_eq_inv_mul,
      div_lt_iff₀ hc, mul_comm]; exact h2

private lemma smul_image_closedBall {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (fun x : E n ↦ r • x) '' Metric.closedBall (0 : E n) 1 = Metric.closedBall (0 : E n) r := by
  ext y; simp only [mem_image, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr.ne' y⟩⟩
  · subst hy; rw [norm_smul, Real.norm_of_nonneg hr.le]; exact mul_le_of_le_one_right hr.le hx
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul, div_le_one hr]
    exact hy

private lemma setIntegral_smul_En {n : ℕ} {S : Set (E n)} (hS : MeasurableSet S) {c : ℝ}
    (hc : 0 < c) (g : E n → ℝ) :
    ∫ y in (fun x : E n ↦ c • x) '' S, g y = c ^ n * ∫ x in S, g (c • x) := by
  let T : E n →L[ℝ] E n := c • ContinuousLinearMap.id ℝ (E n)
  change ∫ y in (⇑T) '' S, g y = c ^ n * ∫ x in S, g (c • x)
  rw [integral_image_eq_integral_abs_det_fderiv_smul (f := ⇑T) volume hS
      (fun x _ ↦ T.hasFDerivAt.hasFDerivWithinAt)
      (fun _ _ _ _ h ↦ smul_right_injective (E n) hc.ne' h), ← integral_const_mul]
  refine setIntegral_congr_fun hS fun x _ ↦ ?_
  have hdet : T.toLinearMap.det = c ^ n := by
    simp [T, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  change |T.toLinearMap.det| • g (c • x) = c ^ n * g (c • x)
  rw [hdet, abs_of_pos (pow_pos hc n), smul_eq_mul]

private lemma setIntegral_smul_shell {n : ℕ} {c r₁ r₂ : ℝ} (hc : 0 < c) (g : E n → ℝ) :
    ∫ y in shell n (c * r₁) (c * r₂), g y = c ^ n * ∫ x in shell n r₁ r₂, g (c • x) :=
  (smul_image_sphericalShell hc) ▸
    setIntegral_smul_En (TauCeti.PDE.isOpen_sphericalShell n r₁ r₂).measurableSet hc g

private lemma integral_smul_full {n : ℕ} {c : ℝ} (hc : 0 < c) (g : E n → ℝ) :
    ∫ y : E n, g y = c ^ n * ∫ x : E n, g (c • x) := by
  have himg : (fun x : E n ↦ c • x) '' univ = univ :=
    eq_univ_of_forall fun y ↦ ⟨c⁻¹ • y, mem_univ _, smul_inv_smul₀ hc.ne' y⟩
  rw [← setIntegral_univ, ← himg, setIntegral_smul_En MeasurableSet.univ hc g, setIntegral_univ]

private lemma pull_annular_props {n : ℕ} {R L : ℝ} (hR : 0 < R)
    {f : E n → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hf_tsupp : tsupport f ⊆ shell n R (L * R)) (hf_mean : ∫ y in shell n R (L * R), f y = 0) :
    ContDiff ℝ ∞ (fun x ↦ f (R • x)) ∧ HasCompactSupport (fun x ↦ f (R • x)) ∧
    tsupport (fun x ↦ f (R • x)) ⊆ shell n 1 L ∧ ∫ x in shell n 1 L, f (R • x) = 0 := by
  let K₀ : Set (E n) := (fun y : E n ↦ R⁻¹ • y) '' tsupport f
  have hK₀_sub : K₀ ⊆ shell n 1 L := fun _ ⟨y, hy, hyx⟩ ↦ by
    subst hyx; have hyA := TauCeti.PDE.mem_sphericalShell.mp (hf_tsupp hy)
    rw [TauCeti.PDE.mem_sphericalShell, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact ⟨(one_lt_inv_mul₀ hR).mpr hyA.1, by rw [← div_eq_inv_mul, div_lt_iff₀ hR]; exact hyA.2⟩
  obtain ⟨hf₀_supp, hf₀_tsupp_K⟩ := hasCompactSupport_and_tsupport_subset (fun x ↦ f (R • x)) K₀
    (hf_supp.isCompact.image (continuous_const_smul R⁻¹)) fun x hxK₀ ↦
      image_eq_zero_of_notMem_tsupport (f := f) fun hmem ↦
        hxK₀ ⟨R • x, hmem, inv_smul_smul₀ hR.ne' x⟩
  have hcov := setIntegral_smul_shell (n := n) hR (r₁ := 1) (r₂ := L) f
  rw [mul_one, mul_comm R L, hf_mean] at hcov
  exact ⟨hf_cd.comp (contDiff_const_smul R), hf₀_supp, hf₀_tsupp_K.trans hK₀_sub,
    (mul_eq_zero.mp hcov.symm).resolve_left (pow_ne_zero n hR.ne')⟩

/-- **Radial rescaling of smooth annular Bogovskii solvers.**
Rescaling a smooth compactly supported solver $w_0 \in C_c^\infty(A_{1, L}^{(n)}; \mathbb{R}^n)$ of
$\mathrm{div}\,w_0(x) = f(R x)$ by $w(y) = R\,w_0(R^{-1} y)$ yields a smooth compactly supported
solver on $A_{R, L}^{(n)}$ with $\mathrm{div}\,w = f$ and exact $L^q$ scaling identities for every
dimension $n \in \mathbb{N}$ and every exponent $q \in \mathbb{R}$. -/
public theorem rescale_annularBogovskii {n : ℕ} {R L : ℝ} (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw₀_cd : ContDiff ℝ ∞ w₀) (hw₀_supp : HasCompactSupport w₀)
    (hw₀_tsupp : tsupport w₀ ⊆ TauCeti.PDE.sphericalShell n 1 L)
    (hw₀_div : ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, fderiv ℝ (fun z ↦ w₀ z i) x (EuclideanSpace.single i 1) = f (R • x)) :
    let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ R • w₀ (R⁻¹ • y)
    ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
    tsupport w ⊆ TauCeti.PDE.sphericalShell n R (L * R) ∧
    (∀ y : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single i 1) = f y) ∧
    (∀ q : ℝ,
      (∫ y in TauCeti.PDE.sphericalShell n R (L * R),
        (∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single j 1)) ^ 2) ^ (q / 2)) =
        R ^ n * ∫ x in TauCeti.PDE.sphericalShell n 1 L,
          (∑ i : Fin n, ∑ j : Fin n,
            (fderiv ℝ (fun z ↦ w₀ z i) x (EuclideanSpace.single j 1)) ^ 2) ^ (q / 2)) ∧
    (∀ q : ℝ,
      (∫ y in TauCeti.PDE.sphericalShell n R (L * R), |f y| ^ q) =
        R ^ n * ∫ x in TauCeti.PDE.sphericalShell n 1 L, |f (R • x)| ^ q) := by
  let w : E n → E n := fun y ↦ R • w₀ (R⁻¹ • y)
  have hshell_eq : shell n R (L * R) = shell n (R * 1) (R * L) := by rw [mul_one, mul_comm L R]
  let Kw : Set (E n) := (fun x : E n ↦ R • x) '' tsupport w₀
  have hKw_sub : Kw ⊆ shell n R (L * R) := by
    rw [hshell_eq, ← smul_image_sphericalShell hR]; exact image_mono hw₀_tsupp
  obtain ⟨hw_supp, hw_tsupp_K⟩ := hasCompactSupport_and_tsupport_subset w Kw
    (hw₀_supp.isCompact.image (continuous_const_smul R)) fun y hyKw ↦ by
      simp [w, image_eq_zero_of_notMem_tsupport
        (fun hmem ↦ hyKw ⟨R⁻¹ • y, hmem, smul_inv_smul₀ hR.ne' y⟩ : R⁻¹ • y ∉ tsupport w₀)]
  have hw_deriv : ∀ y : E n, ∀ i j : Fin n,
      fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single j 1) =
        fderiv ℝ (fun x ↦ w₀ x i) (R⁻¹ • y) (EuclideanSpace.single j 1) := fun y i j ↦ by
    have hwi : (fun z ↦ w z i) = fun z ↦ R * (fun x ↦ w₀ x i) (R⁻¹ • z) := by
      ext z; simp [w, PiLp.smul_apply, smul_eq_mul]
    have hdiff := ((contDiff_coord w₀ hw₀_cd i).differentiable
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)).differentiableAt (x := R⁻¹ • y)
    have hfd : HasFDerivAt (fun z ↦ R * (fun x ↦ w₀ x i) (R⁻¹ • z))
        (R • ((fderiv ℝ (fun x ↦ w₀ x i) (R⁻¹ • y)).comp
          (R⁻¹ • ContinuousLinearMap.id ℝ (E n)))) y :=
      (hdiff.hasFDerivAt.comp y
        ((ContinuousLinearMap.id ℝ (E n)).hasFDerivAt.const_smul R⁻¹)).const_mul R
    rw [hwi, hfd.fderiv]; simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, ← mul_assoc,
      mul_inv_cancel₀ hR.ne', one_mul]
  refine ⟨(contDiff_const_smul R).comp (hw₀_cd.comp (contDiff_const_smul R⁻¹)),
    hw_supp, hw_tsupp_K.trans hKw_sub, fun y ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [Finset.sum_congr rfl fun i _ ↦ hw_deriv y i i, hw₀_div (R⁻¹ • y), smul_inv_smul₀ hR.ne']
  · change ∫ y in shell n R (L * R), _ = _
    rw [hshell_eq, setIntegral_smul_shell (n := n) hR (r₁ := 1) (r₂ := L)]; congr 1
    refine setIntegral_congr_fun
      (TauCeti.PDE.isOpen_sphericalShell n 1 L).measurableSet fun x _ ↦ ?_
    change (∑ i : Fin n, ∑ j : Fin n,
      (fderiv ℝ (fun z ↦ w z i) (R • x) (EuclideanSpace.single j 1)) ^ 2) ^ (q / 2) = _
    simp_rw [hw_deriv (R • x), inv_smul_smul₀ hR.ne']
  · change ∫ y in shell n R (L * R), _ = _
    rw [hshell_eq, setIntegral_smul_shell (n := n) hR (r₁ := 1) (r₂ := L)]

/-! ### Dyadic shell partition of unity and mass-transfer radial bumps -/

private def dyadicInner (k : ℕ) : ℝ := if k = 0 then 1 else (2 : ℝ) ^ (k - 1)
private def dyadicOuter (N : ℕ) (L : ℝ) (k : ℕ) : ℝ := if k < N then (2 : ℝ) ^ (k + 1) else L
private def dyadicAspect (N : ℕ) (L : ℝ) (k : ℕ) : ℝ := dyadicOuter N L k / dyadicInner k
private abbrev dyadicShell (n N : ℕ) (L : ℝ) (k : ℕ) : Set (E n) :=
  shell n (dyadicInner k) (dyadicOuter N L k)

private lemma dyadicInner_pos (k : ℕ) : 0 < dyadicInner k := by
  dsimp only [dyadicInner]; split_ifs <;> positivity

private lemma dyadicOuter_eq_aspect_mul (N : ℕ) (L : ℝ) (k : ℕ) :
    dyadicOuter N L k = dyadicAspect N L k * dyadicInner k :=
  (div_mul_cancel₀ _ (dyadicInner_pos k).ne').symm

private lemma dyadicAspect_bounds {N : ℕ} {L : ℝ} (hN : 1 ≤ N)
    (hL_gt : (2 : ℝ) ^ N < L) (hL_le : L ≤ (2 : ℝ) ^ (N + 1)) {k : ℕ} (hk : k ≤ N) :
    2 ≤ dyadicAspect N L k ∧ dyadicAspect N L k ≤ 4 := by
  dsimp only [dyadicAspect, dyadicInner, dyadicOuter]
  by_cases hk0 : k = 0
  · subst hk0; simp only [↓reduceIte, (by omega : 0 < N), zero_add, pow_one, div_one]; norm_num
  · simp only [hk0, ↓reduceIte]
    have hpow4 : (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k - 1) := by
      rw [(by omega : k + 1 = (k - 1) + 2), pow_add]; norm_num; ring
    rcases lt_or_eq_of_le hk with hkN | rfl
    · simp only [hkN, ↓reduceIte, hpow4]
      rw [mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)]; norm_num
    · simp only [lt_irrefl, ↓reduceIte]
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
      have h2N : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        nth_rw 1 [(by omega : k = (k - 1) + 1)]; rw [pow_succ]; ring
      exact ⟨(le_div_iff₀ hden_pos).mpr (by linarith), (div_le_iff₀ hden_pos).mpr (by linarith)⟩

private lemma dyadicShell_subset_unitShell {n N : ℕ} {L : ℝ} (hL_gt : (2 : ℝ) ^ N < L) {k : ℕ} :
    dyadicShell n N L k ⊆ shell n 1 L := fun x hx ↦ by
  rw [TauCeti.PDE.mem_sphericalShell] at hx ⊢
  refine ⟨(by dsimp only [dyadicInner]; split_ifs; exacts [le_rfl, one_le_pow₀ one_le_two] :
      (1 : ℝ) ≤ dyadicInner k).trans_lt hx.1, hx.2.trans_le ?_⟩
  dsimp only [dyadicOuter]; split_ifs with hkN
  exacts [(pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hkN)).trans hL_gt.le, le_rfl]

private lemma dyadicShell_subset_closedBall {n N : ℕ} {L : ℝ} {k : ℕ} (hk : k < N) :
    dyadicShell n N L k ⊆ Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1)) := fun x hx ↦ by
  rw [TauCeti.PDE.mem_sphericalShell] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  dsimp only [dyadicOuter] at hx
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)] at hx; exact hx.2.le

private lemma integrableOn_unitShell_of_continuous {n : ℕ} {L : ℝ} {g : E n → ℝ}
    (hg : Continuous g) : IntegrableOn g (shell n 1 L) volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 L)).mono_set
    ((TauCeti.PDE.sphericalShell_subset_ball n 1 L).trans Metric.ball_subset_closedBall)

private lemma volume_real_dyadicShell_le {n N : ℕ} {L : ℝ} {k : ℕ} (hk : k < N) :
    volume.real (dyadicShell n N L k) ≤
      (2 ^ n * volume.real (Metric.closedBall (0 : E n) 1)) * (2 : ℝ) ^ ((n : ℝ) * (k : ℝ)) := by
  refine (ENNReal.toReal_mono measure_closedBall_lt_top.ne
    (measure_mono (dyadicShell_subset_closedBall hk))).trans_eq ?_
  have hcov := setIntegral_smul_En (S := Metric.closedBall (0 : E n) 1)
    measurableSet_closedBall (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1)) (fun _ ↦ (1 : ℝ))
  rw [smul_image_closedBall (by positivity)] at hcov
  rw [← Measure.real_def, show volume.real (Metric.closedBall (0 : E n) ((2 : ℝ) ^ (k + 1))) =
      ((2 : ℝ) ^ (k + 1)) ^ n * volume.real (Metric.closedBall (0 : E n) 1) by
    simpa [Measure.real_def] using hcov, pow_succ (2 : ℝ) k, mul_pow, ← pow_mul,
    ← Real.rpow_natCast, Nat.cast_mul, mul_comm (k : ℝ)]; ring

private lemma dyadicShell_overlap_card_le_three {n : ℕ} (N : ℕ) (L : ℝ) (x : E n)
    [DecidablePred fun k ↦ x ∈ dyadicShell n N L k] :
    ((Finset.range (N + 1)).filter (fun k ↦ x ∈ dyadicShell n N L k)).card ≤ 3 := by
  let S := (Finset.range (N + 1)).filter (fun k ↦ x ∈ dyadicShell n N L k)
  rcases S.eq_empty_or_nonempty with hS | hS
  · change S.card ≤ 3; rw [hS]; simp
  · let k₀ := S.min' hS
    have hk₀_in := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine (Finset.card_le_card (t := Finset.Ico k₀ (k₀ + 3)) fun m hm ↦ ?_).trans
      (by rw [Nat.card_Ico]; omega)
    have hm_le_N : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    rw [Finset.mem_Ico]; refine ⟨Finset.min'_le S m hm, ?_⟩; by_contra hge
    have hx_lt : ‖x‖ < dyadicOuter N L k₀ := (TauCeti.PDE.mem_sphericalShell.mp hk₀_in).2
    have hx_gt : dyadicInner m < ‖x‖ :=
      (TauCeti.PDE.mem_sphericalShell.mp (Finset.mem_filter.mp hm).2).1
    dsimp only [dyadicOuter] at hx_lt; dsimp only [dyadicInner] at hx_gt
    rw [ite_eq_left_iff.mpr (by omega)] at hx_lt; rw [ite_eq_right_iff.mpr (by omega)] at hx_gt
    linarith [pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two (by omega : k₀ + 1 ≤ m - 1)]

private lemma sum_setIntegral_dyadicShell_le {n N : ℕ} {L : ℝ} (hL_gt : (2 : ℝ) ^ N < L)
    {h : E n → ℝ} (hh_nonneg : ∀ x, 0 ≤ h x) (hh_int : IntegrableOn h (shell n 1 L) volume) :
    ∑ k ∈ Finset.range (N + 1), ∫ x in dyadicShell n N L k, h x ≤
      3 * ∫ x in shell n 1 L, h x := by
  classical
  have hint_k : ∀ k ∈ Finset.range (N + 1),
      IntegrableOn ((dyadicShell n N L k).indicator h) (shell n 1 L) volume := fun k _ ↦
    hh_int.indicator (TauCeti.PDE.isOpen_sphericalShell n _ _).measurableSet
  rw [Finset.sum_congr rfl fun k _ ↦ show ∫ x in dyadicShell n N L k, h x =
      ∫ x in shell n 1 L, (dyadicShell n N L k).indicator h x by
        rw [setIntegral_indicator (TauCeti.PDE.isOpen_sphericalShell n _ _).measurableSet,
          inter_eq_right.mpr (dyadicShell_subset_unitShell hL_gt)],
    ← integral_sum_nat _ hint_k, ← integral_const_mul]
  refine setIntegral_mono_on (integrable_sum_nat _ hint_k) (hh_int.const_mul 3)
    (TauCeti.PDE.isOpen_sphericalShell n 1 L).measurableSet fun x _ ↦ ?_
  simp only [Set.indicator_apply, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero,
    add_zero]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast dyadicShell_overlap_card_le_three N L x) (hh_nonneg x)

private lemma setIntegral_eq_of_tsupport_subset {n : ℕ} {U V : Set (E n)} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ⊆ V) {g : E n → ℝ} (hg : tsupport g ⊆ U) :
    ∫ x in V, g x = ∫ x in U, g x := by
  rw [← integral_indicator hV.measurableSet, ← integral_indicator hU.measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hxU : x ∈ U
  · rw [Set.indicator_of_mem (hUV hxU), Set.indicator_of_mem hxU]
  · rw [Set.indicator_of_notMem hxU]; by_cases hxV : x ∈ V
    · rw [Set.indicator_of_mem hxV, image_eq_zero_of_notMem_tsupport fun hx ↦ hxU (hg hx)]
    · rw [Set.indicator_of_notMem hxV]

private lemma contDiff_of_radial_pieces {n : ℕ} {f : E n → ℝ}
    (hfU : ContDiffOn ℝ ∞ f (Metric.ball (0 : E n) 1))
    (hfV : ContDiffOn ℝ ∞ f {x : E n | (1 / 2 : ℝ) < ‖x‖}) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (lt_or_ge ‖x‖ 1).elim
    (fun hx ↦ hfU.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hx)))
    (fun hx ↦ hfV.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
      (by change (1 / 2 : ℝ) < ‖x‖; linarith)))

private lemma contDiffOn_norm_away_zero {n : ℕ} :
    ContDiffOn ℝ ∞ (fun x : E n ↦ ‖x‖) {x : E n | (1 / 2 : ℝ) < ‖x‖} :=
  contDiffOn_id.norm ℝ fun x hx ↦ by
    simp only [id_eq]; exact norm_ne_zero_iff.mp (by change (1 / 2 : ℝ) < ‖x‖ at hx; linarith)

private def dyadicCutoff (n k : ℕ) (x : E n) : ℝ :=
  Real.smoothTransition (7 / 2 - 2 * ‖((2 : ℝ)⁻¹ ^ k) • x‖)

private lemma contDiff_dyadicCutoff0 (n : ℕ) : ContDiff ℝ ∞ (dyadicCutoff n 0) := by
  refine contDiff_of_radial_pieces ((contDiffOn_const (c := (1 : ℝ))).congr fun x hx ↦ ?_)
    ((Real.smoothTransition.contDiff.comp_contDiffOn ((contDiffOn_const (c := (7 / 2 : ℝ))).sub
        ((contDiffOn_const (c := (2 : ℝ))).mul contDiffOn_norm_away_zero))).congr
      fun x _ ↦ by dsimp only [dyadicCutoff]; simp)
  rw [Metric.mem_ball, dist_zero_right] at hx; dsimp only [dyadicCutoff]; rw [pow_zero, one_smul]
  exact Real.smoothTransition.one_of_one_le (by linarith)

private lemma contDiff_dyadicCutoff (n k : ℕ) : ContDiff ℝ ∞ (dyadicCutoff n k) := by
  convert (contDiff_dyadicCutoff0 n).comp (contDiff_const_smul ((2 : ℝ)⁻¹ ^ k)) using 1
  ext x; simp [dyadicCutoff]

private lemma dyadicCutoff_eq_one_of_norm_le {n k : ℕ} {x : E n}
    (hx : ‖x‖ ≤ (5 / 4 : ℝ) * (2 : ℝ) ^ k) : dyadicCutoff n k x = 1 := by
  dsimp only [dyadicCutoff]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hle := (mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)).trans_eq
    (by rw [mul_left_comm, ← mul_pow]; norm_num : (2 : ℝ)⁻¹ ^ k * (5 / 4 * 2 ^ k) = 5 / 4)
  exact Real.smoothTransition.one_of_one_le (by linarith)

private lemma dyadicCutoff_eq_zero_of_le_norm {n k : ℕ} {x : E n}
    (hx : (7 / 4 : ℝ) * (2 : ℝ) ^ k ≤ ‖x‖) : dyadicCutoff n k x = 0 := by
  dsimp only [dyadicCutoff]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hge := (show (7 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ k * (7 / 4 * 2 ^ k) by
    rw [mul_left_comm, ← mul_pow]; norm_num).trans_le
    (mul_le_mul_of_nonneg_left hx (by positivity))
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma dyadicCutoff_mono {n k m : ℕ} (hkm : k ≤ m) (x : E n) :
    dyadicCutoff n k x ≤ dyadicCutoff n m x := by
  refine Real.smoothTransition.monotone ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) hkm) (norm_nonneg x)]

private def dyadicPart (n N k : ℕ) (x : E n) : ℝ :=
  if k = 0 then dyadicCutoff n 0 x
  else if k < N then dyadicCutoff n k x - dyadicCutoff n (k - 1) x
  else 1 - dyadicCutoff n (N - 1) x

private lemma contDiff_dyadicPart (n N k : ℕ) : ContDiff ℝ ∞ (dyadicPart n N k) := by
  by_cases hk0 : k = 0
  · convert contDiff_dyadicCutoff n 0 using 1; ext x; simp [dyadicPart, hk0]
  · by_cases hkN : k < N
    · convert (contDiff_dyadicCutoff n k).sub (contDiff_dyadicCutoff n (k - 1)) using 1
      ext x; simp [dyadicPart, hk0, hkN]
    · convert (contDiff_const (c := (1 : ℝ))).sub (contDiff_dyadicCutoff n (N - 1)) using 1
      ext x; simp [dyadicPart, hk0, hkN]

private lemma dyadicPart_nonneg (n N k : ℕ) (x : E n) : 0 ≤ dyadicPart n N k x := by
  dsimp only [dyadicPart]; split_ifs
  exacts [Real.smoothTransition.nonneg _, sub_nonneg.mpr (dyadicCutoff_mono (Nat.sub_le k 1) x),
    sub_nonneg.mpr (Real.smoothTransition.le_one _)]

private lemma dyadicPart_le_one (n N k : ℕ) (x : E n) : dyadicPart n N k x ≤ 1 := by
  dsimp only [dyadicPart, dyadicCutoff]; split_ifs
  · exact Real.smoothTransition.le_one _
  · linarith [Real.smoothTransition.le_one (7 / 2 - 2 * ‖((2 : ℝ)⁻¹ ^ k) • x‖),
      Real.smoothTransition.nonneg (7 / 2 - 2 * ‖((2 : ℝ)⁻¹ ^ (k - 1)) • x‖)]
  · linarith [Real.smoothTransition.nonneg (7 / 2 - 2 * ‖((2 : ℝ)⁻¹ ^ (N - 1)) • x‖)]

private lemma sum_dyadicPart_eq_one {n N : ℕ} (hN : 1 ≤ N) (x : E n) :
    ∑ k ∈ Finset.range (N + 1), dyadicPart n N k x = 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp [Finset.sum_range_succ, dyadicPart]
  | succ m hm ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl fun k hk ↦
      show dyadicPart n (m + 1) k x = dyadicPart n m k x by
        have hkm : k < m := Finset.mem_range.mp hk
        dsimp only [dyadicPart]; split_ifs <;> simp_all [Nat.lt_succ_of_lt hkm]]
    rw [Finset.sum_range_succ] at ih
    have hm0 : m ≠ 0 := by omega
    simp only [dyadicPart, hm0, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, lt_self_iff_false, add_tsub_cancel_right]
      at ih ⊢; linarith

private lemma dyadicPart_mul_support_props {n N : ℕ} {L : ℝ} (hN : 1 ≤ N)
    {f : E n → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hf_tsupp : tsupport f ⊆ shell n 1 L) {k : ℕ} (hk : k ≤ N) :
    ContDiff ℝ ∞ (fun x ↦ dyadicPart n N k x * f x) ∧
    HasCompactSupport (fun x ↦ dyadicPart n N k x * f x) ∧
    tsupport (fun x ↦ dyadicPart n N k x * f x) ⊆ dyadicShell n N L k := by
  refine ⟨(contDiff_dyadicPart n N k).mul hf_cd, ?_⟩
  let K₁ : Set (E n) :=
    if k = 0 then tsupport f else tsupport f \ Metric.ball 0 ((5 / 4 : ℝ) * (2 : ℝ) ^ (k - 1))
  let K₂ : Set (E n) :=
    if k < N then Metric.closedBall 0 ((7 / 4 : ℝ) * (2 : ℝ) ^ k) else tsupport f
  have hK_comp : IsCompact (K₁ ∩ K₂) := IsCompact.inter_right
    (by dsimp only [K₁]; split_ifs
        exacts [hf_supp.isCompact, hf_supp.isCompact.diff Metric.isOpen_ball])
    (by dsimp only [K₂]; split_ifs
        exacts [(isCompact_closedBall 0 _).isClosed, isClosed_tsupport (f := f)])
  have hK_sub : K₁ ∩ K₂ ⊆ dyadicShell n N L k := fun x ⟨hx1, hx2⟩ ↦ by
    have hxf : x ∈ tsupport f := by dsimp only [K₁] at hx1; split_ifs at hx1; exacts [hx1, hx1.1]
    have hxA := TauCeti.PDE.mem_sphericalShell.mp (hf_tsupp hxf)
    rw [TauCeti.PDE.mem_sphericalShell]; refine ⟨?_, ?_⟩
    · dsimp only [dyadicInner, K₁] at hx1 ⊢; split_ifs at hx1 ⊢ with hk0
      · exact hxA.1
      · simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt] at hx1
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
        linarith [hx1.2]
    · dsimp only [dyadicOuter, K₂] at hx2 ⊢; split_ifs at hx2 ⊢ with hkN
      · simp only [Metric.mem_closedBall, dist_zero_right] at hx2
        have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        linarith
      · exact hxA.2
  obtain ⟨hs, ht⟩ := hasCompactSupport_and_tsupport_subset (fun x ↦ dyadicPart n N k x * f x)
    (K₁ ∩ K₂) hK_comp fun x hxK ↦ by
      by_cases hxf : x ∈ tsupport f
      · rcases not_and_or.mp (fun h : x ∈ K₁ ∧ x ∈ K₂ ↦ hxK h) with h1 | h2
        · have hk0 : k ≠ 0 := fun h ↦ h1 (by simp [K₁, h, hxf])
          simp only [K₁, hk0, ↓reduceIte, Set.mem_sdiff, hxf, true_and, not_not,
            Metric.mem_ball, dist_zero_right] at h1
          have hc1 := dyadicCutoff_eq_one_of_norm_le h1.le
          have hc2 : dyadicCutoff n k x = 1 := le_antisymm (Real.smoothTransition.le_one _)
            (hc1 ▸ dyadicCutoff_mono (Nat.sub_le k 1) x)
          by_cases hkN : k < N
          · simp [dyadicPart, hk0, hkN, hc1, hc2]
          · have hkN_eq : k = N := by omega
            subst hkN_eq; simp [dyadicPart, hk0, hc1]
        · have hkN : k < N := by by_contra h; exact h2 (by simp [K₂, h, hxf])
          simp only [K₂, hkN, ↓reduceIte, Metric.mem_closedBall, dist_zero_right, not_le] at h2
          have hc2 := dyadicCutoff_eq_zero_of_le_norm h2.le
          have hc1 : dyadicCutoff n (k - 1) x = 0 := le_antisymm
            ((dyadicCutoff_mono (Nat.sub_le k 1) x).trans hc2.le) (Real.smoothTransition.nonneg _)
          by_cases hk0 : k = 0
          · subst hk0; simp [dyadicPart, hc2]
          · simp [dyadicPart, hk0, hkN, hc1, hc2]
      · simp [image_eq_zero_of_notMem_tsupport hxf]
  exact ⟨hs, ht.trans hK_sub⟩

private def unnormBump0 (n : ℕ) (x : E n) : ℝ :=
  Real.smoothTransition (8 * (‖x‖ - 21 / 16)) * Real.smoothTransition (8 * (27 / 16 - ‖x‖))

private lemma contDiff_unnormBump0 (n : ℕ) : ContDiff ℝ ∞ (unnormBump0 n) := by
  refine contDiff_of_radial_pieces ((contDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_)
    ((Real.smoothTransition.contDiff.comp_contDiffOn
      (contDiffOn_const.mul (contDiffOn_norm_away_zero.sub contDiffOn_const))).mul
      (Real.smoothTransition.contDiff.comp_contDiffOn
        (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_norm_away_zero))))
  rw [Metric.mem_ball, dist_zero_right] at hx; dsimp only [unnormBump0]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private lemma unnormBump0_support_props (n : ℕ) :
    HasCompactSupport (unnormBump0 n) ∧ tsupport (unnormBump0 n) ⊆ shell n (5 / 4) (7 / 4) := by
  let K := Metric.closedBall (0 : E n) (27 / 16) \ Metric.ball (0 : E n) (21 / 16)
  have hK_sub : K ⊆ shell n (5 / 4) (7 / 4) := fun x hx ↦ by
    simp only [K, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
      not_lt] at hx
    rw [TauCeti.PDE.mem_sphericalShell]; exact ⟨by linarith, by linarith⟩
  obtain ⟨hs, ht⟩ := hasCompactSupport_and_tsupport_subset (unnormBump0 n) K
    ((isCompact_closedBall 0 _).diff Metric.isOpen_ball) fun x hxK ↦ by
      simp only [K, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
        not_lt, not_and_or, not_le] at hxK
      dsimp only [unnormBump0]; rcases hxK with hgt | hlt
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 8 * (27 / 16 - ‖x‖) ≤ 0), mul_zero]
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 8 * (‖x‖ - 21 / 16) ≤ 0), zero_mul]
  exact ⟨hs, ht.trans hK_sub⟩

private lemma pos_integral_of_const_le_on_midShell {n : ℕ} (hn : 0 < n) {g : E n → ℝ}
    (hg_int : Integrable g volume) (hg_nn : ∀ x, 0 ≤ g x) {c : ℝ} (hc : 0 < c)
    (hge : ∀ x ∈ shell n (23 / 16) (25 / 16), c ≤ g x) : 0 < ∫ x : E n, g x := by
  let U := shell n (23 / 16) (25 / 16)
  have hfin : volume U ≠ ⊤ :=
    ((measure_mono (TauCeti.PDE.sphericalShell_subset_ball n _ _)).trans_lt measure_ball_lt_top).ne
  have hvol : 0 < volume.real U := ENNReal.toReal_pos
    (TauCeti.PDE.volume_sphericalShell_pos hn (by norm_num) (by norm_num)).ne' hfin
  have hle := (setIntegral_mono_on (integrableOn_const hfin) hg_int.integrableOn
    (TauCeti.PDE.isOpen_sphericalShell n _ _).measurableSet hge).trans
    (setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nn))
  simp only [integral_const, Measure.real_def, MeasurableSet.univ, Measure.restrict_apply,
    univ_inter, smul_eq_mul] at hle
  exact (mul_pos hvol hc).trans_le hle

private lemma integral_unnormBump0_pos {n : ℕ} (hn : 0 < n) : 0 < ∫ x : E n, unnormBump0 n x :=
  pos_integral_of_const_le_on_midShell hn
    ((contDiff_unnormBump0 n).continuous.integrable_of_hasCompactSupport
      (unnormBump0_support_props n).1)
    (fun _ ↦ mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    zero_lt_one fun x hx ↦ by
      rw [TauCeti.PDE.mem_sphericalShell] at hx; dsimp only [unnormBump0]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private def dyadicBump (n k : ℕ) (x : E n) : ℝ :=
  ((2 : ℝ)⁻¹ ^ k) ^ n * ((∫ z : E n, unnormBump0 n z)⁻¹ * unnormBump0 n (((2 : ℝ)⁻¹ ^ k) • x))

private lemma contDiff_dyadicBump (n k : ℕ) : ContDiff ℝ ∞ (dyadicBump n k) :=
  contDiff_const.mul (contDiff_const.mul ((contDiff_unnormBump0 n).comp (contDiff_const_smul _)))

private lemma dyadicBump_support_shell (n k : ℕ) :
    HasCompactSupport (dyadicBump n k) ∧
    tsupport (dyadicBump n k) ⊆ shell n ((5 / 4 : ℝ) * (2 : ℝ) ^ k)
      ((7 / 4 : ℝ) * (2 : ℝ) ^ k) := by
  let K := (fun z : E n ↦ ((2 : ℝ) ^ k) • z) '' tsupport (unnormBump0 n)
  have hK_sub : K ⊆ shell n ((5 / 4 : ℝ) * (2 : ℝ) ^ k) ((7 / 4 : ℝ) * (2 : ℝ) ^ k) := by
    rw [mul_comm (5 / 4 : ℝ), mul_comm (7 / 4 : ℝ), ← smul_image_sphericalShell (by positivity)]
    exact image_mono (unnormBump0_support_props n).2
  obtain ⟨hs, ht⟩ := hasCompactSupport_and_tsupport_subset (dyadicBump n k) K
    ((unnormBump0_support_props n).1.isCompact.image (continuous_const_smul _)) fun x hxK ↦ by
      have hnot : ((2 : ℝ)⁻¹ ^ k) • x ∉ tsupport (unnormBump0 n) := fun hmem ↦
        hxK ⟨((2 : ℝ)⁻¹ ^ k) • x, hmem, by dsimp only; rw [smul_smul, ← mul_pow]; norm_num⟩
      dsimp only [dyadicBump]; rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, mul_zero]
  exact ⟨hs, ht.trans hK_sub⟩

private lemma dyadicBump_tsupport_left {n N : ℕ} {L : ℝ} {k : ℕ} (hk : k < N) :
    tsupport (dyadicBump n k) ⊆ dyadicShell n N L k :=
  (dyadicBump_support_shell n k).2.trans fun x hx ↦ by
    rw [TauCeti.PDE.mem_sphericalShell] at hx ⊢; dsimp only [dyadicInner, dyadicOuter]
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, hk, zero_add, pow_zero, pow_one, mul_one] at hx ⊢
      exact ⟨by linarith, by linarith⟩
    · simp only [hk0, ↓reduceIte, hk]
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
      have hlo : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        nth_rw 1 [(by omega : k = (k - 1) + 1)]; rw [pow_succ]; ring
      have hhi : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
      exact ⟨by linarith, by linarith⟩

private lemma dyadicBump_tsupport_right {n N : ℕ} {L : ℝ} (hL_gt : (2 : ℝ) ^ N < L)
    {k : ℕ} (hk : k < N) : tsupport (dyadicBump n k) ⊆ dyadicShell n N L (k + 1) :=
  (dyadicBump_support_shell n k).2.trans fun x hx ↦ by
    rw [TauCeti.PDE.mem_sphericalShell] at hx ⊢; dsimp only [dyadicInner, dyadicOuter]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    refine ⟨by linarith, ?_⟩
    split_ifs with hk1
    · linarith [show (2 : ℝ) ^ (k + 1 + 1) = 4 * (2 : ℝ) ^ k by rw [pow_succ, pow_succ]; ring]
    · have hkN : k + 1 = N := by omega
      subst hkN; linarith [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by rw [pow_succ]; ring]

private lemma setIntegral_dyadicBump_of_subset {n : ℕ} (hn : 0 < n) {U : Set (E n)}
    (hU : IsOpen U) {k : ℕ} (hsub : tsupport (dyadicBump n k) ⊆ U) :
    ∫ x in U, dyadicBump n k x = 1 := by
  rw [(setIntegral_eq_of_tsupport_subset hU isOpen_univ (subset_univ U) hsub).symm,
    setIntegral_univ]
  have hcov := integral_smul_full (n := n) (c := (2 : ℝ) ^ k) (by positivity) (dyadicBump n k)
  simp_rw [show ∀ x : E n, dyadicBump n k (((2 : ℝ) ^ k) • x) =
      ((2 : ℝ)⁻¹ ^ k) ^ n * ((∫ z : E n, unnormBump0 n z)⁻¹ * unnormBump0 n x) from fun x ↦ by
        dsimp only [dyadicBump]; rw [smul_smul, ← mul_pow]; norm_num, integral_const_mul] at hcov
  rw [inv_mul_cancel₀ (integral_unnormBump0_pos hn).ne', mul_one, ← pow_mul, ← pow_mul,
    ← mul_pow] at hcov; simpa using hcov

private lemma integral_dyadicBump_rpow {n : ℕ} {q : ℝ} (k : ℕ) :
    ∫ x : E n, |dyadicBump n k x| ^ q =
      (2 : ℝ) ^ (-(n : ℝ) * (k : ℝ) * (q - 1)) * ∫ x : E n, |dyadicBump n 0 x| ^ q := by
  have hcov := integral_smul_full (n := n) (c := (2 : ℝ) ^ k) (by positivity)
    (fun y ↦ |dyadicBump n k y| ^ q)
  simp_rw [show ∀ x : E n, |dyadicBump n k (((2 : ℝ) ^ k) • x)| ^ q =
      (((2 : ℝ)⁻¹ ^ k) ^ n) ^ q * |dyadicBump n 0 x| ^ q from fun x ↦ by
        have heq : dyadicBump n k (((2 : ℝ) ^ k) • x) = ((2 : ℝ)⁻¹ ^ k) ^ n * dyadicBump n 0 x := by
          dsimp only [dyadicBump]; rw [smul_smul, ← mul_pow]; norm_num
        rw [heq, abs_mul, abs_of_nonneg (by positivity),
          Real.mul_rpow (by positivity) (abs_nonneg _)], integral_const_mul] at hcov
  rw [hcov, ← mul_assoc]; congr 1
  rw [show ((2 : ℝ) ^ k) ^ n = (2 : ℝ) ^ ((n : ℝ) * (k : ℝ)) by
        rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]; ring_nf,
    show ((2 : ℝ)⁻¹ ^ k) ^ n = (2 : ℝ) ^ (-(n : ℝ) * (k : ℝ)) by
      rw [← pow_mul, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, Nat.cast_mul]
      ring_nf, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]; congr 1; ring

private lemma hasCompactSupport_dyadicBump_abs_rpow {n : ℕ} {q : ℝ} (hq0 : 0 < q) (k : ℕ) :
    HasCompactSupport (fun x : E n ↦ |dyadicBump n k x| ^ q) :=
  HasCompactSupport.of_support_subset_isCompact (dyadicBump_support_shell n k).1.isCompact
    fun x hx ↦ by_contra fun hmem ↦
      hx (by simp [image_eq_zero_of_notMem_tsupport hmem, Real.zero_rpow hq0.ne'])

private lemma integral_dyadicBump0_rpow_pos {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 1 < q) :
    0 < ∫ x : E n, |dyadicBump n 0 x| ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine pos_integral_of_const_le_on_midShell hn
    (((contDiff_dyadicBump n 0).continuous.abs.rpow_const
      (fun _ ↦ Or.inr hq0.le)).integrable_of_hasCompactSupport
      (hasCompactSupport_dyadicBump_abs_rpow hq0 0)) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_pos_of_pos (inv_pos.mpr (integral_unnormBump0_pos hn)) q) fun x hx ↦ ?_
  rw [TauCeti.PDE.mem_sphericalShell] at hx
  have hb : dyadicBump n 0 x = (∫ z : E n, unnormBump0 n z)⁻¹ := by
    dsimp only [dyadicBump, unnormBump0]
    rw [pow_zero, one_pow, one_mul, one_smul, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]
  rw [hb, abs_of_pos (inv_pos.mpr (integral_unnormBump0_pos hn))]

/-! ### Zero-mean decomposition and unit-shell large-aspect solver -/

private def partialFlux {n : ℕ} (N : ℕ) (L : ℝ) (f : E n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ∫ x in dyadicShell n N L j, dyadicPart n N j x * f x

private lemma partialFlux_top_eq_zero {n N : ℕ} {L : ℝ} (hN : 1 ≤ N)
    (hL_gt : (2 : ℝ) ^ N < L) {f : E n → ℝ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_supp : HasCompactSupport f) (hf_tsupp : tsupport f ⊆ shell n 1 L)
    (hf_mean : ∫ x in shell n 1 L, f x = 0) : partialFlux N L f N = 0 := by
  dsimp only [partialFlux]
  rw [Finset.sum_congr rfl fun j hj ↦ (setIntegral_eq_of_tsupport_subset
      (TauCeti.PDE.isOpen_sphericalShell n _ _) (TauCeti.PDE.isOpen_sphericalShell n 1 L)
      (dyadicShell_subset_unitShell hL_gt) (dyadicPart_mul_support_props hN hf_cd hf_supp hf_tsupp
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2.2).symm,
    ← integral_sum_nat _ fun j _ ↦ integrableOn_unitShell_of_continuous
      ((contDiff_dyadicPart n N j).mul hf_cd).continuous,
    setIntegral_congr_fun (TauCeti.PDE.isOpen_sphericalShell n 1 L).measurableSet
      fun x _ ↦ by rw [← Finset.sum_mul, sum_dyadicPart_eq_one hN x, one_mul], hf_mean]

private def dyadicPiece (n N : ℕ) (L : ℝ) (f : E n → ℝ) (k : ℕ) (x : E n) : ℝ :=
  dyadicPart n N k x * f x +
    (if 1 ≤ k then partialFlux N L f (k - 1) * dyadicBump n (k - 1) x else 0) -
    (if k < N then partialFlux N L f k * dyadicBump n k x else 0)

private lemma sum_dyadicPiece_eq {n N : ℕ} {L : ℝ} (hN : 1 ≤ N) {f : E n → ℝ} (x : E n) :
    ∑ k ∈ Finset.range (N + 1), dyadicPiece n N L f k x = f x := by
  let b : ℕ → ℝ := fun k ↦
    if 1 ≤ k ∧ k ≤ N then partialFlux N L f (k - 1) * dyadicBump n (k - 1) x else 0
  rw [Finset.sum_congr rfl fun k hk ↦ show dyadicPiece n N L f k x =
      dyadicPart n N k x * f x + (b k - b (k + 1)) by
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [dyadicPiece, b]; simp only [Nat.add_sub_cancel]
        split_ifs <;> first | omega | ring,
    Finset.sum_add_distrib, ← Finset.sum_mul, sum_dyadicPart_eq_one hN x, one_mul,
    Finset.sum_range_sub' b (N + 1)]; simp [b]

private lemma contDiff_dyadicPiece {n N : ℕ} {L : ℝ} {f : E n → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ ∞ (dyadicPiece n N L f k) := by
  have ht : ∀ (P : Prop) [Decidable P] (c : ℝ) (m : ℕ),
      ContDiff ℝ ∞ (fun x : E n ↦ if P then c * dyadicBump n m x else 0) := fun P _ c m ↦ by
    by_cases hP : P
    · convert (contDiff_const (c := c)).mul (contDiff_dyadicBump n m) using 1; ext x; simp [hP]
    · convert contDiff_const (c := (0 : ℝ)) using 1; ext x; simp [hP]
  exact (((contDiff_dyadicPart n N k).mul hf_cd).add (ht (1 ≤ k) _ _)).sub (ht (k < N) _ _)

private lemma dyadicPiece_props {n N : ℕ} {L : ℝ} (hn : 0 < n) (hN : 1 ≤ N)
    (hL_gt : (2 : ℝ) ^ N < L) {f : E n → ℝ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_supp : HasCompactSupport f) (hf_tsupp : tsupport f ⊆ shell n 1 L)
    (hf_mean : ∫ x in shell n 1 L, f x = 0) {k : ℕ} (hk : k ≤ N) :
    ContDiff ℝ ∞ (dyadicPiece n N L f k) ∧ HasCompactSupport (dyadicPiece n N L f k) ∧
    tsupport (dyadicPiece n N L f k) ⊆ dyadicShell n N L k ∧
    ∫ x in dyadicShell n N L k, dyadicPiece n N L f k x = 0 := by
  obtain ⟨hpf_cd, hpf_supp, hpf_tsupp⟩ :=
    dyadicPart_mul_support_props hN hf_cd hf_supp hf_tsupp hk
  let K₁ : Set (E n) := if 1 ≤ k then tsupport (dyadicBump n (k - 1)) else ∅
  let K₂ : Set (E n) := if k < N then tsupport (dyadicBump n k) else ∅
  let K : Set (E n) := tsupport (fun x ↦ dyadicPart n N k x * f x) ∪ (K₁ ∪ K₂)
  have hK_comp : IsCompact K := hpf_supp.isCompact.union (IsCompact.union
    (by dsimp only [K₁]; split_ifs
        exacts [(dyadicBump_support_shell n _).1.isCompact, isCompact_empty])
    (by dsimp only [K₂]; split_ifs
        exacts [(dyadicBump_support_shell n _).1.isCompact, isCompact_empty]))
  have hsub1 : 1 ≤ k → tsupport (dyadicBump n (k - 1)) ⊆ dyadicShell n N L k := fun hk1 ↦ by
    have hr := dyadicBump_tsupport_right (n := n) hL_gt (by omega : k - 1 < N)
    rwa [Nat.sub_add_cancel hk1] at hr
  have hK_sub : K ⊆ dyadicShell n N L k := union_subset hpf_tsupp (union_subset
    (by dsimp only [K₁]; split_ifs with hk1; exacts [hsub1 hk1, empty_subset _])
    (by dsimp only [K₂]; split_ifs with hkN; exacts [dyadicBump_tsupport_left hkN, empty_subset _]))
  obtain ⟨hsupp, htsupp_K⟩ := hasCompactSupport_and_tsupport_subset
    (dyadicPiece n N L f k) K hK_comp fun x hxK ↦ by
      have hz : ∀ (P : Prop) [Decidable P] (c : ℝ) (m : ℕ),
          (P → x ∉ tsupport (dyadicBump n m)) → (if P then c * dyadicBump n m x else 0) = 0 :=
        fun P _ c m h ↦ if hP : P then by simp [hP, image_eq_zero_of_notMem_tsupport (h hP)]
          else by simp [hP]
      dsimp only [dyadicPiece]
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxK (Or.inl h),
        hz (1 ≤ k) _ _ fun h1 h ↦ hxK (Or.inr (Or.inl (by simp [K₁, h1, h]))),
        hz (k < N) _ _ fun h2 h ↦ hxK (Or.inr (Or.inr (by simp [K₂, h2, h])))]; ring
  refine ⟨contDiff_dyadicPiece hf_cd k, hsupp, htsupp_K.trans hK_sub, ?_⟩
  let Uk := dyadicShell n N L k
  have hUk_sub := dyadicShell_subset_unitShell (n := n) hL_gt (k := k)
  have hint0 := (integrableOn_unitShell_of_continuous hpf_cd.continuous).mono_set hUk_sub
  have htp : ∀ (P : Prop) [Decidable P] (c : ℝ) (m : ℕ), (P → tsupport (dyadicBump n m) ⊆ Uk) →
      IntegrableOn (fun x ↦ if P then c * dyadicBump n m x else 0) Uk volume ∧
      ∫ x in Uk, (if P then c * dyadicBump n m x else 0) = if P then c else 0 := fun P _ c m h ↦ by
    by_cases hP : P
    · simp only [hP, ↓reduceIte]
      exact ⟨((integrableOn_unitShell_of_continuous
          (contDiff_dyadicBump n m).continuous).mono_set hUk_sub).const_mul _,
        by rw [integral_const_mul, setIntegral_dyadicBump_of_subset hn
          (TauCeti.PDE.isOpen_sphericalShell n _ _) (h hP), mul_one]⟩
    · simp [hP]
  obtain ⟨hint1, hi1⟩ := htp (1 ≤ k) (partialFlux N L f (k - 1)) (k - 1) hsub1
  obtain ⟨hint2, hi2⟩ := htp (k < N) (partialFlux N L f k) k dyadicBump_tsupport_left
  change ∫ x in Uk, ((fun x ↦ dyadicPart n N k x * f x) +
      fun x ↦ if 1 ≤ k then partialFlux N L f (k - 1) * dyadicBump n (k - 1) x else 0) x -
      (if k < N then partialFlux N L f k * dyadicBump n k x else 0) = 0
  rw [(integral_sub (hint0.add hint1) hint2).trans (congrArg (· - _) (integral_add hint0 hint1)),
    hi1, hi2]
  by_cases hk0 : k = 0
  · subst hk0; simp [partialFlux, (by omega : 0 < N)]
  · have hk1 : 1 ≤ k := by omega
    rw [show ∫ x in Uk, dyadicPart n N k x * f x = partialFlux N L f k - partialFlux N L f (k - 1)
      by dsimp only [partialFlux]
         rw [(by omega : k + 1 = (k - 1 + 1) + 1), Finset.sum_range_succ, Nat.sub_add_cancel hk1]
         ring]
    rcases lt_or_eq_of_le hk with hkN | rfl
    · simp [hk1, hkN]
    · rw [partialFlux_top_eq_zero hN hL_gt hf_cd hf_supp hf_tsupp hf_mean]; simp [hk1]

private lemma partialFlux_abs_le {n N : ℕ} {L q : ℝ} (hq : 1 < q) {f : E n → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) {k : ℕ} (hk : k < N) :
    let V0 : ℝ := 2 ^ n * volume.real (Metric.closedBall (0 : E n) 1)
    |partialFlux N L f k| ≤ V0 ^ (1 - 1 / q) *
        ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ ((n : ℝ) * (j : ℝ) * (1 - 1 / q)) *
          (∫ x in dyadicShell n N L j, |f x| ^ q) ^ (1 / q) := by
  intro V0; have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let p : ℝ := q / (q - 1)
  have hpq : Real.HolderConjugate q p := (Real.holderConjugate_comm).mpr
    (Real.holderConjugate_iff.mpr ⟨(one_lt_div hq1).mpr (sub_lt_self q zero_lt_one),
      by dsimp only [p]; field_simp [hq0.ne', hq1.ne']; ring⟩)
  have h1p : 1 / p = 1 - 1 / q := by dsimp only [p]; field_simp [hq0.ne', hq1.ne']
  dsimp only [partialFlux]; rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjN : j < N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hk
  let Uj := dyadicShell n N L j
  have : Fact (volume Uj < ⊤) :=
    ⟨(measure_mono (dyadicShell_subset_closedBall hjN)).trans_lt measure_closedBall_lt_top⟩
  have hf_mem : MemLp (fun x ↦ |f x|) (ENNReal.ofReal q) (volume.restrict Uj) :=
    ((hf_cd.continuous.memLp_of_hasCompactSupport
      (μ := volume) (p := ENNReal.ofReal q) hf_supp).restrict Uj).abs
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hf_mem (memLp_const (1 : ℝ))
  simp only [mul_one, Real.one_rpow, integral_const, Measure.real_def,
    MeasurableSet.univ, Measure.restrict_apply, univ_inter, smul_eq_mul, h1p] at hholder
  have hf_int1 := hf_mem.integrable (ENNReal.one_le_ofReal.mpr hq.le)
  have habs_int : |∫ x in Uj, dyadicPart n N j x * f x| ≤ ∫ x in Uj, |f x| :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      (setIntegral_mono_on
        ((hf_int1.bdd_mul ((contDiff_dyadicPart n N j).continuous.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (dyadicPart_nonneg n N j x)]; exact dyadicPart_le_one n N j x)
          ).congr (Filter.Eventually.of_forall fun x ↦ by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dyadicPart_nonneg n N j x)]))
        hf_int1 (TauCeti.PDE.isOpen_sphericalShell n _ _).measurableSet fun x _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dyadicPart_nonneg n N j x)]
          exact mul_le_of_le_one_left (abs_nonneg _) (dyadicPart_le_one n N j x))
  have hvol_bound : (volume.real Uj) ^ (1 - 1 / q) ≤
      V0 ^ (1 - 1 / q) * (2 : ℝ) ^ ((n : ℝ) * (j : ℝ) * (1 - 1 / q)) :=
    (Real.rpow_le_rpow ENNReal.toReal_nonneg (volume_real_dyadicShell_le hjN)
      (sub_nonneg.mpr ((div_le_one hq0).mpr hq.le))).trans_eq
      ((Real.mul_rpow (by positivity) (Real.rpow_nonneg two_pos.le _)).trans
        (congrArg _ (Real.rpow_mul two_pos.le _ _).symm))
  exact (habs_int.trans hholder).trans ((mul_le_mul_of_nonneg_left hvol_bound
    (Real.rpow_nonneg (setIntegral_nonneg (TauCeti.PDE.isOpen_sphericalShell n _ _).measurableSet
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)).trans_eq (by ring))

private def dyadicPieceConst (n : ℕ) (q : ℝ) : ℝ :=
  3 ^ (q - 1) * (3 + 6 * (∫ x : E n, |dyadicBump n 0 x| ^ q) *
    (2 ^ n * volume.real (Metric.closedBall (0 : E n) 1)) ^ (q - 1) *
    (1 - (2 : ℝ) ^ (-(n : ℝ) * (1 - 1 / q))) ^ (-q))

private lemma dyadicPieceConst_pos {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 1 < q) :
    0 < dyadicPieceConst n q := by
  have := integral_dyadicBump0_rpow_pos hn hq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hq0 : 0 < q := zero_lt_one.trans hq
  have : 0 < (1 - (2 : ℝ) ^ (-(n : ℝ) * (1 - 1 / q))) ^ (-q) := Real.rpow_pos_of_pos (by
    have : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq0).mpr hq)
    linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (by nlinarith : -(n : ℝ) * (1 - 1 / q) < 0)]) _
  have : 0 ≤ (2 ^ n * volume.real (Metric.closedBall (0 : E n) 1)) ^ (q - 1) :=
    Real.rpow_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) _
  dsimp only [dyadicPieceConst]; positivity

private lemma sum_dyadicPiece_rpow_le {n N : ℕ} {L : ℝ} (hn : 0 < n)
    (hL_gt : (2 : ℝ) ^ N < L) {q : ℝ} (hq : 1 < q) {f : E n → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    ∑ k ∈ Finset.range (N + 1), ∫ x in dyadicShell n N L k, |dyadicPiece n N L f k x| ^ q ≤
      dyadicPieceConst n q * ∫ x in shell n 1 L, |f x| ^ q := by
  dsimp only [dyadicPieceConst]
  set Hq : ℝ := (1 - (2 : ℝ) ^ (-(n : ℝ) * (1 - 1 / q))) ^ (-q)
  set M₀ : ℝ := ∫ x : E n, |dyadicBump n 0 x| ^ q
  set V0 : ℝ := 2 ^ n * volume.real (Metric.closedBall (0 : E n) 1); set Vq : ℝ := V0 ^ (q - 1)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hV0_nn : 0 ≤ V0 := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hf_int_U := integrableOn_unitShell_of_continuous (L := L)
    (hf_cd.continuous.abs.rpow_const fun _ ↦ Or.inr hq0.le)
  have hb_int_full : ∀ m : ℕ, Integrable (fun x : E n ↦ |dyadicBump n m x| ^ q) volume := fun m ↦
    ((contDiff_dyadicBump n m).continuous.abs.rpow_const
      fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport
      (hasCompactSupport_dyadicBump_abs_rpow hq0 m)
  let termFlux : ℕ → ℝ := fun k ↦
    if k < N then |partialFlux N L f k| ^ q * (2 : ℝ) ^ (-(n : ℝ) * (k : ℝ) * (q - 1)) * M₀ else 0
  have hpiece_k : ∀ k ∈ Finset.range (N + 1),
      ∫ x in dyadicShell n N L k, |dyadicPiece n N L f k x| ^ q ≤
        (3 : ℝ) ^ (q - 1) * ((∫ x in dyadicShell n N L k, |f x| ^ q) +
          (if 1 ≤ k then termFlux (k - 1) else 0) + termFlux k) := fun k hk ↦ by
    let Uk := dyadicShell n N L k
    have hUk_sub : Uk ⊆ shell n 1 L := dyadicShell_subset_unitShell hL_gt
    have hf_int_Uk := hf_int_U.mono_set hUk_sub
    have ht_props : ∀ (P : Prop) [Decidable P] (c : ℝ) (m : ℕ),
        IntegrableOn (fun x ↦ if P then |c| ^ q * |dyadicBump n m x| ^ q else 0) Uk volume ∧
        (∀ x, (if P then |c| * |dyadicBump n m x| else 0) ^ q =
          if P then |c| ^ q * |dyadicBump n m x| ^ q else 0) ∧
        (∀ x, |if P then c * dyadicBump n m x else 0| =
          if P then |c| * |dyadicBump n m x| else 0) ∧
        (∫ x in Uk, (if P then |c| ^ q * |dyadicBump n m x| ^ q else 0)) ≤
          if P then |c| ^ q * (2 : ℝ) ^ (-(n : ℝ) * (m : ℝ) * (q - 1)) * M₀ else 0 :=
      fun P _ c m ↦ by
        by_cases hP : P
        · simp only [hP, ↓reduceIte, integral_const_mul]
          refine ⟨(hb_int_full m).integrableOn.const_mul _,
            fun _ ↦ Real.mul_rpow (abs_nonneg _) (abs_nonneg _), fun _ ↦ abs_mul _ _, ?_⟩
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral (hb_int_full m)
            (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).trans_eq
            (integral_dyadicBump_rpow m)) (Real.rpow_nonneg (abs_nonneg _) q)
        · simp [hP, Real.zero_rpow hq0.ne']
    obtain ⟨ht₁_int, ht1_eq, ha1, hi1_le⟩ := ht_props (1 ≤ k) (partialFlux N L f (k - 1)) (k - 1)
    obtain ⟨ht₂_int, ht2_eq, ha2, hi2_le⟩ := ht_props (k < N) (partialFlux N L f k) k
    have hg_int : IntegrableOn (fun x ↦ |dyadicPiece n N L f k x| ^ q) Uk volume :=
      (integrableOn_unitShell_of_continuous
        ((contDiff_dyadicPiece hf_cd k).continuous.abs.rpow_const fun _ ↦ Or.inr hq0.le)).mono_set
        hUk_sub
    have hpt : ∀ x ∈ Uk, |dyadicPiece n N L f k x| ^ q ≤ (3 : ℝ) ^ (q - 1) * (|f x| ^ q +
        (if 1 ≤ k then |partialFlux N L f (k - 1)| ^ q * |dyadicBump n (k - 1) x| ^ q else 0) +
        (if k < N then |partialFlux N L f k| ^ q * |dyadicBump n k x| ^ q else 0)) := fun x _ ↦ by
      have h0 : |dyadicPart n N k x * f x| ≤ |f x| := by
        rw [abs_mul, abs_of_nonneg (dyadicPart_nonneg n N k x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (dyadicPart_le_one n N k x)
      have habs_le : |dyadicPiece n N L f k x| ≤ |f x| +
          (if 1 ≤ k then |partialFlux N L f (k - 1)| * |dyadicBump n (k - 1) x| else 0) +
          (if k < N then |partialFlux N L f k| * |dyadicBump n k x| else 0) := by
        dsimp only [dyadicPiece]
        linarith [ha1 x, ha2 x, abs_sub (dyadicPart n N k x * f x +
            if 1 ≤ k then partialFlux N L f (k - 1) * dyadicBump n (k - 1) x else 0)
          (if k < N then partialFlux N L f k * dyadicBump n k x else 0),
          abs_add_le (dyadicPart n N k x * f x)
            (if 1 ≤ k then partialFlux N L f (k - 1) * dyadicBump n (k - 1) x else 0)]
      have hconv := sum_three_rpow_le hq.le (abs_nonneg (f x))
        (b := if 1 ≤ k then |partialFlux N L f (k - 1)| * |dyadicBump n (k - 1) x| else 0)
        (c := if k < N then |partialFlux N L f k| * |dyadicBump n k x| else 0)
        (by split_ifs <;> positivity) (by split_ifs <;> positivity)
      rw [ht1_eq x, ht2_eq x] at hconv
      exact (Real.rpow_le_rpow (abs_nonneg _) habs_le hq0.le).trans hconv
    have hstep1 : ∫ x in Uk, |dyadicPiece n N L f k x| ^ q ≤ (3 : ℝ) ^ (q - 1) *
        ((∫ x in Uk, |f x| ^ q) + (∫ x in Uk, if 1 ≤ k then |partialFlux N L f (k - 1)| ^ q *
          |dyadicBump n (k - 1) x| ^ q else 0) + (∫ x in Uk, if k < N then |partialFlux N L f k| ^ q
            * |dyadicBump n k x| ^ q else 0)) := by
      refine (setIntegral_mono_on hg_int (((hf_int_Uk.add ht₁_int).add ht₂_int).const_mul _)
        (TauCeti.PDE.isOpen_sphericalShell n _ _).measurableSet hpt).trans_eq ?_
      rw [integral_const_mul]; congr 1
      exact (integral_add (hf_int_Uk.add ht₁_int) ht₂_int).trans
        (congrArg (· + _) (integral_add hf_int_Uk ht₁_int))
    refine hstep1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right ?_ _) hi2_le)
      (Real.rpow_nonneg (by norm_num) _))
    refine hi1_le.trans_eq ?_; dsimp only [termFlux]
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk1 : 1 ≤ k <;> simp [hk1, (by omega : 1 ≤ k → k - 1 < N)]
  have hprev : ∑ k ∈ Finset.range (N + 1), (if 1 ≤ k then termFlux (k - 1) else 0) ≤
      ∑ k ∈ Finset.range (N + 1), termFlux k := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.add_pos_right N zero_lt_one)]
    simp only [Nat.not_le_of_gt zero_lt_one, ↓reduceIte, zero_add]
    have hadd := Finset.sum_Ico_add (fun z ↦ if 1 ≤ z then termFlux (z - 1) else 0) 0 N 1
    simp only [zero_add] at hadd
    rw [← hadd, Nat.Ico_zero_eq_range, Finset.sum_congr rfl fun m _ ↦ by
      rw [ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel_left], Finset.sum_range_succ]
    exact le_add_of_nonneg_right (by dsimp only [termFlux]; split_ifs <;> positivity)
  let a : ℕ → ℝ := fun j ↦ (∫ x in dyadicShell n N L j, |f x| ^ q) ^ (1 / q)
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ Real.rpow_nonneg (setIntegral_nonneg
    (TauCeti.PDE.isOpen_sphericalShell n _ _).measurableSet fun _ _ ↦ by positivity) _
  have hM₀_nn : 0 ≤ M₀ := (integral_dyadicBump0_rpow_pos hn hq).le
  have hflux_hardy : ∑ k ∈ Finset.range (N + 1), termFlux k ≤
      M₀ * Vq * Hq * ∑ j ∈ Finset.range (N + 1), ∫ x in dyadicShell n N L j, |f x| ^ q := by
    have hterm_le : ∀ k ∈ Finset.range (N + 1), termFlux k ≤ M₀ * Vq *
        ((2 : ℝ) ^ (-(n : ℝ) * (k : ℝ) * (q - 1)) * (∑ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ ((n : ℝ) * (j : ℝ) * (1 - 1 / q)) * a j) ^ q) := fun k _ ↦ by
      dsimp only [termFlux]; split_ifs with hkN
      · have hpow_q := Real.rpow_le_rpow (abs_nonneg _)
          (partialFlux_abs_le (n := n) (N := N) (L := L) hq hf_cd hf_supp hkN) hq0.le
        rw [Real.mul_rpow (Real.rpow_nonneg hV0_nn _)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg two_pos.le _) (ha_nn j)),
          ← Real.rpow_mul hV0_nn, show (1 - 1 / q) * q = q - 1 by field_simp [hq0.ne']] at hpow_q
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_q (by positivity))
          hM₀_nn).trans_eq (by ring)
      · positivity
    refine (((Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (discrete_hardy_dyadic hn hq N ha_nn) (by positivity))).trans_eq ?_
    rw [Finset.sum_congr rfl fun j _ ↦ (Real.rpow_mul (setIntegral_nonneg
      (TauCeti.PDE.isOpen_sphericalShell n _ _).measurableSet fun _ _ ↦ by positivity)
      _ _).symm.trans (by rw [one_div_mul_cancel hq0.ne', Real.rpow_one])]; ring
  have hHq_nn : 0 ≤ Hq := Real.rpow_nonneg (by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq0).mpr hq)
    linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (by nlinarith : -(n : ℝ) * (1 - 1 / q) ≤ 0)]) _
  have hVq_nn : 0 ≤ Vq := Real.rpow_nonneg hV0_nn _
  have hcov3 := sum_setIntegral_dyadicShell_le hL_gt
    (fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) q) hf_int_U
  have hlin : (∑ k ∈ Finset.range (N + 1), ∫ x in dyadicShell n N L k, |f x| ^ q) +
        (∑ k ∈ Finset.range (N + 1), if 1 ≤ k then termFlux (k - 1) else 0) +
        ∑ k ∈ Finset.range (N + 1), termFlux k ≤ (1 + 2 * M₀ * Vq * Hq) *
        ∑ j ∈ Finset.range (N + 1), ∫ x in dyadicShell n N L j, |f x| ^ q := by
    linarith [hprev, hflux_hardy]
  refine ((((Finset.sum_le_sum hpiece_k).trans_eq
    (by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib])).trans
    (mul_le_mul_of_nonneg_left (hlin.trans (mul_le_mul_of_nonneg_left hcov3 (by positivity)))
      (Real.rpow_nonneg (by norm_num) _)))).trans_eq (by ring)

private def dyadicSumVec {n : ℕ} (N : ℕ) (wk : ℕ → E n → E n) (y : E n) : E n :=
  WithLp.toLp 2 fun i : Fin n ↦ ∑ k ∈ Finset.range (N + 1), wk k y i

private lemma contDiff_dyadicSumVec {n : ℕ} (N : ℕ) {wk : ℕ → E n → E n}
    (hwk_cd : ∀ k, ContDiff ℝ ∞ (wk k)) : ContDiff ℝ ∞ (dyadicSumVec N wk) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ContDiff.sum fun k _ ↦ contDiff_coord (wk k) (hwk_cd k) i)

private lemma fderiv_dyadicSumVec {n : ℕ} (N : ℕ) {wk : ℕ → E n → E n}
    (hwk_cd : ∀ k, ContDiff ℝ ∞ (wk k)) (y : E n) (i j : Fin n) :
    fderiv ℝ (fun z ↦ dyadicSumVec N wk z i) y (EuclideanSpace.single j 1) =
      ∑ k ∈ Finset.range (N + 1), fderiv ℝ (fun z ↦ wk k z i) y (EuclideanSpace.single j 1) := by
  have hfn : (fun z ↦ dyadicSumVec N wk z i) = ∑ k ∈ Finset.range (N + 1), fun z ↦ wk k z i := by
    ext z; simp [dyadicSumVec]
  rw [hfn, fderiv_sum (fun k _ ↦ ((contDiff_coord (wk k) (hwk_cd k) i).differentiable
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)).differentiableAt), sum_apply]

private lemma dyadicSumVec_props {n N : ℕ} {L : ℝ} (hN : 1 ≤ N) (hL_gt : (2 : ℝ) ^ N < L)
    {f : E n → ℝ} {wk : ℕ → E n → E n}
    (hwk_cd : ∀ k, ContDiff ℝ ∞ (wk k)) (hwk_supp : ∀ k, HasCompactSupport (wk k))
    (hwk_tsupp : ∀ k ≤ N, tsupport (wk k) ⊆ dyadicShell n N L k)
    (hwk_div : ∀ k ≤ N, ∀ y : E n,
      ∑ i : Fin n, fderiv ℝ (fun z ↦ wk k z i) y (EuclideanSpace.single i 1) =
        dyadicPiece n N L f k y) :
    ContDiff ℝ ∞ (dyadicSumVec N wk) ∧ HasCompactSupport (dyadicSumVec N wk) ∧
    tsupport (dyadicSumVec N wk) ⊆ shell n 1 L ∧
    (∀ y : E n,
      ∑ i : Fin n, fderiv ℝ (fun z ↦ dyadicSumVec N wk z i) y (EuclideanSpace.single i 1) =
        f y) := by
  let Kw : Set (E n) := ⋃ k ∈ Finset.range (N + 1), tsupport (wk k)
  obtain ⟨hw_supp, hw_tsupp_K⟩ := hasCompactSupport_and_tsupport_subset (dyadicSumVec N wk) Kw
    ((Finset.range (N + 1)).isCompact_biUnion fun k _ ↦ (hwk_supp k).isCompact) fun y hyKw ↦ by
      ext i; simp only [dyadicSumVec, WithLp.ofLp_zero, Pi.zero_apply]
      exact Finset.sum_eq_zero fun k hk_mem ↦ by
        simp [image_eq_zero_of_notMem_tsupport
          (fun hy ↦ hyKw (mem_iUnion₂.mpr ⟨k, hk_mem, hy⟩) : y ∉ tsupport (wk k))]
  refine ⟨contDiff_dyadicSumVec N hwk_cd, hw_supp, hw_tsupp_K.trans (iUnion₂_subset fun k hk ↦
    (hwk_tsupp k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
      (dyadicShell_subset_unitShell hL_gt)), fun y ↦ ?_⟩
  simp_rw [fderiv_dyadicSumVec N hwk_cd y]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun k hk ↦
    hwk_div k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) y]; exact sum_dyadicPiece_eq hN y

private lemma dyadicSumVec_grad_bound {n N : ℕ} {L q B : ℝ} (hn : 0 < n)
    (hL_gt : (2 : ℝ) ^ N < L) (hq : 1 < q) (hB : 0 < B)
    {f : E n → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    {wk : ℕ → E n → E n} (hwk_cd : ∀ k, ContDiff ℝ ∞ (wk k))
    (hwk_tsupp : ∀ k ≤ N, tsupport (wk k) ⊆ dyadicShell n N L k)
    (hwk_q : ∀ k ≤ N,
      (∫ y in dyadicShell n N L k, (gradFrobSq (wk k) y) ^ (q / 2)) ≤
        B * ∫ y in dyadicShell n N L k, |dyadicPiece n N L f k y| ^ q) :
    (∫ y in shell n 1 L, (gradFrobSq (dyadicSumVec N wk) y) ^ (q / 2)) ≤
      (3 ^ q * B * dyadicPieceConst n q) * ∫ y in shell n 1 L, |f y| ^ q := by
  have htsupp_zero : ∀ k : ℕ, ∀ {y : E n}, y ∉ tsupport (wk k) → gradFrobSq (wk k) y = 0 :=
    fun k y hy_not ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      have hev : (fun z ↦ wk k z i) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport (f := wk k)).isOpen_compl.mem_nhds hy_not] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
      simp [hev.fderiv_eq]
  have hq2 : 0 < q / 2 := half_pos (zero_lt_one.trans hq)
  have hpt : ∀ y : E n, (gradFrobSq (dyadicSumVec N wk) y) ^ (q / 2) ≤
      (3 : ℝ) ^ q * ∑ k ∈ Finset.range (N + 1), (gradFrobSq (wk k) y) ^ (q / 2) := fun y ↦ by
    classical
    let S := (Finset.range (N + 1)).filter (fun k ↦ y ∈ dyadicShell n N L k)
    have hS_card : S.card ≤ 3 := dyadicShell_overlap_card_le_three N L y
    have hgrad_S : gradFrobSq (dyadicSumVec N wk) y ≤ 3 * ∑ k ∈ S, gradFrobSq (wk k) y := by
      calc gradFrobSq (dyadicSumVec N wk) y
          ≤ ∑ i : Fin n, ∑ j : Fin n, 3 * ∑ k ∈ S,
              (fderiv ℝ (fun z ↦ wk k z i) y (EuclideanSpace.single j 1)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [fderiv_dyadicSumVec N hwk_cd y i j,
                (Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _) fun k hk_m hk_n ↦ by
                  have h0 := htsupp_zero k fun hy ↦ hk_n (Finset.mem_filter.mpr
                    ⟨hk_m, hwk_tsupp k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_m)) hy⟩)
                  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
                    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h0 i (Finset.mem_univ i)
                  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
                    (fun _ _ ↦ sq_nonneg _)).mp hi0 j (Finset.mem_univ j))).symm]
              exact sq_sum_le_three_mul_sum_sq hS_card _
        _ = 3 * ∑ k ∈ S, gradFrobSq (wk k) y := by
            simp only [← Finset.mul_sum]; congr 1
            rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]; exact Finset.sum_comm
    have h1 : (gradFrobSq (dyadicSumVec N wk) y) ^ (q / 2) ≤
        (3 : ℝ) ^ (q / 2) * (∑ k ∈ S, gradFrobSq (wk k) y) ^ (q / 2) := by
      rw [← Real.mul_rpow (by norm_num) (Finset.sum_nonneg fun _ _ ↦ gradFrobSq_nonneg _ _)]
      exact Real.rpow_le_rpow (gradFrobSq_nonneg _ y) hgrad_S hq2.le
    exact h1.trans ((mul_le_mul_of_nonneg_left
      ((sum_rpow_le_three_rpow_mul_sum_rpow hS_card hq2 fun _ _ ↦ gradFrobSq_nonneg _ _).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Real.rpow_nonneg (gradFrobSq_nonneg _ _) _)
          (Real.rpow_nonneg (by norm_num) _)))
      (Real.rpow_nonneg (by norm_num) _)).trans_eq (by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_halves]))
  have hgrad_cont : ∀ (u : E n → E n), ContDiff ℝ ∞ u →
      Continuous (fun y ↦ (gradFrobSq u y) ^ (q / 2)) := fun u hu ↦
    ((ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (((contDiff_coord u hu i).fderiv_right (le_refl _)).clm_apply contDiff_const).pow 2)
      : ContDiff ℝ ∞ (gradFrobSq u)).continuous.rpow_const (fun _ ↦ Or.inr hq2.le)
  have hwk_int : ∀ k ∈ Finset.range (N + 1),
      IntegrableOn (fun y ↦ (gradFrobSq (wk k) y) ^ (q / 2)) (shell n 1 L) volume := fun k _ ↦
    integrableOn_unitShell_of_continuous (hgrad_cont (wk k) (hwk_cd k))
  have hwk_setInt : ∀ k ∈ Finset.range (N + 1),
      ∫ y in shell n 1 L, (gradFrobSq (wk k) y) ^ (q / 2) =
        ∫ y in dyadicShell n N L k, (gradFrobSq (wk k) y) ^ (q / 2) := fun k hk_mem ↦
    setIntegral_eq_of_tsupport_subset (TauCeti.PDE.isOpen_sphericalShell n _ _)
      (TauCeti.PDE.isOpen_sphericalShell n 1 L) (dyadicShell_subset_unitShell hL_gt)
      ((closure_minimal (fun y hy ↦ by_contra fun hyk ↦ (Function.mem_support.mp hy)
        (by simp [htsupp_zero k hyk, Real.zero_rpow hq2.ne']))
        (isClosed_tsupport (f := wk k))).trans
        (hwk_tsupp k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem))))
  have h3q_nn : (0 : ℝ) ≤ (3 : ℝ) ^ q := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) q
  have hstep1 := (setIntegral_mono_on (integrableOn_unitShell_of_continuous
      (hgrad_cont _ (contDiff_dyadicSumVec N hwk_cd)))
    ((integrable_sum_nat _ hwk_int).const_mul _)
    (TauCeti.PDE.isOpen_sphericalShell n 1 L).measurableSet fun y _ ↦ hpt y).trans_eq
    (by rw [integral_const_mul, integral_sum_nat _ hwk_int, Finset.sum_congr rfl hwk_setInt])
  have hstep2 : (3 : ℝ) ^ q * ∑ k ∈ Finset.range (N + 1),
      ∫ y in dyadicShell n N L k, (gradFrobSq (wk k) y) ^ (q / 2) ≤ (3 : ℝ) ^ q * B *
        ∑ k ∈ Finset.range (N + 1), ∫ y in dyadicShell n N L k, |dyadicPiece n N L f k y| ^ q := by
    conv_rhs => rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk_m ↦
      hwk_q k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_m))) h3q_nn
  exact (hstep1.trans hstep2).trans ((mul_le_mul_of_nonneg_left
    (sum_dyadicPiece_rpow_le hn hL_gt hq hf_cd hf_supp) (mul_nonneg h3q_nn hB.le)).trans_eq
    (by ring))

private abbrev IsAdmissible {n : ℕ} (R L : ℝ) (f : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ shell n R (L * R) ∧
    ∫ x in shell n R (L * R), f x = 0

private abbrev IsLocalSolver {n : ℕ} (B₀ : ℝ → ℝ → (E n → ℝ) → E n → E n) : Prop :=
  ∀ {R' L' : ℝ}, 0 < R' → 1 < L' → L' ≤ 4 → ∀ g : E n → ℝ, IsAdmissible R' L' g →
    ContDiff ℝ ∞ (B₀ R' L' g) ∧ HasCompactSupport (B₀ R' L' g) ∧
    tsupport (B₀ R' L' g) ⊆ shell n R' (L' * R') ∧
    (∀ y : E n, ∑ i : Fin n, fderiv ℝ (fun z ↦ B₀ R' L' g z i) y (EuclideanSpace.single i 1) = g y)

private abbrev HasLocalGradBound {n : ℕ} (B₀ : ℝ → ℝ → (E n → ℝ) → E n → E n) (q C₀ : ℝ) : Prop :=
  ∀ {R' L' : ℝ}, 0 < R' → 1 < L' → L' ≤ 4 → ∀ g : E n → ℝ, IsAdmissible R' L' g →
    (∫ y in shell n R' (L' * R'), (gradFrobSq (B₀ R' L' g) y) ^ (q / 2)) ≤
      C₀ * (L' - 1) ^ (-q) * ∫ y in shell n R' (L' * R'), |g y| ^ q

private def dyadicPieceSol {n : ℕ} (B₀ : ℝ → ℝ → (E n → ℝ) → E n → E n)
    (R L : ℝ) (f : E n → ℝ) (k : ℕ) : E n → E n :=
  if k ≤ dyadicAspectNat L then
    B₀ (dyadicInner k) (dyadicAspect (dyadicAspectNat L) L k)
      (dyadicPiece n (dyadicAspectNat L) L (fun x ↦ f (R • x)) k)
  else 0

private def extendedAnnularOp {n : ℕ} (B₀ : ℝ → ℝ → (E n → ℝ) → E n → E n)
    (R L : ℝ) (f : E n → ℝ) : E n → E n :=
  if L ≤ 2 then B₀ R L f
  else fun y ↦ R • dyadicSumVec (dyadicAspectNat L) (dyadicPieceSol B₀ R L f) (R⁻¹ • y)

private lemma dyadicPiece_admissible {n : ℕ} (hn : 0 < n) {R L : ℝ} (hR : 0 < R) (hL : 2 < L)
    {f : E n → ℝ} (hf : IsAdmissible R L f) {k : ℕ} (hk : k ≤ dyadicAspectNat L) :
    2 ≤ dyadicAspect (dyadicAspectNat L) L k ∧ dyadicAspect (dyadicAspectNat L) L k ≤ 4 ∧
    dyadicShell n (dyadicAspectNat L) L k =
      shell n (dyadicInner k) (dyadicAspect (dyadicAspectNat L) L k * dyadicInner k) ∧
    IsAdmissible (dyadicInner k) (dyadicAspect (dyadicAspectNat L) L k)
      (dyadicPiece n (dyadicAspectNat L) L (fun x ↦ f (R • x)) k) := by
  obtain ⟨f₀_cd, f₀_supp, f₀_tsupp, f₀_mean⟩ := pull_annular_props hR hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
  obtain ⟨hN, hL_gt, hL_le⟩ := dyadicAspectNat_spec hL
  obtain ⟨h1, h2, h3, h4⟩ := dyadicPiece_props hn hN hL_gt f₀_cd f₀_supp f₀_tsupp f₀_mean hk
  obtain ⟨hasp_ge, hasp_le⟩ := dyadicAspect_bounds hN hL_gt hL_le hk
  have hse : dyadicShell n (dyadicAspectNat L) L k =
      shell n (dyadicInner k) (dyadicAspect (dyadicAspectNat L) L k * dyadicInner k) := by
    dsimp only [dyadicShell]; rw [dyadicOuter_eq_aspect_mul]
  rw [hse] at h3 h4; exact ⟨hasp_ge, hasp_le, hse, h1, h2, h3, h4⟩

private lemma dyadicPieceSol_props {n : ℕ} (hn : 0 < n)
    {B₀ : ℝ → ℝ → (E n → ℝ) → E n → E n} (hB₀_sol : IsLocalSolver B₀)
    {R L : ℝ} (hR : 0 < R) (hL : 2 < L) {f : E n → ℝ} (hf : IsAdmissible R L f) :
    let N := dyadicAspectNat L; let wk := dyadicPieceSol B₀ R L f
    (∀ k, ContDiff ℝ ∞ (wk k)) ∧ (∀ k, HasCompactSupport (wk k)) ∧
    (∀ k ≤ N, tsupport (wk k) ⊆ dyadicShell n N L k) ∧
    (∀ k ≤ N, ∀ y : E n, ∑ i : Fin n, fderiv ℝ (fun z ↦ wk k z i) y (EuclideanSpace.single i 1) =
        dyadicPiece n N L (fun x ↦ f (R • x)) k y) := by
  intro N wk
  have hsol : ∀ k ≤ N, let g := dyadicPiece n N L (fun x ↦ f (R • x)) k
      let u := B₀ (dyadicInner k) (dyadicAspect N L k) g
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ dyadicShell n N L k ∧
      (∀ y : E n, ∑ i : Fin n, fderiv ℝ (fun z ↦ u z i) y (EuclideanSpace.single i 1) = g y) :=
    fun k hk ↦ by
      obtain ⟨hge, hle, hse, hg⟩ := dyadicPiece_admissible hn hR hL hf hk
      have hs := hB₀_sol (dyadicInner_pos k) (by linarith) hle _ hg
      rwa [← hse] at hs
  refine ⟨fun k ↦ by dsimp only [wk, dyadicPieceSol]; split_ifs with h; exacts [(hsol k h).1,
      contDiff_const],
    fun k ↦ by dsimp only [wk, dyadicPieceSol]; split_ifs with h; exacts [(hsol k h).2.1,
      HasCompactSupport.zero],
    fun k hk ↦ by dsimp only [wk, dyadicPieceSol, N] at hk ⊢; simp only [hk, ↓reduceIte]
                  exact (hsol k hk).2.2.1,
    fun k hk y ↦ by dsimp only [wk, dyadicPieceSol, N] at hk ⊢; simp only [hk, ↓reduceIte]
                    exact (hsol k hk).2.2.2 y⟩

private lemma extendedAnnularOp_props {n : ℕ} (hn : 0 < n)
    {B₀ : ℝ → ℝ → (E n → ℝ) → E n → E n} (hB₀_sol : IsLocalSolver B₀)
    {R L : ℝ} (hR : 0 < R) (hL : 1 < L) {f : E n → ℝ} (hf : IsAdmissible R L f) :
    ContDiff ℝ ∞ (extendedAnnularOp B₀ R L f) ∧ HasCompactSupport (extendedAnnularOp B₀ R L f) ∧
    tsupport (extendedAnnularOp B₀ R L f) ⊆ shell n R (L * R) ∧
    (∀ y : E n, ∑ i : Fin n, fderiv ℝ (fun z ↦ extendedAnnularOp B₀ R L f z i) y
        (EuclideanSpace.single i 1) = f y) := by
  rcases le_or_gt L 2 with hL2 | hL2
  · dsimp only [extendedAnnularOp]; simp only [hL2, ↓reduceIte]
    exact hB₀_sol hR hL (hL2.trans (by norm_num)) f hf
  · dsimp only [extendedAnnularOp]; simp only [hL2.not_ge, ↓reduceIte]
    obtain ⟨hN, hL_gt, _⟩ := dyadicAspectNat_spec hL2
    obtain ⟨h1, h2, h3, h4⟩ := dyadicPieceSol_props hn hB₀_sol hR hL2 hf
    obtain ⟨w1, w2, w3, w4⟩ := dyadicSumVec_props hN hL_gt h1 h2 h3 h4
    obtain ⟨r1, r2, r3, r4, _, _⟩ := rescale_annularBogovskii hR f w1 w2 w3 w4
    exact ⟨r1, r2, r3, r4⟩

private lemma extendedAnnularOp_grad_le {n : ℕ} (hn : 0 < n)
    {B₀ : ℝ → ℝ → (E n → ℝ) → E n → E n} (hB₀_sol : IsLocalSolver B₀)
    {q C₀ : ℝ} (hq : 1 < q) (hC₀ : 0 < C₀) (hB₀_q : HasLocalGradBound B₀ q C₀)
    {R L : ℝ} (hR : 0 < R) (hL : 1 < L) {f : E n → ℝ} (hf : IsAdmissible R L f) :
    (∫ y in shell n R (L * R), (gradFrobSq (extendedAnnularOp B₀ R L f) y) ^ (q / 2)) ≤
      max C₀ (3 ^ q * C₀ * dyadicPieceConst n q) * (L / (L - 1)) ^ q *
        ∫ y in shell n R (L * R), |f y| ^ q := by
  let Cgt : ℝ := 3 ^ q * C₀ * dyadicPieceConst n q
  have hL1 : 0 < L - 1 := sub_pos.mpr hL; have hq0 : 0 < q := zero_lt_one.trans hq
  have hCgt_pos : 0 < Cgt := by
    have := dyadicPieceConst_pos hn hq; dsimp only [Cgt]; positivity
  have hf_int_nn : 0 ≤ ∫ y in shell n R (L * R), |f y| ^ q :=
    setIntegral_nonneg (TauCeti.PDE.isOpen_sphericalShell n _ _).measurableSet
      fun _ _ ↦ by positivity
  rcases le_or_gt L 2 with hL2 | hL2
  · dsimp only [extendedAnnularOp]; simp only [hL2, ↓reduceIte]
    have hM : C₀ * (L - 1) ^ (-q) ≤ max C₀ Cgt * (L / (L - 1)) ^ q := by
      rw [Real.rpow_neg hL1.le, ← Real.inv_rpow hL1.le, inv_eq_one_div]
      exact mul_le_mul (le_max_left C₀ Cgt) (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right hL.le hL1.le) hq0.le) (by positivity) (by positivity)
    exact (hB₀_q hR hL (hL2.trans (by norm_num)) f hf).trans
      (mul_le_mul_of_nonneg_right hM hf_int_nn)
  · dsimp only [extendedAnnularOp]; simp only [hL2.not_ge, ↓reduceIte]
    obtain ⟨f₀_cd, f₀_supp, _, _⟩ := pull_annular_props hR hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
    obtain ⟨hN, hL_gt, _⟩ := dyadicAspectNat_spec hL2
    obtain ⟨hwk_cd, hwk_supp, hwk_tsupp, hwk_div⟩ := dyadicPieceSol_props hn hB₀_sol hR hL2 hf
    obtain ⟨hw₀_cd, hw₀_supp, hw₀_tsupp, hw₀_div⟩ :=
      dyadicSumVec_props hN hL_gt hwk_cd hwk_supp hwk_tsupp hwk_div
    obtain ⟨_, _, _, _, hw_grad_scale, hf_scale⟩ :=
      rescale_annularBogovskii hR f hw₀_cd hw₀_supp hw₀_tsupp hw₀_div
    have hwk_q : ∀ k ≤ dyadicAspectNat L,
        (∫ y in dyadicShell n (dyadicAspectNat L) L k,
          (gradFrobSq (dyadicPieceSol B₀ R L f k) y) ^ (q / 2)) ≤
          C₀ * ∫ y in dyadicShell n (dyadicAspectNat L) L k,
            |dyadicPiece n (dyadicAspectNat L) L (fun x ↦ f (R • x)) k y| ^ q := fun k hk ↦ by
      obtain ⟨hge, hle, hse, hg⟩ := dyadicPiece_admissible hn hR hL2 hf hk
      have hloc := hB₀_q (dyadicInner_pos k) (by linarith) hle _ hg
      rw [← hse] at hloc; dsimp only [dyadicPieceSol]; simp only [hk, ↓reduceIte]
      exact hloc.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)) hC₀.le)
        (setIntegral_nonneg (TauCeti.PDE.isOpen_sphericalShell n _ _).measurableSet
          fun _ _ ↦ by positivity)).trans_eq (by ring))
    have hgrad₀ := dyadicSumVec_grad_bound hn hL_gt hq hC₀ f₀_cd f₀_supp hwk_cd hwk_tsupp hwk_q
    have hM : Cgt ≤ max C₀ Cgt * (L / (L - 1)) ^ q := (le_max_right C₀ Cgt).trans
      (le_mul_of_one_le_right (le_trans hCgt_pos.le (le_max_right _ _))
        (Real.one_le_rpow ((one_le_div hL1).mpr (by linarith)) hq0.le))
    exact (((hw_grad_scale q).trans_le (mul_le_mul_of_nonneg_left hgrad₀
      (pow_nonneg hR.le n))).trans_eq (by rw [hf_scale q]; ring)).trans
      (mul_le_mul_of_nonneg_right hM hf_int_nn)

/-- **Arbitrary-aspect-ratio extension of annular Bogovskii solvers in $\mathbb{R}^n$.**
For any $n \ge 2$ and $q \in (1, \infty)$, bounded-aspect-ratio ($1 < L \le 4$) smooth annular
Bogovskii solvers with $L^q$ gradient bound $C_0 (L - 1)^{-q}$ upgrade to all $R > 0$ and all
$1 < L < \infty$ with the sharp aspect-ratio bound $C (L / (L - 1))^q$. -/
public theorem exists_annularBogovskii_smooth_of_boundedAspect {n : ℕ} (hn : 2 ≤ n)
    {q C₀ : ℝ} (hq : 1 < q) (hC₀ : 0 < C₀)
    (hlocal : ∀ {R L : ℝ}, 0 < R → 1 < L → L ≤ 4 →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ TauCeti.PDE.sphericalShell n R (L * R) →
        (∫ x in TauCeti.PDE.sphericalShell n R (L * R), f x = 0) →
        ∃ w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
          tsupport w ⊆ TauCeti.PDE.sphericalShell n R (L * R) ∧
          (∀ y : EuclideanSpace ℝ (Fin n),
            ∑ i : Fin n, fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single i 1) = f y) ∧
          ((∫ y in TauCeti.PDE.sphericalShell n R (L * R), (∑ i : Fin n, ∑ j : Fin n,
              (fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single j 1)) ^ 2) ^ (q / 2)) ≤
            C₀ * (L - 1) ^ (-q) *
              ∫ y in TauCeti.PDE.sphericalShell n R (L * R), |f y| ^ q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R L : ℝ}, 0 < R → 1 < L →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ TauCeti.PDE.sphericalShell n R (L * R) →
        (∫ x in TauCeti.PDE.sphericalShell n R (L * R), f x = 0) →
        ∃ w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
          tsupport w ⊆ TauCeti.PDE.sphericalShell n R (L * R) ∧
          (∀ y : EuclideanSpace ℝ (Fin n),
            ∑ i : Fin n, fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single i 1) = f y) ∧
          ((∫ y in TauCeti.PDE.sphericalShell n R (L * R), (∑ i : Fin n, ∑ j : Fin n,
              (fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single j 1)) ^ 2) ^ (q / 2)) ≤
            C * (L / (L - 1)) ^ q *
              ∫ y in TauCeti.PDE.sphericalShell n R (L * R), |f y| ^ q) := by
  classical
  have hn0 : 0 < n := by omega
  let B₀ : ℝ → ℝ → (E n → ℝ) → E n → E n := fun R L f ↦
    if h : 0 < R ∧ 1 < L ∧ L ≤ 4 ∧ IsAdmissible R L f then
      (hlocal h.1 h.2.1 h.2.2.1 f h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2).choose
    else 0
  have hB₀ := fun {R L} (hR : 0 < R) (hL : 1 < L) (hL4 : L ≤ 4) (f : E n → ℝ)
      (hf : IsAdmissible R L f) ↦ by
    have h : 0 < R ∧ 1 < L ∧ L ≤ 4 ∧ IsAdmissible R L f := ⟨hR, hL, hL4, hf⟩
    have hspec := (hlocal hR hL hL4 f hf.1 hf.2.1 hf.2.2.1 hf.2.2.2).choose_spec
    have heq : B₀ R L f = (hlocal hR hL hL4 f hf.1 hf.2.1 hf.2.2.1 hf.2.2.2).choose := by
      dsimp only [B₀]; split_ifs; rfl
    rwa [← heq] at hspec
  have hB₀_sol : IsLocalSolver B₀ := fun hR hL hL4 f hf ↦
    let ⟨a, b, c, d, _⟩ := hB₀ hR hL hL4 f hf; ⟨a, b, c, d⟩
  refine ⟨max C₀ (3 ^ q * C₀ * dyadicPieceConst n q), lt_of_lt_of_le hC₀ (le_max_left _ _),
    fun {R L} hR hL f h1 h2 h3 h4 ↦ ?_⟩
  obtain ⟨a, b, c, d⟩ := extendedAnnularOp_props hn0 hB₀_sol hR hL ⟨h1, h2, h3, h4⟩
  exact ⟨extendedAnnularOp B₀ R L f, a, b, c, d, extendedAnnularOp_grad_le hn0 hB₀_sol hq hC₀
    (fun hR' hL' hL4' g hg ↦ (hB₀ hR' hL' hL4' g hg).2.2.2.2) hR hL ⟨h1, h2, h3, h4⟩⟩

/-- **Exponent-independent arbitrary-aspect-ratio extension of annular Bogovskii operators.**
In any dimension $n \ge 2$, an exponent-independent bounded-aspect-ratio ($1 < L \le 4$) solver
$B_0$ with $O((L - 1)^{-q})$ gradient bounds for every $q > 1$ upgrades to an exponent-independent
solver $B$ valid for all $R > 0$ and $1 < L < \infty$ with $O((L / (L - 1))^q)$ bounds. -/
public theorem exists_annularBogovskii_operator_of_boundedAspect {n : ℕ} (hn : 2 ≤ n)
    (B₀ : ℝ → ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hB₀_sol : ∀ {R L : ℝ}, 0 < R → 1 < L → L ≤ 4 →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ TauCeti.PDE.sphericalShell n R (L * R) →
        (∫ x in TauCeti.PDE.sphericalShell n R (L * R), f x = 0) →
        ContDiff ℝ ∞ (B₀ R L f) ∧ HasCompactSupport (B₀ R L f) ∧
        tsupport (B₀ R L f) ⊆ TauCeti.PDE.sphericalShell n R (L * R) ∧
        (∀ y : EuclideanSpace ℝ (Fin n),
          ∑ i : Fin n, fderiv ℝ (fun z ↦ B₀ R L f z i) y (EuclideanSpace.single i 1) = f y))
    (hB₀_est : ∀ {q : ℝ}, 1 < q → ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {R L : ℝ}, 0 < R → 1 < L → L ≤ 4 →
        ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ TauCeti.PDE.sphericalShell n R (L * R) →
          (∫ x in TauCeti.PDE.sphericalShell n R (L * R), f x = 0) →
          (∫ y in TauCeti.PDE.sphericalShell n R (L * R), (∑ i : Fin n, ∑ j : Fin n,
              (fderiv ℝ (fun z ↦ B₀ R L f z i) y (EuclideanSpace.single j 1)) ^ 2) ^ (q / 2)) ≤
            C₀ * (L - 1) ^ (-q) *
              ∫ y in TauCeti.PDE.sphericalShell n R (L * R), |f y| ^ q) :
    ∃ B : ℝ → ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) →
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ {R L : ℝ}, 0 < R → 1 < L →
        ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ TauCeti.PDE.sphericalShell n R (L * R) →
          (∫ x in TauCeti.PDE.sphericalShell n R (L * R), f x = 0) →
          ContDiff ℝ ∞ (B R L f) ∧ HasCompactSupport (B R L f) ∧
          tsupport (B R L f) ⊆ TauCeti.PDE.sphericalShell n R (L * R) ∧
          (∀ y : EuclideanSpace ℝ (Fin n),
            ∑ i : Fin n, fderiv ℝ (fun z ↦ B R L f z i) y (EuclideanSpace.single i 1) = f y)) ∧
      (∀ {q : ℝ}, 1 < q → ∃ C : ℝ, 0 < C ∧
        ∀ {R L : ℝ}, 0 < R → 1 < L →
          ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
            tsupport f ⊆ TauCeti.PDE.sphericalShell n R (L * R) →
            (∫ x in TauCeti.PDE.sphericalShell n R (L * R), f x = 0) →
            (∫ y in TauCeti.PDE.sphericalShell n R (L * R), (∑ i : Fin n, ∑ j : Fin n,
                (fderiv ℝ (fun z ↦ B R L f z i) y (EuclideanSpace.single j 1)) ^ 2) ^ (q / 2)) ≤
              C * (L / (L - 1)) ^ q *
                ∫ y in TauCeti.PDE.sphericalShell n R (L * R), |f y| ^ q) := by
  have hn0 : 0 < n := by omega
  have hsol : IsLocalSolver B₀ := fun hR hL hL4 f hf ↦ hB₀_sol hR hL hL4 f hf.1 hf.2.1 hf.2.2.1
    hf.2.2.2
  refine ⟨extendedAnnularOp B₀, fun hR hL f h1 h2 h3 h4 ↦
    extendedAnnularOp_props hn0 hsol hR hL ⟨h1, h2, h3, h4⟩, fun {q} hq ↦ ?_⟩
  obtain ⟨C₀, hC₀_pos, hB₀_q⟩ := hB₀_est hq
  exact ⟨max C₀ (3 ^ q * C₀ * dyadicPieceConst n q), lt_of_lt_of_le hC₀_pos (le_max_left _ _),
    fun hR hL f h1 h2 h3 h4 ↦ extendedAnnularOp_grad_le hn0 hsol hq hC₀_pos
      (fun hR' hL' hL4' g hg ↦ hB₀_q hR' hL' hL4' g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)
      hR hL ⟨h1, h2, h3, h4⟩⟩

/-- **Smooth compactly supported annular Bogovskii solver in $\mathbb{R}^3$ for arbitrary aspect
ratios.** For every $q \in (1, \infty)$, there exists $C > 0$ such that every zero-mean
$f \in C_c^\infty(A_{R, L})$ ($R > 0$, $1 < L < \infty$) admits $w \in C_c^\infty(A_{R, L};
\mathbb{R}^3)$ with $\mathrm{div}\,w = f$ and
$\int_{A_{R, L}} |\nabla w|^q \le C (L / (L - 1))^q \int_{A_{R, L}} |f|^q$. -/
public theorem exists_annularBogovskii_smooth {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R L : ℝ}, 0 < R → 1 < L →
      ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ TauCeti.PDE.sphericalShell 3 R (L * R) →
        (∫ x in TauCeti.PDE.sphericalShell 3 R (L * R), f x = 0) →
        ∃ w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
          ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
          tsupport w ⊆ TauCeti.PDE.sphericalShell 3 R (L * R) ∧
          (∀ y : EuclideanSpace ℝ (Fin 3),
            ∑ i : Fin 3, fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single i 1) = f y) ∧
          ((∫ y in TauCeti.PDE.sphericalShell 3 R (L * R), (∑ i : Fin 3, ∑ j : Fin 3,
              (fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single j 1)) ^ 2) ^ (q / 2)) ≤
            C * (L / (L - 1)) ^ q *
              ∫ y in TauCeti.PDE.sphericalShell 3 R (L * R), |f y| ^ q) := by
  obtain ⟨C₀, _, hC₀_pos, _, hsol⟩ :=
    _root_.AnnularBogovskii.exists_annularBogovskii_smooth_of_le (L_max := 4) (by norm_num) hq hq
  exact exists_annularBogovskii_smooth_of_boundedAspect (n := 3) (by norm_num) hq hC₀_pos
    fun {R L} hR hL hL4 f hf_cd hf_supp hf_tsupp hf_mean ↦ by
      obtain ⟨w, hw_cd, hw_supp, hw_tsupp, hw_div, hw_q, _⟩ :=
        hsol hR hL hL4 f hf_cd hf_supp hf_tsupp hf_mean
      exact ⟨w, hw_cd, hw_supp, hw_tsupp, hw_div, hw_q⟩

end PaperLib.Analysis.AnnularBogovskii
