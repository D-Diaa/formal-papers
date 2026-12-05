/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.GradedSectionAlgebra
public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.ArithmeticVolumeHomogeneity
public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.BirationalInvariance
public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.ConeVolumeContinuity
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Moriwaki's Arithmetic Volume Function on $\mathbb{R}$-Divisor Classes and Surface Witness

Constructs Moriwaki's arithmetic volume function on $\mathbb{R}$-linear combinations of Hermitian
line bundles (`HermitianBundleFamily`) from the graded adelic section-ring framework and
convex-cone continuity theory, and builds a concrete arithmetic surface witness modeling
$\mathbb{P}^1_{\mathbb{Z}} \times \mathbb{P}^1_{\mathbb{Z}}$ with exact cubic volume scaling,
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- A. Moriwaki, *Continuity of volumes on arithmetic varieties*, J. Algebraic Geom. 18 (2009),
  407–457; *Arakelov Geometry*, Transl. Math. Monogr. 244, Amer. Math. Soc., 2014.
-/

public section

open Filter Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.AlgebraicGeometry.AdelicSectionVolume

/-! ### Section 1: Moriwaki's Arithmetic Volume Function on $\mathbb{R}$-Linear Combinations -/

section BundleFamily

/-- A $k$-tuple of Hermitian line bundles of relative dimension $d$ over `A`, whose integral linear
combinations carry adelic graded section rings ordered by a real convex effective cone `cone`. -/
structure HermitianBundleFamily (A : Type*) [CommRing A] (d k : ℕ) where
  /-- Adelic graded section ring attached to each integral class $z \in \mathbb{Z}^k$. -/
  ring : (Fin k → ℤ) → AdelicGradedSectionRing A
  /-- Effective convex cone $C \subseteq \mathbb{R}^k$ ordering the family. -/
  cone : ConvexCone ℝ (Fin k → ℝ)
  /-- Finiteness of arithmetic volume for every integral class. -/
  fin_vol : ∀ z : Fin k → ℤ, ennrealArakelovVol d (ring z) ≠ ⊤
  /-- Veronese compatibility: scaling $z$ by $n > 0$ matches the $n$-th Veronese log-counts. -/
  veronese_logCount : ∀ (n : ℕ), 0 < n → ∀ (z : Fin k → ℤ) (m : ℕ),
    (ring (n • z)).smallSectionLogCount m = ((ring z).veronese n).smallSectionLogCount m
  /-- Every integral class either has vanishing volume or eventually has nonzero small sections. -/
  eventual_small_or_zero : ∀ z : Fin k → ℤ,
    ennrealArakelovVol d (ring z) = 0 ∨
      ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∃ s ∈ (ring z).smallSections r, s ≠ 0
  /-- Cone monotonicity: $z_2 - z_1 \in C$ yields a graded normed embedding
  $R(z_1) \hookrightarrow R(z_2)$. -/
  mono_embedding : ∀ {z₁ z₂ : Fin k → ℤ},
    (fun i ↦ ((z₂ i - z₁ i : ℤ) : ℝ)) ∈ cone →
      Nonempty (GradedNormedEmbedding (ring z₁) (ring z₂))

/-- Canonical positive common denominator $\prod_i \mathrm{den}(q_i)$ of $q \in \mathbb{Q}^k$. -/
def commonDenom {k : ℕ} (q : Fin k → ℚ) : ℕ := ∏ i : Fin k, (q i).den

theorem commonDenom_def {k : ℕ} (q : Fin k → ℚ) : commonDenom q = ∏ i : Fin k, (q i).den := by rfl

theorem commonDenom_pos {k : ℕ} (q : Fin k → ℚ) : 0 < commonDenom q :=
  Finset.prod_pos fun i _ ↦ (q i).pos

/-- Cleared integer vector obtained by multiplying $q \in \mathbb{Q}^k$ by `commonDenom q`. -/
def clearDenom {k : ℕ} (q : Fin k → ℚ) : Fin k → ℤ :=
  fun i ↦ (q i).num * ((commonDenom q / (q i).den : ℕ) : ℤ)

theorem clearDenom_def {k : ℕ} (q : Fin k → ℚ) :
    clearDenom q = fun i ↦ (q i).num * ((commonDenom q / (q i).den : ℕ) : ℤ) := by rfl

@[simp, grind =]
theorem clearDenom_apply {k : ℕ} (q : Fin k → ℚ) (i : Fin k) :
    clearDenom q i = (q i).num * ((commonDenom q / (q i).den : ℕ) : ℤ) := by rfl

theorem commonDenom_smul_eq_clearDenom {k : ℕ} (q : Fin k → ℚ) :
    (commonDenom q : ℚ) • q = fun i ↦ (clearDenom q i : ℚ) := by
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, clearDenom_apply, Int.cast_mul, Int.cast_natCast]
  have hdvd : (q i).den ∣ commonDenom q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hmul : (commonDenom q : ℚ) = ((q i).den : ℚ) * ((commonDenom q / (q i).den : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
  calc
    (commonDenom q : ℚ) * q i = ((q i).den : ℚ) * ((commonDenom q / (q i).den : ℕ) : ℚ) *
        (((q i).num : ℚ) / ((q i).den : ℚ)) := by rw [hmul, Rat.num_div_den]
    _ = ((q i).num : ℚ) * ((commonDenom q / (q i).den : ℕ) : ℚ) := by field_simp [hden_ne]

private lemma pow_one_add_sub_one_le_avf (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ (n + 1) - 1 ≤ ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n * u := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h2 := mul_le_mul (show 1 + u ≤ 2 by linarith) ih
      (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (by positivity)
    have h3 : u ≤ (2 : ℝ) ^ (k + 1) * u := le_mul_of_one_le_left hu0 (one_le_pow₀ (by norm_num))
    have hstep : (1 + u) ^ (k + 2) - 1 = (1 + u) * ((1 + u) ^ (k + 1) - 1) + u := by ring
    have hcast : ((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * u =
        2 * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * u) + (2 : ℝ) ^ (k + 1) * u := by
      rw [pow_succ]; push_cast; ring
    linarith

private lemma one_sub_pow_one_sub_le_avf (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - (1 - u) ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * u := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow : (1 - u) ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 := mul_le_mul (show 1 - u ≤ 1 by linarith) ih (by linarith) zero_le_one
    have hstep : 1 - (1 - u) ^ (k + 2) = (1 - u) * (1 - (1 - u) ^ (k + 1)) + u := by ring
    have hcast : ((k + 2 : ℕ) : ℝ) * u = 1 * (((k + 1 : ℕ) : ℝ) * u) + u := by push_cast; ring
    linarith

private lemma smul_mem_interior_cone {k : ℕ} {C : ConvexCone ℝ (Fin k → ℝ)}
    {x : Fin k → ℝ} (hx : x ∈ interior (C : Set (Fin k → ℝ))) {t : ℝ} (ht : 0 < t) :
    t • x ∈ interior (C : Set (Fin k → ℝ)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsub : Metric.ball (t • x) (t * r) ⊆ (C : Set (Fin k → ℝ)) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hu : t⁻¹ • y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, show t⁻¹ • y - x = t⁻¹ • (y - t • x) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      calc t⁻¹ * ‖y - t • x‖ < t⁻¹ * (t * r) := mul_lt_mul_of_pos_left hy (inv_pos.mpr ht)
        _ = r := by field_simp [ne_of_gt ht]
    have h1 := C.smul_mem ht (interior_subset (hball hu))
    rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul] at h1
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (mul_pos ht hr))

namespace HermitianBundleFamily

variable {A : Type*} [CommRing A] {d k : ℕ}

/-- Rational arithmetic volume $\widehat{\mathrm{vol}}(q) =
\widehat{\mathrm{vol}}(D q) / D^{d+1}$ for $q \in \mathbb{Q}^k$. -/
noncomputable def ratArakelovVol (F : HermitianBundleFamily A d k) (q : Fin k → ℚ) : ℝ :=
  arakelovVol d (F.ring (clearDenom q)) / ((commonDenom q : ℝ) ^ (d + 1))

theorem ratArakelovVol_def (F : HermitianBundleFamily A d k) (q : Fin k → ℚ) :
    F.ratArakelovVol q =
      arakelovVol d (F.ring (clearDenom q)) / ((commonDenom q : ℝ) ^ (d + 1)) := by rfl

/-- Well-definedness of `ratArakelovVol`: if $n > 0$ clears denominators of $q$ to $z$, then
$\widehat{\mathrm{vol}}(q) = \widehat{\mathrm{vol}}(z) / n^{d+1}$. -/
theorem ratArakelovVol_eq_of_int_mul [NoZeroDivisors A] (F : HermitianBundleFamily A d k)
    {n : ℕ} (hn : 0 < n) {q : Fin k → ℚ} {z : Fin k → ℤ}
    (h : (n : ℚ) • q = fun i ↦ (z i : ℚ)) :
    F.ratArakelovVol q = arakelovVol d (F.ring z) / ((n : ℝ) ^ (d + 1)) := by
  set D : ℕ := commonDenom q with hD_def; set w : Fin k → ℤ := clearDenom q with hw_def
  have hD_pos : 0 < D := commonDenom_pos q
  have hnw_eq : n • w = D • z := by
    ext i; have hi_q := congrFun h i; have hi_D := congrFun (commonDenom_smul_eq_clearDenom q) i
    simp only [Pi.smul_apply, smul_eq_mul] at hi_q hi_D
    have hq_eq : (((n : ℤ) * w i : ℤ) : ℚ) = (((D : ℤ) * z i : ℤ) : ℚ) := by
      push_cast; rw [← hi_D, ← hi_q]; ring
    simpa [nsmul_eq_mul] using Int.cast_injective hq_eq
  have hlog : ∀ m : ℕ, ((F.ring w).veronese n).smallSectionLogCount m =
      ((F.ring z).veronese D).smallSectionLogCount m := fun m ↦ by
    rw [← F.veronese_logCount n hn w m, hnw_eq, F.veronese_logCount D hD_pos z m]
  have hvol_eq : arakelovVol d ((F.ring w).veronese n) = arakelovVol d ((F.ring z).veronese D) := by
    simp only [arakelovVol_def, ennrealArakelovVol_def, hlog]
  rw [arakelovVol_veronese d (F.ring w) hn (F.eventual_small_or_zero w),
    arakelovVol_veronese d (F.ring z) hD_pos (F.eventual_small_or_zero z)] at hvol_eq
  rw [ratArakelovVol_def, ← hD_def, ← hw_def,
    div_eq_div_iff (ne_of_gt (pow_pos (Nat.cast_pos.mpr hD_pos) _))
      (ne_of_gt (pow_pos (Nat.cast_pos.mpr hn) _))]
  linarith

/-- Agreement of `ratArakelovVol` with `arakelovVol` on integral classes $z \in \mathbb{Z}^k$. -/
theorem ratArakelovVol_int [NoZeroDivisors A] (F : HermitianBundleFamily A d k) (z : Fin k → ℤ) :
    F.ratArakelovVol (fun i ↦ (z i : ℚ)) = arakelovVol d (F.ring z) := by
  simpa using F.ratArakelovVol_eq_of_int_mul (n := 1) Nat.zero_lt_one
    (q := fun i ↦ (z i : ℚ)) (z := z) (by simp)

/-- Automatic vanishing of the arithmetic volume at $0 \in \mathbb{Z}^k$ from Veronese scaling. -/
theorem arakelovVol_ring_zero [NoZeroDivisors A] (F : HermitianBundleFamily A d k) :
    arakelovVol d (F.ring 0) = 0 := by
  have hlog : ∀ m : ℕ, (F.ring 0).smallSectionLogCount m =
      ((F.ring 0).veronese 2).smallSectionLogCount m := fun m ↦ by
    simpa using F.veronese_logCount 2 (by omega) 0 m
  have heq : arakelovVol d (F.ring 0) = arakelovVol d ((F.ring 0).veronese 2) := by
    simp only [arakelovVol_def, ennrealArakelovVol_def, hlog]
  rw [arakelovVol_veronese d (F.ring 0) (by omega) (F.eventual_small_or_zero 0)] at heq
  norm_num at heq
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num); rw [pow_succ]; linarith
  exact (mul_eq_zero.mp (show ((2 : ℝ) ^ (d + 1) - 1) * arakelovVol d (F.ring 0) = 0 by linarith))
    |>.resolve_left (by linarith)

/-- `F.ratArakelovVol` satisfies all axioms of `IsRationalArithmeticVolume` on `F.cone`. -/
theorem isRationalArithmeticVolume [NoZeroDivisors A] (F : HermitianBundleFamily A d k) :
    IsRationalArithmeticVolume d k F.cone F.ratArakelovVol where
  nonneg q := div_nonneg (arakelovVol_nonneg d _) (pow_nonneg (Nat.cast_nonneg _) _)
  homog := by
    intro t ht q
    by_cases ht0 : t = 0
    · subst ht0
      have h0 : (0 : ℚ) • q = fun i : Fin k ↦ (((0 : Fin k → ℤ) i : ℤ) : ℚ) := by ext i; simp
      rw [h0, F.ratArakelovVol_int 0, F.arakelovVol_ring_zero]; simp
    · have hnum_pos : (0 : ℤ) < t.num := Rat.num_pos.mpr (lt_of_le_of_ne ht (Ne.symm ht0))
      set a : ℕ := t.num.toNat; set b : ℕ := t.den
      have ha_pos : 0 < a := by omega
      have hb_pos : 0 < b := t.pos
      have ht_eq : t = (a : ℚ) / (b : ℚ) := by
        rw [← Rat.num_div_den t, ← Int.toNat_of_nonneg (le_of_lt hnum_pos)]; rfl
      set D : ℕ := commonDenom q with hD_def; set w : Fin k → ℤ := clearDenom q with hw_def
      have hmul : ((b * D : ℕ) : ℚ) • (t • q) = fun i ↦ (((a • w) i : ℤ) : ℚ) := by
        ext i; have hi_D := congrFun (commonDenom_smul_eq_clearDenom q) i
        simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Int.cast_mul,
          Int.cast_natCast] at hi_D ⊢
        have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos)
        rw [ht_eq, show (b : ℚ) * (D : ℚ) * ((a : ℚ) / (b : ℚ) * q i) =
            (a : ℚ) * ((D : ℚ) * q i) by field_simp [hb_ne], hi_D]
      rw [F.ratArakelovVol_eq_of_int_mul (Nat.mul_pos hb_pos (commonDenom_pos q)) hmul]
      have hvol_a : arakelovVol d (F.ring (a • w)) =
          (a : ℝ) ^ (d + 1) * arakelovVol d (F.ring w) := by
        have heq : arakelovVol d (F.ring (a • w)) = arakelovVol d ((F.ring w).veronese a) := by
          simp only [arakelovVol_def, ennrealArakelovVol_def, F.veronese_logCount a ha_pos w]
        rw [heq, arakelovVol_veronese d (F.ring w) ha_pos (F.eventual_small_or_zero w)]
      rw [hvol_a, ratArakelovVol_def, ← hD_def, ← hw_def, ht_eq, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_natCast, Nat.cast_mul, mul_pow, div_pow]; ring
  mono := by
    intro q₁ q₂ hdiff
    set D₁ : ℕ := commonDenom q₁; set D₂ : ℕ := commonDenom q₂; set N : ℕ := D₁ * D₂
    have hN_pos : 0 < N := Nat.mul_pos (commonDenom_pos q₁) (commonDenom_pos q₂)
    let z₁ : Fin k → ℤ := fun i ↦ (D₂ : ℤ) * clearDenom q₁ i
    let z₂ : Fin k → ℤ := fun i ↦ (D₁ : ℤ) * clearDenom q₂ i
    have hclear : ∀ (c : ℕ) (q : Fin k → ℚ),
        ((c * commonDenom q : ℕ) : ℚ) • q = fun i ↦ (((c : ℤ) * clearDenom q i : ℤ) : ℚ) := by
      intro c q; ext i; have hi := congrFun (commonDenom_smul_eq_clearDenom q) i
      simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at hi ⊢
      rw [mul_assoc, hi]
    have hmul₁ : (N : ℚ) • q₁ = fun i ↦ (z₁ i : ℚ) := by
      rw [show N = D₂ * commonDenom q₁ from mul_comm D₁ D₂]; exact hclear D₂ q₁
    have hmul₂ : (N : ℚ) • q₂ = fun i ↦ (z₂ i : ℚ) := hclear D₁ q₂
    have hcone : (fun i ↦ ((z₂ i - z₁ i : ℤ) : ℝ)) ∈ F.cone := by
      have heq : (fun i ↦ ((z₂ i - z₁ i : ℤ) : ℝ)) = (N : ℝ) • ratToReal k (q₂ - q₁) := by
        ext i
        have h1 : (N : ℝ) * (q₁ i : ℝ) = (z₁ i : ℝ) := by
          exact_mod_cast (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hmul₁ i)
        have h2 : (N : ℝ) * (q₂ i : ℝ) = (z₂ i : ℝ) := by
          exact_mod_cast (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hmul₂ i)
        simp only [Pi.smul_apply, smul_eq_mul, ratToReal_apply, Pi.sub_apply, Rat.cast_sub,
          Int.cast_sub]
        rw [← h1, ← h2]; ring
      exact heq.symm ▸ F.cone.smul_mem (Nat.cast_pos.mpr hN_pos) hdiff
    obtain ⟨e⟩ := F.mono_embedding hcone
    rw [F.ratArakelovVol_eq_of_int_mul hN_pos hmul₁, F.ratArakelovVol_eq_of_int_mul hN_pos hmul₂]
    exact div_le_div_of_nonneg_right (arakelovVol_mono_of_embedding d e (F.fin_vol z₂))
      (pow_nonneg (Nat.cast_nonneg N) _)

/-- Moriwaki's continuous real arithmetic volume function on $\mathbb{R}^k$. -/
noncomputable def realArakelovVol (F : HermitianBundleFamily A d k) : (Fin k → ℝ) → ℝ :=
  realVolExtension F.ratArakelovVol

theorem realArakelovVol_def (F : HermitianBundleFamily A d k) :
    F.realArakelovVol = realVolExtension F.ratArakelovVol := by rfl

@[simp, grind =]
theorem realArakelovVol_apply (F : HermitianBundleFamily A d k) (x : Fin k → ℝ) :
    F.realArakelovVol x = realVolExtension F.ratArakelovVol x := by rfl

/-- Agreement of `F.realArakelovVol` with `F.ratArakelovVol` on rational interior points. -/
theorem realArakelovVol_rat [NoZeroDivisors A] (F : HermitianBundleFamily A d k)
    {q : Fin k → ℚ} (hq : ratToReal k q ∈ interior (F.cone : Set (Fin k → ℝ))) :
    F.realArakelovVol (ratToReal k q) = F.ratArakelovVol q :=
  realVolExtension_ratToReal F.isRationalArithmeticVolume hq

/-- Agreement of `F.realArakelovVol` with `arakelovVol d (F.ring z)` on integral interior points. -/
theorem realArakelovVol_int [NoZeroDivisors A] (F : HermitianBundleFamily A d k)
    {z : Fin k → ℤ} (hz : (fun i ↦ (z i : ℝ)) ∈ interior (F.cone : Set (Fin k → ℝ))) :
    F.realArakelovVol (fun i ↦ (z i : ℝ)) = arakelovVol d (F.ring z) := by
  have hq : ratToReal k (fun i ↦ (z i : ℚ)) = fun i ↦ (z i : ℝ) := by ext i; simp [ratToReal_apply]
  rw [← hq, F.realArakelovVol_rat (hq.symm ▸ hz), F.ratArakelovVol_int]

/-- Nonnegativity of `F.realArakelovVol` on `interior F.cone`. -/
theorem realArakelovVol_nonneg [NoZeroDivisors A] (F : HermitianBundleFamily A d k)
    {x : Fin k → ℝ} (hx : x ∈ interior (F.cone : Set (Fin k → ℝ))) : 0 ≤ F.realArakelovVol x :=
  realVolExtension_nonneg F.isRationalArithmeticVolume hx

/-- Positive $(d+1)$-homogeneity of `F.realArakelovVol` on `interior F.cone`. -/
theorem realArakelovVol_homog [NoZeroDivisors A] (F : HermitianBundleFamily A d k)
    {x : Fin k → ℝ} (hx : x ∈ interior (F.cone : Set (Fin k → ℝ))) {t : ℝ} (ht : 0 < t) :
    F.realArakelovVol (t • x) = t ^ (d + 1) * F.realArakelovVol x :=
  realVolExtension_homog F.isRationalArithmeticVolume hx ht

/-- Monotonicity of `F.realArakelovVol` with respect to `F.cone` on `interior F.cone`. -/
theorem realArakelovVol_mono [NoZeroDivisors A] (F : HermitianBundleFamily A d k)
    {x y : Fin k → ℝ} (hx : x ∈ interior (F.cone : Set (Fin k → ℝ)))
    (hy : y ∈ interior (F.cone : Set (Fin k → ℝ))) (hdiff : y - x ∈ F.cone) :
    F.realArakelovVol x ≤ F.realArakelovVol y :=
  realVolExtension_mono F.isRationalArithmeticVolume hx hy hdiff

/-- **Moriwaki Local Lipschitz Continuity Theorem** on closed balls inside `F.cone`. -/
theorem lipschitzOnWith_realArakelovVol_closedBall [NoZeroDivisors A]
    (F : HermitianBundleFamily A d k) {x₀ : Fin k → ℝ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (F.cone : Set (Fin k → ℝ))) :
    ∃ K : ℝ≥0, LipschitzOnWith K F.realArakelovVol (Metric.closedBall x₀ (r / 8)) :=
  lipschitzOnWith_realVolExtension_closedBall F.isRationalArithmeticVolume hr hball

/-- **Moriwaki Continuity Theorem**: `F.realArakelovVol` is continuous on `interior F.cone`. -/
theorem continuousOn_realArakelovVol_interior [NoZeroDivisors A]
    (F : HermitianBundleFamily A d k) :
    ContinuousOn F.realArakelovVol (interior (F.cone : Set (Fin k → ℝ))) :=
  continuousOn_realVolExtension_interior F.isRationalArithmeticVolume

/-- Uniqueness of Moriwaki's continuous extension from rational classes to `interior F.cone`. -/
theorem eq_realArakelovVol_of_continuousOn [NoZeroDivisors A] (F : HermitianBundleFamily A d k)
    {f : (Fin k → ℝ) → ℝ} (hf_cont : ContinuousOn f (interior (F.cone : Set (Fin k → ℝ))))
    (hf_eq : ∀ q : Fin k → ℚ, ratToReal k q ∈ interior (F.cone : Set (Fin k → ℝ)) →
      f (ratToReal k q) = F.ratArakelovVol q)
    {x : Fin k → ℝ} (hx : x ∈ interior (F.cone : Set (Fin k → ℝ))) : f x = F.realArakelovVol x :=
  eq_realVolExtension_of_continuousOn F.isRationalArithmeticVolume hf_cont hf_eq hx

/-- **Moriwaki Directional Perturbation Bound** for `F.realArakelovVol`: if
$x, x + t v \in \mathrm{int}(C)$, $x - \delta a \in C$ ($\delta > 0$), $a \pm v \in C$, and
$|t| \le \delta$, then
$|\widehat{\mathrm{vol}}(x + t v) - \widehat{\mathrm{vol}}(x)| \le
  \frac{(d + 1) 2^d}{\delta} \widehat{\mathrm{vol}}(x) |t|$. -/
theorem abs_realArakelovVol_add_smul_sub_le [NoZeroDivisors A] (F : HermitianBundleFamily A d k)
    {x a v : Fin k → ℝ} {δ t : ℝ}
    (hx : x ∈ interior (F.cone : Set (Fin k → ℝ))) (hdom : x - δ • a ∈ F.cone)
    (hplus : a + v ∈ F.cone) (hminus : a - v ∈ F.cone) (hδ : 0 < δ) (ht : |t| ≤ δ)
    (hxtv : x + t • v ∈ interior (F.cone : Set (Fin k → ℝ))) :
    |F.realArakelovVol (x + t • v) - F.realArakelovVol x| ≤
      ((d + 1 : ℝ) * (2 : ℝ) ^ d / δ) * F.realArakelovVol x * |t| := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  set u : ℝ := |t| / δ with hu_def
  have hu0 : 0 < u := div_pos (abs_pos.mpr ht0) hδ
  have hu1 : u ≤ 1 := (div_le_one hδ).mpr ht
  have hscale_x : u • x - |t| • a ∈ F.cone :=
    (show u • (x - δ • a) = u • x - |t| • a by
      rw [smul_sub, smul_smul, hu_def, div_mul_cancel₀ _ (ne_of_gt hδ)]) ▸ F.cone.smul_mem hu0 hdom
  have hdir : ∀ s : ℝ, |s| = |t| → |t| • a + s • v ∈ F.cone := fun s hs ↦ by
    have hs0 : 0 < |s| := hs ▸ abs_pos.mpr ht0
    rcases lt_or_gt_of_ne (abs_pos.mp hs0) with hneg | hpos
    · exact (show |s| • (a - v) = |t| • a + s • v by
        rw [smul_sub, hs, ← hs, abs_of_neg hneg, neg_smul, neg_smul, sub_neg_eq_add]) ▸
        F.cone.smul_mem hs0 hminus
    · exact (show |s| • (a + v) = |t| • a + s • v by
        rw [smul_add, hs, ← hs, abs_of_pos hpos]) ▸ F.cone.smul_mem hs0 hplus
  have hhi : F.realArakelovVol (x + t • v) ≤ (1 + u) ^ (d + 1) * F.realArakelovVol x := by
    rw [← F.realArakelovVol_homog hx (by linarith)]
    exact F.realArakelovVol_mono hxtv (smul_mem_interior_cone hx (by linarith))
      ((show (u • x - |t| • a) + (|t| • a + (-t) • v) = (1 + u) • x - (x + t • v) by
        rw [add_smul, one_smul, neg_smul]; abel) ▸ F.cone.add_mem hscale_x (hdir (-t) (abs_neg t)))
  have hlo : (1 - u) ^ (d + 1) * F.realArakelovVol x ≤ F.realArakelovVol (x + t • v) := by
    by_cases hu_eq : u = 1
    · rw [hu_eq, sub_self, zero_pow (Nat.succ_ne_zero d),
      zero_mul]; exact F.realArakelovVol_nonneg hxtv
    · have h1u : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu1 hu_eq)
      rw [← F.realArakelovVol_homog hx h1u]
      exact F.realArakelovVol_mono (smul_mem_interior_cone hx h1u) hxtv
        ((show (u • x - |t| • a) + (|t| • a + t • v) = (x + t • v) - (1 - u) • x by
          rw [sub_smul, one_smul]; abel) ▸ F.cone.add_mem hscale_x (hdir t rfl))
  have hvx0 : 0 ≤ F.realArakelovVol x := F.realArakelovVol_nonneg hx
  have hcoeff : (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * u) * F.realArakelovVol x =
      ((d + 1 : ℝ) * (2 : ℝ) ^ d / δ) * F.realArakelovVol x * |t| := by
    rw [hu_def]; push_cast; ring
  have hup := mul_le_mul_of_nonneg_right (pow_one_add_sub_one_le_avf d (le_of_lt hu0) hu1) hvx0
  have hdown := mul_le_mul_of_nonneg_right (one_sub_pow_one_sub_le_avf d (le_of_lt hu0) hu1) hvx0
  have h3 : ((d + 1 : ℕ) : ℝ) * 1 * u * F.realArakelovVol x ≤
      ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * u * F.realArakelovVol x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by norm_num)) (Nat.cast_nonneg (d + 1))) (le_of_lt hu0)) hvx0
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end HermitianBundleFamily
end BundleFamily

/-! ### Section 2: Concrete Arithmetic Surface Witness $\mathbb{P}^1_{\mathbb{Z}} \times
  \mathbb{P}^1_{\mathbb{Z}}$ -/

section ProjProductSurface

private noncomputable def bidegIdxExp (m : ℕ) (idx : Fin ((m + 1) * (m + 1))) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (finProdFinEquiv.symm idx).1.1 + Finsupp.single 1 (finProdFinEquiv.symm idx).2.1

private lemma bidegIdxExp_apply_zero (m : ℕ) (idx : Fin ((m + 1) * (m + 1))) :
    bidegIdxExp m idx 0 = (finProdFinEquiv.symm idx).1.1 := by simp [bidegIdxExp]

private lemma bidegIdxExp_apply_one (m : ℕ) (idx : Fin ((m + 1) * (m + 1))) :
    bidegIdxExp m idx 1 = (finProdFinEquiv.symm idx).2.1 := by simp [bidegIdxExp]

private lemma bidegIdxExp_injective (m : ℕ) : Function.Injective (bidegIdxExp m) := fun i j h ↦
  finProdFinEquiv.symm.injective (Prod.ext
    (Fin.ext (by simpa only [bidegIdxExp_apply_zero] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h))
    (Fin.ext (by simpa only [bidegIdxExp_apply_one] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)))

private lemma bidegIdxExp_mk (m : ℕ) {s : Fin 2 →₀ ℕ} (h0 : s 0 ≤ m) (h1 : s 1 ≤ m) :
    bidegIdxExp m (finProdFinEquiv (⟨s 0, Nat.lt_succ_of_le h0⟩, ⟨s 1, Nat.lt_succ_of_le h1⟩)) =
      s := by ext k; fin_cases k <;> simp [bidegIdxExp_apply_zero, bidegIdxExp_apply_one]

/-- Bidegree-bounded polynomials in $\mathbb{Z}[X_0, X_1]$, modeling
$H^0(\mathbb{P}^1_{\mathbb{Z}} \times \mathbb{P}^1_{\mathbb{Z}}, \mathcal{O}(m, m))$. -/
def bidegLe (m : ℕ) : Submodule ℤ (MvPolynomial (Fin 2) ℤ) where
  carrier := {p : MvPolynomial (Fin 2) ℤ | ∀ s ∈ p.support, s 0 ≤ m ∧ s 1 ≤ m}
  zero_mem' _ hs := by simp at hs
  add_mem' hp hq s hs := (Finset.mem_union.mp (MvPolynomial.support_add hs)).elim (hp s) (hq s)
  smul_mem' _ _ hp s hs := hp s (Finsupp.support_smul hs)

theorem bidegLe_def (m : ℕ) :
    (bidegLe m : Set (MvPolynomial (Fin 2) ℤ)) =
      {p : MvPolynomial (Fin 2) ℤ | ∀ s ∈ p.support, s 0 ≤ m ∧ s 1 ≤ m} := by rfl

@[grind =]
theorem mem_bidegLe_iff (m : ℕ) (p : MvPolynomial (Fin 2) ℤ) :
    p ∈ bidegLe m ↔ ∀ s ∈ p.support, s 0 ≤ m ∧ s 1 ≤ m := by rfl

theorem one_mem_bidegLe (m : ℕ) : (1 : MvPolynomial (Fin 2) ℤ) ∈ bidegLe m := fun s hs ↦ by
  have hs0 : s = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset
    (show s ∈ (MvPolynomial.monomial 0 (1 : ℤ)).support from hs))
  subst hs0; simp

theorem mul_mem_bidegLe {m n : ℕ} {p q : MvPolynomial (Fin 2) ℤ}
    (hp : p ∈ bidegLe m) (hq : q ∈ bidegLe n) : p * q ∈ bidegLe (m + n) := fun s hs ↦ by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hs)
  exact ⟨Nat.add_le_add (hp a ha).1 (hq b hb).1, Nat.add_le_add (hp a ha).2 (hq b hb).2⟩

private noncomputable def bidegLeRepr (m : ℕ) :
    bidegLe m ≃ₗ[ℤ] (Fin ((m + 1) * (m + 1)) →₀ ℤ) where
  toFun p := Finsupp.equivFunOnFinite.symm fun idx ↦ p.1.coeff (bidegIdxExp m idx)
  map_add' _ _ := by ext; simp
  map_smul' c p := by
    ext idx; change (c • p.1).coeff _ = c * p.1.coeff _; rw [MvPolynomial.coeff_smul, smul_eq_mul]
  invFun f := ⟨∑ idx, MvPolynomial.monomial (bidegIdxExp m idx) (f idx),
    Submodule.sum_mem _ fun idx _ s hs ↦ by
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs),
        bidegIdxExp_apply_zero, bidegIdxExp_apply_one]
      exact ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm idx).1.2,
        Nat.lt_succ_iff.mp (finProdFinEquiv.symm idx).2.2⟩⟩
  left_inv p := by
    apply Subtype.ext; apply MvPolynomial.ext; intro s
    change (∑ idx, MvPolynomial.monomial (bidegIdxExp m idx)
      (p.1.coeff (bidegIdxExp m idx))).coeff s = p.1.coeff s
    rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
    by_cases hs : s 0 ≤ m ∧ s 1 ≤ m
    · let idx₀ := finProdFinEquiv (⟨s 0, Nat.lt_succ_of_le hs.1⟩, ⟨s 1, Nat.lt_succ_of_le hs.2⟩)
      have hidx₀ : bidegIdxExp m idx₀ = s := bidegIdxExp_mk m hs.1 hs.2
      rw [Finset.sum_eq_single idx₀ (fun idx _ hne ↦ ite_eq_right_iff.mpr fun heq ↦
        False.elim (hne (bidegIdxExp_injective m (heq.trans hidx₀.symm))))
        (fun h ↦ absurd (Finset.mem_univ idx₀) h)]; simp [hidx₀]
    · rw [show p.1.coeff s = 0 by
        by_contra hne; exact hs (p.2 s (MvPolynomial.mem_support_iff.mpr hne))]
      refine Finset.sum_eq_zero fun idx _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hs ?_)
      rw [← heq, bidegIdxExp_apply_zero, bidegIdxExp_apply_one]
      exact ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm idx).1.2,
        Nat.lt_succ_iff.mp (finProdFinEquiv.symm idx).2.2⟩
  right_inv f := by
    ext idx
    change (∑ jdx, MvPolynomial.monomial (bidegIdxExp m jdx) (f jdx)).coeff
      (bidegIdxExp m idx) = f idx
    rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single idx (fun jdx _ hne ↦ ite_eq_right_iff.mpr fun heq ↦
      False.elim (hne (bidegIdxExp_injective m heq))) (fun h ↦ absurd (Finset.mem_univ idx) h)]
    simp

/-- Canonical monomial $\mathbb{Z}$-basis of `bidegLe m` of rank $(m + 1)^2$. -/
noncomputable def bidegLeBasis (m : ℕ) : Module.Basis (Fin ((m + 1) * (m + 1))) ℤ (bidegLe m) :=
  Module.Basis.ofRepr (bidegLeRepr m)

@[simp]
theorem bidegLeBasis_repr_apply (m : ℕ) (p : bidegLe m) (idx : Fin ((m + 1) * (m + 1))) :
    (bidegLeBasis m).repr p idx =
      p.1.coeff (Finsupp.single 0 (finProdFinEquiv.symm idx).1.1 +
        Finsupp.single 1 (finProdFinEquiv.symm idx).2.1) := by rfl

theorem bidegLeBasis_apply (m : ℕ) (idx : Fin ((m + 1) * (m + 1))) :
    ((bidegLeBasis m idx : bidegLe m) : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.X 0 ^ (finProdFinEquiv.symm idx).1.1 *
        MvPolynomial.X 1 ^ (finProdFinEquiv.symm idx).2.1 := by
  change ∑ jdx, MvPolynomial.monomial (bidegIdxExp m jdx) (Finsupp.single idx (1 : ℤ) jdx) = _
  rw [Finset.sum_eq_single idx (fun jdx _ hne ↦ by rw [Finsupp.single_eq_of_ne hne, map_zero])
    (fun h ↦ absurd (Finset.mem_univ idx) h), Finsupp.single_eq_same,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]; rfl

/-- Submultiplicative $\ell^1$ coefficient norm on $\mathbb{Z}[X_0, X_1]$. -/
noncomputable def mvL1Norm (p : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ s ∈ p.support, |(p.coeff s : ℝ)|

theorem mvL1Norm_def (p : MvPolynomial (Fin 2) ℤ) :
    mvL1Norm p = ∑ s ∈ p.support, |(p.coeff s : ℝ)| := by rfl

@[simp]
theorem mvL1Norm_nonneg (p : MvPolynomial (Fin 2) ℤ) : 0 ≤ mvL1Norm p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem mvL1Norm_zero : mvL1Norm 0 = 0 := by simp [mvL1Norm_def]

theorem mvL1Norm_monomial (s : Fin 2 →₀ ℕ) (c : ℤ) :
    mvL1Norm (MvPolynomial.monomial s c) = |(c : ℝ)| := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [mvL1Norm_def, MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
      Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

@[simp]
theorem mvL1Norm_one : mvL1Norm 1 = 1 := by
  rw [show (1 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial 0 1 from rfl, mvL1Norm_monomial]
  simp

theorem mvL1Norm_zsmul (k : ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    mvL1Norm (k • p) = |(k : ℝ)| * mvL1Norm p := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hsupp : (k • p).support = p.support := by
      ext s; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul,
        mul_ne_zero_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hk, h⟩⟩
    rw [mvL1Norm_def, mvL1Norm_def, hsupp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.cast_mul, abs_mul]

theorem mvL1Norm_add_le (p q : MvPolynomial (Fin 2) ℤ) :
    mvL1Norm (p + q) ≤ mvL1Norm p + mvL1Norm q := by
  classical
  let S : Finset (Fin 2 →₀ ℕ) := p.support ∪ q.support
  have hsum : ∀ (f : MvPolynomial (Fin 2) ℤ), f.support ⊆ S →
      mvL1Norm f = ∑ s ∈ S, |(f.coeff s : ℝ)| := fun f hsub ↦ by
    rw [mvL1Norm_def]
    exact Finset.sum_subset hsub fun s _ hs ↦ by
      rw [show f.coeff s = 0 by rwa [MvPolynomial.mem_support_iff, not_not] at hs, Int.cast_zero,
        abs_zero]
  rw [hsum (p + q) MvPolynomial.support_add, hsum p Finset.subset_union_left,
    hsum q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ ↦ by
    rw [show (p + q).coeff s = p.coeff s + q.coeff s by simp, Int.cast_add]; exact abs_add_le _ _

private lemma mvL1Norm_sum_le {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    mvL1Norm (∑ x ∈ t, f x) ≤ ∑ x ∈ t, mvL1Norm (f x) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha,
      Finset.sum_insert ha]; exact le_trans (mvL1Norm_add_le _ _) (by linarith)

theorem mvL1Norm_mul_le (p q : MvPolynomial (Fin 2) ℤ) :
    mvL1Norm (p * q) ≤ mvL1Norm p * mvL1Norm q := by
  have hmul_eq : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ MvPolynomial.monomial_mul_monomial
  calc
    mvL1Norm (p * q) ≤ ∑ a ∈ p.support, mvL1Norm (∑ b ∈ q.support,
            MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b)) := hmul_eq ▸ mvL1Norm_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
            mvL1Norm (MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b)) :=
          Finset.sum_le_sum fun a _ ↦ mvL1Norm_sum_le _ _
    _ = ∑ a ∈ p.support, ∑ b ∈ q.support, |(p.coeff a : ℝ)| * |(q.coeff b : ℝ)| :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            rw [mvL1Norm_monomial, Int.cast_mul, abs_mul]
    _ = mvL1Norm p * mvL1Norm q := by rw [mvL1Norm_def, mvL1Norm_def, Finset.sum_mul_sum]

private lemma mvL1Norm_eq_sum_basisCoordReal (m : ℕ) (p : bidegLe m) :
    mvL1Norm p.1 = ∑ idx : Fin ((m + 1) * (m + 1)), |basisCoordReal (bidegLeBasis m) p idx| := by
  classical
  have hsub : p.1.support ⊆ Finset.univ.image (bidegIdxExp m) := fun s hs ↦ by
    obtain ⟨h0, h1⟩ := p.2 s hs
    exact Finset.mem_image.mpr
      ⟨finProdFinEquiv (⟨s 0, Nat.lt_succ_of_le h0⟩, ⟨s 1, Nat.lt_succ_of_le h1⟩),
        Finset.mem_univ _, bidegIdxExp_mk m h0 h1⟩
  rw [mvL1Norm_def, Finset.sum_subset hsub fun s _ hs ↦ by
    rw [show p.1.coeff s = 0 by rwa [MvPolynomial.mem_support_iff, not_not] at hs, Int.cast_zero,
      abs_zero], Finset.sum_image (fun i _ j _ h ↦ bidegIdxExp_injective m h)]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [basisCoordReal_apply, bidegLeBasis_repr_apply]; rfl

private lemma hermitianNormOfGram_one_eq (m : ℕ) (p : bidegLe m) :
    hermitianNormOfGram (bidegLeBasis m) 1 p =
      Real.sqrt (∑ idx : Fin ((m + 1) * (m + 1)), (basisCoordReal (bidegLeBasis m) p idx) ^ 2) := by
  rw [hermitianNormOfGram_def, Matrix.one_mulVec]; congr 1; simp [dotProduct, sq]

private lemma hermitianNorm_le_mvL1Norm (m : ℕ) (p : bidegLe m) :
    hermitianNormOfGram (bidegLeBasis m) 1 p ≤ mvL1Norm p.1 := by
  rw [hermitianNormOfGram_one_eq, mvL1Norm_eq_sum_basisCoordReal]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  let f : Fin ((m + 1) * (m + 1)) → ℝ := fun idx ↦ |basisCoordReal (bidegLeBasis m) p idx|
  calc
    ∑ idx : Fin ((m + 1) * (m + 1)), (basisCoordReal (bidegLeBasis m) p idx) ^ 2
        = ∑ idx, f idx * f idx := Finset.sum_congr rfl fun idx _ ↦ by simp only [f, ← sq, sq_abs]
    _ ≤ ∑ idx, f idx * ∑ jdx, f jdx := Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := f) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ idx))
          (abs_nonneg _)
    _ = (∑ idx, f idx) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma mvL1Norm_le_mul_hermitianNorm (m : ℕ) (p : bidegLe m) :
    mvL1Norm p.1 ≤ (m + 1 : ℝ) * hermitianNormOfGram (bidegLeBasis m) 1 p := by
  rw [hermitianNormOfGram_one_eq, mvL1Norm_eq_sum_basisCoordReal]
  let f : Fin ((m + 1) * (m + 1)) → ℝ := fun idx ↦ |basisCoordReal (bidegLeBasis m) p idx|
  set s2 : ℝ := ∑ idx : Fin ((m + 1) * (m + 1)), (basisCoordReal (bidegLeBasis m) p idx) ^ 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin ((m + 1) * (m + 1))))
    (fun _ ↦ (1 : ℝ)) f
  have hcard : ∑ _idx : Fin ((m + 1) * (m + 1)), (1 : ℝ) ^ 2 = (m + 1 : ℝ) ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, sq]
  have hsq : ∑ idx, f idx ^ 2 = s2 := Finset.sum_congr rfl fun idx _ ↦ sq_abs _
  simp only [one_mul] at hcs
  rw [hcard, hsq, ← show ((m + 1 : ℝ) * Real.sqrt s2) ^ 2 = (m + 1 : ℝ) ^ 2 * s2 by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]] at hcs
  have : 0 ≤ ∑ idx, f idx := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ m + 1 by positivity) (Real.sqrt_nonneg s2)]

/-- Concrete adelic graded section ring modeling $\mathcal{O}(1, 1)$ with the $\ell^1$ norm
and identity Gram matrix on $\mathbb{P}^1_{\mathbb{Z}} \times \mathbb{P}^1_{\mathbb{Z}}$. -/
noncomputable def projProductWeilRing : AdelicGradedSectionRing (MvPolynomial (Fin 2) ℤ) where
  sections := bidegLe
  one_mem := one_mem_bidegLe 0
  mul_mem := fun hs ht ↦ mul_mem_bidegLe hs ht
  rank m := (m + 1) * (m + 1)
  basis := bidegLeBasis
  supNorm _ := mvL1Norm
  supNorm_nonneg _ := mvL1Norm_nonneg
  supNorm_zero _ := mvL1Norm_zero
  supNorm_zsmul _ k _ _ := mvL1Norm_zsmul k _
  supNorm_add_le _ _ _ _ _ := mvL1Norm_add_le _ _
  supNorm_mul_le _ _ := mvL1Norm_mul_le _ _
  supNorm_one_le := le_of_eq mvL1Norm_one
  gram _ := 1
  gram_posDef _ := by have : StarOrderedRing ℝ := RCLike.toStarOrderedRing; exact Matrix.PosDef.one
  distortion m := (m + 1 : ℝ)
  one_le_distortion m := by linarith [Nat.cast_nonneg (α := ℝ) m]
  hermitianNorm_le_distortion_mul_supNorm m s hs :=
    le_trans (hermitianNorm_le_mvL1Norm m ⟨s, hs⟩)
      (le_mul_of_one_le_left (mvL1Norm_nonneg s) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  supNorm_le_distortion_mul_hermitianNorm m s hs := mvL1Norm_le_mul_hermitianNorm m ⟨s, hs⟩

@[simp, grind =]
theorem projProductWeilRing_sections (m : ℕ) : projProductWeilRing.sections m = bidegLe m := by rfl

@[simp, grind =]
theorem projProductWeilRing_rank (m : ℕ) : projProductWeilRing.rank m = (m + 1) * (m + 1) := by rfl

@[simp, grind =]
theorem projProductWeilRing_supNorm (m : ℕ) (p : MvPolynomial (Fin 2) ℤ) :
    projProductWeilRing.supNorm m p = mvL1Norm p := by rfl

@[simp, grind =]
theorem projProductWeilRing_gram (m : ℕ) : projProductWeilRing.gram m = 1 := by rfl

@[simp, grind =]
theorem projProductWeilRing_distortion (m : ℕ) :
    projProductWeilRing.distortion m = (m + 1 : ℝ) := by rfl

@[simp]
theorem projProductWeilRing_arakelovEulerChar (m : ℕ) :
    projProductWeilRing.arakelovEulerChar m = 0 := by
  rw [AdelicGradedSectionRing.arakelovEulerChar_def, projProductWeilRing_gram, Matrix.det_one,
    Real.log_one, mul_zero]

private lemma tendsto_nat_log_div_self_avf :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
  (show Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) by
    simpa [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop

/-- `projProductWeilRing` satisfies `HasControlledDistortion` in relative dimension $d = 2$. -/
theorem hasControlledDistortion_projProductWeilRing :
    HasControlledDistortion 2 projProductWeilRing := by
  rw [hasControlledDistortion_def]
  refine ⟨⟨4, fun m hm ↦ by
    simp only [projProductWeilRing_rank, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (((tendsto_const_nhds (x := Real.log 4)).div_atTop
        tendsto_natCast_atTop_atTop).add tendsto_nat_log_div_self_avf).const_mul 4)
      (eventually_atTop.mpr ⟨1, fun m _ ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)⟩
  · simp only [projProductWeilRing_rank, projProductWeilRing_distortion]
    have hge : (1 : ℝ) ≤ (Nat.ceil (2 * ((m : ℝ) + 1)) : ℝ) :=
      le_trans (by linarith [Nat.cast_nonneg (α := ℝ) m]) (Nat.le_ceil _)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hge)) (by positivity)
  · simp only [projProductWeilRing_rank, projProductWeilRing_distortion]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hceil_eq : Nat.ceil (2 * ((m : ℝ) + 1)) = 2 * (m + 1) := by
      rw [show (2 * ((m : ℝ) + 1)) = ((2 * (m + 1) : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
    have hge : (1 : ℝ) ≤ (Nat.ceil (2 * ((m : ℝ) + 1)) : ℝ) := by
      rw [hceil_eq]; exact_mod_cast (show 1 ≤ 2 * (m + 1) by omega)
    have hlog_le : Real.log (Nat.ceil (2 * ((m : ℝ) + 1)) : ℝ) ≤ Real.log 4 + Real.log (m : ℝ) := by
      rw [← Real.log_mul (by norm_num) (ne_of_gt hm_pos)]
      exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hge) (by rw [hceil_eq]; push_cast; linarith)
    calc
      (((m + 1) * (m + 1) : ℕ) : ℝ) * Real.log (Nat.ceil (2 * ((m : ℝ) + 1)) : ℝ) / (m : ℝ) ^ 3
          ≤ (4 * (m : ℝ) ^ 2) * (Real.log 4 + Real.log (m : ℝ)) / (m : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul (by push_cast; nlinarith) hlog_le
          (Real.log_nonneg hge) (by positivity)) (by positivity)
      _ = 4 * (Real.log 4 / (m : ℝ) + Real.log (m : ℝ) / (m : ℝ)) := by
        field_simp [ne_of_gt hm_pos]

private lemma erealArakelovChiVol_projProductWeilRing :
    erealArakelovChiVol 2 projProductWeilRing = 0 := by
  simpa using erealArakelovChiVol_eq_of_tendsto (d := 2) (R := projProductWeilRing) (v := 0)
    (by simp [projProductWeilRing_arakelovEulerChar])

/-- The arithmetic $\chi$-volume of `projProductWeilRing` vanishes. -/
theorem arakelovChiVol_projProductWeilRing : arakelovChiVol 2 projProductWeilRing = 0 := by
  rw [arakelovChiVol_def, erealArakelovChiVol_projProductWeilRing, EReal.toReal_zero]

private lemma ncard_smallSections_projProductWeilRing_le (m : ℕ) :
    (projProductWeilRing.smallSections m).ncard ≤ 3 ^ ((m + 1) * (m + 1)) := by
  classical
  let box : Finset (Fin ((m + 1) * (m + 1)) → ℤ) := Fintype.piFinset fun _ ↦ ({-1, 0, 1} : Finset ℤ)
  let φ : (Fin ((m + 1) * (m + 1)) → ℤ) → MvPolynomial (Fin 2) ℤ :=
    fun c ↦ ((bidegLeBasis m).repr.symm (Finsupp.equivFunOnFinite.symm c) : MvPolynomial (Fin 2) ℤ)
  have hsub : projProductWeilRing.smallSections m ⊆ (box.image φ : Set _) := fun p hp ↦ by
    rw [AdelicGradedSectionRing.mem_smallSections_iff, projProductWeilRing_sections,
      projProductWeilRing_supNorm] at hp
    let pM : bidegLe m := ⟨p, hp.1⟩
    let c : Fin ((m + 1) * (m + 1)) → ℤ := fun idx ↦ (bidegLeBasis m).repr pM idx
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨c, Fintype.mem_piFinset.mpr fun idx ↦ ?_, ?_⟩)
    · have hle1 : |(c idx : ℝ)| ≤ 1 := calc
        |(c idx : ℝ)| = |basisCoordReal (bidegLeBasis m) pM idx| := by rw [basisCoordReal_apply]
        _ ≤ ∑ jdx, |basisCoordReal (bidegLeBasis m) pM jdx| :=
              Finset.single_le_sum (f := fun jdx ↦ |basisCoordReal (bidegLeBasis m) pM jdx|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ idx)
        _ = mvL1Norm p := (mvL1Norm_eq_sum_basisCoordReal m pM).symm
        _ ≤ 1 := hp.2
      have hbounds : (-1 : ℤ) ≤ c idx ∧ c idx ≤ 1 := by exact_mod_cast abs_le.mp hle1
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [φ]
      rw [show Finsupp.equivFunOnFinite.symm c = (bidegLeBasis m).repr pM by ext i; rfl,
        LinearEquiv.symm_apply_apply]
  calc
    (projProductWeilRing.smallSections m).ncard ≤ ((box.image φ : Set _)).ncard :=
      Set.ncard_le_ncard hsub (box.image φ).finite_toSet
    _ = (box.image φ).card := Set.ncard_coe_finset _
    _ ≤ box.card := Finset.card_image_le
    _ = 3 ^ ((m + 1) * (m + 1)) := by
      rw [Fintype.card_piFinset]; simp [Finset.prod_const, Finset.card_univ]

private lemma tendsto_projProductWeilRing_logCount_zero :
    Tendsto (fun m : ℕ ↦
      projProductWeilRing.smallSectionLogCount m * ((2 + 1).factorial : ℝ) / ((m : ℝ) ^ (2 + 1)))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds (x := 24 * Real.log 3) |>.div_atTop tendsto_natCast_atTop_atTop)
    (eventually_atTop.mpr ⟨1, fun m _ ↦ div_nonneg (mul_nonneg
      (projProductWeilRing.smallSectionLogCount_nonneg m) (Nat.cast_nonneg _)) (by positivity)⟩)
    (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcard_pos : (0 : ℝ) < ((projProductWeilRing.smallSections m).ncard : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (projProductWeilRing.one_le_ncard_smallSections m)
  have hlog_le : projProductWeilRing.smallSectionLogCount m ≤ 4 * (m : ℝ) ^ 2 * Real.log 3 := by
    rw [AdelicGradedSectionRing.smallSectionLogCount_def]
    calc
      Real.log ((projProductWeilRing.smallSections m).ncard : ℝ)
          ≤ Real.log ((3 : ℝ) ^ ((m + 1) * (m + 1))) := Real.log_le_log hcard_pos
            (by exact_mod_cast ncard_smallSections_projProductWeilRing_le m)
      _ = (((m + 1) * (m + 1) : ℕ) : ℝ) * Real.log 3 := Real.log_pow _ _
      _ ≤ 4 * (m : ℝ) ^ 2 * Real.log 3 :=
            mul_le_mul_of_nonneg_right (by push_cast; nlinarith) (Real.log_nonneg (by norm_num))
  have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac]
  calc
    projProductWeilRing.smallSectionLogCount m * 6 / (m : ℝ) ^ 3
        ≤ (4 * (m : ℝ) ^ 2 * Real.log 3) * 6 / (m : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog_le (by norm_num))
            (by positivity)
    _ = 24 * Real.log 3 / (m : ℝ) := by field_simp [ne_of_gt hm_pos]; ring

private lemma ennrealArakelovVol_projProductWeilRing :
    ennrealArakelovVol 2 projProductWeilRing = 0 := by
  simpa using ennrealArakelovVol_eq_of_tendsto tendsto_projProductWeilRing_logCount_zero

/-- The untwisted $\mathbb{P}^1_{\mathbb{Z}} \times \mathbb{P}^1_{\mathbb{Z}}$ section ring has
vanishing arithmetic volume. -/
theorem arakelovVol_projProductWeilRing : arakelovVol 2 projProductWeilRing = 0 :=
  arakelovVol_eq_of_tendsto le_rfl tendsto_projProductWeilRing_logCount_zero

private lemma tendsto_projProductWeilRing_geomVol :
    Tendsto
      (fun m : ℕ ↦ (projProductWeilRing.rank m : ℝ) * ((2 : ℕ).factorial : ℝ) / ((m : ℝ) ^ 2))
      atTop (𝓝 2) := by
  have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine (show Tendsto (fun m : ℕ ↦ 2 * (1 + (1 : ℝ) / (m : ℝ)) ^ 2) atTop (𝓝 2) by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 2).const_mul 2).congr'
      (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [projProductWeilRing_rank, Nat.factorial, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hm_ne]; ring

/-- **Exact Twisted Arithmetic Volume**: $\widehat{\mathrm{vol}}(2, R(0, \lambda)) = 6 \lambda$. -/
theorem arakelovVol_projProductWeilRing_twist {lam : ℝ} (hlam : 0 ≤ lam) :
    arakelovVol 2 (projProductWeilRing.twistMetric lam) = 6 * lam := by
  have h := arakelovVol_twistMetric_eq_of_chiVol_eq (d := 2) (R := projProductWeilRing) (g := 2)
    (by norm_num) tendsto_projProductWeilRing_geomVol hasControlledDistortion_projProductWeilRing
    (Filter.Eventually.of_forall fun m ↦ by
      simp only [projProductWeilRing_rank]
      exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)))
    (by rw [ennrealArakelovVol_projProductWeilRing]; exact ENNReal.zero_ne_top)
    (by rw [erealArakelovChiVol_projProductWeilRing]; exact EReal.zero_ne_bot)
    (by rw [arakelovChiVol_projProductWeilRing, arakelovVol_projProductWeilRing]) hlam
  rw [arakelovVol_projProductWeilRing] at h; norm_num at h; linarith

/-- For every $\lambda > 0$, `projProductWeilRing.twistMetric lam` is arithmetically big. -/
theorem isArithmeticallyBig_projProductWeilRing_twist {lam : ℝ} (hlam : 0 < lam) :
    IsArithmeticallyBig 2 (projProductWeilRing.twistMetric lam) := by
  rw [isArithmeticallyBig_iff_arakelovVol_pos]
  refine ⟨?_, by rw [arakelovVol_projProductWeilRing_twist (le_of_lt hlam)]; linarith⟩
  have hle := ennrealArakelovVol_twistMetric_le 2 projProductWeilRing (le_of_lt hlam)
  rw [ennrealArakelovVol_projProductWeilRing,
    ennrealGeomVol_eq_of_tendsto tendsto_projProductWeilRing_geomVol, zero_add] at hle
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle

/-- **Exact Cubic Veronese Scaling**:
$\widehat{\mathrm{vol}}(2, R(0, \lambda)^{[a]}) = a^3 (6 \lambda)$ for $a \ge 1, \lambda \ge 0$. -/
theorem arakelovVol_projProductWeilRing_cubic_scaling {a : ℕ} (ha : 1 ≤ a) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    arakelovVol 2 ((projProductWeilRing.twistMetric lam).veronese a) = (a : ℝ) ^ 3 * (6 * lam) := by
  have hevent : ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      ∃ s ∈ (projProductWeilRing.twistMetric lam).smallSections r, s ≠ 0 := by
    refine ⟨0, fun r _ ↦ ⟨1, ?_, one_ne_zero⟩⟩
    rw [AdelicGradedSectionRing.mem_smallSections_iff,
      AdelicGradedSectionRing.twistMetric_sections, AdelicGradedSectionRing.twistMetric_supNorm,
      projProductWeilRing_sections, projProductWeilRing_supNorm, mvL1Norm_one, mul_one]
    exact ⟨one_mem_bidegLe r, Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r])⟩
  rw [arakelovVol_veronese 2 (projProductWeilRing.twistMetric lam) (by omega) (Or.inr hevent),
    arakelovVol_projProductWeilRing_twist hlam]

private lemma mvL1Norm_ge_one_of_ne_zero {p : MvPolynomial (Fin 2) ℤ} (hp : p ≠ 0) :
    (1 : ℝ) ≤ mvL1Norm p := by
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hp
  have hcs : p.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have habs : (1 : ℝ) ≤ |(p.coeff s : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |p.coeff s| := Int.one_le_abs hcs
    exact_mod_cast h1
  rw [mvL1Norm_def]
  exact le_trans habs (Finset.single_le_sum (f := fun t ↦ |(p.coeff t : ℝ)|)
    (fun _ _ ↦ abs_nonneg _) hs)

private lemma tendsto_projProductWeilRing_veronese_geomVol (a : ℕ) :
    Tendsto (fun m : ℕ ↦
      ((projProductWeilRing.veronese a).rank m : ℝ) * ((2 : ℕ).factorial : ℝ) / ((m : ℝ) ^ 2))
      atTop (𝓝 (2 * (a : ℝ) ^ 2)) := by
  have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine (show Tendsto (fun m : ℕ ↦ 2 * ((a : ℝ) + (1 : ℝ) / (m : ℝ)) ^ 2) atTop
      (𝓝 (2 * (a : ℝ) ^ 2)) by
    simpa using (((tendsto_const_nhds (x := (a : ℝ))).add h0).pow 2).const_mul 2).congr'
      (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [AdelicGradedSectionRing.veronese_rank, projProductWeilRing_rank, Nat.factorial,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hm_ne]; ring

private lemma ennrealArakelovVol_projProductWeilRing_veronese_zero :
    ennrealArakelovVol 2 (projProductWeilRing.veronese 0) = 0 := by
  have ht : Tendsto (fun m : ℕ ↦
      (projProductWeilRing.veronese 0).smallSectionLogCount m *
        ((2 + 1).factorial : ℝ) / ((m : ℝ) ^ (2 + 1))) atTop (𝓝 0) := by
    have hconst : ∀ m : ℕ, (projProductWeilRing.veronese 0).smallSectionLogCount m =
        projProductWeilRing.smallSectionLogCount 0 := fun m ↦ by
      simp [AdelicGradedSectionRing.veronese_smallSectionLogCount]
    simp_rw [hconst]
    have hpow : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ (2 + 1))) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 + 1) ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hpow
  simpa using ennrealArakelovVol_eq_of_tendsto ht

private lemma ennrealArakelovVol_projProductWeilRing_veronese_eq_zero (a : ℕ) :
    ennrealArakelovVol 2 (projProductWeilRing.veronese a) = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ennrealArakelovVol_projProductWeilRing_veronese_zero
  · have hle := ennrealArakelovVol_veronese_le 2 projProductWeilRing ha
    rw [ennrealArakelovVol_projProductWeilRing, mul_zero] at hle
    exact le_antisymm hle bot_le

private lemma toNat_natCast_mul (n : ℕ) (z : ℤ) : ((n : ℤ) * z).toNat = n * z.toNat := by
  rcases le_or_gt 0 z with hz | hz
  · have hnz : 0 ≤ (n : ℤ) * z := mul_nonneg (Int.natCast_nonneg n) hz
    have h1 : ((z.toNat : ℤ)) = z := Int.toNat_of_nonneg hz
    have h2 : ((((n : ℤ) * z).toNat : ℤ)) = (n : ℤ) * z := Int.toNat_of_nonneg hnz
    exact_mod_cast (show ((((n : ℤ) * z).toNat : ℤ)) = ((n * z.toNat : ℕ) : ℤ) by
      rw [h2, Nat.cast_mul, h1])
  · have hnz : (n : ℤ) * z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) (le_of_lt hz)
    rw [Int.toNat_of_nonpos hnz, Int.toNat_of_nonpos (le_of_lt hz), mul_zero]

/-- Concrete 2-parameter `HermitianBundleFamily` in relative dimension $d = 2$ over
$\mathbb{Z}[X_0, X_1]$ modeling $\overline{\mathcal{O}}(z_0, z_0; z_1)$ on
$\mathbb{P}^1_{\mathbb{Z}} \times \mathbb{P}^1_{\mathbb{Z}}$ ordered by `posQuadrantCone`. -/
noncomputable def projProductBundleFamily : HermitianBundleFamily (MvPolynomial (Fin 2) ℤ) 2 2 where
  ring z := (projProductWeilRing.veronese (z 0).toNat).twistMetric (z 1 : ℝ)
  cone := posQuadrantCone
  fin_vol z := by
    set a : ℕ := (z 0).toNat
    have hle1 := ennrealArakelovVol_twistMetric_mono 2 (projProductWeilRing.veronese a)
      (le_max_left (z 1 : ℝ) 0)
    have hle2 := ennrealArakelovVol_twistMetric_le 2 (projProductWeilRing.veronese a)
      (le_max_right (z 1 : ℝ) 0)
    have hvol0 := ennrealArakelovVol_projProductWeilRing_veronese_eq_zero a
    have hgeom : ennrealGeomVol 2 (projProductWeilRing.veronese a) =
        ENNReal.ofReal (2 * (a : ℝ) ^ 2) :=
      ennrealGeomVol_eq_of_tendsto (tendsto_projProductWeilRing_veronese_geomVol a)
    rw [hvol0, hgeom, zero_add] at hle2
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (le_trans hle1 hle2)
  veronese_logCount n _ z m := by
    rw [AdelicGradedSectionRing.veronese_smallSectionLogCount,
      AdelicGradedSectionRing.smallSectionLogCount_def,
      AdelicGradedSectionRing.smallSectionLogCount_def]
    have hset : ((projProductWeilRing.veronese ((n • z) 0).toNat).twistMetric
        (((n • z) 1 : ℤ) : ℝ)).smallSections m =
        ((projProductWeilRing.veronese (z 0).toNat).twistMetric (z 1 : ℝ)).smallSections
          (n * m) := by
      ext p
      simp only [AdelicGradedSectionRing.mem_smallSections_iff,
        AdelicGradedSectionRing.twistMetric_sections, AdelicGradedSectionRing.twistMetric_supNorm,
        AdelicGradedSectionRing.veronese_sections, AdelicGradedSectionRing.veronese_supNorm,
        projProductWeilRing_sections, projProductWeilRing_supNorm, Pi.smul_apply, nsmul_eq_mul]
      rw [toNat_natCast_mul n (z 0),
        show n * (z 0).toNat * m = (z 0).toNat * (n * m) by ring,
        show -(m : ℝ) * (((n : ℤ) * z 1 : ℤ) : ℝ) = -((n * m : ℕ) : ℝ) * (z 1 : ℝ) by
          push_cast; ring]
    rw [hset]
  eventual_small_or_zero z := by
    rcases le_or_gt (0 : ℤ) (z 1) with hz1 | hz1
    · right; refine ⟨0, fun r _ ↦ ⟨1, ?_, one_ne_zero⟩⟩
      rw [AdelicGradedSectionRing.mem_smallSections_iff,
        AdelicGradedSectionRing.twistMetric_sections, AdelicGradedSectionRing.twistMetric_supNorm,
        AdelicGradedSectionRing.veronese_sections, AdelicGradedSectionRing.veronese_supNorm,
        projProductWeilRing_sections, projProductWeilRing_supNorm, mvL1Norm_one, mul_one]
      have hz1R : (0 : ℝ) ≤ (z 1 : ℝ) := by exact_mod_cast hz1
      exact ⟨one_mem_bidegLe _, Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r])⟩
    · left
      have ht : Tendsto (fun m : ℕ ↦
          ((projProductWeilRing.veronese (z 0).toNat).twistMetric
            (z 1 : ℝ)).smallSectionLogCount m *
            ((2 + 1).factorial : ℝ) / ((m : ℝ) ^ (2 + 1))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
        dsimp only
        have hss : ((projProductWeilRing.veronese (z 0).toNat).twistMetric
            (z 1 : ℝ)).smallSections m = {0} := by
          ext p; simp only [Set.mem_singleton_iff]
          constructor
          · intro hp
            by_contra hp0
            rw [AdelicGradedSectionRing.mem_smallSections_iff,
              AdelicGradedSectionRing.twistMetric_supNorm,
              AdelicGradedSectionRing.veronese_supNorm, projProductWeilRing_supNorm] at hp
            have h1 : (1 : ℝ) ≤ mvL1Norm p := mvL1Norm_ge_one_of_ne_zero hp0
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            have hz1R : (z 1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hz1
            have hexp : (1 : ℝ) < Real.exp (-(m : ℝ) * (z 1 : ℝ)) :=
              Real.one_lt_exp_iff.mpr (by nlinarith)
            nlinarith
          · rintro rfl
            exact AdelicGradedSectionRing.zero_mem_smallSections _ m
        rw [AdelicGradedSectionRing.smallSectionLogCount_def, hss, Set.ncard_singleton]
        simp
      simpa using ennrealArakelovVol_eq_of_tendsto ht
  mono_embedding {z₁ z₂} hdiff := by
    rw [mem_posQuadrantCone_iff] at hdiff
    have h0 : z₁ 0 ≤ z₂ 0 := by
      have h0R : (0 : ℝ) ≤ ((z₂ 0 - z₁ 0 : ℤ) : ℝ) := hdiff.1
      have h0Z : (0 : ℤ) ≤ z₂ 0 - z₁ 0 := by exact_mod_cast h0R
      omega
    have h1 : (z₁ 1 : ℝ) ≤ (z₂ 1 : ℝ) := by
      have h1R : (0 : ℝ) ≤ ((z₂ 1 - z₁ 1 : ℤ) : ℝ) := hdiff.2
      have h1Z : (0 : ℤ) ≤ z₂ 1 - z₁ 1 := by exact_mod_cast h1R
      exact_mod_cast (show z₁ 1 ≤ z₂ 1 by omega)
    have htoNat : (z₁ 0).toNat ≤ (z₂ 0).toNat := by omega
    refine ⟨{
      map m :=
        (Submodule.inclusion (fun p hp ↦ by
          rw [AdelicGradedSectionRing.twistMetric_sections,
            AdelicGradedSectionRing.veronese_sections, projProductWeilRing_sections,
            mem_bidegLe_iff] at hp ⊢
          intro s hs
          exact ⟨le_trans (hp s hs).1 (Nat.mul_le_mul_right m htoNat),
            le_trans (hp s hs).2 (Nat.mul_le_mul_right m htoNat)⟩)).toAddMonoidHom
      injective m := fun x y hxy ↦ Subtype.ext (by simpa using congrArg Subtype.val hxy)
      norm_le m s := by
        simp only [LinearMap.toAddMonoidHom_coe, Submodule.coe_inclusion,
          AdelicGradedSectionRing.twistMetric_supNorm,
          AdelicGradedSectionRing.veronese_supNorm, projProductWeilRing_supNorm]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])) (mvL1Norm_nonneg _) }⟩

@[simp, grind =]
theorem projProductBundleFamily_ring (z : Fin 2 → ℤ) :
    projProductBundleFamily.ring z =
      (projProductWeilRing.veronese (z 0).toNat).twistMetric (z 1 : ℝ) := by rfl

@[simp, grind =]
theorem projProductBundleFamily_cone : projProductBundleFamily.cone = posQuadrantCone := by rfl

/-- Explicit `IsRationalArithmeticVolume` witness induced by `projProductBundleFamily`. -/
theorem projProductBundleFamily_isRationalArithmeticVolume :
    IsRationalArithmeticVolume 2 2 posQuadrantCone projProductBundleFamily.ratArakelovVol :=
  projProductBundleFamily.isRationalArithmeticVolume

/-- Exact evaluation of `projProductBundleFamily.realArakelovVol` at the interior class $(1, 1)$:
$\widehat{\mathrm{vol}}_{\mathbb{R}}(F, (1, 1)) = 6$. -/
theorem projProductBundleFamily_realArakelovVol_unitVec :
    projProductBundleFamily.realArakelovVol (fun _ : Fin 2 ↦ (1 : ℝ)) = 6 := by
  have hint : (fun i : Fin 2 ↦ (((fun _ : Fin 2 ↦ (1 : ℤ)) i : ℤ) : ℝ)) ∈
      interior (projProductBundleFamily.cone : Set (Fin 2 → ℝ)) := by
    simpa [projProductBundleFamily_cone] using unitVec_mem_interior_posQuadrantCone
  have heq := projProductBundleFamily.realArakelovVol_int hint
  have h1 : (fun i : Fin 2 ↦ (((fun _ : Fin 2 ↦ (1 : ℤ)) i : ℤ) : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext i; simp
  rw [h1] at heq
  rw [heq, projProductBundleFamily_ring]
  have hss : ∀ m : ℕ, ((projProductWeilRing.veronese ((1 : ℤ).toNat)).twistMetric
      ((1 : ℤ) : ℝ)).smallSectionLogCount m =
      (projProductWeilRing.twistMetric (1 : ℝ)).smallSectionLogCount m := fun m ↦ by
    rw [AdelicGradedSectionRing.smallSectionLogCount_def,
      AdelicGradedSectionRing.smallSectionLogCount_def]
    have hset : ((projProductWeilRing.veronese ((1 : ℤ).toNat)).twistMetric
        ((1 : ℤ) : ℝ)).smallSections m =
        (projProductWeilRing.twistMetric (1 : ℝ)).smallSections m := by
      ext p
      simp [AdelicGradedSectionRing.mem_smallSections_iff,
        AdelicGradedSectionRing.twistMetric_sections, AdelicGradedSectionRing.twistMetric_supNorm,
        AdelicGradedSectionRing.veronese_sections, AdelicGradedSectionRing.veronese_supNorm]
    rw [hset]
  have hvol : arakelovVol 2 ((projProductWeilRing.veronese ((1 : ℤ).toNat)).twistMetric
      ((1 : ℤ) : ℝ)) = arakelovVol 2 (projProductWeilRing.twistMetric (1 : ℝ)) := by
    rw [arakelovVol_def, arakelovVol_def, ennrealArakelovVol_def, ennrealArakelovVol_def]
    simp_rw [hss]
  rw [hvol, arakelovVol_projProductWeilRing_twist zero_le_one]; norm_num

/-- The unit vector $(1, 1)$ lies in the interior of the effective cone of
`projProductBundleFamily`. -/
theorem unitVec_mem_interior_projProductBundleFamily_cone :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ interior (projProductBundleFamily.cone : Set (Fin 2 → ℝ)) := by
  simpa [projProductBundleFamily_cone] using unitVec_mem_interior_posQuadrantCone

/-- The real arithmetic volume of `projProductBundleFamily` at $(1, 1)$ is strictly positive. -/
theorem projProductBundleFamily_realArakelovVol_unitVec_pos :
    0 < projProductBundleFamily.realArakelovVol (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  rw [projProductBundleFamily_realArakelovVol_unitVec]; norm_num

end ProjProductSurface
end PaperLib.AlgebraicGeometry.AdelicSectionVolume
