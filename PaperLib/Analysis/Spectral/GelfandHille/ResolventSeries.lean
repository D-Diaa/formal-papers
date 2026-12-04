module

public import PaperLib.Analysis.Spectral.GelfandHille.CyclicSubspace

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Resolvent Laurent Expansions and Complex-Analytic Symmetric-Power Annihilation

Building on `PaperLib.Analysis.Spectral.GelfandHille.CyclicSubspace`, this module establishes the
Laurent and Taylor expansions of the resolvent $(z I - A)^{-1}$ of an operator with singleton
spectrum $\sigma(A) = \{1\}$ and the $(N + 2)$-fold holomorphic primitive, removable-singularity,
and Liouville annihilation theorem for symmetric operator power sums:

1. **Resolvent expansions**: norm-convergent expansions around $z = 1$, on $|z| > 1$, and on
   $|z| < 1$ (`PaperLib.ContinuousLinearMap.resolvent_eq_laurent_at_one`,
   `PaperLib.ContinuousLinearMap.resolvent_eq_laurent_at_infty`,
   `PaperLib.ContinuousLinearMap.resolvent_eq_power_series_unitDisk`).
2. **Symmetric-power dual annihilation**:
   `PaperLib.ContinuousLinearMap.dual_apply_symm_pow_eq_zero_of_lt_succ_succ`.

## Main results

- `PaperLib.ContinuousLinearMap.hasSum_resolvent_laurent_at_one`,
  `PaperLib.ContinuousLinearMap.resolvent_eq_laurent_at_one`,
  `PaperLib.ContinuousLinearMap.hasSum_resolvent_laurent_at_infty`,
  `PaperLib.ContinuousLinearMap.resolvent_eq_laurent_at_infty`,
  `PaperLib.ContinuousLinearMap.hasSum_resolvent_power_series_unitDisk`,
  `PaperLib.ContinuousLinearMap.resolvent_eq_power_series_unitDisk`.
- `PaperLib.ContinuousLinearMap.dual_apply_symm_pow_eq_zero_of_lt_succ_succ`.

## References

- B. Aupetit, *A Primer on Spectral Theory*, Springer-Verlag, New York, 1991.
  DOI: `10.1007/978-1-4612-3048-9`.
- J. B. Conway, *A Course in Functional Analysis*, Springer-Verlag, New York, 1985.
  DOI: `10.1007/978-1-4757-3828-5`.
- G. R. Allan and T. J. Ransford, *Power-dominated elements in a Banach algebra*,
  Studia Math. 94 (1989), 63–79. DOI: `10.4064/sm-94-1-63-79`.
- J. Zemánek, *On the Gelfand-Hille theorems*, Banach Center Publ. 30 (1994), 369–385.
-/

public section

open Filter Topology
open scoped Asymptotics

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section ResolventSeriesIdentities

private theorem spectralRadius_smul_lt_one_of_subset {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {s : ℂ} (hspec : spectrum ℂ T ⊆ {s}) {c : ℂ}
    (hc : ‖c * s‖ < 1) : spectralRadius ℂ (c • T) < 1 := by
  rw [spectralRadius_eq_of_unital]
  have hsub : spectrum ℂ (c • T) ⊆ {c * s} := by
    by_cases hc0 : c = 0
    · subst hc0; rw [zero_smul, zero_mul]
      intro μ hμ; rw [spectrum.mem_iff] at hμ; by_contra hne; apply hμ
      rw [sub_zero, Algebra.algebraMap_eq_smul_one]
      exact isUnit_iff_exists.mpr ⟨μ⁻¹ • 1,
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hne, one_mul, one_smul],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ hne, one_mul, one_smul]⟩
    · intro μ hμ
      have hmem : c⁻¹ * μ ∈ spectrum ℂ T := by
        rw [spectrum.mem_iff] at hμ ⊢; intro ⟨u, hu_eq⟩; apply hμ
        rw [show algebraMap ℂ (X →L[ℂ] X) μ - c • T =
          c • (algebraMap ℂ (X →L[ℂ] X) (c⁻¹ * μ) - T) by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_sub,
            smul_smul, mul_inv_cancel_left₀ hc0], ← hu_eq]
        exact isUnit_iff_exists.mpr ⟨c⁻¹ • ↑u⁻¹,
          by rw [smul_mul_smul_comm, Units.mul_inv, mul_inv_cancel₀ hc0, one_smul],
          by rw [smul_mul_smul_comm, Units.inv_mul, inv_mul_cancel₀ hc0, one_smul]⟩
      exact Set.mem_singleton_iff.mpr
        (by rw [← mul_inv_cancel_left₀ hc0 μ, Set.mem_singleton_iff.mp (hspec hmem)])
  exact lt_of_le_of_lt (iSup₂_le fun μ hμ ↦ by rw [Set.mem_singleton_iff.mp (hsub hμ)])
    (by exact_mod_cast hc)

private theorem ring_inverse_smul_unit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {c : ℂ} (hc : c ≠ 0) (u : (X →L[ℂ] X)ˣ) :
    Ring.inverse (c • (u : X →L[ℂ] X)) = c⁻¹ • (↑u⁻¹ : X →L[ℂ] X) := by
  have hu : IsUnit (c • (u : X →L[ℂ] X)) := isUnit_iff_exists.mpr ⟨c⁻¹ • ↑u⁻¹,
    by rw [smul_mul_smul_comm, Units.mul_inv, mul_inv_cancel₀ hc, one_smul],
    by rw [smul_mul_smul_comm, Units.inv_mul, inv_mul_cancel₀ hc, one_smul]⟩
  rw [← one_mul (c⁻¹ • (↑u⁻¹ : X →L[ℂ] X)), ← Ring.inverse_mul_cancel _ hu, mul_assoc,
    smul_mul_smul_comm, Units.mul_inv, mul_inv_cancel₀ hc, one_smul, mul_one]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- `HasSum` form of the Laurent expansion of `resolvent A z` around $z = 1$. -/
theorem hasSum_resolvent_laurent_at_one {A : X →L[ℂ] X} (hspec : spectrum ℂ A ⊆ {1})
    {z : ℂ} (hz : z ≠ 1) :
    HasSum (fun k : ℕ ↦ (z - 1)⁻¹ ^ (k + 1) • (A - 1) ^ k) (resolvent A z) := by
  have hz0 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hsubA1 : spectrum ℂ (A - 1) ⊆ {0} := fun μ hμ ↦ by
    have hmem : μ + 1 ∈ spectrum ℂ A := by
      rw [spectrum.mem_iff] at hμ ⊢
      exact fun hu ↦ hμ (by rwa [show algebraMap ℂ (X →L[ℂ] X) μ - (A - 1) =
        algebraMap ℂ (X →L[ℂ] X) (μ + 1) - A by rw [map_add, map_one]; abel])
    exact Set.mem_singleton_iff.mpr (by linear_combination Set.mem_singleton_iff.mp (hspec hmem))
  obtain ⟨hsum_norm, ⟨u, hu_eq⟩, hinv1⟩ :=
    PaperLib.NormedRing.isUnit_one_sub_and_inverse_eq_tsum_of_spectralRadius_lt_one
      (spectralRadius_smul_lt_one_of_subset hsubA1 (c := (z - 1)⁻¹) (by simp))
  have hdecomp : algebraMap ℂ (X →L[ℂ] X) z - A = (z - 1) • (u : X →L[ℂ] X) := by
    rw [hu_eq]; ext v
    simp [Algebra.algebraMap_eq_smul_one, sub_smul, smul_sub, smul_smul, mul_inv_cancel₀ hz0]
  rw [show resolvent A z = (z - 1)⁻¹ • ∑' k : ℕ, ((z - 1)⁻¹ • (A - 1)) ^ k by
    rw [resolvent, hdecomp, ring_inverse_smul_unit hz0 u, ← hinv1, ← hu_eq]; simp]
  exact (hsum_norm.of_norm.hasSum.const_smul (z - 1)⁻¹).congr_fun fun k ↦ by
    rw [smul_pow, smul_smul, ← pow_succ']

/-- Laurent expansion of `resolvent A z` around $z = 1$ when $\sigma(A) \subseteq \{1\}$. -/
theorem resolvent_eq_laurent_at_one {A : X →L[ℂ] X} (hspec : spectrum ℂ A ⊆ {1})
    {z : ℂ} (hz : z ≠ 1) :
    resolvent A z = ∑' k : ℕ, (z - 1)⁻¹ ^ (k + 1) • (A - 1) ^ k :=
  (hasSum_resolvent_laurent_at_one hspec hz).tsum_eq.symm

/-- `HasSum` form of the Laurent expansion of `resolvent A z` on $|z| > 1$. -/
theorem hasSum_resolvent_laurent_at_infty {A : X →L[ℂ] X} (hspec : spectrum ℂ A ⊆ {1})
    {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun k : ℕ ↦ z⁻¹ ^ (k + 1) • A ^ k) (resolvent A z) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz; linarith
  obtain ⟨hsum_norm, ⟨u, hu_eq⟩, hinv1⟩ :=
    PaperLib.NormedRing.isUnit_one_sub_and_inverse_eq_tsum_of_spectralRadius_lt_one
      (spectralRadius_smul_lt_one_of_subset hspec (c := z⁻¹)
        (by rw [mul_one, norm_inv]; exact inv_lt_one_of_one_lt₀ hz))
  have hdecomp : algebraMap ℂ (X →L[ℂ] X) z - A = z • (u : X →L[ℂ] X) := by
    rw [hu_eq]; ext v
    simp [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hz0]
  rw [show resolvent A z = z⁻¹ • ∑' k : ℕ, (z⁻¹ • A) ^ k by
    rw [resolvent, hdecomp, ring_inverse_smul_unit hz0 u, ← hinv1, ← hu_eq]; simp]
  exact (hsum_norm.of_norm.hasSum.const_smul z⁻¹).congr_fun fun k ↦ by
    rw [smul_pow, smul_smul, ← pow_succ']

/-- Laurent expansion of `resolvent A z` on $|z| > 1$ when $\sigma(A) \subseteq \{1\}$. -/
theorem resolvent_eq_laurent_at_infty {A : X →L[ℂ] X} (hspec : spectrum ℂ A ⊆ {1})
    {z : ℂ} (hz : 1 < ‖z‖) :
    resolvent A z = ∑' k : ℕ, z⁻¹ ^ (k + 1) • A ^ k :=
  (hasSum_resolvent_laurent_at_infty hspec hz).tsum_eq.symm

/-- `HasSum` form of the power series expansion of `resolvent A z` on $|z| < 1$. -/
theorem hasSum_resolvent_power_series_unitDisk {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1})
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ - (z ^ k • Ring.inverse A ^ (k + 1))) (resolvent A z) := by
  let B : X →L[ℂ] X := Ring.inverse A
  have hspecB : spectrum ℂ B = {1} := spectrum_inverse_eq_singleton_one hspec
  obtain ⟨hsum_norm, ⟨u, hu_eq⟩, hinv1⟩ :=
    PaperLib.NormedRing.isUnit_one_sub_and_inverse_eq_tsum_of_spectralRadius_lt_one
      (spectralRadius_smul_lt_one_of_subset hspecB.subset (c := z) (by simpa using hz))
  obtain ⟨uA, rfl⟩ := isUnit_of_spectrum_eq_singleton_one hspec
  have hB_eq : B = ↑uA⁻¹ := by simp [B]
  have hdecomp : algebraMap ℂ (X →L[ℂ] X) z - ↑uA = - ((uA : X →L[ℂ] X) * (u : X →L[ℂ] X)) := by
    rw [hu_eq, mul_sub, mul_one, mul_smul_comm, hB_eq, Units.mul_inv,
      Algebra.algebraMap_eq_smul_one]; abel
  rw [show resolvent (↑uA : X →L[ℂ] X) z = - ((∑' k : ℕ, (z • B) ^ k) * B) by
    rw [resolvent, hdecomp, ← hinv1, ← hu_eq]
    let v : (X →L[ℂ] X)ˣ := -(uA * u)
    rw [show - ((uA : X →L[ℂ] X) * (u : X →L[ℂ] X)) = (v : X →L[ℂ] X) from rfl, Ring.inverse_unit]
    simp [v, hB_eq]]
  let mulR : (X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X) :=
    (_root_.ContinuousLinearMap.mul ℂ (X →L[ℂ] X)).flip B
  refine (mulR.hasSum hsum_norm.of_norm.hasSum).neg.congr_fun fun k ↦ ?_
  dsimp [mulR]; rw [smul_pow, smul_mul_assoc, ← pow_succ]

/-- Power series expansion of `resolvent A z` on $|z| < 1$ when $\sigma(A) = \{1\}$. -/
theorem resolvent_eq_power_series_unitDisk {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1})
    {z : ℂ} (hz : ‖z‖ < 1) :
    resolvent A z = - ∑' k : ℕ, z ^ k • Ring.inverse A ^ (k + 1) :=
  (hasSum_resolvent_power_series_unitDisk hspec hz).tsum_eq.symm.trans tsum_neg

end ResolventSeriesIdentities

section ComplexAnalyticCore

private def risingProd (k m : ℕ) : ℂ := ∏ j ∈ Finset.range m, ((k + 1 + j : ℕ) : ℂ)

private theorem risingProd_ne_zero (k m : ℕ) : risingProd k m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (by omega)

private theorem risingProd_succ (k m : ℕ) :
    risingProd k (m + 1) = risingProd k m * ((k + 1 + m : ℕ) : ℂ) := Finset.prod_range_succ _ m

private theorem descFactorial_add_eq_risingProd (k m : ℕ) :
    ((Nat.descFactorial (k + m) m : ℕ) : ℂ) = risingProd k m := by
  induction m with
  | zero => simp [risingProd]
  | succ m ihm =>
    have h1 : Nat.descFactorial (k + (m + 1)) (m + 1) =
        (k + 1 + m) * Nat.descFactorial (k + m) m := by
      clear ihm; induction m generalizing k with
      | zero => simp
      | succ s ihs =>
        rw [Nat.descFactorial_succ (k + (s + 1 + 1)) (s + 1),
          Nat.descFactorial_succ (k + (s + 1)) s, show k + (s + 1 + 1) - (s + 1) = k + 1 by omega,
          show k + (s + 1) - s = k + 1 by omega, show k + (s + 1 + 1) = (k + 1) + (s + 1) by omega,
          ihs (k + 1), show k + 1 + 1 + s = k + 1 + (s + 1) by omega,
          show k + 1 + s = k + (s + 1) by omega]; ring
    rw [h1, Nat.cast_mul, ihm, risingProd_succ, mul_comm]

private theorem norm_risingProd_ge (k N : ℕ) :
    ((k + 1 : ℝ) * (k + 2 : ℝ)) * ((k + 1 : ℝ) ^ N) ≤ ‖risingProd k (N + 2)‖ := by
  have hsplit : (∏ j ∈ Finset.range (N + 2), ((k + 1 + j : ℕ) : ℝ)) =
      ((k + 1 : ℝ) * (k + 2 : ℝ)) * ∏ j ∈ Finset.range N, ((k + 3 + j : ℕ) : ℝ) := by
    induction N with
    | zero =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero,
        Finset.prod_range_zero]; push_cast; ring
    | succ N ih =>
      rw [show N + 1 + 2 = (N + 2) + 1 by omega, Finset.prod_range_succ, ih,
        Finset.prod_range_succ, mul_assoc]; congr 2; congr 1; omega
  rw [show risingProd k (N + 2) = (((∏ j ∈ Finset.range (N + 2), (k + 1 + j)) : ℕ) : ℂ) by
    simp [risingProd], Complex.norm_natCast, Nat.cast_prod, hsplit]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  clear hsplit; induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (by push_cast; linarith) (by positivity) (by positivity)

private theorem norm_risingProd_le (k m : ℕ) : ‖risingProd k m‖ ≤ ((k + m + 1 : ℕ) : ℝ) ^ m := by
  rw [show risingProd k m = (((∏ j ∈ Finset.range m, (k + 1 + j)) : ℕ) : ℂ) by simp [risingProd],
    Complex.norm_natCast, Nat.cast_prod]
  have hbound : ∀ s ≤ m, (∏ j ∈ Finset.range s, ((k + 1 + j : ℕ) : ℝ)) ≤
      ((k + m + 1 : ℕ) : ℝ) ^ s := fun s hs ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul (ih (by omega)) (by exact_mod_cast (by omega : k + 1 + s ≤ k + m + 1))
        (by positivity) (by positivity)
  exact hbound m le_rfl

private theorem summable_div_risingProd {b : ℕ → ℂ} {K : ℝ} {N : ℕ} (hK : 0 ≤ K)
    (hb : ∀ k : ℕ, ‖b k‖ ≤ K * ((k + 1 : ℕ) : ℝ) ^ N) :
    Summable (fun k : ℕ ↦ ‖b k / risingProd k (N + 2)‖) := by
  have hbase : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) := by
    refine summable_of_sum_range_le (c := 1) (fun _ ↦ by positivity) fun M ↦ ?_
    have htele : ∀ m : ℕ, (∑ k ∈ Finset.range m, (1 / ((k + 1 : ℝ) * (k + 2 : ℝ)))) =
        1 - 1 / (m + 1 : ℝ) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
        have : (m : ℝ) + 1 ≠ 0 := by positivity
        have : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
    rw [htele M]; linarith [show (0 : ℝ) ≤ 1 / (M + 1 : ℝ) by positivity]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hbase.mul_left K)
  rw [norm_div]; have hnum : ‖b k‖ ≤ K * (k + 1 : ℝ) ^ N := by simpa using hb k
  exact (div_le_div₀ (mul_nonneg hK (by positivity)) hnum (by positivity)
    (norm_risingProd_ge k N)).trans_eq
    (by rw [mul_div_mul_right _ _ (by positivity), mul_one_div])

private theorem summable_succ_pow_mul_geom (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m * q ^ k) := by
  have hpow_s : Summable (fun k : ℕ ↦ (k : ℝ) ^ m * q ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one m (by rwa [Real.norm_of_nonneg hq0])
  have hmaj : Summable (fun k : ℕ ↦ (1 + (2 : ℝ) ^ m * (k : ℝ) ^ m) * q ^ k) :=
    ((summable_geometric_of_lt_one hq0 hq1).add (hpow_s.mul_left ((2 : ℝ) ^ m))).congr fun _ ↦ by
      ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hmaj
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 k)
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have h2k : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (by have := Nat.pos_of_ne_zero hk0; omega : k + 1 ≤ 2 * k)
    linarith [(pow_le_pow_left₀ (Nat.cast_nonneg _) h2k m).trans_eq (mul_pow _ _ _)]

private theorem hasDerivAt_sub_inv_pow {c w : ℂ} (hw : w ≠ c) (p : ℕ) :
    HasDerivAt (fun z : ℂ ↦ (z - c)⁻¹ ^ (p + 1))
      (- ((p + 1 : ℕ) : ℂ) * (w - c)⁻¹ ^ (p + 2)) w := by
  have hsub : HasDerivAt (fun z : ℂ ↦ z - c) 1 w := by simpa using (hasDerivAt_id w).sub_const c
  have hinv : HasDerivAt (fun z : ℂ ↦ (z - c)⁻¹) (-(w - c)⁻¹ ^ 2) w :=
    (hsub.inv (sub_ne_zero.mpr hw)).congr_deriv (by rw [neg_div, one_div, inv_pow])
  refine (hinv.pow (p + 1)).congr_deriv ?_; simp only [Nat.add_sub_cancel]
  rw [show p + 2 = p + 1 + 1 by omega, pow_succ (w - c)⁻¹ (p + 1), pow_succ (w - c)⁻¹ p]; ring

private theorem differentiableOn_and_iteratedDeriv_laurent {a : ℕ → ℂ} {c : ℂ} {C r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (ha : ∀ k : ℕ, ‖a k‖ ≤ C * r ^ k) (m : ℕ) :
    DifferentiableOn ℂ (fun w ↦ ∑' k : ℕ, a k * (w - c)⁻¹ ^ (k + 1)) {w : ℂ | R < ‖w - c‖} ∧
    ∀ z ∈ {w : ℂ | R < ‖w - c‖},
      iteratedDeriv m (fun w ↦ ∑' k : ℕ, a k * (w - c)⁻¹ ^ (k + 1)) z =
        ∑' k : ℕ, (-1 : ℂ) ^ m * risingProd k m * a k * (z - c)⁻¹ ^ (k + m + 1) := by
  let U : Set ℂ := {w : ℂ | R < ‖w - c‖}
  have hR_pos : 0 < R := lt_of_le_of_lt hr hrR
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hne_c : ∀ w ∈ U, w ≠ c := fun w hw heq ↦ by
    have hlt : R < ‖w - c‖ := hw; rw [heq, sub_self, norm_zero] at hlt; linarith
  have hmaj : ∀ s : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ k : ℕ, ∀ w ∈ U,
      ‖(-1 : ℂ) ^ s * risingProd k s * a k * (w - c)⁻¹ ^ (k + s + 1)‖ ≤ u k := fun s ↦ by
    let u : ℕ → ℝ := fun k ↦
      (|C| / R ^ (s + 1) * ((s + 1 : ℕ) : ℝ) ^ s) * (((k + 1 : ℕ) : ℝ) ^ s * (r / R) ^ k)
    refine ⟨u, (summable_succ_pow_mul_geom s (div_nonneg hr hR_pos.le)
      ((div_lt_one hR_pos).mpr hrR)).mul_left _, fun k w hw ↦ ?_⟩
    have hinv_le : ‖(w - c)⁻¹‖ ≤ R⁻¹ := by rw [norm_inv]; exact inv_anti₀ hR_pos (le_of_lt hw)
    have hkm : ((k + s + 1 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    have hris : ‖risingProd k s‖ ≤ (((s + 1 : ℕ) : ℝ) ^ s) * (((k + 1 : ℕ) : ℝ) ^ s) :=
      (norm_risingProd_le k s).trans
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) hkm s).trans_eq (mul_pow _ _ _))
    have ha' : ‖a k‖ ≤ |C| * r ^ k :=
      (ha k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact (mul_le_mul (mul_le_mul hris ha' (norm_nonneg _) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) hinv_le _) (by positivity) (by positivity)).trans_eq
      (by dsimp [u]; rw [div_pow, show k + s + 1 = k + (s + 1) by omega, pow_add, inv_pow,
        inv_pow]; ring)
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu_s, hu_le⟩ := hmaj 0
    exact (Complex.differentiableOn_tsum_of_summable_norm hu_s
      (fun k w hw ↦ ((hasDerivAt_sub_inv_pow (hne_c w hw) (k + 0)).const_mul
        _).differentiableAt.differentiableWithinAt) hU_open hu_le).congr fun w _ ↦ by
      simp [risingProd]
  · induction m with
    | zero => intro z _; simp [iteratedDeriv_zero, risingProd]
    | succ s ih =>
      intro z hz
      have heq : iteratedDeriv s (fun w ↦ ∑' k : ℕ, a k * (w - c)⁻¹ ^ (k + 1)) =ᶠ[nhds z]
          (fun w ↦ ∑' k : ℕ, (-1 : ℂ) ^ s * risingProd k s * a k * (w - c)⁻¹ ^ (k + s + 1)) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hz) ih
      rw [iteratedDeriv_succ, heq.deriv_eq]
      obtain ⟨u, hu_s, hu_le⟩ := hmaj s
      rw [← (Complex.hasSum_deriv_of_summable_norm hu_s
        (fun k w hw ↦ ((hasDerivAt_sub_inv_pow (hne_c w hw) (k + s)).const_mul
          _).differentiableAt.differentiableWithinAt) hU_open hu_le hz).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      rw [((hasDerivAt_sub_inv_pow (hne_c z hz) (k + s)).const_mul _).deriv,
        show k + s + 2 = k + (s + 1) + 1 by omega,
        show ((k + s + 1 : ℕ) : ℂ) = ((k + 1 + s : ℕ) : ℂ) by congr 1; omega,
        risingProd_succ, pow_succ (-1 : ℂ) s]; ring

/-- Unified $(N+2)$-fold Laurent antiderivative on $\{w : r_0 < \|w - c\|\}$. -/
private theorem antideriv_laurent_diff_and_deriv {b : ℕ → ℂ} {c : ℂ} {r₀ : ℝ} {N : ℕ}
    (hr₀ : 0 ≤ r₀) (hb_init : ∀ n < N + 2, b n = 0)
    (hgeom : ∀ r : ℝ, r₀ < r → ∃ C_r : ℝ,
      ∀ k : ℕ, ‖(-1 : ℂ) ^ (N + 2) * (b (k + (N + 2)) / risingProd k (N + 2))‖ ≤ C_r * r ^ k) :
    let a : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ (N + 2) * (b (k + (N + 2)) / risingProd k (N + 2))
    let L : ℂ → ℂ := fun z ↦ ∑' k : ℕ, a k * (z - c)⁻¹ ^ (k + 1)
    DifferentiableOn ℂ L {w : ℂ | r₀ < ‖w - c‖} ∧
      ∀ z : ℂ, r₀ < ‖z - c‖ → ∀ {S : ℂ},
        HasSum (fun n : ℕ ↦ b n * (z - c)⁻¹ ^ (n + 1)) S → iteratedDeriv (N + 2) L z = S := by
  intro a L
  have hloc : ∀ z₀ : ℂ, r₀ < ‖z₀ - c‖ → DifferentiableAt ℂ L z₀ ∧
      iteratedDeriv (N + 2) L z₀ = ∑' k : ℕ, b (k + (N + 2)) * (z₀ - c)⁻¹ ^ (k + (N + 2) + 1) := by
    intro z₀ hz₀
    let R₁ : ℝ := (r₀ + ‖z₀ - c‖) / 2
    let r₁ : ℝ := (r₀ + R₁) / 2
    have hr₁_gt : r₀ < r₁ := by dsimp [r₁, R₁]; linarith
    have hr₁_lt : r₁ < R₁ := by dsimp [r₁, R₁]; linarith
    have hz₀_in : z₀ ∈ {w : ℂ | R₁ < ‖w - c‖} := by change R₁ < ‖z₀ - c‖; dsimp [R₁]; linarith
    have hopen : IsOpen {w : ℂ | R₁ < ‖w - c‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    obtain ⟨Cr, hCr⟩ := hgeom r₁ hr₁_gt
    obtain ⟨hdiff, hder⟩ := differentiableOn_and_iteratedDeriv_laurent (c := c)
      (hr₀.trans hr₁_gt.le) hr₁_lt hCr (N + 2)
    refine ⟨hdiff.differentiableAt (hopen.mem_nhds hz₀_in), ?_⟩
    change iteratedDeriv (N + 2) (fun w ↦ ∑' k : ℕ, a k * (w - c)⁻¹ ^ (k + 1)) z₀ = _
    rw [hder z₀ hz₀_in]; refine tsum_congr fun k ↦ ?_
    have hsign : (-1 : ℂ) ^ (N + 2) * (-1 : ℂ) ^ (N + 2) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    change (-1 : ℂ) ^ (N + 2) * risingProd k (N + 2) *
      ((-1 : ℂ) ^ (N + 2) * (b (k + (N + 2)) / risingProd k (N + 2))) *
      (z₀ - c)⁻¹ ^ (k + (N + 2) + 1) = _
    rw [show (-1 : ℂ) ^ (N + 2) * risingProd k (N + 2) *
      ((-1 : ℂ) ^ (N + 2) * (b (k + (N + 2)) / risingProd k (N + 2))) =
      ((-1 : ℂ) ^ (N + 2) * (-1 : ℂ) ^ (N + 2)) *
        (risingProd k (N + 2) * (b (k + (N + 2)) / risingProd k (N + 2))) by ring,
      hsign, one_mul, mul_div_cancel₀ _ (risingProd_ne_zero k (N + 2))]
  refine ⟨fun z hz ↦ (hloc z hz).1.differentiableWithinAt, fun z hz S hS ↦ ?_⟩
  rw [(hloc z hz).2]
  have hsp := hS.summable.sum_add_tsum_nat_add (N + 2)
  rwa [Finset.sum_eq_zero fun n hn ↦ by rw [hb_init n (Finset.mem_range.mp hn), zero_mul],
    zero_add, hS.tsum_eq] at hsp

private theorem iteratedDeriv_sub_on_open {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) (m : ℕ) :
    ∀ z ∈ U, iteratedDeriv m (f - g) z = iteratedDeriv m f z - iteratedDeriv m g z := by
  have hd : ∀ {h : ℂ → ℂ}, DifferentiableOn ℂ h U → ∀ k : ℕ,
      DifferentiableOn ℂ (iteratedDeriv k h) U := fun hh k ↦ by
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hh
    | succ k ihk => rw [iteratedDeriv_succ]; exact ihk.deriv hU
  induction m with
  | zero => intro z _; simp [iteratedDeriv_zero]
  | succ k ihk =>
    intro z hz
    have heq : iteratedDeriv k (f - g) =ᶠ[nhds z] _ := Filter.eventually_of_mem (hU.mem_nhds hz) ihk
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, heq.deriv_eq]
    exact deriv_sub ((hd hf k).differentiableAt (hU.mem_nhds hz))
      ((hd hg k).differentiableAt (hU.mem_nhds hz))

private theorem eq_polynomial_on_convex_of_iteratedDeriv_eq_zero {U : Set ℂ}
    (hU : IsOpen U) (hconv : Convex ℝ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {m : ℕ} (hm : ∀ z ∈ U, iteratedDeriv m f z = 0) :
    ∃ p : ℕ → ℂ, ∀ z ∈ U, f z = ∑ j ∈ Finset.range m, p j * z ^ j := by
  have hshift : ∀ {g : ℂ → ℂ} (s : ℕ), ∀ z ∈ U,
      iteratedDeriv (s + 1) g z = iteratedDeriv s (deriv g) z := fun s ↦ by
    induction s with
    | zero => intro z _; simp [iteratedDeriv_succ, iteratedDeriv_zero]
    | succ k ihk =>
      intro z hz
      have heq : iteratedDeriv (k + 1) _ =ᶠ[nhds z] _ :=
        Filter.eventually_of_mem (hU.mem_nhds hz) ihk
      rw [iteratedDeriv_succ (n := k + 1), heq.deriv_eq, ← iteratedDeriv_succ (n := k)]
  induction m generalizing f with
  | zero => exact ⟨fun _ ↦ 0, fun z hz ↦ by simpa [iteratedDeriv_zero] using hm z hz⟩
  | succ m ih =>
    by_cases hne : U.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      obtain ⟨q, hq⟩ := ih (hf.deriv hU) fun z hz ↦ (hshift m z hz).symm.trans (hm z hz)
      let prim : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range m, (q j / ((j + 1 : ℕ) : ℂ)) * z ^ (j + 1)
      have hprim : ∀ z : ℂ, HasDerivAt prim (∑ j ∈ Finset.range m, q j * z ^ j) z := fun z ↦ by
        rw [show prim = ∑ j ∈ Finset.range m, fun w : ℂ ↦ (q j / ((j + 1 : ℕ) : ℂ)) * w ^ (j + 1)
          by ext w; simp [prim]]
        refine HasDerivAt.sum fun j _ ↦ ((hasDerivAt_pow (j + 1) z).const_mul _).congr_deriv ?_
        have : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        simp only [Nat.add_sub_cancel]; field_simp
      have hconst : ∀ z ∈ U, (f - prim) z = (f - prim) z₀ := fun z hz ↦ by
        refine hconv.is_const_of_fderivWithin_eq_zero
          (hf.sub fun w _ ↦ (hprim w).differentiableAt.differentiableWithinAt)
          (fun w hw ↦ ?_) hz hz₀
        have hdw : HasDerivAt (f - prim) 0 w := by
          simpa [hq w hw] using (hf.differentiableAt (hU.mem_nhds hw)).hasDerivAt.sub (hprim w)
        rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hw) hdw.differentiableAt,
          hdw.hasFDerivAt.fderiv]; ext; simp
      refine ⟨fun k ↦ if k = 0 then f z₀ - prim z₀ else q (k - 1) / ((k : ℕ) : ℂ), fun z hz ↦ ?_⟩
      rw [Finset.sum_range_succ']
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, mul_one]
      have hc := hconst z hz; simp only [Pi.sub_apply] at hc
      change f z = prim z + (f z₀ - prim z₀); linear_combination hc
    · exact ⟨fun _ ↦ 0, fun z hz ↦ absurd ⟨z, hz⟩ hne⟩

private theorem poly_eq_zero_of_tendsto_ray {m : ℕ} {p : ℕ → ℂ} {u : ℂ} (hu : u ≠ 0)
    (htend : Filter.Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range m, p j * ((t : ℂ) * u) ^ j)
      atTop (nhds 0)) : ∀ j < m, p j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ihm =>
    have hp_top : p m = 0 := by
      by_cases hm0 : m = 0
      · subst hm0
        have hc : (fun t : ℝ ↦ ∑ j ∈ Finset.range 1, p j * ((t : ℂ) * u) ^ j) = fun _ ↦ p 0 := by
          ext t; simp
        exact tendsto_nhds_unique (tendsto_const_nhds (x := p 0)) (hc ▸ htend)
      · have hdiv0 : Filter.Tendsto
            (fun t : ℝ ↦ (∑ j ∈ Finset.range (m + 1), p j * ((t : ℂ) * u) ^ j) / (t : ℂ) ^ m)
            atTop (nhds 0) := by
          refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
            (by simpa using htend.norm)
          rw [norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          exact div_le_self (norm_nonneg _) (one_le_pow₀ ht)
        have hlow : ∀ s ≤ m, Filter.Tendsto
            (fun t : ℝ ↦ ∑ j ∈ Finset.range s, (p j * u ^ j) * ((t : ℂ)⁻¹) ^ (m - j))
            atTop (nhds 0) := fun s hs ↦ by
          induction s with
          | zero => simp
          | succ s ihs =>
            have hinv : Filter.Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹) ^ (m - s))
                atTop (nhds (0 : ℂ)) := by
              rw [tendsto_zero_iff_norm_tendsto_zero]
              have hp0 : Filter.Tendsto (fun t : ℝ ↦ (t⁻¹) ^ (m - s)) atTop (nhds (0 : ℝ)) := by
                simpa only [zero_pow (by omega : m - s ≠ 0)] using
                  (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (m - s)
              refine hp0.congr' ?_
              filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
              rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
            have hm_mul : Filter.Tendsto
                (fun t : ℝ ↦ (p s * u ^ s) * ((t : ℂ)⁻¹) ^ (m - s)) atTop (nhds (0 : ℂ)) := by
              simpa only [mul_zero] using hinv.const_mul (p s * u ^ s)
            have h := (ihs (by omega)).add hm_mul
            rw [add_zero] at h; exact h.congr fun t ↦ (Finset.sum_range_succ _ _).symm
        have hrhs : Filter.Tendsto
            (fun t : ℝ ↦ (∑ j ∈ Finset.range (m + 1), p j * ((t : ℂ) * u) ^ j) / (t : ℂ) ^ m)
            atTop (nhds (p m * u ^ m)) := by
          have hsum_t := (hlow m le_rfl).add (tendsto_const_nhds (x := p m * u ^ m))
          rw [zero_add] at hsum_t; refine hsum_t.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
          have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
          rw [Finset.sum_range_succ, add_div, show p m * ((t : ℂ) * u) ^ m / (t : ℂ) ^ m =
            p m * u ^ m by rw [mul_pow, mul_comm ((t : ℂ) ^ m), ← mul_assoc,
              mul_div_cancel_right₀ _ (pow_ne_zero m ht_ne)], Finset.sum_div]; congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hlt := Finset.mem_range.mp hj
          symm
          rw [div_eq_mul_inv, ← inv_pow, show (t : ℂ)⁻¹ ^ m = (t : ℂ)⁻¹ ^ j * (t : ℂ)⁻¹ ^ (m - j) by
            rw [← pow_add, Nat.add_sub_of_le hlt.le], mul_pow]
          calc
            p j * ((t : ℂ) ^ j * u ^ j) * ((t : ℂ)⁻¹ ^ j * (t : ℂ)⁻¹ ^ (m - j))
              = p j * u ^ j * ((t : ℂ)⁻¹ ^ (m - j)) * ((t : ℂ) ^ j * (t : ℂ)⁻¹ ^ j) := by ring
            _ = _ := by rw [← mul_pow, mul_inv_cancel₀ ht_ne, one_pow, mul_one]
        exact (mul_eq_zero.mp (tendsto_nhds_unique hrhs hdiv0)).resolve_right (pow_ne_zero m hu)
    have htend' : Filter.Tendsto
        (fun t : ℝ ↦ ∑ j ∈ Finset.range m, p j * ((t : ℂ) * u) ^ j) atTop (nhds 0) :=
      htend.congr fun t ↦ by rw [Finset.sum_range_succ, hp_top, zero_mul, add_zero]
    intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ihm htend' j hlt
    · exact hp_top

private theorem eq_zero_of_tsum_zpow_neg_eq_zero {c : ℕ → ℂ} {M : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hc : ∀ n : ℕ, ‖c n‖ ≤ M * ((n + 1 : ℕ) : ℝ) ^ N)
    (hsum0 : ∀ z : ℂ, 1 < ‖z‖ → (∑' n : ℕ, c n * z⁻¹ ^ (n + 1)) = 0) :
    ∀ m : ℕ, c m = 0 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hdom_sum : Summable (fun k : ℕ ↦ ‖c (m + 1 + k)‖ * (2⁻¹ : ℝ) ^ k) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((summable_succ_pow_mul_geom N (q := 2⁻¹) (by norm_num) (by norm_num)).mul_left
          (M * ((m + 2 : ℕ) : ℝ) ^ N))
      have hmk : ((m + 1 + k + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith
      exact (mul_le_mul_of_nonneg_right ((hc _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hmk N) hM)) (by positivity)).trans_eq
        (by rw [mul_pow]; ring)
    let B : ℝ := ∑' k : ℕ, ‖c (m + 1 + k)‖ * (2⁻¹ : ℝ) ^ k
    by_contra hcm_ne
    have hcm_pos : 0 < ‖c m‖ := norm_pos_iff.mpr hcm_ne
    let t : ℝ := max 2 (B / ‖c m‖ + 1)
    have ht2 : 2 ≤ t := le_max_left _ _
    have ht_gt : B / ‖c m‖ < t := by linarith [le_max_right 2 (B / ‖c m‖ + 1)]
    have ht_pos : 0 < t := by linarith
    let z : ℂ := (t : ℂ)
    have hz1 : 1 < ‖z‖ := by rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; linarith
    have hz_ne : z ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hz_inv : ‖z⁻¹‖ ≤ 2⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact inv_anti₀ zero_lt_two ht2
    have hterm_le : ∀ k : ℕ, ‖c (m + 1 + k) * z⁻¹ ^ k‖ ≤ ‖c (m + 1 + k)‖ * (2⁻¹ : ℝ) ^ k :=
      fun k ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_inv k) (norm_nonneg _)
    have hsum_all : Summable (fun n : ℕ ↦ c n * z⁻¹ ^ (n + 1)) :=
      (summable_nat_add_iff (m + 1)).mp <|
        Summable.of_norm_bounded (hdom_sum.mul_left (‖z⁻¹‖ ^ (m + 2))) fun k ↦ by
          rw [norm_mul, norm_pow, show k + (m + 1) = m + 1 + k by omega,
            show m + 1 + k + 1 = (m + 2) + k by omega, pow_add]
          exact (by ring : ‖c (m + 1 + k)‖ * (‖z⁻¹‖ ^ (m + 2) * ‖z⁻¹‖ ^ k) =
            ‖z⁻¹‖ ^ (m + 2) * (‖c (m + 1 + k)‖ * ‖z⁻¹‖ ^ k)).le.trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hz_inv k) (norm_nonneg _)) (by positivity))
    have hsplit := hsum_all.sum_add_tsum_nat_add (m + 1)
    rw [hsum0 z hz1, Finset.sum_range_succ,
      Finset.sum_eq_zero fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj), zero_mul], zero_add,
      show (∑' k : ℕ, c (k + (m + 1)) * z⁻¹ ^ (k + (m + 1) + 1)) =
        z⁻¹ ^ (m + 2) * ∑' k : ℕ, c (m + 1 + k) * z⁻¹ ^ k by
        rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
        rw [show k + (m + 1) = m + 1 + k by omega, show m + 1 + k + 1 = (m + 2) + k by omega,
          pow_add]; ring] at hsplit
    have hcm_eq : c m = - (z⁻¹ * ∑' k : ℕ, c (m + 1 + k) * z⁻¹ ^ k) := by
      have hmul := congr_arg (fun w : ℂ ↦ z ^ (m + 1) * w) hsplit
      simp only [mul_zero, mul_add] at hmul
      rw [show z ^ (m + 1) * (c m * z⁻¹ ^ (m + 1)) = c m by
        rw [mul_comm (c m), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, one_mul],
        ← mul_assoc (z ^ (m + 1)), show z ^ (m + 1) * z⁻¹ ^ (m + 2) = z⁻¹ by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ z⁻¹ (m + 1), ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hz_ne, one_pow, one_mul]] at hmul; linear_combination hmul
    have hts := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom_sum
    have hcm_le : ‖c m‖ ≤ B / t := by
      rw [hcm_eq, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hts).trans
        (Summable.tsum_le_tsum hterm_le hts hdom_sum)) (by positivity)
    nlinarith [(div_lt_iff₀ hcm_pos).mp ht_gt, (le_div_iff₀ ht_pos).mp hcm_le]

private theorem differentiableOn_and_iteratedDeriv_H_in {c : ℕ → ℂ} {N : ℕ}
    (hhIn_sum : Summable (fun k : ℕ ↦ ‖- (c (k + 1) / risingProd k (N + 2))‖)) :
    let hInCoef : ℕ → ℂ := fun k ↦ - (c (k + 1) / risingProd k (N + 2))
    let H_in : ℂ → ℂ := fun z ↦ ∑' k : ℕ, hInCoef k * z ^ (k + (N + 2))
    DifferentiableOn ℂ H_in (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        iteratedDeriv (N + 2) H_in z = ∑' k : ℕ, (- c (k + 1)) * z ^ k := by
  intro hInCoef H_in; let B_in : ℝ := ∑' k : ℕ, ‖hInCoef k‖
  have hstep : ∀ (R₁ : ℝ), 0 < R₁ → R₁ < 1 → ∀ m ≤ N + 2,
      DifferentiableOn ℂ (fun w ↦ ∑' k : ℕ, hInCoef k *
        ((Nat.descFactorial (k + (N + 2)) m : ℕ) : ℂ) * w ^ (k + (N + 2) - m))
        (Metric.ball 0 R₁) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R₁, iteratedDeriv m H_in z = ∑' k : ℕ, hInCoef k *
        ((Nat.descFactorial (k + (N + 2)) m : ℕ) : ℂ) * z ^ (k + (N + 2) - m) := by
    intro R₁ hR₁0 hR₁1
    have hmaj : ∀ m ≤ N + 2, ∃ u : ℕ → ℝ, Summable u ∧ ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R₁,
        ‖hInCoef k * ((Nat.descFactorial (k + (N + 2)) m : ℕ) : ℂ) *
          w ^ (k + (N + 2) - m)‖ ≤ u k := fun m hm ↦ by
      refine ⟨fun k ↦ (B_in * ((N + 3 : ℕ) : ℝ) ^ m * R₁ ^ (N + 2 - m)) *
        (((k + 1 : ℕ) : ℝ) ^ m * R₁ ^ k),
        (summable_succ_pow_mul_geom m hR₁0.le hR₁1).mul_left _, fun k w hw ↦ ?_⟩
      have hwR : ‖w‖ ≤ R₁ := by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le
      have hk_le : ‖hInCoef k‖ ≤ B_in := hhIn_sum.le_tsum k fun _ _ ↦ norm_nonneg _
      have hdesc_nat : Nat.descFactorial (k + (N + 2)) m ≤ (k + (N + 2)) ^ m := by
        clear * -; induction m with
        | zero => simp
        | succ s ih =>
          rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le _ _) ih
      have hkN : ((k + (N + 2) : ℕ) : ℝ) ≤ ((N + 3 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith
      have hdesc : ((Nat.descFactorial (k + (N + 2)) m : ℕ) : ℝ) ≤
          (((N + 3 : ℕ) : ℝ) ^ m) * (((k + 1 : ℕ) : ℝ) ^ m) :=
        (by exact_mod_cast hdesc_nat : _ ≤ ((k + (N + 2) : ℕ) : ℝ) ^ m).trans
          ((pow_le_pow_left₀ (Nat.cast_nonneg _) hkN m).trans_eq (mul_pow _ _ _))
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow,
        show k + (N + 2) - m = k + (N + 2 - m) by omega]
      exact (mul_le_mul (mul_le_mul hk_le hdesc (Nat.cast_nonneg _)
        (tsum_nonneg fun _ ↦ norm_nonneg _))
        (pow_le_pow_left₀ (norm_nonneg _) hwR _) (by positivity) (by positivity)).trans_eq
        (by rw [pow_add]; ring)
    intro m hm; refine ⟨?_, ?_⟩
    · obtain ⟨u, hu_s, hu_le⟩ := hmaj m hm
      exact Complex.differentiableOn_tsum_of_summable_norm hu_s
        (fun k ↦ ((differentiable_pow _).const_mul _).differentiableOn) Metric.isOpen_ball hu_le
    · induction m with
      | zero => intro z _; simp [iteratedDeriv_zero, H_in]
      | succ s ihs =>
        intro z hz; have hs_le : s ≤ N + 2 := by omega
        have heq : iteratedDeriv s H_in =ᶠ[nhds z] _ :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) (ihs hs_le)
        rw [iteratedDeriv_succ, heq.deriv_eq]
        obtain ⟨u, hu_s, hu_le⟩ := hmaj s hs_le
        rw [← (Complex.hasSum_deriv_of_summable_norm hu_s
          (fun k ↦ ((differentiable_pow _).const_mul _).differentiableOn)
          Metric.isOpen_ball hu_le hz).tsum_eq]
        refine tsum_congr fun k ↦ ?_
        rw [((hasDerivAt_pow (k + (N + 2) - s) z).const_mul _).deriv,
          show k + (N + 2) - s - 1 = k + (N + 2) - (s + 1) by omega,
          Nat.descFactorial_succ (k + (N + 2)) s, Nat.cast_mul]; ring
  have hloc : ∀ z₀ ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ H_in z₀ ∧
      iteratedDeriv (N + 2) H_in z₀ = ∑' k : ℕ, (- c (k + 1)) * z₀ ^ k := fun z₀ hz₀ ↦ by
    have hz₀_lt : ‖z₀‖ < 1 := by simpa using hz₀
    let R₁ : ℝ := (‖z₀‖ + 1) / 2
    have hR₁0 : 0 < R₁ := by dsimp [R₁]; linarith [norm_nonneg z₀]
    have hR₁1 : R₁ < 1 := by dsimp [R₁]; linarith
    have hz₀_R₁ : z₀ ∈ Metric.ball (0 : ℂ) R₁ := by
      simp only [Metric.mem_ball, dist_zero_right, R₁]; linarith
    have hs0 := (hstep R₁ hR₁0 hR₁1 0 (Nat.zero_le _)).1
    rw [show (fun w ↦ ∑' k : ℕ, hInCoef k *
      ((Nat.descFactorial (k + (N + 2)) 0 : ℕ) : ℂ) * w ^ (k + (N + 2) - 0)) = H_in by
      ext w; simp [H_in]] at hs0
    refine ⟨hs0.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀_R₁), ?_⟩
    rw [(hstep R₁ hR₁0 hR₁1 (N + 2) le_rfl).2 z₀ hz₀_R₁]; refine tsum_congr fun k ↦ ?_
    rw [descFactorial_add_eq_risingProd k (N + 2), Nat.add_sub_cancel]
    dsimp [hInCoef]; rw [neg_mul, div_mul_cancel₀ _ (risingProd_ne_zero k (N + 2))]
  exact ⟨fun z hz ↦ (hloc z hz).1.differentiableWithinAt, fun z hz ↦ (hloc z hz).2⟩

section FixedOperator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private theorem laurent_antideriv_at_one {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1})
    (x : X) (φ : X →L[ℂ] ℂ) (N : ℕ)
    (hd_init : ∀ k < N + 2, φ (((A - 1) ^ k + (Ring.inverse A - 1) ^ k) x) = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G ({1}ᶜ) ∧
      (∀ z : ℂ, z ≠ 1 → iteratedDeriv (N + 2) G z =
        φ (resolvent A z x + resolvent (Ring.inverse A) z x)) ∧
      (∀ u : ℂ, ‖u‖ = 1 → Filter.Tendsto (fun t : ℝ ↦ G ((t : ℂ) * u)) atTop (nhds 0)) := by
  let B : X →L[ℂ] X := Ring.inverse A
  have hspecB : spectrum ℂ B = {1} := spectrum_inverse_eq_singleton_one hspec
  let d : ℕ → ℂ := fun k ↦ φ (((A - 1) ^ k + (B - 1) ^ k) x)
  let evalφx : (X →L[ℂ] X) →L[ℂ] ℂ := φ.comp (_root_.ContinuousLinearMap.apply ℂ X x)
  let gCoef : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ (N + 2) * (d (k + (N + 2)) / risingProd k (N + 2))
  let G : ℂ → ℂ := fun z ↦ ∑' k : ℕ, gCoef k * (z - 1)⁻¹ ^ (k + 1)
  have hgCoef_geom : ∀ r : ℝ, 0 < r → ∃ C_r : ℝ, 0 ≤ C_r ∧ ∀ k : ℕ, ‖gCoef k‖ ≤ C_r * r ^ k := by
    intro r hr
    obtain ⟨CA, hCA0, hCA⟩ := PaperLib.NormedRing.exists_norm_pow_le_of_spectralRadius_lt (A - 1) hr
      (by rw [spectralRadius_sub_one_eq_zero hspec.subset]; exact ENNReal.ofReal_pos.mpr hr)
    obtain ⟨CB, hCB0, hCB⟩ := PaperLib.NormedRing.exists_norm_pow_le_of_spectralRadius_lt (B - 1) hr
      (by rw [spectralRadius_sub_one_eq_zero hspecB.subset]; exact ENNReal.ofReal_pos.mpr hr)
    refine ⟨‖φ‖ * (CA + CB) * ‖x‖ * r ^ (N + 2), by positivity, fun k ↦ ?_⟩
    have hris1 : (1 : ℝ) ≤ ‖risingProd k (N + 2)‖ := by
      have hk1 : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg k (α := ℝ)]
      exact (one_le_mul_of_one_le_of_one_le (by nlinarith : (1 : ℝ) ≤ (k + 1 : ℝ) * (k + 2 : ℝ))
        (one_le_pow₀ hk1)).trans (norm_risingProd_ge k N)
    have hg : ‖gCoef k‖ ≤ ‖d (k + (N + 2))‖ := by
      dsimp [gCoef]; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div]
      exact div_le_self (norm_nonneg _) hris1
    refine hg.trans ?_; dsimp [d]
    calc
      ‖φ (((A - 1) ^ (k + (N + 2)) + (B - 1) ^ (k + (N + 2))) x)‖
        ≤ ‖φ‖ * ((‖(A - 1) ^ (k + (N + 2))‖ + ‖(B - 1) ^ (k + (N + 2))‖) * ‖x‖) := by
          refine (le_opNorm φ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [add_apply]
          exact (norm_add_le _ _).trans
            ((add_le_add (le_opNorm _ x) (le_opNorm _ x)).trans_eq (by ring))
      _ ≤ ‖φ‖ * ((CA * r ^ (k + (N + 2)) + CB * r ^ (k + (N + 2))) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (add_le_add (hCA _) (hCB _)) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖φ‖ * (CA + CB) * ‖x‖ * r ^ (N + 2) * r ^ k := by rw [pow_add]; ring
  obtain ⟨hdiff_pos, hder_pos⟩ := antideriv_laurent_diff_and_deriv (b := d) (c := 1) (r₀ := 0)
    le_rfl hd_init fun r hr ↦ by obtain ⟨Cr, _, hCr⟩ := hgCoef_geom r hr; exact ⟨Cr, hCr⟩
  have hdom : {w : ℂ | (0 : ℝ) < ‖w - 1‖} = ({1}ᶜ : Set ℂ) := by ext w; simp [sub_eq_zero]
  refine ⟨G, hdom ▸ hdiff_pos, fun z hz ↦ hder_pos z (by simpa [sub_eq_zero] using hz) ?_, ?_⟩
  · exact (evalφx.hasSum ((hasSum_resolvent_laurent_at_one hspec.subset hz).add
      (hasSum_resolvent_laurent_at_one hspecB.subset hz))).congr_fun fun n ↦ by
        dsimp [evalφx, d]; rw [← smul_add, smul_apply, map_smul, smul_eq_mul, mul_comm]
  · intro u hu_norm
    obtain ⟨CG, hCG0, hCG⟩ := hgCoef_geom (2⁻¹) (by norm_num)
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 * CG / (t - 1))
      (Filter.eventually_atTop.mpr ⟨3, fun t ht ↦ ?_⟩) ?_
    · have htu : t - 1 ≤ ‖(t : ℂ) * u - 1‖ := by
        have h := norm_sub_norm_le ((t : ℂ) * u) 1
        rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hu_norm, mul_one,
          norm_one] at h
      have hinv1 : ‖((t : ℂ) * u - 1)⁻¹‖ ≤ (t - 1)⁻¹ := by
        rw [norm_inv]; exact inv_anti₀ (by linarith) htu
      have hinv2 : ‖((t : ℂ) * u - 1)⁻¹‖ ≤ 2⁻¹ := hinv1.trans (inv_anti₀ zero_lt_two (by linarith))
      have hterm : ∀ k : ℕ, ‖gCoef k * ((t : ℂ) * u - 1)⁻¹ ^ (k + 1)‖ ≤
          (CG / (t - 1)) * (4⁻¹ : ℝ) ^ k := fun k ↦ by
        rw [norm_mul, norm_pow, pow_succ]
        refine (mul_le_mul (hCG k) (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hinv2 k) hinv1
          (norm_nonneg _) (by positivity)) (by positivity)
          (mul_nonneg hCG0 (by positivity))).trans_eq ?_
        rw [div_eq_mul_inv, show CG * (2⁻¹ : ℝ) ^ k * ((2⁻¹ : ℝ) ^ k * (t - 1)⁻¹) =
          CG * (t - 1)⁻¹ * ((2⁻¹ : ℝ) * 2⁻¹) ^ k by rw [mul_pow]; ring]; norm_num
      have hmaj_s : Summable (fun k : ℕ ↦ (CG / (t - 1)) * (4⁻¹ : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hts := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj_s
      refine ((norm_tsum_le_tsum_norm hts).trans (Summable.tsum_le_tsum hterm hts hmaj_s)).trans ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      exact (mul_le_mul_of_nonneg_left (by norm_num : (1 - (4⁻¹ : ℝ))⁻¹ ≤ (2 : ℝ))
        (div_nonneg hCG0 (by linarith))).trans_eq (by ring)
    · exact ((by simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_id.atTop_add tendsto_const_nhds)).const_mul (2 * CG) :
        Filter.Tendsto (fun t : ℝ ↦ (2 * CG) * (t + -1)⁻¹) atTop (nhds 0))).congr fun t ↦ by ring

private theorem laurent_antideriv_eq_exterior {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1})
    {x : X} {φ : X →L[ℂ] ℂ} {N : ℕ} {M_c : ℝ} (hMc : 0 < M_c)
    (hc_le : ∀ k : ℕ, ‖φ ((A ^ k + Ring.inverse A ^ k) x)‖ ≤ M_c * ((k + 1 : ℕ) : ℝ) ^ N)
    (hinit : ∀ k < N + 2, φ ((A ^ k + Ring.inverse A ^ k) x) = 0)
    {G : ℂ → ℂ} (hG_diff : DifferentiableOn ℂ G ({1}ᶜ))
    (hG_deriv : ∀ z : ℂ, z ≠ 1 → iteratedDeriv (N + 2) G z =
      φ (resolvent A z x + resolvent (Ring.inverse A) z x))
    (hG_ray : ∀ u : ℂ, ‖u‖ = 1 → Filter.Tendsto (fun t : ℝ ↦ G ((t : ℂ) * u)) atTop (nhds 0)) :
    ∃ B_out : ℝ, 0 ≤ B_out ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖G z‖ ≤ B_out * ‖z‖⁻¹ := by
  let B : X →L[ℂ] X := Ring.inverse A
  have hspecB : spectrum ℂ B = {1} := spectrum_inverse_eq_singleton_one hspec
  let c : ℕ → ℂ := fun k ↦ φ ((A ^ k + B ^ k) x)
  let evalφx : (X →L[ℂ] X) →L[ℂ] ℂ := φ.comp (_root_.ContinuousLinearMap.apply ℂ X x)
  let hOutCoef : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ (N + 2) * (c (k + (N + 2)) / risingProd k (N + 2))
  let H_out : ℂ → ℂ := fun z ↦ ∑' k : ℕ, hOutCoef k * (z - 0)⁻¹ ^ (k + 1)
  have hhOut_sum : Summable (fun k : ℕ ↦ ‖hOutCoef k‖) := by
    refine (summable_div_risingProd (b := fun k ↦ c (k + (N + 2)))
      (K := M_c * ((N + 3 : ℕ) : ℝ) ^ N) (by positivity) fun k ↦ ?_).congr fun k ↦ by
      dsimp [hOutCoef]; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hkN : ((k + (N + 2) + 1 : ℕ) : ℝ) ≤ ((N + 3 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact (hc_le _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hkN N) hMc.le).trans_eq (by rw [mul_pow]; ring))
  let B_out : ℝ := ∑' k : ℕ, ‖hOutCoef k‖
  have hB_nn : 0 ≤ B_out := tsum_nonneg fun _ ↦ norm_nonneg _
  have hH_out_norm : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖H_out z‖ ≤ B_out * ‖z‖⁻¹ := fun z hz ↦ by
    have hterm : ∀ k : ℕ, ‖hOutCoef k * (z - 0)⁻¹ ^ (k + 1)‖ ≤ ‖hOutCoef k‖ * ‖z‖⁻¹ := fun k ↦ by
      rw [sub_zero, norm_mul, norm_pow, pow_succ, norm_inv]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hz)) (by positivity))
        (norm_nonneg _)).trans_eq (by ring)
    have hts := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hhOut_sum.mul_right _)
    exact (norm_tsum_le_tsum_norm hts).trans
      ((Summable.tsum_le_tsum hterm hts (hhOut_sum.mul_right _)).trans_eq tsum_mul_right)
  obtain ⟨hH_diff_raw, hH_der_raw⟩ := antideriv_laurent_diff_and_deriv (b := c) (c := 0) (r₀ := 1)
    zero_le_one hinit fun r hr ↦ ⟨B_out, fun k ↦
      (hhOut_sum.le_tsum k fun _ _ ↦ norm_nonneg _).trans ((mul_one B_out).symm.le.trans
        (mul_le_mul_of_nonneg_left (one_le_pow₀ hr.le) hB_nn))⟩
  have hdom0 : {w : ℂ | (1 : ℝ) < ‖w - 0‖} = {w : ℂ | 1 < ‖w‖} := by ext w; simp
  have hH_diff : DifferentiableOn ℂ H_out {w : ℂ | 1 < ‖w‖} := hdom0 ▸ hH_diff_raw
  have hH_der : ∀ z : ℂ, 1 < ‖z‖ →
      iteratedDeriv (N + 2) H_out z = φ (resolvent A z x + resolvent B z x) := fun z hz ↦
    hH_der_raw z (by simpa using hz) <|
      (evalφx.hasSum ((hasSum_resolvent_laurent_at_infty hspec.subset hz).add
        (hasSum_resolvent_laurent_at_infty hspecB.subset hz))).congr_fun fun n ↦ by
          dsimp [evalφx, c]; rw [sub_zero, ← smul_add, smul_apply, map_smul, smul_eq_mul, mul_comm]
  refine ⟨B_out, hB_nn, fun z₀ hz₀ ↦ ?_⟩
  have hz₀_pos : 0 < ‖z₀‖ := by linarith
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz₀; linarith
  let u : ℂ := z₀ / (‖z₀‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz₀_pos.le,
      div_self hz₀_pos.ne']
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  let U_u : Set ℂ := {w : ℂ | 1 < (w * u⁻¹).re}
  have hUu_sub : U_u ⊆ {w : ℂ | 1 < ‖w‖} := fun w hw ↦ by
    have hre : (w * u⁻¹).re ≤ ‖w * u⁻¹‖ := Complex.re_le_norm _
    rw [norm_mul, norm_inv, hu_norm, inv_one, mul_one] at hre; exact lt_of_lt_of_le hw hre
  have hUu_not1 : U_u ⊆ ({1}ᶜ : Set ℂ) := fun w hw h1 ↦ by
    have h := hUu_sub hw; change 1 < ‖w‖ at h
    rw [Set.mem_singleton_iff.mp h1, norm_one] at h; linarith
  have hUu_open : IsOpen U_u :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))
  have hUu_conv : Convex ℝ U_u := (convex_Ioi (1 : ℝ)).linear_preimage
    { toFun := fun w ↦ (w * u⁻¹).re, map_add' := fun a b ↦ by rw [add_mul, Complex.add_re],
      map_smul' := fun r a ↦ by simp [Complex.real_smul, mul_assoc] }
  have hz₀_in : z₀ ∈ U_u := by
    change 1 < (z₀ * u⁻¹).re
    rw [show z₀ * u⁻¹ = (‖z₀‖ : ℂ) by dsimp [u]; rw [inv_div, mul_div_cancel₀ _ hz₀_ne],
      Complex.ofReal_re]; exact hz₀
  have hlin := iteratedDeriv_sub_on_open hUu_open (hG_diff.mono hUu_not1)
    (hH_diff.mono hUu_sub) (N + 2)
  obtain ⟨p, hp⟩ := eq_polynomial_on_convex_of_iteratedDeriv_eq_zero hUu_open hUu_conv
    ((hG_diff.mono hUu_not1).sub (hH_diff.mono hUu_sub))
    (fun w hw ↦ by rw [hlin w hw, hG_deriv w (hUu_not1 hw), hH_der w (hUu_sub hw), sub_self])
  have hH_ray : Filter.Tendsto (fun t : ℝ ↦ H_out ((t : ℂ) * u)) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ B_out * t⁻¹)
      (Filter.eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩)
      (by simpa using tendsto_inv_atTop_zero.const_mul B_out)
    have htn : ‖(t : ℂ) * u‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
    have hb := hH_out_norm ((t : ℂ) * u) (by rw [htn]; linarith); rwa [htn] at hb
  have hsub_ray : Filter.Tendsto (fun t : ℝ ↦ G ((t : ℂ) * u) - H_out ((t : ℂ) * u))
      atTop (nhds 0) := by simpa using (hG_ray u hu_norm).sub hH_ray
  have hpoly0 : ∀ j < N + 2, p j = 0 := poly_eq_zero_of_tendsto_ray hu_ne <|
    hsub_ray.congr' <| by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with t ht
      refine hp _ ?_; change 1 < (((t : ℂ) * u) * u⁻¹).re
      rw [mul_assoc, mul_inv_cancel₀ hu_ne, mul_one, Complex.ofReal_re]; linarith
  have hdiff0 := hp z₀ hz₀_in
  rw [Finset.sum_eq_zero fun j hj ↦ by rw [hpoly0 j (Finset.mem_range.mp hj), zero_mul]] at hdiff0
  rw [show G z₀ = H_out z₀ from sub_eq_zero.mp (by simpa using hdiff0)]
  exact hH_out_norm z₀ hz₀.le

private theorem laurent_antideriv_norm_le_unitDisk {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1})
    {x : X} {φ : X →L[ℂ] ℂ} {N : ℕ} {M_c : ℝ} (hMc : 0 < M_c)
    (hc_le : ∀ k : ℕ, ‖φ ((A ^ k + Ring.inverse A ^ k) x)‖ ≤ M_c * ((k + 1 : ℕ) : ℝ) ^ N)
    {G : ℂ → ℂ} (hG_diff : DifferentiableOn ℂ G ({1}ᶜ))
    (hG_deriv : ∀ z : ℂ, z ≠ 1 → iteratedDeriv (N + 2) G z =
      φ (resolvent A z x + resolvent (Ring.inverse A) z x)) :
    ∃ B_in : ℝ, 0 ≤ B_in ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G z‖ ≤ B_in := by
  let B : X →L[ℂ] X := Ring.inverse A
  have hspecB : spectrum ℂ B = {1} := spectrum_inverse_eq_singleton_one hspec
  let c : ℕ → ℂ := fun k ↦ φ ((A ^ k + B ^ k) x)
  let evalφx : (X →L[ℂ] X) →L[ℂ] ℂ := φ.comp (_root_.ContinuousLinearMap.apply ℂ X x)
  let hInCoef : ℕ → ℂ := fun k ↦ - (c (k + 1) / risingProd k (N + 2))
  let H_in : ℂ → ℂ := fun z ↦ ∑' k : ℕ, hInCoef k * z ^ (k + (N + 2))
  have hhIn_sum : Summable (fun k : ℕ ↦ ‖hInCoef k‖) := by
    refine (summable_div_risingProd (b := fun k ↦ c (k + 1))
      (K := M_c * (2 : ℝ) ^ N) (by positivity) fun k ↦ ?_).congr fun k ↦ by
      dsimp [hInCoef]; rw [norm_neg]
    have hk2 : ((k + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (hc_le _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hk2 N) hMc.le).trans_eq (by rw [mul_pow]; ring))
  let C_in : ℝ := ∑' k : ℕ, ‖hInCoef k‖
  have hH_in_norm : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖H_in z‖ ≤ C_in := fun z hz ↦ by
    have hterm : ∀ k : ℕ, ‖hInCoef k * z ^ (k + (N + 2))‖ ≤ ‖hInCoef k‖ := fun k ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    have hts := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hhIn_sum
    exact (norm_tsum_le_tsum_norm hts).trans (Summable.tsum_le_tsum hterm hts hhIn_sum)
  obtain ⟨hH_in_diff, hH_in_deriv_raw⟩ := differentiableOn_and_iteratedDeriv_H_in hhIn_sum
  have hH_in_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv (N + 2) H_in z = φ (resolvent A z x + resolvent B z x) := fun z hz ↦ by
    have hz_lt : ‖z‖ < 1 := by simpa using hz
    rw [hH_in_deriv_raw z hz]
    have hinvB : Ring.inverse B = A := by
      obtain ⟨u, rfl⟩ := isUnit_of_spectrum_eq_singleton_one hspec; simp [B]
    have hB_res : HasSum (fun k : ℕ ↦ - (z ^ k • A ^ (k + 1))) (resolvent B z) := by
      simpa [hinvB] using hasSum_resolvent_power_series_unitDisk hspecB hz_lt
    have hm := evalφx.hasSum ((hasSum_resolvent_power_series_unitDisk hspec hz_lt).add hB_res)
    exact (hm.congr_fun fun k ↦ by
      dsimp [evalφx, c, B]
      rw [add_apply, add_apply, neg_apply, neg_apply, smul_apply, smul_apply,
        map_add, map_add, map_neg, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring).tsum_eq
  have hball_not1 : Metric.ball (0 : ℂ) 1 ⊆ ({1}ᶜ : Set ℂ) := fun w hw h1 ↦ by
    rw [Set.mem_singleton_iff.mp h1] at hw; simp at hw
  have hlin_in := iteratedDeriv_sub_on_open Metric.isOpen_ball
    (hG_diff.mono hball_not1) hH_in_diff (N + 2)
  obtain ⟨q, hq⟩ := eq_polynomial_on_convex_of_iteratedDeriv_eq_zero Metric.isOpen_ball
    (convex_ball 0 1) ((hG_diff.mono hball_not1).sub hH_in_diff)
    (fun w hw ↦ by rw [hlin_in w hw, hG_deriv w (hball_not1 hw), hH_in_deriv w hw, sub_self])
  let B_poly : ℝ := ∑ j ∈ Finset.range (N + 2), ‖q j‖
  have hC_nn : 0 ≤ C_in := tsum_nonneg fun _ ↦ norm_nonneg _
  have hP_nn : 0 ≤ B_poly := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨B_poly + C_in, by linarith, fun w hw ↦ ?_⟩
  have hw_le1 : ‖w‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le
  rw [show G w = (∑ j ∈ Finset.range (N + 2), q j * w ^ j) + H_in w by
    have hc := hq w hw; simp only [Pi.sub_apply] at hc; linear_combination hc]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hH_in_norm w hw_le1))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw_le1))

/-- Core complex-analytic annihilation theorem: on a complex Banach space $X$, if
$\sigma(A) = \{1\}$, $\|(A^k + A^{-k}) x\| = O(k^N)$ as $k \to \infty$, and $\varphi \in X^*$
vanishes on $(A^k + A^{-k}) x$ for all $0 \le k < N + 2$, then $\varphi((A^k + A^{-k}) x) = 0$ for
every $k \in \mathbb{N}$. -/
theorem dual_apply_symm_pow_eq_zero_of_lt_succ_succ {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1})
    {x : X} {N : ℕ}
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N))
    (φ : X →L[ℂ] ℂ)
    (hinit : ∀ k : ℕ, k < N + 2 → φ ((A ^ k + Ring.inverse A ^ k) x) = 0) :
    ∀ k : ℕ, φ ((A ^ k + Ring.inverse A ^ k) x) = 0 := by
  let B : X →L[ℂ] X := Ring.inverse A
  have hspecB : spectrum ℂ B = {1} := spectrum_inverse_eq_singleton_one hspec
  let c : ℕ → ℂ := fun k ↦ φ ((A ^ k + B ^ k) x)
  have hd_init : ∀ k < N + 2, φ (((A - 1) ^ k + (B - 1) ^ k) x) = 0 := fun k hk ↦ by
    have hbin : ∀ T : X →L[ℂ] X, (T - 1) ^ k = ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (k - j) * (Nat.choose k j : ℂ)) • T ^ j := fun T ↦ by
      rw [show T - 1 = T + (-1 : ℂ) • (1 : X →L[ℂ] X) by simp [sub_eq_add_neg],
        ((Commute.one_right T).smul_right (-1 : ℂ)).add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnat : ((Nat.choose k j : ℕ) : X →L[ℂ] X) = (Nat.choose k j : ℂ) • 1 := by
        ext v; simp [Nat.cast_smul_eq_nsmul]
      rw [smul_pow, one_pow, mul_smul_comm, mul_one, hnat, mul_smul_comm, mul_one,
        smul_smul, mul_comm]
    rw [hbin A, hbin B, ← Finset.sum_add_distrib, sum_apply, map_sum]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [← smul_add, smul_apply, map_smul,
        hinit j (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk), smul_zero]
  obtain ⟨M₀, hM₀_pos, hM₀⟩ :=
    (isBigO_pow_atTop_iff_forall_one_le (fun _ ↦ norm_nonneg _) N).mp hO
  let M_c : ℝ := ‖φ‖ * (‖(A ^ 0 + B ^ 0) x‖ + M₀) + 1
  have hMc_pos : 0 < M_c := by positivity
  have hc_le : ∀ k : ℕ, ‖c k‖ ≤ M_c * ((k + 1 : ℕ) : ℝ) ^ N := fun k ↦ by
    have hφ : ‖c k‖ ≤ ‖φ‖ * ‖(A ^ k + B ^ k) x‖ := le_opNorm φ _
    by_cases hk0 : k = 0
    · subst hk0; simp only [zero_add, Nat.cast_one, one_pow, mul_one]
      nlinarith [norm_nonneg φ, hM₀_pos.le]
    · have hpow : (k : ℝ) ^ N ≤ ((k + 1 : ℕ) : ℝ) ^ N :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ k) N
      have hcoef : ‖φ‖ * M₀ ≤ M_c := by
        dsimp [M_c]; nlinarith [norm_nonneg φ, norm_nonneg ((A ^ 0 + B ^ 0) x)]
      exact hφ.trans ((mul_le_mul_of_nonneg_left ((hM₀ k (Nat.pos_of_ne_zero hk0)).trans
        (mul_le_mul_of_nonneg_left hpow hM₀_pos.le)) (norm_nonneg _)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef (by positivity)))
  obtain ⟨G, hG_diff, hG_deriv, hG_ray⟩ := laurent_antideriv_at_one hspec x φ N hd_init
  obtain ⟨B_out, hB_out_nn, hG_out⟩ :=
    laurent_antideriv_eq_exterior hspec hMc_pos hc_le hinit hG_diff hG_deriv hG_ray
  obtain ⟨B_in, _, hG_in⟩ := laurent_antideriv_norm_le_unitDisk hspec hMc_pos hc_le hG_diff hG_deriv
  let B_all : ℝ := max B_in B_out
  have hinv_n2 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ)) atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp; push_cast; ring
  have hG_bounded : ∀ z : ℂ, z ≠ 1 → ‖G z‖ ≤ B_all := fun z hz ↦ by
    by_cases hz_gt1 : 1 < ‖z‖
    · exact ((hG_out z hz_gt1).trans (mul_le_of_le_one_right hB_out_nn
        (inv_le_one_of_one_le₀ hz_gt1.le))).trans (le_max_right _ _)
    · by_cases hz_lt1 : ‖z‖ < 1
      · exact (hG_in z (by simpa using hz_lt1)).trans (le_max_left _ _)
      · have hz_eq1 : ‖z‖ = 1 := le_antisymm (not_lt.mp hz_gt1) (not_lt.mp hz_lt1)
        let seq : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * z
        have hseq_t : Filter.Tendsto seq atTop (nhds z) := by
          simpa using ((Complex.continuous_ofReal.tendsto 1).comp
            (by simpa using tendsto_const_nhds.sub hinv_n2)).mul_const z
        refine le_of_tendsto (((hG_diff.differentiableAt
          (isOpen_compl_singleton.mem_nhds hz)).continuousAt).tendsto.comp hseq_t).norm
          (Filter.Eventually.of_forall fun n ↦ (hG_in (seq n) ?_).trans (le_max_left _ _))
        have hr_nn : 0 ≤ (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
          linarith [div_le_one_of_le₀ (by push_cast; linarith : (1 : ℝ) ≤ (n + 2 : ℕ))
            (by positivity)]
        simp only [seq, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_nn, hz_eq1, mul_one]
        linarith [show (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) by positivity]
  let G_ext : ℂ → ℂ := Function.update G 1 ((nhdsWithin (1 : ℂ) ({1}ᶜ)).limUnder G)
  have hG_littleO : (fun z : ℂ ↦ G z - G 1) =o[nhdsWithin (1 : ℂ) ({1}ᶜ)]
      (fun z : ℂ ↦ (z - 1)⁻¹) := by
    rw [Asymptotics.isLittleO_iff]; intro ε hε
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 1
      (by positivity : 0 < ε / (B_all + ‖G 1‖ + 1))), self_mem_nhdsWithin] with z hz_d hz_ne
    rw [Metric.mem_ball, Complex.dist_eq] at hz_d
    have hsub_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
    have hb1 : ‖G z - G 1‖ ≤ B_all + ‖G 1‖ + 1 := by
      linarith [(norm_sub_le (G z) (G 1)).trans (add_le_add (hG_bounded z hz_ne) le_rfl)]
    rw [norm_inv]
    exact (hb1.trans_eq (by rw [mul_comm ‖z - 1‖, mul_inv_cancel_right₀ hsub_pos.ne'])).trans
      (mul_le_mul_of_nonneg_right ((lt_div_iff₀ (by positivity)).mp hz_d).le (by positivity))
  have hcompl : ({1}ᶜ : Set ℂ) = Set.univ \ {1} := by ext w; simp
  have hG_ext_diff : Differentiable ℂ G_ext := differentiableOn_univ.mp <|
    Complex.differentiableOn_update_limUnder_of_isLittleO Filter.univ_mem
      (hcompl ▸ hG_diff) (hcompl ▸ hG_littleO)
  have hG_ext_norm : ∀ z : ℂ, ‖G_ext z‖ ≤ max B_all ‖G_ext 1‖ := fun z ↦ by
    by_cases hz1 : z = 1
    · subst hz1; exact le_max_right _ _
    · exact (Function.update_of_ne hz1 _ G ▸ hG_bounded z hz1).trans (le_max_left _ _)
  have hG_ext_const := hG_ext_diff.apply_eq_apply_of_bounded
    (Metric.isBounded_range_iff.mpr ⟨2 * max B_all ‖G_ext 1‖, fun u v ↦ by
      linarith [dist_le_norm_add_norm (G_ext u) (G_ext v), hG_ext_norm u, hG_ext_norm v]⟩)
  have hG_zero_compl : ∀ z : ℂ, z ≠ 1 → G z = 0 := fun z hz ↦ by
    have htend : Filter.Tendsto (fun n : ℕ ↦ G_ext ((n + 2 : ℕ) : ℂ)) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa [mul_one_div] using hinv_n2.const_mul B_out)
      have hn_ne1 : ((n + 2 : ℕ) : ℂ) ≠ 1 := by exact_mod_cast (by omega : n + 2 ≠ 1)
      rw [show G_ext ((n + 2 : ℕ) : ℂ) = G ((n + 2 : ℕ) : ℂ) from Function.update_of_ne hn_ne1 _ G]
      have hb := hG_out ((n + 2 : ℕ) : ℂ)
        (by rw [Complex.norm_natCast]; exact_mod_cast (by omega : 1 < n + 2))
      rw [Complex.norm_natCast] at hb; exact hb.trans_eq (by push_cast; rfl)
    have h0 : G_ext z = 0 := tendsto_nhds_unique
      ((funext fun n : ℕ ↦ hG_ext_const z ((n + 2 : ℕ) : ℂ)) ▸ tendsto_const_nhds) htend
    rwa [show G_ext z = G z from Function.update_of_ne hz _ G] at h0
  let evalφx : (X →L[ℂ] X) →L[ℂ] ℂ := φ.comp (_root_.ContinuousLinearMap.apply ℂ X x)
  refine eq_zero_of_tsum_zpow_neg_eq_zero hMc_pos.le hc_le fun z hz ↦ ?_
  have hz_ne1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; linarith
  have heq0 : G =ᶠ[nhds z] (fun _ : ℂ ↦ (0 : ℂ)) :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hz_ne1) hG_zero_compl
  have hm := evalφx.hasSum ((hasSum_resolvent_laurent_at_infty hspec.subset hz).add
    (hasSum_resolvent_laurent_at_infty hspecB.subset hz))
  exact (hm.congr_fun fun n ↦ by
    dsimp [evalφx, c]; rw [← smul_add, smul_apply, map_smul, smul_eq_mul, mul_comm]).tsum_eq.trans
    (by change φ (resolvent A z x + resolvent B z x) = 0
        rw [← hG_deriv z hz_ne1, heq0.iteratedDeriv_eq]; simp)

end FixedOperator
end ComplexAnalyticCore
end PaperLib.ContinuousLinearMap
