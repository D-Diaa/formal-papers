module

public import Mathlib.MeasureTheory.Function.LpOrder

import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Rubio de Francia Neumann Iteration Algorithm

This module develops the Rubio de Francia Neumann-series majorant `rubioDeFrancia` on the ordered
Banach space `Lp ℝ q μ` (`1 ≤ q`), establishing norm summability, pointwise domination, the
factor-`2` norm estimate, and the invariant $A_1$-type eigen-inequality for positive sublinear
operators.

## Main declarations

* `MeasureTheory.rubioDeFrancia`, `MeasureTheory.rubioDeFrancia_def`: Neumann series majorant
  `∑' k, ((2 * B)⁻¹) ^ k • (S^[k] h)` on `Lp ℝ q μ`.
* `MeasureTheory.summable_norm_rubioDeFrancia`, `MeasureTheory.summable_rubioDeFrancia`: norm and
  Banach-space convergence of the Neumann series.
* `MeasureTheory.le_rubioDeFrancia`, `MeasureTheory.rubioDeFrancia_nonneg`: pointwise domination
  and nonnegativity in `Lp ℝ q μ`.
* `MeasureTheory.norm_rubioDeFrancia_le`: quantitative norm bound
  `‖rubioDeFrancia S B h‖ ≤ 2 * ‖h‖`.
* `MeasureTheory.map_rubioDeFrancia_le`: invariant $A_1$-type eigen-inequality
  `S (rubioDeFrancia S B h) ≤ (2 * B) • rubioDeFrancia S B h`.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

section RubioDeFrancia

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The Rubio de Francia Neumann series majorant on `Lp ℝ q μ`:
`rubioDeFrancia S B h = ∑' k : ℕ, ((2 * B)⁻¹) ^ k • (S^[k] h)`. -/
noncomputable def rubioDeFrancia (S : Lp ℝ q μ → Lp ℝ q μ) (B : ℝ) (h : Lp ℝ q μ) : Lp ℝ q μ :=
  ∑' k : ℕ, ((2 * B)⁻¹) ^ k • (S^[k] h)

theorem rubioDeFrancia_def (S : Lp ℝ q μ → Lp ℝ q μ) (B : ℝ) (h : Lp ℝ q μ) :
    rubioDeFrancia S B h = ∑' k : ℕ, ((2 * B)⁻¹) ^ k • (S^[k] h) :=
  rfl

omit [Fact (1 ≤ q)] in
private lemma rubioDeFrancia_iterate_nonneg_and_norm_le
    {S : Lp ℝ q μ → Lp ℝ q μ} {B : ℝ} (hB : 0 < B)
    (hS_nonneg : ∀ f : Lp ℝ q μ, 0 ≤ f → 0 ≤ S f)
    (hS_norm : ∀ f : Lp ℝ q μ, 0 ≤ f → ‖S f‖ ≤ B * ‖f‖)
    {h : Lp ℝ q μ} (hh : 0 ≤ h) (k : ℕ) :
    0 ≤ S^[k] h ∧ ‖S^[k] h‖ ≤ B ^ k * ‖h‖ := by
  induction k with
  | zero => simp [hh]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨hS_nonneg _ ih.1, (hS_norm _ ih.1).trans
      ((mul_le_mul_of_nonneg_left ih.2 hB.le).trans_eq (by rw [pow_succ', mul_assoc]))⟩

private lemma norm_rubioDeFrancia_term_le
    {S : Lp ℝ q μ → Lp ℝ q μ} {B : ℝ} (hB : 0 < B)
    (hS_nonneg : ∀ f : Lp ℝ q μ, 0 ≤ f → 0 ≤ S f)
    (hS_norm : ∀ f : Lp ℝ q μ, 0 ≤ f → ‖S f‖ ≤ B * ‖f‖)
    {h : Lp ℝ q μ} (hh : 0 ≤ h) (k : ℕ) :
    ‖((2 * B)⁻¹) ^ k • (S^[k] h)‖ ≤ (1 / 2 : ℝ) ^ k * ‖h‖ := by
  have hit := (rubioDeFrancia_iterate_nonneg_and_norm_le hB hS_nonneg hS_norm hh k).2
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ((2 * B)⁻¹) ^ k * ‖S^[k] h‖
    _ ≤ ((2 * B)⁻¹) ^ k * (B ^ k * ‖h‖) := mul_le_mul_of_nonneg_left hit (by positivity)
    _ = (1 / 2 : ℝ) ^ k * (B⁻¹ * B) ^ k * ‖h‖ := by rw [one_div, mul_inv, mul_pow, mul_pow]; ring
    _ = (1 / 2 : ℝ) ^ k * ‖h‖ := by rw [inv_mul_cancel₀ hB.ne', one_pow, mul_one]

/-- Norm summability of the Rubio de Francia Neumann series in `Lp ℝ q μ` (`1 ≤ q`, `0 < B`). -/
theorem summable_norm_rubioDeFrancia
    {S : Lp ℝ q μ → Lp ℝ q μ} {B : ℝ} (hB : 0 < B)
    (hS_nonneg : ∀ f : Lp ℝ q μ, 0 ≤ f → 0 ≤ S f)
    (hS_norm : ∀ f : Lp ℝ q μ, 0 ≤ f → ‖S f‖ ≤ B * ‖f‖)
    {h : Lp ℝ q μ} (hh : 0 ≤ h) :
    Summable (fun k : ℕ ↦ ‖((2 * B)⁻¹) ^ k • (S^[k] h)‖) :=
  (summable_geometric_two.mul_right ‖h‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_rubioDeFrancia_term_le hB hS_nonneg hS_norm hh)

/-- Convergence (`Summable`) of the Rubio de Francia Neumann series in the Banach space `Lp ℝ q μ`
(`1 ≤ q`, `0 < B`). -/
theorem summable_rubioDeFrancia
    {S : Lp ℝ q μ → Lp ℝ q μ} {B : ℝ} (hB : 0 < B)
    (hS_nonneg : ∀ f : Lp ℝ q μ, 0 ≤ f → 0 ≤ S f)
    (hS_norm : ∀ f : Lp ℝ q μ, 0 ≤ f → ‖S f‖ ≤ B * ‖f‖)
    {h : Lp ℝ q μ} (hh : 0 ≤ h) :
    Summable (fun k : ℕ ↦ ((2 * B)⁻¹) ^ k • (S^[k] h)) :=
  (summable_norm_rubioDeFrancia hB hS_nonneg hS_norm hh).of_norm

/-- Pointwise domination `(1)` of the Rubio de Francia algorithm: `h ≤ rubioDeFrancia S B h` in
`Lp ℝ q μ` (`μ`-almost everywhere). -/
theorem le_rubioDeFrancia
    {S : Lp ℝ q μ → Lp ℝ q μ} {B : ℝ} (hB : 0 < B)
    (hS_nonneg : ∀ f : Lp ℝ q μ, 0 ≤ f → 0 ≤ S f)
    (hS_norm : ∀ f : Lp ℝ q μ, 0 ≤ f → ‖S f‖ ≤ B * ‖f‖)
    {h : Lp ℝ q μ} (hh : 0 ≤ h) :
    h ≤ rubioDeFrancia S B h := by
  rw [rubioDeFrancia_def]
  have hsum := (summable_rubioDeFrancia hB hS_nonneg hS_norm hh).hasSum
  have hterm : ∀ k : ℕ, 0 ≤ ((2 * B)⁻¹) ^ k • (S^[k] h) := fun k ↦ smul_nonneg (by positivity)
    (rubioDeFrancia_iterate_nonneg_and_norm_le hB hS_nonneg hS_norm hh k).1
  refine ge_of_tendsto hsum.tendsto_sum_nat (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have h0 : ((2 * B)⁻¹) ^ (0 : ℕ) • (S^[0] h) = h := by simp
  simpa only [h0] using Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_range.mpr hN)

/-- Nonnegativity `0 ≤ rubioDeFrancia S B h` in `Lp ℝ q μ` (`1 ≤ q`, `0 < B`). -/
theorem rubioDeFrancia_nonneg
    {S : Lp ℝ q μ → Lp ℝ q μ} {B : ℝ} (hB : 0 < B)
    (hS_nonneg : ∀ f : Lp ℝ q μ, 0 ≤ f → 0 ≤ S f)
    (hS_norm : ∀ f : Lp ℝ q μ, 0 ≤ f → ‖S f‖ ≤ B * ‖f‖)
    {h : Lp ℝ q μ} (hh : 0 ≤ h) :
    0 ≤ rubioDeFrancia S B h :=
  hh.trans (le_rubioDeFrancia hB hS_nonneg hS_norm hh)

/-- Quantitative `L^q` norm bound `(2)` of the Rubio de Francia algorithm:
`‖rubioDeFrancia S B h‖ ≤ 2 * ‖h‖`. -/
theorem norm_rubioDeFrancia_le
    {S : Lp ℝ q μ → Lp ℝ q μ} {B : ℝ} (hB : 0 < B)
    (hS_nonneg : ∀ f : Lp ℝ q μ, 0 ≤ f → 0 ≤ S f)
    (hS_norm : ∀ f : Lp ℝ q μ, 0 ≤ f → ‖S f‖ ≤ B * ‖f‖)
    {h : Lp ℝ q μ} (hh : 0 ≤ h) :
    ‖rubioDeFrancia S B h‖ ≤ 2 * ‖h‖ := by
  rw [rubioDeFrancia_def]
  calc ‖∑' k : ℕ, ((2 * B)⁻¹) ^ k • (S^[k] h)‖
    _ ≤ ∑' k : ℕ, ‖((2 * B)⁻¹) ^ k • (S^[k] h)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_rubioDeFrancia hB hS_nonneg hS_norm hh)
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖h‖ :=
        (summable_norm_rubioDeFrancia hB hS_nonneg hS_norm hh).tsum_le_tsum
          (norm_rubioDeFrancia_term_le hB hS_nonneg hS_norm hh)
          (summable_geometric_two.mul_right ‖h‖)
    _ = 2 * ‖h‖ := by rw [tsum_mul_right, tsum_geometric_two]

omit [Fact (1 ≤ q)] in
private lemma map_partialSum_rubioDeFrancia_le
    {S : Lp ℝ q μ → Lp ℝ q μ} {B : ℝ} (hB : 0 < B)
    (hS_nonneg : ∀ f : Lp ℝ q μ, 0 ≤ f → 0 ≤ S f)
    (hS_add : ∀ f g : Lp ℝ q μ, 0 ≤ f → 0 ≤ g → S (f + g) ≤ S f + S g)
    (hS_smul : ∀ (c : ℝ) (f : Lp ℝ q μ), 0 ≤ c → 0 ≤ f → S (c • f) = c • S f)
    (hS_norm : ∀ f : Lp ℝ q μ, 0 ≤ f → ‖S f‖ ≤ B * ‖f‖)
    {h : Lp ℝ q μ} (hh : 0 ≤ h) (N : ℕ) :
    S (∑ k ∈ Finset.range N, ((2 * B)⁻¹) ^ k • (S^[k] h)) ≤
      ∑ k ∈ Finset.range N, ((2 * B)⁻¹) ^ k • (S^[k + 1] h) := by
  have hterm : ∀ k : ℕ, 0 ≤ ((2 * B)⁻¹) ^ k • (S^[k] h) := fun k ↦ smul_nonneg (by positivity)
    (rubioDeFrancia_iterate_nonneg_and_norm_le hB hS_nonneg hS_norm hh k).1
  induction N with
  | zero =>
    have h0 : S 0 = 0 := by simpa using hS_smul 0 0 le_rfl le_rfl
    simp [h0]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine (hS_add _ _ (Finset.sum_nonneg fun k _ ↦ hterm k) (hterm N)).trans ?_
    rw [hS_smul _ _ (by positivity)
      (rubioDeFrancia_iterate_nonneg_and_norm_le hB hS_nonneg hS_norm hh N).1,
      Function.iterate_succ_apply']
    exact add_le_add_left ih _

/-- Invariant $A_1$-type eigen-inequality `(3)` of the Rubio de Francia algorithm: if `S` is
nonnegative, subadditive, positively homogeneous, bounded by `B > 0` on the nonnegative cone of
`Lp ℝ q μ`, and `ContinuousOn S {f : Lp ℝ q μ | 0 ≤ f}`, then
`S (rubioDeFrancia S B h) ≤ (2 * B) • rubioDeFrancia S B h`. -/
theorem map_rubioDeFrancia_le
    {S : Lp ℝ q μ → Lp ℝ q μ} {B : ℝ} (hB : 0 < B)
    (hS_nonneg : ∀ f : Lp ℝ q μ, 0 ≤ f → 0 ≤ S f)
    (hS_add : ∀ f g : Lp ℝ q μ, 0 ≤ f → 0 ≤ g → S (f + g) ≤ S f + S g)
    (hS_smul : ∀ (c : ℝ) (f : Lp ℝ q μ), 0 ≤ c → 0 ≤ f → S (c • f) = c • S f)
    (hS_norm : ∀ f : Lp ℝ q μ, 0 ≤ f → ‖S f‖ ≤ B * ‖f‖)
    (hS_cont : ContinuousOn S {f : Lp ℝ q μ | 0 ≤ f})
    {h : Lp ℝ q μ} (hh : 0 ≤ h) :
    S (rubioDeFrancia S B h) ≤ (2 * B) • rubioDeFrancia S B h := by
  set u : ℕ → Lp ℝ q μ := fun k ↦ ((2 * B)⁻¹) ^ k • (S^[k] h)
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun k ↦ smul_nonneg (by positivity)
    (rubioDeFrancia_iterate_nonneg_and_norm_le hB hS_nonneg hS_norm hh k).1
  have hu_sum : HasSum u (rubioDeFrancia S B h) := by
    rw [rubioDeFrancia_def]
    exact (summable_rubioDeFrancia hB hS_nonneg hS_norm hh).hasSum
  set σ : ℕ → Lp ℝ q μ := fun N ↦ ∑ k ∈ Finset.range N, u k
  have hσ_tendsto : Tendsto σ atTop (𝓝 (rubioDeFrancia S B h)) := hu_sum.tendsto_sum_nat
  have hS_tendsto : Tendsto (fun N ↦ S (σ N)) atTop (𝓝 (S (rubioDeFrancia S B h))) :=
    (hS_cont _ (rubioDeFrancia_nonneg hB hS_nonneg hS_norm hh)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hσ_tendsto,
        .of_forall fun _ ↦ Finset.sum_nonneg fun k _ ↦ hu_nonneg k⟩)
  refine le_of_tendsto hS_tendsto (.of_forall fun N ↦ ?_)
  have hstep : S (σ N) ≤ (2 * B) • ∑ k ∈ Finset.range N, u (k + 1) := by
    refine (map_partialSum_rubioDeFrancia_le hB hS_nonneg hS_add hS_smul hS_norm hh N).trans_eq ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [u]
    rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hshift_le : ∑ k ∈ Finset.range N, u (k + 1) ≤ rubioDeFrancia S B h := by
    refine (le_add_of_nonneg_right (hu_nonneg 0)).trans ?_
    rw [← Finset.sum_range_succ']
    exact ge_of_tendsto hσ_tendsto (eventually_atTop.mpr ⟨N + 1, fun M hM ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) fun j _ _ ↦ hu_nonneg j⟩)
  exact hstep.trans (smul_le_smul_of_nonneg_left hshift_le (by positivity))

end RubioDeFrancia

end MeasureTheory
