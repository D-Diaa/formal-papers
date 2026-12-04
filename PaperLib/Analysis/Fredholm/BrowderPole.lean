module

public import PaperLib.Analysis.Fredholm.AnalyticResolvent
public import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
public import PaperLib.Analysis.Spectral.RieszProjection.PowerConvergence
public import TauCeti.Analysis.Normed.Module.Complexification

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Module

/-!
# Resolvent Poles, Browder's Lemma 17, and Quasi-Compact Power Convergence

For a bounded linear endomorphism `T : E →L[ℂ] E` on a complex Banach space `E`, this module
develops isolated poles of `resolvent T`, Taylor's eigenvalue theorem, the Browder--Lay
characterization `spectrum ℂ T \ browderSpectrum ℂ T = {z₀ | T.HasFiniteRankResolventPole z₀}`,
outer essential-radius finiteness and Browder exclusion, compact-power characterizations of
complex and real quasi-compact operators, and uniform operator-norm power convergence of
power-bounded quasi-compact operators with trivial peripheral spectrum.
-/

public section

open Filter Set Submodule Module.End TauCeti.Contour
open scoped Topology ENNReal

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap
  (fredholmSingularSet mem_fredholmSingularSet_iff fredholmResolvent fredholmResolvent_eq_inverse
    HasFiniteRankPoleAt laurentPrincipalPart_apply analytic_fredholm_dichotomy lpCoordProjZero
    lpCoordProjZero_def lpCoordProjZero_apply lpCoordProjZero_mul_self
    isCompactOperator_lpCoordProjZero)

/-! ### Section 1: Poles of the Resolvent, Taylor's Eigenvalue Theorem, and Pole Bridges -/

section ResolventPoleDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `T : E →L[ℂ] E` has a **resolvent pole of order `p`** at `z₀ : ℂ` if `1 ≤ p` and on a
punctured disk `Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T` the resolvent admits a Laurent
expansion `∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • A k + H z` with analytic `H` and
`A (p - 1) ≠ 0`. -/
def HasResolventPoleOfOrder (T : E →L[ℂ] E) (z₀ : ℂ) (p : ℕ) : Prop :=
  1 ≤ p ∧ ∃ A : ℕ → (E →L[ℂ] E), A (p - 1) ≠ 0 ∧ ∃ r > 0,
    Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T ∧ ∃ H : ℂ → (E →L[ℂ] E),
      AnalyticOnNhd ℂ H (Metric.ball z₀ r) ∧ ∀ z ∈ Metric.ball z₀ r \ {z₀},
        resolvent T z = ∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • A k + H z

theorem hasResolventPoleOfOrder_def (T : E →L[ℂ] E) (z₀ : ℂ) (p : ℕ) :
    T.HasResolventPoleOfOrder z₀ p = (1 ≤ p ∧ ∃ A : ℕ → (E →L[ℂ] E), A (p - 1) ≠ 0 ∧ ∃ r > 0,
      Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T ∧ ∃ H : ℂ → (E →L[ℂ] E),
        AnalyticOnNhd ℂ H (Metric.ball z₀ r) ∧ ∀ z ∈ Metric.ball z₀ r \ {z₀},
          resolvent T z = ∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • A k + H z) := by rfl

@[simp, grind =] theorem hasResolventPoleOfOrder_iff {T : E →L[ℂ] E} {z₀ : ℂ} {p : ℕ} :
    T.HasResolventPoleOfOrder z₀ p ↔ 1 ≤ p ∧ ∃ A : ℕ → (E →L[ℂ] E), A (p - 1) ≠ 0 ∧ ∃ r > 0,
      Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T ∧ ∃ H : ℂ → (E →L[ℂ] E),
        AnalyticOnNhd ℂ H (Metric.ball z₀ r) ∧ ∀ z ∈ Metric.ball z₀ r \ {z₀},
          resolvent T z = ∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • A k + H z := by rfl

/-- `T : E →L[ℂ] E` has a **resolvent pole** at `z₀ : ℂ` if it has a pole of order `p ≥ 1`. -/
def HasResolventPole (T : E →L[ℂ] E) (z₀ : ℂ) : Prop := ∃ p : ℕ, T.HasResolventPoleOfOrder z₀ p

theorem hasResolventPole_def (T : E →L[ℂ] E) (z₀ : ℂ) :
    T.HasResolventPole z₀ = ∃ p : ℕ, T.HasResolventPoleOfOrder z₀ p := by rfl

@[simp, grind =] theorem hasResolventPole_iff {T : E →L[ℂ] E} {z₀ : ℂ} :
    T.HasResolventPole z₀ ↔ ∃ p : ℕ, T.HasResolventPoleOfOrder z₀ p := by rfl

/-- `T : E →L[ℂ] E` has a **finite-rank resolvent pole of order `p`** at `z₀ : ℂ` if `1 ≤ p` and
`resolvent T` admits an order-`p` Laurent expansion around `z₀` whose polar coefficients
`A 0, ..., A (p - 1)` all have finite-dimensional range, with `A (p - 1) ≠ 0`. -/
def HasFiniteRankResolventPoleOfOrder (T : E →L[ℂ] E) (z₀ : ℂ) (p : ℕ) : Prop :=
  1 ≤ p ∧ ∃ A : ℕ → (E →L[ℂ] E), A (p - 1) ≠ 0 ∧
    (∀ k < p, LinearMap.HasFiniteRange (A k).toLinearMap) ∧ ∃ r > 0,
      Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T ∧ ∃ H : ℂ → (E →L[ℂ] E),
        AnalyticOnNhd ℂ H (Metric.ball z₀ r) ∧ ∀ z ∈ Metric.ball z₀ r \ {z₀},
          resolvent T z = ∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • A k + H z

theorem hasFiniteRankResolventPoleOfOrder_def (T : E →L[ℂ] E) (z₀ : ℂ) (p : ℕ) :
    T.HasFiniteRankResolventPoleOfOrder z₀ p = (1 ≤ p ∧ ∃ A : ℕ → (E →L[ℂ] E), A (p - 1) ≠ 0 ∧
      (∀ k < p, LinearMap.HasFiniteRange (A k).toLinearMap) ∧ ∃ r > 0,
        Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T ∧ ∃ H : ℂ → (E →L[ℂ] E),
          AnalyticOnNhd ℂ H (Metric.ball z₀ r) ∧ ∀ z ∈ Metric.ball z₀ r \ {z₀},
            resolvent T z = ∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • A k + H z) := by rfl

@[simp, grind =] theorem hasFiniteRankResolventPoleOfOrder_iff {T : E →L[ℂ] E} {z₀ : ℂ} {p : ℕ} :
    T.HasFiniteRankResolventPoleOfOrder z₀ p ↔ 1 ≤ p ∧ ∃ A : ℕ → (E →L[ℂ] E), A (p - 1) ≠ 0 ∧
      (∀ k < p, LinearMap.HasFiniteRange (A k).toLinearMap) ∧ ∃ r > 0,
        Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T ∧ ∃ H : ℂ → (E →L[ℂ] E),
          AnalyticOnNhd ℂ H (Metric.ball z₀ r) ∧ ∀ z ∈ Metric.ball z₀ r \ {z₀},
            resolvent T z = ∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • A k + H z := by rfl

/-- `T : E →L[ℂ] E` has a **finite-rank resolvent pole** at `z₀ : ℂ` if it has a finite-rank
resolvent pole of some finite order `p ≥ 1`. -/
def HasFiniteRankResolventPole (T : E →L[ℂ] E) (z₀ : ℂ) : Prop :=
  ∃ p : ℕ, T.HasFiniteRankResolventPoleOfOrder z₀ p

theorem hasFiniteRankResolventPole_def (T : E →L[ℂ] E) (z₀ : ℂ) :
    T.HasFiniteRankResolventPole z₀ = ∃ p : ℕ, T.HasFiniteRankResolventPoleOfOrder z₀ p := by rfl

@[simp, grind =] theorem hasFiniteRankResolventPole_iff {T : E →L[ℂ] E} {z₀ : ℂ} :
    T.HasFiniteRankResolventPole z₀ ↔ ∃ p : ℕ, T.HasFiniteRankResolventPoleOfOrder z₀ p := by rfl

/-- Forgetting finite-rank polar coefficients yields `HasResolventPoleOfOrder`. -/
theorem HasFiniteRankResolventPoleOfOrder.hasResolventPoleOfOrder {T : E →L[ℂ] E} {z₀ : ℂ}
    {p : ℕ} (h : T.HasFiniteRankResolventPoleOfOrder z₀ p) : T.HasResolventPoleOfOrder z₀ p :=
  let ⟨hp, A, hAp, _, r, hr, hres, H, hH, hEq⟩ := h; ⟨hp, A, hAp, r, hr, hres, H, hH, hEq⟩

/-- Every finite-rank resolvent pole is a resolvent pole. -/
theorem HasFiniteRankResolventPole.hasResolventPole {T : E →L[ℂ] E} {z₀ : ℂ}
    (h : T.HasFiniteRankResolventPole z₀) : T.HasResolventPole z₀ :=
  let ⟨p, hp⟩ := h; ⟨p, hp.hasResolventPoleOfOrder⟩

end ResolventPoleDefs

section TaylorEigenvalue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma mul_resolvent_eq_one {T : E →L[ℂ] E} {z : ℂ} (hz : z ∈ resolventSet ℂ T) :
    (z • (1 : E →L[ℂ] E) - T) * resolvent T z = 1 ∧
      resolvent T z * (z • (1 : E →L[ℂ] E) - T) = 1 := by
  obtain ⟨u, hu⟩ := hz
  have hres : resolvent T z = (u⁻¹ : (E →L[ℂ] E)ˣ) := by rw [resolvent, ← hu, Ring.inverse_unit]
  have hu' : (u : E →L[ℂ] E) = z • (1 : E →L[ℂ] E) - T := by
    rw [hu, Algebra.algebraMap_eq_smul_one]
  exact ⟨by rw [← hu', hres, u.mul_inv], by rw [← hu', hres, u.inv_mul]⟩

private lemma mem_resolventSet_and_resolvent_eq {T Q : E →L[ℂ] E} {z : ℂ}
    (hl : (z • (1 : E →L[ℂ] E) - T) * Q = 1) (hr : Q * (z • (1 : E →L[ℂ] E) - T) = 1) :
    z ∈ resolventSet ℂ T ∧ resolvent T z = Q := by
  let u : (E →L[ℂ] E)ˣ := ⟨z • (1 : E →L[ℂ] E) - T, Q, hl, hr⟩
  have hu : (u : E →L[ℂ] E) = algebraMap ℂ (E →L[ℂ] E) z - T := by
    rw [Algebra.algebraMap_eq_smul_one]
  exact ⟨⟨u, hu.symm⟩, by rw [resolvent, ← hu, Ring.inverse_unit]; rfl⟩

private lemma tendsto_sub_nhds_zero (z₀ : ℂ) : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝 z₀) (𝓝 0) := by
  simpa [sub_self] using (continuous_sub_right z₀).tendsto z₀

private lemma tendsto_finset_sum_nhds_zero {ι F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] {l : Filter ℂ} (s : Finset ι) {f : ι → ℂ → F}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) : Tendsto (fun z ↦ ∑ i ∈ s, f i z) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sub_pow_smul_resolvent {T : E →L[ℂ] E} {z₀ : ℂ} {p : ℕ} (hp : 1 ≤ p)
    {A : ℕ → (E →L[ℂ] E)} {r : ℝ} (hr : 0 < r) {H : ℂ → (E →L[ℂ] E)}
    (hH : AnalyticOnNhd ℂ H (Metric.ball z₀ r))
    (hEq : ∀ z ∈ Metric.ball z₀ r \ {z₀},
      resolvent T z = ∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • A k + H z) :
    Tendsto (fun z : ℂ ↦ (z - z₀) ^ p • resolvent T z) (𝓝[≠] z₀) (𝓝 (A (p - 1))) := by
  have hsub := tendsto_sub_nhds_zero z₀
  have hreg : Tendsto (fun z : ℂ ↦ (z - z₀) ^ p • H z) (𝓝 z₀) (𝓝 0) := by
    simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hp)] using
      (hsub.pow p).smul (hH z₀ (Metric.mem_ball_self hr)).continuousAt
  have hlow : Tendsto (fun z : ℂ ↦ ∑ k ∈ Finset.range (p - 1), (z - z₀) ^ (p - 1 - k) • A k)
      (𝓝 z₀) (𝓝 0) :=
    tendsto_finset_sum_nhds_zero (Finset.range (p - 1)) fun k hk ↦ by
      have hpos : p - 1 - k ≠ 0 := by rw [Finset.mem_range] at hk; omega
      simpa [zero_pow hpos] using (hsub.pow (p - 1 - k)).smul (tendsto_const_nhds (x := A k))
  have hfull : Tendsto (fun z : ℂ ↦
      (∑ k ∈ Finset.range (p - 1), (z - z₀) ^ (p - 1 - k) • A k + A (p - 1)) +
        (z - z₀) ^ p • H z) (𝓝 z₀) (𝓝 (A (p - 1))) := by
    simpa using (hlow.add (tendsto_const_nhds (x := A (p - 1)))).add hreg
  refine (hfull.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds z₀ hr) {z₀}] with z hz
  have hzne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz.2
  rw [hEq z hz, smul_add, Finset.smul_sum]; congr 1
  conv_rhs => rw [show p = p - 1 + 1 from (Nat.sub_add_cancel hp).symm]
  rw [Finset.sum_range_succ]; congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rw [smul_smul]; congr 1
    calc (z - z₀) ^ (p - 1 - k)
        = (z - z₀) ^ (p - 1 - k) * ((z - z₀) ^ (k + 1) * ((z - z₀) ^ (k + 1))⁻¹) := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hzne), mul_one]
      _ = (z - z₀) ^ (p - 1 + 1) * ((z - z₀) ^ (k + 1))⁻¹ := by
            rw [← mul_assoc, ← pow_add, show p - 1 - k + (k + 1) = p - 1 + 1 by omega]
  · rw [Nat.sub_add_cancel hp, smul_smul, mul_inv_cancel₀ (pow_ne_zero p hzne), one_smul]

private lemma sub_mul_leading_polar_eq_zero {T : E →L[ℂ] E} {z₀ : ℂ} {p : ℕ} (hp : 1 ≤ p)
    {A : ℕ → (E →L[ℂ] E)} {r : ℝ} (hr : 0 < r)
    (hres : Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T) {H : ℂ → (E →L[ℂ] E)}
    (hH : AnalyticOnNhd ℂ H (Metric.ball z₀ r))
    (hEq : ∀ z ∈ Metric.ball z₀ r \ {z₀},
      resolvent T z = ∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • A k + H z) :
    (z₀ • (1 : E →L[ℂ] E) - T) * A (p - 1) = 0 := by
  have hlin : Tendsto (fun z : ℂ ↦ z • (1 : E →L[ℂ] E) - T) (𝓝[≠] z₀)
      (𝓝 (z₀ • (1 : E →L[ℂ] E) - T)) :=
    ((continuous_id.smul (continuous_const (y := (1 : E →L[ℂ] E)))).sub
      (continuous_const (y := T))).tendsto z₀ |>.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun z : ℂ ↦ (z - z₀) ^ p • (1 : E →L[ℂ] E)) (𝓝[≠] z₀) (𝓝 0) := by
    simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hp)] using
      (((tendsto_sub_nhds_zero z₀).pow p).smul
        (tendsto_const_nhds (x := (1 : E →L[ℂ] E)))).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hlin.mul (tendsto_sub_pow_smul_resolvent hp hr hH hEq))
    (hzero.congr' ?_)
  filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds z₀ hr) {z₀}] with z hz
  rw [mul_smul_comm, (mul_resolvent_eq_one (hres hz)).1]

/-- Every resolvent pole of `T` belongs to `spectrum ℂ T`. -/
theorem HasResolventPole.mem_spectrum {T : E →L[ℂ] E} {z₀ : ℂ} (h : T.HasResolventPole z₀) :
    z₀ ∈ spectrum ℂ T := by
  obtain ⟨p, hp, A, hAp, r, hr, hres, H, hH, hEq⟩ := h
  have hzero := sub_mul_leading_polar_eq_zero hp hr hres hH hEq
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; rintro ⟨u, hu⟩
  exact hAp (by rw [← one_mul (A (p - 1)), ← u.inv_mul, mul_assoc, hu, hzero, mul_zero])

/-- Every resolvent pole of `T` is an isolated point of `(T.toLinearMap.toPMap ⊤).spectrum`. -/
theorem HasResolventPole.isIsolatedSpectralPoint {T : E →L[ℂ] E} {z₀ : ℂ}
    (h : T.HasResolventPole z₀) : (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint z₀ := by
  have hmem := h.mem_spectrum; obtain ⟨_, _, _, _, r, hr, hres, _⟩ := h
  rw [LinearPMap.isIsolatedSpectralPoint_iff, ContinuousLinearMap.spectrum_toPMap_top]
  refine ⟨r, hr, Set.ext fun z ↦ ⟨fun ⟨hzb, hzs⟩ ↦ ?_,
    fun hz ↦ hz.symm ▸ ⟨Metric.mem_ball_self hr, hmem⟩⟩⟩
  by_contra hne; exact hzs (hres ⟨hzb, hne⟩)

/-- **Taylor's Eigenvalue Theorem (eigenvector form)**: every resolvent pole `z₀` of `T` admits a
nonzero eigenvector `v` with `T v = z₀ • v`. -/
theorem HasResolventPole.exists_eigenvector {T : E →L[ℂ] E} {z₀ : ℂ}
    (h : T.HasResolventPole z₀) : ∃ v : E, v ≠ 0 ∧ T v = z₀ • v := by
  obtain ⟨p, hp, A, hAp, r, hr, hres, H, hH, hEq⟩ := h
  have hzero := sub_mul_leading_polar_eq_zero hp hr hres hH hEq
  obtain ⟨w, hw⟩ : ∃ w : E, A (p - 1) w ≠ 0 := by
    by_contra hall; push Not at hall; exact hAp (ext hall)
  have hsub : (z₀ • (1 : E →L[ℂ] E) - T) (A (p - 1) w) = 0 := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hzero w
  rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hsub
  exact ⟨A (p - 1) w, hw, hsub.symm⟩

/-- **Taylor's Eigenvalue Theorem**: every resolvent pole of `T` is an eigenvalue of `T`. -/
theorem HasResolventPole.hasEigenvalue {T : E →L[ℂ] E} {z₀ : ℂ} (h : T.HasResolventPole z₀) :
    Module.End.HasEigenvalue T.toLinearMap z₀ := by
  obtain ⟨v, hv_ne, hv_eq⟩ := h.exists_eigenvector
  exact Module.End.hasEigenvalue_iff.mpr fun hbot ↦ hv_ne <|
    (Submodule.mem_bot (R := ℂ)).mp (hbot ▸ Module.End.mem_eigenspace_iff.mpr hv_eq)

/-- The order `p` of a resolvent pole of `T` at `z₀` is uniquely determined. -/
theorem HasResolventPoleOfOrder.order_unique {T : E →L[ℂ] E} {z₀ : ℂ} {p q : ℕ}
    (hp : T.HasResolventPoleOfOrder z₀ p) (hq : T.HasResolventPoleOfOrder z₀ q) : p = q := by
  have hnot_lt : ∀ {m n : ℕ}, T.HasResolventPoleOfOrder z₀ m → T.HasResolventPoleOfOrder z₀ n →
      ¬ m < n := fun {m n} ⟨hm1, Am, _, rm, hrm, _, Hm, hHm, hEqm⟩
        ⟨hn1, An, hAn, rn, hrn, _, Hn, hHn, hEqn⟩ hlt ↦ by
    have hpow : Tendsto (fun z : ℂ ↦ (z - z₀) ^ (n - m)) (𝓝[≠] z₀) (𝓝 0) := by
      have hpos : n - m ≠ 0 := by omega
      simpa [zero_pow hpos] using
        ((tendsto_sub_nhds_zero z₀).pow (n - m)).mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun z : ℂ ↦ (z - z₀) ^ (n - m) • ((z - z₀) ^ m • resolvent T z))
        (𝓝[≠] z₀) (𝓝 0) := by
      simpa using hpow.smul (tendsto_sub_pow_smul_resolvent hm1 hrm hHm hEqm)
    exact hAn (tendsto_nhds_unique (tendsto_sub_pow_smul_resolvent hn1 hrn hHn hEqn)
      (hprod.congr fun z ↦ by rw [smul_smul, ← pow_add, Nat.sub_add_cancel hlt.le]))
  exact le_antisymm (not_lt.mp (hnot_lt hq hp)) (not_lt.mp (hnot_lt hp hq))

end TaylorEigenvalue

section ResolventPoleBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma not_mem_spectrum_of_analytic_resolvent {T : E →L[ℂ] E} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hres : Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T) {H : ℂ → (E →L[ℂ] E)}
    (hH : AnalyticOnNhd ℂ H (Metric.ball z₀ r))
    (hEq : ∀ z ∈ Metric.ball z₀ r \ {z₀}, resolvent T z = H z) : z₀ ∉ spectrum ℂ T := by
  have hHc : Tendsto H (𝓝[≠] z₀) (𝓝 (H z₀)) :=
    (hH z₀ (Metric.mem_ball_self hr)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlin : Tendsto (fun z : ℂ ↦ z • (1 : E →L[ℂ] E) - T) (𝓝[≠] z₀)
      (𝓝 (z₀ • (1 : E →L[ℂ] E) - T)) :=
    ((continuous_id.smul (continuous_const (y := (1 : E →L[ℂ] E)))).sub
      (continuous_const (y := T))).tendsto z₀ |>.mono_left nhdsWithin_le_nhds
  have hmem := sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds z₀ hr) {z₀}
  have hl : (z₀ • (1 : E →L[ℂ] E) - T) * H z₀ = 1 := tendsto_nhds_unique (hlin.mul hHc) <|
    (tendsto_const_nhds (x := 1)).congr' <| by
      filter_upwards [hmem] with z hz; rw [← hEq z hz, (mul_resolvent_eq_one (hres hz)).1]
  have hr' : H z₀ * (z₀ • (1 : E →L[ℂ] E) - T) = 1 := tendsto_nhds_unique (hHc.mul hlin) <|
    (tendsto_const_nhds (x := 1)).congr' <| by
      filter_upwards [hmem] with z hz; rw [← hEq z hz, (mul_resolvent_eq_one (hres hz)).2]
  exact fun hs ↦ hs (mem_resolventSet_and_resolvent_eq hl hr').1

private lemma hasFiniteRankResolventPole_of_laurent {T : E →L[ℂ] E} {z₀ : ℂ}
    (hspec : z₀ ∈ spectrum ℂ T) :
    ∀ (m : ℕ) {A : ℕ → (E →L[ℂ] E)} (_ : ∀ k < m, LinearMap.HasFiniteRange (A k).toLinearMap)
      {r : ℝ} (_ : 0 < r) (_ : Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T)
      {H : ℂ → (E →L[ℂ] E)} (_ : AnalyticOnNhd ℂ H (Metric.ball z₀ r))
      (_ : ∀ z ∈ Metric.ball z₀ r \ {z₀},
        resolvent T z = ∑ k ∈ Finset.range m, ((z - z₀) ^ (k + 1))⁻¹ • A k + H z),
      T.HasFiniteRankResolventPole z₀
  | 0, _, _, _, hr, hres, _, hH, hEq =>
      (not_mem_spectrum_of_analytic_resolvent hr hres hH (fun z hz ↦ by simpa using hEq z hz)
        hspec).elim
  | m + 1, A, hAfin, r, hr, hres, H, hH, hEq => by
      by_cases hAm : A m = 0
      · exact hasFiniteRankResolventPole_of_laurent hspec m
          (fun k hk ↦ hAfin k (Nat.lt_succ_of_lt hk)) hr hres hH fun z hz ↦ by
            rw [hEq z hz, Finset.sum_range_succ, hAm, smul_zero, add_zero]
      · exact ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), A, by simpa using hAm, hAfin,
          r, hr, hres, H, hH, hEq⟩

private lemma cycleIntegral_finset_sum_aux {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {C : Cycle} (s : Finset ι) {f : ι → ℂ → F}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Cycle.trace C)) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) (Cycle.trace C) ∧
      Cycle.integral (fun z ↦ ∑ i ∈ s, f i z) C = ∑ i ∈ s, Cycle.integral (f i) C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using continuousOn_const, ?_⟩; simp only [Finset.sum_empty]
    rw [show (fun _ : ℂ ↦ (0 : F)) = fun _ ↦ (0 : ℂ) • (0 : F) by ext; simp,
      Cycle.integral_smul, zero_smul]
  | @insert a s ha ih =>
    obtain ⟨hcs, his⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hca := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hca.add hcs, (Cycle.integral_add hca hcs).trans (by rw [his])⟩

private lemma cycleIntegral_inv_sub_pow_circleCycle (μ : ℂ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Cycle.integral (fun s : ℂ ↦ ((s - μ) ^ (k + 1))⁻¹) (circleCycle μ δ) =
      if k = 0 then 2 * (Real.pi : ℂ) * Complex.I else 0 := by
  have hoff : μ ∉ Cycle.trace (circleCycle μ δ) := by
    rw [Cycle.trace_circleCycle, abs_of_pos hδ, Metric.mem_sphere, dist_self]; linarith
  have hcf := Cycle.cauchyIntegralFormula_iteratedDeriv_nullHomologous (f := fun _ : ℂ ↦ (1 : ℂ))
    isOpen_univ (differentiableOn_const 1) (Cycle.isIn_iff.mpr (Set.subset_univ _))
    (Cycle.isNullHomologous_univ _) hoff k
  rw [show (fun s : ℂ ↦ ((s - μ) ^ (k + 1))⁻¹) = fun s : ℂ ↦ (1 : ℂ) / (s - μ) ^ (k + 1) by
    ext s; rw [one_div], hcf,
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hδ), mul_one]
  cases k <;> simp [iteratedDeriv_const]

section CompleteBridges

variable [CompleteSpace E]

private lemma pointRieszProjection_eq_polarCoeff_zero {T : E →L[ℂ] E} {z₀ : ℂ}
    (hspec : z₀ ∈ spectrum ℂ T) {p : ℕ} (hp : 1 ≤ p) {A : ℕ → (E →L[ℂ] E)} {r : ℝ} (hr : 0 < r)
    (hres : Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T) {H : ℂ → (E →L[ℂ] E)}
    (hH : AnalyticOnNhd ℂ H (Metric.ball z₀ r))
    (hEq : ∀ z ∈ Metric.ball z₀ r \ {z₀},
      resolvent T z = ∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • A k + H z) :
    (T.toLinearMap.toPMap ⊤).pointRieszProjection z₀ = A 0 := by
  have hiso : Metric.ball z₀ r ∩ (T.toLinearMap.toPMap ⊤).spectrum = {z₀} := by
    rw [ContinuousLinearMap.spectrum_toPMap_top]; ext z
    refine ⟨fun ⟨hzb, hzs⟩ ↦ ?_, fun hz ↦ hz.symm ▸ ⟨Metric.mem_ball_self hr, hspec⟩⟩
    by_contra hne; exact hzs (hres ⟨hzb, hne⟩)
  set δ := r / 2; have hδ0 : 0 < δ := half_pos hr; have hδr : δ < r := half_lt_self hr
  let Γ := circleCycle z₀ δ
  have htr : Cycle.trace Γ ⊆ Metric.ball z₀ r \ {z₀} := by
    rw [Cycle.trace_circleCycle, abs_of_pos hδ0]; intro z hz
    have hd : dist z z₀ = δ := Metric.mem_sphere.mp hz
    refine ⟨Metric.mem_ball.mpr (hd.trans_lt hδr), fun h ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp h, dist_self] at hd; linarith
  rw [LinearPMap.pointRieszProjection_eq_circleCycle hiso hδ0 hδr,
    LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]
  have hcongr : Cycle.integral (fun s ↦ (1 : ℂ) • (T.toLinearMap.toPMap ⊤).resolvent s) Γ =
      Cycle.integral (fun s ↦ (∑ k ∈ Finset.range p, ((s - z₀) ^ (k + 1))⁻¹ • A k) + H s) Γ :=
    Cycle.integral_congr fun s hs ↦ by
      rw [one_smul, ContinuousLinearMap.resolvent_toPMap_top T (hres (htr hs)), hEq s (htr hs)]
  have hsum := cycleIntegral_finset_sum_aux (C := Γ) (Finset.range p)
    (f := fun k s ↦ ((s - z₀) ^ (k + 1))⁻¹ • A k) fun k _ ↦
      (((continuousOn_id.sub continuousOn_const).pow (k + 1)).inv₀
        fun s hs ↦ pow_ne_zero _ (sub_ne_zero.mpr (htr hs).2)).smul continuousOn_const
  have hHz : Cycle.integral H Γ = 0 :=
    Cycle.homologyCauchyTheorem Metric.isOpen_ball (Cycle.isIn_iff.mpr fun s hs ↦ (htr hs).1)
      hH.differentiableOn (Cycle.isNullHomologous_iff.mpr fun z hz ↦
        Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hδ0.le
          (hδr.trans_le (not_lt.mp fun h ↦ hz (Metric.mem_ball.mpr h))))
  have hterm : ∀ k ∈ Finset.range p, Cycle.integral (fun s ↦ ((s - z₀) ^ (k + 1))⁻¹ • A k) Γ =
      if k = 0 then (2 * (Real.pi : ℂ) * Complex.I) • A 0 else 0 := fun k _ ↦ by
    rw [Cycle.integral_smul_const, cycleIntegral_inv_sub_pow_circleCycle z₀ hδ0 k]
    split_ifs with hk <;> [ (subst hk; rfl); rw [zero_smul] ]
  rw [hcongr, Cycle.integral_add hsum.1 (hH.differentiableOn.continuousOn.mono
      fun s hs ↦ (htr hs).1), hHz, add_zero, hsum.2, Finset.sum_congr rfl hterm,
    Finset.sum_ite_eq' (Finset.range p) 0,
    ite_eq_left_iff.mpr (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim), smul_smul,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]

/-- **Simple-Pole Bridge**: `T` has a resolvent pole of order `1` at `z₀` iff `z₀` is a simple
spectral pole of `T.toLinearMap.toPMap ⊤`. -/
theorem hasResolventPoleOfOrder_one_iff_isSimpleSpectralPole {T : E →L[ℂ] E} {z₀ : ℂ} :
    T.HasResolventPoleOfOrder z₀ 1 ↔ (T.toLinearMap.toPMap ⊤).IsSimpleSpectralPole z₀ := by
  refine ⟨fun h1 ↦ ?_, fun hsp ↦ ?_⟩
  · have hpole : T.HasResolventPole z₀ := ⟨1, h1⟩
    have hmem := hpole.mem_spectrum; have hiso := hpole.isIsolatedSpectralPoint
    obtain ⟨hp, A, _, r, hr, hres, H, hH, hEq⟩ := h1
    refine LinearPMap.isSimpleSpectralPole_iff.mpr ⟨hiso, fun x ↦ ?_⟩
    rw [pointRieszProjection_eq_polarCoeff_zero hmem hp hr hres hH hEq]
    have hsub : (z₀ • (1 : E →L[ℂ] E) - T) (A 0 x) = 0 := by
      simpa [mul_apply_eq_comp] using
        DFunLike.congr_fun (sub_mul_leading_polar_eq_zero hp hr hres hH hEq) x
    rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hsub
    change (A 0 x, z₀ • A 0 x) ∈ (T.toLinearMap.toPMap ⊤).graph
    rw [← hsub.symm]; exact (T.toLinearMap.toPMap ⊤).mem_graph ⟨A 0 x, Submodule.mem_top⟩
  · obtain ⟨r, hr, hiso⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hsp.isIsolated
    obtain ⟨H, hH, hdecomp⟩ := LinearPMap.exists_analyticOnNhd_resolvent_eq_simplePole hsp hr hiso
    have hres : Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T := fun z hz ↦ by
      by_contra hnot
      have hzs : z ∈ (T.toLinearMap.toPMap ⊤).spectrum := by
        rwa [ContinuousLinearMap.spectrum_toPMap_top]
      exact hz.2 (Set.mem_singleton_iff.mp (hiso ▸ ⟨hz.1, hzs⟩))
    refine ⟨le_rfl, fun _ ↦ (T.toLinearMap.toPMap ⊤).pointRieszProjection z₀,
      LinearPMap.pointRieszProjection_ne_zero hsp.isIsolated, r, hr, hres, H, hH, fun z hz ↦ ?_⟩
    simpa [ContinuousLinearMap.resolvent_toPMap_top T (hres hz)] using hdecomp z hz

/-- **Finite-Rank Simple-Pole Bridge**: `T` has a finite-rank resolvent pole of order `1` at `z₀`
iff `z₀` is a simple spectral pole whose canonical point Riesz projection has finite range. -/
theorem hasFiniteRankResolventPoleOfOrder_one_iff_isSimpleSpectralPole {T : E →L[ℂ] E} {z₀ : ℂ} :
    T.HasFiniteRankResolventPoleOfOrder z₀ 1 ↔
      (T.toLinearMap.toPMap ⊤).IsSimpleSpectralPole z₀ ∧
        LinearMap.HasFiniteRange
          ((T.toLinearMap.toPMap ⊤).pointRieszProjection z₀).toLinearMap := by
  refine ⟨fun h1 ↦ ?_, fun ⟨hsp, hfin⟩ ↦ ?_⟩
  · have hsp := hasResolventPoleOfOrder_one_iff_isSimpleSpectralPole.mp h1.hasResolventPoleOfOrder
    have hmem := (HasFiniteRankResolventPole.hasResolventPole ⟨1, h1⟩).mem_spectrum
    obtain ⟨hp, A, _, hAfin, r, hr, hres, H, hH, hEq⟩ := h1
    exact ⟨hsp,
      (pointRieszProjection_eq_polarCoeff_zero hmem hp hr hres hH hEq) ▸ hAfin 0 (by omega)⟩
  · obtain ⟨_, A, hA0, r, hr, hres, H, hH, hEq⟩ :=
      hasResolventPoleOfOrder_one_iff_isSimpleSpectralPole.mpr hsp
    have hmem := hsp.isIsolated.mem_spectrum
    rw [ContinuousLinearMap.spectrum_toPMap_top] at hmem
    have hP_eq := pointRieszProjection_eq_polarCoeff_zero hmem le_rfl hr hres hH hEq
    refine ⟨le_rfl, A, hA0, fun k hk ↦ ?_, r, hr, hres, H, hH, hEq⟩
    obtain rfl : k = 0 := by omega
    rwa [← hP_eq]

private lemma fredholmSingularSet_sub_smul_eq (U : Set ℂ) (T : E →L[ℂ] E) :
    fredholmSingularSet U (fun z : ℂ ↦ T - z • (1 : E →L[ℂ] E)) = spectrum ℂ T ∩ U := by
  ext z; simp only [mem_fredholmSingularSet_iff, Set.mem_inter_iff, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one, ← isUnit_iff_bijective]
  rw [show z • (1 : E →L[ℂ] E) - T = -(T - z • 1) by abel, IsUnit.neg_iff, and_comm]

private lemma resolvent_eq_neg_fredholmResolvent {T : E →L[ℂ] E} {s : ℂ}
    (hs : s ∈ resolventSet ℂ T) :
    resolvent T s = -fredholmResolvent (fun z : ℂ ↦ T - z • (1 : E →L[ℂ] E)) s := by
  obtain ⟨u, hu⟩ := hs
  have hu_eq : resolvent T s = (u⁻¹ : (E →L[ℂ] E)ˣ) := by rw [resolvent, ← hu, Ring.inverse_unit]
  have hneg : T - s • (1 : E →L[ℂ] E) = ((-u : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by
    change T - s • 1 = -(u : E →L[ℂ] E); rw [hu, Algebra.algebraMap_eq_smul_one]; abel
  rw [hu_eq, fredholmResolvent_eq_inverse, ← ringInverse_eq_inverse, hneg, Ring.inverse_unit]
  simp

/-- **Analytic-Fredholm Pole Bridge**: on any open neighborhood `U` of `z₀`, `T` has a finite-rank
resolvent pole at `z₀` iff `z₀ ∈ spectrum ℂ T` and `HasFiniteRankPoleAt U (T - · • 1) z₀`. -/
theorem hasFiniteRankResolventPole_iff_hasFiniteRankPoleAt {T : E →L[ℂ] E} {U : Set ℂ}
    (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    T.HasFiniteRankResolventPole z₀ ↔
      z₀ ∈ spectrum ℂ T ∧ HasFiniteRankPoleAt U (fun z : ℂ ↦ T - z • (1 : E →L[ℂ] E)) z₀ := by
  constructor
  · intro hpole
    have hspec := hpole.hasResolventPole.mem_spectrum
    obtain ⟨p, hp, A, _, hAfin, r, hr, hres, H, hH, hEq⟩ := hpole
    refine ⟨hspec, p, hp, fun k ↦ -A k, fun k hk ↦ ?_, Metric.ball z₀ r ∩ U,
      Metric.isOpen_ball.inter hU, ⟨Metric.mem_ball_self hr, hz₀⟩, Set.inter_subset_right, ?_,
      fun z ↦ -H z, fun z hz ↦ (hH z hz.1).neg,
      (hH.differentiableOn.mono Set.inter_subset_left).neg, fun z hz ↦ ?_⟩
    · change LinearMap.HasFiniteRange (-(A k).toLinearMap)
      rw [LinearMap.HasFiniteRange, LinearMap.range_neg]; exact hAfin k hk
    · rw [fredholmSingularSet_sub_smul_eq]; ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨hzb, _⟩, hzs, _⟩ ↦ ?_,
        fun h ↦ by subst h; exact ⟨⟨Metric.mem_ball_self hr, hz₀⟩, hspec, hz₀⟩⟩
      by_contra hne; exact hzs (hres ⟨hzb, hne⟩)
    · have hfr : fredholmResolvent (fun w : ℂ ↦ T - w • (1 : E →L[ℂ] E)) z = -resolvent T z := by
        rw [resolvent_eq_neg_fredholmResolvent (hres ⟨hz.1.1, hz.2⟩), neg_neg]
      rw [hfr, hEq z ⟨hz.1.1, hz.2⟩, laurentPrincipalPart_apply]
      simp [Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
  · rintro ⟨hspec, m, _, A, hAfin, W, hWo, hzW, hWU, hWS, H, hAnH, _, hEqH⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo z₀ hzW
    have hres : Metric.ball z₀ r \ {z₀} ⊆ resolventSet ℂ T := fun z hz ↦ by
      by_contra hnot
      have hmem : z ∈ W ∩ fredholmSingularSet U (fun w : ℂ ↦ T - w • (1 : E →L[ℂ] E)) := by
        rw [fredholmSingularSet_sub_smul_eq]; exact ⟨hball hz.1, hnot, hWU (hball hz.1)⟩
      exact hz.2 (Set.mem_singleton_iff.mp (hWS ▸ hmem))
    have hAnNeg : ∀ k < m, LinearMap.HasFiniteRange (-A k).toLinearMap := fun k hk ↦ by
      change LinearMap.HasFiniteRange (-(A k).toLinearMap)
      rw [LinearMap.HasFiniteRange, LinearMap.range_neg]; exact hAfin k hk
    refine hasFiniteRankResolventPole_of_laurent hspec m hAnNeg hr hres
      (fun z hz ↦ (hAnH z (hball hz)).neg) fun z hz ↦ ?_
    rw [resolvent_eq_neg_fredholmResolvent (hres hz),
      eq_add_of_sub_eq (hEqH z ⟨hball hz.1, hz.2⟩), laurentPrincipalPart_apply]
    simp [Finset.sum_neg_distrib, add_comm]

end CompleteBridges

end ResolventPoleBridges

/-! ### Section 2: Browder's Lemma 17 and Lay's Characterization -/

section BrowderLayCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- At any finite-rank resolvent pole `z₀` of `T`, the canonical point Riesz projection
`(T.toLinearMap.toPMap ⊤).pointRieszProjection z₀` has finite-dimensional range. -/
theorem finiteDimensional_range_of_hasFiniteRankResolventPole {T : E →L[ℂ] E} {z₀ : ℂ}
    (h : T.HasFiniteRankResolventPole z₀) :
    FiniteDimensional ℂ
      (LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection z₀).toLinearMap) := by
  have hspec := h.hasResolventPole.mem_spectrum
  obtain ⟨p, hp, A, _, hAfin, r, hr, hres, H, hH, hEq⟩ := h
  rw [pointRieszProjection_eq_polarCoeff_zero hspec hp hr hres hH hEq]
  exact Module.Finite.iff_fg.mpr (hAfin 0 (by omega))

private lemma spectrum_restrict_ker_rieszProjection {T : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    let P := (T.toLinearMap.toPMap ⊤).rieszProjection C
    let N := LinearMap.ker P.toLinearMap
    ∃ hN_inv : ∀ x ∈ N, T x ∈ N,
      spectrum ℂ ((T.comp N.subtypeL).codRestrict N fun x ↦ hN_inv x x.2) = spectrum ℂ T \ W := by
  let P := (T.toLinearMap.toPMap ⊤).rieszProjection C; let N := LinearMap.ker P.toLinearMap
  have hN_inv : ∀ x ∈ N, T x ∈ N := fun x hx ↦
    (LinearPMap.isInvariant_ker_rieszProjection hC.isIn_resolventSet).apply_mem
      ⟨x, Submodule.mem_top⟩ hx
  let TN : N →L[ℂ] N := (T.comp N.subtypeL).codRestrict N fun x ↦ hN_inv x x.2
  have hpmap : TN.toLinearMap.toPMap ⊤ = LinearPMap.spectralPartOnKer hC.isIn_resolventSet := by
    refine LinearPMap.ext (SetLike.ext fun x ↦ ?_) fun x _ hg ↦ Subtype.ext <|
      (LinearPMap.coe_spectralPartOnKer_apply hC.isIn_resolventSet ⟨x, hg⟩).symm
    rw [LinearMap.toPMap_domain, LinearPMap.mem_spectralPartOnKer_domain]; simp
  refine ⟨hN_inv, ?_⟩
  rw [← ContinuousLinearMap.spectrum_toPMap_top TN, hpmap,
    LinearPMap.spectrum_spectralPartOnKer hC, ContinuousLinearMap.spectrum_toPMap_top]

/-- **Lay's Sufficiency Theorem**: every finite-rank resolvent pole of `T` belongs to
`spectrum ℂ T \ browderSpectrum ℂ T`. -/
theorem mem_spectrum_diff_browderSpectrum_of_hasFiniteRankResolventPole {T : E →L[ℂ] E} {z₀ : ℂ}
    (h : T.HasFiniteRankResolventPole z₀) : z₀ ∈ spectrum ℂ T \ browderSpectrum ℂ T := by
  have hiso := h.hasResolventPole.isIsolatedSpectralPoint
  refine ⟨h.hasResolventPole.mem_spectrum, ?_⟩
  rw [mem_browderSpectrum_iff, not_not]; obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  let P := (T.toLinearMap.toPMap ⊤).rieszProjection C
  let M := LinearMap.range P.toLinearMap; let N := LinearMap.ker P.toLinearMap
  have hP_pt : (T.toLinearMap.toPMap ⊤).pointRieszProjection z₀ = P :=
    LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC
  have : FiniteDimensional ℂ
      (LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection z₀).toLinearMap) :=
    finiteDimensional_range_of_hasFiniteRankResolventPole h
  have hM_fin : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le
    (congrArg (fun Q : E →L[ℂ] E ↦ LinearMap.range Q.toLinearMap) hP_pt.symm).le
  obtain ⟨hN_inv, hTN_spec⟩ := spectrum_restrict_ker_rieszProjection hC
  let TN : N →L[ℂ] N := (T.comp N.subtypeL).codRestrict N fun x ↦ hN_inv x x.2
  have hTN_bij : Function.Bijective (TN - z₀ • (1 : N →L[ℂ] N)) := by
    have h1 : IsUnit (algebraMap ℂ (N →L[ℂ] N) z₀ - TN) := not_not.mp <|
      spectrum.mem_iff.not.mp (by rw [hTN_spec]; exact fun hmem ↦ hmem.2 rfl)
    rw [Algebra.algebraMap_eq_smul_one] at h1
    exact isUnit_iff_bijective.mp (by simpa only [neg_sub] using h1.neg)
  have hP_idem : P * P = P := LinearPMap.rieszProjection_mul_self hC
  have hP_comm : Commute T P := ext fun x ↦
    (LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet ⟨x, Submodule.mem_top⟩).symm
  let A := T - z₀ • (1 : E →L[ℂ] E)
  have hAP : Commute A P := hP_comm.sub_left ((Commute.one_left P).smul_left z₀)
  let U : E →L[ℂ] E := A * (1 - P) + P; let R : E →L[ℂ] E := (A - 1) * P
  have hU_unit : IsUnit U := isUnit_iff_bijective.mpr ⟨fun x y hxy ↦ by
    set z := x - y; have hUz : U z = 0 := by rw [map_sub, hxy, sub_self]
    have hPU : P * U = P := by
      dsimp only [U]; rw [mul_add, ← mul_assoc, ← hAP.eq, mul_assoc, mul_sub, mul_one, hP_idem,
        sub_self, mul_zero, zero_add]
    have hPz : P z = 0 := by simpa [hUz] using (DFunLike.congr_fun hPU z).symm
    have hAz : (TN - z₀ • (1 : N →L[ℂ] N)) ⟨z, hPz⟩ = 0 := Subtype.ext <| by
      have hU_eval : A (z - P z) + P z = 0 := hUz; rwa [hPz, sub_zero, add_zero] at hU_eval
    exact sub_eq_zero.mp (congrArg Subtype.val (hTN_bij.injective (hAz.trans (map_zero _).symm))),
    fun w ↦ by
      have hwN : w - P w ∈ N := by
        change P (w - P w) = 0; rw [map_sub, ← mul_apply_eq_comp, hP_idem, sub_self]
      obtain ⟨v, hv⟩ := hTN_bij.surjective ⟨w - P w, hwN⟩
      refine ⟨P w + (v : E), ?_⟩
      change A ((P w + (v : E)) - P (P w + (v : E))) + P (P w + (v : E)) = w
      rw [map_add, LinearPMap.rieszProjection_apply_idem hC w, show P (v : E) = 0 from v.2,
        add_zero, add_sub_cancel_left, show A (v : E) = w - P w from congrArg Subtype.val hv]
      abel⟩
  have hR_fin : LinearMap.HasFiniteRange R.toLinearMap := by
    have hle : LinearMap.range R.toLinearMap ≤ M := by
      rw [show R = P * (A - 1) from (hAP.sub_left (Commute.one_left P)).eq]
      rintro _ ⟨x, rfl⟩; exact ⟨(A - 1) x, rfl⟩
    have : FiniteDimensional ℂ (LinearMap.range R.toLinearMap) :=
      Submodule.finiteDimensional_of_le hle
    exact Module.Finite.iff_fg.mp inferInstance
  have hUR : Commute U R := by
    have h1 : Commute A R := ((Commute.refl A).sub_right (Commute.one_right A)).mul_right hAP
    have h2 : Commute P R := (hAP.symm.sub_right (Commute.one_right P)).mul_right (Commute.refl P)
    exact (h1.mul_left ((Commute.one_left R).sub_left h2)).add_left h2
  have h1 : A * (1 - P) = A - A * P := by rw [mul_sub, mul_one]
  have h2 : (A - 1) * P = A * P - P := by rw [sub_mul, one_mul]
  exact isBrowder_iff_exists_isUnit_add_hasFiniteRange_commute.mpr
    ⟨U, R, hU_unit, hR_fin, hUR, by dsimp only [U, R]; rw [h1, h2]; dsimp [A]; abel⟩

private lemma nilpotent_resolvent_mul_eq_one {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (N : M →L[ℂ] M) (p : ℕ) (hNp : N ^ p = 0) {w : ℂ} (hw : w ≠ 0) :
    (w • (1 : M →L[ℂ] M) - N) * (∑ k ∈ Finset.range p, (w ^ (k + 1))⁻¹ • N ^ k) = 1 ∧
      (∑ k ∈ Finset.range p, (w ^ (k + 1))⁻¹ • N ^ k) * (w • (1 : M →L[ℂ] M) - N) = 1 := by
  let B : M →L[ℂ] M := w⁻¹ • N
  have hgeom : ∀ m : ℕ, (1 - B) * (∑ k ∈ Finset.range m, B ^ k) = 1 - B ^ m ∧
      (∑ k ∈ Finset.range m, B ^ k) * (1 - B) = 1 - B ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      exact ⟨by rw [Finset.sum_range_succ, mul_add, ih.1, pow_succ', sub_mul, one_mul]; abel,
        by rw [Finset.sum_range_succ, add_mul, ih.2, pow_succ, mul_sub, mul_one]; abel⟩
  have hQ : ∑ k ∈ Finset.range p, (w ^ (k + 1))⁻¹ • N ^ k =
      w⁻¹ • ∑ k ∈ Finset.range p, B ^ k := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [B]; rw [smul_pow, smul_smul, inv_pow, ← mul_inv, ← pow_succ']
  have hBp : B ^ p = 0 := by dsimp [B]; rw [smul_pow, hNp, smul_zero]
  rw [hQ, show w • (1 : M →L[ℂ] M) - N = w • (1 - B) by
    dsimp [B]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hw, one_smul]]
  exact ⟨by rw [smul_mul_smul_comm, mul_inv_cancel₀ hw, one_smul, (hgeom p).1, hBp, sub_zero],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hw, one_smul, (hgeom p).2, hBp, sub_zero]⟩

/-- **Browder's Lemma 17**: every spectral point `z₀ ∈ spectrum ℂ T \ browderSpectrum ℂ T` is a
finite-rank pole of `resolvent T`. -/
theorem hasFiniteRankResolventPole_of_mem_spectrum_diff_browderSpectrum {T : E →L[ℂ] E} {z₀ : ℂ}
    (h : z₀ ∈ spectrum ℂ T \ browderSpectrum ℂ T) : T.HasFiniteRankResolventPole z₀ := by
  obtain ⟨hspec, hnotB⟩ := h; let S : E →L[ℂ] E := z₀ • (1 : E →L[ℂ] E) - T
  have hSB : S.IsBrowder := (show S = -(T - z₀ • (1 : E →L[ℂ] E)) by dsimp [S]; abel) ▸
    (not_not.mp (mem_browderSpectrum_iff.not.mp hnotB)).neg
  obtain ⟨p₁, hp₁⟩ := hSB.hasFiniteAscent; obtain ⟨p₂, hp₂⟩ := hSB.hasFiniteDescent
  let p : ℕ := max (max p₁ p₂) 1; have hp_pos : 1 ≤ p := le_max_right _ _
  have ha := hp₁.mono ((le_max_left p₁ p₂).trans (le_max_left (max p₁ p₂) 1))
  have hd := hp₂.mono ((le_max_right p₁ p₂).trans (le_max_left (max p₁ p₂) 1))
  have hSpF : (S ^ p).IsFredholm := by
    rw [← isUnit_calkinMk_iff_isFredholm, map_pow]
    exact (isUnit_calkinMk_iff_isFredholm.mpr hSB.isFredholm).pow p
  let K : Submodule ℂ E := LinearMap.ker (S ^ p).toLinearMap
  let R : Submodule ℂ E := LinearMap.range (S ^ p).toLinearMap
  have hK_fin : FiniteDimensional ℂ K := hSpF.finite_ker
  have : CompleteSpace R := hSpF.isClosed_range.completeSpace_coe
  have hcompl : IsCompl K R := by
    change IsCompl (LinearMap.ker (S ^ p).toLinearMap) (LinearMap.range (S ^ p).toLinearMap)
    rw [toLinearMap_pow]
    exact Module.End.isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha hd
  have htop : K.IsTopCompl R :=
    hcompl.isTopCompl_of_isClosed K.isClosed_of_finiteDimensional hSpF.isClosed_range
  let P_K : E →L[ℂ] K := K.projectionOntoL R htop
  let P_R : E →L[ℂ] R := R.projectionOntoL K htop.symm
  have hx_decomp : ∀ x : E, (P_K x : E) + (P_R x : E) = x :=
    Submodule.projection_add_projection_eq_self hcompl
  have hK_S : ∀ x ∈ K, S x ∈ K := fun x hx ↦ by
    change (S ^ p) (S x) = 0
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp,
      show (S ^ p) x = 0 from hx, map_zero]
  have hR_S : ∀ x ∈ R, S x ∈ R := by
    rintro _ ⟨w, rfl⟩; refine ⟨S w, ?_⟩; change (S ^ p) (S w) = S ((S ^ p) w)
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
  have hTS_eq : ∀ x : E, T x = z₀ • x - S x := fun x ↦ by
    dsimp only [S]; rw [sub_apply, smul_apply, one_apply_eq_self]; abel
  let T_K : K →L[ℂ] K := (T.comp K.subtypeL).codRestrict K fun x ↦
    (hTS_eq x) ▸ K.sub_mem (K.smul_mem z₀ x.2) (hK_S x x.2)
  let T_R : R →L[ℂ] R := (T.comp R.subtypeL).codRestrict R fun x ↦
    (hTS_eq x) ▸ R.sub_mem (R.smul_mem z₀ x.2) (hR_S x x.2)
  let S_R : R →L[ℂ] R := (S.comp R.subtypeL).codRestrict R fun x ↦ hR_S x x.2
  have hSR_bij : Function.Bijective S_R := ⟨fun u v huv ↦ by
    set w := u - v
    have hSw : S (w : E) = 0 :=
      congrArg Subtype.val (show S_R w = 0 by rw [map_sub, huv, sub_self])
    have hwK : (w : E) ∈ K := by
      change (S ^ p) (w : E) = 0
      rw [← Nat.sub_add_cancel hp_pos, pow_succ, mul_apply_eq_comp, hSw, map_zero]
    exact sub_eq_zero.mp
      (Subtype.ext ((Submodule.mem_bot (R := ℂ)).mp (hcompl.disjoint.le_bot ⟨hwK, w.2⟩))),
    fun y ↦ by
      have hy_mem : (y : E) ∈ LinearMap.range ((S : Module.End ℂ E) ^ (p + 1)) := by
        rw [hd.range_pow_eq_of_le (Nat.le_succ p), ← toLinearMap_pow]; exact y.2
      obtain ⟨x, hx⟩ := hy_mem
      refine ⟨⟨(S ^ p) x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
      change S ((S ^ p) x) = (y : E)
      rw [← hx, pow_succ', mul_apply_eq_comp, ← toLinearMap_pow]; rfl⟩
  have hz_resR : z₀ ∈ resolventSet ℂ T_R := by
    rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]
    exact (show z₀ • (1 : R →L[ℂ] R) - T_R = S_R by ext u; dsimp [T_R, S_R, S]; abel) ▸
      isUnit_iff_bijective.mpr hSR_bij
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (spectrum.isClosed (𝕜 := ℂ) T_R).isOpen_compl z₀
    (fun hs ↦ hs hz_resR)
  let Φ_R : (R →L[ℂ] R) →L[ℂ] (E →L[ℂ] E) :=
    (ContinuousLinearMap.compL ℂ E R E R.subtypeL).comp ((compL ℂ E R R).flip P_R)
  let H : ℂ → E →L[ℂ] E := fun z ↦ Φ_R ((T_R.toLinearMap.toPMap ⊤).resolvent z)
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball z₀ r) := fun z hz ↦ by
    have hz_pmap : z ∈ (T_R.toLinearMap.toPMap ⊤).resolventSet := by
      by_contra hnot
      have hzs := (LinearPMap.mem_spectrum_iff _ _).mpr hnot
      rw [ContinuousLinearMap.spectrum_toPMap_top] at hzs; exact hball hz hzs
    exact (Φ_R.analyticAt _).comp ((T_R.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent z hz_pmap)
  let N_K : K →L[ℂ] K := T_K - z₀ • (1 : K →L[ℂ] K)
  have hNK_pow : N_K ^ p = 0 := by
    have hval : ∀ (n : ℕ) (u : K),
        ((N_K ^ n) u : E) = (-1 : ℂ) ^ n • (S ^ n) (u : E) := fun n ↦ by
      induction n with
      | zero => intro u; simp
      | succ n ih =>
        intro u; rw [pow_succ', mul_apply_eq_comp]
        change T ((N_K ^ n) u : E) - z₀ • ((N_K ^ n) u : E) = (-1 : ℂ) ^ (n + 1) • (S ^ (n + 1)) u
        rw [hTS_eq, ih u, pow_succ', pow_succ', mul_apply_eq_comp, map_smul]; module
    ext u; rw [hval p u, show (S ^ p) (u : E) = 0 from u.2, smul_zero]; rfl
  let Φ_K : (K →L[ℂ] K) →L[ℂ] (E →L[ℂ] E) :=
    (ContinuousLinearMap.compL ℂ E K E K.subtypeL).comp ((compL ℂ E K K).flip P_K)
  let A : ℕ → E →L[ℂ] E := fun k ↦ Φ_K (N_K ^ k)
  have hA_fin : ∀ k < p, LinearMap.HasFiniteRange (A k).toLinearMap := fun k _ ↦ by
    have hle : LinearMap.range (A k).toLinearMap ≤ K := by
      rintro _ ⟨x, rfl⟩; exact ((N_K ^ k) (P_K x)).2
    have : FiniteDimensional ℂ (LinearMap.range (A k).toLinearMap) :=
      Submodule.finiteDimensional_of_le hle
    exact Module.Finite.iff_fg.mp inferInstance
  have hPK_K : ∀ u : K, P_K (u : E) = u := Submodule.projectionOntoL_apply_left htop
  have hPK_R : ∀ v : R, P_K (v : E) = 0 := Submodule.projectionOntoL_apply_right htop
  have hPR_R : ∀ v : R, P_R (v : E) = v := Submodule.projectionOntoL_apply_left htop.symm
  have hPR_K : ∀ u : K, P_R (u : E) = 0 := Submodule.projectionOntoL_apply_right htop.symm
  have hTPK : ∀ x : E, P_K (T x) = T_K (P_K x) := fun x ↦ by
    conv_lhs => rw [← hx_decomp x, map_add, map_add]
    rw [show P_K (T (P_K x : E)) = T_K (P_K x) from hPK_K (T_K (P_K x)),
      show P_K (T (P_R x : E)) = 0 from hPK_R (T_R (P_R x)), add_zero]
  have hTPR : ∀ x : E, P_R (T x) = T_R (P_R x) := fun x ↦ by
    conv_lhs => rw [← hx_decomp x, map_add, map_add]
    rw [show P_R (T (P_K x : E)) = 0 from hPR_K (T_K (P_K x)),
      show P_R (T (P_R x : E)) = T_R (P_R x) from hPR_R (T_R (P_R x)), zero_add]
  have hinv_ball : ∀ z ∈ Metric.ball z₀ r \ {z₀}, z ∈ resolventSet ℂ T ∧
      resolvent T z = (∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • A k) + H z := fun z hz ↦ by
    let Q_K : K →L[ℂ] K := ∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • N_K ^ k
    have hnil := nilpotent_resolvent_mul_eq_one N_K p hNK_pow (sub_ne_zero.mpr hz.2)
    rw [show (z - z₀) • (1 : K →L[ℂ] K) - N_K = z • 1 - T_K by dsimp [N_K]; module] at hnil
    have hzR : z ∈ resolventSet ℂ T_R := not_not.mp (hball hz.1)
    have hR_inv := mul_resolvent_eq_one hzR
    have hH_eq : H z = Φ_R (resolvent T_R z) := by
      dsimp only [H]; rw [ContinuousLinearMap.resolvent_toPMap_top T_R hzR]
    have hsum_eq : (∑ k ∈ Finset.range p, ((z - z₀) ^ (k + 1))⁻¹ • A k) = Φ_K Q_K := by
      dsimp only [A, Q_K]; rw [map_sum]; simp only [map_smul]
    refine mem_resolventSet_and_resolvent_eq (ext fun x ↦ ?_) (ext fun x ↦ ?_)
    · rw [hsum_eq, hH_eq, mul_apply_eq_comp, add_apply, one_apply_eq_self, map_add]
      have hK1 := congrArg Subtype.val (DFunLike.congr_fun hnil.1 (P_K x))
      have hR1 := congrArg Subtype.val (DFunLike.congr_fun hR_inv.1 (P_R x))
      simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, Submodule.coe_sub,
        SetLike.val_smul] at hK1 hR1
      exact (congrArg₂ (· + ·) hK1 hR1).trans (hx_decomp x)
    · rw [hsum_eq, hH_eq, mul_apply_eq_comp, add_apply, one_apply_eq_self]
      have hPKs : P_K ((z • (1 : E →L[ℂ] E) - T) x) = (z • (1 : K →L[ℂ] K) - T_K) (P_K x) := by
        rw [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, hTPK]; rfl
      have hPRs : P_R ((z • (1 : E →L[ℂ] E) - T) x) = (z • (1 : R →L[ℂ] R) - T_R) (P_R x) := by
        rw [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, hTPR]; rfl
      have hK2 : Φ_K Q_K ((z • (1 : E →L[ℂ] E) - T) x) = (P_K x : E) := by
        change (Q_K (P_K ((z • (1 : E →L[ℂ] E) - T) x)) : E) = (P_K x : E)
        rw [hPKs]; exact congrArg Subtype.val (DFunLike.congr_fun hnil.2 (P_K x))
      have hR2 : Φ_R (resolvent T_R z) ((z • (1 : E →L[ℂ] E) - T) x) = (P_R x : E) := by
        change (resolvent T_R z (P_R ((z • (1 : E →L[ℂ] E) - T) x)) : E) = (P_R x : E)
        rw [hPRs]; exact congrArg Subtype.val (DFunLike.congr_fun hR_inv.2 (P_R x))
      rw [hK2, hR2, hx_decomp]
  exact hasFiniteRankResolventPole_of_laurent hspec p hA_fin hr
    (fun z hz ↦ (hinv_ball z hz).1) hH_an (fun z hz ↦ (hinv_ball z hz).2)

/-- **Browder--Lay Characterization Theorem**: `z₀ ∈ spectrum ℂ T \ browderSpectrum ℂ T` iff `z₀`
is a finite-rank pole of `resolvent T`. -/
theorem mem_spectrum_diff_browderSpectrum_iff_hasFiniteRankResolventPole {T : E →L[ℂ] E}
    {z₀ : ℂ} : z₀ ∈ spectrum ℂ T \ browderSpectrum ℂ T ↔ T.HasFiniteRankResolventPole z₀ :=
  ⟨hasFiniteRankResolventPole_of_mem_spectrum_diff_browderSpectrum,
    mem_spectrum_diff_browderSpectrum_of_hasFiniteRankResolventPole⟩

end BrowderLayCharacterization

/-! ### Section 3: Quasi-Compact Operators, Outer Finiteness, and Uniform Power Convergence -/

section OuterEssentialRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma isOpen_norm_gt (r : ℝ) : IsOpen {z : ℂ | r < ‖z‖} := by
  rw [show {z : ℂ | r < ‖z‖} = (Metric.closedBall (0 : ℂ) r)ᶜ by
    ext z; simp [Metric.mem_closedBall, dist_zero_right]]
  exact Metric.isClosed_closedBall.isOpen_compl

private lemma isConnected_outerAnnulus {r : ℝ} (hr : 0 ≤ r) : IsConnected {z : ℂ | r < ‖z‖} := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [show {z : ℂ | (0 : ℝ) < ‖z‖} = Complex.exp '' Set.univ by
      ext z; simp only [Set.mem_ofPred_eq, norm_pos_iff, Set.image_univ, Set.mem_range]
      exact ⟨fun hz ↦ ⟨Complex.log z, Complex.exp_log hz⟩,
        fun ⟨w, hw⟩ ↦ hw ▸ Complex.exp_ne_zero w⟩]
    exact isConnected_univ.image Complex.exp Complex.continuous_exp.continuousOn
  · let H : Set ℂ := {w : ℂ | Real.log r < w.re}
    have hH : IsConnected H := ⟨⟨((Real.log r + 1 : ℝ) : ℂ), by simp [H]⟩,
      ((convex_Ioi (Real.log r)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected⟩
    rw [show {z : ℂ | r < ‖z‖} = Complex.exp '' H by
      ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, H]
      refine ⟨fun hz ↦ ⟨Complex.log z, by rw [Complex.log_re]; exact Real.log_lt_log hrpos hz,
        Complex.exp_log (norm_pos_iff.mp (hrpos.trans hz))⟩, fun ⟨w, hw, hzw⟩ ↦ hzw ▸ ?_⟩
      rw [Complex.norm_exp, ← Real.exp_log hrpos]; exact Real.exp_lt_exp.mpr hw]
    exact hH.image Complex.exp Complex.continuous_exp.continuousOn

private lemma outer_analytic_fredholm_branch (T : E →L[ℂ] E) :
    (∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | T.essentialSpectralRadiusReal < ‖z‖} →
      Set.Finite ((spectrum ℂ T ∩ {z : ℂ | T.essentialSpectralRadiusReal < ‖z‖}) ∩ K)) ∧
    ∀ z₀ ∈ spectrum ℂ T, T.essentialSpectralRadiusReal < ‖z₀‖ →
      HasFiniteRankPoleAt {z : ℂ | T.essentialSpectralRadiusReal < ‖z‖}
        (fun z : ℂ ↦ T - z • (1 : E →L[ℂ] E)) z₀ := by
  let U : Set ℂ := {z : ℂ | T.essentialSpectralRadiusReal < ‖z‖}
  have hDiff : DifferentiableOn ℂ (fun z : ℂ ↦ T - z • (1 : E →L[ℂ] E)) U :=
    ((differentiable_const T).sub (differentiable_id.smul_const (1 : E →L[ℂ] E))).differentiableOn
  have hFred : ∀ z ∈ U, (T - z • (1 : E →L[ℂ] E)).IsFredholm := fun z hz ↦
    not_not.mp (mem_essentialSpectrum_iff.not.mp
      (notMem_essentialSpectrum_of_essentialSpectralRadiusReal_lt hz))
  let z_ext : ℂ := ((‖T‖ + 1 : ℝ) : ℂ)
  have hnorm_ext : ‖z_ext‖ = ‖T‖ + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz_extU : z_ext ∈ U := by
    change T.essentialSpectralRadiusReal < ‖z_ext‖
    rw [hnorm_ext]; linarith [T.essentialSpectralRadiusReal_le_opNorm]
  have hz_unit : IsUnit (T - z_ext • (1 : E →L[ℂ] E)) := by
    have hres : z_ext ∈ resolventSet ℂ T := spectrum.mem_resolventSet_of_norm_lt_mul (by
      rw [hnorm_ext]; have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := norm_id_le; nlinarith [norm_nonneg T])
    rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one] at hres
    simpa only [neg_sub] using hres.neg
  have hdich := (analytic_fredholm_dichotomy (isOpen_norm_gt _)
    (isConnected_outerAnnulus (essentialSpectralRadiusReal_nonneg T)) hDiff hFred).resolve_left
      fun hall ↦ hall z_ext hz_extU (isUnit_iff_bijective.mp hz_unit)
  exact ⟨fun K hK hKU ↦ by
      simpa only [fredholmSingularSet_sub_smul_eq] using hdich.2.2.2.1 K hK hKU,
    fun z₀ hz₀ hlt ↦ hdich.2.2.2.2.2.2.2.2.2 z₀
      (by rw [fredholmSingularSet_sub_smul_eq]; exact ⟨hz₀, hlt⟩)⟩

/-- Every spectral point `z₀ ∈ spectrum ℂ T` strictly outside the essential spectral-radius disk
is a finite-rank pole of `resolvent T`. -/
theorem hasFiniteRankResolventPole_of_essentialSpectralRadiusReal_lt {T : E →L[ℂ] E} {z₀ : ℂ}
    (hz₀ : z₀ ∈ spectrum ℂ T) (hlt : T.essentialSpectralRadiusReal < ‖z₀‖) :
    T.HasFiniteRankResolventPole z₀ :=
  (hasFiniteRankResolventPole_iff_hasFiniteRankPoleAt (isOpen_norm_gt _) hlt).mpr
    ⟨hz₀, (outer_analytic_fredholm_branch T).2 z₀ hz₀ hlt⟩

/-- If `T.essentialSpectralRadiusReal < ‖z₀‖`, then `z₀ ∉ browderSpectrum ℂ T`. -/
theorem notMem_browderSpectrum_of_essentialSpectralRadiusReal_lt {T : E →L[ℂ] E} {z₀ : ℂ}
    (hlt : T.essentialSpectralRadiusReal < ‖z₀‖) : z₀ ∉ browderSpectrum ℂ T := by
  by_cases hz₀ : z₀ ∈ spectrum ℂ T
  · exact (mem_spectrum_diff_browderSpectrum_of_hasFiniteRankResolventPole
      (hasFiniteRankResolventPole_of_essentialSpectralRadiusReal_lt hz₀ hlt)).2
  · exact fun hB ↦ hz₀ (browderSpectrum_subset_spectrum T hB)

/-- Every element of `browderSpectrum ℂ T` has modulus at most `T.essentialSpectralRadiusReal`. -/
theorem norm_le_essentialSpectralRadiusReal_of_mem_browderSpectrum {T : E →L[ℂ] E} {z₀ : ℂ}
    (hz₀ : z₀ ∈ browderSpectrum ℂ T) : ‖z₀‖ ≤ T.essentialSpectralRadiusReal :=
  not_lt.mp fun hlt ↦ notMem_browderSpectrum_of_essentialSpectralRadiusReal_lt hlt hz₀

/-- For every `κ > T.essentialSpectralRadiusReal`, `{μ ∈ spectrum ℂ T | κ ≤ ‖μ‖}` is finite. -/
theorem finite_spectrum_gt_essentialSpectralRadiusReal (T : E →L[ℂ] E) {κ : ℝ}
    (hκ : T.essentialSpectralRadiusReal < κ) : {μ ∈ spectrum ℂ T | κ ≤ ‖μ‖}.Finite := by
  let K : Set ℂ := Metric.closedBall 0 ‖T‖ ∩ (Metric.ball 0 κ)ᶜ
  have hK_cpt : IsCompact K := (isCompact_closedBall (0 : ℂ) ‖T‖).of_isClosed_subset
    (Metric.isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl) Set.inter_subset_left
  have hKU : K ⊆ {z : ℂ | T.essentialSpectralRadiusReal < ‖z‖} := fun z hz ↦
    hκ.trans_le (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)
  refine ((outer_analytic_fredholm_branch T).1 K hK_cpt hKU).subset fun z ⟨hzS, hzκ⟩ ↦ ?_
  have hle_rad : (‖z‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (gelfandRadius T) := by
    rw [← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital]
    exact le_biSup (fun k : ℂ ↦ (‖k‖₊ : ℝ≥0∞)) hzS
  rw [← ENNReal.ofReal_coe_nnreal] at hle_rad
  have hnorm_le : ‖z‖ ≤ ‖T‖ :=
    ((ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg T)).mp hle_rad).trans
      (gelfandRadius_le_norm T)
  exact ⟨⟨hzS, hκ.trans_le hzκ⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le,
    by simpa [Metric.mem_ball, dist_zero_right] using hzκ⟩

end OuterEssentialRadius

section QuasiCompactAndPowerConvergence

/-- **Compact-Power Characterization of Complex Quasi-Compact Operators**: `T : E →L[ℂ] E` is
quasi-compact (`T.essentialSpectralRadiusReal < 1`) iff some positive power `T ^ n` (`1 ≤ n`) lies
within operator-norm distance `< 1` of a compact operator `K : E →L[ℂ] E`. -/
theorem isQuasiCompactOperator_iff_exists_pow_compact_lt_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} :
    T.IsQuasiCompactOperator ↔
      ∃ (n : ℕ) (K : E →L[ℂ] E), 1 ≤ n ∧ IsCompactOperator K ∧ ‖T ^ n - K‖ < 1 := by
  refine ⟨fun hT ↦ ?_, fun ⟨n, K, hn1, hK, hlt⟩ ↦ ?_⟩
  · rw [isQuasiCompactOperator_iff] at hT
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_essentialNorm_pow_rpow_one_div T).eventually (gt_mem_nhds hT))
    let n := max N 1
    have hrpow : (T ^ n).essentialNorm ^ (1 / (n : ℝ)) < 1 := hN n (le_max_left N 1)
    have hess : (T ^ n).essentialNorm < 1 := by
      by_contra hge; exact not_le_of_gt hrpow (Real.one_le_rpow (not_lt.mp hge) (by positivity))
    obtain ⟨K, hK, hlt⟩ := essentialNorm_lt_iff.mp hess
    exact ⟨n, K, le_max_right N 1, hK, hlt⟩
  · rw [isQuasiCompactOperator_iff, essentialSpectralRadiusReal_def]
    have hpow : gelfandRadius (calkinMk ℂ E T) ^ n < 1 :=
      calc gelfandRadius (calkinMk ℂ E T) ^ n
          ≤ ‖calkinMk ℂ E T ^ n‖ :=
              gelfandRadius_pow_le_norm_pow _ (Nat.one_le_iff_ne_zero.mp hn1)
        _ = (T ^ n).essentialNorm := by rw [← map_pow, norm_calkinMk]
        _ ≤ ‖T ^ n - K‖ := essentialNorm_le_norm_sub _ hK
        _ < 1 := hlt
    by_contra hge; exact not_le_of_gt hpow (one_le_pow₀ (not_lt.mp hge))

/-- **Compact-Power Characterization of Real Quasi-Compact Operators**: for `T : F →L[ℝ] F` on a
real Banach space `F`, `T.complexify` is quasi-compact iff there exist `1 ≤ n` and a compact real
operator `C : F →L[ℝ] F` with `‖T ^ n - C‖ < 1`. -/
theorem isQuasiCompactOperator_complexify_iff_exists_pow_compact_lt_one {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : F →L[ℝ] F} :
    T.complexify.IsQuasiCompactOperator ↔
      ∃ (n : ℕ) (C : F →L[ℝ] F), 1 ≤ n ∧ IsCompactOperator C ∧ ‖T ^ n - C‖ < 1 := by
  refine ⟨fun hT ↦ ?_, fun ⟨n, C, hn1, hC, hlt⟩ ↦ ?_⟩
  · obtain ⟨n, K, hn1, hK, hlt⟩ := isQuasiCompactOperator_iff_exists_pow_compact_lt_one.mp hT
    have hess : (T ^ n).essentialNorm < 1 := by
      rw [← essentialNorm_complexify (T ^ n), complexify_pow]
      exact (essentialNorm_le_norm_sub _ hK).trans_lt hlt
    obtain ⟨C, hC, hltC⟩ := essentialNorm_lt_iff.mp hess
    exact ⟨n, C, hn1, hC, hltC⟩
  · refine isQuasiCompactOperator_iff_exists_pow_compact_lt_one.mpr
      ⟨n, C.complexify, hn1, hC.complexify, ?_⟩
    rwa [← complexify_pow, ← complexify_sub, norm_complexify]

private lemma gelfandRadius_le_one_of_powerBounded {A : Type*} [NormedRing A] {a : A}
    (hB : ∃ B : ℝ, ∀ n : ℕ, ‖a ^ n‖ ≤ B) : gelfandRadius a ≤ 1 := by
  obtain ⟨B, hB⟩ := hB; by_contra hgt; push Not at hgt
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually (eventually_gt_atTop (max B 1)))
  let n := max N 1
  linarith [hN n (le_max_left N 1),
    (gelfandRadius_pow_le_norm_pow a (by omega)).trans ((hB n).trans (le_max_left B 1))]

private lemma tendsto_pow_zero_of_forall_spectrum_norm_lt_one {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M] {S : M →L[ℂ] M}
    (hspec : ∀ μ ∈ spectrum ℂ S, ‖μ‖ < 1) : Tendsto (fun n : ℕ ↦ S ^ n) atTop (𝓝 0) := by
  have hrad : gelfandRadius S < 1 := by
    by_cases hne : (spectrum ℂ S).Nonempty
    · obtain ⟨μ₀, hμ₀, hmax⟩ :=
        (spectrum.isCompact S).exists_isMaxOn hne continuous_norm.continuousOn
      have hle : ENNReal.ofReal (gelfandRadius S) ≤ (‖μ₀‖₊ : ℝ≥0∞) := by
        rw [← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital]
        exact iSup₂_le fun μ hμ ↦ ENNReal.coe_le_coe.mpr (hmax hμ)
      rw [← ENNReal.ofReal_coe_nnreal] at hle
      exact ((ENNReal.ofReal_le_ofReal_iff (norm_nonneg μ₀)).mp hle).trans_lt (hspec μ₀ hμ₀)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : ENNReal.ofReal (gelfandRadius S) = 0 := by
        rw [← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital, hne]; simp
      linarith [ENNReal.ofReal_eq_zero.mp h0]
  let q := (gelfandRadius S + 1) / 2
  have hq_gt : gelfandRadius S < q := by dsimp [q]; linarith
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt S hq_gt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hC (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      ((gelfandRadius_nonneg S).trans hq_gt.le) (by dsimp [q]; linarith)).const_mul C)

private lemma exists_nilpotent_order_two_witness {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℂ M] {N : M →L[ℂ] M} (hN : N ≠ 0) :
    ∀ {p : ℕ}, N ^ p = 0 → ∃ w : M, N w ≠ 0 ∧ N (N w) = 0
  | 0, hp => (hN (by rw [← mul_one N, show (1 : M →L[ℂ] M) = 0 by simpa using hp, mul_zero])).elim
  | 1, hp => (hN (by simpa using hp)).elim
  | p + 2, hp => by
      by_cases hNp : N ^ (p + 1) = 0
      · exact exists_nilpotent_order_two_witness hN hNp
      · obtain ⟨x, hx⟩ : ∃ x : M, (N ^ (p + 1)) x ≠ 0 := by
          by_contra hall; push Not at hall; exact hNp (ext hall)
        refine ⟨(N ^ p) x, by rwa [← mul_apply_eq_comp, ← pow_succ'], ?_⟩
        change (N * (N * N ^ p)) x = 0; rw [← pow_succ', ← pow_succ', hp, zero_apply]

private lemma eq_one_of_spectrum_singleton_one_of_powerBounded {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M] {S : M →L[ℂ] M}
    (hspec : spectrum ℂ S = {1}) (hB : ∃ B : ℝ, ∀ n : ℕ, ‖S ^ n‖ ≤ B) : S = 1 := by
  let N : M →L[ℂ] M := S - 1
  obtain ⟨p, hp⟩ : ∃ p : ℕ, N ^ p = 0 := by
    obtain ⟨p₁, hp₁⟩ := Module.End.hasFiniteAscent_of_isNoetherian (N : Module.End ℂ M)
    obtain ⟨p₂, hp₂⟩ := Module.End.hasFiniteDescent_of_isArtinian (N : Module.End ℂ M)
    let p : ℕ := max (max p₁ p₂) 1; have hp_pos : 1 ≤ p := le_max_right _ _
    have ha := hp₁.mono ((le_max_left p₁ p₂).trans (le_max_left (max p₁ p₂) 1))
    have hd := hp₂.mono ((le_max_right p₁ p₂).trans (le_max_left (max p₁ p₂) 1))
    have hcompl := Module.End.isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha hd
    set R := LinearMap.range ((N : Module.End ℂ M) ^ p)
    have hR_bot : R = ⊥ := by
      by_contra hne; have : Nontrivial R := Submodule.nontrivial_iff_ne_bot.mpr hne
      have hR_inv : ∀ x ∈ R, S.toLinearMap x ∈ R := by
        rintro _ ⟨w, rfl⟩
        have hc : Commute S.toLinearMap (N : Module.End ℂ M) :=
          (Commute.refl S.toLinearMap).sub_right (Commute.one_right _)
        exact ⟨S.toLinearMap w, (DFunLike.congr_fun (hc.pow_right p).eq w).symm⟩
      obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (S.toLinearMap.restrict hR_inv)
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν
      rw [Module.End.mem_eigenspace_iff] at hv_mem
      have hSv : S (v : M) = ν • (v : M) := congrArg Subtype.val hv_mem
      have hν1 : ν = 1 := Set.mem_singleton_iff.mp <| hspec ▸ by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hu
        exact (Submodule.coe_eq_zero.not.mpr hv_ne)
          ((isUnit_iff_bijective.mp hu).injective (by simp [hSv]))
      rw [hν1, one_smul] at hSv
      have hv_ker : (v : M) ∈ LinearMap.ker ((N : Module.End ℂ M) ^ p) := by
        rw [LinearMap.mem_ker, ← Nat.sub_add_cancel hp_pos, pow_succ, mul_apply_eq_comp]
        have hNv : N (v : M) = 0 := by dsimp [N]; rw [sub_apply, one_apply_eq_self, hSv, sub_self]
        change ((N : Module.End ℂ M) ^ (p - 1)) (N (v : M)) = 0; rw [hNv, map_zero]
      exact hv_ne (Subtype.ext
        ((Submodule.mem_bot (R := ℂ)).mp (hcompl.disjoint.le_bot ⟨hv_ker, v.2⟩)))
    have hker_top : LinearMap.ker ((N : Module.End ℂ M) ^ p) = ⊤ := by
      have hcod := hcompl.codisjoint.eq_top; rwa [hR_bot, sup_bot_eq] at hcod
    refine ⟨p, ext fun x ↦ ?_⟩
    have hx : x ∈ LinearMap.ker ((N : Module.End ℂ M) ^ p) := hker_top ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, ← toLinearMap_pow] at hx
  have hN0 : N = 0 := by
    by_contra hN_ne
    obtain ⟨w, hNw, hN2w⟩ := exists_nilpotent_order_two_witness hN_ne hp
    have hiter : ∀ n : ℕ, (S ^ n) w = w + (n : ℂ) • N w := fun n ↦ by
      rw [show S = 1 + N by dsimp [N]; abel]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, add_apply, one_apply_eq_self, map_add, map_smul,
          hN2w, smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul]; abel
    obtain ⟨B, hB⟩ := hB; let B' := max B 0
    have hNw_pos : 0 < ‖N w‖ := norm_pos_iff.mpr hNw
    obtain ⟨n, hn⟩ := exists_nat_gt ((B' * ‖w‖ + ‖w‖) / ‖N w‖)
    have hlow : (n : ℝ) * ‖N w‖ - ‖w‖ ≤ ‖(S ^ n) w‖ := by
      rw [hiter n, add_comm]
      have h1 := norm_sub_norm_le ((n : ℂ) • N w) (-w)
      rwa [sub_neg_eq_add, norm_neg, norm_smul, Complex.norm_natCast] at h1
    have hup : ‖(S ^ n) w‖ ≤ B' * ‖w‖ := ((S ^ n).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ((hB n).trans (le_max_left B 0)) (norm_nonneg w))
    linarith [(div_lt_iff₀ hNw_pos).mp hn]
  exact sub_eq_zero.mp hN0

/-- **Uniform Power Convergence of Power-Bounded Quasi-Compact Operators**: if `T : E →L[ℂ] E`
is quasi-compact, power-bounded (`∃ B, ∀ n, ‖T ^ n‖ ≤ B`), and has no unit-modulus spectral
values other than `1`, then `T.IsUniformlyPowerConvergentOp`. -/
theorem isUniformlyPowerConvergentOp_of_isQuasiCompact_of_powerBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E}
    (hqc : T.IsQuasiCompactOperator) (hB : ∃ B : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ B)
    (hperiph : ∀ μ ∈ spectrum ℂ T, ‖μ‖ = 1 → μ = 1) : T.IsUniformlyPowerConvergentOp := by
  have hrad_le : gelfandRadius T ≤ 1 := gelfandRadius_le_one_of_powerBounded hB
  have hlt_of_ne : ∀ μ ∈ spectrum ℂ T, μ ≠ 1 → ‖μ‖ < 1 := fun μ hμ hne ↦ by
    have hle_rad : (‖μ‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (gelfandRadius T) := by
      rw [← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital]
      exact le_biSup (fun k : ℂ ↦ (‖k‖₊ : ℝ≥0∞)) hμ
    rw [← ENNReal.ofReal_coe_nnreal] at hle_rad
    exact lt_of_le_of_ne
      (((ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg T)).mp hle_rad).trans hrad_le)
      fun heq ↦ hne (hperiph μ hμ heq)
  by_cases h1 : (1 : ℂ) ∈ spectrum ℂ T
  · have hpole : T.HasFiniteRankResolventPole 1 :=
      hasFiniteRankResolventPole_of_essentialSpectralRadiusReal_lt h1
        (by simpa using isQuasiCompactOperator_iff.mp hqc)
    have hiso := hpole.hasResolventPole.isIsolatedSpectralPoint
    obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
    let P := (T.toLinearMap.toPMap ⊤).rieszProjection C
    let M := LinearMap.range P.toLinearMap; let N := LinearMap.ker P.toLinearMap
    have hP_pt : (T.toLinearMap.toPMap ⊤).pointRieszProjection 1 = P :=
      LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC
    have : FiniteDimensional ℂ
        (LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection 1).toLinearMap) :=
      finiteDimensional_range_of_hasFiniteRankResolventPole hpole
    have hM_fin : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le
      (congrArg (fun Q : E →L[ℂ] E ↦ LinearMap.range Q.toLinearMap) hP_pt.symm).le
    have : CompleteSpace N := (LinearPMap.isClosed_ker_rieszProjection _ C).completeSpace_coe
    let T_M : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC
    obtain ⟨hN_inv, hTN_spec⟩ := spectrum_restrict_ker_rieszProjection hC
    let T_N : N →L[ℂ] N := (T.comp N.subtypeL).codRestrict N fun x ↦ hN_inv x x.2
    have hTM_pow : ∀ (n : ℕ) (u : M), ((T_M ^ n) u : E) = (T ^ n) (u : E) := fun n ↦ by
      induction n with
      | zero => intro u; rfl
      | succ n ih =>
        intro u
        have hc : (T_M ((T_M ^ n) u) : E) = T ((T_M ^ n) u : E) :=
          LinearPMap.coe_spectralPartOnRange_apply hC ((T_M ^ n) u)
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hc, ih u]
    have hTN_pow : ∀ (n : ℕ) (v : N), ((T_N ^ n) v : E) = (T ^ n) (v : E) := fun n ↦ by
      induction n with
      | zero => intro v; rfl
      | succ n ih =>
        intro v; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change T (((T_N ^ n) v : N) : E) = T ((T ^ n) (v : E)); rw [ih v]
    obtain ⟨B, hB_bound⟩ := hB
    have hTM_eq_one : T_M = 1 := eq_one_of_spectrum_singleton_one_of_powerBounded
      (LinearPMap.spectrum_spectralPartOnRange hC) ⟨max B 0, fun n ↦
        (T_M ^ n).opNorm_le_bound (le_max_right B 0) fun u ↦ by
          change ‖((T_M ^ n) u : E)‖ ≤ max B 0 * ‖(u : E)‖; rw [hTM_pow n u]
          exact ((T ^ n).le_opNorm (u : E)).trans
            (mul_le_mul_of_nonneg_right ((hB_bound n).trans (le_max_left B 0)) (norm_nonneg _))⟩
    have hTP : ∀ (n : ℕ) (x : E), (T ^ n) (P x) = P x := fun n x ↦ by
      have hu := hTM_pow n ⟨P x, ⟨x, rfl⟩⟩
      rw [hTM_eq_one, one_pow, one_apply_eq_self] at hu; exact hu.symm
    have hTN_zero : Tendsto (fun n : ℕ ↦ T_N ^ n) atTop (𝓝 0) :=
      tendsto_pow_zero_of_forall_spectrum_norm_lt_one fun μ hμ ↦ by
        rw [hTN_spec] at hμ; exact hlt_of_ne μ hμ.1 (Set.mem_singleton_iff.not.mp hμ.2)
    let Q_N : E →L[ℂ] N := (1 - P).codRestrict N fun x ↦ by
      change P (x - P x) = 0; rw [map_sub, LinearPMap.rieszProjection_apply_idem hC, sub_self]
    let Φ_N : (N →L[ℂ] N) →L[ℂ] (E →L[ℂ] E) :=
      (ContinuousLinearMap.compL ℂ E N E N.subtypeL).comp ((compL ℂ E N N).flip Q_N)
    have hpow_eq : ∀ n : ℕ, T ^ n = P + Φ_N (T_N ^ n) := fun n ↦ ext fun x ↦ by
      conv_lhs => rw [show x = P x + (Q_N x : E) by change x = P x + (x - P x); abel, map_add]
      rw [hTP n x, ← hTN_pow n (Q_N x)]; rfl
    have hlim : Tendsto (fun n : ℕ ↦ P + Φ_N (T_N ^ n)) atTop (𝓝 P) := by
      simpa using (tendsto_const_nhds (x := P)).add (Φ_N.continuous.tendsto 0 |>.comp hTN_zero)
    exact isUniformlyPowerConvergentOp_iff.mpr ⟨P, hlim.congr fun n ↦ (hpow_eq n).symm⟩
  · exact isUniformlyPowerConvergentOp_iff.mpr
      ⟨0, tendsto_pow_zero_of_forall_spectrum_norm_lt_one fun μ hμ ↦
        hlt_of_ne μ hμ fun hμ1 ↦ h1 (hμ1 ▸ hμ)⟩

/-- **Real Banach Quasi-Compact Uniform Power Convergence Corollary**: if `T : F →L[ℝ] F` has
quasi-compact complexification `T.complexify`, is power-bounded, and every unit-modulus spectral
point of `T.complexify` equals `1`, then `T.IsUniformlyPowerConvergentOp`. -/
theorem isUniformlyPowerConvergentOp_of_complexify_isQuasiCompact {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : F →L[ℝ] F}
    (hqc : T.complexify.IsQuasiCompactOperator) (hB : ∃ B : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ B)
    (hperiph : ∀ μ ∈ spectrum ℂ T.complexify, ‖μ‖ = 1 → μ = 1) :
    T.IsUniformlyPowerConvergentOp := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨L, hL⟩ := isUniformlyPowerConvergentOp_iff.mp <|
    isUniformlyPowerConvergentOp_of_isQuasiCompact_of_powerBounded hqc
      ⟨B, fun n ↦ by rw [← complexify_pow, norm_complexify]; exact hB n⟩ hperiph
  let projRe : (TauCeti.Complexification F →L[ℂ] TauCeti.Complexification F) → (F →L[ℝ] F) :=
    fun A ↦ (TauCeti.Complexification.reCLM F).comp
      ((A.restrictScalars ℝ).comp (TauCeti.Complexification.ofRealLI F).toContinuousLinearMap)
  refine isUniformlyPowerConvergentOp_iff.mpr ⟨projRe L, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hL ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hL
  refine opNorm_le_bound (T ^ n - projRe L) (norm_nonneg (T.complexify ^ n - L)) fun x ↦ ?_
  have hTn : (T.complexify ^ n) (TauCeti.Complexification.ofReal x) =
      TauCeti.Complexification.ofReal ((T ^ n) x) := by rw [← complexify_pow, complexify_ofReal]
  have hproj : projRe L x = (L (TauCeti.Complexification.ofReal x)).re := by simp [projRe]
  rw [show (T ^ n - projRe L) x =
      ((T.complexify ^ n - L) (TauCeti.Complexification.ofReal x)).re by
    rw [sub_apply, hproj, sub_apply, TauCeti.Complexification.sub_re, hTn,
      TauCeti.Complexification.ofReal_re]]
  calc ‖((T.complexify ^ n - L) (TauCeti.Complexification.ofReal x)).re‖
      ≤ ‖(T.complexify ^ n - L) (TauCeti.Complexification.ofReal x)‖ :=
        TauCeti.Complexification.norm_re_le _
    _ ≤ ‖T.complexify ^ n - L‖ * ‖TauCeti.Complexification.ofReal x‖ :=
        (T.complexify ^ n - L).le_opNorm _
    _ = ‖T.complexify ^ n - L‖ * ‖x‖ := by rw [TauCeti.Complexification.norm_ofReal]

end QuasiCompactAndPowerConvergence

/-! ### Section 4: Concrete Infinite-Dimensional Witnesses on `ℓ²(ℕ, ℂ)` -/

section LpTwoWitnesses

/-- Finite-rank `2 × 2` Jordan block at eigenvalue `1` on coordinates `{0, 1}` of `ℓ²(ℕ, ℂ)`. -/
noncomputable def lpJordanBlockOne : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lpCoordProjZero +
    (toSpanSingleton ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ))).comp
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1) +
    (toSpanSingleton ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))).comp
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1)

theorem lpJordanBlockOne_def :
    lpJordanBlockOne = lpCoordProjZero +
      (toSpanSingleton ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ))).comp
        (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1) +
      (toSpanSingleton ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))).comp
        (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1) := by rfl

@[simp, grind =] theorem lpJordanBlockOne_apply (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpJordanBlockOne v = lpCoordProjZero v +
      (v 1) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) +
      (v 1) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) := by rfl

private noncomputable def lpRankOne (i j : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (toSpanSingleton ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ))).comp
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 j)

@[simp] private lemma lpRankOne_apply (i j : ℕ) (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpRankOne i j v = (v j) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ) := rfl

private lemma lpRankOne_mul (i j k l : ℕ) :
    lpRankOne i j * lpRankOne k l = if j = k then lpRankOne i l else 0 := by
  ext v n; simp only [mul_def, comp_apply, lpRankOne_apply]
  have heval : ((v l) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) j =
      if j = k then v l else 0 := by
    by_cases hjk : j = k <;> simp [lp.single_apply, hjk]
  rw [heval]; split_ifs <;> simp

private lemma hasFiniteRange_and_compact_lpRankOne (i j : ℕ) :
    LinearMap.HasFiniteRange (lpRankOne i j).toLinearMap ∧ IsCompactOperator (lpRankOne i j) := by
  let e : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ)
  have hle : LinearMap.range (lpRankOne i j).toLinearMap ≤ Submodule.span ℂ {e} := by
    rintro _ ⟨v, rfl⟩; exact Submodule.mem_span_singleton.mpr ⟨v j, rfl⟩
  have : FiniteDimensional ℂ (LinearMap.range (lpRankOne i j).toLinearMap) :=
    Submodule.finiteDimensional_of_le hle
  refine ⟨Module.Finite.iff_fg.mp inferInstance, isCompactOperator_of_tendsto_singularValue ?_⟩
  have h0 : (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 j).singularValue 1 = 0 :=
    singularValue_eq_zero_of_rank_le ((LinearMap.rank_le_range _).trans (by simp))
  have h1 : (lpRankOne i j).singularValue 1 = 0 := nonpos_iff_eq_zero.mp <|
    (singularValue_comp_le_left _ _ 1).trans_eq (by rw [h0, mul_zero])
  exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦
    nonpos_iff_eq_zero.mp (((lpRankOne i j).antitone_singularValue hn).trans h1.le)

/-- **Witness 1 (Order-`1` finite-rank Browder pole & quasi-compact power convergence)**: on
`lp (fun _ : ℕ ↦ ℂ) 2`, `lpCoordProjZero` is quasi-compact and uniformly power convergent, has a
finite-rank resolvent pole of order `1` at `1` (`1 ∈ σ \ σ_B`), and satisfies `0 ∈ σ_B`. -/
theorem lpCoordProjZero_browderPole_witness :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧ Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      lpCoordProjZero.HasFiniteRankResolventPoleOfOrder 1 1 ∧
      (1 : ℂ) ∈ spectrum ℂ lpCoordProjZero \ browderSpectrum ℂ lpCoordProjZero ∧
      (0 : ℂ) ∈ browderSpectrum ℂ lpCoordProjZero ∧
      ¬ lpCoordProjZero.HasFiniteRankResolventPole 0 ∧
      lpCoordProjZero.IsQuasiCompactOperator ∧ lpCoordProjZero.IsUniformlyPowerConvergentOp := by
  have hinf : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    nontrivial_calkinAlgebra_iff.mp instNontrivialCalkinAlgebraL2Complex
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦
    (one_ne_zero (α := ℂ)) (by simpa using congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h)⟩
  have hqc := IsQuasiCompactOperator.of_isCompactOperator isCompactOperator_lpCoordProjZero
  have hpow : ∀ n : ℕ, 1 ≤ n → lpCoordProjZero ^ n = lpCoordProjZero := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k _ ih => rw [pow_succ', ih, lpCoordProjZero_mul_self]
  have htend : Tendsto (fun n : ℕ ↦ lpCoordProjZero ^ n) atTop (𝓝 lpCoordProjZero) :=
    (tendsto_const_nhds (x := lpCoordProjZero)).congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n hn; exact (hpow n hn).symm
  have hconv : lpCoordProjZero.IsUniformlyPowerConvergentOp :=
    isUniformlyPowerConvergentOp_iff.mpr ⟨lpCoordProjZero, htend⟩
  have hlim_eq : lpCoordProjZero.powerLimit = lpCoordProjZero :=
    powerLimit_eq_of_tendsto fun x ↦ (continuous_eval_const x).tendsto _ |>.comp htend
  have hP0_ne : lpCoordProjZero ≠ 0 := fun h0 ↦ by
    have he := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0)
      (DFunLike.congr_fun h0 (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)))
    simp [lpCoordProjZero_apply, lp.single_apply] at he
  have hlim_ne : lpCoordProjZero.powerLimit ≠ 0 := by rw [hlim_eq]; exact hP0_ne
  have hsp := hconv.isSimpleSpectralPole_one hlim_ne
  have hproj := (hconv.pointRieszProjection_one_eq_powerLimit hlim_ne).trans hlim_eq
  have hfin : LinearMap.HasFiniteRange lpCoordProjZero.toLinearMap := by
    rw [lpCoordProjZero_def]; exact (hasFiniteRange_and_compact_lpRankOne 0 0).1
  have hpole1 : lpCoordProjZero.HasFiniteRankResolventPoleOfOrder 1 1 :=
    hasFiniteRankResolventPoleOfOrder_one_iff_isSimpleSpectralPole.mpr ⟨hsp, by rwa [hproj]⟩
  have h0_ess : (0 : ℂ) ∈ essentialSpectrum ℂ lpCoordProjZero := by
    rw [zero_mem_essentialSpectrum_iff]; intro hF
    have hu := isUnit_calkinMk_iff_isFredholm.mpr hF
    rw [calkinMk_eq_zero_iff.mpr isCompactOperator_lpCoordProjZero] at hu
    exact not_isUnit_zero hu
  have h0_brow := essentialSpectrum_subset_browderSpectrum lpCoordProjZero h0_ess
  exact ⟨hinf, hnt, hpole1, mem_spectrum_diff_browderSpectrum_of_hasFiniteRankResolventPole
    ⟨1, hpole1⟩, h0_brow,
    fun hp ↦ (mem_spectrum_diff_browderSpectrum_of_hasFiniteRankResolventPole hp).2 h0_brow,
    hqc, hconv⟩

/-- **Witness 2 (Order-`2` finite-rank Browder pole & sharpness of power-boundedness)**: on
`lp (fun _ : ℕ ↦ ℂ) 2`, `lpJordanBlockOne` has a finite-rank resolvent pole of order `2` at `1`
(`1 ∈ σ \ σ_B`, not a simple pole), is quasi-compact with peripheral spectrum `{1}`, yet fails to
be uniformly power convergent. -/
theorem lpJordanBlockOne_order_two_pole_witness :
    lpJordanBlockOne.HasFiniteRankResolventPoleOfOrder 1 2 ∧
      (1 : ℂ) ∈ spectrum ℂ lpJordanBlockOne \ browderSpectrum ℂ lpJordanBlockOne ∧
      ¬ (lpJordanBlockOne.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1 ∧
      lpJordanBlockOne.IsQuasiCompactOperator ∧
      (∀ μ ∈ spectrum ℂ lpJordanBlockOne, ‖μ‖ = 1 → μ = 1) ∧
      ¬ lpJordanBlockOne.IsUniformlyPowerConvergentOp := by
  let P₀₁ := lpRankOne 0 0 + lpRankOne 1 1; let N₀₁ := lpRankOne 0 1
  set Q₀₁ := 1 - P₀₁ with hQ01_def
  have hJ : lpJordanBlockOne = P₀₁ + N₀₁ := by rw [lpJordanBlockOne_def, lpCoordProjZero_def]; rfl
  have hP01_idem : P₀₁ * P₀₁ = P₀₁ := by
    dsimp [P₀₁]; rw [mul_add, add_mul, add_mul, lpRankOne_mul, lpRankOne_mul, lpRankOne_mul,
      lpRankOne_mul]; simp
  have hPN : P₀₁ * N₀₁ = N₀₁ := by
    dsimp [P₀₁, N₀₁]; rw [add_mul, lpRankOne_mul, lpRankOne_mul]; simp
  have hNP : N₀₁ * P₀₁ = N₀₁ := by
    dsimp [P₀₁, N₀₁]; rw [mul_add, lpRankOne_mul, lpRankOne_mul]; simp
  have hN2 : N₀₁ * N₀₁ = 0 := by dsimp [N₀₁]; rw [lpRankOne_mul]; simp
  have hPQ : P₀₁ * Q₀₁ = 0 := by rw [hQ01_def, mul_sub, mul_one, hP01_idem, sub_self]
  have hQP : Q₀₁ * P₀₁ = 0 := by rw [hQ01_def, sub_mul, one_mul, hP01_idem, sub_self]
  have hQQ : Q₀₁ * Q₀₁ = Q₀₁ := by rw [hQ01_def, sub_mul, one_mul, hPQ, sub_zero, ← hQ01_def]
  have hNQ : N₀₁ * Q₀₁ = 0 := by rw [hQ01_def, mul_sub, mul_one, hNP, sub_self]
  have hQN : Q₀₁ * N₀₁ = 0 := by rw [hQ01_def, sub_mul, one_mul, hPN, sub_self]
  have hN_ne : N₀₁ ≠ 0 := fun h0 ↦ by
    have he0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0)
      (DFunLike.congr_fun h0 (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)))
    simp [N₀₁, lp.single_apply] at he0
  have hres_inv : ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      let Rz := (z - 1)⁻¹ • P₀₁ + ((z - 1) ^ 2)⁻¹ • N₀₁ + z⁻¹ • Q₀₁
      z ∈ resolventSet ℂ lpJordanBlockOne ∧ resolvent lpJordanBlockOne z = Rz := by
    intro z hz0 hz1; have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    set A₁ := (z - 1) • P₀₁ - N₀₁ with hA1_def
    set B₁ := (z - 1)⁻¹ • P₀₁ + ((z - 1) ^ 2)⁻¹ • N₀₁ with hB1_def
    have hsplit : z • 1 - lpJordanBlockOne = A₁ + z • Q₀₁ := by
      rw [hJ, hA1_def, hQ01_def]; module
    have hAB : A₁ * B₁ = P₀₁ := by
      rw [hA1_def, hB1_def, sub_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
        mul_smul_comm, mul_smul_comm, hP01_idem, hPN, hNP, hN2, mul_inv_cancel₀ hz1',
        show (z - 1) * ((z - 1) ^ 2)⁻¹ = (z - 1)⁻¹ by field_simp [hz1']]; module
    have hBA : B₁ * A₁ = P₀₁ := by
      rw [hA1_def, hB1_def, add_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_assoc,
        smul_mul_smul_comm, smul_mul_assoc, hP01_idem, hPN, hNP, hN2, inv_mul_cancel₀ hz1',
        show ((z - 1) ^ 2)⁻¹ * (z - 1) = (z - 1)⁻¹ by field_simp [hz1']]; module
    have hAQ : A₁ * (z⁻¹ • Q₀₁) = 0 := by
      rw [hA1_def, sub_mul, smul_mul_smul_comm, mul_smul_comm, hPQ, hNQ]; module
    have hQA : (z • Q₀₁) * B₁ = 0 := by
      rw [hB1_def, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, hQP, hQN]; module
    have hQB : (z⁻¹ • Q₀₁) * A₁ = 0 := by
      rw [hA1_def, mul_sub, smul_mul_smul_comm, smul_mul_assoc, hQP, hQN]; module
    have hBQ : B₁ * (z • Q₀₁) = 0 := by
      rw [hB1_def, add_mul, smul_mul_smul_comm, smul_mul_smul_comm, hPQ, hNQ]; module
    refine mem_resolventSet_and_resolvent_eq ?_ ?_
    · rw [hsplit, add_mul, mul_add A₁ B₁ _, mul_add (z • Q₀₁) B₁ _, hAB, hAQ, hQA,
        smul_mul_smul_comm, hQQ, mul_inv_cancel₀ hz0, hQ01_def]; module
    · rw [hsplit, add_mul, mul_add B₁ A₁ _, mul_add (z⁻¹ • Q₀₁) A₁ _, hBA, hBQ, hQB,
        smul_mul_smul_comm, hQQ, inv_mul_cancel₀ hz0, hQ01_def]; module
  have hz_ne_zero : ∀ {z : ℂ}, z ∈ Metric.ball (1 : ℂ) 1 → z ≠ 0 := by
    intro z hzb h0; rw [h0, Metric.mem_ball, dist_zero_left, norm_one] at hzb; linarith
  have h00 := hasFiniteRange_and_compact_lpRankOne 0 0
  have h11 := hasFiniteRange_and_compact_lpRankOne 1 1
  have h01 := hasFiniteRange_and_compact_lpRankOne 0 1
  have hP01_fin : LinearMap.HasFiniteRange P₀₁.toLinearMap := by
    have hle : LinearMap.range P₀₁.toLinearMap ≤
        LinearMap.range (lpRankOne 0 0).toLinearMap ⊔
          LinearMap.range (lpRankOne 1 1).toLinearMap := by
      rintro _ ⟨v, rfl⟩; exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
    have : FiniteDimensional ℂ (LinearMap.range (lpRankOne 0 0).toLinearMap) :=
      Module.Finite.iff_fg.mpr h00.1
    have : FiniteDimensional ℂ (LinearMap.range (lpRankOne 1 1).toLinearMap) :=
      Module.Finite.iff_fg.mpr h11.1
    have : FiniteDimensional ℂ (LinearMap.range P₀₁.toLinearMap) :=
      Submodule.finiteDimensional_of_le hle
    exact Module.Finite.iff_fg.mp inferInstance
  let A : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    fun k ↦ if k = 0 then P₀₁ else N₀₁
  have hpole2 : lpJordanBlockOne.HasFiniteRankResolventPoleOfOrder 1 2 := by
    refine ⟨by omega, A, by simpa [A] using hN_ne,
      fun k _ ↦ by dsimp [A]; split_ifs <;> [exact hP01_fin; exact h01.1],
      1, zero_lt_one, fun z hz ↦ (hres_inv z (hz_ne_zero hz.1) hz.2).1,
      fun z ↦ z⁻¹ • Q₀₁,
      fun z hz ↦ (analyticAt_id.inv (hz_ne_zero hz)).smul analyticAt_const, fun z hz ↦ ?_⟩
    rw [(hres_inv z (hz_ne_zero hz.1) hz.2).2, Finset.sum_range_succ, Finset.sum_range_one]
    simp [A]
  have hnot_simple : ¬ (lpJordanBlockOne.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1 :=
    fun hsp ↦ by
      have heq := hpole2.hasResolventPoleOfOrder.order_unique
        (hasResolventPoleOfOrder_one_iff_isSimpleSpectralPole.mpr hsp)
      omega
  have hqc : lpJordanBlockOne.IsQuasiCompactOperator := by
    rw [hJ]; exact IsQuasiCompactOperator.of_isCompactOperator ((h00.2.add h11.2).add h01.2)
  have hperiph : ∀ μ ∈ spectrum ℂ lpJordanBlockOne, ‖μ‖ = 1 → μ = 1 := fun μ hμ hnorm ↦ by
    by_contra hne1
    have hne0 : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    exact hμ (hres_inv μ hne0 hne1).1
  have hnot_conv : ¬ lpJordanBlockOne.IsUniformlyPowerConvergentOp := fun hconv ↦ by
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
    have hJe0 : lpJordanBlockOne e₀ = e₀ := by
      ext k; by_cases hk0 : k = 0
      · subst hk0; simp [e₀, lpJordanBlockOne_apply, lpCoordProjZero_apply, lp.single_apply]
      · simp [e₀, lpJordanBlockOne_apply, lpCoordProjZero_apply, lp.single_apply, hk0]
    have hPe0 : lpJordanBlockOne.powerLimit e₀ = e₀ :=
      (hconv.isStronglyPowerConvergentOp.apply_eq_self_iff_powerLimit_eq e₀).mp hJe0
    have hP_ne : lpJordanBlockOne.powerLimit ≠ 0 := fun h0 ↦ by
      have h0e0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0)
        ((show lpJordanBlockOne.powerLimit e₀ = 0 by rw [h0, zero_apply]).symm.trans hPe0)
      simp [e₀, lp.single_apply] at h0e0
    exact hnot_simple (hconv.isSimpleSpectralPole_one hP_ne)
  exact ⟨hpole2, mem_spectrum_diff_browderSpectrum_of_hasFiniteRankResolventPole ⟨2, hpole2⟩,
    hnot_simple, hqc, hperiph, hnot_conv⟩

/-- **Witness 3 (Infinite-rank simple pole on `ℓ²(ℕ, ℂ)`)**: the identity operator
`1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2` has a resolvent pole of order `1` (hence a
simple spectral pole) at `1`, yet does not have a finite-rank resolvent pole at `1` and satisfies
`(1 : ℂ) ∈ browderSpectrum ℂ 1`. -/
theorem id_lpTwo_infiniteRank_pole_witness :
    let I_lp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 1
    I_lp.HasResolventPoleOfOrder 1 1 ∧ (I_lp.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1 ∧
      ¬ I_lp.HasFiniteRankResolventPole 1 ∧ (1 : ℂ) ∈ browderSpectrum ℂ I_lp := by
  let I_lp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 1
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦
    (one_ne_zero (α := ℂ)) (by simpa using congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h)⟩
  have htend : Tendsto (fun n : ℕ ↦ I_lp ^ n) atTop (𝓝 I_lp) := by simp [I_lp]
  have hconv : I_lp.IsUniformlyPowerConvergentOp :=
    isUniformlyPowerConvergentOp_iff.mpr ⟨I_lp, htend⟩
  have hlim_eq : I_lp.powerLimit = I_lp :=
    powerLimit_eq_of_tendsto fun x ↦ (continuous_eval_const x).tendsto _ |>.comp htend
  have hlim_ne : I_lp.powerLimit ≠ 0 := by rw [hlim_eq]; exact one_ne_zero
  have hsp : (I_lp.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1 :=
    hconv.isSimpleSpectralPole_one hlim_ne
  have hpole : I_lp.HasResolventPoleOfOrder 1 1 :=
    hasResolventPoleOfOrder_one_iff_isSimpleSpectralPole.mpr hsp
  have h1_ess : (1 : ℂ) ∈ essentialSpectrum ℂ I_lp := by
    rw [mem_essentialSpectrum_iff, one_smul, show I_lp - 1 = 0 by dsimp [I_lp]; abel]
    intro h0F; have hunit := isUnit_calkinMk_iff_isFredholm.mpr h0F
    rw [map_zero] at hunit; exact not_isUnit_zero hunit
  have h1_brow := essentialSpectrum_subset_browderSpectrum I_lp h1_ess
  exact ⟨hpole, hsp,
    fun hp ↦ (mem_spectrum_diff_browderSpectrum_of_hasFiniteRankResolventPole hp).2 h1_brow,
    h1_brow⟩

end LpTwoWitnesses

end ContinuousLinearMap
