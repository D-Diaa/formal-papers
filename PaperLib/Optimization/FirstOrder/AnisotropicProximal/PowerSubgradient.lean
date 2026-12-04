/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AnisotropicProximal.PowerNorm

import PaperLib.Optimization.FirstOrder.AnisotropicProximal.UniformConvexity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# $\varepsilon$-Subdifferentials, Doikov Weights, and Inexact Power Proximal Convergence

This module formalizes the $\varepsilon$-subdifferential calculus, Doikov averaging weight
sequences, one-step descent inequalities, and global $\mathcal{O}(k^{-p})$ convergence rates for
the inexact power proximal point method under $\varepsilon$-subgradient tolerances on
`EuclideanSpace ℝ (Fin m)` in both `.euclidean` ($\ell^2$) and `.lp` ($\ell^{p+1}$) geometries.

## Main declarations

- **$\varepsilon$-subdifferential (`PaperLib.Optimization.epsSubdiff`)**:
  `PaperLib.Optimization.epsSubdiff_def`, `PaperLib.Optimization.mem_epsSubdiff_iff`,
  `PaperLib.Optimization.ne_bot_of_mem_epsSubdiff`,
  `PaperLib.Optimization.ne_top_of_mem_epsSubdiff`,
  `PaperLib.Optimization.nonneg_of_mem_epsSubdiff`,
  `PaperLib.Optimization.epsSubdiff_eq_empty_of_neg`,
  `PaperLib.Optimization.epsSubdiff_zero_eq_subdifferential`,
  `PaperLib.Optimization.subdifferential_subset_epsSubdiff`,
  `PaperLib.Optimization.epsSubdiff_mono`,
  `PaperLib.Optimization.mem_epsSubdiff_iff_forall_toReal`.
- **Doikov weight sequence (`PaperLib.Optimization.doikovWeightA`,
  `PaperLib.Optimization.doikovWeightStep`)**:
  `PaperLib.Optimization.doikovWeightA_def`, `PaperLib.Optimization.doikovWeightA_zero`,
  `PaperLib.Optimization.doikovWeightA_nonneg`, `PaperLib.Optimization.doikovWeightA_pos`,
  `PaperLib.Optimization.doikovWeightA_one`, `PaperLib.Optimization.doikovWeightStep_def`,
  `PaperLib.Optimization.doikovWeightStep_zero`, `PaperLib.Optimization.doikovWeightStep_one`,
  `PaperLib.Optimization.doikovWeightStep_succ`, `PaperLib.Optimization.doikovWeightStep_pos`,
  `PaperLib.Optimization.sum_Icc_doikovWeightStep_eq`,
  `PaperLib.Optimization.doikovWeightStep_le_mul_rpow`,
  `PaperLib.Optimization.doikovWeightStep_rpow_div_le`,
  `PaperLib.Optimization.sum_doikovWeightStep_rpow_div_le`.
- **One-step inexact power proximal decrease**:
  `PaperLib.Optimization.inexact_power_ppm_decrease_full`,
  `PaperLib.Optimization.toReal_inexact_power_ppm_decrease_full`,
  `PaperLib.Optimization.inexact_power_ppm_decrease`,
  `PaperLib.Optimization.toReal_inexact_power_ppm_decrease`.
- **Global $\mathcal{O}(k^{-p})$ convergence under $\varepsilon$-subgradients**:
  `PaperLib.Optimization.inexact_power_ppm_averaging_rate`,
  `PaperLib.Optimization.inexact_power_ppm_simple_rate`.

## References

- R. T. Rockafellar, *Monotone Operators and the Proximal Point Algorithm*, SIAM J. Control Optim.
  14 (1976), 877–898, doi:10.1137/0314056.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.
- H. H. Bauschke, J. Bolte, and M. Teboulle, *A Descent Lemma Beyond Lipschitz Gradient
  Continuity: First-Order Methods Revisited and Applications*, Math. Oper. Res. (2017),
  doi:10.1287/moor.2016.0817.
- Yu. E. Nesterov, *Lectures on Convex Optimization*, Springer, 2018,
  doi:10.1007/978-3-319-91578-4.
-/

public section

open Filter Set Topology
open VariationalAnalysis (InGamma0 halfNormSq halfNormSq_apply inGamma0_halfNormSq
  subdifferential_halfNormSq)
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### $\varepsilon$-subdifferential -/

section EpsSubdiff

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The $\varepsilon$-subdifferential $\partial_\varepsilon f(x)$ of `f : E → EReal` at `x : E`
relative to a bilinear pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`: the set of vectors `v : F` such that
`f x` is finite and `f x + (B (z - x) v - eps) ≤ f z` for every `z : E`. -/
def epsSubdiff (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (eps : ℝ) (x : E) : Set F :=
  {v : F | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ z : E, f x + ((B (z - x) v - eps : ℝ) : EReal) ≤ f z}

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {eps : ℝ} {x : E} {v : F}

/-- Definitional unfolding of `PaperLib.Optimization.epsSubdiff`. -/
theorem epsSubdiff_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (eps : ℝ) (x : E) :
    epsSubdiff B f eps x =
      {v : F | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ z : E, f x + ((B (z - x) v - eps : ℝ) : EReal) ≤ f z} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.epsSubdiff`. -/
@[grind =]
theorem mem_epsSubdiff_iff :
    v ∈ epsSubdiff B f eps x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ z : E, f x + ((B (z - x) v - eps : ℝ) : EReal) ≤ f z := by
  exact Iff.rfl

/-- If `epsSubdiff B f eps x` is inhabited at `x`, then `f x ≠ ⊥`. -/
theorem ne_bot_of_mem_epsSubdiff (h : v ∈ epsSubdiff B f eps x) : f x ≠ ⊥ :=
  h.1

/-- If `epsSubdiff B f eps x` is inhabited at `x`, then `f x ≠ ⊤`. -/
theorem ne_top_of_mem_epsSubdiff (h : v ∈ epsSubdiff B f eps x) : f x ≠ ⊤ :=
  h.2.1

/-- Testing the defining inequality at `z = x` forces `0 ≤ eps` whenever `epsSubdiff B f eps x`
is nonempty. -/
theorem nonneg_of_mem_epsSubdiff (h : v ∈ epsSubdiff B f eps x) : 0 ≤ eps := by
  have hzx := h.2.2 x
  rw [sub_self, map_zero, LinearMap.zero_apply, zero_sub,
    ← EReal.coe_toReal h.2.1 h.1, ← EReal.coe_add, EReal.coe_le_coe_iff] at hzx
  linarith

/-- Whenever `eps < 0`, the $\varepsilon$-subdifferential `epsSubdiff B f eps x` is empty. -/
theorem epsSubdiff_eq_empty_of_neg (heps : eps < 0) : epsSubdiff B f eps x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hv ↦ not_le_of_gt heps (nonneg_of_mem_epsSubdiff B hv)

/-- At `eps = 0`, `epsSubdiff` coincides with `TauCeti.subdifferential`. -/
theorem epsSubdiff_zero_eq_subdifferential :
    epsSubdiff B f 0 x = TauCeti.subdifferential B f x := by
  ext w
  simp [mem_epsSubdiff_iff, TauCeti.mem_subdifferential_iff]

/-- Every exact subgradient is an $\varepsilon$-subgradient for `0 ≤ eps`. -/
theorem subdifferential_subset_epsSubdiff (heps : 0 ≤ eps) :
    TauCeti.subdifferential B f x ⊆ epsSubdiff B f eps x := by
  intro w hw
  rw [TauCeti.mem_subdifferential_iff] at hw
  refine ⟨hw.1, hw.2.1, fun z ↦ le_trans (add_le_add le_rfl ?_) (hw.2.2 z)⟩
  rw [EReal.coe_le_coe_iff]
  linarith

/-- Monotonicity of `epsSubdiff` in the tolerance `eps`. -/
theorem epsSubdiff_mono {eps₁ eps₂ : ℝ} (h : eps₁ ≤ eps₂) :
    epsSubdiff B f eps₁ x ⊆ epsSubdiff B f eps₂ x := by
  intro w hw
  refine ⟨hw.1, hw.2.1, fun z ↦ le_trans (add_le_add le_rfl ?_) (hw.2.2 z)⟩
  rw [EReal.coe_le_coe_iff]
  linarith

/-- Real-representative characterization of `epsSubdiff B f eps x` when `f` never takes `⊥` and
`f x ≠ ⊤`. -/
theorem mem_epsSubdiff_iff_forall_toReal (hbot : ∀ z, f z ≠ ⊥) (hx : f x ≠ ⊤) :
    v ∈ epsSubdiff B f eps x ↔
      ∀ z : E, f z ≠ ⊤ → (f x).toReal + (B (z - x) v - eps) ≤ (f z).toReal := by
  have hkey : ∀ z : E, f z ≠ ⊤ →
      (f x + ((B (z - x) v - eps : ℝ) : EReal) ≤ f z ↔
        (f x).toReal + (B (z - x) v - eps) ≤ (f z).toReal) := fun z hz ↦ by
    conv_lhs => rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hz (hbot z)]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [mem_epsSubdiff_iff]
  refine ⟨fun h z hz ↦ (hkey z hz).1 (h.2.2 z), fun h ↦ ⟨hbot x, hx, fun z ↦ ?_⟩⟩
  rcases eq_or_ne (f z) ⊤ with hz | hz
  · rw [hz]; exact le_top
  · exact (hkey z hz).2 (h z hz)

end EpsSubdiff

/-! ### Doikov weight sequences -/

section DoikovWeights

/-- The cumulative Doikov weight sequence $A_k = k^{p + 1}$. -/
noncomputable def doikovWeightA (p : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ (p + 1)

/-- The incremental Doikov step weight $a_k = A_k - A_{k - 1}$ for `k ≥ 1` (and `a_0 = 0`). -/
noncomputable def doikovWeightStep (p : ℝ) (k : ℕ) : ℝ :=
  doikovWeightA p k - doikovWeightA p (k - 1)

/-- Definitional unfolding of `PaperLib.Optimization.doikovWeightA`. -/
theorem doikovWeightA_def (p : ℝ) (k : ℕ) : doikovWeightA p k = (k : ℝ) ^ (p + 1) := by
  rfl

/-- At `k = 0`, `doikovWeightA p 0 = 0` whenever `0 < p + 1`. -/
@[simp, grind =]
theorem doikovWeightA_zero {p : ℝ} (hp : 0 < p + 1) : doikovWeightA p 0 = 0 := by
  simp [doikovWeightA_def, hp.ne']

/-- Nonnegativity of `doikovWeightA`. -/
theorem doikovWeightA_nonneg (p : ℝ) (k : ℕ) : 0 ≤ doikovWeightA p k :=
  Real.rpow_nonneg (Nat.cast_nonneg k) _

/-- Strict positivity of `doikovWeightA p k` for `0 < k` and `0 < p + 1`. -/
theorem doikovWeightA_pos {p : ℝ} (hp : 0 < p + 1) {k : ℕ} (hk : 0 < k) :
    0 < doikovWeightA p k :=
  zero_lt_one.trans_le (Real.one_le_rpow (by exact_mod_cast hk) hp.le)

/-- At `k = 1`, `doikovWeightA p 1 = 1`. -/
@[simp, grind =]
theorem doikovWeightA_one (p : ℝ) : doikovWeightA p 1 = 1 := by
  simp [doikovWeightA_def]

/-- Definitional unfolding of `PaperLib.Optimization.doikovWeightStep`. -/
theorem doikovWeightStep_def (p : ℝ) (k : ℕ) :
    doikovWeightStep p k = doikovWeightA p k - doikovWeightA p (k - 1) := by
  rfl

/-- At `k = 0`, `doikovWeightStep p 0 = 0`. -/
@[simp, grind =]
theorem doikovWeightStep_zero (p : ℝ) : doikovWeightStep p 0 = 0 := by
  simp [doikovWeightStep_def]

/-- At `k = 1`, `doikovWeightStep p 1 = 1` whenever `0 < p + 1`. -/
@[simp, grind =]
theorem doikovWeightStep_one {p : ℝ} (hp : 0 < p + 1) : doikovWeightStep p 1 = 1 := by
  simp [doikovWeightStep_def, hp]

/-- Successor formula `doikovWeightStep p (k + 1) = doikovWeightA p (k + 1) - doikovWeightA p k`. -/
theorem doikovWeightStep_succ (p : ℝ) (k : ℕ) :
    doikovWeightStep p (k + 1) = doikovWeightA p (k + 1) - doikovWeightA p k := by
  rfl

/-- Strict positivity of `doikovWeightStep p k` for `0 ≤ p` and `1 ≤ k`. -/
theorem doikovWeightStep_pos {p : ℝ} (hp : 0 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    0 < doikovWeightStep p k := by
  have hp1 : 0 < p + 1 := by linarith
  rcases eq_or_lt_of_le hk with rfl | hk1
  · simp [hp1]
  · rw [doikovWeightStep_def, doikovWeightA_def, doikovWeightA_def]
    refine sub_pos.2 (Real.rpow_lt_rpow (Nat.cast_nonneg _) ?_ hp1)
    exact_mod_cast Nat.sub_lt (lt_trans zero_lt_one hk1) zero_lt_one

/-- Telescoping sum identity `∑ j ∈ Finset.Icc 1 K, doikovWeightStep p j = doikovWeightA p K` for
`0 < p + 1`. -/
theorem sum_Icc_doikovWeightStep_eq {p : ℝ} (hp : 0 < p + 1) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, doikovWeightStep p j = doikovWeightA p K := by
  induction K with
  | zero => simp [hp]
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), ih, doikovWeightStep_succ]
    ring

private lemma one_sub_doikovWeightA_div_eq (p : ℝ) (k : ℕ) :
    1 - doikovWeightA p k / doikovWeightA p (k + 1) =
      doikovWeightStep p (k + 1) / doikovWeightA p (k + 1) := by
  have hpos : doikovWeightA p (k + 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ)) _).ne'
  rw [doikovWeightStep_succ]
  field_simp [hpos]

/-- Upper bound `doikovWeightStep p k ≤ (p + 1) * (k : ℝ) ^ p` for `0 ≤ p` and `1 ≤ k`, proved
via the mean value theorem (`exists_hasDerivAt_eq_slope`). -/
theorem doikovWeightStep_le_mul_rpow {p : ℝ} (hp : 0 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    doikovWeightStep p k ≤ (p + 1) * (k : ℝ) ^ p := by
  have hp1 : 0 < p + 1 := by linarith
  rcases eq_or_lt_of_le hk with rfl | hk1
  · simp only [doikovWeightStep_one hp1, Nat.cast_one, Real.one_rpow, mul_one]
    linarith
  · have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.sub_pos_of_lt hk1)
    have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by
      exact_mod_cast Nat.sub_lt (lt_trans zero_lt_one hk1) zero_lt_one
    let f : ℝ → ℝ := fun t ↦ t ^ (p + 1)
    let f' : ℝ → ℝ := fun t ↦ (p + 1) * t ^ p
    have hcont : ContinuousOn f (Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
      fun t ht ↦ (Real.continuousAt_rpow_const t (p + 1)
        (Or.inl (lt_of_lt_of_le hkm1_pos ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ), HasDerivAt f (f' t) t := fun t ht ↦ by
      have ht_pos : 0 < t := lt_trans hkm1_pos ht.1
      simpa [f, f', add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := p + 1)
        (Or.inl ht_pos.ne')
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hsub_one : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
      ring
    rw [hsub_one, div_one] at hc_eq
    have hstep : doikovWeightStep p k = (p + 1) * c ^ p := by
      rw [doikovWeightStep_def, doikovWeightA_def, doikovWeightA_def]
      exact hc_eq.symm
    rw [hstep]
    refine mul_le_mul_of_nonneg_left ?_ hp1.le
    exact Real.rpow_le_rpow (lt_trans hkm1_pos hc_mem.1).le hc_mem.2.le hp

/-- Pointwise Doikov ratio bound:
`doikovWeightStep p k ^ (p + 1) / doikovWeightA p k ^ p ≤ (p + 1) ^ (p + 1)`
for `0 ≤ p` and `1 ≤ k`. -/
theorem doikovWeightStep_rpow_div_le {p : ℝ} (hp : 0 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    doikovWeightStep p k ^ (p + 1) / doikovWeightA p k ^ p ≤ (p + 1) ^ (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one hk)
  have hstep_pos : 0 ≤ doikovWeightStep p k := (doikovWeightStep_pos hp hk).le
  have hpow := Real.rpow_le_rpow hstep_pos (doikovWeightStep_le_mul_rpow hp hk) hp1.le
  rw [Real.mul_rpow hp1.le (Real.rpow_nonneg hk_pos.le p)] at hpow
  have hden_eq : doikovWeightA p k ^ p = ((k : ℝ) ^ p) ^ (p + 1) := by
    rw [doikovWeightA_def, ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hk_pos.le, mul_comm]
  have hden_pos : 0 < doikovWeightA p k ^ p :=
    Real.rpow_pos_of_pos (doikovWeightA_pos hp1 hk) p
  rw [div_le_iff₀ hden_pos, hden_eq]
  exact hpow

/-- **Doikov power-sum bound**: for `0 ≤ p` and `K : ℕ`,
`∑ k ∈ Finset.Icc 1 K, doikovWeightStep p k ^ (p + 1) / doikovWeightA p k ^ p ≤
  (p + 1) ^ (p + 1) * K`. -/
theorem sum_doikovWeightStep_rpow_div_le {p : ℝ} (hp : 0 ≤ p) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, doikovWeightStep p k ^ (p + 1) / doikovWeightA p k ^ p ≤
      (p + 1) ^ (p + 1) * (K : ℝ) := by
  calc ∑ k ∈ Finset.Icc 1 K, doikovWeightStep p k ^ (p + 1) / doikovWeightA p k ^ p
      ≤ ∑ _k ∈ Finset.Icc 1 K, (p + 1) ^ (p + 1) :=
        Finset.sum_le_sum fun k hk ↦ doikovWeightStep_rpow_div_le hp (Finset.mem_Icc.1 hk).1
    _ = (p + 1) ^ (p + 1) * (K : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul, mul_comm]

end DoikovWeights

/-! ### One-step inexact power proximal decrease -/

section OneStepDecrease

private lemma powerKernelGrad_inv_smul_sub_eq {m : ℕ} (kind : PowerNormKind) {p lam : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) {w yPlus v : EuclideanSpace ℝ (Fin m)}
    (hyPlus : yPlus = w - lam • powerConjKernelGrad kind p v) :
    powerKernelGrad kind p (lam⁻¹ • (w - yPlus)) = v := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsub : w - yPlus = lam • powerConjKernelGrad kind p v := by
    rw [hyPlus, sub_sub_cancel]
  rw [hsub, inv_smul_smul₀ hlam.ne', powerKernelGrad_comp_powerConjKernelGrad kind hp0 v]

/-- Real-valued one-step fundamental inequality for an $\varepsilon$-subgradient power proximal
update when `ψ y ≠ ⊤`. -/
theorem toReal_inexact_power_ppm_decrease_full {m : ℕ} (kind : PowerNormKind) {p lam eps : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hbot : ∀ z, ψ z ≠ ⊥) {w yPlus v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ epsSubdiff (innerₗ _) ψ eps yPlus)
    (hyPlus : yPlus = w - lam • powerConjKernelGrad kind p v)
    {y : EuclideanSpace ℝ (Fin m)} (hy : ψ y ≠ ⊤) :
    (ψ yPlus).toReal ≤ (ψ y).toReal +
      lam ^ (-p) * powerKernel kind p (w - y) -
      lam ^ (-p) * powerKernel kind p (w - yPlus) -
      (2 : ℝ) ^ (1 - p) * (lam ^ (-p) * powerKernel kind p (yPlus - y)) + eps := by
  have hp1 : 0 < p + 1 := by linarith
  have hsub := (mem_epsSubdiff_iff_forall_toReal (innerₗ _) hbot hv.2.1).1 hv y hy
  rw [innerₗ_apply_apply] at hsub
  have huc := epiScale_powerKernel_uniform_convexity kind hp hlam (w - y) (w - yPlus)
  rw [epiScale_powerKernel kind hp1 hlam, epiScale_powerKernel kind hp1 hlam,
    epiScale_powerKernel kind hp1 hlam] at huc
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at huc
  have hgrad := powerKernelGrad_inv_smul_sub_eq kind hp hlam hyPlus
  have hdiff : (w - y) - (w - yPlus) = yPlus - y := by abel
  have hinner : ⟪powerKernelGrad kind p (lam⁻¹ • (w - yPlus)), (w - y) - (w - yPlus)⟫_ℝ =
      -⟪y - yPlus, v⟫_ℝ := by
    rw [hgrad, hdiff, real_inner_comm, show yPlus - y = -(y - yPlus) by abel, inner_neg_left]
  rw [hinner, hdiff] at huc
  linarith

/-- **Fundamental one-step inexact power proximal inequality** (full form retaining the
`- (lam ⋆ φ)(w - yPlus)` term). -/
theorem inexact_power_ppm_decrease_full {m : ℕ} (kind : PowerNormKind) {p lam eps : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hbot : ∀ z, ψ z ≠ ⊥) {w yPlus v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ epsSubdiff (innerₗ _) ψ eps yPlus)
    (hyPlus : yPlus = w - lam • powerConjKernelGrad kind p v)
    (y : EuclideanSpace ℝ (Fin m)) :
    ψ yPlus ≤ ψ y +
      epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (w - y) -
      epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (w - yPlus) -
      (((2 : ℝ) ^ (1 - p) : ℝ) : EReal) *
        epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (yPlus - y) +
      (eps : EReal) := by
  have hp1 : 0 < p + 1 := by linarith
  rw [epiScale_powerKernel kind hp1 hlam, epiScale_powerKernel kind hp1 hlam,
    epiScale_powerKernel kind hp1 hlam]
  rcases eq_or_ne (ψ y) ⊤ with hy_top | hy_top
  · rw [hy_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_sub_coe, ← EReal.coe_mul, EReal.top_sub_coe,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  · rw [← EReal.coe_toReal hv.2.1 hv.1, ← EReal.coe_toReal hy_top (hbot y)]
    simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact toReal_inexact_power_ppm_decrease_full kind hp hlam hbot hv hyPlus hy_top

/-- Real-valued one-step inexact decrease inequality (dropping `- lam ^ (-p) * φ(w - yPlus) ≤ 0`)
when `ψ y ≠ ⊤`. -/
theorem toReal_inexact_power_ppm_decrease {m : ℕ} (kind : PowerNormKind) {p lam eps : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hbot : ∀ z, ψ z ≠ ⊥) {w yPlus v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ epsSubdiff (innerₗ _) ψ eps yPlus)
    (hyPlus : yPlus = w - lam • powerConjKernelGrad kind p v)
    {y : EuclideanSpace ℝ (Fin m)} (hy : ψ y ≠ ⊤) :
    (ψ yPlus).toReal ≤ (ψ y).toReal +
      lam ^ (-p) * powerKernel kind p (w - y) -
      (2 : ℝ) ^ (1 - p) * (lam ^ (-p) * powerKernel kind p (yPlus - y)) + eps := by
  have hfull := toReal_inexact_power_ppm_decrease_full kind hp hlam hbot hv hyPlus hy
  have hnonneg : 0 ≤ lam ^ (-p) * powerKernel kind p (w - yPlus) :=
    mul_nonneg (Real.rpow_nonneg hlam.le _) (powerKernel_nonneg kind (by linarith) _)
  linarith

/-- **One-step inexact power proximal decrease inequality** (dropping `- (lam ⋆ φ)(w - yPlus)`). -/
theorem inexact_power_ppm_decrease {m : ℕ} (kind : PowerNormKind) {p lam eps : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) {ψ : EuclideanSpace ℝ (Fin m) → EReal}
    (hbot : ∀ z, ψ z ≠ ⊥) {w yPlus v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ epsSubdiff (innerₗ _) ψ eps yPlus)
    (hyPlus : yPlus = w - lam • powerConjKernelGrad kind p v)
    (y : EuclideanSpace ℝ (Fin m)) :
    ψ yPlus ≤ ψ y +
      epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (w - y) -
      (((2 : ℝ) ^ (1 - p) : ℝ) : EReal) *
        epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (yPlus - y) +
      (eps : EReal) := by
  have hp1 : 0 < p + 1 := by linarith
  rw [epiScale_powerKernel kind hp1 hlam, epiScale_powerKernel kind hp1 hlam]
  rcases eq_or_ne (ψ y) ⊤ with hy_top | hy_top
  · rw [hy_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      ← EReal.coe_mul, EReal.top_sub_coe,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  · rw [← EReal.coe_toReal hv.2.1 hv.1, ← EReal.coe_toReal hy_top (hbot y)]
    simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact toReal_inexact_power_ppm_decrease kind hp hlam hbot hv hyPlus hy_top

end OneStepDecrease

/-! ### Global $\mathcal{O}(k^{-p})$ convergence under $\varepsilon$-subgradients -/

section GlobalConvergenceRates

private lemma isMinOn_ne_top {E : Type*} {ψ : E → EReal} (hdom : ∃ z₀, ψ z₀ ≠ ⊤)
    {yStar : E} (hmin : IsMinOn ψ Set.univ yStar) : ψ yStar ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hdom
  exact ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.1 hmin z₀)

private lemma inexact_power_ppm_rate_of_bound {m : ℕ} (kind : PowerNormKind) {p lam c M : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) (hc : 0 ≤ c) (hM : 0 ≤ M)
    {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    {yStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn ψ Set.univ yStar)
    {y v w z : ℕ → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ k : ℕ, v k ∈ epsSubdiff (innerₗ _) ψ (c / ((k : ℝ) + 1) ^ (p + 1)) (y (k + 1)))
    (hy : ∀ k : ℕ, y (k + 1) = w k - lam • powerConjKernelGrad kind p (v k))
    (hwz : ∀ k : ℕ,
      w k - ((doikovWeightStep p (k + 1) / doikovWeightA p (k + 1)) • yStar +
        (doikovWeightA p k / doikovWeightA p (k + 1)) • y k) =
      (doikovWeightStep p (k + 1) / doikovWeightA p (k + 1)) • z k)
    (hzM : ∀ k : ℕ, powerNorm kind p (z k) ≤ M)
    {K : ℕ} (hK : 1 ≤ K) :
    ψ (y K) ≠ ⊤ ∧ ψ yStar ≠ ⊤ ∧
      (ψ (y K)).toReal - (ψ yStar).toReal ≤
        (lam ^ (-p) * (p + 1) ^ p * M ^ (p + 1) + c) / (K : ℝ) ^ p := by
  have hp1 : 0 < p + 1 := by linarith
  have hp_nonneg : 0 ≤ p := by linarith
  have hyStar_top : ψ yStar ≠ ⊤ := isMinOn_ne_top hψ.exists_ne_top hmin
  have hyK_top : ψ (y K) ≠ ⊤ := by
    obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    exact (hv K').2.1
  refine ⟨hyK_top, hyStar_top, ?_⟩
  let A : ℕ → ℝ := doikovWeightA p
  let a : ℕ → ℝ := doikovWeightStep p
  let yTilde : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦
    (a (k + 1) / A (k + 1)) • yStar + (A k / A (k + 1)) • y k
  have hstep_ineq (k : ℕ) :
      A (k + 1) * ((ψ (y (k + 1))).toReal - (ψ yStar).toReal) ≤
        A k * ((ψ (y k)).toReal - (ψ yStar).toReal) +
          (a (k + 1) ^ (p + 1) / A (k + 1) ^ p) *
            (lam ^ (-p) * ((p + 1)⁻¹ * M ^ (p + 1))) + c := by
    have hA_pos : 0 < A (k + 1) := doikovWeightA_pos hp1 (Nat.succ_pos k)
    have ha_pos : 0 < a (k + 1) := doikovWeightStep_pos hp_nonneg (Nat.succ_le_succ (Nat.zero_le k))
    have hθ_nonneg : 0 ≤ a (k + 1) / A (k + 1) := div_nonneg ha_pos.le hA_pos.le
    have hA_k_nonneg : 0 ≤ A k / A (k + 1) := div_nonneg (doikovWeightA_nonneg p k) hA_pos.le
    have hsum_one : a (k + 1) / A (k + 1) + A k / A (k + 1) = 1 := by
      rw [← add_div]
      change (doikovWeightStep p (k + 1) + doikovWeightA p k) / doikovWeightA p (k + 1) = 1
      rw [doikovWeightStep_succ, sub_add_cancel, div_self hA_pos.ne']
    have hyTilde_bound : ψ (yTilde k) ≠ ⊤ ∧
        (ψ (yTilde k)).toReal ≤
          (a (k + 1) / A (k + 1)) * (ψ yStar).toReal + (A k / A (k + 1)) * (ψ (y k)).toReal := by
      rcases k with _ | k'
      · have hA0 : A 0 = 0 := doikovWeightA_zero hp1
        have ha1 : a 1 = 1 := doikovWeightStep_one hp1
        have hA1 : A 1 = 1 := doikovWeightA_one p
        have hy0 : yTilde 0 = yStar := by simp [yTilde, hA0, ha1, hA1]
        rw [hy0, hA0, ha1, hA1]
        simp [hyStar_top]
      · have hyk_top : ψ (y (k' + 1)) ≠ ⊤ := (hv k').2.1
        have hconv := TauCeti.le_coe_of_convex_epigraph hψ.convex_epigraph hyStar_top hyk_top
          hθ_nonneg hA_k_nonneg hsum_one
        have hne_top : ψ (yTilde (k' + 1)) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv
        have hreal := EReal.toReal_le_toReal hconv (hψ.ne_bot _) (EReal.coe_ne_top _)
        rw [EReal.toReal_coe] at hreal
        exact ⟨hne_top, hreal⟩
    have hdec := toReal_inexact_power_ppm_decrease kind hp hlam hψ.ne_bot (hv k) (hy k)
      hyTilde_bound.1
    have hdrop : 0 ≤ (2 : ℝ) ^ (1 - p) * (lam ^ (-p) * powerKernel kind p (y (k + 1) - yTilde k)) :=
      mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (mul_nonneg (Real.rpow_nonneg hlam.le _) (powerKernel_nonneg kind hp1 _))
    have hpk_bound : lam ^ (-p) * powerKernel kind p (w k - yTilde k) ≤
        (a (k + 1) / A (k + 1)) ^ (p + 1) * (lam ^ (-p) * ((p + 1)⁻¹ * M ^ (p + 1))) := by
      rw [show w k - yTilde k = (a (k + 1) / A (k + 1)) • z k from hwz k,
        powerKernel_smul kind hp1, abs_of_nonneg hθ_nonneg]
      have hkern : powerKernel kind p (z k) ≤ (p + 1)⁻¹ * M ^ (p + 1) := by
        rw [powerKernel_def]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (powerNorm_nonneg kind p _) (hzM k) hp1.le) (inv_pos.2 hp1).le
      have hlam_nn : 0 ≤ lam ^ (-p) := Real.rpow_nonneg hlam.le _
      have htheta_nn : 0 ≤ (a (k + 1) / A (k + 1)) ^ (p + 1) := Real.rpow_nonneg hθ_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hkern hlam_nn]
    have heps_eq : A (k + 1) * (c / ((k : ℝ) + 1) ^ (p + 1)) = c := by
      change doikovWeightA p (k + 1) * (c / ((k : ℝ) + 1) ^ (p + 1)) = c
      rw [doikovWeightA_def, Nat.cast_add, Nat.cast_one]
      have hden : ((k : ℝ) + 1) ^ (p + 1) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) _).ne'
      field_simp [hden]
    have hcoeff_eq : A (k + 1) * (a (k + 1) / A (k + 1)) ^ (p + 1) =
        a (k + 1) ^ (p + 1) / A (k + 1) ^ p := by
      rw [Real.div_rpow ha_pos.le hA_pos.le]
      have hAp1 : A (k + 1) ^ (p + 1) = A (k + 1) * A (k + 1) ^ p := by
        rw [Real.rpow_add hA_pos, Real.rpow_one]; ring
      have hAp_ne : A (k + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hA_pos p).ne'
      rw [hAp1]
      field_simp [hA_pos.ne', hAp_ne]
    have hcomb : (ψ (y (k + 1))).toReal ≤
        (a (k + 1) / A (k + 1)) * (ψ yStar).toReal + (A k / A (k + 1)) * (ψ (y k)).toReal +
          (a (k + 1) / A (k + 1)) ^ (p + 1) * (lam ^ (-p) * ((p + 1)⁻¹ * M ^ (p + 1))) +
          c / ((k : ℝ) + 1) ^ (p + 1) := by
      linarith [hdec, hdrop, hyTilde_bound.2, hpk_bound]
    have hmul := mul_le_mul_of_nonneg_left hcomb hA_pos.le
    have hA_eq : A (k + 1) = a (k + 1) + A k := by
      change doikovWeightA p (k + 1) = doikovWeightStep p (k + 1) + doikovWeightA p k
      rw [doikovWeightStep_succ]; ring
    have hA_star : A (k + 1) * (ψ yStar).toReal =
        a (k + 1) * (ψ yStar).toReal + A k * (ψ yStar).toReal := by
      rw [hA_eq, add_mul]
    have rhs₁ : A (k + 1) * (a (k + 1) / A (k + 1) * (ψ yStar).toReal) =
        a (k + 1) * (ψ yStar).toReal := by
      rw [← mul_assoc, mul_div_cancel₀ _ hA_pos.ne']
    have rhs₂ : A (k + 1) * (A k / A (k + 1) * (ψ (y k)).toReal) = A k * (ψ (y k)).toReal := by
      rw [← mul_assoc, mul_div_cancel₀ _ hA_pos.ne']
    rw [mul_add, mul_add, mul_add, rhs₁, rhs₂, ← mul_assoc, hcoeff_eq, heps_eq] at hmul
    linarith [hmul, hA_star]
  have htel : ∀ N : ℕ,
      A N * ((ψ (y N)).toReal - (ψ yStar).toReal) ≤
        (∑ k ∈ Finset.Icc 1 N, a k ^ (p + 1) / A k ^ p) *
          (lam ^ (-p) * ((p + 1)⁻¹ * M ^ (p + 1))) + (N : ℝ) * c := by
    intro N
    induction N with
    | zero => simp [A, doikovWeightA_zero hp1]
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), add_mul, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      linarith [hstep_ineq N, ih]
  have htelK := htel K
  have hsum_le := sum_doikovWeightStep_rpow_div_le hp_nonneg K
  have hconst_nn : 0 ≤ lam ^ (-p) * ((p + 1)⁻¹ * M ^ (p + 1)) :=
    mul_nonneg (Real.rpow_nonneg hlam.le _)
      (mul_nonneg (inv_pos.2 hp1).le (Real.rpow_nonneg hM _))
  have hp_pow_eq : (p + 1) ^ (p + 1) * (p + 1)⁻¹ = (p + 1) ^ p := by
    rw [show (p + 1) ^ (p + 1) = (p + 1) ^ p * (p + 1) by
      rw [← Real.rpow_add_one hp1.ne'], mul_assoc, mul_inv_cancel₀ hp1.ne', mul_one]
  have hbound_K : A K * ((ψ (y K)).toReal - (ψ yStar).toReal) ≤
      (K : ℝ) * (lam ^ (-p) * (p + 1) ^ p * M ^ (p + 1) + c) := by
    have h1 := mul_le_mul_of_nonneg_right hsum_le hconst_nn
    have h2 : (p + 1) ^ (p + 1) * (K : ℝ) * (lam ^ (-p) * ((p + 1)⁻¹ * M ^ (p + 1))) +
        (K : ℝ) * c = (K : ℝ) * (lam ^ (-p) * (p + 1) ^ p * M ^ (p + 1) + max c 0) := by
      rw [max_eq_left hc]
      calc (p + 1) ^ (p + 1) * (K : ℝ) * (lam ^ (-p) * ((p + 1)⁻¹ * M ^ (p + 1))) + (K : ℝ) * c
          = (K : ℝ) * (lam ^ (-p) * ((p + 1) ^ (p + 1) * (p + 1)⁻¹) * M ^ (p + 1) + c) := by ring
        _ = (K : ℝ) * (lam ^ (-p) * (p + 1) ^ p * M ^ (p + 1) + c) := by rw [hp_pow_eq]
    rw [max_eq_left hc] at h2
    linarith
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one hK)
  have hKp_pos : 0 < (K : ℝ) ^ p := Real.rpow_pos_of_pos hK_pos p
  have hAK_eq : A K = (K : ℝ) * (K : ℝ) ^ p := by
    change doikovWeightA p K = (K : ℝ) * (K : ℝ) ^ p
    rw [doikovWeightA_def, ← Real.rpow_one_add' hK_pos.le (by linarith : 1 + p ≠ 0), add_comm]
  rw [hAK_eq, mul_assoc] at hbound_K
  have hdiv := le_of_mul_le_mul_left hbound_K hK_pos
  exact (le_div_iff₀ hKp_pos).2 (by linarith)

/-- **Global $\mathcal{O}(k^{-p})$ convergence of the anchored averaging inexact power proximal
point method under $\varepsilon$-subgradient tolerances** (note that `y 0` need not belong to
`dom ψ`). -/
theorem inexact_power_ppm_averaging_rate {m : ℕ} (kind : PowerNormKind) {p lam c : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) (hc : 0 ≤ c)
    {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    {yStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn ψ Set.univ yStar)
    {y v : ℕ → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ k : ℕ, v k ∈ epsSubdiff (innerₗ _) ψ (c / ((k : ℝ) + 1) ^ (p + 1)) (y (k + 1)))
    (hy : ∀ k : ℕ, y (k + 1) =
      ((doikovWeightA p k / doikovWeightA p (k + 1)) • y k +
        (1 - doikovWeightA p k / doikovWeightA p (k + 1)) • y 0) -
        lam • powerConjKernelGrad kind p (v k))
    {K : ℕ} (hK : 1 ≤ K) :
    ψ (y K) ≠ ⊤ ∧ ψ yStar ≠ ⊤ ∧
      (ψ (y K)).toReal - (ψ yStar).toReal ≤
        (lam ^ (-p) * (p + 1) ^ p * powerNorm kind p (y 0 - yStar) ^ (p + 1) + c) /
          (K : ℝ) ^ p := by
  let w : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦
    (doikovWeightA p k / doikovWeightA p (k + 1)) • y k +
      (1 - doikovWeightA p k / doikovWeightA p (k + 1)) • y 0
  refine inexact_power_ppm_rate_of_bound kind hp hlam hc (powerNorm_nonneg kind p _)
    hψ hmin hv hy (w := w) (z := fun _ ↦ y 0 - yStar) ?_ (fun _ ↦ le_rfl) hK
  intro k
  dsimp only [w]
  rw [one_sub_doikovWeightA_div_eq p k]
  module

private lemma not_isBounded_univ_of_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] : ¬ Bornology.IsBounded (Set.univ : Set E) := by
  intro huniv
  obtain ⟨R, hR⟩ := huniv.subset_closedBall (0 : E)
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have he_pos : 0 < ‖e‖ := norm_pos_iff.2 he
  have hmem : ((max R 0 + 1) / ‖e‖) • e ∈ Metric.closedBall (0 : E) R := hR (mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ he_pos.ne'] at hmem
  linarith [le_max_left R 0]

private lemma summable_const_div_nat_add_one_rpow {c r : ℝ} (hr : 1 < r) :
    Summable (fun k : ℕ ↦ c / ((k : ℝ) + 1) ^ r) := by
  have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ r)⁻¹) := Real.summable_nat_rpow_inv.2 hr
  have hs_shift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ r)⁻¹) :=
    (summable_nat_add_iff 1).2 hs
  have heq : (fun k : ℕ ↦ c / ((k : ℝ) + 1) ^ r) =
      fun k ↦ c * (((k + 1 : ℕ) : ℝ) ^ r)⁻¹ := by
    ext k
    rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  rw [heq]
  exact hs_shift.mul_left c

/-- **Global $\mathcal{O}(k^{-p})$ convergence of the non-averaging inexact power proximal point
method ($\theta_k = 1$) under $\varepsilon$-subgradient tolerances** when the $\beta$-enlarged
initial sublevel set is bounded. -/
theorem inexact_power_ppm_simple_rate {m : ℕ} (kind : PowerNormKind) {p lam c : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) (hc : 0 ≤ c)
    {ψ : EuclideanSpace ℝ (Fin m) → EReal} (hψ : InGamma0 ψ)
    {yStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn ψ Set.univ yStar)
    {y v : ℕ → EuclideanSpace ℝ (Fin m)}
    (hS_bdd : Bornology.IsBounded
      {z : EuclideanSpace ℝ (Fin m) |
        ψ z ≤ ψ (y 0) + ((∑' k : ℕ, c / ((k : ℝ) + 1) ^ (p + 1) : ℝ) : EReal)})
    (hv : ∀ k : ℕ, v k ∈ epsSubdiff (innerₗ _) ψ (c / ((k : ℝ) + 1) ^ (p + 1)) (y (k + 1)))
    (hy : ∀ k : ℕ, y (k + 1) = y k - lam • powerConjKernelGrad kind p (v k))
    {K : ℕ} (hK : 1 ≤ K) :
    let beta : ℝ := ∑' k : ℕ, c / ((k : ℝ) + 1) ^ (p + 1)
    let S : Set (EuclideanSpace ℝ (Fin m)) := {z | ψ z ≤ ψ (y 0) + (beta : EReal)}
    let D : ℝ := sSup ((fun z ↦ powerNorm kind p (yStar - z)) '' S)
    ψ (y K) ≠ ⊤ ∧ ψ yStar ≠ ⊤ ∧
      (ψ (y K)).toReal - (ψ yStar).toReal ≤
        (lam ^ (-p) * (p + 1) ^ p * D ^ (p + 1) + c) / (K : ℝ) ^ p := by
  intro beta S D
  have hp1 : 0 < p + 1 := by linarith
  have hyStar_top : ψ yStar ≠ ⊤ := isMinOn_ne_top hψ.exists_ne_top hmin
  have hy0_top : ψ (y 0) ≠ ⊤ := by
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin m)) with hsub | hnontriv
    · rwa [Subsingleton.elim (y 0) yStar]
    · intro htop
      have hS_univ : S = Set.univ := by
        ext z
        simp [S, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot beta)]
      have hS_bdd' : Bornology.IsBounded S := hS_bdd
      exact not_isBounded_univ_of_nontrivial (hS_univ ▸ hS_bdd')
  have hs_sum : Summable (fun k : ℕ ↦ c / ((k : ℝ) + 1) ^ (p + 1)) :=
    summable_const_div_nat_add_one_rpow (by linarith : 1 < p + 1)
  have hterm_nn : ∀ k : ℕ, 0 ≤ c / ((k : ℝ) + 1) ^ (p + 1) := fun k ↦ by positivity
  have _hbeta_nn : 0 ≤ beta := tsum_nonneg hterm_nn
  have hyk_top : ∀ k : ℕ, ψ (y k) ≠ ⊤ := fun k ↦ by
    cases k with
    | zero => exact hy0_top
    | succ k => exact (hv k).2.1
  have hyk_le_sum : ∀ k : ℕ,
      (ψ (y k)).toReal ≤ (ψ (y 0)).toReal + ∑ j ∈ Finset.range k, c / ((j : ℝ) + 1) ^ (p + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hdec := toReal_inexact_power_ppm_decrease kind hp hlam hψ.ne_bot (hv k) (hy k)
        (hyk_top k)
      have hdrop : 0 ≤ (2 : ℝ) ^ (1 - p) *
          (lam ^ (-p) * powerKernel kind p (y (k + 1) - y k)) :=
        mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (mul_nonneg (Real.rpow_nonneg hlam.le _) (powerKernel_nonneg kind hp1 _))
      rw [sub_self, powerKernel_zero kind hp1, mul_zero, add_zero] at hdec
      rw [Finset.sum_range_succ]
      linarith
  have hyS : ∀ k : ℕ, y k ∈ S := fun k ↦ by
    change ψ (y k) ≤ ψ (y 0) + (beta : EReal)
    rw [← EReal.coe_toReal (hyk_top k) (hψ.ne_bot _),
      ← EReal.coe_toReal hy0_top (hψ.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsum_le : ∑ j ∈ Finset.range k, c / ((j : ℝ) + 1) ^ (p + 1) ≤ beta :=
      hs_sum.sum_le_tsum (Finset.range k) (fun j _ ↦ hterm_nn j)
    exact (hyk_le_sum k).trans (add_le_add le_rfl hsum_le)
  have hbdd : BddAbove ((fun z ↦ powerNorm kind p (yStar - z)) '' S) := by
    obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
    refine ⟨‖yStar‖ + R, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_norm : ‖z‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    calc powerNorm kind p (yStar - z) ≤ ‖yStar - z‖ := powerNorm_le_norm kind hp (yStar - z)
      _ ≤ ‖yStar‖ + ‖z‖ := norm_sub_le yStar z
      _ ≤ ‖yStar‖ + R := add_le_add le_rfl hz_norm
  have hD_nn : 0 ≤ D :=
    (powerNorm_nonneg kind p _).trans (le_csSup hbdd (Set.mem_image_of_mem _ (hyS 0)))
  have hzD : ∀ k : ℕ, powerNorm kind p (y k - yStar) ≤ D := fun k ↦ by
    rw [show y k - yStar = -(yStar - y k) by abel, powerNorm_neg]
    exact le_csSup hbdd (Set.mem_image_of_mem _ (hyS k))
  refine inexact_power_ppm_rate_of_bound kind hp hlam hc hD_nn hψ hmin hv hy
    (w := y) (z := fun k ↦ y k - yStar) ?_ hzD hK
  intro k
  have hsum_one : doikovWeightStep p (k + 1) / doikovWeightA p (k + 1) +
      doikovWeightA p k / doikovWeightA p (k + 1) = 1 := by
    have hA_pos : 0 < doikovWeightA p (k + 1) := doikovWeightA_pos hp1 (Nat.succ_pos k)
    rw [← add_div, doikovWeightStep_succ, sub_add_cancel, div_self hA_pos.ne']
  calc y k - ((doikovWeightStep p (k + 1) / doikovWeightA p (k + 1)) • yStar +
          (doikovWeightA p k / doikovWeightA p (k + 1)) • y k)
      = (1 : ℝ) • y k - ((doikovWeightStep p (k + 1) / doikovWeightA p (k + 1)) • yStar +
          (doikovWeightA p k / doikovWeightA p (k + 1)) • y k) := by rw [one_smul]
    _ = (doikovWeightStep p (k + 1) / doikovWeightA p (k + 1) +
          doikovWeightA p k / doikovWeightA p (k + 1)) • y k -
          ((doikovWeightStep p (k + 1) / doikovWeightA p (k + 1)) • yStar +
          (doikovWeightA p k / doikovWeightA p (k + 1)) • y k) := by rw [hsum_one]
    _ = (doikovWeightStep p (k + 1) / doikovWeightA p (k + 1)) • (y k - yStar) := by module

end GlobalConvergenceRates

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma halfNormSq_witness_epsSubdiff {m : ℕ} (x v : EuclideanSpace ℝ (Fin m))
    {eps : ℝ} (heps : (2 : ℝ)⁻¹ * ‖x - v‖ ^ 2 ≤ eps) :
    v ∈ epsSubdiff (innerₗ _) (halfNormSq : EuclideanSpace ℝ (Fin m) → EReal) eps x := by
  refine ⟨VariationalAnalysis.halfNormSq_ne_bot x, VariationalAnalysis.halfNormSq_ne_top x,
    fun z ↦ ?_⟩
  rw [halfNormSq_apply, halfNormSq_apply, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hid : (2 : ℝ)⁻¹ * ‖z‖ ^ 2 - (2 : ℝ)⁻¹ * ‖x‖ ^ 2 - ⟪z - x, v⟫_ℝ =
      (2 : ℝ)⁻¹ * ‖(z - x) + (x - v)‖ ^ 2 - (2 : ℝ)⁻¹ * ‖x - v‖ ^ 2 := by
    have h1 : ‖(z - x) + (x - v)‖ ^ 2 = ‖z - x‖ ^ 2 + 2 * ⟪z - x, x - v⟫_ℝ + ‖x - v‖ ^ 2 :=
      norm_add_sq_real (z - x) (x - v)
    have h2 : ‖z - x‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, x⟫_ℝ + ‖x‖ ^ 2 := norm_sub_sq_real z x
    have h3 : ⟪z - x, x - v⟫_ℝ = ⟪z, x⟫_ℝ - ‖x‖ ^ 2 - ⟪z - x, v⟫_ℝ := by
      rw [inner_sub_right, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hsq : 0 ≤ (2 : ℝ)⁻¹ * ‖(z - x) + (x - v)‖ ^ 2 := by positivity
  linarith

private lemma powerKernelGrad_unit0_smul {p : ℝ} (hp : 0 < p) (kind : PowerNormKind)
    {a : ℝ} (ha : 0 ≤ a) :
    powerKernelGrad kind p (a • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) =
      a ^ p • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
  rw [powerKernelGrad_smul_of_nonneg kind hp ha]
  congr 1
  cases kind
  · have hn : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    rw [powerKernelGrad_euclidean, hn, Real.one_rpow, one_smul]
  · ext i
    fin_cases i <;> simp

/-- Positive and negative witness for `epsSubdiff`: for `halfNormSq` on `EuclideanSpace ℝ (Fin 2)`
at `x = !₂[1, 0]`, `0` fails to be an exact subgradient (`eps = 0`) yet belongs to
`epsSubdiff (innerₗ _) halfNormSq (1 / 2) x`, whereas `eps < 0` forces `epsSubdiff = ∅`. -/
private theorem epsSubdiff_strict_superset_witness :
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ TauCeti.subdifferential (innerₗ _) halfNormSq x ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ epsSubdiff (innerₗ _) halfNormSq (1 / 2) x ∧
      ∀ {eps : ℝ}, eps < 0 → epsSubdiff (innerₗ _) halfNormSq eps x = ∅ := by
  intro x
  refine ⟨?_, ?_, fun heps ↦ epsSubdiff_eq_empty_of_neg (innerₗ _) heps⟩
  · rw [subdifferential_halfNormSq x, mem_singleton_iff]
    intro h0
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [x] at hcoord
  · refine halfNormSq_witness_epsSubdiff x 0 ?_
    have hn : ‖x - 0‖ = 1 := by
      rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [x]
    rw [hn]
    norm_num

/-- Joint non-vacuity witness for both `inexact_power_ppm_averaging_rate` and
`inexact_power_ppm_simple_rate` on `EuclideanSpace ℝ (Fin 2)` at `p = 2` for both `.euclidean`
and `.lp` geometries, with nonzero anchor `y₀ ≠ yStar` and nonzero inexact subgradient `v₀ ≠ 0`. -/
private theorem inexact_power_ppm_witness (kind : PowerNormKind) :
    ∃ (yAvg vAvg ySimp vSimp : ℕ → EuclideanSpace ℝ (Fin 2))
      (yStar : EuclideanSpace ℝ (Fin 2)),
      yAvg 0 = !₂[1 / 2, 0] ∧ ySimp 0 = !₂[1 / 2, 0] ∧ yStar = 0 ∧
      yAvg 0 ≠ yStar ∧ vAvg 0 ≠ 0 ∧ vSimp 0 ≠ 0 ∧
      IsMinOn (halfNormSq : EuclideanSpace ℝ (Fin 2) → EReal) Set.univ yStar ∧
      (∀ k : ℕ, vAvg k ∈ epsSubdiff (innerₗ _) halfNormSq
        (1 / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1)) (yAvg (k + 1))) ∧
      (∀ k : ℕ, yAvg (k + 1) =
        ((doikovWeightA 2 k / doikovWeightA 2 (k + 1)) • yAvg k +
          (1 - doikovWeightA 2 k / doikovWeightA 2 (k + 1)) • yAvg 0) -
          (1 : ℝ) • powerConjKernelGrad kind 2 (vAvg k)) ∧
      Bornology.IsBounded
        {z : EuclideanSpace ℝ (Fin 2) |
          halfNormSq z ≤ halfNormSq (ySimp 0) +
            ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1) : ℝ) : EReal)} ∧
      (∀ k : ℕ, vSimp k ∈ epsSubdiff (innerₗ _) halfNormSq
        (1 / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1)) (ySimp (k + 1))) ∧
      (∀ k : ℕ, ySimp (k + 1) = ySimp k - (1 : ℝ) • powerConjKernelGrad kind 2 (vSimp k)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let y₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
  have hy₀_eq : y₀ = !₂[1 / 2, 0] := by
    ext i; fin_cases i <;> simp [y₀, e₀]
  let ySeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then y₀ else 0
  let vAvg : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    powerKernelGrad kind 2 ((doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1)) • y₀)
  let vSimp : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    if k = 0 then powerKernelGrad kind 2 y₀ else 0
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [y₀, e₀] at this
  have hmin : IsMinOn (halfNormSq : EuclideanSpace ℝ (Fin 2) → EReal) Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro z
    rw [VariationalAnalysis.halfNormSq_zero]
    exact VariationalAnalysis.halfNormSq_nonneg z
  have hvAvg_val (k : ℕ) :
      vAvg k = ((doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1)) * (1 / 2 : ℝ)) ^ 2 • e₀ := by
    have hcoeff_nn : 0 ≤ doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1) * (1 / 2 : ℝ) := by
      have ha_nn :=
        (doikovWeightStep_pos (p := 2) (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))).le
      have hA_pos := doikovWeightA_pos (p := 2) (by norm_num) (Nat.succ_pos k)
      positivity
    dsimp only [vAvg, y₀, e₀]
    rw [smul_smul, powerKernelGrad_unit0_smul (by norm_num) kind hcoeff_nn,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hvAvg0_ne : vAvg 0 ≠ 0 := by
    rw [hvAvg_val 0, doikovWeightStep_one (by norm_num), doikovWeightA_one]
    intro h0
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [e₀] at this
  have hvSimp0_eq : vSimp 0 = (1 / 4 : ℝ) • e₀ := by
    simp only [vSimp, ↓reduceIte, y₀, e₀]
    rw [powerKernelGrad_unit0_smul (by norm_num) kind (by norm_num)]
    norm_num
  have hvSimp0_ne : vSimp 0 ≠ 0 := by
    rw [hvSimp0_eq]
    intro h0
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [e₀] at this
  refine ⟨ySeq, vAvg, ySeq, vSimp, 0, hy₀_eq, hy₀_eq, rfl, ?_,
    hvAvg0_ne, hvSimp0_ne, hmin, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ySeq] using hy₀_ne
  · intro k
    simp only [ySeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine halfNormSq_witness_epsSubdiff 0 (vAvg k) ?_
    rw [zero_sub, norm_neg, hvAvg_val k, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg (sq_nonneg _), ← pow_mul]
    have hratio_nn : 0 ≤ doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1) :=
      div_nonneg
        (doikovWeightStep_pos (p := 2) (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))).le
        (doikovWeightA_pos (p := 2) (by norm_num) (Nat.succ_pos k)).le
    have hratio_le_one : doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1) ≤ 1 := by
      have hA_pos := doikovWeightA_pos (p := 2) (by norm_num) (Nat.succ_pos k)
      rw [div_le_one hA_pos, doikovWeightStep_succ]
      linarith [doikovWeightA_nonneg 2 k]
    have hratio_le_div : doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1) ≤
        3 / ((k : ℝ) + 1) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hA_pos := doikovWeightA_pos (p := 2) (by norm_num) (Nat.succ_pos k)
      have hmvt := doikovWeightStep_le_mul_rpow (p := 2) (by norm_num)
        (Nat.succ_le_succ (Nat.zero_le k))
      rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at hmvt
      have hA_eq : doikovWeightA 2 (k + 1) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (2 : ℝ) := by
        rw [doikovWeightA_def, Nat.cast_add, Nat.cast_one,
          show (2 : ℝ) + 1 = 1 + 2 by ring, Real.rpow_add hk_pos, Real.rpow_one]
      rw [div_le_div_iff₀ hA_pos hk_pos, hA_eq]
      nlinarith
    have hpow4 : (doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1)) ^ 4 ≤
        27 / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1) := by
      have hcube : (doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1)) ^ 3 ≤
          (3 / ((k : ℝ) + 1)) ^ 3 :=
        pow_le_pow_left₀ hratio_nn hratio_le_div 3
      have hpow_split : (doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1)) ^ 4 =
          (doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1)) *
            (doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1)) ^ 3 := by ring
      rw [hpow_split]
      have hle := mul_le_mul hratio_le_one hcube (pow_nonneg hratio_nn 3) zero_le_one
      have hrhs : 1 * (3 / ((k : ℝ) + 1)) ^ 3 = 27 / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1) := by
        rw [div_pow, show ((2 : ℝ) + 1) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      linarith [hle, hrhs]
    calc (2 : ℝ)⁻¹ *
          ((doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1)) * (1 / 2)) ^ (2 * 2)
        = (1 / 32 : ℝ) * (doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1)) ^ 4 := by ring
      _ ≤ (1 / 32 : ℝ) * (27 / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hpow4 (by norm_num)
      _ ≤ 1 / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1) := by
          have hk3 : 0 < ((k : ℝ) + 1) ^ ((2 : ℝ) + 1) := Real.rpow_pos_of_pos (by positivity) _
          rw [show (1 / 32 : ℝ) * (27 / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1)) =
              (27 / 32 : ℝ) / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hk3.le
  · intro k
    have hyk_smul : (doikovWeightA 2 k / doikovWeightA 2 (k + 1)) • ySeq k = 0 := by
      cases k with
      | zero => simp [doikovWeightA_zero (by norm_num : (0 : ℝ) < 2 + 1)]
      | succ k => simp [ySeq]
    have hySeq_succ : ySeq (k + 1) = 0 := by simp [ySeq]
    rw [hySeq_succ, hyk_smul, zero_add, one_smul, one_sub_doikovWeightA_div_eq 2 k]
    change 0 = (doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1)) • y₀ -
      powerConjKernelGrad kind 2 (powerKernelGrad kind 2
        ((doikovWeightStep 2 (k + 1) / doikovWeightA 2 (k + 1)) • y₀))
    rw [powerConjKernelGrad_comp_powerKernelGrad kind (by norm_num), sub_self]
  · refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).2
      ⟨√(2 * ((halfNormSq (ySeq 0)).toReal +
        ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1)) + 1), fun z hz ↦ ?_⟩
    simp only [Set.mem_ofPred_eq] at hz
    have hz_real : (2 : ℝ)⁻¹ * ‖z‖ ^ 2 ≤ (halfNormSq (ySeq 0)).toReal +
        ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1) := by
      rw [halfNormSq_apply, ← EReal.coe_toReal (VariationalAnalysis.halfNormSq_ne_top _)
          (VariationalAnalysis.halfNormSq_ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at hz
      exact hz
    have hnorm_sq : ‖z‖ ^ 2 ≤ 2 * ((halfNormSq (ySeq 0)).toReal +
        ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ ((2 : ℝ) + 1)) + 1 := by linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le hnorm_sq
  · intro k
    simp only [ySeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    cases k with
    | zero =>
      refine halfNormSq_witness_epsSubdiff 0 (vSimp 0) ?_
      rw [zero_sub, norm_neg, hvSimp0_eq, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (by norm_num)]
      norm_num
    | succ k =>
      simp only [vSimp, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      refine halfNormSq_witness_epsSubdiff 0 0 ?_
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
  · intro k
    cases k with
    | zero =>
      simp only [ySeq, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, one_smul,
        vSimp]
      rw [powerConjKernelGrad_comp_powerKernelGrad kind (by norm_num), sub_self]
    | succ k =>
      simp [ySeq, vSimp]

end Witnesses

end PaperLib.Optimization
