module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.VeryWeakSolution.SobolevSymbol

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Very Weak Solutions: Nonautonomous ODE Nets and Trajectory Moderateness

Foundations for parameter-dependent nonautonomous ODEs `γ'(t) = F ε t (γ t)` on `[0, T]` in real
Banach spaces `E`: time-dependent normed nets, time-dependent logarithmic `L^∞` nets, trajectory
moderateness, automatic bi-Lipschitz moderateness, and variational derivative integral laws for
`ODE.nonautFlow`.

## Main declarations

* Time-dependent normed nets and logarithmic `L^∞` nets: `VeryWeakSolution.IsModerateTimeNet`,
  `VeryWeakSolution.IsNegligibleTimeNet`, `VeryWeakSolution.isModerateTimeNet_iff_sSup`,
  `VeryWeakSolution.IsLogModerateTimeLInftyNet`,
  `VeryWeakSolution.IsLogModerateOneAddTimeLInftyNet`, and coordinate partial bridges
  `VeryWeakSolution.isLogModerateOneAddTimeLInftyNet_fderiv_of_coordinateDeriv`,
  `VeryWeakSolution.isLogModerateTimeLInftyNet_fderiv_of_coordinateDeriv`.
* Log-Lipschitz ODE trajectory moderateness and bi-Lipschitz moderateness:
  `VeryWeakSolution.norm_nonautFlow_le`, `VeryWeakSolution.isModerateTimeNet_nonautFlow`,
  `VeryWeakSolution.isModerateTimeNet_nonautFlow_of_fderiv`,
  `VeryWeakSolution.isModerateNet_exp_neg_mul_one_add_abs_log`,
  `VeryWeakSolution.isModerateNet_inv_exp_neg_mul_one_add_abs_log`,
  `VeryWeakSolution.bilipschitz_nonautFlow_of_isLogModerateOneAddTimeLInftyNet`.
* Variational derivative regularity and integral equations for `ODE.nonautFlow`:
  `VeryWeakSolution.continuousOn_iteratedFDeriv_nonautFlow`,
  `VeryWeakSolution.iteratedFDeriv_nonautFlow_init`,
  `VeryWeakSolution.iteratedFDeriv_nonautFlow_eq_integral`,
  `VeryWeakSolution.hasDerivAt_iteratedFDeriv_nonautFlow`.
-/

@[expose] public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff NNReal

namespace VeryWeakSolution

/-! ### 1. Time-Dependent Normed Nets and Logarithmic `L^∞` Nets -/

section TimeNormedNets

variable {F : Type*} [NormedAddCommGroup F]

/-- `C([0, T], F)`-moderateness of a time-dependent normed-space net `v : ℝ → ℝ → F`. -/
def IsModerateTimeNet (T : ℝ) (v : ℝ → ℝ → F) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
    ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖v ε t‖ ≤ c * ε ^ (-(N : ℤ))

theorem isModerateTimeNet_def (T : ℝ) (v : ℝ → ℝ → F) :
    IsModerateTimeNet T v = ((∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
      ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖v ε t‖ ≤ c * ε ^ (-(N : ℤ))) :=
  rfl

@[simp, grind =]
theorem isModerateTimeNet_iff {T : ℝ} {v : ℝ → ℝ → F} :
    IsModerateTimeNet T v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
      ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖v ε t‖ ≤ c * ε ^ (-(N : ℤ)) :=
  Iff.rfl

/-- `C([0, T], F)`-negligibility of a time-dependent normed-space net `v : ℝ → ℝ → F`. -/
def IsNegligibleTimeNet (T : ℝ) (v : ℝ → ℝ → F) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
    ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖v ε t‖ ≤ c * ε ^ q

theorem isNegligibleTimeNet_def (T : ℝ) (v : ℝ → ℝ → F) :
    IsNegligibleTimeNet T v = ((∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
      ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖v ε t‖ ≤ c * ε ^ q) := rfl

@[simp, grind =]
theorem isNegligibleTimeNet_iff {T : ℝ} {v : ℝ → ℝ → F} :
    IsNegligibleTimeNet T v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
      ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖v ε t‖ ≤ c * ε ^ q := Iff.rfl

/-- For `0 ≤ T`, `C([0, T], F)`-moderateness is equivalent to continuity on `[0, T]` and a moderate
supremum bound. -/
theorem isModerateTimeNet_iff_sSup {T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ → F} :
    IsModerateTimeNet T v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
      ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
        sSup ((fun t ↦ ‖v ε t‖) '' Icc 0 T) ≤ c * ε ^ (-(N : ℤ)) :=
  and_congr_right fun hcont ↦ ⟨fun ⟨N, c, hc, hbd⟩ ↦ ⟨N, c, hc, fun ε hε ↦
    csSup_le (Nonempty.image _ ⟨0, left_mem_Icc.mpr hT⟩) fun _ ⟨t, ht, hrt⟩ ↦
      hrt ▸ hbd ε hε t ht⟩, fun ⟨N, c, hc, hbd⟩ ↦ ⟨N, c, hc, fun ε hε t ht ↦
      (le_csSup (isCompact_Icc.bddAbove_image (hcont ε hε).norm) ⟨t, ht, rfl⟩).trans (hbd ε hε)⟩⟩

theorem IsNegligibleTimeNet.isModerateTimeNet {T : ℝ} {v : ℝ → ℝ → F}
    (hv : IsNegligibleTimeNet T v) : IsModerateTimeNet T v :=
  ⟨hv.1, let ⟨c, hc, hbd⟩ := hv.2 0; ⟨0, c, hc, fun ε hε t ht ↦ by simpa using hbd ε hε t ht⟩⟩

theorem IsModerateTimeNet.eval_time {T : ℝ} {v : ℝ → ℝ → F} (hv : IsModerateTimeNet T v)
    {t : ℝ} (ht : t ∈ Icc 0 T) : IsModerateNet (fun ε ↦ v ε t) :=
  let ⟨N, c, hc, hbd⟩ := hv.2; ⟨N, c, hc, fun ε hε ↦ hbd ε hε t ht⟩

theorem IsNegligibleTimeNet.eval_time {T : ℝ} {v : ℝ → ℝ → F} (hv : IsNegligibleTimeNet T v)
    {t : ℝ} (ht : t ∈ Icc 0 T) : IsNegligibleNet (fun ε ↦ v ε t) := fun q ↦
  let ⟨c, hc, hbd⟩ := hv.2 q; ⟨c, hc, fun ε hε ↦ hbd ε hε t ht⟩

theorem IsModerateTimeNet.restrict_time {T T' : ℝ} (hTT' : T' ≤ T) {v : ℝ → ℝ → F}
    (hv : IsModerateTimeNet T v) : IsModerateTimeNet T' v :=
  ⟨fun ε hε ↦ (hv.1 ε hε).mono (Icc_subset_Icc_right hTT'),
    let ⟨N, c, hc, hbd⟩ := hv.2; ⟨N, c, hc, fun ε hε t ht ↦ hbd ε hε t ⟨ht.1, ht.2.trans hTT'⟩⟩⟩

theorem IsNegligibleTimeNet.restrict_time {T T' : ℝ} (hTT' : T' ≤ T) {v : ℝ → ℝ → F}
    (hv : IsNegligibleTimeNet T v) : IsNegligibleTimeNet T' v :=
  ⟨fun ε hε ↦ (hv.1 ε hε).mono (Icc_subset_Icc_right hTT'),
    fun q ↦ let ⟨c, hc, hbd⟩ := hv.2 q
      ⟨c, hc, fun ε hε t ht ↦ hbd ε hε t ⟨ht.1, ht.2.trans hTT'⟩⟩⟩

theorem isModerateTimeNet_zero (T : ℝ) : IsModerateTimeNet T (0 : ℝ → ℝ → F) :=
  ⟨fun _ _ ↦ continuousOn_const, 0, 1, one_pos, fun _ _ _ _ ↦ by simp⟩

theorem isModerateTimeNet_const (T : ℝ) {v : ℝ → F} (hv : IsModerateNet v) :
    IsModerateTimeNet T (fun ε _ ↦ v ε) :=
  ⟨fun _ _ ↦ continuousOn_const, let ⟨N, c, hc, hbd⟩ := hv; ⟨N, c, hc, fun ε hε _ _ ↦ hbd ε hε⟩⟩

theorem IsModerateTimeNet.add {T : ℝ} {u v : ℝ → ℝ → F}
    (hu : IsModerateTimeNet T u) (hv : IsModerateTimeNet T v) : IsModerateTimeNet T (u + v) := by
  refine ⟨fun ε hε ↦ (hu.1 ε hε).add (hv.1 ε hε), ?_⟩
  obtain ⟨N₁, c₁, hc₁, h₁⟩ := hu.2; obtain ⟨N₂, c₂, hc₂, h₂⟩ := hv.2
  refine ⟨max N₁ N₂, c₁ + c₂, add_pos hc₁ hc₂, fun ε hε t ht ↦ ?_⟩
  have hz₁ : ε ^ (-(N₁ : ℤ)) ≤ ε ^ (-((max N₁ N₂ : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hε.1 _) (pow_le_pow_of_le_one hε.1.le hε.2 (le_max_left _ _))
  have hz₂ : ε ^ (-(N₂ : ℤ)) ≤ ε ^ (-((max N₁ N₂ : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hε.1 _) (pow_le_pow_of_le_one hε.1.le hε.2 (le_max_right _ _))
  calc ‖(u + v) ε t‖ ≤ ‖u ε t‖ + ‖v ε t‖ := norm_add_le _ _
    _ ≤ c₁ * ε ^ (-(N₁ : ℤ)) + c₂ * ε ^ (-(N₂ : ℤ)) := add_le_add (h₁ ε hε t ht) (h₂ ε hε t ht)
    _ ≤ (c₁ + c₂) * ε ^ (-((max N₁ N₂ : ℕ) : ℤ)) := by rw [add_mul]; gcongr

theorem IsModerateTimeNet.neg {T : ℝ} {v : ℝ → ℝ → F} (hv : IsModerateTimeNet T v) :
    IsModerateTimeNet T (-v) :=
  ⟨fun ε hε ↦ (hv.1 ε hε).neg, let ⟨N, c, hc, hbd⟩ := hv.2
    ⟨N, c, hc, fun ε hε t ht ↦ by simpa using hbd ε hε t ht⟩⟩

theorem IsModerateTimeNet.sub {T : ℝ} {u v : ℝ → ℝ → F}
    (hu : IsModerateTimeNet T u) (hv : IsModerateTimeNet T v) : IsModerateTimeNet T (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem isNegligibleTimeNet_zero (T : ℝ) : IsNegligibleTimeNet T (0 : ℝ → ℝ → F) :=
  ⟨fun _ _ ↦ continuousOn_const,
    fun q ↦ ⟨1, one_pos, fun _ hε _ _ ↦ by simpa using pow_nonneg hε.1.le q⟩⟩

theorem IsNegligibleTimeNet.add {T : ℝ} {u v : ℝ → ℝ → F}
    (hu : IsNegligibleTimeNet T u) (hv : IsNegligibleTimeNet T v) :
    IsNegligibleTimeNet T (u + v) :=
  ⟨fun ε hε ↦ (hu.1 ε hε).add (hv.1 ε hε), fun q ↦
    let ⟨c₁, hc₁, h₁⟩ := hu.2 q; let ⟨c₂, hc₂, h₂⟩ := hv.2 q
    ⟨c₁ + c₂, add_pos hc₁ hc₂, fun ε hε t ht ↦
      (norm_add_le _ _).trans ((add_le_add (h₁ ε hε t ht) (h₂ ε hε t ht)).trans (by rw [add_mul]))⟩⟩

theorem IsNegligibleTimeNet.neg {T : ℝ} {v : ℝ → ℝ → F} (hv : IsNegligibleTimeNet T v) :
    IsNegligibleTimeNet T (-v) :=
  ⟨fun ε hε ↦ (hv.1 ε hε).neg, fun q ↦ let ⟨c, hc, hbd⟩ := hv.2 q
    ⟨c, hc, fun ε hε t ht ↦ by simpa using hbd ε hε t ht⟩⟩

theorem IsNegligibleTimeNet.sub {T : ℝ} {u v : ℝ → ℝ → F}
    (hu : IsNegligibleTimeNet T u) (hv : IsNegligibleTimeNet T v) :
    IsNegligibleTimeNet T (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

end TimeNormedNets

section LogTimeLInftyNets

variable {E F : Type*} [NormedAddCommGroup F]

/-- Time-dependent uniform `L^∞`-logarithmic moderateness on `[0, T] × E`:
`‖v ε t x‖ ≤ c * |Real.log ε|` for `ε ∈ Ioc 0 1`, `t ∈ Icc 0 T`, `x : E`. -/
def IsLogModerateTimeLInftyNet (T : ℝ) (v : ℝ → ℝ → E → F) : Prop :=
  ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x : E, ‖v ε t x‖ ≤ c * |Real.log ε|

theorem isLogModerateTimeLInftyNet_def (T : ℝ) (v : ℝ → ℝ → E → F) :
    IsLogModerateTimeLInftyNet T v =
      ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x : E, ‖v ε t x‖ ≤ c * |Real.log ε| := rfl

@[simp, grind =]
theorem isLogModerateTimeLInftyNet_iff {T : ℝ} {v : ℝ → ℝ → E → F} :
    IsLogModerateTimeLInftyNet T v ↔
      ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x : E, ‖v ε t x‖ ≤ c * |Real.log ε| :=
  Iff.rfl

/-- Time-dependent shifted `L^∞`-logarithmic moderateness on `[0, T] × E`:
`‖v ε t x‖ ≤ c * (1 + |Real.log ε|)` for `ε ∈ Ioc 0 1`, `t ∈ Icc 0 T`, `x : E`. -/
def IsLogModerateOneAddTimeLInftyNet (T : ℝ) (v : ℝ → ℝ → E → F) : Prop :=
  ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x : E, ‖v ε t x‖ ≤ c * (1 + |Real.log ε|)

theorem isLogModerateOneAddTimeLInftyNet_def (T : ℝ) (v : ℝ → ℝ → E → F) :
    IsLogModerateOneAddTimeLInftyNet T v =
      ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x : E,
        ‖v ε t x‖ ≤ c * (1 + |Real.log ε|) := rfl

@[simp, grind =]
theorem isLogModerateOneAddTimeLInftyNet_iff {T : ℝ} {v : ℝ → ℝ → E → F} :
    IsLogModerateOneAddTimeLInftyNet T v ↔
      ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x : E,
        ‖v ε t x‖ ≤ c * (1 + |Real.log ε|) := Iff.rfl

theorem IsLogModerateTimeLInftyNet.isLogModerateOneAddTimeLInftyNet {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsLogModerateTimeLInftyNet T v) : IsLogModerateOneAddTimeLInftyNet T v :=
  let ⟨c, hc, hbd⟩ := hv
  ⟨c, hc, fun ε hε t ht x ↦ (hbd ε hε t ht x).trans (by nlinarith [abs_nonneg (Real.log ε)])⟩

theorem IsLogModerateTimeLInftyNet.eval_time {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsLogModerateTimeLInftyNet T v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsLogModerateLInftyNet (fun ε x ↦ v ε t x) :=
  let ⟨c, hc, hbd⟩ := hv; ⟨c, hc, fun ε hε x ↦ hbd ε hε t ht x⟩

theorem IsLogModerateOneAddTimeLInftyNet.restrict_time {T T' : ℝ} (hTT' : T' ≤ T)
    {v : ℝ → ℝ → E → F} (hv : IsLogModerateOneAddTimeLInftyNet T v) :
    IsLogModerateOneAddTimeLInftyNet T' v :=
  let ⟨c, hc, hbd⟩ := hv
  ⟨c, hc, fun ε hε t ht x ↦ hbd ε hε t ⟨ht.1, ht.2.trans hTT'⟩ x⟩

theorem IsLogModerateTimeLInftyNet.add {T : ℝ} {u v : ℝ → ℝ → E → F}
    (hu : IsLogModerateTimeLInftyNet T u) (hv : IsLogModerateTimeLInftyNet T v) :
    IsLogModerateTimeLInftyNet T (u + v) :=
  let ⟨c₁, hc₁, h₁⟩ := hu; let ⟨c₂, hc₂, h₂⟩ := hv
  ⟨c₁ + c₂, add_pos hc₁ hc₂, fun ε hε t ht x ↦
    (norm_add_le _ _).trans
      ((add_le_add (h₁ ε hε t ht x) (h₂ ε hε t ht x)).trans (by rw [add_mul]))⟩

theorem IsLogModerateOneAddTimeLInftyNet.add {T : ℝ} {u v : ℝ → ℝ → E → F}
    (hu : IsLogModerateOneAddTimeLInftyNet T u) (hv : IsLogModerateOneAddTimeLInftyNet T v) :
    IsLogModerateOneAddTimeLInftyNet T (u + v) :=
  let ⟨c₁, hc₁, h₁⟩ := hu; let ⟨c₂, hc₂, h₂⟩ := hv
  ⟨c₁ + c₂, add_pos hc₁ hc₂, fun ε hε t ht x ↦
    (norm_add_le _ _).trans
      ((add_le_add (h₁ ε hε t ht x) (h₂ ε hε t ht x)).trans (by rw [add_mul]))⟩

theorem IsLogModerateOneAddTimeLInftyNet.neg {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsLogModerateOneAddTimeLInftyNet T v) : IsLogModerateOneAddTimeLInftyNet T (-v) :=
  let ⟨c, hc, hbd⟩ := hv; ⟨c, hc, fun ε hε t ht x ↦ by simpa using hbd ε hε t ht x⟩

end LogTimeLInftyNets

section CoordinateLogBridge

private lemma norm_fderiv_coordinateSpace_le_sum {n : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : CoordinateSpace n → G) (x : CoordinateSpace n) :
    ‖fderiv ℝ f x‖ ≤ ∑ k : Fin n, ‖coordinateDeriv [k] f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun h ↦ ?_
  rw [(fderiv ℝ f x).apply_eq_sum_single h, mul_comm]
  simp_rw [coordinateDeriv_cons, coordinateDeriv_nil]
  exact PiLp.norm_sum_smul_le h fun k ↦ fderiv ℝ f x (EuclideanSpace.single k 1)

private lemma norm_coordinateSpace_le_sum_abs {n : ℕ} (y : CoordinateSpace n) :
    ‖y‖ ≤ ∑ j : Fin n, |y j| := by
  have hy : y = ∑ j : Fin n, y j • EuclideanSpace.single j (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y).symm
  conv_lhs => rw [hy]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (by simp)

private lemma norm_fderiv_coordinateSpace_self_le {n : ℕ}
    {f : CoordinateSpace n → CoordinateSpace n} (hf : ContDiff ℝ 1 f) (x : CoordinateSpace n) :
    ‖fderiv ℝ f x‖ ≤ ∑ k : Fin n, ∑ j : Fin n, ‖coordinateDeriv [k] (fun y ↦ f y j) x‖ := by
  refine (norm_fderiv_coordinateSpace_le_sum f x).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (norm_coordinateSpace_le_sum_abs _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).coordinateDeriv_comp_left [k]
    (by simpa using hf) x
  simpa only [Function.comp_def, PiLp.proj_apply, Real.norm_eq_abs] using
    le_of_eq (congrArg abs hproj).symm

/-- On `ℝⁿ`, if all first coordinate partial derivatives `∂_k F_j` of a `C¹`-in-space family `F`
are shifted-logarithmically `L^∞`-moderate on `[0, T] × ℝⁿ`, then so is the spatial Jacobian
`fderiv ℝ (F ε t) x`. -/
theorem isLogModerateOneAddTimeLInftyNet_fderiv_of_coordinateDeriv {n : ℕ} {T : ℝ}
    {F : ℝ → ℝ → CoordinateSpace n → CoordinateSpace n}
    (hF : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (F ε t))
    (hcoord : ∀ k j : Fin n,
      IsLogModerateOneAddTimeLInftyNet T
        (fun ε t x ↦ coordinateDeriv [k] (fun y ↦ F ε t y j) x)) :
    IsLogModerateOneAddTimeLInftyNet T (fun ε t x ↦ fderiv ℝ (F ε t) x) := by
  classical
  choose cf hcp hbd using hcoord
  have hsum_nn : 0 ≤ ∑ k : Fin n, ∑ j : Fin n, cf k j :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ (hcp k j).le
  refine ⟨(∑ k : Fin n, ∑ j : Fin n, cf k j) + 1, by linarith, fun ε hε t ht x ↦ ?_⟩
  refine (norm_fderiv_coordinateSpace_self_le (hF ε hε t ht) x).trans ?_
  have hsum : ∑ k : Fin n, ∑ j : Fin n, ‖coordinateDeriv [k] (fun y ↦ F ε t y j) x‖ ≤
      ∑ k : Fin n, ∑ j : Fin n, cf k j * (1 + |Real.log ε|) :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hbd k j ε hε t ht x
  refine hsum.trans ?_
  simp_rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg zero_le_one (abs_nonneg _))

/-- On `ℝⁿ`, if all first coordinate partial derivatives `∂_k F_j` of a `C¹`-in-space family `F`
are `L^∞`-logarithmically moderate on `[0, T] × ℝⁿ`, then so is the spatial Jacobian
`fderiv ℝ (F ε t) x`. -/
theorem isLogModerateTimeLInftyNet_fderiv_of_coordinateDeriv {n : ℕ} {T : ℝ}
    {F : ℝ → ℝ → CoordinateSpace n → CoordinateSpace n}
    (hF : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (F ε t))
    (hcoord : ∀ k j : Fin n,
      IsLogModerateTimeLInftyNet T (fun ε t x ↦ coordinateDeriv [k] (fun y ↦ F ε t y j) x)) :
    IsLogModerateTimeLInftyNet T (fun ε t x ↦ fderiv ℝ (F ε t) x) := by
  classical
  choose cf hcp hbd using hcoord
  have hsum_nn : 0 ≤ ∑ k : Fin n, ∑ j : Fin n, cf k j :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ (hcp k j).le
  refine ⟨(∑ k : Fin n, ∑ j : Fin n, cf k j) + 1, by linarith, fun ε hε t ht x ↦ ?_⟩
  refine (norm_fderiv_coordinateSpace_self_le (hF ε hε t ht) x).trans ?_
  have hsum : ∑ k : Fin n, ∑ j : Fin n, ‖coordinateDeriv [k] (fun y ↦ F ε t y j) x‖ ≤
      ∑ k : Fin n, ∑ j : Fin n, cf k j * |Real.log ε| :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hbd k j ε hε t ht x
  refine hsum.trans ?_
  simp_rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- On `ℝⁿ`, if all first spatial coordinate derivatives `∂_k (F ε t)` are
shifted-logarithmically `L^∞`-moderate on `[0, T] × ℝⁿ`, then so is `fderiv ℝ (F ε t) x`. -/
theorem isLogModerateOneAddTimeLInftyNet_fderiv_of_vectorCoordinateDeriv {n : ℕ} {T : ℝ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → ℝ → CoordinateSpace n → G}
    (hcoord : ∀ k : Fin n,
      IsLogModerateOneAddTimeLInftyNet T (fun ε t x ↦ coordinateDeriv [k] (F ε t) x)) :
    IsLogModerateOneAddTimeLInftyNet T (fun ε t x ↦ fderiv ℝ (F ε t) x) := by
  classical
  choose cf hcp hbd using hcoord
  have hsum_nn : 0 ≤ ∑ k : Fin n, cf k := Finset.sum_nonneg fun k _ ↦ (hcp k).le
  refine ⟨(∑ k : Fin n, cf k) + 1, by linarith, fun ε hε t ht x ↦ ?_⟩
  refine (norm_fderiv_coordinateSpace_le_sum (F ε t) x).trans ?_
  have hsum : ∑ k : Fin n, ‖coordinateDeriv [k] (F ε t) x‖ ≤
      ∑ k : Fin n, cf k * (1 + |Real.log ε|) :=
    Finset.sum_le_sum fun k _ ↦ hbd k ε hε t ht x
  refine hsum.trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg zero_le_one (abs_nonneg _))

end CoordinateLogBridge

/-! ### 2. Trajectory Moderateness and Automatic Bi-Lipschitz Moderateness -/

section TrajectoryAndBiLipschitz

/-- Explicit `(δ + ε * τ) * exp(K * τ)` upper bound on `gronwallBound δ K ε τ` for `K, ε ≥ 0`. -/
theorem gronwallBound_le_add_mul_exp {δ K ε τ : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε τ ≤ (δ + ε * τ) * Real.exp (K * τ) := by
  by_cases hK0 : K = 0
  · simp [hK0, gronwallBound_K0]
  · have h0 := TauCeti.gronwallBound_zero_le_mul_exp hK hε (x := τ)
    rw [gronwallBound_of_K_ne_0 hK0] at h0 ⊢
    linarith

/-- Trajectory norm bound for `ODE.nonautFlow` on `[a, b]` from a Lipschitz constant `K ≥ 0` and
a bound `‖G τ 0‖ ≤ M₀` for `τ ∈ [a, b]`. -/
theorem norm_nonautFlow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : ℝ → E → E} {a b K M₀ t₀ t : ℝ} (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀)
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hG_cont : ContinuousOn (uncurry G) (Icc a b ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hG_zero : ∀ τ ∈ Icc a b, ‖G τ 0‖ ≤ M₀) (x₀ : E) :
    ‖ODE.nonautFlow G a b t₀ x₀ t‖ ≤
      (‖x₀‖ + M₀ * |t - t₀|) * Real.exp (K * |t - t₀|) := by
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := ODE.nonautFlow G a b t₀ x₀)
    (f' := fun s ↦ G s (ODE.nonautFlow G a b t₀ x₀ s))
    (δ := ‖x₀‖) (K := K) (ε := M₀) ht₀
    (ODE.continuousOn_nonautFlow ht₀ hG_cont hG_lip x₀)
    (fun s hs ↦ ODE.hasDerivAt_nonautFlow ht₀ hG_cont hG_lip x₀ hs)
    (by simp [ODE.nonautFlow_init G ht₀ x₀])
    (fun s hs ↦ by
      have hsIcc := Ioo_subset_Icc_self hs
      calc ‖G s (ODE.nonautFlow G a b t₀ x₀ s)‖
          = ‖(G s (ODE.nonautFlow G a b t₀ x₀ s) - G s 0) + G s 0‖ := by simp
        _ ≤ ‖G s (ODE.nonautFlow G a b t₀ x₀ s) - G s 0‖ + ‖G s 0‖ := norm_add_le _ _
        _ ≤ K * ‖ODE.nonautFlow G a b t₀ x₀ s‖ + M₀ :=
            add_le_add (by simpa using hG_lip s hsIcc (ODE.nonautFlow G a b t₀ x₀ s) 0)
              (hG_zero s hsIcc))
    t ht
  exact hgr.trans (gronwallBound_le_add_mul_exp hK hM₀)

/-- Shifted-logarithmic exponential `ε ↦ Real.exp (a * (1 + |Real.log ε|))` is moderate. -/
theorem isModerateNet_exp_mul_one_add_abs_log (a : ℝ) :
    IsModerateNet (fun ε ↦ Real.exp (a * (1 + |Real.log ε|))) := by
  have hv : IsLogModerateOneAddNet (fun ε : ℝ ↦ (1 + |Real.log ε| : ℝ)) :=
    ⟨1, one_pos, fun ε hε ↦ by
      rw [Real.norm_of_nonneg (add_nonneg zero_le_one (abs_nonneg _)), one_mul]⟩
  have hm := isModerateNet_exp_mul_norm_of_isLogModerateOneAddNet a hv
  refine hm.mono_norm fun ε hε ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (add_nonneg zero_le_one (abs_nonneg _))]

/-- Decaying bi-Lipschitz constant `C(ε) = Real.exp (-(c * (1 + |Real.log ε|)) * T)` is
uniformly bounded and hence moderate for `c ≥ 0` and `T ≥ 0`. -/
theorem isModerateNet_exp_neg_mul_one_add_abs_log {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) :
    IsModerateNet (fun ε ↦ Real.exp (-(c * (1 + |Real.log ε|)) * T)) :=
  (isBoundedNet_iff.mpr ⟨1, one_pos, fun ε _ ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hnn : 0 ≤ c * (1 + |Real.log ε|) * T :=
      mul_nonneg (mul_nonneg hc (add_nonneg zero_le_one (abs_nonneg _))) hT
    linarith⟩).isModerateNet

/-- Reciprocal bi-Lipschitz constant `(C(ε))⁻¹ = (Real.exp (-(c * (1 + |Real.log ε|)) * T))⁻¹`
is moderate for every `c, T : ℝ`. -/
theorem isModerateNet_inv_exp_neg_mul_one_add_abs_log (c T : ℝ) :
    IsModerateNet (fun ε ↦ (Real.exp (-(c * (1 + |Real.log ε|)) * T))⁻¹) := by
  have heq : (fun ε : ℝ ↦ (Real.exp (-(c * (1 + |Real.log ε|)) * T))⁻¹) =
      fun ε ↦ Real.exp ((c * T) * (1 + |Real.log ε|)) := by
    ext ε; rw [← Real.exp_neg]; congr 1; ring
  rw [heq]
  exact isModerateNet_exp_mul_one_add_abs_log (c * T)

/-- **Trajectory moderateness**: if `x₀` is a moderate initial-state net and `F` is continuous on
`[0, T] × E`, moderate along `x = 0`, and shifted-logarithmically Lipschitz in `x`, then the
nonautonomous ODE trajectory `(ε, t) ↦ ODE.nonautFlow (F ε) 0 T t₀ (x₀ ε) t` is
`C([0, T], E)`-moderate. -/
theorem isModerateTimeNet_nonautFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T t₀ : ℝ} (hT : 0 ≤ T) (ht₀ : t₀ ∈ Icc 0 T)
    {F : ℝ → ℝ → E → E} {x₀ : ℝ → E}
    (hx₀ : IsModerateNet x₀)
    (hF_cont : ∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (uncurry (F ε)) (Icc 0 T ×ˢ univ))
    (hF_zero : IsModerateTimeNet T (fun ε t ↦ F ε t 0))
    {c_lip : ℝ} (hc_lip : 0 < c_lip)
    (hF_lip : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x y : E,
      ‖F ε t x - F ε t y‖ ≤ c_lip * (1 + |Real.log ε|) * ‖x - y‖) :
    IsModerateTimeNet T (fun ε t ↦ ODE.nonautFlow (F ε) 0 T t₀ (x₀ ε) t) := by
  refine ⟨fun ε hε ↦ ODE.continuousOn_nonautFlow ht₀ (hF_cont ε hε) (hF_lip ε hε) (x₀ ε), ?_⟩
  obtain ⟨N₀, M₀, hM₀, hF0_bd⟩ := hF_zero.2
  have hM : IsModerateNet (fun ε ↦ (‖x₀ ε‖ + M₀ * ε ^ (-(N₀ : ℤ)) * T) *
      Real.exp ((c_lip * T) * (1 + |Real.log ε|))) := by
    have hM₀_mod : IsModerateNet (fun ε ↦ M₀ * ε ^ (-(N₀ : ℤ)) * T) := by
      refine ⟨N₀, (M₀ + 1) * (T + 1), by positivity, fun ε hε ↦ ?_⟩
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM₀.le (zpow_nonneg hε.1.le _)) hT)]
      have hle : M₀ * T ≤ (M₀ + 1) * (T + 1) := by nlinarith
      calc M₀ * ε ^ (-(N₀ : ℤ)) * T = (M₀ * T) * ε ^ (-(N₀ : ℤ)) := by ring
        _ ≤ (M₀ + 1) * (T + 1) * ε ^ (-(N₀ : ℤ)) :=
            mul_le_mul_of_nonneg_right hle (zpow_nonneg hε.1.le _)
    exact (hx₀.norm.add hM₀_mod).mul (isModerateNet_exp_mul_one_add_abs_log (c_lip * T))
  obtain ⟨N, c, hc, hbd⟩ := hM
  refine ⟨N, c, hc, fun ε hε t ht ↦ ?_⟩
  have hK : 0 ≤ c_lip * (1 + |Real.log ε|) :=
    mul_nonneg hc_lip.le (add_nonneg zero_le_one (abs_nonneg _))
  have hM₀ε : 0 ≤ M₀ * ε ^ (-(N₀ : ℤ)) := mul_nonneg hM₀.le (zpow_nonneg hε.1.le _)
  have h_abs : |t - t₀| ≤ T := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
  have hnorm := norm_nonautFlow_le hK hM₀ε ht₀ ht (hF_cont ε hε) (hF_lip ε hε)
    (fun τ hτ ↦ hF0_bd ε hε τ hτ) (x₀ ε)
  have hexp : Real.exp (c_lip * (1 + |Real.log ε|) * |t - t₀|) ≤
      Real.exp ((c_lip * T) * (1 + |Real.log ε|)) :=
    Real.exp_le_exp.mpr (by
      rw [show (c_lip * T) * (1 + |Real.log ε|) = c_lip * (1 + |Real.log ε|) * T by ring]
      exact mul_le_mul_of_nonneg_left h_abs hK)
  have hstep : (‖x₀ ε‖ + M₀ * ε ^ (-(N₀ : ℤ)) * |t - t₀|) *
      Real.exp (c_lip * (1 + |Real.log ε|) * |t - t₀|) ≤
      (‖x₀ ε‖ + M₀ * ε ^ (-(N₀ : ℤ)) * T) * Real.exp ((c_lip * T) * (1 + |Real.log ε|)) :=
    mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left h_abs hM₀ε)) hexp
      (Real.exp_pos _).le (add_nonneg (norm_nonneg _) (mul_nonneg hM₀ε hT))
  have hbd_ε := hbd ε hε
  rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hM₀ε hT))
    (Real.exp_pos _).le)] at hbd_ε
  exact hnorm.trans (hstep.trans hbd_ε)

/-- **Trajectory moderateness from logarithmic spatial Jacobian**: `C¹`-in-space specialization
where `fderiv ℝ (F ε t)` is shifted-logarithmically `L^∞`-moderate on `[0, T] × E`. -/
theorem isModerateTimeNet_nonautFlow_of_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T t₀ : ℝ} (hT : 0 ≤ T) (ht₀ : t₀ ∈ Icc 0 T)
    {F : ℝ → ℝ → E → E} {x₀ : ℝ → E} (hx₀ : IsModerateNet x₀)
    (hF_cont : ∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (uncurry (F ε)) (Icc 0 T ×ˢ univ))
    (hF_diff : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, Differentiable ℝ (F ε t))
    (hF_zero : IsModerateTimeNet T (fun ε t ↦ F ε t 0))
    (hF_jac : IsLogModerateOneAddTimeLInftyNet T (fun ε t x ↦ fderiv ℝ (F ε t) x)) :
    IsModerateTimeNet T (fun ε t ↦ ODE.nonautFlow (F ε) 0 T t₀ (x₀ ε) t) := by
  obtain ⟨c, hc, hbd⟩ := hF_jac
  refine isModerateTimeNet_nonautFlow hT ht₀ hx₀ hF_cont hF_zero hc fun ε hε t ht x y ↦ ?_
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hF_diff ε hε t ht z)
    (fun z _ ↦ hbd ε hε t ht z) (mem_univ y) (mem_univ x)

/-- **Automatic bi-Lipschitz moderateness**: under a shifted-logarithmic spatial Jacobian bound
`‖fderiv ℝ (F ε t) x‖ ≤ c * (1 + |Real.log ε|)` on `[0, T] × E`, the flow map
`x ↦ ODE.nonautFlow (F ε) 0 T t₀ x t` is bi-Lipschitz with constant
`C(ε) = Real.exp (-(c * (1 + |Real.log ε|)) * T)`, and both `C(ε)` and `C(ε)⁻¹` are moderate
nets. -/
theorem bilipschitz_nonautFlow_of_isLogModerateOneAddTimeLInftyNet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → ℝ → E → E}
    (hF_cont : ∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (uncurry (F ε)) (Icc 0 T ×ˢ univ))
    (hF_diff : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, Differentiable ℝ (F ε t))
    {c : ℝ} (hc : 0 < c)
    (hF_jac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x : E,
      ‖fderiv ℝ (F ε t) x‖ ≤ c * (1 + |Real.log ε|)) :
    IsModerateNet (fun ε ↦ Real.exp (-(c * (1 + |Real.log ε|)) * T)) ∧
    IsModerateNet (fun ε ↦ (Real.exp (-(c * (1 + |Real.log ε|)) * T))⁻¹) ∧
    ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t₀ ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x y : E,
      Real.exp (-(c * (1 + |Real.log ε|)) * T) * ‖x - y‖ ≤
        ‖ODE.nonautFlow (F ε) 0 T t₀ x t - ODE.nonautFlow (F ε) 0 T t₀ y t‖ ∧
      ‖ODE.nonautFlow (F ε) 0 T t₀ x t - ODE.nonautFlow (F ε) 0 T t₀ y t‖ ≤
        (Real.exp (-(c * (1 + |Real.log ε|)) * T))⁻¹ * ‖x - y‖ := by
  refine ⟨isModerateNet_exp_neg_mul_one_add_abs_log hc.le hT,
    isModerateNet_inv_exp_neg_mul_one_add_abs_log c T, fun ε hε t₀ ht₀ t ht x y ↦ ?_⟩
  have hK : 0 ≤ c * (1 + |Real.log ε|) :=
    mul_nonneg hc.le (add_nonneg zero_le_one (abs_nonneg _))
  have hF_lip : ∀ τ ∈ Icc 0 T, ∀ u v : E,
      ‖F ε τ u - F ε τ v‖ ≤ c * (1 + |Real.log ε|) * ‖u - v‖ := fun τ hτ u v ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hF_diff ε hε τ hτ z)
      (fun z _ ↦ hF_jac ε hε τ hτ z) (mem_univ v) (mem_univ u)
  have h_abs : |t - t₀| ≤ T := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
  have hlow := ODE.exp_neg_mul_norm_sub_le_nonautFlow ht₀ ht (hF_cont ε hε) hF_lip x y
  have hup := ODE.dist_nonautFlow_self_le ht₀ ht (hF_cont ε hε) hF_lip x y
  rw [dist_eq_norm, dist_eq_norm] at hup
  have hexp_low : Real.exp (-(c * (1 + |Real.log ε|)) * T) ≤
      Real.exp (-(c * (1 + |Real.log ε|)) * |t - t₀|) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp_up : Real.exp (c * (1 + |Real.log ε|) * |t - t₀|) ≤
      (Real.exp (-(c * (1 + |Real.log ε|)) * T))⁻¹ := by
    rw [← Real.exp_neg, neg_mul, neg_neg]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_abs hK)
  exact ⟨(mul_le_mul_of_nonneg_right hexp_low (norm_nonneg _)).trans hlow,
    hup.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hexp_up (norm_nonneg _))⟩

end TrajectoryAndBiLipschitz

/-! ### 3. Variational Derivative Regularity and Integral Equations for `ODE.nonautFlow` -/

section FlowVariational

universe u

private noncomputable def volterraOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  let hab : a ≤ b := ht₀.1.trans ht₀.2
  ContinuousMap.intervalIntegralOperator a b hab -
    (ContinuousLinearMap.const ℝ (Icc a b)).comp
      ((ContinuousMap.evalCLM (R := ℝ) (⟨t₀, ht₀⟩ : Icc a b)).comp
        (ContinuousMap.intervalIntegralOperator a b hab))

private lemma volterraOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (f : C(Icc a b, E)) (t : Icc a b) :
    volterraOp ht₀ f t = ∫ s in t₀..(t : ℝ), f (projIcc a b (ht₀.1.trans ht₀.2) s) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hc : Continuous fun s : ℝ ↦ f (projIcc a b hab s) :=
    f.continuous.comp (continuous_projIcc (h := hab))
  simp only [volterraOp, FunLike.coe_sub, Pi.sub_apply, ContinuousMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.const_apply_apply,
    ContinuousMap.evalCLM_apply, ContinuousMap.intervalIntegralOperator_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a t₀) (hc.intervalIntegrable t₀ t), add_sub_cancel_left]

private noncomputable def nemytskii {K : Type*} [TopologicalSpace K]
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (G : K → E → F) (hG : Continuous (uncurry G)) (γ : C(K, E)) : C(K, F) :=
  ⟨fun t ↦ G t (γ t), hG.comp (continuous_id.prodMk γ.continuous)⟩

private lemma continuous_nemytskii {K : Type*} [MetricSpace K] [CompactSpace K]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (G : K → E → F) (hG : Continuous (uncurry G)) : Continuous (nemytskii G hG) := by
  rw [continuous_iff_continuousAt]; intro γ; rw [Metric.continuousAt_iff']; intro ε hε
  have hcomp : IsCompact (range fun t : K ↦ (t, γ t)) :=
    isCompact_range (continuous_id.prodMk γ.continuous)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt (uncurry G) (fun _ _ ↦ hG.continuousAt)
      (Metric.dist_mem_uniformity (half_pos hε))
  filter_upwards [ball_mem_nhds γ hδ] with h hh
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun t ↦ ?_) (half_lt_self hε)
  have hpair : dist (t, γ t) (t, h t) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hlt : dist (G t (γ t)) (G t (h t)) < ε / 2 := hd hpair (mem_range_self t)
  rw [dist_comm, dist_eq_norm] at hlt; exact hlt.le

private lemma hasFDerivAt_nemytskii {K : Type*} [MetricSpace K] [CompactSpace K]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : K → E → F) (hG_cont : Continuous (uncurry G)) (hG_diff : ∀ t, Differentiable ℝ (G t))
    (hG_fderiv : Continuous (fun p : K × E ↦ fderiv ℝ (G p.1) p.2)) (γ : C(K, E)) :
    HasFDerivAt (nemytskii G hG_cont) (ContinuousMap.applyContinuousLinearMap
        ⟨fun t ↦ fderiv ℝ (G t) (γ t), hG_fderiv.comp (continuous_id.prodMk γ.continuous)⟩) γ := by
  let Df : K × E → E →L[ℝ] F := fun p ↦ fderiv ℝ (G p.1) p.2
  have hcomp : IsCompact (range fun t : K ↦ (t, γ t)) :=
    isCompact_range (continuous_id.prodMk γ.continuous)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt Df (fun _ _ ↦ hG_fderiv.continuousAt)
      (Metric.dist_mem_uniformity hc)
  filter_upwards [ball_mem_nhds γ hδ] with h hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun t ↦ ?_
  have hpoint : dist (h t) (γ t) < δ := (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hbound : ∀ z ∈ segment ℝ (γ t) (h t), ‖fderiv ℝ (G t) z - fderiv ℝ (G t) (γ t)‖ ≤ c := by
    intro z hz
    have hseg : dist z (γ t) < δ := by
      simpa only [dist_eq_norm] using (norm_sub_le_of_mem_segment hz).trans_lt
        (by simpa only [dist_eq_norm] using hpoint)
    have hpair : dist (t, γ t) (t, z) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]; exact hseg
    have hlt : dist (Df (t, γ t)) (Df (t, z)) < c := hd hpair (mem_range_self t)
    rw [dist_comm, dist_eq_norm] at hlt; exact hlt.le
  simp only [ContinuousMap.sub_apply, nemytskii, ContinuousMap.coe_mk,
    ContinuousMap.applyContinuousLinearMap_apply]
  exact ((convex_segment (𝕜 := ℝ) (γ t) (h t)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ (hG_diff t z)) hbound (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (h - γ) t) hc.le)

private lemma continuous_fderiv_of_iter1 {K E F : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : K → E → F} (h1 : Continuous fun p : K × E ↦ iteratedFDeriv ℝ 1 (G p.1) p.2) :
    Continuous fun p : K × E ↦ fderiv ℝ (G p.1) p.2 := by
  have hfun : (fun p : K × E ↦ fderiv ℝ (G p.1) p.2) =
      (continuousMultilinearCurryFin1 ℝ E F) ∘
        (fun p : K × E ↦ iteratedFDeriv ℝ 1 (G p.1) p.2) := by
    ext p v; simp [continuousMultilinearCurryFin1_apply]
  rw [hfun]; exact (continuousMultilinearCurryFin1 ℝ E F).continuous.comp h1

private lemma contDiff_nemytskii_nat {K : Type*} [MetricSpace K] [CompactSpace K]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : K → E → F) (hG_cont : Continuous (uncurry G))
    (hG_smooth : ∀ t, ContDiff ℝ m (G t))
    (hG_iter : ∀ k ≤ m, Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (G p.1) p.2)) :
    ContDiff ℝ m (nemytskii G hG_cont) := by
  induction m generalizing F with
  | zero => exact contDiff_zero.mpr (continuous_nemytskii G hG_cont)
  | succ m ih =>
    have hG_fderiv_cont := continuous_fderiv_of_iter1 (hG_iter 1 (Nat.succ_le_succ (Nat.zero_le m)))
    have hG'_iter : ∀ k ≤ m,
        Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (G p.1) x) p.2) := by
      intro k hk
      have hfun : (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (G p.1) x) p.2) =
          (continuousMultilinearCurryRightEquiv' ℝ k E F) ∘
            (fun p : K × E ↦ iteratedFDeriv ℝ (k + 1) (G p.1) p.2) := by
        ext p; simp [iteratedFDeriv_succ_eq_comp_right]
      rw [hfun]
      exact (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous.comp
        (hG_iter (k + 1) (Nat.succ_le_succ hk))
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun γ ↦ ContinuousMap.applyContinuousLinearMap
        (nemytskii (fun t x ↦ fderiv ℝ (G t) x) hG_fderiv_cont γ),
      (ContinuousLinearMap.contDiff _).comp (ih (fun t x ↦ fderiv ℝ (G t) x) hG_fderiv_cont
        (fun t ↦ (hG_smooth t).fderiv_right (m := m) (by exact_mod_cast le_rfl)) hG'_iter),
      fun γ ↦ hasFDerivAt_nemytskii G hG_cont
        (fun t ↦ (hG_smooth t).differentiable (by simp)) hG_fderiv_cont γ⟩

private lemma contDiff_nemytskii {K : Type*} [MetricSpace K] [CompactSpace K]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} (G : K → E → F) (hG_cont : Continuous (uncurry G))
    (hG_smooth : ∀ t, ContDiff ℝ (n : ℕ∞ω) (G t))
    (hG_iter : ∀ k : ℕ, (k : ℕ∞) ≤ n →
      Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (G p.1) p.2)) :
    ContDiff ℝ (n : ℕ∞ω) (nemytskii G hG_cont) := by
  induction n using ENat.recTopCoe with
  | top =>
    exact contDiff_infty.mpr fun m ↦ contDiff_nemytskii_nat m G hG_cont
      (fun t ↦ (hG_smooth t).of_le (by simp)) (fun k _ ↦ hG_iter k le_top)
  | coe m =>
    exact contDiff_nemytskii_nat m G hG_cont hG_smooth (fun k hk ↦ hG_iter k (by exact_mod_cast hk))

private lemma continuousOn_uncurry_of_iteratedFDeriv_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → E → F} {s : Set ℝ}
    (h0 : ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (G p.1) p.2) (s ×ˢ univ)) :
    ContinuousOn (uncurry G) (s ×ˢ univ) := by
  have hfun : uncurry G = (continuousMultilinearCurryFin0 ℝ E F) ∘
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (G p.1) p.2) := by
    ext p; simp [uncurry, continuousMultilinearCurryFin0_apply]
  rw [hfun]; exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn h0

private lemma iteratedFDeriv_nonautFlow_path_repr {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ∞ (F τ))
    (hF_iter : ∀ j : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖) :
    let Φ : E → C(Icc a b, E) := fun y ↦ ⟨fun s : Icc a b ↦ ODE.nonautFlow F a b t₀ y s,
      (ODE.continuousOn_nonautFlow ht₀ (continuousOn_uncurry_of_iteratedFDeriv_zero (hF_iter 0))
        hF_lip y).comp_continuous continuous_subtype_val fun s ↦ s.2⟩
    ContDiff ℝ ∞ Φ ∧ ∃ Ψ : E → C(Icc a b, E), ContDiff ℝ ∞ Ψ ∧
      (∀ y : E, ∀ s : Icc a b, Ψ y s = F s (ODE.nonautFlow F a b t₀ y s)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ x : E, ∀ t₁ t₂ : Icc a b,
        ‖iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₁) x -
            iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₂) x‖ ≤
          |(t₁ : ℝ) - (t₂ : ℝ)| * ‖iteratedFDeriv ℝ k Ψ x‖) ∧
      (∀ k : ℕ, ∀ hk : 1 ≤ k, ∀ x : E, ∀ v : Fin k → E,
        ContinuousOn (fun s ↦ iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y s) x v)
          (Icc a b) ∧
        (2 ≤ k → iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₀) x v = 0) ∧
        (∀ t : Icc a b, iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t) x v -
            (if k = 1 then v ⟨0, hk⟩ else 0) =
          ∫ r in t₀..(t : ℝ),
            iteratedFDeriv ℝ k (fun y ↦ F r (ODE.nonautFlow F a b t₀ y r)) x v) ∧
        ∀ s ∈ Ioo a b,
          HasDerivAt (fun r ↦ iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y r) x v)
            (iteratedFDeriv ℝ k (fun y ↦ F s (ODE.nonautFlow F a b t₀ y s)) x v) s) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hF_cont := continuousOn_uncurry_of_iteratedFDeriv_zero (hF_iter 0)
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  have hpath : ContDiff ℝ ∞ (fun y : E ↦
      (⟨fun s : Icc a b ↦ ODE.nonautFlow F a b t₀ y s,
        (ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip y).comp_continuous continuous_subtype_val
          fun s ↦ s.2⟩ : C(Icc a b, E))) := by
    simpa [htop] using ODE.contDiff_nonautFlow_path (n := (⊤ : ℕ∞)) ht₀ hF_cont
      (by simpa [htop] using hF_smooth) (fun k _ ↦ hF_iter k) hF_lip
  let Φ : E → C(Icc a b, E) := fun y ↦ ⟨fun s : Icc a b ↦ ODE.nonautFlow F a b t₀ y s,
    (ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip y).comp_continuous continuous_subtype_val
      fun s ↦ s.2⟩
  let G : Icc a b → E → E := fun s y ↦ F s y
  have hG_cont : Continuous (uncurry G) :=
    hF_cont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2, mem_univ _⟩
  have hN : ContDiff ℝ ∞ (nemytskii G hG_cont) :=
    contDiff_nemytskii (n := (⊤ : ℕ∞)) G hG_cont (fun s ↦ hF_smooth s s.2)
      (fun r _ ↦ (hF_iter r).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨p.1.2, mem_univ _⟩)
  let Ψ : E → C(Icc a b, E) := fun y ↦ nemytskii G hG_cont (Φ y)
  have hNΦ : ContDiff ℝ ∞ Ψ := hN.comp hpath
  have hΦ_eq : Φ = (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) +
      (fun y ↦ volterraOp ht₀ (Ψ y)) := by
    ext y s
    simp only [Φ, Ψ, Pi.add_apply, ContinuousMap.add_apply, ContinuousLinearMap.const_apply_apply,
      volterraOp_apply, ContinuousMap.coe_mk]
    have hcongr : ∫ r in t₀..(s : ℝ), nemytskii G hG_cont (Φ y) (projIcc a b hab r) =
        ∫ r in t₀..(s : ℝ), F r (ODE.nonautFlow F a b t₀ y r) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        simp [nemytskii, G, Φ, projIcc_of_mem hab (uIcc_subset_Icc ht₀ s.2 hr)]
    rw [hcongr]; exact ODE.nonautFlow_eq_integral ht₀ hF_cont hF_lip y s.2
  have hiter_const : ∀ k : ℕ, 2 ≤ k → iteratedFDeriv ℝ k
      (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    ext x v s
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      show (fun y : E ↦ fderiv ℝ (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) y) =
        fun _ ↦ ContinuousLinearMap.const ℝ (Icc a b) by
          ext y w t; exact congrArg (fun L : E →L[ℝ] C(Icc a b, E) ↦ L w t)
            (ContinuousLinearMap.fderiv
              (ContinuousLinearMap.const ℝ (Icc a b) : E →L[ℝ] C(Icc a b, E))),
      iteratedFDeriv_const_of_ne (by omega : m ≠ 0), Pi.zero_apply, map_zero]
    simp
  have hiter_Φ : ∀ k : ℕ, ∀ hk : 1 ≤ k, ∀ x : E, ∀ v : Fin k → E, ∀ t : Icc a b,
      iteratedFDeriv ℝ k Φ x v t - (if k = 1 then v ⟨0, hk⟩ else 0) =
        ∫ r in t₀..(t : ℝ), iteratedFDeriv ℝ k Ψ x v (projIcc a b hab r) := by
    intro k hk x v t
    have h1 : ContDiff ℝ ∞ (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) :=
      (ContinuousLinearMap.const ℝ (Icc a b) : E →L[ℝ] C(Icc a b, E)).contDiff
    have h2 : ContDiff ℝ ∞ (fun y ↦ volterraOp ht₀ (Ψ y)) :=
      ((volterraOp ht₀).contDiff.comp hNΦ : ContDiff ℝ ∞ ((volterraOp ht₀) ∘ Ψ))
    have hcomp : iteratedFDeriv ℝ k (fun y ↦ (volterraOp ht₀) (Ψ y)) x =
        (volterraOp ht₀).compContinuousMultilinearMap (iteratedFDeriv ℝ k Ψ x) :=
      (volterraOp ht₀).iteratedFDeriv_comp_left (f := Ψ) hNΦ.contDiffAt (by simp)
    have hadd : iteratedFDeriv ℝ k Φ x =
        iteratedFDeriv ℝ k (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) x +
        (volterraOp ht₀).compContinuousMultilinearMap (iteratedFDeriv ℝ k Ψ x) := by
      rw [(congrArg (fun f ↦ iteratedFDeriv ℝ k f x) hΦ_eq).trans
        (congrFun (iteratedFDeriv_add (h1.of_le (by simp)) (h2.of_le (by simp))) x),
        Pi.add_apply, hcomp]
    have hev : (iteratedFDeriv ℝ k Φ x v) t =
        (iteratedFDeriv ℝ k (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E)) x v) t +
        ∫ r in t₀..(t : ℝ), iteratedFDeriv ℝ k Ψ x v (projIcc a b hab r) := by
      simpa only [add_apply, ContinuousMap.add_apply,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        volterraOp_apply] using congrArg (fun M ↦ M v t) hadd
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hc1 : (iteratedFDeriv ℝ 1 (ContinuousLinearMap.const ℝ (Icc a b) : E → C(Icc a b, E))
          x v) t = v ⟨0, hk⟩ := by
        rw [iteratedFDeriv_one_apply, (ContinuousLinearMap.const ℝ (Icc a b) :
          E →L[ℝ] C(Icc a b, E)).fderiv]
        rfl
      rw [hev, hc1]; simp
    · have hk2' : 2 ≤ k := hk2
      rw [hev, hiter_const k hk2', Pi.zero_apply, zero_apply,
        ContinuousMap.zero_apply, zero_add]
      split_ifs with hk1
      · exact absurd hk1 (by omega)
      · exact sub_zero _
  have hΦ_eval (k : ℕ) (x : E) (v : Fin k → E) (s : Icc a b) :
      iteratedFDeriv ℝ k Φ x v s =
        iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y s) x v :=
    (congrArg (fun M ↦ M v) ((ContinuousMap.evalCLM (R := ℝ) s).iteratedFDeriv_comp_left
      (x := x) (i := k) hpath.contDiffAt (by simp))).symm
  have hΨ_eval (k : ℕ) (x : E) (v : Fin k → E) (s : Icc a b) :
      iteratedFDeriv ℝ k Ψ x v s =
        iteratedFDeriv ℝ k (fun y ↦ F s (ODE.nonautFlow F a b t₀ y s)) x v :=
    (congrArg (fun M ↦ M v) ((ContinuousMap.evalCLM (R := ℝ) s).iteratedFDeriv_comp_left
      (x := x) (i := k) hNΦ.contDiffAt (by simp))).symm
  refine ⟨hpath, Ψ, hNΦ, fun y s ↦ rfl, fun k hk x t₁ t₂ ↦ ?_, fun k hk x v ↦ ?_⟩
  · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    have hdiff_v : iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₁) x v -
        iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₂) x v =
        ∫ r in (t₂ : ℝ)..(t₁ : ℝ), iteratedFDeriv ℝ k Ψ x v (projIcc a b hab r) := by
      rw [← hΦ_eval k x v t₁, ← hΦ_eval k x v t₂]
      have hsub := congrArg₂ (· - ·) (hiter_Φ k hk x v t₁) (hiter_Φ k hk x v t₂)
      have hint1 : IntervalIntegrable (fun r ↦ iteratedFDeriv ℝ k Ψ x v (projIcc a b hab r))
          volume t₀ (t₁ : ℝ) :=
        ((iteratedFDeriv ℝ k Ψ x v).continuous.comp
          (continuous_projIcc (h := hab))).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun r ↦ iteratedFDeriv ℝ k Ψ x v (projIcc a b hab r))
          volume t₀ (t₂ : ℝ) :=
        ((iteratedFDeriv ℝ k Ψ x v).continuous.comp
          (continuous_projIcc (h := hab))).intervalIntegrable _ _
      rw [sub_sub_sub_cancel_right] at hsub
      rw [hsub, sub_eq_add_neg, ← intervalIntegral.integral_symm, add_comm,
        intervalIntegral.integral_add_adjacent_intervals hint2.symm hint1]
    rw [sub_apply, hdiff_v]
    have hbd : ∀ r ∈ uIoc (t₂ : ℝ) (t₁ : ℝ),
        ‖iteratedFDeriv ℝ k Ψ x v (projIcc a b hab r)‖ ≤
          ‖iteratedFDeriv ℝ k Ψ x‖ * ∏ i : Fin k, ‖v i‖ := fun r _ ↦
      (ContinuousMap.norm_coe_le_norm (iteratedFDeriv ℝ k Ψ x v) _).trans
        ((iteratedFDeriv ℝ k Ψ x).le_opNorm v)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq (by
      rw [abs_sub_comm]; ring)
  · refine ⟨((iteratedFDeriv ℝ k Φ x v).continuous.comp
        (continuous_projIcc (h := hab))).continuousOn.congr fun s hs ↦ by
          simp only [Function.comp_apply, projIcc_of_mem hab hs, hΦ_eval k x v ⟨s, hs⟩],
      fun hk2 ↦ by
        have h0 := hiter_Φ k hk x v ⟨t₀, ht₀⟩
        rw [intervalIntegral.integral_same] at h0
        split_ifs at h0 with hk1
        · exact absurd hk1 (by omega)
        · rw [sub_zero] at h0; rwa [← hΦ_eval k x v ⟨t₀, ht₀⟩],
      fun t ↦ ?_, fun s hs ↦ ?_⟩
    · rw [← hΦ_eval k x v t, hiter_Φ k hk x v t]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr_mem : r ∈ Icc a b := uIcc_subset_Icc ht₀ t.2 hr
      rw [projIcc_of_mem hab hr_mem, hΨ_eval k x v ⟨r, hr_mem⟩]
    · have hprim :=
        (((iteratedFDeriv ℝ k Ψ x v).continuous.comp
          (continuous_projIcc (h := hab))).integral_hasStrictDerivAt t₀ s).hasDerivAt.const_add
            (if k = 1 then v ⟨0, hk⟩ else 0)
      simp only [Function.comp_apply, projIcc_of_mem hab (Ioo_subset_Icc_self hs),
        hΨ_eval k x v ⟨s, Ioo_subset_Icc_self hs⟩] at hprim
      refine hprim.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2)
        fun r hr ↦ ?_)
      dsimp only
      have hpt := hiter_Φ k hk x v ⟨r, hr⟩
      rw [sub_eq_iff_eq_add'] at hpt
      rw [← hΦ_eval k x v ⟨r, hr⟩, hpt]

/-- Joint continuity of `(t, x) ↦ iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t) x`
on `[a, b] × E` in the operator norm of `E [×k]→L[ℝ] E`. -/
theorem continuousOn_iteratedFDeriv_nonautFlow {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ∞ (F τ))
    (hF_iter : ∀ j : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖) (k : ℕ) :
    ContinuousOn
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (fun y : E ↦ ODE.nonautFlow F a b t₀ y p.1) p.2)
      (Icc a b ×ˢ univ) := by
  have hrepr := iteratedFDeriv_nonautFlow_path_repr ht₀ hF_smooth hF_iter hF_lip
  obtain ⟨hpath, Ψ, _, _, htime, _⟩ := hrepr
  rw [continuousOn_iff_continuous_domRestrict]
  let Φ : E → C(Icc a b, E) := fun y ↦ ⟨fun s : Icc a b ↦ ODE.nonautFlow F a b t₀ y s,
    (ODE.continuousOn_nonautFlow ht₀ (continuousOn_uncurry_of_iteratedFDeriv_zero (hF_iter 0))
      hF_lip y).comp_continuous continuous_subtype_val fun s ↦ s.2⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [continuous_iff_continuousAt]; rintro ⟨⟨t₂, x₀⟩, ht₂, _⟩
    rw [Metric.continuousAt_iff']; intro ε hε
    have hΦ_cont : ContinuousAt Φ x₀ := hpath.continuous.continuousAt
    have h0_cont : ContinuousAt (fun t : Icc a b ↦ Φ x₀ t) ⟨t₂, ht₂⟩ :=
      (Φ x₀).continuous.continuousAt
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.mp hΦ_cont (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.mp h0_cont (ε / 2) (half_pos hε)
    rw [Metric.eventually_nhds_iff]
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro ⟨⟨t₁, x⟩, ht₁, _⟩ hdist
    have hx_dist : dist x x₀ < δ₁ :=
      (le_max_right (dist t₁ t₂) (dist x x₀)).trans_lt
        (by simpa [Subtype.dist_eq, Prod.dist_eq] using hdist.trans_le (min_le_left _ _))
    have ht_dist : dist (⟨t₁, ht₁⟩ : Icc a b) ⟨t₂, ht₂⟩ < δ₂ :=
      (le_max_left (dist t₁ t₂) (dist x x₀)).trans_lt
        (by simpa [Subtype.dist_eq, Prod.dist_eq] using hdist.trans_le (min_le_right _ _))
    change dist (iteratedFDeriv ℝ 0 (fun y ↦ ODE.nonautFlow F a b t₀ y t₁) x)
        (iteratedFDeriv ℝ 0 (fun y ↦ ODE.nonautFlow F a b t₀ y t₂) x₀) < ε
    rw [dist_eq_norm, ← (continuousMultilinearCurryFin0 ℝ E E).norm_map]
    simp only [LinearIsometryEquiv.map_sub, continuousMultilinearCurryFin0_apply]
    calc ‖ODE.nonautFlow F a b t₀ x t₁ - ODE.nonautFlow F a b t₀ x₀ t₂‖
        = ‖(Φ x ⟨t₁, ht₁⟩ - Φ x₀ ⟨t₁, ht₁⟩) + (Φ x₀ ⟨t₁, ht₁⟩ - Φ x₀ ⟨t₂, ht₂⟩)‖ := by
          simp [Φ]
      _ ≤ ‖Φ x ⟨t₁, ht₁⟩ - Φ x₀ ⟨t₁, ht₁⟩‖ + ‖Φ x₀ ⟨t₁, ht₁⟩ - Φ x₀ ⟨t₂, ht₂⟩‖ :=
          norm_add_le _ _
      _ ≤ ‖Φ x - Φ x₀‖ + dist (Φ x₀ ⟨t₁, ht₁⟩) (Φ x₀ ⟨t₂, ht₂⟩) :=
          add_le_add (ContinuousMap.norm_coe_le_norm (Φ x - Φ x₀) _) (by rw [dist_eq_norm])
      _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hδ₁_bd hx_dist)
          (hδ₂_bd ht_dist)
      _ = ε := add_halves ε
  · rw [continuous_iff_continuousAt]; rintro ⟨⟨t₂, x₀⟩, ht₂, _⟩
    rw [Metric.continuousAt_iff']; intro ε hε
    have hDΦ : ContinuousAt (iteratedFDeriv ℝ k Φ) x₀ :=
      (hpath.continuous_iteratedFDeriv (by simp)).continuousAt
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.mp hDΦ (ε / 2) (half_pos hε)
    let R : ℝ := ‖iteratedFDeriv ℝ k Ψ x₀‖ + 1
    have hR : 0 < R := by positivity
    rw [Metric.eventually_nhds_iff]
    refine ⟨min δ₁ (ε / (2 * R)), lt_min hδ₁ (by positivity), ?_⟩
    rintro ⟨⟨t₁, x⟩, ht₁, _⟩ hdist
    have hx_dist : dist x x₀ < δ₁ :=
      (le_max_right (dist t₁ t₂) (dist x x₀)).trans_lt
        (by simpa [Subtype.dist_eq, Prod.dist_eq] using hdist.trans_le (min_le_left _ _))
    have ht_dist : |t₁ - t₂| < ε / (2 * R) := by
      have h1 : dist t₁ t₂ < ε / (2 * R) :=
        (le_max_left (dist t₁ t₂) (dist x x₀)).trans_lt
          (by simpa [Subtype.dist_eq, Prod.dist_eq] using hdist.trans_le (min_le_right _ _))
      simpa [Real.dist_eq] using h1
    change dist (iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₁) x)
        (iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₂) x₀) < ε
    have hspat : ‖iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₁) x -
        iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₁) x₀‖ < ε / 2 := by
      have hev : ∀ z : E, iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₁) z =
          (ContinuousMap.evalCLM (R := ℝ) (⟨t₁, ht₁⟩ : Icc a b)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ k Φ z) := fun z ↦ by
        have hc := (ContinuousMap.evalCLM (R := ℝ) (⟨t₁, ht₁⟩ : Icc a b)).iteratedFDeriv_comp_left
          (f := Φ) (x := z) (i := k) hpath.contDiffAt (by simp)
        simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, Φ, ContinuousMap.coe_mk] using
          hc
      have hsub_map :
          (ContinuousMap.evalCLM (R := ℝ) (⟨t₁, ht₁⟩ : Icc a b)).compContinuousMultilinearMap
              (iteratedFDeriv ℝ k Φ x) -
            (ContinuousMap.evalCLM (R := ℝ) (⟨t₁, ht₁⟩ : Icc a b)).compContinuousMultilinearMap
              (iteratedFDeriv ℝ k Φ x₀) =
            (ContinuousMap.evalCLM (R := ℝ) (⟨t₁, ht₁⟩ : Icc a b)).compContinuousMultilinearMap
              (iteratedFDeriv ℝ k Φ x - iteratedFDeriv ℝ k Φ x₀) := by
        ext v; simp
      rw [hev x, hev x₀, hsub_map]
      have heval_le : ‖(ContinuousMap.evalCLM (R := ℝ) (⟨t₁, ht₁⟩ : Icc a b) :
          C(Icc a b, E) →L[ℝ] E)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
          (ContinuousMap.norm_coe_le_norm f _).trans_eq (one_mul _).symm
      calc ‖(ContinuousMap.evalCLM (R := ℝ) (⟨t₁, ht₁⟩ : Icc a b)).compContinuousMultilinearMap
              (iteratedFDeriv ℝ k Φ x - iteratedFDeriv ℝ k Φ x₀)‖
          ≤ ‖ContinuousMap.evalCLM (R := ℝ) (⟨t₁, ht₁⟩ : Icc a b)‖ *
              ‖iteratedFDeriv ℝ k Φ x - iteratedFDeriv ℝ k Φ x₀‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ k Φ x - iteratedFDeriv ℝ k Φ x₀‖ :=
            mul_le_mul_of_nonneg_right heval_le (norm_nonneg _)
        _ < ε / 2 := by simpa [dist_eq_norm] using hδ₁_bd hx_dist
    have htemp : ‖iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₁) x₀ -
        iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₂) x₀‖ < ε / 2 := by
      refine (htime k hk x₀ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩).trans_lt ?_
      calc |t₁ - t₂| * ‖iteratedFDeriv ℝ k Ψ x₀‖
          ≤ |t₁ - t₂| * R := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε / (2 * R)) * R := mul_lt_mul_of_pos_right ht_dist hR
        _ = ε / 2 := by field_simp [hR.ne']
    rw [dist_eq_norm]
    calc ‖iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₁) x -
            iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₂) x₀‖
        = ‖(iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₁) x -
              iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₁) x₀) +
            (iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₁) x₀ -
              iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₂) x₀)‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hspat htemp
      _ = ε := add_halves ε

/-- Higher spatial derivatives (`k ≥ 2`) of `ODE.nonautFlow` vanish at initial time `t₀`. -/
theorem iteratedFDeriv_nonautFlow_init {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ∞ (F τ))
    (hF_iter : ∀ j : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    {k : ℕ} (hk : 2 ≤ k) (x : E) (v : Fin k → E) :
    iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t₀) x v = 0 := by
  obtain ⟨_, _, _, _, _, hrest⟩ := iteratedFDeriv_nonautFlow_path_repr ht₀ hF_smooth hF_iter hF_lip
  exact (hrest k (by omega) x v).2.1 hk

/-- Integral equation for `iteratedFDeriv ℝ k` (`k ≥ 1`) of `ODE.nonautFlow` in time `t`. -/
theorem iteratedFDeriv_nonautFlow_eq_integral {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ∞ (F τ))
    (hF_iter : ∀ j : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    {k : ℕ} (hk : 1 ≤ k) (x : E) (v : Fin k → E) :
    iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y t) x v -
        (if k = 1 then v ⟨0, hk⟩ else 0) =
      ∫ r in t₀..t, iteratedFDeriv ℝ k (fun y ↦ F r (ODE.nonautFlow F a b t₀ y r)) x v := by
  obtain ⟨_, _, _, _, _, hrest⟩ := iteratedFDeriv_nonautFlow_path_repr ht₀ hF_smooth hF_iter hF_lip
  exact (hrest k hk x v).2.2.1 ⟨t, ht⟩

/-- Time-differentiability of `iteratedFDeriv ℝ k` (`k ≥ 1`) of `ODE.nonautFlow` on `(a, b)`. -/
theorem hasDerivAt_iteratedFDeriv_nonautFlow {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {a b K t₀ s : ℝ} (ht₀ : t₀ ∈ Icc a b) (hs : s ∈ Ioo a b)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ∞ (F τ))
    (hF_iter : ∀ j : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    {k : ℕ} (hk : 1 ≤ k) (x : E) (v : Fin k → E) :
    HasDerivAt (fun r ↦ iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t₀ y r) x v)
      (iteratedFDeriv ℝ k (fun y ↦ F s (ODE.nonautFlow F a b t₀ y s)) x v) s := by
  obtain ⟨_, _, _, _, _, hrest⟩ := iteratedFDeriv_nonautFlow_path_repr ht₀ hF_smooth hF_iter hF_lip
  exact (hrest k hk x v).2.2.2 s hs

end FlowVariational

end VeryWeakSolution
