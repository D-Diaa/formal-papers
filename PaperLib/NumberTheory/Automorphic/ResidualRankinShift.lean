module

public import PaperLib.NumberTheory.Automorphic.ConstantTermExponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.Contour.Residue.SimplePole

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Partial Rankin--Selberg Products and Residual Poles on $\mathrm{GL}_n(\mathbb{A}_F)$

This module formalizes the analytic partial Rankin--Selberg shift-product decomposition, rightmost
simple-pole calculus, interior zero-pole cancellation, and cuspidal-versus-residual
spectral pole separation for discrete-spectrum Speh segments $\Delta(\sigma, d)$ on
$\mathrm{GL}_n(\mathbb{A}_F)$ ($n = r d$) over an arbitrary number field $F$, following C. Moeglin
and J.-L. Waldspurger (1989), *Le spectre résiduel de $\mathrm{GL}(n)$*, Ann. Sci. École Norm. Sup.
(4) 22, 605--674, and J. Arthur (2013), *The Endoscopic Classification of Representations:
Orthogonal and Symplectic Groups*, Amer. Math. Soc. Colloq. Publ. 61, §§1.2--1.4.

## Main declarations

- `AutomorphicForm.HasSimplePoleWithResidue`, `AutomorphicForm.HasSimpleRankinPoleAt`,
  `AutomorphicForm.hasSimplePoleWithResidue_sub_const`,
  `AutomorphicForm.HasSimplePoleWithResidue.mul_of_eventually_differentiableAt`
- `AutomorphicForm.IsCuspidalOffDiagFactor`, `AutomorphicForm.IsCuspidalSelfRankinFactor`,
  `AutomorphicForm.localEulerFactor`, `AutomorphicForm.finiteEulerProduct`,
  `AutomorphicForm.numberFieldPartialZetaFactor`,
  `AutomorphicForm.isCuspidalSelfRankinFactor_numberFieldPartialZetaFactor`
- `AutomorphicForm.spehShiftedLFunction`, `AutomorphicForm.spehRightmostPole`,
  `AutomorphicForm.hasSimplePoleWithResidue_spehShiftedLFunction_rightmost`,
  `AutomorphicForm.not_hasSimpleRankinPoleAt_spehShifted_trivialZero`
- `AutomorphicForm.IsGlobalRankinKernel`, `AutomorphicForm.spehRankinSelbergL`,
  `AutomorphicForm.spehPolarAbscissaSet`, `AutomorphicForm.isGreatest_spehPolarAbscissaSet`,
  `AutomorphicForm.isCuspidalSegment_iff_forall_re_gt_one_differentiableAt`,
  `AutomorphicForm.isResidualSegment_iff_exists_pole_re_gt_one`,
  `AutomorphicForm.spehSegment_eq_of_same_polarLocus`,
  `AutomorphicForm.gl4SpehSelfRankinLQ`, `AutomorphicForm.gl6SpehSelfRankinLQ`

-/

@[expose] public section

open Filter Finset IsDedekindDomain NumberField Topology
open scoped AutomorphicForm AutomorphicForm.CuspAutomorphicRep AutomorphicForm.SpehSegment
open scoped NumberField

namespace AutomorphicForm

/-! ### 1. Simple-Pole Residue Calculus and Translation-Product Permanence -/

section SimplePoleCalculus

/-- Simple pole at $s_0 \in \mathbb{C}$ with nonzero residue $c \in \mathbb{C}$. -/
def HasSimplePoleWithResidue (f : ℂ → ℂ) (s₀ c : ℂ) : Prop :=
  c ≠ 0 ∧ (∀ᶠ s in 𝓝[≠] s₀, DifferentiableAt ℂ f s) ∧
    Tendsto (fun s ↦ (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 c)
/-- Equivalence for `HasSimplePoleWithResidue`. -/
@[scoped simp] theorem hasSimplePoleWithResidue_iff (f : ℂ → ℂ) (s₀ c : ℂ) :
    HasSimplePoleWithResidue f s₀ c ↔
      c ≠ 0 ∧ (∀ᶠ s in 𝓝[≠] s₀, DifferentiableAt ℂ f s) ∧
        Tendsto (fun s ↦ (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 c) := Iff.rfl
/-- Simple pole predicate at $s_0 \in \mathbb{C}$. -/
def HasSimpleRankinPoleAt (f : ℂ → ℂ) (s₀ : ℂ) : Prop :=
  ∃ c : ℂ, HasSimplePoleWithResidue f s₀ c
/-- Equivalence for `HasSimpleRankinPoleAt`. -/
@[scoped simp] theorem hasSimpleRankinPoleAt_iff (f : ℂ → ℂ) (s₀ : ℂ) :
    HasSimpleRankinPoleAt f s₀ ↔ ∃ c : ℂ, HasSimplePoleWithResidue f s₀ c := Iff.rfl
/-- Closed unit simple-pole function $s \mapsto (s - 1)^{-1}$. -/
noncomputable def unitPoleAtOne (s : ℂ) : ℂ := (s - 1)⁻¹
/-- Shifted simple-pole function $2(s - 3/2)^{-1} + e^s$. -/
noncomputable def shiftedDoubleResPole (s : ℂ) : ℂ := 2 * (s - 3 / 2)⁻¹ + Complex.exp s
/-- Closed double-pole function $((s - 1)^2)^{-1}$. -/
noncomputable def doubleOrderPoleAtOne (s : ℂ) : ℂ := ((s - 1) ^ 2)⁻¹
/-- Meromorphy at $s_0$ from `HasSimplePoleWithResidue`. -/
theorem HasSimplePoleWithResidue.meromorphicAt {f : ℂ → ℂ} {s₀ c : ℂ}
    (h : HasSimplePoleWithResidue f s₀ c) : MeromorphicAt f s₀ :=
  TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul h.2.1 h.2.2
/-- Contour residue identification $\mathrm{Res}_{s_0} f = c$. -/
theorem HasSimplePoleWithResidue.residue_eq {f : ℂ → ℂ} {s₀ c : ℂ}
    (h : HasSimplePoleWithResidue f s₀ c) : TauCeti.Contour.residue f s₀ = c :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul h.meromorphicAt h.2.2
/-- Nonzero contour residue at a simple pole. -/
theorem HasSimplePoleWithResidue.residue_ne_zero {f : ℂ → ℂ} {s₀ c : ℂ}
    (h : HasSimplePoleWithResidue f s₀ c) : TauCeti.Contour.residue f s₀ ≠ 0 :=
  h.residue_eq ▸ h.1
/-- Discontinuity at a simple pole. -/
theorem HasSimplePoleWithResidue.not_continuousAt {f : ℂ → ℂ} {s₀ c : ℂ}
    (h : HasSimplePoleWithResidue f s₀ c) : ¬ ContinuousAt f s₀ := fun hcont ↦ by
  have hsub0 : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝[≠] s₀) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝 s₀) (𝓝 (s₀ - s₀)) :=
      (continuous_sub_right s₀).tendsto s₀
    rw [sub_self] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hmul0 : Tendsto (fun s : ℂ ↦ (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 (0 * f s₀)) :=
    hsub0.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at hmul0
  exact h.1 (tendsto_nhds_unique h.2.2 hmul0)
/-- Non-differentiability at `HasSimplePoleWithResidue`. -/
theorem HasSimplePoleWithResidue.not_differentiableAt {f : ℂ → ℂ} {s₀ c : ℂ}
    (h : HasSimplePoleWithResidue f s₀ c) : ¬ DifferentiableAt ℂ f s₀ :=
  fun hd ↦ h.not_continuousAt hd.continuousAt
/-- Non-differentiability at `HasSimpleRankinPoleAt`. -/
theorem HasSimpleRankinPoleAt.not_differentiableAt {f : ℂ → ℂ} {s₀ : ℂ}
    (h : HasSimpleRankinPoleAt f s₀) : ¬ DifferentiableAt ℂ f s₀ := fun hd ↦ by
  rcases h with ⟨_, hc⟩
  exact hc.not_differentiableAt hd
/-- Complex differentiability at $s_0$ precludes `HasSimpleRankinPoleAt`. -/
theorem not_hasSimpleRankinPoleAt_of_differentiableAt {f : ℂ → ℂ} {s₀ : ℂ}
    (hd : DifferentiableAt ℂ f s₀) : ¬ HasSimpleRankinPoleAt f s₀ :=
  fun hp ↦ hp.not_differentiableAt hd
/-- Translation invariance: $s \mapsto f(s - \delta)$ has a simple pole at $s_0 + \delta$ with
residue $c$. -/
theorem hasSimplePoleWithResidue_sub_const {f : ℂ → ℂ} {s₀ c : ℂ}
    (hf : HasSimplePoleWithResidue f s₀ c) (δ : ℂ) :
    HasSimplePoleWithResidue (fun s ↦ f (s - δ)) (s₀ + δ) c := by
  have htend : Tendsto (fun s : ℂ ↦ s - δ) (𝓝[≠] (s₀ + δ)) (𝓝[≠] s₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun s : ℂ ↦ s - δ) (𝓝 (s₀ + δ)) (𝓝 (s₀ + δ - δ)) :=
        (continuous_sub_right δ).tendsto (s₀ + δ)
      rw [add_sub_cancel_right] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs hEq
      exact hs (eq_add_of_sub_eq hEq)
  refine ⟨hf.1, ?_, ?_⟩
  · filter_upwards [htend.eventually hf.2.1] with s hs
    exact hs.comp s (differentiableAt_id.sub_const δ)
  · refine (hf.2.2.comp htend).congr fun s ↦ ?_
    dsimp
    ring
/-- Holomorphic non-vanishing multiplier permanence for simple poles. -/
theorem HasSimplePoleWithResidue.mul_of_eventually_differentiableAt {f g : ℂ → ℂ} {s₀ c : ℂ}
    (hf : HasSimplePoleWithResidue f s₀ c) (hg : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℂ g s)
    (hg0 : g s₀ ≠ 0) :
    HasSimplePoleWithResidue (fun s ↦ f s * g s) s₀ (c * g s₀) := by
  refine ⟨mul_ne_zero hf.1 hg0, ?_, ?_⟩
  · filter_upwards [hf.2.1, hg.filter_mono nhdsWithin_le_nhds] with s hfs hgs
    exact hfs.mul hgs
  · have hg_lim : Tendsto g (𝓝[≠] s₀) (𝓝 (g s₀)) :=
      hg.self_of_nhds.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine (hf.2.2.mul hg_lim).congr fun s ↦ ?_
    exact mul_assoc (s - s₀) (f s) (g s)
/-- Elementary simple pole of $s \mapsto (s - s_0)^{-1}$ with residue $1$. -/
theorem hasSimplePoleWithResidue_sub_inv (s₀ : ℂ) :
    HasSimplePoleWithResidue (fun s ↦ (s - s₀)⁻¹) s₀ 1 := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (differentiableAt_id.sub_const s₀).inv (sub_ne_zero.mpr hs)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (mul_inv_cancel₀ (sub_ne_zero.mpr hs)).symm
/-- `unitPoleAtOne` has a simple pole at $1$ with residue $1$. -/
theorem hasSimplePoleWithResidue_unitPoleAtOne :
    HasSimplePoleWithResidue unitPoleAtOne 1 1 :=
  hasSimplePoleWithResidue_sub_inv 1
/-- `unitPoleAtOne` has a simple pole at $1$. -/
theorem hasSimpleRankinPoleAt_unitPoleAtOne : HasSimpleRankinPoleAt unitPoleAtOne 1 :=
  ⟨1, hasSimplePoleWithResidue_unitPoleAtOne⟩
/-- `shiftedDoubleResPole` has a simple pole at $3/2$ with residue $2$. -/
theorem hasSimplePoleWithResidue_shiftedDoubleResPole :
    HasSimplePoleWithResidue shiftedDoubleResPole (3 / 2) 2 := by
  refine ⟨two_ne_zero, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((differentiableAt_const (2 : ℂ)).mul
      ((differentiableAt_id.sub_const (3 / 2 : ℂ)).inv (sub_ne_zero.mpr hs))).add
      Complex.differentiableAt_exp
  · have hcont : Continuous fun s : ℂ ↦ (2 : ℂ) + (s - 3 / 2) * Complex.exp s :=
      continuous_const.add ((continuous_sub_right (3 / 2 : ℂ)).mul Complex.continuous_exp)
    have hlim : Tendsto (fun s : ℂ ↦ (2 : ℂ) + (s - 3 / 2) * Complex.exp s)
        (𝓝[≠] (3 / 2 : ℂ)) (𝓝 2) := by
      have h0 := hcont.tendsto (3 / 2 : ℂ)
      have hev : (2 : ℂ) + ((3 / 2 : ℂ) - 3 / 2) * Complex.exp (3 / 2 : ℂ) = 2 := by ring
      rw [hev] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - (3 / 2 : ℂ) ≠ 0 := sub_ne_zero.mpr hs
    dsimp [shiftedDoubleResPole]
    rw [mul_add, ← mul_assoc, mul_comm (s - 3 / 2) 2, mul_assoc, mul_inv_cancel₀ hne, mul_one]
/-- `shiftedDoubleResPole` has a simple pole at $3/2$. -/
theorem hasSimpleRankinPoleAt_shiftedDoubleResPole :
    HasSimpleRankinPoleAt shiftedDoubleResPole (3 / 2) :=
  ⟨2, hasSimplePoleWithResidue_shiftedDoubleResPole⟩
/-- Double pole `doubleOrderPoleAtOne` is not a simple pole at $1$. -/
theorem not_hasSimpleRankinPoleAt_doubleOrderPoleAtOne :
    ¬ HasSimpleRankinPoleAt doubleOrderPoleAtOne 1 := by
  rintro ⟨c, hc⟩
  have hsub0 : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℂ ↦ s - 1) (𝓝 (1 : ℂ)) (𝓝 ((1 : ℂ) - 1)) :=
      (continuous_sub_right (1 : ℂ)).tendsto 1
    rw [sub_self] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun s : ℂ ↦ (s - 1) * ((s - 1) * doubleOrderPoleAtOne s))
      (𝓝[≠] (1 : ℂ)) (𝓝 (0 * c)) := hsub0.mul hc.2.2
  rw [zero_mul] at hmul
  have h1 : Tendsto (fun _ : ℂ ↦ (1 : ℂ)) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - (1 : ℂ) ≠ 0 := sub_ne_zero.mpr hs
    dsimp [doubleOrderPoleAtOne]
    field_simp [hne]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end SimplePoleCalculus

/-! ### 2. Jacquet--Shalika--Shahidi Cuspidal Factors and Finite Euler Products -/

section CuspidalFactors

/-- Off-diagonal cuspidal Rankin--Selberg factor predicate on $\{\mathrm{Re}(w) \ge 1\}$. -/
def IsCuspidalOffDiagFactor (L : ℂ → ℂ) : Prop :=
  ∀ w : ℂ, 1 ≤ w.re → (∀ᶠ z in 𝓝 w, DifferentiableAt ℂ L z) ∧ L w ≠ 0
/-- Equivalence for `IsCuspidalOffDiagFactor`. -/
@[scoped simp] theorem isCuspidalOffDiagFactor_iff (L : ℂ → ℂ) :
    IsCuspidalOffDiagFactor L ↔
      ∀ w : ℂ, 1 ≤ w.re → (∀ᶠ z in 𝓝 w, DifferentiableAt ℂ L z) ∧ L w ≠ 0 := Iff.rfl
/-- Self-Rankin--Selberg cuspidal factor predicate: simple pole at $1$, holomorphic and nonzero on
$\{\mathrm{Re}(w) \ge 1\} \setminus \{1\}$. -/
def IsCuspidalSelfRankinFactor (L : ℂ → ℂ) : Prop :=
  HasSimpleRankinPoleAt L 1 ∧
    ∀ w : ℂ, 1 ≤ w.re → w ≠ 1 → (∀ᶠ z in 𝓝 w, DifferentiableAt ℂ L z) ∧ L w ≠ 0
/-- Equivalence for `IsCuspidalSelfRankinFactor`. -/
@[scoped simp] theorem isCuspidalSelfRankinFactor_iff (L : ℂ → ℂ) :
    IsCuspidalSelfRankinFactor L ↔
      HasSimpleRankinPoleAt L 1 ∧
        ∀ w : ℂ, 1 ≤ w.re → w ≠ 1 → (∀ᶠ z in 𝓝 w, DifferentiableAt ℂ L z) ∧ L w ≠ 0 := Iff.rfl
/-- Local Euler factor $E_q(w) = (1 - q^{-w})^{-1}$. -/
noncomputable def localEulerFactor (q : ℕ) (w : ℂ) : ℂ := (1 - (q : ℂ) ^ (-w))⁻¹
/-- Finite Euler product $E_T(w) = \prod_{q \in T} E_q(w)$. -/
noncomputable def finiteEulerProduct (T : Finset ℕ) (w : ℂ) : ℂ := ∏ q ∈ T, localEulerFactor q w
/-- Polar Euler factor $R (w - 1)^{-1} E_T(w)$. -/
noncomputable def eulerPolarFactor (R : ℂ) (T : Finset ℕ) (w : ℂ) : ℂ :=
  R * (w - 1)⁻¹ * finiteEulerProduct T w
/-- Partial Dedekind-Euler factor over a number field $F$ outside $S$. -/
noncomputable def numberFieldPartialZetaFactor (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (w : ℂ) : ℂ :=
  (w - 1)⁻¹ * ∏ p ∈ S, localEulerFactor (Ideal.absNorm p.asIdeal) w
/-- Closed `{2, 3}` finite Euler off-diagonal factor. -/
noncomputable def dyadicEulerOffDiagFactor : ℂ → ℂ := finiteEulerProduct {2, 3}
/-- Closed critical-line-zero off-diagonal factor $(w - 1/2) e^w$. -/
noncomputable def criticalZeroOffDiagFactor (w : ℂ) : ℂ := (w - 1 / 2) * Complex.exp w
/-- Closed `{2, 3}` polar Euler self-Rankin factor. -/
noncomputable def dyadicEulerSelfFactor : ℂ → ℂ := eulerPolarFactor 1 {2, 3}
/-- Closed trivial-zero self-Rankin factor $(w - 1)^{-1} w e^w$. -/
noncomputable def trivialZeroSelfFactor (w : ℂ) : ℂ := (w - 1)⁻¹ * w * Complex.exp w

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {w : ℂ}
    (hF : ∀ i ∈ s, DifferentiableAt ℂ (F i) w) :
    DifferentiableAt ℂ (fun z ↦ ∏ i ∈ s, F i z) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma eventually_differentiableAt_finset_prod {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    {w : ℂ} (hF : ∀ i ∈ s, ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ (F i) z) :
    ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ (fun z ↦ ∏ i ∈ s, F i z) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ ↦ by simp
  | insert a t ha ih =>
    filter_upwards [hF a (Finset.mem_insert_self a t),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)] with z hza hzt
    simp only [Finset.prod_insert ha]
    exact hza.mul hzt

/-- Exact norm $|q^{-w}| = q^{-\mathrm{Re}(w)} < 1$ for $q \ge 2$ and $\mathrm{Re}(w) > 0$. -/
theorem norm_natCast_cpow_neg_lt_one {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : 0 < w.re) :
    ‖(q : ℂ) ^ (-w)‖ = (q : ℝ) ^ (-w.re) ∧ (q : ℝ) ^ (-w.re) < 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm : ‖(q : ℂ) ^ (-w)‖ = (q : ℝ) ^ (-w.re) := by
    rw [Complex.cpow_def_of_ne_zero hq_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hq_pos.le, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, zero_mul, sub_zero,
      Real.rpow_def_of_pos hq_pos]
  refine ⟨hnorm, ?_⟩
  rw [Real.rpow_def_of_pos hq_pos, Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg (Real.log_pos hq_gt1) (neg_lt_zero.mpr hw)
/-- Holomorphy and non-vanishing of `localEulerFactor q` ($q \ge 2$) on $\{\mathrm{Re}(w) > 0\}$. -/
theorem differentiableAt_and_ne_zero_localEulerFactor {q : ℕ} (hq : 2 ≤ q) {w : ℂ}
    (hw : 0 < w.re) :
    (∀ᶠ z in 𝓝 w, DifferentiableAt ℂ (localEulerFactor q) z) ∧ localEulerFactor q w ≠ 0 := by
  have hsub_ne : ∀ z : ℂ, 0 < z.re → 1 - (q : ℂ) ^ (-z) ≠ 0 := fun z hz h0 ↦ by
    have hEq : (1 : ℂ) = (q : ℂ) ^ (-z) := sub_eq_zero.mp h0
    have hn := (norm_natCast_cpow_neg_lt_one hq hz).1.trans_lt
      (norm_natCast_cpow_neg_lt_one hq hz).2
    rw [← hEq, norm_one] at hn
    exact lt_irrefl (1 : ℝ) hn
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, inv_ne_zero (hsub_ne w hw)⟩
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with z hz
  exact ((differentiableAt_const (1 : ℂ)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl hq_ne))).inv (hsub_ne z hz)
/-- `finiteEulerProduct T` is an off-diagonal cuspidal factor
whenever $\forall q \in T, q \ge 2$. -/
theorem isCuspidalOffDiagFactor_finiteEulerProduct {T : Finset ℕ} (hT : ∀ q ∈ T, 2 ≤ q) :
    IsCuspidalOffDiagFactor (finiteEulerProduct T) := fun w hw ↦ by
  have hw0 : 0 < w.re := by linarith
  refine ⟨eventually_differentiableAt_finset_prod T fun q hq ↦
    (differentiableAt_and_ne_zero_localEulerFactor (hT q hq) hw0).1,
    Finset.prod_ne_zero_iff.mpr fun q hq ↦
      (differentiableAt_and_ne_zero_localEulerFactor (hT q hq) hw0).2⟩
/-- `eulerPolarFactor R T` ($R \ne 0$, $\forall q \in T, q \ge 2$) is a self-Rankin factor. -/
theorem isCuspidalSelfRankinFactor_eulerPolarFactor {R : ℂ} (hR : R ≠ 0) {T : Finset ℕ}
    (hT : ∀ q ∈ T, 2 ≤ q) : IsCuspidalSelfRankinFactor (eulerPolarFactor R T) := by
  have hE := isCuspidalOffDiagFactor_finiteEulerProduct hT
  refine ⟨⟨1 * (R * finiteEulerProduct T 1), ?_⟩, fun w hw hw1 ↦ ⟨?_, ?_⟩⟩
  · have hmul := (hasSimplePoleWithResidue_sub_inv 1).mul_of_eventually_differentiableAt
      (g := fun z ↦ R * finiteEulerProduct T z)
      (by
        filter_upwards [(hE 1 le_rfl).1] with z hz
        exact (differentiableAt_const R).mul hz)
      (mul_ne_zero hR (hE 1 le_rfl).2)
    have hfun : (fun z : ℂ ↦ (z - 1)⁻¹ * (R * finiteEulerProduct T z)) = eulerPolarFactor R T := by
      ext z
      dsimp [eulerPolarFactor]
      ring
    rwa [hfun] at hmul
  · filter_upwards [isOpen_ne.mem_nhds hw1, (hE w hw).1] with z hz1 hzE
    exact ((differentiableAt_const R).mul
      ((differentiableAt_id.sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hz1))).mul hzE
  · exact mul_ne_zero (mul_ne_zero hR (inv_ne_zero (sub_ne_zero.mpr hw1))) (hE w hw).2
/-- Height-one primes $\mathfrak{p}$ of $\mathcal{O}_F$ satisfy $\mathrm{N}\mathfrak{p} \ge 2$. -/
theorem two_le_absNorm_spehPrimeIdeal {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (𝓞 F)) : 2 ≤ Ideal.absNorm p.asIdeal := by
  have h0 : Ideal.absNorm p.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot
  have h1 : Ideal.absNorm p.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp p.isPrime.ne_top
  omega
/-- `numberFieldPartialZetaFactor F S` is a cuspidal self-Rankin factor over $F$. -/
theorem isCuspidalSelfRankinFactor_numberFieldPartialZetaFactor (F : Type*) [Field F]
    [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsCuspidalSelfRankinFactor (numberFieldPartialZetaFactor F S) := by
  have hprod : IsCuspidalOffDiagFactor
      (fun w ↦ ∏ p ∈ S, localEulerFactor (Ideal.absNorm p.asIdeal) w) := fun w hw ↦ by
    have hw0 : 0 < w.re := by linarith
    exact ⟨eventually_differentiableAt_finset_prod S fun p _ ↦
      (differentiableAt_and_ne_zero_localEulerFactor (two_le_absNorm_spehPrimeIdeal p) hw0).1,
      Finset.prod_ne_zero_iff.mpr fun p _ ↦
        (differentiableAt_and_ne_zero_localEulerFactor (two_le_absNorm_spehPrimeIdeal p) hw0).2⟩
  refine ⟨⟨1 * ∏ p ∈ S, localEulerFactor (Ideal.absNorm p.asIdeal) 1,
    (hasSimplePoleWithResidue_sub_inv 1).mul_of_eventually_differentiableAt
      (hprod 1 le_rfl).1 (hprod 1 le_rfl).2⟩, fun w hw hw1 ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [isOpen_ne.mem_nhds hw1, (hprod w hw).1] with z hz1 hzp
    exact ((differentiableAt_id.sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hz1)).mul hzp
  · exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hw1)) (hprod w hw).2
/-- `dyadicEulerOffDiagFactor` is an off-diagonal cuspidal factor. -/
theorem isCuspidalOffDiagFactor_dyadicEulerOffDiagFactor :
    IsCuspidalOffDiagFactor dyadicEulerOffDiagFactor :=
  isCuspidalOffDiagFactor_finiteEulerProduct (by decide)
/-- `criticalZeroOffDiagFactor` is an off-diagonal cuspidal factor. -/
theorem isCuspidalOffDiagFactor_criticalZeroOffDiagFactor :
    IsCuspidalOffDiagFactor criticalZeroOffDiagFactor := fun w hw ↦ by
  refine ⟨Eventually.of_forall fun z ↦
    (differentiableAt_id.sub_const (1 / 2 : ℂ)).mul Complex.differentiableAt_exp,
    mul_ne_zero (sub_ne_zero.mpr fun hEq ↦ ?_) (Complex.exp_ne_zero w)⟩
  have hre := congrArg Complex.re hEq
  norm_num at hre
  linarith
/-- `unitPoleAtOne` is not an off-diagonal cuspidal factor. -/
theorem not_isCuspidalOffDiagFactor_unitPoleAtOne : ¬ IsCuspidalOffDiagFactor unitPoleAtOne :=
  fun h ↦ hasSimpleRankinPoleAt_unitPoleAtOne.not_differentiableAt
    (h 1 (by norm_num)).1.self_of_nhds
/-- `dyadicEulerSelfFactor` is a cuspidal self-Rankin factor. -/
theorem isCuspidalSelfRankinFactor_dyadicEulerSelfFactor :
    IsCuspidalSelfRankinFactor dyadicEulerSelfFactor :=
  isCuspidalSelfRankinFactor_eulerPolarFactor one_ne_zero (by decide)
/-- `trivialZeroSelfFactor` is a cuspidal self-Rankin factor. -/
theorem isCuspidalSelfRankinFactor_trivialZeroSelfFactor :
    IsCuspidalSelfRankinFactor trivialZeroSelfFactor := by
  refine ⟨⟨1 * ((1 : ℂ) * Complex.exp 1), ?_⟩, fun w hw hw1 ↦ ⟨?_, ?_⟩⟩
  · have hmul := (hasSimplePoleWithResidue_sub_inv 1).mul_of_eventually_differentiableAt
      (g := fun z : ℂ ↦ z * Complex.exp z)
      (Eventually.of_forall fun z ↦ differentiableAt_id.mul Complex.differentiableAt_exp)
      (mul_ne_zero one_ne_zero (Complex.exp_ne_zero 1))
    have hfun : (fun z : ℂ ↦ (z - 1)⁻¹ * (z * Complex.exp z)) = trivialZeroSelfFactor := by
      ext z
      dsimp [trivialZeroSelfFactor]
      ring
    rwa [hfun] at hmul
  · filter_upwards [isOpen_ne.mem_nhds hw1] with z hz1
    exact (((differentiableAt_id.sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hz1)).mul
      differentiableAt_id).mul Complex.differentiableAt_exp
  · have hw0 : w ≠ 0 := fun h0 ↦ by
      rw [h0] at hw
      norm_num at hw
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hw1)) hw0) (Complex.exp_ne_zero w)
/-- Constant $1$ is not a cuspidal self-Rankin factor. -/
theorem not_isCuspidalSelfRankinFactor_const_one :
    ¬ IsCuspidalSelfRankinFactor 1 :=
  fun h ↦ not_hasSimpleRankinPoleAt_of_differentiableAt (differentiableAt_const (1 : ℂ)) h.1
/-- `doubleOrderPoleAtOne` is not a cuspidal self-Rankin factor. -/
theorem not_isCuspidalSelfRankinFactor_doubleOrderPoleAtOne :
    ¬ IsCuspidalSelfRankinFactor doubleOrderPoleAtOne :=
  fun h ↦ not_hasSimpleRankinPoleAt_doubleOrderPoleAtOne h.1

end CuspidalFactors

/-! ### 3. Speh Shift-Product Factorization, Rightmost Simple Pole, and Interior Cancellation -/

section SpehShiftedProduct

/-- Speh shifted partial $L$-function
$\mathcal{L}_d(L, s) = \prod_{j = 0}^{d - 1} L(s - \nu_j(d))$. -/
noncomputable def spehShiftedLFunction (d : ℕ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  ∏ j : Fin d, L (s - (spehExponent d j : ℂ))
/-- Formula for `spehShiftedLFunction`. -/
theorem spehShiftedLFunction_def (d : ℕ) (L : ℂ → ℂ) (s : ℂ) :
    spehShiftedLFunction d L s = ∏ j : Fin d, L (s - (spehExponent d j : ℂ)) := rfl
/-- Rightmost pole abscissa $s_{\max}(d) = 1 + (d - 1)/2$. -/
noncomputable def spehRightmostPole (d : ℕ) : ℝ := 1 + ((d : ℝ) - 1) / 2
/-- Formula for `spehRightmostPole`. -/
@[scoped simp] theorem spehRightmostPole_def (d : ℕ) :
    spehRightmostPole d = 1 + ((d : ℝ) - 1) / 2 := rfl
/-- At $d = 1$, $\mathcal{L}_1(L, s) = L(s)$. -/
@[scoped simp] theorem spehShiftedLFunction_one (L : ℂ → ℂ) (s : ℂ) :
    spehShiftedLFunction 1 L s = L s := by
  rw [spehShiftedLFunction_def, Fin.prod_univ_one, spehExponent_one, Complex.ofReal_zero, sub_zero]
/-- Reversal symmetry $\mathcal{L}_d(L, s) = \prod_{j = 0}^{d - 1} L(s + \nu_j(d))$. -/
theorem spehShiftedLFunction_eq_prod_add_spehExponent (d : ℕ) (L : ℂ → ℂ) (s : ℂ) :
    spehShiftedLFunction d L s = ∏ j : Fin d, L (s + (spehExponent d j : ℂ)) := by
  rw [spehShiftedLFunction_def, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hrev : spehExponent d (Fin.revPerm j) = -spehExponent d j := spehExponent_rev j
  rw [hrev, Complex.ofReal_neg, sub_neg_eq_add]
/-- At $d = 1$, $s_{\max}(1) = 1$. -/
@[scoped simp] theorem spehRightmostPole_one : spehRightmostPole 1 = 1 := by
  rw [spehRightmostPole_def]
  norm_num
/-- Strict shift $1 < s_{\max}(d) \iff 2 \le d$. -/
theorem one_lt_spehRightmostPole_iff (d : ℕ) :
    1 < spehRightmostPole d ↔ 2 ≤ d := by
  rw [spehRightmostPole_def]
  refine ⟨fun h ↦ ?_, fun hd2 ↦ ?_⟩
  · have hd1 : (1 : ℝ) < (d : ℝ) := by linarith
    exact_mod_cast hd1
  · linarith [Nat.ofNat_le_cast (α := ℝ).mpr hd2]
/-- Identity $2 s_{\max}(d) - 1 = d$. -/
theorem two_mul_spehRightmostPole_sub_one (d : ℕ) :
    2 * spehRightmostPole d - 1 = (d : ℝ) := by
  rw [spehRightmostPole_def]
  ring
/-- Injectivity of `spehRightmostPole` on $\mathbb{N}$. -/
theorem spehRightmostPole_injective : Function.Injective spehRightmostPole := fun d₁ d₂ h ↦ by
  have hcast : (d₁ : ℝ) = (d₂ : ℝ) := by
    rw [← two_mul_spehRightmostPole_sub_one d₁, ← two_mul_spehRightmostPole_sub_one d₂, h]
  exact Nat.cast_injective hcast
/-- Regularity and non-vanishing of `spehShiftedLFunction d L` on
$\{\mathrm{Re}(s) \ge s_{\max}(d)\} \setminus \{s_{\max}(d)\}$. -/
theorem differentiableAt_and_ne_zero_spehShiftedLFunction_of_re_ge_of_ne {d : ℕ} {L : ℂ → ℂ}
    (hL : IsCuspidalSelfRankinFactor L) {s : ℂ} (hre : spehRightmostPole d ≤ s.re)
    (hne : s ≠ (spehRightmostPole d : ℂ)) :
    DifferentiableAt ℂ (spehShiftedLFunction d L) s ∧ spehShiftedLFunction d L s ≠ 0 := by
  have hfac : ∀ j : Fin d,
      DifferentiableAt ℂ (fun z ↦ L (z - (spehExponent d j : ℂ))) s ∧
        L (s - (spehExponent d j : ℂ)) ≠ 0 := fun j ↦ by
    have hj_re : 1 ≤ (s - (spehExponent d j : ℂ)).re := by
      rw [Complex.sub_re, Complex.ofReal_re, spehExponent_def]
      rw [spehRightmostPole_def] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j.1]
    have hj_ne1 : s - (spehExponent d j : ℂ) ≠ 1 := fun hw1 ↦ by
      have hw_re := congrArg Complex.re hw1
      rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re, spehExponent_def] at hw_re
      rw [spehRightmostPole_def] at hre
      have hj0_le : (j.1 : ℝ) ≤ 0 := by linarith
      have hj0 : j.1 = 0 := by exact_mod_cast le_antisymm hj0_le (Nat.cast_nonneg j.1)
      have hexp : (spehExponent d j : ℂ) = (((d : ℝ) - 1) / 2 : ℝ) := by
        rw [spehExponent_def, hj0]
        simp
      have hs_eq : s = (spehRightmostPole d : ℂ) := by
        rw [eq_add_of_sub_eq hw1, hexp, spehRightmostPole_def]
        push_cast
        ring
      exact hne hs_eq
    have hj_reg := hL.2 (s - (spehExponent d j : ℂ)) hj_re hj_ne1
    exact ⟨hj_reg.1.self_of_nhds.comp s (differentiableAt_id.sub_const _), hj_reg.2⟩
  rw [spehShiftedLFunction_def]
  exact ⟨differentiableAt_finset_prod Finset.univ fun j _ ↦ (hfac j).1,
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hfac j).2⟩
/-- Holomorphy and non-vanishing on the open half-plane $\{\mathrm{Re}(s) > s_{\max}(d)\}$. -/
theorem differentiableAt_and_ne_zero_spehShiftedLFunction_of_gt {d : ℕ} {L : ℂ → ℂ}
    (hL : IsCuspidalSelfRankinFactor L) {s : ℂ} (hgt : spehRightmostPole d < s.re) :
    DifferentiableAt ℂ (spehShiftedLFunction d L) s ∧ spehShiftedLFunction d L s ≠ 0 :=
  differentiableAt_and_ne_zero_spehShiftedLFunction_of_re_ge_of_ne hL hgt.le fun hEq ↦ by
    rw [hEq, Complex.ofReal_re] at hgt
    exact lt_irrefl _ hgt
/-- Exact rightmost simple pole and residue formula for `spehShiftedLFunction d L`
at $s_{\max}(d)$. -/
theorem hasSimplePoleWithResidue_spehShiftedLFunction_rightmost {d : ℕ} (hd : 0 < d) {L : ℂ → ℂ}
    {R : ℂ} (hpole : HasSimplePoleWithResidue L 1 R)
    (hreg : ∀ w : ℂ, 1 ≤ w.re → w ≠ 1 → (∀ᶠ z in 𝓝 w, DifferentiableAt ℂ L z) ∧ L w ≠ 0) :
    HasSimplePoleWithResidue (spehShiftedLFunction d L) (spehRightmostPole d : ℂ)
      (R * ∏ j ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), L (1 + (j.1 : ℂ))) := by
  let j₀ : Fin d := ⟨0, hd⟩
  let s₀ : ℂ := (spehRightmostPole d : ℂ)
  let δ : ℂ := (((d : ℝ) - 1) / 2 : ℝ)
  have hs₀ : 1 + δ = s₀ := by
    dsimp [s₀, δ, spehRightmostPole]
    push_cast
    ring
  have hf_pole : HasSimplePoleWithResidue (fun z ↦ L (z - δ)) s₀ R :=
    hs₀ ▸ hasSimplePoleWithResidue_sub_const hpole δ
  have htail_shift : ∀ j : Fin d, s₀ - (spehExponent d j : ℂ) = 1 + (j.1 : ℂ) := fun j ↦ by
    change ((spehRightmostPole d : ℝ) : ℂ) - (spehExponent d j : ℂ) = 1 + (j.1 : ℂ)
    rw [spehRightmostPole_def, spehExponent_def]
    push_cast
    ring
  have htail_reg : ∀ j ∈ Finset.univ.erase j₀,
      (∀ᶠ z in 𝓝 s₀, DifferentiableAt ℂ (fun z ↦ L (z - (spehExponent d j : ℂ))) z) ∧
        L (s₀ - (spehExponent d j : ℂ)) ≠ 0 := fun j hj ↦ by
    have hj_pos : 1 ≤ j.1 :=
      Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    have hw_re : 1 ≤ (s₀ - (spehExponent d j : ℂ)).re := by
      rw [htail_shift j, Complex.add_re, Complex.one_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) j.1]
    have hw_ne1 : s₀ - (spehExponent d j : ℂ) ≠ 1 := by
      rw [htail_shift j]
      intro hEq
      have hre := congrArg Complex.re hEq
      rw [Complex.add_re, Complex.one_re, Complex.natCast_re] at hre
      have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := Nat.one_le_cast.mpr hj_pos
      linarith
    have hrg := hreg (s₀ - (spehExponent d j : ℂ)) hw_re hw_ne1
    refine ⟨?_, hrg.2⟩
    filter_upwards [((continuous_sub_right (spehExponent d j : ℂ)).tendsto s₀).eventually hrg.1]
      with z hz
    exact hz.comp z (differentiableAt_id.sub_const _)
  have hg_diff : ∀ᶠ z in 𝓝 s₀, DifferentiableAt ℂ
      (fun z ↦ ∏ j ∈ Finset.univ.erase j₀, L (z - (spehExponent d j : ℂ))) z :=
    eventually_differentiableAt_finset_prod (Finset.univ.erase j₀) fun j hj ↦ (htail_reg j hj).1
  have hg_ne : (∏ j ∈ Finset.univ.erase j₀, L (s₀ - (spehExponent d j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ (htail_reg j hj).2
  have hmul := hf_pole.mul_of_eventually_differentiableAt hg_diff hg_ne
  have hfun : (fun z ↦ L (z - δ) * ∏ j ∈ Finset.univ.erase j₀, L (z - (spehExponent d j : ℂ))) =
      spehShiftedLFunction d L := by
    ext z
    rw [spehShiftedLFunction_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj0_exp : (spehExponent d j₀ : ℂ) = δ := by simp [j₀, δ]
    rw [hj0_exp]
  have hval : (∏ j ∈ Finset.univ.erase j₀, L (s₀ - (spehExponent d j : ℂ))) =
      ∏ j ∈ Finset.univ.erase j₀, L (1 + (j.1 : ℂ)) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [htail_shift j]
  rwa [hfun, hval] at hmul
/-- `spehShiftedLFunction d L` ($d \ge 1$) has a simple pole at $s_{\max}(d)$. -/
theorem hasSimpleRankinPoleAt_spehShiftedLFunction_rightmost {d : ℕ} (hd : 0 < d) {L : ℂ → ℂ}
    (hL : IsCuspidalSelfRankinFactor L) :
    HasSimpleRankinPoleAt (spehShiftedLFunction d L) (spehRightmostPole d : ℂ) := by
  rcases hL.1 with ⟨R, hR⟩
  exact ⟨_, hasSimplePoleWithResidue_spehShiftedLFunction_rightmost hd hR hL.2⟩
/-- Off-diagonal holomorphy and non-vanishing of `spehShiftedLFunction d L` on
$\{\mathrm{Re}(s) \ge s_{\max}(d)\}$. -/
theorem differentiableAt_and_ne_zero_spehShiftedLFunction_offDiag {d : ℕ} {L : ℂ → ℂ}
    (hL : IsCuspidalOffDiagFactor L) {s : ℂ} (hre : spehRightmostPole d ≤ s.re) :
    DifferentiableAt ℂ (spehShiftedLFunction d L) s ∧ spehShiftedLFunction d L s ≠ 0 := by
  have hfac : ∀ j : Fin d,
      DifferentiableAt ℂ (fun z ↦ L (z - (spehExponent d j : ℂ))) s ∧
        L (s - (spehExponent d j : ℂ)) ≠ 0 := fun j ↦ by
    have hj_re : 1 ≤ (s - (spehExponent d j : ℂ)).re := by
      rw [Complex.sub_re, Complex.ofReal_re, spehExponent_def]
      rw [spehRightmostPole_def] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j.1]
    have hj_reg := hL (s - (spehExponent d j : ℂ)) hj_re
    exact ⟨hj_reg.1.self_of_nhds.comp s (differentiableAt_id.sub_const _), hj_reg.2⟩
  rw [spehShiftedLFunction_def]
  exact ⟨differentiableAt_finset_prod Finset.univ fun j _ ↦ (hfac j).1,
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hfac j).2⟩
/-- Entireness preservation of `spehShiftedLFunction d L` for entire $L$. -/
theorem differentiable_spehShiftedLFunction_of_differentiable (d : ℕ) {L : ℂ → ℂ}
    (hL : Differentiable ℂ L) : Differentiable ℂ (spehShiftedLFunction d L) := fun s ↦ by
  unfold spehShiftedLFunction
  exact differentiableAt_finset_prod Finset.univ fun j _ ↦
    (hL (s - (spehExponent d j : ℂ))).comp s (differentiableAt_id.sub_const _)
/-- Interior zero-pole cancellation: at $d = 2$, `trivialZeroSelfFactor` cancels the
interior candidate pole at $s = 1/2$. -/
theorem not_hasSimpleRankinPoleAt_spehShifted_trivialZero :
    ¬ HasSimpleRankinPoleAt (spehShiftedLFunction 2 trivialZeroSelfFactor) (1 / 2 : ℂ) := by
  rintro ⟨c, hc⟩
  let g : ℂ → ℂ := fun s ↦
    (s - 3 / 2)⁻¹ * (s - 1 / 2) * Complex.exp (s - 1 / 2) * (s + 1 / 2) * Complex.exp (s + 1 / 2)
  have hg_diff : DifferentiableAt ℂ g (1 / 2 : ℂ) := by
    have hne : (1 / 2 : ℂ) - 3 / 2 ≠ 0 := by norm_num
    exact (((((differentiableAt_id.sub_const (3 / 2 : ℂ)).inv hne).mul
      (differentiableAt_id.sub_const (1 / 2 : ℂ))).mul
      (Complex.differentiableAt_exp.comp _ (differentiableAt_id.sub_const (1 / 2 : ℂ)))).mul
      (differentiableAt_id.add_const (1 / 2 : ℂ))).mul
      (Complex.differentiableAt_exp.comp _ (differentiableAt_id.add_const (1 / 2 : ℂ)))
  have hg0 : g (1 / 2 : ℂ) = 0 := by
    dsimp [g]
    ring
  have hlim0 : Tendsto (fun s ↦ (s - 1 / 2) * spehShiftedLFunction 2 trivialZeroSelfFactor s)
      (𝓝[≠] (1 / 2 : ℂ)) (𝓝 0) := by
    have htg : Tendsto g (𝓝[≠] (1 / 2 : ℂ)) (𝓝 0) :=
      hg0 ▸ hg_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine htg.congr' ?_
    have hne32 : ∀ᶠ s : ℂ in 𝓝[≠] (1 / 2 : ℂ), s ≠ (3 / 2 : ℂ) :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (1 / 2 : ℂ) ≠ 3 / 2))
    filter_upwards [self_mem_nhdsWithin, hne32] with s hs12 hs32
    rw [spehShiftedLFunction_def, Fin.prod_univ_two]
    have he0 : (spehExponent 2 0 : ℂ) = 1 / 2 := by
      rw [spehExponent_def]
      norm_num
    have he1 : (spehExponent 2 1 : ℂ) = -(1 / 2 : ℂ) := by
      rw [spehExponent_def]
      norm_num
    rw [he0, he1, sub_neg_eq_add]
    have h1 : s - (1 / 2 : ℂ) ≠ 0 := sub_ne_zero.mpr hs12
    have h2 : s - (3 / 2 : ℂ) ≠ 0 := sub_ne_zero.mpr hs32
    have h3 : s - (1 / 2 : ℂ) - 1 = s - 3 / 2 := by ring
    have h4 : s + (1 / 2 : ℂ) - 1 = s - 1 / 2 := by ring
    dsimp [g, trivialZeroSelfFactor]
    rw [h3, h4]
    field_simp [h1, h2]
  exact hc.1 (tendsto_nhds_unique hc.2.2 hlim0)

end SpehShiftedProduct

/-! ### 4. All-Rank Cuspidal vs. Residual Pole Separation Theorem -/

section GlobalPoleSeparation

/-- Global cuspidal Rankin--Selberg kernel predicate over a number field $F$. -/
def IsGlobalRankinKernel {F : Type*} [Field F] [NumberField F]
    (K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ) : Prop :=
  (∀ (r : ℕ) (σ : CuspAutomorphicRep F r), IsNormalizedCuspRep σ →
    IsCuspidalSelfRankinFactor (K r r σ σ) ∧
      ∀ w : ℂ, w ≠ 1 → DifferentiableAt ℂ (K r r σ σ) w) ∧
  ∀ (r₁ r₂ : ℕ) (σ : CuspAutomorphicRep F r₁) (τ : CuspAutomorphicRep F r₂),
    IsNormalizedCuspRep σ → IsNormalizedCuspRep τ →
    (⟨r₁, σ⟩ : Σ r, CuspAutomorphicRep F r) ≠ ⟨r₂, τ⟩ →
    IsCuspidalOffDiagFactor (K r₁ r₂ σ τ) ∧ Differentiable ℂ (K r₁ r₂ σ τ)
/-- Equivalence for `IsGlobalRankinKernel`. -/
@[scoped simp] theorem isGlobalRankinKernel_iff {F : Type*} [Field F] [NumberField F]
    (K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ) :
    IsGlobalRankinKernel K ↔
      (∀ (r : ℕ) (σ : CuspAutomorphicRep F r), IsNormalizedCuspRep σ →
        IsCuspidalSelfRankinFactor (K r r σ σ) ∧
          ∀ w : ℂ, w ≠ 1 → DifferentiableAt ℂ (K r r σ σ) w) ∧
      ∀ (r₁ r₂ : ℕ) (σ : CuspAutomorphicRep F r₁) (τ : CuspAutomorphicRep F r₂),
        IsNormalizedCuspRep σ → IsNormalizedCuspRep τ →
        (⟨r₁, σ⟩ : Σ r, CuspAutomorphicRep F r) ≠ ⟨r₂, τ⟩ →
        IsCuspidalOffDiagFactor (K r₁ r₂ σ τ) ∧ Differentiable ℂ (K r₁ r₂ σ τ) := Iff.rfl
/-- Partial Rankin--Selberg $L$-function $L^S_K(s, \Delta \times \tau^\vee)$. -/
noncomputable def spehRankinSelbergL {F : Type*} [Field F] [NumberField F]
    (K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ)
    (Δ : SpehSegment F) {r' : ℕ} (τ : CuspAutomorphicRep F r') (s : ℂ) : ℂ :=
  spehShiftedLFunction Δ.segLength (K Δ.cuspRank r' Δ.cuspRep τ) s
/-- Formula for `spehRankinSelbergL`. -/
theorem spehRankinSelbergL_def {F : Type*} [Field F] [NumberField F]
    (K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ)
    (Δ : SpehSegment F) {r' : ℕ} (τ : CuspAutomorphicRep F r') (s : ℂ) :
    spehRankinSelbergL K Δ τ s =
      spehShiftedLFunction Δ.segLength (K Δ.cuspRank r' Δ.cuspRep τ) s := rfl
/-- Polar abscissa set $\mathcal{P}_K(\Delta) \subseteq \mathbb{R}$ across normalized
cuspidal tests. -/
def spehPolarAbscissaSet {F : Type*} [Field F] [NumberField F]
    (K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ)
    (Δ : SpehSegment F) : Set ℝ :=
  {x : ℝ | ∃ (r' : ℕ) (τ : CuspAutomorphicRep F r') (s : ℂ),
    IsNormalizedCuspRep τ ∧ ¬ DifferentiableAt ℂ (spehRankinSelbergL K Δ τ) s ∧ s.re = x}
/-- Membership iff for `spehPolarAbscissaSet`. -/
@[scoped simp] theorem mem_spehPolarAbscissaSet_iff {F : Type*} [Field F] [NumberField F]
    (K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ)
    (Δ : SpehSegment F) (x : ℝ) :
    x ∈ spehPolarAbscissaSet K Δ ↔
      ∃ (r' : ℕ) (τ : CuspAutomorphicRep F r') (s : ℂ),
        IsNormalizedCuspRep τ ∧ ¬ DifferentiableAt ℂ (spehRankinSelbergL K Δ τ) s ∧ s.re = x :=
  Iff.rfl
/-- Conductor-weighted global Rankin--Selberg kernel $K^{\mathrm{cond}}_F$. -/
noncomputable def conductorExpRankinKernel (F : Type*) [Field F] [NumberField F] (r₁ r₂ : ℕ)
    (σ : CuspAutomorphicRep F r₁) (τ : CuspAutomorphicRep F r₂) (w : ℂ) : ℂ := by
  classical
  exact if (⟨r₁, σ⟩ : Σ r, CuspAutomorphicRep F r) = ⟨r₂, τ⟩ then
    (σ.analyticConductor : ℂ) * (w - 1)⁻¹ * Complex.exp w
  else
    Complex.exp (((r₁ + r₂ : ℕ) : ℂ) * (w - 1))
/-- Critical-line global Rankin--Selberg kernel $K^{\mathrm{crit}}_F$. -/
noncomputable def criticalLineRankinKernel (F : Type*) [Field F] [NumberField F] (r₁ r₂ : ℕ)
    (σ : CuspAutomorphicRep F r₁) (τ : CuspAutomorphicRep F r₂) (w : ℂ) : ℂ := by
  classical
  exact if (⟨r₁, σ⟩ : Σ r, CuspAutomorphicRep F r) = ⟨r₂, τ⟩ then
    trivialZeroSelfFactor w
  else
    criticalZeroOffDiagFactor w
/-- Closed specialization of `conductorExpRankinKernel` over $\mathbb{Q}$. -/
noncomputable def conductorExpRankinKernelQ :
    ∀ r₁ r₂ : ℕ, CuspAutomorphicRep ℚ r₁ → CuspAutomorphicRep ℚ r₂ → ℂ → ℂ :=
  conductorExpRankinKernel ℚ
/-- Closed specialization of `criticalLineRankinKernel` over $\mathbb{Q}$. -/
noncomputable def criticalLineRankinKernelQ :
    ∀ r₁ r₂ : ℕ, CuspAutomorphicRep ℚ r₁ → CuspAutomorphicRep ℚ r₂ → ℂ → ℂ :=
  criticalLineRankinKernel ℚ
/-- `conductorExpRankinKernel F` satisfies `IsGlobalRankinKernel` over every number field $F$. -/
theorem isGlobalRankinKernel_conductorExpRankinKernel (F : Type*) [Field F] [NumberField F] :
    IsGlobalRankinKernel (conductorExpRankinKernel F) := by
  refine ⟨fun r σ hσ ↦ ?_, fun r₁ r₂ σ τ _ _ hne ↦ ?_⟩
  · have hdiag : conductorExpRankinKernel F r r σ σ =
        fun w ↦ (σ.analyticConductor : ℂ) * (w - 1)⁻¹ * Complex.exp w := by
      ext w
      simp [conductorExpRankinKernel]
    rw [hdiag]
    have hc_ne : (σ.analyticConductor : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (σ.analyticConductor_pos hσ.2.1).ne'
    have hdiff_ne1 : ∀ z : ℂ, z ≠ 1 →
        DifferentiableAt ℂ (fun w ↦ (σ.analyticConductor : ℂ) * (w - 1)⁻¹ * Complex.exp w) z :=
      fun z hz ↦ (((differentiableAt_const (σ.analyticConductor : ℂ)).mul
        ((differentiableAt_id.sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hz))).mul
        Complex.differentiableAt_exp)
    refine ⟨⟨⟨1 * ((σ.analyticConductor : ℂ) * Complex.exp 1), ?_⟩, fun w _ hw1 ↦ ⟨?_, ?_⟩⟩,
      hdiff_ne1⟩
    · have hmul := (hasSimplePoleWithResidue_sub_inv 1).mul_of_eventually_differentiableAt
        (g := fun z ↦ (σ.analyticConductor : ℂ) * Complex.exp z)
        (Eventually.of_forall fun z ↦ (differentiableAt_const _).mul Complex.differentiableAt_exp)
        (mul_ne_zero hc_ne (Complex.exp_ne_zero 1))
      have hfun : (fun z : ℂ ↦ (z - 1)⁻¹ * ((σ.analyticConductor : ℂ) * Complex.exp z)) =
          fun w ↦ (σ.analyticConductor : ℂ) * (w - 1)⁻¹ * Complex.exp w := by
        ext z
        ring
      rwa [hfun] at hmul
    · filter_upwards [isOpen_ne.mem_nhds hw1] with z hz1
      exact hdiff_ne1 z hz1
    · exact mul_ne_zero (mul_ne_zero hc_ne (inv_ne_zero (sub_ne_zero.mpr hw1)))
        (Complex.exp_ne_zero w)
  · have hoff : conductorExpRankinKernel F r₁ r₂ σ τ =
        fun w ↦ Complex.exp (((r₁ + r₂ : ℕ) : ℂ) * (w - 1)) := by
      ext w
      simp [conductorExpRankinKernel, hne]
    rw [hoff]
    have hent : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (((r₁ + r₂ : ℕ) : ℂ) * (w - 1))) :=
      fun z ↦ Complex.differentiableAt_exp.comp z
        ((differentiableAt_const (((r₁ + r₂ : ℕ) : ℂ))).mul (differentiableAt_id.sub_const (1 : ℂ)))
    exact ⟨fun w _ ↦ ⟨Eventually.of_forall hent, Complex.exp_ne_zero _⟩, hent⟩
/-- `criticalLineRankinKernel F` satisfies `IsGlobalRankinKernel` over every number field $F$. -/
theorem isGlobalRankinKernel_criticalLineRankinKernel (F : Type*) [Field F] [NumberField F] :
    IsGlobalRankinKernel (criticalLineRankinKernel F) := by
  refine ⟨fun r σ _ ↦ ?_, fun r₁ r₂ σ τ _ _ hne ↦ ?_⟩
  · have hdiag : criticalLineRankinKernel F r r σ σ = trivialZeroSelfFactor := by
      ext w
      simp [criticalLineRankinKernel]
    rw [hdiag]
    exact ⟨isCuspidalSelfRankinFactor_trivialZeroSelfFactor, fun w hw1 ↦
      (((differentiableAt_id.sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hw1)).mul
        differentiableAt_id).mul Complex.differentiableAt_exp⟩
  · have hoff : criticalLineRankinKernel F r₁ r₂ σ τ = criticalZeroOffDiagFactor := by
      ext w
      simp [criticalLineRankinKernel, hne]
    rw [hoff]
    exact ⟨isCuspidalOffDiagFactor_criticalZeroOffDiagFactor,
      fun z ↦ (differentiableAt_id.sub_const (1 / 2 : ℂ)).mul Complex.differentiableAt_exp⟩
/-- `conductorExpRankinKernelQ` satisfies `IsGlobalRankinKernel`. -/
theorem isGlobalRankinKernel_conductorExpRankinKernelQ :
    IsGlobalRankinKernel conductorExpRankinKernelQ :=
  isGlobalRankinKernel_conductorExpRankinKernel ℚ
/-- `criticalLineRankinKernelQ` satisfies `IsGlobalRankinKernel`. -/
theorem isGlobalRankinKernel_criticalLineRankinKernelQ :
    IsGlobalRankinKernel criticalLineRankinKernelQ :=
  isGlobalRankinKernel_criticalLineRankinKernel ℚ
/-- Constant $1$ is not a global Rankin--Selberg kernel. -/
theorem not_isGlobalRankinKernel_const_one (F : Type*) [Field F] [NumberField F] :
    ¬ IsGlobalRankinKernel (F := F) 1 := fun hK ↦
  not_isCuspidalSelfRankinFactor_const_one
    (hK.1 1 (unramifiedTrivialCuspRep F 1)
      (isNormalizedCuspRep_unramifiedTrivialCuspRep F Nat.one_pos)).1
/-- Cuspidal support uniqueness and abscissa bound from non-differentiability of
`spehRankinSelbergL`. -/
theorem eq_cuspSupport_of_not_differentiableAt_spehRankinSelbergL
    {F : Type*} [Field F] [NumberField F]
    {K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ}
    (hK : IsGlobalRankinKernel K) {Δ : SpehSegment F}
    (hσ : IsNormalizedCuspRep Δ.cuspRep) {r' : ℕ} {τ : CuspAutomorphicRep F r'}
    (hτ : IsNormalizedCuspRep τ) {s : ℂ}
    (hnd : ¬ DifferentiableAt ℂ (spehRankinSelbergL K Δ τ) s) :
    (⟨r', τ⟩ : Σ r, CuspAutomorphicRep F r) = ⟨Δ.cuspRank, Δ.cuspRep⟩ ∧
      s.re ≤ spehRightmostPole Δ.segLength := by
  have hEq : (⟨r', τ⟩ : Σ r, CuspAutomorphicRep F r) = ⟨Δ.cuspRank, Δ.cuspRep⟩ := by
    by_contra hne
    have hent := (hK.2 Δ.cuspRank r' Δ.cuspRep τ hσ hτ (Ne.symm hne)).2
    exact hnd (differentiable_spehShiftedLFunction_of_differentiable Δ.segLength hent s)
  refine ⟨hEq, ?_⟩
  rcases Sigma.mk.inj_iff.mp hEq with ⟨rfl, hτEq⟩
  cases eq_of_heq hτEq
  have hex : ∃ j : Fin Δ.segLength, s - (spehExponent Δ.segLength j : ℂ) = 1 := by
    by_contra hnone
    have hdiff : DifferentiableAt ℂ (spehRankinSelbergL K Δ Δ.cuspRep) s := by
      unfold spehRankinSelbergL spehShiftedLFunction
      exact differentiableAt_finset_prod Finset.univ fun j _ ↦
        ((hK.1 Δ.cuspRank Δ.cuspRep hσ).2 _ (fun h1 ↦ hnone ⟨j, h1⟩)).comp s
          (differentiableAt_id.sub_const _)
    exact hnd hdiff
  rcases hex with ⟨j, hj⟩
  have hre := congrArg Complex.re hj
  rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re, spehExponent_def] at hre
  rw [spehRightmostPole_def]
  linarith [Nat.cast_nonneg (α := ℝ) j.1]
/-- Every polar abscissa $x \in \mathcal{P}_K(\Delta)$ satisfies $x \le s_{\max}(d)$. -/
theorem le_spehRightmostPole_of_mem_spehPolarAbscissaSet
    {F : Type*} [Field F] [NumberField F]
    {K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ}
    (hK : IsGlobalRankinKernel K) {Δ : SpehSegment F}
    (hσ : IsNormalizedCuspRep Δ.cuspRep) {x : ℝ} (hx : x ∈ spehPolarAbscissaSet K Δ) :
    x ≤ spehRightmostPole Δ.segLength := by
  rcases hx with ⟨r', τ, s, hτ, hnd, rfl⟩
  exact (eq_cuspSupport_of_not_differentiableAt_spehRankinSelbergL hK hσ hτ hnd).2
/-- `spehRightmostPole Δ.segLength` is the greatest element of `spehPolarAbscissaSet K Δ`. -/
theorem isGreatest_spehPolarAbscissaSet {F : Type*} [Field F] [NumberField F]
    {K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ}
    (hK : IsGlobalRankinKernel K) {Δ : SpehSegment F}
    (hσ : IsNormalizedCuspRep Δ.cuspRep) (hd : 0 < Δ.segLength) :
    IsGreatest (spehPolarAbscissaSet K Δ) (spehRightmostPole Δ.segLength) := by
  refine ⟨⟨Δ.cuspRank, Δ.cuspRep, (spehRightmostPole Δ.segLength : ℂ), hσ, ?_,
    Complex.ofReal_re _⟩,
    fun x hx ↦ le_spehRightmostPole_of_mem_spehPolarAbscissaSet hK hσ hx⟩
  exact (hasSimpleRankinPoleAt_spehShiftedLFunction_rightmost hd
    (hK.1 Δ.cuspRank Δ.cuspRep hσ).1).not_differentiableAt
/-- Exact polar abscissa supremum $\sup \mathcal{P}_K(\Delta) = s_{\max}(d)$. -/
theorem sSup_spehPolarAbscissaSet {F : Type*} [Field F] [NumberField F]
    {K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ}
    (hK : IsGlobalRankinKernel K) {Δ : SpehSegment F}
    (hσ : IsNormalizedCuspRep Δ.cuspRep) (hd : 0 < Δ.segLength) :
    sSup (spehPolarAbscissaSet K Δ) = spehRightmostPole Δ.segLength :=
  (isGreatest_spehPolarAbscissaSet hK hσ hd).isLUB.csSup_eq
    ⟨_, (isGreatest_spehPolarAbscissaSet hK hσ hd).1⟩
/-- Cuspidality criterion
$\Delta.\mathrm{IsCuspidalSegment} \iff \sup \mathcal{P}_K(\Delta) = 1$. -/
theorem isCuspidalSegment_iff_sSup_polarAbscissa_eq_one {F : Type*} [Field F] [NumberField F]
    {K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ}
    (hK : IsGlobalRankinKernel K) {Δ : SpehSegment F}
    (hσ : IsNormalizedCuspRep Δ.cuspRep) (hd : 0 < Δ.segLength) :
    Δ.IsCuspidalSegment ↔ sSup (spehPolarAbscissaSet K Δ) = 1 := by
  rw [sSup_spehPolarAbscissaSet hK hσ hd, Δ.isCuspidalSegment_iff]
  refine ⟨fun h ↦ by rw [h.2, spehRightmostPole_one], fun h1 ↦ ⟨hσ, ?_⟩⟩
  exact spehRightmostPole_injective (h1.trans spehRightmostPole_one.symm)
/-- Open half-plane $\{\mathrm{Re}(s) > 1\}$ holomorphy characterization of cuspidal segments. -/
theorem isCuspidalSegment_iff_forall_re_gt_one_differentiableAt
    {F : Type*} [Field F] [NumberField F]
    {K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ}
    (hK : IsGlobalRankinKernel K) {Δ : SpehSegment F}
    (hσ : IsNormalizedCuspRep Δ.cuspRep) (hd : 0 < Δ.segLength) :
    Δ.IsCuspidalSegment ↔
      ∀ (r' : ℕ) (τ : CuspAutomorphicRep F r'), IsNormalizedCuspRep τ →
        ∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ (spehRankinSelbergL K Δ τ) s := by
  refine ⟨fun hcusp r' τ hτ s hs ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hnd
    have hle := (eq_cuspSupport_of_not_differentiableAt_spehRankinSelbergL hK hσ hτ hnd).2
    rw [hcusp.2, spehRightmostPole_one] at hle
    linarith
  · rw [Δ.isCuspidalSegment_iff]
    refine ⟨hσ, ?_⟩
    by_contra hd_ne
    have hd2 : 2 ≤ Δ.segLength := by omega
    have hgt : 1 < ((spehRightmostPole Δ.segLength : ℂ)).re := by
      rw [Complex.ofReal_re]
      exact (one_lt_spehRightmostPole_iff Δ.segLength).mpr hd2
    have hdiff := hall Δ.cuspRank Δ.cuspRep hσ (spehRightmostPole Δ.segLength : ℂ) hgt
    exact (hasSimpleRankinPoleAt_spehShiftedLFunction_rightmost hd
      (hK.1 Δ.cuspRank Δ.cuspRep hσ).1).not_differentiableAt hdiff
/-- Residuality criterion
$\Delta.\mathrm{IsResidualSegment} \iff 1 < \sup \mathcal{P}_K(\Delta)$. -/
theorem isResidualSegment_iff_sSup_polarAbscissa_gt_one {F : Type*} [Field F] [NumberField F]
    {K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ}
    (hK : IsGlobalRankinKernel K) {Δ : SpehSegment F}
    (hσ : IsNormalizedCuspRep Δ.cuspRep) (hd : 0 < Δ.segLength) :
    Δ.IsResidualSegment ↔ 1 < sSup (spehPolarAbscissaSet K Δ) := by
  rw [sSup_spehPolarAbscissaSet hK hσ hd, one_lt_spehRightmostPole_iff, Δ.isResidualSegment_iff]
  exact ⟨fun h ↦ h.2, fun hd2 ↦ ⟨hσ, hd2⟩⟩
/-- Moeglin--Waldspurger pole-separation criterion: $\Delta$ is residual iff a partial
Rankin--Selberg $L$-function has a pole in $\{\mathrm{Re}(s) > 1\}$. -/
theorem isResidualSegment_iff_exists_pole_re_gt_one {F : Type*} [Field F] [NumberField F]
    {K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ}
    (hK : IsGlobalRankinKernel K) {Δ : SpehSegment F}
    (hσ : IsNormalizedCuspRep Δ.cuspRep) :
    Δ.IsResidualSegment ↔
      ∃ (r' : ℕ) (τ : CuspAutomorphicRep F r') (s : ℂ),
        IsNormalizedCuspRep τ ∧ 1 < s.re ∧
          ¬ DifferentiableAt ℂ (spehRankinSelbergL K Δ τ) s := by
  refine ⟨fun hres ↦ ?_, fun ⟨r', τ, s, hτ, hs, hnd⟩ ↦ ?_⟩
  · have hd : 0 < Δ.segLength := by
      have hd2 := hres.2
      omega
    refine ⟨Δ.cuspRank, Δ.cuspRep, (spehRightmostPole Δ.segLength : ℂ), hσ, ?_, ?_⟩
    · rw [Complex.ofReal_re]
      exact (one_lt_spehRightmostPole_iff Δ.segLength).mpr hres.2
    · exact (hasSimpleRankinPoleAt_spehShiftedLFunction_rightmost hd
        (hK.1 Δ.cuspRank Δ.cuspRep hσ).1).not_differentiableAt
  · have hle := (eq_cuspSupport_of_not_differentiableAt_spehRankinSelbergL hK hσ hτ hnd).2
    rw [spehRightmostPole_def] at hle
    have hd1 : (1 : ℝ) < (Δ.segLength : ℝ) := by linarith
    exact ⟨hσ, by exact_mod_cast hd1⟩
/-- Complete Speh segment uniqueness from polar supremum and common cuspidal test pole. -/
theorem spehSegment_eq_of_same_polarLocus {F : Type*} [Field F] [NumberField F]
    {K : ∀ r₁ r₂ : ℕ, CuspAutomorphicRep F r₁ → CuspAutomorphicRep F r₂ → ℂ → ℂ}
    (hK : IsGlobalRankinKernel K) {Δ₁ Δ₂ : SpehSegment F}
    (hσ₁ : IsNormalizedCuspRep Δ₁.cuspRep) (hd₁ : 0 < Δ₁.segLength)
    (hσ₂ : IsNormalizedCuspRep Δ₂.cuspRep) (hd₂ : 0 < Δ₂.segLength)
    (hsup : sSup (spehPolarAbscissaSet K Δ₁) = sSup (spehPolarAbscissaSet K Δ₂))
    {r' : ℕ} {τ : CuspAutomorphicRep F r'} (hτ : IsNormalizedCuspRep τ)
    {s₁ s₂ : ℂ} (hnd₁ : ¬ DifferentiableAt ℂ (spehRankinSelbergL K Δ₁ τ) s₁)
    (hnd₂ : ¬ DifferentiableAt ℂ (spehRankinSelbergL K Δ₂ τ) s₂) :
    Δ₁ = Δ₂ := by
  rw [sSup_spehPolarAbscissaSet hK hσ₁ hd₁, sSup_spehPolarAbscissaSet hK hσ₂ hd₂] at hsup
  have hd_eq : Δ₁.segLength = Δ₂.segLength := spehRightmostPole_injective hsup
  have h1 := (eq_cuspSupport_of_not_differentiableAt_spehRankinSelbergL hK hσ₁ hτ hnd₁).1
  have h2 := (eq_cuspSupport_of_not_differentiableAt_spehRankinSelbergL hK hσ₂ hτ hnd₂).1
  have h12 : (⟨Δ₁.cuspRank, Δ₁.cuspRep⟩ : Σ r, CuspAutomorphicRep F r) =
      ⟨Δ₂.cuspRank, Δ₂.cuspRep⟩ := h1.symm.trans h2
  rcases Sigma.mk.inj_iff.mp h12 with ⟨hr_eq, hrep_heq⟩
  exact SpehSegment.ext hr_eq hd_eq hrep_heq
/-- Closed self-Rankin--Selberg $L$-function of `gl4SpehResidualSegmentQ` on
$\mathrm{GL}_4(\mathbb{A}_{\mathbb{Q}})$. -/
noncomputable def gl4SpehSelfRankinLQ : ℂ → ℂ :=
  spehRankinSelbergL conductorExpRankinKernelQ gl4SpehResidualSegmentQ gl2UnramifiedCuspRepQ
/-- Closed self-Rankin--Selberg $L$-function of `gl6SpehResidualSegmentQ` on
$\mathrm{GL}_6(\mathbb{A}_{\mathbb{Q}})$. -/
noncomputable def gl6SpehSelfRankinLQ : ℂ → ℂ :=
  spehRankinSelbergL criticalLineRankinKernelQ gl6SpehResidualSegmentQ gl2DyadicCuspRepQ
/-- `gl4SpehSelfRankinLQ` has a simple residual pole at $s = 3/2 > 1$. -/
theorem hasSimpleRankinPoleAt_gl4SpehSelfRankinLQ :
    HasSimpleRankinPoleAt gl4SpehSelfRankinLQ (3 / 2) := by
  have hp := hasSimpleRankinPoleAt_spehShiftedLFunction_rightmost (d := 2) (by decide)
    (isGlobalRankinKernel_conductorExpRankinKernelQ.1 2 gl2UnramifiedCuspRepQ
      isNormalizedCuspRep_gl2UnramifiedCuspRepQ).1
  have hs : (spehRightmostPole 2 : ℂ) = 3 / 2 := by
    rw [spehRightmostPole_def]
    norm_num
  rwa [hs] at hp
/-- `gl6SpehSelfRankinLQ` has a simple residual pole at $s = 2 > 1$. -/
theorem hasSimpleRankinPoleAt_gl6SpehSelfRankinLQ :
    HasSimpleRankinPoleAt gl6SpehSelfRankinLQ 2 := by
  have hp := hasSimpleRankinPoleAt_spehShiftedLFunction_rightmost (d := 3) (by decide)
    (isGlobalRankinKernel_criticalLineRankinKernelQ.1 2 gl2DyadicCuspRepQ
      isNormalizedCuspRep_gl2DyadicCuspRepQ).1
  have hs : (spehRightmostPole 3 : ℂ) = 2 := by
    rw [spehRightmostPole_def]
    norm_num
  rwa [hs] at hp

end GlobalPoleSeparation

end AutomorphicForm
