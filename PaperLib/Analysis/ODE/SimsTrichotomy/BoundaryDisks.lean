/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SimsTrichotomy.NumericalRange

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weyl–Sims Boundary Disks, Nesting, and Limit Disk

Weyl–Sims boundary disks `D_c(λ)` on `(a, b)`, Euclidean center `m_0(c)` and radius `r_c(λ)`,
strict positivity of the Sims energy of `ψ_λ` on `(a, b)`, Euclidean closed-ball equivalence,
nesting monotonicity `D_{c₂}(λ) ⊆ D_{c₁}(λ)` for `a < c₁ ≤ c₂ < b`, and nonemptiness, compactness,
limit-disk structure, and finite Sims energy of every `m ∈ D_∞(λ)`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace ODE

/-! ### 1. Weyl–Sims boundary disks, centers, radii, and limit disks -/

section Definitions

/-- The **Weyl–Sims boundary disk** `D_c(λ)` at `c ∈ (a, b)` for `-(p y')' + q y = λ w y` with
separating angle `θ`, consisting of `m ∈ ℂ` such that
`Re(e^{i θ} (φ_λ^{[1]}(c) + m ψ_λ^{[1]}(c)) conj(φ_λ(c) + m ψ_λ(c))) ≤ 0`. -/
noncomputable def weylSimsDisk (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (lam : ℂ) (a c : ℝ) : Set ℂ :=
  let s : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam
  {m : ℂ |
    (Complex.exp ((θ : ℂ) * Complex.I) *
      ((complexQuasiDerivBasis₁Deriv p s a c + m * complexQuasiDerivBasis₂Deriv p s a c) *
        starRingEnd ℂ (complexQuasiDerivBasis₁ p s a c +
          m * complexQuasiDerivBasis₂ p s a c))).re ≤ 0}

/-- Definitional unfolding of `ODE.weylSimsDisk`. -/
theorem weylSimsDisk_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (lam : ℂ) (a c : ℝ) :
    weylSimsDisk p q w θ lam a c =
      {m : ℂ |
        (Complex.exp ((θ : ℂ) * Complex.I) *
          ((complexQuasiDerivBasis₁Deriv p (fun x ↦ q x - (w x : ℂ) * lam) a c +
              m * complexQuasiDerivBasis₂Deriv p (fun x ↦ q x - (w x : ℂ) * lam) a c) *
            starRingEnd ℂ (complexQuasiDerivBasis₁ p (fun x ↦ q x - (w x : ℂ) * lam) a c +
              m * complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a c))).re ≤ 0} := by
  rfl

@[simp, grind =] theorem mem_weylSimsDisk {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {lam : ℂ}
    {a c : ℝ} {m : ℂ} :
    m ∈ weylSimsDisk p q w θ lam a c ↔
      (Complex.exp ((θ : ℂ) * Complex.I) *
        ((complexQuasiDerivBasis₁Deriv p (fun x ↦ q x - (w x : ℂ) * lam) a c +
            m * complexQuasiDerivBasis₂Deriv p (fun x ↦ q x - (w x : ℂ) * lam) a c) *
          starRingEnd ℂ (complexQuasiDerivBasis₁ p (fun x ↦ q x - (w x : ℂ) * lam) a c +
            m * complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a c))).re ≤ 0 := Iff.rfl

/-- Center `m_0(c)` of the Euclidean Weyl–Sims boundary disk `ODE.weylSimsDisk`. -/
noncomputable def weylSimsCenter (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (lam : ℂ) (a c : ℝ) : ℂ :=
  let s : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam
  let φc : ℂ := complexQuasiDerivBasis₁ p s a c
  let φ₁c : ℂ := complexQuasiDerivBasis₁Deriv p s a c
  let ψc : ℂ := complexQuasiDerivBasis₂ p s a c
  let ψ₁c : ℂ := complexQuasiDerivBasis₂Deriv p s a c
  let eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  (-(starRingEnd ℂ (eθ * ψ₁c * starRingEnd ℂ φc + starRingEnd ℂ (eθ * φ₁c) * ψc))) /
    ((2 * (eθ * (ψ₁c * starRingEnd ℂ ψc)).re : ℝ) : ℂ)

/-- Definitional unfolding of `ODE.weylSimsCenter`. -/
theorem weylSimsCenter_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (lam : ℂ) (a c : ℝ) :
    weylSimsCenter p q w θ lam a c =
      -(starRingEnd ℂ
        (Complex.exp ((θ : ℂ) * Complex.I) *
            complexQuasiDerivBasis₂Deriv p (fun x ↦ q x - (w x : ℂ) * lam) a c *
            starRingEnd ℂ (complexQuasiDerivBasis₁ p (fun x ↦ q x - (w x : ℂ) * lam) a c) +
          starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I) *
            complexQuasiDerivBasis₁Deriv p (fun x ↦ q x - (w x : ℂ) * lam) a c) *
            complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a c)) /
        ((2 * (Complex.exp ((θ : ℂ) * Complex.I) *
          (complexQuasiDerivBasis₂Deriv p (fun x ↦ q x - (w x : ℂ) * lam) a c *
            starRingEnd ℂ
              (complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a c))).re :
          ℝ) : ℂ) := by rfl

/-- Radius `r_c(λ) = (2 Re(e^{i θ} ψ_λ^{[1]}(c) conj(ψ_λ(c))))⁻¹` of `ODE.weylSimsDisk`. -/
noncomputable def weylSimsRadius (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (lam : ℂ) (a c : ℝ) : ℝ :=
  let s : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam
  (2 * (Complex.exp ((θ : ℂ) * Complex.I) *
    (complexQuasiDerivBasis₂Deriv p s a c *
      starRingEnd ℂ (complexQuasiDerivBasis₂ p s a c))).re)⁻¹

/-- Definitional unfolding of `ODE.weylSimsRadius`. -/
theorem weylSimsRadius_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (lam : ℂ) (a c : ℝ) :
    weylSimsRadius p q w θ lam a c =
      (2 * (Complex.exp ((θ : ℂ) * Complex.I) *
        (complexQuasiDerivBasis₂Deriv p (fun x ↦ q x - (w x : ℂ) * lam) a c *
          starRingEnd ℂ
            (complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a c))).re)⁻¹ := by
  rfl

/-- The **limit Weyl–Sims disk** `D_∞(λ) = ⋂_{c ∈ (a, b)} D_c(λ)`. -/
noncomputable def weylSimsLimitDisk (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (lam : ℂ)
    (a : ℝ) (b : WithTop ℝ) : Set ℂ :=
  ⋂ c ∈ sturmOpenInterval a b, weylSimsDisk p q w θ lam a c

/-- Definitional unfolding of `ODE.weylSimsLimitDisk`. -/
theorem weylSimsLimitDisk_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (lam : ℂ)
    (a : ℝ) (b : WithTop ℝ) :
    weylSimsLimitDisk p q w θ lam a b =
      ⋂ c ∈ sturmOpenInterval a b, weylSimsDisk p q w θ lam a c := by rfl

@[simp, grind =] theorem mem_weylSimsLimitDisk {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {lam : ℂ}
    {a : ℝ} {b : WithTop ℝ} {m : ℂ} :
    m ∈ weylSimsLimitDisk p q w θ lam a b ↔
      ∀ c ∈ sturmOpenInterval a b, m ∈ weylSimsDisk p q w θ lam a c := by
  simp [weylSimsLimitDisk_def]

/-- The **limit Weyl–Sims radius** `r_∞(λ) = ⨅ c : (a, b), r_c(λ)`. -/
noncomputable def weylSimsLimitRadius (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (lam : ℂ)
    (a : ℝ) (b : WithTop ℝ) : ℝ :=
  ⨅ c : sturmOpenInterval a b, weylSimsRadius p q w θ lam a c.1

/-- Definitional unfolding of `ODE.weylSimsLimitRadius`. -/
theorem weylSimsLimitRadius_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (lam : ℂ)
    (a : ℝ) (b : WithTop ℝ) :
    weylSimsLimitRadius p q w θ lam a b =
      ⨅ c : sturmOpenInterval a b, weylSimsRadius p q w θ lam a c.1 := by rfl

end Definitions

/-! ### 2. Coefficient helpers, positive `ψ_λ` energy, and nesting disks -/

section Nesting

/-- Local integrability of `x ↦ q x - (w x : ℂ) * lam` on `ODE.sturmInterval a b` from local
integrability of `q` and `w`. -/
theorem locallyIntegrableOn_sub_ofReal_mul {q : ℝ → ℂ} {w : ℝ → ℝ} {a : ℝ} {b : WithTop ℝ}
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw : LocallyIntegrableOn w (sturmInterval a b) volume) (lam : ℂ) :
    LocallyIntegrableOn (fun x ↦ q x - (w x : ℂ) * lam) (sturmInterval a b) volume := by
  have hw_c : LocallyIntegrableOn (fun x ↦ (w x : ℂ) * lam) (sturmInterval a b) volume := by
    rw [locallyIntegrableOn_sturmInterval_iff_Icc] at hw ⊢
    intro c hc
    have h1 : IntegrableOn (fun x ↦ Complex.ofRealCLM (w x)) (Icc a c) volume :=
      Complex.ofRealCLM.integrable_comp (hw c hc)
    have h2 : IntegrableOn (fun x ↦ Complex.ofRealCLM (w x) * lam) (Icc a c) volume :=
      h1.mul_const lam
    simpa only [Complex.ofRealCLM_apply] using h2
  exact hq.sub hw_c

/-- Almost-everywhere nonnegativity of `Re(e^{i θ} p)` and `Re(e^{i θ} (q - w K))` on `[a, b)`
from an admissible separating pair `(θ, K)` on `E` with `x ∈ E` and `0 < w x` a.e. -/
theorem ae_re_nonneg_of_isAdmissibleSeparatingPair {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ}
    {θ : ℝ} {K : ℂ} {a : ℝ} {b : WithTop ℝ}
    (hS : IsAdmissibleSeparatingPair p q w E θ K)
    (hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x) :
    ∀ᵐ x ∂volume.restrict (sturmInterval a b),
      0 ≤ (Complex.exp ((θ : ℂ) * Complex.I) * p x).re ∧
        0 ≤ (Complex.exp ((θ : ℂ) * Complex.I) * (q x - (w x : ℂ) * K)).re := by
  have hS' : IsAdmissibleSeparatingPair p q w (E ∩ {x : ℝ | 0 < w x}) θ K :=
    isAdmissibleSeparatingPair_iff.mpr fun z hz ↦
      (isAdmissibleSeparatingPair_iff.mp hS) z (numericalRangeCone_mono inter_subset_left hz)
  have h_all := (isAdmissibleSeparatingPair_iff_forall_mem
    (E := E ∩ {x : ℝ | 0 < w x}) fun _ hx ↦ hx.2).mp hS'
  filter_upwards [hE_ae, hw_pos] with x hxE hwx
  exact h_all x ⟨hxE, hwx⟩

private lemma isComplexSLPairOn_basis₁ {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ}
    {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume) :
    IsComplexSLPairOn p q w lam a b
      (complexQuasiDerivBasis₁ p (fun x ↦ q x - (w x : ℂ) * lam) a)
      (complexQuasiDerivBasis₁Deriv p (fun x ↦ q x - (w x : ℂ) * lam) a) :=
  isComplexSLPairOn_iff.mpr
    (isComplexQuasiDerivPairOn_complexQuasiDerivBasis₁ hp
      (locallyIntegrableOn_sub_ofReal_mul hq hw_loc lam))

private lemma isComplexSLPairOn_basis₂ {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ}
    {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume) :
    IsComplexSLPairOn p q w lam a b
      (complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a)
      (complexQuasiDerivBasis₂Deriv p (fun x ↦ q x - (w x : ℂ) * lam) a) :=
  isComplexSLPairOn_iff.mpr
    (isComplexQuasiDerivPairOn_complexQuasiDerivBasis₂ hp
      (locallyIntegrableOn_sub_ofReal_mul hq hw_loc lam))

private lemma isComplexSLPairOn_basis_comb {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam m : ℂ}
    {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume) :
    let s := fun x ↦ q x - (w x : ℂ) * lam
    IsComplexSLPairOn p q w lam a b
      (complexQuasiDerivBasis₁ p s a + m • complexQuasiDerivBasis₂ p s a)
      (complexQuasiDerivBasis₁Deriv p s a + m • complexQuasiDerivBasis₂Deriv p s a) :=
  isComplexSLPairOn_iff.mpr
    ((isComplexSLPairOn_iff.mp (isComplexSLPairOn_basis₁ hp hq hw_loc)).add_homogeneous
      ((isComplexSLPairOn_iff.mp (isComplexSLPairOn_basis₂ hp hq hw_loc)).smul_homogeneous m))

private lemma intervalIntegrable_re_energy_terms {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K lam : ℂ}
    {a c : ℝ} {b : WithTop ℝ} {y y₁ : ℝ → ℂ}
    (hy : IsComplexSLPairOn p q w lam a b y y₁)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume) (hc : c ∈ sturmInterval a b) :
    IntervalIntegrable (fun t ↦ (Complex.exp ((θ : ℂ) * Complex.I) * p t).re * ‖deriv y t‖ ^ 2)
        volume a c ∧
      IntervalIntegrable
        (fun t ↦ (Complex.exp ((θ : ℂ) * Complex.I) * (q t - (w t : ℂ) * K)).re * ‖y t‖ ^ 2)
        volume a c ∧
      IntervalIntegrable (fun t ↦ ‖y t‖ ^ 2 * w t) volume a c := by
  have hac := (mem_sturmInterval.mp hc).1; have hsub := Icc_subset_sturmInterval hc
  have hsub_uIoc : uIoc a c ⊆ sturmInterval a b := by
    rw [uIoc_of_le hac]; exact Ioc_subset_Icc_self.trans hsub
  have hy_qd := isComplexSLPairOn_iff.mp hy
  have hy_ac : AbsolutelyContinuousOnInterval y a c :=
    (locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc.mp
      hy_qd.locallyAbsolutelyContinuousOn_fst) c hc
  have hy₁_ac : AbsolutelyContinuousOnInterval y₁ a c :=
    (locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc.mp
      hy_qd.locallyAbsolutelyContinuousOn_snd) c hc
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
    (ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((θ : ℂ) * Complex.I)))
  have hL_mul : ∀ (z : ℂ) (r : ℝ), L (z * ((r : ℝ) : ℂ)) =
      (Complex.exp ((θ : ℂ) * Complex.I) * z).re * r := fun z r ↦ by
    change (Complex.exp ((θ : ℂ) * Complex.I) * (z * (r : ℂ))).re = _
    rw [← mul_assoc, mul_comm (Complex.exp ((θ : ℂ) * Complex.I) * z) (r : ℂ),
      Complex.re_ofReal_mul, mul_comm]
  have hp_c : IntervalIntegrable (fun t ↦ p t * ((‖deriv y t‖ : ℝ) ^ 2 : ℂ)) volume a c := by
    have hconj : IntervalIntegrable (fun t ↦ Complex.conjCLE (deriv y t)) volume a c :=
      ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp
          hy_ac.intervalIntegrable_deriv_of_finiteDimensional.1,
        Complex.conjCLE.toContinuousLinearMap.integrable_comp
          hy_ac.intervalIntegrable_deriv_of_finiteDimensional.2⟩
    refine (hconj.continuousOn_mul (uIcc_of_le hac ▸ hy_qd.continuousOn_snd.mono hsub)).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hp₀,
      (ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hy_qd.ae_deriv_fst]
      with t hpt hdt hmem
    have hy₁_eq : y₁ t = p t * deriv y t := by
      rw [hdt (hsub_uIoc hmem), mul_div_cancel₀ _ (hpt (hsub_uIoc hmem))]
    change y₁ t * starRingEnd ℂ (deriv y t) = _
    rw [hy₁_eq, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hw_c : IntervalIntegrable (fun t ↦ ‖y t‖ ^ 2 * w t) volume a c := by
    have hw_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr
      ((locallyIntegrableOn_sturmInterval_iff_Icc.mp hw_loc) c hc)
    simpa only [mul_comm] using hw_int.continuousOn_mul
      (uIcc_of_le hac ▸ (hy_qd.continuousOn_fst.mono hsub).norm.pow 2)
  have hqK_c :
      IntervalIntegrable (fun t ↦ (q t - (w t : ℂ) * K) * ((‖y t‖ : ℝ) ^ 2 : ℂ)) volume a c := by
    have hlam_c : IntervalIntegrable
        (fun t ↦ (q t - (w t : ℂ) * lam) * ((‖y t‖ : ℝ) ^ 2 : ℂ)) volume a c := by
      refine (hy₁_ac.intervalIntegrable_deriv_of_finiteDimensional.mul_continuousOn
        (uIcc_of_le hac ▸ Complex.conjCLE.continuous.comp_continuousOn
          (hy_qd.continuousOn_fst.mono hsub))).congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hy_qd.ae_deriv_snd]
        with t hdt hmem
      have hd : deriv y₁ t = (q t - (w t : ℂ) * lam) * y t := by
        simpa only [Pi.zero_apply, add_zero] using hdt (hsub_uIoc hmem)
      change deriv y₁ t * starRingEnd ℂ (y t) = _
      rw [hd, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hshift : IntervalIntegrable (fun t ↦ (lam - K) * ((‖y t‖ ^ 2 * w t : ℝ) : ℂ))
        volume a c := by
      have hof : IntervalIntegrable (fun t ↦ Complex.ofRealCLM (‖y t‖ ^ 2 * w t)) volume a c :=
        ⟨Complex.ofRealCLM.integrable_comp hw_c.1, Complex.ofRealCLM.integrable_comp hw_c.2⟩
      have hmul : IntervalIntegrable (fun t ↦ (lam - K) * Complex.ofRealCLM (‖y t‖ ^ 2 * w t))
          volume a c := hof.const_mul (lam - K)
      simpa only [Complex.ofRealCLM_apply] using hmul
    rw [show (fun t ↦ (q t - (w t : ℂ) * K) * ((‖y t‖ : ℝ) ^ 2 : ℂ)) = fun t ↦
        (q t - (w t : ℂ) * lam) * ((‖y t‖ : ℝ) ^ 2 : ℂ) +
          (lam - K) * ((‖y t‖ ^ 2 * w t : ℝ) : ℂ) from by ext t; push_cast; ring]
    exact hlam_c.add hshift
  refine ⟨?_, ?_, hw_c⟩
  · have h1 : IntervalIntegrable (fun t ↦ L (p t * ((‖deriv y t‖ : ℝ) ^ 2 : ℂ))) volume a c :=
      ⟨L.integrable_comp hp_c.1, L.integrable_comp hp_c.2⟩
    simpa only [← Complex.ofReal_pow, hL_mul] using h1
  · have h2 : IntervalIntegrable
        (fun t ↦ L ((q t - (w t : ℂ) * K) * ((‖y t‖ : ℝ) ^ 2 : ℂ))) volume a c :=
      ⟨L.integrable_comp hqK_c.1, L.integrable_comp hqK_c.2⟩
    simpa only [← Complex.ofReal_pow, hL_mul] using h2

private lemma weylSims_algebraic_identity (φc φ₁c ψc ψ₁c eθ m : ℂ)
    (heθ : eθ * starRingEnd ℂ eθ = 1) (hW : φc * ψ₁c - φ₁c * ψc = 1) :
    let E : ℝ := (eθ * (ψ₁c * starRingEnd ℂ ψc)).re
    let B : ℂ := eθ * ψ₁c * starRingEnd ℂ φc + starRingEnd ℂ (eθ * φ₁c) * ψc
    let C : ℝ := (eθ * (φ₁c * starRingEnd ℂ φc)).re
    (eθ * ((φ₁c + m * ψ₁c) * starRingEnd ℂ (φc + m * ψc))).re =
      E * ‖m‖ ^ 2 + (B * m).re + C ∧
    ‖B‖ ^ 2 - 4 * E * C = 1 := by
  intro E B C
  have heθ_norm : eθ.re ^ 2 + eθ.im ^ 2 = 1 := by
    have h := congr_arg Complex.re heθ
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re, mul_neg,
      sub_neg_eq_add] at h
    linarith
  have hW_re : φc.re * ψ₁c.re - φc.im * ψ₁c.im - (φ₁c.re * ψc.re - φ₁c.im * ψc.im) = 1 := by
    have h := congr_arg Complex.re hW
    simp only [Complex.sub_re, Complex.mul_re, Complex.one_re] at h; exact h
  have hW_im : φc.re * ψ₁c.im + φc.im * ψ₁c.re - (φ₁c.re * ψc.im + φ₁c.im * ψc.re) = 0 := by
    have h := congr_arg Complex.im hW
    simp only [Complex.sub_im, Complex.mul_im, Complex.one_im] at h; exact h
  constructor
  · dsimp only [E, B, C]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [map_add, map_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im]
    ring
  · dsimp only [E, B, C]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im]
    have hdet :
        ((φc.re * ψ₁c.re - φc.im * ψ₁c.im - (φ₁c.re * ψc.re - φ₁c.im * ψc.im)) ^ 2 +
          (φc.re * ψ₁c.im + φc.im * ψ₁c.re - (φ₁c.re * ψc.im + φ₁c.im * ψc.re)) ^ 2) *
          (eθ.re ^ 2 + eθ.im ^ 2) = 1 := by
      rw [hW_re, hW_im, heθ_norm]; norm_num
    nlinarith [hdet]

private lemma eq_zero_on_Icc_of_ae_Ioo {u : ℝ → ℂ} {α β : ℝ} (hαβ : α < β)
    (hcont : ContinuousOn u (Icc α β))
    (hae : ∀ᵐ t ∂volume.restrict (Ioo α β), u t = 0) :
    ∀ t ∈ Icc α β, u t = 0 := by
  have hnull : volume ({t ∈ Ioo α β | u t ≠ 0}) = 0 := by
    simpa only [ae_iff, not_imp] using (ae_restrict_iff' measurableSet_Ioo).mp hae
  intro t ht
  by_contra hne
  have hpos : 0 < ‖u t‖ := norm_pos_iff.mpr hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont t ht) (‖u t‖ / 2)
    (half_pos hpos)
  rcases lt_or_eq_of_le ht.2 with htβ | ht_eq
  · let r : ℝ := min (t + δ / 2) β
    have htr : t < r := lt_min (by linarith) htβ
    have hsub_null : Ioo t r ⊆ {x ∈ Ioo α β | u x ≠ 0} := by
      intro x hx
      have hxβ : x ∈ Icc α β := ⟨ht.1.trans hx.1.le, hx.2.le.trans (min_le_right _ _)⟩
      refine ⟨⟨ht.1.trans_lt hx.1, hx.2.trans_le (min_le_right _ _)⟩, fun hz ↦ ?_⟩
      have hdist : dist x t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
        linarith [hx.2.trans_le (min_le_left (t + δ / 2) β)]
      have hlt := hδ hxβ hdist
      rw [dist_eq_norm, hz, zero_sub, norm_neg] at hlt; linarith
    have hvol := measure_mono_null hsub_null hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol; linarith
  · rw [ht_eq] at hδ hne hpos
    let l : ℝ := max (β - δ / 2) α
    have hlβ : l < β := max_lt (by linarith) hαβ
    have hsub_null : Ioo l β ⊆ {x ∈ Ioo α β | u x ≠ 0} := by
      intro x hx
      have hxβ : x ∈ Icc α β := ⟨(le_max_right _ α).trans hx.1.le, hx.2.le⟩
      refine ⟨⟨(le_max_right _ α).trans_lt hx.1, hx.2⟩, fun hz ↦ ?_⟩
      have hdist : dist x β < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2.le)]
        linarith [(le_max_left (β - δ / 2) α).trans_lt hx.1]
      have hlt := hδ hxβ hdist
      rw [dist_eq_norm, hz, zero_sub, norm_neg] at hlt; linarith
    have hvol := measure_mono_null hsub_null hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol; linarith

/-- Strictly positive Sims energy and nonvanishing of `ψ_λ(c)` on `(a, b)`. -/
theorem simsEnergyOn_basis₂_pos {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ} {θ : ℝ} {K lam : ℂ}
    {a c : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hS : IsAdmissibleSeparatingPair p q w E θ K) (hlam : lam ∈ separatingHalfPlane θ K)
    (hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x)
    (hc : c ∈ sturmOpenInterval a b) :
    0 < simsEnergyOn p q w θ K lam a c
        (complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a) ∧
      complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a c ≠ 0 := by
  let s : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam
  let ψ := complexQuasiDerivBasis₂ p s a
  let ψ₁ := complexQuasiDerivBasis₂Deriv p s a
  have hψ_sl : IsComplexSLPairOn p q w lam a b ψ ψ₁ := isComplexSLPairOn_basis₂ hp hq hw_loc
  have hc_cl : c ∈ sturmInterval a b := sturmOpenInterval_subset_sturmInterval a b hc
  have hac : a < c := (mem_sturmOpenInterval.mp hc).1
  have hS_ae := ae_re_nonneg_of_isAdmissibleSeparatingPair hS hE_ae hw_pos
  have hsub_Icc : Icc a c ⊆ sturmInterval a b := Icc_subset_sturmInterval hc_cl
  have hsub_Ioo : Ioo a c ⊆ sturmInterval a b := Ioo_subset_Icc_self.trans hsub_Icc
  have hp_nonneg : 0 ≤ ∫ t in a..c,
      (Complex.exp ((θ : ℂ) * Complex.I) * p t).re * ‖deriv ψ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_ae_restrict hac.le
      ((ae_restrict_of_ae_restrict_of_subset hsub_Icc hS_ae).mono fun t ht ↦
        mul_nonneg ht.1 (sq_nonneg _))
  have hq_nonneg : 0 ≤ ∫ t in a..c,
      (Complex.exp ((θ : ℂ) * Complex.I) * (q t - (w t : ℂ) * K)).re * ‖ψ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_ae_restrict hac.le
      ((ae_restrict_of_ae_restrict_of_subset hsub_Icc hS_ae).mono fun t ht ↦
        mul_nonneg ht.2 (sq_nonneg _))
  have hw_int : IntervalIntegrable (fun t ↦ ‖ψ t‖ ^ 2 * w t) volume a c :=
    (intervalIntegrable_re_energy_terms (θ := θ) (K := K) hψ_sl hp₀ hw_loc hc_cl).2.2
  have hw_nonneg : 0 ≤ ∫ t in a..c, ‖ψ t‖ ^ 2 * w t :=
    intervalIntegral.integral_nonneg_of_ae_restrict hac.le
      ((ae_restrict_of_ae_restrict_of_subset hsub_Icc hw_pos).mono fun t ht ↦
        mul_nonneg (sq_nonneg _) ht.le)
  have hw_pos_int : 0 < ∫ t in a..c, ‖ψ t‖ ^ 2 * w t := by
    refine lt_of_le_of_ne hw_nonneg fun heq ↦ ?_
    have hsym : (∫ t in a..c, ‖ψ t‖ ^ 2 * w t) = 0 := heq.symm
    have hsub_Ioc : Ioc a c ⊆ sturmInterval a b := Ioc_subset_Icc_self.trans hsub_Icc
    have hae_nonneg : 0 ≤ᵐ[volume.restrict (Ioc a c ∪ Ioc c a)] fun t ↦ ‖ψ t‖ ^ 2 * w t := by
      rw [Ioc_eq_empty (not_lt.mpr hac.le), union_empty]
      exact (ae_restrict_of_ae_restrict_of_subset hsub_Ioc hw_pos).mono fun t ht ↦
        mul_nonneg (sq_nonneg _) ht.le
    have hae_zero := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hae_nonneg hw_int).mp hsym
    rw [Ioc_eq_empty (not_lt.mpr hac.le), union_empty] at hae_zero
    have hψ_ae_zero : ∀ᵐ t ∂volume.restrict (Ioo a c), ψ t = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae_zero,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioo hw_pos] with t ht hwt
      have hsq : ‖ψ t‖ ^ 2 = 0 := (mul_eq_zero.mp ht).resolve_right hwt.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hψ_zero : ∀ t ∈ Icc a c, ψ t = 0 :=
      eq_zero_on_Icc_of_ae_Ioo hac ((isComplexSLPairOn_iff.mp hψ_sl).continuousOn_fst.mono hsub_Icc)
        hψ_ae_zero
    have hψ₁_ae_zero : ∀ᵐ t ∂volume.restrict (Ioo a c), ψ₁ t = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo hp₀,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioo (isComplexSLPairOn_iff.mp hψ_sl).ae_deriv_fst,
        ae_restrict_mem measurableSet_Ioo] with t hpt hdt ht
      have hd0 : deriv ψ t = 0 := by
        have hnhds : ψ =ᶠ[𝓝 t] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo a c, isOpen_Ioo.mem_nhds ht, fun x hx ↦ hψ_zero x ⟨hx.1.le, hx.2.le⟩⟩
        rw [hnhds.deriv_eq]; simp
      rw [hd0] at hdt
      exact (div_eq_zero_iff.mp hdt.symm).resolve_right hpt
    have hψ₁_zero_a : ψ₁ a = 0 :=
      eq_zero_on_Icc_of_ae_Ioo hac ((isComplexSLPairOn_iff.mp hψ_sl).continuousOn_snd.mono hsub_Icc)
        hψ₁_ae_zero a ⟨le_rfl, hac.le⟩
    have hinit : ψ₁ a = 1 := complexQuasiDerivBasis₂Deriv_initial p s a
    rw [hinit] at hψ₁_zero_a; exact one_ne_zero hψ₁_zero_a
  have hη : 0 < -(Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re :=
    neg_pos.mpr (mem_separatingHalfPlane.mp hlam)
  have hE_pos : 0 < simsEnergyOn p q w θ K lam a c ψ := by
    rw [simsEnergyOn_def]; nlinarith
  have hdiss := simsEnergyOn_eq_re_sub_mul_conj (θ := θ) (K := K) hψ_sl hp₀ hw_loc hc_cl
  have hψa : ψ a = 0 := complexQuasiDerivBasis₂_initial p s a
  rw [hψa, map_zero, mul_zero, sub_zero] at hdiss
  refine ⟨hE_pos, fun hzero ↦ ?_⟩
  change ψ c = 0 at hzero
  rw [hzero, map_zero, mul_zero, mul_zero, Complex.zero_re] at hdiss
  linarith

/-- Characterization of `ODE.weylSimsDisk` via `ODE.simsEnergyOn` and as a Euclidean closed ball
with strictly positive radius `ODE.weylSimsRadius`. -/
theorem weylSimsDisk_eq_closedBall {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ} {θ : ℝ} {K lam : ℂ}
    {a c : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hS : IsAdmissibleSeparatingPair p q w E θ K) (hlam : lam ∈ separatingHalfPlane θ K)
    (hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x)
    (hc : c ∈ sturmOpenInterval a b) :
    weylSimsDisk p q w θ lam a c =
        {m : ℂ | simsEnergyOn p q w θ K lam a c
          (complexQuasiDerivBasis₁ p (fun x ↦ q x - (w x : ℂ) * lam) a +
            m • complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a) +
          (Complex.exp ((θ : ℂ) * Complex.I) * m).re ≤ 0} ∧
      weylSimsDisk p q w θ lam a c =
        Metric.closedBall (weylSimsCenter p q w θ lam a c) (weylSimsRadius p q w θ lam a c) ∧
      weylSimsRadius p q w θ lam a c =
        (2 * simsEnergyOn p q w θ K lam a c
          (complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a))⁻¹ ∧
      0 < weylSimsRadius p q w θ lam a c := by
  let s : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam
  let φ := complexQuasiDerivBasis₁ p s a
  let φ₁ := complexQuasiDerivBasis₁Deriv p s a
  let ψ := complexQuasiDerivBasis₂ p s a
  let ψ₁ := complexQuasiDerivBasis₂Deriv p s a
  have hψ_sl := isComplexSLPairOn_basis₂ (lam := lam) hp hq hw_loc
  have hc_cl : c ∈ sturmInterval a b := sturmOpenInterval_subset_sturmInterval a b hc
  have hEψ_pos : 0 < simsEnergyOn p q w θ K lam a c ψ :=
    (simsEnergyOn_basis₂_pos hp hp₀ hq hw_loc hS hlam hE_ae hw_pos hc).1
  have hEψ_eq : (Complex.exp ((θ : ℂ) * Complex.I) * (ψ₁ c * starRingEnd ℂ (ψ c))).re =
      simsEnergyOn p q w θ K lam a c ψ := by
    have hd := simsEnergyOn_eq_re_sub_mul_conj (θ := θ) (K := K) hψ_sl hp₀ hw_loc hc_cl
    change (Complex.exp ((θ : ℂ) * Complex.I) *
        (ψ₁ c * starRingEnd ℂ (ψ c) - ψ₁ a * starRingEnd ℂ (ψ a))).re =
      simsEnergyOn p q w θ K lam a c ψ at hd
    have hψa : ψ a = 0 := complexQuasiDerivBasis₂_initial p s a
    simpa only [hψa, map_zero, mul_zero, sub_zero] using hd
  have hrad_eq : weylSimsRadius p q w θ lam a c = (2 * simsEnergyOn p q w θ K lam a c ψ)⁻¹ := by
    rw [weylSimsRadius_def]; exact congrArg (fun t ↦ (2 * t)⁻¹) hEψ_eq
  have hrad_pos : 0 < weylSimsRadius p q w θ lam a c := by rw [hrad_eq]; positivity
  have hdisk_energy : weylSimsDisk p q w θ lam a c =
      {m : ℂ | simsEnergyOn p q w θ K lam a c (φ + m • ψ) +
        (Complex.exp ((θ : ℂ) * Complex.I) * m).re ≤ 0} := by
    ext m
    have hym_sl := isComplexSLPairOn_basis_comb (lam := lam) (m := m) hp hq hw_loc
    have hd := simsEnergyOn_eq_re_sub_mul_conj (θ := θ) (K := K) hym_sl hp₀ hw_loc hc_cl
    have hyma : (φ + m • ψ) a = 1 := by
      simp [φ, ψ, complexQuasiDerivBasis₁_initial, complexQuasiDerivBasis₂_initial]
    have hym₁a : (φ₁ + m • ψ₁) a = m := by
      simp [φ₁, ψ₁, complexQuasiDerivBasis₁Deriv_initial, complexQuasiDerivBasis₂Deriv_initial]
    rw [hyma, hym₁a, map_one, mul_one, mul_sub, Complex.sub_re] at hd
    have hre : (Complex.exp ((θ : ℂ) * Complex.I) *
        ((φ₁ c + m * ψ₁ c) * starRingEnd ℂ (φ c + m * ψ c))).re =
        simsEnergyOn p q w θ K lam a c (φ + m • ψ) +
          (Complex.exp ((θ : ℂ) * Complex.I) * m).re := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd; linarith
    simp only [mem_weylSimsDisk, mem_ofPred_eq]
    rw [show (Complex.exp ((θ : ℂ) * Complex.I) *
        ((complexQuasiDerivBasis₁Deriv p s a c + m * complexQuasiDerivBasis₂Deriv p s a c) *
          starRingEnd ℂ (complexQuasiDerivBasis₁ p s a c +
            m * complexQuasiDerivBasis₂ p s a c))).re =
        simsEnergyOn p q w θ K lam a c (φ + m • ψ) +
          (Complex.exp ((θ : ℂ) * Complex.I) * m).re from hre]
  have hdisk_ball : weylSimsDisk p q w θ lam a c =
      Metric.closedBall (weylSimsCenter p q w θ lam a c) (weylSimsRadius p q w θ lam a c) := by
    have heθ : Complex.exp ((θ : ℂ) * Complex.I) *
        starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      ring_nf; exact Complex.exp_zero
    have hW : φ c * ψ₁ c - φ₁ c * ψ c = 1 := by
      simpa only [TauCeti.scalarWronskian_apply] using
        scalarWronskian_complexQuasiDerivBasis hp (locallyIntegrableOn_sub_ofReal_mul hq hw_loc lam)
          hc_cl
    let E0 : ℝ := (Complex.exp ((θ : ℂ) * Complex.I) * (ψ₁ c * starRingEnd ℂ (ψ c))).re
    let B : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ψ₁ c * starRingEnd ℂ (φ c) +
      starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I) * φ₁ c) * ψ c
    let C : ℝ := (Complex.exp ((θ : ℂ) * Complex.I) * (φ₁ c * starRingEnd ℂ (φ c))).re
    have hE0_pos : 0 < E0 := by dsimp only [E0]; rw [hEψ_eq]; exact hEψ_pos
    have hcenter : weylSimsCenter p q w θ lam a c = -(starRingEnd ℂ B) / ((2 * E0 : ℝ) : ℂ) := by
      rw [weylSimsCenter_def]
    have hrad : weylSimsRadius p q w θ lam a c = (2 * E0)⁻¹ := by rw [weylSimsRadius_def]
    ext m
    obtain ⟨hquad, hdisc⟩ := weylSims_algebraic_identity (φ c) (φ₁ c) (ψ c) (ψ₁ c)
      (Complex.exp ((θ : ℂ) * Complex.I)) m heθ hW
    simp only [mem_weylSimsDisk, Metric.mem_closedBall, dist_eq_norm, hcenter, hrad]
    have hquad' : (Complex.exp ((θ : ℂ) * Complex.I) *
        ((φ₁ c + m * ψ₁ c) * starRingEnd ℂ (φ c + m * ψ c))).re =
        E0 * ‖m‖ ^ 2 + (B * m).re + C := hquad
    have hdisc' : ‖B‖ ^ 2 - 4 * E0 * C = 1 := hdisc
    have hE0_ne : E0 ≠ 0 := hE0_pos.ne'
    have hsq_eq : ‖m - -(starRingEnd ℂ B) / ((2 * E0 : ℝ) : ℂ)‖ ^ 2 =
        ‖m‖ ^ 2 + (B * m).re / E0 + ‖B‖ ^ 2 / (4 * E0 ^ 2) := by
      have h2E : (2 * E0 : ℝ) ≠ 0 := by linarith
      rw [neg_div, sub_neg_eq_add, Complex.sq_norm, Complex.normSq_apply]
      have hdiv_re : (starRingEnd ℂ B / ((2 * E0 : ℝ) : ℂ)).re = B.re / (2 * E0) := by
        rw [Complex.div_ofReal_re, Complex.conj_re]
      have hdiv_im : (starRingEnd ℂ B / ((2 * E0 : ℝ) : ℂ)).im = -B.im / (2 * E0) := by
        rw [Complex.div_ofReal_im, Complex.conj_im]
      simp only [Complex.add_re, Complex.add_im, hdiv_re, hdiv_im, Complex.sq_norm,
        Complex.normSq_apply, Complex.mul_re]
      field_simp [h2E]; ring
    have hiff : E0 * ‖m‖ ^ 2 + (B * m).re + C ≤ 0 ↔
        ‖m - -(starRingEnd ℂ B) / ((2 * E0 : ℝ) : ℂ)‖ ^ 2 ≤ ((2 * E0)⁻¹) ^ 2 := by
      rw [hsq_eq]
      have halg : ‖m‖ ^ 2 + (B * m).re / E0 + ‖B‖ ^ 2 / (4 * E0 ^ 2) - ((2 * E0)⁻¹) ^ 2 =
          (E0 * ‖m‖ ^ 2 + (B * m).re + C) / E0 := by
        have h4C : 4 * E0 * C = ‖B‖ ^ 2 - 1 := by linarith
        field_simp [hE0_ne]; nlinarith [h4C]
      constructor
      · intro hle
        have hdiv : (E0 * ‖m‖ ^ 2 + (B * m).re + C) / E0 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hle hE0_pos.le
        linarith
      · intro hle
        have hdiv : (E0 * ‖m‖ ^ 2 + (B * m).re + C) / E0 ≤ 0 := by linarith
        have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv hE0_pos.le
        rwa [div_mul_cancel₀ _ hE0_ne] at hmul
    rw [show (Complex.exp ((θ : ℂ) * Complex.I) *
        ((complexQuasiDerivBasis₁Deriv p s a c + m * complexQuasiDerivBasis₂Deriv p s a c) *
          starRingEnd ℂ (complexQuasiDerivBasis₁ p s a c +
            m * complexQuasiDerivBasis₂ p s a c))).re =
        E0 * ‖m‖ ^ 2 + (B * m).re + C from hquad', hiff]
    exact ⟨fun hsq ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq,
      fun hle ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle⟩
  exact ⟨hdisk_energy, hdisk_ball, hrad_eq, hrad_pos⟩

/-- Nesting of Weyl–Sims boundary disks and monotonicity of radii for `a < c₁ ≤ c₂ < b`. -/
theorem weylSimsDisk_antitone {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ} {θ : ℝ} {K lam : ℂ}
    {a c₁ c₂ : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hS : IsAdmissibleSeparatingPair p q w E θ K) (hlam : lam ∈ separatingHalfPlane θ K)
    (hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x)
    (hc₁ : c₁ ∈ sturmOpenInterval a b) (hc₂ : c₂ ∈ sturmOpenInterval a b) (hc : c₁ ≤ c₂) :
    weylSimsDisk p q w θ lam a c₂ ⊆ weylSimsDisk p q w θ lam a c₁ ∧
      weylSimsRadius p q w θ lam a c₂ ≤ weylSimsRadius p q w θ lam a c₁ := by
  let s : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam
  let φ := complexQuasiDerivBasis₁ p s a
  let ψ := complexQuasiDerivBasis₂ p s a
  have hc₁_cl := sturmOpenInterval_subset_sturmInterval a b hc₁
  have hc₂_cl := sturmOpenInterval_subset_sturmInterval a b hc₂
  obtain ⟨hE₁, _, hr₁, _⟩ := weylSimsDisk_eq_closedBall hp hp₀ hq hw_loc hS hlam hE_ae hw_pos hc₁
  obtain ⟨hE₂, _, hr₂, _⟩ := weylSimsDisk_eq_closedBall hp hp₀ hq hw_loc hS hlam hE_ae hw_pos hc₂
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [hE₂] at hm; rw [hE₁]
    have hym_sl := isComplexSLPairOn_basis_comb (lam := lam) (m := m) hp hq hw_loc
    have hmono := simsEnergyOn_mono_of_isComplexSLPairOn hym_sl hp₀ hw_loc hS hlam hE_ae hw_pos
      hc₁_cl hc₂_cl hc
    change simsEnergyOn p q w θ K lam a c₁ (φ + m • ψ) +
      (Complex.exp ((θ : ℂ) * Complex.I) * m).re ≤ 0
    change simsEnergyOn p q w θ K lam a c₂ (φ + m • ψ) +
      (Complex.exp ((θ : ℂ) * Complex.I) * m).re ≤ 0 at hm
    linarith
  · rw [hr₁, hr₂]
    have hE₁_pos := (simsEnergyOn_basis₂_pos hp hp₀ hq hw_loc hS hlam hE_ae hw_pos hc₁).1
    have hmono := simsEnergyOn_mono_of_isComplexSLPairOn
      (isComplexSLPairOn_basis₂ (lam := lam) hp hq hw_loc)
      hp₀ hw_loc hS hlam hE_ae hw_pos hc₁_cl hc₂_cl hc
    exact inv_anti₀ (by positivity) (by linarith)

/-- The limit Weyl–Sims disk `D_∞(λ)` is a nonempty compact closed Euclidean disk of radius
`r_∞(λ) ≥ 0`, and every `m ∈ D_∞(λ)` yields a solution `φ_λ + m ψ_λ` with finite Sims energy. -/
theorem weylSimsLimitDisk_nonempty_isCompact_and_energy {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ}
    {θ : ℝ} {K lam : ℂ} {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b)
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hS : IsAdmissibleSeparatingPair p q w E θ K) (hlam : lam ∈ separatingHalfPlane θ K)
    (hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x) :
    (weylSimsLimitDisk p q w θ lam a b).Nonempty ∧
      IsCompact (weylSimsLimitDisk p q w θ lam a b) ∧
      0 ≤ weylSimsLimitRadius p q w θ lam a b ∧
      (∃ m₀ : ℂ, weylSimsLimitDisk p q w θ lam a b =
        Metric.closedBall m₀ (weylSimsLimitRadius p q w θ lam a b)) ∧
      (∀ m ∈ weylSimsLimitDisk p q w θ lam a b,
        HasFiniteSimsEnergyOn p q w θ K a b
          (complexQuasiDerivBasis₁ p (fun x ↦ q x - (w x : ℂ) * lam) a +
            m • complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a)) := by
  let s : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam
  let φ := complexQuasiDerivBasis₁ p s a
  let ψ := complexQuasiDerivBasis₂ p s a
  obtain ⟨c, hc_mono, hc_mem, hc_tend⟩ := exists_seq_strictMono_tendsto_sturmEndpointFilter hab
  have hc_open : ∀ n, c n ∈ sturmOpenInterval a b := fun n ↦
    mem_sturmOpenInterval.mpr ⟨(hc_mem n).1, (mem_sturmInterval.mp (hc_mem n).2).2⟩
  have hD_ball : ∀ x ∈ sturmOpenInterval a b,
      weylSimsDisk p q w θ lam a x =
        Metric.closedBall (weylSimsCenter p q w θ lam a x) (weylSimsRadius p q w θ lam a x) ∧
      0 < weylSimsRadius p q w θ lam a x := fun x hx ↦
    let h := weylSimsDisk_eq_closedBall hp hp₀ hq hw_loc hS hlam hE_ae hw_pos hx
    ⟨h.2.1, h.2.2.2⟩
  have hD_eq_iInter : weylSimsLimitDisk p q w θ lam a b =
      ⋂ n : ℕ, weylSimsDisk p q w θ lam a (c n) := by
    refine Subset.antisymm
      (fun m hm ↦ mem_iInter.mpr fun n ↦ (mem_weylSimsLimitDisk.mp hm) (c n) (hc_open n))
      (fun m hm ↦ mem_weylSimsLimitDisk.mpr fun x hx ↦ ?_)
    obtain ⟨n, hn⟩ := (hc_tend.eventually
      (eventually_mem_sturmOpenInterval_sturmEndpointFilter (mem_sturmOpenInterval.mp hx).2)).exists
    exact (weylSimsDisk_antitone hp hp₀ hq hw_loc hS hlam hE_ae hw_pos hx (hc_open n)
      (mem_sturmOpenInterval.mp hn).1.le).1 (mem_iInter.mp hm n)
  have hD_anti : ∀ n, weylSimsDisk p q w θ lam a (c (n + 1)) ⊆
      weylSimsDisk p q w θ lam a (c n) := fun n ↦
    (weylSimsDisk_antitone hp hp₀ hq hw_loc hS hlam hE_ae hw_pos (hc_open n)
      (hc_open (n + 1)) (hc_mono (Nat.lt_succ_self n)).le).1
  have hD_nonempty_n : ∀ n, (weylSimsDisk p q w θ lam a (c n)).Nonempty := fun n ↦ by
    obtain ⟨hb, hr⟩ := hD_ball (c n) (hc_open n)
    rw [hb]; exact Metric.nonempty_closedBall.mpr hr.le
  have hD_closed_n : ∀ n, IsClosed (weylSimsDisk p q w θ lam a (c n)) := fun n ↦ by
    rw [(hD_ball (c n) (hc_open n)).1]; exact Metric.isClosed_closedBall
  have hD_compact_0 : IsCompact (weylSimsDisk p q w θ lam a (c 0)) := by
    rw [(hD_ball (c 0) (hc_open 0)).1]; exact isCompact_closedBall _ _
  have hne : (weylSimsLimitDisk p q w θ lam a b).Nonempty := by
    rw [hD_eq_iInter]
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ weylSimsDisk p q w θ lam a (c n)) hD_anti hD_nonempty_n hD_compact_0 hD_closed_n
  have hcomp : IsCompact (weylSimsLimitDisk p q w θ lam a b) := by
    rw [hD_eq_iInter]
    exact hD_compact_0.of_isClosed_subset (isClosed_iInter hD_closed_n) (iInter_subset _ 0)
  have hr_nonneg : 0 ≤ weylSimsLimitRadius p q w θ lam a b := by
    rw [weylSimsLimitRadius_def]
    have : Nonempty (sturmOpenInterval a b) := ⟨⟨c 0, hc_open 0⟩⟩
    exact Real.iInf_nonneg fun x ↦ (hD_ball x.1 x.2).2.le
  have hbdd_all : BddBelow (range fun x : sturmOpenInterval a b ↦
      weylSimsRadius p q w θ lam a x.1) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact (hD_ball x.1 x.2).2.le⟩
  have hr_tend : Tendsto (fun n ↦ weylSimsRadius p q w θ lam a (c n)) atTop
      (𝓝 (weylSimsLimitRadius p q w θ lam a b)) := by
    have hanti : Antitone (fun n ↦ weylSimsRadius p q w θ lam a (c n)) :=
      antitone_nat_of_succ_le fun n ↦
        (weylSimsDisk_antitone hp hp₀ hq hw_loc hS hlam hE_ae hw_pos (hc_open n)
          (hc_open (n + 1)) (hc_mono (Nat.lt_succ_self n)).le).2
    have hbdd : BddBelow (range fun n ↦ weylSimsRadius p q w θ lam a (c n)) :=
      ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ (hD_ball (c n) (hc_open n)).2.le⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    have heq_inf : (⨅ n, weylSimsRadius p q w θ lam a (c n)) =
        weylSimsLimitRadius p q w θ lam a b := by
      rw [weylSimsLimitRadius_def]
      have : Nonempty (sturmOpenInterval a b) := ⟨⟨c 0, hc_open 0⟩⟩
      refine le_antisymm (le_ciInf fun x ↦ ?_)
        (le_ciInf fun n ↦ ciInf_le hbdd_all ⟨c n, hc_open n⟩)
      obtain ⟨n, hn⟩ := (hc_tend.eventually
        (eventually_mem_sturmOpenInterval_sturmEndpointFilter
          (mem_sturmOpenInterval.mp x.2).2)).exists
      exact (ciInf_le hbdd n).trans
        (weylSimsDisk_antitone hp hp₀ hq hw_loc hS hlam hE_ae hw_pos x.2 (hc_open n)
          (mem_sturmOpenInterval.mp hn).1.le).2
    rwa [heq_inf] at hlim
  have hball_lim : ∃ m₀ : ℂ, weylSimsLimitDisk p q w θ lam a b =
      Metric.closedBall m₀ (weylSimsLimitRadius p q w θ lam a b) := by
    let z : ℕ → ℂ := fun n ↦ weylSimsCenter p q w θ lam a (c n)
    let r : ℕ → ℝ := fun n ↦ weylSimsRadius p q w θ lam a (c n)
    have hsub_dist : ∀ m n, m ≤ n → r n + dist (z n) (z m) ≤ r m := fun m n hmn ↦ by
      have hsub : Metric.closedBall (z n) (r n) ⊆ Metric.closedBall (z m) (r m) := by
        rw [← (hD_ball (c n) (hc_open n)).1, ← (hD_ball (c m) (hc_open m)).1]
        exact (weylSimsDisk_antitone hp hp₀ hq hw_loc hS hlam hE_ae hw_pos (hc_open m)
          (hc_open n) (hc_mono.monotone hmn)).1
      exact (TauCeti.closedBall_subset_closedBall_iff (hD_ball (c n) (hc_open n)).2.le).mp hsub
    have hcauchy : CauchySeq z := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr_tend) (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist_le : ∀ k, N ≤ k → dist (z k) (z N) < ε / 2 := fun k hk ↦ by
        have h1 := hsub_dist N k hk
        have h2 : r N - weylSimsLimitRadius p q w θ lam a b < ε / 2 := by
          have := hN N le_rfl; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
        have h3 : weylSimsLimitRadius p q w θ lam a b ≤ r k := by
          rw [weylSimsLimitRadius_def]
          have : Nonempty (sturmOpenInterval a b) := ⟨⟨c 0, hc_open 0⟩⟩
          exact ciInf_le hbdd_all ⟨c k, hc_open k⟩
        linarith
      calc dist (z m) (z n) ≤ dist (z m) (z N) + dist (z N) (z n) := dist_triangle _ _ _
        _ = dist (z m) (z N) + dist (z n) (z N) := by rw [dist_comm (z N) (z n)]
        _ < ε / 2 + ε / 2 := add_lt_add (hdist_le m hm) (hdist_le n hn)
        _ = ε := add_halves ε
    obtain ⟨m₀, hm₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨m₀, Subset.antisymm ?_ ?_⟩
    · intro m' hm'
      rw [hD_eq_iInter, mem_iInter] at hm'
      have hle_n : ∀ n, dist m' (z n) ≤ r n := fun n ↦ by
        have hwn := hm' n; rw [(hD_ball (c n) (hc_open n)).1, Metric.mem_closedBall] at hwn
        exact hwn
      have hdist_tend : Tendsto (fun n ↦ dist m' (z n)) atTop (𝓝 (dist m' m₀)) :=
        (tendsto_const_nhds (x := m')).dist hm₀
      exact Metric.mem_closedBall.mpr (le_of_tendsto_of_tendsto hdist_tend hr_tend
        (Eventually.of_forall hle_n))
    · intro m' hm'
      rw [Metric.mem_closedBall] at hm'
      rw [hD_eq_iInter, mem_iInter]
      intro m
      rw [(hD_ball (c m) (hc_open m)).1, Metric.mem_closedBall]
      have hlim_le : weylSimsLimitRadius p q w θ lam a b + dist m₀ (z m) ≤ r m := by
        have hsum_tend : Tendsto (fun n ↦ r n + dist (z n) (z m)) atTop
            (𝓝 (weylSimsLimitRadius p q w θ lam a b + dist m₀ (z m))) :=
          hr_tend.add (hm₀.dist (tendsto_const_nhds (x := z m)))
        exact le_of_tendsto hsum_tend
          (eventually_atTop.mpr ⟨m, fun n hn ↦ hsub_dist m n hn⟩)
      have htri : dist m' (z m) ≤ dist m' m₀ + dist m₀ (z m) := dist_triangle _ _ _
      linarith
  have henergy : ∀ m ∈ weylSimsLimitDisk p q w θ lam a b,
      HasFiniteSimsEnergyOn p q w θ K a b (φ + m • ψ) := by
    intro m hm
    have hym_sl := isComplexSLPairOn_basis_comb (lam := lam) (m := m) hp hq hw_loc
    have hS_ae := ae_re_nonneg_of_isAdmissibleSeparatingPair hS hE_ae hw_pos
    have hη : 0 < -(Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re :=
      neg_pos.mpr (mem_separatingHalfPlane.mp hlam)
    let M : ℝ := -(Complex.exp ((θ : ℂ) * Complex.I) * m).re
    have hbd_n : ∀ n, simsEnergyOn p q w θ K lam a (c n) (φ + m • ψ) ≤ M := fun n ↦ by
      have hmn := (mem_weylSimsLimitDisk.mp hm) (c n) (hc_open n)
      rw [(weylSimsDisk_eq_closedBall hp hp₀ hq hw_loc hS hlam hE_ae hw_pos (hc_open n)).1] at hmn
      change simsEnergyOn p q w θ K lam a (c n) (φ + m • ψ) +
        (Complex.exp ((θ : ℂ) * Complex.I) * m).re ≤ 0 at hmn
      linarith
    have hint_n : ∀ n,
        IntegrableOn
          (fun t ↦ (Complex.exp ((θ : ℂ) * Complex.I) * p t).re * ‖deriv (φ + m • ψ) t‖ ^ 2)
          (Icc a (c n)) volume ∧
        IntegrableOn
          (fun t ↦ (Complex.exp ((θ : ℂ) * Complex.I) * (q t - (w t : ℂ) * K)).re *
            ‖(φ + m • ψ) t‖ ^ 2)
          (Icc a (c n)) volume ∧
        IntegrableOn (fun t ↦ ‖(φ + m • ψ) t‖ ^ 2 * w t) (Icc a (c n)) volume := fun n ↦ by
      have h := intervalIntegrable_re_energy_terms (θ := θ) (K := K) hym_sl hp₀ hw_loc (hc_mem n).2
      have hac := (hc_mem n).1.le
      exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hac).mp h.1,
        (intervalIntegrable_iff_integrableOn_Icc_of_le hac).mp h.2.1,
        (intervalIntegrable_iff_integrableOn_Icc_of_le hac).mp h.2.2⟩
    have hnonneg_n : ∀ n,
        0 ≤ (∫ t in a..c n, (Complex.exp ((θ : ℂ) * Complex.I) * p t).re *
          ‖deriv (φ + m • ψ) t‖ ^ 2) ∧
        0 ≤ (∫ t in a..c n, (Complex.exp ((θ : ℂ) * Complex.I) * (q t - (w t : ℂ) * K)).re *
          ‖(φ + m • ψ) t‖ ^ 2) ∧
        0 ≤ (∫ t in a..c n, ‖(φ + m • ψ) t‖ ^ 2 * w t) := fun n ↦ by
      have hsub := Icc_subset_sturmInterval (hc_mem n).2
      refine ⟨intervalIntegral.integral_nonneg_of_ae_restrict (hc_mem n).1.le
          ((ae_restrict_of_ae_restrict_of_subset hsub hS_ae).mono fun t ht ↦
            mul_nonneg ht.1 (sq_nonneg _)),
        intervalIntegral.integral_nonneg_of_ae_restrict (hc_mem n).1.le
          ((ae_restrict_of_ae_restrict_of_subset hsub hS_ae).mono fun t ht ↦
            mul_nonneg ht.2 (sq_nonneg _)),
        intervalIntegral.integral_nonneg_of_ae_restrict (hc_mem n).1.le
          ((ae_restrict_of_ae_restrict_of_subset hsub hw_pos).mono fun t ht ↦
            mul_nonneg (sq_nonneg _) ht.le)⟩
    refine hasFiniteSimsEnergyOn_iff.mpr
      ⟨(isComplexSLPairOn_iff.mp hym_sl).locallyAbsolutelyContinuousOn_fst, ?_, ?_, ?_⟩
    · refine (integrableOn_sturmInterval_iff_bddAbove_intervalIntegral (fun n ↦ (hc_mem n).2)
        hc_tend (hS_ae.mono fun t ht ↦ mul_nonneg ht.1 (sq_nonneg _))
        (fun n ↦ (hint_n n).1)).mpr ⟨M, fun _ ⟨n, hn⟩ ↦ ?_⟩
      rw [← hn]; have h1 := hbd_n n; rw [simsEnergyOn_def] at h1
      have h2 := hnonneg_n n; nlinarith
    · refine (integrableOn_sturmInterval_iff_bddAbove_intervalIntegral (fun n ↦ (hc_mem n).2)
        hc_tend (hS_ae.mono fun t ht ↦ mul_nonneg ht.2 (sq_nonneg _))
        (fun n ↦ (hint_n n).2.1)).mpr ⟨M, fun _ ⟨n, hn⟩ ↦ ?_⟩
      rw [← hn]; have h1 := hbd_n n; rw [simsEnergyOn_def] at h1
      have h2 := hnonneg_n n; nlinarith
    · refine (memWeightedL2On_iff_bddAbove_intervalIntegral (fun n ↦ (hc_mem n).2)
        hc_tend (hw_pos.mono fun _ h ↦ h.le) (fun n ↦ (hint_n n).2.2)).mpr
        ⟨M / (-(Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re), fun _ ⟨n, hn⟩ ↦ ?_⟩
      rw [← hn]; have h1 := hbd_n n; rw [simsEnergyOn_def] at h1
      have h2 := hnonneg_n n
      exact (le_div_iff₀' hη).mpr (by nlinarith)
  exact ⟨hne, hcomp, hr_nonneg, hball_lim, henergy⟩

end Nesting

end ODE

end
