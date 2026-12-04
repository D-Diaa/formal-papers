/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P1.ModulatedGroup
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P1.ExpSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P1.PolygenicPeriodization
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Bases in the Presence of Multiplicity on Modulated LCA Groups (Section 4.6.1, Part 1)

This module assembles the canonical infrastructure for Section 4.6.1
(*Bases in the presence of multiplicity*, part 1/3) on a second-countable
$\mathbb{R}_{>0}$-modulated locally compact abelian group $(G, |\cdot|_G)$:

1. **Modulated LCA group structure, Haar splitting, character parametrization, and compact-subgroup
   annihilator containment** (re-exported from `ModulatedGroup`):
   - `ModulatedGroup.Modulated`: continuous proper surjective modulus `|·|_G : G →ₜ* ℝ≥0ˣ` and
     continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* G`.
   - `ModulatedGroup.Modulated.splitEquiv`, `ModulatedGroup.Modulated.splitHaarMeasure`,
     `ModulatedGroup.Modulated.integral_splitHaarMeasure`: product isomorphism `G ≃ₜ* G¹ × ℝ≥0ˣ`
     and product Haar measure `μ = μ₁ ⊗ (dt/t)`.
   - `ModulatedGroup.existsUnique_posReal_character`, `ModulatedGroup.Modulated.charLogFreq`,
     `ModulatedGroup.Modulated.charGammaPhase`, `ModulatedGroup.Modulated.orthFiber`,
     `ModulatedGroup.Modulated.orthFiberParam_bijOn`: unique character parametrization
     `χ(τ(t)) = t^{i x_0(χ)}`, `χ(γ) = |γ|_G^{i t_0(χ, γ)}`, and explicit bijective
     `ℤ`-parametrization of `(γ^ℤ)^⊥_χ`.
   - `ModulatedGroup.Modulated.countable_pontryaginDual_unitSubgroup`,
     `ModulatedGroup.Modulated.exists_compactSubgroup_orthFiber_subset`: countability of `Ĝ¹`
     and compact subgroup `k ≤ G¹` with finitely generated `k^⊥` satisfying
     `(γ^ℤ)^⊥_χ ⊆ (γ^ℤ · k)^⊥`.
2. **Hardy–Sobolev weights and exponentially decaying isotypic Schwartz spaces `SE(G)(ω)`**
   (re-exported from `ExpSchwartz`):
   - `ModulatedGroup.hardySobolevWeight`, `ModulatedGroup.hardySobolevSmoothWeight`,
     `ModulatedGroup.hardySobolevWeight_le_smooth_le_two_mul`, `ModulatedGroup.HardySobolevSpace`.
   - `ModulatedGroup.ExpSchwartzReal`, `ModulatedGroup.ExpSchwartzIsotypic`,
     `ModulatedGroup.ExpSchwartzIsotypic.momentFunctional`.
3. **Polygenic multiplicity spectra, rational commensurability, and moment annihilation**
   (re-exported from `PolygenicPeriodization`):
   - `ModulatedGroup.polygenicSpectrum`, `ModulatedGroup.polygenicMultiplicity`,
     `ModulatedGroup.fiberIndex`, `ModulatedGroup.countable_polygenicSpectrum`.
   - `ModulatedGroup.rpow_rat_of_log_eq_rat_mul_log`,
     `ModulatedGroup.div_eq_rpow_sub_of_log_commensurable`,
     `ModulatedGroup.exists_uniform_separation_shifted_lattices`,
     `ModulatedGroup.exists_uniform_separation_polygenicSpectrum`.
   - `ModulatedGroup.polygenicDiffCLM`, `ModulatedGroup.momentFunctional_polygenicDiffCLM_eq_zero`,
     `ModulatedGroup.momentFunctional_polygenicDiffList_at_multiplicity`,
     `ModulatedGroup.MomentIndex`, `ModulatedGroup.momentFunctionalFamily`,
     `ModulatedGroup.momentFunctionalFamily_eq_zero_on_closure`.
4. **Gaussian Fourier-moment non-vanishing, linear independence of `E_S(χ|_{G¹})`, and
   concrete non-vacuity witnesses on `ℝ≥0ˣ × Circle`**:
   - `ModulatedGroup.ExpSchwartzReal.momentCLM_zero_gaussian`: exact evaluation
     `∫_ℝ exp(-x^2) exp(i ω x) dx = √π * exp(-ω^2 / 4) ≠ 0`.
   - `ModulatedGroup.ExpSchwartzReal.linearIndependent_momentCLM`: for all distinct pairs
     `(ω, m) : ℝ × ℕ`, the continuous moment functionals
     `momentCLM ω m : StrongDual ℂ ExpSchwartzReal` are linearly independent over `ℂ`
     (proved via shifted Gaussian test functions and iterated finite-difference elimination).
   - `ModulatedGroup.linearIndependent_momentFunctionalFamily`,
     `ModulatedGroup.quotientMomentFunctional`,
     `ModulatedGroup.linearIndependent_quotientMomentFunctional`: whenever `0 < μ₁.real Set.univ`,
     the countable dual family `E_S(χ|_{G¹}) = {D_{ξ, m} : ξ ∈ U_{G, S}(χ), 0 ≤ m < N(ξ)}`
     in `SE(G)(χ|_{G¹})'` is `ℂ`-linearly independent, vanishes on `closure(Δ_S(SE(G)(χ|_{G¹})))`,
     and descends to a linearly independent family of continuous linear functionals on the
     subquotient `SE(G)(χ|_{G¹}) ⧸ closure(Δ_S(SE(G)(χ|_{G¹})))`.
   - `ModulatedGroup.posRealCircle_multiplicity_witness`: concrete non-vacuity witness on
     `G = ℝ≥0ˣ × Circle` with `S = ((2, 1), (4, 1))`, demonstrating multiplicity `N(1) = 2`,
     uniform frequency separation, and nonzero leading factor at `m = 2 = N(1)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace ModulatedGroup

/-! ### 1. Exact Gaussian Fourier-moment evaluation and linear independence on `SE(ℝ)` -/

section GaussianMoments

/-- Exact evaluation of the 0-th exponential moment of the Gaussian `x ↦ exp(-x^2)`:
`momentCLM ω 0 gaussian = (π : ℂ)^(1/2) * exp (-ω^2 / 4)`. -/
theorem ExpSchwartzReal.momentCLM_zero_gaussian (ω : ℝ) :
    ExpSchwartzReal.momentCLM ω 0 ExpSchwartzReal.gaussian =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-((ω : ℂ) ^ 2) / 4) := by
  rw [ExpSchwartzReal.momentCLM_apply]
  have hfn :
      (fun x : ℝ ↦ ExpSchwartzReal.gaussian x *
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ 0) =
      fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2) := by
    ext x
    simp [ExpSchwartzReal.gaussian_apply, mul_comm]
  rw [hfn]
  have h1 : (0 : ℝ) < (1 : ℂ).re := by norm_num
  have h := fourierIntegral_gaussian h1 (ω : ℂ)
  simpa using h

theorem ExpSchwartzReal.momentCLM_zero_gaussian_ne_zero (ω : ℝ) :
    ExpSchwartzReal.momentCLM ω 0 ExpSchwartzReal.gaussian ≠ 0 := by
  rw [ExpSchwartzReal.momentCLM_zero_gaussian]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [Ne, Complex.cpow_eq_zero_iff]
  rintro ⟨hpi, -⟩
  exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi)

/-- Gaussian test family `g_t(x) = exp(-(x - t)^2)` obtained by translating `gaussian`. -/
def ExpSchwartzReal.shiftedGaussian (t : ℝ) : ExpSchwartzReal :=
  ExpSchwartzReal.translate (-t) ExpSchwartzReal.gaussian

@[simp]
theorem ExpSchwartzReal.shiftedGaussian_apply (t x : ℝ) :
    ExpSchwartzReal.shiftedGaussian t x = Complex.exp (-((x - t : ℝ) : ℂ) ^ 2) := by
  simp [shiftedGaussian, translate_apply, sub_eq_add_neg]

/-- Exact evaluation of `momentCLM ω m (shiftedGaussian t)`:
it equals `exp(i ω t) * P_{ω, m}(t)` where `P_{ω, m}(t)` is a polynomial in `t` of exact degree `m`
with nonzero leading coefficient `momentCLM ω 0 gaussian = √π * exp(-ω^2 / 4)`. -/
theorem ExpSchwartzReal.momentCLM_shiftedGaussian (ω t : ℝ) (m : ℕ) :
    ExpSchwartzReal.momentCLM ω m (ExpSchwartzReal.shiftedGaussian t) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℕ) : ℂ) * (t : ℂ) ^ (m - j) *
            ExpSchwartzReal.momentCLM ω j ExpSchwartzReal.gaussian := by
  rw [ExpSchwartzReal.shiftedGaussian, momentCLM_translate]
  simp only [Complex.ofReal_neg, mul_neg, neg_neg]

private theorem sum_range_ite_lt_mul (d m : ℕ) (hm_le : m ≤ d + 1) (f : ℕ → ℂ) (g : ℕ → ℂ) :
    ∑ j ∈ Finset.range (d + 1), (if j < m then f j else 0) * g j =
      ∑ j ∈ Finset.range m, f j * g j := by
  have h1 : ∑ j ∈ Finset.range (d + 1), (if j < m then f j else 0) * g j =
      ∑ j ∈ Finset.range (d + 1), if j < m then f j * g j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j < m
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj, zero_mul]
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **Helper lemma: linear independence of functions `t ↦ exp(i ω t) * t^m` on `ℝ`**.
If a finite complex linear combination of `t ↦ exp(i ω_k t) * P_k(t)` (with distinct real
frequencies `ω_k` and polynomials `P_k`) vanishes for all `t : ℝ`, then every coefficient
`P ω m` vanishes. -/
private theorem exp_poly_sum_eq_zero_imp
    {s : Finset ℝ} (P : ℝ → ℕ → ℂ) (deg : ℝ → ℕ)
    (hzero : ∀ t : ℝ,
      ∑ ω ∈ s, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (∑ m ∈ Finset.range (deg ω + 1), P ω m * (t : ℂ) ^ m) = 0) :
    ∀ ω ∈ s, ∀ m ∈ Finset.range (deg ω + 1), P ω m = 0 := by
  classical
  induction hn : s.card generalizing s P deg with
  | zero =>
    intro ω hω
    have hempty : s = ∅ := Finset.card_eq_zero.mp hn
    subst hempty
    exact False.elim (Finset.notMem_empty ω hω)
  | succ n ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨ω₀, hω₀⟩ := hne
    let s' : Finset ℝ := s.erase ω₀
    have hs'_card : s'.card = n := by
      rw [Finset.card_erase_of_mem hω₀, hn]
      simp
    have hex_h : ∃ h : ℝ, 0 < h ∧ ∀ ω ∈ s',
        Complex.exp (Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (h : ℂ)) ≠ 1 := by
      by_cases hs'_empty : s' = ∅
      · exact ⟨1, one_pos, fun ω hω ↦ by simp [hs'_empty] at hω⟩
      · have hs'_ne : s'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs'_empty
        let Mmax : ℝ := s'.sup' hs'_ne fun ω ↦ |ω - ω₀|
        have hMmax_pos : 0 < Mmax := by
          obtain ⟨ω₁, hω₁⟩ := hs'_ne
          have hne₁ : ω₁ ≠ ω₀ := (Finset.mem_erase.mp hω₁).1
          have hpos₁ : 0 < |ω₁ - ω₀| := abs_pos.mpr (sub_ne_zero.mpr hne₁)
          exact hpos₁.trans_le (Finset.le_sup' (fun ω ↦ |ω - ω₀|) hω₁)
        let h : ℝ := Real.pi / (2 * Mmax)
        have hh_pos : 0 < h := div_pos Real.pi_pos (by positivity)
        refine ⟨h, hh_pos, fun ω hω heq ↦ ?_⟩
        have hne_ω : ω ≠ ω₀ := (Finset.mem_erase.mp hω).1
        have hle_M : |ω - ω₀| ≤ Mmax := Finset.le_sup' (fun ω ↦ |ω - ω₀|) hω
        have harg : Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (h : ℂ) =
            (((ω - ω₀) * h : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg] at heq
        have hcirc : Circle.exp ((ω - ω₀) * h) = 1 :=
          Circle.ext (by simpa [Circle.coe_exp] using heq)
        obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hcirc
        have hk_ne : k ≠ 0 := by
          intro hk0
          rw [hk0, Int.cast_zero, zero_mul] at hk
          rcases mul_eq_zero.mp hk with hsub | hh0
          · exact hne_ω (sub_eq_zero.mp hsub)
          · exact hh_pos.ne' hh0
        have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
          exact_mod_cast this
        have hbound : |(ω - ω₀) * h| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos hh_pos]
          calc
            |ω - ω₀| * (Real.pi / (2 * Mmax)) ≤ Mmax * (Real.pi / (2 * Mmax)) := by gcongr
            _ = Real.pi / 2 := by field_simp [hMmax_pos.ne']
        have hlow : 2 * Real.pi ≤ |(ω - ω₀) * h| := by
          rw [hk, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
          nlinarith [Real.pi_pos]
        linarith [Real.pi_pos]
    obtain ⟨h, _, hh_ne⟩ := hex_h
    let Δ : ℕ → (ℝ → ℂ) → (ℝ → ℂ) := fun k ↦
      Nat.rec (fun F ↦ F) (fun _ prev F t ↦ prev F (t + h) - prev F t) k
    have hΔ_zero : ∀ k (F : ℝ → ℂ), (∀ t, F t = 0) → ∀ t, Δ k F t = 0 := fun k F hF ↦ by
      induction k with
      | zero => exact hF
      | succ k ihk =>
        intro t
        change Δ k F (t + h) - Δ k F t = 0
        rw [ihk (t + h), ihk t, sub_self]
    have hΔ_sum : ∀ (u : Finset ℝ) (k : ℕ) (f : ℝ → ℝ → ℂ) (t : ℝ),
        Δ k (fun x ↦ ∑ i ∈ u, f i x) t = ∑ i ∈ u, Δ k (f i) t := by
      intro u k
      induction k with
      | zero => intro f t; rfl
      | succ k ihk =>
        intro f t
        change Δ k (fun x ↦ ∑ i ∈ u, f i x) (t + h) - Δ k (fun x ↦ ∑ i ∈ u, f i x) t = _
        rw [ihk f (t + h), ihk f t, ← Finset.sum_sub_distrib]
    have hΔ_poly_kill : ∀ (d : ℕ) (c : ℕ → ℂ) (t : ℝ),
        Δ (d + 1) (fun x : ℝ ↦ ∑ m ∈ Finset.range (d + 1), c m * (x : ℂ) ^ m) t = 0 := by
      intro d
      induction d with
      | zero =>
        intro c t
        change (∑ m ∈ Finset.range 1, c m * ((t + h : ℝ) : ℂ) ^ m) -
            (∑ m ∈ Finset.range 1, c m * (t : ℂ) ^ m) = 0
        simp
      | succ d ihd =>
        intro c t
        have hstep : ∀ x : ℝ,
            (∑ m ∈ Finset.range (d + 2), c m * ((x + h : ℝ) : ℂ) ^ m) -
              (∑ m ∈ Finset.range (d + 2), c m * (x : ℂ) ^ m) =
            ∑ j ∈ Finset.range (d + 1),
              (∑ m ∈ Finset.range (d + 2),
                if j < m then c m * ((m.choose j : ℕ) : ℂ) * (h : ℂ) ^ (m - j) else 0) *
                (x : ℂ) ^ j := fun x ↦ by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ m ∈ Finset.range (d + 2),
              c m * ((x + h : ℝ) : ℂ) ^ m - c m * (x : ℂ) ^ m =
              ∑ j ∈ Finset.range (d + 1),
                (if j < m then c m * ((m.choose j : ℕ) : ℂ) * (h : ℂ) ^ (m - j) else 0) *
                  (x : ℂ) ^ j := fun m hm ↦ by
            have hm_le : m ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hexp : ((x + h : ℝ) : ℂ) ^ m - (x : ℂ) ^ m =
                ∑ j ∈ Finset.range m,
                  (x : ℂ) ^ j * (h : ℂ) ^ (m - j) * ((m.choose j : ℕ) : ℂ) := by
              rw [Complex.ofReal_add, add_pow, Finset.sum_range_succ, Nat.choose_self,
                Nat.sub_self, pow_zero, Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
            rw [← mul_sub, hexp, Finset.mul_sum,
              sum_range_ite_lt_mul d m hm_le
                (fun j ↦ c m * ((m.choose j : ℕ) : ℂ) * (h : ℂ) ^ (m - j))
                (fun j ↦ (x : ℂ) ^ j)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          calc
            ∑ m ∈ Finset.range (d + 2), (c m * ((x + h : ℝ) : ℂ) ^ m - c m * (x : ℂ) ^ m)
                = ∑ m ∈ Finset.range (d + 2), ∑ j ∈ Finset.range (d + 1),
                    (if j < m then c m * ((m.choose j : ℕ) : ℂ) * (h : ℂ) ^ (m - j) else 0) *
                      (x : ℂ) ^ j := Finset.sum_congr rfl hterm
            _ = ∑ j ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 2),
                    (if j < m then c m * ((m.choose j : ℕ) : ℂ) * (h : ℂ) ^ (m - j) else 0) *
                      (x : ℂ) ^ j := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
        have hΔ_succ_right : ∀ k (F : ℝ → ℂ) (x : ℝ),
            Δ (k + 1) F x = Δ k (fun y ↦ F (y + h) - F y) x := by
          intro k
          induction k with
          | zero => intro F x; rfl
          | succ k ihk =>
            intro F x
            change Δ (k + 1) F (x + h) - Δ (k + 1) F x =
              Δ k (fun y ↦ F (y + h) - F y) (x + h) - Δ k (fun y ↦ F (y + h) - F y) x
            rw [ihk F (x + h), ihk F x]
        rw [hΔ_succ_right (d + 1)]
        have hfn_eq : (fun y : ℝ ↦
            (∑ m ∈ Finset.range (d + 2), c m * ((y + h : ℝ) : ℂ) ^ m) -
              (∑ m ∈ Finset.range (d + 2), c m * (y : ℂ) ^ m)) =
            fun y : ℝ ↦ ∑ j ∈ Finset.range (d + 1),
              (∑ m ∈ Finset.range (d + 2),
                if j < m then c m * ((m.choose j : ℕ) : ℂ) * (h : ℂ) ^ (m - j) else 0) *
                (y : ℂ) ^ j := funext hstep
        rw [hfn_eq]
        exact ihd _ t
    have hΔ_exp_poly : ∀ (α : ℝ) (k : ℕ) (d : ℕ) (c : ℕ → ℂ),
        ∃ c' : ℕ → ℂ,
          (∀ t : ℝ, Δ k (fun x : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) *
              ∑ m ∈ Finset.range (d + 1), c m * (x : ℂ) ^ m) t =
            Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) *
              ∑ m ∈ Finset.range (d + 1), c' m * (t : ℂ) ^ m) ∧
          (∀ (H0 : ∀ m ∈ Finset.range (d + 1), c' m = 0),
            Complex.exp (Complex.I * (α : ℂ) * (h : ℂ)) ≠ 1 →
            ∀ m ∈ Finset.range (d + 1), c m = 0) := by
      intro α k
      induction k with
      | zero =>
        intro d c
        exact ⟨c, fun _ ↦ rfl, fun H0 _ ↦ H0⟩
      | succ k ihk =>
        intro d c
        obtain ⟨c1, hc1_eq, hc1_inj⟩ := ihk d c
        let z : ℂ := Complex.exp (Complex.I * (α : ℂ) * (h : ℂ))
        let c2 : ℕ → ℂ := fun j ↦
          (z - 1) * c1 j +
            z * ∑ m ∈ Finset.range (d + 1),
              if j < m then c1 m * ((m.choose j : ℕ) : ℂ) * (h : ℂ) ^ (m - j) else 0
        refine ⟨c2, fun t ↦ ?_, fun H2 hz ↦ ?_⟩
        · change Δ k (fun x : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) *
              ∑ m ∈ Finset.range (d + 1), c m * (x : ℂ) ^ m) (t + h) -
            Δ k (fun x : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) *
              ∑ m ∈ Finset.range (d + 1), c m * (x : ℂ) ^ m) t = _
          rw [hc1_eq (t + h), hc1_eq t]
          have hexp_shift : Complex.exp (Complex.I * (α : ℂ) * ((t + h : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) * z := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          rw [hexp_shift, mul_assoc, ← mul_sub]
          congr 1
          have hexpand : ∀ m ∈ Finset.range (d + 1),
              c1 m * ((t + h : ℝ) : ℂ) ^ m =
              c1 m * (t : ℂ) ^ m +
              ∑ j ∈ Finset.range (d + 1),
                (if j < m then c1 m * ((m.choose j : ℕ) : ℂ) * (h : ℂ) ^ (m - j) else 0) *
                  (t : ℂ) ^ j := fun m hm ↦ by
            have hm_le : m ≤ d + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans
              (Nat.le_succ d)
            rw [Complex.ofReal_add, add_pow, Finset.sum_range_succ, Nat.choose_self,
              Nat.sub_self, pow_zero, Nat.cast_one, mul_one, mul_one, mul_add, add_comm,
              Finset.mul_sum,
              sum_range_ite_lt_mul d m hm_le
                (fun j ↦ c1 m * ((m.choose j : ℕ) : ℂ) * (h : ℂ) ^ (m - j))
                (fun j ↦ (t : ℂ) ^ j)]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          calc
            z * (∑ m ∈ Finset.range (d + 1), c1 m * ((t + h : ℝ) : ℂ) ^ m) -
                ∑ m ∈ Finset.range (d + 1), c1 m * (t : ℂ) ^ m
                = z * (∑ m ∈ Finset.range (d + 1), (c1 m * (t : ℂ) ^ m +
                    ∑ j ∈ Finset.range (d + 1),
                      (if j < m then c1 m * ((m.choose j : ℕ) : ℂ) * (h : ℂ) ^ (m - j) else 0) *
                        (t : ℂ) ^ j)) -
                  ∑ m ∈ Finset.range (d + 1), c1 m * (t : ℂ) ^ m := by
                  rw [Finset.sum_congr rfl hexpand]
            _ = z * (∑ m ∈ Finset.range (d + 1), c1 m * (t : ℂ) ^ m) +
                  z * (∑ m ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
                    (if j < m then c1 m * ((m.choose j : ℕ) : ℂ) * (h : ℂ) ^ (m - j) else 0) *
                      (t : ℂ) ^ j) -
                  ∑ m ∈ Finset.range (d + 1), c1 m * (t : ℂ) ^ m := by
                  rw [Finset.sum_add_distrib, mul_add]
            _ = (z - 1) * (∑ j ∈ Finset.range (d + 1), c1 j * (t : ℂ) ^ j) +
                  z * (∑ j ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1),
                    (if j < m then c1 m * ((m.choose j : ℕ) : ℂ) * (h : ℂ) ^ (m - j) else 0) *
                      (t : ℂ) ^ j) := by
                  rw [Finset.sum_comm]
                  ring
            _ = ∑ j ∈ Finset.range (d + 1), c2 j * (t : ℂ) ^ j := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp only [c2, add_mul, ← Finset.sum_mul]
                  ring
        · have hc1_zero : ∀ j ∈ Finset.range (d + 1), c1 j = 0 := by
            have hback : ∀ r : ℕ, r ≤ d → c1 (d - r) = 0 := by
              intro r
              induction r using Nat.strong_induction_on with
              | ind r ihr =>
                intro hr
                have hmem : d - r ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
                have h2 := H2 (d - r) hmem
                have hsum0 : ∑ m ∈ Finset.range (d + 1),
                    (if d - r < m then c1 m * ((m.choose (d - r) : ℕ) : ℂ) *
                      (h : ℂ) ^ (m - (d - r)) else 0) = 0 := by
                  refine Finset.sum_eq_zero fun m hm ↦ ?_
                  by_cases hlt : d - r < m
                  · rw [ite_eq_left hlt]
                    have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                    have hr' : d - m < r := by omega
                    have hm_eq : d - (d - m) = m := by omega
                    have hc1m : c1 m = 0 := hm_eq ▸ ihr (d - m) hr' (by omega)
                    rw [hc1m, zero_mul, zero_mul]
                  · rw [ite_eq_right hlt]
                simp only [c2, hsum0, mul_zero, add_zero] at h2
                exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hz)
            intro j hj
            have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hsub : d - (d - j) = j := by omega
            exact hsub ▸ hback (d - j) (by omega)
          exact hc1_inj hc1_zero hz
    have hmul_zero : ∀ t : ℝ,
        ∑ ω ∈ s, Complex.exp (Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (t : ℂ)) *
          (∑ m ∈ Finset.range (deg ω + 1), P ω m * (t : ℂ) ^ m) = 0 := fun t ↦ by
      have h0 := congrArg (fun z : ℂ ↦ Complex.exp (-(Complex.I * (ω₀ : ℂ) * (t : ℂ))) * z)
        (hzero t)
      rw [mul_zero, Finset.mul_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    let P' : ℝ → ℕ → ℂ := fun ω ↦
      (hΔ_exp_poly (ω - ω₀) (deg ω₀ + 1) (deg ω) (P ω)).choose
    have hP'_eq : ∀ ω t,
        Δ (deg ω₀ + 1) (fun x : ℝ ↦ Complex.exp (Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (x : ℂ)) *
          ∑ m ∈ Finset.range (deg ω + 1), P ω m * (x : ℂ) ^ m) t =
        Complex.exp (Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (t : ℂ)) *
          ∑ m ∈ Finset.range (deg ω + 1), P' ω m * (t : ℂ) ^ m := fun ω ↦
      (hΔ_exp_poly (ω - ω₀) (deg ω₀ + 1) (deg ω) (P ω)).choose_spec.1
    have hP'_inj : ∀ ω, (∀ m ∈ Finset.range (deg ω + 1), P' ω m = 0) →
        Complex.exp (Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (h : ℂ)) ≠ 1 →
        ∀ m ∈ Finset.range (deg ω + 1), P ω m = 0 := fun ω ↦
      (hΔ_exp_poly (ω - ω₀) (deg ω₀ + 1) (deg ω) (P ω)).choose_spec.2
    have hs'_zero : ∀ t : ℝ,
        ∑ ω ∈ s', Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          (∑ m ∈ Finset.range (deg ω + 1), P' ω m * (t : ℂ) ^ m) = 0 := fun t ↦ by
      have hΔ0 := hΔ_zero (deg ω₀ + 1) _ hmul_zero t
      have hΔ0_sum := hΔ_sum s (deg ω₀ + 1)
        (fun ω x ↦ Complex.exp (Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (x : ℂ)) *
          ∑ m ∈ Finset.range (deg ω + 1), P ω m * (x : ℂ) ^ m) t
      rw [hΔ0_sum, ← Finset.add_sum_erase s _ hω₀] at hΔ0
      have hω₀_kill :
          Δ (deg ω₀ + 1) (fun x : ℝ ↦ Complex.exp (Complex.I * ((ω₀ - ω₀ : ℝ) : ℂ) * (x : ℂ)) *
            ∑ m ∈ Finset.range (deg ω₀ + 1), P ω₀ m * (x : ℂ) ^ m) t = 0 := by
        simpa [sub_self] using hΔ_poly_kill (deg ω₀) (P ω₀) t
      rw [hω₀_kill, zero_add] at hΔ0
      have hΔ0' : ∑ ω ∈ s', Complex.exp (Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (t : ℂ)) *
          (∑ m ∈ Finset.range (deg ω + 1), P' ω m * (t : ℂ) ^ m) = 0 := by
        rw [← hΔ0]
        exact Finset.sum_congr rfl fun ω _ ↦ (hP'_eq ω t).symm
      have hback := congrArg (fun z : ℂ ↦ Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) * z) hΔ0'
      rw [mul_zero, Finset.mul_sum] at hback
      rw [← hback]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hP'_zero := ih P' deg hs'_zero hs'_card
    have hP_erase : ∀ ω ∈ s', ∀ m ∈ Finset.range (deg ω + 1), P ω m = 0 :=
      fun ω hω ↦ hP'_inj ω (hP'_zero ω hω) (hh_ne ω hω)
    have hP_ω₀_poly : ∀ t : ℝ, ∑ m ∈ Finset.range (deg ω₀ + 1), P ω₀ m * (t : ℂ) ^ m = 0 :=
      fun t ↦ by
        have ht := hzero t
        rw [← Finset.add_sum_erase s _ hω₀] at ht
        have hrest : ∑ ω ∈ s', Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
            (∑ m ∈ Finset.range (deg ω + 1), P ω m * (t : ℂ) ^ m) = 0 := by
          refine Finset.sum_eq_zero fun ω hω ↦ ?_
          have hinner : ∑ m ∈ Finset.range (deg ω + 1), P ω m * (t : ℂ) ^ m = 0 :=
            Finset.sum_eq_zero fun m hm ↦ by rw [hP_erase ω hω m hm, zero_mul]
          rw [hinner, mul_zero]
        rw [hrest, add_zero] at ht
        exact (mul_eq_zero.mp ht).resolve_left (Complex.exp_ne_zero _)
    have hP_ω₀ : ∀ m ∈ Finset.range (deg ω₀ + 1), P ω₀ m = 0 := by
      have hkill : ∀ (d : ℕ) (c : ℕ → ℂ),
          (∀ t : ℝ, ∑ m ∈ Finset.range (d + 1), c m * (t : ℂ) ^ m = 0) →
          ∀ m ∈ Finset.range (d + 1), c m = 0 := by
        intro d
        induction d with
        | zero =>
          intro c hc m hm
          have hm0 : m = 0 := by have := Finset.mem_range.mp hm; omega
          subst hm0
          simpa using hc 0
        | succ d ihd =>
          intro c hc
          have hc0 : c 0 = 0 := by
            have h0 := hc 0
            rw [Finset.sum_range_succ'] at h0
            have hsum0 : ∑ k ∈ Finset.range (d + 1), c (k + 1) * ((0 : ℝ) : ℂ) ^ (k + 1) = 0 :=
              Finset.sum_eq_zero fun k _ ↦ by
                rw [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k), mul_zero]
            rw [hsum0, zero_add, pow_zero, mul_one] at h0
            exact h0
          have hne_zero : ∀ y : ℝ, y ≠ 0 →
              ∑ m ∈ Finset.range (d + 1), c (m + 1) * (y : ℂ) ^ m = 0 := fun y hy ↦ by
            have hyc := hc y
            rw [Finset.sum_range_succ', hc0, zero_mul, add_zero] at hyc
            have hfac : ∑ m ∈ Finset.range (d + 1), c (m + 1) * (y : ℂ) ^ (m + 1) =
                (y : ℂ) * ∑ m ∈ Finset.range (d + 1), c (m + 1) * (y : ℂ) ^ m := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [pow_succ]; ring
            rw [hfac] at hyc
            exact (mul_eq_zero.mp hyc).resolve_left (Complex.ofReal_ne_zero.mpr hy)
          have hshift : ∀ t : ℝ, ∑ m ∈ Finset.range (d + 1), c (m + 1) * (t : ℂ) ^ m = 0 := by
            intro t
            by_cases ht0 : t = 0
            · subst ht0
              have hcont : Continuous (fun y : ℝ ↦
                  ∑ m ∈ Finset.range (d + 1), c (m + 1) * (y : ℂ) ^ m) := by
                fun_prop
              have htend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat
              have hlim := (hcont.tendsto 0).comp htend
              have hconst : ((fun y : ℝ ↦
                  ∑ m ∈ Finset.range (d + 1), c (m + 1) * (y : ℂ) ^ m) ∘
                  (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))) = fun _ ↦ 0 := by
                ext k
                exact hne_zero ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
              have hlim0 : Tendsto ((fun y : ℝ ↦
                  ∑ m ∈ Finset.range (d + 1), c (m + 1) * (y : ℂ) ^ m) ∘
                  (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
                rw [hconst]; exact tendsto_const_nhds
              exact tendsto_nhds_unique hlim hlim0
            · exact hne_zero t ht0
          have ih_res := ihd (fun m ↦ c (m + 1)) hshift
          intro m hm
          cases m with
          | zero => exact hc0
          | succ m =>
            exact ih_res m (Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hm)))
      exact hkill (deg ω₀) (P ω₀) hP_ω₀_poly
    intro ω hω m hm
    by_cases hω_eq : ω = ω₀
    · subst hω_eq
      exact hP_ω₀ m hm
    · exact hP_erase ω (Finset.mem_erase.mpr ⟨hω_eq, hω⟩) m hm

/-- **Linear independence of the continuous exponential-moment functionals on `SE(ℝ)`**:
the family `{ExpSchwartzReal.momentCLM p.1 p.2 | p : ℝ × ℕ}` is linearly independent over `ℂ`
inside `StrongDual ℂ ExpSchwartzReal`. -/
theorem ExpSchwartzReal.linearIndependent_momentCLM :
    LinearIndependent ℂ (fun p : ℝ × ℕ ↦ ExpSchwartzReal.momentCLM p.1 p.2) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum p₀ hp₀
  let freqs : Finset ℝ := s.image Prod.fst
  let maxDeg : ℝ → ℕ := fun _ ↦ s.sup Prod.snd
  let P : ℝ → ℕ → ℂ := fun ω r ↦
    ∑ p ∈ s.filter (fun p ↦ p.1 = ω),
      if r ≤ p.2 then
        c p * ((p.2.choose (p.2 - r) : ℕ) : ℂ) *
          ExpSchwartzReal.momentCLM ω (p.2 - r) ExpSchwartzReal.gaussian
      else 0
  have hzero_t : ∀ t : ℝ,
      ∑ ω ∈ freqs, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (∑ r ∈ Finset.range (maxDeg ω + 1), P ω r * (t : ℂ) ^ r) = 0 := fun t ↦ by
    have heval := congrArg (fun L : StrongDual ℂ ExpSchwartzReal ↦
      L (ExpSchwartzReal.shiftedGaussian t)) hsum
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at heval
    change ∑ x ∈ s, c x * ExpSchwartzReal.momentCLM x.1 x.2 (ExpSchwartzReal.shiftedGaussian t) = 0
      at heval
    rw [← heval]
    have hpart :
        ∑ p ∈ s, c p * ExpSchwartzReal.momentCLM p.1 p.2 (ExpSchwartzReal.shiftedGaussian t) =
        ∑ ω ∈ freqs, ∑ p ∈ s.filter (fun p ↦ p.1 = ω),
          c p * ExpSchwartzReal.momentCLM p.1 p.2 (ExpSchwartzReal.shiftedGaussian t) :=
      (Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem Prod.fst hp) _).symm
    rw [hpart]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hinner :
        ∑ p ∈ s.filter (fun p ↦ p.1 = ω),
          c p * ExpSchwartzReal.momentCLM p.1 p.2 (ExpSchwartzReal.shiftedGaussian t) =
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ∑ r ∈ Finset.range (maxDeg ω + 1), P ω r * (t : ℂ) ^ r := by
      have hterm : ∀ p ∈ s.filter (fun p ↦ p.1 = ω),
          c p * ExpSchwartzReal.momentCLM p.1 p.2 (ExpSchwartzReal.shiftedGaussian t) =
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
            ∑ r ∈ Finset.range (maxDeg ω + 1),
              (if r ≤ p.2 then
                c p * ((p.2.choose (p.2 - r) : ℕ) : ℂ) *
                  ExpSchwartzReal.momentCLM ω (p.2 - r) ExpSchwartzReal.gaussian
              else 0) * (t : ℂ) ^ r := fun p hp ↦ by
        have hp_s : p ∈ s := (Finset.mem_filter.mp hp).1
        have hp_ω : p.1 = ω := (Finset.mem_filter.mp hp).2
        have hp_le : p.2 ≤ maxDeg ω := Finset.le_sup (f := Prod.snd) hp_s
        rw [hp_ω, ExpSchwartzReal.momentCLM_shiftedGaussian]
        rw [← mul_assoc, mul_comm (c p), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        have hfilt : ∑ r ∈ Finset.range (maxDeg ω + 1),
              (if r ≤ p.2 then
                c p * ((p.2.choose (p.2 - r) : ℕ) : ℂ) *
                  ExpSchwartzReal.momentCLM ω (p.2 - r) ExpSchwartzReal.gaussian
              else 0) * (t : ℂ) ^ r =
            ∑ r ∈ Finset.range (p.2 + 1),
              c p * ((p.2.choose (p.2 - r) : ℕ) : ℂ) *
                ExpSchwartzReal.momentCLM ω (p.2 - r) ExpSchwartzReal.gaussian * (t : ℂ) ^ r := by
          have h1 : ∑ r ∈ Finset.range (maxDeg ω + 1),
                (if r ≤ p.2 then
                  c p * ((p.2.choose (p.2 - r) : ℕ) : ℂ) *
                    ExpSchwartzReal.momentCLM ω (p.2 - r) ExpSchwartzReal.gaussian
                else 0) * (t : ℂ) ^ r =
              ∑ r ∈ (Finset.range (maxDeg ω + 1)).filter (fun r ↦ r ≤ p.2),
                c p * ((p.2.choose (p.2 - r) : ℕ) : ℂ) *
                  ExpSchwartzReal.momentCLM ω (p.2 - r) ExpSchwartzReal.gaussian *
                    (t : ℂ) ^ r := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            by_cases hr : r ≤ p.2
            · rw [ite_eq_left hr, ite_eq_left hr]
            · rw [ite_eq_right hr, ite_eq_right hr, zero_mul]
          rw [h1]
          congr 1
          ext r
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt]
        have hrefl := Finset.sum_range_reflect
          (fun j ↦ c p * ((p.2.choose j : ℕ) : ℂ) *
            ExpSchwartzReal.momentCLM ω j ExpSchwartzReal.gaussian * (t : ℂ) ^ (p.2 - j))
          (p.2 + 1)
        calc
          ∑ j ∈ Finset.range (p.2 + 1),
              c p * (((p.2.choose j : ℕ) : ℂ) * (t : ℂ) ^ (p.2 - j) *
                ExpSchwartzReal.momentCLM ω j ExpSchwartzReal.gaussian)
              = ∑ j ∈ Finset.range (p.2 + 1),
                  c p * ((p.2.choose j : ℕ) : ℂ) *
                    ExpSchwartzReal.momentCLM ω j ExpSchwartzReal.gaussian *
                    (t : ℂ) ^ (p.2 - j) :=
                Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ r ∈ Finset.range (p.2 + 1),
                c p * ((p.2.choose (p.2 + 1 - 1 - r) : ℕ) : ℂ) *
                  ExpSchwartzReal.momentCLM ω (p.2 + 1 - 1 - r) ExpSchwartzReal.gaussian *
                  (t : ℂ) ^ (p.2 - (p.2 + 1 - 1 - r)) := hrefl.symm
          _ = ∑ r ∈ Finset.range (p.2 + 1),
                c p * ((p.2.choose (p.2 - r) : ℕ) : ℂ) *
                  ExpSchwartzReal.momentCLM ω (p.2 - r) ExpSchwartzReal.gaussian *
                  (t : ℂ) ^ r := by
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                have hr_le : r ≤ p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                have h1 : p.2 + 1 - 1 - r = p.2 - r := by omega
                have h2 : p.2 - (p.2 - r) = r := Nat.sub_sub_self hr_le
                rw [h1, h2]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [P, Finset.sum_mul]
    exact hinner.symm
  have hP_zero := exp_poly_sum_eq_zero_imp P maxDeg hzero_t
  have hc_freq : ∀ k : ℕ, k ≤ maxDeg p₀.1 →
      ∀ p ∈ s, p.1 = p₀.1 → p.2 = maxDeg p₀.1 - k → c p = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro hk p hp hpω hp2
      set r := maxDeg p₀.1 - k
      have hr_mem : r ∈ Finset.range (maxDeg p₀.1 + 1) := Finset.mem_range.mpr (by omega)
      have hω_mem : p₀.1 ∈ freqs := Finset.mem_image_of_mem Prod.fst hp₀
      have hPr := hP_zero p₀.1 hω_mem r hr_mem
      have hsum_single : P p₀.1 r =
          c p * ExpSchwartzReal.momentCLM p₀.1 0 ExpSchwartzReal.gaussian := by
        have hp_filt : p ∈ s.filter (fun q ↦ q.1 = p₀.1) :=
          Finset.mem_filter.mpr ⟨hp, hpω⟩
        rw [show P p₀.1 r = ∑ q ∈ s.filter (fun q ↦ q.1 = p₀.1),
            (if r ≤ q.2 then
              c q * ((q.2.choose (q.2 - r) : ℕ) : ℂ) *
                ExpSchwartzReal.momentCLM p₀.1 (q.2 - r) ExpSchwartzReal.gaussian
            else 0) from rfl]
        rw [Finset.sum_eq_single p]
        · rw [hp2, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
        · intro q hq hqp
          have hq_s : q ∈ s := (Finset.mem_filter.mp hq).1
          have hq_ω : q.1 = p₀.1 := (Finset.mem_filter.mp hq).2
          by_cases hrq : r ≤ q.2
          · rw [ite_eq_left hrq]
            have hq_gt : r < q.2 := by
              rcases lt_or_eq_of_le hrq with hlt | heq
              · exact hlt
              · exfalso
                apply hqp
                exact Prod.ext (hq_ω.trans hpω.symm) (heq.symm.trans hp2.symm)
            have hq_le : q.2 ≤ maxDeg p₀.1 := Finset.le_sup (f := Prod.snd) hq_s
            have hk' : maxDeg p₀.1 - q.2 < k := by omega
            have hcq : c q = 0 := ihk (maxDeg p₀.1 - q.2) hk' (by omega) q hq_s hq_ω (by omega)
            rw [hcq, zero_mul, zero_mul]
          · rw [ite_eq_right hrq]
        · intro hnot
          exact False.elim (hnot hp_filt)
      rw [hsum_single] at hPr
      exact (mul_eq_zero.mp hPr).resolve_right
        (ExpSchwartzReal.momentCLM_zero_gaussian_ne_zero p₀.1)
  have hp₀_le : p₀.2 ≤ maxDeg p₀.1 := Finset.le_sup (f := Prod.snd) hp₀
  exact hc_freq (maxDeg p₀.1 - p₀.2) (by omega) p₀ hp₀ rfl (by omega)

end GaussianMoments

/-! ### 2. Linear independence and quotient descent of `E_S(χ|_{G¹})` (Theorem 4.6.1.5) -/

section MainTheorem4_6_1

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- **Linear independence of `E_S(χ|_{G¹})` in `SE(G)(χ|_{G¹})'`** (Theorem 4.6.1.5):
whenever the Haar measure `μ₁` on `G¹` is nonzero (`0 < μ₁.real Set.univ`), the countable family
`E_S(χ|_{G¹}) = {D_{ξ, m} : ξ ∈ U_{G, S}(χ), 0 ≤ m ≤ N(ξ) - 1}` of continuous moment functionals
is `ℂ`-linearly independent in `StrongDual ℂ (ExpSchwartzIsotypic M (M.restrictUnit χ))`. -/
theorem linearIndependent_momentFunctionalFamily [MeasurableSpace G]
    (M : Modulated G) {N : ℕ} (S : Fin N → G) (χ : PontryaginDual G)
    (μ₁ : Measure M.unitSubgroup) (hμ₁ : 0 < μ₁.real Set.univ) :
    LinearIndependent ℂ (momentFunctionalFamily M S χ μ₁) := by
  have hμ₁_ne : (μ₁.real Set.univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₁.ne'
  let emb : MomentIndex M S χ → ℝ × ℕ := fun idx ↦ (M.charLogFreq idx.1.1, idx.2.1)
  have hemb_inj : Function.Injective emb := by
    intro idx₁ idx₂ h
    have hfreq : M.charLogFreq idx₁.1.1 = M.charLogFreq idx₂.1.1 := congrArg Prod.fst h
    have hm : idx₁.2.1 = idx₂.2.1 := congrArg Prod.snd h
    have hres₁ : M.restrictUnit idx₁.1.1 = M.restrictUnit χ :=
      restrictUnit_eq_of_mem_polygenicSpectrum M S χ idx₁.1.2
    have hres₂ : M.restrictUnit idx₂.1.1 = M.restrictUnit χ :=
      restrictUnit_eq_of_mem_polygenicSpectrum M S χ idx₂.1.2
    have hξ : idx₁.1.1 = idx₂.1.1 := by
      rw [M.char_eq_extendUnitChar_mul_normChar idx₁.1.1,
        M.char_eq_extendUnitChar_mul_normChar idx₂.1.1, hres₁, hres₂, hfreq]
    have h1 : idx₁.1 = idx₂.1 := Subtype.ext hξ
    cases idx₁ with
    | mk ξ₁ m₁ =>
      cases idx₂ with
      | mk ξ₂ m₂ =>
        dsimp only at h1 hm
        subst h1
        exact congrArg (Sigma.mk ξ₁) (Fin.ext hm)
  have hbase : LinearIndependent ℂ (fun idx : MomentIndex M S χ ↦
      ExpSchwartzReal.momentCLM (M.charLogFreq idx.1.1) idx.2.1) :=
    ExpSchwartzReal.linearIndependent_momentCLM.comp emb hemb_inj
  rw [linearIndependent_iff'] at hbase ⊢
  intro s c hsum idx₀ hidx₀
  refine hbase s c ?_ idx₀ hidx₀
  ext f
  have hval := congrArg (fun L : StrongDual ℂ (ExpSchwartzIsotypic M (M.restrictUnit χ)) ↦
    L ⟨f⟩) hsum
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, zero_apply] at hval ⊢
  have hfac : ∑ i ∈ s, c i * momentFunctionalFamily M S χ μ₁ i ⟨f⟩ =
      (μ₁.real Set.univ : ℂ) *
        ∑ i ∈ s, c i * ExpSchwartzReal.momentCLM (M.charLogFreq i.1.1) i.2.1 f := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c i * ((μ₁.real Set.univ : ℂ) *
        ExpSchwartzReal.momentCLM (M.charLogFreq i.1.1) i.2.1 f) = _
    ring
  rw [hfac] at hval
  exact (mul_eq_zero.mp hval).resolve_left hμ₁_ne

/-- **Quotient descent of the countable dual family `E_S(χ|_{G¹})`** (Theorem 4.6.1.5):
every functional `D_{ξ, m} ∈ E_S(χ|_{G¹})` descends canonically to a continuous linear functional
on the quotient space `SE(G)(χ|_{G¹}) ⧸ closure(Δ_S(SE(G)(χ|_{G¹})))`, and the descended family
remains `ℂ`-linearly independent whenever `0 < μ₁.real Set.univ`. -/
def quotientMomentFunctional [MeasurableSpace G]
    (M : Modulated G) {N : ℕ} (S : Fin N → G) (χ : PontryaginDual G)
    (μ₁ : Measure M.unitSubgroup)
    (idx : MomentIndex M S χ) :
    StrongDual ℂ (ExpSchwartzIsotypic M (M.restrictUnit χ) ⧸
      (LinearMap.range
        (polygenicDiffCLM M (ω := M.restrictUnit χ) S).toLinearMap).topologicalClosure) :=
  let Nsub := (LinearMap.range
    (polygenicDiffCLM M (ω := M.restrictUnit χ) S).toLinearMap).topologicalClosure
  let f := momentFunctionalFamily M S χ μ₁ idx
  let hker : Nsub ≤ LinearMap.ker f.toLinearMap := fun _ hφ ↦
    momentFunctionalFamily_eq_zero_on_closure M S χ μ₁ idx hφ
  ⟨Nsub.liftQ f.toLinearMap hker,
    Nsub.isOpenQuotientMap_mkQ.isQuotientMap.continuous_iff.mpr f.continuous⟩

@[simp]
theorem quotientMomentFunctional_mkQ [MeasurableSpace G]
    (M : Modulated G) {N : ℕ} (S : Fin N → G) (χ : PontryaginDual G)
    (μ₁ : Measure M.unitSubgroup)
    (idx : MomentIndex M S χ)
    (φ : ExpSchwartzIsotypic M (M.restrictUnit χ)) :
    quotientMomentFunctional M S χ μ₁ idx (Submodule.Quotient.mk φ) =
      momentFunctionalFamily M S χ μ₁ idx φ :=
  rfl

theorem linearIndependent_quotientMomentFunctional [MeasurableSpace G]
    (M : Modulated G) {N : ℕ} (S : Fin N → G) (χ : PontryaginDual G)
    (μ₁ : Measure M.unitSubgroup) (hμ₁ : 0 < μ₁.real Set.univ) :
    LinearIndependent ℂ (quotientMomentFunctional M S χ μ₁) := by
  have hbase := linearIndependent_momentFunctionalFamily M S χ μ₁ hμ₁
  rw [linearIndependent_iff'] at hbase ⊢
  intro s c hsum idx₀ hidx₀
  refine hbase s c ?_ idx₀ hidx₀
  ext φ
  have hq := congrArg (fun L ↦ L (Submodule.Quotient.mk φ)) hsum
  simpa using hq

end MainTheorem4_6_1

/-! ### 3. Concrete non-vacuity and sharpness witness on `ℝ≥0ˣ × Circle` -/

section ConcreteMultiplicityWitness

/-- Concrete tuple `S = ((2, 1), (4, 1))` in `ℝ≥0ˣ × Circle` where `log |γ_2| = 2 log |γ_1|`,
so the trivial character `1` lies in BOTH `(γ_1^ℤ)^⊥_1` and `(γ_2^ℤ)^⊥_1` with exact
multiplicity `N(1) = 2`. -/
def concretePairTuple : Fin 2 → ℝ≥0ˣ × Circle :=
  ![(Units.mk0 (2 : ℝ≥0) two_ne_zero, 1), (Units.mk0 (4 : ℝ≥0) (by norm_num), 1)]

theorem one_lt_normReal_concretePairTuple (k : Fin 2) :
    1 < posRealCircleModulated.normReal (concretePairTuple k) := by
  fin_cases k
  · norm_num [concretePairTuple, posRealCircleModulated_normReal]
  · norm_num [concretePairTuple, posRealCircleModulated_normReal]

theorem logNorm_concretePairTuple_commensurable :
    ∀ k : Fin 2, ∃ q : ℚ, 0 < q ∧
      posRealCircleModulated.logNorm (concretePairTuple k) = (q : ℝ) * Real.log 2 := by
  intro k
  fin_cases k
  · refine ⟨1, by norm_num, ?_⟩
    rw [Modulated.logNorm_eq, posRealCircleModulated_normReal]
    change Real.log (2 : ℝ) = ((1 : ℚ) : ℝ) * Real.log 2
    norm_num
  · refine ⟨2, by norm_num, ?_⟩
    rw [Modulated.logNorm_eq, posRealCircleModulated_normReal]
    change Real.log (4 : ℝ) = ((2 : ℚ) : ℝ) * Real.log 2
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num

/-- **Non-vacuity and sharpness witness on `ℝ≥0ˣ × Circle` with `S = ((2, 1), (4, 1))`**:
1. The trivial character `1` lies in `U_{G, S}(1)` with exact multiplicity `N(1) = 2`.
2. The frequency spectrum `x₀(U_{G, S}(1))` is uniformly separated in `ℝ`.
3. At order `m = 2 = N(1)`, the leading factor of `Δ_S` is `(-log 2) * (-log 4) ≠ 0`, confirming
   exactness of the multiplicity cutoff `0 ≤ m ≤ N(ξ) - 1`. -/
theorem posRealCircle_multiplicity_witness :
    let M := posRealCircleModulated
    let S := concretePairTuple
    let χ : PontryaginDual (ℝ≥0ˣ × Circle) := 1
    polygenicMultiplicity M S χ 1 = 2 ∧
      (∃ δ : ℝ, 0 < δ ∧
        ∀ ξ₁ ∈ polygenicSpectrum M S χ, ∀ ξ₂ ∈ polygenicSpectrum M S χ,
          ξ₁ ≠ ξ₂ → δ ≤ |M.charLogFreq ξ₁ - M.charLogFreq ξ₂|) ∧
      leadingFactor M 1 (List.ofFn S) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [polygenicMultiplicity_eq_sum]
    have hmem : ∀ k : Fin 2, (1 : PontryaginDual (ℝ≥0ˣ × Circle)) ∈
        posRealCircleModulated.orthFiber (concretePairTuple k) 1 := fun k ↦ ⟨rfl, rfl⟩
    simp [hmem]
  · exact exists_uniform_separation_polygenicSpectrum posRealCircleModulated concretePairTuple
      one_lt_normReal_concretePairTuple (Real.log 2) (Real.log_pos one_lt_two)
      logNorm_concretePairTuple_commensurable 1
  · refine leadingFactor_ne_zero posRealCircleModulated 1 (List.ofFn concretePairTuple) ?_
    intro γ hγ
    rw [List.mem_ofFn] at hγ
    obtain ⟨k, rfl⟩ := hγ
    exact one_lt_normReal_concretePairTuple k

end ConcreteMultiplicityWitness

end ModulatedGroup
