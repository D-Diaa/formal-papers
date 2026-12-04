module

public import PaperLib.NumericalAnalysis.Multigrid.Circulant.CoarseFolding
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Trigonometric Vanishing Orders and Symmetric Galerkin Symbol Folding

Harmonic-analytic vanishing-order theory for trigonometric polynomials on
`AddCircle (2 * Real.pi)` and zero-order / asymptotic ratio stability under symmetric dyadic
Galerkin folding:

1. **Grid-node and punctured neighborhood bridge on `AddCircle (2 * Real.pi)`**:
   `PaperLib.AddCircle.fourierGridNode_eq_zero_iff`,
   `PaperLib.AddCircle.fourierGridNode_two_mul_half`,
   `PaperLib.AddCircle.map_add_coe_nhdsWithin_zero`, and
   `PaperLib.AddCircle.tendsto_add_coe_nhdsWithin_zero`.
2. **Analytic vanishing order of trigonometric polynomials**:
   `PaperLib.AddCircle.exists_trigPoly_vanishingOrder`, `PaperLib.AddCircle.trigVanishingOrder`,
   `PaperLib.AddCircle.exists_tendsto_div_pow_trigVanishingOrder`,
   `PaperLib.AddCircle.trigVanishingOrder_eq_iff`,
   `PaperLib.AddCircle.trigVanishingOrder_eq_zero_iff`, and even-order positivity
   `PaperLib.AddCircle.exists_even_vanishingOrder_of_nonneg` for real nonnegative trigonometric
   polynomials.
3. **Punctured `limsup` boundedness and ratio limits**:
   `PaperLib.AddCircle.bddAbove_punctured_of_limsup_lt_top`,
   `PaperLib.AddCircle.eq_zero_of_limsup_norm_sq_div_lt_top`, and
   `PaperLib.AddCircle.exists_tendsto_norm_sq_div_of_isTrigPoly`.
4. **Zero preservation, vanishing-order invariance, and asymptotic ratio stability under symmetric
   Galerkin folding**: for `f_hat = PaperLib.AddCircle.dyadicFold (star p * p * f)`,
   `PaperLib.AddCircle.dyadicFold_symmGalerkin_mem_trigPolySubmodule`,
   `PaperLib.AddCircle.dyadicFold_symmGalerkin_zero`,
   `PaperLib.AddCircle.dyadicFold_symmGalerkin_pos`,
   `PaperLib.AddCircle.dyadicFold_symmGalerkin_vanishingOrder`, and
   `PaperLib.AddCircle.exists_tendsto_div_dyadicFold_symmGalerkin`.

## Main definitions
- `PaperLib.AddCircle.trigVanishingOrder`.

## Main results
- `PaperLib.AddCircle.fourierGridNode_eq_zero_iff`,
  `PaperLib.AddCircle.fourierGridNode_two_mul_half`,
  `PaperLib.AddCircle.pi_ne_zero_addCircle`, `PaperLib.AddCircle.pi_add_pi_addCircle`,
  `PaperLib.AddCircle.nhdsWithin_addCircle_neBot`,
  `PaperLib.AddCircle.re_nonneg_of_punctured_pos`.
- `PaperLib.AddCircle.map_add_coe_nhdsWithin_zero`,
  `PaperLib.AddCircle.tendsto_add_coe_nhdsWithin_zero`,
  `PaperLib.AddCircle.exists_trigPoly_vanishingOrder`,
  `PaperLib.AddCircle.trigVanishingOrder_def`,
  `PaperLib.AddCircle.exists_tendsto_div_pow_trigVanishingOrder`,
  `PaperLib.AddCircle.trigVanishingOrder_eq_iff`,
  `PaperLib.AddCircle.trigVanishingOrder_eq_zero_iff`,
  `PaperLib.AddCircle.exists_even_vanishingOrder_of_nonneg`.
- `PaperLib.AddCircle.bddAbove_punctured_of_limsup_lt_top`,
  `PaperLib.AddCircle.eq_zero_of_limsup_norm_sq_div_lt_top`,
  `PaperLib.AddCircle.exists_tendsto_norm_sq_div_of_isTrigPoly`.
- `PaperLib.AddCircle.dyadicFold_symmGalerkin_mem_trigPolySubmodule`,
  `PaperLib.AddCircle.dyadicFold_symmGalerkin_zero`,
  `PaperLib.AddCircle.dyadicFold_symmGalerkin_pos`,
  `PaperLib.AddCircle.dyadicFold_symmGalerkin_vanishingOrder`,
  `PaperLib.AddCircle.exists_tendsto_div_dyadicFold_symmGalerkin`.

## References
- Yousef Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed.,
  SIAM, 2003, DOI: 10.1137/1.9780898718003.
- Stefano Serra-Capizzano and Cristina Tablino-Possio, *Multigrid Methods for Multilevel Circulant
  Matrices*, SIAM J. Sci. Comput., 2004, DOI: 10.1137/s1064827501388509.
- Lloyd Nicholas Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013.
-/

public section

open scoped BigOperators ComplexOrder

namespace PaperLib

local instance instFactTwoPiPosTrigVanishing : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

namespace AddCircle

open _root_.AddCircle

/-! ### 1. Grid-node identities and punctured neighborhood bridge -/

@[simp, grind =] theorem fourierGridNode_eq_zero_iff (n : ℕ) [NeZero n] (j : Fin n) :
    fourierGridNode n j = 0 ↔ j.val = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [fourierGridNode_def]
  have hmem : 2 * Real.pi * (j : ℝ) / (n : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := by
    refine ⟨div_nonneg (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg _)) hn_pos.le, ?_⟩
    rw [div_lt_iff₀ hn_pos]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr j.isLt) Real.two_pi_pos
  rw [coe_eq_zero_iff_of_mem_Ico hmem, div_eq_zero_iff, mul_eq_zero]
  simp [Real.two_pi_pos.ne', hn_pos.ne']

@[simp, grind =] theorem fourierGridNode_two_mul_half (m : ℕ) [NeZero m] :
    fourierGridNode (2 * m) ⟨m, by have := NeZero.pos m; omega⟩ =
      (Real.pi : AddCircle (2 * Real.pi)) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [fourierGridNode_def]; congr 1; push_cast; field_simp [hm]

/-- The half-period point `(Real.pi : AddCircle (2 * Real.pi))` is nonzero. -/
theorem pi_ne_zero_addCircle : ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) ≠ 0 := by
  have hmem : Real.pi ∈ Set.Ico 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  rw [Ne, coe_eq_zero_iff_of_mem_Ico hmem]
  exact Real.pi_ne_zero

/-- Adding `(Real.pi : AddCircle (2 * Real.pi))` to itself equals `0`. -/
theorem pi_add_pi_addCircle :
    ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) + (Real.pi : AddCircle (2 * Real.pi)) = 0 := by
  have h : ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) + (Real.pi : AddCircle (2 * Real.pi)) =
      ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [← QuotientAddGroup.mk_add, two_mul]
  rw [h]; exact coe_period (2 * Real.pi)

private lemma coe_injOn_Ioo :
    Set.InjOn (fun h : ℝ ↦ (h : AddCircle (2 * Real.pi))) (Set.Ioo (-Real.pi) Real.pi) := by
  intro x hx y hy hxy
  have hsub : Set.Ioo (-Real.pi) Real.pi ⊆ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    intro z hz; exact ⟨hz.1.le, by linarith [hz.2]⟩
  exact (coe_eq_coe_iff_of_mem_Ico (hsub hx) (hsub hy)).mp hxy

/-- Pushing `nhdsWithin (0 : ℝ) {0}ᶜ` forward along `h ↦ θ₀ + (h : AddCircle (2 * Real.pi))` yields
exact equality with `nhdsWithin θ₀ {θ₀}ᶜ`. -/
theorem map_add_coe_nhdsWithin_zero (θ₀ : AddCircle (2 * Real.pi)) :
    Filter.map (fun h : ℝ ↦ θ₀ + (h : AddCircle (2 * Real.pi))) (nhdsWithin 0 {0}ᶜ) =
      nhdsWithin θ₀ {θ₀}ᶜ := by
  set φ : ℝ → AddCircle (2 * Real.pi) := fun h ↦ θ₀ + (h : AddCircle (2 * Real.pi))
  have hφ0 : φ 0 = θ₀ := by simp [φ]
  have hcont : Continuous φ :=
    continuous_const.add continuous_quotient_mk'
  have hopen : IsOpenMap φ :=
    (Homeomorph.addLeft θ₀).isOpenMap.comp QuotientAddGroup.isOpenMap_coe
  have hinj : Set.InjOn φ (Set.Ioo (-Real.pi) Real.pi) := fun x hx y hy hxy ↦
    coe_injOn_Ioo hx hy (add_left_cancel hxy)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  apply le_antisymm
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [hφ0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioo_mem_nhds (a := -Real.pi) (b := Real.pi) (x := 0)
        (by linarith [Real.pi_pos]) Real.pi_pos] with h hh hne hEq
      exact hne (hinj hh h0_mem (hEq.trans hφ0.symm))
  · intro S hS
    rw [Filter.mem_map, mem_nhdsWithin] at hS
    rcases hS with ⟨V, hV_open, h0V, hVS⟩
    let W := V ∩ Set.Ioo (-Real.pi) Real.pi
    have hW_open : IsOpen (φ '' W) := hopen W (hV_open.inter isOpen_Ioo)
    have hθW : θ₀ ∈ φ '' W := ⟨0, ⟨h0V, h0_mem⟩, hφ0⟩
    rw [mem_nhdsWithin]
    refine ⟨φ '' W, hW_open, hθW, ?_⟩
    rintro _ ⟨⟨h, ⟨hhV, _⟩, rfl⟩, hne⟩
    have hh0 : h ≠ 0 := fun h0 ↦ hne (by simp [h0, hφ0])
    exact hVS ⟨hhV, hh0⟩

/-- Local parameterization of a punctured neighborhood of `θ₀ : AddCircle (2 * Real.pi)` by
`nhdsWithin (0 : ℝ) {0}ᶜ`. -/
theorem tendsto_add_coe_nhdsWithin_zero (θ₀ : AddCircle (2 * Real.pi)) :
    Filter.Tendsto (fun h : ℝ ↦ θ₀ + (h : AddCircle (2 * Real.pi)))
      (nhdsWithin 0 {0}ᶜ) (nhdsWithin θ₀ {θ₀}ᶜ) :=
  (map_add_coe_nhdsWithin_zero θ₀).le

/-- The punctured neighborhood filter `nhdsWithin θ₀ {θ₀}ᶜ` on `AddCircle (2 * Real.pi)` is
non-trivial (`NeBot`). -/
theorem nhdsWithin_addCircle_neBot (θ₀ : AddCircle (2 * Real.pi)) :
    (nhdsWithin θ₀ {θ₀}ᶜ).NeBot := by
  rw [← map_add_coe_nhdsWithin_zero θ₀]
  exact Filter.map_neBot

/-! ### 2. Analytic vanishing order of trigonometric polynomials -/

private lemma tendsto_exp_I_slope_zero :
    Filter.Tendsto (fun h : ℝ ↦ (Complex.exp (Complex.I * (h : ℂ)) - 1) / (h : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds Complex.I) := by
  have h0 : HasDerivAt (fun z : ℂ ↦ Complex.I * z) Complex.I 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
  have hderiv : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * z)) Complex.I 0 := by
    have hd := (Complex.hasDerivAt_exp (Complex.I * 0)).comp (0 : ℂ) h0
    rwa [mul_zero, Complex.exp_zero, one_mul] at hd
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hcoe : Filter.Tendsto (fun h : ℝ ↦ (h : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun h hh ↦ Complex.ofReal_ne_zero.mpr hh⟩
  exact (hslope.comp hcoe).congr fun h ↦ by simp [smul_eq_mul, div_eq_inv_mul]

/-- Every nonzero trigonometric polynomial `f` on `AddCircle (2 * Real.pi)` has a well-defined
finite analytic vanishing order `r : ℕ` and nonzero leading Taylor coefficient `c : ℂ` at each
point `θ₀`. -/
theorem exists_trigPoly_vanishingOrder {f : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) (hne : f ≠ 0) (θ₀ : AddCircle (2 * Real.pi)) :
    ∃ (r : ℕ) (c : ℂ), c ≠ 0 ∧
      Filter.Tendsto (fun h : ℝ ↦ f (θ₀ + (h : AddCircle (2 * Real.pi))) / (h : ℂ) ^ r)
        (nhdsWithin 0 {0}ᶜ) (nhds c) := by
  obtain ⟨d, hfd⟩ := (isTrigPoly_iff f).mp hf
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective θ₀
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  let coeff (m : ℕ) : ℂ :=
    fourierCoeff (f : AddCircle (2 * Real.pi) → ℂ) ((m : ℤ) - (d : ℤ)) *
      Complex.exp (Complex.I * (((m : ℤ) - (d : ℤ) : ℤ) : ℂ) * (t₀ : ℂ))
  let P : Polynomial ℂ :=
    ∑ m ∈ Finset.range (2 * d + 1), Polynomial.C (coeff m) * Polynomial.X ^ m
  have hf_eval (h : ℝ) :
      f ((t₀ : AddCircle (2 * Real.pi)) + (h : AddCircle (2 * Real.pi))) =
        Complex.exp (-Complex.I * (d : ℂ) * (h : ℂ)) *
          P.eval (Complex.exp (Complex.I * (h : ℂ))) := by
    conv_lhs => rw [eq_sum_fourierCoeff_of_mem_trigPolySubmodule hfd]
    rw [← QuotientAddGroup.mk_add]
    dsimp only [P]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      fourier_coe_apply]
    have heval_sum (s : Finset ℕ) :
        Polynomial.eval (Complex.exp (Complex.I * (h : ℂ)))
          (∑ m ∈ s, Polynomial.C (coeff m) * Polynomial.X ^ m) =
        ∑ m ∈ s, coeff m * Complex.exp (Complex.I * (h : ℂ)) ^ m := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [heval_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k + (d : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨(m : ℤ) - (d : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hsub : (((k + (d : ℤ)).toNat : ℤ) - (d : ℤ)) = k := by omega
      dsimp only [coeff]
      rw [hsub, ← Complex.exp_nat_mul]
      have hnat : (((k + (d : ℤ)).toNat : ℕ) : ℂ) = (k : ℂ) + (d : ℂ) := by
        have hz : (((k + (d : ℤ)).toNat : ℕ) : ℤ) = k + (d : ℤ) := by omega
        exact_mod_cast hz
      rw [hnat]
      have hexp :
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ↑(t₀ + h) / ↑(2 * Real.pi) =
            Complex.I * (k : ℂ) * (t₀ : ℂ) +
              (-Complex.I * (d : ℂ) * (h : ℂ) + ((k : ℂ) + (d : ℂ)) * (Complex.I * (h : ℂ))) := by
        push_cast; field_simp [h2pi]; ring
      rw [hexp, Complex.exp_add, Complex.exp_add]; ring
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hne; ext x
    obtain ⟨h, hh⟩ := QuotientAddGroup.mk_surjective (x - (t₀ : AddCircle (2 * Real.pi)))
    have hx : x = (t₀ : AddCircle (2 * Real.pi)) + (h : AddCircle (2 * Real.pi)) := by
      rw [hh, add_sub_cancel]
    rw [hx, hf_eval h, hP0, Polynomial.eval_zero, mul_zero, ContinuousMap.zero_apply]
  set r : ℕ := P.rootMultiplicity 1
  obtain ⟨Q, hPQ, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP_ne 1
  have hQ1 : Q.eval 1 ≠ 0 := by
    rwa [Polynomial.dvd_iff_isRoot] at hndvd
  refine ⟨r, Complex.I ^ r * Q.eval 1, mul_ne_zero (pow_ne_zero r Complex.I_ne_zero) hQ1, ?_⟩
  have heq :
      (fun h : ℝ ↦
        f ((t₀ : AddCircle (2 * Real.pi)) + (h : AddCircle (2 * Real.pi))) / (h : ℂ) ^ r) =
      fun h : ℝ ↦
        Complex.exp (-Complex.I * (d : ℂ) * (h : ℂ)) *
          ((Complex.exp (Complex.I * (h : ℂ)) - 1) / (h : ℂ)) ^ r *
          Q.eval (Complex.exp (Complex.I * (h : ℂ))) := by
    ext h
    rw [hf_eval h, hPQ]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, div_pow]
    ring
  rw [heq]
  have hexp1 : Filter.Tendsto (fun h : ℝ ↦ Complex.exp (-Complex.I * (d : ℂ) * (h : ℂ)))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hc : Continuous fun h : ℝ ↦ Complex.exp (-Complex.I * (d : ℂ) * (h : ℂ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hQ_lim : Filter.Tendsto (fun h : ℝ ↦ Q.eval (Complex.exp (Complex.I * (h : ℂ))))
      (nhdsWithin 0 {0}ᶜ) (nhds (Q.eval 1)) := by
    have hc : Continuous fun h : ℝ ↦ Q.eval (Complex.exp (Complex.I * (h : ℂ))) :=
      Q.continuous.comp (by fun_prop)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [one_mul] using (hexp1.mul (tendsto_exp_I_slope_zero.pow r)).mul hQ_lim

private lemma vanishing_order_unique {g : ℝ → ℂ} {r₁ r₂ : ℕ} {c₁ c₂ : ℂ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h₁ : Filter.Tendsto (fun h : ℝ ↦ g h / (h : ℂ) ^ r₁) (nhdsWithin 0 {0}ᶜ) (nhds c₁))
    (h₂ : Filter.Tendsto (fun h : ℝ ↦ g h / (h : ℂ) ^ r₂) (nhdsWithin 0 {0}ᶜ) (nhds c₂)) :
    r₁ = r₂ := by
  have hnot_lt {a b : ℕ} {ca cb : ℂ} (hca : ca ≠ 0)
      (ha : Filter.Tendsto (fun h : ℝ ↦ g h / (h : ℂ) ^ a) (nhdsWithin 0 {0}ᶜ) (nhds ca))
      (hb : Filter.Tendsto (fun h : ℝ ↦ g h / (h : ℂ) ^ b) (nhdsWithin 0 {0}ᶜ) (nhds cb))
      (hab : a < b) : False := by
    have hpow : Filter.Tendsto (fun h : ℝ ↦ (h : ℂ) ^ (b - a)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : Continuous fun h : ℝ ↦ (h : ℂ) ^ (b - a) := by fun_prop
      simpa [zero_pow (Nat.sub_ne_zero_of_lt hab)] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmul : Filter.Tendsto (fun h : ℝ ↦ (g h / (h : ℂ) ^ b) * (h : ℂ) ^ (b - a))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa using hb.mul hpow
    have hcongr : (fun h : ℝ ↦ (g h / (h : ℂ) ^ b) * (h : ℂ) ^ (b - a)) =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun h : ℝ ↦ g h / (h : ℂ) ^ a) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
      have hsplit : (h : ℂ) ^ b = (h : ℂ) ^ a * (h : ℂ) ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_of_le hab.le]
      rw [hsplit]; field_simp [pow_ne_zero a hne, pow_ne_zero (b - a) hne]
    exact hca (tendsto_nhds_unique ha (hmul.congr' hcongr))
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · exact (hnot_lt hc₁ h₁ h₂ hlt).elim
  · exact heq
  · exact (hnot_lt hc₂ h₂ h₁ hgt).elim

/-- The analytic vanishing order of `f : C(AddCircle (2 * Real.pi), ℂ)` at `θ₀` (taking value `0`
when `f` is identically zero or not a trigonometric polynomial). -/
@[expose] noncomputable def trigVanishingOrder (f : C(AddCircle (2 * Real.pi), ℂ))
    (θ₀ : AddCircle (2 * Real.pi)) : ℕ :=
  sInf {r : ℕ | IsTrigPoly f ∧ f ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧
    Filter.Tendsto (fun h : ℝ ↦ f (θ₀ + (h : AddCircle (2 * Real.pi))) / (h : ℂ) ^ r)
      (nhdsWithin 0 {0}ᶜ) (nhds c)}

theorem trigVanishingOrder_def (f : C(AddCircle (2 * Real.pi), ℂ))
    (θ₀ : AddCircle (2 * Real.pi)) :
    trigVanishingOrder f θ₀ =
      sInf {r : ℕ | IsTrigPoly f ∧ f ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧
        Filter.Tendsto (fun h : ℝ ↦ f (θ₀ + (h : AddCircle (2 * Real.pi))) / (h : ℂ) ^ r)
          (nhdsWithin 0 {0}ᶜ) (nhds c)} := by rfl

@[simp, grind =] theorem trigVanishingOrder_zero (θ₀ : AddCircle (2 * Real.pi)) :
    trigVanishingOrder 0 θ₀ = 0 := by
  simp [trigVanishingOrder_def]

/-- Attained leading-term asymptotic of a nonzero trigonometric polynomial `f` at `θ₀` with order
`trigVanishingOrder f θ₀`. -/
theorem exists_tendsto_div_pow_trigVanishingOrder {f : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) (hne : f ≠ 0) (θ₀ : AddCircle (2 * Real.pi)) :
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto
        (fun h : ℝ ↦ f (θ₀ + (h : AddCircle (2 * Real.pi))) / (h : ℂ) ^ trigVanishingOrder f θ₀)
        (nhdsWithin 0 {0}ᶜ) (nhds c) := by
  obtain ⟨r, c, hc_ne, hc_lim⟩ := exists_trigPoly_vanishingOrder hf hne θ₀
  have hmem := Nat.sInf_mem
    (s := {k : ℕ | IsTrigPoly f ∧ f ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto (fun h : ℝ ↦ f (θ₀ + (h : AddCircle (2 * Real.pi))) / (h : ℂ) ^ k)
        (nhdsWithin 0 {0}ᶜ) (nhds c)})
    ⟨r, hf, hne, c, hc_ne, hc_lim⟩
  exact hmem.2.2

/-- Characterization of `trigVanishingOrder f θ₀ = r` by existence of a nonzero punctured limit of
`f(θ₀ + h) / h ^ r`. -/
theorem trigVanishingOrder_eq_iff {f : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) (hne : f ≠ 0) (θ₀ : AddCircle (2 * Real.pi)) (r : ℕ) :
    trigVanishingOrder f θ₀ = r ↔
      ∃ c : ℂ, c ≠ 0 ∧
        Filter.Tendsto (fun h : ℝ ↦ f (θ₀ + (h : AddCircle (2 * Real.pi))) / (h : ℂ) ^ r)
          (nhdsWithin 0 {0}ᶜ) (nhds c) := by
  constructor
  · rintro rfl
    exact exists_tendsto_div_pow_trigVanishingOrder hf hne θ₀
  · rintro ⟨c, hc_ne, hc_lim⟩
    obtain ⟨c₀, hc₀_ne, hc₀_lim⟩ := exists_tendsto_div_pow_trigVanishingOrder hf hne θ₀
    exact vanishing_order_unique hc₀_ne hc_ne hc₀_lim hc_lim

/-- For a nonzero trigonometric polynomial `f`, `trigVanishingOrder f θ₀ = 0` iff `f θ₀ ≠ 0`. -/
theorem trigVanishingOrder_eq_zero_iff {f : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) (hne : f ≠ 0) (θ₀ : AddCircle (2 * Real.pi)) :
    trigVanishingOrder f θ₀ = 0 ↔ f θ₀ ≠ 0 := by
  rw [trigVanishingOrder_eq_iff hf hne θ₀ 0]
  have hcont : Filter.Tendsto (fun h : ℝ ↦ f (θ₀ + (h : AddCircle (2 * Real.pi))) / (h : ℂ) ^ 0)
      (nhdsWithin 0 {0}ᶜ) (nhds (f θ₀)) := by
    have hc : Continuous fun h : ℝ ↦ f (θ₀ + (h : AddCircle (2 * Real.pi))) :=
      f.continuous.comp (continuous_const.add continuous_quotient_mk')
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  constructor
  · rintro ⟨c, hc_ne, hc_lim⟩
    have heq := tendsto_nhds_unique hcont hc_lim
    rwa [heq]
  · exact fun hf0 ↦ ⟨f θ₀, hf0, hcont⟩

/-- Every nonzero real-valued nonnegative trigonometric polynomial `f` has even vanishing order
`2 * s` and strictly positive real leading coefficient `a > 0` at every point `θ₀`. -/
theorem exists_even_vanishingOrder_of_nonneg {f : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) (hne : f ≠ 0) (hf_im : ∀ x, (f x).im = 0)
    (hf_nonneg : ∀ x, 0 ≤ (f x).re) (θ₀ : AddCircle (2 * Real.pi)) :
    ∃ s : ℕ, trigVanishingOrder f θ₀ = 2 * s ∧
      ∃ a : ℝ, 0 < a ∧
        Filter.Tendsto
          (fun h : ℝ ↦ (f (θ₀ + (h : AddCircle (2 * Real.pi)))).re / h ^ (2 * s))
          (nhdsWithin 0 {0}ᶜ) (nhds a) := by
  set r := trigVanishingOrder f θ₀
  obtain ⟨c, hc_ne, hc_lim⟩ := exists_tendsto_div_pow_trigVanishingOrder hf hne θ₀
  have hreal_eq (h : ℝ) :
      f (θ₀ + (h : AddCircle (2 * Real.pi))) / (h : ℂ) ^ r =
        (((f (θ₀ + (h : AddCircle (2 * Real.pi)))).re / h ^ r : ℝ) : ℂ) := by
    have hfx : f (θ₀ + (h : AddCircle (2 * Real.pi))) =
        ((f (θ₀ + (h : AddCircle (2 * Real.pi)))).re : ℂ) :=
      Complex.ext rfl (hf_im _)
    rw [hfx]; push_cast; rfl
  have him0 : c.im = 0 := by
    have him := (Complex.continuous_im.tendsto c).comp hc_lim
    have him_eq : (Complex.im ∘ fun h : ℝ ↦
        f (θ₀ + (h : AddCircle (2 * Real.pi))) / (h : ℂ) ^ r) = fun _ ↦ (0 : ℝ) := by
      ext h; dsimp only [Function.comp_apply]; rw [hreal_eq h, Complex.ofReal_im]
    rw [him_eq] at him
    exact tendsto_nhds_unique him tendsto_const_nhds
  have hre_lim : Filter.Tendsto
      (fun h : ℝ ↦ (f (θ₀ + (h : AddCircle (2 * Real.pi)))).re / h ^ r)
      (nhdsWithin 0 {0}ᶜ) (nhds c.re) := by
    have hre := (Complex.continuous_re.tendsto c).comp hc_lim
    have hre_eq : (Complex.re ∘ fun h : ℝ ↦
        f (θ₀ + (h : AddCircle (2 * Real.pi))) / (h : ℂ) ^ r) =
        fun h : ℝ ↦ (f (θ₀ + (h : AddCircle (2 * Real.pi)))).re / h ^ r := by
      ext h; dsimp only [Function.comp_apply]; rw [hreal_eq h, Complex.ofReal_re]
    rwa [hre_eq] at hre
  have hcre_ne : c.re ≠ 0 := fun h0 ↦ hc_ne (Complex.ext h0 him0)
  have hIoi_le : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ :=
    nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx
  have hcre_nonneg : 0 ≤ c.re :=
    ge_of_tendsto (hre_lim.mono_left hIoi_le) <|
      eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦
        div_nonneg (hf_nonneg _) (pow_nonneg hh.le r)
  have hcre_pos : 0 < c.re := lt_of_le_of_ne hcre_nonneg hcre_ne.symm
  have hEven : Even r := by
    by_contra hnotEven
    have hOdd : Odd r := Nat.not_even_iff_odd.mp hnotEven
    have hneg_map : Filter.Tendsto (fun h : ℝ ↦ -h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp),
          eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ neg_ne_zero.mpr hh.ne'⟩
    have hneg_lim := hre_lim.comp hneg_map
    have hcre_nonpos : c.re ≤ 0 :=
      le_of_tendsto hneg_lim <| eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by
        change (f (θ₀ + ((-h : ℝ) : AddCircle (2 * Real.pi)))).re / (-h) ^ r ≤ 0
        rw [hOdd.neg_pow, div_neg_eq_neg_div]
        exact neg_nonpos.mpr (div_nonneg (hf_nonneg _) (pow_nonneg hh.le r))
    linarith
  rcases even_iff_exists_two_mul.mp hEven with ⟨s, hs⟩
  exact ⟨s, hs, c.re, hcre_pos, hs ▸ hre_lim⟩

/-! ### 3. Punctured `limsup` boundedness and ratio-limit lemmas -/

private lemma exists_eventually_le_of_limsup_lt_top {α : Type*} {F : Filter α} {g : α → ℝ}
    (hlim : Filter.limsup (fun x ↦ (g x : EReal)) F < ⊤) :
    ∃ B : ℝ, ∀ᶠ x in F, g x ≤ B := by
  rw [Filter.limsup_eq, sInf_lt_iff] at hlim
  rcases hlim with ⟨a, ha_ev, ha_lt⟩
  induction a using EReal.rec with
  | bot =>
    refine ⟨0, ha_ev.mono fun x hx ↦ ?_⟩
    exact False.elim (not_le_of_gt (EReal.bot_lt_coe (g x)) hx)
  | coe B =>
    exact ⟨B, ha_ev.mono fun x hx ↦ EReal.coe_le_coe_iff.mp hx⟩
  | top => exact (lt_irrefl ⊤ ha_lt).elim

/-- If `g : AddCircle (2 * Real.pi) → ℝ` is continuous away from `θ₀` and has finite punctured
`limsup` at `θ₀`, then `g` is bounded above on `{θ | θ ≠ θ₀}`. -/
theorem bddAbove_punctured_of_limsup_lt_top {θ₀ : AddCircle (2 * Real.pi)}
    {g : AddCircle (2 * Real.pi) → ℝ} (hcont : ContinuousOn g {θ₀}ᶜ)
    (hlim : Filter.limsup (fun θ : AddCircle (2 * Real.pi) ↦ (g θ : EReal))
      (nhdsWithin θ₀ {θ₀}ᶜ) < ⊤) :
    BddAbove (g '' {θ : AddCircle (2 * Real.pi) | θ ≠ θ₀}) := by
  obtain ⟨B₁, hB₁⟩ := exists_eventually_le_of_limsup_lt_top hlim
  rw [eventually_nhdsWithin_iff] at hB₁
  rw [Metric.eventually_nhds_iff] at hB₁
  rcases hB₁ with ⟨ε, hε, hball⟩
  let K : Set (AddCircle (2 * Real.pi)) := (Metric.ball θ₀ ε)ᶜ
  have hK_compact : IsCompact K := Metric.isOpen_ball.isClosed_compl.isCompact
  have hK_sub : K ⊆ {θ₀}ᶜ := fun θ hθ hEq ↦
    hθ (hEq ▸ Metric.mem_ball_self hε)
  obtain ⟨B₂, hB₂⟩ := hK_compact.bddAbove_image (hcont.mono hK_sub)
  refine ⟨max B₁ B₂, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  by_cases hmem : θ ∈ Metric.ball θ₀ ε
  · exact (hball hmem hθ).trans (le_max_left _ _)
  · exact (hB₂ (Set.mem_image_of_mem g hmem)).trans (le_max_right _ _)

/-- If `f(θ₀) = 0`, `Re f(θ) > 0` for `θ ≠ θ₀`, and
`limsup_{θ → θ₀} ‖p(θ + π)‖ ^ 2 / Re f(θ) < ⊤`, then `p(θ₀ + π) = 0`. -/
theorem eq_zero_of_limsup_norm_sq_div_lt_top {f p : C(AddCircle (2 * Real.pi), ℂ)}
    {θ₀ : AddCircle (2 * Real.pi)} (hf0 : f θ₀ = 0)
    (hf_pos : ∀ θ ≠ θ₀, 0 < (f θ).re)
    (hlim : Filter.limsup
      (fun θ : AddCircle (2 * Real.pi) ↦
        ((‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re : ℝ) : EReal))
      (nhdsWithin θ₀ {θ₀}ᶜ) < ⊤) :
    p (θ₀ + (Real.pi : AddCircle (2 * Real.pi))) = 0 := by
  have hneBot := nhdsWithin_addCircle_neBot θ₀
  obtain ⟨B, hB⟩ := exists_eventually_le_of_limsup_lt_top hlim
  have hbound : ∀ᶠ θ in nhdsWithin θ₀ {θ₀}ᶜ,
      ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 ≤ B * (f θ).re := by
    filter_upwards [hB, self_mem_nhdsWithin] with θ hθ_le hθ_ne
    exact (div_le_iff₀ (hf_pos θ hθ_ne)).mp hθ_le
  have hp_tendsto : Filter.Tendsto
      (fun θ : AddCircle (2 * Real.pi) ↦ ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
      (nhdsWithin θ₀ {θ₀}ᶜ)
      (nhds (‖p (θ₀ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)) := by
    have hc : Continuous fun θ : AddCircle (2 * Real.pi) ↦
        ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 := by fun_prop
    exact (hc.tendsto θ₀).mono_left nhdsWithin_le_nhds
  have hf_tendsto : Filter.Tendsto
      (fun θ : AddCircle (2 * Real.pi) ↦ B * (f θ).re)
      (nhdsWithin θ₀ {θ₀}ᶜ) (nhds 0) := by
    have hc : Continuous fun θ : AddCircle (2 * Real.pi) ↦ B * (f θ).re :=
      continuous_const.mul (Complex.continuous_re.comp f.continuous)
    simpa [hf0] using (hc.tendsto θ₀).mono_left nhdsWithin_le_nhds
  have hle0 : ‖p (θ₀ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto hp_tendsto hf_tendsto hbound
  have hsq0 : ‖p (θ₀ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 = 0 :=
    le_antisymm hle0 (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- If `Re f(θ) > 0` for all `θ ≠ θ₀`, then `0 ≤ Re f(θ)` for all `θ`. -/
theorem re_nonneg_of_punctured_pos {f : C(AddCircle (2 * Real.pi), ℂ)}
    {θ₀ : AddCircle (2 * Real.pi)} (hf_pos : ∀ θ ≠ θ₀, 0 < (f θ).re)
    (θ : AddCircle (2 * Real.pi)) : 0 ≤ (f θ).re := by
  by_cases hθ : θ = θ₀
  · subst hθ
    have hneBot := nhdsWithin_addCircle_neBot θ
    have hc : Filter.Tendsto (fun x : AddCircle (2 * Real.pi) ↦ (f x).re)
        (nhdsWithin θ {θ}ᶜ) (nhds (f θ).re) :=
      ((Complex.continuous_re.comp f.continuous).tendsto θ).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun x hx ↦ (hf_pos x hx).le)
  · exact (hf_pos θ hθ).le

private lemma translate_mem_trigPolySubmodule {d : ℕ} {g : C(AddCircle (2 * Real.pi), ℂ)}
    (hg : g ∈ trigPolySubmodule d) (τ : AddCircle (2 * Real.pi)) :
    g.comp ⟨fun θ ↦ θ + τ, continuous_id.add continuous_const⟩ ∈ trigPolySubmodule d := by
  let T : C(AddCircle (2 * Real.pi), ℂ) →ₗ[ℂ] C(AddCircle (2 * Real.pi), ℂ) :=
    { toFun := fun u ↦ u.comp ⟨fun θ ↦ θ + τ, continuous_id.add continuous_const⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change T g ∈ trigPolySubmodule d
  rw [trigPolySubmodule_def] at hg
  induction hg using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨k, hk, rfl⟩
    have hmode : T (fourier (T := 2 * Real.pi) k) =
        fourier (T := 2 * Real.pi) k τ • fourier (T := 2 * Real.pi) k := by
      ext x
      change (fourier (T := 2 * Real.pi) k) (x + τ) =
        (fourier (T := 2 * Real.pi) k τ • fourier (T := 2 * Real.pi) k) x
      simp only [ContinuousMap.smul_apply, smul_eq_mul, fourier_apply, smul_add, toCircle_add,
        mul_comm, Circle.coe_mul]
    rw [hmode]
    exact Submodule.smul_mem _ _ (fourier_mem_trigPolySubmodule (abs_le.mpr hk))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

private lemma isTrigPoly_translate {g : C(AddCircle (2 * Real.pi), ℂ)} (hg : IsTrigPoly g)
    (τ : AddCircle (2 * Real.pi)) :
    IsTrigPoly (g.comp ⟨fun θ ↦ θ + τ, continuous_id.add continuous_const⟩) := by
  obtain ⟨d, hd⟩ := (isTrigPoly_iff g).mp hg
  exact (isTrigPoly_iff _).mpr ⟨d, translate_mem_trigPolySubmodule hd τ⟩

/-- If `f` and `q` are trigonometric polynomials with `f` real-valued, `Re f(θ) > 0` for `θ ≠ θ₀`,
and `limsup_{θ → θ₀} ‖q(θ)‖ ^ 2 / Re f(θ) < ⊤`, then `‖q(θ)‖ ^ 2 / Re f(θ)` converges to a finite
nonnegative limit as `θ → θ₀` (`θ ≠ θ₀`). -/
theorem exists_tendsto_norm_sq_div_of_isTrigPoly {f q : C(AddCircle (2 * Real.pi), ℂ)}
    {θ₀ : AddCircle (2 * Real.pi)} (hf : IsTrigPoly f) (hq : IsTrigPoly q)
    (hf_im : ∀ θ, (f θ).im = 0) (hf_pos : ∀ θ ≠ θ₀, 0 < (f θ).re)
    (hlim : Filter.limsup
      (fun θ : AddCircle (2 * Real.pi) ↦ ((‖q θ‖ ^ 2 / (f θ).re : ℝ) : EReal))
      (nhdsWithin θ₀ {θ₀}ᶜ) < ⊤) :
    ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun θ : AddCircle (2 * Real.pi) ↦ ‖q θ‖ ^ 2 / (f θ).re)
        (nhdsWithin θ₀ {θ₀}ᶜ) (nhds L) := by
  by_cases hq0 : q = 0
  · subst hq0
    exact ⟨0, le_rfl, by simp⟩
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hpos := hf_pos (θ₀ + (Real.pi : AddCircle (2 * Real.pi)))
      (by simpa using pi_ne_zero_addCircle)
    simp [hf0] at hpos
  have hf_nonneg : ∀ θ, 0 ≤ (f θ).re := re_nonneg_of_punctured_pos hf_pos
  obtain ⟨s_f, _, a_f, ha_f_pos, ha_f_lim⟩ :=
    exists_even_vanishingOrder_of_nonneg hf hf_ne hf_im hf_nonneg θ₀
  let Q : C(AddCircle (2 * Real.pi), ℂ) := star q * q
  have hQ_eq (x : AddCircle (2 * Real.pi)) : Q x = ((‖q x‖ ^ 2 : ℝ) : ℂ) := by
    change star (q x) * q x = ((‖q x‖ ^ 2 : ℝ) : ℂ)
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    apply hq0; ext x
    have hx : Q x = 0 := by rw [hQ0]; rfl
    rw [hQ_eq, Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hx
    exact hx
  have hQ_re (x : AddCircle (2 * Real.pi)) : ((star q * q) x).re = ‖q x‖ ^ 2 := by
    change (Q x).re = _
    rw [hQ_eq, Complex.ofReal_re]
  obtain ⟨s_q, _, a_q, ha_q_pos, ha_q_lim⟩ :=
    exists_even_vanishingOrder_of_nonneg (hq.star.mul hq) hQ_ne
      (fun x ↦ by change (Q x).im = 0; rw [hQ_eq, Complex.ofReal_im])
      (fun x ↦ by rw [hQ_re]; exact sq_nonneg _) θ₀
  simp only [hQ_re] at ha_q_lim
  obtain ⟨B, hB⟩ := exists_eventually_le_of_limsup_lt_top hlim
  have hB_real : ∀ᶠ (h : ℝ) in nhdsWithin (0 : ℝ) {0}ᶜ,
      ‖q (θ₀ + (h : AddCircle (2 * Real.pi)))‖ ^ 2 /
        (f (θ₀ + (h : AddCircle (2 * Real.pi)))).re ≤ max B 0 :=
    ((tendsto_add_coe_nhdsWithin_zero θ₀).eventually hB).mono fun h hh ↦
      hh.trans (le_max_left B 0)
  have hs_le : s_f ≤ s_q := by
    by_contra hlt
    rw [not_le] at hlt
    have hpow0 : Filter.Tendsto (fun h : ℝ ↦ h ^ (2 * s_f - 2 * s_q))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : Continuous fun h : ℝ ↦ h ^ (2 * s_f - 2 * s_q) := by fun_prop
      simpa [zero_pow (by omega : 2 * s_f - 2 * s_q ≠ 0)] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hupper : Filter.Tendsto
        (fun h : ℝ ↦ max B 0 *
          ((f (θ₀ + (h : AddCircle (2 * Real.pi)))).re / h ^ (2 * s_f)) *
          h ^ (2 * s_f - 2 * s_q))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa using (tendsto_const_nhds.mul ha_f_lim).mul hpow0
    have hle_ev : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ,
        ‖q (θ₀ + ((h : ℝ) : AddCircle (2 * Real.pi)))‖ ^ 2 / h ^ (2 * s_q) ≤
          max B 0 * ((f (θ₀ + ((h : ℝ) : AddCircle (2 * Real.pi)))).re / h ^ (2 * s_f)) *
            h ^ (2 * s_f - 2 * s_q) := by
      filter_upwards [hB_real, self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioo_mem_nhds (a := -Real.pi) (b := Real.pi) (x := (0 : ℝ))
            (by linarith [Real.pi_pos]) Real.pi_pos)]
        with h hhB hh0 hhIoo
      have hθ_ne : θ₀ + (h : AddCircle (2 * Real.pi)) ≠ θ₀ := by
        intro hEq
        have hc0 : (h : AddCircle (2 * Real.pi)) = (0 : ℝ) := by
          simpa using add_left_cancel (hEq.trans (add_zero θ₀).symm)
        exact hh0 (coe_injOn_Ioo hhIoo ⟨by linarith [Real.pi_pos], Real.pi_pos⟩ hc0)
      have hf_h_pos : 0 < (f (θ₀ + (h : AddCircle (2 * Real.pi)))).re := hf_pos _ hθ_ne
      have hpow_pos : 0 < h ^ (2 * s_f) := Even.pow_pos ⟨s_f, by ring⟩ hh0
      have hpow_diff_pos : 0 < h ^ (2 * s_f - 2 * s_q) :=
        Even.pow_pos ⟨s_f - s_q, by omega⟩ hh0
      have hid : ‖q (θ₀ + (h : AddCircle (2 * Real.pi)))‖ ^ 2 / h ^ (2 * s_q) =
          (‖q (θ₀ + (h : AddCircle (2 * Real.pi)))‖ ^ 2 /
            (f (θ₀ + (h : AddCircle (2 * Real.pi)))).re) *
          ((f (θ₀ + (h : AddCircle (2 * Real.pi)))).re / h ^ (2 * s_f)) *
          h ^ (2 * s_f - 2 * s_q) := by
        have hsplit : h ^ (2 * s_f) = h ^ (2 * s_q) * h ^ (2 * s_f - 2 * s_q) := by
          rw [← pow_add, show 2 * s_q + (2 * s_f - 2 * s_q) = 2 * s_f by omega]
        rw [hsplit]; field_simp [hf_h_pos.ne', pow_ne_zero (2 * s_q) hh0, hpow_diff_pos.ne']
      rw [hid]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hhB (div_nonneg hf_h_pos.le hpow_pos.le))
        hpow_diff_pos.le
    have haq_le0 : a_q ≤ 0 := le_of_tendsto_of_tendsto ha_q_lim hupper hle_ev
    linarith
  rw [← map_add_coe_nhdsWithin_zero θ₀]
  simp only [Filter.tendsto_map'_iff, Function.comp_def]
  rcases eq_or_lt_of_le hs_le with rfl | hslt
  · refine ⟨a_q / a_f, div_nonneg ha_q_pos.le ha_f_pos.le, ?_⟩
    have hdiv := ha_q_lim.div ha_f_lim ha_f_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh0
    have hpow_ne : h ^ (2 * s_f) ≠ 0 := pow_ne_zero _ hh0
    dsimp only [Pi.div_apply]
    field_simp [hpow_ne]
  · refine ⟨0, le_rfl, ?_⟩
    have hpow0 : Filter.Tendsto (fun h : ℝ ↦ h ^ (2 * s_q - 2 * s_f))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : Continuous fun h : ℝ ↦ h ^ (2 * s_q - 2 * s_f) := by fun_prop
      simpa [zero_pow (by omega : 2 * s_q - 2 * s_f ≠ 0)] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hdiv : Filter.Tendsto
        (fun h : ℝ ↦
          ((‖q (θ₀ + (h : AddCircle (2 * Real.pi)))‖ ^ 2 / h ^ (2 * s_q)) *
            h ^ (2 * s_q - 2 * s_f)) /
          ((f (θ₀ + (h : AddCircle (2 * Real.pi)))).re / h ^ (2 * s_f)))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hlim0 : Filter.Tendsto
          ((fun h : ℝ ↦ (‖q (θ₀ + (h : AddCircle (2 * Real.pi)))‖ ^ 2 / h ^ (2 * s_q)) *
            h ^ (2 * s_q - 2 * s_f)) /
          (fun h : ℝ ↦ (f (θ₀ + (h : AddCircle (2 * Real.pi)))).re / h ^ (2 * s_f)))
          (nhdsWithin 0 {0}ᶜ) (nhds (a_q * 0 / a_f)) :=
        (ha_q_lim.mul hpow0).div ha_f_lim ha_f_pos.ne'
      rw [mul_zero, zero_div] at hlim0
      exact hlim0
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh0
    have hsplit : h ^ (2 * s_q) = h ^ (2 * s_f) * h ^ (2 * s_q - 2 * s_f) := by
      rw [← pow_add, show 2 * s_f + (2 * s_q - 2 * s_f) = 2 * s_q by omega]
    rw [hsplit]
    field_simp [pow_ne_zero (2 * s_f) hh0, pow_ne_zero (2 * s_q - 2 * s_f) hh0]

/-! ### 4. Zero preservation and asymptotic ratio stability under symmetric Galerkin folding -/

private lemma symmGalerkin_apply_eq {f p : C(AddCircle (2 * Real.pi), ℂ)}
    (hf_im : ∀ θ, (f θ).im = 0) (x : AddCircle (2 * Real.pi)) :
    (star p * p * f) x = ((‖p x‖ ^ 2 * (f x).re : ℝ) : ℂ) := by
  change (star (p x) * p x) * f x = _
  have hfx : f x = ((f x).re : ℂ) := Complex.ext rfl (hf_im x)
  conv_lhs =>
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hfx, ← Complex.ofReal_mul]

/-- If `f ∈ trigPolySubmodule d` and `p ∈ trigPolySubmodule q`, then the symmetric Galerkin folded
symbol `dyadicFold (star p * p * f)` belongs to `trigPolySubmodule ((2 * q + d) / 2)`. -/
theorem dyadicFold_symmGalerkin_mem_trigPolySubmodule {d q : ℕ}
    {f p : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : f ∈ trigPolySubmodule d) (hp : p ∈ trigPolySubmodule q) :
    dyadicFold (star p * p * f) ∈ trigPolySubmodule ((2 * q + d) / 2) := by
  have hprod : star p * p * f ∈ trigPolySubmodule (2 * q + d) := by
    rw [Nat.two_mul q]
    exact mul_mem_trigPolySubmodule (mul_mem_trigPolySubmodule (star_mem_trigPolySubmodule hp) hp)
      hf
  exact dyadicFold_mem_trigPolySubmodule hprod

/-- Zero preservation under symmetric Galerkin folding: when `f(θ₀) = 0`, `Re f(θ) > 0` for
`θ ≠ θ₀`, and `limsup_{θ → θ₀} ‖p(θ + π)‖ ^ 2 / Re f(θ) < ⊤`, the folded symbol vanishes at
`2 • θ₀`. -/
theorem dyadicFold_symmGalerkin_zero {f p : C(AddCircle (2 * Real.pi), ℂ)}
    {θ₀ : AddCircle (2 * Real.pi)} (hf0 : f θ₀ = 0)
    (hf_pos : ∀ θ ≠ θ₀, 0 < (f θ).re)
    (hlim : Filter.limsup
      (fun θ : AddCircle (2 * Real.pi) ↦
        ((‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re : ℝ) : EReal))
      (nhdsWithin θ₀ {θ₀}ᶜ) < ⊤) :
    dyadicFold (star p * p * f) (2 • θ₀) = 0 := by
  have hp_pi := eq_zero_of_limsup_norm_sq_div_lt_top hf0 hf_pos hlim
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective θ₀
  rw [← coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat, dyadicFold_coe,
    show 2 * t₀ / 2 = t₀ by ring]
  push_cast
  change (2 : ℂ)⁻¹ *
      (star (p (t₀ : AddCircle (2 * Real.pi))) * p (t₀ : AddCircle (2 * Real.pi)) *
          f (t₀ : AddCircle (2 * Real.pi)) +
        star (p ((t₀ : AddCircle (2 * Real.pi)) + (Real.pi : AddCircle (2 * Real.pi)))) *
          p ((t₀ : AddCircle (2 * Real.pi)) + (Real.pi : AddCircle (2 * Real.pi))) *
          f ((t₀ : AddCircle (2 * Real.pi)) + (Real.pi : AddCircle (2 * Real.pi)))) = 0
  rw [hf0, hp_pi]; simp

/-- Strict positivity of `dyadicFold (star p * p * f)` away from `2 • θ₀` when `f` is real-valued
and strictly positive away from `θ₀` and `‖p(θ)‖ ^ 2 + ‖p(θ + π)‖ ^ 2 > 0` everywhere. -/
theorem dyadicFold_symmGalerkin_pos {f p : C(AddCircle (2 * Real.pi), ℂ)}
    {θ₀ : AddCircle (2 * Real.pi)} (hf_im : ∀ θ, (f θ).im = 0)
    (hf_pos : ∀ θ ≠ θ₀, 0 < (f θ).re)
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
    {θ : AddCircle (2 * Real.pi)} (hθ : θ ≠ 2 • θ₀) :
    0 < (dyadicFold (star p * p * f) θ).re := by
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective θ₀
  obtain ⟨h, hh⟩ := QuotientAddGroup.mk_surjective (θ - 2 • (t₀ : AddCircle (2 * Real.pi)))
  have h2t : (2 • (t₀ : AddCircle (2 * Real.pi))) = ((2 * t₀ : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [two_nsmul, ← QuotientAddGroup.mk_add, ← two_mul]
  have hθ_eq : θ = ((2 * t₀ + h : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [QuotientAddGroup.mk_add, ← h2t, hh, add_sub_cancel]
  have hh_ne : (h : AddCircle (2 * Real.pi)) ≠ 0 := by
    intro hh0
    apply hθ
    rw [hθ_eq, QuotientAddGroup.mk_add, hh0, add_zero, ← h2t]
  let φ₁ : AddCircle (2 * Real.pi) := ((t₀ + h / 2 : ℝ) : AddCircle (2 * Real.pi))
  let φ₂ : AddCircle (2 * Real.pi) := φ₁ + (Real.pi : AddCircle (2 * Real.pi))
  have hφ₁_ne : φ₁ ≠ (t₀ : AddCircle (2 * Real.pi)) := by
    intro heq
    have hhalf0 : ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      have heq' : (t₀ : AddCircle (2 * Real.pi)) + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) =
          (t₀ : AddCircle (2 * Real.pi)) := by
        dsimp only [φ₁] at heq; rw [QuotientAddGroup.mk_add] at heq; exact heq
      exact add_left_cancel (heq'.trans (add_zero _).symm)
    apply hh_ne
    have h2 : 2 • ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by rw [hhalf0, smul_zero]
    rwa [← coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat, show 2 * (h / 2) = h by ring] at h2
  have hφ₂_ne : φ₂ ≠ (t₀ : AddCircle (2 * Real.pi)) := by
    intro heq
    have hhalf0 : ((h / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      have heq' : (t₀ : AddCircle (2 * Real.pi)) +
          ((h / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (t₀ : AddCircle (2 * Real.pi)) := by
        dsimp only [φ₂, φ₁] at heq
        rw [QuotientAddGroup.mk_add, add_assoc, ← QuotientAddGroup.mk_add] at heq
        exact heq
      exact add_left_cancel (heq'.trans (add_zero _).symm)
    apply hh_ne
    have h2 : 2 • ((h / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [hhalf0, smul_zero]
    rwa [← coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
      show 2 * (h / 2 + Real.pi) = h + 2 * Real.pi by ring, coe_add_period] at h2
  have hre : (dyadicFold (star p * p * f) θ).re =
      (‖p φ₁‖ ^ 2 * (f φ₁).re + ‖p φ₂‖ ^ 2 * (f φ₂).re) / 2 := by
    rw [hθ_eq, dyadicFold_coe, show (2 * t₀ + h) / 2 = t₀ + h / 2 by ring]
    have h2 : (((t₀ + h / 2 + Real.pi : ℝ)) : AddCircle (2 * Real.pi)) = φ₂ := by
      dsimp only [φ₂, φ₁]; rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, add_assoc]
    rw [h2, symmGalerkin_apply_eq hf_im φ₁, symmGalerkin_apply_eq hf_im φ₂]
    have hc : (2 : ℂ)⁻¹ * (((‖p φ₁‖ ^ 2 * (f φ₁).re : ℝ) : ℂ) +
        ((‖p φ₂‖ ^ 2 * (f φ₂).re : ℝ) : ℂ)) =
        (((‖p φ₁‖ ^ 2 * (f φ₁).re + ‖p φ₂‖ ^ 2 * (f φ₂).re) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
  rw [hre]
  have hf₁ := hf_pos φ₁ hφ₁_ne
  have hf₂ := hf_pos φ₂ hφ₂_ne
  have hp₁ := hp φ₁
  rcases eq_or_lt_of_le (sq_nonneg ‖p φ₁‖) with hp0 | hp_pos
  · have hp₂_pos : 0 < ‖p φ₂‖ ^ 2 := by linarith
    exact half_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (sq_nonneg _) hf₁.le) (mul_pos hp₂_pos hf₂))
  · exact half_pos (add_pos_of_pos_of_nonneg
      (mul_pos hp_pos hf₁) (mul_nonneg (sq_nonneg _) hf₂.le))

private lemma exists_symmGalerkin_leading_tendsto {f p : C(AddCircle (2 * Real.pi), ℂ)}
    {θ₀ : AddCircle (2 * Real.pi)} (hf : IsTrigPoly f) (hp_trig : IsTrigPoly p)
    (hf_im : ∀ θ, (f θ).im = 0) (hf0 : f θ₀ = 0)
    (hf_pos : ∀ θ ≠ θ₀, 0 < (f θ).re)
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
    (hlim : Filter.limsup
      (fun θ : AddCircle (2 * Real.pi) ↦
        ((‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re : ℝ) : EReal))
      (nhdsWithin θ₀ {θ₀}ᶜ) < ⊤) :
    ∃ (s : ℕ) (a a_hat : ℝ),
      trigVanishingOrder f θ₀ = 2 * s ∧ 0 < a ∧ 0 < a_hat ∧
      Filter.Tendsto
        (fun h : ℝ ↦ (f (θ₀ + (h : AddCircle (2 * Real.pi)))).re / h ^ (2 * s))
        (nhdsWithin 0 {0}ᶜ) (nhds a) ∧
      Filter.Tendsto
        (fun h : ℝ ↦
          (dyadicFold (star p * p * f)
            (2 • θ₀ + (h : AddCircle (2 * Real.pi)))).re / h ^ (2 * s))
        (nhdsWithin 0 {0}ᶜ) (nhds a_hat) := by
  have hf_ne : f ≠ 0 := by
    intro hf_zero
    have hpos := hf_pos (θ₀ + (Real.pi : AddCircle (2 * Real.pi)))
      (by simpa using pi_ne_zero_addCircle)
    simp [hf_zero] at hpos
  obtain ⟨s, hs, a, ha_pos, ha_lim⟩ :=
    exists_even_vanishingOrder_of_nonneg hf hf_ne hf_im (re_nonneg_of_punctured_pos hf_pos) θ₀
  obtain ⟨L, hL_nonneg, hL_lim⟩ :=
    exists_tendsto_norm_sq_div_of_isTrigPoly hf
      (isTrigPoly_translate hp_trig (Real.pi : AddCircle (2 * Real.pi)))
      hf_im hf_pos hlim
  have hp_pi0 : p (θ₀ + (Real.pi : AddCircle (2 * Real.pi))) = 0 :=
    eq_zero_of_limsup_norm_sq_div_lt_top hf0 hf_pos hlim
  have hp0_pos : 0 < ‖p θ₀‖ ^ 2 := by
    have hsum := hp θ₀
    simpa [hp_pi0] using hsum
  have hf_pi_pos : 0 < (f (θ₀ + (Real.pi : AddCircle (2 * Real.pi)))).re :=
    hf_pos _ (by simpa using pi_ne_zero_addCircle)
  have hhalf_map : Filter.Tendsto (fun h : ℝ ↦ h / 2)
      (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        |>.trans_eq (by simp),
        eventually_nhdsWithin_of_forall fun h hh ↦ div_ne_zero hh two_ne_zero⟩
  have hθ_half_map : Filter.Tendsto
      (fun h : ℝ ↦ θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))
      (nhdsWithin 0 {0}ᶜ) (nhdsWithin θ₀ {θ₀}ᶜ) :=
    (tendsto_add_coe_nhdsWithin_zero θ₀).comp hhalf_map
  have ha_half : Filter.Tendsto
      (fun h : ℝ ↦ (f (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))).re / h ^ (2 * s))
      (nhdsWithin 0 {0}ᶜ) (nhds (a * ((2 : ℝ) ^ (2 * s))⁻¹)) := by
    have hcomp := (ha_lim.comp hhalf_map).mul
      (tendsto_const_nhds (x := ((2 : ℝ) ^ (2 * s))⁻¹))
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh0
    dsimp only [Function.comp_def]
    rw [div_pow]
    field_simp [pow_ne_zero (2 * s) hh0]
  have hp_cont : Filter.Tendsto
      (fun h : ℝ ↦ ‖p (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))‖ ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (‖p θ₀‖ ^ 2)) := by
    have hc : Continuous fun h : ℝ ↦
        ‖p (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))‖ ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hf_pi_cont : Filter.Tendsto
      (fun h : ℝ ↦
        (f (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) +
          (Real.pi : AddCircle (2 * Real.pi)))).re)
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((f (θ₀ + (Real.pi : AddCircle (2 * Real.pi)))).re)) := by
    have hc : Continuous fun h : ℝ ↦
        (f (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) +
          (Real.pi : AddCircle (2 * Real.pi)))).re :=
      Complex.continuous_re.comp (f.continuous.comp (by fun_prop))
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hL_half : Filter.Tendsto
      (fun h : ℝ ↦
        ‖p (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) +
          (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 /
        (f (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))).re)
      (nhdsWithin 0 {0}ᶜ) (nhds L) :=
    hL_lim.comp hθ_half_map
  let a_hat : ℝ :=
    (‖p θ₀‖ ^ 2 * (a * ((2 : ℝ) ^ (2 * s))⁻¹) +
      L * (a * ((2 : ℝ) ^ (2 * s))⁻¹) *
        (f (θ₀ + (Real.pi : AddCircle (2 * Real.pi)))).re) / 2
  have ha_hat_pos : 0 < a_hat := by
    have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ (2 * s))⁻¹ := inv_pos.mpr (by positivity)
    have hterm1 : 0 < ‖p θ₀‖ ^ 2 * (a * ((2 : ℝ) ^ (2 * s))⁻¹) :=
      mul_pos hp0_pos (mul_pos ha_pos hpow_pos)
    have hterm2 : 0 ≤ L * (a * ((2 : ℝ) ^ (2 * s))⁻¹) *
        (f (θ₀ + (Real.pi : AddCircle (2 * Real.pi)))).re :=
      mul_nonneg (mul_nonneg hL_nonneg (mul_nonneg ha_pos.le hpow_pos.le)) hf_pi_pos.le
    exact half_pos (add_pos_of_pos_of_nonneg hterm1 hterm2)
  refine ⟨s, a, a_hat, hs, ha_pos, ha_hat_pos, ha_lim, ?_⟩
  have hsum_lim : Filter.Tendsto
      (fun h : ℝ ↦
        (‖p (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))‖ ^ 2 *
          ((f (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))).re / h ^ (2 * s)) +
        (‖p (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) +
            (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 /
          (f (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))).re) *
          ((f (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))).re / h ^ (2 * s)) *
          (f (θ₀ + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) +
            (Real.pi : AddCircle (2 * Real.pi)))).re) / 2)
      (nhdsWithin 0 {0}ᶜ) (nhds a_hat) :=
    ((hp_cont.mul ha_half).add ((hL_half.mul ha_half).mul hf_pi_cont)).div_const 2
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective θ₀
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds (a := -Real.pi) (b := 2 * Real.pi) (x := 0)
        (by linarith [Real.pi_pos]) Real.two_pi_pos)]
    with h hh0 hhIoo
  have hhalf_mem : h / 2 ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [hhIoo.1, Real.pi_pos], by linarith [hhIoo.2]⟩
  have hθ'_ne : (t₀ : AddCircle (2 * Real.pi)) +
      ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) ≠ (t₀ : AddCircle (2 * Real.pi)) := by
    intro hEq
    have hc0 : ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) = (0 : ℝ) := by
      simpa using add_left_cancel (hEq.trans (add_zero _).symm)
    exact div_ne_zero hh0 two_ne_zero
      (coe_injOn_Ioo hhalf_mem ⟨by linarith [Real.pi_pos], Real.pi_pos⟩ hc0)
  have hf'_pos : 0 < (f ((t₀ : AddCircle (2 * Real.pi)) +
      ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))).re := hf_pos _ hθ'_ne
  have hfold_re :
      (dyadicFold (star p * p * f)
        (2 • (t₀ : AddCircle (2 * Real.pi)) + (h : AddCircle (2 * Real.pi)))).re =
      (‖p ((t₀ : AddCircle (2 * Real.pi)) + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))‖ ^ 2 *
          (f ((t₀ : AddCircle (2 * Real.pi)) + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))).re +
        ‖p ((t₀ : AddCircle (2 * Real.pi)) + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) +
            (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 *
          (f ((t₀ : AddCircle (2 * Real.pi)) + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) +
            (Real.pi : AddCircle (2 * Real.pi)))).re) / 2 := by
    have hshift : ((t₀ + h / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        (t₀ : AddCircle (2 * Real.pi)) + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) +
          (Real.pi : AddCircle (2 * Real.pi)) := by
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add]
    rw [← coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat, ← QuotientAddGroup.mk_add, dyadicFold_coe,
      show (2 * t₀ + h) / 2 = t₀ + h / 2 by ring, hshift, QuotientAddGroup.mk_add]
    simp only [symmGalerkin_apply_eq hf_im]
    have hc : (2 : ℂ)⁻¹ *
        (((‖p ((t₀ : AddCircle (2 * Real.pi)) + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))‖ ^ 2 *
            (f ((t₀ : AddCircle (2 * Real.pi)) +
              ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))).re : ℝ) : ℂ) +
          ((‖p ((t₀ : AddCircle (2 * Real.pi)) + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) +
              (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 *
            (f ((t₀ : AddCircle (2 * Real.pi)) + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) +
              (Real.pi : AddCircle (2 * Real.pi)))).re : ℝ) : ℂ)) =
        (((‖p ((t₀ : AddCircle (2 * Real.pi)) + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))‖ ^ 2 *
            (f ((t₀ : AddCircle (2 * Real.pi)) +
              ((h / 2 : ℝ) : AddCircle (2 * Real.pi)))).re +
          ‖p ((t₀ : AddCircle (2 * Real.pi)) + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) +
              (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 *
            (f ((t₀ : AddCircle (2 * Real.pi)) + ((h / 2 : ℝ) : AddCircle (2 * Real.pi)) +
              (Real.pi : AddCircle (2 * Real.pi)))).re) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
  rw [hfold_re]
  field_simp [hf'_pos.ne', pow_ne_zero (2 * s) hh0]

/-- Symmetric Galerkin symbol folding preserves the exact analytic vanishing order:
`trigVanishingOrder (dyadicFold (star p * p * f)) (2 • θ₀) = trigVanishingOrder f θ₀`. -/
theorem dyadicFold_symmGalerkin_vanishingOrder {f p : C(AddCircle (2 * Real.pi), ℂ)}
    {θ₀ : AddCircle (2 * Real.pi)} (hf : IsTrigPoly f) (hp_trig : IsTrigPoly p)
    (hf_im : ∀ θ, (f θ).im = 0) (hf0 : f θ₀ = 0)
    (hf_pos : ∀ θ ≠ θ₀, 0 < (f θ).re)
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
    (hlim : Filter.limsup
      (fun θ : AddCircle (2 * Real.pi) ↦
        ((‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re : ℝ) : EReal))
      (nhdsWithin θ₀ {θ₀}ᶜ) < ⊤) :
    trigVanishingOrder (dyadicFold (star p * p * f)) (2 • θ₀) = trigVanishingOrder f θ₀ := by
  obtain ⟨s, _, a_hat, hs, _, ha_hat_pos, _, ha_hat_lim⟩ :=
    exists_symmGalerkin_leading_tendsto hf hp_trig hf_im hf0 hf_pos hp hlim
  let f_hat := dyadicFold (star p * p * f)
  have hf_hat_trig : IsTrigPoly f_hat := ((hp_trig.star.mul hp_trig).mul hf).dyadicFold
  have hf_hat_im : ∀ x, (f_hat x).im = 0 :=
    im_dyadicFold_eq_zero fun x ↦ by
      rw [symmGalerkin_apply_eq hf_im, Complex.ofReal_im]
  have hf_hat_ne : f_hat ≠ 0 := by
    intro h0
    have hpos := dyadicFold_symmGalerkin_pos hf_im hf_pos hp
      (θ := 2 • θ₀ + (Real.pi : AddCircle (2 * Real.pi))) (by simpa using pi_ne_zero_addCircle)
    simp [f_hat, h0] at hpos
  rw [hs, trigVanishingOrder_eq_iff hf_hat_trig hf_hat_ne (2 • θ₀) (2 * s)]
  refine ⟨(a_hat : ℂ), Complex.ofReal_ne_zero.mpr ha_hat_pos.ne', ?_⟩
  have hc_lim := (Complex.continuous_ofReal.tendsto a_hat).comp ha_hat_lim
  refine hc_lim.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only [Function.comp_apply]
  have hfx : f_hat (2 • θ₀ + (h : AddCircle (2 * Real.pi))) =
      ((f_hat (2 • θ₀ + (h : AddCircle (2 * Real.pi)))).re : ℂ) :=
    Complex.ext rfl (hf_hat_im _)
  change (((f_hat (2 • θ₀ + (h : AddCircle (2 * Real.pi)))).re / h ^ (2 * s) : ℝ) : ℂ) =
    f_hat (2 • θ₀ + (h : AddCircle (2 * Real.pi))) / (h : ℂ) ^ (2 * s)
  conv_rhs => rw [hfx]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_div]

/-- At `θ₀ = 0`, the ratio `Re f(θ) / Re (dyadicFold (star p * p * f) θ)` converges to a strictly
positive finite limit `c > 0` as `θ → 0` (`θ ≠ 0`), and its `EReal`-valued `limsup` equals `c`. -/
theorem exists_tendsto_div_dyadicFold_symmGalerkin {f p : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) (hp_trig : IsTrigPoly p) (hf_im : ∀ θ, (f θ).im = 0)
    (hf0 : f 0 = 0)
    (hf_pos : ∀ θ : AddCircle (2 * Real.pi), θ ≠ 0 → 0 < (f θ).re)
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
    (hlim : Filter.limsup
      (fun θ : AddCircle (2 * Real.pi) ↦
        ((‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re : ℝ) : EReal))
      (nhdsWithin 0 {0}ᶜ) < ⊤) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun θ : AddCircle (2 * Real.pi) ↦
          (f θ).re / (dyadicFold (star p * p * f) θ).re)
        (nhdsWithin 0 {0}ᶜ) (nhds c) ∧
      Filter.limsup
        (fun θ : AddCircle (2 * Real.pi) ↦
          (((f θ).re / (dyadicFold (star p * p * f) θ).re : ℝ) : EReal))
        (nhdsWithin 0 {0}ᶜ) = (c : EReal) := by
  obtain ⟨s, a, a_hat, _, ha_pos, ha_hat_pos, ha_lim, ha_hat_lim⟩ :=
    exists_symmGalerkin_leading_tendsto (θ₀ := 0) hf hp_trig hf_im hf0 hf_pos hp hlim
  simp only [smul_zero, zero_add] at ha_lim ha_hat_lim
  have hdiv_real : Filter.Tendsto
      (fun h : ℝ ↦
        (f (h : AddCircle (2 * Real.pi))).re /
          (dyadicFold (star p * p * f) (h : AddCircle (2 * Real.pi))).re)
      (nhdsWithin 0 {0}ᶜ) (nhds (a / a_hat)) := by
    refine (ha_lim.div ha_hat_lim ha_hat_pos.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh0
    dsimp only [Pi.div_apply]
    field_simp [pow_ne_zero (2 * s) hh0]
  have hdiv_circle : Filter.Tendsto
      (fun θ : AddCircle (2 * Real.pi) ↦ (f θ).re / (dyadicFold (star p * p * f) θ).re)
      (nhdsWithin 0 {0}ᶜ) (nhds (a / a_hat)) := by
    rw [← map_add_coe_nhdsWithin_zero 0, Filter.tendsto_map'_iff]
    simpa [Function.comp_def] using hdiv_real
  have hneBot := nhdsWithin_addCircle_neBot 0
  have hlimsup : Filter.limsup
      (fun θ : AddCircle (2 * Real.pi) ↦
        (((f θ).re / (dyadicFold (star p * p * f) θ).re : ℝ) : EReal))
      (nhdsWithin 0 {0}ᶜ) = ((a / a_hat : ℝ) : EReal) :=
    (EReal.tendsto_coe.mpr hdiv_circle).limsup_eq
  exact ⟨a / a_hat, div_pos ha_pos ha_hat_pos, hdiv_circle, hlimsup⟩

end AddCircle

end PaperLib
