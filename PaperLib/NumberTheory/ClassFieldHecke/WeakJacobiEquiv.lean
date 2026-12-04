module

public import PaperLib.NumberTheory.ClassFieldHecke.JacobiPolarCount
public import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiGenerators
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Eichler–Zagier Isomorphism and Dimension Formula for Weak Jacobi Forms

Proves evenness of weight-`0` weak Jacobi forms (`TauCeti.IsWeakJacobiFormZero.even`), constructs
the Eichler–Zagier `ℂ`-linear isomorphism `TauCeti.weakJacobiEquiv` from `weakJacobiSubmodule m`
onto `∀ j : Fin (m + 1), ModularForm (CongruenceSubgroup.Gamma 1) (2 * (j : ℕ))`, deduces
`TauCeti.exists_hasJacobiSeries_of_mem`, `TauCeti.weakJacobiSubmodule_finiteDimensional`, and the
exact dimension formula `TauCeti.finrank_weakJacobiSubmodule`.

## Main declarations

- `TauCeti.IsWeakJacobiFormZero.even`
- `TauCeti.weakJacobiEquiv`, `TauCeti.weakJacobiEquiv_symm_eq`,
  `TauCeti.eichlerZagierMap_weakJacobiEquiv`, `TauCeti.weakJacobiEquiv_eichlerZagierMap`
- `TauCeti.exists_hasJacobiSeries_of_mem`
- `TauCeti.weakJacobiSubmodule_finiteDimensional`, `TauCeti.finrank_weakJacobiSubmodule`
-/

public section

open Complex Filter Finset MeasureTheory Topology
open UpperHalfPlane hiding I
open scoped BigOperators Manifold Matrix MatrixGroups ModularForm Real

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti

/-! ### 1. Evenness and Fixed-$\tau$ Eichler–Zagier Decomposition -/

section FixedTauDecomposition

private lemma neg_one_smul_eq (τ : ℍ) : (-1 : SL(2, ℤ)) • τ = τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero, map_neg, map_one, map_zero,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero]
  ring

/-- Every weight-`0` weak Jacobi form is even in `z`. -/
theorem IsWeakJacobiFormZero.even {m : ℕ} {φ : ℍ → ℂ → ℂ} (hφ : IsWeakJacobiFormZero m φ)
    (τ : ℍ) (z : ℂ) : φ τ (-z) = φ τ z := by
  have h := ((isWeakJacobiFormZero_iff m φ).mp hφ).2.2.1 (-1 : SL(2, ℤ)) τ z
  rw [neg_one_smul_eq] at h
  simpa [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), div_neg, div_one] using h

private structure IsJacobiSlice (m : ℕ) (τ : ℍ) (h : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ h
  even : ∀ z : ℂ, h (-z) = h z
  elliptic : ∀ (lam mu : ℤ) (z : ℂ),
    h (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
      exp (-2 * π * I * (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * h z

private lemma isJacobiSlice_of_weak {m : ℕ} {φ : ℍ → ℂ → ℂ} (hφ : IsWeakJacobiFormZero m φ)
    (τ : ℍ) : IsJacobiSlice m τ (φ τ) :=
  let ⟨_, hz, _, hell, _⟩ := (isWeakJacobiFormZero_iff m φ).mp hφ
  ⟨hz τ, hφ.even τ, fun lam mu z ↦ hell lam mu τ z⟩

private lemma deriv_zero_of_even {h : ℂ → ℂ} (hd : Differentiable ℂ h) (he : ∀ z, h (-z) = h z) :
    deriv h 0 = 0 := by
  have h0 : HasDerivAt h (deriv h 0) 0 := (hd 0).hasDerivAt
  have h0' : HasDerivAt h (deriv h 0) (-(0 : ℂ)) := by simpa using h0
  have hneg : HasDerivAt (fun z ↦ h (-z)) (-deriv h 0) 0 := by
    simpa [Function.comp_def, mul_neg_one] using h0'.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  rw [show (fun z ↦ h (-z)) = h from funext he] at hneg
  have hu := hneg.unique h0
  linear_combination -hu / 2

private lemma liouville_index_zero {τ : ℍ} {h : ℂ → ℂ} (hh : IsJacobiSlice 0 τ h) (z : ℂ) :
    h z = h 0 := by
  let P : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)
  have hPcont : Continuous P := by fun_prop
  have hK : IsCompact (P '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image hPcont
  have hbddK : Bornology.IsBounded (h '' (P '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))) :=
    (hK.image hh.diff.continuous).isBounded
  have hsub : Set.range h ⊆ h '' (P '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
    rintro _ ⟨w, rfl⟩
    let x : ℝ := w.im / τ.im
    let y : ℝ := w.re - x * τ.re
    let a : ℤ := ⌊x⌋
    let b : ℤ := ⌊y⌋
    let w₀ : ℂ := P (x - (a : ℝ), y - (b : ℝ))
    have hw_eq : w = w₀ + (a : ℂ) * (τ : ℂ) + (b : ℂ) := by
      apply Complex.ext
      · simp [w₀, P, y]; ring
      · simp only [w₀, P, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
        have hx : x * (τ : ℂ).im = w.im := div_mul_cancel₀ w.im τ.im_pos.ne'
        rw [sub_mul]; linarith
    have hw₀_mem : w₀ ∈ P '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      ⟨(x - (a : ℝ), y - (b : ℝ)),
        ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
         ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩⟩, rfl⟩
    have hval : h w = h w₀ := by
      rw [hw_eq, hh.elliptic a b w₀]; simp
    exact ⟨w₀, hw₀_mem, hval.symm⟩
  exact hh.diff.apply_eq_apply_of_bounded (hbddK.subset hsub) z 0

private lemma exists_sq_factor {h : ℂ → ℂ} (hd : Differentiable ℂ h)
    (h0 : h 0 = 0) (hd0 : deriv h 0 = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z : ℂ, h z = z ^ 2 * g z) ∧
      iteratedDeriv 2 h 0 = 2 * g 0 := by
  let h₁ : ℂ → ℂ := dslope h 0
  have hh₁_diff : Differentiable ℂ h₁ := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hd.differentiableOn)
  have hh₁_0 : h₁ 0 = 0 := by simp [h₁, dslope_same, hd0]
  have hh₁_eq : ∀ z : ℂ, h z = z * h₁ z := fun z ↦ by
    have := sub_smul_dslope h 0 z; simp only [sub_zero, h0, smul_eq_mul] at this
    exact this.symm
  let g : ℂ → ℂ := dslope h₁ 0
  have hg_diff : Differentiable ℂ g := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hh₁_diff.differentiableOn)
  have hg_eq : ∀ z : ℂ, h z = z ^ 2 * g z := fun z ↦ by
    have := sub_smul_dslope h₁ 0 z; simp only [sub_zero, hh₁_0, smul_eq_mul] at this
    rw [hh₁_eq z, ← this]; ring
  refine ⟨g, hg_diff, hg_eq, ?_⟩
  have hfn : h = fun z ↦ z ^ 2 * g z := funext hg_eq
  rw [hfn, iteratedDeriv_fun_mul (n := 2) (by fun_prop) ((hg_diff.contDiff (n := 2)).contDiffAt)]
  simp [Finset.sum_range_succ]

private lemma lattice_avoid_eventually (τ : ℍ) (z : ℂ) :
    ∃ᶠ w in 𝓝[≠] z, jacobiPhiNegTwo τ w ≠ 0 := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hev : ∀ᶠ w in 𝓝[≠] z, jacobiPhiNegTwo τ w = 0 := hnot.mono fun _ h ↦ not_not.mp h
  have han : AnalyticOnNhd ℂ (jacobiPhiNegTwo τ) Set.univ :=
    (differentiable_jacobiPhiNegTwo_z τ).differentiableOn.analyticOnNhd isOpen_univ
  have hall : Set.EqOn (jacobiPhiNegTwo τ) 0 Set.univ :=
    han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ z)
      hev.frequently
  have hhalf := hall (Set.mem_univ (1 / 2 : ℂ))
  have hne : jacobiPhiNegTwo τ (1 / 2) ≠ 0 := by
    intro h0
    obtain ⟨a, b, hab⟩ := (jacobiPhiNegTwo_eq_zero_iff τ (1 / 2)).mp h0
    have him := congrArg Complex.im hab
    simp only [one_div, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, Complex.add_im,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero] at him
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp him.symm with h | hτ
      · exact_mod_cast h
      · exact absurd hτ τ.im_pos.ne'
    subst ha0
    have hre := congrArg Complex.re hab
    simp only [Int.cast_zero, zero_mul, zero_add, Complex.intCast_re] at hre
    have h2b : (1 : ℤ) = 2 * b := by
      exact_mod_cast (show (1 : ℝ) = 2 * (b : ℝ) by
        have : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
        linarith)
    omega
  exact hne hhalf

private lemma dense_jacobiPhiNegTwo_ne_zero (τ : ℍ) :
    Dense {z : ℂ | jacobiPhiNegTwo τ z ≠ 0} := by
  intro z
  rw [mem_closure_iff_frequently]
  exact (lattice_avoid_eventually τ z).filter_mono nhdsWithin_le_nhds

private lemma exists_div_jacobiPhiNegTwo {m : ℕ} {τ : ℍ} {h : ℂ → ℂ}
    (hh : IsJacobiSlice (m + 1) τ h) (h0 : h 0 = 0) :
    ∃ q : ℂ → ℂ, IsJacobiSlice m τ q ∧ ∀ z : ℂ, h z = jacobiPhiNegTwo τ z * q z := by
  obtain ⟨h₂, hh₂_diff, hh₂_eq, _⟩ :=
    exists_sq_factor hh.diff h0 (deriv_zero_of_even hh.diff hh.even)
  obtain ⟨p₂, hp₂_diff, hp₂_eq, hp₂_d2⟩ := exists_sq_factor
    (differentiable_jacobiPhiNegTwo_z τ) (jacobiPhiNegTwo_zero τ) (deriv_jacobiPhiNegTwo_zero τ)
  have hp₂_0 : p₂ 0 ≠ 0 := by
    rw [iteratedDeriv_two_jacobiPhiNegTwo_zero] at hp₂_d2
    have hval : p₂ 0 = (2 * π * I) ^ 2 := by linear_combination -hp₂_d2 / 2
    rw [hval]; exact pow_ne_zero 2 (by simp [Real.pi_ne_zero, I_ne_zero])
  let q : ℂ → ℂ := fun z ↦ limUnder (𝓝[≠] z) (fun u ↦ h u / jacobiPhiNegTwo τ u)
  have hloc : ∀ z : ℂ, ∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧
      ∀ᶠ v in 𝓝 z, q v = g v ∧ h v = jacobiPhiNegTwo τ v * g v := by
    intro z
    by_cases hz : jacobiPhiNegTwo τ z = 0
    · obtain ⟨a, b, hab⟩ := (jacobiPhiNegTwo_eq_zero_iff τ z).mp hz
      let g : ℂ → ℂ := fun v ↦
        exp (-2 * π * I * (m : ℂ) * ((a : ℂ) ^ 2 * (τ : ℂ) + 2 * (a : ℂ) * (v - z))) *
          (h₂ (v - z) / p₂ (v - z))
      have hne_nhds : ∀ᶠ v in 𝓝 z, p₂ (v - z) ≠ 0 :=
        ((hp₂_diff.continuous.comp (continuous_id.sub continuous_const)).continuousAt).eventually_ne
          (by simpa using hp₂_0)
      have hdiv_eq : ∀ v, p₂ (v - z) ≠ 0 → v ≠ z → h v / jacobiPhiNegTwo τ v = g v :=
        fun v hpv hvn ↦ by
          have hv_write : v = (v - z) + (a : ℂ) * (τ : ℂ) + (b : ℂ) := by rw [hab]; ring
          have hvz_ne : (v - z) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hvn)
          conv_lhs => rw [hv_write]
          rw [hh.elliptic a b (v - z), jacobiPhiNegTwo_elliptic a b τ (v - z),
            hh₂_eq (v - z), hp₂_eq (v - z)]
          have hexp :
              exp (-2 * π * I * ((m + 1 : ℕ) : ℂ) *
                  ((a : ℂ) ^ 2 * (τ : ℂ) + 2 * (a : ℂ) * (v - z))) /
                exp (-2 * π * I * ((1 : ℕ) : ℂ) *
                  ((a : ℂ) ^ 2 * (τ : ℂ) + 2 * (a : ℂ) * (v - z))) =
              exp (-2 * π * I * (m : ℂ) * ((a : ℂ) ^ 2 * (τ : ℂ) + 2 * (a : ℂ) * (v - z))) := by
            rw [← Complex.exp_sub]; congr 1; push_cast; ring
          simp only [g]
          rw [mul_div_mul_comm, hexp, mul_div_mul_left _ _ hvz_ne]
      have hprod_eq : ∀ v, p₂ (v - z) ≠ 0 → h v = jacobiPhiNegTwo τ v * g v := fun v hpv ↦ by
        by_cases hvn : v = z
        · subst hvn; rw [hz, zero_mul, hab]
          have h1 := hh.elliptic a b 0
          simp only [zero_add, h0, mul_zero] at h1
          exact h1
        · have hphi_ne : jacobiPhiNegTwo τ v ≠ 0 := by
            rw [show v = (v - z) + (a : ℂ) * (τ : ℂ) + (b : ℂ) by rw [hab]; ring,
              jacobiPhiNegTwo_elliptic, hp₂_eq (v - z)]
            exact mul_ne_zero (exp_ne_zero _)
              (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hvn)) hpv)
          rw [← hdiv_eq v hpv hvn, mul_div_cancel₀ _ hphi_ne]
      have hg_diff : DifferentiableAt ℂ g z := by
        have hsub : Differentiable ℂ (fun v : ℂ ↦ v - z) :=
          differentiable_id.sub (differentiable_const z)
        have h2 : DifferentiableAt ℂ (fun v ↦ h₂ (v - z) / p₂ (v - z)) z :=
          (hh₂_diff.comp hsub z).div (hp₂_diff.comp hsub z) (by simpa using hp₂_0)
        have h3 : DifferentiableAt ℂ (fun v ↦
            exp (-2 * π * I * (m : ℂ) * ((a : ℂ) ^ 2 * (τ : ℂ) + 2 * (a : ℂ) * (v - z)))) z := by
          fun_prop
        exact h3.mul h2
      obtain ⟨U, hU_sub, hU_open, hzU⟩ := eventually_nhds_iff.mp hne_nhds
      refine ⟨g, hg_diff, Filter.mem_of_superset (hU_open.mem_nhds hzU) fun v hv ↦ ?_⟩
      have hg_cont : ContinuousAt g v := by
        have h1 : ContinuousAt (fun u ↦ u - z) v := continuousAt_id.sub continuousAt_const
        have h2 : ContinuousAt (fun u ↦ h₂ (u - z) / p₂ (u - z)) v :=
          ((hh₂_diff.continuous.continuousAt).comp h1).div
            ((hp₂_diff.continuous.continuousAt).comp h1) (hU_sub v hv)
        have h3 : ContinuousAt (fun u ↦
            exp (-2 * π * I * (m : ℂ) * ((a : ℂ) ^ 2 * (τ : ℂ) + 2 * (a : ℂ) * (u - z)))) v := by
          fun_prop
        exact h3.mul h2
      have hge' : (fun u ↦ h u / jacobiPhiNegTwo τ u) =ᶠ[𝓝[≠] v] g := by
        by_cases hvz : v = z
        · subst hvz
          exact eventually_nhdsWithin_iff.mpr
            (Filter.mem_of_superset (hU_open.mem_nhds hv)
              fun u hu huz ↦ hdiv_eq u (hU_sub u hu) huz)
        · have hne_z : {u : ℂ | u ≠ z} ∈ 𝓝 v := isOpen_ne.mem_nhds hvz
          exact eventually_nhdsWithin_iff.mpr
            (Filter.mem_of_superset (Filter.inter_mem (hU_open.mem_nhds hv) hne_z)
              fun u ⟨hu, huz⟩ _ ↦ hdiv_eq u (hU_sub u hu) huz)
      have htend : Tendsto (fun u ↦ h u / jacobiPhiNegTwo τ u) (𝓝[≠] v) (𝓝 (g v)) :=
        (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hge'.symm
      exact ⟨htend.limUnder_eq, hprod_eq v (hU_sub v hv)⟩
    · let g : ℂ → ℂ := fun v ↦ h v / jacobiPhiNegTwo τ v
      have hne_nhds : ∀ᶠ v in 𝓝 z, jacobiPhiNegTwo τ v ≠ 0 :=
        (differentiable_jacobiPhiNegTwo_z τ).continuous.continuousAt.eventually_ne hz
      obtain ⟨U, hU_sub, hU_open, hzU⟩ := eventually_nhds_iff.mp hne_nhds
      refine ⟨g, (hh.diff z).div (differentiable_jacobiPhiNegTwo_z τ z) hz,
        Filter.mem_of_superset (hU_open.mem_nhds hzU) fun v hv ↦ ?_⟩
      have hg_cont : ContinuousAt g v :=
        hh.diff.continuous.continuousAt.div
          (differentiable_jacobiPhiNegTwo_z τ).continuous.continuousAt (hU_sub v hv)
      have htend : Tendsto g (𝓝[≠] v) (𝓝 (g v)) := hg_cont.tendsto.mono_left nhdsWithin_le_nhds
      exact ⟨htend.limUnder_eq, (mul_div_cancel₀ _ (hU_sub v hv)).symm⟩
  have hq_diff : Differentiable ℂ q := fun z ↦ by
    obtain ⟨g, hg, hev⟩ := hloc z
    exact hg.congr_of_eventuallyEq (hev.mono fun _ h ↦ h.1)
  have hmul : ∀ z : ℂ, h z = jacobiPhiNegTwo τ z * q z := fun z ↦ by
    obtain ⟨g, _, hev⟩ := hloc z
    have hz := hev.self_of_nhds
    rw [hz.1, hz.2]
  have hq_even : ∀ z : ℂ, q (-z) = q z := by
    have hcont : Continuous (fun z ↦ q (-z) - q z) :=
      (hq_diff.continuous.comp continuous_neg).sub hq_diff.continuous
    have heq : Set.EqOn (fun z ↦ q (-z) - q z) 0 {z | jacobiPhiNegTwo τ z ≠ 0} := fun z hz ↦ by
      have h1 : jacobiPhiNegTwo τ (-z) * q (-z) = jacobiPhiNegTwo τ z * q z := by
        rw [← hmul (-z), hh.even z, hmul z]
      rw [jacobiPhiNegTwo_neg τ z] at h1
      exact sub_eq_zero.mpr (mul_left_cancel₀ hz h1)
    intro z
    exact sub_eq_zero.mp (congrFun (Continuous.ext_on (dense_jacobiPhiNegTwo_ne_zero τ) hcont
      continuous_const heq) z)
  have hq_ell : ∀ (lam mu : ℤ) (z : ℂ),
      q (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
        exp (-2 * π * I * (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * q z := by
    intro lam mu
    have hcont : Continuous (fun z : ℂ ↦ q (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) -
        exp (-2 * π * I * (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * q z) := by
      have h1 : Continuous (fun z : ℂ ↦ q (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ))) :=
        hq_diff.continuous.comp (by fun_prop)
      have h2 : Continuous (fun z : ℂ ↦
          exp (-2 * π * I * (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z))) := by
        fun_prop
      exact h1.sub (h2.mul hq_diff.continuous)
    have heq : Set.EqOn (fun z : ℂ ↦ q (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) -
        exp (-2 * π * I * (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * q z) 0
        {z | jacobiPhiNegTwo τ z ≠ 0} := fun z hz ↦ by
      have h1 := hmul (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ))
      rw [hh.elliptic lam mu z, jacobiPhiNegTwo_elliptic lam mu τ z, hmul z] at h1
      have hne : exp (-2 * π * I * ((1 : ℕ) : ℂ) *
          ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * jacobiPhiNegTwo τ z ≠ 0 :=
        mul_ne_zero (exp_ne_zero _) hz
      have hexp :
          exp (-2 * π * I * ((m + 1 : ℕ) : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) =
            exp (-2 * π * I * ((1 : ℕ) : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
              exp (-2 * π * I * (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp] at h1
      have h2 : (exp (-2 * π * I * ((1 : ℕ) : ℂ) *
            ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * jacobiPhiNegTwo τ z) *
          q (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
          (exp (-2 * π * I * ((1 : ℕ) : ℂ) *
            ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * jacobiPhiNegTwo τ z) *
          (exp (-2 * π * I * (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * q z) := by
        linear_combination -h1
      exact sub_eq_zero.mpr (mul_left_cancel₀ hne h2)
    intro z
    exact sub_eq_zero.mp (congrFun (Continuous.ext_on (dense_jacobiPhiNegTwo_ne_zero τ) hcont
      continuous_const heq) z)
  exact ⟨q, ⟨hq_diff, hq_even, hq_ell⟩, hmul⟩

private lemma exists_jacobiSlice_decomp (m : ℕ) (τ : ℍ) {h : ℂ → ℂ} (hh : IsJacobiSlice m τ h) :
    ∃ c : Fin (m + 1) → ℂ, ∀ z : ℂ,
      h z = ∑ j : Fin (m + 1),
        c j * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ)) := by
  induction m generalizing h with
  | zero =>
    refine ⟨fun _ ↦ h 0, fun z ↦ ?_⟩
    simp [liouville_index_zero hh z]
  | succ m ih =>
    let c₀ : ℂ := h 0 / (12 : ℂ) ^ (m + 1)
    let h' : ℂ → ℂ := fun z ↦ h z - c₀ * jacobiPhiZero τ z ^ (m + 1)
    have hh' : IsJacobiSlice (m + 1) τ h' := by
      refine ⟨hh.diff.sub (((differentiable_jacobiPhiZero_z τ).pow (m + 1)).const_mul c₀),
        fun z ↦ by simp only [h', hh.even z, jacobiPhiZero_neg],
        fun lam mu z ↦ ?_⟩
      simp only [h', hh.elliptic lam mu z, jacobiPhiZero_elliptic lam mu τ z, mul_pow,
        ← Complex.exp_nat_mul]
      have hexp :
          exp (((m + 1 : ℕ) : ℂ) *
              (-2 * π * I * ((1 : ℕ) : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z))) =
            exp (-2 * π * I * ((m + 1 : ℕ) : ℂ) *
              ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) := by
        congr 1; push_cast; ring
      rw [hexp]; ring
    have hh'0 : h' 0 = 0 := by
      simp only [h', c₀, jacobiPhiZero_zero]
      rw [div_mul_cancel₀ _ (pow_ne_zero (m + 1) (by norm_num : (12 : ℂ) ≠ 0)), sub_self]
    obtain ⟨q, hq, hmul⟩ := exists_div_jacobiPhiNegTwo hh' hh'0
    obtain ⟨c', hc'⟩ := ih hq
    refine ⟨Fin.cons c₀ c', fun z ↦ ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Nat.sub_zero, Fin.cons_succ,
      Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    have hsum : ∑ i : Fin (m + 1),
        c' i * jacobiPhiNegTwo τ z ^ ((i : ℕ) + 1) * jacobiPhiZero τ z ^ (m - (i : ℕ)) =
        jacobiPhiNegTwo τ z * q z := by
      rw [hc' z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ]; ring
    rw [hsum, ← hmul z]; simp only [h']; ring

private lemma jacobiSlice_decomp_unique (m : ℕ) (τ : ℍ) {c₁ c₂ : Fin (m + 1) → ℂ}
    (heq : ∀ z : ℂ,
      ∑ j : Fin (m + 1),
          c₁ j * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ)) =
        ∑ j : Fin (m + 1),
          c₂ j * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ))) :
    c₁ = c₂ := by
  have hzero : ∀ (m : ℕ) (c : Fin (m + 1) → ℂ),
      (∀ z : ℂ, ∑ j : Fin (m + 1),
        c j * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ)) = 0) →
      c = 0 := by
    intro n
    induction n with
    | zero =>
      intro c hc; ext j; fin_cases j
      simpa using hc 0
    | succ n ih =>
      intro c hc
      have h0 : c 0 = 0 := by
        have hz := hc 0
        rw [Fin.sum_univ_succ] at hz
        simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero, jacobiPhiZero_zero,
          Fin.val_succ, jacobiPhiNegTwo_zero, zero_pow (Nat.succ_ne_zero _), mul_zero,
          zero_mul, Finset.sum_const_zero, add_zero] at hz
        exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero (n + 1) (by norm_num : (12 : ℂ) ≠ 0))
      have htail : ∀ z : ℂ, ∑ i : Fin (n + 1),
          c i.succ * jacobiPhiNegTwo τ z ^ (i : ℕ) * jacobiPhiZero τ z ^ (n - (i : ℕ)) = 0 := by
        have hcont : Continuous (fun z : ℂ ↦ ∑ i : Fin (n + 1),
            c i.succ * jacobiPhiNegTwo τ z ^ (i : ℕ) * jacobiPhiZero τ z ^ (n - (i : ℕ))) := by
          have h1 := (differentiable_jacobiPhiNegTwo_z τ).continuous
          have h2 := (differentiable_jacobiPhiZero_z τ).continuous
          fun_prop
        have heq_dense : Set.EqOn (fun z : ℂ ↦ ∑ i : Fin (n + 1),
            c i.succ * jacobiPhiNegTwo τ z ^ (i : ℕ) * jacobiPhiZero τ z ^ (n - (i : ℕ))) 0
            {z | jacobiPhiNegTwo τ z ≠ 0} := fun z hz ↦ by
          have h1 := hc z
          rw [Fin.sum_univ_succ] at h1
          simp only [h0, zero_mul, zero_add, Fin.val_succ, Nat.succ_sub_succ_eq_sub] at h1
          have hfac : jacobiPhiNegTwo τ z * ∑ i : Fin (n + 1),
              c i.succ * jacobiPhiNegTwo τ z ^ (i : ℕ) * jacobiPhiZero τ z ^ (n - (i : ℕ)) = 0 := by
            rw [Finset.mul_sum, ← h1]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [pow_succ]; ring
          exact mul_left_cancel₀ hz (by simpa using hfac)
        intro z
        exact congrFun (Continuous.ext_on (dense_jacobiPhiNegTwo_ne_zero τ) hcont continuous_const
          heq_dense) z
      have hsucc := ih (fun i ↦ c i.succ) htail
      ext j
      refine Fin.cases h0 (fun i ↦ congrFun hsucc i) j
  have hdiff : c₁ - c₂ = 0 := hzero m (c₁ - c₂) fun z ↦ by
    have h1 := heq z
    calc ∑ j : Fin (m + 1),
            (c₁ - c₂) j * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ))
        = (∑ j : Fin (m + 1),
              c₁ j * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ))) -
            (∑ j : Fin (m + 1),
              c₂ j * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [Pi.sub_apply]; ring
      _ = 0 := sub_eq_zero.mpr h1
  exact sub_eq_zero.mp hdiff

end FixedTauDecomposition

/-! ### 2. Eichler–Zagier Isomorphism `weakJacobiEquiv` -/

section EichlerZagierEquiv

private lemma differentiableOn_finsetProd {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert i s hi ih =>
    have heq : (fun z ↦ ∏ j ∈ insert i s, f j z) = fun z ↦ f i z * ∏ j ∈ s, f j z :=
      funext fun z ↦ Finset.prod_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_det_ne_zero_of_indep {α : Type*} :
    ∀ {n : ℕ} (f : Fin n → α → ℂ),
      (∀ c : Fin n → ℂ, (∀ a : α, ∑ j : Fin n, c j * f j a = 0) → c = 0) →
      ∃ x : Fin n → α, (Matrix.of fun k j : Fin n ↦ f j (x k)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, by simp⟩
  | n + 1, f, hf => by
    have hf' : ∀ c : Fin n → ℂ, (∀ a : α, ∑ j : Fin n, c j * f j.succ a = 0) → c = 0 := by
      intro c hc
      have h0 := hf (Fin.cons 0 c) fun a ↦ by
        rw [Fin.sum_univ_succ]; simp [hc a]
      ext j; simpa using congrFun h0 j.succ
    obtain ⟨x₀, hx₀⟩ := exists_det_ne_zero_of_indep (fun j : Fin n ↦ f j.succ) hf'
    let M : α → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      fun a ↦ Matrix.of fun k j ↦ f j (Fin.cons (α := fun _ ↦ α) a x₀ k)
    let Msub : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ :=
      fun j ↦ Matrix.of fun k l ↦ f (j.succAbove l) (x₀ k)
    let c : Fin (n + 1) → ℂ := fun j ↦ (-1 : ℂ) ^ (j : ℕ) * (Msub j).det
    have hdet : ∀ a : α, (M a).det = ∑ j : Fin (n + 1), c j * f j a := fun a ↦ by
      rw [Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : (M a).submatrix Fin.succ j.succAbove = Msub j := by
        ext k l; simp [M, Msub]
      simp only [M, c, Matrix.of_apply, Fin.cons_zero, hsub]; ring
    have hc0 : c 0 ≠ 0 := by
      have hsub0 : Msub 0 = Matrix.of fun k j : Fin n ↦ f j.succ (x₀ k) := by
        ext k l; simp [Msub]
      simp only [c, Fin.val_zero, pow_zero, one_mul, hsub0]
      exact hx₀
    have hex : ∃ a : α, (M a).det ≠ 0 := by
      by_contra hall; push Not at hall
      exact hc0 (by simpa using congrFun (hf c fun a ↦ by rw [← hdet a, hall a]) 0)
    obtain ⟨a, ha⟩ := hex
    exact ⟨Fin.cons (α := fun _ ↦ α) a x₀, ha⟩

private lemma tendsto_im_atImInfty : Tendsto UpperHalfPlane.im atImInfty atTop :=
  Filter.tendsto_atTop.mpr fun A ↦ (UpperHalfPlane.atImInfty_mem _).mpr ⟨A, fun _ h ↦ h⟩

/-- The `q`-parameter `𝕢 1 τ` tends to `0` as `τ → atImInfty`. -/
theorem tendsto_qParam_atImInfty :
    Tendsto (fun τ : ℍ ↦ 𝕢 (1 : ℝ) (τ : ℂ)) atImInfty (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : ∀ τ : ℍ, ‖𝕢 (1 : ℝ) (τ : ℂ)‖ = Real.exp (-2 * π * τ.im) := fun τ ↦ by
    simp only [Function.Periodic.qParam, Complex.norm_exp]
    congr 1; simp [Complex.mul_re]
  simp_rw [hnorm]
  refine Real.tendsto_exp_atBot.comp ?_
  have hneg : Tendsto (fun x : ℝ ↦ (-2 * π) * x) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]) tendsto_id
  exact hneg.comp tendsto_im_atImInfty

private lemma exists_bound_of_summable {ι : Type*} {u : ι → ℂ} (hu : Summable u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ι, ‖u i‖ ≤ K := by
  have ht := hu.tendsto_cofinite_zero.norm
  rw [norm_zero] at ht
  have hev : ∀ᶠ i : ι in cofinite, ‖u i‖ ≤ 1 :=
    (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  rw [Filter.eventually_cofinite] at hev
  let S : Finset ι := hev.toFinset
  refine ⟨1 + ∑ i ∈ S, ‖u i‖, by positivity, fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · linarith [Finset.single_le_sum (f := fun j ↦ ‖u j‖) (fun _ _ ↦ norm_nonneg _) hi]
  · have hnot : ¬ (¬ ‖u i‖ ≤ 1) := by simpa [S, Set.Finite.mem_toFinset] using hi
    push Not at hnot
    linarith [Finset.sum_nonneg (s := S) (f := fun j ↦ ‖u j‖) fun _ _ ↦ norm_nonneg _]

/-- A convergent `q`-series on `ℍ` tends to its constant term `a 0` as `τ → atImInfty`. -/
theorem tendsto_of_hasSum_qParam {F : ℍ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (F τ)) :
    Tendsto F atImInfty (𝓝 (a 0)) := by
  let τ₀ : ℍ := UpperHalfPlane.I
  set r₀ : ℝ := Real.exp (-2 * π) with hr₀_def
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hq₀ : ‖𝕢 (1 : ℝ) (τ₀ : ℂ)‖ = r₀ := by
    simp [Function.Periodic.qParam, Complex.norm_exp, τ₀, hr₀_def, Complex.mul_re]
  obtain ⟨M, hM0, hMbd0⟩ := exists_bound_of_summable (ha τ₀).summable
  have hMbd : ∀ n : ℕ, ‖a n‖ * r₀ ^ n ≤ M := fun n ↦ by
    simpa only [norm_mul, norm_pow, hq₀] using hMbd0 n
  have hbound : ∀ τ : ℍ, ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ≤ r₀ / 2 →
      ‖F τ - a 0‖ ≤ (2 * M / r₀) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ := fun τ hqle ↦ by
    have hq_norm_lt : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀ ≤ 1 / 2 := by
      rw [div_le_iff₀ hr₀_pos]; linarith
    have htail : HasSum (fun n : ℕ ↦ a (n + 1) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1)) (F τ - a 0) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr (ha τ)
      simpa using h1
    have hgeom : Summable fun n : ℕ ↦ (M * (‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀)) * (1 / 2 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_term : ∀ n : ℕ,
        ‖a (n + 1) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1)‖ ≤
          (M * (‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀)) * (1 / 2 : ℝ) ^ n := fun n ↦ by
      rw [norm_mul, norm_pow, pow_succ', mul_comm (‖𝕢 (1 : ℝ) (τ : ℂ)‖)]
      have heq : ‖a (n + 1)‖ * (‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ n * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) =
          (‖a (n + 1)‖ * r₀ ^ (n + 1)) *
            ((‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀) * (‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀) ^ n) := by
        rw [div_pow ‖𝕢 (1 : ℝ) (τ : ℂ)‖ r₀ n, pow_succ']
        field_simp [hr₀_pos.ne']
      rw [heq]
      have hpow : (‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀) ^ n ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_left₀ (by positivity) hq_norm_lt n
      calc (‖a (n + 1)‖ * r₀ ^ (n + 1)) *
            ((‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀) * (‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀) ^ n)
          ≤ M * ((‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀) * (1 / 2 : ℝ) ^ n) := by
            have h1 := hMbd (n + 1)
            have h2 : 0 ≤ ‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀ := by positivity
            gcongr
        _ = (M * (‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀)) * (1 / 2 : ℝ) ^ n := by ring
    have hsum_norm : Summable fun n : ℕ ↦ ‖a (n + 1) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term hgeom
    calc ‖F τ - a 0‖ = ‖∑' n : ℕ, a (n + 1) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1)‖ := by
          rw [htail.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖a (n + 1) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n + 1)‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, (M * (‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀)) * (1 / 2 : ℝ) ^ n :=
          hsum_norm.tsum_le_tsum hle_term hgeom
      _ = (M * (‖𝕢 (1 : ℝ) (τ : ℂ)‖ / r₀)) * (1 - 1 / 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (2 * M / r₀) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hq0 := tendsto_qParam_atImInfty.norm
  rw [norm_zero] at hq0
  have hev1 : ∀ᶠ τ : ℍ in atImInfty, ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < r₀ / 2 :=
    hq0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < r₀ / 2))
  have hev2 : ∀ᶠ τ : ℍ in atImInfty, (2 * M / r₀) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < ε := by
    have hmul : Tendsto (fun τ : ℍ ↦ (2 * M / r₀) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) atImInfty (𝓝 0) := by
      simpa using hq0.const_mul (2 * M / r₀)
    exact hmul.eventually (gt_mem_nhds hε)
  filter_upwards [hev1, hev2] with τ h1 h2
  rw [dist_eq_norm]
  exact (hbound τ h1.le).trans_lt h2

/-- A function tending to a finite limit along `atImInfty` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_of_tendsto {f : ℍ → ℂ} {L : ℂ}
    (hf : Tendsto f atImInfty (𝓝 L)) : UpperHalfPlane.IsBoundedAtImInfty f := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  have hev : {τ : ℍ | ‖f τ‖ < ‖L‖ + 1} ∈ atImInfty :=
    hf.norm.eventually (gt_mem_nhds (by linarith [norm_nonneg L]))
  rw [UpperHalfPlane.atImInfty_mem] at hev
  obtain ⟨A, hA⟩ := hev
  exact ⟨‖L‖ + 1, A, fun τ hτ ↦ (hA τ hτ).le⟩

private lemma tendsto_jacobiPhiNegTwo_atImInfty (z : ℂ) :
    Tendsto (fun τ : ℍ ↦ jacobiPhiNegTwo τ z) atImInfty
      (𝓝 (exp (2 * π * I * z) - 2 + exp (-2 * π * I * z))) := by
  obtain ⟨c, hc⟩ := exists_hasJacobiSeries_jacobiPhiNegTwo
  have hcoeffs := (jacobiPhiNegTwo_coeffs_le_three hc.isWeakJacobiExpansion).1
  obtain ⟨f, hf, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp hc.isWeakJacobiExpansion
  have hf0 : f 0 z = exp (2 * π * I * z) - 2 + exp (-2 * π * I * z) := by
    have hsum : HasSum (fun l : ℤ ↦ c 0 l * exp (2 * π * I * (l : ℂ) * z))
        (∑ l ∈ Finset.Icc (-1 : ℤ) 1, c 0 l * exp (2 * π * I * (l : ℂ) * z)) := by
      refine hasSum_sum_of_ne_finset_zero fun l hl ↦ ?_
      simp only [Finset.mem_Icc, not_and_or, not_le] at hl
      rw [hcoeffs l]; split_ifs <;> first | omega | simp
    have heq := (hf 0 z).unique hsum
    rw [heq, show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Int.reduceNeg, Int.reduceEq, or_self, not_false_eq_true, hcoeffs, or_true, true_or,
      ite_true, ite_false, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one, mul_zero,
      zero_mul, Complex.exp_zero, one_mul, neg_mul]
    rw [show -(2 * π * I * z) = -2 * π * I * z by ring]; ring
  rw [← hf0]
  exact tendsto_of_hasSum_qParam fun τ ↦ hq τ z

private lemma tendsto_jacobiPhiZero_atImInfty (z : ℂ) :
    Tendsto (fun τ : ℍ ↦ jacobiPhiZero τ z) atImInfty
      (𝓝 (exp (2 * π * I * z) + 10 + exp (-2 * π * I * z))) := by
  obtain ⟨c, hc⟩ := exists_hasJacobiSeries_jacobiPhiZero
  have hcoeffs := (jacobiPhiZero_coeffs_le_three hc.isWeakJacobiExpansion).1
  obtain ⟨f, hf, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp hc.isWeakJacobiExpansion
  have hf0 : f 0 z = exp (2 * π * I * z) + 10 + exp (-2 * π * I * z) := by
    have hsum : HasSum (fun l : ℤ ↦ c 0 l * exp (2 * π * I * (l : ℂ) * z))
        (∑ l ∈ Finset.Icc (-1 : ℤ) 1, c 0 l * exp (2 * π * I * (l : ℂ) * z)) := by
      refine hasSum_sum_of_ne_finset_zero fun l hl ↦ ?_
      simp only [Finset.mem_Icc, not_and_or, not_le] at hl
      rw [hcoeffs l]; split_ifs <;> first | omega | simp
    have heq := (hf 0 z).unique hsum
    rw [heq, show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Int.reduceNeg, Int.reduceEq, or_self, not_false_eq_true, hcoeffs, or_true, true_or,
      ite_true, ite_false, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one, mul_zero,
      zero_mul, Complex.exp_zero, one_mul, neg_mul]
    rw [show -(2 * π * I * z) = -2 * π * I * z by ring]; ring
  rw [← hf0]
  exact tendsto_of_hasSum_qParam fun τ ↦ hq τ z

private lemma eichlerZagierMap_surjective (m : ℕ) :
    Function.Surjective (eichlerZagierMap m) := by
  intro φ
  have hφ := (mem_weakJacobiSubmodule_iff).mp φ.2
  have hex : ∀ τ : ℍ, ∃ c : Fin (m + 1) → ℂ, ∀ z : ℂ,
      φ.1 τ z = ∑ j : Fin (m + 1),
        c j * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ)) :=
    fun τ ↦ exists_jacobiSlice_decomp m τ (isJacobiSlice_of_weak hφ τ)
  let g : Fin (m + 1) → ℍ → ℂ := fun j τ ↦ Classical.choose (hex τ) j
  have hg_eq : ∀ (τ : ℍ) (z : ℂ), φ.1 τ z = ∑ j : Fin (m + 1),
      g j τ * jacobiPhiNegTwo τ z ^ (j : ℕ) * jacobiPhiZero τ z ^ (m - (j : ℕ)) :=
    fun τ z ↦ Classical.choose_spec (hex τ) z
  -- 1. Slash invariance under `Γ(1) = SL(2, ℤ)`.
  have hg_mod : ∀ (j : Fin (m + 1)) (γ : SL(2, ℤ)) (τ : ℍ),
      g j (γ • τ) = ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (2 * (j : ℕ) : ℤ) * g j τ := by
    intro j γ τ
    have hden : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
      simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ τ
    have heq_z : ∀ z : ℂ,
        ∑ i : Fin (m + 1),
            (g i (γ • τ) * ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ ((-2 : ℤ) * (i : ℕ))) *
              jacobiPhiNegTwo τ z ^ (i : ℕ) * jacobiPhiZero τ z ^ (m - (i : ℕ)) =
          ∑ i : Fin (m + 1),
            g i τ * jacobiPhiNegTwo τ z ^ (i : ℕ) * jacobiPhiZero τ z ^ (m - (i : ℕ)) := by
      intro z
      have h1 := ((isWeakJacobiFormZero_iff m φ.1).mp hφ).2.2.1 γ τ z
      rw [hg_eq (γ • τ), hg_eq τ] at h1
      have hLHS : ∑ i : Fin (m + 1),
          g i (γ • τ) * jacobiPhiNegTwo (γ • τ) (z / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) ^
              (i : ℕ) *
            jacobiPhiZero (γ • τ) (z / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) ^ (m - (i : ℕ)) =
          exp (2 * π * I * (m : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
              ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) *
            ∑ i : Fin (m + 1),
              (g i (γ • τ) * ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ ((-2 : ℤ) * (i : ℕ))) *
                jacobiPhiNegTwo τ z ^ (i : ℕ) * jacobiPhiZero τ z ^ (m - (i : ℕ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_le : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.2
        have hsum : ((i : ℕ) : ℂ) + ((m - (i : ℕ) : ℕ) : ℂ) = (m : ℂ) := by
          exact_mod_cast Nat.add_sub_of_le hi_le
        rw [jacobiPhiNegTwo_mod, jacobiPhiZero_mod]
        simp only [zpow_zero, one_mul, mul_pow, ← Complex.exp_nat_mul]
        have hpow : (((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (-2 : ℤ)) ^ (i : ℕ) =
            ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ ((-2 : ℤ) * (i : ℕ)) := by
          rw [← zpow_natCast (((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (-2 : ℤ)), ← zpow_mul]
        have hexp :
            exp (((i : ℕ) : ℂ) * (2 * π * I * ((1 : ℕ) : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
                ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)))) *
              exp (((m - (i : ℕ) : ℕ) : ℂ) * (2 * π * I * ((1 : ℕ) : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
                ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)))) =
              exp (2 * π * I * (m : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
                ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) := by
          rw [← Complex.exp_add]; congr 1
          calc _ = (((i : ℕ) : ℂ) + ((m - (i : ℕ) : ℕ) : ℂ)) *
                  (2 * π * I * (γ 1 0 : ℂ) * z ^ 2 / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) := by
                push_cast; ring
            _ = _ := by rw [hsum]; ring
        rw [hpow]
        linear_combination
          (g i (γ • τ) * ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ ((-2 : ℤ) * (i : ℕ)) *
            jacobiPhiNegTwo τ z ^ (i : ℕ) * jacobiPhiZero τ z ^ (m - (i : ℕ))) * hexp
      rw [hLHS] at h1
      exact mul_left_cancel₀ (exp_ne_zero _) h1
    have huniq := congrFun (jacobiSlice_decomp_unique m τ heq_z) j
    calc g j (γ • τ)
        = ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (2 * (j : ℕ) : ℤ) *
            (g j (γ • τ) * ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ ((-2 : ℤ) * (j : ℕ))) := by
          rw [mul_left_comm, ← zpow_add₀ hden,
            show (2 * (j : ℕ) : ℤ) + (-2 : ℤ) * (j : ℕ) = 0 by ring, zpow_zero, mul_one]
      _ = ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (2 * (j : ℕ) : ℤ) * g j τ := by rw [huniq]
  -- 2. Holomorphicity on `ℍ`.
  have hg_holo : ∀ j : Fin (m + 1), MDiff (g j) := by
    intro j
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro τ₀ hτ₀
    have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
    let ξ₀ : ℍ := UpperHalfPlane.ofComplex τ₀
    have hindep : ∀ c : Fin (m + 1) → ℂ, (∀ z : ℂ, ∑ i : Fin (m + 1),
        c i * (jacobiPhiNegTwo ξ₀ z ^ (i : ℕ) * jacobiPhiZero ξ₀ z ^ (m - (i : ℕ))) = 0) →
        c = 0 := fun c hc ↦
      jacobiSlice_decomp_unique m ξ₀ fun z ↦ by
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_assoc]; exact hc z
    obtain ⟨x, hx⟩ := exists_det_ne_zero_of_indep
      (fun (i : Fin (m + 1)) (z : ℂ) ↦
        jacobiPhiNegTwo ξ₀ z ^ (i : ℕ) * jacobiPhiZero ξ₀ z ^ (m - (i : ℕ))) hindep
    let M : ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun τ ↦
      Matrix.of fun k i ↦
        jacobiPhiNegTwo (UpperHalfPlane.ofComplex τ) (x k) ^ (i : ℕ) *
          jacobiPhiZero (UpperHalfPlane.ofComplex τ) (x k) ^ (m - (i : ℕ))
    have hM_diff : ∀ k i : Fin (m + 1), DifferentiableOn ℂ (fun τ ↦ M τ k i) {τ : ℂ | 0 < τ.im} :=
      fun k i ↦ ((differentiableOn_jacobiPhiNegTwo_tau (x k)).pow (i : ℕ)).mul
        ((differentiableOn_jacobiPhiZero_tau (x k)).pow (m - (i : ℕ)))
    have hdet_diff : DifferentiableOn ℂ (fun τ ↦ (M τ).det) {τ : ℂ | 0 < τ.im} := by
      simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      exact DifferentiableOn.fun_sum fun σ _ ↦
        (differentiableOn_finsetProd Finset.univ fun i _ ↦ hM_diff (σ i) i).const_mul _
    have hadj_diff : ∀ i k : Fin (m + 1),
        DifferentiableOn ℂ (fun τ ↦ (M τ).adjugate i k) {τ : ℂ | 0 < τ.im} := fun i k ↦ by
      simp_rw [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      exact DifferentiableOn.fun_sum fun σ _ ↦
        (differentiableOn_finsetProd Finset.univ fun r _ ↦ by
          by_cases hr : σ r = k
          · simp_rw [hr, Matrix.updateRow_self]; exact differentiableOn_const _
          · simp_rw [Matrix.updateRow_ne hr]; exact hM_diff (σ r) r).const_mul _
    have hφ_diff : ∀ k : Fin (m + 1),
        DifferentiableOn ℂ (fun τ ↦ φ.1 (UpperHalfPlane.ofComplex τ) (x k)) {τ : ℂ | 0 < τ.im} :=
      fun k ↦ ((isWeakJacobiFormZero_iff m φ.1).mp hφ).1 (x k)
    let rhs : ℂ → ℂ := fun τ ↦
      (M τ).det⁻¹ * ∑ k : Fin (m + 1),
        (M τ).adjugate j k * φ.1 (UpperHalfPlane.ofComplex τ) (x k)
    have hrhs_diff : DifferentiableAt ℂ rhs τ₀ :=
      ((hdet_diff.differentiableAt (hU.mem_nhds hτ₀)).inv hx).mul
        (DifferentiableAt.fun_sum fun k _ ↦
          ((hadj_diff j k).differentiableAt (hU.mem_nhds hτ₀)).mul
            ((hφ_diff k).differentiableAt (hU.mem_nhds hτ₀)))
    have hdet_ne_nhds : ∀ᶠ τ in 𝓝 τ₀, (M τ).det ≠ 0 :=
      (hdet_diff.differentiableAt (hU.mem_nhds hτ₀)).continuousAt.eventually_ne hx
    have heq_nhds : (fun τ ↦ g j (UpperHalfPlane.ofComplex τ)) =ᶠ[𝓝 τ₀] rhs := by
      filter_upwards [hdet_ne_nhds] with τ hdetτ
      have hvec : M τ *ᵥ (fun i ↦ g i (UpperHalfPlane.ofComplex τ)) =
          fun k ↦ φ.1 (UpperHalfPlane.ofComplex τ) (x k) := by
        ext k; simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, hg_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      have hmul := congrArg (fun v ↦ ((M τ).adjugate *ᵥ v) j) hvec
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul] at hmul
      simp only [rhs, Matrix.mulVec, dotProduct] at hmul ⊢
      rw [← hmul, inv_mul_cancel_left₀ hdetτ]
    exact (hrhs_diff.congr_of_eventuallyEq heq_nhds).differentiableWithinAt
  -- 3. Boundedness at `i∞` via Vandermonde inversion at `y_k = k + 2`.
  have hg_bdd : ∀ j : Fin (m + 1), UpperHalfPlane.IsBoundedAtImInfty (g j) := by
    let zpt : Fin (m + 1) → ℂ := fun k ↦
      Complex.log ((k : ℂ) + 2) / (2 * π * I)
    have hz_exp : ∀ k : Fin (m + 1), exp (2 * π * I * zpt k) = (k : ℂ) + 2 := fun k ↦ by
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hpos : (k : ℂ) + 2 ≠ 0 := by
        exact_mod_cast (show ((k : ℕ) + 2 : ℕ) ≠ 0 by omega)
      simp only [zpt, mul_div_cancel₀ _ h2pi, Complex.exp_log hpos]
    have hz_nexp : ∀ k : Fin (m + 1), exp (-2 * π * I * zpt k) = ((k : ℂ) + 2)⁻¹ := fun k ↦ by
      rw [show -2 * π * I * zpt k = -(2 * π * I * zpt k) by ring, Complex.exp_neg, hz_exp]
    let u : Fin (m + 1) → ℝ := fun k ↦ ((k : ℕ) + 2 : ℝ) + (((k : ℕ) + 2 : ℝ))⁻¹
    have hu_gt : ∀ k : Fin (m + 1), 2 < u k := fun k ↦ by
      have hk : (2 : ℝ) ≤ ((k : ℕ) + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
      have hinv : (0 : ℝ) < (((k : ℕ) + 2 : ℝ))⁻¹ := by positivity
      linarith
    have hu_inj : Function.Injective u := fun a b hab ↦ by
      by_contra hne
      have hstrict : ∀ x y : ℝ, 2 ≤ x → x < y → x + x⁻¹ < y + y⁻¹ := fun x y hx hxy ↦ by
        have hx0 : 0 < x := by linarith
        have hy0 : 0 < y := by linarith
        have hdiff : (y + y⁻¹) - (x + x⁻¹) = (y - x) * (x * y - 1) / (x * y) := by
          field_simp [hx0.ne', hy0.ne']; ring
        have hnum : 0 < (y - x) * (x * y - 1) := mul_pos (by linarith) (by nlinarith)
        have hpos : 0 < (y + y⁻¹) - (x + x⁻¹) := by rw [hdiff]; positivity
        linarith
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have := hstrict ((a : ℕ) + 2) ((b : ℕ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) (a : ℕ)])
          (by exact_mod_cast Nat.add_lt_add_right hlt 2)
        exact this.ne hab
      · have := hstrict ((b : ℕ) + 2) ((a : ℕ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) (b : ℕ)])
          (by exact_mod_cast Nat.add_lt_add_right hlt 2)
        exact this.ne hab.symm
    let M : ℍ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun τ ↦
      Matrix.of fun k i ↦
        jacobiPhiNegTwo τ (zpt k) ^ (i : ℕ) * jacobiPhiZero τ (zpt k) ^ (m - (i : ℕ))
    let MInf : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun k i ↦ ((u k - 2 : ℂ)) ^ (i : ℕ) * ((u k + 10 : ℂ)) ^ (m - (i : ℕ))
    have hM_tend : ∀ k i : Fin (m + 1), Tendsto (fun τ ↦ M τ k i) atImInfty (𝓝 (MInf k i)) := by
      intro k i
      have h1 := (tendsto_jacobiPhiNegTwo_atImInfty (zpt k)).pow (i : ℕ)
      have h2 := (tendsto_jacobiPhiZero_atImInfty (zpt k)).pow (m - (i : ℕ))
      have he1 : exp (2 * π * I * zpt k) - 2 + exp (-2 * π * I * zpt k) = (u k : ℂ) - 2 := by
        rw [hz_exp, hz_nexp]; simp only [u]; push_cast; ring
      have he2 : exp (2 * π * I * zpt k) + 10 + exp (-2 * π * I * zpt k) = (u k : ℂ) + 10 := by
        rw [hz_exp, hz_nexp]; simp only [u]; push_cast; ring
      rw [he1] at h1; rw [he2] at h2
      simpa only [M, MInf, Matrix.of_apply] using h1.mul h2
    have hMInf_det : MInf.det ≠ 0 := by
      let t : Fin (m + 1) → ℂ := fun k ↦ ((u k : ℂ) - 2) / ((u k : ℂ) + 10)
      have hupos : ∀ k : Fin (m + 1), ((u k : ℂ) + 10) ≠ 0 := fun k ↦ by
        exact_mod_cast (show (u k + 10 : ℝ) ≠ 0 by linarith [hu_gt k])
      have hfac : MInf = Matrix.diagonal (fun k ↦ ((u k : ℂ) + 10) ^ m) * Matrix.vandermonde t := by
        ext k i
        have hi_le : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.2
        simp only [MInf, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vandermonde_apply,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.of_apply, t]
        rw [div_pow, show ((u k : ℂ) + 10) ^ m =
          ((u k : ℂ) + 10) ^ (i : ℕ) * ((u k : ℂ) + 10) ^ (m - (i : ℕ)) by
            rw [← pow_add, Nat.add_sub_of_le hi_le]]
        field_simp [pow_ne_zero (i : ℕ) (hupos k)]
      rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero m (hupos k)) ?_
      rw [Matrix.det_vandermonde_ne_zero_iff]
      intro a b hab
      have hdiv_eq : (1 : ℂ) - 12 / ((u a : ℂ) + 10) = 1 - 12 / ((u b : ℂ) + 10) := by
        have h1 : ∀ k, t k = 1 - 12 / ((u k : ℂ) + 10) := fun k ↦ by
          simp only [t]; field_simp [hupos k]; ring
        rw [← h1 a, ← h1 b]; exact hab
      have h12 : (12 : ℂ) / ((u a : ℂ) + 10) = 12 / ((u b : ℂ) + 10) := by
        linear_combination -hdiv_eq
      have hu_eq : u a = u b := by
        simpa [div_eq_mul_inv] using h12
      exact hu_inj hu_eq
    have hdet_tend : Tendsto (fun τ ↦ (M τ).det) atImInfty (𝓝 MInf.det) := by
      simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      exact tendsto_finsetSum _ fun σ _ ↦
        (tendsto_finsetProd _ fun i _ ↦ hM_tend (σ i) i).const_mul _
    have hadj_tend : ∀ i k : Fin (m + 1),
        Tendsto (fun τ ↦ (M τ).adjugate i k) atImInfty (𝓝 (MInf.adjugate i k)) := fun i k ↦ by
      simp_rw [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      exact tendsto_finsetSum _ fun σ _ ↦
        (tendsto_finsetProd _ fun r _ ↦ by
          by_cases hr : σ r = k
          · simp_rw [hr, Matrix.updateRow_self]; exact tendsto_const_nhds
          · simp_rw [Matrix.updateRow_ne hr]; exact hM_tend (σ r) r).const_mul _
    obtain ⟨c, hc⟩ := ((isWeakJacobiFormZero_iff m φ.1).mp hφ).2.2.2.2
    obtain ⟨f, _, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp hc
    have hφ_tend : ∀ k : Fin (m + 1),
        Tendsto (fun τ ↦ φ.1 τ (zpt k)) atImInfty (𝓝 (f 0 (zpt k))) :=
      fun k ↦ tendsto_of_hasSum_qParam fun τ ↦ hq τ (zpt k)
    intro j
    have hg_tend : Tendsto (g j) atImInfty
        (𝓝 (MInf.det⁻¹ * ∑ k : Fin (m + 1), MInf.adjugate j k * f 0 (zpt k))) := by
      have hrhs := (hdet_tend.inv₀ hMInf_det).mul
        (tendsto_finsetSum (Finset.univ : Finset (Fin (m + 1))) fun k _ ↦
          (hadj_tend j k).mul (hφ_tend k))
      refine hrhs.congr' ?_
      filter_upwards [hdet_tend.eventually_ne hMInf_det] with τ hdetτ
      have hvec : M τ *ᵥ (fun i ↦ g i τ) = fun k ↦ φ.1 τ (zpt k) := by
        ext k; simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, hg_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      have hmul := congrArg (fun v ↦ ((M τ).adjugate *ᵥ v) j) hvec
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul] at hmul
      simp only [Matrix.mulVec, dotProduct] at hmul
      rw [← hmul, inv_mul_cancel_left₀ hdetτ]
    exact isBoundedAtImInfty_of_tendsto hg_tend
  -- 4. Bundle into `ModularForm (CongruenceSubgroup.Gamma 1) (2 * j)`.
  have hslash : ∀ (j : Fin (m + 1)) (γ : SL(2, ℤ)),
      g j ∣[(2 * (j : ℕ) : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ) = g j := fun j γ ↦ by
    ext τ
    change (g j ∣[(2 * (j : ℕ) : ℤ)] γ) τ = g j τ
    rw [ModularForm.SL_slash_apply, hg_mod j γ τ]
    have hden : UpperHalfPlane.denom γ τ = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
      simp [UpperHalfPlane.denom]
    have hne : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
      rw [← hden]; exact UpperHalfPlane.denom_ne_zero γ τ
    rw [hden, mul_assoc, mul_comm (g j τ), ← mul_assoc, ← zpow_add₀ hne, add_neg_cancel,
      zpow_zero, one_mul]
  refine ⟨fun j ↦
    { toFun := g j
      slash_action_eq' := fun γ hγ ↦ by
        rw [CongruenceSubgroup.Gamma_one_coe_eq_SL] at hγ
        obtain ⟨γ', rfl⟩ := hγ
        exact hslash j γ'
      holo' := hg_holo j
      bdd_at_cusps' := fun {c} hc ↦ by
        rw [CongruenceSubgroup.Gamma_one_coe_eq_SL] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        have h1 : g j ∣[(2 * (j : ℕ) : ℤ)] γ = g j := hslash j γ
        rw [h1]; exact hg_bdd j }, ?_⟩
  ext τ z
  rw [eichlerZagierMap_apply]
  exact (hg_eq τ z).symm

private lemma eichlerZagierMap_bijective (m : ℕ) :
    Function.Bijective (eichlerZagierMap m) :=
  ⟨fun g₁ g₂ h ↦ by
      ext j τ
      have hτ : ∀ z : ℂ,
          ∑ i : Fin (m + 1),
              g₁ i τ * jacobiPhiNegTwo τ z ^ (i : ℕ) * jacobiPhiZero τ z ^ (m - (i : ℕ)) =
            ∑ i : Fin (m + 1),
              g₂ i τ * jacobiPhiNegTwo τ z ^ (i : ℕ) * jacobiPhiZero τ z ^ (m - (i : ℕ)) :=
        fun z ↦ by
          have h1 := congrFun (congrFun (congrArg Subtype.val h) τ) z
          simpa only [eichlerZagierMap_apply] using h1
      exact congrFun (jacobiSlice_decomp_unique m τ hτ) j,
    eichlerZagierMap_surjective m⟩

/-- The Eichler–Zagier `ℂ`-linear isomorphism between weight-`0`, index-`m` weak Jacobi forms and
tuples of level-`1` modular forms of weights `0, 2, ..., 2m`. -/
noncomputable def weakJacobiEquiv (m : ℕ) :
    weakJacobiSubmodule m ≃ₗ[ℂ]
      (∀ j : Fin (m + 1), ModularForm (CongruenceSubgroup.Gamma 1) (2 * (j : ℕ))) :=
  (LinearEquiv.ofBijective (eichlerZagierMap m) (eichlerZagierMap_bijective m)).symm

@[simp] theorem weakJacobiEquiv_symm_eq (m : ℕ) :
    ((weakJacobiEquiv m).symm : _ →ₗ[ℂ] _) = eichlerZagierMap m := by
  rw [weakJacobiEquiv]; rfl

@[simp] theorem eichlerZagierMap_weakJacobiEquiv (m : ℕ) (φ : weakJacobiSubmodule m) :
    eichlerZagierMap m (weakJacobiEquiv m φ) = φ :=
  (weakJacobiEquiv m).symm_apply_apply φ

@[simp] theorem weakJacobiEquiv_eichlerZagierMap (m : ℕ)
    (g : ∀ j : Fin (m + 1), ModularForm (CongruenceSubgroup.Gamma 1) (2 * (j : ℕ))) :
    weakJacobiEquiv m (eichlerZagierMap m g) = g :=
  (weakJacobiEquiv m).apply_symm_apply g

/-- Every weak Jacobi form in `weakJacobiSubmodule m` admits a finite-support exponentially bounded
Jacobi series `HasJacobiSeries`. -/
theorem exists_hasJacobiSeries_of_mem {m : ℕ} (φ : weakJacobiSubmodule m) :
    HasJacobiSeries φ.1 (weakJacobiCoeffMap m φ) := by
  obtain ⟨c, hc⟩ := exists_hasJacobiSeries_eichlerZagierMap m (weakJacobiEquiv m φ)
  rw [eichlerZagierMap_weakJacobiEquiv] at hc
  rwa [weakJacobiCoeffMap_eq φ hc.isWeakJacobiExpansion]

end EichlerZagierEquiv

/-! ### 3. Finite-Dimensionality and Dimension Formula -/

section DimensionFormula

private noncomputable def gammaOneEquivSL (k : ℤ) :
    ModularForm (CongruenceSubgroup.Gamma 1) k ≃ₗ[ℂ] ModularForm 𝒮ℒ k where
  toFun f :=
    { toFun := f
      slash_action_eq' := fun γ hγ ↦ f.slash_action_eq' γ
        (CongruenceSubgroup.Gamma_one_coe_eq_SL.symm ▸ hγ)
      holo' := f.holo'
      bdd_at_cusps' := fun hc ↦ f.bdd_at_cusps'
        (CongruenceSubgroup.Gamma_one_coe_eq_SL.symm ▸ hc) }
  invFun f :=
    { toFun := f
      slash_action_eq' := fun γ hγ ↦ f.slash_action_eq' γ
        (CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ hγ)
      holo' := f.holo'
      bdd_at_cusps' := fun hc ↦ f.bdd_at_cusps'
        (CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ hc) }
  left_inv f := by ext τ; rfl
  right_inv f := by ext τ; rfl
  map_add' f g := by ext τ; rfl
  map_smul' a f := by ext τ; rfl

/-- `weakJacobiSubmodule m` is finite-dimensional over `ℂ` for every index `m`. -/
instance weakJacobiSubmodule_finiteDimensional (m : ℕ) :
    FiniteDimensional ℂ (weakJacobiSubmodule m) := by
  have hcoord : ∀ j : Fin (m + 1),
      FiniteDimensional ℂ (ModularForm (CongruenceSubgroup.Gamma 1) (2 * (j : ℕ))) :=
    fun j ↦ (gammaOneEquivSL (2 * (j : ℕ))).symm.finiteDimensional
  exact (weakJacobiEquiv m).symm.finiteDimensional

private lemma sum_modForm_dim_eq (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (if j % 6 = 1 then j / 6 else j / 6 + 1) =
      (m ^ 2 + 6 * m) / 12 + 1 := by
  let d : ℕ → ℕ := fun j ↦ if j % 6 = 1 then j / 6 else j / 6 + 1
  have hd6 : ∀ j : ℕ, d (j + 6) = d j + 1 := fun j ↦ by
    simp only [d, Nat.add_mod_right, Nat.add_div_right _ (by omega : 0 < 6)]
    split_ifs <;> omega
  have hblock : ∀ k : ℕ, ∑ r ∈ Finset.range 6, d (k + 1 + r) = k + 6 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have h1 : ∑ r ∈ Finset.range 6, d (k + 1 + 1 + r) + d (k + 1) =
          ∑ r ∈ Finset.range 6, d (k + 1 + r) + d (k + 1 + 6) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        simp only [show k + 1 + 1 + 0 = k + 1 + 1 by omega,
          show k + 1 + 1 + 1 = k + 1 + 2 by omega, show k + 1 + 1 + 2 = k + 1 + 3 by omega,
          show k + 1 + 1 + 3 = k + 1 + 4 by omega, show k + 1 + 1 + 4 = k + 1 + 5 by omega,
          show k + 1 + 1 + 5 = k + 1 + 6 by omega, show k + 1 + 0 = k + 1 by omega]
        ring
      rw [hd6 (k + 1)] at h1
      linarith
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hlt : m < 6
    · interval_cases m <;> decide
    · have hm6 : 6 ≤ m := Nat.le_of_not_lt hlt
      let k : ℕ := m - 6
      have hmk : m = k + 6 := (Nat.sub_add_cancel hm6).symm
      rw [hmk]
      have hsplit : ∑ j ∈ Finset.range (k + 6 + 1), d j =
          (∑ j ∈ Finset.range (k + 1), d j) + ∑ r ∈ Finset.range 6, d (k + 1 + r) := by
        rw [show k + 6 + 1 = (k + 1) + 6 by omega, Finset.sum_range_add]
      change ∑ j ∈ Finset.range (k + 6 + 1), d j = _
      rw [hsplit, ih k (by omega), hblock k]
      have hnum : (k + 6) ^ 2 + 6 * (k + 6) = (k ^ 2 + 6 * k) + 12 * (k + 6) := by ring
      rw [hnum, Nat.add_mul_div_left _ _ (by norm_num : 0 < 12)]
      omega

/-- Exact dimension formula:
$\dim_{\mathbb{C}} J_{0, m}^{\mathrm{weak}} = \lfloor(m^2 + 6m)/12\rfloor + 1$. -/
theorem finrank_weakJacobiSubmodule (m : ℕ) :
    Module.finrank ℂ (weakJacobiSubmodule m) = weakJacobiDimNat m := by
  have hcoord : ∀ j : Fin (m + 1),
      FiniteDimensional ℂ (ModularForm (CongruenceSubgroup.Gamma 1) (2 * (j : ℕ))) :=
    fun j ↦ (gammaOneEquivSL (2 * (j : ℕ))).symm.finiteDimensional
  rw [(weakJacobiEquiv m).finrank_eq, Module.finrank_pi_fintype, weakJacobiDimNat_def]
  have hterm : ∀ j : Fin (m + 1),
      Module.finrank ℂ (ModularForm (CongruenceSubgroup.Gamma 1) (2 * (j : ℕ))) =
        if (j : ℕ) % 6 = 1 then (j : ℕ) / 6 else (j : ℕ) / 6 + 1 := fun j ↦ by
    rw [(gammaOneEquivSL (2 * (j : ℕ))).finrank_eq]
    have hcast : (2 * ((j : ℕ) : ℤ)) = ((2 * (j : ℕ) : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast]
    have hrank := ModularForm.dimension_level_one (2 * (j : ℕ)) (even_two_mul (j : ℕ))
    have hfin : (Module.finrank ℂ (ModularForm 𝒮ℒ ((2 * (j : ℕ) : ℕ) : ℤ)) : Cardinal) =
        Module.rank ℂ (ModularForm 𝒮ℒ ((2 * (j : ℕ) : ℕ) : ℤ)) := Module.finrank_eq_rank _ _
    rw [← hfin] at hrank
    have hnat : Module.finrank ℂ (ModularForm 𝒮ℒ ((2 * (j : ℕ) : ℕ) : ℤ)) =
        if 2 * (j : ℕ) ≡ 2 [MOD 12] then 2 * (j : ℕ) / 12 else 2 * (j : ℕ) / 12 + 1 := by
      split_ifs at hrank ⊢ <;> exact_mod_cast hrank
    rw [hnat]
    by_cases hmod : (j : ℕ) % 6 = 1
    · have h12 : 2 * (j : ℕ) ≡ 2 [MOD 12] := by simp only [Nat.ModEq]; omega
      simp only [hmod, h12, ite_true]; omega
    · have h12 : ¬ (2 * (j : ℕ) ≡ 2 [MOD 12]) := by simp only [Nat.ModEq]; omega
      simp only [hmod, h12, ite_false]; omega
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j % 6 = 1 then j / 6 else j / 6 + 1)]
  exact sum_modForm_dim_eq m

end DimensionFormula

/-! ### 4. Exponential Decay Bounds for Weak Jacobi Fourier Coefficients -/

section CoefficientBounds

private lemma integral_exp_int_zero_one' (k : ℤ) :
    ∫ x in (0 : ℝ)..1, exp (2 * π * I * (k : ℂ) * (x : ℂ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ite_false]
    have hc : (2 * π * I * (k : ℂ) : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero, Int.cast_ne_zero.mpr hk]
    have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := (1 : ℝ)) hc
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero] at h
    have hexp1 : exp (2 * π * I * (k : ℂ)) = 1 := by
      rw [mul_comm (2 * π * I), exp_int_mul_two_pi_mul_I]
    rw [hexp1, sub_self, zero_div] at h
    exact h

private lemma norm_tprod_one_add_le_of_geom {u : ℕ → ℂ} {a r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : ∀ k : ℕ, ‖u k‖ ≤ a * r ^ k) :
    ‖∏' k : ℕ, (1 + u k)‖ ≤ Real.exp (a / (1 - r)) := by
  have hg : Summable fun k : ℕ ↦ a * r ^ k := (summable_geometric_of_lt_one hr0 hr1).mul_left a
  have hsum : Summable fun k : ℕ ↦ ‖u k‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu hg
  have hM : ∑' k : ℕ, ‖u k‖ ≤ a / (1 - r) := by
    calc ∑' k : ℕ, ‖u k‖ ≤ ∑' k : ℕ, a * r ^ k := hsum.tsum_le_tsum hu hg
      _ = a / (1 - r) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hm : Multipliable fun k : ℕ ↦ 1 + u k := multipliable_one_add_of_summable hsum
  refine le_of_tendsto (hm.hasProd.tendsto_prod_nat).norm (Filter.Eventually.of_forall fun N ↦ ?_)
  calc ‖∏ k ∈ Finset.range N, (1 + u k)‖
      = ∏ k ∈ Finset.range N, ‖1 + u k‖ := norm_prod _ _
    _ ≤ ∏ k ∈ Finset.range N, Real.exp ‖u k‖ := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun k _ ↦ ((norm_add_le _ _).trans_eq (by rw [norm_one, add_comm])).trans
          (Real.add_one_le_exp _)
    _ = Real.exp (∑ k ∈ Finset.range N, ‖u k‖) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (a / (1 - r)) := Real.exp_le_exp.mpr
        ((hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _).trans hM)

private lemma norm_tprod_one_add_ge_of_geom {u : ℕ → ℂ} {a r : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : ∀ k : ℕ, ‖u k‖ ≤ a * r ^ k) :
    Real.exp (-2 * (a / (1 - r))) ≤ ‖∏' k : ℕ, (1 + u k)‖ := by
  have hg : Summable fun k : ℕ ↦ a * r ^ k := (summable_geometric_of_lt_one hr0 hr1).mul_left a
  have hsum : Summable fun k : ℕ ↦ ‖u k‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu hg
  have hM : ∑' k : ℕ, ‖u k‖ ≤ a / (1 - r) := by
    calc ∑' k : ℕ, ‖u k‖ ≤ ∑' k : ℕ, a * r ^ k := hsum.tsum_le_tsum hu hg
      _ = a / (1 - r) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hm : Multipliable fun k : ℕ ↦ 1 + u k := multipliable_one_add_of_summable hsum
  refine ge_of_tendsto (hm.hasProd.tendsto_prod_nat).norm (Filter.Eventually.of_forall fun N ↦ ?_)
  have hlow : ∀ k : ℕ, Real.exp (-2 * ‖u k‖) ≤ ‖1 + u k‖ := fun k ↦ by
    have hk : ‖u k‖ ≤ 1 / 2 := (hu k).trans
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1.le) ha).trans (by linarith))
    have h1 : 1 - ‖u k‖ ≤ ‖1 + u k‖ := by
      simpa [sub_neg_eq_add, norm_neg, norm_one] using norm_sub_norm_le (1 : ℂ) (-u k)
    have h2 : Real.exp (-2 * ‖u k‖) ≤ 1 - ‖u k‖ := by
      have hexp : 1 + 2 * ‖u k‖ ≤ Real.exp (2 * ‖u k‖) := by
        linarith [Real.add_one_le_exp (2 * ‖u k‖)]
      have hprod : 1 ≤ (1 - ‖u k‖) * Real.exp (2 * ‖u k‖) :=
        (by nlinarith [norm_nonneg (u k)] : 1 ≤ (1 - ‖u k‖) * (1 + 2 * ‖u k‖)).trans
          (mul_le_mul_of_nonneg_left hexp (by linarith))
      rw [show -2 * ‖u k‖ = -(2 * ‖u k‖) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (hprod.trans_eq (mul_comm _ _))
    exact h2.trans h1
  calc Real.exp (-2 * (a / (1 - r)))
      ≤ Real.exp (-2 * ∑ k ∈ Finset.range N, ‖u k‖) := Real.exp_le_exp.mpr (by
        have := (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _).trans hM; linarith)
    _ = ∏ k ∈ Finset.range N, Real.exp (-2 * ‖u k‖) := by
        rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ k ∈ Finset.range N, ‖1 + u k‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun k _ ↦ hlow k
    _ = ‖∏ k ∈ Finset.range N, (1 + u k)‖ := (norm_prod _ _).symm

private lemma exp_neg_pi_lt_half : Real.exp (-π) < 1 / 2 := by
  have he : (2 : ℝ) < Real.exp π := by linarith [Real.add_one_le_exp π, Real.two_le_pi]
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ (Real.exp_pos π) (by norm_num)).mpr (by linarith)

private lemma weakJacobi_im_one_bounded {m : ℕ} (φ : weakJacobiSubmodule m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ (x y : ℝ), |y| ≤ 1 →
      ‖φ.1 ⟨(t : ℂ) + I, by simp⟩ ((x : ℂ) + (y : ℂ) * I)‖ ≤ M := by
  let g := weakJacobiEquiv m φ
  have hg_bd : ∀ j : Fin (m + 1), ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖g j ⟨(t : ℂ) + I, by simp⟩‖ ≤ Cj := fun j ↦ by
    have hcont : Continuous fun t : ℝ ↦ g j ⟨(t : ℂ) + I, by simp⟩ := by
      have hcomp := (UpperHalfPlane.mdifferentiable_iff.mp (g j).holo').continuousOn.comp_continuous
        (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) + I) fun t ↦ by simp
      refine hcomp.congr fun t ↦ ?_
      exact congrArg (g j) (UpperHalfPlane.ext
        (congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simp))))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
  choose Cg hCg0 hCg using hg_bd
  set r : ℝ := Real.exp (-2 * π) with hr_def
  set s0 : ℝ := Real.exp (-π) with hs0_def
  set W : ℝ := Real.exp (2 * π) with hW_def
  have hr_pos : 0 < r := Real.exp_pos _
  have hs0_pos : 0 < s0 := Real.exp_pos _
  have hs0_lt : s0 < 1 / 2 := exp_neg_pi_lt_half
  have hr_lt : r < 1 / 2 :=
    (Real.exp_lt_exp.mpr (by linarith [Real.pi_pos]) : r < s0).trans hs0_lt
  have hW_pos : 0 < W := Real.exp_pos _
  set B1 : ℝ := (2 * W + 2) * (Real.exp (r * W / (1 - r))) ^ 4 /
      (Real.exp (-2 * (r / (1 - r)))) ^ 4
  set B2 : ℝ := B1 +
      8 * ((Real.exp (s0 * W / (1 - s0 ^ 2))) ^ 4 / (Real.exp (-2 * (s0 / (1 - s0 ^ 2)))) ^ 4)
  have hB1_nn : 0 ≤ B1 := by positivity
  have hB2_nn : 0 ≤ B2 := by positivity
  have hphi_bd : ∀ (t x y : ℝ), |y| ≤ 1 →
      ‖jacobiPhiNegTwo ⟨(t : ℂ) + I, by simp⟩ ((x : ℂ) + (y : ℂ) * I)‖ ≤ B1 ∧
      ‖jacobiPhiZero ⟨(t : ℂ) + I, by simp⟩ ((x : ℂ) + (y : ℂ) * I)‖ ≤ B2 := by
    intro t x y hy
    let τ : ℍ := ⟨(t : ℂ) + I, by simp⟩
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hqn : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ = r := by
      simp only [Function.Periodic.qParam, Complex.norm_exp, τ, hr_def]
      congr 1; simp [Complex.mul_re]
    have hsn : ‖exp (π * I * (τ : ℂ))‖ = s0 := by
      simp only [Complex.norm_exp, τ, hs0_def]
      congr 1; simp [Complex.mul_re]
    have hy1 : ‖exp (2 * π * I * z)‖ ≤ W := by
      rw [Complex.norm_exp, show (2 * π * I * z).re = -2 * π * y by simp [z, Complex.mul_re]]
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hy).1, Real.pi_pos])
    have hy2 : ‖exp (-2 * π * I * z)‖ ≤ W := by
      rw [Complex.norm_exp, show (-2 * π * I * z).re = 2 * π * y by simp [z, Complex.mul_re]]
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hy).2, Real.pi_pos])
    have hprod_q : ∀ (ε w : ℂ), ‖ε‖ = 1 → ‖w‖ ≤ W →
        ‖∏' k : ℕ, (1 + ε * (𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * w))‖ ≤ Real.exp (r * W / (1 - r)) :=
      fun ε w hε hw ↦ norm_tprod_one_add_le_of_geom hr_pos.le (by linarith)
        fun k ↦ by
          rw [norm_mul, hε, one_mul, norm_mul, norm_pow, hqn, pow_succ']
          have := mul_le_mul_of_nonneg_left hw hr_pos.le
          have := mul_le_mul_of_nonneg_right this (pow_nonneg hr_pos.le k)
          linarith
    have hden_q : ∀ (ε : ℂ), ‖ε‖ = 1 →
        Real.exp (-2 * (r / (1 - r))) ≤ ‖∏' k : ℕ, (1 + ε * 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))‖ :=
      fun ε hε ↦ norm_tprod_one_add_ge_of_geom hr_pos.le hr_lt.le hr_pos.le (by linarith)
        fun k ↦ by rw [norm_mul, hε, one_mul, norm_pow, hqn, pow_succ']
    have hodd_bd : ∀ (s : ℂ), ‖s‖ = s0 →
        ‖jacobiOddDiskProd s z‖ ≤
          (Real.exp (s0 * W / (1 - s0 ^ 2))) ^ 4 / (Real.exp (-2 * (s0 / (1 - s0 ^ 2)))) ^ 4 := by
      intro s hs
      rw [jacobiOddDiskProd_eq_div (by linarith : ‖s‖ < 1), norm_div, norm_mul, norm_pow,
        norm_pow, norm_pow]
      have hnum_s : ∀ (w : ℂ), ‖w‖ ≤ W →
          ‖∏' k : ℕ, (1 - s ^ (2 * k + 1) * w)‖ ≤ Real.exp (s0 * W / (1 - s0 ^ 2)) := fun w hw ↦ by
        simpa only [sub_eq_add_neg] using
          norm_tprod_one_add_le_of_geom (u := fun k ↦ -(s ^ (2 * k + 1) * w))
            (by positivity) (by nlinarith) fun k ↦ by
              rw [norm_neg, norm_mul, norm_pow, hs, pow_succ, pow_mul]
              have := mul_le_mul_of_nonneg_left hw hs0_pos.le
              have := mul_le_mul_of_nonneg_right this (pow_nonneg (sq_nonneg s0) k)
              linarith
      have hd_lo : Real.exp (-2 * (s0 / (1 - s0 ^ 2))) ≤ ‖∏' k : ℕ, (1 - s ^ (2 * k + 1))‖ := by
        simpa only [sub_eq_add_neg] using
          norm_tprod_one_add_ge_of_geom (u := fun k ↦ -(s ^ (2 * k + 1)))
            hs0_pos.le hs0_lt.le (by positivity) (by nlinarith) fun k ↦ by
              rw [norm_neg, norm_pow, hs, pow_succ, pow_mul]; exact le_of_eq (by ring)
      have hp1 := pow_le_pow_left₀ (norm_nonneg _) (hnum_s _ hy1) 2
      have hp2 := pow_le_pow_left₀ (norm_nonneg _) (hnum_s _ hy2) 2
      have hnum : ‖∏' k : ℕ, (1 - s ^ (2 * k + 1) * exp (2 * π * I * z))‖ ^ 2 *
          ‖∏' k : ℕ, (1 - s ^ (2 * k + 1) * exp (-2 * π * I * z))‖ ^ 2 ≤
          (Real.exp (s0 * W / (1 - s0 ^ 2))) ^ 4 :=
        (mul_le_mul hp1 hp2 (by positivity) (by positivity)).trans_eq (by ring)
      exact div_le_div₀ (by positivity) hnum (by positivity)
        (pow_le_pow_left₀ (Real.exp_pos _).le hd_lo 4)
    have hq_ratio : ∀ (ε : ℂ), ‖ε‖ = 1 →
        ‖exp (2 * π * I * z) + 2 * ε + exp (-2 * π * I * z)‖ *
          ‖∏' k : ℕ, (1 + ε * (𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * exp (2 * π * I * z)))‖ ^ 2 *
          ‖∏' k : ℕ, (1 + ε * (𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * exp (-2 * π * I * z)))‖ ^ 2 /
          ‖∏' k : ℕ, (1 + ε * 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))‖ ^ 4 ≤ B1 := fun ε hε ↦ by
      have hpref : ‖exp (2 * π * I * z) + 2 * ε + exp (-2 * π * I * z)‖ ≤ 2 * W + 2 := by
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        calc _ ≤ ‖exp (2 * π * I * z) + 2 * ε‖ + ‖exp (-2 * π * I * z)‖ := norm_add_le _ _
          _ ≤ (‖exp (2 * π * I * z)‖ + ‖2 * ε‖) + ‖exp (-2 * π * I * z)‖ := by
              gcongr; exact norm_add_le _ _
          _ ≤ 2 * W + 2 := by rw [norm_mul, h2, hε, mul_one]; linarith
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hprod_q ε _ hε hy1) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hprod_q ε _ hε hy2) 2
      have hnum := (mul_le_mul (mul_le_mul hpref h1 (by positivity) (by positivity)) h2
        (by positivity) (by positivity)).trans_eq (by ring :
          (2 * W + 2) * Real.exp (r * W / (1 - r)) ^ 2 * Real.exp (r * W / (1 - r)) ^ 2 =
            (2 * W + 2) * Real.exp (r * W / (1 - r)) ^ 4)
      exact div_le_div₀ (by positivity) hnum (by positivity)
        (pow_le_pow_left₀ (Real.exp_pos _).le (hden_q ε hε) 4)
    constructor
    · rw [jacobiPhiNegTwo_def,
        qTheta_eq_mul_tprod_mul_tprod (by linarith : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1),
        ← Complex.exp_neg, show -(2 * π * I * z) = -2 * π * I * z by ring]
      have hpref_id : exp (-2 * π * I * z) * (1 - exp (2 * π * I * z)) ^ 2 =
          exp (2 * π * I * z) + 2 * (-1) + exp (-2 * π * I * z) := by
        have h1 : exp (-2 * π * I * z) * exp (2 * π * I * z) = 1 := by
          rw [← Complex.exp_add]; simp
        have h2 : exp (-2 * π * I * z) * exp (2 * π * I * z) ^ 2 = exp (2 * π * I * z) := by
          rw [sq, ← mul_assoc, h1, one_mul]
        linear_combination -2 * h1 + h2
      rw [mul_pow, mul_pow, ← mul_assoc, hpref_id, norm_div, norm_mul, norm_mul,
        norm_pow, norm_pow, norm_pow, ← mul_assoc]
      simpa [z, τ, sub_eq_add_neg, neg_one_mul, mul_neg_one] using hq_ratio (-1) (by simp)
    · rw [jacobiPhiZero_eq_prod_add_oddDiskProd]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, norm_pow, ← div_eq_mul_inv]
        simpa using hq_ratio 1 (by simp)
      · rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
        have hadd := (norm_add_le _ _).trans
          (add_le_add (hodd_bd _ hsn) (hodd_bd (-exp (π * I * (τ : ℂ))) (by rwa [norm_neg])))
        linarith
  refine ⟨∑ j : Fin (m + 1), Cg j * B1 ^ (j : ℕ) * B2 ^ (m - (j : ℕ)),
    Finset.sum_nonneg fun j _ ↦ by have := hCg0 j; positivity, fun t ht x y hy ↦ ?_⟩
  have hdecomp : φ.1 = (eichlerZagierMap m g).1 := by
    change φ.1 = (eichlerZagierMap m (weakJacobiEquiv m φ)).1
    rw [eichlerZagierMap_weakJacobiEquiv]
  rw [hdecomp, eichlerZagierMap_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  obtain ⟨hb1, hb2⟩ := hphi_bd t x y hy
  have h1 := hCg j t ht
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hb1 (j : ℕ)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hb2 (m - (j : ℕ))
  exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (hCg0 j)) h3 (by positivity)
    (mul_nonneg (hCg0 j) (by positivity))

/-- Exponential `ℓ¹` growth bound for the Fourier coefficients of every weight-`0` weak Jacobi form:
for some `C ≥ 0` and `R ≥ 1`, `∑' l : ℤ, ‖c(n, l)‖ ≤ C * R^n` for all `n : ℕ`. -/
theorem weakJacobi_coeff_bound {m : ℕ} (φ : weakJacobiSubmodule m) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧
      (∀ n : ℕ, Summable fun l : ℤ ↦ ‖weakJacobiCoeffMap m φ n l‖) ∧
      (∀ n : ℕ, ∑' l : ℤ, ‖weakJacobiCoeffMap m φ n l‖ ≤ C * R ^ n) := by
  set c := weakJacobiCoeffMap m φ
  obtain ⟨f, hf, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp
    (isWeakJacobiExpansion_weakJacobiCoeffMap φ)
  have hf_int : ∀ (n : ℕ) (z : ℂ),
      f n z * Real.exp (-2 * π * (n : ℝ)) =
        ∫ t in (0 : ℝ)..1, φ.1 ⟨(t : ℂ) + I, by simp⟩ z *
          exp (-2 * π * I * (n : ℂ) * (t : ℂ)) := by
    intro n z
    let τhalf : ℍ := ⟨(1 / 2 : ℝ) * I, by simp⟩
    have hqhalf : ‖𝕢 (1 : ℝ) (τhalf : ℂ)‖ = Real.exp (-π) := by
      simp only [Function.Periodic.qParam, Complex.norm_exp, τhalf]
      congr 1; simp [Complex.mul_re]; ring
    obtain ⟨K, hK0, hKbd⟩ := exists_bound_of_summable (hq τhalf z).summable
    set μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let G : ℕ → ℝ → ℂ := fun k t ↦
      (f k z * 𝕢 (1 : ℝ) ((t : ℂ) + I) ^ k) * exp (-2 * π * I * (n : ℂ) * (t : ℂ))
    have hG_int : ∀ k : ℕ, Integrable (G k) μ := fun k ↦
      (by dsimp only [G, Function.Periodic.qParam]; fun_prop : Continuous (G k))
        |>.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hq_norm : ∀ t : ℝ, ‖𝕢 (1 : ℝ) ((t : ℂ) + I)‖ = Real.exp (-2 * π) := fun t ↦ by
      simp only [Function.Periodic.qParam, Complex.norm_exp]
      congr 1; simp [Complex.mul_re]
    have hG_bd : ∀ (k : ℕ) (t : ℝ), ‖G k t‖ ≤ K * (Real.exp (-π)) ^ k := fun k t ↦ by
      simp only [G, norm_mul, norm_pow, hq_norm]
      have hexp1 : ‖exp (-2 * π * I * (n : ℂ) * (t : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [hexp1, mul_one, show Real.exp (-2 * π) = Real.exp (-π) * Real.exp (-π) by
        rw [← Real.exp_add]; congr 1; ring, mul_pow, ← mul_assoc]
      have hk := hKbd k; rw [norm_mul, norm_pow, hqhalf] at hk
      exact mul_le_mul_of_nonneg_right hk (by positivity)
    have hG_sum : Summable fun k : ℕ ↦ ∫ t, ‖G k t‖ ∂μ := by
      have hlt1 : Real.exp (-π) < 1 := exp_neg_pi_lt_half.trans (by norm_num : (1 / 2 : ℝ) < 1)
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left K)
      calc ∫ t, ‖G k t‖ ∂μ ≤ ∫ _t, K * (Real.exp (-π)) ^ k ∂μ :=
            integral_mono (hG_int k).norm (integrable_const _) (hG_bd k)
        _ = K * (Real.exp (-π)) ^ k := by simp [μ, Measure.real, Real.volume_Ioc]
    have hG_pt : ∀ t : ℝ, ∑' k : ℕ, G k t =
        φ.1 ⟨(t : ℂ) + I, by simp⟩ z * exp (-2 * π * I * (n : ℂ) * (t : ℂ)) := fun t ↦
      ((hq ⟨(t : ℂ) + I, by simp⟩ z).mul_right _).tsum_eq
    have hG_term : ∀ k : ℕ, ∫ t, G k t ∂μ =
        if k = n then f n z * Real.exp (-2 * π * (n : ℝ)) else 0 := fun k ↦ by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hre : ∀ t : ℝ, G k t = (f k z * (Real.exp (-2 * π * (k : ℝ)) : ℂ)) *
          exp (2 * π * I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := fun t ↦ by
        calc G k t
            = f k z * (exp ((k : ℂ) * (2 * π * I * ((t : ℂ) + I))) *
                exp (-2 * π * I * (n : ℂ) * (t : ℂ))) := by
              simp only [G, Function.Periodic.qParam, Complex.ofReal_one, div_one,
                ← Complex.exp_nat_mul]; ring_nf
          _ = f k z * (exp ((-2 * π * (k : ℝ) : ℝ) : ℂ) *
                exp (2 * π * I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
              rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast
              linear_combination 2 * π * (k : ℂ) * Complex.I_sq
          _ = (f k z * (Real.exp (-2 * π * (k : ℝ)) : ℂ)) *
                exp (2 * π * I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
              rw [Complex.ofReal_exp]; ring
      simp_rw [hre]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_zero_one']
      by_cases hkn : k = n
      · subst hkn; simp
      · have hne : (k : ℤ) - (n : ℤ) ≠ 0 := by omega
        simp only [hkn, hne, ite_false, mul_zero]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have h1 := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum
    simp_rw [hG_term, hG_pt] at h1
    rw [tsum_ite_eq] at h1
    exact h1
  obtain ⟨M1, hM1_nn, hM1⟩ := weakJacobi_im_one_bounded φ
  have hf_bd : ∀ (n : ℕ) (x y : ℝ), |y| ≤ 1 →
      ‖f n ((x : ℂ) + (y : ℂ) * I)‖ ≤ M1 * (Real.exp (2 * π)) ^ n := fun n x y hy ↦ by
    have h1 := congrArg norm (hf_int n ((x : ℂ) + (y : ℂ) * I))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have hint_le : ‖f n ((x : ℂ) + (y : ℂ) * I)‖ * Real.exp (-2 * π * (n : ℝ)) ≤ M1 := by
      rw [h1]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M1) fun t ht ↦ ?_).trans_eq
        (by norm_num)
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Complex.norm_exp,
        show (-2 * π * I * (n : ℂ) * (t : ℂ)).re = 0 by simp [Complex.mul_re],
        Real.exp_zero, mul_one]
      exact hM1 t ⟨ht.1.le, ht.2⟩ x y hy
    have hexp_inv : (Real.exp (-2 * π * (n : ℝ)))⁻¹ = (Real.exp (2 * π)) ^ n := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
    rw [← hexp_inv, ← mul_inv_cancel_right₀ (Real.exp_pos (-2 * π * (n : ℝ))).ne' ‖f n _‖]
    exact mul_le_mul_of_nonneg_right hint_le (by positivity)
  have hsum_geomZ : Summable fun l : ℤ ↦ (Real.exp (-2 * π)) ^ l.natAbs := by
    have hr : Real.exp (-2 * π) < 1 :=
      (Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])).trans
        (exp_neg_pi_lt_half.trans (by norm_num : (1 / 2 : ℝ) < 1))
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa only [Int.natAbs_natCast] using
        summable_geometric_of_lt_one (Real.exp_pos _).le hr,
      by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        summable_geometric_of_lt_one (Real.exp_pos _).le hr⟩
  have hc_int : ∀ (n : ℕ) (l : ℤ) (y : ℝ),
      c n l * (Real.exp (-2 * π * (l : ℝ) * y) : ℂ) =
        ∫ x in (0 : ℝ)..1, f n ((x : ℂ) + (y : ℂ) * I) *
          exp (-2 * π * I * (l : ℂ) * (x : ℂ)) := by
    intro n l y
    obtain ⟨K1, hK1_nn, hK1⟩ := exists_bound_of_summable (hf n (((y + 1 : ℝ) : ℂ) * I)).summable
    obtain ⟨K2, _, hK2⟩ := exists_bound_of_summable (hf n (((y - 1 : ℝ) : ℂ) * I)).summable
    let K : ℝ := max K1 K2
    have hK_nn : 0 ≤ K := le_trans hK1_nn (le_max_left _ _)
    have hdecay : ∀ k : ℤ,
        ‖c n k‖ * Real.exp (-2 * π * (k : ℝ) * y) ≤ K * (Real.exp (-2 * π)) ^ k.natAbs := fun k ↦ by
      have hnorm_y : ∀ (a : ℝ),
          ‖c n k * exp (2 * π * I * (k : ℂ) * ((a : ℂ) * I))‖ =
            ‖c n k‖ * Real.exp (-2 * π * (k : ℝ) * a) := fun a ↦ by
        rw [norm_mul, Complex.norm_exp]; congr 2; simp [Complex.mul_re]
      by_cases hk : 0 ≤ k
      · have h2 : ‖c n k‖ * Real.exp (-2 * π * (k : ℝ) * (y - 1)) ≤ K2 := by
          rw [← hnorm_y (y - 1)]; exact hK2 k
        have hnat : (k.natAbs : ℝ) = (k : ℝ) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hk]
        have hexp : Real.exp (-2 * π * (k : ℝ) * y) =
            Real.exp (-2 * π * (k : ℝ) * (y - 1)) * (Real.exp (-2 * π)) ^ k.natAbs := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, hnat]; congr 1; ring
        rw [hexp, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h2.trans (le_max_right _ _)) (by positivity)
      · have h1 : ‖c n k‖ * Real.exp (-2 * π * (k : ℝ) * (y + 1)) ≤ K1 := by
          rw [← hnorm_y (y + 1)]; exact hK1 k
        have hnat : (k.natAbs : ℝ) = -(k : ℝ) := by
          rw [← Int.cast_natCast, show (k.natAbs : ℤ) = -k by omega, Int.cast_neg]
        have hexp : Real.exp (-2 * π * (k : ℝ) * y) =
            Real.exp (-2 * π * (k : ℝ) * (y + 1)) * (Real.exp (-2 * π)) ^ k.natAbs := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, hnat]; congr 1; ring
        rw [hexp, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (by positivity)
    set μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let H : ℤ → ℝ → ℂ := fun k x ↦
      (c n k * exp (2 * π * I * (k : ℂ) * ((x : ℂ) + (y : ℂ) * I))) *
        exp (-2 * π * I * (l : ℂ) * (x : ℂ))
    have hH_int : ∀ k : ℤ, Integrable (H k) μ := fun k ↦
      (by dsimp only [H]; fun_prop : Continuous (H k))
        |>.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hH_bd : ∀ (k : ℤ) (x : ℝ), ‖H k x‖ ≤ K * (Real.exp (-2 * π)) ^ k.natAbs := fun k x ↦ by
      simp only [H, norm_mul, Complex.norm_exp,
        show (2 * π * I * (k : ℂ) * ((x : ℂ) + (y : ℂ) * I)).re = -2 * π * (k : ℝ) * y by
          simp [Complex.mul_re],
        show (-2 * π * I * (l : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
        Real.exp_zero, mul_one]
      exact hdecay k
    have hH_sum : Summable fun k : ℤ ↦ ∫ x, ‖H k x‖ ∂μ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (hsum_geomZ.mul_left K)
      calc ∫ x, ‖H k x‖ ∂μ ≤ ∫ _x, K * (Real.exp (-2 * π)) ^ k.natAbs ∂μ :=
            integral_mono (hH_int k).norm (integrable_const _) (hH_bd k)
        _ = K * (Real.exp (-2 * π)) ^ k.natAbs := by simp [μ, Measure.real, Real.volume_Ioc]
    have hH_pt : ∀ x : ℝ, ∑' k : ℤ, H k x =
        f n ((x : ℂ) + (y : ℂ) * I) * exp (-2 * π * I * (l : ℂ) * (x : ℂ)) := fun x ↦
      ((hf n ((x : ℂ) + (y : ℂ) * I)).mul_right _).tsum_eq
    have hH_term : ∀ k : ℤ, ∫ x, H k x ∂μ =
        if k = l then c n l * (Real.exp (-2 * π * (l : ℝ) * y) : ℂ) else 0 := fun k ↦ by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hre : ∀ x : ℝ, H k x = (c n k * (Real.exp (-2 * π * (k : ℝ) * y) : ℂ)) *
          exp (2 * π * I * ((k - l : ℤ) : ℂ) * (x : ℂ)) := fun x ↦ by
        calc H k x
            = c n k * (exp (2 * π * I * (k : ℂ) * ((x : ℂ) + (y : ℂ) * I)) *
                exp (-2 * π * I * (l : ℂ) * (x : ℂ))) := by simp only [H]; ring
          _ = c n k * (exp ((-2 * π * (k : ℝ) * y : ℝ) : ℂ) *
                exp (2 * π * I * ((k - l : ℤ) : ℂ) * (x : ℂ))) := by
              rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast
              linear_combination 2 * π * (k : ℂ) * (y : ℂ) * Complex.I_sq
          _ = (c n k * (Real.exp (-2 * π * (k : ℝ) * y) : ℂ)) *
                exp (2 * π * I * ((k - l : ℤ) : ℂ) * (x : ℂ)) := by
              rw [Complex.ofReal_exp]; ring
      simp_rw [hre]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_zero_one']
      by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl, sub_eq_zero.not.mpr hkl]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have h1 := MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hH_sum
    simp_rw [hH_term, hH_pt] at h1
    rw [tsum_ite_eq] at h1
    exact h1
  have hc_decay : ∀ (n : ℕ) (l : ℤ),
      ‖c n l‖ ≤ M1 * (Real.exp (2 * π)) ^ n * (Real.exp (-2 * π)) ^ l.natAbs := fun n l ↦ by
    let y : ℝ := if 0 ≤ l then -1 else 1
    have hy1 : |y| ≤ 1 := by simp only [y]; split_ifs <;> norm_num
    have h1 := congrArg norm (hc_int n l y)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have hint_le : ‖c n l‖ * Real.exp (-2 * π * (l : ℝ) * y) ≤ M1 * (Real.exp (2 * π)) ^ n := by
      rw [h1]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M1 * (Real.exp (2 * π)) ^ n) fun x _ ↦ ?_).trans_eq (by norm_num)
      rw [norm_mul, Complex.norm_exp,
        show (-2 * π * I * (l : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
        Real.exp_zero, mul_one]
      exact hf_bd n x y hy1
    have hexp_inv : (Real.exp (-2 * π * (l : ℝ) * y))⁻¹ = (Real.exp (-2 * π)) ^ l.natAbs := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1
      simp only [y]; split_ifs with hl
      · rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hl]; ring
      · rw [← Int.cast_natCast, show (l.natAbs : ℤ) = -l by omega, Int.cast_neg]; ring
    rw [← hexp_inv, ← mul_inv_cancel_right₀ (Real.exp_pos (-2 * π * (l : ℝ) * y)).ne' ‖c n l‖]
    exact mul_le_mul_of_nonneg_right hint_le (by positivity)
  let Sgeom : ℝ := ∑' l : ℤ, (Real.exp (-2 * π)) ^ l.natAbs
  have hsn : ∀ n : ℕ, Summable fun l : ℤ ↦ ‖c n l‖ := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hc_decay n) (hsum_geomZ.mul_left _)
  refine ⟨M1 * Sgeom, Real.exp (2 * π), mul_nonneg hM1_nn (tsum_nonneg fun _ ↦ by positivity),
    Real.one_le_exp (by positivity), hsn, fun n ↦ ?_⟩
  calc ∑' l : ℤ, ‖c n l‖
      ≤ ∑' l : ℤ, (M1 * (Real.exp (2 * π)) ^ n) * (Real.exp (-2 * π)) ^ l.natAbs :=
        (hsn n).tsum_le_tsum (hc_decay n) (hsum_geomZ.mul_left _)
    _ = M1 * Sgeom * (Real.exp (2 * π)) ^ n := by rw [tsum_mul_left]; ring

end CoefficientBounds

end TauCeti
