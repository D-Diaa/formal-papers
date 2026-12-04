module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P2.CotangentSeries
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P2.LocalCauchyIntegral
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P2.MultiplicativePoisson

import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Complements on Poisson Summation, Local Dirac Combs, and Cauchy Integrals

This module assembles and bridges the analytic number theory foundations for twisted multiplicative
Poisson summation with jump discontinuities, local Hecke Dirac combs as tempered distributions,
local Euler factor Cauchy contour shifts, and Mittag-Leffler partial-fraction bounds.

## Submodules

* `PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P2.PiecewisePoisson`: one-sided limits, the
  $1$-periodic sawtooth kernel, Dirichlet–Jordan pointwise Fourier inversion for piecewise-$C^1$
  periodic functions, and jump-discontinuity Poisson summation on $\mathbb{R}$.
* `PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P2.MultiplicativePoisson`: characters of
  $e^{\mathbb{Z}}$, canonical phase representatives in $[0, 2\pi)$, the Fourier–Mellin identity,
  untwisted and twisted multiplicative Poisson summation with jumps, base-$\theta$ scaling, and
  $2\pi i \mathbb{Z}$ translation invariance.
* `PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P2.DiracComb`: geometric and local Hecke Dirac
  combs in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$, decay and Schwartz-seminorm bounds, local Euler
  factors, Dirichlet series for $L_v'/L_v$, and simple-pole residues.
* `PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P2.LocalCauchyIntegral`: vertical contour shifts
  across the pole line $\mathrm{Re}(s) = \sigma$ for arbitrary $d < \sigma < a$ (without any
  $a \le 2$ restriction), Fubini series unfolding, and the Mellin–Dirac comb explicit formula.
* `PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P2.CotangentSeries`: Mittag-Leffler
  partial-fraction expansion of $(1 - e^{2\pi i z})^{-1}$ on $\mathbb{C} \setminus \mathbb{Z}$,
  locally uniform convergence, digamma reflection, and horizontal-line bounds on
  $\mathrm{Im}(z) = a$.

## Main declarations

* `Real.discreteTopology_expZSubgroup`, `Real.expZSubgroupToNNRealUnits`, `Real.posRealChar`,
  `Real.contDiffOn_expSubgroupLift`, `Real.expZCharOfReal`, `Real.expZCharOfReal_eq_iff`,
  `Real.surjective_pontryaginDual_map_expZSubgroup`, `Real.addCircleTwoPiEquivExpZDual`:
  Pontryagin duality $\mathbb{R}/2\pi\mathbb{Z} \simeq \widehat{e^{\mathbb{Z}}}$, lifting of every
  continuous character of $e^{\mathbb{Z}}$ to $\mathbb{R}_{>0} = \mathbb{R}_{\ge 0}^\times$, and
  smoothness of the lift $t \mapsto t^{-i u_0}$.
* `Complex.digamma_one_sub_eq_tsum`, `Complex.digamma_one_add_eq_tsum`,
  `Complex.digamma_eq_sub_inv_add_tsum`: paired partial-fraction series for the digamma function
  $\psi(1 - z)$, $\psi(1 + z)$, and $\psi(z)$.
* `HeckeAnalytic.exists_bound_norm_localDiracComb_lt`: tempered-distribution continuity bound
  for the local Hecke Dirac comb $D_{\chi, \mathfrak{p}}$.
* `HeckeAnalytic.logDeriv_localEulerFactor_eq_tsum_cotangentPartialFractionTerm`:
  Mittag-Leffler partial-fraction representation of $L_v'(\chi, s) / L_v(\chi, s)$.
* `HeckeAnalytic.mellin_logDeriv_localEulerFactor_eq_localDiracComb`,
  `HeckeAnalytic.hecke_localCauchy_line_shift`,
  `HeckeAnalytic.hecke_mellin_localDiracComb_explicit_formula`: bridge uniting
  `HeckeAnalytic.localDiracComb`, `logDeriv (localEulerFactor ...)`, and Mellin inversion for
  unitary Hecke characters and arbitrary $d < \sigma < a$.
* `HeckeAnalytic.mellin_logDeriv_localEulerFactor_rat_gaussian_witness`: concrete non-vacuity
  witness on $\mathbb{Q}$, $\chi = 1$, the prime above $2$, $\sigma = 0$, $a = 5 > 2$, and the
  Schwartz Gaussian $x \mapsto e^{-x^2}$.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff NNReal Real SchwartzMap

/-! ### Part 1: Pontryagin Dual of `e^ℤ` and Smooth Lifts to `ℝ_{>0}` -/

namespace Real

section ExpZDual

private lemma mem_expZSubgroup_iff (u : ℝˣ) :
    u ∈ expZSubgroup ↔ ∃ m : ℤ, u = expZUnit ^ m := by
  rw [expZSubgroup_def, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, rfl⟩

/-- The discrete multiplicative subgroup $e^{\mathbb{Z}} \subset \mathbb{R}^\times$ carries the
discrete topology. -/
theorem discreteTopology_expZSubgroup : DiscreteTopology expZSubgroup := inferInstance

/-- Every element of `Real.expZSubgroup` has strictly positive real value. -/
theorem expZSubgroup_val_pos (g : expZSubgroup) : 0 < ((g : ℝˣ) : ℝ) := by
  obtain ⟨m, hm⟩ := (mem_expZSubgroup_iff (g : ℝˣ)).mp g.2
  have hval : ((g : ℝˣ) : ℝ) = Real.exp m := by
    rw [hm]
    simpa [expZPow_def, expZGen_def] using expZPow_val m
  rw [hval]
  exact Real.exp_pos _

/-- The canonical continuous inclusion of $e^{\mathbb{Z}}$ into
$\mathbb{R}_{>0} = \mathbb{R}_{\ge 0}^\times$. -/
noncomputable def expZSubgroupToNNRealUnits : expZSubgroup →ₜ* ℝ≥0ˣ where
  toFun g := Units.mk0 ⟨((g : ℝˣ) : ℝ), (expZSubgroup_val_pos g).le⟩
    (NNReal.coe_ne_zero.mp (expZSubgroup_val_pos g).ne')
  map_one' := by
    apply Units.ext
    apply NNReal.eq
    simp [Units.mk0]
    rfl
  map_mul' g₁ g₂ := by
    apply Units.ext
    apply NNReal.eq
    simp [Units.mk0]
    rfl
  continuous_toFun := continuous_of_discreteTopology

/-- Definitional unfolding of `Real.expZSubgroupToNNRealUnits`. -/
theorem expZSubgroupToNNRealUnits_def (g : expZSubgroup) :
    ((expZSubgroupToNNRealUnits g : ℝ≥0ˣ) : ℝ) = ((g : ℝˣ) : ℝ) := by
  rfl

/-- Evaluation of `Real.expZSubgroupToNNRealUnits` on `expZPow m`. -/
@[simp]
theorem expZSubgroupToNNRealUnits_expZPow (m : ℤ) :
    ((expZSubgroupToNNRealUnits (expZPow m) : ℝ≥0ˣ) : ℝ) = Real.exp m := by
  rw [expZSubgroupToNNRealUnits_def, expZPow_val]

/-- The continuous unitary character $t \mapsto t^{-i u_0}$ on
$\mathbb{R}_{>0} = \mathbb{R}_{\ge 0}^\times$. -/
noncomputable def posRealChar (u₀ : ℝ) : PontryaginDual ℝ≥0ˣ where
  toFun t := Circle.exp (-u₀ * Real.log ((t : ℝ≥0) : ℝ))
  map_one' := by simp
  map_mul' t₁ t₂ := by
    have ht1 : ((t₁ : ℝ≥0) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr t₁.ne_zero
    have ht2 : ((t₂ : ℝ≥0) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr t₂.ne_zero
    simp only [Units.val_mul, NNReal.coe_mul, Real.log_mul ht1 ht2, mul_add, Circle.exp_add]
  continuous_toFun := by
    have hcoe : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.comp Units.continuous_val
    have hlog : Continuous (fun t : ℝ≥0ˣ ↦ Real.log ((t : ℝ≥0) : ℝ)) :=
      hcoe.log fun t ↦ NNReal.coe_ne_zero.mpr t.ne_zero
    exact Circle.exp.continuous.comp (continuous_const.mul hlog)

/-- Definitional evaluation of `Real.posRealChar`. -/
@[simp]
theorem posRealChar_apply (u₀ : ℝ) (t : ℝ≥0ˣ) :
    posRealChar u₀ t = Circle.exp (-u₀ * Real.log ((t : ℝ≥0) : ℝ)) := by
  rfl

/-- Compatibility of `Real.posRealChar` with `Real.expSubgroupLift` in `ℂ`. -/
theorem coe_posRealChar_apply (u₀ : ℝ) (t : ℝ≥0ˣ) :
    (posRealChar u₀ t : ℂ) = expSubgroupLift u₀ ((t : ℝ≥0) : ℝ) := by
  have ht_pos : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)
  rw [posRealChar_apply, Circle.coe_exp, expSubgroupLift_def,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
    ← Complex.ofReal_log ht_pos.le]
  congr 1
  push_cast
  ring

/-- The lifted character $\tilde{\chi}(t) = t^{-i u_0}$ is $C^\infty$-smooth on $(0, \infty)$. -/
theorem contDiffOn_expSubgroupLift (u₀ : ℝ) :
    ContDiffOn ℝ ⊤ (expSubgroupLift u₀) (Set.Ioi (0 : ℝ)) := by
  have hlog : ContDiffOn ℝ ⊤ Real.log (Set.Ioi (0 : ℝ)) :=
    fun x hx ↦ (Real.contDiffAt_log.mpr (mem_Ioi.mp hx).ne').contDiffWithinAt
  have harg : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ (-Complex.I * (u₀ : ℂ)) * (Real.log x : ℂ))
      (Set.Ioi (0 : ℝ)) :=
    contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hlog)
  refine (Complex.contDiff_exp.comp_contDiffOn harg).congr fun x hx ↦ ?_
  have hx_pos : 0 < x := mem_Ioi.mp hx
  rw [expSubgroupLift_def, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
    ← Complex.ofReal_log hx_pos.le, mul_comm]
  rfl

/-- The continuous character of $e^{\mathbb{Z}}$ determined by $u \in \mathbb{R}$, sending
$e^m \mapsto e^{-i u m}$. -/
noncomputable def expZCharOfReal (u : ℝ) : PontryaginDual expZSubgroup :=
  PontryaginDual.map expZSubgroupToNNRealUnits (posRealChar u)

/-- Definitional unfolding of `Real.expZCharOfReal`. -/
theorem expZCharOfReal_def (u : ℝ) :
    expZCharOfReal u = PontryaginDual.map expZSubgroupToNNRealUnits (posRealChar u) := by
  rfl

/-- Evaluation of `Real.expZCharOfReal u` on `expZPow m`. -/
@[simp]
theorem expZCharOfReal_apply_expZPow (u : ℝ) (m : ℤ) :
    expZCharOfReal u (expZPow m) = Circle.exp (-u * m) := by
  rw [expZCharOfReal_def, PontryaginDual.map_apply, posRealChar_apply,
    expZSubgroupToNNRealUnits_expZPow, Real.log_exp]

/-- Evaluation of `Real.expZCharOfReal u` on the generator `expZGen`. -/
@[simp]
theorem expZCharOfReal_apply_expZGen (u : ℝ) :
    expZCharOfReal u expZGen = Circle.exp (-u) := by
  simpa using expZCharOfReal_apply_expZPow u 1

/-- Two parameters $u_1, u_2 \in \mathbb{R}$ determine the same character of $e^{\mathbb{Z}}$
if and only if $u_1 - u_2 \in 2\pi\mathbb{Z}$. -/
theorem expZCharOfReal_eq_iff (u₁ u₂ : ℝ) :
    expZCharOfReal u₁ = expZCharOfReal u₂ ↔ ∃ k : ℤ, u₁ - u₂ = 2 * Real.pi * k := by
  constructor
  · intro h
    have hgen : Circle.exp (-u₁) = Circle.exp (-u₂) := by
      simpa using congrArg (fun χ : PontryaginDual expZSubgroup ↦ χ expZGen) h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hgen
    exact ⟨-m, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    refine PontryaginDual.ext fun ⟨u, hu⟩ ↦ ?_
    obtain ⟨m, rfl⟩ := (mem_expZSubgroup_iff u).mp hu
    have hpow : (⟨expZUnit ^ m, hu⟩ : expZSubgroup) = expZPow m := rfl
    rw [hpow, expZCharOfReal_apply_expZPow, expZCharOfReal_apply_expZPow, Circle.exp_eq_exp]
    refine ⟨-(k * m), ?_⟩
    push_cast
    linear_combination -(m : ℝ) * hk

/-- Any continuous character $\chi \in \widehat{e^{\mathbb{Z}}}$ is recovered by
`expZCharOfReal (χ expZGen).negArgIco`. -/
theorem expZCharOfReal_negArgIco (χ : PontryaginDual expZSubgroup) :
    expZCharOfReal (χ expZGen).negArgIco = χ := by
  refine PontryaginDual.ext fun ⟨u, hu⟩ ↦ ?_
  obtain ⟨m, rfl⟩ := (mem_expZSubgroup_iff u).mp hu
  have hpow : (⟨expZUnit ^ m, hu⟩ : expZSubgroup) = expZPow m := rfl
  rw [hpow, expZCharOfReal_apply_expZPow, expZPow_def, map_zpow]
  have h1 : Circle.exp (-(χ expZGen).negArgIco * (m : ℝ)) =
      (Circle.exp (-(χ expZGen).negArgIco)) ^ m := by
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [h1, Circle.exp_neg_negArgIco]

/-- **Every continuous character of $e^{\mathbb{Z}}$ lifts to a continuous character of
$\mathbb{R}_{>0} = \mathbb{R}_{\ge 0}^\times$.** -/
theorem surjective_pontryaginDual_map_expZSubgroup :
    Function.Surjective (PontryaginDual.map expZSubgroupToNNRealUnits) :=
  fun χ ↦ ⟨posRealChar (χ expZGen).negArgIco, expZCharOfReal_negArgIco χ⟩

private noncomputable def addCircleTwoPiToExpZDualFun
    (x : Multiplicative (AddCircle (2 * Real.pi))) : PontryaginDual expZSubgroup :=
  expZCharOfReal (AddCircle.homeomorphCircle' (Multiplicative.toAdd x)).val.arg

private lemma addCircleTwoPiToExpZDualFun_ofAdd (u : ℝ) :
    addCircleTwoPiToExpZDualFun (Multiplicative.ofAdd (u : AddCircle (2 * Real.pi))) =
      expZCharOfReal u := by
  dsimp only [addCircleTwoPiToExpZDualFun]
  rw [toAdd_ofAdd, AddCircle.homeomorphCircle'_apply_mk, expZCharOfReal_eq_iff]
  have hexp : Circle.exp (Circle.exp u).val.arg = Circle.exp u := Circle.exp_arg (Circle.exp u)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
  exact ⟨m, by linarith⟩

/-- **Pontryagin dual isomorphism $\mathbb{R}/2\pi\mathbb{Z} \simeq \widehat{e^{\mathbb{Z}}}$**:
the quotient circle `Multiplicative (AddCircle (2 * Real.pi))` is isomorphic as a topological group
to `PontryaginDual Real.expZSubgroup` via
$u \bmod 2\pi\mathbb{Z} \mapsto (e^m \mapsto e^{-i u m})$. -/
noncomputable def addCircleTwoPiEquivExpZDual :
    Multiplicative (AddCircle (2 * Real.pi)) ≃ₜ* PontryaginDual expZSubgroup := by
  have hmul : ∀ x y : Multiplicative (AddCircle (2 * Real.pi)),
      addCircleTwoPiToExpZDualFun (x * y) =
        addCircleTwoPiToExpZDualFun x * addCircleTwoPiToExpZDualFun y := by
    intro x y
    induction x using Multiplicative.rec with
    | ofAdd a =>
      induction y using Multiplicative.rec with
      | ofAdd b =>
        induction a using QuotientAddGroup.induction_on
        induction b using QuotientAddGroup.induction_on
        rw [← ofAdd_add, ← QuotientAddGroup.mk_add, addCircleTwoPiToExpZDualFun_ofAdd,
          addCircleTwoPiToExpZDualFun_ofAdd, addCircleTwoPiToExpZDualFun_ofAdd]
        refine PontryaginDual.ext fun ⟨u, hu⟩ ↦ ?_
        obtain ⟨m, rfl⟩ := (mem_expZSubgroup_iff u).mp hu
        have hpow : (⟨expZUnit ^ m, hu⟩ : expZSubgroup) = expZPow m := rfl
        rw [hpow]
        change expZCharOfReal _ (expZPow m) =
          expZCharOfReal _ (expZPow m) * expZCharOfReal _ (expZPow m)
        rw [expZCharOfReal_apply_expZPow, expZCharOfReal_apply_expZPow,
          expZCharOfReal_apply_expZPow, ← Circle.exp_add]
        congr 1
        ring
  have hbij : Function.Bijective addCircleTwoPiToExpZDualFun := by
    constructor
    · intro x y hxy
      induction x using Multiplicative.rec with
      | ofAdd a =>
        induction y using Multiplicative.rec with
        | ofAdd b =>
          induction a using QuotientAddGroup.induction_on
          induction b using QuotientAddGroup.induction_on
          rw [addCircleTwoPiToExpZDualFun_ofAdd, addCircleTwoPiToExpZDualFun_ofAdd,
            expZCharOfReal_eq_iff] at hxy
          obtain ⟨k, hk⟩ := hxy
          congr 1
          rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
          refine ⟨-k, ?_⟩
          rw [zsmul_eq_mul]
          push_cast
          linarith
    · intro χ
      exact ⟨Multiplicative.ofAdd ((χ expZGen).negArgIco : AddCircle (2 * Real.pi)),
        by rw [addCircleTwoPiToExpZDualFun_ofAdd, expZCharOfReal_negArgIco]⟩
  have hcont_toFun : Continuous addCircleTwoPiToExpZDualFun := by
    have hcont_uncurry : Continuous (Function.uncurry fun
        (x : Multiplicative (AddCircle (2 * Real.pi))) (g : expZSubgroup) ↦
          addCircleTwoPiToExpZDualFun x g) := by
      have hrewrite : (Function.uncurry fun
          (x : Multiplicative (AddCircle (2 * Real.pi))) (g : expZSubgroup) ↦
            addCircleTwoPiToExpZDualFun x g) = fun p ↦
            (AddCircle.homeomorphCircle' (Multiplicative.toAdd p.1))⁻¹ ^
              (Classical.choose ((mem_expZSubgroup_iff (p.2 : ℝˣ)).mp p.2.2)) := by
        ext ⟨x, ⟨u, hu⟩⟩
        set m : ℤ := Classical.choose ((mem_expZSubgroup_iff u).mp hu)
        have hm : u = expZUnit ^ m := Classical.choose_spec ((mem_expZSubgroup_iff u).mp hu)
        induction x using Multiplicative.rec with
        | ofAdd a =>
          induction a using QuotientAddGroup.induction_on with | _ r =>
          dsimp only [Function.uncurry]
          rw [addCircleTwoPiToExpZDualFun_ofAdd, toAdd_ofAdd, AddCircle.homeomorphCircle'_apply_mk]
          have hpow : (⟨u, hu⟩ : expZSubgroup) = expZPow m := Subtype.ext hm
          rw [hpow, expZCharOfReal_apply_expZPow]
          rw [Circle.coe_exp, Circle.coe_zpow, Circle.coe_inv_eq_conj, Circle.coe_exp,
            ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
            ← Complex.exp_int_mul]
          congr 1
          push_cast
          ring
      rw [hrewrite, continuous_iff_continuousAt]
      intro ⟨x₀, g₀⟩
      have hg_nhds : {g₀} ∈ 𝓝 g₀ := isOpen_discrete {g₀} |>.mem_nhds rfl
      have hprod_nhds : Set.univ ×ˢ ({g₀} : Set expZSubgroup) ∈ 𝓝 (x₀, g₀) :=
        prod_mem_nhds Filter.univ_mem hg_nhds
      have hcont_fixed : Continuous (fun p : Multiplicative (AddCircle (2 * Real.pi)) ×
          expZSubgroup ↦ (AddCircle.homeomorphCircle' (Multiplicative.toAdd p.1))⁻¹ ^
            (Classical.choose ((mem_expZSubgroup_iff (g₀ : ℝˣ)).mp g₀.2))) :=
        (continuous_zpow _).comp
          (((AddCircle.homeomorphCircle'.continuous.comp continuous_id).comp continuous_fst).inv)
      refine hcont_fixed.continuousAt.congr ?_
      filter_upwards [hprod_nhds] with p hp
      have hpg : p.2 = g₀ := hp.2
      simp [hpg]
    exact ContinuousMonoidHom.continuous_of_continuous_uncurry
      (fun x ↦ addCircleTwoPiToExpZDualFun x) hcont_uncurry
  let monHom : Multiplicative (AddCircle (2 * Real.pi)) →* PontryaginDual expZSubgroup :=
    { toFun := addCircleTwoPiToExpZDualFun
      map_one' := by
        have h1 := addCircleTwoPiToExpZDualFun_ofAdd 0
        have h0 : (1 : Multiplicative (AddCircle (2 * Real.pi))) =
            Multiplicative.ofAdd ((0 : ℝ) : AddCircle (2 * Real.pi)) := rfl
        rw [h0, h1]
        refine PontryaginDual.ext fun ⟨u, hu⟩ ↦ ?_
        obtain ⟨m, rfl⟩ := (mem_expZSubgroup_iff u).mp hu
        have hpow : (⟨expZUnit ^ m, hu⟩ : expZSubgroup) = expZPow m := rfl
        rw [hpow, expZCharOfReal_apply_expZPow]
        simp
      map_mul' := hmul }
  let mulEquiv : Multiplicative (AddCircle (2 * Real.pi)) ≃* PontryaginDual expZSubgroup :=
    MulEquiv.ofBijective monHom hbij
  have : CompactSpace (AddCircle (2 * Real.pi)) := AddCircle.homeomorphCircle'.symm.compactSpace
  have : CompactSpace (Multiplicative (AddCircle (2 * Real.pi))) :=
    inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  let homeo : Multiplicative (AddCircle (2 * Real.pi)) ≃ₜ PontryaginDual expZSubgroup :=
    hcont_toFun.homeoOfEquivCompactToT2 (f := mulEquiv.toEquiv)
  exact
    { toMulEquiv := mulEquiv
      continuous_toFun := homeo.continuous_toFun
      continuous_invFun := homeo.continuous_invFun }

/-- Evaluation of `Real.addCircleTwoPiEquivExpZDual` on a quotient class `u mod 2π`. -/
@[simp]
theorem addCircleTwoPiEquivExpZDual_apply_ofAdd (u : ℝ) :
    addCircleTwoPiEquivExpZDual (Multiplicative.ofAdd (u : AddCircle (2 * Real.pi))) =
      expZCharOfReal u := by
  exact addCircleTwoPiToExpZDualFun_ofAdd u

end ExpZDual

end Real

/-! ### Part 2: Digamma Partial-Fraction Series -/

namespace Complex

/-- **Digamma partial-fraction series for $\psi(1 - z)$**: for
$z \in \mathbb{C} \setminus \mathbb{N}_{>0}$,
$\psi(1 - z) = -\gamma + \sum_{m \ge 1} \left(\frac{1}{z - m} + \frac{1}{m}\right)$. -/
theorem digamma_one_sub_eq_tsum {z : ℂ} (hz : ∀ m : ℕ, z ≠ ((m : ℂ) + 1)) :
    digamma (1 - z) = -Real.eulerMascheroniConstant +
      ∑' m : ℕ, (1 / (z - ((m : ℂ) + 1)) + 1 / ((m : ℂ) + 1)) := by
  have hreg : ∀ m : ℕ, 1 - z ≠ -(m : ℂ) := fun m h ↦ hz m (by linear_combination -h)
  rw [digamma_eq_gaussSeries hreg]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hsub : (1 : ℂ) - z + (m : ℂ) = -(z - ((m : ℂ) + 1)) := by ring
  rw [hsub, div_neg]
  ring

/-- **Digamma partial-fraction series for $\psi(1 + z)$**: for
$-z \in \mathbb{C} \setminus \mathbb{N}_{>0}$,
$\psi(1 + z) = -\gamma + \sum_{m \ge 1} \left(\frac{1}{m} - \frac{1}{z + m}\right)$. -/
theorem digamma_one_add_eq_tsum {z : ℂ} (hz : ∀ m : ℕ, z ≠ -((m : ℂ) + 1)) :
    digamma (1 + z) = -Real.eulerMascheroniConstant +
      ∑' m : ℕ, (1 / ((m : ℂ) + 1) - 1 / (z + ((m : ℂ) + 1))) := by
  have hneg : ∀ m : ℕ, -z ≠ ((m : ℂ) + 1) := fun m h ↦ hz m (by linear_combination -h)
  have h := digamma_one_sub_eq_tsum hneg
  rw [sub_neg_eq_add] at h
  rw [h]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hsub : -z - ((m : ℂ) + 1) = -(z + ((m : ℂ) + 1)) := by ring
  rw [hsub, div_neg]
  ring

/-- **Digamma partial-fraction series for $\psi(z)$**: for
$z \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$,
$\psi(z) = -\gamma - \frac{1}{z} + \sum_{m \ge 1} \left(\frac{1}{m} - \frac{1}{z + m}\right)$. -/
theorem digamma_eq_sub_inv_add_tsum {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    digamma z = -Real.eulerMascheroniConstant - 1 / z +
      ∑' m : ℕ, (1 / ((m : ℂ) + 1) - 1 / (z + ((m : ℂ) + 1))) := by
  have hrec := digamma_apply_add_one z hz
  have h1 : ∀ m : ℕ, z ≠ -((m : ℂ) + 1) := fun m h ↦ by
    have := hz (m + 1)
    push_cast at this
    exact this h
  have hadd := digamma_one_add_eq_tsum h1
  rw [add_comm (1 : ℂ) z, hrec] at hadd
  rw [one_div]
  linear_combination hadd

end Complex

/-! ### Part 3: Local Dirac Comb Continuity, Partial-Fraction Bridge, and Hecke Cauchy Formula -/

namespace HeckeAnalytic

open TauCeti.GlobalNumberFields IsDedekindDomain TemperedDistribution
open scoped NumberField

section LocalDiracCombContinuity

variable {K : Type*} [Field K] [NumberField K]

/-- **Tempered-distribution continuity bound for $D_{\chi, \mathfrak{p}}$**: for any
$\varepsilon > 0$, there exists $B > 0$ (depending only on $\varepsilon$ and $N(\mathfrak{p})$)
such that every Schwartz function $f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ with
$\|f(x)\| \le B / (1 + |x|^{\sigma + 2})$ satisfies
$\|D_{\chi, \mathfrak{p}}(f)\| < \varepsilon$. -/
theorem exists_bound_norm_localDiracComb_lt (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (hv : χ.conductorExponent v = 0) (σ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ f : 𝓢(ℝ, ℂ),
      (∀ x : ℝ, ‖f x‖ ≤ B / (1 + |x| ^ (σ + 2))) →
      ‖localDiracComb χ hχ v hv σ f‖ < ε := by
  have hq : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq2 : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ 2 - 1 := by nlinarith
  let B : ℝ := (ε / 2) * ((Ideal.absNorm v.asIdeal : ℝ) ^ 2 - 1)
  have hB : 0 < B := by positivity
  refine ⟨B, hB, fun f hf ↦ ?_⟩
  have hdec : ∀ x : ℝ, 1 ≤ |x| → ‖f x‖ ≤ B * |x| ^ (-(σ + 2)) := by
    intro x hx
    have hx_pos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
    have hpow_pos : 0 < |x| ^ (σ + 2) := Real.rpow_pos_of_pos hx_pos _
    calc ‖f x‖ ≤ B / (1 + |x| ^ (σ + 2)) := hf x
      _ ≤ B / |x| ^ (σ + 2) :=
            div_le_div_of_nonneg_left hB.le hpow_pos (by linarith)
      _ = B * |x| ^ (-(σ + 2)) := by
            rw [div_eq_mul_inv, Real.rpow_neg hx_pos.le]
  have hle := norm_localDiracComb_apply_le_of_decay hχ hv hdec
  have hval : B / ((Ideal.absNorm v.asIdeal : ℝ) ^ 2 - 1) = ε / 2 := by
    dsimp only [B]
    field_simp [hq2.ne']
  linarith

end LocalDiracCombContinuity

section PartialFractionBridge

/-- **Partial-fraction expansion of $L_v'(s) / L_v(s)$**: combining the exponential change of
variables $z = (i s \log q - \theta) / (2\pi)$ with the Mittag-Leffler series of
$(1 - e^{2\pi i z})^{-1}$ expresses `logDeriv (localEulerFactor q (exp (-I * θ))) s` directly via
`Complex.cotangentPartialFractionTerm z m`. -/
theorem logDeriv_localEulerFactor_eq_tsum_cotangentPartialFractionTerm {q : ℝ} (hq : 1 < q)
    (θ : ℝ) {s : ℂ}
    (hz : ∀ m : ℤ, (Complex.I * s * (Real.log q : ℂ) - (θ : ℂ)) / (2 * Real.pi) ≠ m) :
    let z : ℂ := (Complex.I * s * (Real.log q : ℂ) - (θ : ℂ)) / (2 * Real.pi)
    logDeriv (localEulerFactor q (Complex.exp (-Complex.I * θ))) s =
      (Real.log q : ℂ) * (1 / 2 + 1 / (2 * Real.pi * Complex.I * z) +
        1 / (2 * Real.pi * Complex.I) * ∑' m : ℤ, Complex.cotangentPartialFractionTerm z m) := by
  intro z
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hexp_eq : Complex.exp (-Complex.I * θ) * (q : ℂ) ^ (-s) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
    rw [Complex.cpow_def_of_ne_zero hqc, ← Complex.exp_add, ← Complex.ofReal_log hq0.le]
    congr 1
    dsimp only [z]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2pi]
    linear_combination -s * (Real.log q : ℂ) * Complex.I_sq
  have hden : 1 - Complex.exp (-Complex.I * θ) * (q : ℂ) ^ (-s) ≠ 0 := by
    rw [hexp_eq]
    exact Complex.one_sub_exp_two_pi_I_ne_zero hz
  have hbridge := (logDeriv_localEulerFactor_exp_eq hq θ hden).2
  rw [hbridge, Complex.inv_one_sub_exp_two_pi_I_eq_tsum hz]
  ring

/-- Uniform vertical-line bound for `logDeriv (localEulerFactor q c)` along
$\mathrm{Re}(s) = a \ne 0$, derived from the horizontal-line bound for the cotangent
partial-fraction series. -/
theorem exists_norm_logDeriv_localEulerFactor_le_of_re {q : ℝ} (hq : 1 < q) (θ : ℝ)
    {a : ℝ} (ha : a ≠ 0) :
    ∃ C > 0, ∀ t : ℝ,
      ‖logDeriv (localEulerFactor q (Complex.exp (-Complex.I * θ)))
        ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  have ha' : a * Real.log q / (2 * Real.pi) ≠ 0 :=
    div_ne_zero (mul_ne_zero ha hlog_pos.ne') Real.two_pi_pos.ne'
  obtain ⟨C₀, hC₀, hbound⟩ := Complex.exists_norm_tsum_cotangentPartialFractionTerm_le ha'
  let A : ℝ := |a * Real.log q / (2 * Real.pi)|
  have hA : 0 < A := abs_pos.mpr ha'
  let C : ℝ := Real.log q * (1 / 2 + 1 / (2 * Real.pi * A) + C₀ / (2 * Real.pi))
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun t ↦ ?_⟩
  let s : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  let z : ℂ := (Complex.I * s * (Real.log q : ℂ) - (θ : ℂ)) / (2 * Real.pi)
  have hzim : z.im = a * Real.log q / (2 * Real.pi) := by
    dsimp only [z, s]
    have h2pi_c : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi_c, Complex.div_ofReal_im]
    simp only [sub_im, mul_im, mul_re, I_re, I_im, add_re, add_im, ofReal_re, ofReal_im,
      zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
  have hz_ne : ∀ m : ℤ, z ≠ m := fun m hm ↦ by
    have him := congrArg Complex.im hm
    rw [hzim, Complex.intCast_im] at him
    exact ha' him
  rw [logDeriv_localEulerFactor_eq_tsum_cotangentPartialFractionTerm hq θ hz_ne]
  have hz_ge : A ≤ ‖z‖ := by
    dsimp only [A]
    rw [← hzim]
    exact Complex.abs_im_le_norm z
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hnorm_2piI : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hterm1 : ‖(1 : ℂ) / (2 * Real.pi * Complex.I * z)‖ ≤ 1 / (2 * Real.pi * A) := by
    rw [norm_div, norm_one, norm_mul, hnorm_2piI]
    exact one_div_le_one_div_of_le (mul_pos h2pi_pos hA)
      (mul_le_mul_of_nonneg_left hz_ge h2pi_pos.le)
  have hterm2 : ‖(1 : ℂ) / (2 * Real.pi * Complex.I) *
      ∑' m : ℤ, Complex.cotangentPartialFractionTerm z m‖ ≤ C₀ / (2 * Real.pi) := by
    rw [norm_mul, norm_div, norm_one, hnorm_2piI, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hbound z hzim) h2pi_pos.le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ hlog_pos.le
  calc ‖(1 : ℂ) / 2 + 1 / (2 * Real.pi * Complex.I * z) +
        1 / (2 * Real.pi * Complex.I) * ∑' m : ℤ, Complex.cotangentPartialFractionTerm z m‖
      ≤ ‖(1 : ℂ) / 2 + 1 / (2 * Real.pi * Complex.I * z)‖ +
          ‖(1 : ℂ) / (2 * Real.pi * Complex.I) *
            ∑' m : ℤ, Complex.cotangentPartialFractionTerm z m‖ := norm_add_le _ _
    _ ≤ (‖(1 : ℂ) / 2‖ + ‖(1 : ℂ) / (2 * Real.pi * Complex.I * z)‖) +
          C₀ / (2 * Real.pi) := add_le_add (norm_add_le _ _) hterm2
    _ ≤ 1 / 2 + 1 / (2 * Real.pi * A) + C₀ / (2 * Real.pi) := by
          have hhalf : ‖(1 : ℂ) / 2‖ = 1 / 2 := by norm_num
          linarith

end PartialFractionBridge

section HeckeCauchyBridge

variable {K : Type*} [Field K] [NumberField K]

/-- **Local Cauchy integral equals local Dirac comb** (valid for all $\sigma < a$ without any
$a \le 2$ restriction): for a unitary Hecke character $\chi$, an unramified finite prime $v$, and a
Schwartz function $f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ whose Mellin transform converges
and is vertically integrable on $\mathrm{Re}(s) = a > \sigma$, the right-line Cauchy integral of
$(\mathcal{M}f)(s)\, L_v'(\chi, s - \sigma) / L_v(\chi, s - \sigma)$ equals
$-\log N(\mathfrak{p}) \cdot D_{\chi, \mathfrak{p}, \sigma}(f)$. -/
theorem mellin_logDeriv_localEulerFactor_eq_localDiracComb
    (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (hv : χ.conductorExponent v = 0)
    {σ a : ℝ} (ha : σ < a) {f : 𝓢(ℝ, ℂ)}
    (hconv : MellinConvergent (f : ℝ → ℂ) a)
    (hvi : Complex.VerticalIntegrable (mellin (f : ℝ → ℂ)) a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, mellin (f : ℝ → ℂ) ((a : ℂ) + (t : ℂ) * Complex.I) *
        logDeriv (localEulerFactor (Ideal.absNorm v.asIdeal : ℝ) (χ.localHeckeCharVal v))
          ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) =
      -(Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) * localDiracComb χ hχ v hv σ f := by
  have hq : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq0 : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := zero_lt_one.trans hq
  have hc : ‖χ.localHeckeCharVal v‖ = 1 := HeckeCharacter.norm_localHeckeCharVal_eq_one hχ hv
  have hright := mellin_localEulerLogDeriv_right_line hq hc ha hconv hvi
    (fun m ↦ f.continuous.continuousAt)
  have hld : ∀ t : ℝ,
      logDeriv (localEulerFactor (Ideal.absNorm v.asIdeal : ℝ) (χ.localHeckeCharVal v))
        ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) =
      localEulerLogDeriv (Ideal.absNorm v.asIdeal : ℝ) (χ.localHeckeCharVal v)
        ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) := fun t ↦
    logDeriv_localEulerFactor hq0 _
      (one_sub_mul_cpow_neg_ne_zero hq hc.le (by simp [sub_pos.mpr ha]))
  simp_rw [hld]
  rw [hright.2, localDiracComb_def, geometricDiracComb_apply]

/-- **Hecke-character local Cauchy line shift** (valid for all $d < \sigma < a$): shifting the
vertical integral of $\Phi(s)\, L_v'(\chi, s - \sigma) / L_v(\chi, s - \sigma)$ from
$\mathrm{Re}(s) = a$ to $\mathrm{Re}(s) = d$ picks up the residue sum over the vertical pole lattice
of $L_v(\chi, s - \sigma)$. -/
theorem hecke_localCauchy_line_shift
    (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (hv : χ.conductorExponent v = 0)
    {d σ a : ℝ} (hd : d < σ) (ha : σ < a) {U : Set ℂ} (hU : IsOpen U)
    (hstrip : Set.Icc d a ×ℂ Set.univ ⊆ U) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U)
    (hdecay : ∃ M : ℝ, ∀ x ∈ Set.Icc d a, ∀ t : ℝ,
      ‖Φ ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2)) :
    let q : ℝ := (Ideal.absNorm v.asIdeal : ℝ)
    let θ : ℝ := -Complex.arg (χ.localHeckeCharVal v)
    Summable (fun k : ℤ ↦ Φ (localEulerPole q θ σ k)) ∧
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
          logDeriv (localEulerFactor q (χ.localHeckeCharVal v))
            ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, Φ ((d : ℂ) + (t : ℂ) * Complex.I) *
          logDeriv (localEulerFactor q (χ.localHeckeCharVal v))
            ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) =
      -∑' k : ℤ, Φ (localEulerPole q θ σ k) := by
  have hq : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq0 : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := zero_lt_one.trans hq
  have hc : ‖χ.localHeckeCharVal v‖ = 1 := HeckeCharacter.norm_localHeckeCharVal_eq_one hχ hv
  have hshift := localCauchy_line_shift_of_norm_eq_one hq hc hd ha hU hstrip hΦ hdecay
  have hld_a : ∀ t : ℝ,
      logDeriv (localEulerFactor (Ideal.absNorm v.asIdeal : ℝ) (χ.localHeckeCharVal v))
        ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) =
      localEulerLogDeriv (Ideal.absNorm v.asIdeal : ℝ) (χ.localHeckeCharVal v)
        ((a : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) := fun t ↦
    logDeriv_localEulerFactor hq0 _
      (one_sub_mul_cpow_neg_ne_zero hq hc.le (by simp [sub_pos.mpr ha]))
  have hden_d : ∀ t : ℝ, 1 - χ.localHeckeCharVal v *
      ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^
        (-((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))) ≠ 0 := fun t h0 ↦ by
    have hnorm : ‖χ.localHeckeCharVal v * ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^
        (-((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)))‖ = 1 := by
      rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, hc, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0] at hnorm
    have hre : (-((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ))).re = σ - d := by simp
    rw [hre] at hnorm
    exact (Real.one_lt_rpow hq (sub_pos.mpr hd)).ne' hnorm
  have hld_d : ∀ t : ℝ,
      logDeriv (localEulerFactor (Ideal.absNorm v.asIdeal : ℝ) (χ.localHeckeCharVal v))
        ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) =
      localEulerLogDeriv (Ideal.absNorm v.asIdeal : ℝ) (χ.localHeckeCharVal v)
        ((d : ℂ) + (t : ℂ) * Complex.I - (σ : ℂ)) := fun t ↦
    logDeriv_localEulerFactor hq0 _ (hden_d t)
  simp_rw [hld_a, hld_d]
  exact ⟨hshift.2.2.1, hshift.2.2.2⟩

/-- **Hecke-character Mellin–Dirac comb explicit formula** (valid for all $d < \sigma < a$):
relates the two-sided local Dirac comb sum of a unitary Hecke character $\chi$ at an unramified
finite prime $v$ to the vertical pole sum of $\mathcal{M}f$. -/
theorem hecke_mellin_localDiracComb_explicit_formula
    (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (hv : χ.conductorExponent v = 0)
    {d σ a : ℝ} (hd : d < σ) (ha : σ < a) {U : Set ℂ} (hU : IsOpen U)
    (hstrip : Set.Icc d a ×ℂ Set.univ ⊆ U) {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hconv_a : MellinConvergent f a) (hconv_d : MellinConvergent f d)
    (hΦ_diff : DifferentiableOn ℂ (mellin f) U)
    (hΦ_decay : ∃ M : ℝ, ∀ x ∈ Set.Icc d a, ∀ t : ℝ,
      ‖mellin f ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M / (1 + t ^ 2)) :
    let q : ℝ := (Ideal.absNorm v.asIdeal : ℝ)
    let θ : ℝ := -Complex.arg (χ.localHeckeCharVal v)
    Summable (fun m : ℤ ↦ (χ.localHeckeCharVal v) ^ m *
      (((q ^ m : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ m)) ∧
    Summable (fun k : ℤ ↦ mellin f (localEulerPole q θ σ k)) ∧
    (Real.log q : ℂ) * ∑' m : ℤ, (χ.localHeckeCharVal v) ^ m *
        (((q ^ m : ℝ) ^ σ : ℝ) : ℂ) * f (q ^ m) =
      ∑' k : ℤ, mellin f (localEulerPole q θ σ k) := by
  have hq : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hc : ‖χ.localHeckeCharVal v‖ = 1 := HeckeCharacter.norm_localHeckeCharVal_eq_one hχ hv
  have hc_eq : Complex.exp (-Complex.I * ((-Complex.arg (χ.localHeckeCharVal v) : ℝ) : ℂ)) =
      χ.localHeckeCharVal v := by
    have hnorm := Complex.norm_mul_exp_arg_mul_I (χ.localHeckeCharVal v)
    rw [hc, Complex.ofReal_one, one_mul] at hnorm
    simpa [mul_comm] using hnorm
  simpa only [hc_eq] using
    mellin_localDiracComb_explicit_formula hq (-Complex.arg (χ.localHeckeCharVal v))
      hd ha hU hstrip hf_cont hconv_a hconv_d hΦ_diff hΦ_decay

end HeckeCauchyBridge

/-! ### Part 4: Concrete Schwartz + Hecke Non-Vacuity Witness (`a = 5 > 2`) -/

section NonVacuityWitness

private lemma mellin_gaussian_eq {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num) : ℝ → ℂ) s ∧
    mellin (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num) : ℝ → ℂ) s =
      (1 / 2 : ℂ) * Complex.Gamma (s / 2) := by
  let g : ℝ → ℂ := (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num) : ℝ → ℂ)
  have hg_val (x : ℝ) : g x = (Real.exp (-(x ^ 2)) : ℂ) := by
    simp only [g, SchwartzMap.gaussian_apply, neg_mul, one_mul, Real.norm_eq_abs,
      ← Complex.ofReal_pow, sq_abs, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * x) (Ioi 0) x :=
    fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt
  have himg : (fun x : ℝ ↦ x ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; positivity
    · intro hy; exact ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt hy.le⟩
  have hinj : (Ioi (0 : ℝ)).InjOn (fun x : ℝ ↦ x ^ 2) := fun x hx y hy hxy ↦ by
    have hx' : 0 < x := mem_Ioi.mp hx
    have hy' : 0 < y := mem_Ioi.mp hy
    nlinarith
  have hs2 : 0 < (s / 2).re := by simp [hs]
  have hGamma_conv : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s / 2 - 1) * (Real.exp (-u) : ℂ))
      (Ioi (0 : ℝ)) volume := by
    refine (Complex.GammaIntegral_convergent hs2).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp [mul_comm]
  have hpt (x : ℝ) (hx : 0 < x) :
      |2 * x| • (((x ^ 2 : ℝ) : ℂ) ^ (s / 2 - 1) * (Real.exp (-(x ^ 2)) : ℂ)) =
        (2 : ℂ) * ((x : ℂ) ^ (s - 1) * g x) := by
    rw [abs_of_pos (by linarith), Complex.real_smul, hg_val x]
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hx2 : ((x ^ 2 : ℝ) : ℂ) ^ (s / 2 - 1) = (x : ℂ) ^ (s - 2) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hx 2).ne'),
        Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log (pow_pos hx 2).le,
        ← Complex.ofReal_log hx.le, Real.log_pow]
      congr 1
      push_cast
      ring
    have hmul : (x : ℂ) * (x : ℂ) ^ (s - 2) = (x : ℂ) ^ (s - 1) := by
      conv_lhs => arg 1; rw [← Complex.cpow_one (x : ℂ)]
      rw [← Complex.cpow_add _ _ hx0]
      congr 1
      ring
    rw [hx2, Complex.ofReal_mul, Complex.ofReal_ofNat]
    calc (2 : ℂ) * (x : ℂ) * ((x : ℂ) ^ (s - 2) * (Real.exp (-(x ^ 2)) : ℂ))
        = (2 : ℂ) * (((x : ℂ) * (x : ℂ) ^ (s - 2)) * (Real.exp (-(x ^ 2)) : ℂ)) := by ring
      _ = (2 : ℂ) * ((x : ℂ) ^ (s - 1) * (Real.exp (-(x ^ 2)) : ℂ)) := by rw [hmul]
  have hpull : IntegrableOn (fun x : ℝ ↦ (2 : ℂ) * ((x : ℂ) ^ (s - 1) * g x))
      (Ioi (0 : ℝ)) volume := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj
      (g := fun u : ℝ ↦ (u : ℂ) ^ (s / 2 - 1) * (Real.exp (-u) : ℂ))).mp
      (himg.symm ▸ hGamma_conv)
    exact h1.congr_fun (fun x hx ↦ hpt x (mem_Ioi.mp hx)) measurableSet_Ioi
  have hconv : MellinConvergent g s := by
    rw [MellinConvergent]
    refine IntegrableOn.congr_fun (hpull.const_mul (2 : ℂ)⁻¹) (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, ← mul_assoc]
    norm_num
  have hval : mellin g s = (1 / 2 : ℂ) * Complex.Gamma (s / 2) := by
    have hG : Complex.Gamma (s / 2) =
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s / 2 - 1) * (Real.exp (-u) : ℂ) := by
      rw [Complex.Gamma_eq_integral hs2, Complex.GammaIntegral]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [mul_comm]
    rw [hG, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj]
    have h2 : ∫ x in Ioi (0 : ℝ),
        |2 * x| • (((x ^ 2 : ℝ) : ℂ) ^ (s / 2 - 1) * (Real.exp (-(x ^ 2)) : ℂ)) =
        (2 : ℂ) * mellin g s := by
      rw [mellin, ← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hpt x (mem_Ioi.mp hx)
    rw [h2]
    ring
  exact ⟨hconv, hval⟩

/-- **Concrete intended-domain non-vacuity witness (`ℚ`, `χ = 1`, prime above `2`, `σ = 0`,
`a = 5 > 2`, Schwartz Gaussian)**: verifies that
`mellin_logDeriv_localEulerFactor_eq_localDiracComb` holds nontrivially on a genuine Schwartz
function with `a > 2`, nonzero Dirac comb evaluation, and `mellin g s = (1/2) * Gamma (s/2)` for
`0 < s.re`. -/
theorem mellin_logDeriv_localEulerFactor_rat_gaussian_witness :
    let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (hv : (1 : HeckeCharacter ℚ).conductorExponent v = 0),
      Ideal.absNorm v.asIdeal = 2 ∧
      localDiracComb (1 : HeckeCharacter ℚ) HeckeCharacter.shift_one v hv 0 g ≠ 0 ∧
      (∀ s : ℂ, 0 < s.re → mellin (g : ℝ → ℂ) s = (1 / 2 : ℂ) * Complex.Gamma (s / 2)) ∧
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellin (g : ℝ → ℂ) ((5 : ℂ) + (t : ℂ) * Complex.I) *
          logDeriv (localEulerFactor (Ideal.absNorm v.asIdeal : ℝ)
            ((1 : HeckeCharacter ℚ).localHeckeCharVal v))
            ((5 : ℂ) + (t : ℂ) * Complex.I)) =
        -(Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) *
          localDiracComb (1 : HeckeCharacter ℚ) HeckeCharacter.shift_one v hv 0 g := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  obtain ⟨v, hv_norm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  have hv : (1 : HeckeCharacter ℚ).conductorExponent v = 0 := HeckeCharacter.conductorExponent_one v
  have hconv : MellinConvergent (g : ℝ → ℂ) ((5 : ℝ) : ℂ) :=
    (mellin_gaussian_eq (s := (5 : ℂ)) (by norm_num)).1
  have hvi : Complex.VerticalIntegrable (mellin (g : ℝ → ℂ)) 5 := by
    have hGamma_vi : Complex.VerticalIntegrable Complex.Gamma (5 / 2 : ℝ) :=
      Complex.verticalIntegrable_Gamma fun n hn ↦ by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
    have hscaled : Integrable (fun t : ℝ ↦
        (1 / 2 : ℂ) * Complex.Gamma (((5 / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)) := by
      have hcomp := hGamma_vi.comp_div (by norm_num : (2 : ℝ) ≠ 0)
      exact hcomp.const_mul (1 / 2 : ℂ)
    refine hscaled.congr (Eventually.of_forall fun t ↦ ?_)
    have hmeq := (mellin_gaussian_eq (s := ((5 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp)).2
    dsimp only [g]
    rw [hmeq]
    congr 2
    push_cast
    ring
  have hne : localDiracComb (1 : HeckeCharacter ℚ) HeckeCharacter.shift_one v hv 0 g ≠ 0 := by
    intro h0
    have hpos :
        0 < (localDiracComb (1 : HeckeCharacter ℚ) HeckeCharacter.shift_one v hv 0 g).re := by
      have h_eq : localDiracComb (1 : HeckeCharacter ℚ) HeckeCharacter.shift_one v hv 0 g =
          geometricDiracComb 2 (by norm_num) 1 (by norm_num) 0 g := by
        simp [localDiracComb_apply, geometricDiracComb_apply, hv_norm]
      rw [h_eq]
      exact geometricDiracComb_gaussian_re_pos (q := 2) (by norm_num) 0
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hmain := mellin_logDeriv_localEulerFactor_eq_localDiracComb
    (1 : HeckeCharacter ℚ) HeckeCharacter.shift_one v hv (σ := 0) (a := 5) (by norm_num)
    hconv hvi
  refine ⟨v, hv, hv_norm, hne, fun _ hs ↦ (mellin_gaussian_eq hs).2, ?_⟩
  simpa only [Complex.ofReal_zero, sub_zero, Complex.ofReal_ofNat] using hmain

end NonVacuityWitness

end HeckeAnalytic
