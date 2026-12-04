/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.LocallyAnalyticOrder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.NumberTheory.LocalField.Different.Basic
public import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient
public import TauCeti.NumberTheory.Padics.WeightSpace.Basic

import PaperLib.AlgebraicGeometry.Rigid.LocallyAnalyticHomogeneous
import PaperLib.NumberTheory.LocalField.BoundedDegree
import PaperLib.NumberTheory.LocalField.HondaQuadraticModule
import PaperLib.NumberTheory.Padics.BinomialPowerSeries
import PaperLib.NumberTheory.Padics.DegenerateExp
import PaperLib.NumberTheory.Padics.IwasawaLog
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Logarithm
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.NumberTheory.LocalField.Different.Herbrand
import TauCeti.NumberTheory.LocalField.Different.Hilbert
import TauCeti.NumberTheory.LocalField.Different.Tower
import TauCeti.NumberTheory.LocalField.Different.Trace
import TauCeti.NumberTheory.LocalField.Herbrand.Tower
import TauCeti.NumberTheory.LocalField.Herbrand.Unramified
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm
import TauCeti.NumberTheory.Padics.ExpLog
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
import TauCeti.NumberTheory.Padics.WeightSpace.AnalyticLevel
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Upper Ramification Filtration, Herbrand Piecewise-Linearity, Different Formula, and Weight Bridge

This module develops four interrelated bridges between local ramification theory and $p$-adic
weight spaces:

1. **Piecewise-affine derivative, strict monotonicity, and concavity of the Herbrand function**:
   `NumberTheory.HerbrandRayInterop.herbrandRealExt`,
   `NumberTheory.HerbrandRayInterop.herbrand_piecewiseLinear_derivative`,
   `NumberTheory.HerbrandRayInterop.herbrand_neg_unit_derivative`,
   `NumberTheory.HerbrandRayInterop.herbrand_affine_on_Icc`,
   `NumberTheory.HerbrandRayInterop.herbrand_slope_antitone_unit`,
   `NumberTheory.HerbrandRayInterop.herbrandRealExt_strictMonoOn`, and
   `NumberTheory.HerbrandRayInterop.herbrandRealExt_concave`, showing that $\varphi_{L/K}$ is
   strictly increasing and concave on $[-1, \infty)$, with derivative $1$ on $(-1, 0)$ and constant
   slope $\#G_{m+1} / \#G_0$ on each open unit interval $(m, m + 1)$ ($m \in \mathbb{N}$).
2. **Tower transitivity and quotient compatibility of upper ramification**:
   `NumberTheory.HerbrandRayInterop.herbrand_transitivity_quotientSubgroup`,
   `NumberTheory.HerbrandRayInterop.inverseHerbrand_transitivity`, and
   `NumberTheory.HerbrandRayInterop.psiNat_transitivity`, packaging Herbrand composition
   $\varphi_{L/K} \circ \varphi_{M/L} = \varphi_{M/K}$, normal restriction
   $\mathrm{res}_L(G^v) = (G/H)^v$, and fixed-field quotient identification
   $(G/H)^v \simeq \mathrm{Gal}(M^H/K)^v$ for $v \in [-1, \infty)$.
3. **Unramified triviality and Hilbert's different exponent formula**:
   `NumberTheory.HerbrandRayInterop.upperRamification_unramified_trivial`,
   `NumberTheory.HerbrandRayInterop.isUnramified_iff_upperRamificationGroup_zero_eq_bot`,
   `NumberTheory.HerbrandRayInterop.unramifiedQuadExt_upperRamification_witness`,
   `NumberTheory.HerbrandRayInterop.differentExponent_hilbertFormula`,
   `NumberTheory.HerbrandRayInterop.ramificationIndex_mul_succ_le_psiNat_add_differentExponent`,
   and `NumberTheory.HerbrandRayInterop.intTrace_maximalIdeal_psiNat_succ_mem`.
4. **Locally analytic weight bridge**:
   `NumberTheory.HerbrandRayInterop.botIntegerRingEquiv`,
   `NumberTheory.HerbrandRayInterop.weightZeroExt`,
   `NumberTheory.HerbrandRayInterop.weightBotFun`,
   `NumberTheory.HerbrandRayInterop.weightSpace_char_isLocallyAnalytic`, and
   `NumberTheory.HerbrandRayInterop.inclusion_weightBotFun_isLocallyAnalytic_zero`,
   identifying $\mathcal{O}_{\mathbb{Q}_p}$ (as the integer ring of the bottom intermediate field
   $\bot \le \overline{\mathbb{Q}}_p$) with $\mathbb{Z}_p$ and proving that every continuous
   weight $\kappa : \mathbb{Z}_p^\times \to \mathbb{C}_p^\times$, extended by zero outside
   $\mathbb{Z}_p^\times$, is locally $\mathbb{Q}_p$-analytic of finite order.

## Main declarations

* `NumberTheory.HerbrandRayInterop.herbrandRealExt`
* `NumberTheory.HerbrandRayInterop.herbrand_piecewiseLinear_derivative`
* `NumberTheory.HerbrandRayInterop.herbrand_transitivity_quotientSubgroup`
* `NumberTheory.HerbrandRayInterop.upperRamification_unramified_trivial`
* `NumberTheory.HerbrandRayInterop.differentExponent_hilbertFormula`
* `NumberTheory.HerbrandRayInterop.botIntegerRingEquiv`
* `NumberTheory.HerbrandRayInterop.weightBotFun`
* `NumberTheory.HerbrandRayInterop.weightSpace_char_isLocallyAnalytic`

## References

* J.-P. Serre, *Corps Locaux*, Hermann, Paris, 1968, Chapters III--V.
* Y. Amice, *Interpolation $p$-adique*, Bull. Soc. Math. France **92** (1964), 117--180.
* P. Colmez, *Fonctions d'une variable $p$-adique*, Astérisque **330** (2010), §I.3--I.4.
-/

public section

namespace NumberTheory.HerbrandRayInterop

open Filter Topology ValuativeRel IsLocalRing TauCeti TauCeti.LocalFieldsRamification
open scoped Topology

/-! ### 1. Piecewise-Linear Derivative and Concavity of the Herbrand Function -/

section HerbrandPiecewiseLinear

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L] [IsGalois K L]

/-- Real-valued extension of `herbrand K L` to all `x : ℝ`, clamped at `-1` for `x < -1`. -/
@[expose]
noncomputable def herbrandRealExt (x : ℝ) : ℝ :=
  (herbrand K L ⟨max (-1) x, le_max_left (-1) x⟩ : ℝ)

/-- Definitional formula for `herbrandRealExt`. -/
theorem herbrandRealExt_def (x : ℝ) :
    herbrandRealExt K L x = (herbrand K L ⟨max (-1) x, le_max_left (-1) x⟩ : ℝ) :=
  rfl

/-- On `u : RamificationIndexDomain`, `herbrandRealExt` agrees with `(herbrand K L u : ℝ)`. -/
@[simp, grind =]
theorem herbrandRealExt_coe (u : RamificationIndexDomain) :
    herbrandRealExt K L (u : ℝ) = (herbrand K L u : ℝ) := by
  rw [herbrandRealExt_def, show (⟨max (-1) (u : ℝ), le_max_left (-1) (u : ℝ)⟩ :
    RamificationIndexDomain) = u from Subtype.ext (max_eq_right u.2)]

/-- On `[-1, 0]`, `herbrandRealExt K L` equals the identity `x`. -/
theorem herbrandRealExt_of_le_zero {x : ℝ} (hx1 : (-1 : ℝ) ≤ x) (hx0 : x ≤ 0) :
    herbrandRealExt K L x = x := by
  rw [herbrandRealExt_def, show (⟨max (-1) x, le_max_left (-1) x⟩ : RamificationIndexDomain) =
    ⟨x, hx1⟩ from Subtype.ext (max_eq_right hx1), herbrand_of_coe_le_zero K L hx0]

/-- On every open unit interval `(m, m + 1)` for `m : ℕ`, the Herbrand function has constant
derivative `#G_{m + 1} / #G_0`. -/
theorem herbrand_piecewiseLinear_derivative (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1)) :
    HasDerivAt (herbrandRealExt K L)
      ((Nat.card (lowerRamificationGroup K L (m + 1 : ℕ)) : ℝ) /
        Nat.card (lowerRamificationGroup K L 0)) x := by
  let c : ℝ :=
    (∑ i ∈ Finset.Icc 1 m, (Nat.card (lowerRamificationGroup K L i) : ℝ)) /
      Nat.card (lowerRamificationGroup K L 0)
  let s : ℝ :=
    (Nat.card (lowerRamificationGroup K L (m + 1 : ℕ)) : ℝ) /
      Nat.card (lowerRamificationGroup K L 0)
  have hderiv : HasDerivAt (fun t : ℝ ↦ c + (t - (m : ℝ)) * s) s x := by
    have ht : HasDerivAt (fun t : ℝ ↦ t - (m : ℝ)) 1 x := (hasDerivAt_id x).sub_const (m : ℝ)
    simpa only [one_mul] using (ht.mul_const s).const_add c
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  have ht_nonneg : (0 : ℝ) ≤ t := (Nat.cast_nonneg m).trans ht.1.le
  have ht_ge : (-1 : ℝ) ≤ t := le_trans (by norm_num) ht_nonneg
  let u : RamificationIndexDomain := ⟨t, ht_ge⟩
  have hcoe := coe_herbrand_of_mem_Icc K L m (u := u) ht.1.le ht.2.le
  rw [herbrandRealExt_def, show (⟨max (-1) t, le_max_left (-1) t⟩ : RamificationIndexDomain) = u
    from Subtype.ext (max_eq_right ht_ge), hcoe, add_div, mul_div_assoc]

/-- On the open interval `(-1, 0)`, the Herbrand function has constant derivative `1`. -/
theorem herbrand_neg_unit_derivative {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 0) :
    HasDerivAt (herbrandRealExt K L) 1 x := by
  refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  exact herbrandRealExt_of_le_zero K L ht.1.le ht.2.le

/-- On `[m, m + 1]` (`m : ℕ`), the increment of `herbrand K L` between `a ≤ b` is affine with
slope `#G_{m + 1} / #G_0`. -/
theorem herbrand_affine_on_Icc (m : ℕ) {a b : RamificationIndexDomain}
    (ha : (m : ℝ) ≤ a) (hab : a ≤ b) (hb : (b : ℝ) ≤ (m : ℝ) + 1) :
    (herbrand K L b : ℝ) - herbrand K L a =
      ((b : ℝ) - a) * ((Nat.card (lowerRamificationGroup K L (m + 1 : ℕ)) : ℝ) /
        Nat.card (lowerRamificationGroup K L 0)) := by
  have ha' := coe_herbrand_of_mem_Icc K L m ha ((Subtype.coe_le_coe.2 hab).trans hb)
  have hb' := coe_herbrand_of_mem_Icc K L m (ha.trans (Subtype.coe_le_coe.2 hab)) hb
  rw [hb', ha']
  ring

omit [IsGalois K L] in
/-- Unit-interval slopes of the Herbrand function are antitone: the slope on `[m + 1, m + 2]` is
at most the slope on `[m, m + 1]`. -/
theorem herbrand_slope_antitone_unit (m : ℕ) :
    (Nat.card (lowerRamificationGroup K L (m + 2 : ℕ)) : ℝ) /
        Nat.card (lowerRamificationGroup K L 0) ≤
      (Nat.card (lowerRamificationGroup K L (m + 1 : ℕ)) : ℝ) /
        Nat.card (lowerRamificationGroup K L 0) := by
  have hle : lowerRamificationGroup K L (m + 2 : ℕ) ≤
      lowerRamificationGroup K L (m + 1 : ℕ) :=
    lowerRamificationGroup_antitone K L (by omega)
  have hcard : Nat.card (lowerRamificationGroup K L (m + 2 : ℕ)) ≤
      Nat.card (lowerRamificationGroup K L (m + 1 : ℕ)) :=
    Subgroup.card_le_of_le hle
  gcongr

/-- The extended Herbrand function `herbrandRealExt K L` is strictly increasing on `[-1, ∞)`. -/
theorem herbrandRealExt_strictMonoOn :
    StrictMonoOn (herbrandRealExt K L) (Set.Ici (-1 : ℝ)) := by
  intro x hx y hy hxy
  let u : RamificationIndexDomain := ⟨x, hx⟩
  let v : RamificationIndexDomain := ⟨y, hy⟩
  have hlt : u < v := Subtype.mk_lt_mk.mpr hxy
  change herbrandRealExt K L (u : ℝ) < herbrandRealExt K L (v : ℝ)
  rw [herbrandRealExt_coe, herbrandRealExt_coe]
  exact Subtype.coe_lt_coe.mpr (herbrand_strictMono K L hlt)

private lemma herbrandRealExt_concave_of_lt {x y a b : ℝ}
    (hx : (-1 : ℝ) ≤ x) (hy : (-1 : ℝ) ≤ y) (hxy : x < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * herbrandRealExt K L x + b * herbrandRealExt K L y ≤
      herbrandRealExt K L (a * x + b * y) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  set z : ℝ := a * x + b * y
  have hxz : x < z := by nlinarith
  have hzy : z < y := by nlinarith
  have hz : (-1 : ℝ) ≤ z := hx.trans hxz.le
  let u : RamificationIndexDomain := ⟨x, hx⟩
  let v : RamificationIndexDomain := ⟨z, hz⟩
  let w : RamificationIndexDomain := ⟨y, hy⟩
  have hslope := herbrand_slope_anti_adjacent K L (u := u) (v := v) (w := w)
    (Subtype.mk_lt_mk.mpr hxz) (Subtype.mk_lt_mk.mpr hzy)
  have hzx_eq : (v : ℝ) - u = b * (y - x) := by dsimp [u, v, z]; nlinarith
  have hyz_eq : (w : ℝ) - v = a * (y - x) := by dsimp [v, w, z]; nlinarith
  have hzx_pos : 0 < (v : ℝ) - u := sub_pos.mpr hxz
  have hyz_pos : 0 < (w : ℝ) - v := sub_pos.mpr hzy
  have hcross :
      ((herbrand K L w : ℝ) - herbrand K L v) * ((v : ℝ) - u) ≤
        ((herbrand K L v : ℝ) - herbrand K L u) * ((w : ℝ) - v) :=
    (div_le_div_iff₀ hyz_pos hzx_pos).mp hslope
  rw [hzx_eq, hyz_eq] at hcross
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy
  have hcancel :
      ((herbrand K L w : ℝ) - herbrand K L v) * b ≤
        ((herbrand K L v : ℝ) - herbrand K L u) * a :=
    le_of_mul_le_mul_right (by linarith) hyx_pos
  have hphi_u : herbrandRealExt K L x = (herbrand K L u : ℝ) := herbrandRealExt_coe K L u
  have hphi_v : herbrandRealExt K L z = (herbrand K L v : ℝ) := herbrandRealExt_coe K L v
  have hphi_w : herbrandRealExt K L y = (herbrand K L w : ℝ) := herbrandRealExt_coe K L w
  rw [hphi_u, hphi_w, hphi_v]
  have hsum : a * (herbrand K L u : ℝ) + b * (herbrand K L w : ℝ) ≤
      (a + b) * (herbrand K L v : ℝ) := by linarith
  rwa [hab, one_mul] at hsum

/-- Concavity of the Herbrand function on `[-1, ∞)`: for any `x, y ≥ -1` and convex weights
`a, b ≥ 0` with `a + b = 1`, `a · φ(x) + b · φ(y) ≤ φ(a · x + b · y)`. -/
theorem herbrandRealExt_concave {x y a b : ℝ}
    (hx : (-1 : ℝ) ≤ x) (hy : (-1 : ℝ) ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * herbrandRealExt K L x + b * herbrandRealExt K L y ≤
      herbrandRealExt K L (a * x + b * y) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact herbrandRealExt_concave_of_lt K L hx hy hlt ha hb hab
  · have hcomb : a * x + b * x = x := by
      calc a * x + b * x = (a + b) * x := by ring
        _ = x := by rw [hab, one_mul]
    rw [hcomb]
    have hval : a * herbrandRealExt K L x + b * herbrandRealExt K L x =
        (a + b) * herbrandRealExt K L x := by ring
    rw [hval, hab, one_mul]
  · have h := herbrandRealExt_concave_of_lt K L hy hx hgt hb ha (by linarith)
    simpa only [add_comm] using h

end HerbrandPiecewiseLinear

/-! ### 2. Tower Transitivity and Quotient Compatibility of Upper Ramification -/

section HerbrandTowerQuotient

/-- **Herbrand transitivity and quotient-subgroup compatibility**: in a Galois tower `M / L / K`
of nonarchimedean local fields, the Herbrand functions compose (`φ_{L/K} ∘ φ_{M/L} = φ_{M/K}`),
restriction to `L` maps `Gal(M/K)^v` onto `Gal(L/K)^v`, and for any normal subgroup
`H ≤ Gal(M/K)`, the quotient filtration `(Gal(M/K) ⧸ H)^v` maps isomorphically onto
`Gal(M^H / K)^v`. -/
theorem herbrand_transitivity_quotientSubgroup
    (K L M : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
    [Algebra L M] [ValuativeExtension L M] [Module.Finite L M]
    [Algebra K M] [ValuativeExtension K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M]
    (H : Subgroup (M ≃ₐ[K] M)) [H.Normal]
    [ValuativeRel (IntermediateField.fixedField H)]
    [TopologicalSpace (IntermediateField.fixedField H)]
    [IsNonarchimedeanLocalField (IntermediateField.fixedField H)]
    [ValuativeExtension K (IntermediateField.fixedField H)]
    (v : RamificationIndexDomain) :
    let _ : Module.Finite K M := Module.Finite.trans L M
    let _ : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
    herbrand K L (herbrand L M v) = herbrand K M v ∧
      (upperRamificationGroup K M v).map (AlgEquiv.restrictNormalHom L) =
        upperRamificationGroup K L v ∧
      (Subgroup.upperRamificationGroupQuotient H v).map
          (IsGalois.normalAutEquivQuotient H) =
        upperRamificationGroup K (IntermediateField.fixedField H) v := by
  have : Module.Finite K M := Module.Finite.trans L M
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  refine ⟨?_, ?_, ?_⟩
  · simpa only [herbrandOrderIso_apply, OrderIso.trans_apply] using
      (congrArg (fun f : RamificationIndexDomain ≃o RamificationIndexDomain ↦ f v)
        (herbrand_tower K L M)).symm
  · exact map_restrictNormalHom_upperRamificationGroup K L M v
  · exact Subgroup.upperRamificationGroup_fixedField H v

/-- Transitivity of the inverse Herbrand function in a tower `M / L / K`:
`ψ_{M/L}(ψ_{L/K}(v)) = ψ_{M/K}(v)`. -/
theorem inverseHerbrand_transitivity
    (K L M : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
    [Algebra L M] [ValuativeExtension L M] [Module.Finite L M]
    [Algebra K M] [ValuativeExtension K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (v : RamificationIndexDomain) :
    let _ : Module.Finite K M := Module.Finite.trans L M
    let _ : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
    inverseHerbrand L M (inverseHerbrand K L v) = inverseHerbrand K M v := by
  have : Module.Finite K M := Module.Finite.trans L M
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  simpa only [herbrandOrderIso_symm_apply, OrderIso.trans_apply] using
    (congrArg (fun f : RamificationIndexDomain ≃o RamificationIndexDomain ↦ f v)
      (inverseHerbrand_tower K L M)).symm

/-- Transitivity of the integral inverse Herbrand function `psiNat` in a tower `M / L / K`:
`ψℕ_{M/L}(ψℕ_{L/K}(n)) = ψℕ_{M/K}(n)`. -/
theorem psiNat_transitivity
    (K L M : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
    [Algebra L M] [ValuativeExtension L M] [Module.Finite L M]
    [Algebra K M] [ValuativeExtension K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (n : ℕ) :
    let _ : Module.Finite K M := Module.Finite.trans L M
    let _ : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
    psiNat L M (psiNat K L n) = psiNat K M n := by
  have : Module.Finite K M := Module.Finite.trans L M
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  exact (congrFun (psiNat_tower K L M) n).symm

end HerbrandTowerQuotient

/-! ### 3. Unramified Triviality and Hilbert's Different Exponent Formula -/

section UnramifiedAndHilbert

/-- For an unramified finite Galois extension `L / K` of nonarchimedean local fields, every upper
ramification group `G^v` with `0 ≤ v` is trivial, the Herbrand function is the identity on
`[-1, ∞)`, and `differentExponent K L = 0`. -/
theorem upperRamification_unramified_trivial
    (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [IsGalois K L] [IsUnramified K L] :
    (∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) → upperRamificationGroup K L v = ⊥) ∧
      (∀ u : RamificationIndexDomain, herbrand K L u = u) ∧
      differentExponent K L = 0 :=
  ⟨fun _ hv ↦ upperRamificationGroup_eq_bot_of_isUnramified K L hv,
    herbrand_of_isUnramified K L,
    (differentExponent_eq_zero_iff K L).mpr inferInstance⟩

/-- A finite Galois extension `L / K` of nonarchimedean local fields is unramified if and only
if its `0`-th upper ramification group `G^0` is trivial. -/
theorem isUnramified_iff_upperRamificationGroup_zero_eq_bot
    (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [IsGalois K L] :
    IsUnramified K L ↔
      upperRamificationGroup K L
        ⟨((0 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain 0⟩ = ⊥ := by
  rw [upperRamificationGroup_natCast, psiNat_zero, Nat.cast_zero,
    isUnramified_iff_ramificationIndex_eq_one, ← natCard_lowerRamificationGroup_zero K L,
    Subgroup.card_eq_one]

/-- Non-degenerate unramified witness: for any prime `p`, there exists an unramified quadratic
Galois extension `F / ℚ_[p]` with `[F : ℚ_[p]] = 2`, `differentExponent ℚ_[p] F = 0`, trivial
upper ramification groups `G^v = ⊥` for all `v ≥ 0`, and a nontrivial Frobenius element
`σ ∈ Gal(F / ℚ_[p])` with `σ ≠ 1` and `σ ∉ G^0`. -/
theorem unramifiedQuadExt_upperRamification_witness (p : ℕ) [Fact p.Prime] :
    ∃ (F : Type) (_ : Field F) (_ : ValuativeRel F) (_ : TopologicalSpace F)
      (_ : IsNonarchimedeanLocalField F) (_ : Algebra ℚ_[p] F)
      (_ : ValuativeExtension ℚ_[p] F) (_ : Module.Finite ℚ_[p] F)
      (_ : IsGalois ℚ_[p] F),
      IsUnramified ℚ_[p] F ∧
      Module.finrank ℚ_[p] F = 2 ∧
      differentExponent ℚ_[p] F = 0 ∧
      (∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) →
        upperRamificationGroup ℚ_[p] F v = ⊥) ∧
      ∃ σ : F ≃ₐ[ℚ_[p]] F, σ ≠ 1 ∧
        σ ∉ upperRamificationGroup ℚ_[p] F
          ⟨((0 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain 0⟩ := by
  let F := LubinTate.unramifiedQuadExt p
  obtain ⟨hbot, _, hdiff⟩ := upperRamification_unramified_trivial ℚ_[p] F
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, LubinTate.finrank_unramifiedQuadExt p, hdiff, hbot,
    LubinTate.unramifiedQuadExtFrob p, LubinTate.unramifiedQuadExtFrob_ne_one p, fun hmem ↦ ?_⟩
  have h0le : (0 : ℝ) ≤ ((⟨((0 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain 0⟩ :
      RamificationIndexDomain) : ℝ) := by simp
  rw [hbot ⟨((0 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain 0⟩ h0le,
    Subgroup.mem_bot] at hmem
  exact LubinTate.unramifiedQuadExtFrob_ne_one p hmem

/-- **Hilbert's different exponent formula** (with upper-filtration cutoff): for a finite Galois
extension `L / K` of nonarchimedean local fields, `differentExponent K L = ∑ᶠ i : ℕ, (#G_i - 1)`,
and whenever `G^n = ⊥` (`n : ℕ`), `differentExponent K L = ∑ i ∈ range (ψℕ_{L/K}(n)), (#G_i - 1)`.
-/
theorem differentExponent_hilbertFormula
    (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [IsGalois K L] :
    differentExponent K L =
        ∑ᶠ i : ℕ, (Nat.card (lowerRamificationGroup K L i) - 1) ∧
      ∀ n : ℕ,
        upperRamificationGroup K L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ = ⊥ →
        differentExponent K L =
          ∑ i ∈ Finset.range (psiNat K L n),
            (Nat.card (lowerRamificationGroup K L i) - 1) := by
  refine ⟨differentExponent_eq_finsum_lowerRamificationGroup K L, fun n hn ↦ ?_⟩
  rw [upperRamificationGroup_natCast] at hn
  exact differentExponent_eq_sum_range_lowerRamificationGroup K L hn

/-- Hilbert's different formula with an explicit lower-filtration cutoff `N : ℕ`. -/
theorem differentExponent_eq_sum_range_of_lowerRamificationGroup_eq_bot
    (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [IsGalois K L] {N : ℕ}
    (hN : lowerRamificationGroup K L N = ⊥) :
    differentExponent K L =
      ∑ i ∈ Finset.range N, (Nat.card (lowerRamificationGroup K L i) - 1) :=
  differentExponent_eq_sum_range_lowerRamificationGroup K L hN

/-- Herbrand-different inequality: `e(L/K) (n + 1) ≤ ψℕ_{L/K}(n) + 1 + d(L/K)` for all
`n : ℕ`. -/
theorem ramificationIndex_mul_succ_le_psiNat_add_differentExponent
    (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [IsGalois K L] (n : ℕ) :
    ramificationIndex K L * (n + 1) ≤ psiNat K L n + 1 + differentExponent K L := by
  set m := psiNat K L n
  set g : ℕ → ℕ := fun i ↦ Nat.card (lowerRamificationGroup K L i)
  have hg : ∀ i, 1 ≤ g i := fun _ ↦ Nat.card_pos
  have hsum : ∑ i ∈ Finset.range (m + 1), g i = ramificationIndex K L * (n + 1) := by
    have h : ∑ i ∈ Finset.range m, g (i + 1) = n * g 0 := by
      have h₀ := (psiNat_eq_iff K L).1 (rfl : psiNat K L n = m)
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel] at h₀
      simp only [g, Nat.cast_zero, ← h₀]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm i 1]
    rw [Finset.sum_range_succ', h, ← natCard_lowerRamificationGroup_zero K L]
    simp only [g, Nat.cast_zero]
    ring
  have htrunc : ∑ i ∈ Finset.range (m + 1), (g i - 1) ≤ differentExponent K L :=
    sum_range_card_lowerRamificationGroup_sub_one_le_differentExponent K L (m + 1)
  have hsub : ∑ i ∈ Finset.range (m + 1), (g i - 1) + (m + 1) =
      ∑ i ∈ Finset.range (m + 1), g i := by
    calc ∑ i ∈ Finset.range (m + 1), (g i - 1) + (m + 1)
        = ∑ i ∈ Finset.range (m + 1), (g i - 1 + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      _ = ∑ i ∈ Finset.range (m + 1), g i :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hg i)
  omega

/-- The integral trace carries `𝓂[L] ^ (ψℕ_{L/K}(n) + 1)` into `𝓂[K] ^ (n + 1)` for every
`n : ℕ`. -/
theorem intTrace_maximalIdeal_psiNat_succ_mem
    (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [IsGalois K L] {n : ℕ} {x : 𝒪[L]}
    (hx : x ∈ 𝓂[L] ^ (psiNat K L n + 1)) :
    Algebra.intTrace 𝒪[K] 𝒪[L] x ∈ 𝓂[K] ^ (n + 1) :=
  intTrace_mem_maximalIdeal_pow_succ_of_mem_psiNat hx

/-- Additivity of `differentExponent` in a finite tower `M / L / K`:
`d(M/K) = e(M/L) · d(L/K) + d(M/L)`. -/
theorem differentExponent_tower_add
    (K L M : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra K L] [ValuativeExtension K L]
    [Algebra L M] [ValuativeExtension L M]
    [Algebra K M] [ValuativeExtension K M] [IsScalarTower K L M]
    [Algebra.IsSeparable K M] :
    differentExponent K M =
      ramificationIndex L M * differentExponent K L + differentExponent L M := by
  rw [differentExponent_tower K L M, Nat.add_comm]

/-- Integral trace bound for powers of the maximal ideal: if `e(L/K) · r ≤ m + d(L/K)`, then
`Algebra.intTrace 𝒪[K] 𝒪[L]` maps `𝓂[L] ^ m` into `𝓂[K] ^ r`. -/
theorem intTrace_maximalIdeal_pow_mem
    (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [Algebra.IsSeparable K L] {m r : ℕ} {x : 𝒪[L]}
    (hx : x ∈ 𝓂[L] ^ m) (h : ramificationIndex K L * r ≤ m + differentExponent K L) :
    Algebra.intTrace 𝒪[K] 𝒪[L] x ∈ 𝓂[K] ^ r :=
  intTrace_mem_maximalIdeal_pow_of_mem hx h

end UnramifiedAndHilbert

/-! ### 4. Continuous Weight Space Characters and Local Analyticity -/

section WeightSpaceLocallyAnalytic

/-- Canonical `ValuativeRel` on the bottom intermediate field
`⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)`. -/
@[reducible]
noncomputable local instance instValuativeRelBotPadicAlgCl
    (p : ℕ) [Fact p.Prime] :
    ValuativeRel (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) :=
  TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (PadicAlgCl p) ⊥

private lemma bot_mem_integerRing_iff (p : ℕ) [Fact p.Prime]
    (x : (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) :
    x ∈ 𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))] ↔
      IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p) x ∈ 𝒪[ℚ_[p]] := by
  let K₀ : IntermediateField ℚ_[p] (PadicAlgCl p) := ⊥
  have hmem := TauCeti.coe_mem_integerRing_iff_norm_le_one K₀ x
  dsimp only at hmem
  rw [hmem]
  have hx : (x : PadicAlgCl p) =
      algebraMap ℚ_[p] (PadicAlgCl p) (IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p) x) := by
    have hsymm := congrArg (fun z : K₀ ↦ (z : PadicAlgCl p))
      ((IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p)).symm_apply_apply x)
    rw [IntermediateField.botEquiv_symm, IntermediateField.coe_algebraMap_apply] at hsymm
    exact hsymm.symm
  rw [hx, norm_algebraMap', Padic.integerRing_eq_subring, PadicInt.mem_subring_iff]

/-- Canonical ring isomorphism identifying the ring of integers `𝒪[⊥]` of the bottom
intermediate field `⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)` with `ℤ_[p]`. -/
noncomputable def botIntegerRingEquiv (p : ℕ) [Fact p.Prime] :
    𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))] ≃+* ℤ_[p] :=
  let K₀ : IntermediateField ℚ_[p] (PadicAlgCl p) := ⊥
  let equiv₀ : K₀ ≃ₐ[ℚ_[p]] ℚ_[p] := IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p)
  let e₀ : 𝒪[K₀] ≃+* 𝒪[ℚ_[p]] :=
    { toFun := fun x ↦ ⟨equiv₀ x, (bot_mem_integerRing_iff p x).mp x.2⟩
      invFun := fun y ↦ ⟨equiv₀.symm y, (bot_mem_integerRing_iff p _).mpr (by
        rw [equiv₀.apply_symm_apply]
        exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (equiv₀.symm_apply_apply x)
      right_inv := fun y ↦ Subtype.ext (equiv₀.apply_symm_apply y)
      map_mul' := fun x y ↦ Subtype.ext (equiv₀.map_mul x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (equiv₀.map_add x.1 y.1) }
  e₀.trans (Padic.integerRingEquiv p)

/-- Definitional characterization of `botIntegerRingEquiv`. -/
theorem botIntegerRingEquiv_def (p : ℕ) [Fact p.Prime]
    (x : 𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))]) :
    (botIntegerRingEquiv p x : ℚ_[p]) = IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p) x.1 := by
  simp [botIntegerRingEquiv, Padic.coe_integerRingEquiv_apply]

/-- Applying `intermediateFieldToPadicComplex p ⊥` to `x : 𝒪[⊥]` coincides with
`algebraMap ℚ_[p] ℂ_[p] (botIntegerRingEquiv p x : ℚ_[p])`. -/
theorem coe_botIntegerRingEquiv_apply (p : ℕ) [Fact p.Prime]
    (x : 𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))]) :
    LocalField.intermediateFieldToPadicComplex p ⊥
        (x : (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))) =
      algebraMap ℚ_[p] ℂ_[p] (botIntegerRingEquiv p x : ℚ_[p]) := by
  let K₀ : IntermediateField ℚ_[p] (PadicAlgCl p) := ⊥
  have hx : (x.1 : PadicAlgCl p) =
      algebraMap ℚ_[p] (PadicAlgCl p) (botIntegerRingEquiv p x : ℚ_[p]) := by
    have hsymm := congrArg (fun z : K₀ ↦ (z : PadicAlgCl p))
      ((IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p)).symm_apply_apply x.1)
    rw [IntermediateField.botEquiv_symm, IntermediateField.coe_algebraMap_apply,
      ← botIntegerRingEquiv_def p x] at hsymm
    exact hsymm.symm
  rw [LocalField.intermediateFieldToPadicComplex_apply, hx]
  rfl

/-- Extension of a continuous weight `κ : WeightSpace p ℂ_[p]` (`ℤ_[p]ˣ →ₜ* ℂ_[p]ˣ`) to `ℤ_[p]` by
setting `weightZeroExt κ z = 0` for non-units `z : ℤ_[p]`. -/
@[expose]
noncomputable def weightZeroExt {p : ℕ} [Fact p.Prime] (κ : WeightSpace p ℂ_[p]) (z : ℤ_[p]) :
    ℂ_[p] :=
  @dite ℂ_[p] (IsUnit z) (Classical.propDecidable _) (fun h ↦ (κ h.unit : ℂ_[p]))
    (fun _ ↦ 0)

/-- Definitional formula for `weightZeroExt`. -/
theorem weightZeroExt_def {p : ℕ} [Fact p.Prime] (κ : WeightSpace p ℂ_[p]) (z : ℤ_[p]) :
    weightZeroExt κ z =
      @dite ℂ_[p] (IsUnit z) (Classical.propDecidable _) (fun h ↦ (κ h.unit : ℂ_[p]))
        (fun _ ↦ 0) :=
  rfl

/-- On any unit `u : ℤ_[p]ˣ`, `weightZeroExt κ (u : ℤ_[p])` equals `(κ u : ℂ_[p])`. -/
@[simp, grind =]
theorem weightZeroExt_coe_units {p : ℕ} [Fact p.Prime] (κ : WeightSpace p ℂ_[p]) (u : ℤ_[p]ˣ) :
    weightZeroExt κ (u : ℤ_[p]) = (κ u : ℂ_[p]) := by
  rw [weightZeroExt_def]
  split_ifs with h
  · have hu : h.unit = u := Units.ext rfl
    rw [hu]
  · exact False.elim (h u.isUnit)

/-- On a non-unit `z : ℤ_[p]`, `weightZeroExt κ z = 0`. -/
@[simp, grind =]
theorem weightZeroExt_of_not_isUnit {p : ℕ} [Fact p.Prime] (κ : WeightSpace p ℂ_[p]) {z : ℤ_[p]}
    (hz : ¬ IsUnit z) : weightZeroExt κ z = 0 := by
  rw [weightZeroExt_def]
  exact (@dite_eq_right_iff ℂ_[p] (IsUnit z) (Classical.propDecidable _) _ _).mpr
    fun h ↦ False.elim (hz h)

/-- Canonical pullback of `weightZeroExt κ` to `𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))]`
via `botIntegerRingEquiv p`. -/
@[expose]
noncomputable def weightBotFun {p : ℕ} [Fact p.Prime] (κ : WeightSpace p ℂ_[p]) :
    𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))] → ℂ_[p] :=
  fun x ↦ weightZeroExt κ (botIntegerRingEquiv p x)

/-- Definitional formula for `weightBotFun`. -/
theorem weightBotFun_def {p : ℕ} [Fact p.Prime] (κ : WeightSpace p ℂ_[p])
    (x : 𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))]) :
    weightBotFun κ x = weightZeroExt κ (botIntegerRingEquiv p x) :=
  rfl

private lemma one_lt_sub_one_mul_depth_add (p : ℕ) [hp : Fact p.Prime] (j : ℕ) :
    1 < (p - 1) * (padicUnitsDepth p + j) := by
  have hp2 := hp.out.two_le
  by_cases h : p = 2
  · subst h
    rw [padicUnitsDepth_two]
    omega
  · rw [padicUnitsDepth_of_ne_two h]
    have h1 : 2 ≤ p - 1 := by omega
    have h2 : 1 ≤ 1 + j := Nat.le_add_right 1 j
    exact lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul h1 h2)

private lemma succ_le_prime_pow (p : ℕ) [hp : Fact p.Prime] (k : ℕ) : k + 1 ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp2 := hp.out.two_le
    rw [pow_succ']
    calc k + 1 + 1 ≤ 2 * (k + 1) := by omega
      _ ≤ p * p ^ k := Nat.mul_le_mul hp2 ih

private lemma amiceRadius_zero_eq_expRadius (p : ℕ) :
    amiceRadius p 0 = Padic.expRadius p := by
  rw [amiceRadius_def, Padic.expRadius_def, pow_zero, mul_one, neg_div]

private lemma norm_inv_natCast_succ_le_real (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ‖(((k + 1 : ℕ) : ℂ_[p])⁻¹)‖ ≤ ((k + 1 : ℕ) : ℝ) := by
  have hk0 : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [norm_inv, TauCeti.norm_natCast_eq_norm_padic (p := p),
    Padic.norm_eq_zpow_neg_valuation hk0, Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.succ_pos k) (pow_multiplicity_dvd p (k + 1))

private lemma tendsto_succ_mul_inv_prime_pow (p : ℕ) [hp : Fact p.Prime] :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (p : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpinv0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hpinv1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (p : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
    have hnorm : ‖(p : ℝ)⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hpinv0]
      exact hpinv1
    have ht := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).tendsto_atTop_zero
    exact ht.congr (fun k ↦ by rw [pow_one])
  have h0 : Tendsto (fun k : ℕ ↦ (p : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hpinv0 hpinv1
  have hsum := h1.add h0
  rw [add_zero] at hsum
  exact hsum.congr (fun k ↦ by push_cast; ring)

private lemma isRestricted_rescale_exp (p : ℕ) [Fact p.Prime] {L : ℂ_[p]}
    (hL : ‖L‖ < Padic.expRadius p) :
    (PowerSeries.rescale L (PowerSeries.exp ℂ_[p])).IsRestricted (1 : ℝ) := by
  rw [PowerSeries.isRestricted_iff']
  simp only [one_pow, mul_one]
  obtain ⟨A, _, hA⟩ := Padic.isBoundedPadic_exp (p := p) (K := ℂ_[p])
  set r : ℝ := ‖L‖ / Padic.expRadius p
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg L) (Padic.expRadius_pos).le
  have hr1 : r < 1 := (div_lt_one Padic.expRadius_pos).mpr hL
  have htend : Tendsto (fun n : ℕ ↦ A * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul A
  refine squeeze_zero_norm (fun n ↦ ?_) htend
  rw [PowerSeries.coeff_rescale, norm_mul, norm_pow,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg L) n) (norm_nonneg _))]
  have hAn := hA n
  have hpos : 0 < Padic.expRadius p ^ n := pow_pos Padic.expRadius_pos n
  calc ‖L‖ ^ n * ‖PowerSeries.coeff n (PowerSeries.exp ℂ_[p])‖
      = (‖PowerSeries.coeff n (PowerSeries.exp ℂ_[p])‖ * Padic.expRadius p ^ n) * r ^ n := by
        rw [div_pow]
        field_simp [hpos.ne']
    _ ≤ A * r ^ n := mul_le_mul_of_nonneg_right hAn (pow_nonneg hr0 n)

private lemma continuousOn_exp_closedBall (p : ℕ) [Fact p.Prime] {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < Padic.expRadius p) :
    ContinuousOn (Padic.exp : ℂ_[p] → ℂ_[p]) (Metric.closedBall (0 : ℂ_[p]) R) := by
  refine ContinuousOn.congr
    (f := fun z : ℂ_[p] ↦ ∑' k : ℕ, ((k.factorial : ℂ_[p])⁻¹) * z ^ k) ?_
    (fun _ _ ↦ rfl)
  set q : ℝ := R / Padic.expRadius p
  have hq0 : 0 ≤ q := div_nonneg hR0 (Padic.expRadius_pos).le
  have hq1 : q < 1 := (div_lt_one Padic.expRadius_pos).mpr hR
  have hnorm : ∀ k : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ_[p]) R,
      ‖((k.factorial : ℂ_[p])⁻¹) * z ^ k‖ ≤ q ^ k := by
    intro k z hz
    have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    rw [norm_mul, norm_pow]
    have hk := Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := ℂ_[p]) k
    have hpos : 0 < Padic.expRadius p ^ k := pow_pos Padic.expRadius_pos k
    calc ‖((k.factorial : ℂ_[p])⁻¹)‖ * ‖z‖ ^ k
        ≤ ‖((k.factorial : ℂ_[p])⁻¹)‖ * R ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR k) (norm_nonneg _)
      _ = (‖((k.factorial : ℂ_[p])⁻¹)‖ * Padic.expRadius p ^ k) * q ^ k := by
          rw [div_pow]
          field_simp [hpos.ne']
      _ ≤ 1 * q ^ k := mul_le_mul_of_nonneg_right hk (pow_nonneg hq0 k)
      _ = q ^ k := one_mul _
  exact continuousOn_tsum (fun k ↦ by fun_prop) (summable_geometric_of_lt_one hq0 hq1) hnorm

private lemma principalChar_prime_pow_mul_eq_exp (p : ℕ) [Fact p.Prime]
    (κ : WeightSpace p ℂ_[p]) {j : ℕ} (hj : ‖κ.coord‖ < amiceRadius p j) (t : ℤ_[p]) :
    κ.principalChar ((p : ℤ_[p]) ^ j * t) =
      Padic.exp (PadicComplex.logOneAdd ((κ (padicUnitsGenerator p ^ p ^ j) : ℂ_[p]) - 1) *
        algebraMap ℚ_[p] ℂ_[p] (t : ℚ_[p])) := by
  set ζ : ℂ_[p] := (κ (padicUnitsGenerator p ^ p ^ j) : ℂ_[p])
  have hζ_norm : ‖ζ - 1‖ < Padic.expRadius p := by
    rw [← amiceRadius_zero_eq_expRadius]
    exact (WeightSpace.norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff κ j).mpr hj
  set L : ℂ_[p] := PadicComplex.logOneAdd (ζ - 1)
  have hL_norm : ‖L‖ < Padic.expRadius p := by
    simpa [L, PadicComplex.norm_logOneAdd_eq hζ_norm] using hζ_norm
  let ψ₁ : AddChar ℤ_[p] ℂ_[p] :=
    { toFun := fun s ↦ κ.principalChar ((p : ℤ_[p]) ^ j * s)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by rw [mul_add, κ.principalChar.map_add_eq_mul] }
  have hψ₁_cont : Continuous ψ₁ :=
    κ.continuous_principalChar.comp (continuous_const.mul continuous_id)
  have hψ₁_one : ψ₁ 1 = ζ := by
    change κ.principalChar ((p : ℤ_[p]) ^ j * 1) = ζ
    rw [mul_one, show ((p : ℤ_[p]) ^ j) = ((p ^ j : ℕ) • (1 : ℤ_[p])) by simp,
      AddChar.map_nsmul_eq_pow, κ.principalChar_one]
    simp [ζ]
  have hmul_norm : ∀ s : ℤ_[p], ‖L * algebraMap ℚ_[p] ℂ_[p] (s : ℚ_[p])‖ < Padic.expRadius p := by
    intro s
    rw [norm_mul, norm_algebraMap', ← PadicInt.norm_def]
    exact (mul_le_of_le_one_right (norm_nonneg L) (PadicInt.norm_le_one s)).trans_lt hL_norm
  let ψ₂ : AddChar ℤ_[p] ℂ_[p] :=
    { toFun := fun s ↦ Padic.exp (L * algebraMap ℚ_[p] ℂ_[p] (s : ℚ_[p]))
      map_zero_eq_one' := by simp [Padic.exp_zero]
      map_add_eq_mul' := fun a b ↦ by
        rw [PadicInt.coe_add, map_add, mul_add]
        exact Padic.exp_add (hmul_norm a) (hmul_norm b) }
  have hψ₂_cont : Continuous ψ₂ := by
    have hmap : Continuous (fun s : ℤ_[p] ↦ L * algebraMap ℚ_[p] ℂ_[p] (s : ℚ_[p])) :=
      continuous_const.mul
        ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.isEmbedding_coe_ringHom.continuous)
    refine (continuousOn_exp_closedBall p (norm_nonneg L) hL_norm).comp_continuous hmap fun s ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_algebraMap', ← PadicInt.norm_def]
    exact mul_le_of_le_one_right (norm_nonneg L) (PadicInt.norm_le_one s)
  have hψ₂_one : ψ₂ 1 = ζ := by
    change Padic.exp (L * algebraMap ℚ_[p] ℂ_[p] ((1 : ℤ_[p]) : ℚ_[p])) = ζ
    rw [PadicInt.coe_one, map_one, mul_one]
    simpa [L] using PadicComplex.exp_logOneAdd hζ_norm
  have heq : ψ₁ = ψ₂ :=
    PadicInt.denseRange_natCast.addChar_eq_of_eval_one_eq hψ₁_cont hψ₂_cont
      (hψ₁_one.trans hψ₂_one.symm)
  exact congrFun (congrArg DFunLike.coe heq) t

private lemma log_series_div_p_pow_eq (p : ℕ) [hp : Fact p.Prime] (N : ℕ) (hN : 1 ≤ N)
    (c w : ℤ_[p]) :
    let ξ : ℚ_[p] := (p : ℚ_[p]) ^ N * (c : ℚ_[p]) * (w : ℚ_[p])
    let b : ℕ → ℂ_[p] := fun k ↦
      (-1 : ℂ_[p]) ^ k * (p : ℂ_[p]) ^ (N * k) *
        (algebraMap ℚ_[p] ℂ_[p] (c : ℚ_[p])) ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p])
    algebraMap ℚ_[p] ℂ_[p] (NormedSpace.log (1 + ξ) / (p : ℚ_[p]) ^ N) =
      ∑' k : ℕ, b k * (algebraMap ℚ_[p] ℂ_[p] (w : ℚ_[p])) ^ (k + 1) := by
  intro ξ b
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpN0 : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero N hp0
  have hξ_norm : ‖ξ‖ < 1 := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    rw [norm_mul, norm_mul, norm_pow, Padic.norm_p]
    have hcw : ‖(c : ℚ_[p])‖ * ‖(w : ℚ_[p])‖ ≤ 1 := by
      calc ‖(c : ℚ_[p])‖ * ‖(w : ℚ_[p])‖ ≤ 1 * 1 :=
            mul_le_mul (PadicInt.norm_le_one c) (PadicInt.norm_le_one w) (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    calc (p : ℝ)⁻¹ ^ N * ‖(c : ℚ_[p])‖ * ‖(w : ℚ_[p])‖
        = (p : ℝ)⁻¹ ^ N * (‖(c : ℚ_[p])‖ * ‖(w : ℚ_[p])‖) := by ring
      _ ≤ (p : ℝ)⁻¹ ^ N * 1 := mul_le_mul_of_nonneg_left hcw (by positivity)
      _ = (p : ℝ)⁻¹ ^ N := mul_one _
      _ < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) (by omega)
  have hlog : NormedSpace.log (1 + ξ) =
      ∑' k : ℕ, (-1 : ℚ_[p]) ^ k * ξ ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[p]) := by
    rw [← Padic.padicLogOneAdd_eq_log]
    have hsum := Padic.hasSum_padicLogOneAdd hξ_norm
    rw [← hasSum_nat_add_iff' 1] at hsum
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel] at hsum
    exact hsum.tsum_eq.symm
  have hterm_qp : ∀ k : ℕ,
      ((-1 : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (N * k) * (c : ℚ_[p]) ^ (k + 1) /
        ((k + 1 : ℕ) : ℚ_[p])) * (w : ℚ_[p]) ^ (k + 1) =
        ((-1 : ℚ_[p]) ^ k * ξ ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ N := by
    intro k
    have hpow : (p : ℚ_[p]) ^ (N * (k + 1)) = (p : ℚ_[p]) ^ (N * k) * (p : ℚ_[p]) ^ N := by
      rw [← pow_add, Nat.mul_add, Nat.mul_one]
    dsimp only [ξ]
    rw [mul_pow, mul_pow, ← pow_mul, hpow]
    field_simp [hpN0]
  have hsumm_qp : Summable (fun k : ℕ ↦
      (-1 : ℚ_[p]) ^ k * ξ ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[p])) := by
    have hs := Padic.summable_padicLogOneAdd_term hξ_norm
    rw [← summable_nat_add_iff 1] at hs
    simpa only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hs
  have hhasSum_qp : HasSum (fun k : ℕ ↦
      ((-1 : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (N * k) * (c : ℚ_[p]) ^ (k + 1) /
        ((k + 1 : ℕ) : ℚ_[p])) * (w : ℚ_[p]) ^ (k + 1))
      (NormedSpace.log (1 + ξ) / (p : ℚ_[p]) ^ N) := by
    rw [hlog]
    exact (hsumm_qp.hasSum.div_const ((p : ℚ_[p]) ^ N)).congr_fun hterm_qp
  have hmap := hhasSum_qp.map (algebraMap ℚ_[p] ℂ_[p]) (continuous_algebraMap ℚ_[p] ℂ_[p])
  rw [← hmap.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [b]
  simp

private noncomputable def logDivPowSeries (p : ℕ) [Fact p.Prime] (N : ℕ) (c : ℤ_[p]) :
    PowerSeries ℂ_[p] :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else
      (-1 : ℂ_[p]) ^ (n - 1) * (p : ℂ_[p]) ^ (N * (n - 1)) *
        (algebraMap ℚ_[p] ℂ_[p] (c : ℚ_[p])) ^ n / (n : ℂ_[p])

private lemma coeff_logDivPowSeries_zero (p : ℕ) [Fact p.Prime] (N : ℕ) (c : ℤ_[p]) :
    (logDivPowSeries p N c).coeff 0 = 0 := by
  rw [logDivPowSeries, PowerSeries.coeff_mk]
  simp

private lemma coeff_logDivPowSeries_succ (p : ℕ) [Fact p.Prime] (N : ℕ) (c : ℤ_[p]) (k : ℕ) :
    (logDivPowSeries p N c).coeff (k + 1) =
      (-1 : ℂ_[p]) ^ k * (p : ℂ_[p]) ^ (N * k) *
        (algebraMap ℚ_[p] ℂ_[p] (c : ℚ_[p])) ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p]) := by
  rw [logDivPowSeries, PowerSeries.coeff_mk]
  simp

private lemma logDivPowSeries_props (p : ℕ) [hp : Fact p.Prime] (N : ℕ) (hN : 1 ≤ N)
    (c : ℤ_[p]) :
    (logDivPowSeries p N c).IsRestricted (1 : ℝ) ∧
      PowerSeries.constantCoeff (logDivPowSeries p N c) = 0 ∧
      (∀ n : ℕ, ‖(logDivPowSeries p N c).coeff n‖ * (1 : ℝ) ^ n ≤ 1) ∧
      ∀ w : ℤ_[p],
        (logDivPowSeries p N c).evalAt (algebraMap ℚ_[p] ℂ_[p] (w : ℚ_[p])) =
          algebraMap ℚ_[p] ℂ_[p]
            (NormedSpace.log (1 + (p : ℚ_[p]) ^ N * (c : ℚ_[p]) * (w : ℚ_[p])) /
              (p : ℚ_[p]) ^ N) := by
  let b : ℕ → ℂ_[p] := fun k ↦
    (-1 : ℂ_[p]) ^ k * (p : ℂ_[p]) ^ (N * k) *
      (algebraMap ℚ_[p] ℂ_[p] (c : ℚ_[p])) ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p])
  have hb_eq : ∀ k : ℕ, (logDivPowSeries p N c).coeff (k + 1) = b k :=
    coeff_logDivPowSeries_succ p N c
  have hb_norm_le : ∀ k : ℕ,
      ‖b k‖ ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ)⁻¹ ^ (N * k) := by
    intro k
    have hc1 : ‖algebraMap ℚ_[p] ℂ_[p] (c : ℚ_[p])‖ ≤ 1 := by
      rw [norm_algebraMap', ← PadicInt.norm_def]
      exact PadicInt.norm_le_one c
    dsimp only [b]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_pow, PadicComplex.norm_p, norm_pow]
    calc (p : ℝ)⁻¹ ^ (N * k) * ‖algebraMap ℚ_[p] ℂ_[p] (c : ℚ_[p])‖ ^ (k + 1) *
          ‖(((k + 1 : ℕ) : ℂ_[p])⁻¹)‖
        ≤ (p : ℝ)⁻¹ ^ (N * k) * 1 ^ (k + 1) * ((k + 1 : ℕ) : ℝ) := by
          gcongr
          exact norm_inv_natCast_succ_le_real p k
      _ = ((k + 1 : ℕ) : ℝ) * (p : ℝ)⁻¹ ^ (N * k) := by rw [one_pow, mul_one, mul_comm]
  have hres : (logDivPowSeries p N c).IsRestricted (1 : ℝ) := by
    rw [PowerSeries.isRestricted_iff']
    simp only [one_pow, mul_one]
    rw [← tendsto_add_atTop_iff_nat 1]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hpinv0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    have hpinv1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_succ_mul_inv_prime_pow p)
    rw [hb_eq k, Real.norm_of_nonneg (norm_nonneg _)]
    refine (hb_norm_le k).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hpinv0 hpinv1.le (Nat.le_mul_of_pos_left k hN)) (by positivity)
  have hconst : PowerSeries.constantCoeff (logDivPowSeries p N c) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact coeff_logDivPowSeries_zero p N c
  have hnorm_le_one : ∀ n : ℕ, ‖(logDivPowSeries p N c).coeff n‖ * (1 : ℝ) ^ n ≤ 1 := by
    intro n
    rw [one_pow, mul_one]
    cases n with
    | zero =>
      rw [coeff_logDivPowSeries_zero, norm_zero]
      exact zero_le_one
    | succ k =>
      rw [hb_eq k]
      have hsucc : ((k + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (N * k) := by
        exact_mod_cast (succ_le_prime_pow p k).trans
          (Nat.pow_le_pow_right hp.out.pos (Nat.le_mul_of_pos_left k hN))
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      calc ‖b k‖ ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ)⁻¹ ^ (N * k) := hb_norm_le k
        _ ≤ (p : ℝ) ^ (N * k) * (p : ℝ)⁻¹ ^ (N * k) := by gcongr
        _ = 1 := by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hp0)]
  refine ⟨hres, hconst, hnorm_le_one, fun w ↦ ?_⟩
  rw [log_series_div_p_pow_eq p N hN c w, PowerSeries.evalAt_def]
  have hz_norm : ‖algebraMap ℚ_[p] ℂ_[p] (w : ℚ_[p])‖ ≤ 1 := by
    rw [norm_algebraMap', ← PadicInt.norm_def]
    exact PadicInt.norm_le_one w
  have hsumm : Summable (fun n : ℕ ↦
      (logDivPowSeries p N c).coeff n • (algebraMap ℚ_[p] ℂ_[p] (w : ℚ_[p])) ^ n) :=
    (hres.hasSum_evalAt hz_norm).summable
  rw [hsumm.tsum_eq_zero_add]
  simp only [coeff_logDivPowSeries_zero, zero_smul, zero_add]
  exact tsum_congr fun k ↦ by rw [hb_eq k, smul_eq_mul]

private lemma norm_log_one_add_div_p_pow_le_one (p : ℕ) [hp : Fact p.Prime] (N : ℕ)
    (hN_conv : 1 < (p - 1) * N) (c w : ℤ_[p]) :
    ‖NormedSpace.log (1 + (p : ℚ_[p]) ^ N * (c : ℚ_[p]) * (w : ℚ_[p])) /
      (p : ℚ_[p]) ^ N‖ ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (-(N : ℤ)) :=
    zpow_pos (by exact_mod_cast hp.out.pos) _
  have hsub : ‖(1 + (p : ℚ_[p]) ^ N * (c : ℚ_[p]) * (w : ℚ_[p])) - 1‖ ≤
      (p : ℝ) ^ (-(N : ℤ)) := by
    rw [add_sub_cancel_left, norm_mul, norm_mul, norm_pow, Padic.norm_p]
    have hinv : (p : ℝ)⁻¹ ^ N = (p : ℝ) ^ (-(N : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hinv]
    have hcw : ‖(c : ℚ_[p])‖ * ‖(w : ℚ_[p])‖ ≤ 1 := by
      calc ‖(c : ℚ_[p])‖ * ‖(w : ℚ_[p])‖ ≤ 1 * 1 :=
            mul_le_mul (PadicInt.norm_le_one c) (PadicInt.norm_le_one w) (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    calc (p : ℝ) ^ (-(N : ℤ)) * ‖(c : ℚ_[p])‖ * ‖(w : ℚ_[p])‖
        = (p : ℝ) ^ (-(N : ℤ)) * (‖(c : ℚ_[p])‖ * ‖(w : ℚ_[p])‖) := by ring
      _ ≤ (p : ℝ) ^ (-(N : ℤ)) * 1 := mul_le_mul_of_nonneg_left hcw hp_pos.le
      _ = (p : ℝ) ^ (-(N : ℤ)) := mul_one _
  rw [norm_div, norm_pow, Padic.norm_p]
  have hinv : (p : ℝ)⁻¹ ^ N = (p : ℝ) ^ (-(N : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hinv, div_le_one hp_pos, Padic.norm_log hN_conv hsub]
  exact hsub

private lemma weightBotFun_unit_disc_analytic (p : ℕ) [hp : Fact p.Prime]
    (κ : WeightSpace p ℂ_[p]) {j : ℕ} (hj : ‖κ.coord‖ < amiceRadius p j)
    (a : 𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))])
    (u₀ : ℤ_[p]ˣ) (hu₀ : (u₀ : ℤ_[p]) = botIntegerRingEquiv p a) :
    LocalField.IsAnalyticOnDisc p (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
      (p : 𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))]) a
      (padicUnitsDepth p + j) (fun y ↦ weightBotFun κ y.1) := by
  set d := padicUnitsDepth p
  set N := d + j
  have hN1 : 1 ≤ N := Nat.le_add_right_of_le (padicUnitsDepth_pos p)
  have hN_conv : 1 < (p - 1) * N := one_lt_sub_one_mul_depth_add p j
  set c : ℤ_[p] := ((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  set ζ : ℂ_[p] := (κ (padicUnitsGenerator p ^ p ^ j) : ℂ_[p])
  have hζ_norm : ‖ζ - 1‖ < Padic.expRadius p := by
    rw [← amiceRadius_zero_eq_expRadius]
    exact (WeightSpace.norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff κ j).mpr hj
  set L : ℂ_[p] := PadicComplex.logOneAdd (ζ - 1)
  have hL_norm : ‖L‖ < Padic.expRadius p := by
    simpa [L, PadicComplex.norm_logOneAdd_eq hζ_norm] using hζ_norm
  obtain ⟨hh_res, hh0, hh_norm, hh_eval⟩ := logDivPowSeries_props p N hN1 c
  have hg_res : (PowerSeries.rescale L (PowerSeries.exp ℂ_[p])).IsRestricted (1 : ℝ) :=
    isRestricted_rescale_exp p hL_norm
  obtain ⟨hsubst_res, hsubst_eval⟩ := PaperLib.AlgebraicGeometry.isRestricted_subst_and_evalAt
    zero_lt_one hg_res hh_res hh0 hh_norm
  let F : PowerSeries ℂ_[p] :=
    (κ u₀ : ℂ_[p]) • (PowerSeries.subst (logDivPowSeries p N c)
      (PowerSeries.rescale L (PowerSeries.exp ℂ_[p])) : PowerSeries ℂ_[p])
  have hF_res : F.IsRestricted (1 : ℝ) := by
    dsimp only [F]
    rw [PowerSeries.smul_eq_C_mul]
    exact (PowerSeries.isRestricted_C (1 : ℝ) (κ u₀ : ℂ_[p])).mul hsubst_res
  have hF_tend : Tendsto (fun n ↦ PowerSeries.coeff n F) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [one_pow, mul_one] using (PowerSeries.isRestricted_iff' 1 F).mp hF_res
  refine ⟨F, hF_tend, fun x ↦ ?_⟩
  set w : ℤ_[p] := botIntegerRingEquiv p x
  set z_x : ℂ_[p] := algebraMap ℚ_[p] ℂ_[p] (w : ℚ_[p])
  have hz_x_norm : ‖z_x‖ ≤ 1 := by
    rw [norm_algebraMap', ← PadicInt.norm_def]
    exact PadicInt.norm_le_one w
  have hdvd_v : (p : ℤ_[p]) ^ N ∣ (1 + (p : ℤ_[p]) ^ N * c * w) - 1 := by
    rw [add_sub_cancel_left, mul_assoc]
    exact dvd_mul_right _ _
  have hN0 : N ≠ 0 := by omega
  let u_v : unitsPrincipal p N := unitsPrincipalMk hN0 hdvd_v
  have hu_v_coe : ((u_v : ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ N * c * w :=
    coe_unitsPrincipalMk hN0 hdvd_v
  have hy_norm := norm_log_one_add_div_p_pow_le_one p N hN_conv c w
  let y : ℤ_[p] :=
    ⟨NormedSpace.log (1 + (p : ℚ_[p]) ^ N * (c : ℚ_[p]) * (w : ℚ_[p])) / (p : ℚ_[p]) ^ N,
      (PadicInt.mem_subring_iff p).mpr hy_norm⟩
  have hy_coe : (y : ℚ_[p]) =
      NormedSpace.log (1 + (p : ℚ_[p]) ^ N * (c : ℚ_[p]) * (w : ℚ_[p])) / (p : ℚ_[p]) ^ N :=
    rfl
  have hu_v_d : (u_v : ℤ_[p]ˣ) ∈ unitsPrincipal p d :=
    unitsPrincipal_antitone p (Nat.le_add_right d j) u_v.2
  have hfst : (padicIntUnitsEquivZModUnitsProd p (u_v : ℤ_[p]ˣ)).1 = 1 := by
    rw [padicIntUnitsEquivZModUnitsProd_apply_fst, unitsToZModPow_eq_one_iff]
    exact hu_v_d
  have hsnd : (padicIntUnitsEquivZModUnitsProd p (u_v : ℤ_[p]ˣ)).2.toAdd =
      (p : ℤ_[p]) ^ j * y := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, hy_coe]
    have hsec : padicUnitsSection p (PadicInt.unitsToZModPow d (u_v : ℤ_[p]ˣ)) = 1 := by
      rw [unitsToZModPow_eq_one_iff.mpr hu_v_d, map_one]
    have hsnd_qp := coe_padicIntUnitsEquivZModUnitsProd_apply_snd (p := p) (u_v : ℤ_[p]ˣ)
    rw [hsec, inv_one, one_mul, hu_v_coe] at hsnd_qp
    push_cast at hsnd_qp
    rw [hsnd_qp]
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [show N = d + j from rfl, pow_add]
    field_simp [hp0]
    ring
  have hκ_uv : (κ (u_v : ℤ_[p]ˣ) : ℂ_[p]) =
      Padic.exp (L * algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])) := by
    rw [κ.apply_eq_finiteChar_mul_principalChar (u_v : ℤ_[p]ˣ), hfst, map_one, Units.val_one,
      one_mul, hsnd]
    exact principalChar_prime_pow_mul_eq_exp p κ hj y
  have hdisc_coe : botIntegerRingEquiv p
      (LocalField.residueDiscMap p (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
        (p : 𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))]) a N x).1 =
      (((u₀ * (u_v : ℤ_[p]ˣ) : ℤ_[p]ˣ) : ℤ_[p])) := by
    rw [LocalField.coe_residueDiscMap]
    simp only [map_add, map_mul, map_pow, map_natCast, Units.val_mul, hu₀, hu_v_coe]
    change botIntegerRingEquiv p a + (p : ℤ_[p]) ^ N * w =
      botIntegerRingEquiv p a * (1 + (p : ℤ_[p]) ^ N * ((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w)
    have ha₀_inv : botIntegerRingEquiv p a * ((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      rw [← hu₀, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc botIntegerRingEquiv p a + (p : ℤ_[p]) ^ N * w
        = botIntegerRingEquiv p a +
            (p : ℤ_[p]) ^ N * (botIntegerRingEquiv p a * ((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * w := by
            rw [ha₀_inv, mul_one]
      _ = botIntegerRingEquiv p a *
            (1 + (p : ℤ_[p]) ^ N * ((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w) := by ring
  dsimp only
  rw [weightBotFun_def, hdisc_coe, weightZeroExt_coe_units, map_mul, Units.val_mul, hκ_uv]
  have heval_eq : (∑' n : ℕ, PowerSeries.coeff n F *
      (LocalField.intermediateFieldToPadicComplex p
        (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
        (x : (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)))) ^ n) = F.evalAt z_x := by
    rw [coe_botIntegerRingEquiv_apply, PowerSeries.evalAt_def]
    exact tsum_congr fun n ↦ by rw [smul_eq_mul]
  rw [heval_eq, hsubst_res.evalAt_smul (κ u₀ : ℂ_[p]) hz_x_norm, smul_eq_mul,
    hsubst_eval z_x hz_x_norm, PowerSeries.evalAt_rescale, smul_eq_mul,
    ← PowerSeries.ultrametricEval_eq_evalAt, ← Padic.exp_eq_ultrametricEval, hh_eval w, ← hy_coe]

private lemma weightSpace_char_isLocallyAnalytic_of_norm_lt (p : ℕ) [Fact p.Prime]
    (κ : WeightSpace p ℂ_[p]) {j : ℕ} (hj : ‖κ.coord‖ < amiceRadius p j) :
    LocalField.IsLocallyAnalyticOfOrder p (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
      (p : 𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))])
      (padicUnitsDepth p + j) (weightBotFun κ) := by
  classical
  intro a
  by_cases ha : IsUnit (botIntegerRingEquiv p a)
  · obtain ⟨u₀, hu₀⟩ := ha
    exact weightBotFun_unit_disc_analytic p κ hj a u₀ hu₀
  · have hN1 : 1 ≤ padicUnitsDepth p + j := Nat.le_add_right_of_le (padicUnitsDepth_pos p)
    have hN0 : padicUnitsDepth p + j ≠ 0 := by omega
    refine ⟨0, by simp, fun x ↦ ?_⟩
    have hp_dvd : (p : ℤ_[p]) ∣ botIntegerRingEquiv p a :=
      PadicInt.not_isUnit_iff_dvd.mp ha
    have hpN_dvd : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (padicUnitsDepth p + j) :=
      dvd_pow_self (p : ℤ_[p]) hN0
    have hnot : ¬ IsUnit (botIntegerRingEquiv p
        (LocalField.residueDiscMap p (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
          (p : 𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))])
          a (padicUnitsDepth p + j) x).1) := by
      rw [LocalField.coe_residueDiscMap, map_add, map_mul, map_pow, map_natCast]
      exact PadicInt.not_isUnit_iff_dvd.mpr
        (dvd_add hp_dvd (dvd_mul_of_dvd_left hpN_dvd _))
    dsimp only
    rw [weightBotFun_def, weightZeroExt_of_not_isUnit κ hnot]
    simp

/-- Every continuous weight `κ : WeightSpace p ℂ_[p]` (`ℤ_[p]ˣ →ₜ* ℂ_[p]ˣ`), extended by zero
outside `ℤ_[p]ˣ`, is locally `ℚ_[p]`-analytic of finite order on `𝒪[⊥]`. -/
theorem weightSpace_char_isLocallyAnalytic (p : ℕ) [Fact p.Prime] (κ : WeightSpace p ℂ_[p]) :
    ∃ N : ℕ, LocalField.IsLocallyAnalyticOfOrder p
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
      (p : 𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))]) N (weightBotFun κ) := by
  obtain ⟨j, hj⟩ := (WeightSpace.eventually_norm_coord_lt_amiceRadius κ).exists
  exact ⟨padicUnitsDepth p + j, weightSpace_char_isLocallyAnalytic_of_norm_lt p κ hj⟩

/-- Non-degenerate concrete witness: the canonical algebraic inclusion weight
`WeightSpace.inclusion ℂ_[p]` (`x ↦ x` on `ℤ_[p]ˣ`, extended by zero on `pℤ_[p]`) is locally
analytic of explicit order `padicUnitsDepth p` on `𝒪[⊥]`, and satisfies `weightBotFun κ 1 = 1`
and `weightBotFun κ p = 0`. -/
theorem inclusion_weightBotFun_isLocallyAnalytic_zero (p : ℕ) [hp : Fact p.Prime] :
    LocalField.IsLocallyAnalyticOfOrder p (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
      (p : 𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))]) (padicUnitsDepth p)
      (weightBotFun (WeightSpace.inclusion ℂ_[p])) ∧
      weightBotFun (WeightSpace.inclusion ℂ_[p]) 1 = 1 ∧
      weightBotFun (WeightSpace.inclusion ℂ_[p])
        (p : 𝒪[(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))]) = 0 := by
  have hnorm0 : ‖(WeightSpace.inclusion (p := p) ℂ_[p]).coord‖ < amiceRadius p 0 := by
    rw [WeightSpace.coord_def, WeightSpace.coe_inclusion_apply,
      TauCeti.padicIntAlgebraMap_apply, TauCeti.coe_padicUnitsGenerator,
      ← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, norm_algebraMap',
      Padic.norm_exp_sub_one one_lt_sub_one_mul_padicUnitsDepth (by simp),
      norm_pow, Padic.norm_p]
    have hinv : (p : ℝ)⁻¹ ^ padicUnitsDepth p = (p : ℝ) ^ (-(padicUnitsDepth p : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hinv]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hsub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
    have hk : (1 : ℝ) < ((p : ℝ) - 1) * padicUnitsDepth p := by
      have := (Nat.one_lt_cast (α := ℝ)).mpr (one_lt_sub_one_mul_padicUnitsDepth (p := p))
      rwa [Nat.cast_mul, Nat.cast_sub hp.out.one_le, Nat.cast_one] at this
    rw [amiceRadius_def, ← Real.rpow_intCast]
    refine Real.rpow_lt_rpow_of_exponent_lt hp1 ?_
    rw [pow_zero, mul_one, Int.cast_neg, Int.cast_natCast, neg_lt_neg_iff, div_lt_iff₀ hsub]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa only [add_zero] using weightSpace_char_isLocallyAnalytic_of_norm_lt p
      (WeightSpace.inclusion ℂ_[p]) hnorm0
  · rw [weightBotFun_def, map_one, ← Units.val_one, weightZeroExt_coe_units, map_one, Units.val_one]
  · rw [weightBotFun_def, map_natCast, weightZeroExt_of_not_isUnit]
    rw [PadicInt.not_isUnit_iff_dvd]

end WeightSpaceLocallyAnalytic

end NumberTheory.HerbrandRayInterop
