/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Maps.OpenQuotient
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Normed.Ring.CompactMonoid

/-!
# Modulated Locally Compact Abelian Groups

A **modulated group** is a commutative topological group `G` equipped with a continuous
homomorphism `norm : G →ₜ* ℝ≥0ˣ` whose kernel `G¹ := norm.ker` is compact, together with a
continuous homomorphic section `sectionHom : ℝ≥0ˣ →ₜ* G`. Such a section splits `G` topologically
and algebraically as `G ≃ₜ* G¹ × ℝ≥0ˣ ≃ₜ* G¹ × Multiplicative ℝ`.

Using the exponential isomorphism `posRealExp : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ`, this module develops:
- the splitting homeomorphisms and openness/properness of the norm homomorphism;
- canonical product Haar measures on `G` normalized by probability Haar measure on `G¹` and
  Lebesgue measure on `ℝ` via the logarithmic coordinate;
- classification of quasi-characters `G →ₜ* ℂˣ` by pairs `(ω, s) ∈ PontryaginDual G¹ × ℂ`,
  the intrinsic real-part invariant `quasiCharRe`, vertical strips, and section-independent
  holomorphicity on strips;
- character orthogonality on compact Hausdorff abelian groups, the `ω`-isotypic projector
  `isotypicProj`, and an open-quotient lemma for continuous idempotent additive homomorphisms;
- concrete instances for `ℝ≥0ˣ`, `K × ℝ≥0ˣ` (`K` compact), and the idele class group
  `NumberField.IdeleClassGroup (𝓞 K) K` of a number field.

## Main declarations

* `HarmonicAnalysis.SchwartzBruhat.posRealExp`, `expPosReal`: topological group isomorphism
  `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ`.
* `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup`: modulated abelian topological group structure.
* `ModulatedGroup.splitEquiv`, `ModulatedGroup.logSplitEquiv`, `ModulatedGroup.logSplitHomeomorph`:
  section-induced splittings of `G`.
* `ModulatedGroup.kerHaar`, `ModulatedGroup.haarMeasure`: normalized Haar measures on `G¹` and `G`.
* `ModulatedGroup.quasiChar`, `ModulatedGroup.quasiCharRe`, `ModulatedGroup.quasiCharEquiv`,
  `ModulatedGroup.IsHolomorphicOnStrip`, `ModulatedGroup.isHolomorphicOnStrip_iff_of_norm_eq`:
  quasi-character parametrization and section-independent holomorphicity on strips.
* `HarmonicAnalysis.SchwartzBruhat.integral_character_eq_zero_of_ne_one`,
  `integral_star_mul_character`, `ModulatedGroup.isotypicProj`,
  `isOpenQuotientMap_rangeRestrict_of_idempotent`: character orthogonality and isotypic projectors.
* `ModulatedGroup.posReal`, `ModulatedGroup.prodCompact`, `ModulatedGroup.ideleClassGroup`:
  concrete instances.

## Source correspondence

Self-contained infrastructure for modulated groups and quasi-characters.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology
open scoped NNReal ENNReal NumberField

namespace HarmonicAnalysis.SchwartzBruhat

/-! ### Exponential isomorphism between `Multiplicative ℝ` and `ℝ≥0ˣ` -/

/-- The topological group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` given by `u ↦ exp u`
with inverse `t ↦ log t`. -/
def posRealExp : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun u := Units.mk0 ⟨Real.exp u.toAdd, (Real.exp_pos _).le⟩
    (NNReal.coe_ne_zero.mp (Real.exp_pos _).ne')
  invFun t := Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))
  left_inv u := by
    change Multiplicative.ofAdd (Real.log (Real.exp u.toAdd)) = u
    rw [Real.log_exp, ofAdd_toAdd]
  right_inv t := by
    ext
    change Real.exp (Real.log ((t : ℝ≥0) : ℝ)) = ((t : ℝ≥0) : ℝ)
    exact Real.exp_log (NNReal.coe_pos.mpr t.ne_zero.bot_lt)
  map_mul' u v := by
    ext
    change Real.exp (u.toAdd + v.toAdd) = Real.exp u.toAdd * Real.exp v.toAdd
    exact Real.exp_add u.toAdd v.toAdd
  continuous_toFun := by
    refine Units.isEmbedding_val₀.continuous_iff.mpr ?_
    refine Continuous.subtype_mk ?_ _
    exact Real.continuous_exp.comp continuous_toAdd
  continuous_invFun := by
    refine continuous_ofAdd.comp ?_
    refine Real.continuousOn_log.comp_continuous
      (NNReal.continuous_coe.comp Units.continuous_val) fun t ↦ ?_
    exact (NNReal.coe_pos.mpr t.ne_zero.bot_lt).ne'

@[simp]
theorem posRealExp_apply_coe (u : Multiplicative ℝ) :
    (((posRealExp u : ℝ≥0ˣ) : ℝ≥0) : ℝ) = Real.exp u.toAdd :=
  rfl

@[simp]
theorem posRealExp_symm_apply (t : ℝ≥0ˣ) :
    (posRealExp.symm t).toAdd = Real.log ((t : ℝ≥0) : ℝ) :=
  rfl

/-- The exponential map `ℝ → ℝ≥0ˣ`, sending `u` to `posRealExp (Multiplicative.ofAdd u)`. -/
def expPosReal (u : ℝ) : ℝ≥0ˣ :=
  posRealExp (Multiplicative.ofAdd u)

@[simp]
theorem expPosReal_coe (u : ℝ) : ((expPosReal u : ℝ≥0) : ℝ) = Real.exp u :=
  rfl

@[simp]
theorem expPosReal_add (u v : ℝ) : expPosReal (u + v) = expPosReal u * expPosReal v := by
  simp only [expPosReal, ofAdd_add, map_mul]

@[simp]
theorem expPosReal_zero : expPosReal 0 = 1 := by
  simp only [expPosReal, ofAdd_zero, map_one]

@[simp]
theorem expPosReal_neg (u : ℝ) : expPosReal (-u) = (expPosReal u)⁻¹ := by
  simp only [expPosReal, ofAdd_neg, map_inv]

/-- Continuity of `expPosReal`. -/
@[fun_prop]
theorem continuous_expPosReal : Continuous expPosReal :=
  posRealExp.continuous.comp continuous_ofAdd

/-! ### Modulated groups -/

/-- A **modulated group** is a commutative topological group `G` equipped with a continuous
homomorphism `norm : G →ₜ* ℝ≥0ˣ` having compact kernel and a continuous homomorphic section
`sectionHom : ℝ≥0ˣ →ₜ* G`. -/
structure ModulatedGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] where
  /-- The continuous norm homomorphism `G →ₜ* ℝ≥0ˣ`. -/
  norm : G →ₜ* ℝ≥0ˣ
  /-- The kernel of `norm` is compact. -/
  compact_ker : CompactSpace norm.ker
  /-- A continuous homomorphic section `ℝ≥0ˣ →ₜ* G` of `norm`. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- `sectionHom` is a right inverse to `norm`. -/
  norm_sectionHom : Function.RightInverse sectionHom norm

namespace ModulatedGroup

section Basic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G)

/-- The compact norm-one kernel subgroup `G¹ := M.norm.ker`. -/
def ker : Subgroup G :=
  M.norm.ker

/-- The kernel `M.ker` is compact. -/
instance compactSpace_ker : CompactSpace M.ker :=
  M.compact_ker

/-- Membership in `M.ker` is equivalent to `M.norm g = 1`. -/
@[simp]
theorem mem_ker_iff {g : G} : g ∈ M.ker ↔ M.norm g = 1 :=
  MonoidHom.mem_ker

/-- The kernel `M.ker` is closed in `G`. -/
theorem isClosed_ker : IsClosed (M.ker : Set G) :=
  M.norm.isClosed_ker

/-- The real-valued norm `g ↦ ((M.norm g : ℝ≥0) : ℝ)`. -/
def realNorm (g : G) : ℝ :=
  ((M.norm g : ℝ≥0) : ℝ)

theorem realNorm_def (g : G) : M.realNorm g = ((M.norm g : ℝ≥0) : ℝ) :=
  rfl

/-- The real-valued norm is strictly positive. -/
theorem realNorm_pos (g : G) : 0 < M.realNorm g :=
  NNReal.coe_pos.mpr (M.norm g).ne_zero.bot_lt

/-- The real-valued norm is nonzero. -/
theorem realNorm_ne_zero (g : G) : M.realNorm g ≠ 0 :=
  (M.realNorm_pos g).ne'

@[simp]
theorem realNorm_one : M.realNorm 1 = 1 := by
  simp [realNorm]

@[simp]
theorem realNorm_mul (g h : G) : M.realNorm (g * h) = M.realNorm g * M.realNorm h := by
  simp [realNorm]

@[simp]
theorem realNorm_inv (g : G) : M.realNorm g⁻¹ = (M.realNorm g)⁻¹ := by
  simp [realNorm]

@[simp]
theorem realNorm_sectionHom (t : ℝ≥0ˣ) : M.realNorm (M.sectionHom t) = ((t : ℝ≥0) : ℝ) := by
  simp [realNorm, M.norm_sectionHom t]

theorem realNorm_eq_one_iff_mem_ker (g : G) : M.realNorm g = 1 ↔ g ∈ M.ker := by
  rw [mem_ker_iff, realNorm, ← NNReal.coe_one, NNReal.coe_inj, ← Units.val_one, Units.val_inj]

@[fun_prop]
theorem continuous_realNorm : Continuous M.realNorm :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp M.norm.continuous)

/-- The splitting isomorphism `G ≃ₜ* M.ker × ℝ≥0ˣ` determined by `M.sectionHom`. -/
def splitEquiv : G ≃ₜ* M.ker × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ M.mem_ker_iff)

@[simp]
theorem coe_splitEquiv_fst (g : G) :
    ((M.splitEquiv g).1 : G) = g * (M.sectionHom (M.norm g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ M.mem_ker_iff) g

@[simp]
theorem splitEquiv_snd (g : G) : (M.splitEquiv g).2 = M.norm g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ M.mem_ker_iff) g

@[simp]
theorem splitEquiv_symm_apply (p : M.ker × ℝ≥0ˣ) :
    M.splitEquiv.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ M.mem_ker_iff) p

/-- The logarithmic splitting isomorphism `G ≃ₜ* M.ker × Multiplicative ℝ`. -/
def logSplitEquiv : G ≃ₜ* M.ker × Multiplicative ℝ where
  toEquiv := M.splitEquiv.toEquiv.trans (Equiv.prodCongr (Equiv.refl M.ker) posRealExp.symm.toEquiv)
  map_mul' x y := by
    ext
    · simp [map_mul]
    · simp [map_mul]
  continuous_toFun :=
    (continuous_fst.comp M.splitEquiv.continuous).prodMk
      (posRealExp.symm.continuous.comp (continuous_snd.comp M.splitEquiv.continuous))
  continuous_invFun :=
    M.splitEquiv.symm.continuous.comp
      (continuous_fst.prodMk (posRealExp.continuous.comp continuous_snd))

@[simp]
theorem logSplitEquiv_apply_fst (g : G) : (M.logSplitEquiv g).1 = (M.splitEquiv g).1 :=
  rfl

@[simp]
theorem logSplitEquiv_apply_snd (g : G) :
    (M.logSplitEquiv g).2 = posRealExp.symm (M.norm g) := by
  change posRealExp.symm (M.splitEquiv g).2 = posRealExp.symm (M.norm g)
  rw [M.splitEquiv_snd]

@[simp]
theorem logSplitEquiv_symm_apply (p : M.ker × Multiplicative ℝ) :
    M.logSplitEquiv.symm p = (p.1 : G) * M.sectionHom (posRealExp p.2) := by
  change M.splitEquiv.symm (p.1, posRealExp p.2) = _
  rw [M.splitEquiv_symm_apply]

/-- The logarithmic splitting homeomorphism `G ≃ₜ M.ker × ℝ`. -/
def logSplitHomeomorph : G ≃ₜ M.ker × ℝ :=
  M.logSplitEquiv.toHomeomorph.trans
    ((Homeomorph.refl M.ker).prodCongr Homeomorph.ofAdd.symm)

@[simp]
theorem logSplitHomeomorph_apply_fst (g : G) :
    (M.logSplitHomeomorph g).1 = (M.splitEquiv g).1 :=
  rfl

@[simp]
theorem logSplitHomeomorph_apply_snd (g : G) :
    (M.logSplitHomeomorph g).2 = Real.log (M.realNorm g) := by
  change ((M.logSplitEquiv g).2).toAdd = Real.log (M.realNorm g)
  rw [M.logSplitEquiv_apply_snd, posRealExp_symm_apply, realNorm]

@[simp]
theorem logSplitHomeomorph_symm_apply (p : M.ker × ℝ) :
    M.logSplitHomeomorph.symm p = (p.1 : G) * M.sectionHom (expPosReal p.2) := by
  change M.logSplitEquiv.symm (p.1, Multiplicative.ofAdd p.2) = _
  rw [M.logSplitEquiv_symm_apply]
  rfl

/-- Helper identity: `expPosReal (Real.log (M.realNorm g)) = M.norm g`. -/
private lemma expPosReal_log_realNorm (g : G) :
    expPosReal (Real.log (M.realNorm g)) = M.norm g := by
  ext
  change Real.exp (Real.log (M.realNorm g)) = M.realNorm g
  exact Real.exp_log (M.realNorm_pos g)

/-- The norm homomorphism `M.norm` is surjective. -/
theorem surjective_norm : Function.Surjective M.norm :=
  M.norm_sectionHom.surjective

/-- The norm homomorphism `M.norm` is an open quotient map. -/
theorem isOpenQuotientMap_norm : IsOpenQuotientMap M.norm :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    IsQuotientMap.of_inverse M.sectionHom.continuous M.norm.continuous M.norm_sectionHom

/-- The norm homomorphism `M.norm` is a proper map (its fibers are translates of the compact
subgroup `M.ker`). -/
theorem isProperMap_norm : IsProperMap M.norm := by
  have hcomp : (M.norm : G → ℝ≥0ˣ) = Prod.snd ∘ M.splitEquiv :=
    funext fun g ↦ (M.splitEquiv_snd g).symm
  rw [hcomp]
  exact isProperMap_snd_of_compactSpace.comp M.splitEquiv.toHomeomorph.isProperMap

end Basic

/-! ### Haar measures on modulated groups -/

section Haar

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]
variable (M : ModulatedGroup G)

/-- The normalized probability Haar measure on the compact kernel `M.ker`. -/
def kerHaar : Measure M.ker :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts M.ker)

/-- `M.kerHaar` is a probability measure. -/
instance isProbabilityMeasure_kerHaar : IsProbabilityMeasure M.kerHaar where
  measure_univ := by
    simpa only [kerHaar, TopologicalSpace.PositiveCompacts.coe_top] using
      Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts M.ker))

/-- `M.kerHaar` is left-invariant. -/
instance isMulLeftInvariant_kerHaar : M.kerHaar.IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure _

/-- The Haar measure on `G` obtained by pushing forward `M.kerHaar.prod volume` along
`M.logSplitHomeomorph.symm`. -/
def haarMeasure : Measure G :=
  Measure.map M.logSplitHomeomorph.symm (M.kerHaar.prod (volume : Measure ℝ))

theorem haarMeasure_def :
    M.haarMeasure =
      Measure.map M.logSplitHomeomorph.symm (M.kerHaar.prod (volume : Measure ℝ)) := by
  rfl

/-- `M.haarMeasure` is σ-finite. -/
instance sigmaFinite_haarMeasure :
    SigmaFinite M.haarMeasure := by
  unfold haarMeasure
  exact M.logSplitHomeomorph.symm.toMeasurableEquiv.sigmaFinite_map

/-- `M.haarMeasure` is left-invariant under multiplication in `G`. -/
instance isMulLeftInvariant_haarMeasure :
    M.haarMeasure.IsMulLeftInvariant := by
  refine ⟨fun g ↦ ?_⟩
  set e : M.ker × ℝ ≃ₜ G := M.logSplitHomeomorph.symm
  have he : Measurable e := e.continuous.measurable
  set k : M.ker := (M.logSplitHomeomorph g).1
  set u : ℝ := (M.logSplitHomeomorph g).2
  have hcomp : ((g * ·) ∘ e) = e ∘ (fun p : M.ker × ℝ ↦ (k * p.1, u + p.2)) := by
    funext p
    have hg : (k : G) * M.sectionHom (expPosReal u) = g := by
      have h0 := M.logSplitHomeomorph.symm_apply_apply g
      rw [M.logSplitHomeomorph_symm_apply] at h0
      exact h0
    simp only [Function.comp_apply, e, logSplitHomeomorph_symm_apply, Subgroup.coe_mul,
      expPosReal_add, map_mul]
    rw [← hg]
    ac_rfl
  have hpres :
      Measure.map (fun p : M.ker × ℝ ↦ (k * p.1, u + p.2)) (M.kerHaar.prod (volume : Measure ℝ)) =
        M.kerHaar.prod (volume : Measure ℝ) := by
    have h1 : MeasurePreserving (k * ·) M.kerHaar M.kerHaar :=
      measurePreserving_mul_left M.kerHaar k
    have h2 : MeasurePreserving (u + ·) (volume : Measure ℝ) (volume : Measure ℝ) :=
      measurePreserving_add_left (volume : Measure ℝ) u
    exact (h1.prod h2).map_eq
  have hmul_meas : Measurable (fun x : G ↦ g * x) :=
    (continuous_const.mul continuous_id).measurable
  have hprod_meas : Measurable (fun p : M.ker × ℝ ↦ (k * p.1, u + p.2)) :=
    ((continuous_const.mul continuous_id).prodMap
      (continuous_const.add continuous_id)).measurable
  rw [haarMeasure, Measure.map_map hmul_meas he, hcomp, ← Measure.map_map he hprod_meas, hpres]

/-- Integrability with respect to `M.haarMeasure` is equivalent to integrability of the pulled-back
function with respect to `M.kerHaar.prod volume`. -/
theorem integrable_haarMeasure_iff {f : G → ℂ} :
    Integrable f M.haarMeasure ↔
      Integrable (fun p : M.ker × ℝ ↦ f ((p.1 : G) * M.sectionHom (expPosReal p.2)))
        (M.kerHaar.prod volume) := by
  have he : MeasurableEmbedding M.logSplitHomeomorph.symm :=
    M.logSplitHomeomorph.symm.toMeasurableEquiv.measurableEmbedding
  rw [haarMeasure, he.integrable_map_iff]
  have hfun : f ∘ M.logSplitHomeomorph.symm =
      fun p : M.ker × ℝ ↦ f ((p.1 : G) * M.sectionHom (expPosReal p.2)) :=
    funext fun p ↦ by rw [Function.comp_apply, M.logSplitHomeomorph_symm_apply]
  rw [hfun]

/-- Integration against `M.haarMeasure` decomposes as an iterated integral over `M.ker` and `ℝ`. -/
theorem integral_haarMeasure_eq {f : G → ℂ}
    (hf : Integrable f M.haarMeasure) :
    ∫ g, f g ∂M.haarMeasure =
      ∫ g₁ : M.ker, (∫ u : ℝ, f ((g₁ : G) * M.sectionHom (expPosReal u))) ∂M.kerHaar := by
  have hf' :
      Integrable (fun p : M.ker × ℝ ↦ f ((p.1 : G) * M.sectionHom (expPosReal p.2)))
        (M.kerHaar.prod volume) :=
    M.integrable_haarMeasure_iff.mp hf
  have he : MeasurableEmbedding M.logSplitHomeomorph.symm :=
    M.logSplitHomeomorph.symm.toMeasurableEquiv.measurableEmbedding
  rw [haarMeasure, he.integral_map]
  have hfun : (fun p : M.ker × ℝ ↦ f (M.logSplitHomeomorph.symm p)) =
      fun p : M.ker × ℝ ↦ f ((p.1 : G) * M.sectionHom (expPosReal p.2)) :=
    funext fun p ↦ by rw [M.logSplitHomeomorph_symm_apply]
  rw [hfun]
  exact MeasureTheory.integral_prod
    (fun p : M.ker × ℝ ↦ f ((p.1 : G) * M.sectionHom (expPosReal p.2))) hf'

end Haar

end ModulatedGroup

/-! ### Quasi-characters, vertical strips, and holomorphicity -/

/-- Every continuous homomorphism from a compact group into `ℂˣ` takes values of norm `1`. -/
theorem norm_coe_eq_one_of_compactSpace {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] (c : K →ₜ* ℂˣ) (k : K) : ‖(c k : ℂ)‖ = 1 :=
  c.norm_apply_eq_one_of_compactSpace k

/-- Every continuous homomorphism `ψ : ℝ≥0ˣ →ₜ* ℂˣ` has the form
`expPosReal u ↦ Complex.exp (s * u)` for a unique `s : ℂ`. -/
theorem existsUnique_exp_of_continuousMonoidHom_posReal (ψ : ℝ≥0ˣ →ₜ* ℂˣ) :
    ∃! s : ℂ, ∀ u : ℝ, (ψ (expPosReal u) : ℂ) = Complex.exp (s * (u : ℂ)) := by
  let f : ℝ → ℂ := fun u ↦ (ψ (expPosReal u) : ℂ)
  have hf_cont : Continuous f := Units.continuous_val.comp (ψ.continuous.comp continuous_expPosReal)
  have hf_zero : f 0 = 1 := by simp [f]
  have hf_add : ∀ u v : ℝ, f (u + v) = f u * f v := fun u v ↦ by
    simp [f, expPosReal_add]
  -- Choose `δ` with `∫_0^δ f ≠ 0` using `HasDerivAt` at `0` and `f 0 = 1`.
  have hex : ∃ δ : ℝ, (∫ t in (0 : ℝ)..δ, f t) ≠ 0 := by
    have hderiv : HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, f t) (1 : ℂ) 0 := by
      simpa only [hf_zero] using (hf_cont.integral_hasStrictDerivAt 0 0).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hlim : Filter.Tendsto (fun x : ℝ ↦ (x⁻¹ : ℝ) • ∫ t in (0 : ℝ)..x, f t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 : ℂ)) := by
      refine hslope.congr fun x ↦ ?_
      simp only [slope_def_module, sub_zero, intervalIntegral.integral_same]
    have hev : ∀ᶠ x : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
        (x⁻¹ : ℝ) • (∫ t in (0 : ℝ)..x, f t) ≠ 0 :=
      hlim.eventually (isOpen_ne.mem_nhds one_ne_zero)
    have hne : (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by simp)
    obtain ⟨δ, hδ⟩ := hev.exists
    exact ⟨δ, fun h0 ↦ hδ (by simp [h0])⟩
  obtain ⟨δ, hδ⟩ := hex
  set c : ℂ := ∫ t in (0 : ℝ)..δ, f t
  -- Express `f u` in terms of an integral, proving differentiability and `f' u = s * f u`.
  have hshift : ∀ u : ℝ, c * f u = ∫ t in u..(u + δ), f t := fun u ↦ by
    calc c * f u = (∫ t in (0 : ℝ)..δ, f t) * f u := rfl
      _ = ∫ t in (0 : ℝ)..δ, f t * f u := (intervalIntegral.integral_mul_const _ _).symm
      _ = ∫ t in (0 : ℝ)..δ, f (u + t) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [add_comm, hf_add]
      _ = ∫ t in (u + 0)..(u + δ), f t :=
          intervalIntegral.integral_comp_add_left f u
      _ = ∫ t in u..(u + δ), f t := by rw [add_zero]
  have hdiff_f : ∀ u : ℝ, HasDerivAt f (((f δ - 1) / c) * f u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..(x + δ), f t) (f (u + δ)) u := by
      have h := (hf_cont.integral_hasStrictDerivAt 0 (u + δ)).hasDerivAt
      have hadd : HasDerivAt (fun x : ℝ ↦ x + δ) 1 u := (hasDerivAt_id u).add_const δ
      simpa only [Function.comp_def, one_smul] using h.scomp u hadd
    have h2 : HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) (f u) u :=
      (hf_cont.integral_hasStrictDerivAt 0 u).hasDerivAt
    have hsub : HasDerivAt (fun x : ℝ ↦ ∫ t in x..(x + δ), f t) (f (u + δ) - f u) u := by
      have heq : (fun x : ℝ ↦ ∫ t in x..(x + δ), f t) =
          fun x ↦ (∫ t in (0 : ℝ)..(x + δ), f t) - ∫ t in (0 : ℝ)..x, f t := by
        funext x
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (μ := volume) 0 x)
          (hf_cont.intervalIntegrable (μ := volume) x (x + δ))
        exact eq_sub_of_add_eq' hadj
      rw [heq]
      exact h1.sub h2
    have hcf : HasDerivAt (fun x : ℝ ↦ c * f x) (f (u + δ) - f u) u := by
      simpa only [hshift] using hsub
    have hmul := hcf.const_mul c⁻¹
    have hfun : (fun x : ℝ ↦ c⁻¹ * (c * f x)) = f := by
      funext x
      rw [← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
    rw [hfun] at hmul
    convert hmul using 1
    rw [hf_add u δ]
    field_simp [hδ]
  let s : ℂ := (f δ - 1) / c
  refine ⟨s, ?_, ?_⟩
  · -- Show `u ↦ f u * exp (-s * u)` has zero derivative, hence equals `f 0 * exp 0 = 1`.
    let g : ℝ → ℂ := fun u ↦ f u * Complex.exp (-(s * (u : ℂ)))
    have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := fun u ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ -(s * (x : ℂ))) (-s) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) u :=
          Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun x : ℝ ↦ (-s) * (x : ℂ)) (-s) u := by
          simpa only [mul_one] using h1.const_mul (-s)
        refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
        ring
      have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-(s * (x : ℂ))))
          (Complex.exp (-(s * (u : ℂ))) * (-s)) u := hlin.cexp
      have hprod := (hdiff_f u).mul hexp
      convert hprod using 1
      simp only [s]
      ring
    have hg_const : ∀ u : ℝ, g u = g 0 := fun u ↦
      is_const_of_deriv_eq_zero (fun x ↦ (hg_deriv x).differentiableAt)
        (fun x ↦ (hg_deriv x).deriv) u 0
    intro u
    have hgu : f u * Complex.exp (-(s * (u : ℂ))) = 1 := by
      simpa [g, hf_zero] using hg_const u
    calc f u = (f u * Complex.exp (-(s * (u : ℂ)))) * Complex.exp (s * (u : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (s * (u : ℂ)) := by rw [hgu, one_mul]
  · -- Uniqueness: differentiate `u ↦ exp (s' * u)` at `0`.
    intro s' hs'
    have hder1 : HasDerivAt f s 0 := by
      simpa [hf_zero, s] using hdiff_f 0
    have hder2 : HasDerivAt f s' 0 := by
      have heq : f = fun u : ℝ ↦ Complex.exp (s' * (u : ℂ)) := funext hs'
      rw [heq]
      have hlin : HasDerivAt (fun x : ℝ ↦ s' * (x : ℂ)) s' 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul s'
      simpa using hlin.cexp
    exact hder2.unique hder1

namespace ModulatedGroup

section QuasiChar

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G)

/-- The quasi-character `M.quasiChar ω s : G →ₜ* ℂˣ` corresponding to a unitary character
`ω : PontryaginDual M.ker` and a complex exponent `s : ℂ`, sending `g` to
`ω((M.splitEquiv g).1) * exp (s * log (M.realNorm g))`. -/
def quasiChar (ω : PontryaginDual M.ker) (s : ℂ) : G →ₜ* ℂˣ where
  toFun g :=
    Units.mk0
      ((ω (M.splitEquiv g).1 : ℂ) * Complex.exp (s * (Real.log (M.realNorm g) : ℂ)))
      (mul_ne_zero (Circle.coe_ne_zero _) (Complex.exp_ne_zero _))
  map_one' := by
    ext
    simp
  map_mul' x y := by
    ext
    simp only [Units.val_mk0, Units.val_mul, map_mul, Prod.fst_mul, Circle.coe_mul, realNorm_mul,
      Real.log_mul (M.realNorm_ne_zero x) (M.realNorm_ne_zero y), Complex.ofReal_add, mul_add,
      Complex.exp_add]
    ring
  continuous_toFun := by
    refine Units.isEmbedding_val₀.continuous_iff.mpr ?_
    have h1 : Continuous fun g : G ↦ (ω (M.splitEquiv g).1 : ℂ) :=
      continuous_subtype_val.comp (ω.continuous.comp (continuous_fst.comp M.splitEquiv.continuous))
    have h2 : Continuous fun g : G ↦ Complex.exp (s * (Real.log (M.realNorm g) : ℂ)) := by
      refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
      exact Real.continuousOn_log.comp_continuous M.continuous_realNorm M.realNorm_ne_zero
    exact h1.mul h2

@[simp]
theorem quasiChar_apply_coe (ω : PontryaginDual M.ker) (s : ℂ) (g : G) :
    (M.quasiChar ω s g : ℂ) =
      (ω (M.splitEquiv g).1 : ℂ) * Complex.exp (s * (Real.log (M.realNorm g) : ℂ)) :=
  rfl

/-- The norm of `M.quasiChar ω s g` is `(M.realNorm g) ^ s.re`. -/
theorem norm_quasiChar_apply (ω : PontryaginDual M.ker) (s : ℂ) (g : G) :
    ‖(M.quasiChar ω s g : ℂ)‖ = (M.realNorm g) ^ s.re := by
  rw [quasiChar_apply_coe, norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (M.realNorm_pos g), mul_comm]

/-- The real exponent associated to a quasi-character `c : G →ₜ* ℂˣ`, extracted from
`c ∘ M.sectionHom`. -/
def quasiCharRe (c : G →ₜ* ℂˣ) : ℝ :=
  (existsUnique_exp_of_continuousMonoidHom_posReal (c.comp M.sectionHom)).choose.re

/-- Splitting decomposition `g = (M.splitEquiv g).1 * M.sectionHom (expPosReal (log ‖g‖))`. -/
private lemma eq_splitEquiv_fst_mul_sectionHom_expPosReal_log (g : G) :
    g = ((M.splitEquiv g).1 : G) * M.sectionHom (expPosReal (Real.log (M.realNorm g))) := by
  have h1 := M.splitEquiv.symm_apply_apply g
  rw [splitEquiv_symm_apply, splitEquiv_snd] at h1
  rw [M.expPosReal_log_realNorm g, h1]

/-- The intrinsic characterization of `M.quasiCharRe c`: `‖c g‖ = (M.realNorm g) ^ M.quasiCharRe c`
for every `g : G`. -/
theorem norm_quasiChar_eq_rpow (c : G →ₜ* ℂˣ) (g : G) :
    ‖(c g : ℂ)‖ = (M.realNorm g) ^ (M.quasiCharRe c) := by
  set s : ℂ := (existsUnique_exp_of_continuousMonoidHom_posReal (c.comp M.sectionHom)).choose
  have hs : ∀ u : ℝ, (c (M.sectionHom (expPosReal u)) : ℂ) = Complex.exp (s * (u : ℂ)) :=
    (existsUnique_exp_of_continuousMonoidHom_posReal (c.comp M.sectionHom)).choose_spec.1
  have hker : ‖(c ((M.splitEquiv g).1 : G) : ℂ)‖ = 1 :=
    norm_coe_eq_one_of_compactSpace (c.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype M.ker))
      (M.splitEquiv g).1
  conv_lhs => rw [M.eq_splitEquiv_fst_mul_sectionHom_expPosReal_log g]
  rw [map_mul, Units.val_mul, norm_mul, hker, one_mul, hs (Real.log (M.realNorm g)),
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (M.realNorm_pos g), mul_comm]
  rfl

/-- Uniqueness of the real exponent `M.quasiCharRe c`. -/
theorem quasiCharRe_eq_of_norm_eq_rpow {c : G →ₜ* ℂˣ} {σ : ℝ}
    (h : ∀ g, ‖(c g : ℂ)‖ = (M.realNorm g) ^ σ) : M.quasiCharRe c = σ := by
  set g : G := M.sectionHom (expPosReal 1)
  have hnorm : M.realNorm g = Real.exp 1 := by
    simp [g, realNorm_sectionHom]
  have h1 := (M.norm_quasiChar_eq_rpow c g).symm.trans (h g)
  rw [hnorm, Real.rpow_def_of_pos (Real.exp_pos 1), Real.rpow_def_of_pos (Real.exp_pos 1),
    Real.log_exp, one_mul, one_mul] at h1
  exact Real.exp_injective h1

@[simp]
theorem quasiCharRe_quasiChar (ω : PontryaginDual M.ker) (s : ℂ) :
    M.quasiCharRe (M.quasiChar ω s) = s.re :=
  M.quasiCharRe_eq_of_norm_eq_rpow (M.norm_quasiChar_apply ω s)

/-- Equivalence classifying quasi-characters `G →ₜ* ℂˣ` by pairs
`(ω, s) : PontryaginDual M.ker × ℂ`. -/
def quasiCharEquiv : (PontryaginDual M.ker × ℂ) ≃ (G →ₜ* ℂˣ) where
  toFun p := M.quasiChar p.1 p.2
  invFun c :=
    (⟨{ toFun k := ⟨(c (k : G) : ℂ),
          mem_sphere_zero_iff_norm.mpr <|
            norm_coe_eq_one_of_compactSpace
              (c.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype M.ker)) k⟩
        map_one' := Circle.ext (by simp)
        map_mul' x y := Circle.ext (by
          change (c ((x * y : M.ker) : G) : ℂ) = (c (x : G) : ℂ) * (c (y : G) : ℂ)
          simp) },
      Continuous.subtype_mk
        (Units.continuous_val.comp (c.continuous.comp continuous_subtype_val)) _⟩,
      (existsUnique_exp_of_continuousMonoidHom_posReal (c.comp M.sectionHom)).choose)
  left_inv p := by
    rcases p with ⟨ω, s⟩
    refine Prod.ext ?_ ?_
    · ext k
      have hk1 : (M.splitEquiv (k : G)).1 = k := by
        ext
        simp [M.mem_ker_iff.mp k.2]
      have hk2 : M.realNorm (k : G) = 1 :=
        (M.realNorm_eq_one_iff_mem_ker (k : G)).mpr k.2
      change (M.quasiChar ω s (k : G) : ℂ) = (ω k : ℂ)
      simp [quasiChar_apply_coe, hk1, hk2]
    · refine ((existsUnique_exp_of_continuousMonoidHom_posReal
        ((M.quasiChar ω s).comp M.sectionHom)).choose_spec.2 s fun u ↦ ?_).symm
      have h1 : (M.splitEquiv (M.sectionHom (expPosReal u))).1 = 1 := by
        ext
        rw [coe_splitEquiv_fst, M.norm_sectionHom (expPosReal u), mul_inv_cancel, Subgroup.coe_one]
      have h2 : M.realNorm (M.sectionHom (expPosReal u)) = Real.exp u := by
        simp [realNorm_sectionHom]
      change (M.quasiChar ω s (M.sectionHom (expPosReal u)) : ℂ) = Complex.exp (s * (u : ℂ))
      simp [quasiChar_apply_coe, h1, h2]
  right_inv c := by
    ext g
    set s : ℂ := (existsUnique_exp_of_continuousMonoidHom_posReal (c.comp M.sectionHom)).choose
    have hs : ∀ u : ℝ, (c (M.sectionHom (expPosReal u)) : ℂ) = Complex.exp (s * (u : ℂ)) :=
      (existsUnique_exp_of_continuousMonoidHom_posReal (c.comp M.sectionHom)).choose_spec.1
    change (c ((M.splitEquiv g).1 : G) : ℂ) *
        Complex.exp (s * (Real.log (M.realNorm g) : ℂ)) = (c g : ℂ)
    rw [← hs (Real.log (M.realNorm g)), ← Units.val_mul, ← map_mul,
      ← M.eq_splitEquiv_fst_mul_sectionHom_expPosReal_log g]

@[simp]
theorem quasiCharEquiv_apply (p : PontryaginDual M.ker × ℂ) :
    M.quasiCharEquiv p = M.quasiChar p.1 p.2 :=
  rfl

@[simp]
theorem quasiCharEquiv_symm_apply_snd_re (c : G →ₜ* ℂˣ) :
    (M.quasiCharEquiv.symm c).2.re = M.quasiCharRe c :=
  rfl

end QuasiChar

end ModulatedGroup

/-- The vertical strip `{s : ℂ | s.re ∈ I}` over a real set `I`. -/
def verticalStrip (I : Set ℝ) : Set ℂ :=
  {s : ℂ | s.re ∈ I}

theorem verticalStrip_def (I : Set ℝ) : verticalStrip I = {s : ℂ | s.re ∈ I} :=
  rfl

@[simp, grind =]
theorem mem_verticalStrip {I : Set ℝ} {s : ℂ} : s ∈ verticalStrip I ↔ s.re ∈ I :=
  Iff.rfl

namespace ModulatedGroup

section Holomorphicity

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G)

/-- The vertical strip of quasi-characters `{c : G →ₜ* ℂˣ | M.quasiCharRe c ∈ I}`. -/
def quasiCharStrip (I : Set ℝ) : Set (G →ₜ* ℂˣ) :=
  {c : G →ₜ* ℂˣ | M.quasiCharRe c ∈ I}

theorem quasiCharStrip_def (I : Set ℝ) :
    M.quasiCharStrip I = {c : G →ₜ* ℂˣ | M.quasiCharRe c ∈ I} :=
  rfl

@[simp, grind =]
theorem mem_quasiCharStrip {I : Set ℝ} {c : G →ₜ* ℂˣ} :
    c ∈ M.quasiCharStrip I ↔ M.quasiCharRe c ∈ I :=
  Iff.rfl

/-- A function `F : (G →ₜ* ℂˣ) → ℂ` is **holomorphic on the strip over `I`** if every fiber
`s ↦ F (M.quasiChar ω s)` is complex-differentiable on `verticalStrip I`. -/
def IsHolomorphicOnStrip (I : Set ℝ) (F : (G →ₜ* ℂˣ) → ℂ) : Prop :=
  ∀ ω : PontryaginDual M.ker, DifferentiableOn ℂ (fun s ↦ F (M.quasiChar ω s)) (verticalStrip I)

/-- Holomorphicity on a strip depends only on the norm homomorphism `M.norm`, not on the choice of
section `M.sectionHom`. -/
theorem isHolomorphicOnStrip_iff_of_norm_eq {M₁ M₂ : ModulatedGroup G}
    (hnorm : M₁.norm = M₂.norm) (I : Set ℝ) (F : (G →ₜ* ℂˣ) → ℂ) :
    M₁.IsHolomorphicOnStrip I F ↔ M₂.IsHolomorphicOnStrip I F := by
  -- Helper showing one direction; symmetry follows by swapping `M₁` and `M₂`.
  suffices h : ∀ (N₁ N₂ : ModulatedGroup G), N₁.norm = N₂.norm →
      N₁.IsHolomorphicOnStrip I F → N₂.IsHolomorphicOnStrip I F from
    ⟨h M₁ M₂ hnorm, h M₂ M₁ hnorm.symm⟩
  intro N₁ N₂ hn hF ω₂
  have hker_eq : N₁.ker = N₂.ker := by
    simp only [ker, hn]
  -- Transport `ω₂ : PontryaginDual N₂.ker` to `ω₁ : PontryaginDual N₁.ker`.
  let eker : N₁.ker →ₜ* N₂.ker :=
    { toFun k := ⟨k.1, hker_eq ▸ k.2⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let ω₁ : PontryaginDual N₁.ker := ω₂.comp eker
  -- The ratio `t ↦ N₂.sectionHom t * (N₁.sectionHom t)⁻¹` lands in `N₂.ker`.
  have hratio_mem : ∀ t : ℝ≥0ˣ, N₂.sectionHom t * (N₁.sectionHom t)⁻¹ ∈ N₂.ker := fun t ↦ by
    rw [N₂.mem_ker_iff, map_mul, map_inv, N₂.norm_sectionHom t, ← hn,
      N₁.norm_sectionHom t, mul_inv_cancel]
  let ratio : ℝ≥0ˣ →ₜ* N₂.ker :=
    { toFun t := ⟨N₂.sectionHom t * (N₁.sectionHom t)⁻¹, hratio_mem t⟩
      map_one' := Subtype.ext (by simp)
      map_mul' t₁ t₂ := Subtype.ext (by
        simp only [Subgroup.coe_mul, map_mul, mul_inv]
        ac_rfl)
      continuous_toFun :=
        (N₂.sectionHom.continuous.mul (continuous_inv.comp N₁.sectionHom.continuous)).subtype_mk
          hratio_mem }
  -- Compose `ω₂` with `ratio` to obtain a continuous homomorphism `ℝ≥0ˣ →ₜ* ℂˣ` of norm `1`.
  let ψ : ℝ≥0ˣ →ₜ* ℂˣ :=
    { toFun t := Units.mk0 (ω₂ (ratio t) : ℂ) (Circle.coe_ne_zero _)
      map_one' := Units.ext (by simp)
      map_mul' t₁ t₂ := Units.ext (by simp)
      continuous_toFun :=
        Units.isEmbedding_val₀.continuous_iff.mpr
          (continuous_subtype_val.comp (ω₂.continuous.comp ratio.continuous)) }
  obtain ⟨c₀, hc₀, _⟩ := existsUnique_exp_of_continuousMonoidHom_posReal ψ
  -- Since `|ψ(exp u)| = 1` for all `u`, `c₀` is purely imaginary (`c₀.re = 0`).
  have hc₀_re : c₀.re = 0 := by
    have h1 : ‖Complex.exp (c₀ * (1 : ℂ))‖ = 1 := by
      have hψ1 := hc₀ 1
      rw [Complex.ofReal_one] at hψ1
      rw [← hψ1]
      exact Circle.norm_coe _
    rw [mul_one, Complex.norm_exp] at h1
    exact Real.exp_injective (h1.trans Real.exp_zero.symm)
  -- Express `N₂.quasiChar ω₂ s` as `N₁.quasiChar ω₁ (s - c₀)`.
  have hchar : ∀ s : ℂ, N₂.quasiChar ω₂ s = N₁.quasiChar ω₁ (s - c₀) := fun s ↦ by
    ext g
    have hreal : N₁.realNorm g = N₂.realNorm g := by simp [realNorm, hn]
    have hsplit_rel :
        (N₁.splitEquiv g).1.1 = (N₂.splitEquiv g).1.1 * (ratio (N₂.norm g)).1 := by
      simp only [coe_splitEquiv_fst, ratio, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, hn]
      group
    have hω_rel : (ω₁ (N₁.splitEquiv g).1 : ℂ) =
        (ω₂ (N₂.splitEquiv g).1 : ℂ) * (ω₂ (ratio (N₂.norm g)) : ℂ) := by
      have hsub : eker (N₁.splitEquiv g).1 = (N₂.splitEquiv g).1 * ratio (N₂.norm g) :=
        Subtype.ext hsplit_rel
      change (ω₂ (eker (N₁.splitEquiv g).1) : ℂ) = _
      rw [hsub, map_mul, Circle.coe_mul]
    have hψ_val : (ω₂ (ratio (N₂.norm g)) : ℂ) =
        Complex.exp (c₀ * (Real.log (N₂.realNorm g) : ℂ)) := by
      have hexp_eq : expPosReal (Real.log (N₂.realNorm g)) = N₂.norm g :=
        N₂.expPosReal_log_realNorm g
      simpa only [ψ, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0,
        hexp_eq] using hc₀ (Real.log (N₂.realNorm g))
    change (N₂.quasiChar ω₂ s g : ℂ) = (N₁.quasiChar ω₁ (s - c₀) g : ℂ)
    rw [N₂.quasiChar_apply_coe, N₁.quasiChar_apply_coe, hω_rel, hψ_val, hreal, sub_mul,
      Complex.exp_sub, mul_assoc, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  -- Since `c₀.re = 0`, translation `s ↦ s - c₀` maps `verticalStrip I` into itself.
  have hmaps : MapsTo (fun s : ℂ ↦ s - c₀) (verticalStrip I) (verticalStrip I) := fun s hs ↦ by
    simpa [verticalStrip, hc₀_re] using hs
  have hdiff : DifferentiableOn ℂ (fun s ↦ F (N₁.quasiChar ω₁ (s - c₀))) (verticalStrip I) :=
    (hF ω₁).comp (differentiableOn_id.sub (differentiableOn_const c₀)) hmaps
  exact hdiff.congr fun s _ ↦ congrArg F (hchar s)

end Holomorphicity

end ModulatedGroup

/-! ### Left-translation action, character orthogonality, isotypic projector, and open quotients -/

/-- Left-translation action of `G` on functions `G → ℂ`: `(leftTranslate g f) x = f (g⁻¹ * x)`. -/
def leftTranslate {G : Type*} [Group G] (g : G) (f : G → ℂ) (x : G) : ℂ :=
  f (g⁻¹ * x)

@[simp]
theorem leftTranslate_apply {G : Type*} [Group G] (g : G) (f : G → ℂ) (x : G) :
    leftTranslate g f x = f (g⁻¹ * x) :=
  rfl

/-- Character-multiplication action of `G` on functions `(G →ₜ* ℂˣ) → ℂ`:
`(charMulAction g F) c = (c g : ℂ) * F c`. -/
def charMulAction {G : Type*} [Monoid G] [TopologicalSpace G] (g : G)
    (F : (G →ₜ* ℂˣ) → ℂ) (c : G →ₜ* ℂˣ) : ℂ :=
  (c g : ℂ) * F c

@[simp]
theorem charMulAction_apply {G : Type*} [Monoid G] [TopologicalSpace G] (g : G)
    (F : (G →ₜ* ℂˣ) → ℂ) (c : G →ₜ* ℂˣ) :
    charMulAction g F c = (c g : ℂ) * F c :=
  rfl

private lemma integrable_character {K : Type*} [CommGroup K] [TopologicalSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [IsFiniteMeasure μ] (ω : PontryaginDual K) :
    Integrable (fun x : K ↦ (ω x : ℂ)) μ :=
  Integrable.of_bound (continuous_subtype_val.comp (map_continuous ω)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by simp)

/-- On a commutative topological group `K` with a finite left-invariant Borel measure,
every nontrivial character integrates to `0`. -/
theorem integral_character_eq_zero_of_ne_one {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    {ω : PontryaginDual K} (hω : ω ≠ 1) :
    ∫ x : K, (ω x : ℂ) ∂μ = 0 := by
  have hex : ∃ k : K, (ω k : ℂ) ≠ 1 := by
    by_contra h
    push Not at h
    exact hω (PontryaginDual.ext fun k ↦ Circle.ext (h k))
  obtain ⟨k, hk⟩ := hex
  have hint : Integrable (fun x : K ↦ (ω x : ℂ)) μ := integrable_character ω
  have hinv : ∫ x : K, (ω (k * x) : ℂ) ∂μ = ∫ x : K, (ω x : ℂ) ∂μ :=
    MeasureTheory.integral_mul_left_eq_self (fun x : K ↦ (ω x : ℂ)) k
  have hsub : ∫ x : K, ((ω k : ℂ) * (ω x : ℂ) - (ω x : ℂ)) ∂μ = 0 := by
    rw [integral_sub (hint.const_mul _) hint]
    have hshift : ∫ x : K, (ω k : ℂ) * (ω x : ℂ) ∂μ = ∫ x : K, (ω x : ℂ) ∂μ := by
      simp_rw [← Circle.coe_mul, ← map_mul]
      exact hinv
    rw [hshift, sub_self]
  have hfac : ((ω k : ℂ) - 1) * ∫ x : K, (ω x : ℂ) ∂μ = 0 := by
    rw [← integral_const_mul]
    simpa only [sub_mul, one_mul] using hsub
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hk)

/-- Character orthogonality on a compact Hausdorff topological abelian group `K` with a
left-invariant probability measure: `∫ star (ω₁ x) * ω₂ x = if ω₁ = ω₂ then 1 else 0`. -/
theorem integral_star_mul_character {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ω₁ ω₂ : PontryaginDual K) :
    ∫ x : K, star (ω₁ x : ℂ) * (ω₂ x : ℂ) ∂μ = by classical exact if ω₁ = ω₂ then 1 else 0 := by
  classical
  have hpt : ∀ x : K, star (ω₁ x : ℂ) * (ω₂ x : ℂ) = ((ω₁⁻¹ * ω₂) x : ℂ) := fun x ↦ by
    change (starRingEnd ℂ) (ω₁ x : ℂ) * (ω₂ x : ℂ) = ((ω₁ x)⁻¹ * ω₂ x : ℂ)
    rw [Circle.coe_inv_eq_conj]
  simp_rw [hpt]
  split_ifs with h
  · subst h
    simp
  · refine integral_character_eq_zero_of_ne_one (μ := μ) ?_
    intro h1
    exact h (inv_mul_eq_one.mp h1)

namespace ModulatedGroup

section IsotypicProj

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]
variable (M : ModulatedGroup G)

/-- The `ω`-isotypic projector `Φ_{G, ω}` on functions `G → ℂ`, averaging left translations by
`M.ker` against the character `ω : PontryaginDual M.ker`. -/
def isotypicProj (ω : PontryaginDual M.ker) (f : G → ℂ) (x : G) : ℂ :=
  ∫ g₁ : M.ker, (ω g₁ : ℂ) * f ((g₁ : G) * x) ∂M.kerHaar

theorem isotypicProj_def (ω : PontryaginDual M.ker) (f : G → ℂ) (x : G) :
    M.isotypicProj ω f x = ∫ g₁ : M.ker, (ω g₁ : ℂ) * f ((g₁ : G) * x) ∂M.kerHaar :=
  rfl

/-- The isotypic projector commutes with multiplication by real powers of `M.realNorm`. -/
theorem isotypicProj_rpow_mul (ω : PontryaginDual M.ker) (a : ℝ) (f : G → ℂ) (x : G) :
    M.isotypicProj ω (fun y ↦ ((M.realNorm y ^ a : ℝ) : ℂ) * f y) x =
      ((M.realNorm x ^ a : ℝ) : ℂ) * M.isotypicProj ω f x := by
  unfold isotypicProj
  have hpt : ∀ g₁ : M.ker,
      (ω g₁ : ℂ) * (((M.realNorm ((g₁ : G) * x) ^ a : ℝ) : ℂ) * f ((g₁ : G) * x)) =
        ((M.realNorm x ^ a : ℝ) : ℂ) * ((ω g₁ : ℂ) * f ((g₁ : G) * x)) := fun g₁ ↦ by
    have hg1 : M.realNorm (g₁ : G) = 1 := (M.realNorm_eq_one_iff_mem_ker (g₁ : G)).mpr g₁.2
    rw [M.realNorm_mul, hg1, one_mul]
    ring
  simp_rw [hpt]
  exact integral_const_mul _ _

/-- Left-translating by `h : M.ker` multiplies `M.isotypicProj ω f` by `ω h`. -/
theorem isotypicProj_leftTranslate_ker (ω : PontryaginDual M.ker) (f : G → ℂ)
    (h : M.ker) (x : G) :
    M.isotypicProj ω f ((h : G)⁻¹ * x) = (ω h : ℂ) * M.isotypicProj ω f x := by
  unfold isotypicProj
  have hshift := MeasureTheory.integral_mul_left_eq_self (μ := M.kerHaar)
    (fun g₁ : M.ker ↦ (ω g₁ : ℂ) * f ((g₁ : G) * ((h : G)⁻¹ * x))) h
  rw [← hshift]
  have hpt : ∀ g₁ : M.ker,
      (ω (h * g₁) : ℂ) * f (((h * g₁ : M.ker) : G) * ((h : G)⁻¹ * x)) =
        (ω h : ℂ) * ((ω g₁ : ℂ) * f ((g₁ : G) * x)) := fun g₁ ↦ by
    rw [map_mul, Circle.coe_mul, Subgroup.coe_mul]
    have hmul : (h : G) * (g₁ : G) * ((h : G)⁻¹ * x) = (g₁ : G) * x := by
      calc (h : G) * (g₁ : G) * ((h : G)⁻¹ * x)
          = (g₁ : G) * ((h : G) * ((h : G)⁻¹ * x)) := by ac_rfl
        _ = (g₁ : G) * x := by rw [mul_inv_cancel_left]
    rw [hmul, mul_assoc]
  simp_rw [hpt]
  exact integral_const_mul _ _

/-- Auxiliary composition formula for two isotypic projectors. -/
private lemma isotypicProj_comp_eq (ω₁ ω₂ : PontryaginDual M.ker) (f : G → ℂ)
    (x : G) :
    M.isotypicProj ω₁ (M.isotypicProj ω₂ f) x =
      (∫ g₁ : M.ker, ((ω₁ * ω₂⁻¹) g₁ : ℂ) ∂M.kerHaar) * M.isotypicProj ω₂ f x := by
  have hinner : (fun g₁ : M.ker ↦ (ω₁ g₁ : ℂ) * M.isotypicProj ω₂ f ((g₁ : G) * x)) =
      fun g₁ : M.ker ↦ ((ω₁ * ω₂⁻¹) g₁ : ℂ) * M.isotypicProj ω₂ f x := by
    funext g₁
    have htr := M.isotypicProj_leftTranslate_ker ω₂ f g₁⁻¹ x
    have hinv : ((g₁⁻¹ : M.ker) : G)⁻¹ = (g₁ : G) := by
      rw [Subgroup.coe_inv, inv_inv]
    rw [hinv] at htr
    rw [htr, ← mul_assoc]
    congr 1
    change (ω₁ g₁ : ℂ) * (ω₂ g₁⁻¹ : ℂ) = ((ω₁ g₁ * (ω₂ g₁)⁻¹ : Circle) : ℂ)
    rw [map_inv, Circle.coe_mul]
  calc M.isotypicProj ω₁ (M.isotypicProj ω₂ f) x
      = ∫ g₁ : M.ker, (ω₁ g₁ : ℂ) * M.isotypicProj ω₂ f ((g₁ : G) * x) ∂M.kerHaar := rfl
    _ = ∫ g₁ : M.ker, ((ω₁ * ω₂⁻¹) g₁ : ℂ) * M.isotypicProj ω₂ f x ∂M.kerHaar := by rw [hinner]
    _ = (∫ g₁ : M.ker, ((ω₁ * ω₂⁻¹) g₁ : ℂ) ∂M.kerHaar) * M.isotypicProj ω₂ f x :=
      integral_mul_const _ _

/-- The isotypic projector `M.isotypicProj ω` is idempotent. -/
theorem isotypicProj_idempotent (ω : PontryaginDual M.ker) (f : G → ℂ) :
    M.isotypicProj ω (M.isotypicProj ω f) = M.isotypicProj ω f := by
  funext x
  rw [M.isotypicProj_comp_eq ω ω f x, mul_inv_cancel]
  simp

/-- Isotypic projectors for distinct characters `ω₁ ≠ ω₂` are orthogonal. -/
theorem isotypicProj_orthogonal {ω₁ ω₂ : PontryaginDual M.ker} (h : ω₁ ≠ ω₂)
    (f : G → ℂ) :
    M.isotypicProj ω₁ (M.isotypicProj ω₂ f) = 0 := by
  funext x
  rw [M.isotypicProj_comp_eq ω₁ ω₂ f x]
  have hne : ω₁ * ω₂⁻¹ ≠ 1 := fun h1 ↦ h (mul_inv_eq_one.mp h1)
  rw [integral_character_eq_zero_of_ne_one (μ := M.kerHaar) hne, zero_mul]
  rfl

end IsotypicProj

end ModulatedGroup

/-- Any continuous idempotent additive homomorphism `P : E →+ E` of a topological additive group
onto its range `P.range` is an open quotient map. -/
theorem isOpenQuotientMap_rangeRestrict_of_idempotent {E : Type*} [AddGroup E]
    [TopologicalSpace E] [ContinuousAdd E] (P : E →+ E) (hP_cont : Continuous P)
    (hP_idem : ∀ x, P (P x) = P x) :
    IsOpenQuotientMap P.rangeRestrict := by
  refine AddMonoidHom.isOpenQuotientMap_of_isQuotientMap ?_
  have hr_cont : Continuous P.rangeRestrict := hP_cont.subtype_mk _
  have hrinv : Function.RightInverse ((↑) : P.range → E) P.rangeRestrict := fun y ↦ by
    rcases y with ⟨_, x, rfl⟩
    exact Subtype.ext (hP_idem x)
  exact IsQuotientMap.of_inverse continuous_subtype_val hr_cont hrinv

/-! ### Concrete instances of `ModulatedGroup` -/

namespace ModulatedGroup

/-- The positive reals `ℝ≥0ˣ` form a modulated group with identity norm and section. -/
def posReal : ModulatedGroup ℝ≥0ˣ where
  norm := ContinuousMonoidHom.id ℝ≥0ˣ
  compact_ker := by
    have hsub : Subsingleton (ContinuousMonoidHom.id ℝ≥0ˣ).ker :=
      ⟨fun a b ↦ Subtype.ext <| (MonoidHom.mem_ker.mp a.2).trans (MonoidHom.mem_ker.mp b.2).symm⟩
    infer_instance
  sectionHom := ContinuousMonoidHom.id ℝ≥0ˣ
  norm_sectionHom _ := rfl

/-- The product `K × ℝ≥0ˣ` of a compact commutative topological group `K` with `ℝ≥0ˣ` is a
modulated group via the second projection and the section `t ↦ (1, t)`. -/
def prodCompact (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] : ModulatedGroup (K × ℝ≥0ˣ) where
  norm := ContinuousMonoidHom.snd K ℝ≥0ˣ
  compact_ker := by
    let e : K ≃ₜ (ContinuousMonoidHom.snd K ℝ≥0ˣ).ker :=
      { toFun k := ⟨(k, 1), rfl⟩
        invFun p := p.1.1
        left_inv _ := rfl
        right_inv p := Subtype.ext <| Prod.ext rfl (MonoidHom.mem_ker.mp p.2).symm
        continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
        continuous_invFun := continuous_fst.comp continuous_subtype_val }
    exact e.compactSpace
  sectionHom :=
    { toFun t := (1, t)
      map_one' := rfl
      map_mul' _ _ := by simp
      continuous_toFun := continuous_const.prodMk continuous_id }
  norm_sectionHom _ := rfl

/-- The idele class group `NumberField.IdeleClassGroup (𝓞 K) K` of a number field `K` is a
modulated group with respect to the idele class norm and the section at any infinite place `w`. -/
def ideleClassGroup (K : Type*) [Field K] [NumberField K] (w : NumberField.InfinitePlace K) :
    ModulatedGroup (NumberField.IdeleClassGroup (𝓞 K) K) where
  norm :=
    ⟨TauCeti.GlobalNumberFields.ideleClassNorm,
      TauCeti.GlobalNumberFields.continuous_ideleClassNorm⟩
  compact_ker := by
    have hker :
        (⟨TauCeti.GlobalNumberFields.ideleClassNorm,
          TauCeti.GlobalNumberFields.continuous_ideleClassNorm⟩ :
          NumberField.IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ).ker =
          TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K :=
      Subgroup.ext fun x ↦ by
        simp [TauCeti.GlobalNumberFields.IdeleClassGroup.mem_normOne_iff]
    rw [hker]
    exact TauCeti.GlobalNumberFields.IdeleClassGroup.compactSpace_normOne K
  sectionHom := TauCeti.GlobalNumberFields.ideleClassNormSection K w
  norm_sectionHom := TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w

end ModulatedGroup

end HarmonicAnalysis.SchwartzBruhat
