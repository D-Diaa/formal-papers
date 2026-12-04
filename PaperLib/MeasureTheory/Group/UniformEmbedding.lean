/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Uniform Embedding of Orbit Measures along Right-Invariant Group Actions

This module develops the uniform embedding construction $m \ltimes \nu_Q$ of a measure
$\nu_Q$ on the orbit space $G \backslash \Omega$ along a right-invariant measure $m$ on a
group $G$ acting measurably on $\Omega$. All results are proved unconditionally under standard
Lean axioms.

Given a measurable group action $G \curvearrowright \Omega$ and a measure $m$ on $G$, each
orbit $y \in G \backslash \Omega$ carries an orbit pushforward measure
`MeasureTheory.uniformOrbitMeasure m y` defined as the pushforward of $m$ along
$g \mapsto g \cdot y_{\mathrm{out}}$ for a chosen representative $y_{\mathrm{out}}$ of $y$. When
$m$ is right-invariant (with measurable right translations on $G$), this pushforward is
independent of the choice of orbit representative (`MeasureTheory.uniformOrbitMeasure_eq_map`).
Under the additional assumption that $m$ is $s$-finite and $(g, x) \mapsto g \cdot x$ is jointly
measurable, the orbit measure kernel $y \mapsto \mathrm{orb}_m(y)$ is measurable on the
quotient $\sigma$-algebra, allowing us to define the uniform embedding
`MeasureTheory.uniformEmbedding m νQ` by binding $\nu_Q$ against
`MeasureTheory.uniformOrbitMeasure m`. The central structural theorem
(`MeasureTheory.map_smul_prod_eq_uniformEmbedding`, together with its coarser-quotient
compatibility form `MeasureTheory.map_smul_prod_eq_uniformEmbedding_of_measurableSpace`) identifies
the action pushforward of $m \otimes \nu$ with the uniform embedding of the quotient pushforward
$\pi_\# \nu$, yielding orbit-law uniqueness (`MeasureTheory.map_smul_prod_eq_of_map_quotient_eq`).
Positive and negative witnesses on $(\mathbb{R}, +)$ acting on $\mathbb{R} \times \mathbb{R}$ and
$\mathbb{R}$ verify non-vacuity and sharpness of the right-invariance hypothesis.

## Main definitions

- `MeasureTheory.uniformOrbitMeasure`, `MeasureTheory.uniformVAddOrbitMeasure`: orbit
  pushforward measure of `m` along `g ↦ g • Quotient.out y` (respectively
  `g ↦ g +ᵥ Quotient.out y`).
- `MeasureTheory.uniformEmbedding`, `MeasureTheory.uniformVAddEmbedding`: uniform embedding
  `νQ.bind (uniformOrbitMeasure m)` of a quotient measure `νQ`.
- `MeasureTheory.realFstAddAction`: horizontal translation action of `(ℝ, +)` on `ℝ × ℝ`.
- `MeasureTheory.expDensityMeasure`: exponentially weighted Lebesgue measure on `ℝ`.

## Main results

- `MeasureTheory.uniformOrbitMeasure_eq_map`, `MeasureTheory.uniformVAddOrbitMeasure_eq_map`:
  representative independence under right-invariance of `m`.
- `MeasureTheory.measurable_uniformOrbitMeasure_apply`,
  `MeasureTheory.measurable_lintegral_uniformOrbitMeasure`,
  `MeasureTheory.measurable_uniformOrbitMeasure`: measurability of the orbit kernel and its
  lower Lebesgue integrals on the quotient measurable space when `m` is `SFinite` and
  right-invariant.
- `MeasureTheory.lintegral_uniformEmbedding`, `MeasureTheory.uniformEmbedding_apply`,
  `MeasureTheory.smulInvariantMeasure_uniformEmbedding`: disintegration, evaluation, algebraic,
  and left-invariance APIs for `uniformEmbedding` (and additive counterparts).
- `MeasureTheory.map_smul_prod_eq_uniformEmbedding`,
  `MeasureTheory.map_smul_prod_eq_uniformEmbedding_of_measurableSpace`,
  `MeasureTheory.map_smul_prod_eq_of_map_quotient_eq` (and additive `_vadd_` counterparts):
  identification of the action pushforward of `m.prod ν` with `uniformEmbedding m (map π ν)`
  for the quotient measurable space and any compatible coarser measurable space, plus orbit-law
  uniqueness.
- `MeasureTheory.uniformVAddOrbitMeasure_realFstAddAction`,
  `MeasureTheory.map_add_fst_prod_volume_eq`,
  `MeasureTheory.exists_uniformVAddEmbedding_prod_real`: positive witnesses for `(ℝ, +)` acting on
  `ℝ × ℝ` by `(t, (x, y)) ↦ (t + x, y)`.
- `MeasureTheory.map_add_one_expDensityMeasure_ne`,
  `MeasureTheory.not_isAddRightInvariant_expDensityMeasure`,
  `MeasureTheory.not_uniformVAddOrbitMeasure_eq_map_expDensityMeasure`,
  `MeasureTheory.exists_not_isAddRightInvariant_and_orbit_map_ne`: negative witnesses on
  `(ℝ, +)` showing that right-invariance of `m` is essential.

## References

* [O. Kallenberg, *Random Measures, Theory and Applications*][kallenberg2017] (2017), Springer,
  Cham, doi:10.1007/978-3-319-41598-7.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Springer Nature
  Switzerland, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* [N. Bourbaki, *Integration II*][bourbaki_2004_integration_ii] (2004), Springer-Verlag, Berlin,
  doi:10.1007/978-3-662-07931-7.
* [P. R. Halmos, *Measure Theory*][halmos1950measure] (1950), Springer-Verlag, New York,
  doi:10.1007/978-1-4684-9440-2, ISBN 978-1-4684-9440-2.

## Tags

measure theory, group action, orbit space, uniform embedding, Haar measure, disintegration
-/

public section

noncomputable section

open scoped ENNReal Pointwise
open MeasureTheory.Measure Set Function

namespace MeasureTheory

/-! ### Orbit pushforward measures and representative independence -/

section OrbitMeasure

section BasicOrbit

variable {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction G Ω]

/-- The orbit pushforward measure of `m : Measure G` at an orbit
`y : Quotient (MulAction.orbitRel G Ω)`, defined as `Measure.map (fun g ↦ g • Quotient.out y) m`.
When `m` is right-invariant and translations are measurable, this pushforward is independent of the
chosen orbit representative. -/
@[expose, to_additive uniformVAddOrbitMeasure
/-- The orbit pushforward measure of `m : Measure G` at an additive orbit
`y : Quotient (AddAction.orbitRel G Ω)`, defined as
`Measure.map (fun g ↦ g +ᵥ Quotient.out y) m`. -/]
def uniformOrbitMeasure (m : Measure G) (y : Quotient (MulAction.orbitRel G Ω)) : Measure Ω :=
  Measure.map (fun g ↦ g • Quotient.out y) m

/-- Definitional equation for `MeasureTheory.uniformOrbitMeasure`. -/
@[to_additive uniformVAddOrbitMeasure_def
/-- Definitional equation for `MeasureTheory.uniformVAddOrbitMeasure`. -/]
theorem uniformOrbitMeasure_def (m : Measure G) (y : Quotient (MulAction.orbitRel G Ω)) :
    uniformOrbitMeasure m y = Measure.map (fun g ↦ g • Quotient.out y) m :=
  rfl

@[to_additive (attr := simp) uniformVAddOrbitMeasure_zero]
theorem uniformOrbitMeasure_zero (y : Quotient (MulAction.orbitRel G Ω)) :
    uniformOrbitMeasure (0 : Measure G) y = 0 := by
  simp [uniformOrbitMeasure_def]

@[to_additive sFinite_uniformVAddOrbitMeasure]
instance sFinite_uniformOrbitMeasure (m : Measure G) [SFinite m]
    (y : Quotient (MulAction.orbitRel G Ω)) :
    SFinite (uniformOrbitMeasure m y) := by
  rw [uniformOrbitMeasure_def]
  infer_instance

end BasicOrbit

section MeasurableOrbit

variable {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction G Ω]
  [MeasurableSMul G Ω]

@[to_additive (attr := simp, grind =) uniformVAddOrbitMeasure_apply]
theorem uniformOrbitMeasure_apply (m : Measure G) (y : Quotient (MulAction.orbitRel G Ω))
    {E : Set Ω} (hE : MeasurableSet E) :
    uniformOrbitMeasure m y E = m ((fun g ↦ g • Quotient.out y) ⁻¹' E) :=
  Measure.map_apply (measurable_smul_const (Quotient.out y)) hE

/-- Lower Lebesgue integral against `MeasureTheory.uniformOrbitMeasure m y` for `AEMeasurable`
functions. -/
@[to_additive lintegral_uniformVAddOrbitMeasure₀
/-- Lower Lebesgue integral against `MeasureTheory.uniformVAddOrbitMeasure m y` for `AEMeasurable`
functions. -/]
theorem lintegral_uniformOrbitMeasure₀ (m : Measure G) (y : Quotient (MulAction.orbitRel G Ω))
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f (uniformOrbitMeasure m y)) :
    ∫⁻ x, f x ∂(uniformOrbitMeasure m y) = ∫⁻ g, f (g • Quotient.out y) ∂m :=
  lintegral_map' hf (measurable_smul_const (Quotient.out y)).aemeasurable

/-- Lower Lebesgue integral against `MeasureTheory.uniformOrbitMeasure m y` for measurable
functions. -/
@[to_additive lintegral_uniformVAddOrbitMeasure
/-- Lower Lebesgue integral against `MeasureTheory.uniformVAddOrbitMeasure m y` for measurable
functions. -/]
theorem lintegral_uniformOrbitMeasure (m : Measure G) (y : Quotient (MulAction.orbitRel G Ω))
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(uniformOrbitMeasure m y) = ∫⁻ g, f (g • Quotient.out y) ∂m :=
  lintegral_map hf (measurable_smul_const (Quotient.out y))

@[to_additive (attr := simp) uniformVAddOrbitMeasure_add]
theorem uniformOrbitMeasure_add (m₁ m₂ : Measure G) (y : Quotient (MulAction.orbitRel G Ω)) :
    uniformOrbitMeasure (m₁ + m₂) y = uniformOrbitMeasure m₁ y + uniformOrbitMeasure m₂ y :=
  Measure.map_add m₁ m₂ (measurable_smul_const (Quotient.out y))

@[to_additive (attr := simp) uniformVAddOrbitMeasure_smul]
theorem uniformOrbitMeasure_smul (c : ℝ≥0∞) (m : Measure G)
    (y : Quotient (MulAction.orbitRel G Ω)) :
    uniformOrbitMeasure (c • m) y = c • uniformOrbitMeasure m y :=
  Measure.map_smul c (measurable_smul_const (Quotient.out y)).aemeasurable

section RightInvariant

variable [MeasurableMul G]

/-- **Representative independence**: when `m` is right-invariant and right translations on `G` are
measurable, `uniformOrbitMeasure m y` equals `Measure.map (fun g ↦ g • x) m` for every
representative `x` of the orbit `y`. -/
@[to_additive uniformVAddOrbitMeasure_eq_map
/-- **Representative independence**: when `m` is right-invariant and right additions on `G` are
measurable, `uniformVAddOrbitMeasure m y` equals `Measure.map (fun g ↦ g +ᵥ x) m` for every
representative `x` of the additive orbit `y`. -/]
theorem uniformOrbitMeasure_eq_map (m : Measure G) [m.IsMulRightInvariant]
    {x : Ω} {y : Quotient (MulAction.orbitRel G Ω)} (hxy : Quotient.mk'' x = y) :
    uniformOrbitMeasure m y = Measure.map (fun g ↦ g • x) m := by
  have horb : Quotient.out y ∈ MulAction.orbit G x := by
    rw [← MulAction.orbitRel_apply, ← Quotient.eq'']
    simpa [Quotient.out_eq] using hxy.symm
  rcases horb with ⟨h, hh⟩
  rw [uniformOrbitMeasure_def, ← hh]
  have hcomp : (fun g ↦ g • (h • x)) = (fun g' ↦ g' • x) ∘ (· * h) := by
    ext g
    simp [mul_smul]
  rw [hcomp, ← Measure.map_map (measurable_smul_const x) (measurable_mul_const h),
    map_mul_right_eq_self m h]

/-- Evaluation of `uniformOrbitMeasure m` on `Quotient.mk'' x` under right-invariance of `m`. -/
@[to_additive uniformVAddOrbitMeasure_mk
/-- Evaluation of `uniformVAddOrbitMeasure m` on `Quotient.mk'' x` under right-invariance of
`m`. -/]
theorem uniformOrbitMeasure_mk (m : Measure G) [m.IsMulRightInvariant] (x : Ω) :
    uniformOrbitMeasure m (Quotient.mk'' x) = Measure.map (fun g ↦ g • x) m :=
  uniformOrbitMeasure_eq_map m rfl

/-- Set evaluation of `uniformOrbitMeasure m (Quotient.mk'' x)` under right-invariance of `m`. -/
@[to_additive uniformVAddOrbitMeasure_mk_apply
/-- Set evaluation of `uniformVAddOrbitMeasure m (Quotient.mk'' x)` under right-invariance of
`m`. -/]
theorem uniformOrbitMeasure_mk_apply (m : Measure G) [m.IsMulRightInvariant] (x : Ω)
    {E : Set Ω} (hE : MeasurableSet E) :
    uniformOrbitMeasure m (Quotient.mk'' x) E = m ((fun g ↦ g • x) ⁻¹' E) := by
  rw [uniformOrbitMeasure_mk, Measure.map_apply (measurable_smul_const x) hE]

/-- Lower Lebesgue integral against `uniformOrbitMeasure m (Quotient.mk'' x)` under
right-invariance of `m`. -/
@[to_additive lintegral_uniformVAddOrbitMeasure_mk
/-- Lower Lebesgue integral against `uniformVAddOrbitMeasure m (Quotient.mk'' x)` under
right-invariance of `m`. -/]
theorem lintegral_uniformOrbitMeasure_mk (m : Measure G) [m.IsMulRightInvariant] (x : Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(uniformOrbitMeasure m (Quotient.mk'' x)) = ∫⁻ g, f (g • x) ∂m := by
  rw [uniformOrbitMeasure_mk, lintegral_map hf (measurable_smul_const x)]

end RightInvariant

section LeftInvariant

variable [MeasurableMul G]

/-- When `m` is left-invariant (with measurable translations), every orbit pushforward
`uniformOrbitMeasure m y` is `G`-invariant. -/
@[to_additive vaddInvariantMeasure_uniformVAddOrbitMeasure
/-- When `m` is left-invariant (with measurable translations), every additive orbit pushforward
`uniformVAddOrbitMeasure m y` is `G`-invariant. -/]
instance smulInvariantMeasure_uniformOrbitMeasure (m : Measure G) [m.IsMulLeftInvariant]
    (y : Quotient (MulAction.orbitRel G Ω)) :
    SMulInvariantMeasure G Ω (uniformOrbitMeasure m y) where
  measure_preimage_smul c E hE := by
    rw [uniformOrbitMeasure_apply m y (hE.preimage (measurable_const_smul c)),
      uniformOrbitMeasure_apply m y hE]
    have hpre : (fun g ↦ g • Quotient.out y) ⁻¹' ((c • ·) ⁻¹' E) =
        (c * ·) ⁻¹' ((fun g ↦ g • Quotient.out y) ⁻¹' E) := by
      ext g
      simp [mul_smul]
    rw [hpre, measure_preimage_mul]

end LeftInvariant

end MeasurableOrbit

end OrbitMeasure

/-! ### Measurability of the orbit kernel and the uniform embedding measure -/

section UniformEmbeddingDef

section KernelMeasurability

variable {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction G Ω]
  [MeasurableMul G] [MeasurableSMul₂ G Ω]

/-- For an `SFinite` right-invariant measure `m` and jointly measurable group action, the
evaluation map `y ↦ uniformOrbitMeasure m y E` is measurable on the quotient measurable space for
every measurable set `E : Set Ω`. -/
@[to_additive (attr := fun_prop) measurable_uniformVAddOrbitMeasure_apply
/-- For an `SFinite` right-invariant measure `m` and jointly measurable additive action, the
evaluation map `y ↦ uniformVAddOrbitMeasure m y E` is measurable on the quotient measurable space
for every measurable set `E : Set Ω`. -/]
theorem measurable_uniformOrbitMeasure_apply (m : Measure G) [m.IsMulRightInvariant] [SFinite m]
    {E : Set Ω} (hE : MeasurableSet E) :
    Measurable (fun y : Quotient (MulAction.orbitRel G Ω) ↦ uniformOrbitMeasure m y E) := by
  rw [measurable_from_quotient]
  have hfn : (fun x : Ω ↦ uniformOrbitMeasure m (Quotient.mk'' x) E) =
      fun x : Ω ↦ m ((fun g : G ↦ (g, x)) ⁻¹' ((fun p : G × Ω ↦ p.1 • p.2) ⁻¹' E)) := by
    ext x
    rw [uniformOrbitMeasure_mk_apply m x hE]
    rfl
  change Measurable (fun x : Ω ↦ uniformOrbitMeasure m (Quotient.mk'' x) E)
  rw [hfn]
  exact measurable_measure_prodMk_right (hE.preimage measurable_smul)

/-- For an `SFinite` right-invariant measure `m` and jointly measurable group action, the orbit
pushforward kernel `uniformOrbitMeasure m : Quotient (MulAction.orbitRel G Ω) → Measure Ω` is
measurable. -/
@[to_additive (attr := fun_prop) measurable_uniformVAddOrbitMeasure
/-- For an `SFinite` right-invariant measure `m` and jointly measurable additive action, the orbit
pushforward kernel `uniformVAddOrbitMeasure m : Quotient (AddAction.orbitRel G Ω) → Measure Ω` is
measurable. -/]
theorem measurable_uniformOrbitMeasure (m : Measure G) [m.IsMulRightInvariant] [SFinite m] :
    Measurable (uniformOrbitMeasure m : Quotient (MulAction.orbitRel G Ω) → Measure Ω) :=
  Measure.measurable_of_measurable_coe _ fun _ hE ↦
    measurable_uniformOrbitMeasure_apply m hE

/-- For an `SFinite` right-invariant measure `m`, jointly measurable group action, and measurable
`f : Ω → ℝ≥0∞`, the fiberwise integral `y ↦ ∫⁻ x, f x ∂(uniformOrbitMeasure m y)` is measurable
on the quotient measurable space. -/
@[to_additive (attr := fun_prop) measurable_lintegral_uniformVAddOrbitMeasure
/-- For an `SFinite` right-invariant measure `m`, jointly measurable additive action, and measurable
`f : Ω → ℝ≥0∞`, the fiberwise integral `y ↦ ∫⁻ x, f x ∂(uniformVAddOrbitMeasure m y)` is
measurable on the quotient measurable space. -/]
theorem measurable_lintegral_uniformOrbitMeasure (m : Measure G) [m.IsMulRightInvariant]
    [SFinite m] {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun y : Quotient (MulAction.orbitRel G Ω) ↦
      ∫⁻ x, f x ∂(uniformOrbitMeasure m y)) :=
  (Measure.measurable_lintegral hf).comp (measurable_uniformOrbitMeasure m)

end KernelMeasurability

section EmbeddingBasic

variable {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction G Ω]
  {mQ : MeasurableSpace (Quotient (MulAction.orbitRel G Ω))}

/-- The **uniform embedding** $m \ltimes \nu_Q$ of an orbit-space measure
`νQ : Measure (Quotient (MulAction.orbitRel G Ω))` along `m : Measure G`, defined as the Giry monad
bind `νQ.bind (uniformOrbitMeasure m)`. -/
@[expose, to_additive uniformVAddEmbedding
/-- The **uniform embedding** $m \ltimes \nu_Q$ of an additive orbit-space measure
`νQ : Measure (Quotient (AddAction.orbitRel G Ω))` along `m : Measure G`, defined as
`νQ.bind (uniformVAddOrbitMeasure m)`. -/]
def uniformEmbedding (m : Measure G)
    (νQ : Measure (Quotient (MulAction.orbitRel G Ω))) : Measure Ω :=
  Measure.bind νQ (uniformOrbitMeasure m)

/-- Definitional equation for `MeasureTheory.uniformEmbedding`. -/
@[to_additive uniformVAddEmbedding_def
/-- Definitional equation for `MeasureTheory.uniformVAddEmbedding`. -/]
theorem uniformEmbedding_def (m : Measure G)
    (νQ : Measure (Quotient (MulAction.orbitRel G Ω))) :
    uniformEmbedding m νQ = Measure.bind νQ (uniformOrbitMeasure m) :=
  rfl

@[to_additive (attr := simp) uniformVAddEmbedding_zero_right]
theorem uniformEmbedding_zero_right (m : Measure G) :
    uniformEmbedding m (0 : Measure (Quotient (MulAction.orbitRel G Ω))) = 0 := by
  simp [uniformEmbedding_def]

@[to_additive (attr := simp) uniformVAddEmbedding_zero_left]
theorem uniformEmbedding_zero_left (νQ : Measure (Quotient (MulAction.orbitRel G Ω))) :
    uniformEmbedding (0 : Measure G) νQ = 0 := by
  rw [uniformEmbedding_def]
  have h0 : (uniformOrbitMeasure (0 : Measure G) :
      Quotient (MulAction.orbitRel G Ω) → Measure Ω) = 0 := by
    ext1 y
    simp
  rw [h0, Measure.bind_zero_right]

/-- Evaluation of `uniformEmbedding m νQ` on measurable sets whenever the orbit kernel is
`AEMeasurable` with respect to `νQ` (for any measurable structure `mQ` on the quotient). -/
@[to_additive uniformVAddEmbedding_apply_of_aemeasurable
/-- Evaluation of `uniformVAddEmbedding m νQ` on measurable sets whenever the orbit kernel is
`AEMeasurable` with respect to `νQ`. -/]
theorem uniformEmbedding_apply_of_aemeasurable (m : Measure G)
    {νQ : Measure (Quotient (MulAction.orbitRel G Ω))}
    (hm : AEMeasurable (uniformOrbitMeasure m) νQ) {E : Set Ω} (hE : MeasurableSet E) :
    uniformEmbedding m νQ E = ∫⁻ y, uniformOrbitMeasure m y E ∂νQ :=
  Measure.bind_apply hE hm

/-- Disintegration of lower Lebesgue integrals against `uniformEmbedding m νQ` when the orbit
kernel is `AEMeasurable` with respect to `νQ`. -/
@[to_additive lintegral_uniformVAddEmbedding_of_aemeasurable
/-- Disintegration of lower Lebesgue integrals against `uniformVAddEmbedding m νQ` when the orbit
kernel is `AEMeasurable` with respect to `νQ`. -/]
theorem lintegral_uniformEmbedding_of_aemeasurable (m : Measure G)
    {νQ : Measure (Quotient (MulAction.orbitRel G Ω))}
    (hm : AEMeasurable (uniformOrbitMeasure m) νQ) {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f (uniformEmbedding m νQ)) :
    ∫⁻ x, f x ∂(uniformEmbedding m νQ) = ∫⁻ y, ∫⁻ x, f x ∂(uniformOrbitMeasure m y) ∂νQ :=
  Measure.lintegral_bind hm hf

end EmbeddingBasic

section EmbeddingQuotient

variable {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction G Ω]
  [MeasurableMul G] [MeasurableSMul₂ G Ω]

/-- Evaluation of `MeasureTheory.uniformEmbedding m νQ` on any measurable set `E : Set Ω`. -/
@[to_additive (attr := simp, grind =) uniformVAddEmbedding_apply
/-- Evaluation of `MeasureTheory.uniformVAddEmbedding m νQ` on any measurable set `E : Set Ω`. -/]
theorem uniformEmbedding_apply (m : Measure G) [m.IsMulRightInvariant] [SFinite m]
    (νQ : Measure (Quotient (MulAction.orbitRel G Ω))) {E : Set Ω} (hE : MeasurableSet E) :
    uniformEmbedding m νQ E = ∫⁻ y, uniformOrbitMeasure m y E ∂νQ :=
  uniformEmbedding_apply_of_aemeasurable m (measurable_uniformOrbitMeasure m).aemeasurable hE

/-- Disintegration of lower Lebesgue integrals against `MeasureTheory.uniformEmbedding m νQ` for
`AEMeasurable` integrands. -/
@[to_additive lintegral_uniformVAddEmbedding₀
/-- Disintegration of lower Lebesgue integrals against `MeasureTheory.uniformVAddEmbedding m νQ`
for `AEMeasurable` integrands. -/]
theorem lintegral_uniformEmbedding₀ (m : Measure G) [m.IsMulRightInvariant] [SFinite m]
    (νQ : Measure (Quotient (MulAction.orbitRel G Ω))) {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f (uniformEmbedding m νQ)) :
    ∫⁻ x, f x ∂(uniformEmbedding m νQ) = ∫⁻ y, ∫⁻ x, f x ∂(uniformOrbitMeasure m y) ∂νQ :=
  lintegral_uniformEmbedding_of_aemeasurable m (measurable_uniformOrbitMeasure m).aemeasurable hf

/-- Disintegration of lower Lebesgue integrals against `MeasureTheory.uniformEmbedding m νQ` for
measurable integrands. -/
@[to_additive lintegral_uniformVAddEmbedding
/-- Disintegration of lower Lebesgue integrals against `MeasureTheory.uniformVAddEmbedding m νQ`
for measurable integrands. -/]
theorem lintegral_uniformEmbedding (m : Measure G) [m.IsMulRightInvariant] [SFinite m]
    (νQ : Measure (Quotient (MulAction.orbitRel G Ω))) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(uniformEmbedding m νQ) = ∫⁻ y, ∫⁻ x, f x ∂(uniformOrbitMeasure m y) ∂νQ :=
  lintegral_uniformEmbedding₀ m νQ hf.aemeasurable

@[to_additive (attr := simp) uniformVAddEmbedding_dirac]
theorem uniformEmbedding_dirac (m : Measure G) [m.IsMulRightInvariant] [SFinite m]
    (y : Quotient (MulAction.orbitRel G Ω)) :
    uniformEmbedding m (Measure.dirac y) = uniformOrbitMeasure m y :=
  Measure.dirac_bind (measurable_uniformOrbitMeasure m) y

@[to_additive (attr := simp) uniformVAddEmbedding_smul]
theorem uniformEmbedding_smul (m : Measure G) [m.IsMulRightInvariant] [SFinite m] (c : ℝ≥0∞)
    (νQ : Measure (Quotient (MulAction.orbitRel G Ω))) :
    uniformEmbedding m (c • νQ) = c • uniformEmbedding m νQ :=
  Measure.bind_smul c νQ (measurable_uniformOrbitMeasure m).aemeasurable

@[to_additive (attr := simp) uniformVAddEmbedding_add]
theorem uniformEmbedding_add (m : Measure G) [m.IsMulRightInvariant] [SFinite m]
    (νQ₁ νQ₂ : Measure (Quotient (MulAction.orbitRel G Ω))) :
    uniformEmbedding m (νQ₁ + νQ₂) = uniformEmbedding m νQ₁ + uniformEmbedding m νQ₂ := by
  ext E hE
  simp [hE, lintegral_add_measure]

/-- When `m` is left-invariant (as well as right-invariant and `SFinite`), the uniform embedding
`uniformEmbedding m νQ` is `G`-invariant on `Ω`. -/
@[to_additive vaddInvariantMeasure_uniformVAddEmbedding
/-- When `m` is left-invariant (as well as right-invariant and `SFinite`), the uniform embedding
`uniformVAddEmbedding m νQ` is `G`-invariant on `Ω`. -/]
instance smulInvariantMeasure_uniformEmbedding (m : Measure G) [m.IsMulLeftInvariant]
    [m.IsMulRightInvariant] [SFinite m] (νQ : Measure (Quotient (MulAction.orbitRel G Ω))) :
    SMulInvariantMeasure G Ω (uniformEmbedding m νQ) where
  measure_preimage_smul c E hE := by
    rw [uniformEmbedding_apply m νQ (hE.preimage (measurable_const_smul c)),
      uniformEmbedding_apply m νQ hE]
    refine lintegral_congr fun y ↦ ?_
    exact SMulInvariantMeasure.measure_preimage_smul c hE

end EmbeddingQuotient

end UniformEmbeddingDef

/-! ### Product Haar-action invariance and orbit-law uniqueness -/

section PushforwardTheorem

variable {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction G Ω]
  [MeasurableMul G] [MeasurableSMul₂ G Ω]

/-- **Borel-quotient compatibility for the uniform embedding**: for any measurable space `mQ` on
the orbit quotient `Quotient (MulAction.orbitRel G Ω)` such that `Quotient.mk''` is `mQ`-measurable
and each `y ↦ uniformOrbitMeasure m y E` is `mQ`-measurable, the action pushforward of `m.prod ν`
equals the uniform embedding of `@Measure.map _ _ _ mQ Quotient.mk'' ν`. -/
@[to_additive map_vadd_prod_eq_uniformVAddEmbedding_of_measurableSpace
/-- **Borel-quotient compatibility for the additive uniform embedding**: for any measurable space
`mQ` on `Quotient (AddAction.orbitRel G Ω)` making `Quotient.mk''` and every
`y ↦ uniformVAddOrbitMeasure m y E` measurable, the action pushforward of `m.prod ν` equals
`uniformVAddEmbedding m (@Measure.map _ _ _ mQ Quotient.mk'' ν)`. -/]
theorem map_smul_prod_eq_uniformEmbedding_of_measurableSpace
    (m : Measure G) [m.IsMulRightInvariant] [SFinite m] (ν : Measure Ω) [SFinite ν]
    (mQ : MeasurableSpace (Quotient (MulAction.orbitRel G Ω)))
    (hmQ : @Measurable Ω (Quotient (MulAction.orbitRel G Ω)) _ mQ Quotient.mk'')
    (hmU : ∀ ⦃E : Set Ω⦄, MeasurableSet E →
      @Measurable (Quotient (MulAction.orbitRel G Ω)) ℝ≥0∞ mQ _
        (fun y ↦ uniformOrbitMeasure m y E)) :
    Measure.map (fun p : G × Ω ↦ p.1 • p.2) (m.prod ν) =
      uniformEmbedding m
        (@Measure.map Ω (Quotient (MulAction.orbitRel G Ω)) _ mQ Quotient.mk'' ν) := by
  have hkern : @Measurable (Quotient (MulAction.orbitRel G Ω)) (Measure Ω) mQ _
      (uniformOrbitMeasure m) :=
    Measure.measurable_of_measurable_coe (mβ := mQ) (uniformOrbitMeasure m) fun _ hE ↦ hmU hE
  ext E hE
  have hsmul : Measurable (fun p : G × Ω ↦ p.1 • p.2) := measurable_fst.smul measurable_snd
  rw [Measure.map_apply hsmul hE, Measure.prod_apply_symm (hE.preimage hsmul),
    uniformEmbedding_apply_of_aemeasurable m hkern.aemeasurable hE,
    @lintegral_map _ _ _ mQ _ _ _ (hmU hE) hmQ]
  refine lintegral_congr fun x ↦ ?_
  rw [uniformOrbitMeasure_mk_apply m x hE]
  rfl

/-- **Product Haar-action invariance theorem**: for a right-invariant `SFinite` measure `m` on `G`
and any `SFinite` measure `ν` on `Ω`, pushing forward `m.prod ν` along the action map
`(g, x) ↦ g • x` yields the uniform embedding of the quotient pushforward
`Measure.map Quotient.mk'' ν`. -/
@[to_additive map_vadd_prod_eq_uniformVAddEmbedding
/-- **Product Haar-action invariance theorem**: for a right-invariant `SFinite` measure `m` on `G`
and any `SFinite` measure `ν` on `Ω`, pushing forward `m.prod ν` along `(g, x) ↦ g +ᵥ x` yields
the uniform embedding of `Measure.map Quotient.mk'' ν`. -/]
theorem map_smul_prod_eq_uniformEmbedding
    (m : Measure G) [m.IsMulRightInvariant] [SFinite m] (ν : Measure Ω) [SFinite ν] :
    Measure.map (fun p : G × Ω ↦ p.1 • p.2) (m.prod ν) =
      uniformEmbedding m (Measure.map Quotient.mk'' ν) :=
  map_smul_prod_eq_uniformEmbedding_of_measurableSpace m ν Quotient.instMeasurableSpace
    measurable_quotient_mk'' fun _ hE ↦ measurable_uniformOrbitMeasure_apply m hE

/-- **Orbit-law uniqueness**: if two `SFinite` measures `ν₁, ν₂` on `Ω` induce the same
pushforward law on the orbit space `Quotient (MulAction.orbitRel G Ω)`, then for any
right-invariant `SFinite` measure `m` on `G`, the action pushforwards of `m.prod ν₁` and
`m.prod ν₂` coincide. -/
@[to_additive map_vadd_prod_eq_of_map_quotient_eq
/-- **Orbit-law uniqueness**: if two `SFinite` measures `ν₁, ν₂` on `Ω` induce the same
pushforward law on `Quotient (AddAction.orbitRel G Ω)`, then for any right-invariant `SFinite`
measure `m` on `G`, the action pushforwards of `m.prod ν₁` and `m.prod ν₂` coincide. -/]
theorem map_smul_prod_eq_of_map_quotient_eq
    (m : Measure G) [m.IsMulRightInvariant] [SFinite m]
    {ν₁ ν₂ : Measure Ω} [SFinite ν₁] [SFinite ν₂]
    (h : Measure.map (Quotient.mk'' : Ω → Quotient (MulAction.orbitRel G Ω)) ν₁ =
      Measure.map Quotient.mk'' ν₂) :
    Measure.map (fun p : G × Ω ↦ p.1 • p.2) (m.prod ν₁) =
      Measure.map (fun p : G × Ω ↦ p.1 • p.2) (m.prod ν₂) := by
  rw [map_smul_prod_eq_uniformEmbedding m ν₁, map_smul_prod_eq_uniformEmbedding m ν₂, h]

end PushforwardTheorem

/-! ### Positive and negative witnesses on `ℝ` and `ℝ × ℝ` -/

section Witnesses

/-- The horizontal translation action `(t, (x, y)) ↦ (t + x, y)` of `(ℝ, +)` on `ℝ × ℝ`. -/
@[expose, instance_reducible]
def realFstAddAction : AddAction ℝ (ℝ × ℝ) where
  vadd t p := (t + p.1, p.2)
  zero_vadd p := by
    change (0 + p.1, p.2) = p
    simp
  add_vadd s t p := by
    change (s + t + p.1, p.2) = (s + (t + p.1), p.2)
    simp [add_assoc]

@[simp]
theorem realFstAddAction_vadd (t : ℝ) (p : ℝ × ℝ) :
    realFstAddAction.vadd t p = (t + p.1, p.2) :=
  rfl

/-- Joint measurability of `MeasureTheory.realFstAddAction`. -/
theorem measurableVAdd₂_realFstAddAction :
    @MeasurableVAdd₂ ℝ (ℝ × ℝ) realFstAddAction.toVAdd _ _ := by
  refine @MeasurableVAdd₂.mk ℝ (ℝ × ℝ) realFstAddAction.toVAdd _ _ ?_
  change Measurable fun p : ℝ × (ℝ × ℝ) ↦ (p.1 + p.2.1, p.2.2)
  exact (measurable_fst.add (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)

/-- For `(ℝ, +)` acting horizontally on `ℝ × ℝ` with Lebesgue measure `volume`, the orbit
pushforward at any point `(x, y)` equals `volume.prod (Measure.dirac y)` (independently of `x`). -/
theorem uniformVAddOrbitMeasure_realFstAddAction (x y : ℝ) :
    @uniformVAddOrbitMeasure ℝ (ℝ × ℝ) _ _ _ realFstAddAction (volume : Measure ℝ)
        (@Quotient.mk'' _ (@AddAction.orbitRel ℝ (ℝ × ℝ) _ realFstAddAction) (x, y)) =
      (volume : Measure ℝ).prod (Measure.dirac y) := by
  have hm := measurableVAdd₂_realFstAddAction
  have hmv : @MeasurableVAdd ℝ (ℝ × ℝ) realFstAddAction.toVAdd _ _ :=
    @MeasurableVAdd₂.toMeasurableVAdd ℝ (ℝ × ℝ) _ realFstAddAction.toVAdd _ hm
  rw [@uniformVAddOrbitMeasure_mk ℝ (ℝ × ℝ) _ _ _ realFstAddAction hmv _ (volume : Measure ℝ) _
    (x, y)]
  change Measure.map (fun t : ℝ ↦ realFstAddAction.vadd t (x, y)) (volume : Measure ℝ) = _
  have hfun : (fun t : ℝ ↦ realFstAddAction.vadd t (x, y)) = (fun z : ℝ ↦ (z, y)) ∘ (· + x) := by
    ext t <;> simp
  have hmeas_pair : Measurable (fun z : ℝ ↦ (z, y)) := measurable_id.prodMk measurable_const
  rw [hfun, ← Measure.map_map hmeas_pair (measurable_add_const x),
    map_add_right_eq_self (volume : Measure ℝ) x]
  ext E hE
  rw [Measure.map_apply hmeas_pair hE, Measure.prod_apply_symm hE,
    lintegral_dirac' _ (measurable_measure_prodMk_right hE)]

/-- For `(ℝ, +)` acting horizontally on `ℝ × ℝ` and any `SFinite` measure `ν` on `ℝ × ℝ`, the
action pushforward of `volume.prod ν` equals both the uniform embedding of the quotient pushforward
and `volume.prod (Measure.map Prod.snd ν)`. -/
theorem map_add_fst_prod_volume_eq (ν : Measure (ℝ × ℝ)) [SFinite ν] :
    Measure.map (fun p : ℝ × (ℝ × ℝ) ↦ (p.1 + p.2.1, p.2.2)) ((volume : Measure ℝ).prod ν) =
        @uniformVAddEmbedding ℝ (ℝ × ℝ) _ _ _ realFstAddAction
          (@Quotient.instMeasurableSpace _ (@AddAction.orbitRel ℝ (ℝ × ℝ) _ realFstAddAction) _)
          (volume : Measure ℝ)
          (@Measure.map _ _ _
            (@Quotient.instMeasurableSpace _ (@AddAction.orbitRel ℝ (ℝ × ℝ) _ realFstAddAction) _)
            Quotient.mk'' ν) ∧
      Measure.map (fun p : ℝ × (ℝ × ℝ) ↦ (p.1 + p.2.1, p.2.2)) ((volume : Measure ℝ).prod ν) =
        (volume : Measure ℝ).prod (Measure.map Prod.snd ν) := by
  have hm := measurableVAdd₂_realFstAddAction
  have h1 : Measure.map (fun p : ℝ × (ℝ × ℝ) ↦ (p.1 + p.2.1, p.2.2))
      ((volume : Measure ℝ).prod ν) =
      @uniformVAddEmbedding ℝ (ℝ × ℝ) _ _ _ realFstAddAction
        (@Quotient.instMeasurableSpace _ (@AddAction.orbitRel ℝ (ℝ × ℝ) _ realFstAddAction) _)
        (volume : Measure ℝ)
        (@Measure.map _ _ _
          (@Quotient.instMeasurableSpace _ (@AddAction.orbitRel ℝ (ℝ × ℝ) _ realFstAddAction) _)
          Quotient.mk'' ν) :=
    @map_vadd_prod_eq_uniformVAddEmbedding ℝ (ℝ × ℝ) _ _ _ realFstAddAction _ hm
      (volume : Measure ℝ) _ _ ν _
  refine ⟨h1, ?_⟩
  rw [h1]
  ext E hE
  let mQ := @Quotient.instMeasurableSpace (ℝ × ℝ)
    (@AddAction.orbitRel ℝ (ℝ × ℝ) _ realFstAddAction) _
  have hm_mk : @Measurable (ℝ × ℝ) (Quotient (@AddAction.orbitRel ℝ (ℝ × ℝ) _ realFstAddAction))
      _ mQ Quotient.mk'' :=
    @measurable_quotient_mk'' (ℝ × ℝ) _ (@AddAction.orbitRel ℝ (ℝ × ℝ) _ realFstAddAction)
  rw [@uniformVAddEmbedding_apply ℝ (ℝ × ℝ) _ _ _ realFstAddAction _ hm (volume : Measure ℝ) _ _
      _ E hE,
    @lintegral_map _ _ _ mQ _ _ _
      (@measurable_uniformVAddOrbitMeasure_apply ℝ (ℝ × ℝ) _ _ _ realFstAddAction _ hm
        (volume : Measure ℝ) _ _ E hE)
      hm_mk,
    Measure.prod_apply_symm hE, lintegral_map (measurable_measure_prodMk_right hE) measurable_snd]
  refine lintegral_congr fun p ↦ ?_
  have horb := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ E)
    (uniformVAddOrbitMeasure_realFstAddAction p.1 p.2)
  rw [horb, Measure.prod_apply_symm hE, lintegral_dirac' _ (measurable_measure_prodMk_right hE)]

/-- Positive nontrivial witness on `ℝ × ℝ`: under the horizontal translation action of `(ℝ, +)` and
`ν = (Measure.dirac 0).prod volume`, pushing forward `volume.prod ν` agrees with the uniform
embedding and recovers the two-dimensional Lebesgue measure `volume` on `ℝ × ℝ`. -/
theorem exists_uniformVAddEmbedding_prod_real :
    ∃ (act : AddAction ℝ (ℝ × ℝ)) (ν : Measure (ℝ × ℝ)),
      Nontrivial (ℝ × ℝ) ∧ SFinite ν ∧
        Measure.map (fun p : ℝ × (ℝ × ℝ) ↦ act.vadd p.1 p.2) ((volume : Measure ℝ).prod ν) =
          @uniformVAddEmbedding ℝ (ℝ × ℝ) _ _ _ act
            (@Quotient.instMeasurableSpace _ (@AddAction.orbitRel ℝ (ℝ × ℝ) _ act) _)
            (volume : Measure ℝ)
            (@Measure.map _ _ _
              (@Quotient.instMeasurableSpace _ (@AddAction.orbitRel ℝ (ℝ × ℝ) _ act) _)
              Quotient.mk'' ν) ∧
        Measure.map (fun p : ℝ × (ℝ × ℝ) ↦ act.vadd p.1 p.2) ((volume : Measure ℝ).prod ν) =
          (volume : Measure (ℝ × ℝ)) := by
  let ν : Measure (ℝ × ℝ) := (Measure.dirac (0 : ℝ)).prod (volume : Measure ℝ)
  have h := map_add_fst_prod_volume_eq ν
  refine ⟨realFstAddAction, ν, inferInstance, inferInstance, h.1, ?_⟩
  simpa [ν, Measure.volume_eq_prod] using h.2

/-- The exponentially weighted Lebesgue measure
`volume.withDensity (fun t ↦ ENNReal.ofReal (Real.exp t))` on `ℝ`, used as a non-right-invariant
witness. -/
@[expose]
def expDensityMeasure : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (Real.exp t))

/-- Definitional equation for `MeasureTheory.expDensityMeasure`. -/
theorem expDensityMeasure_def :
    expDensityMeasure = (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (Real.exp t)) :=
  rfl

@[simp, grind =]
theorem expDensityMeasure_apply (E : Set ℝ) :
    expDensityMeasure E = ∫⁻ t in E, ENNReal.ofReal (Real.exp t) ∂volume :=
  withDensity_apply' _ E

private lemma expDensityMeasure_Icc_zero_one_pos :
    0 < expDensityMeasure (Icc (0 : ℝ) 1) := by
  rw [expDensityMeasure_apply]
  have hle : (1 : ℝ≥0∞) ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp t) ∂volume := by
    calc
      (1 : ℝ≥0∞) = (volume : Measure ℝ) (Icc (0 : ℝ) 1) := by simp
      _ = ∫⁻ _ in Icc (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume := by rw [setLIntegral_one]
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp t) ∂volume := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
        have hexp : (1 : ℝ) ≤ Real.exp t := by simpa using Real.exp_le_exp.mpr ht.1
        simpa using ENNReal.ofReal_le_ofReal hexp
  exact lt_of_lt_of_le zero_lt_one hle

private lemma expDensityMeasure_Icc_zero_one_lt_top :
    expDensityMeasure (Icc (0 : ℝ) 1) < ⊤ := by
  rw [expDensityMeasure_apply]
  have hle : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp t) ∂volume ≤
      ENNReal.ofReal (Real.exp 1) := by
    calc
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp t) ∂volume
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp 1) ∂volume := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ht.2)
      _ = ENNReal.ofReal (Real.exp 1) := by simp
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

private lemma map_add_one_expDensityMeasure_Icc :
    Measure.map (fun t : ℝ ↦ t +ᵥ (1 : ℝ)) expDensityMeasure (Icc (0 : ℝ) 1) =
      ENNReal.ofReal (Real.exp (-1)) * expDensityMeasure (Icc (0 : ℝ) 1) := by
  rw [Measure.map_apply (measurable_vadd_const (1 : ℝ)) measurableSet_Icc]
  have hpre : (fun t : ℝ ↦ t +ᵥ (1 : ℝ)) ⁻¹' Icc (0 : ℝ) 1 = (· + (1 : ℝ)) ⁻¹' Icc (0 : ℝ) 1 := rfl
  rw [hpre, expDensityMeasure_apply,
    ← lintegral_indicator (measurableSet_Icc.preimage (measurable_add_const (1 : ℝ)))]
  have hind : ((· + (1 : ℝ)) ⁻¹' Icc (0 : ℝ) 1).indicator (fun t ↦ ENNReal.ofReal (Real.exp t)) =
      fun t ↦ (Icc (0 : ℝ) 1).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-1)) *
        ENNReal.ofReal (Real.exp s)) (t + 1) := by
    ext t
    by_cases ht : t + 1 ∈ Icc (0 : ℝ) 1
    · have hexp : Real.exp t = Real.exp (-1) * Real.exp (t + 1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simp only [mem_preimage, ht, indicator_of_mem, hexp]
      rw [ENNReal.ofReal_mul (Real.exp_pos (-1)).le]
    · simp only [mem_preimage, ht, not_false_eq_true, indicator_of_notMem]
  rw [hind, lintegral_add_right_eq_self _ (1 : ℝ), lintegral_indicator measurableSet_Icc,
    lintegral_const_mul (ENNReal.ofReal (Real.exp (-1)))
      (f := fun s ↦ ENNReal.ofReal (Real.exp s))
      (ENNReal.continuous_ofReal.measurable.comp Real.continuous_exp.measurable),
    expDensityMeasure_apply]

/-- **Sharpness witness**: on `(ℝ, +)` acting on `ℝ`, the orbit pushforwards of
`expDensityMeasure` at representatives `0` and `1` in the same orbit are distinct. -/
theorem map_add_one_expDensityMeasure_ne :
    (Quotient.mk'' (0 : ℝ) : Quotient (AddAction.orbitRel ℝ ℝ)) = Quotient.mk'' (1 : ℝ) ∧
      Measure.map (fun t : ℝ ↦ t +ᵥ (1 : ℝ)) expDensityMeasure ≠
        Measure.map (fun t : ℝ ↦ t +ᵥ (0 : ℝ)) expDensityMeasure := by
  refine ⟨Quotient.sound ⟨-1, by simp⟩, fun heq ↦ ?_⟩
  have hval := congrArg (fun μ : Measure ℝ ↦ μ (Icc (0 : ℝ) 1)) heq
  have h0 : Measure.map (fun t : ℝ ↦ t +ᵥ (0 : ℝ)) expDensityMeasure (Icc (0 : ℝ) 1) =
      expDensityMeasure (Icc (0 : ℝ) 1) := by
    simp
  rw [map_add_one_expDensityMeasure_Icc, h0] at hval
  have hc : ENNReal.ofReal (Real.exp (-1)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hlt : ENNReal.ofReal (Real.exp (-1)) * expDensityMeasure (Icc (0 : ℝ) 1) <
      expDensityMeasure (Icc (0 : ℝ) 1) := by
    conv_rhs => rw [← one_mul (expDensityMeasure (Icc (0 : ℝ) 1))]
    rw [mul_comm, mul_comm (1 : ℝ≥0∞)]
    exact ENNReal.mul_lt_mul_right expDensityMeasure_Icc_zero_one_pos.ne'
      expDensityMeasure_Icc_zero_one_lt_top.ne hc
  exact hlt.ne hval

/-- The weighted measure `expDensityMeasure` on `(ℝ, +)` is not right-invariant. -/
theorem not_isAddRightInvariant_expDensityMeasure :
    ¬ expDensityMeasure.IsAddRightInvariant := by
  intro hinv
  have h0 : Measure.map (fun t : ℝ ↦ t +ᵥ (0 : ℝ)) expDensityMeasure = expDensityMeasure := by
    simp
  have h1 : Measure.map (fun t : ℝ ↦ t +ᵥ (1 : ℝ)) expDensityMeasure = expDensityMeasure :=
    map_add_right_eq_self expDensityMeasure 1
  exact map_add_one_expDensityMeasure_ne.2 (h1.trans h0.symm)

/-- Representative independence fails for `expDensityMeasure`: there is no measure agreeing with
all orbit pushforwards `Measure.map (fun t : ℝ ↦ t +ᵥ x) expDensityMeasure` along the single
orbit of `ℝ`. -/
theorem not_uniformVAddOrbitMeasure_eq_map_expDensityMeasure :
    ¬ ∀ x : ℝ, uniformVAddOrbitMeasure expDensityMeasure (Quotient.mk'' x) =
      Measure.map (fun t : ℝ ↦ t +ᵥ x) expDensityMeasure := by
  intro h
  have h1 := h 1
  have h0 := h 0
  rw [map_add_one_expDensityMeasure_ne.1] at h0
  exact map_add_one_expDensityMeasure_ne.2 (h1.symm.trans h0)

/-- Negative witness on the nontrivial carrier `ℝ`: there exists a measure `m` on `(ℝ, +)` that
fails right-invariance and produces distinct orbit pushforwards at representatives `0` and `1` of
the same orbit. -/
theorem exists_not_isAddRightInvariant_and_orbit_map_ne :
    ∃ m : Measure ℝ, Nontrivial ℝ ∧ ¬ m.IsAddRightInvariant ∧
      (Quotient.mk'' (0 : ℝ) : Quotient (AddAction.orbitRel ℝ ℝ)) = Quotient.mk'' (1 : ℝ) ∧
      Measure.map (fun t : ℝ ↦ t +ᵥ (1 : ℝ)) m ≠
        Measure.map (fun t : ℝ ↦ t +ᵥ (0 : ℝ)) m :=
  ⟨expDensityMeasure, inferInstance, not_isAddRightInvariant_expDensityMeasure,
    map_add_one_expDensityMeasure_ne⟩

end Witnesses

end MeasureTheory
