module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Density
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Probability.HasLaw
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Distributions.Exponential.PDF

/-!
# Independent Symmetrizers of Random Variables

This module defines `PaperLib.ProbabilityTheory.IsIndepSymmetrizer` for random variables taking
values in an additive space with negation, develops its basic algebraic, distributional, and
scaling API, establishes reflection invariance of Lebesgue probability density functions under
negation, and provides concrete product-exponential witnesses.

## Main definitions

- `PaperLib.ProbabilityTheory.IsIndepSymmetrizer`: predicate asserting that `Y` is independent of
  `X` and `X + Y` has a negation-invariant distribution.

## Main results

- `PaperLib.ProbabilityTheory.isIndepSymmetrizer_def`,
  `PaperLib.ProbabilityTheory.isIndepSymmetrizer_iff`: unfolding equivalences for
  `IsIndepSymmetrizer`.
- `PaperLib.ProbabilityTheory.IsIndepSymmetrizer.indepFun`,
  `PaperLib.ProbabilityTheory.IsIndepSymmetrizer.isNegInvariant`,
  `PaperLib.ProbabilityTheory.IsIndepSymmetrizer.map_neg_add_eq`,
  `PaperLib.ProbabilityTheory.IsIndepSymmetrizer.identDistrib_neg_add`: projections, pushforward
  negation-invariance identity, and distributional symmetry `IdentDistrib (-(X + Y)) (X + Y) P P`.
- `PaperLib.ProbabilityTheory.IsIndepSymmetrizer.symm`,
  `PaperLib.ProbabilityTheory.IsIndepSymmetrizer.smul`,
  `PaperLib.ProbabilityTheory.IsIndepSymmetrizer.const_mul`: symmetry on commutative additive
  magmas and equivariance under measurable additive, negation-commuting scalar actions and left
  ring multiplication.
- `PaperLib.ProbabilityTheory.IsIndepSymmetrizer.neg_copy`,
  `PaperLib.ProbabilityTheory.IsIndepSymmetrizer.identDistrib_congr`: construction of an
  independent symmetrizer from an independent negated copy via additive measure convolution, and
  invariance across independent pairs with identical marginal distributions.
- `PaperLib.ProbabilityTheory.hasPDF_neg_of_hasPDF`,
  `PaperLib.ProbabilityTheory.pdf_neg_of_hasPDF`: preservation of `MeasureTheory.HasPDF` under
  negation on `ℝ` and the reflection formula
  `pdf (-X) P volume =ᵐ[volume] fun x ↦ pdf X P volume (-x)`.
- `PaperLib.ProbabilityTheory.isIndepSymmetrizer_prod_neg_expMeasure`,
  `PaperLib.ProbabilityTheory.not_isIndepSymmetrizer_prod_dirac_expMeasure`: concrete
  product-exponential non-vacuity witness with Lebesgue density and Dirac-shifted separation
  counterexample.

## References

- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, DOI: 10.1093/acprof:oso/9780199535255.001.0001.
- M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007,
  DOI: 10.1007/978-0-387-34675-5.
- R. E. Barlow, A. W. Marshall, and F. Proschan, *Properties of Probability Distributions with
  Monotone Hazard Rate*, Ann. Math. Statist. 34 (1963), 375–389,
  DOI: 10.1214/aoms/1177704147.
- A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and
  Shannon*, Information and Control 2 (1959), 101–112, DOI: 10.1016/s0019-9958(59)90348-1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

namespace PaperLib.ProbabilityTheory

/-! ### Definition and basic projections -/

/-- Given random variables `X` and `Y` on `(Ω, P)`, `Y` is an independent symmetrizer of `X`
if `X` and `Y` are independent under `P` and the distribution of `X + Y` is invariant under
negation (symmetric about the origin). -/
def IsIndepSymmetrizer {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [Add G] [Neg G] (X Y : Ω → G) (P : Measure Ω) : Prop :=
  IndepFun X Y P ∧ (P.map (X + Y)).IsNegInvariant

/-- Unfolding equivalence for `PaperLib.ProbabilityTheory.IsIndepSymmetrizer`. -/
theorem isIndepSymmetrizer_def {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [Add G] [Neg G] (X Y : Ω → G) (P : Measure Ω) :
    IsIndepSymmetrizer X Y P ↔ IndepFun X Y P ∧ (P.map (X + Y)).IsNegInvariant :=
  Iff.rfl

/-- Simp-normal equivalence for `PaperLib.ProbabilityTheory.IsIndepSymmetrizer`. -/
@[simp, grind =]
theorem isIndepSymmetrizer_iff {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [Add G] [Neg G] (X Y : Ω → G) (P : Measure Ω) :
    IsIndepSymmetrizer X Y P ↔ IndepFun X Y P ∧ (P.map (X + Y)).IsNegInvariant :=
  Iff.rfl

/-- The independence component of `PaperLib.ProbabilityTheory.IsIndepSymmetrizer`. -/
theorem IsIndepSymmetrizer.indepFun {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [Add G] [Neg G] {X Y : Ω → G} {P : Measure Ω} (h : IsIndepSymmetrizer X Y P) :
    IndepFun X Y P :=
  h.1

/-- The negation-invariance component of `PaperLib.ProbabilityTheory.IsIndepSymmetrizer`. -/
theorem IsIndepSymmetrizer.isNegInvariant {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [Add G] [Neg G] {X Y : Ω → G} {P : Measure Ω} (h : IsIndepSymmetrizer X Y P) :
    (P.map (X + Y)).IsNegInvariant :=
  h.2

/-- Pushing the distribution of `X + Y` forward along negation leaves it unchanged when `Y` is
an independent symmetrizer of `X`. -/
theorem IsIndepSymmetrizer.map_neg_add_eq {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [Add G] [Neg G] {X Y : Ω → G} {P : Measure Ω} (h : IsIndepSymmetrizer X Y P) :
    (P.map (X + Y)).map Neg.neg = P.map (X + Y) :=
  @Measure.map_neg_eq_self G _ _ (P.map (X + Y)) h.isNegInvariant

/-- If `Y` is an independent symmetrizer of `X` and `X + Y` is `P`-a.e. measurable, then
`-(X + Y)` and `X + Y` are identically distributed under `P`. -/
theorem IsIndepSymmetrizer.identDistrib_neg_add {Ω G : Type*} [MeasurableSpace Ω]
    [MeasurableSpace G] [Add G] [Neg G] [MeasurableNeg G] {X Y : Ω → G} {P : Measure Ω}
    (h : IsIndepSymmetrizer X Y P) (hXY : AEMeasurable (X + Y) P) :
    IdentDistrib (-(X + Y)) (X + Y) P P where
  aemeasurable_fst := measurable_neg.comp_aemeasurable hXY
  aemeasurable_snd := hXY
  map_eq := by
    change P.map (Neg.neg ∘ (X + Y)) = P.map (X + Y)
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hXY,
      h.map_neg_add_eq]

/-! ### Symmetry, scaling, and convolution constructors -/

/-- Symmetry of `PaperLib.ProbabilityTheory.IsIndepSymmetrizer` on commutative additive magmas. -/
@[symm]
theorem IsIndepSymmetrizer.symm {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [AddCommMagma G] [Neg G] {X Y : Ω → G} {P : Measure Ω} (h : IsIndepSymmetrizer X Y P) :
    IsIndepSymmetrizer Y X P :=
  ⟨h.indepFun.symm, by simpa only [add_comm] using h.isNegInvariant⟩

/-- Scaling both variables by a measurable additive, negation-commuting scalar action preserves
`PaperLib.ProbabilityTheory.IsIndepSymmetrizer`. -/
theorem IsIndepSymmetrizer.smul {Ω R G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [Add G] [Neg G] [MeasurableNeg G] [SMul R G]
    {X Y : Ω → G} {P : Measure Ω} (h : IsIndepSymmetrizer X Y P) (c : R)
    (hc : Measurable (fun x : G ↦ c • x)) (hneg : ∀ x : G, c • (-x) = -(c • x))
    (hadd : ∀ x y : G, c • (x + y) = c • x + c • y) (hXY : AEMeasurable (X + Y) P) :
    IsIndepSymmetrizer (fun ω ↦ c • X ω) (fun ω ↦ c • Y ω) P := by
  refine ⟨h.indepFun.comp hc hc, ⟨?_⟩⟩
  have hsum : (fun ω ↦ c • X ω) + (fun ω ↦ c • Y ω) = (fun x : G ↦ c • x) ∘ (X + Y) := by
    funext ω
    exact (hadd (X ω) (Y ω)).symm
  have hcomp_neg : Neg.neg ∘ (fun x : G ↦ c • x) = (fun x : G ↦ c • x) ∘ Neg.neg := by
    funext x
    exact (hneg x).symm
  rw [hsum, ← AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hXY,
    Measure.neg_def, Measure.map_map measurable_neg hc, hcomp_neg,
    ← Measure.map_map hc measurable_neg, h.map_neg_add_eq]

/-- Left multiplication by a constant in a measurable non-unital non-associative ring preserves
`PaperLib.ProbabilityTheory.IsIndepSymmetrizer`. -/
theorem IsIndepSymmetrizer.const_mul {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    [NonUnitalNonAssocRing R] [MeasurableMul₂ R] [MeasurableNeg R]
    {X Y : Ω → R} {P : Measure Ω} (h : IsIndepSymmetrizer X Y P) (c : R)
    (hXY : AEMeasurable (X + Y) P) :
    IsIndepSymmetrizer (fun ω ↦ c * X ω) (fun ω ↦ c * Y ω) P :=
  h.smul c (measurable_const_mul c) (mul_neg c) (mul_add c) hXY

/-- If `X` and `Y` are independent a.e. measurable random variables on a finite measure space
taking values in a measurable additive commutative group and `Y` has the same distribution as
`-X`, then `Y` is an independent symmetrizer of `X`. -/
theorem IsIndepSymmetrizer.neg_copy {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {X Y : Ω → G} {P : Measure Ω} [IsFiniteMeasure P]
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hident : IdentDistrib Y (-X) P P) :
    IsIndepSymmetrizer X Y P := by
  refine ⟨hXY, ⟨?_⟩⟩
  let negHom : G →+ G :=
    { toFun := Neg.neg
      map_zero' := neg_zero
      map_add' := neg_add }
  have hneg_law : P.map Y = (P.map X).map Neg.neg := by
    rw [hident.map_eq]
    change P.map (Neg.neg ∘ X) = (P.map X).map Neg.neg
    exact (AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hX).symm
  have hsum : P.map (X + Y) = (P.map X) ∗ ((P.map X).map Neg.neg) := by
    rw [hXY.map_add_eq_map_conv_map₀ hX hY, hneg_law]
  rw [hsum, Measure.neg_def]
  change ((P.map X) ∗ ((P.map X).map Neg.neg)).map negHom =
    (P.map X) ∗ ((P.map X).map Neg.neg)
  rw [Measure.map_conv_addMonoidHom negHom measurable_neg]
  have hneg_neg : ((P.map X).map Neg.neg).map negHom = P.map X := by
    change ((P.map X).map Neg.neg).map Neg.neg = P.map X
    rw [Measure.map_map measurable_neg measurable_neg]
    simp
  change ((P.map X).map Neg.neg) ∗ (((P.map X).map Neg.neg).map negHom) =
    (P.map X) ∗ ((P.map X).map Neg.neg)
  rw [hneg_neg, Measure.conv_comm]

/-- Transfer of `PaperLib.ProbabilityTheory.IsIndepSymmetrizer` across independent pairs with
identical marginal distributions. -/
theorem IsIndepSymmetrizer.identDistrib_congr {Ω Ω' G : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace G] [Add G] [Neg G] [MeasurableAdd₂ G]
    {X Y : Ω → G} {P : Measure Ω} {X' Y' : Ω' → G} {P' : Measure Ω'}
    [IsFiniteMeasure P] [IsFiniteMeasure P']
    (h : IsIndepSymmetrizer X Y P) (hXY' : IndepFun X' Y' P')
    (hX : IdentDistrib X X' P P') (hY : IdentDistrib Y Y' P P') :
    IsIndepSymmetrizer X' Y' P' := by
  refine ⟨hXY', ⟨?_⟩⟩
  have hsum : P'.map (X' + Y') = P.map (X + Y) := by
    change P'.map ((fun p : G × G ↦ p.1 + p.2) ∘ fun ω' ↦ (X' ω', Y' ω')) =
      P.map ((fun p : G × G ↦ p.1 + p.2) ∘ fun ω ↦ (X ω, Y ω))
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
        (hX.aemeasurable_snd.prodMk hY.aemeasurable_snd),
      ← AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
        (hX.aemeasurable_fst.prodMk hY.aemeasurable_fst),
      hXY'.map_prod_eq_prod_map_map hX.aemeasurable_snd hY.aemeasurable_snd,
      h.indepFun.map_prod_eq_prod_map_map hX.aemeasurable_fst hY.aemeasurable_fst,
      hX.map_eq, hY.map_eq]
  rw [hsum]
  exact h.isNegInvariant.neg_eq_self

/-! ### Reflection of Lebesgue probability densities under negation -/

private lemma map_neg_eq_withDensity_neg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} [HasPDF X P] :
    P.map (-X) = volume.withDensity fun x ↦ pdf X P volume (-x) := by
  have hX : AEMeasurable X P := HasPDF.aemeasurable X P volume
  have hpdf : Measurable (pdf X P volume) := measurable_pdf X P volume
  change P.map (Neg.neg ∘ X) = _
  rw [← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hX,
    map_eq_withDensity_pdf X P volume]
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have hres : (volume : Measure ℝ).restrict s =
      ((volume : Measure ℝ).restrict (Neg.neg ⁻¹' s)).map Neg.neg := by
    conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    exact Measure.restrict_map measurable_neg hs
  rw [hres]
  change _ = ∫⁻ a, (pdf X P volume ∘ Neg.neg) a ∂_
  rw [lintegral_map (hpdf.comp measurable_neg) measurable_neg]
  simp

/-- Negating a real-valued random variable that admits a Lebesgue probability density function
preserves existence of a Lebesgue probability density function. -/
theorem hasPDF_neg_of_hasPDF {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [HasPDF X P] : HasPDF (-X) P :=
  hasPDF_of_map_eq_withDensity
    (measurable_neg.comp_aemeasurable (HasPDF.aemeasurable X P volume))
    (fun x ↦ pdf X P volume (-x))
    ((measurable_pdf X P volume).comp measurable_neg).aemeasurable
    map_neg_eq_withDensity_neg

/-- The Lebesgue probability density function of `-X` is almost everywhere the reflection
`x ↦ pdf X P volume (-x)` of the density of `X`. -/
theorem pdf_neg_of_hasPDF {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [HasPDF X P] : pdf (-X) P volume =ᵐ[volume] fun x ↦ pdf X P volume (-x) := by
  have hneg : HasPDF (-X) P := hasPDF_neg_of_hasPDF
  exact (pdf.eq_of_map_eq_withDensity' (fun x ↦ pdf X P volume (-x))
    ((measurable_pdf X P volume).comp measurable_neg).aemeasurable).mp
    map_neg_eq_withDensity_neg

/-! ### Concrete product-exponential witnesses -/

/-- On `ℝ × ℝ` equipped with `(expMeasure r).prod ((expMeasure r).map Neg.neg)` for `r > 0`,
`Prod.snd` is an independent symmetrizer of `Prod.fst` and admits a Lebesgue density. -/
theorem isIndepSymmetrizer_prod_neg_expMeasure {r : ℝ} (hr : 0 < r) :
    IsIndepSymmetrizer (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
      ((expMeasure r).prod ((expMeasure r).map Neg.neg)) ∧
    HasPDF (Prod.snd : ℝ × ℝ → ℝ)
      ((expMeasure r).prod ((expMeasure r).map Neg.neg)) := by
  have hexp : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let P : Measure (ℝ × ℝ) := (expMeasure r).prod ((expMeasure r).map Neg.neg)
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    indepFun_prod measurable_id measurable_id
  have hsnd_law : P.map (Prod.snd : ℝ × ℝ → ℝ) = (expMeasure r).map Neg.neg := by
    simp [P, Measure.map_snd_prod]
  have hfst_law : P.map (Prod.fst : ℝ × ℝ → ℝ) = expMeasure r := by
    simp [P, Measure.map_fst_prod]
  have hident : IdentDistrib (Prod.snd : ℝ × ℝ → ℝ) (-Prod.fst) P P :=
    { aemeasurable_fst := measurable_snd.aemeasurable
      aemeasurable_snd := measurable_neg.comp_aemeasurable measurable_fst.aemeasurable
      map_eq := by
        change P.map Prod.snd = P.map (Neg.neg ∘ Prod.fst)
        rw [← Measure.map_map measurable_neg measurable_fst, hsnd_law, hfst_law] }
  have hsymm : IsIndepSymmetrizer (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    IsIndepSymmetrizer.neg_copy hind measurable_fst.aemeasurable
      measurable_snd.aemeasurable hident
  have hneg_law : HasLaw (-Prod.snd : ℝ × ℝ → ℝ) (expMeasure r) P :=
    { aemeasurable := measurable_neg.comp_aemeasurable measurable_snd.aemeasurable
      map_eq := by
        change P.map (Neg.neg ∘ Prod.snd) = expMeasure r
        rw [← Measure.map_map measurable_neg measurable_snd, hsnd_law,
          Measure.map_map measurable_neg measurable_neg]
        simp }
  have hpdf_neg : HasPDF (-Prod.snd : ℝ × ℝ → ℝ) P :=
    TauCeti.Probability.hasPDF_of_hasLaw_expMeasure hneg_law
  have hpdf_snd : HasPDF (Prod.snd : ℝ × ℝ → ℝ) P := by
    simpa only [neg_neg] using hasPDF_neg_of_hasPDF (X := (-Prod.snd : ℝ × ℝ → ℝ)) (P := P)
  exact ⟨hsymm, hpdf_snd⟩

/-- On `ℝ × ℝ` equipped with `(expMeasure r).prod (Measure.dirac (1 : ℝ))` for `r > 0`,
`Prod.snd` is not an independent symmetrizer of `Prod.fst`. -/
theorem not_isIndepSymmetrizer_prod_dirac_expMeasure {r : ℝ} (hr : 0 < r) :
    ¬ IsIndepSymmetrizer (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
      ((expMeasure r).prod (Measure.dirac (1 : ℝ))) := by
  intro h
  have hexp : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let P : Measure (ℝ × ℝ) := (expMeasure r).prod (Measure.dirac (1 : ℝ))
  have hmap_eq : (P.map (Prod.fst + Prod.snd)).map Neg.neg = P.map (Prod.fst + Prod.snd) :=
    h.map_neg_add_eq
  have hadd_meas : Measurable (Prod.fst + Prod.snd : ℝ × ℝ → ℝ) :=
    measurable_fst.add measurable_snd
  have hle_neg_one : (P.map (Prod.fst + Prod.snd)) (Set.Iic (-1 : ℝ)) = 0 := by
    rw [Measure.map_apply hadd_meas measurableSet_Iic,
      Measure.prod_apply (hadd_meas measurableSet_Iic)]
    have hae : (fun x : ℝ ↦ (Measure.dirac (1 : ℝ))
        (Prod.mk x ⁻¹' ((Prod.fst + Prod.snd) ⁻¹' Set.Iic (-1 : ℝ)))) =ᵐ[expMeasure r] 0 := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
      have hnot : ¬ (x + 1 ≤ -1) := by linarith
      simp [hnot]
    rw [lintegral_congr_ae hae]
    simp
  have hneg_le_neg_one :
      ((P.map (Prod.fst + Prod.snd)).map Neg.neg) (Set.Iic (-1 : ℝ)) = 1 := by
    rw [Measure.map_apply measurable_neg measurableSet_Iic,
      Measure.map_apply hadd_meas (measurable_neg measurableSet_Iic),
      Measure.prod_apply (hadd_meas (measurable_neg measurableSet_Iic))]
    have hae : (fun x : ℝ ↦ (Measure.dirac (1 : ℝ))
        (Prod.mk x ⁻¹' ((Prod.fst + Prod.snd) ⁻¹' (Neg.neg ⁻¹' Set.Iic (-1 : ℝ)))))
        =ᵐ[expMeasure r] 1 := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
      have hle : 1 ≤ x + 1 := by linarith
      simp [hle]
    rw [lintegral_congr_ae hae]
    simp
  have h01 : (1 : ℝ≥0∞) = 0 := by
    rw [← hneg_le_neg_one, hmap_eq, hle_neg_one]
  exact one_ne_zero h01

end PaperLib.ProbabilityTheory
