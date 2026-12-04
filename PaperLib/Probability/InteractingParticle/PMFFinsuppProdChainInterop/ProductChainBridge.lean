module

public import PaperLib.Probability.ProbabilityMassFunction.EmpiricalTotalVariation
public import PaperLib.Probability.ProbabilityMassFunction.FinitelySupported
public import PaperLib.Probability.ProbabilityMassFunction.ProductChain

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Cross-Silo Bridges for `PMF.eventProb`, `Finsupp.l1Norm`, and `piWeight`

This module unifies three discrete probability representations across `PaperLib` under standard
Lean axioms:

1. **Carrier equivalence and total-variation / $\ell^1$ transport**:
   canonical equivalence `probDistEquivFinsuppProbMeasure` between
   `{p : X → ℝ // ProbabilityTheory.IsProbDist p}` and `{η : X →₀ ℝ // η.IsProbMeasure}` on a
   finite type `X`, compatibility with `IsProbDist.toPMF`, `Finsupp.IsProbMeasure.toPMF`,
   `PMF.toProbDist`, `PMF.toFinsupp`, `Convexity.StdSimplex`, and `MeasureTheory.tvDist`, together
   with the exact complement-overlap identity `tvDist = 1 - ∑ x, min (p x) (q x)`.
2. **Event-probability and expectation bridges (`distProb`, `PMF.eventProb`, `distExpect`)**:
   `@[simp]` normalization from `PaperLib.ProbabilityTheory.distProb` on `PMF.toProbDist` and
   `fun x ↦ (P x).toReal` to `PMF.eventProb`, finite-filter and complement bridges, and support
   sums via `Finsupp`.
3. **Zero-net-mass `Finsupp` decomposition and Scheffé's identity**:
   for any `δ : X →₀ ℝ` with `Finsupp.massLinear δ = 0` (without requiring `[Fintype X]`),
   `(δ ⊔ 0).mass = ((-δ) ⊔ 0).mass = (1 / 2) * δ.l1Norm`
   (`finsuppMassLinear_zero_posNegPart_balance`), yielding Scheffé's variational characterization
   `finsuppL1Norm_half_eq_supEventProb_diff`.
4. **Product-chain marginal projections and Dobrushin tensor subadditivity**:
   exact `@[simp]` coordinate projections `piWeight_marginalEventProb_proj_simp`, cylinder
   factorization `piWeight_cylinderEventProb_prod`, single-coordinate update TV identity
   `piWeight_update_tvDist_eq`, Dobrushin subadditivity
   `piWeight_tensorTV_dobrushin_subadditivity`, multiplicative overlap coupling bound
   `piWeight_tensorTV_one_sub_prod_le`, and a non-degenerate `Fin 2 → Fin 2` witness.

## Main declarations

* `Probability.PMFFinsuppProdTVInterop.probDistEquivFinsuppProbMeasure`: canonical equivalence
  between `IsProbDist` and `Finsupp.IsProbMeasure` on `[Fintype X]`.
* `Probability.PMFFinsuppProdTVInterop.distProb_eq_pmfEventProb_toReal_simp`: `@[simp]`
  bridge between `PaperLib.ProbabilityTheory.distProb` and `PMF.eventProb`.
* `Probability.PMFFinsuppProdTVInterop.finsuppMassLinear_zero_posNegPart_balance`: positive and
  negative mass balance `(δ ⊔ 0).mass = ((-δ) ⊔ 0).mass = (1 / 2) * δ.l1Norm` when
  `Finsupp.massLinear δ = 0`.
* `Probability.PMFFinsuppProdTVInterop.finsuppL1Norm_half_eq_supEventProb_diff`: Scheffé's
  identity equating `(1 / 2) * (η₁ - η₂).l1Norm` to `sup_B |P(B) - Q(B)|`.
* `Probability.PMFFinsuppProdTVInterop.piWeight_marginalEventProb_proj`,
  `Probability.PMFFinsuppProdTVInterop.piWeight_marginalEventProb_proj_simp`: coordinate
  marginal event probability projection for `PaperLib.ProbabilityTheory.piWeight`.
* `Probability.PMFFinsuppProdTVInterop.piWeight_tensorTV_dobrushin_subadditivity`: Dobrushin
  telescoping subadditivity `TV(⊗ u_i, ⊗ v_i) ≤ ∑ i, TV(u_i, v_i)`.
* `Probability.PMFFinsuppProdTVInterop.exists_nontrivial_pmf_finsupp_prodChain_bridge_witness`:
  non-degenerate `Fin 2 → Fin 2` witness exhibiting all bridged identities simultaneously.
-/

public section

open scoped BigOperators ENNReal Finset
open MeasureTheory ProbabilityTheory

namespace Probability.PMFFinsuppProdTVInterop

/-! ### 1. Cross-Silo Equivalence and Total-Variation / `ℓ¹` Transport -/

section CarrierEquivalence

variable {X : Type*}

/-- On a finite type `X`, `Finsupp.mass` of `η : X →₀ ℝ` equals `∑ x : X, η x`. -/
theorem finsuppMass_eq_sum_fintype [Fintype X] (η : X →₀ ℝ) :
    η.mass = ∑ x : X, η x := by
  rw [Finsupp.mass_apply, Finsupp.sum_of_support_subset η (Finset.subset_univ _) _ (fun _ _ ↦ rfl)]

/-- On a finite type `X`, `Finsupp.l1Norm` of `η : X →₀ ℝ` equals `∑ x : X, |η x|`. -/
theorem finsuppL1Norm_eq_sum_abs_fintype [Fintype X] (η : X →₀ ℝ) :
    η.l1Norm = ∑ x : X, |η x| := by
  rw [Finsupp.l1Norm_apply,
    Finsupp.sum_of_support_subset η (Finset.subset_univ _) _ (fun _ _ ↦ abs_zero)]

/-- On a finite type `X`, `Finsupp.massLinear η` equals `∑ x : X, η x`. -/
theorem finsuppMassLinear_eq_sum_fintype [Fintype X] (η : X →₀ ℝ) :
    Finsupp.massLinear η = ∑ x : X, η x := by
  rw [Finsupp.massLinear_apply, finsuppMass_eq_sum_fintype]

/-- Transport of probability predicates under `Finsupp.equivFunOnFinite.symm`. -/
theorem isProbMeasure_equivFunOnFinite_symm_iff [Fintype X] (p : X → ℝ) :
    (Finsupp.equivFunOnFinite.symm p).IsProbMeasure ↔ ProbabilityTheory.IsProbDist p := by
  rw [Finsupp.isProbMeasure_iff, ProbabilityTheory.isProbDist_iff, finsuppMass_eq_sum_fintype]
  simp

/-- A finitely supported real function on a finite type `X` is a `ProbabilityTheory.IsProbDist`
if and only if it satisfies `Finsupp.IsProbMeasure`. -/
theorem isProbDist_coe_iff_isProbMeasure [Fintype X] (η : X →₀ ℝ) :
    ProbabilityTheory.IsProbDist (η : X → ℝ) ↔ η.IsProbMeasure := by
  rw [ProbabilityTheory.isProbDist_iff, Finsupp.isProbMeasure_iff, finsuppMass_eq_sum_fintype]

/-- Canonical equivalence between finite probability distributions
`{p : X → ℝ // ProbabilityTheory.IsProbDist p}` and finitely supported probability measures
`{η : X →₀ ℝ // η.IsProbMeasure}` on a finite type `X`. -/
@[expose] noncomputable def probDistEquivFinsuppProbMeasure (X : Type*) [Fintype X] :
    {p : X → ℝ // ProbabilityTheory.IsProbDist p} ≃ {η : X →₀ ℝ // η.IsProbMeasure} where
  toFun p := ⟨Finsupp.equivFunOnFinite.symm p.1,
    (isProbMeasure_equivFunOnFinite_symm_iff p.1).mpr p.2⟩
  invFun η := ⟨η.1, (isProbDist_coe_iff_isProbMeasure η.1).mpr η.2⟩
  left_inv p := Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply p.1)
  right_inv η := Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply η.1)

/-- Definitional unfolding of `probDistEquivFinsuppProbMeasure`. -/
theorem probDistEquivFinsuppProbMeasure_def (X : Type*) [Fintype X] :
    probDistEquivFinsuppProbMeasure X =
      { toFun := fun p ↦ ⟨Finsupp.equivFunOnFinite.symm p.1,
          (isProbMeasure_equivFunOnFinite_symm_iff p.1).mpr p.2⟩
        invFun := fun η ↦ ⟨η.1, (isProbDist_coe_iff_isProbMeasure η.1).mpr η.2⟩
        left_inv := fun p ↦ Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply p.1)
        right_inv := fun η ↦ Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply η.1) } := rfl

/-- Forward evaluation of `probDistEquivFinsuppProbMeasure`. -/
@[simp, grind =]
theorem probDistEquivFinsuppProbMeasure_apply [Fintype X]
    (p : {p : X → ℝ // ProbabilityTheory.IsProbDist p}) :
    (probDistEquivFinsuppProbMeasure X p).1 = Finsupp.equivFunOnFinite.symm p.1 := rfl

/-- Inverse evaluation of `probDistEquivFinsuppProbMeasure`. -/
@[simp, grind =]
theorem probDistEquivFinsuppProbMeasure_symm_apply [Fintype X]
    (η : {η : X →₀ ℝ // η.IsProbMeasure}) :
    ((probDistEquivFinsuppProbMeasure X).symm η).1 = (η.1 : X → ℝ) := rfl

/-- Compatibility of `Finsupp.IsProbMeasure.toPMF` and `ProbabilityTheory.IsProbDist.toPMF`
along `Finsupp.equivFunOnFinite.symm`. -/
theorem toPMF_equivFunOnFinite_symm_eq [Fintype X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ((isProbMeasure_equivFunOnFinite_symm_iff p).mpr hp).toPMF = hp.toPMF := by
  ext x
  simp [Finsupp.IsProbMeasure.toPMF_apply, ProbabilityTheory.IsProbDist.toPMF_apply]

/-- Compatibility of `Finsupp.IsProbMeasure.toPMF` with `ProbabilityTheory.IsProbDist.toPMF`
on the underlying coerced function `η : X → ℝ`. -/
theorem toPMF_finsupp_eq_isProbDist_toPMF [Fintype X] {η : X →₀ ℝ} (hη : η.IsProbMeasure) :
    hη.toPMF = ((isProbDist_coe_iff_isProbMeasure η).mpr hη).toPMF := by
  ext x
  simp [Finsupp.IsProbMeasure.toPMF_apply, ProbabilityTheory.IsProbDist.toPMF_apply]

/-- Converting `hp.toPMF` back to `X →₀ ℝ` via `PMF.toFinsupp` recovers
`Finsupp.equivFunOnFinite.symm p`. -/
theorem toFinsupp_isProbDist_toPMF [Fintype X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    hp.toPMF.toFinsupp (Set.toFinite _) = Finsupp.equivFunOnFinite.symm p := by
  ext x
  simp [PMF.toFinsupp_apply, hp.nonneg x]

/-- Converting any `P : PMF X` on a finite type `X` via `PMF.toFinsupp` agrees with
`Finsupp.equivFunOnFinite.symm P.toProbDist`. -/
theorem toFinsupp_toProbDist_eq [Finite X] (P : PMF X) :
    P.toFinsupp (Set.toFinite _) = Finsupp.equivFunOnFinite.symm P.toProbDist := by
  ext x
  simp [PMF.toFinsupp_apply, PMF.toProbDist_apply]

/-- Both `Finsupp.IsProbMeasure.toPMF` and `ProbabilityTheory.IsProbDist.toPMF` assign the same
`PMF X` to a standard simplex point `s : Convexity.StdSimplex ℝ X`. -/
theorem stdSimplex_probDist_toPMF_eq [Fintype X] (s : Convexity.StdSimplex ℝ X) :
    s.isProbMeasure_weights.toPMF = (ProbabilityTheory.isProbDist_weights s).toPMF := by
  ext x
  simp [Finsupp.IsProbMeasure.toPMF_apply, ProbabilityTheory.IsProbDist.toPMF_apply]

/-- `PMF.tvDist p q` written via `PMF.toProbDist`. -/
theorem pmfTVDist_eq_half_sum_toProbDist_sub [Fintype X] (p q : PMF X) :
    p.tvDist q = (1 / 2 : ℝ) * ∑ x : X, |p.toProbDist x - q.toProbDist x| := by
  simp [PMF.tvDist_def, PMF.toProbDist_apply]

/-- Exact bridge between `PMF.tvDist` and `Finsupp.l1Norm`: `p.tvDist q` is half the `ℓ¹` norm
of `p.toFinsupp - q.toFinsupp`. -/
theorem pmfTVDist_eq_half_finsuppL1Norm [Fintype X] (p q : PMF X) :
    p.tvDist q =
      (1 / 2 : ℝ) * (p.toFinsupp (Set.toFinite _) - q.toFinsupp (Set.toFinite _)).l1Norm := by
  rw [PMF.tvDist_def, finsuppL1Norm_eq_sum_abs_fintype]
  rfl

/-- For finitely supported probability measures `η₁, η₂` on a finite type `X`, the `PMF` total
variation distance of `h₁.toPMF` and `h₂.toPMF` equals `(1 / 2) * (η₁ - η₂).l1Norm`. -/
theorem isProbMeasure_tvDist_toPMF_eq_half_l1Norm [Fintype X] {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    h₁.toPMF.tvDist h₂.toPMF = (1 / 2 : ℝ) * (η₁ - η₂).l1Norm := by
  rw [PMF.tvDist_def, finsuppL1Norm_eq_sum_abs_fintype]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [h₁.toReal_toPMF_apply, h₂.toReal_toPMF_apply, Finsupp.coe_sub, Pi.sub_apply]

/-- For `ProbabilityTheory.IsProbDist` weights `p, q` on a finite type `X`,
`hp.toPMF.tvDist hq.toPMF` equals `(1 / 2) * ∑ x : X, |p x - q x|`. -/
theorem isProbDist_tvDist_toPMF_eq_half_sum_abs [Fintype X] {p q : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    hp.toPMF.tvDist hq.toPMF = (1 / 2 : ℝ) * ∑ x : X, |p x - q x| := by
  rw [PMF.tvDist_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hp.toReal_toPMF_apply, hq.toReal_toPMF_apply]

/-- Bridge between `IsProbDist.toPMF.tvDist` and Mathlib's `MeasureTheory.tvDist`. -/
theorem isProbDist_tvDist_toPMF_eq_half_measureTvDist [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {p q : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    hp.toPMF.tvDist hq.toPMF =
      MeasureTheory.tvDist hp.toPMF.toMeasure hq.toPMF.toMeasure / 2 :=
  PMF.tvDist_eq_half_measure_tvDist hp.toPMF hq.toPMF

/-- Bridge between `MeasureTheory.tvDist` of `IsProbMeasure.toPMF.toMeasure` and `PMF.tvDist`. -/
theorem measureTvDist_isProbMeasure_eq_two_mul_pmfTVDist [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    MeasureTheory.tvDist h₁.toPMF.toMeasure h₂.toPMF.toMeasure =
      2 * h₁.toPMF.tvDist h₂.toPMF := by
  rw [PMF.tvDist_eq_half_measure_tvDist]
  ring

/-- Complement-overlap formula `tvDist = 1 - ∑ x, min (p x) (q x)` for `IsProbDist` weights. -/
theorem isProbDist_tvDist_toPMF_eq_one_sub_sum_min [Fintype X] {p q : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    hp.toPMF.tvDist hq.toPMF = 1 - ∑ x : X, min (p x) (q x) := by
  have h1 := (isProbMeasure_equivFunOnFinite_symm_iff p).mpr hp
  have h2 := (isProbMeasure_equivFunOnFinite_symm_iff q).mpr hq
  rw [← toPMF_equivFunOnFinite_symm_eq hp, ← toPMF_equivFunOnFinite_symm_eq hq,
    isProbMeasure_tvDist_toPMF_eq_half_l1Norm h1 h2,
    h1.l1Norm_sub_eq_two_sub_two_mul_inf h2, finsuppL1Norm_eq_sum_abs_fintype]
  have hmin :
      ∑ x : X, |(Finsupp.equivFunOnFinite.symm p ⊓ Finsupp.equivFunOnFinite.symm q) x| =
        ∑ x : X, min (p x) (q x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [abs_of_nonneg (le_min (hp.nonneg x) (hq.nonneg x))]
  rw [hmin]
  ring

/-- Bridge from `PMF.tvDist` to the lattice-meet norm `(η₁ ⊓ η₂).l1Norm`:
`h₁.toPMF.tvDist h₂.toPMF = 1 - (η₁ ⊓ η₂).l1Norm`. -/
theorem pmfTVDist_eq_one_sub_finsuppInf_l1Norm [Fintype X] {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    h₁.toPMF.tvDist h₂.toPMF = 1 - (η₁ ⊓ η₂).l1Norm := by
  rw [isProbMeasure_tvDist_toPMF_eq_half_l1Norm h₁ h₂,
    h₁.l1Norm_sub_eq_two_sub_two_mul_inf h₂]
  ring

end CarrierEquivalence

/-! ### 2. Exact Event-Probability and Expectation Bridges -/

section EventProbAndExpectBridges

variable {X : Type*}

private lemma sum_ite_mem_eq_sum [Fintype X] (B : Finset X) (g : X → ℝ) :
    (∑ ω : X, @ite ℝ (ω ∈ B) (Classical.propDecidable _) (g ω) 0) = ∑ ω ∈ B, g ω := by
  classical
  rw [← Finset.sum_add_sum_compl B
    (fun ω ↦ @ite ℝ (ω ∈ B) (Classical.propDecidable _) (g ω) 0)]
  have h1 : (∑ ω ∈ B, @ite ℝ (ω ∈ B) (Classical.propDecidable _) (g ω) 0) = ∑ ω ∈ B, g ω :=
    Finset.sum_congr rfl fun ω hω ↦ by simp [hω]
  have h2 : (∑ ω ∈ Bᶜ, @ite ℝ (ω ∈ B) (Classical.propDecidable _) (g ω) 0) = 0 :=
    Finset.sum_eq_zero fun ω hω ↦ by simp [Finset.mem_compl.mp hω]
  rw [h1, h2, add_zero]

/-- Canonical `@[simp]` identification between `PaperLib.ProbabilityTheory.distProb` on point-mass
reals `fun x ↦ (P x).toReal` and `PMF.eventProb P B`. -/
@[simp]
theorem distProb_eq_pmfEventProb_toReal_simp [Fintype X] (P : PMF X) (B : Finset X) :
    PaperLib.ProbabilityTheory.distProb (fun x ↦ (P x).toReal) (fun x ↦ x ∈ B) = P.eventProb B := by
  rw [PaperLib.ProbabilityTheory.distProb_def, PMF.eventProb_def, sum_ite_mem_eq_sum]

/-- Canonical `@[simp]` identification between
`PaperLib.ProbabilityTheory.distProb P.toProbDist` and `PMF.eventProb P B`. -/
@[simp]
theorem distProb_toProbDist_eq_eventProb [Fintype X] (P : PMF X) (B : Finset X) :
    PaperLib.ProbabilityTheory.distProb P.toProbDist (fun x ↦ x ∈ B) = P.eventProb B := by
  change PaperLib.ProbabilityTheory.distProb (fun x ↦ (P x).toReal) (fun x ↦ x ∈ B) = P.eventProb B
  exact distProb_eq_pmfEventProb_toReal_simp P B

/-- Event probability of `hp.toPMF` on `B : Finset X` equals
`PaperLib.ProbabilityTheory.distProb p`. -/
theorem pmfEventProb_toPMF_eq_distProb [Fintype X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (B : Finset X) :
    hp.toPMF.eventProb B = PaperLib.ProbabilityTheory.distProb p (fun x ↦ x ∈ B) := by
  rw [← distProb_toProbDist_eq_eventProb hp.toPMF B, hp.toProbDist_toPMF]

/-- Arbitrary decidable event predicates `E : X → Prop` under `P.toProbDist` correspond to
`PMF.eventProb` on `Finset.univ.filter E`. -/
theorem distProb_eq_pmfEventProb_filter [Fintype X] (P : PMF X) (E : X → Prop)
    [DecidablePred E] :
    PaperLib.ProbabilityTheory.distProb P.toProbDist E = P.eventProb (Finset.univ.filter E) := by
  classical
  rw [PaperLib.ProbabilityTheory.distProb_def, PMF.eventProb_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : E x <;> simp [hx, PMF.toProbDist_apply]

/-- Arbitrary predicates `E : X → Prop` under `IsProbDist p` equal `hp.toPMF.eventProb` on
`Finset.univ.filter E`. -/
theorem distProb_isProbDist_eq_pmfEventProb_filter [Fintype X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (E : X → Prop) [DecidablePred E] :
    PaperLib.ProbabilityTheory.distProb p E = hp.toPMF.eventProb (Finset.univ.filter E) := by
  have h := distProb_eq_pmfEventProb_filter hp.toPMF E
  rwa [hp.toProbDist_toPMF] at h

/-- Complementary event bridge relating `PaperLib.ProbabilityTheory.distProb` on `x ∉ B` to
`PMF.eventProb Bᶜ`. -/
theorem distProb_compl_eq_pmfEventProb_compl [Fintype X] [DecidableEq X]
    (P : PMF X) (B : Finset X) :
    PaperLib.ProbabilityTheory.distProb P.toProbDist (fun x ↦ x ∉ B) = P.eventProb Bᶜ := by
  rw [PaperLib.ProbabilityTheory.IsProbDist.distProb_not P.isProbDist_toProbDist (fun x ↦ x ∈ B),
    distProb_toProbDist_eq_eventProb, P.eventProb_compl]

/-- Event probability of `hη.toPMF` on `B : Finset X` equals the `Finset` sum of `η` over `B`. -/
theorem pmfEventProb_finsupp_eq_sum {η : X →₀ ℝ} (hη : η.IsProbMeasure) (B : Finset X) :
    hη.toPMF.eventProb B = ∑ x ∈ B, η x := by
  rw [PMF.eventProb_def]
  exact Finset.sum_congr rfl fun x _ ↦ hη.toReal_toPMF_apply x

/-- `PaperLib.ProbabilityTheory.distProb` of `(η : X → ℝ)` on `x ∈ B` equals `∑ x ∈ B, η x`. -/
theorem distProb_finsupp_eq_sum [Fintype X] (η : X →₀ ℝ) (B : Finset X) :
    PaperLib.ProbabilityTheory.distProb (η : X → ℝ) (fun x ↦ x ∈ B) = ∑ x ∈ B, η x := by
  rw [PaperLib.ProbabilityTheory.distProb_def, sum_ite_mem_eq_sum]

/-- `PMF.eventProb` expressed via `PMF.toFinsupp` over a finite support. -/
theorem pmfEventProb_toFinsupp_eq_sum (p : PMF X) (hp : p.support.Finite) (B : Finset X) :
    p.eventProb B = ∑ x ∈ B, (p.toFinsupp hp) x := by
  rw [PMF.eventProb_def]
  exact Finset.sum_congr rfl fun x _ ↦ (PMF.toFinsupp_apply p hp x).symm

/-- `PaperLib.ProbabilityTheory.distExpect` under `P.toProbDist` expands as
`∑ x, (P x).toReal * f x`. -/
theorem distExpect_toProbDist_eq_sum [Fintype X] (P : PMF X) (f : X → ℝ) :
    PaperLib.ProbabilityTheory.distExpect P.toProbDist f = ∑ x : X, (P x).toReal * f x := by
  rw [PaperLib.ProbabilityTheory.distExpect_def]
  simp [PMF.toProbDist_apply]

/-- `PaperLib.ProbabilityTheory.distExpect` under `p` equals `∑ x, (hp.toPMF x).toReal * f x`. -/
theorem distExpect_toPMF_eq_sum [Fintype X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (f : X → ℝ) :
    PaperLib.ProbabilityTheory.distExpect p f = ∑ x : X, (hp.toPMF x).toReal * f x := by
  rw [PaperLib.ProbabilityTheory.distExpect_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hp.toReal_toPMF_apply]

/-- Expectation of a `Finset` indicator under `P.toProbDist` recovers `PMF.eventProb P B`. -/
theorem distExpect_indicator_eq_pmfEventProb [Fintype X] (P : PMF X) (B : Finset X)
    [DecidablePred (fun x ↦ x ∈ B)] :
    PaperLib.ProbabilityTheory.distExpect P.toProbDist (fun x ↦ if x ∈ B then (1 : ℝ) else 0) =
      P.eventProb B := by
  classical
  rw [distExpect_toProbDist_eq_sum, PMF.eventProb_def, ← Finset.sum_add_sum_compl B
    (fun x ↦ (P x).toReal * if x ∈ B then (1 : ℝ) else 0)]
  have h1 : (∑ x ∈ B, (P x).toReal * if x ∈ B then (1 : ℝ) else 0) = ∑ x ∈ B, (P x).toReal :=
    Finset.sum_congr rfl fun x hx ↦ by simp [hx]
  have h2 : (∑ x ∈ Bᶜ, (P x).toReal * if x ∈ B then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by simp [Finset.mem_compl.mp hx]
  rw [h1, h2, add_zero]

end EventProbAndExpectBridges

/-! ### 3. Zero-Net-Mass Positive/Negative Balance and Scheffé's Identity -/

section ZeroMassBalanceAndScheffe

variable {X : Type*}

/-- Jordan signed decomposition `δ = (δ ⊔ 0) - ((-δ) ⊔ 0)` on `X →₀ ℝ`. -/
theorem finsupp_sup_zero_sub_neg_sup_zero (δ : X →₀ ℝ) :
    (δ ⊔ 0) - ((-δ) ⊔ 0) = δ := by
  ext x
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  rcases le_total (δ x) 0 with h | h
  · rw [sup_eq_right.2 h, sup_eq_left.2 (neg_nonneg.2 h)]; ring
  · rw [sup_eq_left.2 h, sup_eq_right.2 (neg_nonpos.2 h)]; ring

/-- Sum of positive and negative parts recovers `δ.symmDiff 0` (`x ↦ |δ x|`). -/
theorem finsupp_sup_zero_add_neg_sup_zero (δ : X →₀ ℝ) :
    (δ ⊔ 0) + ((-δ) ⊔ 0) = δ.symmDiff 0 := by
  ext x
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply,
    Finsupp.coe_zero, Pi.zero_apply, Finsupp.symmDiff_apply, sub_zero]
  rcases le_total (δ x) 0 with h | h
  · rw [sup_eq_right.2 h, sup_eq_left.2 (neg_nonneg.2 h), abs_of_nonpos h, zero_add]
  · rw [sup_eq_left.2 h, sup_eq_right.2 (neg_nonpos.2 h), abs_of_nonneg h, add_zero]

/-- Lattice meet of positive and negative parts `(δ ⊔ 0) ⊓ ((-δ) ⊔ 0)` vanishes identically. -/
theorem finsupp_sup_zero_inf_neg_sup_zero (δ : X →₀ ℝ) :
    (δ ⊔ 0) ⊓ ((-δ) ⊔ 0) = 0 := by
  ext x
  simp only [Finsupp.inf_apply, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  rcases le_total (δ x) 0 with h | h
  · rw [sup_eq_right.2 h, inf_of_le_left (le_sup_of_le_right le_rfl)]
  · rw [sup_eq_right.2 (neg_nonpos.2 h), inf_of_le_right (le_sup_of_le_right le_rfl)]

/-- Positive and negative parts `(δ ⊔ 0)` and `((-δ) ⊔ 0)` have disjoint finite supports. -/
theorem finsupp_sup_zero_disjoint_support (δ : X →₀ ℝ) :
    Disjoint (δ ⊔ 0).support ((-δ) ⊔ 0).support := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finsupp.mem_support_iff, Finsupp.sup_apply, Finsupp.coe_zero, Pi.zero_apply] at hx1
  rw [Finsupp.mem_support_iff, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply,
    Finsupp.coe_zero, Pi.zero_apply] at hx2
  rcases le_total (δ x) 0 with h | h
  · exact hx1 (sup_eq_right.2 h)
  · exact hx2 (sup_eq_right.2 (neg_nonpos.2 h))

/-- Total signed mass splits as `δ.mass = (δ ⊔ 0).mass - ((-δ) ⊔ 0).mass`. -/
theorem finsuppMass_eq_posPart_sub_negPart (δ : X →₀ ℝ) :
    δ.mass = (δ ⊔ 0).mass - ((-δ) ⊔ 0).mass := by
  conv_lhs => rw [← finsupp_sup_zero_sub_neg_sup_zero δ]
  exact Finsupp.mass_sub (δ ⊔ 0) ((-δ) ⊔ 0)

/-- The `ℓ¹`-norm splits as `δ.l1Norm = (δ ⊔ 0).mass + ((-δ) ⊔ 0).mass`. -/
theorem finsuppL1Norm_eq_posPart_add_negPart (δ : X →₀ ℝ) :
    δ.l1Norm = (δ ⊔ 0).mass + ((-δ) ⊔ 0).mass := by
  have h1 : (δ ⊔ 0).mass + ((-δ) ⊔ 0).mass = (δ.symmDiff 0).mass := by
    rw [← Finsupp.mass_add, finsupp_sup_zero_add_neg_sup_zero]
  rw [h1, Finsupp.mass_symmDiff, sub_zero]

/-- **Positive/negative mass balance for zero-net-mass signed `Finsupp`s**:
if `Finsupp.massLinear δ = 0`, then the positive part `δ ⊔ 0` and negative part `(-δ) ⊔ 0` have
equal total mass `(δ ⊔ 0).mass = ((-δ) ⊔ 0).mass`, and each equals `(1 / 2) * δ.l1Norm`. -/
theorem finsuppMassLinear_zero_posNegPart_balance {δ : X →₀ ℝ}
    (h0 : Finsupp.massLinear δ = 0) :
    (δ ⊔ 0).mass = ((-δ) ⊔ 0).mass ∧
      (δ ⊔ 0).mass = (1 / 2 : ℝ) * δ.l1Norm ∧
      ((-δ) ⊔ 0).mass = (1 / 2 : ℝ) * δ.l1Norm := by
  rw [Finsupp.massLinear_apply] at h0
  have hsub := finsuppMass_eq_posPart_sub_negPart δ
  have hadd := finsuppL1Norm_eq_posPart_add_negPart δ
  rw [h0] at hsub
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The difference `η₁ - η₂` of two finitely supported probability measures has zero net mass
`Finsupp.massLinear (η₁ - η₂) = 0`. -/
theorem finsupp_sub_probMeasures_massLinear_zero {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    Finsupp.massLinear (η₁ - η₂) = 0 := by
  rw [Finsupp.massLinear_apply, Finsupp.mass_sub, h₁.mass_eq_one, h₂.mass_eq_one, sub_self]

/-- Identification of the positive and negative parts of `η₁ - η₂` via lattice meet:
`(η₁ - η₂) ⊔ 0 = η₁ - (η₁ ⊓ η₂)` and `(-(η₁ - η₂)) ⊔ 0 = η₂ - (η₁ ⊓ η₂)`. -/
theorem finsupp_sub_probMeasures_posPart_eq_sub_inf (η₁ η₂ : X →₀ ℝ) :
    (η₁ - η₂) ⊔ 0 = η₁ - (η₁ ⊓ η₂) ∧ (-(η₁ - η₂)) ⊔ 0 = η₂ - (η₁ ⊓ η₂) := by
  constructor
  · ext x
    simp only [Finsupp.sup_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.inf_apply]
    rcases le_total (η₁ x) (η₂ x) with h | h
    · rw [inf_eq_left.2 h, sup_eq_right.2 (by linarith), sub_self]
    · rw [inf_eq_right.2 h, sup_eq_left.2 (by linarith)]
  · ext x
    simp only [Finsupp.sup_apply, Finsupp.coe_neg, Finsupp.coe_sub, Pi.neg_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply, Finsupp.inf_apply]
    rcases le_total (η₁ x) (η₂ x) with h | h
    · rw [inf_eq_left.2 h, sup_eq_left.2 (by linarith)]; ring
    · rw [inf_eq_right.2 h, sup_eq_right.2 (by linarith), sub_self]

/-- Event-sum bound for any zero-net-mass signed `Finsupp`:
`|∑ x ∈ B, δ x| ≤ (1 / 2) * δ.l1Norm`. -/
theorem abs_sum_le_half_finsuppL1Norm_of_massLinear_zero {δ : X →₀ ℝ}
    (h0 : Finsupp.massLinear δ = 0) (B : Finset X) :
    |∑ x ∈ B, δ x| ≤ (1 / 2 : ℝ) * δ.l1Norm := by
  classical
  have htot : ∑ x ∈ δ.support, δ x = 0 := by
    change δ.mass = 0
    rw [← Finsupp.massLinear_apply, h0]
  have hB : ∑ x ∈ B, δ x = ∑ x ∈ δ.support.filter (fun x ↦ x ∈ B), δ x := by
    symm
    refine Finset.sum_subset (fun x hx ↦ (Finset.mem_filter.mp hx).2) fun x hx hni ↦ ?_
    exact Finsupp.notMem_support_iff.mp fun hsup ↦ hni (Finset.mem_filter.mpr ⟨hsup, hx⟩)
  have hsplit :
      ∑ x ∈ δ.support.filter (fun x ↦ x ∈ B), δ x +
        ∑ x ∈ δ.support.filter (fun x ↦ ¬ x ∈ B), δ x = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, htot]
  have hsum_abs :
      ∑ x ∈ δ.support.filter (fun x ↦ x ∈ B), |δ x| +
        ∑ x ∈ δ.support.filter (fun x ↦ ¬ x ∈ B), |δ x| = δ.l1Norm := by
    rw [Finset.sum_filter_add_sum_filter_not, Finsupp.l1Norm_apply, Finsupp.sum]
  have hpos_le : ∑ x ∈ δ.support.filter (fun x ↦ x ∈ B), δ x ≤
      ∑ x ∈ δ.support.filter (fun x ↦ x ∈ B), |δ x| :=
    Finset.sum_le_sum fun x _ ↦ le_abs_self (δ x)
  have hneg_le : ∑ x ∈ δ.support.filter (fun x ↦ ¬ x ∈ B), (-δ x) ≤
      ∑ x ∈ δ.support.filter (fun x ↦ ¬ x ∈ B), |δ x| :=
    Finset.sum_le_sum fun x _ ↦ neg_le_abs (δ x)
  have hcomp :
      ∑ x ∈ δ.support.filter (fun x ↦ ¬ x ∈ B), (-δ x) =
        ∑ x ∈ δ.support.filter (fun x ↦ x ∈ B), δ x := by
    rw [Finset.sum_neg_distrib]
    linarith
  have hneg_pos : ∑ x ∈ δ.support.filter (fun x ↦ x ∈ B), (-δ x) ≤
      ∑ x ∈ δ.support.filter (fun x ↦ x ∈ B), |δ x| :=
    Finset.sum_le_sum fun x _ ↦ neg_le_abs (δ x)
  have hneg_comp : ∑ x ∈ δ.support.filter (fun x ↦ ¬ x ∈ B), δ x ≤
      ∑ x ∈ δ.support.filter (fun x ↦ ¬ x ∈ B), |δ x| :=
    Finset.sum_le_sum fun x _ ↦ le_abs_self (δ x)
  have hneg_eq :
      ∑ x ∈ δ.support.filter (fun x ↦ x ∈ B), (-δ x) =
        ∑ x ∈ δ.support.filter (fun x ↦ ¬ x ∈ B), δ x := by
    rw [Finset.sum_neg_distrib]
    linarith
  rw [hB, abs_le]
  constructor <;> linarith

/-- Explicit positive-part representation of `(1 / 2) * δ.l1Norm` when
`Finsupp.massLinear δ = 0`. -/
theorem finsuppL1Norm_half_eq_sum_nonneg_of_massLinear_zero [Fintype X] {δ : X →₀ ℝ}
    (h0 : Finsupp.massLinear δ = 0) :
    (1 / 2 : ℝ) * δ.l1Norm = ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ δ x), δ x := by
  have hbal := (finsuppMassLinear_zero_posNegPart_balance h0).2.1
  rw [← hbal, finsuppMass_eq_sum_fintype]
  have hsub :
      ∑ x : X, (δ ⊔ 0) x = ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ δ x), δ x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 ≤ δ x)]
    have hpos :
        ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ δ x), (δ ⊔ 0) x =
          ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ δ x), δ x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finsupp.sup_apply, Finsupp.coe_zero, Pi.zero_apply,
        sup_eq_left.2 (Finset.mem_filter.mp hx).2]
    have hneg : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ 0 ≤ δ x), (δ ⊔ 0) x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hle : δ x ≤ 0 := le_of_not_ge (Finset.mem_filter.mp hx).2
      rw [Finsupp.sup_apply, Finsupp.coe_zero, Pi.zero_apply, sup_eq_right.2 hle]
    rw [hpos, hneg, add_zero]
  exact hsub

/-- **Zero-net-mass Scheffé variational identity** on `X →₀ ℝ`:
when `Finsupp.massLinear δ = 0`, half the `ℓ¹`-norm equals `sup_{B : Finset X} |∑ x ∈ B, δ x|`. -/
theorem finsuppL1Norm_half_eq_sup_abs_sum_of_massLinear_zero [Fintype X] {δ : X →₀ ℝ}
    (h0 : Finsupp.massLinear δ = 0) :
    (1 / 2 : ℝ) * δ.l1Norm =
      Finset.univ.sup' Finset.univ_nonempty (fun B : Finset X ↦ |∑ x ∈ B, δ x|) := by
  classical
  refine le_antisymm ?_ ?_
  · let S : Finset X := Finset.univ.filter (fun x ↦ 0 ≤ δ x)
    have hS : (1 / 2 : ℝ) * δ.l1Norm = ∑ x ∈ S, δ x :=
      finsuppL1Norm_half_eq_sum_nonneg_of_massLinear_zero h0
    have hnn : 0 ≤ ∑ x ∈ S, δ x :=
      Finset.sum_nonneg fun x hx ↦ (Finset.mem_filter.mp hx).2
    have hSabs : |∑ x ∈ S, δ x| = (1 / 2 : ℝ) * δ.l1Norm := by
      rw [← hS, abs_of_nonneg (mul_nonneg (by positivity) (Finsupp.l1Norm_nonneg δ))]
    exact hSabs ▸ Finset.le_sup' (fun B : Finset X ↦ |∑ x ∈ B, δ x|) (Finset.mem_univ S)
  · exact Finset.sup'_le _ _ fun B _ ↦ abs_sum_le_half_finsuppL1Norm_of_massLinear_zero h0 B

/-- **Scheffé's identity across `Finsupp.l1Norm` and `PMF.eventProb`**:
for finitely supported probability measures `η₁, η₂` on a finite type `X`,
`(1 / 2) * (η₁ - η₂).l1Norm = sup_{B : Finset X} |h₁.toPMF.eventProb B - h₂.toPMF.eventProb B|`. -/
theorem finsuppL1Norm_half_eq_supEventProb_diff [Fintype X] {η₁ η₂ : X →₀ ℝ}
    (h₁ : η₁.IsProbMeasure) (h₂ : η₂.IsProbMeasure) :
    (1 / 2 : ℝ) * (η₁ - η₂).l1Norm =
      Finset.univ.sup' Finset.univ_nonempty
        (fun B : Finset X ↦ |h₁.toPMF.eventProb B - h₂.toPMF.eventProb B|) := by
  rw [← isProbMeasure_tvDist_toPMF_eq_half_l1Norm h₁ h₂,
    PMF.tvDist_eq_sup'_abs_eventProb_sub h₁.toPMF h₂.toPMF]

/-- **Scheffé's identity across `Finsupp.l1Norm` and `PaperLib.ProbabilityTheory.distProb`**:
for `ProbabilityTheory.IsProbDist` weights `p, q` on a finite type `X`,
`(1 / 2) * (equivFunOnFinite.symm p - equivFunOnFinite.symm q).l1Norm` equals
`sup_{B : Finset X} |distProb p (· ∈ B) - distProb q (· ∈ B)|`. -/
theorem finsuppL1Norm_half_eq_supDistProb_diff [Fintype X] {p q : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    (1 / 2 : ℝ) * (Finsupp.equivFunOnFinite.symm p - Finsupp.equivFunOnFinite.symm q).l1Norm =
      Finset.univ.sup' Finset.univ_nonempty
        (fun B : Finset X ↦
          |PaperLib.ProbabilityTheory.distProb p (fun x ↦ x ∈ B) -
            PaperLib.ProbabilityTheory.distProb q (fun x ↦ x ∈ B)|) := by
  have h1 := (isProbMeasure_equivFunOnFinite_symm_iff p).mpr hp
  have h2 := (isProbMeasure_equivFunOnFinite_symm_iff q).mpr hq
  rw [finsuppL1Norm_half_eq_supEventProb_diff h1 h2]
  simp_rw [toPMF_equivFunOnFinite_symm_eq hp, toPMF_equivFunOnFinite_symm_eq hq,
    pmfEventProb_toPMF_eq_distProb hp, pmfEventProb_toPMF_eq_distProb hq]

/-- Unified four-way identification of `PMF.tvDist p q` with half the `Finsupp.l1Norm` and the
variational supremum of event probability differences. -/
theorem pmfTVDist_eq_half_finsuppL1Norm_and_supEventProb [Fintype X] (p q : PMF X) :
    p.tvDist q =
        (1 / 2 : ℝ) * (p.toFinsupp (Set.toFinite _) - q.toFinsupp (Set.toFinite _)).l1Norm ∧
      p.tvDist q =
        Finset.univ.sup' Finset.univ_nonempty
          (fun B : Finset X ↦ |p.eventProb B - q.eventProb B|) :=
  ⟨pmfTVDist_eq_half_finsuppL1Norm p q, PMF.tvDist_eq_sup'_abs_eventProb_sub p q⟩

end ZeroMassBalanceAndScheffe

/-! ### 4. Product-Chain Marginal Projections and Dobrushin Subadditivity -/

section ProductChainTV

variable {ι S : Type*}

/-- Real point mass of `(isProbDist_piWeight hw).toPMF` at configuration `ω : ι → S`. -/
theorem toPMF_piWeight_apply [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ i, ProbabilityTheory.IsProbDist (w i)) (ω : ι → S) :
    ((PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toPMF ω).toReal = ∏ i : ι, w i (ω i) := by
  rw [(PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toReal_toPMF_apply,
    PaperLib.ProbabilityTheory.piWeight_def]

/-- Marginalizing `(isProbDist_piWeight hw).toPMF` along coordinate projection `ω ↦ ω i`
recovers `(hw i).toPMF`. -/
theorem toPMF_piWeight_map_coord [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ i, ProbabilityTheory.IsProbDist (w i)) (i : ι) :
    ((PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toPMF).map (fun ω : ι → S ↦ ω i) =
      (hw i).toPMF := by
  classical
  ext s
  have h1 :
      (((PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toPMF).map
        (fun ω : ι → S ↦ ω i) s).toReal =
        ((hw i).toPMF s).toReal := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · have hsum :
          ∑ ω : ι → S,
              (@ite ℝ≥0∞ (s = ω i) (Classical.propDecidable _)
                ((PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toPMF ω) 0).toReal =
            PaperLib.ProbabilityTheory.distProb (PaperLib.ProbabilityTheory.piWeight w)
              (fun ω ↦ ω i ∈ ({s} : Finset S)) := by
        rw [PaperLib.ProbabilityTheory.distProb_def]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hω : s = ω i
        · have hmem : ω i ∈ ({s} : Finset S) := Finset.mem_singleton.mpr hω.symm
          split_ifs
          exact (PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toReal_toPMF_apply ω
        · have hmem : ¬ ω i ∈ ({s} : Finset S) := by
            simpa [Finset.mem_singleton] using Ne.symm hω
          split_ifs
          exact ENNReal.toReal_zero
      calc
        ∑ ω : ι → S,
            (@ite ℝ≥0∞ (s = ω i) (Classical.propDecidable _)
              ((PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toPMF ω) 0).toReal
          = PaperLib.ProbabilityTheory.distProb (PaperLib.ProbabilityTheory.piWeight w)
              (fun ω ↦ ω i ∈ ({s} : Finset S)) := hsum
        _ = PaperLib.ProbabilityTheory.distProb (w i) (fun t ↦ t ∈ ({s} : Finset S)) :=
          PaperLib.ProbabilityTheory.distProb_coord_piWeight hw i (fun t ↦ t ∈ ({s} : Finset S))
        _ = (hw i).toPMF.eventProb {s} := by
          rw [← pmfEventProb_toPMF_eq_distProb (hw i) {s}]
        _ = ((hw i).toPMF s).toReal := PMF.eventProb_singleton _ s
    · intro ω _
      by_cases hω : s = ω i
      · simp [hω]
      · simp [hω]
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ s) (PMF.apply_ne_top _ s)).mp h1

/-- Coordinate marginal event probability under `piWeight`:
the probability under `(isProbDist_piWeight hw).toPMF` of the cylinder `{ω | ω i ∈ B}` equals
`(hw i).toPMF.eventProb B`. -/
theorem piWeight_marginalEventProb_proj [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] {w : ι → S → ℝ} (hw : ∀ i, ProbabilityTheory.IsProbDist (w i))
    (i : ι) (B : Finset S) :
    (PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toPMF.eventProb
        (Finset.univ.filter fun ω : ι → S ↦ ω i ∈ B) =
      (hw i).toPMF.eventProb B := by
  classical
  rw [pmfEventProb_toPMF_eq_distProb, PaperLib.ProbabilityTheory.distProb_def]
  have hsum :
      ∑ ω : ι → S,
          (@ite ℝ (ω ∈ Finset.univ.filter fun ω : ι → S ↦ ω i ∈ B)
            (Classical.propDecidable _) (PaperLib.ProbabilityTheory.piWeight w ω) 0) =
        PaperLib.ProbabilityTheory.distProb (PaperLib.ProbabilityTheory.piWeight w)
          (fun ω ↦ ω i ∈ B) := by
    rw [PaperLib.ProbabilityTheory.distProb_def]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp [Finset.mem_filter]
  rw [hsum, PaperLib.ProbabilityTheory.distProb_coord_piWeight hw i (fun s ↦ s ∈ B),
    ← pmfEventProb_toPMF_eq_distProb (hw i) B]

/-- **`@[simp]` coordinate marginal event probability under `piWeight`**:
bundled `IsProbDist` family version simplifying cylinder event probabilities under `piWeight` to
coordinate marginals without `isProbDist_iff` hypothesis interference. -/
@[simp]
theorem piWeight_marginalEventProb_proj_simp [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] (w : ι → {p : S → ℝ // ProbabilityTheory.IsProbDist p})
    (i : ι) (B : Finset S) :
    (PaperLib.ProbabilityTheory.isProbDist_piWeight (fun j ↦ (w j).2)).toPMF.eventProb
        (Finset.univ.filter fun ω : ι → S ↦ ω i ∈ B) =
      (w i).2.toPMF.eventProb B :=
  piWeight_marginalEventProb_proj (fun j ↦ (w j).2) i B

/-- **`@[simp]` coordinate marginal event probability under `piWeight` for `PMF` families**:
the probability of `{ω | ω i ∈ B}` under the product of `(P j).toProbDist` equals
`(P i).eventProb B`. -/
@[simp]
theorem piWeight_toProbDist_marginalEventProb_proj_simp [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] (P : ι → PMF S) (i : ι) (B : Finset S) :
    (PaperLib.ProbabilityTheory.isProbDist_piWeight
        (fun j ↦ (P j).isProbDist_toProbDist)).toPMF.eventProb
        (Finset.univ.filter fun ω : ι → S ↦ ω i ∈ B) =
      (P i).eventProb B := by
  rw [piWeight_marginalEventProb_proj (fun j ↦ (P j).isProbDist_toProbDist) i B,
    PMF.toPMF_toProbDist]

/-- Coordinate event probability via `PaperLib.ProbabilityTheory.distProb` and `PMF.eventProb`. -/
theorem distProb_piWeight_coord_mem [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ i, ProbabilityTheory.IsProbDist (w i))
    (i : ι) (B : Finset S) :
    PaperLib.ProbabilityTheory.distProb (PaperLib.ProbabilityTheory.piWeight w) (fun ω ↦ ω i ∈ B) =
      (hw i).toPMF.eventProb B := by
  rw [PaperLib.ProbabilityTheory.distProb_coord_piWeight hw i (fun s ↦ s ∈ B),
    ← pmfEventProb_toPMF_eq_distProb (hw i) B]

/-- **`@[simp]` coordinate event probability under `piWeight` for `PMF` families**. -/
@[simp]
theorem distProb_piWeight_toProbDist_coord_mem_simp [Fintype ι] [DecidableEq ι] [Fintype S]
    (P : ι → PMF S) (i : ι) (B : Finset S) :
    PaperLib.ProbabilityTheory.distProb
      (PaperLib.ProbabilityTheory.piWeight (fun j ↦ (P j).toProbDist))
        (fun ω ↦ ω i ∈ B) =
      (P i).eventProb B := by
  rw [distProb_piWeight_coord_mem (fun j ↦ (P j).isProbDist_toProbDist) i B,
    PMF.toPMF_toProbDist]

/-- Multi-coordinate cylinder factorization under `(isProbDist_piWeight hw).toPMF`:
the event probability of `{ω | ∀ i ∈ J, ω i ∈ B i}` equals
`∏ i ∈ J, (hw i).toPMF.eventProb (B i)`. -/
theorem piWeight_cylinderEventProb_prod [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] {w : ι → S → ℝ} (hw : ∀ i, ProbabilityTheory.IsProbDist (w i))
    (J : Finset ι) (B : ι → Finset S) :
    (PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toPMF.eventProb
        (Finset.univ.filter fun ω : ι → S ↦ ∀ i ∈ J, ω i ∈ B i) =
      ∏ i ∈ J, (hw i).toPMF.eventProb (B i) := by
  classical
  let ind : ι → S → ℝ := fun i s ↦ if s ∈ B i then 1 else 0
  have hprod := PaperLib.ProbabilityTheory.distExpect_prod_piWeight hw J ind
  have hL :
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toPMF.eventProb
          (Finset.univ.filter fun ω : ι → S ↦ ∀ i ∈ J, ω i ∈ B i) =
        PaperLib.ProbabilityTheory.distExpect (PaperLib.ProbabilityTheory.piWeight w)
          (fun ω ↦ ∏ i ∈ J, ind i (ω i)) := by
    rw [PMF.eventProb_def, PaperLib.ProbabilityTheory.distExpect_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [(PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toReal_toPMF_apply]
    by_cases hmem : ∀ i ∈ J, ω i ∈ B i
    · have hprod1 : (∏ i ∈ J, ind i (ω i)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          dsimp [ind]
          split_ifs with h
          · rfl
          · exact False.elim (h (hmem i hi))
      split_ifs
      simp [hprod1]
    · have hnot : ¬ ∀ i ∈ J, ω i ∈ B i := hmem
      push Not at hmem
      obtain ⟨i₀, hi₀J, hi₀B⟩ := hmem
      have hprod0 : (∏ i ∈ J, ind i (ω i)) = 0 :=
        Finset.prod_eq_zero hi₀J (by dsimp [ind]; split_ifs; rfl)
      split_ifs
      simp [hprod0]
  have hR : (∏ i ∈ J, ∑ s : S, w i s * ind i s) = ∏ i ∈ J, (hw i).toPMF.eventProb (B i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have heq := distExpect_indicator_eq_pmfEventProb (hw i).toPMF (B i)
    rwa [(hw i).toProbDist_toPMF, PaperLib.ProbabilityTheory.distExpect_def] at heq
  rw [hL, hprod, hR]

/-- Monotonicity under coordinate marginalization: each marginal TV distance is bounded above by
the product-chain TV distance. -/
theorem piWeight_marginalTV_le_tensorTV [Fintype ι] [DecidableEq ι] [Fintype S]
    {u v : ι → S → ℝ}
    (hu : ∀ i, ProbabilityTheory.IsProbDist (u i))
    (hv : ∀ i, ProbabilityTheory.IsProbDist (v i)) (i : ι) :
    (hu i).toPMF.tvDist (hv i).toPMF ≤
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
        (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF := by
  classical
  rw [PMF.tvDist_eq_sup'_abs_eventProb_sub]
  refine Finset.sup'_le _ _ fun B _ ↦ ?_
  rw [← piWeight_marginalEventProb_proj hu i B, ← piWeight_marginalEventProb_proj hv i B]
  exact PMF.abs_eventProb_sub_le_tvDist _ _ _

/-- Exact single-coordinate update TV identity for `piWeight`: replacing coordinate `i` of `w`
by `u'` changes the product-chain distribution by the exact coordinate TV distance
`(hu').toPMF.tvDist (hw i).toPMF`. -/
theorem piWeight_update_tvDist_eq [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ k, ProbabilityTheory.IsProbDist (w k))
    (i : ι) {u' : S → ℝ} (hu' : ProbabilityTheory.IsProbDist u')
    (hw' : ∀ k, ProbabilityTheory.IsProbDist (Function.update w i u' k)) :
    (PaperLib.ProbabilityTheory.isProbDist_piWeight hw').toPMF.tvDist
        (PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toPMF =
      hu'.toPMF.tvDist (hw i).toPMF := by
  classical
  let e : (S × ({k : ι // k ≠ i} → S)) ≃ (ι → S) := (Equiv.piSplitAt i (fun _ ↦ S)).symm
  have hprod_split : ∀ (f : ι → S → ℝ) (s : S) (r : {k : ι // k ≠ i} → S),
      PaperLib.ProbabilityTheory.piWeight f (e (s, r)) =
        f i s * ∏ k : {k : ι // k ≠ i}, f k.1 (r k) := by
    intro f s r
    rw [PaperLib.ProbabilityTheory.piWeight_def]
    have hsplit : (∏ k : ι, f k (e (s, r) k)) =
        f i (e (s, r) i) * ∏ k ∈ Finset.univ.erase i, f k (e (s, r) k) :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ f k (e (s, r) k)) (Finset.mem_univ i)).symm
    rw [hsplit]
    have hi_eq : e (s, r) i = s := by simp [e]
    rw [hi_eq]
    congr 1
    let emb : {k : ι // k ≠ i} ≃ {k : ι // k ∈ Finset.univ.erase i} :=
      { toFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩⟩
        invFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    refine Fintype.prod_equiv emb.symm _ _ fun k ↦ ?_
    have hk_ne : k.1 ≠ i := (Finset.mem_erase.mp k.2).1
    simp [e, emb, hk_ne]
  rw [isProbDist_tvDist_toPMF_eq_half_sum_abs, isProbDist_tvDist_toPMF_eq_half_sum_abs]
  congr 1
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hpt : ∀ (s : S) (r : {k : ι // k ≠ i} → S),
      |PaperLib.ProbabilityTheory.piWeight (Function.update w i u') (e (s, r)) -
          PaperLib.ProbabilityTheory.piWeight w (e (s, r))| =
        |u' s - w i s| * ∏ k : {k : ι // k ≠ i}, w k.1 (r k) := by
    intro s r
    rw [hprod_split (Function.update w i u') s r, hprod_split w s r, Function.update_self]
    have hrest :
        (∏ k : {k : ι // k ≠ i}, Function.update w i u' k.1 (r k)) =
          ∏ k : {k : ι // k ≠ i}, w k.1 (r k) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [Function.update_of_ne k.2]
    have hnn : 0 ≤ ∏ k : {k : ι // k ≠ i}, w k.1 (r k) :=
      Finset.prod_nonneg fun k _ ↦ (hw k.1).nonneg (r k)
    rw [hrest, ← sub_mul, abs_mul, abs_of_nonneg hnn]
  simp_rw [hpt]
  have hsum_r : ∑ r : {k : ι // k ≠ i} → S, ∏ k : {k : ι // k ≠ i}, w k.1 (r k) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun k _ ↦ (hw k.1).sum_eq_one
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, hsum_r, mul_one]

private def mixWeight [DecidableEq ι] (u v : ι → S → ℝ) (J : Finset ι) : ι → S → ℝ :=
  fun i ↦ if i ∈ J then u i else v i

private lemma isProbDist_mixWeight [DecidableEq ι] [Fintype S] {u v : ι → S → ℝ}
    (hu : ∀ i, ProbabilityTheory.IsProbDist (u i))
    (hv : ∀ i, ProbabilityTheory.IsProbDist (v i)) (J : Finset ι) (i : ι) :
    ProbabilityTheory.IsProbDist (mixWeight u v J i) := by
  dsimp only [mixWeight]
  split_ifs
  · exact hu i
  · exact hv i

private lemma piWeight_mixWeight_tvDist_le [Fintype ι] [DecidableEq ι] [Fintype S]
    {u v : ι → S → ℝ}
    (hu : ∀ i, ProbabilityTheory.IsProbDist (u i))
    (hv : ∀ i, ProbabilityTheory.IsProbDist (v i)) (J : Finset ι) :
    (PaperLib.ProbabilityTheory.isProbDist_piWeight (isProbDist_mixWeight hu hv J)).toPMF.tvDist
        (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF ≤
      ∑ i ∈ J, (hu i).toPMF.tvDist (hv i).toPMF := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have hpmf :
        (PaperLib.ProbabilityTheory.isProbDist_piWeight
            (isProbDist_mixWeight hu hv ∅)).toPMF =
          (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF := by
      ext ω
      simp [ProbabilityTheory.IsProbDist.toPMF_apply, PaperLib.ProbabilityTheory.piWeight_def,
        mixWeight]
    rw [hpmf, Finset.sum_empty, PMF.tvDist_self]
  | insert a K ha ih =>
    have hupd : mixWeight u v (insert a K) = Function.update (mixWeight u v K) a (u a) := by
      ext i s
      by_cases hi : i = a
      · subst hi; simp [mixWeight]
      · simp [mixWeight, hi]
    have hwK_a : mixWeight u v K a = v a := by simp [mixWeight, ha]
    have hwUpd :
        ∀ k, ProbabilityTheory.IsProbDist (Function.update (mixWeight u v K) a (u a) k) :=
      fun k ↦ hupd ▸ isProbDist_mixWeight hu hv (insert a K) k
    have hstep :
        (PaperLib.ProbabilityTheory.isProbDist_piWeight
            (isProbDist_mixWeight hu hv (insert a K))).toPMF.tvDist
            (PaperLib.ProbabilityTheory.isProbDist_piWeight (isProbDist_mixWeight hu hv K)).toPMF =
          (hu a).toPMF.tvDist (hv a).toPMF := by
      have htv := piWeight_update_tvDist_eq (isProbDist_mixWeight hu hv K) a (hu a) hwUpd
      have hpmf_ins :
          (PaperLib.ProbabilityTheory.isProbDist_piWeight
              (isProbDist_mixWeight hu hv (insert a K))).toPMF =
            (PaperLib.ProbabilityTheory.isProbDist_piWeight hwUpd).toPMF := by
        ext ω
        simp [ProbabilityTheory.IsProbDist.toPMF_apply, PaperLib.ProbabilityTheory.piWeight_def,
          hupd]
      have hpmf_a : (isProbDist_mixWeight hu hv K a).toPMF = (hv a).toPMF := by
        ext s
        simp [ProbabilityTheory.IsProbDist.toPMF_apply, hwK_a]
      rw [hpmf_ins, htv, hpmf_a]
    have htri := PMF.tvDist_triangle
      (PaperLib.ProbabilityTheory.isProbDist_piWeight
        (isProbDist_mixWeight hu hv (insert a K))).toPMF
      (PaperLib.ProbabilityTheory.isProbDist_piWeight (isProbDist_mixWeight hu hv K)).toPMF
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF
    rw [Finset.sum_insert ha]
    linarith

/-- Partial Dobrushin telescoping over a coordinate subset `J : Finset ι`: any coordinate family `w`
agreeing with `u` on `J` and `v` off `J` has `TV(⊗ w_i, ⊗ v_i) ≤ ∑ i ∈ J, TV(u_i, v_i)`. -/
theorem piWeight_tensorTV_dobrushin_subadditivity_finset [Fintype ι] [DecidableEq ι] [Fintype S]
    {u v w : ι → S → ℝ}
    (hu : ∀ i, ProbabilityTheory.IsProbDist (u i))
    (hv : ∀ i, ProbabilityTheory.IsProbDist (v i))
    (hw : ∀ i, ProbabilityTheory.IsProbDist (w i)) (J : Finset ι)
    (hJ : ∀ i ∈ J, w i = u i) (hJc : ∀ i ∉ J, w i = v i) :
    (PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toPMF.tvDist
        (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF ≤
      ∑ i ∈ J, (hu i).toPMF.tvDist (hv i).toPMF := by
  have heq : w = mixWeight u v J := by
    ext i s
    by_cases hi : i ∈ J
    · simp [mixWeight, hi, hJ i hi]
    · simp [mixWeight, hi, hJc i hi]
  have hpmf :
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hw).toPMF =
        (PaperLib.ProbabilityTheory.isProbDist_piWeight (isProbDist_mixWeight hu hv J)).toPMF := by
    ext ω
    simp [ProbabilityTheory.IsProbDist.toPMF_apply, PaperLib.ProbabilityTheory.piWeight_def, heq]
  rw [hpmf]
  exact piWeight_mixWeight_tvDist_le hu hv J

/-- **Dobrushin product-chain total-variation subadditivity**:
for finite-product laws `piWeight u` and `piWeight v` on `ι → S`,
`TV(⊗ u_i, ⊗ v_i) ≤ ∑ i, TV(u_i, v_i)`. -/
theorem piWeight_tensorTV_dobrushin_subadditivity [Fintype ι] [DecidableEq ι] [Fintype S]
    {u v : ι → S → ℝ}
    (hu : ∀ i, ProbabilityTheory.IsProbDist (u i))
    (hv : ∀ i, ProbabilityTheory.IsProbDist (v i)) :
    (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
        (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF ≤
      ∑ i : ι, (hu i).toPMF.tvDist (hv i).toPMF :=
  piWeight_tensorTV_dobrushin_subadditivity_finset hu hv hu Finset.univ
    (fun _ _ ↦ rfl) (fun i hi ↦ False.elim (hi (Finset.mem_univ i)))

/-- Sharpened unit-capped Dobrushin product-chain total-variation bound:
`TV(⊗ u_i, ⊗ v_i) ≤ min 1 (∑ i, TV(u_i, v_i))`. -/
theorem piWeight_tensorTV_le_min_one_sum [Fintype ι] [DecidableEq ι] [Fintype S]
    {u v : ι → S → ℝ}
    (hu : ∀ i, ProbabilityTheory.IsProbDist (u i))
    (hv : ∀ i, ProbabilityTheory.IsProbDist (v i)) :
    (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
        (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF ≤
      min 1 (∑ i : ι, (hu i).toPMF.tvDist (hv i).toPMF) :=
  le_min (PMF.tvDist_le_one _ _) (piWeight_tensorTV_dobrushin_subadditivity hu hv)

/-- `Finsupp.l1Norm` tensor subadditivity for `piWeight u` and `piWeight v`. -/
theorem piWeight_tensorL1Norm_finsupp_le_sum [Fintype ι] [Fintype S]
    {u v : ι → S → ℝ}
    (hu : ∀ i, ProbabilityTheory.IsProbDist (u i))
    (hv : ∀ i, ProbabilityTheory.IsProbDist (v i)) :
    (Finsupp.equivFunOnFinite.symm (PaperLib.ProbabilityTheory.piWeight u) -
        Finsupp.equivFunOnFinite.symm (PaperLib.ProbabilityTheory.piWeight v)).l1Norm ≤
      ∑ i : ι,
        (Finsupp.equivFunOnFinite.symm (u i) - Finsupp.equivFunOnFinite.symm (v i)).l1Norm := by
  classical
  have hsub := piWeight_tensorTV_dobrushin_subadditivity hu hv
  have hL :
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
          (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF =
        (1 / 2 : ℝ) *
          (Finsupp.equivFunOnFinite.symm (PaperLib.ProbabilityTheory.piWeight u) -
            Finsupp.equivFunOnFinite.symm (PaperLib.ProbabilityTheory.piWeight v)).l1Norm := by
    rw [← toPMF_equivFunOnFinite_symm_eq (PaperLib.ProbabilityTheory.isProbDist_piWeight hu),
      ← toPMF_equivFunOnFinite_symm_eq (PaperLib.ProbabilityTheory.isProbDist_piWeight hv),
      isProbMeasure_tvDist_toPMF_eq_half_l1Norm]
  have hR :
      (∑ i : ι, (hu i).toPMF.tvDist (hv i).toPMF) =
        (1 / 2 : ℝ) *
          ∑ i : ι,
            (Finsupp.equivFunOnFinite.symm (u i) - Finsupp.equivFunOnFinite.symm (v i)).l1Norm := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← toPMF_equivFunOnFinite_symm_eq (hu i), ← toPMF_equivFunOnFinite_symm_eq (hv i),
      isProbMeasure_tvDist_toPMF_eq_half_l1Norm]
  rw [hL, hR] at hsub
  linarith

private lemma min_mul_min_le_mul_min {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    min a b * min c d ≤ min (a * c) (b * d) := by
  refine le_min ?_ ?_
  · exact mul_le_mul (min_le_left a b) (min_le_left c d) (le_min hc hd) ha
  · exact mul_le_mul (min_le_right a b) (min_le_right c d) (le_min hc hd) hb

/-- **Multiplicative coupling bound on product-chain total variation**:
`TV(⊗ u_i, ⊗ v_i) ≤ 1 - ∏ i, (1 - TV(u_i, v_i))`, sharpening the additive Dobrushin bound
whenever coordinate distances are non-trivial. -/
theorem piWeight_tensorTV_one_sub_prod_le [Fintype ι] [DecidableEq ι] [Fintype S]
    {u v : ι → S → ℝ}
    (hu : ∀ i, ProbabilityTheory.IsProbDist (u i))
    (hv : ∀ i, ProbabilityTheory.IsProbDist (v i)) :
    (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
        (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF ≤
      1 - ∏ i : ι, (1 - (hu i).toPMF.tvDist (hv i).toPMF) := by
  classical
  have hpi :
      ∏ i : ι, (1 - (hu i).toPMF.tvDist (hv i).toPMF) ≤
        ∑ ω : ι → S,
          min (PaperLib.ProbabilityTheory.piWeight u ω)
            (PaperLib.ProbabilityTheory.piWeight v ω) := by
    have hcoord :
        ∀ i : ι, 1 - (hu i).toPMF.tvDist (hv i).toPMF = ∑ s : S, min (u i s) (v i s) := by
      intro i
      rw [isProbDist_tvDist_toPMF_eq_one_sub_sum_min (hu i) (hv i)]
      ring
    simp_rw [hcoord]
    rw [Fintype.prod_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    rw [PaperLib.ProbabilityTheory.piWeight_def, PaperLib.ProbabilityTheory.piWeight_def]
    suffices hgen : ∀ (J : Finset ι),
        (∏ i ∈ J, min (u i (ω i)) (v i (ω i))) ≤
          min (∏ i ∈ J, u i (ω i)) (∏ i ∈ J, v i (ω i)) by
      exact hgen Finset.univ
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert a K ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
      have hmin_le :
          min (u a (ω a)) (v a (ω a)) * ∏ i ∈ K, min (u i (ω i)) (v i (ω i)) ≤
            min (u a (ω a)) (v a (ω a)) * min (∏ i ∈ K, u i (ω i)) (∏ i ∈ K, v i (ω i)) :=
        mul_le_mul_of_nonneg_left ih (le_min ((hu a).nonneg _) ((hv a).nonneg _))
      refine hmin_le.trans ?_
      exact min_mul_min_le_mul_min ((hu a).nonneg _) ((hv a).nonneg _)
        (Finset.prod_nonneg fun i _ ↦ (hu i).nonneg _)
        (Finset.prod_nonneg fun i _ ↦ (hv i).nonneg _)
  rw [isProbDist_tvDist_toPMF_eq_one_sub_sum_min
    (PaperLib.ProbabilityTheory.isProbDist_piWeight hu)
    (PaperLib.ProbabilityTheory.isProbDist_piWeight hv)]
  linarith

/-- Event-probability difference under product distributions `piWeight u` and `piWeight v`
is bounded by the sum of coordinate total-variation distances. -/
theorem abs_distProb_piWeight_sub_le_sum [Fintype ι] [DecidableEq ι] [Fintype S]
    {u v : ι → S → ℝ}
    (hu : ∀ i, ProbabilityTheory.IsProbDist (u i))
    (hv : ∀ i, ProbabilityTheory.IsProbDist (v i))
    (E : (ι → S) → Prop) :
    |PaperLib.ProbabilityTheory.distProb (PaperLib.ProbabilityTheory.piWeight u) E -
        PaperLib.ProbabilityTheory.distProb (PaperLib.ProbabilityTheory.piWeight v) E| ≤
      ∑ i : ι, (hu i).toPMF.tvDist (hv i).toPMF := by
  classical
  rw [distProb_isProbDist_eq_pmfEventProb_filter
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hu),
    distProb_isProbDist_eq_pmfEventProb_filter (PaperLib.ProbabilityTheory.isProbDist_piWeight hv)]
  exact (PMF.abs_eventProb_sub_le_tvDist _ _ _).trans
    (piWeight_tensorTV_dobrushin_subadditivity hu hv)

/-- **Non-vacuity witness** on `Fin 2 → Fin 2` exhibiting simultaneous non-degeneracy of:
1. the `Finsupp` positive/negative zero-mass balance `finsuppMassLinear_zero_posNegPart_balance`,
2. Scheffé's identity `finsuppL1Norm_half_eq_supEventProb_diff`,
3. exact coordinate marginal projection `piWeight_marginalEventProb_proj_simp`, and
4. strict Dobrushin and multiplicative product-chain TV bounds (`1 / 2 < 1`). -/
theorem exists_nontrivial_pmf_finsupp_prodChain_bridge_witness :
    ∃ (u v : Fin 2 → Fin 2 → ℝ)
      (hu : ∀ i, ProbabilityTheory.IsProbDist (u i))
      (hv : ∀ i, ProbabilityTheory.IsProbDist (v i))
      (η₁ η₂ : (Fin 2 → Fin 2) →₀ ℝ),
      η₁ = Finsupp.equivFunOnFinite.symm (PaperLib.ProbabilityTheory.piWeight u) ∧
      η₂ = Finsupp.equivFunOnFinite.symm (PaperLib.ProbabilityTheory.piWeight v) ∧
      η₁.IsProbMeasure ∧
      η₂.IsProbMeasure ∧
      Finsupp.massLinear (η₁ - η₂) = 0 ∧
      ((η₁ - η₂) ⊔ 0).mass = (1 / 2 : ℝ) * (η₁ - η₂).l1Norm ∧
      (1 / 2 : ℝ) * (η₁ - η₂).l1Norm = 1 / 2 ∧
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.eventProb
          (Finset.univ.filter fun ω : Fin 2 → Fin 2 ↦ ω 0 ∈ ({0} : Finset (Fin 2))) = 3 / 4 ∧
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
          (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF = 1 / 2 ∧
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
          (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF <
        ∑ i : Fin 2, (hu i).toPMF.tvDist (hv i).toPMF := by
  let u : Fin 2 → Fin 2 → ℝ := fun _ ↦ ProbabilityTheory.binaryPrior (3 / 4)
  let v : Fin 2 → Fin 2 → ℝ := fun _ ↦ ProbabilityTheory.binaryPrior (1 / 4)
  have hu : ∀ i, ProbabilityTheory.IsProbDist (u i) :=
    fun _ ↦ ProbabilityTheory.isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hv : ∀ i, ProbabilityTheory.IsProbDist (v i) :=
    fun _ ↦ ProbabilityTheory.isProbDist_binaryPrior (by norm_num) (by norm_num)
  let η₁ := Finsupp.equivFunOnFinite.symm (PaperLib.ProbabilityTheory.piWeight u)
  let η₂ := Finsupp.equivFunOnFinite.symm (PaperLib.ProbabilityTheory.piWeight v)
  have h₁ : η₁.IsProbMeasure :=
    (isProbMeasure_equivFunOnFinite_symm_iff _).mpr
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hu)
  have h₂ : η₂.IsProbMeasure :=
    (isProbMeasure_equivFunOnFinite_symm_iff _).mpr
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hv)
  have h0 : Finsupp.massLinear (η₁ - η₂) = 0 :=
    finsupp_sub_probMeasures_massLinear_zero h₁ h₂
  have hbal := (finsuppMassLinear_zero_posNegPart_balance h0).2.1
  have htv_eq :
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.tvDist
          (PaperLib.ProbabilityTheory.isProbDist_piWeight hv).toPMF = 1 / 2 := by
    let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun f ↦ (f 0, f 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [isProbDist_tvDist_toPMF_eq_half_sum_abs, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [e, PaperLib.ProbabilityTheory.piWeight_def, u, v, ProbabilityTheory.binaryPrior_def]
    norm_num
  have hl1 : (1 / 2 : ℝ) * (η₁ - η₂).l1Norm = 1 / 2 := by
    rw [← isProbMeasure_tvDist_toPMF_eq_half_l1Norm h₁ h₂,
      toPMF_equivFunOnFinite_symm_eq (PaperLib.ProbabilityTheory.isProbDist_piWeight hu),
      toPMF_equivFunOnFinite_symm_eq (PaperLib.ProbabilityTheory.isProbDist_piWeight hv), htv_eq]
  have hmarg :
      (PaperLib.ProbabilityTheory.isProbDist_piWeight hu).toPMF.eventProb
          (Finset.univ.filter fun ω : Fin 2 → Fin 2 ↦ ω 0 ∈ ({0} : Finset (Fin 2))) = 3 / 4 := by
    rw [piWeight_marginalEventProb_proj hu 0 {0}, PMF.eventProb_singleton,
      (hu 0).toReal_toPMF_apply]
    simp [u, ProbabilityTheory.binaryPrior_zero]
  have hsum :
      ∑ i : Fin 2, (hu i).toPMF.tvDist (hv i).toPMF = 1 := by
    rw [Fin.sum_univ_two]
    have hcoord : ∀ i : Fin 2, (hu i).toPMF.tvDist (hv i).toPMF = 1 / 2 := fun i ↦ by
      rw [isProbDist_tvDist_toPMF_eq_half_sum_abs, Fin.sum_univ_two]
      simp [u, v, ProbabilityTheory.binaryPrior_def]
      norm_num
    have h0' := hcoord 0
    have h1' := hcoord 1
    linarith
  refine ⟨u, v, hu, hv, η₁, η₂, rfl, rfl, h₁, h₂, h0, hbal, hl1, hmarg, htv_eq, ?_⟩
  linarith

end ProductChainTV

end Probability.PMFFinsuppProdTVInterop
