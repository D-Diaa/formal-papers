/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.PiLex
public import Mathlib.RingTheory.MvPowerSeries.Order
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeJetBundle
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.JetNonvanishingCriteria
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SerreTateMetric
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryHodgeSection

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Codimension-`m` Injective Iterated Serre–Tate Taylor Jet Filtrations

Constructs lexicographically ordered truncated Serre–Tate Taylor jet spaces, distinct-order
injectivity criteria, finite-dimensional jet stabilization, monic leading-component preservation,
exact Dedekind ideal-norm finite-place valuations, and codimension-`m` injective Serre–Tate jet
flags directly from formal multivariate power-series vanishing orders (`MvPowerSeries.order`,
`MvPowerSeries.homogeneousComponent`), truncated ordered jet bundles
(`HodgeJetBundle.serreTateJetBundle`), and Hodge section metrics (`HodgeSectionMetric`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ordered Serre–Tate Jet Coordinates and Distinct-Order Injectivity**:
   `orderedJetIndexSet` (`mem_orderedJetIndexSet_iff`, `card_orderedJetIndexSet`,
   `orderedJetIndexSet_nonempty`), `orderedTaylorJetMap` (`orderedTaylorJetMap_apply`,
   `mem_ker_orderedTaylorJetMap_iff_le_order`, `orderedTaylorJetMap_injective_comp_iff`),
   `powerSeriesSpanMap` (`powerSeriesSpanMap_apply`, `powerSeriesSpanMap_single`), ultrametric
   exact-order criterion (`powerSeriesSpanMap_order_eq_min`,
   `taylorJetEval_injective_iff_of_distinct_orders`), and finite-dimensional stabilization
   (`exists_min_injective_jetOrder`).
2. **Monic Homogeneous Leading Components and Exact Integral Jet Valuation**:
   `monic_leading_mul`, `monic_leading_prod`, and `finValuation_powerSeriesEvalHom_eq_log_absNorm`.
3. **Direct Power-Series Construction of Codimension-`m` Injective Serre–Tate Flags**:
   `hermitianBundleOfHodgeMetric` (`hermitianBundleOfHodgeMetric_degree_and_topSlope`),
   `iteratedPowerSeriesMap` (`iteratedPowerSeriesMap_apply`, `iteratedPowerSeriesMap_order_eq`),
   `hodgeMetricToTaylorJetHom_bost_bound`, and `ambient_codimension_m_jet_flag`.

## Main definitions

* `orderedJetIndexSet`, `orderedTaylorJetMap`, `powerSeriesSpanMap`,
  `hermitianBundleOfHodgeMetric`, `iteratedPowerSeriesMap`.

## Main results

* `mem_orderedJetIndexSet_iff`, `card_orderedJetIndexSet`, `orderedJetIndexSet_nonempty`,
  `orderedTaylorJetMap_apply`, `mem_ker_orderedTaylorJetMap_iff_le_order`,
  `orderedTaylorJetMap_injective_comp_iff`, `powerSeriesSpanMap_apply`,
  `powerSeriesSpanMap_single`, `powerSeriesSpanMap_order_eq_min`,
  `taylorJetEval_injective_iff_of_distinct_orders`, `exists_min_injective_jetOrder`.
* `monic_leading_mul`, `monic_leading_prod`, `finValuation_powerSeriesEvalHom_eq_log_absNorm`.
* `hermitianBundleOfHodgeMetric_degree_and_topSlope`, `iteratedPowerSeriesMap_apply`,
  `iteratedPowerSeriesMap_order_eq`, `hodgeMetricToTaylorJetHom_bost_bound`,
  `ambient_codimension_m_jet_flag`.

## References

* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS
  **93** (2001), 161–221. MR1863738.
* N. M. Katz, *Serre–Tate local moduli*, Lecture Notes in Math. **868**, Springer, Berlin (1981),
  138–202.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
  DOI: 10.24033/ast.1126.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, New Math. Monogr. **4**,
  Cambridge University Press, 2006. ISBN: 978-0-521-84615-8.

## Tags

Serre-Tate jets, formal power series, vanishing order, injective jet filtration, Arakelov slope,
Hodge bundle, Bost inequality, Bruinier-Stirling norm, codimension filtration
-/

public noncomputable section

open NumberField
open PaperLib.SerreTateMetric
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BruinierStirlingNorm
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeJetBundle
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeMetricComparison
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.JetNonvanishingCriteria
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryHodgeSection
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SerreTateInjective

/-! ### 1. Ordered Serre–Tate Jet Coordinates and Formal Vanishing-Order Injectivity -/

section OrderedJetCoordinates

/-- Lexicographically ordered multi-index set of total degree `< K_ord` in `r` variables, whose
subtype `orderedJetIndexSet r K_ord` carries the canonical `LinearOrder` from `Lex (Fin r → ℕ)`
required by `HodgeJetBundle.ArakelovEvalHom`. -/
@[expose]
def orderedJetIndexSet (r K_ord : ℕ) : Finset (Lex (Fin r → ℕ)) :=
  (jetIndexSet (Fin r) K_ord).map ⟨toLex, toLex.injective⟩

/-- Membership characterization of `orderedJetIndexSet r K_ord`. -/
theorem mem_orderedJetIndexSet_iff {r K_ord : ℕ} {α : Lex (Fin r → ℕ)} :
    α ∈ orderedJetIndexSet r K_ord ↔ ∑ i : Fin r, ofLex α i < K_ord := by
  simp only [orderedJetIndexSet, Finset.mem_map, Function.Embedding.coeFn_mk, mem_jetIndexSet_iff]
  exact ⟨fun ⟨_, hβ, h⟩ ↦ h ▸ hβ, fun h ↦ ⟨ofLex α, h, rfl⟩⟩

/-- Exact cardinality preservation between `orderedJetIndexSet` and `jetIndexSet`. -/
@[simp]
theorem card_orderedJetIndexSet (r K_ord : ℕ) :
    (orderedJetIndexSet r K_ord).card = (jetIndexSet (Fin r) K_ord).card :=
  Finset.card_map _

/-- Whenever `1 ≤ K_ord`, the zero multi-index belongs to `orderedJetIndexSet r K_ord`, so the
ordered jet index set is nonempty. -/
theorem orderedJetIndexSet_nonempty {r K_ord : ℕ} (hK : 1 ≤ K_ord) :
    (orderedJetIndexSet r K_ord).Nonempty := by
  refine ⟨toLex (0 : Fin r → ℕ), mem_orderedJetIndexSet_iff.mpr ?_⟩
  simp only [ofLex_toLex, Pi.zero_apply, Finset.sum_const_zero]
  omega

/-- Canonical `R`-linear truncated Taylor jet extraction map into lexicographically ordered
Serre–Tate jet coordinates `orderedJetIndexSet r K_ord → R`. -/
@[expose]
def orderedTaylorJetMap (R : Type*) [CommSemiring R] (r K_ord : ℕ) :
    MvPowerSeries (Fin r) R →ₗ[R] (orderedJetIndexSet r K_ord → R) where
  toFun f α := MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (ofLex α.1)) f
  map_add' f g := funext fun _ ↦ map_add (MvPowerSeries.coeff _) f g
  map_smul' c f := funext fun _ ↦ map_smul (MvPowerSeries.coeff _) c f

/-- Evaluation equation for `orderedTaylorJetMap`. -/
@[simp]
theorem orderedTaylorJetMap_apply (R : Type*) [CommSemiring R] (r K_ord : ℕ)
    (f : MvPowerSeries (Fin r) R) (α : orderedJetIndexSet r K_ord) :
    orderedTaylorJetMap R r K_ord f α =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (ofLex α.1)) f :=
  rfl

/-- Kernel equality between `orderedTaylorJetMap` and `taylorJetMap`, and exact equivalence with
formal vanishing order `(K_ord : ℕ∞) ≤ f.order`. -/
theorem mem_ker_orderedTaylorJetMap_iff_le_order {R : Type*} [CommSemiring R]
    (r K_ord : ℕ) (f : MvPowerSeries (Fin r) R) :
    f ∈ LinearMap.ker (orderedTaylorJetMap R r K_ord) ↔ (K_ord : ℕ∞) ≤ f.order := by
  rw [← mem_ker_taylorJetMap_iff_le_order K_ord f, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    ext α
    have hmem : toLex α.1 ∈ orderedJetIndexSet r K_ord :=
      mem_orderedJetIndexSet_iff.mpr (by simpa using mem_jetIndexSet_iff.mp α.2)
    simpa [orderedTaylorJetMap_apply, taylorJetMap_apply] using congrFun h ⟨toLex α.1, hmem⟩
  · intro h
    ext α
    have hmem : ofLex α.1 ∈ jetIndexSet (Fin r) K_ord :=
      mem_jetIndexSet_iff.mpr (mem_orderedJetIndexSet_iff.mp α.2)
    simpa [orderedTaylorJetMap_apply, taylorJetMap_apply] using congrFun h ⟨ofLex α.1, hmem⟩

/-- Injectivity equivalence between `orderedTaylorJetMap` and `taylorJetMap` composed with any
`R`-linear formal Taylor expansion `τ : V →ₗ[R] MvPowerSeries (Fin r) R`, together with the exact
vanishing-order characterization `∀ x ≠ 0, (τ x).order < K_ord`. -/
theorem orderedTaylorJetMap_injective_comp_iff {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {r K_ord : ℕ} (τ : V →ₗ[R] MvPowerSeries (Fin r) R) :
    Function.Injective ((orderedTaylorJetMap R r K_ord).comp τ) ↔
      Function.Injective ((taylorJetMap R K_ord).comp τ) ∧
        (∀ x : V, x ≠ 0 → (τ x).order < (K_ord : ℕ∞)) := by
  have hker_eq : LinearMap.ker ((orderedTaylorJetMap R r K_ord).comp τ) =
      LinearMap.ker ((taylorJetMap R K_ord).comp τ) := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    rw [← LinearMap.mem_ker, mem_ker_orderedTaylorJetMap_iff_le_order,
      ← mem_ker_taylorJetMap_iff_le_order, LinearMap.mem_ker]
  have hord_iff : Function.Injective ((taylorJetMap R K_ord).comp τ) ↔
      ∀ x : V, x ≠ 0 → (τ x).order < (K_ord : ℕ∞) := by
    rw [injective_iff_map_eq_zero]
    refine ⟨fun hinj x hx ↦ ?_, fun hlt x hx ↦ ?_⟩
    · by_contra hnot; rw [not_lt] at hnot
      exact hx (hinj x (LinearMap.mem_ker.mp
        ((mem_ker_taylorJetMap_iff_le_order K_ord (τ x)).mpr hnot)))
    · by_contra hx0
      exact not_lt_of_ge ((mem_ker_taylorJetMap_iff_le_order K_ord (τ x)).mp
        (LinearMap.mem_ker.mpr hx)) (hlt x hx0)
  have hcomp_iff : Function.Injective ((orderedTaylorJetMap R r K_ord).comp τ) ↔
      Function.Injective ((taylorJetMap R K_ord).comp τ) := by
    rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, hker_eq]
  exact ⟨fun h ↦ ⟨hcomp_iff.mp h, hord_iff.mp (hcomp_iff.mp h)⟩, fun h ↦ hcomp_iff.mpr h.1⟩

/-- Linear span map `(Fin d → R) →ₗ[R] MvPowerSeries ι R` sending `x ↦ ∑ i, x i • v i`. -/
@[expose]
def powerSeriesSpanMap {R ι : Type*} [CommSemiring R] {d : ℕ} (v : Fin d → MvPowerSeries ι R) :
    (Fin d → R) →ₗ[R] MvPowerSeries ι R where
  toFun x := ∑ i : Fin d, x i • v i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul c (x i) (v i)

/-- Evaluation equation for `powerSeriesSpanMap`. -/
@[simp]
theorem powerSeriesSpanMap_apply {R ι : Type*} [CommSemiring R] {d : ℕ}
    (v : Fin d → MvPowerSeries ι R) (x : Fin d → R) :
    powerSeriesSpanMap v x = ∑ i : Fin d, x i • v i := rfl

/-- Action of `powerSeriesSpanMap` on standard basis vectors. -/
theorem powerSeriesSpanMap_single {R ι : Type*} [CommSemiring R] {d : ℕ}
    (v : Fin d → MvPowerSeries ι R) (i : Fin d) :
    powerSeriesSpanMap v (Pi.single i (1 : R)) = v i := by
  rw [powerSeriesSpanMap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma order_C_eq_zero {R ι : Type*} [CommRing R] {c : R} (hc : c ≠ 0) :
    (MvPowerSeries.C c : MvPowerSeries ι R).order = 0 := by
  rw [← MvPowerSeries.monomial_zero_eq_C, MvPowerSeries.order_monomial_of_ne_zero hc]; simp
private lemma order_one_eq_zero {R ι : Type*} [CommRing R] [IsDomain R] :
    (1 : MvPowerSeries ι R).order = 0 := by
  have h1 : (1 : MvPowerSeries ι R) = MvPowerSeries.C 1 := by simp
  rw [h1]; exact order_C_eq_zero one_ne_zero
private lemma order_smul_eq_of_ne_zero {K ι : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (f : MvPowerSeries ι K) : (c • f).order = f.order := by
  rw [Algebra.smul_def, MvPowerSeries.order_mul]
  change (MvPowerSeries.C c : MvPowerSeries ι K).order + f.order = f.order
  rw [order_C_eq_zero hc, zero_add]
private lemma finsupp_degree_eq_zero_iff {ι : Type*} (d : ι →₀ ℕ) : d.degree = 0 ↔ d = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ map_zero Finsupp.degree⟩; ext i
  have hsum : d.sum (fun _ n ↦ n) = 0 := h0; rw [Finsupp.sum, Finset.sum_eq_zero_iff] at hsum
  by_cases hi : i ∈ d.support
  · exact hsum i hi
  · exact Finsupp.notMem_support_iff.mp hi
private lemma lt_order_sum_of_forall_lt {R ι α : Type*} [CommSemiring R] (s : Finset α)
    (f : α → MvPowerSeries ι R) {k : ℕ} (h : ∀ a ∈ s, (k : ℕ∞) < (f a).order) :
    (k : ℕ∞) < (∑ a ∈ s, f a).order := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, MvPowerSeries.order_zero]; exact WithTop.coe_lt_top k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_lt_of_le (lt_min (h a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))) MvPowerSeries.min_order_le_add

/-- **Ultrametric Distinct-Order Exactness**: if formal power series `v : Fin d → MvPowerSeries ι K`
have pairwise distinct finite vanishing orders `ord : Fin d → ℕ`, then for every nonzero `x`,
`(powerSeriesSpanMap v x).order` equals the strict minimum of `ord i` over `{i | x i ≠ 0}`. -/
theorem powerSeriesSpanMap_order_eq_min {K ι : Type*} [Field K] {d : ℕ}
    {v : Fin d → MvPowerSeries ι K} {ord : Fin d → ℕ}
    (hord : ∀ i, (v i).order = (ord i : ℕ∞)) (hinj : Function.Injective ord)
    {x : Fin d → K} (hx : x ≠ 0) :
    ∃ i₀ : Fin d, x i₀ ≠ 0 ∧ (powerSeriesSpanMap v x).order = (ord i₀ : ℕ∞) ∧
      ∀ j : Fin d, x j ≠ 0 → ord i₀ ≤ ord j := by
  classical
  let supp : Finset (Fin d) := Finset.univ.filter (fun i ↦ x i ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := supp.exists_min_image ord hsupp_ne
  have hxi₀ : x i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hsplit : powerSeriesSpanMap v x =
      x i₀ • v i₀ + ∑ j ∈ Finset.univ.erase i₀, x j • v j := by
    rw [powerSeriesSpanMap_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hterm_ord : (x i₀ • v i₀).order = (ord i₀ : ℕ∞) := by
    rw [order_smul_eq_of_ne_zero hxi₀, hord i₀]
  have hrest_gt : (ord i₀ : ℕ∞) < (∑ j ∈ Finset.univ.erase i₀, x j • v j).order := by
    refine lt_order_sum_of_forall_lt _ _ fun j hj ↦ ?_
    have hji₀ : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    by_cases hxj : x j = 0
    · rw [hxj, zero_smul, MvPowerSeries.order_zero]; exact WithTop.coe_lt_top (ord i₀)
    · rw [order_smul_eq_of_ne_zero hxj, hord j]
      have hle : ord i₀ ≤ ord j := hi₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩)
      exact Nat.cast_lt.mpr (lt_of_le_of_ne hle fun heq ↦ hji₀ (hinj heq.symm))
  have htot : (powerSeriesSpanMap v x).order = (ord i₀ : ℕ∞) := by
    rw [hsplit, MvPowerSeries.order_add_of_order_ne (by rw [hterm_ord]; exact ne_of_lt hrest_gt),
      hterm_ord, min_eq_left hrest_gt.le]
  exact ⟨i₀, hxi₀, htot, fun j hxj ↦ hi₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩)⟩

/-- **Sharp Distinct-Order Taylor Jet Injectivity Criterion**: if `v : Fin d → MvPowerSeries (Fin r)
K` has pairwise distinct finite vanishing orders `ord : Fin d → ℕ`, then `powerSeriesSpanMap v` is
injective and both `taylorJetMap K K_ord ∘ powerSeriesSpanMap v` and
`orderedTaylorJetMap K r K_ord ∘ powerSeriesSpanMap v` are injective iff `∀ i, ord i < K_ord`. -/
theorem taylorJetEval_injective_iff_of_distinct_orders {K : Type*} [Field K] {r d : ℕ}
    {v : Fin d → MvPowerSeries (Fin r) K} {ord : Fin d → ℕ}
    (hord : ∀ i, (v i).order = (ord i : ℕ∞)) (hinj : Function.Injective ord) (K_ord : ℕ) :
    Function.Injective (powerSeriesSpanMap v) ∧
      (Function.Injective ((taylorJetMap K K_ord).comp (powerSeriesSpanMap v)) ↔
        ∀ i : Fin d, ord i < K_ord) ∧
      (Function.Injective ((orderedTaylorJetMap K r K_ord).comp (powerSeriesSpanMap v)) ↔
        ∀ i : Fin d, ord i < K_ord) := by
  have hspan_inj : Function.Injective (powerSeriesSpanMap v) := by
    rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
    obtain ⟨i₀, -, htot, -⟩ := powerSeriesSpanMap_order_eq_min hord hinj hx0
    rw [hx, MvPowerSeries.order_zero] at htot; exact WithTop.top_ne_coe htot
  have htay_iff : Function.Injective ((taylorJetMap K K_ord).comp (powerSeriesSpanMap v)) ↔
      ∀ i : Fin d, ord i < K_ord := by
    constructor
    · intro hK i; by_contra hnot; rw [not_lt] at hnot
      have hord_s : (powerSeriesSpanMap v (Pi.single (M := fun _ : Fin d ↦ K) i (1 : K))).order =
          (ord i : ℕ∞) := by rw [powerSeriesSpanMap_single, hord i]
      have h0 : ((taylorJetMap K K_ord).comp (powerSeriesSpanMap v))
          (Pi.single (M := fun _ : Fin d ↦ K) i (1 : K)) = 0 :=
        LinearMap.mem_ker.mp ((mem_ker_taylorJetMap_iff_le_order K_ord
          (powerSeriesSpanMap v (Pi.single (M := fun _ : Fin d ↦ K) i (1 : K)))).mpr
          (by rw [hord_s]; exact Nat.cast_le.mpr hnot))
      simpa using congrFun (hK (h0.trans (map_zero _).symm)) i
    · intro hall; rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
      obtain ⟨i₀, -, htot, -⟩ := powerSeriesSpanMap_order_eq_min hord hinj hx0
      have hge := (mem_ker_taylorJetMap_iff_le_order K_ord (powerSeriesSpanMap v x)).mp
        (LinearMap.mem_ker.mpr hx)
      rw [htot] at hge; exact not_lt_of_ge (Nat.cast_le.mp hge) (hall i₀)
  have hord_iff : Function.Injective ((orderedTaylorJetMap K r K_ord).comp (powerSeriesSpanMap v)) ↔
      ∀ i : Fin d, ord i < K_ord := by
    rw [orderedTaylorJetMap_injective_comp_iff]
    refine ⟨fun h ↦ htay_iff.mp h.1, fun hall ↦ ⟨htay_iff.mpr hall, fun x hx ↦ ?_⟩⟩
    obtain ⟨i₀, -, htot, -⟩ := powerSeriesSpanMap_order_eq_min hord hinj hx
    rw [htot]; exact Nat.cast_lt.mpr (hall i₀)
  exact ⟨hspan_inj, htay_iff, hord_iff⟩

/-- **Finite-Dimensional Taylor Jet Stabilization Theorem**: for any finite-dimensional `K`-vector
space `V` and any injective formal Taylor expansion `τ : V →ₗ[K] MvPowerSeries ι K`, there exists a
unique sharp threshold `K_min : ℕ` such that `taylorJetMap K K_ord ∘ τ` is injective iff
`K_min ≤ K_ord`. -/
theorem exists_min_injective_jetOrder {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ι] [DecidableEq ι]
    {τ : V →ₗ[K] MvPowerSeries ι K} (hτ : Function.Injective τ) :
    ∃! K_min : ℕ, ∀ K_ord : ℕ,
      Function.Injective ((taylorJetMap K K_ord).comp τ) ↔ K_min ≤ K_ord := by
  classical
  let kerAt : ℕ → Submodule K V := fun k ↦ LinearMap.ker ((taylorJetMap K k).comp τ)
  have hanti : Antitone kerAt := fun k₁ k₂ hle x hx ↦ by
    simp only [kerAt, LinearMap.mem_ker, LinearMap.comp_apply] at hx ⊢
    exact LinearMap.mem_ker.mp ((mem_ker_taylorJetMap_iff_le_order k₁ (τ x)).mpr
      ((Nat.cast_le.mpr hle).trans
        ((mem_ker_taylorJetMap_iff_le_order k₂ (τ x)).mp (LinearMap.mem_ker.mpr hx))))
  have hex_dim : ∃ n : ℕ, ∃ k : ℕ, Module.finrank K (kerAt k) = n :=
    ⟨Module.finrank K (kerAt 0), 0, rfl⟩
  obtain ⟨k_star, hk_star⟩ := Nat.find_spec hex_dim
  have hbot : kerAt k_star = ⊥ := by
    by_contra hne
    obtain ⟨s, hs_mem, hs_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hτs : τ s ≠ 0 := fun h0 ↦ hs_ne (hτ (h0.trans (map_zero τ).symm))
    let m₀ : ℕ := (τ s).order.toNat
    have hm₀ : (τ s).order = (m₀ : ℕ∞) := (MvPowerSeries.ne_zero_iff_order_finite.mp hτs).symm
    let k' : ℕ := max k_star (m₀ + 1)
    have hs_not : s ∉ kerAt k' := fun hmem ↦ by
      have hge := (mem_ker_taylorJetMap_iff_le_order k' (τ s)).mp
        (LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hmem))
      rw [hm₀] at hge
      have : k' ≤ m₀ := Nat.cast_le.mp hge
      have : m₀ + 1 ≤ k' := le_max_right _ _
      omega
    have hlt : kerAt k' < kerAt k_star :=
      lt_of_le_of_ne (hanti (le_max_left _ _)) fun heq ↦ hs_not (heq.symm ▸ hs_mem)
    exact Nat.find_min hex_dim
      (by rw [← hk_star]; exact Submodule.finrank_lt_finrank_of_lt hlt) ⟨k', rfl⟩
  have hex_bot : ∃ k : ℕ, kerAt k = ⊥ := ⟨k_star, hbot⟩
  let K_min : ℕ := Nat.find hex_bot
  have hchar : ∀ K_ord : ℕ,
      Function.Injective ((taylorJetMap K K_ord).comp τ) ↔ K_min ≤ K_ord := fun K_ord ↦ by
    rw [← LinearMap.ker_eq_bot]; change kerAt K_ord = ⊥ ↔ K_min ≤ K_ord
    exact ⟨fun h0 ↦ Nat.find_min' hex_bot h0,
      fun hle ↦ eq_bot_iff.mpr ((hanti hle).trans (Nat.find_spec hex_bot).le)⟩
  refine ⟨K_min, hchar, fun K' hK' ↦ ?_⟩
  exact le_antisymm ((hK' K_min).mp ((hchar K_min).mpr le_rfl))
    ((hchar K').mp ((hK' K').mpr le_rfl))


end OrderedJetCoordinates

/-! ### 2. Monic Homogeneous Leading Components and Exact Integral Jet Valuation -/

section IntegralMonicValuation

/-- **Monic Homogeneous Leading Component Preservation under Multiplication**: over any integral
domain `R`, if `f` has exact order `e₁` with monic leading homogeneous component `T^{α₁}` and `g`
has exact order `e₂` with monic leading homogeneous component `T^{α₂}` (and arbitrary higher-order
tails), then `f * g` has exact order `e₁ + e₂`, leading homogeneous component `T^{α₁ + α₂}`, and
exact Taylor coefficient `1` at `α₁ + α₂`. -/
theorem monic_leading_mul {R ι : Type*} [CommRing R] [IsDomain R]
    {f g : MvPowerSeries ι R} {e₁ e₂ : ℕ} {α₁ α₂ : ι →₀ ℕ}
    (hf_ord : f.order = (e₁ : ℕ∞))
    (hf_lead : f.homogeneousComponent e₁ = MvPowerSeries.monomial α₁ 1)
    (hg_ord : g.order = (e₂ : ℕ∞))
    (hg_lead : g.homogeneousComponent e₂ = MvPowerSeries.monomial α₂ 1)
    (hdeg₁ : α₁.degree = e₁) (hdeg₂ : α₂.degree = e₂) :
    (f * g).order = ((e₁ + e₂ : ℕ) : ℕ∞) ∧
      (f * g).homogeneousComponent (e₁ + e₂) = MvPowerSeries.monomial (α₁ + α₂) 1 ∧
      MvPowerSeries.coeff (α₁ + α₂) (f * g) = 1 := by
  have hord : (f * g).order = ((e₁ + e₂ : ℕ) : ℕ∞) := by
    rw [MvPowerSeries.order_mul, hf_ord, hg_ord, Nat.cast_add]
  have hlead : (f * g).homogeneousComponent (e₁ + e₂) = MvPowerSeries.monomial (α₁ + α₂) 1 := by
    rw [MvPowerSeries.homogeneousComponent_mul_of_le_order hf_ord.ge hg_ord.ge, hf_lead, hg_lead,
      MvPowerSeries.monomial_mul_monomial, mul_one]
  have hcoeff : MvPowerSeries.coeff (α₁ + α₂) (f * g) = 1 := by
    have h1 := MvPowerSeries.coeff_homogeneousComponent (e₁ + e₂) (α₁ + α₂) (f * g)
    have hdeg12 : (α₁ + α₂).degree = e₁ + e₂ := by rw [map_add, hdeg₁, hdeg₂]
    rw [hlead, MvPowerSeries.coeff_monomial_same] at h1
    simpa [hdeg12] using h1.symm
  exact ⟨hord, hlead, hcoeff⟩

/-- **Iterated Product Preservation of Monic Homogeneous Leading Components**: for `g j` with exact
orders `e j` and monic leading components `monomial (β j) 1`, `∏ j < q, g j` has exact order
`∑ j < q, e j` and monic leading component `monomial (∑ j < q, β j) 1`. -/
theorem monic_leading_prod {R ι : Type*} [CommRing R] [IsDomain R]
    (g : ℕ → MvPowerSeries ι R) (e : ℕ → ℕ) (β : ℕ → (ι →₀ ℕ)) (q : ℕ)
    (hord : ∀ j < q, (g j).order = (e j : ℕ∞))
    (hlead : ∀ j < q, (g j).homogeneousComponent (e j) = MvPowerSeries.monomial (β j) 1)
    (hdeg : ∀ j < q, (β j).degree = e j) :
    (∏ j ∈ Finset.range q, g j).order = ((∑ j ∈ Finset.range q, e j : ℕ) : ℕ∞) ∧
      (∏ j ∈ Finset.range q, g j).homogeneousComponent (∑ j ∈ Finset.range q, e j) =
        MvPowerSeries.monomial (∑ j ∈ Finset.range q, β j) 1 ∧
      (∑ j ∈ Finset.range q, β j).degree = ∑ j ∈ Finset.range q, e j := by
  induction q with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
    have h1 : (1 : MvPowerSeries ι R) = MvPowerSeries.monomial 0 (1 : R) := by
      rw [MvPowerSeries.monomial_zero_eq_C, map_one]
    have hhom1 : (1 : MvPowerSeries ι R).homogeneousComponent 0 = MvPowerSeries.monomial 0 1 := by
      classical
      ext d
      rw [MvPowerSeries.coeff_homogeneousComponent, h1, MvPowerSeries.coeff_monomial]
      by_cases hd : d = 0
      · subst hd; simp
      · have hne : d.degree ≠ 0 := fun h0 ↦ hd ((finsupp_degree_eq_zero_iff d).mp h0)
        simp [hne, hd]
    exact ⟨order_one_eq_zero, hhom1, map_zero Finsupp.degree⟩
  | succ n ih =>
    obtain ⟨ih_ord, ih_lead, ih_deg⟩ := ih (fun j hj ↦ hord j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hlead j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hdeg j (Nat.lt_succ_of_lt hj))
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    obtain ⟨hm_ord, hm_lead, -⟩ := monic_leading_mul ih_ord ih_lead (hord n (Nat.lt_succ_self n))
      (hlead n (Nat.lt_succ_self n)) ih_deg (hdeg n (Nat.lt_succ_self n))
    exact ⟨hm_ord, hm_lead, by rw [map_add, ih_deg, hdeg n (Nat.lt_succ_self n)]⟩

private lemma ideal_span_scale_eq_of_unit_entry {R α : Type*} [CommRing R] (c : R) (B : α → R)
    {a₀ : α} (hunit : IsUnit (B a₀)) :
    Ideal.span (Set.range (fun a ↦ c * B a)) = Ideal.span {c} := by
  refine le_antisymm
    (Ideal.span_le.mpr fun _ ⟨a, ha⟩ ↦ ha ▸ Ideal.mem_span_singleton.mpr ⟨B a, rfl⟩) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  obtain ⟨u, hu⟩ := hunit
  have hmul : (↑u⁻¹ : R) * (c * B a₀) ∈ Ideal.span (Set.range (fun a ↦ c * B a)) :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a₀, rfl⟩)
  have heq : (↑u⁻¹ : R) * (c * B a₀) = c := by rw [← hu, mul_left_comm, Units.inv_mul, mul_one]
  rwa [heq] at hmul

/-- **Exact Integral Power-Series Finite-Place Jet Valuation**: if `v_O : Fin d → MvPowerSeries
(Fin r) (𝓞 K)` has a unit coefficient at some `α₀` (`α₀.degree < K_ord`) and `Φ` is scaled by
nonzero `c : 𝓞 K`, then `Φ.finValuation = Real.log ((Ideal.span {c}).absNorm : ℝ)` (and
`[K : ℚ] * Real.log n` when `c = (n : 𝓞 K)`, `1 ≤ n`). -/
theorem finValuation_powerSeriesEvalHom_eq_log_absNorm {K : Type*} [Field K] [NumberField K]
    {r K_ord d : ℕ} (Φ : ArakelovEvalHom K (Fin d) (orderedJetIndexSet r K_ord))
    (htgt_frame : Φ.tgt.frame = LinearEquiv.refl K _)
    (v_O : Fin d → MvPowerSeries (Fin r) (𝓞 K)) {c : 𝓞 K} (hc : c ≠ 0)
    (hmap : Φ.toLinearMap =
      ((orderedTaylorJetMap K r K_ord).comp
        ((c : K) • powerSeriesSpanMap (fun i ↦ (v_O i).map (algebraMap (𝓞 K) K)))).comp
        Φ.src.frame.toLinearMap)
    {i₀ : Fin d} {α₀ : Fin r →₀ ℕ} (hα₀_deg : α₀.degree < K_ord)
    (hunit : IsUnit (MvPowerSeries.coeff α₀ (v_O i₀))) :
    Φ.finValuation = Real.log ((Ideal.span {c}).absNorm : ℝ) ∧
      ∀ n : ℕ, 1 ≤ n → c = (n : 𝓞 K) →
        Φ.finValuation = (Module.finrank ℚ K : ℝ) * Real.log (n : ℝ) := by
  let B : orderedJetIndexSet r K_ord × Fin d → 𝓞 K := fun q ↦
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (ofLex q.1.1)) (v_O q.2)
  let A : orderedJetIndexSet r K_ord × Fin d → 𝓞 K := fun q ↦ c * B q
  have hα₀_mem : toLex (Finsupp.equivFunOnFinite α₀) ∈ orderedJetIndexSet r K_ord := by
    rw [mem_orderedJetIndexSet_iff]
    have hdeg : ∑ i : Fin r, α₀ i = α₀.degree :=
      (Finsupp.sum_fintype α₀ (fun _ n ↦ n) (fun _ ↦ rfl)).symm
    simpa [hdeg] using hα₀_deg
  let q₀ : orderedJetIndexSet r K_ord × Fin d :=
    (⟨toLex (Finsupp.equivFunOnFinite α₀), hα₀_mem⟩, i₀)
  have hBq₀ : B q₀ = MvPowerSeries.coeff α₀ (v_O i₀) := by simp [B, q₀]
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have hq := congrFun h0 q₀; simp only [A, Pi.zero_apply, hBq₀] at hq
    exact hc ((mul_eq_zero.mp hq).resolve_right hunit.ne_zero)
  have hmat : ∀ q : orderedJetIndexSet r K_ord × Fin d,
      Φ.frameMatrix q.1 q.2 = (A q : K) := fun q ↦ by
    have hmv := congrFun (Φ.frameMatrix_mulVec (Φ.src.frame.symm (Pi.single q.2 (1 : K)))) q.1
    rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one, htgt_frame,
      LinearEquiv.refl_apply, hmap] at hmv
    simpa only [Matrix.col_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
      powerSeriesSpanMap_single, orderedTaylorJetMap_apply, MvPowerSeries.coeff_map, A, B,
      map_mul] using hmv
  have hval : Φ.finValuation = Real.log ((Ideal.span {c}).absNorm : ℝ) := by
    rw [Φ.finValuation_eq_log_absNorm_of_integral A hA_ne hmat,
      ideal_span_scale_eq_of_unit_entry c B (a₀ := q₀) (hBq₀.symm ▸ hunit)]
  refine ⟨hval, fun n _hn hcn ↦ ?_⟩
  have habs : (Ideal.span {(n : 𝓞 K)}).absNorm = n ^ Module.finrank ℚ K := by
    have hcast : (n : 𝓞 K) = algebraMap ℤ (𝓞 K) (n : ℤ) := by simp
    rw [Ideal.absNorm_span_singleton, hcast, Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank K, ← Int.natCast_pow, Int.natAbs_natCast]
  rw [hval, hcn, habs, Nat.cast_pow, Real.log_pow]

end IntegralMonicValuation

/-! ### 3. Direct Power-Series Construction of Codimension-`m` Injective Serre–Tate Filtrations -/

section DirectPowerSeriesFiltration

/-- Canonical `HermitianArakelovBundle K (Fin d)` attached to `H : HodgeSectionMetric K d r_ball`.
-/
@[expose]
def hermitianBundleOfHodgeMetric {K : Type*} [Field K] {d r_ball : ℕ}
    (H : HodgeSectionMetric K d r_ball) : HermitianArakelovBundle K (Fin d) where
  frame := H.frame
  metricPotential := hodgeSectionShift H

/-- Exact Arakelov degree, top-slope agreement with `hodgeSectionDegree` and `hodgeSectionShift`,
and interior-ball shift bound `hodgeSectionShift H ≤ H.faltingsShift` under
`0 < ballBoundaryGap H.basePoint`. -/
theorem hermitianBundleOfHodgeMetric_degree_and_topSlope {K : Type*} [Field K] [NumberField K]
    {d r_ball : ℕ} (H : HodgeSectionMetric K d r_ball) (hb : 0 < ballBoundaryGap H.basePoint) :
    (∀ U : Submodule K (Fin d → K),
        (hermitianBundleOfHodgeMetric H).degree U = hodgeSectionDegree H U) ∧
      (∀ _hd : 1 ≤ d,
        (hermitianBundleOfHodgeMetric H).topSlope = hodgeSectionShift H) ∧
      hodgeSectionShift H ≤ H.faltingsShift := by
  have hrat_nn : 0 ≤ peterssonBergmanLogRatio (H.weight : ℝ) H.basePoint :=
    ((ball_petersson_bergman_pos_and_bounds (H.weight : ℝ) hb).2.2.2
      (Nat.cast_nonneg H.weight)).2
  have hshift_le : hodgeSectionShift H ≤ H.faltingsShift := by
    change H.faltingsShift - peterssonBergmanLogRatio (H.weight : ℝ) H.basePoint ≤ _; linarith
  refine ⟨fun _ ↦ rfl, fun hd ↦ ?_, hshift_le⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  exact (hermitianBundleOfHodgeMetric H).topSlope_eq

/-- `q`-step divisor-multiplied formal power-series map `C (scale q) * (∏ j < q, g j) * τ₀ x`. -/
@[expose]
def iteratedPowerSeriesMap {R : Type*} [CommRing R] {r d : ℕ}
    (τ₀ : (Fin d → R) →ₗ[R] MvPowerSeries (Fin r) R)
    (g : ℕ → MvPowerSeries (Fin r) R) (scale : ℕ → R) (q : ℕ) :
    (Fin d → R) →ₗ[R] MvPowerSeries (Fin r) R where
  toFun x := MvPowerSeries.C (scale q) * (∏ j ∈ Finset.range q, g j) * τ₀ x
  map_add' x y := by rw [map_add, mul_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]; rw [map_smul, Algebra.smul_def, Algebra.smul_def]; ring

/-- Evaluation equation for `iteratedPowerSeriesMap`. -/
@[simp]
theorem iteratedPowerSeriesMap_apply {R : Type*} [CommRing R] {r d : ℕ}
    (τ₀ : (Fin d → R) →ₗ[R] MvPowerSeries (Fin r) R)
    (g : ℕ → MvPowerSeries (Fin r) R) (scale : ℕ → R) (q : ℕ) (x : Fin d → R) :
    iteratedPowerSeriesMap τ₀ g scale q x =
      MvPowerSeries.C (scale q) * (∏ j ∈ Finset.range q, g j) * τ₀ x := rfl

/-- Exact vanishing-order shift of `iteratedPowerSeriesMap`: multiplying by `scale q ≠ 0` and
`∏ j < q, g j` (with `(g j).order = e j`) shifts every formal vanishing order by `∑ j < q, e j`. -/
theorem iteratedPowerSeriesMap_order_eq {R : Type*} [CommRing R] [IsDomain R] {r d : ℕ}
    (τ₀ : (Fin d → R) →ₗ[R] MvPowerSeries (Fin r) R)
    (g : ℕ → MvPowerSeries (Fin r) R) (e : ℕ → ℕ) (scale : ℕ → R) (q : ℕ)
    (hscale : scale q ≠ 0) (hg : ∀ j < q, (g j).order = (e j : ℕ∞)) (x : Fin d → R) :
    (iteratedPowerSeriesMap τ₀ g scale q x).order =
      ((∑ j ∈ Finset.range q, e j : ℕ) : ℕ∞) + (τ₀ x).order := by
  have hprod : ∀ n : ℕ, (∀ j < n, (g j).order = (e j : ℕ∞)) →
      (∏ j ∈ Finset.range n, g j).order = ((∑ j ∈ Finset.range n, e j : ℕ) : ℕ∞) := by
    intro n
    induction n with
    | zero => intro _; simpa using (order_one_eq_zero (R := R) (ι := Fin r))
    | succ k ih =>
      intro hgk
      rw [Finset.prod_range_succ, Finset.sum_range_succ, MvPowerSeries.order_mul,
        ih (fun j hj ↦ hgk j (Nat.lt_succ_of_lt hj)), hgk k (Nat.lt_succ_self k), Nat.cast_add]
  rw [iteratedPowerSeriesMap_apply, MvPowerSeries.order_mul, MvPowerSeries.order_mul,
    order_C_eq_zero hscale, zero_add, hprod q hg]

/-- **Arbitrary-Rank Non-Endomorphic Hodge-to-Serre–Tate Taylor Jet Bost Bound**: for any rank
`d ≥ 1`, truncation order `K_jet ≥ 1`, interior-ball `H : HodgeSectionMetric K d r_ball`
(`0 < ballBoundaryGap H.basePoint`), guarded jet parameters `1 ≤ R_ten` and
`∀ σ ∈ cmInflatedSubgroup ιK, 1 ≤ ν σ`, and injective formal Taylor jet evaluation
`orderedTaylorJetMap K r K_jet ∘ τ` into `serreTateJetBundle`, proves the non-endomorphic
Bost–Arakelov slope inequality, exact Bruinier–Stirling target-slope expansion, interior-ball shift
bound `hodgeSectionShift H ≤ H.faltingsShift`, and strict metric-rescaling sensitivity. -/
theorem hodgeMetricToTaylorJetHom_bost_bound.{u, v}
    {K_quad E : Type u} [Field K_quad] [Field E] [NumberField E] [Algebra ℚ K_quad]
    {K : Type v} [Field K] [NumberField K]
    {d r r_ball K_jet : ℕ} (hd : 1 ≤ d) (hK_jet : 1 ≤ K_jet)
    (H : HodgeSectionMetric K d r_ball) (hb : 0 < ballBoundaryGap H.basePoint)
    (g_tgt : (orderedJetIndexSet r K_jet → K) ≃ₗ[K] (orderedJetIndexSet r K_jet → K))
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K_quad →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    (baseShift : ℝ)
    (τ : (Fin d → K) →ₗ[K] MvPowerSeries (Fin r) K)
    (hinj : Function.Injective ((orderedTaylorJetMap K r K_jet).comp τ)) :
    let Φ : ArakelovEvalHom K (Fin d) (orderedJetIndexSet r K_jet) :=
      { src := hermitianBundleOfHodgeMetric H
        tgt := serreTateJetBundle K (orderedJetIndexSet r K_jet) g_tgt D hD ιK R_ten K_ord ν
          baseShift
        toLinearMap := (orderedTaylorJetMap K r K_jet).comp τ }
    Φ.finValuation - Φ.metrizedArchLogNorm ≤
        bruinierJetPotential D hD ιK R_ten K_ord ν + baseShift - hodgeSectionShift H ∧
      Φ.slopeDiff =
        bruinierJetPotential D hD ιK R_ten K_ord ν + baseShift - hodgeSectionShift H ∧
      Φ.tgt.topSlope =
        normMain D hD ιK R_ten K_ord ν - stirlingEntropy ((K_ord : ℝ) / (R_ten : ℝ)) -
          tensorStirlingDefect R_ten K_ord + baseShift ∧
      hodgeSectionShift H ≤ H.faltingsShift ∧
      ∀ {δ_src δ_tgt : ℝ}, δ_src ≠ δ_tgt →
        (Φ.rescaleMetrics δ_src δ_tgt).slopeDiff ≠ Φ.slopeDiff ∧
          (Φ.rescaleMetrics δ_src δ_tgt).metrizedArchLogNorm ≠ Φ.metrizedArchLogNorm := by
  dsimp only
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (orderedJetIndexSet r K_jet) :=
    (orderedJetIndexSet_nonempty hK_jet).to_subtype
  set Φ : ArakelovEvalHom K (Fin d) (orderedJetIndexSet r K_jet) :=
    { src := hermitianBundleOfHodgeMetric H
      tgt := serreTateJetBundle K (orderedJetIndexSet r K_jet) g_tgt D hD ιK R_ten K_ord ν
        baseShift
      toLinearMap := (orderedTaylorJetMap K r K_jet).comp τ }
  have hbost := (Φ.bost_arakelov_slope_inequality hinj).2.1
  have hH_props := hermitianBundleOfHodgeMetric_degree_and_topSlope H hb
  have hsrc : Φ.src.topSlope = hodgeSectionShift H := hH_props.2.1 hd
  have htgt : Φ.tgt.topSlope = bruinierJetPotential D hD ιK R_ten K_ord ν + baseShift :=
    serreTateJetBundle_topSlope g_tgt D hD ιK R_ten K_ord ν baseShift
  have hnm := normMain_eq_entropy_add_defect_add_bruinierJetPotential D hD ιK hR K_ord hν_pos
  have hdiff : Φ.slopeDiff =
      bruinierJetPotential D hD ιK R_ten K_ord ν + baseShift - hodgeSectionShift H := by
    change Φ.tgt.topSlope - Φ.src.topSlope = _
    rw [htgt, hsrc]
  rw [hsrc, htgt] at hbost
  exact ⟨hbost, hdiff, by rw [htgt, hnm]; ring, hH_props.2.2,
    fun hne ↦ Φ.nonEndomorphic_rescaleMetrics_ne hne⟩

/-- **Ambient Codimension-`m` Strict Jet Flag with Injective Truncated Evaluations**: given formal
power series `v : Fin (m + d) → MvPowerSeries (Fin r) K` with strictly increasing vanishing orders
`ord : Fin (m + d) → ℕ` all `< K_ord`, the CM-point filtration `F q` forms a strict codimension-`m`
descending flag `F m < ... < F 1 < F 0 = ⊤` with `finrank K (F q) = m + d - q` and injectivity of
`orderedTaylorJetMap K r K_ord ∘ powerSeriesSpanMap v` restricted to every `F q`. -/
theorem ambient_codimension_m_jet_flag {K : Type*} [Field K] {r m d K_ord : ℕ}
    (v : Fin (m + d) → MvPowerSeries (Fin r) K) (ord : Fin (m + d) → ℕ)
    (hord : ∀ i, (v i).order = (ord i : ℕ∞)) (hmono : StrictMono ord)
    (hK : ∀ i, ord i < K_ord) :
    let stepOrd : ℕ → ℕ := fun j ↦
      if h : j < m + d then ord ⟨j, h⟩ + 1 else K_ord
    let F : ℕ → Submodule K (Fin (m + d) → K) :=
      cmJetFiltration (fun j ↦ (taylorJetMap K (stepOrd j)).comp (powerSeriesSpanMap v))
    F 0 = ⊤ ∧
      (∀ q ≤ m, Module.finrank K (F q) = m + d - q) ∧
      (∀ q < m, F (q + 1) < F q) ∧
      Module.finrank K (⊤ : Submodule K (Fin (m + d) → K)) - Module.finrank K (F m) = m ∧
      ∀ q ≤ m, Function.Injective
        (((orderedTaylorJetMap K r K_ord).comp (powerSeriesSpanMap v)).comp (F q).subtype) := by
  dsimp only
  let stepOrd : ℕ → ℕ := fun j ↦ if h : j < m + d then ord ⟨j, h⟩ + 1 else K_ord
  let F : ℕ → Submodule K (Fin (m + d) → K) :=
    cmJetFiltration (fun j ↦ (taylorJetMap K (stepOrd j)).comp (powerSeriesSpanMap v))
  have hchar : ∀ q ≤ m, F q =
      Submodule.span K (Set.range (fun k : Fin (m + d - q) ↦
        Pi.single (M := fun _ : Fin (m + d) ↦ K) ⟨q + k.1, by omega⟩ (1 : K))) := by
    intro q hqm; ext x; rw [cmJetFiltration_taylorJet_mem_iff]
    constructor
    · intro hall
      have hzero_lt : ∀ i : Fin (m + d), i.1 < q → x i = 0 := fun i hi ↦ by
        by_contra hxi
        have hx_ne : x ≠ 0 := fun h0 ↦ hxi (by simpa using congrFun h0 i)
        obtain ⟨i₀, -, htot, hmin⟩ := powerSeriesSpanMap_order_eq_min hord hmono.injective hx_ne
        have hi₀_lt_q : i₀.1 < q := by
          by_contra hge; exact not_lt_of_ge (hmin i hxi) (hmono (Fin.mk_lt_mk.mpr (by omega)))
        have hstep := hall i₀.1 hi₀_lt_q
        have hso : stepOrd i₀.1 = ord i₀ + 1 := by simp [stepOrd, i₀.2]
        rw [hso, htot] at hstep
        have : ord i₀ + 1 ≤ ord i₀ := Nat.cast_le.mp hstep; omega
      have hx_sum : x = ∑ k : Fin (m + d - q),
          x ⟨q + k.1, by omega⟩ •
            Pi.single (M := fun _ : Fin (m + d) ↦ K) ⟨q + k.1, by omega⟩ (1 : K) := by
        ext i; rw [Finset.sum_apply]
        by_cases hi : i.1 < q
        · rw [hzero_lt i hi]; symm
          refine Finset.sum_eq_zero fun k _ ↦ by
            have hne : i ≠ ⟨q + k.1, by omega⟩ := fun heq ↦ by
              have : i.1 = q + k.1 := congrArg Fin.val heq; omega
            simp [Pi.single_eq_of_ne hne]
        · let k₀ : Fin (m + d - q) := ⟨i.1 - q, by omega⟩
          rw [Finset.sum_eq_single k₀]
          · have hk₀_eq : (⟨q + k₀.1, by omega⟩ : Fin (m + d)) = i :=
              Fin.ext (by simp only [k₀]; omega)
            rw [hk₀_eq]; simp
          · intro k _ hkk₀
            have hne : i ≠ ⟨q + k.1, by omega⟩ := fun heq ↦ hkk₀ (Fin.ext (by
              have : i.1 = q + k.1 := congrArg Fin.val heq; simp only [k₀]; omega))
            simp [Pi.single_eq_of_ne hne]
          · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
      rw [hx_sum]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · intro hx_span j hj
      have hj_lt : j < m + d := by omega
      have hsoj : stepOrd j = ord ⟨j, hj_lt⟩ + 1 := by simp [stepOrd, hj_lt]
      rw [hsoj]
      by_cases hx0 : x = 0
      · rw [hx0, map_zero, MvPowerSeries.order_zero]; exact le_top
      · obtain ⟨i₀, hxi₀, htot, -⟩ := powerSeriesSpanMap_order_eq_min hord hmono.injective hx0
        have hi₀_ge : q ≤ i₀.1 := by
          by_contra hlt_q
          have hker_le : Submodule.span K (Set.range (fun k : Fin (m + d - q) ↦
              Pi.single (M := fun _ : Fin (m + d) ↦ K) ⟨q + k.1, by omega⟩ (1 : K))) ≤
              LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin (m + d) ↦ K) i₀) := by
            rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
            exact Pi.single_eq_of_ne (fun heq ↦ by
              have : i₀.1 = q + k.1 := congrArg Fin.val heq; omega) _
          exact hxi₀ (LinearMap.mem_ker.mp (hker_le hx_span))
        rw [htot]; exact Nat.cast_le.mpr (Nat.succ_le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega))))
  have hdim : ∀ q ≤ m, Module.finrank K (F q) = m + d - q := fun q hqm ↦ by
    rw [hchar q hqm]
    let b : Fin (m + d - q) → (Fin (m + d) → K) := fun k ↦
      Pi.single (M := fun _ : Fin (m + d) ↦ K) ⟨q + k.1, by omega⟩ (1 : K)
    have hli : LinearIndependent K b := Fintype.linearIndependent_iff.mpr fun c hc k ↦ by
      have hk := congrFun hc ⟨q + k.1, by omega⟩
      rw [Finset.sum_apply, Finset.sum_eq_single k] at hk
      · simpa [b] using hk
      · intro l _ hlk
        have hne : (⟨q + k.1, by omega⟩ : Fin (m + d)) ≠ ⟨q + l.1, by omega⟩ := fun heq ↦
          hlk (Fin.ext (by have : q + k.1 = q + l.1 := congrArg Fin.val heq; omega))
        simp [b, Pi.single_eq_of_ne hne]
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hstrict : ∀ q < m, F (q + 1) < F q := fun q hq ↦
    lt_of_le_of_ne ((cmJetFiltration_antitone_and_codim_le _).1 (Nat.le_succ q)) fun heq ↦ by
      have h1 := hdim (q + 1) (Nat.succ_le_of_lt hq)
      have h2 := hdim q hq.le
      rw [heq] at h1; omega
  have hcodim : Module.finrank K (⊤ : Submodule K (Fin (m + d) → K)) - Module.finrank K (F m) = m :=
    by rw [finrank_top, Module.finrank_fin_fun, hdim m le_rfl]; omega
  have hinj_top :=
    (taylorJetEval_injective_iff_of_distinct_orders hord hmono.injective K_ord).2.2.mpr hK
  exact ⟨cmJetFiltration_zero _, hdim, hstrict, hcodim,
    fun q _ ↦ hinj_top.comp Subtype.val_injective⟩

end DirectPowerSeriesFiltration

/-! ### 4. Concrete `0`-Binder Non-Vacuity Witnesses and Drop-One-Hypothesis Sharpness Tests -/

section NonVacuityAndSharpness

private def denseBasisSeries (R : Type*) [CommRing R] : Fin 2 → MvPowerSeries (Fin 2) R
  | 0 => MvPowerSeries.monomial 0 1 +
      MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1
  | 1 => MvPowerSeries.monomial (Finsupp.single 0 1) 1 +
      MvPowerSeries.monomial (Finsupp.single 1 2) 1
private def denseDivisorSeries (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.monomial (Finsupp.single 0 1) 1 +
    MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1

private lemma denseBasisSeries_zero_props (R : Type*) [CommRing R] [IsDomain R] :
    (denseBasisSeries R 0).order = (0 : ℕ∞) ∧
      (denseBasisSeries R 0).homogeneousComponent 0 = MvPowerSeries.monomial 0 1 := by
  have hord0 : (MvPowerSeries.monomial (0 : Fin 2 →₀ ℕ) (1 : R)).order = 0 := by
    rw [MvPowerSeries.order_monomial_of_ne_zero one_ne_zero]; simp
  have hord2 : (MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
      (1 : R)).order = 2 := by
    rw [MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, map_add, Finsupp.degree_single,
      Finsupp.degree_single]; norm_num
  refine ⟨by rw [denseBasisSeries,
      MvPowerSeries.order_add_of_order_ne (by rw [hord0, hord2]; decide), hord0, hord2]; rfl, ?_⟩
  ext d; rw [MvPowerSeries.coeff_homogeneousComponent, denseBasisSeries, map_add,
    MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
  by_cases hd : d = 0
  · subst hd
    have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
      simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp [hne]
  · have hne0 : d.degree ≠ 0 := fun h0 ↦ hd ((finsupp_degree_eq_zero_iff d).mp h0)
    simp [hne0, hd]

private lemma denseBasisSeries_one_order (R : Type*) [CommRing R] [IsDomain R] :
    (denseBasisSeries R 1).order = (1 : ℕ∞) := by
  have h1 : (MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 1) (1 : R)).order = 1 := by
    rw [MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single]; rfl
  have h2 : (MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 2) (1 : R)).order = 2 := by
    rw [MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single]; rfl
  rw [denseBasisSeries, MvPowerSeries.order_add_of_order_ne (by rw [h1, h2]; decide), h1, h2]; rfl

private lemma denseBasisSeries_tau0_inj (K : Type*) [Field K] :
    Function.Injective ((taylorJetMap K 2).comp (powerSeriesSpanMap (denseBasisSeries K))) := by
  have hord : ∀ i : Fin 2, (denseBasisSeries K i).order = ((i.1 : ℕ) : ℕ∞) := fun i ↦ by
    fin_cases i; exacts [(denseBasisSeries_zero_props K).1, denseBasisSeries_one_order K]
  exact (taylorJetEval_injective_iff_of_distinct_orders hord Fin.val_injective 2).2.1.mpr (·.2)

private lemma ballBoundaryGap_half_eq : ballBoundaryGap (![(1 / 2 : ℂ)] : Fin 1 → ℂ) = 3 / 4 := by
  have hnorm : ‖(![(1 / 2 : ℂ)] : Fin 1 → ℂ) 0‖ = (1 / 2 : ℝ) := by simp
  rw [(unitaryOneBall_metric_identities 0 _).1, hnorm]
  change (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = _; norm_num

private lemma ballBoundaryGap_half_pos :
    0 < ballBoundaryGap (![(1 / 2 : ℂ)] : Fin 1 → ℂ) := by rw [ballBoundaryGap_half_eq]; norm_num
/-- Non-vacuity witness 1: verifies a codimension-`3` flag in `ℚ^5` and
`hodgeMetricToTaylorJetHom_bost_bound` over `QuadNeg3 ↪ CyclotomicField 12 ℚ` (`w = 2`,
`z = ![1 / 2]`) with metric rescaling sensitivity. -/
private example :
    let E := CyclotomicField 12 ℚ
    let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
    let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by decide)
    let hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
    let ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E := quadNeg3ToCyclotomicTwelve
    let H₀ : HodgeSectionMetric _root_.UnitaryShimura.QuadNeg3 2 1 :=
      ⟨LinearEquiv.refl _ _, 2, ![(1 / 2 : ℂ)], ballBoundaryGap_half_pos, 8⟩
    let τ₀ := powerSeriesSpanMap (denseBasisSeries _root_.UnitaryShimura.QuadNeg3)
    let Φ₀ : ArakelovEvalHom _root_.UnitaryShimura.QuadNeg3 (Fin 2) (orderedJetIndexSet 2 2) :=
      { src := hermitianBundleOfHodgeMetric H₀
        tgt := serreTateJetBundle _root_.UnitaryShimura.QuadNeg3 (orderedJetIndexSet 2 2)
          (LinearEquiv.refl _ _) 3 hD3 ιK 1 2 (fun _ ↦ 1) 1
        toLinearMap := (orderedTaylorJetMap _root_.UnitaryShimura.QuadNeg3 2 2).comp τ₀ }
    (∃ flag : ℕ → Submodule ℚ (Fin 5 → ℚ),
        flag 0 = ⊤ ∧ Module.finrank ℚ (flag 3) = 2 ∧
        flag 3 < flag 2 ∧ flag 2 < flag 1 ∧ flag 1 < flag 0) ∧
      Φ₀.finValuation - Φ₀.metrizedArchLogNorm ≤
        bruinierJetPotential 3 hD3 ιK 1 2 (fun _ ↦ 1) + 1 - hodgeSectionShift H₀ ∧
      hodgeSectionShift H₀ ≤ 8 ∧
      (Φ₀.rescaleMetrics 0 1).slopeDiff ≠ Φ₀.slopeDiff := by
  intro E _instCyc _instAb _instCM hD3 ιK H₀ τ₀ Φ₀
  let v5 : Fin (3 + 2) → MvPowerSeries (Fin 2) ℚ :=
    fun i ↦ MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) i.1) (1 : ℚ)
  have hv5_ord : ∀ i : Fin (3 + 2), (v5 i).order = ((i.1 : ℕ) : ℕ∞) := fun i ↦ by
    change (MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) i.1) (1 : ℚ)).order = _
    rw [MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single]
  have hflag := ambient_codimension_m_jet_flag (K := ℚ) (r := 2) (m := 3) (d := 2) (K_ord := 5)
    v5 (fun i ↦ i.1) hv5_ord (fun _ _ h ↦ h) (fun i ↦ i.2)
  let KQ := _root_.UnitaryShimura.QuadNeg3
  have hinj_ord2 : Function.Injective ((orderedTaylorJetMap KQ 2 2).comp τ₀) :=
    (orderedTaylorJetMap_injective_comp_iff τ₀).mpr ⟨denseBasisSeries_tau0_inj KQ, fun x hx ↦ by
      by_contra hnot; rw [not_lt] at hnot
      exact hx ((denseBasisSeries_tau0_inj KQ) ((LinearMap.mem_ker.mp
        ((mem_ker_taylorJetMap_iff_le_order 2 (τ₀ x)).mpr hnot)).trans (map_zero _).symm))⟩
  have hbost0 := hodgeMetricToTaylorJetHom_bost_bound (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
    H₀ ballBoundaryGap_half_pos (LinearEquiv.refl _ _) 3 hD3 ιK (R_ten := 1) le_rfl 2
    (ν := fun _ ↦ 1) (fun _ _ ↦ le_rfl) 1 τ₀ hinj_ord2
  exact ⟨⟨_, hflag.1, hflag.2.1 3 le_rfl, hflag.2.2.1 2 (by decide),
    hflag.2.2.1 1 (by decide), hflag.2.2.1 0 (by decide)⟩,
    hbost0.1, hbost0.2.2.2.1, (hbost0.2.2.2.2 (by norm_num : (0 : ℝ) ≠ 1)).1⟩


/-- Drop-one-hypothesis sharpness tests: (1) `ord 1 = K_ord = 2` on `(1, X₀²)` fails at `2` but
passes at `3`; (2) colliding orders `v₀ = v₁ = X₀` fail at all orders; (3) `scale 0 = 0` fails. -/
private example :
    let v₁ : Fin 2 → MvPowerSeries (Fin 2) ℚ :=
      ![MvPowerSeries.monomial 0 1, MvPowerSeries.monomial (Finsupp.single 0 2) 1]
    let v₂ : Fin 2 → MvPowerSeries (Fin 2) ℚ :=
      fun _ ↦ MvPowerSeries.monomial (Finsupp.single 0 1) 1
    let f₀ : (Fin 2 → ℚ) →ₗ[ℚ] (orderedJetIndexSet 2 3 → ℚ) :=
      (orderedTaylorJetMap ℚ 2 3).comp
        (iteratedPowerSeriesMap (powerSeriesSpanMap (denseBasisSeries ℚ))
          (fun _ ↦ denseDivisorSeries ℚ) (fun _ ↦ 0) 0)
    ¬ Function.Injective ((orderedTaylorJetMap ℚ 2 2).comp (powerSeriesSpanMap v₁)) ∧
      Function.Injective ((orderedTaylorJetMap ℚ 2 3).comp (powerSeriesSpanMap v₁)) ∧
      (∀ k, ¬ Function.Injective ((orderedTaylorJetMap ℚ 2 k).comp (powerSeriesSpanMap v₂))) ∧
      ¬ Function.Injective f₀ := by
  intro v₁ v₂ f₀
  let ord : Fin 2 → ℕ := ![0, 2]
  have hord : ∀ i : Fin 2, (v₁ i).order = (ord i : ℕ∞) := fun i ↦ by
    fin_cases i
    · change (MvPowerSeries.monomial (0 : Fin 2 →₀ ℕ) (1 : ℚ)).order = 0
      rw [MvPowerSeries.order_monomial_of_ne_zero one_ne_zero]; simp
    · change (MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 2) (1 : ℚ)).order = 2
      rw [MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single]; rfl
  have hinj_ord : Function.Injective ord := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ord]
  refine ⟨fun h2 ↦ by
      have hlt := (taylorJetEval_injective_iff_of_distinct_orders hord hinj_ord 2).2.2.mp h2 1
      simp [ord] at hlt,
    (taylorJetEval_injective_iff_of_distinct_orders hord hinj_ord 3).2.2.mpr
      (fun i ↦ by fin_cases i <;> simp [ord]),
    fun K_ord hinj ↦ by
      have hspan : powerSeriesSpanMap v₂ ![1, -1] = 0 := by
        simp [powerSeriesSpanMap, Fin.sum_univ_two, v₂]
      have h0 : ((orderedTaylorJetMap ℚ 2 K_ord).comp (powerSeriesSpanMap v₂)) ![1, -1] =
          ((orderedTaylorJetMap ℚ 2 K_ord).comp (powerSeriesSpanMap v₂)) 0 := by
        simp [LinearMap.comp_apply, hspan]
      simpa using congrFun (hinj h0) 0,
    fun hinj ↦ by
      have h0 : f₀ ![1, 0] = f₀ 0 := by
        simp [f₀, iteratedPowerSeriesMap]
      simpa using congrFun (hinj h0) 0⟩

end NonVacuityAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SerreTateInjective
