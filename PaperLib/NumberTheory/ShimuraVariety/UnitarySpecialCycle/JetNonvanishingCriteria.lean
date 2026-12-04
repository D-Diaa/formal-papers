/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Order
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SerreTateMetric
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryHodgeSection

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Vanishing Criteria for Integral Unitary Hodge Sections on CM-Point Jet Strata

Develops textbook non-vanishing criteria for global integral holomorphic sections of automorphic
Hodge bundles `ω^w` evaluated along CM-point Taylor jet strata on unitary `U(n, 1)` PEL models,
uniting formal multivariate power-series vanishing orders (`MvPowerSeries.order`), truncated
Serre–Tate jet spaces (`SerreTateMetric.jetIndexSet`, `cmJetFiltration`), adelic Hermitian Hodge
metrics (`UnitaryHodgeSection.HodgeSectionMetric`) on the open unit ball
(`0 < ballBoundaryGap H.basePoint`), and a complex-analytic-to-formal Taylor bridge on
preconnected domains of `ℂ^r`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Formal Multivariate Taylor Jet Strata and Vanishing-Order Equivalence**:
   `jetStratumSet`, `taylorJetMap`, `stratumJetMap`, `jetTruncationMap`, exact kernel-order and
   lowest-stratum equivalences, order invariance under injective base change `φ : R →+* S`,
   equivalence with `serreTateJetNormSq > 0`, multiplicative/tensor-power non-vanishing, and
   modulo-`I` criteria.
2. **Codimension-Controlled Lowest Non-Vanishing Taylor Jet Order**:
   `cmJetFiltration` (`cmJetFiltration_zero`, `cmJetFiltration_succ`,
   `cmJetFiltration_antitone_and_codim_le`), `cmJetFiltration_taylorJet_mem_iff`,
   `exists_min_jetOrder_of_injective`, `exists_integral_lift_preserving_order`, and
   `exists_integral_hodgeSection_codim_sandwich` (under the open-ball guard
   `0 < ballBoundaryGap H.basePoint`).
3. **Analytic-to-Formal Bridge on Unitary `U(n, 1)` PEL Ball Families**:
   `formalMultilinearToMvPowerSeries`, `coeff_zero_formalMultilinearToMvPowerSeries`,
   `formalMultilinearToMvPowerSeries_eval_homog`, and `analyticOnNhd_formalTaylor_injective`
   (identity theorem on preconnected domains of `ℂ^r`).

## Main definitions

* `jetStratumSet`, `taylorJetMap`, `stratumJetMap`, `jetTruncationMap`, `cmJetFiltration`,
  `formalMultilinearToMvPowerSeries`.

## Main results

* `mem_jetStratumSet_iff`, `jetIndexSet_succ_eq_union_stratum`, `card_jetStratumSet_fin_one`,
  `card_jetStratumSet_fin_two`, `taylorJetMap_apply`, `stratumJetMap_apply`,
  `jetTruncationMap_apply`, `jetTruncationMap_comp_taylorJetMap`, `taylorJetMap_surjective`,
  `stratumJetMap_surjective`, `mem_ker_taylorJetMap_iff_le_order`,
  `taylorJetMap_ne_zero_iff_order_lt`, `stratumJetMap_ne_zero_iff_order_eq`,
  `order_map_eq_of_injective`, `taylorJetMap_serreTateJetNormSq_pos_iff`,
  `order_mul_and_stratum_nonvanishing`, `order_pow_and_stratum_nonvanishing`,
  `order_map_quotient_le_of_coeff_notMem`.
* `cmJetFiltration_zero`, `cmJetFiltration_succ`, `cmJetFiltration_antitone_and_codim_le`,
  `cmJetFiltration_taylorJet_mem_iff`, `cmJetFiltration_taylorJet_succ_mem_iff`,
  `exists_min_jetOrder_of_injective`, `exists_integral_lift_preserving_order`,
  `exists_integral_hodgeSection_codim_sandwich`.
* `coeff_zero_formalMultilinearToMvPowerSeries`, `formalMultilinearToMvPowerSeries_eval_homog`,
  `analyticOnNhd_formalTaylor_injective`.

## References

* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS
  **93** (2001), 161–221. MR1863738.
* N. M. Katz, *Serre–Tate local moduli*, Lecture Notes in Math. **868**, Springer, Berlin (1981),
  138–202.
* D. Mumford, *On the equations defining abelian varieties. I*, Invent. Math. **1** (1966),
  287–354.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
  DOI: 10.24033/ast.1126.

## Tags

Serre-Tate jets, Taylor expansion, vanishing order, unitary Shimura variety, Hodge sections,
CM points, codimension filtration, non-vanishing criteria, analytic bridge
-/

public noncomputable section

open NumberField Submodule
open PaperLib.SerreTateMetric
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeMetricComparison
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryHodgeSection
open scoped BigOperators NumberField Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.JetNonvanishingCriteria

/-! ### 1. Formal Multivariate Taylor Jet Strata and Vanishing-Order Equivalence -/

section TaylorJetStrata

private lemma degree_equivFunOnFinite_symm {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    (Finsupp.equivFunOnFinite.symm α).degree = ∑ i : ι, α i := by
  classical
  change (Finsupp.equivFunOnFinite.symm α).sum (fun _ n ↦ n) = ∑ i : ι, α i
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  rfl

private lemma degree_eq_sum_equivFunOnFinite {ι : Type*} [Fintype ι] (d : ι →₀ ℕ) :
    d.degree = ∑ i : ι, Finsupp.equivFunOnFinite d i := by
  classical
  change d.sum (fun _ n ↦ n) = ∑ i : ι, d i
  exact Finsupp.sum_fintype d (fun _ n ↦ n) (fun _ ↦ rfl)

/-- Homogeneous degree-`k` multi-index stratum inside `jetIndexSet ι (k + 1)`, consisting of all
multi-indices `α : ι → ℕ` of exact total order `∑ i, α i = k`. -/
@[expose]
def jetStratumSet (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Finset (ι → ℕ) :=
  (jetIndexSet ι (k + 1)).filter (fun α ↦ ∑ i : ι, α i = k)

/-- Exact membership characterization of `jetStratumSet ι k`. -/
theorem mem_jetStratumSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {α : ι → ℕ} :
    α ∈ jetStratumSet ι k ↔ ∑ i : ι, α i = k := by
  simp only [jetStratumSet, Finset.mem_filter, mem_jetIndexSet_iff, and_iff_right_iff_imp]
  intro h; omega

/-- Disjoint union decomposition `jetIndexSet ι (k + 1) = jetIndexSet ι k ∪ jetStratumSet ι k`
and exact cardinality recursion. -/
theorem jetIndexSet_succ_eq_union_stratum (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    jetIndexSet ι (k + 1) = jetIndexSet ι k ∪ jetStratumSet ι k ∧
      Disjoint (jetIndexSet ι k) (jetStratumSet ι k) ∧
      (jetIndexSet ι (k + 1)).card = (jetIndexSet ι k).card + (jetStratumSet ι k).card := by
  have hunion : jetIndexSet ι (k + 1) = jetIndexSet ι k ∪ jetStratumSet ι k := by
    ext α; simp only [mem_jetIndexSet_iff, Finset.mem_union, mem_jetStratumSet_iff]; omega
  have hdisj : Disjoint (jetIndexSet ι k) (jetStratumSet ι k) := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    rw [mem_jetIndexSet_iff] at h1; rw [mem_jetStratumSet_iff] at h2; omega
  exact ⟨hunion, hdisj, by rw [hunion, Finset.card_union_of_disjoint hdisj]⟩

/-- In dimension `1` (`ι = Fin 1`), every homogeneous jet stratum has cardinality `1`. -/
@[simp]
theorem card_jetStratumSet_fin_one (k : ℕ) : (jetStratumSet (Fin 1) k).card = 1 := by
  have h := (jetIndexSet_succ_eq_union_stratum (Fin 1) k).2.2
  rw [card_jetIndexSet_fin_one, card_jetIndexSet_fin_one] at h; omega

/-- In dimension `2` (`ι = Fin 2`), the homogeneous degree-`k` jet stratum has cardinality
`k + 1`. -/
@[simp]
theorem card_jetStratumSet_fin_two (k : ℕ) : (jetStratumSet (Fin 2) k).card = k + 1 := by
  have h := (jetIndexSet_succ_eq_union_stratum (Fin 2) k).2.2
  rw [card_jetIndexSet_fin_two, card_jetIndexSet_fin_two] at h
  have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)] at h; omega

/-- Canonical `R`-linear truncated Taylor jet extraction map sending a formal multivariate power
series `f : MvPowerSeries ι R` to its coefficients on `jetIndexSet ι K_ord`. -/
@[expose]
def taylorJetMap (R : Type*) {ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (K_ord : ℕ) : MvPowerSeries ι R →ₗ[R] (jetIndexSet ι K_ord → R) where
  toFun f α := MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α.1) f
  map_add' f g := funext fun _ ↦ map_add (MvPowerSeries.coeff _) f g
  map_smul' c f := funext fun _ ↦ map_smul (MvPowerSeries.coeff _) c f

/-- Evaluation equation for `taylorJetMap`. -/
@[simp]
theorem taylorJetMap_apply (R : Type*) {ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (K_ord : ℕ) (f : MvPowerSeries ι R) (α : jetIndexSet ι K_ord) :
    taylorJetMap R K_ord f α = MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α.1) f :=
  rfl

/-- Canonical `R`-linear order-`k` homogeneous Taylor jet stratum extraction map. -/
@[expose]
def stratumJetMap (R : Type*) {ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (k : ℕ) : MvPowerSeries ι R →ₗ[R] (jetStratumSet ι k → R) where
  toFun f α := MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α.1) f
  map_add' f g := funext fun _ ↦ map_add (MvPowerSeries.coeff _) f g
  map_smul' c f := funext fun _ ↦ map_smul (MvPowerSeries.coeff _) c f

/-- Evaluation equation for `stratumJetMap`. -/
@[simp]
theorem stratumJetMap_apply (R : Type*) {ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (k : ℕ) (f : MvPowerSeries ι R) (α : jetStratumSet ι k) :
    stratumJetMap R k f α = MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α.1) f :=
  rfl

/-- Canonical `R`-linear truncation projection from order-`< K₂` truncated Serre–Tate jets
`(jetIndexSet ι K₂ → R)` to order-`< K₁` jets `(jetIndexSet ι K₁ → R)` for `K₁ ≤ K₂`. -/
@[expose]
def jetTruncationMap (R : Type*) {ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (jetIndexSet ι K₂ → R) →ₗ[R] (jetIndexSet ι K₁ → R) where
  toFun j α := j ⟨α.val, jetIndexSet_mono hK α.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `jetTruncationMap`. -/
@[simp]
theorem jetTruncationMap_apply (R : Type*) {ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (j : jetIndexSet ι K₂ → R) (α : jetIndexSet ι K₁) :
    jetTruncationMap R hK j α = j ⟨α.val, jetIndexSet_mono hK α.property⟩ :=
  rfl

/-- Compatibility of `taylorJetMap` with `jetTruncationMap`. -/
theorem jetTruncationMap_comp_taylorJetMap (R : Type*) {ι : Type*} [CommSemiring R]
    [Fintype ι] [DecidableEq ι] {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    (jetTruncationMap R (ι := ι) hK).comp (taylorJetMap R K₂) = taylorJetMap R K₁ := by
  ext f α; simp [jetTruncationMap_apply, taylorJetMap_apply]

private lemma coeff_monomial_sum_attach {R ι : Type*} [CommSemiring R] [Finite ι]
    (S : Finset (ι → ℕ)) (j : S → R) (α : S) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α.1)
      (∑ β ∈ S.attach, MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm β.1) (j β)) = j α := by
  rw [map_sum, Finset.sum_eq_single α]
  · exact MvPowerSeries.coeff_monomial_same _ _
  · intro β _ hβα
    exact MvPowerSeries.coeff_monomial_ne
      (fun heq ↦ hβα (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective heq.symm))) _
  · intro hmem; exact absurd (Finset.mem_attach _ α) hmem

/-- Surjectivity of `taylorJetMap R K_ord`: every prescribed truncated jet on `jetIndexSet ι K_ord`
is realized by an explicit finite sum of monomials in `MvPowerSeries ι R`. -/
theorem taylorJetMap_surjective (R : Type*) {ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (K_ord : ℕ) :
    Function.Surjective (taylorJetMap R (ι := ι) K_ord) := fun j ↦
  ⟨∑ β ∈ (jetIndexSet ι K_ord).attach,
    MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm β.1) (j β),
    funext fun α ↦ coeff_monomial_sum_attach (jetIndexSet ι K_ord) j α⟩

/-- Surjectivity of `stratumJetMap R k`: every prescribed homogeneous order-`k` jet is realized by
an explicit homogeneous polynomial in `MvPowerSeries ι R`. -/
theorem stratumJetMap_surjective (R : Type*) {ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (k : ℕ) :
    Function.Surjective (stratumJetMap R (ι := ι) k) := fun j ↦
  ⟨∑ β ∈ (jetStratumSet ι k).attach,
    MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm β.1) (j β),
    funext fun α ↦ coeff_monomial_sum_attach (jetStratumSet ι k) j α⟩

/-- **Exact Kernel–Vanishing-Order Equivalence**: `f ∈ ker (taylorJetMap R K_ord)` if and only if
`(K_ord : ℕ∞) ≤ f.order`. -/
theorem mem_ker_taylorJetMap_iff_le_order {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (K_ord : ℕ) (f : MvPowerSeries ι R) :
    f ∈ LinearMap.ker (taylorJetMap R K_ord) ↔ (K_ord : ℕ∞) ≤ f.order := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hf
    refine MvPowerSeries.nat_le_order fun d hd ↦ ?_
    have hmem : Finsupp.equivFunOnFinite d ∈ jetIndexSet ι K_ord := by
      rw [mem_jetIndexSet_iff, ← degree_eq_sum_equivFunOnFinite]; exact hd
    simpa [taylorJetMap_apply] using congrFun hf ⟨Finsupp.equivFunOnFinite d, hmem⟩
  · intro hord
    ext α
    rw [taylorJetMap_apply, Pi.zero_apply]
    refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr ?_) hord)
    rw [degree_equivFunOnFinite_symm]; exact mem_jetIndexSet_iff.mp α.2

/-- **Truncated Jet Non-Vanishing Characterization**: `taylorJetMap R K_ord f ≠ 0` if and only if
`f.order < K_ord`. -/
theorem taylorJetMap_ne_zero_iff_order_lt {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (K_ord : ℕ) (f : MvPowerSeries ι R) :
    taylorJetMap R K_ord f ≠ 0 ↔ f.order < (K_ord : ℕ∞) := by
  rw [← not_iff_not, not_ne_iff, not_lt]
  exact mem_ker_taylorJetMap_iff_le_order K_ord f

/-- **Exact Lowest Non-Vanishing Stratum Criterion**: assuming `(k : ℕ∞) ≤ f.order`,
`stratumJetMap R k f ≠ 0` if and only if `f.order = k`. -/
theorem stratumJetMap_ne_zero_iff_order_eq {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] {k : ℕ} {f : MvPowerSeries ι R} (hle : (k : ℕ∞) ≤ f.order) :
    stratumJetMap R k f ≠ 0 ↔ f.order = (k : ℕ∞) := by
  constructor
  · intro hne
    have hex : ∃ α : jetStratumSet ι k, stratumJetMap R k f α ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨α, hα⟩ := hex
    have hdeg : (Finsupp.equivFunOnFinite.symm α.1).degree = k := by
      rw [degree_equivFunOnFinite_symm]; exact mem_jetStratumSet_iff.mp α.2
    exact le_antisymm (hdeg ▸ MvPowerSeries.order_le hα) hle
  · intro heq hzero
    obtain ⟨⟨d, hd_ne, hd_deg⟩, -⟩ := MvPowerSeries.order_eq_nat.mp heq
    have hmem : Finsupp.equivFunOnFinite d ∈ jetStratumSet ι k := by
      rw [mem_jetStratumSet_iff, ← degree_eq_sum_equivFunOnFinite]; exact hd_deg
    exact hd_ne (by
      simpa [stratumJetMap_apply] using congrFun hzero ⟨Finsupp.equivFunOnFinite d, hmem⟩)

/-- **Order Preservation under Injective Base Change**: any injective ring homomorphism
`φ : R →+* S` preserves formal vanishing order and truncated jet non-vanishing identically. -/
theorem order_map_eq_of_injective {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    [Fintype ι] [DecidableEq ι] {φ : R →+* S} (hφ : Function.Injective φ)
    (f : MvPowerSeries ι R) (K_ord : ℕ) :
    (f.map φ).order = f.order ∧
      (taylorJetMap S K_ord (f.map φ) ≠ 0 ↔ taylorJetMap R K_ord f ≠ 0) := by
  have hord : (f.map φ).order = f.order := by
    refine le_antisymm ?_ (MvPowerSeries.le_order_map φ)
    refine MvPowerSeries.le_order fun d hd ↦ ?_
    have hzero : MvPowerSeries.coeff d (f.map φ) = 0 := MvPowerSeries.coeff_of_lt_order hd
    rw [MvPowerSeries.coeff_map] at hzero
    exact hφ (hzero.trans (map_zero φ).symm)
  exact ⟨hord,
    by rw [taylorJetMap_ne_zero_iff_order_lt, taylorJetMap_ne_zero_iff_order_lt, hord]⟩

/-- **Archimedean Serre–Tate Jet Norm Positivity Criterion**: for any field embedding `emb : K →+*
ℂ`, positive radii `rad`, and positive weights `w`, `0 < serreTateJetNormSq K_ord rad w ...` iff
`taylorJetMap K K_ord f ≠ 0`. -/
theorem taylorJetMap_serreTateJetNormSq_pos_iff {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (emb : K →+* ℂ) (K_ord : ℕ) {rad w : ι → ℝ} (hrad : ∀ i, 0 < rad i)
    (hw : ∀ i, 0 < w i) (f : MvPowerSeries ι K) :
    0 < serreTateJetNormSq K_ord rad w
        (fun α ↦ emb (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) f)) ↔
      taylorJetMap K K_ord f ≠ 0 := by
  have hnn := serreTateJetNormSq_nonneg K_ord (fun i ↦ (hrad i).le) hw
    (fun α ↦ emb (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) f))
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm, Ne,
    serreTateJetNormSq_eq_zero_iff K_ord hrad hw]
  constructor
  · intro hne hzero
    apply hne; intro α hα
    have hα0 := congrFun hzero ⟨α, hα⟩
    rw [taylorJetMap_apply, Pi.zero_apply] at hα0
    rw [hα0, map_zero]
  · intro hne hall
    apply hne; ext α
    rw [taylorJetMap_apply, Pi.zero_apply]
    exact emb.injective ((hall α.1 α.2).trans (map_zero emb).symm)

/-- **Multiplicative Non-Vanishing on Products of Sections**: over any integral domain `R`,
`f.order = k₁` and `g.order = k₂` imply `(f * g).order = k₁ + k₂`, vanishing on `J^(< k₁ + k₂)`,
and non-vanishing on `stratumJetMap R (k₁ + k₂)`. -/
theorem order_mul_and_stratum_nonvanishing {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] {f g : MvPowerSeries ι R} {k₁ k₂ : ℕ}
    (hf : f.order = k₁) (hg : g.order = k₂) :
    (f * g).order = ((k₁ + k₂ : ℕ) : ℕ∞) ∧
      taylorJetMap R (k₁ + k₂) (f * g) = 0 ∧
      stratumJetMap R (k₁ + k₂) (f * g) ≠ 0 := by
  have hord : (f * g).order = ((k₁ + k₂ : ℕ) : ℕ∞) := by
    rw [MvPowerSeries.order_mul, hf, hg, Nat.cast_add]
  exact ⟨hord,
    LinearMap.mem_ker.mp ((mem_ker_taylorJetMap_iff_le_order (k₁ + k₂) (f * g)).mpr hord.ge),
    (stratumJetMap_ne_zero_iff_order_eq hord.ge).mpr hord⟩

/-- **Tensor-Power Non-Vanishing on `ω^w`**: over any integral domain `R`, `f.order = k` implies
`(f ^ w).order = w * k`, vanishing on `J^(< w * k)`, and non-vanishing on `stratumJetMap R (w * k)`.
-/
theorem order_pow_and_stratum_nonvanishing {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] {f : MvPowerSeries ι R} {k : ℕ} (hf : f.order = k) (w : ℕ) :
    (f ^ w).order = ((w * k : ℕ) : ℕ∞) ∧
      taylorJetMap R (w * k) (f ^ w) = 0 ∧
      stratumJetMap R (w * k) (f ^ w) ≠ 0 := by
  have hord : (f ^ w).order = ((w * k : ℕ) : ℕ∞) := by
    induction w with
    | zero =>
      simp only [pow_zero, zero_mul, Nat.cast_zero]
      have h1 : (1 : MvPowerSeries ι R) = MvPowerSeries.monomial 0 (1 : R) := by
        rw [MvPowerSeries.monomial_zero_eq_C, map_one]
      rw [h1, MvPowerSeries.order_monomial_of_ne_zero one_ne_zero]; simp
    | succ n ih =>
      rw [pow_succ, MvPowerSeries.order_mul, ih, hf, ← Nat.cast_add, Nat.succ_mul]
  exact ⟨hord,
    LinearMap.mem_ker.mp ((mem_ker_taylorJetMap_iff_le_order (w * k) (f ^ w)).mpr hord.ge),
    (stratumJetMap_ne_zero_iff_order_eq hord.ge).mpr hord⟩

/-- **Modulo-`I` Integral Non-Vanishing Criterion**: if `coeff d f ∉ I` at degree `k`, then
`f.map (Ideal.Quotient.mk I)` has order `≤ k` and nonzero jet on `J^(< k + 1)` (and exact order
`k` with nonzero stratum jet when `k ≤ f.order`). -/
theorem order_map_quotient_le_of_coeff_notMem {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (I : Ideal R) (f : MvPowerSeries ι R) {d : ι →₀ ℕ} {k : ℕ}
    (hdeg : d.degree = k) (hnot : MvPowerSeries.coeff d f ∉ I) :
    (f.map (Ideal.Quotient.mk I)).order ≤ (k : ℕ∞) ∧
      taylorJetMap (R ⧸ I) (k + 1) (f.map (Ideal.Quotient.mk I)) ≠ 0 ∧
      ((k : ℕ∞) ≤ f.order →
        (f.map (Ideal.Quotient.mk I)).order = (k : ℕ∞) ∧
          stratumJetMap (R ⧸ I) k (f.map (Ideal.Quotient.mk I)) ≠ 0) := by
  have hcoeff_ne : MvPowerSeries.coeff d (f.map (Ideal.Quotient.mk I)) ≠ 0 := by
    rw [MvPowerSeries.coeff_map]
    exact fun h0 ↦ hnot ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hle : (f.map (Ideal.Quotient.mk I)).order ≤ (k : ℕ∞) :=
    hdeg ▸ MvPowerSeries.order_le hcoeff_ne
  have hjet : taylorJetMap (R ⧸ I) (k + 1) (f.map (Ideal.Quotient.mk I)) ≠ 0 :=
    (taylorJetMap_ne_zero_iff_order_lt (k + 1) _).mpr
      (lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self k)))
  refine ⟨hle, hjet, fun hk_le ↦ ?_⟩
  have hge := hk_le.trans (MvPowerSeries.le_order_map (Ideal.Quotient.mk I))
  have heq := le_antisymm hle hge
  exact ⟨heq, (stratumJetMap_ne_zero_iff_order_eq hge).mpr heq⟩

end TaylorJetStrata

/-! ### 2. Codimension-Controlled Lowest Non-Vanishing Taylor Jet Order -/

section CodimensionControl

/-- **Vanishing Filtration Induced by Sequential CM-Point Jet Evaluation Maps `Φ_q`**:
given a family `Φ q : V →ₗ[K] (jetIndexSet ι (K_ord q) → K)` of linear CM-point jet evaluation
homomorphisms on a space `V` of global sections, defines `F_q := ⨅ j < q, ker (Φ j)`. -/
@[expose]
def cmJetFiltration {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] {K_ord : ℕ → ℕ}
    (Φ : ∀ q : ℕ, V →ₗ[K] (jetIndexSet ι (K_ord q) → K)) (q : ℕ) : Submodule K V :=
  ⨅ (j : ℕ) (_ : j < q), LinearMap.ker (Φ j)

/-- Base normalization of `cmJetFiltration`: at step `q = 0`, `F_0 = ⊤`. -/
@[simp]
theorem cmJetFiltration_zero {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] {K_ord : ℕ → ℕ}
    (Φ : ∀ q : ℕ, V →ₗ[K] (jetIndexSet ι (K_ord q) → K)) :
    cmJetFiltration Φ 0 = ⊤ := by
  unfold cmJetFiltration
  simp

/-- Step recursion `cmJetFiltration Φ (q + 1) = cmJetFiltration Φ q ⊓ ker (Φ q)`. -/
theorem cmJetFiltration_succ {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] {K_ord : ℕ → ℕ}
    (Φ : ∀ q : ℕ, V →ₗ[K] (jetIndexSet ι (K_ord q) → K)) (q : ℕ) :
    cmJetFiltration Φ (q + 1) = cmJetFiltration Φ q ⊓ LinearMap.ker (Φ q) := by
  ext x
  simp only [cmJetFiltration, Submodule.mem_iInf, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h q (Nat.lt_succ_self q)⟩
  · rintro ⟨hprev, hq⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hprev j hlt
    · exact hq

/-- **Antitonicity and Rank-Nullity Codimension Bound on `cmJetFiltration`**:
for every step `q : ℕ`, `cmJetFiltration Φ` is antitone (`q₁ ≤ q₂ → F_{q₂} ≤ F_{q₁}`) and when
`FiniteDimensional K V`, the stepwise codimension drop satisfies
`finrank K (F_q) ≤ finrank K (F_{q+1}) + (jetIndexSet ι (K_ord q)).card`. -/
theorem cmJetFiltration_antitone_and_codim_le {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι] [DecidableEq ι] {K_ord : ℕ → ℕ}
    (Φ : ∀ q : ℕ, V →ₗ[K] (jetIndexSet ι (K_ord q) → K)) :
    Antitone (cmJetFiltration Φ) ∧
      ∀ q : ℕ, Module.finrank K (cmJetFiltration Φ q) ≤
        Module.finrank K (cmJetFiltration Φ (q + 1)) + (jetIndexSet ι (K_ord q)).card := by
  have hanti : Antitone (cmJetFiltration Φ) := fun q₁ q₂ h12 x hx ↦ by
    simp only [cmJetFiltration, Submodule.mem_iInf] at hx ⊢
    intro j hj
    exact hx j (lt_of_lt_of_le hj h12)
  refine ⟨hanti, fun q ↦ ?_⟩
  let f : cmJetFiltration Φ q →ₗ[K] (jetIndexSet ι (K_ord q) → K) :=
    (Φ q).comp (cmJetFiltration Φ q).subtype
  have hker_map : (LinearMap.ker f).map (cmJetFiltration Φ q).subtype =
      cmJetFiltration Φ (q + 1) := by
    rw [cmJetFiltration_succ]
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨y, hyker, hyx⟩ ↦ hyx ▸ ⟨y.property, hyker⟩,
      fun ⟨hxF, hxker⟩ ↦ ⟨⟨x, hxF⟩, hxker, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [← Submodule.finrank_map_subtype_eq (cmJetFiltration Φ q) (LinearMap.ker f), hker_map] at hrn
  have hrange_le : Module.finrank K (LinearMap.range f) ≤ (jetIndexSet ι (K_ord q)).card := by
    have h1 := Submodule.finrank_le (LinearMap.range f)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  omega

/-- Membership characterization of `cmJetFiltration` for sequential Taylor
jet evaluation maps `Φ_j = taylorJetMap K (K_ord j) ∘ τ`. -/
theorem cmJetFiltration_taylorJet_mem_iff {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype ι] [DecidableEq ι] (τ : V →ₗ[K] MvPowerSeries ι K)
    (K_ord : ℕ → ℕ) (q : ℕ) (s : V) :
    s ∈ cmJetFiltration (fun j ↦ (taylorJetMap K (K_ord j)).comp τ) q ↔
      ∀ j < q, (K_ord j : ℕ∞) ≤ (τ s).order := by
  induction q with
  | zero => rw [cmJetFiltration_zero]; simp
  | succ n ih =>
    rw [cmJetFiltration_succ, Submodule.mem_inf, ih, LinearMap.mem_ker, LinearMap.comp_apply,
      ← LinearMap.mem_ker, mem_ker_taylorJetMap_iff_le_order]
    exact ⟨fun ⟨hp, hl⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hp j) (fun h ↦ h ▸ hl),
      fun hall ↦ ⟨fun j hj ↦ hall j (Nat.lt_succ_of_lt hj), hall n (Nat.lt_succ_self n)⟩⟩

/-- For unit-increment truncation `K_ord j = j + 1`, membership in `cmJetFiltration` at depth `q`
coincides identically with `(q : ℕ∞) ≤ (τ s).order`. -/
theorem cmJetFiltration_taylorJet_succ_mem_iff {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype ι] [DecidableEq ι] (τ : V →ₗ[K] MvPowerSeries ι K)
    (q : ℕ) (s : V) :
    s ∈ cmJetFiltration (fun j ↦ (taylorJetMap K (j + 1)).comp τ) q ↔
      (q : ℕ∞) ≤ (τ s).order := by
  rw [cmJetFiltration_taylorJet_mem_iff]
  constructor
  · intro hall
    cases q with
    | zero => exact zero_le
    | succ m => exact hall m (Nat.lt_succ_self m)
  · intro hle j hj; exact (Nat.cast_le.mpr (Nat.succ_le_of_lt hj)).trans hle

/-- **Minimal Non-Vanishing Jet Order and Strict Stratum Drop**: for any injective formal Taylor
expansion `τ : V →ₗ[K] MvPowerSeries ι K` and nonzero `U : Submodule K V`, there exists a unique
minimal vanishing order `k₀ : ℕ` on `U \ {0}` with strict drop `U' < U` and rank-nullity sandwich
`finrank U' + 1 ≤ finrank U ≤ finrank U' + (jetStratumSet ι k₀).card`. -/
theorem exists_min_jetOrder_of_injective {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ι] [DecidableEq ι]
    {τ : V →ₗ[K] MvPowerSeries ι K} (hτ : Function.Injective τ)
    {U : Submodule K V} (hU : U ≠ ⊥) :
    ∃! k₀ : ℕ,
      (∀ s ∈ U, (k₀ : ℕ∞) ≤ (τ s).order) ∧
      (∃ s₀ ∈ U, (τ s₀).order = (k₀ : ℕ∞) ∧ stratumJetMap K k₀ (τ s₀) ≠ 0) ∧
      (let U' : Submodule K V := U ⊓ LinearMap.ker ((stratumJetMap K k₀).comp τ)
       U' = U ⊓ LinearMap.ker ((taylorJetMap K (k₀ + 1)).comp τ) ∧
       U' < U ∧
       Module.finrank K U' + 1 ≤ Module.finrank K U ∧
       Module.finrank K U ≤ Module.finrank K U' + (jetStratumSet ι k₀).card) := by
  classical
  have hex_nat : ∃ k : ℕ, ∃ s ∈ U, (τ s).order = (k : ℕ∞) := by
    obtain ⟨s, hsU, hs_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    have hτs : τ s ≠ 0 := fun h0 ↦ hs_ne (hτ (h0.trans (map_zero τ).symm))
    exact ⟨(τ s).order.toNat, s, hsU, (MvPowerSeries.ne_zero_iff_order_finite.mp hτs).symm⟩
  let k₀ : ℕ := Nat.find hex_nat
  obtain ⟨s₀, hs₀U, hs₀_ord⟩ := Nat.find_spec hex_nat
  have hmin : ∀ s ∈ U, (k₀ : ℕ∞) ≤ (τ s).order := by
    intro s hsU
    by_cases hs : s = 0
    · rw [hs, map_zero, MvPowerSeries.order_zero]; exact le_top
    · have hτs : τ s ≠ 0 := fun h0 ↦ hs (hτ (h0.trans (map_zero τ).symm))
      have hfin := MvPowerSeries.ne_zero_iff_order_finite.mp hτs
      rw [← hfin]
      exact Nat.cast_le.mpr (Nat.find_min' hex_nat ⟨s, hsU, hfin.symm⟩)
  have hstr₀ : stratumJetMap K k₀ (τ s₀) ≠ 0 :=
    (stratumJetMap_ne_zero_iff_order_eq hs₀_ord.ge).mpr hs₀_ord
  let U' : Submodule K V := U ⊓ LinearMap.ker ((stratumJetMap K k₀).comp τ)
  have hU'_eq : U' = U ⊓ LinearMap.ker ((taylorJetMap K (k₀ + 1)).comp τ) := by
    ext s
    simp only [U', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply]
    refine and_congr_right fun hsU ↦ ?_
    have hge := hmin s hsU
    constructor
    · intro hstr
      have hne_ord : (τ s).order ≠ (k₀ : ℕ∞) :=
        mt (stratumJetMap_ne_zero_iff_order_eq hge).mpr (not_not.mpr hstr)
      have hgt : (k₀ : ℕ∞) < (τ s).order := lt_of_le_of_ne hge hne_ord.symm
      have hsucc : ((k₀ + 1 : ℕ) : ℕ∞) ≤ (τ s).order := by
        cases h : (τ s).order with
        | top => exact le_top
        | coe m => rw [h] at hgt; exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hgt))
      exact LinearMap.mem_ker.mp ((mem_ker_taylorJetMap_iff_le_order (k₀ + 1) (τ s)).mpr hsucc)
    · intro hjet
      have hsucc :=
        (mem_ker_taylorJetMap_iff_le_order (k₀ + 1) (τ s)).mp (LinearMap.mem_ker.mpr hjet)
      by_contra hne
      have heq := (stratumJetMap_ne_zero_iff_order_eq hge).mp hne
      rw [heq] at hsucc
      have hbad : k₀ + 1 ≤ k₀ := Nat.cast_le.mp hsucc
      omega
  have hU'_lt : U' < U := lt_of_le_of_ne inf_le_left fun heq ↦ hstr₀ (heq.symm ▸ hs₀U).2
  have hcodim : Module.finrank K U ≤ Module.finrank K U' + (jetStratumSet ι k₀).card := by
    let f : U →ₗ[K] (jetStratumSet ι k₀ → K) := ((stratumJetMap K k₀).comp τ).comp U.subtype
    have hker_map : (LinearMap.ker f).map U.subtype = U' := by
      ext x
      simp only [U', Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
        Submodule.coe_subtype, Submodule.mem_inf]
      exact ⟨fun ⟨y, hyk, hyx⟩ ↦ hyx ▸ ⟨y.2, hyk⟩, fun ⟨hxU, hxk⟩ ↦ ⟨⟨x, hxU⟩, hxk, rfl⟩⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [← Submodule.finrank_map_subtype_eq U (LinearMap.ker f), hker_map] at hrn
    have hrng : Module.finrank K (LinearMap.range f) ≤ (jetStratumSet ι k₀).card := by
      have h1 := Submodule.finrank_le (LinearMap.range f)
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    omega
  refine ⟨k₀, ⟨hmin, ⟨s₀, hs₀U, hs₀_ord, hstr₀⟩, hU'_eq, hU'_lt,
    Submodule.finrank_lt_finrank_of_lt hU'_lt, hcodim⟩, ?_⟩
  rintro k₁ ⟨hmin₁, ⟨s₁, hs₁U, hs₁_ord, -⟩, -⟩
  exact Nat.cast_injective (le_antisymm (hs₀_ord ▸ hmin₁ s₀ hs₀U) (hs₁_ord ▸ hmin s₁ hs₁U))

/-- **Integral Clearing of Denominators**: over any number field `K` and interior ball metric
`H : HodgeSectionMetric K d r_ball` (`0 < ballBoundaryGap H.basePoint`), any nonzero section
`s : Fin d → K` admits a positive integer multiple `N * s` lying integrally in `Fin d → 𝓞 K`,
preserving both `(τ s).order` and `hodgeSectionLogNorm H s`, with
`hodgeSectionShift H ≤ H.faltingsShift`. -/
theorem exists_integral_lift_preserving_order {K ι : Type*} [Field K] [NumberField K]
    {d r_ball : ℕ} (τ : (Fin d → K) →ₗ[K] MvPowerSeries ι K) (H : HodgeSectionMetric K d r_ball)
    (hb : 0 < ballBoundaryGap H.basePoint) {s : Fin d → K} (hs : s ≠ 0) :
    ∃ (N : ℕ) (s_int : Fin d → 𝓞 K),
      N ≠ 0 ∧ s_int ≠ 0 ∧ (fun i ↦ (s_int i : K)) = (N : K) • s ∧
      (τ (fun i ↦ (s_int i : K))).order = (τ s).order ∧
      hodgeSectionLogNorm H (fun i ↦ (s_int i : K)) = hodgeSectionLogNorm H s ∧
      hodgeSectionShift H ≤ H.faltingsShift := by
  classical
  have hden : ∀ i : Fin d, ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * s i) := by
    intro i
    obtain ⟨a₀, b₀, hb₀, hdiv⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (s i)
    have hb₀_ne : b₀ ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b₀, hb₀⟩
    let n : ℕ := (Ideal.span {b₀}).absNorm
    have hn_ne : n ≠ 0 := by
      dsimp only [n]; rw [Ideal.absNorm_span_singleton]
      exact Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hb₀_ne)
    obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {b₀}))
    refine ⟨n, hn_ne, ?_⟩
    have hb₀K : (b₀ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb₀_ne
    have hmul : (n : K) * s i = ((q₀ * a₀ : 𝓞 K) : K) := by
      change (a₀ : K) / (b₀ : K) = s i at hdiv
      rw [← hdiv]
      have hn_eq : (n : K) = (b₀ : K) * (q₀ : K) := by
        change (n : 𝓞 K) = b₀ * q₀ at hq₀
        simpa only [map_mul, map_natCast] using congrArg (algebraMap (𝓞 K) K) hq₀
      have hqa : ((q₀ * a₀ : 𝓞 K) : K) = (q₀ : K) * (a₀ : K) := rfl
      rw [hn_eq, hqa]
      field_simp [hb₀K]
    rw [hmul]; exact (q₀ * a₀).isIntegral_coe
  choose n_i hn_ne hn_int using hden
  let N : ℕ := ∏ i : Fin d, n_i i
  have hN_ne : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn_ne i
  have hN_K : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne
  let s_int : Fin d → 𝓞 K := fun i ↦
    ⟨(N : K) * s i, by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem n_i (Finset.mem_univ i)
      dsimp only [N]
      rw [hq, Nat.cast_mul, mul_comm (n_i i : K), mul_assoc]
      exact (isIntegral_natCast q).mul (hn_int i)⟩
  have hcoe : (fun i ↦ (s_int i : K)) = (N : K) • s := funext fun _ ↦ rfl
  have hs_int_ne : s_int ≠ 0 := fun h0 ↦ hs <|
    (smul_eq_zero.mp (by rw [← hcoe, h0]; ext i; simp)).resolve_left hN_K
  have hord : (τ (fun i ↦ (s_int i : K))).order = (τ s).order := by
    rw [hcoe, map_smul, Algebra.smul_def, MvPowerSeries.order_mul]
    have hC0 : (algebraMap K (MvPowerSeries ι K) (N : K)).order = 0 := by
      change (MvPowerSeries.C (N : K) : MvPowerSeries ι K).order = 0
      rw [← MvPowerSeries.monomial_zero_eq_C, MvPowerSeries.order_monomial_of_ne_zero hN_K]; simp
    rw [hC0, zero_add]
  have hrat_nn : 0 ≤ peterssonBergmanLogRatio (H.weight : ℝ) H.basePoint :=
    ((ball_petersson_bergman_pos_and_bounds (H.weight : ℝ) hb).2.2.2
      (Nat.cast_nonneg H.weight)).2
  have hshift_le : hodgeSectionShift H ≤ H.faltingsShift := by
    change H.faltingsShift - peterssonBergmanLogRatio (H.weight : ℝ) H.basePoint ≤ _; linarith
  exact ⟨N, s_int, hN_ne, hs_int_ne, hcoe, hord,
    by rw [hcoe]; exact hodgeSectionLogNorm_scale_inv H hN_K s, hshift_le⟩

private lemma integral_section_order_data {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] {d r_ball : ℕ}
    (H : HodgeSectionMetric K d r_ball) (hb : 0 < ballBoundaryGap H.basePoint)
    {τ : (Fin d → K) →ₗ[K] MvPowerSeries ι K}
    (hτ : Function.Injective τ) {W : Submodule K (Fin d → K)} {s₀ : Fin d → K}
    (hs₀W : s₀ ∈ W) (hs₀_ne : s₀ ≠ 0) :
    ∃ (s_int : Fin d → 𝓞 K) (k₀ : ℕ),
      let s : Fin d → K := fun i ↦ (s_int i : K)
      s_int ≠ 0 ∧ s ∈ W ∧ (τ s).order = (τ s₀).order ∧ (τ s).order = (k₀ : ℕ∞) ∧
      stratumJetMap K k₀ (τ s) ≠ 0 ∧ taylorJetMap K (k₀ + 1) (τ s) ≠ 0 ∧
      -hodgeSectionShift H ≤ hodgeSectionLogNorm H s ∧ hodgeSectionShift H ≤ H.faltingsShift := by
  obtain ⟨N, s_int, _, hs_int_ne, hcoe, hord_eq, -, hshift_le⟩ :=
    exists_integral_lift_preserving_order τ H hb hs₀_ne
  set s : Fin d → K := fun i ↦ (s_int i : K)
  have hs_ne : s ≠ 0 := fun h0 ↦ hs_int_ne (funext fun i ↦
    FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa [s] using congrFun h0 i))
  have hsW : s ∈ W := by rw [hcoe]; exact W.smul_mem _ hs₀W
  have hτs : τ s ≠ 0 := fun h0 ↦ hs_ne (hτ (h0.trans (map_zero τ).symm))
  let k₀ : ℕ := (τ s).order.toNat
  have hk₀_eq : (τ s).order = (k₀ : ℕ∞) := (MvPowerSeries.ne_zero_iff_order_finite.mp hτs).symm
  exact ⟨s_int, k₀, hs_int_ne, hsW, hord_eq, hk₀_eq,
    (stratumJetMap_ne_zero_iff_order_eq hk₀_eq.ge).mpr hk₀_eq,
    (taylorJetMap_ne_zero_iff_order_lt (k₀ + 1) (τ s)).mpr
      (by rw [hk₀_eq]; exact Nat.cast_lt.mpr (Nat.lt_succ_self k₀)),
    (hodgeSectionLogNorm_ge_neg_shift H hs_ne).2, hshift_le⟩

/-- **Two-Sided Codimension Control of Non-Vanishing Integral Hodge Sections**:
under the open-ball guard `0 < ballBoundaryGap H.basePoint` and `|J^(< k_lo)| < finrank K U`
(lower bound), `d < rank Φ_{k_hi} + finrank K U` (upper bound), or both simultaneously, produces
explicit nonzero integral sections `s_int : Fin d → 𝓞 K` (`s ∈ U`) whose lowest non-vanishing
Taylor jet order `k₀` is controlled by codimension, with Bost–Northcott norm bounds,
`hodgeSectionShift H ≤ H.faltingsShift`, and positive archimedean Serre–Tate jet norms at every
infinite place of `K`. -/
theorem exists_integral_hodgeSection_codim_sandwich {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] {d r_ball : ℕ}
    (H : HodgeSectionMetric K d r_ball) (hb : 0 < ballBoundaryGap H.basePoint)
    {τ : (Fin d → K) →ₗ[K] MvPowerSeries ι K} (hτ : Function.Injective τ)
    (U : Submodule K (Fin d → K)) (k_lo k_hi : ℕ) :
    ((jetIndexSet ι k_lo).card < Module.finrank K U →
      ∃ (s_int : Fin d → 𝓞 K) (k₀ : ℕ),
        let s : Fin d → K := fun i ↦ (s_int i : K)
        s_int ≠ 0 ∧ s ∈ U ∧ k_lo ≤ k₀ ∧ taylorJetMap K k_lo (τ s) = 0 ∧
        (τ s).order = (k₀ : ℕ∞) ∧ stratumJetMap K k₀ (τ s) ≠ 0 ∧
        -hodgeSectionShift H ≤ hodgeSectionLogNorm H s ∧ hodgeSectionShift H ≤ H.faltingsShift ∧
        ∀ (v : NumberField.InfinitePlace K) (rad w_wt : ι → ℝ),
          (∀ i, 0 < rad i) → (∀ i, 0 < w_wt i) →
          0 < serreTateJetNormSq (k₀ + 1) rad w_wt
            (fun α ↦ v.embedding
              (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) (τ s)))) ∧
    (d < Module.finrank K (LinearMap.range ((taylorJetMap K k_hi).comp τ)) + Module.finrank K U →
      ∃ (s_int : Fin d → 𝓞 K) (k₀ : ℕ),
        let s : Fin d → K := fun i ↦ (s_int i : K)
        s_int ≠ 0 ∧ s ∈ U ∧ k₀ < k_hi ∧ (τ s).order = (k₀ : ℕ∞) ∧
        stratumJetMap K k₀ (τ s) ≠ 0 ∧ taylorJetMap K k_hi (τ s) ≠ 0 ∧
        -hodgeSectionShift H ≤ hodgeSectionLogNorm H s ∧
        hodgeSectionShift H ≤ H.faltingsShift) ∧
    ((jetIndexSet ι k_lo).card < Module.finrank K U →
      d < Module.finrank K (LinearMap.range ((taylorJetMap K k_hi).comp τ)) +
          (Module.finrank K U - (jetIndexSet ι k_lo).card) →
      ∃ (s_int : Fin d → 𝓞 K) (k₀ : ℕ),
        let s : Fin d → K := fun i ↦ (s_int i : K)
        s_int ≠ 0 ∧ s ∈ U ∧ k_lo ≤ k₀ ∧ k₀ < k_hi ∧ taylorJetMap K k_lo (τ s) = 0 ∧
        (τ s).order = (k₀ : ℕ∞) ∧ stratumJetMap K k₀ (τ s) ≠ 0 ∧ taylorJetMap K k_hi (τ s) ≠ 0 ∧
        -hodgeSectionShift H ≤ hodgeSectionLogNorm H s ∧
        hodgeSectionShift H ≤ H.faltingsShift) := by
  have hker_dim : ∀ (W : Submodule K (Fin d → K)) (k : ℕ),
      Module.finrank K W ≤
        Module.finrank K (W ⊓ LinearMap.ker ((taylorJetMap K k).comp τ) : Submodule K _) +
          (jetIndexSet ι k).card := by
    intro W k
    let f : W →ₗ[K] (jetIndexSet ι k → K) := ((taylorJetMap K k).comp τ).comp W.subtype
    have hker_map : (LinearMap.ker f).map W.subtype =
        W ⊓ LinearMap.ker ((taylorJetMap K k).comp τ) := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
        Submodule.coe_subtype, Submodule.mem_inf]
      exact ⟨fun ⟨y, hyk, hyx⟩ ↦ hyx ▸ ⟨y.2, hyk⟩, fun ⟨hxW, hxk⟩ ↦ ⟨⟨x, hxW⟩, hxk, rfl⟩⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker f), hker_map] at hrn
    have hrng : Module.finrank K (LinearMap.range f) ≤ (jetIndexSet ι k).card := by
      have h1 := Submodule.finrank_le (LinearMap.range f)
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    omega
  have hupper_aux : ∀ W : Submodule K (Fin d → K),
      d < Module.finrank K (LinearMap.range ((taylorJetMap K k_hi).comp τ)) + Module.finrank K W →
      ∃ s ∈ W, s ≠ 0 ∧ taylorJetMap K k_hi (τ s) ≠ 0 := by
    intro W hdim
    have hrn := LinearMap.finrank_range_add_finrank_ker ((taylorJetMap K k_hi).comp τ)
    rw [Module.finrank_fin_fun] at hrn
    have hnot_le : ¬ W ≤ LinearMap.ker ((taylorJetMap K k_hi).comp τ) := fun hle ↦ by
      have := Submodule.finrank_mono hle; omega
    obtain ⟨s, hsW, hs_not_ker⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    exact ⟨s, hsW, fun h0 ↦ hs_not_ker (h0 ▸ Submodule.zero_mem _),
      LinearMap.mem_ker.not.mp hs_not_ker⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hcard
    have hW_ne : (U ⊓ LinearMap.ker ((taylorJetMap K k_lo).comp τ) : Submodule K _) ≠ ⊥ :=
      Submodule.one_le_finrank_iff.mp (by have := hker_dim U k_lo; omega)
    obtain ⟨s₀, hs₀W, hs₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    obtain ⟨s_int, k₀, hs_int_ne, hsW, -, hk₀_eq, hstr, hjet_succ, hbost, hshift_le⟩ :=
      integral_section_order_data H hb hτ hs₀W hs₀_ne
    have hjet_lo : taylorJetMap K k_lo (τ (fun i ↦ (s_int i : K))) = 0 := hsW.2
    have hk_le : k_lo ≤ k₀ := Nat.cast_le.mp (hk₀_eq ▸
      (mem_ker_taylorJetMap_iff_le_order k_lo _).mp (LinearMap.mem_ker.mpr hjet_lo))
    exact ⟨s_int, k₀, hs_int_ne, hsW.1, hk_le, hjet_lo, hk₀_eq, hstr, hbost, hshift_le,
      fun v rad w_wt hrad hw ↦
        (taylorJetMap_serreTateJetNormSq_pos_iff v.embedding (k₀ + 1) hrad hw _).mpr hjet_succ⟩
  · intro hdim
    obtain ⟨s₀, hs₀U, hs₀_ne, hjet₀⟩ := hupper_aux U hdim
    obtain ⟨s_int, k₀, hs_int_ne, hsU, hord_eq, hk₀_eq, hstr, -, hbost, hshift_le⟩ :=
      integral_section_order_data H hb hτ hs₀U hs₀_ne
    have hk_lt : k₀ < k_hi := Nat.cast_lt.mp (by
      rw [← hk₀_eq, hord_eq]; exact (taylorJetMap_ne_zero_iff_order_lt k_hi (τ s₀)).mp hjet₀)
    exact ⟨s_int, k₀, hs_int_ne, hsU, hk_lt, hk₀_eq, hstr,
      (taylorJetMap_ne_zero_iff_order_lt k_hi _).mpr (by rw [hk₀_eq]; exact Nat.cast_lt.mpr hk_lt),
      hbost, hshift_le⟩
  · intro _hcard hdim
    obtain ⟨s₀, hs₀W, hs₀_ne, hjet₀⟩ :=
      hupper_aux (U ⊓ LinearMap.ker ((taylorJetMap K k_lo).comp τ))
        (by have := hker_dim U k_lo; omega)
    obtain ⟨s_int, k₀, hs_int_ne, hsW, hord_eq, hk₀_eq, hstr, -, hbost, hshift_le⟩ :=
      integral_section_order_data H hb hτ hs₀W hs₀_ne
    have hjet_lo : taylorJetMap K k_lo (τ (fun i ↦ (s_int i : K))) = 0 := hsW.2
    have hk_le : k_lo ≤ k₀ := Nat.cast_le.mp (hk₀_eq ▸
      (mem_ker_taylorJetMap_iff_le_order k_lo _).mp (LinearMap.mem_ker.mpr hjet_lo))
    have hk_lt : k₀ < k_hi := Nat.cast_lt.mp (by
      rw [← hk₀_eq, hord_eq]; exact (taylorJetMap_ne_zero_iff_order_lt k_hi (τ s₀)).mp hjet₀)
    exact ⟨s_int, k₀, hs_int_ne, hsW.1, hk_le, hk_lt, hjet_lo, hk₀_eq, hstr,
      (taylorJetMap_ne_zero_iff_order_lt k_hi _).mpr (by rw [hk₀_eq]; exact Nat.cast_lt.mpr hk_lt),
      hbost, hshift_le⟩

end CodimensionControl

/-! ### 3. Analytic-to-Formal Bridge on Unitary `U(n, 1)` PEL Ball Families -/

section UnitaryPELBallAnalyticBridge

/-- Canonical `ℂ`-linear extraction of a formal multivariate power series
`MvPowerSeries (Fin r) ℂ` from any `FormalMultilinearSeries ℂ (Fin r → ℂ) ℂ`, summing over all
ordered basis tuples `σ : Fin α.degree → Fin r` of multi-index `α` without requiring symmetry. -/
@[expose]
def formalMultilinearToMvPowerSeries (r : ℕ) :
    FormalMultilinearSeries ℂ (Fin r → ℂ) ℂ →ₗ[ℂ] MvPowerSeries (Fin r) ℂ where
  toFun p α :=
    ∑ σ ∈ Finset.univ.filter
      (fun σ : Fin α.degree → Fin r ↦ (∑ k : Fin α.degree, Finsupp.single (σ k) 1) = α),
      p α.degree (fun k ↦ Pi.single (σ k) (1 : ℂ))
  map_add' p q := by
    ext α
    exact Finset.sum_add_distrib
  map_smul' c p := by
    ext α
    exact (Finset.mul_sum _ _ _).symm

private lemma formalMultilinearToMvPowerSeries_coeff_of_degree {r d : ℕ}
    (p : FormalMultilinearSeries ℂ (Fin r → ℂ) ℂ) {α : Fin r →₀ ℕ} (hdeg : α.degree = d) :
    MvPowerSeries.coeff α (formalMultilinearToMvPowerSeries r p) =
      ∑ σ ∈ Finset.univ.filter
        (fun σ : Fin d → Fin r ↦ (∑ k : Fin d, Finsupp.single (σ k) 1) = α),
        p d (fun k ↦ Pi.single (σ k) (1 : ℂ)) := by
  subst hdeg
  rfl

/-- Constant-term identity `coeff 0 (formalMultilinearToMvPowerSeries r p) = p 0 Fin.elim0`. -/
@[simp]
theorem coeff_zero_formalMultilinearToMvPowerSeries (r : ℕ)
    (p : FormalMultilinearSeries ℂ (Fin r → ℂ) ℂ) :
    MvPowerSeries.coeff 0 (formalMultilinearToMvPowerSeries r p) = p 0 Fin.elim0 := by
  rw [formalMultilinearToMvPowerSeries_coeff_of_degree p (map_zero Finsupp.degree)]
  let σ₀ : Fin 0 → Fin r := Fin.elim0
  rw [Finset.sum_eq_single σ₀]
  · congr 1
    ext k; exact Fin.elim0 k
  · intro σ _ hne
    exfalso; apply hne; ext k; exact Fin.elim0 k
  · intro hnot
    exfalso; apply hnot
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k⟩

/-- **Exact Homogeneous Polynomial Evaluation Identity**: for every degree `d : ℕ` and every
increment `h : Fin r → ℂ`, the `d`-th multilinear term `p d (fun _ ↦ h)` equals the homogeneous
degree-`d` polynomial sum of `formalMultilinearToMvPowerSeries r p` over `jetStratumSet (Fin r) d`.
-/
theorem formalMultilinearToMvPowerSeries_eval_homog (r d : ℕ)
    (p : FormalMultilinearSeries ℂ (Fin r → ℂ) ℂ) (h : Fin r → ℂ) :
    p d (fun _ ↦ h) =
      ∑ α ∈ jetStratumSet (Fin r) d,
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α)
          (formalMultilinearToMvPowerSeries r p) * ∏ i : Fin r, h i ^ α i := by
  have hh : h = ∑ j : Fin r, h j • Pi.single (M := fun _ : Fin r ↦ ℂ) j (1 : ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hexpand : p d (fun _ ↦ h) =
      ∑ σ : Fin d → Fin r, (∏ k : Fin d, h (σ k)) * p d (fun k ↦ Pi.single (σ k) (1 : ℂ)) := by
    conv_lhs => rw [hh]
    change (p d).toMultilinearMap (fun _ : Fin d ↦ ∑ j : Fin r, h j • Pi.single j (1 : ℂ)) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]; rfl
  let idx : (Fin d → Fin r) → (Fin r → ℕ) := fun σ i ↦
    (Finset.univ.filter (fun k : Fin d ↦ σ k = i)).card
  have hidx_supp : ∀ σ : Fin d → Fin r,
      Finsupp.equivFunOnFinite.symm (idx σ) = ∑ k : Fin d, Finsupp.single (σ k) 1 := by
    intro σ; ext i
    change idx σ i = (∑ k : Fin d, Finsupp.single (σ k) 1) i
    simp [idx, Finsupp.single_apply, Finset.sum_boole]
  have hidx_mem : ∀ σ : Fin d → Fin r, idx σ ∈ jetStratumSet (Fin r) d := by
    intro σ
    rw [mem_jetStratumSet_iff, ← degree_equivFunOnFinite_symm, hidx_supp σ, map_sum]
    simp [Finsupp.degree_single]
  have hprod_eq : ∀ σ : Fin d → Fin r,
      ∏ k : Fin d, h (σ k) = ∏ i : Fin r, h i ^ idx σ i := by
    intro σ
    rw [← Finset.prod_fiberwise_of_maps_to (g := σ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]),
      Finset.prod_const]
  rw [hexpand, ← Finset.sum_fiberwise_of_maps_to (g := idx) (t := jetStratumSet (Fin r) d)
    (fun σ _ ↦ hidx_mem σ)]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdegα : (Finsupp.equivFunOnFinite.symm α).degree = d := by
    rw [degree_equivFunOnFinite_symm]; exact mem_jetStratumSet_iff.mp hα
  have hterm_eq : ∀ σ ∈ Finset.univ.filter (fun σ : Fin d → Fin r ↦ idx σ = α),
      (∏ k : Fin d, h (σ k)) * p d (fun k ↦ Pi.single (σ k) (1 : ℂ)) =
        p d (fun k ↦ Pi.single (σ k) (1 : ℂ)) * ∏ i : Fin r, h i ^ α i := by
    intro σ hσ
    rw [hprod_eq σ, (Finset.mem_filter.mp hσ).2, mul_comm]
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul,
    formalMultilinearToMvPowerSeries_coeff_of_degree p hdegα]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hidx_supp σ, Finsupp.equivFunOnFinite.symm.injective.eq_iff]

/-- **Analytic Identity-Theorem Injectivity of Formal Taylor Expansion**: if `U ⊆ Fin r → ℂ` is
preconnected, `b₀ ∈ U`, and `g : Fin d → (Fin r → ℂ) → ℂ` are analytic on `U` with formal power
series `p i` at `b₀` that are `ℂ`-linearly independent on `U`, then the formal Taylor expansion
`x ↦ ∑ i, x i • formalMultilinearToMvPowerSeries r (p i)` is injective into `MvPowerSeries (Fin r)
ℂ`. -/
theorem analyticOnNhd_formalTaylor_injective {r d : ℕ} {U : Set (Fin r → ℂ)}
    (hU : IsPreconnected U) {b₀ : Fin r → ℂ} (hb₀ : b₀ ∈ U)
    {g : Fin d → (Fin r → ℂ) → ℂ} {p : Fin d → FormalMultilinearSeries ℂ (Fin r → ℂ) ℂ}
    (hg_an : ∀ i, AnalyticOnNhd ℂ (g i) U) (hp : ∀ i, HasFPowerSeriesAt (g i) (p i) b₀)
    (hli : LinearIndependent ℂ (fun i : Fin d ↦ fun b : U ↦ g i b.1)) :
    Function.Injective (fun x : Fin d → ℂ ↦
      ∑ i : Fin d, x i • formalMultilinearToMvPowerSeries r (p i)) := by
  intro x y hxy
  dsimp only at hxy
  suffices h0 : x - y = 0 by exact sub_eq_zero.mp h0
  let z : Fin d → ℂ := x - y
  have hsum_series : formalMultilinearToMvPowerSeries r (∑ i : Fin d, z i • p i) = 0 := by
    rw [map_sum]
    have hsub : ∑ i : Fin d, z i • formalMultilinearToMvPowerSeries r (p i) =
        (∑ i : Fin d, x i • formalMultilinearToMvPowerSeries r (p i)) -
          ∑ i : Fin d, y i • formalMultilinearToMvPowerSeries r (p i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [z, sub_smul]
    simp only [map_smul]
    rw [hsub, hxy, sub_self]
  have hhas : ∀ s : Finset (Fin d),
      HasFPowerSeriesAt (fun b ↦ ∑ i ∈ s, z i • g i b) (∑ i ∈ s, z i • p i) b₀ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : constFormalMultilinearSeries ℂ (Fin r → ℂ) (0 : ℂ) = 0 := by
        ext n v; cases n <;> simp [constFormalMultilinearSeries]
      simpa [h0] using hasFPowerSeriesAt_const (𝕜 := ℂ) (e := b₀) (c := (0 : ℂ))
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hp a).const_smul (c := z a)).add ih
  have han : AnalyticOnNhd ℂ (fun b ↦ ∑ i : Fin d, z i • g i b) U := fun b hb ↦ by
    have hpt : ∀ s : Finset (Fin d), AnalyticAt ℂ (fun w ↦ ∑ i ∈ s, z i • g i w) b := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact analyticAt_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (AnalyticAt.const_smul (c := z a) (hg_an a b hb)).add ih
    exact hpt Finset.univ
  have hev0 : (fun b ↦ ∑ i : Fin d, z i • g i b) =ᶠ[𝓝 b₀] 0 := by
    filter_upwards [(hhas Finset.univ).eventually_hasSum_sub] with b hb
    have hzero_term : ∀ n : ℕ, (∑ i : Fin d, z i • p i) n (fun _ ↦ b - b₀) = 0 := fun n ↦ by
      rw [formalMultilinearToMvPowerSeries_eval_homog, hsum_series]
      simp
    simp_rw [hzero_term] at hb
    exact hb.unique hasSum_zero
  have heqU := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hb₀ hev0
  have hlin : ∑ i : Fin d, z i • (fun b : U ↦ g i b.1) = 0 := by
    ext ⟨b, hb⟩
    simpa [Finset.sum_apply, Pi.smul_apply] using heqU hb
  exact funext (Fintype.linearIndependent_iff.mp hli z hlin)


end UnitaryPELBallAnalyticBridge

/-! ### 4. Concrete `0`-Binder Non-Vacuity Witnesses and Drop-One-Hypothesis Sharpness Tests -/

section NonVacuityAndSharpness

private def twoVarQuadExp : Fin 4 → (Fin 2 →₀ ℕ)
  | 0 => 0
  | 1 => Finsupp.single 0 1
  | 2 => Finsupp.single 1 1
  | 3 => Finsupp.single 0 2

private lemma twoVarQuadExp_injective : Function.Injective twoVarQuadExp := by
  intro i j hij
  have h0 : twoVarQuadExp i 0 = twoVarQuadExp j 0 := congrArg (fun f ↦ f 0) hij
  have h1 : twoVarQuadExp i 1 = twoVarQuadExp j 1 := congrArg (fun f ↦ f 1) hij
  fin_cases i <;> fin_cases j <;> first | rfl | simp [twoVarQuadExp] at h0 h1

private def twoVarQuadTaylor : (Fin 4 → ℚ) →ₗ[ℚ] MvPowerSeries (Fin 2) ℚ where
  toFun x := ∑ i : Fin 4, MvPowerSeries.monomial (twoVarQuadExp i) (x i)
  map_add' x y := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_eq_mul, map_smul]

private lemma twoVarQuadTaylor_coeff (x : Fin 4 → ℚ) (i : Fin 4) :
    MvPowerSeries.coeff (twoVarQuadExp i) (twoVarQuadTaylor x) = x i := by
  dsimp only [twoVarQuadTaylor, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum, Finset.sum_eq_single i]
  · exact MvPowerSeries.coeff_monomial_same _ _
  · intro j _ hji
    exact MvPowerSeries.coeff_monomial_ne (fun h ↦ hji (twoVarQuadExp_injective h.symm)) _
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma twoVarQuadTaylor_injective : Function.Injective twoVarQuadTaylor := by
  rw [injective_iff_map_eq_zero]; intro x hx; ext i
  rw [← twoVarQuadTaylor_coeff x i, hx, map_zero]; rfl

/-- Non-vacuity witness 1 (`0`-binder): instantiates `exists_integral_hodgeSection_codim_sandwich`
over `ℚ` with `d = 4`, `ι = Fin 2`, `k_lo = 2`, `k_hi = 3`, weight `w = 4 ≥ 1`, and interior ball
point `z = ![1 / 2] ≠ 0` (`ballBoundaryGap z = 3 / 4 > 0`), producing an explicit nonzero integral
section `Fin 4 → 𝓞 ℚ` of exact lowest non-vanishing Taylor jet order `2`, Bost–Northcott norm
lower bound, `hodgeSectionShift H ≤ 2`, and positive archimedean Serre–Tate norm. -/
private example :
    let hb : 0 < ballBoundaryGap (![(1 / 2 : ℂ)] : Fin 1 → ℂ) := by
      have h := (unitaryOneBall_metric_identities 0 (![(1 / 2 : ℂ)] : Fin 1 → ℂ)).1
      have hnorm : ‖(![(1 / 2 : ℂ)] : Fin 1 → ℂ) 0‖ = (1 / 2 : ℝ) := by simp
      have hgap : ballBoundaryGap (![(1 / 2 : ℂ)] : Fin 1 → ℂ) = 3 / 4 := by
        rw [h, hnorm]; change (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4; norm_num
      rw [hgap]; norm_num
    let H : HodgeSectionMetric ℚ 4 1 :=
      ⟨LinearEquiv.refl ℚ (Fin 4 → ℚ), 4, ![(1 / 2 : ℂ)], hb, 2⟩
    ∃ (s_int : Fin 4 → 𝓞 ℚ),
      let s : Fin 4 → ℚ := fun i ↦ (s_int i : ℚ)
      s_int ≠ 0 ∧ taylorJetMap ℚ 2 (twoVarQuadTaylor s) = 0 ∧
      (twoVarQuadTaylor s).order = (2 : ℕ∞) ∧ stratumJetMap ℚ 2 (twoVarQuadTaylor s) ≠ 0 ∧
      taylorJetMap ℚ 3 (twoVarQuadTaylor s) ≠ 0 ∧ -hodgeSectionShift H ≤ hodgeSectionLogNorm H s ∧
      hodgeSectionShift H ≤ 2 ∧
      0 < serreTateJetNormSq 3 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ 1)
        (fun α ↦
          ((MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α) (twoVarQuadTaylor s) : ℚ) : ℂ))
      := by
  dsimp only
  have hb : 0 < ballBoundaryGap (![(1 / 2 : ℂ)] : Fin 1 → ℂ) := by
    have h := (unitaryOneBall_metric_identities 0 (![(1 / 2 : ℂ)] : Fin 1 → ℂ)).1
    have hnorm : ‖(![(1 / 2 : ℂ)] : Fin 1 → ℂ) 0‖ = (1 / 2 : ℝ) := by simp
    have hgap : ballBoundaryGap (![(1 / 2 : ℂ)] : Fin 1 → ℂ) = 3 / 4 := by
      rw [h, hnorm]; change (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4; norm_num
    rw [hgap]; norm_num
  let H : HodgeSectionMetric ℚ 4 1 := ⟨LinearEquiv.refl ℚ (Fin 4 → ℚ), 4, ![(1 / 2 : ℂ)], hb, 2⟩
  have hcard : (jetIndexSet (Fin 2) 2).card < Module.finrank ℚ (⊤ : Submodule ℚ (Fin 4 → ℚ)) := by
    rw [card_jetIndexSet_fin_two, finrank_top, Module.finrank_fin_fun]; norm_num
  have hker3 : LinearMap.ker ((taylorJetMap ℚ 3).comp twoVarQuadTaylor) = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have hle := (mem_ker_taylorJetMap_iff_le_order 3 (twoVarQuadTaylor x)).mp
      (LinearMap.mem_ker.mpr hx)
    rw [Submodule.mem_bot]; ext i; rw [← twoVarQuadTaylor_coeff x i]
    refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_ hle)
    fin_cases i <;> simp [twoVarQuadExp, Finsupp.degree_single]
    norm_num
  have hrng3 : Module.finrank ℚ
      (LinearMap.range ((taylorJetMap ℚ 3).comp twoVarQuadTaylor)) = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((taylorJetMap ℚ 3).comp twoVarQuadTaylor)
    rwa [hker3, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
  have hwin : 4 < Module.finrank ℚ (LinearMap.range ((taylorJetMap ℚ 3).comp twoVarQuadTaylor)) +
      (Module.finrank ℚ (⊤ : Submodule ℚ (Fin 4 → ℚ)) - (jetIndexSet (Fin 2) 2).card) := by
    rw [hrng3, finrank_top, Module.finrank_fin_fun, card_jetIndexSet_fin_two]; norm_num
  obtain ⟨s_int, k₀, hs_ne, -, hk_lo, hk_hi, hjet2, hord, hstr, hjet3, hbost, hshift_le⟩ :=
    (exists_integral_hodgeSection_codim_sandwich H hb twoVarQuadTaylor_injective ⊤ 2 3).2.2
      hcard hwin
  have hk2 : k₀ = 2 := by omega
  subst hk2
  have hnorm := (taylorJetMap_serreTateJetNormSq_pos_iff (Rat.castHom ℂ) 3
    (rad := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (w := fun _ : Fin 2 ↦ (1 : ℝ))
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (twoVarQuadTaylor (fun i ↦ (s_int i : ℚ)))).mpr hjet3
  exact ⟨s_int, hs_ne, hjet2, hord, hstr, hjet3, hbost, hshift_le,
    by simpa only [Rat.coe_castHom] using hnorm⟩


/-- Drop-one-hypothesis sharpness test 1: dropping `|J^(< k_lo)| < finrank K U` to equality
(`|J^(< 2)| = 3 = d` on `Fin 3 → ℚ`) eliminates every nonzero section vanishing below order `2`. -/
private example :
    let τ : (Fin 3 → ℚ) →ₗ[ℚ] MvPowerSeries (Fin 2) ℚ :=
      { toFun := fun x ↦ ∑ i : Fin 3, MvPowerSeries.monomial (twoVarQuadExp i.castSucc) (x i)
        map_add' := fun x y ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_eq_mul, map_smul] }
    (jetIndexSet (Fin 2) 2).card = Module.finrank ℚ (⊤ : Submodule ℚ (Fin 3 → ℚ)) ∧
      Function.Injective τ ∧ ∀ s : Fin 3 → ℚ, taylorJetMap ℚ 2 (τ s) = 0 → s = 0 := by
  dsimp only
  let τ : (Fin 3 → ℚ) →ₗ[ℚ] MvPowerSeries (Fin 2) ℚ :=
    { toFun := fun x ↦ ∑ i : Fin 3, MvPowerSeries.monomial (twoVarQuadExp i.castSucc) (x i)
      map_add' := fun x y ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_eq_mul, map_smul] }
  have hcoeff : ∀ (s : Fin 3 → ℚ) (i : Fin 3),
      MvPowerSeries.coeff (twoVarQuadExp i.castSucc) (τ s) = s i := fun s i ↦ by
    dsimp only [τ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, Finset.sum_eq_single i]
    · exact MvPowerSeries.coeff_monomial_same _ _
    · intro j _ hji
      exact MvPowerSeries.coeff_monomial_ne
        (fun h ↦ hji (Fin.castSucc_injective 3 (twoVarQuadExp_injective h.symm))) _
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hker : ∀ s : Fin 3 → ℚ, taylorJetMap ℚ 2 (τ s) = 0 → s = 0 := fun s hs ↦ by
    have hle := (mem_ker_taylorJetMap_iff_le_order 2 (τ s)).mp (LinearMap.mem_ker.mpr hs)
    ext i; rw [← hcoeff s i]
    refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_ hle)
    fin_cases i <;> simp [twoVarQuadExp, Finsupp.degree_single]
  have hinj : Function.Injective τ :=
    (injective_iff_map_eq_zero τ).mpr fun s hs ↦ hker s (by rw [hs, map_zero])
  exact ⟨by rw [card_jetIndexSet_fin_two, finrank_top, Module.finrank_fin_fun], hinj, hker⟩

/-- Drop-one-hypothesis sharpness test 2: dropping `coeff d f ∉ I` causes modulo-`3` reduction of
`6 · X₀²` to vanish identically on every jet space. -/
private example :
    let f : MvPowerSeries (Fin 1) ℤ := MvPowerSeries.monomial (Finsupp.single 0 2) 6
    f.order = (2 : ℕ∞) ∧ stratumJetMap ℚ 2 (f.map (Int.castRingHom ℚ)) ≠ 0 ∧
      (f.map (Ideal.Quotient.mk (Ideal.span {(3 : ℤ)}))).order = ⊤ ∧
      taylorJetMap (ℤ ⧸ Ideal.span {(3 : ℤ)}) 3
        (f.map (Ideal.Quotient.mk (Ideal.span {(3 : ℤ)}))) = 0 := by
  dsimp only
  let f : MvPowerSeries (Fin 1) ℤ := MvPowerSeries.monomial (Finsupp.single 0 2) 6
  have hf_ord : f.order = (2 : ℕ∞) := by
    simp [f, MvPowerSeries.order_monomial_of_ne_zero (by decide : (6 : ℤ) ≠ 0),
      Finsupp.degree_single]
  have hfQ_ord : (f.map (Int.castRingHom ℚ)).order = (2 : ℕ∞) := by
    rw [(order_map_eq_of_injective Int.cast_injective f 3).1, hf_ord]
  have hmap0 : f.map (Ideal.Quotient.mk (Ideal.span {(3 : ℤ)})) = 0 := by
    rw [MvPowerSeries.map_monomial,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩), map_zero]
  exact ⟨hf_ord, (stratumJetMap_ne_zero_iff_order_eq hfQ_ord.ge).mpr hfQ_ord,
    by rw [hmap0, MvPowerSeries.order_zero], by rw [hmap0, map_zero]⟩

/-- Drop-one-hypothesis sharpness test 3: dropping `Function.Injective τ` allows a nonzero section
whose formal Taylor series vanishes to infinite order (`order = ⊤`). -/
private example :
    let τ : (Fin 2 → ℚ) →ₗ[ℚ] MvPowerSeries (Fin 1) ℚ :=
      { toFun := fun x ↦ MvPowerSeries.C (x 0)
        map_add' := fun x y ↦ by simp [Pi.add_apply]
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul]
          exact (Algebra.smul_def c (MvPowerSeries.C (x 0))).symm }
    ∃ s : Fin 2 → ℚ, s ≠ 0 ∧ (τ s).order = ⊤ ∧ ∀ K : ℕ, taylorJetMap ℚ K (τ s) = 0 := by
  dsimp only
  exact ⟨![(0 : ℚ), 1], fun h ↦ by simpa using congrFun h 1, by simp, fun _ ↦ by simp⟩

end NonVacuityAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.JetNonvanishingCriteria
