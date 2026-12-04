module

public import PaperLib.NumberTheory.Unit.DirichletLogLatticeRepInterop.GaloisCovolumeBridge
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.QuadraticOrder.NormOne

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.QuadraticOrder.Basic

/-!
# Units, Logarithmic Minkowski Lattice, Regulator Covolumes, and Cyclotomic Units

This module develops four interconnected foundational topics in algebraic number theory over
standard Lean axioms:

1. **Kronecker's theorem on roots of unity**:
   `PaperLib.NumberTheory.UnitsIntPolyPrimes.kroneckerRootsOfUnity_unitNormOne`,
   `PaperLib.NumberTheory.UnitsIntPolyPrimes.kronecker_le_one_iff`,
   `PaperLib.NumberTheory.UnitsIntPolyPrimes.kronecker_norm_le_one_iff`,
   `PaperLib.NumberTheory.UnitsIntPolyPrimes.kronecker_eq_one_iff`,
   `PaperLib.NumberTheory.UnitsIntPolyPrimes.kronecker_complexEmbedding_iff`, and
   `PaperLib.NumberTheory.UnitsIntPolyPrimes.kronecker_mem_torsion_iff` characterize algebraic
   integers whose infinite-place valuations are bounded by `1` (or equal to `1`) as zero or
   roots of unity, accompanied by concrete rational examples.
2. **Logarithmic Minkowski embedding and regulator covolume transformation**:
   Building on `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.unitLogSublattice` from
   `PaperLib.NumberTheory.Unit.DirichletLogLatticeRepInterop.GaloisCovolumeBridge`,
   `PaperLib.NumberTheory.UnitsIntPolyPrimes.subgroupRegulator` measures the covolume of the
   logarithmic image of a unit subgroup in `logSpace K`, paired with kernel identification
   (`logEmbedding_ker_eq_torsion`, `logEmbedding_eq_zero_iff_mem_torsion`), discreteness and rank
   (`unitLattice_discrete_and_rank`), and the exact covolume-index scaling laws
   `subgroupRegulator_div_subgroupRegulator_of_le`, `subgroupRegulator_div_regulator`, and
   `regulator_index_ratio_of_le`.
3. **Real quadratic fundamental units, Pell units, and imaginary quadratic unit finiteness**:
   `PaperLib.NumberTheory.UnitsIntPolyPrimes.realQuadraticFundamentalUnit_regulator` and
   `PaperLib.NumberTheory.UnitsIntPolyPrimes.realQuadratic_rank_eq_one` establish rank `1`,
   existence and uniqueness of the fundamental unit `ε` with `1 < σ ε` under a real embedding,
   the regulator formula `regulator K = Real.log (w ε)`, and
   `|Real.log (w u)| = |k| * regulator K`. This is paired with the Pell-unit link
   (`pellUnit_embedding_injective`, `realQuadraticOrder_infinite_normOneUnits`), concrete
   Pell-unit examples, and imaginary quadratic unit finiteness and exact unit cardinalities
   `{2, 4, 6}` (`imaginaryQuadratic_units_finite_and_regulator`,
   `imaginaryQuadraticOrder_card_units`).
4. **Sinnott-Washington cyclotomic units**:
   `PaperLib.NumberTheory.UnitsIntPolyPrimes.cyclotomicUnitSum` and
   `PaperLib.NumberTheory.UnitsIntPolyPrimes.cyclotomicUnitOfCoprime` construct the cyclotomic
   units `(1 - ζ^a) / (1 - ζ)` for `Nat.Coprime a n` (`2 ≤ n`), establishing integrality,
   explicit Bézout inverses, norm one, the complex sine-ratio modulus formula
   (`norm_cyclotomicUnit_complex`), real symmetry under complex conjugation
   (`star_symmetrizedCyclotomicUnit`, `im_complexEmbedding_symmetrizedCyclotomicUnit`),
   the regulator-index relation
   `PaperLib.NumberTheory.UnitsIntPolyPrimes.cyclotomicUnit_norm_indexRelation`, and concrete
   `n = 5, a = 2` examples.

## Main definitions

- `PaperLib.NumberTheory.UnitsIntPolyPrimes.subgroupRegulator`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.cyclotomicUnitSum`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.cyclotomicUnitOfCoprime`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.symmetrizedCyclotomicUnit`

## Main results

- `PaperLib.NumberTheory.UnitsIntPolyPrimes.kroneckerRootsOfUnity_unitNormOne`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.kronecker_le_one_iff`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.kronecker_eq_one_iff`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.kronecker_mem_torsion_iff`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.unitLattice_discrete_and_rank`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.subgroupRegulator_div_subgroupRegulator_of_le`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.subgroupRegulator_div_regulator`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.realQuadraticFundamentalUnit_regulator`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.realQuadraticOrder_infinite_normOneUnits`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.imaginaryQuadratic_units_finite_and_regulator`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.imaginaryQuadraticOrder_card_units`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.norm_cyclotomicUnit_complex`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.star_symmetrizedCyclotomicUnit`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.cyclotomicUnit_norm_indexRelation`

## References

- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  83, Springer-Verlag, 1997. DOI: `10.1007/978-1-4612-1934-7`
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer-Verlag, Berlin, 1999. DOI: `10.1007/978-3-662-03983-0`
- W. Sinnott, *On the Stickelberger ideal and the circular units of a cyclotomic field*,
  Annals of Mathematics 108 (1978), no. 1, 107–134. DOI: `10.2307/1970932`
- W. Sinnott, *On the Stickelberger ideal and the circular units of an abelian field*,
  Inventiones Mathematicae 62 (1980), no. 2, 181–234. DOI: `10.1007/bf01389158`
- S. Lang, *Algebraic Number Theory*, Springer, New York, 1994.
  DOI: `10.1007/978-1-4612-0853-2`
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer-Verlag, New York, 1990. DOI: `10.1007/978-1-4757-2103-4`
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008. DOI: `10.1093/oso/9780199219858.001.0001`
-/

public section

namespace PaperLib.NumberTheory.UnitsIntPolyPrimes

open NumberField NumberField.Units NumberField.InfinitePlace
open scoped NumberField

/-! ## Section 1: Kronecker's Theorem on Algebraic Integers of Modulus `≤ 1` and `= 1` -/

/-- A nonzero algebraic integer whose valuations at all infinite places are at most `1`
has finite multiplicative order (Kronecker's theorem). -/
theorem isOfFinOrder_of_le_one_infinitePlace {K : Type*} [Field K] [NumberField K]
    {x : 𝓞 K} (hx₀ : x ≠ 0) (hx : ∀ w : InfinitePlace K, w (x : K) ≤ 1) :
    IsOfFinOrder x := by
  have hxK : (x : K) ≠ 0 := fun h => hx₀ (Subtype.ext h)
  have hφ : ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ 1 :=
    (NumberField.InfinitePlace.le_iff_le (x : K) 1).mp hx
  obtain ⟨n, hn, hpow⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hxK x.2 hφ
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨n, hn, Subtype.ext ?_⟩
  change (x : K) ^ n = 1
  exact hpow

/-- Every root of unity in `𝓞 K` has valuation `1` at every infinite place. -/
theorem infinitePlace_eq_one_of_isOfFinOrder {K : Type*} [Field K]
    {x : 𝓞 K} (hx : IsOfFinOrder x) (w : InfinitePlace K) :
    w (x : K) = 1 := by
  rw [isOfFinOrder_iff_pow_eq_one] at hx
  obtain ⟨n, hn, hpow⟩ := hx
  have hwn : (w (x : K)) ^ n = 1 := by
    rw [← map_pow]
    have hcoe : (x : K) ^ n = 1 := by exact_mod_cast hpow
    rw [hcoe, map_one]
  exact (pow_eq_one_iff_of_nonneg (apply_nonneg w (x : K)) hn.ne').mp hwn

/-- Every root of unity in `𝓞 K` has absolute field norm `1`. -/
theorem abs_norm_eq_one_of_isOfFinOrder {K : Type*} [Field K] [NumberField K]
    {x : 𝓞 K} (hx : IsOfFinOrder x) :
    |Algebra.norm ℚ (x : K)| = 1 := by
  have hprod : ∏ w : InfinitePlace K, w (x : K) ^ w.mult =
      ((|Algebra.norm ℚ (x : K)| : ℚ) : ℝ) :=
    NumberField.InfinitePlace.prod_eq_abs_norm (x : K)
  have hone : ∏ w : InfinitePlace K, w (x : K) ^ w.mult = 1 := by
    apply Finset.prod_eq_one
    intro w _
    rw [infinitePlace_eq_one_of_isOfFinOrder hx w, one_pow]
  have hreal : ((|Algebra.norm ℚ (x : K)| : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
    rw [← hprod, hone]
    norm_num
  exact Rat.cast_injective hreal

/-- Kronecker's theorem: a nonzero algebraic integer `x : 𝓞 K` with all infinite places
bounded by `1` is a unit of finite order with norm `1` and modulus `1` at every infinite place
and every complex embedding. -/
theorem kroneckerRootsOfUnity_unitNormOne {K : Type*} [Field K] [NumberField K]
    {x : 𝓞 K} (hx₀ : x ≠ 0) (hx : ∀ w : InfinitePlace K, w (x : K) ≤ 1) :
    IsUnit x ∧ IsOfFinOrder x ∧ |Algebra.norm ℚ (x : K)| = 1 ∧
      (∀ w : InfinitePlace K, w (x : K) = 1) ∧
      (∀ φ : K →+* ℂ, ‖φ (x : K)‖ = 1) := by
  have hfin : IsOfFinOrder x := isOfFinOrder_of_le_one_infinitePlace hx₀ hx
  have hplace : ∀ w : InfinitePlace K, w (x : K) = 1 :=
    infinitePlace_eq_one_of_isOfFinOrder hfin
  refine ⟨hfin.isUnit, hfin, abs_norm_eq_one_of_isOfFinOrder hfin, hplace, ?_⟩
  exact (NumberField.InfinitePlace.eq_iff_eq (x : K) 1).mp hplace

/-- Kronecker's theorem (`≤ 1` bidirectional characterization): an algebraic integer has
valuation `≤ 1` at all infinite places iff it is `0` or a root of unity. -/
theorem kronecker_le_one_iff {K : Type*} [Field K] [NumberField K] (x : 𝓞 K) :
    (∀ w : InfinitePlace K, w (x : K) ≤ 1) ↔ x = 0 ∨ IsOfFinOrder x := by
  constructor
  · intro hx
    by_cases hx₀ : x = 0
    · exact Or.inl hx₀
    · exact Or.inr (isOfFinOrder_of_le_one_infinitePlace hx₀ hx)
  · rintro (rfl | hfin) w
    · simp
    · exact le_of_eq (infinitePlace_eq_one_of_isOfFinOrder hfin w)

/-- Kronecker's theorem (`≤ 1` complex-embedding characterization). -/
theorem kronecker_norm_le_one_iff {K : Type*} [Field K] [NumberField K] (x : 𝓞 K) :
    (∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ 1) ↔ x = 0 ∨ IsOfFinOrder x := by
  rw [← NumberField.InfinitePlace.le_iff_le, kronecker_le_one_iff]

/-- Kronecker's theorem (`= 1` bidirectional characterization at infinite places). -/
theorem kronecker_eq_one_iff {K : Type*} [Field K] [NumberField K] (x : 𝓞 K) :
    (∀ w : InfinitePlace K, w (x : K) = 1) ↔ IsOfFinOrder x := by
  constructor
  · intro hx
    have hx₀ : x ≠ 0 := by
      intro h
      obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
      have hw := hx w
      rw [h] at hw
      simp at hw
    exact isOfFinOrder_of_le_one_infinitePlace hx₀ (fun w => le_of_eq (hx w))
  · exact infinitePlace_eq_one_of_isOfFinOrder

/-- Kronecker's theorem (`= 1` bidirectional characterization at complex embeddings). -/
theorem kronecker_complexEmbedding_iff {K : Type*} [Field K] [NumberField K] (x : 𝓞 K) :
    (∀ φ : K →+* ℂ, ‖φ (x : K)‖ = 1) ↔ IsOfFinOrder x := by
  rw [← NumberField.InfinitePlace.eq_iff_eq, kronecker_eq_one_iff]

/-- A unit in `(𝓞 K)ˣ` lies in the torsion subgroup iff all its infinite-place valuations
are at most `1` (equivalently equal to `1`). -/
theorem kronecker_mem_torsion_iff {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ) :
    u ∈ NumberField.Units.torsion K ↔ ∀ w : InfinitePlace K, w ((u : 𝓞 K) : K) ≤ 1 := by
  rw [NumberField.Units.mem_torsion K]
  constructor
  · intro h w
    exact le_of_eq (h w)
  · intro h w
    exact (kroneckerRootsOfUnity_unitNormOne u.ne_zero h).2.2.2.1 w

/- Concrete witness for Kronecker's theorem: `-1 : 𝓞 ℚ` is a root of unity of modulus `1`. -/
example :
    IsUnit (-1 : 𝓞 ℚ) ∧ IsOfFinOrder (-1 : 𝓞 ℚ) ∧
      (∀ w : InfinitePlace ℚ, w ((-1 : 𝓞 ℚ) : ℚ) = 1) := by
  have h1 : (-1 : 𝓞 ℚ) ≠ 0 := by
    intro h
    have hq : (-1 : ℚ) = 0 := congrArg Subtype.val h
    norm_num at hq
  have hw : ∀ w : InfinitePlace ℚ, w ((-1 : 𝓞 ℚ) : ℚ) ≤ 1 := by
    intro w
    rw [show ((-1 : 𝓞 ℚ) : ℚ) = -1 from rfl, Rat.infinitePlace_apply]
    norm_num
  obtain ⟨hu, hfin, _, hplace, _⟩ := kroneckerRootsOfUnity_unitNormOne h1 hw
  exact ⟨hu, hfin, hplace⟩

/- Sharpness counterexample: `2 : 𝓞 ℚ` is nonzero with valuation `2 > 1` and is neither a unit
nor of finite order. -/
example :
    (2 : 𝓞 ℚ) ≠ 0 ∧ ¬ IsOfFinOrder (2 : 𝓞 ℚ) ∧ ¬ IsUnit (2 : 𝓞 ℚ) ∧
      1 < Rat.infinitePlace ((2 : 𝓞 ℚ) : ℚ) := by
  have hval : Rat.infinitePlace ((2 : 𝓞 ℚ) : ℚ) = 2 := by
    rw [show ((2 : 𝓞 ℚ) : ℚ) = 2 from rfl, Rat.infinitePlace_apply]
    norm_num
  have hne : (2 : 𝓞 ℚ) ≠ 0 := by
    intro h
    have hq : (2 : ℚ) = 0 := congrArg Subtype.val h
    norm_num at hq
  have hnotfin : ¬ IsOfFinOrder (2 : 𝓞 ℚ) := by
    intro hfin
    have := infinitePlace_eq_one_of_isOfFinOrder hfin Rat.infinitePlace
    linarith
  have hnotunit : ¬ IsUnit (2 : 𝓞 ℚ) := by
    intro hu
    obtain ⟨u, hu'⟩ := hu
    have hnorm := NumberField.Units.norm ℚ u
    have hcoe : algebraMap (𝓞 ℚ) ℚ (u : 𝓞 ℚ) = 2 := congrArg Subtype.val hu'
    rw [hcoe] at hnorm
    norm_num at hnorm
  exact ⟨hne, hnotfin, hnotunit, by linarith⟩

/- Sharpness counterexample: `0 : 𝓞 ℚ` has valuation `≤ 1` at every infinite place but does not
have finite multiplicative order. -/
example :
    (∀ w : InfinitePlace ℚ, w ((0 : 𝓞 ℚ) : ℚ) ≤ 1) ∧ ¬ IsOfFinOrder (0 : 𝓞 ℚ) := by
  refine ⟨fun w => by simp, ?_⟩
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  have h0 : (0 : 𝓞 ℚ) ^ n = 0 := zero_pow hn.ne'
  rw [h0] at hpow
  have hq : (0 : ℚ) = 1 := congrArg Subtype.val hpow
  norm_num at hq

/-! ## Section 2: Logarithmic Minkowski Embedding, Unit Lattice, and Regulator Covolume -/

/-- The kernel of the logarithmic Minkowski embedding is the torsion subgroup `μ(K)`. -/
theorem logEmbedding_ker_eq_torsion (K : Type*) [Field K] [NumberField K] :
    (NumberField.Units.logEmbedding K).ker = (NumberField.Units.torsion K).toAddSubgroup :=
  NumberField.Units.dirichletUnitTheorem.logEmbedding_ker

/-- A unit lies in the kernel of `logEmbedding` iff it lies in the torsion subgroup `μ(K)`. -/
theorem logEmbedding_eq_zero_iff_mem_torsion {K : Type*} [Field K] [NumberField K]
    (u : (𝓞 K)ˣ) :
    NumberField.Units.logEmbedding K (Additive.ofMul u) = 0 ↔
      u ∈ NumberField.Units.torsion K :=
  NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff

/-- A unit lies in the kernel of `logEmbedding` iff it has finite multiplicative order. -/
theorem logEmbedding_eq_zero_iff_isOfFinOrder {K : Type*} [Field K] [NumberField K]
    (u : (𝓞 K)ˣ) :
    NumberField.Units.logEmbedding K (Additive.ofMul u) = 0 ↔ IsOfFinOrder u := by
  rw [logEmbedding_eq_zero_iff_mem_torsion]
  constructor
  · intro hu
    have hpow := NumberField.Units.pow_torsionOrder_eq_one K hu
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨NumberField.Units.torsionOrder K, NumberField.Units.torsionOrder_pos K, hpow⟩
  · intro hfin
    rw [NumberField.Units.mem_torsion K]
    have hfin' : IsOfFinOrder (u : 𝓞 K) := by
      rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
      obtain ⟨n, hn, hpow⟩ := hfin
      refine ⟨n, hn, ?_⟩
      rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
    exact infinitePlace_eq_one_of_isOfFinOrder hfin'

/-- Geometric summary of Dirichlet's unit theorem: the unit lattice is a discrete full-rank
`ℤ`-lattice in `logSpace K` of rank `r₁ + r₂ - 1`. -/
theorem unitLattice_discrete_and_rank (K : Type*) [Field K] [NumberField K] :
    DiscreteTopology (NumberField.Units.unitLattice K) ∧
      Submodule.span ℝ
        (NumberField.Units.unitLattice K : Set (NumberField.Units.dirichletUnitTheorem.logSpace K))
        = ⊤ ∧
      Module.finrank ℤ (NumberField.Units.unitLattice K) = NumberField.Units.rank K ∧
      Module.finrank ℝ (NumberField.Units.dirichletUnitTheorem.logSpace K) =
        NumberField.Units.rank K ∧
      NumberField.Units.rank K + 1 =
        InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K := by
  refine ⟨inferInstance, NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top K,
    NumberField.Units.unitLattice_rank K, NumberField.Units.finrank_eq_rank K, ?_⟩
  have h1 := NumberField.Units.rank_add_nrComplexPlaces_add_one (K := K)
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  omega

section SubgroupRegulatorDef

attribute [local instance 10] Classical.propDecidable

/-- The regulator of a subgroup `S ≤ (𝓞 K)ˣ`, defined as the covolume of its logarithmic
image `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.unitLogSublattice K S` in
`logSpace K`. -/
noncomputable def subgroupRegulator (K : Type*) [Field K] [NumberField K]
    (S : Subgroup (𝓞 K)ˣ) : ℝ :=
  ZLattice.covolume
    (PaperLib.NumberTheory.DirichletLogLatticeRepInterop.unitLogSublattice K S)

/-- Defining identity of `subgroupRegulator`. -/
theorem subgroupRegulator_def (K : Type*) [Field K] [NumberField K]
    (S : Subgroup (𝓞 K)ˣ) :
    subgroupRegulator K S =
      ZLattice.covolume
        (PaperLib.NumberTheory.DirichletLogLatticeRepInterop.unitLogSublattice K S) := by
  rw [subgroupRegulator]

end SubgroupRegulatorDef

/-- Adjoining torsion does not change `subgroupRegulator`. -/
@[simp]
theorem subgroupRegulator_sup_torsion {K : Type*} [Field K] [NumberField K]
    (S : Subgroup (𝓞 K)ˣ) :
    subgroupRegulator K (S ⊔ NumberField.Units.torsion K) = subgroupRegulator K S := by
  simp only [subgroupRegulator,
    PaperLib.NumberTheory.DirichletLogLatticeRepInterop.unitLogSublattice_sup_torsion]

/-- The subgroup regulator of `⊤` is the field regulator `NumberField.Units.regulator K`. -/
@[simp]
theorem subgroupRegulator_top (K : Type*) [Field K] [NumberField K] :
    subgroupRegulator K ⊤ = NumberField.Units.regulator K := by
  rw [subgroupRegulator_def]
  have h :=
    PaperLib.NumberTheory.DirichletLogLatticeRepInterop.finiteIndexSubgroup_unitLog_covolume
      K (⊤ : Subgroup (𝓞 K)ˣ)
  simp only [top_sup_eq, Subgroup.index_top, Nat.cast_one, one_mul] at h
  convert h

/-- For a maximal-rank family `u`, `subgroupRegulator` of `closure (range u)` agrees with
`NumberField.Units.regOfFamily u`. -/
theorem subgroupRegulator_closure_eq_regOfFamily {K : Type*} [Field K] [NumberField K]
    {u : Fin (NumberField.Units.rank K) → (𝓞 K)ˣ} (hu : NumberField.Units.IsMaxRank u) :
    subgroupRegulator K (Subgroup.closure (Set.range u)) = NumberField.Units.regOfFamily u := by
  classical
  rw [subgroupRegulator_def, NumberField.Units.regOfFamily_of_isMaxRank hu]
  have hsub : PaperLib.NumberTheory.DirichletLogLatticeRepInterop.unitLogSublattice K
      (Subgroup.closure (Set.range u)) =
      Submodule.span ℤ (Set.range (NumberField.Units.basisOfIsMaxRank hu)) := by
    apply Submodule.toAddSubgroup_injective
    rw [NumberField.Units.span_basisOfIsMaxRank hu]
    ext y
    simp only [Submodule.mem_toAddSubgroup,
      PaperLib.NumberTheory.DirichletLogLatticeRepInterop.unitLogSublattice_mem_iff,
      AddSubgroup.mem_map]
    exact ⟨fun ⟨v, hv, hy⟩ => ⟨Additive.ofMul v, hv, hy⟩,
      fun ⟨v, hv, hy⟩ => ⟨Additive.toMul v, hv, hy⟩⟩
  rw [hsub]

/-- Regulator covolume transformation under finite-index subgroup inclusion `V ≤ U`
containing the torsion subgroup: `Reg(V) / Reg(U) = [U : V]`. -/
theorem subgroupRegulator_div_subgroupRegulator_of_le {K : Type*} [Field K] [NumberField K]
    {V U : Subgroup (𝓞 K)ˣ} (hVU : V ≤ U) (htors : NumberField.Units.torsion K ≤ V)
    [V.FiniteIndex] :
    subgroupRegulator K V / subgroupRegulator K U = (V.relIndex U : ℝ) := by
  have : U.FiniteIndex := Subgroup.finiteIndex_of_le hVU
  have hrel :=
    PaperLib.NumberTheory.DirichletLogLatticeRepInterop.finiteIndexSubgroup_unitLog_rel_covolume
      K hVU
  have hU_cov :=
    PaperLib.NumberTheory.DirichletLogLatticeRepInterop.finiteIndexSubgroup_unitLog_covolume
      K U
  have hU_nz : ((U ⊔ NumberField.Units.torsion K).index : ℝ) *
      NumberField.Units.regulator K ≠ 0 := by
    have : (U ⊔ NumberField.Units.torsion K).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero)
      (NumberField.Units.regulator_ne_zero K)
  rw [← hU_cov] at hU_nz
  rw [sup_eq_left.mpr htors, sup_eq_left.mpr (htors.trans hVU)] at hrel
  rw [subgroupRegulator_def, subgroupRegulator_def]
  convert (div_eq_iff hU_nz).mpr hrel

/-- Regulator covolume transformation relative to the full unit group: for a finite-index
subgroup `S` containing `torsion K`, `Reg(S) / Reg(K) = [(𝓞 K)ˣ : S]`. -/
theorem subgroupRegulator_div_regulator {K : Type*} [Field K] [NumberField K]
    {S : Subgroup (𝓞 K)ˣ} (htors : NumberField.Units.torsion K ≤ S) [S.FiniteIndex] :
    subgroupRegulator K S / NumberField.Units.regulator K = (S.index : ℝ) := by
  have hcov :=
    PaperLib.NumberTheory.DirichletLogLatticeRepInterop.finiteIndexSubgroup_unitLog_covolume
      K S
  rw [sup_eq_left.mpr htors] at hcov
  rw [subgroupRegulator_def]
  convert (div_eq_iff (NumberField.Units.regulator_ne_zero K)).mpr hcov

/-- Family regulator ratio equals the relative index of generated subgroups (modulo torsion). -/
theorem regulator_index_ratio_of_le {K : Type*} [Field K] [NumberField K]
    {u v : Fin (NumberField.Units.rank K) → (𝓞 K)ˣ}
    (hv : NumberField.Units.IsMaxRank v)
    (h : Subgroup.closure (Set.range u) ⊔ NumberField.Units.torsion K ≤
      Subgroup.closure (Set.range v) ⊔ NumberField.Units.torsion K) :
    NumberField.Units.regOfFamily u / NumberField.Units.regOfFamily v =
      ((Subgroup.closure (Set.range u) ⊔ NumberField.Units.torsion K).relIndex
        (Subgroup.closure (Set.range v) ⊔ NumberField.Units.torsion K) : ℝ) :=
  NumberField.Units.regOfFamily_div_regOfFamily hv h

/-- Index of a family-generated unit subgroup (modulo torsion) equals the regulator ratio. -/
theorem regulator_index_eq_regOfFamily_div_regulator {K : Type*} [Field K] [NumberField K]
    (u : Fin (NumberField.Units.rank K) → (𝓞 K)ˣ) :
    ((Subgroup.closure (Set.range u) ⊔ NumberField.Units.torsion K).index : ℝ) =
      NumberField.Units.regOfFamily u / NumberField.Units.regulator K :=
  (NumberField.Units.regOfFamily_div_regulator u).symm

/-! ## Section 3: Real Quadratic Fundamental Units, Pell Units, and Imaginary Quadratic Fields -/

/-- Any number field with at least one real infinite place has torsion units `±1`. -/
theorem torsion_eq_one_or_neg_one_of_isReal {K : Type*} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsReal) {ζ : (𝓞 K)ˣ}
    (hζ : ζ ∈ NumberField.Units.torsion K) :
    ζ = 1 ∨ ζ = -1 := by
  let σ : K →+* ℝ := w.embedding_of_isReal hw
  have hnorm : |σ ((ζ : 𝓞 K) : K)| = 1 := by
    have h1 := (NumberField.Units.mem_torsion K).mp hζ w
    simpa [Real.norm_eq_abs] using (NumberField.InfinitePlace.norm_embedding_of_isReal hw
      ((ζ : 𝓞 K) : K)).trans h1
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hnorm with hpos | hneg
  · left
    apply Units.ext
    apply Subtype.ext
    apply σ.injective
    change σ ((ζ : 𝓞 K) : K) = σ (1 : K)
    rw [map_one]
    exact hpos
  · right
    apply Units.ext
    apply Subtype.ext
    apply σ.injective
    change σ ((ζ : 𝓞 K) : K) = σ (-1 : K)
    rw [map_neg, map_one]
    exact hneg

/-- A real quadratic number field has unit rank `1`. -/
theorem realQuadratic_rank_eq_one {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {w : InfinitePlace K} (hw : w.IsReal) :
    NumberField.Units.rank K = 1 :=
  NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hdeg hw

private theorem coe_unit_zpow_field {K : Type*} [Field K]
    (u : (𝓞 K)ˣ) (k : ℤ) :
    (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) = ((u : 𝓞 K) : K) ^ k := by
  let f : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)
  have h : ((f (u ^ k) : Kˣ) : K) = ((f u : Kˣ) : K) ^ k := by
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
  exact h

/-- Fundamental unit and regulator theorem for real quadratic fields:
a real quadratic field `K` (with real infinite place `w`) has unit rank `1` and admits a unique
fundamental unit `ε : (𝓞 K)ˣ` with `1 < σ ε` (under the real embedding `σ` of `w`) such that
`closure {ε} ⊔ torsion K = ⊤`, `regulator K = Real.log (w ε)`, and every unit `u : (𝓞 K)ˣ`
admits a unique representation `u = ζ * ε ^ k` with `ζ ∈ torsion K`, `k : ℤ`, and
`|Real.log (w u)| = |k| * regulator K`. -/
theorem realQuadraticFundamentalUnit_regulator {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {w : InfinitePlace K} (hw : w.IsReal) :
    NumberField.Units.rank K = 1 ∧
      ∃! ε : (𝓞 K)ˣ,
        1 < w.embedding_of_isReal hw ((ε : 𝓞 K) : K) ∧
        Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤ ∧
        NumberField.Units.regulator K = Real.log (w ((ε : 𝓞 K) : K)) ∧
        ∀ u : (𝓞 K)ˣ, ∃! p : NumberField.Units.torsion K × ℤ,
          u = (p.1 : (𝓞 K)ˣ) * ε ^ p.2 ∧
          |Real.log (w ((u : 𝓞 K) : K))| = |(p.2 : ℝ)| * NumberField.Units.regulator K := by
  have hr : NumberField.Units.rank K = 1 := realQuadratic_rank_eq_one hdeg hw
  refine ⟨hr, ?_⟩
  let σ : K →+* ℝ := w.embedding_of_isReal hw
  have hmult : (w.mult : ℝ) = 1 := by exact_mod_cast hw.mult_eq_one
  have hlog_zpow : ∀ (ε u : (𝓞 K)ˣ) (ζ : (𝓞 K)ˣ) (k : ℤ),
      ζ ∈ NumberField.Units.torsion K → u = ζ * ε ^ k →
      Real.log (w ((u : 𝓞 K) : K)) = (k : ℝ) * Real.log (w ((ε : 𝓞 K) : K)) := by
    intro ε u ζ k hζ hu
    have hwu : w ((u : 𝓞 K) : K) = (w ((ε : 𝓞 K) : K)) ^ k := by
      have hcoe : ((u : 𝓞 K) : K) = ((ζ : 𝓞 K) : K) * ((ε : 𝓞 K) : K) ^ k := by
        rw [hu]
        simp [coe_unit_zpow_field]
      rw [hcoe, map_mul, (NumberField.Units.mem_torsion K).mp hζ w, one_mul, map_zpow₀]
    rw [hwu, Real.log_zpow]
  obtain ⟨g, hg⟩ := NumberField.Units.exists_closure_sup_torsion_eq_top_of_rank_eq_one hr
  have hreg_g : NumberField.Units.regulator K = |Real.log (w ((g : 𝓞 K) : K))| := by
    have h := TauCeti.NumberField.Units.regulator_eq_mult_abs_log_of_rank_eq_one hr g hg w
    simpa [hmult] using h
  have hlog_g_ne : Real.log (w ((g : 𝓞 K) : K)) ≠ 0 := by
    intro h0
    have hpos := NumberField.Units.regulator_pos (K := K)
    rw [hreg_g, h0, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have hwg_ne : w ((g : 𝓞 K) : K) ≠ 1 := by
    intro h1
    exact hlog_g_ne (by rw [h1, Real.log_one])
  have hwg_pos : 0 < w ((g : 𝓞 K) : K) := NumberField.Units.pos_at_place g w
  let ε₀ : (𝓞 K)ˣ := if 1 < w ((g : 𝓞 K) : K) then g else g⁻¹
  have hε₀_gt : 1 < w ((ε₀ : 𝓞 K) : K) := by
    by_cases h : 1 < w ((g : 𝓞 K) : K)
    · simp [ε₀, h]
    · have hlt : w ((g : 𝓞 K) : K) < 1 := lt_of_le_of_ne (not_lt.mp h) hwg_ne
      simp only [ε₀, h, ↓reduceIte]
      have hinv : w (((g⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (w ((g : 𝓞 K) : K))⁻¹ := by
        have hcoe : (((g⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = ((g : 𝓞 K) : K)⁻¹ := by simp
        rw [hcoe, map_inv₀]
      rw [hinv]
      exact one_lt_inv_iff₀.mpr ⟨hwg_pos, hlt⟩
  have hε₀_gen : Subgroup.closure {ε₀} ⊔ NumberField.Units.torsion K = ⊤ := by
    by_cases h : 1 < w ((g : 𝓞 K) : K)
    · simpa [ε₀, h] using hg
    · simpa [ε₀, h, Subgroup.closure_singleton_inv] using hg
  let ε : (𝓞 K)ˣ := if 0 < σ ((ε₀ : 𝓞 K) : K) then ε₀ else -ε₀
  have hε_abs : |σ ((ε₀ : 𝓞 K) : K)| = w ((ε₀ : 𝓞 K) : K) := by
    simpa [Real.norm_eq_abs] using
      NumberField.InfinitePlace.norm_embedding_of_isReal hw ((ε₀ : 𝓞 K) : K)
  have hε_gt : 1 < σ ((ε : 𝓞 K) : K) := by
    by_cases h : 0 < σ ((ε₀ : 𝓞 K) : K)
    · simp only [ε, h, ↓reduceIte]
      rw [abs_of_pos h] at hε_abs
      linarith
    · simp only [ε, h, ↓reduceIte]
      have hneg : σ (((-ε₀ : (𝓞 K)ˣ) : 𝓞 K) : K) = -σ ((ε₀ : 𝓞 K) : K) := by
        simp [map_neg]
      rw [hneg]
      have hle : σ ((ε₀ : 𝓞 K) : K) ≤ 0 := not_lt.mp h
      rw [abs_of_nonpos hle] at hε_abs
      linarith
  have hε_w_gt : 1 < w ((ε : 𝓞 K) : K) := by
    have hnorm : |σ ((ε : 𝓞 K) : K)| = w ((ε : 𝓞 K) : K) := by
      simpa [Real.norm_eq_abs] using
        NumberField.InfinitePlace.norm_embedding_of_isReal hw ((ε : 𝓞 K) : K)
    rw [← hnorm, abs_of_pos (by linarith)]
    exact hε_gt
  have hε_gen : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤ := by
    by_cases h : 0 < σ ((ε₀ : 𝓞 K) : K)
    · simpa [ε, h] using hε₀_gen
    · simp only [ε, h, ↓reduceIte]
      have hneg_mem : (-1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K := by
        rw [NumberField.Units.mem_torsion K]
        intro v
        have h1 : algebraMap (𝓞 K) K ((-1 : (𝓞 K)ˣ) : 𝓞 K) = -1 := by simp
        rw [h1, InfinitePlace.coe_apply, AbsoluteValue.map_neg, map_one]
      rw [eq_top_iff, ← hε₀_gen, sup_le_iff]
      refine ⟨?_, le_sup_right⟩
      rw [Subgroup.closure_le, Set.singleton_subset_iff]
      have hmem1 : -ε₀ ∈ Subgroup.closure ({-ε₀} : Set (𝓞 K)ˣ) ⊔ NumberField.Units.torsion K :=
        Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton (-ε₀)))
      have hmem2 : (-1 : (𝓞 K)ˣ) ∈
          Subgroup.closure ({-ε₀} : Set (𝓞 K)ˣ) ⊔ NumberField.Units.torsion K :=
        Subgroup.mem_sup_right hneg_mem
      have hprod := Subgroup.mul_mem _ hmem1 hmem2
      simpa using hprod
  have hε_reg : NumberField.Units.regulator K = Real.log (w ((ε : 𝓞 K) : K)) := by
    have h := TauCeti.NumberField.Units.regulator_eq_mult_log_of_rank_eq_one hr ε hε_gen w hε_w_gt
    simpa [hmult] using h
  refine ⟨ε, ⟨hε_gt, hε_gen, hε_reg, ?_⟩, ?_⟩
  · intro u
    have hu_mem : u ∈ Subgroup.closure {ε} ⊔ NumberField.Units.torsion K := by
      rw [hε_gen]; trivial
    rw [Subgroup.mem_sup] at hu_mem
    obtain ⟨y, hy, ζ, hζ, hyζ⟩ := hu_mem
    rw [Subgroup.mem_closure_singleton] at hy
    obtain ⟨k, rfl⟩ := hy
    have hu_eq : u = ζ * ε ^ k := by rw [mul_comm, hyζ]
    refine ⟨(⟨ζ, hζ⟩, k), ⟨hu_eq, ?_⟩, ?_⟩
    · have hlog := hlog_zpow ε u ζ k hζ hu_eq
      rw [hlog, ← hε_reg, abs_mul,
        abs_of_pos (NumberField.Units.regulator_pos (K := K))]
    · rintro ⟨⟨ζ', hζ'⟩, k'⟩ ⟨hu_eq', _⟩
      have hlog1 := hlog_zpow ε u ζ k hζ hu_eq
      have hlog2 := hlog_zpow ε u ζ' k' hζ' hu_eq'
      have hk_eq : (k' : ℝ) = (k : ℝ) := by
        have hreg_pos := NumberField.Units.regulator_pos (K := K)
        rw [← hε_reg] at hlog1 hlog2
        nlinarith
      have hk : k' = k := Int.cast_injective hk_eq
      subst hk
      have hζ_eq : ζ' = ζ := mul_right_cancel (hu_eq'.symm.trans hu_eq)
      exact Prod.ext (Subtype.ext hζ_eq) rfl
  · rintro ε' ⟨hε'_gt, _hε'_gen, hε'_reg, _⟩
    have hε'_mem : ε' ∈ Subgroup.closure {ε} ⊔ NumberField.Units.torsion K := by
      rw [hε_gen]; trivial
    rw [Subgroup.mem_sup] at hε'_mem
    obtain ⟨y, hy, ζ, hζ, hyζ⟩ := hε'_mem
    rw [Subgroup.mem_closure_singleton] at hy
    obtain ⟨k, rfl⟩ := hy
    have hε'_eq : ε' = ζ * ε ^ k := by rw [mul_comm, hyζ]
    have hlog := hlog_zpow ε ε' ζ k hζ hε'_eq
    rw [← hε_reg, ← hε'_reg] at hlog
    have hreg_pos := NumberField.Units.regulator_pos (K := K)
    have hk_real : (k : ℝ) = 1 := by nlinarith
    have hk : k = 1 := by exact_mod_cast hk_real
    subst hk
    rw [zpow_one] at hε'_eq
    rcases torsion_eq_one_or_neg_one_of_isReal hw hζ with rfl | rfl
    · simpa using hε'_eq
    · exfalso
      have hcoe : σ ((ε' : 𝓞 K) : K) = -σ ((ε : 𝓞 K) : K) := by
        rw [hε'_eq]
        simp [map_neg]
      linarith

/-- Pell solutions embed injectively into the norm-one units of a quadratic order of
discriminant `D`. -/
theorem pellUnit_embedding_injective (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    Function.Injective (TauCeti.QuadraticOrder.pellToNormOneUnits D hD) :=
  TauCeti.QuadraticOrder.pellToNormOneUnits_injective D hD

/-- Real quadratic orders of positive non-square discriminant `D` have infinitely many
norm-one units, witnessed by Pell's equation. -/
theorem realQuadraticOrder_infinite_normOneUnits {D : ℤ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) (hpos : 0 < D) (hns : ¬ IsSquare D) :
    Infinite (TauCeti.QuadraticOrder.normOneUnits D hD) ∧
      ∃ a : Pell.Solution₁ D, Pell.IsFundamental a ∧
        ¬ IsOfFinOrder (TauCeti.QuadraticOrder.pellToNormOneUnits D hD a) := by
  refine ⟨TauCeti.QuadraticOrder.infinite_normOneUnits_of_pos_of_not_isSquare D hD hpos hns, ?_⟩
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hpos hns
  refine ⟨a, ha, ?_⟩
  intro hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨n, hn, hpow⟩ := hfin
  have hmap : TauCeti.QuadraticOrder.pellToNormOneUnits D hD (a ^ n) =
      TauCeti.QuadraticOrder.pellToNormOneUnits D hD 1 := by
    rw [map_pow, map_one, hpow]
  have ha_pow : a ^ (n : ℤ) = 1 := by
    rw [zpow_natCast]
    exact TauCeti.QuadraticOrder.pellToNormOneUnits_injective D hD hmap
  have hn0 : (n : ℤ) = 0 := (ha.zpow_eq_one_iff n).mp ha_pow
  omega

/- Concrete Pell witness for `D = 2`: `(3, 2)` is the fundamental solution of
`x^2 - 2 y^2 = 1`. -/
example :
    ∃ a : Pell.Solution₁ 2, a.x = 3 ∧ a.y = 2 ∧ Pell.IsFundamental a := by
  let a : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by norm_num)
  refine ⟨a, rfl, rfl, ?_⟩
  refine ⟨by norm_num [a], by norm_num [a], ?_⟩
  intro b hb1
  by_contra hlt
  push Not at hlt
  have hax : a.x = 3 := rfl
  have hbx : b.x = 2 := by omega
  have hprop := b.prop
  rw [hbx] at hprop
  have _hmod : (2 ^ 2 - 2 * b.y ^ 2) % 2 = 1 % 2 := congrArg (· % 2) hprop
  omega

/- Concrete real quadratic order witness for discriminant `D = 8` (`ℤ[√2]`): the Pell solution
`(3, 1)` of `x^2 - 8 y^2 = 1` maps to a norm-one unit of infinite order. -/
example :
    let hD : (8 : ℤ) % 4 = 0 ∨ (8 : ℤ) % 4 = 1 := Or.inl rfl
    let a : Pell.Solution₁ 8 := Pell.Solution₁.mk 3 1 (by norm_num)
    TauCeti.QuadraticOrder.pellToNormOneUnits 8 hD a ≠ 1 ∧
      ¬ IsOfFinOrder (TauCeti.QuadraticOrder.pellToNormOneUnits 8 hD a) := by
  intro hD a
  have hne : TauCeti.QuadraticOrder.pellToNormOneUnits 8 hD a ≠ 1 := by
    intro h
    have h1 : a = 1 :=
      TauCeti.QuadraticOrder.pellToNormOneUnits_injective 8 hD (by simpa using h)
    have hx := congrArg Pell.Solution₁.x h1
    norm_num [a] at hx
  refine ⟨hne, ?_⟩
  intro hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨n, hn, hpow⟩ := hfin
  have ha_pow : a ^ n = 1 :=
    TauCeti.QuadraticOrder.pellToNormOneUnits_injective 8 hD (by simpa [map_pow] using hpow)
  have hpos_y : 0 < (a ^ n).y := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact Pell.Solution₁.y_pow_succ_pos (by norm_num [a]) (by norm_num [a]) m
  rw [ha_pow, Pell.Solution₁.y_one] at hpos_y
  omega

/-- Imaginary quadratic number fields (`[IsTotallyComplex K]` of degree `2`) have unit rank `0`,
finite unit group, every unit is torsion, and regulator `1`. -/
theorem imaginaryQuadratic_units_finite_and_regulator (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] (hdeg : Module.finrank ℚ K = 2) :
    NumberField.Units.rank K = 0 ∧
      Finite (𝓞 K)ˣ ∧
      NumberField.Units.regulator K = 1 ∧
      NumberField.Units.torsion K = ⊤ := by
  have hr : NumberField.Units.rank K = 0 :=
    NumberField.Units.rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two K hdeg
  have hreg : NumberField.Units.regulator K = 1 :=
    NumberField.Units.regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two K hdeg
  have htors : NumberField.Units.torsion K = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hcl := NumberField.Units.closure_fundSystem_sup_torsion_eq_top (K := K)
    have hrange : Set.range (NumberField.Units.fundSystem K) = ∅ := by
      ext x
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro i
      exact (hr ▸ i).elim0
    rw [hrange, Subgroup.closure_empty, bot_sup_eq] at hcl
    rw [hcl]
    trivial
  have hfin : Finite (𝓞 K)ˣ := by
    have : Finite (⊤ : Subgroup (𝓞 K)ˣ) := htors ▸ inferInstance
    exact Finite.of_equiv (⊤ : Subgroup (𝓞 K)ˣ) Subgroup.topEquiv.toEquiv
  exact ⟨hr, hfin, hreg, htors⟩

/-- Exact unit group cardinality for imaginary quadratic orders of discriminant `D < 0`:
`6` for `D = -3`, `4` for `D = -4`, and `2` otherwise. -/
theorem imaginaryQuadraticOrder_card_units {D : ℤ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) (hneg : D < 0) :
    Nat.card (TauCeti.QuadraticOrder.toSubalgebra D hD)ˣ =
      (if D = -3 then 6 else if D = -4 then 4 else 2) ∧
    Nat.card (TauCeti.QuadraticOrder.toSubalgebra D hD)ˣ ∈ ({2, 4, 6} : Set ℕ) := by
  have hcard := TauCeti.QuadraticOrder.card_units_of_neg D hD hneg
  refine ⟨hcard, ?_⟩
  rw [hcard]
  split_ifs <;> simp

/- Concrete imaginary quadratic unit-group cardinality witnesses for `D = -3, -4, -7`. -/
example :
    Nat.card (TauCeti.QuadraticOrder.toSubalgebra (-3) (by decide))ˣ = 6 ∧
      Nat.card (TauCeti.QuadraticOrder.toSubalgebra (-4) (by decide))ˣ = 4 ∧
      Nat.card (TauCeti.QuadraticOrder.toSubalgebra (-7) (by decide))ˣ = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (imaginaryQuadraticOrder_card_units (by decide) (by norm_num)).1
  · exact (imaginaryQuadraticOrder_card_units (by decide) (by norm_num)).1
  · exact (imaginaryQuadraticOrder_card_units (by decide) (by norm_num)).1

/-! ## Section 4: Sinnott-Washington Cyclotomic Units, Modulus, Real Symmetry, and Index Relation -/

/-- The finite geometric sum `∑_{k=0}^{a-1} ζ^k`, representing the Sinnott-Washington
cyclotomic unit `(1 - ζ^a) / (1 - ζ)` integrally in any semiring. -/
def cyclotomicUnitSum {R : Type*} [Semiring R] (ζ : R) (a : ℕ) : R :=
  ∑ k ∈ Finset.range a, ζ ^ k

/-- Defining identity of `cyclotomicUnitSum`. -/
theorem cyclotomicUnitSum_def {R : Type*} [Semiring R] (ζ : R) (a : ℕ) :
    cyclotomicUnitSum ζ a = ∑ k ∈ Finset.range a, ζ ^ k := by
  rfl

/-- `cyclotomicUnitSum ζ 0 = 0`. -/
@[simp]
theorem cyclotomicUnitSum_zero {R : Type*} [Semiring R] (ζ : R) :
    cyclotomicUnitSum ζ 0 = 0 := by
  simp [cyclotomicUnitSum]

/-- `cyclotomicUnitSum ζ 1 = 1`. -/
theorem cyclotomicUnitSum_one {R : Type*} [Semiring R] (ζ : R) :
    cyclotomicUnitSum ζ 1 = 1 := by
  simp [cyclotomicUnitSum]

/-- Recurrence for `cyclotomicUnitSum` at `a + 1`. -/
@[simp]
theorem cyclotomicUnitSum_succ {R : Type*} [Semiring R] (ζ : R) (a : ℕ) :
    cyclotomicUnitSum ζ (a + 1) = cyclotomicUnitSum ζ a + ζ ^ a := by
  simp [cyclotomicUnitSum, Finset.sum_range_succ]

/-- Ring homomorphisms commute with `cyclotomicUnitSum`. -/
theorem map_cyclotomicUnitSum {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (ζ : R) (a : ℕ) :
    f (cyclotomicUnitSum ζ a) = cyclotomicUnitSum (f ζ) a := by
  simp [cyclotomicUnitSum, map_sum, map_pow]

/-- Fundamental geometric-sum identity: `(1 - ζ) * cyclotomicUnitSum ζ a = 1 - ζ ^ a`. -/
theorem one_sub_mul_cyclotomicUnitSum {R : Type*} [CommRing R] (ζ : R) (a : ℕ) :
    (1 - ζ) * cyclotomicUnitSum ζ a = 1 - ζ ^ a := by
  rw [cyclotomicUnitSum, mul_comm]
  have h := geom_sum_mul ζ a
  calc
    (∑ k ∈ Finset.range a, ζ ^ k) * (1 - ζ)
        = -((∑ k ∈ Finset.range a, ζ ^ k) * (ζ - 1)) := by ring
    _ = -(ζ ^ a - 1) := by rw [h]
    _ = 1 - ζ ^ a := by ring

private theorem cyclotomicUnitSum_add {R : Type*} [CommRing R] (ζ : R) (m a : ℕ) :
    cyclotomicUnitSum ζ (m + a) = cyclotomicUnitSum ζ m + ζ ^ m * cyclotomicUnitSum ζ a := by
  induction a with
  | zero => simp
  | succ k ihk =>
    rw [← Nat.add_assoc, cyclotomicUnitSum_succ, ihk, cyclotomicUnitSum_succ, mul_add, pow_add]
    ring

/-- Multiplicative composition identity for geometric sums:
`cyclotomicUnitSum ζ a * cyclotomicUnitSum (ζ ^ a) b = cyclotomicUnitSum ζ (a * b)`. -/
theorem cyclotomicUnitSum_mul_pow {R : Type*} [CommRing R] (ζ : R) (a b : ℕ) :
    cyclotomicUnitSum ζ a * cyclotomicUnitSum (ζ ^ a) b = cyclotomicUnitSum ζ (a * b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [cyclotomicUnitSum_succ, mul_add, ih, Nat.mul_succ, cyclotomicUnitSum_add, pow_mul]
    ring

/-- The full `n`-th geometric sum vanishes for a primitive `n`-th root of unity (`2 ≤ n`)
in an integral domain. -/
theorem cyclotomicUnitSum_eq_zero_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {ζ : R} (hn : 2 ≤ n) (hζ : IsPrimitiveRoot ζ n) :
    cyclotomicUnitSum ζ n = 0 := by
  have hmul : (1 - ζ) * cyclotomicUnitSum ζ n = 0 := by
    rw [one_sub_mul_cyclotomicUnitSum, hζ.pow_eq_one, sub_self]
  have hne : 1 - ζ ≠ 0 := by
    intro h
    have h1 : ζ = 1 := (sub_eq_zero.mp h).symm
    have hdvd : n ∣ 1 := hζ.dvd_of_pow_eq_one 1 (by simp [h1])
    have hn1 : n ≤ 1 := Nat.le_of_dvd one_pos hdvd
    omega
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Explicit Bézout inverse identity for `cyclotomicUnitSum`: if `a * b ≡ 1 [MOD n]` and
`ζ` is a primitive `n`-th root of unity (`2 ≤ n`), then
`cyclotomicUnitSum ζ a * cyclotomicUnitSum (ζ ^ a) b = 1`. -/
theorem cyclotomicUnitSum_mul_bezout_eq_one {R : Type*} [CommRing R] [IsDomain R]
    {n a b : ℕ} {ζ : R} (hn : 2 ≤ n) (hζ : IsPrimitiveRoot ζ n)
    (hab : a * b ≡ 1 [MOD n]) :
    cyclotomicUnitSum ζ a * cyclotomicUnitSum (ζ ^ a) b = 1 := by
  rw [cyclotomicUnitSum_mul_pow]
  have hmod : (a * b) % n = 1 := by
    rw [Nat.ModEq] at hab
    rwa [Nat.mod_eq_of_lt (by omega : 1 < n)] at hab
  have hdecomp : a * b = n * (a * b / n) + 1 := by
    have h := Nat.div_add_mod (a * b) n
    omega
  rw [hdecomp, cyclotomicUnitSum_succ, ← cyclotomicUnitSum_mul_pow,
    cyclotomicUnitSum_eq_zero_of_isPrimitiveRoot hn hζ, zero_mul, zero_add,
    pow_mul, hζ.pow_eq_one, one_pow]

/-- Any primitive `n`-th root of unity (`n ≠ 0`) in a number field is integral over `ℤ`. -/
theorem isIntegral_of_isPrimitiveRoot {K : Type*} [Field K] {n : ℕ} {ζ : K}
    (hn : n ≠ 0) (hζ : IsPrimitiveRoot ζ n) :
    IsIntegral ℤ ζ := by
  refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn, ?_⟩
  simp [hζ.pow_eq_one]

/-- The geometric sum `cyclotomicUnitSum ζ a` is integral over `ℤ` whenever `ζ` is a root
of unity. -/
theorem isIntegral_cyclotomicUnitSum {K : Type*} [Field K] {n : ℕ} {ζ : K}
    (hn : n ≠ 0) (hζ : IsPrimitiveRoot ζ n) (a : ℕ) :
    IsIntegral ℤ (cyclotomicUnitSum ζ a) := by
  rw [cyclotomicUnitSum]
  exact IsIntegral.sum _ (fun k _ => (isIntegral_of_isPrimitiveRoot hn hζ).pow k)

/-- The Sinnott-Washington cyclotomic unit `(1 - ζ^a) / (1 - ζ)` constructed as an element
of `(𝓞 K)ˣ` for `Nat.Coprime a n` (`2 ≤ n`). -/
noncomputable def cyclotomicUnitOfCoprime {K : Type*} [Field K]
    {n a : ℕ} {ζ : 𝓞 K} (hn : 2 ≤ n) (hζ : IsPrimitiveRoot ζ n) (ha : Nat.Coprime a n) :
    (𝓞 K)ˣ := by
  have : NeZero n := ⟨by omega⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a ha
  let b : ℕ := ((u⁻¹ : (ZMod n)ˣ) : ZMod n).val
  have hab : a * b ≡ 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hmul_u : ((u : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)) = 1 := by
      exact_mod_cast Units.mul_inv u
    have ha_u : (a : ZMod n) = (u : ZMod n) := (ZMod.coe_unitOfCoprime a ha).symm
    have hb_u : (b : ZMod n) = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := ZMod.natCast_zmod_val _
    push_cast
    rw [ha_u, hb_u, hmul_u]
  have hmul : cyclotomicUnitSum ζ a * cyclotomicUnitSum (ζ ^ a) b = 1 :=
    cyclotomicUnitSum_mul_bezout_eq_one hn hζ hab
  exact ⟨cyclotomicUnitSum ζ a, cyclotomicUnitSum (ζ ^ a) b, hmul, by rw [mul_comm, hmul]⟩

/-- Underlying algebraic integer of `cyclotomicUnitOfCoprime`. -/
@[simp]
theorem coe_cyclotomicUnitOfCoprime {K : Type*} [Field K]
    {n a : ℕ} {ζ : 𝓞 K} (hn : 2 ≤ n) (hζ : IsPrimitiveRoot ζ n) (ha : Nat.Coprime a n) :
    (cyclotomicUnitOfCoprime hn hζ ha : 𝓞 K) = cyclotomicUnitSum ζ a := by
  rfl

/-- Field-level quotient formula for `cyclotomicUnitOfCoprime`:
`cyclotomicUnitOfCoprime hn hζ ha = (1 - ζ^a) / (1 - ζ)` in `K`. -/
theorem coe_cyclotomicUnitOfCoprime_field {K : Type*} [Field K]
    {n a : ℕ} {ζ : 𝓞 K} (hn : 2 ≤ n) (hζ : IsPrimitiveRoot ζ n) (ha : Nat.Coprime a n) :
    ((cyclotomicUnitOfCoprime hn hζ ha : 𝓞 K) : K) =
      (1 - (ζ : K) ^ a) / (1 - (ζ : K)) := by
  rw [coe_cyclotomicUnitOfCoprime]
  have hne : (1 : K) - (ζ : K) ≠ 0 := by
    intro h
    have h1 : ζ = 1 := Subtype.ext (sub_eq_zero.mp h).symm
    have hdvd : n ∣ 1 := hζ.dvd_of_pow_eq_one 1 (by simp [h1])
    have hn1 : n ≤ 1 := Nat.le_of_dvd one_pos hdvd
    omega
  rw [eq_div_iff hne, mul_comm]
  have hcoe : ((cyclotomicUnitSum ζ a : 𝓞 K) : K) = cyclotomicUnitSum (ζ : K) a :=
    map_cyclotomicUnitSum (algebraMap (𝓞 K) K) ζ a
  rw [hcoe, one_sub_mul_cyclotomicUnitSum]

/-- Every Sinnott-Washington cyclotomic unit has absolute field norm `1`. -/
theorem norm_cyclotomicUnitOfCoprime {K : Type*} [Field K] [NumberField K]
    {n a : ℕ} {ζ : 𝓞 K} (hn : 2 ≤ n) (hζ : IsPrimitiveRoot ζ n) (ha : Nat.Coprime a n) :
    |Algebra.norm ℚ ((cyclotomicUnitOfCoprime hn hζ ha : 𝓞 K) : K)| = 1 :=
  NumberField.Units.norm K (cyclotomicUnitOfCoprime hn hζ ha)

/-- Complex chord-length identity: `‖1 - exp(i θ)‖ = 2 * |sin(θ / 2)|`. -/
theorem norm_one_sub_exp_mul_I (θ : ℝ) :
    ‖1 - Complex.exp (θ * Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
  have hfac : 1 - Complex.exp (θ * Complex.I) =
      Complex.exp ((θ / 2 : ℝ) * Complex.I) * (-2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hexp1 : Complex.exp ((θ / 2 : ℝ) * Complex.I) *
        Complex.exp (-((θ / 2 : ℝ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hexp2 : Complex.exp ((θ / 2 : ℝ) * Complex.I) *
        Complex.exp ((θ / 2 : ℝ) * Complex.I) = Complex.exp (θ * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hneg_arg : -((θ / 2 : ℝ) : ℂ) * Complex.I = -(((θ / 2 : ℝ) : ℂ) * Complex.I) :=
      neg_mul _ _
    rw [hneg_arg]
    have hmul : -2 * Complex.I *
        ((Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) -
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
        Complex.exp (-((θ / 2 : ℝ) * Complex.I)) -
          Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
      have hconst : -2 * Complex.I * Complex.I / 2 = (1 : ℂ) := by
        linear_combination -hI2
      calc
        -2 * Complex.I *
            ((Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) -
              Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2)
            = (-2 * Complex.I * Complex.I / 2) *
                (Complex.exp (-((θ / 2 : ℝ) * Complex.I)) -
                  Complex.exp ((θ / 2 : ℝ) * Complex.I)) := by ring
        _ = Complex.exp (-((θ / 2 : ℝ) * Complex.I)) -
              Complex.exp ((θ / 2 : ℝ) * Complex.I) := by rw [hconst, one_mul]
    rw [hmul]
    calc
      1 - Complex.exp (θ * Complex.I)
          = Complex.exp ((θ / 2 : ℝ) * Complex.I) *
              Complex.exp (-((θ / 2 : ℝ) * Complex.I)) -
            Complex.exp ((θ / 2 : ℝ) * Complex.I) *
              Complex.exp ((θ / 2 : ℝ) * Complex.I) := by rw [hexp1, hexp2]
      _ = Complex.exp ((θ / 2 : ℝ) * Complex.I) *
            (Complex.exp (-((θ / 2 : ℝ) * Complex.I)) -
              Complex.exp ((θ / 2 : ℝ) * Complex.I)) := by ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Complex modulus of a cyclotomic unit at `ζ = exp(2πi/n)` for `2 ≤ n`:
`‖(1 - ζ^a) / (1 - ζ)‖ = |sin(π a / n) / sin(π / n)|`. -/
theorem norm_cyclotomicUnit_complex {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    ‖(1 - ζ ^ a) / (1 - ζ)‖ = |Real.sin (Real.pi * a / n) / Real.sin (Real.pi / n)| := by
  intro ζ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpi_lt : Real.pi / n < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
  have hsin_pos : 0 < Real.sin (Real.pi / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos) hpi_lt
  have hζ_eq : ζ = Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) := by
    simp only [ζ]
    congr 1
    push_cast
    ring
  have hζa_eq : ζ ^ a = Complex.exp (((2 * Real.pi * a / n : ℝ) : ℂ) * Complex.I) := by
    rw [hζ_eq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [norm_div, hζa_eq, hζ_eq, norm_one_sub_exp_mul_I, norm_one_sub_exp_mul_I]
  have h1 : (2 * Real.pi * a / n) / 2 = Real.pi * a / n := by ring
  have h2 : (2 * Real.pi / n) / 2 = Real.pi / n := by ring
  rw [h1, h2, abs_div, abs_of_pos hsin_pos]
  have hne : Real.sin (Real.pi / n) ≠ 0 := hsin_pos.ne'
  field_simp [hne]

/-- Complex modulus of `cyclotomicUnitSum (exp(2πi/n)) a` for `2 ≤ n`. -/
theorem norm_cyclotomicUnitSum_complex {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    ‖cyclotomicUnitSum (Complex.exp (2 * Real.pi * Complex.I / n)) a‖ =
      |Real.sin (Real.pi * a / n) / Real.sin (Real.pi / n)| := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have hne : (1 : ℂ) - ζ ≠ 0 := by
    intro h
    have h1 : ζ = 1 := (sub_eq_zero.mp h).symm
    have hdvd : n ∣ 1 := hprim.dvd_of_pow_eq_one 1 (by simp [h1])
    have hn1 : n ≤ 1 := Nat.le_of_dvd one_pos hdvd
    omega
  have heq : cyclotomicUnitSum ζ a = (1 - ζ ^ a) / (1 - ζ) := by
    rw [eq_div_iff hne, mul_comm, one_sub_mul_cyclotomicUnitSum]
  rw [heq]
  exact norm_cyclotomicUnit_complex hn a

/-- The symmetrized cyclotomic sum `star ζ ^ m * cyclotomicUnitSum ζ (2 * m + 1)`, corresponding
to `ζ ^ (-(a - 1) / 2) * (1 - ζ^a) / (1 - ζ)` for odd `a = 2 * m + 1`. -/
def symmetrizedCyclotomicUnit {R : Type*} [CommRing R] [StarRing R] (ζ : R) (m : ℕ) : R :=
  star ζ ^ m * cyclotomicUnitSum ζ (2 * m + 1)

/-- Defining identity of `symmetrizedCyclotomicUnit`. -/
theorem symmetrizedCyclotomicUnit_def {R : Type*} [CommRing R] [StarRing R] (ζ : R) (m : ℕ) :
    symmetrizedCyclotomicUnit ζ m = star ζ ^ m * cyclotomicUnitSum ζ (2 * m + 1) := by
  rfl

/-- Algebraic real-symmetry theorem: whenever `ζ * star ζ = 1` in a commutative star-ring,
the symmetrized cyclotomic unit `star ζ ^ m * ∑_{k=0}^{2m} ζ^k` is fixed by `star`. -/
theorem star_symmetrizedCyclotomicUnit {R : Type*} [CommRing R] [StarRing R]
    {ζ : R} (hunit : ζ * star ζ = 1) (m : ℕ) :
    star (symmetrizedCyclotomicUnit ζ m) = symmetrizedCyclotomicUnit ζ m := by
  rw [symmetrizedCyclotomicUnit, cyclotomicUnitSum, star_mul, star_pow, star_star,
    star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k => star ζ ^ m * ζ ^ k) (2 * m + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [star_pow, mul_comm (star ζ ^ k)]
  have hpow : ∀ r s : ℕ, ζ ^ r * star ζ ^ s =
      if s ≤ r then ζ ^ (r - s) else star ζ ^ (s - r) := by
    intro r s
    split_ifs with hsr
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsr
      rw [pow_add, mul_comm (ζ ^ s) (ζ ^ d), mul_assoc, ← mul_pow, hunit, one_pow, mul_one,
        Nat.add_sub_cancel_left]
    · have hrs : r ≤ s := Nat.le_of_not_le hsr
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
      rw [pow_add, ← mul_assoc, ← mul_pow, hunit, one_pow, one_mul,
        Nat.add_sub_cancel_left]
  have hpow' : ∀ r s : ℕ, star ζ ^ r * ζ ^ s =
      if r ≤ s then ζ ^ (s - r) else star ζ ^ (r - s) := by
    intro r s
    rw [mul_comm, hpow s r]
  rw [hpow m k, hpow' m (2 * m + 1 - 1 - k)]
  have hsub : 2 * m + 1 - 1 - k = 2 * m - k := by omega
  rw [hsub]
  by_cases hkm : k ≤ m
  · have hge : m ≤ 2 * m - k := by omega
    simp only [hkm, hge, ↓reduceIte]
    congr 1
    omega
  · have hlt : ¬ (m ≤ 2 * m - k) := by omega
    simp only [hkm, hlt, ↓reduceIte]
    congr 1
    omega

/-- In `ℂ`, the symmetrized cyclotomic unit at any unit-modulus `ζ` is real (has zero
imaginary part). -/
theorem im_symmetrizedCyclotomicUnit_complex {ζ : ℂ} (hζ : ‖ζ‖ = 1) (m : ℕ) :
    (symmetrizedCyclotomicUnit ζ m).im = 0 := by
  have hunit : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    norm_num
  have hstar := star_symmetrizedCyclotomicUnit hunit m
  rw [Complex.star_def, Complex.conj_eq_iff_im] at hstar
  exact hstar

/-- For any field `K`, any primitive `n`-th root of unity `ζ : 𝓞 K` (`n ≠ 0`), and any
complex embedding `φ : K →+* ℂ`, the image of `ζ⁻¹ ^ m * cyclotomicUnitSum ζ (2 * m + 1)`
under `φ` is real (invariant under complex conjugation). -/
theorem im_complexEmbedding_symmetrizedCyclotomicUnit {K : Type*} [Field K]
    {n : ℕ} {ζ : 𝓞 K} (hn : n ≠ 0) (hζ : IsPrimitiveRoot ζ n) (m : ℕ) (φ : K →+* ℂ) :
    (φ ((ζ : K)⁻¹ ^ m * cyclotomicUnitSum (ζ : K) (2 * m + 1))).im = 0 := by
  have hfin : IsOfFinOrder ζ := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨n, Nat.pos_of_ne_zero hn, hζ.pow_eq_one⟩
  have hnorm : ‖φ (ζ : K)‖ = 1 := by
    have h1 := infinitePlace_eq_one_of_isOfFinOrder hfin (InfinitePlace.mk φ)
    simpa [InfinitePlace.apply] using h1
  have hstar_eq : star (φ (ζ : K)) = (φ (ζ : K))⁻¹ := by
    have hmul : φ (ζ : K) * star (φ (ζ : K)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  have hmap : φ ((ζ : K)⁻¹ ^ m * cyclotomicUnitSum (ζ : K) (2 * m + 1)) =
      symmetrizedCyclotomicUnit (φ (ζ : K)) m := by
    rw [symmetrizedCyclotomicUnit, map_mul, map_pow, map_inv₀, ← hstar_eq,
      map_cyclotomicUnitSum]
  rw [hmap]
  exact im_symmetrizedCyclotomicUnit_complex hnorm m

/-- For any complex number `u`, the norm-squared product `u * conj u` is real and equals
`‖u‖ ^ 2`. -/
theorem mul_conj_eq_norm_sq_and_im_zero (u : ℂ) :
    u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) ∧ (u * starRingEnd ℂ u).im = 0 := by
  have h : u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact ⟨h, by rw [h, Complex.ofReal_im]⟩

/-- Norm-one and regulator-index relation for a maximal-rank family of Sinnott-Washington
cyclotomic units: every cyclotomic unit in the family has field norm `±1`, the generated
subgroup `S = closure (range v) ⊔ torsion L` has finite index, positive regulator, and satisfies
`(S.index : ℝ) = regOfFamily v / regulator L`. -/
theorem cyclotomicUnit_norm_indexRelation {L : Type*} [Field L] [NumberField L]
    {n : ℕ} {ζ : 𝓞 L} (hn : 2 ≤ n) (hζ : IsPrimitiveRoot ζ n)
    (a : Fin (NumberField.Units.rank L) → ℕ)
    (ha : ∀ i, Nat.Coprime (a i) n)
    (hmax : NumberField.Units.IsMaxRank (fun i => cyclotomicUnitOfCoprime hn hζ (ha i))) :
    let v : Fin (NumberField.Units.rank L) → (𝓞 L)ˣ :=
      fun i => cyclotomicUnitOfCoprime hn hζ (ha i)
    (∀ i, |Algebra.norm ℚ ((v i : 𝓞 L) : L)| = 1) ∧
    (Subgroup.closure (Set.range v) ⊔ NumberField.Units.torsion L).FiniteIndex ∧
    0 < NumberField.Units.regOfFamily v ∧
    ((Subgroup.closure (Set.range v) ⊔ NumberField.Units.torsion L).index : ℝ) =
      NumberField.Units.regOfFamily v / NumberField.Units.regulator L := by
  intro v
  have hfin_cl : (Subgroup.closure (Set.range v)).FiniteIndex :=
    (NumberField.Units.isMaxRank_iff_closure_finiteIndex).mp hmax
  have hfin : (Subgroup.closure (Set.range v) ⊔ NumberField.Units.torsion L).FiniteIndex :=
    (NumberField.Units.finiteIndex_iff_sup_torsion_finiteIndex _).mp hfin_cl
  exact ⟨fun i => norm_cyclotomicUnitOfCoprime hn hζ (ha i), hfin,
    NumberField.Units.regOfFamily_pos hmax,
    (NumberField.Units.regOfFamily_div_regulator v).symm⟩

private theorem cyclotomicUnit_five_witness {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ 5) :
    cyclotomicUnitSum ζ 2 = 1 + ζ ∧
      (1 + ζ) * (1 + ζ ^ 2 + ζ ^ 4) = 1 ∧
      (1 + ζ) * (-ζ - ζ ^ 3) = 1 ∧
      (ζ + ζ ^ 4) * (-ζ ^ 2 - ζ ^ 3) = 1 := by
  have h5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have h := cyclotomicUnitSum_eq_zero_of_isPrimitiveRoot (by norm_num : 2 ≤ 5) hζ
    simpa [cyclotomicUnitSum, Finset.sum_range_succ] using h
  have hc2 : cyclotomicUnitSum ζ 2 = 1 + ζ := by
    simp [cyclotomicUnitSum, Finset.sum_range_succ]
  refine ⟨hc2, ?_, ?_, ?_⟩
  · linear_combination hsum + h5
  · linear_combination -hsum
  · linear_combination -hsum - ζ * h5 - ζ ^ 2 * h5

/- Concrete algebraic witness for `n = 5, a = 2`: for any primitive 5th root of unity `ζ` in an
integral domain, `cyclotomicUnitSum ζ 2 = 1 + ζ` is a unit with Bézout inverse
`1 + ζ ^ 2 + ζ ^ 4 = -ζ - ζ ^ 3`, and the symmetrized unit `ζ + ζ ^ 4` has inverse
`-ζ ^ 2 - ζ ^ 3`. -/
example {R : Type*} [CommRing R] [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ 5) :
    cyclotomicUnitSum ζ 2 = 1 + ζ ∧
      (1 + ζ) * (1 + ζ ^ 2 + ζ ^ 4) = 1 ∧
      (1 + ζ) * (-ζ - ζ ^ 3) = 1 ∧
      (ζ + ζ ^ 4) * (-ζ ^ 2 - ζ ^ 3) = 1 :=
  cyclotomicUnit_five_witness hζ

/- Concrete complex witness for `n = 5, a = 2`: at `ζ₅ = exp(2πi/5)`, `1 + ζ₅` has modulus
`|sin(2π/5) / sin(π/5)|` and explicit inverse `-ζ₅ - ζ₅^3`. -/
example :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    (1 + ζ) * (-ζ - ζ ^ 3) = 1 ∧
      ‖1 + ζ‖ = |Real.sin (Real.pi * 2 / 5) / Real.sin (Real.pi / 5)| := by
  intro ζ
  have hζ : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hw := cyclotomicUnit_five_witness hζ
  refine ⟨hw.2.2.1, ?_⟩
  have hnorm := norm_cyclotomicUnitSum_complex (n := 5) (by norm_num) 2
  simpa [ζ, hw.1] using hnorm

end PaperLib.NumberTheory.UnitsIntPolyPrimes

end
